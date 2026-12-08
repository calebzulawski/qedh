"""Read the checked-in XMage play sequences. Only Python's standard library is needed."""
import argparse
import hashlib
import json
import sys
from pathlib import Path

from xmage_replay import CARDS, compile_script, replay_case

ROOT = Path(__file__).resolve().parents[1] / "testdata/xmage"


def unique_keys(pairs):
    obj = {}
    for k, value in pairs:
        if k in obj:
            raise ValueError(f"Duplicate JSON member {k!r}")
        obj[k] = value
    return obj


def decode(data):
    return json.loads(data, object_pairs_hook=unique_keys)


def load():
    index = decode((ROOT / "manifest.json").read_bytes())
    if index["format"] != 1:
        raise ValueError("Unsupported XMage fixture format")
    folder = ROOT / "suite"
    files = set()
    classes = {}
    for path, count, sha in index["files"]:
        rel = Path(path)
        if rel.is_absolute() or ".." in rel.parts or path in files:
            raise ValueError(f"Invalid or repeated fixture path {path}")
        files.add(path)
        data = (folder / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != sha:
            raise ValueError(f"Fixture differs from the pinned translation: {path}")
        doc = decode(data)
        c = doc["class"]
        if c in classes or doc["source"]["revision"] != index["revision"] or len(doc["tests"]) != count:
            raise ValueError(f"Inconsistent manifest for {c}")
        classes[c] = doc
    if files != {p.relative_to(folder).as_posix() for p in folder.rglob("*.json")}:
        raise ValueError("The manifest and suite directory list different files")
    return index, classes


def audit(index, classes):
    tests = {}
    inherited = ignored = 0
    for c, doc in classes.items():
        for t in doc["tests"]:
            key = c + "#" + t["name"]
            if key in tests:
                raise ValueError(f"Duplicate test {key}")
            if not isinstance(t["steps"], list) or not t["steps"] or not all(isinstance(s, dict) and s for s in t["steps"]):
                raise ValueError(f"Invalid play sequence in {key}")
            start, end = t["lines"]
            if not (0 < start <= end) or any(f not in classes for f in t.get("uses", [])):
                raise ValueError(f"Invalid source or shared fixture in {key}")
            if owner := t.get("definedIn"):
                inherited += 1
                if not any(m["name"] == t["name"] and m["lines"] == t["lines"] and m["steps"] == t["steps"]
                           for m in classes[owner]["tests"]):
                    raise ValueError(f"Missing inherited definition in {key}")
            ignored += bool(t.get("upstreamIgnore"))
            tests[key] = t
    if (len(tests), inherited, ignored) != (index["total"], index["inherited"], index["ignored"]):
        raise ValueError("The manifest and fixture counts disagree")
    return tests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", metavar="CLASS#METHOD", help="print one case, its dependencies and its exact upstream link")
    parser.add_argument("--for-lean", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--replay", type=Path, help="read a JSON script with an explicit starting state")
    args = parser.parse_args()
    if args.replay:
        data = decode(args.replay.read_bytes())
        if not isinstance(data, dict) or set(data) != {"start", "steps"} or not isinstance(data["steps"], list):
            raise ValueError("Expected a JSON object with start and steps")
        replay = compile_script(data, {}, fixture=False)
        replay["source"] = str(args.replay)
        if not args.for_lean:
            raise ValueError("Run an explicit position with lake test -- --replay PATH")
        print(json.dumps(dict(total=1, skipped=0, ignored=0, active=[replay], cards=sorted(CARDS))))
        return
    index, classes = load()
    tests = audit(index, classes)
    if args.show:
        matches = [name for name in tests if name == args.show or name.endswith("." + args.show)]
        if len(matches) != 1:
            raise ValueError(f"Expected one match for {args.show!r}, found {len(matches)}")
        key = matches[0]
        t = tests[key]
        c = key.split("#")[0]
        origin = classes[t.get("definedIn", c)]["source"]
        start, end = t["lines"]
        print(f'{index["repository"]}/blob/{origin["revision"]}/{origin["file"]}#L{start}-L{end}')
        print(key)
        for step in t["steps"]:
            print(json.dumps(step, ensure_ascii=False))
        if t.get("skip"):
            print("Skipped:", t["skip"])
        for fixture in [c, *t.get("uses", [])]:
            if classes[fixture].get("context"):
                print("Shared setup and helpers:", classes[fixture]["source"]["file"], "→",
                      ROOT / "suite" / (fixture.removeprefix("org.mage.test.").replace(".", "/") + ".json"))
        return
    active = []
    for key, test in tests.items():
        c = key.split("#")[0]
        replay = replay_case(classes[c], test, [classes[f] for f in test.get("uses", [])])
        if replay is None:
            if not isinstance(test.get("skip"), str) or not test["skip"].strip():
                raise ValueError(f"{key}: incomplete replay without a skip reason")
        else:
            if "skip" in test:
                raise ValueError(f"{key}: supported sequence is still marked skipped")
            replay["source"] = key
            active.append(replay)
    skipped = len(tests) - len(active)
    if args.for_lean:
        print(json.dumps(dict(total=len(tests), skipped=skipped, ignored=index["ignored"], active=active, cards=sorted(CARDS))))
    else:
        print(f"XMage play sequences: {len(tests)} loaded, {skipped} skipped, {len(active)} ready for Lean.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError) as e:
        sys.exit(str(e))
