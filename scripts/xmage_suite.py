"""Read the checked-in XMage play sequences. Only Python's standard library is needed."""
import argparse
import hashlib
import json
import sys
from functools import cache
from pathlib import Path

from xmage_replay import Unsupported, compile_script, replay_case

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


def enabled_cases():
    cases = decode((ROOT / "enabled.json").read_bytes())
    if not isinstance(cases, list) or not all(isinstance(case, str) for case in cases) or cases != sorted(set(cases)):
        raise ValueError("enabled.json must contain a sorted list of distinct XMage case names")
    return set(cases)


def setup_cards(replay):
    return ({card["printed"] for card in replay["start"]["cards"]}
            | {emblem["card"] for emblem in replay["startingEmblems"]})


def load(selector=None):
    index = decode((ROOT / "manifest.json").read_bytes())
    if index["format"] != 1:
        raise ValueError("Unsupported XMage fixture format")
    folder = ROOT / "suite"
    entries = {}
    for path, count, sha in index["files"]:
        rel = Path(path)
        c = "org.mage.test." + ".".join(rel.with_suffix("").parts)
        if rel.is_absolute() or ".." in rel.parts or rel.suffix != ".json" or c in entries:
            raise ValueError(f"Invalid or repeated fixture path {path}")
        entries[c] = (rel, count, sha)

    @cache
    def fixture(c):
        if c not in entries:
            raise ValueError(f"Unknown shared fixture {c}")
        rel, count, sha = entries[c]
        data = (folder / rel).read_bytes()
        if hashlib.sha256(data).hexdigest() != sha:
            raise ValueError(f"Fixture differs from the pinned translation: {rel}")
        doc = decode(data)
        if doc["class"] != c or doc["source"]["revision"] != index["revision"] or len(doc["tests"]) != count:
            raise ValueError(f"Inconsistent manifest for {c}")
        return doc

    if selector is None:
        if {rel for rel, _, _ in entries.values()} != {p.relative_to(folder) for p in folder.rglob("*.json")}:
            raise ValueError("The manifest and suite directory list different files")
        names, method = entries, None
    else:
        suffix, sep, method = selector.partition("#")
        if not suffix or not sep or not method or "#" in method:
            raise ValueError("Expected a case name of the form CLASS#METHOD")
        names = [c for c in entries if c == suffix or c.endswith("." + suffix)]

    tests = {}
    inherited = ignored = 0
    for c in names:
        for t in fixture(c)["tests"]:
            if method is not None and t["name"] != method:
                continue
            key = c + "#" + t["name"]
            if key in tests:
                raise ValueError(f"Duplicate test {key}")
            if not isinstance(t["steps"], list) or not t["steps"] or not all(isinstance(s, dict) and s for s in t["steps"]):
                raise ValueError(f"Invalid play sequence in {key}")
            start, end = t["lines"]
            if not (0 < start <= end) or any(f not in entries for f in t.get("uses", [])):
                raise ValueError(f"Invalid source or shared fixture in {key}")
            if owner := t.get("definedIn"):
                inherited += 1
                if not any(m["name"] == t["name"] and m["lines"] == t["lines"] and m["steps"] == t["steps"]
                           for m in fixture(owner)["tests"]):
                    raise ValueError(f"Missing inherited definition in {key}")
            ignored += bool(t.get("upstreamIgnore"))
            tests[key] = t
    if selector is not None:
        if not tests:
            raise ValueError(f"No XMage case matches {selector!r}")
        if len(tests) > 1:
            raise ValueError(f"Ambiguous XMage case {selector!r}. Matches: " + ", ".join(sorted(tests)))
    elif (len(tests), inherited, ignored) != (index["total"], index["inherited"], index["ignored"]):
        raise ValueError("The manifest and fixture counts disagree")
    return index, fixture, tests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--show", metavar="CLASS#METHOD", help="print one case, its dependencies and its exact upstream link")
    mode.add_argument("--case", metavar="CLASS#METHOD", help="select one imported case for the focused Lean runner")
    mode.add_argument("--candidate", metavar="CLASS#METHOD", help="try one skipped case against the compiled catalog")
    mode.add_argument("--replay", type=Path, help="read a JSON script with an explicit starting state")
    mode.add_argument("--probe", type=Path, metavar="PLAYABLE_NAMES.json",
                      help="translate skipped cases whose setup cards are in a compiled catalog export")
    parser.add_argument("--for-lean", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.replay:
        data = decode(args.replay.read_bytes())
        if not isinstance(data, dict) or set(data) != {"start", "steps"} or not isinstance(data["steps"], list):
            raise ValueError("Expected a JSON object with start and steps")
        replay = compile_script(data, {}, fixture=False)
        replay["source"] = str(args.replay)
        if not args.for_lean:
            raise ValueError("Run an explicit position with lake test -- --replay PATH")
        print(json.dumps(dict(total=1, skipped=0, ignored=0, active=[replay], cards=[])))
        return
    selector = args.case or args.show or args.candidate
    index, fixture, tests = load(selector)
    enabled = enabled_cases()
    if selector is None and (unknown := enabled.difference(tests)):
        raise ValueError(f"Enabled XMage cases are absent from the pinned corpus: {', '.join(sorted(unknown))}")
    probe_names = set(decode(args.probe.read_bytes())) if args.probe else None
    if args.probe and not args.for_lean:
        parser.error("--probe needs --for-lean")
    active = []
    required_cards = set()
    ignored = 0
    for key, test in tests.items():
        c = key.split("#")[0]
        doc = fixture(c)
        parents = [fixture(f) for f in test.get("uses", [])]
        ignored += bool(test.get("upstreamIgnore"))
        blocker = None
        promoted = key in enabled
        catalog_case = promoted or args.candidate is not None or probe_names is not None
        if probe_names is not None and (promoted or "skip" not in test):
            continue
        try:
            if catalog_case:
                replay = replay_case(doc, test, parents, card_names=None)
                cards = setup_cards(replay)
                if probe_names is not None and not cards <= probe_names:
                    continue
            else:
                replay = replay_case(doc, test, parents)
        except Unsupported as why:
            blocker = str(why)
        if promoted and ("skip" not in test or blocker):
            raise ValueError(f"Invalid enabled case {key}: {blocker or 'already enabled by the original translation'}")
        if selector is None and not promoted and probe_names is None and test.get("skip") != blocker:
            raise ValueError(f"{key}: recorded skip {test.get('skip')!r} differs from current blocker {blocker!r}")
        if selector is not None:
            origin = fixture(test.get("definedIn", c))["source"]
            start, end = test["lines"]
            url = f'{index["repository"]}/blob/{origin["revision"]}/{origin["file"]}#L{start}-L{end}'
            if args.show is not None:
                print(url)
                print(key)
                for step in test["steps"]:
                    print(json.dumps(step, ensure_ascii=False))
                if blocker:
                    print("Skipped:", blocker)
                for f in [doc, *parents]:
                    if f.get("context"):
                        print("Shared setup and helpers:", f["source"]["file"], "→", ROOT / "suite" /
                              (f["class"].removeprefix("org.mage.test.").replace(".", "/") + ".json"))
                return
            if blocker:
                print(f"SKIP {key}: {blocker}\n{url}", file=sys.stderr)
                return 2
        if blocker is None:
            replay["source"] = key
            active.append(replay)
            if catalog_case:
                required_cards.update(cards)
    skipped = len(tests) - len(active)
    if args.for_lean:
        print(json.dumps(dict(total=len(tests), skipped=skipped, ignored=ignored, active=active, cards=sorted(required_cards))))
    else:
        print(f"XMage play sequences: {len(tests)} loaded, {skipped} skipped, {len(active)} ready for Lean.")


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, KeyError, TypeError) as e:
        sys.exit(str(e))
