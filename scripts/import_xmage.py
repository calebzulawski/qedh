"""Translate the pinned XMage Mage.Tests module. See testdata/xmage/README.md."""
import argparse
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

from tree_sitter import Language, Parser
import tree_sitter_java

from xmage_replay import CARDS, FIXTURE_OPERATIONS as OPS, replay_case

REV = "f25dc2a1a59601c0f17fcf4363c1c708a909b130"
MODULE_SHA256 = "f597d022bb124092c62e4879c856b5a0d869d264fa09af6a695aebe3067bcb04"
DEST = Path(__file__).resolve().parents[1] / "testdata/xmage"
COMMENTS = {"block_comment", "line_comment"}
TYPES = {"class_declaration", "interface_declaration", "enum_declaration", "record_declaration",
         "annotation_type_declaration"}
ANNOTATIONS = {"annotation", "marker_annotation"}

JUNIT = {"assertEquals": "Then equal", "assertTrue": "Then true", "assertFalse": "Then false",
         "assertNotEquals": "Then unequal", "assertNull": "Then null", "assertNotNull": "Then non-null"}


def compact(x):
    return json.dumps(x, ensure_ascii=False, allow_nan=False)


def raw(n):
    return n.text.decode("utf8")


def children(n):
    return [c for c in n.named_children if c.type not in COMMENTS]


def field(n, key):
    return n.child_by_field_name(key)


def annotations(n):
    mods = next((c for c in n.named_children if c.type == "modifiers"), None)
    return [a for a in children(mods) if a.type in ANNOTATIONS] if mods else []


def annotation(n, name):
    return next((a for a in annotations(n)
                 if raw(field(a, "name")) in (name, "org.junit." + name)), None)


def lines(n):
    return [n.start_point.row + 1, n.end_point.row + 1]


def call_parts(n):
    args = children(field(n, "arguments"))
    return field(n, "object"), raw(field(n, "name")), [value(a) for a in args]


def calls_in(n):
    found = []
    def visit(node):
        if node.type == "method_invocation":
            receiver = field(node, "object")
            args = children(field(node, "arguments"))
            found.append((raw(receiver) if receiver else "", raw(field(node, "name")),
                          len(args), tuple(raw(a) for a in args[:3])))
        for c in children(node):
            visit(c)
    visit(n)
    return found


def value(n):
    s = raw(n)
    if n.type == "string_literal" and not s.startswith('"""'):
        try:
            return json.loads(s)
        except ValueError:
            pass
    if n.type == "decimal_integer_literal" and re.fullmatch(r"0|[1-9][0-9]*", s):
        return int(s)
    if s in ("true", "false"):
        return s == "true"
    if n.type == "identifier":
        if re.fullmatch("player[A-H]", s):
            return {"player": SEATS.get(s[-1], s[-1])}
        return {"ref": s}
    if n.type == "field_access":
        match = re.fullmatch(r"(Zone|PhaseStep)\.([A-Z_]+)", s)
        if match:
            return {"zone" if match[1] == "Zone" else "step": match[2]}
    if n.type == "method_invocation":
        receiver, name, args = call_parts(n)
        if name == "getId" and receiver and not args:
            return {"idOf": value(receiver)}
        if name == "getPermanent" and not receiver and len(args) in (1, 2):
            found = {"permanent": args[0]}
            if len(args) == 2:
                who = args[1]
                if isinstance(who, dict) and "idOf" in who:
                    found["controlledBy"] = seat(who["idOf"])
                else:
                    found["controllerId"] = who
            return found
        if not field(n, "type_arguments"):
            result = {"read": name}
            if receiver:
                result["on"] = value(receiver)
            result["args"] = args
            return result
    if n.type == "lambda_expression":
        b = field(n, "body")
        return {"parameters": raw(field(n, "parameters")),
                "do": steps(b) if b.type == "block" else [json_statement(b)]}
    return {"expression": s}


def statement(n):
    if n.type == "expression_statement":
        n = children(n)[0]
    if n.type == "method_invocation" and not field(n, "type_arguments"):
        receiver, name, args = call_parts(n)
        if receiver is None or raw(receiver) == "this":
            if name in OPS:
                return [OPS[name], *args]
            prefix = ("Then" if name.startswith("assert") else
                      "When check" if name.startswith("check") else "Call")
            return [prefix, name, *args]
        if raw(receiver) in {"Assert", "org.junit.Assert"} and name in JUNIT:
            return [JUNIT[name], *args]
        return ["Invoke", value(receiver), name, *args]
    if n.type == "local_variable_declaration":
        ds = [c for c in children(n) if c.type == "variable_declarator"]
        if len(ds) == 1 and not field(ds[0], "dimensions"):
            d = ds[0]
            init = field(d, "value")
            prefix = n.text[:d.start_byte-n.start_byte].decode().strip()
            return ["Let", prefix, raw(field(d, "name")), *([value(init)] if init else [])]
    return ["Upstream", n.type, raw(n)]


def json_statement(n):
    # Keep all branch/loop/exception arms in place, including callbacks in
    # compound expressions. Fragments between blocks retain their Java syntax.
    if n.type in {"if_statement", "try_statement", "for_statement", "enhanced_for_statement",
                  "while_statement", "do_statement", "synchronized_statement", "try_with_resources_statement"}:
        blocks = []
        def find_blocks(node):
            for c in children(node):
                if c.type == "block":
                    blocks.append(c)
                else:
                    find_blocks(c)
        find_blocks(n)
        if blocks:
            chunks = []
            start = 0
            for block in blocks:
                a, b = block.start_byte - n.start_byte, block.end_byte - n.start_byte
                chunks.extend([n.text[start:a].decode().strip(), {"do": steps(block)}])
                start = b
            if tail := n.text[start:].decode().strip():
                chunks.append(tail)
            return {"control": n.type.removesuffix("_statement"), "parts": chunks}
    return instruction(statement(n))


def steps(n):
    if n.type in {"block", "constructor_body"}:
        return [json_statement(c) for c in children(n)]
    return [json_statement(n)]


def read_unit(parser, path, java_root):
    root = parser.parse(path.read_bytes()).root_node
    if root.has_error:
        raise ValueError(f"Java syntax error in {path}")
    package = ""
    imports = []
    for n in children(root):
        if n.type == "package_declaration":
            package = raw(children(n)[-1])
        if n.type == "import_declaration":
            imports.append(raw(n))
    types = []

    def read_type(n, parent="", outer_ignore=()):
        name = raw(field(n, "name"))
        full = ".".join(filter(None, [parent or package, name]))
        base = field(n, "superclass")
        base = raw(children(base)[-1]).split("<")[0] if base else None
        body = field(n, "body")
        header = n.text[:body.start_byte-n.start_byte].decode().strip()
        ignore = list(outer_ignore)
        if a := annotation(n, "Ignore"):
            ignore.append(raw(a))
        t = {"type": full, "header": header, "base": base, "ignore": ignore, "members": []}
        types.append(t)
        for m in children(body):
            if m.type in TYPES:
                read_type(m, full, ignore)
                continue
            if m.type not in {"method_declaration", "constructor_declaration"}:
                context = {"kind": "context", "lines": lines(m)}
                decls = [d for d in children(m) if d.type == "variable_declarator"]
                if m.type == "field_declaration" and len(decls) == 1:
                    d = decls[0]
                    context.update(name=raw(field(d, "name")), type=raw(field(m, "type")))
                    if init := field(d, "value"):
                        context["value"] = value(init)
                    context["declaration"] = raw(m)
                else:
                    context["declaration"] = raw(m)
                t["members"].append(context)
                continue
            b = field(m, "body")
            signed = m.text[:b.start_byte-m.start_byte].decode().strip() if b else raw(m)
            member = {"kind": "case" if annotation(m, "Test") else "helper",
                      "name": raw(field(m, "name")), "lines": lines(m), "signature": signed,
                      "annotations": [raw(a) for a in annotations(m)], "steps": steps(b) if b else []}
            params = children(field(m, "parameters"))
            member["arity"] = len(params)
            member["variadic"] = bool(params and params[-1].type == "spread_parameter")
            member["calls"] = calls_in(b) if b else []

            if member["kind"] == "case":
                member["ignore"] = ignore.copy()
                if a := annotation(m, "Ignore"):
                    member["ignore"].append(raw(a))
            t["members"].append(member)

    for n in children(root):
        if n.type in TYPES:
            read_type(n)
    # Independent full-tree discovery also catches annotations hidden in nested
    # local or anonymous classes that the class-member traversal did not visit.
    def visit(n):
        yield n
        for c in n.named_children:
            yield from visit(c)
    declared = {tuple(lines(n)) for n in visit(root)
                if n.type == "method_declaration" and annotation(n, "Test")}
    translated = {tuple(m["lines"]) for t in types for m in t["members"] if m["kind"] == "case"}
    if declared != translated:
        raise ValueError(f"Incomplete test discovery in {path}: {declared ^ translated}")
    return {"revision": REV, "source": "Mage.Tests/src/test/java/" + path.relative_to(java_root).as_posix(),
            "imports": imports, "types": types}, package


# A sequence needs a running game, an in-game decision (or distinct
# scheduled observation points), and upstream evidence of the result.
ACTIONS = set("""
activateAbility activateManaAbility attack attackSkip block blockSkip castSpell concede
playLand aiPlayPriority aiPlayStep setChoice setChoiceAmount setModeChoice addTarget
addTargetAmount setPayment mulligan scry discardBottom
""".split())
PLATFORM = "org.mage.test.serverside.base."
EXCLUDED = ("org.mage.test.rollback.", "org.mage.test.testapi.", "org.mage.test.performance.",
            "org.mage.test.serverside.performance.", "org.mage.test.serverside.tournament.",
            "org.mage.test.dialogs.", "org.mage.test.load.")
# These fixtures drive the game as a vehicle for an infrastructure check.
# E.g. casting a spell solely to check the rendered game-log text.
INFRASTRUCTURE = {
    "org.mage.test.utils.GameLogPlayerNamesTest",
    "org.mage.test.serverside.DatabaseBigQueryPerformanceTest",
    "org.mage.test.serverside.TokenImagesTest", "org.mage.test.serverside.CardIconsTest",
    "org.mage.test.serverside.PlayableEmblemsTest", "org.mage.test.serverside.cheats.LoadCheatsTest",
    "org.mage.test.AI.basic.GameStatePerformanceTest", "org.mage.test.AI.basic.SimulationRollbackAITest",
    "org.mage.test.AI.basic.SimulationStabilityAITest", "org.mage.test.AI.basic.TestFrameworkCanPlayAITest",
}


def families(units):
    types = {t["type"]: (t, unit, pkg) for unit, pkg in units for t in unit["types"]}
    def parent(c):
        t, unit, pkg = types[c]
        base = t["base"]
        if not base:
            return None
        choices = [base, pkg + "." + base]
        for imp in unit["imports"]:
            target = imp.removeprefix("import ").removesuffix(";")
            if target.endswith("." + base):
                choices.append(target)
            if target.endswith(".*"):
                choices.append(target[:-1] + base)
        return next((p for p in choices if p in types), None)
    chains = {}
    for c in types:
        chain = []
        p = c
        while p and not p.startswith(PLATFORM):
            chain.append(p)
            p = parent(p)
        chains[c] = chain
    return types, chains


def select(units):
    types, chains = families(units)
    methods = {}
    for c, (t, _, _) in types.items():
        for m in t["members"]:
            if m["kind"] in {"case", "helper"}:
                methods.setdefault((c, m["name"]), []).append(m)
    selected = []
    inventory = Counter()
    for c, (t, _, _) in types.items():
        chain = chains[c]
        if c in INFRASTRUCTURE or c.startswith(EXCLUDED) or re.search(r"\babstract\s+class\b", t["header"]):
            continue
        seen = set()
        for owner in chain:
            for case in types[owner][0]["members"]:
                if case["kind"] != "case" or case["name"] in seen:
                    continue
                seen.add(case["name"])
                dependencies = set()
                calls = []
                def follow(context, m):
                    key = (context, m["lines"][0])
                    if key in dependencies:
                        return
                    dependencies.add(key)
                    for receiver, name, arity, args in m["calls"]:
                        calls.append((receiver, name, args))
                        # Dispatch local and inherited helpers in the concrete
                        # test fixture. Preserve a static helper's defining unit.
                        owners = chain if receiver in ("", "this", "super") else []
                        if receiver == "super":
                            owners = chains[context][1:]
                        if receiver not in ("this", "super"):
                            for imp in types[context][1]["imports"]:
                                path = imp.removeprefix("import ").removeprefix("static ").removesuffix(";")
                                if receiver and path.endswith("." + receiver):
                                    owners = [path]
                                if not receiver and imp.startswith("import static ") and path.endswith(("." + name, ".*")):
                                    owners = [*owners, path.rsplit(".", 1)[0]]
                        for host in owners:
                            targets = [target for target in methods.get((host, name), [])
                                       if arity == target["arity"] or
                                       target["variadic"] and arity >= target["arity"] - 1]
                            if targets:
                                for target in targets:
                                    if target["kind"] == "helper" and not host.startswith(PLATFORM):
                                        follow(host, target)
                                break
                follow(owner, case)
                for f in chain:
                    for m in types[f][0]["members"]:
                        if m["kind"] == "helper" and (m["name"] == f.split(".")[-1] or
                              any(re.match(r"@(?:org\.junit\.)?Before(?:Class)?\b", a) for a in m["annotations"])):
                            follow(f, m)
                direct = {n for r, n, _ in calls if r in ("", "this", "super")}
                mull = (".mulligan." in c and any(r and n == "run" for r, n, _ in calls)
                        and any(r and n == "mulligan" for r, n, _ in calls))
                if not mull and "execute" not in direct:
                    continue
                checks = {(args[1], args[2]) for r, n, args in calls if not r and n.startswith("check")
                          and len(args) == 3 and "PhaseStep." in args[2]}
                # An unprompted turn can still be the subject of a play test.
                # Include multi-turn fixtures observing play (e.g. token
                # creation / forced attacks), but exclude static mana queries.
                later = any(n in {"setStopAt", "setStopOnTurn"} and args and args[0].isdecimal()
                            and int(args[0]) > 1 for _, n, args in calls)
                board_observations = {"assertLife", "assertLostTheGame", "assertWonTheGame",
                                      "assertTapped", "assertDamageReceived", "assertPermanentCount",
                                      "assertHandCount", "assertGraveyardCount", "assertTokenCount",
                                      "assertPowerToughness", "assertCounterCount"}
                if not (mull or direct & ACTIONS or len(checks) >= 2 or
                        direct & {"checkAttackers", "checkBlockers"} or later and direct & board_observations):
                    continue
                blockers = list(dict.fromkeys(f for f, _ in sorted(dependencies) if f not in chain))
                # Nested mulligan helpers carry the deck setup and callbacks.
                if mull:
                    blockers.extend(f for f in types if f.startswith("org.mage.test.mulligan.MulliganTestBase."))
                fixture_names = chain + [f for f in blockers if f not in chain]
                ignore = list(dict.fromkeys(t["ignore"] + case["ignore"]))
                selected.append((c, owner, case, fixture_names, ignore, dependencies))
                inventory["inherited" if c != owner else "declared"] += 1
                inventory["ignored"] += bool(ignore)
    return types, selected, inventory


def reason(case, ignores, types, deps):
    if ignores:
        return "Upstream ignore: " + " / ".join(ignores)
    if any("expected" in a or "timeout" in a for a in case["annotations"]):
        return "XMage exception or timeout contract"
    cards = []
    for c, line in sorted(deps):
        for m in types[c][0]["members"]:
            if m["kind"] not in {"case", "helper"} or m["lines"][0] != line:
                continue
            for s in m["steps"]:
                name = s.get("give")
                if isinstance(name, str) and name not in CARDS:
                    cards.append(name)
    if cards:
        return "Missing card definition: " + cards[0]
    for s in case["steps"]:
        alias = s.get("give")
        if isinstance(alias, dict) and "ref" in alias:
            return "Requires the scripted card binding " + alias["ref"]

    for s in case["steps"]:
        if "call" in s:
            return "Requires upstream helper " + s["call"]
        if "check" in s:
            return "Requires scheduled check " + s["check"]
        if "control" in s:
            return "Requires the upstream " + s["control"] + " control flow"
        if "cast" in s:
            return "Requires the XMage scheduled casting and target choices"
        if "attackWith" in s or "attemptToBlock" in s:
            return "Requires replay of the complete attack and block declarations"
    return "Requires the upstream fixture and scheduled choices to be replayed in full"

SEATS = {"A": "Alice", "B": "Bob", "C": "Charlie", "D": "Dana", "E": "Eve"}
PHASES = {"PRECOMBAT_MAIN": "first main", "POSTCOMBAT_MAIN": "second main", "END_TURN": "end step",
          "END_COMBAT": "end of combat", "BEGIN_COMBAT": "beginning of combat"}
ZONES = {"EXILED": "exile", "COMMAND": "command zone"}


def seat(x):
    return x["player"] if isinstance(x, dict) and "player" in x else x


def instruction(s):
    op, *a = s
    if op == "Given cards in zone" and 3 <= len(a) <= 5:
        d = {"give": a[2], "to": seat(a[1]), "in": a[0]}
        if len(a) >= 4:
            d["count"] = a[3]
        if len(a) == 5:
            d["tapped"] = a[4]
        return d
    if op == "When declare attackers" and 3 <= len(a) <= 4:
        d = {"turn": a[0], "player": seat(a[1]), "attackWith": a[2]}
        if len(a) == 4:
            d["defender"] = a[3]
        return d
    if op == "When attempt block" and len(a) == 4:
        return {"turn": a[0], "player": seat(a[1]), "attemptToBlock": a[3], "with": a[2]}
    timed = {"When cast spell": "cast", "When play land": "playLand",
             "When activate ability": "activate", "When activate mana ability": "activateManaAbility"}
    if op in timed and len(a) >= 4:
        d = {"turn": a[0], "at": a[1], "player": seat(a[2]), timed[op]: a[3]}
        extra = a[4:]
        if op == "When cast spell" and len(extra) == 1 and isinstance(extra[0], bool):
            d["waitForResolution"] = extra[0]
        elif op == "When cast spell" and len(extra) == 1 and (
                isinstance(extra[0], str) or isinstance(extra[0], dict) and "player" in extra[0]):
            d["target"] = extra[0]
        elif op == "When cast spell" and len(extra) == 2 and isinstance(extra[1], bool):
            d.update(target=extra[0], waitForResolution=extra[1])
        elif extra:
            d["options"] = extra
        return d
    if op == "When stop at" and len(a) == 2:
        return {"stopAt": {"turn": a[0], "step": a[1]}}
    if op == "When run scheduled game" and not a:
        return {"run": True}
    if op == "Given starting life" and len(a) == 2:
        return {"startingLife": seat(a[0]), "amount": a[1]}
    if op == "Given strict choices" and len(a) == 1:
        return {"strictChoices": a[0]}
    if op == "Given skip initial shuffle" and not a:
        return {"shuffleBeforePlay": False}
    if op in ("Given empty library", "Given empty hand") and len(a) == 1:
        return {"empty": op.split()[-1], "of": seat(a[0])}
    if op == "Assign divided amount":
        if len(a) == 3:
            return {"player": seat(a[0]), "assignTo": a[1], "amount": a[2]}
        if len(a) == 2 and a[1] == {"expression": "TestPlayer.TARGET_SKIP"}:
            return {"player": seat(a[0]), "finishDivision": True}
        return {"call": "addTargetAmount", "arguments": a}
    if op in {"Choose response", "Choose target", "Choose mode"} and 2 <= len(a) <= 3:
        d = {"player": seat(a[0]), {"Choose response": "choose", "Choose target": "chooseTarget",
                                    "Choose mode": "chooseMode"}[op]: a[1]}
        if len(a) == 3:
            d["times"] = a[2]
        return d
    if op == "When wait for resolution" and len(a) >= 2:
        d = {"turn": a[0], "at": a[1], "waitForStack": True}
        if a[2:]:
            d["options"] = a[2:]
        return d
    if op == "Then life" and len(a) == 2:
        return {"expectLife": seat(a[0]), "equals": a[1]}
    counts = {"Then permanent count": "battlefield", "Then graveyard count": "graveyard",
              "Then exile count": "exile", "Then hand count": "hand", "Then library count": "library"}
    if op in counts and len(a) in (2, 3):
        if op == "Then exile count" and len(a) == 2 and not (isinstance(a[0], dict) and "player" in a[0]):
            # The two-argument overload can select a card name across owners.
            selector = "card" if isinstance(a[0], str) else "cardOrOwner"
            return {"expectCount": "exile", selector: a[0], "equals": a[1]}
        d = {"expectCount": counts[op], "player": seat(a[0])}
        if len(a) == 3:
            d["card"] = a[1]
        d["equals"] = a[-1]
        return d
    if op == "Then power and toughness" and len(a) >= 4:
        d = {"expectStats": a[1], "controller": seat(a[0]), "power": a[2], "toughness": a[3]}
        if a[4:]:
            d["options"] = a[4:]
        return d
    if op == "Then tapped" and len(a) == 2:
        return {"expectTapped": a[0], "equals": a[1]}
    if op in {"Then true", "Then false"} and len(a) in (1, 2):
        e = a[-1]
        if isinstance(e, dict) and e.get("read") == "isTapped" and not e["args"] and "on" in e:
            d = {"expectTapped": e["on"], "equals": op == "Then true"}
        else:
            d = {"expect": e, "equals": op == "Then true"}
        if len(a) == 2:
            d["message"] = a[0]
        return d
    if op == "Let":
        d = {"let": a[1], "type": a[0]}
        if len(a) == 3:
            d["value"] = a[2]
        return d
    if op == "When check":
        if len(a) >= 4 and isinstance(a[3], dict) and "step" in a[3]:
            return {"turn": a[2], "at": a[3], "check": a[0], "label": a[1], "arguments": a[4:]}
        return {"check": a[0], "arguments": a[1:]}
    if op in {"Then", "Call"}:
        return {"assert" if op == "Then" else "call": a[0], "arguments": a[1:]}
    if op == "Invoke":
        return {"call": a[1], "on": a[0], "arguments": a[2:]}
    if op == "Upstream":
        return {"upstream": a[0], "source": a[1]}
    return {"assert" if op.startswith("Then ") else "operation": op, "arguments": a}


def pretty_values(x):
    if isinstance(x, list):
        return [pretty_values(y) for y in x]
    if isinstance(x, dict):
        if set(x) == {"zone"}:
            return ZONES.get(x["zone"], x["zone"].lower())
        if set(x) == {"step"}:
            return PHASES.get(x["step"], x["step"].replace("_", " ").lower())
        return {k: pretty_values(v) for k, v in x.items()}
    return x


def render(x, depth=0):
    # One line per ordinary play. Multi-step callbacks and helpers get their
    # own indentation. The result remains standard JSON.
    line = compact(x)
    if not isinstance(x, (list, dict)) or len(line) <= 155 and not (
            isinstance(x, list) and any(isinstance(y, dict) for y in x)):
        return line
    pad = "  " * depth
    if isinstance(x, list):
        return "[\n" + ",\n".join(pad + "  " + render(y, depth+1) for y in x) + "\n" + pad + "]"
    return "{\n" + ",\n".join(pad + "  " + compact(k) + ": " + render(v, depth+1)
                                for k, v in x.items()) + "\n" + pad + "}"


def generate(units):
    types, cases, counts = select(units)
    used = sorted({f for _, _, _, fs, _, _ in cases for f in fs})
    docs = {}
    needed = {dep for *_, dependencies in cases for dep in dependencies}
    # Include lifecycle hooks and enclosing fixtures for parameterized helpers.
    for c in used:
        t, unit, _ = types[c]
        context = []
        for m in t["members"]:
            if m["kind"] == "context":
                context.append({k:v for k,v in m.items() if k != "kind"})
            elif m["kind"] == "helper" and ((c, m["lines"][0]) in needed or
                       ".MulliganTestBase." in c or m["annotations"] and any(
                       re.search(r"@(org\.junit\.)?(After|Before)", a) for a in m["annotations"])):
                context.append({"helper":m["signature"], "lines":m["lines"], "steps":m["steps"]})
        doc = {"class": c, "source": {"repository":"magefree/mage","revision":REV,"file":unit["source"]},
               "tests":[], "base":t["header"]}
        if context:
            doc["context"] = context
        # Only non-platform imports can identify user-defined helpers by an
        # unqualified name. All platform symbols resolve at the cited revision.
        links = [imp for imp in unit["imports"] if "org.mage.test." in imp]
        if links:
            doc["imports"] = links
        docs[c] = doc
    for c, owner, m, fixtures, ignores, deps in cases:
        case = {"name":m["name"], "lines":m["lines"]}
        if c != owner:
            case["definedIn"] = owner
        if len(fixtures) > 1:
            case["uses"] = fixtures[1:]
        annotations = [a for a in m["annotations"] if a != "@Test"]
        if annotations:
            case["annotations"] = annotations
        if ignores:
            case["upstreamIgnore"] = ignores
        case["steps"] = m["steps"]
        def replay_doc(key):
            return {**docs[key], "context": pretty_values(docs[key].get("context", []))}
        if replay_case(replay_doc(c), pretty_values(case), [replay_doc(f) for f in case.get("uses", [])]) is None:
            case["skip"] = reason(m, ignores, types, deps)
        docs[c]["tests"].append(case)
    files = {}
    index = []
    for c, doc in docs.items():
        key = c.removeprefix("org.mage.test.").replace(".", "/") + ".json"
        payload = render(pretty_values(doc)) + "\n"
        files[Path("suite") / key] = payload
        index.append([key, len(doc["tests"]), hashlib.sha256(payload.encode()).hexdigest()])
    manifest = {"format": 1, "repository":"https://github.com/magefree/mage", "revision":REV,
                "inputSha256":MODULE_SHA256, "total":len(cases), **counts, "files":index}
    files[Path("manifest.json")] = render(manifest) + "\n"
    return files, len(cases), counts


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("module", type=Path, help="Mage.Tests directory of the pinned checkout")
    ap.add_argument("--check", action="store_true", help="compare generated JSON without writing")
    args = ap.parse_args()
    module = args.module.resolve()
    src = module / "src/test/java"
    if not src.is_dir():
        ap.error("missing src/test/java in the specified module")
    digest = hashlib.sha256()
    for p in sorted(module.rglob("*")):
        if p.is_file() and "target" not in p.relative_to(module).parts:
            digest.update(p.relative_to(module).as_posix().encode() + b"\0" + hashlib.sha256(p.read_bytes()).digest())
    if digest.hexdigest() != MODULE_SHA256:
        ap.error("module differs from the pinned, clean XMage source")
    parser = Parser(Language(tree_sitter_java.language()))
    units = [read_unit(parser, p, src) for p in sorted(src.rglob("*.java"))]
    files, total, counts = generate(units)
    extra = {p.relative_to(DEST) for p in (DEST / "suite").rglob("*.json")} - files.keys()
    if extra:
        if args.check:
            raise ValueError(f"Unexpected generated files: {sorted(extra)}")
        old = json.loads((DEST / "manifest.json").read_bytes())
        known = {Path("suite") / f: h for f, _, h in old["files"]}
        for rel in extra:
            if hashlib.sha256((DEST / rel).read_bytes()).hexdigest() != known.get(rel):
                raise ValueError(f"Unexpected or modified file: {rel}")
    for rel, data in files.items():
        path = DEST / rel
        if args.check:
            if not path.exists() or path.read_bytes() != data.encode():
                raise ValueError(f"Missing or changed fixture: {path}")
        elif not path.exists() or path.read_bytes() != data.encode():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data.encode())
    for rel in extra:
        (DEST / rel).unlink()
    print(f"{len(units)} Java units; {total} play sequences; {dict(counts)}")


if __name__ == "__main__":
    main()
