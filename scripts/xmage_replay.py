"""Translate complete play scripts. No expected board state is used as setup."""
import re
from collections import Counter
from itertools import groupby

PLAYERS = {"Alice": "one", "Bob": "two"}
STEPS = {"untap": "untap", "upkeep": "upkeep", "draw": "draw", "first main": "precombatMain",
         "beginning of combat": "beginCombat", "declare attackers": "attackers",
         "declare blockers": "blockers", "first combat damage": "firstDamage", "combat damage": "damage", "end of combat": "endCombat",
         "second main": "postcombatMain", "end step": "endStep", "cleanup": "cleanup"}
ZONES = {"battlefield", "hand", "library", "graveyard", "exile", "command zone"}
# Checked against the compiled Lean catalogue by the test driver.
CARDS = set(("Jayemdae Tome|Void Winnower|Blaze|Blizzard Specter|Subtle Strike|Preordain|Alaborn Trooper|Barbtooth Wurm|Canopy Gorger|Devilthorn Fox|Khenra Eternal|Firemind's Foresight|Windshaper Planetar|Invasion of Belenon|Confiscate|Explosive Impact|Plateau|Ghostly Prison|Propaganda|Divine Visitation|Dragon Fodder|Anointed Procession|Angelic Destiny|Demonic Vigor|Dryad Sophisticate|Disfigure|Strangleroot Geist|Cower in Fear|Kitchen Finks|Wurmcoil Engine|Master Thief|Accorder's Shield|Holy Strength|Daybreak Coronet|Demystify|Ghostfire Blade|Alpha Myr|Primal Clay|Tarmogoyf|Clear a Path|Llanowar Elves|Turn to Frog|Public Execution|Chalice of the Void|Mental Misstep|Meddling Mage|Isamaru, Hound of Konda|Alms Collector|Counsel of the Soratami|Spirit of the Labyrinth|Brilliant Plan|Quick Study|Jace's Ingenuity|Thought Reflection|Blood Scrivener|"
             "Deadbridge Goliath|Embalmer's Tools|Impelled Giant|Hurloon Minotaur|Feast of the Victorious Dead|Fanatical Firebrand|Vivien, Arkbow Ranger|Morbid Plunder|Willow Geist|Bojuka Bog|Desecrated Tomb|Memory Lapse|Dissipate|Glimpse of Nature|Benalish Knight|Otherworldly Journey|Panharmonicon|Soul Warden|Devout Monk|Radiant Fountain|"
             "Disciplined Duelist|Hill Giant|Murder|Flame Spill|Darksteel Myr|Typhoid Rats|Archangel of Thune|Pillarfield Ox|Safe Passage|Ethereal Haze|"
             "Helm of Awakening|Thalia, Guardian of Thraben|Trinisphere|Arcane Melee|Flow of Ideas|"
             "Manabarbs|Lightning Elemental|Ball Lightning|Mana Leak|Forest|Island|Swamp|Mountain|Plains|Grizzly Bears|Giant Growth|Silvercoat Lion|"
             "Crucible of Worlds|Azusa, Lost but Seeking|Balduvian Bears|"
             "Act of Treason|Blood Moon|Urborg, Tomb of Yawgmoth|Animate Land|Ovinize|Magus of the Moon|Canopy Vista|Chromatic Lantern|Savannah Lions|Runeclaw Bear|Kalonian Tusker|Centaur Courser|Giant Spider|Alpine Grizzly|Palace Guard|Noble Stand|"
             "Lithoform Engine|Prodigal Pyromancer|Twincast|Counterspell|Griselbrand|Craw Wurm|Suntail Hawk|Elite Vanguard|Glory Seeker|Steadfast Guard|Armored Warhorse|"
             "Siege Mastodon|Drannith Magistrate|Panglacial Wurm|Forgotten Sentinel|Deathcap Glade|"
             "Blackcleave Cliffs|Razorverge Thicket|Fiery Emancipation|Cloudshift|Lightning Bolt|Shock|Cancel|Finishing Blow|Kindled Fury|"
             "Goblin Piker|Anaba Bodyguard|Dragon's Eye Sentry|Mogg Flunkies|Ember Beast|Orcish Conscripts|"
             "Crash Through|Basri's Solidarity|Burn Bright|Exquisite Blood|Memnite|Child of Night|Ageless Entity|Dosan's Oldest Chant|Tine Shrike|Scryb Sprites|Raging Goblin|Hunted Ghoul|Deathbloom Thallid|Juggernaut|Wall of Tanglecord|Prized Unicorn|Bog Wraith|Joraga Invocation|Trap Runner|Somberwald Alpha|Slither Blade|Somberwald Dryad|Yavimaya Wurm|Jace Beleren|Jace, Memory Adept|Widespread Panic|Untamed Wilds|Aven Mindcensor").split("|"))


# Argument order and overloads follow the upstream test API. More specialized
# operations retain their original symbol so they can acquire semantics later.
FIXTURE_OPERATIONS = {
    "addCard": "Given cards in zone", "setLife": "Given starting life",
    "setStrictChooseMode": "Given strict choices", "skipInitShuffling": "Given skip initial shuffle",
    "removeAllCardsFromLibrary": "Given empty library", "removeAllCardsFromHand": "Given empty hand",
    "attack": "When declare attackers", "block": "When attempt block",
    "castSpell": "When cast spell", "playLand": "When play land", "activateAbility": "When activate ability",
    "activateManaAbility": "When activate mana ability", "waitStackResolved": "When wait for resolution",
    "setChoice": "Choose response", "addTarget": "Choose target", "addTargetAmount": "Assign divided amount", "setModeChoice": "Choose mode",
    "setStopAt": "When stop at", "execute": "When run scheduled game",
    "assertLife": "Then life", "assertPermanentCount": "Then permanent count",
    "assertHandCount": "Then hand count", "assertLibraryCount": "Then library count",
    "assertExileCount": "Then exile count", "assertGraveyardCount": "Then graveyard count",
    "assertPowerToughness": "Then power and toughness", "assertTapped": "Then tapped",
    "assertManaOptions": "Then mana options include",
}


class Unsupported(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise Unsupported(reason)


def expected_integer(value):
    if type(value) is int:
        return value
    # Java int expressions with literal additions/subtractions and no overflow.
    if isinstance(value, dict) and set(value) == {"expression"} and isinstance(value["expression"], str):
        expr = value["expression"]
        literal = r"(?:0|[1-9][0-9]{0,9})"
        if re.fullmatch("-" + literal, expr):
            n = int(expr)
            require(n >= -(2**31), "out-of-range Java int literal")
            return n
        if re.fullmatch(literal + r"(?: *[+-] *" + literal + r")+", expr):
            tokens = re.findall(r"[0-9]+|[+-]", expr)
            result = int(tokens[0])
            require(result < 2**31, "out-of-range Java int literal")
            for op, number in zip(tokens[1::2], tokens[2::2]):
                operand = int(number)
                result += operand if op == "+" else -operand
                require(operand < 2**31 and -2**31 <= result < 2**31, "out-of-range Java int expression")
            return result
    raise Unsupported("unsupported integer assertion expression")


def player(name):
    require(isinstance(name, str) and name in PLAYERS, f"unknown player {name}")
    return PLAYERS[name]


def point(turn, step):
    require(type(turn) is int and turn > 0 and isinstance(step, str) and step in STEPS,
            f"unsupported checkpoint {turn}, {step}")
    return dict(turn=turn, step=STEPS[step])


def zone(name, who):
    if name in ("hand", "library", "graveyard"):
        return {name: {"owner": who}}
    require(name in ("battlefield", "exile", "command zone"), f"unsupported zone {name}")
    return "command" if name == "command zone" else name


def fixture_state():
    # Both copies of the pinned RB Aggro.dck contain 71 identical Mountains.
    return {"cards": [dict(printed="Mountain", owner=p, place="library", position=i)
                      for p in PLAYERS.values() for i in range(71)]}


def named_target(value, name):
    if isinstance(value, dict) and set(value) == {"player"}:
        return {"player": {"who": player(value["player"])}}
    return {"card": {"name": name(value)}}


def hand_play(step, name):
    keys = set(step)
    if keys == {"player", "playLand"}:
        return {"playLand": dict(actor=player(step["player"]), card=name(step["playLand"]))}
    if keys in ({"player", "cast"}, {"player", "cast", "target"}):
        return {"cast": dict(actor=player(step["player"]), card=name(step["cast"]),
                             target=named_target(step["target"], name) if "target" in step else None)}
    if keys == {"player", "activate", "options"} and isinstance(step["activate"], str):
        opts = step["options"]
        if step["activate"] in ("{T}: Target unblocked attacking creature becomes blocked", "{T}, Sacrifice", "Scavenge") and isinstance(opts, list) and len(opts) == 1:
            return {"activateText": dict(actor=player(step["player"]), cue=step["activate"],
                                         targets=[named_target(step["options"][0], name)])}
        equip = re.fullmatch(r"Equip \{([0-9]+)\}", step["activate"])
        if equip and isinstance(step["options"], list) and len(step["options"]) == 1:
            return {"equip": dict(actor=player(step["player"]), generic=int(equip[1]), target=name(step["options"][0]))}
        match = re.fullmatch(r"\{T\}: \{this\} deals ([1-9][0-9]*) damage", step["activate"])
        if match and isinstance(opts, list) and len(opts) == 1 and isinstance(opts[0], dict) and set(opts[0]) == {"player"}:
            return {"activateTapDamage": dict(actor=player(step["player"]), amount=int(match[1]),
                                              target=player(opts[0]["player"]))}
    if keys == {"player", "activate"} and isinstance(step["activate"], str):
        if step["activate"] in ("+1: Distribute", "Tap an untapped red creature you control other than"):
            return {"activateText": dict(actor=player(step["player"]), cue=step["activate"], targets=[])}
        if step["activate"].startswith("Play "):
            return {"playLand": dict(actor=player(step["player"]), card=name(step["activate"][5:]))}
        match = re.fullmatch(r"Pay ([1-9][0-9]*) life: Draw", step["activate"])
        if match:
            return {"activateLifeDraw": dict(actor=player(step["player"]), life=int(match[1]))}
    return None


def move_spec(step, name):
    require(isinstance(step, dict), "expected a move")
    if set(step) == {"move"}:
        return {"exact": {"move": step["move"]}}
    if set(step) == {"pass"}:
        move = {"act": dict(actor=player(step["pass"]), action="pass", payment=dict(taps=[], spent=[]))}
        return {"exact": {"move": move}}
    return hand_play(step, name)


def advance(destination, combat, explore=False):
    return {"advance": dict(destination=destination, combat=combat, unrecordedChoices=explore)}


def scheduled_steps(plays, stop, explore, division_answer=None):
    # XMage registers plays in advance, sometimes out of order. Preserve
    # registration order at a shared time. Lean receives an ordinary sequence.
    turn_steps = list(STEPS.values())

    def when(time):
        return time["turn"], turn_steps.index(time["step"])

    for _, group in groupby(sorted(plays, key=lambda e: when(e[0])), key=lambda e: when(e[0])):
        entries = list(group)
        time = entries[0][0]
        require(when(time) <= when(stop), "action scheduled after the stop")
        declarations = [e for e in entries if e[1] in ("attackers", "blockers")]
        if declarations:
            _, kind, actor, _ = declarations[0]
            require(all((e[1], e[2]) == (kind, actor) for e in declarations), "mixed declaring players")
            values = [e[3] for e in declarations]
            yield advance({"atStep": {"time": time}}, "decline", explore)
            confirmations = [e for e in entries if e[1] == "combatPayment"]
            if kind == "attackers" and any(isinstance(v, dict) for v in values):
                require(not confirmations, "unsupported directed attack with explicit cost choices")
                default = {"player": {"who": "two" if actor == "one" else "one"}}
                yield {"attackDefenders": dict(actor=actor, attacks=[
                    v if isinstance(v, dict) else dict(creature=v, defender=default) for v in values])}
            elif confirmations:
                require(kind == "attackers" and len(values) == 1 and all(e[2] == actor for e in confirmations),
                        "ambiguous queued attack payments")
                yield {"attackWithCosts": dict(actor=actor, name=values[0], confirmations=[e[3] for e in confirmations])}
            else:
                yield {kind: {"actor": actor, ("names" if kind == "attackers" else "pairs"): values}}
        for index, (_, kind, actor, cmd) in enumerate(entries):
            if kind in ("quiet", "castWait"):
                yield advance({"quiet": {"time": time}}, "decline", explore)
            if kind == "scriptedChoice":
                yield cmd
            if kind == "copyChoice":
                require(index == len(entries) - 1, "later play at the same time as a pending copy choice")
                yield cmd
            if kind in ("play", "check"):
                yield advance({"priority": dict(time=time, player=actor)}, "decline", explore)
                yield {"play": {"move": cmd}} if kind == "play" else cmd
    if division_answer:
        yield {"answerDivision": dict(deadline=stop, **division_answer)}
    # XMage checks its UNTAP stop before running that turn's untap actions.
    kind = "atStep" if stop["step"] == "untap" else "quiet"
    yield advance({kind: {"time": stop}}, "decline", explore)


def rejected_cast(steps, pending, stop):
    """Recognize an execute/fail/catch assertion naming the sole attempted cast."""
    require(len(pending) == 1, "ambiguous action in expected failure")
    time, kind, actor, move = pending[0]
    require(kind == "play" and set(move) == {"cast"}, "expected a scheduled cast")
    cast = move["cast"]
    cue = "Cast " + cast["card"]
    target = cast["target"]
    if target is not None:
        require(set(target) == {"player"}, "unsupported failure target")
        cue += "$targetPlayer=" + {"one": "PlayerA", "two": "PlayerB"}[target["player"]["who"]]
    fail = {"call": "fail", "on": {"ref": "Assert"}}
    match steps:
        case ["try", {"do": [{"run": True}, after]}, "catch (Throwable e)",
              {"do": [{"control": "if", "parts": [condition, {"do": [wrong_error]}]}]}]:
            require(after == {**fail, "arguments": ["must throw exception on execute"]}
                    and condition == f'if (!e.getMessage().contains("{cue}"))'
                    and wrong_error == {**fail, "arguments": [
                        {"expression": '"must not have throw error about bad targets, but got:\\n" + e.getMessage()'}]},
                    "unrecognized exception assertion")
        case _:
            raise Unsupported("unsupported exception control flow")
    require((time["turn"], list(STEPS.values()).index(time["step"])) <=
            (stop["turn"], list(STEPS.values()).index(stop["step"])), "cast scheduled after the stop")
    # execute() terminates at the rejection. Subsequent observations refer to that position.
    return [advance({"priority": dict(time=time, player=actor)}, "decline"),
            {"expectLegal": dict(move=move, expected=False)}]


def zone_change_check(args, additions):
    require(isinstance(args, list) and len(args) == 5 and isinstance(args[0], str),
            "unsupported scheduled callback")
    _, turn, step, actor, callback = args
    require(isinstance(actor, dict) and set(actor) == {"player"} and isinstance(callback, dict)
            and set(callback) == {"do", "parameters"} and callback["parameters"] == "(String info, Player player, Game game)"
            and isinstance(callback["do"], list) and len(callback["do"]) == 1, "unsupported callback body")
    check = callback["do"][0]
    require(isinstance(check, dict) and set(check) == {"check", "arguments"}
            and check["check"] in ("checkZCCNormalPermanent", "checkZCCNormalCardInHand"),
            "unsupported zone-change callback")
    permanent = check["check"] == "checkZCCNormalPermanent"
    args = check["arguments"]
    require(isinstance(args, list) and len(args) == (6 if permanent else 5)
            and args[:3] == [{"ref": n} for n in ("info", "player", "game")]
            and isinstance(args[3], str) and all(type(n) is int and n >= 0 for n in args[4:]),
            "unsupported zone-change assertion")
    name = args[3]
    require([c["place"] for c in additions if c["printed"] == name] == ["hand"],
            "zone-change assertion needs a unique card initially in hand")
    who = player(actor["player"])
    cmd = {"zoneChangeCount": dict(name=name, zone=zone("battlefield" if permanent else "hand", who),
                                   cardCount=args[-1], permanentCount=args[4] if permanent else None)}
    return point(turn, step), "check", who, cmd


def scry_bottom_names(value, constants, name):
    if value == {"expression": "TestPlayer.TARGET_SKIP"}:
        return []
    if isinstance(value, dict) and set(value) == {"expression"}:
        parts = re.split(r'\s*\+\s*"\^"\s*\+\s*', value["expression"])
        require(all(re.fullmatch(r"\w+", part) and part in constants for part in parts),
                "unsupported scry selection expression")
        return [name(constants[part]) for part in parts]
    return [name(part) for part in name(value, require_definition=False).split("^")]


def compile_script(case, constants, fixture, zone_checks=False, battle_checks=False, scry_fixture=False):
    start = None if fixture else case["start"]
    additions, life, empty = [], {}, set()
    pending, result = [], []
    emblems, initial_checks = [], []
    stop = None
    ran = ordered = strict = False
    queued_cast_target = False
    division_answer = None
    mode_queue_closed = False

    def name(v, *, require_definition=True):
        if isinstance(v, dict) and set(v) == {"ref"} and isinstance(v["ref"], str):
            v = constants.get(v["ref"])
        require(isinstance(v, str), "unresolved card name")
        if fixture and require_definition:
            require(v in CARDS, f"missing card definition: {v}")
        return v

    constants = dict(constants)
    steps = iter(case["steps"])
    for s in steps:
        require(isinstance(s, dict), "invalid play instruction")
        k = set(s)
        if fixture and k == {"let", "type", "value"} and s["type"] == "String" and isinstance(s["value"], str):
            require(isinstance(s["let"], str) and s["let"] not in constants, "ambiguous local string binding")
            constants[s["let"]] = s["value"]
            continue
        if fixture and not ran and {"give", "to", "in"} <= k <= {"give", "to", "in", "count", "tapped"}:
            card, who, where = name(s["give"]), player(s["to"]), s["in"]
            count, tapped = expected_integer(s.get("count", 1)), s.get("tapped", False)
            require(type(count) is int and count > 0 and type(tapped) is bool, "invalid cards or tapped flag")
            require(isinstance(where, str) and where in ZONES and (not tapped or where == "battlefield"), "unsupported setup zone")
            place = {"battlefield": {"controller": who}} if where == "battlefield" else (
                "command" if where == "command zone" else where)
            # XMage's pregame CardUtil.putCardOntoBattlefieldWithEffects removes summoning sickness.
            initial = dict(printed=card, owner=who, place=place, tapped=tapped)
            # XMage GameState.getZoneChangeCounter defaults to one. GameImpl.cheat
            # adds the fixture cards directly to the player's starting hand.
            if zone_checks and where == "hand":
                initial["generation"] = 1
            if where == "battlefield":
                initial["controlledSinceTurnBegan"] = who
            additions.extend(initial.copy() for _ in range(count))
        elif zone_checks and not ran and k == {"call", "arguments"} and s["call"] == "runCode":
            pending.append(zone_change_check(s["arguments"], additions))
        elif fixture and not ran and k == {"call", "arguments"} and s["call"] == "addEmblem":
            args = s["arguments"]
            require(isinstance(args, list) and len(args) == 2 and isinstance(args[0], dict) and
                    set(args[0]) == {"player"} and isinstance(args[1], dict) and set(args[1]) == {"expression"},
                    "unsupported addEmblem arguments")
            match = re.fullmatch(r'new EmblemOfCard\(\s*CardRepository\.instance\.findCard\("([^"]+)", true\)\.createMockCard\(\)\s*\)',
                                 args[1]["expression"])
            require(match, "unsupported emblem definition")
            emblems.append(dict(player=player(args[0]["player"]), card=name(match[1])))
        elif fixture and not ran and k == {"expectCount", "player", "equals"} and s["expectCount"] == "hand":
            require(type(s["equals"]) is int, "unsupported initial hand assertion")
            who = player(s["player"])
            initial_checks.append({"zoneCount": dict(player=who, zone=zone("hand", who), cardName=None, count=s["equals"])})
        elif fixture and not ran and k == {"startingLife", "amount"} and type(s["amount"]) is int:
            # XMage initializes a player with zero pregame life to the normal total.
            life[player(s["startingLife"])] = s["amount"] or 20
        elif fixture and not ran and k == {"empty", "of"} and s["empty"] in ("hand", "library"):
            empty.add((player(s["of"]), s["empty"]))
        elif not ran and s == {"shuffleBeforePlay": False}:
            ordered = True
        elif k == {"strictChoices"} and type(s["strictChoices"]) is bool:
            strict = s["strictChoices"]
        elif fixture and k in ({"turn", "player", "attackWith"}, {"turn", "player", "attackWith", "defender"}):
            actor = player(s["player"])
            attacker = name(s["attackWith"])
            if "defender" in s and s["defender"] != {"player": "Bob" if actor == "one" else "Alice"}:
                attacker = dict(creature=attacker, defender=named_target(s["defender"], name))
            pending.append((point(s["turn"], "declare attackers"), "attackers", actor, attacker))
        elif fixture and k == {"turn", "player", "attemptToBlock", "with"}:
            pending.append((point(s["turn"], "declare blockers"), "blockers", player(s["player"]),
                            dict(attacker=name(s["attemptToBlock"]), blocker=name(s["with"]))))
        elif fixture and k == {"call", "arguments"} and s["call"] == "setChoiceAmount":
            args = s["arguments"]
            require(isinstance(args, list) and len(args) >= 3 and isinstance(args[0], dict)
                    and set(args[0]) == {"player"} and all(type(a) is int and a >= 0 for a in args[1:]),
                    "unsupported numeric choice queue")
            actor = player(args[0]["player"])
            require(pending and pending[-1][1:3] == ("blockers", actor), "unbound numeric choice queue")
            time = pending[-1][0]
            blocks = [b for t, kind, who, b in pending if (t, kind, who) == (time, "blockers", actor)]
            require(len({b["blocker"] for b in blocks}) == 1 and len({b["attacker"] for b in blocks}) == len(args)-1,
                    "unbound blocker damage amounts")
            damage = point(time["turn"], "combat damage")
            pending.append((damage, "scriptedChoice", actor, {"blockerAmounts": dict(time=damage, actor=actor,
                            blocker=blocks[0]["blocker"], amounts=args[1:])}))
        elif fixture and k == {"turn", "at", "waitForStack"} and s["waitForStack"] is True:
            pending.append((point(s["turn"], s["at"]), "quiet", None, None))
        elif fixture and k == {"turn", "at", "check", "label", "arguments"}:
            args = s["arguments"]
            require(isinstance(args, list) and args and isinstance(args[0], dict) and set(args[0]) == {"player"},
                    "unsupported scheduled check")
            who = player(args[0]["player"])
            if s["check"] == "checkPlayableAbility" and len(args) == 3 and isinstance(args[1], str) and type(args[2]) is bool:
                match = re.fullmatch(r"\{([0-9]+)\}, \{T\}: Copy target activated", args[1])
                equip = re.fullmatch(r"Equip \{([0-9]+)\}", args[1])
                if equip:
                    cmd = {"checkEquip": dict(actor=who, generic=int(equip[1]), expected=args[2])}
                elif match:
                    cmd = {"checkAbilityCopy": dict(actor=who, generic=int(match[1]), expected=args[2])}
                elif args[1].startswith("Play "):
                    move = {"playLand": dict(actor=who, card=name(args[1][5:]))}
                    cmd = {"expectLegal": dict(move=move, expected=args[2])}
                elif args[1].startswith("Cast "):
                    prefix = args[1][5:]
                    candidates = {card["printed"] for card in additions if card["printed"].startswith(prefix)}
                    if not candidates and prefix in CARDS:
                        candidates.add(prefix)
                    require(len(candidates) == 1, "castability label must identify exactly one fixture card")
                    cmd = {"checkCast": dict(actor=who, name=candidates.pop(), expected=args[2])}
                else:
                    raise Unsupported("unsupported activation description for playability check")
            elif (s["check"] in {"checkGraveyardCount", "checkExileCount", "checkPermanentCount"}
                  and len(args) == 3 and type(args[2]) is int and args[2] >= 0):
                where = {"checkGraveyardCount": "graveyard", "checkExileCount": "exile",
                         "checkPermanentCount": "battlefield"}[s["check"]]
                card = name(args[1], require_definition=False)
                require(card in CARDS or card == "Bat Token", "unsupported name in scheduled zone check")
                cmd = {"expect": {"observation": {"zoneCount": dict(player=who, zone=zone(where, who),
                    cardName=card, count=args[2])}}}
            elif s["check"] == "checkDamage" and len(args) == 3 and type(args[2]) is int and args[2] >= 0:
                cmd = {"inspectPermanent": dict(actor=who, name=name(args[1]), check={"damage": {"amount": args[2]}})}
            elif s["check"] == "checkLife" and len(args) == 2 and type(args[1]) is int:
                cmd = {"expect": {"observation": {"life": dict(player=who, amount=args[1])}}}
            else:
                raise Unsupported("unsupported scheduled check")
            time = point(s["turn"], s["at"])
            pending.append((time, "check", who, cmd))
        elif {"turn", "at"} <= k:
            request = {key: s[key] for key in k - {"turn", "at"}}
            # A final String constant has the same upstream overload as a literal target name.
            if fixture and set(request) == {"cast", "player", "options"}:
                opts = request.pop("options")
                if len(opts) == 2 and all(isinstance(o, str) for o in opts):
                    required = name(opts[1])
                    actor = player(request["player"])
                    pending.append((point(s["turn"], s["at"]), "check", actor, {"spellOnStack": {"name": required}}))
                else:
                    require(len(opts) == 1 and isinstance(opts[0], dict) and set(opts[0]) == {"ref"},
                            "unsupported casting options")
                request["target"] = name(opts[0])
            wait = fixture and "cast" in request and "waitForResolution" in request
            if wait:
                wait = request.pop("waitForResolution")
                require(type(wait) is bool, "unsupported resolution wait")
            if "activate" in request and isinstance(request["activate"], dict):
                request["activate"] = name(request["activate"], require_definition=False)
            play = hand_play(request, name)
            require(play is not None, f"unsupported scheduled instruction {sorted(k)}")
            pending.append((point(s["turn"], s["at"]), "play", player(s["player"]), play))
            if wait:
                pending.append((point(s["turn"], s["at"]), "castWait", None, None))
        elif (fixture and k == {"player", "chooseMode"} and len(pending) == 1
              and pending[0][1] == "attackers" and pending[0][3] == "Blizzard Specter"):
            turn_step, _, actor, attacker = pending[0]
            require(player(s["player"]) == actor and s["chooseMode"] in ("1", "2"),
                    "invalid combat damage trigger mode choice")
            time = point(turn_step["turn"], "combat damage")
            pending.append((time, "scriptedChoice", actor, {"triggerModes": dict(
                time=time, actor=actor, source=attacker, indices=[int(s["chooseMode"]) - 1])}))
        elif fixture and k == {"player", "chooseMode"}:
            require(len(pending) == 1, "mode queue needs one unambiguous cast")
            _, kind, actor, move = pending[0]
            require(kind == "play" and actor == player(s["player"]) and "cast" in move,
                    "mode queue needs a cast by its chooser")
            cast = move["cast"]
            # Only the one-paragraph modal spell currently in the replay catalogue.
            require(cast["card"] == "Subtle Strike", "unsupported modal paragraph")
            modes = cast.setdefault("modes", [[]])[0]
            answer = s["chooseMode"]
            if answer == {"expression": "TestPlayer.MODE_SKIP"}:
                require(0 < len(modes) < 2 and not mode_queue_closed, "unexpected end of mode choices")
                mode_queue_closed = True
            else:
                require(not mode_queue_closed and answer in ("1", "2"), "unsupported printed mode index")
                modes.append(int(answer) - 1)
        elif scry_fixture and k == {"player", "chooseTarget"} and pending:
            time, kind, actor, move = pending[-1]
            require(kind == "play" and actor == player(s["player"]) and move.get("cast", {}).get("card") == "Preordain",
                    "scry target queue needs the preceding Preordain cast")
            answer = dict(time=time, actor=actor, source=move["cast"]["card"],
                          toBottom=scry_bottom_names(s["chooseTarget"], constants, name), firstPlaced=None)
            pending.append((time, "scriptedChoice", actor, {"scryAnswer": answer}))
        elif (scry_fixture and k == {"player", "choose"} and pending and pending[-1][1] == "scriptedChoice"
              and "scryAnswer" in pending[-1][3]):
            answer = pending[-1][3]["scryAnswer"]
            require(answer["actor"] == player(s["player"]) and answer["firstPlaced"] is None, "extra scry order choice")
            answer["firstPlaced"] = name(s["choose"])
        elif (fixture and k == {"player", "chooseTarget"} and pending and pending[-1][1] == "play"
              and "playLand" in pending[-1][3] and pending[-1][3]["playLand"]["card"] == "Bojuka Bog"):
            time, _, actor, _ = pending[-1]
            target = named_target(s["chooseTarget"], name)
            require(player(s["player"]) == actor and "player" in target, "expected the land trigger's player target")
            pending.append((time, "scriptedChoice", actor, {"triggerPlayer": dict(time=time, actor=actor,
                source="Bojuka Bog", target=target["player"]["who"])}))
        elif fixture and k in ({"player", "assignTo", "amount"}, {"player", "finishDivision"}):
            require(pending and pending[-1][1] == "play" and player(s["player"]) == pending[-1][2],
                    "divided target queue needs its player's scheduled announcement")
            act = pending[-1][3].get("activateText", {})
            if act.get("cue") != "+1: Distribute":
                # These amounts remain in the TestPlayer queue until a resolving
                # instruction requests them. The upstream stop bounds the search.
                require(len(pending) == 1 and act.get("cue") == "{T}, Sacrifice" and "assignTo" in s and
                        type(s["amount"]) is int and s["amount"] > 0, "ambiguous queued division")
                if division_answer is None:
                    division_answer = dict(actor=player(s["player"]), shares=[])
                division_answer["shares"].append([named_target(s["assignTo"], name), s["amount"]])
                continue
            require(act.get("cue") == "+1: Distribute" and
                    sum(kind == "play" and actor == pending[-1][2] and
                        m.get("activateText", {}).get("cue") == act["cue"] for _, kind, actor, m in pending) == 1,
                    "unsupported or ambiguous divided target prompt")
            if "finishDivision" in s:
                require(s["finishDivision"] is True and "divisions" not in act, "unexpected end of divided targets")
                act["divisions"] = [[]]
            else:
                require(type(s["amount"]) is int and s["amount"] > 0 and act.get("divisions") != [[]],
                        "expected a positive share for the next target")
                act["targets"].append(named_target(s["assignTo"], name))
                act.setdefault("divisions", [[]])[0].append(s["amount"])
        elif (fixture and k == {"player", "choose"} and len(pending) == 1 and pending[0][1] == "play"
              and pending[0][3].get("activateText", {}).get("cue") == "Tap an untapped red creature you control other than"):
            activation = pending[0][3]["activateText"]
            require(player(s["player"]) == activation["actor"] and "tappedForCost" not in activation,
                    "ambiguous tap payment")
            activation["tappedForCost"] = [name(s["choose"])]
        elif fixture and k == {"player", "chooseTarget"} and pending:
            _, kind, actor, move = pending[-1]
            # This queue form is unambiguous for a single scheduled cast.
            # Multi-prompt and interleaved games need XMage's general choice queue.
            require(len(pending) == 1 and kind == "play" and actor == player(s["player"]) and
                    "cast" in move, "ambiguous queued target")
            cast = move["cast"]
            answer = s["chooseTarget"]
            if isinstance(answer, str) and "^" in answer:
                # TestPlayer consumes a caret-separated list in one target prompt.
                require(cast["card"] == "Morbid Plunder" and cast["target"] is None,
                        "unsupported multi-target prompt")
                targets = [named_target(part, name) for part in answer.split("^")]
                require(len(targets) <= 2, "too many targets for Morbid Plunder")
                cast["target"], cast["furtherTargets"] = targets[0], targets[1:]
            elif cast["target"] is None:
                cast["target"] = named_target(answer, name)
            else:
                require(cast["card"] == "Subtle Strike", "unsupported additional target queue")
                cast.setdefault("furtherTargets", []).append(named_target(answer, name))
            queued_cast_target = True
        elif (fixture and k == {"player", "choose"} and pending and pending[-1][1] in ("attackers", "combatPayment")
              and pending[-1][2] == player(s["player"])):
            time, _, actor, _ = pending[-1]
            source, answer = None, s["choose"]
            if type(answer) is not bool:
                source = name(answer)
                confirmation = next(steps, {})
                require(set(confirmation) == {"player", "choose"} and confirmation["player"] == s["player"]
                        and type(confirmation["choose"]) is bool, "expected confirmation after cost source")
                answer = confirmation["choose"]
            pending.append((time, "combatPayment", actor, dict(source=source, pay=answer)))
        elif fixture and k == {"player", "choose"} and isinstance(s["choose"], str) and re.fullmatch(r"X=(0|[1-9][0-9]*)", s["choose"]):
            # A wait inserted by the cast belongs after all casting choices.
            index = -2 if pending and pending[-1][1] == "castWait" else -1
            require(len(pending) >= -index, "X needs a preceding cast")
            _, kind, actor, move = pending[index]
            require(kind == "play" and actor == player(s["player"]) and "cast" in move and "x" not in move["cast"],
                    "X needs one preceding cast by its chooser")
            move["cast"]["x"] = int(s["choose"][2:])
        elif fixture and k == {"player", "choose"} and isinstance(s["choose"], (str, dict)) and pending:
            time, kind, actor, move = pending[-1]
            require(kind == "play" and actor == player(s["player"]) and "cast" in move,
                    "a named choice needs a preceding cast by its chooser")
            source = move["cast"]["card"]
            answer = name(s["choose"], require_definition=False)
            form = re.fullmatch(r"a (\d+)/(\d+) (?:(Wall) )?(?:(artifact) )?creature(?: with (flying|defender))?", answer)
            if form:
                power, toughness, wall, artifact, keyword = form.groups()
                cmd = {"formAnswer": dict(time=time, actor=actor, source=source,
                       stats={"power": int(power), "toughness": int(toughness)},
                       types=["artifact", "creature"] if artifact else ["creature"],
                       subtype=wall, keyword=keyword)}
            else:
                cmd = {"namedAnswer": dict(time=time, actor=actor, source=source, answer=answer)}
            pending.append((time, "scriptedChoice", actor, cmd))
        elif (battle_checks and k == {"player", "choose"} and type(s["choose"]) is bool and pending
              and pending[-1][1:3] == ("play", player(s["player"])) and "cast" in pending[-1][3]
              and "card" in (pending[-1][3]["cast"]["target"] or {})):
            time, _, actor, move = pending[-1]
            pending.append((time, "scriptedChoice", actor, {"castDefeated": dict(time=time, actor=actor,
                            battle=move["cast"]["target"]["card"]["name"], accept=s["choose"])}))
        elif fixture and k == {"player", "choose"} and s["choose"] is True and pending:
            time, kind, actor, move = pending[-1]
            require(kind == "play" and actor == player(s["player"]) and move.get("cast", {}).get("card") == "Twincast",
                    "unsupported resolving choice")
            target = next(steps, {})
            require(set(target) == {"player", "chooseTarget"} and target["player"] == s["player"],
                    "expected a single explicit new target")
            pending.append((time, "copyChoice", actor, {"chooseCopyTarget": dict(time=time, actor=actor,
                source=move["cast"]["card"], target=named_target(target["chooseTarget"], name))}))
        elif k == {"stopAt"} and isinstance(s["stopAt"], dict) and set(s["stopAt"]) == {"turn", "step"}:
            stop = point(**s["stopAt"])
        elif fixture and not ran and stop and k == {"control", "parts"} and s["control"] == "try":
            result.extend(rejected_cast(s["parts"], pending, stop))
            pending, stop, ran = [], None, True
        elif k == {"run"} and s["run"] is True and stop:
            require(not queued_cast_target or len(pending) == 1, "ambiguous queued target in a multi-action schedule")
            queued_cast_target = False
            mode_queue_closed = False
            require(division_answer is None or len(pending) == 1, "interleaved pending division")
            result.extend(scheduled_steps(pending, stop, fixture and not strict, division_answer))
            division_answer = None
            pending, stop, ran = [], None, True
        elif (ran or not fixture) and not pending and stop is None:
            if fixture and k == {"let", "type", "value"} and s["type"] == "Permanent":
                val = s["value"]
                require(isinstance(val, dict) and set(val) == {"permanent", "controlledBy"}, "unsupported binding")
                check = next(steps, {})
                require(set(check) in ({"expectTapped", "equals"}, {"expectTapped", "equals", "message"}) and
                        check["expectTapped"] == {"ref": s["let"]} and type(check["equals"]) is bool,
                        "unsupported use of permanent binding")
                result.append({"inspectPermanent": dict(actor=player(val["controlledBy"]), name=name(val["permanent"]),
                                                        check={"tapped": {"value": check["equals"]}})})
                continue
            if k == {"expectStats", "controller", "power", "toughness"}:
                result.append({"inspectPermanent": dict(actor=player(s["controller"]), name=name(s["expectStats"], require_definition=False),
                               check={"stats": dict(power=expected_integer(s["power"]), toughness=expected_integer(s["toughness"]))})})
                continue
            if battle_checks and k == {"assert", "arguments"} and s["assert"] == "assertBattle":
                args = s["arguments"]
                require(len(args) == 3 and all(isinstance(a, dict) and set(a) == {"player"} for a in args[:2]),
                        "unsupported battle assertion")
                result.append({"battle": dict(controller=player(args[0]["player"]), protector=player(args[1]["player"]),
                                               name=name(args[2]))})
                continue
            if scry_fixture and k == {"assert", "arguments"} and s["assert"] == "assertLibrary":
                args = s["arguments"]
                require(args and isinstance(args[0], dict) and set(args[0]) == {"player"}, "missing library owner")
                result.append({"expect": {"observation": {"libraryOrder":
                    dict(player=player(args[0]["player"]), names=[name(a) for a in args[1:]])}}})
                continue
            if fixture and k == {"assert", "arguments"} and s["assert"] == "assertTappedCount":
                args = s["arguments"]
                require(len(args) == 3 and type(args[1]) is bool and type(args[2]) is int and args[2] >= 0,
                        "unsupported tapped-count arguments")
                result.append({"tappedCount": dict(name=name(args[0]), tapped=args[1], count=args[2])})
                continue
            if fixture and k == {"assert", "arguments"} and s["assert"] == "assertEmblemCount":
                args = s["arguments"]
                require(len(args) == 2 and isinstance(args[0], dict) and set(args[0]) == {"player"} and
                        type(args[1]) is int, "unsupported command-object count")
                result.append({"expect": {"observation": {"commandObjects": dict(player=player(args[0]["player"]), count=args[1])}}})
                continue
            if fixture and k == {"assert", "arguments"} and s["assert"] == "assertNotSubtype":
                args = s["arguments"]
                require(len(args) == 2 and isinstance(args[1], dict) and set(args[1]) == {"expression"},
                        "unsupported subtype assertion")
                sub = re.fullmatch(r"SubType\.([A-Z]+)", str(args[1]["expression"]))
                require(sub, "unsupported subtype spelling")
                result.append({"inspectPermanent": dict(actor=None, name=name(args[0], require_definition=False),
                               check={"withoutSubtype": {"subtype": sub[1].capitalize()}})})
                continue
            if fixture and k in ({"expect","equals"},{"expect","equals","message"}) and isinstance(s["expect"], dict):
                expr = s["expect"]
                if (expr.get("read") == "equals" and s["equals"] is True
                        and isinstance(expr.get("args"), list) and len(expr["args"]) == 1):
                    string = expr.get("on", {})
                    read = string.get("on") if isinstance(string, dict) else None
                    if (isinstance(read, dict) and string.get("read") == "toString" and string.get("args") == []
                            and read.get("read") == "getManaAvailable" and read.get("args") == [{"ref": "currentGame"}]
                            and isinstance(read.get("on"), dict) and set(read["on"]) == {"player"}):
                        symbol = re.fullmatch(r"\[\{([WUBRG])\}\]", expr["args"][0]) if isinstance(expr["args"][0], str) else None
                        require(symbol, "unsupported available mana assertion")
                        color = dict(W="white", U="blue", B="black", R="red", G="green")[symbol[1]]
                        result.append({"singleManaAvailable": dict(actor=player(read["on"]["player"]), color=color)})
                        continue
            if fixture and k == {"assert", "arguments"} and s["assert"] == "assertColor":
                args = s["arguments"]
                require(len(args) == 4 and isinstance(args[0], dict) and set(args[0]) == {"player"}
                        and isinstance(args[2], dict) and set(args[2]) == {"expression"} and type(args[3]) is bool,
                        "unsupported color assertion")
                color = re.fullmatch(r"ObjectColor\.(WHITE|BLUE|BLACK|RED|GREEN)", str(args[2]["expression"]))
                require(color, "unsupported color constant")
                result.append({"inspectPermanent": dict(actor=player(args[0]["player"]), name=name(args[1], require_definition=False),
                    check={"hasColor": dict(color=color[1].lower(), present=args[3])})})
                continue
            if fixture and k == {"assert", "arguments"} and s["assert"] == "assertType":
                args = s["arguments"]
                require(len(args) == 3 and isinstance(args[1], dict) and set(args[1]) == {"expression"}
                        and isinstance(args[2], dict) and set(args[2]) == {"expression"}, "unsupported assertType overload")
                card_type = re.fullmatch(r"CardType\.([A-Z]+)", str(args[1]["expression"]))
                subtype = re.fullmatch(r"SubType\.([A-Z]+)", str(args[2]["expression"]))
                require(card_type and card_type[1].lower() in {"artifact","creature","enchantment","land","planeswalker","battle"}
                        and subtype, "unsupported type assertion")
                result.append({"inspectPermanent": dict(actor=None, name=name(args[0], require_definition=False),
                    check={"typeAndSubtype": dict(kind=card_type[1].lower(), subtype=subtype[1].capitalize())})})
                continue
            if fixture and k == {"assert", "arguments"} and s["assert"] in ("assertAbility", "assertCounterCount"):
                args = s["arguments"]
                if s["assert"] == "assertCounterCount" and len(args) == 3 and isinstance(args[0], dict) and "player" in args[0]:
                    who, kind, count = args
                    require(isinstance(who, dict) and set(who) == {"player"} and
                            kind == {"expression": "CounterType.POISON"} and type(count) is int and count >= 0,
                            "unsupported player counter assertion")
                    result.append({"expect": {"observation": {"playerCounters":
                                  dict(player=player(who["player"]), kind="poison", count=count)}}})
                    continue
                actor = None
                if s["assert"] == "assertCounterCount" and len(args) == 3:
                    args = [None, *args]
                else:
                    require(len(args) == 4 and isinstance(args[0], dict) and set(args[0]) == {"player"},
                            "unsupported permanent assertion")
                    actor = player(args[0]["player"])
                term = args[2]
                if s["assert"] == "assertAbility":
                    keys = {"FirstStrikeAbility": "firstStrike", "DoubleStrikeAbility": "doubleStrike",
                            "TrampleAbility": "trample", "FlyingAbility": "flying", "HasteAbility": "haste"}
                    if term == {"expression": "new AnyColorManaAbility()"} and type(args[3]) is bool:
                        check = {"anyColorManaAbility": dict(present=args[3])}
                    else:
                        require(isinstance(term, dict) and set(term) == {"read", "on", "args"} and
                                term["read"] == "getInstance" and term["args"] == [] and
                                isinstance(term["on"], dict) and set(term["on"]) == {"ref"} and
                                term["on"]["ref"] in keys and type(args[3]) is bool, "unsupported ability assertion")
                        check = {"keyword": dict(k=keys[term["on"]["ref"]], present=args[3])}
                else:
                    kinds = {"CounterType.P1P1": "plusOne", "CounterType.M1M1": "minusOne",
                             "CounterType.LOYALTY": "loyalty", "CounterType.DEFENSE": "defense", "CounterType.SHIELD": "shield"}
                    require(isinstance(term, dict) and set(term) == {"expression"} and term["expression"] in kinds
                            and expected_integer(args[3]) >= 0, "unsupported counter assertion")
                    check = {"counters": dict(kind=kinds[term["expression"]], count=expected_integer(args[3]))}
                result.append({"inspectPermanent": dict(actor=actor, name=name(args[1]), check=check)})
                continue
            if not fixture and k == {"advanceTo"}:
                time = s["advanceTo"]
                require(isinstance(time, dict) and set(time) == {"turn", "step"}, "expected a turn and step")
                result.append(advance({"atStep": {"time": point(**time)}}, "ask"))
                continue
            if not fixture and (move := move_spec(s, name)) is not None:
                result.append({"play": {"move": move}})
                continue
            if not fixture and k == {"expectLegal", "equals"} and type(s["equals"]) is bool:
                move = move_spec(s["expectLegal"], name)
                require(move is not None, "expectLegal requires a single move")
                result.append({"expectLegal": {"move": move, "expected": s["equals"]}})
                continue
            if not fixture and k == {"expect"}:
                obs = s["expect"]
            elif k == {"expectLife", "equals"}:
                obs = {"life": {"player": player(s["expectLife"]), "amount": expected_integer(s["equals"])}}
            elif k in ({"expectCount", "player", "equals"}, {"expectCount", "player", "card", "equals"}) and type(s["equals"]) is int:
                who = player(s["player"])
                obs = {"zoneCount": dict(player=who, zone=zone(s["expectCount"], who),
                                         cardName=name(s["card"], require_definition=False) if "card" in s else None, count=s["equals"])}
            elif k == {"expectTapped", "equals"} and type(s["equals"]) is bool:
                result.append({"tapped": {"card": name(s["expectTapped"]), "value": s["equals"]}})
                continue
            else:
                raise Unsupported(f"unsupported observation {sorted(k)}")
            result.append({"expect": {"observation": obs}})
        else:
            raise Unsupported(f"unsupported instruction {sorted(k)}")
    require(not pending and stop is None and (ran or not fixture), "incomplete scheduled game")
    if fixture:
        # Only an explicitly unshuffled, or a homogeneous, library has a
        # specified drawable order. The last library addition goes on top.
        for who in PLAYERS.values():
            names = {c["printed"] for c in additions if c["place"] == "library" and c["owner"] == who}
            if (who, "library") not in empty:
                names.add("Mountain")
            require(ordered or len(names) <= 1, "unspecified library shuffle")
        start = fixture_state()
        start["cards"] = [c for c in start["cards"] if (c["owner"], "library") not in empty]
        sizes = Counter(c["owner"] for c in additions if c["place"] == "library")
        for c in start["cards"]:
            c["position"] += sizes[c["owner"]]
        for c in additions:
            if c["place"] == "library":
                sizes[c["owner"]] -= 1
                c["position"] = sizes[c["owner"]]
        start["cards"].extend(additions)
        start["life"] = {p: life.get(p, 20) for p in PLAYERS.values()}
    for check in initial_checks:
        who = check["zoneCount"]["player"]
        require(not any(c["place"] == "hand" and c["owner"] == who for c in additions),
                "pre-execution hand observation interleaved with hand setup")
    return dict(start=start, beginFirstTurn=fixture, startingEmblems=emblems, initialChecks=initial_checks, steps=result)


def bind_helper_values(value, bindings):
    if isinstance(value, list):
        return [bind_helper_values(item, bindings) for item in value]
    if isinstance(value, dict):
        if set(value) == {"ref"} and value["ref"] in bindings:
            return bindings[value["ref"]]
        return {k: bind_helper_values(v, bindings) for k, v in value.items()}
    return value


def expand_helper_calls(steps, helpers, constants, bindings, active=()):
    for raw in steps:
        step = bind_helper_values(raw, bindings)
        if set(step) == {"control", "parts"} and step["control"] == "enhanced_for":
            parts = step["parts"]
            require(len(parts) == 2 and isinstance(parts[0], str) and isinstance(parts[1], dict)
                    and set(parts[1]) == {"do"}, "unsupported helper loop")
            loop = re.fullmatch(r"for *\(String (\w+) *: *(\w+)\)", parts[0])
            require(loop and isinstance(bindings.get(loop[2]), list), "unbound helper loop")
            for element in bindings[loop[2]]:
                yield from expand_helper_calls(parts[1]["do"], helpers, constants, {**bindings, loop[1]: element}, active)
        elif set(step) == {"call", "arguments"} and step["call"] in helpers:
            name, args = step["call"], step["arguments"]
            require(name not in active, "recursive fixture helper")
            params, body = helpers[name]
            variadic = bool(params and params[-1][0] == "String...")
            required = len(params) - int(variadic)
            require(len(args) >= required and (variadic or len(args) == required), "helper arity")
            local = {}
            for (kind, param), arg in zip(params[:required], args):
                require(type(arg) is (int if kind == "int" else str), "unsupported helper argument")
                local[param] = arg
            if variadic:
                require(all(isinstance(a, str) for a in args[required:]), "unsupported varargs")
                local[params[-1][1]] = args[required:]
            yield from expand_helper_calls(body, helpers, constants, {**constants, **local}, (*active, name))
        else:
            yield step


def replay_case(doc, case, parents=()):
    # The inherited Battle fixture supplies final String constants and a
    # three-argument assertion. It has no setup or teardown. The assertion
    # implementation was checked at this upstream revision.
    battle_base = (len(parents) == 1 and case.get("uses") == [parents[0]["class"]]
                   and parents[0]["class"] == "org.mage.test.cards.battle.BattleBaseTest"
                   and doc["class"] == "org.mage.test.cards.battle.BattleDuelTest"
                   and doc["source"]["revision"] == parents[0]["source"]["revision"]
                   == "f25dc2a1a59601c0f17fcf4363c1c708a909b130"
                   and doc["base"].endswith(" extends BattleBaseTest"))
    if battle_base:
        doc = {**doc, "base": parents[0]["base"],
               "context": [f for f in parents[0].get("context", []) if
                           f.get("helper") != "protected void assertBattle(Player controller, Player protector, String name)"]
                          + doc.get("context", [])}
    if ((case.get("uses") and not battle_base) or case.get("upstreamIgnore") or case.get("annotations")
            or not doc["base"].endswith((" extends CardTestPlayerBase", " extends CardTestPlayerBaseWithAIHelps"))):
        return None
    constants, helpers = {}, {}
    zone_checks = (doc["class"] == "org.mage.test.cards.triggers.ReturnToHandEffectsTest" and
                   doc["source"]["revision"] == "f25dc2a1a59601c0f17fcf4363c1c708a909b130")
    # This pinned assertLibrary helper checks both length and the name in every slot.
    # Its five private static String fields are never reassigned by this fixture.
    scry_fixture = (doc["class"] == "org.mage.test.cards.abilities.oneshot.library.ScryTest" and
                    doc["source"]["revision"] == "f25dc2a1a59601c0f17fcf4363c1c708a909b130")
    for field in doc.get("context", []):
        if scry_fixture and field.get("helper") == "private void assertLibrary(TestPlayer player, String... cards)":
            continue
        if (field.get("type") == "String" and isinstance(field.get("value"), str)
                and ("final" in field.get("declaration", "").split()
                     or (scry_fixture and field["declaration"].startswith("private static String "))
                     or re.fullmatch(r'String \w+ = "[^"\\]*";', field.get("declaration", "")))):
            # Each JUnit test receives fresh instance fields. Writes, shadowing
            # declarations and lifecycle hooks must be understood as steps.
            constants[field["name"]] = field["value"]
            continue
        # Only private, non-overloaded methods with plain value parameters can be inlined.
        # Constructors and annotated lifecycle methods have separate execution semantics.
        match = re.fullmatch(r"private void (\w+)\(([^()]*)\)", field.get("helper", ""))
        if zone_checks and match and match[1] in {
            "checkZCCPermanent", "checkZCCNormalPermanent", "checkZCCMDFCPermanent",
            "checkZCCCardInHand", "checkZCCNormalCardInHand", "checkZCCMDFCCardInHand", "checkZCCCardInGraveyard",
        }:
            continue
        if (not match or match[1] in helpers or match[1] in FIXTURE_OPERATIONS
                or match[1].startswith(("assert", "check")) or match[1] == "addEmblem"):
            return None
        params = []
        for declaration in filter(None, match[2].split(",")):
            param = re.fullmatch(r"(String(?:\.\.\.)?|int) +(\w+)", declaration.strip())
            if not param:
                return None
            params.append(param.groups())
        helpers[match[1]] = params, field["steps"]
    try:
        steps = list(expand_helper_calls(case["steps"], helpers, constants, constants)) if helpers else case["steps"]
        return compile_script({**case, "steps": steps}, constants, fixture=True, zone_checks=zone_checks, battle_checks=battle_base, scry_fixture=scry_fixture)
    except Unsupported:
        return None
