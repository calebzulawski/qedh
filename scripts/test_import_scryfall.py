import gzip
import json
from pathlib import Path
import tempfile
import unittest

from import_scryfall import HEADER, read_cards, render_entry, translate_paragraph, write_catalog


class ScryfallImportTests(unittest.TestCase):
    def test_parse_keywords_and_keep_unsupported_fragments(self):
        self.assertEqual(
            translate_paragraph("Flying, ward {2}, lifelink", "Example", False, {"Ward"}, 1),
            ['.translated (.keyword .flying)', '.pending "Ward" "ward {2}"',
             '.translated (.keyword .lifelink)'],
        )
        text = "This creature has lifelink as long as it is attacking."
        self.assertEqual(translate_paragraph(text, "Example", False, {"Lifelink"}, 3),
                         [f'.pending "Ability 3" "{text}"'])
        text = "Lifelink (Damage dealt by this creature also causes you to gain that much life.)"
        self.assertEqual(translate_paragraph(text, "Example", False, set(), 1),
                         [".translated (.keyword .lifelink)"])
        text = "Landfall — Whenever a land you control enters, this creature gets +1/+1 until end of turn."
        self.assertEqual(translate_paragraph(text, "Example", False, set(), 2),
                         [f'.pending "Landfall" "{text}"'])

    def test_override_requires_the_card_and_exact_clause(self):
        text = "When this creature leaves the battlefield, create a 3/3 green Beast creature token."
        self.assertEqual(
            translate_paragraph(text, "Thragtusk", False, set(), 2),
            [".translated (Overrides.thragtuskLeaves)"],
        )
        for name, paragraph in (("Another Beast", text), ("Thragtusk", text.replace("3/3", "4/4"))):
            self.assertEqual(translate_paragraph(paragraph, name, False, set(), 2),
                             [f'.pending "Ability 2" "{paragraph}"'])

    def test_common_abilities_emit_typed_programs(self):
        samples = (
            ("Destroy target nonblack creature.", True, ".neg (.hasColor .black)"),
            ("Counter target permanent spell.", True, ".stackObject .permanentSpell"),
            ("Create two 1/1 white Soldier creature tokens.", True, ".createTokens .controller"),
            ("{T}: Add {G} or {U}.", False, ".tapForMana (.colored .green) [(.colored .blue)]"),
            ("Add {C}{C}.", True, ".addMana .controller [.colorless, .colorless]"),
            ("Flashback {2}{U}", True, ".graveyardCast (.flashback"),
            ("Recover {2}{B}", True, "AbilityText.recover"),
            ("Recover—Pay half your life, rounded up.", False, ".lifeTotal .controller"),
            ("Transfigure {1}{B}{B}", False, "AbilityText.transfigure"),
            ("When this creature dies, target player mills five cards.", False, ".millCards (.target target) 5"),
            ("Whenever you expend 4, put a +1/+1 counter on this creature.", False, ".expends .controller 4"),
        )
        for text, spell, expected in samples:
            with self.subTest(text=text):
                slots = translate_paragraph(text, "Example", spell, set(), 1)
                self.assertEqual(len(slots), 1)
                self.assertTrue(slots[0].startswith(".translated "))
                self.assertIn(expected, slots[0])

    def test_untranslated_rest_of_an_effect_keeps_the_paragraph_pending(self):
        text = "Create two 1/1 white Soldier creature tokens. If you control a Knight, draw a card."
        self.assertEqual(translate_paragraph(text, "Example", True, set(), 1),
                         [f'.pending "Ability 1" "{text}"'])

    def test_activated_mana_requires_immediate_resolution(self):
        for text in ("{T}: Add {C}{C}.", "{1}, {T}: Add {G}{U}.", "{T}: Add {G}. You gain 1 life."):
            with self.subTest(text=text):
                self.assertEqual(translate_paragraph(text, "Example", False, set(), 1),
                                 [f'.pending "Ability 1" "{text}"'])

    def test_one_placeholder_keeps_the_choices_of_a_modal_spell(self):
        row = {"id": "printing", "name": "Example", "layout": "normal", "type_line": "Sorcery",
               "mana_cost": "{U}", "oracle_text": "Choose one —\n• Draw a card.\n• Scry 2."}
        output = render_entry(row)
        self.assertEqual(output.count(".pending"), 1)
        self.assertIn('.pending "Ability 1" "Choose one —\\n• Draw a card.\\n• Scry 2."', output)

    def test_a_face_review_requires_the_same_oracle_text(self):
        card = {"id": "printing", "name": "Blood Moon", "layout": "normal",
                "type_line": "Enchantment", "mana_cost": "{2}{R}",
                "oracle_text": "Nonbasic lands are Mountains."}
        self.assertIn('reviewedAbilities Cards.Programs.cardBloodMoon 1', render_entry(card))
        self.assertNotIn("reviewedAbilities",
                         render_entry({**card, "oracle_text": "All lands are Mountains."}))

    def test_reviewed_cost_can_be_combined_with_a_parsed_trigger(self):
        card = {"id": "printing", "name": "Silvergill Adept", "layout": "normal",
                "type_line": "Creature — Merfolk Wizard", "mana_cost": "{1}{U}", "power": "2", "toughness": "1",
                "oracle_text": "As an additional cost to cast this spell, reveal a Merfolk card from your hand or pay {3}.\n"
                               "When this creature enters, draw a card."}
        output = render_entry(card)
        self.assertIn('reviewedAbility Cards.Programs.cardSilvergillAdept 0', output)
        self.assertIn(".translated (.text (.triggered .selfEnters", output)

    def test_layout_and_unknown_cost_remain_inspectable(self):
        row = {
            "id": "printing", "oracle_id": "oracle", "name": "Front // Back", "layout": "transform",
            "card_faces": [
                {"name": "Front", "type_line": "Creature — Cat", "mana_cost": "{S}",
                 "oracle_text": "Lifelink"},
                {"name": "Back", "type_line": "Creature — Beast", "mana_cost": "",
                 "oracle_text": "Flying"},
            ],
        }
        output = render_entry(row)
        self.assertIn('.layout "transform"', output)
        self.assertIn('.field "snow mana payment" "{S}"', output)
        self.assertIn('name := "Back"', output)
        self.assertIn('abilities := [.translated (.keyword .lifelink)]', output)

    def test_read_legacy_array_and_current_gzipped_json_lines(self):
        card = {"id": "p", "name": "Example", "layout": "normal", "type_line": "Land",
                "mana_cost": "", "oracle_text": "{T}: Add {C}."}
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            array = root / "oracle.json"
            lines = root / "oracle.jsonl.gz"
            array.write_text(json.dumps([card]), encoding="utf-8")
            lines.write_bytes(gzip.compress((json.dumps(card) + "\n").encode()))
            self.assertEqual(list(read_cards(array)), list(read_cards(lines)))
            write_catalog(root, list(read_cards(lines)), shard_size=1)
            shard = root / "Qedh/OracleBuiltin/Part000.lean"
            self.assertTrue(shard.read_text().startswith(HEADER))
            self.assertIn(".tapForMana .colorless", shard.read_text())

    def test_builtin_library_regenerates_from_the_complete_snapshot(self):
        root = Path(__file__).resolve().parents[1]
        provenance = json.loads((root / "carddata/oracle-cards.json").read_text(encoding="utf-8"))
        cards = sorted(read_cards(root / "carddata/oracle-cards.jsonl.gz"),
                       key=lambda card: (card["name"], card["id"]))
        self.assertEqual(len(cards), provenance["records"])
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            write_catalog(output, cards, shard_size=250)
            generated = list((output / "Qedh/OracleBuiltin").glob("Part*.lean"))
            self.assertEqual({path.name for path in generated},
                             {path.name for path in (root / "Qedh/OracleBuiltin").glob("Part*.lean")})
            for path in [output / "Qedh/OracleBuiltin.lean", *generated]:
                relative = path.relative_to(output)
                with self.subTest(module=str(relative)):
                    self.assertTrue(path.read_bytes() == (root / relative).read_bytes(),
                                    "regenerate the catalog from carddata/oracle-cards.jsonl.gz")

    def test_same_name_records_are_retained_and_card_wins_name_lookup(self):
        card = {"id": "card", "name": "Island", "layout": "normal", "type_line": "Basic Land — Island",
                "mana_cost": "", "oracle_text": "({T}: Add {U}.)"}
        art = {**card, "id": "art", "layout": "art_series", "type_line": "Card Name"}
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            write_catalog(root, [art, card], shard_size=1)
            shards = root / "Qedh/OracleBuiltin"
            first = (shards / "Part000.lean").read_text()
            second = (shards / "Part001.lean").read_text()
            self.assertIn('id := "art"', first)
            self.assertNotIn("abbrev cardIsland", first)
            self.assertIn('id := "card"', second)
            self.assertIn("abbrev cardIsland", second)


if __name__ == "__main__":
    unittest.main()
