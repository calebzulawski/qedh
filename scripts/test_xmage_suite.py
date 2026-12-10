"""Regression checks for XMage fixture selection and translation diagnostics."""
import contextlib
import io
import json
import sys
import unittest
from unittest.mock import patch

import xmage_suite
from xmage_replay import Unsupported, replay_case


def read_suite(*args):
    output = io.StringIO()
    with patch.object(sys, "argv", ["xmage_suite.py", "--for-lean", *args]), contextlib.redirect_stdout(output):
        xmage_suite.main()
    return json.loads(output.getvalue())


class NamedCaseTests(unittest.TestCase):
    def test_named_replay_matches_full_suite_including_inherited_setup(self):
        suffix = "BattleDuelTest#testRegularCastAndTrigger"
        focused = read_suite("--case", suffix)
        expected = [case for case in read_suite()["active"] if case["source"].endswith("." + suffix)]
        self.assertEqual(len(expected), 1)
        self.assertEqual(focused["active"], expected)
        self.assertEqual((focused["total"], focused["skipped"], focused["ignored"]), (1, 0, 0))

    def test_ambiguous_name_lists_matching_cases(self):
        with self.assertRaisesRegex(ValueError, r"Ambiguous.*commander\.FFA3.*multiplayer\.PrimordialTest"):
            xmage_suite.load("PrimordialTest#DiluvianPrimordialTest")
        with self.assertRaisesRegex(ValueError, "No XMage case matches"):
            xmage_suite.load("PrimordialTest#NonexistentMethod")

    def test_named_skip_returns_a_distinct_status_and_provenance(self):
        name = "AttackAndBlockByAITest#test_Attack_10_small_vs_1_big_massive_strike"
        error = io.StringIO()
        with patch.object(sys, "argv", ["xmage_suite.py", "--case", name]), contextlib.redirect_stderr(error):
            self.assertEqual(xmage_suite.main(), 2)
        self.assertIn(name + ": ignored upstream: @Ignore", error.getvalue())
        self.assertIn("AttackAndBlockByAITest.java#L", error.getvalue())

    def test_blocker_reports_actual_helper_call_site(self):
        doc = {"class": "Test", "base": "class Test extends CardTestPlayerBase", "context": [
            {"helper": "private void setup()", "lines": [10, 13],
             "steps": [{"give": "Forest", "to": "Alice", "in": "hand"},
                       {"call": "unsupportedFixtureOperation", "arguments": []}]}]}
        case = {"steps": [{"call": "setup", "arguments": []}]}
        with self.assertRaisesRegex(Unsupported, r"step 1 in setup step 2 .*unsupportedFixtureOperation.*unsupported instruction"):
            replay_case(doc, case)


if __name__ == "__main__":
    unittest.main()
