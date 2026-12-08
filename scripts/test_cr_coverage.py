import contextlib
import io
from pathlib import Path
import tempfile
import unittest

from cr_coverage import compare_editions, read_core_dependencies, read_duel_scope


class CoreInventoryTests(unittest.TestCase):
    def test_every_pinned_clause_must_be_assigned_exactly_once(self):
        clauses = dict.fromkeys(["100.1", "100.2"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "scope.tsv"
            for suffixes, error in [("1", "missing"), ("1 2 1", "duplicate"), ("1 2 3", "unknown")]:
                with self.subTest(suffixes=suffixes):
                    path.write_text("section\tscope\tsuffixes\n100\tcore\t" + suffixes + "\n")
                    with self.assertRaisesRegex(ValueError, error):
                        read_duel_scope(clauses, path)

    def test_core_diff_includes_new_ids_and_indirect_consumers(self):
        def edition(clauses):
            lines = ["Glossary", "100. General", *[f"100.{n}. {body}" for n, body in clauses], "Glossary"]
            return "\n".join(lines).encode()

        before = [(1, "consumer"), (2, "procedure"), (3, "example"), (4, "variant"), (5, "removed")]
        after = [(1, "consumer"), (2, "procedure"), (3, "example\nExample: Changed."),
                 (4, "new variant text"), (6, "new clause")]
        scope = {"100.1": "core", "100.2": "core", "100.3": "mechanic",
                 "100.4": "variant", "100.5": "core"}
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "dependencies.tsv"
            path.write_text("clause\trelation\tprerequisite\treason\n"
                            "100.1\tuses\t100.2\tShared procedure\n"
                            "100.2\tuses\t100.1\tMutual dependency\n"
                            "100.2\texample\t100.3\tExample of this procedure\n")
            dependencies = read_core_dependencies(scope, path)
        evidence = {"100.3": {"semantics": "implementation", "proof": "witness"}}
        with contextlib.redirect_stdout(io.StringIO()) as output:
            compare_editions(edition(before), edition(after), evidence, scope, dependencies, core_only=True)
        self.assertEqual(output.getvalue().splitlines(), [
            "100.3\tchanged\timplementation\twitness\tmechanic\t100.1 100.2",
            "100.5\tremoved\t-\t-\tcore\t-",
            "100.6\tadded\t-\t-\tunassigned\t-",
            "3 numbered clauses differ in the core review.",
        ])


if __name__ == "__main__":
    unittest.main()
