"""Adversarial tests for blueprint semantic promotion and mapping failures."""
import copy
import importlib.util
import json
from pathlib import Path
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("check_blueprint", ROOT / "scripts/check_blueprint.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class BlueprintGateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.mapping = json.loads((ROOT / "reports/RESULT_MAP.json").read_text())
        cls.status = json.loads((ROOT / "blueprint/SEMANTIC_STATUS.json").read_text())
        cls.nodes = json.loads((ROOT / "blueprint/NODES.json").read_text())
        cls.content = (ROOT / "blueprint/src/content.tex").read_text()

    def test_current_mapping_is_complete_but_not_semantically_complete(self):
        report = checker.validate(self.mapping, self.status, self.nodes, self.content)
        self.assertEqual((report["nodes"], report["declarations"]), (36, 50))
        self.assertGreater(report["not_approved"], 0)
        with self.assertRaisesRegex(checker.BlueprintError, "semantic review incomplete"):
            checker.validate(self.mapping, self.status, self.nodes, self.content, True)

    def test_forged_green_for_pending_proposition_is_rejected(self):
        pending = next(n for n in self.nodes if next(r for r in self.status["results"] if r["label"] == n["label"])["status"] != "statement_approved")
        forged = self.content.replace("\\label{" + pending["id"] + "}", "\\label{" + pending["id"] + r"}\leanok")
        with self.assertRaisesRegex(checker.BlueprintError, "forged or missing leanok"):
            checker.validate(self.mapping, self.status, self.nodes, forged)

    def test_forged_status_and_green_cannot_promote_proposition(self):
        status = copy.deepcopy(self.status)
        row = next(r for r in status["results"] if r["label"] == "Proposition 4.6")
        row.update(status="statement_approved", evidence="invented PASS")
        with self.assertRaisesRegex(checker.BlueprintError, "approval requires"):
            checker.validate(self.mapping, status, self.nodes, self.content)

    def test_author_clarification_cannot_certify_unconditional_crossings(self):
        status = copy.deepcopy(self.status)
        row = next(r for r in status["results"] if r["label"] == "Proposition 4.6")
        row["asserts_unconditional_crossings"] = True
        with self.assertRaisesRegex(checker.BlueprintError, "approval requires"):
            checker.validate(self.mapping, status, self.nodes, self.content)

    def test_name_substitution_is_not_certified_by_historical_status(self):
        forged = self.content.replace("EulerLean.Euler.theorem12", "EulerLean.Euler.theorem12_fake")
        with self.assertRaisesRegex(checker.BlueprintError, "declaration mapping differs"):
            checker.validate(self.mapping, self.status, self.nodes, forged)

    def test_approved_status_cannot_be_moved_to_another_graph_node(self):
        status = copy.deepcopy(self.status)
        status["results"][0]["node"] = "prop:4.6"
        with self.assertRaisesRegex(checker.BlueprintError, "semantic graph node substitution"):
            checker.validate(self.mapping, status, self.nodes, self.content)

    def test_unknown_dependency_and_hidden_green_are_rejected(self):
        forged = self.content.replace(r"\uses{def:1.1", r"\uses{missing:9.9", 1)
        with self.assertRaises(checker.BlueprintError):
            checker.validate(self.mapping, self.status, self.nodes, forged)
        with self.assertRaisesRegex(checker.BlueprintError, "outside an approved"):
            checker.validate(self.mapping, self.status, self.nodes, self.content + r"\leanok")

    def test_compiled_check_failure_is_not_reported_as_success(self):
        failed = mock.Mock(returncode=1, stdout="unknown constant", stderr="")
        with mock.patch.object(checker.subprocess, "run", return_value=failed):
            with self.assertRaisesRegex(checker.BlueprintError, "compiled Lean declaration check failed"):
                checker.check_compiled_declarations(ROOT, ROOT)


if __name__ == "__main__":
    unittest.main()
