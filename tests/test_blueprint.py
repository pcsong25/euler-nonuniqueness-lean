"""Adversarial tests for blueprint semantic promotion and mapping failures."""
import copy
import importlib.util
import hashlib
import gzip
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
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
        cls.approvals = json.loads((ROOT / "blueprint/SEMANTIC_APPROVALS.json").read_text())
        cls.nodes = json.loads((ROOT / "blueprint/NODES.json").read_text())
        cls.content = (ROOT / "blueprint/src/content.tex").read_text()
        cls.coverage = checker.kernel_proof_coverage(ROOT, cls.mapping)

    def validate(self, *args, **kwargs):
        kwargs.setdefault("proof_coverage", self.coverage)
        return checker.validate(*args, **kwargs)

    def test_current_mapping_and_completion_gate_follow_receipts(self):
        report = self.validate(self.mapping, self.status, self.nodes, self.content, approvals=self.approvals)
        self.assertEqual((report["nodes"], report["declarations"]), (36, 50))
        if report["not_approved"]:
            with self.assertRaisesRegex(checker.BlueprintError, "semantic review incomplete"):
                self.validate(self.mapping, self.status, self.nodes, self.content, True, self.approvals)
        else:
            self.validate(self.mapping, self.status, self.nodes, self.content, True, self.approvals)

    def test_forged_green_for_pending_proposition_is_rejected(self):
        # Keep this negative control active after every real node is approved.
        status, approvals = copy.deepcopy(self.status), copy.deepcopy(self.approvals)
        pending = next(n for n in self.nodes if n["label"] == "Proposition 2.1")
        record = next(r for r in status["results"] if r["label"] == pending["label"])
        record.update(status="pending_full_scope_review", evidence=None)
        approvals["receipts"] = [r for r in approvals["receipts"] if r["label"] != pending["label"]]
        forged = self.content.replace("\\label{" + pending["id"] + "}", "\\label{" + pending["id"] + r"}\leanok")
        with self.assertRaisesRegex(checker.BlueprintError, "forged or missing leanok"):
            self.validate(self.mapping, status, self.nodes, forged, approvals=approvals)

    def test_forged_status_and_green_cannot_promote_proposition(self):
        status = copy.deepcopy(self.status)
        row = next(r for r in status["results"] if r["label"] == "Proposition 4.6")
        row.update(status="statement_approved", evidence="invented PASS")
        with self.assertRaises(checker.BlueprintError):
            self.validate(self.mapping, status, self.nodes, self.content, approvals=self.approvals)

    def test_author_clarification_cannot_certify_unconditional_crossings(self):
        status = copy.deepcopy(self.status)
        row = next(r for r in status["results"] if r["label"] == "Proposition 4.6")
        row["asserts_unconditional_crossings"] = True
        with self.assertRaisesRegex(checker.BlueprintError, "approval requires"):
            self.validate(self.mapping, status, self.nodes, self.content, approvals=self.approvals)

    def test_approved_mark_without_receipt_is_rejected(self):
        approvals = copy.deepcopy(self.approvals)
        approvals["receipts"].pop(0)
        with self.assertRaisesRegex(checker.BlueprintError, "missing approved statement receipt"):
            self.validate(self.mapping, self.status, self.nodes, self.content, approvals=approvals)

    def test_receipt_for_other_manuscript_is_rejected(self):
        approvals = copy.deepcopy(self.approvals)
        approvals["receipts"][0]["pdf_sha256"] = "0" * 64
        with self.assertRaisesRegex(checker.BlueprintError, "invalid source/names/scope/evidence"):
            self.validate(self.mapping, self.status, self.nodes, self.content, approvals=approvals)

    def test_name_substitution_is_not_certified_by_historical_status(self):
        forged = self.content.replace("EulerLean.Euler.theorem12", "EulerLean.Euler.theorem12_fake")
        with self.assertRaisesRegex(checker.BlueprintError, "declaration mapping differs"):
            self.validate(self.mapping, self.status, self.nodes, forged, approvals=self.approvals)

    def test_approved_status_cannot_be_moved_to_another_graph_node(self):
        status = copy.deepcopy(self.status)
        status["results"][0]["node"] = "prop:4.6"
        with self.assertRaisesRegex(checker.BlueprintError, "semantic graph node substitution"):
            self.validate(self.mapping, status, self.nodes, self.content, approvals=self.approvals)

    def test_unknown_dependency_and_hidden_green_are_rejected(self):
        forged = self.content.replace(r"\uses{def:1.1", r"\uses{missing:9.9", 1)
        with self.assertRaises(checker.BlueprintError):
            self.validate(self.mapping, self.status, self.nodes, forged, approvals=self.approvals)
        with self.assertRaisesRegex(checker.BlueprintError, "outside an approved"):
            self.validate(self.mapping, self.status, self.nodes, self.content + r"\leanok", approvals=self.approvals)

    def test_compiled_check_failure_is_not_reported_as_success(self):
        failed = mock.Mock(returncode=1, stdout="unknown constant", stderr="")
        with mock.patch.object(checker.subprocess, "run", return_value=failed):
            with self.assertRaisesRegex(checker.BlueprintError, "compiled Lean declaration check failed"):
                checker.check_compiled_declarations(ROOT, ROOT)

    def test_successful_coverage_receipt_authorizes_a_proof_mark(self):
        # A regression that treats PASS alone as sufficient is exercised by
        # the adversarial variants below; this positive fixture supplies the
        # actual verifier's names, axiom, source-hash and replay fields.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            paths = ["reports/RESULT_MAP.json", "blueprint/SEMANTIC_STATUS.json",
                     "blueprint/SEMANTIC_APPROVALS.json", "blueprint/NODES.json",
                     "blueprint/lean_decls", "blueprint/CheckDeclarations.lean",
                     "certificates/SOURCE_MANIFEST.json", "lake-manifest.json",
                     "scripts/release_verify.py", "scripts/release_build.py",
                     "scripts/declaration_inventory.py", "scripts/trust_scan.py",
                     "reports/THEOREM12_DEPENDENCIES.tsv.gz"]
            paths += [r["evidence"] for r in self.status["results"]
                      if r["status"] == "statement_approved"]
            paths += ["reports/AUTHOR_SCOPE_CLARIFICATION.md"]
            for relative in set(paths):
                target = root / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / relative, target)
            manifest = json.loads((root / "certificates/SOURCE_MANIFEST.json").read_text())
            source_hashes = {}
            for row in manifest["files"]:
                if row["path"].endswith(".lean"):
                    target = root / row["path"]
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(ROOT / row["path"], target)
                    source_hashes[row["path"]] = row["export_sha256"]
            names = [d["name"] for r in self.mapping["results"] for d in r["declarations"]]
            certificate = {
                "status": "PASS", "errors": [], "named_results_checked": 36,
                "named_declarations_checked": 50,
                "results": [{"label": r["label"], "declarations": [d["name"] for d in r["declarations"]]}
                            for r in self.mapping["results"]],
                "named_axioms": {name: ["Classical.choice", "Quot.sound", "propext"] for name in names},
                "included_lean_source_sha256": source_hashes,
                "included_lean_files_checked": len(source_hashes),
                "result_map_sha256": hashlib.sha256((root / "reports/RESULT_MAP.json").read_bytes()).hexdigest(),
                "build_source_commit": "1" * 40, "verification_source_commit": "2" * 40,
                "build_certificate_sha256": "3" * 64,
                "theorem_inventory_matches_reviewed": True,
                "closures": {label: {"axioms": ["Classical.choice", "Quot.sound", "propext"],
                                       "declarations": 100, "sha256": "4" * 64}
                             for label in ["theorem12", "definition11", "proposition46", "realize46", "all36-union"]},
                "kernel_replay_mode": "named", "imported_bodies_independently_replayed": False,
                "kernel_replays": [{"module": module, "exit": 0, "fresh_imports": False}
                                   for module in ["EulerLean.Euler.Theorem12Actual",
                                                  "EulerLean.Euler.Definition11Distribution",
                                                  "EulerLean.Patch.Proposition46"]],
                "negative_controls": {"type_mismatch": True, "sorry": True,
                                      "custom-axiom": True, "unsafe_body": True},
            }
            packages = [p["name"] for p in json.loads((root / "lake-manifest.json").read_text())["packages"]]
            owners = {"project": 3, "toolchain": 3, **{"package:" + p: 0 if p == "Cli" else 3 for p in packages}}
            certificate.update(
                compiled_modules=len(source_hashes),
                kernel_input_objects={"owners": owners, "file_count": sum(owners.values()), "bytes": 100,
                                      "before_snapshot_sha256": "5" * 64, "after_snapshot_sha256": "5" * 64,
                                      "snapshot_timing": "before all checks and after replay", "unchanged": True},
                project_compile_receipt_coverage={"all_emitted_parts_modules": 0,
                    "legacy_main_only_modules": len(source_hashes),
                    "qualification": "Legacy receipts bind main objects only; verification snapshots cover all current parts."},
                audit_tool_sha256={name: hashlib.sha256((root / "scripts" / name).read_bytes()).hexdigest()
                                   for name in ["release_verify.py", "release_build.py", "declaration_inventory.py", "trust_scan.py"]})
            reviewed = gzip.decompress((root / "reports/THEOREM12_DEPENDENCIES.tsv.gz").read_bytes())
            reviewed_hash = hashlib.sha256(reviewed).hexdigest()
            canonical_command = {"label": "canonical-theorem-closure", "exit": 0,
                "command": ["lake", "env", "lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                            "-R", ".", "Scratch/FinalTheoremDependencyAudit.lean"],
                "log": "$EVIDENCE/canonical-theorem-closure.log", "log_sha256": "8" * 64}
            certificate["commands"] = [canonical_command]
            certificate["canonical_theorem_inventory"] = {
                "source": "Scratch/FinalTheoremDependencyAudit.lean",
                "source_sha256": source_hashes["Scratch/FinalTheoremDependencyAudit.lean"],
                "sha256": reviewed_hash, "matches_reviewed_bytes": True,
                "reviewed_decompressed_sha256": reviewed_hash,
                "reviewed_gzip_sha256": hashlib.sha256((root / "reports/THEOREM12_DEPENDENCIES.tsv.gz").read_bytes()).hexdigest(),
                "command": canonical_command}
            certificate["closures"]["theorem12"].update(
                declarations=len(reviewed.splitlines()) - 1, sha256=reviewed_hash)
            certificate["theorem_inventory_comparison"] = {
                "canonical_sha256": reviewed_hash, "aggregate_sha256": reviewed_hash,
                "names_and_kinds_identical": True, "declarations": len(reviewed.splitlines()) - 1,
                "owner_change_count": 0, "owner_changes": []}
            certificate["theorem_inventory_comparison"]["receipt_sha256"] = hashlib.sha256(
                (json.dumps(certificate["theorem_inventory_comparison"], indent=2, sort_keys=True) + "\n").encode()).hexdigest()
            content = checker.PROOF_RE.sub("", self.content).replace(r"\end{theorem}",
                "\\end{theorem}\n\\begin{proof}\n\\proves{thm:1.2}\n\\leanok\n"
                "Compiled term and observed closure/replay record.\n\\end{proof}", 1)
            (root / "blueprint/src").mkdir(parents=True)
            (root / "blueprint/src/content.tex").write_text(content)
            def invoke(cert, text=content):
                (root / "certificates/KERNEL_CERTIFICATE.json").write_text(json.dumps(cert))
                (root / "blueprint/src/content.tex").write_text(text)
                return subprocess.run([sys.executable, str(ROOT / "scripts/check_blueprint.py"),
                                       "--root", str(root)], capture_output=True, text=True)
            result = invoke(certificate)
            self.assertEqual(result.returncode, 0, result.stderr)
            for field, value in [("status", "PARTIAL"), ("named_declarations_checked", 49),
                                 ("result_map_sha256", "0" * 64),
                                 ("imported_bodies_independently_replayed", True),
                                 ("kernel_replays", [])]:
                forged = copy.deepcopy(certificate)
                forged[field] = value
                self.assertNotEqual(invoke(forged).returncode, 0, field)
            forged = copy.deepcopy(certificate)
            forged["included_lean_source_sha256"][next(iter(source_hashes))] = "0" * 64
            self.assertNotEqual(invoke(forged).returncode, 0)
            forged = copy.deepcopy(certificate)
            forged["named_axioms"]["EulerLean.Euler.theorem12"].append("sorryAx")
            self.assertNotEqual(invoke(forged).returncode, 0)
            forged = copy.deepcopy(certificate)
            forged["kernel_input_objects"]["unchanged"] = False
            self.assertNotEqual(invoke(forged).returncode, 0)
            forged = copy.deepcopy(certificate)
            del forged["kernel_input_objects"]["owners"]["toolchain"]
            self.assertNotEqual(invoke(forged).returncode, 0)
            forged = copy.deepcopy(certificate)
            forged["audit_tool_sha256"]["release_verify.py"] = "0" * 64
            self.assertNotEqual(invoke(forged).returncode, 0)
            for field, value in [("canonical_theorem_inventory", {}), ("commands", []),
                                 ("theorem_inventory_comparison", {})]:
                forged = copy.deepcopy(certificate)
                forged[field] = value
                self.assertNotEqual(invoke(forged).returncode, 0, field)
            forged = copy.deepcopy(certificate)
            forged["canonical_theorem_inventory"]["sha256"] = "0" * 64
            self.assertNotEqual(invoke(forged).returncode, 0)
            forged = copy.deepcopy(certificate)
            forged["canonical_theorem_inventory"]["command"]["exit"] = 1
            self.assertNotEqual(invoke(forged).returncode, 0)
            forged = copy.deepcopy(certificate)
            forged["theorem_inventory_comparison"]["names_and_kinds_identical"] = False
            self.assertNotEqual(invoke(forged).returncode, 0)
            self.assertNotEqual(invoke(certificate, content + r"\leanok").returncode, 0)


if __name__ == "__main__":
    unittest.main()
