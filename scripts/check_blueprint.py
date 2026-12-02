#!/usr/bin/env python3
"""Fail-closed blueprint scope/marking gate; optional compiled Lean name check.

This is a dependency-free compatibility wrapper for upstream leanblueprint's
`checkdecls` contract (one fully qualified name per blueprint/lean_decls line).
It uses `lake env lean` and #check rather than adding a Lake dependency. It does
not build Lean modules, prove source equivalence, or perform an axiom audit.
"""
from __future__ import annotations

import argparse
import hashlib
import gzip
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCE_PDF_SHA256 = "cd8b2f88c5a4be282cc967b8aea80a217043018fedc9aaaf56918a551def52f2"
STATES = {"statement_approved", "pending_full_scope_review", "unresolved_source_scope"}
NODE_RE = re.compile(r"\\begin\{(definition|theorem|proposition|lemma|corollary)\}(.*?)\\end\{\1\}", re.S)
PROOF_RE = re.compile(r"\\begin\{proof\}(.*?)\\end\{proof\}", re.S)
ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
KERNEL_MODULES = {"EulerLean.Euler.Theorem12Actual", "EulerLean.Euler.Definition11Distribution",
                  "EulerLean.Patch.Proposition46"}


class BlueprintError(ValueError):
    pass


def kernel_proof_coverage(root: Path, mapping: dict) -> dict:
    """Validate the actual release verifier's coverage receipt, never PASS alone.

    This validates recorded evidence and source identity. It does not rerun Lean
    or reconstruct missing logs, and does not assert manual proof-body review.
    """
    path = root / "certificates/KERNEL_CERTIFICATE.json"
    certificate = json.loads(path.read_text()) if path.is_file() else {}
    status = certificate.get("status", "UNRECORDED")
    if status != "PASS":
        return {"status": status, "approved_declarations": [],
                "scope": "No successful complete kernel coverage receipt; no proof marks authorized"}

    def require(condition, message):
        if not condition:
            raise BlueprintError("invalid kernel proof receipt: " + message)

    expected = {r["label"]: {d["name"] for d in r["declarations"]} for r in mapping["results"]}
    names = set().union(*expected.values())
    observed_rows = certificate.get("results", [])
    observed = {r["label"]: set(r["declarations"]) for r in observed_rows}
    require(len(observed_rows) == 36 and observed == expected, "all 36 results and exact names required")
    require(certificate.get("named_results_checked") == 36 and
            certificate.get("named_declarations_checked") == len(names), "incomplete named declaration coverage")
    require(certificate.get("errors") == [], "verification errors are present or unrecorded")
    named_axioms = certificate.get("named_axioms", {})
    require(set(named_axioms) == names and
            all(set(axes) <= ALLOWED_AXIOMS for axes in named_axioms.values()), "missing or forbidden named axioms")
    closures = certificate.get("closures", {})
    for label in ("theorem12", "definition11", "proposition46", "realize46", "all36-union"):
        closure = closures.get(label, {})
        require(set(closure.get("axioms", [])) == ALLOWED_AXIOMS and
                closure.get("declarations", 0) > 0 and
                re.fullmatch(r"[0-9a-f]{64}", closure.get("sha256", "")), "missing audited closure " + label)
    require(certificate.get("theorem_inventory_matches_reviewed") is True, "reviewed theorem inventory mismatch")
    for field in ("build_source_commit", "verification_source_commit"):
        require(bool(re.fullmatch(r"[0-9a-f]{40}", certificate.get(field, ""))), "missing source baseline " + field)
    require(bool(re.fullmatch(r"[0-9a-f]{64}", certificate.get("build_certificate_sha256", ""))),
            "missing successful build receipt fingerprint")
    require(certificate.get("result_map_sha256") == hashlib.sha256(
        (root / "reports/RESULT_MAP.json").read_bytes()).hexdigest(), "stale result map")
    manifest = json.loads((root / "certificates/SOURCE_MANIFEST.json").read_text())
    require(manifest.get("original_certified_revision") == mapping["source_revision"], "unknown frozen source revision")
    frozen = {r["path"]: r["export_sha256"] for r in manifest["files"] if r["path"].endswith(".lean")}
    hashes = certificate.get("included_lean_source_sha256", {})
    require(certificate.get("included_lean_files_checked") == len(hashes) and
            set(frozen) <= set(hashes), "incomplete included Lean source fingerprint coverage")
    require({d["path"] for r in mapping["results"] for d in r["declarations"]} <= set(frozen),
            "mapped declaration source absent from frozen manifest")
    for relative, expected_hash in hashes.items():
        source = root / relative
        require(not Path(relative).is_absolute() and ".." not in Path(relative).parts and
                source.is_file() and not source.is_symlink(), "unknown included source " + relative)
        require(hashlib.sha256(source.read_bytes()).hexdigest() == expected_hash,
                "included Lean source changed: " + relative)
        if relative in frozen:
            require(expected_hash == frozen[relative], "frozen source receipt mismatch: " + relative)
    # Preserve the exact historical import context. Aggregate module ownership
    # may select a different lazily generated theorem copy, and is recorded
    # separately without weakening this byte-for-byte canonical gate.
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from release_verify import CANONICAL_AUDIT_SOURCE, lean_command, validate_inventory_comparison
    reviewed_path = root / "reports/THEOREM12_DEPENDENCIES.tsv.gz"
    reviewed_gzip = reviewed_path.read_bytes()
    reviewed = gzip.decompress(reviewed_gzip)
    reviewed_hash = hashlib.sha256(reviewed).hexdigest()
    canonical = certificate.get("canonical_theorem_inventory", {})
    require(canonical.get("matches_reviewed_bytes") is True and
            canonical.get("sha256") == reviewed_hash == canonical.get("reviewed_decompressed_sha256") and
            canonical.get("reviewed_gzip_sha256") == hashlib.sha256(reviewed_gzip).hexdigest(),
            "canonical theorem inventory does not match the complete reviewed bytes")
    require(canonical.get("source") == CANONICAL_AUDIT_SOURCE and
            canonical.get("source_sha256") == hashes.get(CANONICAL_AUDIT_SOURCE) == frozen.get(CANONICAL_AUDIT_SOURCE),
            "canonical audit source differs from frozen source")
    command = canonical.get("command", {})
    require(command.get("label") == "canonical-theorem-closure" and command.get("exit") == 0 and
            command.get("command") == lean_command(root, root / CANONICAL_AUDIT_SOURCE) and
            isinstance(command.get("log"), str) and command["log"] and
            bool(re.fullmatch(r"[0-9a-f]{64}", command.get("log_sha256", ""))) and
            certificate.get("commands", []).count(command) == 1,
            "canonical inventory lacks its successful exact-source command/log receipt")
    comparison = certificate.get("theorem_inventory_comparison", {})
    try:
        validate_inventory_comparison(reviewed, comparison)
    except ValueError as error:
        raise BlueprintError("invalid kernel proof receipt: " + str(error)) from error
    require(comparison.get("aggregate_sha256") == closures["theorem12"]["sha256"] and
            comparison.get("declarations") == closures["theorem12"]["declarations"],
            "aggregate inventory receipt differs from audited closure")
    receipt_data = {key: value for key, value in comparison.items() if key != "receipt_sha256"}
    require(comparison.get("receipt_sha256") == hashlib.sha256(
        (json.dumps(receipt_data, indent=2, sort_keys=True) + "\n").encode()).hexdigest(),
        "module relocation receipt fingerprint differs")
    replays = certificate.get("kernel_replays", [])
    require(KERNEL_MODULES <= {r.get("module") for r in replays if r.get("exit") == 0},
            "missing successful named kernel replays")
    mode = certificate.get("kernel_replay_mode")
    require(mode in {"named", "fresh"}, "unknown kernel replay scope")
    fresh = [r for r in replays if r.get("module") == "EulerLean" and
             r.get("fresh_imports") is True and r.get("exit") == 0]
    require(certificate.get("imported_bodies_independently_replayed") is bool(fresh) and
            (mode != "fresh" or len(fresh) == 1), "imported-body replay claim lacks observed fresh replay")
    controls = certificate.get("negative_controls", {})
    require(all(controls.get(key) is True for key in ("type_mismatch", "sorry", "custom-axiom", "unsafe_body")),
            "missing successful trust negative controls")
    objects = certificate.get("kernel_input_objects", {})
    packages = {p["name"] for p in json.loads((root / "lake-manifest.json").read_text())["packages"]}
    owners = objects.get("owners", {})
    require(set(owners) == {"project", "toolchain"} | {"package:" + p for p in packages} and
            all(isinstance(n, int) and n >= 0 for n in owners.values()) and
            owners.get("project", 0) > 0 and owners.get("toolchain", 0) > 0 and
            objects.get("file_count") == sum(owners.values()) and objects.get("bytes", 0) > 0,
            "kernel split-object snapshot omits an input owner or file count")
    require(objects.get("unchanged") is True and objects.get("snapshot_timing") and
            re.fullmatch(r"[0-9a-f]{64}", objects.get("before_snapshot_sha256", "")) and
            objects.get("before_snapshot_sha256") == objects.get("after_snapshot_sha256"),
            "kernel split-object inputs lack unchanged before/after snapshot receipts")
    compile_coverage = certificate.get("project_compile_receipt_coverage", {})
    counts = [compile_coverage.get(key) for key in ("all_emitted_parts_modules", "legacy_main_only_modules")]
    require(all(isinstance(n, int) and n >= 0 for n in counts) and sum(counts) > 0 and
            sum(counts) == certificate.get("compiled_modules") and compile_coverage.get("qualification"),
            "missing or unqualified project compile-part receipt coverage")
    tools = certificate.get("audit_tool_sha256", {})
    require(set(tools) == {"release_verify.py", "release_build.py", "declaration_inventory.py", "trust_scan.py"},
            "missing actual audit-tool fingerprints")
    for name, expected_hash in tools.items():
        require(hashlib.sha256((root / "scripts" / name).read_bytes()).hexdigest() == expected_hash,
                "audit tool changed: " + name)
    return {"status": "PASS", "approved_declarations": sorted(names),
            "certificate_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "kernel_replay_mode": mode, "imported_bodies_independently_replayed": bool(fresh),
            "build_source_commit": certificate["build_source_commit"],
            "verification_source_commit": certificate["verification_source_commit"],
            "kernel_input_objects_unchanged": True,
            "canonical_theorem_inventory_sha256": reviewed_hash,
            "aggregate_owner_changes": comparison["owner_change_count"],
            "project_compile_receipt_coverage": compile_coverage,
            "scope": "Compiled mapped terms, transitive body/axiom audit and recorded kernel replay scope; manual proof-body rereading not asserted"}


def validate(result_map: dict, status: dict, nodes: list[dict], content: str,
             require_complete: bool = False, approvals: dict | None = None,
             proof_coverage: dict | None = None) -> dict:
    rows = result_map["results"]
    labels = [r["label"] for r in rows]
    if len(labels) != 36 or len(set(labels)) != 36:
        raise BlueprintError("RESULT_MAP must contain exactly 36 distinct manuscript results")
    if status.get("source_revision") != result_map.get("source_revision"):
        raise BlueprintError("semantic status and RESULT_MAP source revisions differ")
    records = status.get("results", [])
    by_label = {r["label"]: r for r in records}
    if len(by_label) != len(records) or set(by_label) != set(labels):
        raise BlueprintError("semantic status must cover each result exactly once")
    if approvals is None or approvals.get("source_revision") != result_map.get("source_revision"):
        raise BlueprintError("missing approval receipts or unknown receipt source revision")
    receipts = approvals.get("receipts", [])
    by_receipt = {r["label"]: r for r in receipts}
    if len(by_receipt) != len(receipts) or not set(by_receipt) <= set(labels):
        raise BlueprintError("duplicate or unknown semantic approval receipt")
    if len(nodes) != 36 or {n["label"] for n in nodes} != set(labels):
        raise BlueprintError("architecture nodes must cover all 36 manuscript results")
    by_id = {n["id"]: n for n in nodes}
    if len(by_id) != 36:
        raise BlueprintError("duplicate architecture node id")
    expected_decls = {d["name"] for r in rows for d in r["declarations"]}
    row_names = {r["label"]: {d["name"] for d in r["declarations"]} for r in rows}
    seen_nodes, seen_decls, marked = set(), set(), set()
    edges = {}
    for kind, body in NODE_RE.findall(content):
        ids = re.findall(r"\\label\{([^}]+)\}", body)
        if len(ids) != 1 or ids[0] not in by_id or ids[0] in seen_nodes:
            raise BlueprintError("each theorem environment needs one unique known label")
        node_id = ids[0]
        node = by_id[node_id]
        seen_nodes.add(node_id)
        record = by_label[node["label"]]
        if record.get("node") != node_id:
            raise BlueprintError(f"semantic graph node substitution: {node['label']}")
        state = record.get("status")
        if state not in STATES:
            raise BlueprintError(f"unknown semantic status for {node['label']}")
        if state == "statement_approved" and not record.get("evidence"):
            raise BlueprintError(f"missing independent statement evidence: {node['label']}")
        if state == "statement_approved":
            receipt = by_receipt.get(node["label"])
            if receipt is None:
                raise BlueprintError(f"missing approved statement receipt: {node['label']}")
            if (receipt.get("source_revision") != result_map["source_revision"] or
                receipt.get("pdf_sha256") != SOURCE_PDF_SHA256 or
                receipt.get("review_kind") != "expanded_statement_correspondence" or
                not receipt.get("reviewer") or not receipt.get("scope_description") or
                receipt.get("evidence") != record["evidence"] or
                set(receipt.get("declarations", [])) != row_names[node["label"]]):
                raise BlueprintError(f"invalid source/names/scope/evidence in semantic receipt: {node['label']}")
        if node["label"] == "Proposition 4.6" and state == "statement_approved":
            if (record.get("author_scope_evidence") != "reports/AUTHOR_SCOPE_CLARIFICATION.md" or
                record.get("scope_code") != "prepared_section62_and_admitted_phase" or
                record.get("asserts_unconditional_crossings") is not False or
                receipt.get("scope_code") != record["scope_code"] or
                receipt.get("author_scope_evidence") != record["author_scope_evidence"]):
                raise BlueprintError("Proposition 4.6 approval requires the explicit inherited-scope author clarification")
            if "prepared" not in node["summary"].lower() or "phase" not in node["summary"].lower():
                raise BlueprintError("Proposition 4.6 description omits its inherited restrictions")
        if re.search(r"\\(?:mathlibok|proves)\b", body):
            raise BlueprintError("proof/mathlib green marks are not authorized by this statement review")
        has_mark = bool(re.search(r"\\leanok\b", body))
        if has_mark != (state == "statement_approved"):
            raise BlueprintError(f"forged or missing leanok mark: {node['label']}")
        if has_mark:
            marked.add(node["label"])
        decl_lists = re.findall(r"\\lean\{([^}]+)\}", body)
        decls = {d.strip() for group in decl_lists for d in group.split(",") if d.strip()}
        if decls != row_names[node["label"]]:
            raise BlueprintError(f"declaration mapping differs for {node['label']}")
        seen_decls.update(decls)
        refs = {x.strip() for group in re.findall(r"\\uses\{([^}]+)\}", body)
                for x in group.split(",") if x.strip()}
        if refs != set(node["uses"]) or not refs <= set(by_id):
            raise BlueprintError(f"invalid architecture dependencies: {node['label']}")
        edges[node_id] = refs
    if seen_nodes != set(by_id) or seen_decls != expected_decls:
        raise BlueprintError("blueprint omits or duplicates a manuscript node/declaration")
    if set(by_receipt) != marked:
        raise BlueprintError("approval receipts and approved statement marks differ")
    proof_marked = set()
    covered = set((proof_coverage or {}).get("approved_declarations", []))
    for body in PROOF_RE.findall(content):
        ids = re.findall(r"\\proves\{([^}]+)\}", body)
        if len(ids) != 1 or ids[0] not in by_id or ids[0] in proof_marked:
            raise BlueprintError("proof environment requires one unique known proves target")
        node_id = ids[0]
        label = by_id[node_id]["label"]
        if (proof_coverage or {}).get("status") != "PASS" or label not in marked or not row_names[label] <= covered:
            raise BlueprintError("proof green mark lacks successful kernel coverage and approved statement: " + label)
        if len(re.findall(r"\\leanok\b", body)) != 1 or re.search(r"\\(?:mathlibok|lean|label)\b", body):
            raise BlueprintError("proof environment requires exactly one authorized proof mark")
        proof_marked.add(node_id)
    if len(re.findall(r"\\proves\{", content)) != len(proof_marked):
        raise BlueprintError("proves outside an authorized proof environment")
    # Reject macros hidden outside the checked statements and proofs as well.
    if len(re.findall(r"\\leanok\b", content)) != len(marked) + len(proof_marked):
        raise BlueprintError("leanok outside an approved statement environment")
    if re.search(r"\\mathlibok\b", content):
        raise BlueprintError("unauthorized mathlibok mark")
    visiting, done = set(), set()
    def visit(node_id):
        if node_id in visiting:
            raise BlueprintError("architecture uses graph has a cycle")
        if node_id in done:
            return
        visiting.add(node_id)
        for predecessor in edges[node_id]:
            visit(predecessor)
        visiting.remove(node_id)
        done.add(node_id)
    for node_id in edges:
        visit(node_id)
    pending = [r["label"] for r in records if r["status"] != "statement_approved"]
    if require_complete and pending:
        raise BlueprintError("semantic review incomplete: " + ", ".join(pending))
    return {"nodes": len(seen_nodes), "declarations": len(seen_decls),
            "statement_approved": sorted(marked), "not_approved": len(pending),
            "proof_marked": sorted(proof_marked),
            "proof_subclosure_review": "not asserted by this gate"}


def load_and_validate(root: Path, require_complete: bool = False) -> dict:
    result_map = json.loads((root / "reports/RESULT_MAP.json").read_text())
    status = json.loads((root / "blueprint/SEMANTIC_STATUS.json").read_text())
    approvals = json.loads((root / "blueprint/SEMANTIC_APPROVALS.json").read_text())
    nodes = json.loads((root / "blueprint/NODES.json").read_text())
    content = (root / "blueprint/src/content.tex").read_text()
    proof_coverage = kernel_proof_coverage(root, result_map)
    report = validate(result_map, status, nodes, content, require_complete, approvals, proof_coverage)
    report["kernel_proof_coverage"] = proof_coverage
    for record in status["results"]:
        if record["status"] == "statement_approved" and not (root / record["evidence"]).is_file():
            raise BlueprintError(f"missing semantic approval evidence file: {record['evidence']}")
        if record.get("author_scope_evidence") and not (root / record["author_scope_evidence"]).is_file():
            raise BlueprintError("missing author scope clarification evidence")
    expected = {d["name"] for r in result_map["results"] for d in r["declarations"]}
    listed = (root / "blueprint/lean_decls").read_text().splitlines()
    if len(listed) != len(expected) or set(listed) != expected:
        raise BlueprintError("blueprint/lean_decls must list the exact mapped declarations once")
    source = (root / "blueprint/CheckDeclarations.lean").read_text()
    if set(re.findall(r"^#check (\S+)$", source, re.M)) != expected:
        raise BlueprintError("standalone Lean declaration checklist is stale")
    return report


def check_compiled_declarations(root: Path, project: Path) -> dict:
    checklist = root / "blueprint/CheckDeclarations.lean"
    # No build/update command occurs here; the caller supplies a built checkout.
    command = ["lake", "env", "lean", str(checklist)]
    completed = subprocess.run(command, cwd=project, text=True, capture_output=True)
    if completed.returncode:
        raise BlueprintError("compiled Lean declaration check failed:\n" + completed.stdout + completed.stderr)
    return {"command": command, "compiled_project": str(project),
            "status": "checked", "scope": "name existence and elaboration only"}


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--require-complete", action="store_true")
    parser.add_argument("--checkdecls", action="store_true")
    parser.add_argument("--lean-project", type=Path,
                        help="already built locked checkout; required for --checkdecls")
    args = parser.parse_args(argv)
    try:
        root = args.root.resolve()
        report = load_and_validate(root, args.require_complete)
        if args.checkdecls:
            if args.lean_project is None:
                raise BlueprintError("--checkdecls requires --lean-project; no cache provenance is inferred")
            report["compiled_declarations"] = check_compiled_declarations(root, args.lean_project.resolve())
        else:
            report["compiled_declarations"] = "not checked by this invocation"
        print(json.dumps(report, indent=2))
        return 0
    except (BlueprintError, OSError, ValueError, KeyError) as exc:
        print(f"blueprint gate failed: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
