#!/usr/bin/env python3
"""Fail-closed blueprint scope/marking gate; optional compiled Lean name check.

This is a dependency-free compatibility wrapper for upstream leanblueprint's
`checkdecls` contract (one fully qualified name per blueprint/lean_decls line).
It uses `lake env lean` and #check rather than adding a Lake dependency. It does
not build Lean modules, prove source equivalence, or perform an axiom audit.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
APPROVED_STATEMENTS = frozenset({"Definition 1.1", "Theorem 1.2", "Proposition 4.6"})
STATES = {"statement_approved", "pending_full_scope_review", "unresolved_source_scope"}
NODE_RE = re.compile(r"\\begin\{(definition|theorem|proposition|lemma|corollary)\}(.*?)\\end\{\1\}", re.S)


class BlueprintError(ValueError):
    pass


def validate(result_map: dict, status: dict, nodes: list[dict], content: str,
             require_complete: bool = False) -> dict:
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
        if state == "statement_approved" and node["label"] not in APPROVED_STATEMENTS:
            raise BlueprintError(f"unapproved semantic promotion: {node['label']}")
        if state == "statement_approved" and not record.get("evidence"):
            raise BlueprintError(f"missing independent statement evidence: {node['label']}")
        if node["label"] == "Proposition 4.6" and state == "statement_approved":
            if (record.get("evidence") != "reports/AUTHOR_SCOPE_CLARIFICATION.md" or
                record.get("scope_code") != "prepared_section62_and_admitted_phase" or
                record.get("asserts_unconditional_crossings") is not False):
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
    # Reject macros hidden outside the 36 checked nodes as well.
    if len(re.findall(r"\\leanok\b", content)) != len(marked):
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
            "proof_subclosure_review": "not asserted by this gate"}


def load_and_validate(root: Path, require_complete: bool = False) -> dict:
    result_map = json.loads((root / "reports/RESULT_MAP.json").read_text())
    status = json.loads((root / "blueprint/SEMANTIC_STATUS.json").read_text())
    nodes = json.loads((root / "blueprint/NODES.json").read_text())
    content = (root / "blueprint/src/content.tex").read_text()
    report = validate(result_map, status, nodes, content, require_complete)
    for record in status["results"]:
        if record["status"] == "statement_approved" and not (root / record["evidence"]).is_file():
            raise BlueprintError(f"missing semantic approval evidence file: {record['evidence']}")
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
