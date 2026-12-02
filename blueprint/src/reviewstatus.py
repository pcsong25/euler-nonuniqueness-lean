r"""Local plasTeX extension: statement borders and recorded kernel-coverage fills.

Upstream LeanBlueprint still parses \lean and \uses and builds the graph. This
small adapter applies the statement policy of SEMANTIC_STATUS.json and the
separate verified kernel receipt. It does not itself execute kernel replay.
"""
import json
from pathlib import Path
import sys


def ProcessOptions(options, document):
    root = Path("../..").resolve()
    sys.path.insert(0, str(root / "scripts"))
    from check_blueprint import kernel_proof_coverage
    kernel = kernel_proof_coverage(root, json.loads((root / "reports/RESULT_MAP.json").read_text()))
    covered = set(kernel["approved_declarations"])
    records = json.loads(Path("../SEMANTIC_STATUS.json").read_text())["results"]
    states = {r["node"]: r["status"] for r in records}
    def install():
        graph = document.userdata["dep_graph"]
        graph["colorizer"] = lambda n: {
            "statement_approved": "#197357",
            "pending_full_scope_review": "#9A6B23",
            "unresolved_source_scope": "#B33B39",
        }[states[n.id]]
        graph["fillcolorizer"] = lambda n: ("#D6F0DF" if kernel["status"] == "PASS" and
            states[n.id] == "statement_approved" and set(n.userdata.get("leandecls", [])) <= covered
            else "#FFFFFF")
        graph["legend"] = [
            ("Green border / statement check", "Independent expanded-statement correspondence approval only; no new proof-subclosure replay claim."),
            ("Green fill / proof check", "Successful full-coverage receipt: compiled terms, transitive body/axiom audit and recorded kernel replay scope. Manual proof-body rereading is separate."),
            ("White fill", "No successful complete kernel coverage receipt authorizes a proof mark for this node."),
            ("Amber border", "Mapped declaration; full separately quantified source scope awaits independent review."),
            ("Red border", "Unresolved source-scope discrepancy; see the semantic status manifest."),
            ("Dashed arrows", "Curated mathematical architecture uses, not kernel declaration dependencies."),
            ("Boxes / ellipses", "Definitions / theorem-like results."),
        ]
    document.addPostParseCallbacks(170, install)
