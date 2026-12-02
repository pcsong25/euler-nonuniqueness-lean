r"""Local plasTeX extension: graph colors mean semantic scope, never proof replay.

Upstream LeanBlueprint still parses \lean and \uses and builds the graph. This
small adapter replaces its default formalization legend with the stricter
statement-correspondence policy of SEMANTIC_STATUS.json.
"""
import json
from pathlib import Path


def ProcessOptions(options, document):
    records = json.loads(Path("../SEMANTIC_STATUS.json").read_text())["results"]
    states = {r["node"]: r["status"] for r in records}
    def install():
        graph = document.userdata["dep_graph"]
        graph["colorizer"] = lambda n: {
            "statement_approved": "#197357",
            "pending_full_scope_review": "#9A6B23",
            "unresolved_source_scope": "#B33B39",
        }[states[n.id]]
        graph["fillcolorizer"] = lambda n: {
            "statement_approved": "#F3FAF6",
            "pending_full_scope_review": "#FFF9EF",
            "unresolved_source_scope": "#FCEDEE",
        }[states[n.id]]
        graph["legend"] = [
            ("Green border / statement check", "Independent expanded-statement correspondence approval only; no new proof-subclosure replay claim."),
            ("Amber border", "Mapped declaration; full separately quantified source scope awaits independent review."),
            ("Red border", "Unresolved source-scope discrepancy: Proposition 4.6."),
            ("Dashed arrows", "Curated mathematical architecture uses, not kernel declaration dependencies."),
            ("Boxes / ellipses", "Definitions / theorem-like results."),
        ]
    document.addPostParseCallbacks(170, install)
