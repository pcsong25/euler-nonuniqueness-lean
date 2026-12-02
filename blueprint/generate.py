#!/usr/bin/env python3
"""Generate actual LeanBlueprint inputs and local declaration-source navigation."""
from __future__ import annotations
import html
import hashlib
import json
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parents[1]
BP = ROOT / "blueprint"
SOURCE_URL = "https://arxiv.org/pdf/2610.40553v1"
sys.path.insert(0, str(ROOT / "scripts"))
from check_blueprint import kernel_proof_coverage


def tex(text: str) -> str:
    return "".join({"\\": r"\textbackslash{}", "_": r"\_", "%": r"\%", "&": r"\&",
                    "#": r"\#", "{": r"\{", "}": r"\}"}.get(c, c) for c in text)


def runtime_notices() -> None:
    """Carry the audited runtime notices and corresponding sources into HTML."""
    destination = BP / "web/third_party"
    shutil.copytree(BP / "third_party", destination, dirs_exist_ok=True)
    manifest = json.loads((destination / "ASSET_MANIFEST.json").read_text())
    licenses = json.loads((destination / "LICENSE_FILE_PROVENANCE.json").read_text())
    for row in manifest["source_artifacts"] + licenses["license_files"]:
        path = destination / row.get("local_path", row.get("path"))
        if hashlib.sha256(path.read_bytes()).hexdigest() != row["sha256"]:
            raise ValueError("Runtime source/notice fingerprint mismatch: " + path.name)
    if (BP / "web/js").is_dir():
        for row in manifest["assets"]:
            path = BP / "web" / row["path"]
            if hashlib.sha256(path.read_bytes()).hexdigest() != row["sha256"]:
                raise ValueError("Browser runtime asset fingerprint mismatch: " + row["path"])
    files = sorted(p.relative_to(destination).as_posix() for p in destination.rglob("*")
                   if p.is_file() and p.name != "index.html")
    links = "\n".join('<li><a href="' + html.escape(name, quote=True) + '">' +
                      html.escape(name) + '</a></li>' for name in files)
    destination.joinpath("index.html").write_text(
        '<!doctype html><meta charset="utf-8"><title>Blueprint runtime notices and source</title>'
        '<style>body{max-width:70rem;margin:2rem auto;padding:0 1rem;font:16px/1.5 sans-serif}</style>'
        '<h1>Blueprint runtime notices and source</h1>'
        '<p>The browser components retain their individual licenses. Read '
        '<a href="README.md">the attribution, license and source explanation</a>. '
        'The source archives accompany the unchanged Graphviz WebAssembly runtime and its bindings. '
        'The manifest records exact asset comparisons and the limits of the audit.</p><ul>' +
        links + '</ul>')
    marker = 'id="runtime-license-notice"'
    notice = ('<footer ' + marker + '><p><a href="third_party/NOTICE.html">'
              'Browser runtime licenses, notices and corresponding source</a></p></footer>')
    for page in (BP / "web").glob("*.html"):
        content = page.read_text()
        if marker not in content:
            content = content.replace("</body>", notice + "</body>") if "</body>" in content else content + notice
            page.write_text(content)


def generate() -> None:
    mapping = json.loads((ROOT / "reports/RESULT_MAP.json").read_text())
    kernel = kernel_proof_coverage(ROOT, mapping)
    covered = set(kernel["approved_declarations"])
    if kernel["status"] == "PASS":
        proof_summary = ("Green proof marks record compiled mapped terms, transitive body/axiom audit, "
                         "and the recorded " + kernel["kernel_replay_mode"] + " kernel replay scope. " +
                         ("Imported bodies were independently replayed in the fresh aggregate run. "
                          if kernel["imported_bodies_independently_replayed"] else
                          "Imported bodies were not independently replayed by that named-module run. ") +
                         "This does not assert complete manual rereading of every proof body.")
    else:
        proof_summary = ("Proof fills remain white: the current complete kernel coverage receipt is " +
                         kernel["status"] + ". No proof green marks are authorized.")
    (BP / "src/kernel-summary.tex").write_text(proof_summary + "\n")
    rows = {r["label"]: r for r in mapping["results"]}
    nodes = json.loads((BP / "NODES.json").read_text())
    statuses = json.loads((BP / "SEMANTIC_STATUS.json").read_text())
    states = {r["label"]: r for r in statuses["results"]}
    counts = {key: sum(r["status"] == key for r in states.values()) for key in
              ("statement_approved", "pending_full_scope_review", "unresolved_source_scope")}
    summary = (f"{counts['statement_approved']} statements have approved expanded correspondence; "
               f"{counts['pending_full_scope_review']} await full-scope semantic review; "
               f"{counts['unresolved_source_scope']} have unresolved source scope.")
    (BP / "src/review-summary.tex").write_text(summary + "\n")
    sections = json.loads((BP / "SECTIONS.json").read_text())
    chunks = [r"""% Generated by blueprint/generate.py from RESULT_MAP, NODES and SEMANTIC_STATUS.
\section*{Reading this blueprint}
This is a mathematical navigation map for the frozen source revision
\texttt{be1e0bd} (full revision in the source and semantic manifests).
There are 36 manuscript nodes and 50 mapped Lean declarations.
STATUS_SUMMARY
Proposition 4.6 is read under the inherited prepared-family and admitted-phase
scope explicitly clarified by the author.
The green statement marks do not assert a fresh replay of every proof subclosure.
Historical kernel certificates, the fresh reproduction status, name existence,
and semantic correspondence are separate kinds of evidence.
PROOF_SUMMARY

The dependency graph is a curated mathematical architecture map, not an export
of kernel declaration dependencies. Its edges describe the source proof's use
of results, including the joint geometry--growth argument. The final existential
theorem uses an earlier original-family construction rather than the later
supplementary Proposition 4.6 root as a premise.

All Lean buttons open a local source lookup generated from the result map;
they are not links to a nonexistent doc-gen site. The full formal statements,
not these short descriptions, determine the propositions proved in Lean.
The supplied manuscript is not redistributed here; source pages refer to the
pinned arXiv version. See the semantic correspondence and PDE referee guides
in the repository's \texttt{docs} directory.
""".replace("STATUS_SUMMARY", summary).replace("PROOF_SUMMARY", proof_summary)]
    for section in sections:
        chunks.append(r"\section{" + tex(section["title"]) + "}\n" + section["introduction"] + "\n")
        for node in [n for n in nodes if n["section"] == section["id"]]:
            row, status = rows[node["label"]], states[node["label"]]
            kind = node["label"].split()[0].lower()
            number = node["label"].split()[1]
            title = row["title"] or {"Definition 1.1": "Lagrangian Euler evolution",
                "Theorem 1.2": "Nonuniqueness from a common compact datum",
                "Corollary 6.6": "Continuity of finite transported disks and sections"}[node["label"]]
            chunks.extend([r"\renewcommand{\thetheorem}{" + number + "}\n",
                r"\begin{" + kind + "}[" + tex(title) + "]\n",
                r"\label{" + node["id"] + "}\n",
                r"\lean{" + ", ".join(d["name"] for d in row["declarations"]) + "}\n"])
            if node["uses"]:
                chunks.append(r"\uses{" + ",".join(node["uses"]) + "}\n")
            if status["status"] == "statement_approved":
                chunks.append("\\leanok\n")
            else:
                chunks.append("\\notready\n")
            chunks.append(node["summary"] + "\n\n")
            text_status = {"statement_approved": "Expanded statement correspondence approved; proof subclosure review is not asserted here.",
                "pending_full_scope_review": "Mapped declaration; full separately quantified source scope awaits independent semantic review.",
                "unresolved_source_scope": "UNRESOLVED SOURCE SCOPE: prepared-family and measured-phase restrictions are explicit in Lean; their equivalence to the standalone source proposition is not approved."}[status["status"]]
            chunks.append(r"\par\smallskip\noindent\textbf{Review status.} " + text_status + "\n")
            chunks.append(r"\par\noindent\href{" + SOURCE_URL + "#page=" + str(row["pdf_page"]) + "}{Pinned manuscript, PDF page " + str(row["pdf_page"]) + ".}\n")
            for decl in row["declarations"]:
                chunks.append(r"\par\noindent{\footnotesize\nolinkurl{" + decl["name"] + "}}\n" +
                    r"\par\noindent{\footnotesize\nolinkurl{" + decl["path"] + ":" + str(decl["line"]) + "}}\n")
            chunks.append(r"\end{" + kind + "}\n\n")
            if kind != "definition" and status["status"] == "statement_approved" and {
                    d["name"] for d in row["declarations"]} <= covered:
                chunks.extend(["\\begin{proof}\n", r"\proves{" + node["id"] + "}\n", "\\leanok\n",
                    "Formal verification record: the mapped terms were compiled and included in the "
                    "transitive body/axiom audit, with the recorded " + kernel["kernel_replay_mode"] +
                    " kernel replay scope. See \\nolinkurl{certificates/KERNEL_CERTIFICATE.json}. "
                    "This mark does not assert complete manual proof-subclosure review.\n",
                    "\\end{proof}\n\n"])
    (BP / "src/content.tex").write_text("".join(chunks).rstrip() + "\n")
    declarations = [d for row in mapping["results"] for d in row["declarations"]]
    names = [d["name"] for d in declarations]
    (BP / "lean_decls").write_text("\n".join(names) + "\n")
    imports = sorted({d["path"].removesuffix(".lean").replace("/", ".") for d in declarations})
    (BP / "CheckDeclarations.lean").write_text(
        "-- Generated name-existence check; not a source-equivalence or axiom certificate.\n" +
        "\n".join("import " + p for p in imports) + "\n\n" +
        "\n".join("#check " + name for name in names) + "\n")
    lookup = BP / "web/source/find"
    lookup.mkdir(parents=True, exist_ok=True)
    urls = {}
    for decl in declarations:
        path = decl["path"]
        urls[decl["name"]] = "../files/" + path + ".html#L" + str(decl["line"])
        target = BP / "web/source/files" / (path + ".html")
        target.parent.mkdir(parents=True, exist_ok=True)
        lines = (ROOT / path).read_text().splitlines()
        body = "\n".join(f'<span id="L{i}" class="line"><a href="#L{i}">{i:4}</a> {html.escape(line)}</span>'
                         for i, line in enumerate(lines, 1))
        target.write_text('<!doctype html><meta charset="utf-8"><title>' + html.escape(path) + '</title>'
            '<style>body{margin:2rem;color:#142a3d;background:#fafbfc;font:14px/1.5 monospace}'
            '.line{display:block;scroll-margin:2rem}.line:target{background:#fff0b8}a{color:#58738a;text-decoration:none}</style>'
            '<h1>' + html.escape(path) + '</h1><p>Frozen release source. Declaration lookup is not generated API documentation.</p><pre>' + body + '</pre>')
    lookup.joinpath("index.html").write_text('<!doctype html><meta charset="utf-8"><title>Lean declaration source lookup</title>'
        '<h1>Lean declaration source lookup</h1><p id="message">Choose a declaration from the blueprint.</p><script>'
        'const sources=' + json.dumps(urls) + ';function go(){const n=decodeURIComponent(location.hash.startsWith("#doc/")?location.hash.slice(5):"");'
        'if(sources[n])location.replace(sources[n]);else document.getElementById("message").textContent="Unknown declaration: "+n;}'
        'window.addEventListener("hashchange",go);go();</script>')
    (BP / "SOURCE_LINKS.json").write_text(json.dumps({d["name"]: {"path": d["path"], "line": d["line"]} for d in declarations}, indent=2) + "\n")
    runtime_notices()
    print(f"Generated {len(nodes)} nodes, {len(names)} declaration checks and local source links.")


if __name__ == "__main__":
    generate()
