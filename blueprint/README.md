# Mathematical blueprint

This is an actual LeanBlueprint PDF/web project for all 36 named results. Its nine architecture sections and `\uses` graph describe the manuscript's mathematical organization, not the kernel's declaration dependency graph. Exact Lean names and source locations come from `reports/RESULT_MAP.json`.

The semantic gate authorizes statement `\leanok` marks only from the explicit per-result receipts in `SEMANTIC_APPROVALS.json`. Current counts are generated from `SEMANTIC_STATUS.json` and displayed in the PDF/web; historical AUDITED labels or declaration existence do not authorize promotion. Proposition 4.6 approval requires its explicit inherited-scope clarification evidence and cannot be promoted into an unconditioned all-rotation crossing assertion. The custom graph legend makes this distinction explicit. Historical kernel certificates and the fresh reproduction status are separate evidence; this blueprint does not announce a new complete proof-subclosure review.

Proof `\leanok` marks and green graph fills additionally require a successful `certificates/KERNEL_CERTIFICATE.json` from the release verifier, with exact 36-result/50-name coverage, permitted named and transitive axioms, matching frozen/current included Lean source hashes, result-map fingerprint, build baseline and receipt, successful recorded kernel replays and trust negative controls. The receipt must include unchanged before/after snapshots of all main/server/private kernel inputs under the project, every pinned public package cache and toolchain, plus actual audit-tool hashes. The separate compile-part coverage retains the explicit qualification of any legacy main-only compilation receipts. A `PARTIAL` receipt keeps proof fills white. The recorded `named` versus `fresh` replay scope and imported-body replay flag remain explicit; neither scope means that every mathematical proof body was manually reread. Tests reject a bare or stale PASS, incomplete coverage, missing split-input owners, mutated audit tools, forbidden axioms and hidden proof marks. Regenerate after the successful certificate is promoted into place.

Use the pinned tool from `https://github.com/PatrickMassot/leanblueprint` at revision `56e066d30fb7b608a63f4241fee80982d7eae3ef`. The upstream `new` command is not used: it can alter Lake dependencies. With that tool installed in `.venv` and XeLaTeX/latexmk available, run from the repository root:

```sh
python3 blueprint/generate.py
python3 scripts/check_blueprint.py
python3 -m unittest discover -s tests -p test_blueprint.py
export PATH="$PWD/.venv/bin:$PATH"
.venv/bin/leanblueprint pdf
.venv/bin/leanblueprint web
python3 blueprint/generate.py
python3 scripts/check_blueprint.py
```

The second generator invocation ensures the local source lookup accompanies the generated web. Outputs are `print/print.pdf`, `web/index.html` and `web/dep_graph_document.html`. Serve `web/` on localhost to view the graph's WebAssembly assets; no public hosting is configured. The standard web theme may fetch MathJax from its configured CDN.

The pinned `plastexdepgraph` browser runtime is retained unchanged. Its virtual filesystem and upstream build strings are covered by exact path-and-byte fingerprint exceptions in the [CI privacy policy](../docs/CI.md); this does not exempt personal paths in other output files.

`SOURCE_LINKS.json` and `web/source/` are a local declaration-to-source lookup. LeanBlueprint's Lean buttons resolve there; this is explicitly source navigation, not a claimed doc-gen API site.

To check compiled name existence against an already built locked checkout:

```sh
python3 scripts/check_blueprint.py --checkdecls --lean-project /path/to/built/checkout
```

This compatibility wrapper implements the upstream `checkdecls` input contract (the names in `blueprint/lean_decls`) using a standalone `CheckDeclarations.lean` with actual imports and `#check` commands. It invokes `lake env lean`, never `lake build` or `lake update`, and adds no package or manifest entry. Unlike upstream `leanblueprint checkdecls`, it therefore does not require `lake exe checkdecls`. Name existence does not approve semantics or audit axioms.

`python3 scripts/check_blueprint.py --require-complete` is a separate semantic release gate. It is **expected to fail** while any source-scope review is pending or unresolved. Do not mask that failure or infer approval from the default structural check succeeding. Tests reject forged green marks, a forged promotion of Proposition 4.6, substituted declaration names, unknown dependencies and a failed Lean subprocess.

The TeX compatibility macros were adapted from the Apache-2.0-licensed upstream templates at the pinned revision. The project uses the installed upstream parser, renderer and dependency-graph plugin; it does not vendor or alter the LeanBlueprint implementation.

The complete successful local Python environment is frozen in `requirements.txt` (20 exact distributions, including the Git-pinned upstream). The observed local runtime was Python 3.14 on macOS arm64. Linux CI uses Python 3.12; that platform/runtime has not yet been observed by this local documentation run. Local command timings, exit codes and artifact hashes are recorded under the ignored `certificates/runs/blueprint-local/` directory.

The exact upstream [Apache-2.0 license](../LICENSES/LeanBlueprint-Apache-2.0.txt) is retained; its hash is in [NOTICE](../NOTICE). Python tooling is fetched separately at the pinned revisions and is not vendored into the source export.
