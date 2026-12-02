# Mathematical blueprint

This is an actual LeanBlueprint PDF/web project for all 36 named results. Its nine architecture sections and `\uses` graph describe the manuscript's mathematical organization, not the kernel's declaration dependency graph. Exact Lean names and source locations come from `reports/RESULT_MAP.json`.

The semantic gate authorizes statement `\leanok` marks only from the explicit per-result receipts in `SEMANTIC_APPROVALS.json`. Current counts are generated from `SEMANTIC_STATUS.json` and displayed in the PDF/web; historical AUDITED labels or declaration existence do not authorize promotion. Proposition 4.6 approval requires its explicit inherited-scope clarification evidence and cannot be promoted into an unconditioned all-rotation crossing assertion. The custom graph legend makes this distinction explicit. Historical kernel certificates and the fresh reproduction status are separate evidence; this blueprint does not announce a new complete proof-subclosure review.

Proof `\leanok` marks and green graph fills additionally require a successful `certificates/KERNEL_CERTIFICATE.json` from the release verifier, with exact 36-result/50-name coverage, permitted named and transitive axioms, matching frozen/current included Lean source hashes, result-map fingerprint, build baseline and receipt, successful recorded kernel replays and trust negative controls. The receipt must include unchanged before/after snapshots of all main/server/private kernel inputs under the project, every pinned public package cache and toolchain, plus actual audit-tool hashes. The separate compile-part coverage retains the explicit qualification of any legacy main-only compilation receipts. A `PARTIAL` receipt keeps proof fills white. The recorded `named` versus `fresh` replay scope and imported-body replay flag remain explicit; neither scope means that every mathematical proof body was manually reread. Tests reject a bare or stale PASS, incomplete coverage, missing split-input owners, mutated audit tools, forbidden axioms and hidden proof marks. Regenerate after the successful certificate is promoted into place.

Use Python 3.11 or later and the pinned LeanBlueprint revision `56e066d30fb7b608a63f4241fee80982d7eae3ef` from [the upstream repository](https://github.com/PatrickMassot/leanblueprint). No Lean installation or project build is needed to render the blueprint. The upstream `new` command is not used because it can alter Lake dependencies.

Install XeLaTeX, latexmk, Graphviz and its development libraries. On Ubuntu 24.04, these are the prerequisites used by the successful documentation CI:

```sh
sudo apt-get update
sudo apt-get install --yes --no-install-recommends graphviz libgraphviz-dev pkg-config latexmk texlive-latex-extra texlive-fonts-recommended texlive-xetex python3-venv
```

On macOS, use an installed TeX distribution and Graphviz development libraries. From the repository root, check the executables and install the pinned Python environment:

```sh
command -v xelatex
command -v latexmk
command -v dot
python3 -m venv .venv
.venv/bin/python -m pip install --requirement blueprint/requirements.txt
```

Then generate the PDF and web pages:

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

The second generator invocation restores the local source lookup, full `third_party/` notices and corresponding-source directory, and runtime-license footer after the web renderer runs. Outputs are `print/print.pdf`, `web/index.html` and `web/dep_graph_document.html` beneath `blueprint/`. Keep the complete generated `web/` tree together when distributing or viewing it, including the unchanged JavaScript/WebAssembly assets and `web/third_party/`. The [runtime license audit](../reports/BLUEPRINT_RUNTIME_LICENSE_AUDIT.md) and [retained notices and source](third_party/README.md) document those distribution requirements.

Serve the generated tree on the local loopback interface:

```sh
python3 -m http.server --bind 127.0.0.1 --directory blueprint/web 8000
```

Open [the local blueprint](http://127.0.0.1:8000/) and [its dependency graph](http://127.0.0.1:8000/dep_graph_document.html); stop the server with Ctrl-C. This does not configure public hosting. The standard web theme may fetch MathJax from its configured CDN.

The pinned `plastexdepgraph` browser runtime is retained unchanged. Its virtual filesystem and upstream build strings are covered by exact path-and-byte fingerprint exceptions in the [CI privacy policy](../docs/CI.md); this does not exempt personal paths in other output files.

`SOURCE_LINKS.json` and `web/source/` are a local declaration-to-source lookup. LeanBlueprint's Lean buttons resolve there; this is explicitly source navigation, not a claimed doc-gen API site.

To check compiled name existence against an already built locked checkout:

```sh
python3 scripts/check_blueprint.py --checkdecls --lean-project /path/to/built/checkout
```

This compatibility wrapper implements the upstream `checkdecls` input contract (the names in `blueprint/lean_decls`) using a standalone `CheckDeclarations.lean` with actual imports and `#check` commands. It invokes `lake env lean`, never `lake build` or `lake update`, and adds no package or manifest entry. Unlike upstream `leanblueprint checkdecls`, it therefore does not require `lake exe checkdecls`. Name existence does not approve semantics or audit axioms.

`python3 scripts/check_blueprint.py --require-complete` is a separate semantic release gate. It is **expected to fail** while any source-scope review is pending or unresolved. Do not mask that failure or infer approval from the default structural check succeeding. Tests reject forged green marks, a forged promotion of Proposition 4.6, substituted declaration names, unknown dependencies and a failed Lean subprocess.

The TeX compatibility macros were adapted from the Apache-2.0-licensed upstream templates at the pinned revision. The project uses the installed upstream parser, renderer and dependency-graph plugin; it does not vendor or alter the LeanBlueprint implementation.

The Python environment is pinned in `requirements.txt` (20 exact distributions, including the Git-pinned upstream). PDF/web rendering has been observed on Python 3.14/macOS arm64 and Python 3.12/Ubuntu 24.04; the [successful documentation run at `5e95c27`](https://github.com/pcsong25/euler-nonuniqueness-lean/actions/runs/46940530218) records the Linux result. That run predates the added runtime-notice packaging; its success is not a claim that later changes have already passed CI. Local rendering records are under the ignored `certificates/runs/blueprint-local/` directory.

The exact upstream [Apache-2.0 license](../LICENSES/LeanBlueprint-Apache-2.0.txt) is retained; its hash is in [NOTICE](../NOTICE). Python tooling is fetched separately at the pinned revisions and is not vendored into the source export.
