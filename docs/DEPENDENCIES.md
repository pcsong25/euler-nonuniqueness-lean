# Dependencies and source closure

The export freezes project revision `be1e0bd72a02c235be7976cf669f308792eea52a`, Lean `leanprover/lean4:v4.33.0` and the exact Git revisions in `lake-manifest.json`. `lakefile.toml` has one direct dependency: public mathlib. All nine manifest dependencies are public Git repositories. There are no Lake path dependencies, private package references, source symlinks, filesystem imports, missing local imports or imported Scratch modules in the frozen aggregate.

## Exact import inventory

[`SOURCE_IMPORT_INVENTORY.json`](../reports/SOURCE_IMPORT_INVENTORY.json) records every local source hash, its frozen Git blob, its exported hash, all explicit imports, and the implicit `Init` import. It also traverses the clean pinned public package source files and the installed Lean distribution source, recording their hashes. `public import`, `meta import` and `import all` are handled. Missing or ambiguous sources cause inventory generation to fail. These are source imports, not the smaller set of declarations reached by a theorem's proof body.

The frozen aggregate is **2,744 local modules**: `EulerLean.lean` and its **2,743 registered modules**. Its complete recursive source closure has **8,120 modules**, including **5,376 public dependency/compiler modules**. Four additional release-audit sources are separate from these frozen aggregate counts and are recorded by the release source manifest.

| Root declaration | Local modules | Including public dependency/compiler source |
|---|---:|---:|
| `EulerLean.Euler.theorem12` | 2049 | 7419 |
| `EulerLean.Euler.definition11_iff_distribution_momentum` | 168 | 4881 |
| `EulerLean.Patch.proposition_4_6` | 2457 | 7828 |
| `EulerLean.Patch.Proposition46.realize` | 2457 | 7828 |

The four-root union contains **2,491 local modules**. The [36-result mapping](../reports/RESULT_MAP.json) uses **50 explicit declarations**, including companion formulations named by the ledger; their source-import union is **2,562 local modules**. Every mapped source is contained in the exported aggregate. Historical `AUDITED` labels are copied from the original ledger and do not constitute a fresh release semantic certificate.

## Public pins and license fingerprints

The installed public checkouts matched every manifest revision and had clean tracked trees when inventoried. None of the nine package roots was a symlink. Each license fingerprint below was computed from the tracked `LICENSE` blob at the pinned revision. The machine inventory supplies the repository and direct pinned license URLs. Package sources/caches are resolved by Lake; they are not vendored into this export.

| Package | Git revision | License | LICENSE SHA-256 |
|---|---|---|---|
| mathlib | `db584cd6d46c92f209a44c0f1c829460d327499d` | Apache-2.0 | `b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1` |
| plausible | `b7eb3304aeae834b12dda98993a37f6a41f6f0bb` | Apache-2.0 | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` |
| LeanSearchClient | `5f4d51b81cbd3f6b32b156bfad9056621a040404` | Apache-2.0 | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` |
| importGraph | `16f02aa7642864af59f1ff0e384a015994db9118` | Apache-2.0 | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` |
| proofwidgets | `4be2e3d5087eeb272cf5a8853b8f9dd025ef5957` | Apache-2.0 | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` |
| aesop | `3448c0bcc5ce01b2d1546e483ec3620e32df3d0e` | Apache-2.0 | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` |
| Qq | `92c15be17b7caf78c2ad767ec40f89052d908d81` | Apache-2.0 | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` |
| batteries | `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d` | Apache-2.0 | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` |
| Cli | `6130a47896ce867c6a4a55373441e59e565bad0f` | MIT | `f7e95706807e931782b6efd9a9d2789508a52423ad67b56ee7e5e324362d4aac` |

The root [LICENSE](../LICENSE) applies Apache-2.0 to this code export. Existing source copyright notices remain. CLI's MIT terms apply to that separately fetched package. The third-party credits and incorporated LeanPDE material are listed in [NOTICE](../NOTICE).

## Incorporated LeanPDE material

All **46 credited or adapted modules**, including **16 isolated port modules**, are included as ordinary Lean source. They derive from the historically inspected LeanPDE revision `188c7213dc6d05ac2eb37bfaa612fac638d51d4e`. The historical records identify **57 source files**, an Apache-2.0 license with SHA-256 `5c9817c129b98e7bb966bca028c43c19107102ef8e03fe799bffb4354f4ef015`, preserved copyright attribution and no original root NOTICE. All 46 original module digests in the historical theorem provenance match the frozen source revision.

The release preserves that license and attribution. Three source comments replace an absolute private checkout prefix with `LeanPDE`; no Lean code was changed by these redactions. Both hashes are recorded in the inventory and release source manifest. Sanitized [historical provenance](../reports/provenance/README.md) explains retained proof blocks, adaptations and earlier comparisons without bundling the private repository. Original private files are unnecessary to compile or inspect the incorporated proofs. Repeating the historical comparison against upstream itself would require access to that upstream revision.

## Blueprint browser runtime

The generated site carries its complete [runtime notice and source tree](../blueprint/third_party/NOTICE.html), with [exact fingerprints](../blueprint/third_party/ASSET_MANIFEST.json) and a [separate audit](../reports/BLUEPRINT_RUNTIME_LICENSE_AUDIT.md). The generator verifies those source/notice hashes and all 16 rendered static-asset hashes, then copies the complete tree into every web artifact and links its notice visibly.

| Component | Observed provenance | Retained terms |
| --- | --- | --- |
| Graphviz browser runtime | Exact official `@hpcc-js/wasm` 0.3.13 assets; Graphviz 2.44.0 and HPCC build source archives accompany the site | Apache-2.0 bindings, EPL-1.0 Graphviz, CPL-1.0 VPSC, and permissive component/runtime notices |
| Other JavaScript, styles and icons | Exact official package/supplier bytes and SVG geometry comparisons recorded in the manifest | D3 BSD-3-Clause, jQuery/svgxuse MIT, plasTeX MIT, IcoMoon-Free CC-BY-4.0, and supplier Apache-2.0 notices |

The source-identical d3-graphviz versions and the mindmap icon's original designer cannot be uniquely identified from the supplied assets; the exact supplier distribution, license and attribution history are recorded without inventing an identity. The externally requested MathJax major-version CDN URL is a separate, unpinned web dependency; no response bytes are bundled. Root Apache-2.0 terms do not replace these component terms or license the manuscript.

## Manuscript

The authoritative manuscript is [arXiv:2610.40553v1](https://arxiv.org/abs/2610.40553v1), *Nonuniqueness of the 2D Euler Evolutions with L¹ ∩ Lᵖ Vorticity*, Thomas Y. Hou, Xiang Qin, Peicong Song and Wenhan Zhang, 29 October 2026. The supplied 92-page PDF has SHA-256 `cd8b2f88c5a4be282cc967b8aea80a217043018fedc9aaaf56918a551def52f2`. The PDF and extracted text are not distributed here; no manuscript redistribution license is inferred from the code license.

## Verification boundary

This inventory was computed without accessing the private library or running a Lean build. It establishes complete public/local source resolution, not successful release compilation or mathematical equivalence. The separately executed clean-build and private-path-denial results must be read from the release certificates. Cached public dependency artifacts remain separate inputs to the clean project build; their use is not described as rebuilding public dependencies from source.


## Curating the aggregate

The 36 result source union is smaller than the original registered aggregate. The release retains the remaining registered modules to reproduce the original 12,377-public-declaration audit and its exact aggregate coverage. They are audit-relevant, not hidden private prerequisites. Dropping them would change that public inventory; no unmeasured proof/import refactor was attempted. Twenty-seven other original production-tree files outside the aggregate were excluded; the two separate audit modules were retained.
