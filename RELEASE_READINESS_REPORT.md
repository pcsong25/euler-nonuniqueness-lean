# Release readiness report

**Status: NOT READY.** This is an evidence-preserving publication candidate. Clean builds and new audits are underway, and the author has clarified the inherited source scope for Proposition 4.6. No public release or Pages deployment is authorized or performed.

## Revisions and destination

- Original certified proof: `be1e0bd72a02c235be7976cf669f308792eea52a`.
- Original final-report revision: `022a13ff1b895f94fea35f0b0c8840b9be8c0b67`.
- Initial curated source export: `a87115d`; build baseline with tested runner and named-result map: `ea5bcf0e4119f96ad575cc1d71d9bc2d4a9bf121`.
- Private destination: [pcsong25/euler-nonuniqueness-lean](https://github.com/pcsong25/euler-nonuniqueness-lean), branch `release-preparation`. Private visibility was confirmed through the GitHub API; initial push and CI results remain pending.
- Independent remote snapshot: `f2720e6fb4ce34b9e1cd764a24f6dbce90fd632b`, imported from only the sanitized baseline files, with no original development history.

Publication documentation may advance beyond the checked source baseline. Source identity is determined by the per-file manifest and build receipts, not by treating a later documentation commit as already compiled.

## Mandatory gates

| Gate | Current evidence | Status |
| --- | --- | --- |
| Frozen mathematical source preserved | Manifest of original/export hashes; three comment-only private-path redactions | Source inventory checked; new build underway |
| Complete source and no private installation | 2,744 aggregate modules; 36 results map to 50 declarations; no missing imports; nine public locked packages | Static audit passed; isolated runtime build underway |
| Clean cached-dependency project build | Separate empty-output laptop checkout and remote snapshot; direct Lean runner | RUNNING; no successful completion claimed |
| Kernel and axiom checks | Original certificate preserved; new portable verifier and negative-control tests | New full run pending build |
| Exact 36-result mappings | All names resolved to frozen source and source-closure inventory | Source mapping checked; compiled checks pending |
| Focused mathematical correspondence | Expanded main target and Definition 1.1 reviewed; key analytic statements described | Proposition 4.6 inherited scope clarified; remaining full-scope approvals pending |
| Blueprint and semantic marks | 36-node mathematical graph in preparation; independent semantic manifest | Build/check pending; blanket completion prohibited |
| Two readable reviewer guides | PDE and Lean paths written | Integration review pending |
| Honest GitHub CI | Private repository created; pinned-action workflows in preparation | Not yet run |
| Reproduction commands tested | Small real cached-dependency compile and audit fixtures; long builds now running | Full reproduction pending |
| Licenses, attribution and sanitization | Apache license, retained LeanPDE attribution, nine package licenses, provenance manifests; PDF not bundled | Static audit passed; final export scan pending |

## Audit findings and optimizations

[ADVERSARIAL_AUDIT.md](reports/ADVERSARIAL_AUDIT.md) records the principal findings. The frozen Proposition 4.6 is nonvacuous, but it quantifies over the prepared Section 6.2 family and retains measured-phase admission for the signed continuation/crossing conclusions. The author [confirmed](reports/AUTHOR_SCOPE_CLARIFICATION.md) that page 38 inherits the prepared-family and page-39 measured-phase restrictions. Both original PDF pages were visually inspected. This source interpretation is explicit; the finding was not a kernel failure or evidence that Theorem 1.2 is false.

No mathematical proof or import refactor was performed. The export retains the aggregate closure, required audit files and selected evidence; it excludes development history, untracked experiments, caches and 27 other production-tree files outside the frozen aggregate. Three comment redactions remove personal filesystem paths. No compilation speedup is claimed.

## Proof and dependency evidence

The original certificate reports 12,377 public declarations, 82,189 transitive dependencies of Theorem 1.2 and exactly `propext`, `Classical.choice`, `Quot.sound`. It records 52 opaque bodies in that closure. These are historical results until the new verification run reproduces them. Original named replays recheck selected modules; stored-body traversal is separately identified from fresh imported-environment replay.

[Original certificate](certificates/ORIGINAL_MANUSCRIPT_CERTIFICATE.json) · [Original preserved logs](certificates/original/INDEX.json) · [Source manifest](certificates/SOURCE_MANIFEST.json) · [Full import inventory](reports/SOURCE_IMPORT_INVENTORY.json) · [Private-library independence](reports/PRIVATE_LIBRARY_INDEPENDENCE.md) · [Dependency and license report](docs/DEPENDENCIES.md).

The public dependencies are version-pinned; every required private-library adaptation is already committed locally. Their original authorship, Apache license and pinned provenance are retained. No new private source was copied. The software license does not purport to license the manuscript itself.

## Reader deliverables

[Semantic correspondence](docs/SEMANTIC_CORRESPONDENCE.md) · [All 36 results](docs/ALL_36_RESULTS.md) · [PDE guide](docs/FOR_PDE_REFEREES.md) · [Lean guide](docs/FOR_LEAN_REFEREES.md) · [Trust model](docs/TRUST_MODEL.md) · [Kernel explanation](docs/KERNEL_CERTIFICATE.md) · [Build commands](docs/BUILD.md) · [Benchmarks](docs/BUILD_BENCHMARKS.md) · [Blueprint](blueprint/README.md).

## Author clarification and later publication approval

The author confirmed that Proposition 4.6 inherits both restrictions. [The clarification](reports/AUTHOR_SCOPE_CLARIFICATION.md) is part of the correspondence record; no frozen source was changed. Other statement approvals and successful build/kernel/CI evidence remain required.

Public visibility and a public release still require explicit later approval. GitHub authentication is available; no token or paid compute is requested.
