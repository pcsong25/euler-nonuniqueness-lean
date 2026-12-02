# Euler nonuniqueness in Lean

Formalisation accompanying *Nonuniqueness of the 2D Euler Evolutions with L¹ ∩ Lᵖ Vorticity*, by Thomas Y. Hou, Xiang Qin, Peicong Song and Wenhan Zhang. [Manuscript, frozen v1](https://arxiv.org/abs/2610.40553v1).

[![Source and named kernel](https://github.com/pcsong25/euler-nonuniqueness-lean/actions/workflows/source-proof.yml/badge.svg?branch=release-preparation)](https://github.com/pcsong25/euler-nonuniqueness-lean/actions/workflows/source-proof.yml)
[![Documentation and blueprint](https://github.com/pcsong25/euler-nonuniqueness-lean/actions/workflows/docs.yml/badge.svg?branch=release-preparation)](https://github.com/pcsong25/euler-nonuniqueness-lean/actions/workflows/docs.yml)
[![Statement correspondence](https://github.com/pcsong25/euler-nonuniqueness-lean/actions/workflows/semantic.yml/badge.svg?branch=release-preparation)](https://github.com/pcsong25/euler-nonuniqueness-lean/actions/workflows/semantic.yml)

For every finite real `p > 1`, one real compactly supported initial vorticity in `L¹ ∩ Lᵖ` admits two distinct canonical unforced Euler evolutions on `[0,1]`, with strong vorticity continuity and exact measure-preserving Lagrangian transport. One fixed smooth compactly supported observable detects a positive signed gap at a positive time.

**Ready for author review: three clean 2,744-module builds, the complete fresh-environment release audit and all final CI checks passed.** The [primary actual certificate](certificates/KERNEL_CERTIFICATE.json) covers all 36 results, transitive body/axiom checks, one aggregate replay including imported proof terms, three named kernel replays and four negative controls. These checks use Lean 4.33.0's kernel. The separate [Linux source and named audit](certificates/evidence/source-ci-final/EVIDENCE_INDEX.json) also passed; [the readiness report](RELEASE_READINESS_REPORT.md) records each scope and result.

The theorem is preserved from certified source `be1e0bd72a02c235be7976cf669f308792eea52a`. The adversarial review identified a Proposition 4.6 scope qualification, now [explicitly clarified by the author](reports/AUTHOR_SCOPE_CLARIFICATION.md). The original certificate is retained separately as historical evidence.

- **PDE referees:** [mathematical guide](docs/FOR_PDE_REFEREES.md), [focused source correspondence](docs/SEMANTIC_CORRESPONDENCE.md), then the [blueprint sources and local build](blueprint/README.md).
- **Lean referees:** [verification guide](docs/FOR_LEAN_REFEREES.md), [build commands](docs/BUILD.md), [kernel certificate explanation](docs/KERNEL_CERTIFICATE.md), and [trust model](docs/TRUST_MODEL.md).

The [built PDF, web and interactive graph](https://github.com/pcsong25/euler-nonuniqueness-lean/actions/runs/46960081137) are available as private CI artifacts with 14-day retention. [Rebuild instructions](blueprint/README.md) remain available after artifact expiry.

[All 36 named results](docs/ALL_36_RESULTS.md) · [Main theorem source](EulerLean/Euler/Theorem12Actual.lean) · [Dependency and attribution report](docs/DEPENDENCIES.md) · [Build benchmarks](docs/BUILD_BENCHMARKS.md).

The pinned toolchain is **Lean 4.33.0**. Mathlib is locked to `db584cd6d46c92f209a44c0f1c829460d327499d`. The standard reproduction method downloads matching dependency caches and compiles Euler project sources afresh. It does not rebuild Mathlib from source.

The Biot–Savart kernel is `K(x) = x⊥/|x|²`; physical curl is `2πω`. The allowed axioms are exactly `propext`, `Classical.choice`, and `Quot.sound`.

This curated repository has a fresh publication history. Original and exported source fingerprints are recorded in [SOURCE_MANIFEST.json](certificates/SOURCE_MANIFEST.json). Three comments redact a private filesystem location; proof expressions are unchanged. No private library installation or development conversation history is included. No public site or release is deployed.

The private publication reference is `v1.0.0-rc1`. The [draft release downloads](https://github.com/pcsong25/euler-nonuniqueness-lean/releases) retain the PDF/web bundle, certificate, types and checksums beyond CI artifact expiry; `PUBLICATION_RECEIPT.json` records the exact tagged commit. Final static review passed; no release blockers remain.
