# Euler publication preparation implementation plan

**Goal:** A private reviewer repository preserving the certified Euler proof, with reproducible cached-dependency builds and independently qualified semantic correspondence.

**Architecture:** Dedicated source export; original checkout remains unchanged. The frozen aggregate import closure is retained. Three source comments redact private filesystem paths, with original/export SHA-256 recorded. No mathematical proof refactor.

**Specification:** User publication request, 2 December 2026; frozen source be1e0bd72a02c235be7976cf669f308792eea52a.

## Constraints

Lean 4.33.0; mathlib db584cd6d46c92f209a44c0f1c829460d327499d; original PDF SHA-256 cd8b2f88c5a4be282cc967b8aea80a217043018fedc9aaaf56918a551def52f2. Cached public dependencies only; no dependency source rebuild. At most two simultaneous Lean workers initially. GitHub PRIVATE; no public Pages or public release. Only propext, Classical.choice and Quot.sound permitted. No weakened theorem or silently repaired source.

## Review focus

A resumed build is not fresh. Missing dependency caches must fail rather than trigger a dependency rebuild. Existence of a declaration does not establish semantic equivalence. Imported bodies being visited is different from fresh kernel replay. Neither licenses nor GitHub success may be invented.

## Tasks

- [x] Read frozen source, final records and scripts; independently delegate semantic, dependency and certificate audits.
- [x] Export aggregate closure with per-file provenance; exclude untracked material and historical scratch/development history.
- [ ] Commit source baseline; start a new detached clean project build with validated public dependency caches and private-path denial.
- [ ] Record all four elaborated roots, custom predicate hierarchy, actual transitive inventories and all 36 result mappings. Run negative controls.
- [ ] Write referee guides, semantic correspondence, trust and kernel explanations, build and dependency docs, and measured benchmarks.
- [ ] Build mathematical LeanBlueprint artifacts; check declarations and keep unresolved semantic nodes unmarked.
- [ ] Implement fail-closed cache/build/certificate CI scripts with meaningful failure tests. Review pinned actions and tooling.
- [ ] Run fresh source build, kernel replays and axiom audits, recording actual commands, resource measurements, logs and source revision.
- [ ] Inspect/create PRIVATE GitHub repository; push sanitized export, run CI, record actual results.
- [ ] Independently review final export and write RELEASE_READINESS_REPORT.md. Mark ready only after every mandatory gate passes.

User explicitly authorized autonomous execution and routine engineering choices. No additional design approval is required. Source-scope discrepancies remain review blockers until resolved; documentation must describe them plainly.
