# Publication handoff

Continue only in this dedicated private export. Preserve proof revision `be1e0bd72a02c235be7976cf669f308792eea52a`; the original parent tracked tree is unchanged. Repository: `pcsong25/euler-nonuniqueness-lean`, branch `release-preparation`, documentation/CI checkpoint `3ad084b0fb7f3fc104f5d51c940d50f67424ec68`; final source-CI input `90ff2ec4334788c18f7ee5185a701a06c328d0f4`. The private candidate remains NOT READY.

## Completed evidence

- Fresh M4 source build: `.lake/reproductions/macbook/evidence/build-certificate.json`, PASS for 2,744 modules in 4,767.596175 seconds with two workers, baseline `ea5bcf0e4119f96ad575cc1d71d9bc2d4a9bf121`. Do not restart this completed build.
- Remote source build: downloaded `.lake/reproductions/mac-pro-build-20261202/evidence/build-certificate.json`, PASS for all 2,744 modules in 7,016.92454 seconds with eight workers. Independent snapshot `f2720e6fb4ce34b9e1cd764a24f6dbce90fd632b`; its full source/configuration hashes and nine package pins match M4 exactly. Largest-child RSS 4,447,502,336 bytes; external time 7,017.00 real / 16,841.45 user / 25,634.40 system seconds, zero command swaps.
- Integrated M4 verifier: `.lake/reproductions/macbook/verification-v4/verification-certificate.json`, PASS in 185.541998 seconds. All 36/50 mapped declarations and 51 predicates were checked; the all-result closure has 85,904 declarations. Three named replays and four negative controls passed. The top-level kernel certificate is promoted from this actual receipt, with named scope and imported-body replay explicitly false.
- Canonical theorem closure: 82,189 declarations, exact 7,090,707-byte match to the frozen inventory. Separate 19-owner comparison retains exact type/proof expressions. Sanitized context evidence is under `certificates/evidence/object-context/`.
- M4 evidence export: `certificates/evidence/macbook/EVIDENCE_INDEX.json`, 5,531 files, separate original/export hashes and privacy PASS. Fixtures are `.lean.txt`; raw evidence remains local. Independent review verified all 5,531 original/export hash pairs, all 33 raw artifact hashes and promoted-certificate field identity. `certificates/ELABORATED_TYPES.txt` is the actual 2,474,519-byte transcript matching the verifier hash.
- Input stability: 36,290 main/server/private object parts, 9,167,226,904 bytes, unchanged before/after. All 2,744 compilation receipts are explicitly legacy main-only; preserve this qualification.
- All 66 tooling tests passed with the real receipt. Blueprint completeness passes 36 statement and 34 nondefinition proof marks. Local PDF/web/graph generation PASS is recorded in `.lake/blueprint-local-final/verification.json`; PDF length is 14 pages. Rendered review is complete, including native PDFKit inspection of pages 1 and 3. Exported local documentation evidence is in `certificates/evidence/blueprint-final/`. Retain named replay and manual-review limits in the legend.

## Active jobs and current CI

- Remote workroot `/tmp/euler-publication-20261202`, SSH alias `spc`: stronger full audit RUNNING after the completed source build, last observed through prefix/snapshot/public-axiom checks and supplemental inspection. Fresh imported-body replay is requested, not yet completed. Raw resources, driver log and post-build disk observation are downloaded under `.lake/reproductions/mac-pro-build-20261202/`; sanitized export is pending.
- Source and named-kernel CI: run `46946168843`, core `90ff2ec`, running at the latest Fresh project source build observation. Run `46943435110` is cancelled and superseded. Do not infer success from dispatch.
- Proof-green docs CI `46949190711` and semantic CI `46949197973` at `3ad084b` are SUCCESS. The docs artifact is downloaded under `.lake/ci/46949190711/`. These do not supply the pending source-CI or remote fresh-replay result.

## Next gates

1. Export the completed remote build/resources/disk evidence with separate original/export hashes; retain raw files unchanged and the post-build/non-peak disk qualification. Commit the benchmark/status/evidence checkpoint; mathematical Lean source remains unchanged.
2. Observe final source CI and the running remote stronger verification, including its requested fresh imported-body replay. Preserve failed or incomplete receipts separately; export only observed evidence with distinct original/export hashes.
3. Retain the different-platform/worker comparison caveat, reconcile final verification resources and readiness records, run final static/link/privacy/license checks, and obtain the final independent candidate review.
4. Prepare the private RC tag only when remote, CI and final candidate gates pass. Public visibility, Pages and public release remain outside the current scope.

The generated browser distribution must retain its component licenses, notices and corresponding source. Run `blueprint/generate.py` after rendering to install those files. Earlier failed harness attempts remain preserved; their corrected issues did not change the mathematics.

Live monitor: tool session `88053` runs ignored `.lake/watch-release.py`, polling source CI `46946168843` and the remote verification every 45 seconds. It does not alter jobs. Whole-import fresh replay is optional and must not delay primary completion after source CI and final review pass. The last observed fresh checker was actively using one CPU with about 3.1 GiB current RSS; that sample is not a peak measurement. Final remote resource timing will be recorded only after actual completion.
