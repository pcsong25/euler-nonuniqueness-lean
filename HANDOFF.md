# Publication handoff

Continue only in this private export. Preserve mathematical revision `be1e0bd72a02c235be7976cf669f308792eea52a`; the original parent tracked tree is unchanged. Repository `pcsong25/euler-nonuniqueness-lean`, branch `release-preparation`. Source CI runs on `90ff2ec4334788c18f7ee5185a701a06c328d0f4`; the most recent successful docs/semantic CI checkpoint is `3ad084b`. The private candidate remains NOT READY.

## Completed source and verification evidence

- M4 source build: all 2,744 modules, two workers, 4,767.596175 seconds, baseline `ea5bcf0e4119f96ad575cc1d71d9bc2d4a9bf121`. Remote source build: all 2,744 modules, eight workers, 7,016.92454 seconds, snapshot `f2720e6fb4ce34b9e1cd764a24f6dbce90fd632b`. Full source/configuration hashes and all nine package pins match. Do not restart these completed builds.
- Remote complete audit PASS: 1,953.855019 seconds, 19:18:31.865263–19:51:05.830493 UTC. Fresh aggregate replay PASS in 1,176.918574 seconds, followed by three named replays in 51.432165 / 38.667301 / 49.272289 seconds and all four trust negative controls. This actual fresh-mode receipt is `certificates/KERNEL_CERTIFICATE.json`; imported-body replay is true.
- M4 named-mode audit PASS in 185.541998 seconds is retained separately at `certificates/MACBOOK_NAMED_KERNEL_CERTIFICATE.json`. Its imported-body replay remains false. Both audits cover all 36 results / 50 names, 51 predicates, the canonical 82,189 declarations and the 85,904-declaration union; only the three standard axioms occur.
- Canonical inventory matches all 7,090,707 frozen bytes. The 19 aggregate owner changes preserve exact original/fresh type and proof Expr representations. The two actual 2,474,519-byte elaborated-type transcripts are byte-identical.
- Remote input snapshots: 36,277 parts, 9,165,678,536 bytes, unchanged. Remote audit largest-child RSS 5,539,094,528 bytes; external 1,954.15 real / 1,610.64 user / 218.35 system seconds, zero command swaps. This is not peak aggregate-memory measurement. Both builds' 2,744 legacy main-only compile receipts remain qualified.
- Sanitized indexes: `certificates/evidence/macbook/` (5,531 files), `mac-pro-build/` (5,496 files), `mac-pro-verify/` (37 files, privacy PASS). Preserve distinct original/export fingerprints and `.lean.txt` fixture suffixes. Raw remote verification remains under `.lake/reproductions/mac-pro-verify-20261202/`; source resources and non-peak disk observation under `.lake/reproductions/mac-pro-build-20261202/`.
- All 36 qualified statement receipts and all 66 tooling tests passed. Local fresh-scope PDF/web/graph and completeness gate PASS: `.lake/blueprint-local-fresh-final/verification.json`, all four commands exit 0. Final fresh-scope page-count/rendered review is pending. Retain fresh replay and manual-review boundaries in the legend.

## Remaining execution and publication gates

- Source and named-kernel CI `46946168843` at `90ff2ec` remains RUNNING in project source compilation at the latest observation around 20:00 UTC. This is the sole remaining source/kernel execution gate.
- Earlier proof-green docs `46949190711` and semantic CI `46949197973` at `3ad084b` succeeded; their docs artifact is downloaded. Final fresh-scope documentation CI and rendered review remain pending.
- Complete final static/link/privacy/license checks, candidate reconciliation and independent review, then create the private RC tag only after the required gates pass. No public visibility, Pages or public release is part of this checkpoint.

The optional stronger whole-import fresh replay is now complete and is the primary recorded kernel scope. Remote verification is complete; source CI is the remaining monitored execution gate. The generated browser distribution must retain component licenses, notices and corresponding source; run `blueprint/generate.py` after rendering. Do not infer peak disk or aggregate RAM from the recorded post-build/child measurements.
