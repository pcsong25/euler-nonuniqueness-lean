# Publication handoff

READY FOR AUTHOR REVIEW. Continue only in this private export. Preserve mathematical revision `be1e0bd72a02c235be7976cf669f308792eea52a`; the original parent tracked tree is unchanged. Repository `pcsong25/euler-nonuniqueness-lean`, branch `release-preparation`. Source/kernel CI passed on `90ff2ec4334788c18f7ee5185a701a06c328d0f4`; fresh-scope docs/semantic CI passed on `e0645c9e48c8036dfcdbb2ccb23f81f8dd615a0a`. Mathematical source and the four audit-tool hashes remain unchanged from the source-CI inputs.

## Completed execution and review

- Fresh project source builds PASS, all 2,744 modules: M4 two workers, 4,767.596175 seconds; Mac Pro eight workers, 7,016.92454 seconds; Ubuntu 24.04 CI one worker, 10,203.765356 seconds. M4/Mac Pro source/configuration hashes and all nine package pins match exactly. Different platforms/workers do not isolate worker scaling.
- Remote full audit PASS in 1,953.855019 seconds. Aggregate fresh replay PASS in 1,176.918574 seconds, followed by three named replays and all four negative controls. This actual fresh-mode receipt remains primary at `certificates/KERNEL_CERTIFICATE.json`; imported-body replay is true.
- M4 named audit PASS in 185.541998 seconds remains separate at `certificates/MACBOOK_NAMED_KERNEL_CERTIFICATE.json`. Final Linux named audit PASS in 263.965274 seconds is indexed at `certificates/evidence/source-ci-final/EVIDENCE_INDEX.json`. Their imported-body replay is false. Linux has 2,744 genuine all-part compile receipts; the Mac builds' legacy main-only compilation receipts remain qualified.
- All three audits cover all 36 results / 50 declarations and 51 predicates, the canonical 82,189-declaration inventory and the 85,904-declaration union; only the three standard axioms occur. Linux also checked all 2,749 current included Lean files. Canonical inventory matches all 7,090,707 frozen bytes; the 19 aggregate owner changes preserve exact type/proof Expr representations. Actual 2,474,519-byte elaborated-type transcripts are byte-identical.
- Remote verification snapshots bind 36,277 unchanged parts, 9,165,678,536 bytes. Its largest-child RSS was 5,539,094,528 bytes, with zero command swaps; these are not peak aggregate RAM or host-wide swap measurements.
- Sanitized indexes: `certificates/evidence/macbook/` (5,531 files), `mac-pro-build/` (5,496), `mac-pro-verify/` (37), `source-ci-final/` (5,535). Preserve distinct original/export hashes and `.lean.txt` fixture suffixes.
- All 36 qualified statement receipts and all 66 tooling tests passed (latest run: 4.209 seconds). Source/kernel CI `46946168843`, fresh-scope docs CI `46960081137` and semantic CI `46960088151` SUCCESS. Independent review of the actual docs artifact passed its 14-page PDF, 36 statement / 34 fresh-proof marks and runtime/privacy checks; curated evidence is under `certificates/evidence/docs-ci-fresh-final/`.
- Browser check PASS: 36 SVG nodes rendered through Graphviz WASM and the actual theorem12 source redirect. Evidence: `certificates/evidence/browser-check/`. Temporary servers, browsers and profiles are cleaned up.

## Private RC packaging

No release blockers remain. Final static review PASS. The private publication reference is `v1.0.0-rc1`; its draft release asset `PUBLICATION_RECEIPT.json` records the exact tagged commit and checked CI inputs. Preserve the tag and original evidence. Before later distribution, inspect the actual remote tag/draft and asset hashes. Resume proof or publication changes only in response to review feedback or a new author instruction.

Private draft downloads and `.lake/rc-assets/` retain the actual CI PDF (106,502 bytes), complete web ZIP (34,641,137 bytes), primary fresh certificate, transcript, checksums and provenance. They come from actual docs CI `46960081137`. No public visibility, Pages or public release is part of this checkpoint. Public visibility requires the author's explicit instruction.
