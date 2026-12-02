# Build benchmarks

The reproduction method compiles Euler project sources against matching cached public dependencies; it does not rebuild Mathlib from source. Source compilation, named kernel verification, fresh imported-body replay and documentation rendering are separate workloads.

## Completed fresh project source builds

All three runs compiled **2,744 modules** from empty project output directories using Lean `4.33.0` and the nine pinned public dependency caches. Mathlib is `db584cd6d46c92f209a44c0f1c829460d327499d`. M4 and Mac Pro source/configuration SHA-256 dictionaries and all nine package revisions were compared and are exactly equal. Their independent Git snapshots are M4 `ea5bcf0e4119f96ad575cc1d71d9bc2d4a9bf121` and Mac Pro `f2720e6fb4ce34b9e1cd764a24f6dbce90fd632b`; Linux CI used core `90ff2ec4334788c18f7ee5185a701a06c328d0f4`, with mathematical source unchanged. All three build certificates report PASS with no build errors.

| Measurement | MacBook Air M4 | Intel Mac Pro | Hosted Linux CI |
| --- | --- | --- | --- |
| Hardware | Mac16,13; 10 cores (4 performance, 6 efficiency); 25,769,803,776 bytes RAM (24 GiB) | MacPro7,1; Xeon W-3275M at 2.50 GHz; 56 logical CPUs; 824,633,720,832 bytes RAM (768 GiB) | x86_64; 2 logical CPUs; 8,317,911,040 bytes RAM |
| OS / Python | macOS 26.6.2 build 25G83; Python 3.14.7 | macOS 15.0.1 build 24A348; Python 3.9.6 | Ubuntu 24.04; Python 3.12.3 |
| Direct compiler workers | 2, each using `-j1` | 8, each using `-j1` | 1, using `-j1` |
| Successful project modules | 2,744 | 2,744 | 2,744 |
| Builder wall time | 4,767.596175 seconds (79.46 minutes) | 7,016.92454 seconds (116.95 minutes) | 10,203.765356 seconds (170.06 minutes) |
| Certificate start UTC, 2026-12-02 | 17:15:24.950449 | 17:21:30.643929 | 19:06:02.747116 |
| Certificate finish UTC, 2026-12-02 | 18:34:52.530760 | 19:18:27.746521 | 21:56:06.515249 |
| External `/usr/bin/time -l` | 4,767.63 real / 5,873.64 user / 3,358.86 system seconds | 7,017.00 real / 16,841.45 user / 25,634.40 system seconds | No equivalent external receipt |
| Largest-child RSS | 5,799,247,872 bytes | 4,447,502,336 bytes | 6,546,661,376 bytes |
| Command swaps | 0 | 0 | Not recorded as an equivalent measurement |

These differ in hardware, architecture, OS, Python and worker configuration. **This is not a worker-scaling benchmark.** Largest-child RSS is not peak aggregate RAM; zero command swaps is not a host-wide swap-pressure measurement. Total cache-preparation time and peak simultaneous memory were not measured. Incremental Lean rebuild time was not measured.

The M4 build used explicit private-library read denial. Sanitized evidence retains separate original/export fingerprints: [M4, 5,531 files](../certificates/evidence/macbook/EVIDENCE_INDEX.json), [Mac Pro source build, 5,496 files](../certificates/evidence/mac-pro-build/EVIDENCE_INDEX.json), and [Linux source and named audit, 5,535 files](../certificates/evidence/source-ci-final/EVIDENCE_INDEX.json). Raw evidence remains under ignored `.lake/reproductions/` and `.lake/ci/` directories.

The two Mac builds have 2,744 legacy compilation receipts each, binding main `.olean` files only. Before/after verification snapshots bind all kernel input parts at verification time; they do not retrospectively create all-part compilation receipts. **Linux has genuine all-emitted-part compilation receipts for every one of its 2,744 modules, with zero legacy main-only receipts.** See [the kernel evidence explanation](KERNEL_CERTIFICATE.md) for these distinct scopes.

## Disk observations

| Observation | Measured value and scope |
| --- | --- |
| M4 project output | `du -sk`: 1,689,156 KiB after compilation at 2026-12-02 18:44:58 UTC; excludes public caches and toolchain |
| Mac Pro project output | `du -sk`: 1,689,156 KiB at 2026-12-02 19:23:04.430634 UTC |
| Mac Pro public packages | `du -sk`: 7,845,316 KiB at the same observation; includes package sources, Git data and caches |
| Mac Pro filesystem free space | 494,703,161,344 bytes at the same observation |
| Linux filesystem free space | 36,796,342,272 bytes at source-CI preflight |

The Mac Pro snapshot was taken **after source compilation while verification was active**; Linux free space is a **preflight** observation. These are not peak working-disk measurements. Allocated blocks do not establish unique physical storage. M4 setup free space was about 153 GiB; Mac Pro setup free space about 473 GiB. The Mac Pro raw record is `post-build-disk.json`; the Linux record is `ci-resources.json`. Serial numbers, hardware UUIDs, SSH addresses and personal paths are excluded.

## Verification and documentation workloads

The M4 named audit passed in **185.541998 seconds** (external wall 185.63 seconds), with largest-child RSS 5,149,474,816 bytes and zero command swaps. It checked 12,377 public declarations, all 36 results / 50 mapped declarations, 51 expanded predicates, four root closures and the 85,904-declaration union, three named kernel replays and four negative controls. All 36,290 project/public/toolchain input parts, totaling 9,167,226,904 bytes, were unchanged. Its [retained certificate](../certificates/MACBOOK_NAMED_KERNEL_CERTIFICATE.json) has named scope without independent imported-body replay.

The Mac Pro full audit passed in **1,953.855019 seconds (32.56 minutes)**, from `2026-12-02T19:18:31.865263Z` to `2026-12-02T19:51:05.830493Z`. This actual fresh-mode receipt remains the [primary kernel certificate](../certificates/KERNEL_CERTIFICATE.json). It covers all 36 results / 50 declarations, 51 predicates, the exact canonical 82,189-declaration inventory, the 85,904-declaration union, only the three permitted axioms and all four negative controls.

| Remote verification measurement | Observed value and scope |
| --- | --- |
| Aggregate fresh replay | `leanchecker --fresh -v EulerLean`: PASS, 1,176.918574 seconds; safe, nonpartial imported/local declarations replayed into a fresh environment |
| Subsequent named replays | Theorem12Actual: 51.432165 seconds; Definition11Distribution: 38.667301 seconds; Proposition46: 49.272289 seconds; all PASS |
| External command time | 1,954.15 real / 1,610.64 user / 218.35 system seconds |
| Largest-child RSS | 5,539,094,528 bytes; not peak aggregate RAM |
| Command swaps | 0; not a host-wide swap-pressure measurement |
| Stable verification inputs | 36,277 project/public-package/toolchain object parts, 9,165,678,536 bytes; unchanged before/after |

The [37-file sanitized remote verification export](../certificates/evidence/mac-pro-verify/EVIDENCE_INDEX.json) retains original/export hashes and passes privacy screening. Fresh replay uses the pinned Lean kernel; it is not a separate kernel implementation or a claim that every mathematical proof body was manually reread. Per-machine input counts describe distinct object trees.

The final **Linux named audit passed in 263.965274 seconds**, from `21:56:06.734350Z` to `22:00:30.703160Z` on 2026-12-02, with largest-child RSS 5,973,475,328 bytes. It checked all 2,749 current included Lean files, all 36 results / 50 declarations and 51 predicates, the exact canonical inventory and all-result union, three named replays and four negative controls. It does not claim independent imported-body replay. Its 2,474,519-byte elaborated-type transcript is byte-identical to both Mac transcripts.

| Final CI workload | Actual result |
| --- | --- |
| [Linux source and named kernel, 46946168843](https://github.com/pcsong25/euler-nonuniqueness-lean/actions/runs/46946168843) | SUCCESS at `90ff2ec`; complete source and named audit timings above |
| [Fresh-scope documentation, 46960081137](https://github.com/pcsong25/euler-nonuniqueness-lean/actions/runs/46960081137) | SUCCESS at `e0645c9`; actual 14-page PDF/web independently reviewed; 36 statement / 34 fresh-proof marks, runtime/privacy PASS |
| [Qualified semantic gate, 46960088151](https://github.com/pcsong25/euler-nonuniqueness-lean/actions/runs/46960088151) | SUCCESS at `e0645c9` |

The CI PDF/web logs record successful generation but no separately instrumented rendering duration. A [local regeneration receipt](../certificates/evidence/blueprint-fresh-final/EVIDENCE_INDEX.json) records PDF 0.726586 seconds and web 1.593638 seconds with existing output; these are warm documentation runs, not cold builds or incremental Lean benchmarks. [Actual CI artifact review](../certificates/evidence/docs-ci-fresh-final/EVIDENCE_INDEX.json) and [browser testing](../certificates/evidence/browser-check/EVIDENCE_INDEX.json) separately passed. Final static review and the latest 66-test tooling run (4.209 seconds) also passed. Earlier harness failures remain preserved separately.

## Hardware starting points

The following suggestions extrapolate from the measured runs; they are not minimum-memory guarantees. Monitor total memory and swap before increasing workers.

| Available RAM | Starting point and evidence |
| --- | --- |
| 16 GB | Start with one source worker. A 16 GB host was not measured. The smaller hosted Linux runner succeeded with one worker, but that does not guarantee memory behavior on every 16 GB system. |
| 24 GB | Two source workers completed on the actual 24 GiB M4; retain `-j1` per worker. Other 24 GB platforms were not measured. |
| 32–64 GB | Start with two source workers, then measure before increasing. This range was not measured. |
| Larger machines | Eight source workers completed on the actual 768 GiB Intel Mac Pro. This does not establish scaling efficiency or a need for that much RAM. |

Whole-import fresh replay has only been measured here on the 768 GiB Mac Pro. Its largest-child RSS of about 5.54 GB is not peak aggregate memory or a minimum-RAM requirement. Named replay completed on both the M4 and hosted Linux runner. Keep optional fresh replay separate when planning resources on unmeasured machines.

## Historical context and limits

The original manuscript snapshot records 2,744 modules and 5,643.115 seconds for its final two-worker invocation. Its logs contain no dependency-compilation lines, but `seconds_this_invocation` does not establish whether an earlier invocation compiled a prefix. It is not an instrumented fully fresh benchmark; no speedup over it is inferred.

The remote cache's initial download encountered a 256-open-file soft limit. A retry with a process-local limit of 8192 completed, reporting no files left to download and extraction of 4,887 cached files in 23.646 seconds. That is retry/extraction time, not total cold-cache preparation time.
