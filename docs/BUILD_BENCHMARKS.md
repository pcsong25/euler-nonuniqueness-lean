# Build benchmarks

The reproduction method compiles Euler project sources against matching cached public dependencies; it does not rebuild Mathlib from source. Source compilation, named kernel verification, fresh imported-body replay and documentation rendering are separate workloads.

## Completed fresh source builds

Both machines completed all **2,744 modules** from empty project output directories using Lean `4.33.0` and the nine pinned public dependency caches. Their complete source/configuration SHA-256 dictionaries and all nine package revisions are exactly equal; Mathlib is `db584cd6d46c92f209a44c0f1c829460d327499d`. The independent Git snapshots differ: M4 `ea5bcf0e4119f96ad575cc1d71d9bc2d4a9bf121`, Mac Pro `f2720e6fb4ce34b9e1cd764a24f6dbce90fd632b`. Both build certificates report PASS with no build errors.

| Measurement | MacBook Air M4 | Intel Mac Pro |
| --- | --- | --- |
| Hardware | Mac16,13; 10 CPU cores (4 performance, 6 efficiency); 25,769,803,776 bytes RAM (24 GiB) | MacPro7,1; Xeon W-3275M at 2.50 GHz; 56 logical CPUs; 824,633,720,832 bytes RAM (768 GiB) |
| OS / Python | macOS 26.6.2 build 25G83; Python 3.14.7 | macOS 15.0.1 build 24A348; Python 3.9.6 |
| Direct compiler workers | 2, each using `-j1` | 8, each using `-j1` |
| Successful project modules | 2,744, including the aggregate | 2,744, including the aggregate |
| Builder wall time | 4,767.596175 seconds (79.46 minutes) | 7,016.92454 seconds (116.95 minutes) |
| Certificate start UTC | 2026-12-02 17:15:24.950449 | 2026-12-02 17:21:30.643929 |
| Certificate finish UTC | 2026-12-02 18:34:52.530760 | 2026-12-02 19:18:27.746521 |
| External `/usr/bin/time -l` | 4,767.63 real / 5,873.64 user / 3,358.86 system seconds | 7,017.00 real / 16,841.45 user / 25,634.40 system seconds |
| Largest-child resident-memory high-water mark | 5,799,247,872 bytes | 4,447,502,336 bytes |
| Swaps reported for the command | 0 | 0 |

These are different hardware, architecture, OS, Python and worker configurations. **This is not a worker-scaling benchmark.** Their elapsed-time difference does not isolate the effect of changing the worker count. Largest-child RSS is not peak aggregate RAM, and zero command swaps is not a host-wide swap-pressure measurement. Total cache-preparation time and peak simultaneous memory were not measured.

The M4 build used explicit private-library read denial. Its [sanitized build receipt and resources](../certificates/evidence/macbook/README.md) retain separate original/export fingerprints; raw local evidence remains under `.lake/reproductions/macbook/`. Downloaded raw Mac Pro evidence is under `.lake/reproductions/mac-pro-build-20261202/`, including `evidence/build-certificate.json`, `resource.log` and `build-driver.log`. Its [5,496-file sanitized build export](../certificates/evidence/mac-pro-build/EVIDENCE_INDEX.json) is complete. Raw artifacts can contain private filesystem prefixes and must retain distinct original/export hashes when published.

Both completed builds have 2,744 legacy compilation receipts binding main `.olean` files only; the downloaded remote records also contain no all-part compile fingerprints. Complete before/after verification snapshots bind exported/server/private input parts at verification time; they do not retroactively create all-part compilation receipts. The current runner records every emitted part for subsequent builds. See [the kernel evidence explanation](KERNEL_CERTIFICATE.md) for the actual per-run qualification.

## Disk observations

| Observation | Measured value and scope |
| --- | --- |
| M4 project output | `du -sk`: 1,689,156 KiB after compilation at 2026-12-02 18:44:58 UTC; excludes public caches and toolchain |
| Mac Pro project output | `du -sk`: 1,689,156 KiB at 2026-12-02 19:23:04.430634 UTC |
| Mac Pro public packages | `du -sk`: 7,845,316 KiB at the same observation; includes package sources, Git data and caches |
| Mac Pro filesystem free space | 494,703,161,344 bytes at the same observation |

The Mac Pro snapshot was taken **after the source build completed while stronger verification was active**. These are allocated-block and free-space observations, not peak working disk or unique physical-storage measurements. The raw record is `post-build-disk.json` in the downloaded Mac Pro evidence directory. Setup free-space observations were about 153 GiB on the laptop and 473 GiB on the remote data volume; they also are not peak disk-use measurements. Serial numbers, hardware UUIDs, SSH addresses and personal paths are excluded.

## Verification and CI workloads

The M4 `verification-v4` passed in **185.541998 seconds** (external wall time 185.63 seconds), with largest-child RSS 5,149,474,816 bytes and zero command swaps. It checked all 12,377 public declarations, all 36 results / 50 mapped names, 51 expanded predicates, four root closures and the 85,904-declaration union, three named kernel replays and four negative controls. All 36,290 project/public/toolchain kernel input files, totaling 9,167,226,904 bytes, were unchanged before/after checking. Its retained [M4 certificate](../certificates/MACBOOK_NAMED_KERNEL_CERTIFICATE.json) has named scope and does not independently replay imported bodies.

The Mac Pro's stronger complete audit is **PASS in 1,953.855019 seconds (32.56 minutes)**, from `2026-12-02T19:18:31.865263Z` to `2026-12-02T19:51:05.830493Z`. Its actual fresh-mode receipt is now the [primary kernel certificate](../certificates/KERNEL_CERTIFICATE.json). It covers all 36 results / 50 names, 51 predicates, the exact canonical 82,189-declaration inventory, the 85,904-declaration union, only the three permitted axioms, and all four negative controls. Its elaborated-type transcript is byte-identical to M4's 2,474,519-byte output.

| Remote verification measurement | Observed value and scope |
| --- | --- |
| Aggregate fresh replay | `leanchecker --fresh -v EulerLean`: PASS, 1,176.918574 seconds; safe, nonpartial imported/local declarations replayed into a fresh environment |
| Subsequent named replays | Theorem12Actual: 51.432165 seconds; Definition11Distribution: 38.667301 seconds; Proposition46: 49.272289 seconds; all PASS |
| External command time | 1,954.15 real / 1,610.64 user / 218.35 system seconds |
| Largest-child RSS | 5,539,094,528 bytes; not peak aggregate RAM |
| Command swaps | 0; not a host-wide swap-pressure measurement |
| Stable verification inputs | 36,277 project/public-package/toolchain object parts, 9,165,678,536 bytes; unchanged before/after |

[The 37-file sanitized verification export](../certificates/evidence/mac-pro-verify/EVIDENCE_INDEX.json) passes privacy screening and retains original/export hashes. Raw verification, driver and resource logs remain under `.lake/reproductions/mac-pro-verify-20261202/`. Fresh replay is an actual completed check using the pinned Lean kernel, not a separate kernel implementation or a claim that every mathematical proof body was manually reread. The per-machine input counts describe their respective object trees; they are not interchangeable snapshots.

| CI workload | Latest observed result |
| --- | --- |
| Hosted Linux source and named kernel | One source worker with public caches; run `46946168843` at `90ff2ec` is still compiling project sources. No completed full source/kernel benchmark or PASS is claimed. |
| Prior named-scope proof-green documentation | Run `46949190711` at `3ad084b` SUCCESS; downloaded artifact under `.lake/ci/46949190711/`. Final fresh-scope documentation CI remains pending. |
| Qualified semantic/blueprint gate | Run `46949197973` at `3ad084b` SUCCESS |

Earlier harness failures remain preserved separately; they did not require restarting the successful M4 source build. Cache setup, source compilation, named replay, fresh aggregate replay and blueprint rendering retain separate timings and receipts.

## Historical context and limits

The original manuscript snapshot records 2,744 modules and 5,643.115 seconds for its final two-worker invocation. Its logs contain no dependency-compilation lines, but `seconds_this_invocation` does not establish whether an earlier invocation compiled a prefix. It is not an instrumented fully fresh benchmark, and no speedup over it is inferred.

The remote cache's initial download encountered a 256-open-file soft limit. A retry with a process-local limit of 8192 completed, reporting no files left to download and decompression of 4,887 cached files in 23.646 seconds. That is retry/extraction time, not total cold-cache preparation time.

Two source workers completed on the 24 GiB M4 and eight completed on the 768 GiB Mac Pro. These observations do not establish a minimum memory requirement or a controlled concurrency recommendation for other machines. Fresh imported-body replay has its own measured remote workload above; that result does not establish its memory requirement on other hosts.
