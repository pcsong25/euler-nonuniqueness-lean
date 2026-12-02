# Build benchmarks

The reproduction method compiles Euler project sources with matching cached public dependencies. It does not rebuild Mathlib from source. Source compilation and kernel verification are separate workloads and have separate results.

## Completed fresh laptop build

The observed MacBook Air build certificate reports **PASS: 2,744 modules in 4,767.596175 seconds (79.46 minutes)**, with two direct Lean compiler workers using `-j1`. Its source checkout was `ea5bcf0e4119f96ad575cc1d71d9bc2d4a9bf121`, with an empty project output directory at launch, the nine pinned public dependency caches, and explicit private-library read denial. Lean was `4.33.0`; Mathlib was `db584cd6d46c92f209a44c0f1c829460d327499d`. The certificate spans `2026-12-02T17:15:24.950449Z` to `2026-12-02T18:34:52.530760Z` and records no build errors.

| Measurement | Observed value and scope |
| --- | --- |
| Hardware / OS | Apple M4, Mac16,13; 10 CPU cores (4 performance, 6 efficiency); 25,769,803,776 bytes RAM (24 GiB); macOS 26.6.2 build 25G83; Python 3.14.7 |
| Project compilation | 2,743 registered modules plus the aggregate; 2,744 successful module receipts |
| Builder wall time | 4,767.596175 seconds |
| External command time | `/usr/bin/time -l`: 4,767.63 real, 5,873.64 user and 3,358.86 system seconds |
| Largest-child resident-memory high-water mark | 5,799,247,872 bytes, reported by the build certificate and external resource summary; **not peak aggregate RAM** |
| Command resource summary | Zero swaps recorded for this invocation; no host-wide swap-pressure measurement is claimed |
| Project output footprint | 1,689,156 KiB allocated by `du -sk` after compilation at 18:44:58 UTC; excludes public caches and toolchain; not peak disk use |
| Cache preparation and peak aggregate RAM | Not measured |

Original local evidence is retained under `.lake/reproductions/macbook/evidence/`, with the external resource record at `.lake/reproductions/macbook/resource.log`. Those raw local artifacts can contain private filesystem prefixes and must be sanitized with distinct original/export hashes before distribution.

This build used the earlier runner whose compile receipts bind main `.olean` bytes only. They are explicitly legacy receipts. Current verification snapshots exported/server/private object parts before and after checks; those verification-time snapshots must not be relabelled as contemporaneous all-part compilation receipts. The newer runner records all emitted parts for future builds. See [the kernel evidence explanation](KERNEL_CERTIFICATE.md).

The complete laptop verification `verification-v4` passed in **185.541998 seconds** (external wall time 185.63 seconds), with a largest-child resident-memory high-water mark of 5,149,474,816 bytes and zero swaps recorded for that command. It checked all 12,377 public declarations, all 36 results/50 mapped names, all four root closures and the 85,904-declaration union, three named kernel replays and four negative controls. All 36,290 project/public/toolchain kernel input files (9,167,226,904 bytes) were unchanged before/after checking. Named replay does not independently replay imported bodies. [Sanitized evidence](../certificates/evidence/macbook/README.md) retains distinct original/export fingerprints.

Three earlier verifier attempts remain PARTIAL: header/tactic classification (2.505825 seconds), unsupported predicate-printer option (113.931191 seconds), and universe-decorated axiom display names (103.598578 seconds). The corrected canonical-context comparison reproduces the complete original dependency TSV exactly and records the aggregate's 19 owner changes separately. No source build was restarted to correct these harness issues.

## Other runs at this checkpoint

| Machine | Configuration | Observed status |
| --- | --- | --- |
| Intel Mac Pro | MacPro7,1; Intel Xeon W-3275M at 2.50 GHz; 56 logical CPUs; 824,633,720,832 bytes RAM (768 GiB); macOS 15.0.1 build 24A348; independent sanitized snapshot `f2720e6fb4ce34b9e1cd764a24f6dbce90fd632b`; eight direct compiler workers | Source build RUNNING; final count, duration and resources pending. Updated audit tools are installed; fresh aggregate verification is queued. |
| GitHub-hosted Linux | Conservative one-worker source build; minimum 6 GiB RAM and 22 GiB free disk; public dependency caches only | No completed full source/kernel benchmark. Run `46935672227` stopped after 174 modules because of the same header-classifier defect. Superseded runs were cancelled. The final corrected named-mode run is `46946168843` at `90ff2ec`; its actual result is pending. |

The remote cache's initial attempt hit a 256-open-file soft limit. Retrying the same pinned download with a process-local limit of 8192 succeeded: the retry reported no files remaining to download and successful decompression of 4,887 cached files in 23.646 seconds. This is retry/extraction time, not total cold cache preparation time.

At setup, the laptop filesystem reported about 153 GiB free and the remote data volume about 473 GiB free. These are initial free-space observations, not peak disk-use measurements. Serial numbers, hardware UUIDs, SSH addresses and personal paths are excluded.

## Historical comparison and hardware guidance

The original manuscript snapshot records 2,744 source modules and 5,643.115 seconds for its final two-worker invocation. Its logs contain no dependency compilation lines, but its `seconds_this_invocation` field does not establish whether an earlier invocation compiled a prefix. It lacks the instrumentation needed for a fully fresh benchmark; no speedup over that historical run is inferred.

The laptop result supports starting with two source workers on a 24 GiB machine. For 16 GiB, start with one worker; for 32–64 GiB, begin with two and increase only after observing memory pressure. Keep fresh replay sequential initially. The eight-worker Mac Pro run has not yet supplied a completed performance result.

Plan for tens of gigabytes of working disk. A former full Lake output tree occupied about 9.2 GiB and its public packages about 7.8 GiB, excluding toolchain storage; these are not measurements of the new direct build's peak footprint. Cache preparation, clean compilation, incremental rebuilding, named replay, fresh aggregate replay and blueprint rendering must retain separate timings and certificates.
