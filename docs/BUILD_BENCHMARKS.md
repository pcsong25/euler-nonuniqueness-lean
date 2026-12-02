# Build benchmarks

The official reproduction method compiles Euler project sources with matching cached public dependencies. It does not rebuild Mathlib from source. No incomplete run is recorded as a successful benchmark.

## Recorded historical run

The original manuscript snapshot records 2,744 source modules including its aggregate and `5,643.115` seconds (94.05 minutes) for the final two-worker invocation. Per-module logs contain 2,744 project compilation lines and zero dependency compilation lines. This establishes cache reuse in that recorded run. Its stamps do not record peak RAM, swap, a complete machine fingerprint or whether any earlier invocation had already compiled a prefix; the elapsed field is explicitly `seconds_this_invocation`. Those limitations prevent treating it as a fully instrumented fresh benchmark.

## New independent runs

| Machine | Measured hardware / OS | Build configuration | Current result |
| --- | --- | --- | --- |
| MacBook Air | Apple M4; Mac16,13; 10 CPU cores (4 performance, 6 efficiency); 25,769,803,776 bytes RAM (24 GiB); macOS 26.6.2 build 25G83 | Fresh dedicated checkout, empty project output, cached public dependencies, two Lean processes with `-j1`; explicit private-library read denial | Running; elapsed time, final count, exit status and resource record pending |
| Intel Mac Pro | MacPro7,1; Intel Xeon W-3275M at 2.50 GHz; 56 logical CPUs; 824,633,720,832 bytes RAM (768 GiB); macOS 15.0.1 build 24A348 | Sanitized independent snapshot; Lean 4.33.0; newly downloaded matching caches; eight direct compiler workers | Running; no completed benchmark claimed |
| GitHub-hosted Linux | Not yet measured | Planned conservative one-worker source build and separately recorded verification | Not yet run |

At setup, the laptop filesystem reported about 153 GiB free and the remote data volume about 473 GiB free. These are observations, not peak-disk-use measurements. Serial numbers, hardware UUIDs, SSH addresses and personal paths are intentionally excluded.

The remote cache's initial attempt hit the default 256-open-file soft limit. Retrying the same pinned download with a process-local limit of 8192 succeeded: the retry reported no files remaining to download and successful decompression of 4,887 cached files in 23.646 seconds. That is a retry/extraction time, not the total cold download time. The failed setup and retry must remain distinguishable from compilation time.

The build runner records wall time and `getrusage(RUSAGE_CHILDREN).ru_maxrss`. The latter is the largest child process's resident-memory high-water mark, not the simultaneous total of every compiler worker. `/usr/bin/time -l` records an additional command-level resource summary on the Mac runs. No aggregate-memory or peak-swap measurement is invented.

## Hardware guidance

These are conservative extrapolations until the new measured runs finish, not performance promises.

- **16 GiB:** use one compiler worker and one kernel replay at a time; ensure sufficient disk for the toolchain, dependency caches and fresh project outputs.
- **24 GiB:** begin with two source workers, as on the measured laptop. Keep fresh replay sequential and inspect memory before adding parallelism.
- **32–64 GiB:** begin with two workers and increase only after measuring the largest modules and memory pressure. CPU, thermal and storage limits also matter.
- **Larger machines:** choose parallelism from actual CPU, memory and I/O observations; the Mac Pro uses eight workers despite having 56 logical CPUs.

Plan for tens of gigabytes of working disk. A former full Lake output tree occupied about 9.2 GiB and its public packages about 7.8 GiB, excluding toolchain storage. The new direct compiler build may have a different footprint; no saving is claimed until measured. A standard hosted runner can fail the resource preflight or the real build; such failure is reported rather than relabelled as success.

Clean source compilation, incremental rebuilding, named kernel replay, fresh-environment replay and blueprint generation are separate workloads. Their timings and certificates must remain separate.
