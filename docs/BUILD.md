# Reproduce the project build

The release uses Lean `leanprover/lean4:v4.33.0` and the nine exact public Git revisions in `lake-manifest.json`. Mathlib is pinned to `db584cd6d46c92f209a44c0f1c829460d327499d`. The original proof source is `be1e0bd72a02c235be7976cf669f308792eea52a`; the curated export has its own Git revision. A new build certificate records the export revision and every production Lean/configuration file hash.

Use Python 3.11 or later for the complete release tooling (the standalone build/verifier also support Python 3.9), Git, Elan and the pinned Lean toolchain. Prepare the public dependency caches before starting the project verification. The verification does not need the author's private library: its required adaptations are ordinary source files in this release, with their provenance and license notices.

## Create matching clean checkouts

From an empty working directory, with GitHub read access to the private reviewer repository, create one checkout for public dependency caches and another for fresh project compilation. Both are detached at the same exact commit, even if the preparation branch advances between clones:

```sh
review_repo=https://github.com/pcsong25/euler-nonuniqueness-lean.git
git clone --branch release-preparation --single-branch "$review_repo" cache-checkout
review_revision=$(git -C cache-checkout rev-parse HEAD)
git clone --branch release-preparation --single-branch "$review_repo" project-checkout
git -C cache-checkout checkout --detach "$review_revision"
git -C project-checkout checkout --detach "$review_revision"
```

The first clone selects the revision to reproduce; use its recorded full commit when comparing results with a published certificate. The commands below use these sibling directories.

## Prepare public dependencies

Install the pinned toolchain and obtain matching public caches in the cache checkout:

```sh
cd cache-checkout
elan toolchain install leanprover/lean4:v4.33.0
lake exe cache get
```

`lake exe cache get` is a preparation operation. It can build the cache downloader executable and fetch public packages; it is separate from the measured project-source build. It must use this release's unchanged lock files. It does not constitute verification of this project.

The fresh project checkout must have its release files committed, no modified tracked files, and an absent or empty `.lake/build`. The cache checkout's `.lake/packages` directory must contain all nine pinned, clean public package checkouts and their matching object caches. The runner checks all nine Git revisions and tracked-source cleanliness before compilation and again after it.

## Compile the project

Switch to the fresh checkout and run:

```sh
cd ../project-checkout
test "$(git rev-parse HEAD)" = "$(git -C ../cache-checkout rev-parse HEAD)"
python3 -m unittest discover -s tests -v
python3 scripts/release_build.py \
  --packages ../cache-checkout/.lake/packages \
  --workers 2 \
  --output certificates/runs/local-build
```

If matching dependencies already exist in this fresh checkout's `.lake/packages`, omit `--packages`. The runner accepts one through 64 workers. Start with two on a 24 GB laptop; independently measured machines can use a different limit, for example `--workers 8`. Each Lean process uses `-j1`.

The runner compiles the 2,743 registered project modules and the `EulerLean` aggregate in import order. It invokes Lean directly through `lake env lean`, preserving the library's `autoImplicit=false` and `relaxedAutoImplicit=false` options. It never invokes `lake build`, package targets, native evaluation, or a dependency source compiler. Missing imported objects cause failure. The `lake env` wrapper supplies the pinned search path; it does not compile imports.

A run starts without project objects. Existing project build artifacts and nonempty evidence directories are rejected. Use a new checkout/output directory for another clean run. The runner deliberately does not resume old module stamps.

`certificates/runs/local-build` contains:

- `inputs.json`: source revision, toolchain, locked package revisions and production source/configuration hashes;
- `modules/*.json` and `modules/*.log`: actual command, exit code, elapsed time, source/object/log hashes for each compiled module;
- tool version logs and `build-certificate.json`.

A successful `build-certificate.json` has `status: "PASS"`. A failed or interrupted run writes `status: "PARTIAL"`, records the actual error and exits nonzero. A build PASS certifies the source compilation only. Run the kernel/trust checks separately.

## Check types, axioms and the kernel evidence

```sh
python3 scripts/release_verify.py \
  --build-evidence certificates/runs/local-build \
  --output certificates/runs/local-verify \
  --kernel-mode named
```

This named-mode command checks the complete fresh source build, all successful build stamps and object/source/log hashes, source screening, all public axiom requests, the exact theorem type, all 36 named results, four transitive release closures, their union, named defining-module kernel replays and isolated negative controls. It records full kernel-input snapshots before and after checking. Its output includes `verification-certificate.json`, `ELABORATED_TYPES.txt`, generated audit sources, inventories and original logs. Named replay checks the defining modules against their imported environment; it does not independently replay every imported proof. See [KERNEL_CERTIFICATE.md](KERNEL_CERTIFICATE.md).

For the stronger replay of the aggregate together with all its imports:

```sh
python3 scripts/release_verify.py \
  --build-evidence certificates/runs/local-build \
  --output certificates/runs/local-verify-fresh \
  --kernel-mode fresh
```

Fresh mode additionally replays the aggregate and all its imported constants. This is kernel replay of cached objects; it does not rebuild public dependency sources. It can require substantially more memory and time than named replay, so use the [observed measurements](BUILD_BENCHMARKS.md) when selecting a machine. Both modes use Lean's own kernel. A command requesting fresh mode is not evidence that it completed.

To run an updated audit script against an earlier unchanged proof checkout, specify `--project /path/to/checked-project` and `--build-evidence /path/to/evidence`. The production source/configuration hashes must still match. The certificate records the build and verification Git revisions separately. The verifier itself need not be copied into the checked checkout.

## Measurements and publication

Wall time is measured with a monotonic clock. Platform, Python version, logical CPU count and available physical-memory information are recorded. `largest_child_maxrss_bytes` is the largest child's high-water RSS from `getrusage(RUSAGE_CHILDREN)`; it is **not** simultaneous aggregate memory usage. Parallel module elapsed times overlap and must not be interpreted as CPU time.

Actual fresh and historical build measurements, with their limits, are recorded separately in [BUILD_BENCHMARKS.md](BUILD_BENCHMARKS.md). Their durations are not predictions for another machine.

Keep original local evidence unchanged. Verification JSON explicitly encodes absolute checkout/evidence prefixes as `$PROJECT`/`$EVIDENCE`; hashes cover the unchanged artifact bytes. Historical build JSON can contain absolute local paths. For public distribution, publish a documented sanitized receipt together with the original evidence hashes, and retain the original evidence privately. Do not rewrite a log and continue to label its old hash as the hash of the rewritten bytes.

The intended public summary locations are `certificates/KERNEL_CERTIFICATE.json` and `certificates/ELABORATED_TYPES.txt`. They are copied or assembled only from completed observed checks. A running or failed check remains PARTIAL.
