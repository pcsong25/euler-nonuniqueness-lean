# Continuous integration

Three independent workflows run on pushes, pull requests and manual dispatch. They use GitHub-hosted `ubuntu-24.04` runners, read-only repository permissions, no supplied secrets, no self-hosted runners and no Pages deployment. Checkout does not persist credentials. No badge or readiness claim follows merely from committing these workflows: inspect the actual run and its evidence artifacts.

## Source and kernel

[source-proof.yml](../.github/workflows/source-proof.yml) has a 300-minute job limit and one Lean worker. A preflight records actual physical memory and free disk space, requiring at least 6 GiB RAM and 22 GiB free disk before downloading toolchain/cache inputs. These are minimum checks, not a prediction that every module will fit a standard private-repository runner. Memory exhaustion, missing cache objects, insufficient disk or a timeout are failures. The workflow does not buy a larger runner or turn a failed build into a skipped success.

The [first measured Linux run](https://github.com/pcsong25/euler-nonuniqueness-lean/actions/runs/46933729373) failed this gate with 8,317,911,040 RAM bytes and 12,850,601,984 free disk bytes; it did not start a source build. The revised workflow first removes only unrelated preinstalled .NET, Android, Haskell/GHCup and CodeQL SDK directories on the disposable GitHub-hosted Linux runner. Their paths were checked against the official [runner image installation scripts](https://github.com/actions/runner-images/tree/main/images/ubuntu/scripts/build). Cleanup refuses a local or self-hosted environment, records free disk before and after, and leaves the same hard 22 GiB preflight in place. It does not remove Lean, Python, project sources or public dependency objects. Actual reclaimed capacity and any later resource failure are execution results, not assumed by this configuration.

The workflow first checks release integrity and runs all Python failure-control tests. The pinned Lean action then installs the declared Lean toolchain and bootstraps **public mathlib dependency caches**. Its automatic build, test, lint, project-cache restore/save and external checker/audit features are explicitly disabled. The mathlib cache client's own bootstrap is a separate setup operation; it is not described as a fresh proof check of public dependencies. No EulerLean project object cache is restored.

The subsequent commands are:

```sh
python3 scripts/release_build.py --workers 1 --output certificates/runs/ci-build
python3 scripts/release_verify.py \
  --build certificates/runs/ci-build/build-certificate.json \
  --output certificates/runs/ci-verify --kernel-mode named
python3 scripts/check_blueprint.py --checkdecls --lean-project "$PWD"
```

The builder requires a clean committed source checkout and an empty project `.lake/build`. It validates public dependency pins and existing object caches, then invokes the Lean compiler directly in dependency order for project sources. It does not use `lake build` to fill missing public dependency objects. A cache shortfall therefore fails rather than silently rebuilding mathlib. Exact commands, inputs, module exits and source/object/log hashes belong to the generated build certificate.

The verifier checks the four principal roots, all 50 declarations in the 36-result mapping, the public declaration inventory and negative controls. This workflow uses `--kernel-mode named`: it replays the three defining modules against their imported checked environments. Its name and badge explicitly identify that scope. All 2,744 project modules are still compiled afresh, and the full transitive body/axiom checks remain required. The blueprint declaration check then runs against those compiled sources.

The optional stronger `--kernel-mode fresh` audit requests one aggregate `leanchecker --fresh` replay of imported and project constants in an empty environment, followed by the named checks. Its memory requirement has not yet been measured on the approximately 8 GiB hosted runner, so it is reserved for the separately recorded 768 GiB remote machine. This resource scope was selected before a fresh-kernel failure, rather than treating an unmeasured checker as suitable for a small runner. Only a successful actual fresh replay authorizes an imported-body replay claim. See [the kernel explanation](KERNEL_CERTIFICATE.md) for the distinctions between source compilation, dependency traversal and fresh proof checking.

Evidence under `certificates/runs/ci-*` is retained on success or failure. Before upload, a separate privacy scan rejects macOS home/volume and Linux home directory paths, and symlink/Git-metadata artifacts. It does not rewrite raw logs or change bytes underneath their recorded hashes. Generic service paths are permitted only when `GITHUB_ACTIONS=true`, `RUNNER_ENVIRONMENT=github-hosted`, `RUNNER_OS=Linux` and `GITHUB_WORKSPACE` exactly matches the default runner workspace derived from `GITHUB_REPOSITORY`. That exception permits only the repository workspace subtree, the pinned Lean 4.33.0 toolchain subtree and the public mathlib download cache. Other runner-home directories, lookalike prefixes and parent-directory traversal remain rejected. Source/document scans have no hosted-runner exception. If privacy checking fails, unsafe evidence is withheld and the job fails. Artifacts are retained for 14 days; they are not a permanent archival certificate or a source of cached project objects for later runs.

## Documentation and blueprint

[docs.yml](../.github/workflows/docs.yml) does not install Lean or use Lean caches. It runs the static release checker and all Python tests, regenerates the blueprint's tracked sources, rejects regeneration differences and checks its source/declaration/result mapping. It installs maintained Ubuntu TeX/Graphviz packages and the exact upstream leanblueprint revision in [blueprint/requirements.txt](../blueprint/requirements.txt), then builds PDF and web outputs. The venv's executable directory is on `PATH` because leanblueprint launches `plastex` as a subprocess. Both outputs must exist and be nonempty. Rendered documents and logs are uploaded as artifacts after the same privacy checks. They are not published as a website.

The public browser graph runtime supplied by pinned [`plastexdepgraph==0.0.5`](https://pypi.org/project/plastexdepgraph/0.0.5/) contains Emscripten's virtual `web_user` home and upstream build paths. The virtual directory is created inside the browser filesystem; see [`createDefaultDirectories` in Emscripten 3.1.55](https://raw.githubusercontent.com/emscripten-core/emscripten/3.1.55/src/library_fs.js). Rendered copies were compared byte for byte with the installed distribution's `plastexdepgraph/static/` assets. The artifact screen permits only these exact relative paths and SHA-256 values:

| Rendered relative path | Bytes | SHA-256 |
| --- | ---: | --- |
| `js/hpcc.min.js` | 117,436 | `5b89eaba7e26acaf24e50279dde60ef33a1833e037ea18dd3b465ba49456c369` |
| `js/graphvizlib.wasm` | 1,099,314 | `d0b94b72100d77383de7e2f2afc344c3f613d1cd453e9cbf264759d7d2c62d86` |

A changed byte at either path fails the fingerprint check. Identical bytes at another path receive ordinary privacy screening, and all other files retain the home-directory policy. The runtime files are retained unchanged so the interactive dependency graph continues to work; no home-directory string is globally exempted.

The static command can be run before downloading any Lean caches:

```sh
python3 scripts/check_release.py
python3 -m unittest discover -s tests -v
```

It checks the exported source hashes against the source manifest **and** the separately recorded import inventory, frozen toolchain/Lake lock hashes, all local imports, missing sources, source/document symlinks, included attribution/provenance hashes, the 36 manuscript rows and 50 source-owned declaration names, and relative Markdown links. Negative tests exercise changed files, a rewritten export receipt, duplicate/outside-root receipts, missing imports, source/document symlinks, lock changes, broken links and unsafe artifact paths. It makes no Lean proof or semantic-completion claim. Existing kernel-certificate status may be reported as pending or partial without converting this integrity check into a false kernel success.

The static receipts are a review boundary, not a signature system. Deliberately changing both independently recorded receipts and the checker can defeat local consistency checks. Such edits must be reviewed against the frozen revision and historical fingerprints. CI does not decide whether the Lean statement faithfully expresses every manuscript claim.

## Semantic readiness

[semantic.yml](../.github/workflows/semantic.yml) runs the separate mandatory readiness command directly:

```sh
python3 scripts/check_blueprint.py --require-complete
```

It has no `continue-on-error`, success fallback or masked exit status. The initial preparation runs correctly failed with incomplete correspondence receipts. All 36 expanded-statement decisions have since been independently reviewed and recorded with their explicit scopes; the local semantic gate now passes. Its GitHub result must be read from the actual run for the pushed revision. A green documentation or source/kernel job does not override that failure. See [the semantic report](SEMANTIC_CORRESPONDENCE.md) and [all 36 results](ALL_36_RESULTS.md).

## Reviewed action pins and installation boundary

The workflows use exact full commit pins:

| Action | Reviewed commit | Review scope |
|---|---|---|
| actions/checkout | `f548e57e544e1ff5a4c46bf1e1b8685f8e4a348a` | [Pinned metadata](https://github.com/actions/checkout/blob/f548e57e544e1ff5a4c46bf1e1b8685f8e4a348a/action.yml); credentials persistence explicitly disabled |
| actions/upload-artifact | `cf430e030ddbb5b0abf93d22962f4752f3646cd9` | [Pinned metadata](https://github.com/actions/upload-artifact/blob/cf430e030ddbb5b0abf93d22962f4752f3646cd9/action.yml); explicit evidence paths, no hidden files |
| leanprover/lean-action | `498ce7030982ff0e0cecd98a8f5a7c90615b4e41` | [Pinned metadata](https://github.com/leanprover/lean-action/blob/498ce7030982ff0e0cecd98a8f5a7c90615b4e41/action.yml), [configuration script](https://github.com/leanprover/lean-action/blob/498ce7030982ff0e0cecd98a8f5a7c90615b4e41/scripts/config.sh) and [installer](https://github.com/leanprover/lean-action/blob/498ce7030982ff0e0cecd98a8f5a7c90615b4e41/scripts/install_elan.sh); setup-only flags reviewed |

This review covers the action metadata and the invoked Lean installation/configuration scripts; it is not formal verification of bundled JavaScript or every installer dependency. The pinned Lean action still downloads the elan installer from `elan/master`, and Ubuntu/Python package infrastructure remains a mutable bootstrap input. The toolchain string, public Git source revisions and release source fingerprints are locked; the entire CI installation chain is not claimed to be hermetic. Changing action pins or enabling project caches/builders requires reviewing those behavior changes.

Source/kernel runs are triggered by Lean source, locked inputs, the four build/kernel-audit tools and their tests, and the result/source manifests. Artifact privacy, blueprint presentation and documentation changes run their own checks without recompiling unchanged proof sources. Documentation-only pushes run their documentation and semantic checks without repeating the unchanged expensive proof build. This is not a new source-proof PASS for the documentation commit: the recorded checked revision and source hashes remain authoritative. Manual dispatch can always recheck a selected revision.

The first run with strict Linux-home screening built the documents but rejected log paths split across lines by TeX/plasTeX. Rendering now uses an exact-commit disposable checkout at a short temporary path, with its own virtual environment; only the generated PDF/web outputs and raw logs return to the original workspace. The privacy detector is unchanged. This avoids ambiguous wrapped service paths without broadening allowed home directories or rewriting hashed logs.
