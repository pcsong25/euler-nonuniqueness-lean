# What the kernel certificate checks

The certified mathematical roots are:

| Root | Meaning |
| --- | --- |
| `EulerLean.Euler.theorem12` | The exact `Theorem12Target` for every finite real exponent greater than one |
| `EulerLean.Euler.definition11_iff_distribution_momentum` | Definition 1.1 with unrestricted distributional pressure |
| `EulerLean.Patch.proposition_4_6` | Simultaneous finite-step continuation for the prepared Section 6.2 family, with the inherited measured-phase admission conditions |
| `EulerLean.Patch.Proposition46.realize` | Its finite-family realization |

The completed Mac and Linux audits recover 82,189, 59,092, 79,970 and 71,669 reachable declarations at these roots, respectively, matching the historical frozen counts. Reachable opaque-value counts are 52, 48, 52 and 52. The actual certificates bind each observed run and its input snapshots; the all-result union contains 85,904 declarations.

## Observed checks

`python3 scripts/release_verify.py --build-evidence BUILD_DIR --output NEW_DIR` writes a certificate from actual command results. It does not treat historical prose or a green project build as a completed verification. It checks:

1. The fresh build certificate, the complete aggregate module graph, all source/configuration hashes, all module stamps, successful exits, original log hashes, object hashes and nine pinned clean public package sources.
2. The conservative production source scan and complete axiom output for all public declarations. The frozen release contains 12,377 public declarations, six axiom-free.
3. The literal theorem type in `EulerLean/Audit/Main.lean`, including its fully quantified example and printed defining predicates. `ELABORATED_TYPES.txt` records those outputs, the checked types/axioms of every declaration associated with the 36 manuscript results, and a `pp.all` transcript of the key custom PDE, flow and continuation predicates.
4. `reports/RESULT_MAP.json`: all 36 result labels and their 50 mapped declarations. Each declaration is checked in the compiled environment. The mapping establishes where the claimed result lives; it is not itself a semantic proof that its statement matches the paper.
5. Four root-specific transitive inventories and a union inventory for all mapped declarations. The traversal follows declaration types, proof/definition values including opaque values, inductive constructors and recursor rules. It rejects unapproved axioms, unsafe/partial declarations, missing opaque values, free variables, metavariables and production dependencies on Scratch. The theorem's module/kind/name inventory must match the reviewed historical inventory byte for byte.
6. Kernel replays of the three defining modules containing the four roots, with their actual exits and log hashes, and optional fresh aggregate replay. Every other tracked Lean file, including the retained Scratch audits and blueprint declaration checks when included, is also elaborated.
7. Isolated negative controls: assigning the theorem to `False` must produce a type mismatch; a `sorry` proof and a new custom axiom must be exposed and rejected by the axiom validator; the body traversal must reject an unsafe declaration. These fixtures are written only under the evidence directory and are never imported by production.

For each of the four release roots, the observed transitive axiom set must equal exactly `{propext, Classical.choice, Quot.sound}`. Every other public/named declaration's axiom set must be a subset of that allowlist. Missing, duplicate, or unexpected evidence fails verification.

A failed or interrupted command produces `status: "PARTIAL"`, records the error, retains available logs and exits nonzero. PASS describes the checks actually selected and completed. The certificate records its kernel replay mode explicitly.

## Stored-body inspection and kernel replay

The custom traversal reads declarations and stored values from Lean's imported checked environment. This proves that the inspected closure has the reported structure and permitted axiom leaves. Traversal is an inspection operation; it does not itself send all those stored proof terms to a new kernel environment. The inventory columns are module, declaration kind and name. Equality of these rows is equality of dependency identities, not a proof-body digest comparison. The frozen inventory is compared byte for byte under the original `Theorem12Actual` import context. The separate aggregate audit requires identical names and kinds and records every context-dependent generated-theorem owner change; those changes must reconstruct the aggregate hash exactly. [The import-context investigation](../reports/THEOREM12_IMPORT_CONTEXT_AUDIT.md) retains the targeted type/proof comparison and its provenance. Project source/object hashes provide separate integrity evidence.

The default command `leanchecker -v ExactModule` replays that module's newly defined declarations against its imported environment. Lean 4.33.0 loads its exported, server and private object parts. The replay sends safe definitions, theorems and opaque values to the kernel; it regenerates inductives and compares constructors/recursors. It does not independently recheck every imported proof. Lean's replay skips unsafe and partial constants, which is why the separate transitive rejection matters.

With `--kernel-mode fresh`, the verifier runs `leanchecker --fresh -v EulerLean` once, followed by the three named defining-module checks. It checks safe definitions, theorems, opaque values and inductive declarations from imported and project modules in an empty environment; the upstream unsafe/partial skip behavior remains subject to the separate closure rejection. Only after that aggregate replay succeeds does the certificate set `imported_bodies_independently_replayed: true`. A request or a failed replay leaves it false. This stronger check addresses the imported opaque bodies, all 52 of which in the theorem's frozen inventory belong to Init or mathlib. It does not compile dependency sources. Both modes use Lean's own kernel; neither is an independent external kernel implementation.

The current primary certificate records the completed Intel Mac Pro fresh-mode audit. The separately retained [laptop certificate](../certificates/MACBOOK_NAMED_KERNEL_CERTIFICATE.json) records its successful named-mode audit and its narrower imported-environment trust scope. Both use the same frozen mathematical source and nine public dependency pins.

The [hosted Linux source/named CI evidence](../certificates/evidence/source-ci-final/README.md) records a third complete source build and successful named-mode audit at `90ff2ec4334788c18f7ee5185a701a06c328d0f4`. Its 2,744 compilation receipts bind all 2,746 emitted project kernel parts, including the module-format companions. The earlier Mac builds retain their main-only compilation classification; their complete verification-time snapshots remain separate evidence. Linux checked all 2,749 included Lean files, including the supplemental 50-declaration blueprint checker. Its elaborated-type transcript is byte-identical to both Mac runs.

## Semantic scope

The exact type and proof mechanism require independent mathematical review in addition to machine checks. In particular, review the kernel normalization `K(x)=x⊥/|x|²`, physical curl `2πω`, strong time continuity, actual unforced whole-plane Euler equations, both almost-everywhere invertible measure-preserving transports, common compact datum/test and positive signed gap. The fixed hierarchy scale, original shooting parameters, three Section 7 estimates and inverse-flow compactness are part of that source review.

The historical semantic audits are retained as evidence for the frozen proof source. The automated verifier does not claim to conduct a new mathematical peer review. A publication summary must distinguish historical review, newly observed compilation, stored-body inspection, named kernel replay and optional fresh imported replay.

## Evidence integrity

`verification-certificate.json` records script/source revisions, command exits and durations, original log/artifact hashes, named axiom sets, closure summaries, negative-control results and machine information. `ELABORATED_TYPES.txt` is derived from the actual successful Lean outputs, with its own hash. `$PROJECT` and `$EVIDENCE` are explicit prefix encodings in JSON command/path records; they preserve reproducibility without publishing a local user's absolute directory names.

The build certificate and verification certificate are separate. Original logs and receipts should remain unchanged. Any sanitized public receipt must identify the original hashes and explain its path encoding. Never promote a PARTIAL result to PASS because a previous revision passed.
