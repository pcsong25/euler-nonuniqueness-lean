# Targeted import-context evidence

[The index](EVIDENCE_INDEX.json) records original and exported SHA-256 values for every file. Exported JSON objects carry separate redaction provenance; hashes inside the inspection receipt refer to original bytes.

The three declaration-array files and the relocation array use `.json.txt` to preserve the original JSON text. The two executable inspection sources use `.lean.txt` so release tooling does not automatically execute their fixed temporary output paths. Their names inside the original receipt are unchanged. Adjust output paths before deliberately rerunning those inspection sources.

The original and fresh canonical declaration arrays are byte-identical; under an aggregate import, only the recorded owners change. Full raw types and stored proof expressions were compared, including metadata and universe/binder names. See [findings](object-context/FINDINGS.md), [the inspection receipt](object-context/TARGETED_EXPR_COMPARISON_RECEIPT.json), and [object provenance](object-context/OBJECT_PROVENANCE.json). This targeted inspection is separate from the complete new kernel replay and its certificate.
