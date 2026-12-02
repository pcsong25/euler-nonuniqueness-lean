# Independent Intel Mac Pro source build

The [actual build certificate](mac-pro-build/build-certificate.json) records PASS for all 2,744 modules, eight workers, and 7,016.92454 seconds. Every production-source/configuration fingerprint and all nine package pins match the completed laptop build. The separate Git snapshot was created from the same curated current-file archive, without transferring the original development history.

The [evidence index](EVIDENCE_INDEX.json) identifies original and exported hashes. JSON receipts carry explicit export provenance; embedded module/log/object fingerprints refer to original bytes. [Resource output](mac-pro-resources/resource.log), [selected hardware fields](mac-pro-resources/hardware.json), and [post-build disk measurements](mac-pro-resources/post-build-disk.json) retain their measurement scopes. Largest-child RSS is not peak aggregate memory; post-build disk use is not its peak.

These compilation receipts are legacy main-object-only receipts. Later full-part verification snapshots do not retrospectively change that fact. Stronger fresh-environment verification is recorded separately after it completes. No source build or imported-proof replay result is inferred from a running process.
