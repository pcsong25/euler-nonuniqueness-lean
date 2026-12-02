# Publication preparation handoff

Original checkout is immutable reference; work is in this dedicated nested Git repository.
Original proof: be1e0bd72a02c235be7976cf669f308792eea52a.
Original report HEAD: 022a13ff1b895f94fea35f0b0c8840b9be8c0b67.
Read docs/RELEASE_PLAN.md and RELEASE_READINESS_REPORT.md when available.
New independent audit identified Proposition 4.6 source-scope qualifications (prepared family and admitted measured phase); do not mark full semantic equivalence green pending resolution.
GitHub keyring authentication works only outside sandbox. Private repository created and visibility confirmed: https://github.com/pcsong25/euler-nonuniqueness-lean . Push/CI pending.

Local two-worker fresh build: .lake/reproductions/macbook/project; evidence ../evidence; driver ../build-driver.log; resource ../resource.log. Tool exec session 68729. Build source commit ea5bcf0e4119f96ad575cc1d71d9bc2d4a9bf121.

Remote spc uses /tmp/euler-publication-20261202/project with source snapshot f2720e6fb4ce34b9e1cd764a24f6dbce90fd632b; eight-worker direct build started, pid in ../build.pid, evidence ../evidence, logs ../build-driver.log and ../resource.log. Pinned toolchain4.33 installed; cache retry succeeded after raising per-process file limit8192.

Run updated scripts/release_verify.py from export against completed checked project and evidence; source hashes must match. Need copy latest verifier+dependencies to remote before verification; original archive predates it. Original source checkout is untouched.

Blueprint PDF/web generated locally; semantic gate remains two statement-approved,33 pending,Prop46 unresolved. Async author clarification is pending. Never forge blanket green status.
