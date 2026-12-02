# Author clarification: Proposition 4.6

Recorded during publication review on 2 December 2026. Frozen manuscript SHA-256: `cd8b2f88c5a4be282cc967b8aea80a217043018fedc9aaaf56918a551def52f2`. Frozen Lean proof: `be1e0bd72a02c235be7976cf669f308792eea52a`.

The independent reviewer found that `Proposition46.AtScale` quantifies over the prepared Section 6.2 finite family, and that `Result` and `Both` retain the measured-phase admission needed for signed continuation and positive crossings. The printed Proposition 4.6 on page 38 does not repeat these restrictions. Proposition 5.1 on page 39 states the measured relative phase interval explicitly.

The manuscript author was asked whether Proposition 4.6 inherits those prepared-family and phase-admission restrictions or requires a broader standalone formulation. The author's reply was:

> It inherits those restrictions; document the scope precisely.

Accordingly, the publication comparison reads Proposition 4.6 in that inherited context. It does not assert crossings for arbitrary unadmitted top rotations or arbitrary initial histories outside the prepared construction. The maps, stopped intervals and measured phase in the formal conclusion are the ones belonging to the same actual prepared pair.

This is a recorded interpretation of the source's implicit context. Neither the PDF, the formal statement, its hypotheses nor its proof has been changed. A referee who requires an independently quantified general-history formulation should regard that as an additional assertion, rather than infer it from the current wrapper. The original audit finding remains visible in the detailed review as the reason this clarification was needed.

This note resolves the intent question only. Kernel correctness, nonvacuity of the prepared family, discharge of the phase condition in the main theorem's finite shooting construction, and source correspondence of the other named results remain separate verification obligations.
