# Frozen manuscript

The authoritative comparison object is the supplied 92-page PDF of *Nonuniqueness of the 2D Euler Evolutions with L¹ ∩ Lᵖ Vorticity*, Thomas Y. Hou, Xiang Qin, Peicong Song and Wenhan Zhang, arXiv:2610.40553v1, dated 29 October 2026.

- [Versioned manuscript landing page](https://arxiv.org/abs/2610.40553v1).
- [Versioned PDF download](https://arxiv.org/pdf/2610.40553v1).
- Required SHA-256: `cd8b2f88c5a4be282cc967b8aea80a217043018fedc9aaaf56918a551def52f2`.

The PDF and its full text are not bundled in this source export. No redistribution license for the manuscript is inferred from the software licenses. Reviewers can use their supplied copy or the versioned download; they must check its hash before claiming byte-identical source correspondence.

```sh
curl --fail --location https://arxiv.org/pdf/2610.40553v1 --output manuscript-v1.pdf
shasum -a 256 manuscript-v1.pdf
```

If the hash differs, stop and obtain the supplied frozen PDF. Do not silently substitute a revised manuscript. The numerical page references throughout these guides refer to the supplied PDF's 1-based page numbers, which match its printed page numbers.

The source uses the conventional factor `1/(2π)` in the background on page 2, then specifies the unnormalised kernel `K(x)=x⊥/|x|²` in equation (1.1) on page 3. Its physical curl is therefore `2πω`. The formal theorem follows the latter convention.

For the new source-scope finding, the original PDF pages 38 and 39 were rendered and visually read during publication review. Page 38's Proposition 4.6 states its crossing consequence in terms of quiet-box persistence. Page 39's Proposition 5.1 separately imposes the measured relative phase interval for signed growth. The Lean continuation wrapper retains explicit phase-admission conditions. The author [confirmed that Proposition 4.6 inherits the prepared-family and measured-phase restrictions](../reports/AUTHOR_SCOPE_CLARIFICATION.md). This source context is explicit in the correspondence report; the PDF itself was not changed.
