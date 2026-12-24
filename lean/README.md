<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized results of the paper are proved, given cited theorems from the literature (listed below; passed as explicit theorem hypotheses, with no custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_high-dimensional-spin-glass-frsb/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 3 of the paper.

# Lean proofs: Parisi pressure transfer, spectral collapse, and disorder chaos for high-dimensional spin glasses

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_high-dimensional-spin-glass-frsb).

Lean 4 source: https://github.com/david44hello/paper_high-dimensional-spin-glass-frsb/tree/main/lean (checked with lake comparator and nanoda 0.4.32).

21 of 37 checked statements are proved unconditionally, and 16 are proved given cited results of Aronow and Lopatto passed as explicit theorem hypotheses (not custom Lean axioms). No step of this paper is assumed. (This formalization expands the earlier `v2` Lean snapshot referenced in the frozen `v3` manuscript footnote by adding Theorem 1.1 = Theorem 2.1 and Appendix A.)

Specifically:

- **Proved unconditionally (21 statements):** Lemma 2.2 (randomized edge rounding to a simple `D`-regular graph), the covariance comparison, the reduction of Theorem 2.1 from regular graphs to weighted matrices, the finite-size pressure and ground-state facts used in the proof of Theorem 2.1, the equivalence between `ProfilePressure` and `UniformParisiPressure`, Lemma A.1 (rooted quotient-tree expectation comparison to the `D`-hypercube and uniform nonnegative-integer moment bounds), Lemma A.3 (spectral covering nets of cardinality `exp(o(n))`), joint satisfiability of the generic `[EA]` input schema, Section 3.1 kernel facts and non-vacuity witnesses, Lemma 3.2, and Theorem 1.3(a) = Theorem 6.1 (display (6.1) universal zero-field disorder chaos and display (6.2) finite bound and local cross-disorder overlap limit).
- **Proved given cited results of Aronow and Lopatto (16 statements):**
  - Theorem 1.1 = Theorem 2.1 (uniform weighted-matrix Parisi formula, regular-graph Parisi formula, SK thermodynamic limit existence, the `ProfilePressure` interface, and uniform ground-state energy convergence), Lemma 3.3, and Corollary 3.6(1)–(2), given the cited results of Aronow and Lopatto (`[EA]`, Hexagon `2610.00155v1`: Proposition 4.1, Proposition 5.2 / §5.9 / Proposition 5.6 / Proposition 5.25, Theorem 6.2 & Remark 6.3 via Lemma 5.4, Lemma 7.2, Theorem 7.5(b), and Corollary 7.6), bundled in `EAPublishedInputs`.
  - The pointwise weighted upper bound of Theorem 2.1 (`thm_2_1_upper`), given Proposition 4.1 of `[EA]`.
  - Lemma A.2 (TAP energy transfer from the `D`-hypercube to arbitrary simple `D`-regular graphs), given hypercube state evolution and the hypercube TAP lower bound (`[EA]`, Propositions 5.2(a) and 5.6); and Lemma A.4 (uniform adaptive spatial-field tests), given hypercube state evolution (`[EA]`, Proposition 5.6).
  - Lemma 3.1, Theorem 3.4 (spectral collapse `ν_n ⇒ m δ_1 + (1 - m) δ_0` and its polynomial consequence), and Corollary 3.6(3), given `EAPublishedInputs` and the differentiability of `β ↦ P_SK(β, h)` (`[AL26]`, Lemma B.1, where Lean defines `m(β, h)` by `∂_β P_SK = (β/2)(1 - m)`).
  - Proposition 6.3 (uniform-site regular-graph zero-field high-temperature chaos for `0 ≤ β₁ ≤ 1`), given `EAPublishedInputs` and the high-temperature SK pressure `P_SK(β, 0) = log 2 + β²/4` on `[0, 1]` (`[EA]`, Section 1.1).
- **Not formalized in Lean:** Corollary 3.7 (torus synchronization at bounded displacement), the fixed-site torus clause of Proposition 6.3, Theorem 1.2(b)–(d) together with Sections 4–5 and Appendices B–C (Proposition 4.1, Corollaries 4.2–4.3, Theorem 5.1, Lemmas C.1–C.2), and Theorem 1.3(b) = Theorem 6.4 in full (outside the uniform-site high-temperature clause of Proposition 6.3) together with Appendix D.

What is proved, what is taken as explicit cited hypotheses, upstream Apache-2.0 attribution, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, checks the hashes of the frozen statement files, scans the sources, builds every proof, and checks that every declaration in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) depends only on Lean's three standard axioms. It ends with:

       Audited 37 distinct declarations across 37 mapped rows (8 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
