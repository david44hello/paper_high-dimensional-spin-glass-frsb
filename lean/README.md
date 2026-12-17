# Lean proofs: Parisi pressure transfer and spectral collapse for high-dimensional spin glasses

This folder proves in Lean 4, with Lean's mathematical library, the following results of the paper for Gaussian Ising spin glasses with a symmetric nonnegative stochastic variance matrix. Lemma 2.2 (rounding to a simple regular graph), the pressure comparison, the reduction of Theorem 2.1 to regular graphs and its finite-size facts, Lemma 3.2, the universal zero-field disorder chaos of Theorem 6.1, display (6.1) (Theorem 1.3(a): uniformly in the size and in the variance matrix as its largest entry tends to 0, at every correlation in (−1, 1)), and its display (6.2), the vanishing of local cross-disorder overlaps, are proved outright. The weighted upper bound of Theorem 2.1 is proved given the regular-graph upper bound of Aronow–Lopatto. The unperturbed synchronization chain of Section 3 (Lemmas 3.1 and 3.3, the spectral collapse Theorem 3.4, Corollary 3.6) and Proposition 6.3 are proved given Theorem 2.1, with the differentiability of the SK limit in the temperature (for Lemma 3.1, Theorem 3.4 and Corollary 3.6(3)) or the high-temperature SK pressure (for Proposition 6.3). Every theorem uses only Lean's three standard axioms. Theorem 2.1 itself and the results of Sections 4 and 5 and Theorem 6.10 are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 25 distinct declarations across 25 mapped rows (9 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
