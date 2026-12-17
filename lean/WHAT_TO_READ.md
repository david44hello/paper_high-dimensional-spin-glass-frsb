# What to read

This folder formalizes in Lean 4, with Lean's mathematical library Mathlib, the following results of the paper for the Gaussian Ising spin glass `H_K(σ) = ∑_{i<j} √K_ij g_ij σ_i σ_j` with a symmetric nonnegative stochastic variance matrix `K` and pressure `p_K(β,h) = n⁻¹ E log ∑_σ exp(β H_K(σ) + h ∑_i σ_i)`. Every theorem uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`; the results taken as given enter as explicit hypotheses of the theorems that use them, listed below. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps every claim of the paper to its theorem, or says why it is not formalized.

## What is proved

With no hypothesis beyond the statement:

- Lemma 2.2 (randomized edge rounding): for every small `b`, every `K` with entries at most `b` is close in every sign quadratic form to a simple `D`-regular graph, `D` the largest even integer `≤ b^{-1/2}`, with the absolute constant `C = 80` (`SpinGlassHighDim.lemma_2_2`).
- The covariance comparison `|p_B − p_K| ≤ β²/(4n) max_z |zᵀ(B − K)z|` (`sec_2_comparison`), and the reduction step of Theorem 2.1: the regular-graph pressure limit implies the weighted one, uniformly on compact parameter sets (`thm_2_1_reduction`).
- The finite-size facts used in the proof of Theorem 2.1: the temperature derivative `∂_β p_K = (β/n) ∑_{i<j} K_ij (1 − E⟨σ_iσ_j⟩²) ∈ [0, β/2]`, the `1`-Lipschitz bound in `h`, the value `log(2 cosh h)` at `β = 0`, spin-reversal symmetry, and the ground-state squeeze `0 ≤ p_K(β,βh)/β − e_K(h) ≤ (log 2)/β`.
- Lemma 3.2 (monotonicity under added variance) and the facts of Section 3.1 on the walk mixture `J = ∑_j a_j S^j` (symmetric, nonnegative, stochastic, entries at most `1/D`).
- Theorem 6.1, display (6.1) (universal zero-field disorder chaos, Theorem 1.3(a)): for every `β > 0`, every `ρ ∈ (−1, 1)` and every `ε > 0` there is `b > 0` such that `|E[⟨σ_xσ_y⟩_{g¹}⟨σ_xσ_y⟩_{g²}]| ≤ ε` for every size `n`, every symmetric nonnegative stochastic `K` with entries at most `b` and every pair `x ≠ y`, where `g² = ρ g¹ + √(1 − ρ²) g'` (`thm_6_1`).
- The finite inequality in display (6.2) of Theorem 6.1: `E⟨((T q¹²)_x)²⟩ ≤ b_T + c` whenever every two-point cross-disorder correlation is at most `c` in absolute value.
- The limit in display (6.2), the local assertion of Theorem 1.3(a): for every `β > 0`, `ρ ∈ (−1, 1)` and `ε > 0` there is `b > 0` with `E⟨((T q¹²)_x)²⟩ ≤ ε` at every site, for every size, every `K` as above and every nonnegative stochastic `T`, both with entries at most `b` (`thm_6_1_local_limit`); in particular for `K = S` or `K = J` and `T = S` or `T = J` on simple `D`-regular graphs as `D → ∞`.

Given a result stated in the paper or in the literature:

- The weighted upper bound of Theorem 2.1, `p_K(β,h) ≤ P_SK(β,h) + ε` for all `K` with small entries (`thm_2_1_upper`), given the regular-graph upper bound of Aronow–Lopatto (item 2 below).
- Lemma 3.3 and Corollary 3.6(1)–(2), given Theorem 2.1 (item 1).
- Lemma 3.1, Theorem 3.4 (spectral collapse `ν_n ⇒ m δ_1 + (1 − m) δ_0`, tested against every continuous function through the matrix functional calculus, and its polynomial form) and Corollary 3.6(3), given Theorem 2.1 and the differentiability of `β ↦ P_SK(β,h)` (item 3).
- Proposition 6.3 (zero-field temperature chaos for `0 ≤ β₁ ≤ 1`, at a uniform site, for `T = S` and `T = J`), given Theorem 2.1 and the high-temperature SK pressure (item 4).

Throughout Section 3, `D`-regular graphs come in sequences with `D → ∞`, on nonempty vertex sets; such sequences exist (`sec_3_regular_sequence`), and the mixture `J = ½(S² + S³)` is admissible (`sec_1_2_half_mixture`).

## What is taken as given

1. `UniformParisiPressure` (in `Defs/Inputs.lean`): the first assertion of Theorem 2.1 of the paper itself, that `sup |p_K − P_SK| → 0` as the largest entry of `K` tends to `0`, uniformly on compact sets of `(β, h)` with `β ≥ 0`. Section 3 of the paper uses Theorem 2.1 as a black box, and so do these theorems. The lower bound in Theorem 2.1 rests on Lemmas 2.3–2.6 and on Theorems 6.2 and 7.5(b), Proposition 5.2(b) and Corollary 7.6 of Aronow–Lopatto, *The Parisi formula for the Edwards–Anderson model in the high-dimensional limit* (hexagon:2610.00155v1); it is not formalized here (the matching upper bound is item 2). `P_SK(β,h)` is the limit of the SK pressures (the Parisi formula).
2. `RegularUpperBound` (in `Defs/Inputs.lean`): Proposition 4.1 of the same Aronow–Lopatto paper, `limsup_{D → ∞} sup_G p_G(β,h) ≤ P_SK(β,h)` over all finite simple `D`-regular graphs with variance `1/D` per edge, for every `β ≥ 0` and `h`.
3. Differentiability of `β ↦ P_SK(β,h)` at the given `β > 0` (Aronow–Lopatto, *Overlap structure of mixed even p-spin models*, arXiv:2609.17442, Lemma B.1). In Lean, `m(β,h)` is defined by `∂_β P_SK(β,h) = (β/2)(1 − m(β,h))`; that this equals `∫ q² dμ_{β,h}` for the Parisi measure is the content of that lemma and is not used in Lean.
4. `P_SK(β,0) = log 2 + β²/4` for `0 ≤ β ≤ 1`, as stated in Section 1.1 of the Aronow–Lopatto Edwards–Anderson paper.

## Where the Lean proofs differ from the printed ones

- Lemma 2.2: an exponential-moment bound and a union bound over pairs of sign vectors replace Bernstein's inequality; the same bilinear bound at the all-ones vector replaces Markov's inequality on the degree defect.
- Lemmas 3.1 and 3.3 use a supporting-plane inequality for the log-partition function together with Gaussian integration by parts, giving both chord bounds directly; Lemma 3.3 normalizes the perturbed variance `(1 + C²t²)J + 2tΦ + (2|t|C/D)I` by its row sums instead of padding.
- Corollary 3.6(1)–(2) need only `M_2 − M_3 → 0`; Corollary 3.6(2) holds for every polynomial `p` with `p(1) = 1`, without the printed `f(1) = 1` or nonnegative coefficients.
- Proposition 6.3 holds for every second inverse temperature `β₂` and does not use differentiability at `β₁ = 1`.
- Theorem 6.1, display (6.1): instead of the Hermite expansion, the Lean proof splits each Gaussian bond exactly into averaged signed copies (the second system omitting one sign per bond, with independent Gaussian noise making the correlation exactly `ρ`), expands in Walsh functions of the signs, bounds high-support terms by a geometric survival factor, uses the spin-flip gauge to force a connected cut exploration from `x` to `y` for low supports, and deletes bonds one at a time by antisymmetrizing with a second Gibbs law in place of Hermite derivatives. The resulting bound depends only on `β`, `ρ`, the cutoff and `b`, never on the size.
- Lemma 3.2 compares `√(K + K')` with the sum of two independent Hamiltonians by Gaussian interpolation (their covariances agree).

## Not formalized

Theorem 2.1 itself (its lower bound, above); Lemmas 2.3–2.6; Corollary 3.7 (synchronization at bounded displacement on tori, which needs the torus symmetries); Theorem 1.2(b)–(d) with Proposition 4.1, Corollaries 4.2–4.3, Theorem 5.1 and Lemmas 5.2–5.3 (Ruelle probability cascades, Ghirlanda–Guerra identities and the cavity results cited there are not in Lean's library); Theorem 6.10 and Lemmas 6.4–6.8, Propositions 6.6 and 6.9, Corollary 6.7 (two-temperature cavity analysis).

## How the release was checked

`scripts/check.sh` (see [README.md](README.md)) builds every proof, checks the hashes of the frozen statement files, scans the sources and compares the axioms Lean reports for every theorem in `CLAIM_MAP.tsv` with [AUDIT.md](AUDIT.md). The folder [../comparator](../comparator) runs `lake comparator`, which checks in a sandbox that the library proves exactly the statements of `Challenge.lean` using only the standard axioms, in standard mode and in `--paranoid` mode (which also checks the export with further kernels).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
