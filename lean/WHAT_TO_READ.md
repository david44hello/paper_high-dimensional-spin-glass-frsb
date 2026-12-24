# What to read

This folder formalizes in Lean 4, with Lean's mathematical library Mathlib, the following results of version 3 of the paper for the Gaussian Ising spin glass `H_K(σ) = ∑_{i<j} √K_ij g_ij σ_i σ_j` with a symmetric nonnegative stochastic variance matrix `K` and pressure `p_K(β,h) = n⁻¹ E log ∑_σ exp(β H_K(σ) + h ∑_i σ_i)`. Every theorem uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`; the cited results of others taken as given enter as explicit hypotheses of the theorems that use them, listed below. No step of this paper is assumed. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps every numbered theorem, lemma, proposition, and corollary of Sections 1–6 and Appendices A–D of version 3 of the paper to its Lean theorem or says why it is not formalized (remarks and Section 7 discussion items are not counted).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## What is proved

With no hypothesis beyond the statement (21 statements):

- Lemma 2.2 (randomized edge rounding): there exist absolute constants `C > 0` and `b₀ > 0` (the proof constructs `C = 80` and `b₀ = 1/16`, existentially quantified in the statement) such that for every `0 < b ≤ b₀`, every `K` with entries at most `b` is close in every sign quadratic form to a simple `D`-regular graph, `D` the largest even integer `≤ b^{-1/2}` (`SpinGlassHighDim.lemma_2_2`).
- The covariance comparison `|p_B − p_K| ≤ β²/(4n) max_z |zᵀ(B − K)z|` (`sec_2_comparison`), the reduction step `RegularParisiPressure → UniformParisiPressure` (`thm_2_1_reduction`), and the equivalence `ProfilePressure ↔ UniformParisiPressure` (`thm_2_1_profile_pressure_iff`).
- The finite-size facts used in the proof of Theorem 2.1: the temperature derivative `∂_β p_K = (β/n) ∑_{i<j} K_ij (1 − E⟨σ_iσ_j⟩²) ∈ [0, β/2]`, the `1`-Lipschitz bound in `h`, the value `log(2 cosh h)` at `β = 0`, spin-reversal symmetry, and the ground-state squeeze `0 ≤ p_K(β,βh)/β − e_K(h) ≤ (log 2)/β`.
- Lemma A.1 (`lem:rooted`, rooted quotient-tree counting): for every finite polynomial query history term `e` built from constants, coordinatewise sums and products, and multiplications by `W = A ∘ g / √D` and `B = A / D`, the expectation at any vertex `r` of a simple `D`-regular graph (`D ≥ 1`) is uniformly bounded and differs from its `D`-hypercube counterpart by `O(D⁻¹)` (`lemma_A_1_expectation`), and every fixed nonnegative integer absolute moment is integrable and uniformly bounded (`lemma_A_1_moments_bound`).
- Lemma A.3 (`lem:net`, spectral covering nets): for any sequence of symmetric nonnegative stochastic matrices `T_k` on `n_k ≥ 1` sites with `tr(T_k²)/n_k → 0`, the image `T_k([-C, C]^{n_k})` admits deterministic `‖·‖_{2,n_k}`-nets of vanishing mesh and cardinality `exp(o(n_k))`, clipped to any interval `[a, b]` containing the image (`lemma_A_3`).
- Joint satisfiability of the generic `[EA]` input schema `EAPublishedInputsGen` (`sec_A_inputs_schema_satisfiable`).
- Lemma 3.2 (monotonicity under added variance) and the facts of Section 3.1 on the walk mixture `J = ∑_j a_j S^j` (symmetric, nonnegative, stochastic, entries at most `1/D`), together with non-vacuity of `J = ½(S² + S³)` (`sec_1_2_half_mixture`) and existence of a sequence of finite simple regular graphs on nonempty vertex sets with degrees tending to infinity (`sec_3_regular_sequence`).
- Theorem 1.3(a) = Theorem 6.1, display (6.1) (universal zero-field disorder chaos): for every `β > 0`, every `ρ ∈ (−1, 1)` and every `ε > 0` there is `b > 0` such that `|E[⟨σ_xσ_y⟩_{g¹}⟨σ_xσ_y⟩_{g²}]| ≤ ε` for every size `n`, every symmetric nonnegative stochastic `K` with entries at most `b` and every pair `x ≠ y`, where `g² = ρ g¹ + √(1 − ρ²) g'` (`thm_6_1`).
- The finite inequality in display (6.2) of Theorem 6.1 (`thm_6_1_local`, for `c ≥ 0`) and the limit in display (6.2), the local assertion of Theorem 1.3(a) (`thm_6_1_local_limit`).

Given cited results of Aronow and Lopatto passed as explicit theorem hypotheses (16 statements):

- Theorem 1.1 = Theorem 2.1 in full, given `EAPublishedInputs` (item 1 below):
  - `thm_2_1_regular`: uniform Parisi pressure convergence on compact `C ⊆ [0, ∞) × ℝ` over all finite simple `D`-regular graphs with edge variance `1/D` as `D → ∞`;
  - `thm_2_1_uniform`: uniform Parisi pressure convergence on compact `C ⊆ [0, ∞) × ℝ` over all symmetric nonnegative stochastic `K` as `max K ↓ 0`;
  - `thm_2_1_sk_limit`: existence of the SK thermodynamic limit `p_{SK,n}(β, h) → P_SK(β, h)` for all `β ≥ 0` and `h ∈ ℝ`;
  - `thm_2_1_profile_pressure`: the combined `ProfilePressure` interface (SK limit existence and uniform weighted-matrix convergence);
  - `thm_2_1_ground_state_limit`: SK ground-state energy limit and uniform ground-state energy convergence `e_K(h) → e_SK(h)` on compact subsets (in particular compact intervals) `I ⊆ ℝ` as `max K ↓ 0`.
- The pointwise weighted upper bound `thm_2_1_upper`, given `RegularUpperBound` (`[EA]`, Proposition 4.1, item 2 below).
- Lemma A.2 (`lemma_A_2`): transfer of the expected TAP free energy lower bound from the `D`-dimensional hypercube to arbitrary simple `D`-regular graphs with `D → ∞`, uniformly in `G` and `n ≥ 1`, given hypercube polynomial-moment convergence (`[EA]`, Proposition 5.6) and the hypercube TAP lower bound (`[EA]`, Proposition 5.2(a)).
- Lemma A.4 (`lemma_A_4`): uniform convergence of adaptive spatial-field homogenization tests over `r ∈ a 1 + c B [0, b₀]^n` for any continuous `Υ` on `[-1, 1] × [a, a + c b₀]` uniformly Lipschitz in its second argument, given hypercube polynomial-moment convergence (`[EA]`, Proposition 5.6).
- Lemma 3.3 and Corollary 3.6(1)–(2), given `EAPublishedInputs` (Theorem 2.1 is proved internally from `EAPublishedInputs`, so no step of this paper is assumed).
- Lemma 3.1, Theorem 3.4 (spectral collapse `ν_n ⇒ m δ_1 + (1 − m) δ_0`, tested against every continuous function through the matrix functional calculus, and its polynomial form `thm_3_4_poly`) and Corollary 3.6(3), given `EAPublishedInputs` and the differentiability of `β ↦ P_SK(β, h)` (item 3 below).
- Proposition 6.3 (uniform-site regular-graph clause: zero-field temperature chaos for `0 ≤ β₁ ≤ 1`, at a uniform site `o`, for `T = S` and `T = J`), given `EAPublishedInputs` and the high-temperature SK pressure (item 4 below). The separate fixed-site torus clause of Proposition 6.3 is not formalized here.

## What is taken as given (explicit theorem hypotheses, zero custom axioms)

1. `EAPublishedInputs` (in `Defs/Inputs.lean`): bundles the cited results from the publicly available preprint of Aronow and Lopatto, *The Parisi formula for the Edwards–Anderson model in the high-dimensional limit* (`[EA]`, Hexagon `2610.00155v1`), instantiated at the actual Ising spin-glass pressure, TAP functional, planted relative entropy, and scalar transform, with a common auxiliary pressure function `P : ℝ → ℝ → ℝ` (downstream, `P` is identified with `parisiSK` on `(0, ∞) × (0, ∞)`, from which SK limit existence and uniform convergence of the physical pressure extend to all `β ≥ 0` and `h ∈ ℝ` via finite-size bounds):
   - `prop_4_1`: `[EA]`, Proposition 4.1 (regular-graph upper bound `p_G(β, h) ≤ P(β, h) + ε` for all `β ≥ 0, h ∈ ℝ` and large `D`);
   - `lem_7_2`: `[EA]`, Lemma 7.2(a), (c), (d) (vanishing at `0`, joint continuity, and `1/2`-Lipschitzness in `r ≥ 0` of `ψ_m(r)`);
   - `prop_5_2_cor_7_6`: `[EA]`, Proposition 5.2, §5.9, Proposition 5.6, Proposition 5.25, and Corollary 7.6 (existence of the Parisi center law `μ_+` on `[-1, 1]` with `limsup sup_{[0,1]} Γ_{μ_k} ≤ 0` along weakly convergent sequences, and for every `ε > 0` a deterministic-Onsager polynomial recursion `R`, continuous terminal map `θ : ℝ^K → (-1, 1)`, and Gaussian covariance factor `A` with hypercube moment convergence, hypercube TAP lower bound `P(β, h) - ε`, and `W_1`-closeness `≤ ε` to `μ_+`);
   - `thm_6_2`: `[EA]`, Theorem 6.2 & Remark 6.3 (specialized via Lemma 5.4 to deterministic-Onsager polynomial recursions with terminal map `θ`): planted relative entropy `≤ δ` and TAP lower bound `≥ L` imply `liminf p_G ≥ L - 4 β √δ`;
   - `thm_7_5_b`: `[EA]`, Theorem 7.5(b) (uniform adaptive homogenization `[EA, (7.13)]` implies `limsup E 𝒟(m)/n ≤ (1/2) sup_{[0,1]} Γ_μ`).
   Joint satisfiability of the generic parametric schema `EAPublishedInputsGen` is proved in `sec_A_inputs_schema_satisfiable`.
2. `RegularUpperBound` (in `Defs/Inputs.lean`): standalone statement of `[EA]`, Proposition 4.1 for `thm_2_1_upper`.
3. Differentiability of `β ↦ P_SK(β, h)` at the given `β > 0` (Aronow–Lopatto, *Overlap structure of mixed even p-spin models*, arXiv:2609.17442, Lemma B.1). In Lean, `m(β, h)` is defined by `∂_β P_SK(β, h) = (β/2)(1 − m(β, h))`; that this equals `∫ q² dμ_{β,h}` for the Parisi measure is the content of that lemma and is not used in Lean.
4. `P_SK(β, 0) = log 2 + β²/4` for `0 ≤ β ≤ 1`, as stated in Section 1.1 of `[EA]`.

## Where the Lean proofs differ from the printed ones

- Lemma 2.2: an exponential-moment bound and a union bound over pairs of sign vectors replace Bernstein's inequality; the same bilinear bound at the all-ones vector replaces Markov's inequality on the degree defect.
- Lemma A.4: instead of the Gaussian isoperimetric inequality, the Lean proof replaces `A_r` on the high-probability fourth-moment event `𝒢` by the globally `L`-Lipschitz inf-convolution approximation `Ã_r(g) = inf_{g' ∈ 𝒢} (A_r(g') + L ‖g - g'‖₂)`. Because `A_r` is bounded and shares a graph-independent uniform modulus of continuity on `𝒢`, choosing `L` large enough makes `Ã_r` agree with `A_r` on `𝒢` up to an arbitrary prescribed tolerance `η` (it is a Lipschitz approximation with controlled error rather than an exact extension). Finite-dimensional Euclidean Gaussian Lipschitz concentration (`SpinGlassHighDim/External/GaussianConcentration.lean`) applied to `Ã_r` then yields the same `exp(-c n)` tail bound that beats the `exp(o(n))` covering net from Lemma A.3.
- Lemmas 3.1 and 3.3 use a supporting-plane inequality for the log-partition function together with Gaussian integration by parts, giving both chord bounds directly; Lemma 3.3 normalizes the perturbed variance `(1 + C²t²)J + 2tΦ + (2|t|C/D)I` by its row sums instead of padding.
- Corollary 3.6(1)–(2) need only `M_2 − M_3 → 0`; Corollary 3.6(2) holds for every polynomial `p` with `p(1) = 1`, without the printed `f(1) = 1` or nonnegative coefficients.
- Proposition 6.3 holds for every second inverse temperature `β₂` and does not use differentiability at `β₁ = 1`.
- Theorem 6.1, display (6.1): instead of the Hermite expansion, the Lean proof splits each Gaussian bond exactly into averaged signed copies (the second system omitting one sign per bond, with independent Gaussian noise making the correlation exactly `ρ`), expands in Walsh functions of the signs, bounds high-support terms by a geometric survival factor, uses the spin-flip gauge to force a connected cut exploration from `x` to `y` for low supports, and deletes bonds one at a time by antisymmetrizing with a second Gibbs law in place of Hermite derivatives.
- Lemma 3.2 compares `√(K + K')` with the sum of two independent Hamiltonians by Gaussian interpolation (their covariances agree).

## Upstream Apache-2.0 library attribution

`SpinGlassHighDim/External/GaussianConcentration.lean` incorporates the standalone finite-dimensional Euclidean Gaussian concentration module `RSAT/Lemmas/SpinGlass/gaussian_concentration.lean` from `https://github.com/njimaMath/research_public` (revision `f3b34d2071d9cde5262c6672b6ebab132d4a7b43`, licensed under the Apache License, Version 2.0), adapted for Lean `4.35.0` `module` mode (derived via `https://github.com/pmaronow/arbitrary-rsb-palomar`, revision `5162e2d15b440ce46fd322f20eb429468d601948`).

## Not formalized

Corollary 3.7 (synchronization at bounded displacement on tori, which needs the torus symmetries); the fixed-site torus clause of Proposition 6.3; Theorem 1.2(b)–(d) with Proposition 4.1, Corollaries 4.2–4.3, Theorem 5.1, and Lemmas C.1–C.2 (Ruelle probability cascades, Ghirlanda–Guerra identities, and the cavity results cited in Sections 4–5); Theorem 1.3(b) = Theorem 6.4 in full (outside the uniform-site high-temperature clause of Proposition 6.3) and Lemmas D.1–D.2, Proposition D.3, Corollary D.4, Lemma D.5, and Proposition D.6 (two-temperature cavity analysis for `β₁ > 1`).

## How the release was checked

- `scripts/check.sh` (see [README.md](README.md)) builds every proof in Lean 4 (`v4.35.0`), checks the SHA-256 hashes of the frozen statement files (`Defs/Model.lean`, `Defs/Inputs.lean`, `Paper/Statements.lean`), scans all Lean sources for forbidden constructs, and verifies that Lean reports only `propext`, `Classical.choice`, and `Quot.sound` for every declaration in `CLAIM_MAP.tsv`.
- The sibling folder [../comparator](../comparator) runs `lake comparator`, which checks in a sandbox that the library proves every theorem of `Challenge.lean` with the exact stated type and permitted axioms, in both standard mode (bundled `nanoda`) and with standalone `nanoda 0.4.32` (an independent Rust kernel checker for Lean exports).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
