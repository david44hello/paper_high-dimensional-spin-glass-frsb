-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Model
public import SpinGlassHighDim.Defs.Inputs
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import SpinGlassHighDim.Proofs.PressureBasics
public import SpinGlassHighDim.Proofs.KernelFacts
public import SpinGlassHighDim.Proofs.PressureTransfer
public import SpinGlassHighDim.Proofs.Temperature
public import SpinGlassHighDim.Proofs.Direction
public import SpinGlassHighDim.Proofs.SpectralLimit
public import SpinGlassHighDim.Proofs.GaussPressure
public import SpinGlassHighDim.Proofs.Synchronization
public import SpinGlassHighDim.Proofs.HighTemperature
public import SpinGlassHighDim.Proofs.Rounding
public import SpinGlassHighDim.Proofs.DisorderChaos
public import SpinGlassHighDim.Proofs.LocalLimit
public import SpinGlassHighDim.Proofs.InputsWitness
public import SpinGlassHighDim.Proofs.CoveringNet
public import SpinGlassHighDim.Proofs.RootedTrees
public import SpinGlassHighDim.Proofs.TapTransfer
public import SpinGlassHighDim.Proofs.UniformTests
public import SpinGlassHighDim.Proofs.RegularLower

/-!
# The paper's claims

One theorem per formalized claim, named by the paper's public v3 numbering. Theorem 2.1
(= Theorem 1.1) and the Section 3 / Section 6.2 theorems derived from it stand exclusively on
cited results of others: Aronow–Lopatto `[EA]` (`EAPublishedInputs`, Hexagon `2610.00155v1`),
and where `m(β,h)` or the high-temperature SK pressure appears, the cited differentiability or
high-temperature SK value of Aronow–Lopatto (`[AL26]` / `[EA]`). No step of this paper is assumed.
-/

@[expose] public section

namespace SpinGlassHighDim

open MeasureTheory Filter Topology

/-! ## Section 2: the Parisi pressure for arbitrary interaction geometry -/

/-- Lemma 2.2: there exist absolute constants `C > 0` and `b₀ > 0` such that for every `b` with
`0 < b ≤ b₀`, every `n : ℕ`, and every symmetric nonnegative stochastic `K` on `Fin n` with all
entries `≤ b`, taking `D = 2 ⌊b^{-1/2} / 2⌋₊`, there exists a simple `D`-regular graph `G` on
`Fin n` (with decidable adjacency) such that every sign vector `z : Fin n → Bool` satisfies
`|z^T (B - K) z| / n ≤ C (D^{-1/2} + b)`. -/
theorem lemma_2_2 : ∃ C : ℝ, 0 < C ∧ ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), IsStochSymm K → (∀ i j, K i j ≤ b) →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsRegularOfDegree (2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊) ∧
        ∀ z : Fin n → Bool,
          |signForm (walkMatrix G (2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊) - K) z| / n ≤
            C * (((2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + b) :=
  lemma_2_2_proof

/-- Section 2, the covariance comparison after Lemma 2.2: for `n > 0`, symmetric nonnegative
stochastic `B` and `K` on `Fin n`, and any `β, h : ℝ`,
`|p_B(β,h) - p_K(β,h)| ≤ β²/(4n) max_z |z^T (B - K) z|`. -/
theorem sec_2_comparison {n : ℕ} (hn : 0 < n) (B K : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsStochSymm B) (hK : IsStochSymm K) (β h : ℝ) :
    |pressure B β h - pressure K β h| ≤
      β ^ 2 / (4 * n) * Finset.univ.sup' Finset.univ_nonempty
        (fun z : Fin n → Bool => |signForm (B - K) z|) :=
  sec_2_comparison_proof hn B K hB hK β h

/-- Theorem 2.1, reduction step: `RegularParisiPressure` implies `UniformParisiPressure`
(via Lemma 2.2 and the covariance comparison). -/
theorem thm_2_1_reduction : RegularParisiPressure → UniformParisiPressure :=
  thm_2_1_reduction_of lemma_2_2 sec_2_comparison

/-- Theorem 2.1, upper bound for weighted interactions: given `hUB : RegularUpperBound`
(Aronow–Lopatto `[EA]`, Proposition 4.1), for every `β ≥ 0`, `h : ℝ`, and `ε > 0`, there exists
`b > 0` such that for all `n ≥ 1` and symmetric nonnegative stochastic `K` on `Fin n` with entries
`≤ b`, `p_K(β,h) ≤ P_SK(β,h) + ε`. -/
theorem thm_2_1_upper (hUB : RegularUpperBound) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsStochSymm K →
      (∀ i j, K i j ≤ b) → pressure K β h ≤ parisiSK β h + ε :=
  thm_2_1_upper_of lemma_2_2 sec_2_comparison hUB hβ h hε

/-- Proof of Theorem 2.1: for `n > 0`, symmetric nonnegative stochastic `K` on `Fin n`, and any
`β, h : ℝ`, Gaussian integration by parts gives
`∂_β p_K = (β/n) ∑_{i<j} K_ij (1 - E⟨σ_i σ_j⟩²)`. -/
theorem thm_2_1_beta_deriv {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : IsStochSymm K) (β h : ℝ) :
    HasDerivAt (fun b => pressure K b h)
      (β / n * ∑ p : Pairs n, K p.1.1 p.1.2 *
        (1 - ∫ g, gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n)))) β :=
  thm_2_1_beta_deriv_proof hn K hK β h

/-- Proof of Theorem 2.1: for `n > 0`, symmetric nonnegative stochastic `K` on `Fin n`, `β ≥ 0`,
and any `h : ℝ`, the temperature-derivative expression lies in `[0, β/2]`. -/
theorem thm_2_1_beta_deriv_bounds {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : IsStochSymm K) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) :
    0 ≤ β / n * ∑ p : Pairs n, K p.1.1 p.1.2 *
        (1 - ∫ g, gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n))) ∧
      β / n * ∑ p : Pairs n, K p.1.1 p.1.2 *
        (1 - ∫ g, gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n))) ≤
        β / 2 :=
  thm_2_1_beta_deriv_bounds_proof hn K hK hβ h

/-- Proof of Theorem 2.1 (finite-size step): for `n > 0`, any `K` on `Fin n`, and any `β, h, h' : ℝ`,
`h ↦ p_K(β,h)` is `1`-Lipschitz (the paper's `|∂_h p_K| ≤ 1`). -/
theorem thm_2_1_field_lipschitz {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    (β h h' : ℝ) :
    |pressure K β h - pressure K β h'| ≤ |h - h'| :=
  thm_2_1_field_lipschitz_proof hn K β h h'

/-- Proof of Theorem 2.1: for `n > 0`, any `K` on `Fin n`, and any `h : ℝ`, at `β = 0` the
pressure is `log (2 cosh h)`. -/
theorem thm_2_1_beta_zero {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    pressure K 0 h = Real.log (2 * Real.cosh h) :=
  thm_2_1_beta_zero_proof hn K h

/-- Proof of Theorem 2.1: global spin reversal, `p_K(β,-h) = p_K(β,h)` for every `n`, `K`, and
`β, h : ℝ`. -/
theorem thm_2_1_field_reversal {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) :
    pressure K β (-h) = pressure K β h :=
  thm_2_1_field_reversal_proof K β h

/-- Proof of Theorem 2.1 (finite-size squeeze): for `n > 0`, any `K` on `Fin n`, `β > 0`, and
any `h : ℝ`, `0 ≤ p_K(β,βh)/β - e_K(h) ≤ (log 2)/β`, with `e_K(h)` the mean maximum per site. -/
theorem thm_2_1_ground_state {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    0 ≤ pressure K β (β * h) / β - groundEnergy K h ∧
      pressure K β (β * h) / β - groundEnergy K h ≤ Real.log 2 / β :=
  thm_2_1_ground_state_proof hn K hβ h

/-- Theorem 2.1 (= Theorem 1.1), regular-graph case: given `hEA : EAPublishedInputs` (the cited
`[EA]` inputs), `RegularParisiPressure` holds — on every compact `C ⊆ [0,∞) × ℝ` the pressure of
every finite simple `D`-regular graph on `n ≥ 1` sites with variance `1/D` per edge converges
uniformly to `parisiSK` as `D → ∞`. -/
theorem thm_2_1_regular (hEA : EAPublishedInputs) : RegularParisiPressure :=
  thm_2_1_regular_proof hEA

/-- Theorem 2.1 (= Theorem 1.1), general weighted-matrix case: given `hEA : EAPublishedInputs`,
`UniformParisiPressure` holds — on every compact `C ⊆ [0,∞) × ℝ` the pressure `p_K(β,h)`
converges uniformly to `parisiSK` as `max_{i,j} K_{ij} ↓ 0` over all `n ≥ 1` and symmetric
nonnegative stochastic `K` on `Fin n`. -/
theorem thm_2_1_uniform (hEA : EAPublishedInputs) : UniformParisiPressure :=
  thm_2_1_uniform_proof hEA

/-- Theorem 2.1 (= Theorem 1.1), SK thermodynamic limit existence: given `hEA : EAPublishedInputs`,
for every `β ≥ 0` and `h : ℝ`, `pressure (skMatrix (n + 1)) β h → parisiSK β h`. -/
theorem thm_2_1_sk_limit (hEA : EAPublishedInputs) (β h : ℝ) (hβ : 0 ≤ β) :
    Tendsto (fun n : ℕ => pressure (skMatrix (n + 1)) β h) atTop (𝓝 (parisiSK β h)) :=
  thm_2_1_sk_limit_proof hEA β h hβ

/-- Theorem 2.1 (= Theorem 1.1), `ProfilePressure` interface: given `hEA : EAPublishedInputs`,
`ProfilePressure` holds (SK thermodynamic limit existence and uniform weighted-matrix convergence
to a common limit function on compact subsets of `[0,∞) × ℝ`). -/
theorem thm_2_1_profile_pressure (hEA : EAPublishedInputs) : ProfilePressure :=
  thm_2_1_profile_pressure_proof hEA

/-- Unconditional equivalence between `ProfilePressure` and `UniformParisiPressure`. -/
theorem thm_2_1_profile_pressure_iff : ProfilePressure ↔ UniformParisiPressure :=
  profilePressure_iff_uniformParisiPressure

/-- Theorem 2.1 (= Theorem 1.1), ground-state energy limit: given `hEA : EAPublishedInputs`,
`groundEnergy (skMatrix (n + 1)) h → groundEnergySK h` for every `h : ℝ`, and for every compact
`I ⊆ ℝ` and `ε > 0` there is `b > 0` such that `|groundEnergy K h - groundEnergySK h| ≤ ε` for
all `n ≥ 1`, all symmetric nonnegative stochastic `K` on `Fin n` with entries `≤ b`, and all
`h ∈ I`. -/
theorem thm_2_1_ground_state_limit (hEA : EAPublishedInputs) :
    (∀ h : ℝ, Tendsto (fun n : ℕ => groundEnergy (skMatrix (n + 1)) h) atTop (𝓝 (groundEnergySK h))) ∧
    ∀ I : Set ℝ, IsCompact I → ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧
      ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsStochSymm K →
        (∀ i j, K i j ≤ b) → ∀ h ∈ I, |groundEnergy K h - groundEnergySK h| ≤ ε :=
  thm_2_1_ground_state_limit_proof hEA

/-! ## Appendix A: technical lemmas for Theorem 2.1 -/

/-- Lemma A.1 (`lem:rooted`, expectation comparison): for every polynomial history term `e`,
there exists `C ≥ 0` such that for all `D ≥ 1`, `n : ℕ`, simple `D`-regular graphs `G` on `Fin n`,
and roots `r : Fin n`, the expectation of `e.eval G D g r` is bounded in magnitude by `C` and
differs from its `D`-hypercube counterpart at vertex `0` by at most `C / D`. -/
theorem lemma_A_1_expectation (e : HistTerm) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ D → G.IsRegularOfDegree D → ∀ r : Fin n,
        |∫ g, e.eval G D g r ∂(stdGaussian (Pairs n))| ≤ C ∧
        |∫ g, e.eval G D g r ∂(stdGaussian (Pairs n)) -
          ∫ g, e.eval (hypercubeGraph D) D g ⟨0, Nat.pow_pos Nat.zero_lt_two⟩
            ∂(stdGaussian (Pairs (2 ^ D)))| ≤ C / (D : ℝ) :=
  lemma_A_1_diff e

/-- Lemma A.1 (`lem:rooted`, uniform absolute moments): for every polynomial history term `e`
and nonnegative integer order `p : ℕ`, there exists `M ≥ 0` such that for all `D ≥ 1`, `n : ℕ`,
simple `D`-regular graphs `G` on `Fin n`, and roots `r : Fin n`, `|e.eval G D g r|^p` is
integrable and has expectation at most `M`. -/
theorem lemma_A_1_moments_bound (e : HistTerm) (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ D → G.IsRegularOfDegree D → ∀ r : Fin n,
        Integrable (fun g => |e.eval G D g r| ^ p) (stdGaussian (Pairs n)) ∧
        ∫ g, |e.eval G D g r| ^ p ∂(stdGaussian (Pairs n)) ≤ M :=
  lemma_A_1_moments e p

/-- Lemma A.2 (`lem:tap`): given a polynomial recursion `R`, a continuous terminal map
`θ : (Fin R.K → ℝ) → (-1, 1)`, a covariance factor `A`, hypercube polynomial-moment convergence
`hSE` to `A z` (`[EA]`, Proposition 5.6), and the hypercube TAP lower bound `hQ` at level `L - ε`
for parameters `β, h, ε, L : ℝ` (`[EA]`, Proposition 5.2(a)), the same expected TAP lower bound
transfers uniformly to all simple `D`-regular graphs on `n ≥ 1` sites once `D ≥ D₀`. -/
theorem lemma_A_2
    (R : PolyRecursion) (θ : (Fin R.K → ℝ) → ℝ) (A : Matrix (Fin R.K) (Fin R.K) ℝ)
    (hθ_cont : Continuous θ) (hθ_range : ∀ x, θ x ∈ Set.Ioo (-1 : ℝ) 1)
    (hSE : ∀ P : MvPolynomial (Fin R.K) ℝ,
      Tendsto (fun D : ℕ =>
        ∫ g, MvPolynomial.eval
            (R.eval (hypercubeGraph D) D g ⟨0, Nat.pow_pos Nat.zero_lt_two⟩) P
          ∂(stdGaussian (Pairs (2 ^ D))))
        atTop (𝓝 (∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K)))))
    {β h ε L : ℝ}
    (hQ : ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop,
      L - ε - η ≤ ((2 ^ D : ℕ) : ℝ)⁻¹ *
        ∫ g, tapEnergy (hypercubeGraph D) D β h g
          (fun i => θ (R.eval (hypercubeGraph D) D g i))
          ∂(stdGaussian (Pairs (2 ^ D)))) :
    ∀ η : ℝ, 0 < η → ∃ D₀ : ℕ,
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        D₀ ≤ D → 1 ≤ n → G.IsRegularOfDegree D →
        L - ε - η ≤ (n : ℝ)⁻¹ *
          ∫ g, tapEnergy G D β h g (fun i => θ (R.eval G D g i))
            ∂(stdGaussian (Pairs n)) :=
  lemma_A_2_proof R θ A hθ_cont hθ_range hSE hQ

/-- Lemma A.3 (`lem:net`): for any sequence of sizes `n k ≥ 1` and symmetric nonnegative
stochastic matrices `T k` on `Fin (n k)` with `tr((T k)²) / n k → 0`, and any `C ≥ 0` and
`a ≤ b`, for every real mesh `ε > 0` and rate `c > 0`, eventually there exists a finite set
`net ⊆ [a, b]^{n k}` of cardinality `≤ exp(c n k)` that `ε`-covers in `‖·‖_{2, n k}` every
image `(T k) v` lying in `[a, b]^{n k}` with `‖v‖_∞ ≤ C`. -/
theorem lemma_A_3 (n : ℕ → ℕ) (hn : ∀ k, 1 ≤ n k)
    (T : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ) (hT : ∀ k, IsStochSymm (T k))
    (htr : Tendsto (fun k => ((T k) * (T k)).trace / (n k : ℝ)) atTop (𝓝 0))
    {C a b : ℝ} (hC : 0 ≤ C) (hab : a ≤ b) :
    ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, 0 < c → ∀ᶠ k in atTop,
      ∃ net : Finset (Fin (n k) → ℝ),
        (∀ w ∈ net, ∀ i, w i ∈ Set.Icc a b) ∧
        (net.card : ℝ) ≤ Real.exp (c * (n k : ℝ)) ∧
        ∀ v : Fin (n k) → ℝ, (∀ i, |v i| ≤ C) → (∀ i, (T k).mulVec v i ∈ Set.Icc a b) →
          ∃ w ∈ net, norm2n (fun i => (T k).mulVec v i - w i) ≤ ε :=
  lemma_A_3_proof n hn T hT htr hC hab

/-- Lemma A.4 (`lem:uniform`): given a polynomial recursion `R`, a continuous terminal map
`θ : (Fin R.K → ℝ) → (-1, 1)`, a covariance factor `A`, hypercube polynomial-moment convergence
`hSE` to `A z` (`[EA]`, Proposition 5.6), parameters `a, c, b₀, LΥ ≥ 0`, and a function `Υ`
continuous on `[-1, 1] × [a, a + c b₀]` and uniformly `LΥ`-Lipschitz in its second argument on
that domain, for every `ε > 0` there exists `D₀` such that for all `D ≥ D₀`, `n ≥ 1`, and simple
`D`-regular graphs `G` on `Fin n`, `E sup_{r ∈ a 1 + c B [0, b₀]^n} |functionalA R θ A Υ G D r g| ≤ ε`. -/
theorem lemma_A_4
    (R : PolyRecursion) (θ : (Fin R.K → ℝ) → ℝ) (A : Matrix (Fin R.K) (Fin R.K) ℝ)
    (hθ_cont : Continuous θ) (hθ_range : ∀ x, θ x ∈ Set.Ioo (-1 : ℝ) 1)
    (hSE : ∀ P : MvPolynomial (Fin R.K) ℝ,
      Tendsto (fun D : ℕ =>
        ∫ g, MvPolynomial.eval
            (R.eval (hypercubeGraph D) D g ⟨0, Nat.pow_pos Nat.zero_lt_two⟩) P
          ∂(stdGaussian (Pairs (2 ^ D))))
        atTop (𝓝 (∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K)))))
    (Υ : ℝ → ℝ → ℝ) {a c b₀ LΥ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb₀ : 0 ≤ b₀) (hLΥ : 0 ≤ LΥ)
    (hΥ_cont : ContinuousOn (fun p : ℝ × ℝ => Υ p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a (a + c * b₀)))
    (hΥ_lip : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ r₁ ∈ Set.Icc a (a + c * b₀),
      ∀ r₂ ∈ Set.Icc a (a + c * b₀), |Υ s r₁ - Υ s r₂| ≤ LΥ * |r₁ - r₂|) :
    ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ,
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        D₀ ≤ D → 1 ≤ n → G.IsRegularOfDegree D →
        ∫ g, sSup {v : ℝ | ∃ y : Fin n → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) b₀) ∧
          v = |functionalA R θ A Υ G D
            (fun i => a + c * ∑ j, walkMatrix G D i j * y j) g|}
          ∂(stdGaussian (Pairs n)) ≤ ε :=
  lemma_A_4_proof R θ A hθ_cont hθ_range hSE Υ ha hc hb₀ hLΥ hΥ_cont hΥ_lip

/-! ## Section 3: unperturbed local overlap synchronization -/

/-- Section 3.1: on a simple `D`-regular graph `G` on `Fin n` with `D > 0` and any admissible
walk weights `w`, the walk mixture `J = ∑_j a_j S^j` is symmetric, nonnegative and stochastic,
with every entry (diagonal included) at most `1/D`. -/
theorem sec_3_1_kernel {n D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree D) (hD : 0 < D) (w : WalkWeights) :
    IsStochSymm (walkMixture w (walkMatrix G D)) ∧
      ∀ x y, walkMixture w (walkMatrix G D) x y ≤ (D : ℝ)⁻¹ :=
  sec_3_1_kernel_proof G hreg hD w

/-- Lemma 3.1 (temperature derivative): given `hEA : EAPublishedInputs`, fixed admissible walk
weights `w`, a sequence of simple `D k`-regular graphs `G k` on `n k > 0` sites with `D k → ∞`,
`β > 0`, `h : ℝ`, and differentiability of `b ↦ parisiSK b h` at `β` (`[AL26]`, Lemma B.1),
`n⁻¹ E⟨q · J q⟩ → m(β,h)`. -/
theorem lemma_3_1 (hEA : EAPublishedInputs) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (hdiff : DifferentiableAt ℝ (fun b => parisiSK b h) β) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k)))
      (walkMixture w (walkMatrix (G k) (D k))) β h) atTop (𝓝 (parisiM β h)) :=
  lemma_3_1_proof (thm_2_1_uniform hEA) w n D G hn hreg hD hβ h hdiff

/-- Lemma 3.2 (monotonicity under added variance): for any `n`, entrywise nonnegative `K, K'` on
`Fin n`, and any `β, h : ℝ`, `p^{K+K'}(β,h) ≥ p^K(β,h)`. -/
theorem lemma_3_2 {n : ℕ} (K K' : Matrix (Fin n) (Fin n) ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hK' : ∀ i j, 0 ≤ K' i j) (β h : ℝ) :
    pressure K β h ≤ pressure (K + K') β h :=
  lemma_3_2_proof K K' hK hK' β h

/-- Lemma 3.3 (in-support variance-direction derivative): given `hEA : EAPublishedInputs`, fixed
admissible walk weights `w`, a sequence of simple `D k`-regular graphs `G k` on `n k > 0` sites
with `D k → ∞`, a sequence of symmetric matrices `Φ k` with row sums `0`, `|(Φ k)_xy| ≤ C₀ J_xy`
for `x ≠ y`, and `|(Φ k)_xx| ≤ C₀ / D k` for a fixed `C₀ : ℝ`, and any `β > 0`, `h : ℝ`,
`n⁻¹ E⟨q · (Φ k) q⟩ → 0`. -/
theorem lemma_3_3 (hEA : EAPublishedInputs) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    (Φ : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ) (C₀ : ℝ) (hsymm : ∀ k, (Φ k).IsSymm)
    (hrow : ∀ k x, ∑ y, Φ k x y = 0)
    (hoff : ∀ k x y, x ≠ y → |Φ k x y| ≤ C₀ * walkMixture w (walkMatrix (G k) (D k)) x y)
    (hdiag : ∀ k x, |Φ k x x| ≤ C₀ / D k) {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k))) (Φ k) β h)
      atTop (𝓝 0) :=
  lemma_3_3_proof (thm_2_1_uniform hEA) w n D G hn hreg hD Φ C₀ hsymm hrow hoff hdiag hβ h

/-- Theorem 3.4 (unperturbed spectral collapse): given `hEA : EAPublishedInputs`, fixed admissible
walk weights `w`, a sequence of simple `D k`-regular graphs `G k` on `n k > 0` sites with
`D k → ∞`, `β > 0`, `h : ℝ`, differentiability of `b ↦ parisiSK b h` at `β` (`[AL26]`, Lemma B.1),
and any continuous `φ : ℝ → ℝ`, `n⁻¹ E⟨q · φ(S) q⟩ → m(β,h) φ(1) + (1 - m(β,h)) φ(0)`. -/
theorem thm_3_4 (hEA : EAPublishedInputs) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (hdiff : DifferentiableAt ℝ (fun b => parisiSK b h) β)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k)))
      (cfc φ (walkMatrix (G k) (D k))) β h) atTop
      (𝓝 (parisiM β h * φ 1 + (1 - parisiM β h) * φ 0)) :=
  thm_3_4_proof (thm_2_1_uniform hEA) w n D G hn hreg hD hβ h hdiff φ hφ

/-- Theorem 3.4 (polynomial consequence): given `hEA : EAPublishedInputs`, fixed admissible walk
weights `w`, a sequence of simple `D k`-regular graphs `G k` on `n k > 0` sites with `D k → ∞`,
`β > 0`, `h : ℝ`, differentiability of `b ↦ parisiSK b h` at `β` (`[AL26]`, Lemma B.1), and any
polynomial `f` with `f(0) = 0`, `n⁻¹ E⟨q · f(S) q⟩ → f(1) m(β,h)`. -/
theorem thm_3_4_poly (hEA : EAPublishedInputs) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (hdiff : DifferentiableAt ℝ (fun b => parisiSK b h) β)
    (f : Polynomial ℝ) (hf : f.eval 0 = 0) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k)))
      (Polynomial.aeval (walkMatrix (G k) (D k)) f) β h) atTop
      (𝓝 (f.eval 1 * parisiM β h)) :=
  thm_3_4_poly_proof (thm_2_1_uniform hEA) w n D G hn hreg hD hβ h hdiff f hf

/-- Corollary 3.6, part (1): given `hEA : EAPublishedInputs`, fixed admissible walk weights `w`,
a sequence of simple `D k`-regular graphs `G k` on `n k > 0` sites with `D k → ∞`, `β > 0`,
`h : ℝ`, and any polynomial `f` with `f(0) = 0` and `f(1) = 1`, `n⁻¹ E⟨‖S q - f(S) q‖²⟩ → 0`. -/
theorem cor_3_6_1 (hEA : EAPublishedInputs) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ)
    (f : Polynomial ℝ) (hf0 : f.eval 0 = 0) (hf1 : f.eval 1 = 1) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * annealed2 (walkMixture w (walkMatrix (G k) (D k))) β h
      (fun σ τ => ∑ x, (overlapField (walkMatrix (G k) (D k)) σ τ x -
        overlapField (Polynomial.aeval (walkMatrix (G k) (D k)) f) σ τ x) ^ 2))
      atTop (𝓝 0) :=
  cor_3_6_1_strong (thm_2_1_uniform hEA) w n D G hn hreg hD hβ h f hf0 hf1

/-- Corollary 3.6, part (2): given `hEA : EAPublishedInputs`, fixed admissible walk weights `w`,
a sequence of simple `D k`-regular graphs `G k` on `n k > 0` sites with `D k → ∞`, `β > 0`,
`h : ℝ`, and polynomials `f, p` with `f(0) = 0` and `p(1) = 1` (the printed `f(1) = 1` and
nonnegative coefficients of `p` are not needed),
`n⁻¹ ∑_{x,y} p(S)_xy E⟨((f(S)q)_x - (f(S)q)_y)²⟩ → 0`. -/
theorem cor_3_6_2 (hEA : EAPublishedInputs) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ)
    (f p : Polynomial ℝ) (hf0 : f.eval 0 = 0) (hp1 : p.eval 1 = 1) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ x, ∑ y,
      Polynomial.aeval (walkMatrix (G k) (D k)) p x y *
        annealed2 (walkMixture w (walkMatrix (G k) (D k))) β h
          (fun σ τ => (overlapField (Polynomial.aeval (walkMatrix (G k) (D k)) f) σ τ x -
            overlapField (Polynomial.aeval (walkMatrix (G k) (D k)) f) σ τ y) ^ 2))
      atTop (𝓝 0) :=
  cor_3_6_2_strong (thm_2_1_uniform hEA) w n D G hn hreg hD hβ h f p hf0 hp1

/-- Corollary 3.6, part (3): given `hEA : EAPublishedInputs`, fixed admissible walk weights `w`,
a sequence of simple `D k`-regular graphs `G k` on `n k > 0` sites with `D k → ∞`, `β > 0`,
`h : ℝ`, and differentiability of `b ↦ parisiSK b h` at `β` (`[AL26]`, Lemma B.1),
`n⁻¹ E⟨∑_x ((S q)_x - q̄)²⟩ - (m(β,h) - n⁻¹ E⟨(∑_y q_y)²⟩ / n) → 0`, with `q̄ = n⁻¹ ∑_y q_y`. -/
theorem cor_3_6_3 (hEA : EAPublishedInputs) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (hdiff : DifferentiableAt ℝ (fun b => parisiSK b h) β) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * annealed2 (walkMixture w (walkMatrix (G k) (D k))) β h
        (fun σ τ => ∑ x, (overlapField (walkMatrix (G k) (D k)) σ τ x -
          (n k : ℝ)⁻¹ * ∑ y, overlap σ τ y) ^ 2) -
      (parisiM β h - (n k : ℝ)⁻¹ * annealed2 (walkMixture w (walkMatrix (G k) (D k))) β h
        (fun σ τ => (∑ y, overlap σ τ y) ^ 2) / n k))
      atTop (𝓝 0) :=
  cor_3_6_3_proof (thm_2_1_uniform hEA) w n D G hn hreg hD hβ h hdiff

/-! ## Section 6.1: universal zero-field disorder chaos -/

/-- Theorem 6.1, display (6.1): for `β > 0`, `ρ ∈ (-1,1)`, and `ε > 0`, there exists `b > 0` such
that for every `n : ℕ`, every symmetric nonnegative stochastic `K` on `Fin n` with entries `≤ b`,
and all `x ≠ y`, `|E[⟨σ_x σ_y⟩_{g¹} ⟨σ_x σ_y⟩_{g²}]| ≤ ε`, where `g² = ρ g¹ + √(1-ρ²) g'`. -/
theorem thm_6_1 {β : ℝ} (hβ : 0 < β) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), IsStochSymm K →
      (∀ i j, K i j ≤ b) → ∀ x y : Fin n, x ≠ y →
        |∫ g, ∫ g', gibbs K β 0 g (spinPair x y) *
            gibbs K β 0 (corrDisorder ρ g g') (spinPair x y)
          ∂(stdGaussian (Pairs n)) ∂(stdGaussian (Pairs n))| ≤ ε :=
  thm_6_1_proof hβ hρ hε

/-- Theorem 6.1, display (6.2): for any `n : ℕ`, matrices `K, T` on `Fin n`, `β, ρ, bT, c : ℝ`
with `T` entrywise nonnegative, row-stochastic, and entries `≤ bT`, and with `0 ≤ c` such that
`|E[⟨σ_y σ_z⟩_{g¹} ⟨σ_y σ_z⟩_{g²}]| ≤ c` for all `y ≠ z`, every site `x : Fin n` satisfies
`E⟨((T q¹²)_x)²⟩ ≤ bT + c` for `σ¹ ∼ G^{(1)}`, `σ² ∼ G^{(2)}` independent given the disorder. -/
theorem thm_6_1_local {n : ℕ} (K T : Matrix (Fin n) (Fin n) ℝ) (β ρ bT c : ℝ)
    (hT : ∀ i j, 0 ≤ T i j) (hTrow : ∀ i, ∑ j, T i j = 1) (hTmax : ∀ i j, T i j ≤ bT)
    (hc0 : 0 ≤ c)
    (hc : ∀ y z : Fin n, y ≠ z →
      |∫ g, ∫ g', gibbs K β 0 g (spinPair y z) *
          gibbs K β 0 (corrDisorder ρ g g') (spinPair y z)
        ∂(stdGaussian (Pairs n)) ∂(stdGaussian (Pairs n))| ≤ c)
    (x : Fin n) :
    ∫ g, ∫ g', gibbsCross K β 0 g (corrDisorder ρ g g') (fun σ τ => overlapField T σ τ x ^ 2)
      ∂(stdGaussian (Pairs n)) ∂(stdGaussian (Pairs n)) ≤ bT + c :=
  thm_6_1_local_proof K T β ρ bT c hT hTrow hTmax hc0 hc x

/-- Theorem 6.1, the limit in display (6.2) (the local assertion of Theorem 1.3(a)): for `β > 0`,
`ρ ∈ (-1,1)`, and `ε > 0`, there exists `b > 0` such that for every `n : ℕ`, every symmetric
nonnegative stochastic `K` with entries `≤ b`, every nonnegative row-stochastic `T` with entries
`≤ b`, and every site `x : Fin n`, `|E⟨((T q¹²)_x)²⟩| ≤ ε`. -/
theorem thm_6_1_local_limit {β : ℝ} (hβ : 0 < β) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (K T : Matrix (Fin n) (Fin n) ℝ),
      IsStochSymm K → (∀ i j, K i j ≤ b) →
      (∀ i j, 0 ≤ T i j) → (∀ i, ∑ j, T i j = 1) → (∀ i j, T i j ≤ b) →
      ∀ x : Fin n, |∫ g, ∫ g', gibbsCross K β 0 g (corrDisorder ρ g g')
          (fun σ τ => overlapField T σ τ x ^ 2)
        ∂(stdGaussian (Pairs n)) ∂(stdGaussian (Pairs n))| ≤ ε :=
  thm_6_1_local_limit_proof hβ hρ hε

/-! ## Section 6.2: zero-field temperature chaos at high temperature -/

/-- Proposition 6.3 (high-temperature chaos, uniform-site regular-graph clause): given
`hEA : EAPublishedInputs`, fixed admissible walk weights `w`, a sequence of simple `D k`-regular
graphs `G k` on `n k > 0` sites with `D k → ∞`, the high-temperature SK pressure
`parisiSK β 0 = log 2 + β²/4` on `[0,1]` (`[EA]`, Section 1.1), `0 ≤ β₁ ≤ 1`, any `β₂ : ℝ` (the
printed `β₂ > β₁` is not needed), and `T = S` or `T = J`, at `h = 0` with `σ¹` at `β₁` and `σ²`
at `β₂` independent given the common disorder and a uniform site `o`, `E⟨((T q¹²)_o)²⟩ → 0`.
(The separate fixed-site torus clause of Proposition 6.3 is not formalized here.) -/
theorem prop_6_3 (hEA : EAPublishedInputs) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    (hSK : ∀ β ∈ Set.Icc (0 : ℝ) 1, parisiSK β 0 = Real.log 2 + β ^ 2 / 4)
    {β₁ β₂ : ℝ} (h₁ : 0 ≤ β₁) (h₁' : β₁ ≤ 1)
    (T : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (hT : (∀ k, T k = walkMatrix (G k) (D k)) ∨
      ∀ k, T k = walkMixture w (walkMatrix (G k) (D k))) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ o, ∫ g, gibbsTemps (walkMixture w (walkMatrix (G k) (D k)))
      β₁ β₂ 0 g (fun σ τ => overlapField (T k) σ τ o ^ 2) ∂(stdGaussian (Pairs (n k))))
      atTop (𝓝 0) :=
  prop_6_3_strong (thm_2_1_uniform hEA) w n D G hn hreg hD hSK h₁ h₁' T hT

/-! ## Non-vacuity and schema-satisfiability witnesses -/

/-- The generic `[EA]` input schema `EAPublishedInputsGen` is jointly satisfiable. -/
theorem sec_A_inputs_schema_satisfiable :
    ∃ pFn PFn tapFn DFn psiFn, EAPublishedInputsGen pFn PFn tapFn DFn psiFn :=
  ea_published_inputs_consistent

/-- Section 1.2: the equal two- and three-step mixture `J = ½ (S² + S³)` is admissible, with
nonnegative symbol `Ĵ(λ) = ½ λ² (1 + λ)` on `[-1, 1]`. -/
theorem sec_1_2_half_mixture : ∃ w : WalkWeights, w.r = 3 ∧ w.a 2 = 1 / 2 ∧ w.a 3 = 1 / 2 ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ w.symbol t :=
  sec_1_2_half_mixture_proof

/-- There exists a sequence of finite simple regular graphs on nonempty vertex sets whose degrees
tend to infinity (witnessed in the proof by complete graphs `K_{D+1}`). -/
theorem sec_3_regular_sequence : ∃ (n D : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k)))
    (_ : ∀ k, DecidableRel (G k).Adj), (∀ k, 0 < n k) ∧ (∀ k, (G k).IsRegularOfDegree (D k)) ∧
      Tendsto D atTop atTop :=
  sec_3_regular_sequence_proof

end SpinGlassHighDim
