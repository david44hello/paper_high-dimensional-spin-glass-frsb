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

/-!
# The paper's claims

One theorem per formalized claim, named by the paper's numbering. Theorems of Section 3 take the
first assertion of Theorem 2.1 (`UniformParisiPressure`) as an explicit hypothesis, and, where the
limit `m(β,h)` appears, differentiability of `β ↦ P_SK(β,h)` at the given `β`
(Aronow–Lopatto, Lemma B.1).
-/

@[expose] public section

namespace SpinGlassHighDim

open MeasureTheory Filter Topology

/-! ## Section 2: the Parisi pressure for arbitrary interaction geometry -/

/-- Lemma 2.2: for all sufficiently small `b`, with `D` the largest even integer `≤ b^{-1/2}`,
every symmetric nonnegative stochastic `K` with entries `≤ b` has a simple `D`-regular graph `B`
with `max_z |z^T (B - K) z| / n ≤ C (D^{-1/2} + b)`, for an absolute constant `C`. -/
theorem lemma_2_2 : ∃ C : ℝ, 0 < C ∧ ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), IsStochSymm K → (∀ i j, K i j ≤ b) →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsRegularOfDegree (2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊) ∧
        ∀ z : Fin n → Bool,
          |signForm (walkMatrix G (2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊) - K) z| / n ≤
            C * (((2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + b) :=
  lemma_2_2_proof

/-- Section 2, the covariance comparison after Lemma 2.2: for symmetric nonnegative stochastic
`B` and `K`, `|p_B(β,h) - p_K(β,h)| ≤ β²/(4n) max_z |z^T (B - K) z|`. -/
theorem sec_2_comparison {n : ℕ} (hn : 0 < n) (B K : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsStochSymm B) (hK : IsStochSymm K) (β h : ℝ) :
    |pressure B β h - pressure K β h| ≤
      β ^ 2 / (4 * n) * Finset.univ.sup' Finset.univ_nonempty
        (fun z : Fin n → Bool => |signForm (B - K) z|) :=
  sec_2_comparison_proof hn B K hB hK β h

/-- Theorem 2.1, reduction step: the regular-graph case implies the general weighted case
(Lemma 2.2 and the covariance comparison). -/
theorem thm_2_1_reduction : RegularParisiPressure → UniformParisiPressure :=
  thm_2_1_reduction_of lemma_2_2 sec_2_comparison

/-- Theorem 2.1, upper bound for weighted interactions: given the regular-graph upper bound of
Aronow–Lopatto (Proposition 4.1), for every `β ≥ 0`, `h` and `ε > 0` there is `b > 0` with
`p_K(β,h) ≤ P_SK(β,h) + ε` for every symmetric nonnegative stochastic `K` with entries `≤ b`. -/
theorem thm_2_1_upper (hUB : RegularUpperBound) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsStochSymm K →
      (∀ i j, K i j ≤ b) → pressure K β h ≤ parisiSK β h + ε :=
  thm_2_1_upper_of lemma_2_2 sec_2_comparison hUB hβ h hε

/-- Proof of Theorem 2.1: Gaussian integration by parts gives
`∂_β p_K = (β/n) ∑_{i<j} K_ij (1 - E⟨σ_i σ_j⟩²)`. -/
theorem thm_2_1_beta_deriv {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : IsStochSymm K) (β h : ℝ) :
    HasDerivAt (fun b => pressure K b h)
      (β / n * ∑ p : Pairs n, K p.1.1 p.1.2 *
        (1 - ∫ g, gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n)))) β :=
  thm_2_1_beta_deriv_proof hn K hK β h

/-- Proof of Theorem 2.1: for `β ≥ 0`, `∂_β p_K ∈ [0, β/2]`. -/
theorem thm_2_1_beta_deriv_bounds {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : IsStochSymm K) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) :
    0 ≤ β / n * ∑ p : Pairs n, K p.1.1 p.1.2 *
        (1 - ∫ g, gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n))) ∧
      β / n * ∑ p : Pairs n, K p.1.1 p.1.2 *
        (1 - ∫ g, gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n))) ≤
        β / 2 :=
  thm_2_1_beta_deriv_bounds_proof hn K hK hβ h

/-- Proof of Theorem 2.1 (finite-size step): `h ↦ p_K(β,h)` is `1`-Lipschitz (the paper's `|∂_h p_K| ≤ 1`). -/
theorem thm_2_1_field_lipschitz {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    (β h h' : ℝ) :
    |pressure K β h - pressure K β h'| ≤ |h - h'| :=
  thm_2_1_field_lipschitz_proof hn K β h h'

/-- Proof of Theorem 2.1: at `β = 0` the pressure is `log (2 cosh h)`. -/
theorem thm_2_1_beta_zero {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    pressure K 0 h = Real.log (2 * Real.cosh h) :=
  thm_2_1_beta_zero_proof hn K h

/-- Proof of Theorem 2.1: global spin reversal, `p_K(β,-h) = p_K(β,h)`. -/
theorem thm_2_1_field_reversal {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) :
    pressure K β (-h) = pressure K β h :=
  thm_2_1_field_reversal_proof K β h

/-- Proof of Theorem 2.1 (finite-size squeeze): `0 ≤ p_K(β,βh)/β - e_K(h) ≤ (log 2)/β` for `β > 0`, with `e_K(h)` the
mean maximum per site. -/
theorem thm_2_1_ground_state {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    0 ≤ pressure K β (β * h) / β - groundEnergy K h ∧
      pressure K β (β * h) / β - groundEnergy K h ≤ Real.log 2 / β :=
  thm_2_1_ground_state_proof hn K hβ h

/-! ## Section 3: unperturbed local overlap synchronization -/

/-- Section 3.1: on a simple `D`-regular graph (`D ≥ 1`), the walk mixture `J = ∑_j a_j S^j` is
symmetric, nonnegative and stochastic, with every entry (diagonal included) at most `1/D`. -/
theorem sec_3_1_kernel {n D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree D) (hD : 0 < D) (w : WalkWeights) :
    IsStochSymm (walkMixture w (walkMatrix G D)) ∧
      ∀ x y, walkMixture w (walkMatrix G D) x y ≤ (D : ℝ)⁻¹ :=
  sec_3_1_kernel_proof G hreg hD w

/-- Lemma 3.1 (temperature derivative): `n⁻¹ E⟨q · J q⟩ → m(β,h)` along simple `D`-regular graphs
with `D → ∞`, given Theorem 2.1 and differentiability of `P_SK(·,h)` at `β`. -/
theorem lemma_3_1 (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (hdiff : DifferentiableAt ℝ (fun b => parisiSK b h) β) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k)))
      (walkMixture w (walkMatrix (G k) (D k))) β h) atTop (𝓝 (parisiM β h)) :=
  lemma_3_1_proof hP w n D G hn hreg hD hβ h hdiff

/-- Lemma 3.2 (monotonicity under added variance): `p^{K+K'} ≥ p^K` for nonnegative `K`, `K'`. -/
theorem lemma_3_2 {n : ℕ} (K K' : Matrix (Fin n) (Fin n) ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hK' : ∀ i j, 0 ≤ K' i j) (β h : ℝ) :
    pressure K β h ≤ pressure (K + K') β h :=
  lemma_3_2_proof K K' hK hK' β h

/-- Lemma 3.3 (in-support variance-direction derivative): for symmetric `Φ` with `Φ 1 = 0`,
`|Φ_xy| ≤ C₀ J_xy` off the diagonal and `|Φ_xx| ≤ C₀/D`, `n⁻¹ E⟨q · Φ q⟩ → 0`,
given Theorem 2.1. -/
theorem lemma_3_3 (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    (Φ : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ) (C₀ : ℝ) (hsymm : ∀ k, (Φ k).IsSymm)
    (hrow : ∀ k x, ∑ y, Φ k x y = 0)
    (hoff : ∀ k x y, x ≠ y → |Φ k x y| ≤ C₀ * walkMixture w (walkMatrix (G k) (D k)) x y)
    (hdiag : ∀ k x, |Φ k x x| ≤ C₀ / D k) {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k))) (Φ k) β h)
      atTop (𝓝 0) :=
  lemma_3_3_proof hP w n D G hn hreg hD Φ C₀ hsymm hrow hoff hdiag hβ h

/-- Theorem 3.4 (unperturbed spectral collapse): `ν_n ⇒ m δ_1 + (1 - m) δ_0`, i.e. for every
continuous `φ`, `∫ φ dν_n = n⁻¹ E⟨q · φ(S) q⟩ → m φ(1) + (1 - m) φ(0)`, given Theorem 2.1 and
differentiability of `P_SK(·,h)` at `β`. -/
theorem thm_3_4 (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (hdiff : DifferentiableAt ℝ (fun b => parisiSK b h) β)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k)))
      (cfc φ (walkMatrix (G k) (D k))) β h) atTop
      (𝓝 (parisiM β h * φ 1 + (1 - parisiM β h) * φ 0)) :=
  thm_3_4_proof hP w n D G hn hreg hD hβ h hdiff φ hφ

/-- Theorem 3.4 (consequence): for every polynomial `f` with `f(0) = 0`,
`n⁻¹ E⟨q · f(S) q⟩ → f(1) m`; in particular `M_j → m` for every `j ≥ 1`. Given Theorem 2.1 and
differentiability of `P_SK(·,h)` at `β`. -/
theorem thm_3_4_poly (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (hdiff : DifferentiableAt ℝ (fun b => parisiSK b h) β)
    (f : Polynomial ℝ) (hf : f.eval 0 = 0) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k)))
      (Polynomial.aeval (walkMatrix (G k) (D k)) f) β h) atTop
      (𝓝 (f.eval 1 * parisiM β h)) :=
  thm_3_4_poly_proof hP w n D G hn hreg hD hβ h hdiff f hf

/-- Corollary 3.6(1): for every polynomial `f` with `f(0) = 0` and `f(1) = 1`,
`n⁻¹ E⟨‖S q - f(S) q‖²⟩ → 0`, given Theorem 2.1. -/
theorem cor_3_6_1 (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ)
    (f : Polynomial ℝ) (hf0 : f.eval 0 = 0) (hf1 : f.eval 1 = 1) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * annealed2 (walkMixture w (walkMatrix (G k) (D k))) β h
      (fun σ τ => ∑ x, (overlapField (walkMatrix (G k) (D k)) σ τ x -
        overlapField (Polynomial.aeval (walkMatrix (G k) (D k)) f) σ τ x) ^ 2))
      atTop (𝓝 0) :=
  cor_3_6_1_strong hP w n D G hn hreg hD hβ h f hf0 hf1

/-- Corollary 3.6(2): for polynomials `f` with `f(0) = 0` and `p` with `p(1) = 1`,
`n⁻¹ ∑_{x,y} p(S)_xy E⟨((f(S)q)_x - (f(S)q)_y)²⟩ → 0`, given Theorem 2.1 (the printed
`f(1) = 1` and nonnegative coefficients of `p` are not needed). -/
theorem cor_3_6_2 (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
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
  cor_3_6_2_strong hP w n D G hn hreg hD hβ h f p hf0 hp1

/-- Corollary 3.6(3): `n⁻¹ E⟨∑_x ((S q)_x - q̄)²⟩ - (m - n⁻¹ E⟨(∑_y q_y)²⟩ / n) → 0`,
with `q̄ = n⁻¹ ∑_y q_y`, given Theorem 2.1 and differentiability of `P_SK(·,h)` at `β`. -/
theorem cor_3_6_3 (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (hdiff : DifferentiableAt ℝ (fun b => parisiSK b h) β) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * annealed2 (walkMixture w (walkMatrix (G k) (D k))) β h
        (fun σ τ => ∑ x, (overlapField (walkMatrix (G k) (D k)) σ τ x -
          (n k : ℝ)⁻¹ * ∑ y, overlap σ τ y) ^ 2) -
      (parisiM β h - (n k : ℝ)⁻¹ * annealed2 (walkMixture w (walkMatrix (G k) (D k))) β h
        (fun σ τ => (∑ y, overlap σ τ y) ^ 2) / n k))
      atTop (𝓝 0) :=
  cor_3_6_3_proof hP w n D G hn hreg hD hβ h hdiff

/-! ## Section 6.1: universal zero-field disorder chaos -/

/-- Theorem 6.1, display (6.1): for `β > 0` and `ρ ∈ (-1,1)`,
`sup_{n, K} max_{x ≠ y} |E[⟨σ_x σ_y⟩_{g¹} ⟨σ_x σ_y⟩_{g²}]| → 0` as `b ↓ 0`, over symmetric
nonnegative stochastic `K` with entries `≤ b`, where `g² = ρ g¹ + √(1-ρ²) g'`. -/
theorem thm_6_1 {β : ℝ} (hβ : 0 < β) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), IsStochSymm K →
      (∀ i j, K i j ≤ b) → ∀ x y : Fin n, x ≠ y →
        |∫ g, ∫ g', gibbs K β 0 g (spinPair x y) *
            gibbs K β 0 (corrDisorder ρ g g') (spinPair x y)
          ∂(stdGaussian (Pairs n)) ∂(stdGaussian (Pairs n))| ≤ ε :=
  thm_6_1_proof hβ hρ hε

/-- Theorem 6.1, display (6.2): for nonnegative stochastic `T` with entries `≤ b_T`, if every
`|E[⟨σ_y σ_z⟩_{g¹} ⟨σ_y σ_z⟩_{g²}]|` (`y ≠ z`) is at most `c`, then
`E⟨((T q¹²)_x)²⟩ ≤ b_T + c` for `σ¹ ∼ G^{(1)}`, `σ² ∼ G^{(2)}` independent given the disorder. -/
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
`ρ ∈ (-1,1)` and `ε > 0` there is `b > 0` with `E⟨((T q¹²)_x)²⟩ ≤ ε` at every site `x`, for every
size `n`, every symmetric nonnegative stochastic `K` with entries `≤ b` and every nonnegative
stochastic `T` with entries `≤ b`. -/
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

/-- Proposition 6.3 (high-temperature chaos): for `0 ≤ β₁ ≤ 1` and any `β₂` (the printed
`β₂ > β₁` is not needed) at `h = 0`, with `σ¹` at `β₁` and `σ²` at `β₂` independent given the
common disorder and a uniform site `o`, `E⟨((T q¹²)_o)²⟩ → 0` for `T = S` and for `T = J`, given
Theorem 2.1 and the high-temperature SK pressure `P_SK(β,0) = log 2 + β²/4` on `[0,1]` (as stated
by Aronow–Lopatto, Section 1.1 of their Edwards–Anderson paper). -/
theorem prop_6_3 (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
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
  prop_6_3_strong hP w n D G hn hreg hD hSK h₁ h₁' T hT

/-! ## Non-vacuity witnesses -/

/-- Section 1.2: the equal two- and three-step mixture `J = ½ (S² + S³)` is admissible, with
nonnegative symbol `Ĵ(λ) = ½ λ² (1 + λ)` on `[-1, 1]`. -/
theorem sec_1_2_half_mixture : ∃ w : WalkWeights, w.r = 3 ∧ w.a 2 = 1 / 2 ∧ w.a 3 = 1 / 2 ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ w.symbol t :=
  sec_1_2_half_mixture_proof

/-- Simple regular graphs of every degree exist on nonempty vertex sets, so the sequences of
Section 3 exist (complete graphs `K_{D+1}`). -/
theorem sec_3_regular_sequence : ∃ (n D : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k)))
    (_ : ∀ k, DecidableRel (G k).Adj), (∀ k, 0 < n k) ∧ (∀ k, (G k).IsRegularOfDegree (D k)) ∧
      Tendsto D atTop atTop :=
  sec_3_regular_sequence_proof

end SpinGlassHighDim
