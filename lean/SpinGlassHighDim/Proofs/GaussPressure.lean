-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Model
public import SpinGlassHighDim.Proofs.GaussInterp

/-!
# Temperature derivative, covariance comparison and monotonicity of the pressure

The Gibbs exponent `β H_K(σ) + h ∑_i σ_i` is a Gaussian Hamiltonian with coefficients
`β √K_ij σ_i σ_j` on the pairs `i < j` and the deterministic offset `h ∑_i σ_i`.

* Differentiating in `β` and integrating by parts gives
  `∂_β p_K = (β/n) ∑_{i<j} K_ij (1 - E⟨σ_i σ_j⟩²)`; each summand lies in `[0, K_ij]` and
  `∑_{i<j} K_ij ≤ n/2` for symmetric stochastic `K`, so `∂_β p_K ∈ [0, β/2]` for `β ≥ 0`.
* Interpolating between two variance matrices `B`, `K` (independent disorders) gives a covariance
  gap `-(β²/2) z^T (B - K) z` with `z = σ¹σ²`, using `1^T (B - K) 1 = 0`; hence
  `|p_B - p_K| ≤ β²/(4n) max_z |z^T (B - K) z|`.
* For nonnegative `K`, `K'`, the Hamiltonian for `K + K'` has the covariance of the sum of the
  independent Hamiltonians for `K` and `K'` (gap zero), and adding an independent Hamiltonian can
  only increase the expected log partition function (gap `C_{K'}(σ,σ) - C_{K'}(σ,τ) ≥ 0`).
-/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory ProbabilityTheory Filter Topology

namespace Gauss

/-! ## Spins and pair sums -/

theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> simp [spin]

theorem spin_abs (b : Bool) : |spin b| = 1 := by
  cases b <;> simp [spin]

theorem spin_mul_spin (x y : Bool) : spin x * spin y = spin (x == y) := by
  cases x <;> cases y <;> simp [spin]

theorem spinPair_abs {n : ℕ} (x y : Fin n) (σ : Fin n → Bool) : |spinPair x y σ| = 1 := by
  unfold spinPair
  rw [abs_mul, spin_abs, spin_abs, mul_one]

theorem spinPair_mul_self {n : ℕ} (x y : Fin n) (σ : Fin n → Bool) :
    spinPair x y σ * spinPair x y σ = 1 := by
  unfold spinPair
  calc
    _ = (spin (σ x) * spin (σ x)) * (spin (σ y) * spin (σ y)) := by ring
    _ = 1 := by rw [spin_mul_self, spin_mul_self, mul_one]

theorem spinPair_mul_le_one {n : ℕ} (x y : Fin n) (σ τ : Fin n → Bool) :
    spinPair x y σ * spinPair x y τ ≤ 1 := by
  have h : |spinPair x y σ * spinPair x y τ| = 1 := by
    rw [abs_mul, spinPair_abs, spinPair_abs, mul_one]
  exact (le_abs_self _).trans h.le

/-- A sum over all ordered pairs of a symmetric array is the diagonal plus twice the sum over
the pairs `i < j`. -/
theorem sum_sum_symm {n : ℕ} (F : Fin n → Fin n → ℝ) (hF : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j, F i j = ∑ i, F i i + 2 * ∑ p : Pairs n, F p.1.1 p.1.2 := by
  have hsplit (x : Fin n × Fin n) : F x.1 x.2 =
      ((if x.1 < x.2 then F x.1 x.2 else 0) + (if x.1 = x.2 then F x.1 x.2 else 0)) +
        (if x.2 < x.1 then F x.1 x.2 else 0) := by
    rcases lt_trichotomy x.1 x.2 with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp [h]
    · simp [h, h.ne', not_lt_of_gt h]
  have hlt : ∑ x : Fin n × Fin n, (if x.1 < x.2 then F x.1 x.2 else 0) =
      ∑ p : Pairs n, F p.1.1 p.1.2 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun x => by simp) (fun x : Fin n × Fin n => F x.1 x.2)
  have hgt : ∑ x : Fin n × Fin n, (if x.2 < x.1 then F x.1 x.2 else 0) =
      ∑ x : Fin n × Fin n, (if x.1 < x.2 then F x.1 x.2 else 0) :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x => by
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hF x.1 x.2]
      by_cases hx : x.2 < x.1 <;> simp [hx]
  have heq : ∑ x : Fin n × Fin n, (if x.1 = x.2 then F x.1 x.2 else 0) = ∑ i, F i i := by
    simp [Fintype.sum_prod_type]
  rw [← Fintype.sum_prod_type', Finset.sum_congr rfl fun x _ => hsplit x,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hgt, hlt, heq]
  ring

/-- For a symmetric stochastic matrix, `∑_{i<j} K_ij ≤ n/2`. -/
theorem pairs_sum_le {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : IsStochSymm K) :
    ∑ p : Pairs n, K p.1.1 p.1.2 ≤ n / 2 := by
  have h := sum_sum_symm (fun i j => K i j) fun i j => (hK.1.apply i j).symm
  simp only [hK.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  have hd : 0 ≤ ∑ i, K i i := Finset.sum_nonneg fun i _ => hK.2.1 i i
  linarith

/-! ## The model as a Gaussian Hamiltonian with offset -/

variable {n : ℕ}

/-- The coefficients `β √K_ij σ_i σ_j` of `β H_K`, indexed by the pairs `i < j`. -/
noncomputable def coef (K : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (σ : Fin n → Bool)
    (p : Pairs n) : ℝ :=
  β * Real.sqrt (K p.1.1 p.1.2) * spin (σ p.1.1) * spin (σ p.1.2)

/-- The field offset `h ∑_i σ_i`. -/
def fieldOff (h : ℝ) (σ : Fin n → Bool) : ℝ := h * magnetization σ

theorem energy_eq (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) (g : Pairs n → ℝ)
    (σ : Fin n → Bool) : energy K β h g σ = offHam (coef K β) (fieldOff h) g σ := by
  unfold energy ham offHam coef fieldOff
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

theorem partitionFn_eq (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) (g : Pairs n → ℝ) :
    partitionFn K β h g = Z (offHam (coef K β) (fieldOff h) g) := by
  unfold partitionFn Z
  simp_rw [energy_eq]

theorem pressure_eq (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) :
    pressure K β h = (n : ℝ)⁻¹ * freeEnergy (coef K β) (fieldOff h) := by
  unfold pressure freeEnergy logZ
  simp_rw [partitionFn_eq]

theorem gibbs_eq (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) (g : Pairs n → ℝ)
    (f : (Fin n → Bool) → ℝ) :
    gibbs K β h g f = avg (offHam (coef K β) (fieldOff h) g) f := by
  unfold gibbs avg prob
  rw [partitionFn_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [energy_eq, div_mul_eq_mul_div]

/-- The covariance of the coefficients: `C(σ,τ) = β² ∑_{i<j} K_ij (σ_iσ_j)(τ_iτ_j)`. -/
theorem cov_coef (K : Matrix (Fin n) (Fin n) ℝ) (hK : ∀ i j, 0 ≤ K i j) (β : ℝ)
    (σ τ : Fin n → Bool) :
    cov (coef K β) σ τ =
      β ^ 2 * ∑ p : Pairs n, K p.1.1 p.1.2 *
        (spinPair p.1.1 p.1.2 σ * spinPair p.1.1 p.1.2 τ) := by
  unfold cov coef spinPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs := Real.mul_self_sqrt (hK p.1.1 p.1.2)
  calc
    _ = β ^ 2 * (Real.sqrt (K p.1.1 p.1.2) * Real.sqrt (K p.1.1 p.1.2)) *
        (spin (σ p.1.1) * spin (σ p.1.2) * (spin (τ p.1.1) * spin (τ p.1.2))) := by ring
    _ = _ := by rw [hs]; ring

/-- The covariance response of the temperature derivative. -/
theorem covTest_coef (K : Matrix (Fin n) (Fin n) ℝ) (hK : ∀ i j, 0 ≤ K i j) (β : ℝ) :
    covTest (coef K β) (coef K 1) = fun σ τ =>
      β * ∑ p : Pairs n, K p.1.1 p.1.2 *
        (1 - spinPair p.1.1 p.1.2 σ * spinPair p.1.1 p.1.2 τ) := by
  funext σ τ
  unfold covTest coef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs := Real.mul_self_sqrt (hK p.1.1 p.1.2)
  have hp := spinPair_mul_self p.1.1 p.1.2 σ
  unfold spinPair at hp ⊢
  calc
    _ = β * (Real.sqrt (K p.1.1 p.1.2) * Real.sqrt (K p.1.1 p.1.2)) *
        (spin (σ p.1.1) * spin (σ p.1.2) * (spin (σ p.1.1) * spin (σ p.1.2)) -
          spin (σ p.1.1) * spin (σ p.1.2) * (spin (τ p.1.1) * spin (τ p.1.2))) := by ring
    _ = _ := by rw [hs, hp]; ring

/-- The two-replica average in the temperature derivative. -/
theorem pair_deriv_form {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι]
    (H : (S → Bool) → ℝ) (w : ι → ℝ) (f : ι → (S → Bool) → ℝ) (β : ℝ) :
    pair H (fun σ τ => β * ∑ k, w k * (1 - f k σ * f k τ)) =
      β * ∑ k, w k * (1 - avg H (f k) ^ 2) := by
  have h1 (k : ι) : ∑ σ, ∑ τ, prob H σ * prob H τ * (1 - f k σ * f k τ) =
      1 - avg H (f k) ^ 2 := by
    rw [← pair_mul_self]
    unfold pair
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, prob_sum]
  unfold pair
  calc
    _ = ∑ σ, ∑ τ, ∑ k, β * (w k * (prob H σ * prob H τ * (1 - f k σ * f k τ))) := by
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      show prob H σ * prob H τ * (β * ∑ k, w k * (1 - f k σ * f k τ)) = _
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ σ, ∑ k, ∑ τ, β * (w k * (prob H σ * prob H τ * (1 - f k σ * f k τ))) :=
      Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    _ = ∑ k, ∑ σ, ∑ τ, β * (w k * (prob H σ * prob H τ * (1 - f k σ * f k τ))) :=
      Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← h1 k, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]

theorem avg_abs_le {S : Type} [Fintype S] [DecidableEq S] (H : (S → Bool) → ℝ)
    (f : (S → Bool) → ℝ) (C : ℝ) (hf : ∀ σ, |f σ| ≤ C) : |avg H f| ≤ C := by
  unfold avg
  calc
    _ ≤ ∑ σ, |prob H σ * f σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, prob H σ * C := Finset.sum_le_sum fun σ _ => by
      rw [abs_mul, abs_of_pos (prob_pos H σ)]
      exact mul_le_mul_of_nonneg_left (hf σ) (prob_pos H σ).le
    _ = C := by rw [← Finset.sum_mul, prob_sum, one_mul]

theorem gibbs_spinPair_abs_le (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) (g : Pairs n → ℝ)
    (x y : Fin n) : |gibbs K β h g (spinPair x y)| ≤ 1 := by
  rw [gibbs_eq]
  exact avg_abs_le _ _ 1 fun σ => (spinPair_abs x y σ).le

theorem gibbs_sq_integrable (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) (f : (Fin n → Bool) → ℝ) :
    Integrable (fun g => gibbs K β h g f ^ 2) (stdGaussian (Pairs n)) := by
  simp_rw [gibbs_eq, ← pair_mul_self]
  exact pair_int _ _ _

/-- `E⟨σ_iσ_j⟩² ∈ [0, 1]`. -/
theorem gibbs_sq_mem (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) (x y : Fin n) :
    0 ≤ ∫ g, gibbs K β h g (spinPair x y) ^ 2 ∂(stdGaussian (Pairs n)) ∧
      ∫ g, gibbs K β h g (spinPair x y) ^ 2 ∂(stdGaussian (Pairs n)) ≤ 1 := by
  have : IsProbabilityMeasure (stdGaussian (Pairs n)) := by unfold stdGaussian; infer_instance
  refine ⟨integral_nonneg fun g => sq_nonneg _, ?_⟩
  have hI := norm_integral_le_of_norm_le_const (μ := stdGaussian (Pairs n)) (C := 1)
    (f := fun g => gibbs K β h g (spinPair x y) ^ 2) (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).mpr (gibbs_spinPair_abs_le K β h g x y))
  rw [probReal_univ, mul_one] at hI
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans hI)

end Gauss

open Gauss

/-! ## The temperature derivative of the pressure -/

set_option linter.unusedVariables false in
/-- Gaussian integration by parts gives
`∂_β p_K = (β/n) ∑_{i<j} K_ij (1 - E⟨σ_i σ_j⟩²)`. -/
theorem thm_2_1_beta_deriv_proof {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : IsStochSymm K) (β h : ℝ) :
    HasDerivAt (fun b => pressure K b h)
      (β / n * ∑ p : Pairs n, K p.1.1 p.1.2 *
        (1 - ∫ g, gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n)))) β := by
  have : IsProbabilityMeasure (stdGaussian (Pairs n)) := by unfold stdGaussian; infer_instance
  have hpos := hK.2.1
  have hd := energy_deriv (coef K) (fun _ => coef K 1) (fieldOff h) (x := β)
    (fun σ p => continuousAt_const)
    (Eventually.of_forall fun y σ p => by
      have he : (fun t => coef K t σ p) = fun t =>
          t * (Real.sqrt (K p.1.1 p.1.2) * spin (σ p.1.1) * spin (σ p.1.2)) := by
        funext t; unfold coef; ring
      rw [he]
      convert (hasDerivAt_id' y).mul_const
        (Real.sqrt (K p.1.1 p.1.2) * spin (σ p.1.1) * spin (σ p.1.2)) using 1
      unfold coef; ring)
  have hfun : (fun b => pressure K b h) =
      fun b => (n : ℝ)⁻¹ * freeEnergy (coef K b) (fieldOff h) := by
    funext b; exact pressure_eq K b h
  rw [hfun]
  convert hd.const_mul ((n : ℝ)⁻¹) using 1
  have hpt (g : Pairs n → ℝ) :
      pair (offHam (coef K β) (fieldOff h) g) (covTest (coef K β) (coef K 1)) =
        β * ∑ p : Pairs n, K p.1.1 p.1.2 * (1 - gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2) := by
    rw [covTest_coef K hpos, pair_deriv_form]
    simp_rw [gibbs_eq]
  have hint (p : Pairs n) : Integrable
      (fun g => K p.1.1 p.1.2 * (1 - gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2))
      (stdGaussian (Pairs n)) :=
    ((integrable_const 1).sub (gibbs_sq_integrable K β h _)).const_mul _
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun p _ => hint p]
  have hterm (p : Pairs n) :
      ∫ g, K p.1.1 p.1.2 * (1 - gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2)
        ∂(stdGaussian (Pairs n)) =
      K p.1.1 p.1.2 *
        (1 - ∫ g, gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n))) := by
    rw [integral_const_mul, integral_sub (integrable_const 1) (gibbs_sq_integrable K β h _),
      integral_const, probReal_univ, one_smul]
  simp_rw [hterm]
  rw [div_eq_mul_inv]
  ring

/-- For `β ≥ 0`, `∂_β p_K ∈ [0, β/2]`. -/
theorem thm_2_1_beta_deriv_bounds_proof {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : IsStochSymm K) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) :
    0 ≤ β / n * ∑ p : Pairs n, K p.1.1 p.1.2 *
        (1 - ∫ g, gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n))) ∧
      β / n * ∑ p : Pairs n, K p.1.1 p.1.2 *
        (1 - ∫ g, gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n))) ≤
        β / 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : 0 ≤ β / n := div_nonneg hβ hn'.le
  have hlo : 0 ≤ ∑ p : Pairs n, K p.1.1 p.1.2 *
      (1 - ∫ g, gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n))) :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hK.2.1 _ _)
      (sub_nonneg.mpr (gibbs_sq_mem K β h _ _).2)
  have hhi : ∑ p : Pairs n, K p.1.1 p.1.2 *
      (1 - ∫ g, gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n))) ≤
        n / 2 :=
    (Finset.sum_le_sum fun p _ => mul_le_of_le_one_right (hK.2.1 _ _)
      (sub_le_self _ (gibbs_sq_mem K β h _ _).1)).trans (pairs_sum_le K hK)
  refine ⟨mul_nonneg hc hlo, (mul_le_mul_of_nonneg_left hhi hc).trans_eq ?_⟩
  field_simp

/-! ## Covariance comparison between two variance matrices -/

namespace Gauss

/-- The site overlap `σ_x τ_x` as a sign configuration. -/
def overlapSign {n : ℕ} (σ τ : Fin n → Bool) : Fin n → Bool := fun x => σ x == τ x

theorem spinPair_mul_overlap {n : ℕ} (x y : Fin n) (σ τ : Fin n → Bool) :
    spinPair x y σ * spinPair x y τ =
      spin (overlapSign σ τ x) * spin (overlapSign σ τ y) := by
  unfold spinPair overlapSign
  rw [← spin_mul_spin, ← spin_mul_spin]
  ring

/-- The covariance gap between `B` and `K` is `-(β²/2) z^T (B - K) z` with `z = σ τ`. -/
theorem gap_coef {n : ℕ} (B K : Matrix (Fin n) (Fin n) ℝ) (hB : IsStochSymm B)
    (hK : IsStochSymm K) (β : ℝ) (σ τ : Fin n → Bool) :
    gap (coef B β) (coef K β) σ τ = -(β ^ 2 / 2) * signForm (B - K) (overlapSign σ τ) := by
  set z := overlapSign σ τ with hzdef
  have hsymm (i j : Fin n) : (B - K) i j = (B - K) j i := by
    simp only [Matrix.sub_apply, hB.1.apply i j, hK.1.apply i j]
  have hz := sum_sum_symm (fun i j => (B - K) i j * spin (z i) * spin (z j))
    fun i j => by simp only [hsymm i j]; ring
  have h1 := sum_sum_symm (fun i j => (B - K) i j) hsymm
  have hrow : ∑ i, ∑ j, (B - K) i j = 0 := by
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hB.2.2, hK.2.2, sub_self,
      Finset.sum_const_zero]
  have hdiag (i : Fin n) : (B - K) i i * spin (z i) * spin (z i) = (B - K) i i := by
    rw [mul_assoc, spin_mul_self, mul_one]
  simp only [hdiag] at hz
  unfold signForm
  rw [hz]
  simp only [gap, cov_coef B hB.2.1, cov_coef K hK.2.1, spinPair_mul_self, spinPair_mul_overlap]
  have hD : ∑ p : Pairs n, (B - K) p.1.1 p.1.2 * (spin (z p.1.1) * spin (z p.1.2)) =
      ∑ p : Pairs n, B p.1.1 p.1.2 * (spin (z p.1.1) * spin (z p.1.2)) -
        ∑ p : Pairs n, K p.1.1 p.1.2 * (spin (z p.1.1) * spin (z p.1.2)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [Matrix.sub_apply]; ring
  have hD1 : ∑ p : Pairs n, (B - K) p.1.1 p.1.2 =
      ∑ p : Pairs n, B p.1.1 p.1.2 - ∑ p : Pairs n, K p.1.1 p.1.2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => Matrix.sub_apply _ _ _ _
  have hzz : ∑ p : Pairs n, (B - K) p.1.1 p.1.2 * spin (z p.1.1) * spin (z p.1.2) =
      ∑ p : Pairs n, (B - K) p.1.1 p.1.2 * (spin (z p.1.1) * spin (z p.1.2)) :=
    Finset.sum_congr rfl fun p _ => by ring
  rw [hzz, hD]
  rw [hrow, hD1] at h1
  simp only [mul_one, ← hzdef]
  linear_combination (-(β ^ 2 / 2)) * h1

end Gauss

/-- For symmetric nonnegative stochastic `B` and `K`,
`|p_B(β,h) - p_K(β,h)| ≤ β²/(4n) max_z |z^T (B - K) z|`. -/
theorem sec_2_comparison_proof {n : ℕ} (hn : 0 < n) (B K : Matrix (Fin n) (Fin n) ℝ)
    (hB : IsStochSymm B) (hK : IsStochSymm K) (β h : ℝ) :
    |pressure B β h - pressure K β h| ≤
      β ^ 2 / (4 * n) * Finset.univ.sup' Finset.univ_nonempty
        (fun z : Fin n → Bool => |signForm (B - K) z|) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun z : Fin n → Bool => |signForm (B - K) z|)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgap (σ τ : Fin n → Bool) : |gap (coef B β) (coef K β) σ τ| ≤ β ^ 2 / 2 * M := by
    rw [gap_coef B K hB hK, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun z : Fin n → Bool => |signForm (B - K) z|) (Finset.mem_univ _))
      (by positivity)
  have hF := gauss_interp_abs_le (coef B β) (coef K β) (fieldOff h) _ hgap
  rw [pressure_eq, pressure_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (n : ℝ)⁻¹ * (β ^ 2 / 2 * M / 2) := mul_le_mul_of_nonneg_left hF (by positivity)
    _ = _ := by field_simp; ring

/-! ## Monotonicity under added variance -/

namespace Gauss

/-- The coefficients of the sum `β H_K(g) + β H_{K'}(g')` of two independent Hamiltonians. -/
noncomputable def coefSum {n : ℕ} (K K' : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (σ : Fin n → Bool) : Pairs n ⊕ Pairs n → ℝ :=
  Sum.elim (coef K β σ) (coef K' β σ)

theorem cov_coefSum {n : ℕ} (K K' : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (σ τ : Fin n → Bool) :
    cov (coefSum K K' β) σ τ = cov (coef K β) σ τ + cov (coef K' β) σ τ := by
  unfold cov coefSum
  rw [Fintype.sum_sum_type]
  rfl

end Gauss

/-- Monotonicity under added variance: `p_K ≤ p_{K+K'}` for entrywise nonnegative `K`, `K'`. -/
theorem lemma_3_2_proof {n : ℕ} (K K' : Matrix (Fin n) (Fin n) ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hK' : ∀ i j, 0 ≤ K' i j) (β h : ℝ) :
    pressure K β h ≤ pressure (K + K') β h := by
  have hKK' : ∀ i j, 0 ≤ (K + K') i j := fun i j => by
    rw [Matrix.add_apply]; exact add_nonneg (hK i j) (hK' i j)
  -- adding the independent Hamiltonian for `K'` can only increase `E log Z`
  have hmono : freeEnergy (coef K β) (fieldOff h) ≤
      freeEnergy (coefSum K K' β) (fieldOff h) := by
    refine gauss_interp_mono _ _ _ fun σ τ => ?_
    simp only [gap, cov_coefSum, cov_coef K' hK', spinPair_mul_self, mul_one]
    have : 0 ≤ ∑ p : Pairs n, K' p.1.1 p.1.2 *
        (1 - spinPair p.1.1 p.1.2 σ * spinPair p.1.1 p.1.2 τ) :=
      Finset.sum_nonneg fun p _ => mul_nonneg (hK' _ _)
        (sub_nonneg.mpr (spinPair_mul_le_one _ _ _ _))
    have he : β ^ 2 * ∑ p : Pairs n, K' p.1.1 p.1.2 -
        β ^ 2 * ∑ p : Pairs n, K' p.1.1 p.1.2 *
          (spinPair p.1.1 p.1.2 σ * spinPair p.1.1 p.1.2 τ) =
        β ^ 2 * ∑ p : Pairs n, K' p.1.1 p.1.2 *
          (1 - spinPair p.1.1 p.1.2 σ * spinPair p.1.1 p.1.2 τ) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have hge : 0 ≤ β ^ 2 * ∑ p : Pairs n, K' p.1.1 p.1.2 *
        (1 - spinPair p.1.1 p.1.2 σ * spinPair p.1.1 p.1.2 τ) := by positivity
    linarith
  -- the Hamiltonian for `K + K'` has the covariance of the sum of the two
  have hsame : freeEnergy (coef (K + K') β) (fieldOff h) =
      freeEnergy (coefSum K K' β) (fieldOff h) := by
    have hcov (σ τ : Fin n → Bool) :
        cov (coef (K + K') β) σ τ = cov (coefSum K K' β) σ τ := by
      rw [cov_coefSum, cov_coef _ hKK', cov_coef _ hK, cov_coef _ hK', ← mul_add,
        ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by rw [Matrix.add_apply]; ring
    have h0 := gauss_interp_abs_le (coef (K + K') β) (coefSum K K' β) (fieldOff h) 0
      fun σ τ => by simp [gap, hcov]
    rw [zero_div] at h0
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  rw [pressure_eq, pressure_eq, hsame]
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (Nat.cast_nonneg n))

end SpinGlassHighDim
