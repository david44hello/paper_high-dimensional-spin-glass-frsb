-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Model
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Walk-mixture kernels, non-vacuity witnesses, and a local overlap bound

* Powers of a symmetric nonnegative stochastic matrix `S` are symmetric nonnegative stochastic,
  and if every entry of `S` is at most `b` then so is every entry of `S^j` for `j ≥ 1`.
  Consequently the walk mixture `J = ∑_j a_j S^j` of the normalized adjacency matrix `S = A/D`
  of a simple `D`-regular graph is symmetric, nonnegative and stochastic with entries `≤ 1/D`.
* The equal two- and three-step mixture `½ (S² + S³)` is admissible, with nonnegative symbol
  `½ t² (1 + t)` on `[-1, 1]`.
* Complete graphs `K_{k+1}` are `k`-regular, giving regular graphs of unbounded degree.
* For a nonnegative stochastic `T` with entries `≤ b_T`, the two-system average of the squared
  local overlap field `((T q)_x)²` expands as `∑_{y,z} T_xy T_xz ⟨σ_y σ_z⟩₁ ⟨σ_y σ_z⟩₂`; the
  diagonal contributes at most `b_T` and the off-diagonal part at most `c`.
-/

@[expose] public section

namespace SpinGlassHighDim

open MeasureTheory Filter Topology

/-! ## Powers of symmetric nonnegative stochastic matrices -/

section Powers

variable {n : ℕ}

theorem KernelFacts_pow_symm {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (j : ℕ)
    (x y : Fin n) : (S ^ j) x y = (S ^ j) y x :=
  (hS.pow j).apply y x

theorem KernelFacts_pow_nonneg {S : Matrix (Fin n) (Fin n) ℝ} (hS : ∀ i j, 0 ≤ S i j) :
    ∀ (j : ℕ) (x y : Fin n), 0 ≤ (S ^ j) x y
  | 0, x, y => by
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | j + 1, x, y => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (KernelFacts_pow_nonneg hS j x z) (hS z y)

theorem KernelFacts_pow_row {S : Matrix (Fin n) (Fin n) ℝ} (hS : ∀ i, ∑ j, S i j = 1) :
    ∀ (j : ℕ) (x : Fin n), ∑ y, (S ^ j) x y = 1
  | 0, x => by
    simp [Matrix.one_apply]
  | j + 1, x => by
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hS, mul_one]
    exact KernelFacts_pow_row hS j x

theorem KernelFacts_pow_le {S : Matrix (Fin n) (Fin n) ℝ} {b : ℝ} (hsymm : S.IsSymm)
    (hS : ∀ i j, 0 ≤ S i j) (hrow : ∀ i, ∑ j, S i j = 1) (hb : ∀ i j, S i j ≤ b)
    (j : ℕ) (x y : Fin n) : (S ^ (j + 1)) x y ≤ b := by
  rw [pow_succ', Matrix.mul_apply]
  calc ∑ z, S x z * (S ^ j) z y ≤ ∑ z, b * (S ^ j) z y :=
        Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_right (hb x z) (KernelFacts_pow_nonneg hS j z y)
    _ = b * ∑ z, (S ^ j) y z := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by rw [KernelFacts_pow_symm hsymm j z y]
    _ = b := by rw [KernelFacts_pow_row hrow j y, mul_one]

end Powers

/-! ## Walk mixtures -/

section Mixture

variable {n : ℕ}

theorem KernelFacts_mixture_apply (w : WalkWeights) (S : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n) :
    walkMixture w S x y = ∑ j ∈ Finset.range (w.r + 1), w.a j * (S ^ j) x y := by
  simp [walkMixture, Matrix.sum_apply]

theorem KernelFacts_mixture_stoch (w : WalkWeights) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsStochSymm S) : IsStochSymm (walkMixture w S) := by
  obtain ⟨hsymm, hnn, hrow⟩ := hS
  refine ⟨Matrix.IsSymm.ext_iff.mpr fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · rw [KernelFacts_mixture_apply, KernelFacts_mixture_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [KernelFacts_pow_symm hsymm j y x]
  · rw [KernelFacts_mixture_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (w.nonneg j) (KernelFacts_pow_nonneg hnn j x y)
  · simp_rw [KernelFacts_mixture_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, KernelFacts_pow_row hrow, mul_one]
    exact w.sum_eq

theorem KernelFacts_mixture_le (w : WalkWeights) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsStochSymm S) {b : ℝ} (hb : ∀ i j, S i j ≤ b) (x y : Fin n) :
    walkMixture w S x y ≤ b := by
  obtain ⟨hsymm, hnn, hrow⟩ := hS
  rw [KernelFacts_mixture_apply]
  calc ∑ j ∈ Finset.range (w.r + 1), w.a j * (S ^ j) x y
      ≤ ∑ j ∈ Finset.range (w.r + 1), w.a j * b := by
        refine Finset.sum_le_sum fun j _ => ?_
        rcases j with _ | j
        · simp [w.zero_eq]
        · exact mul_le_mul_of_nonneg_left (KernelFacts_pow_le hsymm hnn hrow hb j x y)
            (w.nonneg _)
    _ = b := by rw [← Finset.sum_mul, w.sum_eq, one_mul]

end Mixture

/-! ## The walk matrix of a regular graph -/

section Walk

variable {n : ℕ}

theorem KernelFacts_walk_le {D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : Fin n) : walkMatrix G D x y ≤ (D : ℝ)⁻¹ := by
  unfold walkMatrix
  split_ifs
  · exact le_rfl
  · positivity

theorem KernelFacts_walk_stoch {D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree D) (hD : 0 < D) : IsStochSymm (walkMatrix G D) := by
  refine ⟨Matrix.IsSymm.ext_iff.mpr fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · simp [walkMatrix, G.adj_comm y x]
  · unfold walkMatrix
    split_ifs <;> positivity
  · have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    simp only [walkMatrix]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      ← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree, hreg x]
    field_simp

/-- On a simple `D`-regular graph (`D ≥ 1`), the walk mixture `J = ∑_j a_j S^j` is symmetric,
nonnegative and stochastic, with every entry (diagonal included) at most `1/D`. -/
theorem sec_3_1_kernel_proof {n D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree D) (hD : 0 < D) (w : WalkWeights) :
    IsStochSymm (walkMixture w (walkMatrix G D)) ∧
      ∀ x y, walkMixture w (walkMatrix G D) x y ≤ (D : ℝ)⁻¹ :=
  ⟨KernelFacts_mixture_stoch w (KernelFacts_walk_stoch G hreg hD),
    KernelFacts_mixture_le w (KernelFacts_walk_stoch G hreg hD) (KernelFacts_walk_le G)⟩

end Walk

/-! ## Non-vacuity witnesses -/

/-- The equal two- and three-step mixture `J = ½ (S² + S³)` is admissible, with nonnegative
symbol `Ĵ(λ) = ½ λ² (1 + λ)` on `[-1, 1]`. -/
theorem sec_1_2_half_mixture_proof : ∃ w : WalkWeights, w.r = 3 ∧ w.a 2 = 1 / 2 ∧
    w.a 3 = 1 / 2 ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ w.symbol t := by
  refine ⟨{ r := 3
            a := fun j => if j = 2 ∨ j = 3 then 1 / 2 else 0
            nonneg := fun j => by split_ifs <;> norm_num
            zero_eq := by norm_num
            one_eq := by norm_num
            two_pos := by norm_num
            three_pos := by norm_num
            support := fun j hj => by
              have hj2 : j ≠ 2 := by omega
              have hj3 : j ≠ 3 := by omega
              simp [hj2, hj3]
            sum_eq := by norm_num [Finset.sum_range_succ] }, rfl, by norm_num, by norm_num, ?_⟩
  intro t ht
  obtain ⟨ht1, -⟩ := ht
  simp only [WalkWeights.symbol, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  nlinarith [mul_nonneg (sq_nonneg t) (by linarith : (0 : ℝ) ≤ 1 + t)]

/-- Complete graphs `K_{k+1}` are `k`-regular, so simple regular graphs of unbounded degree exist
on nonempty vertex sets. -/
theorem sec_3_regular_sequence_proof : ∃ (n D : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k)))
    (_ : ∀ k, DecidableRel (G k).Adj), (∀ k, 0 < n k) ∧ (∀ k, (G k).IsRegularOfDegree (D k)) ∧
      Tendsto D atTop atTop := by
  refine ⟨fun k => k + 1, fun k => k, fun _ => ⊤, fun _ => inferInstance, fun k => k.succ_pos,
    fun k => ?_, tendsto_id⟩
  simpa using SimpleGraph.IsRegularOfDegree.top (V := Fin (k + 1))

/-! ## Gibbs averages: positivity, bounds, measurability -/

section Gibbs

variable {n : ℕ}

theorem KernelFacts_partitionFn_pos (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (g : Pairs n → ℝ) : 0 < partitionFn K β h g :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem KernelFacts_spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> norm_num [spin]

theorem KernelFacts_abs_spinPair (y z : Fin n) (σ : Fin n → Bool) : |spinPair y z σ| = 1 := by
  unfold spinPair
  rw [abs_mul]
  cases σ y <;> cases σ z <;> norm_num [spin]

theorem KernelFacts_gibbs_abs_le (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) (g : Pairs n → ℝ)
    (f : (Fin n → Bool) → ℝ) (hf : ∀ σ, |f σ| ≤ 1) : |gibbs K β h g f| ≤ 1 := by
  have hZ := KernelFacts_partitionFn_pos K β h g
  unfold gibbs
  rw [abs_div, abs_of_pos hZ, div_le_one hZ]
  calc |∑ σ, Real.exp (energy K β h g σ) * f σ|
      ≤ ∑ σ, |Real.exp (energy K β h g σ) * f σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, Real.exp (energy K β h g σ) := Finset.sum_le_sum fun σ _ => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (hf σ)
    _ = partitionFn K β h g := rfl

theorem KernelFacts_gibbs_spinPair_abs_le (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (g : Pairs n → ℝ) (y z : Fin n) : |gibbs K β h g (spinPair y z)| ≤ 1 :=
  KernelFacts_gibbs_abs_le K β h g _ fun σ => (KernelFacts_abs_spinPair y z σ).le

theorem KernelFacts_gibbs_spinPair_self (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (g : Pairs n → ℝ) (y : Fin n) : gibbs K β h g (spinPair y y) = 1 := by
  have hZ := KernelFacts_partitionFn_pos K β h g
  unfold gibbs
  simp only [spinPair, KernelFacts_spin_mul_self, mul_one]
  exact div_self hZ.ne'

theorem KernelFacts_gibbs_measurable (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (f : (Fin n → Bool) → ℝ) : Measurable fun g : Pairs n → ℝ => gibbs K β h g f := by
  unfold gibbs partitionFn energy ham
  fun_prop

theorem KernelFacts_corr_measurable (ρ : ℝ) :
    Measurable fun p : (Pairs n → ℝ) × (Pairs n → ℝ) => corrDisorder ρ p.1 p.2 := by
  unfold corrDisorder
  fun_prop

theorem KernelFacts_corr_measurable_right (ρ : ℝ) (g : Pairs n → ℝ) :
    Measurable fun g' : Pairs n → ℝ => corrDisorder ρ g g' := by
  unfold corrDisorder
  fun_prop

end Gibbs

/-! ## The two-system average of the squared overlap field -/

section Cross

variable {n : ℕ}

theorem KernelFacts_overlapField_sq (T : Matrix (Fin n) (Fin n) ℝ) (σ τ : Fin n → Bool)
    (x : Fin n) :
    overlapField T σ τ x ^ 2 =
      ∑ y, ∑ z, T x y * T x z * (spinPair y z σ * spinPair y z τ) := by
  rw [sq, overlapField, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  simp only [overlap, spinPair]
  ring

theorem KernelFacts_gibbsCross_sum {ι : Type} (s : Finset ι) (K : Matrix (Fin n) (Fin n) ℝ)
    (β h : ℝ) (g₁ g₂ : Pairs n → ℝ) (F : ι → (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    gibbsCross K β h g₁ g₂ (fun σ τ => ∑ i ∈ s, F i σ τ) =
      ∑ i ∈ s, gibbsCross K β h g₁ g₂ (F i) := by
  unfold gibbsCross
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun σ _ => Finset.sum_comm).trans Finset.sum_comm

theorem KernelFacts_gibbsCross_prod (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (g₁ g₂ : Pairs n → ℝ) (a : ℝ) (A B : (Fin n → Bool) → ℝ) :
    gibbsCross K β h g₁ g₂ (fun σ τ => a * (A σ * B τ)) =
      a * (gibbs K β h g₁ A * gibbs K β h g₂ B) := by
  unfold gibbsCross gibbs
  rw [div_mul_div_comm, Finset.sum_mul_sum, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

theorem KernelFacts_gibbsCross_eq (K T : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (g₁ g₂ : Pairs n → ℝ) (x : Fin n) :
    gibbsCross K β h g₁ g₂ (fun σ τ => overlapField T σ τ x ^ 2) =
      ∑ y, ∑ z, T x y * T x z *
        (gibbs K β h g₁ (spinPair y z) * gibbs K β h g₂ (spinPair y z)) := by
  simp_rw [KernelFacts_overlapField_sq]
  rw [KernelFacts_gibbsCross_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [KernelFacts_gibbsCross_sum]
  exact Finset.sum_congr rfl fun z _ => KernelFacts_gibbsCross_prod K β h g₁ g₂ _ _ _

end Cross

/-! ## Integration against the coupled disorder -/

section Integrate

variable {n : ℕ}

theorem KernelFacts_stdGaussian_prob : IsProbabilityMeasure (stdGaussian (Pairs n)) := by
  unfold stdGaussian
  infer_instance

/-- The single-system correlation for disorder `g` times the one for the coupled disorder. -/
noncomputable def KernelFacts_corrProd (K : Matrix (Fin n) (Fin n) ℝ) (β ρ : ℝ) (y z : Fin n)
    (p : (Pairs n → ℝ) × (Pairs n → ℝ)) : ℝ :=
  gibbs K β 0 p.1 (spinPair y z) * gibbs K β 0 (corrDisorder ρ p.1 p.2) (spinPair y z)

theorem KernelFacts_corrProd_measurable (K : Matrix (Fin n) (Fin n) ℝ) (β ρ : ℝ)
    (y z : Fin n) : Measurable (KernelFacts_corrProd K β ρ y z) :=
  ((KernelFacts_gibbs_measurable K β 0 _).comp measurable_fst).mul
    ((KernelFacts_gibbs_measurable K β 0 _).comp (KernelFacts_corr_measurable ρ))

theorem KernelFacts_corrProd_norm_le (K : Matrix (Fin n) (Fin n) ℝ) (β ρ : ℝ) (y z : Fin n)
    (p : (Pairs n → ℝ) × (Pairs n → ℝ)) : ‖KernelFacts_corrProd K β ρ y z p‖ ≤ 1 := by
  rw [Real.norm_eq_abs, KernelFacts_corrProd, abs_mul]
  exact (mul_le_mul (KernelFacts_gibbs_spinPair_abs_le K β 0 _ y z)
    (KernelFacts_gibbs_spinPair_abs_le K β 0 _ y z) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

theorem KernelFacts_inner_integrable (K : Matrix (Fin n) (Fin n) ℝ) (β ρ : ℝ) (y z : Fin n)
    (g : Pairs n → ℝ) :
    Integrable (fun g' => gibbs K β 0 g (spinPair y z) *
      gibbs K β 0 (corrDisorder ρ g g') (spinPair y z)) (stdGaussian (Pairs n)) := by
  have := KernelFacts_stdGaussian_prob (n := n)
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun g' => KernelFacts_corrProd_norm_le K β ρ y z (g, g'))
  exact ((KernelFacts_corrProd_measurable K β ρ y z).comp measurable_prodMk_left).aestronglyMeasurable

theorem KernelFacts_outer_integrable (K : Matrix (Fin n) (Fin n) ℝ) (β ρ : ℝ) (y z : Fin n) :
    Integrable (fun g => ∫ g', gibbs K β 0 g (spinPair y z) *
      gibbs K β 0 (corrDisorder ρ g g') (spinPair y z) ∂(stdGaussian (Pairs n)))
      (stdGaussian (Pairs n)) := by
  have := KernelFacts_stdGaussian_prob (n := n)
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun g => ?_)
  · exact ((KernelFacts_corrProd_measurable K β ρ y z).stronglyMeasurable.integral_prod_right'
      (ν := stdGaussian (Pairs n))).aestronglyMeasurable
  · have := norm_integral_le_of_norm_le_const (μ := stdGaussian (Pairs n))
      (ae_of_all _ fun g' => KernelFacts_corrProd_norm_le K β ρ y z (g, g'))
    simpa [KernelFacts_corrProd] using this

theorem KernelFacts_double_integral_eq (K T : Matrix (Fin n) (Fin n) ℝ) (β ρ : ℝ) (x : Fin n) :
    ∫ g, ∫ g', gibbsCross K β 0 g (corrDisorder ρ g g') (fun σ τ => overlapField T σ τ x ^ 2)
      ∂(stdGaussian (Pairs n)) ∂(stdGaussian (Pairs n)) =
    ∑ y, ∑ z, T x y * T x z * ∫ g, ∫ g', gibbs K β 0 g (spinPair y z) *
      gibbs K β 0 (corrDisorder ρ g g') (spinPair y z)
        ∂(stdGaussian (Pairs n)) ∂(stdGaussian (Pairs n)) := by
  have hin : ∀ g, ∫ g', gibbsCross K β 0 g (corrDisorder ρ g g')
      (fun σ τ => overlapField T σ τ x ^ 2) ∂(stdGaussian (Pairs n)) =
      ∑ y, ∑ z, T x y * T x z * ∫ g', gibbs K β 0 g (spinPair y z) *
        gibbs K β 0 (corrDisorder ρ g g') (spinPair y z) ∂(stdGaussian (Pairs n)) := by
    intro g
    simp_rw [KernelFacts_gibbsCross_eq]
    rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ =>
      (KernelFacts_inner_integrable K β ρ y z g).const_mul _]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum _ fun z _ => (KernelFacts_inner_integrable K β ρ y z g).const_mul _]
    exact Finset.sum_congr rfl fun z _ => integral_const_mul _ _
  simp_rw [hin]
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ =>
    (KernelFacts_outer_integrable K β ρ y z).const_mul _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun z _ => (KernelFacts_outer_integrable K β ρ y z).const_mul _]
  exact Finset.sum_congr rfl fun z _ => integral_const_mul _ _

theorem KernelFacts_diag_integral (K : Matrix (Fin n) (Fin n) ℝ) (β ρ : ℝ) (y : Fin n) :
    ∫ g, ∫ g', gibbs K β 0 g (spinPair y y) *
      gibbs K β 0 (corrDisorder ρ g g') (spinPair y y)
        ∂(stdGaussian (Pairs n)) ∂(stdGaussian (Pairs n)) = 1 := by
  have := KernelFacts_stdGaussian_prob (n := n)
  simp [KernelFacts_gibbs_spinPair_self]

end Integrate

/-- For nonnegative stochastic `T` with entries `≤ b_T`, if every two-system spin correlation
`|E[⟨σ_y σ_z⟩_{g¹} ⟨σ_y σ_z⟩_{g²}]|` (`y ≠ z`) is at most `c`, then `E⟨((T q¹²)_x)²⟩ ≤ b_T + c`
for `σ¹`, `σ²` drawn independently from the Gibbs measures for the coupled disorders. -/
theorem thm_6_1_local_proof {n : ℕ} (K T : Matrix (Fin n) (Fin n) ℝ) (β ρ bT c : ℝ)
    (hT : ∀ i j, 0 ≤ T i j) (hTrow : ∀ i, ∑ j, T i j = 1) (hTmax : ∀ i j, T i j ≤ bT)
    (hc0 : 0 ≤ c)
    (hc : ∀ y z : Fin n, y ≠ z →
      |∫ g, ∫ g', gibbs K β 0 g (spinPair y z) *
          gibbs K β 0 (corrDisorder ρ g g') (spinPair y z)
        ∂(stdGaussian (Pairs n)) ∂(stdGaussian (Pairs n))| ≤ c)
    (x : Fin n) :
    ∫ g, ∫ g', gibbsCross K β 0 g (corrDisorder ρ g g') (fun σ τ => overlapField T σ τ x ^ 2)
      ∂(stdGaussian (Pairs n)) ∂(stdGaussian (Pairs n)) ≤ bT + c := by
  rw [KernelFacts_double_integral_eq]
  set J : Fin n → Fin n → ℝ := fun y z => ∫ g, ∫ g', gibbs K β 0 g (spinPair y z) *
      gibbs K β 0 (corrDisorder ρ g g') (spinPair y z)
        ∂(stdGaussian (Pairs n)) ∂(stdGaussian (Pairs n)) with hJ
  have hterm : ∀ y z, T x y * T x z * J y z ≤
      (if y = z then T x y * T x z else 0) + c * (T x y * T x z) := by
    intro y z
    have hTT : 0 ≤ T x y * T x z := mul_nonneg (hT x y) (hT x z)
    by_cases hyz : y = z
    · subst hyz
      have h1 : J y y = 1 := KernelFacts_diag_integral K β ρ y
      rw [h1, show (if y = y then T x y * T x y else 0) = T x y * T x y from by simp]
      nlinarith
    · rw [show (if y = z then T x y * T x z else 0) = 0 from by simp [hyz], zero_add, mul_comm c]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hc y z hyz)) hTT
  calc ∑ y, ∑ z, T x y * T x z * J y z
      ≤ ∑ y, ∑ z, ((if y = z then T x y * T x z else 0) + c * (T x y * T x z)) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => hterm y z
    _ = ∑ y, T x y * T x y + c := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          ← Finset.mul_sum, hTrow x, mul_one]
    _ ≤ ∑ y, bT * T x y + c :=
        add_le_add (Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (hTmax x y) (hT x y)) le_rfl
    _ = bT + c := by rw [← Finset.mul_sum, hTrow x, mul_one]

end SpinGlassHighDim
