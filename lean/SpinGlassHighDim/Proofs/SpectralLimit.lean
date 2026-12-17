-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spectral collapse for walk mixtures -/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory Filter Topology
noncomputable section

namespace Spectral
variable {n D : ℕ}

theorem walk_symm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) :
    (walkMatrix G D).IsSymm := by
  refine Matrix.IsSymm.ext_iff.mpr fun i j => ?_
  simp [walkMatrix, G.adj_comm j i]

theorem mixture_component (w : WalkWeights) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ i j, 0 ≤ S i j) {a : ℕ} (ha : 0 < w.a a) (i j : Fin n) :
    (S ^ a) i j ≤ (w.a a)⁻¹ * walkMixture w S i j := by
  have har : a ≤ w.r := le_of_not_gt fun h => ha.ne' (w.support _ h)
  rw [le_inv_mul_iff₀ ha, KernelFacts_mixture_apply]
  exact Finset.single_le_sum (f := fun k => w.a k * (S ^ k) i j)
    (fun k _ => mul_nonneg (w.nonneg k) (KernelFacts_pow_nonneg hS k i j))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le har))

theorem gap_bound (w : WalkWeights) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ i j, 0 ≤ S i j) (i j : Fin n) :
    |(S ^ 2 - S ^ 3) i j| ≤ ((w.a 2)⁻¹ + (w.a 3)⁻¹) * walkMixture w S i j := by
  rw [Matrix.sub_apply, add_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (KernelFacts_pow_nonneg hS 2 i j),
      abs_of_nonneg (KernelFacts_pow_nonneg hS 3 i j)]
  exact add_le_add (mixture_component w hS w.two_pos i j)
    (mixture_component w hS w.three_pos i j)

theorem gap_limit (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k)))
      ((walkMatrix (G k) (D k)) ^ 2 - (walkMatrix (G k) (D k)) ^ 3) β h)
      atTop (𝓝 0) := by
  let C := (w.a 2)⁻¹ + (w.a 3)⁻¹
  let S := fun k => walkMatrix (G k) (D k)
  have hs (k) := walk_symm (G k) (D k)
  have hnn (k i j) : 0 ≤ S k i j := by unfold S walkMatrix; split_ifs <;> positivity
  have hnul (k) (hk : ¬ 0 < D k) : S k = 0 := by
    ext i j
    simp [S, walkMatrix, Nat.eq_zero_of_not_pos hk]
  refine lemma_3_3_proof hP w n D G hn hreg hD (fun k => S k ^ 2 - S k ^ 3) C
    (fun k => ((hs k).pow 2).sub ((hs k).pow 3)) ?_
    (fun k i j _ => gap_bound w (S k) (hnn k) i j) ?_ hβ h
  · intro k i
    by_cases hk : 0 < D k
    · have hu := (KernelFacts_walk_stoch (G k) (hreg k) hk).2.2
      simp only [S, Matrix.sub_apply, Finset.sum_sub_distrib, KernelFacts_pow_row hu, sub_self]
    · simp [hnul k hk]
  · intro k i
    by_cases hk : 0 < D k
    · rw [div_eq_mul_inv]
      exact (gap_bound w (S k) (hnn k) i i).trans (mul_le_mul_of_nonneg_left
        ((sec_3_1_kernel_proof (G k) (hreg k) hk w).2 i i)
        (add_nonneg (inv_nonneg.mpr w.two_pos.le) (inv_nonneg.mpr w.three_pos.le)))
    · simp [hnul k hk, Nat.eq_zero_of_not_pos hk]

theorem vanishing_test (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k)))
      (cfc f (walkMatrix (G k) (D k))) β h) atTop (𝓝 0) := by
  have hg := gap_limit hP w n D G hn hreg hD hβ h
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨C, -, hC⟩ := spectral_domination hf.continuousOn hf0 hf1 (half_pos he)
  filter_upwards [(hg.const_mul C).eventually_lt_const
    (show C * 0 < ε / 2 by simpa using half_pos he),
    hD.eventually (eventually_gt_atTop 0)] with k hk hpos
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt (state_estimate (walkMixture w (walkMatrix (G k) (D k))) β h
    (hn k) (KernelFacts_walk_stoch (G k) (hreg k) hpos) hf hC)
  exact lt_of_lt_of_eq (add_lt_add_right hk _) (add_halves ε)

end Spectral
open Spectral

theorem thm_3_4_proof (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (hdiff : DifferentiableAt ℝ (fun b => parisiSK b h) β)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k)))
      (cfc φ (walkMatrix (G k) (D k))) β h) atTop
      (𝓝 (parisiM β h * φ 1 + (1 - parisiM β h) * φ 0)) := by
  let f := fun x => φ x - φ 0 - (φ 1 - φ 0) * w.symbol x
  obtain ⟨hw, hw0, hw1⟩ := symbol_values w
  have hz := vanishing_test hP w n D G hn hreg hD hβ h (f := f)
    ((hφ.sub continuous_const).sub (continuous_const.mul hw))
    (by simp [f, hw0]) (by simp [f, hw1])
  have hm := lemma_3_1_proof hP w n D G hn hreg hD hβ h hdiff
  have ht := (hz.add_const (φ 0)).add (hm.const_mul (φ 1 - φ 0))
  rw [show 0 + φ 0 + (φ 1 - φ 0) * parisiM β h =
    parisiM β h * φ 1 + (1 - parisiM β h) * φ 0 by ring] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro k
  let S := walkMatrix (G k) (D k)
  let J := walkMixture w S
  have hS : S.IsSymm := walk_symm ..
  have hsa := (Matrix.isHermitian_iff_isSymm.mpr hS).isSelfAdjoint
  change spectralState J β h (cfc f S) + φ 0 + (φ 1 - φ 0) * spectralState J β h J =
    spectralState J β h (cfc φ S)
  unfold f
  rw [cfc_sub (fun x => φ x - φ 0) (fun x => (φ 1 - φ 0) * w.symbol x) S
        (hφ.sub continuous_const).continuousOn (continuous_const.mul hw).continuousOn,
      cfc_sub φ (fun _ => φ 0) S hφ.continuousOn continuousOn_const,
      cfc_const (φ 0) S hsa, Algebra.algebraMap_eq_smul_one,
      cfc_const_mul (φ 1 - φ 0) w.symbol S hw.continuousOn, cfc_symbol w hS,
      map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, state_one J β h (hn k)]
  unfold J
  ring

theorem thm_3_4_poly_proof (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (hdiff : DifferentiableAt ℝ (fun b => parisiSK b h) β)
    (f : Polynomial ℝ) (hf : f.eval 0 = 0) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k)))
      (Polynomial.aeval (walkMatrix (G k) (D k)) f) β h) atTop
      (𝓝 (f.eval 1 * parisiM β h)) := by
  have ht := thm_3_4_proof hP w n D G hn hreg hD hβ h hdiff _ f.continuous
  rw [hf, mul_zero, add_zero, mul_comm] at ht
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  rw [cfc_polynomial f _ (Matrix.isHermitian_iff_isSymm.mpr (walk_symm (G k) (D k))).isSelfAdjoint]

end
end SpinGlassHighDim
