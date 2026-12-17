-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.Direction
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The averaged spectral state and continuous functions of the walk -/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory Filter Topology
noncomputable section

namespace Spectral
open Set Matrix
open scoped MatrixOrder

variable {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}

theorem spectrum_Icc (hS : IsStochSymm S) : spectrum ℝ S ⊆ Icc (-1) 1 := by
  intro x hx
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hx
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hx
  rw [Metric.mem_closedBall, Real.dist_eq, Finset.sum_erase_eq_sub (Finset.mem_univ i)] at hi
  have hn (j) : ‖S i j‖ = S i j := (Real.norm_eq_abs _).trans (abs_of_nonneg (hS.2.1 i j))
  simp only [hn, hS.2.2] at hi
  exact ⟨by linarith [(abs_le.mp hi).1, hS.2.1 i i], by linarith [(abs_le.mp hi).2]⟩

theorem form_dot (M : Matrix (Fin n) (Fin n) ℝ) (σ τ : Fin n → Bool) :
    overlapForm M σ τ = overlap σ τ ⬝ᵥ (M *ᵥ overlap σ τ) := by
  simp only [overlapForm, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)

def spectralState : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun M := overlapMoment K M β h
  map_add' M N := by simpa using moment_combination K β h M N 1 1
  map_smul' r M := moment_scale K β h M r

theorem state_one (hn : 0 < n) : spectralState K β h 1 = 1 := by
  have he : overlapForm (1 : Matrix (Fin n) (Fin n) ℝ) = fun _ _ => (n : ℝ) := by
    funext σ τ
    rw [form_dot, one_mulVec]
    simp only [dotProduct, ← sq, overlap, mul_pow, sq_spin, one_pow, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (n : ℝ)⁻¹ * replicaAverage K β h (overlapForm 1) = _
  rw [he, average_const, inv_mul_cancel₀ (by positivity)]

theorem state_mono : Monotone (spectralState K β h) := by
  intro A B hab
  rw [← sub_nonneg, ← map_sub]
  have he := average_mono K β h (f := fun _ _ => 0) (g := overlapForm (B - A))
    (fun σ τ => by
      rw [form_dot]
      simpa using (Matrix.le_iff.mp hab).dotProduct_mulVec_nonneg (overlap σ τ))
  rw [average_const] at he
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) he

theorem cfc_symbol (w : WalkWeights) (hs : S.IsSymm) :
    cfc w.symbol S = walkMixture w S := by
  have hsa : IsSelfAdjoint S := (Matrix.isHermitian_iff_isSymm.mpr hs).isSelfAdjoint
  have hfun : w.symbol =
      ∑ j ∈ Finset.range (w.r + 1), (fun t : ℝ => w.a j * t ^ j) := by
    ext t
    simp [WalkWeights.symbol, Finset.sum_apply]
  rw [hfun, cfc_sum _ S _ (by intros; fun_prop)]
  unfold walkMixture
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cfc_const_mul (w.a j) (fun t : ℝ => t ^ j) S, cfc_pow_id S _ hsa]

theorem symbol_values (w : WalkWeights) :
    Continuous w.symbol ∧ w.symbol 0 = 0 ∧ w.symbol 1 = 1 := by
  refine ⟨by unfold WalkWeights.symbol; fun_prop, ?_, by simpa [WalkWeights.symbol] using w.sum_eq⟩
  apply Finset.sum_eq_zero
  intro j _
  by_cases e : j = 0
  · simp [e, w.zero_eq]
  · simp [zero_pow e]

/-- Away from the zero set of the spectral gap the positive minimum on
a compact set absorbs the entire test function. -/
theorem spectral_domination {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (-1 : ℝ) 1, |f x| ≤ ε + C * (x ^ 2 * (1 - x)) := by
  let s := Icc (-1 : ℝ) 1 ∩ {x | ε ≤ |f x|}
  have hs : IsCompact s := isCompact_Icc.of_isClosed_subset
    (hf.abs.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := ε))) inter_subset_left
  by_cases hne : s.Nonempty
  · obtain ⟨a, ha, hmin⟩ := hs.exists_isMinOn hne
      (f := fun x : ℝ => x ^ 2 * (1 - x)) (by fun_prop)
    obtain ⟨b, hb, hmax⟩ := hs.exists_isMaxOn hne (hf.abs.mono inter_subset_left)
    have hfa : ε ≤ |f a| := ha.2
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, hf0, abs_zero] at hfa
      exact he.not_ge hfa
    have ha1 : a < 1 := lt_of_le_of_ne ha.1.2 (by
      intro h
      rw [h, hf1, abs_zero] at hfa
      exact he.not_ge hfa)
    have hp := mul_pos (sq_pos_of_ne_zero ha0) (sub_pos.mpr ha1)
    let C := |f b| / (a ^ 2 * (1 - a))
    have hC : 0 ≤ C := div_nonneg (abs_nonneg _) hp.le
    refine ⟨C, hC, ?_⟩
    intro x hx
    by_cases hfx : ε ≤ |f x|
    · have hmem : x ∈ s := ⟨hx, hfx⟩
      exact (hmax hmem).trans (le_add_of_nonneg_of_le he.le
        (calc
          |f b| = C * (a ^ 2 * (1 - a)) := (div_mul_cancel₀ _ hp.ne').symm
          _ ≤ C * (x ^ 2 * (1 - x)) := mul_le_mul_of_nonneg_left (hmin hmem) hC))
    · exact (le_of_not_ge hfx).trans (le_add_of_nonneg_right
        (mul_nonneg hC (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.2))))
  · refine ⟨0, le_rfl, ?_⟩
    intro x hx
    rw [zero_mul, add_zero]
    exact le_of_not_ge (fun h => hne ⟨x, hx, h⟩)

theorem state_estimate (hn : 0 < n) (hS : IsStochSymm S) {f : ℝ → ℝ}
    (hf : Continuous f) {ε C : ℝ}
    (hdom : ∀ x ∈ Icc (-1 : ℝ) 1, |f x| ≤ ε + C * (x ^ 2 * (1 - x))) :
    |spectralState K β h (cfc f S)| ≤
      ε + C * spectralState K β h (S ^ 2 - S ^ 3) := by
  have hsa : IsSelfAdjoint S := (Matrix.isHermitian_iff_isSymm.mpr hS.1).isSelfAdjoint
  let g := fun x : ℝ => ε + C * (x ^ 2 - x ^ 3)
  have hg : Continuous g := by unfold g; fun_prop
  have hd (x) (hx : x ∈ spectrum ℝ S) : |f x| ≤ g x := by
    unfold g
    rw [show x ^ 2 - x ^ 3 = x ^ 2 * (1 - x) by ring]
    exact hdom x (spectrum_Icc hS hx)
  have he : spectralState K β h (cfc g S) =
      ε + C * spectralState K β h (S ^ 2 - S ^ 3) := by
    unfold g
    rw [cfc_const_add ε _ S (by fun_prop) hsa,
      cfc_const_mul C (fun x : ℝ => x ^ 2 - x ^ 3) S,
      cfc_sub (fun x : ℝ => x ^ 2) (fun x : ℝ => x ^ 3) S,
      cfc_pow_id S _ hsa, cfc_pow_id S _ hsa, Algebra.algebraMap_eq_smul_one,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, state_one K β h hn, mul_one]
  rw [← he, abs_le]
  refine ⟨neg_le.mp ?_, ?_⟩
  · rw [← map_neg, ← cfc_neg f S]
    exact state_mono K β h ((cfc_le_iff _ _ S hf.neg.continuousOn hg.continuousOn hsa).mpr
      fun x hx => (neg_le_abs _).trans (hd x hx))
  · exact state_mono K β h ((cfc_le_iff f g S hf.continuousOn hg.continuousOn hsa).mpr
      fun x hx => (le_abs_self _).trans (hd x hx))

end Spectral
end
end SpinGlassHighDim
