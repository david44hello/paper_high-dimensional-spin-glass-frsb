-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.DisorderChaos

/-! # Uniform local disorder chaos -/

@[expose] public section
namespace SpinGlassHighDim
open MeasureTheory

/-- The local limit in Theorem 6.1. The window and variance kernels may
have different maximum entries, both bounded by the same threshold. -/
theorem thm_6_1_local_limit_proof {β : ℝ} (hβ : 0 < β) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (K T : Matrix (Fin n) (Fin n) ℝ),
      IsStochSymm K → (∀ i j, K i j ≤ b) →
      (∀ i j, 0 ≤ T i j) → (∀ i, ∑ j, T i j = 1) → (∀ i j, T i j ≤ b) →
      ∀ x : Fin n, |∫ g, ∫ g', gibbsCross K β 0 g (corrDisorder ρ g g')
          (fun σ τ => overlapField T σ τ x ^ 2)
        ∂(stdGaussian (Pairs n)) ∂(stdGaussian (Pairs n))| ≤ ε := by
  obtain ⟨δ, hδ, hpoint⟩ := thm_6_1_proof hβ hρ (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), ?_⟩
  intro n K T hK hk ht hr hm x
  rw [abs_of_nonneg]
  · have hu := thm_6_1_local_proof K T β ρ (ε / 2) (ε / 2) ht hr
      (fun i j => (hm i j).trans (min_le_right _ _)) (half_pos hε).le
      (hpoint n K hK (fun i j => (hk i j).trans (min_le_left _ _))) x
    exact hu.trans_eq (add_halves ε)
  · refine integral_nonneg fun g => integral_nonneg fun g' => ?_
    unfold gibbsCross
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (mul_nonneg (KernelFacts_partitionFn_pos ..).le (KernelFacts_partitionFn_pos ..).le)

end SpinGlassHighDim
