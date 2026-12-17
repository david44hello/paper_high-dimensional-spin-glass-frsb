-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # High-temperature chaos

At the critical point, the pressure formula to the left suffices. For
positive increments the nonnegativity of the mixture moment gives the
opposite support bound. No information about the second temperature is
needed in the estimate. -/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory Filter Topology
noncomputable section

namespace Spectral

theorem high_moment (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    (hSK : ∀ β ∈ Set.Icc (0 : ℝ) 1, parisiSK β 0 = Real.log 2 + β ^ 2 / 4)
    {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k)))
      (walkMixture w (walkMatrix (G k) (D k))) β 0) atTop (𝓝 0) := by
  let J := fun k => walkMixture w (walkMatrix (G k) (D k))
  have hg : HasDerivAt (fun x : ℝ => Real.log 2 + x ^ 2 / 4) (β / 2) β := by
    convert (((hasDerivAt_id' β).pow 2).div_const 4).const_add (Real.log 2) using 1
    ring
  have hv : Tendsto (fun k => β / 2 * (1 - overlapMoment (J k) (J k) β 0))
      atTop (𝓝 (β / 2)) := by
    apply support_limit hg
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hβ)] with b hb
    by_cases h : b ≤ β
    · refine ⟨fun k => pressure (J k) b 0 - pressure (J k) β 0, ?_, ?_⟩
      · rw [← hSK b ⟨le_of_lt hb, h.trans hβ'⟩, ← hSK β ⟨hβ.le, hβ'⟩]
        exact (walk_pressure_limit hP w n D G hn hreg hD (le_of_lt hb) 0).sub
          (walk_pressure_limit hP w n D G hn hreg hD hβ.le 0)
      · filter_upwards [hD.eventually (eventually_gt_atTop 0)] with k hk
        exact temperature_support (J k) β 0 b (sec_3_1_kernel_proof (G k) (hreg k) hk w).1 (hn k)
    · refine ⟨_, tendsto_const_nhds, ?_⟩
      filter_upwards [hD.eventually (eventually_gt_atTop 0)] with k hk
      have hm := moment_nonneg (J k) β 0 (sec_3_1_kernel_proof (G k) (hreg k) hk w).1
      have hbβ := sub_nonneg.mpr (le_of_not_ge h)
      nlinarith only [sq_nonneg (b - β), mul_nonneg hbβ (mul_nonneg hβ.le hm)]
  have ht := (hv.const_mul (2 / β)).const_sub 1
  rw [show 1 - 2 / β * (β / 2) = 0 by field_simp; ring] at ht
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  simp only [J]
  field_simp
  ring

theorem high_test (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    (hSK : ∀ β ∈ Set.Icc (0 : ℝ) 1, parisiSK β 0 = Real.log 2 + β ^ 2 / 4)
    {β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1) {f : ℝ → ℝ}
    (hf : Continuous f) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k)))
      (cfc f (walkMatrix (G k) (D k))) β 0) atTop (𝓝 0) := by
  obtain ⟨hw, hw0, hw1⟩ := symbol_values w
  have hz := vanishing_test hP w n D G hn hreg hD hβ 0
    (f := fun x => f x - w.symbol x) (hf.sub hw) (by simp [hw0, hf0]) (by simp [hw1, hf1])
  have ht := hz.add (high_moment hP w n D G hn hreg hD hSK hβ hβ')
  rw [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  let S := walkMatrix (G k) (D k)
  let J := walkMixture w S
  change spectralState J β 0 (cfc (fun x => f x - w.symbol x) S) +
    spectralState J β 0 J = spectralState J β 0 (cfc f S)
  rw [cfc_sub f w.symbol S hf.continuousOn hw.continuousOn, cfc_symbol w (walk_symm _ _),
    map_sub, sub_add_cancel]

end Spectral
open Spectral

theorem prop_6_3_strong (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    (hSK : ∀ β ∈ Set.Icc (0 : ℝ) 1, parisiSK β 0 = Real.log 2 + β ^ 2 / 4)
    {β₁ β₂ : ℝ} (h₁ : 0 ≤ β₁) (h₁' : β₁ ≤ 1)
    (T : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (hT : (∀ k, T k = walkMatrix (G k) (D k)) ∨
      ∀ k, T k = walkMixture w (walkMatrix (G k) (D k))) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ o, ∫ g, gibbsTemps (walkMixture w (walkMatrix (G k) (D k)))
      β₁ β₂ 0 g (fun σ τ => overlapField (T k) σ τ o ^ 2) ∂(stdGaussian (Pairs (n k))))
      atTop (𝓝 0) := by
  let J := fun k => walkMixture w (walkMatrix (G k) (D k))
  have hK : ∀ᶠ k in atTop, IsStochSymm (T k) ∧ ∀ i j, T k i j ≤ (D k : ℝ)⁻¹ := by
    filter_upwards [hD.eventually (eventually_gt_atTop 0)] with k hk
    rcases hT with hS | hJ
    · rw [hS k]
      exact ⟨KernelFacts_walk_stoch (G k) (hreg k) hk, KernelFacts_walk_le _⟩
    · rw [hJ k]
      exact sec_3_1_kernel_proof (G k) (hreg k) hk w
  have hsmall (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ k in atTop, overlapMoment (J k) (T k ^ 2) β₁ 0 < ε := by
    rcases h₁.eq_or_lt with h0 | hb
    · subst β₁
      filter_upwards [hK, (degree_limit hD).eventually_lt_const he] with k hk hd
      exact (zero_moment_bound (J k) (T k) hk.1 (hn k) hk.2).trans_lt hd
    have ht : Tendsto (fun k => overlapMoment (J k) (T k ^ 2) β₁ 0) atTop (𝓝 0) := by
      rcases hT with hS | hJ
      · have hv := high_test hP w n D G hn hreg hD hSK hb h₁'
          (f := fun x => x ^ 2) (by fun_prop) (by norm_num) (by norm_num)
        refine hv.congr' (Eventually.of_forall fun k => ?_)
        dsimp only [J]
        rw [hS k, cfc_pow_id _ 2 (Matrix.isHermitian_iff_isSymm.mpr
          (walk_symm (G k) (D k))).isSelfAdjoint]
      · obtain ⟨hw, hw0, hw1⟩ := symbol_values w
        have hv := high_test hP w n D G hn hreg hD hSK hb h₁'
          (f := fun x => w.symbol x ^ 2) (hw.pow 2) (by simp [hw0]) (by simp [hw1])
        refine hv.congr' (Eventually.of_forall fun k => ?_)
        dsimp only [J]
        have hs := walk_symm (G k) (D k)
        rw [hJ k, cfc_pow w.symbol 2 _ hw.continuousOn
          (Matrix.isHermitian_iff_isSymm.mpr hs).isSelfAdjoint, cfc_symbol w hs]
    exact ht.eventually_lt_const he
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [hK, hsmall (ε ^ 2) (sq_pos_of_pos he)] with k hk hm
  change dist (mixedMean (J k) (T k) β₁ β₂) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mixed_nonneg ..)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * ε by positivity)
  exact (mixed_bound (J k) (T k) β₁ β₂ hk.1 (hn k) ε).trans_lt (by linarith)

theorem prop_6_3_proof (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    (hSK : ∀ β ∈ Set.Icc (0 : ℝ) 1, parisiSK β 0 = Real.log 2 + β ^ 2 / 4)
    {β₁ β₂ : ℝ} (h₁ : 0 ≤ β₁) (h₁' : β₁ ≤ 1) (_h₁₂ : β₁ < β₂)
    (_hdiff : β₁ = 1 → DifferentiableAt ℝ (fun b => parisiSK b 0) 1)
    (T : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (hT : (∀ k, T k = walkMatrix (G k) (D k)) ∨
      ∀ k, T k = walkMixture w (walkMatrix (G k) (D k))) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ o, ∫ g, gibbsTemps (walkMixture w (walkMatrix (G k) (D k)))
      β₁ β₂ 0 g (fun σ τ => overlapField (T k) σ τ o ^ 2) ∂(stdGaussian (Pairs (n k))))
      atTop (𝓝 0) := by
  exact prop_6_3_strong hP w n D G hn hreg hD hSK h₁ h₁' T hT

end
end SpinGlassHighDim
