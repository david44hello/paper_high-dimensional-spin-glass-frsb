-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.Tangent
public import SpinGlassHighDim.Proofs.KernelFacts
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pressure limits and identification of the walk-mixture moment -/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory Filter Topology
noncomputable section

namespace Spectral

/-- A sequence of supporting slopes converges once its upper bounds on
the two sides converge to the increments of a differentiable function. -/
theorem support_limit {v : ℕ → ℝ} {g : ℝ → ℝ} {x d : ℝ}
    (hg : HasDerivAt g d x)
    (hu : ∀ᶠ y in 𝓝[≠] x, ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 (g y - g x)) ∧
      ∀ᶠ k in atTop, (y - x) * v k ≤ z k) :
    Tendsto v atTop (𝓝 d) := by
  have hsec := hasDerivAt_iff_tendsto_slope.mp hg
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨y, hy, hs, z, hz, hv⟩ := ((show ∀ᶠ y in 𝓝[<] x, y < x from self_mem_nhdsWithin).and
      (((hsec.eventually_const_lt ha).and hu).filter_mono (nhdsLT_le_nhdsNE x))).exists
    rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hy)] at hs
    filter_upwards [hz.eventually_lt_const hs, hv] with k hk hk'
    rw [mul_comm a] at hk
    exact lt_of_not_ge fun ha' =>
      (hk'.trans_lt hk).not_ge (mul_le_mul_of_nonpos_left ha' (sub_neg.mpr hy).le)
  · intro a ha
    obtain ⟨y, hy, hs, z, hz, hv⟩ := ((show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin).and
      (((hsec.eventually_lt_const ha).and hu).filter_mono (nhdsGT_le_nhdsNE x))).exists
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hy)] at hs
    filter_upwards [hz.eventually_lt_const hs, hv] with k hk hk'
    rw [mul_comm (y - x)] at hk'
    exact lt_of_mul_lt_mul_right (hk'.trans_lt hk) (sub_pos.mpr hy).le

theorem pressure_limit (hP : UniformParisiPressure) {n : ℕ → ℕ}
    (hn : ∀ k, 0 < n k) (A : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (hA : ∀ᶠ k in atTop, IsStochSymm (A k))
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hmax : ∀ᶠ k in atTop, ∀ i j, A k i j ≤ b k)
    {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) :
    Tendsto (fun k => pressure (A k) β h) atTop (𝓝 (parisiSK β h)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨δ, hδ, hclose⟩ := hP {(β, h)} isCompact_singleton
    (by rintro p (rfl : p = (β, h)); exact hβ) (ε / 2) (half_pos he)
  filter_upwards [hb.eventually_lt_const hδ, hA, hmax] with k hk hs hm
  rw [Real.dist_eq]
  exact (hclose _ (A k) (hn k) hs (fun i j => (hm i j).trans hk.le) (β, h)
    (Set.mem_singleton _)).trans_lt (half_lt_self he)

theorem degree_limit {D : ℕ → ℕ} (hD : Tendsto D atTop atTop) :
    Tendsto (fun k => (D k : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hD)

theorem walk_pressure_limit (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) :
    Tendsto (fun k => pressure (walkMixture w (walkMatrix (G k) (D k))) β h)
      atTop (𝓝 (parisiSK β h)) := by
  apply pressure_limit hP hn _ _ (degree_limit hD) _ hβ h
  · filter_upwards [hD.eventually (eventually_gt_atTop 0)] with k hk
    exact (sec_3_1_kernel_proof (G k) (hreg k) hk w).1
  · filter_upwards [hD.eventually (eventually_gt_atTop 0)] with k hk
    exact (sec_3_1_kernel_proof (G k) (hreg k) hk w).2

end Spectral
open Spectral

theorem lemma_3_1_proof (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (hdiff : DifferentiableAt ℝ (fun b => parisiSK b h) β) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k)))
      (walkMixture w (walkMatrix (G k) (D k))) β h) atTop (𝓝 (parisiM β h)) := by
  let J := fun k => walkMixture w (walkMatrix (G k) (D k))
  have hv : Tendsto (fun k => β / 2 * (1 - overlapMoment (J k) (J k) β h))
      atTop (𝓝 (deriv (fun b => parisiSK b h) β)) := by
    apply support_limit hdiff.hasDerivAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hβ)] with b hb
    refine ⟨fun k => pressure (J k) b h - pressure (J k) β h, ?_, ?_⟩
    · exact (walk_pressure_limit hP w n D G hn hreg hD (le_of_lt hb) h).sub
        (walk_pressure_limit hP w n D G hn hreg hD hβ.le h)
    · filter_upwards [hD.eventually (eventually_gt_atTop 0)] with k hk
      exact temperature_support (J k) β h b (sec_3_1_kernel_proof (G k) (hreg k) hk w).1 (hn k)
  refine ((hv.const_mul (2 / β)).const_sub 1).congr' (Eventually.of_forall ?_)
  intro k
  simp only [J]
  field_simp
  ring

end
end SpinGlassHighDim
