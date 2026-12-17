-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.WalkEnergy
import Mathlib.Tactic.Ring

/-! # Agreement, walk gradients and spatial variance -/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory Filter Topology
noncomputable section

open Spectral Polynomial

/-- A polynomial vanishing at both atoms needs only the directional moment. -/
theorem Spectral.poly_zero (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (p : Polynomial ℝ) (hp0 : p.eval 0 = 0) (hp1 : p.eval 1 = 0) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k)))
      (aeval (walkMatrix (G k) (D k)) p) β h) atTop (𝓝 0) := by
  have ht := vanishing_test hP w n D G hn hreg hD hβ h p.continuous hp0 hp1
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  rw [cfc_polynomial p _ (Matrix.isHermitian_iff_isSymm.mpr (walk_symm (G k) (D k))).isSelfAdjoint]

/-- Agreement uses only the pressure limit, without its derivative. -/
theorem cor_3_6_1_strong (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ)
    (f : Polynomial ℝ) (hf0 : f.eval 0 = 0) (hf1 : f.eval 1 = 1) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * annealed2 (walkMixture w (walkMatrix (G k) (D k))) β h
      (fun σ τ => ∑ x, (overlapField (walkMatrix (G k) (D k)) σ τ x -
        overlapField (Polynomial.aeval (walkMatrix (G k) (D k)) f) σ τ x) ^ 2))
      atTop (𝓝 0) := by
  have ht := poly_zero hP w n D G hn hreg hD hβ h ((X - f) ^ 2)
    (by simp [hf0]) (by simp [hf1])
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  have hs := walk_symm (G k) (D k)
  simp only [map_pow, map_sub, aeval_X, overlapMoment, field_difference hs (poly_symm hs f)]

/-- The walk-gradient limit holds for signed polynomial coefficients as well. -/
theorem cor_3_6_2_strong (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ)
    (f p : Polynomial ℝ) (hf0 : f.eval 0 = 0)
    (hp1 : p.eval 1 = 1) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ x, ∑ y,
      Polynomial.aeval (walkMatrix (G k) (D k)) p x y *
        annealed2 (walkMixture w (walkMatrix (G k) (D k))) β h
          (fun σ τ => (overlapField (Polynomial.aeval (walkMatrix (G k) (D k)) f) σ τ x -
            overlapField (Polynomial.aeval (walkMatrix (G k) (D k)) f) σ τ y) ^ 2))
      atTop (𝓝 0) := by
  have ht := poly_zero hP w n D G hn hreg hD hβ h (f * (1 - p) * f)
    (by simp [hf0]) (by simp [hp1])
  have ht' := ht.const_mul 2
  rw [mul_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [hD.eventually (eventually_gt_atTop 0)] with k hk
  have hs := KernelFacts_walk_stoch (G k) (hreg k) hk
  have hr (i) := (poly_row hs.2.2 p i).trans hp1
  rw [expected_energy (poly_symm hs.1 p) hr (poly_symm hs.1 f)]
  simp only [map_mul, map_sub, map_one, overlapMoment]
  rw [mul_left_comm]

theorem cor_3_6_1_proof (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (_hdiff : DifferentiableAt ℝ (fun b => parisiSK b h) β)
    (f : Polynomial ℝ) (hf0 : f.eval 0 = 0) (hf1 : f.eval 1 = 1) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * annealed2 (walkMixture w (walkMatrix (G k) (D k))) β h
      (fun σ τ => ∑ x, (overlapField (walkMatrix (G k) (D k)) σ τ x -
        overlapField (Polynomial.aeval (walkMatrix (G k) (D k)) f) σ τ x) ^ 2))
      atTop (𝓝 0) := by
  exact cor_3_6_1_strong hP w n D G hn hreg hD hβ h f hf0 hf1

theorem cor_3_6_2_proof (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (_hdiff : DifferentiableAt ℝ (fun b => parisiSK b h) β)
    (f p : Polynomial ℝ) (hf0 : f.eval 0 = 0) (_hf1 : f.eval 1 = 1)
    (_hp : ∀ i, 0 ≤ p.coeff i) (hp1 : p.eval 1 = 1) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * ∑ x, ∑ y,
      Polynomial.aeval (walkMatrix (G k) (D k)) p x y *
        annealed2 (walkMixture w (walkMatrix (G k) (D k))) β h
          (fun σ τ => (overlapField (Polynomial.aeval (walkMatrix (G k) (D k)) f) σ τ x -
            overlapField (Polynomial.aeval (walkMatrix (G k) (D k)) f) σ τ y) ^ 2))
      atTop (𝓝 0) := by
  exact cor_3_6_2_strong hP w n D G hn hreg hD hβ h f p hf0 hp1

theorem cor_3_6_3_proof (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) (hdiff : DifferentiableAt ℝ (fun b => parisiSK b h) β) :
    Tendsto (fun k => (n k : ℝ)⁻¹ * annealed2 (walkMixture w (walkMatrix (G k) (D k))) β h
        (fun σ τ => ∑ x, (overlapField (walkMatrix (G k) (D k)) σ τ x -
          (n k : ℝ)⁻¹ * ∑ y, overlap σ τ y) ^ 2) -
      (parisiM β h - (n k : ℝ)⁻¹ * annealed2 (walkMixture w (walkMatrix (G k) (D k))) β h
        (fun σ τ => (∑ y, overlap σ τ y) ^ 2) / n k))
      atTop (𝓝 0) := by
  have ht := thm_3_4_poly_proof hP w n D G hn hreg hD hβ h hdiff (X ^ 2) (by simp)
  simp only [eval_pow, eval_X, one_pow, one_mul, map_pow, aeval_X] at ht
  have hu := ht.sub_const (parisiM β h)
  rw [sub_self] at hu
  refine hu.congr' ?_
  filter_upwards [hD.eventually (eventually_gt_atTop 0)] with k hk
  have hs := KernelFacts_walk_stoch (G k) (hreg k) hk
  exact (centered_average hs.1 hs.2.2 (hn k) _ β h _).symm

end
end SpinGlassHighDim
