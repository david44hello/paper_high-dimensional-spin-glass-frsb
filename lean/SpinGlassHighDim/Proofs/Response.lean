-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.Overlap
public import SpinGlassHighDim.Proofs.GaussParts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Gaussian response of a two-spin correlation -/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory Filter Topology
noncomputable section
namespace Spectral
open ProbabilityTheory

variable {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)

local notation "Config" => Fin n → Bool
local notation "Disorder" => Pairs n → ℝ
local notation "γn" => stdGaussian (Pairs n)
abbrev bondCorr (p : Pairs n) (g : Disorder) : ℝ := gibbs K β h g (spinPair p.1.1 p.1.2)
local notation "cor" => bondCorr K β h


theorem sq_spin (a : Bool) : spin a ^ 2 = 1 := by cases a <;> norm_num [spin]
theorem sq_pair (i j : Fin n) (σ : Config) : spinPair i j σ ^ 2 = 1 := by
  simp [spinPair, mul_pow, sq_spin]

theorem corr_sum (p : Pairs n) (g : Disorder) :
    cor p g = ∑ σ, replicaProb K β h g σ * spinPair p.1.1 p.1.2 σ := by
  simp only [bondCorr, gibbs, replicaProb, Finset.sum_div, div_mul_eq_mul_div]

theorem corr_bound (p : Pairs n) (g : Disorder) : ‖cor p g‖ ≤ 1 := by
  rw [corr_sum]
  apply le_trans (norm_sum_le _ _)
  have ha (a : Bool) : |spin a| = 1 := by cases a <;> simp [spin]
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (prob_nn ..), spinPair, ha, mul_one]
  exact (prob_sum ..).le

theorem corr_meas (p : Pairs n) : Measurable (cor p) := by
  change Measurable (fun g => cor p g)
  simp only [bondCorr, gibbs, partitionFn, energy, ham]
  fun_prop

theorem coord_int (p : Pairs n) : Integrable (fun g : Disorder => g p) γn :=
  ((measurePreserving_eval (fun _ : Pairs n => gaussianReal 0 1) p).integrable_comp
    measurable_id.aestronglyMeasurable).mpr ((memLp_id_gaussianReal 1).integrable (by simp))

theorem weighted_corr_int (p : Pairs n) :
    Integrable (fun g => g p * cor p g) γn :=
  (coord_int p).mul_bdd (corr_meas K β h p).aestronglyMeasurable
    (ae_of_all _ fun _ => corr_bound ..)

theorem response_factor (p : Pairs n) :
    0 ≤ 1 - ∫ g, cor p g ^ 2 ∂γn := by
  have : IsProbabilityMeasure γn := by unfold stdGaussian; infer_instance
  refine sub_nonneg.mpr (le_trans (integral_mono_of_nonneg
    (ae_of_all γn (fun g => sq_nonneg (cor p g))) (integrable_const (1 : ℝ))
    (ae_of_all γn fun g => ?_)) ?_)
  · change cor p g ^ 2 ≤ (1 : ℝ)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (by simpa using corr_bound K β h p g)
  · simp

theorem corr_derivative (p : Pairs n) (g : Disorder) (x : ℝ) :
    HasDerivAt (fun y => cor p (Function.update g p y))
      (β * Real.sqrt (K p.1.1 p.1.2) * (1 - cor p (Function.update g p x) ^ 2)) x := by
  let u := fun y => Function.update g p y
  let a := β * Real.sqrt (K p.1.1 p.1.2)
  let s := spinPair p.1.1 p.1.2
  let N := fun y => ∑ σ, Real.exp (energy K β h (u y) σ) * s σ
  let Z := fun y => partitionFn K β h (u y)
  have he (σ : Config) :
      HasDerivAt (fun y => energy K β h (u y) σ) (a * s σ) x := by
    let b := fun q : Pairs n =>
      Real.sqrt (K q.1.1 q.1.2) * g q * spin (σ q.1.1) * spin (σ q.1.2)
    have decomp (y : ℝ) : energy K β h (u y) σ =
        β * (∑ q ∈ Finset.univ.erase p, b q) + h * magnetization σ + (a * s σ) * y := by
      unfold energy ham u
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p), Function.update_self]
      have hb : ∑ q ∈ Finset.univ.erase p, Real.sqrt (K q.1.1 q.1.2) *
          Function.update g p y q * spin (σ q.1.1) * spin (σ q.1.2) =
          ∑ q ∈ Finset.univ.erase p, b q := by
        exact Finset.sum_congr rfl fun q hq => by rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]
      rw [hb]
      unfold a s spinPair
      ring
    simp_rw [decomp]
    simpa using ((hasDerivAt_id' x).const_mul (a * s σ)).const_add
      (β * (∑ q ∈ Finset.univ.erase p, b q) + h * magnetization σ)
  have hdZ : HasDerivAt Z (a * N x) x := by
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => (he σ).exp) using 1
    · rfl
    simp only [N, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hdN : HasDerivAt N (a * Z x) x := by
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ => (he σ).exp.mul_const (s σ)) using 1
    simp only [Z, partitionFn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hs : s σ ^ 2 = 1 := sq_pair ..
    linear_combination -a * Real.exp (energy K β h (u x) σ) * hs
  have hz : Z x ≠ 0 := (Z_pos ..).ne'
  change HasDerivAt (fun y => N y / Z y) (a * (1 - (N x / Z x) ^ 2)) x
  convert hdN.div hdZ hz using 1
  field_simp

theorem gaussian_response (p : Pairs n) :
    (∫ g, g p * cor p g ∂γn) =
      β * Real.sqrt (K p.1.1 p.1.2) * (1 - ∫ g, cor p g ^ 2 ∂γn) := by
  have : IsProbabilityMeasure γn := by unfold stdGaussian; infer_instance
  have hi : Integrable (cor p) γn :=
    (integrable_const (1 : ℝ)).mono' (corr_meas K β h p).aestronglyMeasurable
      (ae_of_all _ fun _ => corr_bound ..)
  have hi2 : Integrable (fun g => cor p g ^ 2) γn := by
    simp only [sq]
    exact hi.mul_bdd hi.aestronglyMeasurable (ae_of_all _ fun _ => corr_bound ..)
  have hi' := (integrable_const (μ := γn) (1 : ℝ)).sub hi2
  rw [GaussParts.product p (cor p)
    (fun g => β * Real.sqrt (K p.1.1 p.1.2) * (1 - cor p g ^ 2))
    (corr_derivative K β h p) hi (hi'.const_mul _) (weighted_corr_int K β h p),
    integral_const_mul, integral_sub (integrable_const _) hi2]
  simp

end Spectral
end
end SpinGlassHighDim
