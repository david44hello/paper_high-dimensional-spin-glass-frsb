-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Supporting planes for the expected pressure in the Gaussian amplitudes

The logarithmic partition function lies above the affine functional obtained
by averaging the change of energy in the original Gibbs law. After Gaussian
integration by parts this gives the required one-sided estimate even when
some variance entries vanish. -/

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
local notation "cor" => bondCorr K β h


variable (B : Matrix (Fin n) (Fin n) ℝ) (b : ℝ)

def amplitudeDiff (p : Pairs n) :=
  b * Real.sqrt (B p.1.1 p.1.2) - β * Real.sqrt (K p.1.1 p.1.2)

def gain (g : Disorder) :=
  ∑ p, amplitudeDiff K β B b p * (g p * cor p g)

theorem gain_eq (g : Disorder) :
    gain K β h B b g = ∑ σ, replicaProb K β h g σ *
      (energy B b h g σ - energy K β h g σ) := by
  have he (σ : Config) : energy B b h g σ - energy K β h g σ =
      ∑ p : Pairs n, amplitudeDiff K β B b p * (g p * spinPair p.1.1 p.1.2 σ) := by
    simp only [energy, add_sub_add_right_eq_sub, ham, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold amplitudeDiff spinPair; ring
  simp only [gain, corr_sum, he, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem gain_integrable : Integrable (gain K β h B b) γn :=
  integrable_finsetSum _ fun p _ => (weighted_corr_int K β h p).const_mul _

theorem log_support (g : Disorder) :
    gain K β h B b g ≤ Real.log (partitionFn B b h g) - Real.log (partitionFn K β h g) := by
  let L := Real.log (partitionFn B b h g) - Real.log (partitionFn K β h g)
  have haux (σ : Config) : replicaProb K β h g σ *
      (energy B b h g σ - energy K β h g σ - L + 1) ≤ replicaProb B b h g σ := by
    apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (prob_nn ..))
    unfold replicaProb L
    rw [Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log (Z_pos ..),
      Real.exp_log (Z_pos ..)]
    exact le_of_eq (by field_simp [(Real.exp_pos (energy K β h g σ)).ne',
      (Z_pos K β h g).ne', (Z_pos B b h g).ne'])
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => haux σ)
  simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, prob_sum, one_mul] at ht
  rw [gain_eq]
  simp only [mul_sub, Finset.sum_sub_distrib]
  change _ ≤ L
  linarith

theorem log_integrable :
    Integrable (fun g => Real.log (partitionFn K β h g)) γn := by
  have : IsProbabilityMeasure γn := by unfold stdGaussian; infer_instance
  let r := Real.log (∑ σ : Config, Real.exp (h * magnetization σ))
  have hz (g : Disorder) : Real.log (partitionFn K 0 h g) = r := by
    simp [partitionFn, energy, r]
  have hm : Measurable (fun g => Real.log (partitionFn K β h g)) := by
    unfold partitionFn energy ham
    fun_prop
  refine integrable_of_le_of_le hm.aestronglyMeasurable ?_ ?_
    ((gain_integrable K 0 h K β).add (integrable_const r))
    ((integrable_const r).sub (gain_integrable K β h K 0))
  · exact ae_of_all _ fun g => by
      have hg := log_support K 0 h K β g
      rw [hz] at hg
      exact le_sub_iff_add_le.mp hg
  · exact ae_of_all _ fun g => by
      have hg := log_support K β h K 0 g
      rw [hz] at hg
      exact le_sub_comm.mp hg

theorem pressure_tangent :
    (n : ℝ)⁻¹ * ∑ p, amplitudeDiff K β B b p * (β * Real.sqrt (K p.1.1 p.1.2) *
      (1 - ∫ g, cor p g ^ 2 ∂γn)) ≤ pressure B b h - pressure K β h := by
  have hi := integral_mono (gain_integrable K β h B b)
    ((log_integrable B b h).sub (log_integrable K β h)) (log_support K β h B b)
  simp only [gain, Pi.sub_apply] at hi
  rw [integral_sub (log_integrable B b h) (log_integrable K β h),
    integral_finsetSum _ (fun p _ => (weighted_corr_int K β h p).const_mul _)] at hi
  simp only [integral_const_mul, gaussian_response] at hi
  unfold pressure
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem scaled_support (s : ℝ) (hs : 0 ≤ s) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsSymm) (r : ℝ) (hr : ∀ i, ∑ j, M i j = r) (hn : 0 < n)
    (hbound : ∀ p : Pairs n, M p.1.1 p.1.2 ≤
      s * amplitudeDiff K β B b p * (β * Real.sqrt (K p.1.1 p.1.2))) :
    (r - overlapMoment K M β h) / 2 ≤ s * (pressure B b h - pressure K β h) := by
  rw [← pair_response K β h M hM r hr hn]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pressure_tangent K β h B b) hs)
  rw [show ∀ a z : ℝ, 2 * a * z / 2 = a * z by intros; ring, mul_left_comm s]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← mul_assoc s, ← mul_assoc (s * _)]
  exact mul_le_mul_of_nonneg_right (hbound p) (response_factor K β h p)

theorem moment_combination (M N : Matrix (Fin n) (Fin n) ℝ) (u v : ℝ) :
    overlapMoment K (u • M + v • N) β h =
      u * overlapMoment K M β h + v * overlapMoment K N β h := by
  simp only [moment_expansion, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
    mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem moment_scale (M : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) :
    overlapMoment K (u • M) β h = u * overlapMoment K M β h := by
  simpa using moment_combination K β h M M u 0

theorem moment_nonneg (hK : IsStochSymm K) : 0 ≤ overlapMoment K K β h := by
  rw [moment_expansion]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hK.2.1 i j) (integral_nonneg (fun _ => sq_nonneg _)))

theorem temperature_support (hK : IsStochSymm K) (hn : 0 < n) :
    (b - β) * (β / 2 * (1 - overlapMoment K K β h)) ≤ pressure K b h - pressure K β h := by
  let a := (b - β) * β
  have hs := scaled_support K β h K b 1 zero_le_one (a • K) (hK.1.smul a) a
    (by intro i; simp [Matrix.smul_apply, ← Finset.mul_sum, hK.2.2]) hn (by
      intro p
      simp only [Matrix.smul_apply, smul_eq_mul, amplitudeDiff, a]
      apply le_of_eq
      linear_combination -(b - β) * β * Real.sq_sqrt (hK.2.1 p.1.1 p.1.2))
  rw [one_mul, moment_scale] at hs
  unfold a at hs
  linarith

end Spectral
end
end SpinGlassHighDim
