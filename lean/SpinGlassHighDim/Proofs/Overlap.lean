-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Finite replica averages and the pressure response -/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory Filter Topology
noncomputable section

namespace Spectral

variable {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)

local notation "Config" => Fin n → Bool
local notation "Obs" => (Fin n → Bool) → (Fin n → Bool) → ℝ

def replicaProb (g : Pairs n → ℝ) (σ : Config) : ℝ :=
  Real.exp (energy K β h g σ) / partitionFn K β h g

theorem Z_pos (g : Pairs n → ℝ) : 0 < partitionFn K β h g :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem prob_nn (g : Pairs n → ℝ) (σ : Config) : 0 ≤ replicaProb K β h g σ :=
  div_nonneg (Real.exp_pos _).le (Z_pos ..).le

theorem prob_sum (g : Pairs n → ℝ) : ∑ σ, replicaProb K β h g σ = 1 := by
  unfold replicaProb
  rw [← Finset.sum_div]
  exact div_self (Z_pos K β h g).ne'

theorem prob_bound (g : Pairs n → ℝ) (σ : Config) : ‖replicaProb K β h g σ‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (prob_nn ..), ← prob_sum K β h g]
  exact Finset.single_le_sum (f := replicaProb K β h g) (fun _ _ => prob_nn ..)
    (Finset.mem_univ σ)

theorem prob_meas (σ : Config) : Measurable (fun g => replicaProb K β h g σ) := by
  unfold replicaProb partitionFn energy ham
  fun_prop

theorem replica_expansion (g : Pairs n → ℝ) (f : Obs) :
    gibbs2 K β h g f =
      ∑ σ, ∑ τ, replicaProb K β h g σ * replicaProb K β h g τ * f σ τ := by
  unfold gibbs2 replicaProb
  simp only [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem replica_int (f : Obs) :
    Integrable (fun g => gibbs2 K β h g f) (stdGaussian (Pairs n)) := by
  have : IsProbabilityMeasure (stdGaussian (Pairs n)) := by unfold stdGaussian; infer_instance
  simp_rw [replica_expansion]
  have hi (σ : Config) :
      Integrable (fun g => replicaProb K β h g σ) (stdGaussian (Pairs n)) :=
    (integrable_const (1 : ℝ)).mono' (prob_meas K β h σ).aestronglyMeasurable
      (ae_of_all _ fun _ => prob_bound ..)
  exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ =>
    ((hi σ).mul_bdd (prob_meas K β h τ).aestronglyMeasurable
      (ae_of_all _ fun _ => prob_bound K β h _ τ)).mul_const (f σ τ)

/-- Linearity of the joint average with the two Gibbs draws sharing the disorder. -/
def replicaAverage : Obs →ₗ[ℝ] ℝ where
  toFun := annealed2 K β h
  map_add' f g := by
    unfold annealed2
    rw [← integral_add (replica_int K β h f) (replica_int K β h g)]
    exact integral_congr_ae (ae_of_all _ fun _ => by
      simp only [replica_expansion, Pi.add_apply, mul_add, Finset.sum_add_distrib])
  map_smul' r f := by
    simp only [annealed2, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => by
      simp only [replica_expansion, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem average_const (r : ℝ) : replicaAverage K β h (fun _ _ => r) = r := by
  have : IsProbabilityMeasure (stdGaussian (Pairs n)) := by unfold stdGaussian; infer_instance
  change annealed2 K β h _ = _
  simp only [annealed2, replica_expansion, ← Finset.sum_mul, ← Finset.mul_sum, prob_sum,
    mul_one, one_mul]
  simp

theorem average_mono {f g : Obs} (hle : ∀ σ τ, f σ τ ≤ g σ τ) :
    replicaAverage K β h f ≤ replicaAverage K β h g := by
  refine integral_mono (replica_int K β h f) (replica_int K β h g) ?_
  intro a
  simp only [replica_expansion]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (hle _ _) (mul_nonneg (prob_nn ..) (prob_nn ..))

theorem average_pair (i j : Fin n) :
    replicaAverage K β h (fun σ τ => overlap σ τ i * overlap σ τ j) =
      ∫ g, gibbs K β h g (spinPair i j) ^ 2 ∂(stdGaussian (Pairs n)) := by
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  unfold gibbs2 gibbs spinPair overlap
  simp only [div_pow]
  conv_rhs => lhs; rw [sq]
  simp only [Finset.sum_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem moment_expansion (M : Matrix (Fin n) (Fin n) ℝ) :
    overlapMoment K M β h = (n : ℝ)⁻¹ * ∑ i, ∑ j,
      M i j * ∫ g, gibbs K β h g (spinPair i j) ^ 2 ∂(stdGaussian (Pairs n)) := by
  change (n : ℝ)⁻¹ * replicaAverage K β h (overlapForm M) = _
  have he : overlapForm M = ∑ i, ∑ j, M i j •
      (fun σ τ => overlap σ τ i * overlap σ τ j) := by
    ext σ τ
    simp [overlapForm, Finset.sum_apply, mul_assoc]
  rw [he]
  simp only [map_sum, map_smul, smul_eq_mul, average_pair]

theorem pair_sum (f : Fin n → Fin n → ℝ) (hs : ∀ i j, f j i = f i j)
    (hd : ∀ i, f i i = 0) :
    2 * ∑ p : Pairs n, f p.1.1 p.1.2 = ∑ i, ∑ j, f i j := by
  have he : (∑ p : Pairs n, f p.1.1 p.1.2) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    let s := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
    rw [← Finset.sum_subtype (p := fun p : Fin n × Fin n => p.1 < p.2) s
      (by simp [s]) (fun p => f p.1 p.2)]
    simp only [s, Finset.sum_filter, Fintype.sum_prod_type]
  rw [he, two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [hij, hij.not_gt]
  · simp [hij, hd]
  · simp [hij, hij.not_gt, hs i j]

theorem pair_response (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (r : ℝ) (hr : ∀ i, ∑ j, M i j = r) (hn : 0 < n) :
    2 * (n : ℝ)⁻¹ * ∑ p : Pairs n, M p.1.1 p.1.2 *
      (1 - ∫ g, gibbs K β h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n))) =
        r - overlapMoment K M β h := by
  let f := fun i j => M i j *
    (1 - ∫ g, gibbs K β h g (spinPair i j) ^ 2 ∂(stdGaussian (Pairs n)))
  have hsym (i j) : f j i = f i j := by
    have hp : spinPair j i = spinPair i j := by ext; simp [spinPair, mul_comm]
    simp only [f, hM.apply i j, hp]
  have hdiag (i) : f i i = 0 := by
    have ha : (fun σ τ => overlap σ τ i * overlap σ τ i) = (fun _ _ => (1 : ℝ)) := by
      ext σ τ
      unfold overlap spin
      cases σ i <;> cases τ i <;> norm_num
    simp only [f, ← average_pair, ha, average_const, sub_self, mul_zero]
  rw [mul_comm 2, mul_assoc, pair_sum f hsym hdiag, moment_expansion]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [f, mul_sub, mul_one, Finset.sum_sub_distrib, hr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn']

end Spectral
end
end SpinGlassHighDim
