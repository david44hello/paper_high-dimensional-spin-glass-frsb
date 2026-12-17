-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.WalkEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Two temperatures in the same disorder -/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory Filter Topology
noncomputable section

namespace Spectral

variable {n : ℕ} (K T : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
local notation "Config" => Fin n → Bool
local notation "Disorder" => Pairs n → ℝ
local notation "γn" => stdGaussian (Pairs n)

def mixedMean := (n : ℝ)⁻¹ * ∑ o, ∫ g, gibbsTemps K a b 0 g
  (fun σ τ => overlapField T σ τ o ^ 2) ∂γn

theorem mixed_nonneg : 0 ≤ mixedMean K T a b := by
  unfold mixedMean gibbsTemps
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => integral_nonneg fun g => ?_)
  exact div_nonneg (Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun τ _ => by positivity)
    (mul_nonneg (Z_pos ..).le (Z_pos ..).le)

theorem mixed_square (g : Disorder) (o : Fin n) :
    gibbsTemps K a b 0 g (fun σ τ => overlapField T σ τ o ^ 2) =
      ∑ i, ∑ j, T o i * T o j *
        (gibbs K a 0 g (spinPair i j) * gibbs K b 0 g (spinPair i j)) := by
  have hsum {ι : Type} [Fintype ι] (F : ι → (Fin n → Bool) → (Fin n → Bool) → ℝ) :
      gibbsTemps K a b 0 g (fun σ τ => ∑ i, F i σ τ) =
        ∑ i, gibbsTemps K a b 0 g (F i) := by
    unfold gibbsTemps
    rw [← Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun σ _ => Finset.sum_comm).trans Finset.sum_comm
  simp_rw [KernelFacts_overlapField_sq]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold gibbsTemps gibbs
  rw [div_mul_div_comm, Finset.sum_mul_sum, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ => by ring

def mixedCorr (i j : Fin n) (g : Disorder) :=
  gibbs K a 0 g (spinPair i j) * gibbs K b 0 g (spinPair i j)

theorem mixedCorr_int (i j : Fin n) : Integrable (mixedCorr K a b i j) γn := by
  have := KernelFacts_stdGaussian_prob (n := n)
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun g => ?_)
  · exact ((KernelFacts_gibbs_measurable K a 0 _).mul
      (KernelFacts_gibbs_measurable K b 0 _)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, mixedCorr, abs_mul]
    exact (mul_le_mul (KernelFacts_gibbs_spinPair_abs_le K a 0 g i j)
      (KernelFacts_gibbs_spinPair_abs_le K b 0 g i j) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)

theorem mixed_expansion (hT : T.IsSymm) :
    mixedMean K T a b = (n : ℝ)⁻¹ * ∑ i, ∑ j,
      (T ^ 2) i j * ∫ g, mixedCorr K a b i j g ∂γn := by
  have hz (o : Fin n) :
      (∫ g, gibbsTemps K a b 0 g (fun σ τ => overlapField T σ τ o ^ 2) ∂γn) =
        ∑ i, ∑ j, T o i * T o j * ∫ g, mixedCorr K a b i j g ∂γn := by
    simp_rw [mixed_square]
    change (∫ g, ∑ i, ∑ j, T o i * T o j * mixedCorr K a b i j g ∂γn) = _
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (mixedCorr_int K a b i j).const_mul (T o i * T o j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (mixedCorr_int K a b i j).const_mul (T o i * T o j)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  unfold mixedMean
  simp_rw [hz]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, sq, Matrix.mul_apply]
  exact congrArg (· * _) (Finset.sum_congr rfl fun o _ => by rw [hT.apply i o])

/-- Young's inequality on the two correlation matrices replaces successive
applications of Cauchy-Schwarz. The auxiliary scale can be taken arbitrarily small. -/
theorem mixed_bound (hT : IsStochSymm T) (hn : 0 < n) (ε : ℝ) :
    2 * ε * mixedMean K T a b ≤ overlapMoment K (T ^ 2) a 0 + ε ^ 2 := by
  have := KernelFacts_stdGaussian_prob (n := n)
  have hi (i j : Fin n) :
      2 * ε * (∫ g, mixedCorr K a b i j g ∂γn) ≤
        (∫ g, gibbs K a 0 g (spinPair i j) ^ 2 ∂γn) + ε ^ 2 := by
    have hii : Integrable (fun g => gibbs K a 0 g (spinPair i j) ^ 2) γn := by
      simp only [sq]
      exact mixedCorr_int K a a i j
    have h := integral_mono ((mixedCorr_int K a b i j).const_mul (2 * ε))
      (hii.add (integrable_const (ε ^ 2))) (by
        intro g
        simp only [Pi.add_apply, mixedCorr]
        have hu := KernelFacts_gibbs_spinPair_abs_le K b 0 g i j
        have hv := pow_le_one₀ (abs_nonneg _) hu (n := 2)
        rw [sq_abs] at hv
        nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg ε),
          sq_nonneg (gibbs K a 0 g (spinPair i j) - ε * gibbs K b 0 g (spinPair i j))])
    simpa only [Pi.add_apply, integral_const_mul, integral_add hii (integrable_const _),
      integral_const, probReal_univ, one_smul] using h
  have he : (n : ℝ)⁻¹ * ∑ i, ∑ j, (T ^ 2) i j * ε ^ 2 = ε ^ 2 := by
    simp only [← Finset.sum_mul, KernelFacts_pow_row hT.2.2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  rw [mixed_expansion K T a b hT.1, moment_expansion, ← he, mul_left_comm (2 * ε),
    ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hi i j) (KernelFacts_pow_nonneg hT.2.1 2 i j)

theorem zero_corr (g : Disorder) (i j : Fin n) (hij : i ≠ j) :
    gibbs K 0 0 g (spinPair i j) = 0 := by
  let flip := fun (σ : Config) (k : Fin n) => if k = i then !σ k else σ k
  have hi : Function.Involutive flip := by
    intro σ
    ext k
    by_cases e : k = i <;> simp [flip, e]
  have hs : ∑ σ, spinPair i j σ = - ∑ σ, spinPair i j σ := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv hi.toPerm _ _ fun σ => ?_
    change spinPair i j σ = -spinPair i j (flip σ)
    simp only [spinPair, flip, ite_true, hij.symm, ite_false]
    have hn : spin (!σ i) = -spin (σ i) := by cases σ i <;> simp [spin]
    rw [hn, neg_mul, neg_neg]
  have hz : ∑ σ, spinPair i j σ = 0 := by linarith
  simp [gibbs, energy, hz]

theorem zero_moment_bound (hT : IsStochSymm T) (hn : 0 < n) {d : ℝ}
    (hd : ∀ i j, T i j ≤ d) : overlapMoment K (T ^ 2) 0 0 ≤ d := by
  have := KernelFacts_stdGaussian_prob (n := n)
  have he (i j : Fin n) :
      (∫ g, gibbs K 0 0 g (spinPair i j) ^ 2 ∂γn) = if i = j then (1 : ℝ) else 0 := by
    by_cases e : i = j
    · simp [e, KernelFacts_gibbs_spinPair_self]
    · simp [zero_corr K _ i j e, e]
  rw [moment_expansion]
  simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => KernelFacts_pow_le hT.1 hT.2.1 hT.2.2 hd 1 i i)
    (show 0 ≤ (n : ℝ)⁻¹ by positivity))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (by positivity)]

end Spectral
end
end SpinGlassHighDim
