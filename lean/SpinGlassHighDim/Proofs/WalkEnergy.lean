-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.SpectralLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Mean squares and the Dirichlet form in overlap coordinates -/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory Filter Topology
noncomputable section

namespace Spectral
open Matrix Polynomial

variable {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}

theorem poly_symm (hS : S.IsSymm) (p : Polynomial ℝ) : (aeval S p).IsSymm := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial j r =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (hS.pow j).smul r

theorem poly_row (hS : ∀ i, ∑ j, S i j = 1) (p : Polynomial ℝ) (i : Fin n) :
    ∑ j, aeval S p i j = p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_apply, Finset.sum_add_distrib, eval_add, hp, hq]
  | monomial j r =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    simp [Matrix.smul_apply, ← Finset.mul_sum, KernelFacts_pow_row hS, eval_monomial]

theorem pull_back (hS : S.IsSymm) (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    (S *ᵥ u) ⬝ᵥ A *ᵥ (S *ᵥ u) = u ⬝ᵥ (S * A * S) *ᵥ u := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u S, ← mulVec_transpose, hS.eq]

theorem field_square (hS : S.IsSymm) (σ τ : Fin n → Bool) :
    (∑ i, overlapField S σ τ i ^ 2) = overlapForm (S ^ 2) σ τ := by
  rw [form_dot]
  have hh := pull_back hS 1 (overlap σ τ)
  rw [one_mulVec, mul_one, ← sq] at hh
  simpa only [overlapField, dotProduct, mulVec, sq] using hh

theorem field_difference {M : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (hM : M.IsSymm)
    (σ τ : Fin n → Bool) :
    (∑ i, (overlapField S σ τ i - overlapField M σ τ i) ^ 2) =
      overlapForm ((S - M) ^ 2) σ τ := by
  rw [← field_square (hS.sub hM)]
  simp only [overlapField, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem walk_energy (hS : S.IsSymm) (hr : ∀ i, ∑ j, S i j = 1) (u : Fin n → ℝ) :
    (∑ i, ∑ j, S i j * (u i - u j) ^ 2) = 2 * (u ⬝ᵥ ((1 - S) *ᵥ u)) := by
  have ha : (∑ i, ∑ j, S i j * u i ^ 2) = ∑ i, u i ^ 2 := by
    simp only [← Finset.sum_mul, hr, one_mul]
  have hb : (∑ i, ∑ j, S i j * u j ^ 2) = ∑ i, u i ^ 2 := by
    rw [Finset.sum_comm]
    exact Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hS.apply i j]) ha
  have hc : (∑ i, ∑ j, 2 * (u i * (S i j * u j))) = 2 * (u ⬝ᵥ S *ᵥ u) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  have hd : (∑ i, u i ^ 2) = u ⬝ᵥ u := by simp [dotProduct, sq]
  have he (i j) : S i j * (u i - u j) ^ 2 =
      S i j * u i ^ 2 + S i j * u j ^ 2 - 2 * (u i * (S i j * u j)) := by ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ha, hb, hc, hd,
    sub_mulVec, one_mulVec, dotProduct_sub]
  ring

theorem expected_energy (hS : S.IsSymm) (hr : ∀ i, ∑ j, S i j = 1)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) :
    (∑ i, ∑ j, S i j * annealed2 K β h (fun σ τ =>
      (overlapField M σ τ i - overlapField M σ τ j) ^ 2)) =
      2 * annealed2 K β h (overlapForm (M * (1 - S) * M)) := by
  let F := fun (i j : Fin n) (σ τ : Fin n → Bool) =>
    (overlapField M σ τ i - overlapField M σ τ j) ^ 2
  have he : ∑ i, ∑ j, S i j • F i j = (2 : ℝ) • overlapForm (M * (1 - S) * M) := by
    ext σ τ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, F, walk_energy hS hr,
      form_dot]
    exact congrArg (2 * ·) (pull_back hM (1 - S) (overlap σ τ))
  have hh := congrArg (replicaAverage K β h) he
  simp only [map_sum, map_smul, smul_eq_mul] at hh
  exact hh

theorem field_total (hS : S.IsSymm) (hr : ∀ i, ∑ j, S i j = 1) (σ τ : Fin n → Bool) :
    ∑ i, overlapField S σ τ i = ∑ i, overlap σ τ i := by
  unfold overlapField
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, show ∑ j, S j i = 1 from
    (Finset.sum_congr rfl (fun j _ => hS.apply i j)).trans (hr i), one_mul]

theorem centered_square (hS : S.IsSymm) (hr : ∀ i, ∑ j, S i j = 1) (hn : 0 < n)
    (σ τ : Fin n → Bool) :
    (∑ i, (overlapField S σ τ i - (n : ℝ)⁻¹ * ∑ y, overlap σ τ y) ^ 2) =
      overlapForm (S ^ 2) σ τ - (n : ℝ)⁻¹ * (∑ y, overlap σ τ y) ^ 2 := by
  rw [← field_square hS]
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, field_total hS hr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem centered_average (hS : S.IsSymm) (hr : ∀ i, ∑ j, S i j = 1) (hn : 0 < n)
    (K : Matrix (Fin n) (Fin n) ℝ) (β h m : ℝ) :
    (n : ℝ)⁻¹ * annealed2 K β h (fun σ τ => ∑ i,
        (overlapField S σ τ i - (n : ℝ)⁻¹ * ∑ y, overlap σ τ y) ^ 2) -
      (m - (n : ℝ)⁻¹ * annealed2 K β h (fun σ τ => (∑ y, overlap σ τ y) ^ 2) / n) =
      overlapMoment K (S ^ 2) β h - m := by
  let F := fun (σ τ : Fin n → Bool) => (∑ y, overlap σ τ y) ^ 2
  have hl (U V : (Fin n → Bool) → (Fin n → Bool) → ℝ) (a : ℝ) :
      annealed2 K β h (fun σ τ => U σ τ - a * V σ τ) =
        annealed2 K β h U - a * annealed2 K β h V := by
    have he := map_sub (replicaAverage K β h) U (a • V)
    rw [map_smul, smul_eq_mul] at he
    have he' : U - a • V = fun σ τ => U σ τ - a * V σ τ := rfl
    rw [he'] at he
    exact he
  simp_rw [centered_square hS hr hn]
  rw [hl (overlapForm (S ^ 2)) F (n : ℝ)⁻¹, overlapMoment, div_eq_mul_inv]
  unfold F
  ring

end Spectral
end
end SpinGlassHighDim
