-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.Erasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Correlation after erasing one sign per bond -/

@[expose] public section
noncomputable section
namespace SpinGlassHighDim.SignNoise
open Finset
open scoped BigOperators


variable {E M : Type} [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Nonempty M]
local notation "Signs" => Bits (E × M)
local notation "Mask" => Finset (E × M)

def low (L : ℕ) (f : Signs → ℝ) (A : Mask) :=
  if (A.image Prod.fst).card ≤ L then coeff f A ^ 2 else 0

def rate (M : Type) [Fintype M] := 1 - (Fintype.card M : ℝ)⁻¹

omit [DecidableEq M] in
theorem rate_range (M : Type) [Fintype M] [Nonempty M] :
    0 ≤ rate M ∧ rate M < 1 := by
  have hm : 1 ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
  exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hm), sub_lt_self _ (by positivity)⟩

omit [Nonempty M] in
theorem sign_unit (f : Signs → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ A, coeff f A ^ 2 ≤ 1 := by
  rw [parseval]
  apply expect_le univ_nonempty
  intro x _
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hf x)

omit [Nonempty M] in
theorem mask_step (f g : Signs → ℝ) (hg : ∀ x, |g x| ≤ 1) (u : E → M)
    (herase : ∀ A : Mask, ∀ e, (e, u e) ∈ A → coeff g A = 0) (t : ℝ) :
    2 * t * (𝔼 s, f s * g s) ≤
      (∑ A : Mask, (if ∀ e, (e, u e) ∉ A then (1 : ℝ) else 0) * coeff f A ^ 2) + t ^ 2 := by
  have hg' := mul_le_mul_of_nonneg_left (sign_unit g hg) (sq_nonneg t)
  rw [mul_one] at hg'
  apply le_trans _ (add_le_add le_rfl hg')
  rw [pairing, mul_sum, mul_sum, ← sum_add_distrib]
  apply Finset.sum_le_sum
  intro A _
  split_ifs with h
  · nlinarith [sq_nonneg (coeff f A - t * coeff g A)]
  · push Not at h
    obtain ⟨e, he⟩ := h
    simp [herase A e he]

theorem survival_mass (f : Signs → ℝ) (hf : ∀ x, |f x| ≤ 1) (L : ℕ) :
    (𝔼 u : E → M, ∑ A : Mask,
      (if ∀ e, (e, u e) ∉ A then (1 : ℝ) else 0) * coeff f A ^ 2) ≤
      (∑ A, low L f A) + rate M ^ L := by
  have ht := mul_le_mul_of_nonneg_left (sign_unit f hf) (pow_nonneg (rate_range M).1 L)
  rw [mul_one] at ht
  apply le_trans _ (add_le_add le_rfl ht)
  rw [expect_sum_comm, mul_sum, ← sum_add_distrib]
  apply Finset.sum_le_sum
  intro A _
  rw [← Finset.expect_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (survival A) (sq_nonneg (coeff f A)))
  unfold low
  split_ifs with h
  · exact le_add_of_le_of_nonneg
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (rate_range M).1 (rate_range M).2.le))
      (mul_nonneg (pow_nonneg (rate_range M).1 _) (sq_nonneg _))
  · rw [zero_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (rate_range M).1
      (rate_range M).2.le (le_of_not_ge h)) (sq_nonneg _)

theorem erased_correlation (f : Signs → ℝ) (g : (E → M) → Signs → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ u x, |g u x| ≤ 1)
    (herase : ∀ u A, ∀ e, (e, u e) ∈ A → coeff (g u) A = 0)
    (t : ℝ) (L : ℕ) :
    2 * t * (𝔼 u, 𝔼 s, f s * g u s) ≤
      (∑ A, low L f A) + rate M ^ L + t ^ 2 := by
  have hh := Finset.expect_le_expect (s := univ) (fun u _ =>
    mask_step f (g u) (hg u) u (herase u) t)
  rw [← Finset.mul_expect, expect_add_distrib, Fintype.expect_const] at hh
  exact hh.trans (add_le_add (survival_mass f hf L) le_rfl)

end SpinGlassHighDim.SignNoise
end
