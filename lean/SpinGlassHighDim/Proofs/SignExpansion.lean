-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Proofs.KernelFacts
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite sign expansions and erasure of one sign per bond -/

@[expose] public section
noncomputable section
namespace SpinGlassHighDim.SignNoise
open Finset
open scoped BigOperators


variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Bits (I : Type) := I → Bool

def character (A : Finset I) (x : Bits I) : ℝ := ∏ i ∈ A, spin (x i)

def coeff (f : Bits I → ℝ) (A : Finset I) : ℝ := 𝔼 x, f x * character A x

theorem character_sum (x y : Bits I) :
    ∑ A : Finset I, character A x * character A y =
      if x = y then (Fintype.card (Bits I) : ℝ) else 0 := by
  simp only [character, ← prod_mul_distrib]
  have h := Finset.prod_one_add (f := fun i => spin (x i) * spin (y i)) univ
  rw [show (univ : Finset I).powerset = univ from by ext; simp] at h
  rw [← h]
  by_cases e : x = y
  · subst y
    simp [KernelFacts_spin_mul_self, Bits]
    norm_num
  · rw [ite_eq_right e]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := not_forall.mp (fun h => e (funext h))
    apply Finset.prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [spin]

theorem pairing (f g : Bits I → ℝ) :
    (𝔼 x, f x * g x) = ∑ A, coeff f A * coeff g A := by
  simp only [coeff, Finset.expect_mul_expect]
  rw [← Finset.expect_sum_comm]
  apply expect_congr rfl
  intro x _
  rw [← Finset.expect_sum_comm]
  have he (y : Bits I) : ∑ A, f x * character A x * (g y * character A y) =
      if x = y then Fintype.card (Bits I) * (f x * g x) else (0 : ℝ) := by
    rw [show (∑ A, f x * character A x * (g y * character A y)) =
        (∑ A, character A x * character A y) * (f x * g y) by
          rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring, character_sum]
    split_ifs with h
    · rw [h]
    · rw [zero_mul]
  simp_rw [he]
  rw [Fintype.expect_eq_sum_div_card, sum_ite_eq, ite_eq_left (mem_univ x)]
  have hcard : (Fintype.card (Bits I) : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hcard]

theorem parseval (f : Bits I → ℝ) : (∑ A, coeff f A ^ 2) = 𝔼 x, f x ^ 2 := by
  simp only [sq, pairing]

def flip (s : I → Prop) [DecidablePred s] (x : Bits I) (i : I) :=
  if s i then !x i else x i

omit [Fintype I] [DecidableEq I] in
theorem flip_inv (s : I → Prop) [DecidablePred s] : Function.Involutive (flip s) := by
  intro x
  ext i
  by_cases h : s i <;> simp [flip, h]

theorem coeff_flip (f : Bits I → ℝ) (A : Finset I) (s : I → Prop) [DecidablePred s]
    (hs : ∀ i ∈ A, ¬s i) (h : ∀ x, f (flip s x) = -f x) : coeff f A = 0 := by
  have hz : coeff f A = -coeff f A := by
    unfold coeff
    rw [← Finset.expect_neg_distrib]
    refine Fintype.expect_equiv (flip_inv s).toPerm.symm _ _ ?_
    intro x
    change _ = -(f (flip s x) * character A (flip s x))
    have hh : character A (flip s x) = character A x :=
      prod_congr rfl fun i hi => by simp [flip, hs i hi]
    rw [h, hh, neg_mul, neg_neg]
  linarith

theorem coeff_irrelevant (f : Bits I → ℝ) (A : Finset I) (i : I) (hi : i ∈ A)
    (hf : ∀ x, f (flip (· = i) x) = f x) : coeff f A = 0 := by
  have hz : coeff f A = -coeff f A := by
    unfold coeff
    rw [← Finset.expect_neg_distrib]
    refine Fintype.expect_equiv (flip_inv (· = i)).toPerm _ _ ?_
    intro x
    change _ = -(f (flip (· = i) x) * character A (flip (· = i) x))
    have hh : character A (flip (· = i) x) = -character A x := by
      unfold character
      rw [← mul_prod_erase _ _ hi, ← mul_prod_erase A (fun j => spin (x j)) hi]
      have he : (∏ j ∈ A.erase i, spin (flip (· = i) x j)) =
          ∏ j ∈ A.erase i, spin (x j) :=
        prod_congr rfl fun j hj => by simp [flip, (mem_erase.mp hj).1]
      rw [he, ← neg_mul]
      congr 1
      simp [flip]
      cases x i <;> simp [spin]
    rw [hf, hh, mul_neg, neg_neg]
  linarith

variable {E M : Type} [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M] [Nonempty M]

theorem survival (A : Finset (E × M)) :
    (𝔼 u : E → M, if ∀ e, (e, u e) ∉ A then (1 : ℝ) else 0) ≤
      (1 - (Fintype.card M : ℝ)⁻¹) ^ (A.image Prod.fst).card := by
  let w := fun e j => if (e, j) ∈ A then (0 : ℝ) else 1
  have he (u : E → M) : (if ∀ e, (e, u e) ∉ A then (1 : ℝ) else 0) = ∏ e, w e (u e) := by
    split_ifs with h
    · simp [w, h]
    · push Not at h
      obtain ⟨e, he⟩ := h
      exact (Finset.prod_eq_zero (mem_univ e) (by simp [w, he])).symm
  simp_rw [he]
  have hm : (0 : ℝ) < Fintype.card M := by positivity
  have hw (e : E) : (∑ j, w e j) / Fintype.card M ≤
      if e ∈ A.image Prod.fst then 1 - (Fintype.card M : ℝ)⁻¹ else 1 := by
    split_ifs with h
    · obtain ⟨⟨i,j⟩, hij, rfl⟩ := mem_image.mp h
      have hh : ∑ k, w i k ≤ ∑ k : M, if k = j then (0 : ℝ) else 1 := by
        apply Finset.sum_le_sum
        intro k _
        by_cases h : k = j
        · simp [w, h, hij]
        · simp [w, h]; split_ifs <;> norm_num
      apply le_trans (div_le_div_of_nonneg_right hh hm.le)
      simp_rw [show ∀ k : M, (if k = j then (0 : ℝ) else 1) =
        1 - if k = j then (1 : ℝ) else 0 by intro k; split_ifs <;> norm_num]
      simp [Finset.sum_sub_distrib, sub_div, hm.ne']
    · rw [div_le_one hm]
      exact (sum_le_sum (s := univ) (g := fun _ => (1 : ℝ)) (f := w e)
        (fun j _ => by unfold w; split_ifs <;> norm_num)).trans_eq (by simp)
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum w, Fintype.card_fun]
  push_cast
  rw [← Finset.card_univ (α := E), ← Finset.prod_const, ← Finset.prod_div_distrib]
  refine (Finset.prod_le_prod₀ (fun e _ => div_nonneg (sum_nonneg (fun _ _ => ?_)) hm.le)
    (fun e _ => hw e)).trans_eq ?_
  · unfold w; split_ifs <;> norm_num
  · rw [← Finset.prod_filter, Finset.prod_const]
    congr 2
    ext e
    simp

end SpinGlassHighDim.SignNoise
end
