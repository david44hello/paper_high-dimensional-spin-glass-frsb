-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A size-independent estimate from crossing cuts

An active bond set connecting two sites crosses every separating cut. Grow
one connected set from the first site, using one fresh bond per step. The
sum over the new endpoint costs at most a row sum, except for the last step,
which costs the largest entry. Overcounting by all reached starting points
only costs a constant depending on the cutoff. -/

@[expose] public section
noncomputable section
namespace SpinGlassHighDim.SignNoise
open Finset
open scoped BigOperators


variable {n : ℕ}

def bond (i j : Fin n) (h : i ≠ j) : Pairs n :=
  if h' : i < j then ⟨(i, j), h'⟩ else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt h') h.symm⟩

def weight (K : Matrix (Fin n) (Fin n) ℝ) (e : Pairs n) := K e.1.1 e.1.2

theorem bond_weight {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsStochSymm K)
    {i j : Fin n} (h : i ≠ j) : weight K (bond i j h) = K i j := by
  unfold weight bond
  split_ifs
  · rfl
  · exact hK.1.apply i j

def bridges (x y : Fin n) (A : Finset (Pairs n)) : Prop :=
  ∀ R : Finset (Fin n), x ∈ R → y ∉ R →
    ∃ i ∈ R, ∃ j ∉ R, ∃ h : i ≠ j, bond i j h ∈ A

def branching (L : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (L + 1 : ℝ) * (1 + branching L k)

theorem branching_nn (L k : ℕ) : 0 ≤ branching L k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [branching]; positivity

variable {α : Type} [Fintype α] (W : α → ℝ) (edges : α → Finset (Pairs n))

def loadOn (P : Finset (Pairs n)) : ℝ := ∑ a, if P ⊆ edges a then W a else 0

theorem load_cut (x y : Fin n) (hw : ∀ a, 0 ≤ W a)
    (hg : ∀ a, W a ≠ 0 → bridges x y (edges a))
    (P : Finset (Pairs n)) (R : Finset (Fin n)) (hx : x ∈ R) (hy : y ∉ R) :
    loadOn W edges P ≤ ∑ i ∈ R, ∑ j : Fin n,
      if h : i ≠ j then if j ∈ R then 0 else loadOn W edges (insert (bond i j h) P)
      else 0 := by
  let term := fun (i j : Fin n) (a : α) => if h : i ≠ j then
    if j ∈ R then 0 else if insert (bond i j h) P ⊆ edges a then W a else 0 else 0
  have hterm (i j) : (if h : i ≠ j then if j ∈ R then 0 else
      loadOn W edges (insert (bond i j h) P) else 0) = ∑ a, term i j a := by
    by_cases h : i = j
    · simp [term, h]
    by_cases e : j ∈ R <;> simp [term, h, e, loadOn]
  have ht (i j a) : 0 ≤ term i j a := by unfold term; split_ifs <;> simp [hw]
  simp_rw [hterm, show ∀ i, ∑ j, ∑ a, term i j a = ∑ a, ∑ j, term i j a from
    fun i => Finset.sum_comm]
  rw [Finset.sum_comm (s := R)]
  apply Finset.sum_le_sum
  intro a _
  by_cases e : W a = 0
  · simp [e, term]
  split_ifs with h
  · obtain ⟨i, hi, j, hj, hij, he⟩ := hg a e R hx hy
    apply le_trans _ (Finset.single_le_sum (f := fun i => ∑ j, term i j a)
      (fun i _ => sum_nonneg fun j _ => ht i j a) hi)
    apply le_trans _ (Finset.single_le_sum (f := fun j => term i j a)
      (fun j _ => ht i j a) (mem_univ j))
    simp [term, hij, hj, insert_subset he h]
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ => ht i j a

theorem cut_bound (x y : Fin n) (hxy : x ≠ y) (hw : ∀ a, 0 ≤ W a)
    (hg : ∀ a, W a ≠ 0 → bridges x y (edges a))
    (L : ℕ) (hl : ∀ a, W a ≠ 0 → (edges a).card ≤ L)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : IsStochSymm K)
    (b : ℝ) (hb : 0 ≤ b) (hm : ∀ i j, K i j ≤ b)
    (B : ℝ) (hB : 0 ≤ B) (hp : ∀ P, P.card ≤ L →
      loadOn W edges P ≤ B * ∏ e ∈ P, weight K e) :
    ∑ a, W a ≤ branching L L * b * B := by
  have step (k : ℕ) (P : Finset (Pairs n)) (R : Finset (Fin n))
      (hlp : k + P.card = L) (hr : R.card ≤ P.card + 1)
      (hx : x ∈ R) (hy : y ∉ R) (hc : ∀ e ∈ P, e.1.1 ∈ R ∧ e.1.2 ∈ R) :
      loadOn W edges P ≤ branching L k * b * B * ∏ e ∈ P, weight K e := by
    induction k generalizing P R with
    | zero =>
      simp only [branching, zero_mul]
      apply sum_nonpos
      intro a _
      split_ifs with h
      · by_cases ha : W a = 0
        · exact ha.le
        have he := Finset.eq_of_subset_of_card_le h (by have := hl a ha; omega)
        obtain ⟨i, hi, j, hj, hij, he'⟩ := hg a ha R hx hy
        rw [← he] at he'
        have hp' := hc _ he'
        unfold bond at hp'
        split_ifs at hp' with h'
        · exact (hj hp'.2).elim
        · exact (hj hp'.1).elim
      · exact le_rfl
    | succ k ih =>
      let U := B * ∏ e ∈ P, weight K e
      have hu : 0 ≤ U := mul_nonneg hB (prod_nonneg fun e _ => hK.2.1 _ _)
      have hbr := branching_nn L k
      refine (load_cut W edges x y hw hg P R hx hy).trans ?_
      calc
        _ ≤ ∑ _i ∈ R, (1 + branching L k) * b * U := by
          apply sum_le_sum
          intro i hi
          calc
            _ ≤ ∑ j, ((if j = y then b else 0) + branching L k * b * K i j) * U := by
              apply sum_le_sum
              intro j _
              have hh : 0 ≤ branching L k * b * K i j :=
                mul_nonneg (mul_nonneg hbr hb) (hK.2.1 i j)
              have hz : 0 ≤ ((if j = y then b else 0) + branching L k * b * K i j) * U := by
                split_ifs <;> positivity
              by_cases hij : i = j
              · rw [dite_eq_right (not_not.mpr hij)]
                exact hz
              rw [dite_eq_left hij]
              by_cases hj : j ∈ R
              · rw [ite_eq_left hj]
                exact hz
              rw [ite_eq_right hj]
              have he : bond i j hij ∉ P := by
                intro h
                have hp' := hc _ h
                unfold bond at hp'
                split_ifs at hp'
                · exact hj hp'.2
                · exact hj hp'.1
              have hlen : k + (insert (bond i j hij) P).card = L := by
                rw [card_insert_of_notMem he]; omega
              by_cases ej : j = y
              · rw [ite_eq_left ej]
                apply le_trans (hp _ (by omega))
                rw [prod_insert he, bond_weight hK]
                exact (show B * (K i j * ∏ e ∈ P, weight K e) = K i j * U by unfold U; ring).le.trans
                  (mul_le_mul_of_nonneg_right ((hm i j).trans (le_add_of_nonneg_right hh)) hu)
              · rw [ite_eq_right ej, zero_add]
                have hy' : y ∉ insert j R := by simp [hy, Ne.symm ej]
                have hr' : (insert j R).card ≤ (insert (bond i j hij) P).card + 1 := by
                  rw [card_insert_of_notMem he, card_insert_of_notMem hj]; omega
                apply le_trans (ih _ (insert j R) hlen hr' (mem_insert_of_mem hx) hy' ?_)
                · rw [prod_insert he, bond_weight hK]
                  exact le_of_eq (by unfold U; ring)
                · intro e he'
                  rcases mem_insert.mp he' with rfl | hem
                  · unfold bond
                    split_ifs <;> simp [hi]
                  · exact ⟨mem_insert_of_mem (hc _ hem).1, mem_insert_of_mem (hc _ hem).2⟩
            _ = (1 + branching L k) * b * U := by
              simp only [← sum_mul, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
                ← mul_sum, hK.2.2, mul_one]
              ring
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, branching]
          have hrl : (R.card : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast (show R.card ≤ L + 1 by omega)
          apply le_trans (mul_le_mul_of_nonneg_right hrl
            (show 0 ≤ (1 + branching L k) * b * U by positivity))
          exact le_of_eq (by unfold U; ring)
  simpa [loadOn] using step L ∅ {x} (by simp) (by simp) (by simp) (by simp [Ne.symm hxy]) (by simp)

end SpinGlassHighDim.SignNoise
end
