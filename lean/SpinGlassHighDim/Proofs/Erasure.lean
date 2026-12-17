-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.SignedGaussian
public import SpinGlassHighDim.Proofs.SignDeletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A coupling with one missing sign per bond

For a fixed correlation ρ, split each Gaussian into m signed copies. The
second vector ignores one sign per bond and uses an extra Gaussian to make
up its variance. The construction is exact for each choice of omitted signs.
-/

@[expose] public section
noncomputable section
namespace SpinGlassHighDim.SignNoise
open Finset
open scoped BigOperators


open MeasureTheory

theorem choose_weights (ρ : ℝ) (hr : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ m : ℕ, 0 < m ∧ ∃ a b c : ℝ, m * a ^ 2 = 1 ∧
      (m - 1 : ℝ) * b ^ 2 + c ^ 2 = 1 ∧ (m - 1 : ℝ) * (a * b) = ρ := by
  have ht : 0 < 1 - ρ ^ 2 := by nlinarith [hr.1, hr.2]
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (1 - ρ ^ 2))
  have hp : (0 : ℝ) < k := lt_trans (by positivity) hk
  let r := Real.sqrt ((k : ℝ) + 1)
  have hr' : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = k + 1 := Real.sq_sqrt (by positivity)
  let b := ρ * r / k
  have hb : 0 ≤ 1 - k * b ^ 2 := by
    rw [sub_nonneg]
    unfold b
    rw [div_pow, mul_pow, hr2]
    field_simp
    nlinarith [(div_lt_iff₀ ht).mp hk]
  refine ⟨k+1, Nat.succ_pos _, 1/r, b, Real.sqrt (1 - k * b ^ 2), ?_, ?_, ?_⟩
  · push_cast
    rw [div_pow, hr2, one_pow]
    field_simp
  · push_cast
    rw [Real.sq_sqrt hb]
    ring
  · push_cast
    unfold b
    field_simp
    ring

variable {E M : Type} [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M]
local notation "Signs" => Bits (E × M)
local notation "Seed" => E → Option M → ℝ

def first (a : ℝ) (s : Signs) (e : E) : Option M → ℝ
  | none => 0
  | some j => a * spin (s (e,j))

def second (b c : ℝ) (s : Signs) (u : E → M) (e : E) : Option M → ℝ
  | none => c
  | some j => if j = u e then 0 else b * spin (s (e,j))

theorem erased_sum (i : M) (r : ℝ) :
    (∑ j : M, if j = i then 0 else r) = (Fintype.card M - 1 : ℝ) * r := by
  simp_rw [show ∀ j, (if j = i then (0 : ℝ) else r) = r - if j = i then r else 0 by
    intro j; split_ifs <;> simp]
  simp [Finset.sum_sub_distrib, sub_mul]

theorem coupling (s : Signs) (u : E → M) {ρ a b c : ℝ}
    (hr : 0 ≤ 1 - ρ ^ 2)
    (ha : Fintype.card M * a ^ 2 = 1)
    (hb : (Fintype.card M - 1 : ℝ) * b ^ 2 + c ^ 2 = 1)
    (hc : (Fintype.card M - 1 : ℝ) * (a * b) = ρ) :
    (copies E (Option M)).map (fun z => (combine (first a s) z, combine (second b c s u) z)) =
      ((stdGaussian E).prod (stdGaussian E)).map (fun p => (p.1, corrDisorder ρ p.1 p.2)) := by
  have hs (x : Bool) : spin x ^ 2 = 1 := by cases x <;> norm_num [spin]
  apply gaussian_pair _ _ _ hr
  · intro e
    simp [Fintype.sum_option, first, mul_pow, hs, ha]
  · intro e
    rw [Fintype.sum_option]
    have he (j) : second b c s u e (some j) ^ 2 = if j = u e then (0 : ℝ) else b ^ 2 := by
      by_cases h : j = u e <;> simp [second, h, mul_pow, hs]
    rw [sum_congr rfl (fun j _ => he j), erased_sum, add_comm]
    exact hb
  · intro e
    rw [Fintype.sum_option]
    have he (j) : first a s e (some j) * second b c s u e (some j) =
        if j = u e then (0 : ℝ) else a * b := by
      by_cases h : j = u e
      · simp [h, second]
      simp only [first, second, ite_eq_right h]
      rw [mul_mul_mul_comm, KernelFacts_spin_mul_self, mul_one]
    rw [sum_congr rfl (fun j _ => he j), erased_sum, hc]
    simp [first]

omit [Fintype E] in
theorem first_flip (a : ℝ) (z : Seed) (s : Signs) (i j : E) (k : M) (h : i ≠ j) :
    combine (first a (flip (· = (i,k)) s)) z j = combine (first a s) z j := by
  unfold combine
  apply sum_congr rfl
  rintro (_ | m) _ <;> simp [first, flip, Ne.symm h]

omit [Fintype E] in
theorem second_flip (b c : ℝ) (z : Seed) (s : Signs) (u : E → M) (i : E) :
    combine (second b c (flip (· = (i,u i)) s) u) z = combine (second b c s u) z := by
  ext j
  unfold combine
  apply sum_congr rfl
  rintro (_ | m) _
  · rfl
  by_cases e : j = i
  · subst j
    by_cases h : m = u i <;> simp [second, flip, h]
  · simp [second, flip, e]

theorem coefficient_erase (f : (E → ℝ) → ℝ) (b c : ℝ) (z : Seed) (u : E → M)
    (A : Finset (E × M)) (e : E) (he : (e,u e) ∈ A) :
    coeff (fun s => f (combine (second b c s u) z)) A = 0 := by
  apply coeff_irrelevant _ _ _ he
  intro s
  rw [second_flip]

end SpinGlassHighDim.SignNoise
end
