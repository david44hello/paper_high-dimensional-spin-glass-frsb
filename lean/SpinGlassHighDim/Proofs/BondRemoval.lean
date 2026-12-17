-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Proofs.KernelFacts
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp

/-! # Exact deletion of a bond in a finite exponential family

Tensor the original Gibbs law with the law with this single bond erased.
Antisymmetrizing under exchange of the two configurations puts the effect
of the erased bond entirely in the new observable. This operation can be
iterated without differentiating the Gibbs law. -/

@[expose] public section
noncomputable section
namespace SpinGlassHighDim.SignNoise
open Finset
open scoped BigOperators


variable {E Ω : Type} [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω]

def score (A : Ω → E → ℝ) (z : E → ℝ) (x : Ω) := ∑ e, A x e * z e

def avg (A : Ω → E → ℝ) (z : E → ℝ) (f : Ω → ℝ) :=
  (∑ x, Real.exp (score A z x) * f x) / ∑ x, Real.exp (score A z x)

omit [DecidableEq E] in
theorem avg_bound (A : Ω → E → ℝ) (z : E → ℝ) (f : Ω → ℝ)
    (B : ℝ) (hf : ∀ x, |f x| ≤ B) : |avg A z f| ≤ B := by
  have hp : 0 < ∑ x, Real.exp (score A z x) :=
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  rw [avg, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  exact sum_le_sum fun x _ => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hf x) (Real.exp_pos _).le

def imbalance (a b : ℝ) := (Real.exp a - Real.exp b) / (Real.exp a + Real.exp b)

theorem imbalance_bound (a b : ℝ) : |imbalance a b| ≤ |a - b| := by
  have h (u v : ℝ) : Real.exp u - Real.exp v ≤ |u - v| * (Real.exp u + Real.exp v) := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, add_sub_cancel] at he
    nlinarith only [he, mul_le_mul_of_nonneg_left (le_abs_self (u - v)) (Real.exp_pos u).le,
      mul_nonneg (abs_nonneg (u - v)) (Real.exp_pos v).le]
  rw [imbalance, abs_div, abs_of_pos (by positivity : 0 < Real.exp a + Real.exp b),
    div_le_iff₀ (by positivity : 0 < Real.exp a + Real.exp b), abs_le]
  have ht := h b a
  rw [abs_sub_comm b a, add_comm (Real.exp b)] at ht
  exact ⟨by linarith, h a b⟩

def eraseBond (i : E) (z : E → ℝ) := Function.update z i 0

def joint (A : Ω → E → ℝ) (i : E) (p : Ω × Ω) (e : E) :=
  A p.1 e + if e = i then 0 else A p.2 e

def contrast (A : Ω → E → ℝ) (i : E) (z : E → ℝ) (f : Ω → ℝ) (p : Ω × Ω) :=
  (f p.1 - f p.2) * imbalance (A p.1 i * z i) (A p.2 i * z i)

omit [Fintype Ω] [Nonempty Ω] in
theorem joint_score (A : Ω → E → ℝ) (i : E) (z : E → ℝ) (x y : Ω) :
    score (joint A i) z (x,y) = score A z x + score A (eraseBond i z) y := by
  simp only [score, joint, add_mul, sum_add_distrib, eraseBond]
  refine congrArg (_ + ·) (sum_congr rfl fun e _ => ?_)
  by_cases he : e = i <;> simp [he]

omit [Fintype Ω] [Nonempty Ω] in
theorem single_change (A : Ω → E → ℝ) (i : E) (z : E → ℝ) (x : Ω) :
    score A z x = score A (eraseBond i z) x + A x i * z i := by
  simp only [score, eraseBond]
  rw [← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add _ (fun e => A x e * Function.update z i 0 e) (mem_univ i),
      Function.update_self, mul_zero, add_zero]
  exact congrArg (· + _) (sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])

omit [Fintype Ω] [Nonempty Ω] in
theorem swap_weight (A : Ω → E → ℝ) (i : E) (z : E → ℝ) (f : Ω → ℝ) (x y : Ω) :
    Real.exp (score A z x) * Real.exp (score A (eraseBond i z) y) * contrast A i z f (x,y) +
    Real.exp (score A z y) * Real.exp (score A (eraseBond i z) x) * contrast A i z f (y,x) =
    Real.exp (score A z x) * Real.exp (score A (eraseBond i z) y) * (f x - f y) +
    Real.exp (score A z y) * Real.exp (score A (eraseBond i z) x) * (f y - f x) := by
  rw [single_change A i z x, single_change A i z y, Real.exp_add, Real.exp_add]
  simp only [contrast, imbalance]
  rw [add_comm (Real.exp (A y i * z i)) (Real.exp (A x i * z i))]
  field_simp
  ring

theorem remove_bond (A : Ω → E → ℝ) (i : E) (z : E → ℝ) (f : Ω → ℝ) :
    avg A z f - avg A (eraseBond i z) f = avg (joint A i) z (contrast A i z f) := by
  let p := fun x => Real.exp (score A z x)
  let q := fun x => Real.exp (score A (eraseBond i z) x)
  have he : (∑ x, ∑ y, p x * q y * (f x - f y)) =
      ∑ x, ∑ y, p x * q y * contrast A i z f (x,y) := by
    have hh := congrArg (fun F : Ω → Ω → ℝ => ∑ x, ∑ y, F x y)
      (funext fun x => funext fun y => swap_weight A i z f x y)
    simp only [sum_add_distrib] at hh
    rw [sum_comm (f := fun x y => p y * q x * contrast A i z f (y,x)),
      sum_comm (f := fun x y => p y * q x * (f y - f x))] at hh
    unfold p q
    linarith
  have hp : 0 < ∑ x, p x := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have hq : 0 < ∑ x, q x := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  unfold avg
  simp only [Fintype.sum_prod_type, joint_score, Real.exp_add]
  change (∑ x, p x * f x) / (∑ x, p x) - (∑ y, q y * f y) / (∑ y, q y) =
    (∑ x, ∑ y, p x * q y * contrast A i z f (x,y)) / (∑ x, ∑ y, p x * q y)
  rw [← he, div_sub_div _ _ hp.ne' hq.ne', sum_mul_sum, sum_mul_sum, sum_mul_sum]
  congr 1
  simp only [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end SpinGlassHighDim.SignNoise
end
