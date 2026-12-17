-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Realizing a correlated Gaussian pair by finite linear combinations -/

@[expose] public section
noncomputable section
namespace SpinGlassHighDim.SignNoise
open Finset
open scoped BigOperators


open MeasureTheory ProbabilityTheory

variable {E J : Type} [Fintype E] [DecidableEq E] [Fintype J]

def phase (u : ℝ) : ℂ := Complex.exp (u * Complex.I)
def gaussFactor (u : ℝ) : ℂ := Complex.exp ((-u / 2 : ℝ) : ℂ)

theorem phase_add (u v : ℝ) : phase (u + v) = phase u * phase v := by
  simp [phase, add_mul, Complex.exp_add]

theorem phase_sum (f : J → ℝ) : phase (∑ j, f j) = ∏ j, phase (f j) := by
  simp only [phase, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

theorem factor_add (u v : ℝ) : gaussFactor (u + v) = gaussFactor u * gaussFactor v := by
  simp [gaussFactor, add_div, Complex.exp_add, mul_comm]

theorem phase_normal (a : ℝ) :
    (∫ x, phase (a * x) ∂(gaussianReal 0 1)) = gaussFactor (a ^ 2) := by
  have hx := charFun_gaussianReal (μ := 0) (v := 1) a
  rw [charFun_apply_real] at hx
  simpa [phase, gaussFactor, neg_div] using hx

theorem phase_family (a : J → ℝ) :
    (∫ z, phase (∑ j, a j * z j) ∂(SpinGlassHighDim.stdGaussian J)) =
      gaussFactor (∑ j, a j ^ 2) := by
  simp_rw [phase_sum]
  unfold SpinGlassHighDim.stdGaussian
  rw [integral_fintype_prod_eq_prod (fun j x => phase (a j * x))]
  simp only [phase_normal, gaussFactor, ← Complex.exp_sum, ← Complex.ofReal_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib]

def copies (E J : Type) [Fintype E] [Fintype J] : Measure (E → J → ℝ) :=
  Measure.pi (fun _ : E => SpinGlassHighDim.stdGaussian J)

instance normal_prob (J : Type) [Fintype J] :
    IsProbabilityMeasure (SpinGlassHighDim.stdGaussian J) := by
  unfold SpinGlassHighDim.stdGaussian
  infer_instance

instance copies_prob (E J : Type) [Fintype E] [Fintype J] :
    IsProbabilityMeasure (copies E J) := by
  unfold copies
  infer_instance

def combine (A : E → J → ℝ) (z : E → J → ℝ) (e : E) := ∑ j, A e j * z e j

omit [DecidableEq E] [Fintype E] in
theorem combine_meas (A : E → J → ℝ) : Measurable (combine A) := by
  unfold combine
  fun_prop

omit [DecidableEq E] in
theorem phase_combination (A : E → J → ℝ) :
    (∫ z, phase (∑ e, combine A z e) ∂(copies E J)) =
      ∏ e, gaussFactor (∑ j, A e j ^ 2) := by
  simp_rw [phase_sum (fun e => combine A _ e)]
  unfold copies combine
  rw [integral_fintype_prod_eq_prod (E := fun _ : E => J → ℝ) (fun e z => phase (∑ j, A e j * z j))]
  exact prod_congr rfl (fun e _ => phase_family (A e))

omit [DecidableEq E] in
theorem gram (a b : J → ℝ) (u v ρ : ℝ) (ha : ∑ j, a j ^ 2 = 1)
    (hb : ∑ j, b j ^ 2 = 1) (hab : ∑ j, a j * b j = ρ) (hr : 0 ≤ 1 - ρ ^ 2) :
    ∑ j, (u * a j + v * b j) ^ 2 =
      (u + ρ * v) ^ 2 + (Real.sqrt (1 - ρ ^ 2) * v) ^ 2 := by
  have he (j) : (u * a j + v * b j) ^ 2 =
      u ^ 2 * a j ^ 2 + v ^ 2 * b j ^ 2 + (2 * u * v) * (a j * b j) := by ring
  simp only [he, sum_add_distrib, ← mul_sum, ha, hb, hab, mul_pow, Real.sq_sqrt hr]
  ring

theorem linear_pair (L : StrongDual ℝ ((E → ℝ) × (E → ℝ))) :
    ∃ u v : E → ℝ, ∀ x y : E → ℝ, L (x,y) = ∑ e, (u e * x e + v e * y e) := by
  let a := fun e : E => ((Pi.single e 1 : E → ℝ), (0 : E → ℝ))
  let b := fun e : E => ((0 : E → ℝ), (Pi.single e 1 : E → ℝ))
  refine ⟨fun e => L (a e), fun e => L (b e), ?_⟩
  intro x y
  have hp : (x,y) = ∑ e, (x e • a e + y e • b e) := by
    ext i <;> simp [a, b, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hp, map_sum]
  exact sum_congr rfl fun e _ => by simp [mul_comm]

theorem gaussian_pair (A B : E → J → ℝ) (ρ : ℝ) (hr : 0 ≤ 1 - ρ ^ 2)
    (ha : ∀ e, ∑ j, A e j ^ 2 = 1) (hb : ∀ e, ∑ j, B e j ^ 2 = 1)
    (hab : ∀ e, ∑ j, A e j * B e j = ρ) :
    (copies E J).map (fun z => (combine A z, combine B z)) =
      ((SpinGlassHighDim.stdGaussian E).prod (SpinGlassHighDim.stdGaussian E)).map
        (fun p => (p.1, corrDisorder ρ p.1 p.2)) := by
  apply Measure.ext_of_charFunDual
  funext L
  have hm : Measurable (fun z => (combine A z, combine B z)) :=
    (combine_meas A).prodMk (combine_meas B)
  have hm' : Measurable (fun p : (E → ℝ) × (E → ℝ) => (p.1, corrDisorder ρ p.1 p.2)) := by
    unfold corrDisorder
    fun_prop
  obtain ⟨u,v,hL⟩ := linear_pair L
  let a := fun e => u e + ρ * v e
  let b := fun e => Real.sqrt (1 - ρ ^ 2) * v e
  let C := fun e j => u e * A e j + v e * B e j
  have hleft (z) : L (combine A z, combine B z) = ∑ e, combine C z e := by
    rw [hL]
    refine sum_congr rfl fun e _ => ?_
    simp only [C, combine, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hright (p : (E → ℝ) × (E → ℝ)) : L (p.1, corrDisorder ρ p.1 p.2) =
      (∑ e, a e * p.1 e) + ∑ e, b e * p.2 e := by
    rw [hL, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by unfold corrDisorder a b; ring
  rw [charFunDual_apply, charFunDual_apply, integral_map hm.aemeasurable (by fun_prop),
    integral_map hm'.aemeasurable (by fun_prop)]
  change (∫ z, phase (L (combine A z, combine B z)) ∂(copies E J)) =
    ∫ p, phase (L (p.1, corrDisorder ρ p.1 p.2)) ∂((SpinGlassHighDim.stdGaussian E).prod
      (SpinGlassHighDim.stdGaussian E))
  simp_rw [hleft, hright, phase_add]
  rw [phase_combination, integral_prod_mul (fun x : E → ℝ => phase (∑ e, a e * x e))
    (fun y : E → ℝ => phase (∑ e, b e * y e)), phase_family, phase_family,
    ← factor_add, ← sum_add_distrib]
  have he (e) : ∑ j, C e j ^ 2 = a e ^ 2 + b e ^ 2 :=
    gram _ _ _ _ _ (ha e) (hb e) (hab e) hr
  simp only [he, gaussFactor, ← Complex.exp_sum, ← Complex.ofReal_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib]

end SpinGlassHighDim.SignNoise
end
