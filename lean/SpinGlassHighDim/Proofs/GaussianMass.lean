-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.GaugeCuts
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Integrating the low-order sign mass

Only the second moment of the sum of absolute Gaussian amplitudes on a
single bond is needed. It is finite and independent of the vertex count. -/

@[expose] public section
noncomputable section
namespace SpinGlassHighDim.SignNoise
open Finset
open scoped BigOperators


open MeasureTheory ProbabilityTheory

variable {M E : Type} [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E]

def envelope (a : ℝ) (z : Option M → ℝ) := ∑ j : M, |a * z (some j)|

omit [DecidableEq M] in
theorem envelope_nn (a : ℝ) (z : Option M → ℝ) : 0 ≤ envelope a z :=
  sum_nonneg fun _ _ => abs_nonneg _

omit [Fintype E] [DecidableEq E] [DecidableEq M] in
theorem envelope_le (a : ℝ) (s : Bits (E × M)) (z : E → Option M → ℝ) (e) :
    |combine (first a s) z e| ≤ envelope a (z e) := by
  simp only [combine, Fintype.sum_option, first, zero_mul, zero_add]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  have he (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin]
  simp [abs_mul, he]

omit [DecidableEq M] in
theorem envelope_int (a : ℝ) :
    Integrable (fun z : Option M → ℝ => envelope a z ^ 2)
      (SpinGlassHighDim.stdGaussian (Option M)) := by
  apply MemLp.integrable_sq
  unfold envelope
  apply memLp_finsetSum
  intro i _
  have hm := measurePreserving_eval (fun _ : Option M => gaussianReal 0 1) (some i)
  have hh := ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hm).const_mul a
  have hi := hh.norm
  norm_num [Function.comp_def, Real.norm_eq_abs, Function.eval] at hi
  simp only [abs_mul]
  exact hi

def cost (M : Type) [Fintype M] (a β : ℝ) :=
  β ^ 2 * ∫ z, envelope a z ^ 2 ∂(SpinGlassHighDim.stdGaussian (Option M))

omit [DecidableEq M] in
theorem envelope_prod (a β : ℝ) (P : Finset E) (k : E → ℝ) (hk : ∀ e, 0 ≤ k e) :
    let F := fun z : E → Option M → ℝ => ∏ e ∈ P, (β * Real.sqrt (k e) * envelope a (z e)) ^ 2
    Integrable F (copies E (Option M)) ∧
    (∫ z, F z ∂(copies E (Option M))) = cost M a β ^ P.card * ∏ e ∈ P, k e := by
  let u := fun (e : E) (z : Option M → ℝ) =>
    if e ∈ P then (β ^ 2 * k e) * envelope a z ^ 2 else 1
  have he (z : E → Option M → ℝ) :
      ∏ e ∈ P, (β * Real.sqrt (k e) * envelope a (z e)) ^ 2 =
      ∏ e, u e (z e) := by
    simp only [u, mul_pow, Real.sq_sqrt (hk _)]
    rw [← prod_filter]
    simp
  dsimp only
  simp_rw [he]
  unfold copies
  constructor
  · refine Integrable.fintype_prod (f := u) ?_
    intro e
    by_cases h : e ∈ P
    · simpa only [u, ite_eq_left h] using (envelope_int (M := M) a).const_mul (β ^ 2 * k e)
    · simp [u, h]
  · rw [integral_fintype_prod_eq_prod u]
    have hu (e) : (∫ z, u e z ∂(SpinGlassHighDim.stdGaussian (Option M))) =
        if e ∈ P then cost M a β * k e else 1 := by
      by_cases h : e ∈ P
      · simp only [u, ite_eq_left h, integral_const_mul, cost]
        ring
      · simp [u, h]
    simp_rw [hu]
    rw [← prod_filter]
    simp [prod_mul_distrib]

variable {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (x y : Fin n)
local notation "Signs" => Bits (Pairs n × M)
local notation "Mask" => Finset (Pairs n × M)
local notation "Seed" => Pairs n → Option M → ℝ
local notation "ν" => copies (Pairs n) (Option M)

def original (a : ℝ) (z : Seed) (s : Signs) := correlation K β x y (combine (first a s) z)

def mass (a : ℝ) (L : ℕ) (A : Mask) := ∫ z, low L (original K β x y a z) A ∂ν

theorem low_nn (a : ℝ) (L : ℕ) (A : Mask) (z : Seed) :
    0 ≤ low L (original K β x y a z) A := by unfold low; split_ifs <;> positivity

theorem low_int (a : ℝ) (L : ℕ) (A : Mask) :
    Integrable (fun z => low L (original K β x y a z) A) ν := by
  have hm (s : Signs) : Measurable (fun z => original K β x y a z s) :=
    (correlation_meas ..).comp (combine_meas _)
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    unfold low
    split_ifs
    · simp only [coeff, Fintype.expect_eq_sum_div_card]
      fun_prop
    · exact measurable_const
  · rw [Real.norm_eq_abs, abs_of_nonneg (low_nn ..)]
    unfold low
    split_ifs
    · exact (single_le_sum (f := fun U => coeff (original K β x y a z) U ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ A)).trans (sign_unit _ (fun _ => correlation_abs ..))
    · norm_num

theorem low_forced (hK : IsStochSymm K) (hβ : 0 < β) (a : ℝ) (L : ℕ)
    (P : Finset (Pairs n)) :
    loadOn (mass (M := M) K β x y a L) (fun A => A.image Prod.fst) P ≤
      (removalCost P.card ^ 2 * cost M a β ^ P.card) * ∏ e ∈ P, weight K e := by
  let F := fun (A : Mask) (z : Seed) => if P ⊆ A.image Prod.fst then
    low L (original K β x y a z) A else 0
  have hi (A) : Integrable (F A) ν := by
    by_cases h : P ⊆ A.image Prod.fst
    · simpa only [F, ite_eq_left h] using low_int K β x y a L A
    · simp [F, h]
  have he : loadOn (mass (M := M) K β x y a L) (fun A => A.image Prod.fst) P =
      ∫ z, ∑ A, F A z ∂ν := by
    rw [integral_finsetSum _ fun A _ => hi A]
    unfold loadOn mass
    apply sum_congr rfl
    intro A _
    by_cases h : P ⊆ A.image Prod.fst <;> simp [F, h]
  obtain ⟨hp, hr⟩ := envelope_prod (M := M) a β P (weight K) (fun _ => hK.2.1 _ _)
  rw [he, mul_assoc, ← hr, ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ fun A _ => hi A) (hp.const_mul _)
  intro z
  have hs := sign_mass_bound P (fun s : Signs => combine (first a s) z)
    (first_flip a z) (fun e => envelope a (z e)) (fun e => envelope_nn ..)
    (fun s e => envelope_le a s z e) (spinAmplitude K β) (spinPair x y)
    (fun e => β * Real.sqrt (weight K e)) (fun _ => by positivity)
    (spin_amplitude_bound K β hβ) (fun σ => (KernelFacts_abs_spinPair x y σ).le)
  apply le_trans _ hs
  apply sum_le_sum
  intro A _
  have hfun : original K β x y a z =
      fun s => avg (spinAmplitude K β) (combine (first a s) z) (spinPair x y) :=
    funext fun s => correlation_avg K β x y _
  simp only [F, low, hfun]
  split_ifs <;> first | exact le_rfl | exact sq_nonneg _

end SpinGlassHighDim.SignNoise
end
