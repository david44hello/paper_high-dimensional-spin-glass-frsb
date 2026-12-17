-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.GaussianMass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A bound uniform in the vertex count -/

@[expose] public section
noncomputable section
namespace SpinGlassHighDim.SignNoise
open Finset
open scoped BigOperators


open MeasureTheory
variable {M : Type} [Fintype M] [DecidableEq M]

def volumeBound (M : Type) [Fintype M] (a β : ℝ) (L : ℕ) :=
  ∑ j ∈ range (L + 1), |removalCost j ^ 2 * cost M a β ^ j|

theorem volumeBound_nn (M : Type) [Fintype M] (a β : ℝ) (L : ℕ) :
    0 ≤ volumeBound M a β L := sum_nonneg fun _ _ => abs_nonneg _

variable {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (x y : Fin n)
local notation "Signs" => Bits (Pairs n × M)
local notation "Mask" => Finset (Pairs n × M)
local notation "Seed" => Pairs n → Option M → ℝ
local notation "ν" => copies (Pairs n) (Option M)
local notation "γn" => stdGaussian (Pairs n)

theorem total_low (hK : IsStochSymm K) (hβ : 0 < β) (hxy : x ≠ y)
    (a δ : ℝ) (hδ : 0 ≤ δ) (hk : ∀ i j, K i j ≤ δ) (L : ℕ) :
    (∑ A : Mask, mass K β x y a L A) ≤
      branching L L * δ * volumeBound M a β L := by
  apply cut_bound (mass K β x y a L) (fun A : Mask => A.image Prod.fst)
    x y hxy (fun A => integral_nonneg (low_nn K β x y a L A)) _ L _ K hK δ hδ hk _ (volumeBound_nn ..)
  · intro P hP
    have h := Finset.single_le_sum
      (f := fun j => |removalCost j ^ 2 * cost M a β ^ j|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le hP))
    exact (low_forced K β x y hK hβ a L P).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans h) (prod_nonneg fun e _ => hK.2.1 _ _))
  · intro A hA
    by_contra he
    have hzero (z : Seed) : coeff (original K β x y a z) A = 0 := by
      by_contra h
      exact he (bridge_support K β x y a z A h)
    apply hA
    simp [mass, low, hzero]
  · intro A hA
    by_contra he
    apply hA
    simp [mass, low, he]

def noiseMean (ρ : ℝ) :=
  ∫ g, ∫ g', correlation K β x y g * correlation K β x y (corrDisorder ρ g g') ∂γn ∂γn

def sampleProduct (a b c : ℝ) (u : Pairs n → M) (s : Signs) (z : Seed) :=
  original K β x y a z s * correlation K β x y (combine (second b c s u) z)

theorem sample_int (a b c : ℝ) (u : Pairs n → M) (s : Signs) :
    Integrable (sampleProduct K β x y a b c u s) ν := by
  refine Integrable.of_bound ?_ 1 (ae_of_all _ fun z => ?_)
  · exact (((correlation_meas K β x y).comp (combine_meas (first a s))).mul
      ((correlation_meas K β x y).comp (combine_meas (second b c s u)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, sampleProduct, original, abs_mul]
    exact (mul_le_mul (correlation_abs ..) (correlation_abs ..) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)

theorem sample_mean (a b c ρ : ℝ) (hr : 0 ≤ 1 - ρ ^ 2)
    (ha : Fintype.card M * a ^ 2 = 1)
    (hb : (Fintype.card M - 1 : ℝ) * b ^ 2 + c ^ 2 = 1)
    (hc : (Fintype.card M - 1 : ℝ) * (a * b) = ρ)
    (u : Pairs n → M) (s : Signs) :
    (∫ z, sampleProduct K β x y a b c u s z ∂ν) = noiseMean K β x y ρ := by
  let H := fun p : (Pairs n → ℝ) × (Pairs n → ℝ) =>
    correlation K β x y p.1 * correlation K β x y p.2
  have hm : Measurable H :=
    ((correlation_meas ..).comp measurable_fst).mul ((correlation_meas ..).comp measurable_snd)
  let r := fun p : (Pairs n → ℝ) × (Pairs n → ℝ) => (p.1, corrDisorder ρ p.1 p.2)
  have hm' : Measurable r :=
    measurable_fst.prodMk (KernelFacts_corr_measurable ρ)
  have hi : Integrable (fun p => H (r p)) (Measure.prod γn γn) := by
    exact Integrable.of_bound (hm.comp hm').aestronglyMeasurable 1
      (ae_of_all _ (fun p => KernelFacts_corrProd_norm_le K β ρ x y p))
  have he := congrArg (fun μ => ∫ p, H p ∂μ) (coupling s u hr ha hb hc)
  have hm₁ : Measurable (fun z => (combine (first a s) z, combine (second b c s u) z)) :=
    (combine_meas _).prodMk (combine_meas _)
  rw [integral_map hm₁.aemeasurable hm.aestronglyMeasurable,
    integral_map hm'.aemeasurable hm.aestronglyMeasurable, integral_prod _ hi] at he
  exact he

theorem average_integral {ι X : Type} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    {μ : Measure X} (f : ι → X → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (r : ℝ) (he : ∀ i, (∫ x, f i x ∂μ) = r) :
    Integrable (fun x => 𝔼 i, f i x) μ ∧ (∫ x, 𝔼 i, f i x ∂μ) = r := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  refine ⟨(integrable_finsetSum _ (fun i _ => hf i)).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun i _ => hf i), ← Fintype.expect_eq_sum_div_card]
  simp_rw [he, Fintype.expect_const]

theorem uniform_estimate [Nonempty M] (hK : IsStochSymm K) (hβ : 0 < β) (hxy : x ≠ y)
    (a b c ρ : ℝ) (hr : 0 ≤ 1 - ρ ^ 2)
    (ha : Fintype.card M * a ^ 2 = 1)
    (hb : (Fintype.card M - 1 : ℝ) * b ^ 2 + c ^ 2 = 1)
    (hc : (Fintype.card M - 1 : ℝ) * (a * b) = ρ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hk : ∀ i j, K i j ≤ δ) (L : ℕ) (t : ℝ) :
    2 * t * noiseMean K β x y ρ ≤
      branching L L * δ * volumeBound M a β L + rate M ^ L + t ^ 2 := by
  have hinner (u : Pairs n → M) := average_integral (sampleProduct K β x y a b c u)
    (sample_int K β x y a b c u) _ (sample_mean K β x y a b c ρ hr ha hb hc u)
  obtain ⟨hi,he⟩ := average_integral
    (fun (u : Pairs n → M) z => 𝔼 s, sampleProduct K β x y a b c u s z)
    (fun u => (hinner u).1) _ (fun u => (hinner u).2)
  have hm := integrable_finsetSum univ (fun A _ => low_int (M := M) K β x y a L A)
  have hbound := integral_mono (hi.const_mul (2 * t))
    ((hm.add (integrable_const (rate M ^ L))).add (integrable_const (t ^ 2))) (by
      intro z
      exact erased_correlation (original K β x y a z)
        (fun u s => correlation K β x y (combine (second b c s u) z))
        (fun s => correlation_abs ..) (fun _ _ => correlation_abs ..)
        (fun u => coefficient_erase (correlation K β x y) b c z u) t L)
  simp only [Pi.add_apply, integral_const_mul, he] at hbound
  have hm' : Integrable (fun z => (∑ A, low L (original K β x y a z) A) + rate M ^ L) ν :=
    hm.add (integrable_const _)
  rw [integral_add hm' (integrable_const _), integral_add hm (integrable_const _)] at hbound
  simp only [integral_const, probReal_univ, one_smul] at hbound
  apply le_trans hbound
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  rw [integral_finsetSum _ fun A _ => low_int K β x y a L A]
  exact total_low K β x y hK hβ hxy a δ hδ hk L

end SpinGlassHighDim.SignNoise
end
