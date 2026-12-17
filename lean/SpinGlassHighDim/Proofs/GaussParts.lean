-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Model
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gaussian integration by parts for a finite product

The one-coordinate identity follows by differentiating the density on the
real line. A fresh independent standard normal can replace any coordinate
without changing the joint law, so Fubini reduces the product case to it.
-/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory ProbabilityTheory

namespace GaussParts

private theorem density_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(gaussianPDFReal 0 1 x * x)) x := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hd := ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  convert hd using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

private theorem density_integrable {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hf
  have hi := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
    (ae_of_all volume fun _ => gaussianPDF_lt_top)).mp hf
  simpa only [toReal_gaussianPDF, smul_eq_mul] using hi

theorem one {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf : Integrable f (gaussianReal 0 1)) (hf' : Integrable f' (gaussianReal 0 1))
    (hxf : Integrable (fun x => x * f x) (gaussianReal 0 1)) :
    ∫ x, x * f x ∂(gaussianReal 0 1) = ∫ x, f' x ∂(gaussianReal 0 1) := by
  let u := gaussianPDFReal 0 1
  let u' := fun x => -(u x * x)
  have hi : Integrable (u' * f) := by
    simpa only [Pi.mul_def, u', u, neg_mul, mul_assoc, Pi.neg_def] using
      (density_integrable hxf).neg
  have hp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (u' := u')
    (v := f) (v' := f') (fun x _ => density_deriv x) (fun x _ => hd x)
    (density_integrable hf') hi (density_integrable hf)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simpa only [smul_eq_mul, u, u', neg_mul, mul_assoc, integral_neg, neg_neg] using hp.symm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem refresh (i : ι) :
    MeasurePreserving (fun z : (ι → ℝ) × ℝ => Function.update z.1 i z.2)
      ((stdGaussian ι).prod (gaussianReal 0 1)) (stdGaussian ι) := by
  have hm : Measurable (fun z : (ι → ℝ) × ℝ => Function.update z.1 i z.2) :=
    measurable_update'
  refine ⟨hm, Eq.symm ?_⟩
  unfold stdGaussian
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he :
      (fun z : (ι → ℝ) × ℝ => Function.update z.1 i z.2) ⁻¹' (Set.univ.pi s) =
        ((↑(Finset.univ.erase i) : Set ι).pi s) ×ˢ s i := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod,
      Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h
      exact ⟨fun j hj => by simpa [Function.update_of_ne hj] using h j, by simpa using h i⟩
    · rintro ⟨h, hi⟩ j
      by_cases hj : j = i
      · simpa [hj]
      · simpa [Function.update_of_ne hj] using h j hj
  rw [he, Measure.prod_prod, Measure.pi_pi_finset, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem product (i : ι) (f f' : (ι → ℝ) → ℝ)
    (hd : ∀ g x, HasDerivAt (fun y => f (Function.update g i y)) (f' (Function.update g i x)) x)
    (hf : Integrable f (stdGaussian ι)) (hf' : Integrable f' (stdGaussian ι))
    (hxf : Integrable (fun g => g i * f g) (stdGaussian ι)) :
    ∫ g, g i * f g ∂stdGaussian ι = ∫ g, f' g ∂stdGaussian ι := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  let μ := (stdGaussian ι).prod (gaussianReal 0 1)
  let u := fun z : (ι → ℝ) × ℝ => Function.update z.1 i z.2
  have h (F : (ι → ℝ) → ℝ) (hF : Integrable F (stdGaussian ι)) :
      Integrable (fun z => F (u z)) μ ∧
      (∫ g, F g ∂stdGaussian ι) =
        ∫ g, ∫ x, F (Function.update g i x) ∂(gaussianReal 0 1) ∂stdGaussian ι := by
    have hu := refresh i
    have hi : Integrable (fun z => F (u z)) μ :=
      (hu.integrable_comp hF.aestronglyMeasurable).mpr hF
    refine ⟨hi, Eq.trans ?_ (integral_prod _ hi)⟩
    have hm := hF.aestronglyMeasurable
    rw [← hu.map_eq] at hm
    conv_lhs => rw [← hu.map_eq]
    exact integral_map hu.measurable.aemeasurable hm
  rw [(h _ hxf).2, (h _ hf').2]
  apply integral_congr_ae
  filter_upwards [(h _ hf).1.prod_right_ae, (h _ hf').1.prod_right_ae,
    (h _ hxf).1.prod_right_ae] with g hg hg' hgx
  simp only [u, Function.update_self] at hg hg' hgx ⊢
  exact one (hd g) hg hg' hgx

end GaussParts
end SpinGlassHighDim
