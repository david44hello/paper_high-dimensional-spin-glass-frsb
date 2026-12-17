-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Proofs.GaussResponse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Probability.Independence.Basic

/-!
# Gaussian interpolation with a deterministic offset

Two Gaussian Hamiltonians `H_a` and `H_b` with independent disorders and a common deterministic
offset `c` are interpolated by `√t H_a + √(1-t) H_b + c`, written as one coefficient path on the
disjoint union of the two index sets. The derivative of the expected log partition function is
`½ E⟨Δ(σ¹,σ¹) - Δ(σ¹,σ²)⟩_t` with `Δ = C_a - C_b` the difference of covariances. The mean value
theorem then compares the two endpoint free energies: a uniform bound on the covariance gap
bounds their difference, and a nonnegative gap orders them.
-/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory ProbabilityTheory

namespace Gauss
open Filter Topology

/-- Restricting an i.i.d. standard Gaussian family to an injectively embedded index set gives an
i.i.d. standard Gaussian family. -/
theorem disorder_map {ι κ : Type} [Fintype ι] [Fintype κ] (j : κ → ι)
    (hj : Function.Injective j) :
    MeasurePreserving (fun g : ι → ℝ => fun k => g (j k)) (stdGaussian ι) (stdGaussian κ) := by
  unfold stdGaussian
  refine ⟨by fun_prop, ?_⟩
  have hi : iIndepFun (fun i (g : ι → ℝ) => g i)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hm := (iIndepFun_iff_map_fun_eq_pi_map
    (fun k => (measurable_pi_apply (j k)).aemeasurable)).mp (hi.precomp hj)
  refine hm.trans ?_
  congr 1
  funext k
  exact (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) (j k)).map_eq

/-- Integrating a function of a sub-family of the disorder. -/
theorem integral_restrict {ι κ : Type} [Fintype ι] [Fintype κ] (j : κ → ι)
    (hj : Function.Injective j) (F : (κ → ℝ) → ℝ) (hF : AEStronglyMeasurable F (stdGaussian κ)) :
    ∫ w, F (fun k => w (j k)) ∂stdGaussian ι = ∫ g, F g ∂stdGaussian κ := by
  have hu := disorder_map j hj
  have hm := hF
  rw [← hu.map_eq] at hm
  conv_rhs => rw [← hu.map_eq]
  exact (integral_map hu.measurable.aemeasurable hm).symm

variable {S ι κ : Type} [Fintype S] [DecidableEq S] [Fintype ι] [Fintype κ]
  (a : (S → Bool) → ι → ℝ) (b : (S → Bool) → κ → ℝ) (c : (S → Bool) → ℝ)

/-- The coefficient path `√t a ⊕ √(1-t) b` on the disjoint union of the index sets. -/
noncomputable def path (t : ℝ) (σ : S → Bool) : (ι ⊕ κ) → ℝ :=
  Sum.elim (fun i => Real.sqrt t * a σ i) (fun k => Real.sqrt (1 - t) * b σ k)

/-- The velocity of the coefficient path on `(0,1)`. -/
noncomputable def velocity (t : ℝ) (σ : S → Bool) : (ι ⊕ κ) → ℝ :=
  Sum.elim (fun i => 1 / (2 * Real.sqrt t) * a σ i)
    (fun k => -1 / (2 * Real.sqrt (1 - t)) * b σ k)

/-- The covariance gap `Δ(σ,σ) - Δ(σ,τ)` with `Δ = C_a - C_b`. -/
def gap (σ τ : S → Bool) : ℝ :=
  (cov a σ σ - cov b σ σ) - (cov a σ τ - cov b σ τ)

omit [Fintype S] [DecidableEq S] in
theorem response_path {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (σ τ : S → Bool) :
    covTest (path a b t) (velocity a b t) σ τ = (1 / 2 : ℝ) * gap a b σ τ := by
  have ht₁ := (Real.sqrt_pos.mpr ht.1).ne'
  have ht₂ := (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
  have hleft (i : ι) :
      1 / (2 * Real.sqrt t) * a σ i * (Real.sqrt t * a σ i - Real.sqrt t * a τ i) =
        (1 / 2 : ℝ) * (a σ i * a σ i - a σ i * a τ i) := by field_simp
  have hright (k : κ) :
      -1 / (2 * Real.sqrt (1 - t)) * b σ k *
        (Real.sqrt (1 - t) * b σ k - Real.sqrt (1 - t) * b τ k) =
        -(1 / 2 : ℝ) * (b σ k * b σ k - b σ k * b τ k) := by field_simp
  simp only [covTest, Fintype.sum_sum_type, path, velocity, Sum.elim_inl, Sum.elim_inr,
    hleft, hright, ← Finset.mul_sum, Finset.sum_sub_distrib, gap, cov]
  ring

/-- The interpolated expected log partition function `φ(t)`. -/
noncomputable def interp (t : ℝ) : ℝ := freeEnergy (path a b t) c

theorem interp_deriv {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (interp a b c)
      ((1 / 2 : ℝ) * ∫ w, pair (offHam (path a b t) c w) (gap a b) ∂stdGaussian (ι ⊕ κ)) t := by
  have hc (σ : S → Bool) (i) : ContinuousAt (fun x => velocity a b x σ i) t := by
    cases i with
    | inl i =>
      exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id.sqrt)
        (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr ht.1).ne')).mul continuousAt_const
    | inr k =>
      exact (continuousAt_const.div (continuousAt_const.mul
        (continuousAt_const.sub continuousAt_id).sqrt)
        (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne')).mul
          continuousAt_const
  have hd : ∀ᶠ x in 𝓝 t, ∀ σ i,
      HasDerivAt (fun y => path a b y σ i) (velocity a b x σ i) x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    intro σ i
    cases i with
    | inl i => exact (Real.hasDerivAt_sqrt hx.1.ne').mul_const (a σ i)
    | inr k => exact (((hasDerivAt_id' x).const_sub 1).sqrt
        (sub_pos.mpr hx.2).ne').mul_const (b σ k)
  have h := energy_deriv (path a b) (velocity a b) c hc hd
  have hp (H : (S → Bool) → ℝ) : pair H (covTest (path a b t) (velocity a b t)) =
      (1 / 2 : ℝ) * pair H (gap a b) := by
    simp only [pair, response_path _ _ ht, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hp, integral_const_mul] at h
  exact h

theorem interp_continuous : Continuous (interp a b c) :=
  energy_continuous (path a b) c fun σ i => by
    cases i <;> simp only [path, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

omit [Fintype S] [DecidableEq S] in
theorem offHam_path_one (w : (ι ⊕ κ) → ℝ) :
    offHam (path a b 1) c w = offHam a c (fun i => w (Sum.inl i)) := by
  funext σ
  simp [offHam, path, Fintype.sum_sum_type]

omit [Fintype S] [DecidableEq S] in
theorem offHam_path_zero (w : (ι ⊕ κ) → ℝ) :
    offHam (path a b 0) c w = offHam b c (fun k => w (Sum.inr k)) := by
  funext σ
  simp [offHam, path, Fintype.sum_sum_type]

theorem interp_one : interp a b c 1 = freeEnergy a c := by
  unfold interp freeEnergy logZ
  simp_rw [offHam_path_one]
  exact integral_restrict Sum.inl Sum.inl_injective (logZ a c)
    (logZ_integrable a c).aestronglyMeasurable

theorem interp_zero : interp a b c 0 = freeEnergy b c := by
  unfold interp freeEnergy logZ
  simp_rw [offHam_path_zero]
  exact integral_restrict Sum.inr Sum.inr_injective (logZ b c)
    (logZ_integrable b c).aestronglyMeasurable

/-- The mean value theorem along the interpolation. -/
theorem interp_mvt : ∃ t ∈ Set.Ioo (0 : ℝ) 1,
    freeEnergy a c - freeEnergy b c =
      (1 / 2 : ℝ) * ∫ w, pair (offHam (path a b t) c w) (gap a b) ∂stdGaussian (ι ⊕ κ) := by
  obtain ⟨t, ht, hs⟩ := exists_hasDerivAt_eq_slope (interp a b c)
    (fun t => (1 / 2 : ℝ) * ∫ w, pair (offHam (path a b t) c w) (gap a b) ∂stdGaussian (ι ⊕ κ))
    zero_lt_one (interp_continuous a b c).continuousOn fun t ht => interp_deriv a b c ht
  refine ⟨t, ht, ?_⟩
  rw [hs, interp_one, interp_zero, sub_zero, div_one]

end Gauss

open Gauss in
/-- **Gaussian comparison with a deterministic offset.** If the covariance gap
`(C_a - C_b)(σ,σ) - (C_a - C_b)(σ,τ)` is bounded by `C` in absolute value, then the expected log
partition functions of `∑_k a(σ,k) g_k + c(σ)` and `∑_k b(σ,k) g'_k + c(σ)` differ by at most
`C/2`. -/
theorem gauss_interp_abs_le {S ι κ : Type} [Fintype S] [DecidableEq S] [Fintype ι] [Fintype κ]
    (a : (S → Bool) → ι → ℝ) (b : (S → Bool) → κ → ℝ) (c : (S → Bool) → ℝ) (C : ℝ)
    (hC : ∀ σ τ, |gap a b σ τ| ≤ C) :
    |freeEnergy a c - freeEnergy b c| ≤ C / 2 := by
  have : IsProbabilityMeasure (stdGaussian (ι ⊕ κ)) := by unfold stdGaussian; infer_instance
  obtain ⟨t, -, ht⟩ := interp_mvt a b c
  rw [ht, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hI := norm_integral_le_of_norm_le_const (μ := stdGaussian (ι ⊕ κ)) (C := C)
    (f := fun w => pair (offHam (path a b t) c w) (gap a b))
    (ae_of_all _ fun w => (Real.norm_eq_abs _).symm ▸ pair_abs_le _ _ C hC)
  rw [Real.norm_eq_abs, probReal_univ, mul_one] at hI
  linarith

open Gauss in
/-- **Gaussian monotonicity with a deterministic offset.** If the covariance gap
`(C_a - C_b)(σ,σ) - (C_a - C_b)(σ,τ)` is nonnegative, then
`E log ∑_σ exp(∑_k b(σ,k) g'_k + c(σ)) ≤ E log ∑_σ exp(∑_k a(σ,k) g_k + c(σ))`. -/
theorem gauss_interp_mono {S ι κ : Type} [Fintype S] [DecidableEq S] [Fintype ι] [Fintype κ]
    (a : (S → Bool) → ι → ℝ) (b : (S → Bool) → κ → ℝ) (c : (S → Bool) → ℝ)
    (hgap : ∀ σ τ, 0 ≤ gap a b σ τ) :
    freeEnergy b c ≤ freeEnergy a c := by
  obtain ⟨t, -, ht⟩ := interp_mvt a b c
  have hI : 0 ≤ ∫ w, pair (offHam (path a b t) c w) (gap a b) ∂stdGaussian (ι ⊕ κ) :=
    integral_nonneg fun w => pair_nonneg _ _ hgap
  linarith

end SpinGlassHighDim
