-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.RootedTrees
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multivariate Gaussian moment determinacy, polynomial `L²` density, and uniform rootwise limits

This file supplies the analytic bridges used in Lemmas A.2 (`lem:tap`) and A.4 (`lem:uniform`):
* `norm_exp_mul_I_sub_sum_le`: elementary Taylor remainder bound
  `‖exp(i u) - ∑_{m<N} (i u)^m / m!‖ ≤ |u|^N / N!`;
* `integral_exp_linear_stdGaussian`: exponential moments of linear combinations of i.i.d.
  standard normals;
* `measure_eq_of_mvPoly_integrals_eq_gaussian`: moment determinacy of any (possibly singular)
  multivariate centered Gaussian law `Law(A Z)` via characteristic functions;
* `exists_mvPoly_l2_close_gaussian`: density of multivariate polynomials in `L²(Law(A Z))` for
  bounded continuous functions (via Fourier uniqueness);
* `tendsto_expectation_boundedContinuous_uniform` and `tendsto_expectation_sq_diff_uniform`:
  uniform rootwise convergence over all simple `D`-regular graphs `G` and roots `r` from
  Lemma A.1 (`lem:rooted`) and hypercube state evolution (`[EA, Prop 5.6]`).
-/

@[expose] public section

namespace SpinGlassHighDim

open MeasureTheory ProbabilityTheory Filter Topology BigOperators

/-! ## Elementary continuity and measurable-equivalence helpers -/

theorem continuous_mulVec {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    Continuous (fun z : Fin K → ℝ => A.mulVec z) := by
  refine continuous_pi fun i => ?_
  change Continuous (fun z : Fin K → ℝ => ∑ j : Fin K, A i j * z j)
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

theorem finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

theorem continuous_mvPoly_eval {K : ℕ} (P : MvPolynomial (Fin K) ℝ) :
    Continuous (fun x : Fin K → ℝ => MvPolynomial.eval x P) := by
  have heq : (fun x : Fin K → ℝ => MvPolynomial.eval x P) =
      fun x => ∑ d ∈ P.support, P.coeff d * ∏ i : Fin K, x i ^ d i := by
    funext x; rw [MvPolynomial.eval_eq']
  rw [heq]
  exact continuous_finsetSum _ fun d _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => (continuous_apply i).pow (d i))

noncomputable def toEuclideanMeasEquiv (K : ℕ) : (Fin K → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin K) where
  toEquiv := (WithLp.equiv 2 (Fin K → ℝ)).symm
  measurable_toFun := (WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).symm.continuous_of_finiteDimensional.measurable
  measurable_invFun := (WithLp.linearEquiv 2 ℝ (Fin K → ℝ)).continuous_of_finiteDimensional.measurable

/-! ## Elementary complex exponential Taylor remainder -/

/-- Taylor remainder bound: `‖exp (u * I) - ∑_{m < N} (u * I)^m / m!‖ ≤ |u|^N / N!`. -/
theorem norm_exp_mul_I_sub_sum_le (u : ℝ) (N : ℕ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range N, ((u : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ ≤
      |u| ^ N / (N.factorial : ℝ) := by
  induction N generalizing u with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    rw [Complex.norm_exp_ofReal_mul_I]
  | succ N ih =>
    let R : ℕ → ℝ → ℂ := fun k t =>
      Complex.exp ((t : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range k, ((t : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)
    have hR0 : R (N + 1) 0 = 0 := by
      simp [R, Finset.sum_range_succ']
    have hderiv : ∀ t : ℝ, HasDerivAt (R (N + 1)) (Complex.I * R N t) t := by
      intro t
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
          (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) (1 * Complex.I) t :=
          (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
        simpa [one_mul] using h1.cexp
      have hsum : HasDerivAt
          (fun x : ℝ => ∑ m ∈ Finset.range (N + 1), ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ))
          (Complex.I * ∑ m ∈ Finset.range N, ((t : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) t := by
        have heq_f : (fun x : ℝ => ∑ m ∈ Finset.range (N + 1),
              ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) =
            fun x : ℝ => (∑ m ∈ Finset.range N,
              ((x : ℂ) * Complex.I) ^ (m + 1) / ((m + 1).factorial : ℂ)) + 1 := by
          funext x
          rw [Finset.sum_range_succ']
          simp
        rw [heq_f]
        have hterms : HasDerivAt
            (fun x : ℝ => ∑ m ∈ Finset.range N,
              ((x : ℂ) * Complex.I) ^ (m + 1) / ((m + 1).factorial : ℂ))
            (∑ m ∈ Finset.range N,
              Complex.I * (((t : ℂ) * Complex.I) ^ m / (m.factorial : ℂ))) t := by
          refine HasDerivAt.fun_sum fun m _ => ?_
          have hpow : HasDerivAt (fun x : ℝ => ((x : ℂ) * Complex.I) ^ (m + 1))
              (((m + 1 : ℕ) : ℂ) * ((t : ℂ) * Complex.I) ^ m * Complex.I) t := by
            have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I t := by
              simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
            exact h1.pow (m + 1)
          have hdiv := hpow.div_const (((m + 1).factorial : ℂ))
          convert hdiv using 1
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          field_simp [hne]
        have hadd := hterms.add_const (1 : ℂ)
        simpa [Finset.mul_sum] using hadd
      have hsub := hexp.sub hsum
      convert hsub using 1
      simp only [R]; ring
    have hcont : Continuous (fun t : ℝ => Complex.I * R N t) := by
      unfold R; fun_prop
    have hftc : R (N + 1) u = ∫ t in (0 : ℝ)..u, Complex.I * R N t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (hcont.intervalIntegrable 0 u)
      rw [h, hR0, sub_zero]
    change ‖R (N + 1) u‖ ≤ |u| ^ (N + 1) / ((N + 1).factorial : ℝ)
    rw [hftc]
    have hnorm_le : ∀ t : ℝ, ‖Complex.I * R N t‖ ≤ |t| ^ N / (N.factorial : ℝ) := by
      intro t
      rw [norm_mul, Complex.norm_I, one_mul]
      exact ih t
    have hcont_r : Continuous (fun t : ℝ => |t| ^ N / (N.factorial : ℝ)) := by fun_prop
    rcases le_or_gt 0 u with hu | hu
    · have h2 : ‖∫ t in (0 : ℝ)..u, Complex.I * R N t‖ ≤
          ∫ t in (0 : ℝ)..u, |t| ^ N / (N.factorial : ℝ) :=
        intervalIntegral.norm_integral_le_of_norm_le hu
          (ae_of_all _ fun t _ => hnorm_le t) (hcont_r.intervalIntegrable 0 u)
      have hpos : ∫ t in (0 : ℝ)..u, |t| ^ N / (N.factorial : ℝ) =
          ∫ t in (0 : ℝ)..u, t ^ N / (N.factorial : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hu] at ht
        rw [abs_of_nonneg ht.1]
      rw [hpos, intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero N),
        sub_zero, div_div] at h2
      have hcast : ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) = ((N + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [abs_of_nonneg hu, ← hcast, mul_comm ((N + 1 : ℕ) : ℝ)]
      simpa [Nat.cast_add, Nat.cast_one, mul_comm] using h2
    · rw [intervalIntegral.integral_symm u 0, norm_neg]
      have h2 : ‖∫ t in u..(0 : ℝ), Complex.I * R N t‖ ≤
          ∫ t in u..(0 : ℝ), |t| ^ N / (N.factorial : ℝ) :=
        intervalIntegral.norm_integral_le_of_norm_le hu.le
          (ae_of_all _ fun t _ => hnorm_le t) (hcont_r.intervalIntegrable u 0)
      have hneg : ∫ t in u..(0 : ℝ), |t| ^ N / (N.factorial : ℝ) =
          ∫ t in u..(0 : ℝ), (-t) ^ N / (N.factorial : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hu.le] at ht
        rw [abs_of_nonpos ht.2]
      have hsub : ∫ t in u..(0 : ℝ), (-t) ^ N / (N.factorial : ℝ) =
          ∫ s in (0 : ℝ)..(-u), s ^ N / (N.factorial : ℝ) := by
        have := intervalIntegral.integral_comp_neg (fun s : ℝ => s ^ N / (N.factorial : ℝ))
          (a := u) (b := 0)
        simpa using this
      rw [hneg, hsub, intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero N),
        sub_zero, div_div] at h2
      have hcast : ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) = ((N + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [abs_of_neg hu, ← hcast, mul_comm ((N + 1 : ℕ) : ℝ)]
      simpa [Nat.cast_add, Nat.cast_one, mul_comm] using h2

/-! ## Exponential moments and Gaussian linear combinations -/

/-- Exponential moment of any linear combination of i.i.d. standard normals. -/
theorem integrable_and_integral_exp_linear_stdGaussian {K : ℕ} (c : Fin K → ℝ) :
    Integrable (fun z : Fin K → ℝ => Real.exp (∑ k, c k * z k)) (stdGaussian (Fin K)) ∧
    ∫ z : Fin K → ℝ, Real.exp (∑ k, c k * z k) ∂(stdGaussian (Fin K)) =
      Real.exp ((1 / 2 : ℝ) * ∑ k, c k ^ 2) := by
  have heq : (fun z : Fin K → ℝ => Real.exp (∑ k, c k * z k)) =
      fun z => ∏ k, Real.exp (c k * z k) := by
    funext z; exact Real.exp_sum _ _
  have hi : ∀ k : Fin K, Integrable (fun x : ℝ => Real.exp (c k * x)) (gaussianReal 0 1) :=
    fun k => integrable_exp_mul_gaussianReal (c k)
  rw [heq]
  refine ⟨?_, ?_⟩
  · unfold stdGaussian
    exact Integrable.fintype_prod (f := fun k x => Real.exp (c k * x)) hi
  · unfold stdGaussian
    rw [integral_fintype_prod_eq_prod (f := fun k x => Real.exp (c k * x))]
    have h1d : ∀ k : Fin K,
        ∫ x : ℝ, Real.exp (c k * x) ∂(gaussianReal 0 1) = Real.exp ((1 / 2 : ℝ) * c k ^ 2) := by
      intro k
      have hmgf := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := 1)) (c k)
      unfold mgf at hmgf
      simpa [mul_comm, div_eq_inv_mul] using hmgf
    simp_rw [h1d, ← Real.exp_sum, Finset.mul_sum]

/-- Multivariate polynomial representing a linear functional `∑ k, t k * X_k`. -/
noncomputable def linearMvPoly {K : ℕ} (t : Fin K → ℝ) : MvPolynomial (Fin K) ℝ :=
  ∑ k : Fin K, MvPolynomial.C (t k) * MvPolynomial.X k

theorem eval_linearMvPoly {K : ℕ} (t x : Fin K → ℝ) :
    MvPolynomial.eval x (linearMvPoly t) = ∑ k : Fin K, t k * x k := by
  simp [linearMvPoly, map_sum, map_mul]

/-- Bound `E[(∑ k, c k * z k)^{2N}] / (2N)! ≤ 2 * exp(2 * ∑ c_k²) / 4^N`. -/
theorem gaussian_linear_even_moment_div_factorial_le {K : ℕ} (c : Fin K → ℝ) (N : ℕ) :
    (∫ z : Fin K → ℝ, (∑ k, c k * z k) ^ (2 * N) ∂(stdGaussian (Fin K))) /
        ((2 * N).factorial : ℝ) ≤
      2 * Real.exp (2 * ∑ k, c k ^ 2) / (4 : ℝ) ^ N := by
  have hfac : (0 : ℝ) < (2 * N).factorial := by positivity
  have h4N : (0 : ℝ) < (4 : ℝ) ^ N := by positivity
  have hpt : ∀ z : Fin K → ℝ,
      (2 : ℝ) ^ (2 * N) * ((∑ k, c k * z k) ^ (2 * N) / ((2 * N).factorial : ℝ)) ≤
        Real.exp (∑ k, (2 * c k) * z k) + Real.exp (∑ k, (-2 * c k) * z k) := by
    intro z
    set y := ∑ k, c k * z k
    have h1 : |2 * y| ^ (2 * N) / ((2 * N).factorial : ℝ) ≤ Real.exp |2 * y| :=
      Real.pow_div_factorial_le_exp |2 * y| (abs_nonneg _) (2 * N)
    have hpow : |2 * y| ^ (2 * N) = (2 : ℝ) ^ (2 * N) * y ^ (2 * N) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
      congr 1
      rw [pow_mul, sq_abs, ← pow_mul]
    have hsum1 : 2 * y = ∑ k, (2 * c k) * z k := by
      simp [y, Finset.mul_sum, mul_assoc]
    have hsum2 : -(2 * y) = ∑ k, (-2 * c k) * z k := by
      simp [y, ← Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]
    have hexp : Real.exp |2 * y| ≤ Real.exp (2 * y) + Real.exp (-(2 * y)) := by
      rcases le_or_gt 0 (2 * y) with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(2 * y))]
      · rw [abs_of_neg h]; linarith [Real.exp_pos (2 * y)]
    rw [hpow, mul_div_assoc] at h1
    rw [← hsum1, ← hsum2]
    exact h1.trans hexp
  have hint_rhs : Integrable (fun z : Fin K → ℝ =>
      Real.exp (∑ k, (2 * c k) * z k) + Real.exp (∑ k, (-2 * c k) * z k))
      (stdGaussian (Fin K)) :=
    (integrable_and_integral_exp_linear_stdGaussian (fun k => 2 * c k)).1.add
      (integrable_and_integral_exp_linear_stdGaussian (fun k => -2 * c k)).1
  have hint_lhs : Integrable (fun z : Fin K → ℝ =>
      (2 : ℝ) ^ (2 * N) * ((∑ k, c k * z k) ^ (2 * N) / ((2 * N).factorial : ℝ)))
      (stdGaussian (Fin K)) := by
    have hcont : Continuous (fun z : Fin K → ℝ =>
        (2 : ℝ) ^ (2 * N) * ((∑ k, c k * z k) ^ (2 * N) / ((2 * N).factorial : ℝ))) := by fun_prop
    refine Integrable.mono' hint_rhs hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have hnn : 0 ≤ (∑ k, c k * z k) ^ (2 * N) := Even.pow_nonneg ⟨N, by omega⟩ _
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt z
  have hmono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_div, integral_add
    (integrable_and_integral_exp_linear_stdGaussian _).1
    (integrable_and_integral_exp_linear_stdGaussian _).1,
    (integrable_and_integral_exp_linear_stdGaussian _).2,
    (integrable_and_integral_exp_linear_stdGaussian _).2] at hmono
  have heq_sum1 : (1 / 2 : ℝ) * ∑ k, (2 * c k) ^ 2 = 2 * ∑ k, c k ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum]; ring
  have heq_sum2 : (1 / 2 : ℝ) * ∑ k, (-2 * c k) ^ 2 = 2 * ∑ k, c k ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum]; ring
  rw [heq_sum1, heq_sum2, ← two_mul] at hmono
  have h2pow : (2 : ℝ) ^ (2 * N) = (4 : ℝ) ^ N := by rw [pow_mul]; norm_num
  rw [h2pow] at hmono
  rwa [le_div_iff₀ h4N, mul_comm]

/-- Every multivariate polynomial in `A.mulVec z` is integrable under `stdGaussian (Fin K)`. -/
theorem integrable_mvPoly_gaussian {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (P : MvPolynomial (Fin K) ℝ) :
    Integrable (fun z : Fin K → ℝ => MvPolynomial.eval (A.mulVec z) P) (stdGaussian (Fin K)) := by
  have hexp_bound : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : Fin K → ℝ, (1 + ∑ k : Fin K, |z k|) ^ m ≤
        C * ∏ k : Fin K, (Real.exp (z k) + Real.exp (-z k)) := by
    intro m
    refine ⟨((m.factorial : ℝ) * Real.exp 1), by positivity, fun z => ?_⟩
    have h1 := Real.pow_div_factorial_le_exp (1 + ∑ k : Fin K, |z k|) (by positivity) m
    have hfac : (0 : ℝ) < m.factorial := by positivity
    rw [div_le_iff₀ hfac] at h1
    have h2 : Real.exp (1 + ∑ k : Fin K, |z k|) = Real.exp 1 * ∏ k : Fin K, Real.exp |z k| := by
      rw [Real.exp_add, Real.exp_sum]
    have h3 : ∏ k : Fin K, Real.exp |z k| ≤ ∏ k : Fin K, (Real.exp (z k) + Real.exp (-z k)) := by
      refine finset_prod_le_prod Finset.univ (fun k _ => (Real.exp_pos |z k|).le) fun k _ => ?_
      rcases le_or_gt 0 (z k) with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-z k)]
      · rw [abs_of_neg h]; linarith [Real.exp_pos (z k)]
    calc (1 + ∑ k : Fin K, |z k|) ^ m
        ≤ Real.exp (1 + ∑ k : Fin K, |z k|) * (m.factorial : ℝ) := h1
      _ = (m.factorial : ℝ) * Real.exp 1 * ∏ k : Fin K, Real.exp |z k| := by rw [h2]; ring
      _ ≤ (m.factorial : ℝ) * Real.exp 1 * ∏ k : Fin K, (Real.exp (z k) + Real.exp (-z k)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  have hpoly_growth : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧
      ∀ z : Fin K → ℝ, |MvPolynomial.eval (A.mulVec z) P| ≤
        C * (1 + ∑ k : Fin K, |z k|) ^ m := by
    let M_A : ℝ := 1 + ∑ i : Fin K, ∑ j : Fin K, |A i j|
    have hMA : 1 ≤ M_A := by
      have : 0 ≤ ∑ i : Fin K, ∑ j : Fin K, |A i j| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hAz : ∀ z : Fin K → ℝ, ∀ i : Fin K,
        |A.mulVec z i| ≤ M_A * (1 + ∑ j : Fin K, |z j|) := by
      intro z i
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ j, A i j * z j| ≤ ∑ j, |A i j| * |z j| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => A i j * z j) Finset.univ
        _ ≤ ∑ j, M_A * |z j| := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have hle1 : |A i j| ≤ ∑ j' : Fin K, |A i j'| :=
                Finset.single_le_sum (f := fun j' => |A i j'|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
              have hle2 : ∑ j' : Fin K, |A i j'| ≤ ∑ i' : Fin K, ∑ j' : Fin K, |A i' j'| :=
                Finset.single_le_sum (f := fun i' => ∑ j' : Fin K, |A i' j'|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
              linarith
        _ = M_A * ∑ j, |z j| := (Finset.mul_sum _ _ _).symm
        _ ≤ M_A * (1 + ∑ j, |z j|) := by nlinarith
    let degM : ℕ := P.totalDegree
    let C₀ : ℝ := ∑ d ∈ P.support, |P.coeff d| * M_A ^ degM
    refine ⟨C₀, degM, Finset.sum_nonneg fun _ _ => by positivity, fun z => ?_⟩
    rw [MvPolynomial.eval_eq']
    calc |∑ d ∈ P.support, P.coeff d * ∏ i, (A.mulVec z i) ^ (d i)|
        ≤ ∑ d ∈ P.support, |P.coeff d| * ∏ i, |A.mulVec z i| ^ (d i) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
          rw [abs_mul, Finset.abs_prod]
          simp_rw [abs_pow]
          exact le_rfl
      _ ≤ ∑ d ∈ P.support, |P.coeff d| * (M_A * (1 + ∑ j, |z j|)) ^ (∑ i, d i) := by
          refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ∏ i : Fin K, |A.mulVec z i| ^ (d i)
              ≤ ∏ i : Fin K, (M_A * (1 + ∑ j, |z j|)) ^ (d i) :=
                finset_prod_le_prod Finset.univ (fun i _ => pow_nonneg (abs_nonneg _) (d i))
                  (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hAz z i) (d i))
            _ = (M_A * (1 + ∑ j, |z j|)) ^ (∑ i : Fin K, d i) := by
                rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∑ d ∈ P.support, |P.coeff d| * (M_A * (1 + ∑ j, |z j|)) ^ degM := by
          refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hbase : 1 ≤ M_A * (1 + ∑ j, |z j|) := by
            have : 0 ≤ ∑ j, |z j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
            nlinarith
          have hdle : ∑ i : Fin K, d i ≤ degM := by
            have h1 := MvPolynomial.le_totalDegree (s := d) hd
            simpa [Finsupp.sum_fintype] using h1
          exact pow_le_pow_right₀ hbase hdle
      _ = C₀ * (1 + ∑ j, |z j|) ^ degM := by
          simp_rw [C₀, mul_pow, ← mul_assoc, ← Finset.sum_mul]
  obtain ⟨C, m, hC0, hgrowth⟩ := hpoly_growth
  obtain ⟨C', hC'0, hexp⟩ := hexp_bound m
  have hint_prod : Integrable (fun z : Fin K → ℝ =>
      ∏ k : Fin K, (Real.exp (z k) + Real.exp (-z k))) (stdGaussian (Fin K)) := by
    unfold stdGaussian
    refine Integrable.fintype_prod (f := fun _ x => Real.exp x + Real.exp (-x)) fun k => ?_
    have h1 : Integrable (fun x : ℝ => Real.exp x) (gaussianReal 0 1) := by
      simpa [one_mul] using integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) 1
    have h2 : Integrable (fun x : ℝ => Real.exp (-x)) (gaussianReal 0 1) := by
      simpa [neg_one_mul] using integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) (-1)
    exact h1.add h2
  have hcont : Continuous (fun z : Fin K → ℝ => MvPolynomial.eval (A.mulVec z) P) :=
    (continuous_mvPoly_eval P).comp (continuous_mulVec A)
  refine Integrable.mono' (hint_prod.const_mul (C * C')) hcont.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  calc |MvPolynomial.eval (A.mulVec z) P|
      ≤ C * (1 + ∑ k, |z k|) ^ m := hgrowth z
    _ ≤ C * (C' * ∏ k, (Real.exp (z k) + Real.exp (-z k))) :=
        mul_le_mul_of_nonneg_left (hexp z) hC0
    _ = C * C' * ∏ k, (Real.exp (z k) + Real.exp (-z k)) := by ring

/-! ## Multivariate Gaussian moment determinacy -/

/-- Moment determinacy for a (possibly singular) centered Gaussian law `Law(A Z)`: if a
probability measure `μ` on `Fin K → ℝ` has the same polynomial moments as `Law(A Z)`, then
`μ = Law(A Z)`. -/
theorem measure_eq_of_mvPoly_integrals_eq_gaussian {K : ℕ}
    (A : Matrix (Fin K) (Fin K) ℝ) (μ : Measure (Fin K → ℝ)) [IsProbabilityMeasure μ]
    (hInt : ∀ P : MvPolynomial (Fin K) ℝ, Integrable (fun x => MvPolynomial.eval x P) μ)
    (hEq : ∀ P : MvPolynomial (Fin K) ℝ,
      ∫ x, MvPolynomial.eval x P ∂μ =
        ∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin K))) :
    μ = (stdGaussian (Fin K)).map (fun z => A.mulVec z) := by
  set μU := (stdGaussian (Fin K)).map (fun z => A.mulVec z) with hμU_def
  have hA_meas : Measurable (fun z : Fin K → ℝ => A.mulVec z) := (continuous_mulVec A).measurable
  have : IsProbabilityMeasure μU :=
    (Measure.isProbabilityMeasure_map_iff hA_meas.aemeasurable).mpr inferInstance
  let e : (Fin K → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin K) := toEuclideanMeasEquiv K
  suffices hmap : μ.map e = μU.map e by
    have h1 := congrArg (Measure.map e.symm) hmap
    simpa [Measure.map_map e.symm.measurable e.measurable] using h1
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hcf : ∀ (ν : Measure (Fin K → ℝ)) [IsProbabilityMeasure ν],
      charFun (ν.map e) t = ∫ x, Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) ∂ν := by
    intro ν _
    rw [charFun_apply]
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin K) =>
        Complex.exp ((@inner ℝ _ _ y t : ℝ) * Complex.I)) := by fun_prop
    rw [integral_map e.measurable.aemeasurable hcont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hin : @inner ℝ _ _ (e x) t = ∑ k : Fin K, t.ofLp k * x k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      rfl
    dsimp only
    rw [hin]
  rw [hcf μ, hcf μU]
  have hdiff_le : ∀ N : ℕ,
      ‖(∫ x, Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) ∂μ) -
        (∫ x, Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) ∂μU)‖ ≤
      2 * (2 * Real.exp (2 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2) / (4 : ℝ) ^ N) := by
    intro N
    let f : (Fin K → ℝ) → ℂ := fun x => Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I)
    let pN : (Fin K → ℝ) → ℂ := fun x =>
      ∑ m ∈ Finset.range (2 * N), (((∑ k, t.ofLp k * x k : ℝ) : ℂ) * Complex.I) ^ m /
        (m.factorial : ℂ)
    have hf_int : ∀ (ν : Measure (Fin K → ℝ)) [IsProbabilityMeasure ν], Integrable f ν := by
      intro ν _
      have hcont : Continuous f := by unfold f; fun_prop
      refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
      change ‖Complex.exp (((∑ k, t.ofLp k * x k : ℝ) : ℂ) * Complex.I)‖ ≤ 1
      rw [Complex.norm_exp_ofReal_mul_I]
    have hpow_eq : ∀ m : ℕ,
        ∫ x, (∑ k, t.ofLp k * x k) ^ m ∂μ = ∫ x, (∑ k, t.ofLp k * x k) ^ m ∂μU := by
      intro m
      have hP : ∀ x, (∑ k, t.ofLp k * x k) ^ m = MvPolynomial.eval x ((linearMvPoly t.ofLp) ^ m) := by
        intro x; simp [eval_linearMvPoly]
      simp_rw [hP]
      rw [hEq ((linearMvPoly t.ofLp) ^ m)]
      have hcont : Continuous (fun x : Fin K → ℝ => MvPolynomial.eval x ((linearMvPoly t.ofLp) ^ m)) :=
        continuous_mvPoly_eval _
      rw [hμU_def, integral_map hA_meas.aemeasurable hcont.aestronglyMeasurable]
    have hpow_int_μ : ∀ m : ℕ, Integrable (fun x => (∑ k, t.ofLp k * x k) ^ m) μ := by
      intro m
      simpa [eval_linearMvPoly] using hInt ((linearMvPoly t.ofLp) ^ m)
    have hpow_int_μU : ∀ m : ℕ, Integrable (fun x => (∑ k, t.ofLp k * x k) ^ m) μU := by
      intro m
      have hcont : Continuous (fun x : Fin K → ℝ => (∑ k, t.ofLp k * x k) ^ m) := by fun_prop
      rw [hμU_def, integrable_map_measure hcont.aestronglyMeasurable hA_meas.aemeasurable]
      simpa [Function.comp_def, eval_linearMvPoly] using
        integrable_mvPoly_gaussian A ((linearMvPoly t.ofLp) ^ m)
    have hterm_eq : ∀ (m : ℕ) (x : Fin K → ℝ),
        (((∑ k, t.ofLp k * x k : ℝ) : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
        (Complex.I ^ m / (m.factorial : ℂ)) * (((∑ k, t.ofLp k * x k) ^ m : ℝ) : ℂ) := by
      intro m x; rw [mul_pow, ← Complex.ofReal_pow]; ring
    have hterm_int : ∀ (ν : Measure (Fin K → ℝ)),
        (∀ m, Integrable (fun x => (∑ k, t.ofLp k * x k) ^ m) ν) →
        ∀ m : ℕ, Integrable (fun x =>
          (((∑ k, t.ofLp k * x k : ℝ) : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) ν := by
      intro ν hν m
      simp_rw [hterm_eq m]
      exact (hν m).ofReal.const_mul _
    have hpN_int : ∀ (ν : Measure (Fin K → ℝ)),
        (∀ m, Integrable (fun x => (∑ k, t.ofLp k * x k) ^ m) ν) → Integrable pN ν :=
      fun ν hν => integrable_finsetSum _ fun m _ => hterm_int ν hν m
    have hpN_eq : ∫ x, pN x ∂μ = ∫ x, pN x ∂μU := by
      unfold pN
      rw [integral_finsetSum _ fun m _ => hterm_int μ hpow_int_μ m,
        integral_finsetSum _ fun m _ => hterm_int μU hpow_int_μU m]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp_rw [hterm_eq m]
      have hof : ∀ r : ℝ, (r : ℂ) = Complex.ofRealCLM r := fun _ => rfl
      rw [integral_const_mul, integral_const_mul]
      simp_rw [hof, Complex.ofRealCLM.integral_comp_comm (hpow_int_μ m),
        Complex.ofRealCLM.integral_comp_comm (hpow_int_μU m), hpow_eq m]
    have hrem : ∀ (ν : Measure (Fin K → ℝ)) [IsProbabilityMeasure ν],
        (∀ m, Integrable (fun x => (∑ k, t.ofLp k * x k) ^ m) ν) →
        ‖∫ x, (f x - pN x) ∂ν‖ ≤
          (∫ x, (∑ k, t.ofLp k * x k) ^ (2 * N) ∂ν) / ((2 * N).factorial : ℝ) := by
      intro ν _ hν
      calc ‖∫ x, (f x - pN x) ∂ν‖
          ≤ ∫ x, ‖f x - pN x‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ x, (∑ k, t.ofLp k * x k) ^ (2 * N) / ((2 * N).factorial : ℝ) ∂ν := by
            refine integral_mono (((hf_int ν).sub (hpN_int ν hν)).norm) ((hν (2 * N)).div_const _)
              fun x => ?_
            have h1 := norm_exp_mul_I_sub_sum_le (∑ k, t.ofLp k * x k) (2 * N)
            have hsq : |∑ k, t.ofLp k * x k| ^ (2 * N) = (∑ k, t.ofLp k * x k) ^ (2 * N) := by
              rw [pow_mul, sq_abs, ← pow_mul]
            simpa [f, pN, hsq] using h1
        _ = (∫ x, (∑ k, t.ofLp k * x k) ^ (2 * N) ∂ν) / ((2 * N).factorial : ℝ) :=
            integral_div _ _
    have hsplit : (∫ x, f x ∂μ) - (∫ x, f x ∂μU) =
        (∫ x, (f x - pN x) ∂μ) - (∫ x, (f x - pN x) ∂μU) := by
      rw [integral_sub (hf_int μ) (hpN_int μ hpow_int_μ),
        integral_sub (hf_int μU) (hpN_int μU hpow_int_μU), hpN_eq]
      ring
    have hlin_eq : ∫ x, (∑ k, t.ofLp k * x k) ^ (2 * N) ∂μU =
        ∫ z, (∑ j, (∑ k, t.ofLp k * A k j) * z j) ^ (2 * N) ∂(stdGaussian (Fin K)) := by
      have hcont : Continuous (fun x : Fin K → ℝ => (∑ k, t.ofLp k * x k) ^ (2 * N)) := by fun_prop
      rw [hμU_def, integral_map hA_meas.aemeasurable hcont.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      have hinner : ∑ k, t.ofLp k * A.mulVec z k = ∑ j, (∑ k, t.ofLp k * A k j) * z j := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [hinner]
    have hmom_bd := gaussian_linear_even_moment_div_factorial_le (fun j => ∑ k, t.ofLp k * A k j) N
    rw [← hlin_eq] at hmom_bd
    calc ‖(∫ x, f x ∂μ) - (∫ x, f x ∂μU)‖
        = ‖(∫ x, (f x - pN x) ∂μ) - (∫ x, (f x - pN x) ∂μU)‖ := by rw [hsplit]
      _ ≤ ‖∫ x, (f x - pN x) ∂μ‖ + ‖∫ x, (f x - pN x) ∂μU‖ := norm_sub_le _ _
      _ ≤ (∫ x, (∑ k, t.ofLp k * x k) ^ (2 * N) ∂μ) / ((2 * N).factorial : ℝ) +
          (∫ x, (∑ k, t.ofLp k * x k) ^ (2 * N) ∂μU) / ((2 * N).factorial : ℝ) :=
          add_le_add (hrem μ hpow_int_μ) (hrem μU hpow_int_μU)
      _ = 2 * ((∫ x, (∑ k, t.ofLp k * x k) ^ (2 * N) ∂μU) / ((2 * N).factorial : ℝ)) := by
          rw [hpow_eq (2 * N)]; ring
      _ ≤ 2 * (2 * Real.exp (2 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2) / (4 : ℝ) ^ N) :=
          mul_le_mul_of_nonneg_left hmom_bd (by norm_num)
  have hzero : ‖(∫ x, Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) ∂μ) -
      (∫ x, Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) ∂μU)‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    have htend : Tendsto (fun N : ℕ =>
        2 * (2 * Real.exp (2 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2) / (4 : ℝ) ^ N))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((1 / 4 : ℝ) ^ N)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 := h1.const_mul (4 * Real.exp (2 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2))
      have heq : (fun N : ℕ => 2 * (2 * Real.exp (2 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2) / (4 : ℝ) ^ N)) =
          fun N : ℕ => (4 * Real.exp (2 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2)) * (1 / 4 : ℝ) ^ N := by
        funext N; rw [one_div, inv_pow]; ring
      rw [heq]
      simpa using h2
    exact ge_of_tendsto htend (Eventually.of_forall hdiff_le)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-! ## Polynomial density in `L²(Law(A Z))` -/

/-- For any bounded continuous `g : (Fin K → ℝ) → ℝ`, matrix `A`, and `ε > 0`, there is a
multivariate polynomial `P` with `E[(g(A Z) - P(A Z))²] < ε`. -/
theorem exists_mvPoly_l2_close_gaussian {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (g : (Fin K → ℝ) → ℝ) (hg_cont : Continuous g) (hg_bd : ∃ B : ℝ, ∀ x, |g x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin K) ℝ,
      ∫ z : Fin K → ℝ, (g (A.mulVec z) - MvPolynomial.eval (A.mulVec z) P) ^ 2
        ∂(stdGaussian (Fin K)) < ε := by
  have hA_meas : Measurable (fun z : Fin K → ℝ => A.mulVec z) := (continuous_mulVec A).measurable
  set μU := (stdGaussian (Fin K)).map (fun z => A.mulVec z) with hμU_def
  have : IsProbabilityMeasure μU :=
    (Measure.isProbabilityMeasure_map_iff hA_meas.aemeasurable).mpr inferInstance
  have hP_memLp : ∀ P : MvPolynomial (Fin K) ℝ, MemLp (fun x => MvPolynomial.eval x P) 2 μU := by
    intro P
    have hcont : Continuous (fun x : Fin K → ℝ => MvPolynomial.eval x P) := continuous_mvPoly_eval P
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    have hsq_cont : Continuous (fun x : Fin K → ℝ => (MvPolynomial.eval x P) ^ 2) := hcont.pow 2
    rw [hμU_def, integrable_map_measure hsq_cont.aestronglyMeasurable hA_meas.aemeasurable]
    have heq : ((fun x : Fin K → ℝ => (MvPolynomial.eval x P) ^ 2) ∘ fun z => A.mulVec z) =
        fun z => MvPolynomial.eval (A.mulVec z) (P ^ 2) := by
      funext z; simp [map_pow]
    rw [heq]
    exact integrable_mvPoly_gaussian A (P ^ 2)
  obtain ⟨B, hB⟩ := hg_bd
  have hg_memLp : MemLp g 2 μU :=
    MemLp.of_bound hg_cont.aestronglyMeasurable B (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hB x)
  let toL2 : MvPolynomial (Fin K) ℝ →ₗ[ℝ] Lp ℝ 2 μU :=
    { toFun := fun P => (hP_memLp P).toLp (fun x => MvPolynomial.eval x P)
      map_add' := fun P Q => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp)
      map_smul' := fun c P => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp) }
  let V : Submodule ℝ (Lp ℝ 2 μU) := LinearMap.range toL2
  -- Show `Vᗮ = ⊥` via Fourier uniqueness
  have horth_bot : Vᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    have h_inner_zero : ∀ P : MvPolynomial (Fin K) ℝ,
        ∫ x, (h : (Fin K → ℝ) → ℝ) x * MvPolynomial.eval x P ∂μU = 0 := by
      intro P
      have h0 : @inner ℝ _ _ (toL2 P) h = 0 := hh (toL2 P) ⟨P, rfl⟩
      rw [L2.inner_def] at h0
      have hcongr : ∫ x, @inner ℝ _ _ ((toL2 P : (Fin K → ℝ) → ℝ) x)
          ((h : (Fin K → ℝ) → ℝ) x) ∂μU =
          ∫ x, (h : (Fin K → ℝ) → ℝ) x * MvPolynomial.eval x P ∂μU := by
        refine integral_congr_ae ?_
        filter_upwards [(hP_memLp P).coeFn_toLp] with x hx
        simp [toL2, hx]
      linarith
    have h_fourier_zero : ∀ t : EuclideanSpace ℝ (Fin K),
        ∫ x, ((h : (Fin K → ℝ) → ℝ) x : ℂ) *
          Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) ∂μU = 0 := by
      intro t
      have hnorm_le : ∀ N : ℕ,
          ‖∫ x, ((h : (Fin K → ℝ) → ℝ) x : ℂ) *
            Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) ∂μU‖ ≤
          ‖h‖ * Real.sqrt (2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2)) /
            (2 : ℝ) ^ (2 * N) := by
        intro N
        let pN : (Fin K → ℝ) → ℂ := fun x =>
          ∑ m ∈ Finset.range (2 * N), (((∑ k, t.ofLp k * x k : ℝ) : ℂ) * Complex.I) ^ m /
            (m.factorial : ℂ)
        have hh_int : Integrable (fun x => (h : (Fin K → ℝ) → ℝ) x) μU :=
          (Lp.memLp h).integrable one_le_two
        have hterm_eq : ∀ (m : ℕ) (x : Fin K → ℝ),
            ((h : (Fin K → ℝ) → ℝ) x : ℂ) *
              ((((∑ k, t.ofLp k * x k : ℝ) : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) =
            (Complex.I ^ m / (m.factorial : ℂ)) *
              (((h : (Fin K → ℝ) → ℝ) x * MvPolynomial.eval x ((linearMvPoly t.ofLp) ^ m) : ℝ) : ℂ) := by
          intro m x
          rw [map_pow, eval_linearMvPoly, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
          ring
        have hterm_int : ∀ m : ℕ, Integrable (fun x => ((h : (Fin K → ℝ) → ℝ) x : ℂ) *
            ((((∑ k, t.ofLp k * x k : ℝ) : ℂ) * Complex.I) ^ m / (m.factorial : ℂ))) μU := by
          intro m
          simp_rw [hterm_eq m]
          have hreal : Integrable (fun x => (h : (Fin K → ℝ) → ℝ) x *
              MvPolynomial.eval x ((linearMvPoly t.ofLp) ^ m)) μU :=
            (Lp.memLp h).integrable_mul (hP_memLp ((linearMvPoly t.ofLp) ^ m))
          exact hreal.ofReal.const_mul _
        have hhpN_zero : ∫ x, ((h : (Fin K → ℝ) → ℝ) x : ℂ) * pN x ∂μU = 0 := by
          simp only [pN, Finset.mul_sum]
          rw [integral_finsetSum _ fun m _ => hterm_int m]
          refine Finset.sum_eq_zero fun m _ => ?_
          simp_rw [hterm_eq m]
          have hreal : Integrable (fun x => (h : (Fin K → ℝ) → ℝ) x *
              MvPolynomial.eval x ((linearMvPoly t.ofLp) ^ m)) μU :=
            (Lp.memLp h).integrable_mul (hP_memLp ((linearMvPoly t.ofLp) ^ m))
          have hof : ∀ r : ℝ, (r : ℂ) = Complex.ofRealCLM r := fun _ => rfl
          rw [integral_const_mul]
          simp_rw [hof, Complex.ofRealCLM.integral_comp_comm hreal]
          rw [h_inner_zero ((linearMvPoly t.ofLp) ^ m), map_zero, mul_zero]
        have hf_int : Integrable (fun x => ((h : (Fin K → ℝ) → ℝ) x : ℂ) *
            Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I)) μU := by
          refine Integrable.mono' hh_int.norm
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h)).mul
              (by fun_prop : Continuous fun x : Fin K → ℝ =>
                Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I)).aestronglyMeasurable)
            (ae_of_all _ fun x => ?_)
          change ‖((h : (Fin K → ℝ) → ℝ) x : ℂ) *
              Complex.exp (((∑ k, t.ofLp k * x k : ℝ) : ℂ) * Complex.I)‖ ≤
            ‖(h : (Fin K → ℝ) → ℝ) x‖
          rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hhpN_int : Integrable (fun x => ((h : (Fin K → ℝ) → ℝ) x : ℂ) * pN x) μU := by
          simp only [pN, Finset.mul_sum]
          exact integrable_finsetSum _ fun m _ => hterm_int m
        have hsub : ∫ x, ((h : (Fin K → ℝ) → ℝ) x : ℂ) *
              Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) ∂μU =
            ∫ x, ((h : (Fin K → ℝ) → ℝ) x : ℂ) *
              (Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) - pN x) ∂μU := by
          have : (fun x => ((h : (Fin K → ℝ) → ℝ) x : ℂ) *
              (Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) - pN x)) =
              fun x => ((h : (Fin K → ℝ) → ℝ) x : ℂ) *
                Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) -
                ((h : (Fin K → ℝ) → ℝ) x : ℂ) * pN x := by
            funext x; ring
          rw [this, integral_sub hf_int hhpN_int, hhpN_zero, sub_zero]
        let Y2N : (Fin K → ℝ) → ℝ := fun x => (∑ k, t.ofLp k * x k) ^ (2 * N)
        have hY2N_memLp : MemLp Y2N 2 μU := by
          simpa [Y2N, eval_linearMvPoly] using hP_memLp ((linearMvPoly t.ofLp) ^ (2 * N))
        have hcs : ∫ x, |(h : (Fin K → ℝ) → ℝ) x| * Y2N x ∂μU ≤
            ‖h‖ * Real.sqrt (∫ x, Y2N x ^ 2 ∂μU) := by
          have hint_h2 : Integrable (fun x => (h : (Fin K → ℝ) → ℝ) x ^ 2) μU :=
            (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable h)).1 (Lp.memLp h)
          have hint_Y2 : Integrable (fun x => Y2N x ^ 2) μU :=
            (memLp_two_iff_integrable_sq hY2N_memLp.aestronglyMeasurable).1 hY2N_memLp
          have hint_prod : Integrable (fun x => |(h : (Fin K → ℝ) → ℝ) x| * Y2N x) μU :=
            (Lp.memLp h).abs.integrable_mul hY2N_memLp
          have hnorm_sq : ‖h‖ ^ 2 = ∫ x, (h : (Fin K → ℝ) → ℝ) x ^ 2 ∂μU := by
            have := real_inner_self_eq_norm_sq h
            rw [L2.inner_def] at this
            simpa [sq] using this.symm
          have hI : ∀ s : ℝ, 0 ≤ s ^ 2 * (∫ x, (h : (Fin K → ℝ) → ℝ) x ^ 2 ∂μU) -
              2 * s * (∫ x, |(h : (Fin K → ℝ) → ℝ) x| * Y2N x ∂μU) +
              (∫ x, Y2N x ^ 2 ∂μU) := by
            intro s
            have hnn : 0 ≤ ∫ x, (s * |(h : (Fin K → ℝ) → ℝ) x| - Y2N x) ^ 2 ∂μU :=
              integral_nonneg fun x => sq_nonneg _
            have hexp : (fun x => (s * |(h : (Fin K → ℝ) → ℝ) x| - Y2N x) ^ 2) =
                fun x => (s ^ 2 * (h : (Fin K → ℝ) → ℝ) x ^ 2 -
                  2 * s * (|(h : (Fin K → ℝ) → ℝ) x| * Y2N x)) + Y2N x ^ 2 := by
              funext x; rw [sub_sq, mul_pow, sq_abs]; ring
            have h1 : Integrable (fun x => s ^ 2 * (h : (Fin K → ℝ) → ℝ) x ^ 2) μU :=
              hint_h2.const_mul (s ^ 2)
            have h2 : Integrable (fun x => 2 * s * (|(h : (Fin K → ℝ) → ℝ) x| * Y2N x)) μU :=
              hint_prod.const_mul (2 * s)
            have h12 : Integrable (fun x => s ^ 2 * (h : (Fin K → ℝ) → ℝ) x ^ 2 -
                2 * s * (|(h : (Fin K → ℝ) → ℝ) x| * Y2N x)) μU := h1.sub h2
            rw [hexp] at hnn
            have hsp1 := integral_add h12 hint_Y2
            have hsp2 := integral_sub h1 h2
            rw [hsp1, hsp2, integral_const_mul, integral_const_mul] at hnn
            exact hnn
          set A₀ := ∫ x, (h : (Fin K → ℝ) → ℝ) x ^ 2 ∂μU
          set B₀ := ∫ x, |(h : (Fin K → ℝ) → ℝ) x| * Y2N x ∂μU
          set C₀ := ∫ x, Y2N x ^ 2 ∂μU
          have hA₀ : 0 ≤ A₀ := integral_nonneg fun _ => sq_nonneg _
          have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ => sq_nonneg _
          have hB₀ : 0 ≤ B₀ := integral_nonneg fun x =>
            mul_nonneg (abs_nonneg _) (Even.pow_nonneg ⟨N, by omega⟩ _)
          have hdisc : B₀ ^ 2 ≤ A₀ * C₀ := by
            by_cases hA : A₀ = 0
            · by_contra hgt; push Not at hgt
              have hBpos : 0 < B₀ := by nlinarith
              have := hI ((C₀ + 1) / (2 * B₀))
              rw [hA, mul_zero, zero_sub] at this
              have hsimp : 2 * ((C₀ + 1) / (2 * B₀)) * B₀ = C₀ + 1 := by field_simp
              linarith
            · have hApos : 0 < A₀ := lt_of_le_of_ne hA₀ (Ne.symm hA)
              have := hI (B₀ / A₀)
              have hsimp : (B₀ / A₀) ^ 2 * A₀ - 2 * (B₀ / A₀) * B₀ + C₀ =
                  (A₀ * C₀ - B₀ ^ 2) / A₀ := by field_simp; ring
              rw [hsimp, div_nonneg_iff] at this
              rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
          have hsq : B₀ ^ 2 ≤ (‖h‖ * Real.sqrt C₀) ^ 2 := by
            rw [mul_pow, hnorm_sq, Real.sq_sqrt hC₀]
            exact hdisc
          nlinarith [mul_nonneg (norm_nonneg h) (Real.sqrt_nonneg C₀)]
        have hY4N : ∫ x, Y2N x ^ 2 ∂μU =
            ∫ z, (∑ j, (∑ k, t.ofLp k * A k j) * z j) ^ (4 * N) ∂(stdGaussian (Fin K)) := by
          have hcont : Continuous (fun x : Fin K → ℝ => Y2N x ^ 2) := by unfold Y2N; fun_prop
          rw [hμU_def, integral_map hA_meas.aemeasurable hcont.aestronglyMeasurable]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          dsimp only [Y2N]
          rw [← pow_mul, show 2 * N * 2 = 4 * N by omega]
          have hinner : ∑ k, t.ofLp k * A.mulVec z k = ∑ j, (∑ k, t.ofLp k * A k j) * z j := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
          rw [hinner]
        have h4N_bd : (∫ x, Y2N x ^ 2 ∂μU) / ((4 * N).factorial : ℝ) ≤
            2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2) / (4 : ℝ) ^ (4 * N) := by
          rw [hY4N]
          set c : Fin K → ℝ := fun j => ∑ k, t.ofLp k * A k j
          have hbd := gaussian_linear_even_moment_div_factorial_le (fun j => 2 * c j) (2 * N)
          have hpow4 : ∀ z : Fin K → ℝ,
              (∑ j, (2 * c j) * z j) ^ (2 * (2 * N)) =
              (2 : ℝ) ^ (4 * N) * (∑ j, c j * z j) ^ (4 * N) := by
            intro z
            have : ∑ j, (2 * c j) * z j = 2 * ∑ j, c j * z j := by
              simp [Finset.mul_sum, mul_assoc]
            rw [this, mul_pow, show 2 * (2 * N) = 4 * N by omega]
          simp_rw [hpow4] at hbd
          rw [integral_const_mul, mul_div_assoc] at hbd
          have heq1 : 2 * ∑ j, (2 * c j) ^ 2 = 8 * ∑ j, c j ^ 2 := by
            simp only [mul_pow, ← Finset.mul_sum]; ring
          rw [heq1, show 2 * (2 * N) = 4 * N by omega] at hbd
          have h4pow : (4 : ℝ) ^ (2 * N) * (2 : ℝ) ^ (4 * N) = (4 : ℝ) ^ (4 * N) := by
            have h24 : (2 : ℝ) ^ (4 * N) = (4 : ℝ) ^ (2 * N) := by
              rw [show 4 * N = 2 * (2 * N) by omega, pow_mul]; norm_num
            rw [h24, ← pow_add, show 2 * N + 2 * N = 4 * N by omega]
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ (4 * N)), ← h4pow, ← mul_assoc]
          have hbd2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ (2 * N))).mp hbd
          linarith
        have hchoose : ((4 * N).factorial : ℝ) ≤ (2 : ℝ) ^ (4 * N) * ((2 * N).factorial : ℝ) ^ 2 := by
          have h1 := Nat.choose_le_two_pow (4 * N) (2 * N)
          have h2 := Nat.choose_mul_factorial_mul_factorial (show 2 * N ≤ 4 * N by omega)
          rw [show 4 * N - 2 * N = 2 * N by omega] at h2
          have hnat : (4 * N).factorial ≤ 2 ^ (4 * N) * ((2 * N).factorial * (2 * N).factorial) := by
            rw [← h2, mul_assoc]
            exact Nat.mul_le_mul_right ((2 * N).factorial * (2 * N).factorial) h1
          have hcast : ((4 * N).factorial : ℝ) ≤
              ((2 ^ (4 * N) * ((2 * N).factorial * (2 * N).factorial) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          simpa [sq] using hcast
        have hsqrt_bd : Real.sqrt (∫ x, Y2N x ^ 2 ∂μU) / ((2 * N).factorial : ℝ) ≤
            Real.sqrt (2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2)) /
              (2 : ℝ) ^ (2 * N) := by
          have hfac2 : (0 : ℝ) < (2 * N).factorial := by positivity
          have hfac4 : (0 : ℝ) < (4 * N).factorial := by positivity
          have hsq : (∫ x, Y2N x ^ 2 ∂μU) / ((2 * N).factorial : ℝ) ^ 2 ≤
              (2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2)) / ((2 : ℝ) ^ (2 * N)) ^ 2 := by
            have h1 : (∫ x, Y2N x ^ 2 ∂μU) ≤
                ((4 * N).factorial : ℝ) *
                  (2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2) / (4 : ℝ) ^ (4 * N)) := by
              have h1' := (div_le_iff₀ hfac4).mp h4N_bd
              linarith
            have h2 : (∫ x, Y2N x ^ 2 ∂μU) ≤
                ((2 : ℝ) ^ (4 * N) * ((2 * N).factorial : ℝ) ^ 2) *
                  (2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2) / (4 : ℝ) ^ (4 * N)) :=
              h1.trans (mul_le_mul_of_nonneg_right hchoose (by positivity))
            have hpow_simp : (2 : ℝ) ^ (4 * N) / (4 : ℝ) ^ (4 * N) =
                1 / ((2 : ℝ) ^ (2 * N)) ^ 2 := by
              have h4 : (4 : ℝ) ^ (4 * N) = ((2 : ℝ) ^ (4 * N)) ^ 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 (4 * N)]
              have h2sq : ((2 : ℝ) ^ (2 * N)) ^ 2 = (2 : ℝ) ^ (4 * N) := by
                rw [← pow_mul, show 2 * N * 2 = 4 * N by omega]
              have hne : (2 : ℝ) ^ (4 * N) ≠ 0 := by positivity
              rw [h4, h2sq, sq, div_mul_eq_div_div, div_self hne]
            rw [div_le_iff₀ (sq_pos_of_pos hfac2)]
            calc ∫ x, Y2N x ^ 2 ∂μU
                ≤ ((2 : ℝ) ^ (4 * N) * ((2 * N).factorial : ℝ) ^ 2) *
                    (2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2) / (4 : ℝ) ^ (4 * N)) := h2
              _ = (2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2)) *
                    ((2 : ℝ) ^ (4 * N) / (4 : ℝ) ^ (4 * N)) * ((2 * N).factorial : ℝ) ^ 2 := by ring
              _ = (2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2)) /
                    ((2 : ℝ) ^ (2 * N)) ^ 2 * ((2 * N).factorial : ℝ) ^ 2 := by
                    rw [hpow_simp]; ring
          have hsqrt := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _), Real.sqrt_sq hfac2.le,
            Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)] at hsqrt
          exact hsqrt
        have hsub_int_norm : Integrable (fun x => ‖((h : (Fin K → ℝ) → ℝ) x : ℂ) *
            (Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) - pN x)‖) μU := by
          have heq : (fun x => ‖((h : (Fin K → ℝ) → ℝ) x : ℂ) *
              (Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) - pN x)‖) =
              fun x => ‖((h : (Fin K → ℝ) → ℝ) x : ℂ) *
                Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) -
                ((h : (Fin K → ℝ) → ℝ) x : ℂ) * pN x‖ := by
            funext x; rw [mul_sub]
          rw [heq]; exact (hf_int.sub hhpN_int).norm
        calc ‖∫ x, ((h : (Fin K → ℝ) → ℝ) x : ℂ) *
                Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) ∂μU‖
            = ‖∫ x, ((h : (Fin K → ℝ) → ℝ) x : ℂ) *
                (Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) - pN x) ∂μU‖ := by rw [hsub]
          _ ≤ ∫ x, ‖((h : (Fin K → ℝ) → ℝ) x : ℂ) *
                (Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) - pN x)‖ ∂μU :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x, |(h : (Fin K → ℝ) → ℝ) x| * Y2N x / ((2 * N).factorial : ℝ) ∂μU := by
              refine integral_mono hsub_int_norm (((Lp.memLp h).abs.integrable_mul hY2N_memLp).div_const _)
                fun x => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have h1 := norm_exp_mul_I_sub_sum_le (∑ k, t.ofLp k * x k) (2 * N)
              have hsq : |∑ k, t.ofLp k * x k| ^ (2 * N) = Y2N x := by
                simp only [Y2N]; rw [pow_mul, sq_abs, ← pow_mul]
              simpa [pN, hsq] using h1
          _ = (∫ x, |(h : (Fin K → ℝ) → ℝ) x| * Y2N x ∂μU) / ((2 * N).factorial : ℝ) :=
              integral_div _ _
          _ ≤ (‖h‖ * Real.sqrt (∫ x, Y2N x ^ 2 ∂μU)) / ((2 * N).factorial : ℝ) :=
              div_le_div_of_nonneg_right hcs (by positivity)
          _ = ‖h‖ * (Real.sqrt (∫ x, Y2N x ^ 2 ∂μU) / ((2 * N).factorial : ℝ)) := by ring
          _ ≤ ‖h‖ * (Real.sqrt (2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2)) /
                (2 : ℝ) ^ (2 * N)) :=
              mul_le_mul_of_nonneg_left hsqrt_bd (norm_nonneg h)
          _ = ‖h‖ * Real.sqrt (2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2)) /
                (2 : ℝ) ^ (2 * N) := by ring
      have htend : Tendsto (fun N : ℕ =>
          ‖h‖ * Real.sqrt (2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2)) /
            (2 : ℝ) ^ (2 * N)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => ((1 / 4 : ℝ) ^ N)) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 := h1.const_mul (‖h‖ * Real.sqrt (2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2)))
        have heq : (fun N : ℕ => ‖h‖ * Real.sqrt (2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2)) /
              (2 : ℝ) ^ (2 * N)) =
            fun N : ℕ => (‖h‖ * Real.sqrt (2 * Real.exp (8 * ∑ j, (∑ k, t.ofLp k * A k j) ^ 2))) *
              (1 / 4 : ℝ) ^ N := by
          funext N
          have hpow : (2 : ℝ) ^ (2 * N) = (4 : ℝ) ^ N := by rw [pow_mul]; norm_num
          rw [hpow, one_div, inv_pow, div_eq_mul_inv]
        rw [heq]; simpa using h2
      exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto htend (Eventually.of_forall hnorm_le))
        (norm_nonneg _))
    let e : (Fin K → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin K) := toEuclideanMeasEquiv K
    have hh_int : Integrable (fun x => (h : (Fin K → ℝ) → ℝ) x) μU :=
      (Lp.memLp h).integrable one_le_two
    let hPos : (Fin K → ℝ) → ℝ := fun x => max ((h : (Fin K → ℝ) → ℝ) x) 0
    let hNeg : (Fin K → ℝ) → ℝ := fun x => max (-((h : (Fin K → ℝ) → ℝ) x)) 0
    have hPos_int : Integrable hPos μU := hh_int.pos_part
    have hNeg_int : Integrable hNeg μU := hh_int.neg_part
    let μPos : Measure (Fin K → ℝ) := μU.withDensity (fun x => ENNReal.ofReal (hPos x))
    let μNeg : Measure (Fin K → ℝ) := μU.withDensity (fun x => ENNReal.ofReal (hNeg x))
    have hfin_pos : IsFiniteMeasure μPos :=
      isFiniteMeasure_withDensity_ofReal hPos_int.hasFiniteIntegral
    have hfin_neg : IsFiniteMeasure μNeg :=
      isFiniteMeasure_withDensity_ofReal hNeg_int.hasFiniteIntegral
    have hmap_eq : μPos.map e = μNeg.map e := by
      refine Measure.ext_of_charFun (funext fun t => ?_)
      have hcf_wd : ∀ (f : (Fin K → ℝ) → ℝ) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f μU),
          IsFiniteMeasure (μU.withDensity fun x => ENNReal.ofReal (f x)) →
          charFun ((μU.withDensity fun x => ENNReal.ofReal (f x)).map e) t =
            ∫ x, (f x : ℂ) * Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) ∂μU := by
        intro f hf_nn hf_int _
        rw [charFun_apply]
        have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin K) =>
            Complex.exp ((@inner ℝ _ _ y t : ℝ) * Complex.I)) := by fun_prop
        rw [integral_map e.measurable.aemeasurable hcont.aestronglyMeasurable]
        rw [integral_withDensity_eq_integral_toReal_smul₀
          (hf_int.aemeasurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hf_nn x), Complex.real_smul]
        have hin : @inner ℝ _ _ (e x) t = ∑ k : Fin K, t.ofLp k * x k := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial, dotProduct]
          rfl
        rw [hin]
      rw [hcf_wd hPos (fun _ => le_max_right _ _) hPos_int hfin_pos,
        hcf_wd hNeg (fun _ => le_max_right _ _) hNeg_int hfin_neg]
      apply sub_eq_zero.mp
      have hint1 : Integrable (fun x => (hPos x : ℂ) *
          Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I)) μU := by
        refine Integrable.mono' hPos_int.norm
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable hPos_int.aestronglyMeasurable).mul
            (by fun_prop : Continuous fun x : Fin K → ℝ =>
              Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I)).aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        change ‖(hPos x : ℂ) * Complex.exp (((∑ k, t.ofLp k * x k : ℝ) : ℂ) * Complex.I)‖ ≤ ‖hPos x‖
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hint2 : Integrable (fun x => (hNeg x : ℂ) *
          Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I)) μU := by
        refine Integrable.mono' hNeg_int.norm
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable hNeg_int.aestronglyMeasurable).mul
            (by fun_prop : Continuous fun x : Fin K → ℝ =>
              Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I)).aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        change ‖(hNeg x : ℂ) * Complex.exp (((∑ k, t.ofLp k * x k : ℝ) : ℂ) * Complex.I)‖ ≤ ‖hNeg x‖
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [← integral_sub hint1 hint2]
      have heq : (fun x : Fin K → ℝ =>
          (hPos x : ℂ) * Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) -
          (hNeg x : ℂ) * Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I)) =
          fun x => ((h : (Fin K → ℝ) → ℝ) x : ℂ) *
            Complex.exp ((∑ k, t.ofLp k * x k : ℝ) * Complex.I) := by
        funext x
        have hsplit : hPos x - hNeg x = (h : (Fin K → ℝ) → ℝ) x := by
          simp only [hPos, hNeg]
          rcases le_total ((h : (Fin K → ℝ) → ℝ) x) 0 with hx | hx
          · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
          · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
        rw [← sub_mul, ← Complex.ofReal_sub, hsplit]
      rw [heq]
      exact h_fourier_zero t
    have hwd_eq : μPos = μNeg := by
      have h1 := congrArg (Measure.map e.symm) hmap_eq
      simpa [Measure.map_map e.symm.measurable e.measurable] using h1
    have hPos_lint_lt : ∫⁻ x, ENNReal.ofReal (hPos x) ∂μU < ⊤ := by
      have h1 : ∀ x, ENNReal.ofReal (hPos x) = ‖hPos x‖ₑ := fun x =>
        (Real.enorm_eq_ofReal (le_max_right _ _)).symm
      simp_rw [h1]
      exact hPos_int.hasFiniteIntegral
    have hae_enn : (fun x => ENNReal.ofReal (hPos x)) =ᵐ[μU] (fun x => ENNReal.ofReal (hNeg x)) :=
      (withDensity_eq_iff hPos_int.aemeasurable.ennreal_ofReal
        hNeg_int.aemeasurable.ennreal_ofReal hPos_lint_lt.ne).mp hwd_eq
    have hae_zero : (h : (Fin K → ℝ) → ℝ) =ᵐ[μU] 0 := by
      filter_upwards [hae_enn] with x hx
      have heq := (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).mp hx
      simp only [Pi.zero_apply]
      rcases le_total ((h : (Fin K → ℝ) → ℝ) x) 0 with hle | hge
      · have h1 : hPos x = 0 := max_eq_right hle
        have h2 : hNeg x = -((h : (Fin K → ℝ) → ℝ) x) := max_eq_left (by linarith)
        linarith
      · have h1 : hPos x = (h : (Fin K → ℝ) → ℝ) x := max_eq_left hge
        have h2 : hNeg x = 0 := max_eq_right (by linarith)
        linarith
    exact Lp.ext (hae_zero.trans (Lp.coeFn_zero ℝ 2 μU).symm)
  have hclosure : V.topologicalClosure = ⊤ := by
    have hcl_orth : V.topologicalClosureᗮ = ⊥ :=
      le_antisymm ((Submodule.orthogonal_le V.le_topologicalClosure).trans horth_bot.le) bot_le
    exact Submodule.orthogonal_eq_bot_iff.mp hcl_orth
  have hcl : hg_memLp.toLp g ∈ closure (V : Set (Lp ℝ 2 μU)) := by
    change hg_memLp.toLp g ∈ (V.topologicalClosure : Set (Lp ℝ 2 μU))
    rw [hclosure]
    trivial
  obtain ⟨v, hvV, hdist⟩ := Metric.mem_closure_iff.mp hcl (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨P, rfl⟩ := hvV
  refine ⟨P, ?_⟩
  have hdist_sq : ‖hg_memLp.toLp g - toL2 P‖ ^ 2 < ε := by
    rw [dist_eq_norm] at hdist
    have h1 : ‖hg_memLp.toLp g - toL2 P‖ ^ 2 < (Real.sqrt ε) ^ 2 :=
      pow_lt_pow_left₀ hdist (norm_nonneg _) (by norm_num)
    rwa [Real.sq_sqrt hε.le] at h1
  have hnorm_eq : ‖hg_memLp.toLp g - toL2 P‖ ^ 2 =
      ∫ z : Fin K → ℝ, (g (A.mulVec z) - MvPolynomial.eval (A.mulVec z) P) ^ 2
        ∂(stdGaussian (Fin K)) := by
    have h1 : ‖hg_memLp.toLp g - toL2 P‖ ^ 2 =
        ∫ x, ((hg_memLp.toLp g - toL2 P : Lp ℝ 2 μU) : (Fin K → ℝ) → ℝ) x ^ 2 ∂μU := by
      have := real_inner_self_eq_norm_sq (hg_memLp.toLp g - toL2 P)
      rw [L2.inner_def] at this
      simpa [sq] using this.symm
    have h2 : ∫ x, ((hg_memLp.toLp g - toL2 P : Lp ℝ 2 μU) : (Fin K → ℝ) → ℝ) x ^ 2 ∂μU =
        ∫ x, (g x - MvPolynomial.eval x P) ^ 2 ∂μU := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hg_memLp.toLp g) (toL2 P),
        hg_memLp.coeFn_toLp, (hP_memLp P).coeFn_toLp] with x hsub hg' hP'
      rw [hsub, Pi.sub_apply, hg']
      change (g x - ((hP_memLp P).toLp (fun x => MvPolynomial.eval x P) : (Fin K → ℝ) → ℝ) x) ^ 2 =
        (g x - MvPolynomial.eval x P) ^ 2
      rw [hP']
    have hcont : Continuous (fun x : Fin K → ℝ => (g x - MvPolynomial.eval x P) ^ 2) :=
      (hg_cont.sub (continuous_mvPoly_eval P)).pow 2
    rw [h1, h2, hμU_def, integral_map hA_meas.aemeasurable hcont.aestronglyMeasurable]
  linarith

/-! ## Uniform rootwise convergence in law over simple `D`-regular graphs -/

/-- Continuity of `R.eval G D · r` in the disorder `g`. -/
theorem PolyRecursion.continuous_eval (R : PolyRecursion) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) (r : Fin n) :
    Continuous (fun g : Pairs n → ℝ => R.eval G D g r) := by
  refine continuous_pi fun t => ?_
  have hcont : ∀ (e : HistTerm) (x : Fin n),
      Continuous (fun g : Pairs n → ℝ => e.eval G D g x) := by
    intro e
    induction e with
    | const c => intro _; exact continuous_const
    | add e₁ e₂ ih₁ ih₂ => intro x; exact (ih₁ x).add (ih₂ x)
    | mul e₁ e₂ ih₁ ih₂ => intro x; exact (ih₁ x).mul (ih₂ x)
    | mulW e ih =>
      intro x
      refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ (ih j)
      unfold disorderMatrix
      split_ifs
      · exact (continuous_apply _).div_const _
      · exact (continuous_apply _).div_const _
      · exact continuous_const
      · exact continuous_const
    | mulB e ih =>
      intro x
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (ih j)
  exact hcont (R.uTerm t) r

/-- Uniform rootwise convergence of bounded continuous expectations for a `PolyRecursion`
satisfying hypercube state evolution (`[EA, Prop 5.6]` + Lemma A.1). -/
theorem tendsto_expectation_boundedContinuous_uniform
    (R : PolyRecursion) (A : Matrix (Fin R.K) (Fin R.K) ℝ)
    (hSE : ∀ P : MvPolynomial (Fin R.K) ℝ,
      Tendsto (fun D : ℕ =>
        ∫ g, MvPolynomial.eval
            (R.eval (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩) P
          ∂(stdGaussian (Pairs (2 ^ D))))
        atTop (𝓝 (∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K)))))
    (φ : (Fin R.K → ℝ) → ℝ) (hφ_cont : Continuous φ) (hφ_bd : ∃ B : ℝ, ∀ x, |φ x| ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ,
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        D₀ ≤ D → 1 ≤ n → G.IsRegularOfDegree D → ∀ r : Fin n,
        |∫ g, φ (R.eval G D g r) ∂(stdGaussian (Pairs n)) -
          ∫ z, φ (A.mulVec z) ∂(stdGaussian (Fin R.K))| ≤ ε := by
  intro ε hε
  by_contra hbad
  push Not at hbad
  have hex : ∀ k : ℕ, ∃ (D n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (r : Fin n),
      k + 1 ≤ D ∧ 1 ≤ n ∧ G.IsRegularOfDegree D ∧
      ε < |∫ g, φ (R.eval G D g r) ∂(stdGaussian (Pairs n)) -
            ∫ z, φ (A.mulVec z) ∂(stdGaussian (Fin R.K))| := by
    intro k
    obtain ⟨D, n, G, inst, hD, hn, hreg, r, hgt⟩ := hbad (k + 1)
    exact ⟨D, n, G, inst, r, hD, hn, hreg, hgt⟩
  choose D n G inst r hD hn hreg hgt using hex
  let μSeq : ℕ → ProbabilityMeasure (Fin R.K → ℝ) := fun k =>
    ⟨(stdGaussian (Pairs (n k))).map (fun g => R.eval (G k) (D k) g (r k)),
      (Measure.isProbabilityMeasure_map_iff
        (R.continuous_eval (G k) (D k) (r k)).measurable.aemeasurable).mpr inferInstance⟩
  have hM2 : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ,
      ∫ x : Fin R.K → ℝ, ∑ t : Fin R.K, (x t) ^ 2 ∂(μSeq k : Measure (Fin R.K → ℝ)) ≤ M := by
    have hterm : ∀ t : Fin R.K, ∃ Mt : ℝ, 0 ≤ Mt ∧
        ∀ k : ℕ, ∫ g, ((R.uTerm t).eval (G k) (D k) g (r k)) ^ 2
          ∂(stdGaussian (Pairs (n k))) ≤ Mt := by
      intro t
      obtain ⟨Mt, hMt0, hMt⟩ := lemma_A_1_moments (R.uTerm t) 2
      refine ⟨Mt, hMt0, fun k => ?_⟩
      have h1 := (hMt (D k) (n k) (G k) (by have := hD k; omega) (hreg k) (r k)).2
      simpa [sq_abs] using h1
    choose Mt hMt0 hMt using hterm
    refine ⟨∑ t : Fin R.K, Mt t, Finset.sum_nonneg fun t _ => hMt0 t, fun k => ?_⟩
    have hcont : Continuous (fun x : Fin R.K → ℝ => ∑ t : Fin R.K, (x t) ^ 2) := by fun_prop
    rw [show (μSeq k : Measure (Fin R.K → ℝ)) =
        (stdGaussian (Pairs (n k))).map (fun g => R.eval (G k) (D k) g (r k)) from rfl,
      integral_map (R.continuous_eval (G k) (D k) (r k)).measurable.aemeasurable
        hcont.aestronglyMeasurable]
    rw [integral_finsetSum _ fun t _ => ?_]
    · exact Finset.sum_le_sum fun t _ => hMt t k
    · have h1 := (lemma_A_1_moments (R.uTerm t) 2).choose_spec.2
        (D k) (n k) (G k) (by have := hD k; omega) (hreg k) (r k)
      simpa [PolyRecursion.eval, sq_abs] using h1.1
  obtain ⟨M2, hM20, hM2⟩ := hM2
  have htight : IsTightMeasureSet (Set.range fun k => (μSeq k : Measure (Fin R.K → ℝ))) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro δ hδ
    by_cases hδtop : δ = ⊤
    · refine ⟨∅, isCompact_empty, fun _ _ => hδtop ▸ le_top⟩
    · have hδpos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
      let rad : ℝ := Real.sqrt ((M2 + 1) / δ.toReal)
      have hrad_pos : 0 < rad := Real.sqrt_pos.mpr (by positivity)
      let Kbox : Set (Fin R.K → ℝ) := Set.univ.pi fun _ => Set.Icc (-rad) rad
      refine ⟨Kbox, isCompact_univ_pi fun _ => isCompact_Icc, ?_⟩
      rintro _ ⟨k, rfl⟩
      have hsub : Kboxᶜ ⊆ {x : Fin R.K → ℝ | rad ^ 2 ≤ ∑ t : Fin R.K, (x t) ^ 2} := by
        intro x hx
        simp only [Kbox, Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_Icc, not_forall] at hx
        obtain ⟨t, ht⟩ := hx
        have hsq : rad ^ 2 ≤ (x t) ^ 2 := by
          have : rad < |x t| := by
            by_cases hlt : -rad ≤ x t
            · have : rad < x t := by push Not at ht; exact ht hlt
              rw [abs_of_pos (by linarith)]; exact this
            · push Not at hlt
              rw [abs_of_neg (by linarith)]; linarith
          nlinarith [sq_abs (x t), abs_nonneg (x t)]
        exact hsq.trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ t))
      have hint_sq : Integrable (fun x : Fin R.K → ℝ => ∑ t : Fin R.K, (x t) ^ 2)
          (μSeq k : Measure (Fin R.K → ℝ)) := by
        have hcont : Continuous (fun x : Fin R.K → ℝ => ∑ t : Fin R.K, (x t) ^ 2) := by fun_prop
        rw [show (μSeq k : Measure (Fin R.K → ℝ)) =
            (stdGaussian (Pairs (n k))).map (fun g => R.eval (G k) (D k) g (r k)) from rfl,
          integrable_map_measure hcont.aestronglyMeasurable
            (R.continuous_eval (G k) (D k) (r k)).measurable.aemeasurable]
        refine integrable_finsetSum _ fun t _ => ?_
        have h1 := (lemma_A_1_moments (R.uTerm t) 2).choose_spec.2
          (D k) (n k) (G k) (by have := hD k; omega) (hreg k) (r k)
        simpa [PolyRecursion.eval, sq_abs] using h1.1
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := (μSeq k : Measure (Fin R.K → ℝ)))
        (ae_of_all _ fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _) hint_sq (rad ^ 2)
      have hreal : (μSeq k : Measure (Fin R.K → ℝ)).real Kboxᶜ ≤ δ.toReal := by
        have hmono : (μSeq k : Measure (Fin R.K → ℝ)).real Kboxᶜ ≤
            (μSeq k : Measure (Fin R.K → ℝ)).real
              {x : Fin R.K → ℝ | rad ^ 2 ≤ ∑ t : Fin R.K, (x t) ^ 2} :=
          measureReal_mono hsub
        have hrad_sq : rad ^ 2 = (M2 + 1) / δ.toReal := Real.sq_sqrt (by positivity)
        have hrad_sq_pos : 0 < rad ^ 2 := by rw [hrad_sq]; positivity
        have hle1 : (μSeq k : Measure (Fin R.K → ℝ)).real
            {x : Fin R.K → ℝ | rad ^ 2 ≤ ∑ t : Fin R.K, (x t) ^ 2} ≤ M2 / rad ^ 2 := by
          rw [le_div_iff₀ hrad_sq_pos, mul_comm]
          exact hmarkov.trans (hM2 k)
        have hle2 : M2 / rad ^ 2 ≤ δ.toReal := by
          rw [hrad_sq, div_div_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        exact hmono.trans (hle1.trans hle2)
      calc (μSeq k : Measure (Fin R.K → ℝ)) Kboxᶜ
          = ENNReal.ofReal ((μSeq k : Measure (Fin R.K → ℝ)).real Kboxᶜ) := by
              rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal δ.toReal := ENNReal.ofReal_le_ofReal hreal
        _ = δ := ENNReal.ofReal_toReal hδtop
  have htight' : IsTightMeasureSet {((μ : ProbabilityMeasure (Fin R.K → ℝ)) : Measure (Fin R.K → ℝ)) |
      μ ∈ Set.range μSeq} := by
    have heq : {((μ : ProbabilityMeasure (Fin R.K → ℝ)) : Measure (Fin R.K → ℝ)) |
        μ ∈ Set.range μSeq} = Set.range fun k => (μSeq k : Measure (Fin R.K → ℝ)) := by
      ext ν; simp
    rw [heq]; exact htight
  have hcomp : IsCompact (closure (Set.range μSeq)) :=
    isCompact_closure_of_isTightMeasureSet htight'
  obtain ⟨μLim, _, ψ, hψ_mono, hψ_tend⟩ :=
    hcomp.isSeqCompact (fun k => subset_closure ⟨k, rfl⟩)
  have hpoly_all : ∀ P : MvPolynomial (Fin R.K) ℝ,
      Integrable (fun x => MvPolynomial.eval x P) (μLim : Measure (Fin R.K → ℝ)) ∧
      ∫ x, MvPolynomial.eval x P ∂(μLim : Measure (Fin R.K → ℝ)) =
        ∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K)) := by
    intro P
    let eP : HistTerm := HistTerm.ofMvPoly P R.uTerm
    obtain ⟨MP2, hMP20, hMP2⟩ := lemma_A_1_moments eP 2
    have hP_eval : ∀ k g, MvPolynomial.eval (R.eval (G k) (D k) g (r k)) P =
        eP.eval (G k) (D k) g (r k) := fun k g =>
      (HistTerm.eval_ofMvPoly (G k) (D k) g (r k) P R.uTerm).symm
    have hP_sq_int : ∀ k, Integrable (fun x => (MvPolynomial.eval x P) ^ 2)
        (μSeq k : Measure (Fin R.K → ℝ)) := by
      intro k
      have hcont : Continuous (fun x : Fin R.K → ℝ => (MvPolynomial.eval x P) ^ 2) :=
        (continuous_mvPoly_eval P).pow 2
      rw [show (μSeq k : Measure (Fin R.K → ℝ)) =
          (stdGaussian (Pairs (n k))).map (fun g => R.eval (G k) (D k) g (r k)) from rfl,
        integrable_map_measure hcont.aestronglyMeasurable
          (R.continuous_eval (G k) (D k) (r k)).measurable.aemeasurable]
      have h1 := (hMP2 (D k) (n k) (G k) (by have := hD k; omega) (hreg k) (r k)).1
      simpa [Function.comp_def, hP_eval, sq_abs] using h1
    have hP_int_k : ∀ k, Integrable (fun x => MvPolynomial.eval x P)
        (μSeq k : Measure (Fin R.K → ℝ)) := by
      intro k
      have hcont : Continuous (fun x : Fin R.K → ℝ => MvPolynomial.eval x P) :=
        continuous_mvPoly_eval P
      rw [show (μSeq k : Measure (Fin R.K → ℝ)) =
          (stdGaussian (Pairs (n k))).map (fun g => R.eval (G k) (D k) g (r k)) from rfl,
        integrable_map_measure hcont.aestronglyMeasurable
          (R.continuous_eval (G k) (D k) (r k)).measurable.aemeasurable]
      simpa [Function.comp_def, hP_eval] using eP.integrable (by have := hD k; omega) (G k) (r k)
    have hP_sq_bd : ∀ k, ∫ x, (MvPolynomial.eval x P) ^ 2 ∂(μSeq k : Measure (Fin R.K → ℝ)) ≤ MP2 := by
      intro k
      have hcont : Continuous (fun x : Fin R.K → ℝ => (MvPolynomial.eval x P) ^ 2) :=
        (continuous_mvPoly_eval P).pow 2
      rw [show (μSeq k : Measure (Fin R.K → ℝ)) =
          (stdGaussian (Pairs (n k))).map (fun g => R.eval (G k) (D k) g (r k)) from rfl,
        integral_map (R.continuous_eval (G k) (D k) (r k)).measurable.aemeasurable
          hcont.aestronglyMeasurable]
      have h1 := (hMP2 (D k) (n k) (G k) (by have := hD k; omega) (hreg k) (r k)).2
      simpa [hP_eval, sq_abs] using h1
    have hLim_sq : Integrable (fun x => (MvPolynomial.eval x P) ^ 2)
        (μLim : Measure (Fin R.K → ℝ)) ∧
        ∫ x, (MvPolynomial.eval x P) ^ 2 ∂(μLim : Measure (Fin R.K → ℝ)) ≤ MP2 := by
      have htrunc : ∀ L : ℕ,
          ∫ x, min (L : ℝ) ((MvPolynomial.eval x P) ^ 2) ∂(μLim : Measure (Fin R.K → ℝ)) ≤ MP2 := by
        intro L
        let fL : BoundedContinuousFunction (Fin R.K → ℝ) ℝ :=
          BoundedContinuousFunction.mkOfBound
            ⟨fun x => min (L : ℝ) ((MvPolynomial.eval x P) ^ 2),
              continuous_const.min ((continuous_mvPoly_eval P).pow 2)⟩
            (L : ℝ) (fun x y => by
              dsimp only [ContinuousMap.coe_mk]
              rw [Real.dist_eq, abs_le]
              have hx0 : 0 ≤ min (L : ℝ) ((MvPolynomial.eval x P) ^ 2) :=
                le_min (Nat.cast_nonneg L) (sq_nonneg _)
              have hx1 : min (L : ℝ) ((MvPolynomial.eval x P) ^ 2) ≤ (L : ℝ) := min_le_left _ _
              have hy0 : 0 ≤ min (L : ℝ) ((MvPolynomial.eval y P) ^ 2) :=
                le_min (Nat.cast_nonneg L) (sq_nonneg _)
              have hy1 : min (L : ℝ) ((MvPolynomial.eval y P) ^ 2) ≤ (L : ℝ) := min_le_left _ _
              constructor <;> linarith)
        have htendL : Tendsto (fun j => ∫ x, fL x ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ)))
            atTop (𝓝 (∫ x, fL x ∂(μLim : Measure (Fin R.K → ℝ)))) :=
          (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hψ_tend) fL
        refine le_of_tendsto htendL (Eventually.of_forall fun j => ?_)
        have hle : ∫ x, fL x ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ)) ≤
            ∫ x, (MvPolynomial.eval x P) ^ 2 ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ)) :=
          integral_mono (fL.integrable _) (hP_sq_int (ψ j)) fun x => min_le_right _ _
        exact hle.trans (hP_sq_bd (ψ j))
      have hlint : ∫⁻ x, ENNReal.ofReal ((MvPolynomial.eval x P) ^ 2)
          ∂(μLim : Measure (Fin R.K → ℝ)) ≤ ENNReal.ofReal MP2 := by
        have hmon : Monotone (fun L : ℕ => fun x : Fin R.K → ℝ =>
            ENNReal.ofReal (min (L : ℝ) ((MvPolynomial.eval x P) ^ 2))) := by
          intro L₁ L₂ hL x
          exact ENNReal.ofReal_le_ofReal (min_le_min_right _ (by exact_mod_cast hL))
        have hsup : (fun x : Fin R.K → ℝ => ENNReal.ofReal ((MvPolynomial.eval x P) ^ 2)) =
            fun x => ⨆ L : ℕ, ENNReal.ofReal (min (L : ℝ) ((MvPolynomial.eval x P) ^ 2)) := by
          funext x
          apply le_antisymm
          · obtain ⟨L, hL⟩ := exists_nat_ge ((MvPolynomial.eval x P) ^ 2)
            exact le_iSup_of_le L (by rw [min_eq_right hL])
          · exact iSup_le fun L => ENNReal.ofReal_le_ofReal (min_le_right _ _)
        rw [hsup, lintegral_iSup
          (f := fun L : ℕ => fun x : Fin R.K → ℝ => ENNReal.ofReal (min (L : ℝ) ((MvPolynomial.eval x P) ^ 2)))
          (fun L => (continuous_const.min ((continuous_mvPoly_eval P).pow 2)).measurable.ennreal_ofReal)
          hmon]
        refine iSup_le fun L => ?_
        have hcontL : Continuous (fun x : Fin R.K → ℝ => min (L : ℝ) ((MvPolynomial.eval x P) ^ 2)) :=
          continuous_const.min ((continuous_mvPoly_eval P).pow 2)
        have hintL : Integrable (fun x : Fin R.K → ℝ => min (L : ℝ) ((MvPolynomial.eval x P) ^ 2))
            (μLim : Measure (Fin R.K → ℝ)) :=
          Integrable.of_bound hcontL.aestronglyMeasurable (L : ℝ) (ae_of_all _ fun x => by
            rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg L) (sq_nonneg _))]
            exact min_le_left _ _)
        have h1 := ofReal_integral_eq_lintegral_ofReal hintL
          (ae_of_all _ fun x => le_min (Nat.cast_nonneg L) (sq_nonneg _))
        rw [← h1]
        exact ENNReal.ofReal_le_ofReal (htrunc L)
      have hint_sq : Integrable (fun x => (MvPolynomial.eval x P) ^ 2)
          (μLim : Measure (Fin R.K → ℝ)) := by
        refine ⟨((continuous_mvPoly_eval P).pow 2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
        exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
      refine ⟨hint_sq, ?_⟩
      have h1 := ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ => sq_nonneg _)
      rw [← h1] at hlint
      exact (ENNReal.ofReal_le_ofReal_iff hMP20).mp hlint
    have hint_Lim : Integrable (fun x => MvPolynomial.eval x P) (μLim : Measure (Fin R.K → ℝ)) := by
      refine Integrable.mono' ((integrable_const (1 : ℝ)).add hLim_sq.1)
        (continuous_mvPoly_eval P).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      change |MvPolynomial.eval x P| ≤ 1 + (MvPolynomial.eval x P) ^ 2
      nlinarith [sq_abs (MvPolynomial.eval x P), sq_nonneg (|MvPolynomial.eval x P| - 1)]
    refine ⟨hint_Lim, ?_⟩
    have htend_Lim : Tendsto (fun j => ∫ x, MvPolynomial.eval x P ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ)))
        atTop (𝓝 (∫ x, MvPolynomial.eval x P ∂(μLim : Measure (Fin R.K → ℝ)))) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨L, hL⟩ := exists_nat_gt ((3 * (MP2 + 1)) / δ)
      have hLpos : (0 : ℝ) < L := by
        have : 0 < 3 * (MP2 + 1) / δ := by positivity
        linarith
      let clipP : BoundedContinuousFunction (Fin R.K → ℝ) ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun x => max (-(L : ℝ)) (min (L : ℝ) (MvPolynomial.eval x P)),
            continuous_const.max (continuous_const.min (continuous_mvPoly_eval P))⟩
          (2 * (L : ℝ)) (fun x y => by
            dsimp only [ContinuousMap.coe_mk]
            rw [Real.dist_eq, abs_le]
            have hx1 : -(L : ℝ) ≤ max (-(L : ℝ)) (min (L : ℝ) (MvPolynomial.eval x P)) := le_max_left _ _
            have hx2 : max (-(L : ℝ)) (min (L : ℝ) (MvPolynomial.eval x P)) ≤ (L : ℝ) :=
              max_le (by linarith) (min_le_left _ _)
            have hy1 : -(L : ℝ) ≤ max (-(L : ℝ)) (min (L : ℝ) (MvPolynomial.eval y P)) := le_max_left _ _
            have hy2 : max (-(L : ℝ)) (min (L : ℝ) (MvPolynomial.eval y P)) ≤ (L : ℝ) :=
              max_le (by linarith) (min_le_left _ _)
            constructor <;> linarith)
      have hclip_err : ∀ x : Fin R.K → ℝ,
          |MvPolynomial.eval x P - clipP x| ≤ (MvPolynomial.eval x P) ^ 2 / (L : ℝ) := by
        intro x
        set y := MvPolynomial.eval x P
        change |y - max (-(L : ℝ)) (min (L : ℝ) y)| ≤ y ^ 2 / (L : ℝ)
        rcases le_total y (-(L : ℝ)) with h1 | h1
        · have hmin : min (L : ℝ) y = y := min_eq_right (by linarith)
          rw [hmin, max_eq_left h1, abs_of_nonpos (by linarith), le_div_iff₀ hLpos]
          nlinarith
        · rcases le_total y (L : ℝ) with h2 | h2
          · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]
            positivity
          · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg (by linarith),
              le_div_iff₀ hLpos]
            nlinarith
      have htail : ∀ (ν : Measure (Fin R.K → ℝ)),
          Integrable (fun x => MvPolynomial.eval x P) ν →
          Integrable (fun x => (MvPolynomial.eval x P) ^ 2) ν →
          (∫ x, (MvPolynomial.eval x P) ^ 2 ∂ν ≤ MP2) →
          Integrable (fun x => clipP x) ν →
          |∫ x, MvPolynomial.eval x P ∂ν - ∫ x, clipP x ∂ν| ≤ MP2 / (L : ℝ) := by
        intro ν h1 h2 hbd hc
        rw [← integral_sub h1 hc]
        calc |∫ x, (MvPolynomial.eval x P - clipP x) ∂ν|
            ≤ ∫ x, |MvPolynomial.eval x P - clipP x| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ x, (MvPolynomial.eval x P) ^ 2 / (L : ℝ) ∂ν :=
              integral_mono (h1.sub hc).abs (h2.div_const _) hclip_err
          _ = (∫ x, (MvPolynomial.eval x P) ^ 2 ∂ν) / (L : ℝ) := integral_div _ _
          _ ≤ MP2 / (L : ℝ) := div_le_div_of_nonneg_right hbd hLpos.le
      have htend_clip := Metric.tendsto_atTop.mp
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hψ_tend) clipP)
        (δ / 3) (by positivity)
      obtain ⟨J, hJ⟩ := htend_clip
      refine ⟨J, fun j hj => ?_⟩
      rw [Real.dist_eq]
      have h1 := htail (μSeq (ψ j) : Measure (Fin R.K → ℝ)) (hP_int_k (ψ j)) (hP_sq_int (ψ j))
        (hP_sq_bd (ψ j)) (clipP.integrable _)
      have h2 := htail (μLim : Measure (Fin R.K → ℝ)) hint_Lim hLim_sq.1 hLim_sq.2
        (clipP.integrable _)
      have h3 : |∫ x, clipP x ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ)) -
          ∫ x, clipP x ∂(μLim : Measure (Fin R.K → ℝ))| < δ / 3 := by
        simpa [Real.dist_eq] using hJ j hj
      have hMPL : MP2 / (L : ℝ) < δ / 3 := by
        rw [div_lt_iff₀ hLpos]
        have hL' := (div_lt_iff₀ hδ).mp hL
        nlinarith
      have htri : |∫ x, MvPolynomial.eval x P ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ)) -
            ∫ x, MvPolynomial.eval x P ∂(μLim : Measure (Fin R.K → ℝ))| ≤
          |∫ x, MvPolynomial.eval x P ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ)) -
            ∫ x, clipP x ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ))| +
          |∫ x, clipP x ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ)) -
            ∫ x, clipP x ∂(μLim : Measure (Fin R.K → ℝ))| +
          |∫ x, clipP x ∂(μLim : Measure (Fin R.K → ℝ)) -
            ∫ x, MvPolynomial.eval x P ∂(μLim : Measure (Fin R.K → ℝ))| := by
        have ha := abs_sub_le (∫ x, MvPolynomial.eval x P ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ)))
          (∫ x, clipP x ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ)))
          (∫ x, MvPolynomial.eval x P ∂(μLim : Measure (Fin R.K → ℝ)))
        have hb := abs_sub_le (∫ x, clipP x ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ)))
          (∫ x, clipP x ∂(μLim : Measure (Fin R.K → ℝ)))
          (∫ x, MvPolynomial.eval x P ∂(μLim : Measure (Fin R.K → ℝ)))
        linarith
      rw [abs_sub_comm (∫ x, clipP x ∂(μLim : Measure (Fin R.K → ℝ)))] at htri
      linarith
    have htend_SE : Tendsto (fun j => ∫ x, MvPolynomial.eval x P ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ)))
        atTop (𝓝 (∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K)))) := by
      have hD_top : Tendsto (fun j => D (ψ j)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        refine ⟨b, fun j hj => ?_⟩
        have h1 : j ≤ ψ j := hψ_mono.id_le j
        have h2 := hD (ψ j)
        omega
      have hSE_sub := (hSE P).comp hD_top
      obtain ⟨C, hC0, hC⟩ := lemma_A_1_diff eP
      rw [Metric.tendsto_atTop] at hSE_sub ⊢
      intro δ hδ
      obtain ⟨J₁, hJ₁⟩ := hSE_sub (δ / 2) (half_pos hδ)
      obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (2 * C / δ)
      refine ⟨max J₁ J₂, fun j hj => ?_⟩
      have hj1 : J₁ ≤ j := le_of_max_le_left hj
      have hj2 : J₂ ≤ j := le_of_max_le_right hj
      have hDge : (J₂ : ℝ) < (D (ψ j) : ℝ) := by
        have h1 : j ≤ ψ j := hψ_mono.id_le j
        have h2 := hD (ψ j)
        exact_mod_cast (by omega : J₂ < D (ψ j))
      have hDpos : (0 : ℝ) < D (ψ j) := by
        have := hD (ψ j); exact_mod_cast (by omega : 0 < D (ψ j))
      have hCD : C / (D (ψ j) : ℝ) < δ / 2 := by
        rw [div_lt_iff₀ hDpos]
        have h2 := (div_lt_iff₀ hδ).mp hJ₂
        nlinarith
      have hmap_eq : ∫ x, MvPolynomial.eval x P ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ)) =
          ∫ g, eP.eval (G (ψ j)) (D (ψ j)) g (r (ψ j)) ∂(stdGaussian (Pairs (n (ψ j)))) := by
        rw [show (μSeq (ψ j) : Measure (Fin R.K → ℝ)) =
            (stdGaussian (Pairs (n (ψ j)))).map (fun g => R.eval (G (ψ j)) (D (ψ j)) g (r (ψ j)))
            from rfl,
          integral_map (R.continuous_eval (G (ψ j)) (D (ψ j)) (r (ψ j))).measurable.aemeasurable
            (continuous_mvPoly_eval P).aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun g => hP_eval (ψ j) g)
      have hQ_eq : ∫ g, MvPolynomial.eval
            (R.eval (hypercubeGraph (D (ψ j))) (D (ψ j)) g ⟨0, pow_pos (by norm_num) (D (ψ j))⟩) P
            ∂(stdGaussian (Pairs (2 ^ D (ψ j)))) =
          ∫ g, eP.eval (hypercubeGraph (D (ψ j))) (D (ψ j)) g ⟨0, pow_pos (by norm_num) (D (ψ j))⟩
            ∂(stdGaussian (Pairs (2 ^ D (ψ j)))) :=
        integral_congr_ae (ae_of_all _ fun g =>
          (HistTerm.eval_ofMvPoly (hypercubeGraph (D (ψ j))) (D (ψ j)) g
            ⟨0, pow_pos (by norm_num) (D (ψ j))⟩ P R.uTerm).symm)
      have hdiff1 := (hC (D (ψ j)) (n (ψ j)) (G (ψ j)) (by have := hD (ψ j); omega)
        (hreg (ψ j)) (r (ψ j))).2
      have hdiff2 : |∫ g, MvPolynomial.eval
            (R.eval (hypercubeGraph (D (ψ j))) (D (ψ j)) g ⟨0, pow_pos (by norm_num) (D (ψ j))⟩) P
            ∂(stdGaussian (Pairs (2 ^ D (ψ j)))) -
          ∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K))| < δ / 2 := by
        simpa [Real.dist_eq] using hJ₁ j hj1
      rw [Real.dist_eq, hmap_eq]
      rw [← hQ_eq] at hdiff1
      calc |∫ g, eP.eval (G (ψ j)) (D (ψ j)) g (r (ψ j)) ∂(stdGaussian (Pairs (n (ψ j)))) -
            ∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K))|
          ≤ |∫ g, eP.eval (G (ψ j)) (D (ψ j)) g (r (ψ j)) ∂(stdGaussian (Pairs (n (ψ j)))) -
              ∫ g, MvPolynomial.eval
                (R.eval (hypercubeGraph (D (ψ j))) (D (ψ j)) g ⟨0, pow_pos (by norm_num) (D (ψ j))⟩) P
                ∂(stdGaussian (Pairs (2 ^ D (ψ j))))| +
            |∫ g, MvPolynomial.eval
                (R.eval (hypercubeGraph (D (ψ j))) (D (ψ j)) g ⟨0, pow_pos (by norm_num) (D (ψ j))⟩) P
                ∂(stdGaussian (Pairs (2 ^ D (ψ j)))) -
              ∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K))| := abs_sub_le _ _ _
        _ < δ / 2 + δ / 2 := by linarith
        _ = δ := by ring
    exact tendsto_nhds_unique htend_Lim htend_SE
  have hμLim_eq : (μLim : Measure (Fin R.K → ℝ)) =
      (stdGaussian (Fin R.K)).map (fun z => A.mulVec z) :=
    measure_eq_of_mvPoly_integrals_eq_gaussian A (μLim : Measure (Fin R.K → ℝ))
      (fun P => (hpoly_all P).1) (fun P => (hpoly_all P).2)
  obtain ⟨B, hB⟩ := hφ_bd
  let φB : BoundedContinuousFunction (Fin R.K → ℝ) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨φ, hφ_cont⟩ (2 * max B 0) (fun x y => by
      rw [Real.dist_eq]
      have hx := hB x; have hy := hB y
      calc |φ x - φ y| ≤ |φ x| + |φ y| := abs_sub _ _
        _ ≤ B + B := add_le_add hx hy
        _ ≤ 2 * max B 0 := by linarith [le_max_left B 0])
  have htend_φ : Tendsto (fun j => ∫ x, φB x ∂(μSeq (ψ j) : Measure (Fin R.K → ℝ)))
      atTop (𝓝 (∫ x, φB x ∂(μLim : Measure (Fin R.K → ℝ)))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hψ_tend) φB
  have hA_meas : Measurable (fun z : Fin R.K → ℝ => A.mulVec z) := (continuous_mulVec A).measurable
  have hlim_val : ∫ x, φB x ∂(μLim : Measure (Fin R.K → ℝ)) =
      ∫ z, φ (A.mulVec z) ∂(stdGaussian (Fin R.K)) := by
    change ∫ x, φ x ∂(μLim : Measure (Fin R.K → ℝ)) = _
    rw [hμLim_eq, integral_map hA_meas.aemeasurable hφ_cont.aestronglyMeasurable]
  rw [hlim_val, Metric.tendsto_atTop] at htend_φ
  obtain ⟨J, hJ⟩ := htend_φ ε hε
  have hclose := hJ J le_rfl
  have hmap_J : ∫ x, φB x ∂(μSeq (ψ J) : Measure (Fin R.K → ℝ)) =
      ∫ g, φ (R.eval (G (ψ J)) (D (ψ J)) g (r (ψ J))) ∂(stdGaussian (Pairs (n (ψ J)))) := by
    change ∫ x, φ x ∂((stdGaussian (Pairs (n (ψ J)))).map
        (fun g => R.eval (G (ψ J)) (D (ψ J)) g (r (ψ J)))) = _
    rw [integral_map (R.continuous_eval (G (ψ J)) (D (ψ J)) (r (ψ J))).measurable.aemeasurable
        hφ_cont.aestronglyMeasurable]
  rw [Real.dist_eq, hmap_J] at hclose
  linarith [hgt (ψ J)]

/-- Uniform rootwise convergence of `E[(θ(u_r) - F(u_r))²]` to `E[(θ(A Z) - F(A Z))²]` for any
bounded continuous `θ` (`|θ| ≤ 1`) and polynomial `F`. -/
theorem tendsto_expectation_sq_diff_uniform
    (R : PolyRecursion) (A : Matrix (Fin R.K) (Fin R.K) ℝ)
    (hSE : ∀ P : MvPolynomial (Fin R.K) ℝ,
      Tendsto (fun D : ℕ =>
        ∫ g, MvPolynomial.eval
            (R.eval (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩) P
          ∂(stdGaussian (Pairs (2 ^ D))))
        atTop (𝓝 (∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K)))))
    (θ : (Fin R.K → ℝ) → ℝ) (hθ_cont : Continuous θ) (hθ_bd : ∀ x, |θ x| ≤ 1)
    (F : MvPolynomial (Fin R.K) ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ,
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        D₀ ≤ D → 1 ≤ n → G.IsRegularOfDegree D → ∀ r : Fin n,
        |∫ g, (θ (R.eval G D g r) - MvPolynomial.eval (R.eval G D g r) F) ^ 2
            ∂(stdGaussian (Pairs n)) -
          ∫ z, (θ (A.mulVec z) - MvPolynomial.eval (A.mulVec z) F) ^ 2
            ∂(stdGaussian (Fin R.K))| ≤ ε := by
  intro ε hε
  let ψ : (Fin R.K → ℝ) → ℝ := fun x => (θ x - MvPolynomial.eval x F) ^ 2
  have hψ_cont : Continuous ψ := (hθ_cont.sub (continuous_mvPoly_eval F)).pow 2
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x => sq_nonneg _
  let eF : HistTerm := HistTerm.ofMvPoly F R.uTerm
  obtain ⟨MF4, hMF40, hMF4⟩ := lemma_A_1_moments eF 4
  have hψ_sq_dom : ∀ x : Fin R.K → ℝ, ψ x ^ 2 ≤ 64 * (1 + (MvPolynomial.eval x F) ^ 4) := by
    intro x
    have h1 : |θ x - MvPolynomial.eval x F| ≤ 1 + |MvPolynomial.eval x F| := by
      calc |θ x - MvPolynomial.eval x F| ≤ |θ x| + |MvPolynomial.eval x F| := abs_sub _ _
        _ ≤ 1 + |MvPolynomial.eval x F| := by linarith [hθ_bd x]
    have h2 : ψ x ≤ 2 * (1 + (MvPolynomial.eval x F) ^ 2) := by
      unfold ψ
      have hsq : (θ x - MvPolynomial.eval x F) ^ 2 ≤ (1 + |MvPolynomial.eval x F|) ^ 2 := by
        nlinarith [sq_abs (θ x - MvPolynomial.eval x F), abs_nonneg (θ x - MvPolynomial.eval x F)]
      nlinarith [sq_abs (MvPolynomial.eval x F), sq_nonneg (1 - |MvPolynomial.eval x F|)]
    have h3 : (1 + (MvPolynomial.eval x F) ^ 2) ^ 2 ≤ 2 * (1 + (MvPolynomial.eval x F) ^ 4) := by
      nlinarith [sq_nonneg (1 - (MvPolynomial.eval x F) ^ 2)]
    have h4 : ψ x ^ 2 ≤ (2 * (1 + (MvPolynomial.eval x F) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (hψ_nn x) h2 2
    nlinarith
  have hA_sq_int : Integrable (fun z => ψ (A.mulVec z) ^ 2) (stdGaussian (Fin R.K)) := by
    have hcont : Continuous (fun z : Fin R.K → ℝ => ψ (A.mulVec z) ^ 2) :=
      (hψ_cont.comp (continuous_mulVec A)).pow 2
    have hF4 := integrable_mvPoly_gaussian A (F ^ 4)
    refine Integrable.mono' (((integrable_const (1 : ℝ)).add hF4).const_mul 64)
      hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change |ψ (A.mulVec z) ^ 2| ≤ 64 * (1 + MvPolynomial.eval (A.mulVec z) (F ^ 4))
    rw [abs_of_nonneg (sq_nonneg _), map_pow]
    exact hψ_sq_dom (A.mulVec z)
  have hA_int : Integrable (fun z => ψ (A.mulVec z)) (stdGaussian (Fin R.K)) := by
    have hcont : Continuous (fun z : Fin R.K → ℝ => ψ (A.mulVec z)) :=
      hψ_cont.comp (continuous_mulVec A)
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hA_sq_int)
      hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change |ψ (A.mulVec z)| ≤ 1 + ψ (A.mulVec z) ^ 2
    rw [abs_of_nonneg (hψ_nn _)]
    nlinarith [sq_nonneg (ψ (A.mulVec z) - 1)]
  set M_all : ℝ := 64 * (1 + MF4) + ∫ z, ψ (A.mulVec z) ^ 2 ∂(stdGaussian (Fin R.K)) + 1
  have hMall_pos : 0 < M_all := by
    have : 0 ≤ ∫ z, ψ (A.mulVec z) ^ 2 ∂(stdGaussian (Fin R.K)) :=
      integral_nonneg fun _ => sq_nonneg _
    linarith
  obtain ⟨L, hL⟩ := exists_nat_gt (3 * M_all / ε)
  have hLpos : (0 : ℝ) < L := by
    have : 0 < 3 * M_all / ε := by positivity
    linarith
  let ψL : (Fin R.K → ℝ) → ℝ := fun x => min (L : ℝ) (ψ x)
  have hψL_cont : Continuous ψL := continuous_const.min hψ_cont
  have hψL_bd : ∃ B : ℝ, ∀ x, |ψL x| ≤ B :=
    ⟨(L : ℝ), fun x => by
      rw [abs_of_nonneg (le_min (Nat.cast_nonneg L) (hψ_nn x))]
      exact min_le_left _ _⟩
  obtain ⟨D₀, hD₀⟩ := tendsto_expectation_boundedContinuous_uniform R A hSE ψL hψL_cont hψL_bd
    (ε / 3) (by positivity)
  refine ⟨max D₀ 1, fun D n G _ hD hn hreg r => ?_⟩
  have hD1 : 1 ≤ D := le_of_max_le_right hD
  have hDD0 : D₀ ≤ D := le_of_max_le_left hD
  have hG_sq_int : Integrable (fun g => ψ (R.eval G D g r) ^ 2) (stdGaussian (Pairs n)) := by
    have hcont : Continuous (fun g => ψ (R.eval G D g r) ^ 2) :=
      (hψ_cont.comp (R.continuous_eval G D r)).pow 2
    have hF4 := (hMF4 D n G hD1 hreg r).1
    refine Integrable.mono' (((integrable_const (1 : ℝ)).add hF4).const_mul 64)
      hcont.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    change |ψ (R.eval G D g r) ^ 2| ≤ 64 * (1 + |eF.eval G D g r| ^ 4)
    rw [abs_of_nonneg (sq_nonneg _)]
    have heval := HistTerm.eval_ofMvPoly G D g r F R.uTerm
    have hpow4 : |eF.eval G D g r| ^ 4 = (MvPolynomial.eval (R.eval G D g r) F) ^ 4 := by
      rw [show eF.eval G D g r = MvPolynomial.eval (R.eval G D g r) F from heval]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [hpow4]
    exact hψ_sq_dom (R.eval G D g r)
  have hG_int : Integrable (fun g => ψ (R.eval G D g r)) (stdGaussian (Pairs n)) := by
    have hcont : Continuous (fun g => ψ (R.eval G D g r)) :=
      hψ_cont.comp (R.continuous_eval G D r)
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hG_sq_int)
      hcont.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    change |ψ (R.eval G D g r)| ≤ 1 + ψ (R.eval G D g r) ^ 2
    rw [abs_of_nonneg (hψ_nn _)]
    nlinarith [sq_nonneg (ψ (R.eval G D g r) - 1)]
  have hG_sq_bd : ∫ g, ψ (R.eval G D g r) ^ 2 ∂(stdGaussian (Pairs n)) ≤ M_all := by
    have hF4 := hMF4 D n G hD1 hreg r
    have h1 : ∫ g, ψ (R.eval G D g r) ^ 2 ∂(stdGaussian (Pairs n)) ≤
        ∫ g, 64 * (1 + |eF.eval G D g r| ^ 4) ∂(stdGaussian (Pairs n)) := by
      refine integral_mono hG_sq_int (((integrable_const (1 : ℝ)).add hF4.1).const_mul 64) fun g => ?_
      have heval := HistTerm.eval_ofMvPoly G D g r F R.uTerm
      have hpow4 : |eF.eval G D g r| ^ 4 = (MvPolynomial.eval (R.eval G D g r) F) ^ 4 := by
        rw [show eF.eval G D g r = MvPolynomial.eval (R.eval G D g r) F from heval]
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rw [hpow4]
      exact hψ_sq_dom (R.eval G D g r)
    rw [integral_const_mul, integral_add (integrable_const 1) hF4.1, integral_const] at h1
    simp only [probReal_univ, one_smul] at h1
    have : 0 ≤ ∫ z, ψ (A.mulVec z) ^ 2 ∂(stdGaussian (Fin R.K)) :=
      integral_nonneg fun _ => sq_nonneg _
    linarith [hF4.2]
  have hA_sq_bd : ∫ z, ψ (A.mulVec z) ^ 2 ∂(stdGaussian (Fin R.K)) ≤ M_all := by linarith
  have htail_pt : ∀ x : Fin R.K → ℝ, 0 ≤ ψ x - ψL x ∧ ψ x - ψL x ≤ ψ x ^ 2 / (L : ℝ) := by
    intro x
    refine ⟨sub_nonneg.mpr (min_le_right _ _), ?_⟩
    rcases le_total (ψ x) (L : ℝ) with h | h
    · simp only [ψL, min_eq_right h, sub_self]; positivity
    · simp only [ψL, min_eq_left h, le_div_iff₀ hLpos]
      nlinarith [hψ_nn x]
  have hG_tail : |∫ g, ψ (R.eval G D g r) ∂(stdGaussian (Pairs n)) -
      ∫ g, ψL (R.eval G D g r) ∂(stdGaussian (Pairs n))| ≤ M_all / (L : ℝ) := by
    have hL_int : Integrable (fun g => ψL (R.eval G D g r)) (stdGaussian (Pairs n)) :=
      Integrable.of_bound (hψL_cont.comp (R.continuous_eval G D r)).aestronglyMeasurable (L : ℝ)
        (ae_of_all _ fun g => by
          rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg L) (hψ_nn _))]
          exact min_le_left _ _)
    rw [← integral_sub hG_int hL_int,
      abs_of_nonneg (integral_nonneg fun g => (htail_pt _).1)]
    calc ∫ g, (ψ (R.eval G D g r) - ψL (R.eval G D g r)) ∂(stdGaussian (Pairs n))
        ≤ ∫ g, ψ (R.eval G D g r) ^ 2 / (L : ℝ) ∂(stdGaussian (Pairs n)) :=
          integral_mono (hG_int.sub hL_int) (hG_sq_int.div_const _) fun g => (htail_pt _).2
      _ = (∫ g, ψ (R.eval G D g r) ^ 2 ∂(stdGaussian (Pairs n))) / (L : ℝ) := integral_div _ _
      _ ≤ M_all / (L : ℝ) := div_le_div_of_nonneg_right hG_sq_bd hLpos.le
  have hA_tail : |∫ z, ψ (A.mulVec z) ∂(stdGaussian (Fin R.K)) -
      ∫ z, ψL (A.mulVec z) ∂(stdGaussian (Fin R.K))| ≤ M_all / (L : ℝ) := by
    have hL_int : Integrable (fun z => ψL (A.mulVec z)) (stdGaussian (Fin R.K)) :=
      Integrable.of_bound (hψL_cont.comp (continuous_mulVec A)).aestronglyMeasurable (L : ℝ)
        (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg L) (hψ_nn _))]
          exact min_le_left _ _)
    rw [← integral_sub hA_int hL_int,
      abs_of_nonneg (integral_nonneg fun z => (htail_pt _).1)]
    calc ∫ z, (ψ (A.mulVec z) - ψL (A.mulVec z)) ∂(stdGaussian (Fin R.K))
        ≤ ∫ z, ψ (A.mulVec z) ^ 2 / (L : ℝ) ∂(stdGaussian (Fin R.K)) :=
          integral_mono (hA_int.sub hL_int) (hA_sq_int.div_const _) fun z => (htail_pt _).2
      _ = (∫ z, ψ (A.mulVec z) ^ 2 ∂(stdGaussian (Fin R.K))) / (L : ℝ) := integral_div _ _
      _ ≤ M_all / (L : ℝ) := div_le_div_of_nonneg_right hA_sq_bd hLpos.le
  have hmid := hD₀ D n G hDD0 hn hreg r
  have hML : M_all / (L : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hLpos]
    have := (div_lt_iff₀ hε).mp hL
    linarith
  have htri : |∫ g, ψ (R.eval G D g r) ∂(stdGaussian (Pairs n)) -
        ∫ z, ψ (A.mulVec z) ∂(stdGaussian (Fin R.K))| ≤
      |∫ g, ψ (R.eval G D g r) ∂(stdGaussian (Pairs n)) -
        ∫ g, ψL (R.eval G D g r) ∂(stdGaussian (Pairs n))| +
      |∫ g, ψL (R.eval G D g r) ∂(stdGaussian (Pairs n)) -
        ∫ z, ψL (A.mulVec z) ∂(stdGaussian (Fin R.K))| +
      |∫ z, ψL (A.mulVec z) ∂(stdGaussian (Fin R.K)) -
        ∫ z, ψ (A.mulVec z) ∂(stdGaussian (Fin R.K))| := by
    have h1 := abs_sub_le (∫ g, ψ (R.eval G D g r) ∂(stdGaussian (Pairs n)))
      (∫ g, ψL (R.eval G D g r) ∂(stdGaussian (Pairs n)))
      (∫ z, ψ (A.mulVec z) ∂(stdGaussian (Fin R.K)))
    have h2 := abs_sub_le (∫ g, ψL (R.eval G D g r) ∂(stdGaussian (Pairs n)))
      (∫ z, ψL (A.mulVec z) ∂(stdGaussian (Fin R.K)))
      (∫ z, ψ (A.mulVec z) ∂(stdGaussian (Fin R.K)))
    linarith
  rw [abs_sub_comm (∫ z, ψL (A.mulVec z) ∂(stdGaussian (Fin R.K)))] at htri
  linarith

end SpinGlassHighDim
