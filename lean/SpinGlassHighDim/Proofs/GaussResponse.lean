-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Proofs.GaussParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp

/-!
# Finite Gaussian Gibbs ensembles with a deterministic offset

For a coefficient array `a : (S → Bool) → ι → ℝ` and a deterministic offset `c : (S → Bool) → ℝ`
the Hamiltonian is `H_g(σ) = ∑_k a(σ,k) g_k + c(σ)` with i.i.d. standard Gaussian disorder `g`.
Differentiating a configuration probability in one disorder coordinate gives its probability
times a centered coefficient (the offset does not depend on `g`), so Gaussian integration by
parts turns an expected linear response into a two-replica average. Along a continuously
differentiable coefficient path the expected log partition function is differentiable, with
derivative the expected Gibbs average of the velocity Hamiltonian.
-/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory ProbabilityTheory

namespace Gauss
open Filter Topology

variable {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι]

/-- The Gaussian Hamiltonian with offset, `H_g(σ) = ∑_k a(σ,k) g_k + c(σ)`. -/
def offHam (a : (S → Bool) → ι → ℝ) (c : (S → Bool) → ℝ) (g : ι → ℝ) (σ : S → Bool) : ℝ :=
  ∑ k, a σ k * g k + c σ

/-- The linear Gaussian Hamiltonian `∑_k b(σ,k) g_k` (no offset). -/
def linHam (b : (S → Bool) → ι → ℝ) (g : ι → ℝ) (σ : S → Bool) : ℝ :=
  ∑ k, b σ k * g k

/-- The partition function `∑_σ exp(H(σ))`. -/
noncomputable def Z (H : (S → Bool) → ℝ) : ℝ := ∑ σ, Real.exp (H σ)

/-- The Gibbs probability `exp(H(σ)) / Z`. -/
noncomputable def prob (H : (S → Bool) → ℝ) (σ : S → Bool) : ℝ := Real.exp (H σ) / Z H

/-- The Gibbs average `⟨f⟩ = ∑_σ prob(σ) f(σ)`. -/
noncomputable def avg (H : (S → Bool) → ℝ) (f : (S → Bool) → ℝ) : ℝ := ∑ σ, prob H σ * f σ

/-- The two-replica Gibbs average `⟨f(σ¹,σ²)⟩`. -/
noncomputable def pair (H : (S → Bool) → ℝ) (f : (S → Bool) → (S → Bool) → ℝ) : ℝ :=
  ∑ σ, ∑ τ, prob H σ * prob H τ * f σ τ

/-- `log ∑_σ exp(H_g(σ))` for the Hamiltonian with offset. -/
noncomputable def logZ (a : (S → Bool) → ι → ℝ) (c : (S → Bool) → ℝ) (g : ι → ℝ) : ℝ :=
  Real.log (Z (offHam a c g))

/-- The expected log partition function `E log ∑_σ exp(∑_k a(σ,k) g_k + c(σ))`. -/
noncomputable def freeEnergy (a : (S → Bool) → ι → ℝ) (c : (S → Bool) → ℝ) : ℝ :=
  ∫ g, logZ a c g ∂(stdGaussian ι)

/-- The covariance `∑_k a(σ,k) a(τ,k)` of the Gaussian part of the Hamiltonian. -/
def cov (a : (S → Bool) → ι → ℝ) (σ τ : S → Bool) : ℝ := ∑ k, a σ k * a τ k

/-- The covariance response `∑_k b(σ,k) (a(σ,k) - a(τ,k))`. -/
def covTest (a b : (S → Bool) → ι → ℝ) (σ τ : S → Bool) : ℝ := ∑ k, b σ k * (a σ k - a τ k)

theorem Z_pos (H : (S → Bool) → ℝ) : 0 < Z H :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem prob_pos (H : (S → Bool) → ℝ) (σ : S → Bool) : 0 < prob H σ :=
  div_pos (Real.exp_pos _) (Z_pos H)

theorem prob_sum (H : (S → Bool) → ℝ) : ∑ σ, prob H σ = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (Z_pos H).ne'

theorem prob_bound (H : (S → Bool) → ℝ) (σ : S → Bool) : ‖prob H σ‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (prob_pos H σ), ← prob_sum H]
  exact Finset.single_le_sum (f := prob H) (fun τ _ => (prob_pos H τ).le) (Finset.mem_univ σ)

/-- A two-replica average of a function bounded by `C` is bounded by `C`. -/
theorem pair_abs_le (H : (S → Bool) → ℝ) (f : (S → Bool) → (S → Bool) → ℝ) (C : ℝ)
    (hf : ∀ σ τ, |f σ τ| ≤ C) : |pair H f| ≤ C := by
  unfold pair
  calc
    _ ≤ ∑ σ, |∑ τ, prob H σ * prob H τ * f σ τ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, ∑ τ, |prob H σ * prob H τ * f σ τ| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, ∑ τ, prob H σ * prob H τ * C := Finset.sum_le_sum fun σ _ =>
      Finset.sum_le_sum fun τ _ => by
        rw [abs_mul, abs_of_pos (mul_pos (prob_pos H σ) (prob_pos H τ))]
        exact mul_le_mul_of_nonneg_left (hf σ τ) (mul_pos (prob_pos H σ) (prob_pos H τ)).le
    _ = C := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, prob_sum, mul_one, one_mul]

/-- A two-replica average of a nonnegative function is nonnegative. -/
theorem pair_nonneg (H : (S → Bool) → ℝ) (f : (S → Bool) → (S → Bool) → ℝ)
    (hf : ∀ σ τ, 0 ≤ f σ τ) : 0 ≤ pair H f :=
  Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun τ _ =>
    mul_nonneg (mul_pos (prob_pos H σ) (prob_pos H τ)).le (hf σ τ)

/-- The two-replica average of a product is the square of the Gibbs average. -/
theorem pair_mul_self (H : (S → Bool) → ℝ) (f : (S → Bool) → ℝ) :
    pair H (fun σ τ => f σ * f τ) = avg H f ^ 2 := by
  unfold pair avg
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem coord (i : ι) : Integrable (fun g : ι → ℝ => g i) (stdGaussian ι) :=
  ((measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp
    measurable_id.aestronglyMeasurable).mpr ((memLp_id_gaussianReal 1).integrable (by simp))

theorem prob_meas (a : (S → Bool) → ι → ℝ) (c : (S → Bool) → ℝ) (σ : S → Bool) :
    Measurable (fun g => prob (offHam a c g) σ) := by
  unfold prob Z offHam
  fun_prop

theorem prob_int (a : (S → Bool) → ι → ℝ) (c : (S → Bool) → ℝ) (σ : S → Bool) :
    Integrable (fun g => prob (offHam a c g) σ) (stdGaussian ι) := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  exact (integrable_const (1 : ℝ)).mono' (prob_meas a c σ).aestronglyMeasurable
    (ae_of_all _ fun _ => prob_bound _ σ)

theorem pair_int (a : (S → Bool) → ι → ℝ) (c : (S → Bool) → ℝ)
    (f : (S → Bool) → (S → Bool) → ℝ) :
    Integrable (fun g => pair (offHam a c g) f) (stdGaussian ι) := by
  unfold pair
  exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ =>
    ((prob_int a c σ).mul_bdd (prob_meas a c τ).aestronglyMeasurable
      (ae_of_all _ fun _ => prob_bound _ τ)).mul_const (f σ τ)

theorem logZ_integrable (a : (S → Bool) → ι → ℝ) (c : (S → Bool) → ℝ) :
    Integrable (logZ a c) (stdGaussian ι) := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  have hham (σ : S → Bool) : Integrable (fun g => |offHam a c g σ|) (stdGaussian ι) := by
    unfold offHam
    exact ((integrable_finsetSum _ (fun i _ => (coord i).const_mul (a σ i))).add
      (integrable_const (c σ))).abs
  let N : ℝ := Fintype.card (S → Bool)
  have hN : 1 ≤ N := by unfold N; exact_mod_cast Fintype.card_pos (α := S → Bool)
  have hsum := integrable_finsetSum Finset.univ (fun σ _ => hham σ)
  refine (hsum.add (integrable_const (Real.log N))).mono' ?_ (ae_of_all _ fun g => ?_)
  · unfold logZ Z offHam
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  let M := ∑ σ, |offHam a c g σ|
  have hM (σ : S → Bool) : |offHam a c g σ| ≤ M :=
    Finset.single_le_sum (f := fun τ => |offHam a c g τ|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ σ)
  have hZ : 0 < Z (offHam a c g) := Z_pos _
  rw [Real.norm_eq_abs]
  change |Real.log _| ≤ M + Real.log N
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← Real.exp_le_exp, Real.exp_log hZ]
    let τ : S → Bool := fun _ => false
    exact le_trans (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hM τ)).1, Real.log_nonneg hN] :
        -(M + Real.log N) ≤ offHam a c g τ))
      (Finset.single_le_sum (f := fun σ => Real.exp (offHam a c g σ))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ τ))
  · rw [Real.log_le_iff_le_exp hZ, Real.exp_add, Real.exp_log (by linarith : 0 < N)]
    calc
      _ ≤ ∑ _σ : S → Bool, Real.exp M :=
        Finset.sum_le_sum fun σ _ => Real.exp_le_exp.mpr (abs_le.mp (hM σ)).2
      _ = Real.exp M * N := by simp [N, mul_comm]

/-! ## Linear response and Gaussian integration by parts -/

section Response

variable (a b : (S → Bool) → ι → ℝ) (c : (S → Bool) → ℝ)

/-- `∂_{g_i} prob(σ) = ∑_τ prob(σ) prob(τ) (a(σ,i) - a(τ,i))`. -/
noncomputable def dprob (σ : S → Bool) (i : ι) (g : ι → ℝ) : ℝ :=
  ∑ τ, prob (offHam a c g) σ * prob (offHam a c g) τ * (a σ i - a τ i)

theorem dprob_int (σ : S → Bool) (i : ι) : Integrable (dprob a c σ i) (stdGaussian ι) := by
  exact integrable_finsetSum _ fun τ _ =>
    ((prob_int a c σ).mul_bdd (prob_meas a c τ).aestronglyMeasurable
      (ae_of_all _ fun _ => prob_bound _ τ)).mul_const (a σ i - a τ i)

theorem dprob_eq (σ : S → Bool) (i : ι) (g : ι → ℝ) :
    dprob a c σ i g =
    (Real.exp (offHam a c g σ) * a σ i * Z (offHam a c g) -
      Real.exp (offHam a c g σ) * ∑ τ, Real.exp (offHam a c g τ) * a τ i) /
      Z (offHam a c g) ^ 2 := by
  let H := offHam a c g
  have hz := (Z_pos H).ne'
  change (∑ τ, prob H σ * prob H τ * (a σ i - a τ i)) =
    (Real.exp (H σ) * a σ i * Z H - Real.exp (H σ) * ∑ τ, Real.exp (H τ) * a τ i) / Z H ^ 2
  rw [eq_div_iff (pow_ne_zero 2 hz), Finset.sum_mul]
  conv_rhs => lhs; rhs; unfold Z
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold prob
  field_simp

theorem dprob_deriv [DecidableEq ι] (σ : S → Bool) (i : ι) (g : ι → ℝ) (x : ℝ) :
    HasDerivAt (fun y => prob (offHam a c (Function.update g i y)) σ)
      (dprob a c σ i (Function.update g i x)) x := by
  have hd (τ : S → Bool) : HasDerivAt (fun y => offHam a c (Function.update g i y) τ)
      (a τ i) x := by
    have he (y : ℝ) : offHam a c (Function.update g i y) τ =
        ((∑ j ∈ Finset.univ.erase i, a τ j * g j) + c τ) + a τ i * y := by
      unfold offHam
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
      have hs : ∑ j ∈ Finset.univ.erase i, a τ j * Function.update g i y j =
          ∑ j ∈ Finset.univ.erase i, a τ j * g j :=
        Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hs]
      ring
    simp_rw [he]
    simpa using ((hasDerivAt_id' x).const_mul (a τ i)).const_add
      ((∑ j ∈ Finset.univ.erase i, a τ j * g j) + c τ)
  rw [dprob_eq]
  exact (hd σ).exp.div (HasDerivAt.fun_sum (u := Finset.univ)
    fun τ _ => (hd τ).exp) (Z_pos _).ne'

theorem coord_prob_int (σ : S → Bool) (i : ι) :
    Integrable (fun g => g i * prob (offHam a c g) σ) (stdGaussian ι) :=
  (coord i).mul_bdd (prob_meas a c σ).aestronglyMeasurable
    (ae_of_all _ fun _ => prob_bound _ σ)

/-- Gaussian integration by parts for one configuration probability:
`E[g_i prob(σ)] = E[∂_{g_i} prob(σ)]`. -/
theorem coord_prob_eq [DecidableEq ι] (σ : S → Bool) (i : ι) :
    ∫ g, g i * prob (offHam a c g) σ ∂stdGaussian ι = ∫ g, dprob a c σ i g ∂stdGaussian ι :=
  GaussParts.product i _ _ (dprob_deriv a c σ i) (prob_int a c σ) (dprob_int a c σ i)
    (coord_prob_int a c σ i)

/-- The Gibbs average of the velocity Hamiltonian, `⟨∑_k b(σ,k) g_k⟩`. -/
noncomputable def slope (g : ι → ℝ) : ℝ :=
  ∑ σ, prob (offHam a c g) σ * linHam b g σ

theorem slope_int : Integrable (slope a b c) (stdGaussian ι) := by
  exact integrable_finsetSum _ fun σ _ =>
    (integrable_finsetSum _ fun i _ => (coord i).const_mul (b σ i)).bdd_mul
      (prob_meas a c σ).aestronglyMeasurable (ae_of_all _ fun _ => prob_bound _ σ)

theorem slope_eq :
    ∫ g, slope a b c g ∂stdGaussian ι =
      ∫ g, pair (offHam a c g) (covTest a b) ∂stdGaussian ι := by
  classical
  have hleft (g : ι → ℝ) : slope a b c g =
      ∑ σ, ∑ i, b σ i * (g i * prob (offHam a c g) σ) := by
    simp only [slope, linHam, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hright (g : ι → ℝ) : pair (offHam a c g) (covTest a b) =
      ∑ σ, ∑ i, b σ i * dprob a c σ i g := by
    simp only [pair, covTest, dprob, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hleft, hright]
  have hl (σ : S → Bool) (i : ι) := (coord_prob_int a c σ i).const_mul (b σ i)
  have hr (σ : S → Bool) (i : ι) := (dprob_int a c σ i).const_mul (b σ i)
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun i _ => hl σ i)),
    integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun i _ => hr σ i))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ (fun i _ => hl σ i), integral_finsetSum _ (fun i _ => hr σ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul]
  exact congrArg (b σ i * ·) (coord_prob_eq a c σ i)

end Response

/-! ## Differentiating along a coefficient path -/

section Calculus

variable (a b : ℝ → (S → Bool) → ι → ℝ) (c : (S → Bool) → ℝ) {x : ℝ}

private theorem envelope (ha : ∀ σ i, ContinuousAt (fun t => a t σ i) x) :
    ∃ M : (ι → ℝ) → ℝ, Integrable M (stdGaussian ι) ∧
      ∀ᶠ t in 𝓝 x, ∀ g σ, |linHam (a t) g σ| ≤ M g := by
  let B := fun σ i => |a x σ i| + 1
  let M := fun g : ι → ℝ => ∑ σ, ∑ i, B σ i * |g i|
  refine ⟨M, integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun i _ =>
    (coord i).abs.const_mul (B σ i), ?_⟩
  have hb : ∀ᶠ t in 𝓝 x, ∀ σ i, |a t σ i| < B σ i :=
    eventually_all.mpr fun σ => eventually_all.mpr fun i =>
      (ha σ i).abs.eventually (gt_mem_nhds (by unfold B; linarith))
  filter_upwards [hb] with t ht
  intro g σ
  calc
    _ ≤ ∑ i, |a t σ i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, B σ i * |g i| := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (ht σ i).le (abs_nonneg _)
    _ ≤ M g := Finset.single_le_sum (f := fun τ => ∑ i, B τ i * |g i|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by unfold B; positivity) (Finset.mem_univ σ)

private theorem log_bound (H : (S → Bool) → ℝ) (M : ℝ) (h : ∀ σ, |H σ| ≤ M) :
    ‖Real.log (Z H)‖ ≤ M + Real.log (Fintype.card (S → Bool)) := by
  let N : ℝ := Fintype.card (S → Bool)
  have hN : 1 ≤ N := by unfold N; exact_mod_cast Fintype.card_pos (α := S → Bool)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · rw [← Real.exp_le_exp, Real.exp_log (Z_pos H)]
    let σ : S → Bool := fun _ => false
    apply le_trans _ (Finset.single_le_sum (f := fun τ => Real.exp (H τ))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ σ))
    exact Real.exp_le_exp.mpr (by change -(M + Real.log N) ≤ H σ
                                  linarith [(abs_le.mp (h σ)).1, Real.log_nonneg hN])
  · rw [Real.log_le_iff_le_exp (Z_pos H), Real.exp_add, Real.exp_log (by positivity)]
    calc
      _ ≤ ∑ _σ : S → Bool, Real.exp M :=
        Finset.sum_le_sum fun σ _ => Real.exp_le_exp.mpr (abs_le.mp (h σ)).2
      _ = _ := by simp [mul_comm]

private theorem offHam_abs_le (A : (S → Bool) → ι → ℝ) (g : ι → ℝ) (σ : S → Bool) :
    |offHam A c g σ| ≤ |linHam A g σ| + ∑ τ, |c τ| := by
  unfold offHam
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  exact Finset.single_le_sum (f := fun τ => |c τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)

theorem energy_continuous (ha : ∀ σ i, Continuous (fun t => a t σ i)) :
    Continuous (fun t => freeEnergy (a t) c) := by
  have : IsProbabilityMeasure (stdGaussian ι) := by unfold stdGaussian; infer_instance
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨M, hM, hb⟩ := envelope a (x := x) (fun σ i => (ha σ i).continuousAt)
  refine continuousAt_of_dominated (F := fun t g => logZ (a t) c g)
    (Eventually.of_forall fun t => (logZ_integrable (a t) c).aestronglyMeasurable)
    ?_ ((hM.add (integrable_const (∑ τ, |c τ|))).add
      (integrable_const (Real.log (Fintype.card (S → Bool))))) ?_
  · filter_upwards [hb] with t ht
    exact ae_of_all _ fun g => log_bound _ _ fun σ =>
      (offHam_abs_le c (a t) g σ).trans (add_le_add (ht g σ) le_rfl)
  · refine ae_of_all _ fun g => ?_
    exact (show Continuous (fun t => Z (offHam (a t) c g)) by
      unfold Z offHam; fun_prop).continuousAt.log (Z_pos _).ne'

private theorem slope_bound (A B : (S → Bool) → ι → ℝ) (g : ι → ℝ) (M : ℝ)
    (h : ∀ σ, |linHam B g σ| ≤ M) : ‖slope A B c g‖ ≤ M := by
  unfold slope
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ∑ σ, |prob (offHam A c g) σ * linHam B g σ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ, prob (offHam A c g) σ * M := Finset.sum_le_sum fun σ _ => by
      rw [abs_mul, abs_of_pos (prob_pos _ _)]
      exact mul_le_mul_of_nonneg_left (h σ) (prob_pos _ _).le
    _ = M := by rw [← Finset.sum_mul, prob_sum, one_mul]

private theorem log_deriv (g : ι → ℝ)
    (hd : ∀ σ i, HasDerivAt (fun t => a t σ i) (b x σ i) x) :
    HasDerivAt (fun t => logZ (a t) c g) (slope (a x) (b x) c g) x := by
  have hh (σ) : HasDerivAt (fun t => offHam (a t) c g σ) (linHam (b x) g σ) x :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hd σ i).mul_const (g i)).add_const (c σ)
  have hz : HasDerivAt (fun t => Z (offHam (a t) c g))
      (∑ σ, Real.exp (offHam (a x) c g σ) * linHam (b x) g σ) x :=
    HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => (hh σ).exp
  have he : slope (a x) (b x) c g =
      (∑ σ, Real.exp (offHam (a x) c g σ) * linHam (b x) g σ) / Z (offHam (a x) c g) := by
    simp only [slope, prob, Finset.sum_div, div_mul_eq_mul_div]
  rw [he]
  exact hz.log (Z_pos _).ne'

/-- Derivative along a coefficient path, in Gibbs form: `d/dt E log Z = E⟨∑_k ∂_t a(t,σ,k) g_k⟩`. -/
theorem energy_deriv_slope (hb : ∀ σ i, ContinuousAt (fun t => b t σ i) x)
    (hd : ∀ᶠ y in 𝓝 x, ∀ σ i, HasDerivAt (fun t => a t σ i) (b y σ i) y) :
    HasDerivAt (fun t => freeEnergy (a t) c) (∫ g, slope (a x) (b x) c g ∂stdGaussian ι) x := by
  obtain ⟨M, hM, hM'⟩ := envelope b hb
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => logZ (a t) c) (F' := fun t => slope (a t) (b t) c)
    (hd.and hM' : {y | _} ∈ 𝓝 x)
    (Eventually.of_forall fun t => (logZ_integrable (a t) c).aestronglyMeasurable)
    (logZ_integrable (a x) c) (slope_int (a x) (b x) c).aestronglyMeasurable
    ?_ hM ?_).2
  · exact ae_of_all _ fun g y hy => slope_bound c _ _ _ _ (hy.2 g)
  · exact ae_of_all _ fun g y hy => log_deriv a b c g hy.1

/-- Derivative along a coefficient path, in two-replica form (after Gaussian integration by
parts): `d/dt E log Z = E⟨∑_k ∂_t a(t,σ¹,k) (a(t,σ¹,k) - a(t,σ²,k))⟩`. -/
theorem energy_deriv (hb : ∀ σ i, ContinuousAt (fun t => b t σ i) x)
    (hd : ∀ᶠ y in 𝓝 x, ∀ σ i, HasDerivAt (fun t => a t σ i) (b y σ i) y) :
    HasDerivAt (fun t => freeEnergy (a t) c)
      (∫ g, pair (offHam (a x) c g) (covTest (a x) (b x)) ∂stdGaussian ι) x := by
  rw [← slope_eq]
  exact energy_deriv_slope a b c hb hd

end Calculus

end Gauss

open Gauss in
/-- **Differentiation of the expected log partition function with a deterministic offset.**
For a coefficient path `t ↦ a(t)` with derivative `b(t)` near `x` (`b` continuous at `x`) and a
fixed offset `c(σ)`, `t ↦ E log ∑_σ exp(∑_k a(t,σ,k) g_k + c(σ))` has derivative
`E⟨∑_k b(x,σ,k) g_k⟩` at `x` (Gibbs average for the Hamiltonian at `x`), and this equals the
two-replica form `E⟨∑_k b(x,σ¹,k) (a(x,σ¹,k) - a(x,σ²,k))⟩`. -/
theorem gauss_energy_deriv_offset {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι]
    (a b : ℝ → (S → Bool) → ι → ℝ) (c : (S → Bool) → ℝ) {x : ℝ}
    (hb : ∀ σ k, ContinuousAt (fun t => b t σ k) x)
    (hd : ∀ᶠ y in nhds x, ∀ σ k, HasDerivAt (fun t => a t σ k) (b y σ k) y) :
    HasDerivAt (fun t => ∫ g, Real.log (∑ σ, Real.exp (∑ k, a t σ k * g k + c σ))
        ∂stdGaussian ι)
      (∫ g, ∑ σ, prob (offHam (a x) c g) σ * ∑ k, b x σ k * g k ∂stdGaussian ι) x ∧
    ∫ g, ∑ σ, prob (offHam (a x) c g) σ * ∑ k, b x σ k * g k ∂stdGaussian ι =
      ∫ g, pair (offHam (a x) c g) (covTest (a x) (b x)) ∂stdGaussian ι := by
  exact ⟨energy_deriv_slope a b c hb hd, slope_eq (a x) (b x) c⟩

open Gauss in
/-- **Gaussian integration by parts with a deterministic offset.** For the Gibbs measure of
`H_g(σ) = ∑_k a(σ,k) g_k + c(σ)` and any observable `F`,
`E[g_k ⟨F⟩] = E[∂_{g_k} ⟨F⟩] = E⟨F(σ¹) (a(σ¹,k) - a(σ²,k))⟩`. -/
theorem gauss_ibp_offset {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
    (a : (S → Bool) → ι → ℝ) (c : (S → Bool) → ℝ) (F : (S → Bool) → ℝ) (k : ι) :
    ∫ g, g k * avg (offHam a c g) F ∂stdGaussian ι =
      ∫ g, pair (offHam a c g) (fun σ τ => F σ * (a σ k - a τ k)) ∂stdGaussian ι := by
  have hl (g : ι → ℝ) : g k * avg (offHam a c g) F =
      ∑ σ, F σ * (g k * prob (offHam a c g) σ) := by
    simp only [avg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hr (g : ι → ℝ) : pair (offHam a c g) (fun σ τ => F σ * (a σ k - a τ k)) =
      ∑ σ, F σ * dprob a c σ k g := by
    simp only [pair, dprob, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hl, hr]
  rw [integral_finsetSum _ fun σ _ => (coord_prob_int a c σ k).const_mul (F σ),
    integral_finsetSum _ fun σ _ => (dprob_int a c σ k).const_mul (F σ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul, integral_const_mul, coord_prob_eq]

end SpinGlassHighDim
