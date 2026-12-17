-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Model

/-!
# Elementary properties of the pressure

For the Gaussian Ising spin glass with variance matrix `K`:

* `h ↦ p_K(β,h)` is `1`-Lipschitz;
* at `β = 0` the pressure is `log (2 cosh h)`;
* global spin reversal gives `p_K(β,-h) = p_K(β,h)`;
* `0 ≤ p_K(β,βh)/β - e_K(h) ≤ (log 2)/β` for `β > 0`, with `e_K(h)` the mean maximum per site.

All four follow from pointwise (fixed disorder) bounds on `log Z`; the integral comparisons are
done on a probability measure through the fact that two measurable functions with bounded
difference are integrable together. No Gaussian integrability is needed.
-/

@[expose] public section

namespace SpinGlassHighDim

open MeasureTheory

/-! ## Integral comparison on a probability measure -/

/-- Two a.e.-strongly measurable functions whose difference is bounded are integrable together
on a finite measure. -/
theorem PressureBasics_integrable_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f f' : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf' : AEStronglyMeasurable f' μ) {c : ℝ} (hb : ∀ x, |f x - f' x| ≤ c) :
    Integrable f μ ↔ Integrable f' μ := by
  have hd : Integrable (fun x => f x - f' x) μ :=
    Integrable.mono' (integrable_const c) (hf.sub hf') (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb x)
  constructor
  · intro hi
    have h2 := hi.sub hd
    convert h2 using 1
    funext x
    simp
  · intro hi
    have h2 := hi.add hd
    convert h2 using 1
    funext x
    simp

/-- If `|f - f'| ≤ c` pointwise on a probability measure then `|∫ f - ∫ f'| ≤ c`
(with the convention that a non-integrable function has integral `0`). -/
theorem PressureBasics_integral_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f f' : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf' : AEStronglyMeasurable f' μ) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ x, |f x - f' x| ≤ c) :
    |∫ x, f x ∂μ - ∫ x, f' x ∂μ| ≤ c := by
  have key := PressureBasics_integrable_iff hf hf' hb
  by_cases hi : Integrable f μ
  · have hi' : Integrable f' μ := key.1 hi
    rw [← integral_sub hi hi']
    have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x - f' x) (C := c)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
    simpa [Real.norm_eq_abs] using h1
  · have hi' : ¬ Integrable f' μ := fun h => hi (key.2 h)
    rw [integral_undef hi, integral_undef hi']
    simpa using hc

/-- If `f' ≤ f ≤ f' + c` pointwise on a probability measure then
`∫ f' ≤ ∫ f ≤ ∫ f' + c`. -/
theorem PressureBasics_integral_sandwich {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f f' : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf' : AEStronglyMeasurable f' μ) {c : ℝ} (hc : 0 ≤ c) (h1 : ∀ x, f' x ≤ f x)
    (h2 : ∀ x, f x ≤ f' x + c) :
    ∫ x, f' x ∂μ ≤ ∫ x, f x ∂μ ∧ ∫ x, f x ∂μ ≤ ∫ x, f' x ∂μ + c := by
  have hb : ∀ x, |f x - f' x| ≤ c := fun x => by
    rw [abs_le]
    constructor <;> linarith [h1 x, h2 x]
  have key := PressureBasics_integrable_iff hf hf' hb
  by_cases hi : Integrable f' μ
  · have hfi : Integrable f μ := key.2 hi
    refine ⟨integral_mono hi hfi h1, ?_⟩
    calc ∫ x, f x ∂μ ≤ ∫ x, (f' x + c) ∂μ := integral_mono hfi (hi.add (integrable_const c)) h2
      _ = ∫ x, f' x ∂μ + c := by
        rw [integral_add hi (integrable_const c), integral_const]
        simp
  · have hfi : ¬ Integrable f μ := fun h => hi (key.1 h)
    rw [integral_undef hi, integral_undef hfi]
    simpa using hc

/-! ## Elementary facts about spins and the partition function -/

theorem PressureBasics_spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> simp [spin]

theorem PressureBasics_abs_spin (b : Bool) : |spin b| = 1 := by
  cases b <;> simp [spin]

/-- `|∑_i σ_i| ≤ n`. -/
theorem PressureBasics_abs_magnetization_le {n : ℕ} (σ : Fin n → Bool) :
    |magnetization σ| ≤ n := by
  unfold magnetization
  calc |∑ i, spin (σ i)| ≤ ∑ i, |spin (σ i)| := Finset.abs_sum_le_sum_abs _ _
    _ = n := by simp [PressureBasics_abs_spin]

theorem PressureBasics_partitionFn_pos {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (g : Pairs n → ℝ) : 0 < partitionFn K β h g :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem PressureBasics_ham_continuous {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → Bool) : Continuous fun g : Pairs n → ℝ => ham K g σ := by
  unfold ham
  fun_prop

theorem PressureBasics_partitionFn_continuous {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (β h : ℝ) : Continuous fun g : Pairs n → ℝ => partitionFn K β h g := by
  unfold partitionFn energy
  have := PressureBasics_ham_continuous K
  fun_prop

theorem PressureBasics_logZ_aesm {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) :
    AEStronglyMeasurable (fun g => Real.log (partitionFn K β h g)) (stdGaussian (Pairs n)) :=
  (PressureBasics_partitionFn_continuous K β h).measurable.log.aestronglyMeasurable

instance PressureBasics_isProb (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (stdGaussian ι) := by
  unfold stdGaussian
  infer_instance

/-! ## Lipschitz dependence on the field -/

/-- For fixed disorder, `log Z(h) ≤ log Z(h') + n |h - h'|`. -/
theorem PressureBasics_logZ_le {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h h' : ℝ)
    (g : Pairs n → ℝ) :
    Real.log (partitionFn K β h g) ≤ Real.log (partitionFn K β h' g) + n * |h - h'| := by
  have hterm : ∀ σ : Fin n → Bool, Real.exp (energy K β h g σ) ≤
      Real.exp (energy K β h' g σ) * Real.exp (n * |h - h'|) := by
    intro σ
    rw [← Real.exp_add, Real.exp_le_exp]
    unfold energy
    have hM := PressureBasics_abs_magnetization_le σ
    have h1 : (h - h') * magnetization σ ≤ |h - h'| * n :=
      calc (h - h') * magnetization σ ≤ |(h - h') * magnetization σ| := le_abs_self _
        _ = |h - h'| * |magnetization σ| := abs_mul _ _
        _ ≤ |h - h'| * n := mul_le_mul_of_nonneg_left hM (abs_nonneg _)
    nlinarith
  have hZ : partitionFn K β h g ≤ partitionFn K β h' g * Real.exp (n * |h - h'|) := by
    unfold partitionFn
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun σ _ => hterm σ
  calc Real.log (partitionFn K β h g)
      ≤ Real.log (partitionFn K β h' g * Real.exp (n * |h - h'|)) :=
        Real.log_le_log (PressureBasics_partitionFn_pos K β h g) hZ
    _ = Real.log (partitionFn K β h' g) + n * |h - h'| := by
        rw [Real.log_mul (PressureBasics_partitionFn_pos K β h' g).ne' (Real.exp_pos _).ne',
          Real.log_exp]

theorem PressureBasics_abs_logZ_sub_le {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h h' : ℝ)
    (g : Pairs n → ℝ) :
    |Real.log (partitionFn K β h g) - Real.log (partitionFn K β h' g)| ≤ n * |h - h'| := by
  rw [abs_le]
  have h1 := PressureBasics_logZ_le K β h h' g
  have h2 := PressureBasics_logZ_le K β h' h g
  rw [abs_sub_comm h' h] at h2
  constructor <;> linarith

/-- `|∂_h p_K| ≤ 1`, so `h ↦ p_K(β,h)` is `1`-Lipschitz. -/
theorem thm_2_1_field_lipschitz_proof {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    (β h h' : ℝ) :
    |pressure K β h - pressure K β h'| ≤ |h - h'| := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hI := PressureBasics_integral_sub_le (μ := stdGaussian (Pairs n))
    (PressureBasics_logZ_aesm K β h) (PressureBasics_logZ_aesm K β h')
    (mul_nonneg hnpos.le (abs_nonneg (h - h'))) (PressureBasics_abs_logZ_sub_le K β h h')
  unfold pressure
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
  calc (n : ℝ)⁻¹ * |∫ g, Real.log (partitionFn K β h g) ∂stdGaussian (Pairs n) -
        ∫ g, Real.log (partitionFn K β h' g) ∂stdGaussian (Pairs n)|
      ≤ (n : ℝ)⁻¹ * (n * |h - h'|) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hnpos.le)
    _ = |h - h'| := by field_simp

/-! ## Infinite temperature -/

/-- At `β = 0` the partition function is `(2 cosh h)^n`. -/
theorem PressureBasics_partitionFn_beta_zero {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (g : Pairs n → ℝ) : partitionFn K 0 h g = (2 * Real.cosh h) ^ n := by
  have hsum : ∑ b : Bool, Real.exp (h * spin b) = 2 * Real.cosh h := by
    rw [Real.cosh_eq]
    simp [spin]
    ring
  have hprod : ∀ σ : Fin n → Bool,
      Real.exp (energy K 0 h g σ) = ∏ i, Real.exp (h * spin (σ i)) := by
    intro σ
    unfold energy magnetization
    rw [zero_mul, zero_add, Finset.mul_sum, Real.exp_sum]
  unfold partitionFn
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => Real.exp (h * spin b)), hsum]
  simp

/-- At `β = 0` the pressure is `log (2 cosh h)`. -/
theorem thm_2_1_beta_zero_proof {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    pressure K 0 h = Real.log (2 * Real.cosh h) := by
  have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold pressure
  simp_rw [PressureBasics_partitionFn_beta_zero, Real.log_pow]
  rw [integral_const]
  simp only [probReal_univ, one_smul]
  field_simp

/-! ## Global spin reversal -/

/-- The global spin flip `σ ↦ -σ`. -/
def PressureBasics_flip {n : ℕ} : Equiv.Perm (Fin n → Bool) where
  toFun σ i := !σ i
  invFun σ i := !σ i
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

theorem PressureBasics_flip_apply {n : ℕ} (σ : Fin n → Bool) (i : Fin n) :
    PressureBasics_flip σ i = !σ i := rfl

theorem PressureBasics_ham_flip {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (g : Pairs n → ℝ)
    (σ : Fin n → Bool) : ham K g (PressureBasics_flip σ) = ham K g σ := by
  unfold ham
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [PressureBasics_flip_apply, PressureBasics_spin_not]
  ring

theorem PressureBasics_magnetization_flip {n : ℕ} (σ : Fin n → Bool) :
    magnetization (PressureBasics_flip σ) = -magnetization σ := by
  unfold magnetization
  simp [PressureBasics_flip_apply, PressureBasics_spin_not]

theorem PressureBasics_partitionFn_neg {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (g : Pairs n → ℝ) : partitionFn K β (-h) g = partitionFn K β h g := by
  unfold partitionFn
  refine Fintype.sum_equiv PressureBasics_flip _ _ fun σ => ?_
  unfold energy
  rw [PressureBasics_ham_flip, PressureBasics_magnetization_flip]
  ring_nf

/-- Global spin reversal: `p_K(β,-h) = p_K(β,h)`. -/
theorem thm_2_1_field_reversal_proof {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) :
    pressure K β (-h) = pressure K β h := by
  unfold pressure
  simp_rw [PressureBasics_partitionFn_neg]

/-! ## Comparison with the ground-state energy -/

/-- For fixed disorder and `β > 0`: `β max_σ E(σ) ≤ log Z ≤ β max_σ E(σ) + n log 2`, with
`E(σ) = H_K(σ) + h ∑_i σ_i` and `Z` taken at field `β h`. -/
theorem PressureBasics_logZ_ground {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) {β : ℝ}
    (hβ : 0 < β) (h : ℝ) (g : Pairs n → ℝ) :
    β * Finset.univ.sup' Finset.univ_nonempty
        (fun σ : Fin n → Bool => ham K g σ + h * magnetization σ) ≤
      Real.log (partitionFn K β (β * h) g) ∧
    Real.log (partitionFn K β (β * h) g) ≤
      β * Finset.univ.sup' Finset.univ_nonempty
        (fun σ : Fin n → Bool => ham K g σ + h * magnetization σ) + n * Real.log 2 := by
  set E : (Fin n → Bool) → ℝ := fun σ => ham K g σ + h * magnetization σ with hE
  set m := Finset.univ.sup' Finset.univ_nonempty E with hm
  have hen : ∀ σ, energy K β (β * h) g σ = β * E σ := fun σ => by
    simp only [energy, hE]
    ring
  have hZ : partitionFn K β (β * h) g = ∑ σ, Real.exp (β * E σ) := by
    unfold partitionFn
    simp_rw [hen]
  have hZpos := PressureBasics_partitionFn_pos K β (β * h) g
  obtain ⟨σ₀, -, hσ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty E
  have hmσ : m = E σ₀ := hσ₀
  constructor
  · rw [Real.le_log_iff_exp_le hZpos, hZ, hmσ]
    exact Finset.single_le_sum (f := fun σ => Real.exp (β * E σ))
      (fun σ _ => (Real.exp_pos _).le) (Finset.mem_univ σ₀)
  · have hle : ∑ σ, Real.exp (β * E σ) ≤ ∑ _σ : Fin n → Bool, Real.exp (β * m) :=
      Finset.sum_le_sum fun σ _ => by
        rw [Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' E (Finset.mem_univ σ)) hβ.le
    have hconst : ∑ _σ : Fin n → Bool, Real.exp (β * m) = 2 ^ n * Real.exp (β * m) := by
      simp
    rw [hZ]
    calc Real.log (∑ σ, Real.exp (β * E σ))
        ≤ Real.log (2 ^ n * Real.exp (β * m)) := by
          rw [← hconst]
          exact Real.log_le_log (hZ ▸ hZpos) hle
      _ = β * m + n * Real.log 2 := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
          ring

theorem PressureBasics_ground_aesm {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    AEStronglyMeasurable (fun g : Pairs n → ℝ => Finset.univ.sup' Finset.univ_nonempty
      (fun σ : Fin n → Bool => ham K g σ + h * magnetization σ)) (stdGaussian (Pairs n)) := by
  refine (Continuous.finset_sup'_apply Finset.univ_nonempty fun σ _ => ?_).aestronglyMeasurable
  have := PressureBasics_ham_continuous K σ
  fun_prop

/-- `0 ≤ p_K(β,βh)/β - e_K(h) ≤ (log 2)/β` for `β > 0`, with `e_K(h)` the mean maximum per
site. -/
theorem thm_2_1_ground_state_proof {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    0 ≤ pressure K β (β * h) / β - groundEnergy K h ∧
      pressure K β (β * h) / β - groundEnergy K h ≤ Real.log 2 / β := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 ≤ n * Real.log 2 / β :=
    div_nonneg (mul_nonneg hnpos.le (Real.log_nonneg one_le_two)) hβ.le
  have hS := PressureBasics_integral_sandwich (μ := stdGaussian (Pairs n))
    ((PressureBasics_partitionFn_continuous K β (β * h)).measurable.log.div_const
      β).aestronglyMeasurable (PressureBasics_ground_aesm K h) hc
    (fun g => by
      rw [le_div_iff₀ hβ, mul_comm]
      exact (PressureBasics_logZ_ground K hβ h g).1)
    (fun g => by
      rw [div_le_iff₀ hβ]
      have := (PressureBasics_logZ_ground K hβ h g).2
      have hβne : β ≠ 0 := hβ.ne'
      field_simp
      linarith)
  rw [integral_div] at hS
  set A := ∫ g, Real.log (partitionFn K β (β * h) g) ∂stdGaussian (Pairs n) with hA
  set B := ∫ g, Finset.univ.sup' Finset.univ_nonempty
    (fun σ : Fin n → Bool => ham K g σ + h * magnetization σ) ∂stdGaussian (Pairs n) with hB
  have hdiff : pressure K β (β * h) / β - groundEnergy K h = (n : ℝ)⁻¹ * (A / β - B) := by
    simp only [pressure, groundEnergy, ← hA, ← hB]
    ring
  rw [hdiff]
  obtain ⟨hS1, hS2⟩ := hS
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hnpos.le) (by linarith)
  · calc (n : ℝ)⁻¹ * (A / β - B) ≤ (n : ℝ)⁻¹ * (n * Real.log 2 / β) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hnpos.le)
      _ = Real.log 2 / β := by field_simp

end SpinGlassHighDim
