-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.InputsWitness
public import SpinGlassHighDim.Proofs.PressureBasics
public import SpinGlassHighDim.Proofs.PressureTransfer
public import SpinGlassHighDim.Proofs.GaussPressure
public import SpinGlassHighDim.Proofs.Rounding
public import SpinGlassHighDim.Proofs.CoveringNet
public import SpinGlassHighDim.Proofs.RootedTrees
public import SpinGlassHighDim.Proofs.GaussianMoments
public import SpinGlassHighDim.Proofs.TapTransfer
public import SpinGlassHighDim.Proofs.UniformTests
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Assembly of Theorem 2.1 (= Theorem 1.1), SK limit existence, `ProfilePressure`, and ground-state limit

Combining Lemmas A.1–A.4 (`RootedTrees`, `TapTransfer`, `CoveringNet`, `UniformTests`) with
the cited published results of Aronow and Lopatto (`EAPublishedInputs`) and the existing
Section 2 results (`lemma_2_2_proof`, `sec_2_comparison_proof`, `thm_2_1_beta_zero_proof`,
`thm_2_1_field_reversal_proof`, `thm_2_1_field_lipschitz_proof`, `thm_2_1_beta_deriv_proof`,
`thm_2_1_beta_deriv_bounds_proof`, `thm_2_1_ground_state_proof`), this file proves:
* `thm_2_1_regular_proof : EAPublishedInputs → RegularParisiPressure`
* `thm_2_1_uniform_proof : EAPublishedInputs → UniformParisiPressure`
* `thm_2_1_sk_limit_proof`: existence of the SK pressure limit `p_{SK,n+1}(β,h) → parisiSK β h`
  for all `β ≥ 0, h ∈ ℝ`
* `thm_2_1_profile_pressure_proof : EAPublishedInputs → ProfilePressure`
* `profilePressure_iff_uniformParisiPressure : ProfilePressure ↔ UniformParisiPressure`
* `thm_2_1_ground_state_limit_proof`: existence of `groundEnergySK h` and uniform convergence
  `e_K(h) → e_SK(h)` on compact intervals of `h` as `max K → 0`.
-/

@[expose] public section

namespace SpinGlassHighDim

open MeasureTheory ProbabilityTheory Filter Topology BigOperators

/-! ## Weak convergence on `[-1, 1]` from Wasserstein-1 closeness -/

/-- Any polynomial `p : ℝ[X]` is Lipschitz on `[-1, 1]` (hence its clipped extension
`x ↦ p.eval (clipInterval (-1) 1 x)` is globally Lipschitz on `ℝ`). -/
theorem polynomial_clip_lipschitz (p : Polynomial ℝ) :
    ∃ L : ℝ, 0 < L ∧
      LipschitzWith L.toNNReal (fun x : ℝ => p.eval (clipInterval (-1) 1 x)) := by
  have hcont : Continuous (fun x : ℝ => |p.derivative.eval x|) :=
    (p.derivative.continuous).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image hcont.continuousOn
  refine ⟨max M 0 + 1, by positivity, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  set cx := clipInterval (-1) 1 x
  set cy := clipInterval (-1) 1 y
  have hcx : cx ∈ Set.Icc (-1 : ℝ) 1 := clipInterval_mem (by norm_num)
  have hcy : cy ∈ Set.Icc (-1 : ℝ) 1 := clipInterval_mem (by norm_num)
  have hmvt : |p.eval cx - p.eval cy| ≤ (max M 0 + 1) * |cx - cy| := by
    have hderiv : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivWithinAt (fun s => p.eval s) (p.derivative.eval t) (Set.Icc (-1 : ℝ) 1) t :=
      fun t _ => (p.hasDerivAt t).hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖p.derivative.eval t‖ ≤ max M 0 + 1 := by
      intro t ht
      have h1 : |p.derivative.eval t| ≤ M := hM ⟨t, ht, rfl⟩
      rw [Real.norm_eq_abs]; linarith [le_max_left M 0]
    have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound hcy hcx
    simpa [Real.norm_eq_abs] using h
  have hclip := abs_clipInterval_sub_le (-1) 1 x y
  exact hmvt.trans (mul_le_mul_of_nonneg_left hclip (by positivity))

/-- Wasserstein-1 convergence (`sup_{Lip 1} |∫ f dμ_k - ∫ f dμ| → 0`) on `[-1, 1]` implies
convergence of integrals of all continuous functions `f : ℝ → ℝ`. -/
theorem tendsto_integral_continuous_of_w1
    (μSeq : ℕ → Measure ℝ) (μ : Measure ℝ)
    [∀ k, IsProbabilityMeasure (μSeq k)] [IsProbabilityMeasure μ]
    (hsuppSeq : ∀ k, μSeq k (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hsupp : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hW1 : ∀ k : ℕ, ∀ f : ℝ → ℝ, LipschitzWith 1 f →
      |∫ x, f x ∂(μSeq k) - ∫ x, f x ∂μ| ≤ ((k + 1 : ℕ) : ℝ)⁻¹)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun k => ∫ x, f x ∂(μSeq k)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Weierstrass approximation of `f` on `[-1, 1]` by a polynomial `p` within `ε / 3`
  let fC : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun x => f x.1, hf.comp continuous_subtype_val⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap (-1 : ℝ) 1 fC (ε / 3) (by positivity)
  obtain ⟨L, hLpos, hLip⟩ := polynomial_clip_lipschitz p
  let g : ℝ → ℝ := fun x => p.eval (clipInterval (-1) 1 x)
  have hg_close : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x - g x| < ε / 3 := by
    intro x hx
    have h1 := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - fC) ⟨x, hx⟩
    have h2 : ‖p.eval x - f x‖ < ε / 3 := lt_of_le_of_lt h1 hp
    rw [Real.norm_eq_abs, abs_sub_comm] at h2
    simpa [g, clipInterval_of_mem hx] using h2
  have hlip1 : LipschitzWith 1 (fun x : ℝ => L⁻¹ * g x) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hLpos)]
    have h1 := lipschitzWith_iff_dist_le_mul.mp hLip x y
    rw [Real.coe_toNNReal _ hLpos.le, Real.dist_eq, Real.dist_eq] at h1
    rw [inv_mul_le_iff₀ hLpos]; exact h1
  have hW1_g : ∀ k : ℕ, |∫ x, g x ∂(μSeq k) - ∫ x, g x ∂μ| ≤ L / ((k + 1 : ℕ) : ℝ) := by
    intro k
    have h1 := hW1 k (fun x => L⁻¹ * g x) hlip1
    rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hLpos)] at h1
    have := mul_le_mul_of_nonneg_left h1 hLpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul, ← div_eq_mul_inv] at this
    exact this
  -- On any probability measure supported on `[-1, 1]`, `|∫ f - ∫ g| ≤ ε / 3`
  have hfg_int : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0 →
      |∫ x, f x ∂ν - ∫ x, g x ∂ν| ≤ ε / 3 := by
    intro ν _ hν
    have hae : ∀ᵐ x ∂ν, x ∈ Set.Icc (-1 : ℝ) 1 := by
      rwa [ae_iff]
    have hfc : Continuous (fun x : ℝ => f (clipInterval (-1) 1 x)) :=
      hf.comp (continuous_const.max (continuous_const.min continuous_id))
    obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image hf.abs.continuousOn
    have hint_fc : Integrable (fun x => f (clipInterval (-1) 1 x)) ν :=
      Integrable.of_bound hfc.aestronglyMeasurable (max Mf 0) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        have h1 : |f (clipInterval (-1) 1 x)| ≤ Mf := hMf ⟨_, clipInterval_mem (by norm_num), rfl⟩
        linarith [le_max_left Mf 0])
    have hint_f : Integrable f ν := hint_fc.congr (by
      filter_upwards [hae] with x hx; rw [clipInterval_of_mem hx])
    obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image
      p.continuous.abs.continuousOn
    have hint_g : Integrable g ν :=
      Integrable.of_bound hLip.continuous.aestronglyMeasurable (max Mg 0) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        have h1 : |g x| ≤ Mg := hMg ⟨_, clipInterval_mem (by norm_num), rfl⟩
        linarith [le_max_left Mg 0])
    rw [← integral_sub hint_f hint_g]
    calc |∫ x, (f x - g x) ∂ν| ≤ ∫ x, |f x - g x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _x, (ε / 3) ∂ν := by
          refine integral_mono_ae (hint_f.sub hint_g).abs (integrable_const _) ?_
          filter_upwards [hae] with x hx
          exact (hg_close x hx).le
      _ = ε / 3 := by rw [integral_const, probReal_univ, one_smul]
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (3 * L / ε)
  refine ⟨K₀, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have h1 := hfg_int (μSeq k) (hsuppSeq k)
  have h2 := hfg_int μ hsupp
  have h3 := hW1_g k
  have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hLk : L / ((k + 1 : ℕ) : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hkpos]
    have hK' : 3 * L < (K₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hK₀
    have hk_ge : (K₀ : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K₀ < k + 1)
    nlinarith
  have htri1 := abs_sub_le (∫ x, f x ∂(μSeq k)) (∫ x, g x ∂(μSeq k)) (∫ x, f x ∂μ)
  have htri2 := abs_sub_le (∫ x, g x ∂(μSeq k)) (∫ x, g x ∂μ) (∫ x, f x ∂μ)
  rw [abs_sub_comm (∫ x, g x ∂μ) (∫ x, f x ∂μ)] at htri2
  linarith

/-! ## Pointwise regular-graph convergence for `β > 0, h > 0` -/

/-- Pointwise regular-graph convergence at any `β > 0, h > 0`, uniform over all simple
`D`-regular graphs as `D → ∞`. -/
theorem regular_pointwise_pos {P : ℝ → ℝ → ℝ}
    (hEA : EAPublishedInputsGen (@pressure) P (@tapEnergy) (@plantedKL) psiScalar)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ,
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ n → D₀ ≤ D → G.IsRegularOfDegree D →
        |pressure (walkMatrix G D) β h - P β h| ≤ ε := by
  intro ε hε
  -- Upper bound directly from `[EA, Prop 4.1]`
  obtain ⟨D_ub, hD_ub⟩ := hEA.prop_4_1 β h hβ.le ε hε
  -- Lower bound by contradiction along a bad sequence `(n_j, D_j, G_j)` with `D_j → ∞`
  suffices hLB : ∃ D_lb : ℕ, ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      1 ≤ n → D_lb ≤ D → G.IsRegularOfDegree D →
      P β h - ε ≤ pressure (walkMatrix G D) β h by
    obtain ⟨D_lb, hD_lb⟩ := hLB
    refine ⟨max D_ub D_lb, fun D n G _ hn hD hreg => ?_⟩
    rw [abs_le]
    exact ⟨by linarith [hD_lb D n G hn (le_of_max_le_right hD) hreg],
      by linarith [hD_ub D n G hn (le_of_max_le_left hD) hreg]⟩
  by_contra hbad
  push Not at hbad
  have hex : ∀ j : ℕ, ∃ (D n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      1 ≤ n ∧ j + 1 ≤ D ∧ G.IsRegularOfDegree D ∧ pressure (walkMatrix G D) β h < P β h - ε := by
    intro j
    obtain ⟨D, n, G, inst, hn, hD, hreg, hlt⟩ := hbad (j + 1)
    exact ⟨D, n, G, inst, hn, hD, hreg, hlt⟩
  choose D n G inst hn hD hreg hlt using hex
  have hD_top : Tendsto D atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun j hj => by have := hD j; omega⟩
  -- Pick `R, θ, A` with `ε_k ≤ ε / 4` and `sup_{[0,1]} Γ_{μ_k} ≤ 2 δ_0` where `4 β √δ_0 ≤ ε / 4`
  obtain ⟨μPlus, hμPlus_prob, hμPlus_supp, hCor76, hProp52⟩ := hEA.prop_5_2_cor_7_6 β h hβ hh
  have hex_seq : ∀ k : ℕ, ∃ (R : PolyRecursion) (θ : (Fin R.K → ℝ) → ℝ)
      (A : Matrix (Fin R.K) (Fin R.K) ℝ),
      Continuous θ ∧ (∀ x, θ x ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ Q : MvPolynomial (Fin R.K) ℝ,
        Tendsto (fun d : ℕ =>
          ∫ g, MvPolynomial.eval
              (R.eval (hypercubeGraph d) d g ⟨0, pow_pos (by norm_num) d⟩) Q
            ∂(stdGaussian (Pairs (2 ^ d))))
          atTop (𝓝 (∫ z, MvPolynomial.eval (A.mulVec z) Q ∂(stdGaussian (Fin R.K))))) ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ d : ℕ in atTop,
        P β h - ((k + 1 : ℕ) : ℝ)⁻¹ - η ≤
          ((2 ^ d : ℕ) : ℝ)⁻¹ * ∫ g, tapEnergy (hypercubeGraph d) d β h g
            (fun i => θ (R.eval (hypercubeGraph d) d g i)) ∂(stdGaussian (Pairs (2 ^ d)))) ∧
      (∀ f : ℝ → ℝ, LipschitzWith 1 f →
        |∫ z, f (θ (A.mulVec z)) ∂(stdGaussian (Fin R.K)) - ∫ x, f x ∂μPlus| ≤
          ((k + 1 : ℕ) : ℝ)⁻¹) := fun k => hProp52 ((k + 1 : ℕ) : ℝ)⁻¹ (by positivity)
  choose Rseq θseq Aseq hθcont hθrange hSE hTapQ hW1 using hex_seq
  let μSeq : ℕ → Measure ℝ := fun k =>
    (stdGaussian (Fin (Rseq k).K)).map (fun z => θseq k ((Aseq k).mulVec z))
  have hmeas_map : ∀ k, Measurable (fun z : Fin (Rseq k).K → ℝ => θseq k ((Aseq k).mulVec z)) := by
    intro k
    exact ((hθcont k).comp (continuous_mulVec (Aseq k))).measurable
  have hμSeq_prob : ∀ k, IsProbabilityMeasure (μSeq k) := fun k =>
    ⟨by rw [Measure.map_apply (hmeas_map k) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμSeq_supp : ∀ k, μSeq k (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    intro k
    unfold μSeq
    rw [Measure.map_apply (hmeas_map k) isClosed_Icc.isOpen_compl.measurableSet]
    have hemp : (fun z : Fin (Rseq k).K → ℝ => θseq k ((Aseq k).mulVec z)) ⁻¹'
        (Set.Icc (-1 : ℝ) 1)ᶜ = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact ⟨(hθrange k _).1.le, (hθrange k _).2.le⟩
    rw [hemp, measure_empty]
  have hμSeq_W1 : ∀ k : ℕ, ∀ f : ℝ → ℝ, LipschitzWith 1 f →
      |∫ x, f x ∂(μSeq k) - ∫ x, f x ∂μPlus| ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
    intro k f hf
    unfold μSeq
    rw [integral_map (hmeas_map k).aemeasurable hf.continuous.aestronglyMeasurable]
    exact hW1 k f hf
  have hweak : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun k => ∫ x, f x ∂(μSeq k)) atTop (𝓝 (∫ x, f x ∂μPlus)) :=
    tendsto_integral_continuous_of_w1 μSeq μPlus hμSeq_supp hμPlus_supp hμSeq_W1
  -- Pick `k` large enough via Corollary 7.6
  set δ0 : ℝ := (ε / (16 * β + 1)) ^ 2 with hδ0_def
  have hδ0_pos : 0 < δ0 := by positivity
  have h4β : 4 * β * Real.sqrt δ0 ≤ ε / 4 := by
    rw [hδ0_def, Real.sqrt_sq (by positivity)]
    have hne : 16 * β + 1 ≠ 0 := by positivity
    rw [show 4 * β * (ε / (16 * β + 1)) = (4 * β / (16 * β + 1)) * ε by ring]
    have hfrac : 4 * β / (16 * β + 1) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hev_k2 : ∀ᶠ k : ℕ in atTop, ((k + 1 : ℕ) : ℝ)⁻¹ ≤ ε / 4 :=
    eventually_atTop.mpr ⟨⌈4 / ε⌉₊, fun k hk => by
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have h1 : 4 / ε < ((k + 1 : ℕ) : ℝ) := by
        have hceil := Nat.le_ceil (4 / ε)
        have h2 : (⌈4 / ε⌉₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast; linarith
      rw [inv_le_iff_one_le_mul₀' hkpos]
      have h3 : 4 < ((k + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      linarith⟩
  have hev_k := (hCor76 μSeq hμSeq_prob hμSeq_supp hweak (2 * δ0) (by positivity)).and hev_k2
  obtain ⟨k, hΓk, hεk⟩ := hev_k.exists
  -- Now apply Lemma A.4 to verify `[EA, (7.13)]` for `m j g i = θseq k (Rseq k).eval (G j) (D j) g i`
  have h713 : ∀ a : ℝ, 0 < a →
      Tendsto (fun j =>
        ∫ g, sSup {v : ℝ | ∃ y : Fin (n j) → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
          v = |(n j : ℝ)⁻¹ * ∑ i : Fin (n j),
            (psiScalar (θseq k ((Rseq k).eval (G j) (D j) g i))
                (a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l) -
             psiMeasure psiScalar (μSeq k)
                (a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l))|}
          ∂(stdGaussian (Pairs (n j))))
        atTop (𝓝 0) := by
    intro a ha
    rw [Metric.tendsto_atTop]
    intro η hη
    have hψ_cont : ContinuousOn (fun p : ℝ × ℝ => psiScalar p.1 p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a (a + 2 * β ^ 2 * 1)) :=
      hEA.lem_7_2.2.1.mono (Set.prod_mono Set.Subset.rfl fun r hr => le_trans ha.le hr.1)
    have hψ_lip : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ r₁ ∈ Set.Icc a (a + 2 * β ^ 2 * 1),
        ∀ r₂ ∈ Set.Icc a (a + 2 * β ^ 2 * 1),
        |psiScalar s r₁ - psiScalar s r₂| ≤ (1 / 2 : ℝ) * |r₁ - r₂| :=
      fun s hs r₁ hr₁ r₂ hr₂ => hEA.lem_7_2.2.2 s hs r₁ r₂ (le_trans ha.le hr₁.1) (le_trans ha.le hr₂.1)
    obtain ⟨D_u, hD_u⟩ := lemma_A_4_proof (Rseq k) (θseq k) (Aseq k) (hθcont k) (hθrange k)
      (hSE k) psiScalar ha.le (by positivity) zero_le_one (by norm_num) hψ_cont hψ_lip
      (η / 2) (half_pos hη)
    obtain ⟨J, hJ⟩ := (tendsto_atTop_atTop.mp hD_top) D_u
    refine ⟨J, fun j hj => ?_⟩
    have hpsiM_eq : ∀ r : ℝ, a ≤ r →
        psiMeasure psiScalar (μSeq k) r =
          ∫ z, psiScalar (θseq k ((Aseq k).mulVec z)) r ∂(stdGaussian (Fin (Rseq k).K)) := by
      intro r hr
      unfold psiMeasure μSeq
      have hcont_r : ContinuousOn (fun s : ℝ => psiScalar s r) (Set.Icc (-1 : ℝ) 1) :=
        hEA.lem_7_2.2.1.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨hs, le_trans ha.le hr⟩
      have hcont_comp : Continuous (fun z : Fin (Rseq k).K → ℝ => psiScalar (θseq k ((Aseq k).mulVec z)) r) := by
        exact hcont_r.comp_continuous ((hθcont k).comp (continuous_mulVec (Aseq k)))
          fun z => ⟨(hθrange k _).1.le, (hθrange k _).2.le⟩
      have haesm : AEStronglyMeasurable (fun s : ℝ => psiScalar s r)
          ((stdGaussian (Fin (Rseq k).K)).map (fun z => θseq k ((Aseq k).mulVec z))) := by
        have h1 : AEStronglyMeasurable (fun s : ℝ => psiScalar (clipInterval (-1) 1 s) r)
            ((stdGaussian (Fin (Rseq k).K)).map (fun z => θseq k ((Aseq k).mulVec z))) :=
          (hcont_r.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
            fun _ => clipInterval_mem (by norm_num)).aestronglyMeasurable
        refine h1.congr ?_
        have hae : ∀ᵐ s ∂((stdGaussian (Fin (Rseq k).K)).map (fun z => θseq k ((Aseq k).mulVec z))),
            s ∈ Set.Icc (-1 : ℝ) 1 := by
          rw [ae_iff]; exact hμSeq_supp k
        filter_upwards [hae] with s hs
        rw [clipInterval_of_mem hs]
      exact integral_map (hmeas_map k).aemeasurable haesm
    have hfun_eq : ∀ g : Pairs (n j) → ℝ,
        sSup {v : ℝ | ∃ y : Fin (n j) → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
          v = |(n j : ℝ)⁻¹ * ∑ i : Fin (n j),
            (psiScalar (θseq k ((Rseq k).eval (G j) (D j) g i))
                (a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l) -
             psiMeasure psiScalar (μSeq k)
                (a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l))|} =
        sSup {v : ℝ | ∃ y : Fin (n j) → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
          v = |functionalA (Rseq k) (θseq k) (Aseq k) psiScalar (G j) (D j)
            (fun i => a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l) g|} := by
      intro g
      congr 1; ext v
      constructor <;> rintro ⟨y, hy, rfl⟩ <;> refine ⟨y, hy, ?_⟩
      · unfold functionalA
        congr 2; refine Finset.sum_congr rfl fun i _ => ?_
        have hr_ge : a ≤ a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l := by
          have hB := PressureTransfer_walk_isStochSymm (G j) (hreg j) (by have := hD j; omega)
          have hnn : 0 ≤ ∑ l, walkMatrix (G j) (D j) i l * y l :=
            Finset.sum_nonneg fun l _ => mul_nonneg (hB.2.1 i l) (hy l).1
          nlinarith
        rw [hpsiM_eq _ hr_ge]
      · unfold functionalA
        congr 2; refine Finset.sum_congr rfl fun i _ => ?_
        have hr_ge : a ≤ a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l := by
          have hB := PressureTransfer_walk_isStochSymm (G j) (hreg j) (by have := hD j; omega)
          have hnn : 0 ≤ ∑ l, walkMatrix (G j) (D j) i l * y l :=
            Finset.sum_nonneg fun l _ => mul_nonneg (hB.2.1 i l) (hy l).1
          nlinarith
        rw [hpsiM_eq _ hr_ge]
    simp_rw [hfun_eq]
    have hbd := hD_u (D j) (n j) (G j) (hJ j hj) (hn j) (hreg j)
    have hnn : 0 ≤ ∫ g, sSup {v : ℝ | ∃ y : Fin (n j) → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
        v = |functionalA (Rseq k) (θseq k) (Aseq k) psiScalar (G j) (D j)
          (fun i => a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l) g|}
        ∂(stdGaussian (Pairs (n j))) := by
      refine integral_nonneg fun g => ?_
      have hne : {v : ℝ | ∃ y : Fin (n j) → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
          v = |functionalA (Rseq k) (θseq k) (Aseq k) psiScalar (G j) (D j)
            (fun i => a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l) g|}.Nonempty :=
        ⟨_, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
      have hcomp := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := a) (b := a + 2 * β ^ 2 * 1))
      obtain ⟨M₀, hM₀⟩ := (hcomp.image_of_continuousOn hψ_cont.norm).bddAbove
      have hbdd : BddAbove {v : ℝ | ∃ y : Fin (n j) → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
          v = |functionalA (Rseq k) (θseq k) (Aseq k) psiScalar (G j) (D j)
            (fun i => a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l) g|} := by
        refine ⟨2 * (max M₀ 0 + 1), ?_⟩
        rintro v ⟨y, hy, rfl⟩
        have hB := PressureTransfer_walk_isStochSymm (G j) (hreg j) (by have := hD j; omega)
        have hnpos : (0 : ℝ) < n j := by exact_mod_cast (hn j)
        unfold functionalA
        rw [abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
        have hpt : ∀ i : Fin (n j),
            |psiScalar (θseq k ((Rseq k).eval (G j) (D j) g i))
                (a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l) -
             ∫ z, psiScalar (θseq k ((Aseq k).mulVec z))
                (a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l)
                ∂(stdGaussian (Fin (Rseq k).K))| ≤ 2 * (max M₀ 0 + 1) := by
          intro i
          have hBy0 : 0 ≤ ∑ l, walkMatrix (G j) (D j) i l * y l :=
            Finset.sum_nonneg fun l _ => mul_nonneg (hB.2.1 i l) (hy l).1
          have hBy1 : ∑ l, walkMatrix (G j) (D j) i l * y l ≤ 1 := by
            calc _ ≤ ∑ l, walkMatrix (G j) (D j) i l * 1 :=
                  Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hy l).2 (hB.2.1 i l)
              _ = 1 := by simp [hB.2.2 i]
          have hrmem : a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l ∈
              Set.Icc a (a + 2 * β ^ 2 * 1) := ⟨by nlinarith, by nlinarith⟩
          have hM_bd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ r ∈ Set.Icc a (a + 2 * β ^ 2 * 1),
              |psiScalar s r| ≤ max M₀ 0 + 1 := by
            intro s hs r hr
            have h := hM₀ ⟨(s, r), ⟨hs, hr⟩, rfl⟩
            simp only [Real.norm_eq_abs] at h
            linarith [le_max_left M₀ 0]
          have h1 : |psiScalar (θseq k ((Rseq k).eval (G j) (D j) g i))
              (a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l)| ≤ max M₀ 0 + 1 :=
            hM_bd _ ⟨(hθrange k _).1.le, (hθrange k _).2.le⟩ _ hrmem
          have hmul : Continuous (fun z : Fin (Rseq k).K → ℝ => (Aseq k).mulVec z) :=
            continuous_mulVec (Aseq k)
          have hintA : Integrable (fun z => psiScalar (θseq k ((Aseq k).mulVec z))
              (a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l))
              (stdGaussian (Fin (Rseq k).K)) :=
            Integrable.of_bound (hψ_cont.comp_continuous (((hθcont k).comp hmul).prodMk continuous_const)
              fun z => ⟨⟨(hθrange k _).1.le, (hθrange k _).2.le⟩, hrmem⟩).aestronglyMeasurable
              (max M₀ 0 + 1) (ae_of_all _ fun z => by
                rw [Real.norm_eq_abs]
                exact hM_bd _ ⟨(hθrange k _).1.le, (hθrange k _).2.le⟩ _ hrmem)
          have h2 : |∫ z, psiScalar (θseq k ((Aseq k).mulVec z))
              (a + 2 * β ^ 2 * ∑ l, walkMatrix (G j) (D j) i l * y l)
              ∂(stdGaussian (Fin (Rseq k).K))| ≤ max M₀ 0 + 1 := by
            calc _ ≤ ∫ z, |psiScalar (θseq k ((Aseq k).mulVec z)) _| ∂(stdGaussian (Fin (Rseq k).K)) :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _z, (max M₀ 0 + 1) ∂(stdGaussian (Fin (Rseq k).K)) :=
                  integral_mono hintA.abs (integrable_const _) fun z =>
                    hM_bd _ ⟨(hθrange k _).1.le, (hθrange k _).2.le⟩ _ hrmem
              _ = max M₀ 0 + 1 := by rw [integral_const, probReal_univ, one_smul]
          calc _ ≤ |psiScalar _ _| + |∫ z, psiScalar _ _ ∂_| := abs_sub _ _
            _ ≤ (max M₀ 0 + 1) + (max M₀ 0 + 1) := add_le_add h1 h2
            _ = 2 * (max M₀ 0 + 1) := by ring
        calc (n j : ℝ)⁻¹ * |∑ i : Fin (n j), _|
            ≤ (n j : ℝ)⁻¹ * ∑ i : Fin (n j), (2 * (max M₀ 0 + 1)) :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ => hpt i)) (by positivity)
          _ = 2 * (max M₀ 0 + 1) := by simp; field_simp
      obtain ⟨v₀, hv₀⟩ := hne
      have hv0 : 0 ≤ v₀ := by rcases hv₀ with ⟨_, _, rfl⟩; exact abs_nonneg _
      exact hv0.trans (le_csSup hbdd hv₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  -- Apply `[EA, Theorem 7.5(b)]` to bound `n_j⁻¹ E[plantedKL] ≤ δ0 + η`
  have hKL_bd : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
      (n j : ℝ)⁻¹ * ∫ g, plantedKL (G j) (D j) β (fun i => θseq k ((Rseq k).eval (G j) (D j) g i))
        ∂(stdGaussian (Pairs (n j))) ≤ δ0 + η := by
    intro η hη
    have hm_meas : ∀ j, Measurable (fun g : Pairs (n j) → ℝ =>
        fun i : Fin (n j) => θseq k ((Rseq k).eval (G j) (D j) g i)) := fun j =>
      measurable_pi_iff.mpr fun i => ((hθcont k).comp ((Rseq k).continuous_eval (G j) (D j) i)).measurable
    have h75 := hEA.thm_7_5_b β hβ.le n D G hn hreg hD_top
      (fun j g i => θseq k ((Rseq k).eval (G j) (D j) g i)) hm_meas
      (fun j g i => ⟨(hθrange k _).1.le, (hθrange k _).2.le⟩)
      (μSeq k) (hμSeq_prob k) (hμSeq_supp k) h713 (2 * δ0) hΓk η hη
    filter_upwards [h75] with j hj
    linarith
  -- Apply Lemma A.2 to bound `n_j⁻¹ E[tapEnergy] ≥ P β h - ε_k - η`
  have hTAP_bd : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
      (P β h - ((k + 1 : ℕ) : ℝ)⁻¹) - η ≤ (n j : ℝ)⁻¹ *
        ∫ g, tapEnergy (G j) (D j) β h g (fun i => θseq k ((Rseq k).eval (G j) (D j) g i))
          ∂(stdGaussian (Pairs (n j))) := by
    intro η hη
    obtain ⟨D_tap, hD_tap⟩ := lemma_A_2_proof (Rseq k) (θseq k) (Aseq k) (hθcont k) (hθrange k)
      (hSE k) (hTapQ k) η hη
    filter_upwards [eventually_atTop.mpr ((tendsto_atTop_atTop.mp hD_top) D_tap)] with j hj
    exact hD_tap (D j) (n j) (G j) hj (hn j) (hreg j)
  -- Apply `[EA, Theorem 6.2]` to get `pressure ≥ P β h - ε_k - 4 β √δ0 - ε / 4 ≥ P β h - ε`, contradicting `hlt`!
  have h62 := hEA.thm_6_2 β h δ0 hβ.le hδ0_pos.le (Rseq k) (θseq k) (hθcont k) (hθrange k)
    n D G hn hreg hD_top hKL_bd (P β h - ((k + 1 : ℕ) : ℝ)⁻¹) hTAP_bd (ε / 4) (by positivity)
  obtain ⟨j, hj⟩ := h62.exists
  have hlt_j := hlt j
  linarith

/-! ## Extension to all `β ≥ 0, h ∈ ℝ`, compact sets, SK limit, `ProfilePressure`, and ground state -/

/-- Complete graph `K_{D+1}` on `Fin (D + 1)` is simple and `D`-regular. -/
theorem completeGraph_isRegular (D : ℕ) :
    (⊤ : SimpleGraph (Fin (D + 1))).IsRegularOfDegree D := by
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : (⊤ : SimpleGraph (Fin (D + 1))).neighborFinset x = Finset.univ.erase x := by
    ext y; simp [ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  simp

/-- Temperature Lipschitz bound on finite-size pressures: for `0 ≤ β₁, β₂ ≤ M`,
`|p_K(β₁, h) - p_K(β₂, h)| ≤ (M / 2) * |β₁ - β₂|`. -/
theorem pressure_beta_lipschitz {n : ℕ} (hn : 0 < n) (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : IsStochSymm K) {M β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁M : β₁ ≤ M)
    (hβ₂0 : 0 ≤ β₂) (hβ₂M : β₂ ≤ M) (h : ℝ) :
    |pressure K β₁ h - pressure K β₂ h| ≤ (M / 2) * |β₁ - β₂| := by
  have hderiv : ∀ b ∈ Set.Icc (0 : ℝ) M,
      HasDerivWithinAt (fun x => pressure K x h)
        (b / n * ∑ p : Pairs n, K p.1.1 p.1.2 *
          (1 - ∫ g, gibbs K b h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n))))
        (Set.Icc (0 : ℝ) M) b := fun b _ =>
    (thm_2_1_beta_deriv_proof hn K hK b h).hasDerivWithinAt
  have hbd : ∀ b ∈ Set.Icc (0 : ℝ) M,
      ‖b / n * ∑ p : Pairs n, K p.1.1 p.1.2 *
        (1 - ∫ g, gibbs K b h g (spinPair p.1.1 p.1.2) ^ 2 ∂(stdGaussian (Pairs n)))‖ ≤ M / 2 := by
    intro b hb
    have h1 := thm_2_1_beta_deriv_bounds_proof hn K hK hb.1 h
    rw [Real.norm_of_nonneg h1.1]
    linarith [hb.2]
  have hmvt := (convex_Icc (0 : ℝ) M).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbd ⟨hβ₂0, hβ₂M⟩ ⟨hβ₁0, hβ₁M⟩
  simpa [Real.norm_eq_abs] using hmvt

/-- Theorem 2.1 (regular-graph + weighted-graph + SK limit existence): from `EAPublishedInputs`,
there exists a common limit function `Q : ℝ → ℝ → ℝ` (identified below with `parisiSK`) to which
`pressure (walkMatrix G D)` converges uniformly on every compact `C ⊆ [0, ∞) × ℝ`. -/
theorem regular_parisi_exists (hEA : EAPublishedInputs) :
    ∃ Q : ℝ → ℝ → ℝ,
      ∀ C : Set (ℝ × ℝ), IsCompact C → (∀ p ∈ C, 0 ≤ p.1) → ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ,
        ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ n → D₀ ≤ D →
          G.IsRegularOfDegree D → ∀ p ∈ C, |pressure (walkMatrix G D) p.1 p.2 - Q p.1 p.2| ≤ ε := by
  obtain ⟨P, hP⟩ := hEA
  -- First check: for any fixed `β > 0`, `h ↦ P β h` is `1`-Lipschitz on `(0, ∞)`!
  have hP_lip_h : ∀ {β h₁ h₂ : ℝ}, 0 < β → 0 < h₁ → 0 < h₂ →
      |P β h₁ - P β h₂| ≤ |h₁ - h₂| := by
    intro β h₁ h₂ hβ hh₁ hh₂
    by_contra hgt; push Not at hgt
    set δ := (|P β h₁ - P β h₂| - |h₁ - h₂|) / 3 with hδ_def
    have hδ : 0 < δ := by linarith
    obtain ⟨D₁, hD₁⟩ := regular_pointwise_pos hP hβ hh₁ δ hδ
    obtain ⟨D₂, hD₂⟩ := regular_pointwise_pos hP hβ hh₂ δ hδ
    let D := max D₁ D₂ + 1
    let G := (⊤ : SimpleGraph (Fin (D + 1)))
    have hreg := completeGraph_isRegular D
    have h1 := hD₁ D (D + 1) G (Nat.succ_pos _) (by omega) hreg
    have h2 := hD₂ D (D + 1) G (Nat.succ_pos _) (by omega) hreg
    have hlip := thm_2_1_field_lipschitz_proof (Nat.succ_pos D) (walkMatrix G D) β h₁ h₂
    have htri1 := abs_sub_le (P β h₁) (pressure (walkMatrix G D) β h₁) (P β h₂)
    have htri2 := abs_sub_le (pressure (walkMatrix G D) β h₁) (pressure (walkMatrix G D) β h₂) (P β h₂)
    rw [abs_sub_comm (P β h₁) (pressure (walkMatrix G D) β h₁)] at htri1
    linarith [hδ_def]
  -- Define `Q β h` cleanly on all of `[0, ∞) × ℝ`
  let Q : ℝ → ℝ → ℝ := fun β h =>
    if β ≤ 0 then Real.log (2 * Real.cosh h)
    else if 0 < h then P β h
    else if h < 0 then P β (-h)
    else limUnder atTop fun m : ℕ => P β (((m + 1 : ℕ) : ℝ)⁻¹)
  -- Pointwise convergence `pressure (walkMatrix G D) β h → Q β h` for EVERY `β ≥ 0, h ∈ ℝ`
  have hpt : ∀ (β h : ℝ), 0 ≤ β → ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ,
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ n → D₀ ≤ D → G.IsRegularOfDegree D →
        |pressure (walkMatrix G D) β h - Q β h| ≤ ε := by
    intro β h hβ ε hε
    by_cases hβ0 : β = 0
    · subst hβ0
      refine ⟨0, fun D n G _ hn _ _ => ?_⟩
      simp only [Q, le_refl, ↓reduceIte, thm_2_1_beta_zero_proof hn, sub_self, abs_zero, hε.le]
    · have hβpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
      have hnotle : ¬ β ≤ 0 := not_le.mpr hβpos
      by_cases hhpos : 0 < h
      · simpa only [Q, hnotle, hhpos, ↓reduceIte] using regular_pointwise_pos hP hβpos hhpos ε hε
      · by_cases hhneg : h < 0
        · have hnegh : 0 < -h := by linarith
          obtain ⟨D₀, hD₀⟩ := regular_pointwise_pos hP hβpos hnegh ε hε
          refine ⟨D₀, fun D n G _ hn hD hreg => ?_⟩
          simp only [Q, hnotle, hhpos, hhneg, ↓reduceIte]
          rw [← thm_2_1_field_reversal_proof (walkMatrix G D) β h]
          exact hD₀ D n G hn hD hreg
        · have hh0 : h = 0 := le_antisymm (not_lt.mp hhpos) (not_lt.mp hhneg)
          subst hh0
          -- Cauchy sequence `m ↦ P β (1/(m+1))` converges to `Q β 0`
          have hcauchy : CauchySeq (fun m : ℕ => P β (((m + 1 : ℕ) : ℝ)⁻¹)) := by
            rw [Metric.cauchySeq_iff]
            intro δ hδ
            obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 / δ)
            refine ⟨M₀, fun m hm k hk => ?_⟩
            rw [Real.dist_eq]
            have h1 := hP_lip_h hβpos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹)
              (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹)
            have hm_lt : (((m + 1 : ℕ) : ℝ)⁻¹) < δ / 2 := by
              have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
              rw [inv_lt_iff_one_lt_mul₀' hpos]
              have hM' : 2 < (M₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hM₀
              have hm' : (M₀ : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₀ < m + 1)
              nlinarith
            have hk_lt : (((k + 1 : ℕ) : ℝ)⁻¹) < δ / 2 := by
              have hpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
              rw [inv_lt_iff_one_lt_mul₀' hpos]
              have hM' : 2 < (M₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hM₀
              have hk' : (M₀ : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₀ < k + 1)
              nlinarith
            have hdiff : |(((m + 1 : ℕ) : ℝ)⁻¹) - (((k + 1 : ℕ) : ℝ)⁻¹)| < δ := by
              rw [abs_lt]; constructor <;> linarith [show (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹ by positivity,
                show (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ by positivity]
            exact h1.trans_lt hdiff
          obtain ⟨L0, hL0⟩ := cauchySeq_tendsto_of_complete hcauchy
          have hQ0 : Q β 0 = L0 := by
            simp only [Q, hnotle, lt_irrefl, ↓reduceIte]
            exact hL0.limUnder_eq
          rw [hQ0]
          have hev_m2 : ∀ᶠ m : ℕ in atTop, ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ε / 3 :=
            eventually_atTop.mpr ⟨⌈3 / ε⌉₊, fun m hm => by
              have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
              have h1 : 3 / ε < ((m + 1 : ℕ) : ℝ) := by
                have h2 : (⌈3 / ε⌉₊ : ℝ) ≤ m := by exact_mod_cast hm
                have := Nat.le_ceil (3 / ε); push_cast; linarith
              rw [inv_le_iff_one_le_mul₀' hpos]
              have h3 : 3 < ((m + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp h1
              linarith⟩
          have hev_m := (eventually_atTop.mpr (Metric.tendsto_atTop.mp hL0 (ε / 3) (by positivity))).and hev_m2
          obtain ⟨m, hm⟩ := hev_m.exists
          obtain ⟨D₀, hD₀⟩ := regular_pointwise_pos hP hβpos
            (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹) (ε / 3) (by positivity)
          refine ⟨D₀, fun D n G _ hn hD hreg => ?_⟩
          have h1 := thm_2_1_field_lipschitz_proof hn (walkMatrix G D) β 0 (((m + 1 : ℕ) : ℝ)⁻¹)
          have h2 := hD₀ D n G hn hD hreg
          have h3 : |P β (((m + 1 : ℕ) : ℝ)⁻¹) - L0| < ε / 3 := by
            simpa [Real.dist_eq] using hm.1
          have h4 : |0 - (((m + 1 : ℕ) : ℝ)⁻¹)| ≤ ε / 3 := by
            rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
            exact hm.2
          have htri1 := abs_sub_le (pressure (walkMatrix G D) β 0)
            (pressure (walkMatrix G D) β (((m + 1 : ℕ) : ℝ)⁻¹)) L0
          have htri2 := abs_sub_le (pressure (walkMatrix G D) β (((m + 1 : ℕ) : ℝ)⁻¹))
            (P β (((m + 1 : ℕ) : ℝ)⁻¹)) L0
          linarith
  -- Inherit joint Lipschitz bound for `Q` on `[0, M] × ℝ`:
  -- `|Q β₁ h₁ - Q β₂ h₂| ≤ (M / 2) |β₁ - β₂| + |h₁ - h₂|`
  have hQ_lip : ∀ {M β₁ h₁ β₂ h₂ : ℝ}, 0 ≤ β₁ → β₁ ≤ M → 0 ≤ β₂ → β₂ ≤ M →
      |Q β₁ h₁ - Q β₂ h₂| ≤ (M / 2) * |β₁ - β₂| + |h₁ - h₂| := by
    intro M β₁ h₁ β₂ h₂ hβ₁0 hβ₁M hβ₂0 hβ₂M
    by_contra hgt; push Not at hgt
    set δ := (|Q β₁ h₁ - Q β₂ h₂| - ((M / 2) * |β₁ - β₂| + |h₁ - h₂|)) / 3 with hδ_def
    have hδ : 0 < δ := by linarith
    obtain ⟨D₁, hD₁⟩ := hpt β₁ h₁ hβ₁0 δ hδ
    obtain ⟨D₂, hD₂⟩ := hpt β₂ h₂ hβ₂0 δ hδ
    let D := max D₁ D₂ + 1
    let G := (⊤ : SimpleGraph (Fin (D + 1)))
    have hreg := completeGraph_isRegular D
    have hB := PressureTransfer_walk_isStochSymm G hreg (by omega)
    have h1 := hD₁ D (D + 1) G (Nat.succ_pos _) (by omega) hreg
    have h2 := hD₂ D (D + 1) G (Nat.succ_pos _) (by omega) hreg
    have hlip_β := pressure_beta_lipschitz (Nat.succ_pos D) (walkMatrix G D) hB
      hβ₁0 hβ₁M hβ₂0 hβ₂M h₁
    have hlip_h := thm_2_1_field_lipschitz_proof (Nat.succ_pos D) (walkMatrix G D) β₂ h₁ h₂
    have hlip_p : |pressure (walkMatrix G D) β₁ h₁ - pressure (walkMatrix G D) β₂ h₂| ≤
        (M / 2) * |β₁ - β₂| + |h₁ - h₂| :=
      (abs_sub_le _ (pressure (walkMatrix G D) β₂ h₁) _).trans (add_le_add hlip_β hlip_h)
    have htri1 := abs_sub_le (Q β₁ h₁) (pressure (walkMatrix G D) β₁ h₁) (Q β₂ h₂)
    have htri2 := abs_sub_le (pressure (walkMatrix G D) β₁ h₁) (pressure (walkMatrix G D) β₂ h₂) (Q β₂ h₂)
    rw [abs_sub_comm (Q β₁ h₁) (pressure (walkMatrix G D) β₁ h₁)] at htri1
    linarith [hδ_def]
  -- Compact-set uniformity via finite ball cover + common Lipschitz bounds
  refine ⟨Q, fun C hCc hC0 ε hε => ?_⟩
  by_cases hCemp : C = ∅
  · subst hCemp; exact ⟨0, fun _ _ _ _ _ _ _ _ hp => absurd hp (Set.notMem_empty _)⟩
  obtain ⟨M₀, hM₀⟩ := (hCc.image continuous_fst).bddAbove
  let M : ℝ := max M₀ 0 + 1
  have hMpos : 0 < M := by positivity
  have hCM : ∀ p ∈ C, p.1 ≤ M := fun p hp =>
    le_trans (hM₀ ⟨p, hp, rfl⟩) (by linarith [le_max_left M₀ 0])
  set r : ℝ := ε / (3 * (M / 2 + 1)) with hr_def
  have hrpos : 0 < r := by positivity
  have hcov : C ⊆ ⋃ p ∈ C, Metric.ball p r := fun p hp =>
    Set.mem_biUnion hp (Metric.mem_ball_self hrpos)
  obtain ⟨F, hFC, hFfin, hFcov⟩ := hCc.elim_finite_subcover_image (fun p _ => Metric.isOpen_ball) hcov
  have hDF : ∀ p : ℝ × ℝ, ∃ Dp : ℕ, p ∈ C →
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ n → Dp ≤ D → G.IsRegularOfDegree D →
        |pressure (walkMatrix G D) p.1 p.2 - Q p.1 p.2| ≤ ε / 3 := by
    intro p
    by_cases hp : p ∈ C
    · obtain ⟨Dp, hDp⟩ := hpt p.1 p.2 (hC0 p hp) (ε / 3) (by positivity)
      exact ⟨Dp, fun _ => hDp⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose Dp hDp using hDF
  let Ffin : Finset (ℝ × ℝ) := hFfin.toFinset
  let D₀ : ℕ := max (Ffin.sup Dp) 1
  refine ⟨D₀, fun D n G _ hn hD hreg p hp => ?_⟩
  have hD1 : 1 ≤ D := le_trans (le_max_right _ _) hD
  have hB := PressureTransfer_walk_isStochSymm G hreg hD1
  obtain ⟨q, hqF, hqp⟩ := Set.mem_iUnion₂.mp (hFcov hp)
  have hqC : q ∈ C := hFC hqF
  have hqF' : q ∈ Ffin := hFfin.mem_toFinset.mpr hqF
  have hDq : Dp q ≤ D := le_trans (Finset.le_sup hqF') (le_trans (le_max_left _ _) hD)
  have hcenter := hDp q hqC D n G hn hDq hreg
  have hdist1 : |p.1 - q.1| < r := lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.mp hqp)
  have hdist2 : |p.2 - q.2| < r := lt_of_le_of_lt (le_max_right _ _) (Metric.mem_ball.mp hqp)
  have hlip_p : |pressure (walkMatrix G D) p.1 p.2 - pressure (walkMatrix G D) q.1 q.2| ≤ ε / 3 := by
    have h1 := pressure_beta_lipschitz hn (walkMatrix G D) hB
      (hC0 p hp) (hCM p hp) (hC0 q hqC) (hCM q hqC) p.2
    have h2 := thm_2_1_field_lipschitz_proof hn (walkMatrix G D) q.1 p.2 q.2
    have h3 : (M / 2) * |p.1 - q.1| + |p.2 - q.2| ≤ (M / 2 + 1) * r := by nlinarith
    have h4 : (M / 2 + 1) * r = ε / 3 := by simp only [hr_def]; field_simp
    exact ((abs_sub_le _ (pressure (walkMatrix G D) q.1 p.2) _).trans (add_le_add h1 h2)).trans
      (by linarith)
  have hlip_Q : |Q p.1 p.2 - Q q.1 q.2| ≤ ε / 3 := by
    have h1 := hQ_lip (hC0 p hp) (hCM p hp) (hC0 q hqC) (hCM q hqC) (h₁ := p.2) (h₂ := q.2)
    have h2 : (M / 2) * |p.1 - q.1| + |p.2 - q.2| ≤ (M / 2 + 1) * r := by nlinarith
    have h3 : (M / 2 + 1) * r = ε / 3 := by simp only [hr_def]; field_simp
    linarith
  have htri1 := abs_sub_le (pressure (walkMatrix G D) p.1 p.2) (pressure (walkMatrix G D) q.1 q.2) (Q p.1 p.2)
  have htri2 := abs_sub_le (pressure (walkMatrix G D) q.1 q.2) (Q q.1 q.2) (Q p.1 p.2)
  rw [abs_sub_comm (Q q.1 q.2) (Q p.1 p.2)] at htri2
  linarith

/-- The SK matrix `skMatrix (n + 1)` is symmetric, nonnegative, stochastic, with all entries `1/(n+1)`. -/
theorem skMatrix_isStochSymm (n : ℕ) : IsStochSymm (skMatrix (n + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; rfl
  · intro i j; unfold skMatrix; positivity
  · intro i; unfold skMatrix
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hne

/-- Equivalence between `ProfilePressure` and `UniformParisiPressure`. -/
theorem profilePressure_iff_uniformParisiPressure :
    ProfilePressure ↔ UniformParisiPressure := by
  constructor
  · rintro ⟨P, hSK, hUnif⟩
    have hPeq : ∀ β h : ℝ, 0 ≤ β → P β h = parisiSK β h := by
      intro β h hβ
      have hshift : Tendsto (fun n : ℕ => pressure (skMatrix n) β h) atTop (𝓝 (P β h)) :=
        (tendsto_add_atTop_iff_nat 1).mp (hSK β h hβ)
      exact hshift.limUnder_eq.symm
    intro C hCc hC0 ε hε
    obtain ⟨b, hb, hK⟩ := hUnif C hCc hC0 ε hε
    refine ⟨b, hb, fun n K hn hKS hKb p hp => ?_⟩
    rw [← hPeq p.1 p.2 (hC0 p hp)]
    exact hK n K hn hKS hKb p hp
  · intro hU
    refine ⟨parisiSK, ?_, hU⟩
    intro β h hβ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨b, hb, hK⟩ := hU {(β, h)} isCompact_singleton (by simp [hβ]) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / b)
    refine ⟨N, fun n hn => ?_⟩
    have hle_b : ∀ i j : Fin (n + 1), skMatrix (n + 1) i j ≤ b := by
      intro i j
      unfold skMatrix
      have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      rw [inv_le_iff_one_le_mul₀' hpos]
      have h1 : 1 < (N : ℝ) * b := (div_lt_iff₀ hb).mp hN
      have h2 : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < n + 1)
      nlinarith
    have hbd := hK (n + 1) (skMatrix (n + 1)) (Nat.succ_pos n) (skMatrix_isStochSymm n) hle_b
      (β, h) (Set.mem_singleton _)
    rw [Real.dist_eq]
    linarith

/-- Theorem 2.1 (`thm_2_1_profile_pressure`): `EAPublishedInputs → ProfilePressure`. -/
theorem thm_2_1_profile_pressure_proof (hEA : EAPublishedInputs) : ProfilePressure := by
  obtain ⟨Q, hQ⟩ := regular_parisi_exists hEA
  -- First transfer uniform convergence from regular graphs to all weighted matrices via Lemma 2.2
  have hUnifQ : ∀ C : Set (ℝ × ℝ), IsCompact C → (∀ p ∈ C, 0 ≤ p.1) → ∀ ε : ℝ, 0 < ε →
      ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsStochSymm K →
        (∀ i j, K i j ≤ b) → ∀ p ∈ C, |pressure K p.1 p.2 - Q p.1 p.2| ≤ ε := by
    intro C hCc hC0 ε hε
    obtain ⟨M, hM⟩ := (hCc.image continuous_fst).bddAbove
    have hβ2 : ∀ p ∈ C, p.1 ^ 2 ≤ M ^ 2 := fun p hp =>
      pow_le_pow_left₀ (hC0 p hp) (hM ⟨p, hp, rfl⟩) 2
    obtain ⟨D₀, hD₀⟩ := hQ C hCc hC0 (ε / 2) (half_pos hε)
    obtain ⟨b, hb, hcore⟩ := PressureTransfer_core lemma_2_2_proof sec_2_comparison_proof
      (M ^ 2) D₀ (half_pos hε)
    refine ⟨b, hb, fun n K hn hK hKb p hp => ?_⟩
    obtain ⟨D, hD, G, inst, hreg, hclose⟩ := hcore n K hn hK hKb
    have h1 := hclose p.1 p.2 (hβ2 p hp)
    have h2 := hD₀ D n G hn hD hreg p hp
    calc |pressure K p.1 p.2 - Q p.1 p.2|
        ≤ |pressure K p.1 p.2 - pressure (walkMatrix G D) p.1 p.2| +
          |pressure (walkMatrix G D) p.1 p.2 - Q p.1 p.2| := abs_sub_le _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (by rwa [abs_sub_comm]) h2
      _ = ε := add_halves ε
  refine ⟨Q, ?_, hUnifQ⟩
  intro β h hβ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨b, hb, hK⟩ := hUnifQ {(β, h)} isCompact_singleton (by simp [hβ]) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / b)
  refine ⟨N, fun n hn => ?_⟩
  have hle_b : ∀ i j : Fin (n + 1), skMatrix (n + 1) i j ≤ b := by
    intro i j; unfold skMatrix
    have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [inv_le_iff_one_le_mul₀' hpos]
    have h1 : 1 < (N : ℝ) * b := (div_lt_iff₀ hb).mp hN
    have h2 : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < n + 1)
    nlinarith
  have hbd := hK (n + 1) (skMatrix (n + 1)) (Nat.succ_pos n) (skMatrix_isStochSymm n) hle_b
    (β, h) (Set.mem_singleton _)
  rw [Real.dist_eq]; linarith

/-- Theorem 2.1 (`thm_2_1_uniform`): `EAPublishedInputs → UniformParisiPressure`. -/
theorem thm_2_1_uniform_proof (hEA : EAPublishedInputs) : UniformParisiPressure :=
  profilePressure_iff_uniformParisiPressure.mp (thm_2_1_profile_pressure_proof hEA)

/-- Theorem 2.1 (`thm_2_1_regular`): `EAPublishedInputs → RegularParisiPressure`. -/
theorem thm_2_1_regular_proof (hEA : EAPublishedInputs) : RegularParisiPressure := by
  have hU := thm_2_1_uniform_proof hEA
  intro C hCc hC0 ε hε
  obtain ⟨b, hb, hK⟩ := hU C hCc hC0 ε hε
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (1 / b)
  refine ⟨max D₀ 1, fun D n G _ hn hD hreg p hp => ?_⟩
  have hD1 : 1 ≤ D := le_of_max_le_right hD
  have hD0 : D₀ ≤ D := le_of_max_le_left hD
  have hS := PressureTransfer_walk_isStochSymm G hreg hD1
  have hle_b : ∀ i j : Fin n, walkMatrix G D i j ≤ b := by
    intro i j; unfold walkMatrix
    split_ifs
    · have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
      rw [inv_le_iff_one_le_mul₀' hDpos]
      have h1 : 1 < (D₀ : ℝ) * b := (div_lt_iff₀ hb).mp hD₀
      have h2 : (D₀ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD0
      nlinarith
    · exact hb.le
  exact hK n (walkMatrix G D) hn hS hle_b p hp

/-- SK pressure thermodynamic limit existence for all `β ≥ 0, h ∈ ℝ`. -/
theorem thm_2_1_sk_limit_proof (hEA : EAPublishedInputs) (β h : ℝ) (hβ : 0 ≤ β) :
    Tendsto (fun n : ℕ => pressure (skMatrix (n + 1)) β h) atTop (𝓝 (parisiSK β h)) := by
  obtain ⟨P, hSK, _⟩ := thm_2_1_profile_pressure_proof hEA
  have hshift : Tendsto (fun n : ℕ => pressure (skMatrix n) β h) atTop (𝓝 (P β h)) :=
    (tendsto_add_atTop_iff_nat 1).mp (hSK β h hβ)
  have hPeq : P β h = parisiSK β h := hshift.limUnder_eq.symm
  rw [← hPeq]
  exact hSK β h hβ

/-- Ground-state energy thermodynamic limit existence and uniform convergence on compact
intervals `I ⊆ ℝ` (last sentence of Theorem 2.1 / Theorem 1.1). -/
theorem thm_2_1_ground_state_limit_proof (hEA : EAPublishedInputs) :
    (∀ h : ℝ, Tendsto (fun n : ℕ => groundEnergy (skMatrix (n + 1)) h) atTop (𝓝 (groundEnergySK h))) ∧
    ∀ I : Set ℝ, IsCompact I → ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧
      ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsStochSymm K →
        (∀ i j, K i j ≤ b) → ∀ h ∈ I, |groundEnergy K h - groundEnergySK h| ≤ ε := by
  have hU := thm_2_1_uniform_proof hEA
  have hSK := thm_2_1_sk_limit_proof hEA
  -- Step 1: SK ground-state energies form a Cauchy sequence for every `h ∈ ℝ`
  have hGS_lim : ∀ h : ℝ,
      Tendsto (fun n : ℕ => groundEnergy (skMatrix (n + 1)) h) atTop (𝓝 (groundEnergySK h)) := by
    intro h
    have hcauchy : CauchySeq (fun n : ℕ => groundEnergy (skMatrix (n + 1)) h) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let β : ℝ := 4 * Real.log 2 / ε + 1
      have hβ : 0 < β := by
        have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
        positivity
      have hlogβ : Real.log 2 / β < ε / 4 := by
        rw [div_lt_iff₀ hβ]
        have h1 : 4 * Real.log 2 < β * ε := by
          have : 4 * Real.log 2 / ε < β := by simp [β]
          exact (div_lt_iff₀ hε).mp this
        linarith
      have hlim := Metric.tendsto_atTop.mp (hSK β (β * h) hβ.le) (β * ε / 4) (by positivity)
      obtain ⟨N, hN⟩ := hlim
      refine ⟨N, fun m hm k hk => ?_⟩
      have hsq_m := thm_2_1_ground_state_proof (Nat.succ_pos m) (skMatrix (m + 1)) hβ h
      have hsq_k := thm_2_1_ground_state_proof (Nat.succ_pos k) (skMatrix (k + 1)) hβ h
      have hpm : |pressure (skMatrix (m + 1)) β (β * h) - parisiSK β (β * h)| < β * ε / 4 := by
        simpa [Real.dist_eq] using hN m hm
      have hpk : |pressure (skMatrix (k + 1)) β (β * h) - parisiSK β (β * h)| < β * ε / 4 := by
        simpa [Real.dist_eq] using hN k hk
      have hpdiff : |pressure (skMatrix (m + 1)) β (β * h) / β -
          pressure (skMatrix (k + 1)) β (β * h) / β| < ε / 2 := by
        rw [← sub_div, abs_div, abs_of_pos hβ, div_lt_iff₀ hβ]
        have htri := abs_sub_le (pressure (skMatrix (m + 1)) β (β * h)) (parisiSK β (β * h))
          (pressure (skMatrix (k + 1)) β (β * h))
        rw [abs_sub_comm (parisiSK β (β * h))] at htri
        linarith
      rw [Real.dist_eq]
      have htri1 := abs_sub_le (groundEnergy (skMatrix (m + 1)) h)
        (pressure (skMatrix (m + 1)) β (β * h) / β) (groundEnergy (skMatrix (k + 1)) h)
      have htri2 := abs_sub_le (pressure (skMatrix (m + 1)) β (β * h) / β)
        (pressure (skMatrix (k + 1)) β (β * h) / β) (groundEnergy (skMatrix (k + 1)) h)
      have hm_err : |groundEnergy (skMatrix (m + 1)) h - pressure (skMatrix (m + 1)) β (β * h) / β| ≤
          Real.log 2 / β := by
        rw [abs_sub_comm, abs_of_nonneg hsq_m.1]; exact hsq_m.2
      have hk_err : |pressure (skMatrix (k + 1)) β (β * h) / β - groundEnergy (skMatrix (k + 1)) h| ≤
          Real.log 2 / β := by
        rw [abs_of_nonneg hsq_k.1]; exact hsq_k.2
      linarith
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hshift : Tendsto (fun n : ℕ => groundEnergy (skMatrix n) h) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mp hL
    have hLeq : L = groundEnergySK h := hshift.limUnder_eq.symm
    rwa [← hLeq]
  -- Step 2: Uniform convergence on compact `I ⊆ ℝ`
  refine ⟨hGS_lim, fun I hIc ε hε => ?_⟩
  let β : ℝ := 3 * Real.log 2 / ε + 1
  have hβ : 0 < β := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    positivity
  have hlogβ : Real.log 2 / β < ε / 3 := by
    rw [div_lt_iff₀ hβ]
    have : 3 * Real.log 2 / ε < β := by simp [β]
    have h1 := (div_lt_iff₀ hε).mp this
    linarith
  let C : Set (ℝ × ℝ) := (fun h : ℝ => (β, β * h)) '' I
  have hCc : IsCompact C := hIc.image (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hC0 : ∀ p ∈ C, 0 ≤ p.1 := by
    rintro _ ⟨h, _, rfl⟩; exact hβ.le
  obtain ⟨b, hb, hKb⟩ := hU C hCc hC0 (β * ε / 3) (by positivity)
  refine ⟨b, hb, fun n K hn hK hKmax h hh => ?_⟩
  -- Pass the SK squeeze to the limit `n → ∞`: `0 ≤ parisiSK β (β h) / β - groundEnergySK h ≤ log 2 / β`
  have hSK_sq : 0 ≤ parisiSK β (β * h) / β - groundEnergySK h ∧
      parisiSK β (β * h) / β - groundEnergySK h ≤ Real.log 2 / β := by
    have htend_diff : Tendsto (fun m : ℕ =>
        pressure (skMatrix (m + 1)) β (β * h) / β - groundEnergy (skMatrix (m + 1)) h)
        atTop (𝓝 (parisiSK β (β * h) / β - groundEnergySK h)) :=
      ((hSK β (β * h) hβ.le).div_const β).sub (hGS_lim h)
    refine ⟨ge_of_tendsto htend_diff (Eventually.of_forall fun m =>
        (thm_2_1_ground_state_proof (Nat.succ_pos m) (skMatrix (m + 1)) hβ h).1),
      le_of_tendsto htend_diff (Eventually.of_forall fun m =>
        (thm_2_1_ground_state_proof (Nat.succ_pos m) (skMatrix (m + 1)) hβ h).2)⟩
  have hK_sq := thm_2_1_ground_state_proof hn K hβ h
  have hP_err : |pressure K β (β * h) / β - parisiSK β (β * h) / β| ≤ ε / 3 := by
    rw [← sub_div, abs_div, abs_of_pos hβ, div_le_iff₀ hβ]
    have h1 := hKb n K hn hK hKmax (β, β * h) ⟨h, hh, rfl⟩
    linarith
  have hK_err : |groundEnergy K h - pressure K β (β * h) / β| ≤ Real.log 2 / β := by
    rw [abs_sub_comm, abs_of_nonneg hK_sq.1]; exact hK_sq.2
  have hSK_err : |parisiSK β (β * h) / β - groundEnergySK h| ≤ Real.log 2 / β := by
    rw [abs_of_nonneg hSK_sq.1]; exact hSK_sq.2
  have htri1 := abs_sub_le (groundEnergy K h) (pressure K β (β * h) / β) (groundEnergySK h)
  have htri2 := abs_sub_le (pressure K β (β * h) / β) (parisiSK β (β * h) / β) (groundEnergySK h)
  linarith

end SpinGlassHighDim
