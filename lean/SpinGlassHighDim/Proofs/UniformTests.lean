-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.CoveringNet
public import SpinGlassHighDim.Proofs.RootedTrees
public import SpinGlassHighDim.Proofs.GaussianMoments
public import SpinGlassHighDim.Proofs.TapTransfer
public import SpinGlassHighDim.External.GaussianConcentration

/-!
# Uniform tests against spatial fields (Lemma A.4 / `lem:uniform`)

Using the high-probability fourth-moment event `𝒢`, the graph-independent modulus of continuity
on `𝒢`, clipped McShane–Whitney Lipschitz inf-convolution + Gaussian Lipschitz concentration
(`SYK.euclidean_lipschitz_gaussian_concentration`), and the spectral covering net of Lemma A.3
(`lemma_A_3_nonasymptotic`), we prove Lemma A.4 (`lem:uniform`):

For `a, c, b₀ ≥ 0` and any `Υ` continuous on `[-1, 1] × [a, a + c b₀]` and `L_Υ`-Lipschitz in
its second argument,
`E[sup_{r ∈ a 1 + c B [0, b₀]^n} |n⁻¹ ∑_i (Υ(m_i, r_i) - E[Υ(θ(U), r_i)])|] → 0`
as `D → ∞`, uniformly over all finite simple `D`-regular graphs `G` (`n ≥ 1`).
-/

@[expose] public section

namespace SpinGlassHighDim

open MeasureTheory ProbabilityTheory Filter Topology BigOperators

/-! ## Subterms, good fourth-moment event `𝒢`, and its probability -/

/-- All subterms of a `HistTerm`, including itself. -/
def HistTerm.subterms : HistTerm → List HistTerm
  | .const c => [.const c]
  | .add e₁ e₂ => .add e₁ e₂ :: (e₁.subterms ++ e₂.subterms)
  | .mul e₁ e₂ => .mul e₁ e₂ :: (e₁.subterms ++ e₂.subterms)
  | .mulW e => .mulW e :: e.subterms
  | .mulB e => .mulB e :: e.subterms

theorem HistTerm.mem_subterms_self (e : HistTerm) : e ∈ e.subterms := by
  cases e <;> simp [HistTerm.subterms]

/-- All subterms occurring in a `PolyRecursion`. -/
noncomputable def PolyRecursion.allSubterms (R : PolyRecursion) : List HistTerm :=
  (List.finRange R.K).flatMap fun t => (R.uTerm t).subterms

/-- High-probability fourth-moment & `L(W)` event `𝒢(C_ρ, S)`. -/
def goodEvent {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ)
    (Cρ : ℝ) (S : List HistTerm) : Set (Pairs n → ℝ) :=
  {g | opNormInfToTwo G D g ≤ Cρ ∧
    ∀ e ∈ S, (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4 ≤ Cρ ^ 4}

/-- For any finite list of `HistTerm`s `S` and `ρ > 0`, there is a graph-independent `C_ρ ≥ 1`
such that `ℙ(goodEventᶜ) ≤ ρ` for every simple `D`-regular graph (`D ≥ 1, n ≥ 1`). -/
theorem exists_goodEvent_prob_compl_le (S : List HistTerm) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Cρ : ℝ, 1 ≤ Cρ ∧
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ D → 1 ≤ n → G.IsRegularOfDegree D →
        (stdGaussian (Pairs n)) (goodEvent G D Cρ S)ᶜ ≤ ENNReal.ofReal ρ := by
  let Msum : ℝ := (S.map fun e => (lemma_A_1_moments e 4).choose).sum
  have hMsum0 : 0 ≤ Msum := List.sum_nonneg fun x hx => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact (lemma_A_1_moments e 4).choose_spec.1
  let Cρ : ℝ := max 1 (max (Real.sqrt (200 / ρ)) (Real.sqrt (Real.sqrt (2 * (Msum + 1) / ρ))))
  have hC1 : 1 ≤ Cρ := le_max_left _ _
  have hC2 : 200 / ρ ≤ Cρ ^ 2 := by
    have h1 : Real.sqrt (200 / ρ) ≤ Cρ := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : Real.sqrt (200 / ρ) ^ 2 ≤ Cρ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hC4 : 2 * (Msum + 1) / ρ ≤ Cρ ^ 4 := by
    have h1 : Real.sqrt (Real.sqrt (2 * (Msum + 1) / ρ)) ≤ Cρ :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : Real.sqrt (2 * (Msum + 1) / ρ) ≤ Cρ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (Real.sqrt_nonneg _)] at this
    have h3 : 2 * (Msum + 1) / ρ ≤ (Cρ ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rwa [Real.sq_sqrt (by positivity)] at this
    linarith [show (Cρ ^ 2) ^ 2 = Cρ ^ 4 by ring]
  refine ⟨Cρ, hC1, fun D n G _ hD hn hreg => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hL2 := integral_opNormInfToTwo_sq_le hn hD G hreg
  have hsub : (goodEvent G D Cρ S)ᶜ ⊆
      {g | Cρ ^ 2 < opNormInfToTwo G D g ^ 2} ∪
      ⋃ e ∈ S, {g | Cρ ^ 4 < (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4} := by
    intro g hg
    simp only [goodEvent, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_forall,
      not_le] at hg
    rcases hg with hL | ⟨e, heS, he4⟩
    · left
      simp only [Set.mem_setOf_eq]
      nlinarith [opNormInfToTwo_nonneg G D g]
    · right
      exact Set.mem_biUnion heS he4
  have hmarkov_L : (stdGaussian (Pairs n)) {g | Cρ ^ 2 < opNormInfToTwo G D g ^ 2} ≤
      ENNReal.ofReal (ρ / 2) := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := stdGaussian (Pairs n))
      (ae_of_all _ fun g => sq_nonneg (opNormInfToTwo G D g)) hL2.1 (Cρ ^ 2)
    have hsub_ge : {g : Pairs n → ℝ | Cρ ^ 2 < opNormInfToTwo G D g ^ 2} ⊆
        {g | Cρ ^ 2 ≤ opNormInfToTwo G D g ^ 2} := fun _ (h : _ < _) => h.le
    have hreal : (stdGaussian (Pairs n)).real {g | Cρ ^ 2 < opNormInfToTwo G D g ^ 2} ≤ ρ / 2 := by
      have hmono := measureReal_mono (μ := stdGaussian (Pairs n)) hsub_ge
      have hC2pos : 0 < Cρ ^ 2 := by positivity
      have hle : (stdGaussian (Pairs n)).real {g | Cρ ^ 2 ≤ opNormInfToTwo G D g ^ 2} ≤
          100 / Cρ ^ 2 := by
        rw [le_div_iff₀ hC2pos, mul_comm]; exact h1.trans hL2.2
      have hle2 : 100 / Cρ ^ 2 ≤ ρ / 2 := by
        rw [div_le_div_iff₀ hC2pos (by norm_num)]
        have := (div_le_iff₀ hρ).mp hC2
        linarith
      exact hmono.trans (hle.trans hle2)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hreal
  have hmarkov_e : ∀ e : HistTerm,
      (stdGaussian (Pairs n)) {g | Cρ ^ 4 < (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4} ≤
        ENNReal.ofReal ((lemma_A_1_moments e 4).choose / Cρ ^ 4) := by
    intro e
    have he4 := (lemma_A_1_moments e 4).choose_spec.2 D n G hD hreg
    have hint_avg : Integrable (fun g => (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4)
        (stdGaussian (Pairs n)) := by
      refine (integrable_finsetSum _ fun i _ => ?_).const_mul _
      have hi := (he4 i).1
      have hpow : ∀ g, |e.eval G D g i| ^ 4 = (e.eval G D g i) ^ 4 := fun g => by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      simpa [hpow] using hi
    have havg_le : ∫ g, (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4 ∂(stdGaussian (Pairs n)) ≤
        (lemma_A_1_moments e 4).choose := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => by
        have hi := (he4 i).1
        have hpow : ∀ g, |e.eval G D g i| ^ 4 = (e.eval G D g i) ^ 4 := fun g => by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        simpa [hpow] using hi]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ g, (e.eval G D g i) ^ 4 ∂(stdGaussian (Pairs n))
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (lemma_A_1_moments e 4).choose := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
            have hpow : ∀ g, |e.eval G D g i| ^ 4 = (e.eval G D g i) ^ 4 := fun g => by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
            simpa [hpow] using (he4 i).2
        _ = (lemma_A_1_moments e 4).choose := by simp; field_simp
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := stdGaussian (Pairs n))
      (ae_of_all _ fun g => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Even.pow_nonneg ⟨2, rfl⟩ _))
      hint_avg (Cρ ^ 4)
    have hreal : (stdGaussian (Pairs n)).real
        {g | Cρ ^ 4 < (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4} ≤
        (lemma_A_1_moments e 4).choose / Cρ ^ 4 := by
      have hmono := measureReal_mono (μ := stdGaussian (Pairs n))
        (show {g : Pairs n → ℝ | Cρ ^ 4 < (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4} ⊆
          {g | Cρ ^ 4 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4} from fun _ (h : _ < _) => h.le)
      have hC4pos : 0 < Cρ ^ 4 := by positivity
      have hle : (stdGaussian (Pairs n)).real
          {g | Cρ ^ 4 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4} ≤
          (lemma_A_1_moments e 4).choose / Cρ ^ 4 := by
        rw [le_div_iff₀ hC4pos, mul_comm]; exact h1.trans havg_le
      exact hmono.trans hle
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hreal
  have hunion_S : (stdGaussian (Pairs n))
      (⋃ e ∈ S, {g | Cρ ^ 4 < (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4}) ≤
      ENNReal.ofReal (Msum / Cρ ^ 4) := by
    clear hsub hmarkov_L hC2 hC4
    have hlist : ∀ L : List HistTerm,
        (stdGaussian (Pairs n))
          (⋃ e ∈ L, {g | Cρ ^ 4 < (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4}) ≤
        ENNReal.ofReal ((L.map fun e => (lemma_A_1_moments e 4).choose).sum / Cρ ^ 4) := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih =>
        have hset : (⋃ e ∈ (hd :: tl),
            {g : Pairs n → ℝ | Cρ ^ 4 < (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4}) =
            {g | Cρ ^ 4 < (n : ℝ)⁻¹ * ∑ i : Fin n, (hd.eval G D g i) ^ 4} ∪
            ⋃ e ∈ tl, {g | Cρ ^ 4 < (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4} := by
          ext g; simp
        rw [hset]
        have htl_nn : 0 ≤ (tl.map fun e => (lemma_A_1_moments e 4).choose).sum / Cρ ^ 4 :=
          div_nonneg (List.sum_nonneg fun x hx => by
            obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
            exact (lemma_A_1_moments e 4).choose_spec.1) (by positivity)
        have hhd_nn : 0 ≤ (lemma_A_1_moments hd 4).choose / Cρ ^ 4 :=
          div_nonneg (lemma_A_1_moments hd 4).choose_spec.1 (by positivity)
        calc (stdGaussian (Pairs n)) _
            ≤ (stdGaussian (Pairs n)) {g | Cρ ^ 4 < (n : ℝ)⁻¹ * ∑ i, (hd.eval G D g i) ^ 4} +
              (stdGaussian (Pairs n)) (⋃ e ∈ tl, {g | Cρ ^ 4 < (n : ℝ)⁻¹ * ∑ i, (e.eval G D g i) ^ 4}) :=
              measure_union_le _ _
          _ ≤ ENNReal.ofReal ((lemma_A_1_moments hd 4).choose / Cρ ^ 4) +
              ENNReal.ofReal ((tl.map fun e => (lemma_A_1_moments e 4).choose).sum / Cρ ^ 4) :=
              add_le_add (hmarkov_e hd) ih
          _ = ENNReal.ofReal (((hd :: tl).map fun e => (lemma_A_1_moments e 4).choose).sum / Cρ ^ 4) := by
              rw [← ENNReal.ofReal_add hhd_nn htl_nn, List.map_cons, List.sum_cons, add_div]
    exact hlist S
  have hMsum_le : Msum / Cρ ^ 4 ≤ ρ / 2 := by
    have hC4pos : 0 < Cρ ^ 4 := by positivity
    rw [div_le_div_iff₀ hC4pos (by norm_num)]
    have := (div_le_iff₀ hρ).mp hC4
    linarith
  calc (stdGaussian (Pairs n)) (goodEvent G D Cρ S)ᶜ
      ≤ (stdGaussian (Pairs n)) ({g | Cρ ^ 2 < opNormInfToTwo G D g ^ 2} ∪
          ⋃ e ∈ S, {g | Cρ ^ 4 < (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4}) :=
        measure_mono hsub
    _ ≤ (stdGaussian (Pairs n)) {g | Cρ ^ 2 < opNormInfToTwo G D g ^ 2} +
        (stdGaussian (Pairs n))
          (⋃ e ∈ S, {g | Cρ ^ 4 < (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4}) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (Msum / Cρ ^ 4) :=
        add_le_add hmarkov_L hunion_S
    _ ≤ ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) :=
        add_le_add (le_refl _) (ENNReal.ofReal_le_ofReal hMsum_le)
    _ = ENNReal.ofReal ρ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-! ## Graph-independent modulus of continuity on `goodEvent` -/

/-- Elementary 1-line interpolation `u² ≤ R * |u| + u⁴ / R²` for `R > 0`. -/
theorem sq_le_mul_abs_add_pow_four_div {u R : ℝ} (hR : 0 < R) :
    u ^ 2 ≤ R * |u| + u ^ 4 / R ^ 2 := by
  by_cases h : |u| ≤ R
  · have h1 : u ^ 2 ≤ R * |u| := by
      have : u ^ 2 = |u| * |u| := by rw [← sq, sq_abs]
      nlinarith [abs_nonneg u]
    have h2 : 0 ≤ u ^ 4 / R ^ 2 := by positivity
    linarith
  · push Not at h
    have h1 : R ^ 2 * u ^ 2 ≤ u ^ 4 := by
      have : R ^ 2 ≤ u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
      nlinarith [sq_nonneg u]
    have h2 : u ^ 2 ≤ u ^ 4 / R ^ 2 := (le_div_iff₀ (sq_pos_of_pos hR)).mpr (by linarith)
    have h3 : 0 ≤ R * |u| := by positivity
    linarith

/-- Normalized `ℓ²` norm is bounded by `ℓ⁴` norm: `norm2n x ≤ C` if `n⁻¹ ∑ x_i⁴ ≤ C⁴` (`C ≥ 0`). -/
theorem norm2n_le_of_fourth_moment_le {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h4 : (n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 4 ≤ C ^ 4) : norm2n x ≤ C := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => x i ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← pow_mul] at hcs
  have hsq : norm2n x ^ 4 ≤ C ^ 4 := by
    unfold norm2n
    have h2 : Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2) ^ 4 =
        ((n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
    rw [h2, mul_pow, inv_pow]
    calc ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, x i ^ 2) ^ 2
        ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ∑ i : Fin n, x i ^ 4) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 4 := by field_simp
      _ ≤ C ^ 4 := h4
  by_contra hgt
  push Not at hgt
  have h1 : C ^ 4 < norm2n x ^ 4 := pow_lt_pow_left₀ hgt hC (by norm_num)
  linarith

set_option maxHeartbeats 400000 in
/-- Structural induction: every `HistTerm` whose subterms lie in `S` has a graph-independent
modulus of continuity in `‖g - g'‖₂ / √n` on `goodEvent G D Cρ S`. -/
theorem histTerm_modulus_on_goodEvent (e : HistTerm) (S : List HistTerm)
    (hsub : ∀ e' ∈ e.subterms, e' ∈ S) {Cρ : ℝ} (hCρ : 1 ≤ Cρ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ D → 1 ≤ n → G.IsRegularOfDegree D →
        ∀ g g' : Pairs n → ℝ, g ∈ goodEvent G D Cρ S → g' ∈ goodEvent G D Cρ S →
        ‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ / Real.sqrt n ≤ δ →
        norm2n (fun i => e.eval G D g i - e.eval G D g' i) ≤ ε := by
  induction e with
  | const c =>
    intro ε hε
    refine ⟨1, zero_lt_one, fun D n G _ _ _ _ g g' _ _ _ => ?_⟩
    simp [HistTerm.eval, norm2n, hε.le]
  | add e₁ e₂ ih₁ ih₂ =>
    intro ε hε
    have hsub₁ : ∀ e' ∈ e₁.subterms, e' ∈ S := fun e' he' =>
      hsub e' (by simp [HistTerm.subterms, he'])
    have hsub₂ : ∀ e' ∈ e₂.subterms, e' ∈ S := fun e' he' =>
      hsub e' (by simp [HistTerm.subterms, he'])
    obtain ⟨δ₁, hδ₁, h1⟩ := ih₁ hsub₁ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := ih₂ hsub₂ (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun D n G _ hD hn hreg g g' hg hg' hdist => ?_⟩
    have hrew : (fun i => (e₁.add e₂).eval G D g i - (e₁.add e₂).eval G D g' i) =
        fun i => (e₁.eval G D g i - e₁.eval G D g' i) + (e₂.eval G D g i - e₂.eval G D g' i) := by
      funext i; simp [HistTerm.eval]; ring
    rw [hrew]
    calc norm2n _ ≤ norm2n (fun i => e₁.eval G D g i - e₁.eval G D g' i) +
            norm2n (fun i => e₂.eval G D g i - e₂.eval G D g' i) := norm2n_add_le hn _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add
            (h1 D n G hD hn hreg g g' hg hg' (hdist.trans (min_le_left _ _)))
            (h2 D n G hD hn hreg g g' hg hg' (hdist.trans (min_le_right _ _)))
      _ = ε := add_halves ε
  | mulB e₁ ih₁ =>
    intro ε hε
    have hsub₁ : ∀ e' ∈ e₁.subterms, e' ∈ S := fun e' he' =>
      hsub e' (by simp [HistTerm.subterms, he'])
    obtain ⟨δ₁, hδ₁, h1⟩ := ih₁ hsub₁ ε hε
    refine ⟨δ₁, hδ₁, fun D n G _ hD hn hreg g g' hg hg' hdist => ?_⟩
    have hBsymm := PressureTransfer_walk_isStochSymm G hreg hD
    have hrew : (fun i => e₁.mulB.eval G D g i - e₁.mulB.eval G D g' i) =
        (walkMatrix G D).mulVec (fun j => e₁.eval G D g j - e₁.eval G D g' j) := by
      funext i; simp only [HistTerm.eval, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    have hnorm : norm2n ((walkMatrix G D).mulVec (fun j => e₁.eval G D g j - e₁.eval G D g' j)) ≤
        norm2n (fun j => e₁.eval G D g j - e₁.eval G D g' j) := by
      unfold norm2n
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (stochSymm_norm_mulVec_sq_le hBsymm _) (by positivity))
    exact hnorm.trans (h1 D n G hD hn hreg g g' hg hg' hdist)
  | mulW e₁ ih₁ =>
    intro ε hε
    have hsub₁ : ∀ e' ∈ e₁.subterms, e' ∈ S := fun e' he' =>
      hsub e' (by simp [HistTerm.subterms, he'])
    have hmemW : e₁.mulW ∈ S := hsub e₁.mulW (HistTerm.mem_subterms_self _)
    have hmem₁ : e₁ ∈ S := hsub₁ e₁ (HistTerm.mem_subterms_self _)
    -- Choose `R` so `16 * Cρ⁴ / R² ≤ ε² / 2`, then make `R * ‖W x - W' x'‖_{1,n} ≤ ε² / 2`
    set R : ℝ := Real.sqrt (32 * Cρ ^ 4 / ε ^ 2) + 1 with hR_def
    have hRpos : 0 < R := by positivity
    have hR2_ge : 32 * Cρ ^ 4 / ε ^ 2 ≤ R ^ 2 := by
      have h1 : Real.sqrt (32 * Cρ ^ 4 / ε ^ 2) ≤ R := by linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    set ε₁ : ℝ := ε ^ 2 / (4 * R * Cρ) with hε₁_def
    have hε₁ : 0 < ε₁ := by positivity
    obtain ⟨δ₁, hδ₁, h1⟩ := ih₁ hsub₁ ε₁ hε₁
    set δ₂ : ℝ := ε ^ 2 / (4 * R * Real.sqrt 2 * Cρ) with hδ₂_def
    have hδ₂ : 0 < δ₂ := by positivity
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun D n G _ hD hn hreg g g' hg hg' hdist => ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    let y : Fin n → ℝ := fun i => e₁.mulW.eval G D g i - e₁.mulW.eval G D g' i
    -- 4th-moment bound on `y`: `n⁻¹ ∑ y_i⁴ ≤ 16 * Cρ⁴`
    have hy4 : (n : ℝ)⁻¹ * ∑ i : Fin n, y i ^ 4 ≤ 16 * Cρ ^ 4 := by
      have hpt : ∀ i : Fin n, y i ^ 4 ≤ 8 * ((e₁.mulW.eval G D g i) ^ 4 + (e₁.mulW.eval G D g' i) ^ 4) := by
        intro i
        have hsq : y i ^ 2 ≤ 2 * ((e₁.mulW.eval G D g i) ^ 2 + (e₁.mulW.eval G D g' i) ^ 2) := by
          dsimp only [y]; nlinarith [sq_nonneg (e₁.mulW.eval G D g i + e₁.mulW.eval G D g' i)]
        have h4a : y i ^ 4 ≤ (2 * ((e₁.mulW.eval G D g i) ^ 2 + (e₁.mulW.eval G D g' i) ^ 2)) ^ 2 := by
          have := pow_le_pow_left₀ (sq_nonneg (y i)) hsq 2
          simpa [← pow_mul] using this
        have h4b : ((e₁.mulW.eval G D g i) ^ 2 + (e₁.mulW.eval G D g' i) ^ 2) ^ 2 ≤
            2 * ((e₁.mulW.eval G D g i) ^ 4 + (e₁.mulW.eval G D g' i) ^ 4) := by
          nlinarith [sq_nonneg ((e₁.mulW.eval G D g i) ^ 2 - (e₁.mulW.eval G D g' i) ^ 2)]
        nlinarith
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, y i ^ 4
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, 8 * ((e₁.mulW.eval G D g i) ^ 4 + (e₁.mulW.eval G D g' i) ^ 4) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i) (by positivity)
        _ = 8 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (e₁.mulW.eval G D g i) ^ 4 +
            (n : ℝ)⁻¹ * ∑ i : Fin n, (e₁.mulW.eval G D g' i) ^ 4) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
        _ ≤ 8 * (Cρ ^ 4 + Cρ ^ 4) := by
            have := hg.2 e₁.mulW hmemW; have := hg'.2 e₁.mulW hmemW; linarith
        _ = 16 * Cρ ^ 4 := by ring
    -- `‖y‖_{1,n} ≤ ε² / (2 R)` from `norm1n_disorder_diff_mulVec_le`
    have hy1 : norm1n y ≤ ε ^ 2 / (2 * R) := by
      have hstab := norm1n_disorder_diff_mulVec_le hn hD G hreg g g'
        (e₁.eval G D g) (e₁.eval G D g')
      have hx'2 : norm2n (e₁.eval G D g') ≤ Cρ :=
        norm2n_le_of_fourth_moment_le hn (by linarith) (hg'.2 e₁ hmem₁)
      have hdx2 : norm2n (fun i => e₁.eval G D g i - e₁.eval G D g' i) ≤ ε₁ :=
        h1 D n G hD hn hreg g g' hg hg' (hdist.trans (min_le_left _ _))
      have hdg : ‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ / Real.sqrt n ≤ δ₂ :=
        hdist.trans (min_le_right _ _)
      have hL := hg.1
      have hterm1 : opNormInfToTwo G D g * norm2n (fun i => e₁.eval G D g i - e₁.eval G D g' i) ≤
          ε ^ 2 / (4 * R) := by
        calc _ ≤ Cρ * ε₁ := mul_le_mul hL hdx2 (norm2n_nonneg _) (by linarith)
          _ = ε ^ 2 / (4 * R) := by simp only [hε₁_def]; field_simp
      have hterm2 : Real.sqrt 2 * (‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ / Real.sqrt n) *
          norm2n (e₁.eval G D g') ≤ ε ^ 2 / (4 * R) := by
        calc _ ≤ Real.sqrt 2 * δ₂ * Cρ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdg (Real.sqrt_nonneg _)) hx'2
                (norm2n_nonneg _) (by positivity)
          _ = ε ^ 2 / (4 * R) := by
              simp only [hδ₂_def]
              have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
              field_simp [hs2]
      change norm1n (fun i => (disorderMatrix G D g).mulVec (e₁.eval G D g) i -
        (disorderMatrix G D g').mulVec (e₁.eval G D g') i) ≤ _
      have hsum_eq : ε ^ 2 / (4 * R) + ε ^ 2 / (4 * R) = ε ^ 2 / (2 * R) := by ring
      linarith
    -- Interpolation: `‖y‖_{2,n}² ≤ R * ‖y‖_{1,n} + (16 Cρ⁴) / R² ≤ ε² / 2 + ε² / 2 = ε²`
    have hsq_le : norm2n y ^ 2 ≤ ε ^ 2 := by
      unfold norm2n
      rw [Real.sq_sqrt (by positivity)]
      have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, y i ^ 2 ≤
          R * norm1n y + ((n : ℝ)⁻¹ * ∑ i : Fin n, y i ^ 4) / R ^ 2 := by
        unfold norm1n
        have h1 : ∑ i : Fin n, y i ^ 2 ≤ ∑ i : Fin n, (R * |y i| + y i ^ 4 / R ^ 2) :=
          Finset.sum_le_sum fun i _ => sq_le_mul_abs_add_pow_four_div hRpos
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hnpos.le)
        linarith [show (n : ℝ)⁻¹ * (R * ∑ i : Fin n, |y i| + (∑ i : Fin n, y i ^ 4) / R ^ 2) =
          R * ((n : ℝ)⁻¹ * ∑ i : Fin n, |y i|) + ((n : ℝ)⁻¹ * ∑ i : Fin n, y i ^ 4) / R ^ 2 by ring]
      have hp1 : R * norm1n y ≤ ε ^ 2 / 2 := by
        calc R * norm1n y ≤ R * (ε ^ 2 / (2 * R)) := mul_le_mul_of_nonneg_left hy1 hRpos.le
          _ = ε ^ 2 / 2 := by field_simp
      have hp2 : ((n : ℝ)⁻¹ * ∑ i : Fin n, y i ^ 4) / R ^ 2 ≤ ε ^ 2 / 2 := by
        calc _ ≤ (16 * Cρ ^ 4) / R ^ 2 := div_le_div_of_nonneg_right hy4 (sq_nonneg R)
          _ ≤ ε ^ 2 / 2 := by
              rw [div_le_div_iff₀ (sq_pos_of_pos hRpos) (by norm_num)]
              have := (div_le_iff₀ (sq_pos_of_pos hε)).mp hR2_ge
              linarith
      linarith
    nlinarith [norm2n_nonneg y]
  | mul e₁ e₂ ih₁ ih₂ =>
    intro ε hε
    have hsub₁ : ∀ e' ∈ e₁.subterms, e' ∈ S := fun e' he' =>
      hsub e' (by simp [HistTerm.subterms, he'])
    have hsub₂ : ∀ e' ∈ e₂.subterms, e' ∈ S := fun e' he' =>
      hsub e' (by simp [HistTerm.subterms, he'])
    have hmemM : e₁.mul e₂ ∈ S := hsub (e₁.mul e₂) (HistTerm.mem_subterms_self _)
    have hmem₁ : e₁ ∈ S := hsub₁ e₁ (HistTerm.mem_subterms_self _)
    have hmem₂ : e₂ ∈ S := hsub₂ e₂ (HistTerm.mem_subterms_self _)
    -- Box cutoff `R` so outside-box error `≤ 8 * Cρ⁴ / R² ≤ ε² / 2`
    set R : ℝ := Real.sqrt (16 * Cρ ^ 4 / ε ^ 2) + 1 with hR_def
    have hRpos : 0 < R := by positivity
    have hR2_ge : 16 * Cρ ^ 4 / ε ^ 2 ≤ R ^ 2 := by
      have h1 : Real.sqrt (16 * Cρ ^ 4 / ε ^ 2) ≤ R := by linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    set ε' : ℝ := ε / (2 * Real.sqrt 2 * R) with hε'_def
    have hε' : 0 < ε' := by positivity
    obtain ⟨δ₁, hδ₁, h1⟩ := ih₁ hsub₁ ε' hε'
    obtain ⟨δ₂, hδ₂, h2⟩ := ih₂ hsub₂ ε' hε'
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun D n G _ hD hn hreg g g' hg hg' hdist => ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    let x : Fin n → ℝ := e₁.eval G D g
    let y : Fin n → ℝ := e₂.eval G D g
    let x' : Fin n → ℝ := e₁.eval G D g'
    let y' : Fin n → ℝ := e₂.eval G D g'
    let d : Fin n → ℝ := fun i => x i * y i - x' i * y' i
    let Bbad : Finset (Fin n) := Finset.univ.filter fun i =>
      R < |x i| ∨ R < |y i| ∨ R < |x' i| ∨ R < |y' i|
    -- Inside `Bbadᶜ`: `|x_i|, |y_i|, |x'_i|, |y'_i| ≤ R`, so `d_i² ≤ 2 R² ((x_i - x'_i)² + (y_i - y'_i)²)`
    have hin : (n : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (fun i =>
        ¬ (R < |x i| ∨ R < |y i| ∨ R < |x' i| ∨ R < |y' i|)), d i ^ 2 ≤ ε ^ 2 / 2 := by
      have hpt : ∀ i ∈ Finset.univ.filter (fun i =>
          ¬ (R < |x i| ∨ R < |y i| ∨ R < |x' i| ∨ R < |y' i|)),
          d i ^ 2 ≤ 2 * R ^ 2 * ((x i - x' i) ^ 2 + (y i - y' i) ^ 2) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hi
        obtain ⟨hx, hy, hx', hy'⟩ := hi
        have hsplit : d i = (x i - x' i) * y i + x' i * (y i - y' i) := by dsimp only [d]; ring
        have h1' : ((x i - x' i) * y i) ^ 2 ≤ R ^ 2 * (x i - x' i) ^ 2 := by
          rw [mul_pow, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith [sq_abs (y i), abs_nonneg (y i)]
        have h2' : (x' i * (y i - y' i)) ^ 2 ≤ R ^ 2 * (y i - y' i) ^ 2 := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith [sq_abs (x' i), abs_nonneg (x' i)]
        rw [hsplit]
        nlinarith [sq_nonneg ((x i - x' i) * y i - x' i * (y i - y' i))]
      have hx_err : norm2n (fun i => x i - x' i) ≤ ε' :=
        h1 D n G hD hn hreg g g' hg hg' (hdist.trans (min_le_left _ _))
      have hy_err : norm2n (fun i => y i - y' i) ≤ ε' :=
        h2 D n G hD hn hreg g g' hg hg' (hdist.trans (min_le_right _ _))
      have hx_sq : (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - x' i) ^ 2 ≤ ε' ^ 2 := by
        have := pow_le_pow_left₀ (norm2n_nonneg _) hx_err 2
        unfold norm2n at this; rwa [Real.sq_sqrt (by positivity)] at this
      have hy_sq : (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - y' i) ^ 2 ≤ ε' ^ 2 := by
        have := pow_le_pow_left₀ (norm2n_nonneg _) hy_err 2
        unfold norm2n at this; rwa [Real.sq_sqrt (by positivity)] at this
      calc (n : ℝ)⁻¹ * ∑ i ∈ _, d i ^ 2
          ≤ (n : ℝ)⁻¹ * ∑ i ∈ _, (2 * R ^ 2 * ((x i - x' i) ^ 2 + (y i - y' i) ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (2 * R ^ 2 * ((x i - x' i) ^ 2 + (y i - y' i) ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity)
              (by positivity)
        _ = 2 * R ^ 2 * (((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - x' i) ^ 2) +
            ((n : ℝ)⁻¹ * ∑ i : Fin n, (y i - y' i) ^ 2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
        _ ≤ 2 * R ^ 2 * (ε' ^ 2 + ε' ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hx_sq hy_sq) (by positivity)
        _ = ε ^ 2 / 2 := by
            simp only [hε'_def, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            field_simp; ring
    -- Outside box `Bbad`: Markov gives `|Bbad| / n ≤ 4 Cρ⁴ / R⁴`, Cauchy–Schwarz gives `≤ 8 Cρ⁴ / R² ≤ ε² / 2`
    have hout : (n : ℝ)⁻¹ * ∑ i ∈ Bbad, d i ^ 2 ≤ ε ^ 2 / 2 := by
      have hcard_bd : (n : ℝ)⁻¹ * (Bbad.card : ℝ) ≤ 4 * Cρ ^ 4 / R ^ 4 := by
        have hpt : ∀ i ∈ Bbad, R ^ 4 ≤ x i ^ 4 + y i ^ 4 + x' i ^ 4 + y' i ^ 4 := by
          intro i hi
          simp only [Bbad, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hpow4 : ∀ u : ℝ, R < |u| → R ^ 4 ≤ u ^ 4 := fun u hu => by
            have h1 : R ^ 4 ≤ |u| ^ 4 := pow_le_pow_left₀ hRpos.le hu.le 4
            have h2 : |u| ^ 4 = u ^ 4 := by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
            linarith
          have hx4 : 0 ≤ x i ^ 4 := Even.pow_nonneg ⟨2, rfl⟩ _
          have hy4 : 0 ≤ y i ^ 4 := Even.pow_nonneg ⟨2, rfl⟩ _
          have hx'4 : 0 ≤ x' i ^ 4 := Even.pow_nonneg ⟨2, rfl⟩ _
          have hy'4 : 0 ≤ y' i ^ 4 := Even.pow_nonneg ⟨2, rfl⟩ _
          rcases hi with h | h | h | h
          · linarith [hpow4 (x i) h]
          · linarith [hpow4 (y i) h]
          · linarith [hpow4 (x' i) h]
          · linarith [hpow4 (y' i) h]
        have hsum : (Bbad.card : ℝ) * R ^ 4 ≤
            ∑ i : Fin n, (x i ^ 4 + y i ^ 4 + x' i ^ 4 + y' i ^ 4) := by
          calc (Bbad.card : ℝ) * R ^ 4 = ∑ _i ∈ Bbad, R ^ 4 := by simp
            _ ≤ ∑ i ∈ Bbad, (x i ^ 4 + y i ^ 4 + x' i ^ 4 + y' i ^ 4) := Finset.sum_le_sum hpt
            _ ≤ ∑ i : Fin n, (x i ^ 4 + y i ^ 4 + x' i ^ 4 + y' i ^ 4) :=
                Finset.sum_le_univ_sum_of_nonneg fun i =>
                  add_nonneg (add_nonneg (add_nonneg (Even.pow_nonneg ⟨2, rfl⟩ _)
                    (Even.pow_nonneg ⟨2, rfl⟩ _)) (Even.pow_nonneg ⟨2, rfl⟩ _))
                    (Even.pow_nonneg ⟨2, rfl⟩ _)
        rw [le_div_iff₀ (pow_pos hRpos 4)]
        have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hnpos.le)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
        have hx4 := hg.2 e₁ hmem₁; have hy4 := hg.2 e₂ hmem₂
        have hx'4 := hg'.2 e₁ hmem₁; have hy'4 := hg'.2 e₂ hmem₂
        linarith
      have hd4 : (n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 4 ≤ 16 * Cρ ^ 4 := by
        have hpt : ∀ i : Fin n, d i ^ 4 ≤ 8 * ((x i * y i) ^ 4 + (x' i * y' i) ^ 4) := by
          intro i
          have hsq : d i ^ 2 ≤ 2 * ((x i * y i) ^ 2 + (x' i * y' i) ^ 2) := by
            dsimp only [d]; nlinarith [sq_nonneg (x i * y i + x' i * y' i)]
          have h4a : d i ^ 4 ≤ (2 * ((x i * y i) ^ 2 + (x' i * y' i) ^ 2)) ^ 2 := by
            have := pow_le_pow_left₀ (sq_nonneg (d i)) hsq 2
            simpa [← pow_mul] using this
          have h4b : ((x i * y i) ^ 2 + (x' i * y' i) ^ 2) ^ 2 ≤
              2 * ((x i * y i) ^ 4 + (x' i * y' i) ^ 4) := by
            nlinarith [sq_nonneg ((x i * y i) ^ 2 - (x' i * y' i) ^ 2)]
          nlinarith
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 4
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, 8 * ((x i * y i) ^ 4 + (x' i * y' i) ^ 4) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i) (by positivity)
          _ = 8 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((e₁.mul e₂).eval G D g i) ^ 4 +
              (n : ℝ)⁻¹ * ∑ i : Fin n, ((e₁.mul e₂).eval G D g' i) ^ 4) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
              simp only [x, y, x', y', HistTerm.eval]; ring
          _ ≤ 8 * (Cρ ^ 4 + Cρ ^ 4) := by
              have := hg.2 (e₁.mul e₂) hmemM; have := hg'.2 (e₁.mul e₂) hmemM; linarith
          _ = 16 * Cρ ^ 4 := by ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Bbad (fun _ => (1 : ℝ)) (fun i => d i ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hpow4_eq : ∀ i : Fin n, (d i ^ 2) ^ 2 = d i ^ 4 := fun i => by ring
      simp_rw [hpow4_eq] at hcs
      have hsq : ((n : ℝ)⁻¹ * ∑ i ∈ Bbad, d i ^ 2) ^ 2 ≤ (8 * Cρ ^ 4 / R ^ 2) ^ 2 := by
        calc ((n : ℝ)⁻¹ * ∑ i ∈ Bbad, d i ^ 2) ^ 2
            = ((n : ℝ)⁻¹) ^ 2 * (∑ i ∈ Bbad, d i ^ 2) ^ 2 := mul_pow _ _ 2
          _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((Bbad.card : ℝ) * ∑ i ∈ Bbad, d i ^ 4) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((Bbad.card : ℝ) * ∑ i : Fin n, d i ^ 4) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Finset.sum_le_univ_sum_of_nonneg fun _ => Even.pow_nonneg ⟨2, rfl⟩ _)
                (Nat.cast_nonneg _)) (by positivity)
          _ = ((n : ℝ)⁻¹ * (Bbad.card : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, d i ^ 4) := by ring
          _ ≤ (4 * Cρ ^ 4 / R ^ 4) * (16 * Cρ ^ 4) :=
              mul_le_mul hcard_bd hd4 (by positivity) (by positivity)
          _ = (8 * Cρ ^ 4 / R ^ 2) ^ 2 := by ring
      have hle1 : (n : ℝ)⁻¹ * ∑ i ∈ Bbad, d i ^ 2 ≤ 8 * Cρ ^ 4 / R ^ 2 :=
        le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
      have hle2 : 8 * Cρ ^ 4 / R ^ 2 ≤ ε ^ 2 / 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hRpos) (by norm_num)]
        have := (div_le_iff₀ (sq_pos_of_pos hε)).mp hR2_ge
        linarith
      exact hle1.trans hle2
    have hsq_tot : norm2n d ^ 2 ≤ ε ^ 2 := by
      unfold norm2n
      rw [Real.sq_sqrt (by positivity),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i => R < |x i| ∨ R < |y i| ∨ R < |x' i| ∨ R < |y' i|),
        mul_add]
      linarith
    change norm2n d ≤ ε
    exact le_of_pow_le_pow_left₀ two_ne_zero hε.le hsq_tot

/-! ## Modulus of `A_r(g)` on `𝒢`, McShane–Whitney extension, and Lemma A.4 -/

/-- Uniform modulus of continuity of `A_r(g)` on `goodEvent G D Cρ R.allSubterms`, independent of
`G, D, n` and of `r ∈ [a, a + c b₀]^n`. -/
theorem functionalA_modulus_on_goodEvent
    (R : PolyRecursion) (θ : (Fin R.K → ℝ) → ℝ) (A : Matrix (Fin R.K) (Fin R.K) ℝ)
    (hθ_cont : Continuous θ) (hθ_range : ∀ x, θ x ∈ Set.Ioo (-1 : ℝ) 1)
    (Υ : ℝ → ℝ → ℝ) {a b M : ℝ} (hab : a ≤ b) (hMpos : 0 < M)
    (hΥ_cont : ContinuousOn (fun p : ℝ × ℝ => Υ p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a b))
    (hΥ_bd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ r ∈ Set.Icc a b, |Υ s r| ≤ M / 2)
    {Cρ : ℝ} (hCρ : 1 ≤ Cρ) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ D → 1 ≤ n → G.IsRegularOfDegree D →
        ∀ r : Fin n → ℝ, (∀ i, r i ∈ Set.Icc a b) →
        ∀ g g' : Pairs n → ℝ,
          g ∈ goodEvent G D Cρ R.allSubterms → g' ∈ goodEvent G D Cρ R.allSubterms →
          ‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ / Real.sqrt n ≤ δ →
          |functionalA R θ A Υ G D r g - functionalA R θ A Υ G D r g'| ≤ η := by
  intro η hη
  -- Choose cube radius `rad` so fraction of coordinates outside `[-rad, rad]^K` is `≤ η / (8 M)`
  set rad : ℝ := Real.sqrt (Real.sqrt (16 * M * (R.K : ℝ) * Cρ ^ 4 / η)) + 1 with hrad_def
  have hrad_pos : 0 < rad := by positivity
  have hrad4 : 16 * M * (R.K : ℝ) * Cρ ^ 4 / η ≤ rad ^ 4 := by
    have h1 : Real.sqrt (Real.sqrt (16 * M * (R.K : ℝ) * Cρ ^ 4 / η)) ≤ rad := by linarith
    have h2 : Real.sqrt (16 * M * (R.K : ℝ) * Cρ ^ 4 / η) ≤ rad ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (Real.sqrt_nonneg _)] at this
    have h3 : 16 * M * (R.K : ℝ) * Cρ ^ 4 / η ≤ (rad ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rwa [Real.sq_sqrt (by positivity)] at this
    linarith [show (rad ^ 2) ^ 2 = rad ^ 4 by ring]
  -- Uniform continuity of `(u, r) ↦ Υ(θ(u), r)` on compact `[-rad, rad]^K × [a, b]`
  let Kbox : Set (Fin R.K → ℝ) := Set.univ.pi fun _ => Set.Icc (-rad) rad
  have hKcomp : IsCompact (Kbox ×ˢ Set.Icc a b) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hF_cont : ContinuousOn (fun p : (Fin R.K → ℝ) × ℝ => Υ (θ p.1) p.2) (Kbox ×ˢ Set.Icc a b) := by
    have hmap : ContinuousOn (fun p : (Fin R.K → ℝ) × ℝ => (θ p.1, p.2)) (Kbox ×ˢ Set.Icc a b) :=
      ((hθ_cont.comp continuous_fst).prodMk continuous_snd).continuousOn
    refine hΥ_cont.comp hmap fun p hp => ?_
    exact ⟨⟨(hθ_range p.1).1.le, (hθ_range p.1).2.le⟩, hp.2⟩
  have hF_uc := hKcomp.uniformContinuousOn_of_continuous hF_cont
  rw [Metric.uniformContinuousOn_iff] at hF_uc
  obtain ⟨γ, hγpos, hγ⟩ := hF_uc (η / 2) (half_pos hη)
  -- Make each coordinate `uTerm t` satisfy `‖u^(t)(g) - u^(t)(g')‖_{2,n} ≤ ε_t`
  set εt : ℝ := Real.sqrt (η * γ ^ 2 / (8 * M * (R.K : ℝ))) with hεt_def
  have hKpos : (0 : ℝ) < R.K := by exact_mod_cast (by have := R.hK; omega : 0 < R.K)
  have hεt_pos : 0 < εt := Real.sqrt_pos.mpr (by positivity)
  have hmod_t : ∀ t : Fin R.K, ∃ δt : ℝ, 0 < δt ∧
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ D → 1 ≤ n → G.IsRegularOfDegree D →
        ∀ g g' : Pairs n → ℝ,
          g ∈ goodEvent G D Cρ R.allSubterms → g' ∈ goodEvent G D Cρ R.allSubterms →
          ‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ / Real.sqrt n ≤ δt →
          norm2n (fun i => (R.uTerm t).eval G D g i - (R.uTerm t).eval G D g' i) ≤ εt := by
    intro t
    refine histTerm_modulus_on_goodEvent (R.uTerm t) R.allSubterms ?_ hCρ εt hεt_pos
    intro e' he'
    unfold PolyRecursion.allSubterms
    exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t, he'⟩
  choose δt hδt_pos hδt using hmod_t
  have hKnonempty : (Finset.univ : Finset (Fin R.K)).Nonempty :=
    ⟨⟨0, by have := R.hK; omega⟩, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hKnonempty δt
  have hδpos : 0 < δ := (Finset.lt_inf'_iff hKnonempty).mpr fun t _ => hδt_pos t
  refine ⟨δ, hδpos, fun D n G _ hD hn hreg r hr g g' hg hg' hdist => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  -- Simplify difference: the expectation terms cancel!
  have hdiff_eq : functionalA R θ A Υ G D r g - functionalA R θ A Υ G D r g' =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Υ (θ (R.eval G D g i)) (r i) - Υ (θ (R.eval G D g' i)) (r i)) := by
    unfold functionalA
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
  -- Split sites into good sites (in `Kbox` and `dist < γ`) vs bad sites
  let Bad : Finset (Fin n) := Finset.univ.filter fun i =>
    (∃ t : Fin R.K, rad < |R.eval G D g i t| ∨ rad < |R.eval G D g' i t|) ∨
    (∃ t : Fin R.K, γ ≤ |R.eval G D g i t - R.eval G D g' i t|)
  have hgood_pt : ∀ i ∈ Finset.univ.filter (fun i => i ∉ Bad),
      |Υ (θ (R.eval G D g i)) (r i) - Υ (θ (R.eval G D g' i)) (r i)| ≤ η / 2 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad, not_or, not_exists,
      not_le, not_lt] at hi
    obtain ⟨hbox, hclose⟩ := hi
    have hmem1 : (R.eval G D g i, r i) ∈ Kbox ×ˢ Set.Icc a b := by
      refine ⟨fun t _ => ?_, hr i⟩
      exact abs_le.mp (hbox t).1
    have hmem2 : (R.eval G D g' i, r i) ∈ Kbox ×ˢ Set.Icc a b := by
      refine ⟨fun t _ => ?_, hr i⟩
      exact abs_le.mp (hbox t).2
    have hdist_p : dist (R.eval G D g i, r i) (R.eval G D g' i, r i) < γ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_pi_lt_iff hγpos]
      intro t
      rw [Real.dist_eq]
      exact hclose t
    have := hγ _ hmem1 _ hmem2 hdist_p
    exact (Real.dist_eq _ _ ▸ this).le
  have hbad_pt : ∀ i ∈ Bad,
      |Υ (θ (R.eval G D g i)) (r i) - Υ (θ (R.eval G D g' i)) (r i)| ≤ M := by
    intro i _
    have h1 := hΥ_bd (θ (R.eval G D g i)) ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ (r i) (hr i)
    have h2 := hΥ_bd (θ (R.eval G D g' i)) ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ (r i) (hr i)
    calc _ ≤ |Υ (θ (R.eval G D g i)) (r i)| + |Υ (θ (R.eval G D g' i)) (r i)| := abs_sub _ _
      _ ≤ M / 2 + M / 2 := add_le_add h1 h2
      _ = M := add_halves M
  -- Bound `|Bad| / n ≤ η / (2 M)` via 4th-moment + L² Markov
  have hbad_card : (n : ℝ)⁻¹ * (Bad.card : ℝ) ≤ η / (2 * M) := by
    let Bad1 : Finset (Fin n) := Finset.univ.filter fun i =>
      ∃ t : Fin R.K, rad < |R.eval G D g i t| ∨ rad < |R.eval G D g' i t|
    let Bad2 : Finset (Fin n) := Finset.univ.filter fun i =>
      ∃ t : Fin R.K, γ ≤ |R.eval G D g i t - R.eval G D g' i t|
    have hBsub : Bad ⊆ Bad1 ∪ Bad2 := by
      intro i hi; simp only [Bad, Bad1, Bad2, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hi ⊢; exact hi
    have hB1 : (n : ℝ)⁻¹ * (Bad1.card : ℝ) ≤ η / (4 * M) := by
      have hpt : ∀ i ∈ Bad1, rad ^ 4 ≤
          ∑ t : Fin R.K, ((R.uTerm t).eval G D g i ^ 4 + (R.uTerm t).eval G D g' i ^ 4) := by
        intro i hi
        simp only [Bad1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨t, ht⟩ := hi
        dsimp only [PolyRecursion.eval] at ht
        have hpow4 : ∀ u : ℝ, rad < |u| → rad ^ 4 ≤ u ^ 4 := fun u hu => by
          have h1 : rad ^ 4 ≤ |u| ^ 4 := pow_le_pow_left₀ hrad_pos.le hu.le 4
          have h2 : |u| ^ 4 = u ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
          linarith
        have ht_le : rad ^ 4 ≤ (R.uTerm t).eval G D g i ^ 4 + (R.uTerm t).eval G D g' i ^ 4 := by
          rcases ht with h | h
          · linarith [hpow4 _ h, Even.pow_nonneg (⟨2, rfl⟩ : Even 4) ((R.uTerm t).eval G D g' i)]
          · linarith [hpow4 _ h, Even.pow_nonneg (⟨2, rfl⟩ : Even 4) ((R.uTerm t).eval G D g i)]
        exact ht_le.trans (Finset.single_le_sum
          (f := fun t' : Fin R.K => (R.uTerm t').eval G D g i ^ 4 + (R.uTerm t').eval G D g' i ^ 4)
          (fun t' _ => add_nonneg (Even.pow_nonneg ⟨2, rfl⟩ _) (Even.pow_nonneg ⟨2, rfl⟩ _))
          (Finset.mem_univ t))
      have hsum : (n : ℝ)⁻¹ * ((Bad1.card : ℝ) * rad ^ 4) ≤ 2 * (R.K : ℝ) * Cρ ^ 4 := by
        calc (n : ℝ)⁻¹ * ((Bad1.card : ℝ) * rad ^ 4)
            = (n : ℝ)⁻¹ * ∑ _i ∈ Bad1, rad ^ 4 := by simp
          _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t : Fin R.K,
                ((R.uTerm t).eval G D g i ^ 4 + (R.uTerm t).eval G D g' i ^ 4) :=
              mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hpt).trans
                (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
                  add_nonneg (Even.pow_nonneg ⟨2, rfl⟩ _) (Even.pow_nonneg ⟨2, rfl⟩ _)))
                (by positivity)
          _ = ∑ t : Fin R.K, ((n : ℝ)⁻¹ * ∑ i : Fin n, (R.uTerm t).eval G D g i ^ 4 +
                (n : ℝ)⁻¹ * ∑ i : Fin n, (R.uTerm t).eval G D g' i ^ 4) := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by rw [Finset.sum_add_distrib, mul_add]
          _ ≤ ∑ _t : Fin R.K, (Cρ ^ 4 + Cρ ^ 4) := by
              refine Finset.sum_le_sum fun t _ => ?_
              have hmemt : R.uTerm t ∈ R.allSubterms :=
                List.mem_flatMap.mpr ⟨t, List.mem_finRange t, HistTerm.mem_subterms_self _⟩
              exact add_le_add (hg.2 _ hmemt) (hg'.2 _ hmemt)
          _ = 2 * (R.K : ℝ) * Cρ ^ 4 := by simp; ring
      have hrad4_pos : 0 < rad ^ 4 := pow_pos hrad_pos 4
      have h1 : (n : ℝ)⁻¹ * (Bad1.card : ℝ) ≤ 2 * (R.K : ℝ) * Cρ ^ 4 / rad ^ 4 := by
        rw [le_div_iff₀ hrad4_pos]; linarith
      have h2 : 2 * (R.K : ℝ) * Cρ ^ 4 / rad ^ 4 ≤ η / (4 * M) := by
        rw [div_le_div_iff₀ hrad4_pos (by positivity)]
        have := (div_le_iff₀ hη).mp hrad4
        nlinarith
      exact h1.trans h2
    have hB2 : (n : ℝ)⁻¹ * (Bad2.card : ℝ) ≤ η / (4 * M) := by
      have hpt : ∀ i ∈ Bad2, γ ^ 2 ≤
          ∑ t : Fin R.K, ((R.uTerm t).eval G D g i - (R.uTerm t).eval G D g' i) ^ 2 := by
        intro i hi
        simp only [Bad2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨t, ht⟩ := hi
        dsimp only [PolyRecursion.eval] at ht
        have hsq : γ ^ 2 ≤ ((R.uTerm t).eval G D g i - (R.uTerm t).eval G D g' i) ^ 2 := by
          nlinarith [sq_abs ((R.uTerm t).eval G D g i - (R.uTerm t).eval G D g' i)]
        exact hsq.trans (Finset.single_le_sum
          (f := fun t' : Fin R.K => ((R.uTerm t').eval G D g i - (R.uTerm t').eval G D g' i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ t))
      have hsum : (n : ℝ)⁻¹ * ((Bad2.card : ℝ) * γ ^ 2) ≤ (R.K : ℝ) * εt ^ 2 := by
        calc (n : ℝ)⁻¹ * ((Bad2.card : ℝ) * γ ^ 2)
            = (n : ℝ)⁻¹ * ∑ _i ∈ Bad2, γ ^ 2 := by simp
          _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t : Fin R.K,
                ((R.uTerm t).eval G D g i - (R.uTerm t).eval G D g' i) ^ 2 :=
              mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hpt).trans
                (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
                (by positivity)
          _ = ∑ t : Fin R.K, ((n : ℝ)⁻¹ * ∑ i : Fin n,
                ((R.uTerm t).eval G D g i - (R.uTerm t).eval G D g' i) ^ 2) := by
              rw [Finset.sum_comm, Finset.mul_sum]
          _ ≤ ∑ _t : Fin R.K, εt ^ 2 := by
              refine Finset.sum_le_sum fun t _ => ?_
              have hdt : ‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ / Real.sqrt n ≤ δt t :=
                hdist.trans (Finset.inf'_le δt (Finset.mem_univ t))
              have hn2 := hδt t D n G hD hn hreg g g' hg hg' hdt
              have hsq := pow_le_pow_left₀ (norm2n_nonneg _) hn2 2
              unfold norm2n at hsq; rwa [Real.sq_sqrt (by positivity)] at hsq
          _ = (R.K : ℝ) * εt ^ 2 := by simp
      have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγpos
      have h1 : (n : ℝ)⁻¹ * (Bad2.card : ℝ) ≤ (R.K : ℝ) * εt ^ 2 / γ ^ 2 := by
        rw [le_div_iff₀ hγ2]; linarith
      have h2 : (R.K : ℝ) * εt ^ 2 / γ ^ 2 = η / (8 * M) := by
        simp only [hεt_def, Real.sq_sqrt (by positivity : 0 ≤ η * γ ^ 2 / (8 * M * (R.K : ℝ)))]
        field_simp [hKpos.ne', hγ2.ne', hMpos.ne']
      have h84 : η / (8 * M) ≤ η / (4 * M) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hcard_le : (Bad.card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
      have : Bad.card ≤ Bad1.card + Bad2.card :=
        (Finset.card_le_card hBsub).trans (Finset.card_union_le Bad1 Bad2)
      exact_mod_cast this
    calc (n : ℝ)⁻¹ * (Bad.card : ℝ)
        ≤ (n : ℝ)⁻¹ * ((Bad1.card : ℝ) + (Bad2.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard_le (by positivity)
      _ = (n : ℝ)⁻¹ * (Bad1.card : ℝ) + (n : ℝ)⁻¹ * (Bad2.card : ℝ) := mul_add _ _ _
      _ ≤ η / (4 * M) + η / (4 * M) := add_le_add hB1 hB2
      _ = η / (2 * M) := by ring
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, (Υ (θ (R.eval G D g i)) (r i) - Υ (θ (R.eval G D g' i)) (r i))|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |Υ (θ (R.eval G D g i)) (r i) - Υ (θ (R.eval G D g' i)) (r i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = (n : ℝ)⁻¹ * (∑ i ∈ Finset.univ.filter (fun i => i ∈ Bad),
          |Υ (θ (R.eval G D g i)) (r i) - Υ (θ (R.eval G D g' i)) (r i)|) +
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.univ.filter (fun i => i ∉ Bad),
          |Υ (θ (R.eval G D g i)) (r i) - Υ (θ (R.eval G D g' i)) (r i)|) := by
        rw [← mul_add, Finset.sum_filter_add_sum_filter_not]
    _ ≤ (n : ℝ)⁻¹ * ((Bad.card : ℝ) * M) + (n : ℝ)⁻¹ * ((n : ℝ) * (η / 2)) := by
        have h1 : ∑ i ∈ Finset.univ.filter (fun i => i ∈ Bad),
            |Υ (θ (R.eval G D g i)) (r i) - Υ (θ (R.eval G D g' i)) (r i)| ≤
            (Bad.card : ℝ) * M := by
          have hfeq : Finset.univ.filter (fun i => i ∈ Bad) = Bad := by ext i; simp
          rw [hfeq]
          calc _ ≤ ∑ _i ∈ Bad, M := Finset.sum_le_sum hbad_pt
            _ = (Bad.card : ℝ) * M := by simp
        have h2 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ Bad),
            |Υ (θ (R.eval G D g i)) (r i) - Υ (θ (R.eval G D g' i)) (r i)| ≤
            (n : ℝ) * (η / 2) := by
          calc _ ≤ ∑ _i ∈ Finset.univ.filter (fun i => i ∉ Bad), (η / 2) :=
                Finset.sum_le_sum hgood_pt
            _ = ((Finset.univ.filter (fun i => i ∉ Bad)).card : ℝ) * (η / 2) := by simp
            _ ≤ (n : ℝ) * (η / 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = ((n : ℝ)⁻¹ * (Bad.card : ℝ)) * M + η / 2 := by field_simp
    _ ≤ (η / (2 * M)) * M + η / 2 := by linarith [mul_le_mul_of_nonneg_right hbad_card hMpos.le]
    _ = η := by field_simp; ring

/-! ## Clipped McShane–Whitney Lipschitz extension and concentration on `𝒢` -/

/-- Clipped McShane–Whitney Lipschitz inf-convolution of `f` from a nonempty set `Gset` with
Lipschitz slope `L > 0` and clipping bound `M > 0`. -/
noncomputable def mcShaneClip {ι : Type*} [Fintype ι]
    (Gset : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) (L M : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  clipInterval (-M) M (sInf {v : ℝ | ∃ y ∈ Gset, v = f y + L * ‖x - y‖})

theorem mcShaneClip_abs_le {ι : Type*} [Fintype ι]
    (Gset : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → ℝ) {L M : ℝ} (hM : 0 ≤ M)
    (x : EuclideanSpace ℝ ι) : |mcShaneClip Gset f L M x| ≤ M := by
  have h := clipInterval_mem (a := -M) (b := M)
    (x := sInf {v : ℝ | ∃ y ∈ Gset, v = f y + L * ‖x - y‖}) (by linarith)
  exact abs_le.mpr h

theorem mcShaneClip_lipschitz {ι : Type*} [Fintype ι]
    {Gset : Set (EuclideanSpace ℝ ι)} (hGne : Gset.Nonempty)
    {f : EuclideanSpace ℝ ι → ℝ} {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf_bd : ∀ y ∈ Gset, |f y| ≤ M) :
    LipschitzWith L.toNNReal (mcShaneClip Gset f L M) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x₁ x₂
  rw [Real.coe_toNNReal L hL, Real.dist_eq, dist_eq_norm]
  let S : EuclideanSpace ℝ ι → Set ℝ := fun x => {v : ℝ | ∃ y ∈ Gset, v = f y + L * ‖x - y‖}
  have hSne : ∀ x, (S x).Nonempty := fun x => by
    obtain ⟨y, hy⟩ := hGne; exact ⟨f y + L * ‖x - y‖, y, hy, rfl⟩
  have hSbdd : ∀ x, BddBelow (S x) := fun x => ⟨-M, by
    rintro v ⟨y, hy, rfl⟩
    have := (abs_le.mp (hf_bd y hy)).1
    have : 0 ≤ L * ‖x - y‖ := mul_nonneg hL (norm_nonneg _)
    linarith⟩
  have hinf_lip : |sInf (S x₁) - sInf (S x₂)| ≤ L * ‖x₁ - x₂‖ := by
    have hle : ∀ a b : EuclideanSpace ℝ ι, sInf (S a) ≤ sInf (S b) + L * ‖a - b‖ := by
      intro a b
      rw [← sub_le_iff_le_add]
      refine le_csInf (hSne b) ?_
      rintro v ⟨y, hy, rfl⟩
      rw [sub_le_iff_le_add]
      have h1 : sInf (S a) ≤ f y + L * ‖a - y‖ := csInf_le (hSbdd a) ⟨y, hy, rfl⟩
      have htri : ‖a - y‖ ≤ ‖a - b‖ + ‖b - y‖ := by
        have : a - y = (a - b) + (b - y) := by abel
        rw [this]; exact norm_add_le _ _
      nlinarith
    rw [abs_le]
    have h1 := hle x₁ x₂
    have h2 := hle x₂ x₁
    rw [norm_sub_rev x₂ x₁] at h2
    constructor <;> linarith
  exact (abs_clipInterval_sub_le (-M) M (sInf (S x₁)) (sInf (S x₂))).trans hinf_lip

theorem mcShaneClip_close_on_set {ι : Type*} [Fintype ι]
    {Gset : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ} {L M δ η : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hf_bd : ∀ y ∈ Gset, |f y| ≤ M)
    (hmod : ∀ x ∈ Gset, ∀ y ∈ Gset, ‖x - y‖ ≤ δ → |f x - f y| ≤ η)
    (hL_ge : 2 * M / δ ≤ L)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Gset) :
    |mcShaneClip Gset f L M x - f x| ≤ η := by
  let S : Set ℝ := {v : ℝ | ∃ y ∈ Gset, v = f y + L * ‖x - y‖}
  have hSne : S.Nonempty := ⟨f x, x, hx, by simp⟩
  have hSbdd : BddBelow S := ⟨-M, by
    rintro v ⟨y, hy, rfl⟩
    have := (abs_le.mp (hf_bd y hy)).1
    have : 0 ≤ L * ‖x - y‖ := mul_nonneg hL (norm_nonneg _)
    linarith⟩
  have hinf_le : sInf S ≤ f x := csInf_le hSbdd ⟨x, hx, by simp⟩
  have hinf_ge : f x - η ≤ sInf S := by
    refine le_csInf hSne ?_
    rintro v ⟨y, hy, rfl⟩
    by_cases hnear : ‖x - y‖ ≤ δ
    · have h1 := (abs_le.mp (hmod x hx y hy hnear)).2
      have h2 : 0 ≤ L * ‖x - y‖ := mul_nonneg hL (norm_nonneg _)
      linarith
    · push Not at hnear
      have h1 : 2 * M ≤ L * ‖x - y‖ := by
        have h2 : 2 * M / δ * δ ≤ L * ‖x - y‖ :=
          mul_le_mul hL_ge hnear.le hδ.le hL
        field_simp [hδ.ne'] at h2; linarith
      have hfx := (abs_le.mp (hf_bd x hx)).2
      have hfy := (abs_le.mp (hf_bd y hy)).1
      linarith
  have hfx_mem : f x ∈ Set.Icc (-M) M := abs_le.mp (hf_bd x hx)
  have hclip_eq : clipInterval (-M) M (f x) = f x := clipInterval_of_mem hfx_mem
  have h1 : |mcShaneClip Gset f L M x - f x| ≤ |sInf S - f x| := by
    calc |mcShaneClip Gset f L M x - f x|
        = |clipInterval (-M) M (sInf S) - clipInterval (-M) M (f x)| := by
            unfold mcShaneClip; rw [hclip_eq]
      _ ≤ |sInf S - f x| := abs_clipInterval_sub_le (-M) M (sInf S) (f x)
  have h2 : |sInf S - f x| ≤ η := by rw [abs_le]; constructor <;> linarith
  exact h1.trans h2

/-- Every finite simple `D`-regular graph on `n ≥ 1` vertices has `D + 1 ≤ n`. -/
theorem degree_add_one_le_card_of_regular {n D : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree D) :
    D + 1 ≤ n := by
  let v₀ : Fin n := ⟨0, by omega⟩
  have hnot : v₀ ∉ G.neighborFinset v₀ := by
    simp [SimpleGraph.mem_neighborFinset]
  have hcard : (insert v₀ (G.neighborFinset v₀)).card = D + 1 := by
    rw [Finset.card_insert_of_notMem hnot, SimpleGraph.card_neighborFinset_eq_degree, hreg v₀]
  have hle : (insert v₀ (G.neighborFinset v₀)).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Deterministic expectation bound for `A_r(g)`: uniformly over all `G ∈ G_D`, `n ≥ 1`, and
all deterministic `r ∈ [a, b]^n`, `|E[A_r]| → 0` as `D → ∞`. -/
theorem functionalA_mean_uniform
    (R : PolyRecursion) (θ : (Fin R.K → ℝ) → ℝ) (A : Matrix (Fin R.K) (Fin R.K) ℝ)
    (hθ_cont : Continuous θ) (hθ_range : ∀ x, θ x ∈ Set.Ioo (-1 : ℝ) 1)
    (hSE : ∀ P : MvPolynomial (Fin R.K) ℝ,
      Tendsto (fun D : ℕ =>
        ∫ g, MvPolynomial.eval
            (R.eval (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩) P
          ∂(stdGaussian (Pairs (2 ^ D))))
        atTop (𝓝 (∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K)))))
    (Υ : ℝ → ℝ → ℝ) {a b LΥ M : ℝ} (hab : a ≤ b) (hLΥ : 0 ≤ LΥ)
    (hΥ_cont : ContinuousOn (fun p : ℝ × ℝ => Υ p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a b))
    (hΥ_lip : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ r₁ ∈ Set.Icc a b, ∀ r₂ ∈ Set.Icc a b,
      |Υ s r₁ - Υ s r₂| ≤ LΥ * |r₁ - r₂|)
    (hΥ_bd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ r ∈ Set.Icc a b, |Υ s r| ≤ M) :
    ∀ η : ℝ, 0 < η → ∃ D₀ : ℕ,
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        D₀ ≤ D → 1 ≤ n → G.IsRegularOfDegree D →
        ∀ r : Fin n → ℝ, (∀ i, r i ∈ Set.Icc a b) →
        |∫ g, functionalA R θ A Υ G D r g ∂(stdGaussian (Pairs n))| ≤ η := by
  intro η hη
  -- Build finite grid on `[a, b]` of mesh `δ_grid` with `2 * LΥ * δ_grid ≤ η / 2`
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (LΥ + 1) * (b - a + 1) / η)
  have hNpos : 0 < N := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := by omega
    rw [hN0] at hN; norm_num at hN
    have : 0 < 4 * (LΥ + 1) * (b - a + 1) / η := by positivity
    linarith
  let grid : Fin (N + 1) → ℝ := fun k => a + (k.val : ℝ) / (N : ℝ) * (b - a)
  have hgrid_mem : ∀ k : Fin (N + 1), grid k ∈ Set.Icc a b := by
    intro k
    have hkN : (k.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hfrac0 : 0 ≤ (k.val : ℝ) / (N : ℝ) := by positivity
    have hfrac1 : (k.val : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNposR).mpr hkN
    refine ⟨by dsimp only [grid]; nlinarith, by dsimp only [grid]; nlinarith⟩
  have hgrid_cov : ∀ s ∈ Set.Icc a b, ∃ k : Fin (N + 1), |s - grid k| ≤ (b - a) / (N : ℝ) := by
    intro s hs
    have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
    by_cases hba : b = a
    · have hsa : s = a := le_antisymm (hba ▸ hs.2) hs.1
      refine ⟨⟨0, Nat.succ_pos N⟩, by simp [grid, hba, hsa]⟩
    · have hba_pos : 0 < b - a := by have : a < b := lt_of_le_of_ne hab (Ne.symm hba); linarith
      let t := (s - a) / (b - a) * (N : ℝ)
      have ht0 : 0 ≤ t := mul_nonneg (div_nonneg (by linarith [hs.1]) hba_pos.le) hNposR.le
      have htN : t ≤ (N : ℝ) := by
        have h1 : (s - a) / (b - a) ≤ 1 := (div_le_one hba_pos).mpr (by linarith [hs.2])
        nlinarith
      let kNat : ℕ := ⌊t⌋₊
      have hk_le : kNat ≤ N := Nat.floor_le_of_le htN
      refine ⟨⟨kNat, Nat.lt_succ_of_le hk_le⟩, ?_⟩
      have hfl1 : (kNat : ℝ) ≤ t := Nat.floor_le ht0
      have hfl2 : t < (kNat : ℝ) + 1 := Nat.lt_floor_add_one t
      have hdiff : s - grid ⟨kNat, Nat.lt_succ_of_le hk_le⟩ =
          (t - (kNat : ℝ)) * ((b - a) / (N : ℝ)) := by
        simp only [grid, t]
        field_simp [hNposR.ne', hba_pos.ne']
        ring
      rw [hdiff, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
      nlinarith [div_nonneg hba_pos.le hNposR.le]
  have hDk : ∀ k : Fin (N + 1), ∃ Dk : ℕ,
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        Dk ≤ D → 1 ≤ n → G.IsRegularOfDegree D → ∀ i : Fin n,
        |∫ g, Υ (θ (R.eval G D g i)) (grid k) ∂(stdGaussian (Pairs n)) -
          ∫ z, Υ (θ (A.mulVec z)) (grid k) ∂(stdGaussian (Fin R.K))| ≤ η / 2 := by
    intro k
    have hcont_k : Continuous (fun x : Fin R.K → ℝ => Υ (θ x) (grid k)) := by
      have h1 : Continuous (fun x : Fin R.K → ℝ => (θ x, grid k)) := hθ_cont.prodMk continuous_const
      exact hΥ_cont.comp_continuous h1 fun x =>
        ⟨⟨(hθ_range x).1.le, (hθ_range x).2.le⟩, hgrid_mem k⟩
    exact tendsto_expectation_boundedContinuous_uniform R A hSE (fun x => Υ (θ x) (grid k))
      hcont_k ⟨M, fun x => hΥ_bd _ ⟨(hθ_range x).1.le, (hθ_range x).2.le⟩ _ (hgrid_mem k)⟩
      (η / 2) (half_pos hη)
  choose Dk hDk using hDk
  let D₀ : ℕ := Finset.univ.sup' ⟨⟨0, Nat.succ_pos N⟩, Finset.mem_univ _⟩ Dk
  refine ⟨D₀, fun D n G _ hD hn hreg r hr => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hint_i : ∀ i : Fin n, Integrable (fun g =>
      Υ (θ (R.eval G D g i)) (r i) - ∫ z, Υ (θ (A.mulVec z)) (r i) ∂(stdGaussian (Fin R.K)))
      (stdGaussian (Pairs n)) := by
    intro i
    have hcont : Continuous (fun g => Υ (θ (R.eval G D g i)) (r i)) :=
      hΥ_cont.comp_continuous ((hθ_cont.comp (R.continuous_eval G D i)).prodMk continuous_const)
        fun g => ⟨⟨(hθ_range _).1.le, (hθ_range _).2.le⟩, hr i⟩
    exact (Integrable.of_bound hcont.aestronglyMeasurable M (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs]; exact hΥ_bd _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hr i))).sub
      (integrable_const _)
  unfold functionalA
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint_i i, abs_mul,
    abs_of_pos (inv_pos.mpr hnpos)]
  have hterm_i : ∀ i : Fin n,
      |∫ g, (Υ (θ (R.eval G D g i)) (r i) -
          ∫ z, Υ (θ (A.mulVec z)) (r i) ∂(stdGaussian (Fin R.K))) ∂(stdGaussian (Pairs n))| ≤ η := by
    intro i
    obtain ⟨k, hk⟩ := hgrid_cov (r i) (hr i)
    have hcont_r : Continuous (fun g => Υ (θ (R.eval G D g i)) (r i)) :=
      hΥ_cont.comp_continuous ((hθ_cont.comp (R.continuous_eval G D i)).prodMk continuous_const)
        fun g => ⟨⟨(hθ_range _).1.le, (hθ_range _).2.le⟩, hr i⟩
    have hcont_k : Continuous (fun g => Υ (θ (R.eval G D g i)) (grid k)) :=
      hΥ_cont.comp_continuous ((hθ_cont.comp (R.continuous_eval G D i)).prodMk continuous_const)
        fun g => ⟨⟨(hθ_range _).1.le, (hθ_range _).2.le⟩, hgrid_mem k⟩
    have hint_r : Integrable (fun g => Υ (θ (R.eval G D g i)) (r i)) (stdGaussian (Pairs n)) :=
      Integrable.of_bound hcont_r.aestronglyMeasurable M (ae_of_all _ fun g => by
        rw [Real.norm_eq_abs]; exact hΥ_bd _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hr i))
    have hint_k : Integrable (fun g => Υ (θ (R.eval G D g i)) (grid k)) (stdGaussian (Pairs n)) :=
      Integrable.of_bound hcont_k.aestronglyMeasurable M (ae_of_all _ fun g => by
        rw [Real.norm_eq_abs]; exact hΥ_bd _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hgrid_mem k))
    have hmul_cont : Continuous (fun z : Fin R.K → ℝ => A.mulVec z) := continuous_mulVec A
    have hint_Ar : Integrable (fun z => Υ (θ (A.mulVec z)) (r i)) (stdGaussian (Fin R.K)) :=
      Integrable.of_bound (hΥ_cont.comp_continuous ((hθ_cont.comp hmul_cont).prodMk continuous_const)
        fun z => ⟨⟨(hθ_range _).1.le, (hθ_range _).2.le⟩, hr i⟩).aestronglyMeasurable M
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs]; exact hΥ_bd _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hr i))
    have hint_Ak : Integrable (fun z => Υ (θ (A.mulVec z)) (grid k)) (stdGaussian (Fin R.K)) :=
      Integrable.of_bound (hΥ_cont.comp_continuous ((hθ_cont.comp hmul_cont).prodMk continuous_const)
        fun z => ⟨⟨(hθ_range _).1.le, (hθ_range _).2.le⟩, hgrid_mem k⟩).aestronglyMeasurable M
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs]; exact hΥ_bd _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hgrid_mem k))
    rw [integral_sub hint_r (integrable_const _), integral_const, probReal_univ, one_smul]
    have hd1 : |∫ g, Υ (θ (R.eval G D g i)) (r i) ∂(stdGaussian (Pairs n)) -
        ∫ g, Υ (θ (R.eval G D g i)) (grid k) ∂(stdGaussian (Pairs n))| ≤
        LΥ * ((b - a) / (N : ℝ)) := by
      rw [← integral_sub hint_r hint_k]
      calc _ ≤ ∫ g, |Υ (θ (R.eval G D g i)) (r i) - Υ (θ (R.eval G D g i)) (grid k)|
              ∂(stdGaussian (Pairs n)) := abs_integral_le_integral_abs
        _ ≤ ∫ _g, LΥ * ((b - a) / (N : ℝ)) ∂(stdGaussian (Pairs n)) :=
            integral_mono (hint_r.sub hint_k).abs (integrable_const _) fun g =>
              (hΥ_lip _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hr i) _ (hgrid_mem k)).trans
                (mul_le_mul_of_nonneg_left hk hLΥ)
        _ = LΥ * ((b - a) / (N : ℝ)) := by rw [integral_const, probReal_univ, one_smul]
    have hd2 : |∫ z, Υ (θ (A.mulVec z)) (grid k) ∂(stdGaussian (Fin R.K)) -
        ∫ z, Υ (θ (A.mulVec z)) (r i) ∂(stdGaussian (Fin R.K))| ≤
        LΥ * ((b - a) / (N : ℝ)) := by
      rw [← integral_sub hint_Ak hint_Ar]
      calc _ ≤ ∫ z, |Υ (θ (A.mulVec z)) (grid k) - Υ (θ (A.mulVec z)) (r i)|
              ∂(stdGaussian (Fin R.K)) := abs_integral_le_integral_abs
        _ ≤ ∫ _z, LΥ * ((b - a) / (N : ℝ)) ∂(stdGaussian (Fin R.K)) :=
            integral_mono (hint_Ak.sub hint_Ar).abs (integrable_const _) fun z => by
              rw [abs_sub_comm]
              exact (hΥ_lip _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hr i) _ (hgrid_mem k)).trans
                (mul_le_mul_of_nonneg_left hk hLΥ)
        _ = LΥ * ((b - a) / (N : ℝ)) := by rw [integral_const, probReal_univ, one_smul]
    have hd3 := hDk k D n G (le_trans (Finset.le_sup' Dk (Finset.mem_univ k)) hD) hn hreg i
    have hLerr : 2 * (LΥ * ((b - a) / (N : ℝ))) ≤ η / 2 := by
      have hN' : 4 * (LΥ + 1) * (b - a + 1) < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
      have h1 : 2 * LΥ * (b - a) ≤ (1 / 2) * (4 * (LΥ + 1) * (b - a + 1)) := by nlinarith
      rw [show 2 * (LΥ * ((b - a) / (N : ℝ))) = (2 * LΥ * (b - a)) / (N : ℝ) by ring,
        div_le_div_iff₀ hNposR (by norm_num)]
      linarith
    have htri1 := abs_sub_le
      (∫ g, Υ (θ (R.eval G D g i)) (r i) ∂(stdGaussian (Pairs n)))
      (∫ g, Υ (θ (R.eval G D g i)) (grid k) ∂(stdGaussian (Pairs n)))
      (∫ z, Υ (θ (A.mulVec z)) (r i) ∂(stdGaussian (Fin R.K)))
    have htri2 := abs_sub_le
      (∫ g, Υ (θ (R.eval G D g i)) (grid k) ∂(stdGaussian (Pairs n)))
      (∫ z, Υ (θ (A.mulVec z)) (grid k) ∂(stdGaussian (Fin R.K)))
      (∫ z, Υ (θ (A.mulVec z)) (r i) ∂(stdGaussian (Fin R.K)))
    linarith
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, _|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |∫ g, (Υ (θ (R.eval G D g i)) (r i) -
          ∫ z, Υ (θ (A.mulVec z)) (r i) ∂(stdGaussian (Fin R.K))) ∂(stdGaussian (Pairs n))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, η :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm_i i) (by positivity)
    _ = η := by simp; field_simp

/-- Lemma A.4 (`lem:uniform`): uniform expectation bound over adaptive spatial fields
`r ∈ a 1 + c B [0, b₀]^n` on arbitrary simple `D`-regular graphs as `D → ∞`. -/
theorem lemma_A_4_proof
    (R : PolyRecursion) (θ : (Fin R.K → ℝ) → ℝ) (A : Matrix (Fin R.K) (Fin R.K) ℝ)
    (hθ_cont : Continuous θ) (hθ_range : ∀ x, θ x ∈ Set.Ioo (-1 : ℝ) 1)
    (hSE : ∀ P : MvPolynomial (Fin R.K) ℝ,
      Tendsto (fun D : ℕ =>
        ∫ g, MvPolynomial.eval
            (R.eval (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩) P
          ∂(stdGaussian (Pairs (2 ^ D))))
        atTop (𝓝 (∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K)))))
    (Υ : ℝ → ℝ → ℝ) {a c b₀ LΥ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb₀ : 0 ≤ b₀) (hLΥ : 0 ≤ LΥ)
    (hΥ_cont : ContinuousOn (fun p : ℝ × ℝ => Υ p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a (a + c * b₀)))
    (hΥ_lip : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ r₁ ∈ Set.Icc a (a + c * b₀),
      ∀ r₂ ∈ Set.Icc a (a + c * b₀), |Υ s r₁ - Υ s r₂| ≤ LΥ * |r₁ - r₂|) :
    ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ,
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        D₀ ≤ D → 1 ≤ n → G.IsRegularOfDegree D →
        ∫ g, sSup {v : ℝ | ∃ y : Fin n → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) b₀) ∧
          v = |functionalA R θ A Υ G D
            (fun i => a + c * ∑ j, walkMatrix G D i j * y j) g|}
          ∂(stdGaussian (Pairs n)) ≤ ε := by
  intro ε hε
  have hab : a ≤ a + c * b₀ := by nlinarith
  -- Uniform bound `M / 2` on `|Υ|` over compact `[-1, 1] × [a, a + c b₀]`
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a (a + c * b₀)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := (hcomp.image_of_continuousOn hΥ_cont.norm).bddAbove
  let M : ℝ := 2 * (max M₀ 0 + 1)
  have hMpos : 0 < M := by positivity
  have hΥ_bd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ r ∈ Set.Icc a (a + c * b₀), |Υ s r| ≤ M / 2 := by
    intro s hs r hr
    have hmem : ‖Υ s r‖ ∈ (fun p : ℝ × ℝ => ‖Υ p.1 p.2‖) ''
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc a (a + c * b₀)) := ⟨(s, r), ⟨hs, hr⟩, rfl⟩
    have hle : |Υ s r| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ hmem
    have : M / 2 = max M₀ 0 + 1 := by simp [M]
    linarith [le_max_left M₀ 0]
  have hA_bd : ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ n →
      ∀ r : Fin n → ℝ, (∀ i, r i ∈ Set.Icc a (a + c * b₀)) → ∀ g : Pairs n → ℝ,
      |functionalA R θ A Υ G D r g| ≤ M := by
    intro D n G _ hn r hr g
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    unfold functionalA
    rw [abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
    have hpt : ∀ i : Fin n,
        |Υ (θ (R.eval G D g i)) (r i) -
          ∫ z, Υ (θ (A.mulVec z)) (r i) ∂(stdGaussian (Fin R.K))| ≤ M := by
      intro i
      have h1 := hΥ_bd (θ (R.eval G D g i)) ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ (r i) (hr i)
      have hmul_cont : Continuous (fun z : Fin R.K → ℝ => A.mulVec z) := continuous_mulVec A
      have hint_A : Integrable (fun z => Υ (θ (A.mulVec z)) (r i)) (stdGaussian (Fin R.K)) :=
        Integrable.of_bound (hΥ_cont.comp_continuous ((hθ_cont.comp hmul_cont).prodMk continuous_const)
          fun z => ⟨⟨(hθ_range _).1.le, (hθ_range _).2.le⟩, hr i⟩).aestronglyMeasurable (M / 2)
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs]; exact hΥ_bd _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hr i))
      have h2 : |∫ z, Υ (θ (A.mulVec z)) (r i) ∂(stdGaussian (Fin R.K))| ≤ M / 2 := by
        calc _ ≤ ∫ z, |Υ (θ (A.mulVec z)) (r i)| ∂(stdGaussian (Fin R.K)) := abs_integral_le_integral_abs
          _ ≤ ∫ _z, M / 2 ∂(stdGaussian (Fin R.K)) :=
              integral_mono hint_A.abs (integrable_const _) fun z =>
                hΥ_bd _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hr i)
          _ = M / 2 := by rw [integral_const, probReal_univ, one_smul]
      calc _ ≤ |Υ (θ (R.eval G D g i)) (r i)| + |∫ z, Υ (θ (A.mulVec z)) (r i) ∂(stdGaussian (Fin R.K))| :=
            abs_sub _ _
        _ ≤ M / 2 + M / 2 := add_le_add h1 h2
        _ = M := add_halves M
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, _|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |Υ (θ (R.eval G D g i)) (r i) -
            ∫ z, Υ (θ (A.mulVec z)) (r i) ∂(stdGaussian (Fin R.K))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i) (by positivity)
      _ = M := by simp; field_simp
  -- Parameter budget: `η = ε / 4`, `ρ = min (1 / 4) (η / (16 * M))`
  set η : ℝ := ε / 4 with hη_def
  have hη : 0 < η := by positivity
  set ρ : ℝ := min (1 / 4 : ℝ) (η / (16 * M)) with hρ_def
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hMρ : M * ρ ≤ η / 16 := by
    have h1 : ρ ≤ η / (16 * M) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left h1 hMpos.le
    field_simp [hMpos.ne'] at this; linarith
  -- Choose `Cρ` from `exists_goodEvent_prob_compl_le`, modulus `δ` for `η / 4` on `𝒢`
  obtain ⟨Cρ, hCρ, hgood_prob⟩ := exists_goodEvent_prob_compl_le R.allSubterms hρ_pos
  obtain ⟨δ, hδpos, hmod⟩ := functionalA_modulus_on_goodEvent R θ A hθ_cont hθ_range Υ hab hMpos
    hΥ_cont hΥ_bd hCρ (η / 4) (by positivity)
  -- Concentration rate `cRate = (η / 4)² / (2 * (2 M / δ)²) = η² δ² / (128 M²)`
  set cRate : ℝ := η ^ 2 * δ ^ 2 / (128 * M ^ 2) with hcRate_def
  have hcRate : 0 < cRate := by positivity
  -- Net mesh `α` so `2 * LΥ * c * (1 + b₀) * α ≤ η`
  set α : ℝ := η / (2 * (LΥ + 1) * (c + 1) * (1 + b₀)) with hα_def
  have hα : 0 < α := by positivity
  -- Mean threshold `D_mean` so `|E[A_r]| ≤ η`
  obtain ⟨D_mean, hD_mean⟩ := functionalA_mean_uniform R θ A hθ_cont hθ_range hSE Υ hab hLΥ
    hΥ_cont hΥ_lip hΥ_bd η hη
  -- Degree threshold `D_net` so `log(1 + 2 b₀ / α) / (D * α²) ≤ cRate / 2` and `2 M exp(-cRate/2 * D) ≤ η`
  have hlog_nn : 0 ≤ Real.log (1 + 2 * b₀ / α) := by
    have : 0 ≤ 2 * b₀ / α := by positivity
    exact Real.log_nonneg (by linarith)
  obtain ⟨D_net, hD_net⟩ := exists_nat_gt (2 * (Real.log (1 + 2 * b₀ / α) + 1) / (cRate * α ^ 2))
  obtain ⟨D_exp, hD_exp⟩ := exists_nat_gt (2 * Real.log (4 * M / η + 2) / cRate)
  refine ⟨max (max D_mean (max D_net D_exp)) 1, fun D n G _ hD hn hreg => ?_⟩
  have hD1 : 1 ≤ D := le_of_max_le_right hD
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hD_mean' : D_mean ≤ D := le_trans (le_max_left _ _) (le_of_max_le_left hD)
  have hD_net' : D_net ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_of_max_le_left hD))
  have hD_exp' : D_exp ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_of_max_le_left hD))
  -- Build the clipped net `net ⊆ [0, b₀]^n` for `walkMatrix G D`
  have hBsymm := PressureTransfer_walk_isStochSymm G hreg hD1
  obtain ⟨net, hnet_clip, hnet_card, hnet_cov⟩ :=
    lemma_A_3_nonasymptotic hn (walkMatrix G D) hBsymm hb₀ hα hb₀
  -- Verify `(net.card : ℝ) ≤ exp ((cRate / 2) * n)`
  have hnet_exp : (net.card : ℝ) ≤ Real.exp ((cRate / 2) * (n : ℝ)) := by
    have htr := trace_walkMatrix_sq G hreg hD1
    have hfl_le : (⌊(walkMatrix G D * walkMatrix G D).trace / α ^ 2⌋₊ : ℝ) ≤
        (n : ℝ) / ((D : ℝ) * α ^ 2) := by
      rw [htr, div_div]
      exact Nat.floor_le (by positivity)
    have hDnet_lt : 2 * (Real.log (1 + 2 * b₀ / α) + 1) / (cRate * α ^ 2) < (D : ℝ) :=
      lt_of_lt_of_le hD_net (by exact_mod_cast hD_net')
    have hmul : 2 * (Real.log (1 + 2 * b₀ / α) + 1) < (D : ℝ) * (cRate * α ^ 2) :=
      (div_lt_iff₀ (by positivity)).mp hDnet_lt
    have hexp_le : (⌊(walkMatrix G D * walkMatrix G D).trace / α ^ 2⌋₊ : ℝ) *
        Real.log (1 + 2 * b₀ / α) ≤ (cRate / 2) * (n : ℝ) := by
      calc _ ≤ ((n : ℝ) / ((D : ℝ) * α ^ 2)) * Real.log (1 + 2 * b₀ / α) :=
            mul_le_mul_of_nonneg_right hfl_le hlog_nn
        _ ≤ ((n : ℝ) / ((D : ℝ) * α ^ 2)) * (Real.log (1 + 2 * b₀ / α) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (cRate / 2) * (n : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
    have hbase_pos : 0 < 1 + 2 * b₀ / α := by positivity
    calc (net.card : ℝ)
        ≤ (1 + 2 * b₀ / α) ^ ⌊(walkMatrix G D * walkMatrix G D).trace / α ^ 2⌋₊ := hnet_card
      _ = Real.exp ((⌊(walkMatrix G D * walkMatrix G D).trace / α ^ 2⌋₊ : ℝ) *
            Real.log (1 + 2 * b₀ / α)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
      _ ≤ Real.exp ((cRate / 2) * (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
  -- `goodEvent` is nonempty since `ℙ(goodEventᶜ) ≤ ρ < 1`
  have hGne : (goodEvent G D Cρ R.allSubterms).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 := hgood_prob D n G hD1 hn hreg
    rw [hemp, Set.compl_empty, measure_univ] at h1
    have h2 : (1 : ℝ) ≤ ρ := (ENNReal.ofReal_le_ofReal_iff hρ_pos.le).mp (by simpa using h1)
    linarith
  -- Single-point concentration on `𝒢` via `mcShaneClip` + `SYK.euclidean_lipschitz_gaussian_concentration`
  have hsingle_tail : ∀ r : Fin n → ℝ, (∀ i, r i ∈ Set.Icc a (a + c * b₀)) →
      (stdGaussian (Pairs n))
        {g | g ∈ goodEvent G D Cρ R.allSubterms ∧
          η < |functionalA R θ A Υ G D r g -
            ∫ g', functionalA R θ A Υ G D r g' ∂(stdGaussian (Pairs n))|} ≤
        ENNReal.ofReal (2 * Real.exp (-(cRate * (n : ℝ)))) := by
    intro r hr
    let Gset : Set (EuclideanSpace ℝ (Pairs n)) := {x | x.ofLp ∈ goodEvent G D Cρ R.allSubterms}
    have hGset_ne : Gset.Nonempty := by
      obtain ⟨g₀, hg₀⟩ := hGne; exact ⟨WithLp.toLp 2 g₀, hg₀⟩
    let f : EuclideanSpace ℝ (Pairs n) → ℝ := fun x => functionalA R θ A Υ G D r x.ofLp
    let L : ℝ := 2 * M / (δ * Real.sqrt n)
    have hLpos : 0 < L := by positivity
    let fTilde : EuclideanSpace ℝ (Pairs n) → ℝ := mcShaneClip Gset f L M
    have hf_bd : ∀ y ∈ Gset, |f y| ≤ M := fun y _ => hA_bd D n G hn r hr y.ofLp
    have hfTilde_lip : LipschitzWith L.toNNReal fTilde :=
      mcShaneClip_lipschitz hGset_ne hLpos.le hMpos.le hf_bd
    have hfTilde_close : ∀ x ∈ Gset, |fTilde x - f x| ≤ η / 4 := by
      intro x hx
      refine mcShaneClip_close_on_set hLpos.le hMpos.le (by positivity)
        (mul_pos hδpos (Real.sqrt_pos.mpr hnpos)) hf_bd ?_ le_rfl hx
      intro x₁ hx₁ x₂ hx₂ hdist
      have hdiv : ‖x₁ - x₂‖ / Real.sqrt n ≤ δ :=
        (div_le_iff₀ (Real.sqrt_pos.mpr hnpos)).mpr (by linarith)
      exact hmod D n G hD1 hn hreg r hr x₁.ofLp x₂.ofLp hx₁ hx₂ hdiv
    -- Compare expectations: `|E[fTilde] - E[f]| ≤ η / 4 + 2 M ρ ≤ 3 η / 8`
    have hmeas_toLp : Measurable (WithLp.toLp 2 : (Pairs n → ℝ) → EuclideanSpace ℝ (Pairs n)) :=
      WithLp.measurable_toLp 2 _
    have hf_cont : Continuous (fun g : Pairs n → ℝ => functionalA R θ A Υ G D r g) := by
      unfold functionalA
      refine continuous_const.mul (continuous_finsetSum _ fun i _ => Continuous.sub ?_ continuous_const)
      exact hΥ_cont.comp_continuous ((hθ_cont.comp (R.continuous_eval G D i)).prodMk continuous_const)
        fun g => ⟨⟨(hθ_range _).1.le, (hθ_range _).2.le⟩, hr i⟩
    have hfTilde_cont : Continuous fTilde := hfTilde_lip.continuous
    have hint_f : Integrable (fun g => functionalA R θ A Υ G D r g) (stdGaussian (Pairs n)) :=
      Integrable.of_bound hf_cont.aestronglyMeasurable M (ae_of_all _ fun g => by
        rw [Real.norm_eq_abs]; exact hA_bd D n G hn r hr g)
    have hint_fT : Integrable (fun g => fTilde (WithLp.toLp 2 g)) (stdGaussian (Pairs n)) :=
      Integrable.of_bound (hfTilde_cont.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Pairs n => ℝ)).symm.continuous).aestronglyMeasurable M
        (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact mcShaneClip_abs_le Gset f hMpos.le _)
    have hmean_eq : ∫ y, fTilde y ∂(SYK.standardGaussianMeasureOnEuclidean (Pairs n)) =
        ∫ g, fTilde (WithLp.toLp 2 g) ∂(stdGaussian (Pairs n)) := by
      unfold SYK.standardGaussianMeasureOnEuclidean stdGaussian
      exact integral_map hmeas_toLp.aemeasurable hfTilde_cont.aestronglyMeasurable
    have hgood_meas : MeasurableSet (goodEvent G D Cρ R.allSubterms) := by
      unfold goodEvent
      refine MeasurableSet.inter
        (isClosed_le (opNormInfToTwo_continuous G D) continuous_const).measurableSet ?_
      have hcont_term : ∀ e : HistTerm, ∀ i : Fin n, Continuous (fun g : Pairs n → ℝ => e.eval G D g i) := by
        intro e
        induction e with
        | const _ => intro _; exact continuous_const
        | add e₁ e₂ ih₁ ih₂ => intro i; exact (ih₁ i).add (ih₂ i)
        | mul e₁ e₂ ih₁ ih₂ => intro i; exact (ih₁ i).mul (ih₂ i)
        | mulW e ih =>
          intro i
          refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ (ih j)
          unfold disorderMatrix; split_ifs
          · exact (continuous_apply _).div_const _
          · exact (continuous_apply _).div_const _
          · exact continuous_const
          · exact continuous_const
        | mulB e ih => intro i; exact continuous_finsetSum _ fun j _ => continuous_const.mul (ih j)
      have hlist_meas : ∀ L : List HistTerm,
          MeasurableSet {g : Pairs n → ℝ | ∀ e ∈ L,
            (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4 ≤ Cρ ^ 4} := by
        intro L
        induction L with
        | nil => simp
        | cons hd tl ih =>
          have hset : {g : Pairs n → ℝ | ∀ e ∈ hd :: tl,
              (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4 ≤ Cρ ^ 4} =
              {g | (n : ℝ)⁻¹ * ∑ i : Fin n, (hd.eval G D g i) ^ 4 ≤ Cρ ^ 4} ∩
              {g | ∀ e ∈ tl, (n : ℝ)⁻¹ * ∑ i : Fin n, (e.eval G D g i) ^ 4 ≤ Cρ ^ 4} := by
            ext g; simp
          rw [hset]
          have hcont_hd : Continuous (fun g : Pairs n → ℝ =>
              (n : ℝ)⁻¹ * ∑ i : Fin n, (hd.eval G D g i) ^ 4) :=
            continuous_const.mul (continuous_finsetSum _ fun i _ => (hcont_term hd i).pow 4)
          exact (isClosed_le hcont_hd continuous_const).measurableSet.inter ih
      exact hlist_meas R.allSubterms
    have hmean_diff : |∫ y, fTilde y ∂(SYK.standardGaussianMeasureOnEuclidean (Pairs n)) -
        ∫ g, functionalA R θ A Υ G D r g ∂(stdGaussian (Pairs n))| ≤ 3 * η / 8 := by
      rw [hmean_eq, ← integral_sub hint_fT hint_f]
      have hdom : ∀ g : Pairs n → ℝ,
          |fTilde (WithLp.toLp 2 g) - functionalA R θ A Υ G D r g| ≤
            η / 4 + Set.indicator (goodEvent G D Cρ R.allSubterms)ᶜ (fun _ => 2 * M) g := by
        intro g
        by_cases hg : g ∈ goodEvent G D Cρ R.allSubterms
        · have hnot : g ∉ (goodEvent G D Cρ R.allSubterms)ᶜ := fun h => h hg
          rw [Set.indicator_of_notMem hnot, add_zero]
          exact hfTilde_close (WithLp.toLp 2 g) hg
        · rw [Set.indicator_of_mem hg]
          have h1 := mcShaneClip_abs_le Gset f (L := L) hMpos.le (WithLp.toLp 2 g)
          have h2 := hA_bd D n G hn r hr g
          have h3 : |fTilde (WithLp.toLp 2 g) - functionalA R θ A Υ G D r g| ≤ 2 * M := by
            calc _ ≤ |fTilde (WithLp.toLp 2 g)| + |functionalA R θ A Υ G D r g| := abs_sub _ _
              _ ≤ M + M := add_le_add h1 h2
              _ = 2 * M := by ring
          linarith
      have hint_ind : Integrable (Set.indicator (goodEvent G D Cρ R.allSubterms)ᶜ (fun _ => 2 * M))
          (stdGaussian (Pairs n)) := (integrable_const (2 * M)).indicator hgood_meas.compl
      have hdom_int : Integrable (fun g =>
          η / 4 + Set.indicator (goodEvent G D Cρ R.allSubterms)ᶜ (fun _ => 2 * M) g)
          (stdGaussian (Pairs n)) := (integrable_const (η / 4)).add hint_ind
      calc |∫ g, (fTilde (WithLp.toLp 2 g) - functionalA R θ A Υ G D r g) ∂(stdGaussian (Pairs n))|
          ≤ ∫ g, |fTilde (WithLp.toLp 2 g) - functionalA R θ A Υ G D r g| ∂(stdGaussian (Pairs n)) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ g, (η / 4 + Set.indicator (goodEvent G D Cρ R.allSubterms)ᶜ (fun _ => 2 * M) g)
              ∂(stdGaussian (Pairs n)) :=
            integral_mono (hint_fT.sub hint_f).abs hdom_int hdom
        _ = η / 4 + 2 * M * (stdGaussian (Pairs n)).real (goodEvent G D Cρ R.allSubterms)ᶜ := by
            rw [integral_add (integrable_const _) hint_ind, integral_const, probReal_univ, one_smul,
              integral_indicator_const _ hgood_meas.compl, smul_eq_mul, mul_comm]
        _ ≤ η / 4 + 2 * M * ρ := by
            have hpr : (stdGaussian (Pairs n)).real (goodEvent G D Cρ R.allSubterms)ᶜ ≤ ρ := by
              rw [measureReal_def]
              exact (ENNReal.toReal_le_of_le_ofReal hρ_pos.le (hgood_prob D n G hD1 hn hreg))
            linarith [mul_le_mul_of_nonneg_left hpr (show (0 : ℝ) ≤ 2 * M by positivity)]
        _ ≤ 3 * η / 8 := by linarith
    -- Inclusion into `{|fTilde - E fTilde| > η / 4}`
    have hsub : {g : Pairs n → ℝ | g ∈ goodEvent G D Cρ R.allSubterms ∧
          η < |functionalA R θ A Υ G D r g -
            ∫ g', functionalA R θ A Υ G D r g' ∂(stdGaussian (Pairs n))|} ⊆
        (WithLp.toLp 2) ⁻¹' {x : EuclideanSpace ℝ (Pairs n) |
          |fTilde x - ∫ y, fTilde y ∂(SYK.standardGaussianMeasureOnEuclidean (Pairs n))| > η / 4} := by
      intro g ⟨hg, hgt⟩
      simp only [Set.mem_preimage, Set.mem_setOf_eq, gt_iff_lt]
      have hc := hfTilde_close (WithLp.toLp 2 g) hg
      dsimp only [f] at hc
      have htri1 := abs_sub_le
        (functionalA R θ A Υ G D r g)
        (fTilde (WithLp.toLp 2 g))
        (∫ g', functionalA R θ A Υ G D r g' ∂(stdGaussian (Pairs n)))
      have htri2 := abs_sub_le
        (fTilde (WithLp.toLp 2 g))
        (∫ y, fTilde y ∂(SYK.standardGaussianMeasureOnEuclidean (Pairs n)))
        (∫ g', functionalA R θ A Υ G D r g' ∂(stdGaussian (Pairs n)))
      rw [abs_sub_comm (functionalA R θ A Υ G D r g) (fTilde (WithLp.toLp 2 g))] at htri1
      linarith
    have hopen : MeasurableSet {x : EuclideanSpace ℝ (Pairs n) |
        |fTilde x - ∫ y, fTilde y ∂(SYK.standardGaussianMeasureOnEuclidean (Pairs n))| > η / 4} :=
      (isOpen_lt continuous_const (hfTilde_cont.sub continuous_const).abs).measurableSet
    have hconc := SYK.euclidean_lipschitz_gaussian_concentration fTilde L (η / 4) hLpos
      (by positivity) hfTilde_lip
    have hexp_eq : -(η / 4) ^ 2 / (2 * L ^ 2) = -(cRate * (n : ℝ)) := by
      simp only [L, cRate, div_pow, mul_pow, Real.sq_sqrt hnpos.le]
      field_simp [hMpos.ne', hδpos.ne', hnpos.ne']; ring
    rw [hexp_eq] at hconc
    calc (stdGaussian (Pairs n)) _
        ≤ (stdGaussian (Pairs n)) ((WithLp.toLp 2) ⁻¹' {x |
            |fTilde x - ∫ y, fTilde y ∂(SYK.standardGaussianMeasureOnEuclidean (Pairs n))| > η / 4}) :=
          measure_mono hsub
      _ = (SYK.standardGaussianMeasureOnEuclidean (Pairs n)) {x |
            |fTilde x - ∫ y, fTilde y ∂(SYK.standardGaussianMeasureOnEuclidean (Pairs n))| > η / 4} :=
          (Measure.map_apply hmeas_toLp hopen).symm
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(cRate * (n : ℝ)))) := hconc
  -- Union bound over `net`: let `BadNet = ⋃ w ∈ net, {g ∈ 𝒢 | |A_{a + c w}(g) - E A_{a + c w}| > η}`
  let rOf : (Fin n → ℝ) → (Fin n → ℝ) := fun w i => a + c * w i
  have hrOf_mem : ∀ w ∈ net, ∀ i, rOf w i ∈ Set.Icc a (a + c * b₀) := by
    intro w hw i
    have hwi := hnet_clip w hw i
    exact ⟨by dsimp only [rOf]; linarith [mul_nonneg hc hwi.1],
      by dsimp only [rOf]; linarith [mul_le_mul_of_nonneg_left hwi.2 hc]⟩
  let BadNet : Set (Pairs n → ℝ) :=
    ⋃ w ∈ net, {g | g ∈ goodEvent G D Cρ R.allSubterms ∧
      η < |functionalA R θ A Υ G D (rOf w) g -
        ∫ g', functionalA R θ A Υ G D (rOf w) g' ∂(stdGaussian (Pairs n))|}
  have hBadNet_prob : (stdGaussian (Pairs n)) BadNet ≤
      ENNReal.ofReal (2 * Real.exp (-((cRate / 2) * (n : ℝ)))) := by
    calc (stdGaussian (Pairs n)) BadNet
        ≤ ∑ w ∈ net, (stdGaussian (Pairs n))
            {g | g ∈ goodEvent G D Cρ R.allSubterms ∧
              η < |functionalA R θ A Υ G D (rOf w) g -
                ∫ g', functionalA R θ A Υ G D (rOf w) g' ∂(stdGaussian (Pairs n))|} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _w ∈ net, ENNReal.ofReal (2 * Real.exp (-(cRate * (n : ℝ)))) :=
          Finset.sum_le_sum fun w hw => hsingle_tail (rOf w) (hrOf_mem w hw)
      _ = (net.card : ENNReal) * ENNReal.ofReal (2 * Real.exp (-(cRate * (n : ℝ)))) := by simp
      _ = ENNReal.ofReal ((net.card : ℝ) * (2 * Real.exp (-(cRate * (n : ℝ))))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (Real.exp ((cRate / 2) * (n : ℝ)) * (2 * Real.exp (-(cRate * (n : ℝ))))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hnet_exp (by positivity))
      _ = ENNReal.ofReal (2 * Real.exp (-((cRate / 2) * (n : ℝ)))) := by
          congr 1
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  -- Define `supVal g := sSup {v | ∃ y ∈ [0, b₀]^n, v = |A_{a + c B y}(g)|}`
  let supVal : (Pairs n → ℝ) → ℝ := fun g =>
    sSup {v : ℝ | ∃ y : Fin n → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) b₀) ∧
      v = |functionalA R θ A Υ G D (fun i => a + c * ∑ j, walkMatrix G D i j * y j) g|}
  -- Every `g` has `0 ≤ supVal g ≤ M`
  have hsup_bd : ∀ g : Pairs n → ℝ, 0 ≤ supVal g ∧ supVal g ≤ M := by
    intro g
    let S := {v : ℝ | ∃ y : Fin n → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) b₀) ∧
      v = |functionalA R θ A Υ G D (fun i => a + c * ∑ j, walkMatrix G D i j * y j) g|}
    have hSne : S.Nonempty := ⟨_, fun _ => 0, fun _ => ⟨le_rfl, hb₀⟩, rfl⟩
    have hS_le : ∀ v ∈ S, v ≤ M := by
      rintro v ⟨y, hy, rfl⟩
      refine hA_bd D n G hn _ (fun i => ?_) g
      have hBy0 : 0 ≤ ∑ j, walkMatrix G D i j * y j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hBsymm.2.1 i j) (hy j).1
      have hBy1 : ∑ j, walkMatrix G D i j * y j ≤ b₀ := by
        calc _ ≤ ∑ j, walkMatrix G D i j * b₀ :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j).2 (hBsymm.2.1 i j)
          _ = b₀ := by rw [← Finset.sum_mul, hBsymm.2.2 i, one_mul]
      exact ⟨by linarith [mul_nonneg hc hBy0], by linarith [mul_le_mul_of_nonneg_left hBy1 hc]⟩
    have hSbdd : BddAbove S := ⟨M, hS_le⟩
    refine ⟨?_, csSup_le hSne hS_le⟩
    · obtain ⟨v₀, hv₀⟩ := hSne
      have hv0 : 0 ≤ v₀ := by rcases hv₀ with ⟨_, _, rfl⟩; exact abs_nonneg _
      exact hv0.trans (le_csSup hSbdd hv₀)
  -- On `𝒢 \ BadNet`, `supVal g ≤ 3 * η`!
  have hsup_good : ∀ g : Pairs n → ℝ, g ∈ goodEvent G D Cρ R.allSubterms → g ∉ BadNet →
      supVal g ≤ 3 * η := by
    intro g hg hnot
    refine csSup_le ⟨_, fun _ => 0, fun _ => ⟨le_rfl, hb₀⟩, rfl⟩ ?_
    rintro v ⟨y, hy, rfl⟩
    have hyC : ∀ i, |y i| ≤ b₀ := fun i => by rw [abs_of_nonneg (hy i).1]; exact (hy i).2
    have hBy_mem : ∀ i, (walkMatrix G D).mulVec y i ∈ Set.Icc (0 : ℝ) b₀ := by
      intro i
      simp only [Matrix.mulVec, dotProduct]
      refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hBsymm.2.1 i j) (hy j).1, ?_⟩
      calc ∑ j, walkMatrix G D i j * y j
          ≤ ∑ j, walkMatrix G D i j * b₀ :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j).2 (hBsymm.2.1 i j)
        _ = b₀ := by rw [← Finset.sum_mul, hBsymm.2.2 i, one_mul]
    obtain ⟨w, hw, hdist_w⟩ := hnet_cov y hyC hBy_mem
    -- Lipschitz error `|A_{a + c B y}(g) - A_{a + c w}(g)| ≤ η`
    have hlip_err : |functionalA R θ A Υ G D (fun i => a + c * ∑ j, walkMatrix G D i j * y j) g -
        functionalA R θ A Υ G D (rOf w) g| ≤ η := by
      let r1 : Fin n → ℝ := fun i => a + c * (walkMatrix G D).mulVec y i
      have hr1_mem : ∀ i, r1 i ∈ Set.Icc a (a + c * b₀) := fun i =>
        ⟨by dsimp only [r1]; linarith [mul_nonneg hc (hBy_mem i).1],
         by dsimp only [r1]; linarith [mul_le_mul_of_nonneg_left (hBy_mem i).2 hc]⟩
      have hmul_cont : Continuous (fun z : Fin R.K → ℝ => A.mulVec z) := continuous_mulVec A
      have hdiff_i : ∀ i : Fin n,
          |(Υ (θ (R.eval G D g i)) (r1 i) - ∫ z, Υ (θ (A.mulVec z)) (r1 i) ∂(stdGaussian (Fin R.K))) -
           (Υ (θ (R.eval G D g i)) (rOf w i) - ∫ z, Υ (θ (A.mulVec z)) (rOf w i) ∂(stdGaussian (Fin R.K)))| ≤
          2 * LΥ * c * |(walkMatrix G D).mulVec y i - w i| := by
        intro i
        have h1 : |Υ (θ (R.eval G D g i)) (r1 i) - Υ (θ (R.eval G D g i)) (rOf w i)| ≤
            LΥ * |r1 i - rOf w i| :=
          hΥ_lip _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hr1_mem i) _ (hrOf_mem w hw i)
        have hint1 : Integrable (fun z => Υ (θ (A.mulVec z)) (r1 i)) (stdGaussian (Fin R.K)) :=
          Integrable.of_bound (hΥ_cont.comp_continuous ((hθ_cont.comp hmul_cont).prodMk continuous_const)
            fun z => ⟨⟨(hθ_range _).1.le, (hθ_range _).2.le⟩, hr1_mem i⟩).aestronglyMeasurable (M / 2)
            (ae_of_all _ fun z => by
              rw [Real.norm_eq_abs]; exact hΥ_bd _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hr1_mem i))
        have hint2 : Integrable (fun z => Υ (θ (A.mulVec z)) (rOf w i)) (stdGaussian (Fin R.K)) :=
          Integrable.of_bound (hΥ_cont.comp_continuous ((hθ_cont.comp hmul_cont).prodMk continuous_const)
            fun z => ⟨⟨(hθ_range _).1.le, (hθ_range _).2.le⟩, hrOf_mem w hw i⟩).aestronglyMeasurable (M / 2)
            (ae_of_all _ fun z => by
              rw [Real.norm_eq_abs]; exact hΥ_bd _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hrOf_mem w hw i))
        have h2 : |∫ z, Υ (θ (A.mulVec z)) (r1 i) ∂(stdGaussian (Fin R.K)) -
            ∫ z, Υ (θ (A.mulVec z)) (rOf w i) ∂(stdGaussian (Fin R.K))| ≤
            LΥ * |r1 i - rOf w i| := by
          rw [← integral_sub hint1 hint2]
          calc _ ≤ ∫ z, |Υ (θ (A.mulVec z)) (r1 i) - Υ (θ (A.mulVec z)) (rOf w i)|
                  ∂(stdGaussian (Fin R.K)) := abs_integral_le_integral_abs
            _ ≤ ∫ _z, LΥ * |r1 i - rOf w i| ∂(stdGaussian (Fin R.K)) :=
                integral_mono (hint1.sub hint2).abs (integrable_const _) fun z =>
                  hΥ_lip _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hr1_mem i) _ (hrOf_mem w hw i)
            _ = LΥ * |r1 i - rOf w i| := by rw [integral_const, probReal_univ, one_smul]
        have hr_eq : |r1 i - rOf w i| = c * |(walkMatrix G D).mulVec y i - w i| := by
          simp only [r1, rOf, show a + c * (walkMatrix G D).mulVec y i - (a + c * w i) =
            c * ((walkMatrix G D).mulVec y i - w i) by ring, abs_mul, abs_of_nonneg hc]
        have hrearr : (Υ (θ (R.eval G D g i)) (r1 i) - ∫ z, Υ (θ (A.mulVec z)) (r1 i) ∂(stdGaussian (Fin R.K))) -
            (Υ (θ (R.eval G D g i)) (rOf w i) - ∫ z, Υ (θ (A.mulVec z)) (rOf w i) ∂(stdGaussian (Fin R.K))) =
            (Υ (θ (R.eval G D g i)) (r1 i) - Υ (θ (R.eval G D g i)) (rOf w i)) -
            (∫ z, Υ (θ (A.mulVec z)) (r1 i) ∂(stdGaussian (Fin R.K)) -
              ∫ z, Υ (θ (A.mulVec z)) (rOf w i) ∂(stdGaussian (Fin R.K))) := by ring
        rw [hrearr]
        calc _ ≤ |Υ (θ (R.eval G D g i)) (r1 i) - Υ (θ (R.eval G D g i)) (rOf w i)| +
              |∫ z, Υ (θ (A.mulVec z)) (r1 i) ∂(stdGaussian (Fin R.K)) -
                ∫ z, Υ (θ (A.mulVec z)) (rOf w i) ∂(stdGaussian (Fin R.K))| := abs_sub _ _
          _ ≤ 2 * LΥ * |r1 i - rOf w i| := by linarith
          _ = 2 * LΥ * c * |(walkMatrix G D).mulVec y i - w i| := by rw [hr_eq]; ring
      have h12 : norm1n (fun i => (walkMatrix G D).mulVec y i - w i) ≤
          norm2n (fun i => (walkMatrix G D).mulVec y i - w i) := by
        have h := norm1n_mul_le_norm2n (fun _ : Fin n => (1 : ℝ))
          (fun i => (walkMatrix G D).mulVec y i - w i)
        have hnorm1 : norm2n (fun _ : Fin n => (1 : ℝ)) = 1 := by
          unfold norm2n; simp
          exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hnpos).ne'
        simpa [norm1n, hnorm1] using h
      unfold functionalA
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, _|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
              (2 * LΥ * c * |(walkMatrix G D).mulVec y i - w i|) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => hdiff_i i)) (by positivity)
        _ = 2 * LΥ * c * norm1n (fun i => (walkMatrix G D).mulVec y i - w i) := by
            unfold norm1n; rw [← Finset.mul_sum]; ring
        _ ≤ 2 * LΥ * c * ((1 + b₀) * α) :=
            mul_le_mul_of_nonneg_left (h12.trans hdist_w) (by positivity)
        _ ≤ 2 * (LΥ + 1) * (c + 1) * (1 + b₀) * α := by
            have h1 : 2 * LΥ * c ≤ 2 * (LΥ + 1) * (c + 1) := by
              have : 2 * (LΥ + 1) * (c + 1) - 2 * LΥ * c = 2 * LΥ + 2 * c + 2 := by ring
              linarith
            rw [mul_assoc (2 * (LΥ + 1) * (c + 1))]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = η := by simp only [hα_def]; field_simp
    have hmean_w := hD_mean D n G hD_mean' hn hreg (rOf w) (hrOf_mem w hw)
    have hdev_w : |functionalA R θ A Υ G D (rOf w) g -
        ∫ g', functionalA R θ A Υ G D (rOf w) g' ∂(stdGaussian (Pairs n))| ≤ η := by
      by_contra hgt; push Not at hgt
      exact hnot (Set.mem_biUnion hw ⟨hg, hgt⟩)
    have htri1 := abs_sub_le
      (functionalA R θ A Υ G D (fun i => a + c * ∑ j, walkMatrix G D i j * y j) g)
      (functionalA R θ A Υ G D (rOf w) g) 0
    have htri2 := abs_sub_le
      (functionalA R θ A Υ G D (rOf w) g)
      (∫ g', functionalA R θ A Υ G D (rOf w) g' ∂(stdGaussian (Pairs n))) 0
    simp only [sub_zero] at htri1 htri2
    linarith
  -- Integrate `supVal`: split on `BadAll := (goodEvent)ᶜ ∪ BadNet`
  -- Note `supVal` is bounded in `[0, M]` and continuous (supremum over compact `[0, b₀]^n`), hence integrable!
  have hsup_int : Integrable supVal (stdGaussian (Pairs n)) := by
    -- Continuity of `supVal` (uniform continuity of `(g, y) ↦ |A(g, y)|` on compact `K × [0, b₀]^n`,
    -- or directly `Continuous` via `IsCompact.continuous_sSup` / sequential continuity!)
    have hcont : Continuous supVal := by
      rw [Metric.continuous_iff]
      intro g₀ δs hδs
      -- Use uniform continuity of `(g, y) ↦ |A_{a + c B y}(g)|` on `closedBall g₀ 1 × [0, b₀]^n`
      let Kball : Set (Pairs n → ℝ) := Metric.closedBall g₀ 1
      let Ky : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) b₀
      have hKcomp : IsCompact (Kball ×ˢ Ky) :=
        (isCompact_closedBall g₀ 1).prod (isCompact_univ_pi fun _ => isCompact_Icc)
      have hF_cont : ContinuousOn (fun p : (Pairs n → ℝ) × (Fin n → ℝ) =>
          |functionalA R θ A Υ G D (fun i => a + c * ∑ j, walkMatrix G D i j * p.2 j) p.1|)
          (Kball ×ˢ Ky) := by
        refine ContinuousOn.abs ?_
        unfold functionalA
        refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_)
        have hr_cont : Continuous (fun p : (Pairs n → ℝ) × (Fin n → ℝ) =>
            a + c * ∑ j, walkMatrix G D i j * p.2 j) :=
          continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_apply j).comp continuous_snd)))
        have hr_mem : ∀ p ∈ Kball ×ˢ Ky,
            a + c * ∑ j, walkMatrix G D i j * p.2 j ∈ Set.Icc a (a + c * b₀) := by
          intro p hp
          have h0 : 0 ≤ ∑ j, walkMatrix G D i j * p.2 j :=
            Finset.sum_nonneg fun j _ => mul_nonneg (hBsymm.2.1 i j) (hp.2 j (Set.mem_univ j)).1
          have h1 : ∑ j, walkMatrix G D i j * p.2 j ≤ b₀ := by
            calc _ ≤ ∑ j, walkMatrix G D i j * b₀ :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
                    (hp.2 j (Set.mem_univ j)).2 (hBsymm.2.1 i j)
              _ = b₀ := by rw [← Finset.sum_mul, hBsymm.2.2 i, one_mul]
          exact ⟨by linarith [mul_nonneg hc h0], by linarith [mul_le_mul_of_nonneg_left h1 hc]⟩
        have h1 : ContinuousOn (fun p : (Pairs n → ℝ) × (Fin n → ℝ) =>
            Υ (θ (R.eval G D p.1 i)) (a + c * ∑ j, walkMatrix G D i j * p.2 j)) (Kball ×ˢ Ky) :=
          hΥ_cont.comp (((hθ_cont.comp ((R.continuous_eval G D i).comp continuous_fst)).prodMk
            hr_cont).continuousOn) fun p hp =>
              ⟨⟨(hθ_range _).1.le, (hθ_range _).2.le⟩, hr_mem p hp⟩
        have h2 : ContinuousOn (fun p : (Pairs n → ℝ) × (Fin n → ℝ) =>
            ∫ z, Υ (θ (A.mulVec z)) (a + c * ∑ j, walkMatrix G D i j * p.2 j)
              ∂(stdGaussian (Fin R.K))) (Kball ×ˢ Ky) := by
          -- Lipschitz in `r` gives continuity directly!
          rw [Metric.continuousOn_iff]
          intro p₀ hp₀ εc hεc
          have hr_c := Metric.continuous_iff.mp hr_cont p₀ (εc / (LΥ + 1)) (by positivity)
          obtain ⟨δc, hδc, hrc⟩ := hr_c
          refine ⟨δc, hδc, fun p hp hdist => ?_⟩
          have hr_close : |a + c * ∑ j, walkMatrix G D i j * p.2 j -
              (a + c * ∑ j, walkMatrix G D i j * p₀.2 j)| < εc / (LΥ + 1) := by
            simpa [Real.dist_eq] using hrc p hdist
          have hmul_cont : Continuous (fun z : Fin R.K → ℝ => A.mulVec z) := continuous_mulVec A
          have hint1 : Integrable (fun z => Υ (θ (A.mulVec z))
              (a + c * ∑ j, walkMatrix G D i j * p.2 j)) (stdGaussian (Fin R.K)) :=
            Integrable.of_bound (hΥ_cont.comp_continuous ((hθ_cont.comp hmul_cont).prodMk continuous_const)
              fun z => ⟨⟨(hθ_range _).1.le, (hθ_range _).2.le⟩, hr_mem p hp⟩).aestronglyMeasurable (M / 2)
              (ae_of_all _ fun z => by
                rw [Real.norm_eq_abs]; exact hΥ_bd _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hr_mem p hp))
          have hint2 : Integrable (fun z => Υ (θ (A.mulVec z))
              (a + c * ∑ j, walkMatrix G D i j * p₀.2 j)) (stdGaussian (Fin R.K)) :=
            Integrable.of_bound (hΥ_cont.comp_continuous ((hθ_cont.comp hmul_cont).prodMk continuous_const)
              fun z => ⟨⟨(hθ_range _).1.le, (hθ_range _).2.le⟩, hr_mem p₀ hp₀⟩).aestronglyMeasurable (M / 2)
              (ae_of_all _ fun z => by
                rw [Real.norm_eq_abs]; exact hΥ_bd _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hr_mem p₀ hp₀))
          rw [Real.dist_eq, ← integral_sub hint1 hint2]
          calc _ ≤ ∫ z, |Υ (θ (A.mulVec z)) (a + c * ∑ j, walkMatrix G D i j * p.2 j) -
                  Υ (θ (A.mulVec z)) (a + c * ∑ j, walkMatrix G D i j * p₀.2 j)|
                  ∂(stdGaussian (Fin R.K)) := abs_integral_le_integral_abs
            _ ≤ ∫ _z, LΥ * |a + c * ∑ j, walkMatrix G D i j * p.2 j -
                  (a + c * ∑ j, walkMatrix G D i j * p₀.2 j)| ∂(stdGaussian (Fin R.K)) :=
                integral_mono (hint1.sub hint2).abs (integrable_const _) fun z =>
                  hΥ_lip _ ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩ _ (hr_mem p hp) _ (hr_mem p₀ hp₀)
            _ = LΥ * |a + c * ∑ j, walkMatrix G D i j * p.2 j -
                  (a + c * ∑ j, walkMatrix G D i j * p₀.2 j)| := by
                rw [integral_const, probReal_univ, one_smul]
            _ < εc := by
                have h1 : LΥ * (εc / (LΥ + 1)) < εc := by
                  rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
                  linarith [mul_pos (show (0 : ℝ) < 1 by norm_num) hεc]
                have h2 : LΥ * |a + c * ∑ j, walkMatrix G D i j * p.2 j -
                    (a + c * ∑ j, walkMatrix G D i j * p₀.2 j)| ≤ LΥ * (εc / (LΥ + 1)) :=
                  mul_le_mul_of_nonneg_left hr_close.le hLΥ
                linarith
        exact h1.sub h2
      have huc := hKcomp.uniformContinuousOn_of_continuous hF_cont
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δu, hδu, hu⟩ := huc (δs / 2) (half_pos hδs)
      refine ⟨min 1 δu, lt_min zero_lt_one hδu, fun g hg => ?_⟩
      have hg_ball : g ∈ Kball := Metric.mem_closedBall.mpr (le_trans hg.le (min_le_left _ _))
      have hg0_ball : g₀ ∈ Kball := Metric.mem_closedBall_self zero_le_one
      have hpt_close : ∀ y ∈ Ky,
          abs (|functionalA R θ A Υ G D (fun i => a + c * ∑ j, walkMatrix G D i j * y j) g| -
            |functionalA R θ A Υ G D (fun i => a + c * ∑ j, walkMatrix G D i j * y j) g₀|) ≤ δs / 2 := by
        intro y hy
        have hdist_p : dist (g, y) (g₀, y) < δu := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact lt_of_lt_of_le hg (min_le_right _ _)
        exact (Real.dist_eq _ _ ▸ hu (g, y) ⟨hg_ball, hy⟩ (g₀, y) ⟨hg0_ball, hy⟩ hdist_p).le
      have hsup_le : ∀ a₁ a₂ : Pairs n → ℝ,
          (∀ y ∈ Ky, |functionalA R θ A Υ G D (fun i => a + c * ∑ j, walkMatrix G D i j * y j) a₁| ≤
            |functionalA R θ A Υ G D (fun i => a + c * ∑ j, walkMatrix G D i j * y j) a₂| + δs / 2) →
          supVal a₁ ≤ supVal a₂ + δs / 2 := by
        intro a₁ a₂ hle
        refine csSup_le ⟨_, fun _ => 0, fun _ => ⟨le_rfl, hb₀⟩, rfl⟩ ?_
        rintro v ⟨y, hy, rfl⟩
        have hyK : y ∈ Ky := fun i _ => hy i
        have hmem2 : |functionalA R θ A Υ G D (fun i => a + c * ∑ j, walkMatrix G D i j * y j) a₂| ∈
            {v : ℝ | ∃ y : Fin n → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) b₀) ∧
              v = |functionalA R θ A Υ G D (fun i => a + c * ∑ j, walkMatrix G D i j * y j) a₂|} :=
          ⟨y, hy, rfl⟩
        have hbdd2 : BddAbove {v : ℝ | ∃ y : Fin n → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) b₀) ∧
            v = |functionalA R θ A Υ G D (fun i => a + c * ∑ j, walkMatrix G D i j * y j) a₂|} :=
          ⟨M, by
            rintro w ⟨y', hy', rfl⟩
            refine hA_bd D n G hn _ (fun i => ?_) a₂
            have h0 : 0 ≤ ∑ j, walkMatrix G D i j * y' j :=
              Finset.sum_nonneg fun j _ => mul_nonneg (hBsymm.2.1 i j) (hy' j).1
            have h1 : ∑ j, walkMatrix G D i j * y' j ≤ b₀ := by
              calc _ ≤ ∑ j, walkMatrix G D i j * b₀ :=
                    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy' j).2 (hBsymm.2.1 i j)
                _ = b₀ := by rw [← Finset.sum_mul, hBsymm.2.2 i, one_mul]
            exact ⟨by linarith [mul_nonneg hc h0], by linarith [mul_le_mul_of_nonneg_left h1 hc]⟩⟩
        exact (hle y hyK).trans (add_le_add (le_csSup hbdd2 hmem2) (le_refl _))
      have h1 := hsup_le g g₀ fun y hy => by linarith [(abs_le.mp (hpt_close y hy)).2]
      have h2 := hsup_le g₀ g fun y hy => by linarith [(abs_le.mp (hpt_close y hy)).1]
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    exact Integrable.of_bound hcont.aestronglyMeasurable M (ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (hsup_bd g).1]; exact (hsup_bd g).2)
  -- Final integral bound using `lintegral` so we don't need separate measurability of `BadNet`
  let BadAll : Set (Pairs n → ℝ) := (goodEvent G D Cρ R.allSubterms)ᶜ ∪ BadNet
  have hBadAll_prob : (stdGaussian (Pairs n)) BadAll ≤ ENNReal.ofReal (η / (2 * M) + ρ) := by
    have hn_ge_D : (D : ℝ) ≤ (n : ℝ) := by
      have := degree_add_one_le_card_of_regular hn G hreg
      exact_mod_cast (by omega : D ≤ n)
    have hDexp_lt : 2 * Real.log (4 * M / η + 2) / cRate < (D : ℝ) :=
      lt_of_lt_of_le hD_exp (by exact_mod_cast hD_exp')
    have h2exp_le : 2 * Real.exp (-((cRate / 2) * (n : ℝ))) ≤ η / (2 * M) := by
      have h1 : Real.log (4 * M / η + 2) < (cRate / 2) * (D : ℝ) := by
        have := (div_lt_iff₀ hcRate).mp hDexp_lt; linarith
      have h2 : 4 * M / η + 2 < Real.exp ((cRate / 2) * (n : ℝ)) := by
        have hpos : 0 < 4 * M / η + 2 := by positivity
        calc 4 * M / η + 2 = Real.exp (Real.log (4 * M / η + 2)) := (Real.exp_log hpos).symm
          _ < Real.exp ((cRate / 2) * (D : ℝ)) := Real.exp_lt_exp.mpr h1
          _ ≤ Real.exp ((cRate / 2) * (n : ℝ)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn_ge_D (by positivity))
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have h3 : 4 * M < Real.exp ((cRate / 2) * (n : ℝ)) * η := by
        have h4 : 4 * M / η < Real.exp ((cRate / 2) * (n : ℝ)) := by linarith
        exact (div_lt_iff₀ hη).mp h4
      linarith
    calc (stdGaussian (Pairs n)) BadAll
        ≤ (stdGaussian (Pairs n)) (goodEvent G D Cρ R.allSubterms)ᶜ +
          (stdGaussian (Pairs n)) BadNet := measure_union_le _ _
      _ ≤ ENNReal.ofReal ρ + ENNReal.ofReal (2 * Real.exp (-((cRate / 2) * (n : ℝ)))) :=
          add_le_add (hgood_prob D n G hD1 hn hreg) hBadNet_prob
      _ ≤ ENNReal.ofReal ρ + ENNReal.ofReal (η / (2 * M)) :=
          add_le_add (le_refl _) (ENNReal.ofReal_le_ofReal h2exp_le)
      _ = ENNReal.ofReal (η / (2 * M) + ρ) := by
          rw [← ENNReal.ofReal_add hρ_pos.le (by positivity), add_comm]
  -- Pointwise `ENNReal` bound on `supVal` using `toMeasurable` of `BadAll`
  let BadMeas : Set (Pairs n → ℝ) := toMeasurable (stdGaussian (Pairs n)) BadAll
  have hBadMeas_meas : MeasurableSet BadMeas := measurableSet_toMeasurable _ _
  have hBadMeas_prob : (stdGaussian (Pairs n)) BadMeas ≤ ENNReal.ofReal (η / (2 * M) + ρ) := by
    rw [measure_toMeasurable]
    exact hBadAll_prob
  have hdom : ∀ g : Pairs n → ℝ,
      supVal g ≤ 3 * η + Set.indicator BadMeas (fun _ => M) g := by
    intro g
    by_cases hg : g ∈ BadMeas
    · rw [Set.indicator_of_mem hg]
      linarith [(hsup_bd g).2]
    · rw [Set.indicator_of_notMem hg, add_zero]
      have hnot : g ∉ BadAll := fun h => hg (subset_toMeasurable _ _ h)
      simp only [BadAll, Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      exact hsup_good g hnot.1 hnot.2
  have hint_ind : Integrable (Set.indicator BadMeas (fun _ => M)) (stdGaussian (Pairs n)) :=
    (integrable_const M).indicator hBadMeas_meas
  have hdom_int : Integrable (fun g => 3 * η + Set.indicator BadMeas (fun _ => M) g)
      (stdGaussian (Pairs n)) := (integrable_const (3 * η)).add hint_ind
  have hmono := integral_mono hsup_int hdom_int hdom
  rw [integral_add (integrable_const _) hint_ind, integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hBadMeas_meas, smul_eq_mul, mul_comm] at hmono
  have hreal_prob : (stdGaussian (Pairs n)).real BadMeas ≤ η / (2 * M) + ρ := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hBadMeas_prob
  have hMprob : M * (stdGaussian (Pairs n)).real BadMeas ≤ η := by
    have h1 : M * (η / (2 * M) + ρ) = η / 2 + M * ρ := by field_simp [hMpos.ne']
    linarith [mul_le_mul_of_nonneg_left hreal_prob hMpos.le, hMρ]
  linarith [hη_def]

end SpinGlassHighDim
