-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Spectral covering nets (Lemma A.3 / `lem:net`)

For a symmetric nonnegative stochastic `n × n` matrix `T`, we construct a deterministic finite
`‖·‖_{2,n}`-net for `T([-C, C]^n)` clipped to any coordinate interval `[a, b]` containing the image:
* `euclidean_closedBall_covering`: volume-packing bound in `ℝ^M`, yielding an `α`-net of size at
  most `(1 + 2 C / α)^M` for `Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) C`;
* `lemma_A_3_nonasymptotic`: nonasymptotic spectral truncation + clipping net for `T([-C, C]^n)`
  at `‖·‖_{2,n}`-mesh `(1 + C) α` and size at most `(1 + 2 C / α)^{tr(T²) / α²}`;
* `lemma_A_3_proof`: asymptotic form (`tr T² = o(n)` gives nets of vanishing mesh and size
  `exp(o(n))`, clipped to any interval containing the image).
-/

@[expose] public section

namespace SpinGlassHighDim

open MeasureTheory Filter Topology BigOperators

/-! ## Coordinatewise clipping -/

/-- Coordinatewise clipping to `[a, b]`. -/
def clipInterval (a b x : ℝ) : ℝ := max a (min b x)

theorem clipInterval_mem {a b x : ℝ} (hab : a ≤ b) :
    clipInterval a b x ∈ Set.Icc a b := by
  unfold clipInterval
  exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem clipInterval_of_mem {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    clipInterval a b x = x := by
  unfold clipInterval
  rw [min_eq_right hx.2, max_eq_right hx.1]

theorem abs_clipInterval_sub_le (a b x y : ℝ) :
    |clipInterval a b x - clipInterval a b y| ≤ |x - y| := by
  unfold clipInterval
  have h1 : |max a (min b x) - max a (min b y)| ≤ |min b x - min b y| := by
    rcases le_total a (min b x) with hax | hxa <;> rcases le_total a (min b y) with hay | hya
    · rw [max_eq_right hax, max_eq_right hay]
    · rw [max_eq_right hax, max_eq_left hya, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hxa, max_eq_right hay, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hxa, max_eq_left hya, sub_self, abs_zero]; exact abs_nonneg _
  have h2 : |min b x - min b y| ≤ |x - y| := by
    rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
    · rw [min_eq_left hbx, min_eq_left hby, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hbx, min_eq_right hyb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hxb, min_eq_left hby, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right hxb, min_eq_right hyb]
  exact h1.trans h2

theorem norm2n_clip_sub_le {n : ℕ} (a b : ℝ) (x y : Fin n → ℝ) :
    norm2n (fun i => clipInterval a b (x i) - clipInterval a b (y i)) ≤
      norm2n (fun i => x i - y i) := by
  unfold norm2n
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine Finset.sum_le_sum fun i _ => ?_
  have h := abs_clipInterval_sub_le a b (x i) (y i)
  nlinarith [sq_abs (clipInterval a b (x i) - clipInterval a b (y i)), sq_abs (x i - y i),
    abs_nonneg (clipInterval a b (x i) - clipInterval a b (y i)), abs_nonneg (x i - y i)]

theorem norm2n_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ norm2n x := Real.sqrt_nonneg _

theorem norm2n_eq_euclidean {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    norm2n x = ‖WithLp.toLp 2 x‖ / Real.sqrt n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold norm2n
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _), div_eq_inv_mul]

theorem norm2n_add_le {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) :
    norm2n (fun i => x i + y i) ≤ norm2n x + norm2n y := by
  rw [norm2n_eq_euclidean hn, norm2n_eq_euclidean hn, norm2n_eq_euclidean hn, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have h : WithLp.toLp 2 (fun i => x i + y i) = WithLp.toLp 2 x + WithLp.toLp 2 y := by
    ext i; rfl
  rw [h]
  exact norm_add_le _ _

theorem norm2n_sub_le {n : ℕ} (hn : 0 < n) (x y z : Fin n → ℝ) :
    norm2n (fun i => x i - z i) ≤ norm2n (fun i => x i - y i) + norm2n (fun i => y i - z i) := by
  have h : (fun i => x i - z i) = fun i => (x i - y i) + (y i - z i) := by
    funext i; ring
  rw [h]
  exact norm2n_add_le hn _ _

/-! ## Euclidean ball volume-packing covering bound -/

/-- Packing bound: any finite `α`-separated subset of `closedBall (0 : ℝ^M) C` has cardinality at
most `(1 + 2 C / α) ^ M`. -/
theorem euclidean_separated_card_le {M : ℕ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (F : Finset (EuclideanSpace ℝ (Fin M)))
    (hFsub : ∀ x ∈ F, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) C)
    (hFsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → α < dist x y) :
    (F.card : ℝ) ≤ (1 + 2 * C / α) ^ M := by
  by_cases hM : M = 0
  · subst hM
    have hcard : F.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      ext i; exact Fin.elim0 i
    simpa using (show (F.card : ℝ) ≤ 1 by exact_mod_cast hcard)
  · have hr : 0 < α / 2 := half_pos hα
    have hdisj : Set.Pairwise (F : Set (EuclideanSpace ℝ (Fin M)))
        fun x y => Disjoint (Metric.ball x (α / 2)) (Metric.ball y (α / 2)) := by
      intro x hx y hy hxy
      rw [Set.disjoint_left]
      intro z hzx hzy
      have h1 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      have h2 : dist x z < α / 2 := by rwa [dist_comm]
      have h3 : dist z y < α / 2 := hzy
      have h4 : α < dist x y := hFsep x hx y hy hxy
      linarith
    have hsub : (⋃ x ∈ F, Metric.ball x (α / 2)) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin M)) (C + α / 2) := by
      intro z hz
      simp only [Set.mem_iUnion, Metric.mem_ball] at hz ⊢
      obtain ⟨x, hx, hzx⟩ := hz
      have hxC : dist x 0 ≤ C := hFsub x hx
      calc dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
        _ < α / 2 + C := by linarith
        _ = C + α / 2 := add_comm _ _
    have hvol_le : volume (⋃ x ∈ F, Metric.ball x (α / 2)) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin M)) (C + α / 2)) :=
      measure_mono hsub
    have hvol_sum : volume (⋃ x ∈ F, Metric.ball x (α / 2)) =
        ∑ x ∈ F, volume (Metric.ball x (α / 2)) := by
      rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    rw [hvol_sum] at hvol_le
    have : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero hM⟩⟩
    have hball : ∀ (x : EuclideanSpace ℝ (Fin M)) (r : ℝ), 0 < r →
        volume (Metric.ball x r) =
          ENNReal.ofReal r ^ M * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin M)) 1) := by
      intro x r hr'
      rw [Measure.addHaar_ball volume x hr'.le, finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow hr'.le]
    have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin M)) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hball_ne_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin M)) 1) ≠ ⊤ :=
      (measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin M))) (r := 1)).ne
    have hsum_eq : ∑ x ∈ F, volume (Metric.ball x (α / 2)) =
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin M)) 1) *
          ((F.card : ENNReal) * ENNReal.ofReal (α / 2) ^ M) := by
      simp_rw [hball _ _ hr, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_eq, hball 0 (C + α / 2) (by positivity), mul_comm (ENNReal.ofReal (C + α / 2) ^ M)] at hvol_le
    have hmul : (F.card : ENNReal) * ENNReal.ofReal (α / 2) ^ M ≤
        ENNReal.ofReal (C + α / 2) ^ M :=
      (ENNReal.mul_le_mul_iff_right hball_pos.ne' hball_ne_top).1 hvol_le
    have hreal : (F.card : ℝ) * (α / 2) ^ M ≤ (C + α / 2) ^ M := by
      have h1 : (F.card : ENNReal) * ENNReal.ofReal (α / 2) ^ M =
          ENNReal.ofReal ((F.card : ℝ) * (α / 2) ^ M) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow hr.le]
      have h2 : ENNReal.ofReal (C + α / 2) ^ M = ENNReal.ofReal ((C + α / 2) ^ M) :=
        (ENNReal.ofReal_pow (by positivity) M).symm
      rw [h1, h2] at hmul
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmul
    have hpow_pos : 0 < (α / 2) ^ M := pow_pos hr M
    have hdiv : (F.card : ℝ) ≤ ((C + α / 2) / (α / 2)) ^ M := by
      rw [div_pow, le_div_iff₀ hpow_pos]
      exact hreal
    have heq : (C + α / 2) / (α / 2) = 1 + 2 * C / α := by
      field_simp
      ring
    rwa [heq] at hdiv

/-- Covering bound: `Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) C` admits a finite `α`-net
of size at most `(1 + 2 C / α) ^ M`. -/
theorem euclidean_closedBall_covering {M : ℕ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin M)),
      (N.card : ℝ) ≤ (1 + 2 * C / α) ^ M ∧
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) C,
        ∃ x ∈ N, ‖y - x‖ ≤ α := by
  classical
  let B : ℕ := ⌊(1 + 2 * C / α) ^ M⌋₊
  let P : ℕ → Prop := fun k => ∃ F : Finset (EuclideanSpace ℝ (Fin M)),
    F.card = k ∧
    (∀ x ∈ F, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) C) ∧
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → α < dist x y)
  have hP0 : P 0 := ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hPbound : ∀ k, P k → k ≤ B := by
    rintro k ⟨F, rfl, hsub, hsep⟩
    exact Nat.le_floor (euclidean_separated_card_le hC hα F hsub hsep)
  let kMax := Nat.findGreatest P B
  have hkMax : P kMax := Nat.findGreatest_spec (Nat.zero_le B) hP0
  obtain ⟨N, hNcard, hNsub, hNsep⟩ := hkMax
  refine ⟨N, ?_, ?_⟩
  · exact euclidean_separated_card_le hC hα N hNsub hNsep
  · intro y hy
    by_contra hnone
    push Not at hnone
    have hyN : y ∉ N := fun hmem => by
      have := hnone y hmem
      simp [norm_zero] at this
      linarith
    have hFsub : ∀ x ∈ insert y N, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) C := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxN
      · exact hy
      · exact hNsub x hxN
    have hFsep : ∀ x ∈ insert y N, ∀ z ∈ insert y N, x ≠ z → α < dist x z := by
      intro x hx z hz hxz
      rcases Finset.mem_insert.mp hx with rfl | hxN <;>
        rcases Finset.mem_insert.mp hz with rfl | hzN
      · exact absurd rfl hxz
      · rw [dist_eq_norm]; exact hnone z hzN
      · rw [dist_comm, dist_eq_norm]; exact hnone x hxN
      · exact hNsep x hxN z hzN hxz
    have hPsucc : P (kMax + 1) :=
      ⟨insert y N, by rw [Finset.card_insert_of_notMem hyN, hNcard], hFsub, hFsep⟩
    have hleB : kMax + 1 ≤ B := hPbound (kMax + 1) hPsucc
    have hle : kMax + 1 ≤ kMax := Nat.le_findGreatest hleB hPsucc
    omega

/-! ## Spectral bounds for symmetric nonnegative stochastic matrices -/

/-- For a symmetric nonnegative stochastic matrix `T`, `‖T v‖_2² ≤ ‖v‖_2²`. -/
theorem stochSymm_norm_mulVec_sq_le {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsStochSymm T) (v : Fin n → ℝ) :
    ∑ i : Fin n, (T.mulVec v i) ^ 2 ≤ ∑ j : Fin n, v j ^ 2 := by
  obtain ⟨hSymm, hNN, hRow⟩ := hT
  have hrow_sq : ∀ i : Fin n, (∑ j : Fin n, T i j * v j) ^ 2 ≤ ∑ j : Fin n, T i j * v j ^ 2 := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun j => Real.sqrt (T i j)) (fun j => Real.sqrt (T i j) * v j)
    have h1 : ∑ j : Fin n, Real.sqrt (T i j) * (Real.sqrt (T i j) * v j) =
        ∑ j : Fin n, T i j * v j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hNN i j)]
    have h2 : ∑ j : Fin n, Real.sqrt (T i j) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hNN i _)]
      exact hRow i
    have h3 : ∑ j : Fin n, (Real.sqrt (T i j) * v j) ^ 2 = ∑ j : Fin n, T i j * v j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hNN i j)]
    rw [h1, h2, h3, one_mul] at hcs
    exact hcs
  calc ∑ i : Fin n, (T.mulVec v i) ^ 2
      = ∑ i : Fin n, (∑ j : Fin n, T i j * v j) ^ 2 := rfl
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, T i j * v j ^ 2 := Finset.sum_le_sum fun i _ => hrow_sq i
    _ = ∑ j : Fin n, (∑ i : Fin n, T i j) * v j ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ = ∑ j : Fin n, v j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcol : ∑ i : Fin n, T i j = 1 := by
          have := hRow j
          convert this using 1
          refine Finset.sum_congr rfl fun i _ => ?_
          have h := congrFun (congrFun hSymm i) j
          simpa [Matrix.transpose_apply] using h.symm
        rw [hcol, one_mul]

theorem isHermitian_of_isSymm {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsSymm) :
    T.IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose] using congrFun (congrFun hT i) j

/-- For a real symmetric matrix `T`, `tr(T²) = ∑ k, (eigenvalues k)²`. -/
theorem symm_trace_sq_eq_sum_eig_sq {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsSymm) :
    (T * T).trace = ∑ k : Fin n, (isHermitian_of_isSymm hT).eigenvalues k ^ 2 := by
  have hH : T.IsHermitian := isHermitian_of_isSymm hT
  have hdiag := hH.spectral_theorem
  have hUs : (star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  set U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hT_eq : T = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hdiag
  have hTT : T * T = U * (D * D) * star U := by
    calc T * T = (U * D * star U) * (U * D * star U) := by rw [hT_eq]
      _ = U * D * (star U * U) * D * star U := by simp [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUs, Matrix.mul_one]; simp [Matrix.mul_assoc]
  rw [hTT, Matrix.trace_mul_cycle, hUs, Matrix.one_mul]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq, sq]

/-! ## Nonasymptotic and asymptotic Lemma A.3 (`lem:net`) -/

/-- Nonasymptotic Lemma A.3 (`lem:net`): for any symmetric nonnegative stochastic `n × n` matrix
`T` (`n ≥ 1`), `C ≥ 0`, `α > 0`, and clipping interval `[a, b]` with `a ≤ b`, there is a
deterministic finite net `net ⊆ [a, b]^n` such that:
1. `(net.card : ℝ) ≤ (1 + 2 * C / α) ^ ⌊(T * T).trace / α ^ 2⌋₊`, and
2. for every `v` with `∀ i, |v i| ≤ C` and `∀ i, T.mulVec v i ∈ [a, b]`, there is `w ∈ net` with
   `‖T v - w‖_{2,n} ≤ (1 + C) * α`. -/
theorem lemma_A_3_nonasymptotic {n : ℕ} (hn : 0 < n) (T : Matrix (Fin n) (Fin n) ℝ)
    (hT : IsStochSymm T) {C α a b : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hab : a ≤ b) :
    ∃ net : Finset (Fin n → ℝ),
      (∀ w ∈ net, ∀ i, w i ∈ Set.Icc a b) ∧
      (net.card : ℝ) ≤ (1 + 2 * C / α) ^ ⌊(T * T).trace / α ^ 2⌋₊ ∧
      ∀ v : Fin n → ℝ, (∀ i, |v i| ≤ C) → (∀ i, T.mulVec v i ∈ Set.Icc a b) →
        ∃ w ∈ net, norm2n (fun i => T.mulVec v i - w i) ≤ (1 + C) * α := by
  classical
  have hH : T.IsHermitian := isHermitian_of_isSymm hT.1
  let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hH.eigenvectorBasis
  let μ : Fin n → ℝ := hH.eigenvalues
  let Sbig : Finset (Fin n) := Finset.univ.filter fun k => α ≤ |μ k|
  let M : ℕ := Sbig.card
  have hM_le : M ≤ ⌊(T * T).trace / α ^ 2⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (sq_pos_of_pos hα), symm_trace_sq_eq_sum_eig_sq hT.1]
    calc (M : ℝ) * α ^ 2
        = ∑ _k ∈ Sbig, α ^ 2 := by simp [M]
      _ ≤ ∑ k ∈ Sbig, μ k ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hμ : α ≤ |μ k| := (Finset.mem_filter.mp hk).2
          nlinarith [sq_abs (μ k), abs_nonneg (μ k)]
      _ ≤ ∑ k : Fin n, μ k ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg (μ k)
  obtain ⟨N, hNcard, hNcov⟩ := euclidean_closedBall_covering (M := M) hC hα
  let eqv : Fin M ≃ Sbig := (Fintype.equivFinOfCardEq (by simp [M])).symm
  let decode : EuclideanSpace ℝ (Fin M) → (Fin n → ℝ) := fun c i =>
    clipInterval a b (Real.sqrt n * (∑ j : Fin M, c j * (e (eqv j)).ofLp i))
  let net : Finset (Fin n → ℝ) := N.image decode
  refine ⟨net, ?_, ?_, ?_⟩
  · intro w hw i
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hw
    exact clipInterval_mem hab
  · have hbase1 : 1 ≤ 1 + 2 * C / α := by
      have h0 : 0 ≤ 2 * C / α := by positivity
      linarith
    calc (net.card : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ (1 + 2 * C / α) ^ M := hNcard
      _ ≤ (1 + 2 * C / α) ^ ⌊(T * T).trace / α ^ 2⌋₊ :=
          pow_le_pow_right₀ hbase1 hM_le
  · intro v hvC hvab
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    let Tx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (T.mulVec v)
    have hcoeff : ∀ k : Fin n, @inner ℝ _ _ (e k) Tx = μ k * @inner ℝ _ _ (e k) x := by
      intro k
      have heig : T.mulVec (e k).ofLp = μ k • (e k).ofLp := hH.mulVec_eigenvectorBasis k
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Tx, x]
      have hsymm_sum : ∑ i : Fin n, T.mulVec v i * (e k).ofLp i =
          ∑ j : Fin n, v j * T.mulVec (e k).ofLp j := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hs := congrFun (congrFun hT.1 j) i
        simp only [Matrix.transpose_apply] at hs
        rw [hs]; ring
      rw [hsymm_sum, heig, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    -- Define the big-eigenvalue coordinate vector `c₀ ∈ closedBall 0 C`
    let c₀ : EuclideanSpace ℝ (Fin M) :=
      WithLp.toLp 2 fun j : Fin M => (Real.sqrt n)⁻¹ * @inner ℝ _ _ (e (eqv j)) Tx
    have hc₀_mem : c₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) C := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖c₀‖ ^ 2 ≤ C ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [c₀, Real.norm_eq_abs, sq_abs, mul_pow,
          inv_pow, Real.sq_sqrt hnpos.le]
        rw [← Finset.mul_sum]
        have hsum_le : ∑ j : Fin M, (@inner ℝ _ _ (e (eqv j)) Tx) ^ 2 ≤ ‖Tx‖ ^ 2 := by
          have h1 : ∑ j : Fin M, (@inner ℝ _ _ (e (eqv j)) Tx) ^ 2 =
              ∑ k ∈ Sbig, (@inner ℝ _ _ (e k) Tx) ^ 2 := by
            rw [← Finset.sum_coe_sort Sbig]
            exact Fintype.sum_equiv eqv _ _ fun _ => rfl
          rw [h1, ← e.sum_sq_norm_inner_right Tx]
          simp only [Real.norm_eq_abs, sq_abs]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        have hTx_le : ‖Tx‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Tx, x, Real.norm_eq_abs, sq_abs]
          exact stochSymm_norm_mulVec_sq_le hT v
        have hx_le : ‖x‖ ^ 2 ≤ n * C ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [x, Real.norm_eq_abs, sq_abs]
          calc ∑ i : Fin n, v i ^ 2 ≤ ∑ _i : Fin n, C ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hi := hvC i
                nlinarith [sq_abs (v i), abs_nonneg (v i)]
            _ = n * C ^ 2 := by simp
        calc (n : ℝ)⁻¹ * ∑ j : Fin M, (@inner ℝ _ _ (e (eqv j)) Tx) ^ 2
            ≤ (n : ℝ)⁻¹ * (n * C ^ 2) :=
              mul_le_mul_of_nonneg_left (hsum_le.trans (hTx_le.trans hx_le)) (by positivity)
          _ = C ^ 2 := by field_simp
      nlinarith [norm_nonneg c₀]
    obtain ⟨c, hcN, hcdist⟩ := hNcov c₀ hc₀_mem
    refine ⟨decode c, Finset.mem_image_of_mem decode hcN, ?_⟩
    -- Compare unclipped approximation `u = √n • ∑ j, c j • e (eqv j)` to `Tx`
    let u : EuclideanSpace ℝ (Fin n) := Real.sqrt n • ∑ j : Fin M, c j • e (eqv j)
    have hclip_le : norm2n (fun i => T.mulVec v i - decode c i) ≤
        norm2n (fun i => T.mulVec v i - u.ofLp i) := by
      have h1 : (fun i => T.mulVec v i - decode c i) =
          fun i => clipInterval a b (T.mulVec v i) - clipInterval a b (u.ofLp i) := by
        funext i
        rw [clipInterval_of_mem (hvab i)]
        simp [decode, u, PiLp.smul_apply, Finset.sum_apply]
      rw [h1]
      exact norm2n_clip_sub_le a b (T.mulVec v) u.ofLp
    -- Split `Tx - u` in orthonormal basis `e`
    have hTx_u_sq : ‖Tx - u‖ ^ 2 ≤ ((1 + C) * α) ^ 2 * n := by
      have horth : ‖Tx - u‖ ^ 2 = ∑ k : Fin n, (@inner ℝ _ _ (e k) (Tx - u)) ^ 2 := by
        rw [← e.sum_sq_norm_inner_right (Tx - u)]
        simp only [Real.norm_eq_abs, sq_abs]
      have hu_inner : ∀ k : Fin n, @inner ℝ _ _ (e k) u =
          if hk : k ∈ Sbig then Real.sqrt n * c (eqv.symm ⟨k, hk⟩) else 0 := by
        intro k
        simp only [u, real_inner_smul_right, inner_sum]
        by_cases hk : k ∈ Sbig
        · simp only [hk, ↓reduceDIte]
          congr 1
          rw [Finset.sum_eq_single (eqv.symm ⟨k, hk⟩)]
          · have hkeq : (eqv (eqv.symm ⟨k, hk⟩) : Fin n) = k := by simp
            rw [hkeq, real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, mul_one]
          · intro j _ hj
            have hne : (eqv j : Fin n) ≠ k := by
              intro heq
              apply hj
              have hsub : eqv j = ⟨k, hk⟩ := Subtype.ext heq
              simpa using congrArg eqv.symm hsub
            rw [e.orthonormal.2 hne.symm, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hk, ↓reduceDIte]
          have h0 : ∑ j : Fin M, c j * @inner ℝ _ _ (e k) (e (eqv j)) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : k ≠ (eqv j : Fin n) := fun heq => hk (heq ▸ (eqv j).2)
            rw [e.orthonormal.2 hne, mul_zero]
          rw [h0, mul_zero]
      rw [horth, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => α ≤ |μ k|)]
      have hbig_sum : ∑ k ∈ Sbig, (@inner ℝ _ _ (e k) (Tx - u)) ^ 2 ≤ α ^ 2 * n := by
        have h1 : ∑ k ∈ Sbig, (@inner ℝ _ _ (e k) (Tx - u)) ^ 2 =
            n * ‖c₀ - c‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← Finset.sum_coe_sort Sbig]
          symm
          refine Fintype.sum_equiv eqv _ _ fun j => ?_
          have hj_eq : eqv.symm ⟨(eqv j).1, (eqv j).2⟩ = j := eqv.symm_apply_apply j
          simp only [inner_sub_right, hu_inner (eqv j).1, (eqv j).2, ↓reduceDIte,
            hj_eq, c₀, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have hsqn : (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt hnpos.le).symm
          calc (n : ℝ) * ((Real.sqrt n)⁻¹ * @inner ℝ _ _ (e (eqv j)) Tx - c.ofLp j) ^ 2
              = (Real.sqrt n * ((Real.sqrt n)⁻¹ * @inner ℝ _ _ (e (eqv j)) Tx - c.ofLp j)) ^ 2 := by
                  rw [mul_pow, ← hsqn]
            _ = (@inner ℝ _ _ (e (eqv j)) Tx - Real.sqrt n * c.ofLp j) ^ 2 := by
                  congr 1; field_simp
        rw [h1]
        have hcd : ‖c₀ - c‖ ^ 2 ≤ α ^ 2 := by
          have := hcdist
          nlinarith [norm_nonneg (c₀ - c)]
        nlinarith
      have hsmall_sum : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ α ≤ |μ k|),
          (@inner ℝ _ _ (e k) (Tx - u)) ^ 2 ≤ (C * α) ^ 2 * n := by
        have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ α ≤ |μ k|),
            (@inner ℝ _ _ (e k) (Tx - u)) ^ 2 ≤
            α ^ 2 * ∑ k : Fin n, (@inner ℝ _ _ (e k) x) ^ 2 := by
          rw [Finset.mul_sum]
          calc ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ α ≤ |μ k|),
                (@inner ℝ _ _ (e k) (Tx - u)) ^ 2
              = ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ α ≤ |μ k|),
                (μ k * @inner ℝ _ _ (e k) x) ^ 2 := by
                  refine Finset.sum_congr rfl fun k hk => ?_
                  have hk' : k ∉ Sbig := by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sbig] at hk ⊢
                    exact hk
                  rw [inner_sub_right, hu_inner k, dite_eq_right_iff.mpr (fun h => absurd h hk'),
                    sub_zero, hcoeff k]
            _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ α ≤ |μ k|),
                α ^ 2 * (@inner ℝ _ _ (e k) x) ^ 2 := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  have hlt : |μ k| < α := not_le.mp (Finset.mem_filter.mp hk).2
                  rw [mul_pow]
                  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                  nlinarith [sq_abs (μ k), abs_nonneg (μ k)]
            _ ≤ ∑ k : Fin n, α ^ 2 * (@inner ℝ _ _ (e k) x) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
        have hx_parseval : ∑ k : Fin n, (@inner ℝ _ _ (e k) x) ^ 2 = ‖x‖ ^ 2 := by
          rw [← e.sum_sq_norm_inner_right x]
          simp only [Real.norm_eq_abs, sq_abs]
        have hx_le : ‖x‖ ^ 2 ≤ n * C ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [x, Real.norm_eq_abs, sq_abs]
          calc ∑ i : Fin n, v i ^ 2 ≤ ∑ _i : Fin n, C ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hi := hvC i
                nlinarith [sq_abs (v i), abs_nonneg (v i)]
            _ = n * C ^ 2 := by simp
        rw [hx_parseval] at h1
        calc ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ α ≤ |μ k|),
              (@inner ℝ _ _ (e k) (Tx - u)) ^ 2
            ≤ α ^ 2 * (n * C ^ 2) := h1.trans (mul_le_mul_of_nonneg_left hx_le (sq_nonneg _))
          _ = (C * α) ^ 2 * n := by ring
      have hcomb : α ^ 2 * n + (C * α) ^ 2 * n ≤ ((1 + C) * α) ^ 2 * n := by
        have hcross : 0 ≤ 2 * C * α ^ 2 * n := by positivity
        nlinarith
      exact (add_le_add hbig_sum hsmall_sum).trans hcomb
    have hnorm_u : norm2n (fun i => T.mulVec v i - u.ofLp i) ≤ (1 + C) * α := by
      rw [norm2n_eq_euclidean hn, div_le_iff₀ hsqrt_pos]
      have hvec : WithLp.toLp 2 (fun i => T.mulVec v i - u.ofLp i) = Tx - u := by
        ext i; rfl
      rw [hvec]
      have hsq : ‖Tx - u‖ ^ 2 ≤ ((1 + C) * α * Real.sqrt n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnpos.le]
        exact hTx_u_sq
      nlinarith [norm_nonneg (Tx - u), show 0 ≤ (1 + C) * α * Real.sqrt n by positivity]
    exact hclip_le.trans hnorm_u

/-- Trace of `B²` for the normalized walk matrix `B = walkMatrix G D` of a simple `D`-regular
graph (`D ≥ 1`) is `n / D`. -/
theorem trace_walkMatrix_sq {n D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) :
    (walkMatrix G D * walkMatrix G D).trace = (n : ℝ) / (D : ℝ) := by
  have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, walkMatrix]
  have hrow : ∀ i : Fin n, ∑ j : Fin n,
      (if G.Adj i j then (D : ℝ)⁻¹ else 0) * (if G.Adj j i then (D : ℝ)⁻¹ else 0) = (D : ℝ)⁻¹ := by
    intro i
    have h1 : ∀ j : Fin n,
        (if G.Adj i j then (D : ℝ)⁻¹ else 0) * (if G.Adj j i then (D : ℝ)⁻¹ else 0) =
        if G.Adj i j then ((D : ℝ)⁻¹ * (D : ℝ)⁻¹) else 0 := by
      intro j
      by_cases h : G.Adj i j
      · simp [h, (G.adj_comm i j).mp h]
      · simp [h]
    simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun j => G.Adj i j)).card = D := by
      rw [← hreg i, ← SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.neighborFinset_eq_filter]
    rw [hcard]
    field_simp
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_mul_inv]

/-- Lemma A.3 (`lem:net`): along a sequence of symmetric nonnegative stochastic `n_k × n_k`
matrices `T_k` with `tr(T_k²) / n_k → 0`, for any `C ≥ 0` and clipping interval `[a, b]` with
`a ≤ b`, there exist deterministic clipped nets of vanishing `‖·‖_{2,n_k}` mesh and cardinality
`exp(o(n_k))`. -/
theorem lemma_A_3_proof (n : ℕ → ℕ) (hn : ∀ k, 1 ≤ n k)
    (T : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ) (hT : ∀ k, IsStochSymm (T k))
    (htr : Tendsto (fun k => ((T k) * (T k)).trace / (n k : ℝ)) atTop (𝓝 0))
    {C a b : ℝ} (hC : 0 ≤ C) (hab : a ≤ b) :
    ∀ ε > 0, ∀ c > 0, ∀ᶠ k in atTop,
      ∃ net : Finset (Fin (n k) → ℝ),
        (∀ w ∈ net, ∀ i, w i ∈ Set.Icc a b) ∧
        (net.card : ℝ) ≤ Real.exp (c * n k) ∧
        ∀ v : Fin (n k) → ℝ, (∀ i, |v i| ≤ C) → (∀ i, (T k).mulVec v i ∈ Set.Icc a b) →
          ∃ w ∈ net, norm2n (fun i => (T k).mulVec v i - w i) ≤ ε := by
  intro ε hε c hc
  set α : ℝ := ε / (1 + C) with hα_def
  have hα : 0 < α := div_pos hε (by linarith)
  have hlog_nonneg : 0 ≤ Real.log (1 + 2 * C / α) := by
    have h0 : 0 ≤ 2 * C / α := by positivity
    exact Real.log_nonneg (by linarith)
  have hthresh : 0 < c * α ^ 2 / (Real.log (1 + 2 * C / α) + 1) := by positivity
  filter_upwards [htr.eventually (gt_mem_nhds hthresh)] with k hk
  obtain ⟨net, hclip, hcard, hcov⟩ := lemma_A_3_nonasymptotic (by have := hn k; omega)
    (T k) (hT k) hC hα hab
  refine ⟨net, hclip, ?_, ?_⟩
  · have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast (by have := hn k; omega : 0 < n k)
    have hbase_pos : 0 < 1 + 2 * C / α := by positivity
    have hfl_le : (⌊((T k) * (T k)).trace / α ^ 2⌋₊ : ℝ) ≤ ((T k) * (T k)).trace / α ^ 2 := by
      refine Nat.floor_le ?_
      rw [symm_trace_sq_eq_sum_eig_sq (hT k).1]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    have hexp_le : (⌊((T k) * (T k)).trace / α ^ 2⌋₊ : ℝ) * Real.log (1 + 2 * C / α) ≤
        c * n k := by
      have htr_lt : ((T k) * (T k)).trace <
          (c * α ^ 2 / (Real.log (1 + 2 * C / α) + 1)) * n k :=
        (div_lt_iff₀ hnk_pos).mp hk
      have h1 : ((T k) * (T k)).trace / α ^ 2 * Real.log (1 + 2 * C / α) ≤ c * n k := by
        have hpos : 0 < Real.log (1 + 2 * C / α) + 1 := by linarith
        have h2 : ((T k) * (T k)).trace / α ^ 2 ≤ c * n k / (Real.log (1 + 2 * C / α) + 1) := by
          rw [div_le_iff₀ (sq_pos_of_pos hα)]
          have : c * n k / (Real.log (1 + 2 * C / α) + 1) * α ^ 2 =
              c * α ^ 2 / (Real.log (1 + 2 * C / α) + 1) * n k := by ring
          linarith
        calc ((T k) * (T k)).trace / α ^ 2 * Real.log (1 + 2 * C / α)
            ≤ (c * n k / (Real.log (1 + 2 * C / α) + 1)) * Real.log (1 + 2 * C / α) :=
              mul_le_mul_of_nonneg_right h2 hlog_nonneg
          _ ≤ (c * n k / (Real.log (1 + 2 * C / α) + 1)) * (Real.log (1 + 2 * C / α) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = c * n k := div_mul_cancel₀ _ hpos.ne'
      exact (mul_le_mul_of_nonneg_right hfl_le hlog_nonneg).trans h1
    calc (net.card : ℝ) ≤ (1 + 2 * C / α) ^ ⌊((T k) * (T k)).trace / α ^ 2⌋₊ := hcard
      _ = Real.exp ((⌊((T k) * (T k)).trace / α ^ 2⌋₊ : ℝ) * Real.log (1 + 2 * C / α)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
      _ ≤ Real.exp (c * n k) := Real.exp_le_exp.mpr hexp_le
  · intro v hvC hvab
    obtain ⟨w, hw, hdist⟩ := hcov v hvC hvab
    refine ⟨w, hw, ?_⟩
    have hmul : (1 + C) * α = ε := by
      simp only [hα_def]
      field_simp [show (1 : ℝ) + C ≠ 0 by linarith]
    rwa [hmul] at hdist

end SpinGlassHighDim
