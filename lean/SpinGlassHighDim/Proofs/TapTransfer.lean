-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.PressureTransfer
public import SpinGlassHighDim.Proofs.InputsWitness
public import SpinGlassHighDim.Proofs.CoveringNet
public import SpinGlassHighDim.Proofs.RootedTrees
public import SpinGlassHighDim.Proofs.GaussianMoments
public import SpinGlassHighDim.External.GaussianConcentration

/-!
# `L(W)` concentration, duality `(A.1)`, and TAP energy transfer (Lemma A.2 / `lem:tap`)

This file proves:
* `opNormInfToTwo`: `L(W) = sup_{z ∈ {-1,1}^n} ‖W z‖_{2,n}`, which equals `sup_{‖y‖_∞ ≤ 1} ‖W y‖_{2,n}`
  by convexity (`norm2n_disorder_mulVec_le_opNormInfToTwo`);
* `norm1n_disorder_mulVec_le_opNormInfToTwo`: duality `‖W x‖_{1,n} ≤ L(W) ‖x‖_{2,n}` (`(eq:dual)`);
* `norm1n_disorder_diff_mulVec_le`: stability
  `‖W x - W' x'‖_{1,n} ≤ L(W) ‖x - x'‖_{2,n} + √2 (‖g - g'‖₂ / √n) ‖x'‖_{2,n}`;
* `prob_opNormInfToTwo_gt_le` and `integral_opNormInfToTwo_sq_le`: Gaussian concentration
  `ℙ(L(W) > 1 + t) ≤ 2^n exp(-n t² / 4)` and uniform bound `sup_G E[L(W)²] ≤ 100`;
* `lemma_A_2_proof`: Lemma A.2 (`lem:tap`) transferring the TAP energy lower bound from the
  `D`-dimensional hypercube (`[EA, Proposition 5.2(a)]`) to any simple `D`-regular graph.
-/

@[expose] public section

namespace SpinGlassHighDim

open MeasureTheory ProbabilityTheory Filter Topology BigOperators

/-! ## `L(W)`, convexity, duality, and edge-sum stability -/

/-- Normalized `ℓ¹` norm `‖x‖_{1,n} = n⁻¹ ∑_i |x_i|`. -/
noncomputable def norm1n {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, |x i|

/-- `L(W) = max_{z ∈ {-1,1}^n} ‖W z‖_{2,n}` (equals `sup_{‖y‖_∞ ≤ 1} ‖W y‖_{2,n}`). -/
noncomputable def opNormInfToTwo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (g : Pairs n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun z : Fin n → Bool =>
    norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j)))

theorem opNormInfToTwo_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (g : Pairs n → ℝ) : 0 ≤ opNormInfToTwo G D g := by
  unfold opNormInfToTwo
  exact le_trans (norm2n_nonneg _)
    (Finset.le_sup' (f := fun z : Fin n → Bool =>
      norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j))))
      (Finset.mem_univ (fun _ => true)))

theorem opNormInfToTwo_continuous {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) : Continuous (fun g : Pairs n → ℝ => opNormInfToTwo G D g) := by
  unfold opNormInfToTwo
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun z _ => ?_
  unfold norm2n
  refine Continuous.sqrt (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_))
  refine Continuous.pow ?_ 2
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const
  unfold disorderMatrix
  split_ifs
  · exact (continuous_apply _).div_const _
  · exact (continuous_apply _).div_const _
  · exact continuous_const
  · exact continuous_const

/-- Product spin weights `π_y(σ) = ∏_i (1 + σ_i y_i) / 2` are nonnegative, sum to `1`, and have
mean `y_j` for every `y ∈ [-1, 1]^n`. -/
theorem prodSpinWeight_nonneg {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 1)
    (σ : Fin n → Bool) : 0 ≤ prodSpinWeight y σ := by
  unfold prodSpinWeight
  refine Finset.prod_nonneg fun i _ => ?_
  have h1 : |spin (σ i) * y i| ≤ 1 := by
    rw [abs_mul, show |spin (σ i)| = 1 by cases σ i <;> simp [spin], one_mul]
    exact hy i
  have := (abs_le.mp h1).1
  linarith

theorem sum_prodSpinWeight {n : ℕ} (y : Fin n → ℝ) :
    ∑ σ : Fin n → Bool, prodSpinWeight y σ = 1 := by
  unfold prodSpinWeight
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => (1 + spin b * y i) / 2)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [spin]; ring

theorem sum_prodSpinWeight_mul_spin {n : ℕ} (y : Fin n → ℝ) (j : Fin n) :
    ∑ σ : Fin n → Bool, prodSpinWeight y σ * spin (σ j) = y j := by
  have heq : ∀ σ : Fin n → Bool,
      prodSpinWeight y σ * spin (σ j) =
        ∏ i : Fin n, ((1 + spin (σ i) * y i) / 2 * if i = j then spin (σ i) else 1) := by
    intro σ
    unfold prodSpinWeight
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [heq]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    (1 + spin b * y i) / 2 * if i = j then spin b else 1)]
  rw [Finset.prod_eq_single j]
  · simp [spin]; ring
  · intro i _ hij; simp [hij, spin]; ring
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Triangle inequality for `norm2n` over finite sums with nonnegative weights. -/
theorem norm2n_sum_smul_le {ι : Type*} {n : ℕ} (hn : 0 < n) (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) (x : ι → Fin n → ℝ) :
    norm2n (fun i => ∑ a ∈ s, w a * x a i) ≤ ∑ a ∈ s, w a * norm2n (x a) := by
  rw [norm2n_eq_euclidean hn]
  have hvec : WithLp.toLp 2 (fun i => ∑ a ∈ s, w a * x a i) =
      ∑ a ∈ s, w a • WithLp.toLp 2 (x a) := by
    ext i
    simp [Finset.sum_apply]
  rw [hvec]
  calc ‖∑ a ∈ s, w a • WithLp.toLp 2 (x a)‖ / Real.sqrt n
      ≤ (∑ a ∈ s, ‖w a • WithLp.toLp 2 (x a)‖) / Real.sqrt n :=
        div_le_div_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)
    _ = ∑ a ∈ s, (|w a| * ‖WithLp.toLp 2 (x a)‖) / Real.sqrt n := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => by rw [norm_smul, Real.norm_eq_abs]
    _ = ∑ a ∈ s, w a * norm2n (x a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [abs_of_nonneg (hw a ha), norm2n_eq_euclidean hn, mul_div_assoc]

/-- Convexity: for any `y ∈ [-1, 1]^n`, `‖W y‖_{2,n} ≤ L(W)`. -/
theorem norm2n_disorder_mulVec_le_opNormInfToTwo {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) (g : Pairs n → ℝ)
    {y : Fin n → ℝ} (hy : ∀ j, |y j| ≤ 1) :
    norm2n ((disorderMatrix G D g).mulVec y) ≤ opNormInfToTwo G D g := by
  have hdecomp : (disorderMatrix G D g).mulVec y =
      fun i => ∑ σ : Fin n → Bool, prodSpinWeight y σ *
        ((disorderMatrix G D g).mulVec (fun j => spin (σ j)) i) := by
    funext i
    simp only [Matrix.mulVec, dotProduct]
    have h1 : ∀ j, disorderMatrix G D g i j * y j =
        ∑ σ : Fin n → Bool, prodSpinWeight y σ * (disorderMatrix G D g i j * spin (σ j)) := by
      intro j
      rw [← sum_prodSpinWeight_mul_spin y j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => by rw [← Finset.mul_sum]
  rw [hdecomp]
  calc norm2n (fun i => ∑ σ : Fin n → Bool, prodSpinWeight y σ *
        ((disorderMatrix G D g).mulVec (fun j => spin (σ j)) i))
      ≤ ∑ σ : Fin n → Bool, prodSpinWeight y σ *
          norm2n ((disorderMatrix G D g).mulVec (fun j => spin (σ j))) :=
        norm2n_sum_smul_le hn Finset.univ _ (fun σ _ => prodSpinWeight_nonneg hy σ) _
    _ ≤ ∑ σ : Fin n → Bool, prodSpinWeight y σ * opNormInfToTwo G D g := by
        refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (prodSpinWeight_nonneg hy σ)
        exact Finset.le_sup' (f := fun z : Fin n → Bool =>
          norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j)))) (Finset.mem_univ σ)
    _ = opNormInfToTwo G D g := by
        rw [← Finset.sum_mul, sum_prodSpinWeight, one_mul]

/-- Normalized Cauchy–Schwarz: `n⁻¹ ∑_i |u_i v_i| ≤ ‖u‖_{2,n} ‖v‖_{2,n}`. -/
theorem norm1n_mul_le_norm2n {n : ℕ} (u v : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, |u i * v i| ≤ norm2n u * norm2n v := by
  unfold norm2n
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => |u i|) (fun i => |v i|)
  simp_rw [sq_abs, ← abs_mul] at hcs
  have h1 : ∑ i : Fin n, |u i * v i| ≤
      Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := by
    have hsq : (∑ i : Fin n, |u i * v i|) ^ 2 ≤
        (Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hcs
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hinv : Real.sqrt ((n : ℝ)⁻¹) * Real.sqrt ((n : ℝ)⁻¹) = (n : ℝ)⁻¹ :=
    Real.mul_self_sqrt (by positivity)
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, |u i * v i|
      ≤ (n : ℝ)⁻¹ * (Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (Real.sqrt ((n : ℝ)⁻¹) * Real.sqrt ((n : ℝ)⁻¹)) *
        (Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2)) := by
        rw [hinv]
    _ = (Real.sqrt ((n : ℝ)⁻¹) * Real.sqrt (∑ i, u i ^ 2)) *
        (Real.sqrt ((n : ℝ)⁻¹) * Real.sqrt (∑ i, v i ^ 2)) := by ring

/-- Duality `(eq:dual)`: `‖W x‖_{1,n} ≤ L(W) ‖x‖_{2,n}` for every `x : Fin n → ℝ`. -/
theorem norm1n_disorder_mulVec_le_opNormInfToTwo {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) (g : Pairs n → ℝ) (x : Fin n → ℝ) :
    norm1n ((disorderMatrix G D g).mulVec x) ≤ opNormInfToTwo G D g * norm2n x := by
  let z : Fin n → Bool := fun i => decide (0 ≤ (disorderMatrix G D g).mulVec x i)
  have habs : ∀ i : Fin n, |(disorderMatrix G D g).mulVec x i| =
      spin (z i) * (disorderMatrix G D g).mulVec x i := by
    intro i
    by_cases h : 0 ≤ (disorderMatrix G D g).mulVec x i
    · simp [z, h, spin, abs_of_nonneg h]
    · simp [z, h, spin, abs_of_neg (not_le.mp h)]
  unfold norm1n
  simp_rw [habs]
  have hsymm : ∑ i : Fin n, spin (z i) * (disorderMatrix G D g).mulVec x i =
      ∑ j : Fin n, (disorderMatrix G D g).mulVec (fun i => spin (z i)) j * x j := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hs := congrFun (congrFun (disorderMatrix_isSymm G D g) i) j
    simp only [Matrix.transpose_apply] at hs
    rw [hs]; ring
  rw [hsymm]
  have hle_abs : ∑ j : Fin n, (disorderMatrix G D g).mulVec (fun i => spin (z i)) j * x j ≤
      ∑ j : Fin n, |(disorderMatrix G D g).mulVec (fun i => spin (z i)) j * x j| :=
    Finset.sum_le_sum fun j _ => le_abs_self _
  have hL : norm2n ((disorderMatrix G D g).mulVec (fun i => spin (z i))) ≤
      opNormInfToTwo G D g :=
    Finset.le_sup' (f := fun z' : Fin n → Bool =>
      norm2n ((disorderMatrix G D g).mulVec (fun i => spin (z' i)))) (Finset.mem_univ z)
  calc (n : ℝ)⁻¹ * ∑ j : Fin n, (disorderMatrix G D g).mulVec (fun i => spin (z i)) j * x j
      ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, |(disorderMatrix G D g).mulVec (fun i => spin (z i)) j * x j| :=
        mul_le_mul_of_nonneg_left hle_abs (by positivity)
    _ ≤ norm2n ((disorderMatrix G D g).mulVec (fun i => spin (z i))) * norm2n x :=
        norm1n_mul_le_norm2n _ _
    _ ≤ opNormInfToTwo G D g * norm2n x :=
        mul_le_mul_of_nonneg_right hL (norm2n_nonneg x)

/-- Edge-sum stability bound (used in Lemma A.4):
`‖W x - W' x'‖_{1,n} ≤ L(W) ‖x - x'‖_{2,n} + √2 (‖g - g'‖₂ / √n) ‖x'‖_{2,n}`. -/
theorem norm1n_disorder_diff_mulVec_le {n D : ℕ} (hn : 0 < n) (hD : 1 ≤ D)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree D)
    (g g' : Pairs n → ℝ) (x x' : Fin n → ℝ) :
    norm1n (fun i => (disorderMatrix G D g).mulVec x i - (disorderMatrix G D g').mulVec x' i) ≤
      opNormInfToTwo G D g * norm2n (fun i => x i - x' i) +
      Real.sqrt 2 * (‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ / Real.sqrt n) * norm2n x' := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hsplit : ∀ i : Fin n,
      (disorderMatrix G D g).mulVec x i - (disorderMatrix G D g').mulVec x' i =
      (disorderMatrix G D g).mulVec (fun j => x j - x' j) i +
      (disorderMatrix G D (fun p => g p - g' p)).mulVec x' i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlin : disorderMatrix G D (fun p => g p - g' p) i j =
        disorderMatrix G D g i j - disorderMatrix G D g' i j := by
      unfold disorderMatrix
      split_ifs <;> ring
    rw [hlin]; ring
  have htri : norm1n (fun i => (disorderMatrix G D g).mulVec x i -
        (disorderMatrix G D g').mulVec x' i) ≤
      norm1n ((disorderMatrix G D g).mulVec (fun j => x j - x' j)) +
      norm1n ((disorderMatrix G D (fun p => g p - g' p)).mulVec x') := by
    unfold norm1n
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    dsimp only
    rw [hsplit i]
    exact abs_add_le _ _
  have h1 := norm1n_disorder_mulVec_le_opNormInfToTwo G D g (fun j => x j - x' j)
  -- Second term: Cauchy–Schwarz over edges `{(i, j) | G.Adj i j}`
  have h2 : norm1n ((disorderMatrix G D (fun p => g p - g' p)).mulVec x') ≤
      Real.sqrt 2 * (‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ / Real.sqrt n) * norm2n x' := by
    unfold norm1n norm2n
    -- For each `i`, `|((W - W') x')_i| ≤ ∑_j |W_{ij} - W'_{ij}| |x'_j|`
    let dg : Fin n → Fin n → ℝ := fun i j =>
      if G.Adj i j then
        if h : i < j then g ⟨(i, j), h⟩ - g' ⟨(i, j), h⟩
        else if h' : j < i then g ⟨(j, i), h'⟩ - g' ⟨(j, i), h'⟩
        else 0
      else 0
    have hsum_le : ∑ i : Fin n, |(disorderMatrix G D (fun p => g p - g' p)).mulVec x' i| ≤
        (Real.sqrt D)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, |dg i j| * |if G.Adj i j then x' j else 0| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      simp only [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      by_cases hadj : G.Adj i j
      · simp only [disorderMatrix, dg, hadj, ↓reduceIte, abs_mul]
        split_ifs
        · rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hDpos), div_eq_inv_mul]; ring_nf; rfl
        · rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hDpos), div_eq_inv_mul]; ring_nf; rfl
        · simp
      · simp [disorderMatrix, dg, hadj]
    -- Cauchy–Schwarz on `Fin n × Fin n`
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun p => |dg p.1 p.2|) (fun p => |if G.Adj p.1 p.2 then x' p.2 else 0|)
    simp_rw [sq_abs] at hcs
    have hdg_sq : ∑ p : Fin n × Fin n, dg p.1 p.2 ^ 2 ≤
        2 * ‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hsymm : ∀ i j, dg i j ^ 2 = dg j i ^ 2 := by
        intro i j; unfold dg
        by_cases hadj : G.Adj i j
        · have hadj' := (G.adj_comm i j).mp hadj
          simp only [hadj, hadj', ↓reduceIte]
          by_cases h1 : i < j
          · have h2 : ¬ j < i := not_lt.mpr h1.le
            simp [h1, h2]
          · by_cases h2 : j < i
            · simp [h1, h2]
            · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
              subst hij; exact absurd hadj (G.loopless.irrefl i)
        · have hadj' : ¬ G.Adj j i := fun h => hadj ((G.adj_comm j i).mp h)
          simp [hadj, hadj']
      have hdiag : ∀ i : Fin n, dg i i ^ 2 = 0 := fun i => by simp [dg]
      have hpart : ∑ p : Fin n × Fin n, dg p.1 p.2 ^ 2 =
          2 * ∑ p : Pairs n, dg p.1.1 p.1.2 ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 < p.2)]
        have hrest : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2), dg p.1 p.2 ^ 2 =
            ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), dg p.1 p.2 ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2))
            (fun p : Fin n × Fin n => p.2 < p.1)]
          have h1 : (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).filter
              (fun p : Fin n × Fin n => p.2 < p.1) =
              Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨not_lt.mpr h.le, h⟩⟩
          have h2 : ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).filter
              (fun p : Fin n × Fin n => ¬ p.2 < p.1), dg p.1 p.2 ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have heq : p.1 = p.2 := le_antisymm (not_lt.mp hp.2) (not_lt.mp hp.1)
            rw [heq]; exact hdiag p.2
          rw [h1, h2, add_zero]
        have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), dg p.1 p.2 ^ 2 =
            ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), dg p.1 p.2 ^ 2 := by
          refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
          · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
          · intro p _; exact hsymm p.1 p.2
        rw [hrest, hswap, ← two_mul]
        congr 1
        rw [← Finset.sum_coe_sort (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun p => by simp) _ _ fun _ => rfl
      rw [hpart]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by norm_num)
      unfold dg
      by_cases hadj : G.Adj p.1.1 p.1.2
      · simp [hadj, p.2]
      · simp only [hadj, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact sq_nonneg _
    have hx'_sq : ∑ p : Fin n × Fin n, (if G.Adj p.1 p.2 then x' p.2 else 0) ^ 2 =
        (D : ℝ) * ∑ j : Fin n, x' j ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hite : ∀ i : Fin n, (if G.Adj i j then x' j else 0) ^ 2 =
          if G.Adj j i then x' j ^ 2 else 0 := by
        intro i
        by_cases h : G.Adj i j
        · simp [h, (G.adj_comm i j).mp h]
        · simp [h, mt (G.adj_comm i j).mpr h]
      simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun i => G.Adj j i)).card = D := by
        rw [← hreg j, ← SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.neighborFinset_eq_filter]
      rw [hcard]
    have hprod_bound : (∑ i : Fin n, ∑ j : Fin n, |dg i j| * |if G.Adj i j then x' j else 0|) ^ 2 ≤
        2 * (D : ℝ) * ‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ ^ 2 * ∑ j : Fin n, x' j ^ 2 := by
      rw [← Fintype.sum_prod_type']
      calc (∑ p : Fin n × Fin n, |dg p.1 p.2| * |if G.Adj p.1 p.2 then x' p.2 else 0|) ^ 2
          ≤ (∑ p : Fin n × Fin n, dg p.1 p.2 ^ 2) *
            (∑ p : Fin n × Fin n, (if G.Adj p.1 p.2 then x' p.2 else 0) ^ 2) := hcs
        _ ≤ (2 * ‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ ^ 2) * ((D : ℝ) * ∑ j : Fin n, x' j ^ 2) := by
            rw [hx'_sq]
            exact mul_le_mul_of_nonneg_right hdg_sq (by positivity)
        _ = 2 * (D : ℝ) * ‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ ^ 2 * ∑ j : Fin n, x' j ^ 2 := by ring
    have hsqrt_bound : ∑ i : Fin n, ∑ j : Fin n, |dg i j| * |if G.Adj i j then x' j else 0| ≤
        Real.sqrt 2 * Real.sqrt D * ‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ *
          Real.sqrt (∑ j : Fin n, x' j ^ 2) := by
      have hsq : (∑ i : Fin n, ∑ j : Fin n, |dg i j| * |if G.Adj i j then x' j else 0|) ^ 2 ≤
          (Real.sqrt 2 * Real.sqrt D * ‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ *
            Real.sqrt (∑ j : Fin n, x' j ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hDpos.le,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact hprod_bound
      have hnn1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |dg i j| * |if G.Adj i j then x' j else 0| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have hnn2 : 0 ≤ Real.sqrt 2 * Real.sqrt D * ‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ *
          Real.sqrt (∑ j : Fin n, x' j ^ 2) := by positivity
      nlinarith
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, |(disorderMatrix G D (fun p => g p - g' p)).mulVec x' i|
        ≤ (n : ℝ)⁻¹ * ((Real.sqrt D)⁻¹ *
            ∑ i : Fin n, ∑ j : Fin n, |dg i j| * |if G.Adj i j then x' j else 0|) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ((Real.sqrt D)⁻¹ *
            (Real.sqrt 2 * Real.sqrt D * ‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ *
              Real.sqrt (∑ j : Fin n, x' j ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_bound (by positivity))
            (by positivity)
      _ = Real.sqrt 2 * (‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ / Real.sqrt n) *
            Real.sqrt ((n : ℝ)⁻¹ * ∑ j : Fin n, x' j ^ 2) := by
          have hinv_n : (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt hnpos.le]
          have hsqD : (Real.sqrt D)⁻¹ * Real.sqrt D = 1 :=
            inv_mul_cancel₀ (Real.sqrt_pos.mpr hDpos).ne'
          rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, hinv_n, div_eq_mul_inv]
          calc ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) *
                ((Real.sqrt D)⁻¹ * (Real.sqrt 2 * Real.sqrt D *
                  ‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ * Real.sqrt (∑ j : Fin n, x' j ^ 2)))
              = ((Real.sqrt D)⁻¹ * Real.sqrt D) *
                (Real.sqrt 2 * (‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ * (Real.sqrt n)⁻¹) *
                  ((Real.sqrt n)⁻¹ * Real.sqrt (∑ j : Fin n, x' j ^ 2))) := by ring
            _ = Real.sqrt 2 * (‖WithLp.toLp 2 g - WithLp.toLp 2 g'‖ * (Real.sqrt n)⁻¹) *
                  ((Real.sqrt n)⁻¹ * Real.sqrt (∑ j : Fin n, x' j ^ 2)) := by rw [hsqD, one_mul]
  linarith

/-! ## Gaussian concentration and uniform second moment bound for `L(W)` -/

/-- For a fixed sign vector `z`, `g ↦ ‖W(g) z‖_{2,n}` is `√(2/n)`-Lipschitz on
`EuclideanSpace ℝ (Pairs n)`. -/
theorem lipschitz_norm2n_disorder_sign {n D : ℕ} (hn : 0 < n) (hD : 1 ≤ D)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree D)
    (z : Fin n → Bool) :
    LipschitzWith (Real.sqrt (2 / (n : ℝ))).toNNReal
      (fun g : EuclideanSpace ℝ (Pairs n) =>
        norm2n ((disorderMatrix G D g.ofLp).mulVec (fun j => spin (z j)))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  rw [lipschitzWith_iff_dist_le_mul]
  intro g₁ g₂
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.dist_eq, dist_eq_norm]
  -- Triangle inequality: `|‖W₁ z‖_{2,n} - ‖W₂ z‖_{2,n}| ≤ ‖(W₁ - W₂) z‖_{2,n}`
  have htri : |norm2n ((disorderMatrix G D g₁.ofLp).mulVec (fun j => spin (z j))) -
      norm2n ((disorderMatrix G D g₂.ofLp).mulVec (fun j => spin (z j)))| ≤
      norm2n ((disorderMatrix G D (fun p => g₁.ofLp p - g₂.ofLp p)).mulVec (fun j => spin (z j))) := by
    rw [norm2n_eq_euclidean hn, norm2n_eq_euclidean hn, norm2n_eq_euclidean hn, ← sub_div,
      abs_div, abs_of_pos (Real.sqrt_pos.mpr hnpos)]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hdiff : WithLp.toLp 2 ((disorderMatrix G D g₁.ofLp).mulVec (fun j => spin (z j))) -
        WithLp.toLp 2 ((disorderMatrix G D g₂.ofLp).mulVec (fun j => spin (z j))) =
        WithLp.toLp 2 ((disorderMatrix G D (fun p => g₁.ofLp p - g₂.ofLp p)).mulVec
          (fun j => spin (z j))) := by
      ext i
      simp only [PiLp.sub_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hlin : disorderMatrix G D (fun p => g₁.ofLp p - g₂.ofLp p) i j =
          disorderMatrix G D g₁.ofLp i j - disorderMatrix G D g₂.ofLp i j := by
        unfold disorderMatrix; split_ifs <;> ring
      rw [hlin]; ring
    rw [← hdiff]
    exact abs_norm_sub_norm_le _ _
  -- Bound `‖(W₁ - W₂) z‖_{2,n}² ≤ (2 / n) * ‖g₁ - g₂‖²`
  have hsq : norm2n ((disorderMatrix G D (fun p => g₁.ofLp p - g₂.ofLp p)).mulVec
        (fun j => spin (z j))) ^ 2 ≤ (2 / (n : ℝ)) * ‖g₁ - g₂‖ ^ 2 := by
    unfold norm2n
    rw [Real.sq_sqrt (by positivity), div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- For each `i`, `(D^{-1/2} ∑_{j∼i} (g₁ - g₂)_{ij} z_j)² ≤ ∑_{j∼i} (g₁ - g₂)_{ij}²`
    let dg : Fin n → Fin n → ℝ := fun i j =>
      if G.Adj i j then
        if h : i < j then g₁.ofLp ⟨(i, j), h⟩ - g₂.ofLp ⟨(i, j), h⟩
        else if h' : j < i then g₁.ofLp ⟨(j, i), h'⟩ - g₂.ofLp ⟨(j, i), h'⟩
        else 0
      else 0
    have hrow : ∀ i : Fin n,
        ((disorderMatrix G D (fun p => g₁.ofLp p - g₂.ofLp p)).mulVec (fun j => spin (z j)) i) ^ 2 ≤
          ∑ j : Fin n, dg i j ^ 2 := by
      intro i
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (G.neighborFinset i)
        (fun _ => (1 : ℝ)) (fun j => dg i j * spin (z j))
      have hcard : (G.neighborFinset i).card = D := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg]
      have hsum_eq : (disorderMatrix G D (fun p => g₁.ofLp p - g₂.ofLp p)).mulVec
          (fun j => spin (z j)) i =
          (Real.sqrt D)⁻¹ * ∑ j ∈ G.neighborFinset i, dg i j * spin (z j) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset i))]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hadj : G.Adj i j := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
          simp only [disorderMatrix, dg, hadj, ↓reduceIte]
          split_ifs <;> ring
        · intro j _ hj
          have hnot : ¬ G.Adj i j := fun h => hj ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
          simp [disorderMatrix, hnot]
      rw [hsum_eq, mul_pow, inv_pow, Real.sq_sqrt hDpos.le]
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hcs
      have hsq_spin : ∀ j : Fin n, (dg i j * spin (z j)) ^ 2 = dg i j ^ 2 := fun j => by
        rw [mul_pow, show spin (z j) ^ 2 = 1 by cases z j <;> simp [spin], mul_one]
      simp_rw [hsq_spin] at hcs
      calc (D : ℝ)⁻¹ * (∑ j ∈ G.neighborFinset i, dg i j * spin (z j)) ^ 2
          ≤ (D : ℝ)⁻¹ * ((D : ℝ) * ∑ j ∈ G.neighborFinset i, dg i j ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ∑ j ∈ G.neighborFinset i, dg i j ^ 2 := by field_simp
        _ ≤ ∑ j : Fin n, dg i j ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    calc ∑ i : Fin n, ((disorderMatrix G D (fun p => g₁.ofLp p - g₂.ofLp p)).mulVec
            (fun j => spin (z j)) i) ^ 2
        ≤ ∑ i : Fin n, ∑ j : Fin n, dg i j ^ 2 := Finset.sum_le_sum fun i _ => hrow i
      _ ≤ 2 * ‖g₁ - g₂‖ ^ 2 := by
          rw [← Fintype.sum_prod_type', EuclideanSpace.norm_sq_eq]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have hsymm : ∀ i j, dg i j ^ 2 = dg j i ^ 2 := by
            intro i j; unfold dg
            by_cases hadj : G.Adj i j
            · have hadj' := (G.adj_comm i j).mp hadj
              simp only [hadj, hadj', ↓reduceIte]
              by_cases h1 : i < j
              · simp [h1, not_lt.mpr h1.le]
              · by_cases h2 : j < i
                · simp [h1, h2]
                · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
                  subst hij; exact absurd hadj (G.loopless.irrefl i)
            · have hadj' : ¬ G.Adj j i := fun h => hadj ((G.adj_comm j i).mp h)
              simp [hadj, hadj']
          have hpart : ∑ p : Fin n × Fin n, dg p.1 p.2 ^ 2 =
              2 * ∑ p : Pairs n, dg p.1.1 p.1.2 ^ 2 := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun p : Fin n × Fin n => p.1 < p.2)]
            have hrest : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2),
                dg p.1 p.2 ^ 2 =
                ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), dg p.1 p.2 ^ 2 := by
              rw [← Finset.sum_filter_add_sum_filter_not
                (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2))
                (fun p : Fin n × Fin n => p.2 < p.1)]
              have h1 : (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).filter
                  (fun p : Fin n × Fin n => p.2 < p.1) =
                  Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1) := by
                ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h => h.2, fun h => ⟨not_lt.mpr h.le, h⟩⟩
              have h2 : ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).filter
                  (fun p : Fin n × Fin n => ¬ p.2 < p.1), dg p.1 p.2 ^ 2 = 0 := by
                refine Finset.sum_eq_zero fun p hp => ?_
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
                have heq : p.1 = p.2 := le_antisymm (not_lt.mp hp.2) (not_lt.mp hp.1)
                rw [heq]; simp [dg]
              rw [h1, h2, add_zero]
            have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1),
                dg p.1 p.2 ^ 2 =
                ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), dg p.1 p.2 ^ 2 := by
              refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
              · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
              · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
              · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
              · intro p _; exact hsymm p.1 p.2
            rw [hrest, hswap, ← two_mul]
            congr 1
            rw [← Finset.sum_coe_sort (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))]
            exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun p => by simp) _ _ fun _ => rfl
          rw [hpart]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by norm_num)
          unfold dg
          by_cases hadj : G.Adj p.1.1 p.1.2
          · simp [hadj, p.2]
          · simp only [hadj, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            exact sq_nonneg _
  have hle : norm2n ((disorderMatrix G D (fun p => g₁.ofLp p - g₂.ofLp p)).mulVec
      (fun j => spin (z j))) ≤ Real.sqrt (2 / (n : ℝ)) * ‖g₁ - g₂‖ := by
    have hsq2 : norm2n ((disorderMatrix G D (fun p => g₁.ofLp p - g₂.ofLp p)).mulVec
        (fun j => spin (z j))) ^ 2 ≤ (Real.sqrt (2 / (n : ℝ)) * ‖g₁ - g₂‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hsq
    nlinarith [norm2n_nonneg ((disorderMatrix G D (fun p => g₁.ofLp p - g₂.ofLp p)).mulVec
      (fun j => spin (z j))), show 0 ≤ Real.sqrt (2 / (n : ℝ)) * ‖g₁ - g₂‖ by positivity]
  exact htri.trans hle

/-- Expectation bound `E[‖W z‖_{2,n}] ≤ 1` for every sign vector `z` on a simple `D`-regular graph. -/
theorem integral_norm2n_disorder_sign_le_one {n D : ℕ} (hn : 0 < n) (hD : 1 ≤ D)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree D)
    (z : Fin n → Bool) :
    ∫ g : EuclideanSpace ℝ (Pairs n),
      norm2n ((disorderMatrix G D g.ofLp).mulVec (fun j => spin (z j)))
        ∂(SYK.standardGaussianMeasureOnEuclidean (Pairs n)) ≤ 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hcont : Continuous (fun g : Pairs n → ℝ =>
      norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j)))) := by
    unfold norm2n
    refine Continuous.sqrt (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_))
    refine Continuous.pow ?_ 2
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const
    unfold disorderMatrix; split_ifs
    · exact (continuous_apply _).div_const _
    · exact (continuous_apply _).div_const _
    · exact continuous_const
    · exact continuous_const
  -- Pull back to `stdGaussian (Pairs n)`
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Pairs n → ℝ) → EuclideanSpace ℝ (Pairs n)) :=
    WithLp.measurable_toLp 2 _
  have hcont_euc : Continuous (fun g : EuclideanSpace ℝ (Pairs n) =>
      norm2n ((disorderMatrix G D g.ofLp).mulVec (fun j => spin (z j)))) :=
    hcont.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Pairs n => ℝ)).continuous
  unfold SYK.standardGaussianMeasureOnEuclidean
  rw [integral_map hmeas_toLp.aemeasurable hcont_euc.aestronglyMeasurable]
  simp only [WithLp.ofLp_toLp]
  -- Use `u ≤ (1 + u²) / 2` so `E[‖W z‖_{2,n}] ≤ (1 + E[‖W z‖_{2,n}²]) / 2 = 1`!
  have hsq_eq : Integrable (fun g : Pairs n → ℝ =>
        norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j))) ^ 2) (stdGaussian (Pairs n)) ∧
      ∫ g : Pairs n → ℝ, norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j))) ^ 2
        ∂(stdGaussian (Pairs n)) = 1 := by
    have hpt : ∀ g : Pairs n → ℝ,
        norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j))) ^ 2 =
          (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            (disorderMatrix G D g i j₁ * spin (z j₁)) * (disorderMatrix G D g i j₂ * spin (z j₂)) := by
      intro g
      unfold norm2n
      rw [Real.sq_sqrt (by positivity)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hterm : ∀ i j₁ j₂ : Fin n,
        Integrable (fun g : Pairs n → ℝ =>
          (disorderMatrix G D g i j₁ * spin (z j₁)) * (disorderMatrix G D g i j₂ * spin (z j₂)))
          (stdGaussian (Pairs n)) ∧
        ∫ g : Pairs n → ℝ,
          (disorderMatrix G D g i j₁ * spin (z j₁)) * (disorderMatrix G D g i j₂ * spin (z j₂))
            ∂(stdGaussian (Pairs n)) =
          if j₁ = j₂ ∧ G.Adj i j₁ then (D : ℝ)⁻¹ else 0 := by
      intro i j₁ j₂
      by_cases hadj1 : G.Adj i j₁
      · by_cases hadj2 : G.Adj i j₂
        · have hne1 : i ≠ j₁ := fun h => G.loopless.irrefl _ (h ▸ hadj1)
          have hne2 : i ≠ j₂ := fun h => G.loopless.irrefl _ (h ▸ hadj2)
          let p₁ : Pairs n := if h : i < j₁ then ⟨(i, j₁), h⟩
            else ⟨(j₁, i), lt_of_le_of_ne (not_lt.mp h) hne1.symm⟩
          let p₂ : Pairs n := if h : i < j₂ then ⟨(i, j₂), h⟩
            else ⟨(j₂, i), lt_of_le_of_ne (not_lt.mp h) hne2.symm⟩
          have hw1 : ∀ g, disorderMatrix G D g i j₁ = (Real.sqrt D)⁻¹ * g p₁ := by
            intro g; unfold disorderMatrix
            simp only [hadj1, ↓reduceIte, p₁]
            by_cases hlt : i < j₁
            · simp [hlt, div_eq_inv_mul]
            · have hgt : j₁ < i := lt_of_le_of_ne (not_lt.mp hlt) hne1.symm
              simp [hlt, hgt, div_eq_inv_mul]
          have hw2 : ∀ g, disorderMatrix G D g i j₂ = (Real.sqrt D)⁻¹ * g p₂ := by
            intro g; unfold disorderMatrix
            simp only [hadj2, ↓reduceIte, p₂]
            by_cases hlt : i < j₂
            · simp [hlt, div_eq_inv_mul]
            · have hgt : j₂ < i := lt_of_le_of_ne (not_lt.mp hlt) hne2.symm
              simp [hlt, hgt, div_eq_inv_mul]
          have hprod : ∀ g,
              (disorderMatrix G D g i j₁ * spin (z j₁)) * (disorderMatrix G D g i j₂ * spin (z j₂)) =
                ((D : ℝ)⁻¹ * spin (z j₁) * spin (z j₂)) * (g p₁ * g p₂) := by
            intro g; rw [hw1 g, hw2 g]
            have hsqD : (Real.sqrt D)⁻¹ * (Real.sqrt D)⁻¹ = (D : ℝ)⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt hDpos.le]
            calc ((Real.sqrt D)⁻¹ * g p₁ * spin (z j₁)) * ((Real.sqrt D)⁻¹ * g p₂ * spin (z j₂))
                = ((Real.sqrt D)⁻¹ * (Real.sqrt D)⁻¹) * spin (z j₁) * spin (z j₂) * (g p₁ * g p₂) := by ring
              _ = ((D : ℝ)⁻¹ * spin (z j₁) * spin (z j₂)) * (g p₁ * g p₂) := by rw [hsqD]
          simp_rw [hprod]
          by_cases hj : j₁ = j₂
          · subst hj
            have hspin : spin (z j₁) * spin (z j₁) = 1 := by cases z j₁ <;> simp [spin]
            have hgp : ∀ g : Pairs n → ℝ, g p₁ * g p₁ =
                ∏ p : Pairs n, (g p) ^ (if p = p₁ then 2 else 0) := by
              intro g; rw [Finset.prod_eq_single p₁]
              · simp [sq]
              · intro p _ hp; simp [hp]
              · intro h; exact absurd (Finset.mem_univ p₁) h
            have hgi := integrable_and_integral_prod_pow_stdGaussian (fun p : Pairs n => if p = p₁ then 2 else 0)
            have hp12 : p₂ = p₁ := rfl
            have hfun : (fun g : Pairs n → ℝ =>
                ((D : ℝ)⁻¹ * spin (z j₁) * spin (z j₁)) * (g p₁ * g p₂)) =
                fun g => ((D : ℝ)⁻¹ * spin (z j₁) * spin (z j₁)) *
                  ∏ p : Pairs n, (g p) ^ (if p = p₁ then 2 else 0) :=
              funext fun g => by rw [hp12, hgp g]
            rw [hfun]
            refine ⟨hgi.1.const_mul _, ?_⟩
            rw [integral_const_mul, hgi.2, Finset.prod_eq_single p₁]
            · have h2 : (if p₁ = p₁ then 2 else 0) = 2 := by simp
              rw [h2, integral_sq_gaussianReal, mul_one]
              simp [hadj1, mul_assoc, hspin]
            · intro p _ hp; simp [hp]
            · intro h; exact absurd (Finset.mem_univ p₁) h
          · have hpne : p₁ ≠ p₂ := by
              intro heq
              have hs1 : s(p₁.1.1, p₁.1.2) = s(i, j₁) := by
                dsimp only [p₁]; split_ifs
                · rfl
                · exact Sym2.eq_swap
              have hs2 : s(p₂.1.1, p₂.1.2) = s(i, j₂) := by
                dsimp only [p₂]; split_ifs
                · rfl
                · exact Sym2.eq_swap
              have hs : s(i, j₁) = s(i, j₂) := by rw [← hs1, ← hs2, heq]
              rw [Sym2.eq_iff] at hs
              rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hj h2
              · exact hne2 h1
            have hgp : ∀ g : Pairs n → ℝ, g p₁ * g p₂ =
                ∏ p : Pairs n, (g p) ^ (if p = p₁ ∨ p = p₂ then 1 else 0) := by
              intro g
              rw [← Finset.prod_subset (Finset.subset_univ ({p₁, p₂} : Finset (Pairs n)))]
              · rw [Finset.prod_pair hpne]; simp
              · intro p _ hp
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
                simp [hp.1, hp.2]
            have hgi := integrable_and_integral_prod_pow_stdGaussian
              (fun p : Pairs n => if p = p₁ ∨ p = p₂ then 1 else 0)
            have hfun : (fun g : Pairs n → ℝ =>
                ((D : ℝ)⁻¹ * spin (z j₁) * spin (z j₂)) * (g p₁ * g p₂)) =
                fun g => ((D : ℝ)⁻¹ * spin (z j₁) * spin (z j₂)) *
                  ∏ p : Pairs n, (g p) ^ (if p = p₁ ∨ p = p₂ then 1 else 0) :=
              funext fun g => by rw [hgp g]
            rw [hfun]
            refine ⟨hgi.1.const_mul _, ?_⟩
            rw [integral_const_mul, hgi.2]
            have h0 : ∏ p : Pairs n, ∫ x : ℝ, x ^ (if p = p₁ ∨ p = p₂ then 1 else 0)
                ∂(gaussianReal 0 1) = 0 := by
              refine Finset.prod_eq_zero (Finset.mem_univ p₁) ?_
              have h1 : (if p₁ = p₁ ∨ p₁ = p₂ then 1 else 0) = 2 * 0 + 1 := by simp
              rw [h1]
              exact integral_pow_odd_gaussianReal 0
            rw [h0, mul_zero]; simp [hj]
        · have h0 : ∀ g, (disorderMatrix G D g i j₁ * spin (z j₁)) *
              (disorderMatrix G D g i j₂ * spin (z j₂)) = 0 := fun g => by
            simp [disorderMatrix, hadj2]
          simp_rw [h0]
          have hnot : ¬ (j₁ = j₂ ∧ G.Adj i j₁) := fun ⟨h, ha⟩ => hadj2 (h ▸ ha)
          simp [hnot]
      · have h0 : ∀ g, (disorderMatrix G D g i j₁ * spin (z j₁)) *
            (disorderMatrix G D g i j₂ * spin (z j₂)) = 0 := fun g => by
          simp [disorderMatrix, hadj1]
        simp_rw [h0]
        simp [hadj1]
    simp_rw [hpt]
    refine ⟨?_, ?_⟩
    · exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j₁ _ =>
        integrable_finsetSum _ fun j₂ _ => (hterm i j₁ j₂).1).const_mul _
    · rw [integral_const_mul, integral_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ => (hterm i j₁ j₂).1]
      have hinner : ∀ i : Fin n,
          ∫ g, (∑ j₁ : Fin n, ∑ j₂ : Fin n,
            (disorderMatrix G D g i j₁ * spin (z j₁)) * (disorderMatrix G D g i j₂ * spin (z j₂)))
            ∂(stdGaussian (Pairs n)) = 1 := by
        intro i
        rw [integral_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ => (hterm i j₁ j₂).1]
        have h1 : ∀ j₁ : Fin n,
            ∫ g, (∑ j₂ : Fin n,
              (disorderMatrix G D g i j₁ * spin (z j₁)) * (disorderMatrix G D g i j₂ * spin (z j₂)))
              ∂(stdGaussian (Pairs n)) = if G.Adj i j₁ then (D : ℝ)⁻¹ else 0 := by
          intro j₁
          rw [integral_finsetSum _ fun j₂ _ => (hterm i j₁ j₂).1]
          simp_rw [fun j₂ => (hterm i j₁ j₂).2]
          rw [Finset.sum_eq_single j₁]
          · simp
          · intro j₂ _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ j₁) h
        simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun j₁ => G.Adj i j₁)).card = D := by
          rw [← hreg i, ← SimpleGraph.card_neighborFinset_eq_degree,
            SimpleGraph.neighborFinset_eq_filter]
        rw [hcard]; field_simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
  have hdom : ∀ g : Pairs n → ℝ,
      norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j))) ≤
        (1 + norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j))) ^ 2) / 2 := by
    intro g
    nlinarith [sq_nonneg (norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j))) - 1)]
  have hint_rhs : Integrable (fun g : Pairs n → ℝ =>
      (1 + norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j))) ^ 2) / 2)
      (stdGaussian (Pairs n)) :=
    ((integrable_const (1 : ℝ)).add hsq_eq.1).div_const 2
  have hint_u : Integrable (fun g : Pairs n → ℝ =>
      norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j)))) (stdGaussian (Pairs n)) := by
    refine Integrable.mono' hint_rhs
      hcont.aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (norm2n_nonneg _)]
    exact hdom g
  have hmono := integral_mono hint_u hint_rhs hdom
  have hadd := integral_add (integrable_const (1 : ℝ)) hsq_eq.1
  rw [integral_div, hadd, integral_const, hsq_eq.2] at hmono
  simp only [probReal_univ, one_smul] at hmono
  change ∫ g : Pairs n → ℝ, norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j)))
    ∂(stdGaussian (Pairs n)) ≤ 1
  linarith

/-- Gaussian concentration tail bound for `L(W)`:
`ℙ(L(W) > 1 + t) ≤ 2^n * exp(-n t² / 4)` for all `t > 0`, `n ≥ 1`, `D ≥ 1`, `G` `D`-regular. -/
theorem prob_opNormInfToTwo_gt_le {n D : ℕ} (hn : 0 < n) (hD : 1 ≤ D)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree D)
    {t : ℝ} (ht : 0 < t) :
    (stdGaussian (Pairs n)) {g | 1 + t < opNormInfToTwo G D g} ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * Real.exp (-((n : ℝ) * t ^ 2 / 4))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hLpos : 0 < Real.sqrt (2 / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Pairs n → ℝ) → EuclideanSpace ℝ (Pairs n)) :=
    WithLp.measurable_toLp 2 _
  have hsub : {g : Pairs n → ℝ | 1 + t < opNormInfToTwo G D g} ⊆
      ⋃ z : Fin n → Bool,
        {g : Pairs n → ℝ | 1 + t < norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j)))} := by
    intro g hg
    simp only [Set.mem_setOf_eq, opNormInfToTwo] at hg
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun z : Fin n → Bool => norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j))))
    refine Set.mem_iUnion.mpr ⟨z, ?_⟩
    change 1 + t < norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j)))
    rw [← hz]; exact hg
  have hsingle : ∀ z : Fin n → Bool,
      (stdGaussian (Pairs n))
          {g : Pairs n → ℝ | 1 + t < norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j)))} ≤
        ENNReal.ofReal (Real.exp (-((n : ℝ) * t ^ 2 / 4))) := by
    intro z
    let F : EuclideanSpace ℝ (Pairs n) → ℝ := fun g =>
      norm2n ((disorderMatrix G D g.ofLp).mulVec (fun j => spin (z j)))
    have hmean := integral_norm2n_disorder_sign_le_one hn hD G hreg z
    have htail := SYK.product_standardGaussian_upper_tail F (Real.sqrt (2 / (n : ℝ))) t hLpos ht
      (lipschitz_norm2n_disorder_sign hn hD G hreg z)
    have hexp_eq : -t ^ 2 / (2 * Real.sqrt (2 / (n : ℝ)) ^ 2) = -((n : ℝ) * t ^ 2 / 4) := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp; ring
    rw [hexp_eq] at htail
    have hset_eq : {g : Pairs n → ℝ | 1 + t < F (WithLp.toLp 2 g)} =
        (WithLp.toLp 2) ⁻¹' {x : EuclideanSpace ℝ (Pairs n) | 1 + t < F x} := rfl
    have hsub_euc : {x : EuclideanSpace ℝ (Pairs n) | 1 + t < F x} ⊆
        {x : EuclideanSpace ℝ (Pairs n) |
          F x - ∫ y, F y ∂(SYK.standardGaussianMeasureOnEuclidean (Pairs n)) > t} := by
      intro x hx
      simp only [Set.mem_setOf_eq, gt_iff_lt] at hx ⊢
      linarith
    have hcont_F : Continuous F := by
      have hcont0 : Continuous (fun g : Pairs n → ℝ =>
          norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j)))) := by
        unfold norm2n
        refine Continuous.sqrt (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_))
        refine Continuous.pow ?_ 2
        simp only [Matrix.mulVec, dotProduct]
        refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const
        unfold disorderMatrix; split_ifs
        · exact (continuous_apply _).div_const _
        · exact (continuous_apply _).div_const _
        · exact continuous_const
        · exact continuous_const
      exact hcont0.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Pairs n => ℝ)).continuous
    have hopen : MeasurableSet {x : EuclideanSpace ℝ (Pairs n) | 1 + t < F x} :=
      (isOpen_lt continuous_const hcont_F).measurableSet
    calc (stdGaussian (Pairs n)) {g | 1 + t < norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j)))}
        = (SYK.standardGaussianMeasureOnEuclidean (Pairs n)) {x | 1 + t < F x} := by
            unfold SYK.standardGaussianMeasureOnEuclidean stdGaussian
            rw [Measure.map_apply hmeas_toLp hopen]
            rfl
      _ ≤ (SYK.standardGaussianMeasureOnEuclidean (Pairs n))
            {x | F x - ∫ y, F y ∂(SYK.standardGaussianMeasureOnEuclidean (Pairs n)) > t} :=
            measure_mono hsub_euc
      _ ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) * t ^ 2 / 4))) := htail
  calc (stdGaussian (Pairs n)) {g | 1 + t < opNormInfToTwo G D g}
      ≤ (stdGaussian (Pairs n)) (⋃ z : Fin n → Bool,
          {g | 1 + t < norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j)))}) :=
        measure_mono hsub
    _ ≤ ∑ z : Fin n → Bool, (stdGaussian (Pairs n))
          {g | 1 + t < norm2n ((disorderMatrix G D g).mulVec (fun j => spin (z j)))} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _z : Fin n → Bool, ENNReal.ofReal (Real.exp (-((n : ℝ) * t ^ 2 / 4))) :=
        Finset.sum_le_sum fun z _ => hsingle z
    _ = ((2 ^ n : ℕ) : ENNReal) * ENNReal.ofReal (Real.exp (-((n : ℝ) * t ^ 2 / 4))) := by
        simp [Fintype.card_fun, Fintype.card_bool]
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * Real.exp (-((n : ℝ) * t ^ 2 / 4))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
        simp

/-- Elementary geometric domination `2 * k + 9 ≤ 9 * (3 / 2)^k` for all `k : ℕ`. -/
theorem linear_le_nine_mul_three_halves_pow (k : ℕ) :
    2 * (k : ℝ) + 9 ≤ 9 * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith

/-- Uniform second-moment bound: `sup_G E[L(W)²] ≤ 100` over all simple `D`-regular graphs
with `n ≥ 1, D ≥ 1`. -/
theorem integral_opNormInfToTwo_sq_le {n D : ℕ} (hn : 0 < n) (hD : 1 ≤ D)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree D) :
    Integrable (fun g => opNormInfToTwo G D g ^ 2) (stdGaussian (Pairs n)) ∧
    ∫ g, opNormInfToTwo G D g ^ 2 ∂(stdGaussian (Pairs n)) ≤ 100 := by
  have hcont := (opNormInfToTwo_continuous G D).pow 2
  let layerSet : ℕ → Set (Pairs n → ℝ) := fun k =>
    {g' : Pairs n → ℝ | ((k + 4 : ℕ) : ℝ) < opNormInfToTwo G D g'}
  let layerTerm : ℕ → (Pairs n → ℝ) → ENNReal := fun k g' =>
    Set.indicator (layerSet k) (fun _ => ENNReal.ofReal (2 * (k : ℝ) + 9)) g'
  have hlayer : ∀ g : Pairs n → ℝ,
      ENNReal.ofReal (opNormInfToTwo G D g ^ 2) ≤
        ENNReal.ofReal 16 + ∑' k : ℕ, layerTerm k g := by
    intro g
    set L := opNormInfToTwo G D g
    have hL0 : 0 ≤ L := opNormInfToTwo_nonneg G D g
    by_cases h4 : L ≤ 4
    · have hsq : L ^ 2 ≤ 16 := by nlinarith
      exact (ENNReal.ofReal_le_ofReal hsq).trans le_self_add
    · push Not at h4
      have hceil_gt4 : 4 < ⌈L⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h4)
      let m : ℕ := ⌈L⌉₊ - 5
      have hm_add5 : m + 5 = ⌈L⌉₊ := by omega
      have hL_le : L ≤ ((m + 5 : ℕ) : ℝ) := by
        rw [hm_add5]; exact Nat.le_ceil L
      have hm_lt : ((m + 4 : ℕ) : ℝ) < L := by
        have hlt := Nat.ceil_lt_add_one hL0
        have h1 : (⌈L⌉₊ : ℝ) = ((m + 4 : ℕ) : ℝ) + 1 := by
          rw [← hm_add5]; push_cast; ring
        linarith
      have hsum_range : ∑ k ∈ Finset.range (m + 1), (2 * (k : ℝ) + 9) =
          ((m + 5 : ℕ) : ℝ) ^ 2 - 16 := by
        induction m with
        | zero => norm_num
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      have hsq_le : L ^ 2 ≤ 16 + ∑ k ∈ Finset.range (m + 1), (2 * (k : ℝ) + 9) := by
        rw [hsum_range]
        nlinarith
      have hfin_le : ENNReal.ofReal (∑ k ∈ Finset.range (m + 1), (2 * (k : ℝ) + 9)) ≤
          ∑' k : ℕ, layerTerm k g := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
        calc ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal (2 * (k : ℝ) + 9)
            = ∑ k ∈ Finset.range (m + 1), layerTerm k g := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hklt : g ∈ layerSet k := by
                change ((k + 4 : ℕ) : ℝ) < L
                have : ((k + 4 : ℕ) : ℝ) ≤ ((m + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 4 ≤ m + 4)
                linarith
              exact (Set.indicator_of_mem hklt (fun _ => ENNReal.ofReal (2 * (k : ℝ) + 9))).symm
          _ ≤ ∑' k : ℕ, layerTerm k g :=
              ENNReal.sum_le_tsum (Finset.range (m + 1))
      calc ENNReal.ofReal (L ^ 2)
          ≤ ENNReal.ofReal (16 + ∑ k ∈ Finset.range (m + 1), (2 * (k : ℝ) + 9)) :=
            ENNReal.ofReal_le_ofReal hsq_le
        _ = ENNReal.ofReal 16 + ENNReal.ofReal (∑ k ∈ Finset.range (m + 1), (2 * (k : ℝ) + 9)) :=
            ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)
        _ ≤ ENNReal.ofReal 16 + ∑' k : ℕ, layerTerm k g :=
            add_le_add (le_refl _) hfin_le
  have htail_k : ∀ k : ℕ,
      (stdGaussian (Pairs n)) (layerSet k) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
    intro k
    have ht : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have heq : layerSet k =
        {g' | 1 + ((k : ℝ) + 3) < opNormInfToTwo G D g'} := by
      ext g'; simp only [layerSet, Set.mem_setOf_eq, Nat.cast_add, Nat.cast_ofNat]
      constructor <;> intro h <;> linarith
    rw [heq]
    have hprob := prob_opNormInfToTwo_gt_le hn hD G hreg ht
    refine hprob.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h2n : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
      calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2e n
        _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hexp_le : (2 : ℝ) ^ n * Real.exp (-((n : ℝ) * ((k : ℝ) + 3) ^ 2 / 4)) ≤
        Real.exp (-((k : ℝ) + 1)) := by
      calc (2 : ℝ) ^ n * Real.exp (-((n : ℝ) * ((k : ℝ) + 3) ^ 2 / 4))
          ≤ Real.exp (n : ℝ) * Real.exp (-((n : ℝ) * ((k : ℝ) + 3) ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_right h2n (Real.exp_nonneg _)
        _ = Real.exp ((n : ℝ) * (1 - ((k : ℝ) + 3) ^ 2 / 4)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-((k : ℝ) + 1)) := by
            refine Real.exp_le_exp.mpr ?_
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
            have hk_neg : 1 - ((k : ℝ) + 3) ^ 2 / 4 ≤ -((k : ℝ) + 1) := by
              nlinarith [sq_nonneg (k : ℝ)]
            nlinarith
    have hhalf : Real.exp (-((k : ℝ) + 1)) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      have h1 : Real.exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) h2e
      have h2 : Real.exp (-((k : ℝ) + 1)) = (Real.exp (-1 : ℝ)) ^ (k + 1) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h2]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) h1 (k + 1)
    exact hexp_le.trans hhalf
  have hlint_le : ∫⁻ g, ENNReal.ofReal (opNormInfToTwo G D g ^ 2) ∂(stdGaussian (Pairs n)) ≤
      ENNReal.ofReal 100 := by
    have hmeas_ind : ∀ k : ℕ, Measurable (layerTerm k) := fun k =>
      measurable_const.indicator (isOpen_lt continuous_const (opNormInfToTwo_continuous G D)).measurableSet
    calc ∫⁻ g, ENNReal.ofReal (opNormInfToTwo G D g ^ 2) ∂(stdGaussian (Pairs n))
        ≤ ∫⁻ g, (ENNReal.ofReal 16 + ∑' k : ℕ, layerTerm k g) ∂(stdGaussian (Pairs n)) :=
          lintegral_mono hlayer
      _ = ENNReal.ofReal 16 + ∑' k : ℕ,
            ∫⁻ g, layerTerm k g ∂(stdGaussian (Pairs n)) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum (fun k => (hmeas_ind k).aemeasurable)]
      _ ≤ ENNReal.ofReal 16 + ∑' k : ℕ, ENNReal.ofReal ((9 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) := by
          refine add_le_add (le_refl _) (ENNReal.tsum_le_tsum fun k => ?_)
          have hopen : MeasurableSet (layerSet k) :=
            (isOpen_lt continuous_const (opNormInfToTwo_continuous G D)).measurableSet
          dsimp only [layerTerm]
          rw [lintegral_indicator hopen, lintegral_const, Measure.restrict_apply_univ]
          calc ENNReal.ofReal (2 * (k : ℝ) + 9) * (stdGaussian (Pairs n)) (layerSet k)
              ≤ ENNReal.ofReal (2 * (k : ℝ) + 9) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) :=
                mul_le_mul' (le_refl _) (htail_k k)
            _ = ENNReal.ofReal ((2 * (k : ℝ) + 9) * (1 / 2 : ℝ) ^ (k + 1)) :=
                (ENNReal.ofReal_mul (by positivity)).symm
            _ ≤ ENNReal.ofReal ((9 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hdom := linear_le_nine_mul_three_halves_pow k
                calc (2 * (k : ℝ) + 9) * (1 / 2 : ℝ) ^ (k + 1)
                    ≤ (9 * (3 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ (k + 1) :=
                      mul_le_mul_of_nonneg_right hdom (by positivity)
                  _ = (9 / 2 : ℝ) * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ k := by
                      rw [pow_succ, mul_pow]; ring
                  _ = (9 / 2 : ℝ) * (3 / 4 : ℝ) ^ k := by norm_num
      _ = ENNReal.ofReal 16 + ENNReal.ofReal 18 := by
          congr 1
          have hsum : Summable (fun k : ℕ => (9 / 2 : ℝ) * (3 / 4 : ℝ) ^ k) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum,
            tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
      _ ≤ ENNReal.ofReal 100 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hint : Integrable (fun g => opNormInfToTwo G D g ^ 2) (stdGaussian (Pairs n)) := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)
  rw [← h1] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hlint_le

/-! ## Binary entropy regularity and Lemma A.2 (`lem:tap`) -/

/-- Binary entropy `binEnt` is continuous on `[-1, 1]` (hence `binEnt ∘ θ` is continuous and
bounded whenever `θ` is continuous with values in `(-1, 1)`). -/
theorem continuousOn_binEnt : ContinuousOn binEnt (Set.Icc (-1 : ℝ) 1) := by
  have hlog : Continuous (fun t : ℝ => t * Real.log t) := Real.continuous_mul_log
  have h1 : Continuous (fun s : ℝ => -((1 + s) / 2 * Real.log ((1 + s) / 2)) -
      ((1 - s) / 2 * Real.log ((1 - s) / 2))) := by
    refine Continuous.sub (Continuous.neg ?_) ?_
    · exact hlog.comp (by fun_prop)
    · exact hlog.comp (by fun_prop)
  have heq : binEnt = fun s : ℝ => -((1 + s) / 2 * Real.log ((1 + s) / 2)) -
      ((1 - s) / 2 * Real.log ((1 - s) / 2)) := by
    funext s; unfold binEnt; ring
  rw [heq]
  exact h1.continuousOn

theorem abs_binEnt_le_log_two {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    |binEnt s| ≤ Real.log 2 := by
  have hterm : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ -(p * Real.log p) ∧ -(p * Real.log p) ≤ 1 := by
    intro p hp0 hp1
    by_cases h0 : p = 0
    · subst h0; simp
    · have hp : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
      have hlog_le : Real.log p ≤ 0 := Real.log_nonpos hp0 hp1
      have hlog_ge : -1 ≤ p * Real.log p := by
        have h1 : Real.log p⁻¹ ≤ p⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
        rw [Real.log_inv] at h1
        have h2 : -(p * Real.log p) ≤ p * (p⁻¹ - 1) := by
          have := mul_le_mul_of_nonneg_left h1 hp0
          linarith
        have h3 : p * (p⁻¹ - 1) = 1 - p := by field_simp
        linarith
      exact ⟨by nlinarith, by linarith⟩
  -- In fact `0 ≤ binEnt s ≤ 2` is already enough for boundedness, and exact `log 2` holds by concavity
  have hp1 : 0 ≤ (1 + s) / 2 ∧ (1 + s) / 2 ≤ 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hp2 : 0 ≤ (1 - s) / 2 ∧ (1 - s) / 2 ≤ 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hnn : 0 ≤ binEnt s := by
    unfold binEnt
    have h1 := (hterm _ hp1.1 hp1.2).1
    have h2 := (hterm _ hp2.1 hp2.2).1
    linarith
  rw [abs_of_nonneg hnn]
  -- Concavity of `log`: `(1+s)/2 * log(2/(1+s)) + (1-s)/2 * log(2/(1-s)) ≤ log(2) → binEnt s ≤ log 2`
  -- Wait: simpler via `log(x) ≤ x - 1` applied to `1 / (2 p)`!
  -- Actually `log((1+s)/2) ≥ 1 - 2/(1+s)`? No, we want `binEnt s ≤ log 2`, i.e.
  -- `p log(1/(2p)) + (1-p) log(1/(2(1-p))) ≤ 0`, which follows IMMEDIATELY from `log t ≤ t - 1`!
  have hle : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → -(p * Real.log p) - ((1 - p) * Real.log (1 - p)) ≤ Real.log 2 := by
    intro p hp0 hp1
    by_cases h0 : p = 0
    · subst h0; simp [Real.log_nonneg one_le_two]
    · by_cases h1 : p = 1
      · subst h1; simp [Real.log_nonneg one_le_two]
      · have hp : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
        have hq : 0 < 1 - p := by
          have : p < 1 := lt_of_le_of_ne hp1 h1
          linarith
        have hlog1 : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hlog2 : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hm1 : p * Real.log (1 / (2 * p)) ≤ 1 / 2 - p := by
          have := mul_le_mul_of_nonneg_left hlog1 hp.le
          have heq : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp
          linarith
        have hm2 : (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ 1 / 2 - (1 - p) := by
          have := mul_le_mul_of_nonneg_left hlog2 hq.le
          have heq : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by field_simp
          linarith
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp.ne'] at hm1
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hq.ne'] at hm2
        linarith
  have h1 := hle ((1 + s) / 2) hp1.1 hp1.2
  have hq : 1 - (1 + s) / 2 = (1 - s) / 2 := by ring
  rw [hq] at h1
  unfold binEnt
  linarith

/-- Cauchy–Schwarz for expectations of nonnegative `L²` random variables on a probability measure. -/
theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, g x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun x => mul_nonneg (hf x) (hg x)
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A - 2 * s * B + C := by
    intro s
    have hnn : 0 ≤ ∫ x, (s * f x - g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (s * f x - g x) ^ 2) = fun x => (s ^ 2 * f x ^ 2 - 2 * s * (f x * g x)) + g x ^ 2 := by
      funext x; ring
    have h1 : Integrable (fun x => s ^ 2 * f x ^ 2) μ := hf2.const_mul (s ^ 2)
    have h2 : Integrable (fun x => 2 * s * (f x * g x)) μ := hfg.const_mul (2 * s)
    have hsp1 := integral_add (h1.sub h2) hg2
    have hsp2 := integral_sub h1 h2
    dsimp only [Pi.sub_apply] at hsp1 hsp2
    rw [hexp, hsp1, hsp2, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hdisc : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · by_contra hgt; push Not at hgt
      have hBpos : 0 < B := by nlinarith
      have h1 := hquad ((C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub] at h1
      have h2 : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h1 := hquad (B / A)
      have h2 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by field_simp; ring
      rw [h2, div_nonneg_iff] at h1
      rcases h1 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  have hsq : B ^ 2 ≤ (Real.sqrt A * Real.sqrt C) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hC]; exact hdisc
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-- Helper for Lemma A.2: transfer of the Onsager term `(β²/4) n⁻¹ E[κᵀ B κ]`. -/
private theorem lemma_A_2_term4
    (R : PolyRecursion) (θ : (Fin R.K → ℝ) → ℝ) (A : Matrix (Fin R.K) (Fin R.K) ℝ)
    (hθ_cont : Continuous θ)
    (hκ_bd : ∀ x, |1 - θ x ^ 2| ≤ 1)
    (hSE : ∀ P : MvPolynomial (Fin R.K) ℝ,
      Tendsto (fun D : ℕ =>
        ∫ g, MvPolynomial.eval
            (R.eval (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩) P
          ∂(stdGaussian (Pairs (2 ^ D))))
        atTop (𝓝 (∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K)))))
    (β δ₄ : ℝ) (hδ₄ : 0 < δ₄) :
    ∃ D₄ : ℕ, ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      D₄ ≤ D → 1 ≤ n → G.IsRegularOfDegree D →
      |(n : ℝ)⁻¹ * ((β ^ 2 / 4) * ∫ g, (∑ i, ∑ j, walkMatrix G D i j *
            (1 - θ (R.eval G D g i) ^ 2) * (1 - θ (R.eval G D g j) ^ 2))
            ∂(stdGaussian (Pairs n))) -
        ((2 ^ D : ℕ) : ℝ)⁻¹ * ((β ^ 2 / 4) * ∫ g, (∑ i, ∑ j, walkMatrix (hypercubeGraph D) D i j *
            (1 - θ (R.eval (hypercubeGraph D) D g i) ^ 2) *
            (1 - θ (R.eval (hypercubeGraph D) D g j) ^ 2))
            ∂(stdGaussian (Pairs (2 ^ D))))| ≤ δ₄ := by
  set η : ℝ := δ₄ / (6 * (β ^ 2 / 4 + 1) * 4) with hη_def
  have hη_pos : 0 < η := by positivity
  obtain ⟨F, hF_l2⟩ := exists_mvPoly_l2_close_gaussian A (fun x => 1 - θ x ^ 2)
    (continuous_const.sub (hθ_cont.pow 2)) ⟨1, hκ_bd⟩ (lt_min (sq_pos_of_pos hη_pos) zero_lt_one)
  let eF : HistTerm := HistTerm.ofMvPoly F R.uTerm
  obtain ⟨D_sq, hD_sq⟩ := tendsto_expectation_sq_diff_uniform R A hSE
    (fun x => 1 - θ x ^ 2) (continuous_const.sub (hθ_cont.pow 2)) hκ_bd F
    (min (η ^ 2) 1) (lt_min (sq_pos_of_pos hη_pos) zero_lt_one)
  let eQ : HistTerm := HistTerm.mul eF (HistTerm.mulB eF)
  obtain ⟨CQ, hCQ0, hCQ⟩ := lemma_A_1_diff eQ
  obtain ⟨D_C, hD_C⟩ := exists_nat_gt (6 * (β ^ 2 / 4 + 1) * CQ / δ₄)
  refine ⟨max (max D_sq D_C) 1, fun D n G _ hD hn hreg => ?_⟩
  have hD1 : 1 ≤ D := le_of_max_le_right hD
  have hD_sq' : D_sq ≤ D := le_trans (le_max_left _ _) (le_of_max_le_left hD)
  have hD_C' : D_C ≤ D := le_trans (le_max_right _ _) (le_of_max_le_left hD)
  have happrox : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      1 ≤ m → H.IsRegularOfDegree D →
      |(m : ℝ)⁻¹ * ∫ g, (∑ i, ∑ j, walkMatrix H D i j *
            (1 - θ (R.eval H D g i) ^ 2) * (1 - θ (R.eval H D g j) ^ 2))
            ∂(stdGaussian (Pairs m)) -
        (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ g, eQ.eval H D g i ∂(stdGaussian (Pairs m))| ≤
        4 * Real.sqrt 2 * η := by
    intro m H _ hm hH
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hBsymm : IsStochSymm (walkMatrix H D) := PressureTransfer_walk_isStochSymm H hH hD1
    have hpt : ∀ g : Pairs m → ℝ,
        |(m : ℝ)⁻¹ * (∑ i, ∑ j, walkMatrix H D i j *
            (1 - θ (R.eval H D g i) ^ 2) * (1 - θ (R.eval H D g j) ^ 2)) -
          (m : ℝ)⁻¹ * ∑ i : Fin m, eQ.eval H D g i| ≤
          norm2n (fun i => (1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) *
            (1 + norm2n (fun i => eF.eval H D g i)) := by
      intro g
      let κ : Fin m → ℝ := fun i => 1 - θ (R.eval H D g i) ^ 2
      let f : Fin m → ℝ := fun i => eF.eval H D g i
      have hQ_eq : ∑ i : Fin m, eQ.eval H D g i =
          ∑ i, ∑ j, walkMatrix H D i j * f i * f j := by
        simp only [eQ, f, HistTerm.eval, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hdiff_eq : (∑ i, ∑ j, walkMatrix H D i j * κ i * κ j) -
          (∑ i, ∑ j, walkMatrix H D i j * f i * f j) =
          ∑ i, ∑ j, walkMatrix H D i j * (κ i - f i) * (κ j + f j) := by
        have hsymm_sum : ∑ i, ∑ j, walkMatrix H D i j * (κ i * f j) =
            ∑ i, ∑ j, walkMatrix H D i j * (f i * κ j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hBsymm.1.apply j i]; ring
        have hexp : ∑ i, ∑ j, walkMatrix H D i j * (κ i - f i) * (κ j + f j) =
            (∑ i, ∑ j, walkMatrix H D i j * κ i * κ j) -
            (∑ i, ∑ j, walkMatrix H D i j * f i * f j) +
            ((∑ i, ∑ j, walkMatrix H D i j * (κ i * f j)) -
              (∑ i, ∑ j, walkMatrix H D i j * (f i * κ j))) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hexp, hsymm_sum, sub_self, add_zero]
      rw [hQ_eq, ← mul_sub, hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hmpos)]
      have hsum_le : |∑ i, ∑ j, walkMatrix H D i j * (κ i - f i) * (κ j + f j)| ≤
          ∑ i, ∑ j, walkMatrix H D i j * |κ i - f i| * |κ j + f j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
        rw [abs_mul, abs_mul, abs_of_nonneg (hBsymm.2.1 i j)]
      have hcsB : (∑ i, ∑ j, walkMatrix H D i j * |κ i - f i| * |κ j + f j|) ^ 2 ≤
          (∑ i, (κ i - f i) ^ 2) * (∑ j, (κ j + f j) ^ 2) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m))
          (fun p => Real.sqrt (walkMatrix H D p.1 p.2) * |κ p.1 - f p.1|)
          (fun p => Real.sqrt (walkMatrix H D p.1 p.2) * |κ p.2 + f p.2|)
        have hlhs : ∑ p : Fin m × Fin m,
              (Real.sqrt (walkMatrix H D p.1 p.2) * |κ p.1 - f p.1|) *
              (Real.sqrt (walkMatrix H D p.1 p.2) * |κ p.2 + f p.2|) =
            ∑ i, ∑ j, walkMatrix H D i j * |κ i - f i| * |κ j + f j| := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hsq := Real.mul_self_sqrt (hBsymm.2.1 i j)
          calc (Real.sqrt (walkMatrix H D i j) * |κ i - f i|) *
                (Real.sqrt (walkMatrix H D i j) * |κ j + f j|)
              = (Real.sqrt (walkMatrix H D i j) * Real.sqrt (walkMatrix H D i j)) *
                |κ i - f i| * |κ j + f j| := by ring
            _ = walkMatrix H D i j * |κ i - f i| * |κ j + f j| := by rw [hsq]
        have hrhs1 : ∑ p : Fin m × Fin m,
              (Real.sqrt (walkMatrix H D p.1 p.2) * |κ p.1 - f p.1|) ^ 2 =
            ∑ i, (κ i - f i) ^ 2 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : ∀ j, (Real.sqrt (walkMatrix H D i j) * |κ i - f i|) ^ 2 =
              walkMatrix H D i j * (κ i - f i) ^ 2 := fun j => by
            rw [mul_pow, Real.sq_sqrt (hBsymm.2.1 i j), sq_abs]
          simp_rw [h1, ← Finset.sum_mul, hBsymm.2.2 i, one_mul]
        have hrhs2 : ∑ p : Fin m × Fin m,
              (Real.sqrt (walkMatrix H D p.1 p.2) * |κ p.2 + f p.2|) ^ 2 =
            ∑ j, (κ j + f j) ^ 2 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : ∀ i, (Real.sqrt (walkMatrix H D i j) * |κ j + f j|) ^ 2 =
              walkMatrix H D j i * (κ j + f j) ^ 2 := fun i => by
            rw [mul_pow, Real.sq_sqrt (hBsymm.2.1 i j), sq_abs, hBsymm.1.apply i j]
          simp_rw [h1, ← Finset.sum_mul, hBsymm.2.2 j, one_mul]
        rw [hlhs, hrhs1, hrhs2] at hcs
        exact hcs
      have htri_kf : norm2n (fun j => κ j + f j) ≤ 1 + norm2n f := by
        have h1 : norm2n (fun j => κ j + f j) ≤ norm2n κ + norm2n f := by
          have := norm2n_sum_smul_le hm ({true, false} : Finset Bool) (fun _ => 1)
            (fun _ _ => zero_le_one) (fun b => if b then κ else f)
          simpa using this
        have hκ_le1 : norm2n κ ≤ 1 := by
          unfold norm2n
          have hsq : (m : ℝ)⁻¹ * ∑ i : Fin m, κ i ^ 2 ≤ 1 := by
            calc _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (1 : ℝ) := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
                  have := hκ_bd (R.eval H D g i)
                  nlinarith [sq_abs (κ i), abs_nonneg (κ i)]
              _ = 1 := by simp; field_simp
          exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
        linarith
      have hnorm_prod : (m : ℝ)⁻¹ * ∑ i, ∑ j, walkMatrix H D i j * |κ i - f i| * |κ j + f j| ≤
          norm2n (fun i => κ i - f i) * norm2n (fun j => κ j + f j) := by
        have hsq_le : ((m : ℝ)⁻¹ * ∑ i, ∑ j, walkMatrix H D i j * |κ i - f i| * |κ j + f j|) ^ 2 ≤
            (norm2n (fun i => κ i - f i) * norm2n (fun j => κ j + f j)) ^ 2 := by
          rw [mul_pow, mul_pow]
          unfold norm2n
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          calc (m : ℝ)⁻¹ ^ 2 * (∑ i, ∑ j, walkMatrix H D i j * |κ i - f i| * |κ j + f j|) ^ 2
              ≤ (m : ℝ)⁻¹ ^ 2 * ((∑ i, (κ i - f i) ^ 2) * (∑ j, (κ j + f j) ^ 2)) :=
                mul_le_mul_of_nonneg_left hcsB (by positivity)
            _ = ((m : ℝ)⁻¹ * ∑ i, (κ i - f i) ^ 2) * ((m : ℝ)⁻¹ * ∑ j, (κ j + f j) ^ 2) := by ring
        have hnn1 : 0 ≤ (m : ℝ)⁻¹ * ∑ i, ∑ j, walkMatrix H D i j * |κ i - f i| * |κ j + f j| :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (mul_nonneg (hBsymm.2.1 _ _) (abs_nonneg _)) (abs_nonneg _))
        have hnn2 : 0 ≤ norm2n (fun i => κ i - f i) * norm2n (fun j => κ j + f j) :=
          mul_nonneg (norm2n_nonneg _) (norm2n_nonneg _)
        nlinarith
      calc (m : ℝ)⁻¹ * |∑ i, ∑ j, walkMatrix H D i j * (κ i - f i) * (κ j + f j)|
          ≤ (m : ℝ)⁻¹ * ∑ i, ∑ j, walkMatrix H D i j * |κ i - f i| * |κ j + f j| :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ norm2n (fun i => κ i - f i) * norm2n (fun j => κ j + f j) := hnorm_prod
        _ ≤ norm2n (fun i => κ i - f i) * (1 + norm2n f) :=
            mul_le_mul_of_nonneg_left htri_kf (norm2n_nonneg _)
    have hdiff_sq_i : ∀ i : Fin m,
        Integrable (fun g => ((1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) ^ 2)
          (stdGaussian (Pairs m)) ∧
        ∫ g, ((1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) ^ 2 ∂(stdGaussian (Pairs m)) ≤
          2 * min (η ^ 2) 1 := by
      intro i
      have hF2 := (lemma_A_1_moments eF 2).choose_spec.2 D m H hD1 hH i
      have hcont_i : Continuous (fun g => ((1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) ^ 2) := by
        have h1 : Continuous (fun g => 1 - θ (R.eval H D g i) ^ 2) :=
          continuous_const.sub ((hθ_cont.comp (R.continuous_eval H D i)).pow 2)
        have h2 : Continuous (fun g => eF.eval H D g i) := by
          have heq : (fun g => eF.eval H D g i) =
              fun g => MvPolynomial.eval (R.eval H D g i) F :=
            funext fun g => HistTerm.eval_ofMvPoly H D g i F R.uTerm
          rw [heq]; exact (continuous_mvPoly_eval F).comp (R.continuous_eval H D i)
        exact (h1.sub h2).pow 2
      have hint_i : Integrable (fun g => ((1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) ^ 2)
          (stdGaussian (Pairs m)) := by
        refine Integrable.mono' (((integrable_const (1 : ℝ)).add hF2.1).const_mul 2)
          hcont_i.aestronglyMeasurable (ae_of_all _ fun g => ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := hκ_bd (R.eval H D g i)
        nlinarith [sq_abs (1 - θ (R.eval H D g i) ^ 2), abs_nonneg (1 - θ (R.eval H D g i) ^ 2),
          sq_abs (eF.eval H D g i),
          sq_nonneg ((1 - θ (R.eval H D g i) ^ 2) + eF.eval H D g i)]
      refine ⟨hint_i, ?_⟩
      have hclose := hD_sq D m H hD_sq' hm hH i
      have heq_g : ∀ g, eF.eval H D g i = MvPolynomial.eval (R.eval H D g i) F :=
        fun g => HistTerm.eval_ofMvPoly H D g i F R.uTerm
      simp_rw [heq_g]
      linarith [(abs_le.mp hclose).2, hF_l2]
    have hdiff_norm_sq : Integrable (fun g =>
          norm2n (fun i => (1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) ^ 2)
          (stdGaussian (Pairs m)) ∧
        ∫ g, norm2n (fun i => (1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) ^ 2
          ∂(stdGaussian (Pairs m)) ≤ 2 * min (η ^ 2) 1 := by
      have heq : (fun g => norm2n (fun i => (1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) ^ 2) =
          fun g => (m : ℝ)⁻¹ * ∑ i : Fin m,
            ((1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) ^ 2 := by
        funext g; unfold norm2n; rw [Real.sq_sqrt (by positivity)]
      rw [heq]
      refine ⟨(integrable_finsetSum _ fun i _ => (hdiff_sq_i i).1).const_mul _, ?_⟩
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (hdiff_sq_i i).1]
      calc (m : ℝ)⁻¹ * ∑ i : Fin m, _
          ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (2 * min (η ^ 2) 1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hdiff_sq_i i).2) (by positivity)
        _ = 2 * min (η ^ 2) 1 := by simp; field_simp
    have hF_norm_sq : Integrable (fun g => (1 + norm2n (fun i => eF.eval H D g i)) ^ 2)
          (stdGaussian (Pairs m)) ∧
        ∫ g, (1 + norm2n (fun i => eF.eval H D g i)) ^ 2 ∂(stdGaussian (Pairs m)) ≤ 16 := by
      have hF_sq : Integrable (fun g => norm2n (fun i => eF.eval H D g i) ^ 2)
          (stdGaussian (Pairs m)) ∧
          ∫ g, norm2n (fun i => eF.eval H D g i) ^ 2 ∂(stdGaussian (Pairs m)) ≤ 6 := by
        have heq : (fun g => norm2n (fun i => eF.eval H D g i) ^ 2) =
            fun g => (m : ℝ)⁻¹ * ∑ i : Fin m, (eF.eval H D g i) ^ 2 := by
          funext g; unfold norm2n; rw [Real.sq_sqrt (by positivity)]
        rw [heq]
        have hFi : ∀ i : Fin m, Integrable (fun g => (eF.eval H D g i) ^ 2)
            (stdGaussian (Pairs m)) ∧
            ∫ g, (eF.eval H D g i) ^ 2 ∂(stdGaussian (Pairs m)) ≤ 6 := by
          intro i
          have h1 := (lemma_A_1_moments eF 2).choose_spec.2 D m H hD1 hH i
          have hint : Integrable (fun g => (eF.eval H D g i) ^ 2) (stdGaussian (Pairs m)) := by
            simpa [sq_abs] using h1.1
          refine ⟨hint, ?_⟩
          have hdom : ∀ g, (eF.eval H D g i) ^ 2 ≤
              2 * (1 + ((1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) ^ 2) := by
            intro g
            have := hκ_bd (R.eval H D g i)
            have hsqk : (1 - θ (R.eval H D g i) ^ 2) ^ 2 ≤ 1 := by
              nlinarith [sq_abs (1 - θ (R.eval H D g i) ^ 2), abs_nonneg (1 - θ (R.eval H D g i) ^ 2)]
            nlinarith [sq_nonneg (eF.eval H D g i - 2 * (1 - θ (R.eval H D g i) ^ 2))]
          have hdom_int : Integrable (fun g =>
              2 * (1 + ((1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) ^ 2))
              (stdGaussian (Pairs m)) :=
            ((integrable_const (1 : ℝ)).add (hdiff_sq_i i).1).const_mul 2
          have hmono := integral_mono hint hdom_int hdom
          have hadd := integral_add (integrable_const (1 : ℝ)) (hdiff_sq_i i).1
          rw [integral_const_mul, hadd, integral_const, probReal_univ, one_smul] at hmono
          have hmin : min (η ^ 2) 1 ≤ 1 := min_le_right _ _
          linarith [(hdiff_sq_i i).2]
        refine ⟨(integrable_finsetSum _ fun i _ => (hFi i).1).const_mul _, ?_⟩
        rw [integral_const_mul, integral_finsetSum _ fun i _ => (hFi i).1]
        calc (m : ℝ)⁻¹ * ∑ i : Fin m, _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (6 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hFi i).2) (by positivity)
          _ = 6 := by simp; field_simp
      have hcontF : Continuous (fun g => (1 + norm2n (fun i => eF.eval H D g i)) ^ 2) := by
        have h1 : ∀ i, Continuous (fun g => eF.eval H D g i) := fun i => by
          have heq : (fun g => eF.eval H D g i) = fun g => MvPolynomial.eval (R.eval H D g i) F :=
            funext fun g => HistTerm.eval_ofMvPoly H D g i F R.uTerm
          rw [heq]; exact (continuous_mvPoly_eval F).comp (R.continuous_eval H D i)
        unfold norm2n
        refine Continuous.pow (continuous_const.add (Continuous.sqrt
          (continuous_const.mul (continuous_finsetSum _ fun i _ => (h1 i).pow 2)))) 2
      have hdom : ∀ g, (1 + norm2n (fun i => eF.eval H D g i)) ^ 2 ≤
          2 + 2 * norm2n (fun i => eF.eval H D g i) ^ 2 := fun g => by
        nlinarith [sq_nonneg (norm2n (fun i => eF.eval H D g i) - 1)]
      have hdom_int : Integrable (fun g => 2 + 2 * norm2n (fun i => eF.eval H D g i) ^ 2)
          (stdGaussian (Pairs m)) :=
        (integrable_const (2 : ℝ)).add (hF_sq.1.const_mul 2)
      have hint : Integrable (fun g => (1 + norm2n (fun i => eF.eval H D g i)) ^ 2)
          (stdGaussian (Pairs m)) := by
        refine Integrable.mono' hdom_int
          hcontF.aestronglyMeasurable (ae_of_all _ fun g => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom g
      refine ⟨hint, ?_⟩
      have hmono := integral_mono hint hdom_int hdom
      have hadd := integral_add (integrable_const (2 : ℝ)) (hF_sq.1.const_mul 2)
      rw [hadd, integral_const, integral_const_mul, probReal_univ, one_smul] at hmono
      linarith [hF_sq.2]
    have hprod_int : Integrable (fun g =>
        norm2n (fun i => (1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) *
          (1 + norm2n (fun i => eF.eval H D g i))) (stdGaussian (Pairs m)) := by
      have hcontP : Continuous (fun g =>
          norm2n (fun i => (1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) *
            (1 + norm2n (fun i => eF.eval H D g i))) := by
        have h1 : ∀ i, Continuous (fun g => eF.eval H D g i) := fun i => by
          have heq : (fun g => eF.eval H D g i) = fun g => MvPolynomial.eval (R.eval H D g i) F :=
            funext fun g => HistTerm.eval_ofMvPoly H D g i F R.uTerm
          rw [heq]; exact (continuous_mvPoly_eval F).comp (R.continuous_eval H D i)
        unfold norm2n
        refine Continuous.mul (Continuous.sqrt (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          ((continuous_const.sub ((hθ_cont.comp (R.continuous_eval H D i)).pow 2)).sub (h1 i)).pow 2)))
          (continuous_const.add (Continuous.sqrt (continuous_const.mul
            (continuous_finsetSum _ fun i _ => (h1 i).pow 2))))
      refine Integrable.mono' (hdiff_norm_sq.1.add hF_norm_sq.1) hcontP.aestronglyMeasurable
        (ae_of_all _ fun g => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (norm2n_nonneg _) (by linarith [norm2n_nonneg (fun i => eF.eval H D g i)]))]
      nlinarith [sq_nonneg (norm2n (fun i => (1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) -
        (1 + norm2n (fun i => eF.eval H D g i)))]
    have hint_κ : Integrable (fun g => (m : ℝ)⁻¹ * ∑ i, ∑ j, walkMatrix H D i j *
          (1 - θ (R.eval H D g i) ^ 2) * (1 - θ (R.eval H D g j) ^ 2))
          (stdGaussian (Pairs m)) := by
      have hcontK : Continuous (fun g => (m : ℝ)⁻¹ * ∑ i, ∑ j, walkMatrix H D i j *
          (1 - θ (R.eval H D g i) ^ 2) * (1 - θ (R.eval H D g j) ^ 2)) :=
        continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (continuous_const.mul (continuous_const.sub ((hθ_cont.comp (R.continuous_eval H D i)).pow 2))).mul
            (continuous_const.sub ((hθ_cont.comp (R.continuous_eval H D j)).pow 2)))
      refine Integrable.of_bound hcontK.aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hmpos)]
      calc (m : ℝ)⁻¹ * |∑ i, ∑ j, walkMatrix H D i j *
            (1 - θ (R.eval H D g i) ^ 2) * (1 - θ (R.eval H D g j) ^ 2)|
          ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m,
              |walkMatrix H D i j * (1 - θ (R.eval H D g i) ^ 2) * (1 - θ (R.eval H D g j) ^ 2)| :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)) (by positivity)
        _ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, walkMatrix H D i j := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
              (by positivity)
            rw [abs_mul, abs_mul, abs_of_nonneg (hBsymm.2.1 i j)]
            have h1 := hκ_bd (R.eval H D g i)
            have h2 := hκ_bd (R.eval H D g j)
            have h3 : |1 - θ (R.eval H D g i) ^ 2| * |1 - θ (R.eval H D g j) ^ 2| ≤ 1 := by
              nlinarith [abs_nonneg (1 - θ (R.eval H D g i) ^ 2), abs_nonneg (1 - θ (R.eval H D g j) ^ 2)]
            nlinarith [hBsymm.2.1 i j]
        _ = 1 := by simp_rw [hBsymm.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; field_simp
    have hint_Q : Integrable (fun g => (m : ℝ)⁻¹ * ∑ i : Fin m, eQ.eval H D g i)
        (stdGaussian (Pairs m)) :=
      (integrable_finsetSum _ fun i _ => eQ.integrable hD1 H i).const_mul _
    have hrew : (m : ℝ)⁻¹ * ∫ g, (∑ i, ∑ j, walkMatrix H D i j *
          (1 - θ (R.eval H D g i) ^ 2) * (1 - θ (R.eval H D g j) ^ 2))
          ∂(stdGaussian (Pairs m)) -
        (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ g, eQ.eval H D g i ∂(stdGaussian (Pairs m)) =
        ∫ g, ((m : ℝ)⁻¹ * (∑ i, ∑ j, walkMatrix H D i j *
            (1 - θ (R.eval H D g i) ^ 2) * (1 - θ (R.eval H D g j) ^ 2)) -
          (m : ℝ)⁻¹ * ∑ i : Fin m, eQ.eval H D g i) ∂(stdGaussian (Pairs m)) := by
      rw [integral_sub hint_κ hint_Q, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun i _ => eQ.integrable hD1 H i]
    rw [hrew]
    have hcs := integral_mul_le_sqrt_mul_sqrt
      (fun g => norm2n_nonneg _)
      (fun g => by linarith [norm2n_nonneg (fun i => eF.eval H D g i)])
      hdiff_norm_sq.1 hF_norm_sq.1 hprod_int
    have hsq1 : Real.sqrt (∫ g, norm2n (fun i => (1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) ^ 2
          ∂(stdGaussian (Pairs m))) ≤ Real.sqrt 2 * η := by
      calc _ ≤ Real.sqrt (2 * min (η ^ 2) 1) := Real.sqrt_le_sqrt hdiff_norm_sq.2
        _ ≤ Real.sqrt (2 * η ^ 2) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
        _ = Real.sqrt 2 * η := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hη_pos.le]
    have hsq2 : Real.sqrt (∫ g, (1 + norm2n (fun i => eF.eval H D g i)) ^ 2
          ∂(stdGaussian (Pairs m))) ≤ 4 := by
      calc _ ≤ Real.sqrt 16 := Real.sqrt_le_sqrt hF_norm_sq.2
        _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc |∫ g, _ ∂(stdGaussian (Pairs m))|
        ≤ ∫ g, |(m : ℝ)⁻¹ * (∑ i, ∑ j, walkMatrix H D i j *
            (1 - θ (R.eval H D g i) ^ 2) * (1 - θ (R.eval H D g j) ^ 2)) -
          (m : ℝ)⁻¹ * ∑ i : Fin m, eQ.eval H D g i| ∂(stdGaussian (Pairs m)) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ g, norm2n (fun i => (1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) *
            (1 + norm2n (fun i => eF.eval H D g i)) ∂(stdGaussian (Pairs m)) :=
          integral_mono (hint_κ.sub hint_Q).abs hprod_int hpt
      _ ≤ Real.sqrt (∫ g, norm2n (fun i => (1 - θ (R.eval H D g i) ^ 2) - eF.eval H D g i) ^ 2
            ∂(stdGaussian (Pairs m))) *
          Real.sqrt (∫ g, (1 + norm2n (fun i => eF.eval H D g i)) ^ 2
            ∂(stdGaussian (Pairs m))) := hcs
      _ ≤ (Real.sqrt 2 * η) * 4 :=
          mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * Real.sqrt 2 * η := by ring
  have hG := happrox n G hn hreg
  have hQ := happrox (2 ^ D) (hypercubeGraph D) Nat.one_le_two_pow
    (hypercubeGraph_isRegularOfDegree D)
  have hmid : |(n : ℝ)⁻¹ * ∑ i : Fin n, ∫ g, eQ.eval G D g i ∂(stdGaussian (Pairs n)) -
      ((2 ^ D : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ D),
        ∫ g, eQ.eval (hypercubeGraph D) D g i ∂(stdGaussian (Pairs (2 ^ D)))| ≤
      2 * CQ / (D : ℝ) := by
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h2pos : (0 : ℝ) < (2 ^ D : ℕ) := by positivity
    set val0 := ∫ g, eQ.eval (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩
      ∂(stdGaussian (Pairs (2 ^ D)))
    have havg_bd : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
        1 ≤ m → H.IsRegularOfDegree D →
        |(m : ℝ)⁻¹ * ∑ i : Fin m, ∫ g, eQ.eval H D g i ∂(stdGaussian (Pairs m)) - val0| ≤
          CQ / (D : ℝ) := by
      intro m H _ hm hH
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      have hrew : (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ g, eQ.eval H D g i ∂(stdGaussian (Pairs m)) - val0 =
          (m : ℝ)⁻¹ * ∑ i : Fin m, (∫ g, eQ.eval H D g i ∂(stdGaussian (Pairs m)) - val0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; field_simp
      rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hmpos)]
      calc (m : ℝ)⁻¹ * |∑ i : Fin m, _|
          ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, |∫ g, eQ.eval H D g i ∂(stdGaussian (Pairs m)) - val0| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (CQ / (D : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hCQ D m H hD1 hH i).2)
              (by positivity)
        _ = CQ / (D : ℝ) := by simp; field_simp
    have h1 := havg_bd n G hn hreg
    have h2 := havg_bd (2 ^ D) (hypercubeGraph D) Nat.one_le_two_pow
      (hypercubeGraph_isRegularOfDegree D)
    calc _ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, ∫ g, eQ.eval G D g i ∂(stdGaussian (Pairs n)) - val0| +
          |val0 - ((2 ^ D : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ D),
            ∫ g, eQ.eval (hypercubeGraph D) D g i ∂(stdGaussian (Pairs (2 ^ D)))| :=
          abs_sub_le _ _ _
      _ ≤ CQ / (D : ℝ) + CQ / (D : ℝ) := by rw [abs_sub_comm val0]; exact add_le_add h1 h2
      _ = 2 * CQ / (D : ℝ) := by ring
  have hβ2_eq : (n : ℝ)⁻¹ * ((β ^ 2 / 4) * ∫ g, (∑ i, ∑ j, walkMatrix G D i j *
          (1 - θ (R.eval G D g i) ^ 2) * (1 - θ (R.eval G D g j) ^ 2))
          ∂(stdGaussian (Pairs n))) -
      ((2 ^ D : ℕ) : ℝ)⁻¹ * ((β ^ 2 / 4) * ∫ g, (∑ i, ∑ j, walkMatrix (hypercubeGraph D) D i j *
          (1 - θ (R.eval (hypercubeGraph D) D g i) ^ 2) *
          (1 - θ (R.eval (hypercubeGraph D) D g j) ^ 2))
          ∂(stdGaussian (Pairs (2 ^ D)))) =
      (β ^ 2 / 4) * ((n : ℝ)⁻¹ * ∫ g, (∑ i, ∑ j, walkMatrix G D i j *
          (1 - θ (R.eval G D g i) ^ 2) * (1 - θ (R.eval G D g j) ^ 2))
          ∂(stdGaussian (Pairs n)) -
        ((2 ^ D : ℕ) : ℝ)⁻¹ * ∫ g, (∑ i, ∑ j, walkMatrix (hypercubeGraph D) D i j *
          (1 - θ (R.eval (hypercubeGraph D) D g i) ^ 2) *
          (1 - θ (R.eval (hypercubeGraph D) D g j) ^ 2))
          ∂(stdGaussian (Pairs (2 ^ D)))) := by ring
  rw [hβ2_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 4)]
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
    have : Real.sqrt 2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  set AG := (n : ℝ)⁻¹ * ∫ g, (∑ i, ∑ j, walkMatrix G D i j *
      (1 - θ (R.eval G D g i) ^ 2) * (1 - θ (R.eval G D g j) ^ 2)) ∂(stdGaussian (Pairs n))
  set AQ := ((2 ^ D : ℕ) : ℝ)⁻¹ * ∫ g, (∑ i, ∑ j, walkMatrix (hypercubeGraph D) D i j *
      (1 - θ (R.eval (hypercubeGraph D) D g i) ^ 2) *
      (1 - θ (R.eval (hypercubeGraph D) D g j) ^ 2)) ∂(stdGaussian (Pairs (2 ^ D)))
  set BG := (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ g, eQ.eval G D g i ∂(stdGaussian (Pairs n))
  set BQ := ((2 ^ D : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ D),
      ∫ g, eQ.eval (hypercubeGraph D) D g i ∂(stdGaussian (Pairs (2 ^ D)))
  have htri : |AG - AQ| ≤ 8 * Real.sqrt 2 * η + 2 * CQ / (D : ℝ) := by
    calc |AG - AQ| ≤ |AG - BG| + |BG - AQ| := abs_sub_le AG BG AQ
      _ ≤ |AG - BG| + (|BG - BQ| + |BQ - AQ|) := add_le_add (le_refl _) (abs_sub_le BG BQ AQ)
      _ = |AG - BG| + |BG - BQ| + |AQ - BQ| := by rw [abs_sub_comm BQ AQ]; ring
      _ ≤ 4 * Real.sqrt 2 * η + 2 * CQ / (D : ℝ) + 4 * Real.sqrt 2 * η := by linarith
      _ = 8 * Real.sqrt 2 * η + 2 * CQ / (D : ℝ) := by ring
  have hCQD : (β ^ 2 / 4) * (2 * CQ / (D : ℝ)) ≤ δ₄ / 3 := by
    have hDC_lt : (6 * (β ^ 2 / 4 + 1) * CQ / δ₄) < (D : ℝ) :=
      lt_of_lt_of_le hD_C (by exact_mod_cast hD_C')
    have h1 : 6 * (β ^ 2 / 4 + 1) * CQ < (D : ℝ) * δ₄ := (div_lt_iff₀ hδ₄).mp hDC_lt
    have h2 : (β ^ 2 / 4) * (2 * CQ) ≤ (1 / 3) * (6 * (β ^ 2 / 4 + 1) * CQ) := by
      have hβ0 : 0 ≤ β ^ 2 / 4 := by positivity
      linarith [mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hCQ0]
    rw [show (β ^ 2 / 4) * (2 * CQ / (D : ℝ)) = ((β ^ 2 / 4) * (2 * CQ)) / (D : ℝ) by ring,
      div_le_iff₀ hDpos]
    linarith
  have hη_part : (β ^ 2 / 4) * (8 * Real.sqrt 2 * η) ≤ δ₄ / 2 := by
    have h1 : (β ^ 2 / 4) * (8 * Real.sqrt 2 * η) ≤ (β ^ 2 / 4 + 1) * (12 * η) := by
      refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_right (by linarith : 8 * Real.sqrt 2 ≤ 12) hη_pos.le)
    have h2 : (β ^ 2 / 4 + 1) * (12 * η) = δ₄ / 2 := by
      simp only [hη_def]; field_simp; ring
    linarith
  calc (β ^ 2 / 4) * |AG - AQ|
      ≤ (β ^ 2 / 4) * (8 * Real.sqrt 2 * η + 2 * CQ / (D : ℝ)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (β ^ 2 / 4) * (8 * Real.sqrt 2 * η) + (β ^ 2 / 4) * (2 * CQ / (D : ℝ)) := by ring
    _ ≤ δ₄ / 2 + δ₄ / 3 := add_le_add hη_part hCQD
    _ ≤ δ₄ := by linarith

/-- Helper for Lemma A.2: transfer of the disorder interaction term `(β/2) n⁻¹ E[mᵀ W m]`. -/
private theorem lemma_A_2_term1
    (R : PolyRecursion) (θ : (Fin R.K → ℝ) → ℝ) (A : Matrix (Fin R.K) (Fin R.K) ℝ)
    (hθ_cont : Continuous θ)
    (hθ_bd : ∀ x, |θ x| ≤ 1)
    (hSE : ∀ P : MvPolynomial (Fin R.K) ℝ,
      Tendsto (fun D : ℕ =>
        ∫ g, MvPolynomial.eval
            (R.eval (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩) P
          ∂(stdGaussian (Pairs (2 ^ D))))
        atTop (𝓝 (∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K)))))
    (β δ₄ : ℝ) (hδ₄ : 0 < δ₄) :
    ∃ D₁ : ℕ, ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      D₁ ≤ D → 1 ≤ n → G.IsRegularOfDegree D →
      |(n : ℝ)⁻¹ * ((β / 2) * ∫ g, (∑ i, ∑ j, disorderMatrix G D g i j *
            θ (R.eval G D g i) * θ (R.eval G D g j))
            ∂(stdGaussian (Pairs n))) -
        ((2 ^ D : ℕ) : ℝ)⁻¹ * ((β / 2) * ∫ g, (∑ i, ∑ j, disorderMatrix (hypercubeGraph D) D g i j *
            θ (R.eval (hypercubeGraph D) D g i) * θ (R.eval (hypercubeGraph D) D g j))
            ∂(stdGaussian (Pairs (2 ^ D))))| ≤ δ₄ := by
  set η₁ : ℝ := δ₄ / (100 * (|β| / 2 + 1)) with hη₁_def
  have hη₁_pos : 0 < η₁ := by positivity
  obtain ⟨F₁, hF₁_l2⟩ := exists_mvPoly_l2_close_gaussian A θ hθ_cont ⟨1, hθ_bd⟩
    (sq_pos_of_pos hη₁_pos)
  let eF₁ : HistTerm := HistTerm.ofMvPoly F₁ R.uTerm
  let eWF₁ : HistTerm := HistTerm.mulW eF₁
  obtain ⟨MWF₁, hMWF₁0, hMWF₁⟩ := lemma_A_1_moments eWF₁ 2
  set η₂ : ℝ := δ₄ / (10 * (|β| / 2 + 1) * (Real.sqrt (MWF₁ + 1) + 1)) with hη₂_def
  have hη₂_pos : 0 < η₂ := by positivity
  obtain ⟨F₂, hF₂_l2⟩ := exists_mvPoly_l2_close_gaussian A θ hθ_cont ⟨1, hθ_bd⟩
    (sq_pos_of_pos hη₂_pos)
  let eF₂ : HistTerm := HistTerm.ofMvPoly F₂ R.uTerm
  let eQ₁₂ : HistTerm := HistTerm.mul eF₁ (HistTerm.mulW eF₂)
  obtain ⟨D_sq1, hD_sq1⟩ := tendsto_expectation_sq_diff_uniform R A hSE θ hθ_cont hθ_bd F₁
    (η₁ ^ 2) (sq_pos_of_pos hη₁_pos)
  obtain ⟨D_sq2, hD_sq2⟩ := tendsto_expectation_sq_diff_uniform R A hSE θ hθ_cont hθ_bd F₂
    (η₂ ^ 2) (sq_pos_of_pos hη₂_pos)
  obtain ⟨CQ₁₂, hCQ₁₂0, hCQ₁₂⟩ := lemma_A_1_diff eQ₁₂
  obtain ⟨D_C, hD_C⟩ := exists_nat_gt (10 * (|β| / 2 + 1) * CQ₁₂ / δ₄)
  refine ⟨max (max (max D_sq1 D_sq2) D_C) 1, fun D n G _ hD hn hreg => ?_⟩
  have hD1 : 1 ≤ D := le_of_max_le_right hD
  have hD_C' : D_C ≤ D := le_trans (le_max_right _ _) (le_of_max_le_left hD)
  have hD_sq1' : D_sq1 ≤ D :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_of_max_le_left hD))
  have hD_sq2' : D_sq2 ≤ D :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_of_max_le_left hD))
  have happrox : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      1 ≤ m → H.IsRegularOfDegree D →
      |(m : ℝ)⁻¹ * ∫ g, (∑ i, ∑ j, disorderMatrix H D g i j *
            θ (R.eval H D g i) * θ (R.eval H D g j))
            ∂(stdGaussian (Pairs m)) -
        (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ g, eQ₁₂.eval H D g i ∂(stdGaussian (Pairs m))| ≤
        10 * Real.sqrt 2 * η₁ + Real.sqrt (MWF₁ + 1) * Real.sqrt 2 * η₂ := by
    intro m H _ hm hH
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hL2 := integral_opNormInfToTwo_sq_le hm hD1 H hH
    have hdiff1_sq : Integrable (fun g =>
          norm2n (fun i => θ (R.eval H D g i) - eF₁.eval H D g i) ^ 2)
          (stdGaussian (Pairs m)) ∧
        ∫ g, norm2n (fun i => θ (R.eval H D g i) - eF₁.eval H D g i) ^ 2
          ∂(stdGaussian (Pairs m)) ≤ 2 * η₁ ^ 2 := by
      have hi : ∀ i : Fin m,
          Integrable (fun g => (θ (R.eval H D g i) - eF₁.eval H D g i) ^ 2)
            (stdGaussian (Pairs m)) ∧
          ∫ g, (θ (R.eval H D g i) - eF₁.eval H D g i) ^ 2 ∂(stdGaussian (Pairs m)) ≤ 2 * η₁ ^ 2 := by
        intro i
        have hF2 := (lemma_A_1_moments eF₁ 2).choose_spec.2 D m H hD1 hH i
        have hcont : Continuous (fun g => (θ (R.eval H D g i) - eF₁.eval H D g i) ^ 2) := by
          have h1 : Continuous (fun g => eF₁.eval H D g i) := by
            have heq : (fun g => eF₁.eval H D g i) = fun g => MvPolynomial.eval (R.eval H D g i) F₁ :=
              funext fun g => HistTerm.eval_ofMvPoly H D g i F₁ R.uTerm
            rw [heq]; exact (continuous_mvPoly_eval F₁).comp (R.continuous_eval H D i)
          exact ((hθ_cont.comp (R.continuous_eval H D i)).sub h1).pow 2
        have hint : Integrable (fun g => (θ (R.eval H D g i) - eF₁.eval H D g i) ^ 2)
            (stdGaussian (Pairs m)) := by
          refine Integrable.mono' (((integrable_const (1 : ℝ)).add hF2.1).const_mul 2)
            hcont.aestronglyMeasurable (ae_of_all _ fun g => ?_)
          dsimp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have := hθ_bd (R.eval H D g i)
          nlinarith [sq_abs (θ (R.eval H D g i)), abs_nonneg (θ (R.eval H D g i)),
            sq_abs (eF₁.eval H D g i),
            sq_nonneg (θ (R.eval H D g i) + eF₁.eval H D g i)]
        refine ⟨hint, ?_⟩
        have hclose := hD_sq1 D m H hD_sq1' hm hH i
        have heq : ∀ g, eF₁.eval H D g i = MvPolynomial.eval (R.eval H D g i) F₁ :=
          fun g => HistTerm.eval_ofMvPoly H D g i F₁ R.uTerm
        simp_rw [heq]
        linarith [(abs_le.mp hclose).2, hF₁_l2]
      have heq : (fun g => norm2n (fun i => θ (R.eval H D g i) - eF₁.eval H D g i) ^ 2) =
          fun g => (m : ℝ)⁻¹ * ∑ i : Fin m, (θ (R.eval H D g i) - eF₁.eval H D g i) ^ 2 := by
        funext g; unfold norm2n; rw [Real.sq_sqrt (by positivity)]
      rw [heq]
      refine ⟨(integrable_finsetSum _ fun i _ => (hi i).1).const_mul _, ?_⟩
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (hi i).1]
      calc (m : ℝ)⁻¹ * ∑ i : Fin m, _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (2 * η₁ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hi i).2) (by positivity)
        _ = 2 * η₁ ^ 2 := by simp; field_simp
    have hdiff2_sq : Integrable (fun g =>
          norm2n (fun i => θ (R.eval H D g i) - eF₂.eval H D g i) ^ 2)
          (stdGaussian (Pairs m)) ∧
        ∫ g, norm2n (fun i => θ (R.eval H D g i) - eF₂.eval H D g i) ^ 2
          ∂(stdGaussian (Pairs m)) ≤ 2 * η₂ ^ 2 := by
      have hi : ∀ i : Fin m,
          Integrable (fun g => (θ (R.eval H D g i) - eF₂.eval H D g i) ^ 2)
            (stdGaussian (Pairs m)) ∧
          ∫ g, (θ (R.eval H D g i) - eF₂.eval H D g i) ^ 2 ∂(stdGaussian (Pairs m)) ≤ 2 * η₂ ^ 2 := by
        intro i
        have hF2 := (lemma_A_1_moments eF₂ 2).choose_spec.2 D m H hD1 hH i
        have hcont : Continuous (fun g => (θ (R.eval H D g i) - eF₂.eval H D g i) ^ 2) := by
          have h1 : Continuous (fun g => eF₂.eval H D g i) := by
            have heq : (fun g => eF₂.eval H D g i) = fun g => MvPolynomial.eval (R.eval H D g i) F₂ :=
              funext fun g => HistTerm.eval_ofMvPoly H D g i F₂ R.uTerm
            rw [heq]; exact (continuous_mvPoly_eval F₂).comp (R.continuous_eval H D i)
          exact ((hθ_cont.comp (R.continuous_eval H D i)).sub h1).pow 2
        have hint : Integrable (fun g => (θ (R.eval H D g i) - eF₂.eval H D g i) ^ 2)
            (stdGaussian (Pairs m)) := by
          refine Integrable.mono' (((integrable_const (1 : ℝ)).add hF2.1).const_mul 2)
            hcont.aestronglyMeasurable (ae_of_all _ fun g => ?_)
          dsimp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have := hθ_bd (R.eval H D g i)
          nlinarith [sq_abs (θ (R.eval H D g i)), abs_nonneg (θ (R.eval H D g i)),
            sq_abs (eF₂.eval H D g i),
            sq_nonneg (θ (R.eval H D g i) + eF₂.eval H D g i)]
        refine ⟨hint, ?_⟩
        have hclose := hD_sq2 D m H hD_sq2' hm hH i
        have heq : ∀ g, eF₂.eval H D g i = MvPolynomial.eval (R.eval H D g i) F₂ :=
          fun g => HistTerm.eval_ofMvPoly H D g i F₂ R.uTerm
        simp_rw [heq]
        linarith [(abs_le.mp hclose).2, hF₂_l2]
      have heq : (fun g => norm2n (fun i => θ (R.eval H D g i) - eF₂.eval H D g i) ^ 2) =
          fun g => (m : ℝ)⁻¹ * ∑ i : Fin m, (θ (R.eval H D g i) - eF₂.eval H D g i) ^ 2 := by
        funext g; unfold norm2n; rw [Real.sq_sqrt (by positivity)]
      rw [heq]
      refine ⟨(integrable_finsetSum _ fun i _ => (hi i).1).const_mul _, ?_⟩
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (hi i).1]
      calc (m : ℝ)⁻¹ * ∑ i : Fin m, _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (2 * η₂ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hi i).2) (by positivity)
        _ = 2 * η₂ ^ 2 := by simp; field_simp
    have hWF₁_sq : Integrable (fun g => norm2n (fun i => eWF₁.eval H D g i) ^ 2)
          (stdGaussian (Pairs m)) ∧
        ∫ g, norm2n (fun i => eWF₁.eval H D g i) ^ 2 ∂(stdGaussian (Pairs m)) ≤ MWF₁ + 1 := by
      have heq : (fun g => norm2n (fun i => eWF₁.eval H D g i) ^ 2) =
          fun g => (m : ℝ)⁻¹ * ∑ i : Fin m, (eWF₁.eval H D g i) ^ 2 := by
        funext g; unfold norm2n; rw [Real.sq_sqrt (by positivity)]
      rw [heq]
      have hi : ∀ i : Fin m, Integrable (fun g => (eWF₁.eval H D g i) ^ 2) (stdGaussian (Pairs m)) ∧
          ∫ g, (eWF₁.eval H D g i) ^ 2 ∂(stdGaussian (Pairs m)) ≤ MWF₁ := by
        intro i
        have h1 := hMWF₁ D m H hD1 hH i
        simpa [sq_abs] using h1
      refine ⟨(integrable_finsetSum _ fun i _ => (hi i).1).const_mul _, ?_⟩
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (hi i).1]
      calc (m : ℝ)⁻¹ * ∑ i : Fin m, _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, MWF₁ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hi i).2) (by positivity)
        _ = MWF₁ := by simp; field_simp
        _ ≤ MWF₁ + 1 := by linarith
    have hpt : ∀ g : Pairs m → ℝ,
        |(m : ℝ)⁻¹ * (∑ i, ∑ j, disorderMatrix H D g i j *
            θ (R.eval H D g i) * θ (R.eval H D g j)) -
          (m : ℝ)⁻¹ * ∑ i : Fin m, eQ₁₂.eval H D g i| ≤
          norm2n (fun i => θ (R.eval H D g i) - eF₁.eval H D g i) * opNormInfToTwo H D g +
          norm2n (fun i => eWF₁.eval H D g i) *
            norm2n (fun i => θ (R.eval H D g i) - eF₂.eval H D g i) := by
      intro g
      let mv : Fin m → ℝ := fun i => θ (R.eval H D g i)
      let f1 : Fin m → ℝ := fun i => eF₁.eval H D g i
      let f2 : Fin m → ℝ := fun i => eF₂.eval H D g i
      have hQ_eq : ∑ i : Fin m, eQ₁₂.eval H D g i =
          ∑ i, ∑ j, disorderMatrix H D g i j * f1 i * f2 j := by
        simp only [eQ₁₂, f1, f2, HistTerm.eval, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hWF1_eq : (fun j => eWF₁.eval H D g j) = (disorderMatrix H D g).mulVec f1 := by
        funext j; simp [eWF₁, f1, HistTerm.eval, Matrix.mulVec, dotProduct]
      have hdiff_eq : (∑ i, ∑ j, disorderMatrix H D g i j * mv i * mv j) -
          (∑ i, ∑ j, disorderMatrix H D g i j * f1 i * f2 j) =
          (∑ i, (mv i - f1 i) * (disorderMatrix H D g).mulVec mv i) +
          (∑ j, (disorderMatrix H D g).mulVec f1 j * (mv j - f2 j)) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        have hswap : ∑ j, ∑ i, disorderMatrix H D g j i * f1 i * (mv j - f2 j) =
            ∑ i, ∑ j, disorderMatrix H D g i j * f1 i * (mv j - f2 j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hs := congrFun (congrFun (disorderMatrix_isSymm H D g) j) i
          simp only [Matrix.transpose_apply] at hs
          rw [hs]
        rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hQ_eq, ← mul_sub, hdiff_eq, mul_add, hWF1_eq]
      calc |(m : ℝ)⁻¹ * ∑ i, (mv i - f1 i) * (disorderMatrix H D g).mulVec mv i +
            (m : ℝ)⁻¹ * ∑ j, (disorderMatrix H D g).mulVec f1 j * (mv j - f2 j)|
          ≤ |(m : ℝ)⁻¹ * ∑ i, (mv i - f1 i) * (disorderMatrix H D g).mulVec mv i| +
            |(m : ℝ)⁻¹ * ∑ j, (disorderMatrix H D g).mulVec f1 j * (mv j - f2 j)| := abs_add_le _ _
        _ ≤ (m : ℝ)⁻¹ * ∑ i, |(mv i - f1 i) * (disorderMatrix H D g).mulVec mv i| +
            (m : ℝ)⁻¹ * ∑ j, |(disorderMatrix H D g).mulVec f1 j * (mv j - f2 j)| := by
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hmpos)]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
              (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
        _ ≤ norm2n (fun i => mv i - f1 i) * norm2n ((disorderMatrix H D g).mulVec mv) +
            norm2n ((disorderMatrix H D g).mulVec f1) * norm2n (fun j => mv j - f2 j) :=
            add_le_add (norm1n_mul_le_norm2n _ _) (norm1n_mul_le_norm2n _ _)
        _ ≤ norm2n (fun i => mv i - f1 i) * opNormInfToTwo H D g +
            norm2n ((disorderMatrix H D g).mulVec f1) * norm2n (fun j => mv j - f2 j) :=
            add_le_add (mul_le_mul_of_nonneg_left
              (norm2n_disorder_mulVec_le_opNormInfToTwo hm H D g (fun j => hθ_bd _))
              (norm2n_nonneg _)) (le_refl _)
    have hint_mWm : Integrable (fun g => (m : ℝ)⁻¹ * ∑ i, ∑ j, disorderMatrix H D g i j *
          θ (R.eval H D g i) * θ (R.eval H D g j)) (stdGaussian (Pairs m)) := by
      have hcontM : Continuous (fun g => (m : ℝ)⁻¹ * ∑ i, ∑ j, disorderMatrix H D g i j *
          θ (R.eval H D g i) * θ (R.eval H D g j)) := by
        refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
        refine Continuous.mul (Continuous.mul ?_ (hθ_cont.comp (R.continuous_eval H D i)))
          (hθ_cont.comp (R.continuous_eval H D j))
        unfold disorderMatrix; split_ifs
        · exact (continuous_apply _).div_const _
        · exact (continuous_apply _).div_const _
        · exact continuous_const
        · exact continuous_const
      refine Integrable.mono' ((integrable_const (1 : ℝ)).add hL2.1)
        hcontM.aestronglyMeasurable (ae_of_all _ fun g => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hmpos)]
      let mv : Fin m → ℝ := fun i => θ (R.eval H D g i)
      have hbd1 : (m : ℝ)⁻¹ * |∑ i, ∑ j, disorderMatrix H D g i j * mv i * mv j| ≤
          opNormInfToTwo H D g := by
        have heq : ∑ i, ∑ j, disorderMatrix H D g i j * mv i * mv j =
            ∑ i, mv i * (disorderMatrix H D g).mulVec mv i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        calc (m : ℝ)⁻¹ * |∑ i, mv i * (disorderMatrix H D g).mulVec mv i|
            ≤ (m : ℝ)⁻¹ * ∑ i, |mv i * (disorderMatrix H D g).mulVec mv i| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ norm2n mv * norm2n ((disorderMatrix H D g).mulVec mv) := norm1n_mul_le_norm2n _ _
          _ ≤ 1 * opNormInfToTwo H D g := by
              refine mul_le_mul ?_ (norm2n_disorder_mulVec_le_opNormInfToTwo hm H D g
                (fun j => hθ_bd _)) (norm2n_nonneg _) zero_le_one
              unfold norm2n
              have h1 : (m : ℝ)⁻¹ * ∑ i : Fin m, mv i ^ 2 ≤ 1 := by
                calc _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (1 : ℝ) := by
                      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
                      have := hθ_bd (R.eval H D g i); nlinarith [sq_abs (mv i), abs_nonneg (mv i)]
                  _ = 1 := by simp; field_simp
              exact (Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one
          _ = opNormInfToTwo H D g := one_mul _
      have hL0 := opNormInfToTwo_nonneg H D g
      nlinarith [sq_nonneg (opNormInfToTwo H D g - 1)]
    have hint_Q : Integrable (fun g => (m : ℝ)⁻¹ * ∑ i : Fin m, eQ₁₂.eval H D g i)
        (stdGaussian (Pairs m)) :=
      (integrable_finsetSum _ fun i _ => eQ₁₂.integrable hD1 H i).const_mul _
    have hint_p1 : Integrable (fun g =>
        norm2n (fun i => θ (R.eval H D g i) - eF₁.eval H D g i) * opNormInfToTwo H D g)
        (stdGaussian (Pairs m)) := by
      have hcont1 : Continuous (fun g =>
          norm2n (fun i => θ (R.eval H D g i) - eF₁.eval H D g i) * opNormInfToTwo H D g) := by
        have h1 : ∀ i, Continuous (fun g => eF₁.eval H D g i) := fun i => by
          have heq : (fun g => eF₁.eval H D g i) = fun g => MvPolynomial.eval (R.eval H D g i) F₁ :=
            funext fun g => HistTerm.eval_ofMvPoly H D g i F₁ R.uTerm
          rw [heq]; exact (continuous_mvPoly_eval F₁).comp (R.continuous_eval H D i)
        unfold norm2n
        exact (Continuous.sqrt (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          ((hθ_cont.comp (R.continuous_eval H D i)).sub (h1 i)).pow 2))).mul
          (opNormInfToTwo_continuous H D)
      refine Integrable.mono' (hdiff1_sq.1.add hL2.1) hcont1.aestronglyMeasurable
        (ae_of_all _ fun g => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (norm2n_nonneg _) (opNormInfToTwo_nonneg _ _ _))]
      nlinarith [sq_nonneg (norm2n (fun i => θ (R.eval H D g i) - eF₁.eval H D g i) -
        opNormInfToTwo H D g)]
    have hint_p2 : Integrable (fun g =>
        norm2n (fun i => eWF₁.eval H D g i) *
          norm2n (fun i => θ (R.eval H D g i) - eF₂.eval H D g i))
        (stdGaussian (Pairs m)) := by
      have hcont2 : Continuous (fun g =>
          norm2n (fun i => eWF₁.eval H D g i) *
            norm2n (fun i => θ (R.eval H D g i) - eF₂.eval H D g i)) := by
        have h1 : ∀ i, Continuous (fun g => eF₂.eval H D g i) := fun i => by
          have heq : (fun g => eF₂.eval H D g i) = fun g => MvPolynomial.eval (R.eval H D g i) F₂ :=
            funext fun g => HistTerm.eval_ofMvPoly H D g i F₂ R.uTerm
          rw [heq]; exact (continuous_mvPoly_eval F₂).comp (R.continuous_eval H D i)
        have hW : ∀ i, Continuous (fun g => eWF₁.eval H D g i) := fun i => by
          refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ ?_
          · unfold disorderMatrix; split_ifs
            · exact (continuous_apply _).div_const _
            · exact (continuous_apply _).div_const _
            · exact continuous_const
            · exact continuous_const
          · have heq : (fun g => eF₁.eval H D g j) = fun g => MvPolynomial.eval (R.eval H D g j) F₁ :=
              funext fun g => HistTerm.eval_ofMvPoly H D g j F₁ R.uTerm
            rw [heq]; exact (continuous_mvPoly_eval F₁).comp (R.continuous_eval H D j)
        unfold norm2n
        exact (Continuous.sqrt (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (hW i).pow 2))).mul (Continuous.sqrt (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          ((hθ_cont.comp (R.continuous_eval H D i)).sub (h1 i)).pow 2)))
      refine Integrable.mono' (hWF₁_sq.1.add hdiff2_sq.1) hcont2.aestronglyMeasurable
        (ae_of_all _ fun g => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (norm2n_nonneg _) (norm2n_nonneg _))]
      nlinarith [sq_nonneg (norm2n (fun i => eWF₁.eval H D g i) -
        norm2n (fun i => θ (R.eval H D g i) - eF₂.eval H D g i))]
    have hrew : (m : ℝ)⁻¹ * ∫ g, (∑ i, ∑ j, disorderMatrix H D g i j *
          θ (R.eval H D g i) * θ (R.eval H D g j)) ∂(stdGaussian (Pairs m)) -
        (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ g, eQ₁₂.eval H D g i ∂(stdGaussian (Pairs m)) =
        ∫ g, ((m : ℝ)⁻¹ * (∑ i, ∑ j, disorderMatrix H D g i j *
            θ (R.eval H D g i) * θ (R.eval H D g j)) -
          (m : ℝ)⁻¹ * ∑ i : Fin m, eQ₁₂.eval H D g i) ∂(stdGaussian (Pairs m)) := by
      rw [integral_sub hint_mWm hint_Q, integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun i _ => eQ₁₂.integrable hD1 H i]
    rw [hrew]
    have hcs1 := integral_mul_le_sqrt_mul_sqrt (fun _ => norm2n_nonneg _)
      (fun g => opNormInfToTwo_nonneg H D g) hdiff1_sq.1 hL2.1 hint_p1
    have hcs2 := integral_mul_le_sqrt_mul_sqrt (fun _ => norm2n_nonneg _)
      (fun _ => norm2n_nonneg _) hWF₁_sq.1 hdiff2_sq.1 hint_p2
    have h1a : Real.sqrt (∫ g, norm2n (fun i => θ (R.eval H D g i) - eF₁.eval H D g i) ^ 2
          ∂(stdGaussian (Pairs m))) ≤ Real.sqrt 2 * η₁ := by
      calc _ ≤ Real.sqrt (2 * η₁ ^ 2) := Real.sqrt_le_sqrt hdiff1_sq.2
        _ = Real.sqrt 2 * η₁ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hη₁_pos.le]
    have h1b : Real.sqrt (∫ g, opNormInfToTwo H D g ^ 2 ∂(stdGaussian (Pairs m))) ≤ 10 := by
      calc _ ≤ Real.sqrt 100 := Real.sqrt_le_sqrt hL2.2
        _ = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2a : Real.sqrt (∫ g, norm2n (fun i => eWF₁.eval H D g i) ^ 2
          ∂(stdGaussian (Pairs m))) ≤ Real.sqrt (MWF₁ + 1) :=
      Real.sqrt_le_sqrt hWF₁_sq.2
    have h2b : Real.sqrt (∫ g, norm2n (fun i => θ (R.eval H D g i) - eF₂.eval H D g i) ^ 2
          ∂(stdGaussian (Pairs m))) ≤ Real.sqrt 2 * η₂ := by
      calc _ ≤ Real.sqrt (2 * η₂ ^ 2) := Real.sqrt_le_sqrt hdiff2_sq.2
        _ = Real.sqrt 2 * η₂ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hη₂_pos.le]
    calc |∫ g, _ ∂(stdGaussian (Pairs m))|
        ≤ ∫ g, |(m : ℝ)⁻¹ * (∑ i, ∑ j, disorderMatrix H D g i j *
            θ (R.eval H D g i) * θ (R.eval H D g j)) -
          (m : ℝ)⁻¹ * ∑ i : Fin m, eQ₁₂.eval H D g i| ∂(stdGaussian (Pairs m)) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ g, (norm2n (fun i => θ (R.eval H D g i) - eF₁.eval H D g i) * opNormInfToTwo H D g +
            norm2n (fun i => eWF₁.eval H D g i) *
              norm2n (fun i => θ (R.eval H D g i) - eF₂.eval H D g i))
            ∂(stdGaussian (Pairs m)) :=
          integral_mono (hint_mWm.sub hint_Q).abs (hint_p1.add hint_p2) hpt
      _ = (∫ g, norm2n (fun i => θ (R.eval H D g i) - eF₁.eval H D g i) * opNormInfToTwo H D g
            ∂(stdGaussian (Pairs m))) +
          (∫ g, norm2n (fun i => eWF₁.eval H D g i) *
            norm2n (fun i => θ (R.eval H D g i) - eF₂.eval H D g i)
            ∂(stdGaussian (Pairs m))) := integral_add hint_p1 hint_p2
      _ ≤ (Real.sqrt 2 * η₁) * 10 + Real.sqrt (MWF₁ + 1) * (Real.sqrt 2 * η₂) :=
          add_le_add
            (hcs1.trans (mul_le_mul h1a h1b (Real.sqrt_nonneg _) (by positivity)))
            (hcs2.trans (mul_le_mul h2a h2b (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      _ = 10 * Real.sqrt 2 * η₁ + Real.sqrt (MWF₁ + 1) * Real.sqrt 2 * η₂ := by ring
  have hG := happrox n G hn hreg
  have hQ := happrox (2 ^ D) (hypercubeGraph D) Nat.one_le_two_pow
    (hypercubeGraph_isRegularOfDegree D)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hmid : |(n : ℝ)⁻¹ * ∑ i : Fin n, ∫ g, eQ₁₂.eval G D g i ∂(stdGaussian (Pairs n)) -
      ((2 ^ D : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ D),
        ∫ g, eQ₁₂.eval (hypercubeGraph D) D g i ∂(stdGaussian (Pairs (2 ^ D)))| ≤
      2 * CQ₁₂ / (D : ℝ) := by
    set val0 := ∫ g, eQ₁₂.eval (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩
      ∂(stdGaussian (Pairs (2 ^ D)))
    have havg_bd : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
        1 ≤ m → H.IsRegularOfDegree D →
        |(m : ℝ)⁻¹ * ∑ i : Fin m, ∫ g, eQ₁₂.eval H D g i ∂(stdGaussian (Pairs m)) - val0| ≤
          CQ₁₂ / (D : ℝ) := by
      intro m H _ hm hH
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      have hrew : (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ g, eQ₁₂.eval H D g i ∂(stdGaussian (Pairs m)) - val0 =
          (m : ℝ)⁻¹ * ∑ i : Fin m, (∫ g, eQ₁₂.eval H D g i ∂(stdGaussian (Pairs m)) - val0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; field_simp
      rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hmpos)]
      calc (m : ℝ)⁻¹ * |∑ i : Fin m, _|
          ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, |∫ g, eQ₁₂.eval H D g i ∂(stdGaussian (Pairs m)) - val0| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (CQ₁₂ / (D : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hCQ₁₂ D m H hD1 hH i).2)
              (by positivity)
        _ = CQ₁₂ / (D : ℝ) := by simp; field_simp
    have h1 := havg_bd n G hn hreg
    have h2 := havg_bd (2 ^ D) (hypercubeGraph D) Nat.one_le_two_pow
      (hypercubeGraph_isRegularOfDegree D)
    calc _ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, ∫ g, eQ₁₂.eval G D g i ∂(stdGaussian (Pairs n)) - val0| +
          |val0 - ((2 ^ D : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ D),
            ∫ g, eQ₁₂.eval (hypercubeGraph D) D g i ∂(stdGaussian (Pairs (2 ^ D)))| :=
          abs_sub_le _ _ _
      _ ≤ CQ₁₂ / (D : ℝ) + CQ₁₂ / (D : ℝ) := by rw [abs_sub_comm val0]; exact add_le_add h1 h2
      _ = 2 * CQ₁₂ / (D : ℝ) := by ring
  have hβ_eq : (n : ℝ)⁻¹ * ((β / 2) * ∫ g, (∑ i, ∑ j, disorderMatrix G D g i j *
          θ (R.eval G D g i) * θ (R.eval G D g j)) ∂(stdGaussian (Pairs n))) -
      ((2 ^ D : ℕ) : ℝ)⁻¹ * ((β / 2) * ∫ g, (∑ i, ∑ j, disorderMatrix (hypercubeGraph D) D g i j *
          θ (R.eval (hypercubeGraph D) D g i) * θ (R.eval (hypercubeGraph D) D g j))
          ∂(stdGaussian (Pairs (2 ^ D)))) =
      (β / 2) * ((n : ℝ)⁻¹ * ∫ g, (∑ i, ∑ j, disorderMatrix G D g i j *
          θ (R.eval G D g i) * θ (R.eval G D g j)) ∂(stdGaussian (Pairs n)) -
        ((2 ^ D : ℕ) : ℝ)⁻¹ * ∫ g, (∑ i, ∑ j, disorderMatrix (hypercubeGraph D) D g i j *
          θ (R.eval (hypercubeGraph D) D g i) * θ (R.eval (hypercubeGraph D) D g j))
          ∂(stdGaussian (Pairs (2 ^ D)))) := by ring
  rw [hβ_eq, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
    have : Real.sqrt 2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  set AG := (n : ℝ)⁻¹ * ∫ g, (∑ i, ∑ j, disorderMatrix G D g i j *
      θ (R.eval G D g i) * θ (R.eval G D g j)) ∂(stdGaussian (Pairs n))
  set AQ := ((2 ^ D : ℕ) : ℝ)⁻¹ * ∫ g, (∑ i, ∑ j, disorderMatrix (hypercubeGraph D) D g i j *
      θ (R.eval (hypercubeGraph D) D g i) * θ (R.eval (hypercubeGraph D) D g j))
      ∂(stdGaussian (Pairs (2 ^ D)))
  set BG := (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ g, eQ₁₂.eval G D g i ∂(stdGaussian (Pairs n))
  set BQ := ((2 ^ D : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ D),
      ∫ g, eQ₁₂.eval (hypercubeGraph D) D g i ∂(stdGaussian (Pairs (2 ^ D)))
  have htri : |AG - AQ| ≤
      20 * Real.sqrt 2 * η₁ + 2 * Real.sqrt (MWF₁ + 1) * Real.sqrt 2 * η₂ + 2 * CQ₁₂ / (D : ℝ) := by
    calc |AG - AQ| ≤ |AG - BG| + |BG - AQ| := abs_sub_le AG BG AQ
      _ ≤ |AG - BG| + (|BG - BQ| + |BQ - AQ|) := add_le_add (le_refl _) (abs_sub_le BG BQ AQ)
      _ = |AG - BG| + |BG - BQ| + |AQ - BQ| := by rw [abs_sub_comm BQ AQ]; ring
      _ ≤ (10 * Real.sqrt 2 * η₁ + Real.sqrt (MWF₁ + 1) * Real.sqrt 2 * η₂) +
            2 * CQ₁₂ / (D : ℝ) +
            (10 * Real.sqrt 2 * η₁ + Real.sqrt (MWF₁ + 1) * Real.sqrt 2 * η₂) := by linarith
      _ = 20 * Real.sqrt 2 * η₁ + 2 * Real.sqrt (MWF₁ + 1) * Real.sqrt 2 * η₂ +
            2 * CQ₁₂ / (D : ℝ) := by ring
  have hp1 : (|β| / 2) * (20 * Real.sqrt 2 * η₁) ≤ δ₄ / 3 := by
    have h1 : (|β| / 2) * (20 * Real.sqrt 2 * η₁) ≤ (|β| / 2 + 1) * (30 * η₁) := by
      refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith : 20 * Real.sqrt 2 ≤ 30) hη₁_pos.le
    have h2 : (|β| / 2 + 1) * (30 * η₁) = 3 * δ₄ / 10 := by
      simp only [hη₁_def]; field_simp; ring
    linarith
  have hp2 : (|β| / 2) * (2 * Real.sqrt (MWF₁ + 1) * Real.sqrt 2 * η₂) ≤ δ₄ / 3 := by
    have h1 : (|β| / 2) * (2 * Real.sqrt (MWF₁ + 1) * Real.sqrt 2 * η₂) ≤
        (|β| / 2 + 1) * (3 * (Real.sqrt (MWF₁ + 1) + 1) * η₂) := by
      have hs0 : 0 ≤ Real.sqrt (MWF₁ + 1) := Real.sqrt_nonneg _
      refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
      have h2m : 2 * Real.sqrt (MWF₁ + 1) * Real.sqrt 2 ≤ 3 * (Real.sqrt (MWF₁ + 1) + 1) := by
        calc 2 * Real.sqrt (MWF₁ + 1) * Real.sqrt 2
            = Real.sqrt (MWF₁ + 1) * (2 * Real.sqrt 2) := by ring
          _ ≤ Real.sqrt (MWF₁ + 1) * 3 := mul_le_mul_of_nonneg_left (by linarith) hs0
          _ ≤ 3 * (Real.sqrt (MWF₁ + 1) + 1) := by linarith
      exact mul_le_mul_of_nonneg_right h2m hη₂_pos.le
    have h2 : (|β| / 2 + 1) * (3 * (Real.sqrt (MWF₁ + 1) + 1) * η₂) = 3 * δ₄ / 10 := by
      simp only [hη₂_def]
      have hne1 : |β| / 2 + 1 ≠ 0 := by linarith [abs_nonneg β]
      have hne2 : Real.sqrt (MWF₁ + 1) + 1 ≠ 0 := by linarith [Real.sqrt_nonneg (MWF₁ + 1)]
      field_simp [hne1, hne2]
    linarith
  have hp3 : (|β| / 2) * (2 * CQ₁₂ / (D : ℝ)) ≤ δ₄ / 3 := by
    have hDC_lt : (10 * (|β| / 2 + 1) * CQ₁₂ / δ₄) < (D : ℝ) :=
      lt_of_lt_of_le hD_C (by exact_mod_cast hD_C')
    have h1 : 10 * (|β| / 2 + 1) * CQ₁₂ < (D : ℝ) * δ₄ := (div_lt_iff₀ hδ₄).mp hDC_lt
    have h2 : (|β| / 2) * (2 * CQ₁₂) ≤ (1 / 5) * (10 * (|β| / 2 + 1) * CQ₁₂) := by
      linarith [mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hCQ₁₂0]
    rw [show (|β| / 2) * (2 * CQ₁₂ / (D : ℝ)) = ((|β| / 2) * (2 * CQ₁₂)) / (D : ℝ) by ring,
      div_le_iff₀ hDpos]
    linarith [mul_nonneg hDpos.le hδ₄.le]
  calc (|β| / 2) * |AG - AQ|
      ≤ (|β| / 2) * (20 * Real.sqrt 2 * η₁ + 2 * Real.sqrt (MWF₁ + 1) * Real.sqrt 2 * η₂ +
          2 * CQ₁₂ / (D : ℝ)) := mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (|β| / 2) * (20 * Real.sqrt 2 * η₁) +
        (|β| / 2) * (2 * Real.sqrt (MWF₁ + 1) * Real.sqrt 2 * η₂) +
        (|β| / 2) * (2 * CQ₁₂ / (D : ℝ)) := by ring
    _ ≤ δ₄ / 3 + δ₄ / 3 + δ₄ / 3 := by linarith
    _ = δ₄ := by ring

/-- Lemma A.2 (`lem:tap`): comparing the expected TAP free energy per vertex on any simple
`D`-regular graph `G` to its `D`-dimensional hypercube counterpart, uniformly in `G` and `n`. -/
theorem lemma_A_2_diff
    (R : PolyRecursion) (θ : (Fin R.K → ℝ) → ℝ) (A : Matrix (Fin R.K) (Fin R.K) ℝ)
    (hθ_cont : Continuous θ) (hθ_range : ∀ x, θ x ∈ Set.Ioo (-1 : ℝ) 1)
    (hSE : ∀ P : MvPolynomial (Fin R.K) ℝ,
      Tendsto (fun D : ℕ =>
        ∫ g, MvPolynomial.eval
            (R.eval (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩) P
          ∂(stdGaussian (Pairs (2 ^ D))))
        atTop (𝓝 (∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K)))))
    (β h : ℝ) :
    ∀ δ : ℝ, 0 < δ → ∃ D₀ : ℕ,
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        D₀ ≤ D → 1 ≤ n → G.IsRegularOfDegree D →
        |(n : ℝ)⁻¹ * ∫ g, tapEnergy G D β h g (fun i => θ (R.eval G D g i))
            ∂(stdGaussian (Pairs n)) -
          ((2 ^ D : ℕ) : ℝ)⁻¹ * ∫ g, tapEnergy (hypercubeGraph D) D β h g
            (fun i => θ (R.eval (hypercubeGraph D) D g i))
            ∂(stdGaussian (Pairs (2 ^ D)))| ≤ δ := by
  intro δ hδ
  have hθ_bd : ∀ x, |θ x| ≤ 1 := fun x => abs_le.mpr ⟨(hθ_range x).1.le, (hθ_range x).2.le⟩
  have hκ_bd : ∀ x, |1 - θ x ^ 2| ≤ 1 := fun x => by
    have h1 := hθ_bd x
    have hsq : θ x ^ 2 ≤ 1 := by nlinarith [sq_abs (θ x), abs_nonneg (θ x)]
    rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (θ x)]
  -- Split `δ` equally among the 4 terms of `tapEnergy`: `δ/4` each
  set δ₄ : ℝ := δ / 4 with hδ₄_def
  have hδ₄ : 0 < δ₄ := by positivity
  -- Term 2: `h * n⁻¹ ∑ m_i`
  have hterm2 : ∃ D₂ : ℕ, ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      D₂ ≤ D → 1 ≤ n → G.IsRegularOfDegree D →
      |(n : ℝ)⁻¹ * (h * ∑ i : Fin n, ∫ g, θ (R.eval G D g i) ∂(stdGaussian (Pairs n))) -
        h * ∫ z, θ (A.mulVec z) ∂(stdGaussian (Fin R.K))| ≤ δ₄ / 2 := by
    obtain ⟨D₂, hD₂⟩ := tendsto_expectation_boundedContinuous_uniform R A hSE θ hθ_cont
      ⟨1, hθ_bd⟩ (δ₄ / (2 * (|h| + 1))) (by positivity)
    refine ⟨D₂, fun D n G _ hD hn hreg => ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have havg : (n : ℝ)⁻¹ * (h * ∑ i : Fin n, ∫ g, θ (R.eval G D g i) ∂(stdGaussian (Pairs n))) -
        h * ∫ z, θ (A.mulVec z) ∂(stdGaussian (Fin R.K)) =
        h * ((n : ℝ)⁻¹ * ∑ i : Fin n, (∫ g, θ (R.eval G D g i) ∂(stdGaussian (Pairs n)) -
          ∫ z, θ (A.mulVec z) ∂(stdGaussian (Fin R.K)))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    rw [havg, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
    have hsum : |∑ i : Fin n, (∫ g, θ (R.eval G D g i) ∂(stdGaussian (Pairs n)) -
          ∫ z, θ (A.mulVec z) ∂(stdGaussian (Fin R.K)))| ≤
        (n : ℝ) * (δ₄ / (2 * (|h| + 1))) := by
      calc _ ≤ ∑ i : Fin n, |∫ g, θ (R.eval G D g i) ∂(stdGaussian (Pairs n)) -
              ∫ z, θ (A.mulVec z) ∂(stdGaussian (Fin R.K))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (δ₄ / (2 * (|h| + 1))) :=
            Finset.sum_le_sum fun i _ => hD₂ D n G hD hn hreg i
        _ = (n : ℝ) * (δ₄ / (2 * (|h| + 1))) := by simp
    calc |h| * ((n : ℝ)⁻¹ * |∑ i : Fin n, _|)
        ≤ |h| * ((n : ℝ)⁻¹ * ((n : ℝ) * (δ₄ / (2 * (|h| + 1))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (abs_nonneg _)
      _ = |h| / (|h| + 1) * (δ₄ / 2) := by field_simp
      _ ≤ 1 * (δ₄ / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by linarith [abs_nonneg h])]; linarith
      _ = δ₄ / 2 := one_mul _
  -- Term 3: `n⁻¹ ∑ binEnt (m_i)`
  have hterm3 : ∃ D₃ : ℕ, ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      D₃ ≤ D → 1 ≤ n → G.IsRegularOfDegree D →
      |(n : ℝ)⁻¹ * (∑ i : Fin n, ∫ g, binEnt (θ (R.eval G D g i)) ∂(stdGaussian (Pairs n))) -
        ∫ z, binEnt (θ (A.mulVec z)) ∂(stdGaussian (Fin R.K))| ≤ δ₄ / 2 := by
    have hbe_cont : Continuous (fun x => binEnt (θ x)) :=
      continuousOn_binEnt.comp_continuous hθ_cont fun x => ⟨(hθ_range x).1.le, (hθ_range x).2.le⟩
    have hbe_bd : ∃ B, ∀ x, |binEnt (θ x)| ≤ B :=
      ⟨Real.log 2, fun x => abs_binEnt_le_log_two ⟨(hθ_range x).1.le, (hθ_range x).2.le⟩⟩
    obtain ⟨D₃, hD₃⟩ := tendsto_expectation_boundedContinuous_uniform R A hSE
      (fun x => binEnt (θ x)) hbe_cont hbe_bd (δ₄ / 2) (half_pos hδ₄)
    refine ⟨D₃, fun D n G _ hD hn hreg => ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have havg : (n : ℝ)⁻¹ * (∑ i : Fin n, ∫ g, binEnt (θ (R.eval G D g i)) ∂(stdGaussian (Pairs n))) -
        ∫ z, binEnt (θ (A.mulVec z)) ∂(stdGaussian (Fin R.K)) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (∫ g, binEnt (θ (R.eval G D g i)) ∂(stdGaussian (Pairs n)) -
          ∫ z, binEnt (θ (A.mulVec z)) ∂(stdGaussian (Fin R.K))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    rw [havg, abs_mul, abs_of_pos (inv_pos.mpr hnpos)]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, _|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |∫ g, binEnt (θ (R.eval G D g i)) ∂(stdGaussian (Pairs n)) -
            ∫ z, binEnt (θ (A.mulVec z)) ∂(stdGaussian (Fin R.K))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (δ₄ / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hD₃ D n G hD hn hreg i)
            (by positivity)
      _ = δ₄ / 2 := by simp; field_simp
  -- Term 4: `(β² / 4) * n⁻¹ E[κ^T B κ]`
  have hterm4 := lemma_A_2_term4 R θ A hθ_cont hκ_bd hSE β δ₄ hδ₄
  have hterm1 := lemma_A_2_term1 R θ A hθ_cont hθ_bd hSE β δ₄ hδ₄
  -- Combine all 4 terms by splitting `∫ tapEnergy` into its 4 summands!
  obtain ⟨D₁, hD₁⟩ := hterm1
  obtain ⟨D₂, hD₂⟩ := hterm2
  obtain ⟨D₃, hD₃⟩ := hterm3
  obtain ⟨D₄, hD₄⟩ := hterm4
  refine ⟨max (max (max D₁ D₂) (max D₃ D₄)) 1, fun D n G _ hD hn hreg => ?_⟩
  have hD1 : 1 ≤ D := le_of_max_le_right hD
  have hDD₁ : D₁ ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_of_max_le_left hD))
  have hDD₂ : D₂ ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_of_max_le_left hD))
  have hDD₃ : D₃ ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_of_max_le_left hD))
  have hDD₄ : D₄ ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_of_max_le_left hD))
  -- Split `∫ tapEnergy` on any simple `D`-regular graph `H`
  have hsplit_tap : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      1 ≤ m → H.IsRegularOfDegree D →
      (m : ℝ)⁻¹ * ∫ g, tapEnergy H D β h g (fun i => θ (R.eval H D g i))
        ∂(stdGaussian (Pairs m)) =
      (m : ℝ)⁻¹ * ((β / 2) * ∫ g, (∑ i, ∑ j, disorderMatrix H D g i j *
          θ (R.eval H D g i) * θ (R.eval H D g j)) ∂(stdGaussian (Pairs m))) +
      (m : ℝ)⁻¹ * (h * ∑ i : Fin m, ∫ g, θ (R.eval H D g i) ∂(stdGaussian (Pairs m))) +
      (m : ℝ)⁻¹ * (∑ i : Fin m, ∫ g, binEnt (θ (R.eval H D g i)) ∂(stdGaussian (Pairs m))) +
      (m : ℝ)⁻¹ * ((β ^ 2 / 4) * ∫ g, (∑ i, ∑ j, walkMatrix H D i j *
          (1 - θ (R.eval H D g i) ^ 2) * (1 - θ (R.eval H D g j) ^ 2))
          ∂(stdGaussian (Pairs m))) := by
    intro m H _ hm hH
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hBsymm := PressureTransfer_walk_isStochSymm H hH hD1
    have hL2 := integral_opNormInfToTwo_sq_le hm hD1 H hH
    have hi1 : Integrable (fun g => (β / 2) * ∑ i, ∑ j, disorderMatrix H D g i j *
          θ (R.eval H D g i) * θ (R.eval H D g j)) (stdGaussian (Pairs m)) := by
      have hcont : Continuous (fun g => ∑ i, ∑ j, disorderMatrix H D g i j *
          θ (R.eval H D g i) * θ (R.eval H D g j)) := by
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
        refine Continuous.mul (Continuous.mul ?_ (hθ_cont.comp (R.continuous_eval H D i)))
          (hθ_cont.comp (R.continuous_eval H D j))
        unfold disorderMatrix; split_ifs
        · exact (continuous_apply _).div_const _
        · exact (continuous_apply _).div_const _
        · exact continuous_const
        · exact continuous_const
      refine (Integrable.mono' (((integrable_const (1 : ℝ)).add hL2.1).const_mul (m : ℝ))
        hcont.aestronglyMeasurable (ae_of_all _ fun g => ?_)).const_mul _
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs]
      let mv : Fin m → ℝ := fun i => θ (R.eval H D g i)
      have heq : ∑ i, ∑ j, disorderMatrix H D g i j * mv i * mv j =
          ∑ i, mv i * (disorderMatrix H D g).mulVec mv i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hbd1 : (m : ℝ)⁻¹ * |∑ i, ∑ j, disorderMatrix H D g i j * mv i * mv j| ≤
          opNormInfToTwo H D g := by
        rw [heq]
        calc _ ≤ (m : ℝ)⁻¹ * ∑ i, |mv i * (disorderMatrix H D g).mulVec mv i| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ norm2n mv * norm2n ((disorderMatrix H D g).mulVec mv) := norm1n_mul_le_norm2n _ _
          _ ≤ 1 * opNormInfToTwo H D g := by
              refine mul_le_mul ?_ (norm2n_disorder_mulVec_le_opNormInfToTwo hm H D g
                (fun j => hθ_bd _)) (norm2n_nonneg _) zero_le_one
              unfold norm2n
              have h1 : (m : ℝ)⁻¹ * ∑ i : Fin m, mv i ^ 2 ≤ 1 := by
                calc _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (1 : ℝ) := by
                      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
                      have := hθ_bd (R.eval H D g i); nlinarith [sq_abs (mv i), abs_nonneg (mv i)]
                  _ = 1 := by simp; field_simp
              exact (Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one
          _ = opNormInfToTwo H D g := one_mul _
      have hbd2 : |∑ i, ∑ j, disorderMatrix H D g i j * mv i * mv j| ≤
          (m : ℝ) * opNormInfToTwo H D g := by
        have := mul_le_mul_of_nonneg_left hbd1 hmpos.le
        field_simp [hmpos.ne'] at this; linarith
      have hL0 := opNormInfToTwo_nonneg H D g
      nlinarith [sq_nonneg (opNormInfToTwo H D g - 1)]
    have hi2_i : ∀ i : Fin m, Integrable (fun g => θ (R.eval H D g i)) (stdGaussian (Pairs m)) :=
      fun i => Integrable.of_bound (hθ_cont.comp (R.continuous_eval H D i)).aestronglyMeasurable 1
        (ae_of_all _ fun g => by rw [Real.norm_eq_abs]; exact hθ_bd _)
    have hi2 : Integrable (fun g => h * ∑ i : Fin m, θ (R.eval H D g i)) (stdGaussian (Pairs m)) :=
      (integrable_finsetSum _ fun i _ => hi2_i i).const_mul h
    have hi3_i : ∀ i : Fin m, Integrable (fun g => binEnt (θ (R.eval H D g i)))
        (stdGaussian (Pairs m)) := fun i => by
      have hbe_cont : Continuous (fun g => binEnt (θ (R.eval H D g i))) :=
        (continuousOn_binEnt.comp_continuous hθ_cont fun x =>
          ⟨(hθ_range x).1.le, (hθ_range x).2.le⟩).comp (R.continuous_eval H D i)
      exact Integrable.of_bound hbe_cont.aestronglyMeasurable (Real.log 2)
        (ae_of_all _ fun g => by
          rw [Real.norm_eq_abs]
          exact abs_binEnt_le_log_two ⟨(hθ_range _).1.le, (hθ_range _).2.le⟩)
    have hi3 : Integrable (fun g => ∑ i : Fin m, binEnt (θ (R.eval H D g i)))
        (stdGaussian (Pairs m)) := integrable_finsetSum _ fun i _ => hi3_i i
    have hi4 : Integrable (fun g => (β ^ 2 / 4) * ∑ i, ∑ j, walkMatrix H D i j *
        (1 - θ (R.eval H D g i) ^ 2) * (1 - θ (R.eval H D g j) ^ 2)) (stdGaussian (Pairs m)) := by
      have hcont : Continuous (fun g => ∑ i, ∑ j, walkMatrix H D i j *
          (1 - θ (R.eval H D g i) ^ 2) * (1 - θ (R.eval H D g j) ^ 2)) :=
        continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (continuous_const.mul (continuous_const.sub ((hθ_cont.comp (R.continuous_eval H D i)).pow 2))).mul
            (continuous_const.sub ((hθ_cont.comp (R.continuous_eval H D j)).pow 2))
      refine (Integrable.of_bound hcont.aestronglyMeasurable (m : ℝ) (ae_of_all _ fun g => ?_)).const_mul _
      rw [Real.norm_eq_abs]
      calc |∑ i, ∑ j, walkMatrix H D i j * (1 - θ (R.eval H D g i) ^ 2) *
              (1 - θ (R.eval H D g j) ^ 2)|
          ≤ ∑ i : Fin m, ∑ j : Fin m, walkMatrix H D i j := by
            refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)))
            rw [abs_mul, abs_mul, abs_of_nonneg (hBsymm.2.1 i j)]
            have h1 := hκ_bd (R.eval H D g i); have h2 := hκ_bd (R.eval H D g j)
            have h3 : |1 - θ (R.eval H D g i) ^ 2| * |1 - θ (R.eval H D g j) ^ 2| ≤ 1 := by
              nlinarith [abs_nonneg (1 - θ (R.eval H D g i) ^ 2), abs_nonneg (1 - θ (R.eval H D g j) ^ 2)]
            nlinarith [hBsymm.2.1 i j]
        _ = m := by simp_rw [hBsymm.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    unfold tapEnergy
    have hi12 : Integrable (fun g =>
        (β / 2) * (∑ i, ∑ j, disorderMatrix H D g i j * θ (R.eval H D g i) * θ (R.eval H D g j)) +
        h * ∑ i, θ (R.eval H D g i)) (stdGaussian (Pairs m)) := hi1.add hi2
    have hi123 : Integrable (fun g =>
        ((β / 2) * (∑ i, ∑ j, disorderMatrix H D g i j * θ (R.eval H D g i) * θ (R.eval H D g j)) +
          h * ∑ i, θ (R.eval H D g i)) +
        ∑ i, binEnt (θ (R.eval H D g i))) (stdGaussian (Pairs m)) := hi12.add hi3
    rw [integral_add hi123 hi4, integral_add hi12 hi3,
      integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => hi2_i i, integral_finsetSum _ fun i _ => hi3_i i]
    ring
  rw [hsplit_tap n G hn hreg, hsplit_tap (2 ^ D) (hypercubeGraph D) Nat.one_le_two_pow
    (hypercubeGraph_isRegularOfDegree D)]
  have h1 := hD₁ D n G hDD₁ hn hreg
  have h2G := hD₂ D n G hDD₂ hn hreg
  have h2Q := hD₂ D (2 ^ D) (hypercubeGraph D) hDD₂ Nat.one_le_two_pow
    (hypercubeGraph_isRegularOfDegree D)
  have h3G := hD₃ D n G hDD₃ hn hreg
  have h3Q := hD₃ D (2 ^ D) (hypercubeGraph D) hDD₃ Nat.one_le_two_pow
    (hypercubeGraph_isRegularOfDegree D)
  have h4 := hD₄ D n G hDD₄ hn hreg
  have h2 : |(n : ℝ)⁻¹ * (h * ∑ i : Fin n, ∫ g, θ (R.eval G D g i) ∂(stdGaussian (Pairs n))) -
      ((2 ^ D : ℕ) : ℝ)⁻¹ * (h * ∑ i : Fin (2 ^ D),
        ∫ g, θ (R.eval (hypercubeGraph D) D g i) ∂(stdGaussian (Pairs (2 ^ D))))| ≤ δ₄ := by
    have h2Q' : |h * ∫ z, θ (A.mulVec z) ∂(stdGaussian (Fin R.K)) -
        ((2 ^ D : ℕ) : ℝ)⁻¹ * (h * ∑ i : Fin (2 ^ D),
          ∫ g, θ (R.eval (hypercubeGraph D) D g i) ∂(stdGaussian (Pairs (2 ^ D))))| ≤ δ₄ / 2 := by
      rw [abs_sub_comm]; exact h2Q
    calc _ ≤ |(n : ℝ)⁻¹ * (h * ∑ i : Fin n, ∫ g, θ (R.eval G D g i) ∂(stdGaussian (Pairs n))) -
            h * ∫ z, θ (A.mulVec z) ∂(stdGaussian (Fin R.K))| +
          |h * ∫ z, θ (A.mulVec z) ∂(stdGaussian (Fin R.K)) -
            ((2 ^ D : ℕ) : ℝ)⁻¹ * (h * ∑ i : Fin (2 ^ D),
              ∫ g, θ (R.eval (hypercubeGraph D) D g i) ∂(stdGaussian (Pairs (2 ^ D))))| :=
          abs_sub_le _ _ _
      _ ≤ δ₄ / 2 + δ₄ / 2 := add_le_add h2G h2Q'
      _ = δ₄ := by ring
  have h3 : |(n : ℝ)⁻¹ * (∑ i : Fin n, ∫ g, binEnt (θ (R.eval G D g i)) ∂(stdGaussian (Pairs n))) -
      ((2 ^ D : ℕ) : ℝ)⁻¹ * (∑ i : Fin (2 ^ D),
        ∫ g, binEnt (θ (R.eval (hypercubeGraph D) D g i)) ∂(stdGaussian (Pairs (2 ^ D))))| ≤ δ₄ := by
    have h3Q' : |∫ z, binEnt (θ (A.mulVec z)) ∂(stdGaussian (Fin R.K)) -
        ((2 ^ D : ℕ) : ℝ)⁻¹ * (∑ i : Fin (2 ^ D),
          ∫ g, binEnt (θ (R.eval (hypercubeGraph D) D g i)) ∂(stdGaussian (Pairs (2 ^ D))))| ≤ δ₄ / 2 := by
      rw [abs_sub_comm]; exact h3Q
    calc _ ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, ∫ g, binEnt (θ (R.eval G D g i)) ∂(stdGaussian (Pairs n))) -
            ∫ z, binEnt (θ (A.mulVec z)) ∂(stdGaussian (Fin R.K))| +
          |∫ z, binEnt (θ (A.mulVec z)) ∂(stdGaussian (Fin R.K)) -
            ((2 ^ D : ℕ) : ℝ)⁻¹ * (∑ i : Fin (2 ^ D),
              ∫ g, binEnt (θ (R.eval (hypercubeGraph D) D g i)) ∂(stdGaussian (Pairs (2 ^ D))))| :=
          abs_sub_le _ _ _
      _ ≤ δ₄ / 2 + δ₄ / 2 := add_le_add h3G h3Q'
      _ = δ₄ := by ring
  have hcomb : ∀ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ,
      |(a₁ + a₂ + a₃ + a₄) - (b₁ + b₂ + b₃ + b₄)| ≤
        |a₁ - b₁| + |a₂ - b₂| + |a₃ - b₃| + |a₄ - b₄| := by
    intro a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
    have : (a₁ + a₂ + a₃ + a₄) - (b₁ + b₂ + b₃ + b₄) =
        (a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃) + (a₄ - b₄) := by ring
    rw [this]
    calc _ ≤ |(a₁ - b₁) + (a₂ - b₂) + (a₃ - b₃)| + |a₄ - b₄| := abs_add_le _ _
      _ ≤ |(a₁ - b₁) + (a₂ - b₂)| + |a₃ - b₃| + |a₄ - b₄| :=
          add_le_add (abs_add_le _ _) (le_refl _)
      _ ≤ |a₁ - b₁| + |a₂ - b₂| + |a₃ - b₃| + |a₄ - b₄| :=
          add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _)
  exact (hcomb _ _ _ _ _ _ _ _).trans (by linarith [h1, h2, h3, h4, hδ₄_def])

/-- Lemma A.2 (`lem:tap`, lower bound form): given the hypercube TAP lower bound
(`[EA, Proposition 5.2(a)]`) and state evolution (`[EA, Proposition 5.6]`), every simple
`D`-regular graph satisfies the same TAP lower bound up to `o_D(1)` uniformly in `G` and `n`. -/
theorem lemma_A_2_proof
    (R : PolyRecursion) (θ : (Fin R.K → ℝ) → ℝ) (A : Matrix (Fin R.K) (Fin R.K) ℝ)
    (hθ_cont : Continuous θ) (hθ_range : ∀ x, θ x ∈ Set.Ioo (-1 : ℝ) 1)
    (hSE : ∀ P : MvPolynomial (Fin R.K) ℝ,
      Tendsto (fun D : ℕ =>
        ∫ g, MvPolynomial.eval
            (R.eval (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩) P
          ∂(stdGaussian (Pairs (2 ^ D))))
        atTop (𝓝 (∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K)))))
    {β h ε L : ℝ}
    (hQ : ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop,
      L - ε - η ≤ ((2 ^ D : ℕ) : ℝ)⁻¹ *
        ∫ g, tapEnergy (hypercubeGraph D) D β h g
          (fun i => θ (R.eval (hypercubeGraph D) D g i))
          ∂(stdGaussian (Pairs (2 ^ D)))) :
    ∀ η : ℝ, 0 < η → ∃ D₀ : ℕ,
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        D₀ ≤ D → 1 ≤ n → G.IsRegularOfDegree D →
        L - ε - η ≤ (n : ℝ)⁻¹ *
          ∫ g, tapEnergy G D β h g (fun i => θ (R.eval G D g i))
            ∂(stdGaussian (Pairs n)) := by
  intro η hη
  obtain ⟨D₁, hD₁⟩ := lemma_A_2_diff R θ A hθ_cont hθ_range hSE β h (η / 2) (half_pos hη)
  obtain ⟨D₂, hD₂⟩ := eventually_atTop.mp (hQ (η / 2) (half_pos hη))
  refine ⟨max D₁ D₂, fun D n G _ hD hn hreg => ?_⟩
  have h1 := (abs_le.mp (hD₁ D n G (le_of_max_le_left hD) hn hreg)).1
  have h2 := hD₂ D (le_of_max_le_right hD)
  linarith

end SpinGlassHighDim
