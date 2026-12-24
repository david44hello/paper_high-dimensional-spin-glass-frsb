-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.InputsWitness
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Data.Sym.Sym2

/-!
# Rooted quotient-tree counting and history transfer (Lemma A.1 / `lem:rooted`)

For any finite polynomial history term `e : HistTerm` built from constants, coordinatewise
polynomials, and multiplication by `W` and `B`, we expand `e.eval G D g r` as a finite linear
combination of rooted-tree sums, group maps into `G` by their canonical vertex-identification
quotients, and show:
* loopless quotients with nonzero Gaussian expectation satisfy `v - 1 ≤ e ≤ a/2 + l` with `a` even;
* strict inequality contributes `O(D^{-1})`, while equality quotients are trees with Gaussian
  moment factor `1` and between `(D - v)^{v - 1}` and `D^{v - 1}` realizations;
* `lemma_A_1_diff`: `|E[e.eval G D g r] - E[e.eval (hypercubeGraph D) D g 0]| ≤ C / D` uniformly
  over all simple `D`-regular graphs `G` (`D ≥ 1`) and roots `r`;
* `lemma_A_1_moments`: uniform absolute moment bounds `E[|e.eval G D g r|^p] ≤ M`.
-/

@[expose] public section

namespace SpinGlassHighDim

open MeasureTheory ProbabilityTheory Filter Topology BigOperators

/-! ## Gaussian product moments -/

instance stdGaussian_isProbabilityMeasure (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (stdGaussian ι) := by
  unfold stdGaussian; infer_instance

/-- Standard normal has finite moments of every order `k : ℕ`. -/
theorem integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  have hexp1 : Integrable (fun x : ℝ => Real.exp (1 * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal 1
  have hexp2 : Integrable (fun x : ℝ => Real.exp ((-1) * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (-1)
  have hdom : Integrable (fun x : ℝ => (k.factorial : ℝ) * (Real.exp (1 * x) + Real.exp ((-1) * x)))
      (gaussianReal 0 1) :=
    (hexp1.add hexp2).const_mul (k.factorial : ℝ)
  refine Integrable.mono' hdom (continuous_pow k).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have h1 : |x| ^ k / (k.factorial : ℝ) ≤ Real.exp |x| :=
    Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k
  have h2 : |x| ^ k ≤ (k.factorial : ℝ) * Real.exp |x| := by
    have hfac : (0 : ℝ) < k.factorial := by positivity
    rw [div_le_iff₀ hfac] at h1
    linarith
  have h3 : Real.exp |x| ≤ Real.exp (1 * x) + Real.exp ((-1) * x) := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx, one_mul]
      linarith [Real.exp_pos ((-1) * x)]
    · rw [abs_of_neg hx, neg_one_mul]
      linarith [Real.exp_pos (1 * x)]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))

/-- Odd moments of `N(0, 1)` vanish by symmetry `x ↦ -x`. -/
theorem integral_pow_odd_gaussianReal (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 1) ∂(gaussianReal 0 1) = 0 := by
  have hsymm : Measure.map (fun x : ℝ => -x) (gaussianReal 0 1) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1))
  have h1 : ∫ x : ℝ, x ^ (2 * k + 1) ∂(gaussianReal 0 1) =
      ∫ x : ℝ, (-x) ^ (2 * k + 1) ∂(gaussianReal 0 1) := by
    conv_lhs => rw [← hsymm]
    exact integral_map measurable_neg.aemeasurable (continuous_pow (2 * k + 1)).aestronglyMeasurable
  have h2 : ∀ x : ℝ, (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := fun x => Odd.neg_pow ⟨k, rfl⟩ x
  simp_rw [h2, integral_neg] at h1
  linarith

/-- Second moment of `N(0, 1)` is `1`. -/
theorem integral_sq_gaussianReal :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simpa [integral_id_gaussianReal] using hvar

/-- Product of powers of coordinates is integrable under `stdGaussian ι` and its expectation
factors as the product of 1D Gaussian moments. -/
theorem integrable_and_integral_prod_pow_stdGaussian {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) :
    Integrable (fun g : ι → ℝ => ∏ i : ι, (g i) ^ (m i)) (stdGaussian ι) ∧
    ∫ g : ι → ℝ, (∏ i : ι, (g i) ^ (m i)) ∂(stdGaussian ι) =
      ∏ i : ι, ∫ x : ℝ, x ^ (m i) ∂(gaussianReal 0 1) := by
  have hi : ∀ i : ι, Integrable (fun x : ℝ => x ^ (m i)) (gaussianReal 0 1) :=
    fun i => integrable_pow_gaussianReal (m i)
  refine ⟨?_, ?_⟩
  · unfold stdGaussian
    exact Integrable.fintype_prod (f := fun i x => x ^ (m i)) hi
  · unfold stdGaussian
    exact integral_fintype_prod_eq_prod (f := fun i x => x ^ (m i))

/-- Even powers of a 1D standard Gaussian moment are nonnegative; all moments are finite. -/
noncomputable def stdGaussMoment (k : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ k ∂(gaussianReal 0 1)

theorem stdGaussMoment_zero : stdGaussMoment 0 = 1 := by
  simp [stdGaussMoment]

theorem stdGaussMoment_two : stdGaussMoment 2 = 1 := integral_sq_gaussianReal

theorem stdGaussMoment_odd (k : ℕ) : stdGaussMoment (2 * k + 1) = 0 :=
  integral_pow_odd_gaussianReal k

/-! ## Rooted trees with `W`/`B` edge labels and `HistTerm` expansion -/

/-- Edge label in a rooted history tree: `W` (disorder) or `B` (walk matrix). -/
inductive EdgeKind : Type
  | W
  | B
  deriving DecidableEq

/-- A rooted tree on `Fin (m + 1)` with root `0`, where edge `e : Fin m` connects
`parent e < e.val + 1` to `e.succ`, labeled by `kind e`. -/
structure RootedTree where
  m : ℕ
  parent : Fin m → ℕ
  parent_lt : ∀ e : Fin m, parent e ≤ e.val
  kind : Fin m → EdgeKind

def RootedTree.parentVert (t : RootedTree) (e : Fin t.m) : Fin (t.m + 1) :=
  ⟨t.parent e, by have := t.parent_lt e; omega⟩

theorem RootedTree.parentVert_lt_succ (t : RootedTree) (e : Fin t.m) :
    (t.parentVert e).val < e.succ.val := by
  have := t.parent_lt e
  simp only [RootedTree.parentVert, Fin.val_succ]
  omega

/-- Single-vertex rooted tree (`m = 0`). -/
def RootedTree.single : RootedTree where
  m := 0
  parent := Fin.elim0
  parent_lt e := Fin.elim0 e
  kind := Fin.elim0

/-- Glue two rooted trees at their roots. -/
def RootedTree.merge (t₁ t₂ : RootedTree) : RootedTree where
  m := t₁.m + t₂.m
  parent e :=
    if h : e.val < t₁.m then t₁.parent ⟨e.val, h⟩
    else
      let e₂ : Fin t₂.m := ⟨e.val - t₁.m, by omega⟩
      if t₂.parent e₂ = 0 then 0 else t₁.m + t₂.parent e₂
  parent_lt e := by
    by_cases h : e.val < t₁.m
    · simp only [h, ↓reduceDIte]
      exact t₁.parent_lt ⟨e.val, h⟩
    · simp only [h, ↓reduceDIte]
      split_ifs with h0
      · exact Nat.zero_le _
      · have hle := t₂.parent_lt ⟨e.val - t₁.m, by omega⟩
        dsimp only at hle
        omega
  kind e :=
    if h : e.val < t₁.m then t₁.kind ⟨e.val, h⟩
    else t₂.kind ⟨e.val - t₁.m, by omega⟩

/-- Attach a new root joined to the old root by an edge of kind `k`. -/
def RootedTree.attach (k : EdgeKind) (t : RootedTree) : RootedTree where
  m := t.m + 1
  parent e :=
    if h : e.val = 0 then 0 else t.parent ⟨e.val - 1, by omega⟩ + 1
  parent_lt e := by
    by_cases h : e.val = 0
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hle := t.parent_lt ⟨e.val - 1, by omega⟩
      dsimp only at hle
      omega
  kind e :=
    if h : e.val = 0 then k else t.kind ⟨e.val - 1, by omega⟩

/-- Edge weight `W_{uv}` or `B_{uv}` according to `EdgeKind`. -/
noncomputable def edgeWeight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (g : Pairs n → ℝ) (k : EdgeKind) (u v : Fin n) : ℝ :=
  match k with
  | .W => disorderMatrix G D g u v
  | .B => walkMatrix G D u v

/-- Product of edge weights along a map `φ : Fin (t.m + 1) → Fin n`. -/
noncomputable def RootedTree.evalMap (t : RootedTree) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) (g : Pairs n → ℝ)
    (φ : Fin (t.m + 1) → Fin n) : ℝ :=
  ∏ e : Fin t.m, edgeWeight G D g (t.kind e) (φ (t.parentVert e)) (φ e.succ)

/-- Sum of `t.evalMap` over all vertex maps sending root `0` to `r`. -/
noncomputable def RootedTree.evalSum (t : RootedTree) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) (g : Pairs n → ℝ)
    (r : Fin n) : ℝ :=
  ∑ φ ∈ Finset.univ.filter (fun φ : Fin (t.m + 1) → Fin n => φ 0 = r),
    t.evalMap G D g φ

theorem RootedTree.evalSum_single {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (g : Pairs n → ℝ) (r : Fin n) :
    RootedTree.single.evalSum G D g r = 1 := by
  unfold RootedTree.evalSum RootedTree.evalMap
  have hfilt : Finset.univ.filter (fun φ : Fin 1 → Fin n => φ 0 = r) = {fun _ => r} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; funext i; rw [Fin.eq_zero i]; exact h
    · intro h; rw [h]
  change ∑ φ ∈ Finset.univ.filter (fun φ : Fin 1 → Fin n => φ 0 = r), _ = 1
  rw [hfilt, Finset.sum_singleton]
  exact Finset.prod_empty

theorem RootedTree.evalSum_merge (t₁ t₂ : RootedTree) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) (g : Pairs n → ℝ) (r : Fin n) :
    (t₁.merge t₂).evalSum G D g r = t₁.evalSum G D g r * t₂.evalSum G D g r := by
  unfold RootedTree.evalSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let S₁ := Finset.univ.filter (fun φ : Fin (t₁.m + 1) → Fin n => φ 0 = r)
  let S₂ := Finset.univ.filter (fun φ : Fin (t₂.m + 1) → Fin n => φ 0 = r)
  let S := Finset.univ.filter (fun φ : Fin (t₁.m + t₂.m + 1) → Fin n => φ 0 = r)
  change ∑ φ ∈ S, (t₁.merge t₂).evalMap G D g φ =
    ∑ p ∈ S₁ ×ˢ S₂, t₁.evalMap G D g p.1 * t₂.evalMap G D g p.2
  let fwd : (Fin (t₁.m + t₂.m + 1) → Fin n) →
      (Fin (t₁.m + 1) → Fin n) × (Fin (t₂.m + 1) → Fin n) := fun φ =>
    (fun i => φ ⟨i.val, by omega⟩,
     fun j => if j.val = 0 then φ 0 else φ ⟨t₁.m + j.val, by omega⟩)
  let bwd : (Fin (t₁.m + 1) → Fin n) × (Fin (t₂.m + 1) → Fin n) →
      (Fin (t₁.m + t₂.m + 1) → Fin n) := fun p k =>
    if h : k.val ≤ t₁.m then p.1 ⟨k.val, by omega⟩
    else p.2 ⟨k.val - t₁.m, by omega⟩
  refine Finset.sum_bij (fun φ _ => fwd φ) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [S, S₁, S₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    exact ⟨hφ, by simp [fwd, hφ]⟩
  · intro φ₁ hφ₁ φ₂ hφ₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    funext k
    by_cases hk : k.val ≤ t₁.m
    · have := congrFun h1 ⟨k.val, by omega⟩
      simpa [fwd] using this
    · have := congrFun h2 ⟨k.val - t₁.m, by omega⟩
      have hne : k.val - t₁.m ≠ 0 := by omega
      simp only [fwd, hne, ↓reduceIte] at this
      have hidx : (⟨t₁.m + (k.val - t₁.m), by omega⟩ : Fin (t₁.m + t₂.m + 1)) = k :=
        Fin.ext (by dsimp only; omega)
      rwa [hidx] at this
  · intro p hp
    simp only [S₁, S₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨bwd p, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, bwd]
      simpa using hp.1
    · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simp [fwd, bwd, show i.val ≤ t₁.m by omega]
      · simp only [fwd, bwd]
        by_cases hj : i.val = 0
        · simp only [hj, ↓reduceIte, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
          have hi0 : i = 0 := Fin.ext hj
          have h0 : (⟨0, Nat.zero_lt_succ t₁.m⟩ : Fin (t₁.m + 1)) = 0 := rfl
          rw [h0, hi0, hp.1, hp.2]
        · have hnot : ¬ (t₁.m + i.val ≤ t₁.m) := by omega
          simp only [hj, ↓reduceIte, hnot, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left t₁.m i.val))
  · intro φ _
    change (∏ e : Fin (t₁.m + t₂.m),
      edgeWeight G D g ((t₁.merge t₂).kind e) (φ ((t₁.merge t₂).parentVert e)) (φ e.succ)) =
      (∏ e : Fin t₁.m, edgeWeight G D g (t₁.kind e) ((fwd φ).1 (t₁.parentVert e)) ((fwd φ).1 e.succ)) *
      (∏ e : Fin t₂.m, edgeWeight G D g (t₂.kind e) ((fwd φ).2 (t₂.parentVert e)) ((fwd φ).2 e.succ))
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun e _ => ?_
      have he : (Fin.castAdd t₂.m e).val < t₁.m := e.isLt
      simp only [RootedTree.merge, RootedTree.parentVert, fwd, Fin.val_castAdd, e.isLt, ↓reduceDIte]
      rfl
    · refine Finset.prod_congr rfl fun e _ => ?_
      have hnot : ¬ (t₁.m + e.val < t₁.m) := by omega
      have hsub : t₁.m + e.val - t₁.m = e.val := Nat.add_sub_cancel_left _ _
      have he' : (⟨t₁.m + e.val - t₁.m, by omega⟩ : Fin t₂.m) = e := Fin.ext hsub
      change edgeWeight G D g
          (if h : (Fin.natAdd t₁.m e).val < t₁.m then t₁.kind ⟨_, h⟩
            else t₂.kind ⟨(Fin.natAdd t₁.m e).val - t₁.m, by simp⟩)
          (φ ⟨if h : (Fin.natAdd t₁.m e).val < t₁.m then t₁.parent ⟨_, h⟩
            else if t₂.parent ⟨(Fin.natAdd t₁.m e).val - t₁.m, by simp⟩ = 0 then 0
              else t₁.m + t₂.parent ⟨(Fin.natAdd t₁.m e).val - t₁.m, by simp⟩, by
                have := (t₁.merge t₂).parent_lt (Fin.natAdd t₁.m e); dsimp only [RootedTree.merge] at this; omega⟩)
          (φ (Fin.natAdd t₁.m e).succ) =
        edgeWeight G D g (t₂.kind e) ((fwd φ).2 (t₂.parentVert e)) ((fwd φ).2 e.succ)
      simp only [Fin.val_natAdd, hnot, ↓reduceDIte, he', fwd, RootedTree.parentVert,
        Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      by_cases hp0 : t₂.parent e = 0
      · simp only [hp0, ↓reduceIte]
        have h0 : (⟨0, Nat.zero_lt_succ (t₁.m + t₂.m)⟩ : Fin (t₁.m + t₂.m + 1)) = 0 := rfl
        have hs : (Fin.natAdd t₁.m e).succ = ⟨t₁.m + (e.val + 1), by omega⟩ := Fin.ext (by simp; omega)
        rw [h0, hs]
      · simp only [hp0, ↓reduceIte]
        have hs : (Fin.natAdd t₁.m e).succ = ⟨t₁.m + (e.val + 1), by omega⟩ := Fin.ext (by simp; omega)
        rw [hs]

theorem RootedTree.evalSum_attach (k : EdgeKind) (t : RootedTree) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) (g : Pairs n → ℝ) (r : Fin n) :
    (t.attach k).evalSum G D g r =
      ∑ j : Fin n, edgeWeight G D g k r j * t.evalSum G D g j := by
  unfold RootedTree.evalSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  let S := Finset.univ.filter (fun φ : Fin (t.m + 1 + 1) → Fin n => φ 0 = r)
  let T := (Finset.univ : Finset (Fin n)).sigma fun j =>
    Finset.univ.filter (fun ψ : Fin (t.m + 1) → Fin n => ψ 0 = j)
  change ∑ φ ∈ S, (t.attach k).evalMap G D g φ =
    ∑ p ∈ T, edgeWeight G D g k r p.1 * t.evalMap G D g p.2
  refine Finset.sum_bij (fun φ _ => ⟨φ 1, fun i => φ i.succ⟩) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp [T]
  · intro φ₁ hφ₁ φ₂ hφ₂ heq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hφ₁ hφ₂
    have h2 : (fun i : Fin (t.m + 1) => φ₁ i.succ) = (fun i : Fin (t.m + 1) => φ₂ i.succ) := by
      simpa using (Sigma.mk.inj_iff.mp heq).2
    funext i
    refine Fin.cases ?_ (fun j => congrFun h2 j) i
    rw [hφ₁, hφ₂]
  · intro p hp
    simp only [T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    refine ⟨Fin.cons r p.2, ?_, ?_⟩
    · simp [S]
    · refine Sigma.ext (by simpa using hp) (heq_of_eq ?_)
      funext i; simp
  · intro φ hφ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    change (∏ e : Fin (t.m + 1),
      edgeWeight G D g ((t.attach k).kind e) (φ ((t.attach k).parentVert e)) (φ e.succ)) =
      edgeWeight G D g k r (φ 1) *
        ∏ e : Fin t.m, edgeWeight G D g (t.kind e) (φ (t.parentVert e).succ) (φ e.succ.succ)
    rw [Fin.prod_univ_succ]
    congr 1
    · simp only [RootedTree.attach, RootedTree.parentVert, Fin.val_zero, ↓reduceDIte]
      have h0 : (⟨0, Nat.zero_lt_succ _⟩ : Fin (t.m + 1 + 1)) = 0 := rfl
      have h1 : (0 : Fin (t.m + 1)).succ = (1 : Fin (t.m + 1 + 1)) := rfl
      rw [h0, h1, hφ]

/-- Expand a `HistTerm` into a finite formal linear combination of `RootedTree`s. -/
def HistTerm.expand : HistTerm → List (ℝ × RootedTree)
  | .const c => [(c, RootedTree.single)]
  | .add e₁ e₂ => e₁.expand ++ e₂.expand
  | .mul e₁ e₂ =>
      e₁.expand.flatMap fun (c₁, t₁) =>
        e₂.expand.map fun (c₂, t₂) => (c₁ * c₂, t₁.merge t₂)
  | .mulW e => e.expand.map fun (c, t) => (c, t.attach .W)
  | .mulB e => e.expand.map fun (c, t) => (c, t.attach .B)

theorem HistTerm.eval_eq_expand (e : HistTerm) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) (g : Pairs n → ℝ) :
    ∀ r : Fin n, e.eval G D g r = (e.expand.map fun p => p.1 * p.2.evalSum G D g r).sum := by
  induction e with
  | const c =>
    intro r
    simp [HistTerm.eval, HistTerm.expand, RootedTree.evalSum_single]
  | add e₁ e₂ ih₁ ih₂ =>
    intro r
    simp [HistTerm.eval, HistTerm.expand, ih₁ r, ih₂ r]
  | mul e₁ e₂ ih₁ ih₂ =>
    intro r
    simp only [HistTerm.eval, HistTerm.expand, ih₁ r, ih₂ r]
    induction e₁.expand with
    | nil => simp
    | cons h t ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
        add_mul, ih]
      congr 1
      rw [List.map_map]
      induction e₂.expand with
      | nil => simp
      | cons h₂ t₂ ih₂' =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, mul_add, ih₂']
        rw [RootedTree.evalSum_merge]; ring
  | mulW e ih =>
    intro r
    simp only [HistTerm.eval, HistTerm.expand, ih, List.map_map]
    have hsum : ∀ (l : List (ℝ × RootedTree)),
        ∑ j : Fin n, disorderMatrix G D g r j *
          (l.map fun p => p.1 * p.2.evalSum G D g j).sum =
        (l.map fun p => p.1 * (p.2.attach .W).evalSum G D g r).sum := by
      intro l
      induction l with
      | nil => simp
      | cons h t ihl =>
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ihl]
        congr 1
        rw [RootedTree.evalSum_attach .W h.2 G D g r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [edgeWeight]; ring
    simpa [Function.comp_def] using hsum e.expand
  | mulB e ih =>
    intro r
    simp only [HistTerm.eval, HistTerm.expand, ih, List.map_map]
    have hsum : ∀ (l : List (ℝ × RootedTree)),
        ∑ j : Fin n, walkMatrix G D r j *
          (l.map fun p => p.1 * p.2.evalSum G D g j).sum =
        (l.map fun p => p.1 * (p.2.attach .B).evalSum G D g r).sum := by
      intro l
      induction l with
      | nil => simp
      | cons h t ihl =>
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ihl]
        congr 1
        rw [RootedTree.evalSum_attach .B h.2 G D g r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [edgeWeight]; ring
    simpa [Function.comp_def] using hsum e.expand

/-! ## Quotient partitions and spanning-tree counting for `RootedTree` -/

/-- Canonical first-occurrence representative of `x` under a map `φ : Fin (m + 1) → Fin n`. -/
def canonRep {m n : ℕ} (φ : Fin (m + 1) → Fin n) (x : Fin (m + 1)) : Fin (m + 1) :=
  (Finset.univ.filter fun y : Fin (m + 1) => φ y = φ x).min'
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

theorem canonRep_le {m n : ℕ} (φ : Fin (m + 1) → Fin n) (x : Fin (m + 1)) :
    canonRep φ x ≤ x := by
  unfold canonRep
  exact Finset.min'_le (Finset.univ.filter fun y : Fin (m + 1) => φ y = φ x) x
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

theorem canonRep_apply_eq {m n : ℕ} (φ : Fin (m + 1) → Fin n) (x : Fin (m + 1)) :
    φ (canonRep φ x) = φ x := by
  unfold canonRep
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun y : Fin (m + 1) => φ y = φ x)
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)).2

theorem canonRep_eq_iff {m n : ℕ} (φ : Fin (m + 1) → Fin n) (x y : Fin (m + 1)) :
    canonRep φ x = canonRep φ y ↔ φ x = φ y := by
  constructor
  · intro h
    rw [← canonRep_apply_eq φ x, h, canonRep_apply_eq φ y]
  · intro h
    unfold canonRep
    congr 1
    ext z
    simp [h]

theorem canonRep_idem {m n : ℕ} (φ : Fin (m + 1) → Fin n) (x : Fin (m + 1)) :
    canonRep φ (canonRep φ x) = canonRep φ x :=
  (canonRep_eq_iff φ _ _).mpr (canonRep_apply_eq φ x)

theorem canonRep_zero {m n : ℕ} (φ : Fin (m + 1) → Fin n) :
    canonRep φ 0 = 0 :=
  le_antisymm (canonRep_le φ 0) (Fin.zero_le _)

/-- A canonical partition on `Fin (m + 1)` is a first-occurrence map `π`: idempotent, `π 0 = 0`,
and every `π x` is the minimum element of its fiber `{y | π y = π x}`. -/
def IsCanonPart {m : ℕ} (π : Fin (m + 1) → Fin (m + 1)) : Prop :=
  (∀ x, π (π x) = π x) ∧ π 0 = 0 ∧ ∀ x y, π y = π x → π x ≤ y

instance instDecidableIsCanonPart {m : ℕ} (π : Fin (m + 1) → Fin (m + 1)) :
    Decidable (IsCanonPart π) :=
  inferInstanceAs (Decidable ((∀ x, π (π x) = π x) ∧ π 0 = 0 ∧ ∀ x y, π y = π x → π x ≤ y))

/-- The representative vertices `{x | π x = x}` of a canonical partition `π`. -/
def partReps {m : ℕ} (π : Fin (m + 1) → Fin (m + 1)) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun x => π x = x

/-- A partition `π` is loopless for tree `t` if no tree edge collapses to a self-loop. -/
def IsLoopless (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1)) : Prop :=
  ∀ e : Fin t.m, π (t.parentVert e) ≠ π e.succ

instance instDecidableIsLoopless (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1)) :
    Decidable (IsLoopless t π) :=
  inferInstanceAs (Decidable (∀ e : Fin t.m, π (t.parentVert e) ≠ π e.succ))

/-- Unordered quotient edge image of tree edge `e` under `π`. -/
def qEdge (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1)) (e : Fin t.m) :
    Sym2 (Fin (t.m + 1)) :=
  s(π (t.parentVert e), π e.succ)

/-- Distinct unordered quotient edges. -/
def qEdges (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1)) :
    Finset (Sym2 (Fin (t.m + 1))) :=
  Finset.univ.image (qEdge t π)

/-- Number of `W`-edges of `t` mapping to quotient edge `q`. -/
def wMult (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1)) (q : Sym2 (Fin (t.m + 1))) : ℕ :=
  (Finset.univ.filter fun e : Fin t.m => t.kind e = .W ∧ qEdge t π e = q).card

/-- Number of `B`-edges of `t` mapping to quotient edge `q`. -/
def bMult (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1)) (q : Sym2 (Fin (t.m + 1))) : ℕ :=
  (Finset.univ.filter fun e : Fin t.m => t.kind e = .B ∧ qEdge t π e = q).card

/-- Total `W`-edges of `t`. -/
def totalW (t : RootedTree) : ℕ :=
  (Finset.univ.filter fun e : Fin t.m => t.kind e = .W).card

/-- Total `B`-edges of `t`. -/
def totalB (t : RootedTree) : ℕ :=
  (Finset.univ.filter fun e : Fin t.m => t.kind e = .B).card

theorem sum_wMult (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1)) :
    ∑ q ∈ qEdges t π, wMult t π q = totalW t := by
  unfold wMult totalW qEdges
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨_, rfl⟩, hk, _⟩; exact hk
    · intro hk; exact ⟨qEdge t π e, ⟨e, rfl⟩, hk, rfl⟩
  · intro q₁ _ q₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

theorem sum_bMult (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1)) :
    ∑ q ∈ qEdges t π, bMult t π q = totalB t := by
  unfold bMult totalB qEdges
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨_, rfl⟩, hk, _⟩; exact hk
    · intro hk; exact ⟨qEdge t π e, ⟨e, rfl⟩, hk, rfl⟩
  · intro q₁ _ q₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Gaussian moment factor of quotient `π`: product over `q ∈ qEdges t π` of `E[Z^{wMult q}]`. -/
noncomputable def gaussFactor (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1)) : ℝ :=
  ∏ q ∈ qEdges t π, stdGaussMoment (wMult t π q)

/-- If `gaussFactor t π ≠ 0`, then every quotient edge has even `W`-multiplicity. -/
theorem even_wMult_of_gaussFactor_ne_zero (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1))
    (h : gaussFactor t π ≠ 0) :
    ∀ q ∈ qEdges t π, Even (wMult t π q) := by
  intro q hq
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨k, hk⟩ := hodd
  apply h
  unfold gaussFactor
  refine Finset.prod_eq_zero hq ?_
  rw [hk, stdGaussMoment_odd]

/-- For every `q ∈ qEdges t π`, if `wMult q` is even then `1 ≤ wMult q / 2 + bMult q`. -/
theorem one_le_half_wMult_add_bMult (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1))
    {q : Sym2 (Fin (t.m + 1))} (hq : q ∈ qEdges t π) (heven : Even (wMult t π q)) :
    1 ≤ wMult t π q / 2 + bMult t π q := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hq
  cases hk : t.kind e with
  | W =>
    have hpos : 0 < wMult t π (qEdge t π e) :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, rfl⟩⟩
    obtain ⟨k, hk2⟩ := heven
    omega
  | B =>
    have hpos : 0 < bMult t π (qEdge t π e) :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, rfl⟩⟩
    omega

/-- Edge-multiplicity upper bound: if every `q ∈ qEdges t π` has even `wMult q`, then
`totalW t` is even and `(qEdges t π).card ≤ totalW t / 2 + totalB t`. -/
theorem card_qEdges_le (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1))
    (heven : ∀ q ∈ qEdges t π, Even (wMult t π q)) :
    Even (totalW t) ∧ (qEdges t π).card ≤ totalW t / 2 + totalB t := by
  have hW_sum : totalW t = ∑ q ∈ qEdges t π, wMult t π q := (sum_wMult t π).symm
  have hW_even : Even (totalW t) := by
    rw [hW_sum]
    exact Finset.sum_induction (fun q => wMult t π q) Even (fun _ _ ha hb => ha.add hb)
      ⟨0, rfl⟩ (fun q hq => heven q hq)
  have hhalf : totalW t / 2 = ∑ q ∈ qEdges t π, wMult t π q / 2 := by
    have h2 : 2 * (∑ q ∈ qEdges t π, wMult t π q / 2) = totalW t := by
      rw [hW_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨k, hk⟩ := heven q hq
      omega
    omega
  refine ⟨hW_even, ?_⟩
  rw [hhalf, ← sum_bMult t π, ← Finset.sum_add_distrib]
  calc (qEdges t π).card = ∑ _q ∈ qEdges t π, 1 := by simp
    _ ≤ ∑ q ∈ qEdges t π, (wMult t π q / 2 + bMult t π q) :=
        Finset.sum_le_sum fun q hq => one_le_half_wMult_add_bMult t π hq (heven q hq)

/-! ## Connectivity and greedy parent-first ordering of the quotient graph -/

/-- Adjacency in the quotient graph `(partReps π, qEdges t π)`. -/
def qAdj (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1)) (u v : Fin (t.m + 1)) : Prop :=
  s(u, v) ∈ qEdges t π

instance instDecidableQAdj (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1))
    (u v : Fin (t.m + 1)) : Decidable (qAdj t π u v) :=
  inferInstanceAs (Decidable (s(u, v) ∈ qEdges t π))

/-- Every vertex in `partReps π` is reachable from `0` via `qAdj t π`. -/
theorem qAdj_connected (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1))
    (hπ : IsCanonPart π) :
    ∀ x : Fin (t.m + 1), Relation.ReflTransGen (qAdj t π) 0 (π x) := by
  intro x
  induction hx : x.val using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases hk0 : k = 0
    · have hx0 : x = 0 := Fin.ext (by simp [hx, hk0])
      rw [hx0, hπ.2.1]
    · let e : Fin t.m := ⟨k - 1, by have := x.isLt; omega⟩
      have he_succ : e.succ = x := Fin.ext (by simp [e]; omega)
      have hp_lt : (t.parentVert e).val < k := by
        have := t.parentVert_lt_succ e
        rw [he_succ, hx] at this
        exact this
      have hreach_p := ih (t.parentVert e).val hp_lt (t.parentVert e) rfl
      have hadj : qAdj t π (π (t.parentVert e)) (π x) := by
        unfold qAdj qEdges
        rw [← he_succ]
        exact Finset.mem_image_of_mem (qEdge t π) (Finset.mem_univ e)
      exact Relation.ReflTransGen.tail hreach_p hadj

/-- Given a nonempty proper subset `S ⊂ partReps π` containing `0`, there exists `u ∈ S` and
`w ∈ partReps π \ S` with `qAdj t π u w`. -/
theorem exists_crossing_qEdge (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1))
    (hπ : IsCanonPart π) (S : Finset (Fin (t.m + 1)))
    (h0 : (0 : Fin (t.m + 1)) ∈ S) (_hsub : S ⊆ partReps π)
    (hlt : S.card < (partReps π).card) :
    ∃ u ∈ S, ∃ w ∈ partReps π, w ∉ S ∧ qAdj t π u w := by
  have hdiff_ne : (partReps π \ S).Nonempty :=
    Finset.sdiff_nonempty.mpr fun h => by
      have := Finset.card_le_card h
      omega
  obtain ⟨z, hz⟩ := hdiff_ne
  obtain ⟨hzR, hzNotS⟩ := Finset.mem_sdiff.mp hz
  have hπz : π z = z := (Finset.mem_filter.mp hzR).2
  have hpath : Relation.ReflTransGen (qAdj t π) 0 z := by
    rw [← hπz]; exact qAdj_connected t π hπ z
  -- Walk along `hpath` to find the first exit from `S`
  have hexit : ∀ a b, Relation.ReflTransGen (qAdj t π) a b →
      a ∈ S → b ∉ S → ∃ u ∈ S, ∃ w ∈ partReps π, w ∉ S ∧ qAdj t π u w := by
    intro a b hrel
    induction hrel with
    | refl => intro ha hna; exact absurd ha hna
    | @tail c d h_ac h_cd ih =>
      intro ha hnd
      by_cases hc : c ∈ S
      · have hdR : d ∈ partReps π := by
          obtain ⟨e, _, heq⟩ := Finset.mem_image.mp h_cd
          unfold qEdge at heq
          have hmem : d ∈ s(π (t.parentVert e), π e.succ) := by
            rw [heq]; exact Sym2.mem_mk_right c d
          rw [Sym2.mem_iff] at hmem
          rcases hmem with rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.1 _⟩
        exact ⟨c, hc, d, hdR, hnd, h_cd⟩
      · exact ih ha hc
  exact hexit 0 z hpath h0 hzNotS

/-- Existence of a parent-first spanning-tree ordering of `partReps π` starting at `0`:
a bijection `ord : Fin v ≃ partReps π` with `ord 0 = 0` and for each `k ≥ 1`, a parent index
`p k < k` such that `qAdj t π (ord (p k)) (ord k)`. -/
theorem exists_spanning_order (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1))
    (hπ : IsCanonPart π) :
    ∃ (ord : Fin (partReps π).card ≃ partReps π)
      (par : (k : Fin (partReps π).card) → 0 < k.val → Fin (partReps π).card),
      (ord ⟨0, Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2.1⟩⟩⟩).1 = 0 ∧
      ∀ (k : Fin (partReps π).card) (hk : 0 < k.val),
        (par k hk).val < k.val ∧ qAdj t π (ord (par k hk)).1 (ord k).1 := by
  classical
  set v := (partReps π).card
  have hv_pos : 0 < v :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2.1⟩⟩
  -- Build prefixes of length `r` (`1 ≤ r ≤ v`) by induction on `r`
  have hprefix : ∀ (r : ℕ) (hr : 1 ≤ r), r ≤ v →
      ∃ (f : Fin r → Fin (t.m + 1)),
        Function.Injective f ∧
        (∀ i, f i ∈ partReps π) ∧
        f ⟨0, by omega⟩ = 0 ∧
        ∀ (i : Fin r), 0 < i.val → ∃ j : Fin r, j.val < i.val ∧ qAdj t π (f j) (f i) := by
    intro r hr hrv
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨fun _ => 0, fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
          fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2.1⟩, rfl,
          fun i hi => by have := i.isLt; omega⟩
      · obtain ⟨f, hfinj, hfR, hf0, hfpar⟩ := ih (by omega) (by omega)
        let S : Finset (Fin (t.m + 1)) := Finset.univ.image f
        have hS0 : (0 : Fin (t.m + 1)) ∈ S := by
          rw [← hf0]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)
        have hSsub : S ⊆ partReps π := by
          intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact hfR i
        have hScard : S.card = r := by
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
        obtain ⟨u, huS, w, hwR, hwNotS, huw⟩ :=
          exists_crossing_qEdge t π hπ S hS0 hSsub (by omega)
        obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp huS
        let f' : Fin (r + 1) → Fin (t.m + 1) := fun i =>
          if h : i.val < r then f ⟨i.val, h⟩ else w
        refine ⟨f', ?_, ?_, ?_, ?_⟩
        · intro i₁ i₂ heq
          by_cases h1 : i₁.val < r <;> by_cases h2 : i₂.val < r
          · simp only [f', h1, h2, ↓reduceDIte] at heq
            have hval := congrArg Fin.val (hfinj heq)
            exact Fin.ext (by simpa using hval)
          · simp only [f', h1, h2, ↓reduceDIte] at heq
            exact absurd (heq ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)) hwNotS
          · simp only [f', h1, h2, ↓reduceDIte] at heq
            exact absurd (heq.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)) hwNotS
          · exact Fin.ext (by omega)
        · intro i
          by_cases hi : i.val < r
          · simp only [f', hi, ↓reduceDIte]; exact hfR _
          · simp only [f', hi, ↓reduceDIte]; exact hwR
        · have h0lt : 0 < r := by omega
          simp only [f', h0lt, ↓reduceDIte]; exact hf0
        · intro i hi
          by_cases hir : i.val < r
          · obtain ⟨j, hjlt, hjadj⟩ := hfpar ⟨i.val, hir⟩ hi
            refine ⟨⟨j.val, by omega⟩, hjlt, ?_⟩
            simp only [f', hir, j.isLt, ↓reduceDIte]
            exact hjadj
          · refine ⟨⟨j₀.val, Nat.lt_succ_of_lt j₀.isLt⟩, lt_of_lt_of_le j₀.isLt (not_lt.mp hir), ?_⟩
            simp only [f', j₀.isLt, hir, ↓reduceDIte, hj₀]
            exact huw
  obtain ⟨f, hfinj, hfR, hf0, hfpar⟩ := hprefix v hv_pos le_rfl
  let fSub : Fin v → partReps π := fun i => ⟨f i, hfR i⟩
  have hfSub_inj : Function.Injective fSub := fun i j h => hfinj (congrArg Subtype.val h)
  have hfSub_bij : Function.Bijective fSub :=
    (Fintype.bijective_iff_injective_and_card fSub).2 ⟨hfSub_inj, by simp [v]⟩
  let ord : Fin v ≃ partReps π := Equiv.ofBijective fSub hfSub_bij
  refine ⟨ord, fun k hk => (hfpar k hk).choose, hf0, fun k hk => (hfpar k hk).choose_spec⟩

/-- Connectivity lower bound: `(partReps π).card - 1 ≤ (qEdges t π).card`. -/
theorem card_partReps_sub_one_le_qEdges (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1))
    (hπ : IsCanonPart π) :
    (partReps π).card - 1 ≤ (qEdges t π).card := by
  set v := (partReps π).card
  obtain ⟨ord, par, _, hpar⟩ := exists_spanning_order t π hπ
  let edgeOf : Fin (v - 1) → Sym2 (Fin (t.m + 1)) := fun i =>
    let k : Fin v := ⟨i.val + 1, by omega⟩
    s((ord (par k (Nat.succ_pos _))).1, (ord k).1)
  have hmem : ∀ i : Fin (v - 1), edgeOf i ∈ qEdges t π := fun i =>
    (hpar ⟨i.val + 1, by omega⟩ (Nat.succ_pos _)).2
  have hinj : Function.Injective edgeOf := by
    intro i₁ i₂ heq
    let k₁ : Fin v := ⟨i₁.val + 1, by omega⟩
    let k₂ : Fin v := ⟨i₂.val + 1, by omega⟩
    have hp₁ := (hpar k₁ (Nat.succ_pos _)).1
    have hp₂ := (hpar k₂ (Nat.succ_pos _)).1
    have hmax : ∀ (a b : Fin v), a.val < b.val →
        ∀ (c d : Fin v), c.val < d.val →
        s((ord a).1, (ord b).1) = s((ord c).1, (ord d).1) → b = d := by
      intro a b hab c d hcd hsym
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ord.injective (Subtype.ext h2)
      · have hac : a = d := ord.injective (Subtype.ext h1)
        have hbc : b = c := ord.injective (Subtype.ext h2)
        subst hac; subst hbc; omega
    have hk : k₁ = k₂ := hmax _ k₁ hp₁ _ k₂ hp₂ heq
    exact Fin.ext (by have := congrArg Fin.val hk; dsimp only [k₁, k₂] at this; omega)
  have hsub : Finset.univ.image edgeOf ⊆ qEdges t π := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact hmem i
  calc v - 1 = (Finset.univ : Finset (Fin (v - 1))).card := by simp
    _ = (Finset.univ.image edgeOf).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (qEdges t π).card := Finset.card_le_card hsub

/-! ## Counting valid injective embeddings into a simple `D`-regular graph -/

/-- Valid injective embeddings of `(partReps π, qEdges t π)` into `(G, r)` sending `0 ↦ r`. -/
def validEmbeddings (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1)) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) :
    Finset (partReps π → Fin n) :=
  Finset.univ.filter fun ι =>
    Function.Injective ι ∧
    (∀ h0 : (0 : Fin (t.m + 1)) ∈ partReps π, ι ⟨0, h0⟩ = r) ∧
    ∀ e : Fin t.m, ∀ (hu : π (t.parentVert e) ∈ partReps π) (hv : π e.succ ∈ partReps π),
      G.Adj (ι ⟨π (t.parentVert e), hu⟩) (ι ⟨π e.succ, hv⟩)

/-- Upper bound: for any simple `D`-regular graph `G`, `(validEmbeddings t π G r).card ≤ D ^ (v - 1)`. -/
theorem card_validEmbeddings_le (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1))
    (hπ : IsCanonPart π) {n D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree D) (r : Fin n) :
    (validEmbeddings t π G r).card ≤ D ^ ((partReps π).card - 1) := by
  classical
  set v := (partReps π).card
  obtain ⟨ord, par, hord0, hpar⟩ := exists_spanning_order t π hπ
  have hv_pos : 0 < v :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2.1⟩⟩
  -- Count prefix assignments `α : Fin k → Fin n` (`1 ≤ k ≤ v`) with `α 0 = r` and tree edges in `G`
  let GoodPrefix (k : ℕ) (hk : k ≤ v) : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun α =>
      (∀ h0 : 0 < k, α ⟨0, h0⟩ = r) ∧
      ∀ (i : Fin k) (hi : 0 < i.val),
        let pi := par ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ hi
        G.Adj (α ⟨pi.val, lt_trans (hpar ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ hi).1 i.isLt⟩) (α i)
  have hcount : ∀ k (hk1 : 1 ≤ k) (hkv : k ≤ v), (GoodPrefix k hkv).card ≤ D ^ (k - 1) := by
    intro k hk1 hkv
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hsub : GoodPrefix 1 hkv ⊆ {fun _ => r} := by
          intro α hα
          simp only [GoodPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton] at hα ⊢
          funext i; rw [Fin.eq_zero i]; exact hα.1 Nat.zero_lt_one
        calc (GoodPrefix 1 hkv).card ≤ ({fun _ => r} : Finset (Fin 1 → Fin n)).card :=
              Finset.card_le_card hsub
          _ = 1 := by simp
          _ = D ^ 0 := by simp
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hkltv : k < v := lt_of_lt_of_le (Nat.lt_succ_self k) hkv
        have ih' := ih hkpos hkltv.le
        let pk : Fin k := ⟨(par ⟨k, hkltv⟩ hkpos).val, (hpar ⟨k, hkltv⟩ hkpos).1⟩
        let fiber : (Fin k → Fin n) → Finset (Fin (k + 1) → Fin n) := fun β =>
          (G.neighborFinset (β pk)).image fun y => Fin.snoc β y
        have hsub : GoodPrefix (k + 1) hkv ⊆ (GoodPrefix k hkltv.le).biUnion fiber := by
          intro α hα
          simp only [GoodPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hα
          rw [Finset.mem_biUnion]
          refine ⟨Fin.init α, ?_, ?_⟩
          · simp only [GoodPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h0 => hα.1 (Nat.lt_succ_of_lt h0), fun i hi => hα.2 i.castSucc hi⟩
          · simp only [fiber, Finset.mem_image, SimpleGraph.mem_neighborFinset]
            refine ⟨α (Fin.last k), ?_, ?_⟩
            · have := hα.2 (Fin.last k) hkpos
              simpa [pk, Fin.init] using this
            · funext i
              refine Fin.lastCases ?_ (fun j => by simp [Fin.init]) i
              simp [Fin.snoc_last]
        calc (GoodPrefix (k + 1) hkv).card
            ≤ ((GoodPrefix k hkltv.le).biUnion fiber).card := Finset.card_le_card hsub
          _ ≤ ∑ β ∈ GoodPrefix k hkltv.le, (fiber β).card := Finset.card_biUnion_le
          _ ≤ ∑ _β ∈ GoodPrefix k hkltv.le, D := by
              refine Finset.sum_le_sum fun β _ => ?_
              calc (fiber β).card ≤ (G.neighborFinset (β pk)).card := Finset.card_image_le
                _ = D := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg]
          _ = (GoodPrefix k hkltv.le).card * D := by simp
          _ ≤ D ^ (k - 1) * D := Nat.mul_le_mul_right D ih'
          _ = D ^ k := by rw [← pow_succ]; congr 1; omega
  -- Inject `validEmbeddings` into `GoodPrefix v le_rfl` via `ord`
  let toPref : (partReps π → Fin n) → (Fin v → Fin n) := fun ι k => ι (ord k)
  have hinj : Function.Injective toPref := fun ι₁ ι₂ h => by
    funext x; have := congrFun h (ord.symm x); simpa [toPref] using this
  have himg : (validEmbeddings t π G r).image toPref ⊆ GoodPrefix v le_rfl := by
    intro α hα
    obtain ⟨ι, hι, rfl⟩ := Finset.mem_image.mp hα
    simp only [validEmbeddings, Finset.mem_filter, Finset.mem_univ, true_and] at hι
    simp only [GoodPrefix, Finset.mem_filter, Finset.mem_univ, true_and, toPref]
    refine ⟨fun h0 => ?_, fun i hi => ?_⟩
    · have h0mem : (0 : Fin (t.m + 1)) ∈ partReps π :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2.1⟩
      have heq : ord ⟨0, h0⟩ = ⟨0, h0mem⟩ := Subtype.ext hord0
      rw [heq]; exact hι.2.1 h0mem
    · have hadj := (hpar i hi).2
      obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hadj
      unfold qEdge at heq
      have hpu : π (t.parentVert e) ∈ partReps π :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.1 _⟩
      have hpe : π e.succ ∈ partReps π :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.1 _⟩
      have hedge := hι.2.2 e hpu hpe
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : ord (par i hi) = ⟨π (t.parentVert e), hpu⟩ := Subtype.ext h1.symm
        have h2' : ord i = ⟨π e.succ, hpe⟩ := Subtype.ext h2.symm
        simpa [h1', h2'] using hedge
      · have h1' : ord (par i hi) = ⟨π e.succ, hpe⟩ := Subtype.ext h2.symm
        have h2' : ord i = ⟨π (t.parentVert e), hpu⟩ := Subtype.ext h1.symm
        simpa [h1', h2'] using (G.adj_comm _ _).mp hedge
  calc (validEmbeddings t π G r).card
      = ((validEmbeddings t π G r).image toPref).card :=
          (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (GoodPrefix v le_rfl).card := Finset.card_le_card himg
    _ ≤ D ^ (v - 1) := hcount v hv_pos le_rfl

/-- Lower bound in the tree-equality case `(qEdges t π).card = (partReps π).card - 1`:
for any simple `D`-regular graph `G`, `(D - v) ^ (v - 1) ≤ (validEmbeddings t π G r).card`. -/
theorem card_validEmbeddings_ge_of_tree (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1))
    (hπ : IsCanonPart π) (_hloop : IsLoopless t π)
    (htree : (qEdges t π).card = (partReps π).card - 1)
    {n D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree D) (r : Fin n) :
    (D - (partReps π).card) ^ ((partReps π).card - 1) ≤ (validEmbeddings t π G r).card := by
  classical
  set v := (partReps π).card
  obtain ⟨ord, par, hord0, hpar⟩ := exists_spanning_order t π hπ
  have hv_pos : 0 < v :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2.1⟩⟩
  let spanEdge : Fin (v - 1) → Sym2 (Fin (t.m + 1)) := fun i =>
    let k : Fin v := ⟨i.val + 1, by omega⟩
    s((ord (par k (Nat.succ_pos _))).1, (ord k).1)
  have hspan_sub : Finset.univ.image spanEdge ⊆ qEdges t π := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact (hpar ⟨i.val + 1, by omega⟩ (Nat.succ_pos _)).2
  have hspan_inj : Function.Injective spanEdge := by
    intro i₁ i₂ heq
    let k₁ : Fin v := ⟨i₁.val + 1, by omega⟩
    let k₂ : Fin v := ⟨i₂.val + 1, by omega⟩
    have hp₁ := (hpar k₁ (Nat.succ_pos _)).1
    have hp₂ := (hpar k₂ (Nat.succ_pos _)).1
    change s((ord (par k₁ (Nat.succ_pos _))).1, (ord k₁).1) =
        s((ord (par k₂ (Nat.succ_pos _))).1, (ord k₂).1) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · have hk : k₁ = k₂ := ord.injective (Subtype.ext h2)
      exact Fin.ext (by have := congrArg Fin.val hk; dsimp only [k₁, k₂] at this; omega)
    · have h1' : par k₁ (Nat.succ_pos _) = k₂ := ord.injective (Subtype.ext h1)
      have h2' : k₁ = par k₂ (Nat.succ_pos _) := ord.injective (Subtype.ext h2)
      have hv1 : (par k₁ (Nat.succ_pos _)).val = k₂.val := congrArg Fin.val h1'
      have hv2 : k₁.val = (par k₂ (Nat.succ_pos _)).val := congrArg Fin.val h2'
      omega
  have hspan_eq : Finset.univ.image spanEdge = qEdges t π := by
    refine Finset.eq_of_subset_of_card_le hspan_sub ?_
    rw [Finset.card_image_of_injective _ hspan_inj, Finset.card_univ, Fintype.card_fin, htree]
  -- Count injective tree-edge-respecting prefixes `α : Fin k → Fin n` (`1 ≤ k ≤ v`)
  let InjPrefix (k : ℕ) (hk : k ≤ v) : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun α =>
      Function.Injective α ∧
      (∀ h0 : 0 < k, α ⟨0, h0⟩ = r) ∧
      ∀ (i : Fin k) (hi : 0 < i.val),
        let pi := par ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ hi
        G.Adj (α ⟨pi.val, lt_trans (hpar ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ hi).1 i.isLt⟩) (α i)
  have hcount : ∀ k (hk1 : 1 ≤ k) (hkv : k ≤ v),
      (D - v) ^ (k - 1) ≤ (InjPrefix k hkv).card := by
    intro k hk1 hkv
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hmem : (fun _ : Fin 1 => r) ∈ InjPrefix 1 hkv := by
          simp only [InjPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
            fun _ => trivial, fun i hi => by have := i.isLt; omega⟩
        have hpos : 1 ≤ (InjPrefix 1 hkv).card := Finset.card_pos.mpr ⟨_, hmem⟩
        simpa using hpos
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hkltv : k < v := lt_of_lt_of_le (Nat.lt_succ_self k) hkv
        have ih' := ih hkpos hkltv.le
        let pk : Fin k := ⟨(par ⟨k, hkltv⟩ hkpos).val, (hpar ⟨k, hkltv⟩ hkpos).1⟩
        let avail : (Fin k → Fin n) → Finset (Fin n) := fun β =>
          G.neighborFinset (β pk) \ Finset.univ.image β
        let extFn : (β : Fin k → Fin n) → Fin n → (Fin (k + 1) → Fin n) :=
          fun β y => Fin.snoc β y
        let S := (InjPrefix k hkltv.le).sigma avail
        have hmap_sub : S.image (fun p => extFn p.1 p.2) ⊆ InjPrefix (k + 1) hkv := by
          intro α hα
          obtain ⟨⟨β, y⟩, hmem, rfl⟩ := Finset.mem_image.mp hα
          simp only [S, Finset.mem_sigma, InjPrefix, avail, Finset.mem_filter, Finset.mem_univ,
            Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_image, true_and] at hmem
          obtain ⟨⟨hβinj, hβ0, hβadj⟩, hynbr, hynot⟩ := hmem
          simp only [InjPrefix, Finset.mem_filter, Finset.mem_univ, true_and, extFn]
          refine ⟨?_, ?_, ?_⟩
          · intro i₁ i₂
            refine Fin.lastCases ?_ (fun j₁ => ?_) i₁ <;>
              refine Fin.lastCases ?_ (fun j₂ => ?_) i₂ <;> intro heq
            · rfl
            · rw [Fin.snoc_last, Fin.snoc_castSucc] at heq
              exact absurd ⟨j₂, heq.symm⟩ hynot
            · rw [Fin.snoc_castSucc, Fin.snoc_last] at heq
              exact absurd ⟨j₁, heq⟩ hynot
            · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at heq
              exact congrArg Fin.castSucc (hβinj heq)
          · intro h0
            have h0' : (⟨0, h0⟩ : Fin (k + 1)) = (⟨0, hkpos⟩ : Fin k).castSucc := rfl
            rw [h0', Fin.snoc_castSucc]
            exact hβ0 hkpos
          · intro i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · intro hi
              rw [Fin.snoc_last]
              have hcast : (⟨(par ⟨(Fin.last k).val, lt_of_lt_of_le (Fin.last k).isLt hkv⟩ hi).val,
                  lt_trans (hpar ⟨(Fin.last k).val, lt_of_lt_of_le (Fin.last k).isLt hkv⟩ hi).1
                    (Fin.last k).isLt⟩ : Fin (k + 1)) = pk.castSucc := Fin.ext rfl
              rw [hcast, Fin.snoc_castSucc]
              exact hynbr
            · intro hi
              have hcast : (⟨(par ⟨j.castSucc.val, lt_of_lt_of_le j.castSucc.isLt hkv⟩ hi).val,
                  lt_trans (hpar ⟨j.castSucc.val, lt_of_lt_of_le j.castSucc.isLt hkv⟩ hi).1
                    j.castSucc.isLt⟩ : Fin (k + 1)) =
                  (⟨(par ⟨j.val, lt_of_lt_of_le j.isLt hkltv.le⟩ hi).val,
                    lt_trans (hpar ⟨j.val, lt_of_lt_of_le j.isLt hkltv.le⟩ hi).1 j.isLt⟩ : Fin k).castSucc :=
                Fin.ext rfl
              rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hβadj j hi
        have hmap_inj : Function.Injective (fun p : (Fin k → Fin n) × Fin n => extFn p.1 p.2) := by
          intro p₁ p₂ heq
          refine Prod.ext ?_ ?_
          · funext j
            have := congrFun heq j.castSucc
            simpa [extFn] using this
          · have := congrFun heq (Fin.last k)
            simpa [extFn] using this
        have hcard_S : (InjPrefix k hkltv.le).card * (D - v) ≤ S.card := by
          rw [Finset.card_sigma]
          calc (InjPrefix k hkltv.le).card * (D - v)
              = ∑ _β ∈ InjPrefix k hkltv.le, (D - v) := by simp
            _ ≤ ∑ β ∈ InjPrefix k hkltv.le, (avail β).card := by
                refine Finset.sum_le_sum fun β _ => ?_
                have hcard_img : (Finset.univ.image β).card ≤ k := by
                  calc (Finset.univ.image β).card ≤ (Finset.univ : Finset (Fin k)).card :=
                        Finset.card_image_le
                    _ = k := by simp
                have hcard_nbr : (G.neighborFinset (β pk)).card = D := by
                  rw [SimpleGraph.card_neighborFinset_eq_degree, hreg]
                have hdiff := Finset.le_card_sdiff (Finset.univ.image β) (G.neighborFinset (β pk))
                have hkv' : k ≤ v := hkltv.le
                change D - v ≤ (G.neighborFinset (β pk) \ Finset.univ.image β).card
                omega
        have hS_inj : (S.image fun p => extFn p.1 p.2).card = S.card := by
          refine Finset.card_image_of_injOn fun p₁ _ p₂ _ heq => ?_
          have h := @hmap_inj (p₁.1, p₁.2) (p₂.1, p₂.2) heq
          exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
        calc (D - v) ^ k = (D - v) ^ (k - 1) * (D - v) := by rw [← pow_succ]; congr 1; omega
          _ ≤ (InjPrefix k hkltv.le).card * (D - v) := Nat.mul_le_mul_right _ ih'
          _ ≤ S.card := hcard_S
          _ = (S.image fun p => extFn p.1 p.2).card := hS_inj.symm
          _ ≤ (InjPrefix (k + 1) hkv).card := Finset.card_le_card hmap_sub
  -- Every `α ∈ InjPrefix v le_rfl` gives a `validEmbedding` via `ord.symm`
  let fromPref : (Fin v → Fin n) → (partReps π → Fin n) := fun α x => α (ord.symm x)
  have hinj : Function.Injective fromPref := fun α₁ α₂ h => by
    funext k; have := congrFun h (ord k); simpa [fromPref] using this
  have himg : (InjPrefix v le_rfl).image fromPref ⊆ validEmbeddings t π G r := by
    intro ι hι
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hι
    simp only [InjPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hα
    simp only [validEmbeddings, Finset.mem_filter, Finset.mem_univ, true_and, fromPref]
    refine ⟨hα.1.comp ord.symm.injective, fun h0 => ?_, fun e hu hv => ?_⟩
    · have h0eq : ord.symm ⟨0, h0⟩ = ⟨0, hv_pos⟩ :=
        ord.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext hord0.symm)
      rw [h0eq]; exact hα.2.1 hv_pos
    · have hmem : qEdge t π e ∈ qEdges t π := Finset.mem_image_of_mem _ (Finset.mem_univ e)
      rw [← hspan_eq] at hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      let k : Fin v := ⟨i.val + 1, by omega⟩
      have hadj_k := hα.2.2 k (Nat.succ_pos _)
      change s((ord (par k (Nat.succ_pos _))).1, (ord k).1) =
          s(π (t.parentVert e), π e.succ) at hi
      rw [Sym2.eq_iff] at hi
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hs1 : ord.symm ⟨π (t.parentVert e), hu⟩ = par k (Nat.succ_pos _) :=
          ord.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext h1.symm)
        have hs2 : ord.symm ⟨π e.succ, hv⟩ = k :=
          ord.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext h2.symm)
        rw [hs1, hs2]; exact hadj_k
      · have hs1 : ord.symm ⟨π (t.parentVert e), hu⟩ = k :=
          ord.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext h2.symm)
        have hs2 : ord.symm ⟨π e.succ, hv⟩ = par k (Nat.succ_pos _) :=
          ord.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext h1.symm)
        rw [hs1, hs2]; exact (G.adj_comm _ _).mp hadj_k
  calc (D - v) ^ (v - 1) ≤ (InjPrefix v le_rfl).card := hcount v hv_pos le_rfl
    _ = ((InjPrefix v le_rfl).image fromPref).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (validEmbeddings t π G r).card := Finset.card_le_card himg

/-! ## Expectation of a single `RootedTree` sum and Lemma A.1 (`lem:rooted`) -/

/-- Exact expectation of `t.evalSum G D g r` expressed via `validEmbeddings` and `gaussFactor`. -/
theorem integral_evalSum_eq (t : RootedTree) {n D : ℕ} (hD : 1 ≤ D)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) :
    Integrable (fun g => t.evalSum G D g r) (stdGaussian (Pairs n)) ∧
    ∫ g, t.evalSum G D g r ∂(stdGaussian (Pairs n)) =
      ∑ π ∈ Finset.univ.filter (fun π : Fin (t.m + 1) → Fin (t.m + 1) =>
          IsCanonPart π ∧ IsLoopless t π),
        ((validEmbeddings t π G r).card : ℝ) *
          (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) *
          gaussFactor t π := by
  classical
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hsqrtD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
  -- Step 1: For any single map `φ`, `evalMap G D g φ` is a scalar times a product of powers of `g p`
  have hmap_eval : ∀ φ : Fin (t.m + 1) → Fin n,
      Integrable (fun g => t.evalMap G D g φ) (stdGaussian (Pairs n)) ∧
      ∫ g, t.evalMap G D g φ ∂(stdGaussian (Pairs n)) =
        if (∀ e : Fin t.m, G.Adj (φ (t.parentVert e)) (φ e.succ)) then
          (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t (canonRep φ)
        else 0 := by
    intro φ
    by_cases hadj : ∀ e : Fin t.m, G.Adj (φ (t.parentVert e)) (φ e.succ)
    · simp only [hadj]
      -- Each tree edge maps to an unordered pair in `Pairs n`
      have hne : ∀ e : Fin t.m, φ (t.parentVert e) ≠ φ e.succ := fun e heq =>
        G.loopless.irrefl _ (heq ▸ hadj e)
      let pairOf : Fin t.m → Pairs n := fun e =>
        let u := φ (t.parentVert e); let v := φ e.succ
        if h : u < v then ⟨(u, v), h⟩
        else ⟨(v, u), lt_of_le_of_ne (not_lt.mp h) (hne e).symm⟩
      have hfactor : ∀ g : Pairs n → ℝ,
          t.evalMap G D g φ =
            (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) *
              ∏ p : Pairs n, (g p) ^
                ((Finset.univ.filter fun e : Fin t.m => t.kind e = .W ∧ pairOf e = p).card) := by
        intro g
        unfold RootedTree.evalMap
        have hedge : ∀ e : Fin t.m,
            edgeWeight G D g (t.kind e) (φ (t.parentVert e)) (φ e.succ) =
              match t.kind e with
              | .W => (Real.sqrt D)⁻¹ * g (pairOf e)
              | .B => (D : ℝ)⁻¹ := by
          intro e
          cases hk : t.kind e with
          | B => simp [edgeWeight, walkMatrix, hadj e]
          | W =>
            simp only [edgeWeight, disorderMatrix, hadj e, ↓reduceIte, pairOf]
            by_cases hlt : φ (t.parentVert e) < φ e.succ
            · simp [hlt, div_eq_inv_mul]
            · have hgt : φ e.succ < φ (t.parentVert e) :=
                lt_of_le_of_ne (not_lt.mp hlt) (hne e).symm
              simp [hlt, hgt, div_eq_inv_mul]
        simp_rw [hedge]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : Fin t.m => t.kind e = .W)]
        have hWprod : ∏ e ∈ Finset.univ.filter (fun e : Fin t.m => t.kind e = .W),
            (match t.kind e with | .W => (Real.sqrt D)⁻¹ * g (pairOf e) | .B => (D : ℝ)⁻¹) =
            (Real.sqrt D)⁻¹ ^ totalW t *
              ∏ p : Pairs n, (g p) ^
                ((Finset.univ.filter fun e : Fin t.m => t.kind e = .W ∧ pairOf e = p).card) := by
          have h1 : ∏ e ∈ Finset.univ.filter (fun e : Fin t.m => t.kind e = .W),
              (match t.kind e with | .W => (Real.sqrt D)⁻¹ * g (pairOf e) | .B => (D : ℝ)⁻¹) =
              ∏ e ∈ Finset.univ.filter (fun e : Fin t.m => t.kind e = .W),
                ((Real.sqrt D)⁻¹ * g (pairOf e)) :=
            Finset.prod_congr rfl fun e he => by
              simp [(Finset.mem_filter.mp he).2]
          rw [h1, Finset.prod_mul_distrib, Finset.prod_const]
          congr 1
          rw [← Finset.prod_fiberwise_of_maps_to (g := pairOf)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.prod_congr rfl fun p _ => ?_
          have hcg : ∏ e ∈ (Finset.univ.filter fun e : Fin t.m => t.kind e = .W).filter
              (fun e => pairOf e = p), g (pairOf e) =
              ∏ _e ∈ (Finset.univ.filter fun e : Fin t.m => t.kind e = .W).filter
                (fun e => pairOf e = p), g p :=
            Finset.prod_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
          rw [hcg, Finset.prod_const]
          congr 2; ext e; simp
        have hBprod : ∏ e ∈ Finset.univ.filter (fun e : Fin t.m => ¬ t.kind e = .W),
            (match t.kind e with | .W => (Real.sqrt D)⁻¹ * g (pairOf e) | .B => (D : ℝ)⁻¹) =
            (D : ℝ)⁻¹ ^ totalB t := by
          have hfilt : Finset.univ.filter (fun e : Fin t.m => ¬ t.kind e = .W) =
              Finset.univ.filter (fun e : Fin t.m => t.kind e = .B) := by
            ext e; cases hk : t.kind e <;> simp [hk]
          rw [hfilt]
          have h1 : ∏ e ∈ Finset.univ.filter (fun e : Fin t.m => t.kind e = .B),
              (match t.kind e with | .W => (Real.sqrt D)⁻¹ * g (pairOf e) | .B => (D : ℝ)⁻¹) =
              ∏ _e ∈ Finset.univ.filter (fun e : Fin t.m => t.kind e = .B), (D : ℝ)⁻¹ :=
            Finset.prod_congr rfl fun e he => by simp [(Finset.mem_filter.mp he).2]
          rw [h1, Finset.prod_const]; rfl
        rw [hWprod, hBprod]
        have hDpow : (Real.sqrt D)⁻¹ ^ totalW t * (D : ℝ)⁻¹ ^ totalB t =
            (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hDpos.le, ← Real.rpow_natCast,
            ← Real.rpow_mul hDpos.le, ← Real.rpow_neg_one, ← Real.rpow_natCast,
            ← Real.rpow_mul hDpos.le, ← Real.rpow_add hDpos]
          congr 1; ring
        rw [← hDpow]; ring
      let mPair : Pairs n → ℕ := fun p =>
        (Finset.univ.filter fun e : Fin t.m => t.kind e = .W ∧ pairOf e = p).card
      obtain ⟨hint, heq⟩ := integrable_and_integral_prod_pow_stdGaussian mPair
      refine ⟨?_, ?_⟩
      · simp_rw [hfactor]
        exact hint.const_mul _
      · simp_rw [hfactor]
        rw [integral_const_mul, heq]
        have hpair_eq_iff : ∀ e₁ e₂ : Fin t.m,
            pairOf e₁ = pairOf e₂ ↔ qEdge t (canonRep φ) e₁ = qEdge t (canonRep φ) e₂ := by
          intro e₁ e₂
          have hsym : ∀ e : Fin t.m,
              s((pairOf e).1.1, (pairOf e).1.2) = s(φ (t.parentVert e), φ e.succ) := by
            intro e; dsimp only [pairOf]
            split_ifs
            · rfl
            · exact Sym2.eq_swap
          constructor
          · intro h
            have hs : s(φ (t.parentVert e₁), φ e₁.succ) = s(φ (t.parentVert e₂), φ e₂.succ) := by
              rw [← hsym e₁, ← hsym e₂, h]
            unfold qEdge
            rw [Sym2.eq_iff] at hs ⊢
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨(canonRep_eq_iff φ _ _).mpr h1, (canonRep_eq_iff φ _ _).mpr h2⟩
            · exact Or.inr ⟨(canonRep_eq_iff φ _ _).mpr h1, (canonRep_eq_iff φ _ _).mpr h2⟩
          · intro h
            unfold qEdge at h
            rw [Sym2.eq_iff] at h
            have hs : s((pairOf e₁).1.1, (pairOf e₁).1.2) = s((pairOf e₂).1.1, (pairOf e₂).1.2) := by
              rw [hsym e₁, hsym e₂, Sym2.eq_iff]
              rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨(canonRep_eq_iff φ _ _).mp h1, (canonRep_eq_iff φ _ _).mp h2⟩
              · exact Or.inr ⟨(canonRep_eq_iff φ _ _).mp h1, (canonRep_eq_iff φ _ _).mp h2⟩
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Subtype.ext (Prod.ext h1 h2)
            · exfalso
              have hlt1 := (pairOf e₁).2
              have hlt2 := (pairOf e₂).2
              rw [h1, h2] at hlt1
              exact lt_asymm hlt1 hlt2
        let imgP : Finset (Pairs n) := Finset.univ.image pairOf
        have hzero_out : ∀ p : Pairs n, p ∉ imgP → mPair p = 0 := by
          intro p hp
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e _ ⟨_, hpe⟩ => ?_)
          exact hp (hpe ▸ Finset.mem_image_of_mem pairOf (Finset.mem_univ e))
        rw [← Finset.prod_subset (Finset.subset_univ imgP) (fun p _ hp => by
          change stdGaussMoment (mPair p) = 1
          rw [hzero_out p hp, stdGaussMoment_zero])]
        rw [ite_eq_left (fun _ => trivial)]
        congr 1
        unfold gaussFactor
        have himgP_ex : ∀ p ∈ imgP, ∃ e : Fin t.m, pairOf e = p := by
          intro p hp
          obtain ⟨e, _, he⟩ := Finset.mem_image.mp hp
          exact ⟨e, he⟩
        refine Finset.prod_bij (M := ℝ)
          (fun p hp => qEdge t (canonRep φ) (himgP_ex p hp).choose) ?_ ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_image.mpr ⟨(himgP_ex p hp).choose, Finset.mem_univ _, rfl⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have he₁ := (himgP_ex p₁ hp₁).choose_spec
          have he₂ := (himgP_ex p₂ hp₂).choose_spec
          rw [← he₁, ← he₂]
          exact (hpair_eq_iff _ _).mpr heq
        · intro q hq
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hq
          have hmem : pairOf e ∈ imgP := Finset.mem_image_of_mem pairOf (Finset.mem_univ e)
          refine ⟨pairOf e, hmem, ?_⟩
          have he' := (himgP_ex (pairOf e) hmem).choose_spec
          exact (hpair_eq_iff _ _).mp he'
        · intro p hp
          change stdGaussMoment (mPair p) = stdGaussMoment _
          congr 1
          unfold mPair wMult
          congr 1
          ext e
          have he_spec := (himgP_ex p hp).choose_spec
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨hk, heq⟩ <;> refine ⟨hk, ?_⟩
          · exact (hpair_eq_iff _ _).mp (heq.trans he_spec.symm)
          · exact ((hpair_eq_iff _ _).mpr heq).trans he_spec
    · simp only [hadj, ↓reduceIte]
      push Not at hadj
      obtain ⟨e₀, he₀⟩ := hadj
      have hzero : ∀ g : Pairs n → ℝ, t.evalMap G D g φ = 0 := by
        intro g
        unfold RootedTree.evalMap
        refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
        cases t.kind e₀ <;> simp [edgeWeight, disorderMatrix, walkMatrix, he₀]
      simp_rw [hzero]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  -- Step 2: Sum over `φ` and group by `canonRep φ`
  refine ⟨?_, ?_⟩
  · unfold RootedTree.evalSum
    exact integrable_finsetSum _ fun φ _ => (hmap_eval φ).1
  · unfold RootedTree.evalSum
    rw [integral_finsetSum _ fun φ _ => (hmap_eval φ).1]
    simp_rw [fun φ => (hmap_eval φ).2]
    let validMaps := Finset.univ.filter fun φ : Fin (t.m + 1) → Fin n =>
      φ 0 = r ∧ ∀ e : Fin t.m, G.Adj (φ (t.parentVert e)) (φ e.succ)
    have hfilt_eq : ∑ φ ∈ Finset.univ.filter (fun φ : Fin (t.m + 1) → Fin n => φ 0 = r),
        (if ∀ e : Fin t.m, G.Adj (φ (t.parentVert e)) (φ e.succ) then
          (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t (canonRep φ)
        else 0) =
        ∑ φ ∈ validMaps,
          (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t (canonRep φ) := by
      rw [← Finset.sum_filter]
      congr 1; ext φ; simp [validMaps]
    rw [hfilt_eq]
    -- Group `validMaps` by `π = canonRep φ`
    let goodParts := Finset.univ.filter fun π : Fin (t.m + 1) → Fin (t.m + 1) =>
      IsCanonPart π ∧ IsLoopless t π
    have hmaps_to : ∀ φ ∈ validMaps, canonRep φ ∈ goodParts := by
      intro φ hφ
      simp only [validMaps, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
      simp only [goodParts, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨canonRep_idem φ, canonRep_zero φ, fun x y hy => ?_⟩, fun e heq => ?_⟩
      · have hφxy : φ y = φ x := (canonRep_eq_iff φ y x).mp hy
        exact Finset.min'_le _ y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφxy⟩)
      · have hφeq := (canonRep_eq_iff φ _ _).mp heq
        exact G.loopless.irrefl _ (hφeq ▸ hφ.2 e)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_to]
    refine Finset.sum_congr rfl fun π hπ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have hconst : ∑ φ ∈ validMaps.filter (fun φ => canonRep φ = π),
        (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t (canonRep φ) =
        ((validMaps.filter (fun φ => canonRep φ = π)).card : ℝ) *
          (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π := by
      have h1 : ∀ φ ∈ validMaps.filter (fun φ => canonRep φ = π),
          (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t (canonRep φ) =
          (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π := by
        intro φ hφ; rw [(Finset.mem_filter.mp hφ).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hconst]
    -- Bijection between `validMaps.filter (canonRep · = π)` and `validEmbeddings t π G r`
    suffices hcard : (validMaps.filter (fun φ => canonRep φ = π)).card =
        (validEmbeddings t π G r).card by
      rw [hcard]
    refine Finset.card_bij (fun φ _ => fun x : partReps π => φ x.1) ?_ ?_ ?_
    · intro φ hφ
      simp only [validMaps, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
      obtain ⟨⟨hφ0, hφadj⟩, hπeq⟩ := hφ
      simp only [validEmbeddings, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · intro x y heq
        have hx : π x.1 = x.1 := (Finset.mem_filter.mp x.2).2
        have hy : π y.1 = y.1 := (Finset.mem_filter.mp y.2).2
        have hceq : canonRep φ x.1 = canonRep φ y.1 := (canonRep_eq_iff φ x.1 y.1).mpr heq
        rw [hπeq] at hceq
        exact Subtype.ext (by rwa [hx, hy] at hceq)
      · intro _; exact hφ0
      · intro e hu hv
        have h1 : φ (π (t.parentVert e)) = φ (t.parentVert e) := by
          rw [← hπeq]; exact canonRep_apply_eq φ _
        have h2 : φ (π e.succ) = φ e.succ := by
          rw [← hπeq]; exact canonRep_apply_eq φ _
        rw [h1, h2]; exact hφadj e
    · intro φ₁ hφ₁ φ₂ hφ₂ heq
      simp only [Finset.mem_filter] at hφ₁ hφ₂
      funext x
      have hxR : π x ∈ partReps π := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.1.1 x⟩
      have h1 : φ₁ x = φ₁ (π x) := by rw [← hφ₁.2]; exact (canonRep_apply_eq φ₁ x).symm
      have h2 : φ₂ x = φ₂ (π x) := by rw [← hφ₂.2]; exact (canonRep_apply_eq φ₂ x).symm
      rw [h1, h2]
      exact congrFun heq ⟨π x, hxR⟩
    · intro ι hι
      simp only [validEmbeddings, Finset.mem_filter, Finset.mem_univ, true_and] at hι
      obtain ⟨hιinj, hι0, hιadj⟩ := hι
      let φ : Fin (t.m + 1) → Fin n := fun x =>
        ι ⟨π x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.1.1 x⟩⟩
      refine ⟨φ, ?_, ?_⟩
      · simp only [validMaps, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have h0mem : (0 : Fin (t.m + 1)) ∈ partReps π :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.1.2.1⟩
          have hsub : (⟨π 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.1.1 0⟩⟩ : partReps π) =
              ⟨0, h0mem⟩ := Subtype.ext hπ.1.2.1
          change ι _ = r
          rw [hsub]; exact hι0 h0mem
        · intro e
          exact hιadj e _ _
        · funext x
          apply le_antisymm
          · unfold canonRep
            refine Finset.min'_le _ (π x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
            simp only [φ]
            congr 1; exact Subtype.ext (hπ.1.1 x)
          · unfold canonRep
            refine Finset.le_min' _ _ _ fun y hy => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at hy
            have hsub := hιinj hy
            have hπeq : π y = π x := congrArg Subtype.val hsub
            exact hπ.1.2.2 x y hπeq
      · funext x
        have hx : π x.1 = x.1 := (Finset.mem_filter.mp x.2).2
        simp [φ, hx]

/-! ## Uniform `O(D^{-1})` difference from the `D`-hypercube and uniform moment bounds -/

/-- Bernoulli's inequality in `(1 - x)^k ≥ 1 - k x` form for `0 ≤ x ≤ 1`. -/
theorem one_sub_pow_ge_one_sub_mul {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    nlinarith

/-- Per-partition asymptotic bound for a single `RootedTree` `t` and a canonical loopless
partition `π`:
1. the contribution on any simple `D`-regular graph (`D ≥ 1`) is uniformly bounded by
   `|gaussFactor t π|`;
2. its difference from the `D`-hypercube contribution is at most `C / D`, where `C` depends only
   on `t` and `π`. -/
theorem partition_term_bounds (t : RootedTree) (π : Fin (t.m + 1) → Fin (t.m + 1))
    (hπ : IsCanonPart π) (hloop : IsLoopless t π) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ D → G.IsRegularOfDegree D → ∀ r : Fin n,
        |((validEmbeddings t π G r).card : ℝ) *
          (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π| ≤
            |gaussFactor t π| ∧
        |((validEmbeddings t π G r).card : ℝ) *
            (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π -
          ((validEmbeddings t π (hypercubeGraph D) ⟨0, pow_pos (by norm_num) D⟩).card : ℝ) *
            (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π| ≤
          C / (D : ℝ) := by
  by_cases hgf : gaussFactor t π = 0
  · refine ⟨0, le_rfl, fun D n G _ _ _ r => ?_⟩
    simp [hgf]
  · have heven := even_wMult_of_gaussFactor_ne_zero t π hgf
    obtain ⟨hWeven, he_le⟩ := card_qEdges_le t π heven
    have hv_le_e := card_partReps_sub_one_le_qEdges t π hπ
    set v := (partReps π).card
    set expN := totalW t / 2 + totalB t
    have hexp_eq : ((totalW t : ℝ) / 2 + (totalB t : ℝ)) = (expN : ℝ) := by
      obtain ⟨aHalf, ha⟩ := hWeven
      have h1 : totalW t / 2 = aHalf := by omega
      have h2 : (totalW t : ℝ) / 2 = (aHalf : ℝ) := by
        rw [ha]; push_cast; ring
      simp only [expN, h1, Nat.cast_add, h2]
    have hv_le_exp : v - 1 ≤ expN := le_trans hv_le_e he_le
    -- Upper bound on `validCount / D^expN` for any simple `D`-regular graph
    have hupper : ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ D → G.IsRegularOfDegree D → ∀ r : Fin n,
        ((validEmbeddings t π G r).card : ℝ) * (D : ℝ) ^ (-(expN : ℝ)) ≤
          (D : ℝ) ^ ((v - 1 : ℕ) : ℝ) * (D : ℝ) ^ (-(expN : ℝ)) := by
      intro D n G _ hD hreg r
      have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
      have hcard := card_validEmbeddings_le t π hπ G hreg r
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hDpos.le _)
      rw [Real.rpow_natCast]
      exact_mod_cast hcard
    have hpow_le_one : ∀ (D : ℕ), 1 ≤ D →
        (D : ℝ) ^ ((v - 1 : ℕ) : ℝ) * (D : ℝ) ^ (-(expN : ℝ)) ≤ 1 := by
      intro D hD
      have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
      have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
      rw [← Real.rpow_add hDpos]
      have hneg : ((v - 1 : ℕ) : ℝ) + -(expN : ℝ) ≤ 0 := by
        have : ((v - 1 : ℕ) : ℝ) ≤ (expN : ℝ) := by exact_mod_cast hv_le_exp
        linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos hD1 hneg
    by_cases hlt : v - 1 < expN
    · -- Strict inequality case: `v - 1 + 1 ≤ expN`, so ratio `≤ 1 / D`
      refine ⟨2 * |gaussFactor t π|, by positivity, fun D n G _ hD hreg r => ?_⟩
      have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
      have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
      have hpow_inv : (D : ℝ) ^ ((v - 1 : ℕ) : ℝ) * (D : ℝ) ^ (-(expN : ℝ)) ≤ (D : ℝ)⁻¹ := by
        rw [← Real.rpow_add hDpos, ← Real.rpow_neg_one]
        refine Real.rpow_le_rpow_of_exponent_le hD1 ?_
        have : ((v - 1 : ℕ) : ℝ) + 1 ≤ (expN : ℝ) := by exact_mod_cast hlt
        linarith
      have hterm_le : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
          H.IsRegularOfDegree D → ∀ u : Fin m,
          |((validEmbeddings t π H u).card : ℝ) *
            (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π| ≤
            |gaussFactor t π| / (D : ℝ) := by
        intro m H _ hH u
        rw [hexp_eq, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Real.rpow_nonneg hDpos.le _)]
        calc ((validEmbeddings t π H u).card : ℝ) * (D : ℝ) ^ (-(expN : ℝ)) * |gaussFactor t π|
            ≤ (D : ℝ)⁻¹ * |gaussFactor t π| :=
              mul_le_mul_of_nonneg_right ((hupper D m H hD hH u).trans hpow_inv) (abs_nonneg _)
          _ = |gaussFactor t π| / (D : ℝ) := by rw [div_eq_inv_mul]
      have hG_bd := hterm_le n G hreg r
      have hQ_bd := hterm_le (2 ^ D) (hypercubeGraph D) (hypercubeGraph_isRegularOfDegree D)
        ⟨0, pow_pos (by norm_num) D⟩
      refine ⟨?_, ?_⟩
      · calc |((validEmbeddings t π G r).card : ℝ) *
              (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π|
            ≤ |gaussFactor t π| / (D : ℝ) := hG_bd
          _ ≤ |gaussFactor t π| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hD1
          _ = |gaussFactor t π| := div_one _
      · calc |((validEmbeddings t π G r).card : ℝ) *
                (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π -
              ((validEmbeddings t π (hypercubeGraph D) ⟨0, pow_pos (by norm_num) D⟩).card : ℝ) *
                (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π|
            ≤ |((validEmbeddings t π G r).card : ℝ) *
                (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π| +
              |((validEmbeddings t π (hypercubeGraph D) ⟨0, pow_pos (by norm_num) D⟩).card : ℝ) *
                (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π| :=
              abs_sub _ _
          _ ≤ |gaussFactor t π| / (D : ℝ) + |gaussFactor t π| / (D : ℝ) :=
              add_le_add hG_bd hQ_bd
          _ = 2 * |gaussFactor t π| / (D : ℝ) := by ring
    · -- Equality case: `v - 1 = e = expN`, so the quotient is a tree!
      have heq_exp : expN = v - 1 := by omega
      have htree : (qEdges t π).card = v - 1 := by omega
      refine ⟨((v : ℝ) ^ 2 + (v : ℝ)) * |gaussFactor t π|, by positivity,
        fun D n G _ hD hreg r => ?_⟩
      have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
      -- First: uniform bound `≤ |gaussFactor t π|`
      have hunif : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
          H.IsRegularOfDegree D → ∀ u : Fin m,
          0 ≤ ((validEmbeddings t π H u).card : ℝ) * (D : ℝ) ^ (-(expN : ℝ)) ∧
          ((validEmbeddings t π H u).card : ℝ) * (D : ℝ) ^ (-(expN : ℝ)) ≤ 1 := by
        intro m H _ hH u
        exact ⟨mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hDpos.le _),
          (hupper D m H hD hH u).trans (hpow_le_one D hD)⟩
      refine ⟨?_, ?_⟩
      · rw [hexp_eq, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Real.rpow_nonneg hDpos.le _)]
        calc ((validEmbeddings t π G r).card : ℝ) * (D : ℝ) ^ (-(expN : ℝ)) * |gaussFactor t π|
            ≤ 1 * |gaussFactor t π| :=
              mul_le_mul_of_nonneg_right (hunif n G hreg r).2 (abs_nonneg _)
          _ = |gaussFactor t π| := one_mul _
      · -- Difference from hypercube: if `D ≤ v`, both terms are in `[0, 1]` so diff `≤ 1 ≤ v / D`;
        -- if `v < D`, both ratios lie in `[1 - v²/D, 1]` so diff `≤ v² / D`!
        rw [hexp_eq, ← sub_mul, abs_mul]
        by_cases hDv : D ≤ v
        · have h1 : |((validEmbeddings t π G r).card : ℝ) * (D : ℝ) ^ (-(expN : ℝ)) -
              ((validEmbeddings t π (hypercubeGraph D) ⟨0, pow_pos (by norm_num) D⟩).card : ℝ) *
                (D : ℝ) ^ (-(expN : ℝ))| ≤ 1 := by
            have hG := hunif n G hreg r
            have hQ := hunif (2 ^ D) (hypercubeGraph D) (hypercubeGraph_isRegularOfDegree D)
              ⟨0, pow_pos (by norm_num) D⟩
            rw [abs_le]; constructor <;> linarith
          have h1le : (1 : ℝ) ≤ ((v : ℝ) ^ 2 + (v : ℝ)) / (D : ℝ) := by
            rw [le_div_iff₀ hDpos, one_mul]
            have hDvR : (D : ℝ) ≤ v := by exact_mod_cast hDv
            nlinarith [sq_nonneg (v : ℝ)]
          calc |((validEmbeddings t π G r).card : ℝ) * (D : ℝ) ^ (-(expN : ℝ)) -
                ((validEmbeddings t π (hypercubeGraph D) ⟨0, pow_pos (by norm_num) D⟩).card : ℝ) *
                  (D : ℝ) ^ (-(expN : ℝ))| * |gaussFactor t π|
              ≤ (((v : ℝ) ^ 2 + (v : ℝ)) / (D : ℝ)) * |gaussFactor t π| :=
                mul_le_mul_of_nonneg_right (h1.trans h1le) (abs_nonneg _)
            _ = (((v : ℝ) ^ 2 + (v : ℝ)) * |gaussFactor t π|) / (D : ℝ) := by ring
        · have hvD : v ≤ D := by omega
          have hlower : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
              H.IsRegularOfDegree D → ∀ u : Fin m,
              1 - (v : ℝ) ^ 2 / (D : ℝ) ≤
                ((validEmbeddings t π H u).card : ℝ) * (D : ℝ) ^ (-(expN : ℝ)) := by
            intro m H _ hH u
            have hge := card_validEmbeddings_ge_of_tree t π hπ hloop htree H hH u
            have hgeR : (((D - v : ℕ) : ℝ) ^ (v - 1)) ≤ ((validEmbeddings t π H u).card : ℝ) := by
              exact_mod_cast hge
            have hsub : ((D - v : ℕ) : ℝ) = (D : ℝ) - (v : ℝ) := Nat.cast_sub hvD
            have hdiv_eq : ((D : ℝ) - (v : ℝ)) ^ (v - 1) * (D : ℝ) ^ (-(expN : ℝ)) =
                (1 - (v : ℝ) / (D : ℝ)) ^ (v - 1) := by
              rw [heq_exp, Real.rpow_neg hDpos.le, Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]
              congr 1; field_simp
            have hx0 : 0 ≤ (v : ℝ) / (D : ℝ) := by positivity
            have hx1 : (v : ℝ) / (D : ℝ) ≤ 1 :=
              (div_le_one hDpos).mpr (by exact_mod_cast hvD)
            have hbern := one_sub_pow_ge_one_sub_mul hx0 hx1 (v - 1)
            have hvm : ((v - 1 : ℕ) : ℝ) * ((v : ℝ) / (D : ℝ)) ≤ (v : ℝ) ^ 2 / (D : ℝ) := by
              have hle : ((v - 1 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast Nat.sub_le v 1
              calc ((v - 1 : ℕ) : ℝ) * ((v : ℝ) / (D : ℝ))
                  ≤ (v : ℝ) * ((v : ℝ) / (D : ℝ)) := mul_le_mul_of_nonneg_right hle hx0
                _ = (v : ℝ) ^ 2 / (D : ℝ) := by ring
            calc 1 - (v : ℝ) ^ 2 / (D : ℝ)
                ≤ 1 - ((v - 1 : ℕ) : ℝ) * ((v : ℝ) / (D : ℝ)) := by linarith
              _ ≤ (1 - (v : ℝ) / (D : ℝ)) ^ (v - 1) := hbern
              _ = ((D - v : ℕ) : ℝ) ^ (v - 1) * (D : ℝ) ^ (-(expN : ℝ)) := by
                  rw [hsub, hdiv_eq]
              _ ≤ ((validEmbeddings t π H u).card : ℝ) * (D : ℝ) ^ (-(expN : ℝ)) :=
                  mul_le_mul_of_nonneg_right hgeR (Real.rpow_nonneg hDpos.le _)
          have hGl := hlower n G hreg r
          have hGu := (hunif n G hreg r).2
          have hQl := hlower (2 ^ D) (hypercubeGraph D) (hypercubeGraph_isRegularOfDegree D)
            ⟨0, pow_pos (by norm_num) D⟩
          have hQu := (hunif (2 ^ D) (hypercubeGraph D) (hypercubeGraph_isRegularOfDegree D)
            ⟨0, pow_pos (by norm_num) D⟩).2
          have hdiff : |((validEmbeddings t π G r).card : ℝ) * (D : ℝ) ^ (-(expN : ℝ)) -
              ((validEmbeddings t π (hypercubeGraph D) ⟨0, pow_pos (by norm_num) D⟩).card : ℝ) *
                (D : ℝ) ^ (-(expN : ℝ))| ≤ (v : ℝ) ^ 2 / (D : ℝ) := by
            rw [abs_le]; constructor <;> linarith
          have hle_big : (v : ℝ) ^ 2 / (D : ℝ) ≤ ((v : ℝ) ^ 2 + (v : ℝ)) / (D : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) v]) hDpos.le
          calc |((validEmbeddings t π G r).card : ℝ) * (D : ℝ) ^ (-(expN : ℝ)) -
                ((validEmbeddings t π (hypercubeGraph D) ⟨0, pow_pos (by norm_num) D⟩).card : ℝ) *
                  (D : ℝ) ^ (-(expN : ℝ))| * |gaussFactor t π|
              ≤ (((v : ℝ) ^ 2 + (v : ℝ)) / (D : ℝ)) * |gaussFactor t π| :=
                mul_le_mul_of_nonneg_right (hdiff.trans hle_big) (abs_nonneg _)
            _ = (((v : ℝ) ^ 2 + (v : ℝ)) * |gaussFactor t π|) / (D : ℝ) := by ring

/-- Lemma A.1 for a single `RootedTree`: uniform `O(D^{-1})` difference from the `D`-hypercube
and uniform bounded expectation. -/
theorem lemma_A_1_tree (t : RootedTree) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ D → G.IsRegularOfDegree D → ∀ r : Fin n,
        |∫ g, t.evalSum G D g r ∂(stdGaussian (Pairs n))| ≤ C ∧
        |∫ g, t.evalSum G D g r ∂(stdGaussian (Pairs n)) -
          ∫ g, t.evalSum (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩
            ∂(stdGaussian (Pairs (2 ^ D)))| ≤ C / (D : ℝ) := by
  classical
  let goodParts := Finset.univ.filter fun π : Fin (t.m + 1) → Fin (t.m + 1) =>
    IsCanonPart π ∧ IsLoopless t π
  let Cpart : (π : Fin (t.m + 1) → Fin (t.m + 1)) → ℝ := fun π =>
    if h : IsCanonPart π ∧ IsLoopless t π then
      (partition_term_bounds t π h.1 h.2).choose
    else 0
  let C : ℝ := ∑ π ∈ goodParts, (|gaussFactor t π| + Cpart π)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun π hπ => by
    have h := (Finset.mem_filter.mp hπ).2
    have hCp : 0 ≤ Cpart π := by
      simp only [Cpart, h]
      exact (partition_term_bounds t π h.1 h.2).choose_spec.1
    linarith [abs_nonneg (gaussFactor t π)]
  refine ⟨C, hC0, fun D n G _ hD hreg r => ?_⟩
  rw [(integral_evalSum_eq t hD G r).2,
    (integral_evalSum_eq t hD (hypercubeGraph D) ⟨0, pow_pos (by norm_num) D⟩).2]
  constructor
  · calc |∑ π ∈ goodParts, ((validEmbeddings t π G r).card : ℝ) *
            (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π|
        ≤ ∑ π ∈ goodParts, |((validEmbeddings t π G r).card : ℝ) *
            (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ π ∈ goodParts, (|gaussFactor t π| + Cpart π) := by
          refine Finset.sum_le_sum fun π hπ => ?_
          have h := (Finset.mem_filter.mp hπ).2
          have hspec := (partition_term_bounds t π h.1 h.2).choose_spec
          have h1 := (hspec.2 D n G hD hreg r).1
          have hCp : 0 ≤ Cpart π := by simp only [Cpart, h]; exact hspec.1
          linarith
  · rw [← Finset.sum_sub_distrib]
    calc |∑ π ∈ goodParts, (((validEmbeddings t π G r).card : ℝ) *
            (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π -
          ((validEmbeddings t π (hypercubeGraph D) ⟨0, pow_pos (by norm_num) D⟩).card : ℝ) *
            (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π)|
        ≤ ∑ π ∈ goodParts, |((validEmbeddings t π G r).card : ℝ) *
            (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π -
          ((validEmbeddings t π (hypercubeGraph D) ⟨0, pow_pos (by norm_num) D⟩).card : ℝ) *
            (D : ℝ) ^ (-((totalW t : ℝ) / 2 + (totalB t : ℝ))) * gaussFactor t π| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ π ∈ goodParts, Cpart π / (D : ℝ) := by
          refine Finset.sum_le_sum fun π hπ => ?_
          have h := (Finset.mem_filter.mp hπ).2
          have hspec := (partition_term_bounds t π h.1 h.2).choose_spec
          have h2 := (hspec.2 D n G hD hreg r).2
          have hCp : Cpart π = (partition_term_bounds t π h.1 h.2).choose := by
            unfold Cpart
            split_ifs
            rfl
          rw [hCp]
          exact h2
      _ ≤ ∑ π ∈ goodParts, (|gaussFactor t π| + Cpart π) / (D : ℝ) := by
          refine Finset.sum_le_sum fun π _ => ?_
          have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
          exact div_le_div_of_nonneg_right (by linarith [abs_nonneg (gaussFactor t π)]) hDpos.le
      _ = C / (D : ℝ) := by rw [← Finset.sum_div]

/-- Every `HistTerm` is integrable under `stdGaussian (Pairs n)` (for `D ≥ 1`). -/
theorem HistTerm.integrable (e : HistTerm) {n D : ℕ} (hD : 1 ≤ D)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) :
    Integrable (fun g => e.eval G D g r) (stdGaussian (Pairs n)) := by
  have heq : (fun g => e.eval G D g r) =
      fun g => (e.expand.map fun p => p.1 * p.2.evalSum G D g r).sum := by
    funext g; exact e.eval_eq_expand G D g r
  rw [heq]
  induction e.expand with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((integral_evalSum_eq hd.2 hD G r).1.const_mul hd.1).add ih

/-- Lemma A.1 (`lem:rooted`, expectation comparison and uniform bound): for every polynomial
history term `e : HistTerm`, its expectation at any vertex `r` of any simple `D`-regular graph
(`D ≥ 1`) is uniformly bounded and differs from its `D`-hypercube counterpart by `O(D^{-1})`,
uniformly in `G`, `n`, and `r`. -/
theorem lemma_A_1_diff (e : HistTerm) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ D → G.IsRegularOfDegree D → ∀ r : Fin n,
        |∫ g, e.eval G D g r ∂(stdGaussian (Pairs n))| ≤ C ∧
        |∫ g, e.eval G D g r ∂(stdGaussian (Pairs n)) -
          ∫ g, e.eval (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩
            ∂(stdGaussian (Pairs (2 ^ D)))| ≤ C / (D : ℝ) := by
  have hint_list : ∀ (l : List (ℝ × RootedTree)) (D m : ℕ) (H : SimpleGraph (Fin m))
      [DecidableRel H.Adj], 1 ≤ D → ∀ u : Fin m,
      ∫ g, (l.map fun p => p.1 * p.2.evalSum H D g u).sum ∂(stdGaussian (Pairs m)) =
        (l.map fun p => p.1 * ∫ g, p.2.evalSum H D g u ∂(stdGaussian (Pairs m))).sum := by
    intro l D m H _ hD u
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : Integrable (fun g => hd.1 * hd.2.evalSum H D g u) (stdGaussian (Pairs m)) :=
        (integral_evalSum_eq hd.2 hD H u).1.const_mul hd.1
      have h2 : Integrable (fun g => (tl.map fun p => p.1 * p.2.evalSum H D g u).sum)
          (stdGaussian (Pairs m)) := by
        clear ih h1
        induction tl with
        | nil => simp
        | cons a b ihb =>
          simp only [List.map_cons, List.sum_cons]
          exact ((integral_evalSum_eq a.2 hD H u).1.const_mul a.1).add ihb
      rw [integral_add h1 h2, integral_const_mul, ih]
  let C : ℝ := (e.expand.map fun p => |p.1| * (lemma_A_1_tree p.2).choose).sum
  have hC0 : 0 ≤ C := by
    change 0 ≤ (e.expand.map fun p => |p.1| * (lemma_A_1_tree p.2).choose).sum
    refine List.sum_nonneg ?_
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (abs_nonneg _) (lemma_A_1_tree p.2).choose_spec.1
  refine ⟨C, hC0, fun D n G _ hD hreg r => ?_⟩
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  simp_rw [HistTerm.eval_eq_expand]
  rw [hint_list e.expand D n G hD r,
    hint_list e.expand D (2 ^ D) (hypercubeGraph D) hD ⟨0, pow_pos (by norm_num) D⟩]
  have hbound : ∀ (l : List (ℝ × RootedTree)),
      |(l.map fun p => p.1 * ∫ g, p.2.evalSum G D g r ∂(stdGaussian (Pairs n))).sum| ≤
        (l.map fun p => |p.1| * (lemma_A_1_tree p.2).choose).sum ∧
      |(l.map fun p => p.1 * ∫ g, p.2.evalSum G D g r ∂(stdGaussian (Pairs n))).sum -
        (l.map fun p => p.1 * ∫ g, p.2.evalSum (hypercubeGraph D) D g
          ⟨0, pow_pos (by norm_num) D⟩ ∂(stdGaussian (Pairs (2 ^ D)))).sum| ≤
        (l.map fun p => |p.1| * (lemma_A_1_tree p.2).choose).sum / (D : ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hspec := (lemma_A_1_tree hd.2).choose_spec.2 D n G hD hreg r
      constructor
      · calc |hd.1 * ∫ g, hd.2.evalSum G D g r ∂(stdGaussian (Pairs n)) + _|
            ≤ |hd.1 * ∫ g, hd.2.evalSum G D g r ∂(stdGaussian (Pairs n))| + |_| := abs_add_le _ _
          _ ≤ |hd.1| * (lemma_A_1_tree hd.2).choose + _ := by
              rw [abs_mul]
              exact add_le_add (mul_le_mul_of_nonneg_left hspec.1 (abs_nonneg _)) ih.1
      · have hsplit :
            (hd.1 * ∫ g, hd.2.evalSum G D g r ∂(stdGaussian (Pairs n)) +
              (tl.map fun p => p.1 * ∫ g, p.2.evalSum G D g r ∂(stdGaussian (Pairs n))).sum) -
            (hd.1 * ∫ g, hd.2.evalSum (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩
                ∂(stdGaussian (Pairs (2 ^ D))) +
              (tl.map fun p => p.1 * ∫ g, p.2.evalSum (hypercubeGraph D) D g
                ⟨0, pow_pos (by norm_num) D⟩ ∂(stdGaussian (Pairs (2 ^ D)))).sum) =
            hd.1 * (∫ g, hd.2.evalSum G D g r ∂(stdGaussian (Pairs n)) -
              ∫ g, hd.2.evalSum (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩
                ∂(stdGaussian (Pairs (2 ^ D)))) +
            ((tl.map fun p => p.1 * ∫ g, p.2.evalSum G D g r ∂(stdGaussian (Pairs n))).sum -
              (tl.map fun p => p.1 * ∫ g, p.2.evalSum (hypercubeGraph D) D g
                ⟨0, pow_pos (by norm_num) D⟩ ∂(stdGaussian (Pairs (2 ^ D)))).sum) := by ring
        rw [hsplit, add_div]
        calc |hd.1 * _ + _|
            ≤ |hd.1 * _| + |_| := abs_add_le _ _
          _ ≤ |hd.1| * ((lemma_A_1_tree hd.2).choose / (D : ℝ)) +
              (tl.map fun p => |p.1| * (lemma_A_1_tree p.2).choose).sum / (D : ℝ) := by
              rw [abs_mul]
              exact add_le_add (mul_le_mul_of_nonneg_left hspec.2 (abs_nonneg _)) ih.2
          _ = |hd.1| * (lemma_A_1_tree hd.2).choose / (D : ℝ) +
              (tl.map fun p => |p.1| * (lemma_A_1_tree p.2).choose).sum / (D : ℝ) := by ring
  exact hbound e.expand

/-- Lemma A.1 (`lem:rooted`, uniform absolute moment bounds): for every `e : HistTerm` and
`p : ℕ`, `E[|e.eval G D g r|^p]` is uniformly bounded over all simple `D`-regular graphs (`D ≥ 1`)
and roots `r`. -/
theorem lemma_A_1_moments (e : HistTerm) (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        1 ≤ D → G.IsRegularOfDegree D → ∀ r : Fin n,
        Integrable (fun g => |e.eval G D g r| ^ p) (stdGaussian (Pairs n)) ∧
        ∫ g, |e.eval G D g r| ^ p ∂(stdGaussian (Pairs n)) ≤ M := by
  obtain ⟨C, hC0, hC⟩ := lemma_A_1_diff (e.pow (2 * p))
  refine ⟨1 + C, by linarith, fun D n G _ hD hreg r => ?_⟩
  have hcont : Continuous (fun g : Pairs n → ℝ => e.eval G D g r) := by
    clear C hC0 hC
    induction e generalizing r with
    | const c => exact continuous_const
    | add e₁ e₂ ih₁ ih₂ => exact (ih₁ r).add (ih₂ r)
    | mul e₁ e₂ ih₁ ih₂ => exact (ih₁ r).mul (ih₂ r)
    | mulW e ih =>
      refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ (ih j)
      unfold disorderMatrix
      split_ifs
      · exact (continuous_apply _).div_const _
      · exact (continuous_apply _).div_const _
      · exact continuous_const
      · exact continuous_const
    | mulB e ih =>
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (ih j)
  have hpow_int : Integrable (fun g => (e.eval G D g r) ^ (2 * p)) (stdGaussian (Pairs n)) := by
    have h1 := (e.pow (2 * p)).integrable hD G r
    simpa [HistTerm.eval_pow] using h1
  have hdom : ∀ g : Pairs n → ℝ, |e.eval G D g r| ^ p ≤ 1 + (e.eval G D g r) ^ (2 * p) := by
    intro g
    set x := |e.eval G D g r| ^ p
    have hx0 : 0 ≤ x := by positivity
    have hxsq : x ^ 2 = (e.eval G D g r) ^ (2 * p) := by
      simp only [x, ← pow_mul, mul_comm p 2]
      rw [pow_mul, sq_abs, ← pow_mul]
    nlinarith [sq_nonneg (x - 1)]
  have hint : Integrable (fun g => |e.eval G D g r| ^ p) (stdGaussian (Pairs n)) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hpow_int)
      (hcont.abs.pow p).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdom g
  refine ⟨hint, ?_⟩
  have h1 : ∫ g, |e.eval G D g r| ^ p ∂(stdGaussian (Pairs n)) ≤
      ∫ g, (1 + (e.eval G D g r) ^ (2 * p)) ∂(stdGaussian (Pairs n)) :=
    integral_mono hint ((integrable_const (1 : ℝ)).add hpow_int) hdom
  have h2 : ∫ g, (1 + (e.eval G D g r) ^ (2 * p)) ∂(stdGaussian (Pairs n)) =
      1 + ∫ g, (e.pow (2 * p)).eval G D g r ∂(stdGaussian (Pairs n)) := by
    rw [integral_add (integrable_const 1) hpow_int, integral_const]
    simp only [probReal_univ, one_smul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun g => (HistTerm.eval_pow G D g r e (2 * p)).symm)
  have h3 := (hC D n G hD hreg r).1
  linarith [le_abs_self (∫ g, (e.pow (2 * p)).eval G D g r ∂(stdGaussian (Pairs n)))]

end SpinGlassHighDim
