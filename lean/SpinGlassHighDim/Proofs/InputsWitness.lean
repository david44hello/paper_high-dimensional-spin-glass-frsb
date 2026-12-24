-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import Mathlib.Data.Nat.Bitwise

/-!
# Basic properties of the regular-graph objects and joint consistency witness

This file establishes:
* `hypercubeGraph_isRegularOfDegree`: `hypercubeGraph D` is a simple `D`-regular graph on `2^D`
  vertices;
* `disorderMatrix_isSymm`, `disorderMatrix_diag`, and `tapEnergy_quad_eq_pairs`: the normalized
  disorder matrix is symmetric with zero diagonal and its quadratic form `(1/2) m^T W m` matches
  the edge-sum Hamiltonian `∑_{i<j} √(B_{ij}) g_{ij} m_i m_j`;
* `HistTerm.eval_ofMvPoly`: evaluating `HistTerm.ofMvPoly P u` equals `MvPolynomial.eval`;
* `ea_published_inputs_consistent`: a kernel-checked witness showing that all clauses of
  `EAPublishedInputsGen` are jointly consistent.
-/

@[expose] public section

namespace SpinGlassHighDim

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## Hypercube regularity -/

/-- Flipping bit `k < D` stays below `2 ^ D`. -/
theorem xor_two_pow_lt {D x k : ℕ} (hx : x < 2 ^ D) (hk : k < D) : x ^^^ 2 ^ k < 2 ^ D :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by norm_num) hk)

/-- The `D`-dimensional hypercube `Q_D` is `D`-regular. -/
theorem hypercubeGraph_isRegularOfDegree (D : ℕ) :
    (hypercubeGraph D).IsRegularOfDegree D := by
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let f : Fin D → Fin (2 ^ D) := fun k => ⟨x.val ^^^ 2 ^ k.val, xor_two_pow_lt x.isLt k.isLt⟩
  have hmem : ∀ k : Fin D, f k ∈ (hypercubeGraph D).neighborFinset x := by
    intro k
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨k, ?_⟩
    show x.val ^^^ (x.val ^^^ 2 ^ k.val) = 2 ^ k.val
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hinj : Function.Injective f := by
    intro k₁ k₂ h
    have hv : x.val ^^^ 2 ^ k₁.val = x.val ^^^ 2 ^ k₂.val := congrArg Fin.val h
    have h2 : 2 ^ k₁.val = 2 ^ k₂.val := by
      have := congrArg (x.val ^^^ ·) hv
      simpa [← Nat.xor_assoc, Nat.xor_self] using this
    exact Fin.ext (Nat.pow_right_injective (by norm_num : 1 < 2) h2)
  have hsub : Finset.image f Finset.univ = (hypercubeGraph D).neighborFinset x := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨k, rfl⟩
      exact (SimpleGraph.mem_neighborFinset _ _ _).1 (hmem k)
    · rintro ⟨k, hk⟩
      refine ⟨k, Fin.ext ?_⟩
      show x.val ^^^ 2 ^ k.val = y.val
      rw [← hk, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [← hsub, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-! ## Disorder matrix basics -/

theorem disorderMatrix_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (g : Pairs n → ℝ) : (disorderMatrix G D g).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, disorderMatrix]
  by_cases hadj : G.Adj i j
  · have hadj' : G.Adj j i := (G.adj_comm i j).mp hadj
    simp only [hadj, hadj', ↓reduceIte]
    by_cases h1 : j < i
    · have h2 : ¬ i < j := not_lt.mpr h1.le
      simp [h1, h2]
    · by_cases h2 : i < j
      · simp [h1, h2]
      · have hij : i = j := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        subst hij
        exact absurd hadj (G.loopless.irrefl i)
  · have hadj' : ¬ G.Adj j i := fun h => hadj ((G.adj_comm j i).mp h)
    simp [hadj, hadj']

theorem disorderMatrix_diag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (g : Pairs n → ℝ) (i : Fin n) : disorderMatrix G D g i i = 0 := by
  simp [disorderMatrix]

theorem disorderMatrix_of_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (g : Pairs n → ℝ) (p : Pairs n) :
    disorderMatrix G D g p.1.1 p.1.2 = Real.sqrt (walkMatrix G D p.1.1 p.1.2) * g p := by
  unfold disorderMatrix walkMatrix
  by_cases hadj : G.Adj p.1.1 p.1.2
  · simp only [hadj, ↓reduceIte, p.2, ↓reduceDIte, Real.sqrt_inv, div_eq_mul_inv]
    ring
  · simp [hadj]

theorem tapEnergy_quad_eq_pairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (g : Pairs n → ℝ) (m : Fin n → ℝ) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, disorderMatrix G D g i j * m i * m j) =
      ∑ p : Pairs n, Real.sqrt (walkMatrix G D p.1.1 p.1.2) * g p * m p.1.1 * m p.1.2 := by
  have hsymm : ∀ i j, disorderMatrix G D g i j * m i * m j =
      disorderMatrix G D g j i * m j * m i := by
    intro i j
    have h := congrFun (congrFun (disorderMatrix_isSymm G D g) i) j
    simp only [Matrix.transpose_apply] at h
    rw [h]; ring
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, disorderMatrix G D g i j * m i * m j =
      ∑ p : Fin n × Fin n, disorderMatrix G D g p.1 p.2 * m p.1 * m p.2 := by
    rw [Fintype.sum_prod_type]
  rw [hsplit]
  have hpart : ∑ p : Fin n × Fin n, disorderMatrix G D g p.1 p.2 * m p.1 * m p.2 =
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        disorderMatrix G D g p.1 p.2 * m p.1 * m p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1),
        disorderMatrix G D g p.1 p.2 * m p.1 * m p.2) := by
    have hdiag : ∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2),
        disorderMatrix G D g p.1 p.2 * m p.1 * m p.2 = 0 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp, disorderMatrix_diag]; ring
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 < p.2)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2))
      (fun p : Fin n × Fin n => p.2 < p.1)]
    have h1 : (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).filter
        (fun p : Fin n × Fin n => p.2 < p.1) =
        Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨not_lt.mpr h.le, h⟩⟩
    have h2 : (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).filter
        (fun p : Fin n × Fin n => ¬ p.2 < p.1) =
        Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm (not_lt.mp h2) (not_lt.mp h1),
        fun h => by rw [h]; exact ⟨lt_irrefl _, lt_irrefl _⟩⟩
    rw [h1, h2, Finset.sum_eq_zero hdiag, add_zero]
  have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1),
      disorderMatrix G D g p.1 p.2 * m p.1 * m p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
        disorderMatrix G D g p.1 p.2 * m p.1 * m p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
    · intro p _; exact hsymm p.1 p.2
  rw [hpart, hswap, ← two_mul]
  have hsub : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      disorderMatrix G D g p.1 p.2 * m p.1 * m p.2 =
      ∑ p : Pairs n, disorderMatrix G D g p.1.1 p.1.2 * m p.1.1 * m p.1.2 := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun p => by simp) _ _ fun p => rfl
  rw [hsub]
  simp_rw [disorderMatrix_of_lt]
  ring

/-! ## Evaluation of `HistTerm.ofMvPoly` -/

theorem HistTerm.eval_sumList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (g : Pairs n → ℝ) (i : Fin n) (l : List HistTerm) :
    (HistTerm.sumList l).eval G D g i = (l.map fun e => e.eval G D g i).sum := by
  induction l with
  | nil => rfl
  | cons e es ih => simp [HistTerm.sumList, HistTerm.eval, ih]

theorem HistTerm.eval_prodList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (g : Pairs n → ℝ) (i : Fin n) (l : List HistTerm) :
    (HistTerm.prodList l).eval G D g i = (l.map fun e => e.eval G D g i).prod := by
  induction l with
  | nil => rfl
  | cons e es ih => simp [HistTerm.prodList, HistTerm.eval, ih]

theorem HistTerm.eval_pow {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (g : Pairs n → ℝ) (i : Fin n) (e : HistTerm) (k : ℕ) :
    (e.pow k).eval G D g i = (e.eval G D g i) ^ k := by
  induction k with
  | zero => simp [HistTerm.pow, HistTerm.eval]
  | succ k ih => simp [HistTerm.pow, HistTerm.eval, ih, pow_succ']

theorem HistTerm.eval_ofMvPoly {K n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (g : Pairs n → ℝ) (i : Fin n) (P : MvPolynomial (Fin K) ℝ) (u : Fin K → HistTerm) :
    (HistTerm.ofMvPoly P u).eval G D g i =
      MvPolynomial.eval (fun k => (u k).eval G D g i) P := by
  unfold HistTerm.ofMvPoly
  rw [HistTerm.eval_sumList, List.map_map, MvPolynomial.eval_eq']
  have hlist : ∀ (s : Finset (Fin K →₀ ℕ)) (f : (Fin K →₀ ℕ) → ℝ),
      (s.toList.map f).sum = ∑ d ∈ s, f d := by
    intro s f
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hlist]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Function.comp_apply, HistTerm.eval, HistTerm.eval_prodList, List.map_map]
  congr 1
  rw [← Fin.prod_univ_def]
  congr 1
  ext k
  exact HistTerm.eval_pow G D g i (u k) (d k)

/-! ## Kernel-checked joint-consistency witness for `EAPublishedInputsGen` -/

/-- The trivial zero recursion of depth `1`. -/
noncomputable def zeroPolyRecursion : PolyRecursion where
  K := 1
  hK := le_rfl
  f _ := 0
  b _ _ := 0

/-- Joint satisfiability witness for the generic schema `EAPublishedInputsGen`, using
zero-valued function parameters and `μ_+ = δ_0`. This establishes in the Lean kernel that the
abstract schema is jointly satisfiable; the concrete specialization `EAPublishedInputs` for the
actual spin-glass objects remains an explicit published hypothesis. -/
theorem ea_published_inputs_consistent :
    ∃ pFn PFn tapFn DFn psiFn, EAPublishedInputsGen pFn PFn tapFn DFn psiFn := by
  refine ⟨fun {_} _ _ _ => 0, fun _ _ => 0, fun {_} _ _ _ _ _ _ _ => 0,
    fun {_} _ _ _ _ _ => 0, fun _ _ => 0, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- prop_4_1
    intro β h _ ε hε
    exact ⟨0, fun _ _ _ _ _ _ _ => by linarith⟩
  · -- lem_7_2
    refine ⟨fun _ _ => rfl, continuousOn_const, fun _ _ r₁ r₂ _ _ => ?_⟩
    simp only [sub_self, abs_zero]
    positivity
  · -- prop_5_2_cor_7_6
    intro β h _ _
    refine ⟨Measure.dirac 0, inferInstance, ?_, ?_, ?_⟩
    · rw [Measure.dirac_apply' _ (isClosed_Icc.isOpen_compl.measurableSet)]
      simp [Set.mem_Icc]
    · intro μSeq _ _ _ η hη
      refine Eventually.of_forall fun k s hs => ?_
      simp only [gammaFunc, psiMeasure, integral_zero]
      have h1 : 0 ≤ β ^ 2 * s ^ 2 / 4 := by positivity
      linarith
    · intro ε hε
      refine ⟨zeroPolyRecursion, fun _ => 0, 0, continuous_const,
        fun _ => ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
      · intro P
        have hzero : ∀ D : ℕ, ∀ g : Pairs (2 ^ D) → ℝ,
            zeroPolyRecursion.eval (hypercubeGraph D) D g ⟨0, pow_pos (by norm_num) D⟩ = 0 := by
          intro D g
          ext t
          have ht0 : t.val = 0 := by
            have := t.isLt
            change t.val < 1 at this
            omega
          have ht : t = ⟨0, zeroPolyRecursion.hK⟩ := Fin.ext ht0
          subst ht
          unfold PolyRecursion.eval PolyRecursion.uTerm
          rw [PolyRecursion.termsAux]
          simp [zeroPolyRecursion, HistTerm.ofMvPoly, HistTerm.sumList, HistTerm.eval]
        have hA : ∀ z : Fin zeroPolyRecursion.K → ℝ,
            (0 : Matrix (Fin zeroPolyRecursion.K) (Fin zeroPolyRecursion.K) ℝ).mulVec z = 0 := by
          intro z; simp
        simp_rw [hzero, hA, integral_const]
        have : ∀ D, IsProbabilityMeasure (stdGaussian (Pairs (2 ^ D))) := fun _ => by
          unfold stdGaussian; infer_instance
        have : IsProbabilityMeasure (stdGaussian (Fin zeroPolyRecursion.K)) := by
          unfold stdGaussian; infer_instance
        simp only [probReal_univ, one_smul]
        exact tendsto_const_nhds
      · intro η hη
        refine Eventually.of_forall fun D => ?_
        simp only [integral_zero, mul_zero]
        linarith
      · intro f _
        have : IsProbabilityMeasure (stdGaussian (Fin zeroPolyRecursion.K)) := by
          unfold stdGaussian; infer_instance
        simp [integral_dirac, hε.le]
  · -- thm_6_2
    intro β h δ hβ hδ _ _ _ _ _ _ _ _ _ _ _ _ L hL η hη
    filter_upwards [hL (η / 2) (half_pos hη)] with k hk
    simp only [integral_zero, mul_zero] at hk
    have : 0 ≤ 4 * β * Real.sqrt δ := by positivity
    linarith
  · -- thm_7_5_b
    intro β _ n D G _ _ _ _ m _ _ μ _ _ _ M hM η hη
    have hM0 : 0 ≤ M := by
      have h0 := hM 0 ⟨le_rfl, zero_le_one⟩
      simpa [gammaFunc, psiMeasure] using h0
    refine Eventually.of_forall fun k => ?_
    simp only [integral_zero, mul_zero]
    linarith

end SpinGlassHighDim
