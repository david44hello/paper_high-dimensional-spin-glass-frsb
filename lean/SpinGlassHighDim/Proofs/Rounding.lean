-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Rounding a stochastic matrix to a regular graph

For a symmetric nonnegative stochastic matrix `K` with small entries we find a simple `D`-regular
graph whose walk matrix is close to `K` in every sign quadratic form.

1. *Repair.* Any simple graph whose degrees are close to `D` in `ℓ¹` can be turned into a
   `D`-regular simple graph by single edge insertions, deletions and swaps `uw → vw`, changing
   at most `4 ∑_x |deg x - D|` adjacency entries.
2. *Random graph.* Each pair `i < j` is an edge independently with probability `D K_ij`.
   An exponential-moment bound, written as finite sums over all edge configurations, and a union
   bound over all pairs of sign vectors give a configuration for which every bilinear sign form
   of the centered adjacency matrix is at most `16 n √D`.
3. *Assembly.* The bilinear bound controls both the quadratic sign forms and the total degree
   defect; the repair then costs `O(n √D)` more.
-/

@[expose] public section

namespace SpinGlassHighDim

open Finset

/-! ## Graph repair -/

section Repair

variable {n : ℕ}

open Classical in
/-- The `0/1` adjacency entry of a graph, as a real number. -/
noncomputable def roundingAdj (G : SimpleGraph (Fin n)) (x y : Fin n) : ℝ :=
  if G.Adj x y then 1 else 0

/-- The degree of a vertex, as a real number. -/
noncomputable def roundingDeg (G : SimpleGraph (Fin n)) (x : Fin n) : ℝ :=
  ∑ y, roundingAdj G x y

/-- The total degree defect `∑_x |deg x - D|`. -/
noncomputable def roundingDefect (G : SimpleGraph (Fin n)) (D : ℕ) : ℝ :=
  ∑ x, |roundingDeg G x - D|

/-- The signed degree excess `∑_x (deg x - D) = 2 |E| - n D`. -/
noncomputable def roundingExcess (G : SimpleGraph (Fin n)) (D : ℕ) : ℝ :=
  ∑ x, (roundingDeg G x - D)

/-- The potential `∑_x |deg x - D| + |∑_x (deg x - D)|`. -/
noncomputable def roundingPot (G : SimpleGraph (Fin n)) (D : ℕ) : ℝ :=
  roundingDefect G D + |roundingExcess G D|

/-- The number of differing adjacency entries of two graphs. -/
noncomputable def roundingDist (G H : SimpleGraph (Fin n)) : ℝ :=
  ∑ x, ∑ y, |roundingAdj G x y - roundingAdj H x y|

/-- The indicator that the ordered pair `(x, y)` is `(u, w)` or `(w, u)`. -/
def roundingPairInd (u w x y : Fin n) : ℝ :=
  (if x = u ∧ y = w then 1 else 0) + (if x = w ∧ y = u then 1 else 0)

/-- The graph obtained by toggling the pair `{u, w}`. -/
def roundingToggle (G : SimpleGraph (Fin n)) (u w : Fin n) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (G.Adj x y ↔ ¬ ((x = u ∧ y = w) ∨ (x = w ∧ y = u)))
  symm := ⟨fun x y h => ⟨h.1.symm, by
    have e1 : G.Adj y x ↔ G.Adj x y := G.adj_comm y x
    have e2 : ((y = u ∧ x = w) ∨ (y = w ∧ x = u)) ↔ ((x = u ∧ y = w) ∨ (x = w ∧ y = u)) := by
      tauto
    rw [e1, e2]
    exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma rounding_adj_of_adj {G : SimpleGraph (Fin n)} {x y : Fin n} (h : G.Adj x y) :
    roundingAdj G x y = 1 := by
  simp [roundingAdj, h]

lemma rounding_adj_of_not_adj {G : SimpleGraph (Fin n)} {x y : Fin n} (h : ¬ G.Adj x y) :
    roundingAdj G x y = 0 := by
  simp [roundingAdj, h]

lemma rounding_adj_nonneg (G : SimpleGraph (Fin n)) (x y : Fin n) : 0 ≤ roundingAdj G x y := by
  unfold roundingAdj; split_ifs <;> norm_num

lemma rounding_adj_le_one (G : SimpleGraph (Fin n)) (x y : Fin n) : roundingAdj G x y ≤ 1 := by
  unfold roundingAdj; split_ifs <;> norm_num

lemma rounding_adj_comm (G : SimpleGraph (Fin n)) (x y : Fin n) :
    roundingAdj G x y = roundingAdj G y x := by
  by_cases h : G.Adj x y
  · rw [rounding_adj_of_adj h, rounding_adj_of_adj h.symm]
  · rw [rounding_adj_of_not_adj h, rounding_adj_of_not_adj (fun h' => h h'.symm)]

lemma rounding_deg_eq_degree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) :
    roundingDeg G x = (G.degree x : ℝ) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.natCast_card_filter]
  unfold roundingDeg
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y
  · simp [rounding_adj_of_adj h, h]
  · simp [rounding_adj_of_not_adj h, h]

lemma rounding_deg_nat (G : SimpleGraph (Fin n)) (x : Fin n) : ∃ k : ℕ, roundingDeg G x = k := by
  classical
  exact ⟨G.degree x, rounding_deg_eq_degree G x⟩

lemma rounding_deg_ge_of_gt {G : SimpleGraph (Fin n)} {x : Fin n} {D : ℕ}
    (h : (D : ℝ) < roundingDeg G x) : (D : ℝ) + 1 ≤ roundingDeg G x := by
  obtain ⟨k, hk⟩ := rounding_deg_nat G x
  rw [hk] at h ⊢
  have h1 : D < k := by exact_mod_cast h
  have h2 : D + 1 ≤ k := h1
  exact_mod_cast h2

lemma rounding_deg_le_of_lt {G : SimpleGraph (Fin n)} {x : Fin n} {D : ℕ}
    (h : roundingDeg G x < D) : roundingDeg G x + 1 ≤ D := by
  obtain ⟨k, hk⟩ := rounding_deg_nat G x
  rw [hk] at h ⊢
  have h1 : k < D := by exact_mod_cast h
  have h2 : k + 1 ≤ D := h1
  exact_mod_cast h2

lemma rounding_excess_even (G : SimpleGraph (Fin n)) {D : ℕ} (hD : Even D) :
    ∃ k : ℤ, roundingExcess G D = 2 * k := by
  classical
  obtain ⟨d, rfl⟩ := hD
  refine ⟨(G.edgeFinset.card : ℤ) - n * d, ?_⟩
  unfold roundingExcess
  rw [Finset.sum_sub_distrib]
  simp_rw [rounding_deg_eq_degree G]
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  simp
  ring

lemma rounding_excess_ge_two {G : SimpleGraph (Fin n)} {D : ℕ} (hD : Even D)
    (h : 0 < roundingExcess G D) : 2 ≤ roundingExcess G D := by
  obtain ⟨k, hk⟩ := rounding_excess_even G hD
  rw [hk] at h ⊢
  have h1 : (0 : ℤ) < k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ k := by exact_mod_cast h1
  linarith

lemma rounding_excess_le_neg_two {G : SimpleGraph (Fin n)} {D : ℕ} (hD : Even D)
    (h : roundingExcess G D < 0) : roundingExcess G D ≤ -2 := by
  obtain ⟨k, hk⟩ := rounding_excess_even G hD
  rw [hk] at h ⊢
  have h1 : k < (0 : ℤ) := by
    have : (k : ℝ) < 0 := by linarith
    exact_mod_cast this
  have h2 : (k : ℝ) ≤ -1 := by
    have : k ≤ -1 := by omega
    exact_mod_cast this
  linarith

lemma rounding_defect_nonneg (G : SimpleGraph (Fin n)) (D : ℕ) : 0 ≤ roundingDefect G D :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma rounding_pot_nonneg (G : SimpleGraph (Fin n)) (D : ℕ) : 0 ≤ roundingPot G D :=
  add_nonneg (rounding_defect_nonneg G D) (abs_nonneg _)

lemma rounding_pot_le (G : SimpleGraph (Fin n)) (D : ℕ) :
    roundingPot G D ≤ 2 * roundingDefect G D := by
  unfold roundingPot
  have : |roundingExcess G D| ≤ roundingDefect G D := Finset.abs_sum_le_sum_abs _ _
  linarith

lemma rounding_dist_self (G : SimpleGraph (Fin n)) : roundingDist G G = 0 := by
  simp [roundingDist]

lemma rounding_dist_triangle (G H L : SimpleGraph (Fin n)) :
    roundingDist G L ≤ roundingDist G H + roundingDist H L := by
  unfold roundingDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have := abs_sub_le (roundingAdj G x y) (roundingAdj H x y) (roundingAdj L x y)
  linarith

lemma rounding_toggle_adj (G : SimpleGraph (Fin n)) {u w : Fin n} (huw : u ≠ w) (x y : Fin n) :
    roundingAdj (roundingToggle G u w) x y =
      roundingAdj G x y + (1 - 2 * roundingAdj G u w) * roundingPairInd u w x y := by
  by_cases hxy : x = y
  · subst hxy
    have h1 : ¬ (x = u ∧ x = w) := fun h => huw (h.1.symm.trans h.2)
    have h2 : ¬ (x = w ∧ x = u) := fun h => huw (h.2.symm.trans h.1)
    have h3 : ¬ (roundingToggle G u w).Adj x x := fun h => h.1 rfl
    rw [rounding_adj_of_not_adj h3, rounding_adj_of_not_adj (G.loopless.irrefl x)]
    simp [roundingPairInd, h1, h2]
  · by_cases h1 : x = u ∧ y = w
    · obtain ⟨rfl, rfl⟩ := h1
      have h2 : ¬ (x = y ∧ y = x) := fun h => hxy h.1
      have hp : roundingPairInd x y x y = 1 := by simp [roundingPairInd, h2]
      rw [hp]
      by_cases hG : G.Adj x y
      · have : ¬ (roundingToggle G x y).Adj x y := by
          simp [roundingToggle, hG]
        rw [rounding_adj_of_not_adj this, rounding_adj_of_adj hG]
        norm_num
      · have : (roundingToggle G x y).Adj x y := by
          simp [roundingToggle, hG, hxy]
        rw [rounding_adj_of_adj this, rounding_adj_of_not_adj hG]
        norm_num
    · by_cases h2 : x = w ∧ y = u
      · obtain ⟨rfl, rfl⟩ := h2
        have h1' : ¬ (x = y ∧ y = x) := fun h => hxy h.1
        have hp : roundingPairInd y x x y = 1 := by simp [roundingPairInd, h1']
        rw [hp, rounding_adj_comm G y x]
        by_cases hG : G.Adj x y
        · have : ¬ (roundingToggle G y x).Adj x y := by
            simp [roundingToggle, hG]
          rw [rounding_adj_of_not_adj this, rounding_adj_of_adj hG]
          norm_num
        · have : (roundingToggle G y x).Adj x y := by
            simp [roundingToggle, hG, hxy]
          rw [rounding_adj_of_adj this, rounding_adj_of_not_adj hG]
          norm_num
      · have hp : roundingPairInd u w x y = 0 := by simp [roundingPairInd, h1, h2]
        rw [hp, mul_zero, add_zero]
        by_cases hG : G.Adj x y
        · have : (roundingToggle G u w).Adj x y := ⟨hxy, by tauto⟩
          rw [rounding_adj_of_adj this, rounding_adj_of_adj hG]
        · have : ¬ (roundingToggle G u w).Adj x y := fun h => by
            have := h.2
            tauto
          rw [rounding_adj_of_not_adj this, rounding_adj_of_not_adj hG]

/-- The indicator `[x = u]` as a real number. -/
def roundingInd (u x : Fin n) : ℝ := if x = u then 1 else 0

lemma rounding_ind_sum (u : Fin n) : ∑ x, roundingInd u x = 1 := by
  simp [roundingInd]

lemma rounding_pair_row_sum (u w x : Fin n) :
    ∑ y, roundingPairInd u w x y = roundingInd u x + roundingInd w x := by
  unfold roundingPairInd roundingInd
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hxu : x = u <;> simp [hxu]
  · by_cases hxw : x = w <;> simp [hxw]

lemma rounding_pair_sum (u w : Fin n) :
    ∑ x, ∑ y, roundingPairInd u w x y = 2 := by
  simp_rw [rounding_pair_row_sum u w, Finset.sum_add_distrib, rounding_ind_sum]
  norm_num

lemma rounding_pair_nonneg (u w x y : Fin n) : 0 ≤ roundingPairInd u w x y := by
  unfold roundingPairInd; split_ifs <;> norm_num

lemma rounding_toggle_deg (G : SimpleGraph (Fin n)) {u w : Fin n} (huw : u ≠ w) (x : Fin n) :
    roundingDeg (roundingToggle G u w) x = roundingDeg G x +
      (1 - 2 * roundingAdj G u w) * (roundingInd u x + roundingInd w x) := by
  unfold roundingDeg
  simp_rw [rounding_toggle_adj G huw]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, rounding_pair_row_sum u w x]

lemma rounding_toggle_dist (G : SimpleGraph (Fin n)) {u w : Fin n} (huw : u ≠ w) :
    roundingDist (roundingToggle G u w) G ≤ 2 := by
  unfold roundingDist
  simp_rw [rounding_toggle_adj G huw]
  have hc : |1 - 2 * roundingAdj G u w| ≤ 1 := by
    have h0 := rounding_adj_nonneg G u w
    have h1 := rounding_adj_le_one G u w
    rw [abs_le]; constructor <;> linarith
  calc ∑ x, ∑ y, |roundingAdj G x y + (1 - 2 * roundingAdj G u w) * roundingPairInd u w x y -
        roundingAdj G x y|
      ≤ ∑ x, ∑ y, roundingPairInd u w x y := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (rounding_pair_nonneg u w x y)]
        exact mul_le_of_le_one_left (rounding_pair_nonneg u w x y) hc
    _ = 2 := rounding_pair_sum u w

/-- Termwise bound for one insertion or deletion at `u` (with `s = 1` for a deletion and
`s = -1` for an insertion), when the degree of `u` moves towards `D`. -/
lemma rounding_single_defect {δ : Fin n → ℝ} {u w : Fin n} (huw : u ≠ w) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hu : 1 ≤ s * δ u) :
    ∑ x, |δ x - s * (roundingInd u x + roundingInd w x)| ≤ ∑ x, |δ x| := by
  have key : ∀ x, |δ x - s * (roundingInd u x + roundingInd w x)| ≤
      |δ x| + (roundingInd u x + roundingInd w x) - 2 * roundingInd u x := by
    intro x
    by_cases hxu : x = u
    · subst hxu
      have hw : roundingInd w x = 0 := by simp [roundingInd, huw]
      have hu1 : roundingInd x x = 1 := by simp [roundingInd]
      rw [hw, hu1]
      rcases hs with rfl | rfl
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · have hu0 : roundingInd u x = 0 := by simp [roundingInd, hxu]
      rw [hu0]
      have hw0 : 0 ≤ roundingInd w x := by unfold roundingInd; split_ifs <;> norm_num
      have : |s * (0 + roundingInd w x)| = roundingInd w x := by
        rcases hs with rfl | rfl <;> simp [abs_of_nonneg hw0]
      have := abs_sub (δ x) (s * (0 + roundingInd w x))
      linarith
  calc ∑ x, |δ x - s * (roundingInd u x + roundingInd w x)|
      ≤ ∑ x, (|δ x| + (roundingInd u x + roundingInd w x) - 2 * roundingInd u x) :=
        Finset.sum_le_sum fun x _ => key x
    _ = ∑ x, |δ x| := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, rounding_ind_sum, rounding_ind_sum]
        ring

/-- Termwise bound for a swap `uw → vw`, with `deg u > D > deg v`. -/
lemma rounding_swap_defect {δ : Fin n → ℝ} {u v : Fin n} (huv : u ≠ v)
    (hu : 1 ≤ δ u) (hv : δ v ≤ -1) :
    ∑ x, |δ x - roundingInd u x + roundingInd v x| ≤ ∑ x, |δ x| - 2 := by
  have key : ∀ x, |δ x - roundingInd u x + roundingInd v x| ≤
      |δ x| - roundingInd u x - roundingInd v x := by
    intro x
    by_cases hxu : x = u
    · subst hxu
      simp only [roundingInd, huv, ↓reduceIte]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · by_cases hxv : x = v
      · subst hxv
        simp only [roundingInd, hxu, ↓reduceIte]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · simp [roundingInd, hxu, hxv]
  calc ∑ x, |δ x - roundingInd u x + roundingInd v x|
      ≤ ∑ x, (|δ x| - roundingInd u x - roundingInd v x) :=
        Finset.sum_le_sum fun x _ => key x
    _ = ∑ x, |δ x| - 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, rounding_ind_sum, rounding_ind_sum]
        ring

/-- One insertion (`s = -1`) or deletion (`s = 1`) at `u` lowers the potential by two when the
degree of `u` and the total excess both move towards their targets. -/
lemma rounding_step_single (G : SimpleGraph (Fin n)) {D : ℕ} {u w : Fin n} (huw : u ≠ w)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hr : roundingAdj G u w = (1 + s) / 2)
    (hu : 1 ≤ s * (roundingDeg G u - D)) (hex : 2 ≤ s * roundingExcess G D) :
    roundingPot (roundingToggle G u w) D + 2 ≤ roundingPot G D := by
  have hdeg : ∀ x, roundingDeg (roundingToggle G u w) x - D =
      (roundingDeg G x - D) - s * (roundingInd u x + roundingInd w x) := by
    intro x
    rw [rounding_toggle_deg G huw, hr]
    ring
  have hex' : roundingExcess (roundingToggle G u w) D = roundingExcess G D - 2 * s := by
    unfold roundingExcess
    simp_rw [hdeg]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, rounding_ind_sum,
      rounding_ind_sum]
    ring
  have hdef : roundingDefect (roundingToggle G u w) D ≤ roundingDefect G D := by
    unfold roundingDefect
    simp_rw [hdeg]
    exact rounding_single_defect (δ := fun x => roundingDeg G x - D) huw hs hu
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have habs : ∀ a : ℝ, 0 ≤ s * a → |a| = s * a := by
    intro a ha
    rcases hs with rfl | rfl
    · rw [one_mul] at ha ⊢
      exact abs_of_nonneg ha
    · rw [neg_one_mul] at ha ⊢
      exact abs_of_nonpos (by linarith)
  have h1 : |roundingExcess G D| = s * roundingExcess G D := habs _ (by linarith)
  have h2 : |roundingExcess G D - 2 * s| = s * (roundingExcess G D - 2 * s) :=
    habs _ (by nlinarith)
  unfold roundingPot
  rw [hex', h1, h2]
  nlinarith

lemma rounding_step_delete (G : SimpleGraph (Fin n)) {D : ℕ} (hD : Even D)
    (hex : 0 < roundingExcess G D) :
    ∃ G' : SimpleGraph (Fin n), roundingPot G' D + 2 ≤ roundingPot G D ∧
      roundingDist G' G ≤ 4 := by
  obtain ⟨u, hu⟩ : ∃ u, (D : ℝ) < roundingDeg G u := by
    by_contra hcon
    push Not at hcon
    have : roundingExcess G D ≤ 0 := Finset.sum_nonpos fun x _ => by linarith [hcon x]
    linarith
  have hu1 := rounding_deg_ge_of_gt hu
  obtain ⟨w, hw⟩ : ∃ w, G.Adj u w := by
    by_contra hcon
    push Not at hcon
    have : roundingDeg G u = 0 :=
      Finset.sum_eq_zero fun y _ => rounding_adj_of_not_adj (hcon y)
    have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    linarith
  have huw : u ≠ w := G.ne_of_adj hw
  refine ⟨roundingToggle G u w,
    rounding_step_single G huw (s := 1) (Or.inl rfl) ?_ ?_ ?_, ?_⟩
  · rw [rounding_adj_of_adj hw]; norm_num
  · linarith
  · linarith [rounding_excess_ge_two hD hex]
  · linarith [rounding_toggle_dist G huw]

lemma rounding_step_insert (G : SimpleGraph (Fin n)) {D : ℕ} (hD : Even D) (hDn : D < n)
    (hex : roundingExcess G D < 0) :
    ∃ G' : SimpleGraph (Fin n), roundingPot G' D + 2 ≤ roundingPot G D ∧
      roundingDist G' G ≤ 4 := by
  obtain ⟨u, hu⟩ : ∃ u, roundingDeg G u < D := by
    by_contra hcon
    push Not at hcon
    have : 0 ≤ roundingExcess G D := Finset.sum_nonneg fun x _ => by linarith [hcon x]
    linarith
  have hu1 := rounding_deg_le_of_lt hu
  obtain ⟨w, huw, hw⟩ : ∃ w, u ≠ w ∧ ¬ G.Adj u w := by
    by_contra hcon
    push Not at hcon
    have key : ∀ y, 1 - roundingInd u y ≤ roundingAdj G u y := by
      intro y
      by_cases hy : y = u
      · subst hy
        have := rounding_adj_nonneg G y y
        simp [roundingInd]
        linarith
      · rw [rounding_adj_of_adj (hcon y (Ne.symm hy))]
        simp [roundingInd, hy]
    have h1 : (n : ℝ) - 1 ≤ roundingDeg G u := by
      calc (n : ℝ) - 1 = ∑ y, (1 - roundingInd u y) := by
            rw [Finset.sum_sub_distrib, rounding_ind_sum]
            simp
        _ ≤ roundingDeg G u := Finset.sum_le_sum fun y _ => key y
    have h2 : (D : ℝ) + 1 ≤ n := by exact_mod_cast hDn
    linarith
  refine ⟨roundingToggle G u w,
    rounding_step_single G huw (s := -1) (Or.inr rfl) ?_ ?_ ?_, ?_⟩
  · rw [rounding_adj_of_not_adj hw]; norm_num
  · linarith
  · linarith [rounding_excess_le_neg_two hD hex]
  · linarith [rounding_toggle_dist G huw]

lemma rounding_step_swap (G : SimpleGraph (Fin n)) {D : ℕ} (hex : roundingExcess G D = 0)
    (hG : ¬ ∀ x, roundingDeg G x = D) :
    ∃ G' : SimpleGraph (Fin n), roundingPot G' D + 2 ≤ roundingPot G D ∧
      roundingDist G' G ≤ 4 := by
  push Not at hG
  obtain ⟨x₀, hx₀⟩ := hG
  have hpos : ∃ u, (D : ℝ) < roundingDeg G u := by
    by_contra hcon
    push Not at hcon
    have hlt : roundingDeg G x₀ < D := lt_of_le_of_ne (hcon x₀) hx₀
    have : roundingExcess G D < ∑ _x : Fin n, (0 : ℝ) :=
      Finset.sum_lt_sum (fun x _ => by linarith [hcon x]) ⟨x₀, mem_univ _, by linarith⟩
    simp at this
    linarith
  have hneg : ∃ v, roundingDeg G v < D := by
    by_contra hcon
    push Not at hcon
    have hlt : (D : ℝ) < roundingDeg G x₀ := lt_of_le_of_ne (hcon x₀) (Ne.symm hx₀)
    have : ∑ _x : Fin n, (0 : ℝ) < roundingExcess G D :=
      Finset.sum_lt_sum (fun x _ => by linarith [hcon x]) ⟨x₀, mem_univ _, by linarith⟩
    simp at this
    linarith
  obtain ⟨u, hu⟩ := hpos
  obtain ⟨v, hv⟩ := hneg
  have hu1 := rounding_deg_ge_of_gt hu
  have hv1 := rounding_deg_le_of_lt hv
  have huv : u ≠ v := by
    rintro rfl
    linarith
  obtain ⟨w, huw', hvw, hw⟩ : ∃ w, G.Adj u w ∧ v ≠ w ∧ ¬ G.Adj v w := by
    by_contra hcon
    push Not at hcon
    have key : ∀ y, roundingAdj G u y ≤ roundingAdj G v y + roundingInd v y := by
      intro y
      have h0 := rounding_adj_nonneg G v y
      have h1 := rounding_adj_le_one G u y
      have h2 := rounding_adj_nonneg G u y
      by_cases hy : G.Adj u y
      · by_cases hyv : y = v
        · subst hyv
          simp only [roundingInd, ↓reduceIte]
          linarith
        · rw [rounding_adj_of_adj hy, rounding_adj_of_adj (hcon y hy (Ne.symm hyv))]
          simp [roundingInd, hyv]
      · rw [rounding_adj_of_not_adj hy]
        have : 0 ≤ roundingInd v y := by unfold roundingInd; split_ifs <;> norm_num
        linarith
    have : roundingDeg G u ≤ roundingDeg G v + 1 := by
      calc roundingDeg G u ≤ ∑ y, (roundingAdj G v y + roundingInd v y) :=
            Finset.sum_le_sum fun y _ => key y
        _ = roundingDeg G v + 1 := by
            rw [Finset.sum_add_distrib, rounding_ind_sum]
            rfl
    linarith
  have huw : u ≠ w := G.ne_of_adj huw'
  have hr₁ : roundingAdj (roundingToggle G u w) v w = 0 := by
    rw [rounding_toggle_adj G huw, rounding_adj_of_not_adj hw]
    have : roundingPairInd u w v w = 0 := by
      simp [roundingPairInd, Ne.symm huv, hvw]
    rw [this]
    ring
  refine ⟨roundingToggle (roundingToggle G u w) v w, ?_, ?_⟩
  · have hdeg : ∀ x, roundingDeg (roundingToggle (roundingToggle G u w) v w) x - D =
        (roundingDeg G x - D) - roundingInd u x + roundingInd v x := by
      intro x
      rw [rounding_toggle_deg _ hvw, hr₁, rounding_toggle_deg G huw, rounding_adj_of_adj huw']
      ring
    have hex' : roundingExcess (roundingToggle (roundingToggle G u w) v w) D =
        roundingExcess G D := by
      unfold roundingExcess
      simp_rw [hdeg]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, rounding_ind_sum, rounding_ind_sum]
      ring
    have hdef : roundingDefect (roundingToggle (roundingToggle G u w) v w) D ≤
        roundingDefect G D - 2 := by
      unfold roundingDefect
      simp_rw [hdeg]
      exact rounding_swap_defect (δ := fun x => roundingDeg G x - D) huv (by linarith)
        (by linarith)
    unfold roundingPot
    rw [hex']
    linarith
  · calc roundingDist (roundingToggle (roundingToggle G u w) v w) G
        ≤ roundingDist (roundingToggle (roundingToggle G u w) v w) (roundingToggle G u w) +
            roundingDist (roundingToggle G u w) G := rounding_dist_triangle _ _ _
      _ ≤ 2 + 2 := add_le_add (rounding_toggle_dist _ hvw) (rounding_toggle_dist G huw)
      _ = 4 := by norm_num

/-- One repair step: a graph that is not `D`-regular is one insertion, deletion or swap away
from a graph of potential smaller by at least two. -/
lemma rounding_step (G : SimpleGraph (Fin n)) {D : ℕ} (hD : Even D) (hDn : D < n)
    (hG : ¬ ∀ x, roundingDeg G x = D) :
    ∃ G' : SimpleGraph (Fin n), roundingPot G' D + 2 ≤ roundingPot G D ∧
      roundingDist G' G ≤ 4 := by
  rcases lt_trichotomy (roundingExcess G D) 0 with hex | hex | hex
  · exact rounding_step_insert G hD hDn hex
  · exact rounding_step_swap G hex hG
  · exact rounding_step_delete G hD hex

lemma rounding_repair_aux {D : ℕ} (hD : Even D) (hDn : D < n) (N : ℕ) :
    ∀ H : SimpleGraph (Fin n), roundingPot H D ≤ 2 * N →
      ∃ G : SimpleGraph (Fin n), (∀ x, roundingDeg G x = D) ∧
        roundingDist G H ≤ 2 * roundingPot H D := by
  induction N with
  | zero =>
    intro H hH
    by_cases hreg : ∀ x, roundingDeg H x = D
    · exact ⟨H, hreg, by rw [rounding_dist_self]; linarith [rounding_pot_nonneg H D]⟩
    · obtain ⟨H', h1, _⟩ := rounding_step H hD hDn hreg
      have := rounding_pot_nonneg H' D
      push_cast at hH
      linarith
  | succ N ih =>
    intro H hH
    by_cases hreg : ∀ x, roundingDeg H x = D
    · exact ⟨H, hreg, by rw [rounding_dist_self]; linarith [rounding_pot_nonneg H D]⟩
    · obtain ⟨H', h1, h2⟩ := rounding_step H hD hDn hreg
      obtain ⟨G, hGreg, hGd⟩ := ih H' (by push_cast at hH; linarith)
      exact ⟨G, hGreg, by linarith [rounding_dist_triangle G H' H]⟩

/-- **Repair.** For even `D < n`, every simple graph `H` on `Fin n` is within
`4 ∑_x |deg x - D|` adjacency entries of a `D`-regular simple graph. -/
theorem rounding_repair {D : ℕ} (hD : Even D) (hDn : D < n) (H : SimpleGraph (Fin n)) :
    ∃ G : SimpleGraph (Fin n), (∀ x, roundingDeg G x = D) ∧
      roundingDist G H ≤ 4 * roundingDefect H D := by
  obtain ⟨N, hN⟩ := exists_nat_ge (roundingPot H D / 2)
  obtain ⟨G, hG, hd⟩ := rounding_repair_aux hD hDn N H (by linarith)
  exact ⟨G, hG, by linarith [rounding_pot_le H D]⟩

end Repair

/-! ## Exponential moments of independent Bernoulli sums, as finite sums -/

section Chernoff

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- The weight `P(ξ = b)` of a Bernoulli variable `ξ` with mean `p`. -/
def roundingBern (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1 - p

/-- The value `1` or `0` of a Boolean. -/
def roundingBit : Bool → ℝ
  | true => 1
  | false => 0

/-- The product weight of an edge configuration `x`, independent coordinates with means `p`. -/
def roundingWt (p : ι → ℝ) (x : ι → Bool) : ℝ := ∏ e, roundingBern (p e) (x e)

/-- The centered linear statistic `∑_e c_e (x_e - p_e)`. -/
def roundingSum (c p : ι → ℝ) (x : ι → Bool) : ℝ := ∑ e, c e * (roundingBit (x e) - p e)

lemma rounding_bern_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ roundingBern p b := by
  cases b
  · simp only [roundingBern]; linarith
  · exact hp0

omit [DecidableEq ι] in
lemma rounding_wt_nonneg {p : ι → ℝ} (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    (x : ι → Bool) : 0 ≤ roundingWt p x :=
  Finset.prod_nonneg fun e _ => rounding_bern_nonneg (hp0 e) (hp1 e) (x e)

lemma rounding_wt_sum (p : ι → ℝ) : ∑ x : ι → Bool, roundingWt p x = 1 := by
  unfold roundingWt
  rw [← Fintype.prod_sum (fun e b => roundingBern (p e) b)]
  simp [roundingBern]

lemma rounding_exp_le_quad {u : ℝ} (hu : |u| ≤ 1) : Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2
  linarith

/-- The exponential moment of one centered Bernoulli variable: for `|a| ≤ 1`,
`E e^{a (ξ - p)} ≤ e^{a² p}`. -/
lemma rounding_bern_mgf {p a : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : |a| ≤ 1) :
    ∑ b : Bool, roundingBern p b * Real.exp (a * (roundingBit b - p)) ≤
      Real.exp (a ^ 2 * p) := by
  rw [Fintype.sum_bool]
  simp only [roundingBern, roundingBit]
  have h1 : |a * (1 - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - p)]
    nlinarith [abs_nonneg a]
  have h0 : |a * (0 - p)| ≤ 1 := by
    rw [abs_mul, zero_sub, abs_neg, abs_of_nonneg hp0]
    nlinarith [abs_nonneg a]
  have q1 : p * Real.exp (a * (1 - p)) ≤ p * (1 + a * (1 - p) + (a * (1 - p)) ^ 2) :=
    mul_le_mul_of_nonneg_left (rounding_exp_le_quad h1) hp0
  have q0 : (1 - p) * Real.exp (a * (0 - p)) ≤
      (1 - p) * (1 + a * (0 - p) + (a * (0 - p)) ^ 2) :=
    mul_le_mul_of_nonneg_left (rounding_exp_le_quad h0) (by linarith)
  have q2 : a ^ 2 * p + 1 ≤ Real.exp (a ^ 2 * p) := Real.add_one_le_exp _
  have q3 : 0 ≤ a ^ 2 * p ^ 2 := by positivity
  nlinarith

/-- The exponential moment of a sum of independent centered Bernoulli variables. -/
lemma rounding_mgf (p c : ι → ℝ) (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    (hc : ∀ e, |c e| ≤ 1) :
    ∑ x : ι → Bool, roundingWt p x * Real.exp (roundingSum c p x) ≤
      Real.exp (∑ e, c e ^ 2 * p e) := by
  calc ∑ x : ι → Bool, roundingWt p x * Real.exp (roundingSum c p x)
      = ∑ x : ι → Bool, ∏ e, (roundingBern (p e) (x e) *
          Real.exp (c e * (roundingBit (x e) - p e))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [roundingWt, roundingSum, Real.exp_sum, Finset.prod_mul_distrib]
    _ = ∏ e, ∑ b : Bool, roundingBern (p e) b * Real.exp (c e * (roundingBit b - p e)) :=
        (Fintype.prod_sum
          (fun e b => roundingBern (p e) b * Real.exp (c e * (roundingBit b - p e)))).symm
    _ ≤ ∏ e, Real.exp (c e ^ 2 * p e) := by
        refine Finset.prod_le_prod₀ (fun e _ => ?_)
          (fun e _ => rounding_bern_mgf (hp0 e) (hp1 e) (hc e))
        exact Finset.sum_nonneg fun b _ =>
          mul_nonneg (rounding_bern_nonneg (hp0 e) (hp1 e) b) (Real.exp_pos _).le
    _ = Real.exp (∑ e, c e ^ 2 * p e) := (Real.exp_sum _ _).symm

omit [DecidableEq ι] in
lemma rounding_sum_smul (a : ℝ) (c p : ι → ℝ) (x : ι → Bool) :
    roundingSum (fun e => a * c e) p x = a * roundingSum c p x := by
  unfold roundingSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- Two-sided exponential bound for one statistic with `|c_e| ≤ 2` and `0 < λ ≤ 1/2`. -/
lemma rounding_tail (p c : ι → ℝ) (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    (hc : ∀ e, |c e| ≤ 2) {lam t : ℝ} (hlam : 0 < lam) (hlam1 : 2 * lam ≤ 1) :
    ∑ x : ι → Bool, roundingWt p x * (Real.exp (lam * roundingSum c p x - lam * t) +
        Real.exp (-(lam * roundingSum c p x) - lam * t)) ≤
      2 * Real.exp (4 * lam ^ 2 * ∑ e, p e - lam * t) := by
  have hmgf : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∑ x : ι → Bool, roundingWt p x * Real.exp (σ * lam * roundingSum c p x) ≤
        Real.exp (4 * lam ^ 2 * ∑ e, p e) := by
    intro σ hσ
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hc' : ∀ e, |σ * lam * c e| ≤ 1 := by
      intro e
      rw [abs_mul, abs_mul, hσ1, abs_of_pos hlam]
      nlinarith [hc e, abs_nonneg (c e)]
    calc ∑ x : ι → Bool, roundingWt p x * Real.exp (σ * lam * roundingSum c p x)
        = ∑ x : ι → Bool, roundingWt p x *
            Real.exp (roundingSum (fun e => σ * lam * c e) p x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [rounding_sum_smul]
      _ ≤ Real.exp (∑ e, (σ * lam * c e) ^ 2 * p e) := rounding_mgf p _ hp0 hp1 hc'
      _ ≤ Real.exp (4 * lam ^ 2 * ∑ e, p e) := by
          apply Real.exp_le_exp.mpr
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun e _ => ?_
          have hce : c e ^ 2 ≤ 4 := by nlinarith [abs_le.mp (hc e), sq_abs (c e)]
          have : (σ * lam * c e) ^ 2 ≤ 4 * lam ^ 2 := by
            have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
            calc (σ * lam * c e) ^ 2 = σ ^ 2 * lam ^ 2 * c e ^ 2 := by ring
              _ = lam ^ 2 * c e ^ 2 := by rw [hσ2, one_mul]
              _ ≤ lam ^ 2 * 4 := mul_le_mul_of_nonneg_left hce (sq_nonneg _)
              _ = 4 * lam ^ 2 := by ring
          exact mul_le_mul_of_nonneg_right this (hp0 e)
  have e1 := hmgf 1 (Or.inl rfl)
  have e2 := hmgf (-1) (Or.inr rfl)
  calc ∑ x : ι → Bool, roundingWt p x * (Real.exp (lam * roundingSum c p x - lam * t) +
        Real.exp (-(lam * roundingSum c p x) - lam * t))
      = Real.exp (-(lam * t)) *
          (∑ x : ι → Bool, roundingWt p x * Real.exp (1 * lam * roundingSum c p x) +
            ∑ x : ι → Bool, roundingWt p x * Real.exp (-1 * lam * roundingSum c p x)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [show lam * roundingSum c p x - lam * t =
              1 * lam * roundingSum c p x + -(lam * t) by ring,
          show -(lam * roundingSum c p x) - lam * t =
              -1 * lam * roundingSum c p x + -(lam * t) by ring,
          Real.exp_add, Real.exp_add]
        ring
    _ ≤ Real.exp (-(lam * t)) *
          (Real.exp (4 * lam ^ 2 * ∑ e, p e) + Real.exp (4 * lam ^ 2 * ∑ e, p e)) := by
        gcongr
    _ = 2 * Real.exp (4 * lam ^ 2 * ∑ e, p e - lam * t) := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring

/-- **Union bound.** If the total failure weight is below one, some configuration satisfies all
the two-sided bounds `|∑_e c_{j,e} (x_e - p_e)| ≤ t` simultaneously. -/
lemma rounding_union (p : ι → ℝ) (c : J → ι → ℝ) (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    (hc : ∀ j e, |c j e| ≤ 2) {lam t : ℝ} (hlam : 0 < lam) (hlam1 : 2 * lam ≤ 1)
    (hsmall : (Fintype.card J : ℝ) * (2 * Real.exp (4 * lam ^ 2 * ∑ e, p e - lam * t)) < 1) :
    ∃ x : ι → Bool, ∀ j, |roundingSum (c j) p x| ≤ t := by
  by_contra hcon
  push Not at hcon
  have hF0 : ∀ j x, 0 ≤ Real.exp (lam * roundingSum (c j) p x - lam * t) +
      Real.exp (-(lam * roundingSum (c j) p x) - lam * t) := fun j x => by positivity
  have hF1 : ∀ x : ι → Bool, 1 ≤ ∑ j, (Real.exp (lam * roundingSum (c j) p x - lam * t) +
      Real.exp (-(lam * roundingSum (c j) p x) - lam * t)) := by
    intro x
    obtain ⟨j, hj⟩ := hcon x
    have h1 : 1 ≤ Real.exp (lam * roundingSum (c j) p x - lam * t) +
        Real.exp (-(lam * roundingSum (c j) p x) - lam * t) := by
      rcases lt_abs.mp hj with h | h
      · have : 1 ≤ Real.exp (lam * roundingSum (c j) p x - lam * t) :=
          Real.one_le_exp (by nlinarith)
        linarith [Real.exp_pos (-(lam * roundingSum (c j) p x) - lam * t)]
      · have : 1 ≤ Real.exp (-(lam * roundingSum (c j) p x) - lam * t) :=
          Real.one_le_exp (by nlinarith)
        linarith [Real.exp_pos (lam * roundingSum (c j) p x - lam * t)]
    exact le_trans h1 (Finset.single_le_sum (fun j _ => hF0 j x) (mem_univ j))
  have hmain : (1 : ℝ) ≤
      (Fintype.card J : ℝ) * (2 * Real.exp (4 * lam ^ 2 * ∑ e, p e - lam * t)) := by
    calc (1 : ℝ) = ∑ x : ι → Bool, roundingWt p x := (rounding_wt_sum p).symm
      _ ≤ ∑ x : ι → Bool, roundingWt p x * ∑ j, (Real.exp (lam * roundingSum (c j) p x - lam * t) +
            Real.exp (-(lam * roundingSum (c j) p x) - lam * t)) :=
          Finset.sum_le_sum fun x _ =>
            le_mul_of_one_le_right (rounding_wt_nonneg hp0 hp1 x) (hF1 x)
      _ = ∑ j, ∑ x : ι → Bool, roundingWt p x *
            (Real.exp (lam * roundingSum (c j) p x - lam * t) +
              Real.exp (-(lam * roundingSum (c j) p x) - lam * t)) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ _j : J, 2 * Real.exp (4 * lam ^ 2 * ∑ e, p e - lam * t) :=
          Finset.sum_le_sum fun j _ => rounding_tail p (c j) hp0 hp1 (hc j) hlam hlam1
      _ = _ := by simp
  linarith

end Chernoff

/-! ## The random graph with edge probabilities `D K_ij` -/

section RandomGraph

variable {n : ℕ}

/-- Edge probabilities `p_{(i,j)} = D K_ij` for `i < j` (and `0` on the other ordered pairs). -/
def roundingP (D : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) (e : Fin n × Fin n) : ℝ :=
  if e.1 < e.2 then D * K e.1 e.2 else 0

/-- Coefficients `z_i y_j + z_j y_i` (for `i < j`) of the bilinear sign form of a pair of sign
vectors `(z, y)`. -/
def roundingC (zy : (Fin n → Bool) × (Fin n → Bool)) (e : Fin n × Fin n) : ℝ :=
  if e.1 < e.2 then spin (zy.1 e.1) * spin (zy.2 e.2) + spin (zy.1 e.2) * spin (zy.2 e.1)
  else 0

/-- The simple graph of an edge configuration `x` (only the coordinates `(i, j)`, `i < j`,
are read). -/
def roundingGraph (x : Fin n × Fin n → Bool) : SimpleGraph (Fin n) where
  Adj i j := (i < j ∧ x (i, j) = true) ∨ (j < i ∧ x (j, i) = true)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

/-- The centered adjacency matrix `A - D K` with the diagonal of `D K` removed. -/
noncomputable def roundingM (x : Fin n × Fin n → Bool) (D : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  roundingAdj (roundingGraph x) i j - D * K i j + (if i = j then D * K i j else 0)

/-- The bilinear sign form `z^T M y`. -/
def roundingBilin (M : Matrix (Fin n) (Fin n) ℝ) (z y : Fin n → Bool) : ℝ :=
  ∑ i, ∑ j, M i j * spin (z i) * spin (y j)

lemma rounding_abs_spin (b : Bool) : |spin b| = 1 := by
  cases b <;> simp [spin]

lemma rounding_spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> simp [spin]

lemma rounding_abs_c (zy : (Fin n → Bool) × (Fin n → Bool)) (e : Fin n × Fin n) :
    |roundingC zy e| ≤ 2 := by
  unfold roundingC
  split_ifs
  · calc |spin (zy.1 e.1) * spin (zy.2 e.2) + spin (zy.1 e.2) * spin (zy.2 e.1)|
        ≤ |spin (zy.1 e.1) * spin (zy.2 e.2)| + |spin (zy.1 e.2) * spin (zy.2 e.1)| :=
          abs_add_le _ _
      _ = 2 := by simp only [abs_mul, rounding_abs_spin]; norm_num
  · simp

lemma rounding_adj_graph_of_lt (x : Fin n × Fin n → Bool) {i j : Fin n} (h : i < j) :
    roundingAdj (roundingGraph x) i j = roundingBit (x (i, j)) := by
  have hiff : (roundingGraph x).Adj i j ↔ x (i, j) = true := by
    constructor
    · rintro (⟨_, hx⟩ | ⟨hji, _⟩)
      · exact hx
      · exact absurd (h.trans hji) (lt_irrefl _)
    · intro hx
      exact Or.inl ⟨h, hx⟩
  cases hx : x (i, j)
  · rw [rounding_adj_of_not_adj (by rw [hiff, hx]; simp)]; rfl
  · rw [rounding_adj_of_adj (hiff.mpr hx)]; rfl

/-- The bilinear sign form of the centered adjacency matrix is the centered linear statistic
with coefficients `z_i y_j + z_j y_i`. -/
lemma rounding_bilin_eq (x : Fin n × Fin n → Bool) (D : ℕ) {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsSymm) (z y : Fin n → Bool) :
    roundingBilin (roundingM x D K) z y = roundingSum (roundingC (z, y)) (roundingP D K) x := by
  let U : Fin n → Fin n → ℝ := fun i j =>
    if i < j then roundingBit (x (i, j)) - D * K i j else 0
  have hM : ∀ i j, roundingM x D K i j = U i j + U j i := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [roundingM, U, rounding_adj_graph_of_lt x h, h, ↓reduceIte, h.ne,
        not_lt.mpr h.le]
    · simp only [roundingM, U, lt_irrefl, ↓reduceIte,
        rounding_adj_of_not_adj ((roundingGraph x).loopless.irrefl i)]
      ring_nf
    · have hadj : roundingAdj (roundingGraph x) i j = roundingBit (x (j, i)) := by
        rw [rounding_adj_comm]
        exact rounding_adj_graph_of_lt x h
      simp only [roundingM, U, hadj, h, ↓reduceIte, h.ne', not_lt.mpr h.le, hK.apply i j]
      ring
  have hswap : ∑ i, ∑ j, U j i * spin (z i) * spin (y j) =
      ∑ i, ∑ j, U i j * spin (z j) * spin (y i) := Finset.sum_comm
  unfold roundingBilin roundingSum
  rw [Fintype.sum_prod_type]
  simp_rw [hM, add_mul, Finset.sum_add_distrib]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [roundingC, roundingP, U]
  split_ifs <;> ring

/-- The total degree defect of the configuration graph is controlled by the bilinear sign forms
(take `y = 1` and `z` the signs of the row sums) plus the missing diagonal. -/
lemma rounding_defect_le (x : Fin n × Fin n → Bool) (D : ℕ) {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsStochSymm K) {b : ℝ} (hKb : ∀ i j, K i j ≤ b) {t : ℝ}
    (ht : ∀ z y, |roundingBilin (roundingM x D K) z y| ≤ t) :
    roundingDefect (roundingGraph x) D ≤ t + n * (D * b) := by
  let r : Fin n → ℝ := fun i => ∑ j, roundingM x D K i j
  have hdeg : ∀ i, roundingDeg (roundingGraph x) i - D = r i - D * K i i := by
    intro i
    simp only [r, roundingM, roundingDeg]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hK.2.2 i,
      Finset.sum_ite_eq]
    simp
  have heq : roundingBilin (roundingM x D K) (fun i => decide (0 ≤ r i)) (fun _ => true) =
      ∑ i, |r i| := by
    unfold roundingBilin
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : ∀ j, roundingM x D K i j * spin (decide (0 ≤ r i)) * spin true =
        spin (decide (0 ≤ r i)) * roundingM x D K i j := by
      intro j; simp only [spin, ↓reduceIte]; ring
    simp_rw [hs]
    rw [← Finset.mul_sum]
    by_cases h : 0 ≤ r i
    · simp only [spin, h, decide_true, ↓reduceIte, one_mul, abs_of_nonneg h, r]
    · simp only [spin, h, decide_false, Bool.false_eq_true, ↓reduceIte, abs_of_neg (not_le.mp h),
        r]
      ring
  have hr : ∑ i, |r i| ≤ t := by
    rw [← heq]
    exact le_trans (le_abs_self _) (ht _ _)
  unfold roundingDefect
  calc ∑ i, |roundingDeg (roundingGraph x) i - D| ≤ ∑ i, (|r i| + D * b) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hdeg]
        have h1 : 0 ≤ (D : ℝ) * K i i := mul_nonneg (Nat.cast_nonneg _) (hK.2.1 i i)
        have h2 : (D : ℝ) * K i i ≤ D * b := mul_le_mul_of_nonneg_left (hKb i i) (Nat.cast_nonneg _)
        calc |r i - D * K i i| ≤ |r i| + |(D : ℝ) * K i i| := abs_sub _ _
          _ ≤ |r i| + D * b := by rw [abs_of_nonneg h1]; linarith
    _ = ∑ i, |r i| + n * (D * b) := by rw [Finset.sum_add_distrib]; simp
    _ ≤ t + n * (D * b) := by linarith

/-- The sign form of `S - K`, `S` the walk matrix of `G`, splits into the graph distance to the
configuration graph, the bilinear form of the centered adjacency matrix and the diagonal. -/
lemma rounding_signForm_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n × Fin n → Bool) {D : ℕ} (hD : 0 < D) (K : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → Bool) :
    |signForm (walkMatrix G D - K) z| ≤
      roundingDist G (roundingGraph x) / D + |roundingBilin (roundingM x D K) z z| / D +
        |∑ i, K i i| := by
  have hD' : (D : ℝ) ≠ 0 := by positivity
  have hDpos : (0 : ℝ) < D := by positivity
  have hW : ∀ i j, walkMatrix G D i j = roundingAdj G i j / D := by
    intro i j
    unfold walkMatrix
    by_cases h : G.Adj i j
    · simp only [h, ↓reduceIte, rounding_adj_of_adj h, one_div]
    · simp only [h, ↓reduceIte, rounding_adj_of_not_adj h, zero_div]
  have hterm : ∀ i j, (walkMatrix G D - K) i j * spin (z i) * spin (z j) =
      (roundingAdj G i j - roundingAdj (roundingGraph x) i j) * spin (z i) * spin (z j) / D +
      roundingM x D K i j * spin (z i) * spin (z j) / D -
      (if i = j then K i j * spin (z i) * spin (z j) else 0) := by
    intro i j
    rw [Matrix.sub_apply, hW]
    unfold roundingM
    split_ifs <;> field_simp <;> ring
  have hdiag : ∑ i, ∑ j, (if i = j then K i j * spin (z i) * spin (z j) else 0) = ∑ i, K i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]
    simp [mul_assoc, rounding_spin_mul_self]
  have hsplit : signForm (walkMatrix G D - K) z =
      (∑ i, ∑ j, (roundingAdj G i j - roundingAdj (roundingGraph x) i j) * spin (z i) *
        spin (z j)) / D + roundingBilin (roundingM x D K) z z / D - ∑ i, K i i := by
    unfold signForm roundingBilin
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hdiag, Finset.sum_div, Finset.sum_div]
    simp_rw [Finset.sum_div]
  have hA : |∑ i, ∑ j, (roundingAdj G i j - roundingAdj (roundingGraph x) i j) * spin (z i) *
      spin (z j)| ≤ roundingDist G (roundingGraph x) := by
    unfold roundingDist
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, rounding_abs_spin, rounding_abs_spin, mul_one, mul_one]
  rw [hsplit]
  calc |(∑ i, ∑ j, (roundingAdj G i j - roundingAdj (roundingGraph x) i j) * spin (z i) *
        spin (z j)) / D + roundingBilin (roundingM x D K) z z / D - ∑ i, K i i|
      ≤ |(∑ i, ∑ j, (roundingAdj G i j - roundingAdj (roundingGraph x) i j) * spin (z i) *
          spin (z j)) / D| + |roundingBilin (roundingM x D K) z z / D| + |∑ i, K i i| := by
        refine le_trans (abs_sub _ _) ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ roundingDist G (roundingGraph x) / D + |roundingBilin (roundingM x D K) z z| / D +
          |∑ i, K i i| := by
        rw [abs_div, abs_div, abs_of_pos hDpos]
        gcongr

end RandomGraph

/-! ## Assembly -/

section Assembly

lemma rounding_card_pairs (n : ℕ) :
    (Fintype.card ((Fin n → Bool) × (Fin n → Bool)) : ℝ) = 2 ^ n * 2 ^ n := by
  simp [Fintype.card_prod]

/-- `4^n · 2 e^{-7n} < 1` for `n ≥ 1`. -/
lemma rounding_small (n : ℕ) (hn : 0 < n) {A : ℝ} (hA : A ≤ -(7 * n)) :
    (2 ^ n * 2 ^ n : ℝ) * (2 * Real.exp A) < 1 := by
  have h7 : (8 : ℝ) < Real.exp 7 := by
    have := Real.add_one_lt_exp (by norm_num : (7 : ℝ) ≠ 0)
    linarith
  have hpow : (8 : ℝ) ^ n < Real.exp 7 ^ n := pow_lt_pow_left₀ h7 (by norm_num) (by omega)
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h8 : (8 : ℝ) ^ n = 2 ^ n * 2 ^ n * 2 ^ n := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  have hexp : Real.exp A ≤ (Real.exp 7 ^ n)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hE : 0 < Real.exp 7 ^ n := by positivity
  have hpow2 : (0 : ℝ) < 2 ^ n * 2 ^ n := by positivity
  calc (2 ^ n * 2 ^ n : ℝ) * (2 * Real.exp A) ≤ (2 ^ n * 2 ^ n) * (2 * (Real.exp 7 ^ n)⁻¹) := by
        gcongr
    _ = (2 ^ n * 2 ^ n * 2) / Real.exp 7 ^ n := by ring
    _ < 1 := by
        rw [div_lt_one hE]
        have : (2 ^ n * 2 ^ n * 2 : ℝ) ≤ 8 ^ n := by
          rw [h8]
          exact mul_le_mul_of_nonneg_left h2n hpow2.le
        linarith

/-- The parameters: with `D = 2 ⌊b^{-1/2}/2⌋` and `b ≤ 1/16`, `D` is even, `D ≥ 4` and
`D² b ≤ 1`. -/
lemma rounding_D_facts {b : ℝ} (hb : 0 < b) (hb0 : b ≤ 1 / 16) :
    Even (2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊) ∧ 4 ≤ 2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊ ∧
      (((2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊ : ℕ) : ℝ)) ^ 2 * b ≤ 1 := by
  have hy : b ^ (-(1 / 2 : ℝ)) = (Real.sqrt b)⁻¹ := by
    rw [Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsb4 : Real.sqrt b ≤ 1 / 4 := by
    have h16 : Real.sqrt (1 / 16) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h16]
    exact Real.sqrt_le_sqrt hb0
  have hy4 : 4 ≤ b ^ (-(1 / 2 : ℝ)) := by
    rw [hy]
    have := inv_anti₀ hsb hsb4
    norm_num at this
    linarith
  have hy2 : (b ^ (-(1 / 2 : ℝ))) ^ 2 * b = 1 := by
    rw [hy, inv_pow, Real.sq_sqrt hb.le, inv_mul_cancel₀ hb.ne']
  generalize b ^ (-(1 / 2 : ℝ)) = y at hy4 hy2 ⊢
  refine ⟨even_two_mul _, ?_, ?_⟩
  · have : 2 ≤ ⌊y / 2⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  · have hfl : (⌊y / 2⌋₊ : ℝ) ≤ y / 2 := Nat.floor_le (by linarith)
    have hD : ((2 * ⌊y / 2⌋₊ : ℕ) : ℝ) ≤ y := by push_cast; linarith
    have hD0 : (0 : ℝ) ≤ ((2 * ⌊y / 2⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((2 * ⌊y / 2⌋₊ : ℕ) : ℝ) ^ 2 * b ≤ y ^ 2 * b := by gcongr
      _ = 1 := hy2

lemma rounding_p_nonneg {n D : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsStochSymm K)
    (e : Fin n × Fin n) : 0 ≤ roundingP D K e := by
  unfold roundingP
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (hK.2.1 _ _)
  · exact le_rfl

lemma rounding_p_le_one {n D : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {b : ℝ}
    (hKb : ∀ i j, K i j ≤ b) (hDb : (D : ℝ) * b ≤ 1) (e : Fin n × Fin n) :
    roundingP D K e ≤ 1 := by
  unfold roundingP
  split_ifs
  · calc (D : ℝ) * K e.1 e.2 ≤ D * b := mul_le_mul_of_nonneg_left (hKb _ _) (Nat.cast_nonneg _)
      _ ≤ 1 := hDb
  · norm_num

lemma rounding_p_sum {n D : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsStochSymm K) :
    ∑ e, roundingP D K e ≤ n * D := by
  calc ∑ e, roundingP D K e ≤ ∑ e : Fin n × Fin n, (D : ℝ) * K e.1 e.2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        unfold roundingP
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (Nat.cast_nonneg _) (hK.2.1 _ _)
    _ = n * D := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, hK.2.2]
        simp
        ring

/-- A configuration of the random graph whose centered bilinear sign forms are all at most
`16 n √D`. -/
lemma rounding_good_config {n D : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {b : ℝ} (hn : 0 < n)
    (hK : IsStochSymm K) (hKb : ∀ i j, K i j ≤ b) (hD1 : 1 ≤ D) (hDb : (D : ℝ) * b ≤ 1) :
    ∃ x : Fin n × Fin n → Bool, ∀ z y : Fin n → Bool,
      |roundingBilin (roundingM x D K) z y| ≤ 16 * n * Real.sqrt D := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
  have hs2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
  have hs1 : 1 ≤ Real.sqrt D := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hD1)
  have hlam : 0 < 1 / (2 * Real.sqrt D) := by positivity
  have hlam1 : 2 * (1 / (2 * Real.sqrt D)) ≤ 1 := by
    rw [show 2 * (1 / (2 * Real.sqrt D)) = 1 / Real.sqrt D by field_simp]
    rw [div_le_one hs]
    exact hs1
  have hA : 4 * (1 / (2 * Real.sqrt D)) ^ 2 * ∑ e, roundingP D K e -
      1 / (2 * Real.sqrt D) * (16 * n * Real.sqrt D) ≤ -(7 * n) := by
    have e1 : 4 * (1 / (2 * Real.sqrt D)) ^ 2 * ∑ e, roundingP D K e =
        (∑ e, roundingP D K e) / Real.sqrt D ^ 2 := by
      field_simp
      ring
    have e2 : 1 / (2 * Real.sqrt D) * (16 * n * Real.sqrt D) = 8 * n := by
      field_simp
      ring
    rw [e1, e2, hs2]
    have : (∑ e, roundingP D K e) / D ≤ n := by
      rw [div_le_iff₀ hDpos]
      exact rounding_p_sum hK
    linarith
  have hsmall := rounding_small n hn hA
  rw [← rounding_card_pairs n] at hsmall
  obtain ⟨x, hx⟩ := rounding_union (roundingP D K) roundingC (rounding_p_nonneg hK)
    (rounding_p_le_one hKb hDb) rounding_abs_c hlam hlam1 hsmall
  refine ⟨x, fun z y => ?_⟩
  rw [rounding_bilin_eq x D hK.1 z y]
  exact hx (z, y)

/-- The rounding statement for a fixed even `D ≥ 4` with `D² b ≤ 1`, with constant `80`. -/
lemma rounding_main {n D : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hK : IsStochSymm K) (hKb : ∀ i j, K i j ≤ b) (hDe : Even D) (hD4 : 4 ≤ D)
    (hDb : (D : ℝ) ^ 2 * b ≤ 1) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.IsRegularOfDegree D ∧
      ∀ z : Fin n → Bool, |signForm (walkMatrix G D - K) z| / n ≤
        80 * ((D : ℝ) ^ (-(1 / 2 : ℝ)) + b) := by
  have hrhs : 0 ≤ 80 * ((D : ℝ) ^ (-(1 / 2 : ℝ)) + b) := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⊥, inferInstance, fun v => v.elim0, fun z => ?_⟩
    simp only [Nat.cast_zero, div_zero]
    exact hrhs
  have hD4' : (4 : ℝ) ≤ D := by exact_mod_cast hD4
  have hDpos : (0 : ℝ) < D := by linarith
  have hDb1 : (D : ℝ) * b ≤ 1 := by nlinarith
  have hnb : 1 ≤ (n : ℝ) * b := by
    let i₀ : Fin n := ⟨0, hn⟩
    calc (1 : ℝ) = ∑ j, K i₀ j := (hK.2.2 i₀).symm
      _ ≤ ∑ _j : Fin n, b := Finset.sum_le_sum fun j _ => hKb i₀ j
      _ = n * b := by simp
  have hDn : D < n := by
    have h1 : (D : ℝ) ^ 2 ≤ n := by
      have := mul_le_mul_of_nonneg_left hnb (sq_nonneg (D : ℝ))
      have := mul_le_mul_of_nonneg_left hDb (Nat.cast_nonneg n)
      nlinarith
    have h2 : (D : ℝ) < (D : ℝ) ^ 2 := by nlinarith
    exact_mod_cast (lt_of_lt_of_le h2 h1)
  obtain ⟨x, ht⟩ := rounding_good_config hn hK hKb (by omega) hDb1
  have hdef := rounding_defect_le x D hK hKb ht
  obtain ⟨G, hGreg, hGd⟩ := rounding_repair hDe hDn (roundingGraph x)
  let hdec : DecidableRel G.Adj := Classical.decRel _
  refine ⟨G, hdec, ?_, ?_⟩
  · intro v
    have := rounding_deg_eq_degree G v
    rw [hGreg v] at this
    exact_mod_cast this.symm
  · intro z
    have hsf := rounding_signForm_le G x (by omega : 0 < D) K z
    have hdiagK : |∑ i, K i i| ≤ n * b := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hK.2.1 i i)]
      calc ∑ i, K i i ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ => hKb i i
        _ = n * b := by simp
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
    have hs2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos.le
    have hrpow : (D : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt D := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, one_div]
    rw [div_le_iff₀ hnpos, hrpow]
    have h1 : roundingDist G (roundingGraph x) / D ≤
        4 * (16 * n * Real.sqrt D + n * (D * b)) / D := by
      gcongr
      linarith
    have h2 : |roundingBilin (roundingM x D K) z z| / D ≤ 16 * n * Real.sqrt D / D := by
      gcongr
      exact ht z z
    have h3 : 4 * (16 * n * Real.sqrt D + n * (D * b)) / D + 16 * n * Real.sqrt D / D + n * b =
        80 * n * (1 / Real.sqrt D) + 5 * n * b := by
      have key : ∀ s : ℝ, 0 < s → ∀ Dr : ℝ, Dr = s ^ 2 →
          4 * (16 * n * s + n * (Dr * b)) / Dr + 16 * n * s / Dr + n * b =
            80 * n * (1 / s) + 5 * n * b := by
        intro s hs0 Dr hDr
        subst hDr
        field_simp
        ring
      exact key _ hs _ hs2.symm
    have hfin : 80 * n * (1 / Real.sqrt D) + 5 * n * b ≤ 80 * (1 / Real.sqrt D + b) * n := by
      have : 0 ≤ (n : ℝ) * b := by positivity
      nlinarith
    linarith

end Assembly

/-- Rounding to a regular graph: for all sufficiently small `b`, with `D` the largest even
integer `≤ b^{-1/2}`,
every symmetric nonnegative stochastic `K` with entries `≤ b` has a simple `D`-regular graph `B`
with `max_z |z^T (B - K) z| / n ≤ C (D^{-1/2} + b)`, for an absolute constant `C`. -/
theorem lemma_2_2_proof : ∃ C : ℝ, 0 < C ∧ ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), IsStochSymm K → (∀ i j, K i j ≤ b) →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsRegularOfDegree (2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊) ∧
        ∀ z : Fin n → Bool,
          |signForm (walkMatrix G (2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊) - K) z| / n ≤
            C * (((2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + b) := by
  refine ⟨80, by norm_num, 1 / 16, by norm_num, fun b hb hb0 n K hK hKb => ?_⟩
  obtain ⟨hDe, hD4, hDb⟩ := rounding_D_facts hb hb0
  exact rounding_main hb.le hK hKb hDe hD4 hDb

end SpinGlassHighDim
