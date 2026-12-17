-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.Temperature
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # In-support variance directions

For a perturbation of size t, dominate the squared amplitudes off the diagonal
by (1 + (Ct)²) J + 2t Φ. Adding 2|t|C/D to the diagonal takes care of the
separate diagonal bound. The resulting row sum is constant, so a single
normalization suffices. The pressure inequality uses the original Gibbs
measure as its trial measure. -/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory Filter Topology
noncomputable section

namespace Spectral

variable {n : ℕ} (J Φ : Matrix (Fin n) (Fin n) ℝ) (C t d : ℝ)

def rowScale := 1 + (C * t) ^ 2 + 2 * |t| * C * d

def normalizedDirection : Matrix (Fin n) (Fin n) ℝ :=
  (rowScale C t d)⁻¹ •
    ((1 + (C * t) ^ 2) • J + (2 * t) • Φ + (2 * |t| * C * d) • 1)

theorem rowScale_ge (hC : 0 ≤ C) (hd : 0 ≤ d) : 1 ≤ rowScale C t d := by
  unfold rowScale
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

theorem scaled_off_diag (hC : 0 ≤ C) (hd : 0 ≤ d) (i j : Fin n) (hij : i ≠ j) :
    rowScale C t d * normalizedDirection J Φ C t d i j =
      (1 + (C * t) ^ 2) * J i j + 2 * t * Φ i j := by
  have hp := lt_of_lt_of_le zero_lt_one (rowScale_ge C t d hC hd)
  simp [normalizedDirection, hij, mul_inv_cancel_left₀ hp.ne']

theorem direction_kernel (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hJ : IsStochSymm J) (hmax : ∀ i j, J i j ≤ d)
    (hsymm : Φ.IsSymm) (hrow : ∀ i, ∑ j, Φ i j = 0)
    (hoff : ∀ i j, i ≠ j → |Φ i j| ≤ C * J i j)
    (hdiag : ∀ i, |Φ i i| ≤ C * d) :
    IsStochSymm (normalizedDirection J Φ C t d) ∧
    ∀ i j, normalizedDirection J Φ C t d i j ≤ (1 + (C * t) ^ 2 + 4 * |t| * C) * d := by
  have hs := rowScale_ge C t d hC hd
  have hp := zero_lt_one.trans_le hs
  have haux (i j : Fin n) : |2 * t * Φ i j| = 2 * |t| * |Φ i j| := by
    simp [abs_mul]
  have hraw (i j : Fin n) : 0 ≤ (1 + (C * t) ^ 2) * J i j +
      2 * t * Φ i j + 2 * |t| * C * d * (if i = j then (1 : ℝ) else 0) := by
    split_ifs with hij
    · subst j
      have hh := mul_le_mul_of_nonneg_left (hdiag i) (show 0 ≤ 2 * |t| by positivity)
      have hj := mul_nonneg (show (0:ℝ) ≤ 1 + (C * t) ^ 2 by positivity) (hJ.2.1 i i)
      nlinarith only [hh, hj, haux i i, neg_le_abs (2 * t * Φ i i)]
    · have ha : 2 * |t| * C ≤ 1 + (C * t) ^ 2 := by
        nlinarith only [sq_nonneg (1 - |t| * C), congrArg (fun u => u * C^2) (sq_abs t)]
      have hh := mul_le_mul_of_nonneg_left (hoff i j hij) (show 0 ≤ 2 * |t| by positivity)
      nlinarith only [hh, haux i j, neg_le_abs (2 * t * Φ i j),
        mul_le_mul_of_nonneg_right ha (hJ.2.1 i j)]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact (((hJ.1.smul _).add (hsymm.smul _)).add (Matrix.isSymm_one.smul _)).smul _
  · intro i j
    simp only [normalizedDirection, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.one_apply]
    exact mul_nonneg (inv_nonneg.mpr hp.le) (hraw i j)
  · intro i
    simp only [normalizedDirection, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.one_apply, ← Finset.mul_sum, Finset.sum_add_distrib, hJ.2.2, hrow,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one, mul_zero, add_zero]
    exact inv_mul_cancel₀ hp.ne'
  · intro i j
    simp only [normalizedDirection, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.one_apply]
    apply le_trans (mul_le_of_le_one_left (hraw i j) (inv_le_one_of_one_le₀ hs))
    have hu : |Φ i j| ≤ C * d := by
      by_cases e : i = j
      · subst j; exact hdiag i
      · exact (hoff i j e).trans (mul_le_mul_of_nonneg_left (hmax i j) hC)
    have hu' := (le_abs_self (2 * t * Φ i j)).trans ((haux i j).le.trans
      (mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 * |t| by positivity)))
    have hv := mul_le_mul_of_nonneg_left (hmax i j)
      (show 0 ≤ 1 + (C * t) ^ 2 by positivity)
    split_ifs <;> nlinarith only [hu', hv, show 0 ≤ |t| * C * d by positivity]

theorem amplitude_lower (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hJ : IsStochSymm J) (hB : IsStochSymm (normalizedDirection J Φ C t d))
    (hoff : ∀ i j, i ≠ j → |Φ i j| ≤ C * J i j)
    (i j : Fin n) (hij : i ≠ j) :
    J i j + t * Φ i j ≤
      Real.sqrt (rowScale C t d) * Real.sqrt (normalizedDirection J Φ C t d i j) *
        Real.sqrt (J i j) := by
  have hp := zero_lt_one.trans_le (rowScale_ge C t d hC hd)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt (hB.2.1 i j), Real.sq_sqrt (hJ.2.1 i j),
    scaled_off_diag J Φ C t d hC hd i j hij]
  have hy := pow_le_pow_left₀ (abs_nonneg _) (hoff i j hij) 2
  rw [sq_abs] at hy
  nlinarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg t)]

theorem direction_support (hC : 0 ≤ C) (hd : 0 ≤ d) (hn : 0 < n)
    (hJ : IsStochSymm J) (hB : IsStochSymm (normalizedDirection J Φ C t d))
    (hsymm : Φ.IsSymm) (hrow : ∀ i, ∑ j, Φ i j = 0)
    (hoff : ∀ i j, i ≠ j → |Φ i j| ≤ C * J i j) (β h : ℝ) :
    t * (-(β ^ 2 / 2) * overlapMoment J Φ β h) ≤
      Real.sqrt (rowScale C t d) *
        (pressure (normalizedDirection J Φ C t d) β h - pressure J β h) +
          (β ^ 2 / 2) * (rowScale C t d - 1) := by
  let s := Real.sqrt (rowScale C t d)
  let r := β ^ 2 * (1 - s)
  have h1 : 1 ≤ s := Real.one_le_sqrt.mpr (rowScale_ge C t d hC hd)
  have h2 : s ≤ rowScale C t d := by
    have hs : s ^ 2 = rowScale C t d := Real.sq_sqrt (zero_le_one.trans (rowScale_ge C t d hC hd))
    nlinarith
  have hb := scaled_support J β h (normalizedDirection J Φ C t d) β s (by positivity)
    (r • J + (β ^ 2 * t) • Φ) ((hJ.1.smul _).add (hsymm.smul _)) r
    (by intro i; simp [Matrix.add_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hJ.2.2, hrow])
    hn (by
      intro p
      have ht := amplitude_lower J Φ C t d hC hd hJ hB hoff p.1.1 p.1.2 p.2.ne
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, r, s, amplitudeDiff]
      linear_combination β ^ 2 * ht + β ^ 2 * Real.sqrt (rowScale C t d) *
        Real.sq_sqrt (hJ.2.1 p.1.1 p.1.2))
  rw [moment_combination] at hb
  have hr : r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h1)
  have hz := mul_nonpos_of_nonpos_of_nonneg hr (moment_nonneg J β h hJ)
  change _ ≤ s * _ + _
  unfold r at hb hz
  linarith only [hb, hz, mul_le_mul_of_nonneg_left h2 (sq_nonneg β)]

end Spectral
open Spectral

theorem lemma_3_3_proof (hP : UniformParisiPressure) (w : WalkWeights) (n D : ℕ → ℕ)
    (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj] (hn : ∀ k, 0 < n k)
    (hreg : ∀ k, (G k).IsRegularOfDegree (D k)) (hD : Tendsto D atTop atTop)
    (Φ : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ) (C₀ : ℝ) (hsymm : ∀ k, (Φ k).IsSymm)
    (hrow : ∀ k x, ∑ y, Φ k x y = 0)
    (hoff : ∀ k x y, x ≠ y → |Φ k x y| ≤ C₀ * walkMixture w (walkMatrix (G k) (D k)) x y)
    (hdiag : ∀ k x, |Φ k x x| ≤ C₀ / D k) {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    Tendsto (fun k => overlapMoment (walkMixture w (walkMatrix (G k) (D k))) (Φ k) β h)
      atTop (𝓝 0) := by
  let J := fun k => walkMixture w (walkMatrix (G k) (D k))
  let d := fun k => (D k : ℝ)⁻¹
  let C := |C₀|
  have hC : 0 ≤ C := abs_nonneg _
  have hd (k) : 0 ≤ d k := by unfold d; positivity
  have hD' := hD.eventually (eventually_gt_atTop 0)
  have hJ (k) (hk : 0 < D k) := sec_3_1_kernel_proof (G k) (hreg k) hk w
  have ho (k) (hk : 0 < D k) (i j) (hij : i ≠ j) : |Φ k i j| ≤ C * J k i j :=
    (hoff k i j hij).trans (mul_le_mul_of_nonneg_right (le_abs_self _) ((hJ k hk).1.2.1 i j))
  have ha (k i) : |Φ k i i| ≤ C * d k := by
    rw [← div_eq_mul_inv]
    exact (hdiag k i).trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
  have hquad : HasDerivAt (fun t : ℝ => β ^ 2 / 2 * (C * t) ^ 2) 0 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul C).pow 2).const_mul (β ^ 2 / 2)
  have hv : Tendsto (fun k => -(β ^ 2 / 2) * overlapMoment (J k) (Φ k) β h)
      atTop (𝓝 0) := by
    apply support_limit hquad
    refine Eventually.of_forall fun t => ?_
    let B := fun k => normalizedDirection (J k) (Φ k) C t (d k)
    let r := fun k => rowScale C t (d k)
    have hB (k) (hk : 0 < D k) :=
      direction_kernel (J k) (Φ k) C t (d k) hC (hd k) (hJ k hk).1 (hJ k hk).2
        (hsymm k) (hrow k) (ho k hk) (ha k)
    have ht : Tendsto (fun k => pressure (B k) β h) atTop (𝓝 (parisiSK β h)) := by
      have hb := (degree_limit hD).const_mul (1 + (C * t) ^ 2 + 4 * |t| * C)
      rw [mul_zero] at hb
      exact pressure_limit hP hn B (hD'.mono fun k hk => (hB k hk).1) hb
        (hD'.mono fun k hk => (hB k hk).2) hβ.le h
    have hr : Tendsto r atTop (𝓝 (1 + (C * t) ^ 2)) := by
      simpa only [r, d, rowScale, mul_zero, add_zero] using
        ((degree_limit hD).const_mul (2 * |t| * C)).const_add (1 + (C * t) ^ 2)
    refine ⟨fun k => Real.sqrt (r k) * (pressure (B k) β h - pressure (J k) β h) +
      β ^ 2 / 2 * (r k - 1), ?_, ?_⟩
    · have hz := ht.sub (walk_pressure_limit hP w n D G hn hreg hD hβ.le h)
      simpa using (hr.sqrt.mul hz).add ((hr.sub_const 1).const_mul (β ^ 2 / 2))
    · filter_upwards [hD'] with k hk
      rw [sub_zero]
      exact direction_support (J k) (Φ k) C t (d k) hC (hd k) (hn k) (hJ k hk).1
        (hB k hk).1 (hsymm k) (hrow k) (ho k hk) β h
  have hu := hv.div_const (-(β ^ 2 / 2))
  rw [zero_div] at hu
  have hne : -(β ^ 2 / 2) ≠ 0 := neg_ne_zero.mpr (by positivity)
  exact hu.congr' (Eventually.of_forall fun _ => mul_div_cancel_left₀ _ hne)

end
end SpinGlassHighDim
