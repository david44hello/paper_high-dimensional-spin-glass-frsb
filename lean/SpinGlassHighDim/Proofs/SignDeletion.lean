-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.BondRemoval
public import SpinGlassHighDim.Proofs.SignExpansion
public import SpinGlassHighDim.Proofs.CutEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Simultaneous control of all sign coefficients containing a given bond set -/

@[expose] public section
noncomputable section
namespace SpinGlassHighDim.SignNoise
open Finset
open scoped BigOperators


variable {E M : Type} [Fintype E] [DecidableEq E] [Fintype M] [DecidableEq M]

def removalCost : ℕ → ℝ
  | 0 => 1
  | k + 1 => 4 * 2 ^ k * removalCost k

local notation "Signs" => Bits (E × M)

theorem coeff_contrast {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (A : Ω → E → ℝ) (z : Signs → E → ℝ) (f : Signs → Ω → ℝ)
    (hz : ∀ s i j k, i ≠ j → z (flip (· = (i,k)) s) j = z s j)
    (i : E) (hf : ∀ s k, f (flip (· = (i,k)) s) = f s)
    (U : Finset (E × M)) (hi : i ∈ U.image Prod.fst) :
    coeff (fun s => avg A (z s) (f s)) U =
      coeff (fun s => avg (joint A i) (z s) (contrast A i (z s) (f s))) U := by
  obtain ⟨⟨e,k⟩, hek, h⟩ := mem_image.mp hi
  change e = i at h
  subst e
  have h0 : coeff (fun s => avg A (eraseBond i (z s)) (f s)) U = 0 := by
    refine coeff_irrelevant _ _ _ hek fun s => ?_
    rw [hf]
    have he : eraseBond i (z (flip (· = (i,k)) s)) = eraseBond i (z s) := by
      ext j
      by_cases e : j = i
      · simp [eraseBond, e]
      · simp [eraseBond, e, hz s i j k (Ne.symm e)]
    rw [he]
  simp_rw [← remove_bond]
  unfold coeff at *
  simp only [sub_mul, expect_sub_distrib, h0, sub_zero]

theorem removal_bound (P : Finset E) (z : Signs → E → ℝ)
    (hz : ∀ s i j k, i ≠ j → z (flip (· = (i,k)) s) j = z s j)
    (u : E → ℝ) (hu : ∀ i, 0 ≤ u i) (hzu : ∀ s i, |z s i| ≤ u i) :
    ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (A : Ω → E → ℝ) (f : Signs → Ω → ℝ)
      (B : ℝ) (c : E → ℝ), 0 ≤ B → (∀ i, 0 ≤ c i) →
      (∀ x i, |A x i| ≤ c i) → (∀ s x, |f s x| ≤ B) →
      (∀ i ∈ P, ∀ s k, f (flip (· = (i,k)) s) = f s) →
      ∃ F : Signs → ℝ,
        (∀ U : Finset (E × M), P ⊆ U.image Prod.fst →
          coeff (fun s => avg A (z s) (f s)) U = coeff F U) ∧
        ∀ s, |F s| ≤ B * removalCost P.card * ∏ i ∈ P, (c i * u i) := by
  induction P using Finset.induction_on with
  | empty =>
    intro Ω inst ne A f B c hb hc ha hf hfi
    refine ⟨fun s => avg A (z s) (f s), fun _ _ => rfl, fun s => ?_⟩
    simpa [removalCost] using avg_bound A (z s) (f s) B (hf s)
  | @insert i P hi ih =>
    intro Ω inst ne A f B c hb hc ha hf hfi
    let g := fun s => contrast A i (z s) (f s)
    have hcon (s) (x : Ω × Ω) : |g s x| ≤ 4 * B * (c i * u i) := by
      unfold g contrast
      rw [abs_mul]
      have hh (y : Ω) : |A y i * z s i| ≤ c i * u i := by
        rw [abs_mul]
        exact mul_le_mul (ha y i) (hzu s i) (abs_nonneg _) (hc i)
      have hi' := (imbalance_bound (A x.1 i * z s i) (A x.2 i * z s i)).trans
        ((abs_sub _ _).trans (add_le_add (hh x.1) (hh x.2)))
      exact (mul_le_mul ((abs_sub _ _).trans (add_le_add (hf s x.1) (hf s x.2)))
        hi' (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hinv (j) (hj : j ∈ P) (s k) : g (flip (· = (j,k)) s) = g s := by
      have hji : j ≠ i := by rintro rfl; contradiction
      funext p
      simp only [g, contrast, hz s j i k hji, hfi j (mem_insert_of_mem hj)]
    have ha' (x : Ω × Ω) (e) : |joint A i x e| ≤ 2 * c e := by
      unfold joint
      by_cases h : e = i
      · simp only [ite_eq_left h, add_zero]
        linarith [ha x.1 e, hc e]
      · rw [ite_eq_right h, two_mul]
        exact (abs_add_le _ _).trans (add_le_add (ha x.1 e) (ha x.2 e))
    obtain ⟨F, he, hF⟩ := ih (Ω × Ω) (joint A i) g (4 * B * (c i * u i))
      (fun e => 2 * c e) (by have := hc i; have := hu i; positivity)
      (fun e => mul_nonneg (by norm_num) (hc e)) ha' hcon hinv
    refine ⟨F, ?_, ?_⟩
    · intro U hU
      exact (coeff_contrast A z f hz i (hfi i (mem_insert_self _ _)) U
        (hU (mem_insert_self _ _))).trans (he U ((subset_insert ..).trans hU))
    · intro s
      apply le_trans (hF s)
      rw [prod_insert hi, card_insert_of_notMem hi, removalCost]
      simp only [mul_assoc (2 : ℝ), prod_mul_distrib, prod_const]
      exact le_of_eq (by ring)

theorem sign_mass_bound (P : Finset E) (z : Signs → E → ℝ)
    (hz : ∀ s i j k, i ≠ j → z (flip (· = (i,k)) s) j = z s j)
    (u : E → ℝ) (hu : ∀ i, 0 ≤ u i) (hzu : ∀ s i, |z s i| ≤ u i)
    {Ω : Type} [Fintype Ω] [Nonempty Ω] (A : Ω → E → ℝ) (f : Ω → ℝ)
    (c : E → ℝ) (hc : ∀ i, 0 ≤ c i) (ha : ∀ x i, |A x i| ≤ c i)
    (hf : ∀ x, |f x| ≤ 1) :
    (∑ U : Finset (E × M), if P ⊆ U.image Prod.fst then
        coeff (fun s => avg A (z s) f) U ^ 2 else 0) ≤
      removalCost P.card ^ 2 * ∏ i ∈ P, (c i * u i) ^ 2 := by
  obtain ⟨F, he, hF⟩ := removal_bound P z hz u hu hzu Ω A (fun _ => f)
    1 c zero_le_one hc ha (fun _ => hf) (fun _ _ _ _ => rfl)
  apply le_trans (b := ∑ U, coeff F U ^ 2)
  · apply sum_le_sum
    intro U _
    split_ifs with h
    · rw [he U h]
    · exact sq_nonneg _
  rw [parseval]
  apply Finset.expect_le univ_nonempty
  intro s _
  have hn := pow_le_pow_left₀ (abs_nonneg _) (hF s) 2
  rw [Finset.prod_pow]
  simpa only [sq_abs, one_mul, mul_pow] using hn

end SpinGlassHighDim.SignNoise
end
