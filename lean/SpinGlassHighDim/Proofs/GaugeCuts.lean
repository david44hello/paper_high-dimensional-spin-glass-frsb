-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.ErasureBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gauge symmetry forces every nonzero sign coefficient to bridge a cut -/

@[expose] public section
noncomputable section
namespace SpinGlassHighDim.SignNoise
open Finset
open scoped BigOperators


variable {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (x y : Fin n)
variable {M : Type} [Fintype M] [DecidableEq M]
local notation "Signs" => Bits (Pairs n × M)
local notation "Seed" => Pairs n → Option M → ℝ

def correlation (g : Pairs n → ℝ) := gibbs K β 0 g (spinPair x y)

theorem correlation_abs (g) : |correlation K β x y g| ≤ 1 :=
  KernelFacts_gibbs_spinPair_abs_le K β 0 g x y

theorem correlation_meas : Measurable (correlation K β x y) :=
  KernelFacts_gibbs_measurable K β 0 _

def crosses (R : Finset (Fin n)) (e : Pairs n) : Prop :=
  (e.1.1 ∈ R ∧ e.1.2 ∉ R) ∨ (e.1.2 ∈ R ∧ e.1.1 ∉ R)

instance decCross (R : Finset (Fin n)) (e : Pairs n) : Decidable (crosses R e) := by
  unfold crosses; infer_instance

theorem spin_flip (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin]

omit [DecidableEq M] in
theorem first_switch (R : Finset (Fin n)) (s : Signs) (z : Seed) (a : ℝ) (e : Pairs n) :
    combine (first a (flip (fun p => crosses R p.1) s)) z e =
      if crosses R e then -combine (first a s) z e else combine (first a s) z e := by
  by_cases h : crosses R e
  · simp [combine, Fintype.sum_option, first, flip, h, spin_flip, sum_neg_distrib]
  · simp [combine, Fintype.sum_option, first, flip, h]

theorem gauge (R : Finset (Fin n)) (hx : x ∈ R) (hy : y ∉ R)
    (g : Pairs n → ℝ) :
    correlation K β x y (fun e => if crosses R e then -g e else g e) =
      -correlation K β x y g := by
  let g' := fun e => if crosses R e then -g e else g e
  let φ := (flip_inv (fun i => i ∈ R)).toPerm
  have he (σ) : energy K β 0 g' (φ σ) = energy K β 0 g σ := by
    simp only [energy, zero_mul, add_zero, ham]
    refine congrArg (β * ·) (sum_congr rfl fun e _ => ?_)
    change _ * g' e * spin (flip _ σ _) * spin (flip _ σ _) = _
    by_cases h1 : e.1.1 ∈ R <;> by_cases h2 : e.1.2 ∈ R <;>
      simp [g', crosses, flip, h1, h2, spin_flip]
  have hz : partitionFn K β 0 g' = partitionFn K β 0 g := by
    exact (Fintype.sum_equiv φ _ _ fun σ => congrArg Real.exp (he σ).symm).symm
  have hs (σ) : spinPair x y (φ σ) = - spinPair x y σ := by
    change spinPair x y (flip (fun i => i ∈ R) σ) = _
    simp [spinPair, flip, hx, hy, spin_flip]
  change gibbs K β 0 g' _ = -gibbs K β 0 g _
  unfold gibbs
  rw [hz, ← neg_div, ← sum_neg_distrib]
  congr 1
  exact (Fintype.sum_equiv φ _ _ fun σ => by rw [he, hs, mul_neg]).symm

theorem bridge_support (a : ℝ) (z : Seed) (A : Finset (Pairs n × M))
    (hne : coeff (fun s => correlation K β x y (combine (first a s) z)) A ≠ 0) :
    bridges x y (A.image Prod.fst) := by
  intro R hx hy
  by_contra h
  apply hne
  refine coeff_flip _ A (fun p => crosses R p.1) ?_ ?_
  · rintro ⟨⟨⟨i,j⟩,hij⟩,m⟩ hm he
    have hm' : (⟨(i,j),hij⟩ : Pairs n) ∈ A.image Prod.fst := mem_image_of_mem _ hm
    rcases he with ⟨hi,hj⟩ | ⟨hj,hi⟩
    · exact h ⟨i, hi, j, hj, hij.ne, by simpa [bond, hij] using hm'⟩
    · exact h ⟨j, hj, i, hi, hij.ne', by simpa [bond, hij.not_gt] using hm'⟩
  · intro s
    rw [show combine (first a (flip (fun p => crosses R p.1) s)) z =
          fun e => if crosses R e then -combine (first a s) z e else combine (first a s) z e
        from funext (first_switch R s z a)]
    exact gauge K β x y R hx hy _

def spinAmplitude (σ : Fin n → Bool) (e : Pairs n) :=
  β * Real.sqrt (weight K e) * spinPair e.1.1 e.1.2 σ

theorem spin_amplitude_bound (hβ : 0 < β) (σ : Fin n → Bool) (e : Pairs n) :
    |spinAmplitude K β σ e| ≤ β * Real.sqrt (weight K e) := by
  rw [spinAmplitude, abs_mul, KernelFacts_abs_spinPair, mul_one, abs_of_nonneg (by positivity)]

theorem correlation_avg (g) :
    correlation K β x y g = avg (spinAmplitude K β) g (spinPair x y) := by
  have he (σ) : energy K β 0 g σ = score (spinAmplitude K β) g σ := by
    simp only [energy, ham, zero_mul, add_zero, score, spinAmplitude, spinPair, weight, mul_sum]
    exact sum_congr rfl fun e _ => by ring
  simp only [correlation, gibbs, partitionFn, he, avg]

end SpinGlassHighDim.SignNoise
end
