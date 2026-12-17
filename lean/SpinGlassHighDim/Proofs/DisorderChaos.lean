-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Inputs
public import SpinGlassHighDim.Proofs.NoiseEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform zero-field disorder chaos

We use a finite sign expansion on Gaussian copies of each bond. For any
fixed correlation strictly inside the unit interval the second system
can ignore one sign per bond. A sign coefficient on many distinct bonds
then has exponentially small survival probability. A coefficient on few
bonds must bridge all separating cuts. Tensoring with one erased Gibbs
law per step bounds its mass, and the last crossing costs the largest
variance entry. Both estimates are uniform in the number of spins.
-/

@[expose] public section

namespace SpinGlassHighDim
open MeasureTheory Filter Topology SignNoise

theorem thm_6_1_proof {β : ℝ} (hβ : 0 < β) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), IsStochSymm K →
      (∀ i j, K i j ≤ b) → ∀ x y : Fin n, x ≠ y →
        |∫ g, ∫ g', gibbs K β 0 g (spinPair x y) *
            gibbs K β 0 (corrDisorder ρ g g') (spinPair x y)
          ∂(stdGaussian (Pairs n)) ∂(stdGaussian (Pairs n))| ≤ ε := by
  obtain ⟨m, hm, a, b, c, ha, hb, hc⟩ := choose_weights ρ hρ
  let : NeZero m := ⟨hm.ne'⟩
  have hr : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  rw [← Fintype.card_fin m] at ha hb hc
  have hrate := rate_range (Fin m)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hrate.1 hrate.2
  obtain ⟨L,hL⟩ := (ht.eventually_lt_const (half_pos (sq_pos_of_pos hε))).exists
  let B := branching L L * volumeBound (Fin m) a β L
  have hB : 0 ≤ B := mul_nonneg (branching_nn L L) (volumeBound_nn ..)
  let δ := ε ^ 2 / 2 / (B + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : branching L L * δ * volumeBound (Fin m) a β L ≤ ε ^ 2 / 2 := by
    have he : δ * (B + 1) = ε ^ 2 / 2 := div_mul_cancel₀ _ (by positivity)
    rw [mul_comm (branching L L), mul_assoc]
    change δ * B ≤ _
    linarith
  refine ⟨δ, hδ, ?_⟩
  intro n K hK hk x y hxy
  have hu := uniform_estimate (M := Fin m) K β x y hK hβ hxy a b c ρ hr
    ha hb hc δ hδ.le hk L
  change |noiseMean K β x y ρ| ≤ ε
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hε
    linarith only [hu (-ε), hL, hsmall]
  · apply le_of_mul_le_mul_left _ hε
    linarith only [hu ε, hL, hsmall]

end SpinGlassHighDim
