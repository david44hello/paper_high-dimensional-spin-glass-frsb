-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Mul

import SpinGlassHighDim.Proofs.LocalLimit

/-!
# Proof of the Standalone `SpinGlassDisorderChaos` Comparison Theorem

Proves `SpinGlassDisorderChaos.universal_zero_field_disorder_chaos` with zero
custom definitions, zero open proofs, and only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) by privately importing
`SpinGlassHighDim.Proofs.LocalLimit` (which supplies the unconditional
zero-field disorder-chaos proofs `thm_6_1_proof`, `thm_6_1_local_proof`, and
`thm_6_1_local_limit_proof` via a finite Walsh sign expansion on Gaussian bond
copies).
-/

@[expose] public section

namespace SpinGlassDisorderChaos

open MeasureTheory ProbabilityTheory

private lemma energy_zero_eq {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (g : SpinGlassHighDim.Pairs n → ℝ) (σ : Fin n → Bool) :
    SpinGlassHighDim.energy K β 0 g σ = β * SpinGlassHighDim.ham K g σ := by
  simp [SpinGlassHighDim.energy]

/-- Universal zero-field disorder chaos for weighted Gaussian Ising spin glasses
(Theorem 1.3(a) and Theorem 6.1, equations (6.1) and (6.2)):
1. Uniform pairwise cross-disorder correlation decay (6.1) across all system sizes
   `n` and all symmetric nonnegative row-stochastic variance matrices `K` with
   entries at most `b`.
2. Finite-volume sitewise local overlap bound `E⟨((T q^{12})_x)^2⟩ ≤ b_T + c`
   (6.2) for arbitrary `K`, `β`, `ρ`, any nonnegative row-stochastic `T` with
   entries at most `b_T` (including symmetric `T`), and any `c ≥ 0` bounding all
   distinct-site pairwise cross-disorder terms.
3. Uniform local cross-disorder overlap limit (Theorem 1.3(a) and (6.2)) with one
   positive entry threshold `b` bounding both `K` and `T`. -/
theorem universal_zero_field_disorder_chaos :
    let spin : Bool → ℝ := fun b => if b then 1 else -1
    let stdGaussian (n : ℕ) : Measure ({p : Fin n × Fin n // p.1 < p.2} → ℝ) :=
      Measure.pi fun _ : {p : Fin n × Fin n // p.1 < p.2} => gaussianReal 0 1
    let corrDisorder {n : ℕ} (ρ : ℝ)
        (g g' : {p : Fin n × Fin n // p.1 < p.2} → ℝ) :
        {p : Fin n × Fin n // p.1 < p.2} → ℝ :=
      fun e => ρ * g e + Real.sqrt (1 - ρ ^ 2) * g' e
    let ham {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
        (g : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (σ : Fin n → Bool) : ℝ :=
      ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        Real.sqrt (K p.1.1 p.1.2) * g p * spin (σ p.1.1) * spin (σ p.1.2)
    let partitionFn {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
        (g : {p : Fin n × Fin n // p.1 < p.2} → ℝ) : ℝ :=
      ∑ σ : Fin n → Bool, Real.exp (β * ham K g σ)
    let gibbs {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
        (g : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
      (∑ σ : Fin n → Bool, Real.exp (β * ham K g σ) * f σ) / partitionFn K β g
    let gibbsCross {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
        (g₁ g₂ : {p : Fin n × Fin n // p.1 < p.2} → ℝ)
        (f : (Fin n → Bool) → (Fin n → Bool) → ℝ) : ℝ :=
      (∑ σ : Fin n → Bool, ∑ τ : Fin n → Bool,
        Real.exp (β * ham K g₁ σ) * Real.exp (β * ham K g₂ τ) * f σ τ) /
        (partitionFn K β g₁ * partitionFn K β g₂)
    let overlapField {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
        (σ τ : Fin n → Bool) (x : Fin n) : ℝ :=
      ∑ y : Fin n, T x y * (spin (σ y) * spin (τ y))
    let isStochSymm {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
      K.IsSymm ∧ (∀ i j, 0 ≤ K i j) ∧ ∀ i, ∑ j, K i j = 1
    (∀ (β ρ ε : ℝ), 0 < β → ρ ∈ Set.Ioo (-1 : ℝ) 1 → 0 < ε →
      ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ),
        isStochSymm K → (∀ i j, K i j ≤ b) → ∀ x y : Fin n, x ≠ y →
          |∫ g, ∫ g', gibbs K β g (fun σ => spin (σ x) * spin (σ y)) *
              gibbs K β (corrDisorder ρ g g') (fun σ => spin (σ x) * spin (σ y))
            ∂(stdGaussian n) ∂(stdGaussian n)| ≤ ε) ∧
    (∀ (n : ℕ) (K T : Matrix (Fin n) (Fin n) ℝ) (β ρ bT c : ℝ),
      (∀ i j, 0 ≤ T i j) → (∀ i, ∑ j, T i j = 1) → (∀ i j, T i j ≤ bT) →
      0 ≤ c →
      (∀ y z : Fin n, y ≠ z →
        |∫ g, ∫ g', gibbs K β g (fun σ => spin (σ y) * spin (σ z)) *
            gibbs K β (corrDisorder ρ g g') (fun σ => spin (σ y) * spin (σ z))
          ∂(stdGaussian n) ∂(stdGaussian n)| ≤ c) →
      ∀ x : Fin n,
        ∫ g, ∫ g', gibbsCross K β g (corrDisorder ρ g g')
            (fun σ τ => overlapField T σ τ x ^ 2)
          ∂(stdGaussian n) ∂(stdGaussian n) ≤ bT + c) ∧
    (∀ (β ρ ε : ℝ), 0 < β → ρ ∈ Set.Ioo (-1 : ℝ) 1 → 0 < ε →
      ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (K T : Matrix (Fin n) (Fin n) ℝ),
        isStochSymm K → (∀ i j, K i j ≤ b) →
        (∀ i j, 0 ≤ T i j) → (∀ i, ∑ j, T i j = 1) → (∀ i j, T i j ≤ b) →
        ∀ x : Fin n,
          |∫ g, ∫ g', gibbsCross K β g (corrDisorder ρ g g')
              (fun σ τ => overlapField T σ τ x ^ 2)
            ∂(stdGaussian n) ∂(stdGaussian n)| ≤ ε) := by
  intro spin stdGaussian corrDisorder ham partitionFn gibbs gibbsCross overlapField isStochSymm
  have hgibbs : ∀ {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
      (g : SpinGlassHighDim.Pairs n → ℝ) (f : (Fin n → Bool) → ℝ),
      gibbs K β g f = SpinGlassHighDim.gibbs K β 0 g f := by
    intro n K β g f
    simp only [gibbs, partitionFn, ham, spin, SpinGlassHighDim.gibbs,
      SpinGlassHighDim.partitionFn, energy_zero_eq, SpinGlassHighDim.ham, SpinGlassHighDim.spin]
  have hgibbsCross : ∀ {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
      (g₁ g₂ : SpinGlassHighDim.Pairs n → ℝ) (f : (Fin n → Bool) → (Fin n → Bool) → ℝ),
      gibbsCross K β g₁ g₂ f = SpinGlassHighDim.gibbsCross K β 0 g₁ g₂ f := by
    intro n K β g₁ g₂ f
    simp only [gibbsCross, partitionFn, ham, spin, SpinGlassHighDim.gibbsCross,
      SpinGlassHighDim.partitionFn, energy_zero_eq, SpinGlassHighDim.ham, SpinGlassHighDim.spin]
  have hstd : ∀ (n : ℕ),
      stdGaussian n = SpinGlassHighDim.stdGaussian (SpinGlassHighDim.Pairs n) := fun _ => rfl
  have hcorr : ∀ {n : ℕ} (ρ : ℝ) (g g' : SpinGlassHighDim.Pairs n → ℝ),
      corrDisorder ρ g g' = SpinGlassHighDim.corrDisorder ρ g g' := fun _ _ _ => rfl
  have hpair : ∀ {n : ℕ} (x y : Fin n),
      (fun σ : Fin n → Bool => spin (σ x) * spin (σ y)) = SpinGlassHighDim.spinPair x y :=
    fun _ _ => rfl
  have hoverlap : ∀ {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (σ τ : Fin n → Bool) (x : Fin n),
      overlapField T σ τ x = SpinGlassHighDim.overlapField T σ τ x := fun _ _ _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro β ρ ε hβ hρ hε
    obtain ⟨b, hb, hbound⟩ := SpinGlassHighDim.thm_6_1_proof hβ hρ hε
    refine ⟨b, hb, fun n K hK hKmax x y hxy => ?_⟩
    simpa only [hgibbs, hstd, hcorr, hpair] using hbound n K hK hKmax x y hxy
  · intro n K T β ρ bT c hT hTrow hTmax hc0 hc x
    have hc' : ∀ y z : Fin n, y ≠ z →
        |∫ g, ∫ g', SpinGlassHighDim.gibbs K β 0 g (SpinGlassHighDim.spinPair y z) *
            SpinGlassHighDim.gibbs K β 0 (SpinGlassHighDim.corrDisorder ρ g g')
              (SpinGlassHighDim.spinPair y z)
          ∂(SpinGlassHighDim.stdGaussian (SpinGlassHighDim.Pairs n))
          ∂(SpinGlassHighDim.stdGaussian (SpinGlassHighDim.Pairs n))| ≤ c := by
      intro y z hyz
      simpa only [hgibbs, hstd, hcorr, hpair] using hc y z hyz
    simpa only [hgibbsCross, hstd, hcorr, hoverlap] using
      SpinGlassHighDim.thm_6_1_local_proof K T β ρ bT c hT hTrow hTmax hc0 hc' x
  · intro β ρ ε hβ hρ hε
    obtain ⟨b, hb, hbound⟩ := SpinGlassHighDim.thm_6_1_local_limit_proof hβ hρ hε
    refine ⟨b, hb, fun n K T hK hKmax hT hTrow hTmax x => ?_⟩
    simpa only [hgibbsCross, hstd, hcorr, hoverlap] using
      hbound n K T hK hKmax hT hTrow hTmax x

end SpinGlassDisorderChaos
