-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Mul

/-!
# Universal zero-field disorder chaos for weighted Gaussian Ising spin glasses

Zero-custom-definition, Mathlib-only standalone statement of **Theorem 1.3(a)**
and **Theorem 6.1**, equations **(6.1)** and **(6.2)** of *Parisi's Replica
Symmetry Breaking Proved for Fixed-Range Spin Glasses in High Dimensions*.

This statement module imports only Mathlib, introduces zero custom definitions
or interface structures, and contains one intentional comparison placeholder
for Comparator verification. The companion proof module (`RegistrySolution`)
and proof library (`SpinGlassHighDim`) discharge the theorem with zero open
proofs and only Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

At zero external field (`h = 0`), fixed inverse temperature `β > 0`, and
disorder correlation `ρ ∈ (-1, 1)`, consider any finite vertex set `Fin n` and
any symmetric entrywise-nonnegative row-stochastic variance matrix `K`
(`K = Kᵀ`, `K_{ij} ≥ 0`, `∑_j K_{ij} = 1`). Let `(g, g')` be independent i.i.d.
standard Gaussian families on all unordered pairs `{i, j}` (`i < j`), and set
`g^{(2)} = ρ g + √(1 - ρ²) g'`. Missing bonds (`K_{ij} = 0`) enter the
Hamiltonian `H_K(σ) = ∑_{i < j} √K_{ij} g_{ij} σ_i σ_j` with coefficient
`√0 = 0` and contribute zero; diagonal entries `K_{ii}` do not enter `H_K`
(leaving the Gibbs measure unchanged). The partition function
`Z_{K,β}(g) = ∑_{σ ∈ {-1, 1}^n} exp(β H_K(σ))` is strictly positive for all
`n`, `K`, `β`, and `g`.

The single compared theorem joins all three assertions of Theorem 1.3(a) /
Theorem 6.1 (6.1)–(6.2) with independent quantifiers:

1. **Uniform pairwise disorder chaos (display (6.1)):** for every `β > 0`,
   `ρ ∈ (-1, 1)`, and `ε > 0`, there is a single threshold `b > 0` such that
   `|E[⟨σ_x σ_y⟩_{g} ⟨σ_x σ_y⟩_{g^{(2)}}]| ≤ ε` for every size `n`, every
   symmetric nonnegative row-stochastic `K` with `K_{ij} ≤ b`, and every
   distinct pair `x ≠ y`.
2. **Finite-volume local cross-disorder overlap bound (display (6.2)):** for
   arbitrary `n`, `K`, `β`, `ρ`, any entrywise-nonnegative row-stochastic
   averaging matrix `T` with `T_{ij} ≤ b_T` (including every symmetric such
   `T`), and any `c ≥ 0` bounding `|E[⟨σ_y σ_z⟩_{g} ⟨σ_y σ_z⟩_{g^{(2)}}]|` for
   all `y ≠ z`, the locally averaged cross-disorder overlap satisfies
   `E⟨((T q^{12})_x)^2⟩ ≤ b_T + c` at every site `x`, where replicas `σ¹, σ²`
   are drawn independently from the two Gibbs measures given `(g, g^{(2)})`
   (outside `K_{ij} ≥ 0` or `|ρ| ≤ 1`, `Real.sqrt` is totalized to `0` on
   nonpositive arguments).
3. **Uniform local disorder-chaos limit (Theorem 1.3(a) and display (6.2)):**
   for every `β > 0`, `ρ ∈ (-1, 1)`, and `ε > 0`, there is a single threshold
   `b > 0` such that `|E⟨((T q^{12})_x)^2⟩| ≤ ε` at every site `x`, for every
   size `n`, every symmetric nonnegative row-stochastic `K` with `K_{ij} ≤ b`,
   and every nonnegative row-stochastic `T` with `T_{ij} ≤ b`.

This comparison covers only this unconditional zero-field disorder-chaos
result. The Parisi pressure Theorem 2.1, replica symmetry breaking,
synchronization and spectral collapse (Section 3), Ruelle probability cascades
(Sections 4–5), zero-field temperature chaos (Theorem 1.3(b) / Proposition 6.3 /
Theorem 6.4), the quantitative decay rate and two-temperature disorder-chaos
extension in Remark 6.2, and separate formal proofs for specific graph families
remain outside this comparison.
-/

@[expose] public section

namespace SpinGlassDisorderChaos

open MeasureTheory ProbabilityTheory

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
  sorry

end SpinGlassDisorderChaos
