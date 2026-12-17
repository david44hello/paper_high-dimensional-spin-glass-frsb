-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Gaussian Ising spin glasses with a variance matrix

A spin `σ_x ∈ {-1, 1}` is encoded by a Boolean (`spin true = 1`, `spin false = -1`); sites are
`Fin n`. For a matrix `K` on `Fin n` the Hamiltonian is `H_K(σ) = ∑_{i<j} √K_ij g_ij σ_i σ_j`
with i.i.d. standard Gaussian disorder `g` indexed by the pairs `i < j`, and the expected free
energy per spin is `p_K(β,h) = n⁻¹ E log ∑_σ exp(β H_K(σ) + h ∑_i σ_i)`.
Diagonal entries of `K` do not enter the Hamiltonian.

Gibbs averages `⟨·⟩` are taken for given disorder; replicas are independent given the disorder.
The SK model is `K_ij = 1/n`; `parisiSK β h` is the limit of its pressures (the Parisi formula),
and `parisiM β h` is defined by `∂_β P_SK(β,h) = (β/2)(1 - m(β,h))`.
-/

@[expose] public section

namespace SpinGlassHighDim

open MeasureTheory ProbabilityTheory Filter

/-- The spin value `σ_x ∈ {-1, 1}` encoded by a Boolean. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The law of a family of i.i.d. standard Gaussian random variables indexed by `ι`. -/
noncomputable def stdGaussian (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- Unordered pairs `i < j` of sites of `Fin n`. -/
abbrev Pairs (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- The Hamiltonian `H_K(σ) = ∑_{i<j} √K_ij g_ij σ_i σ_j`. -/
noncomputable def ham {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (g : Pairs n → ℝ)
    (σ : Fin n → Bool) : ℝ :=
  ∑ p : Pairs n, Real.sqrt (K p.1.1 p.1.2) * g p * spin (σ p.1.1) * spin (σ p.1.2)

/-- The magnetization `∑_i σ_i`. -/
def magnetization {n : ℕ} (σ : Fin n → Bool) : ℝ := ∑ i, spin (σ i)

/-- The Gibbs exponent `β H_K(σ) + h ∑_i σ_i`. -/
noncomputable def energy {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) (g : Pairs n → ℝ)
    (σ : Fin n → Bool) : ℝ :=
  β * ham K g σ + h * magnetization σ

/-- The partition function `∑_σ exp(β H_K(σ) + h ∑_i σ_i)`. -/
noncomputable def partitionFn {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (g : Pairs n → ℝ) : ℝ :=
  ∑ σ : Fin n → Bool, Real.exp (energy K β h g σ)

/-- The expected free energy per spin `p_K(β,h) = n⁻¹ E log ∑_σ exp(β H_K(σ) + h ∑_i σ_i)`. -/
noncomputable def pressure {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∫ g, Real.log (partitionFn K β h g) ∂(stdGaussian (Pairs n))

/-- The Gibbs average `⟨f⟩` for given disorder `g`. -/
noncomputable def gibbs {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) (g : Pairs n → ℝ)
    (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ σ, Real.exp (energy K β h g σ) * f σ) / partitionFn K β h g

/-- The two-replica Gibbs average `⟨f(σ¹,σ²)⟩`, replicas independent given the disorder `g`. -/
noncomputable def gibbs2 {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) (g : Pairs n → ℝ)
    (f : (Fin n → Bool) → (Fin n → Bool) → ℝ) : ℝ :=
  (∑ σ, ∑ τ, Real.exp (energy K β h g σ) * Real.exp (energy K β h g τ) * f σ τ) /
    partitionFn K β h g ^ 2

/-- The annealed two-replica average `E⟨f(σ¹,σ²)⟩`. -/
noncomputable def annealed2 {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (f : (Fin n → Bool) → (Fin n → Bool) → ℝ) : ℝ :=
  ∫ g, gibbs2 K β h g f ∂(stdGaussian (Pairs n))

/-- The site overlap `q_x = σ_x τ_x`. -/
def overlap {n : ℕ} (σ τ : Fin n → Bool) (x : Fin n) : ℝ := spin (σ x) * spin (τ x)

/-- The overlap field `(M q)_x = ∑_y M_xy q_y`. -/
def overlapField {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (σ τ : Fin n → Bool) (x : Fin n) : ℝ :=
  ∑ y, M x y * overlap σ τ y

/-- The quadratic form `q · M q`. -/
def overlapForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (σ τ : Fin n → Bool) : ℝ :=
  ∑ x, ∑ y, M x y * overlap σ τ x * overlap σ τ y

/-- `n⁻¹ E⟨q · M q⟩` in the model with variance matrix `K`. -/
noncomputable def overlapMoment {n : ℕ} (K M : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * annealed2 K β h (overlapForm M)

/-- The sign quadratic form `z^T M z` for `z ∈ {-1,1}^n`. -/
def signForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → Bool) : ℝ :=
  ∑ i, ∑ j, M i j * spin (z i) * spin (z j)

/-- `K` is symmetric, entrywise nonnegative, and stochastic (`K 1 = 1`). -/
def IsStochSymm {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  K.IsSymm ∧ (∀ i j, 0 ≤ K i j) ∧ ∀ i, ∑ j, K i j = 1

/-- The SK variance matrix `K_ij = 1/n`. -/
noncomputable def skMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun _ _ => (n : ℝ)⁻¹

/-- The SK limiting pressure `P_SK(β,h) = lim_{n → ∞} p_{SK,n}(β,h)` (the Parisi formula). -/
noncomputable def parisiSK (β h : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => pressure (skMatrix n) β h

/-- `m(β,h)`, defined by `∂_β P_SK(β,h) = (β/2)(1 - m(β,h))`. -/
noncomputable def parisiM (β h : ℝ) : ℝ :=
  1 - 2 / β * deriv (fun b => parisiSK b h) β

/-- The expected ground-state energy per spin `n⁻¹ E max_σ (H_K(σ) + h ∑_i σ_i)`. -/
noncomputable def groundEnergy {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∫ g, Finset.univ.sup' Finset.univ_nonempty
    (fun σ : Fin n → Bool => ham K g σ + h * magnetization σ) ∂(stdGaussian (Pairs n))

/-- The normalized adjacency (walk) matrix `S = A/D` of a graph. -/
noncomputable def walkMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun x y => if G.Adj x y then (D : ℝ)⁻¹ else 0

/-- Fixed-range walk weights `a_2, …, a_r ≥ 0` with `a_2, a_3 > 0` and `∑_j a_j = 1`
(stored as `a : ℕ → ℝ` vanishing at `0`, `1` and above `r`). -/
structure WalkWeights where
  r : ℕ
  a : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ a j
  zero_eq : a 0 = 0
  one_eq : a 1 = 0
  two_pos : 0 < a 2
  three_pos : 0 < a 3
  support : ∀ j, r < j → a j = 0
  sum_eq : ∑ j ∈ Finset.range (r + 1), a j = 1

/-- The symbol `Ĵ(λ) = ∑_j a_j λ^j`. -/
def WalkWeights.symbol (w : WalkWeights) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (w.r + 1), w.a j * t ^ j

/-- The walk-mixture kernel `J = ∑_j a_j S^j`. -/
noncomputable def walkMixture {n : ℕ} (w : WalkWeights) (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ j ∈ Finset.range (w.r + 1), w.a j • S ^ j

/-- The disorder `ρ g + √(1-ρ²) g'`, correlated with `g` at correlation `ρ` when `g`, `g'` are
independent standard Gaussian families. -/
noncomputable def corrDisorder {ι : Type} (ρ : ℝ) (g g' : ι → ℝ) : ι → ℝ :=
  fun e => ρ * g e + Real.sqrt (1 - ρ ^ 2) * g' e

/-- The two-system average `⟨f(σ¹,σ²)⟩` with `σ¹` drawn from the Gibbs measure for disorder `g₁`
and `σ²` independently from the Gibbs measure for disorder `g₂`. -/
noncomputable def gibbsCross {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (g₁ g₂ : Pairs n → ℝ) (f : (Fin n → Bool) → (Fin n → Bool) → ℝ) : ℝ :=
  (∑ σ, ∑ τ, Real.exp (energy K β h g₁ σ) * Real.exp (energy K β h g₂ τ) * f σ τ) /
    (partitionFn K β h g₁ * partitionFn K β h g₂)

/-- The two-temperature average `⟨f(σ¹,σ²)⟩` with `σ¹` drawn from the Gibbs measure at `β₁` and
`σ²` independently from the Gibbs measure at `β₂`, for the same disorder `g`. -/
noncomputable def gibbsTemps {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (β₁ β₂ h : ℝ)
    (g : Pairs n → ℝ) (f : (Fin n → Bool) → (Fin n → Bool) → ℝ) : ℝ :=
  (∑ σ, ∑ τ, Real.exp (energy K β₁ h g σ) * Real.exp (energy K β₂ h g τ) * f σ τ) /
    (partitionFn K β₁ h g * partitionFn K β₂ h g)

/-- The spin correlation `σ_x σ_y`. -/
def spinPair {n : ℕ} (x y : Fin n) (σ : Fin n → Bool) : ℝ := spin (σ x) * spin (σ y)

end SpinGlassHighDim
