-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Model
public import Mathlib.Topology.Compactness.Compact

/-!
# The uniform Parisi pressure, as a named proposition

`UniformParisiPressure` is the first assertion of Theorem 2.1 of the paper: the pressure of every
symmetric nonnegative stochastic variance matrix with small entries is uniformly close to the SK
Parisi pressure. Section 3 of the paper uses it as an input; theorems that use it take it as an
explicit hypothesis. `RegularParisiPressure` is its special case for simple regular graphs with
variance `1/D` per edge. `RegularUpperBound` is the regular-graph upper bound of Aronow and Lopatto
(Proposition 4.1 of their paper), which the paper cites.
-/

@[expose] public section

namespace SpinGlassHighDim

/-- Theorem 2.1 (first assertion): for every compact `C ⊆ [0,∞) × ℝ`,
`sup_{n ≥ 1, K} |p_K(β,h) - P_SK(β,h)| → 0` as `b ↓ 0`, uniformly over `(β,h) ∈ C`, the supremum
taken over symmetric nonnegative stochastic `K` on `Fin n` with all entries at most `b`. -/
def UniformParisiPressure : Prop :=
  ∀ C : Set (ℝ × ℝ), IsCompact C → (∀ p ∈ C, 0 ≤ p.1) → ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧
    ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsStochSymm K → (∀ i j, K i j ≤ b) →
      ∀ p ∈ C, |pressure K p.1 p.2 - parisiSK p.1 p.2| ≤ ε

/-- The regular-graph case: for every compact `C ⊆ [0,∞) × ℝ`, the pressure of every simple
`D`-regular graph with variance `1/D` per edge is uniformly close to `P_SK` once `D` is large. -/
def RegularParisiPressure : Prop :=
  ∀ C : Set (ℝ × ℝ), IsCompact C → (∀ p ∈ C, 0 ≤ p.1) → ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ,
    ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ n → D₀ ≤ D →
      G.IsRegularOfDegree D →
      ∀ p ∈ C, |pressure (walkMatrix G D) p.1 p.2 - parisiSK p.1 p.2| ≤ ε

/-- The upper bound of Aronow–Lopatto (Proposition 4.1 of their paper on the Edwards–Anderson
model in high dimension): for every `β ≥ 0` and `h`, `limsup_{D → ∞} sup_G p_G(β,h) ≤ P_SK(β,h)`,
the supremum over all finite simple `D`-regular graphs `G` with variance `1/D` per edge. -/
def RegularUpperBound : Prop :=
  ∀ β h : ℝ, 0 ≤ β → ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ,
    ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ n → D₀ ≤ D →
      G.IsRegularOfDegree D → pressure (walkMatrix G D) β h ≤ parisiSK β h + ε

end SpinGlassHighDim
