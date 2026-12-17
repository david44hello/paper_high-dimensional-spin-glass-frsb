-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Model
public import SpinGlassHighDim.Defs.Inputs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Order.Filter.AtTopBot.Ring

/-!
# From regular graphs to general variance matrices

Given the regular-graph approximation (every symmetric nonnegative stochastic `K` with entries at
most `b` is close, in the sign-quadratic-form norm, to the walk matrix of a simple `D`-regular graph
with `D` the largest even integer `≤ b^{-1/2}`) and the covariance comparison
`|p_B - p_K| ≤ β²/(4n) max_z |z^T (B - K) z|`, the pressure of `K` is uniformly close to the pressure
of a regular graph of large degree. Consequently:

* the uniform Parisi limit over regular graphs implies the uniform Parisi limit over all symmetric
  nonnegative stochastic matrices with small entries;
* the regular-graph upper bound `limsup_D sup_G p_G ≤ P_SK` implies the same upper bound for all
  symmetric nonnegative stochastic matrices with small entries.

The two approximation inputs are taken as explicit hypotheses.
-/

@[expose] public section

namespace SpinGlassHighDim

open Filter Topology

/-! ## The walk matrix of a regular graph -/

/-- The walk matrix of a simple `D`-regular graph with `D ≥ 1` is symmetric, entrywise nonnegative
and stochastic. -/
theorem PressureTransfer_walk_isStochSymm {n D : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) :
    IsStochSymm (walkMatrix G D) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Matrix.IsSymm.ext fun i j => ?_
    simp only [walkMatrix, G.adj_comm]
  · intro i j
    unfold walkMatrix
    split_ifs <;> positivity
  · intro i
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    simp only [walkMatrix]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun y => G.Adj i y)).card = D := by
      rw [← hreg i, ← SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.neighborFinset_eq_filter]
    rw [hcard]
    field_simp

/-! ## The scale `b = (2m+2)^{-2}` -/

/-- At `b = (2m+2)^{-2}` the largest even integer `≤ b^{-1/2}` is `2(m+1)`. -/
theorem PressureTransfer_degree_eq (m : ℕ) :
    2 * ⌊(((2 * (m : ℝ) + 2) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) / 2⌋₊ = 2 * (m + 1) := by
  have hx : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  have h1 : (((2 * (m : ℝ) + 2) ^ 2)⁻¹) ^ (-(1 / 2 : ℝ)) = 2 * (m : ℝ) + 2 := by
    rw [Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hx.le]
  have h2 : (2 * (m : ℝ) + 2) / 2 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h1, h2, Nat.floor_natCast]

/-- The degree `2(m+1)` tends to infinity. -/
theorem PressureTransfer_tendsto_degree :
    Tendsto (fun m : ℕ => (((2 * (m + 1) : ℕ) : ℝ))) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun m => by dsimp only [id]; omega) tendsto_id)

/-- The scale `(2m+2)^{-2}` tends to `0`. -/
theorem PressureTransfer_tendsto_scale :
    Tendsto (fun m : ℕ => ((2 * (m : ℝ) + 2) ^ 2)⁻¹) atTop (𝓝 0) := by
  have heq : ∀ m : ℕ, ((2 * (m : ℝ) + 2) ^ 2)⁻¹ = ((((2 * (m + 1) : ℕ) : ℝ)) ^ 2)⁻¹ := by
    intro m; push_cast; ring
  simp_rw [heq]
  exact tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by norm_num)).comp PressureTransfer_tendsto_degree)

/-- The error `(A/4) C ((2m+2)^{-1/2} + (2m+2)^{-2})` tends to `0`. -/
theorem PressureTransfer_tendsto_error (A Cst : ℝ) :
    Tendsto (fun m : ℕ => A / 4 * (Cst * ((((2 * (m + 1) : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) +
      ((2 * (m : ℝ) + 2) ^ 2)⁻¹))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => (((2 * (m + 1) : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp PressureTransfer_tendsto_degree
  have := ((h1.add PressureTransfer_tendsto_scale).const_mul Cst).const_mul (A / 4)
  simpa using this

/-! ## Transfer from a regular graph -/

/-- Given the regular-graph approximation and the covariance comparison: for every `A`, `D₀` and
`η > 0` there is `b > 0` such that every symmetric nonnegative stochastic `K` with entries `≤ b` has
a simple `D`-regular graph, `D ≥ D₀`, whose pressure is within `η` of `p_K` for all `β² ≤ A`. -/
theorem PressureTransfer_core
    (hL : ∃ C : ℝ, 0 < C ∧ ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), IsStochSymm K → (∀ i j, K i j ≤ b) →
        ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
          G.IsRegularOfDegree (2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊) ∧
          ∀ z : Fin n → Bool,
            |signForm (walkMatrix G (2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊) - K) z| / n ≤
              C * (((2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + b))
    (hC : ∀ {n : ℕ}, 0 < n → ∀ (B K : Matrix (Fin n) (Fin n) ℝ),
      IsStochSymm B → IsStochSymm K → ∀ (β h : ℝ),
      |pressure B β h - pressure K β h| ≤
        β ^ 2 / (4 * n) * Finset.univ.sup' Finset.univ_nonempty
          (fun z : Fin n → Bool => |signForm (B - K) z|))
    (A : ℝ) (D₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsStochSymm K →
      (∀ i j, K i j ≤ b) → ∃ D : ℕ, D₀ ≤ D ∧
        ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.IsRegularOfDegree D ∧
          ∀ β h : ℝ, β ^ 2 ≤ A → |pressure (walkMatrix G D) β h - pressure K β h| ≤ η := by
  obtain ⟨Cst, hCpos, b₀, hb₀, hL'⟩ := hL
  have hev : ∀ᶠ m : ℕ in atTop, D₀ ≤ m ∧ ((2 * (m : ℝ) + 2) ^ 2)⁻¹ ≤ b₀ ∧
      A / 4 * (Cst * ((((2 * (m + 1) : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) +
        ((2 * (m : ℝ) + 2) ^ 2)⁻¹)) < η :=
    (eventually_ge_atTop D₀).and
      ((PressureTransfer_tendsto_scale.eventually (ge_mem_nhds hb₀)).and
        ((PressureTransfer_tendsto_error A Cst).eventually (gt_mem_nhds hη)))
  obtain ⟨m, hmD, hmb, hmη⟩ := hev.exists
  have hbpos : (0 : ℝ) < ((2 * (m : ℝ) + 2) ^ 2)⁻¹ := by positivity
  refine ⟨_, hbpos, fun n K hn hK hKb => ?_⟩
  obtain ⟨G, inst, hreg, hbd⟩ := hL' _ hbpos hmb n K hK hKb
  rw [PressureTransfer_degree_eq m] at hreg hbd
  refine ⟨2 * (m + 1), by omega, G, inst, hreg, fun β h hβA => ?_⟩
  have hS := PressureTransfer_walk_isStochSymm G hreg (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set X : ℝ := Cst * ((((2 * (m + 1) : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) +
    ((2 * (m : ℝ) + 2) ^ 2)⁻¹) with hX
  have hX0 : 0 ≤ X := by positivity
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun z : Fin n → Bool => |signForm (walkMatrix G (2 * (m + 1)) - K) z|) ≤ n * X := by
    refine Finset.sup'_le _ _ fun z _ => ?_
    have hz := hbd z
    rw [div_le_iff₀ hnpos] at hz
    linarith
  calc |pressure (walkMatrix G (2 * (m + 1))) β h - pressure K β h|
      ≤ β ^ 2 / (4 * n) * Finset.univ.sup' Finset.univ_nonempty
          (fun z : Fin n → Bool => |signForm (walkMatrix G (2 * (m + 1)) - K) z|) :=
        hC (by omega) _ K hS hK β h
    _ ≤ β ^ 2 / (4 * n) * (n * X) := mul_le_mul_of_nonneg_left hsup (by positivity)
    _ = β ^ 2 / 4 * X := by field_simp
    _ ≤ A / 4 * X := by gcongr
    _ ≤ η := hmη.le

/-! ## Reduction to regular graphs and the upper bound -/

/-- The uniform Parisi limit over simple regular graphs implies the uniform Parisi limit over all
symmetric nonnegative stochastic variance matrices with small entries, given the regular-graph
approximation and the covariance comparison. -/
theorem thm_2_1_reduction_of
    (hL : ∃ C : ℝ, 0 < C ∧ ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), IsStochSymm K → (∀ i j, K i j ≤ b) →
        ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
          G.IsRegularOfDegree (2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊) ∧
          ∀ z : Fin n → Bool,
            |signForm (walkMatrix G (2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊) - K) z| / n ≤
              C * (((2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + b))
    (hC : ∀ {n : ℕ}, 0 < n → ∀ (B K : Matrix (Fin n) (Fin n) ℝ),
      IsStochSymm B → IsStochSymm K → ∀ (β h : ℝ),
      |pressure B β h - pressure K β h| ≤
        β ^ 2 / (4 * n) * Finset.univ.sup' Finset.univ_nonempty
          (fun z : Fin n → Bool => |signForm (B - K) z|)) :
    RegularParisiPressure → UniformParisiPressure := by
  intro hR C hCc hC0 ε hε
  obtain ⟨M, hM⟩ := (hCc.image continuous_fst).bddAbove
  have hβ2 : ∀ p ∈ C, p.1 ^ 2 ≤ M ^ 2 := fun p hp =>
    pow_le_pow_left₀ (hC0 p hp) (hM ⟨p, hp, rfl⟩) 2
  obtain ⟨D₀, hD₀⟩ := hR C hCc hC0 (ε / 2) (by linarith)
  obtain ⟨b, hb, hcore⟩ := PressureTransfer_core hL hC (M ^ 2) D₀ (half_pos hε)
  refine ⟨b, hb, fun n K hn hK hKb p hp => ?_⟩
  obtain ⟨D, hD, G, inst, hreg, hclose⟩ := hcore n K hn hK hKb
  have h1 := hclose p.1 p.2 (hβ2 p hp)
  have h2 := hD₀ D n G hn hD hreg p hp
  calc |pressure K p.1 p.2 - parisiSK p.1 p.2|
      ≤ |pressure K p.1 p.2 - pressure (walkMatrix G D) p.1 p.2| +
        |pressure (walkMatrix G D) p.1 p.2 - parisiSK p.1 p.2| := abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (by rwa [abs_sub_comm]) h2
    _ = ε := by ring

/-- The regular-graph upper bound implies, at fixed `β ≥ 0` and `h`, the upper bound
`p_K(β,h) ≤ P_SK(β,h) + ε` for all symmetric nonnegative stochastic `K` with small entries, given
the regular-graph approximation and the covariance comparison. -/
theorem thm_2_1_upper_of
    (hL : ∃ C : ℝ, 0 < C ∧ ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), IsStochSymm K → (∀ i j, K i j ≤ b) →
        ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
          G.IsRegularOfDegree (2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊) ∧
          ∀ z : Fin n → Bool,
            |signForm (walkMatrix G (2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊) - K) z| / n ≤
              C * (((2 * ⌊b ^ (-(1 / 2 : ℝ)) / 2⌋₊ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) + b))
    (hC : ∀ {n : ℕ}, 0 < n → ∀ (B K : Matrix (Fin n) (Fin n) ℝ),
      IsStochSymm B → IsStochSymm K → ∀ (β h : ℝ),
      |pressure B β h - pressure K β h| ≤
        β ^ 2 / (4 * n) * Finset.univ.sup' Finset.univ_nonempty
          (fun z : Fin n → Bool => |signForm (B - K) z|))
    (hUB : RegularUpperBound) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsStochSymm K →
      (∀ i j, K i j ≤ b) → pressure K β h ≤ parisiSK β h + ε := by
  obtain ⟨D₀, hD₀⟩ := hUB β h hβ (ε / 2) (by linarith)
  obtain ⟨b, hb, hcore⟩ := PressureTransfer_core hL hC (β ^ 2) D₀ (half_pos hε)
  refine ⟨b, hb, fun n K hn hK hKb => ?_⟩
  obtain ⟨D, hD, G, inst, hreg, hclose⟩ := hcore n K hn hK hKb
  have h1 := (abs_le.1 (hclose β h le_rfl)).1
  have h2 := hD₀ D n G hn hD hreg
  linarith

end SpinGlassHighDim
