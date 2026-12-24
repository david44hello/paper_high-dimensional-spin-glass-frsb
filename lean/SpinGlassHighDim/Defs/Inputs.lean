-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpinGlassHighDim.Defs.Model
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Regular-graph Parisi pressure objects and published inputs from [EA]

This file defines:
* `UniformParisiPressure`, `RegularParisiPressure`, `RegularUpperBound`, `ProfilePressure`, and
  `groundEnergySK`;
* the concrete mathematical objects used in Section 2 and Appendix A of the paper:
  - the normalized symmetric disorder matrix `disorderMatrix` (`W_{ij} = A_{ij} g_{ij} / √D`),
  - the `D`-dimensional hypercube graph `hypercubeGraph D`,
  - polynomial query histories `HistTerm` and polynomial recursions `PolyRecursion` of the form
    `[EA, (5.3)]` with arbitrary deterministic coefficients (the particular `[EA]` recursion
    satisfies `[EA, (5.1)–(5.2)]`),
  - the binary entropy `binEnt` and TAP free energy functional `tapEnergy` (`[EA, (6.1)]`),
  - the planted product model density `plantedDensity` and relative entropy `plantedKL`
    (`[EA, Definition 6.1, (6.2)]`),
  - the scalar transform `psiScalar`, `psiMeasure`, and `gammaFunc` (`[EA, (7.6)–(7.8)]`);
* `EAPublishedInputsGen` and `EAPublishedInputs`, bundling the cited published results of
  Aronow and Lopatto (`[EA]`, Hexagon `2610.00155v1`: Proposition 4.1, Proposition 5.2 / §5.9 /
  Proposition 5.6 / Proposition 5.25, Theorem 6.2 & Remark 6.3 via Lemma 5.4, Lemma 7.2,
  Theorem 7.5(b), and Corollary 7.6) as explicit theorem hypotheses (zero custom Lean axioms).
-/

@[expose] public section

namespace SpinGlassHighDim

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## Core target propositions -/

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

/-- Candidate SK limiting ground-state energy per spin `e_SK(h) = lim_{n → ∞} e_{SK,n}(h)`.
Its interpretation as a thermodynamic limit is established by proving convergence of the
finite-size SK ground energies. -/
noncomputable def groundEnergySK (h : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => groundEnergy (skMatrix n) h

/-- Combined SK pressure-limit existence and uniform weighted-matrix Parisi pressure convergence,
matching the `ProfilePressure` interface used downstream. -/
def ProfilePressure : Prop :=
  ∃ P : ℝ → ℝ → ℝ,
    (∀ β h : ℝ, 0 ≤ β →
      Tendsto (fun n : ℕ => pressure (skMatrix (n + 1)) β h) atTop (𝓝 (P β h))) ∧
    ∀ C : Set (ℝ × ℝ), IsCompact C → (∀ p ∈ C, 0 ≤ p.1) → ∀ ε : ℝ, 0 < ε →
      ∃ b : ℝ, 0 < b ∧
        ∀ (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsStochSymm K →
          (∀ i j, K i j ≤ b) → ∀ p ∈ C, |pressure K p.1 p.2 - P p.1 p.2| ≤ ε

/-! ## Disorder matrix, hypercube, and polynomial query histories (Appendix A.1) -/

/-- The normalized symmetric Gaussian disorder matrix `W_{ij} = A_{ij} g_{ij} / √D` of a graph `G`,
with zero diagonal and `W_{ji} = W_{ij}`. -/
noncomputable def disorderMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (g : Pairs n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if G.Adj i j then
      if h : i < j then g ⟨(i, j), h⟩ / Real.sqrt D
      else if h' : j < i then g ⟨(j, i), h'⟩ / Real.sqrt D
      else 0
    else 0

/-- The `D`-dimensional hypercube graph `Q_D` on `Fin (2 ^ D)`, where two vertices are adjacent
iff their binary representations differ in a single bit. -/
def hypercubeGraph (D : ℕ) : SimpleGraph (Fin (2 ^ D)) where
  Adj x y := ∃ k : Fin D, x.val ^^^ y.val = 2 ^ k.val
  symm := ⟨fun _ _ ⟨k, hk⟩ => ⟨k, by rwa [Nat.xor_comm]⟩⟩
  loopless := ⟨fun x ⟨k, hk⟩ => by
    rw [Nat.xor_self] at hk
    exact absurd hk.symm (by positivity)⟩

instance instDecidableRelHypercubeGraph (D : ℕ) : DecidableRel (hypercubeGraph D).Adj :=
  fun x y => decidable_of_iff (∃ k : Fin D, x.val ^^^ y.val = 2 ^ k.val) Iff.rfl

/-- Syntax tree for a finite polynomial history term built from constants, coordinatewise
addition and multiplication, and matrix products with `W` and `B`. -/
inductive HistTerm : Type
  | const (c : ℝ)
  | add (e₁ e₂ : HistTerm)
  | mul (e₁ e₂ : HistTerm)
  | mulW (e : HistTerm)
  | mulB (e : HistTerm)

/-- Evaluate a polynomial history term on a graph `G` of degree `D` with disorder `g`. -/
noncomputable def HistTerm.eval {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (g : Pairs n → ℝ) : HistTerm → Fin n → ℝ
  | .const c => fun _ => c
  | .add e₁ e₂ => fun i => e₁.eval G D g i + e₂.eval G D g i
  | .mul e₁ e₂ => fun i => e₁.eval G D g i * e₂.eval G D g i
  | .mulW e => fun i => ∑ j, disorderMatrix G D g i j * e.eval G D g j
  | .mulB e => fun i => ∑ j, walkMatrix G D i j * e.eval G D g j

/-- Sum of a list of history terms. -/
def HistTerm.sumList : List HistTerm → HistTerm
  | [] => .const 0
  | e :: es => .add e (sumList es)

/-- Product of a list of history terms. -/
def HistTerm.prodList : List HistTerm → HistTerm
  | [] => .const 1
  | e :: es => .mul e (prodList es)

/-- Natural-number power of a history term. -/
def HistTerm.pow (e : HistTerm) : ℕ → HistTerm
  | 0 => .const 1
  | k + 1 => .mul e (e.pow k)

/-- Build a `HistTerm` representing a multivariate polynomial applied coordinatewise to `u`. -/
noncomputable def HistTerm.ofMvPoly {K : ℕ} (P : MvPolynomial (Fin K) ℝ)
    (u : Fin K → HistTerm) : HistTerm :=
  HistTerm.sumList (P.support.toList.map fun d =>
    HistTerm.mul (.const (P.coeff d))
      (HistTerm.prodList ((List.finRange K).map fun k => (u k).pow (d k))))

/-- A polynomial message-passing recursion of depth `K ≥ 1` of the form `[EA, (5.3)]`,
allowing arbitrary deterministic subtraction coefficients `b_{t,s}` independent of the graph `G`
and degree `D`. In `[EA]`, the specific coefficients satisfy `[EA, (5.1)–(5.2)]`. -/
structure PolyRecursion where
  K : ℕ
  hK : 1 ≤ K
  f : (t : Fin K) → MvPolynomial (Fin t.val) ℝ
  b : (t : Fin K) → Fin t.val → ℝ

/-- The `t`-th message term `x_{t+1} = f_t(u_1, …, u_t)` and iterate term `u_{t+1}` of a
`PolyRecursion` as `HistTerm`s, defined jointly by recursion on `t < R.K`. -/
noncomputable def PolyRecursion.termsAux (R : PolyRecursion) :
    (t : ℕ) → (ht : t < R.K) → HistTerm × HistTerm
  | t, ht =>
    let xTerm : HistTerm :=
      HistTerm.ofMvPoly (R.f ⟨t, ht⟩) (fun s : Fin t => (R.termsAux s.val (lt_trans s.isLt ht)).2)
    let onsager : HistTerm :=
      HistTerm.sumList ((List.finRange t).map fun s : Fin t =>
        HistTerm.mul (.const (-R.b ⟨t, ht⟩ s)) (R.termsAux s.val (lt_trans s.isLt ht)).1)
    (xTerm, HistTerm.add (HistTerm.mulW xTerm) onsager)

/-- The `t`-th iterate `u_{t+1}` of a `PolyRecursion` as a `HistTerm`. -/
noncomputable def PolyRecursion.uTerm (R : PolyRecursion) (t : Fin R.K) : HistTerm :=
  (R.termsAux t.val t.isLt).2

/-- Evaluate the `K`-dimensional recursion history `u_i(g) ∈ ℝ^K` at site `i` of graph `G`. -/
noncomputable def PolyRecursion.eval (R : PolyRecursion) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ) (g : Pairs n → ℝ) (i : Fin n) :
    Fin R.K → ℝ :=
  fun t => (R.uTerm t).eval G D g i

/-! ## Binary entropy, TAP functional, planted relative entropy, and scalar transform -/

/-- Binary entropy `ent(s)` with probabilities `(1 ± s)/2` and natural logarithms
(using `0 * log 0 = 0`). -/
noncomputable def binEnt (s : ℝ) : ℝ :=
  -((1 + s) / 2) * Real.log ((1 + s) / 2) - ((1 - s) / 2) * Real.log ((1 - s) / 2)

/-- The TAP free energy functional (`[EA, (6.1)]`, Appendix A Lemma A.2):
`(β/2) m^T W m + h ∑_i m_i + ∑_i ent(m_i) + (β²/4) κ^T B κ`, with `κ_i = 1 - m_i²`. -/
noncomputable def tapEnergy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (β h : ℝ) (g : Pairs n → ℝ) (m : Fin n → ℝ) : ℝ :=
  (β / 2) * (∑ i, ∑ j, disorderMatrix G D g i j * m i * m j) +
  h * (∑ i, m i) +
  (∑ i, binEnt (m i)) +
  (β ^ 2 / 4) * (∑ i, ∑ j, walkMatrix G D i j * (1 - m i ^ 2) * (1 - m j ^ 2))

/-- The product spin weight `π_m(σ) = ∏_i (1 + σ_i m_i)/2` on `{-1, 1}^n`. -/
noncomputable def prodSpinWeight {n : ℕ} (m : Fin n → ℝ) (σ : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, (1 + spin (σ i) * m i) / 2

/-- Likelihood ratio `L_m(y)` (`[EA, Definition 6.1, (6.2)]`) of the planted product model `Q_m`
with respect to the standard Gaussian measure `P_0`. -/
noncomputable def plantedDensity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (β : ℝ) (m : Fin n → ℝ) (y : Pairs n → ℝ) : ℝ :=
  ∑ σ : Fin n → Bool, prodSpinWeight m σ *
    Real.exp (β * (∑ p : Pairs n, Real.sqrt (walkMatrix G D p.1.1 p.1.2) *
        (spin (σ p.1.1) - m p.1.1) * (spin (σ p.1.2) - m p.1.2) * y p) -
      β ^ 2 / 2 * (∑ p : Pairs n, walkMatrix G D p.1.1 p.1.2 *
        (spin (σ p.1.1) - m p.1.1) ^ 2 * (spin (σ p.1.2) - m p.1.2) ^ 2))

/-- Planted relative entropy `𝒟(m) = KL(Q_m ∥ P_0) = E_{P_0}[L_m(Y) log L_m(Y)]`
(`[EA, Definition 6.1]`). -/
noncomputable def plantedKL {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (β : ℝ) (m : Fin n → ℝ) : ℝ :=
  ∫ y, plantedDensity G D β m y * Real.log (plantedDensity G D β m y)
    ∂(stdGaussian (Pairs n))

/-- Scalar Gaussian channel density `ℓ_{m,r}(w)` (`[EA, Section 7.2]`). -/
noncomputable def scalarChannelDensity (m r w : ℝ) : ℝ :=
  let cp := Real.sqrt r * (1 - m)
  let cm := -(Real.sqrt r * (1 + m))
  (1 + m) / 2 * Real.exp (cp * w - cp ^ 2 / 2) +
    (1 - m) / 2 * Real.exp (cm * w - cm ^ 2 / 2)

/-- Scalar transform `ψ_m(r) = E[ℓ_{m,r}(Z) log ℓ_{m,r}(Z)]` (`[EA, (7.6)]`). -/
noncomputable def psiScalar (m r : ℝ) : ℝ :=
  ∫ w, scalarChannelDensity m r w * Real.log (scalarChannelDensity m r w) ∂(gaussianReal 0 1)

/-- Integrated scalar transform `ψ_μ(r) = ∫ ψ_m(r) μ(dm)` (`[EA, Section 7.2]`). -/
noncomputable def psiMeasure (psi : ℝ → ℝ → ℝ) (μ : Measure ℝ) (r : ℝ) : ℝ :=
  ∫ m, psi m r ∂μ

/-- Scalar relative-entropy profile `Γ_μ(s) = 2 (ψ_μ(β² s) - β² s² / 4)`
(`[EA, Section 7.2]`; integrated form `[EA, (7.8)]`). -/
noncomputable def gammaFunc (psi : ℝ → ℝ → ℝ) (β : ℝ) (μ : Measure ℝ) (s : ℝ) : ℝ :=
  2 * (psiMeasure psi μ (β ^ 2 * s) - β ^ 2 * s ^ 2 / 4)

/-! ## Named published inputs from Aronow–Lopatto [EA] (Hexagon 2610.00155v1) -/

/-- Parametric bundle of the cited published results from Aronow and Lopatto `[EA]`
(`hexagon:2610.00155v1`) used in the printed proof of Theorem 2.1 (Section 2 and Appendix A):
* `prop_4_1`: `[EA, Proposition 4.1]` (regular-graph upper bound, all `β ≥ 0, h ∈ ℝ`);
* `lem_7_2`: `[EA, Lemma 7.2(a),(c),(d)]` (regularity and `1/2`-Lipschitzness of `ψ_m(r)`);
* `prop_5_2_cor_7_6`: `[EA, Proposition 5.2, §5.9, Proposition 5.6, Proposition 5.25, Corollary 7.6]`
  (hypercube deterministic-Onsager polynomial AMP recursion, state evolution, TAP energy lower
  bound, Wasserstein-1 closeness to the Parisi center law `μ_+`, and `limsup sup_{[0,1]} Γ ≤ 0`);
* `thm_6_2`: `[EA, Theorem 6.2 & Remark 6.3]` specialized via `[EA, Lemma 5.4]` to
  deterministic-Onsager polynomial recursions with terminal map `θ : ℝ^K → (-1, 1)`;
* `thm_7_5_b`: `[EA, Theorem 7.5(b)]` (planted relative entropy upper bound from `(7.13)`). -/
structure EAPublishedInputsGen
    (pFn : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → ℝ → ℝ → ℝ)
    (PFn : ℝ → ℝ → ℝ)
    (tapFn : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ℕ → ℝ → ℝ → (Pairs n → ℝ) → (Fin n → ℝ) → ℝ)
    (DFn : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ℕ → ℝ → (Fin n → ℝ) → ℝ)
    (psiFn : ℝ → ℝ → ℝ) : Prop where
  prop_4_1 :
    ∀ β h : ℝ, 0 ≤ β → ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ,
      ∀ (D n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 1 ≤ n → D₀ ≤ D →
        G.IsRegularOfDegree D → pFn (walkMatrix G D) β h ≤ PFn β h + ε
  lem_7_2 :
    (∀ m ∈ Set.Icc (-1 : ℝ) 1, psiFn m 0 = 0) ∧
    ContinuousOn (fun p : ℝ × ℝ => psiFn p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) ∧
    ∀ m ∈ Set.Icc (-1 : ℝ) 1, ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ →
      |psiFn m r₁ - psiFn m r₂| ≤ (1 / 2 : ℝ) * |r₁ - r₂|
  prop_5_2_cor_7_6 :
    ∀ β h : ℝ, 0 < β → 0 < h →
      ∃ (μPlus : Measure ℝ), IsProbabilityMeasure μPlus ∧ μPlus (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
        (∀ (μSeq : ℕ → Measure ℝ), (∀ k, IsProbabilityMeasure (μSeq k)) →
          (∀ k, μSeq k (Set.Icc (-1 : ℝ) 1)ᶜ = 0) →
          (∀ f : ℝ → ℝ, Continuous f →
            Tendsto (fun k => ∫ x, f x ∂(μSeq k)) atTop (𝓝 (∫ x, f x ∂μPlus))) →
          ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
            ∀ s ∈ Set.Icc (0 : ℝ) 1, gammaFunc psiFn β (μSeq k) s ≤ η) ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ (R : PolyRecursion) (θ : (Fin R.K → ℝ) → ℝ) (A : Matrix (Fin R.K) (Fin R.K) ℝ),
            Continuous θ ∧ (∀ x, θ x ∈ Set.Ioo (-1 : ℝ) 1) ∧
            (∀ P : MvPolynomial (Fin R.K) ℝ,
              Tendsto (fun D : ℕ =>
                ∫ g, MvPolynomial.eval
                    (R.eval (hypercubeGraph D) D g ⟨0, Nat.pow_pos Nat.zero_lt_two⟩) P
                  ∂(stdGaussian (Pairs (2 ^ D))))
                atTop
                (𝓝 (∫ z, MvPolynomial.eval (A.mulVec z) P ∂(stdGaussian (Fin R.K))))) ∧
            (∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop,
              PFn β h - ε - η ≤
                ((2 ^ D : ℕ) : ℝ)⁻¹ *
                  ∫ g, tapFn (hypercubeGraph D) D β h g
                    (fun i => θ (R.eval (hypercubeGraph D) D g i))
                    ∂(stdGaussian (Pairs (2 ^ D)))) ∧
            (∀ f : ℝ → ℝ, LipschitzWith 1 f →
              |∫ z, f (θ (A.mulVec z)) ∂(stdGaussian (Fin R.K)) - ∫ x, f x ∂μPlus| ≤ ε)
  thm_6_2 :
    ∀ (β h δ : ℝ), 0 ≤ β → 0 ≤ δ →
      ∀ (R : PolyRecursion) (θ : (Fin R.K → ℝ) → ℝ),
        Continuous θ → (∀ x, θ x ∈ Set.Ioo (-1 : ℝ) 1) →
        ∀ (n D : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj],
          (∀ k, 1 ≤ n k) → (∀ k, (G k).IsRegularOfDegree (D k)) → Tendsto D atTop atTop →
          (∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
            (n k : ℝ)⁻¹ * ∫ g, DFn (G k) (D k) β (fun i => θ (R.eval (G k) (D k) g i))
              ∂(stdGaussian (Pairs (n k))) ≤ δ + η) →
          ∀ (L : ℝ),
            (∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
              L - η ≤ (n k : ℝ)⁻¹ * ∫ g, tapFn (G k) (D k) β h g
                (fun i => θ (R.eval (G k) (D k) g i)) ∂(stdGaussian (Pairs (n k)))) →
            ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
              L - 4 * β * Real.sqrt δ - η ≤ pFn (walkMatrix (G k) (D k)) β h
  thm_7_5_b :
    ∀ (β : ℝ), 0 ≤ β →
      ∀ (n D : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k))) [∀ k, DecidableRel (G k).Adj],
        (∀ k, 1 ≤ n k) → (∀ k, (G k).IsRegularOfDegree (D k)) → Tendsto D atTop atTop →
        ∀ (m : ∀ k, (Pairs (n k) → ℝ) → Fin (n k) → ℝ),
          (∀ k, Measurable (m k)) →
          (∀ k g i, m k g i ∈ Set.Icc (-1 : ℝ) 1) →
          ∀ (μ : Measure ℝ), IsProbabilityMeasure μ → μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0 →
            (∀ a : ℝ, 0 < a →
              Tendsto (fun k =>
                ∫ g, sSup {v : ℝ | ∃ y : Fin (n k) → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
                  v = |(n k : ℝ)⁻¹ * ∑ i : Fin (n k),
                    (psiFn (m k g i) (a + 2 * β ^ 2 * ∑ j, walkMatrix (G k) (D k) i j * y j) -
                     psiMeasure psiFn μ
                       (a + 2 * β ^ 2 * ∑ j, walkMatrix (G k) (D k) i j * y j))|}
                  ∂(stdGaussian (Pairs (n k))))
                atTop (𝓝 0)) →
            ∀ (M : ℝ), (∀ s ∈ Set.Icc (0 : ℝ) 1, gammaFunc psiFn β μ s ≤ M) →
              ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop,
                (n k : ℝ)⁻¹ * ∫ g, DFn (G k) (D k) β (m k g) ∂(stdGaussian (Pairs (n k))) ≤
                  M / 2 + η

/-- Normalized `ℓ^2` norm `‖x‖_{2,n} = (n⁻¹ ∑_i x_i²)^{1/2}` on `Fin n → ℝ`. -/
noncomputable def norm2n {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2)

/-- The centered empirical functional
`A_r(g) = n⁻¹ ∑_i (Υ(θ(u_i(g)), r_i) - E[Υ(θ(A Z), r_i)])` of Appendix A, Lemma A.4. -/
noncomputable def functionalA (R : PolyRecursion) (θ : (Fin R.K → ℝ) → ℝ)
    (A : Matrix (Fin R.K) (Fin R.K) ℝ) (Υ : ℝ → ℝ → ℝ) {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : ℕ)
    (r : Fin n → ℝ) (g : Pairs n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    (Υ (θ (R.eval G D g i)) (r i) - ∫ z, Υ (θ (A.mulVec z)) (r i) ∂(stdGaussian (Fin R.K)))

/-- The concrete `[EA]` inputs instantiated at the actual Ising spin-glass pressure,
TAP functional, planted relative entropy, and scalar transform, with a common auxiliary pressure
function `P : ℝ → ℝ → ℝ`. Downstream, `P` is identified with `parisiSK` on `(0, ∞) × (0, ∞)`,
from which SK thermodynamic limit existence and uniform convergence of the physical pressure extend
to all `β ≥ 0` and `h ∈ ℝ` via finite-size bounds (rather than being assumed here). -/
def EAPublishedInputs : Prop :=
  ∃ P : ℝ → ℝ → ℝ,
    EAPublishedInputsGen (@pressure) P (@tapEnergy) (@plantedKL) psiScalar

end SpinGlassHighDim
