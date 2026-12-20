# Reading the universal zero-field disorder chaos theorem

[SpinGlassDisorderChaos.universal_zero_field_disorder_chaos](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes Theorem 1.3(a) and Theorem 6.1, equations (6.1)–(6.2) of [*Parisi's Replica Symmetry Breaking Proved for Fixed-Range Spin Glasses in High Dimensions*](https://doi.org/10.5281/zenodo.25325454) ([Zenodo `v2`](https://zenodo.org/records/25367099)). See the [public `v2` TeX source](https://github.com/david44hello/paper_high-dimensional-spin-glass-frsb/blob/fc722fde27ac77ee6176375896a603ea133ae0f7/paper/high_dimensional_spin_glass_frsb.tex), lines 160–168, 534–555, and 613–617.

## Setting and Mathlib primitives

The compared statement in [RegistryChallenge.lean](RegistryChallenge.lean) imports only five Mathlib modules (`Mathlib.Probability.Distributions.Gaussian.Real`, `Mathlib.MeasureTheory.Constructions.Pi`, `Mathlib.MeasureTheory.Integral.Bochner.Basic`, `Mathlib.Analysis.SpecialFunctions.Sqrt`, and `Mathlib.Data.Matrix.Mul`), introduces zero top-level custom definitions (using nine explicit theorem-local `let` bindings) and zero custom interface structures, and contains one intentional comparison placeholder.

The [proof](RegistrySolution.lean) uses the same five public Mathlib imports and privately imports only `SpinGlassHighDim.Proofs.LocalLimit`, discharging the theorem with zero open proofs and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). All files under `SpinGlassHighDim/` are retained unchanged from the public `v2` release (commit `fc722fde27ac77ee6176375896a603ea133ae0f7`).

Model conventions retained verbatim from `SpinGlassHighDim.Defs.Model` at zero external field (`h = 0`):

- Spins `σ_x ∈ {-1, 1}` are encoded as Booleans (`true ↦ 1`, `false ↦ -1`) on `Fin n`.
- Standard normal bond variables `g, g'` are indexed over all unordered pairs `{i, j}` with `i < j` under the product Gaussian measure `Measure.pi (fun _ => gaussianReal 0 1)`. Missing bonds (`K_{ij} = 0`) enter `H_K(σ) = ∑_{i < j} √K_{ij} g_{ij} σ_i σ_j` with weight `√0 = 0` and integrate out with factor `1`; diagonal entries `K_{ii}` do not enter `H_K`.
- The correlated second disorder is `g^(2) = ρ g + √(1 − ρ²) g'`, integrated in nested order `∫ g, ∫ g', ... ∂(stdGaussian n) ∂(stdGaussian n)`.
- Gibbs averages `⟨·⟩_g` and independent two-system cross averages `⟨·⟩_{g^(1), g^(2)}` are normalized explicitly by the strictly positive partition functions `Z_{K,β}(g)` and `Z_{K,β}(g^(1)) Z_{K,β}(g^(2))`.

## Structure of the theorem and proof (Walsh-sign route vs. printed Hermite proof)

Whereas the published `v2` proof of Theorem 6.1 uses an infinite Hermite expansion, Stein's identity, and a Bessel-per-path derivative bound, the Lean proof in `SpinGlassHighDim.Proofs.LocalLimit` (and its unconditional dependencies `KernelFacts`, `BondRemoval`, `SignExpansion`, `CutEstimate`, `SignDeletion`, `SignedGaussian`, `Erasure`, `ErasureBound`, `GaugeCuts`, `GaussianMass`, `NoiseEstimate`, and `DisorderChaos`) uses a finite Walsh sign expansion on Gaussian copies:

1. **Exact coupled sign-copy representation (`SignedGaussian`, `NoiseEstimate`):** For any fixed `ρ ∈ (−1, 1)`, each Gaussian bond is split into a finite average of signed independent Gaussian copies together with independent Gaussian noise so that the second system omits one sign per bond while achieving exact bond correlation `ρ` (handling both positive and negative `ρ`).
2. **High-support geometric decay (`SignExpansion`, `NoiseEstimate`):** Expanding the Gibbs pair correlation `⟨σ_x σ_y⟩` in Walsh functions of the bond signs, any term supported on more than `L` distinct bonds suffers a geometric survival factor strictly below `1`, bounding the high-support tail uniformly in `n` and `K`.
3. **Low-support spin-flip gauge cut bound (`GaugeCuts`, `CutEstimate`, `BondRemoval`, `SignDeletion`, `Erasure`, `ErasureBound`, `GaussianMass`, `DisorderChaos`):** Zero-field spin-flip gauge invariance forces the bond support of every nonzero Walsh coefficient to intersect every cut separating `x` from `y` (`bridges x y`, equivalently to contain an `x`–`y` path). Deleting bonds sequentially via antisymmetrization with an erased Gibbs law bounds the low-support mass proportionally to `max_{i,j} K_{ij} ≤ b`, with constants depending only on `β`, `ρ`, and `L`, never on `n`.
4. **Finite-volume local overlap transfer and uniform limit (`KernelFacts`, `LocalLimit`):** Expanding `((T q^(12))_x)^2 = ∑_{y,z} T_{xy} T_{xz} q_y q_z` and using conditional independence of replicas given `(g, g^(2))` separates the diagonal sum `∑_y T_{xy}^2 ≤ b_T` from the off-diagonal sum bounded by `c` (where `c ≥ 0` bounds all distinct-site absolute pairwise cross-disorder expectations `|E[⟨σ_y σ_z⟩_{g^(1)} ⟨σ_y σ_z⟩_{g^(2)}]|`), proving `E⟨((T q^(12))_x)^2⟩ ≤ b_T + c` for every nonnegative row-stochastic `T` (including symmetric `T`, without needing `T` to be symmetric) and yielding the uniform local limit as the largest entries of both `K` and `T` tend to zero under one threshold `b`.

## Scope boundary

This comparison covers only `SpinGlassDisorderChaos.universal_zero_field_disorder_chaos` (Theorem 1.3(a) and Theorem 6.1, displays (6.1)–(6.2)). In conjunct (2), the finite inequality allows arbitrary real `K`, `β`, and `ρ`, with `Real.sqrt` totalized to `0` on nonpositive arguments outside `K_{ij} ≥ 0` or `|ρ| ≤ 1`.

The Parisi pressure Theorem 2.1, replica symmetry breaking, synchronization and spectral collapse (Section 3), Ruelle probability cascades (Sections 4–5), zero-field temperature chaos (Theorem 1.3(b), Proposition 6.3, and Theorem 6.4), the quantitative decay rate and two-temperature disorder-chaos extension in Remark 6.2, and separate formal proofs for specific graph families remain outside this comparison. Other modules inside `SpinGlassHighDim/` retained unchanged from public `v2` are likewise outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the sole compared theorem together with its three underlying declarations in `SpinGlassHighDim.Paper.Statements`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms.lean](PrintAxioms.lean). The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one intentional comparison placeholder warning; `RegistrySolution` and `SpinGlassHighDim` compile with zero warnings and zero open proofs.

The `SpinGlassHighDim/` library subtree in this package (`34` `.lean` files, Git tree `9077f6d63d0bd97e27e72abe8ffcf3ec6e7b59f2`) together with `SpinGlassHighDim.lean`, `lean-toolchain`, and `lake-manifest.json` is retained byte-for-byte unchanged from the public `v2` release (commit `fc722fde27ac77ee6176375896a603ea133ae0f7`, whose full `lean/` tree was `e9b8045a45bd15ba2cff952322c0106df0d16bce`, before adding `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, and `formalization.yaml` and updating `lakefile.toml`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `FROZEN_STATEMENTS_SHA256SUMS`, documentation, and `scripts/`). The full public `v2` `lean/` tree (`e9b8045a...`) previously passed seven-run export verification (`leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean`, `con-leche`, `con-ron`, bundled NanoDa, and standalone NanoDa `0.4.32`). On this registry package's frozen Lean and Comparator inputs, independent verification passed cold `bash scripts/check.sh` (frozen statement hashes, source scan, full build, and `[propext, Classical.choice, Quot.sound]` axiom purity for all `4` mapped declarations), native `leanchecker` replay of all `35` declaring modules plus `1` empty parent, sandboxed `lake comparator` in standard mode, `--paranoid` mode, and standalone NanoDa `0.4.32` mode, and a changed-definition negative control (`1 − ρ²` altered to `2 − ρ²`, rejected as expected).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
