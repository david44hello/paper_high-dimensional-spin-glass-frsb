# Universal zero-field disorder chaos for weighted Gaussian Ising spin glasses

The [single compared theorem](RegistryChallenge.lean) proves universal zero-field disorder chaos for weighted Gaussian Ising spin glasses at fixed inverse temperature `β > 0` and disorder correlation `ρ ∈ (−1, 1)`: uniform pairwise cross-disorder correlation decay as the largest entry of `K` tends to zero across all system sizes `n`, all symmetric nonnegative row-stochastic variance matrices `K`, and all distinct sites `x ≠ y`; the finite-volume sitewise local overlap bound `E⟨((T q^(12))_x)^2⟩ ≤ b_T + c` for every nonnegative row-stochastic averaging kernel `T` with entries `≤ b_T` and every `c ≥ 0` bounding `|E[⟨σ_y σ_z⟩_{g^(1)} ⟨σ_y σ_z⟩_{g^(2)}]|` over all `y ≠ z`; and the uniform local cross-disorder overlap limit as the largest entries of both `K` and `T` tend to zero under one entry threshold `b` bounding both `K` and `T`, formalizing [Theorem 1.3(a) and Theorem 6.1, equations (6.1)–(6.2)](https://doi.org/10.5281/zenodo.25325454) (public `v2` TeX lines 160–168, 534–555, and 613–617) in Lean `v4.35.0`.

The [statement](RegistryChallenge.lean) imports only Mathlib, introduces zero top-level custom definitions (nine explicit theorem-local `let` bindings) and zero custom interface structures, and contains one intentional comparison placeholder. The [proof](RegistrySolution.lean) imports the same five Mathlib modules publicly and privately imports only the unconditional disorder-chaos module `SpinGlassHighDim.Proofs.LocalLimit`, with zero open proofs and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The [guide](WHAT_TO_READ.md) explains the Walsh-sign proof architecture and verification checks, and links the [4 mapped declarations](CLAIM_MAP.tsv). Theorem 2.1 (Parisi pressure), replica symmetry breaking, Section 3 synchronization and spectral collapse, Sections 4–5 Ruelle probability cascades, zero-field temperature chaos (Theorem 1.3(b), Proposition 6.3, and Theorem 6.4), Remark 6.2's quantitative decay rate and two-temperature extension, and separate formal proofs for specific graph families remain outside this comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3, and GNU coreutils. From this directory run

```bash
bash scripts/check.sh
```

The first run downloads pinned Mathlib artifacts if not already cached. The independent statement module has one intentional comparison placeholder warning; `RegistrySolution` and `SpinGlassHighDim` compile with zero warnings and zero open proofs. The command checks frozen hashes, scans all Lean files, and verifies axiom dependencies for all 4 mapped declarations, ending with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` (and `lake comparator --paranoid`) in this directory to compare `RegistrySolution` against `RegistryChallenge`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
