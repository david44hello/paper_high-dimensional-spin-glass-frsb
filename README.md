# Parisi's Replica Symmetry Breaking Proved for Fixed-Range Spin Glasses in High Dimensions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)  
**Preprint (Zenodo):** [v1: 10.5281/zenodo.25325455](https://doi.org/10.5281/zenodo.25325455) ([latest version: 10.5281/zenodo.25325454](https://doi.org/10.5281/zenodo.25325454))

This repository contains the frozen manuscript ([`paper/high_dimensional_spin_glass_frsb_v1.pdf`](paper/high_dimensional_spin_glass_frsb_v1.pdf), `v1`), public LaTeX source ([`paper/high_dimensional_spin_glass_frsb.tex`](paper/high_dimensional_spin_glass_frsb.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Parisi's Replica Symmetry Breaking Proved for Fixed-Range Spin Glasses in High Dimensions*.

## Summary

Aronow and Lopatto showed that the free energy of the nearest-neighbor Edwards–Anderson spin glass on the torus `(ℤ/Lℤ)^d` and on the hypercube converges, as `d → ∞`, to the Sherrington–Kirkpatrick (SK) Parisi formula, and left open whether the same holds on every sequence of regular graphs of diverging degree. This paper proves a stronger, weighted form: for every symmetric nonnegative stochastic variance matrix `K`, the expected free energy per spin converges to the Parisi formula, uniformly in the system size, as `max K_ij → 0`; the ground-state energy converges as well. For fixed-range walk-mixture variance kernels such as `J = (S² + S³)/2` (range `3` in every dimension, where `S` is the random-walk matrix of the graph), the paper then proves, with no added perturbation, that the local overlaps synchronize across bounded distances and that the local overlap array converges to the SK Ruelle probability cascade: Ghirlanda–Guerra identities, ultrametricity, Poisson–Dirichlet cluster weights, non-self-averaging, and full replica symmetry breaking at zero field for every `β > 1`. Zero-field disorder chaos for every model with vanishing coupling variances (including the nearest-neighbor model) and zero-field local temperature chaos for the walk-mixture models are also proved. The state structure of the pure nearest-neighbor model remains open.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/high_dimensional_spin_glass_frsb_v1.pdf` | Frozen `v1` manuscript PDF (35 pages) |
| `paper/high_dimensional_spin_glass_frsb.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`25` mapped declarations across `36` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`25` mapped declarations across `25` mapped rows of `34` total rows: `16` unconditional + `9` conditional, `0` custom axioms, `0` cited axioms; Theorem 2.1 lower bound, Corollary 3.7, Sections 4–5, and Theorem 6.10 two-temperature cavity analysis remain in paper):** Universal zero-field disorder chaos (Theorem 1.3(a), displays `(6.1)` and `(6.2)` of Theorem 6.1) is formalized in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) from Lean's three standard axioms without further assumptions, together with Lemma 3.2, the rounding Lemma 2.2, and the reduction of Theorem 2.1 to regular graphs; the synchronization and spectral-collapse results of Section 3 (Lemmas 3.1 and 3.3, Theorem 3.4, and Corollary 3.6) and Proposition 6.3 at a uniformly random root are formalized given Theorem 2.1, and the pointwise weighted upper bound of Theorem 2.1 given Proposition 4.1 of Aronow and Lopatto. The proofs were checked with `lake comparator` using `nanoda 0.4.32`. Lemma 3.1, Theorem 3.4, and Corollary 3.6(3) also take the differentiability of the Parisi formula in `β` from Aronow and Lopatto, and Proposition 6.3 the high-temperature value `log 2 + β²/4`; Theorem 2.1 itself, Corollary 3.7, Sections 4 and 5, and the two-temperature cavity analysis of Section 6 are not formalized. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
