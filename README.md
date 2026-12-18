# Parisi's Replica Symmetry Breaking Proved for Fixed-Range Spin Glasses in High Dimensions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 17, 2026; `v1` preserved at tag `v1`)  
**Preprint (Zenodo):** [latest version: 10.5281/zenodo.25325454](https://doi.org/10.5281/zenodo.25325454) ([v1: 10.5281/zenodo.25325455](https://doi.org/10.5281/zenodo.25325455))  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_high-dimensional-spin-glass-frsb/tree/v2/lean

This repository contains the frozen `v2` manuscript ([`paper/high_dimensional_spin_glass_frsb_v2.pdf`](paper/high_dimensional_spin_glass_frsb_v2.pdf), 39 pages), public LaTeX source ([`paper/high_dimensional_spin_glass_frsb.tex`](paper/high_dimensional_spin_glass_frsb.tex)) and figures ([`paper/figures/`](paper/figures/)), and the Lean 4 formalization companion (`lean/` and `comparator/`) for *Parisi's Replica Symmetry Breaking Proved for Fixed-Range Spin Glasses in High Dimensions*.

## Summary

For symmetric nonnegative stochastic variance matrices `K`, we prove that the expected free energy per spin of a Gaussian Ising spin glass converges uniformly to the Sherrington–Kirkpatrick (SK) Parisi formula as `max K_ij → 0`. That settles Aronow and Lopatto's general regular-graph problem with no symmetry or spectral assumptions. For unperturbed fixed-range walk-mixture matrices `K = J` built from the walk matrix `S` (such as `J = (S² + S³)/2` on high-dimensional tori or simple `D`-regular graphs as `D → ∞`), we prove local overlap synchronization and convergence to the SK Ruelle probability cascade. From that limit we deduce Ghirlanda–Guerra identities, ultrametricity, Poisson–Dirichlet weights, non-self-averaging, and zero-field full replica symmetry breaking for all `β > 1`, and we also prove zero-field local temperature chaos. For all vanishing-entry stochastic matrices, including nearest-neighbor models, we also establish uniform pairwise and local zero-field disorder chaos. Selected results of this paper are formalized in Lean.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/high_dimensional_spin_glass_frsb_v2.pdf` | Frozen `v2` manuscript PDF (39 pages) |
| `paper/high_dimensional_spin_glass_frsb.tex` | Public LaTeX source for `v2` |
| `paper/figures/` | Vector PDF figures (`fig1_spin_glass_landscape.pdf`, `fig2_spectral_collapse.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`25` mapped declarations across `36` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and Lean companion |

## Lean 4 Verification Scope

- **`v2` carry-over note:** The `lean/` and `comparator/` directories carry over bit-for-bit unchanged from `v1`; all `25` formalized declarations retain their exact `v1` numbering, while non-formalized proofs were relocated in `v2` to Appendices A–D (Theorem 2.1 proof in Appendix A, Sections 4–5 in Appendices B–C, and the two-temperature cavity analysis of Section 6 in Appendix D).
- **Scope (`25` mapped declarations across `25` mapped rows of `34` total rows: `16` unconditional + `9` conditional, `0` custom axioms, `0` cited axioms):** Universal zero-field disorder chaos (Theorem 1.3(a), displays `(6.1)` and `(6.2)` of Theorem 6.1) is formalized in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) from Lean's three standard axioms without further assumptions, together with Lemma 3.2, the rounding Lemma 2.2, and the reduction of Theorem 2.1 to regular graphs; the synchronization and spectral-collapse results of Section 3 (Lemmas 3.1 and 3.3, Theorem 3.4, and Corollary 3.6) and Proposition 6.3 at a uniformly random root are formalized given Theorem 2.1, and the pointwise weighted upper bound of Theorem 2.1 given Proposition 4.1 of Aronow and Lopatto. The proofs were checked with `lake comparator` using `nanoda 0.4.32`. Lemma 3.1, Theorem 3.4, and Corollary 3.6(3) also take the differentiability of the Parisi formula in `β` from Aronow and Lopatto, and Proposition 6.3 the high-temperature value `log 2 + β²/4`; Theorem 2.1 itself (Appendix A), Corollary 3.7, Sections 4 and 5 (Appendices B–C), and the two-temperature cavity analysis of Section 6 (Appendix D) are not formalized. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript, LaTeX source, and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
