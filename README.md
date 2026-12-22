# Parisi's Replica Symmetry Breaking Proved for Fixed-Range Spin Glasses in High Dimensions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/GRJTV.RVYMX  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25542422  
**Preprint (Zenodo):** [latest version: 10.5281/zenodo.25325454](https://doi.org/10.5281/zenodo.25325454) ([v1: 10.5281/zenodo.25325455](https://doi.org/10.5281/zenodo.25325455))  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_high-dimensional-spin-glass-frsb/tree/v2/lean

This repository contains the frozen `v3` manuscript ([`paper/high_dimensional_spin_glass_frsb_v3.pdf`](paper/high_dimensional_spin_glass_frsb_v3.pdf), 39 pages), public LaTeX source ([`paper/high_dimensional_spin_glass_frsb.tex`](paper/high_dimensional_spin_glass_frsb.tex)) and figures ([`paper/figures/`](paper/figures/)), and the Lean 4 formalization companion (`lean/` and `comparator/`) for *Parisi's Replica Symmetry Breaking Proved for Fixed-Range Spin Glasses in High Dimensions*.

## Summary

For symmetric nonnegative stochastic variance matrices `K`, we prove that the expected free energy per spin of a Gaussian Ising spin glass converges uniformly to the Sherrington–Kirkpatrick (SK) Parisi formula as `max K_ij → 0`. That settles Aronow and Lopatto's general regular-graph problem with no symmetry or spectral assumptions. For unperturbed fixed-range walk-mixture matrices `K = J` built from the walk matrix `S` (such as `J = (S² + S³)/2` on high-dimensional tori or simple `D`-regular graphs as `D → ∞`), we prove local overlap synchronization and convergence to the SK Ruelle probability cascade. From that limit we deduce Ghirlanda–Guerra identities, ultrametricity, Poisson–Dirichlet weights, non-self-averaging, and zero-field full replica symmetry breaking for all `β > 1`, and we also prove zero-field local temperature chaos. For all vanishing-entry stochastic matrices, including nearest-neighbor models, we also establish uniform pairwise and local zero-field disorder chaos.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/high_dimensional_spin_glass_frsb_v3.pdf` | Frozen `v3` manuscript PDF (39 pages) |
| `paper/high_dimensional_spin_glass_frsb.tex` | Public LaTeX source for `v3` |
| `paper/figures/` | Vector PDF figures (`fig1_spin_glass_landscape.pdf`, `fig2_spectral_collapse.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`25` mapped declarations across `36` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and Lean companion |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_high-dimensional-spin-glass-frsb/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-20-000110` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000110&version=1 registers 1 selected statement, for Theorem 1.3(a), on tag https://github.com/david44hello/paper_high-dimensional-spin-glass-frsb/tree/v2.01/lean ). 16 of 25 checked statements are proved unconditionally (including Theorem 1.3(a), Theorem 6.1, Lemmas 2.2 and 3.2, and the step from regular graphs to all variance matrices in Theorem 2.1), and 9 (the upper bound for the pressure in Theorem 2.1 at each fixed temperature and field, Lemmas 3.1 and 3.3, Theorem 3.4 with a consequence for polynomials, the three parts of Corollary 3.6, and Proposition 6.3 at a random vertex) are proved from Proposition 4.1 of Aronow and Lopatto for the upper bound, and for the others from Theorem 2.1 of this paper, in part with the differentiability or the high-temperature value of the Parisi formula from Aronow and Lopatto, where Lean defines m by the derivative of that formula, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1, Theorem 1.2, Theorem 1.3(b), and Theorem 2.1 are not formalized as stated.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:49:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
