# Kernel axiom audit

Lean reported dependencies for 25 distinct declarations in 25 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 9.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SpinGlassHighDim.cor_3_6_1` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.cor_3_6_2` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.cor_3_6_3` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.lemma_2_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.lemma_3_1` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.lemma_3_2` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.lemma_3_3` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.prop_6_3` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.sec_1_2_half_mixture` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.sec_2_comparison` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.sec_3_1_kernel` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.sec_3_regular_sequence` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_beta_deriv` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_beta_deriv_bounds` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_beta_zero` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_field_lipschitz` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_field_reversal` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_ground_state` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_reduction` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_upper` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_3_4` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_3_4_poly` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_6_1` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_6_1_local` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_6_1_local_limit` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
