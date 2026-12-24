# Kernel axiom audit

Lean reported dependencies for 37 distinct declarations in 37 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 8.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SpinGlassHighDim.cor_3_6_1` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.cor_3_6_2` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.cor_3_6_3` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.lemma_2_2` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.lemma_3_1` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.lemma_3_2` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.lemma_3_3` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.lemma_A_1_expectation` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.lemma_A_1_moments_bound` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.lemma_A_2` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.lemma_A_3` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.lemma_A_4` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.prop_6_3` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.sec_1_2_half_mixture` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.sec_2_comparison` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.sec_3_1_kernel` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.sec_3_regular_sequence` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.sec_A_inputs_schema_satisfiable` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_beta_deriv` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_beta_deriv_bounds` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_beta_zero` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_field_lipschitz` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_field_reversal` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_ground_state` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_ground_state_limit` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_profile_pressure` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_profile_pressure_iff` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_reduction` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_regular` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_sk_limit` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_uniform` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_2_1_upper` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_3_4` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_3_4_poly` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_6_1` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_6_1_local` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassHighDim.thm_6_1_local_limit` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
