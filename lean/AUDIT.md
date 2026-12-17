# Kernel axiom audit

Lean reported dependencies for 42 distinct declarations in 42 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 8.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `HDXCone.corollary_1D_drift` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.corollary_1D_exact` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.farkas_lemma` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.lemma_2_1_C2_value` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.lemma_2_1_constants` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.lemma_2_1_outer_bound` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.lemma_2_1_projection` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.lemma_2_1_psi_curvature` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.oq_7_2_isolated_le` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.sec2_1_coupled_backexchange` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.sec2_2_rate_shift` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.sec2_4_ambiguity_example` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.sec2_4_cleavage_example` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1A_bisection` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1A_equiv` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1A_mono` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1A_outer` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1A_polytope` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1B_cone` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1B_equiv` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1C_degenerate_slice` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1C_hessian` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1C_nonconvex` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1C_persp` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1C_sandwich` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1C_weights` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1_farkas` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_1_farkas_given` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_2_baseline` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_2_farkas` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_2_farkas_given` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_2_outer_sound` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_2_polytope` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_3_envelope` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_3_identity` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_3_variance` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_4A` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_4B_support` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_4B_swap` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_4C_equiv` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_4C_timewise` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `HDXCone.theorem_5` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
