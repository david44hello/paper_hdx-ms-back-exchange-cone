# What is proved, and what is outside the formalization

All statements are in `HDXCone/Paper/Statements.lean`, one theorem per claim, named by the paper's numbering. The definitions they use are in `HDXCone/Defs.lean`. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the paper's mathematical claims that this formalization maps, with the Lean theorems that cover each one and its status. [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. No result is taken as an assumption; Farkas' lemma, which the paper cites, is proved here as well.

## How the paper's objects are written in Lean

- A protection factor is an element `P` of `[0, ∞]`. The uptake of one amide with intrinsic rate `k` at time `t` is `kernel k t P = 1 - exp(-k t / P)`, and `0` at `P = ∞` (the exchange-inert atom).
- A Borel probability measure on `[P_min, ∞]` is a probability measure on `[0, ∞]` with no mass below `P_min` (`IsProtectionMeasure`).
- The log-spaced grid `P₁ r^g` (`g = 0, …, G - 1`) with the atom `∞` is `logGrid`.
- A dataset (`Dataset`) has residues, peptides with their exchangeable amide sets `𝓘_p`, intrinsic rates, and one row per peptide–timepoint pair with its time, observed uptake and working residual scale `σ^eff`.
- The grid uptake `(A_p w)_m`, the continuous uptake `D_p^true(t_m; μ)` of Eq. (1), the residuals `e` and `r`, the feasible polytope `𝓕_∞(z)` of Eq. (3) (with an optional right-hand-side slack, which gives the outer polytope), the outer slack of Eq. (1b), and the objectives `χ²_global`, `χ²_persp` and the uniform lower bound of Theorem 1C are written exactly as in Section 2.1.
- Theorem 2's null is written twice: with measures (`localNullContinuous`) and on the grid (`localNullGrid`); recoveries are matched-LC (`|β¹ - β⁰| ≤ δ_LC β⁰`) or independent.
- The Farkas certificates (`FarkasCertificate`, `FarkasCertificate2`) list one nonnegative multiplier for each inequality of the linear program and a free multiplier for each equality; their combination is identically `1`.

## What is proved

- **Lemma 2.1.** The suprema `e^{-1}` and `C₂ = (2 + √5) e^{-(3+√5)/2}` (both attained), `C₂ < e^{-1}`, the second derivative in `s = ln P`, and the printed value `0.30900479`. One map from measures to grid weights, independent of the rate and the time, satisfies the bound (1b) for every positive rate and every positive time.
- **Theorem 1A.** Eq. (3); the polytope is compact and convex and grows with `z`; the halving bound for bisection; every continuous feasible ensemble maps into the outer polytope.
- **Theorem 1B.** Eq. (4); each constraint has a convex solution set and is monotone in `ρ`.
- **Theorem 1C.** An explicit instance where `χ²_global` is not convex; the Hessian of `u²/β²`; the weights inequality; `χ²_persp` is convex and lies between the lower bound and `χ²_global`; the sandwich (6), with the minimum of `χ²_persp` attained.
- **Theorem 1 (item 4) and Theorem 2.** An empty polytope, single-state or two-state, has an explicit Farkas dual certificate, and conversely. This is existence and soundness; the sparsity of the exported certificates and the exact-rational checks of the data runs are not formalized.
- **Corollary 1D**, the model-scope example of Section 2.1, and the rate-shift example of Section 2.2.
- **Theorem 2.** Emptiness of the outer polytope rules out the continuous null; the polytope is compact and convex; the single-state guardrail.
- **Theorem 3.** Eq. (8) with its equality case, for mutually independent 0/1 indicators with arbitrary means; Eq. (9) under the stated background assumptions.
- **Theorems 4A, 4B, 4C and 5**, and the two examples of Section 2.4.
- **Open Question 7.2.** `B` interval peptides isolate at most `2B - 1` positions.

## What is outside the formalization

- The computations on data (Sections 3 to 6 and the numbered results of the abstract): corpus results, certificates found on data, Monte Carlo and simulation studies, blind containment, scans and co-design.
- Printed decimal values other than `C₂`, the two-conformer mixture example of Section 2.3, the remark on residue-specific retention in Theorem 4B, and the constructions in Open Question 7.2.
- The forward model itself is the paper's assumption; Lean proves what follows from it.

## How this release was checked

These checks ran on the files of this release, built from an empty project with Lean 4.35.0 and the pinned versions of its dependencies:

- `bash scripts/check.sh` exits with the three lines shown in [README.md](README.md).
- For each of the 42 theorems, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` (see also `PrintAxioms.lean`).
- Lean's kernel replay re-checked every declaration of the library.
- The exported declarations were checked again by seven independent runs: Lean's kernel in default and paranoid mode, Lean4Lean, con-leche, con-ron, and NanoDa (the bundled version and version 0.4.32).
- `lake comparator`, in standard mode, in `--paranoid` mode, and in standard mode with NanoDa 0.4.32, ended with `Your solution is okay!` each time.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
