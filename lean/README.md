<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hdx-ms-back-exchange-cone/
<!-- LIVE-LINKS-END -->

# Lean proofs: exact reciprocal back-exchange linearization for overlapping-peptide HDX-MS

This folder proves in Lean 4, with Lean's mathematical library, the mathematical results of the paper: Lemma 2.1 (the curvature constant, its value, and the continuous-measure outer discretization bound (1b)); Theorems 1A, 1B and 1C (the exact linear and second-order cone characterizations, the outer polytope, the non-convexity of the global objective and the perspective sandwich (6)); the Farkas dual certificates of Theorem 1 and Theorem 2, with Farkas' lemma itself; Corollary 1D; Theorem 2 (the local-shielding null and its outer polytope); Theorem 3 (the variance ceilings (8) and (9)); Theorems 4A, 4B and 4C; Theorem 5; selected worked examples of Section 2; and the bound of 2B − 1 isolated positions in Open Question 7.2. Every theorem uses only Lean's three standard axioms. The computations on data in Sections 3 to 6 are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 42 distinct declarations across 42 mapped rows (8 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
