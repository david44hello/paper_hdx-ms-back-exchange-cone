# Exact Math Rules Out Binding-Site-Only Explanations of Protein Changes

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v3
**Permanent record:** https://mathpreprints.org/LOJNO.DVTTI
**Zenodo DOI (v3):** https://doi.org/10.5281/zenodo.25532013
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25328796
**Hexagon preprint:** https://hexagonmath.org/2612.05138
**Timestamp proofs:** https://github.com/david44hello/paper_hdx-ms-back-exchange-cone/tree/main/timestamps

[Read the v3 paper](paper/hdx_ms_back_exchange_cone_v3.pdf) · [v3 LaTeX source](paper/hdx_ms_back_exchange_cone_v3.tex)

## Abstract

Hydrogen–deuterium exchange mass spectrometry (HDX-MS) measures how quickly the backbone amides of a protein take up deuterium, but three obstacles block worst-case inference from it: each measured peptide loses a fraction of its label during analysis (back-exchange) that is unknown unless a fully deuterated control is run, overlapping peptides blur individual residues together, and correlated exchange is usually detected by fitting assumed peak shapes. We show that the reciprocal substitution β_p = 1/(f_D2O (1 − b_p)) turns the bilinear uptake model with unknown back-exchange b_p into exact linear and second-order-cone feasibility problems on a finite protection-factor grid, and we give an explicit discretization slack, with curvature constant C_2 = (2 + √5) e^(−(3 + √5)/2) ≈ 0.309, under which infeasibility of one finite linear program rules out every distribution of protection factors on [P_min, ∞] under the exponential-mixture forward model. The resulting Farkas certificates can show, under stated assumptions on shared intrinsic rates, recovery bounds and residual scale, that two protein states cannot be reconciled by changes confined to a binding-site shell, with no fully deuterated control and no regularization. On six public HDX-MS datasets, rational-arithmetic-checked certificates show strong incompatibility with a local binding-site null in SecA ± ADP (standardized score 19.59 beyond 15 Å, and 10.06 with fully independent recoveries), whereas CD160 ± HVEM fits that null at a standardized level of 1.30 beyond 8 Å under peptide-level back-exchange; blind recovery intervals contain 693 of 704 peptide values from six withheld fully deuterated controls; and a static contact-based protection surrogate shows large discrepancies on all nine public structures tested. We also prove that, under an additive-background envelope model, mutually independent retained-deuterium indicators keep the excess isotopic-envelope variance at most D̄_p(1 − D̄_p/N_p) for arbitrary heterogeneous exchange and fixed residue-specific back-exchange, a fit-free necessary condition for independent exchange; we give a sufficient peptide-incidence condition under which two residues are exactly indistinguishable, and prove that adding peptides or timepoints can never widen worst-case residue bounds while the enlarged problem stays feasible.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hdx-ms-back-exchange-cone/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 42 checked statements (including Lemma 2.1, Theorems 1–5, and Corollary 1D with Farkas' lemma via Fourier–Motzkin) are proved unconditionally using only Lean's three standard axioms. The empirical HDX-MS dataset analyses and numerical computations in Sections 3–6 are not formalized in Lean.

## License

- **Manuscript, LaTeX source, and companion archive:** All rights reserved.
- **Lean 4 formalization (`lean/` on tag `v2`):** Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (33 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:37:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v2_supplements`** — [`timestamps/v2_supplements/TIMESTAMP_PROOF.md`](timestamps/v2_supplements/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2_supplements/SHA256SUMS.txt`](timestamps/v2_supplements/SHA256SUMS.txt) (1 file: source archive) | RFC 3161 (DigiCert): `2026-12-20 17:41:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:39:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
