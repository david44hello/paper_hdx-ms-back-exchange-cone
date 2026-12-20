# Exact Math Rules Out Binding-Site-Only Explanations of Protein Changes

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 20, 2026 — Page-1 Lean verification summary update, mathematics and Lean source unchanged; first version December 17, 2026)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25457066](https://doi.org/10.5281/zenodo.25457066) · [Zenodo (latest version): 10.5281/zenodo.25328796](https://doi.org/10.5281/zenodo.25328796)

This repository contains the frozen manuscript ([`paper/hdx_ms_back_exchange_cone_v2.pdf`](paper/hdx_ms_back_exchange_cone_v2.pdf), `v2`), public LaTeX source with figures ([`paper/hdx_ms_back_exchange_cone_v2.tex`](paper/hdx_ms_back_exchange_cone_v2.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Exact Math Rules Out Binding-Site-Only Explanations of Protein Changes*.

## Summary

Hydrogen–deuterium exchange mass spectrometry (HDX-MS) measures how quickly backbone amides take up deuterium, yet unknown peptide-level back-exchange, overlapping peptides, and peak-shape assumptions block worst-case inference. Using the reciprocal substitution `β_p = 1/(f_D2O (1 − b_p))`, the bilinear uptake model with unknown back-exchange `b_p` becomes an exact linear and second-order-cone feasibility problem on a finite protection-factor grid, with an explicit time-independent discretization slack (`C₂ = (2 + √5) e^(−(3 + √5)/2) ≈ 0.309`) under which infeasibility of one finite linear program rules out every protection-factor distribution on `[P_min, ∞]` under the exponential-mixture forward model. The resulting Farkas certificates can show, under stated assumptions on shared intrinsic rates, recovery bounds, and residual scale, that two protein states cannot be reconciled by changes confined to a binding-site shell without a fully deuterated control or regularization. On six public HDX-MS datasets, rational-arithmetic-checked certificates show strong incompatibility with a local binding-site null in SecA ± ADP (standardized score `19.59` beyond `15` Å, `10.06` with fully independent recoveries) while CD160 ± HVEM fits that null at `1.30` beyond `8` Å under peptide-level back-exchange; blind recovery intervals contain `693` of `704` withheld fully deuterated peptide values; and a static contact-based protection surrogate shows large discrepancies on all nine public structures tested. Under an additive-background envelope model, mutually independent retained-deuterium indicators bound excess isotopic-envelope variance by `D̄_p(1 − D̄_p/N_p)`, a sufficient peptide-incidence condition identifies indistinguishable residues, and adding peptides or timepoints never widens worst-case residue bounds while feasible.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/hdx_ms_back_exchange_cone_v2.pdf` | Frozen `v2` manuscript PDF (26 pages, MD5 `5562365a21aa819a0f5fc009912c9867`) |
| `paper/hdx_ms_back_exchange_cone_v2.tex` | Public LaTeX source for `v2` (MD5 `6513864ef4d587db28d89cdfa9db831f`) |
| `paper/figs/` | Four publication figure PDFs (`fig1_crystal_shell_specificity_and_blind_fd.pdf`, `fig2_hostile_controls_and_ex1_power.pdf`, `fig3_bpti_roundtrip_and_bv_audit.pdf`, `fig4_evolutionary_codesign_ablation.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`42` mapped declarations across `15` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`1B` — `42` unconditional declarations across `42` mapped rows [`40` counted + `2` intermediate rows discharged by `farkas_lemma`] of `50` total rows, `0` custom axioms, `0` cited axioms; computations on data in Sections 3–6 remain in paper):** The main results (Lemma 2.1, Theorems 1–5, Corollary 1D, and Farkas' lemma itself) are verified in Lean 4 using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), checked with `lake comparator` using `nanoda 0.4.32`. The computations on data in Sections 3–6 lie outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (33 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:37:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v2_supplements`** — [`timestamps/v2_supplements/TIMESTAMP_PROOF.md`](timestamps/v2_supplements/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2_supplements/SHA256SUMS.txt`](timestamps/v2_supplements/SHA256SUMS.txt) (1 file: source archive) | RFC 3161 (DigiCert): `2026-12-20 17:41:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
