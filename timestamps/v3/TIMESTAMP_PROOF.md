# Cryptographic Timestamp Proof — paper_hdx-ms-back-exchange-cone (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_hdx-ms-back-exchange-cone (v3)`
- **Proof Package Generated:** `2026-12-22 15:39:34 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5a81f400773e06754741798460cd416a8b39b6fdd733f6b474218b62a73097a1`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 15:39:28 UTC** (signed by DigiCert, serial `0xCDC39CD8ACD634AFB2238F0347F788C0`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 15:39 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `hdx_ms_back_exchange_cone_v3.pdf` | 1,147,188 | `c6afd32bde9824cf09092f0972d7e3ed3c5da9bb91d2c1d11c3d613850797b7b` |
| `hdx_ms_back_exchange_cone_v3.tex` | 134,031 | `63cb23f63842b2f243244c7b7ed769384e3d28431e1c8391b6d0f150694e6aa9` |
| `hdx_ms_back_exchange_cone_v3_source.zip` | 184,297 | `46b95394e8dba64e96312977fa605ebf4fef12154acaf3373e966dbd3d856b83` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5a81f400773e06754741798460cd416a8b39b6fdd733f6b474218b62a73097a1`) at **`2026-12-22 15:39:28 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `hdx_ms_back_exchange_cone_v3.pdf.tsr` certifies `hdx_ms_back_exchange_cone_v3.pdf` (SHA-256 `c6afd32bde9824cf09092f0972d7e3ed3c5da9bb91d2c1d11c3d613850797b7b`) at **`2026-12-22 15:39:28 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5a81f400773e06754741798460cd416a8b39b6fdd733f6b474218b62a73097a1`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `hdx_ms_back_exchange_cone_v3.pdf.ots` certifies `hdx_ms_back_exchange_cone_v3.pdf` (SHA-256 `c6afd32bde9824cf09092f0972d7e3ed3c5da9bb91d2c1d11c3d613850797b7b`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25532013
- **GitHub:** https://github.com/david44hello/paper_hdx-ms-back-exchange-cone/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25532013`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_hdx-ms-back-exchange-cone/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_hdx-ms-back-exchange-cone`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_hdx-ms-back-exchange-cone (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `hdx_ms_back_exchange_cone_v3.pdf` and `hdx_ms_back_exchange_cone_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
