# Cryptographic Timestamp Proof — paper_hdx-ms-back-exchange-cone (v2_supplements)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_hdx-ms-back-exchange-cone (v2_supplements)`
- **Proof Package Generated:** `2026-12-20 17:41:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b19674e19120ed0ed0df208ba73ff024e52ebe1e98a679901328c0a02801aa7c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 17:41:15 UTC** (signed by DigiCert, serial `0xAA00CE17AED52518F7011C20FC2E921A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #980959 at 2026-12-20 17:44:32 UTC** (block hash `00000000000000000001cf61ef7b2c03ef8ab5c1ce13712a3af6139b7ef2a23f`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `paper_S042_v1_companion_archive.zip` | 3,326,984 | `c18d8f32767d207994c14b6a16b2afe2776bdcb9d32ca3f2ec3587ff31481505` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b19674e19120ed0ed0df208ba73ff024e52ebe1e98a679901328c0a02801aa7c`) at **`2026-12-20 17:41:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b19674e19120ed0ed0df208ba73ff024e52ebe1e98a679901328c0a02801aa7c`) — **Confirmed in Bitcoin block #980959 at `2026-12-20 17:44:32 UTC`** (block `00000000000000000001cf61ef7b2c03ef8ab5c1ce13712a3af6139b7ef2a23f`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25457066
- **GitHub:** https://github.com/david44hello/paper_hdx-ms-back-exchange-cone/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25457066`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Wayback Machine** (`https://github.com/david44hello/paper_hdx-ms-back-exchange-cone/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Software Heritage** (`https://github.com/david44hello/paper_hdx-ms-back-exchange-cone`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
