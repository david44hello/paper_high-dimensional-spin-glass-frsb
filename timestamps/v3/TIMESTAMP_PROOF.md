# Cryptographic Timestamp Proof — paper_high-dimensional-spin-glass-frsb (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_high-dimensional-spin-glass-frsb (v3)`
- **Proof Package Generated:** `2026-12-22 20:49:50 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2cc67e4ab99c86e43097c6b9243f8d0888ea186cd995dcbf233ca0e5157b2366`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 20:49:49 UTC** (signed by DigiCert, serial `0x9E99462058169DF260AE5DC01A8F0870`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `high_dimensional_spin_glass_frsb_v3.pdf` | 836,969 | `4c8f50b5b0b8edf0fd89155ba3645e3c1b2a4de33870d501de00d334a6444be7` |
| `high_dimensional_spin_glass_frsb_v3.tex` | 175,896 | `089cabd517103850b9115a8a8650f89cf0de0e19252a475a069d24de05224bcb` |
| `high_dimensional_spin_glass_frsb_v3_source.zip` | 165,533 | `405ac8003344a91d5d877a5ce2a463e76db46e487bec9fd1584d25e3eea61b83` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2cc67e4ab99c86e43097c6b9243f8d0888ea186cd995dcbf233ca0e5157b2366`) at **`2026-12-22 20:49:49 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `high_dimensional_spin_glass_frsb_v3.pdf.tsr` certifies `high_dimensional_spin_glass_frsb_v3.pdf` (SHA-256 `4c8f50b5b0b8edf0fd89155ba3645e3c1b2a4de33870d501de00d334a6444be7`) at **`2026-12-22 20:49:49 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2cc67e4ab99c86e43097c6b9243f8d0888ea186cd995dcbf233ca0e5157b2366`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `high_dimensional_spin_glass_frsb_v3.pdf.ots` certifies `high_dimensional_spin_glass_frsb_v3.pdf` (SHA-256 `4c8f50b5b0b8edf0fd89155ba3645e3c1b2a4de33870d501de00d334a6444be7`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25542422
- **GitHub:** https://github.com/david44hello/paper_high-dimensional-spin-glass-frsb/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25542422`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_high-dimensional-spin-glass-frsb/tree/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_high-dimensional-spin-glass-frsb`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_high-dimensional-spin-glass-frsb (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `high_dimensional_spin_glass_frsb_v3.pdf` and `high_dimensional_spin_glass_frsb_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
