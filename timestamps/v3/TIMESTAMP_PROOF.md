# Cryptographic Timestamp Proof — paper_3d-ising-stable-particles-scattering (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-ising-stable-particles-scattering (v3)`
- **Proof Package Generated:** `2026-12-24 05:30:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5c26a24bd4458b0c0a555825f2b271138338ba21eb9986ee6b53979a007fb71b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 05:30:17 UTC** (signed by DigiCert, serial `0xDC3328D6EBA7381142DEBFBE3168367A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 05:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_ising_stable_particles_scattering_v3.pdf` | 682,154 | `39d3cd87526db07b1160d0afe6a47cf7e57d37be44f0d3a0252cd70ee987ca29` |
| `3d_ising_stable_particles_scattering_v3.tex` | 136,622 | `9ff88acb99266ab8a6ddf1a1d0fa83110b44ef0a9c5deac02c4947995b938a3e` |
| `3d_ising_stable_particles_scattering_v3_source.zip` | 47,527 | `f4028a0e56f65e3f0037b26a8ef8022755a2866f2c41d2319e6ea88119aa22dd` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5c26a24bd4458b0c0a555825f2b271138338ba21eb9986ee6b53979a007fb71b`) at **`2026-12-24 05:30:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_ising_stable_particles_scattering_v3.pdf.tsr` certifies `3d_ising_stable_particles_scattering_v3.pdf` (SHA-256 `39d3cd87526db07b1160d0afe6a47cf7e57d37be44f0d3a0252cd70ee987ca29`) at **`2026-12-24 05:30:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5c26a24bd4458b0c0a555825f2b271138338ba21eb9986ee6b53979a007fb71b`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_ising_stable_particles_scattering_v3.pdf.ots` certifies `3d_ising_stable_particles_scattering_v3.pdf` (SHA-256 `39d3cd87526db07b1160d0afe6a47cf7e57d37be44f0d3a0252cd70ee987ca29`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25586882
- **GitHub:** https://github.com/david44hello/paper_3d-ising-stable-particles-scattering/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25586882`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-ising-stable-particles-scattering/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-ising-stable-particles-scattering`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_ising_stable_particles_scattering_v3.pdf` and `3d_ising_stable_particles_scattering_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
