# Stable Particles and Scattering States Proven in the 3D Ising Scaling Limit

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 20, 2026 UTC; mathematics unchanged since `v1`; Lean 4 formalization added)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25448745](https://doi.org/10.5281/zenodo.25448745) · [Zenodo (`v1`): 10.5281/zenodo.25438636](https://doi.org/10.5281/zenodo.25438636) · [Latest version (Zenodo): 10.5281/zenodo.25438635](https://doi.org/10.5281/zenodo.25438635)  
**GitHub release tags:** [`v2`](https://github.com/david44hello/paper_3d-ising-stable-particles-scattering/tree/v2) · [`v1`](https://github.com/david44hello/paper_3d-ising-stable-particles-scattering/tree/v1) · **Lean 4 formalization:** [lean/](lean/) ([guide](lean/WHAT_TO_READ.md)) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_3d-ising-stable-particles-scattering/tree/main/timestamps)

[Read the v2 paper](paper/3d_ising_stable_particles_scattering_v2.pdf) · [v2 LaTeX source](paper/3d_ising_stable_particles_scattering_v2.tex)

## Abstract

We prove that the massive scaling limits of the nearest-neighbor Ising model on the cubic lattice contain stable particles. We treat the approach to the Curie temperature from above at every fixed magnetic field in susceptibility and correlation-length units, and the critical temperature at nonzero scaled field. Starting from the zero-field thermal and critical-temperature magnetic limits, we construct the joint scaling field and its local relativistic quantum theory in two space dimensions and one time dimension. Below twice the mass gap, the full nonvacuum spectrum consists of isolated mass shells of finite multiplicity. The spin field creates a lightest particle with positive residue. We construct incoming and outgoing Haag–Ruelle isometries and show that the two-particle continuum starts at twice the gap. The proof bounds the number of low-energy states on spatial tori and tests that bound by spatial translates of local observables. To the extent permitted by Mathlib, these results are verified in Lean.

## What is in this repository

- `paper/3d_ising_stable_particles_scattering_v2.pdf` — Version v2 preprint (17 pages, US Letter)
- `paper/3d_ising_stable_particles_scattering_v2.tex` — Standalone LaTeX source (`amsart`) for version v2
- `lean/` — Lean 4.35.0 formalizations (zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`) of 14 conditional deductions covering all ten numbered results of the paper across both scaling regimes, together with 22 unconditional proofs of the analytic, probabilistic, combinatorial, spectral, and relativistic kinematic core from Mathlib alone, using explicit interfaces for external lattice-field, Osterwalder–Schrader, Källén–Lehmann/ordered-spectral-decay, and Haag–Ruelle inputs ([guide](lean/WHAT_TO_READ.md), [claim map](lean/CLAIM_MAP.tsv))
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)
- `LICENSE` — Apache License 2.0 (applies to `lean/` and `comparator/`)
- `NOTICE` — Rights notice

## Rights

- `paper/3d_ising_stable_particles_scattering_v2.pdf` and `paper/3d_ising_stable_particles_scattering_v2.tex`: All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 04:39:44 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980879** (`2026-12-20 05:03:07 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (29 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:08:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
