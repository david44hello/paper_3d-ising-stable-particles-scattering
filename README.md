# Stable Particles and Scattering States Proven in the 3D Ising Scaling Limit

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/RKYVV.BPDZD  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25586882  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25438635

## Abstract

We prove that massive scaling limits of the three-dimensional Ising model contain stable particles. We treat a magnet near its Curie point: just above the critical temperature, with or without a weak magnetic field, or exactly at it in a weak nonzero field. Each limit is a relativistic quantum field theory in two space dimensions with a smallest positive mass. In two special cases the limit was known to exist and to have such a mass, but it was open whether an isolated particle or a continuum begins there. We show that all masses below twice the smallest positive mass are isolated, each with finitely many kinds of particles. This holds in the whole Hilbert space, not only for the states that the spin field creates. The spin field creates a lightest particle, which gives the exact leading decay of the limiting spin correlations. We also construct the incoming and outgoing scattering states of all these particles. The proof counts states of low energy and needs no small parameter.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-ising-stable-particles-scattering/tree/main/lean (checked with lake comparator and nanoda on the combined main theorem stable_particles_and_scattering_from_cited_results). All 10 numbered results (Theorems 1.1, 2.1, 3.1, and 4.1, Lemmas 4.2–4.4 and 5.2, and Propositions 5.3–5.4; all ten in main_results_all_10_from_cited_inputs_Froehlich_and_SNAG, with Lemma 4.2 for one centered box placement and the others following by translation; 208 library statements in total, 47 of them (14 older versions and 33 intermediate steps) under further assumptions of their own, while the compared theorem states Theorem 1.1(a)–(e), Theorems 2.1 and 3.1, and Propositions 5.3 and 5.4) are proved without custom Lean axioms, and without assuming any of this paper's own proof steps (the §5.1 density of compactly supported joint tests in the open ordered cone is proved in Lean from Schwartz ordered-test density and continuity, followed by density of products of separate tests). The main theorem is conditional on cited results passed as theorem inputs (not formalized in Lean, and not custom Lean axioms): external results (Ding–Song–Sun [10], Aizenman–Duminil-Copin–Sidoravicius [1], Huang [24], Griffiths inequalities and positive association, Kolmogorov extension with Lévy continuity, Fröhlich [13] (1974, Theorem 2.6 and its Remark with Osterwalder–Schrader I [29, §§2, 4.1, 4.3], used in dimension 3 and with standard consequences), the joint spectral theorem (Bekka–de la Harpe [2, Theorem 2.C.2(1)]), and Biermé–Durieu–Wang [3, Theorem 2.3]) and three earlier papers of the author [16, 17, 19]. Physical lattice constants and critical and thermal correlation functions enter as abstract inputs satisfying these cited properties rather than being defined as lattice sums in Lean. The Discussion (including the unnumbered finite-torus simplicity sketch and conjectures) is not formalized. Covariance in Theorem 1.1(a) and (d) and in Proposition 5.4 is stated for translations and the two coordinate boosts, which generate the connected Poincaré group. Limits, and bounds for large R, are stated along every admissible sequence of parameters. The file lean/CLAIM_MAP.tsv lists the 208 mapped library statements and the compared theorem, with scope summaries. Names and numbers in square brackets are those of the paper's reference list. Earlier Palomar entry (before the §5.1 Input 1 change): https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000037&version=1

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-ising-stable-particles-scattering/

## Contents

- `paper/3d_ising_stable_particles_scattering_v3.pdf`: the paper (v3, 32 pages).
- `paper/3d_ising_stable_particles_scattering_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-stable-particles-scattering/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 04:39:44 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980879** (`2026-12-20 05:03:07 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-stable-particles-scattering/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-stable-particles-scattering/blob/main/timestamps/v2/SHA256SUMS.txt) (29 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:08:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-stable-particles-scattering/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-stable-particles-scattering/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:30:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981399** (`2026-12-24 05:59:36 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
