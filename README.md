# Stable Particles and Scattering States Proven in the 3D Ising Scaling Limit: Lean proofs

Dave Goel

The three-dimensional Ising model has continuum limits near its critical point. This repository contains Lean 4 proofs for the paper *Stable Particles and Scattering States Proven in the 3D Ising Scaling Limit* ([doi:10.5281/zenodo.25438635](https://doi.org/10.5281/zenodo.25438635)). They show that these limits are quantum field theories with stable particles, and that the particles have incoming and outgoing scattering states.

## The compared theorem

`lake comparator` checks one theorem, `stable_particles_and_scattering_from_cited_results`. It covers both regimes of the paper: the critical temperature approached from above, and the critical temperature with a magnetic field. It says:

1. **The limit (Theorem 2.1).** For each sequence of parameters in a regime, the rescaled fields of the infinite-volume Ising models converge in law, and with all moments, to one field. This field is not Gaussian.
2. **The quantum theory (Theorem 1.1(a)).** The field gives a local relativistic quantum theory with a unique vacuum and a mass gap `m > 0`. The theory is not Gaussian.
3. **The particles (Theorem 1.1(b), Proposition 5.3).** Every interval `[m, b]` with `b < 2m` contains only finitely many masses. Each of them is isolated and has finite multiplicity.
4. **The covariance (Theorem 1.1(c)).** At distance `r ≥ 1` it is `Z e^(-m r) / (4 π r)` with `Z > 0`, up to an error with a faster exponential decay.
5. **Scattering (Theorem 1.1(d), Proposition 5.4).** The particles with masses in `[m, 2m)` have incoming and outgoing scattering states. Products of wave packets converge to them under the conditions of clause (G7.4), which the reading guide in the folder `lean` lists one by one. They restrict the fields, the selected masses, the closed momentum boxes, the spectrum in these boxes, one common band of invariant masses below `2m`, and the velocities. The closed span of the incoming states is a copy of the symmetric Fock space of the particles with masses in `[m, 2m)`, and so is that of the outgoing states. The theorem does not say whether the two copies are equal.
6. **Two particles (Theorem 1.1(e)).** The two-particle continuum is `[2m, ∞)`.
7. **Far events (Theorem 3.1).** For each fixed scaled radius `b > 0` and each rate `0 < ν < m`, near the limit an event of the Ising model in a cube of radius `b` and an event at scaled distance at least `d` from its centre, both of positive probability, are independent up to a factor `exp(±C exp(-ν d))` for all sufficiently large `d`.

## What is assumed

The theorem is conditional. Its hypotheses are cited results (not formalized in Lean): correlation inequalities (Ding, Song and Sun; Aizenman, Duminil-Copin and Sidoravicius; Griffiths), the critical limit (Huang), three earlier papers of the same author on the scaling limits, the reconstruction theorem (Fröhlich 1974, with Osterwalder and Schrader 1973, §§2, 4.1, and 4.3), the joint spectral theorem, Kolmogorov's extension theorem with Lévy's continuity theorem (for the thermal regime), and Lévy's continuity theorem for random distributions (Biermé, Durieu and Wang). From the Osterwalder–Schrader completion of Schwartz ordered tests and Schwartz continuity of `P_ord` in Input 1, Lean proves both the §5.1 density of compactly supported joint tests in the open ordered cone and density for products of separate tests; zero of the paper's own proof steps are assumed. The statement file writes the hypotheses out as eleven definitions with names. No axioms are added. The numbers and functions in the hypotheses are arbitrary, with the stated properties. That the physical ones have these properties is what the cited results say.

## What is left out of the compared theorem

Theorem 4.1 and Lemmas 4.2, 4.3, 4.4 and 5.2 are not in it. The library in this repository proves all ten numbered results of the paper in the theorem `main_results_all_10_from_cited_inputs_Froehlich_and_SNAG`. It has the same hypotheses, only that in the compared one (4) also asks for finite fourth moments. The library theorem does not need that. The paper is at [github.com/david44hello/paper_3d-ising-stable-particles-scattering](https://github.com/david44hello/paper_3d-ising-stable-particles-scattering).

## Files

- [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean): the compared theorem with all its definitions in one file. Its eleven hypotheses and its conclusion are definitions with names, so the theorem itself has only a few lines. The file imports only Mathlib and leaves the proof open.
- [lean/RegistrySolution.lean](lean/RegistrySolution.lean) and [lean/comparator.json](lean/comparator.json): the proof from the library, and the configuration of `lake comparator`. It permits only Lean's three standard axioms.
- [lean/IsingStableParticles/](lean/IsingStableParticles/): the library with 208 theorems.
- [lean/formalization.yaml](lean/formalization.yaml): the description for the registry.
- [lean/README.md](lean/README.md): how to check the proofs. Lean and Mathlib have version `v4.35.0`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
