# Audit Notes

## Scope and Axiom Accounting

- Every one of the 36 mapped declarations in `CLAIM_MAP.tsv` depends exclusively on Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero computer-search premises.
- The 36 declarations split into:
  - **22 unconditional core proofs (`PROVED`)** established directly from Mathlib without any paper-specific interface structure (`Proofs/BulkExteriorCore.lean`, `Proofs/TorusCountingCore.lean`, `Proofs/SpectralScatteringCore.lean`).
  - **14 conditional paper deductions (`PROVED GIVEN ...`)** covering every numbered theorem, proposition, and lemma across both the reviewed manuscript and the public `v1` edition (`Theorem 1.1(a)–(e)`, `Theorem 2.1`, `Theorem 3.1`, `Theorem 4.1`, `Lemma 4.2`, `Lemma 4.3`, `Lemma 4.4`, `Lemma 5.1`, `Proposition 5.2`, `Proposition 5.3`).

## Edition Numbering Crosswalk

The public `v1` edition inserts an explanatory remark (`Remark 5.1`, direct bound on joint Schwartz tests) before the flat-packet lemma, shifting Section 5 environment numbers by one relative to the reviewed manuscript while leaving all mathematical statements identical (and renaming the Section 4 spatial periods `u, v` to `w₁, w₂` in Lemma 4.3 to avoid clash with the scaled magnetic field `u`):

| Reviewed manuscript | Public `v1` edition | Lean declaration |
| --- | --- | --- |
| Theorem 1.1 (parts a–e) | Theorem 1.1 | `main_wightman_theory`, `main_isolated_mass_shells`, `main_spin_covariance_asymptotic`, `main_scattering_isometries`, `main_two_particle_continuum` |
| Theorem 2.1 | Theorem 2.1 | `bulk_scaling_limit` |
| Theorem 3.1 | Theorem 3.1 | `exterior_boundary_comparison` |
| Theorem 4.1 | Theorem 4.1 | `torus_state_count` |
| Lemma 4.2 | Lemma 4.2 | `cylinder_bulk_comparison` |
| Lemma 4.3 | Lemma 4.3 | `cylinder_trace_bound` |
| Lemma 4.4 | Lemma 4.4 | `cylinder_sharp_gap` |
| Lemma 5.1 | Lemma 5.2 | `flat_packets_orthonormal_translates` |
| Proposition 5.2 | Proposition 5.3 | `all_shells_below_threshold` |
| Proposition 5.3 | Proposition 5.4 | `haag_ruelle_scattering` |

## Formalization Notes

- **Theorem 4.1 (`torus_state_count`):** The Lean proof uses the exact same binomial filter `Q(x) = ∑_{j = j₀}^D C(D, j) x^j (1 - x)^{D - j}` with `D = ⌊√w⌋` and Hoeffding tail bounds as Section 4.4, choosing the summable dyadic shift `b(w) = w^{-1/16}` and tail bound `ε(w) = w^{-1/4}` (rather than `D^{-1/8}` and `C e^{-c D^{3/4}}`). On dyadic widths `w = 2^j`, both sequences are exact geometric series, yielding the exact printed bound `N_{R, w}(y) ≤ C_y w²`.
- **Theorem 3.1 (`exterior_boundary_comparison`):** Infinite exteriors are deduced from finite-cylinder realizations via an unconditional Lean proof of Halmos's monotone class theorem (`monotone_class_theorem`), preserving strict positivity `P_R(A ∩ D) > 0` and the uniform two-sided multiplicative bound.
- **Theorem 1.1(c) (`main_spin_covariance_asymptotic`):** The residue is explicitly pinned to the isolated spectral atom `Z = σ({m}) > 0`, and the `r ≥ 1` exponential remainder is derived from a single `r = 1` Yukawa integrability hypothesis by factoring out `e^{-(m + 2ε)(r - 1)} / r`.
- **Proposition 5.3 / Theorem 1.1(d)–(e):** Incoming (`t → -∞`) and outgoing (`t → +∞`) linear isometries `FockSpace →ₗᵢ[ℂ] PhysSpace` are constructed from Cauchy Cook limits on the dense packet subspace via `ContinuousLinearMap.extend` on the dense isometric embedding, natural-map agreement is extended by continuity to the full closed vacuum and one-particle sector `VacOneSpace`, and atomlessness of the two-particle spectral mass measure is derived from absolute continuity relative to Lebesgue measure (`≪ volume`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
