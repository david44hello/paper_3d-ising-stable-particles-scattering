# Audit Notes

## Scope and Axiom Accounting

- `CLAIM_MAP.tsv` has 209 rows: the 208 declarations of the library, and in the last row the compared theorem `stable_particles_and_scattering_from_cited_results`. `RegistrySolution.lean` proves it from the library, and `RegistryChallenge.lean` states it with Mathlib alone. The last column says which theorem is compared.
- `FROZEN_STATEMENTS_SHA256SUMS` locks the files in `Defs/`, `Paper/StatementsPart1.lean`, `Paper/Statements.lean`, `RegistryChallenge.lean`, `RegistrySolution.lean` and `comparator.json`.
- The compared theorem has a short type: its parameters, eleven named hypotheses and a named conclusion. The definitions behind these names are in `Defs/Registry.lean`, and `RegistryChallenge.lean` repeats them word for word. The library theorem writes the same hypotheses out in full. `RegistrySolution.lean` builds only because Lean finds both forms equal when it unfolds the definitions.
- Hypotheses (1) to (8) speak of the Ising model at and near its critical point. Lean contains no example that satisfies all of them at once. That the Ising model satisfies them is what the cited papers say.
- The source scan allows an open proof only in `RegistryChallenge.lean`, exactly one for each theorem named in `comparator.json`.
- Every one of the 209 declarations in `CLAIM_MAP.tsv` depends exclusively on Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero computer-search premises.
- All ten numbered results are proved in Lean from cited results, in one theorem: `main_results_all_10_from_cited_inputs_Froehlich_and_SNAG`. For Theorem 2.1, the convergence in law on `S'(ℝ³)` uses the cited continuity theorem of Biermé, Durieu and Wang (`arXiv:1706.09326v1`, Theorem 2.3). That the lattice fields are Borel random distributions is proved in Lean. Three of the cited sources (`[Therm]`, `[Hot]`, `[Mag]`) are earlier papers of the same author. The reconstruction of the quantum theory is cited from J. Fröhlich (1974), Theorem 2.6 with its Remark (printed for `d = 2`, used for `d = 3` by p. 273; every clause used is printed there or is one textbook step from what is printed there, and `WHAT_TO_READ.md` lists the steps), together with the joint spectral theorem (SNAG). The reconstructed Hilbert space `H` is identified with the reflection space `H_OS` via a surjective `ℝ`-linear isometry `j : H →L[ℝ] H_OS` intertwining multiplication by `i`, the vacuum, the semigroup `R_t → S_semi`, spatial translations `U (a, 0)`, and centered linear smears (`Function.Surjective j` in `G1`), so all ten numbered results — including Lemma 5.2 and Propositions 5.3–5.4 on `H_OS` — hold, with the wording notes on Theorem 1.1(e), Lemma 5.2 and Lemma 4.2 in [WHAT_TO_READ.md](WHAT_TO_READ.md). In three places the Lean proof takes a different self-contained route from the paper.
- The 208 declarations of the library split into:
  - **158 standalone proofs with mathematical premises (`PROVED`)** established directly from Mathlib without any paper-specific interface structure (including the standalone Sections 2, 3, 4, and 5 components supporting the full closures of all ten numbered results).
  - **36 conditional / mixed bridges & full-section closures (`PROVED GIVEN ...` / `PROVED FROM CITED INPUTS`)** — highlighted by:
    - **`main_results_all_10_from_cited_inputs_Froehlich_and_SNAG`**, proving all ten numbered results jointly on one shared 3D Ising free-cube scaling limit `μ_k`, limiting random field `(P, X_bar)` and Borel law `ν` on `S'(ℝ³)`, reflection Hilbert space `(H_OS, ι, S_semi, m)`, and reconstructed Wightman theory `(H, Φ, U, B₁, B₂, R_t, p_ord, S_fn, V_fn, E, μ_spec, j, σ, W_in, W_out)` directly from cited inputs alone;
    - **`thm21_thm31_thm41_lem42_43_44_from_cited_inputs`**, proving Theorems 2.1 (all Schwartz tests as an a.s.-linear field), 3.1, 4.1, and Lemmas 4.2–4.4 jointly for one shared `(μ, P, X_bar, H_OS, S_semi, m)` directly from cited inputs alone;
    - **`sec2_group1_closed_theorem21_from_cited_inputs`**, closing Section 2 (Theorem 2.1 on compactly supported smooth tests plus bulk law and scaling bounds) in both thermal and magnetic regimes from cited inputs;
    - **`sec3_group2_closed_theorem31_from_J1_to_J7`**, closing Section 3 (Theorem 3.1 for all `b > 0` and `0 < ν < m`);
    - **`sec4_groups3_and_4_closed_from_gibbs_huang_and_thm31`**, closing Section 4 (`Theorem 4.1` and `Lemmas 4.2–4.4` on constructed concrete Perron–Frobenius spectra).
  - **14 older conditional paper counterparts (`PROVED GIVEN ...`)** covering every numbered theorem, proposition, and lemma across both the reviewed manuscript and the public `v2` edition (`Theorem 1.1(a)–(e)`, `Theorem 2.1` per supplied `BulkScalingSystem` and admissible sequence, `Theorem 3.1`, `Theorem 4.1`, `Lemma 4.2`, `Lemma 4.3`, `Lemma 4.4`, `Lemma 5.2` / rev. `5.1`, `Proposition 5.3` / rev. `5.2`, `Proposition 5.4` / rev. `5.3`).

## Edition Numbering Crosswalk

The public editions insert `Remark 5.1` (direct bound on joint Schwartz tests) before the flat-packet lemma, shifting Section 5 environment numbers by one relative to the reviewed manuscript while leaving all mathematical statements identical (and renaming the Section 4 spatial periods `u, v` to `w₁, w₂` in Lemma 4.3 to avoid clash with the scaled magnetic field `u`):

| Reviewed manuscript | Public `v2` edition | Lean declaration |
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

- **Theorem 3.1 (`exterior_boundary_comparison`):** Derives the `P(s)` recursion from coupled `U, V, J` (`sec3_coupled_UV_to_P`), derives ferromagnetic `OddsMonotone` on limiting joint tables from finite ferromagnetic Ising models (`finite_ising_fkg_and_odds_monotone`), converts relative two-shell bounds via Bayes (`sec3_bayes_pin_to_log_odds`, enlarging `d₀` so error `≤ 1/2`), and extends to infinite exteriors via Halmos's monotone class theorem (`monotone_class_theorem`).
- **Lemmas 4.3–4.4 and Theorem 4.1 (`cylinder_trace_bound`, `cylinder_sharp_gap`, `torus_state_count`):** All three act on the exact same concrete 3D Ising torus transfer spectrum (`IsConcreteTorusSpectrum` of dimension `2^{w₁ R_k w₂ R_k}`), with symmetry, positive definiteness, Perron–Frobenius, Eq. `(4.1)`, and exact 3D permutation symmetry proved in `Proofs/TorusTransfer.lean`. `Lemma 4.3` sums unweighted diagonal matrix-power entries `∑_s (P^{R_k l_w}) s s = traceAt l_w`; `Lemma 4.4` constructs a nonzero real increasing first-excited eigenfunction `ψ` of `P` via finite-cylinder Holley monotonicity and applies Bayes summation to `cylinder_patch_revelation_bayes`; `Theorem 4.1` uses the binomial filter `Q(x)` with `D = ⌊√w⌋`, dyadic shift `b(w) = w^{-1/16}`, and tail bound `ε(w) = w^{-1/4}` to prove `N_{R_k, w}(y) ≤ C_y w²` for every `0 < y < 2m` and sufficiently large `k` and dyadic widths `w`.
- **Proposition 5.3 (`all_shells_below_threshold`):** Proves the low-energy rank lower bound by calling the third clause of `sec5_trace_norm_rank_contradiction_from_5_2` via the singular-value trace-norm Eq. `(5.2)` bound (`sec5_trace_norm_comparison_5_2`) and the orthogonal projection `Q` onto `(ker B)ᗮ` (`sec5_low_mode_trace_norm_rank_bound`) from `cylinder_sampling_approx`, without assuming a lower bound for the sampling rank or `m ∈ massSpec` (the standalone `sec5_sampling_rank_q_projection` theorem also remains in the library).
- **Theorem 1.1(c) (`main_spin_covariance_asymptotic`):** Derives the missing-atom faster-decay contradiction directly from the joint energy–mass spectral measure (`sec5_no_atom_faster_decay`), pins the residue to `Z = σ({m}) > 0`, and derives the `r ≥ 1` remainder by factoring out `e^{-(m + 2ε)(r - 1)} / r`.
- **Proposition 5.4 / Theorem 1.1(d)–(e):** Derives Cook Cauchy limits from explicit pointwise `C / (1 + t²)` Cook-derivative inputs (`sec5_cook_cauchy_and_boost_deriv`; the general continuous-derivative `L¹` criterion is separate in `sec5_general_L1_cook_and_boost_intertwine`), derives boost intertwining from the assumed uniform-in-`s` boost-interpolation path via a separate mean-value argument (with the composed boost-phase derivative proved standalone in `sec5_cook_cauchy_and_boost_deriv`), extends via `ContinuousLinearMap.extend` to linear isometries `FockSpace →ₗᵢ[ℂ] PhysSpace`, and proves atomlessness of the two-particle invariant-mass spectral measure directly from 4D momentum absolute continuity via slice-Jacobian + Fubini (`sec5_two_particle_mass_pushforward_ac`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
