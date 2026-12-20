# Kernel axiom audit

Lean reported dependencies for 36 distinct declarations in 36 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `IsingStableParticles.all_shells_below_threshold` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.binom_filter_basic_bounds` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.binom_filter_hoeffding_tails` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.bulk_scaling_limit` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.cutoff_diagonal_limit` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.cylinder_bulk_comparison` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.cylinder_sharp_gap` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.cylinder_trace_bound` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.doubling_log_trace_identity` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.dyadic_count_iteration` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.exterior_boundary_comparison` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.flat_packets_orthonormal_translates` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.haag_ruelle_scattering` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.linear_growth_factorial_bound` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.lipschitz_cov_majorant_bound` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.lorentz_interp_spacelike` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.main_isolated_mass_shells` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.main_scattering_isometries` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.main_spin_covariance_asymptotic` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.main_two_particle_continuum` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.main_wightman_theory` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.minkowski_reverse_cauchy_schwarz` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.monotone_class_theorem` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.odds_mono_event_log_ratio` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.quadruple_nonvacuum_count` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.quartic_trace_diff_bound` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.reflection_cs_contraction` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.sampling_rank_contradiction` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.spatial_fourier_orthonormal_square` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.torus_state_count` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.transfer_trace_power_tail` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.two_particle_mass_support` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.two_scale_decay_iteration` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.two_shell_iter_decay` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.wightman_null_left_ideal` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingStableParticles.yukawa_radial_laplace_integral` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
