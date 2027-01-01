# Guide to the Lean 4 Formalization

This guide says which Lean statement stands for which result of the paper, which cited results are assumed, and where the Lean proof uses a different self-contained route.

All ten numbered results are proved in Lean in one theorem: `IsingStableParticles.main_results_all_10_from_cited_inputs_Froehlich_and_SNAG` (in `IsingStableParticles/Paper/Statements.lean`; the first 132 of the 208 statements are in `IsingStableParticles/Paper/StatementsPart1.lean`, which that file imports), conditional on cited results only (zero of this paper's own proof steps are assumed: Lean proves both the §5.1 density of compactly supported joint tests in the open ordered cone from Schwartz ordered tests and the density of products of separate tests). Every one of the 208 declarations in the library depends exclusively on Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

Read each comparison together with its hypotheses in `RegistryChallenge.lean`. The comments summarize the results and can omit individual assumptions. What is proved is the Lean statement below each comment.

## The Compared Theorem

A linearity identity for random variables holds almost surely for each fixed choice of tests and coefficients. The exceptional set can depend on that choice. This convention also applies to the shorter descriptions of linearity in the source comments.

`RegistryChallenge.lean` states one main theorem, `stable_particles_and_scattering_from_cited_results`, together with all its definitions. It imports only Mathlib. It also asks for two supporting proofs from the library. The period of each lattice row is nonzero, and one differs from zero modulo a period of at least three. The three open proofs are supplied by the solution and its imports. `RegistrySolution.lean` proves it from the library theorem `main_results_all_10_from_cited_inputs_Froehlich_and_SNAG`. Both theorems have the same hypotheses, only that in the compared one (4) also asks for finite fourth moments. The library theorem does not need that. It writes its hypotheses out in full. In the compared theorem each of them is a definition with a name, and so is the conclusion. Lean checks that the two forms agree, by unfolding these definitions. The comparison covers the same ten results with common witnesses. Part III gives the torus spectrum, trace and gap estimates and the cylinder and cube comparison. G4 gives the flat-packet construction under the stated alternatives.

How to read `RegistryChallenge.lean`, from the top:

1. The regimes, parameter sequences, finite Ising models and transfer spectra use declarations in `IsingStableParticles/Defs/`. Besides `CoreMath.lean` and `FiniteIsing.lean`, `Wave3Defs.lean` supplies `torusBoxModel` and `PaperInterfaces.lean` supplies `prod_neZero_of_pos` and `torusConfig_card_pos`.
2. The namespace `Registry`. Its definitions agree with `IsingStableParticles/Defs/Registry.lean` after reflow. First come the cubes, the test functions, the kinematics, and a few properties that occur more than once.
3. The eleven hypotheses, in the order of the library theorem: `FaceInfluence` (1), `CovarianceBounds` (2), `CriticalScale` (3), `CriticalAndRegimeLimits` (4), `NearCritical` (5), `LocalInfluence` (6), `SeparationBound` (7), `FaceBound` (8), `FroehlichReconstruction` (Input 1), `JointSpectralTheorem` (Input 2) and `LevyContinuity` (Input 3). The comment above each one names its source.
4. The conclusion `StableParticlesAndScattering`, with the parts `(I-0)` to `(G9)` in this order.
5. The theorem. It has only a few lines: the parameters with the condition `1/2 < Δ < 3/4`, the eleven hypotheses and the conclusion.

In hypothesis (4), three names are fixed before the `match` on the regime (`freeCubeWithField`, `freeCubeModel`, `smearInf`). The `match` binds the name `seq` again in each branch, and these three belong to the `seq` outside. The library theorem is built in the same way.

Comparator compares the named theorem in the two files.

## 1. Where Each Numbered Result Appears in the Main Theorem

| Printed result | Place in `main_results_all_10_from_cited_inputs_Froehlich_and_SNAG` |
|---|---|
| The Ising law on `ℤ³` | `PART I-0` |
| Theorem 2.1 | `PART I`, and `PART I-b` and `PART I-c` for the law on `S'(ℝ³)` |
| Theorem 3.1 | `PART II` |
| Lemmas 4.3 and 4.4, Theorem 4.1, Lemma 4.2 (in this order) | `PART III` |
| Theorem 1.1(a): Wightman theory, unique vacuum, gap `m`, non-Gaussian | `PART IV`, `G1`, `G2`, `G3` |
| Lemma 5.2 | `G4` |
| Proposition 5.3 and Theorem 1.1(b) | `G5` |
| Theorem 1.1(c): covariance and residue | `G6` |
| Proposition 5.4 and Theorem 1.1(d) | `G7`, `G8` (with `G9` for the continuum threshold) |
| Theorem 1.1(e): two-particle continuum | `G9` |

## 2. Cited Inputs, Parameters, and Proof Notes

The infinite-volume lattice laws `μ_k`, the limiting random field on Schwartz tests, and its reflection Hilbert space `H_OS` are constructed inside Lean. The Wightman theory is obtained from them by the cited reconstruction theorem. The limiting law on `S'(ℝ³)` comes from the cited continuity theorem (with strong-topology continuity and Borel measurability of the lattice field maps proved in Lean). The theorem with all ten results takes the following as given. The older conditional theorems keep their own named structure hypotheses.

- **What is taken as given (parameters):** The numbers and functions `χ`, `ξ`, `β_c`, `s_scale` (`s_R`), `G_c`, `G_β`, `A`, and `Δ` are arbitrary parameters satisfying the cited properties stated in the premises (the thermal branch of `β_regime` requires `β_k < β_c` and convergence to `β_c` without monotonicity, the magnetic branch requires `β_k = β_c`, and Lean does not define `χ` and `ξ` as lattice sums over `G_β` or `β_c` as the critical point). This is more general than the paper. The cited results say that the physical values satisfy the stated premise bundle.
- **Cited earlier papers of the same author (`D. Goel`):**
  - `[Hot]` Zero-field high-temperature thermal scaling limit and exponential decay: D. Goel, *3D Ising Field Theory Proven Unique with a Mass Gap Above the Curie Point*, Zenodo `doi:10.5281/zenodo.25438018` (2026) (`Thm 1.1`, `Prop. 3.3`, `Thm 7.1`, `(8.1)`).
  - `[Mag]` Critical-temperature magnetic scaling limit and gap: D. Goel, *Any Magnetic Field Opens a 3D Ising Mass Gap and Pins Down Critical Exponents*, Hexagon `2612.03270v2` (2026) (`§2`, `Thms 1.1` & `1.2`, `(1.3)`, `(2.3)`, and proof of `Thm 1.1` for the fourth cumulant).
  - `[Therm]` Scale comparisons and local-test pin estimate: D. Goel, *Thermal Critical Exponents and Hyperscaling Proved for 3D Ising Magnets*, Hexagon `2612.03280v1` (2026) (`(1.3)–(1.5)`, `Lemma 2.3`).
- **Cited external results of other authors:**
  - `[Huang]` Critical CFT limit and bounded-ratio comparison: T. C. Huang, *Construction of the three-dimensional Ising conformal field theory*, Hexagon `2612.02399v2` (2026) (`1/2 < Δ < 3/4`, `Thm 1.1` — where the strict negativity of the fourth cumulant on every four nonzero nonnegative smooth compact tests is `Thm 1.1`, part 1, last sentence, p. 4 — and `Cor. 14.10`).
  - `[DSS]` Signed-field correlation and boundary-influence inequalities: J. Ding, J. Song, and R. Sun, `arXiv:2107.09243v3` (2022) (`Thm 1.1`, `Cor. 1.3`).
  - `[ADS]` Vanishing critical plus magnetization: M. Aizenman, H. Duminil-Copin, and V. Sidoravicius, `arXiv:1311.1937v3` (2014).
  - **Griffiths inequalities and positive association (textbook, in blocks `(1)` and `(2)`):** R. B. Griffiths, *Correlations in Ising ferromagnets. I–III*, J. Math. Phys. **8** (1967), 478–489, and Comm. Math. Phys. **6** (1967), 121–127; FKG positive association.
  - **Kolmogorov extension with Lévy's continuity theorem** (Bochner–Minlos, in the thermal regime; explicit continuity at `0` is proved in Lean): R. A. Minlos, *Generalized random processes and their extension in measure*, Trudy Moskov. Mat. Obšč. **8** (1959), 497–518; I. M. Gel'fand and N. Ya. Vilenkin, *Generalized Functions*, Vol. 4 (1964).
  - **Input 1 (Reconstruction):** J. Fröhlich, *Verification of Axioms for Euclidean and Relativistic Fields and Haag's Theorem in a Class of P(φ)₂-Models*, Ann. Inst. H. Poincaré A **21** (1974), 271–317, Theorem 2.6 with its Remark (citing K. Osterwalder and R. Schrader, *Comm. Math. Phys.* **31** (1973), 83–112, §§2 (p. 86), 4.1 (p. 91, after (4.4)), and 4.3, and **42** (1975)). Printed for `d = 2`, used for `d = 3` by the sentence on p. 273: *"The results of Sections 1 and 2 do not depend on the value of d"*. Every clause is printed there (including Osterwalder–Schrader I §§2, 4.1, 4.3) or is one textbook step from what is printed there:
    - *Printed.* Wightman axioms (`a1`), cyclicity, locality, time and spatial shifts (`c4` and `c5`), Schwinger equals Wightman at Euclidean points (`e4`), and equality of the reconstructed Hilbert space, `H`, and `P` with those of the Osterwalder–Schrader construction. For the ordered Schwartz spaces of functions vanishing outside Ord n, `c2` gives density of the complex span of the images under `P_ord n` over all n. The separate clause `c2_cont` gives continuity of each `P_ord n` on that space in the Schwartz topology. See Osterwalder–Schrader I §§2, 4.1 and 4.3.
    - *One textbook step from what is printed.* Obtain the boosts `B₁, B₂` by restricting the Poincaré representation to one-parameter groups. The other steps are `a2` (seminorm bounds for a continuous multilinear form), `a3` (uniqueness of the Fourier transform of a finite measure), `b` (spectral theorem), `c3` (reflected inner-product formula for ordered tests, using the nuclear theorem and symmetry of `S`), `d1` (analyticity away from coincidences implies continuity), `d2` (partition of unity), `e1, e2` (holomorphic in the forward tube) and `e3` (boundary values in the tube).
    - *Discharged in Lean (§5.1).* In `Wave11SplitRD3.lean`, `w11D3_schwartz_ord_mem_closure_compact` approximates each Schwartz function vanishing off `Ord n` by smooth compactly supported tests inside the open cone, using staggered positive time shifts and smooth bump cutoffs `χ(x/(R+1))`. From `c2` and `c2_cont`, `w11D3_compact_ordered_density_from_schwartz` obtains density of the span of the images of these compact tests. `sec5_D3_W9_separate_ordered_tests_density` then gives density for products of separate positive-time tests.
    - *Hypotheses of Input 1:* Axiom `C1` is stated as an `L¹` bound for all times; by `L¹`–`L^∞` duality this implies the printed condition near `t₁ = t₂`. The moment growth hypothesis `(H1)` is kept as an extra hypothesis, although the source does not ask for it.
  - **Input 2 (SNAG):** Joint spectral theorem for a strongly continuous unitary representation of `ℝ³`: B. Bekka and P. de la Harpe, `arXiv:1912.07262`, Theorem 2.C.2 (1).
  - **Input 3 (Lévy continuity on `S'(ℝ³)`):** H. Biermé, O. Durieu, and Y. Wang, *Generalized random fields and Lévy's continuity theorem on the space of tempered distributions*, `arXiv:1706.09326v1`, Theorem 2.3 (strong dual topology and Borel `σ`-field on `SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ`; continuity and Borel measurability of the lattice field maps `fieldDist k` are proved in Lean in `sec2_thm21_lattice_field_dist_continuous_and_sprime_convergence`).
- **Method followed in Section 4 (not a hypothesis):**
  - Torus state-counting doubling method: OpenAI, *An Isolated Particle Pole for the Two-Dimensional O(3) Spin Field*, manuscript of October 4, 2026, result family 215 (`[Othree]` in the paper's list of references); J. Jiang and F. R. Klausen, `arXiv:2612.28882v1` (2026).
- **Identification of `H` with `H_OS`:**
  - Clause `G1` proves that the `ℝ`-linear isometry `j : H →L[ℝ] H_OS` is surjective (`Function.Surjective j`) and intertwines multiplication by `i`, the vacuum (`j Ω = oneVec`), the semigroup (`j (R_t t u) = S_semi t (j u)` for `t ≥ 0`), spatial translations (`j (U (a, 0) u) = ι (G ∘ transΩ (a, 0))` for `G ∈ 𝒜_cyl, j u = ι G`), and centered linear smears with test functions of positive times (`IsPosTest`). This identifies the reconstructed Wightman Hilbert space `H` with the reflection space `H_OS` of Section 2 (matching Section 5.1 of the paper), so Lemma 5.2 and Propositions 5.3–5.4 hold literally on `H_OS`.
- **Different self-contained proofs used in Lean:**
  - In Section 5.2, boost-only spectral decomposition and Hahn–Hellinger multiplicity families replace the direct-integral decomposition of the paper.
  - In Section 5.3, radial smoothing and reflection positivity replace the Wightman-function route to the Källén–Lehmann mass formula `(5.3)`.
  - In Section 5.4, the proof first interpolates phases for small boosts. The set of rapidities where covariance holds contains zero and is both open and closed, so it is the entire real line.
- **Conventions and cross-references:**
  - The paper uses the first coordinate for Euclidean time. The combined Lean theorem and the statement checked by Comparator use the third coordinate for time and the third momentum coordinate for energy. Some auxiliary statements use time first, including the spin-covariance and slab formulas.
  - Cross-references of the form `#N` (for example `#60` or `#76`) in comments and `CLAIM_MAP.tsv` refer to the `N`-th declaration of `CLAIM_MAP.tsv`, on line `N + 1` of that file.
- **Theorem 1.1(e), Lemma 5.2, and Lemma 4.2 wording notes:**
  - In Theorem 1.1(e) (`G9`), no pair of particles from the shells in `[m, 2m)` (`ψ, φ ∈ K₁`) has mass below `2m`, and pairs of the lightest mass (`K_m`) fill `[2m, ∞)` with an absolutely continuous (atomless) mass distribution.
  - In Proposition 5.4 (`G7.4`), products of `r` wave packets converge to outgoing states for `t → +∞` and to incoming states for `t → -∞` if all of these conditions hold:
    1. *Band.* There are numbers `α < β` with `0 < α < m` and `β - α < m`, the same for all packets. So `β < 2m`.
    2. *Fields.* Each packet uses a finite list of Schwartz functions, and each of them has compact support.
    3. *Mass.* For each packet a mass `λ` with `m ≤ λ < 2m` is selected.
    4. *Momentum box.* Each packet has a closed box `[c, d]` of momenta. At every point `k` of the closed box the energy is positive and `α² < k² < β²`, where `k²` is the Minkowski square.
    5. *Spectrum in the box.* For every vector `ψ` of the Hilbert space, the joint spectral measure of `ψ` is zero on the points of the closed box whose mass is not `λ`. That the box meets only one isolated shell is not enough by itself.
    6. *Cutoff.* The momentum cutoff is a smooth function, and its support lies in the open box.
    7. *Velocities.* Each packet has a closed box in space and time that contains `(v, 1)` for the velocity `v` (computed with the mass `λ`) of every momentum in `[c, d]`. If `w` and `w'` are points of the velocity boxes of two different packets, `w - w'` is spacelike.

    The scattering maps `W_in` and `W_out`, their covariance and the Fock isometries (`G7.1` to `G7.3`, `G8`) are for all particle states below `2m`.
  - Lemma 5.2 as printed says "unless there are finitely many shells of finite multiplicity, ..."; for `b < 2m` the first case always holds (by `G5`), and the content of the lemma is the flat-packet construction `G4`.
  - In Lemma 4.2 (`PART III`), every bulk center `x ∈ ℤ³` is covered; in the cylinder and periodic cube the box sits at one canonical centered placement (other placements follow by torus translation).
- **Preserved limits of the paper's claims:** Covers both massive regimes (thermal `β ↑ β_c` at every fixed `u ∈ ℝ` including `u = 0`, and critical magnetic `β = β_c` at `u ≠ 0`); does not treat the ordered phase (`β > β_c`), simplicity of the lightest mass, existence or absence of secondary bound states below `2m`, asymptotic completeness, or nontriviality (`W_in ≠ W_out`); allows accumulation of mass shells at `2m`.

## 3. Organization of the 208 Library Declarations

The map and its axiom report cover 209 declarations. There are 208 library rows and one row for the combined theorem. Comparator checks three targets. It checks that theorem and two additional supporting lemmas, `IsingStableParticles.prod_neZero_of_pos` and `IsingStableParticles.zmod_one_ne_zero_of_ge`. The lemmas supply the nonzero facts used to define the periodic models. They have no separate numbered paper claims or map rows.

See [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the table of the 208 mapped library declarations and the compared theorem (rows 2 to 209 are the library, row 210 is the compared theorem; its scope notes are abbreviated summaries, with exact hypotheses stated in the Lean files) and [AUDIT.md](AUDIT.md) for the exact kernel axiom report of every mapped declaration. The 208 declarations consist of:

- **Three cited-input closures and two conditional section closures:**
  - `main_results_all_10_from_cited_inputs_Froehlich_and_SNAG`: proves all ten numbered results (Theorems 1.1(a)–(e), 2.1, 3.1, 4.1; Lemmas 4.2, 4.3, 4.4, 5.2; Propositions 5.3, 5.4) on one shared 3D Ising free-cube scaling limit `μ_k`, limiting field and Borel law on `S'(ℝ³)`, and reconstructed Wightman theory.
  - `thm21_thm31_thm41_lem42_43_44_from_cited_inputs`: proves Theorems 2.1 (Schwartz tests), 3.1, 4.1, and Lemmas 4.2–4.4 from cited inputs for Sections 2–4 alone.
  - Section-level closures: `sec2_group1_closed_theorem21_from_cited_inputs` (Section 2), `sec3_group2_closed_theorem31_from_J1_to_J7` (Section 3), and `sec4_groups3_and_4_closed_from_gibbs_huang_and_thm31` (Section 4).
- **Standalone and bridge components organized by paper section (158 standalone proofs with mathematical premises plus 31 intermediate bridges):**
  - *Section 2 (Bulk scaling limit, reflection positivity, and `S'(ℝ³)` law):* finite ferromagnetic Ising FKG/Ahlswede–Daykin positive association, Griffiths' first inequality, tilt-integration log-Laplace and Schur variance bounds, Prokhorov construction of infinite-volume free-cube laws `μ_k`, bulk-law uniqueness, cutoff convergence, short-distance fourth-cumulant non-Gaussianity, concrete OS–GNS Hilbert-space completion `H_OS`, semigroup `S_semi`, sharp mass gap `0 < m < ∞`, `L²` extension to `SchwartzMap (ℝ × ℝ × ℝ) ℝ`, Lévy continuity hypotheses, and strong-topology continuity and Borel measurability of the lattice field maps into `S'(ℝ³)`.
  - *Section 3 (Exterior boundary comparison, Theorem 3.1):* finite-Ising pin inequality `(3.1)`, DLR spatial Markov screening, two-shell contraction, interior-field restoration `(3.2)`, coupled `(U, V, J)` recursion, smooth-bump tail `(3.4)`, Euclidean shell partition, sharp pin bound `(3.5)`, finite patch trees, Bayes log-odds conversion, and Halmos's monotone class extension to infinite measurable exteriors.
  - *Section 4 (Torus transfer-matrix spectrum, Theorem 4.1 & Lemmas 4.2–4.4):* concrete 3D periodic Ising torus transfer matrix (`torusTransferMatrix`), Walsh–Fourier symmetry and strict positive definiteness, Perron–Frobenius spectral decomposition, Eq. `(4.1)`, 3D permutation symmetry, increasing first-excited eigenfunction via Holley monotonicity, concentric-cube DLR isomorphisms, additive-then-log patch revelation, period-doubling log-trace identity, binomial energy filter and Hoeffding tails, and dyadic state-count iteration `N_{R_k, w}(y) ≤ C_y w²` for every `0 < y < 2m` and sufficiently large `k` and dyadic widths `w`.
  - *Section 5 (Wightman reconstruction, isolated mass shells, Källén–Lehmann covariance, and Haag–Ruelle scattering, Theorem 1.1 & Lemma 5.2, Propositions 5.3–5.4):* complex structure `J` and spatial translations `V` on `H_OS`, moment growth `(5.1)` and OS factorial growth, Jaffe/OS hypotheses and Fröhlich Axioms `B, C1, C2`, joining lemmas `D1–D5` (vector temperedness `W2`, Minkowski spectral measure `W8` from SNAG, gap transfer via surjective isometric equivalence `j : H → H_OS` identifying `H = H_OS`, §5.1 compact ordered-test density from Schwartz ordered tests and dense complex linear span of the products of separate time-ordered tests `W9`, upper-half-plane holomorphic vanishing, and 4-point Wick analytic continuation `W11`), boost-only hyperboloid mass gap, atomless spatial momentum on the orthogonal complement of the vacuum, flat-packet and Hahn–Hellinger multiplicity-family constructions, uniform flat-vector multiplicity cap in `H_OS`, Euclidean mass representation `(5.3)`, polarized two-test reflection pairing, `Z = σ({m}) > 0` and sharp Yukawa asymptotics, `s`-uniform wave-packet localization and rapid decay of the commutator of two neighbouring packets whose velocity boxes always differ by spacelike vectors in any Wightman string, list-operator spectral projection and pair relation `(5.4)`, local cyclicity and separated-letter tensor density, Haag–Ruelle Cook limits and bosonic permanent pairing (`W_in, W_out`), full Lorentz boost covariance via small-boost continuation, universal Fock-space linear isometry packaging, and the two-particle continuum on `[2m, ∞)`.
- **Older conditional paper counterparts (14 declarations):** `main_wightman_theory`, `main_isolated_mass_shells`, `main_spin_covariance_asymptotic`, `main_scattering_isometries`, `main_two_particle_continuum`, `bulk_scaling_limit`, `exterior_boundary_comparison`, `torus_state_count`, `cylinder_bulk_comparison`, `cylinder_trace_bound`, `cylinder_sharp_gap`, `flat_packets_orthonormal_translates`, `all_shells_below_threshold`, and `haag_ruelle_scattering`. These older declarations use abstract structure records (`BulkScalingSystem`, `SpectralFiberSystem`, `HaagRuelleSystem`, `ReconstructedWightmanData`, etc.) and remain in the library alongside the full cited-inputs theorem; the explicit Wightman, spectral, Poincaré, and scattering clauses for all ten numbered results are proved from cited inputs only in `main_results_all_10_from_cited_inputs_Froehlich_and_SNAG`.

## 4. Verification Commands

From `lean/`:

```bash
./scripts/check.sh --test
./scripts/check.sh
```

The separate Comparator command builds `RegistryChallenge`. A successful run of `check.sh` builds the library and `RegistrySolution`, verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans all Lean sources for forbidden constructs, checks all 209 `#print axioms` reports (the 208 declarations of the library and the compared theorem) against `AUDIT.md`, and prints:

```text
Audited 209 distinct declarations across 209 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

To compare the proof in `RegistrySolution.lean` with the statement in `RegistryChallenge.lean`, with `nanoda` enabled, run:

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator --config=comparator.json
```

Copyright (C) Dave Goel 2026–now. New material is licensed under [CC-BY-NC-SA-4.0](../LICENSE). Earlier files retain their Apache 2.0 terms as described in [NOTICE](../NOTICE).
