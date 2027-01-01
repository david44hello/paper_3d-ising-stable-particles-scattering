<!-- LIVE-LINKS-START -->
**Lean 4, NanoDa and Comparator verified the expanded comparison under the cited assumptions. Earlier registration [PALOMAR-2026-12-24-000037](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000037&version=1) predates the §5.1 repair.**

The compared theorem and the library theorem with all ten results are proved from cited theorems from the literature (not formalized in Lean; listed below; zero custom Lean axioms, and zero of this paper's own proof steps assumed). 47 older or intermediate library statements carry further assumptions of their own.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | the kernel accepts the proofs under the stated hypotheses | passed |
| nanoda | an independent proof checker agrees with Lean | passed |
| Comparator | the combined theorem and both supporting lemmas match RegistryChallenge.lean | passed |
| Palomar | earlier version registered December 24, 2026 (before the §5.1 Input 1 change) | earlier version registered |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-ising-stable-particles-scattering/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Stable Particles and Scattering States in the 3D Ising Scaling Limit

Theorem numbers as in version 3 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-ising-stable-particles-scattering).

This Lean 4 library formalizes 208 declarations from Lean's three standard axioms (no custom Lean axioms).

**The compared theorem.** `RegistryChallenge.lean` states one main theorem, `stable_particles_and_scattering_from_cited_results`, together with all its definitions. It imports only Mathlib. It also asks for two supporting proofs from the library. The period of each lattice row is nonzero, and one differs from zero modulo a period of at least three. The three open proofs are supplied by the solution and its imports. `RegistrySolution.lean` proves it from the library theorem `main_results_all_10_from_cited_inputs_Froehlich_and_SNAG`. Both theorems have the same hypotheses, only that in the compared one (4) also asks for finite fourth moments. The library theorem does not need that. It writes its hypotheses out in full. In the compared theorem each of them is a definition with a name, and so is the conclusion. Lean checks that the two forms agree, by unfolding these definitions. The comparison covers the same ten results with common witnesses. Part III gives the torus spectrum, trace and gap estimates and the cylinder and cube comparison. G4 gives the flat-packet construction under the stated alternatives.

The ten numbered results are proved in Lean in one theorem, `main_results_all_10_from_cited_inputs_Froehlich_and_SNAG`, conditional on cited external results passed as theorem inputs (not formalized in Lean, and not custom Lean axioms): Ding–Song–Sun, Aizenman–Duminil-Copin–Sidoravicius, Huang, Griffiths inequalities and positive association, Kolmogorov extension with Lévy continuity, three earlier papers of the same author (`[Therm]`, `[Hot]`, `[Mag]`), Fröhlich (1974) with Osterwalder–Schrader I (1973), the joint spectral theorem (SNAG), and Biermé–Durieu–Wang (`arXiv:1706.09326v1`, Theorem 2.3). From the Osterwalder–Schrader completion of Schwartz ordered tests (and Schwartz continuity of `P_ord n` in Input 1), Lean proves both the §5.1 density of compactly supported joint tests in the open ordered cone and the density of products of separate positive-time tests. For Theorem 2.1, that the lattice fields are Borel random distributions is proved in Lean. The reconstruction of the quantum theory is cited from J. Fröhlich (1974), Theorem 2.6 with its Remark (printed for `d = 2`, used for `d = 3` by p. 273; referencing Osterwalder–Schrader I, §§2, 4.1, and 4.3, and [WHAT_TO_READ.md](WHAT_TO_READ.md) lists each clause), together with the joint spectral theorem (SNAG). The reconstructed Hilbert space `H` is identified with the reflection space `H_OS` by a surjective `ℝ`-linear isometry `j : H →L[ℝ] H_OS` intertwining multiplication by `i`, the vacuum, the semigroup `R_t → S_semi`, spatial translations `U (a, 0)`, and centered linear smears (`Function.Surjective j` in `G1`), so the ten numbered results — including Lemma 5.2 and Propositions 5.3–5.4 on `H_OS` — hold, with the wording notes on Theorem 1.1(e), Lemma 5.2 and Lemma 4.2 in [WHAT_TO_READ.md](WHAT_TO_READ.md). In three places the Lean proof takes a different self-contained route from the paper.

- **194 standalone proofs, intermediate bridges, and section closures (158 standalone results with mathematical premises plus 36 conditional/mixed bridges and closures — led by `main_results_all_10_from_cited_inputs_Froehlich_and_SNAG`):**
  - **Section 2 (Bulk scaling limit, reflection positivity, and `S'(ℝ³)` law):** finite ferromagnetic Ising FKG/Ahlswede–Daykin positive association, Griffiths' first inequality, tilt-integration log-Laplace and Schur variance bounds, Prokhorov construction of the infinite-volume free-cube laws `μ_k`, bulk-law uniqueness, cutoff convergence, short-distance fourth-cumulant non-Gaussianity, concrete OS–GNS Hilbert-space completion `H_OS`, semigroup `S_semi`, sharp mass gap `0 < m < ∞`, `L²` extension to all Schwartz tests, Lévy continuity hypotheses, and strong-topology continuity and Borel measurability of the lattice field maps into `S'(ℝ³)`.
  - **Section 3 (Exterior boundary comparison, Theorem 3.1):** finite-Ising pin inequality `(3.1)`, DLR spatial Markov screening, two-shell contraction, interior-field restoration `(3.2)`, coupled `(U, V, J)` recursion, smooth-bump tail `(3.4)`, Euclidean shell partition, sharp pin bound `(3.5)`, finite patch trees, Bayes log-odds conversion, and Halmos's monotone class extension to infinite measurable exteriors.
  - **Section 4 (Torus transfer-matrix spectrum, Theorem 4.1 & Lemmas 4.2–4.4):** concrete 3D periodic Ising torus transfer matrix, Walsh–Fourier symmetry and strict positive definiteness, Perron–Frobenius spectral decomposition, Eq. `(4.1)`, 3D permutation symmetry, increasing first-excited eigenfunction via Holley monotonicity, concentric-cube DLR isomorphisms, additive-then-log patch revelation, period-doubling log-trace identity, binomial energy filter and Hoeffding tails, and dyadic state-count iteration.
  - **Section 5 (Wightman reconstruction, isolated mass shells, Källén–Lehmann covariance, and Haag–Ruelle scattering, Theorem 1.1 & Lemma 5.2, Propositions 5.3–5.4):** complex structure `J` and spatial translations `V` on `H_OS`, moment growth `(5.1)` and OS factorial growth, Jaffe/OS hypotheses and Fröhlich Axioms `B, C1, C2`, joining lemmas `D1–D5` (vector temperedness `W2`, Minkowski spectral measure `W8` from SNAG, gap transfer via surjective isometric equivalence `j : H → H_OS` identifying `H = H_OS`, §5.1 compact ordered-test density from Schwartz ordered tests and dense complex linear span of the products of separate time-ordered tests `W9`, upper-half-plane holomorphic vanishing, and 4-point Wick analytic continuation `W11`), boost-only hyperboloid mass gap, atomless spatial momentum on the orthogonal complement of the vacuum, flat-packet and Hahn–Hellinger multiplicity-family constructions, uniform flat-vector multiplicity cap in `H_OS`, Euclidean mass representation `(5.3)`, polarized two-test reflection pairing, `Z = σ({m}) > 0` and sharp Yukawa asymptotics, `s`-uniform wave-packet localization and rapid decay of the commutator of two neighbouring packets whose velocity boxes always differ by spacelike vectors in any Wightman string, list-operator spectral projection and pair relation `(5.4)`, local cyclicity and separated-letter tensor density, Haag–Ruelle Cook limits and bosonic permanent pairing (`W_in, W_out`), full Lorentz boost covariance via small-boost continuation, universal Fock-space linear isometry packaging, and the two-particle continuum on `[2m, ∞)`.
- **14 older conditional counterparts** covering the numbered results of the paper (`Theorem 1.1(a)–(e)`, `Theorem 2.1`, `Theorem 3.1`, `Theorem 4.1`, `Lemmas 4.2–4.4`, `Lemma 5.2` / rev. `5.1`, `Proposition 5.3` / rev. `5.2`, `Proposition 5.4` / rev. `5.3`), retained alongside the combined cited-inputs theorem.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the result-by-result mapping table, cited sources, scope notes, and verification commands.

## How to verify

On the same proof code, a clean build used about 5 GiB of memory across its processes. An optional three-thread native replay reached about 14.5 GiB in one process. Use a single thread for that replay if memory is limited.

Install Lean 4 via [elan](https://github.com/leanprover/elan) (which selects the pinned toolchain in `lean-toolchain`), then run from this directory:

```bash
./scripts/check.sh
```

The script checks the hashes of the statement files, scans the Lean sources (an open proof may stand only in `RegistryChallenge.lean`), builds the library and `RegistrySolution.lean`, and compares Lean's axiom reports with [AUDIT.md](AUDIT.md). These are the 208 declarations of the library and the compared theorem. A successful run ends with:

```text
Audited 209 distinct declarations across 209 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

To compare the proof with the statement in `RegistryChallenge.lean`, run:

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator --config=comparator.json
```

It ends with `Your solution is okay!`. The first line puts the checker `nanoda` on the path. It is part of the Lean toolchain.

Copyright (C) Dave Goel 2026–now. New material is licensed under [CC-BY-NC-SA-4.0](../LICENSE). Earlier files retain their Apache 2.0 terms as described in [NOTICE](../NOTICE).
