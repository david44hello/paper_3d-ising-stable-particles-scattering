# Lean 4 formalization: Stable Particles and Scattering States in the 3D Ising Scaling Limit

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-ising-stable-particles-scattering).

This Lean 4 library formalizes 36 declarations from Lean's three standard axioms (zero custom axioms): 22 unconditional core proofs covering the paper's uniform cutoff convergence, Lipschitz covariance majorant, reflection Cauchy–Schwarz contraction, coupled two-scale decay iteration, two-shell propagation, finite-box odds monotonicity to event log-ratios, Halmos's monotone class theorem, transfer-trace power tails, exact 2D period-doubling identity, quartic trace comparison, binomial energy filter and Hoeffding tails, quadruple nonvacuum counting, dyadic state-count iteration, linear-growth factorial bound, 2D Fourier plane-wave orthogonality, trace-norm sampling contradiction, Yukawa radial Laplace integral, Wightman null-space left ideal, Minkowski reverse Cauchy–Schwarz, Lorentz boost interpolation spacelike separation, and two-particle invariant-mass support, together with 14 conditional deductions covering all parts of Theorem 1.1, Theorem 2.1, Theorem 3.1, Theorem 4.1, Lemmas 4.2–4.4, Lemma 5.1 (public Lemma 5.2), Proposition 5.2 (public Proposition 5.3), and Proposition 5.3 (public Proposition 5.4). Concrete lattice Ising measures, cited scaling limits, Osterwalder–Schrader reconstruction, ordered-space and Gaussian transfer, spatial-sampling cylinder approximation, Källén–Lehmann representation, and Haag–Ruelle Cook convergence enter explicitly as named structure hypotheses rather than axioms.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the statement-by-statement map, explicit inputs, and verification details.

## How to verify

Install Lean 4 via [elan](https://github.com/leanprover/elan) (which selects the pinned toolchain in `lean-toolchain`), then run from this directory:

```bash
./scripts/check.sh
```

A successful run ends with:

```text
Audited 36 distinct declarations across 36 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
