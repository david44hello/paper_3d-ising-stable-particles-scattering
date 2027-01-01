-- Copyright (C) Dave Goel 2026--now. See LICENSE and NOTICE for earlier material.
module

public import IsingStableParticles.Defs.Registry
import IsingStableParticles.Paper.Statements

/-! # The compared theorem, proved from the library

The two supporting period lemmas are proved in the imported files. The main statement is the one of `RegistryChallenge.lean`. Its definitions are in
`IsingStableParticles/Defs/Registry.lean`. The library theorem
`main_results_all_10_from_cited_inputs_Froehlich_and_SNAG` has the same hypotheses, written out and
without the fourth moments in (4), and all ten conclusions. The proof drops this condition and retains
all results with the same witnesses. Lean compares the two forms of each
hypothesis by unfolding the definitions. -/

@[expose] public section

namespace IsingStableParticles

/-- **All ten results, from cited inputs on the same witnesses.**
Let `seq` be a sequence of parameters in one of the two regimes. The rescaled fields of the
infinite-volume Ising models converge to one field that is not Gaussian (I-0 to I-c), and (II) controls events of
positive probability in a fixed scaled cube and at large scaled distance from its center. The field gives a local scalar Wightman theory with
mass gap `m > 0` (G1 to G3). Below `2m` it has only isolated masses of finite multiplicity (G5). The
covariance has a positive residue at `m` (G6). The particles have incoming and outgoing scattering
states (G7, G8), and the two-particle continuum is `[2m, ∞)` (G9).

`Δ` with `1/2 < Δ < 3/4`, `G_c`, `G_β`, `A` and the numbers in `seq` are arbitrary, with the
properties in the hypotheses. That the critical point, the susceptibility, the correlation length and the correlations
of the Ising model have these properties is what the sources say. The library theorem
`main_results_all_10_from_cited_inputs_Froehlich_and_SNAG` has the same hypotheses, only that (4)
also asks for finite fourth moments here. Both include Theorem 4.1 and Lemmas 4.2 to 4.4 and 5.2. -/
theorem stable_particles_and_scattering_from_cited_results (reg : Regime) (seq : RegimeSequence reg)
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4) (G_c : (ℤ × ℤ × ℤ) → ℝ) (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (A : ℕ → ℝ) (h1 : Registry.FaceInfluence seq) (h2 : Registry.CovarianceBounds seq G_c G_β)
    (h3 : Registry.CriticalScale seq G_c A)
    (h4 : Registry.CriticalAndRegimeLimits seq Δ G_c G_β A)
    (h5 : Registry.NearCritical seq G_c G_β A) (h6 : Registry.LocalInfluence seq G_c G_β A)
    (h7 : Registry.SeparationBound seq) (h8 : Registry.FaceBound seq)
    (i1 : Registry.FroehlichReconstruction) (i2 : Registry.JointSpectralTheorem)
    (i3 : Registry.LevyContinuity) :
    Registry.StableParticlesAndScattering seq Δ := by
  unfold Registry.StableParticlesAndScattering
  -- the library theorem does not need the fourth moments of the critical field and of the limit
  obtain ⟨C_crit, c_Φ, P_Φ, hP_Φ, hC, hc, hsum, -, hmean, hcov, hcum, hreg⟩ := h4
  obtain ⟨μ, hμ, P, hP, X_bar, H_OS, iN, iI, iC, ι, S_semi, m, c0, c1, cb, cc, hII, partIII, H, jN, jI,
    jC, Φ, U, B₁, B₂, R_t, p_ord, S_fn, V_fn, E, μ_spec, hfin, j, g1, g2, g3, g4, g5, g6, W_in,
    W_out, g71, g71v, g71o, g72, g73, g73b, g74, g8, g9⟩ :=
    main_results_all_10_from_cited_inputs_Froehlich_and_SNAG reg seq Δ hΔ G_c G_β A
      h1 h2 h3 ⟨C_crit, c_Φ, P_Φ, hP_Φ, hC, hc, hsum, hmean, hcov, hcum, by
        cases reg with
        | thermal _ => exact hreg
        | magnetic _ _ =>
          intro μ hμ hlim
          obtain ⟨hdecay, P, hP, hzero, hlin, hconv, hrot, -, hng⟩ := hreg μ hμ hlim
          exact ⟨hdecay, P, hP, hzero, hlin, hconv, hrot, hng⟩⟩ h5 h6 h7 h8 i1 i2 i3
  exact ⟨μ, hμ, P, hP, X_bar, H_OS, iN, iI, iC, ι, S_semi, m, c0, c1, cb, cc, hII, partIII, H, jN, jI,
    jC, Φ, U, B₁, B₂, R_t, p_ord, S_fn, V_fn, E, μ_spec, hfin, j, g1, g2, g3, g4, g5, g6, W_in, W_out,
    g71, g71v, g71o, g72, g73, g73b, g74, g8, g9⟩

end IsingStableParticles
