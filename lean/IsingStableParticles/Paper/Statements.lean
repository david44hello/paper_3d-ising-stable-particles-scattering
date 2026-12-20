-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.PaperInterfaces
import IsingStableParticles.Proofs.BulkExteriorCore
import IsingStableParticles.Proofs.BulkExterior
import IsingStableParticles.Proofs.TorusCountingCore
import IsingStableParticles.Proofs.TorusCounting
import IsingStableParticles.Proofs.SpectralScatteringCore
import IsingStableParticles.Proofs.SpectralScattering

@[expose] public section

namespace IsingStableParticles

open scoped BigOperators

/-! ### Main Theorem (Section 1: Theorem 1.1, parts (a)–(e)) -/

/-- Theorem 1.1(a): In both massive scaling regimes of Section 2 (thermal `β ↑ β_c` at any fixed
`u ∈ ℝ` including `u = 0`, and critical magnetic `β = β_c` at `u ≠ 0`), the limiting field `X`
reconstructs a non-Gaussian local scalar Wightman theory `W` on `bulk.ReflSpace` with unique vacuum
(constants form the entire vacuum space) and positive finite mass gap `m`. -/
theorem main_wightman_theory
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem DenseSub FockSpace PhysSpace) :
    (∃ (X : S.bulk.LimitLaw) (W : ReconstructedWightmanData S.bulk.Test S.bulk.ReflSpace),
      (∀ f : S.bulk.Test,
        Filter.Tendsto (fun R => S.bulk.charFn_R R f) Filter.atTop (nhds (S.bulk.lawCharFn X f))) ∧
      S.IsOSReconstructionOf W X ∧ ¬ S.IsGaussianWightman W) ∧
    (∀ v : S.bulk.ReflSpace,
      (∀ t : ℝ, 0 ≤ t → S.bulk.pair t v v = S.bulk.pair 0 v v) →
      S.bulk.pair 0 (S.bulk.centeredPart v) (S.bulk.centeredPart v) = 0) ∧
    0 < S.bulk.spectralLowerEdge S.bulk.centered ∧
    (∃ Λ : ℝ, 0 < Λ ∧ S.bulk.spectralLowerEdge S.bulk.centered ≤ Λ) :=
  Proofs.main_wightman_theory_proof S

/-- Theorem 1.1(b): Away from the vacuum, every compact invariant mass interval `[m, b]` with
`b < 2m` contains only finitely many masses in the full nonvacuum mass spectrum, each isolated
in the mass spectrum and of finite fibre multiplicity (allowing accumulation at `2m`, with no
simplicity or secondary-bound-state claim). -/
theorem main_isolated_mass_shells
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem DenseSub FockSpace PhysSpace)
    (b : ℝ) (hb : b < 2 * S.shells.torus.traceSys.m) :
    FiniteShellsUpTo S.shells.massSpec S.shells.multiplicity S.shells.torus.traceSys.m b ∧
    (∀ lam ∈ S.shells.massSpec ∩ Set.Icc S.shells.torus.traceSys.m b,
      IsolatedInMassSpec S.shells.massSpec lam ∧ S.shells.multiplicity lam < ⊤) :=
  Proofs.main_isolated_mass_shells_of S (torus_state_count_proof S.shells.torus) b hb

/-- Theorem 1.1(c): The connected spin covariance `C_X(r)` in Euclidean space satisfies
`C_X(r) = (Z / (4π r)) e^{-m r} + O(e^{-(m + ε) r} / r)` as `r → ∞` with positive residue
`Z = σ({m}) > 0` and some `ε > 0`. -/
theorem main_spin_covariance_asymptotic
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem DenseSub FockSpace PhysSpace) :
    0 < (S.spinMeasure {S.shells.torus.traceSys.m}).toReal ∧
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
      ∀ r : ℝ, 1 ≤ r →
        |S.spinCov r - (S.spinMeasure {S.shells.torus.traceSys.m}).toReal *
          yukawaKernel r S.shells.torus.traceSys.m| ≤
          C * (Real.exp (-(S.shells.torus.traceSys.m + ε) * r) / r) :=
  Proofs.main_spin_covariance_asymptotic_of S (torus_state_count_proof S.shells.torus)

/-- Theorem 1.1(d): There exist incoming (`t → -∞`) and outgoing (`t → +∞`) connected
Poincaré-intertwining linear isometries from the symmetric Fock space over all mass shells in
`[m, 2m)` into the physical Hilbert space, agreeing with the natural map on the full vacuum and
one-particle sector (leaving asymptotic completeness and `W_in ≠ W_out` open). -/
theorem main_scattering_isometries
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem DenseSub FockSpace PhysSpace) :
    ∃ W_in W_out : FockSpace →ₗᵢ[ℂ] PhysSpace,
      (∀ ψ : DenseSub,
        Filter.Tendsto (fun t : ℝ => S.scattering.cook t ψ) Filter.atBot (nhds (W_in (S.scattering.embed ψ))) ∧
        Filter.Tendsto (fun t : ℝ => S.scattering.cook t ψ) Filter.atTop (nhds (W_out (S.scattering.embed ψ)))) ∧
      (∀ x ∈ S.scattering.VacOneSpace,
        W_in x = S.scattering.natFull x ∧ W_out x = S.scattering.natFull x) ∧
      (∀ g : S.scattering.Poincare, ∀ x : FockSpace,
        S.scattering.U_phys_act g (W_in x) = W_in (S.scattering.U_fock_act g x) ∧
        S.scattering.U_phys_act g (W_out x) = W_out (S.scattering.U_fock_act g x)) :=
  Proofs.main_scattering_isometries_proof S

/-- Theorem 1.1(e): The two-particle continuum generated by pairs of lightest particles of mass
`m` is continuous (atomless, derived from absolute continuity) and has exact invariant mass
spectral support `[2m, ∞)`, including the threshold endpoint `2m`. -/
theorem main_two_particle_continuum
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem DenseSub FockSpace PhysSpace) :
    measureSupport S.scattering.twoParticleMassMeasure = Set.Ici (2 * S.shells.torus.traceSys.m) ∧
    (∀ M : ℝ, S.scattering.twoParticleMassMeasure {M} = 0) :=
  Proofs.main_two_particle_continuum_proof S

/-! ### Section 2: Bulk scaling limit and spectral gap (Theorem 2.1) -/

/-- Theorem 2.1: Convergence in law and joint Schwartz moments to a single non-Gaussian,
Euclidean-invariant, positive-time reflection-positive field `X` with constant (translation-
invariant) mean, exponential proxy (2.1) with `1/2 < Δ < 3/4`, variance bound (2.2), contraction
of positive time translations, unique vacuum (constants form the entire vacuum space), positive
finite gap `m = inf spec(H|_{Ω^⊥})`, and equality of `m` with the lower edge of centered linear
positive-time smears. -/
theorem bulk_scaling_limit (B : BulkScalingSystem) :
    (∃ X : B.LimitLaw,
      (∀ f : B.Test,
        Filter.Tendsto (fun R => B.charFn_R R f) Filter.atTop (nhds (B.lawCharFn X f)) ∧
        ∀ g : B.Eucl, B.lawCharFn X (B.act g f) = B.lawCharFn X f) ∧
      (∀ (j : ℕ) (fs : Fin j → B.Test),
        Filter.Tendsto (fun R => B.jointMom_R R j fs) Filter.atTop (nhds (B.lawMom X j fs)) ∧
        ∀ g : B.Eucl, B.lawMom X j (fun i => B.act g (fs i)) = B.lawMom X j fs) ∧
      (∀ a : ℝ × ℝ × ℝ, ∀ f : B.Test, B.meanLaw X (B.act (B.translate a) f) = B.meanLaw X f) ∧
      (∃ f : B.Test, B.fourthCumulantLaw X f ≠ 0)) ∧
    (∀ v : B.ReflSpace, B.isPosTime v → 0 ≤ B.pair 0 v v) ∧
    (1 / 2 < B.delta ∧ B.delta < 3 / 4) ∧
    (∀ f : B.Test, B.logLaplace_lim f ≤ B.C_proxy * B.proxyKernelInt f) ∧
    (∀ f : B.Test, B.var_lim f ≤ B.C_var * (B.l2Norm f) ^ 2) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ v : B.ReflSpace, B.pair t v v ≤ B.pair 0 v v) ∧
    (∀ v : B.ReflSpace,
      (∀ t : ℝ, 0 ≤ t → B.pair t v v = B.pair 0 v v) →
      B.pair 0 (B.centeredPart v) (B.centeredPart v) = 0) ∧
    0 < B.spectralLowerEdge B.centered ∧
    (∃ Λ : ℝ, 0 < Λ ∧ B.spectralLowerEdge B.centered ≤ Λ) ∧
    B.spectralLowerEdge B.centered =
      B.spectralLowerEdge (fun v => B.centered v ∧ B.isLinear v) :=
  Proofs.bulk_scaling_limit_proof B

/-! ### Section 3: Uniform comparison with a distant boundary (Theorem 3.1) -/

/-- Theorem 3.1: For fixed `b > 0` and `0 < ν < m`, there exist uniform `C > 0`, `R₀`, `d₀`
independent of sets such that for all `R ≥ R₀`, real `d ≥ d₀`, every admissible geometry `(B, U)`
(including infinite exteriors `U`), every event `A` on `B`, and every measurable event `D` on `U`
with positive probabilities, `P_R(A ∩ D) > 0` and
`|log(P_R(A ∩ D) / (P_R(A) P_R(D)))| ≤ C e^{-ν d}`. -/
theorem exterior_boundary_comparison (E : ExteriorComparisonSystem) :
    ∃ C : ℝ, ∃ R0 : ℕ, ∃ d0 : ℝ, 0 < C ∧
      ∀ (R : ℕ) (d : ℝ), R0 ≤ R → d0 ≤ d →
        ∀ (g : E.Geom R d) (A D : Set (E.Ω R)),
          A ∈ E.EventB R d g →
          @MeasurableSet (E.Ω R) (MeasurableSpace.generateFrom (E.FinCylU R d g)) D →
          0 < (E.prob R A).toReal → 0 < (E.prob R D).toReal →
          0 < (E.prob R (A ∩ D)).toReal ∧
          |Real.log ((E.prob R (A ∩ D)).toReal /
            ((E.prob R A).toReal * (E.prob R D).toReal))| ≤
            C * Real.exp (-E.ν * d) :=
  Proofs.exterior_boundary_comparison_proof E

/-! ### Section 4: Counting states on a spatial two-torus (Theorem 4.1, Lemmas 4.2–4.4) -/

/-- Theorem 4.1: For each `0 < y < 2m` there are `C_y, R_y, w_y` such that
`N_{R, w}(y) ≤ C_y w²` for all `R ≥ R_y` and dyadic `w = 2^j ≥ w_y`, counting eigenvalues with
multiplicity including the simple vacuum at `0`. -/
theorem torus_state_count (T : TorusCountSystem) (y : ℝ)
    (hy0 : 0 < y) (hy2m : y < 2 * T.traceSys.m) :
    ∃ C_y : ℝ, ∃ R_y w_y : ℕ, 0 < C_y ∧
      ∀ R j : ℕ, R_y ≤ R → w_y ≤ 2 ^ j →
        ((T.traceSys.spec R (2 ^ j) (2 ^ j)).eigCount y : ℝ) ≤ C_y * ((2 ^ j : ℕ) : ℝ) ^ 2 :=
  torus_state_count_proof T y hy0 hy2m

/-- Lemma 4.2: On both the square cylinder and the fully periodic cube of width `w`, bounded
observables lifting to a box of coordinate spans at most `2w / 3` satisfy
`|E_cyl G - E_bulk G| ≤ C e^{-cw} ‖G‖_∞` and `|E_cube G - E_bulk G| ≤ C e^{-cw} ‖G‖_∞`
for all sufficiently large `R` and `w`. -/
theorem cylinder_bulk_comparison (S : CylinderBulkCompareSystem) :
    ∃ C c : ℝ, ∃ R0 w0 : ℕ, 0 < C ∧ 0 < c ∧
      ∀ R w : ℕ, R0 ≤ R → w0 ≤ w → ∀ G : S.Obs, S.AdmissibleSpan w G →
        |S.expCyl R w G - S.expBulk R G| ≤ C * Real.exp (-c * (w : ℝ)) * S.normInf G ∧
        |S.expCube R w G - S.expBulk R G| ≤ C * Real.exp (-c * (w : ℝ)) * S.normInf G :=
  cylinder_bulk_comparison_proof S

/-- Lemma 4.3: For sufficiently large fixed `K` and `l_w = ⌈K log w⌉`, for all sufficiently large
`w, R` and all integers `l_w ≤ w₁, w₂ ≤ 2w`, `0 ≤ R_{w₁, w₂}(t) - 1 ≤ e^{-ct}` for all `t ≥ l_w`. -/
theorem cylinder_trace_bound (S : CylinderTraceSystem) :
    ∃ K : ℕ, ∃ c : ℝ, ∃ w0 R0 : ℕ, 1 ≤ K ∧ 0 < c ∧
      ∀ w R w1 w2 : ℕ, w0 ≤ w → R0 ≤ R →
        let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
        lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
        ∀ t : ℝ, (lw : ℝ) ≤ t →
          0 ≤ (S.spec R w1 w2).traceAt t - 1 ∧
          (S.spec R w1 w2).traceAt t - 1 ≤ Real.exp (-c * t) :=
  cylinder_trace_bound_proof S

/-- Lemma 4.4: For every `0 < γ < m`, all positive eigenvalues of `H_{R, w}` are at least `γ`
when `R` and `w` are sufficiently large. -/
theorem cylinder_sharp_gap (S : CylinderGapSystem) (γ : ℝ) (hγ0 : 0 < γ) (hγm : γ < S.m) :
    ∃ R0 w0 : ℕ, ∀ R w : ℕ, R0 ≤ R → w0 ≤ w →
      (S.spec R w).HasGapAtLeast γ :=
  cylinder_sharp_gap_proof S γ hγ0 hγm

/-! ### Section 5: Spectral finiteness and Haag–Ruelle scattering
    (Lemma 5.1 / public Lemma 5.2; Prop. 5.2 / public Prop. 5.3; Prop. 5.3 / public Prop. 5.4) -/

/-- Lemma 5.1 (public Lemma 5.2): For `m ≤ b < y₀ < 2m` and `a > 0` with `b² + 2a² < y₀²`,
unless the `[m, b]` representation consists of finitely many mass shells of finite multiplicity,
for every `n` there exist `n` flat-packet unit vectors supported on `[-a, a]²` with energy at most
`y₀` whose spatial translates by `(π / a) ℤ²` are pairwise orthonormal. -/
theorem flat_packets_orthonormal_translates (S : SpectralFiberSystem)
    (y0 a : ℝ) (hby0 : S.b < y0) (hy02m : y0 < 2 * S.m) (ha : 0 < a)
    (hsq : S.b ^ 2 + 2 * a ^ 2 < y0 ^ 2)
    (hnotfin : ¬ FiniteShellsUpTo S.massSpec S.multiplicity S.m S.b) (n : ℕ) :
    ∃ e : Fin n → S.Fiber,
      (∀ lam p1 p2 : ℝ, S.m ≤ lam → lam ≤ S.b → |p1| ≤ a → |p2| ≤ a →
        Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0) ∧
      (∀ i j : Fin n, ∀ k1 k2 l1 l2 : ℤ,
        ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
          (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
            star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
              spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) *
          S.innerK (e i) (e j) =
        if (i = j ∧ k1 = l1 ∧ k2 = l2) then 1 else 0) :=
  Proofs.flat_packets_orthonormal_translates_proof S y0 a hby0 hy02m ha hsq hnotfin n

/-- Proposition 5.2 (public Proposition 5.3): For every `b < 2m`, the full nonvacuum invariant
mass spectrum up to mass `b` consists of finitely many isolated mass shells of finite multiplicity,
and in particular there is an isolated finite-multiplicity shell at `m`. -/
theorem all_shells_below_threshold (S : AllShellsSystem) (b : ℝ)
    (hb : b < 2 * S.torus.traceSys.m) :
    FiniteShellsUpTo S.massSpec S.multiplicity S.torus.traceSys.m b ∧
    (∀ lam ∈ S.massSpec ∩ Set.Icc S.torus.traceSys.m b,
      IsolatedInMassSpec S.massSpec lam ∧ S.multiplicity lam < ⊤) ∧
    IsolatedInMassSpec S.massSpec S.torus.traceSys.m ∧
    S.multiplicity S.torus.traceSys.m < ⊤ :=
  Proofs.all_shells_below_threshold_of S (torus_state_count_proof S.torus) b hb

/-- Proposition 5.3 (public Proposition 5.4): There are incoming (`t → -∞`) and outgoing
(`t → +∞`) connected Poincaré-intertwining linear isometries from the symmetric Fock space over
`K₁ = 1_{[m, 2m)}(M) H` into `H`, matching the natural maps on the full vacuum and one-particle
sector; in particular the two-particle continuum is continuous and has exact invariant mass
support `[2m, ∞)`. -/
theorem haag_ruelle_scattering
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : HaagRuelleSystem DenseSub FockSpace PhysSpace) :
    (∃ W_in W_out : FockSpace →ₗᵢ[ℂ] PhysSpace,
      (∀ ψ : DenseSub,
        Filter.Tendsto (fun t : ℝ => S.cook t ψ) Filter.atBot (nhds (W_in (S.embed ψ))) ∧
        Filter.Tendsto (fun t : ℝ => S.cook t ψ) Filter.atTop (nhds (W_out (S.embed ψ)))) ∧
      (∀ x ∈ S.VacOneSpace, W_in x = S.natFull x ∧ W_out x = S.natFull x) ∧
      (∀ g : S.Poincare, ∀ x : FockSpace,
        S.U_phys_act g (W_in x) = W_in (S.U_fock_act g x) ∧
        S.U_phys_act g (W_out x) = W_out (S.U_fock_act g x))) ∧
    measureSupport S.twoParticleMassMeasure = Set.Ici (2 * S.m) ∧
    (∀ M : ℝ, S.twoParticleMassMeasure {M} = 0) :=
  Proofs.haag_ruelle_scattering_proof S

/-! ### Unconditional Core Mathematical Deductions (PROVED from Mathlib alone) -/

/-- Section 2.2 (uniform cutoff convergence): if `‖a R - b R M‖ ≤ e M` uniformly in `R` with
`e M → 0` and `b R M → L M` as `R → ∞` for each `M`, then `a R` converges to a limit as `R → ∞`. -/
theorem cutoff_diagonal_limit (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ) (L : ℕ → ℂ) (e : ℕ → ℝ)
    (he : Filter.Tendsto e Filter.atTop (nhds 0))
    (hcut : ∀ R M : ℕ, ‖a R - b R M‖ ≤ e M)
    (hlim : ∀ M : ℕ, Filter.Tendsto (fun R => b R M) Filter.atTop (nhds (L M))) :
    ∃ z : ℂ, Filter.Tendsto a Filter.atTop (nhds z) :=
  Proofs.cutoff_diagonal_limit a b L e he hcut hlim

/-- Section 2.3 (Lipschitz association majorant): if `L_F ± F` and `L_G ± G` have nonnegative
bilinear covariances, then `|Cov(F, G)| ≤ Cov(L_F, L_G)`. -/
theorem lipschitz_cov_majorant_bound (covFF covFL covLF covLL : ℝ)
    (h1 : 0 ≤ covLL + covLF + covFL + covFF)
    (h2 : 0 ≤ covLL - covLF - covFL + covFF)
    (h3 : 0 ≤ covLL + covLF - covFL - covFF)
    (h4 : 0 ≤ covLL - covLF + covFL - covFF) :
    |covFF| ≤ covLL :=
  Proofs.lipschitz_cov_majorant_bound covFF covFL covLF covLL h1 h2 h3 h4

/-- Section 2.3 (reflection Cauchy–Schwarz contraction): any nonnegative function `f : ℝ → ℝ`
bounded above by `M` and satisfying `f(t)² ≤ f(0) f(2t)` for all `t ≥ 0` satisfies `f(t) ≤ f(0)`. -/
theorem reflection_cs_contraction (f : ℝ → ℝ) (M : ℝ)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    (hbound : ∀ t : ℝ, 0 ≤ t → f t ≤ M)
    (hcs : ∀ t : ℝ, 0 ≤ t → (f t) ^ 2 ≤ f 0 * f (2 * t))
    (t : ℝ) (ht : 0 ≤ t) :
    f t ≤ f 0 :=
  Proofs.reflection_cs_contraction f M hnonneg hbound hcs t ht

/-- Section 3.2 (coupled two-scale decay iteration): if `0 ≤ P(s)` is bounded by `P₀` on `[1/2, 1)`
and satisfies `P(s) ≤ (1/2) P(s - q) + C e^{-ms}` for `s ≥ 1` with `0 < q < 1/2` and `e^{mq} < 2`,
then `P(s) ≤ (P₀ e^m + C / (1 - e^{mq} / 2)) e^{-ms}` for all `s ≥ 1/2`. -/
theorem two_scale_decay_iteration (P : ℝ → ℝ) (m q P0 C : ℝ)
    (hm : 0 < m) (hq0 : 0 < q) (hq_half : q < 1 / 2) (hq_exp : Real.exp (m * q) < 2)
    (hP0 : 0 ≤ P0) (hC : 0 ≤ C)
    (hnonneg : ∀ s : ℝ, 0 ≤ P s)
    (hbase : ∀ s : ℝ, 1 / 2 ≤ s → s < 1 → P s ≤ P0)
    (hstep : ∀ s : ℝ, 1 ≤ s → P s ≤ (1 / 2) * P (s - q) + C * Real.exp (-m * s)) :
    ∀ s : ℝ, 1 / 2 ≤ s →
      P s ≤ (P0 * Real.exp m + C / (1 - Real.exp (m * q) / 2)) * Real.exp (-m * s) :=
  Proofs.two_scale_decay_iteration P m q P0 C hm hq0 hq_half hq_exp hP0 hC hnonneg hbase hstep

/-- Section 3.3 (two-shell exponential propagation): for `0 < ν < m`, `0 < ρ`, `ν(1 + 2ρ) < m`,
and any `C_shell > 0`, `C_P ≥ 0`, there exists an integer shell scale `s ≥ 1` such that
`C_shell * s^6 * (C_P * e^{-ms}) < e^{-ν (1 + 2ρ) s}`. -/
theorem two_shell_iter_decay (m ν ρ C_shell C_P : ℝ)
    (hν0 : 0 < ν) (hρ0 : 0 < ρ) (hνρ : ν * (1 + 2 * ρ) < m)
    (hCs : 0 < C_shell) (hCP : 0 ≤ C_P) :
    ∃ s : ℕ, 1 ≤ s ∧
      C_shell * (s : ℝ) ^ 6 * (C_P * Real.exp (-m * (s : ℝ))) <
        Real.exp (-ν * (1 + 2 * ρ) * (s : ℝ)) :=
  Proofs.two_shell_iter_decay m ν ρ C_shell C_P hν0 hρ0 hνρ hCs hCP

/-- Section 3.3 (odds monotonicity to event independence): for any strictly positive finite joint
law `μ` on `ι × κ` with `OddsMonotone`, if the extremal log-odds ratio variation across `i ∈ ι`
is at most `δ ≥ 0`, then for all nonempty events `A ⊆ ι` and `D ⊆ κ`,
`|log(P(A × D) / (P(A) P(D)))| ≤ 2 δ`. -/
theorem odds_mono_event_log_ratio {ι κ : Type*} [Fintype ι] [Fintype κ] [LE ι] [LE κ]
    (μ : FiniteJointDist ι κ) (botI : ι) (botK topK : κ)
    (hbotI : ∀ i : ι, botI ≤ i) (hbotK : ∀ j : κ, botK ≤ j) (htopK : ∀ j : κ, j ≤ topK)
    (hmono : μ.OddsMonotone) (δ : ℝ) (hδ : 0 ≤ δ)
    (hext : ∀ i : ι,
      |Real.log (μ.p i topK / μ.p i botK) - Real.log (μ.p botI topK / μ.p botI botK)| ≤ δ)
    (A : Finset ι) (D : Finset κ) (hA : A.Nonempty) (hD : D.Nonempty) :
    |Real.log (μ.jointProb A D / (μ.margA A * μ.margB D))| ≤ 2 * δ :=
  Proofs.odds_mono_event_log_ratio μ botI botK topK hbotI hbotK htopK hmono δ hδ hext A D hA hD

/-- Section 3.3 (Halmos monotone class theorem): every monotone class `ℳ` containing an algebra
of sets `𝒜` contains the entire generated `σ`-algebra `MeasurableSpace.generateFrom 𝒜`. -/
theorem monotone_class_theorem {α : Type*} (𝒜 ℳ : Set (Set α))
    (hAlg : IsSetAlgebra 𝒜) (hMono : IsMonotoneClass ℳ) (hsub : 𝒜 ⊆ ℳ) :
    ∀ s : Set α, @MeasurableSet α (MeasurableSpace.generateFrom 𝒜) s → s ∈ ℳ :=
  Proofs.monotone_class_theorem 𝒜 ℳ hAlg hMono hsub

/-- Section 4.3 (transfer trace power tail): for a finite positive-energy transfer spectrum `S`
and `0 < l ≤ t`, `0 ≤ S.traceAt t - 1 ≤ (S.traceAt l - 1) ^ (t / l)`. -/
theorem transfer_trace_power_tail {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM)
    (l t : ℝ) (hl : 0 < l) (hlt : l ≤ t) :
    0 ≤ S.traceAt t - 1 ∧
    S.traceAt t - 1 ≤ (S.traceAt l - 1) ^ (t / l) :=
  transfer_trace_power_tail_proof S l t hl hlt

/-- Section 4.4 (exact 2D period-doubling identity): eliminating the linear Perron term from
`Z(2w, w₂, t) / Z(w, w₂, t)²` via permutation symmetry gives
`D_{w₂}(t) = B_{w₂}(t) + (t / w) (D_{w₂}(w) - B_{w₂}(w))`. -/
theorem doubling_log_trace_identity (R w w2 t : ℕ)
    (hR : 0 < R) (hw : 0 < w) (ht : 0 < t)
    (lam2w lamw lam_t lam_w : ℝ) (hlam1 : 0 < lam2w) (hlam2 : 0 < lamw)
    (hlam3 : 0 < lam_t) (hlam4 : 0 < lam_w)
    (R2wt Rwt R2ww Rww B2wt Bwt B2ww Bww : ℝ)
    (hR1 : 0 < R2wt) (hR2 : 0 < Rwt) (hR3 : 0 < R2ww) (hR4 : 0 < Rww)
    (hB1 : 0 < B2wt) (hB2 : 0 < Bwt) (hB3 : 0 < B2ww) (hB4 : 0 < Bww)
    (hZ1 : lam2w ^ (R * t) * R2wt = lam_t ^ (R * (2 * w)) * B2wt)
    (hZ2 : lamw ^ (R * t) * Rwt = lam_t ^ (R * w) * Bwt)
    (hZ3 : lam2w ^ (R * w) * R2ww = lam_w ^ (R * (2 * w)) * B2ww)
    (hZ4 : lamw ^ (R * w) * Rww = lam_w ^ (R * w) * Bww) :
    (Real.log R2wt - 2 * Real.log Rwt) =
      (Real.log B2wt - 2 * Real.log Bwt) +
        ((t : ℝ) / (w : ℝ)) *
          ((Real.log R2ww - 2 * Real.log Rww) - (Real.log B2ww - 2 * Real.log Bww)) :=
  doubling_log_trace_identity_proof R w w2 t hR hw ht lam2w lamw lam_t lam_w
    hlam1 hlam2 hlam3 hlam4 R2wt Rwt R2ww Rww B2wt Bwt B2ww Bww
    hR1 hR2 hR3 hR4 hB1 hB2 hB3 hB4 hZ1 hZ2 hZ3 hZ4

/-- Section 4.4 (quartic trace comparison): if `1 ≤ R₁, R₂ ≤ 2` and `|log R₂ - 4 log R₁| ≤ η`,
then `|R₂ - R₁⁴| ≤ 16 * (Real.exp η - 1)`. -/
theorem quartic_trace_diff_bound (R1 R2 η : ℝ)
    (h1 : 1 ≤ R1) (h1u : R1 ≤ 2) (h2 : 1 ≤ R2) (h2u : R2 ≤ 2)
    (hη : 0 ≤ η) (hlog : |Real.log R2 - 4 * Real.log R1| ≤ η) :
    |R2 - R1 ^ 4| ≤ 16 * (Real.exp η - 1) :=
  quartic_trace_diff_bound_proof R1 R2 η h1 h1u h2 h2u hη hlog

/-- Section 4.4 (binomial filter bounds & coefficient `ℓ¹` sum): for `0 ≤ x ≤ 1`,
`0 ≤ binomFilter D j0 x ≤ 1`, and the sum of absolute monomial expansion weights
`∑_{j = j₀}^D C(D, j) 2^{D - j}` is at most `3^D`. -/
theorem binom_filter_basic_bounds (D j0 : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binomFilter D j0 x ∧
    binomFilter D j0 x ≤ 1 ∧
    (∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * (2 : ℝ) ^ (D - j)) ≤ (3 : ℝ) ^ D :=
  binom_filter_basic_bounds_proof D j0 x hx0 hx1

/-- Section 4.4 (binomial filter Hoeffding tails): for `0 ≤ x ≤ 1`,
- lower tail: if `j₀ ≤ D * x`, then `1 - binomFilter D j0 x ≤ exp(-2 (D x - j₀)² / D)`;
- upper tail with `l` forced successes: if `l < D`, `l ≤ j₀ ≤ D`, and `(D - l) x ≤ j₀ - l`, then
  `binomFilter D j0 x ≤ C(D, l) x^l exp(-2 ((j₀ - l) - (D - l) x)² / (D - l))`. -/
theorem binom_filter_hoeffding_tails (D j0 l : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (0 < D → (j0 : ℝ) ≤ (D : ℝ) * x →
      1 - binomFilter D j0 x ≤ Real.exp (-2 * ((D : ℝ) * x - (j0 : ℝ)) ^ 2 / (D : ℝ))) ∧
    (l < D → l ≤ j0 → j0 ≤ D → ((D - l : ℕ) : ℝ) * x ≤ ((j0 - l : ℕ) : ℝ) →
      binomFilter D j0 x ≤
        (Nat.choose D l : ℝ) * x ^ l *
          Real.exp (-2 * (((j0 - l : ℕ) : ℝ) - ((D - l : ℕ) : ℝ) * x) ^ 2 / ((D - l : ℕ) : ℝ))) :=
  binom_filter_hoeffding_tails_proof D j0 l x hx0 hx1

/-- Section 4.4 (quadruple nonvacuum counting): if every excited eigenvalue of `S` is at least
`γ > 0` and `z < 2 * γ`, then the number of ordered quadruples `(i₁, i₂, i₃, i₄)` with
`E(i₁) + E(i₂) + E(i₃) + E(i₄) ≤ z` is at most `4 * S.eigCount z`. -/
theorem quadruple_nonvacuum_count {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM)
    (γ z : ℝ) (hγ : 0 < γ) (hz : z < 2 * γ) (hgap : S.HasGapAtLeast γ) :
    letI := Classical.decPred (fun q : Fin M × Fin M × Fin M × Fin M =>
      S.E q.1 + S.E q.2.1 + S.E q.2.2.1 + S.E q.2.2.2 ≤ z)
    (Finset.univ.filter (fun q : Fin M × Fin M × Fin M × Fin M =>
      S.E q.1 + S.E q.2.1 + S.E q.2.2.1 + S.E q.2.2.2 ≤ z)).card ≤ 4 * S.eigCount z :=
  quadruple_nonvacuum_count_proof S γ z hγ hz hgap

/-- Section 4.4 (dyadic state-count iteration): if `N(k, z)` is nondecreasing in `z`,
`N(k + 1, z) ≤ 4 * (1 + ε k) * N(k, z + b k)` for all `k` and `z ≤ y₁ - b k`, with summable
shifts `∑ b(k) ≤ y₁ - y` and summable errors `∑ ε(k) ≤ E_tot`, then
`N(j, y) ≤ 4^j * Real.exp E_tot * N(0, y₁)` for all `j : ℕ`. -/
theorem dyadic_count_iteration (N : ℕ → ℝ → ℝ) (b ε : ℕ → ℝ) (y y1 E_tot : ℝ)
    (hN_nonneg : ∀ k z, 0 ≤ N k z)
    (hN_mono : ∀ k z1 z2, z1 ≤ z2 → N k z1 ≤ N k z2)
    (hb_nonneg : ∀ k, 0 ≤ b k)
    (hε_nonneg : ∀ k, 0 ≤ ε k)
    (hb_sum : ∀ j : ℕ, (∑ k ∈ Finset.range j, b k) ≤ y1 - y)
    (hε_sum : ∀ j : ℕ, (∑ k ∈ Finset.range j, ε k) ≤ E_tot)
    (hstep : ∀ k : ℕ, ∀ z : ℝ, y ≤ z → z + b k ≤ y1 →
      N (k + 1) z ≤ 4 * (1 + ε k) * N k (z + b k)) :
    ∀ j : ℕ, N j y ≤ (4 : ℝ) ^ j * Real.exp E_tot * N 0 y1 :=
  dyadic_count_iteration_proof N b ε y y1 E_tot hN_nonneg hN_mono hb_nonneg hε_nonneg hb_sum hε_sum hstep

/-- Section 5.1 (linear-growth factorial bound): for every `C > 0` there exists `C₁ > 0` such that
`(C √(j + 1))^j ≤ C₁^j (j!)^{1/2}` for all `j : ℕ`. -/
theorem linear_growth_factorial_bound (C : ℝ) (hC : 0 < C) :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ j : ℕ, (C * Real.sqrt ((j : ℝ) + 1)) ^ j ≤ C1 ^ j * Real.sqrt (Nat.factorial j : ℝ) :=
  Proofs.linear_growth_factorial_bound C hC

/-- Section 5.2 (2D Fourier plane-wave orthogonality on `[-a, a]²`): for `a > 0` and integer
lattice indices `k₁, k₂, l₁, l₂ ∈ ℤ`,
`(1 / (4 a²)) ∫_{-a}^a ∫_{-a}^a conj(e^{-i (π/a) k · p}) e^{-i (π/a) l · p} dp₂ dp₁ = δ_{k, l}`. -/
theorem spatial_fourier_orthonormal_square (a : ℝ) (ha : 0 < a) (k1 k2 l1 l2 : ℤ) :
    ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
      (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
        star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
          spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) =
    if (k1 = l1 ∧ k2 = l2) then 1 else 0 :=
  Proofs.spatial_fourier_orthonormal_square a ha k1 k2 l1 l2

/-- Section 5.2 (trace-norm sampling contradiction): if `C_y w² ≥ n * ⌊a w / (4π)⌋² * δ` holds
for arbitrarily large dyadic `w = 2^j` with `a > 0`, `δ > 0`, `C_y > 0`, then no such family can
hold for all `n ≥ 1`. -/
theorem sampling_rank_contradiction (C_y a δ : ℝ) (hCy : 0 < C_y) (ha : 0 < a) (hδ : 0 < δ)
    (h : ∀ n : ℕ, 1 ≤ n → ∃ w_s : ℕ, ∀ j : ℕ, w_s ≤ 2 ^ j →
      (n : ℝ) * ((Nat.floor (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi)) : ℕ) : ℝ) ^ 2 * δ ≤
        C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) :
    False :=
  Proofs.sampling_rank_contradiction C_y a δ hCy ha hδ h

/-- Section 5.3 (Yukawa polar Laplace integral): for `r > 0` and `λ > 0`, the radial integral
`∫_{0}^{∞} ρ exp(-r √(λ² + ρ²)) / (4π √(λ² + ρ²)) dρ = exp(-r λ) / (4π r)`. -/
theorem yukawa_radial_laplace_integral (r lam : ℝ) (hr : 0 < r) (hlam : 0 < lam) :
    (∫ ρ in Set.Ioi (0 : ℝ),
      ρ * Real.exp (-r * Real.sqrt (lam ^ 2 + ρ ^ 2)) /
        (4 * Real.pi * Real.sqrt (lam ^ 2 + ρ ^ 2))) =
    yukawaKernel r lam :=
  Proofs.yukawa_radial_laplace_integral r lam hr hlam

/-- Section 5.4 (Wightman null-space left ideal): for any positive functional `W` on a `*-ring`
satisfying Cauchy–Schwarz, `W(a* a) = 0` implies `W((c a)* (c a)) = 0`. -/
theorem wightman_null_left_ideal {A : Type*} [Ring A] [StarRing A]
    (F : PositiveStarFunctional A) (a c : A) (ha : F.W (star a * a) = 0) :
    F.W (star (c * a) * (c * a)) = 0 :=
  Proofs.wightman_null_left_ideal F a c ha

/-- Section 5.4 (Minkowski reverse Cauchy–Schwarz): for future timelike vectors `k, l ∈ ℝ^{1, 2}`,
`(k - l)² ≤ (√(k²) - √(l²))²`. -/
theorem minkowski_reverse_cauchy_schwarz (k l : MinkowskiVec)
    (hk : k.IsFutureTimelike) (hl : l.IsFutureTimelike) :
    (k.sub l).normSq ≤ (Real.sqrt k.normSq - Real.sqrt l.normSq) ^ 2 :=
  Proofs.minkowski_reverse_cauchy_schwarz k l hk hl

/-- Section 5.4 (Lorentz linear-interpolation spacelike separation): for unit future timelike
vectors `u, v` with `u · v = cosh d` (`d > 0`) and positive scales `a₀, b₀, a₁, b₁ > 0`, if
`a₀ u - b₀ v` and `a₁ u - b₁ v` are spacelike, then every convex combination
`((1 - s) a₀ + s a₁) u - ((1 - s) b₀ + s b₁) v` (`s ∈ [0, 1]`) is spacelike. -/
theorem lorentz_interp_spacelike (u v : MinkowskiVec) (d a0 b0 a1 b1 s : ℝ)
    (hu : u.IsUnitFuture) (hv : v.IsUnitFuture) (hd : 0 < d) (hdot : u.dot v = Real.cosh d)
    (ha0 : 0 < a0) (hb0 : 0 < b0) (ha1 : 0 < a1) (hb1 : 0 < b1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h0 : ((u.smul a0).sub (v.smul b0)).IsSpacelike)
    (h1 : ((u.smul a1).sub (v.smul b1)).IsSpacelike) :
    ((u.smul ((1 - s) * a0 + s * a1)).sub (v.smul ((1 - s) * b0 + s * b1))).IsSpacelike :=
  Proofs.lorentz_interp_spacelike u v d a0 b0 a1 b1 s hu hv hd hdot ha0 hb0 ha1 hb1 hs0 hs1 h0 h1

/-- Section 5.4 (two-particle invariant mass threshold `[2m, ∞)`): for `m > 0`, any pair of
on-shell future momenta of mass `m` has sum invariant mass at least `2m`, every `M ≥ 2m` is
attained by a pair of opposite-momentum on-shell particles, and every `M > 2m` is attained by a
distinct-velocity opposite-momentum pair. -/
theorem two_particle_mass_support (m : ℝ) (hm : 0 < m) :
    (∀ k1 k2 : MinkowskiVec,
      k1.OnMassShell m → k2.OnMassShell m →
      2 * m ≤ Real.sqrt (k1.add k2).normSq) ∧
    (∀ M : ℝ, 2 * m ≤ M →
      ∃ p1 p2 : ℝ × ℝ, twoParticleInvMass m (p1, p2) = M ∧ (2 * m < M → p1 ≠ p2)) :=
  Proofs.two_particle_mass_support m hm

end IsingStableParticles
