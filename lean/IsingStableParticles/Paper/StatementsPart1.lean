-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs
public import IsingStableParticles.Defs.Wave3Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
import IsingStableParticles.Proofs.BulkExteriorCore
import IsingStableParticles.Proofs.BulkExterior
import IsingStableParticles.Proofs.FiniteIsing
import IsingStableParticles.Proofs.TorusTransfer
import IsingStableParticles.Proofs.TorusCountingCore
import IsingStableParticles.Proofs.TorusCounting
import IsingStableParticles.Proofs.SpectralScatteringCore
import IsingStableParticles.Proofs.SpectralApplication
import IsingStableParticles.Proofs.SpectralScattering
import IsingStableParticles.Proofs.Wave2FiniteIsingBridge
import IsingStableParticles.Proofs.Wave2Spectral
import IsingStableParticles.Proofs.Wave2Bridges
import IsingStableParticles.Proofs.Wave3RowTransfer
import IsingStableParticles.Proofs.Wave3PrefixAndUnification
import IsingStableParticles.Proofs.Wave3Unification
import IsingStableParticles.Proofs.Wave3SpectralAndIsing
import IsingStableParticles.Proofs.Wave4BulkAndKL
import IsingStableParticles.Proofs.Wave4ScatteringAndOS
import IsingStableParticles.Proofs.Wave4MainClosures
import IsingStableParticles.Proofs.Wave5HyperboloidAndGNS
import IsingStableParticles.Proofs.Wave5TorusRPAndMainBridge
import IsingStableParticles.Proofs.Wave6LocalDiagSamplingAndMainV2
import IsingStableParticles.Proofs.Wave6WickDescentAndResolvent
import IsingStableParticles.Proofs.Wave7SamplingAndGaussianBridge
import IsingStableParticles.Proofs.Wave7TorusSymmetryAndTwoShellChain
import IsingStableParticles.Proofs.Wave7PoincareMassShellAndMainV3
import IsingStableParticles.Proofs.Wave7OSHamiltonianGenerator
import IsingStableParticles.Proofs.Wave7UnifiedMainV3
import IsingStableParticles.Proofs.Wave8TorusBoxGridGeometry
import IsingStableParticles.Proofs.Wave8KLShellDisintegration
import IsingStableParticles.Proofs.Wave8Lemma42SamplingAndIBPCook
import IsingStableParticles.Proofs.Wave8Group3ReindexAndHuangRatio
import IsingStableParticles.Proofs.Wave8Group5SlabSumAndCompactTransfer
import IsingStableParticles.Proofs.Wave8Lemma42ConcentricCubes
import IsingStableParticles.Proofs.Wave9Group1TiltCutoffMomentsAndBulk
import IsingStableParticles.Proofs.Wave9Group2UVJAndExhaustion
import IsingStableParticles.Proofs.Wave8UnifiedMainV4
import IsingStableParticles.Proofs.Wave9SingleCutCylinderBoundary
import IsingStableParticles.Proofs.Wave9Group1DeepReduction
import IsingStableParticles.Proofs.Wave9FreeCubeTorusIso
import IsingStableParticles.Proofs.Wave9Group2GeneralBAndFiniteTree
import IsingStableParticles.Proofs.Wave9Group2GeneralBTheorem31
import IsingStableParticles.Proofs.Wave9Group8NonStationaryPhaseIBPChain
import IsingStableParticles.Proofs.Wave9Group8PolyIBP
import IsingStableParticles.Proofs.Wave9PieceABulkMatch
import IsingStableParticles.Proofs.Wave9PieceCConcentricCubes
import IsingStableParticles.Proofs.Wave9PieceDGroups34Closing
import IsingStableParticles.Proofs.Wave9Group2UVRecurrenceAndLimsup
import IsingStableParticles.Proofs.Wave9Group2SmoothTailAndShells
import IsingStableParticles.Proofs.Wave9Group2FieldInterpLocalTest
import IsingStableParticles.Proofs.Wave9Group2ShellBoundsAndMuRecurrence
import IsingStableParticles.Proofs.Wave9Group1BulkUniqueness
import IsingStableParticles.Proofs.Wave9Group2LocalTestFToF

import IsingStableParticles.Proofs.Wave10Group2P1Constants
import IsingStableParticles.Proofs.Wave10Group2P2MuRecurrences
import IsingStableParticles.Proofs.Wave10Group2P3JBounds
import IsingStableParticles.Proofs.Wave10Group2P4ShellStepAndTree
import IsingStableParticles.Proofs.Wave10Group2P5aLocalTest
import IsingStableParticles.Proofs.Wave10Group2P5bTreeToThm31
import IsingStableParticles.Proofs.Wave10Group2Closing
import IsingStableParticles.Proofs.Wave9Group1CharFunExpMomTilt
import IsingStableParticles.Proofs.Wave9Group1FieldConnectorAndReflectionCylinders
import IsingStableParticles.Proofs.Wave9Group1ConcreteReflectionBlock
import IsingStableParticles.Proofs.Wave10Group1Step3Smears
import IsingStableParticles.Proofs.Wave10Group1CubeRPAndCritInt
import IsingStableParticles.Proofs.Wave10Group1Step5SymmShortDist
import IsingStableParticles.Proofs.Wave10Group1QuantileApproxCharFun
import IsingStableParticles.Proofs.Wave10Group1ConnectorA
import IsingStableParticles.Proofs.Wave10Group1ConnectorB
import IsingStableParticles.Proofs.Wave10Group1ConnectorDSchwartz
import IsingStableParticles.Proofs.Wave10ConnectorE
import IsingStableParticles.Proofs.Wave10Group1Closing
import IsingStableParticles.Proofs.Wave10MasterTheoremF
import IsingStableParticles.Proofs.Wave11Step1AndLevyCont
import IsingStableParticles.Proofs.Wave11Step2MomentGrowth
import IsingStableParticles.Proofs.Wave11JaffeH1H3H4And6p
import IsingStableParticles.Proofs.Wave11Step7And13
import IsingStableParticles.Proofs.Wave11Steps7p8pNoDirectInt
import IsingStableParticles.Proofs.Wave11Step8pdMultFam
import IsingStableParticles.Proofs.Wave11Step9pFlatVectorCap
import IsingStableParticles.Proofs.Wave11Step10aMassRep
import IsingStableParticles.Proofs.Wave11Step10bcResidue
import IsingStableParticles.Proofs.Wave11Step11A
import IsingStableParticles.Proofs.Wave11Step11BC
import IsingStableParticles.Proofs.Wave11Step11D
import IsingStableParticles.Proofs.Wave11Step12Lists
import IsingStableParticles.Proofs.Wave11ScatSupport
import IsingStableParticles.Proofs.Wave11StepS123
import IsingStableParticles.Proofs.Wave11Step14BoostCov
import IsingStableParticles.Proofs.Wave11GlueG1G5
import IsingStableParticles.Proofs.Wave11GlueG6ToG14
import IsingStableParticles.Proofs.Wave11SplitRD0
import IsingStableParticles.Proofs.Wave11SplitRD1D2
import IsingStableParticles.Proofs.Wave11SplitRD3
import IsingStableParticles.Proofs.Wave11SplitRD4
import IsingStableParticles.Proofs.Wave11SplitRD5
import IsingStableParticles.Proofs.Wave11Thm21SDistLaw
import IsingStableParticles.Proofs.Wave11Step6pSurjective
import IsingStableParticles.Proofs.Wave11MasterTheoremG

@[expose] public section

namespace IsingStableParticles

open scoped BigOperators Matrix

/-! ### Main Theorem (Section 1: Theorem 1.1, parts (a)–(e)) -/

/-- Theorem 1.1(a): Along every admissible approach `seq` in either massive scaling regime of
Section 2 (thermal `β ↑ β_c` at any fixed `u ∈ ℝ` including `u = 0`, and critical magnetic
`β = β_c` at `u ≠ 0`), the limiting field `X` reconstructs a non-Gaussian local scalar Wightman
theory `W` on the shared physical reflection space `PhysSpace` with unique vacuum (constants
form the entire vacuum space) and positive finite mass gap `m`. The statement is about a given
`MainTheoremSystem`. That its predicates `IsOSReconstructionOf` and `IsGaussianWightman` mean
"local Wightman theory of `X`" and "Gaussian" is an input. -/
theorem main_wightman_theory
    {reg : Regime} {seq : RegimeSequence reg}
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem reg seq DenseSub FockSpace PhysSpace) :
    (∃ (X : S.bulk.LimitLaw) (W : ReconstructedWightmanData S.bulk.Test PhysSpace),
      (∀ f : S.bulk.Test,
        Filter.Tendsto (fun k => S.bulk.charFn_R k f) Filter.atTop (nhds (S.bulk.lawCharFn X f))) ∧
      S.IsOSReconstructionOf W X ∧ ¬ S.IsGaussianWightman W) ∧
    (∀ v : PhysSpace,
      (∀ t : ℝ, 0 ≤ t → S.bulk.pair t v v = S.bulk.pair 0 v v) →
      S.bulk.pair 0 (S.bulk.centeredPart v) (S.bulk.centeredPart v) = 0) ∧
    0 < S.bulk.spectralLowerEdge S.bulk.centered ∧
    (∃ Λ : ℝ, 0 < Λ ∧ S.bulk.spectralLowerEdge S.bulk.centered ≤ Λ) :=
  Proofs.main_wightman_theory_of S (Proofs.bulk_scaling_limit_proof S.bulk)

/-- Theorem 1.1(b): Away from the vacuum, every compact invariant mass interval `[m, b]` with
`b < 2m` contains only finitely many masses in the full nonvacuum mass spectrum, each isolated
in the mass spectrum and of finite positive fibre multiplicity (allowing accumulation at `2m`,
with no simplicity or secondary-bound-state claim). -/
theorem main_isolated_mass_shells
    {reg : Regime} {seq : RegimeSequence reg}
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem reg seq DenseSub FockSpace PhysSpace)
    (b : ℝ) (hb : b < 2 * S.shells.torus.m) :
    FiniteShellsUpTo S.shells.massSpec S.shells.multiplicity S.shells.torus.m b ∧
    (∀ lam ∈ S.shells.massSpec ∩ Set.Icc S.shells.torus.m b,
      IsolatedInMassSpec S.shells.massSpec lam ∧
      0 < S.shells.multiplicity lam ∧ S.shells.multiplicity lam < ⊤) :=
  Proofs.main_isolated_mass_shells_of S
    (fun y hy0 hy2m => torus_state_count_proof S.shells.torus y hy0 hy2m) b hb

/-- Theorem 1.1(c): The connected spin covariance `C_X(r)` in Euclidean space satisfies
`C_X(r) = (Z / (4π r)) e^{-m r} + O(e^{-(m + ε) r} / r)` as `r → ∞` with positive residue
`Z = σ({m}) > 0` and some `ε > 0` (with the missing-atom implication proved directly in Lean
from the joint energy–mass spectral measure). The statement is about a given `MainTheoremSystem`. That
its `spinCov` is the covariance of the field is an input. -/
theorem main_spin_covariance_asymptotic
    {reg : Regime} {seq : RegimeSequence reg}
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem reg seq DenseSub FockSpace PhysSpace) :
    0 < (S.spinMeasure {S.shells.torus.m}).toReal ∧
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
      ∀ r : ℝ, 1 ≤ r →
        |S.spinCov r - (S.spinMeasure {S.shells.torus.m}).toReal *
          yukawaKernel r S.shells.torus.m| ≤
          C * (Real.exp (-(S.shells.torus.m + ε) * r) / r) :=
  Proofs.main_spin_covariance_asymptotic_of S
    (fun y hy0 hy2m => torus_state_count_proof S.shells.torus y hy0 hy2m)

/-- Theorem 1.1(d): There exist incoming (`t → -∞`) and outgoing (`t → +∞`) connected
Poincaré-intertwining linear isometries from the symmetric Fock space over all mass shells in
`[m, 2m)` into the physical Hilbert space `PhysSpace`, agreeing with the natural map on the full
vacuum and one-particle sector (leaving asymptotic completeness and `W_in ≠ W_out` open). The
statement is about a given `MainTheoremSystem`. That its `FockSpace`, `VacOneSpace`, `Poincare` actions
and `cook` maps are those of the theory is an input. -/
theorem main_scattering_isometries
    {reg : Regime} {seq : RegimeSequence reg}
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem reg seq DenseSub FockSpace PhysSpace) :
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
`m` is continuous (atomless, proved in Lean from momentum-measure absolute continuity via
slice-Jacobian + Fubini) and has exact invariant mass spectral support `[2m, ∞)`, including `2m`. The
statement is about a given `MainTheoremSystem`. That its `twoParticleMomMeasure` is the momentum
distribution of two particles of mass `m` is an input. -/
theorem main_two_particle_continuum
    {reg : Regime} {seq : RegimeSequence reg}
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem reg seq DenseSub FockSpace PhysSpace) :
    measureSupport S.scattering.twoParticleMassMeasure = Set.Ici (2 * S.shells.torus.m) ∧
    (∀ M : ℝ, S.scattering.twoParticleMassMeasure {M} = 0) :=
  Proofs.main_two_particle_continuum_proof S

/-! ### Section 2: Bulk scaling limit and spectral gap (Theorem 2.1) -/

/-- Theorem 2.1: Along every admissible `RegimeSequence reg`, convergence in law and joint Schwartz
moments to a single non-Gaussian, Euclidean-invariant, positive-time reflection-positive field `X`
with constant mean, exponential proxy (2.1) with `1/2 < Δ < 3/4`, variance bound (2.2), semigroup
contraction, unique vacuum, positive finite gap `m`, and equality of `m` with the centered linear
lower edge. The statement is about a given `BulkScalingSystem`. That its `charFn_R`, `jointMom_R` and
`pair` are those of the Ising fields is an input. -/
theorem bulk_scaling_limit {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    (B : BulkScalingSystem reg seq PhysSpace) :
    (∃ X : B.LimitLaw,
      (∀ f : B.Test,
        Filter.Tendsto (fun k => B.charFn_R k f) Filter.atTop (nhds (B.lawCharFn X f)) ∧
        ∀ g : B.Eucl, B.lawCharFn X (B.act g f) = B.lawCharFn X f) ∧
      (∀ (j : ℕ) (fs : Fin j → B.Test),
        Filter.Tendsto (fun k => B.jointMom_R k j fs) Filter.atTop (nhds (B.lawMom X j fs)) ∧
        ∀ g : B.Eucl, B.lawMom X j (fun i => B.act g (fs i)) = B.lawMom X j fs) ∧
      (∀ a : ℝ × ℝ × ℝ, ∀ f : B.Test, B.meanLaw X (B.act (B.translate a) f) = B.meanLaw X f) ∧
      (∃ f : B.Test, B.fourthCumulantLaw X f ≠ 0)) ∧
    (∀ v : PhysSpace, B.isPosTime v → 0 ≤ B.pair 0 v v) ∧
    (1 / 2 < B.delta ∧ B.delta < 3 / 4) ∧
    (∀ f : B.Test, B.logLaplace_lim f ≤ B.C_proxy * B.proxyKernelInt f) ∧
    (∀ f : B.Test, B.var_lim f ≤ B.C_var * (B.l2Norm f) ^ 2) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ v : PhysSpace, B.pair t v v ≤ B.pair 0 v v) ∧
    (∀ v : PhysSpace,
      (∀ t : ℝ, 0 ≤ t → B.pair t v v = B.pair 0 v v) →
      B.pair 0 (B.centeredPart v) (B.centeredPart v) = 0) ∧
    0 < B.spectralLowerEdge B.centered ∧
    (∃ Λ : ℝ, 0 < Λ ∧ B.spectralLowerEdge B.centered ≤ Λ) ∧
    B.spectralLowerEdge B.centered =
      B.spectralLowerEdge (fun v => B.centered v ∧ B.isLinear v) :=
  Proofs.bulk_scaling_limit_proof B

/-! ### Section 3: Uniform comparison with a distant boundary (Theorem 3.1) -/

/-- Theorem 3.1: For fixed `b > 0` and `0 < ν < m`, there exist uniform `C > 0`, `k₀`, `d₀`
independent of sets such that for all `k ≥ k₀`, real `d ≥ d₀`, every admissible geometry `(B, U)`
(including infinite exteriors `U`), every event `A` on `B`, and every measurable event `D` on `U`
with positive probabilities, `P_k(A ∩ D) > 0` and
`|log(P_k(A ∩ D) / (P_k(A) P_k(D)))| ≤ C e^{-ν d}` (proved from coupled `U, V, J`, concrete
finite Ising `OddsMonotone`, Bayes' formula, and Halmos's monotone class theorem). -/
theorem exterior_boundary_comparison {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq) :
    ∃ C : ℝ, ∃ k0 : ℕ, ∃ d0 : ℝ, 0 < C ∧
      ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
        ∀ (g : E.Geom k d) (A D : Set (E.Ω k)),
          A ∈ E.EventB k d g →
          @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d g)) D →
          0 < (E.prob k A).toReal → 0 < (E.prob k D).toReal →
          0 < (E.prob k (A ∩ D)).toReal ∧
          |Real.log ((E.prob k (A ∩ D)).toReal /
            ((E.prob k A).toReal * (E.prob k D).toReal))| ≤
            C * Real.exp (-E.ν * d) :=
  Proofs.exterior_boundary_comparison_proof E

/-! ### Section 4: Counting states on a spatial two-torus (Theorem 4.1, Lemmas 4.2–4.4) -/

/-- Theorem 4.1: For each `0 < y < 2m` there are `C_y, k_y, w_y` such that the concrete 3D Ising
square-torus transfer spectrum satisfies `N_{R_k, w}(y) ≤ C_y w²` for all `k ≥ k_y` and dyadic
`w = 2^j ≥ w_y`, counting multiplicity and the simple vacuum at `0` (with 3D partition symmetry,
Lemma 4.3, and Lemma 4.4 all proved on the exact same concrete Ising spectrum). -/
theorem torus_state_count {reg : Regime} {seq : RegimeSequence reg}
    (T : TorusCountSystem reg seq) (y : ℝ)
    (hy0 : 0 < y) (hy2m : y < 2 * T.m) :
    ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
      ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
        ((T.spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
          C_y * ((2 ^ j : ℕ) : ℝ) ^ 2 :=
  torus_state_count_proof T y hy0 hy2m

/-- Lemma 4.2: On both the square cylinder and the fully periodic cube of width `w`, bounded
observables lifting to a box of coordinate spans at most `2w / 3` satisfy
`|E_cyl G - E_bulk G| ≤ C e^{-cw} ‖G‖_∞` and `|E_cube G - E_bulk G| ≤ C e^{-cw} ‖G‖_∞`
for all sufficiently large `k` and `w`. The statement is about a given `CylinderBulkCompareSystem`. That
its `expCyl`, `expCube` and `expBulk` are the Ising expectations is an input. -/
theorem cylinder_bulk_comparison {reg : Regime} {seq : RegimeSequence reg}
    (S : CylinderBulkCompareSystem reg seq) :
    ∃ C c : ℝ, ∃ k0 w0 : ℕ, 0 < C ∧ 0 < c ∧
      ∀ k w : ℕ, k0 ≤ k → w0 ≤ w → ∀ G : S.Obs, S.AdmissibleSpan w G →
        |S.expCyl k w G - S.expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * S.normInf G ∧
        |S.expCube k w G - S.expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * S.normInf G :=
  cylinder_bulk_comparison_proof S

/-- Lemma 4.3: For sufficiently large fixed `K` and `l_w = ⌈K log w⌉`, for all sufficiently large
`w, k` and all integers `l_w ≤ w₁, w₂ ≤ 2w`, the concrete 3D Ising rectangular torus trace
satisfies `0 ≤ R_{w₁, w₂}(t) - 1 ≤ e^{-ct}` for all `t ≥ l_w` (proved by summing unweighted
diagonal entries `∑_s (P^{R_k l_w}) s s = traceAt l_w`, bounding by `(1 + ε) ∑_s π s`, and
applying `transfer_trace_power_tail`). -/
theorem cylinder_trace_bound {reg : Regime} {seq : RegimeSequence reg}
    (T : TorusCountSystem reg seq) :
    ∃ K : ℕ, ∃ c : ℝ, ∃ w0 k0 : ℕ, 1 ≤ K ∧ 0 < c ∧
      ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2), w0 ≤ w → k0 ≤ k →
        let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
        lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
        ∀ t : ℝ, (lw : ℝ) ≤ t →
          0 ≤ (T.spec k w1 w2 hw1 hw2).traceAt t - 1 ∧
          (T.spec k w1 w2 hw1 hw2).traceAt t - 1 ≤ Real.exp (-c * t) :=
  cylinder_trace_bound_proof T

/-- Lemma 4.4: For every `0 < γ < m`, all positive eigenvalues of the concrete 3D Ising square
torus Hamiltonian `H_{R_k, w}` are at least `γ` when `k` and `w` are sufficiently large (proved
on the exact same `TorusCountSystem` spectrum by constructing a nonzero increasing eigenfunction
`ψ` of `P` and applying Bayes summation to the explicit `cylinder_patch_revelation_bayes` input). -/
theorem cylinder_sharp_gap {reg : Regime} {seq : RegimeSequence reg}
    (T : TorusCountSystem reg seq) (γ : ℝ) (hγ0 : 0 < γ) (hγm : γ < T.m) :
    ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
      (T.spec k w w hw hw).HasGapAtLeast γ :=
  cylinder_sharp_gap_proof T γ hγ0 hγm

/-! ### Section 5: Spectral finiteness and Haag–Ruelle scattering
 (v2 Lemma 5.2 / rev. 5.1; v2 Prop. 5.3 / rev. 5.2; v2 Prop. 5.4 / rev. 5.3) -/

/-- Lemma 5.2 (rev. Lemma 5.1): For `m ≤ b < y₀ < 2m` and `a > 0` with `b² + 2a² < y₀²`,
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

/-- Proposition 5.3 (rev. Proposition 5.2): For every `b < 2m`, the full nonvacuum invariant
mass spectrum up to mass `b` consists of finitely many isolated mass shells of finite positive
multiplicity, and in particular there is an isolated finite-positive-multiplicity shell at `m`
(proved via the `Q`-projection rank lower bound + Theorem 4.1 + `sampling_rank_contradiction`,
without assuming `m ∈ massSpec` or a lower bound for the sampling rank). -/
theorem all_shells_below_threshold {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : AllShellsSystem reg seq PhysSpace) (b : ℝ)
    (hb : b < 2 * S.torus.m) :
    FiniteShellsUpTo S.massSpec S.multiplicity S.torus.m b ∧
    (∀ lam ∈ S.massSpec ∩ Set.Icc S.torus.m b,
      IsolatedInMassSpec S.massSpec lam ∧ 0 < S.multiplicity lam ∧ S.multiplicity lam < ⊤) ∧
    IsolatedInMassSpec S.massSpec S.torus.m ∧
    0 < S.multiplicity S.torus.m ∧ S.multiplicity S.torus.m < ⊤ :=
  Proofs.all_shells_below_threshold_of S
    (fun y hy0 hy2m => torus_state_count_proof S.torus y hy0 hy2m) b hb

/-- Proposition 5.4 (rev. Proposition 5.3): There are incoming (`t → -∞`) and outgoing
(`t → +∞`) connected Poincaré-intertwining linear isometries from the symmetric Fock space over
`K₁ = 1_{[m, 2m)}(M) H` into `PhysSpace`, matching the natural maps on the full vacuum and
one-particle sector; in particular the two-particle continuum is continuous (proved from momentum
absolute continuity via slice-Jacobian + Fubini) and has exact invariant mass support `[2m, ∞)`. The
statement is about a given `HaagRuelleSystem`. That its `FockSpace`, `VacOneSpace`, `Poincare` actions,
`cook` maps and `twoParticleMomMeasure` are those of the theory is an input. -/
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

/-! ### Inherited Unconditional Core Mathematical Deductions (22 Theorems, PROVED from Mathlib) -/

/-- Section 2.2 (uniform cutoff convergence). -/
theorem cutoff_diagonal_limit (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ) (L : ℕ → ℂ) (e : ℕ → ℝ)
    (he : Filter.Tendsto e Filter.atTop (nhds 0))
    (hcut : ∀ R M : ℕ, ‖a R - b R M‖ ≤ e M)
    (hlim : ∀ M : ℕ, Filter.Tendsto (fun R => b R M) Filter.atTop (nhds (L M))) :
    ∃ z : ℂ, Filter.Tendsto a Filter.atTop (nhds z) :=
  Proofs.cutoff_diagonal_limit a b L e he hcut hlim

/-- Section 2.3 (Lipschitz association majorant). -/
theorem lipschitz_cov_majorant_bound (covFF covFL covLF covLL : ℝ)
    (h1 : 0 ≤ covLL + covLF + covFL + covFF)
    (h2 : 0 ≤ covLL - covLF - covFL + covFF)
    (h3 : 0 ≤ covLL + covLF - covFL - covFF)
    (h4 : 0 ≤ covLL - covLF + covFL - covFF) :
    |covFF| ≤ covLL :=
  Proofs.lipschitz_cov_majorant_bound covFF covFL covLF covLL h1 h2 h3 h4

/-- Section 2.3 (reflection Cauchy–Schwarz contraction). -/
theorem reflection_cs_contraction (f : ℝ → ℝ) (M : ℝ)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    (hbound : ∀ t : ℝ, 0 ≤ t → f t ≤ M)
    (hcs : ∀ t : ℝ, 0 ≤ t → (f t) ^ 2 ≤ f 0 * f (2 * t))
    (t : ℝ) (ht : 0 ≤ t) :
    f t ≤ f 0 :=
  Proofs.reflection_cs_contraction f M hnonneg hbound hcs t ht

/-- Section 3.2 (coupled two-scale decay iteration). -/
theorem two_scale_decay_iteration (P : ℝ → ℝ) (m q P0 C : ℝ)
    (hm : 0 < m) (hq0 : 0 < q) (hq_half : q < 1 / 2) (hq_exp : Real.exp (m * q) < 2)
    (hP0 : 0 ≤ P0) (hC : 0 ≤ C)
    (hnonneg : ∀ s : ℝ, 0 ≤ P s)
    (hbase : ∀ s : ℝ, 1 / 2 ≤ s → s < 1 → P s ≤ P0)
    (hstep : ∀ s : ℝ, 1 ≤ s → P s ≤ (1 / 2) * P (s - q) + C * Real.exp (-m * s)) :
    ∀ s : ℝ, 1 / 2 ≤ s →
      P s ≤ (P0 * Real.exp m + C / (1 - Real.exp (m * q) / 2)) * Real.exp (-m * s) :=
  Proofs.two_scale_decay_iteration P m q P0 C hm hq0 hq_half hq_exp hP0 hC hnonneg hbase hstep

/-- Section 3.3 (two-shell exponential propagation). -/
theorem two_shell_iter_decay (m ν ρ C_shell C_P : ℝ)
    (hν0 : 0 < ν) (hρ0 : 0 < ρ) (hνρ : ν * (1 + 2 * ρ) < m)
    (hCs : 0 < C_shell) (hCP : 0 ≤ C_P) :
    ∃ s : ℕ, 1 ≤ s ∧
      C_shell * (s : ℝ) ^ 6 * (C_P * Real.exp (-m * (s : ℝ))) <
        Real.exp (-ν * (1 + 2 * ρ) * (s : ℝ)) :=
  Proofs.two_shell_iter_decay m ν ρ C_shell C_P hν0 hρ0 hνρ hCs hCP

/-- Section 3.3 (odds monotonicity to event independence). -/
theorem odds_mono_event_log_ratio {ι κ : Type*} [Fintype ι] [Fintype κ] [LE ι] [LE κ]
    (μ : FiniteJointDist ι κ) (botI : ι) (botK topK : κ)
    (hbotI : ∀ i : ι, botI ≤ i) (hbotK : ∀ j : κ, botK ≤ j) (htopK : ∀ j : κ, j ≤ topK)
    (hmono : μ.OddsMonotone) (δ : ℝ) (hδ : 0 ≤ δ)
    (hext : ∀ i : ι,
      |Real.log (μ.p i topK / μ.p i botK) - Real.log (μ.p botI topK / μ.p botI botK)| ≤ δ)
    (A : Finset ι) (D : Finset κ) (hA : A.Nonempty) (hD : D.Nonempty) :
    |Real.log (μ.jointProb A D / (μ.margA A * μ.margB D))| ≤ 2 * δ :=
  Proofs.odds_mono_event_log_ratio μ botI botK topK hbotI hbotK htopK hmono δ hδ hext A D hA hD

/-- Section 3.3 (Halmos monotone class theorem). -/
theorem monotone_class_theorem {α : Type*} (𝒜 ℳ : Set (Set α))
    (hAlg : IsSetAlgebra 𝒜) (hMono : IsMonotoneClass ℳ) (hsub : 𝒜 ⊆ ℳ) :
    ∀ s : Set α, @MeasurableSet α (MeasurableSpace.generateFrom 𝒜) s → s ∈ ℳ :=
  Proofs.monotone_class_theorem 𝒜 ℳ hAlg hMono hsub

/-- Section 4.3 (transfer trace power tail). -/
theorem transfer_trace_power_tail {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM)
    (l t : ℝ) (hl : 0 < l) (hlt : l ≤ t) :
    0 ≤ S.traceAt t - 1 ∧
    S.traceAt t - 1 ≤ (S.traceAt l - 1) ^ (t / l) :=
  transfer_trace_power_tail_proof S l t hl hlt

/-- Section 4.4 (exact 2D period-doubling identity). -/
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

/-- Section 4.4 (quartic trace comparison). -/
theorem quartic_trace_diff_bound (R1 R2 η : ℝ)
    (h1 : 1 ≤ R1) (h1u : R1 ≤ 2) (h2 : 1 ≤ R2) (h2u : R2 ≤ 2)
    (hη : 0 ≤ η) (hlog : |Real.log R2 - 4 * Real.log R1| ≤ η) :
    |R2 - R1 ^ 4| ≤ 16 * (Real.exp η - 1) :=
  quartic_trace_diff_bound_proof R1 R2 η h1 h1u h2 h2u hη hlog

/-- Section 4.4 (binomial filter bounds & coefficient `ℓ¹` sum). -/
theorem binom_filter_basic_bounds (D j0 : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binomFilter D j0 x ∧
    binomFilter D j0 x ≤ 1 ∧
    (∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * (2 : ℝ) ^ (D - j)) ≤ (3 : ℝ) ^ D :=
  binom_filter_basic_bounds_proof D j0 x hx0 hx1

/-- Section 4.4 (binomial filter Hoeffding tails). -/
theorem binom_filter_hoeffding_tails (D j0 l : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (0 < D → (j0 : ℝ) ≤ (D : ℝ) * x →
      1 - binomFilter D j0 x ≤ Real.exp (-2 * ((D : ℝ) * x - (j0 : ℝ)) ^ 2 / (D : ℝ))) ∧
    (l < D → l ≤ j0 → j0 ≤ D → ((D - l : ℕ) : ℝ) * x ≤ ((j0 - l : ℕ) : ℝ) →
      binomFilter D j0 x ≤
        (Nat.choose D l : ℝ) * x ^ l *
          Real.exp (-2 * (((j0 - l : ℕ) : ℝ) - ((D - l : ℕ) : ℝ) * x) ^ 2 / ((D - l : ℕ) : ℝ))) :=
  binom_filter_hoeffding_tails_proof D j0 l x hx0 hx1

/-- Section 4.4 (quadruple nonvacuum counting). -/
theorem quadruple_nonvacuum_count {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM)
    (γ z : ℝ) (hγ : 0 < γ) (hz : z < 2 * γ) (hgap : S.HasGapAtLeast γ) :
    letI := Classical.decPred (fun q : Fin M × Fin M × Fin M × Fin M =>
      S.E q.1 + S.E q.2.1 + S.E q.2.2.1 + S.E q.2.2.2 ≤ z)
    (Finset.univ.filter (fun q : Fin M × Fin M × Fin M × Fin M =>
      S.E q.1 + S.E q.2.1 + S.E q.2.2.1 + S.E q.2.2.2 ≤ z)).card ≤ 4 * S.eigCount z :=
  quadruple_nonvacuum_count_proof S γ z hγ hz hgap

/-- Section 4.4 (dyadic state-count iteration). -/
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

/-- Section 5.1 (linear-growth factorial bound). -/
theorem linear_growth_factorial_bound (C : ℝ) (hC : 0 < C) :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ j : ℕ, (C * Real.sqrt ((j : ℝ) + 1)) ^ j ≤ C1 ^ j * Real.sqrt (Nat.factorial j : ℝ) :=
  Proofs.linear_growth_factorial_bound C hC

/-- Section 5.2 (2D Fourier plane-wave orthogonality on `[-a, a]²`). -/
theorem spatial_fourier_orthonormal_square (a : ℝ) (ha : 0 < a) (k1 k2 l1 l2 : ℤ) :
    ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
      (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
        star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
          spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) =
    if (k1 = l1 ∧ k2 = l2) then 1 else 0 :=
  Proofs.spatial_fourier_orthonormal_square a ha k1 k2 l1 l2

/-- Section 5.2 (trace-norm sampling contradiction). -/
theorem sampling_rank_contradiction (C_y a δ : ℝ) (hCy : 0 < C_y) (ha : 0 < a) (hδ : 0 < δ)
    (h : ∀ n : ℕ, 1 ≤ n → ∃ w_s : ℕ, ∀ j : ℕ, w_s ≤ 2 ^ j →
      (n : ℝ) * ((Nat.floor (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi)) : ℕ) : ℝ) ^ 2 * δ ≤
        C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) :
    False :=
  Proofs.sampling_rank_contradiction C_y a δ hCy ha hδ h

/-- Section 5.3 (Yukawa polar Laplace integral). -/
theorem yukawa_radial_laplace_integral (r lam : ℝ) (hr : 0 < r) (hlam : 0 < lam) :
    (∫ ρ in Set.Ioi (0 : ℝ),
      ρ * Real.exp (-r * Real.sqrt (lam ^ 2 + ρ ^ 2)) /
        (4 * Real.pi * Real.sqrt (lam ^ 2 + ρ ^ 2))) =
    yukawaKernel r lam :=
  Proofs.yukawa_radial_laplace_integral r lam hr hlam

/-- Section 5.4 (Wightman null-space left ideal). -/
theorem wightman_null_left_ideal {A : Type*} [Ring A] [StarRing A]
    (F : PositiveStarFunctional A) (a c : A) (ha : F.W (star a * a) = 0) :
    F.W (star (c * a) * (c * a)) = 0 :=
  Proofs.wightman_null_left_ideal F a c ha

/-- Section 5.4 (Minkowski reverse Cauchy–Schwarz). -/
theorem minkowski_reverse_cauchy_schwarz (k l : MinkowskiVec)
    (hk : k.IsFutureTimelike) (hl : l.IsFutureTimelike) :
    (k.sub l).normSq ≤ (Real.sqrt k.normSq - Real.sqrt l.normSq) ^ 2 :=
  Proofs.minkowski_reverse_cauchy_schwarz k l hk hl

/-- Section 5.4 (Lorentz linear-interpolation spacelike separation). -/
theorem lorentz_interp_spacelike (u v : MinkowskiVec) (d a0 b0 a1 b1 s : ℝ)
    (hu : u.IsUnitFuture) (hv : v.IsUnitFuture) (hd : 0 < d) (hdot : u.dot v = Real.cosh d)
    (ha0 : 0 < a0) (hb0 : 0 < b0) (ha1 : 0 < a1) (hb1 : 0 < b1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h0 : ((u.smul a0).sub (v.smul b0)).IsSpacelike)
    (h1 : ((u.smul a1).sub (v.smul b1)).IsSpacelike) :
    ((u.smul ((1 - s) * a0 + s * a1)).sub (v.smul ((1 - s) * b0 + s * b1))).IsSpacelike :=
  Proofs.lorentz_interp_spacelike u v d a0 b0 a1 b1 s hu hv hd hdot ha0 hb0 ha1 hb1 hs0 hs1 h0 h1

/-- Section 5.4 (two-particle invariant mass threshold `[2m, ∞)`). -/
theorem two_particle_mass_support (m : ℝ) (hm : 0 < m) :
    (∀ k1 k2 : MinkowskiVec,
      k1.OnMassShell m → k2.OnMassShell m →
      2 * m ≤ Real.sqrt (k1.add k2).normSq) ∧
    (∀ M : ℝ, 2 * m ≤ M →
      ∃ p1 p2 : ℝ × ℝ, twoParticleInvMass m (p1, p2) = M ∧ (2 * m < M → p1 ≠ p2)) :=
  Proofs.two_particle_mass_support m hm

/-! ### New Concrete & Application Deductions (14 Theorems, PROVED from Mathlib) -/

/-- Sections 2.3, 3.3, 4.2 (finite ferromagnetic Ising FKG positive association & `OddsMonotone`):
for any finite ferromagnetic Ising model `M` on `V`, monotone functions are positively associated
and every pair of disjoint finite subsets `B, U ⊆ V` has strictly positive joint marginal mass
satisfying ferromagnetic odds monotonicity (proved via Ahlswede–Daykin / Holley). -/
theorem finite_ising_fkg_and_odds_monotone {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) :
    (∀ f g : SpinConfig V → ℝ, Monotone f → Monotone g → 0 ≤ M.cov f g) ∧
    (∀ (B U : Finset V), Disjoint B U →
      (∀ i j, 0 < M.jointMarginalProb B U i j) ∧
      ∀ i0 i1 : SpinConfig B, i0 ≤ i1 → ∀ j0 j1 : SpinConfig U, j0 ≤ j1 →
        M.jointMarginalProb B U i1 j0 * M.jointMarginalProb B U i0 j1 ≤
        M.jointMarginalProb B U i1 j1 * M.jointMarginalProb B U i0 j0) :=
  Proofs.finite_ising_fkg_and_odds_monotone_proof M

/-- Section 3.1 Eq. (3.1) (finite ferromagnetic Ising pin inequality): for any monotone observable
`f` and disjoint finite sets `B, S ⊆ V`, averaging the conditional pin oscillation over `σ_S`
does not exceed the unconditional pin oscillation `D(f, B)`. -/
theorem finite_ising_pin_inequality {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f : SpinConfig V → ℝ) (hf : Monotone f)
    (B S : Finset V) (hBS : Disjoint B S) :
    (∑ τ : SpinConfig S, (∑ σ ∈ pinConfigs S τ, M.prob σ) * M.condPinOsc f B S τ) ≤
      M.pinOsc f B :=
  Proofs.finite_ising_pin_inequality_proof M f hf B S hBS

/-- Section 2.3 (concrete Lipschitz cylinder covariance majorant on finite ferromagnetic Ising):
if coordinatewise spin flips change `f` by at most `2 a_i` and `g` by at most `2 b_i`, then
`|Cov(f, g)| ≤ ∑_{i, j} a_i b_j Cov(σ_i, σ_j)`. -/
theorem finite_ising_lipschitz_cov_bound {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f g : SpinConfig V → ℝ) (a b : V → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hf : ∀ σ τ : SpinConfig V, |f σ - f τ| ≤ ∑ i : V, a i * |spinVal (σ i) - spinVal (τ i)|)
    (hg : ∀ σ τ : SpinConfig V, |g σ - g τ| ≤ ∑ i : V, b i * |spinVal (σ i) - spinVal (τ i)|) :
    |M.cov f g| ≤
      ∑ i : V, ∑ j : V, a i * b j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) :=
  Proofs.finite_ising_lipschitz_cov_bound_proof M f g a b ha hb hf hg

/-- Section 4.1 (concrete 3D Ising torus transfer matrix positive definiteness, Perron–Frobenius
spectral decomposition, exact Eq. (4.1), and exact 3D permutation symmetry `Z_symm_12`/`Z_symm_13`):
for all `w₁, w₂, t ≥ 1`, `R ≥ 3`, `β > 0`, `h ∈ ℝ`. -/
theorem torus_transfer_posDef_and_perron_frobenius (w1 w2 t R : ℕ)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R) (β h : ℝ) (hβ : 0 < β) :
    letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    letI : NeZero (t * R) := neZero_mul_of_ge ht hR
    (Matrix.transpose (torusTransferMatrix w1 w2 R β h) = torusTransferMatrix w1 w2 R β h ∧
      ∀ v : SpinConfig (TorusRow w1 w2 R) → ℝ, v ≠ 0 →
        0 < dotProduct v (Matrix.mulVec (torusTransferMatrix w1 w2 R β h) v)) ∧
    (∃ (S : TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 R))) Fintype.card_pos)
       (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
       IsConcreteTorusSpectrum w1 w2 R β h S lam ξ) ∧
    (∀ (S : TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 R))) Fintype.card_pos)
       (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
       IsConcreteTorusSpectrum w1 w2 R β h S lam ξ →
       torusBoxPartFn w1 w2 t R β h = lam ^ (t * R) * S.traceAt (t : ℝ)) ∧
    torusBoxPartFn w1 w2 t R β h = torusBoxPartFn w2 w1 t R β h ∧
    torusBoxPartFn w1 w2 t R β h = torusBoxPartFn t w2 w1 R β h :=
  Proofs.torus_transfer_posDef_and_perron_frobenius_proof w1 w2 t R hw1 hw2 ht hR β h hβ

/-- Section 4.3 Lemma 4.4 (for `β > 0`, `R ≥ 3` and widths `≥ 1`, existence of a nonzero increasing
first-excited eigenfunction `ψ` of the concrete torus Markov kernel `P` and
exact covariance identity `Cov_π(sgn ψ(S_0), ψ(S_{Rl}))
= e^{-g l} E_π|ψ|` with `E_π|ψ| > 0`). -/
theorem torus_increasing_first_excited_eigenfunction (w1 w2 R : ℕ)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β h : ℝ) (hβ : 0 < β)
    (hM2 : letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
           letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
           2 ≤ Fintype.card (SpinConfig (TorusRow w1 w2 R))) :
    letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    ∀ (S : TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 R))) Fintype.card_pos)
      (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
      IsConcreteTorusSpectrum w1 w2 R β h S lam ξ →
      let P := markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ
      let π := stationaryLawOfPerron ξ
      let g := S.firstPositiveEig hM2
      ∃ ψ : SpinConfig (TorusRow w1 w2 R) → ℝ,
        Monotone ψ ∧ ψ ≠ 0 ∧ (∑ s, π s * ψ s) = 0 ∧
        (∀ s, (∑ s', P s s' * ψ s') = Real.exp (-g / (R : ℝ)) * ψ s) ∧
        0 < ∑ s, π s * |ψ s| ∧
        ∀ l : ℕ,
          (∑ s, ∑ s', π s * (P ^ (R * l)) s s' * realSgn (ψ s) * ψ s') =
            Real.exp (-g * (l : ℝ)) * (∑ s, π s * |ψ s|) :=
  Proofs.torus_increasing_first_excited_eigenfunction_proof w1 w2 R hw1 hw2 hR β h hβ hM2

/-- Section 2.1 (tilt-integration log-Laplace bound): if `g(0) = 0`, `g'(0) = 0`, and
`g''(t) ≤ V` on `[0, 1]`, then `g(1) ≤ V / 2`. -/
theorem sec2_tilt_log_laplace_bound (g g' g'' : ℝ → ℝ) (V : ℝ)
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0)
    (hd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, g'' t ≤ V) :
    g 1 ≤ V / 2 :=
  Proofs.sec2_tilt_log_laplace_bound g g' g'' V hg0 hg'0 hd1 hd2 hV

/-- Section 2.1 (Schur's test / convolution variance bound): for any symmetric nonnegative kernel
`K` on a finite index set with row sums `≤ M`, `∑_{i, j} |f_i| |f_j| K(i, j) ≤ M ∑_i f_i²`. -/
theorem sec2_schur_variance_bound {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (f : ι → ℝ) (M : ℝ)
    (hK_symm : ∀ i j, K i j = K j i) (hK_nn : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, (∑ j : ι, K i j) ≤ M) :
    (∑ i : ι, ∑ j : ι, |f i| * |f j| * K i j) ≤ M * (∑ i : ι, (f i) ^ 2) :=
  Proofs.sec2_schur_variance_bound K f M hK_symm hK_nn hK_row

/-- Section 3.2 (coupled `U, V, J` recursion to `P(s) = max(V(s), 4 K U(s))`). -/
theorem sec3_coupled_UV_to_P (U V J : ℝ → ℝ) (m q K C_J : ℝ)
    (hK : 0 < K) (hU_nn : ∀ s, 0 ≤ U s) (hV_nn : ∀ s, 0 ≤ V s)
    (hU_step : ∀ s, 1 ≤ s → U s ≤ (1 / 4) * U (s - q) + K * J s)
    (hV_step : ∀ s, 1 ≤ s → V s ≤ (1 / 4) * V (s - q) + K * U s)
    (hJ_tail : ∀ s, 1 ≤ s → J s ≤ C_J * Real.exp (-m * s)) :
    ∀ s : ℝ, 1 ≤ s →
      max (V s) (4 * K * U s) ≤
        (1 / 2) * max (V (s - q)) (4 * K * U (s - q)) +
          (4 * K ^ 2 * C_J) * Real.exp (-m * s) :=
  Proofs.sec3_coupled_UV_to_P_proof U V J m q K C_J hK hU_nn hV_nn hU_step hV_step hJ_tail

/-- Section 3.3 & 4.2 (Bayes' formula from relative conditional probability errors to extremal
log-odds variation): `|r₊ / p₊ - 1| ≤ δ` and `|r₋ / p₋ - 1| ≤ δ` with `0 ≤ δ ≤ 1/2` imply
`|log(r₊ / r₋) - log(p₊ / p₋)| ≤ 4 δ`. -/
theorem sec3_bayes_pin_to_log_odds (p_plus p_minus r_plus r_minus δ : ℝ)
    (hp1 : 0 < p_plus) (hp2 : 0 < p_minus) (hr1 : 0 < r_plus) (hr2 : 0 < r_minus)
    (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (h1 : |r_plus / p_plus - 1| ≤ δ) (h2 : |r_minus / p_minus - 1| ≤ δ) :
    |Real.log (r_plus / r_minus) - Real.log (p_plus / p_minus)| ≤ 4 * δ :=
  Proofs.sec3_bayes_pin_to_log_odds_proof p_plus p_minus r_plus r_minus δ hp1 hp2 hr1 hr2 hδ0 hδhalf h1 h2

/-- Section 4.2 Eq. (4.2) (patch-separation log-ratio bound): starting from already-combined
extreme-assignment log-ratio bounds (at most `p * q * δ`) and applying `odds_mono_event_log_ratio`. -/
theorem sec4_patch_separation_4_2 {ι κ : Type*} [Fintype ι] [Fintype κ] [LE ι] [LE κ]
    (μ : FiniteJointDist ι κ) (botI : ι) (botK topK : κ)
    (hbotI : ∀ i : ι, botI ≤ i) (hbotK : ∀ j : κ, botK ≤ j) (htopK : ∀ j : κ, j ≤ topK)
    (hmono : μ.OddsMonotone) (p q : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hprefix : ∀ i : ι,
      |Real.log (μ.p i topK / μ.margA {i}) - Real.log (μ.margB {topK})| ≤ (p : ℝ) * (q : ℝ) * δ ∧
      |Real.log (μ.p i botK / μ.margA {i}) - Real.log (μ.margB {botK})| ≤ (p : ℝ) * (q : ℝ) * δ)
    (A : Finset ι) (D : Finset κ) (hA : A.Nonempty) (hD : D.Nonempty) :
    |Real.log (μ.jointProb A D / (μ.margA A * μ.margB D))| ≤ 8 * (p : ℝ) * (q : ℝ) * δ :=
  Proofs.sec4_patch_separation_4_2_proof μ botI botK topK hbotI hbotK htopK hmono p q δ hδ0 hprefix A D hA hD

/-- Section 5.2 Proposition 5.3 (column-space projection `Q` + Cauchy–Schwarz `(2 + ε) ε N` +
`N^{3/2}` entrywise error rank lower bound): proves the exact low-energy eigenvalue count lower
bound from continuum `ε`-approximation and entrywise Gram/transfer comparison without Ky Fan. -/
theorem sec5_sampling_rank_q_projection
    {PhysSpace : Type} [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
    {N M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM)
    (y t_R α ε δ_G δ_D : ℝ) (hε : 0 ≤ ε) (hδG : 0 ≤ δ_G) (hδD : 0 ≤ δ_D)
    (v aVec : Fin N → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace)
    (hv_orth : ∀ p q : Fin N, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0)
    (hT_contr : ∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖)
    (hT_low : ∀ p : Fin N, α ≤ (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re)
    (ha_approx : ∀ p : Fin N, ‖aVec p - v p‖ ≤ ε)
    (a_R : Fin N → Fin M → ℂ)
    (hG_err : ∀ p q : Fin N,
      ‖(∑ r : Fin M, star (a_R p r) * a_R q r) - @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤ δ_G)
    (hD_err : ∀ p q : Fin N,
      ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
        @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤ δ_D)
    (htR : 0 ≤ t_R) :
    let β_R := Real.exp (-t_R * y)
    let η := (2 + ε) * ε
    (N : ℝ) * (α - β_R - (2 + β_R) * η) - (N : ℝ) * δ_D -
      (β_R * (N : ℝ) + ((N : ℝ) ^ (3 / 2 : ℝ))) * δ_G ≤
    (S.eigCount y : ℝ) :=
  Proofs.sec5_sampling_rank_q_projection S y t_R α ε δ_G δ_D hε hδG hδD v aVec T_H
    hv_orth hT_contr hT_low ha_approx a_R hG_err hD_err htR

/-- Section 5.3 Theorem 1.1(c) (faster decay without an atom at `m`, derived directly from the finite
joint energy–mass spectral measure): if `σ` vanishes on `(-∞, m)`, `{m}`, and `(m, m + 2ε)`,
`map Prod.snd μ ≪ σ`, and `energy ≥ mass` `μ`-a.e., then `∫ e^{-t E} dμ ≤ μ(univ) e^{-(m+ε)t}`
for all `t ≥ 0`. -/
theorem sec5_no_atom_faster_decay
    (μ : MeasureTheory.Measure (ℝ × ℝ)) [MeasureTheory.IsFiniteMeasure μ]
    (σ : MeasureTheory.Measure ℝ) (m ε : ℝ) (hε : 0 < ε)
    (h_below : σ (Set.Iio m) = 0)
    (h_atom : σ {m} = 0)
    (h_gap : σ (Set.Ioo m (m + 2 * ε)) = 0)
    (h_ac : MeasureTheory.Measure.AbsolutelyContinuous (MeasureTheory.Measure.map Prod.snd μ) σ)
    (h_ge : ∀ᵐ p : ℝ × ℝ ∂μ, p.2 ≤ p.1) :
    ∀ t : ℝ, 0 ≤ t →
      (∫ p : ℝ × ℝ, Real.exp (-t * p.1) ∂μ) ≤
        (μ Set.univ).toReal * Real.exp (-(m + ε) * t) :=
  Proofs.sec5_no_atom_faster_decay μ σ m ε hε h_below h_atom h_gap h_ac h_ge

/-- Section 5.4 Proposition 5.4 / Theorem 1.1(e) (two-particle invariant-mass pushforward
absolute continuity): if `μ₂ ≪ volume` on `(ℝ × ℝ) × (ℝ × ℝ)` and `m > 0`, then
`Measure.map (twoParticleInvMass m) μ₂ ≪ volume` on `ℝ` (proved by removing the single critical
point `x_* = q₁ √((m² + u²) / (m² + q₂²))` per slice and applying `JacobianOneDim` + Fubini). -/
theorem sec5_two_particle_mass_pushforward_ac (m : ℝ) (hm : 0 < m)
    (μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)))
    (hac : MeasureTheory.Measure.AbsolutelyContinuous μ₂ MeasureTheory.volume) :
    MeasureTheory.Measure.AbsolutelyContinuous
      (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) MeasureTheory.volume :=
  Proofs.sec5_two_particle_mass_pushforward_ac m hm μ₂ hac

/-- Section 5.4 & 5.2 (Cook `L¹` derivative Cauchy criterion at both ends of time, boost-phase
derivative identity P1330, and forward-cone Lorentz mass-gap lower bound). -/
theorem sec5_cook_cauchy_and_boost_deriv :
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
       (f f' : ℝ → E) (C : ℝ), 0 ≤ C →
       (∀ t : ℝ, HasDerivAt f (f' t) t) →
       (∀ t : ℝ, ‖f' t‖ ≤ C / (1 + t ^ 2)) →
       Cauchy (Filter.map f Filter.atBot) ∧ Cauchy (Filter.map f Filter.atTop)) ∧
    (∀ (lam : ℝ) (L_inv : MinkowskiVec → MinkowskiVec) (k v : MinkowskiVec),
      (∀ a b : MinkowskiVec, ∀ s : ℝ, L_inv (a.add (b.smul s)) = (L_inv a).add ((L_inv b).smul s)) →
      (∀ a b : MinkowskiVec, (L_inv a).dot (L_inv b) = a.dot b) →
      0 < (L_inv k).e → (L_inv k).normSq = lam ^ 2 →
      HasDerivAt (fun s : ℝ => (L_inv (k.add (v.smul s))).e -
        Real.sqrt (lam ^ 2 + (L_inv (k.add (v.smul s))).spatialNormSq))
        (k.dot v / (L_inv k).e) 0) ∧
    (∀ (m : ℝ) (k : MinkowskiVec), 0 < m → 0 < k.e → 0 ≤ k.normSq → k.normSq < m ^ 2 →
      ∃ c s : ℝ, c ^ 2 - s ^ 2 = 1 ∧ 0 < c ∧
        c * k.e - s * Real.sqrt k.spatialNormSq < m) :=
  Proofs.sec5_cook_cauchy_and_boost_deriv

/-! ### Concrete Finite-Ising, Theorem 3.1 → Lemma 4.4, Trace-Norm & Bosonic Bridges (10 Theorems) -/

/-- Section 2.1 Eq. (2.1)–(2.2) (finite-volume tilted Ising log-Laplace kernel & Schur proxy):
under entrywise covariance domination along the entire tilted field path `t ∈ [0, 1]`, proves
both the uncollapsed kernel proxy `(1/2) ∑ |f_i||f_j| K_{ij}` and the collapsed finite Schur `L²`
bound directly on `FiniteIsingModel V`. -/
theorem finite_ising_tilt_log_laplace_kernel_and_schur {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f : V → ℝ) (K : V → V → ℝ) (C_cov : ℝ)
    (hK_symm : ∀ i j, K i j = K j i)
    (hK_dom : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : V,
      (tiltedFiniteIsing M f t).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ K i j)
    (hK_row : ∀ i : V, (∑ j : V, K i j) ≤ C_cov) :
    let S_f : SpinConfig V → ℝ := fun σ => ∑ i : V, f i * (spinVal (σ i) - M.expect (fun τ => spinVal (τ i)))
    Real.log (M.expect (fun σ => Real.exp (S_f σ))) ≤
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, |f i| * |f j| * K i j ∧
    Real.log (M.expect (fun σ => Real.exp (S_f σ))) ≤ (C_cov / 2) * ∑ i : V, (f i) ^ 2 ∧
    M.cov S_f S_f ≤ ∑ i : V, ∑ j : V, |f i| * |f j| * K i j ∧
    M.cov S_f S_f ≤ C_cov * ∑ i : V, (f i) ^ 2 :=
  Proofs.finite_ising_tilt_log_laplace_kernel_and_schur_proof M f K C_cov hK_symm hK_dom hK_row

/-- Section 4.2 Eq. (4.2) (additive-then-log patch revelation): combines `q` additive layer
increments per `A`-prefix before taking one log per prefix and summing `p` logs, feeding directly
into `sec4_patch_separation_4_2`. -/
theorem sec4_additive_patch_revelation_4_2 {ι κ : Type*} [Fintype ι] [Fintype κ] [LE ι] [LE κ]
    (μ : FiniteJointDist ι κ) (botI : ι) (botK topK : κ)
    (hbotI : ∀ i : ι, botI ≤ i) (hbotK : ∀ j : κ, botK ≤ j) (htopK : ∀ j : κ, j ≤ topK)
    (hmono : μ.OddsMonotone) (p q : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hqδ : (q : ℝ) * δ ≤ 1 / 2)
    (hfactor : ∀ i : ι,
      (∃ (r_top u_top : Fin p → ℝ) (Δ_top : Fin p → Fin q → ℝ),
        (∀ a, 0 < r_top a) ∧ (∀ a, 0 < u_top a) ∧
        (∏ a : Fin p, r_top a) = μ.p i topK / μ.margA {i} ∧
        (∏ a : Fin p, u_top a) = μ.margB {topK} ∧
        (∀ a, r_top a / u_top a - 1 = ∑ b : Fin q, Δ_top a b) ∧
        (∀ a b, |Δ_top a b| ≤ δ)) ∧
      (∃ (r_bot u_bot : Fin p → ℝ) (Δ_bot : Fin p → Fin q → ℝ),
        (∀ a, 0 < r_bot a) ∧ (∀ a, 0 < u_bot a) ∧
        (∏ a : Fin p, r_bot a) = μ.p i botK / μ.margA {i} ∧
        (∏ a : Fin p, u_bot a) = μ.margB {botK} ∧
        (∀ a, r_bot a / u_bot a - 1 = ∑ b : Fin q, Δ_bot a b) ∧
        (∀ a b, |Δ_bot a b| ≤ δ)))
    (A : Finset ι) (D : Finset κ) (hA : A.Nonempty) (hD : D.Nonempty) :
    |Real.log (μ.jointProb A D / (μ.margA A * μ.margB D))| ≤ 16 * (p : ℝ) * (q : ℝ) * δ :=
  Proofs.sec4_additive_patch_revelation_4_2_proof μ botI botK topK hbotI hbotK htopK hmono p q δ
    hδ0 hqδ hfactor A D hA hD

/-- Sections 4.2–4.4 (multiplicative log-ratio bridge): deduces finite expectation comparison,
conditional density / diagonal ratio, and centered covariance decay directly from a pointwise
multiplicative log-ratio bound `≤ ε`. -/
theorem sec4_log_ratio_to_lem42_43_44 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : FiniteJointDist ι κ) (ε : ℝ) (hε : 0 ≤ ε)
    (hlog : ∀ i j, |Real.log (μ.p i j / (μ.margA {i} * μ.margB {j}))| ≤ ε) :
    (∀ (G : ι → ℝ) (M : ℝ), 0 ≤ M → (∀ i, |G i| ≤ M) → ∀ j : κ,
      |(∑ i : ι, (μ.p i j / μ.margB {j}) * G i) - (∑ i : ι, μ.margA {i} * G i)| ≤
        (Real.exp ε - 1) * M) ∧
    (∀ i j, μ.p i j / μ.margA {i} ≤ Real.exp ε * μ.margB {j}) ∧
    (∀ (f : ι → ℝ) (g : κ → ℝ), (∀ i, |f i| ≤ 1) → (∑ j : κ, μ.margB {j} * g j) = 0 →
      |∑ i : ι, ∑ j : κ, μ.p i j * f i * g j| ≤ (Real.exp ε - 1) * ∑ j : κ, μ.margB {j} * |g j|) :=
  Proofs.sec4_log_ratio_to_lem42_43_44_proof μ ε hε hlog

/-- Section 4.1 (exact 3D periodic torus box realization as `FiniteIsingModel`): exhibits a
ferromagnetic `FiniteIsingModel (TorusBox w1 w2 t R)` matching `torusBoxHamiltonian` and
`torusBoxPartFn` identically for all `w₁, w₂, t ≥ 1`, `R ≥ 3`, `β > 0`. -/
theorem torusBox_is_finiteIsingModel (w1 w2 t R : ℕ)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R) (β h : ℝ) (hβ : 0 < β) :
    letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    letI : NeZero (t * R) := neZero_mul_of_ge ht hR
    ∃ M : FiniteIsingModel (TorusBox w1 w2 t R),
      (∀ σ : SpinConfig (TorusBox w1 w2 t R),
        M.hamiltonian σ = torusBoxHamiltonian w1 w2 t R β h σ) ∧
      M.partFn = torusBoxPartFn w1 w2 t R β h :=
  Proofs.torusBox_is_finiteIsingModel_proof w1 w2 t R hw1 hw2 ht hR β h hβ

/-- Section 3.1–3.2 (finite-Ising DLR spatial Markov property & two-shell pin contraction): proves
exact DLR screening, two-shell disintegration, monotone pin contraction `0 ≤ D(f, U) ≤ D(f, S)`,
and TV-pin contraction on any `FiniteIsingModel V`. -/
theorem finite_ising_dlr_markov_and_two_shell_contraction {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B S U : Finset V)
    (hBS : Disjoint B S) (hBU : Disjoint B U) (hSU : Disjoint S U)
    (hsep : ∀ x ∈ B, ∀ y : V, y ∉ B ∪ S → M.J x y = 0)
    (f : SpinConfig V → ℝ) (hf_mono : Monotone f)
    (hf_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ B, σ₁ v = σ₂ v) → f σ₁ = f σ₂) :
    (∀ τ : SpinConfig (S ∪ U : Finset V),
      M.condExpect (S ∪ U) τ f =
        M.condExpect S (fun v => τ ⟨v.1, Finset.mem_union_left U v.2⟩) f) ∧
    (∀ τU : SpinConfig U, M.condExpect U τU f =
      ∑ τS : SpinConfig S, M.condShellProb S U τU τS * M.condExpect S τS f) ∧
    (0 ≤ M.pinOsc f U ∧ M.pinOsc f U ≤ M.pinOsc f S) ∧
    M.pinOsc f U ≤
      ((1 / 2 : ℝ) * ∑ τS : SpinConfig S,
        |M.condShellProb S U (fun _ => true) τS - M.condShellProb S U (fun _ => false) τS|) *
        M.pinOsc f S :=
  ⟨fun τ => Proofs.finite_ising_dlr_markov_property_proof M B S U hBS hBU hSU hsep f hf_loc τ,
   Proofs.finite_ising_two_shell_dlr_contraction_proof M B S U hBS hBU hSU hsep f hf_mono hf_loc⟩

/-- Section 3.1 → Section 4.3 Lemma 4.4 direct sharp-gap bridge: invokes `exterior_boundary_comparison`
on `E : ExteriorComparisonSystem reg seq` (`0 < γ < E.ν < E.m`), derives the normalized two-mixture
ratio bound `|p_cond / p_uncond - 1| ≤ 4 C_ext exp(-E.ν (l - 1))` for each patch at separation
`l - 1`, and combines with `torus_increasing_first_excited_eigenfunction` under the unconditional
row law `π` to deduce `(spec k w hw).HasGapAtLeast γ` for all large `k, w`, given the patch
representation `hpatch_martingale`. -/
theorem thm31_to_cylinder_sharp_gap {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq) (γ : ℝ) (hγ0 : 0 < γ) (hγν : γ < E.ν)
    (spec : ∀ (k w : ℕ) (hw : 1 ≤ w),
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      TransferSpectrum (Fintype.card (SpinConfig (TorusRow w w (seq.R k)))) Fintype.card_pos)
    (lam : ℕ → ∀ w : ℕ, 1 ≤ w → ℝ)
    (ξ : ∀ (k w : ℕ) (hw : 1 ≤ w),
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      SpinConfig (TorusRow w w (seq.R k)) → ℝ)
    (hConcrete : ∀ (k w : ℕ) (hw : 1 ≤ w),
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      IsConcreteTorusSpectrum w w (seq.R k) (seq.β k) (seq.h k)
        (spec k w hw) (lam k w hw) (ξ k w hw))
    (C_pat : ℝ) (hCpat : 0 < C_pat) (k_pat w_pat : ℕ)
    (hpatch_martingale : ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → w_pat ≤ w →
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      let P := markovKernelOfPerron (torusTransferMatrix w w (seq.R k) (seq.β k) (seq.h k))
        (lam k w hw) (ξ k w hw)
      let π := stationaryLawOfPerron (ξ k w hw)
      let l : ℕ := w / 4
      let d : ℝ := (l : ℝ) - 1
      ∀ ψ : SpinConfig (TorusRow w w (seq.R k)) → ℝ,
        Monotone ψ → (∑ s, π s * ψ s) = 0 →
        ∃ (P_idx : Type) (_ : Fintype P_idx) (w_p : P_idx → ℝ)
          (g_p : P_idx → E.Geom k d) (A_p : P_idx → Set (E.Ω k))
          (I₁ I₂ : P_idx → Type) (_ : ∀ a, Fintype (I₁ a)) (_ : ∀ a, Fintype (I₂ a))
          (α : ∀ a, I₁ a → ℝ) (D₁ : ∀ a, I₁ a → Set (E.Ω k))
          (β : ∀ a, I₂ a → ℝ) (D₂ : ∀ a, I₂ a → Set (E.Ω k)),
          (∀ a, 0 ≤ w_p a) ∧
          (∑ a : P_idx, w_p a) ≤ C_pat * (w : ℝ) ^ 2 * (∑ s, π s * |ψ s|) ∧
          (∀ a, A_p a ∈ E.EventB k d (g_p a) ∧ 0 < (E.prob k (A_p a)).toReal) ∧
          (∀ a, (∀ i, 0 ≤ α a i) ∧ (∑ i, α a i) = 1 ∧
            (∀ i, @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d (g_p a))) (D₁ a i)) ∧
            (∀ i, 0 < (E.prob k (D₁ a i)).toReal)) ∧
          (∀ a, (∀ j, 0 ≤ β a j) ∧ (∑ j, β a j) = 1 ∧
            (∀ j, @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d (g_p a))) (D₂ a j)) ∧
            (∀ j, 0 < (E.prob k (D₂ a j)).toReal)) ∧
          (∑ s, ∑ s', π s * (P ^ (seq.R k * l)) s s' * realSgn (ψ s) * ψ s') ≤
            ∑ a : P_idx, w_p a *
              |(∑ i, α a i * ((E.prob k (A_p a ∩ D₁ a i)).toReal / (E.prob k (D₁ a i)).toReal)) /
               (∑ j, β a j * ((E.prob k (A_p a ∩ D₂ a j)).toReal / (E.prob k (D₂ a j)).toReal)) - 1|) :
    ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
      (spec k w hw).HasGapAtLeast γ :=
  Proofs.thm31_to_cylinder_sharp_gap_proof E γ hγ0 hγν spec lam ξ hConcrete C_pat hCpat
    k_pat w_pat hpatch_martingale

/-- Section 5.2 Eq. (5.2) (general singular-value trace-norm comparison & adjoint-contraction
real trace duality): proves `matrixTraceNorm (Aᴴ T A - Vᴴ T V) ≤ (2 + ε) ε N` for any complex
inner-product space contraction `T_H` and `|(Matrix.trace (Q * Y)).re| ≤ matrixTraceNorm Y` for
any adjoint contraction `Q`. -/
theorem sec5_trace_norm_comparison_5_2 :
    (∀ {PhysSpace : Type} [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
       {N : ℕ} (ε : ℝ), 0 ≤ ε →
       ∀ (v aVec : Fin N → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace),
       (∀ p q : Fin N, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0) →
       (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) →
       (∀ p : Fin N, ‖aVec p - v p‖ ≤ ε) →
       matrixTraceNorm (Matrix.of fun p q : Fin N =>
         @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q)) -
         @inner ℂ PhysSpace _ (v p) (T_H (v q))) ≤ (2 + ε) * ε * (N : ℝ)) ∧
    (∀ {N : ℕ} (Q Y : Matrix (Fin N) (Fin N) ℂ),
       (∀ u : EuclideanSpace ℂ (Fin N), ‖WithLp.toLp 2 (Qᴴ *ᵥ u.ofLp)‖ ≤ ‖u‖) →
       |(Matrix.trace (Q * Y)).re| ≤ matrixTraceNorm Y) :=
  Proofs.sec5_trace_norm_comparison_5_2

/-- Section 5.2 (low-mode orthogonal projection & Ky Fan trace-norm rank inequality): bounds the
low-energy trace `∑_p ∑_{E_r ≤ y} ‖a_R p r‖²` by `S.eigCount y + matrixTraceNorm (G_R - 1)` and
deduces `(Matrix.trace D_R).re - exp(-t_R y) * (Matrix.trace G_R).re - matrixTraceNorm (G_R - 1)
≤ S.eigCount y`. -/
theorem sec5_low_mode_trace_norm_rank_bound
    {N M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM)
    (y t_R : ℝ) (htR : 0 ≤ t_R)
    (a_R : Fin N → Fin M → ℂ) :
    let G_R : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p q => ∑ r : Fin M, star (a_R p r) * a_R q r
    let D_R : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p q =>
      ∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r
    let _ := Classical.decPred (fun r : Fin M => S.E r ≤ y)
    let L_set : Finset (Fin M) := Finset.univ.filter (fun r : Fin M => S.E r ≤ y)
    (∑ p : Fin N, ∑ r ∈ L_set, ‖a_R p r‖ ^ 2) ≤ (S.eigCount y : ℝ) + matrixTraceNorm (G_R - 1) ∧
    (Matrix.trace D_R).re - Real.exp (-t_R * y) * (Matrix.trace G_R).re -
      matrixTraceNorm (G_R - 1) ≤ (S.eigCount y : ℝ) :=
  Proofs.sec5_low_mode_trace_norm_rank_bound S y t_R htR a_R

/-- Section 5.4 (`P1241–1260`, `P1297–1309`, bosonic symmetrized permanent inner-product identity &
exact bounded-operator Wick contraction): the double average equals the permanent divided by `n!`,
and multiplying both symmetrized vectors by `√(n!)` gives exactly the permanent, plus exact
annihilation/commutation Wick identities for bounded operators (unbounded domains and asymptotic
commutator errors are not part of this theorem). -/
theorem sec5_bosonic_fock_permanent_pairing :
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       {n : ℕ} (f g : Fin n → H),
       bosonicSymInner f g =
         ((1 / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
           ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, @inner ℂ H _ (f i) (g (σ i)) ∧
       ((Nat.factorial n : ℝ) : ℂ) * bosonicSymInner f g =
         ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, @inner ℂ H _ (f i) (g (σ i))) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       (Ω : H) (B B_adj : H →L[ℂ] H) (L_B L_C : List (H →L[ℂ] H)),
       (∀ x y : H, @inner ℂ H _ (B x) y = @inner ℂ H _ x (B_adj y)) →
       B_adj Ω = 0 →
       (∀ T ∈ L_C, ∀ v : H, B_adj (T v) = T (B_adj v)) →
       @inner ℂ H _ (B (opProdApply L_B Ω)) (opProdApply L_C Ω) = 0) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       (Ω : H), ‖Ω‖ = 1 →
       ∀ (pairs : List ((H →L[ℂ] H) × (H →L[ℂ] H) × (H →L[ℂ] H))),
       (∀ p ∈ pairs, ∀ x y : H, @inner ℂ H _ (p.1 x) y = @inner ℂ H _ x (p.2.1 y)) →
       (∀ p ∈ pairs, p.2.1 Ω = 0) →
       (∀ p ∈ pairs, p.2.1 (p.2.2 Ω) = @inner ℂ H _ (p.1 Ω) (p.2.2 Ω) • Ω) →
       (∀ i j : Fin pairs.length, i ≠ j → ∀ v : H,
         (pairs.get i).2.1 ((pairs.get j).2.2 v) = (pairs.get j).2.2 ((pairs.get i).2.1 v)) →
       (∀ i j : Fin pairs.length, i ≠ j → ∀ v : H,
         (pairs.get i).2.2 ((pairs.get j).2.2 v) = (pairs.get j).2.2 ((pairs.get i).2.2 v)) →
       @inner ℂ H _ (opProdApply (pairs.map Prod.fst) Ω)
         (opProdApply (pairs.map (fun p => p.2.2)) Ω) =
         (pairs.map (fun p => @inner ℂ H _ (p.1 Ω) (p.2.2 Ω))).prod) :=
  Proofs.sec5_bosonic_fock_permanent_pairing

/-- Section 5.4 (general `L¹` half-line Cook Cauchy criterion with continuous derivative &
vanishing-rate boost-path mean-value intertwining). -/
theorem sec5_general_L1_cook_and_boost_intertwine :
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
       (f f' : ℝ → E),
       (∀ t : ℝ, HasDerivAt f (f' t) t) → Continuous f' →
       MeasureTheory.IntegrableOn (fun t : ℝ => ‖f' t‖) (Set.Ici (0 : ℝ)) MeasureTheory.volume →
       Cauchy (Filter.map f Filter.atTop)) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
       (f f' : ℝ → E),
       (∀ t : ℝ, HasDerivAt f (f' t) t) → Continuous f' →
       MeasureTheory.IntegrableOn (fun t : ℝ => ‖f' t‖) (Set.Iic (0 : ℝ)) MeasureTheory.volume →
       Cauchy (Filter.map f Filter.atBot)) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
       (Φ Φ' : ℝ → ℝ → E) (η : ℝ → ℝ),
       (∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (Φ t) (Φ' t s) s) →
       (∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Φ' t s‖ ≤ η t) →
       (Filter.Tendsto η Filter.atTop (nhds 0) →
         Filter.Tendsto (fun t : ℝ => Φ t 0 - Φ t 1) Filter.atTop (nhds 0)) ∧
       (Filter.Tendsto η Filter.atBot (nhds 0) →
         Filter.Tendsto (fun t : ℝ => Φ t 0 - Φ t 1) Filter.atBot (nhds 0))) :=
  Proofs.sec5_general_L1_cook_and_boost_intertwine

/-! ### Finite-Volume Row Transfer, DLR Prefix Factorization, Unification & Spectral/Ising Bridges -/

/-- Sections 4.1 & 4.3 (`P786–804`) finite-Ising patch martingale revelation, non-centered Bayes
pin bound, DLR extremal-boundary ratio bound, and exact cyclic two-row joint marginal Perron limit
on `torusBoxModel` (widths `≥ 1`, `R ≥ 3`, given concrete spectrum). -/
theorem finite_ising_martingale_and_perron_two_row_limit :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) {p : ℕ}
       (U : Fin p → Finset V),
       (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) →
       ∀ (G F : SpinConfig V → ℝ),
         (∀ σ₁ σ₂, (∀ v ∈ Finset.univ.biUnion U, σ₁ v = σ₂ v) → G σ₁ = G σ₂) →
         (∀ σ, |G σ| ≤ 1) → Monotone F →
         |M.cov G F| ≤ ∑ j : Fin p, M.pinOsc F (U j)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
       (U Y : Finset V), Disjoint U Y →
       ∀ (F : SpinConfig V → ℝ),
         (∀ σ₁ σ₂, (∀ v ∈ Y, σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
         ∀ η : ℝ, 0 ≤ η →
           (∀ (e : Bool) (y : SpinConfig Y),
             |(M.jointMarginalProb U Y (fun _ => e) y /
                 ((∑ σ ∈ pinConfigs Y y, M.prob σ) * (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ))) - 1| ≤ η) →
           M.pinOsc F U ≤ 2 * η * M.expect (fun σ => |F σ|)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
       (U Int Bd Y : Finset V),
       U ⊆ Int → Disjoint Int Bd → Disjoint Int Y → Disjoint Bd Y →
       (∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Bd → M.J x y = 0) →
       ∀ (e : Bool) (m_e M_e : ℝ), 0 < m_e →
         (∀ b : SpinConfig Bd,
           m_e ≤ M.condExpect Bd b (fun σ => if ∀ v : U, σ v.1 = e then (1 : ℝ) else 0) ∧
           M.condExpect Bd b (fun σ => if ∀ v : U, σ v.1 = e then (1 : ℝ) else 0) ≤ M_e) →
         ∀ y : SpinConfig Y,
           |(M.jointMarginalProb U Y (fun _ => e) y /
               ((∑ σ ∈ pinConfigs Y y, M.prob σ) * (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ))) - 1| ≤
             M_e / m_e - 1) ∧
    (∀ (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β h : ℝ) (hβ : 0 ≤ β),
       letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
       letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
       ∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ)
         (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
         IsConcreteTorusSpectrum w1 w2 R β h S lam ξ →
         ∀ (n : ℕ), 0 < n → ∀ (s0 sn : SpinConfig (TorusRow w1 w2 R)),
           Filter.Tendsto
             (fun t : ℕ =>
               if ht : 1 ≤ t then
                 letI : NeZero (t * R) := neZero_mul_of_ge ht hR
                 ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
                     (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s0 ∧
                     (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = sn),
                   (torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ).prob σ
               else 0)
             Filter.atTop
             (nhds (stationaryLawOfPerron ξ s0 *
               ((markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ) ^ n) s0 sn))) :=
  Proofs.finite_ising_martingale_and_perron_two_row_limit_proof

/-- Section 3.1 → Lemma 4.4 (`P786–804`) sharp-gap theorem on `torusBoxModel`, given the local
finite-box DLR specification `hlocal_dlr`, discharging the
cylinder patch-martingale hypothesis directly via finite-box patch revelation, Bayes, DLR extremal
boundaries, `t → ∞` Perron limit, and `exterior_boundary_comparison`. -/
theorem thm31_finite_box_dlr_to_sharp_gap {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq) (γ : ℝ) (hγ0 : 0 < γ) (hγν : γ < E.ν)
    (spec : ∀ (k w : ℕ) (hw : 1 ≤ w),
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      TransferSpectrum (Fintype.card (SpinConfig (TorusRow w w (seq.R k)))) Fintype.card_pos)
    (lam : ℕ → ∀ w : ℕ, 1 ≤ w → ℝ)
    (ξ : ∀ (k w : ℕ) (hw : 1 ≤ w),
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      SpinConfig (TorusRow w w (seq.R k)) → ℝ)
    (hConcrete : ∀ (k w : ℕ) (hw : 1 ≤ w),
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      IsConcreteTorusSpectrum w w (seq.R k) (seq.β k) (seq.h k)
        (spec k w hw) (lam k w hw) (ξ k w hw))
    (C_pat : ℝ) (hCpat : 0 < C_pat) (k_pat w_pat : ℕ)
    (hlocal_dlr : ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → w_pat ≤ w →
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      let l : ℕ := w / 4
      let d : ℝ := (l : ℝ) - 1
      ∃ (p : ℕ) (g_p : Fin p → E.Geom k d)
        (A_p : Fin p → Bool → Set (E.Ω k))
        (BIdx : Fin p → Type) (_ : ∀ j, Fintype (BIdx j)) (_ : ∀ j, Nonempty (BIdx j))
        (D_p : ∀ j, BIdx j → Set (E.Ω k)) (t0 : ℕ),
        (p : ℝ) ≤ C_pat * (w : ℝ) ^ 2 ∧
        (∀ j e, A_p j e ∈ E.EventB k d (g_p j) ∧ 0 < (E.prob k (A_p j e)).toReal) ∧
        (∀ j b, @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d (g_p j))) (D_p j b) ∧
                0 < (E.prob k (D_p j b)).toReal ∧
                0 < (E.prob k (A_p j true ∩ D_p j b)).toReal ∧
                0 < (E.prob k (A_p j false ∩ D_p j b)).toReal) ∧
        ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t →
          letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
          let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le
          ∃ (U Int Bd : Fin p → Finset (TorusBox w w t (seq.R k))),
            (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
            Finset.univ.biUnion U = torusBoxRow0 w w t (seq.R k) ∧
            ∀ j : Fin p,
              U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
              Disjoint (Int j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
              Disjoint (Bd j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
              (∀ x ∈ Int j, ∀ y : TorusBox w w t (seq.R k), y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
              ∀ (e : Bool) (b : SpinConfig (Bd j)),
                ∃ idx : BIdx j,
                  Mbox.condExpect (Bd j) b
                    (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) =
                  (E.prob k (A_p j e ∩ D_p j idx)).toReal / (E.prob k (D_p j idx)).toReal) :
    ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
      (spec k w hw).HasGapAtLeast γ :=
  Proofs.thm31_finite_box_dlr_to_sharp_gap_proof E γ hγ0 hγν spec lam ξ hConcrete C_pat hCpat k_pat w_pat hlocal_dlr

/-- Section 4.2 (`P641–710`, `P750–766`) same-vertex pinned-prefix Ising model equivalence,
concrete finite-Ising DLR prefix factorization discharging `sec4_additive_patch_revelation_4_2`'s
factorization hypothesis, concrete two-midpoint separation on `torusBoxModel`, and `t → ∞` Perron
limit deriving Lemma 4.3's diagonal Markov transition ratio `(P^n) s s ≤ exp(ε) π s` from the finite
two-row bound, which is a hypothesis. -/
theorem finite_ising_dlr_prefix_factorization_and_two_midpoint_markov :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
       (C : Finset V) (τ : SpinConfig C) (f : SpinConfig V → ℝ),
       (∀ σ₁ σ₂, (∀ v, v ∉ C → σ₁ v = σ₂ v) → f σ₁ = f σ₂) →
       (pinnedPrefixModel M C τ).expect f = M.condExpect C τ f) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
       (A B : Finset V), Disjoint A B →
       ∀ {p q : ℕ}, 1 ≤ p → ∀ (A_pat : Fin p → Finset V),
         (∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) →
         ∀ (hA_union : Finset.univ.biUnion A_pat = A) (M_bd η : ℝ),
           0 < M_bd → 0 ≤ η → (q : ℝ) * (2 * M_bd * η) ≤ 1 / 2 →
           (∀ (i : SpinConfig A) (a : Fin p),
             let C_a := prefixSubset A_pat a.1
             let τ_a := restrictToPrefix A_pat hA_union i a.1
             let M_a := pinnedPrefixModel M C_a τ_a
             let D_a := A_pat a
             let τD := restrictToPatch A_pat hA_union i a
             ∃ (Int_a : Finset V) (L_pat : Fin q → Finset V),
               D_a ⊆ Int_a ∧
               (∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
               let L_a := Finset.univ.biUnion L_pat
               Disjoint Int_a L_a ∧ Disjoint Int_a B ∧ Disjoint L_a B ∧ Disjoint C_a L_a ∧
               (∀ x ∈ Int_a, ∀ y : V, y ∉ Int_a ∪ L_a → M_a.J x y = 0) ∧
               (∀ τL : SpinConfig L_a,
                 M_a.condExpect L_a τL
                   (fun σ => (if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) /
                     (∑ σ' ∈ pinConfigs D_a τD, M_a.prob σ')) ≤ M_bd) ∧
               (∀ (b : Fin q) (u e : Bool),
                 |(M_a.jointMarginalProb (L_pat b) B (fun _ => u) (fun _ => e) /
                   ((∑ σ ∈ pinConfigs B (fun _ => e), M_a.prob σ) *
                    (∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.prob σ))) - 1| ≤ η)) →
           ∀ (Af : Finset (SpinConfig A)) (Df : Finset (SpinConfig B)),
             Af.Nonempty → Df.Nonempty →
             |Real.log (M.jointEventProb A B Af Df /
               (M.jointEventProb A B Af Finset.univ * M.jointEventProb A B Finset.univ Df))| ≤
               16 * (p : ℝ) * (q : ℝ) * (2 * M_bd * η)) ∧
    (∀ (w1 w2 t R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R)
       (β h : ℝ) (hβ : 0 ≤ β) (n : ℕ), 2 ≤ n → n + 2 ≤ t * R →
       letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
       letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
       letI : NeZero (t * R) := neZero_mul_of_ge ht hR
       torusBoxRow0 w1 w2 t R ⊆ torusBoxIntArc w1 w2 t R n ∧
       Disjoint (torusBoxIntArc w1 w2 t R n) (torusBoxMidLayers w1 w2 t R n) ∧
       Disjoint (torusBoxIntArc w1 w2 t R n) (torusBoxRowAt w1 w2 t R n) ∧
       Disjoint (torusBoxMidLayers w1 w2 t R n) (torusBoxRowAt w1 w2 t R n) ∧
       ∀ x ∈ torusBoxIntArc w1 w2 t R n, ∀ y : TorusBox w1 w2 t R,
         y ∉ torusBoxIntArc w1 w2 t R n ∪ torusBoxMidLayers w1 w2 t R n →
         (torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ).J x y = 0) ∧
    (∀ (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β h : ℝ) (hβ : 0 ≤ β),
       letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
       letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
       ∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ)
         (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
         IsConcreteTorusSpectrum w1 w2 R β h S lam ξ →
         ∀ (n : ℕ), 0 < n → ∀ (ε : ℝ), 0 ≤ ε → ∀ (t0 : ℕ),
           (∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → n < t * R →
             letI : NeZero (t * R) := neZero_mul_of_ge ht hR
             let Mbox := torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ
             ∀ s : SpinConfig (TorusRow w1 w2 R),
               (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
                   (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s ∧
                   (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = s), Mbox.prob σ) ≤
               Real.exp ε *
                 ((∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
                     (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s), Mbox.prob σ) *
                  (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
                     (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = s), Mbox.prob σ))) →
           ∀ s : SpinConfig (TorusRow w1 w2 R),
             ((markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ) ^ n) s s ≤
               Real.exp ε * stationaryLawOfPerron ξ s ∧
             (ε ≤ 1 / 2 →
               ((markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ) ^ n) s s ≤
                 (1 + 2 * ε) * stationaryLawOfPerron ξ s)) :=
  Proofs.finite_ising_dlr_prefix_factorization_and_two_midpoint_markov_proof

/-- Unified Section 3 → Section 4 → Section 5 deduction on identical concrete 3D Ising torus
spectra: derives both `TorusCountSystem.markov_ratio_at_lw` and
`TorusCountSystem.cylinder_patch_revelation_bayes` from an `ExteriorComparisonSystem` family,
canonical `torusBoxModel` local DLR specification, and finite-box Eq. `(4.2)` two-row ratio bounds,
and proves Theorem 4.1 (`torus_state_count`) and Proposition 5.3 (`all_shells_below_threshold` for
any `AllShellsSystem` sharing that constructed `TorusCountSystem`). -/
theorem thm31_dlr_to_torus_state_count_and_shells_unified {reg : Regime}
    {seq : RegimeSequence reg} (m : ℝ) (hm : 0 < m)
    (E : ∀ ν : ℝ, 0 < ν → ν < m → ExteriorComparisonSystem reg seq)
    (hE_ν : ∀ ν (h1 : 0 < ν) (h2 : ν < m), (E ν h1 h2).ν = ν)
    (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
        (torusConfig_card_pos seq k w1 w2 hw1 hw2))
    (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
    (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ)
    (isConcrete : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
        (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2))
    (hlocal_dlr : ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < m),
      ∃ C_pat : ℝ, ∃ k_pat w_pat : ℕ, 0 < C_pat ∧
        ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → w_pat ≤ w →
          letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
          let l : ℕ := w / 4
          let d : ℝ := (l : ℝ) - 1
          ∃ (p : ℕ) (g_p : Fin p → (E ν hν0 hνm).Geom k d)
            (A_p : Fin p → Bool → Set ((E ν hν0 hνm).Ω k))
            (BIdx : Fin p → Type) (_ : ∀ j, Fintype (BIdx j)) (_ : ∀ j, Nonempty (BIdx j))
            (D_p : ∀ j, BIdx j → Set ((E ν hν0 hνm).Ω k)) (t0 : ℕ),
            (p : ℝ) ≤ C_pat * (w : ℝ) ^ 2 ∧
            (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
            (∀ j b, @MeasurableSet ((E ν hν0 hνm).Ω k)
                (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j))) (D_p j b) ∧
                0 < ((E ν hν0 hνm).prob k (D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b)).toReal) ∧
            ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t →
              letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
              let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k)
                (seq.β k) (seq.h k) (seq.β_pos k).le
              ∃ (U Int Bd : Fin p → Finset (TorusBox w w t (seq.R k))),
                (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
                Finset.univ.biUnion U = torusBoxRow0 w w t (seq.R k) ∧
                ∀ j : Fin p,
                  U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
                  Disjoint (Int j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  Disjoint (Bd j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  (∀ x ∈ Int j, ∀ y : TorusBox w w t (seq.R k), y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
                  ∀ (e : Bool) (b : SpinConfig (Bd j)),
                    ∃ idx : BIdx j,
                      Mbox.condExpect (Bd j) b
                        (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) =
                      ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j idx)).toReal /
                        ((E ν hν0 hνm).prob k (D_p j idx)).toReal)
    (C_box : ℝ) (hCbox : 0 < C_box) (w_thresh k_thresh : ℕ → ℕ)
    (hfinite_box_4_2 : ∀ K : ℕ, 1 ≤ K →
      ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        w_thresh K ≤ w → k_thresh K ≤ k →
        let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
        lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
        let ε := C_box * (w : ℝ) ^ 4 * Real.exp (-(m / 2) * (lw : ℝ) / 8)
        2 * ε ≤ 1 / 2 →
        0 < lw →
        ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → seq.R k * lw < t * seq.R k →
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
          let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          ∀ s : SpinConfig (TorusRow w1 w2 (seq.R k)),
            (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s ∧
                (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
              Mbox.prob σ) ≤
            Real.exp ε *
              ((∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                  (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s), Mbox.prob σ) *
               (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                  (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
                Mbox.prob σ))) :
    ∃ T : TorusCountSystem reg seq,
      T.m = m ∧
      (∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        T.spec k w1 w2 hw1 hw2 = spec k w1 w2 hw1 hw2) ∧
      (∀ y : ℝ, 0 < y → y < 2 * m →
        ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
          ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
            ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
              C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
      (∀ {PhysSpace : Type} [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
         [CompleteSpace PhysSpace] (S : AllShellsSystem reg seq PhysSpace),
         S.torus = T →
         ∀ b : ℝ, b < 2 * m →
           FiniteShellsUpTo S.massSpec S.multiplicity m b ∧
           (∀ lam ∈ S.massSpec ∩ Set.Icc m b,
             IsolatedInMassSpec S.massSpec lam ∧ 0 < S.multiplicity lam ∧ S.multiplicity lam < ⊤) ∧
           IsolatedInMassSpec S.massSpec m ∧
           0 < S.multiplicity m ∧ S.multiplicity m < ⊤) :=
  Proofs.thm31_dlr_to_torus_state_count_and_shells_unified_proof m hm E hE_ν spec perron
    perronVec isConcrete hlocal_dlr C_box hCbox w_thresh k_thresh hfinite_box_4_2

/-- Section 2 (`P155–190`, `P260–272`) two-approach common limiting characteristic values on mapped
tests given fixed-cutoff agreement (via `cutoff_diagonal_limit` and `continuity_bridge`), tilted
quotient limit & finite second-moment weight tail, and two-spin four-configuration mixed
finite-difference uniqueness of `FiniteIsingModel` couplings and fields from `hamiltonian`. -/
theorem sec2_common_limit_and_hamiltonian_uniqueness :
    (∀ {reg₁ reg₂ : Regime} {seq₁ : RegimeSequence reg₁} {seq₂ : RegimeSequence reg₂}
       {Phys₁ Phys₂ Test : Type}
       (B₁ : BulkScalingSystem reg₁ seq₁ Phys₁) (B₂ : BulkScalingSystem reg₂ seq₂ Phys₂)
       (f₁ : Test → B₁.Test) (f₂ : Test → B₂.Test),
       (∀ (M : ℕ) (f : Test), B₁.charFn_lim_M M (f₁ f) = B₂.charFn_lim_M M (f₂ f)) →
       ∃ (X₁ : B₁.LimitLaw) (X₂ : B₂.LimitLaw),
         (∀ f : B₁.Test, Filter.Tendsto (fun k => B₁.charFn_R k f) Filter.atTop (nhds (B₁.lawCharFn X₁ f))) ∧
         (∀ f : B₂.Test, Filter.Tendsto (fun k => B₂.charFn_R k f) Filter.atTop (nhds (B₂.lawCharFn X₂ f))) ∧
         ∀ f : Test, B₁.lawCharFn X₁ (f₁ f) = B₂.lawCharFn X₂ (f₂ f)) ∧
    ((∀ (N : ℕ → ℂ) (D : ℕ → ℝ) (N_lim : ℂ) (D_lim : ℝ),
        0 < D_lim → Filter.Tendsto N Filter.atTop (nhds N_lim) →
        Filter.Tendsto D Filter.atTop (nhds D_lim) →
        Filter.Tendsto (fun k => N k / (D k : ℂ)) Filter.atTop (nhds (N_lim / (D_lim : ℂ)))) ∧
     (∀ {α : Type} [Fintype α] (p W : α → ℝ) (K T : ℝ),
        (∀ a, 0 ≤ p a) → (∀ a, 0 ≤ W a) → 0 < T →
        (∑ a, p a * (W a) ^ 2) ≤ K →
        (∑ a, p a * (if T < W a then W a else 0)) ≤ K / T)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M₁ M₂ : FiniteIsingModel V),
       (∀ σ : SpinConfig V, M₁.hamiltonian σ = M₂.hamiltonian σ) →
       (∀ x y : V, M₁.J x y = M₂.J x y) ∧ (∀ x : V, M₁.h x = M₂.h x)) :=
  Proofs.sec2_common_limit_and_hamiltonian_uniqueness_proof

/-- Section 2.2 (`P265–282`) finite-volume local-tilt cutoff comparison on `FiniteIsingModel V` for an
added field `δh ≥ 0`:
stochastic dominance, single-spin & smear mean shifts, unconditional coupling-free characteristic-
function cutoff bound via phase rotation + FKG, and paired `L¹` smear difference under any
increasing coupling `γ`. -/
theorem finite_ising_local_tilt_cutoff_bound {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (δh : V → ℝ) (hδh : ∀ j : V, 0 ≤ δh j)
    (G : V → V → ℝ)
    (hG_dom : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : V,
      (tiltedFiniteIsing M δh t).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G i j)
    (f : V → ℝ) :
    let M1 := tiltedFiniteIsing M δh 1
    let X_f : SpinConfig V → ℝ := fun σ => ∑ i : V, f i * spinVal (σ i)
    (∀ g : SpinConfig V → ℝ, Monotone g → M.expect g ≤ M1.expect g) ∧
    (∀ i : V,
      0 ≤ M1.expect (fun σ => spinVal (σ i)) - M.expect (fun σ => spinVal (σ i)) ∧
      M1.expect (fun σ => spinVal (σ i)) - M.expect (fun σ => spinVal (σ i)) ≤
        ∑ j : V, δh j * G i j) ∧
    |M1.expect X_f - M.expect X_f| ≤ ∑ i : V, |f i| * (∑ j : V, δh j * G i j) ∧
    ‖(∑ τ : SpinConfig V, (M1.prob τ : ℂ) * Complex.exp (Complex.I * (X_f τ : ℂ))) -
      (∑ σ : SpinConfig V, (M.prob σ : ℂ) * Complex.exp (Complex.I * (X_f σ : ℂ)))‖ ≤
      ∑ i : V, |f i| * (∑ j : V, δh j * G i j) ∧
    (∀ γ : SpinConfig V → SpinConfig V → ℝ,
      (∀ σ τ, 0 ≤ γ σ τ) →
      (∀ σ τ, ¬ (σ ≤ τ) → γ σ τ = 0) →
      (∀ σ, (∑ τ : SpinConfig V, γ σ τ) = M.prob σ) →
      (∀ τ, (∑ σ : SpinConfig V, γ σ τ) = M1.prob τ) →
      (∑ σ : SpinConfig V, ∑ τ : SpinConfig V, γ σ τ * |X_f τ - X_f σ|) ≤
        ∑ i : V, |f i| * (∑ j : V, δh j * G i j)) :=
  Proofs.finite_ising_local_tilt_cutoff_bound_proof M δh hδh G hG_dom f

/-- Section 2.2 (`P158–164, P265–282`) thermal-regime uniform cutoff kernel-sum bound
`441 |u| P_f / M²` for arbitrary Schwartz tests (uniform in lattice scale `R ≥ 3` and finite box
`Λ ⊆ [-L, L]³`), via elementary 1D telescoping `∑_{|k|≤L} (1 + |k|/R)^{-2} ≤ 1 + 2R ≤ 3R`. -/
theorem sec2_thermal_uniform_cutoff_441_bound :
    (∀ (R L : ℕ), 1 ≤ R →
      (∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 + |(k : ℝ)| / (R : ℝ))⁻¹ ^ 2) ≤ 1 + 2 * (R : ℝ) ∧
      (∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 + |(k : ℝ)| / (R : ℝ))⁻¹ ^ 2) ≤ 3 * (R : ℝ)) ∧
    (∀ (R L : ℕ), 3 ≤ R →
      ∀ (Λ : Finset (ℤ × ℤ × ℤ)),
      (∀ i ∈ Λ, i.1 ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ∧
                i.2.1 ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ∧
                i.2.2 ∈ Finset.Icc (-(L : ℤ)) (L : ℤ)) →
      ∀ (ξ χ S u M P_f : ℝ),
      0 < χ → S ^ 2 = (R : ℝ) ^ 3 * χ → 0 ≤ ξ → ξ / (R : ℝ) ≤ 7 / 6 → 0 < M → 0 ≤ P_f →
      ∀ (G : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ) (c_M : (ℤ × ℤ × ℤ) → ℝ)
        (f : (ℝ × ℝ × ℝ) → ℝ),
      (∀ i ∈ Λ, ∀ j ∈ Λ, 0 ≤ G i j) →
      (∀ i ∈ Λ, (∑ j ∈ Λ, G i j) ≤ χ) →
      (∀ i ∈ Λ, (∑ j ∈ Λ,
        (((j.1 - i.1 : ℤ) : ℝ) ^ 2 + ((j.2.1 - i.2.1 : ℤ) : ℝ) ^ 2 +
          ((j.2.2 - i.2.2 : ℤ) : ℝ) ^ 2) * G i j) ≤ 6 * χ * ξ ^ 2) →
      (∀ j ∈ Λ, 0 ≤ c_M j) →
      (∀ j ∈ Λ, c_M j ≤
        (((j.1 : ℝ) ^ 2 + (j.2.1 : ℝ) ^ 2 + (j.2.2 : ℝ) ^ 2) / (M * (R : ℝ)) ^ 2)) →
      (∀ x : ℝ × ℝ × ℝ,
        (1 + (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * |f x| *
          ((1 + |x.1|) ^ 2 * (1 + |x.2.1|) ^ 2 * (1 + |x.2.2|) ^ 2) ≤ P_f) →
      (∑ i ∈ Λ, (|f ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))| / |S|) *
        (∑ j ∈ Λ, (|u| * c_M j / |S|) * G i j)) ≤ 441 * |u| * P_f / M ^ 2) :=
  Proofs.sec2_thermal_uniform_cutoff_441_bound_proof

/-- Remark 5.1 (`P933–955`) Griffiths' First Inequality (GKS-I) and joint-test domination on any
finite ferromagnetic Ising model `M` with nonnegative site fields `h ≥ 0`. -/
theorem finite_ising_griffiths_first_inequality {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (hh : ∀ i : V, 0 ≤ M.h i) :
    (∀ (j : ℕ) (I : Fin j → V), 0 ≤ M.expect (fun σ => ∏ k : Fin j, spinVal (σ (I k)))) ∧
    (∀ (j : ℕ) (g : (Fin j → V) → ℝ) (q : V → ℝ) (M_g : ℝ),
      (∀ v : V, 0 ≤ q v) → 0 ≤ M_g →
      (∀ x : Fin j → V, |g x| ≤ M_g * ∏ k : Fin j, q (x k)) →
      |∑ x : Fin j → V, g x * M.expect (fun σ => ∏ k : Fin j, spinVal (σ (x k)))| ≤
        M_g * M.expect (fun σ => (∑ v : V, q v * spinVal (σ v)) ^ j)) :=
  Proofs.finite_ising_griffiths_first_inequality_proof M hh

/-- Section 3.1 (`P401–429`, Eq. `(3.2)`) interior-field restoration on `FiniteIsingModel V`:
if the interior field is small enough (`hsmall`: `(2 + K √V_Z) √V_Y ≤ η / 2`, where `V_Y` and `V_Z`
bound the variances along the field path), the local-test inequality `(3.2)` with `η/2` gives `(3.2)`
with `η`. The changes of `pinOsc f B` and of the covariance with `Z_B` are bounded too. -/
theorem sec3_interior_field_restoration {V : Type*} [Fintype V] [DecidableEq V]
    (M0 : FiniteIsingModel V) (h_in : V → ℝ) (B : Finset V)
    (f Z_B : SpinConfig V → ℝ) (D_f V_Y V_Z η K : ℝ)
    (hDf : 0 ≤ D_f) (hVY : 0 ≤ V_Y) (hVZ : 0 ≤ V_Z) (hK : 0 ≤ K)
    (hf_osc : ∀ σ τ : SpinConfig V, |f σ - f τ| ≤ D_f)
    (hVarY : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (tiltedFiniteIsing M0 h_in t).cov
        (fun σ => ∑ i : V, h_in i * spinVal (σ i))
        (fun σ => ∑ i : V, h_in i * spinVal (σ i)) ≤ V_Y)
    (hCondVarY : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : Bool,
      let Mt := tiltedFiniteIsing M0 h_in t
      let Y : SpinConfig V → ℝ := fun σ => ∑ i : V, h_in i * spinVal (σ i)
      Mt.condExpect B (fun _ => e) (fun σ => (Y σ - Mt.condExpect B (fun _ => e) Y) ^ 2) ≤ V_Y)
    (hVarZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, (tiltedFiniteIsing M0 h_in t).cov Z_B Z_B ≤ V_Z)
    (h0 : M0.pinOsc f B ≤ (η / 2) * D_f + K * M0.cov f Z_B)
    (hsmall : (2 + K * Real.sqrt V_Z) * Real.sqrt V_Y ≤ η / 2) :
    let M1 := tiltedFiniteIsing M0 h_in 1
    |M1.pinOsc f B - M0.pinOsc f B| ≤ 2 * D_f * Real.sqrt V_Y ∧
    |M1.cov f Z_B - M0.cov f Z_B| ≤ D_f * Real.sqrt V_Z * Real.sqrt V_Y ∧
    M1.pinOsc f B ≤ η * D_f + K * M1.cov f Z_B :=
  Proofs.sec3_interior_field_restoration_proof M0 h_in B f Z_B D_f V_Y V_Z η K
    hDf hVY hVZ hK hf_osc hVarY hCondVarY hVarZ h0 hsmall

/-- Section 3.3 (`P515–561`) `k`-step two-shell induction for arbitrary `α > 0` on non-overlapping
centers `dist z ≥ (1 - 2 ρ) s`, matching `ExteriorComparisonSystem`'s exact double-floor exponent
and conditional exponential decay when `α ≤ exp(-ν (1 + 2 ρ) s)`. -/
theorem sec3_k_step_two_shell_induction {X : Type*}
    (D dist : X → ℝ) (ρ c1 c2 α M_term : ℝ) (s d_shift : ℕ)
    (hρ0 : 0 < ρ) (hρq : ρ < 1 / 4) (hs : 1 ≤ s)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hα0 : 0 < α) (hc12 : c1 * c2 ≤ α)
    (hM_nn : 0 ≤ M_term) (hD_nn : ∀ z : X, 0 ≤ D z)
    (hD_term : ∀ z : X, (1 - 2 * ρ) * (s : ℝ) ≤ dist z → D z ≤ M_term)
    (htwo_shell : ∀ z : X, 2 * (s : ℝ) ≤ dist z →
      ∃ E_val : ℝ, 0 ≤ E_val ∧ D z ≤ c1 * E_val ∧
        ∃ w : X, dist z - (1 + 2 * ρ) * (s : ℝ) ≤ dist w ∧ E_val ≤ c2 * D w) :
    (∀ (n : ℕ) (z : X), (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
      2 * (s : ℝ) + (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) ≤ dist z ∨ n = 0 →
      D z ≤ M_term * α ^ n) ∧
    (∀ (z : X) (d : ℝ), ((d_shift + 2 * s + 1 : ℕ) : ℝ) ≤ d → d ≤ dist z →
      let n := Nat.floor (((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ)))
      D z ≤ M_term * α ^ n ∧
      (∀ ν : ℝ, 0 < ν → α ≤ Real.exp (-ν * (1 + 2 * ρ) * (s : ℝ)) →
        D z ≤ (M_term * Real.exp (ν * (1 + (d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ)))) *
          Real.exp (-ν * d))) :=
  Proofs.sec3_k_step_two_shell_induction_proof D dist ρ c1 c2 α M_term s d_shift
    hρ0 hρq hs hc1 hc2 hα0 hc12 hM_nn hD_nn hD_term htwo_shell

/-- Section 5.1 Eq. `(5.1)` (`P908–931`) sub-Gaussian MGF-to-`L^q` bound (`q ≥ 1`, `σ ≥ 0`) &
`j`-fold Hölder derivation of `schwinger_holder_bound` for all `j : ℕ` (including `j = 0`). -/
theorem sec5_subgaussian_lq_and_holder_schwinger :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
       [MeasureTheory.IsProbabilityMeasure μ]
       (Y : Ω → ℝ) (σ m : ℝ), 0 ≤ σ →
       MeasureTheory.AEStronglyMeasurable Y μ →
       (∀ t : ℝ, MeasureTheory.Integrable (fun ω => Real.exp (t * Y ω)) μ ∧
         (∫ ω, Real.exp (t * Y ω) ∂μ) ≤ Real.exp ((1 / 2 : ℝ) * σ ^ 2 * t ^ 2)) →
       ∀ q : ℝ, 1 ≤ q →
         MeasureTheory.Integrable (fun ω => |Y ω| ^ q) μ ∧
         (∫ ω, |Y ω| ^ q ∂μ) ^ (1 / q) ≤ 2 * σ * Real.sqrt q ∧
         MeasureTheory.Integrable (fun ω => |Y ω + m| ^ q) μ ∧
         (∫ ω, |Y ω + m| ^ q ∂μ) ^ (1 / q) ≤ |m| + 2 * σ * Real.sqrt q) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
       [MeasureTheory.IsProbabilityMeasure μ]
       (j : ℕ) (Y : Fin j → Ω → ℝ) (m σ p : Fin j → ℝ) (C : ℝ),
       0 ≤ C → (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ σ i) →
       (∀ i, |m i| ≤ C * p i) → (∀ i, σ i ≤ C * p i) →
       (∀ i, MeasureTheory.AEStronglyMeasurable (Y i) μ) →
       (∀ i t, MeasureTheory.Integrable (fun ω => Real.exp (t * Y i ω)) μ ∧
         (∫ ω, Real.exp (t * Y i ω) ∂μ) ≤ Real.exp ((1 / 2 : ℝ) * (σ i) ^ 2 * t ^ 2)) →
       MeasureTheory.Integrable (fun ω => ∏ i : Fin j, (Y i ω + m i)) μ ∧
       |∫ ω, (∏ i : Fin j, (Y i ω + m i)) ∂μ| ≤
         (3 * C * Real.sqrt ((j : ℝ) + 1)) ^ j * ∏ i : Fin j, p i) :=
  Proofs.sec5_subgaussian_lq_and_holder_schwinger_proof

/-- Section 5.1 (`P997–1013`) coincident-time slab removal: exact coincident-tuple count
`≤ C(j, 2)(2r + 1) M^{j-1}`, pointwise 2D spatial-kernel dominance (`xs ≠ ys`), `L²` bound `O_j(δ)`
for the coincident sum (given per-slab `L^{2j}` norms `≤ C_j δ` and `M δ ≤ T_0`, with a constant that
also depends on `r` and `T_0`), and unique strict ordering
permutation `σ ∈ S_j` for every non-coincident tuple. -/
theorem sec5_coincident_slab_removal :
    (∀ (j M r : ℕ), 2 ≤ j →
      (Finset.univ.filter (fun α : Fin j → Fin M =>
        ∃ u v : Fin j, u ≠ v ∧ |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)| ≤ (r : ℤ))).card ≤
        Nat.choose j 2 * (2 * r + 1) * M ^ (j - 1)) ∧
    (∀ (xt yt : ℝ) (xs ys : ℝ × ℝ) (Δ : ℝ), 0 < Δ → xs ≠ ys →
      ((xt - yt) ^ 2 + (xs.1 - ys.1) ^ 2 + (xs.2 - ys.2) ^ 2) ^ (-Δ) ≤
        ((xs.1 - ys.1) ^ 2 + (xs.2 - ys.2) ^ 2) ^ (-Δ)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
       (j M r : ℕ), 2 ≤ j →
       ∀ (X : Fin j → Fin M → Ω → ℝ) (C_j δ T_0 : ℝ),
       0 ≤ C_j → 0 ≤ δ → (M : ℝ) * δ ≤ T_0 →
       (∀ u a, MeasureTheory.AEStronglyMeasurable (X u a) μ) →
       (∀ u a, MeasureTheory.Integrable (fun ω => |X u a ω| ^ (2 * j)) μ) →
       (∀ u a, (∫ ω, |X u a ω| ^ (2 * j) ∂μ) ^ (1 / ((2 * j : ℕ) : ℝ)) ≤ C_j * δ) →
       let Coinc := Finset.univ.filter (fun α : Fin j → Fin M =>
         ∃ u v : Fin j, u ≠ v ∧ |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)| ≤ (r : ℤ))
       (MeasureTheory.Integrable (fun ω => |∑ α ∈ Coinc, ∏ u : Fin j, X u (α u) ω| ^ (2 : ℝ)) μ ∧
         (∫ ω, |∑ α ∈ Coinc, ∏ u : Fin j, X u (α u) ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
           (Nat.choose j 2 : ℝ) * (2 * (r : ℝ) + 1) * T_0 ^ (j - 1) * C_j ^ j * δ) ∧
       (∀ α : Fin j → Fin M, α ∉ Coinc →
         ∃! σ : Equiv.Perm (Fin j), StrictMono (α ∘ σ))) :=
  Proofs.sec5_coincident_slab_removal_proof

/-- Section 5.2 (`P1120–1155`) true singular-value trace-norm triangle inequality, Frobenius
`N √N δ` bound, end-to-end Eq. `(5.2)` Ky Fan rank lower bound, and direct dyadic rank
contradiction deriving `False` via `sampling_rank_contradiction`. -/
theorem sec5_trace_norm_rank_contradiction_from_5_2 :
    (∀ {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ),
       matrixTraceNorm (X + Y) ≤ matrixTraceNorm X + matrixTraceNorm Y) ∧
    (∀ {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ) (δ : ℝ), 0 ≤ δ →
       (∀ p q : Fin N, ‖E p q‖ ≤ δ) →
       matrixTraceNorm E ≤ (N : ℝ) * Real.sqrt (N : ℝ) * δ) ∧
    (∀ {PhysSpace : Type} [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
       {N M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM)
       (y t_R α ε δ_G δ_D : ℝ), 0 ≤ ε → 0 ≤ δ_G → 0 ≤ δ_D → 0 ≤ t_R →
       ∀ (v aVec : Fin N → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace),
       (∀ p q : Fin N, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0) →
       (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) →
       (∀ p : Fin N, α ≤ (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re) →
       (∀ p : Fin N, ‖aVec p - v p‖ ≤ ε) →
       ∀ (a_R : Fin N → Fin M → ℂ),
       (∀ p q : Fin N,
         ‖(∑ r : Fin M, star (a_R p r) * a_R q r) - @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤ δ_G) →
       (∀ p q : Fin N,
         ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
           @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤ δ_D) →
       let β_R := Real.exp (-t_R * y)
       let η := (2 + ε) * ε
       (N : ℝ) * (α - β_R - (2 + β_R) * η) - (N : ℝ) * δ_D -
         (β_R * (N : ℝ) + (N : ℝ) * Real.sqrt (N : ℝ)) * δ_G ≤ (S.eigCount y : ℝ)) ∧
    (∀ {PhysSpace : Type} [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
       (C_y a y α ε δ : ℝ), 0 < C_y → 0 < a → 0 ≤ ε → 0 < δ →
       (∀ n : ℕ, 1 ≤ n → ∃ w_s : ℕ, ∀ j : ℕ, w_s ≤ 2 ^ j →
         let w := 2 ^ j
         let Nw := n * (Nat.floor (a * (w : ℝ) / (4 * Real.pi))) ^ 2
         ∃ (M : ℕ) (hM : 0 < M) (S : TransferSpectrum M hM) (t_R δ_G δ_D : ℝ),
           0 ≤ t_R ∧ 0 ≤ δ_G ∧ 0 ≤ δ_D ∧
           (S.eigCount y : ℝ) ≤ C_y * (w : ℝ) ^ 2 ∧
           (Nw : ℝ) * δ ≤ (Nw : ℝ) * (α - Real.exp (-t_R * y) - (2 + Real.exp (-t_R * y)) * ((2 + ε) * ε)) -
             (Nw : ℝ) * δ_D - (Real.exp (-t_R * y) * (Nw : ℝ) + (Nw : ℝ) * Real.sqrt (Nw : ℝ)) * δ_G ∧
           ∃ (v aVec : Fin Nw → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace) (a_R : Fin Nw → Fin M → ℂ),
             (∀ p q : Fin Nw, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0) ∧
             (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) ∧
             (∀ p : Fin Nw, α ≤ (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re) ∧
             (∀ p : Fin Nw, ‖aVec p - v p‖ ≤ ε) ∧
             (∀ p q : Fin Nw,
               ‖(∑ r : Fin M, star (a_R p r) * a_R q r) - @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤ δ_G) ∧
             (∀ p q : Fin Nw,
               ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
                 @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤ δ_D)) →
       False) :=
  Proofs.sec5_trace_norm_rank_contradiction_from_5_2_proof

/-- Section 5.4 (`P1262–1291`) bounded-operator asymptotic commutator-error Wick contraction,
exact off-velocity-cone Haag–Ruelle phase gradient & `P1277` lower bound
`(1 + √2 + δ) ‖g‖ ≥ δ (‖x‖ + |t|)`, and `N`-fold non-stationary-phase IBP `O(|t|^{-N})` decay. -/
theorem sec5_asymptotic_wick_and_nonstationary_ibp :
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       (Ω : H), ‖Ω‖ = 1 →
       ∀ (B B_adj : H →L[ℂ] H) (L_B L_C : List (H →L[ℂ] H)) (M η : ℝ),
       1 ≤ M → 0 ≤ η →
       (∀ x y : H, @inner ℂ H _ (B x) y = @inner ℂ H _ x (B_adj y)) →
       B_adj Ω = 0 →
       (∀ T ∈ L_C, ‖T‖ ≤ M) →
       (∀ T ∈ L_C, ∀ v : H, ‖B_adj (T v) - T (B_adj v)‖ ≤ η * ‖v‖) →
       ‖@inner ℂ H _ (B (opProdApply L_B Ω)) (opProdApply L_C Ω)‖ ≤
         ‖opProdApply L_B Ω‖ * ((L_C.length : ℝ) * M ^ L_C.length * η)) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       (Ω : H), ‖Ω‖ = 1 →
       ∀ (M η : ℝ), 1 ≤ M → 0 ≤ η →
       ∀ (pairs : List ((H →L[ℂ] H) × (H →L[ℂ] H) × (H →L[ℂ] H))),
       (∀ p ∈ pairs, ‖p.1‖ ≤ M ∧ ‖p.2.1‖ ≤ M ∧ ‖p.2.2‖ ≤ M) →
       (∀ p ∈ pairs, ∀ x y : H, @inner ℂ H _ (p.1 x) y = @inner ℂ H _ x (p.2.1 y)) →
       (∀ p ∈ pairs, p.2.1 (p.2.2 Ω) = @inner ℂ H _ (p.1 Ω) (p.2.2 Ω) • Ω) →
       (∀ i j : Fin pairs.length, i ≠ j → ∀ v : H,
         ‖(pairs.get i).2.1 ((pairs.get j).2.2 v) - (pairs.get j).2.2 ((pairs.get i).2.1 v)‖ ≤ η * ‖v‖) →
       (∀ i j : Fin pairs.length, i ≠ j → ∀ v : H,
         ‖(pairs.get i).2.2 ((pairs.get j).2.2 v) - (pairs.get j).2.2 ((pairs.get i).2.2 v)‖ ≤ η * ‖v‖) →
       ‖@inner ℂ H _ (opProdApply (pairs.map Prod.fst) Ω)
           (opProdApply (pairs.map (fun p => p.2.2)) Ω) -
         (pairs.map (fun p => @inner ℂ H _ (p.1 Ω) (p.2.2 Ω))).prod‖ ≤
         (2 * (pairs.length : ℝ) ^ 2 * M ^ (3 * pairs.length)) * η) ∧
    ((∀ (lam k0 k1 k2 t x0 x1 x2 : ℝ), 0 < lam →
       let ω := Real.sqrt (lam ^ 2 + k1 ^ 2 + k2 ^ 2)
       HasDerivAt (fun u : ℝ => (x0 - t) * u - x1 * k1 - x2 * k2 + t * ω) (x0 - t) k0 ∧
       HasDerivAt (fun u : ℝ => (x0 - t) * k0 - x1 * u - x2 * k2 +
         t * Real.sqrt (lam ^ 2 + u ^ 2 + k2 ^ 2)) (-x1 + t * k1 / ω) k1 ∧
       HasDerivAt (fun u : ℝ => (x0 - t) * k0 - x1 * k1 - x2 * u +
         t * Real.sqrt (lam ^ 2 + k1 ^ 2 + u ^ 2)) (-x2 + t * k2 / ω) k2 ∧
       (x0 - t) ^ 2 + (-x1 + t * k1 / ω) ^ 2 + (-x2 + t * k2 / ω) ^ 2 =
         (x0 - t) ^ 2 + (x1 - t * k1 / ω) ^ 2 + (x2 - t * k2 / ω) ^ 2) ∧
     (∀ (x0 x1 x2 v1 v2 t δ : ℝ), 0 < δ → v1 ^ 2 + v2 ^ 2 ≤ 1 →
       let gnorm := Real.sqrt ((x0 - t) ^ 2 + (x1 - t * v1) ^ 2 + (x2 - t * v2) ^ 2)
       let xnorm := Real.sqrt (x0 ^ 2 + x1 ^ 2 + x2 ^ 2)
       δ * |t| ≤ gnorm →
       δ * (xnorm + |t|) ≤ (1 + Real.sqrt 2 + δ) * gnorm)) ∧
    (∀ (a b : ℝ), a ≤ b → ∀ (N : ℕ) (φ φ' : ℝ → ℝ) (h : Fin (N + 1) → ℝ → ℂ),
       (∀ k ∈ Set.Icc a b, HasDerivAt φ (φ' k) k) →
       (∀ k ∈ Set.Icc a b, φ' k ≠ 0) →
       ContinuousOn φ (Set.Icc a b) →
       (∀ m : Fin (N + 1), ContinuousOn (h m) (Set.Icc a b)) →
       (∀ m : Fin N, ∀ k ∈ Set.Icc a b,
         HasDerivAt (fun x => h m.castSucc x / (Complex.I * (φ' x : ℂ))) (h m.succ k) k) →
       (∀ m : Fin N, h m.castSucc a = 0 ∧ h m.castSucc b = 0) →
       ∀ t : ℝ, t ≠ 0 →
         ‖∫ k in a..b, h 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
           (∫ k in a..b, ‖h ⟨N, Nat.lt_succ_self N⟩ k‖) / |t| ^ N) :=
  Proofs.sec5_asymptotic_wick_and_nonstationary_ibp_proof

/-- Section 5.4 (`P1241–1260, P1297–1309`) kinematic Eq. `(5.4)` mass-interval exclusion,
vacuum-line scalar extraction, finite-word-length unbounded-domain scalar-swap Wick contraction
(no operator-norm bound `M`; swap errors capped to word length `≤ 2 * pairs.length` /
`= L_B.length + 1 + L_C.length`), and multilinear velocity-partition Cook limits along any filter
`l` (`atTop` or `atBot`): given the assumed matching alternatives, the inner product tends to
`r! bosonicSymInner` and, for equal sums, the norm tends to the square root of its real part
(physical dense-domain identification is not part of this theorem). -/
theorem sec5_exact_pair_and_velocity_partition_cook_limit :
    (∀ (m a b : ℝ) (k l : MinkowskiVec),
       0 < m → 0 < a → a < b → b - a < m →
       k.IsFutureTimelike → l.IsFutureTimelike →
       a ^ 2 < k.normSq → k.normSq < b ^ 2 →
       a ^ 2 < l.normSq → l.normSq < b ^ 2 →
       (k.sub l).normSq < m ^ 2) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       (Ω : H), ‖Ω‖ = 1 →
       ∀ (B B_adj C : H →L[ℂ] H),
       (∀ x y : H, @inner ℂ H _ (B x) y = @inner ℂ H _ x (B_adj y)) →
       (∃ c : ℂ, B_adj (C Ω) = c • Ω) →
       B_adj (C Ω) = @inner ℂ H _ (B Ω) (C Ω) • Ω) ∧
    ((∀ {α : Type*} (W : List α → ℂ) (b : α) (L_B L_C : List α) (η : ℝ),
       W ((L_B ++ L_C) ++ [b]) = 0 →
       (∀ P Q : List α, P.length + Q.length + 2 = L_B.length + 1 + L_C.length →
         ∀ x ∈ L_C, ‖W (P ++ b :: x :: Q) - W (P ++ x :: b :: Q)‖ ≤ η) →
       ‖W (L_B ++ b :: L_C)‖ ≤ (L_C.length : ℝ) * η) ∧
     (∀ {α : Type*} (W : List α → ℂ) (K η : ℝ), 1 ≤ K → 0 ≤ η → W [] = 1 →
       ∀ (pairs : List (α × α × ℂ)),
       (∀ p ∈ pairs, ‖p.2.2‖ ≤ K) →
       (∀ p ∈ pairs, ∀ L : List α, L.length + 2 ≤ 2 * pairs.length →
         W (L ++ [p.1, p.2.1]) = p.2.2 * W L) →
       (∀ i j : Fin pairs.length, i ≠ j → ∀ P Q : List α,
         P.length + Q.length + 2 ≤ 2 * pairs.length →
         ‖W (P ++ (pairs.get i).1 :: (pairs.get j).2.1 :: Q) -
           W (P ++ (pairs.get j).2.1 :: (pairs.get i).1 :: Q)‖ ≤ η) →
       (∀ i j : Fin pairs.length, i ≠ j → ∀ P Q : List α,
         P.length + Q.length + 2 ≤ 2 * pairs.length →
         ‖W (P ++ (pairs.get i).2.1 :: (pairs.get j).2.1 :: Q) -
           W (P ++ (pairs.get j).2.1 :: (pairs.get i).2.1 :: Q)‖ ≤ η) →
       ‖W ((pairs.map Prod.fst).reverse ++ pairs.map (fun p => p.2.1)) -
         (pairs.map (fun p => p.2.2)).prod‖ ≤
         (2 * (pairs.length : ℝ) ^ 2 * K ^ pairs.length) * η)) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       {r P : ℕ} (ψ φ : Fin r → H) (ψ_p φ_p : Fin r → Fin P → H),
       (∀ i : Fin r, ψ i = ∑ a : Fin P, ψ_p i a) →
       (∀ i : Fin r, φ i = ∑ b : Fin P, φ_p i b) →
       ∀ (B_term C_term : ℝ → (Fin r → Fin P) → H) (C_pair : ℝ) (η : ℝ → ℝ),
       0 ≤ C_pair → (∀ t, 0 ≤ η t) →
       (∀ (t : ℝ) (α β : Fin r → Fin P),
         (∃ σ : Equiv.Perm (Fin r),
           ‖@inner ℂ H _ (B_term t α) (C_term t β) -
             ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (σ i) (β (σ i)))‖ ≤ C_pair * η t ∧
           ∀ τ : Equiv.Perm (Fin r), τ ≠ σ →
             (∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (τ i) (β (τ i)))) = 0) ∨
         (‖@inner ℂ H _ (B_term t α) (C_term t β)‖ ≤ C_pair * η t ∧
           ∀ τ : Equiv.Perm (Fin r),
             (∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (τ i) (β (τ i)))) = 0)) →
       let cook_B : ℝ → H := fun t => ∑ α : Fin r → Fin P, B_term t α
       let cook_C : ℝ → H := fun t => ∑ β : Fin r → Fin P, C_term t β
       (∀ t : ℝ,
         ‖@inner ℂ H _ (cook_B t) (cook_C t) -
           ((Nat.factorial r : ℝ) : ℂ) * bosonicSymInner ψ φ‖ ≤
           ((P : ℝ) ^ (2 * r) * C_pair) * η t) ∧
       (∀ (l : Filter ℝ), Filter.Tendsto η l (nhds 0) →
         Filter.Tendsto (fun t => @inner ℂ H _ (cook_B t) (cook_C t)) l
           (nhds (((Nat.factorial r : ℝ) : ℂ) * bosonicSymInner ψ φ)) ∧
         (cook_B = cook_C →
           Filter.Tendsto (fun t => ‖cook_B t‖) l
             (nhds (Real.sqrt ((((Nat.factorial r : ℝ) : ℂ) * bosonicSymInner ψ φ).re)))))) :=
  Proofs.sec5_exact_pair_and_velocity_partition_cook_limit_proof

/-! ### Main-Interface Discharge & Concrete Spectral/Ising Bridges (`#76–#82`) -/

/-- Section 3.1 → Section 4.2 (`Lemma 4.2`) conditional bridge (`#76`): invokes
`exterior_boundary_comparison` on `E : ExteriorComparisonSystem reg seq` once before `(k, w, G)`
to obtain uniform decay `(C_ext, k_ext, d_ext)` at rate `E.ν > 0`, applies
`sec4_additive_patch_revelation_4_2` (`#52`) and `sec4_log_ratio_to_lem42_43_44` (`#53`) to
boundary-averaged finite tables of size `p ≤ C_p w³` inner cube patches and `q ≤ C_q w²` layer
patches (`P725–734`) averaged over any boundary probability law `λ : κ → ℝ` with multiplicative
increment allowance `M_inc > 0` (`P689–700`), derives `CylinderBulkCompareSystem`'s
`C_patch w⁵ e^{-E.ν w / 40} ‖G‖_∞` bounds, and invokes `cylinder_bulk_comparison` (`Lemma 4.2`)
directly (the representation hypothesis still supplies the finite tables and increments). -/
theorem thm31_to_cylinder_bulk_comparison
    {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq)
    (Obs : Type) (normInf : Obs → ℝ) (normInf_nonneg : ∀ G, 0 ≤ normInf G)
    (AdmissibleSpan : ℕ → Obs → Prop)
    (expCyl expCube : ℕ → ℕ → Obs → ℝ) (expBulk : ℕ → Obs → ℝ)
    (C_p C_q M_inc : ℝ) (hCp : 0 < C_p) (hCq : 0 < C_q) (hMinc : 0 < M_inc)
    (k_loc w_loc : ℕ)
    (h_patch_rep :
      ∀ (C_ext : ℝ) (k_ext : ℕ) (d_ext : ℝ), 0 < C_ext →
        (∀ (k : ℕ) (d : ℝ), k_ext ≤ k → d_ext ≤ d →
          ∀ (g : E.Geom k d) (A D : Set (E.Ω k)),
            A ∈ E.EventB k d g →
            @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d g)) D →
            0 < (E.prob k A).toReal → 0 < (E.prob k D).toReal →
            0 < (E.prob k (A ∩ D)).toReal ∧
            |Real.log ((E.prob k (A ∩ D)).toReal /
              ((E.prob k A).toReal * (E.prob k D).toReal))| ≤
              C_ext * Real.exp (-E.ν * d)) →
        ∀ (k w : ℕ), max k_ext k_loc ≤ k → max (Nat.ceil (40 * max d_ext 0)) w_loc ≤ w →
          ∀ G : Obs, AdmissibleSpan w G →
            (∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : LE ι) (_ : LE κ)
              (μ : FiniteJointDist ι κ) (botI : ι) (botK topK : κ)
              (p q : ℕ) (f : ι → ℝ) (lam : κ → ℝ),
              (∀ i : ι, botI ≤ i) ∧ (∀ j : κ, botK ≤ j) ∧ (∀ j : κ, j ≤ topK) ∧
              μ.OddsMonotone ∧
              (p : ℝ) ≤ C_p * (w : ℝ) ^ 3 ∧ (q : ℝ) ≤ C_q * (w : ℝ) ^ 2 ∧
              (∀ i : ι, |f i| ≤ normInf G) ∧
              (∀ j : κ, 0 ≤ lam j) ∧ (∑ j : κ, lam j) = 1 ∧
              expCyl k w G = ∑ j : κ, lam j * (∑ i : ι, (μ.p i j / μ.margB {j}) * f i) ∧
              expBulk k G = ∑ i : ι, μ.margA {i} * f i ∧
              (∀ i : ι,
                (∃ (r_top u_top : Fin p → ℝ) (Δ_top : Fin p → Fin q → ℝ),
                  (∀ a, 0 < r_top a) ∧ (∀ a, 0 < u_top a) ∧
                  (∏ a : Fin p, r_top a) = μ.p i topK / μ.margA {i} ∧
                  (∏ a : Fin p, u_top a) = μ.margB {topK} ∧
                  (∀ a, r_top a / u_top a - 1 = ∑ b : Fin q, Δ_top a b) ∧
                  (∀ a b, |Δ_top a b| ≤ M_inc * C_ext * Real.exp (-E.ν * ((w : ℝ) / 40)))) ∧
                (∃ (r_bot u_bot : Fin p → ℝ) (Δ_bot : Fin p → Fin q → ℝ),
                  (∀ a, 0 < r_bot a) ∧ (∀ a, 0 < u_bot a) ∧
                  (∏ a : Fin p, r_bot a) = μ.p i botK / μ.margA {i} ∧
                  (∏ a : Fin p, u_bot a) = μ.margB {botK} ∧
                  (∀ a, r_bot a / u_bot a - 1 = ∑ b : Fin q, Δ_bot a b) ∧
                  (∀ a b, |Δ_bot a b| ≤ M_inc * C_ext * Real.exp (-E.ν * ((w : ℝ) / 40)))))) ∧
            (∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : LE ι) (_ : LE κ)
              (μ : FiniteJointDist ι κ) (botI : ι) (botK topK : κ)
              (p q : ℕ) (f : ι → ℝ) (lam : κ → ℝ),
              (∀ i : ι, botI ≤ i) ∧ (∀ j : κ, botK ≤ j) ∧ (∀ j : κ, j ≤ topK) ∧
              μ.OddsMonotone ∧
              (p : ℝ) ≤ C_p * (w : ℝ) ^ 3 ∧ (q : ℝ) ≤ C_q * (w : ℝ) ^ 2 ∧
              (∀ i : ι, |f i| ≤ normInf G) ∧
              (∀ j : κ, 0 ≤ lam j) ∧ (∑ j : κ, lam j) = 1 ∧
              expCube k w G = ∑ j : κ, lam j * (∑ i : ι, (μ.p i j / μ.margB {j}) * f i) ∧
              expBulk k G = ∑ i : ι, μ.margA {i} * f i ∧
              (∀ i : ι,
                (∃ (r_top u_top : Fin p → ℝ) (Δ_top : Fin p → Fin q → ℝ),
                  (∀ a, 0 < r_top a) ∧ (∀ a, 0 < u_top a) ∧
                  (∏ a : Fin p, r_top a) = μ.p i topK / μ.margA {i} ∧
                  (∏ a : Fin p, u_top a) = μ.margB {topK} ∧
                  (∀ a, r_top a / u_top a - 1 = ∑ b : Fin q, Δ_top a b) ∧
                  (∀ a b, |Δ_top a b| ≤ M_inc * C_ext * Real.exp (-E.ν * ((w : ℝ) / 40)))) ∧
                (∃ (r_bot u_bot : Fin p → ℝ) (Δ_bot : Fin p → Fin q → ℝ),
                  (∀ a, 0 < r_bot a) ∧ (∀ a, 0 < u_bot a) ∧
                  (∏ a : Fin p, r_bot a) = μ.p i botK / μ.margA {i} ∧
                  (∏ a : Fin p, u_bot a) = μ.margB {botK} ∧
                  (∀ a, r_bot a / u_bot a - 1 = ∑ b : Fin q, Δ_bot a b) ∧
                  (∀ a b, |Δ_bot a b| ≤ M_inc * C_ext * Real.exp (-E.ν * ((w : ℝ) / 40))))))) :
    ∃ C c : ℝ, ∃ k1 w1 : ℕ, 0 < C ∧ 0 < c ∧
      ∀ k w : ℕ, k1 ≤ k → w1 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
        |expCyl k w G - expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * normInf G ∧
        |expCube k w G - expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * normInf G :=
  Proofs.thm31_to_cylinder_bulk_comparison_proof E Obs normInf normInf_nonneg AdmissibleSpan
    expCyl expCube expBulk C_p C_q M_inc hCp hCq hMinc k_loc w_loc h_patch_rep

/-- Section 5.3 (`#77`) Källén–Lehmann analytic properties (`P1151–1189`): for any nonnegative
spectral measure `σ` with isolated gap `(m, m + 2ε)` of `σ`-measure `0` and Yukawa integrability
at `r = 1`, proves nonnegativity and atom lower bound for `r ≥ 1`, monotone decrease for
`1 ≤ r₁ ≤ r₂`, `O(e^{-(m+ε)r} / r)` remainder, exact residue recovery
`4π r e^{m r} kallenLehmannCov σ m r → (σ {m}).toReal`, and (when `(σ {m}).toReal > 0`) strict
positivity for `r ≥ 1` and logarithmic mass-gap recovery
`-(1 / r) log(4π r kallenLehmannCov σ m r) → m`. -/
theorem sec5_kallen_lehmann_gap_and_residue_recovery
    (σ : MeasureTheory.Measure ℝ) (m ε : ℝ) (hm : 0 < m) (hε : 0 < ε)
    (hgap_zero : σ (Set.Ioo m (m + 2 * ε)) = 0)
    (hint_one : MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici m) σ) :
    (∀ r : ℝ, 1 ≤ r →
      0 ≤ kallenLehmannCov σ m r ∧
      (σ {m}).toReal * yukawaKernel r m ≤ kallenLehmannCov σ m r) ∧
    (∀ r1 r2 : ℝ, 1 ≤ r1 → r1 ≤ r2 →
      kallenLehmannCov σ m r2 ≤ kallenLehmannCov σ m r1) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℝ, 1 ≤ r →
        |kallenLehmannCov σ m r - (σ {m}).toReal * yukawaKernel r m| ≤
          C * (Real.exp (-(m + ε) * r) / r)) ∧
    Filter.Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r)
      Filter.atTop (nhds (σ {m}).toReal) ∧
    (0 < (σ {m}).toReal →
      (∀ r : ℝ, 1 ≤ r → 0 < kallenLehmannCov σ m r) ∧
      Filter.Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * kallenLehmannCov σ m r))
        Filter.atTop (nhds m)) :=
  Proofs.sec5_kallen_lehmann_gap_and_residue_recovery_proof σ m ε hm hε hgap_zero hint_one

/-- Section 5.4 (`#78`): Concrete weighted product of two-particle mass-shell measures discharge.
For `m > 0` and any continuous nonnegative weight `w : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ` strictly positive
on distinct-velocity pairs `q.1 ≠ q.2`, the concrete measure
`μ₂ = volume.withDensity (fun q => ENNReal.ofReal (w q / (4 ω_m(q.1) ω_m(q.2))))` satisfies
`μ₂ ≪ volume`, positivity on every open set containing a distinct-velocity pair, absolutely
continuous pushforward `ν = Measure.map (twoParticleInvMass m) μ₂ ≪ volume` (`P1360–1363`),
atomlessness (`∀ M, ν {M} = 0`), vanishing on `(-∞, 2m)`, positivity on every open interval meeting
`[2m, ∞)`, and exact support `measureSupport ν = Set.Ici (2 * m)` (physical identification, boost
invariance of `w`, and bosonic symmetrization are not part of this theorem). -/
theorem sec5_lorentz_two_particle_measure_discharge (m : ℝ) (hm : 0 < m)
    (w : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
    (hw_cont : Continuous w) (hw_nn : ∀ q, 0 ≤ w q) (hw_pos : ∀ q, q.1 ≠ q.2 → 0 < w q) :
    let μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
      MeasureTheory.volume.withDensity (fun q => ENNReal.ofReal
        (w q / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
          Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))))
    let ν : MeasureTheory.Measure ℝ := MeasureTheory.Measure.map (twoParticleInvMass m) μ₂
    MeasureTheory.Measure.AbsolutelyContinuous μ₂ MeasureTheory.volume ∧
    (∀ V : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsOpen V → (∃ q ∈ V, q.1 ≠ q.2) → 0 < μ₂ V) ∧
    MeasureTheory.Measure.AbsolutelyContinuous ν MeasureTheory.volume ∧
    (∀ M : ℝ, ν {M} = 0) ∧
    ν (Set.Iio (2 * m)) = 0 ∧
    (∀ M : ℝ, 2 * m ≤ M → ∀ ε : ℝ, 0 < ε → 0 < ν (Set.Ioo (M - ε) (M + ε))) ∧
    measureSupport ν = Set.Ici (2 * m) :=
  Proofs.sec5_lorentz_two_particle_measure_discharge_proof m hm w hw_cont hw_nn hw_pos

/-- Section 5.4 (`#79`, Proposition 5.4 conditional bridge):
given supplied `O((1 + t²)^{-1})` Cook & boost-interpolation derivative bounds (no IBP invoked
inside this proof), a fixed generating family `gen : ι → DenseSub` spanning `DenseSub` with
pairwise Gram convergence on generator pairs only at `t → ±∞` (deriving `cook_norm_neg` and
`cook_norm_pos` on all of `DenseSub` by linearity), and a concrete weighted product of mass-shell
measures `w` (discharging `twoParticleMom_ac` and `twoParticleMom_pos_open` via `#78`), constructs
a concrete `HaagRuelleSystem` and invokes `haag_ruelle_scattering` directly to obtain incoming and
outgoing linear isometries intertwining the supplied Poincaré actions and the atomless two-particle
continuum `[2m, ∞)` (physical group and packet identification are not part of this theorem). -/
theorem sec5_cook_ibp_to_haag_ruelle_scattering
    {DenseSub FockSpace PhysSpace Poincare ι : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (m : ℝ) (hm : 0 < m)
    (embed : DenseSub →ₗ[ℂ] FockSpace) (embed_dense : DenseRange embed)
    (embed_norm : ∀ ψ : DenseSub, ‖embed ψ‖ = ‖ψ‖)
    (VacOneSpace : Set FockSpace) (vacOne_nonempty : ∃ x ∈ VacOneSpace, x ≠ 0)
    (natFull : FockSpace →L[ℂ] PhysSpace)
    (poincare_nonempty : Nonempty Poincare)
    (U_dense : Poincare → DenseSub → DenseSub)
    (U_fock_act : Poincare → (FockSpace →L[ℂ] FockSpace))
    (U_phys_act : Poincare → (PhysSpace →L[ℂ] PhysSpace))
    (embed_U : ∀ g ψ, embed (U_dense g ψ) = U_fock_act g (embed ψ))
    (cook : ℝ → (DenseSub →ₗ[ℂ] PhysSpace))
    (cookDeriv : ℝ → DenseSub → PhysSpace)
    (cook_hasDerivAt : ∀ (ψ : DenseSub) (t : ℝ),
      HasDerivAt (fun s : ℝ => cook s ψ) (cookDeriv t ψ) t)
    (cook_deriv_bound : ∀ ψ : DenseSub, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ‖cookDeriv t ψ‖ ≤ C / (1 + t ^ 2))
    (gen : ι → DenseSub)
    (hgen_span : ∀ ψ : DenseSub, ∃ (k : ℕ) (c : Fin k → ℂ) (idx : Fin k → ι),
      ψ = ∑ a : Fin k, c a • gen (idx a))
    (hgen_gram : ∀ i j : ι,
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atBot
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))) ∧
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atTop
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))))
    (IsVacOrOneDense : DenseSub → Prop)
    (cook_nat_vac_one : ∀ t : ℝ, ∀ ψ : DenseSub, IsVacOrOneDense ψ → cook t ψ = natFull (embed ψ))
    (vacOne_in_closure : VacOneSpace ⊆ closure (embed '' {ψ : DenseSub | IsVacOrOneDense ψ}))
    (boostInterp : Poincare → ℝ → ℝ → DenseSub → PhysSpace)
    (boostInterpDeriv : Poincare → ℝ → ℝ → DenseSub → PhysSpace)
    (boostInterp_zero : ∀ g t ψ, boostInterp g t 0 ψ = U_phys_act g (cook t ψ))
    (boostInterp_one : ∀ g t ψ, boostInterp g t 1 ψ = cook t (U_dense g ψ))
    (boostInterp_hasDerivAt : ∀ g t ψ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => boostInterp g t u ψ) (boostInterpDeriv g t s ψ) s)
    (boostInterp_deriv_bound : ∀ g ψ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖boostInterpDeriv g t s ψ‖ ≤ C / (1 + t ^ 2))
    (w : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
    (hw_cont : Continuous w) (hw_nn : ∀ q, 0 ≤ w q) (hw_pos : ∀ q, q.1 ≠ q.2 → 0 < w q) :
    let μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
      MeasureTheory.volume.withDensity (fun q => ENNReal.ofReal
        (w q / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
          Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))))
    (∃ W_in W_out : FockSpace →ₗᵢ[ℂ] PhysSpace,
      (∀ ψ : DenseSub,
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atBot (nhds (W_in (embed ψ))) ∧
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atTop (nhds (W_out (embed ψ)))) ∧
      (∀ x ∈ VacOneSpace, W_in x = natFull x ∧ W_out x = natFull x) ∧
      (∀ g : Poincare, ∀ x : FockSpace,
        U_phys_act g (W_in x) = W_in (U_fock_act g x) ∧
        U_phys_act g (W_out x) = W_out (U_fock_act g x))) ∧
    measureSupport (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) = Set.Ici (2 * m) ∧
    (∀ M : ℝ, (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) {M} = 0) :=
  Proofs.sec5_cook_ibp_to_haag_ruelle_scattering_proof m hm embed embed_dense embed_norm
    VacOneSpace vacOne_nonempty natFull poincare_nonempty U_dense U_fock_act U_phys_act embed_U
    cook cookDeriv cook_hasDerivAt cook_deriv_bound gen hgen_span hgen_gram IsVacOrOneDense
    cook_nat_vac_one vacOne_in_closure boostInterp boostInterpDeriv boostInterp_zero boostInterp_one
    boostInterp_hasDerivAt boostInterp_deriv_bound w hw_cont hw_nn hw_pos

/-- Section 2.3 & 5.1 (`#80`): Reflection-positive bilinear form OS Cauchy–Schwarz (discharging
`BulkScalingSystem.semigroup_cs`), exact semigroup contraction via `reflection_cs_contraction`,
OS spectral-gap sharpening for each real `r` with a bound `B x (T t x) ≤ C * exp(-r t)` for all
`t ≥ 0` (`B x (T t x) ≤ B x x * exp(-r t)` and
`B (T t x) (T t x) ≤ B x x * exp(-2 r t)`), and dense-cylinder closure extension (discharging the
`BulkScalingSystem.decay_on_cyl_to_centered` shape for every `r : ℝ` via continuity of the diagonal
forms; GNS quotient/completion is not part of this theorem). -/
theorem sec2_os_gns_hilbert_and_semigroup_contraction
    {A : Type*} [AddCommGroup A] [Module ℝ A]
    (B : A → A → ℝ)
    (hB_pos : ∀ x : A, 0 ≤ B x x)
    (hB_symm : ∀ x y : A, B x y = B y x)
    (hB_add_left : ∀ x y z : A, B (x + y) z = B x z + B y z)
    (hB_smul_left : ∀ (c : ℝ) (x y : A), B (c • x) y = c * B x y)
    (T : ℝ → A → A)
    (hT_zero : ∀ x : A, T 0 x = x)
    (hT_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x : A, T (s + t) x = T s (T t x))
    (hT_symm : ∀ t : ℝ, 0 ≤ t → ∀ x y : A, B (T t x) y = B x (T t y)) :
    (∀ x y : A, (B x y) ^ 2 ≤ B x x * B y y) ∧
    (∀ (x : A) (t : ℝ), 0 ≤ t →
      0 ≤ B x (T t x) ∧
      (B x (T t x)) ^ 2 ≤ B x x * B x (T (2 * t) x)) ∧
    (∀ (x : A) (M : ℝ), 0 ≤ M → (∀ t : ℝ, 0 ≤ t → B x (T t x) ≤ M) →
      ∀ t : ℝ, 0 ≤ t → B x (T t x) ≤ B x x ∧ B (T t x) (T t x) ≤ B x x) ∧
    (∀ (x : A) (C r : ℝ), 0 ≤ C →
      (∀ t : ℝ, 0 ≤ t → B x (T t x) ≤ C * Real.exp (-r * t)) →
      ∀ t : ℝ, 0 ≤ t →
        B x (T t x) ≤ B x x * Real.exp (-r * t) ∧
        B (T t x) (T t x) ≤ B x x * Real.exp (-2 * r * t)) ∧
    (∀ [TopologicalSpace A] (D : Set A) (r : ℝ),
      Continuous (fun z : A => B z z) →
      (∀ t : ℝ, 0 ≤ t → Continuous (fun z : A => B z (T t z))) →
      (∀ y ∈ D, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → B y (T t y) ≤ C * Real.exp (-r * t)) →
      ∀ x ∈ closure D, ∀ t : ℝ, 0 ≤ t →
        B x (T t x) ≤ B x x * Real.exp (-r * t)) :=
  Proofs.sec2_os_gns_hilbert_and_semigroup_contraction_proof B hB_pos hB_symm hB_add_left
    hB_smul_left T hT_zero hT_add hT_symm

/-- Section 2 → Section 5.1 mixed bridge (`#81`, `PROVED GIVEN BulkScalingSystem` for clauses 1–3;
standalone cumulant shift-invariance and Gaussian-Wick obstruction for clause 4): invokes
`bulk_scaling_limit` (Theorem 2.1) on `B : BulkScalingSystem reg seq PhysSpace` to obtain a
limiting law `X0` and uniform proxy `(2.1)`, derives `X`-independent constants `C_holder > 0` and
`C1 > 0` valid for every `X : B.LimitLaw` realizing `B.charFn_R` (matching
`MainTheoremSystem.schwinger_holder_bound` and `os_reconstruction`'s factorial linear-growth input
via `#71` + `#29` given a probability realization), and proves exact fourth-cumulant reduction
`c₄ - 3 c₂²`, shift invariance, and vanishing under `c₄ = 3 c₂²` (physical Gaussian transfer
is not part of this theorem). -/
theorem sec2_to_sec5_schwinger_linear_growth_and_cumulant
    {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    (B : BulkScalingSystem reg seq PhysSpace)
    (smulTest : ℝ → B.Test → B.Test)
    (schwartzSemi : B.Test → ℝ) (C_semi C_mean : ℝ)
    (hC_semi : 0 < C_semi) (hC_mean : 0 ≤ C_mean)
    (hsemi_nn : ∀ f, 0 ≤ schwartzSemi f)
    (hproxy_nn : ∀ f, 0 ≤ B.proxyKernelInt f)
    (hproxy_homog : ∀ (t : ℝ) (f : B.Test),
      B.proxyKernelInt (smulTest t f) = t ^ 2 * B.proxyKernelInt f)
    (hproxy_le : ∀ f, B.proxyKernelInt f ≤ C_semi ^ 2 * (schwartzSemi f) ^ 2)
    (hprob_real : ∀ X : B.LimitLaw,
      (∀ f : B.Test, Filter.Tendsto (fun k => B.charFn_R k f) Filter.atTop (nhds (B.lawCharFn X f))) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (_ : MeasureTheory.IsProbabilityMeasure μ) (field : B.Test → Ω → ℝ),
        (∀ f, |B.meanLaw X f| ≤ C_mean * schwartzSemi f) ∧
        (∀ f, MeasureTheory.AEStronglyMeasurable (fun ω => field f ω - B.meanLaw X f) μ) ∧
        (∀ (f : B.Test) (t : ℝ),
          MeasureTheory.Integrable (fun ω => Real.exp (t * (field f ω - B.meanLaw X f))) μ ∧
          (∫ ω, Real.exp (t * (field f ω - B.meanLaw X f)) ∂μ) ≤
            Real.exp (B.logLaplace_lim (smulTest t f))) ∧
        (∀ (j : ℕ) (fs : Fin j → B.Test),
          B.lawMom X j fs = ∫ ω, (∏ i : Fin j, field (fs i) ω) ∂μ)) :
    (∃ X0 : B.LimitLaw,
      ∀ f : B.Test, Filter.Tendsto (fun k => B.charFn_R k f) Filter.atTop (nhds (B.lawCharFn X0 f))) ∧
    (∃ C_holder : ℝ, 0 < C_holder ∧
      ∀ X : B.LimitLaw,
        (∀ f : B.Test, Filter.Tendsto (fun k => B.charFn_R k f) Filter.atTop (nhds (B.lawCharFn X f))) →
        ∀ (j : ℕ) (fs : Fin j → B.Test),
          |B.lawMom X j fs| ≤
            (C_holder * Real.sqrt ((j : ℝ) + 1)) ^ j * ∏ i : Fin j, schwartzSemi (fs i)) ∧
    (∃ C1 : ℝ, 0 < C1 ∧
      ∀ X : B.LimitLaw,
        (∀ f : B.Test, Filter.Tendsto (fun k => B.charFn_R k f) Filter.atTop (nhds (B.lawCharFn X f))) →
        ∀ (j : ℕ) (fs : Fin j → B.Test),
          |B.lawMom X j fs| ≤
            C1 ^ j * Real.sqrt (Nat.factorial j : ℝ) * ∏ i : Fin j, schwartzSemi (fs i)) ∧
    (∀ m1 m2 m3 m4 a : ℝ,
      let κ4 (x1 x2 x3 x4 : ℝ) := x4 - 4 * x3 * x1 - 3 * x2 ^ 2 + 12 * x2 * x1 ^ 2 - 6 * x1 ^ 4
      let c2 := m2 - m1 ^ 2
      let c4 := m4 - 4 * m3 * m1 + 6 * m2 * m1 ^ 2 - 3 * m1 ^ 4
      κ4 m1 m2 m3 m4 = c4 - 3 * c2 ^ 2 ∧
      κ4 (m1 + a) (m2 + 2 * a * m1 + a ^ 2)
         (m3 + 3 * a * m2 + 3 * a ^ 2 * m1 + a ^ 3)
         (m4 + 4 * a * m3 + 6 * a ^ 2 * m2 + 4 * a ^ 3 * m1 + a ^ 4) = κ4 m1 m2 m3 m4 ∧
      (c4 = 3 * c2 ^ 2 → κ4 m1 m2 m3 m4 = 0)) :=
  Proofs.sec2_to_sec5_schwinger_linear_growth_and_cumulant_proof B smulTest schwartzSemi
    C_semi C_mean hC_semi hC_mean hsemi_nn hproxy_nn hproxy_homog hproxy_le hprob_real

/-- Section 3.3 (`#82`, `P500–565`) finite ferromagnetic Ising Lipschitz pin oscillation,
arbitrary-`τ` configuration Bayes bound, rare-event-free extremal-assignment bound
(`|P(B=i, U=e) / (P(B=i) P(U=e)) - 1| ≤ D(W_e, B)` via monotone `W_e = sign(e) 1_{U=e}/P(U=e)` on
pin set `B`, `P549–562`, avoiding division by `P(B=i)`), and DLR two-shell TV-pin contraction
across separating coupling shells `S` via `#55`. -/
theorem finite_ising_lipschitz_pin_osc_and_config_bayes
    {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B U : Finset V)
    (f : SpinConfig V → ℝ) (a : V → ℝ) (ha_nn : ∀ v ∈ B, 0 ≤ a v)
    (hlip : ∀ σ₁ σ₂ : SpinConfig V, σ₁ ≤ σ₂ →
      |f σ₂ - f σ₁| ≤ ∑ v ∈ B, a v * (spinVal (σ₂ v) - spinVal (σ₁ v))) :
    (∀ τ₁ τ₂ : SpinConfig U,
      |M.condExpect U τ₁ f - M.condExpect U τ₂ f| ≤
        ∑ v ∈ B, a v * M.pinOsc (fun σ => spinVal (σ v)) U) ∧
    (∀ τ : SpinConfig U,
      |M.condExpect U τ f - M.expect f| ≤
        ∑ v ∈ B, a v * M.pinOsc (fun σ => spinVal (σ v)) U) ∧
    (∀ (i : SpinConfig B) (τ : SpinConfig U),
      let indB : SpinConfig V → ℝ := fun σ => if ∀ v : B, σ v.1 = i v then 1 else 0
      let pU : ℝ := ∑ σ ∈ pinConfigs U τ, M.prob σ
      |M.condExpect U τ indB - M.expect indB| ≤
        (1 / 2 : ℝ) * ∑ v ∈ B, M.pinOsc (fun σ => spinVal (σ v)) U ∧
      |M.jointMarginalProb B U i τ / (M.expect indB * pU) - 1| ≤
        ((1 / 2 : ℝ) * ∑ v ∈ B, M.pinOsc (fun σ => spinVal (σ v)) U) / M.expect indB) ∧
    (∀ (i : SpinConfig B) (e : Bool),
      let pB : ℝ := ∑ σ ∈ pinConfigs B i, M.prob σ
      let pUe : ℝ := ∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ
      let W : SpinConfig V → ℝ :=
        fun σ => spinVal e * (if ∀ u : U, σ u.1 = e then 1 else 0) / pUe
      |M.jointMarginalProb B U i (fun _ => e) / (pB * pUe) - 1| ≤ M.pinOsc W B) ∧
    (∀ (S : Finset V), Disjoint B S → Disjoint B U → Disjoint S U →
      (∀ x ∈ B, ∀ y : V, y ∉ B ∪ S → M.J x y = 0) →
      ∑ v ∈ B, a v * M.pinOsc (fun σ => spinVal (σ v)) U ≤
        ((1 / 2 : ℝ) * ∑ τS : SpinConfig S,
          |M.condShellProb S U (fun _ => true) τS - M.condShellProb S U (fun _ => false) τS|) *
          ∑ v ∈ B, a v * M.pinOsc (fun σ => spinVal (σ v)) S) :=
  Proofs.finite_ising_lipschitz_pin_osc_and_config_bayes_proof M B U f a ha_nn hlip


/-! ### Main-Route Closures, GNS Completion, Concrete Torus RP & Unified Sections 1–5 Bridge (`#83–#90`) -/

/-- Section 3.2–3.3 (`P444–456, P515–560`) physical two-shell patch contraction (printed far-shell
geometry `B₀ ⊆ Int ⊆ E`), enlargement Eq. (3.3), and small-scale upper-envelope extension
(`1 ≤ s < s₀` → all `s ≥ 1`) on `FiniteIsingModel V`. -/
theorem finite_ising_two_shell_patch_contraction_and_enlargement :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) {p : ℕ}
       (U : Fin p → Finset V),
       (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) →
       ∀ (Int B : Finset V),
       Disjoint Int (Finset.univ.biUnion U) → Disjoint Int B →
       Disjoint (Finset.univ.biUnion U) B →
       (∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Finset.univ.biUnion U → M.J x y = 0) →
       ∀ (X Y : SpinConfig V → ℝ), Monotone X →
       (∀ σ₁ σ₂, (∀ v ∈ Int, σ₁ v = σ₂ v) → X σ₁ = X σ₂) →
       (∀ σ₁ σ₂, (∀ v ∈ B, σ₁ v = σ₂ v) → Y σ₁ = Y σ₂) →
       ∀ (a B_rng : ℝ), 0 ≤ B_rng →
       (∀ τ : SpinConfig (Finset.univ.biUnion U),
         a ≤ M.condExpect (Finset.univ.biUnion U) τ Y ∧
         M.condExpect (Finset.univ.biUnion U) τ Y ≤ a + B_rng) →
       |M.cov X Y| ≤ (B_rng / 2) * ∑ i : Fin p, M.pinOsc X (U i)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) {p₁ : ℕ}
       (B0 Int E Ext : Finset V) (U B_cube : Fin p₁ → Finset V),
       B0 ⊆ Int → Int ⊆ E → (∀ i, U i ⊆ E) → (∀ i, U i ⊆ B_cube i) →
       (∀ i j : Fin p₁, i ≠ j → Disjoint (U i) (U j)) →
       Disjoint Int (Finset.univ.biUnion U) → Disjoint E Ext →
       (∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Finset.univ.biUnion U → M.J x y = 0) →
       ∀ (F : SpinConfig V → ℝ), Monotone F →
       (∀ σ₁ σ₂, (∀ v ∈ Ext, σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
       M.pinOsc F B0 ≤
         (∑ i : Fin p₁,
           max (M.pinOsc (fun σ => if ∀ v : B0, σ v.1 = true then
                  (∑ τ ∈ pinConfigs B0 (fun _ => true), M.prob τ)⁻¹ else 0) (B_cube i))
               (M.pinOsc (fun σ => if ∀ v : B0, σ v.1 = false then
                  -(∑ τ ∈ pinConfigs B0 (fun _ => false), M.prob τ)⁻¹ else 0) (B_cube i))) *
           M.pinOsc F E) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) {p₂ : ℕ}
       (E Ext : Finset V) (V_pat C_cube : Fin p₂ → Finset V),
       (∀ j, V_pat j ⊆ C_cube j) →
       (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) →
       Disjoint Ext (Finset.univ.biUnion V_pat) → Disjoint Ext E →
       Disjoint (Finset.univ.biUnion V_pat) E →
       (∀ x ∈ Ext, ∀ y : V, y ∉ Ext ∪ Finset.univ.biUnion V_pat → M.J x y = 0) →
       ∀ (F : SpinConfig V → ℝ), Monotone F →
       (∀ σ₁ σ₂, (∀ v ∈ Ext, σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
       ∀ (H : ℝ), 0 ≤ H →
       (∀ (e : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat)),
         M.condExpect (Finset.univ.biUnion V_pat) τ
           (fun σ => if ∀ v : E, σ v.1 = e then
             (∑ ρ ∈ pinConfigs E (fun _ => e), M.prob ρ)⁻¹ else 0) ≤ H) →
       M.pinOsc F E ≤ H * ∑ j : Fin p₂, M.pinOsc F (C_cube j)) ∧
    (∀ (U V J : ℝ → ℝ) (m q K U_init C_J C_shell : ℝ) (s0 : ℕ),
       0 < m → 0 < K → 0 ≤ C_J → 0 ≤ U_init →
       (∀ s, 0 ≤ U s) → (∀ s, 0 ≤ V s) →
       (∀ s, 1 / 2 ≤ s → s < 1 → U s ≤ U_init) →
       (∀ s, 1 ≤ s → J s ≤ C_J * Real.exp (-m * s)) →
       (∀ s, 1 ≤ s → U s ≤ (1 / 4) * U (s - q) + K * J s) →
       (∀ s, 1 ≤ s → V s ≤ (1 / 4) * V (s - q) + K * U s) →
       Real.exp (m * (s0 : ℝ)) / (4 * K ^ 2) ≤ C_shell →
       let J' : ℝ → ℝ := fun s => J s + Real.exp (-m * s)
       let U' : ℝ → ℝ := fun s => U s + K * Real.exp (-m * s)
       (∀ s, 0 ≤ U' s) ∧
       (∀ s, 1 / 2 ≤ s → s < 1 → U' s ≤ U_init + K) ∧
       (∀ s, 1 ≤ s → J' s ≤ (C_J + 1) * Real.exp (-m * s)) ∧
       (∀ s, 1 ≤ s → U' s ≤ (1 / 4) * U' (s - q) + K * J' s) ∧
       (∀ s, 1 ≤ s → V s ≤ (1 / 4) * V (s - q) + K * U' s) ∧
       (∀ (s : ℕ) (α : ℝ), 1 ≤ s → s < s0 →
         C_shell * (s : ℝ) ^ 6 * max (V (s : ℝ)) (4 * K * U' (s : ℝ)) < α → 1 < α)) :=
  Proofs.finite_ising_two_shell_patch_contraction_and_enlargement_proof

/-- Section 5.4 (`P1262–1309`) bipartite degree-`≤ 1` matching dichotomy, arbitrary-position
unmatched bra & ket annihilation, non-identity permutation `σ ∈ S_r` ket-reordering Wick bound,
and dense-domain finite linear combination norm limit (including unequal particle-number sectors). -/
theorem sec5_bipartite_matching_perm_reorder_and_dense_cook_norm :
    (∀ {r s : ℕ} (R : Fin r → Fin s → Prop),
       (∀ i j₁ j₂, R i j₁ → R i j₂ → j₁ = j₂) →
       (∀ i₁ i₂ j, R i₁ j → R i₂ j → i₁ = i₂) →
       (∃ (h : r = s) (σ : Equiv.Perm (Fin r)),
         (∀ i : Fin r, R i (Fin.cast h (σ i))) ∧
         (∀ τ : Equiv.Perm (Fin r), τ ≠ σ → ∃ i : Fin r, ¬ R i (Fin.cast h (τ i)))) ∨
       (((∃ i : Fin r, ∀ j : Fin s, ¬ R i j) ∨ (∃ j : Fin s, ∀ i : Fin r, ¬ R i j)) ∧
        (∀ (h : r = s) (τ : Equiv.Perm (Fin r)), ∃ i : Fin r, ¬ R i (Fin.cast h (τ i))))) ∧
    (∀ {α : Type*} (W : List α → ℂ) (b : α) (L1 L2 L_C : List α) (η : ℝ),
       W ((L1 ++ (L2 ++ L_C)) ++ [b]) = 0 →
       (∀ P Q : List α, P.length + Q.length + 2 = L1.length + 1 + L2.length + L_C.length →
         ∀ x ∈ L2 ++ L_C, ‖W (P ++ b :: x :: Q) - W (P ++ x :: b :: Q)‖ ≤ η) →
       ‖W (L1 ++ b :: (L2 ++ L_C))‖ ≤ ((L2.length + L_C.length : ℕ) : ℝ) * η) ∧
    (∀ {α : Type*} (W : List α → ℂ) (c : α) (L_B L1 L2 : List α) (η : ℝ),
       W (c :: ((L_B ++ L1) ++ L2)) = 0 →
       (∀ P Q : List α, P.length + Q.length + 2 = L_B.length + L1.length + 1 + L2.length →
         ∀ x ∈ L_B ++ L1, ‖W (P ++ x :: c :: Q) - W (P ++ c :: x :: Q)‖ ≤ η) →
       ‖W ((L_B ++ L1) ++ c :: L2)‖ ≤ ((L_B.length + L1.length : ℕ) : ℝ) * η) ∧
    (∀ {α : Type*} (W : List α → ℂ) {r : ℕ} (B C : Fin r → α) (val : Fin r → ℂ)
       (σ : Equiv.Perm (Fin r)) (K η : ℝ), 1 ≤ K → 0 ≤ η → W [] = 1 →
       (∀ i : Fin r, ‖val i‖ ≤ K) →
       (∀ i : Fin r, ∀ L : List α, L.length + 2 ≤ 2 * r →
         W (L ++ [B i, C (σ i)]) = val i * W L) →
       (∀ i j : Fin r, i ≠ j → ∀ P Q : List α, P.length + Q.length + 2 ≤ 2 * r →
         ‖W (P ++ B i :: C (σ j) :: Q) - W (P ++ C (σ j) :: B i :: Q)‖ ≤ η) →
       (∀ i j : Fin r, i ≠ j → ∀ P Q : List α, P.length + Q.length + 2 ≤ 2 * r →
         ‖W (P ++ C i :: C j :: Q) - W (P ++ C j :: C i :: Q)‖ ≤ η) →
       ‖W ((List.ofFn B).reverse ++ List.ofFn C) - ∏ i : Fin r, val i‖ ≤
         (((r * (r - 1) / 2 : ℕ) : ℝ) + 2 * (r : ℝ) ^ 2 * K ^ r) * η) ∧
    (∀ {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       [NormedAddCommGroup F] [InnerProductSpace ℂ F]
       {m : ℕ} (c : Fin m → ℂ) (u : Fin m → ℝ → H) (v : Fin m → F) (l : Filter ℝ),
       (∀ a b : Fin m, Filter.Tendsto (fun t => @inner ℂ H _ (u a t) (u b t)) l
         (nhds (@inner ℂ F _ (v a) (v b)))) →
       Filter.Tendsto (fun t => ‖∑ a : Fin m, c a • u a t‖) l (nhds ‖∑ a : Fin m, c a • v a‖)) :=
  Proofs.sec5_bipartite_matching_perm_reorder_and_dense_cook_norm_proof

/-- Section 5.1 (`P914–921, P998–1013`) 2D AM-GM spatial kernel integrability (zero angular
integral), 3D Euclidean slab `L²` double-integral bound, and conditional `L^{2j}` moment
estimate (supporting both centered `mean_sq = 0` and noncentered Eq. `(5.1)` mean term). -/
theorem sec5_2d_spatial_kernel_integrable_and_slab_L2j :
    (∀ (Δ R y : ℝ), 0 < Δ → Δ < 1 → 0 < R → y ∈ Set.Icc (-R) R →
       MeasureTheory.IntegrableOn (fun x : ℝ => |x - y| ^ (-Δ)) (Set.Icc (-R) R)
         MeasureTheory.volume ∧
       (∫ x in Set.Icc (-R) R, |x - y| ^ (-Δ)) ≤ 2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ∧
    (∀ (Δ R C : ℝ) (y : ℝ × ℝ) (K : ℝ × ℝ → ℝ),
       0 < Δ → Δ < 1 → 0 < R → 0 ≤ C →
       y ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R →
       MeasureTheory.AEStronglyMeasurable K
         (MeasureTheory.volume.restrict (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) →
       (∀ x ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R, 0 ≤ K x) →
       (∀ x ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R, x.1 ≠ y.1 → x.2 ≠ y.2 →
         K x ≤ C * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) ^ (-Δ)) →
       MeasureTheory.IntegrableOn K (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) MeasureTheory.volume ∧
       (∫ x in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, K x) ≤
         C * (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2) ∧
    (∀ (Δ R a b C M_f : ℝ) (f : ℝ × (ℝ × ℝ) → ℝ)
       (G : (ℝ × (ℝ × ℝ)) → (ℝ × (ℝ × ℝ)) → ℝ),
       0 < Δ → Δ < 1 → 0 < R → a ≤ b → 0 ≤ C → 0 ≤ M_f →
       let Q_R : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
       let S : Set (ℝ × (ℝ × ℝ)) := Set.Icc a b ×ˢ Q_R
       (∀ p ∈ S, |f p| ≤ M_f) →
       (∀ q ∈ S, MeasureTheory.AEStronglyMeasurable (fun p => |f p| * |f q| * G p q)
         (MeasureTheory.volume.restrict S)) →
       (∀ q ∈ S, ∀ p ∈ S, 0 ≤ G p q) →
       (∀ q ∈ S, ∀ p ∈ S, p.2.1 ≠ q.2.1 → p.2.2 ≠ q.2.2 →
         G p q ≤ C * ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2) ^ (-Δ)) →
       (∀ q ∈ S,
         MeasureTheory.IntegrableOn (fun p => |f p| * |f q| * G p q) S MeasureTheory.volume ∧
         (∫ p in S, |f p| * |f q| * G p q) ≤
           M_f ^ 2 * C * (b - a) * (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2) ∧
       (MeasureTheory.AEStronglyMeasurable
         (fun q => ∫ p in S, |f p| * |f q| * G p q) (MeasureTheory.volume.restrict S) →
         (∫ q in S, ∫ p in S, |f p| * |f q| * G p q) ≤
           M_f ^ 2 * C * (b - a) ^ 2 * (4 * R ^ 2) * (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2 ∧
         ∀ (j : ℕ) (C_j mean_sq μ2j : ℝ), 0 ≤ C_j → 0 ≤ mean_sq →
           μ2j ≤ C_j * ((∫ q in S, ∫ p in S, |f p| * |f q| * G p q) + mean_sq) ^ j →
           μ2j ≤ C_j * (M_f ^ 2 * C * (b - a) ^ 2 * (4 * R ^ 2) *
             (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2 + mean_sq) ^ j)) :=
  Proofs.sec5_2d_spatial_kernel_integrable_and_slab_L2j

/-- Section 5.3 Eq. `(5.3)` (`P1160–1175`): exact 2D Cartesian hyperboloid Fourier/Laplace
integral at zero spatial displacement on `ℝ × ℝ` via polar coordinates
(`integral_comp_polarCoord_symm` + `yukawa_radial_laplace_integral`), proving Lebesgue
integrability and exact equality with `yukawaKernel r lam` for all `r > 0` and `lam > 0`
(spectral disintegration and analytic continuation are not part of this theorem). -/
theorem sec5_2d_hyperboloid_kallen_lehmann_integral (r lam : ℝ) (hr : 0 < r) (hlam : 0 < lam) :
    MeasureTheory.Integrable
      (fun p : ℝ × ℝ =>
        Real.exp (-r * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) /
          ((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2))))
      MeasureTheory.volume ∧
    (∫ p : ℝ × ℝ,
      Real.exp (-r * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) /
        ((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)))) =
    yukawaKernel r lam :=
  Proofs.sec5_2d_hyperboloid_kallen_lehmann_integral_proof r lam hr hlam

/-- Section 2.3 & 5.1 (`P306–318`): Concrete Osterwalder–Schrader GNS quotient and
Hilbert-space completion with strong time continuity.
Constructs a complete real Hilbert space `H_OS`, dense `B`-preserving linear map `ι : A →ₗ[ℝ] H_OS`
(isometric after quotienting the null space; raw `ι` need not be injective), and self-adjoint
contractive positive semigroup `S : ℝ → (H_OS →L[ℝ] H_OS)` (`t ≥ 0`) intertwining `T`, with
same-rate spectral-gap norm sharpening on `closure (ι '' D)` and full strong time continuity
`ContinuousOn (fun t => S t u) (Set.Ici 0)` from weak right-continuity at `0` on a dense set `D₀`. -/
theorem sec5_os_gns_quotient_hilbert_space_construction :
    ∀ {A : Type} [AddCommGroup A] [Module ℝ A]
      (B : A → A → ℝ) (T : ℝ → A → A),
      (∀ x, 0 ≤ B x x) →
      (∀ x y, B x y = B y x) →
      (∀ x y z, B (x + y) z = B x z + B y z) →
      (∀ (c : ℝ) x y, B (c • x) y = c * B x y) →
      (∀ x, T 0 x = x) →
      (∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, T (s + t) x = T s (T t x)) →
      (∀ t, 0 ≤ t → ∀ x y, B (T t x) y = B x (T t y)) →
      (∀ x, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → B x (T t x) ≤ M) →
      ∃ (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
        (_ : CompleteSpace H_OS) (ι : A →ₗ[ℝ] H_OS) (S : ℝ → (H_OS →L[ℝ] H_OS)),
        DenseRange ι ∧
        (∀ x y : A, @inner ℝ H_OS _ (ι x) (ι y) = B x y) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x : A, S t (ι x) = ι (T t x)) ∧
        S 0 = ContinuousLinearMap.id ℝ H_OS ∧
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS,
          @inner ℝ H_OS _ (S t u) v = @inner ℝ H_OS _ u (S t v)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S t u‖ ≤ ‖u‖) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S t u)) ∧
        (∀ (D : Set A) (r : ℝ),
          (∀ y ∈ D, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → B y (T t y) ≤ C * Real.exp (-r * t)) →
          ∀ u ∈ closure (ι '' D), ∀ t : ℝ, 0 ≤ t → ‖S t u‖ ≤ Real.exp (-r * t) * ‖u‖) ∧
        (∀ (D₀ : Set A),
          closure (ι '' D₀) = Set.univ →
          (∀ y ∈ D₀, Filter.Tendsto (fun t : ℝ => B y (T t y))
            (nhdsWithin 0 (Set.Ici 0)) (nhds (B y y))) →
          ∀ u : H_OS, ContinuousOn (fun t : ℝ => S t u) (Set.Ici 0)) :=
  Proofs.sec5_os_gns_quotient_hilbert_space_construction_proof

/-- Section 5.4 (Proposition 5.4, `P1293–1322`): Cook wave-operator linear isometry uniqueness
(same `cook`, same nontrivial filter `l`) and orthogonality preservation on dense domains, plus
full `S_r × S_r` permutation invariance, Hermitian symmetry, diagonal real nonnegativity, and
full finite-family Gram kernel positive semidefiniteness (`re ≥ 0`, `im = 0`) of `bosonicSymInner`. -/
theorem sec5_wightman_two_point_and_fock_isometry_uniqueness :
    (∀ {DenseSub FockSpace PhysSpace : Type}
       [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
       [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace]
       [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
       (embed : DenseSub →ₗ[ℂ] FockSpace) (cook : ℝ → DenseSub → PhysSpace)
       (l : Filter ℝ) [l.NeBot] (W₁ W₂ : FockSpace →ₗᵢ[ℂ] PhysSpace),
       DenseRange embed →
       (∀ ψ : DenseSub, Filter.Tendsto (fun t => cook t ψ) l (nhds (W₁ (embed ψ)))) →
       (∀ ψ : DenseSub, Filter.Tendsto (fun t => cook t ψ) l (nhds (W₂ (embed ψ)))) →
       W₁ = W₂ ∧
       (∀ x y : FockSpace, @inner ℂ FockSpace _ x y = 0 →
         @inner ℂ PhysSpace _ (W₁ x) (W₁ y) = 0)) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       {r : ℕ} (ψ φ : Fin r → H),
       (∀ σ τ : Equiv.Perm (Fin r), bosonicSymInner (ψ ∘ σ) (φ ∘ τ) = bosonicSymInner ψ φ) ∧
       bosonicSymInner φ ψ = star (bosonicSymInner ψ φ) ∧
       0 ≤ (bosonicSymInner ψ ψ).re ∧
       (bosonicSymInner ψ ψ).im = 0) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       {m r : ℕ} (c : Fin m → ℂ) (ψ : Fin m → Fin r → H),
       0 ≤ (∑ p : Fin m, ∑ q : Fin m,
         star (c p) * c q * bosonicSymInner (ψ p) (ψ q)).re ∧
       (∑ p : Fin m, ∑ q : Fin m,
         star (c p) * c q * bosonicSymInner (ψ p) (ψ q)).im = 0) :=
  Proofs.sec5_wightman_two_point_and_fock_isometry_uniqueness_proof

/-- Section 2.3 & 4.1 (`#89`): Concrete 3D Ising torus Markov kernel reflection positivity,
reversibility, discrete OS Cauchy–Schwarz/contraction, and exact spectral-gap equivalence.
For every concrete spatial torus `(w1, w2, R)` (`w1, w2 ≥ 1`, `R ≥ 3`, `β > 0`, `h : ℝ`), proves
existence of `IsConcreteTorusSpectrum` and, for every concrete spectrum `(S, lam, ξ)` with Markov
kernel `P = markovKernelOfPerron T lam ξ` and stationary law `π = stationaryLawOfPerron ξ`:
stationary probability law and Markov stochasticity/invariance, exact detailed balance and
`B_π`-self-adjointness, strict concrete reflection positivity `0 ≤ B_π f (P^n f)` for EVERY
`n : ℕ` (including odd steps; strictly positive when `f ≠ 0`), discrete OS Cauchy–Schwarz,
monotone decay and `L²(π)` contraction, centered covariance identity, exact spectral-gap
equivalence `S.HasGapAtLeast γ ↔ ∀ f, E_π f = 0 → ∀ n, B_π f (P^{R n} f) ≤ e^{-γ n} B_π f f`,
and `L²(π)` variance exponential convergence `Var_π(P^{R n} f) ≤ e^{-2 γ n} Var_π(f)`. -/
theorem torus_transfer_concrete_reflection_positivity_and_semigroup
    (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R)
    (β h : ℝ) (hβ : 0 < β) :
    letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    (∃ (S : TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 R))) Fintype.card_pos)
       (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
       IsConcreteTorusSpectrum w1 w2 R β h S lam ξ) ∧
    (∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ)
       (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
       IsConcreteTorusSpectrum w1 w2 R β h S lam ξ →
       let T := torusTransferMatrix w1 w2 R β h
       let P := markovKernelOfPerron T lam ξ
       let π := stationaryLawOfPerron ξ
       let B_π : (SpinConfig (TorusRow w1 w2 R) → ℝ) → (SpinConfig (TorusRow w1 w2 R) → ℝ) → ℝ :=
         fun f g => ∑ s, π s * f s * g s
       let E_π : (SpinConfig (TorusRow w1 w2 R) → ℝ) → ℝ :=
         fun f => ∑ s, π s * f s
       ((∀ s, 0 < π s) ∧ (∑ s, π s) = 1 ∧
        (∀ n s s', 0 ≤ (P ^ n) s s') ∧
        (∀ n s, (∑ s', (P ^ n) s s') = 1) ∧
        (∀ n f, E_π (Matrix.mulVec (P ^ n) f) = E_π f)) ∧
       ((∀ n s s', π s * (P ^ n) s s' = π s' * (P ^ n) s' s) ∧
        (∀ n f g, B_π (Matrix.mulVec (P ^ n) f) g = B_π f (Matrix.mulVec (P ^ n) g))) ∧
       ((∀ n f, 0 ≤ B_π f (Matrix.mulVec (P ^ n) f)) ∧
        (∀ n f, f ≠ 0 → 0 < B_π f (Matrix.mulVec (P ^ n) f))) ∧
       ((∀ n f, (B_π f (Matrix.mulVec (P ^ n) f)) ^ 2 ≤
          B_π f f * B_π f (Matrix.mulVec (P ^ (2 * n)) f)) ∧
        (∀ n f, B_π f (Matrix.mulVec (P ^ (n + 1)) f) ≤ B_π f (Matrix.mulVec (P ^ n) f)) ∧
        (∀ n f, B_π f (Matrix.mulVec (P ^ n) f) ≤ B_π f f ∧
          B_π (Matrix.mulVec (P ^ n) f) (Matrix.mulVec (P ^ n) f) ≤ B_π f f)) ∧
       ((∀ n f, B_π (fun s => f s - E_π f) (Matrix.mulVec (P ^ n) (fun s => f s - E_π f)) =
          B_π f (Matrix.mulVec (P ^ n) f) - (E_π f) ^ 2) ∧
        (∀ γ : ℝ, S.HasGapAtLeast γ ↔
          ∀ f, E_π f = 0 → ∀ n : ℕ,
            B_π f (Matrix.mulVec (P ^ (R * n)) f) ≤ Real.exp (-γ * (n : ℝ)) * B_π f f) ∧
        (∀ γ : ℝ, S.HasGapAtLeast γ → ∀ f (n : ℕ),
          B_π (fun s => Matrix.mulVec (P ^ (R * n)) f s - E_π f)
              (fun s => Matrix.mulVec (P ^ (R * n)) f s - E_π f) ≤
            Real.exp (-2 * γ * (n : ℝ)) * B_π (fun s => f s - E_π f) (fun s => f s - E_π f)))) :=
  Proofs.torus_transfer_concrete_reflection_positivity_and_semigroup_proof w1 w2 R hw1 hw2 hR β h hβ

/-- Sections 1–5 conditional bridge (`#90`, `PROVED GIVEN BulkScalingSystem` and
`ExteriorComparisonSystem` family plus spectral/scattering/KL premises):
unites `BulkScalingSystem` (`bulk`), `ExteriorComparisonSystem` family (`E`), canonical
`torusBoxModel` local DLR + finite-box Eq. `(4.2)` inputs (`#64`), probability-realization
Schwinger linear-growth discharge (`#81`, also discharging `schwinger_perm_symm`), concrete
spectral-fiber / cylinder-sampling inputs, fixed-generator Cook limits (reusing `#79`'s
generator-Gram argument locally) + concrete weighted mass-shell measure (`#78`), and
Källén–Lehmann spin-covariance data (`spinMeasure_integrable_one`, also discharging
`spinMeasure_atom_ne_top`) to discharge 9 interface fields simultaneously (`markov_ratio_at_lw`,
`cylinder_patch_revelation_bayes`, `schwinger_holder_bound`, `schwinger_perm_symm`,
`spinMeasure_atom_ne_top`, `cook_norm_neg`, `cook_norm_pos`, `twoParticleMom_ac`,
`twoParticleMom_pos_open`), plus `0 < m` and both gap identifications (`h_gap_shells`,
`h_gap_scat`), assemble `TorusCountSystem`, `AllShellsSystem`, `HaagRuelleSystem`, and
`MainTheoremSystem`, and invoke **all 5 parts of Theorem 1.1 (`a`–`e`)** (including absolute
continuity of the two-particle invariant-mass pushforward), Theorem 4.1 (`torus_state_count`),
and `#77` exact residue & logarithmic mass-gap recovery in a single end-to-end theorem.
Physical realizations of the remaining interface premises remain hypotheses of this theorem. -/
theorem sec2_to_sec5_unified_main_theorem_from_exterior_and_bulk
    {reg : Regime} {seq : RegimeSequence reg}
    {DenseSub FockSpace PhysSpace Poincare ι : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (bulk : BulkScalingSystem reg seq PhysSpace)
    (smulTest : ℝ → bulk.Test → bulk.Test)
    (schwartzSemi : bulk.Test → ℝ) (C_semi C_mean : ℝ)
    (hC_semi : 0 < C_semi) (hC_mean : 0 ≤ C_mean)
    (hsemi_nn : ∀ f, 0 ≤ schwartzSemi f)
    (hproxy_nn : ∀ f, 0 ≤ bulk.proxyKernelInt f)
    (hproxy_homog : ∀ (t : ℝ) (f : bulk.Test),
      bulk.proxyKernelInt (smulTest t f) = t ^ 2 * bulk.proxyKernelInt f)
    (hproxy_le : ∀ f, bulk.proxyKernelInt f ≤ C_semi ^ 2 * (schwartzSemi f) ^ 2)
    (hprob_real : ∀ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (_ : MeasureTheory.IsProbabilityMeasure μ) (field : bulk.Test → Ω → ℝ),
        (∀ f, |bulk.meanLaw X f| ≤ C_mean * schwartzSemi f) ∧
        (∀ f, MeasureTheory.AEStronglyMeasurable (fun ω => field f ω - bulk.meanLaw X f) μ) ∧
        (∀ (f : bulk.Test) (t : ℝ),
          MeasureTheory.Integrable (fun ω => Real.exp (t * (field f ω - bulk.meanLaw X f))) μ ∧
          (∫ ω, Real.exp (t * (field f ω - bulk.meanLaw X f)) ∂μ) ≤
            Real.exp (bulk.logLaplace_lim (smulTest t f))) ∧
        (∀ (j : ℕ) (fs : Fin j → bulk.Test),
          bulk.lawMom X j fs = ∫ ω, (∏ i : Fin j, field (fs i) ω) ∂μ))
    (IsOSReconstructionOf : ReconstructedWightmanData bulk.Test PhysSpace → bulk.LimitLaw → Prop)
    (IsGaussianWightman : ReconstructedWightmanData bulk.Test PhysSpace → Prop)
    (os_reconstruction : ∀ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
      (∃ C1 : ℝ, 0 < C1 ∧ ∀ (j : ℕ) (fs : Fin j → bulk.Test),
        |bulk.lawMom X j fs| ≤
          C1 ^ j * Real.sqrt (Nat.factorial j : ℝ) * ∏ i : Fin j, schwartzSemi (fs i)) →
      (∀ (j : ℕ) (σ : Equiv.Perm (Fin j)) (fs : Fin j → bulk.Test),
        bulk.lawMom X j (fs ∘ σ) = bulk.lawMom X j fs) →
      (∀ (g : bulk.Eucl) (j : ℕ) (fs : Fin j → bulk.Test),
        bulk.lawMom X j (fun i => bulk.act g (fs i)) = bulk.lawMom X j fs) →
      (∀ v : PhysSpace, bulk.isPosTime v → 0 ≤ bulk.pair 0 v v) →
      (∀ v : PhysSpace, bulk.centered v →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → bulk.pair t v v ≤ C * Real.exp (-bulk.decayRate * t)) →
      ∃ W : ReconstructedWightmanData bulk.Test PhysSpace, IsOSReconstructionOf W X)
    (gaussian_transfer : ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
      IsOSReconstructionOf W X → IsGaussianWightman W → ∀ f : bulk.Test, bulk.fourthCumulantLaw X f = 0)
    (E : ∀ ν : ℝ, 0 < ν → ν < bulk.spectralLowerEdge bulk.centered → ExteriorComparisonSystem reg seq)
    (hE_ν : ∀ ν (h1 : 0 < ν) (h2 : ν < bulk.spectralLowerEdge bulk.centered), (E ν h1 h2).ν = ν)
    (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
        (torusConfig_card_pos seq k w1 w2 hw1 hw2))
    (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
    (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ)
    (isConcrete : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
        (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2))
    (hlocal_dlr : ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < bulk.spectralLowerEdge bulk.centered),
      ∃ C_pat : ℝ, ∃ k_pat w_pat : ℕ, 0 < C_pat ∧
        ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → w_pat ≤ w →
          letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
          let l : ℕ := w / 4
          let d : ℝ := (l : ℝ) - 1
          ∃ (p : ℕ) (g_p : Fin p → (E ν hν0 hνm).Geom k d)
            (A_p : Fin p → Bool → Set ((E ν hν0 hνm).Ω k))
            (BIdx : Fin p → Type) (_ : ∀ j, Fintype (BIdx j)) (_ : ∀ j, Nonempty (BIdx j))
            (D_p : ∀ j, BIdx j → Set ((E ν hν0 hνm).Ω k)) (t0 : ℕ),
            (p : ℝ) ≤ C_pat * (w : ℝ) ^ 2 ∧
            (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
            (∀ j b, @MeasurableSet ((E ν hν0 hνm).Ω k)
                (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j))) (D_p j b) ∧
                0 < ((E ν hν0 hνm).prob k (D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b)).toReal) ∧
            ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t →
              letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
              let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k)
                (seq.β k) (seq.h k) (seq.β_pos k).le
              ∃ (U Int Bd : Fin p → Finset (TorusBox w w t (seq.R k))),
                (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
                Finset.univ.biUnion U = torusBoxRow0 w w t (seq.R k) ∧
                ∀ j : Fin p,
                  U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
                  Disjoint (Int j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  Disjoint (Bd j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  (∀ x ∈ Int j, ∀ y : TorusBox w w t (seq.R k), y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
                  ∀ (e : Bool) (b : SpinConfig (Bd j)),
                    ∃ idx : BIdx j,
                      Mbox.condExpect (Bd j) b
                        (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) =
                      ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j idx)).toReal /
                        ((E ν hν0 hνm).prob k (D_p j idx)).toReal)
    (C_box : ℝ) (hCbox : 0 < C_box) (w_thresh k_thresh : ℕ → ℕ)
    (hfinite_box_4_2 : ∀ K : ℕ, 1 ≤ K →
      ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        w_thresh K ≤ w → k_thresh K ≤ k →
        let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
        lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
        let ε := C_box * (w : ℝ) ^ 4 *
          Real.exp (-(bulk.spectralLowerEdge bulk.centered / 2) * (lw : ℝ) / 8)
        2 * ε ≤ 1 / 2 →
        0 < lw →
        ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → seq.R k * lw < t * seq.R k →
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
          let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          ∀ s : SpinConfig (TorusRow w1 w2 (seq.R k)),
            (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s ∧
                (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
              Mbox.prob σ) ≤
            Real.exp ε *
              ((∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                  (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s), Mbox.prob σ) *
               (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                  (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
                Mbox.prob σ)))
    (massSpec : Set ℝ) (multiplicity : ℝ → ℕ∞)
    (massSpec_ge_m : ∀ lam ∈ massSpec, bulk.spectralLowerEdge bulk.centered ≤ lam)
    (multiplicity_pos : ∀ lam ∈ massSpec, 0 < multiplicity lam)
    (m_is_lower_edge : ∀ ε : ℝ, 0 < ε →
      ∃ lam ∈ massSpec, lam < bulk.spectralLowerEdge bulk.centered + ε)
    (fiber : ∀ (b : ℝ), bulk.spectralLowerEdge bulk.centered ≤ b →
      b < 2 * bulk.spectralLowerEdge bulk.centered → SpectralFiberSystem)
    (fiber_m : ∀ b h1 h2, (fiber b h1 h2).m = bulk.spectralLowerEdge bulk.centered)
    (fiber_b : ∀ b h1 h2, (fiber b h1 h2).b = b)
    (fiber_spec : ∀ b h1 h2, (fiber b h1 h2).massSpec = massSpec)
    (fiber_mult : ∀ b h1 h2, (fiber b h1 h2).multiplicity = multiplicity)
    (cylinder_sampling_approx : ∀ (b : ℝ) (h1 : bulk.spectralLowerEdge bulk.centered ≤ b)
      (h2 : b < 2 * bulk.spectralLowerEdge bulk.centered),
      ∀ (y0 y a t ε : ℝ), b < y0 → y0 < y → y < 2 * bulk.spectralLowerEdge bulk.centered → 0 < a →
        b ^ 2 + 2 * a ^ 2 < y0 ^ 2 → 0 < t → 0 < ε →
        ∀ (n : ℕ), 1 ≤ n →
        ∀ (e : Fin n → (fiber b h1 h2).Fiber),
          (∀ lam p1 p2 : ℝ, bulk.spectralLowerEdge bulk.centered ≤ lam → lam ≤ b →
            |p1| ≤ a → |p2| ≤ a → Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0) →
          (∀ i j : Fin n, ∀ k1 k2 l1 l2 : ℤ,
            ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
              (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
                star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
                  spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) *
              (fiber b h1 h2).innerK (e i) (e j) =
            if (i = j ∧ k1 = l1 ∧ k2 = l2) then 1 else 0) →
          ∃ (C_n c_cmp : ℝ) (w_s : ℕ), 0 < C_n ∧ 0 < c_cmp ∧
            ∀ (j : ℕ), w_s ≤ 2 ^ j →
              let w := 2 ^ j
              have hw : 1 ≤ w := Nat.one_le_two_pow
              let Nw : ℕ := n * (Nat.floor (a * (w : ℝ) / (4 * Real.pi))) ^ 2
              ∃ (v aVec : Fin Nw → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace),
                (∀ p q : Fin Nw, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0) ∧
                (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) ∧
                (∀ p : Fin Nw, Real.exp (-t * y0) ≤ (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re) ∧
                (∀ p : Fin Nw, ‖aVec p - v p‖ ≤ ε) ∧
                ∃ k_s : ℕ, ∀ k : ℕ, k_s ≤ k →
                  letI := prod_neZero_of_pos seq k w hw
                  let M := Fintype.card (SpinConfig (TorusRow w w (seq.R k)))
                  let S := spec k w w hw hw
                  let t_R : ℝ := ((Nat.floor ((seq.R k : ℝ) * t) : ℕ) : ℝ) / (seq.R k : ℝ)
                  ∃ a_R : Fin Nw → Fin M → ℂ,
                    ∀ p q : Fin Nw,
                      ‖(∑ r : Fin M, star (a_R p r) * a_R q r) - @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤
                        C_n * Real.exp (-c_cmp * (w : ℝ)) ∧
                      ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
                        @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤
                        C_n * Real.exp (-c_cmp * (w : ℝ)))
    (spinCov : ℝ → ℝ) (spinMeasure : MeasureTheory.Measure ℝ)
    (spinCov_eq_kl : ∀ r : ℝ, 0 < r →
      spinCov r = kallenLehmannCov spinMeasure (bulk.spectralLowerEdge bulk.centered) r)
    (spinMeasure_supported : ∀ U : Set ℝ, MeasurableSet U → Disjoint U massSpec →
      spinMeasure U = 0)
    (spinMeasure_integrable_one :
      MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici (bulk.spectralLowerEdge bulk.centered))
        spinMeasure)
    (linSpecMeasure : PhysSpace → MeasureTheory.Measure (ℝ × ℝ))
    (linSpecMeasure_finite : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      MeasureTheory.IsFiniteMeasure (linSpecMeasure w))
    (linSpecMeasure_pair_eq : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      ∀ t : ℝ, 0 ≤ t → bulk.pair t w w = ∫ p : ℝ × ℝ, Real.exp (-t * p.1) ∂(linSpecMeasure w))
    (linSpecMeasure_energy_ge_mass : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      ∀ᵐ p : ℝ × ℝ ∂(linSpecMeasure w), p.2 ≤ p.1)
    (linSpecMeasure_mass_ac : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map Prod.snd (linSpecMeasure w)) spinMeasure)
    (embed : DenseSub →ₗ[ℂ] FockSpace) (embed_dense : DenseRange embed)
    (embed_norm : ∀ ψ : DenseSub, ‖embed ψ‖ = ‖ψ‖)
    (VacOneSpace : Set FockSpace) (vacOne_nonempty : ∃ x ∈ VacOneSpace, x ≠ 0)
    (natFull : FockSpace →L[ℂ] PhysSpace)
    (poincare_nonempty : Nonempty Poincare)
    (U_dense : Poincare → DenseSub → DenseSub)
    (U_fock_act : Poincare → (FockSpace →L[ℂ] FockSpace))
    (U_phys_act : Poincare → (PhysSpace →L[ℂ] PhysSpace))
    (embed_U : ∀ g ψ, embed (U_dense g ψ) = U_fock_act g (embed ψ))
    (cook : ℝ → (DenseSub →ₗ[ℂ] PhysSpace))
    (cookDeriv : ℝ → DenseSub → PhysSpace)
    (cook_hasDerivAt : ∀ (ψ : DenseSub) (t : ℝ),
      HasDerivAt (fun s : ℝ => cook s ψ) (cookDeriv t ψ) t)
    (cook_deriv_bound : ∀ ψ : DenseSub, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ‖cookDeriv t ψ‖ ≤ C / (1 + t ^ 2))
    (gen : ι → DenseSub)
    (hgen_span : ∀ ψ : DenseSub, ∃ (k : ℕ) (c : Fin k → ℂ) (idx : Fin k → ι),
      ψ = ∑ a : Fin k, c a • gen (idx a))
    (hgen_gram : ∀ i j : ι,
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atBot
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))) ∧
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atTop
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))))
    (IsVacOrOneDense : DenseSub → Prop)
    (cook_nat_vac_one : ∀ t : ℝ, ∀ ψ : DenseSub, IsVacOrOneDense ψ → cook t ψ = natFull (embed ψ))
    (vacOne_in_closure : VacOneSpace ⊆ closure (embed '' {ψ : DenseSub | IsVacOrOneDense ψ}))
    (boostInterp : Poincare → ℝ → ℝ → DenseSub → PhysSpace)
    (boostInterpDeriv : Poincare → ℝ → ℝ → DenseSub → PhysSpace)
    (boostInterp_zero : ∀ g t ψ, boostInterp g t 0 ψ = U_phys_act g (cook t ψ))
    (boostInterp_one : ∀ g t ψ, boostInterp g t 1 ψ = cook t (U_dense g ψ))
    (boostInterp_hasDerivAt : ∀ g t ψ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => boostInterp g t u ψ) (boostInterpDeriv g t s ψ) s)
    (boostInterp_deriv_bound : ∀ g ψ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖boostInterpDeriv g t s ψ‖ ≤ C / (1 + t ^ 2))
    (w_scat : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
    (hw_cont : Continuous w_scat) (hw_nn : ∀ q, 0 ≤ w_scat q)
    (hw_pos : ∀ q, q.1 ≠ q.2 → 0 < w_scat q) :
    let m : ℝ := bulk.spectralLowerEdge bulk.centered
    let μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
      MeasureTheory.volume.withDensity (fun q => ENNReal.ofReal
        (w_scat q / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
          Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))))
    ((∃ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        (∀ f : bulk.Test,
          Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) ∧
        IsOSReconstructionOf W X ∧ ¬ IsGaussianWightman W) ∧
      (∀ v : PhysSpace,
        (∀ t : ℝ, 0 ≤ t → bulk.pair t v v = bulk.pair 0 v v) →
        bulk.pair 0 (bulk.centeredPart v) (bulk.centeredPart v) = 0) ∧
      0 < m ∧ (∃ Λ : ℝ, 0 < Λ ∧ m ≤ Λ)) ∧
    (∀ y : ℝ, 0 < y → y < 2 * m →
      ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
        ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
          ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
            C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
    ((∀ b : ℝ, b < 2 * m →
        FiniteShellsUpTo massSpec multiplicity m b ∧
        (∀ lam ∈ massSpec ∩ Set.Icc m b,
          IsolatedInMassSpec massSpec lam ∧ 0 < multiplicity lam ∧ multiplicity lam < ⊤)) ∧
      IsolatedInMassSpec massSpec m ∧ 0 < multiplicity m ∧ multiplicity m < ⊤) ∧
    (0 < (spinMeasure {m}).toReal ∧
      (∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
        ∀ r : ℝ, 1 ≤ r →
          |spinCov r - (spinMeasure {m}).toReal * yukawaKernel r m| ≤
            C * (Real.exp (-(m + ε) * r) / r)) ∧
      (∀ r : ℝ, 1 ≤ r → 0 < spinCov r) ∧
      Filter.Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * spinCov r)
        Filter.atTop (nhds (spinMeasure {m}).toReal) ∧
      Filter.Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * spinCov r))
        Filter.atTop (nhds m)) ∧
    (∃ W_in W_out : FockSpace →ₗᵢ[ℂ] PhysSpace,
      (∀ ψ : DenseSub,
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atBot (nhds (W_in (embed ψ))) ∧
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atTop (nhds (W_out (embed ψ)))) ∧
      (∀ x ∈ VacOneSpace, W_in x = natFull x ∧ W_out x = natFull x) ∧
      (∀ g : Poincare, ∀ x : FockSpace,
        U_phys_act g (W_in x) = W_in (U_fock_act g x) ∧
        U_phys_act g (W_out x) = W_out (U_fock_act g x))) ∧
    (MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) MeasureTheory.volume ∧
      measureSupport (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) = Set.Ici (2 * m) ∧
      (∀ M : ℝ, (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) {M} = 0)) :=
  Proofs.sec2_to_sec5_unified_main_theorem_from_exterior_and_bulk_proof
    bulk smulTest schwartzSemi C_semi C_mean hC_semi hC_mean hsemi_nn hproxy_nn hproxy_homog
    hproxy_le hprob_real IsOSReconstructionOf IsGaussianWightman
    os_reconstruction gaussian_transfer E hE_ν spec perron perronVec isConcrete hlocal_dlr
    C_box hCbox w_thresh k_thresh hfinite_box_4_2 massSpec multiplicity massSpec_ge_m
    multiplicity_pos m_is_lower_edge fiber fiber_m fiber_b fiber_spec fiber_mult
    cylinder_sampling_approx spinCov spinMeasure spinCov_eq_kl spinMeasure_supported
    spinMeasure_integrable_one linSpecMeasure linSpecMeasure_finite
    linSpecMeasure_pair_eq linSpecMeasure_energy_ge_mass linSpecMeasure_mass_ac
    embed embed_dense embed_norm VacOneSpace vacOne_nonempty natFull poincare_nonempty
    U_dense U_fock_act U_phys_act embed_U cook cookDeriv cook_hasDerivAt cook_deriv_bound
    gen hgen_span hgen_gram IsVacOrOneDense cook_nat_vac_one vacOne_in_closure
    boostInterp boostInterpDeriv boostInterp_zero boostInterp_one boostInterp_hasDerivAt
    boostInterp_deriv_bound w_scat hw_cont hw_nn hw_pos


/-! ### Local-to-Diagonal, Sampling Columns, Ordered Wick, Quotient Descent, Resolvent & Lorentz Invariance (`#91–#96`) -/

/-- Section 4.2–4.3 (`#91`, `PROVED GIVEN ExteriorComparisonSystem` at `ν = m / 2` plus local
unpinned midpoint & small-cube DLR inputs):
1. Algebraically independent finite-Ising prefix-cancellation identity inside this conditional
 theorem (`pinnedPrefixModel_condExpect_cancel`: prefix pins outside both the large cube interior and its boundary cancel
 from the boundary-conditioned expectation via `#63(1)` + finite DLR spatial Markov).
2. Derives the global two-row diagonal hypothesis (`hfinite_box_4_2`) of `#64` and `#90`
 directly from `E_half : ExteriorComparisonSystem reg seq` (`E_half.ν = m / 2`), two-midpoint
 grid partitions (`p ≤ 4 w²`, `q ≤ 8 w²`), unpinned midpoint bulk matching, and small-cube
 bounded ratio `M_bd ≥ 1` via `#63`, with some constant `C_box > 0` (the proof takes
 `C_box = 4096 * M_bd * C_ext`). -/
theorem sec4_local_patch_dlr_to_finite_box_4_2_diagonal
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (hm : 0 < m)
    (E_half : ExteriorComparisonSystem reg seq) (hE_half : E_half.ν = m / 2)
    (M_bd : ℝ) (hMbd : 1 ≤ M_bd)
    (k_loc w_loc : ℕ)
    (h_local_mid_small :
      ∀ (K w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        1 ≤ K → w_loc ≤ w → k_loc ≤ k →
        let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
        lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
        16 ≤ lw →
        let d : ℝ := (lw : ℝ) / 8
        ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → 2 * lw ≤ t →
          letI : NeZero (w1 * seq.R k) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
          letI : NeZero (w2 * seq.R k) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
          letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
          let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          let A := torusBoxRow0 w1 w2 t (seq.R k)
          let L := torusBoxMidLayers w1 w2 t (seq.R k) (seq.R k * lw)
          let B := torusBoxRowAt w1 w2 t (seq.R k) (seq.R k * lw)
          ∃ (p q : ℕ) (_ : 1 ≤ p) (A_pat : Fin p → Finset (TorusBox w1 w2 t (seq.R k)))
            (L_pat : Fin q → Finset (TorusBox w1 w2 t (seq.R k))),
            (p : ℝ) ≤ 4 * (w : ℝ) ^ 2 ∧ (q : ℝ) ≤ 8 * (w : ℝ) ^ 2 ∧
            (∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) ∧
            (∃ hA_union : Finset.univ.biUnion A_pat = A,
              (∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
              Finset.univ.biUnion L_pat = L ∧
              (∀ b : Fin q,
                ∃ (Int_L S_L : Finset (TorusBox w1 w2 t (seq.R k)))
                  (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
                  (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
                  (D_L : BIdx → Set (E_half.Ω k)),
                  L_pat b ⊆ Int_L ∧ Disjoint Int_L S_L ∧
                  Disjoint Int_L A ∧ Disjoint S_L A ∧
                  Disjoint Int_L B ∧ Disjoint S_L B ∧
                  (∀ x ∈ Int_L, ∀ y : TorusBox w1 w2 t (seq.R k),
                    y ∉ Int_L ∪ S_L → Mbox.J x y = 0) ∧
                  (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                    0 < (E_half.prob k (A_L u)).toReal) ∧
                  (∀ idx : BIdx,
                    @MeasurableSet (E_half.Ω k)
                      (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                    0 < (E_half.prob k (D_L idx)).toReal) ∧
                  (∀ (u : Bool) (b_cfg : SpinConfig S_L),
                    ∃ idx : BIdx,
                      Mbox.condExpect S_L b_cfg
                        (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0) =
                      (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                        (E_half.prob k (D_L idx)).toReal)) ∧
              (∀ (i : SpinConfig A) (a : Fin p),
                let C_a := prefixSubset A_pat a.1
                let τ_a := restrictToPrefix A_pat hA_union i a.1
                let M_a := pinnedPrefixModel Mbox C_a τ_a
                let D_a := A_pat a
                let τD := restrictToPatch A_pat hA_union i a
                ∃ (Int_s S_s : Finset (TorusBox w1 w2 t (seq.R k))) (m_s : ℝ),
                  0 < m_s ∧ D_a ⊆ Int_s ∧ Disjoint Int_s S_s ∧
                  Disjoint Int_s L ∧ Disjoint S_s L ∧
                  (∀ x ∈ Int_s, ∀ y : TorusBox w1 w2 t (seq.R k),
                    y ∉ Int_s ∪ S_s → M_a.J x y = 0) ∧
                  (∀ b_cfg : SpinConfig S_s,
                    m_s ≤ M_a.condExpect S_s b_cfg
                      (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ∧
                    M_a.condExpect S_s b_cfg
                      (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ≤ M_bd * m_s)))) :
    (∀ {V : Type} [Fintype V] [DecidableEq V]
       (M : FiniteIsingModel V) (C U Int S : Finset V) (τC : SpinConfig C),
       U ⊆ Int → Disjoint Int S → Disjoint Int C → Disjoint S C →
       (∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ S → M.J x y = 0) →
       ∀ (f : SpinConfig V → ℝ),
         (∀ σ₁ σ₂, (∀ v ∈ U, σ₁ v = σ₂ v) → f σ₁ = f σ₂) →
         ∀ b : SpinConfig S, (pinnedPrefixModel M C τC).condExpect S b f = M.condExpect S b f) ∧
    (∃ (C_box : ℝ) (w_thresh k_thresh : ℕ → ℕ), 0 < C_box ∧
      ∀ K : ℕ, 1 ≤ K →
        ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          w_thresh K ≤ w → k_thresh K ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          let ε := C_box * (w : ℝ) ^ 4 * Real.exp (-(m / 2) * (lw : ℝ) / 8)
          2 * ε ≤ 1 / 2 →
          0 < lw →
          ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → seq.R k * lw < t * seq.R k →
            letI := prod_neZero_of_pos seq k w1 hw1
            letI := prod_neZero_of_pos seq k w2 hw2
            letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
            let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            ∀ s : SpinConfig (TorusRow w1 w2 (seq.R k)),
              (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                  (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s ∧
                  (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
                Mbox.prob σ) ≤
              Real.exp ε *
                ((∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                    (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s), Mbox.prob σ) *
                 (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                    (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
                  Mbox.prob σ))) :=
  Proofs.sec4_local_patch_dlr_to_finite_box_4_2_diagonal_proof
    m hm E_half hE_half M_bd hMbd k_loc w_loc h_local_mid_small

/-- Section 5.2 (`#92`, `P1080–1123`):
1. **Concrete complex spectral columns `a_R(p, i)` for BOTH ordinary (`h = 0`) and time-transferred
 (`h = floor(R t)`) Gram matrices:** given any concrete 3D Ising torus spectrum
 `IsConcreteTorusSpectrum w1 w2 R β h_field S lam ξ` and any family of `N` complex row functions
 `f : Fin N → SpinConfig Λ → ℂ`, constructs ONE complex column family `a_R : Fin N → Fin M → ℂ`
 yielding `∑_i star(a_R p i) exp(-h E_i / R) a_R q i = ∑_{s,u} π(s) (P^h)(s, u) star(f p s) f q u`
 for EVERY `h : ℕ` (including `h = 0` and `h = floor(R t)` with `t_R = floor(R t) / R`).
2. **Finite-window reflected-chain expectation reduction:** for any `L`-step future-window complex
 observables `F : Fin N → (Fin (L + 1) → SpinConfig Λ) → ℂ`, defining conditional row functions
 `f_p(s₀) = ∑_{path, path 0 = s₀} (∏_j P(path j, path(j+1))) * F_p(path)`, the reflected-conjugate
 + `h`-shifted finite-chain expectation starting at time `-L` in law `π` equals
 `∑_{s,u} π(s) (P^h)(s, u) star(f_p s) f_q u` (and thus `∑_i star(a_R p i) exp(-h E_i / R) a_R q i`).
3. **Centered `(π/a) ℤ²` sampling grid & complex comparison error assembly:** for any `a > 0`, `w : ℕ`,
 `d := floor(a w / (4π))`, shifted indices `i - floor(d/2)` (`0 ≤ i < d`) lie in `[-d/2, d/2]`,
 scaled coordinates lie in `[-w/8, w/8]²` with exact count `n * d²`, and real/imaginary cylinder
 error `≤ C B² exp(-c w)` + bulk convergence error `≤ exp(-c w)` yield complex error
 `≤ (2 C B² + 1) exp(-c w)` (`C_n = 2 C B² + 1` independent of `w`). -/
theorem sec5_stationary_chain_sampling_columns_and_centered_grid :
    (∀ (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β h_field : ℝ),
       0 < β →
       letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
       letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
       ∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ)
         (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
         IsConcreteTorusSpectrum w1 w2 R β h_field S lam ξ →
         let P := markovKernelOfPerron (torusTransferMatrix w1 w2 R β h_field) lam ξ
         let π := stationaryLawOfPerron ξ
         ∀ {N : ℕ} (f : Fin N → SpinConfig (TorusRow w1 w2 R) → ℂ),
           ∃ a_R : Fin N → Fin M → ℂ,
             (∀ (h : ℕ) (p q : Fin N),
               (∑ s : SpinConfig (TorusRow w1 w2 R), ∑ u : SpinConfig (TorusRow w1 w2 R),
                 ((π s * (P ^ h) s u : ℝ) : ℂ) * star (f p s) * f q u) =
               ∑ i : Fin M, star (a_R p i) *
                 ((Real.exp (-(h : ℝ) * S.E i / (R : ℝ)) : ℝ) : ℂ) * a_R q i) ∧
             (∀ p q : Fin N,
               (∑ s : SpinConfig (TorusRow w1 w2 R), ((π s : ℝ) : ℂ) * star (f p s) * f q s) =
               ∑ i : Fin M, star (a_R p i) * a_R q i) ∧
             (∀ (t : ℝ) (p q : Fin N),
               let h := Nat.floor ((R : ℝ) * t)
               let t_R : ℝ := (h : ℝ) / (R : ℝ)
               (∑ s : SpinConfig (TorusRow w1 w2 R), ∑ u : SpinConfig (TorusRow w1 w2 R),
                 ((π s * (P ^ h) s u : ℝ) : ℂ) * star (f p s) * f q u) =
               ∑ i : Fin M, star (a_R p i) *
                 ((Real.exp (-t_R * S.E i) : ℝ) : ℂ) * a_R q i)) ∧
    (∀ (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β h_field : ℝ),
       0 < β →
       letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
       letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
       ∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ)
         (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
         IsConcreteTorusSpectrum w1 w2 R β h_field S lam ξ →
         let P := markovKernelOfPerron (torusTransferMatrix w1 w2 R β h_field) lam ξ
         let π := stationaryLawOfPerron ξ
         ∀ {N L : ℕ} (F : Fin N → (Fin (L + 1) → SpinConfig (TorusRow w1 w2 R)) → ℂ),
           let f : Fin N → SpinConfig (TorusRow w1 w2 R) → ℂ := fun p s0 =>
             ∑ path : Fin (L + 1) → SpinConfig (TorusRow w1 w2 R),
               if path 0 = s0 then
                 ((∏ j : Fin L, P (path j.castSucc) (path j.succ) : ℝ) : ℂ) * F p path
               else 0
           ∀ (h : ℕ) (p q : Fin N),
             (∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w1 w2 R),
              ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w1 w2 R),
                ((π (pathL 0) * (∏ j : Fin L, P (pathL j.castSucc) (pathL j.succ)) *
                  (P ^ h) (pathL (Fin.last L)) (pathR 0) *
                  (∏ j : Fin L, P (pathR j.castSucc) (pathR j.succ)) : ℝ) : ℂ) *
                star (F p (fun j => pathL j.rev)) * F q pathR) =
             ∑ s : SpinConfig (TorusRow w1 w2 R), ∑ u : SpinConfig (TorusRow w1 w2 R),
               ((π s * (P ^ h) s u : ℝ) : ℂ) * star (f p s) * f q u) ∧
    (∀ (a : ℝ), 0 < a → ∀ (n w : ℕ),
       let d := Nat.floor (a * (w : ℝ) / (4 * Real.pi))
       Fintype.card (Fin n × Fin d × Fin d) = n * d ^ 2 ∧
       ∀ i : Fin d,
         let k : ℤ := (i : ℤ) - ((d / 2 : ℕ) : ℤ)
         |(k : ℝ)| ≤ (d : ℝ) / 2 ∧
         |(k : ℝ) * (Real.pi / a)| ≤ (w : ℝ) / 8) ∧
    (∀ (C B c w : ℝ) (z_cyl z_bulk z_lim : ℂ),
       0 ≤ C → 0 ≤ B →
       |z_cyl.re - z_bulk.re| ≤ C * B ^ 2 * Real.exp (-c * w) →
       |z_cyl.im - z_bulk.im| ≤ C * B ^ 2 * Real.exp (-c * w) →
       ‖z_bulk - z_lim‖ ≤ Real.exp (-c * w) →
       ‖z_cyl - z_lim‖ ≤ (2 * C * B ^ 2 + 1) * Real.exp (-c * w)) :=
  Proofs.sec5_stationary_chain_sampling_columns_and_centered_grid_proof

/-- Sections 1–5 conditional bridge (`#93`, `PROVED GIVEN BulkScalingSystem`
and `ExteriorComparisonSystem` family plus local unpinned midpoint & small-cube DLR, spectral,
scattering, and KL premises):
derives the conclusions of `#90` after replacing the global finite-box diagonal assumption
(`hfinite_box_4_2`) by local unpinned midpoint and small-cube hypotheses and deriving the
lower-edge witness `AllShellsSystem.m_is_lower_edge` without new assumptions:
1. Proves `AllShellsSystem.m_is_lower_edge` without new assumptions via `#48`
 (`sec5_no_atom_faster_decay`) + `bulk_decayRateSet_eq_linear` + `bulk_decayRateSet_bddAbove`
 + `spinMeasure_supported`;
2. Replaces **`hfinite_box_4_2`** via `#91` (`sec4_local_patch_dlr_to_finite_box_4_2_diagonal_proof`),
 deriving it from `E (m / 2)`, unpinned midpoint bulk matching, and small-cube bounded ratio
 `M_bd ≥ 1`, with some constant `C_box > 0` (the proof of `#91` takes `C_box = 4096 * M_bd * C_ext`);
3. Discharges 10 interface record fields simultaneously (all 9 record fields of `#90`:
 `markov_ratio_at_lw`, `cylinder_patch_revelation_bayes`, `schwinger_holder_bound`,
 `schwinger_perm_symm`, `spinMeasure_atom_ne_top`, `cook_norm_neg`, `cook_norm_pos`,
 `twoParticleMom_ac`, `twoParticleMom_pos_open`, plus `m_is_lower_edge`), together with `0 < m`
 and both gap equalities, and proves all 5 parts of Theorem 1.1(a)–(e) (including two-particle
 pushforward AC), Theorem 4.1, and `#77` exact residue & logarithmic mass-gap recovery.
Remaining physical realizations and explicit inputs (OS reconstruction, Gaussian transfer,
exterior family, local square/midpoint DLR & small-cube controls, spectral & sampling data, spin
representation, actions, derivatives, generators, and Gram limits) remain hypotheses of this theorem. -/
theorem sec2_to_sec5_unified_main_theorem_v2_no_lower_edge_or_diag
    {reg : Regime} {seq : RegimeSequence reg}
    {DenseSub FockSpace PhysSpace Poincare ι : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (bulk : BulkScalingSystem reg seq PhysSpace)
    (smulTest : ℝ → bulk.Test → bulk.Test)
    (schwartzSemi : bulk.Test → ℝ) (C_semi C_mean : ℝ)
    (hC_semi : 0 < C_semi) (hC_mean : 0 ≤ C_mean)
    (hsemi_nn : ∀ f, 0 ≤ schwartzSemi f)
    (hproxy_nn : ∀ f, 0 ≤ bulk.proxyKernelInt f)
    (hproxy_homog : ∀ (t : ℝ) (f : bulk.Test),
      bulk.proxyKernelInt (smulTest t f) = t ^ 2 * bulk.proxyKernelInt f)
    (hproxy_le : ∀ f, bulk.proxyKernelInt f ≤ C_semi ^ 2 * (schwartzSemi f) ^ 2)
    (hprob_real : ∀ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (_ : MeasureTheory.IsProbabilityMeasure μ) (field : bulk.Test → Ω → ℝ),
        (∀ f, |bulk.meanLaw X f| ≤ C_mean * schwartzSemi f) ∧
        (∀ f, MeasureTheory.AEStronglyMeasurable (fun ω => field f ω - bulk.meanLaw X f) μ) ∧
        (∀ (f : bulk.Test) (t : ℝ),
          MeasureTheory.Integrable (fun ω => Real.exp (t * (field f ω - bulk.meanLaw X f))) μ ∧
          (∫ ω, Real.exp (t * (field f ω - bulk.meanLaw X f)) ∂μ) ≤
            Real.exp (bulk.logLaplace_lim (smulTest t f))) ∧
        (∀ (j : ℕ) (fs : Fin j → bulk.Test),
          bulk.lawMom X j fs = ∫ ω, (∏ i : Fin j, field (fs i) ω) ∂μ))
    (IsOSReconstructionOf : ReconstructedWightmanData bulk.Test PhysSpace → bulk.LimitLaw → Prop)
    (IsGaussianWightman : ReconstructedWightmanData bulk.Test PhysSpace → Prop)
    (os_reconstruction : ∀ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
      (∃ C1 : ℝ, 0 < C1 ∧ ∀ (j : ℕ) (fs : Fin j → bulk.Test),
        |bulk.lawMom X j fs| ≤
          C1 ^ j * Real.sqrt (Nat.factorial j : ℝ) * ∏ i : Fin j, schwartzSemi (fs i)) →
      (∀ (j : ℕ) (σ : Equiv.Perm (Fin j)) (fs : Fin j → bulk.Test),
        bulk.lawMom X j (fs ∘ σ) = bulk.lawMom X j fs) →
      (∀ (g : bulk.Eucl) (j : ℕ) (fs : Fin j → bulk.Test),
        bulk.lawMom X j (fun i => bulk.act g (fs i)) = bulk.lawMom X j fs) →
      (∀ v : PhysSpace, bulk.isPosTime v → 0 ≤ bulk.pair 0 v v) →
      (∀ v : PhysSpace, bulk.centered v →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → bulk.pair t v v ≤ C * Real.exp (-bulk.decayRate * t)) →
      ∃ W : ReconstructedWightmanData bulk.Test PhysSpace, IsOSReconstructionOf W X)
    (gaussian_transfer : ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
      IsOSReconstructionOf W X → IsGaussianWightman W → ∀ f : bulk.Test, bulk.fourthCumulantLaw X f = 0)
    (E : ∀ ν : ℝ, 0 < ν → ν < bulk.spectralLowerEdge bulk.centered → ExteriorComparisonSystem reg seq)
    (hE_ν : ∀ ν (h1 : 0 < ν) (h2 : ν < bulk.spectralLowerEdge bulk.centered), (E ν h1 h2).ν = ν)
    (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
        (torusConfig_card_pos seq k w1 w2 hw1 hw2))
    (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
    (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ)
    (isConcrete : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
        (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2))
    (hlocal_dlr : ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < bulk.spectralLowerEdge bulk.centered),
      ∃ C_pat : ℝ, ∃ k_pat w_pat : ℕ, 0 < C_pat ∧
        ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → w_pat ≤ w →
          letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
          let l : ℕ := w / 4
          let d : ℝ := (l : ℝ) - 1
          ∃ (p : ℕ) (g_p : Fin p → (E ν hν0 hνm).Geom k d)
            (A_p : Fin p → Bool → Set ((E ν hν0 hνm).Ω k))
            (BIdx : Fin p → Type) (_ : ∀ j, Fintype (BIdx j)) (_ : ∀ j, Nonempty (BIdx j))
            (D_p : ∀ j, BIdx j → Set ((E ν hν0 hνm).Ω k)) (t0 : ℕ),
            (p : ℝ) ≤ C_pat * (w : ℝ) ^ 2 ∧
            (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
            (∀ j b, @MeasurableSet ((E ν hν0 hνm).Ω k)
                (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j))) (D_p j b) ∧
                0 < ((E ν hν0 hνm).prob k (D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b)).toReal) ∧
            ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t →
              letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
              let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k)
                (seq.β k) (seq.h k) (seq.β_pos k).le
              ∃ (U Int Bd : Fin p → Finset (TorusBox w w t (seq.R k))),
                (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
                Finset.univ.biUnion U = torusBoxRow0 w w t (seq.R k) ∧
                ∀ j : Fin p,
                  U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
                  Disjoint (Int j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  Disjoint (Bd j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  (∀ x ∈ Int j, ∀ y : TorusBox w w t (seq.R k), y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
                  ∀ (e : Bool) (b : SpinConfig (Bd j)),
                    ∃ idx : BIdx j,
                      Mbox.condExpect (Bd j) b
                        (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) =
                      ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j idx)).toReal /
                        ((E ν hν0 hνm).prob k (D_p j idx)).toReal)
    (M_bd : ℝ) (hMbd : 1 ≤ M_bd) (k_loc w_loc : ℕ)
    (h_local_mid_small :
      ∀ (h1 : 0 < bulk.spectralLowerEdge bulk.centered / 2)
        (h2 : bulk.spectralLowerEdge bulk.centered / 2 < bulk.spectralLowerEdge bulk.centered),
        let E_half := E (bulk.spectralLowerEdge bulk.centered / 2) h1 h2
        ∀ (K w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          1 ≤ K → w_loc ≤ w → k_loc ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          16 ≤ lw →
          let d : ℝ := (lw : ℝ) / 8
          ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → 2 * lw ≤ t →
            letI : NeZero (w1 * seq.R k) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
            letI : NeZero (w2 * seq.R k) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
            letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
            let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            let A := torusBoxRow0 w1 w2 t (seq.R k)
            let L := torusBoxMidLayers w1 w2 t (seq.R k) (seq.R k * lw)
            let B := torusBoxRowAt w1 w2 t (seq.R k) (seq.R k * lw)
            ∃ (p q : ℕ) (_ : 1 ≤ p) (A_pat : Fin p → Finset (TorusBox w1 w2 t (seq.R k)))
              (L_pat : Fin q → Finset (TorusBox w1 w2 t (seq.R k))),
              (p : ℝ) ≤ 4 * (w : ℝ) ^ 2 ∧ (q : ℝ) ≤ 8 * (w : ℝ) ^ 2 ∧
              (∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) ∧
              (∃ hA_union : Finset.univ.biUnion A_pat = A,
                (∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
                Finset.univ.biUnion L_pat = L ∧
                (∀ b : Fin q,
                  ∃ (Int_L S_L : Finset (TorusBox w1 w2 t (seq.R k)))
                    (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
                    (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
                    (D_L : BIdx → Set (E_half.Ω k)),
                    L_pat b ⊆ Int_L ∧ Disjoint Int_L S_L ∧
                    Disjoint Int_L A ∧ Disjoint S_L A ∧
                    Disjoint Int_L B ∧ Disjoint S_L B ∧
                    (∀ x ∈ Int_L, ∀ y : TorusBox w1 w2 t (seq.R k),
                      y ∉ Int_L ∪ S_L → Mbox.J x y = 0) ∧
                    (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                      0 < (E_half.prob k (A_L u)).toReal) ∧
                    (∀ idx : BIdx,
                      @MeasurableSet (E_half.Ω k)
                        (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                      0 < (E_half.prob k (D_L idx)).toReal) ∧
                    (∀ (u : Bool) (b_cfg : SpinConfig S_L),
                      ∃ idx : BIdx,
                        Mbox.condExpect S_L b_cfg
                          (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0) =
                        (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                          (E_half.prob k (D_L idx)).toReal)) ∧
                (∀ (i : SpinConfig A) (a : Fin p),
                  let C_a := prefixSubset A_pat a.1
                  let τ_a := restrictToPrefix A_pat hA_union i a.1
                  let M_a := pinnedPrefixModel Mbox C_a τ_a
                  let D_a := A_pat a
                  let τD := restrictToPatch A_pat hA_union i a
                  ∃ (Int_s S_s : Finset (TorusBox w1 w2 t (seq.R k))) (m_s : ℝ),
                    0 < m_s ∧ D_a ⊆ Int_s ∧ Disjoint Int_s S_s ∧
                    Disjoint Int_s L ∧ Disjoint S_s L ∧
                    (∀ x ∈ Int_s, ∀ y : TorusBox w1 w2 t (seq.R k),
                      y ∉ Int_s ∪ S_s → M_a.J x y = 0) ∧
                    (∀ b_cfg : SpinConfig S_s,
                      m_s ≤ M_a.condExpect S_s b_cfg
                        (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ∧
                      M_a.condExpect S_s b_cfg
                        (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ≤ M_bd * m_s))))
    (massSpec : Set ℝ) (multiplicity : ℝ → ℕ∞)
    (massSpec_ge_m : ∀ lam ∈ massSpec, bulk.spectralLowerEdge bulk.centered ≤ lam)
    (multiplicity_pos : ∀ lam ∈ massSpec, 0 < multiplicity lam)
    (fiber : ∀ (b : ℝ), bulk.spectralLowerEdge bulk.centered ≤ b →
      b < 2 * bulk.spectralLowerEdge bulk.centered → SpectralFiberSystem)
    (fiber_m : ∀ b h1 h2, (fiber b h1 h2).m = bulk.spectralLowerEdge bulk.centered)
    (fiber_b : ∀ b h1 h2, (fiber b h1 h2).b = b)
    (fiber_spec : ∀ b h1 h2, (fiber b h1 h2).massSpec = massSpec)
    (fiber_mult : ∀ b h1 h2, (fiber b h1 h2).multiplicity = multiplicity)
    (cylinder_sampling_approx : ∀ (b : ℝ) (h1 : bulk.spectralLowerEdge bulk.centered ≤ b)
      (h2 : b < 2 * bulk.spectralLowerEdge bulk.centered),
      ∀ (y0 y a t ε : ℝ), b < y0 → y0 < y → y < 2 * bulk.spectralLowerEdge bulk.centered → 0 < a →
        b ^ 2 + 2 * a ^ 2 < y0 ^ 2 → 0 < t → 0 < ε →
        ∀ (n : ℕ), 1 ≤ n →
        ∀ (e : Fin n → (fiber b h1 h2).Fiber),
          (∀ lam p1 p2 : ℝ, bulk.spectralLowerEdge bulk.centered ≤ lam → lam ≤ b →
            |p1| ≤ a → |p2| ≤ a → Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0) →
          (∀ i j : Fin n, ∀ k1 k2 l1 l2 : ℤ,
            ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
              (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
                star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
                  spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) *
              (fiber b h1 h2).innerK (e i) (e j) =
            if (i = j ∧ k1 = l1 ∧ k2 = l2) then 1 else 0) →
          ∃ (C_n c_cmp : ℝ) (w_s : ℕ), 0 < C_n ∧ 0 < c_cmp ∧
            ∀ (j : ℕ), w_s ≤ 2 ^ j →
              let w := 2 ^ j
              have hw : 1 ≤ w := Nat.one_le_two_pow
              let Nw : ℕ := n * (Nat.floor (a * (w : ℝ) / (4 * Real.pi))) ^ 2
              ∃ (v aVec : Fin Nw → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace),
                (∀ p q : Fin Nw, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0) ∧
                (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) ∧
                (∀ p : Fin Nw, Real.exp (-t * y0) ≤ (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re) ∧
                (∀ p : Fin Nw, ‖aVec p - v p‖ ≤ ε) ∧
                ∃ k_s : ℕ, ∀ k : ℕ, k_s ≤ k →
                  letI := prod_neZero_of_pos seq k w hw
                  let M := Fintype.card (SpinConfig (TorusRow w w (seq.R k)))
                  let S := spec k w w hw hw
                  let t_R : ℝ := ((Nat.floor ((seq.R k : ℝ) * t) : ℕ) : ℝ) / (seq.R k : ℝ)
                  ∃ a_R : Fin Nw → Fin M → ℂ,
                    ∀ p q : Fin Nw,
                      ‖(∑ r : Fin M, star (a_R p r) * a_R q r) - @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤
                        C_n * Real.exp (-c_cmp * (w : ℝ)) ∧
                      ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
                        @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤
                        C_n * Real.exp (-c_cmp * (w : ℝ)))
    (spinCov : ℝ → ℝ) (spinMeasure : MeasureTheory.Measure ℝ)
    (spinCov_eq_kl : ∀ r : ℝ, 0 < r →
      spinCov r = kallenLehmannCov spinMeasure (bulk.spectralLowerEdge bulk.centered) r)
    (spinMeasure_supported : ∀ U : Set ℝ, MeasurableSet U → Disjoint U massSpec →
      spinMeasure U = 0)
    (spinMeasure_integrable_one :
      MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici (bulk.spectralLowerEdge bulk.centered))
        spinMeasure)
    (linSpecMeasure : PhysSpace → MeasureTheory.Measure (ℝ × ℝ))
    (linSpecMeasure_finite : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      MeasureTheory.IsFiniteMeasure (linSpecMeasure w))
    (linSpecMeasure_pair_eq : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      ∀ t : ℝ, 0 ≤ t → bulk.pair t w w = ∫ p : ℝ × ℝ, Real.exp (-t * p.1) ∂(linSpecMeasure w))
    (linSpecMeasure_energy_ge_mass : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      ∀ᵐ p : ℝ × ℝ ∂(linSpecMeasure w), p.2 ≤ p.1)
    (linSpecMeasure_mass_ac : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map Prod.snd (linSpecMeasure w)) spinMeasure)
    (embed : DenseSub →ₗ[ℂ] FockSpace) (embed_dense : DenseRange embed)
    (embed_norm : ∀ ψ : DenseSub, ‖embed ψ‖ = ‖ψ‖)
    (VacOneSpace : Set FockSpace) (vacOne_nonempty : ∃ x ∈ VacOneSpace, x ≠ 0)
    (natFull : FockSpace →L[ℂ] PhysSpace)
    (poincare_nonempty : Nonempty Poincare)
    (U_dense : Poincare → DenseSub → DenseSub)
    (U_fock_act : Poincare → (FockSpace →L[ℂ] FockSpace))
    (U_phys_act : Poincare → (PhysSpace →L[ℂ] PhysSpace))
    (embed_U : ∀ g ψ, embed (U_dense g ψ) = U_fock_act g (embed ψ))
    (cook : ℝ → (DenseSub →ₗ[ℂ] PhysSpace))
    (cookDeriv : ℝ → DenseSub → PhysSpace)
    (cook_hasDerivAt : ∀ (ψ : DenseSub) (t : ℝ),
      HasDerivAt (fun s : ℝ => cook s ψ) (cookDeriv t ψ) t)
    (cook_deriv_bound : ∀ ψ : DenseSub, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ‖cookDeriv t ψ‖ ≤ C / (1 + t ^ 2))
    (gen : ι → DenseSub)
    (hgen_span : ∀ ψ : DenseSub, ∃ (k : ℕ) (c : Fin k → ℂ) (idx : Fin k → ι),
      ψ = ∑ a : Fin k, c a • gen (idx a))
    (hgen_gram : ∀ i j : ι,
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atBot
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))) ∧
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atTop
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))))
    (IsVacOrOneDense : DenseSub → Prop)
    (cook_nat_vac_one : ∀ t : ℝ, ∀ ψ : DenseSub, IsVacOrOneDense ψ → cook t ψ = natFull (embed ψ))
    (vacOne_in_closure : VacOneSpace ⊆ closure (embed '' {ψ : DenseSub | IsVacOrOneDense ψ}))
    (boostInterp : Poincare → ℝ → ℝ → DenseSub → PhysSpace)
    (boostInterpDeriv : Poincare → ℝ → ℝ → DenseSub → PhysSpace)
    (boostInterp_zero : ∀ g t ψ, boostInterp g t 0 ψ = U_phys_act g (cook t ψ))
    (boostInterp_one : ∀ g t ψ, boostInterp g t 1 ψ = cook t (U_dense g ψ))
    (boostInterp_hasDerivAt : ∀ g t ψ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => boostInterp g t u ψ) (boostInterpDeriv g t s ψ) s)
    (boostInterp_deriv_bound : ∀ g ψ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖boostInterpDeriv g t s ψ‖ ≤ C / (1 + t ^ 2))
    (w_scat : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
    (hw_cont : Continuous w_scat) (hw_nn : ∀ q, 0 ≤ w_scat q)
    (hw_pos : ∀ q, q.1 ≠ q.2 → 0 < w_scat q) :
    let m : ℝ := bulk.spectralLowerEdge bulk.centered
    let μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
      MeasureTheory.volume.withDensity (fun q => ENNReal.ofReal
        (w_scat q / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
          Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))))
    (∀ h : ℝ, 0 < h → ∃ lam ∈ massSpec, lam < m + h) ∧
    ((∃ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        (∀ f : bulk.Test,
          Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) ∧
        IsOSReconstructionOf W X ∧ ¬ IsGaussianWightman W) ∧
      (∀ v : PhysSpace,
        (∀ t : ℝ, 0 ≤ t → bulk.pair t v v = bulk.pair 0 v v) →
        bulk.pair 0 (bulk.centeredPart v) (bulk.centeredPart v) = 0) ∧
      0 < m ∧ (∃ Λ : ℝ, 0 < Λ ∧ m ≤ Λ)) ∧
    (∀ y : ℝ, 0 < y → y < 2 * m →
      ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
        ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
          ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
            C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
    ((∀ b : ℝ, b < 2 * m →
        FiniteShellsUpTo massSpec multiplicity m b ∧
        (∀ lam ∈ massSpec ∩ Set.Icc m b,
          IsolatedInMassSpec massSpec lam ∧ 0 < multiplicity lam ∧ multiplicity lam < ⊤)) ∧
      IsolatedInMassSpec massSpec m ∧ 0 < multiplicity m ∧ multiplicity m < ⊤) ∧
    (0 < (spinMeasure {m}).toReal ∧
      (∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
        ∀ r : ℝ, 1 ≤ r →
          |spinCov r - (spinMeasure {m}).toReal * yukawaKernel r m| ≤
            C * (Real.exp (-(m + ε) * r) / r)) ∧
      (∀ r : ℝ, 1 ≤ r → 0 < spinCov r) ∧
      Filter.Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * spinCov r)
        Filter.atTop (nhds (spinMeasure {m}).toReal) ∧
      Filter.Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * spinCov r))
        Filter.atTop (nhds m)) ∧
    (∃ W_in W_out : FockSpace →ₗᵢ[ℂ] PhysSpace,
      (∀ ψ : DenseSub,
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atBot (nhds (W_in (embed ψ))) ∧
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atTop (nhds (W_out (embed ψ)))) ∧
      (∀ x ∈ VacOneSpace, W_in x = natFull x ∧ W_out x = natFull x) ∧
      (∀ g : Poincare, ∀ x : FockSpace,
        U_phys_act g (W_in x) = W_in (U_fock_act g x) ∧
        U_phys_act g (W_out x) = W_out (U_fock_act g x))) ∧
    (MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) MeasureTheory.volume ∧
      measureSupport (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) = Set.Ici (2 * m) ∧
      (∀ M : ℝ, (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) {M} = 0)) :=
  Proofs.sec2_to_sec5_unified_main_theorem_v2_no_lower_edge_or_diag_proof
    bulk smulTest schwartzSemi C_semi C_mean hC_semi hC_mean hsemi_nn hproxy_nn hproxy_homog
    hproxy_le hprob_real IsOSReconstructionOf IsGaussianWightman
    os_reconstruction gaussian_transfer E hE_ν spec perron perronVec isConcrete hlocal_dlr
    M_bd hMbd k_loc w_loc h_local_mid_small massSpec multiplicity massSpec_ge_m
    multiplicity_pos fiber fiber_m fiber_b fiber_spec fiber_mult
    cylinder_sampling_approx spinCov spinMeasure spinCov_eq_kl spinMeasure_supported
    spinMeasure_integrable_one linSpecMeasure linSpecMeasure_finite
    linSpecMeasure_pair_eq linSpecMeasure_energy_ge_mass linSpecMeasure_mass_ac
    embed embed_dense embed_norm VacOneSpace vacOne_nonempty natFull poincare_nonempty
    U_dense U_fock_act U_phys_act embed_U cook cookDeriv cook_hasDerivAt cook_deriv_bound
    gen hgen_span hgen_gram IsVacOrOneDense cook_nat_vac_one vacOne_in_closure
    boostInterp boostInterpDeriv boostInterp_zero boostInterp_one boostInterp_hasDerivAt
    boostInterp_deriv_bound w_scat hw_cont hw_nn hw_pos

/-- Section 1.1(a) & 5.1 (`P998–1015`): From separated-slab ordered Wick identities (no Wick
assumption on coincident tuples) to `|∑ R - 3 (∑ Q)²| ≤ 24 (2r + 1) C⁴ T³ δ` via `#72`,
probability-space `L⁴` moment realization, `δ ↓ 0` fourth-cumulant vanishing & uncentered
shift invariance, compact-test 4-moment continuity, and short-distance non-Gaussianity
contradiction. -/
theorem sec5_ordered_wick_to_fourth_cumulant_vanishing :
    (∀ (M r : ℕ) (C δ T : ℝ)
       (Q : Fin M → Fin M → ℝ) (R : Fin M → Fin M → Fin M → Fin M → ℝ),
       0 ≤ C → 0 ≤ δ → (M : ℝ) * δ ≤ T →
       (∀ a b : Fin M, |Q a b| ≤ C ^ 2 * δ ^ 2) →
       (∀ a b c d : Fin M, |R a b c d| ≤ C ^ 4 * δ ^ 4) →
       (∀ α : Fin 4 → Fin M,
         (∀ u v : Fin 4, u ≠ v → (r : ℤ) < |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)|) →
         R (α 0) (α 1) (α 2) (α 3) =
           Q (α 0) (α 1) * Q (α 2) (α 3) +
           Q (α 0) (α 2) * Q (α 1) (α 3) +
           Q (α 0) (α 3) * Q (α 1) (α 2)) →
       |(∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M, R a b c d) -
         3 * (∑ a : Fin M, ∑ b : Fin M, Q a b) ^ 2| ≤
         24 * (2 * (r : ℝ) + 1) * C ^ 4 * T ^ 3 * δ) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
       μ Set.univ = 1 →
       ∀ (M : ℕ) (Y : Fin M → Ω → ℝ) (C δ : ℝ),
       0 ≤ C → 0 ≤ δ →
       (∀ a : Fin M, MeasureTheory.AEStronglyMeasurable (Y a) μ) →
       (∀ a : Fin M, MeasureTheory.Integrable (fun ω => (Y a ω) ^ 4) μ) →
       (∀ a : Fin M, (∫ ω, (Y a ω) ^ 4 ∂μ) ≤ C ^ 4 * δ ^ 4) →
       (∀ a b : Fin M,
         MeasureTheory.Integrable (fun ω => Y a ω * Y b ω) μ ∧
         |∫ ω, Y a ω * Y b ω ∂μ| ≤ C ^ 2 * δ ^ 2) ∧
       (∀ a b c d : Fin M,
         MeasureTheory.Integrable (fun ω => Y a ω * Y b ω * Y c ω * Y d ω) μ ∧
         |∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂μ| ≤ C ^ 4 * δ ^ 4)) ∧
    (∀ (c₂ c₃ c₄ m₁ : ℝ) (r : ℕ) (C T : ℝ),
       0 ≤ C → 0 ≤ T →
       (∀ δ : ℝ, 0 < δ → |c₄ - 3 * c₂ ^ 2| ≤ 24 * (2 * (r : ℝ) + 1) * C ^ 4 * T ^ 3 * δ) →
       let m₂ := c₂ + m₁ ^ 2
       let m₃ := c₃ + 3 * m₁ * c₂ + m₁ ^ 3
       let m₄ := c₄ + 4 * m₁ * c₃ + 6 * m₁ ^ 2 * c₂ + m₁ ^ 4
       c₄ - 3 * c₂ ^ 2 = 0 ∧
       m₄ - 4 * m₁ * m₃ - 3 * m₂ ^ 2 + 12 * m₁ ^ 2 * m₂ - 6 * m₁ ^ 4 = 0) ∧
    (∀ {ι : Type} (l : Filter ι) [l.NeBot]
       (m₁s m₂s m₃s m₄s : ι → ℝ) (m₁ m₂ m₃ m₄ : ℝ),
       Filter.Tendsto m₁s l (nhds m₁) →
       Filter.Tendsto m₂s l (nhds m₂) →
       Filter.Tendsto m₃s l (nhds m₃) →
       Filter.Tendsto m₄s l (nhds m₄) →
       (∀ᶠ n in l,
         m₄s n - 4 * m₁s n * m₃s n - 3 * (m₂s n) ^ 2 + 12 * (m₁s n) ^ 2 * m₂s n -
           6 * (m₁s n) ^ 4 = 0) →
       m₄ - 4 * m₁ * m₃ - 3 * m₂ ^ 2 + 12 * m₁ ^ 2 * m₂ - 6 * m₁ ^ 4 = 0) ∧
    (∀ (c₂ c₄ : ℝ) (r : ℕ) (C T : ℝ),
       0 ≤ C → 0 ≤ T →
       c₄ - 3 * c₂ ^ 2 ≠ 0 →
       ¬ (∀ δ : ℝ, 0 < δ → |c₄ - 3 * c₂ ^ 2| ≤ 24 * (2 * (r : ℝ) + 1) * C ^ 4 * T ^ 3 * δ)) :=
  Proofs.sec5_ordered_wick_to_fourth_cumulant_vanishing_proof

/-- Section 5.4 & 1.1(d) (`P1241–1355`): Empty-context two-letter swap missing-edge
orthogonality (`a = 0`), equal-length (`P^{2r}(2r + r(r-1)/2 + 2r² K^r) η`) and unequal-length
(`P^{r+s}(r + s) η → 0`) sector Gram limits, non-injective formal-sum quotient descent
(`R → F → H`, no norm on `R`), per-boost dense representative-pair covariance, and nested
shell-cutoff compatibility. -/
theorem sec5_two_letter_swap_orthogonality_and_quotient_descent :
    (∀ {α : Type} (W : ℝ → List α → ℂ) (b c : α) (a : ℂ) (η : ℝ → ℝ)
       (l : Filter ℝ) [l.NeBot],
       (∀ t, W t [b, c] = a) →
       (∀ t, W t [c, b] = 0) →
       (∀ t, ‖W t [b, c] - W t [c, b]‖ ≤ η t) →
       Filter.Tendsto η l (nhds 0) →
       a = 0) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       {r P : ℕ} (ψ φ : Fin r → H) (ψ_p φ_p : Fin r → Fin P → H),
       (∀ i : Fin r, ψ i = ∑ a : Fin P, ψ_p i a) →
       (∀ i : Fin r, φ i = ∑ b : Fin P, φ_p i b) →
       ∀ (B_term C_term : ℝ → (Fin r → Fin P) → H) (K : ℝ) (η : ℝ → ℝ),
       1 ≤ K → (∀ t, 0 ≤ η t) →
       (∀ (t : ℝ) (α β : Fin r → Fin P),
         (∃ σ : Equiv.Perm (Fin r),
           ‖@inner ℂ H _ (B_term t α) (C_term t β) -
             ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (σ i) (β (σ i)))‖ ≤
             (((r * (r - 1) / 2 : ℕ) : ℝ) + 2 * (r : ℝ) ^ 2 * K ^ r) * η t ∧
           ∀ τ : Equiv.Perm (Fin r), τ ≠ σ →
             (∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (τ i) (β (τ i)))) = 0) ∨
         (‖@inner ℂ H _ (B_term t α) (C_term t β)‖ ≤ (2 * (r : ℝ)) * η t ∧
           ∀ τ : Equiv.Perm (Fin r),
             (∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (τ i) (β (τ i)))) = 0)) →
       ∀ t : ℝ,
         ‖@inner ℂ H _ (∑ α : Fin r → Fin P, B_term t α) (∑ β : Fin r → Fin P, C_term t β) -
           ((Nat.factorial r : ℝ) : ℂ) * bosonicSymInner ψ φ‖ ≤
           ((P : ℝ) ^ (2 * r) *
             (2 * (r : ℝ) + ((r * (r - 1) / 2 : ℕ) : ℝ) + 2 * (r : ℝ) ^ 2 * K ^ r)) * η t) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       {r s P : ℕ} (B_term : ℝ → (Fin r → Fin P) → H) (C_term : ℝ → (Fin s → Fin P) → H)
       (η : ℝ → ℝ),
       (∀ t α β, ‖@inner ℂ H _ (B_term t α) (C_term t β)‖ ≤ ((r + s : ℕ) : ℝ) * η t) →
       (∀ t : ℝ,
         ‖@inner ℂ H _ (∑ α : Fin r → Fin P, B_term t α) (∑ β : Fin s → Fin P, C_term t β)‖ ≤
           ((P : ℝ) ^ (r + s) * ((r + s : ℕ) : ℝ)) * η t) ∧
       (∀ l : Filter ℝ, Filter.Tendsto η l (nhds 0) →
         Filter.Tendsto
           (fun t => @inner ℂ H _ (∑ α : Fin r → Fin P, B_term t α)
             (∑ β : Fin s → Fin P, C_term t β)) l (nhds 0))) ∧
    (∀ {R FockSpace PhysSpace ι : Type}
       [AddCommGroup R] [Module ℂ R]
       [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace]
       [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
       (J : R →ₗ[ℂ] FockSpace) (A : ℝ → (R →ₗ[ℂ] PhysSpace))
       (l : Filter ℝ) [l.NeBot] (gen : ι → R),
       DenseRange J →
       Submodule.span ℂ (Set.range gen) = ⊤ →
       (∀ a : ι, ∃ w : PhysSpace, Filter.Tendsto (fun t => A t (gen a)) l (nhds w)) →
       (∀ a b : ι, Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (A t (gen a)) (A t (gen b))) l
         (nhds (@inner ℂ FockSpace _ (J (gen a)) (J (gen b))))) →
       ∃! W : FockSpace →ₗᵢ[ℂ] PhysSpace,
         ∀ r : R, Filter.Tendsto (fun t => A t r) l (nhds (W (J r)))) ∧
    (∀ {R FockSpace PhysSpace : Type}
       [AddCommGroup R] [Module ℂ R]
       [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace]
       [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
       (J : R →ₗ[ℂ] FockSpace) (A : ℝ → (R →ₗ[ℂ] PhysSpace))
       (l : Filter ℝ) [l.NeBot] (W : FockSpace →ₗᵢ[ℂ] PhysSpace)
       (U_F : FockSpace →L[ℂ] FockSpace) (U_H : PhysSpace →L[ℂ] PhysSpace)
       (Pairs : Set (R × R)),
       (∀ r : R, Filter.Tendsto (fun t => A t r) l (nhds (W (J r)))) →
       closure ((fun p : R × R => J p.1) '' Pairs) = Set.univ →
       (∀ p ∈ Pairs, J p.2 = U_F (J p.1)) →
       (∀ p ∈ Pairs, Filter.Tendsto (fun t => U_H (A t p.1) - A t p.2) l (nhds 0)) →
       ∀ x : FockSpace, U_H (W x) = W (U_F x)) ∧
    (∀ {R₁ F₁ F₂ PhysSpace : Type}
       [AddCommGroup R₁] [Module ℂ R₁]
       [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
       [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
       [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
       (J₁ : R₁ →ₗ[ℂ] F₁) (ι : F₁ →ₗᵢ[ℂ] F₂)
       (A₁ : ℝ → (R₁ →ₗ[ℂ] PhysSpace)) (l : Filter ℝ) [l.NeBot]
       (W₁ : F₁ →ₗᵢ[ℂ] PhysSpace) (W₂ : F₂ →ₗᵢ[ℂ] PhysSpace),
       DenseRange J₁ →
       (∀ r : R₁, Filter.Tendsto (fun t => A₁ t r) l (nhds (W₁ (J₁ r)))) →
       (∀ r : R₁, Filter.Tendsto (fun t => A₁ t r) l (nhds (W₂ (ι (J₁ r))))) →
       W₂.comp ι = W₁) :=
  Proofs.sec5_two_letter_swap_orthogonality_and_quotient_descent_proof

/-- Section 2.3/5.1 & 5.4: Concrete OS Hille–Yosida resolvent `R_λ u = ∫_{0}^∞ e^{-λ t} S_t u dt`
(Bochner integrability, `‖R_λ u‖ ≤ ‖u‖ / λ`, symmetry, positivity, exact first resolvent identity,
and spectral-gap extension to `λ > -r`) AND exact `(1, 2)` Lorentz-boost invariance of
`MinkowskiVec.dot`, `OnMassShell m`, `twoParticleInvMass m`, and the bare 2D mass-shell measure
`μ_m` in every spatial boost direction `θ : ℝ` (weighted measures additionally require boost
invariance of `w`). -/
theorem sec5_os_hille_yosida_resolvent_and_lorentz_measure_invariance :
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
       (S : ℝ → (H →L[ℝ] H)),
       S 0 = ContinuousLinearMap.id ℝ H →
       (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t)) →
       (∀ t : ℝ, 0 ≤ t → ∀ u v : H, @inner ℝ H _ (S t u) v = @inner ℝ H _ u (S t v)) →
       (∀ t : ℝ, 0 ≤ t → ∀ u : H, ‖S t u‖ ≤ ‖u‖) →
       (∀ u : H, ContinuousOn (fun t : ℝ => S t u) (Set.Ici 0)) →
       let R : ℝ → H → H := fun lam u => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t u
       (∀ lam : ℝ, 0 < lam → ∀ u : H,
         MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-lam * t) • S t u)
           (Set.Ioi 0) MeasureTheory.volume ∧
         ‖R lam u‖ ≤ ‖u‖ / lam) ∧
       (∀ lam : ℝ, 0 < lam → ∀ u v : H,
         @inner ℝ H _ (R lam u) v = @inner ℝ H _ u (R lam v)) ∧
       (∀ lam : ℝ, 0 < lam → ∀ u : H, 0 ≤ @inner ℝ H _ u (R lam u)) ∧
       (∀ lam μ : ℝ, 0 < lam → 0 < μ → ∀ u : H,
         R lam u - R μ u = (μ - lam) • R lam (R μ u)) ∧
       (∀ (r lam : ℝ) (u : H), 0 < lam + r →
         (∀ t : ℝ, 0 ≤ t → ‖S t u‖ ≤ Real.exp (-r * t) * ‖u‖) →
         MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-lam * t) • S t u)
           (Set.Ioi 0) MeasureTheory.volume ∧
         ‖R lam u‖ ≤ ‖u‖ / (lam + r))) ∧
    (∀ (m c s θ : ℝ), 0 < m → 0 < c → c ^ 2 - s ^ 2 = 1 →
       let rotVec : ℝ → MinkowskiVec → MinkowskiVec := fun α k =>
         ⟨k.e, Real.cos α * k.p1 - Real.sin α * k.p2, Real.sin α * k.p1 + Real.cos α * k.p2⟩
       let boostVec1 : MinkowskiVec → MinkowskiVec := fun k =>
         ⟨c * k.e + s * k.p1, c * k.p1 + s * k.e, k.p2⟩
       let boostVec : MinkowskiVec → MinkowskiVec := fun k => rotVec θ (boostVec1 (rotVec (-θ) k))
       let rot2D : ℝ → ℝ × ℝ → ℝ × ℝ := fun α p =>
         (Real.cos α * p.1 - Real.sin α * p.2, Real.sin α * p.1 + Real.cos α * p.2)
       let boostSpatial1 : ℝ × ℝ → ℝ × ℝ := fun p =>
         (c * p.1 + s * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2), p.2)
       let boostSpatial : ℝ × ℝ → ℝ × ℝ := fun p => rot2D θ (boostSpatial1 (rot2D (-θ) p))
       let μ_m : MeasureTheory.Measure (ℝ × ℝ) :=
         MeasureTheory.volume.withDensity (fun p : ℝ × ℝ =>
           ENNReal.ofReal (1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2))))
       (∀ k l : MinkowskiVec, (boostVec k).dot (boostVec l) = k.dot l) ∧
       (∀ k : MinkowskiVec, k.OnMassShell m → (boostVec k).OnMassShell m) ∧
       (∀ p : ℝ × ℝ,
         boostVec (MinkowskiVec.onShell m p.1 p.2) =
           MinkowskiVec.onShell m (boostSpatial p).1 (boostSpatial p).2) ∧
       (∀ q : (ℝ × ℝ) × (ℝ × ℝ),
         twoParticleInvMass m (boostSpatial q.1, boostSpatial q.2) = twoParticleInvMass m q) ∧
       MeasureTheory.Measure.map boostSpatial μ_m = μ_m) :=
  Proofs.sec5_os_hille_yosida_resolvent_and_lorentz_measure_invariance_proof

/-! ### Sampling/Gaussian Discharge, Far-Shell & Parity Closure, Poincaré/OS Generator & Unified Sections 1–5 Bridge (`#97–#103`) -/

/-- Section 5.2 & Prop. 5.3 (`#97`, `PROVED GIVEN TorusCountSystem` plus `L`-step bounded complex
cylinder observables on the centered `n d²`-index subset of `(π/a) ℤ² ∩ [-w/8, w/8]²`):
1. Proves concrete `L`-step conditional-row norm bound `‖f p s₀‖ ≤ B` and reflected-chain Gram
 norm bound `‖E_cyl h p q‖ ≤ B²` on any concrete 3D Ising torus spectrum `IsConcreteTorusSpectrum`.
2. Directly discharges `AllShellsSystem.cylinder_sampling_approx` via `#92`, constructing ONE
 complex column family `a_R : Fin Nw → Fin M → ℂ` (`Nw = n * ⌊a w / (4π)⌋²`) matching both
 ordinary and time-transferred continuum Gram matrices within `(2 C B² + 1) exp(-c w)` from
 real/imaginary cylinder comparison (`≤ C B² exp(-c w)`) and fixed-`w` bulk-to-continuum error
 (`≤ exp(-c w)`). -/
theorem sec5_cylinder_sampling_approx_discharge_from_columns
    {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (torus : TorusCountSystem reg seq)
    (fiber : ∀ (b : ℝ), torus.m ≤ b → b < 2 * torus.m → SpectralFiberSystem)
    (h_cyl_sampling :
      ∀ (b : ℝ) (h1 : torus.m ≤ b) (h2 : b < 2 * torus.m),
        ∀ (y0 y a t ε : ℝ), b < y0 → y0 < y → y < 2 * torus.m → 0 < a →
          b ^ 2 + 2 * a ^ 2 < y0 ^ 2 → 0 < t → 0 < ε →
          ∀ (n : ℕ), 1 ≤ n →
          ∀ (e : Fin n → (fiber b h1 h2).Fiber),
            (∀ lam p1 p2 : ℝ, torus.m ≤ lam → lam ≤ b → |p1| ≤ a → |p2| ≤ a →
              Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0) →
            (∀ i j : Fin n, ∀ k1 k2 l1 l2 : ℤ,
              ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
                (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
                  star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
                    spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) *
                (fiber b h1 h2).innerK (e i) (e j) =
              if (i = j ∧ k1 = l1 ∧ k2 = l2) then 1 else 0) →
            ∃ (C_cmp B_obs c_cmp : ℝ) (w_s : ℕ),
              0 ≤ C_cmp ∧ 0 ≤ B_obs ∧ 0 < c_cmp ∧
              ∀ (j : ℕ), w_s ≤ 2 ^ j →
                let w := 2 ^ j
                have hw : 1 ≤ w := Nat.one_le_two_pow
                let d := Nat.floor (a * (w : ℝ) / (4 * Real.pi))
                (∀ i : Fin d,
                  let k : ℤ := (i : ℤ) - ((d / 2 : ℕ) : ℤ)
                  |(k : ℝ)| ≤ (d : ℝ) / 2 ∧ |(k : ℝ) * (Real.pi / a)| ≤ (w : ℝ) / 8) →
                ∃ (v_grid aVec_grid : (Fin n × Fin d × Fin d) → PhysSpace)
                  (T_H : PhysSpace →L[ℂ] PhysSpace),
                  (∀ p q, @inner ℂ PhysSpace _ (v_grid p) (v_grid q) = if p = q then 1 else 0) ∧
                  (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) ∧
                  (∀ p, Real.exp (-t * y0) ≤ (@inner ℂ PhysSpace _ (v_grid p) (T_H (v_grid p))).re) ∧
                  (∀ p, ‖aVec_grid p - v_grid p‖ ≤ ε) ∧
                  ∃ k_s : ℕ, ∀ k : ℕ, k_s ≤ k →
                    letI := prod_neZero_of_pos seq k w hw
                    let P := markovKernelOfPerron
                      (torusTransferMatrix w w (seq.R k) (seq.β k) (seq.h k))
                      (torus.perron k w w hw hw) (torus.perronVec k w w hw hw)
                    let π := stationaryLawOfPerron (torus.perronVec k w w hw hw)
                    let h_t := Nat.floor ((seq.R k : ℝ) * t)
                    ∃ (L : ℕ)
                      (F : (Fin n × Fin d × Fin d) →
                        (Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k))) → ℂ)
                      (z_bulk_0 z_bulk_t : (Fin n × Fin d × Fin d) → (Fin n × Fin d × Fin d) → ℂ),
                      (∀ p path, ‖F p path‖ ≤ B_obs) ∧
                      ∀ p q : Fin n × Fin d × Fin d,
                        let E_cyl : ℕ → ℂ := fun h =>
                          ∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
                          ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
                            ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
                              (P ^ h) (pathL (Fin.last L)) (pathR 0) *
                              (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
                            star (F p (fun m => pathL m.rev)) * F q pathR
                        |(E_cyl 0).re - (z_bulk_0 p q).re| ≤
                          C_cmp * B_obs ^ 2 * Real.exp (-c_cmp * (w : ℝ)) ∧
                        |(E_cyl 0).im - (z_bulk_0 p q).im| ≤
                          C_cmp * B_obs ^ 2 * Real.exp (-c_cmp * (w : ℝ)) ∧
                        ‖z_bulk_0 p q - @inner ℂ PhysSpace _ (aVec_grid p) (aVec_grid q)‖ ≤
                          Real.exp (-c_cmp * (w : ℝ)) ∧
                        |(E_cyl h_t).re - (z_bulk_t p q).re| ≤
                          C_cmp * B_obs ^ 2 * Real.exp (-c_cmp * (w : ℝ)) ∧
                        |(E_cyl h_t).im - (z_bulk_t p q).im| ≤
                          C_cmp * B_obs ^ 2 * Real.exp (-c_cmp * (w : ℝ)) ∧
                        ‖z_bulk_t p q - @inner ℂ PhysSpace _ (aVec_grid p) (T_H (aVec_grid q))‖ ≤
                          Real.exp (-c_cmp * (w : ℝ))) :
    (∀ (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β h_field : ℝ),
       0 < β →
       letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
       letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
       ∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ)
         (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
         IsConcreteTorusSpectrum w1 w2 R β h_field S lam ξ →
         let P := markovKernelOfPerron (torusTransferMatrix w1 w2 R β h_field) lam ξ
         let π := stationaryLawOfPerron ξ
         ∀ {N L : ℕ} (F : Fin N → (Fin (L + 1) → SpinConfig (TorusRow w1 w2 R)) → ℂ)
           (B : ℝ), 0 ≤ B → (∀ p path, ‖F p path‖ ≤ B) →
           let f : Fin N → SpinConfig (TorusRow w1 w2 R) → ℂ := fun p s0 =>
             ∑ path : Fin (L + 1) → SpinConfig (TorusRow w1 w2 R),
               if path 0 = s0 then
                 ((∏ m : Fin L, P (path m.castSucc) (path m.succ) : ℝ) : ℂ) * F p path
               else 0
           (∀ (p : Fin N) (s0 : SpinConfig (TorusRow w1 w2 R)), ‖f p s0‖ ≤ B) ∧
           (∀ (h : ℕ) (p q : Fin N),
             ‖∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w1 w2 R),
              ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w1 w2 R),
                ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
                  (P ^ h) (pathL (Fin.last L)) (pathR 0) *
                  (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
                star (F p (fun m => pathL m.rev)) * F q pathR‖ ≤ B ^ 2)) ∧
    (∀ (b : ℝ) (h1 : torus.m ≤ b) (h2 : b < 2 * torus.m),
      ∀ (y0 y a t ε : ℝ), b < y0 → y0 < y → y < 2 * torus.m → 0 < a →
        b ^ 2 + 2 * a ^ 2 < y0 ^ 2 → 0 < t → 0 < ε →
        ∀ (n : ℕ), 1 ≤ n →
        ∀ (e : Fin n → (fiber b h1 h2).Fiber),
          (∀ lam p1 p2 : ℝ, torus.m ≤ lam → lam ≤ b → |p1| ≤ a → |p2| ≤ a →
            Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0) →
          (∀ i j : Fin n, ∀ k1 k2 l1 l2 : ℤ,
            ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
              (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
                star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
                  spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) *
              (fiber b h1 h2).innerK (e i) (e j) =
            if (i = j ∧ k1 = l1 ∧ k2 = l2) then 1 else 0) →
          ∃ (C_n c_cmp : ℝ) (w_s : ℕ), 0 < C_n ∧ 0 < c_cmp ∧
            ∀ (j : ℕ), w_s ≤ 2 ^ j →
              let w := 2 ^ j
              have hw : 1 ≤ w := Nat.one_le_two_pow
              let Nw : ℕ := n * (Nat.floor (a * (w : ℝ) / (4 * Real.pi))) ^ 2
              ∃ (v aVec : Fin Nw → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace),
                (∀ p q : Fin Nw, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0) ∧
                (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) ∧
                (∀ p : Fin Nw, Real.exp (-t * y0) ≤ (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re) ∧
                (∀ p : Fin Nw, ‖aVec p - v p‖ ≤ ε) ∧
                ∃ k_s : ℕ, ∀ k : ℕ, k_s ≤ k →
                  letI := prod_neZero_of_pos seq k w hw
                  let M := Fintype.card (SpinConfig (TorusRow w w (seq.R k)))
                  let S := torus.spec k w w hw hw
                  let t_R : ℝ := ((Nat.floor ((seq.R k : ℝ) * t) : ℕ) : ℝ) / (seq.R k : ℝ)
                  ∃ a_R : Fin Nw → Fin M → ℂ,
                    ∀ p q : Fin Nw,
                      ‖(∑ r : Fin M, star (a_R p r) * a_R q r) -
                        @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤
                        C_n * Real.exp (-c_cmp * (w : ℝ)) ∧
                      ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
                        @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤
                        C_n * Real.exp (-c_cmp * (w : ℝ))) :=
  Proofs.sec5_cylinder_sampling_approx_discharge_from_columns_proof torus fiber h_cyl_sampling

/-- Sections 1.1(a) & 5.1 (`#98`, `PROVED GIVEN BulkScalingSystem` plus separated-slab ordered
Wick approximations with explicit `AEStronglyMeasurable` & fourth-power integrability and
compact-test 1st–4th moment approximation):
Directly discharges `MainTheoremSystem.gaussian_transfer` via `#94` and proves
`¬ IsGaussianWightman W` for every OS reconstruction `W` of any qualifying limiting law `X`
(and in particular for the bulk scaling limit law from `bulk_scaling_limit_proof`), without
assuming `gaussian_transfer`. -/
theorem sec5_ordered_wick_to_non_gaussian_wightman_bridge
    {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    (bulk : BulkScalingSystem reg seq PhysSpace)
    (IsOSReconstructionOf : ReconstructedWightmanData bulk.Test PhysSpace → bulk.LimitLaw → Prop)
    (IsGaussianWightman : ReconstructedWightmanData bulk.Test PhysSpace → Prop)
    (IsCompactTest : bulk.Test → Prop)
    (hcompact_approx :
      ∀ (X : bulk.LimitLaw) (f : bulk.Test),
        ∃ g : ℕ → bulk.Test,
          (∀ n : ℕ, IsCompactTest (g n)) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 1 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 1 (fun _ => f))) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 2 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 2 (fun _ => f))) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 3 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 3 (fun _ => f))) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 4 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 4 (fun _ => f))))
    (hordered_wick :
      ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → IsGaussianWightman W →
        ∀ g : bulk.Test, IsCompactTest g →
          ∃ (r : ℕ) (C T : ℝ), 0 ≤ C ∧ 0 ≤ T ∧
            ∀ δ0 : ℝ, 0 < δ0 →
              ∃ (δ : ℝ) (M : ℕ) (Ω : Type) (_ : MeasurableSpace Ω)
                (μ : MeasureTheory.Measure Ω) (Y : Fin M → Ω → ℝ),
                0 < δ ∧ δ ≤ δ0 ∧ (M : ℝ) * δ ≤ T ∧ μ Set.univ = 1 ∧
                (∀ a : Fin M, MeasureTheory.AEStronglyMeasurable (Y a) μ) ∧
                (∀ a : Fin M, MeasureTheory.Integrable (fun ω => (Y a ω) ^ 4) μ) ∧
                (∀ a : Fin M, (∫ ω, (Y a ω) ^ 4 ∂μ) ≤ C ^ 4 * δ ^ 4) ∧
                (let m1 := bulk.lawMom X 1 (fun _ => g)
                 let S : Ω → ℝ := fun ω => ∑ a : Fin M, Y a ω
                 bulk.lawMom X 1 (fun _ => g) = ∫ ω, (m1 + S ω) ∂μ ∧
                 bulk.lawMom X 2 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 2 ∂μ ∧
                 bulk.lawMom X 3 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 3 ∂μ ∧
                 bulk.lawMom X 4 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 4 ∂μ) ∧
                (∀ α : Fin 4 → Fin M,
                  (∀ u v : Fin 4, u ≠ v → (r : ℤ) < |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)|) →
                  (∫ ω, Y (α 0) ω * Y (α 1) ω * Y (α 2) ω * Y (α 3) ω ∂μ) =
                    (∫ ω, Y (α 0) ω * Y (α 1) ω ∂μ) * (∫ ω, Y (α 2) ω * Y (α 3) ω ∂μ) +
                    (∫ ω, Y (α 0) ω * Y (α 2) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 3) ω ∂μ) +
                    (∫ ω, Y (α 0) ω * Y (α 3) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 2) ω ∂μ))) :
    (∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
      IsOSReconstructionOf W X → IsGaussianWightman W →
      ∀ f : bulk.Test, bulk.fourthCumulantLaw X f = 0) ∧
    (∀ (X : bulk.LimitLaw),
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop
        (nhds (bulk.lawCharFn X f))) →
      ∀ (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → ¬ IsGaussianWightman W) ∧
    (∃ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop
        (nhds (bulk.lawCharFn X f))) ∧
      (∀ (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → ¬ IsGaussianWightman W)) :=
  Proofs.sec5_ordered_wick_to_non_gaussian_wightman_bridge_proof
    bulk IsOSReconstructionOf IsGaussianWightman IsCompactTest hcompact_approx hordered_wick

/-- Section 3.3 (`#99`, standalone finite-Ising):
Chains `#82` (rare-event-free extremal-assignment bound via monotone
`W_e = sign(e) 1_{Ext = e} / P(Ext = e)`), `#83` (far-shell `B₀ ⊆ Int ⊆ E` patch contraction +
Eq. `(3.3)` enlargement under uniform conditional density cap `H`), and `#70` (`k`-step two-shell
induction) directly on a finite ferromagnetic `FiniteIsingModel V` equipped with a chain of
separating shells. Given the terminal bound `hD_term` and the shell bounds `h_shells`, it derives
concrete `M_term * α^n`, floor-iteration, and exponential `exp(-ν d)`
decay of `M.pinOsc W_e (B z)` and `|P(B z = i, Ext = e) / (P(B z = i) P(Ext = e)) - 1|` directly
on `FiniteIsingModel V` (no abstract `ExteriorComparisonSystem`). -/
theorem finite_ising_k_step_far_shell_extremal_decay
    {V ι : Type} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (Ext : Finset V) (e : Bool)
    (B : ι → Finset V) (dist : ι → ℝ)
    (ρ c1 c2 α M_term : ℝ) (s d_shift : ℕ)
    (hρ0 : 0 < ρ) (hρq : ρ < 1 / 4) (hs : 1 ≤ s)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hα0 : 0 < α) (hc12 : c1 * c2 ≤ α)
    (hM_nn : 0 ≤ M_term)
    (hD_term : ∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
      let pUe : ℝ := ∑ ρ ∈ pinConfigs Ext (fun _ => e), M.prob ρ
      let W : SpinConfig V → ℝ :=
        fun σ => spinVal e * (if ∀ u : Ext, σ u.1 = e then 1 else 0) / pUe
      M.pinOsc W (B z) ≤ M_term)
    (h_shells : ∀ z : ι, 2 * (s : ℝ) ≤ dist z →
      ∃ (Int E Outer : Finset V)
        (p₁ : ℕ) (U B_cube : Fin p₁ → Finset V)
        (p₂ : ℕ) (V_pat : Fin p₂ → Finset V) (C_idx : Fin p₂ → ι) (H : ℝ),
        B z ⊆ Int ∧ Int ⊆ E ∧ Ext ⊆ Outer ∧
        (∀ i, U i ⊆ E) ∧ (∀ i, U i ⊆ B_cube i) ∧
        (∀ i j : Fin p₁, i ≠ j → Disjoint (U i) (U j)) ∧
        Disjoint Int (Finset.univ.biUnion U) ∧ Disjoint E Outer ∧
        (∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Finset.univ.biUnion U → M.J x y = 0) ∧
        (∑ i : Fin p₁,
          max (M.pinOsc (fun σ => if ∀ v : B z, σ v.1 = true then
                 (∑ τ ∈ pinConfigs (B z) (fun _ => true), M.prob τ)⁻¹ else 0) (B_cube i))
              (M.pinOsc (fun σ => if ∀ v : B z, σ v.1 = false then
                 -(∑ τ ∈ pinConfigs (B z) (fun _ => false), M.prob τ)⁻¹ else 0) (B_cube i))) ≤
          c1 ∧
        0 ≤ H ∧ H * (p₂ : ℝ) ≤ c2 ∧
        (∀ j, V_pat j ⊆ B (C_idx j)) ∧
        (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
        Disjoint Outer (Finset.univ.biUnion V_pat) ∧
        Disjoint (Finset.univ.biUnion V_pat) E ∧
        (∀ x ∈ Outer, ∀ y : V, y ∉ Outer ∪ Finset.univ.biUnion V_pat → M.J x y = 0) ∧
        (∀ (eE : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat)),
          M.condExpect (Finset.univ.biUnion V_pat) τ
            (fun σ => if ∀ v : E, σ v.1 = eE then
              (∑ ρ ∈ pinConfigs E (fun _ => eE), M.prob ρ)⁻¹ else 0) ≤ H) ∧
        (∀ j : Fin p₂, dist z - (1 + 2 * ρ) * (s : ℝ) ≤ dist (C_idx j))) :
    let pUe : ℝ := ∑ ρ ∈ pinConfigs Ext (fun _ => e), M.prob ρ
    let W : SpinConfig V → ℝ :=
      fun σ => spinVal e * (if ∀ u : Ext, σ u.1 = e then 1 else 0) / pUe
    (∀ (n : ℕ) (z : ι), (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
      2 * (s : ℝ) + (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) ≤ dist z ∨ n = 0 →
      M.pinOsc W (B z) ≤ M_term * α ^ n ∧
      ∀ i : SpinConfig (B z),
        let pB : ℝ := ∑ ρ ∈ pinConfigs (B z) i, M.prob ρ
        |M.jointMarginalProb (B z) Ext i (fun _ => e) / (pB * pUe) - 1| ≤ M_term * α ^ n) ∧
    (∀ (z : ι) (d : ℝ), ((d_shift + 2 * s + 1 : ℕ) : ℝ) ≤ d → d ≤ dist z →
      let n := Nat.floor (((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ)))
      M.pinOsc W (B z) ≤ M_term * α ^ n ∧
      (∀ i : SpinConfig (B z),
        let pB : ℝ := ∑ ρ ∈ pinConfigs (B z) i, M.prob ρ
        |M.jointMarginalProb (B z) Ext i (fun _ => e) / (pB * pUe) - 1| ≤ M_term * α ^ n) ∧
      (∀ ν : ℝ, 0 < ν → α ≤ Real.exp (-ν * (1 + 2 * ρ) * (s : ℝ)) →
        M.pinOsc W (B z) ≤
          (M_term * Real.exp (ν * (1 + (d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ)))) *
            Real.exp (-ν * d) ∧
        ∀ i : SpinConfig (B z),
          let pB : ℝ := ∑ ρ ∈ pinConfigs (B z) i, M.prob ρ
          |M.jointMarginalProb (B z) Ext i (fun _ => e) / (pB * pUe) - 1| ≤
            (M_term * Real.exp (ν * (1 + (d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ)))) *
              Real.exp (-ν * d))) :=
  Proofs.finite_ising_k_step_far_shell_extremal_decay_proof
    M Ext e B dist ρ c1 c2 α M_term s d_shift hρ0 hρq hs hc1 hc2 hα0 hc12 hM_nn hD_term h_shells

/-- Section 4.1 (`#100`, standalone concrete 3D Ising torus):
1. Exact 2D spatial translation `(i₁, i₂) ↦ (i₁ + a₁, i₂ + a₂)` and both axis reflections
 `(i₁, i₂) ↦ (-i₁, i₂)` & `(i₁, i₂) ↦ (i₁, -i₂)` preserve `torusRowPotential` and
 `torusTransferMatrix` at arbitrary field `h`, and (for any concrete spectrum
 `IsConcreteTorusSpectrum`) preserve `ξ` and `π` and commute with `P^n`.
2. At zero external field `h = 0`, global `ℤ₂` spin-flip (`s ↦ !s`) preserves `torusRowPotential`
 and `torusTransferMatrix`, forces `ξ (!s) = ξ s` and `π (!s) = π s`, commutes with `P^n`,
 splits `SpinConfig Λ → ℝ` into `B_π`-orthogonal `P^n`-invariant even and odd subspaces
 (`f = f_even + f_odd`), automatically centers every odd observable (`E_π f = 0`), constructs a
 nonzero translation-invariant odd monotone first-excited eigenfunction `ψ_odd` of `P`,
 and proves that the odd-sector `P^R` decay bound is equivalent to the full finite-volume spectral
 gap `S.HasGapAtLeast γ`. -/
theorem torus_transfer_spatial_symmetry_and_z2_parity_sector
    (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β : ℝ) (hβ : 0 < β) :
    letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    let Λ := TorusRow w1 w2 R
    let shiftCfg : Λ → SpinConfig Λ → SpinConfig Λ := fun a s i => s (i.1 + a.1, i.2 + a.2)
    let refl1Cfg : SpinConfig Λ → SpinConfig Λ := fun s i => s (-i.1, i.2)
    let refl2Cfg : SpinConfig Λ → SpinConfig Λ := fun s i => s (i.1, -i.2)
    let flipCfg : SpinConfig Λ → SpinConfig Λ := fun s i => !(s i)
    (∀ (h : ℝ),
      let V := torusRowPotential w1 w2 R β h
      let T := torusTransferMatrix w1 w2 R β h
      (∀ (a : Λ) (s s' : SpinConfig Λ),
        V (shiftCfg a s) = V s ∧ T (shiftCfg a s) (shiftCfg a s') = T s s') ∧
      (∀ (s s' : SpinConfig Λ),
        V (refl1Cfg s) = V s ∧ T (refl1Cfg s) (refl1Cfg s') = T s s') ∧
      (∀ (s s' : SpinConfig Λ),
        V (refl2Cfg s) = V s ∧ T (refl2Cfg s) (refl2Cfg s') = T s s') ∧
      (∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig Λ → ℝ),
        IsConcreteTorusSpectrum w1 w2 R β h S lam ξ →
        let P := markovKernelOfPerron T lam ξ
        let π := stationaryLawOfPerron ξ
        (∀ a : Λ,
          (∀ s, ξ (shiftCfg a s) = ξ s) ∧
          (∀ s, π (shiftCfg a s) = π s) ∧
          (∀ n s s', (P ^ n) (shiftCfg a s) (shiftCfg a s') = (P ^ n) s s') ∧
          (∀ n f s, Matrix.mulVec (P ^ n) (fun u => f (shiftCfg a u)) s =
            Matrix.mulVec (P ^ n) f (shiftCfg a s))) ∧
        ((∀ s, ξ (refl1Cfg s) = ξ s) ∧
         (∀ s, π (refl1Cfg s) = π s) ∧
         (∀ n s s', (P ^ n) (refl1Cfg s) (refl1Cfg s') = (P ^ n) s s') ∧
         (∀ n f s, Matrix.mulVec (P ^ n) (fun u => f (refl1Cfg u)) s =
           Matrix.mulVec (P ^ n) f (refl1Cfg s))) ∧
        ((∀ s, ξ (refl2Cfg s) = ξ s) ∧
         (∀ s, π (refl2Cfg s) = π s) ∧
         (∀ n s s', (P ^ n) (refl2Cfg s) (refl2Cfg s') = (P ^ n) s s') ∧
         (∀ n f s, Matrix.mulVec (P ^ n) (fun u => f (refl2Cfg u)) s =
           Matrix.mulVec (P ^ n) f (refl2Cfg s))))) ∧
    (let V0 := torusRowPotential w1 w2 R β 0
     let T0 := torusTransferMatrix w1 w2 R β 0
     (∀ s s' : SpinConfig Λ,
       V0 (flipCfg s) = V0 s ∧ T0 (flipCfg s) (flipCfg s') = T0 s s') ∧
     (∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig Λ → ℝ),
       IsConcreteTorusSpectrum w1 w2 R β 0 S lam ξ →
       let P := markovKernelOfPerron T0 lam ξ
       let π := stationaryLawOfPerron ξ
       let B_π : (SpinConfig Λ → ℝ) → (SpinConfig Λ → ℝ) → ℝ := fun f g => ∑ s, π s * f s * g s
       let E_π : (SpinConfig Λ → ℝ) → ℝ := fun f => ∑ s, π s * f s
       (∀ s, ξ (flipCfg s) = ξ s) ∧
       (∀ s, π (flipCfg s) = π s) ∧
       (∀ n s s', (P ^ n) (flipCfg s) (flipCfg s') = (P ^ n) s s') ∧
       (∀ n f s, Matrix.mulVec (P ^ n) (fun u => f (flipCfg u)) s =
         Matrix.mulVec (P ^ n) f (flipCfg s)) ∧
       (∀ f : SpinConfig Λ → ℝ,
         let f_even : SpinConfig Λ → ℝ := fun s => (f s + f (flipCfg s)) / 2
         let f_odd : SpinConfig Λ → ℝ := fun s => (f s - f (flipCfg s)) / 2
         (∀ s, f s = f_even s + f_odd s) ∧
         (∀ s, f_even (flipCfg s) = f_even s) ∧
         (∀ s, f_odd (flipCfg s) = -f_odd s) ∧
         B_π f_even f_odd = 0 ∧
         B_π f f = B_π f_even f_even + B_π f_odd f_odd ∧
         (∀ n s, Matrix.mulVec (P ^ n) f_even (flipCfg s) = Matrix.mulVec (P ^ n) f_even s) ∧
         (∀ n s, Matrix.mulVec (P ^ n) f_odd (flipCfg s) = -Matrix.mulVec (P ^ n) f_odd s) ∧
         (∀ n, B_π f_even (Matrix.mulVec (P ^ n) f_odd) = 0)) ∧
       (∀ f : SpinConfig Λ → ℝ, (∀ s, f (flipCfg s) = -f s) →
         E_π f = 0 ∧
         ∀ γ : ℝ, S.HasGapAtLeast γ → ∀ n : ℕ,
           B_π f (Matrix.mulVec (P ^ (R * n)) f) ≤ Real.exp (-γ * (n : ℝ)) * B_π f f ∧
           B_π (Matrix.mulVec (P ^ (R * n)) f) (Matrix.mulVec (P ^ (R * n)) f) ≤
             Real.exp (-2 * γ * (n : ℝ)) * B_π f f) ∧
       (∃ g : ℝ,
         (∀ i : Fin M, i ≠ ⟨0, hM⟩ → g ≤ S.E i) ∧
         (∃ i : Fin M, i ≠ ⟨0, hM⟩ ∧ S.E i = g) ∧
         ∃ ψ_odd : SpinConfig Λ → ℝ,
           Monotone ψ_odd ∧ ψ_odd ≠ 0 ∧
           (∀ s, ψ_odd (flipCfg s) = -ψ_odd s) ∧
           (∀ a s, ψ_odd (shiftCfg a s) = ψ_odd s) ∧
           ∀ s, Matrix.mulVec P ψ_odd s = Real.exp (-g / (R : ℝ)) * ψ_odd s) ∧
       (∀ γ : ℝ, S.HasGapAtLeast γ ↔
         ∀ f : SpinConfig Λ → ℝ, (∀ s, f (flipCfg s) = -f s) →
           B_π f (Matrix.mulVec (P ^ R) f) ≤ Real.exp (-γ) * B_π f f))) :=
  Proofs.torus_transfer_spatial_symmetry_and_z2_parity_sector_proof w1 w2 R hw1 hw2 hR β hβ

/-- Section 5.4 (`#101`, `P1220–1245, P1320–1363`): Concrete `(1, 2)` Poincaré boost and
spacetime-translation wavefunction integral identities on one-particle `μ_m` and two-particle
`μ_m × μ_m` wavefunctions, bosonic exchange preservation, weighted two-particle spectral measure
`μ₂` (boost-invariant for boost-invariant `w`, exchange-invariant for symmetric `w`) satisfying all seven measure/support properties of
`#78`, strict threshold separation `2 * m < twoParticleInvMass m q` for distinct velocities
`q.1 ≠ q.2`, and non-vacuous construction of invariant two-particle weights `g ∘ twoParticleInvMass m`
(physical operator/Hilbert-space identification is not part of this theorem). -/
theorem sec5_lorentz_poincare_unitary_mass_shell_and_weighted_two_particle :
    ∀ (m c s θ : ℝ), 0 < m → 0 < c → c ^ 2 - s ^ 2 = 1 →
      let rotVec : ℝ → MinkowskiVec → MinkowskiVec := fun α k =>
        ⟨k.e, Real.cos α * k.p1 - Real.sin α * k.p2, Real.sin α * k.p1 + Real.cos α * k.p2⟩
      let boostVec1 : ℝ → MinkowskiVec → MinkowskiVec := fun s' k =>
        ⟨c * k.e + s' * k.p1, c * k.p1 + s' * k.e, k.p2⟩
      let boostVec : ℝ → MinkowskiVec → MinkowskiVec := fun s' k =>
        rotVec θ (boostVec1 s' (rotVec (-θ) k))
      let rot2D : ℝ → ℝ × ℝ → ℝ × ℝ := fun α p =>
        (Real.cos α * p.1 - Real.sin α * p.2, Real.sin α * p.1 + Real.cos α * p.2)
      let boostSpatial1 : ℝ → ℝ × ℝ → ℝ × ℝ := fun s' p =>
        (c * p.1 + s' * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2), p.2)
      let boostSpatial : ℝ → ℝ × ℝ → ℝ × ℝ := fun s' p =>
        rot2D θ (boostSpatial1 s' (rot2D (-θ) p))
      let μ_m : MeasureTheory.Measure (ℝ × ℝ) :=
        MeasureTheory.volume.withDensity (fun p : ℝ × ℝ =>
          ENNReal.ofReal (1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2))))
      let poincarePhase : MinkowskiVec → ℝ × ℝ → ℂ := fun x p =>
        Complex.exp (Complex.I * ((x.dot (MinkowskiVec.onShell m p.1 p.2) : ℝ) : ℂ))
      ((∀ p : ℝ × ℝ,
          boostSpatial (-s) (boostSpatial s p) = p ∧
          boostSpatial s (boostSpatial (-s) p) = p) ∧
        MeasureTheory.MeasurePreserving (boostSpatial s) μ_m μ_m ∧
        (∀ ψ₁ ψ₂ : ℝ × ℝ → ℂ,
          (∫ p, star (ψ₁ (boostSpatial (-s) p)) * ψ₂ (boostSpatial (-s) p) ∂μ_m) =
            ∫ p, star (ψ₁ p) * ψ₂ p ∂μ_m) ∧
        (∀ ψ : ℝ × ℝ → ℂ,
          (∫⁻ p, ‖ψ (boostSpatial (-s) p)‖ₑ ^ 2 ∂μ_m) = ∫⁻ p, ‖ψ p‖ₑ ^ 2 ∂μ_m) ∧
        (∀ (x : MinkowskiVec) (p : ℝ × ℝ),
          poincarePhase x (boostSpatial (-s) p) = poincarePhase (boostVec s x) p ∧
          ‖poincarePhase x p‖ = 1) ∧
        (∀ (x : MinkowskiVec) (ψ₁ ψ₂ : ℝ × ℝ → ℂ),
          (∫ p, star (poincarePhase x p * ψ₁ p) * (poincarePhase x p * ψ₂ p) ∂μ_m) =
            ∫ p, star (ψ₁ p) * ψ₂ p ∂μ_m)) ∧
      (MeasureTheory.MeasurePreserving
          (Prod.map (boostSpatial s) (boostSpatial s)) (μ_m.prod μ_m) (μ_m.prod μ_m) ∧
        MeasureTheory.MeasurePreserving Prod.swap (μ_m.prod μ_m) (μ_m.prod μ_m) ∧
        (∀ q : (ℝ × ℝ) × (ℝ × ℝ), q.1 ≠ q.2 ↔ boostSpatial s q.1 ≠ boostSpatial s q.2) ∧
        (∀ ψ₁ ψ₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℂ,
          (∫ q, star (ψ₁ (boostSpatial (-s) q.1, boostSpatial (-s) q.2)) *
              ψ₂ (boostSpatial (-s) q.1, boostSpatial (-s) q.2) ∂(μ_m.prod μ_m)) =
            ∫ q, star (ψ₁ q) * ψ₂ q ∂(μ_m.prod μ_m)) ∧
        (∀ (x : MinkowskiVec) (q : (ℝ × ℝ) × (ℝ × ℝ)),
          poincarePhase x (boostSpatial (-s) q.1) * poincarePhase x (boostSpatial (-s) q.2) =
            poincarePhase (boostVec s x) q.1 * poincarePhase (boostVec s x) q.2) ∧
        (∀ ψ : (ℝ × ℝ) × (ℝ × ℝ) → ℂ,
          (∀ q : (ℝ × ℝ) × (ℝ × ℝ), ψ (q.2, q.1) = ψ q) →
          ∀ q : (ℝ × ℝ) × (ℝ × ℝ), ψ (boostSpatial (-s) q.2, boostSpatial (-s) q.1) =
            ψ (boostSpatial (-s) q.1, boostSpatial (-s) q.2))) ∧
      (∀ w : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ,
        Continuous w → (∀ q, 0 ≤ w q) → (∀ q, q.1 ≠ q.2 → 0 < w q) →
        (∀ q, w (boostSpatial s q.1, boostSpatial s q.2) = w q) →
        let μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
          MeasureTheory.volume.withDensity (fun q => ENNReal.ofReal
            (w q / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
              Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))))
        let ν : MeasureTheory.Measure ℝ := MeasureTheory.Measure.map (twoParticleInvMass m) μ₂
        μ₂ = (μ_m.prod μ_m).withDensity (fun q => ENNReal.ofReal (w q)) ∧
        MeasureTheory.Measure.map (Prod.map (boostSpatial s) (boostSpatial s)) μ₂ = μ₂ ∧
        ((∀ q, w (q.2, q.1) = w q) → MeasureTheory.Measure.map Prod.swap μ₂ = μ₂) ∧
        MeasureTheory.Measure.AbsolutelyContinuous μ₂ MeasureTheory.volume ∧
        (∀ V : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsOpen V → (∃ q ∈ V, q.1 ≠ q.2) → 0 < μ₂ V) ∧
        MeasureTheory.Measure.AbsolutelyContinuous ν MeasureTheory.volume ∧
        (∀ M : ℝ, ν {M} = 0) ∧
        ν (Set.Iio (2 * m)) = 0 ∧
        (∀ M : ℝ, 2 * m ≤ M → ∀ ε : ℝ, 0 < ε → 0 < ν (Set.Ioo (M - ε) (M + ε))) ∧
        measureSupport ν = Set.Ici (2 * m)) ∧
      ((∀ q : (ℝ × ℝ) × (ℝ × ℝ),
          twoParticleInvMass m (q.2, q.1) = twoParticleInvMass m q ∧
          (q.1 ≠ q.2 → 2 * m < twoParticleInvMass m q)) ∧
        (∀ g : ℝ → ℝ, Continuous g → (∀ M, 0 ≤ g M) → (∀ M, 2 * m < M → 0 < g M) →
          let w := fun q : (ℝ × ℝ) × (ℝ × ℝ) => g (twoParticleInvMass m q)
          Continuous w ∧ (∀ q, 0 ≤ w q) ∧ (∀ q, q.1 ≠ q.2 → 0 < w q) ∧
          (∀ q, w (boostSpatial s q.1, boostSpatial s q.2) = w q) ∧
          (∀ q, w (q.2, q.1) = w q))) :=
  Proofs.sec5_lorentz_poincare_unitary_mass_shell_and_weighted_two_particle_proof

/-- Section 2.3 & 5.1 (`#102`, `P306–318`): Concrete OS Hille–Yosida Hamiltonian generator
formula and spectral-gap lower bound on the real dense resolvent range `range(R_λ)` for any
strongly continuous self-adjoint contraction semigroup `S` on a complete real Hilbert space `H` (commutation `S t (R_λ u) = R_λ (S t u)`,
strong approximation `λ • R_λ u → u` as `λ → ∞`, injectivity and dense range of `R_λ`, exact
strong right-derivative `h⁻¹ • (S h (R_λ u) - R_λ u) → λ • R_λ u - u`, representation independence
and symmetry of the generator `A(R_λ u) = u - λ • R_λ u`, nonnegativity and spectral-gap
quadratic-form lower bound `r ‖R_λ u‖² ≤ ⟪R_λ u, u - λ • R_λ u⟫` whenever
`‖S t (R_λ u)‖ ≤ e^{-r t} ‖R_λ u‖`, and closed `S`-invariant subspace invariance of `R_λ`),
chained directly with `#87` (given per-vector diagonal upper bounds and dense weak right-continuity
data) to produce `H_OS`, `ι`, `S`, and `R_λ` preserving `closure (ι '' D)`
and proving `r ‖R_λ u‖² ≤ ⟪R_λ u, u - λ • R_λ u⟫` on `closure (ι '' D)` for any `T`-invariant
`ℝ`-submodule `D ≤ A` with `e^{-r t}` diagonal decay (physical Hamiltonian identification is
not part of this theorem). -/
theorem sec2_os_hille_yosida_generator_and_hamiltonian_gap :
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
       (S : ℝ → (H →L[ℝ] H)),
       (∀ u : H, S 0 u = u) →
       (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ u : H, S (s + t) u = S s (S t u)) →
       (∀ t : ℝ, 0 ≤ t → ∀ u v : H, @inner ℝ H _ (S t u) v = @inner ℝ H _ u (S t v)) →
       (∀ t : ℝ, 0 ≤ t → ∀ u : H, ‖S t u‖ ≤ ‖u‖) →
       (∀ u : H, ContinuousOn (fun t : ℝ => S t u) (Set.Ici 0)) →
       let R : ℝ → H → H := fun lam u => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t u
       (∀ (lam t : ℝ), 0 < lam → 0 ≤ t → ∀ u : H, S t (R lam u) = R lam (S t u)) ∧
       (∀ u : H, Filter.Tendsto (fun lam : ℝ => lam • R lam u) Filter.atTop (nhds u)) ∧
       (∀ lam : ℝ, 0 < lam → Function.Injective (R lam) ∧ DenseRange (R lam)) ∧
       (∀ (lam : ℝ), 0 < lam → ∀ u : H,
         Filter.Tendsto (fun h : ℝ => h⁻¹ • (S h (R lam u) - R lam u))
           (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam • R lam u - u))) ∧
       (∀ (lam μ : ℝ), 0 < lam → 0 < μ → ∀ u₁ u₂ : H,
         R lam u₁ = R μ u₂ → u₁ - lam • R lam u₁ = u₂ - μ • R μ u₂) ∧
       (∀ (lam : ℝ), 0 < lam → ∀ u₁ u₂ : H,
         @inner ℝ H _ (R lam u₁) (u₂ - lam • R lam u₂) =
           @inner ℝ H _ (u₁ - lam • R lam u₁) (R lam u₂)) ∧
       (∀ (lam r : ℝ), 0 < lam → 0 ≤ r → ∀ u : H,
         (∀ t : ℝ, 0 ≤ t → ‖S t (R lam u)‖ ≤ Real.exp (-r * t) * ‖R lam u‖) →
         r * ‖R lam u‖ ^ 2 ≤ @inner ℝ H _ (R lam u) (u - lam • R lam u)) ∧
       (∀ (K : Submodule ℝ H), IsClosed (K : Set H) →
         (∀ t : ℝ, 0 ≤ t → ∀ w ∈ K, S t w ∈ K) →
         ∀ (lam : ℝ), 0 < lam → ∀ u ∈ K, R lam u ∈ K)) ∧
    (∀ {A : Type} [AddCommGroup A] [Module ℝ A]
       (B : A → A → ℝ),
       (∀ x : A, 0 ≤ B x x) →
       (∀ x y : A, B x y = B y x) →
       (∀ x y z : A, B (x + y) z = B x z + B y z) →
       (∀ (c : ℝ) (x y : A), B (c • x) y = c * B x y) →
       ∀ (T : ℝ → A → A),
       (∀ x : A, T 0 x = x) →
       (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x : A, T (s + t) x = T s (T t x)) →
       (∀ t : ℝ, 0 ≤ t → ∀ x y : A, B (T t x) y = B x (T t y)) →
       (∀ x : A, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → B x (T t x) ≤ M) →
       ∀ (D₀ : Set A),
       (∀ y ∈ D₀, Filter.Tendsto (fun t : ℝ => B y (T t y))
         (nhdsWithin 0 (Set.Ici 0)) (nhds (B y y))) →
       (∀ x : A, ∀ ε : ℝ, 0 < ε → ∃ y ∈ D₀, B (x - y) (x - y) < ε) →
       ∃ (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
         (_ : CompleteSpace H_OS) (ι : A →ₗ[ℝ] H_OS) (S : ℝ → (H_OS →L[ℝ] H_OS)),
         DenseRange ι ∧
         (∀ x y : A, @inner ℝ H_OS _ (ι x) (ι y) = B x y) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ x : A, S t (ι x) = ι (T t x)) ∧
         (∀ u : H_OS, ContinuousOn (fun t : ℝ => S t u) (Set.Ici 0)) ∧
         let R : ℝ → H_OS → H_OS :=
           fun lam u => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t u
         (∀ lam : ℝ, 0 < lam → Function.Injective (R lam) ∧ DenseRange (R lam)) ∧
         (∀ (lam : ℝ), 0 < lam → ∀ u : H_OS,
           Filter.Tendsto (fun h : ℝ => h⁻¹ • (S h (R lam u) - R lam u))
             (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam • R lam u - u)) ∧
           0 ≤ @inner ℝ H_OS _ (R lam u) (u - lam • R lam u)) ∧
         (∀ (D : Submodule ℝ A) (r : ℝ), 0 ≤ r →
           (∀ t : ℝ, 0 ≤ t → ∀ x ∈ D, T t x ∈ D) →
           (∀ y ∈ D, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → B y (T t y) ≤ C * Real.exp (-r * t)) →
           ∀ (lam : ℝ), 0 < lam → ∀ u ∈ closure (ι '' (D : Set A)),
             R lam u ∈ closure (ι '' (D : Set A)) ∧
             r * ‖R lam u‖ ^ 2 ≤ @inner ℝ H_OS _ (R lam u) (u - lam • R lam u))) :=
  Proofs.sec2_os_hille_yosida_generator_and_hamiltonian_gap_proof

/-- Sections 1–5 conditional bridge (`#103`, `PROVED GIVEN BulkScalingSystem`
and `ExteriorComparisonSystem` family plus local unpinned midpoint & small-cube DLR, centered-grid
observable/bulk error, compact-test and separated-slab ordered Wick, spectral, scattering, and KL
premises):
derives all conclusions of `#93` after additionally replacing BOTH `cylinder_sampling_approx` (via
`#92` from `L`-step bounded complex cylinder observables on the centered `n d²`-index subset of
`[-w/8, w/8]²`) and `gaussian_transfer` (via `#98` from compact-test approximation and
separated-slab ordered Wick approximations on probability spaces), discharging **12** interface
record fields simultaneously (`markov_ratio_at_lw`, `cylinder_patch_revelation_bayes`,
`schwinger_holder_bound`, `schwinger_perm_symm`, `spinMeasure_atom_ne_top`, `cook_norm_neg`,
`cook_norm_pos`, `twoParticleMom_ac`, `twoParticleMom_pos_open`, `m_is_lower_edge`,
`cylinder_sampling_approx`, `gaussian_transfer`) along with `0 < m` and both gap equalities, and
proving all 5 parts of Theorem 1.1(a)–(e) (including two-particle pushforward AC), Theorem 4.1,
and `#77` exact residue & logarithmic mass-gap recovery.
Remaining physical realizations and explicit inputs remain hypotheses of this theorem. -/
theorem sec2_to_sec5_unified_main_theorem_v3_full_discharge
    {reg : Regime} {seq : RegimeSequence reg}
    {DenseSub FockSpace PhysSpace Poincare ι : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (bulk : BulkScalingSystem reg seq PhysSpace)
    (smulTest : ℝ → bulk.Test → bulk.Test)
    (schwartzSemi : bulk.Test → ℝ) (C_semi C_mean : ℝ)
    (hC_semi : 0 < C_semi) (hC_mean : 0 ≤ C_mean)
    (hsemi_nn : ∀ f, 0 ≤ schwartzSemi f)
    (hproxy_nn : ∀ f, 0 ≤ bulk.proxyKernelInt f)
    (hproxy_homog : ∀ (t : ℝ) (f : bulk.Test),
      bulk.proxyKernelInt (smulTest t f) = t ^ 2 * bulk.proxyKernelInt f)
    (hproxy_le : ∀ f, bulk.proxyKernelInt f ≤ C_semi ^ 2 * (schwartzSemi f) ^ 2)
    (hprob_real : ∀ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (_ : MeasureTheory.IsProbabilityMeasure μ) (field : bulk.Test → Ω → ℝ),
        (∀ f, |bulk.meanLaw X f| ≤ C_mean * schwartzSemi f) ∧
        (∀ f, MeasureTheory.AEStronglyMeasurable (fun ω => field f ω - bulk.meanLaw X f) μ) ∧
        (∀ (f : bulk.Test) (t : ℝ),
          MeasureTheory.Integrable (fun ω => Real.exp (t * (field f ω - bulk.meanLaw X f))) μ ∧
          (∫ ω, Real.exp (t * (field f ω - bulk.meanLaw X f)) ∂μ) ≤
            Real.exp (bulk.logLaplace_lim (smulTest t f))) ∧
        (∀ (j : ℕ) (fs : Fin j → bulk.Test),
          bulk.lawMom X j fs = ∫ ω, (∏ i : Fin j, field (fs i) ω) ∂μ))
    (IsOSReconstructionOf : ReconstructedWightmanData bulk.Test PhysSpace → bulk.LimitLaw → Prop)
    (IsGaussianWightman : ReconstructedWightmanData bulk.Test PhysSpace → Prop)
    (os_reconstruction : ∀ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
      (∃ C1 : ℝ, 0 < C1 ∧ ∀ (j : ℕ) (fs : Fin j → bulk.Test),
        |bulk.lawMom X j fs| ≤
          C1 ^ j * Real.sqrt (Nat.factorial j : ℝ) * ∏ i : Fin j, schwartzSemi (fs i)) →
      (∀ (j : ℕ) (σ : Equiv.Perm (Fin j)) (fs : Fin j → bulk.Test),
        bulk.lawMom X j (fs ∘ σ) = bulk.lawMom X j fs) →
      (∀ (g : bulk.Eucl) (j : ℕ) (fs : Fin j → bulk.Test),
        bulk.lawMom X j (fun i => bulk.act g (fs i)) = bulk.lawMom X j fs) →
      (∀ v : PhysSpace, bulk.isPosTime v → 0 ≤ bulk.pair 0 v v) →
      (∀ v : PhysSpace, bulk.centered v →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → bulk.pair t v v ≤ C * Real.exp (-bulk.decayRate * t)) →
      ∃ W : ReconstructedWightmanData bulk.Test PhysSpace, IsOSReconstructionOf W X)
    (IsCompactTest : bulk.Test → Prop)
    (hcompact_approx :
      ∀ (X : bulk.LimitLaw) (f : bulk.Test),
        ∃ g : ℕ → bulk.Test,
          (∀ n : ℕ, IsCompactTest (g n)) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 1 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 1 (fun _ => f))) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 2 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 2 (fun _ => f))) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 3 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 3 (fun _ => f))) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 4 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 4 (fun _ => f))))
    (hordered_wick :
      ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → IsGaussianWightman W →
        ∀ g : bulk.Test, IsCompactTest g →
          ∃ (r : ℕ) (C T : ℝ), 0 ≤ C ∧ 0 ≤ T ∧
            ∀ δ0 : ℝ, 0 < δ0 →
              ∃ (δ : ℝ) (M : ℕ) (Ω : Type) (_ : MeasurableSpace Ω)
                (μ : MeasureTheory.Measure Ω) (Y : Fin M → Ω → ℝ),
                0 < δ ∧ δ ≤ δ0 ∧ (M : ℝ) * δ ≤ T ∧ μ Set.univ = 1 ∧
                (∀ a : Fin M, MeasureTheory.AEStronglyMeasurable (Y a) μ) ∧
                (∀ a : Fin M, MeasureTheory.Integrable (fun ω => (Y a ω) ^ 4) μ) ∧
                (∀ a : Fin M, (∫ ω, (Y a ω) ^ 4 ∂μ) ≤ C ^ 4 * δ ^ 4) ∧
                (let m1 := bulk.lawMom X 1 (fun _ => g)
                 let S : Ω → ℝ := fun ω => ∑ a : Fin M, Y a ω
                 bulk.lawMom X 1 (fun _ => g) = ∫ ω, (m1 + S ω) ∂μ ∧
                 bulk.lawMom X 2 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 2 ∂μ ∧
                 bulk.lawMom X 3 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 3 ∂μ ∧
                 bulk.lawMom X 4 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 4 ∂μ) ∧
                (∀ α : Fin 4 → Fin M,
                  (∀ u v : Fin 4, u ≠ v → (r : ℤ) < |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)|) →
                  (∫ ω, Y (α 0) ω * Y (α 1) ω * Y (α 2) ω * Y (α 3) ω ∂μ) =
                    (∫ ω, Y (α 0) ω * Y (α 1) ω ∂μ) * (∫ ω, Y (α 2) ω * Y (α 3) ω ∂μ) +
                    (∫ ω, Y (α 0) ω * Y (α 2) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 3) ω ∂μ) +
                    (∫ ω, Y (α 0) ω * Y (α 3) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 2) ω ∂μ)))
    (E : ∀ ν : ℝ, 0 < ν → ν < bulk.spectralLowerEdge bulk.centered → ExteriorComparisonSystem reg seq)
    (hE_ν : ∀ ν (h1 : 0 < ν) (h2 : ν < bulk.spectralLowerEdge bulk.centered), (E ν h1 h2).ν = ν)
    (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
        (torusConfig_card_pos seq k w1 w2 hw1 hw2))
    (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
    (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ)
    (isConcrete : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
        (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2))
    (hlocal_dlr : ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < bulk.spectralLowerEdge bulk.centered),
      ∃ C_pat : ℝ, ∃ k_pat w_pat : ℕ, 0 < C_pat ∧
        ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → w_pat ≤ w →
          letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
          let l : ℕ := w / 4
          let d : ℝ := (l : ℝ) - 1
          ∃ (p : ℕ) (g_p : Fin p → (E ν hν0 hνm).Geom k d)
            (A_p : Fin p → Bool → Set ((E ν hν0 hνm).Ω k))
            (BIdx : Fin p → Type) (_ : ∀ j, Fintype (BIdx j)) (_ : ∀ j, Nonempty (BIdx j))
            (D_p : ∀ j, BIdx j → Set ((E ν hν0 hνm).Ω k)) (t0 : ℕ),
            (p : ℝ) ≤ C_pat * (w : ℝ) ^ 2 ∧
            (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
            (∀ j b, @MeasurableSet ((E ν hν0 hνm).Ω k)
                (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j))) (D_p j b) ∧
                0 < ((E ν hν0 hνm).prob k (D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b)).toReal) ∧
            ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t →
              letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
              let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k)
                (seq.β k) (seq.h k) (seq.β_pos k).le
              ∃ (U Int Bd : Fin p → Finset (TorusBox w w t (seq.R k))),
                (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
                Finset.univ.biUnion U = torusBoxRow0 w w t (seq.R k) ∧
                ∀ j : Fin p,
                  U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
                  Disjoint (Int j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  Disjoint (Bd j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  (∀ x ∈ Int j, ∀ y : TorusBox w w t (seq.R k), y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
                  ∀ (e : Bool) (b : SpinConfig (Bd j)),
                    ∃ idx : BIdx j,
                      Mbox.condExpect (Bd j) b
                        (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) =
                      ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j idx)).toReal /
                        ((E ν hν0 hνm).prob k (D_p j idx)).toReal)
    (M_bd : ℝ) (hMbd : 1 ≤ M_bd) (k_loc w_loc : ℕ)
    (h_local_mid_small :
      ∀ (h1 : 0 < bulk.spectralLowerEdge bulk.centered / 2)
        (h2 : bulk.spectralLowerEdge bulk.centered / 2 < bulk.spectralLowerEdge bulk.centered),
        let E_half := E (bulk.spectralLowerEdge bulk.centered / 2) h1 h2
        ∀ (K w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          1 ≤ K → w_loc ≤ w → k_loc ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          16 ≤ lw →
          let d : ℝ := (lw : ℝ) / 8
          ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → 2 * lw ≤ t →
            letI : NeZero (w1 * seq.R k) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
            letI : NeZero (w2 * seq.R k) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
            letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
            let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            let A := torusBoxRow0 w1 w2 t (seq.R k)
            let L := torusBoxMidLayers w1 w2 t (seq.R k) (seq.R k * lw)
            let B := torusBoxRowAt w1 w2 t (seq.R k) (seq.R k * lw)
            ∃ (p q : ℕ) (_ : 1 ≤ p) (A_pat : Fin p → Finset (TorusBox w1 w2 t (seq.R k)))
              (L_pat : Fin q → Finset (TorusBox w1 w2 t (seq.R k))),
              (p : ℝ) ≤ 4 * (w : ℝ) ^ 2 ∧ (q : ℝ) ≤ 8 * (w : ℝ) ^ 2 ∧
              (∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) ∧
              (∃ hA_union : Finset.univ.biUnion A_pat = A,
                (∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
                Finset.univ.biUnion L_pat = L ∧
                (∀ b : Fin q,
                  ∃ (Int_L S_L : Finset (TorusBox w1 w2 t (seq.R k)))
                    (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
                    (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
                    (D_L : BIdx → Set (E_half.Ω k)),
                    L_pat b ⊆ Int_L ∧ Disjoint Int_L S_L ∧
                    Disjoint Int_L A ∧ Disjoint S_L A ∧
                    Disjoint Int_L B ∧ Disjoint S_L B ∧
                    (∀ x ∈ Int_L, ∀ y : TorusBox w1 w2 t (seq.R k),
                      y ∉ Int_L ∪ S_L → Mbox.J x y = 0) ∧
                    (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                      0 < (E_half.prob k (A_L u)).toReal) ∧
                    (∀ idx : BIdx,
                      @MeasurableSet (E_half.Ω k)
                        (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                      0 < (E_half.prob k (D_L idx)).toReal) ∧
                    (∀ (u : Bool) (b_cfg : SpinConfig S_L),
                      ∃ idx : BIdx,
                        Mbox.condExpect S_L b_cfg
                          (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0) =
                        (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                          (E_half.prob k (D_L idx)).toReal)) ∧
                (∀ (i : SpinConfig A) (a : Fin p),
                  let C_a := prefixSubset A_pat a.1
                  let τ_a := restrictToPrefix A_pat hA_union i a.1
                  let M_a := pinnedPrefixModel Mbox C_a τ_a
                  let D_a := A_pat a
                  let τD := restrictToPatch A_pat hA_union i a
                  ∃ (Int_s S_s : Finset (TorusBox w1 w2 t (seq.R k))) (m_s : ℝ),
                    0 < m_s ∧ D_a ⊆ Int_s ∧ Disjoint Int_s S_s ∧
                    Disjoint Int_s L ∧ Disjoint S_s L ∧
                    (∀ x ∈ Int_s, ∀ y : TorusBox w1 w2 t (seq.R k),
                      y ∉ Int_s ∪ S_s → M_a.J x y = 0) ∧
                    (∀ b_cfg : SpinConfig S_s,
                      m_s ≤ M_a.condExpect S_s b_cfg
                        (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ∧
                      M_a.condExpect S_s b_cfg
                        (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ≤ M_bd * m_s))))
    (massSpec : Set ℝ) (multiplicity : ℝ → ℕ∞)
    (massSpec_ge_m : ∀ lam ∈ massSpec, bulk.spectralLowerEdge bulk.centered ≤ lam)
    (multiplicity_pos : ∀ lam ∈ massSpec, 0 < multiplicity lam)
    (fiber : ∀ (b : ℝ), bulk.spectralLowerEdge bulk.centered ≤ b →
      b < 2 * bulk.spectralLowerEdge bulk.centered → SpectralFiberSystem)
    (fiber_m : ∀ b h1 h2, (fiber b h1 h2).m = bulk.spectralLowerEdge bulk.centered)
    (fiber_b : ∀ b h1 h2, (fiber b h1 h2).b = b)
    (fiber_spec : ∀ b h1 h2, (fiber b h1 h2).massSpec = massSpec)
    (fiber_mult : ∀ b h1 h2, (fiber b h1 h2).multiplicity = multiplicity)
    (h_cyl_sampling :
      ∀ (b : ℝ) (h1 : bulk.spectralLowerEdge bulk.centered ≤ b)
        (h2 : b < 2 * bulk.spectralLowerEdge bulk.centered),
        ∀ (y0 y a t ε : ℝ), b < y0 → y0 < y → y < 2 * bulk.spectralLowerEdge bulk.centered → 0 < a →
          b ^ 2 + 2 * a ^ 2 < y0 ^ 2 → 0 < t → 0 < ε →
          ∀ (n : ℕ), 1 ≤ n →
          ∀ (e : Fin n → (fiber b h1 h2).Fiber),
            (∀ lam p1 p2 : ℝ, bulk.spectralLowerEdge bulk.centered ≤ lam → lam ≤ b →
              |p1| ≤ a → |p2| ≤ a → Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0) →
            (∀ i j : Fin n, ∀ k1 k2 l1 l2 : ℤ,
              ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
                (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
                  star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
                    spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) *
                (fiber b h1 h2).innerK (e i) (e j) =
              if (i = j ∧ k1 = l1 ∧ k2 = l2) then 1 else 0) →
            ∃ (C_cmp B_obs c_cmp : ℝ) (w_s : ℕ),
              0 ≤ C_cmp ∧ 0 ≤ B_obs ∧ 0 < c_cmp ∧
              ∀ (j : ℕ), w_s ≤ 2 ^ j →
                let w := 2 ^ j
                have hw : 1 ≤ w := Nat.one_le_two_pow
                let d := Nat.floor (a * (w : ℝ) / (4 * Real.pi))
                (∀ i : Fin d,
                  let k : ℤ := (i : ℤ) - ((d / 2 : ℕ) : ℤ)
                  |(k : ℝ)| ≤ (d : ℝ) / 2 ∧ |(k : ℝ) * (Real.pi / a)| ≤ (w : ℝ) / 8) →
                ∃ (v_grid aVec_grid : (Fin n × Fin d × Fin d) → PhysSpace)
                  (T_H : PhysSpace →L[ℂ] PhysSpace),
                  (∀ p q, @inner ℂ PhysSpace _ (v_grid p) (v_grid q) = if p = q then 1 else 0) ∧
                  (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) ∧
                  (∀ p, Real.exp (-t * y0) ≤ (@inner ℂ PhysSpace _ (v_grid p) (T_H (v_grid p))).re) ∧
                  (∀ p, ‖aVec_grid p - v_grid p‖ ≤ ε) ∧
                  ∃ k_s : ℕ, ∀ k : ℕ, k_s ≤ k →
                    letI := prod_neZero_of_pos seq k w hw
                    let P := markovKernelOfPerron
                      (torusTransferMatrix w w (seq.R k) (seq.β k) (seq.h k))
                      (perron k w w hw hw) (perronVec k w w hw hw)
                    let π := stationaryLawOfPerron (perronVec k w w hw hw)
                    let h_t := Nat.floor ((seq.R k : ℝ) * t)
                    ∃ (L : ℕ)
                      (F : (Fin n × Fin d × Fin d) →
                        (Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k))) → ℂ)
                      (z_bulk_0 z_bulk_t : (Fin n × Fin d × Fin d) → (Fin n × Fin d × Fin d) → ℂ),
                      (∀ p path, ‖F p path‖ ≤ B_obs) ∧
                      ∀ p q : Fin n × Fin d × Fin d,
                        let E_cyl : ℕ → ℂ := fun h =>
                          ∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
                          ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
                            ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
                              (P ^ h) (pathL (Fin.last L)) (pathR 0) *
                              (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
                            star (F p (fun m => pathL m.rev)) * F q pathR
                        |(E_cyl 0).re - (z_bulk_0 p q).re| ≤
                          C_cmp * B_obs ^ 2 * Real.exp (-c_cmp * (w : ℝ)) ∧
                        |(E_cyl 0).im - (z_bulk_0 p q).im| ≤
                          C_cmp * B_obs ^ 2 * Real.exp (-c_cmp * (w : ℝ)) ∧
                        ‖z_bulk_0 p q - @inner ℂ PhysSpace _ (aVec_grid p) (aVec_grid q)‖ ≤
                          Real.exp (-c_cmp * (w : ℝ)) ∧
                        |(E_cyl h_t).re - (z_bulk_t p q).re| ≤
                          C_cmp * B_obs ^ 2 * Real.exp (-c_cmp * (w : ℝ)) ∧
                        |(E_cyl h_t).im - (z_bulk_t p q).im| ≤
                          C_cmp * B_obs ^ 2 * Real.exp (-c_cmp * (w : ℝ)) ∧
                        ‖z_bulk_t p q - @inner ℂ PhysSpace _ (aVec_grid p) (T_H (aVec_grid q))‖ ≤
                          Real.exp (-c_cmp * (w : ℝ)))
    (spinCov : ℝ → ℝ) (spinMeasure : MeasureTheory.Measure ℝ)
    (spinCov_eq_kl : ∀ r : ℝ, 0 < r →
      spinCov r = kallenLehmannCov spinMeasure (bulk.spectralLowerEdge bulk.centered) r)
    (spinMeasure_supported : ∀ U : Set ℝ, MeasurableSet U → Disjoint U massSpec →
      spinMeasure U = 0)
    (spinMeasure_integrable_one :
      MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici (bulk.spectralLowerEdge bulk.centered))
        spinMeasure)
    (linSpecMeasure : PhysSpace → MeasureTheory.Measure (ℝ × ℝ))
    (linSpecMeasure_finite : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      MeasureTheory.IsFiniteMeasure (linSpecMeasure w))
    (linSpecMeasure_pair_eq : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      ∀ t : ℝ, 0 ≤ t → bulk.pair t w w = ∫ p : ℝ × ℝ, Real.exp (-t * p.1) ∂(linSpecMeasure w))
    (linSpecMeasure_energy_ge_mass : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      ∀ᵐ p : ℝ × ℝ ∂(linSpecMeasure w), p.2 ≤ p.1)
    (linSpecMeasure_mass_ac : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map Prod.snd (linSpecMeasure w)) spinMeasure)
    (embed : DenseSub →ₗ[ℂ] FockSpace) (embed_dense : DenseRange embed)
    (embed_norm : ∀ ψ : DenseSub, ‖embed ψ‖ = ‖ψ‖)
    (VacOneSpace : Set FockSpace) (vacOne_nonempty : ∃ x ∈ VacOneSpace, x ≠ 0)
    (natFull : FockSpace →L[ℂ] PhysSpace)
    (poincare_nonempty : Nonempty Poincare)
    (U_dense : Poincare → DenseSub → DenseSub)
    (U_fock_act : Poincare → (FockSpace →L[ℂ] FockSpace))
    (U_phys_act : Poincare → (PhysSpace →L[ℂ] PhysSpace))
    (embed_U : ∀ g ψ, embed (U_dense g ψ) = U_fock_act g (embed ψ))
    (cook : ℝ → (DenseSub →ₗ[ℂ] PhysSpace))
    (cookDeriv : ℝ → DenseSub → PhysSpace)
    (cook_hasDerivAt : ∀ (ψ : DenseSub) (t : ℝ),
      HasDerivAt (fun s : ℝ => cook s ψ) (cookDeriv t ψ) t)
    (cook_deriv_bound : ∀ ψ : DenseSub, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ‖cookDeriv t ψ‖ ≤ C / (1 + t ^ 2))
    (gen : ι → DenseSub)
    (hgen_span : ∀ ψ : DenseSub, ∃ (k : ℕ) (c : Fin k → ℂ) (idx : Fin k → ι),
      ψ = ∑ a : Fin k, c a • gen (idx a))
    (hgen_gram : ∀ i j : ι,
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atBot
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))) ∧
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atTop
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))))
    (IsVacOrOneDense : DenseSub → Prop)
    (cook_nat_vac_one : ∀ t : ℝ, ∀ ψ : DenseSub, IsVacOrOneDense ψ → cook t ψ = natFull (embed ψ))
    (vacOne_in_closure : VacOneSpace ⊆ closure (embed '' {ψ : DenseSub | IsVacOrOneDense ψ}))
    (boostInterp : Poincare → ℝ → ℝ → DenseSub → PhysSpace)
    (boostInterpDeriv : Poincare → ℝ → ℝ → DenseSub → PhysSpace)
    (boostInterp_zero : ∀ g t ψ, boostInterp g t 0 ψ = U_phys_act g (cook t ψ))
    (boostInterp_one : ∀ g t ψ, boostInterp g t 1 ψ = cook t (U_dense g ψ))
    (boostInterp_hasDerivAt : ∀ g t ψ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => boostInterp g t u ψ) (boostInterpDeriv g t s ψ) s)
    (boostInterp_deriv_bound : ∀ g ψ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖boostInterpDeriv g t s ψ‖ ≤ C / (1 + t ^ 2))
    (w_scat : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
    (hw_cont : Continuous w_scat) (hw_nn : ∀ q, 0 ≤ w_scat q)
    (hw_pos : ∀ q, q.1 ≠ q.2 → 0 < w_scat q) :
    let m : ℝ := bulk.spectralLowerEdge bulk.centered
    let μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
      MeasureTheory.volume.withDensity (fun q => ENNReal.ofReal
        (w_scat q / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
          Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))))
    (∀ h : ℝ, 0 < h → ∃ lam ∈ massSpec, lam < m + h) ∧
    ((∃ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        (∀ f : bulk.Test,
          Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) ∧
        IsOSReconstructionOf W X ∧ ¬ IsGaussianWightman W) ∧
      (∀ v : PhysSpace,
        (∀ t : ℝ, 0 ≤ t → bulk.pair t v v = bulk.pair 0 v v) →
        bulk.pair 0 (bulk.centeredPart v) (bulk.centeredPart v) = 0) ∧
      0 < m ∧ (∃ Λ : ℝ, 0 < Λ ∧ m ≤ Λ)) ∧
    (∀ y : ℝ, 0 < y → y < 2 * m →
      ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
        ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
          ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
            C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
    ((∀ b : ℝ, b < 2 * m →
        FiniteShellsUpTo massSpec multiplicity m b ∧
        (∀ lam ∈ massSpec ∩ Set.Icc m b,
          IsolatedInMassSpec massSpec lam ∧ 0 < multiplicity lam ∧ multiplicity lam < ⊤)) ∧
      IsolatedInMassSpec massSpec m ∧ 0 < multiplicity m ∧ multiplicity m < ⊤) ∧
    (0 < (spinMeasure {m}).toReal ∧
      (∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
        ∀ r : ℝ, 1 ≤ r →
          |spinCov r - (spinMeasure {m}).toReal * yukawaKernel r m| ≤
            C * (Real.exp (-(m + ε) * r) / r)) ∧
      (∀ r : ℝ, 1 ≤ r → 0 < spinCov r) ∧
      Filter.Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * spinCov r)
        Filter.atTop (nhds (spinMeasure {m}).toReal) ∧
      Filter.Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * spinCov r))
        Filter.atTop (nhds m)) ∧
    (∃ W_in W_out : FockSpace →ₗᵢ[ℂ] PhysSpace,
      (∀ ψ : DenseSub,
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atBot (nhds (W_in (embed ψ))) ∧
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atTop (nhds (W_out (embed ψ)))) ∧
      (∀ x ∈ VacOneSpace, W_in x = natFull x ∧ W_out x = natFull x) ∧
      (∀ g : Poincare, ∀ x : FockSpace,
        U_phys_act g (W_in x) = W_in (U_fock_act g x) ∧
        U_phys_act g (W_out x) = W_out (U_fock_act g x))) ∧
    (MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) MeasureTheory.volume ∧
      measureSupport (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) = Set.Ici (2 * m) ∧
      (∀ M : ℝ, (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) {M} = 0)) :=
  Proofs.sec2_to_sec5_unified_main_theorem_v3_full_discharge_proof
    bulk smulTest schwartzSemi C_semi C_mean hC_semi hC_mean hsemi_nn hproxy_nn hproxy_homog
    hproxy_le hprob_real IsOSReconstructionOf IsGaussianWightman os_reconstruction IsCompactTest
    hcompact_approx hordered_wick E hE_ν spec perron perronVec isConcrete hlocal_dlr M_bd hMbd
    k_loc w_loc h_local_mid_small massSpec multiplicity massSpec_ge_m multiplicity_pos fiber
    fiber_m fiber_b fiber_spec fiber_mult h_cyl_sampling spinCov spinMeasure spinCov_eq_kl
    spinMeasure_supported spinMeasure_integrable_one linSpecMeasure linSpecMeasure_finite
    linSpecMeasure_pair_eq linSpecMeasure_energy_ge_mass linSpecMeasure_mass_ac embed embed_dense
    embed_norm VacOneSpace vacOne_nonempty natFull poincare_nonempty U_dense U_fock_act U_phys_act
    embed_U cook cookDeriv cook_hasDerivAt cook_deriv_bound gen hgen_span hgen_gram
    IsVacOrOneDense cook_nat_vac_one vacOne_in_closure boostInterp boostInterpDeriv
    boostInterp_zero boostInterp_one boostInterp_hasDerivAt boostInterp_deriv_bound w_scat
    hw_cont hw_nn hw_pos

/-! ### (#104-#105): Concrete TorusBox Grid Geometry -/

/-- Section 4.2 (`#104`, `PROVED GIVEN ExteriorComparisonSystem` at `ν = m / 2` plus unpinned bulk
matching on concrete ceiling-radius `⌈lw · R / 8⌉`-cubes and fixed-pin probability ratio `M_bd ≥ 1`
on concrete `4 R`-cubes):
1. There are partitions `A_pat` of `torusBoxRow0` and `L_pat` of `torusBoxMidLayers` (`p = w₁ w₂ ≤ 4 w²`
 and `q = 2 w₁ w₂ ≤ 8 w²` if `w₁, w₂ ≤ 2 w`), and sets `(Int_L b, S_L b)` and `(Int_s a, S_s a)`, with
 all inclusion, disjointness, and `torusBoxModel.J` / `pinnedPrefixModel.J` separation properties
 (independent argument inside this conditional theorem). This clause does not state their shape. The
 proof takes unit squares, `ℓ∞` torus cubes of ceiling radius `r_L = (lw * R + 7) / 8 ≥ (lw/8) R`, and
 `ℓ∞` torus cubes of radius `4 R`.
2. Exposes the exact intermediate `h_local_mid_small` witness for direct reuse in `#103`/`#116` via `#110`.
3. Feeds these concrete partitions and cube separators directly into `#91` to derive the exact
 global two-row diagonal hypothesis (`hfinite_box_4_2` of `#64`/`#90`/`#93`/`#103`). -/
theorem sec4_torus_box_concrete_grid_partition_and_diag_bridge
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (hm : 0 < m)
    (E_half : ExteriorComparisonSystem reg seq) (hE_half : E_half.ν = m / 2)
    (M_bd : ℝ) (hMbd : 1 ≤ M_bd)
    (k_loc w_loc : ℕ)
    (h_concrete_mid_small :
      ∀ (K w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        1 ≤ K → w_loc ≤ w → k_loc ≤ k →
        let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
        lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
        16 ≤ lw →
        let d : ℝ := (lw : ℝ) / 8
        ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → 2 * lw ≤ t →
          letI : NeZero (w1 * seq.R k) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
          letI : NeZero (w2 * seq.R k) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
          letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
          let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          let R := seq.R k
          let m1 : ℕ := (R * lw) / 2
          let m2 : ℕ := R * lw + (t * R - R * lw) / 2
          let r_s : ℕ := 4 * R
          let r_L : ℕ := (lw * R + 7) / 8
          let A_pat : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a =>
            let ij := finProdFinEquiv.symm a
            Finset.univ.filter (fun x => x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
          let L_pat : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R) := fun b =>
            let sb := finProdFinEquiv.symm b
            let ij := finProdFinEquiv.symm sb.2
            let mz := if sb.1.1 = 0 then m1 else m2
            Finset.univ.filter (fun x => x.2.2.val = mz ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
          let S_s : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a =>
            let ij := finProdFinEquiv.symm a
            let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
            let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
            Finset.univ.filter (fun x =>
              min (x.1 - c1).val (c1 - x.1).val ≤ r_s ∧
              min (x.2.1 - c2).val (c2 - x.2.1).val ≤ r_s ∧
              min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ r_s ∧
              ¬(min (x.1 - c1).val (c1 - x.1).val < r_s ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
                min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s))
          let S_L : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R) := fun b =>
            let sb := finProdFinEquiv.symm b
            let ij := finProdFinEquiv.symm sb.2
            let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
            let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
            let cz : ZMod (t * R) := (((if sb.1.1 = 0 then m1 else m2) : ℕ) : ZMod (t * R))
            Finset.univ.filter (fun x =>
              min (x.1 - c1).val (c1 - x.1).val ≤ r_L ∧
              min (x.2.1 - c2).val (c2 - x.2.1).val ≤ r_L ∧
              min (x.2.2 - cz).val (cz - x.2.2).val ≤ r_L ∧
              ¬(min (x.1 - c1).val (c1 - x.1).val < r_L ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val < r_L ∧
                min (x.2.2 - cz).val (cz - x.2.2).val < r_L))
          (∀ b : Fin (2 * (w1 * w2)),
            ∃ (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
              (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
              (D_L : BIdx → Set (E_half.Ω k)),
              (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                0 < (E_half.prob k (A_L u)).toReal) ∧
              (∀ idx : BIdx,
                @MeasurableSet (E_half.Ω k)
                  (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                0 < (E_half.prob k (D_L idx)).toReal) ∧
              (∀ (u : Bool) (b_cfg : SpinConfig (S_L b)),
                ∃ idx : BIdx,
                  Mbox.condExpect (S_L b) b_cfg
                    (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0) =
                  (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                    (E_half.prob k (D_L idx)).toReal)) ∧
          (∀ (i : SpinConfig (torusBoxRow0 w1 w2 t R)) (a : Fin (w1 * w2))
             (hA_union : Finset.univ.biUnion A_pat = torusBoxRow0 w1 w2 t R),
            let C_a := prefixSubset A_pat a.1
            let τ_a := restrictToPrefix A_pat hA_union i a.1
            let M_a := pinnedPrefixModel Mbox C_a τ_a
            let D_a := A_pat a
            let τD := restrictToPatch A_pat hA_union i a
            ∃ m_s : ℝ, 0 < m_s ∧
              ∀ b_cfg : SpinConfig (S_s a),
                m_s ≤ M_a.condExpect (S_s a) b_cfg
                  (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ∧
                M_a.condExpect (S_s a) b_cfg
                  (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ≤ M_bd * m_s)) :
    (∀ (w1 w2 t R lw : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R),
      16 ≤ lw → lw ≤ w1 → lw ≤ w2 → 2 * lw ≤ t →
      letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
      letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
      letI : NeZero (t * R) := neZero_mul_of_ge ht hR
      ∀ (β h : ℝ) (hβ : 0 ≤ β),
        let Mbox := torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ
        let A := torusBoxRow0 w1 w2 t R
        let L := torusBoxMidLayers w1 w2 t R (R * lw)
        let B := torusBoxRowAt w1 w2 t R (R * lw)
        ((lw : ℝ) / 8) * (R : ℝ) ≤ (((lw * R + 7) / 8 : ℕ) : ℝ) ∧
        ∃ (A_pat : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R))
          (L_pat : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R))
          (Int_L S_L : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R))
          (Int_s S_s : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R)),
          1 ≤ w1 * w2 ∧
          (∀ a₁ a₂ : Fin (w1 * w2), a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) ∧
          Finset.univ.biUnion A_pat = A ∧
          (∀ b₁ b₂ : Fin (2 * (w1 * w2)), b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
          Finset.univ.biUnion L_pat = L ∧
          (∀ b : Fin (2 * (w1 * w2)),
            L_pat b ⊆ Int_L b ∧ Disjoint (Int_L b) (S_L b) ∧
            Disjoint (Int_L b) A ∧ Disjoint (S_L b) A ∧
            Disjoint (Int_L b) B ∧ Disjoint (S_L b) B ∧
            ∀ x ∈ Int_L b, ∀ y : TorusBox w1 w2 t R, y ∉ Int_L b ∪ S_L b → Mbox.J x y = 0) ∧
          (∀ a : Fin (w1 * w2),
            A_pat a ⊆ Int_s a ∧ Disjoint (Int_s a) (S_s a) ∧
            Disjoint (Int_s a) L ∧ Disjoint (S_s a) L ∧
            ∀ (C : Finset (TorusBox w1 w2 t R)) (τ : SpinConfig C),
              ∀ x ∈ Int_s a, ∀ y : TorusBox w1 w2 t R, y ∉ Int_s a ∪ S_s a →
                (pinnedPrefixModel Mbox C τ).J x y = 0)) ∧
    (∀ (K w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      1 ≤ K → w_loc ≤ w → k_loc ≤ k →
      let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
      lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
      16 ≤ lw →
      let d : ℝ := (lw : ℝ) / 8
      ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → 2 * lw ≤ t →
        letI : NeZero (w1 * seq.R k) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
        letI : NeZero (w2 * seq.R k) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
        letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
        let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
          (seq.β k) (seq.h k) (seq.β_pos k).le
        let A := torusBoxRow0 w1 w2 t (seq.R k)
        let L := torusBoxMidLayers w1 w2 t (seq.R k) (seq.R k * lw)
        let B := torusBoxRowAt w1 w2 t (seq.R k) (seq.R k * lw)
        ∃ (p q : ℕ) (_ : 1 ≤ p) (A_pat : Fin p → Finset (TorusBox w1 w2 t (seq.R k)))
          (L_pat : Fin q → Finset (TorusBox w1 w2 t (seq.R k))),
          (p : ℝ) ≤ 4 * (w : ℝ) ^ 2 ∧ (q : ℝ) ≤ 8 * (w : ℝ) ^ 2 ∧
          (∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) ∧
          (∃ hA_union : Finset.univ.biUnion A_pat = A,
            (∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
            Finset.univ.biUnion L_pat = L ∧
            (∀ b : Fin q,
              ∃ (Int_L S_L : Finset (TorusBox w1 w2 t (seq.R k)))
                (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
                (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
                (D_L : BIdx → Set (E_half.Ω k)),
                L_pat b ⊆ Int_L ∧ Disjoint Int_L S_L ∧
                Disjoint Int_L A ∧ Disjoint S_L A ∧
                Disjoint Int_L B ∧ Disjoint S_L B ∧
                (∀ x ∈ Int_L, ∀ y : TorusBox w1 w2 t (seq.R k),
                  y ∉ Int_L ∪ S_L → Mbox.J x y = 0) ∧
                (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                  0 < (E_half.prob k (A_L u)).toReal) ∧
                (∀ idx : BIdx,
                  @MeasurableSet (E_half.Ω k)
                    (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                  0 < (E_half.prob k (D_L idx)).toReal) ∧
                (∀ (u : Bool) (b_cfg : SpinConfig S_L),
                  ∃ idx : BIdx,
                    Mbox.condExpect S_L b_cfg
                      (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0) =
                    (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                      (E_half.prob k (D_L idx)).toReal)) ∧
            (∀ (i : SpinConfig A) (a : Fin p),
              let C_a := prefixSubset A_pat a.1
              let τ_a := restrictToPrefix A_pat hA_union i a.1
              let M_a := pinnedPrefixModel Mbox C_a τ_a
              let D_a := A_pat a
              let τD := restrictToPatch A_pat hA_union i a
              ∃ (Int_s S_s : Finset (TorusBox w1 w2 t (seq.R k))) (m_s : ℝ),
                0 < m_s ∧ D_a ⊆ Int_s ∧ Disjoint Int_s S_s ∧
                Disjoint Int_s L ∧ Disjoint S_s L ∧
                (∀ x ∈ Int_s, ∀ y : TorusBox w1 w2 t (seq.R k),
                  y ∉ Int_s ∪ S_s → M_a.J x y = 0) ∧
                (∀ b_cfg : SpinConfig S_s,
                  m_s ≤ M_a.condExpect S_s b_cfg
                    (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ∧
                  M_a.condExpect S_s b_cfg
                    (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ≤ M_bd * m_s)))) ∧
    (∃ (C_box : ℝ) (w_thresh k_thresh : ℕ → ℕ), 0 < C_box ∧
      ∀ K : ℕ, 1 ≤ K →
        ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          w_thresh K ≤ w → k_thresh K ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          let ε := C_box * (w : ℝ) ^ 4 * Real.exp (-(m / 2) * (lw : ℝ) / 8)
          2 * ε ≤ 1 / 2 →
          0 < lw →
          ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → seq.R k * lw < t * seq.R k →
            letI := prod_neZero_of_pos seq k w1 hw1
            letI := prod_neZero_of_pos seq k w2 hw2
            letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
            let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            ∀ s : SpinConfig (TorusRow w1 w2 (seq.R k)),
              (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                  (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s ∧
                  (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
                Mbox.prob σ) ≤
              Real.exp ε *
                ((∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                    (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s), Mbox.prob σ) *
                 (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                    (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
                  Mbox.prob σ))) :=
  Proofs.sec4_torus_box_concrete_grid_partition_and_diag_bridge_proof
    m hm E_half hE_half M_bd hMbd k_loc w_loc h_concrete_mid_small

/-- Section 4.3 (`#105`, `PROVED GIVEN ExteriorComparisonSystem` family plus `t`-independent bulk
matching indexed by reference-cube boundary `SpinConfig (RefBd rad)`):
1. Standalone: for `w ≥ 8` and `t ≥ 2 ⌊w / 4⌋` there are a partition `U : Fin (w * w) → _` of
 `torusBoxRow0 w w t R` and sets `(Int j, Bd j)` disjoint from `torusBoxRowAt ... (R * ⌊w / 4⌋)` with
 exact `torusBoxModel.J` separation, and the explicit `t`-independent reference-cube boundary
 transport maps `RefBd rad`, `rad = (⌊w / 4⌋ - 1) * R`, into `Bd j`. This clause does not state their
 shape. The proof takes unit squares and `ℓ∞` cubes of radius `rad`.
2. Directly discharges the exact `hlocal_dlr` hypothesis of `#64`/`#90`/`#93`/`#103` (removing all
 existential `U, Int, Bd` Finset geometry and `Mbox.J = 0` separation hypotheses). -/
theorem sec4_torus_box_square_dlr_concrete_grid_bridge
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ)
    (E : ∀ ν : ℝ, 0 < ν → ν < m → ExteriorComparisonSystem reg seq)
    (h_concrete_square_dlr :
      ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < m),
        ∃ k_pat w_pat : ℕ,
          ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → max w_pat 8 ≤ w →
            letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
            let R : ℕ := seq.R k
            let l : ℕ := w / 4
            let d : ℝ := (l : ℝ) - 1
            let rad : ℕ := (l - 1) * R
            let RefBd : Finset (Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)) :=
              Finset.univ.filter (fun u =>
                u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨
                u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
                u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
            ∃ (g_p : Fin (w * w) → (E ν hν0 hνm).Geom k d)
              (A_p : Fin (w * w) → Bool → Set ((E ν hν0 hνm).Ω k))
              (D_p : Fin (w * w) → SpinConfig RefBd → Set ((E ν hν0 hνm).Ω k))
              (t0 : ℕ),
              (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                      0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
              (∀ j b_ref, @MeasurableSet ((E ν hν0 hνm).Ω k)
                  (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j)))
                  (D_p j b_ref) ∧
                  0 < ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal ∧
                  0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b_ref)).toReal ∧
                  0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b_ref)).toReal) ∧
              ∀ (t : ℕ) (ht : 1 ≤ t), max t0 (2 * l) ≤ t →
                letI : NeZero (t * R) := neZero_mul_of_ge ht (seq.R_ge_three k)
                let Mbox := torusBoxModel w w t R hw hw ht (seq.R_ge_three k)
                  (seq.β k) (seq.h k) (seq.β_pos k).le
                ∀ (j : Fin (w * w)),
                  let ij := finProdFinEquiv.symm j
                  let U_j : Finset (TorusBox w w t R) :=
                    Finset.univ.filter (fun x =>
                      x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
                  let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
                  let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
                  let Bd_j : Finset (TorusBox w w t R) :=
                    Finset.univ.filter (fun x =>
                      min (x.1 - c1).val (c1 - x.1).val ≤ rad ∧
                      min (x.2.1 - c2).val (c2 - x.2.1).val ≤ rad ∧
                      min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ rad ∧
                      ¬(min (x.1 - c1).val (c1 - x.1).val < rad ∧
                        min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
                        min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad))
                  ∀ (e : Bool) (b : SpinConfig Bd_j)
                    (hembed : ∀ u : RefBd,
                      (c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                       c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                       (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))) ∈ Bd_j),
                    let b_ref : SpinConfig RefBd := fun u =>
                      b ⟨(c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                          c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                          (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))), hembed u⟩
                    Mbox.condExpect Bd_j b
                      (fun σ => if ∀ v : U_j, σ v.1 = e then (1 : ℝ) else 0) =
                    ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j b_ref)).toReal /
                      ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal) :
    (∀ (w t R : ℕ) (hw : 1 ≤ w) (ht : 1 ≤ t) (hR : 3 ≤ R),
      8 ≤ w → 2 * (w / 4) ≤ t →
      letI : NeZero (w * R) := neZero_mul_of_ge hw hR
      letI : NeZero (t * R) := neZero_mul_of_ge ht hR
      let l : ℕ := w / 4
      let rad : ℕ := (l - 1) * R
      let RefBd : Finset (Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)) :=
        Finset.univ.filter (fun u =>
          u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨
          u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
          u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
      ∀ (β h : ℝ) (hβ : 0 ≤ β),
        let Mbox := torusBoxModel w w t R hw hw ht hR β h hβ
        ∃ (U Int Bd : Fin (w * w) → Finset (TorusBox w w t R)),
          (∀ i j : Fin (w * w), i ≠ j → Disjoint (U i) (U j)) ∧
          Finset.univ.biUnion U = torusBoxRow0 w w t R ∧
          ∀ j : Fin (w * w),
            let ij := finProdFinEquiv.symm j
            let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
            let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
            U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
            Disjoint (Int j) (torusBoxRowAt w w t R (R * l)) ∧
            Disjoint (Bd j) (torusBoxRowAt w w t R (R * l)) ∧
            (∀ x ∈ Int j, ∀ y : TorusBox w w t R, y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
            (∀ u : RefBd,
              (c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
               c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
               (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))) ∈ Bd j)) ∧
    (∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < m),
      ∃ C_pat : ℝ, ∃ k_pat w_pat : ℕ, 0 < C_pat ∧
        ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → w_pat ≤ w →
          letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
          let l : ℕ := w / 4
          let d : ℝ := (l : ℝ) - 1
          ∃ (p : ℕ) (g_p : Fin p → (E ν hν0 hνm).Geom k d)
            (A_p : Fin p → Bool → Set ((E ν hν0 hνm).Ω k))
            (BIdx : Fin p → Type) (_ : ∀ j, Fintype (BIdx j)) (_ : ∀ j, Nonempty (BIdx j))
            (D_p : ∀ j, BIdx j → Set ((E ν hν0 hνm).Ω k)) (t0 : ℕ),
            (p : ℝ) ≤ C_pat * (w : ℝ) ^ 2 ∧
            (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
            (∀ j b, @MeasurableSet ((E ν hν0 hνm).Ω k)
                (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j))) (D_p j b) ∧
                0 < ((E ν hν0 hνm).prob k (D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b)).toReal) ∧
            ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t →
              letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
              let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k)
                (seq.β k) (seq.h k) (seq.β_pos k).le
              ∃ (U Int Bd : Fin p → Finset (TorusBox w w t (seq.R k))),
                (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
                Finset.univ.biUnion U = torusBoxRow0 w w t (seq.R k) ∧
                ∀ j : Fin p,
                  U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
                  Disjoint (Int j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  Disjoint (Bd j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  (∀ x ∈ Int j, ∀ y : TorusBox w w t (seq.R k), y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
                  ∀ (e : Bool) (b : SpinConfig (Bd j)),
                    ∃ idx : BIdx j,
                      Mbox.condExpect (Bd j) b
                        (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) =
                      ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j idx)).toReal /
                        ((E ν hν0 hνm).prob k (D_p j idx)).toReal) :=
  Proofs.sec4_torus_box_square_dlr_concrete_grid_bridge_proof m E h_concrete_square_dlr

/-! ### (#106): Tempered KL Shell Disintegration & 3D Yukawa Bridge -/

/-- Section 5.3 Eq. `(5.3)` (`#106`, standalone):
1. **Polynomial temperedness → Yukawa integrability for all `r > 0`:** from a single polynomial
 temperedness bound `IntegrableOn (fun lam => ((1 + lam) ^ N)⁻¹) (Set.Ici m) σ` (`0 < m`),
 proves `IntegrableOn (yukawaKernel r) (Set.Ici m) σ` for EVERY `r > 0` (directly discharging
 `MainTheoremSystem.spinMeasure_integrable_one` at `r = 1` without finite total mass).
2. **Full 3D Euclidean Källén–Lehmann Fourier–Laplace integral at arbitrary displacement
 `(t, x₁, x₂)` (`t > 0`, `lam > 0`):** extends `#86` (`x = 0`) to general `(t, x₁, x₂) ∈ ℝ³`
 via Schwinger proper-time representation and 1D complex Gaussian Fourier transform, proving
 Lebesgue integrability on `ℝ × ℝ` and exact evaluation
 `(yukawaKernel (Real.sqrt (t ^ 2 + x1 ^ 2 + x2 ^ 2)) lam : ℂ)`.
3. **Direct discharge of `MainTheoremSystem.spinMeasure_integrable_one` & `spinCov_eq_kl`:**
 from polynomial temperedness plus either 3D positive-time spectral shell disintegration or real
 axis shell disintegration (`#86`), directly proves `spinMeasure_integrable_one` and
 `spinCov_eq_kl` (`∀ r > 0, spinCov r = kallenLehmannCov σ m r`). For `t > 0`, the 3D formula also gives
 `spinCov3D (t, x₁, x₂) = (kallenLehmannCov σ m √(t² + x₁² + x₂²) : ℂ)`. -/
theorem sec5_tempered_kl_shell_disintegration_and_3d_yukawa_bridge :
    (∀ (m : ℝ), 0 < m → ∀ (σ : MeasureTheory.Measure ℝ) (N : ℕ),
      MeasureTheory.IntegrableOn (fun lam : ℝ => ((1 + lam) ^ N)⁻¹) (Set.Ici m) σ →
      (∀ r : ℝ, 0 < r → MeasureTheory.IntegrableOn (yukawaKernel r) (Set.Ici m) σ) ∧
      MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici m) σ) ∧
    (∀ (t x1 x2 lam : ℝ), 0 < t → 0 < lam →
      MeasureTheory.Integrable
        (fun p : ℝ × ℝ =>
          Complex.exp ((-(t * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) +
            Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ)) /
          (((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ))
        MeasureTheory.volume ∧
      (∫ p : ℝ × ℝ,
        Complex.exp ((-(t * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) +
          Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ)) /
        (((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ)) =
      (yukawaKernel (Real.sqrt (t ^ 2 + x1 ^ 2 + x2 ^ 2)) lam : ℂ)) ∧
    (∀ (m : ℝ), 0 < m → ∀ (σ : MeasureTheory.Measure ℝ) (N : ℕ),
      MeasureTheory.IntegrableOn (fun lam : ℝ => ((1 + lam) ^ N)⁻¹) (Set.Ici m) σ →
      ∀ (spinCov3D : ℝ × ℝ × ℝ → ℂ) (spinCov : ℝ → ℝ),
        (∀ (t x1 x2 : ℝ), 0 < t →
          spinCov3D (t, x1, x2) =
            ∫ lam in Set.Ici m,
              (∫ p : ℝ × ℝ,
                Complex.exp ((-(t * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) +
                  Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ)) /
                (((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ))
              ∂σ) →
        (∀ r : ℝ, 0 < r → (spinCov r : ℂ) = spinCov3D (r, 0, 0)) →
        MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici m) σ ∧
        (∀ r : ℝ, 0 < r → spinCov r = kallenLehmannCov σ m r) ∧
        (∀ (t x1 x2 : ℝ), 0 < t →
          spinCov3D (t, x1, x2) =
            (kallenLehmannCov σ m (Real.sqrt (t ^ 2 + x1 ^ 2 + x2 ^ 2)) : ℂ))) ∧
    (∀ (m : ℝ), 0 < m → ∀ (σ : MeasureTheory.Measure ℝ) (N : ℕ),
      MeasureTheory.IntegrableOn (fun lam : ℝ => ((1 + lam) ^ N)⁻¹) (Set.Ici m) σ →
      ∀ (spinCov : ℝ → ℝ),
        (∀ r : ℝ, 0 < r →
          spinCov r =
            ∫ lam in Set.Ici m,
              (∫ p : ℝ × ℝ,
                Real.exp (-r * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) /
                  ((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2))))
              ∂σ) →
        MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici m) σ ∧
        (∀ r : ℝ, 0 < r → spinCov r = kallenLehmannCov σ m r)) :=
  Proofs.sec5_tempered_kl_shell_disintegration_and_3d_yukawa_bridge_proof

/-! ### (#107-#109): Lemma 4.2 Sampling, IBP/Swap-Wick Scattering & Linear Mass Marginal -/

/-- Section 4.2 → Section 5.2 (`PROVED GIVEN CylinderBulkCompareSystem & TorusCountSystem` plus
finite-window observable representation on the centered `n d²`-index subset of
`(π/a) ℤ² ∩ [-w/8, w/8]²`):
invokes `cylinder_bulk_comparison` (`Lemma 4.2`) once on `C : CylinderBulkCompareSystem reg seq`
to derive all four real/imaginary cylinder-vs-bulk exponential error bounds
`≤ C_42 B_obs² exp(-min c_42 c_bulk * w)` directly from `C.AdmissibleSpan w G` and
`C.normInf G ≤ B_obs²`, and chains into `#97` (`sec5_cylinder_sampling_approx_discharge_from_columns`)
to discharge `AllShellsSystem.cylinder_sampling_approx` without assuming cylinder-vs-bulk error
bounds (physical realization of the centered-grid translates and fixed-`w` bulk-to-continuum error
remain explicit inputs). -/
theorem sec5_lemma42_to_cylinder_sampling_approx_discharge
    {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (C : CylinderBulkCompareSystem reg seq)
    (torus : TorusCountSystem reg seq)
    (fiber : ∀ (b : ℝ), torus.m ≤ b → b < 2 * torus.m → SpectralFiberSystem)
    (h_cyl_obs_rep :
      ∀ (b : ℝ) (h1 : torus.m ≤ b) (h2 : b < 2 * torus.m),
        ∀ (y0 y a t ε : ℝ), b < y0 → y0 < y → y < 2 * torus.m → 0 < a →
          b ^ 2 + 2 * a ^ 2 < y0 ^ 2 → 0 < t → 0 < ε →
          ∀ (n : ℕ), 1 ≤ n →
          ∀ (e : Fin n → (fiber b h1 h2).Fiber),
            (∀ lam p1 p2 : ℝ, torus.m ≤ lam → lam ≤ b → |p1| ≤ a → |p2| ≤ a →
              Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0) →
            (∀ i j : Fin n, ∀ k1 k2 l1 l2 : ℤ,
              ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
                (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
                  star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
                    spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) *
                (fiber b h1 h2).innerK (e i) (e j) =
              if (i = j ∧ k1 = l1 ∧ k2 = l2) then 1 else 0) →
            ∃ (B_obs c_bulk : ℝ) (w_s : ℕ),
              0 ≤ B_obs ∧ 0 < c_bulk ∧
              ∀ (j : ℕ), w_s ≤ 2 ^ j →
                let w := 2 ^ j
                have hw : 1 ≤ w := Nat.one_le_two_pow
                let d := Nat.floor (a * (w : ℝ) / (4 * Real.pi))
                (∀ i : Fin d,
                  let k : ℤ := (i : ℤ) - ((d / 2 : ℕ) : ℤ)
                  |(k : ℝ)| ≤ (d : ℝ) / 2 ∧ |(k : ℝ) * (Real.pi / a)| ≤ (w : ℝ) / 8) →
                ∃ (v_grid aVec_grid : (Fin n × Fin d × Fin d) → PhysSpace)
                  (T_H : PhysSpace →L[ℂ] PhysSpace),
                  (∀ p q, @inner ℂ PhysSpace _ (v_grid p) (v_grid q) = if p = q then 1 else 0) ∧
                  (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) ∧
                  (∀ p, Real.exp (-t * y0) ≤ (@inner ℂ PhysSpace _ (v_grid p) (T_H (v_grid p))).re) ∧
                  (∀ p, ‖aVec_grid p - v_grid p‖ ≤ ε) ∧
                  ∃ k_s : ℕ, ∀ k : ℕ, k_s ≤ k →
                    letI := prod_neZero_of_pos seq k w hw
                    let P := markovKernelOfPerron
                      (torusTransferMatrix w w (seq.R k) (seq.β k) (seq.h k))
                      (torus.perron k w w hw hw) (torus.perronVec k w w hw hw)
                    let π := stationaryLawOfPerron (torus.perronVec k w w hw hw)
                    let h_t := Nat.floor ((seq.R k : ℝ) * t)
                    ∃ (L : ℕ)
                      (F : (Fin n × Fin d × Fin d) →
                        (Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k))) → ℂ)
                      (G0_re G0_im Gt_re Gt_im :
                        (Fin n × Fin d × Fin d) → (Fin n × Fin d × Fin d) → C.Obs),
                      (∀ p path, ‖F p path‖ ≤ B_obs) ∧
                      ∀ p q : Fin n × Fin d × Fin d,
                        let E_cyl : ℕ → ℂ := fun h =>
                          ∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
                          ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
                            ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
                              (P ^ h) (pathL (Fin.last L)) (pathR 0) *
                              (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
                            star (F p (fun m => pathL m.rev)) * F q pathR
                        let z_bulk_0 : ℂ := ⟨C.expBulk k (G0_re p q), C.expBulk k (G0_im p q)⟩
                        let z_bulk_t : ℂ := ⟨C.expBulk k (Gt_re p q), C.expBulk k (Gt_im p q)⟩
                        C.AdmissibleSpan w (G0_re p q) ∧ C.normInf (G0_re p q) ≤ B_obs ^ 2 ∧
                        C.expCyl k w (G0_re p q) = (E_cyl 0).re ∧
                        C.AdmissibleSpan w (G0_im p q) ∧ C.normInf (G0_im p q) ≤ B_obs ^ 2 ∧
                        C.expCyl k w (G0_im p q) = (E_cyl 0).im ∧
                        C.AdmissibleSpan w (Gt_re p q) ∧ C.normInf (Gt_re p q) ≤ B_obs ^ 2 ∧
                        C.expCyl k w (Gt_re p q) = (E_cyl h_t).re ∧
                        C.AdmissibleSpan w (Gt_im p q) ∧ C.normInf (Gt_im p q) ≤ B_obs ^ 2 ∧
                        C.expCyl k w (Gt_im p q) = (E_cyl h_t).im ∧
                        ‖z_bulk_0 - @inner ℂ PhysSpace _ (aVec_grid p) (aVec_grid q)‖ ≤
                          Real.exp (-c_bulk * (w : ℝ)) ∧
                        ‖z_bulk_t - @inner ℂ PhysSpace _ (aVec_grid p) (T_H (aVec_grid q))‖ ≤
                          Real.exp (-c_bulk * (w : ℝ))) :
    ∀ (b : ℝ) (h1 : torus.m ≤ b) (h2 : b < 2 * torus.m),
      ∀ (y0 y a t ε : ℝ), b < y0 → y0 < y → y < 2 * torus.m → 0 < a →
        b ^ 2 + 2 * a ^ 2 < y0 ^ 2 → 0 < t → 0 < ε →
        ∀ (n : ℕ), 1 ≤ n →
        ∀ (e : Fin n → (fiber b h1 h2).Fiber),
          (∀ lam p1 p2 : ℝ, torus.m ≤ lam → lam ≤ b → |p1| ≤ a → |p2| ≤ a →
            Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0) →
          (∀ i j : Fin n, ∀ k1 k2 l1 l2 : ℤ,
            ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
              (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
                star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
                  spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) *
              (fiber b h1 h2).innerK (e i) (e j) =
            if (i = j ∧ k1 = l1 ∧ k2 = l2) then 1 else 0) →
          ∃ (C_n c_cmp : ℝ) (w_s : ℕ), 0 < C_n ∧ 0 < c_cmp ∧
            ∀ (j : ℕ), w_s ≤ 2 ^ j →
              let w := 2 ^ j
              have hw : 1 ≤ w := Nat.one_le_two_pow
              let Nw : ℕ := n * (Nat.floor (a * (w : ℝ) / (4 * Real.pi))) ^ 2
              ∃ (v aVec : Fin Nw → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace),
                (∀ p q : Fin Nw, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0) ∧
                (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) ∧
                (∀ p : Fin Nw, Real.exp (-t * y0) ≤ (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re) ∧
                (∀ p : Fin Nw, ‖aVec p - v p‖ ≤ ε) ∧
                ∃ k_s : ℕ, ∀ k : ℕ, k_s ≤ k →
                  letI := prod_neZero_of_pos seq k w hw
                  let M := Fintype.card (SpinConfig (TorusRow w w (seq.R k)))
                  let S := torus.spec k w w hw hw
                  let t_R : ℝ := ((Nat.floor ((seq.R k : ℝ) * t) : ℕ) : ℝ) / (seq.R k : ℝ)
                  ∃ a_R : Fin Nw → Fin M → ℂ,
                    ∀ p q : Fin Nw,
                      ‖(∑ r : Fin M, star (a_R p r) * a_R q r) -
                        @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤
                        C_n * Real.exp (-c_cmp * (w : ℝ)) ∧
                      ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
                        @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤
                        C_n * Real.exp (-c_cmp * (w : ℝ)) :=
  Proofs.sec5_lemma42_to_cylinder_sampling_approx_discharge_proof C torus fiber h_cyl_obs_rep

/-- Section 5.4 (`#74(4)` `N = 2` IBP + `#95(2)–(3)` velocity-partition swap-Wick →
`#79` / `Proposition 5.4`):
1. Standalone `N = 2` non-stationary-phase IBP → `C / (1 + t²)` bound from compact-time bounds
 (`|t| ≤ 1`) plus finite sums of `N = 2` oscillatory integrals.
2. Conditional Proposition 5.4 bridge discharging `cook_deriv_bound`, `boostInterp_deriv_bound`,
 and `hgen_gram` directly via `#74(4)` and `#95(2)–(3)`, and invoking `#79`
 (`sec5_cook_ibp_to_haag_ruelle_scattering`) to construct `W_in, W_out : FockSpace →ₗᵢ[ℂ] PhysSpace`
 and the atomless two-particle continuum `[2m, ∞)` (physical Wightman domains, velocity-partition
 commutator bounds, and Fock/Poincaré identifications remain explicit inputs). -/
theorem sec5_ibp_and_swap_wick_to_haag_ruelle_scattering :
    (∀ {PhysSpace : Type} [NormedAddCommGroup PhysSpace]
       (v : ℝ → PhysSpace) (M0 : ℝ), 0 ≤ M0 →
       (∀ t : ℝ, |t| ≤ 1 → ‖v t‖ ≤ M0) →
       ∀ (K : ℕ) (a b : Fin K → ℝ), (∀ j : Fin K, a j ≤ b j) →
       ∀ (φ φ' : Fin K → ℝ → ℝ) (h : Fin K → Fin 3 → ℝ → ℂ),
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ j) (φ' j k) k) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), φ' j k ≠ 0) →
       (∀ j : Fin K, ContinuousOn (φ j) (Set.Icc (a j) (b j))) →
       (∀ j : Fin K, ∀ m : Fin 3, ContinuousOn (h j m) (Set.Icc (a j) (b j))) →
       (∀ j : Fin K, ∀ m : Fin 2, ∀ k ∈ Set.Icc (a j) (b j),
         HasDerivAt (fun x => h j m.castSucc x / (Complex.I * (φ' j x : ℂ))) (h j m.succ k) k) →
       (∀ j : Fin K, ∀ m : Fin 2, h j m.castSucc (a j) = 0 ∧ h j m.castSucc (b j) = 0) →
       (∀ t : ℝ, 1 ≤ |t| →
         ‖v t‖ ≤ ∑ j : Fin K,
           ‖∫ k in a j..b j, h j 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ j k : ℂ))‖) →
       let M2 : ℝ := ∑ j : Fin K, ∫ k in a j..b j, ‖h j (Fin.last 2) k‖
       0 ≤ 2 * max M0 M2 ∧ ∀ t : ℝ, ‖v t‖ ≤ (2 * max M0 M2) / (1 + t ^ 2)) ∧
    (∀ {DenseSub FockSpace PhysSpace Poincare ι : Type}
       [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
       [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace] [CompleteSpace FockSpace]
       [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
       (m : ℝ), 0 < m →
       ∀ (embed : DenseSub →ₗ[ℂ] FockSpace), DenseRange embed →
       (∀ ψ : DenseSub, ‖embed ψ‖ = ‖ψ‖) →
       ∀ (VacOneSpace : Set FockSpace), (∃ x ∈ VacOneSpace, x ≠ 0) →
       ∀ (natFull : FockSpace →L[ℂ] PhysSpace), Nonempty Poincare →
       ∀ (U_dense : Poincare → DenseSub → DenseSub)
         (U_fock_act : Poincare → (FockSpace →L[ℂ] FockSpace))
         (U_phys_act : Poincare → (PhysSpace →L[ℂ] PhysSpace)),
       (∀ g ψ, embed (U_dense g ψ) = U_fock_act g (embed ψ)) →
       ∀ (cook : ℝ → (DenseSub →ₗ[ℂ] PhysSpace))
         (cookDeriv : ℝ → DenseSub → PhysSpace),
       (∀ (ψ : DenseSub) (t : ℝ), HasDerivAt (fun s : ℝ => cook s ψ) (cookDeriv t ψ) t) →
       (∀ ψ : DenseSub,
         ∃ (M0 : ℝ) (K : ℕ) (a b : Fin K → ℝ) (φ φ' : Fin K → ℝ → ℝ) (h : Fin K → Fin 3 → ℝ → ℂ),
           0 ≤ M0 ∧ (∀ t : ℝ, |t| ≤ 1 → ‖cookDeriv t ψ‖ ≤ M0) ∧
           (∀ j : Fin K, a j ≤ b j) ∧
           (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ j) (φ' j k) k) ∧
           (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), φ' j k ≠ 0) ∧
           (∀ j : Fin K, ContinuousOn (φ j) (Set.Icc (a j) (b j))) ∧
           (∀ j : Fin K, ∀ m : Fin 3, ContinuousOn (h j m) (Set.Icc (a j) (b j))) ∧
           (∀ j : Fin K, ∀ m : Fin 2, ∀ k ∈ Set.Icc (a j) (b j),
             HasDerivAt (fun x => h j m.castSucc x / (Complex.I * (φ' j x : ℂ))) (h j m.succ k) k) ∧
           (∀ j : Fin K, ∀ m : Fin 2, h j m.castSucc (a j) = 0 ∧ h j m.castSucc (b j) = 0) ∧
           (∀ t : ℝ, 1 ≤ |t| →
             ‖cookDeriv t ψ‖ ≤ ∑ j : Fin K,
               ‖∫ k in a j..b j, h j 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ j k : ℂ))‖)) →
       ∀ (gen : ι → DenseSub) (deg : ι → ℕ),
       (∀ ψ : DenseSub, ∃ (k : ℕ) (c : Fin k → ℂ) (idx : Fin k → ι),
         ψ = ∑ a : Fin k, c a • gen (idx a)) →
       (∀ i j : ι,
         (deg i = deg j →
           ∃ (P : ℕ) (ψ_v φ_v : Fin (deg i) → PhysSpace)
             (ψ_p φ_p : Fin (deg i) → Fin P → PhysSpace)
             (B_term C_term : ℝ → (Fin (deg i) → Fin P) → PhysSpace)
             (K : ℝ) (η : ℝ → ℝ),
             1 ≤ K ∧ (∀ t, 0 ≤ η t) ∧
             Filter.Tendsto η Filter.atBot (nhds 0) ∧
             Filter.Tendsto η Filter.atTop (nhds 0) ∧
             @inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)) =
               ((Nat.factorial (deg i) : ℝ) : ℂ) * bosonicSymInner ψ_v φ_v ∧
             (∀ a : Fin (deg i), ψ_v a = ∑ p : Fin P, ψ_p a p) ∧
             (∀ a : Fin (deg i), φ_v a = ∑ p : Fin P, φ_p a p) ∧
             (∀ t : ℝ, cook t (gen i) = ∑ α : Fin (deg i) → Fin P, B_term t α) ∧
             (∀ t : ℝ, cook t (gen j) = ∑ β : Fin (deg i) → Fin P, C_term t β) ∧
             (∀ (t : ℝ) (α β : Fin (deg i) → Fin P),
               (∃ σ : Equiv.Perm (Fin (deg i)),
                 ‖@inner ℂ PhysSpace _ (B_term t α) (C_term t β) -
                   ∏ a : Fin (deg i),
                     @inner ℂ PhysSpace _ (ψ_p a (α a)) (φ_p (σ a) (β (σ a)))‖ ≤
                   ((((deg i) * ((deg i) - 1) / 2 : ℕ) : ℝ) +
                     2 * ((deg i) : ℝ) ^ 2 * K ^ (deg i)) * η t ∧
                 ∀ τ : Equiv.Perm (Fin (deg i)), τ ≠ σ →
                   (∏ a : Fin (deg i),
                     @inner ℂ PhysSpace _ (ψ_p a (α a)) (φ_p (τ a) (β (τ a)))) = 0) ∨
               (‖@inner ℂ PhysSpace _ (B_term t α) (C_term t β)‖ ≤ (2 * ((deg i) : ℝ)) * η t ∧
                 ∀ τ : Equiv.Perm (Fin (deg i)),
                   (∏ a : Fin (deg i),
                     @inner ℂ PhysSpace _ (ψ_p a (α a)) (φ_p (τ a) (β (τ a)))) = 0))) ∧
         (deg i ≠ deg j →
           @inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)) = 0 ∧
           ∃ (P : ℕ) (B_term : ℝ → (Fin (deg i) → Fin P) → PhysSpace)
             (C_term : ℝ → (Fin (deg j) → Fin P) → PhysSpace) (η : ℝ → ℝ),
             Filter.Tendsto η Filter.atBot (nhds 0) ∧
             Filter.Tendsto η Filter.atTop (nhds 0) ∧
             (∀ t : ℝ, cook t (gen i) = ∑ α : Fin (deg i) → Fin P, B_term t α) ∧
             (∀ t : ℝ, cook t (gen j) = ∑ β : Fin (deg j) → Fin P, C_term t β) ∧
             (∀ t α β, ‖@inner ℂ PhysSpace _ (B_term t α) (C_term t β)‖ ≤
               ((deg i + deg j : ℕ) : ℝ) * η t))) →
       ∀ (IsVacOrOneDense : DenseSub → Prop),
       (∀ t : ℝ, ∀ ψ : DenseSub, IsVacOrOneDense ψ → cook t ψ = natFull (embed ψ)) →
       VacOneSpace ⊆ closure (embed '' {ψ : DenseSub | IsVacOrOneDense ψ}) →
       ∀ (boostInterp boostInterpDeriv : Poincare → ℝ → ℝ → DenseSub → PhysSpace),
       (∀ g t ψ, boostInterp g t 0 ψ = U_phys_act g (cook t ψ)) →
       (∀ g t ψ, boostInterp g t 1 ψ = cook t (U_dense g ψ)) →
       (∀ g t ψ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
         HasDerivAt (fun u : ℝ => boostInterp g t u ψ) (boostInterpDeriv g t s ψ) s) →
       (∀ g ψ,
         ∃ (M0 M2_cap : ℝ), 0 ≤ M0 ∧ 0 ≤ M2_cap ∧
           ∀ s ∈ Set.Icc (0 : ℝ) 1,
             (∀ t : ℝ, |t| ≤ 1 → ‖boostInterpDeriv g t s ψ‖ ≤ M0) ∧
             ∃ (K : ℕ) (a b : Fin K → ℝ) (φ φ' : Fin K → ℝ → ℝ) (h : Fin K → Fin 3 → ℝ → ℂ),
               (∀ j : Fin K, a j ≤ b j) ∧
               (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ j) (φ' j k) k) ∧
               (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), φ' j k ≠ 0) ∧
               (∀ j : Fin K, ContinuousOn (φ j) (Set.Icc (a j) (b j))) ∧
               (∀ j : Fin K, ∀ m : Fin 3, ContinuousOn (h j m) (Set.Icc (a j) (b j))) ∧
               (∀ j : Fin K, ∀ m : Fin 2, ∀ k ∈ Set.Icc (a j) (b j),
                 HasDerivAt (fun x => h j m.castSucc x / (Complex.I * (φ' j x : ℂ))) (h j m.succ k) k) ∧
               (∀ j : Fin K, ∀ m : Fin 2, h j m.castSucc (a j) = 0 ∧ h j m.castSucc (b j) = 0) ∧
               (∑ j : Fin K, ∫ k in a j..b j, ‖h j (Fin.last 2) k‖) ≤ M2_cap ∧
               (∀ t : ℝ, 1 ≤ |t| →
                 ‖boostInterpDeriv g t s ψ‖ ≤ ∑ j : Fin K,
                   ‖∫ k in a j..b j, h j 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ j k : ℂ))‖)) →
       ∀ (w : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ),
       Continuous w → (∀ q, 0 ≤ w q) → (∀ q, q.1 ≠ q.2 → 0 < w q) →
       let μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
         MeasureTheory.volume.withDensity (fun q => ENNReal.ofReal
           (w q / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
             Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))))
       (∃ W_in W_out : FockSpace →ₗᵢ[ℂ] PhysSpace,
         (∀ ψ : DenseSub,
           Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atBot (nhds (W_in (embed ψ))) ∧
           Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atTop (nhds (W_out (embed ψ)))) ∧
         (∀ x ∈ VacOneSpace, W_in x = natFull x ∧ W_out x = natFull x) ∧
         (∀ g : Poincare, ∀ x : FockSpace,
           U_phys_act g (W_in x) = W_in (U_fock_act g x) ∧
           U_phys_act g (W_out x) = W_out (U_fock_act g x))) ∧
       measureSupport (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) = Set.Ici (2 * m) ∧
       (∀ M : ℝ, (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) {M} = 0)) :=
  Proofs.sec5_ibp_and_swap_wick_to_haag_ruelle_scattering_proof

/-- Section 5.3 (standalone): Given any nonnegative spin spectral mass measure `σ` with
`σ (Set.Iio m) = 0` (`m > 0`) and `IntegrableOn (yukawaKernel 1) (Set.Ici m) σ`, and any
measurable nonnegative squared test-transform weight `W : ℝ → (ℝ × ℝ) → ℝ` integrable on
`σ.prod volume`, constructs the concrete joint energy–mass spectral measure
`μ_lin = Measure.map (fun (λ, p) => (√(λ² + p₁² + p₂²), λ)) ((σ.prod volume).withDensity (ENNReal.ofReal ∘ W))`
and proves `IsFiniteMeasure μ_lin`, `∀ᵐ q ∂μ_lin, q.2 ≤ q.1`,
`Measure.map Prod.snd μ_lin ≪ σ` (discharging `linSpecMeasure_finite`, `linSpecMeasure_energy_ge_mass`,
and `linSpecMeasure_mass_ac`), together with the exact Laplace-pairing evaluation
`∫ q, exp(-t q.1) ∂μ_lin = ∫ x, exp(-t √(x.1² + x.2.1² + x.2.2²)) * W x.1 x.2 ∂(σ × dp)` for all
`t ≥ 0` (positive spectral representation and Lorentz disintegration are not part of this theorem). -/
theorem sec5_linear_energy_mass_marginal_ac_from_shell_weight
    (σ : MeasureTheory.Measure ℝ) (m : ℝ) (hm : 0 < m)
    (hbelow : σ (Set.Iio m) = 0)
    (hint : MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici m) σ)
    (W : ℝ → (ℝ × ℝ) → ℝ)
    (hW_meas : Measurable (fun x : ℝ × (ℝ × ℝ) => W x.1 x.2))
    (hW_nn : ∀ lam p, 0 ≤ W lam p)
    (hW_int : MeasureTheory.Integrable (fun x : ℝ × (ℝ × ℝ) => W x.1 x.2)
      (σ.prod MeasureTheory.volume)) :
    let κ : MeasureTheory.Measure (ℝ × (ℝ × ℝ)) :=
      (σ.prod MeasureTheory.volume).withDensity (fun x => ENNReal.ofReal (W x.1 x.2))
    let shellMap : ℝ × (ℝ × ℝ) → ℝ × ℝ :=
      fun x => (Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2), x.1)
    let μ_lin : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.Measure.map shellMap κ
    MeasureTheory.IsFiniteMeasure μ_lin ∧
    (∀ᵐ q : ℝ × ℝ ∂μ_lin, q.2 ≤ q.1) ∧
    MeasureTheory.Measure.AbsolutelyContinuous (MeasureTheory.Measure.map Prod.snd μ_lin) σ ∧
    (∀ t : ℝ, 0 ≤ t →
      (∫ q : ℝ × ℝ, Real.exp (-t * q.1) ∂μ_lin) =
        ∫ x : ℝ × (ℝ × ℝ),
          Real.exp (-t * Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * W x.1 x.2
            ∂(σ.prod MeasureTheory.volume)) :=
  Proofs.sec5_linear_energy_mass_marginal_ac_from_shell_weight_proof
    σ m hm hbelow hint W hW_meas hW_nn hW_int

/-! ### Section 4 (torus spectrum) (#110): Finite-Cube Reindexing & Huang Cor. 14.10 Ratio Discharge -/

/-- Section 4 (torus spectrum) (`#110`, `PROVED GIVEN ExteriorComparisonSystem` + finite-cube
reference matches and supplied reference-model ratio intended for finite free `4 R`-cubes):
1. Standalone finite-Ising local-specification conditional-expectation reindexing invariance.
2. Standalone conversion from a supplied joint/product ratio to uniform conditional bounds and
 `pinnedPrefixModel` pinned-boundary invariance.
3. Direct discharge of `#103`'s `h_local_mid_small` (with `M_bd = c_hi / c_lo ≥ 1`, deriving
 conditional and transported bounds from a supplied reference-model ratio via Clause 1; Huang
 Cor. 14.10 and the free-cube construction remain inputs) and `hlocal_dlr`. -/
theorem sec4_finite_cube_reindexing_and_huang_ratio_discharge
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (hm : 0 < m)
    (E : ∀ ν : ℝ, 0 < ν → ν < m → ExteriorComparisonSystem reg seq)
    (hE_ν : ∀ ν (h1 : 0 < ν) (h2 : ν < m), (E ν h1 h2).ν = ν)
    -- Huang Cor. 14.10 uniform ratio constants on the concrete `4 R`-cubes with same prefix pins
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi)
    -- Section 4 (torus spectrum) Part A (`#104`): reindexing match to bulk-matched reference cubes + Huang Cor. 14.10
    (k_loc w_loc : ℕ)
    (h_mid_reindex_and_huang :
      ∀ (h1 : 0 < m / 2) (h2 : m / 2 < m),
        let E_half := E (m / 2) h1 h2
        ∀ (K w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          1 ≤ K → w_loc ≤ w → k_loc ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          16 ≤ lw →
          let d : ℝ := (lw : ℝ) / 8
          ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → 2 * lw ≤ t →
            letI : NeZero (w1 * seq.R k) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
            letI : NeZero (w2 * seq.R k) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
            letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
            let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            let R := seq.R k
            let m1 : ℕ := (R * lw) / 2
            let m2 : ℕ := R * lw + (t * R - R * lw) / 2
            let r_s : ℕ := 4 * R
            let r_L : ℕ := (lw * R + 7) / 8
            let A_pat : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a =>
              let ij := finProdFinEquiv.symm a
              Finset.univ.filter (fun x => x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
            let L_pat : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R) := fun b =>
              let sb := finProdFinEquiv.symm b
              let ij := finProdFinEquiv.symm sb.2
              let mz := if sb.1.1 = 0 then m1 else m2
              Finset.univ.filter (fun x => x.2.2.val = mz ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
            let Int_L : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R) := fun b =>
              let sb := finProdFinEquiv.symm b
              let ij := finProdFinEquiv.symm sb.2
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              let cz : ZMod (t * R) := (((if sb.1.1 = 0 then m1 else m2) : ℕ) : ZMod (t * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val < r_L ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val < r_L ∧
                min (x.2.2 - cz).val (cz - x.2.2).val < r_L)
            let S_L : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R) := fun b =>
              let sb := finProdFinEquiv.symm b
              let ij := finProdFinEquiv.symm sb.2
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              let cz : ZMod (t * R) := (((if sb.1.1 = 0 then m1 else m2) : ℕ) : ZMod (t * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val ≤ r_L ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val ≤ r_L ∧
                min (x.2.2 - cz).val (cz - x.2.2).val ≤ r_L ∧
                ¬(min (x.1 - c1).val (c1 - x.1).val < r_L ∧
                  min (x.2.1 - c2).val (c2 - x.2.1).val < r_L ∧
                  min (x.2.2 - cz).val (cz - x.2.2).val < r_L))
            let Int_s : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a =>
              let ij := finProdFinEquiv.symm a
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val < r_s ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
                min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s)
            let S_s : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a =>
              let ij := finProdFinEquiv.symm a
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val ≤ r_s ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val ≤ r_s ∧
                min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ r_s ∧
                ¬(min (x.1 - c1).val (c1 - x.1).val < r_s ∧
                  min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
                  min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s))
            -- (A) Bulk Gibbs local specification matched to a reference cube `(V_ref, M_ref)` reindexed to `(Int_L b, S_L b)`
            (∀ b : Fin (2 * (w1 * w2)),
              ∃ (V_ref : Type) (_ : Fintype V_ref) (_ : DecidableEq V_ref)
                (M_ref : FiniteIsingModel V_ref)
                (Int_ref Bd_ref U_ref : Finset V_ref)
                (eInt : Int_L b ≃ Int_ref) (eBd : S_L b ≃ Bd_ref)
                (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
                (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
                (D_L : BIdx → Set (E_half.Ω k)),
                U_ref ⊆ Int_ref ∧ Disjoint Int_ref Bd_ref ∧
                (∀ x ∈ Int_ref, ∀ y : V_ref, y ∉ Int_ref ∪ Bd_ref → M_ref.J x y = 0) ∧
                (∀ x y : Int_L b, Mbox.J x.1 y.1 = M_ref.J (eInt x).1 (eInt y).1) ∧
                (∀ (x : Int_L b) (y : S_L b), Mbox.J x.1 y.1 = M_ref.J (eInt x).1 (eBd y).1) ∧
                (∀ x : Int_L b, Mbox.h x.1 = M_ref.h (eInt x).1) ∧
                (∀ x : Int_L b, x.1 ∈ L_pat b ↔ (eInt x).1 ∈ U_ref) ∧
                (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                  0 < (E_half.prob k (A_L u)).toReal) ∧
                (∀ idx : BIdx,
                  @MeasurableSet (E_half.Ω k)
                    (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                  0 < (E_half.prob k (D_L idx)).toReal) ∧
                (∀ (u : Bool) (b_ref : SpinConfig Bd_ref),
                  ∃ idx : BIdx,
                    M_ref.condExpect Bd_ref b_ref
                      (fun σ => if ∀ v : U_ref, σ v.1 = u then (1 : ℝ) else 0) =
                    (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                      (E_half.prob k (D_L idx)).toReal)) ∧
            -- (B) Huang Cor. 14.10 ratio bound strictly on a finite reference `4 R`-cube `M_s`
            -- (free subgraph of `ℤ³` with the same interior prefix pins `C_a`, NOT the periodic torus),
            -- transported to `M_a` via Clause 1 (`finiteIsing_condExpect_assign_reindex`)
            (∀ (i : SpinConfig (torusBoxRow0 w1 w2 t R)) (a : Fin (w1 * w2))
               (hA_union : Finset.univ.biUnion A_pat = torusBoxRow0 w1 w2 t R),
              let C_a := prefixSubset A_pat a.1
              let τ_a := restrictToPrefix A_pat hA_union i a.1
              let M_a := pinnedPrefixModel Mbox C_a τ_a
              let D_a := A_pat a
              let τD := restrictToPatch A_pat hA_union i a
              ∃ (V_s : Type) (_ : Fintype V_s) (_ : DecidableEq V_s)
                (M_s : FiniteIsingModel V_s)
                (Int_s_ref Bd_s_ref D_s_ref : Finset V_s)
                (eInt_s : Int_s a ≃ Int_s_ref) (eBd_s : S_s a ≃ Bd_s_ref)
                (τD_ref : SpinConfig D_s_ref),
                D_s_ref ⊆ Int_s_ref ∧ Disjoint Int_s_ref Bd_s_ref ∧
                (∀ x ∈ Int_s_ref, ∀ y : V_s, y ∉ Int_s_ref ∪ Bd_s_ref → M_s.J x y = 0) ∧
                (∀ x y : Int_s a, M_a.J x.1 y.1 = M_s.J (eInt_s x).1 (eInt_s y).1) ∧
                (∀ (x : Int_s a) (y : S_s a), M_a.J x.1 y.1 = M_s.J (eInt_s x).1 (eBd_s y).1) ∧
                (∀ x : Int_s a, M_a.h x.1 = M_s.h (eInt_s x).1) ∧
                (∀ x : Int_s a, x.1 ∈ D_a ↔ (eInt_s x).1 ∈ D_s_ref) ∧
                (∀ (x : Int_s a) (hx₁ : x.1 ∈ D_a) (hx₂ : (eInt_s x).1 ∈ D_s_ref),
                  τD ⟨x.1, hx₁⟩ = τD_ref ⟨(eInt_s x).1, hx₂⟩) ∧
                ∀ b_ref : SpinConfig Bd_s_ref,
                  c_lo * (∑ σ ∈ pinConfigs D_s_ref τD_ref, M_s.prob σ) *
                      (∑ σ ∈ pinConfigs Bd_s_ref b_ref, M_s.prob σ) ≤
                    M_s.jointMarginalProb D_s_ref Bd_s_ref τD_ref b_ref ∧
                  M_s.jointMarginalProb D_s_ref Bd_s_ref τD_ref b_ref ≤
                    c_hi * (∑ σ ∈ pinConfigs D_s_ref τD_ref, M_s.prob σ) *
                      (∑ σ ∈ pinConfigs Bd_s_ref b_ref, M_s.prob σ)))
    -- Section 4 (torus spectrum) Part B (`#105`): finite-cube reindexing match to bulk Gibbs on square-torus cubes
    (h_square_reindex :
      ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < m),
        ∃ k_pat w_pat : ℕ,
          ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → max w_pat 8 ≤ w →
            letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
            let R : ℕ := seq.R k
            let l : ℕ := w / 4
            let d : ℝ := (l : ℝ) - 1
            let rad : ℕ := (l - 1) * R
            let RefBd : Finset (Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)) :=
              Finset.univ.filter (fun u =>
                u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨
                u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
                u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
            ∃ (V_ref : Type) (_ : Fintype V_ref) (_ : DecidableEq V_ref)
              (M_ref : FiniteIsingModel V_ref)
              (Int_ref Bd_ref U_ref : Finset V_ref)
              (eBd_ref : RefBd ≃ Bd_ref)
              (g_p : Fin (w * w) → (E ν hν0 hνm).Geom k d)
              (A_p : Fin (w * w) → Bool → Set ((E ν hν0 hνm).Ω k))
              (D_p : Fin (w * w) → SpinConfig RefBd → Set ((E ν hν0 hνm).Ω k))
              (t0 : ℕ),
              U_ref ⊆ Int_ref ∧ Disjoint Int_ref Bd_ref ∧
              (∀ x ∈ Int_ref, ∀ y : V_ref, y ∉ Int_ref ∪ Bd_ref → M_ref.J x y = 0) ∧
              (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                      0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
              (∀ j b_ref, @MeasurableSet ((E ν hν0 hνm).Ω k)
                  (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j)))
                  (D_p j b_ref) ∧
                  0 < ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal ∧
                  0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b_ref)).toReal ∧
                  0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b_ref)).toReal) ∧
              (∀ j e (b_ref : SpinConfig RefBd),
                M_ref.condExpect Bd_ref (fun v => b_ref (eBd_ref.symm v))
                  (fun σ => if ∀ v : U_ref, σ v.1 = e then (1 : ℝ) else 0) =
                ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j b_ref)).toReal /
                  ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal) ∧
              ∀ (t : ℕ) (ht : 1 ≤ t), max t0 (2 * l) ≤ t →
                letI : NeZero (t * R) := neZero_mul_of_ge ht (seq.R_ge_three k)
                let Mbox := torusBoxModel w w t R hw hw ht (seq.R_ge_three k)
                  (seq.β k) (seq.h k) (seq.β_pos k).le
                ∀ (j : Fin (w * w)),
                  let ij := finProdFinEquiv.symm j
                  let U_j : Finset (TorusBox w w t R) :=
                    Finset.univ.filter (fun x =>
                      x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
                  let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
                  let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
                  let Int_j : Finset (TorusBox w w t R) :=
                    Finset.univ.filter (fun x =>
                      min (x.1 - c1).val (c1 - x.1).val < rad ∧
                      min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
                      min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad)
                  let Bd_j : Finset (TorusBox w w t R) :=
                    Finset.univ.filter (fun x =>
                      min (x.1 - c1).val (c1 - x.1).val ≤ rad ∧
                      min (x.2.1 - c2).val (c2 - x.2.1).val ≤ rad ∧
                      min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ rad ∧
                      ¬(min (x.1 - c1).val (c1 - x.1).val < rad ∧
                        min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
                        min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad))
                  ∀ (hembed : ∀ u : RefBd,
                      (c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                       c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                       (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))) ∈ Bd_j),
                    ∃ (eInt : Int_j ≃ Int_ref) (eBd : Bd_j ≃ Bd_ref),
                      (∀ u : RefBd,
                        eBd ⟨(c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                              c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                              (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))), hembed u⟩ =
                          eBd_ref u) ∧
                      (∀ x y : Int_j, Mbox.J x.1 y.1 = M_ref.J (eInt x).1 (eInt y).1) ∧
                      (∀ (x : Int_j) (y : Bd_j), Mbox.J x.1 y.1 = M_ref.J (eInt x).1 (eBd y).1) ∧
                      (∀ x : Int_j, Mbox.h x.1 = M_ref.h (eInt x).1) ∧
                      (∀ x : Int_j, x.1 ∈ U_j ↔ (eInt x).1 ∈ U_ref)) :
    -- Clause 1: Standalone finite-Ising local-specification reindexing invariance
    (∀ {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
      (M₁ : FiniteIsingModel V₁) (M₂ : FiniteIsingModel V₂)
      (Int₁ Bd₁ : Finset V₁) (Int₂ Bd₂ : Finset V₂),
      Disjoint Int₁ Bd₁ → Disjoint Int₂ Bd₂ →
      (∀ x ∈ Int₁, ∀ y : V₁, y ∉ Int₁ ∪ Bd₁ → M₁.J x y = 0) →
      (∀ x ∈ Int₂, ∀ y : V₂, y ∉ Int₂ ∪ Bd₂ → M₂.J x y = 0) →
      ∀ (eInt : Int₁ ≃ Int₂) (eBd : Bd₁ ≃ Bd₂),
        (∀ x y : Int₁, M₁.J x.1 y.1 = M₂.J (eInt x).1 (eInt y).1) →
        (∀ (x : Int₁) (y : Bd₁), M₁.J x.1 y.1 = M₂.J (eInt x).1 (eBd y).1) →
        (∀ x : Int₁, M₁.h x.1 = M₂.h (eInt x).1) →
        ∀ (b₂ : SpinConfig Bd₂) (f₁ : SpinConfig V₁ → ℝ) (f₂ : SpinConfig V₂ → ℝ)
          (f₁_loc : SpinConfig Int₁ → ℝ) (f₂_loc : SpinConfig Int₂ → ℝ),
          (∀ σ : SpinConfig V₁, f₁ σ = f₁_loc (fun v => σ v.1)) →
          (∀ σ : SpinConfig V₂, f₂ σ = f₂_loc (fun v => σ v.1)) →
          (∀ τ₂ : SpinConfig Int₂, f₁_loc (fun v => τ₂ (eInt v)) = f₂_loc τ₂) →
          M₁.condExpect Bd₁ (fun v => b₂ (eBd v)) f₁ = M₂.condExpect Bd₂ b₂ f₂) ∧
    -- Clause 2: Standalone conversion from supplied ratio + pinnedPrefixModel pinned-boundary invariance
    ((∀ {V : Type} [Fintype V] [DecidableEq V]
        (M : FiniteIsingModel V) (D S : Finset V) (τD : SpinConfig D)
        (a_lo a_hi : ℝ), 0 < a_lo → a_lo ≤ a_hi →
        (∀ b : SpinConfig S,
          a_lo * (∑ σ ∈ pinConfigs D τD, M.prob σ) * (∑ σ ∈ pinConfigs S b, M.prob σ) ≤
            M.jointMarginalProb D S τD b ∧
          M.jointMarginalProb D S τD b ≤
            a_hi * (∑ σ ∈ pinConfigs D τD, M.prob σ) * (∑ σ ∈ pinConfigs S b, M.prob σ)) →
        ∃ m_s : ℝ, 0 < m_s ∧ 1 ≤ a_hi / a_lo ∧
          ∀ b : SpinConfig S,
            m_s ≤ M.condExpect S b (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) ∧
            M.condExpect S b (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) ≤
              (a_hi / a_lo) * m_s) ∧
      (∀ {V : Type} [Fintype V] [DecidableEq V]
        (M : FiniteIsingModel V) (C S : Finset V) (τ : SpinConfig C)
        (b₁ b₂ : SpinConfig S),
        (∀ v : S, v.1 ∉ C → b₁ v = b₂ v) →
        ∀ f : SpinConfig V → ℝ,
          (∀ σ₁ σ₂ : SpinConfig V, (∀ x : V, x ∉ C → σ₁ x = σ₂ x) → f σ₁ = f σ₂) →
          (pinnedPrefixModel M C τ).condExpect S b₁ f =
          (pinnedPrefixModel M C τ).condExpect S b₂ f)) ∧
    -- Clause 3A: Direct discharge of `#103`'s `h_local_mid_small` (with `M_bd = c_hi / c_lo ≥ 1`)
    (1 ≤ c_hi / c_lo ∧
      ∀ (h1 : 0 < m / 2) (h2 : m / 2 < m),
        let E_half := E (m / 2) h1 h2
        ∀ (K w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          1 ≤ K → w_loc ≤ w → k_loc ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          16 ≤ lw →
          let d : ℝ := (lw : ℝ) / 8
          ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → 2 * lw ≤ t →
            letI : NeZero (w1 * seq.R k) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
            letI : NeZero (w2 * seq.R k) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
            letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
            let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            let A := torusBoxRow0 w1 w2 t (seq.R k)
            let L := torusBoxMidLayers w1 w2 t (seq.R k) (seq.R k * lw)
            let B := torusBoxRowAt w1 w2 t (seq.R k) (seq.R k * lw)
            ∃ (p q : ℕ) (_ : 1 ≤ p) (A_pat : Fin p → Finset (TorusBox w1 w2 t (seq.R k)))
              (L_pat : Fin q → Finset (TorusBox w1 w2 t (seq.R k))),
              (p : ℝ) ≤ 4 * (w : ℝ) ^ 2 ∧ (q : ℝ) ≤ 8 * (w : ℝ) ^ 2 ∧
              (∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) ∧
              (∃ hA_union : Finset.univ.biUnion A_pat = A,
                (∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
                Finset.univ.biUnion L_pat = L ∧
                (∀ b : Fin q,
                  ∃ (Int_L S_L : Finset (TorusBox w1 w2 t (seq.R k)))
                    (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
                    (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
                    (D_L : BIdx → Set (E_half.Ω k)),
                    L_pat b ⊆ Int_L ∧ Disjoint Int_L S_L ∧
                    Disjoint Int_L A ∧ Disjoint S_L A ∧
                    Disjoint Int_L B ∧ Disjoint S_L B ∧
                    (∀ x ∈ Int_L, ∀ y : TorusBox w1 w2 t (seq.R k),
                      y ∉ Int_L ∪ S_L → Mbox.J x y = 0) ∧
                    (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                      0 < (E_half.prob k (A_L u)).toReal) ∧
                    (∀ idx : BIdx,
                      @MeasurableSet (E_half.Ω k)
                        (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                      0 < (E_half.prob k (D_L idx)).toReal) ∧
                    (∀ (u : Bool) (b_cfg : SpinConfig S_L),
                      ∃ idx : BIdx,
                        Mbox.condExpect S_L b_cfg
                          (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0) =
                        (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                          (E_half.prob k (D_L idx)).toReal)) ∧
                (∀ (i : SpinConfig A) (a : Fin p),
                  let C_a := prefixSubset A_pat a.1
                  let τ_a := restrictToPrefix A_pat hA_union i a.1
                  let M_a := pinnedPrefixModel Mbox C_a τ_a
                  let D_a := A_pat a
                  let τD := restrictToPatch A_pat hA_union i a
                  ∃ (Int_s S_s : Finset (TorusBox w1 w2 t (seq.R k))) (m_s : ℝ),
                    0 < m_s ∧ D_a ⊆ Int_s ∧ Disjoint Int_s S_s ∧
                    Disjoint Int_s L ∧ Disjoint S_s L ∧
                    (∀ x ∈ Int_s, ∀ y : TorusBox w1 w2 t (seq.R k),
                      y ∉ Int_s ∪ S_s → M_a.J x y = 0) ∧
                    (∀ b_cfg : SpinConfig S_s,
                      m_s ≤ M_a.condExpect S_s b_cfg
                        (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ∧
                      M_a.condExpect S_s b_cfg
                        (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ≤
                        (c_hi / c_lo) * m_s)))) ∧
    -- Clause 3B: Direct discharge of `#103`'s `hlocal_dlr`
    (∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < m),
      ∃ C_pat : ℝ, ∃ k_pat w_pat : ℕ, 0 < C_pat ∧
        ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → w_pat ≤ w →
          letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
          let l : ℕ := w / 4
          let d : ℝ := (l : ℝ) - 1
          ∃ (p : ℕ) (g_p : Fin p → (E ν hν0 hνm).Geom k d)
            (A_p : Fin p → Bool → Set ((E ν hν0 hνm).Ω k))
            (BIdx : Fin p → Type) (_ : ∀ j, Fintype (BIdx j)) (_ : ∀ j, Nonempty (BIdx j))
            (D_p : ∀ j, BIdx j → Set ((E ν hν0 hνm).Ω k)) (t0 : ℕ),
            (p : ℝ) ≤ C_pat * (w : ℝ) ^ 2 ∧
            (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
            (∀ j b, @MeasurableSet ((E ν hν0 hνm).Ω k)
                (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j))) (D_p j b) ∧
                0 < ((E ν hν0 hνm).prob k (D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b)).toReal) ∧
            ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t →
              letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
              let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k)
                (seq.β k) (seq.h k) (seq.β_pos k).le
              ∃ (U Int Bd : Fin p → Finset (TorusBox w w t (seq.R k))),
                (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
                Finset.univ.biUnion U = torusBoxRow0 w w t (seq.R k) ∧
                ∀ j : Fin p,
                  U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
                  Disjoint (Int j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  Disjoint (Bd j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  (∀ x ∈ Int j, ∀ y : TorusBox w w t (seq.R k), y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
                  ∀ (e : Bool) (b : SpinConfig (Bd j)),
                    ∃ idx : BIdx j,
                      Mbox.condExpect (Bd j) b
                        (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) =
                      ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j idx)).toReal /
                        ((E ν hν0 hνm).prob k (D_p j idx)).toReal) :=
  Proofs.sec4_finite_cube_reindexing_and_huang_ratio_discharge_proof m hm E hE_ν c_lo c_hi hc_lo hcle k_loc w_loc h_mid_reindex_and_huang h_square_reindex

/-! ### Section 5.1 (#111): Smooth Slab Partition, L^4 Cap & Compact-Test Transfer -/

/-- Section 5.1 (`#111`, `PROVED GIVEN BulkScalingSystem` + `L⁴` compact-test
approximation, common linear field `Φ`, `#85` `(5.1)` kernel proxy bound, and ordered Euclidean Wick):
1. Standalone `C^∞` smooth time-slab partition of unity via `Real.smoothTransition` (`∑ χ_a = 1`
 on `[t_min, t_max]`, width `2 δ`, disjoint for `|a - b| > 2`).
2. Standalone `L⁴` compact-test 1st-4th moment transfer via Cauchy-Schwarz.
3. Direct discharge of `#103`'s `hcompact_approx`, `hordered_wick` (deriving all four shifted
 slab-sum moment identities from `∑ χ_a g = g` and linearity of `Φ`), `gaussian_transfer`, and
 `¬ IsGaussianWightman W` via `#98`. -/
theorem sec5_slab_partition_L4_cap_and_compact_transfer_discharge
    {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    (bulk : BulkScalingSystem reg seq PhysSpace)
    (IsOSReconstructionOf : ReconstructedWightmanData bulk.Test PhysSpace → bulk.LimitLaw → Prop)
    (IsGaussianWightman : ReconstructedWightmanData bulk.Test PhysSpace → Prop)
    (IsCompactTest : bulk.Test → Prop)
    -- `L⁴` compact-test approximation on a probability realization of each limit law `X`
    (hcompact_L4 :
      ∀ (X : bulk.LimitLaw) (f : bulk.Test),
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
          (g : ℕ → bulk.Test) (A : ℕ → Ω → ℝ) (B : Ω → ℝ),
          μ Set.univ = 1 ∧
          (∀ n : ℕ, IsCompactTest (g n)) ∧
          (∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (A n) μ) ∧
          MeasureTheory.AEStronglyMeasurable B μ ∧
          (∀ n : ℕ, MeasureTheory.Integrable (fun ω => (A n ω) ^ 4) μ) ∧
          MeasureTheory.Integrable (fun ω => (B ω) ^ 4) μ ∧
          (∀ n : ℕ,
            bulk.lawMom X 1 (fun _ => g n) = ∫ ω, A n ω ∂μ ∧
            bulk.lawMom X 2 (fun _ => g n) = ∫ ω, (A n ω) ^ 2 ∂μ ∧
            bulk.lawMom X 3 (fun _ => g n) = ∫ ω, (A n ω) ^ 3 ∂μ ∧
            bulk.lawMom X 4 (fun _ => g n) = ∫ ω, (A n ω) ^ 4 ∂μ) ∧
          (bulk.lawMom X 1 (fun _ => f) = ∫ ω, B ω ∂μ ∧
           bulk.lawMom X 2 (fun _ => f) = ∫ ω, (B ω) ^ 2 ∂μ ∧
           bulk.lawMom X 3 (fun _ => f) = ∫ ω, (B ω) ^ 3 ∂μ ∧
           bulk.lawMom X 4 (fun _ => f) = ∫ ω, (B ω) ^ 4 ∂μ) ∧
          Filter.Tendsto (fun n => ∫ ω, (A n ω - B ω) ^ 4 ∂μ) Filter.atTop (nhds 0))
    -- Common linear field `Φ` + `#85` `(5.1)` kernel proxy bound + ordered Euclidean Wick (`LIBRARY`)
    (hslab_proxy_and_wick :
      ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → IsGaussianWightman W →
        ∀ g : bulk.Test, IsCompactTest g →
          ∃ (t_min t_max R Δ C_G M_g C_2 : ℝ)
            (g_fn : ℝ × (ℝ × ℝ) → ℝ)
            (G : (ℝ × (ℝ × ℝ)) → (ℝ × (ℝ × ℝ)) → ℝ)
            (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
            (Φ : (ℝ × (ℝ × ℝ) → ℝ) → Ω → ℝ),
            t_min < t_max ∧ 0 < R ∧ 0 < Δ ∧ Δ < 1 ∧ 0 ≤ C_G ∧ 0 ≤ M_g ∧ 0 ≤ C_2 ∧
            μ Set.univ = 1 ∧
            (∀ p, p ∈ Set.Icc t_min t_max ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) →
              |g_fn p| ≤ M_g) ∧
            (∀ p, p ∉ Set.Icc t_min t_max ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) →
              g_fn p = 0) ∧
            -- Common field `Φ` realizes `g`'s first 4 moments
            (bulk.lawMom X 1 (fun _ => g) = ∫ ω, Φ g_fn ω ∂μ ∧
             bulk.lawMom X 2 (fun _ => g) = ∫ ω, (Φ g_fn ω) ^ 2 ∂μ ∧
             bulk.lawMom X 3 (fun _ => g) = ∫ ω, (Φ g_fn ω) ^ 3 ∂μ ∧
             bulk.lawMom X 4 (fun _ => g) = ∫ ω, (Φ g_fn ω) ^ 4 ∂μ) ∧
            -- On each smooth slab decomposition of width `2 δ` (`0 < δ ≤ 1`):
            ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
              let N : ℕ := Nat.ceil ((t_max - t_min) / δ)
              let M : ℕ := N + 1
              let χ : Fin M → ℝ → ℝ := fun a t =>
                Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ) + 1) -
                Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ))
              let g_slab : Fin M → ℝ × (ℝ × ℝ) → ℝ := fun a p => χ a p.1 * g_fn p
              let S_a : Fin M → Set (ℝ × (ℝ × ℝ)) := fun a =>
                Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ) ×ˢ
                  (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
              let Y : Fin M → Ω → ℝ := fun a ω => Φ (g_slab a) ω - ∫ ω', Φ (g_slab a) ω' ∂μ
              -- Linearity of `Φ` on the finite smooth slab sum & slab `L⁴` integrability
              (∀ ω : Ω, Φ (fun p => ∑ a : Fin M, g_slab a p) ω = ∑ a : Fin M, Φ (g_slab a) ω) ∧
              (∀ a : Fin M, MeasureTheory.AEStronglyMeasurable (Φ (g_slab a)) μ) ∧
              (∀ a : Fin M, MeasureTheory.Integrable (fun ω => (Φ (g_slab a) ω) ^ 4) μ) ∧
              -- Kernel measurability & dominance on each smooth slab `S_a` for `#85`
              (∀ a : Fin M,
                (∀ q ∈ S_a a, MeasureTheory.AEStronglyMeasurable
                  (fun p => |g_slab a p| * |g_slab a q| * G p q)
                  (MeasureTheory.volume.restrict (S_a a))) ∧
                (∀ q ∈ S_a a, ∀ p ∈ S_a a, 0 ≤ G p q) ∧
                (∀ q ∈ S_a a, ∀ p ∈ S_a a, p.2.1 ≠ q.2.1 → p.2.2 ≠ q.2.2 →
                  G p q ≤ C_G * ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2) ^ (-Δ)) ∧
                MeasureTheory.AEStronglyMeasurable
                  (fun q => ∫ p in S_a a, |g_slab a p| * |g_slab a q| * G p q)
                  (MeasureTheory.volume.restrict (S_a a)) ∧
                -- Eq. `(5.1)` centered slab 4th-moment proxy bound on `Y a`
                (∫ ω, (Y a ω) ^ 4 ∂μ) ≤
                  C_2 * (∫ q in S_a a, ∫ p in S_a a, |g_slab a p| * |g_slab a q| * G p q) ^ 2) ∧
              -- `LIBRARY`: ordered Euclidean Wick on strictly time-separated smooth slabs (`|α u - α v| > 2`)
              (∀ α : Fin 4 → Fin M,
                (∀ u v : Fin 4, u ≠ v →
                  Disjoint (Set.Icc (t_min + (((α u).1 : ℝ) - 1) * δ)
                                    (t_min + (((α u).1 : ℝ) + 1) * δ))
                           (Set.Icc (t_min + (((α v).1 : ℝ) - 1) * δ)
                                    (t_min + (((α v).1 : ℝ) + 1) * δ))) →
                (∫ ω, Y (α 0) ω * Y (α 1) ω * Y (α 2) ω * Y (α 3) ω ∂μ) =
                  (∫ ω, Y (α 0) ω * Y (α 1) ω ∂μ) * (∫ ω, Y (α 2) ω * Y (α 3) ω ∂μ) +
                  (∫ ω, Y (α 0) ω * Y (α 2) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 3) ω ∂μ) +
                  (∫ ω, Y (α 0) ω * Y (α 3) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 2) ω ∂μ))) :
    -- Clause 1: Standalone `C^∞` smooth time-slab partition of unity
    (∀ (t_min t_max δ : ℝ), t_min < t_max → 0 < δ →
      let N : ℕ := Nat.ceil ((t_max - t_min) / δ)
      let M : ℕ := N + 1
      let χ : Fin M → ℝ → ℝ := fun a t =>
        Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ) + 1) -
        Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ))
      1 ≤ N ∧
      (M : ℝ) * δ ≤ (t_max - t_min) + 2 * δ ∧
      (∀ (a : Fin M) (n : ℕ∞), ContDiff ℝ n (χ a)) ∧
      (∀ a t, 0 ≤ χ a t ∧ χ a t ≤ 1) ∧
      (∀ a t, t ∉ Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ) →
        χ a t = 0) ∧
      (∀ a b : Fin M, (2 : ℤ) < |((a.1 : ℤ) - (b.1 : ℤ))| →
        Disjoint (Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ))
                 (Set.Icc (t_min + ((b.1 : ℝ) - 1) * δ) (t_min + ((b.1 : ℝ) + 1) * δ))) ∧
      (∀ t ∈ Set.Icc t_min t_max, (∑ a : Fin M, χ a t) = 1)) ∧
    -- Clause 2: Standalone `L⁴` compact-test 4-moment transfer
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
      μ Set.univ = 1 →
      ∀ (A : ℕ → Ω → ℝ) (B : Ω → ℝ),
        (∀ n, MeasureTheory.AEStronglyMeasurable (A n) μ) →
        MeasureTheory.AEStronglyMeasurable B μ →
        (∀ n, MeasureTheory.Integrable (fun ω => (A n ω) ^ 4) μ) →
        MeasureTheory.Integrable (fun ω => (B ω) ^ 4) μ →
        Filter.Tendsto (fun n => ∫ ω, (A n ω - B ω) ^ 4 ∂μ) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => ∫ ω, A n ω ∂μ) Filter.atTop (nhds (∫ ω, B ω ∂μ)) ∧
        Filter.Tendsto (fun n => ∫ ω, (A n ω) ^ 2 ∂μ) Filter.atTop (nhds (∫ ω, (B ω) ^ 2 ∂μ)) ∧
        Filter.Tendsto (fun n => ∫ ω, (A n ω) ^ 3 ∂μ) Filter.atTop (nhds (∫ ω, (B ω) ^ 3 ∂μ)) ∧
        Filter.Tendsto (fun n => ∫ ω, (A n ω) ^ 4 ∂μ) Filter.atTop (nhds (∫ ω, (B ω) ^ 4 ∂μ))) ∧
    -- Clause 3A: Direct discharge of `#98`/`#103`'s `hcompact_approx`
    (∀ (X : bulk.LimitLaw) (f : bulk.Test),
      ∃ g : ℕ → bulk.Test,
        (∀ n : ℕ, IsCompactTest (g n)) ∧
        Filter.Tendsto (fun n => bulk.lawMom X 1 (fun _ => g n)) Filter.atTop
          (nhds (bulk.lawMom X 1 (fun _ => f))) ∧
        Filter.Tendsto (fun n => bulk.lawMom X 2 (fun _ => g n)) Filter.atTop
          (nhds (bulk.lawMom X 2 (fun _ => f))) ∧
        Filter.Tendsto (fun n => bulk.lawMom X 3 (fun _ => g n)) Filter.atTop
          (nhds (bulk.lawMom X 3 (fun _ => f))) ∧
        Filter.Tendsto (fun n => bulk.lawMom X 4 (fun _ => g n)) Filter.atTop
          (nhds (bulk.lawMom X 4 (fun _ => f)))) ∧
    -- Clause 3B: Direct discharge of `#98`/`#103`'s `hordered_wick` (with `hmom_eq` DERIVED from `∑ χ = 1` + linearity!)
    (∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
      IsOSReconstructionOf W X → IsGaussianWightman W →
      ∀ g : bulk.Test, IsCompactTest g →
        ∃ (r : ℕ) (C T : ℝ), 0 ≤ C ∧ 0 ≤ T ∧
          ∀ δ0 : ℝ, 0 < δ0 →
            ∃ (δ : ℝ) (M : ℕ) (Ω : Type) (_ : MeasurableSpace Ω)
              (μ : MeasureTheory.Measure Ω) (Y : Fin M → Ω → ℝ),
              0 < δ ∧ δ ≤ δ0 ∧ (M : ℝ) * δ ≤ T ∧ μ Set.univ = 1 ∧
              (∀ a : Fin M, MeasureTheory.AEStronglyMeasurable (Y a) μ) ∧
              (∀ a : Fin M, MeasureTheory.Integrable (fun ω => (Y a ω) ^ 4) μ) ∧
              (∀ a : Fin M, (∫ ω, (Y a ω) ^ 4 ∂μ) ≤ C ^ 4 * δ ^ 4) ∧
              (let m1 := bulk.lawMom X 1 (fun _ => g)
               let S : Ω → ℝ := fun ω => ∑ a : Fin M, Y a ω
               bulk.lawMom X 1 (fun _ => g) = ∫ ω, (m1 + S ω) ∂μ ∧
               bulk.lawMom X 2 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 2 ∂μ ∧
               bulk.lawMom X 3 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 3 ∂μ ∧
               bulk.lawMom X 4 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 4 ∂μ) ∧
              (∀ α : Fin 4 → Fin M,
                (∀ u v : Fin 4, u ≠ v → (r : ℤ) < |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)|) →
                (∫ ω, Y (α 0) ω * Y (α 1) ω * Y (α 2) ω * Y (α 3) ω ∂μ) =
                  (∫ ω, Y (α 0) ω * Y (α 1) ω ∂μ) * (∫ ω, Y (α 2) ω * Y (α 3) ω ∂μ) +
                  (∫ ω, Y (α 0) ω * Y (α 2) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 3) ω ∂μ) +
                  (∫ ω, Y (α 0) ω * Y (α 3) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 2) ω ∂μ))) ∧
    -- Clause 3C: Direct discharge of `gaussian_transfer` & `¬ IsGaussianWightman W` via `#98`
    ((∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → IsGaussianWightman W →
        ∀ f : bulk.Test, bulk.fourthCumulantLaw X f = 0) ∧
      (∀ (X : bulk.LimitLaw),
        (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop
          (nhds (bulk.lawCharFn X f))) →
        ∀ (W : ReconstructedWightmanData bulk.Test PhysSpace),
          IsOSReconstructionOf W X → ¬ IsGaussianWightman W)) :=
  Proofs.sec5_slab_partition_L4_cap_and_compact_transfer_discharge_proof bulk IsOSReconstructionOf IsGaussianWightman IsCompactTest hcompact_L4 hslab_proxy_and_wick

/-! ### Section 4.2 (#112-#113): Concentric Cubes Geometry & Lemma 4.2 Discharge -/

/-- Section 4.2 (`STANDALONE`, zero external premises): Concrete three-concentric-cube
(`0.35 w / 0.40 w / 0.45 w`) geometry, unit-scale inner/middle cube partitions (`p ≤ w³`,
`q ≤ 6 w²`), ceiling-radius large cubes (`rad_L = (w * R + 39) / 40 ≥ (w / 40) * R`), small
`4 R`-cubes, exact finite-volume DLR conditional-law isomorphisms between
`torusBoxModel W₁ W₂ W₃ R` and `torusBoxModel w w w R`, and exact boundary-mixture expectation
decomposition over `B₀` for all `w ≥ 100`, `R ≥ 3`, `W₁, W₂, W₃ ≥ w` (all sets and patches bound
as concrete `let` definitions matching `sec4_concentric_cubes_to_cylinder_bulk_compare_system`). -/
theorem sec4_concentric_cubes_torus_box_geometry_and_dlr_iso
    (w W1 W2 W3 R : ℕ) (hw : 100 ≤ w) (hW1 : w ≤ W1) (hW2 : w ≤ W2) (hW3 : w ≤ W3) (hR : 3 ≤ R)
    (β h : ℝ) (hβ : 0 ≤ β) :
    let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
    let hW1' : 1 ≤ W1 := le_trans hw1 hW1
    let hW2' : 1 ≤ W2 := le_trans hw1 hW2
    let hW3' : 1 ≤ W3 := le_trans hw1 hW3
    letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
    letI : NeZero (W1 * R) := neZero_mul_of_ge hW1' hR
    letI : NeZero (W2 * R) := neZero_mul_of_ge hW2' hR
    letI : NeZero (W3 * R) := neZero_mul_of_ge hW3' hR
    let M0 := torusBoxModel w w w R hw1 hw1 hw1 hR β h hβ
    let M := torusBoxModel W1 W2 W3 R hW1' hW2' hW3' hR β h hβ
    let r_A : ℕ := (7 * w * R) / 20
    let r_L : ℕ := (8 * w * R) / 20
    let r_B : ℕ := (9 * w * R) / 20
    let rad_L : ℕ := (w * R + 39) / 40
    let rad_s : ℕ := 4 * R
    let s_A : ℕ := (2 * r_A) / R + 1
    let s_L : ℕ := (2 * r_L) / R + 1
    let p : ℕ := s_A * s_A * s_A
    let q : ℕ := 6 * (s_L * s_L)
    let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
      fun u =>
        (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
         ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
         ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
    let emb : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox W1 W2 W3 R :=
      fun u =>
        (((u.1.1 : ZMod (W1 * R)) - (r_B : ZMod (W1 * R))),
         ((u.2.1.1 : ZMod (W2 * R)) - (r_B : ZMod (W2 * R))),
         ((u.2.2.1 : ZMod (W3 * R)) - (r_B : ZMod (W3 * R))))
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
      max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
    let A : Finset (TorusBox W1 W2 W3 R) :=
      (Finset.univ.filter (fun u => centerDist u ≤ r_A)).image emb
    let Int_L_cube : Finset (TorusBox W1 W2 W3 R) :=
      (Finset.univ.filter (fun u => centerDist u < r_L)).image emb
    let L : Finset (TorusBox W1 W2 W3 R) :=
      (Finset.univ.filter (fun u => centerDist u = r_L)).image emb
    let Int_B_cube : Finset (TorusBox W1 W2 W3 R) :=
      (Finset.univ.filter (fun u => centerDist u < r_B)).image emb
    let B : Finset (TorusBox W1 W2 W3 R) :=
      (Finset.univ.filter (fun u => centerDist u = r_B)).image emb
    let A0 : Finset (TorusBox w w w R) :=
      (Finset.univ.filter (fun u => centerDist u ≤ r_A)).image emb0
    let B0 : Finset (TorusBox w w w R) :=
      (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
    let A_pat : Fin p → Finset (TorusBox W1 W2 W3 R) := fun a =>
      let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
      let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
      (Finset.univ.filter (fun u =>
        centerDist u ≤ r_A ∧
        (u.1.1 - (r_B - r_A)) / R = p1.1.1 ∧
        (u.2.1.1 - (r_B - r_A)) / R = p1.2.1 ∧
        (u.2.2.1 - (r_B - r_A)) / R = p12.2.1)).image emb
    let A_pat0 : Fin p → Finset (TorusBox w w w R) := fun a =>
      let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
      let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
      (Finset.univ.filter (fun u =>
        centerDist u ≤ r_A ∧
        (u.1.1 - (r_B - r_A)) / R = p1.1.1 ∧
        (u.2.1.1 - (r_B - r_A)) / R = p1.2.1 ∧
        (u.2.2.1 - (r_B - r_A)) / R = p12.2.1)).image emb0
    let L_pat : Fin q → Finset (TorusBox W1 W2 W3 R) := fun b =>
      let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
      let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
      let faceP : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → Prop := fun u =>
        if fb.1.1 = 0 then u.1.1 = r_B - r_L ∧ distNat u.2.1.1 r_B ≤ r_L ∧ distNat u.2.2.1 r_B ≤ r_L
        else if fb.1.1 = 1 then u.1.1 = r_B + r_L ∧ distNat u.2.1.1 r_B ≤ r_L ∧ distNat u.2.2.1 r_B ≤ r_L
        else if fb.1.1 = 2 then distNat u.1.1 r_B < r_L ∧ u.2.1.1 = r_B - r_L ∧ distNat u.2.2.1 r_B ≤ r_L
        else if fb.1.1 = 3 then distNat u.1.1 r_B < r_L ∧ u.2.1.1 = r_B + r_L ∧ distNat u.2.2.1 r_B ≤ r_L
        else if fb.1.1 = 4 then distNat u.1.1 r_B < r_L ∧ distNat u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B - r_L
        else distNat u.1.1 r_B < r_L ∧ distNat u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B + r_L
      let t1 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
        if fb.1.1 < 2 then u.2.1.1 else u.1.1
      let t2 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
        if fb.1.1 < 4 then u.2.2.1 else u.2.1.1
      (Finset.univ.filter (fun u =>
        faceP u ∧
        (t1 u - (r_B - r_L)) / R = ij.1.1 ∧
        (t2 u - (r_B - r_L)) / R = ij.2.1)).image emb
    let L_pat0 : Fin q → Finset (TorusBox w w w R) := fun b =>
      let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
      let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
      let faceP : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → Prop := fun u =>
        if fb.1.1 = 0 then u.1.1 = r_B - r_L ∧ distNat u.2.1.1 r_B ≤ r_L ∧ distNat u.2.2.1 r_B ≤ r_L
        else if fb.1.1 = 1 then u.1.1 = r_B + r_L ∧ distNat u.2.1.1 r_B ≤ r_L ∧ distNat u.2.2.1 r_B ≤ r_L
        else if fb.1.1 = 2 then distNat u.1.1 r_B < r_L ∧ u.2.1.1 = r_B - r_L ∧ distNat u.2.2.1 r_B ≤ r_L
        else if fb.1.1 = 3 then distNat u.1.1 r_B < r_L ∧ u.2.1.1 = r_B + r_L ∧ distNat u.2.2.1 r_B ≤ r_L
        else if fb.1.1 = 4 then distNat u.1.1 r_B < r_L ∧ distNat u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B - r_L
        else distNat u.1.1 r_B < r_L ∧ distNat u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B + r_L
      let t1 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
        if fb.1.1 < 2 then u.2.1.1 else u.1.1
      let t2 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
        if fb.1.1 < 4 then u.2.2.1 else u.2.1.1
      (Finset.univ.filter (fun u =>
        faceP u ∧
        (t1 u - (r_B - r_L)) / R = ij.1.1 ∧
        (t2 u - (r_B - r_L)) / R = ij.2.1)).image emb0
    let Int_L : Fin q → Finset (TorusBox W1 W2 W3 R) := fun b =>
      let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
      let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
      let c1 : ℕ := r_B - r_L + ij.1.1 * R
      let c2 : ℕ := r_B - r_L + ij.2.1 * R
      let cb : ℕ × ℕ × ℕ :=
        if fb.1.1 = 0 then (r_B - r_L, c1, c2)
        else if fb.1.1 = 1 then (r_B + r_L, c1, c2)
        else if fb.1.1 = 2 then (c1, r_B - r_L, c2)
        else if fb.1.1 = 3 then (c1, r_B + r_L, c2)
        else if fb.1.1 = 4 then (c1, c2, r_B - r_L)
        else (c1, c2, r_B + r_L)
      (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
        max (distNat u.1.1 cb.1) (max (distNat u.2.1.1 cb.2.1) (distNat u.2.2.1 cb.2.2)) < rad_L)).image emb
    let S_L : Fin q → Finset (TorusBox W1 W2 W3 R) := fun b =>
      let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
      let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
      let c1 : ℕ := r_B - r_L + ij.1.1 * R
      let c2 : ℕ := r_B - r_L + ij.2.1 * R
      let cb : ℕ × ℕ × ℕ :=
        if fb.1.1 = 0 then (r_B - r_L, c1, c2)
        else if fb.1.1 = 1 then (r_B + r_L, c1, c2)
        else if fb.1.1 = 2 then (c1, r_B - r_L, c2)
        else if fb.1.1 = 3 then (c1, r_B + r_L, c2)
        else if fb.1.1 = 4 then (c1, c2, r_B - r_L)
        else (c1, c2, r_B + r_L)
      (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
        max (distNat u.1.1 cb.1) (max (distNat u.2.1.1 cb.2.1) (distNat u.2.2.1 cb.2.2)) = rad_L)).image emb
    let S_L0 : Fin q → Finset (TorusBox w w w R) := fun b =>
      let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
      let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
      let c1 : ℕ := r_B - r_L + ij.1.1 * R
      let c2 : ℕ := r_B - r_L + ij.2.1 * R
      let cb : ℕ × ℕ × ℕ :=
        if fb.1.1 = 0 then (r_B - r_L, c1, c2)
        else if fb.1.1 = 1 then (r_B + r_L, c1, c2)
        else if fb.1.1 = 2 then (c1, r_B - r_L, c2)
        else if fb.1.1 = 3 then (c1, r_B + r_L, c2)
        else if fb.1.1 = 4 then (c1, c2, r_B - r_L)
        else (c1, c2, r_B + r_L)
      (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
        max (distNat u.1.1 cb.1) (max (distNat u.2.1.1 cb.2.1) (distNat u.2.2.1 cb.2.2)) = rad_L)).image emb0
    let Int_s : Fin p → Finset (TorusBox W1 W2 W3 R) := fun a =>
      let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
      let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
      let c1 : ℕ := r_B - r_A + p1.1.1 * R
      let c2 : ℕ := r_B - r_A + p1.2.1 * R
      let c3 : ℕ := r_B - r_A + p12.2.1 * R
      (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
        max (distNat u.1.1 c1) (max (distNat u.2.1.1 c2) (distNat u.2.2.1 c3)) < rad_s)).image emb
    let S_s : Fin p → Finset (TorusBox W1 W2 W3 R) := fun a =>
      let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
      let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
      let c1 : ℕ := r_B - r_A + p1.1.1 * R
      let c2 : ℕ := r_B - r_A + p1.2.1 * R
      let c3 : ℕ := r_B - r_A + p12.2.1 * R
      (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
        max (distNat u.1.1 c1) (max (distNat u.2.1.1 c2) (distNat u.2.2.1 c3)) = rad_s)).image emb
    let S_s0 : Fin p → Finset (TorusBox w w w R) := fun a =>
      let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
      let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
      let c1 : ℕ := r_B - r_A + p1.1.1 * R
      let c2 : ℕ := r_B - r_A + p1.2.1 * R
      let c3 : ℕ := r_B - r_A + p12.2.1 * R
      (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
        max (distNat u.1.1 c1) (max (distNat u.2.1.1 c2) (distNat u.2.2.1 c3)) = rad_s)).image emb0
    ((2 : ℝ) / 3 * (w : ℝ) * (R : ℝ) ≤ ((2 * r_A : ℕ) : ℝ) ∧
     ((w : ℝ) / 40) * (R : ℝ) ≤ (rad_L : ℝ) ∧
     1 ≤ p ∧ (p : ℝ) ≤ (w : ℝ) ^ 3 ∧ 1 ≤ q ∧ (q : ℝ) ≤ 6 * (w : ℝ) ^ 2) ∧
    (A ⊆ Int_L_cube ∧ Disjoint Int_L_cube L ∧ Int_L_cube ∪ L ⊆ Int_B_cube ∧
      Disjoint Int_B_cube B ∧ Disjoint A B ∧
      (∀ x ∈ Int_L_cube, ∀ y : TorusBox W1 W2 W3 R, y ∉ Int_L_cube ∪ L → M.J x y = 0) ∧
      (∀ x ∈ Int_B_cube, ∀ y : TorusBox W1 W2 W3 R, y ∉ Int_B_cube ∪ B → M.J x y = 0) ∧
      (∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) ∧
      (∃ hA_u : Finset.univ.biUnion A_pat = A,
        ∃ hA0_u : Finset.univ.biUnion A_pat0 = A0,
        (∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
        Finset.univ.biUnion L_pat = L ∧
        (∀ b : Fin q,
          L_pat b ⊆ Int_L b ∧ Disjoint (Int_L b) (S_L b) ∧
          Disjoint (Int_L b) A ∧ Disjoint (S_L b) A ∧
          Disjoint (Int_L b) B ∧ Disjoint (S_L b) B ∧
          (∀ x ∈ Int_L b, ∀ y : TorusBox W1 W2 W3 R, y ∉ Int_L b ∪ S_L b → M.J x y = 0)) ∧
        (∀ a : Fin p,
          A_pat a ⊆ Int_s a ∧ Disjoint (Int_s a) (S_s a) ∧
          Disjoint (Int_s a) L ∧ Disjoint (S_s a) L ∧
          Disjoint (Int_s a) B ∧ Disjoint (S_s a) B ∧
          (∀ (C : Finset (TorusBox W1 W2 W3 R)) (τ : SpinConfig C),
            ∀ x ∈ Int_s a, ∀ y : TorusBox W1 W2 W3 R, y ∉ Int_s a ∪ S_s a →
              (pinnedPrefixModel M C τ).J x y = 0)) ∧
        (∃ eB : SpinConfig B ≃ SpinConfig B0,
          ∀ (fA : SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) → ℝ),
            (∀ σ₁ σ₂,
              (∀ u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1),
                emb u ∈ A → σ₁ u = σ₂ u) → fA σ₁ = fA σ₂) →
            (∀ b : SpinConfig B,
              M.condExpect B b (fun σ => fA (fun u => σ (emb u))) =
              M0.condExpect B0 (eB b) (fun σ => fA (fun u => σ (emb0 u)))) ∧
            (∃ lam : SpinConfig B0 → ℝ, (∀ j, 0 ≤ lam j) ∧ (∑ j : SpinConfig B0, lam j) = 1 ∧
              M.expect (fun σ => fA (fun u => σ (emb u))) =
                ∑ j : SpinConfig B0, lam j * M0.condExpect B0 j (fun σ => fA (fun u => σ (emb0 u))))) ∧
        (∀ b : Fin q, ∃ eSL : SpinConfig (S_L b) ≃ SpinConfig (S_L0 b),
          ∀ (u : Bool) (b_cfg : SpinConfig (S_L b)),
            M.condExpect (S_L b) b_cfg
              (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0) =
            M0.condExpect (S_L0 b) (eSL b_cfg)
              (fun σ => if ∀ v : L_pat0 b, σ v.1 = u then (1 : ℝ) else 0)) ∧
        (∃ eA : SpinConfig A ≃ SpinConfig A0,
          ∀ (i : SpinConfig A) (a : Fin p), ∃ eSs : SpinConfig (S_s a) ≃ SpinConfig (S_s0 a),
            ∀ b_cfg : SpinConfig (S_s a),
              (pinnedPrefixModel M (prefixSubset A_pat a.1) (restrictToPrefix A_pat hA_u i a.1)).condExpect
                (S_s a) b_cfg
                (fun σ => if ∀ v : A_pat a, σ v.1 = restrictToPatch A_pat hA_u i a v then (1 : ℝ) else 0) =
              (pinnedPrefixModel M0 (prefixSubset A_pat0 a.1) (restrictToPrefix A_pat0 hA0_u (eA i) a.1)).condExpect
                (S_s0 a) (eSs b_cfg)
                (fun σ => if ∀ v : A_pat0 a, σ v.1 = restrictToPatch A_pat0 hA0_u (eA i) a v then (1 : ℝ) else 0)))) :=
  Proofs.sec4_concentric_cubes_torus_box_geometry_and_dlr_iso_proof w W1 W2 W3 R hw hW1 hW2 hW3 hR β h hβ

/-- Section 4.2 (`PROVED GIVEN ExteriorComparisonSystem` + unpinned bulk matching on the
concrete ceiling-radius `⌈w R_k / 40⌉`-cubes and fixed-pin bounded ratio `M_bd ≥ 1` on the
concrete `4 R_k`-cubes inside the single finite reference periodic cube `M₀ = torusBoxModel w w w (seq.R k)`
+ common-DLR boundary averages for `expCyl`, `expCube`, and `expBulk` over `B₀`):
Applies `#63(2)` (`finite_ising_dlr_prefix_factorization_4_2_proof`) and `#53`
(`sec4_log_ratio_to_lem42_43_44_proof`) ONCE on `M₀`, bounding every boundary average within
`(exp ε - 1) ‖G‖_∞` of the common reference marginal `M₀.expect f_G` (without requiring `M₀`'s
unconditional marginal to equal the infinite-volume bulk marginal!), cancels `M₀.expect f_G` by the
triangle inequality (`≤ 2 (exp ε - 1) ‖G‖_∞ ≤ 4 ε ‖G‖_∞`), constructs `CylinderBulkCompareSystem reg seq`
at rate `E.ν` (snapping directly into Section 5.2's `sec5_lemma42_to_cylinder_sampling_approx_discharge_proof`),
and invokes `cylinder_bulk_comparison_proof` (`Lemma 4.2`). -/
theorem sec4_concentric_cubes_to_cylinder_bulk_compare_system
    {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq)
    (M_bd : ℝ) (hMbd : 1 ≤ M_bd)
    (Obs : Type) (normInf : Obs → ℝ) (normInf_nonneg : ∀ G, 0 ≤ normInf G)
    (AdmissibleSpan : ℕ → Obs → Prop)
    (expCyl expCube : ℕ → ℕ → Obs → ℝ) (expBulk : ℕ → Obs → ℝ)
    (k_loc w_loc : ℕ)
    (h_local_concentric_dlr :
      ∀ (k w : ℕ), k_loc ≤ k → ∀ (hw : max w_loc 100 ≤ w),
        let R := seq.R k
        let hw1 : 1 ≤ w :=
          Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w_loc 100) hw))
        letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
        let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
          (seq.β k) (seq.h k) (seq.β_pos k).le
        let r_A : ℕ := (7 * w * R) / 20
        let r_L : ℕ := (8 * w * R) / 20
        let r_B : ℕ := (9 * w * R) / 20
        let rad_L : ℕ := (w * R + 39) / 40
        let rad_s : ℕ := 4 * R
        let s_A : ℕ := (2 * r_A) / R + 1
        let s_L : ℕ := (2 * r_L) / R + 1
        let p : ℕ := s_A * s_A * s_A
        let q : ℕ := 6 * (s_L * s_L)
        let d : ℝ := (w : ℝ) / 40
        let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
        let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
          fun u =>
            (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
             ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
             ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
        let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
          max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
        let A0 := (Finset.univ.filter (fun u => centerDist u ≤ r_A)).image emb0
        let A_pat0 : Fin p → Finset (TorusBox w w w R) := fun a =>
          let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
          let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
          (Finset.univ.filter (fun u =>
            centerDist u ≤ r_A ∧
            (u.1.1 - (r_B - r_A)) / R = p1.1.1 ∧
            (u.2.1.1 - (r_B - r_A)) / R = p1.2.1 ∧
            (u.2.2.1 - (r_B - r_A)) / R = p12.2.1)).image emb0
        let L_pat0 : Fin q → Finset (TorusBox w w w R) := fun b =>
          let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
          let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
          let faceP : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → Prop := fun u =>
            if fb.1.1 = 0 then u.1.1 = r_B - r_L ∧ distNat u.2.1.1 r_B ≤ r_L ∧ distNat u.2.2.1 r_B ≤ r_L
            else if fb.1.1 = 1 then u.1.1 = r_B + r_L ∧ distNat u.2.1.1 r_B ≤ r_L ∧ distNat u.2.2.1 r_B ≤ r_L
            else if fb.1.1 = 2 then distNat u.1.1 r_B < r_L ∧ u.2.1.1 = r_B - r_L ∧ distNat u.2.2.1 r_B ≤ r_L
            else if fb.1.1 = 3 then distNat u.1.1 r_B < r_L ∧ u.2.1.1 = r_B + r_L ∧ distNat u.2.2.1 r_B ≤ r_L
            else if fb.1.1 = 4 then distNat u.1.1 r_B < r_L ∧ distNat u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B - r_L
            else distNat u.1.1 r_B < r_L ∧ distNat u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B + r_L
          let t1 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
            if fb.1.1 < 2 then u.2.1.1 else u.1.1
          let t2 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
            if fb.1.1 < 4 then u.2.2.1 else u.2.1.1
          (Finset.univ.filter (fun u =>
            faceP u ∧
            (t1 u - (r_B - r_L)) / R = ij.1.1 ∧
            (t2 u - (r_B - r_L)) / R = ij.2.1)).image emb0
        let S_L0 : Fin q → Finset (TorusBox w w w R) := fun b =>
          let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
          let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
          let c1 : ℕ := r_B - r_L + ij.1.1 * R
          let c2 : ℕ := r_B - r_L + ij.2.1 * R
          let cb : ℕ × ℕ × ℕ :=
            if fb.1.1 = 0 then (r_B - r_L, c1, c2)
            else if fb.1.1 = 1 then (r_B + r_L, c1, c2)
            else if fb.1.1 = 2 then (c1, r_B - r_L, c2)
            else if fb.1.1 = 3 then (c1, r_B + r_L, c2)
            else if fb.1.1 = 4 then (c1, c2, r_B - r_L)
            else (c1, c2, r_B + r_L)
          (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
            max (distNat u.1.1 cb.1) (max (distNat u.2.1.1 cb.2.1) (distNat u.2.2.1 cb.2.2)) = rad_L)).image emb0
        let S_s0 : Fin p → Finset (TorusBox w w w R) := fun a =>
          let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
          let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
          let c1 : ℕ := r_B - r_A + p1.1.1 * R
          let c2 : ℕ := r_B - r_A + p1.2.1 * R
          let c3 : ℕ := r_B - r_A + p12.2.1 * R
          (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
            max (distNat u.1.1 c1) (max (distNat u.2.1.1 c2) (distNat u.2.2.1 c3)) = rad_s)).image emb0
        (∀ b : Fin q,
          ∃ (g_L : E.Geom k d) (A_L : Bool → Set (E.Ω k))
            (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
            (D_L : BIdx → Set (E.Ω k)),
            (∀ u : Bool, A_L u ∈ E.EventB k d g_L ∧ 0 < (E.prob k (A_L u)).toReal) ∧
            (∀ idx : BIdx,
              @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d g_L)) (D_L idx) ∧
              0 < (E.prob k (D_L idx)).toReal) ∧
            (∀ (u : Bool) (b_cfg : SpinConfig (S_L0 b)),
              ∃ idx : BIdx,
                M0.condExpect (S_L0 b) b_cfg
                  (fun σ => if ∀ v : L_pat0 b, σ v.1 = u then (1 : ℝ) else 0) =
                (E.prob k (A_L u ∩ D_L idx)).toReal / (E.prob k (D_L idx)).toReal)) ∧
        (∀ (hA0_u : Finset.univ.biUnion A_pat0 = A0) (i0 : SpinConfig A0) (a : Fin p),
          let C_a0 := prefixSubset A_pat0 a.1
          let τ_a0 := restrictToPrefix A_pat0 hA0_u i0 a.1
          let M0_a := pinnedPrefixModel M0 C_a0 τ_a0
          let D_a0 := A_pat0 a
          let τD0 := restrictToPatch A_pat0 hA0_u i0 a
          ∃ m_s : ℝ, 0 < m_s ∧
            ∀ b_cfg : SpinConfig (S_s0 a),
              m_s ≤ M0_a.condExpect (S_s0 a) b_cfg
                (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ∧
              M0_a.condExpect (S_s0 a) b_cfg
                (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ≤ M_bd * m_s))
    (h_obs_dlr :
      ∀ (k w : ℕ), k_loc ≤ k → ∀ (hw : max w_loc 100 ≤ w),
        ∀ G : Obs, AdmissibleSpan w G →
          let R := seq.R k
          let hw1 : 1 ≤ w :=
            Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w_loc 100) hw))
          letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
          let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          let r_A : ℕ := (7 * w * R) / 20
          let r_B : ℕ := (9 * w * R) / 20
          let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
          let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
            fun u =>
              (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
               ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
               ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
          let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
            max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
          let B0 := (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
          ∃ (f_G : SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) → ℝ)
            (lam_cyl lam_cube lam_bulk : SpinConfig B0 → ℝ),
            (∀ τ, |f_G τ| ≤ normInf G) ∧
            (∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) → f_G τ₁ = f_G τ₂) ∧
            (∀ j, 0 ≤ lam_cyl j) ∧ (∑ j : SpinConfig B0, lam_cyl j) = 1 ∧
            (∀ j, 0 ≤ lam_cube j) ∧ (∑ j : SpinConfig B0, lam_cube j) = 1 ∧
            (∀ j, 0 ≤ lam_bulk j) ∧ (∑ j : SpinConfig B0, lam_bulk j) = 1 ∧
            expCyl k w G = ∑ j : SpinConfig B0, lam_cyl j *
              M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) ∧
            expCube k w G = ∑ j : SpinConfig B0, lam_cube j *
              M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) ∧
            expBulk k G = ∑ j : SpinConfig B0, lam_bulk j *
              M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u)))) :
    (∃ (C_patch : ℝ) (k0 w0 : ℕ), 0 < C_patch ∧
      (∀ k w : ℕ, k0 ≤ k → w0 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
        |expCyl k w G - expBulk k G| ≤
          C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40) * normInf G) ∧
      (∀ k w : ℕ, k0 ≤ k → w0 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
        |expCube k w G - expBulk k G| ≤
          C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40) * normInf G)) ∧
    (∃ C c : ℝ, ∃ k1 w1 : ℕ, 0 < C ∧ 0 < c ∧
      ∀ k w : ℕ, k1 ≤ k → w1 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
        |expCyl k w G - expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * normInf G ∧
        |expCube k w G - expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * normInf G) :=
  Proofs.sec4_concentric_cubes_to_cylinder_bulk_compare_system_proof
    E M_bd hMbd Obs normInf normInf_nonneg AdmissibleSpan expCyl expCube expBulk
    k_loc w_loc h_local_concentric_dlr h_obs_dlr

/-! ### Section 2 (#114): Concrete Finite-Ising Tilt, Lipschitz Dominance, Cutoff Coupling & Theorem 2.1 Bridge -/

/-- Section 2 (`#114`, conditional Theorem 2.1 bridge with parallel standalone finite-Ising
deductions):
1. Standalone concrete finite-Ising field tilt `(2.1)`: `log E_M[exp(F - E_M F)] ≤ (1/2) V_maj`.
2. Standalone concrete finite-Ising coordinatewise Lipschitz cylinder covariance dominance via FKG:
 `|M.cov F G| ≤ M.cov L_a L_b = ∑ a_i b_j Cov(σ_i, σ_j)`.
3. Standalone cutoff characteristic-function coupling bound `‖∫ exp(I X) - ∫ exp(I Y)‖ ≤ ∫ |X - Y|`.
4. Conditional Theorem 2.1 export directly on the supplied `(Test, Eucl, LimitLaw, lawCharFn,
 lawMom, charFn_R, jointMom_R, var_lim, logLaplace_lim, pair, ...)` from explicit tilt,
 cutoff-coupling, short-distance moment, and spectral/reflection premises (physical realizations
 and continuum tilt/cutoff/moment deductions are not part of this theorem). -/
theorem sec2_tilt_cutoff_lipschitz_and_shortdist_to_theorem21
    {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    (delta : ℝ) (hdelta : 1 / 2 < delta ∧ delta < 3 / 4)
    (Test Eucl : Type) (act : Eucl → Test → Test) (translate : ℝ × ℝ × ℝ → Eucl)
    (l2Norm proxyKernelInt : Test → ℝ)
    (LimitLaw : Type) (lawCharFn : LimitLaw → Test → ℂ)
    (lawMom : LimitLaw → (j : ℕ) → (Fin j → Test) → ℝ)
    (charFn_R : ℕ → Test → ℂ) (charFn_M : ℕ → ℕ → Test → ℂ) (charFn_lim_M : ℕ → Test → ℂ)
    -- Cutoff coupling realizing `charFn_R` vs `charFn_M` with `E[|X_R - X_{R, M}|] ≤ e M → 0`
    (hcutoff_coupling : ∀ f : Test, ∃ e : ℕ → ℝ,
      Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ k M : ℕ,
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
          (X Y : Ω → ℝ),
          MeasureTheory.Integrable (fun ω => Complex.exp (Complex.I * (X ω : ℂ))) μ ∧
          MeasureTheory.Integrable (fun ω => Complex.exp (Complex.I * (Y ω : ℂ))) μ ∧
          MeasureTheory.Integrable (fun ω => |X ω - Y ω|) μ ∧
          charFn_R k f = ∫ ω, Complex.exp (Complex.I * (X ω : ℂ)) ∂μ ∧
          charFn_M k M f = ∫ ω, Complex.exp (Complex.I * (Y ω : ℂ)) ∂μ ∧
          (∫ ω, |X ω - Y ω| ∂μ) ≤ e M)
    (cutoff_R_tendsto : ∀ M : ℕ, ∀ f : Test,
      Filter.Tendsto (fun k => charFn_M k M f) Filter.atTop (nhds (charFn_lim_M M f)))
    (charFn_eucl_err : ∀ g : Eucl, ∀ f : Test,
      Filter.Tendsto (fun k => charFn_R k (act g f) - charFn_R k f) Filter.atTop (nhds 0))
    -- `LIBRARY`: Nuclear Schwartz continuity theorem
    (continuity_bridge :
      (∀ f : Test, ∃ L : ℂ, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds L)) →
      ∃ X : LimitLaw, ∀ f : Test,
        Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f)))
    (jointMom_R : ℕ → (j : ℕ) → (Fin j → Test) → ℝ)
    (jointMom_eucl_err : ∀ (g : Eucl) (j : ℕ) (fs : Fin j → Test),
      Filter.Tendsto (fun k => jointMom_R k j (fun i => act g (fs i)) - jointMom_R k j fs)
        Filter.atTop (nhds 0))
    (var_R : ℕ → Test → ℝ) (var_lim : Test → ℝ) (varMaj_R : ℕ → Test → ℝ)
    (C_var : ℝ) (hC_var : 0 ≤ C_var)
    (var_R_le_maj : ∀ k f, var_R k f ≤ varMaj_R k f)
    (varMaj_tendsto : ∀ f, Filter.Tendsto (fun k => varMaj_R k f) Filter.atTop (nhds (C_var * (l2Norm f) ^ 2)))
    (var_R_tendsto : ∀ f, Filter.Tendsto (fun k => var_R k f) Filter.atTop (nhds (var_lim f)))
    -- Field-tilt twice-differentiable log-Laplace realization (deriving `logLaplace_R_le_maj`)
    (logLaplace_R : ℕ → Test → ℝ) (logLaplace_lim : Test → ℝ) (proxyMaj_R : ℕ → Test → ℝ)
    (C_proxy : ℝ) (hC_proxy : 0 ≤ C_proxy)
    (hlogLaplace_tilt : ∀ k f,
      ∃ ψ ψ' : ℝ → ℝ,
        ψ 0 = 0 ∧ ψ' 0 = 0 ∧ ψ 1 = logLaplace_R k f ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ d2 : ℝ, HasDerivAt ψ' d2 s ∧ d2 ≤ 2 * proxyMaj_R k f))
    (proxyMaj_tendsto : ∀ f,
      Filter.Tendsto (fun k => proxyMaj_R k f) Filter.atTop (nhds (C_proxy * proxyKernelInt f)))
    (logLaplace_R_tendsto : ∀ f,
      Filter.Tendsto (fun k => logLaplace_R k f) Filter.atTop (nhds (logLaplace_lim f)))
    -- `LIBRARY`: Uniform integrability from law convergence + proxy `(2.1)` to joint moments
    (uniform_integrability_moments : ∀ X : LimitLaw,
      (∀ f : Test, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f))) →
      (∀ f : Test, logLaplace_lim f ≤ C_proxy * proxyKernelInt f) →
      ∀ (j : ℕ) (fs : Fin j → Test),
        Filter.Tendsto (fun k => jointMom_R k j fs) Filter.atTop (nhds (lawMom X j fs)))
    -- Short-distance comparison against zero-field / critical 4th-cumulant limit
    (shortDistTest : ℕ → Test) (shortDistScale : ℕ → ℝ)
    (critFourthCumulant : ℝ) (hcrit_ne : critFourthCumulant ≠ 0)
    (hshortDist_compare : ∀ X : LimitLaw,
      (∀ f : Test, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f))) →
      ∃ (b_sc : ℕ → ℝ) (a1 a2 a3 a4 : ℕ → ℝ) (M_bd : ℝ),
        (∀ n, shortDistScale n = (b_sc n) ^ 4) ∧
        (∀ n, |a1 n| ≤ M_bd ∧ |a2 n| ≤ M_bd ∧ |a3 n| ≤ M_bd ∧ |a4 n| ≤ M_bd) ∧
        Filter.Tendsto (fun n => b_sc n * lawMom X 1 (fun _ => shortDistTest n) - a1 n)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n => (b_sc n) ^ 2 * lawMom X 2 (fun _ => shortDistTest n) - a2 n)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n => (b_sc n) ^ 3 * lawMom X 3 (fun _ => shortDistTest n) - a3 n)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n => (b_sc n) ^ 4 * lawMom X 4 (fun _ => shortDistTest n) - a4 n)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n =>
          a4 n - 4 * a3 n * a1 n - 3 * (a2 n) ^ 2 + 12 * a2 n * (a1 n) ^ 2 - 6 * (a1 n) ^ 4)
          Filter.atTop (nhds critFourthCumulant))
    -- Section 2.3 reflection space & semigroup inputs
    (isPosTime centered isCylinder isLinear : PhysSpace → Prop)
    (centeredPart : PhysSpace → PhysSpace)
    (centered_centeredPart : ∀ v : PhysSpace, centered (centeredPart v))
    (pair : ℝ → PhysSpace → PhysSpace → ℝ)
    (reflForm_R : ℕ → PhysSpace → ℝ)
    (reflForm_R_nonneg : ∀ k : ℕ, ∀ v : PhysSpace, isPosTime v → 0 ≤ reflForm_R k v)
    (reflForm_tendsto : ∀ v : PhysSpace, isPosTime v →
      Filter.Tendsto (fun k => reflForm_R k v) Filter.atTop (nhds (pair 0 v v)))
    (pair_nonneg_of_posTime : (∀ v : PhysSpace, isPosTime v → 0 ≤ pair 0 v v) →
      ∀ t : ℝ, 0 ≤ t → ∀ v : PhysSpace, 0 ≤ pair t v v)
    (invariant_centeredPart : ∀ v : PhysSpace,
      (∀ t : ℝ, 0 ≤ t → pair t v v = pair 0 v v) →
      ∀ t : ℝ, 0 ≤ t → pair t (centeredPart v) (centeredPart v) = pair 0 (centeredPart v) (centeredPart v))
    (semigroup_cs : ∀ t : ℝ, 0 ≤ t → ∀ v : PhysSpace, (pair t v v) ^ 2 ≤ pair 0 v v * pair (2 * t) v v)
    (semigroup_uniform_bound : ∀ v : PhysSpace, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ M)
    (decayRate : ℝ) (hdecayRate : 0 < decayRate)
    (linear_exp_decay : ∀ w : PhysSpace, centered w → isLinear w →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t w w ≤ C * Real.exp (-decayRate * t))
    (cyl_dominated_by_linear : ∀ v : PhysSpace, centered v → isCylinder v →
      ∃ w : PhysSpace, ∃ C : ℝ, centered w ∧ isLinear w ∧ 0 ≤ C ∧
        ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * pair t w w)
    (decay_on_cyl_to_centered : ∀ r : ℝ,
      (∀ v : PhysSpace, centered v → isCylinder v →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)) →
      ∀ v : PhysSpace, centered v →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t))
    (linear_lower_witness : ∃ w : PhysSpace, ∃ c : ℝ, ∃ Λ : ℝ,
      centered w ∧ isLinear w ∧ 0 < c ∧ 0 < Λ ∧
        ∀ t : ℝ, 0 ≤ t → c * Real.exp (-Λ * t) ≤ pair t w w) :
    -- Clause 1: Standalone concrete finite-Ising field-tilt log-Laplace bound `(2.1)`
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) (c : V → ℝ) (V_maj : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        let M_s : FiniteIsingModel V :=
          { J := M.J, J_symm := M.J_symm, J_nonneg := M.J_nonneg, J_diag := M.J_diag,
            h := fun i => M.h i + s * c i }
        let F : SpinConfig V → ℝ := fun σ => ∑ i : V, c i * spinVal (σ i)
        M_s.cov F F ≤ V_maj) →
      let F : SpinConfig V → ℝ := fun σ => ∑ i : V, c i * spinVal (σ i)
      Real.log (M.expect (fun σ => Real.exp (F σ - M.expect F))) ≤ (1 / 2 : ℝ) * V_maj) ∧
    -- Clause 2: Standalone coordinatewise Lipschitz cylinder covariance dominance via FKG
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
      (a b : V → ℝ) (F G : SpinConfig V → ℝ),
      (∀ (σ : SpinConfig V) (i : V),
        |F (Function.update σ i true) - F (Function.update σ i false)| ≤ 2 * a i) →
      (∀ (σ : SpinConfig V) (j : V),
        |G (Function.update σ j true) - G (Function.update σ j false)| ≤ 2 * b j) →
      let L_a : SpinConfig V → ℝ := fun σ => ∑ i : V, a i * spinVal (σ i)
      let L_b : SpinConfig V → ℝ := fun σ => ∑ j : V, b j * spinVal (σ j)
      |M.cov F G| ≤ M.cov L_a L_b ∧
      M.cov L_a L_b =
        ∑ i : V, ∑ j : V, a i * b j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j))) ∧
    -- Clause 3: Standalone cutoff characteristic-function bound
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (X Y : Ω → ℝ),
      MeasureTheory.Integrable (fun ω => Complex.exp (Complex.I * (X ω : ℂ))) μ →
      MeasureTheory.Integrable (fun ω => Complex.exp (Complex.I * (Y ω : ℂ))) μ →
      MeasureTheory.Integrable (fun ω => |X ω - Y ω|) μ →
      ‖(∫ ω, Complex.exp (Complex.I * (X ω : ℂ)) ∂μ) -
        (∫ ω, Complex.exp (Complex.I * (Y ω : ℂ)) ∂μ)‖ ≤
      ∫ ω, |X ω - Y ω| ∂μ) ∧
    -- Clause 4: Direct Theorem 2.1 conclusions on the SUPPLIED `(Test, Eucl, LimitLaw, lawCharFn, lawMom, charFn_R, jointMom_R, var_lim, logLaplace_lim, pair, ...)`
    ((∃ X : LimitLaw,
        (∀ f : Test,
          Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f)) ∧
          ∀ g : Eucl, lawCharFn X (act g f) = lawCharFn X f) ∧
        (∀ (j : ℕ) (fs : Fin j → Test),
          Filter.Tendsto (fun k => jointMom_R k j fs) Filter.atTop (nhds (lawMom X j fs)) ∧
          ∀ g : Eucl, lawMom X j (fun i => act g (fs i)) = lawMom X j fs) ∧
        (∀ (a : ℝ × ℝ × ℝ) (f : Test),
          lawMom X 1 (fun _ => act (translate a) f) = lawMom X 1 (fun _ => f)) ∧
        (∀ f : Test, var_lim f ≤ C_var * (l2Norm f) ^ 2) ∧
        (∀ f : Test, logLaplace_lim f ≤ C_proxy * proxyKernelInt f) ∧
        (∃ f : Test,
          let m1 := lawMom X 1 (fun _ => f)
          let m2 := lawMom X 2 (fun _ => f)
          let m3 := lawMom X 3 (fun _ => f)
          let m4 := lawMom X 4 (fun _ => f)
          m4 - 4 * m3 * m1 - 3 * m2 ^ 2 + 12 * m2 * m1 ^ 2 - 6 * m1 ^ 4 ≠ 0)) ∧
      ((∀ v : PhysSpace, isPosTime v → 0 ≤ pair 0 v v) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ v : PhysSpace, pair t v v ≤ pair 0 v v) ∧
       (∀ v : PhysSpace,
         (∀ t : ℝ, 0 ≤ t → pair t v v = pair 0 v v) →
         pair 0 (centeredPart v) (centeredPart v) = 0) ∧
       0 < sSup {r : ℝ | ∀ v : PhysSpace, centered v →
         ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)} ∧
       (∃ Λ : ℝ, 0 < Λ ∧ sSup {r : ℝ | ∀ v : PhysSpace, centered v →
         ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)} ≤ Λ) ∧
       sSup {r : ℝ | ∀ v : PhysSpace, centered v →
         ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)} =
         sSup {r : ℝ | ∀ w : PhysSpace, (centered w ∧ isLinear w) →
           ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t w w ≤ C * Real.exp (-r * t)})) :=
  Proofs.sec2_tilt_cutoff_lipschitz_and_shortdist_to_theorem21_proof (reg := reg) (seq := seq) delta hdelta Test Eucl act translate l2Norm proxyKernelInt LimitLaw lawCharFn lawMom charFn_R charFn_M charFn_lim_M hcutoff_coupling cutoff_R_tendsto charFn_eucl_err continuity_bridge jointMom_R jointMom_eucl_err var_R var_lim varMaj_R C_var hC_var var_R_le_maj varMaj_tendsto var_R_tendsto logLaplace_R logLaplace_lim proxyMaj_R C_proxy hC_proxy hlogLaplace_tilt proxyMaj_tendsto logLaplace_R_tendsto uniform_integrability_moments shortDistTest shortDistScale critFourthCumulant hcrit_ne hshortDist_compare isPosTime centered isCylinder isLinear centeredPart centered_centeredPart pair reflForm_R reflForm_R_nonneg reflForm_tendsto pair_nonneg_of_posTime invariant_centeredPart semigroup_cs semigroup_uniform_bound decayRate hdecayRate linear_exp_decay cyl_dominated_by_linear decay_on_cyl_to_centered linear_lower_witness

/-! ### Section 3 (#115): FKG Pin Bound, Tail Split & #99 Exhaustion to Theorem 3.1 Bridge -/

/-- Section 3 (`#115`, conditional Theorem 3.1 bridge with parallel standalone finite-Ising
and analytic deductions):
1. Standalone finite ferromagnetic Ising FKG bound `0 ≤ M.cov W_e Z ≤ M.pinOsc Z B₀`.
2. Standalone rotated-bump + lattice-tail split `(3.4)` (working even for `c_lat < m`). The proof feeds
 it into the `(U, V, J)` pin/enlargement recursions, `#44 → #18` (decay of `max(V, 4 K U)`) and `#19` to
 choose the step. The bounds `V s ≤ C_P exp(-m s)` and `U s ≤ (C_P / (4 K)) exp(-m s)` are steps of the
 proof, not conclusions.
3. Conditional Theorem 3.1 log-ratio export directly on the supplied `(Ω, prob, Geom, EventB,
 FinCylU)` (plus a separate `ExteriorComparisonSystem reg seq` witness fixing `m, b, ν`) by
 chaining Clause 2 with `#99` finite-marginal exhaustion (observable enlargement, shell/initial-set
 realizations, and geometric boundary-event identifications are not part of this theorem). -/
theorem sec3_uvj_tail_split_and_99_exhaustion_to_theorem31
    {reg : Regime} {seq : RegimeSequence reg}
    (m b ν : ℝ) (hm : 0 < m) (hb : 0 < b) (hν0 : 0 < ν) (hνm : ν < m)
    -- Section 3.2 pin/enlargement + rotated-bump/lattice-tail inputs (with `q` chosen from `m`)
    (C_L K_loc U_init V_init c_lat C_lat C_bump r_0 : ℝ)
    (hCL_pos : 0 < C_L) (hK_pos : 0 < K_loc)
    (hUi : 0 ≤ U_init) (hVi : 0 ≤ V_init)
    (hc_lat : 0 < c_lat) (hClat : 0 ≤ C_lat) (hCbump : 0 ≤ C_bump) (hr0 : 0 ≤ r_0)
    (U V J : ℝ → ℝ) (J_R : ℕ → ℝ → ℝ)
    (hU_nn : ∀ s, 0 ≤ U s) (hV_nn : ∀ s, 0 ≤ V s)
    (hU_base : ∀ s, 1 / 2 ≤ s → s < 1 → U s ≤ U_init)
    (hV_base : ∀ s, 1 / 2 ≤ s → s < 1 → V s ≤ V_init)
    -- Local-test `(3.2)` + enlargement `(3.3)` at `η = 1 / (4 * C_L)` and `q = min (1/4) (log 2 / (2 m))`
    (hU_pin_enl : ∀ s : ℝ, 1 ≤ s →
      ∃ U_enl : ℝ,
        U s ≤ (1 / (4 * C_L)) * U_enl + K_loc * J s ∧
        U_enl ≤ C_L * U (s - min (1 / 4) (Real.log 2 / (2 * m))))
    (hV_pin_enl : ∀ s : ℝ, 1 ≤ s →
      ∃ V_enl : ℝ,
        V s ≤ (1 / (4 * C_L)) * V_enl + K_loc * U s ∧
        V_enl ≤ C_L * V (s - min (1 / 4) (Real.log 2 / (2 * m))))
    -- Rotated smooth-bump + lattice tail `(2.2)` controlling `J_R`, with `J s` bounded by `J_R`'s asymptotic envelope
    (hJ_bump : ∀ (s M_cut : ℝ), 1 ≤ s → s ≤ M_cut →
      ∃ k0 : ℕ, ∀ k ≥ k0, ∀ r : ℝ, s ≤ r → r ≤ M_cut →
        J_R k r ≤ C_bump * Real.exp (-m * (r - 2 * r_0)))
    (hJ_lat : ∀ (k : ℕ) (r : ℝ), 1 ≤ r → J_R k r ≤ C_lat * Real.exp (-c_lat * r))
    (hJ_env : ∀ (s B_bound : ℝ), 1 ≤ s →
      (∃ k0 : ℕ, ∀ k ≥ k0, ∀ r : ℝ, s ≤ r → J_R k r ≤ B_bound) → J s ≤ B_bound)
    -- Infinite-volume probability spaces, geometries, and `#99` two-shell exhaustion (`LIBRARY`)
    (Ω : ℕ → Type) (instMS : ∀ k : ℕ, MeasurableSpace (Ω k))
    (prob : ∀ k : ℕ, @MeasureTheory.Measure (Ω k) (instMS k))
    (isProb : ∀ k : ℕ, @MeasureTheory.IsProbabilityMeasure (Ω k) (instMS k) (prob k))
    (Geom : ℕ → ℝ → Type)
    (EventB FinCylU : ∀ k d, Geom k d → Set (Set (Ω k)))
    (eventB_meas : ∀ k d (g : Geom k d), ∀ A ∈ EventB k d g, @MeasurableSet (Ω k) (instMS k) A)
    (finCylU_alg : ∀ k d (g : Geom k d), IsSetAlgebra (FinCylU k d g))
    (finCylU_meas : ∀ k d (g : Geom k d), ∀ D ∈ FinCylU k d g, @MeasurableSet (Ω k) (instMS k) D)
    (C_shell M_term : ℝ) (hCshell : 0 < C_shell) (hMterm : 0 < M_term)
    (d_shift : ℕ) (k_step : ℕ → ℝ → ℕ)
    (h_exhaust_99 :
      let ρ : ℝ := min (1 / 8) ((m - ν) / (4 * ν))
      ∀ (s : ℕ), 1 ≤ s → ∀ (α : ℝ), 0 < α →
        C_shell * (s : ℝ) ^ 6 * max (V (s : ℝ)) (4 * K_loc * U (s : ℝ)) < α →
        ∀ (k : ℕ) (d : ℝ), k_step s α ≤ k → ((d_shift + 2 * s + 1 : ℕ) : ℝ) ≤ d →
        ∀ (g : Geom k d) (A D : Set (Ω k)),
          A ∈ EventB k d g → D ∈ FinCylU k d g →
          0 < (prob k A).toReal → 0 < (prob k D).toReal →
          ∃ (B_set U_set : Type) (_ : Fintype B_set) (_ : Fintype U_set)
            (_ : DecidableEq B_set) (_ : DecidableEq U_set)
            (μ : FiniteJointDist (SpinConfig B_set) (SpinConfig U_set))
            (Af : Finset (SpinConfig B_set)) (Df : Finset (SpinConfig U_set)),
            Af.Nonempty ∧ Df.Nonempty ∧
            (prob k (A ∩ D)).toReal = μ.jointProb Af Df ∧
            (prob k A).toReal = μ.margA Af ∧
            (prob k D).toReal = μ.margB Df ∧
            ∃ (Ext : ℕ → Type) (_ : ∀ n, Fintype (Ext n)) (_ : ∀ n, DecidableEq (Ext n))
              (M_n : ∀ n, FiniteIsingModel (B_set ⊕ U_set ⊕ Ext n)),
              (∀ (i : SpinConfig B_set) (j : SpinConfig U_set),
                Filter.Tendsto (fun n =>
                  let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
                  let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                    Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                      Sum.inr_injective.comp Sum.inl_injective⟩
                  let i_fin : SpinConfig B_fin := fun v =>
                    match v.1 with | Sum.inl b => i b | Sum.inr _ => false
                  let j_fin : SpinConfig U_fin := fun v =>
                    match v.1 with | Sum.inr (Sum.inl u) => j u | _ => false
                  (M_n n).jointMarginalProb B_fin U_fin i_fin j_fin)
                  Filter.atTop (nhds (μ.p i j))) ∧
              -- Each exhausting finite model `M_n` carries `#99`'s two-shell chain for `B_fin` vs `U_fin`
              ∀ (n : ℕ) (e : Bool),
                let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
                let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                  Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                    Sum.inr_injective.comp Sum.inl_injective⟩
                ∃ (ι : Type) (z₀ : ι) (B_fam : ι → Finset (B_set ⊕ U_set ⊕ Ext n))
                  (dist : ι → ℝ) (c1 c2 : ℝ),
                  B_fam z₀ = B_fin ∧ d ≤ dist z₀ ∧
                  0 ≤ c1 ∧ 0 ≤ c2 ∧ c1 * c2 ≤ α ∧
                  (∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
                    let pUe : ℝ := ∑ σ ∈ pinConfigs U_fin (fun _ => e), (M_n n).prob σ
                    let W : SpinConfig (B_set ⊕ U_set ⊕ Ext n) → ℝ :=
                      fun σ => spinVal e * (if ∀ u : U_fin, σ u.1 = e then 1 else 0) / pUe
                    (M_n n).pinOsc W (B_fam z) ≤ M_term) ∧
                  (∀ z : ι, 2 * (s : ℝ) ≤ dist z →
                    ∃ (Int E_box Outer : Finset (B_set ⊕ U_set ⊕ Ext n))
                      (p₁ : ℕ) (U_pat B_cube : Fin p₁ → Finset (B_set ⊕ U_set ⊕ Ext n))
                      (p₂ : ℕ) (V_pat : Fin p₂ → Finset (B_set ⊕ U_set ⊕ Ext n))
                      (C_idx : Fin p₂ → ι) (H : ℝ),
                      B_fam z ⊆ Int ∧ Int ⊆ E_box ∧ U_fin ⊆ Outer ∧
                      (∀ i, U_pat i ⊆ E_box) ∧ (∀ i, U_pat i ⊆ B_cube i) ∧
                      (∀ i j : Fin p₁, i ≠ j → Disjoint (U_pat i) (U_pat j)) ∧
                      Disjoint Int (Finset.univ.biUnion U_pat) ∧ Disjoint E_box Outer ∧
                      (∀ x ∈ Int, ∀ y, y ∉ Int ∪ Finset.univ.biUnion U_pat → (M_n n).J x y = 0) ∧
                      (∑ i : Fin p₁,
                        max ((M_n n).pinOsc (fun σ => if ∀ v : B_fam z, σ v.1 = true then
                               (∑ τ ∈ pinConfigs (B_fam z) (fun _ => true), (M_n n).prob τ)⁻¹ else 0) (B_cube i))
                            ((M_n n).pinOsc (fun σ => if ∀ v : B_fam z, σ v.1 = false then
                               -(∑ τ ∈ pinConfigs (B_fam z) (fun _ => false), (M_n n).prob τ)⁻¹ else 0) (B_cube i))) ≤
                        c1 ∧
                      0 ≤ H ∧ H * (p₂ : ℝ) ≤ c2 ∧
                      (∀ j, V_pat j ⊆ B_fam (C_idx j)) ∧
                      (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
                      Disjoint Outer (Finset.univ.biUnion V_pat) ∧
                      Disjoint (Finset.univ.biUnion V_pat) E_box ∧
                      (∀ x ∈ Outer, ∀ y, y ∉ Outer ∪ Finset.univ.biUnion V_pat → (M_n n).J x y = 0) ∧
                      (∀ (eE : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat)),
                        (M_n n).condExpect (Finset.univ.biUnion V_pat) τ
                          (fun σ => if ∀ v : E_box, σ v.1 = eE then
                            (∑ ρ' ∈ pinConfigs E_box (fun _ => eE), (M_n n).prob ρ')⁻¹ else 0) ≤ H) ∧
                      (∀ j : Fin p₂, dist z - (1 + 2 * ρ) * (s : ℝ) ≤ dist (C_idx j)))) :
    -- Clause 1: Standalone finite-Ising `0 ≤ M.cov W_e Z ≤ M.pinOsc Z B₀` via FKG
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) (B₀ : Finset V)
      (Z : SpinConfig V → ℝ), Monotone Z → ∀ e : Bool,
      let pBe : ℝ := ∑ σ ∈ pinConfigs B₀ (fun _ => e), M.prob σ
      let W_e : SpinConfig V → ℝ :=
        fun σ => spinVal e * (if ∀ v : B₀, σ v.1 = e then 1 else 0) / pBe
      0 ≤ M.cov W_e Z ∧ M.cov W_e Z ≤ M.pinOsc Z B₀) ∧
    -- Clause 2: Standalone rotated-bump + lattice tail split `(3.4)`
    (∀ (m' c' C_l C_b r0 : ℝ), 0 < m' → 0 < c' → 0 ≤ C_l → 0 ≤ C_b → 0 ≤ r0 →
      ∀ J_fn : ℕ → ℝ → ℝ,
        (∀ (s M_cut : ℝ), 1 ≤ s → s ≤ M_cut →
          ∃ k0 : ℕ, ∀ k ≥ k0, ∀ r : ℝ, s ≤ r → r ≤ M_cut →
            J_fn k r ≤ C_b * Real.exp (-m' * (r - 2 * r0))) →
        (∀ (k : ℕ) (r : ℝ), 1 ≤ r → J_fn k r ≤ C_l * Real.exp (-c' * r)) →
        0 ≤ C_b * Real.exp (2 * m' * r0) + 1 ∧
        ∀ s : ℝ, 1 ≤ s →
          ∃ k0 : ℕ, ∀ k ≥ k0, ∀ r : ℝ, s ≤ r →
            J_fn k r ≤ (C_b * Real.exp (2 * m' * r0) + 1) * Real.exp (-m' * s)) ∧
    -- Clause 3: Direct Theorem 3.1 log-ratio estimate on the SUPPLIED `(Ω, prob, Geom, EventB, FinCylU)`
    -- (plus the constructed `ExteriorComparisonSystem reg seq` with matching `m, b, ν`)
    ((∃ C : ℝ, ∃ k0 : ℕ, ∃ d0 : ℝ, 0 < C ∧
        ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
        ∀ (g : Geom k d) (A D : Set (Ω k)),
          A ∈ EventB k d g →
          @MeasurableSet (Ω k) (MeasurableSpace.generateFrom (FinCylU k d g)) D →
          0 < (prob k A).toReal → 0 < (prob k D).toReal →
          0 < (prob k (A ∩ D)).toReal ∧
          |Real.log ((prob k (A ∩ D)).toReal /
            ((prob k A).toReal * (prob k D).toReal))| ≤ C * Real.exp (-ν * d)) ∧
      ∃ E : ExteriorComparisonSystem reg seq, E.m = m ∧ E.b = b ∧ E.ν = ν) :=
  Proofs.sec3_uvj_tail_split_and_99_exhaustion_to_theorem31_proof m b ν hm hb hν0 hνm C_L K_loc U_init V_init c_lat C_lat C_bump r_0 hCL_pos hK_pos hUi hVi hc_lat hClat hCbump hr0 U V J J_R hU_nn hV_nn hU_base hV_base hU_pin_enl hV_pin_enl hJ_bump hJ_lat hJ_env Ω instMS prob isProb Geom EventB FinCylU eventB_meas finCylU_alg finCylU_meas C_shell M_term hCshell hMterm d_shift k_step h_exhaust_99

/-! ### Sections 1–5 Unified Discharge (#116) -/

/-- Sections 1–5 conditional bridge (`#116`, `PROVED GIVEN BulkScalingSystem &
ExteriorComparisonSystem` plus Section 4/5/6/7/8 inputs):
Chains all six discharge modules directly into `#103` (`Wave7UnifiedMainV3`), simultaneously
discharging `hcompact_approx` and `hordered_wick` (Section 5.1), `hlocal_dlr`, `h_local_mid_small`, and
`M_bd := c_hi / c_lo ≥ 1` (Section 4 (torus spectrum)), `h_cyl_sampling` via concentric-cube Lemma 4.2 and pointwise
fixed-`w` bulk convergence with finite intersection over `(p, q)` and both times `0, t`
(Sections 4.2 & 5.2), `spinMeasure_integrable_one`, `spinCov_eq_kl`, `spinMeasure (Iio m) = 0`, and
concrete `linSpecMeasure` (Section 5.3), and `cook_deriv_bound`, `boostInterp_deriv_bound`, and
`hgen_gram` (Section 5.4), yielding all conclusions of Theorem 1.1(a)-(e), Theorem 4.1, and `#77`
residue/logarithmic mass-gap recovery. Remaining physical realizations and explicit inputs remain
hypotheses of this theorem. -/
theorem sec2_to_sec5_unified_main_theorem_v4_wave8_discharge
    {reg : Regime} {seq : RegimeSequence reg}
    {DenseSub FockSpace PhysSpace Poincare ι : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    -- Section 2 & 5.1: BulkScalingSystem + probability realization + OS reconstruction
    (bulk : BulkScalingSystem reg seq PhysSpace)
    (smulTest : ℝ → bulk.Test → bulk.Test)
    (schwartzSemi : bulk.Test → ℝ) (C_semi C_mean : ℝ)
    (hC_semi : 0 < C_semi) (hC_mean : 0 ≤ C_mean)
    (hsemi_nn : ∀ f, 0 ≤ schwartzSemi f)
    (hproxy_nn : ∀ f, 0 ≤ bulk.proxyKernelInt f)
    (hproxy_homog : ∀ (t : ℝ) (f : bulk.Test),
      bulk.proxyKernelInt (smulTest t f) = t ^ 2 * bulk.proxyKernelInt f)
    (hproxy_le : ∀ f, bulk.proxyKernelInt f ≤ C_semi ^ 2 * (schwartzSemi f) ^ 2)
    (hprob_real : ∀ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (_ : MeasureTheory.IsProbabilityMeasure μ) (field : bulk.Test → Ω → ℝ),
        (∀ f, |bulk.meanLaw X f| ≤ C_mean * schwartzSemi f) ∧
        (∀ f, MeasureTheory.AEStronglyMeasurable (fun ω => field f ω - bulk.meanLaw X f) μ) ∧
        (∀ (f : bulk.Test) (t : ℝ),
          MeasureTheory.Integrable (fun ω => Real.exp (t * (field f ω - bulk.meanLaw X f))) μ ∧
          (∫ ω, Real.exp (t * (field f ω - bulk.meanLaw X f)) ∂μ) ≤
            Real.exp (bulk.logLaplace_lim (smulTest t f))) ∧
        (∀ (j : ℕ) (fs : Fin j → bulk.Test),
          bulk.lawMom X j fs = ∫ ω, (∏ i : Fin j, field (fs i) ω) ∂μ))
    (IsOSReconstructionOf : ReconstructedWightmanData bulk.Test PhysSpace → bulk.LimitLaw → Prop)
    (IsGaussianWightman : ReconstructedWightmanData bulk.Test PhysSpace → Prop)
    (os_reconstruction : ∀ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
      (∃ C1 : ℝ, 0 < C1 ∧ ∀ (j : ℕ) (fs : Fin j → bulk.Test),
        |bulk.lawMom X j fs| ≤
          C1 ^ j * Real.sqrt (Nat.factorial j : ℝ) * ∏ i : Fin j, schwartzSemi (fs i)) →
      (∀ (j : ℕ) (σ : Equiv.Perm (Fin j)) (fs : Fin j → bulk.Test),
        bulk.lawMom X j (fs ∘ σ) = bulk.lawMom X j fs) →
      (∀ (g : bulk.Eucl) (j : ℕ) (fs : Fin j → bulk.Test),
        bulk.lawMom X j (fun i => bulk.act g (fs i)) = bulk.lawMom X j fs) →
      (∀ v : PhysSpace, bulk.isPosTime v → 0 ≤ bulk.pair 0 v v) →
      (∀ v : PhysSpace, bulk.centered v →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → bulk.pair t v v ≤ C * Real.exp (-bulk.decayRate * t)) →
      ∃ W : ReconstructedWightmanData bulk.Test PhysSpace, IsOSReconstructionOf W X)
    -- Section 5.1 inputs (discharging `hcompact_approx` and `hordered_wick`)
    (IsCompactTest : bulk.Test → Prop)
    (hcompact_L4 :
      ∀ (X : bulk.LimitLaw) (f : bulk.Test),
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
          (g : ℕ → bulk.Test) (A : ℕ → Ω → ℝ) (B : Ω → ℝ),
          μ Set.univ = 1 ∧
          (∀ n : ℕ, IsCompactTest (g n)) ∧
          (∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (A n) μ) ∧
          MeasureTheory.AEStronglyMeasurable B μ ∧
          (∀ n : ℕ, MeasureTheory.Integrable (fun ω => (A n ω) ^ 4) μ) ∧
          MeasureTheory.Integrable (fun ω => (B ω) ^ 4) μ ∧
          (∀ n : ℕ,
            bulk.lawMom X 1 (fun _ => g n) = ∫ ω, A n ω ∂μ ∧
            bulk.lawMom X 2 (fun _ => g n) = ∫ ω, (A n ω) ^ 2 ∂μ ∧
            bulk.lawMom X 3 (fun _ => g n) = ∫ ω, (A n ω) ^ 3 ∂μ ∧
            bulk.lawMom X 4 (fun _ => g n) = ∫ ω, (A n ω) ^ 4 ∂μ) ∧
          (bulk.lawMom X 1 (fun _ => f) = ∫ ω, B ω ∂μ ∧
           bulk.lawMom X 2 (fun _ => f) = ∫ ω, (B ω) ^ 2 ∂μ ∧
           bulk.lawMom X 3 (fun _ => f) = ∫ ω, (B ω) ^ 3 ∂μ ∧
           bulk.lawMom X 4 (fun _ => f) = ∫ ω, (B ω) ^ 4 ∂μ) ∧
          Filter.Tendsto (fun n => ∫ ω, (A n ω - B ω) ^ 4 ∂μ) Filter.atTop (nhds 0))
    (hslab_proxy_and_wick :
      ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → IsGaussianWightman W →
        ∀ g : bulk.Test, IsCompactTest g →
          ∃ (t_min t_max R Δ C_G M_g C_2 : ℝ)
            (g_fn : ℝ × (ℝ × ℝ) → ℝ)
            (G : (ℝ × (ℝ × ℝ)) → (ℝ × (ℝ × ℝ)) → ℝ)
            (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
            (Φ : (ℝ × (ℝ × ℝ) → ℝ) → Ω → ℝ),
            t_min < t_max ∧ 0 < R ∧ 0 < Δ ∧ Δ < 1 ∧ 0 ≤ C_G ∧ 0 ≤ M_g ∧ 0 ≤ C_2 ∧
            μ Set.univ = 1 ∧
            (∀ p, p ∈ Set.Icc t_min t_max ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) →
              |g_fn p| ≤ M_g) ∧
            (∀ p, p ∉ Set.Icc t_min t_max ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) →
              g_fn p = 0) ∧
            (bulk.lawMom X 1 (fun _ => g) = ∫ ω, Φ g_fn ω ∂μ ∧
             bulk.lawMom X 2 (fun _ => g) = ∫ ω, (Φ g_fn ω) ^ 2 ∂μ ∧
             bulk.lawMom X 3 (fun _ => g) = ∫ ω, (Φ g_fn ω) ^ 3 ∂μ ∧
             bulk.lawMom X 4 (fun _ => g) = ∫ ω, (Φ g_fn ω) ^ 4 ∂μ) ∧
            ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
              let N : ℕ := Nat.ceil ((t_max - t_min) / δ)
              let M : ℕ := N + 1
              let χ : Fin M → ℝ → ℝ := fun a t =>
                Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ) + 1) -
                Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ))
              let g_slab : Fin M → ℝ × (ℝ × ℝ) → ℝ := fun a p => χ a p.1 * g_fn p
              let S_a : Fin M → Set (ℝ × (ℝ × ℝ)) := fun a =>
                Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ) ×ˢ
                  (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
              let Y : Fin M → Ω → ℝ := fun a ω => Φ (g_slab a) ω - ∫ ω', Φ (g_slab a) ω' ∂μ
              (∀ ω : Ω, Φ (fun p => ∑ a : Fin M, g_slab a p) ω = ∑ a : Fin M, Φ (g_slab a) ω) ∧
              (∀ a : Fin M, MeasureTheory.AEStronglyMeasurable (Φ (g_slab a)) μ) ∧
              (∀ a : Fin M, MeasureTheory.Integrable (fun ω => (Φ (g_slab a) ω) ^ 4) μ) ∧
              (∀ a : Fin M,
                (∀ q ∈ S_a a, MeasureTheory.AEStronglyMeasurable
                  (fun p => |g_slab a p| * |g_slab a q| * G p q)
                  (MeasureTheory.volume.restrict (S_a a))) ∧
                (∀ q ∈ S_a a, ∀ p ∈ S_a a, 0 ≤ G p q) ∧
                (∀ q ∈ S_a a, ∀ p ∈ S_a a, p.2.1 ≠ q.2.1 → p.2.2 ≠ q.2.2 →
                  G p q ≤ C_G * ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2) ^ (-Δ)) ∧
                MeasureTheory.AEStronglyMeasurable
                  (fun q => ∫ p in S_a a, |g_slab a p| * |g_slab a q| * G p q)
                  (MeasureTheory.volume.restrict (S_a a)) ∧
                (∫ ω, (Y a ω) ^ 4 ∂μ) ≤
                  C_2 * (∫ q in S_a a, ∫ p in S_a a, |g_slab a p| * |g_slab a q| * G p q) ^ 2) ∧
              (∀ α : Fin 4 → Fin M,
                (∀ u v : Fin 4, u ≠ v →
                  Disjoint (Set.Icc (t_min + (((α u).1 : ℝ) - 1) * δ)
                                    (t_min + (((α u).1 : ℝ) + 1) * δ))
                           (Set.Icc (t_min + (((α v).1 : ℝ) - 1) * δ)
                                    (t_min + (((α v).1 : ℝ) + 1) * δ))) →
                (∫ ω, Y (α 0) ω * Y (α 1) ω * Y (α 2) ω * Y (α 3) ω ∂μ) =
                  (∫ ω, Y (α 0) ω * Y (α 1) ω ∂μ) * (∫ ω, Y (α 2) ω * Y (α 3) ω ∂μ) +
                  (∫ ω, Y (α 0) ω * Y (α 2) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 3) ω ∂μ) +
                  (∫ ω, Y (α 0) ω * Y (α 3) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 2) ω ∂μ)))
    -- Section 3 & 4: ExteriorComparisonSystem family + concrete torus spectra + Section 4 (torus spectrum) inputs
    (E : ∀ ν : ℝ, 0 < ν → ν < bulk.spectralLowerEdge bulk.centered → ExteriorComparisonSystem reg seq)
    (hE_ν : ∀ ν (h1 : 0 < ν) (h2 : ν < bulk.spectralLowerEdge bulk.centered), (E ν h1 h2).ν = ν)
    (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
        (torusConfig_card_pos seq k w1 w2 hw1 hw2))
    (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
    (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ)
    (isConcrete : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
        (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2))
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (k_loc w_loc : ℕ)
    (h_mid_reindex_and_huang :
      ∀ (h1 : 0 < bulk.spectralLowerEdge bulk.centered / 2)
        (h2 : bulk.spectralLowerEdge bulk.centered / 2 < bulk.spectralLowerEdge bulk.centered),
        let E_half := E (bulk.spectralLowerEdge bulk.centered / 2) h1 h2
        ∀ (K w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          1 ≤ K → w_loc ≤ w → k_loc ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          16 ≤ lw →
          let d : ℝ := (lw : ℝ) / 8
          ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → 2 * lw ≤ t →
            letI : NeZero (w1 * seq.R k) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
            letI : NeZero (w2 * seq.R k) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
            letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
            let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            let R := seq.R k
            let m1 : ℕ := (R * lw) / 2
            let m2 : ℕ := R * lw + (t * R - R * lw) / 2
            let r_s : ℕ := 4 * R
            let r_L : ℕ := (lw * R + 7) / 8
            let A_pat : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a =>
              let ij := finProdFinEquiv.symm a
              Finset.univ.filter (fun x => x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
            let L_pat : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R) := fun b =>
              let sb := finProdFinEquiv.symm b
              let ij := finProdFinEquiv.symm sb.2
              let mz := if sb.1.1 = 0 then m1 else m2
              Finset.univ.filter (fun x => x.2.2.val = mz ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
            let Int_L : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R) := fun b =>
              let sb := finProdFinEquiv.symm b
              let ij := finProdFinEquiv.symm sb.2
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              let cz : ZMod (t * R) := (((if sb.1.1 = 0 then m1 else m2) : ℕ) : ZMod (t * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val < r_L ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val < r_L ∧
                min (x.2.2 - cz).val (cz - x.2.2).val < r_L)
            let S_L : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R) := fun b =>
              let sb := finProdFinEquiv.symm b
              let ij := finProdFinEquiv.symm sb.2
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              let cz : ZMod (t * R) := (((if sb.1.1 = 0 then m1 else m2) : ℕ) : ZMod (t * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val ≤ r_L ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val ≤ r_L ∧
                min (x.2.2 - cz).val (cz - x.2.2).val ≤ r_L ∧
                ¬(min (x.1 - c1).val (c1 - x.1).val < r_L ∧
                  min (x.2.1 - c2).val (c2 - x.2.1).val < r_L ∧
                  min (x.2.2 - cz).val (cz - x.2.2).val < r_L))
            let Int_s : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a =>
              let ij := finProdFinEquiv.symm a
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val < r_s ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
                min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s)
            let S_s : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a =>
              let ij := finProdFinEquiv.symm a
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val ≤ r_s ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val ≤ r_s ∧
                min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ r_s ∧
                ¬(min (x.1 - c1).val (c1 - x.1).val < r_s ∧
                  min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
                  min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s))
            (∀ b : Fin (2 * (w1 * w2)),
              ∃ (V_ref : Type) (_ : Fintype V_ref) (_ : DecidableEq V_ref)
                (M_ref : FiniteIsingModel V_ref)
                (Int_ref Bd_ref U_ref : Finset V_ref)
                (eInt : Int_L b ≃ Int_ref) (eBd : S_L b ≃ Bd_ref)
                (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
                (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
                (D_L : BIdx → Set (E_half.Ω k)),
                U_ref ⊆ Int_ref ∧ Disjoint Int_ref Bd_ref ∧
                (∀ x ∈ Int_ref, ∀ y : V_ref, y ∉ Int_ref ∪ Bd_ref → M_ref.J x y = 0) ∧
                (∀ x y : Int_L b, Mbox.J x.1 y.1 = M_ref.J (eInt x).1 (eInt y).1) ∧
                (∀ (x : Int_L b) (y : S_L b), Mbox.J x.1 y.1 = M_ref.J (eInt x).1 (eBd y).1) ∧
                (∀ x : Int_L b, Mbox.h x.1 = M_ref.h (eInt x).1) ∧
                (∀ x : Int_L b, x.1 ∈ L_pat b ↔ (eInt x).1 ∈ U_ref) ∧
                (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                  0 < (E_half.prob k (A_L u)).toReal) ∧
                (∀ idx : BIdx,
                  @MeasurableSet (E_half.Ω k)
                    (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                  0 < (E_half.prob k (D_L idx)).toReal) ∧
                (∀ (u : Bool) (b_ref : SpinConfig Bd_ref),
                  ∃ idx : BIdx,
                    M_ref.condExpect Bd_ref b_ref
                      (fun σ => if ∀ v : U_ref, σ v.1 = u then (1 : ℝ) else 0) =
                    (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                      (E_half.prob k (D_L idx)).toReal)) ∧
            (∀ (i : SpinConfig (torusBoxRow0 w1 w2 t R)) (a : Fin (w1 * w2))
               (hA_union : Finset.univ.biUnion A_pat = torusBoxRow0 w1 w2 t R),
              let C_a := prefixSubset A_pat a.1
              let τ_a := restrictToPrefix A_pat hA_union i a.1
              let M_a := pinnedPrefixModel Mbox C_a τ_a
              let D_a := A_pat a
              let τD := restrictToPatch A_pat hA_union i a
              ∃ (V_s : Type) (_ : Fintype V_s) (_ : DecidableEq V_s)
                (M_s : FiniteIsingModel V_s)
                (Int_s_ref Bd_s_ref D_s_ref : Finset V_s)
                (eInt_s : Int_s a ≃ Int_s_ref) (eBd_s : S_s a ≃ Bd_s_ref)
                (τD_ref : SpinConfig D_s_ref),
                D_s_ref ⊆ Int_s_ref ∧ Disjoint Int_s_ref Bd_s_ref ∧
                (∀ x ∈ Int_s_ref, ∀ y : V_s, y ∉ Int_s_ref ∪ Bd_s_ref → M_s.J x y = 0) ∧
                (∀ x y : Int_s a, M_a.J x.1 y.1 = M_s.J (eInt_s x).1 (eInt_s y).1) ∧
                (∀ (x : Int_s a) (y : S_s a), M_a.J x.1 y.1 = M_s.J (eInt_s x).1 (eBd_s y).1) ∧
                (∀ x : Int_s a, M_a.h x.1 = M_s.h (eInt_s x).1) ∧
                (∀ x : Int_s a, x.1 ∈ D_a ↔ (eInt_s x).1 ∈ D_s_ref) ∧
                (∀ (x : Int_s a) (hx₁ : x.1 ∈ D_a) (hx₂ : (eInt_s x).1 ∈ D_s_ref),
                  τD ⟨x.1, hx₁⟩ = τD_ref ⟨(eInt_s x).1, hx₂⟩) ∧
                ∀ b_ref : SpinConfig Bd_s_ref,
                  c_lo * (∑ σ ∈ pinConfigs D_s_ref τD_ref, M_s.prob σ) *
                      (∑ σ ∈ pinConfigs Bd_s_ref b_ref, M_s.prob σ) ≤
                    M_s.jointMarginalProb D_s_ref Bd_s_ref τD_ref b_ref ∧
                  M_s.jointMarginalProb D_s_ref Bd_s_ref τD_ref b_ref ≤
                    c_hi * (∑ σ ∈ pinConfigs D_s_ref τD_ref, M_s.prob σ) *
                      (∑ σ ∈ pinConfigs Bd_s_ref b_ref, M_s.prob σ)))
    (h_square_reindex :
      ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < bulk.spectralLowerEdge bulk.centered),
        ∃ k_pat w_pat : ℕ,
          ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → max w_pat 8 ≤ w →
            letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
            let R : ℕ := seq.R k
            let l : ℕ := w / 4
            let d : ℝ := (l : ℝ) - 1
            let rad : ℕ := (l - 1) * R
            let RefBd : Finset (Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)) :=
              Finset.univ.filter (fun u =>
                u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨
                u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
                u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
            ∃ (V_ref : Type) (_ : Fintype V_ref) (_ : DecidableEq V_ref)
              (M_ref : FiniteIsingModel V_ref)
              (Int_ref Bd_ref U_ref : Finset V_ref)
              (eBd_ref : RefBd ≃ Bd_ref)
              (g_p : Fin (w * w) → (E ν hν0 hνm).Geom k d)
              (A_p : Fin (w * w) → Bool → Set ((E ν hν0 hνm).Ω k))
              (D_p : Fin (w * w) → SpinConfig RefBd → Set ((E ν hν0 hνm).Ω k))
              (t0 : ℕ),
              U_ref ⊆ Int_ref ∧ Disjoint Int_ref Bd_ref ∧
              (∀ x ∈ Int_ref, ∀ y : V_ref, y ∉ Int_ref ∪ Bd_ref → M_ref.J x y = 0) ∧
              (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                      0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
              (∀ j b_ref, @MeasurableSet ((E ν hν0 hνm).Ω k)
                  (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j)))
                  (D_p j b_ref) ∧
                  0 < ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal ∧
                  0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b_ref)).toReal ∧
                  0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b_ref)).toReal) ∧
              (∀ j e (b_ref : SpinConfig RefBd),
                M_ref.condExpect Bd_ref (fun v => b_ref (eBd_ref.symm v))
                  (fun σ => if ∀ v : U_ref, σ v.1 = e then (1 : ℝ) else 0) =
                ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j b_ref)).toReal /
                  ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal) ∧
              ∀ (t : ℕ) (ht : 1 ≤ t), max t0 (2 * l) ≤ t →
                letI : NeZero (t * R) := neZero_mul_of_ge ht (seq.R_ge_three k)
                let Mbox := torusBoxModel w w t R hw hw ht (seq.R_ge_three k)
                  (seq.β k) (seq.h k) (seq.β_pos k).le
                ∀ (j : Fin (w * w)),
                  let ij := finProdFinEquiv.symm j
                  let U_j : Finset (TorusBox w w t R) :=
                    Finset.univ.filter (fun x =>
                      x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
                  let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
                  let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
                  let Int_j : Finset (TorusBox w w t R) :=
                    Finset.univ.filter (fun x =>
                      min (x.1 - c1).val (c1 - x.1).val < rad ∧
                      min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
                      min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad)
                  let Bd_j : Finset (TorusBox w w t R) :=
                    Finset.univ.filter (fun x =>
                      min (x.1 - c1).val (c1 - x.1).val ≤ rad ∧
                      min (x.2.1 - c2).val (c2 - x.2.1).val ≤ rad ∧
                      min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ rad ∧
                      ¬(min (x.1 - c1).val (c1 - x.1).val < rad ∧
                        min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
                        min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad))
                  ∀ (hembed : ∀ u : RefBd,
                      (c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                       c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                       (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))) ∈ Bd_j),
                    ∃ (eInt : Int_j ≃ Int_ref) (eBd : Bd_j ≃ Bd_ref),
                      (∀ u : RefBd,
                        eBd ⟨(c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                              c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                              (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))), hembed u⟩ =
                          eBd_ref u) ∧
                      (∀ x y : Int_j, Mbox.J x.1 y.1 = M_ref.J (eInt x).1 (eInt y).1) ∧
                      (∀ (x : Int_j) (y : Bd_j), Mbox.J x.1 y.1 = M_ref.J (eInt x).1 (eBd y).1) ∧
                      (∀ x : Int_j, Mbox.h x.1 = M_ref.h (eInt x).1) ∧
                      (∀ x : Int_j, x.1 ∈ U_j ↔ (eInt x).1 ∈ U_ref))
    -- Section 4.2 inputs (concentric cubes for Lemma 4.2, feeding Section 5.2)
    (Obs : Type) (normInf : Obs → ℝ) (normInf_nonneg : ∀ G, 0 ≤ normInf G)
    (AdmissibleSpan : ℕ → Obs → Prop)
    (expCyl expCube : ℕ → ℕ → Obs → ℝ) (expBulk : ℕ → Obs → ℝ)
    (k_c42 w_c42 : ℕ)
    (h_local_concentric_dlr :
      ∀ (h1 : 0 < bulk.spectralLowerEdge bulk.centered / 2)
        (h2 : bulk.spectralLowerEdge bulk.centered / 2 < bulk.spectralLowerEdge bulk.centered),
        let E_half := E (bulk.spectralLowerEdge bulk.centered / 2) h1 h2
        ∀ (k w : ℕ), k_c42 ≤ k → ∀ (hw : max w_c42 100 ≤ w),
          let R := seq.R k
          let hw1 : 1 ≤ w :=
            Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w_c42 100) hw))
          letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
          let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          let r_A : ℕ := (7 * w * R) / 20
          let r_L : ℕ := (8 * w * R) / 20
          let r_B : ℕ := (9 * w * R) / 20
          let rad_L : ℕ := (w * R + 39) / 40
          let rad_s : ℕ := 4 * R
          let s_A : ℕ := (2 * r_A) / R + 1
          let s_L : ℕ := (2 * r_L) / R + 1
          let p : ℕ := s_A * s_A * s_A
          let q : ℕ := 6 * (s_L * s_L)
          let d : ℝ := (w : ℝ) / 40
          let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
          let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
            fun u =>
              (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
               ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
               ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
          let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
            max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
          let A0 := (Finset.univ.filter (fun u => centerDist u ≤ r_A)).image emb0
          let A_pat0 : Fin p → Finset (TorusBox w w w R) := fun a =>
            let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
            let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
            (Finset.univ.filter (fun u =>
              centerDist u ≤ r_A ∧
              (u.1.1 - (r_B - r_A)) / R = p1.1.1 ∧
              (u.2.1.1 - (r_B - r_A)) / R = p1.2.1 ∧
              (u.2.2.1 - (r_B - r_A)) / R = p12.2.1)).image emb0
          let L_pat0 : Fin q → Finset (TorusBox w w w R) := fun b =>
            let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
            let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
            let faceP : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → Prop := fun u =>
              if fb.1.1 = 0 then u.1.1 = r_B - r_L ∧ distNat u.2.1.1 r_B ≤ r_L ∧ distNat u.2.2.1 r_B ≤ r_L
              else if fb.1.1 = 1 then u.1.1 = r_B + r_L ∧ distNat u.2.1.1 r_B ≤ r_L ∧ distNat u.2.2.1 r_B ≤ r_L
              else if fb.1.1 = 2 then distNat u.1.1 r_B < r_L ∧ u.2.1.1 = r_B - r_L ∧ distNat u.2.2.1 r_B ≤ r_L
              else if fb.1.1 = 3 then distNat u.1.1 r_B < r_L ∧ u.2.1.1 = r_B + r_L ∧ distNat u.2.2.1 r_B ≤ r_L
              else if fb.1.1 = 4 then distNat u.1.1 r_B < r_L ∧ distNat u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B - r_L
              else distNat u.1.1 r_B < r_L ∧ distNat u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B + r_L
            let t1 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
              if fb.1.1 < 2 then u.2.1.1 else u.1.1
            let t2 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
              if fb.1.1 < 4 then u.2.2.1 else u.2.1.1
            (Finset.univ.filter (fun u =>
              faceP u ∧
              (t1 u - (r_B - r_L)) / R = ij.1.1 ∧
              (t2 u - (r_B - r_L)) / R = ij.2.1)).image emb0
          let S_L0 : Fin q → Finset (TorusBox w w w R) := fun b =>
            let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
            let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
            let c1 : ℕ := r_B - r_L + ij.1.1 * R
            let c2 : ℕ := r_B - r_L + ij.2.1 * R
            let cb : ℕ × ℕ × ℕ :=
              if fb.1.1 = 0 then (r_B - r_L, c1, c2)
              else if fb.1.1 = 1 then (r_B + r_L, c1, c2)
              else if fb.1.1 = 2 then (c1, r_B - r_L, c2)
              else if fb.1.1 = 3 then (c1, r_B + r_L, c2)
              else if fb.1.1 = 4 then (c1, c2, r_B - r_L)
              else (c1, c2, r_B + r_L)
            (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
              max (distNat u.1.1 cb.1) (max (distNat u.2.1.1 cb.2.1) (distNat u.2.2.1 cb.2.2)) = rad_L)).image emb0
          let S_s0 : Fin p → Finset (TorusBox w w w R) := fun a =>
            let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
            let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
            let c1 : ℕ := r_B - r_A + p1.1.1 * R
            let c2 : ℕ := r_B - r_A + p1.2.1 * R
            let c3 : ℕ := r_B - r_A + p12.2.1 * R
            (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
              max (distNat u.1.1 c1) (max (distNat u.2.1.1 c2) (distNat u.2.2.1 c3)) = rad_s)).image emb0
          (∀ b : Fin q,
            ∃ (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
              (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
              (D_L : BIdx → Set (E_half.Ω k)),
              (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧ 0 < (E_half.prob k (A_L u)).toReal) ∧
              (∀ idx : BIdx,
                @MeasurableSet (E_half.Ω k) (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                0 < (E_half.prob k (D_L idx)).toReal) ∧
              (∀ (u : Bool) (b_cfg : SpinConfig (S_L0 b)),
                ∃ idx : BIdx,
                  M0.condExpect (S_L0 b) b_cfg
                    (fun σ => if ∀ v : L_pat0 b, σ v.1 = u then (1 : ℝ) else 0) =
                  (E_half.prob k (A_L u ∩ D_L idx)).toReal / (E_half.prob k (D_L idx)).toReal)) ∧
          (∀ (hA0_u : Finset.univ.biUnion A_pat0 = A0) (i0 : SpinConfig A0) (a : Fin p),
            let C_a0 := prefixSubset A_pat0 a.1
            let τ_a0 := restrictToPrefix A_pat0 hA0_u i0 a.1
            let M0_a := pinnedPrefixModel M0 C_a0 τ_a0
            let D_a0 := A_pat0 a
            let τD0 := restrictToPatch A_pat0 hA0_u i0 a
            ∃ m_s : ℝ, 0 < m_s ∧
              ∀ b_cfg : SpinConfig (S_s0 a),
                m_s ≤ M0_a.condExpect (S_s0 a) b_cfg
                  (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ∧
                M0_a.condExpect (S_s0 a) b_cfg
                  (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ≤ (c_hi / c_lo) * m_s))
    (h_obs_dlr :
      ∀ (k w : ℕ), k_c42 ≤ k → ∀ (hw : max w_c42 100 ≤ w),
        ∀ G : Obs, AdmissibleSpan w G →
          let R := seq.R k
          let hw1 : 1 ≤ w :=
            Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w_c42 100) hw))
          letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
          let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          let r_A : ℕ := (7 * w * R) / 20
          let r_B : ℕ := (9 * w * R) / 20
          let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
          let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
            fun u =>
              (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
               ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
               ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
          let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
            max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
          let B0 := (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
          ∃ (f_G : SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) → ℝ)
            (lam_cyl lam_cube lam_bulk : SpinConfig B0 → ℝ),
            (∀ τ, |f_G τ| ≤ normInf G) ∧
            (∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) → f_G τ₁ = f_G τ₂) ∧
            (∀ j, 0 ≤ lam_cyl j) ∧ (∑ j : SpinConfig B0, lam_cyl j) = 1 ∧
            (∀ j, 0 ≤ lam_cube j) ∧ (∑ j : SpinConfig B0, lam_cube j) = 1 ∧
            (∀ j, 0 ≤ lam_bulk j) ∧ (∑ j : SpinConfig B0, lam_bulk j) = 1 ∧
            expCyl k w G = ∑ j : SpinConfig B0, lam_cyl j *
              M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) ∧
            expCube k w G = ∑ j : SpinConfig B0, lam_cube j *
              M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) ∧
            expBulk k G = ∑ j : SpinConfig B0, lam_bulk j *
              M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))))
    -- Section 5.2 inputs (spectral fibers + pointwise fixed-`w` bulk convergence)
    (massSpec : Set ℝ) (multiplicity : ℝ → ℕ∞)
    (massSpec_ge_m : ∀ lam ∈ massSpec, bulk.spectralLowerEdge bulk.centered ≤ lam)
    (multiplicity_pos : ∀ lam ∈ massSpec, 0 < multiplicity lam)
    (fiber : ∀ (b : ℝ), bulk.spectralLowerEdge bulk.centered ≤ b →
      b < 2 * bulk.spectralLowerEdge bulk.centered → SpectralFiberSystem)
    (fiber_m : ∀ b h1 h2, (fiber b h1 h2).m = bulk.spectralLowerEdge bulk.centered)
    (fiber_b : ∀ b h1 h2, (fiber b h1 h2).b = b)
    (fiber_spec : ∀ b h1 h2, (fiber b h1 h2).massSpec = massSpec)
    (fiber_mult : ∀ b h1 h2, (fiber b h1 h2).multiplicity = multiplicity)
    (h_cyl_obs_rep_pointwise :
      ∀ (b : ℝ) (h1 : bulk.spectralLowerEdge bulk.centered ≤ b)
        (h2 : b < 2 * bulk.spectralLowerEdge bulk.centered),
        ∀ (y0 y a t ε : ℝ), b < y0 → y0 < y → y < 2 * bulk.spectralLowerEdge bulk.centered → 0 < a →
          b ^ 2 + 2 * a ^ 2 < y0 ^ 2 → 0 < t → 0 < ε →
          ∀ (n : ℕ), 1 ≤ n →
          ∀ (e : Fin n → (fiber b h1 h2).Fiber),
            (∀ lam p1 p2 : ℝ, bulk.spectralLowerEdge bulk.centered ≤ lam → lam ≤ b →
              |p1| ≤ a → |p2| ≤ a → Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0) →
            (∀ i j : Fin n, ∀ k1 k2 l1 l2 : ℤ,
              ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
                (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
                  star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
                    spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) *
                (fiber b h1 h2).innerK (e i) (e j) =
              if (i = j ∧ k1 = l1 ∧ k2 = l2) then 1 else 0) →
            ∃ (B_obs : ℝ) (w_s : ℕ),
              0 ≤ B_obs ∧
              ∀ (j : ℕ), w_s ≤ 2 ^ j →
                let w := 2 ^ j
                have hw : 1 ≤ w := Nat.one_le_two_pow
                let d := Nat.floor (a * (w : ℝ) / (4 * Real.pi))
                (∀ i : Fin d,
                  let k : ℤ := (i : ℤ) - ((d / 2 : ℕ) : ℤ)
                  |(k : ℝ)| ≤ (d : ℝ) / 2 ∧ |(k : ℝ) * (Real.pi / a)| ≤ (w : ℝ) / 8) →
                ∃ (v_grid aVec_grid : (Fin n × Fin d × Fin d) → PhysSpace)
                  (T_H : PhysSpace →L[ℂ] PhysSpace)
                  (G0_re G0_im Gt_re Gt_im :
                    ℕ → (Fin n × Fin d × Fin d) → (Fin n × Fin d × Fin d) → Obs),
                  (∀ p q, @inner ℂ PhysSpace _ (v_grid p) (v_grid q) = if p = q then 1 else 0) ∧
                  (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) ∧
                  (∀ p, Real.exp (-t * y0) ≤ (@inner ℂ PhysSpace _ (v_grid p) (T_H (v_grid p))).re) ∧
                  (∀ p, ‖aVec_grid p - v_grid p‖ ≤ ε) ∧
                  -- Pointwise fixed-`w` bulk convergence as `k → ∞` (finite intersection gives a single `k_s`)
                  (∀ p q : Fin n × Fin d × Fin d,
                    Filter.Tendsto (fun k => (⟨expBulk k (G0_re k p q), expBulk k (G0_im k p q)⟩ : ℂ))
                      Filter.atTop (nhds (@inner ℂ PhysSpace _ (aVec_grid p) (aVec_grid q))) ∧
                    Filter.Tendsto (fun k => (⟨expBulk k (Gt_re k p q), expBulk k (Gt_im k p q)⟩ : ℂ))
                      Filter.atTop (nhds (@inner ℂ PhysSpace _ (aVec_grid p) (T_H (aVec_grid q))))) ∧
                  ∃ k_s : ℕ, ∀ k : ℕ, k_s ≤ k →
                    letI := prod_neZero_of_pos seq k w hw
                    let P := markovKernelOfPerron
                      (torusTransferMatrix w w (seq.R k) (seq.β k) (seq.h k))
                      (perron k w w hw hw) (perronVec k w w hw hw)
                    let π := stationaryLawOfPerron (perronVec k w w hw hw)
                    let h_t := Nat.floor ((seq.R k : ℝ) * t)
                    ∃ (L : ℕ)
                      (F : (Fin n × Fin d × Fin d) →
                        (Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k))) → ℂ),
                      (∀ p path, ‖F p path‖ ≤ B_obs) ∧
                      ∀ p q : Fin n × Fin d × Fin d,
                        let E_cyl : ℕ → ℂ := fun h =>
                          ∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
                          ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
                            ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
                              (P ^ h) (pathL (Fin.last L)) (pathR 0) *
                              (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
                            star (F p (fun m => pathL m.rev)) * F q pathR
                        AdmissibleSpan w (G0_re k p q) ∧ normInf (G0_re k p q) ≤ B_obs ^ 2 ∧
                        expCyl k w (G0_re k p q) = (E_cyl 0).re ∧
                        AdmissibleSpan w (G0_im k p q) ∧ normInf (G0_im k p q) ≤ B_obs ^ 2 ∧
                        expCyl k w (G0_im k p q) = (E_cyl 0).im ∧
                        AdmissibleSpan w (Gt_re k p q) ∧ normInf (Gt_re k p q) ≤ B_obs ^ 2 ∧
                        expCyl k w (Gt_re k p q) = (E_cyl h_t).re ∧
                        AdmissibleSpan w (Gt_im k p q) ∧ normInf (Gt_im k p q) ≤ B_obs ^ 2 ∧
                        expCyl k w (Gt_im k p q) = (E_cyl h_t).im)
    -- Section 5.3 inputs (`#106` polynomial temperedness + 3D shell disintegration + linear shell weight)
    (spinCov : ℝ → ℝ) (spinCov3D : ℝ × ℝ × ℝ → ℂ)
    (spinMeasure : MeasureTheory.Measure ℝ) (N_temp : ℕ)
    (spinMeasure_supported : ∀ U : Set ℝ, MeasurableSet U → Disjoint U massSpec →
      spinMeasure U = 0)
    (h_spin_temp : MeasureTheory.IntegrableOn (fun lam : ℝ => ((1 + lam) ^ N_temp)⁻¹)
      (Set.Ici (bulk.spectralLowerEdge bulk.centered)) spinMeasure)
    (h_spin_3d_disint :
      ∀ (t x1 x2 : ℝ), 0 < t →
        spinCov3D (t, x1, x2) =
          ∫ lam in Set.Ici (bulk.spectralLowerEdge bulk.centered),
            (∫ p : ℝ × ℝ,
              Complex.exp ((-(t * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) +
                Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ)) /
              (((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ))
            ∂spinMeasure)
    (h_spin_axis : ∀ r : ℝ, 0 < r → (spinCov r : ℂ) = spinCov3D (r, 0, 0))
    (linShellWeight : PhysSpace → ℝ → (ℝ × ℝ) → ℝ)
    (h_linShell : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      Measurable (fun x : ℝ × (ℝ × ℝ) => linShellWeight w x.1 x.2) ∧
      (∀ lam p, 0 ≤ linShellWeight w lam p) ∧
      MeasureTheory.Integrable (fun x : ℝ × (ℝ × ℝ) => linShellWeight w x.1 x.2)
        (spinMeasure.prod MeasureTheory.volume) ∧
      (∀ t : ℝ, 0 ≤ t →
        bulk.pair t w w =
          ∫ x : ℝ × (ℝ × ℝ),
            Real.exp (-t * Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) *
              linShellWeight w x.1 x.2 ∂(spinMeasure.prod MeasureTheory.volume)))
    -- Section 5.4 inputs (`N = 2` IBP + velocity-partition swap-Wick → Cook / boost / Gram)
    (embed : DenseSub →ₗ[ℂ] FockSpace) (embed_dense : DenseRange embed)
    (embed_norm : ∀ ψ : DenseSub, ‖embed ψ‖ = ‖ψ‖)
    (VacOneSpace : Set FockSpace) (vacOne_nonempty : ∃ x ∈ VacOneSpace, x ≠ 0)
    (natFull : FockSpace →L[ℂ] PhysSpace)
    (poincare_nonempty : Nonempty Poincare)
    (U_dense : Poincare → DenseSub → DenseSub)
    (U_fock_act : Poincare → (FockSpace →L[ℂ] FockSpace))
    (U_phys_act : Poincare → (PhysSpace →L[ℂ] PhysSpace))
    (embed_U : ∀ g ψ, embed (U_dense g ψ) = U_fock_act g (embed ψ))
    (cook : ℝ → (DenseSub →ₗ[ℂ] PhysSpace))
    (cookDeriv : ℝ → DenseSub → PhysSpace)
    (cook_hasDerivAt : ∀ (ψ : DenseSub) (t : ℝ),
      HasDerivAt (fun s : ℝ => cook s ψ) (cookDeriv t ψ) t)
    (hcook_ibp :
      ∀ ψ : DenseSub,
        ∃ (M0 : ℝ) (K : ℕ) (a b : Fin K → ℝ) (φ φ' : Fin K → ℝ → ℝ) (h : Fin K → Fin 3 → ℝ → ℂ),
          0 ≤ M0 ∧ (∀ t : ℝ, |t| ≤ 1 → ‖cookDeriv t ψ‖ ≤ M0) ∧
          (∀ j : Fin K, a j ≤ b j) ∧
          (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ j) (φ' j k) k) ∧
          (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), φ' j k ≠ 0) ∧
          (∀ j : Fin K, ContinuousOn (φ j) (Set.Icc (a j) (b j))) ∧
          (∀ j : Fin K, ∀ m : Fin 3, ContinuousOn (h j m) (Set.Icc (a j) (b j))) ∧
          (∀ j : Fin K, ∀ m : Fin 2, ∀ k ∈ Set.Icc (a j) (b j),
            HasDerivAt (fun x => h j m.castSucc x / (Complex.I * (φ' j x : ℂ))) (h j m.succ k) k) ∧
          (∀ j : Fin K, ∀ m : Fin 2, h j m.castSucc (a j) = 0 ∧ h j m.castSucc (b j) = 0) ∧
          (∀ t : ℝ, 1 ≤ |t| →
            ‖cookDeriv t ψ‖ ≤ ∑ j : Fin K,
              ‖∫ k in a j..b j, h j 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ j k : ℂ))‖))
    (gen : ι → DenseSub) (deg : ι → ℕ)
    (hgen_span : ∀ ψ : DenseSub, ∃ (k : ℕ) (c : Fin k → ℂ) (idx : Fin k → ι),
      ψ = ∑ a : Fin k, c a • gen (idx a))
    (hgen_wick :
      ∀ i j : ι,
        (deg i = deg j →
          ∃ (P : ℕ) (ψ_v φ_v : Fin (deg i) → PhysSpace)
            (ψ_p φ_p : Fin (deg i) → Fin P → PhysSpace)
            (B_term C_term : ℝ → (Fin (deg i) → Fin P) → PhysSpace)
            (K : ℝ) (η : ℝ → ℝ),
            1 ≤ K ∧ (∀ t, 0 ≤ η t) ∧
            Filter.Tendsto η Filter.atBot (nhds 0) ∧
            Filter.Tendsto η Filter.atTop (nhds 0) ∧
            @inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)) =
              ((Nat.factorial (deg i) : ℝ) : ℂ) * bosonicSymInner ψ_v φ_v ∧
            (∀ a : Fin (deg i), ψ_v a = ∑ p : Fin P, ψ_p a p) ∧
            (∀ a : Fin (deg i), φ_v a = ∑ p : Fin P, φ_p a p) ∧
            (∀ t : ℝ, cook t (gen i) = ∑ α : Fin (deg i) → Fin P, B_term t α) ∧
            (∀ t : ℝ, cook t (gen j) = ∑ β : Fin (deg i) → Fin P, C_term t β) ∧
            (∀ (t : ℝ) (α β : Fin (deg i) → Fin P),
              (∃ σ : Equiv.Perm (Fin (deg i)),
                ‖@inner ℂ PhysSpace _ (B_term t α) (C_term t β) -
                  ∏ a : Fin (deg i),
                    @inner ℂ PhysSpace _ (ψ_p a (α a)) (φ_p (σ a) (β (σ a)))‖ ≤
                  ((((deg i) * ((deg i) - 1) / 2 : ℕ) : ℝ) +
                    2 * ((deg i) : ℝ) ^ 2 * K ^ (deg i)) * η t ∧
                ∀ τ : Equiv.Perm (Fin (deg i)), τ ≠ σ →
                  (∏ a : Fin (deg i),
                    @inner ℂ PhysSpace _ (ψ_p a (α a)) (φ_p (τ a) (β (τ a)))) = 0) ∨
              (‖@inner ℂ PhysSpace _ (B_term t α) (C_term t β)‖ ≤ (2 * ((deg i) : ℝ)) * η t ∧
                ∀ τ : Equiv.Perm (Fin (deg i)),
                  (∏ a : Fin (deg i),
                    @inner ℂ PhysSpace _ (ψ_p a (α a)) (φ_p (τ a) (β (τ a)))) = 0))) ∧
        (deg i ≠ deg j →
          @inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)) = 0 ∧
          ∃ (P : ℕ) (B_term : ℝ → (Fin (deg i) → Fin P) → PhysSpace)
            (C_term : ℝ → (Fin (deg j) → Fin P) → PhysSpace) (η : ℝ → ℝ),
            Filter.Tendsto η Filter.atBot (nhds 0) ∧
            Filter.Tendsto η Filter.atTop (nhds 0) ∧
            (∀ t : ℝ, cook t (gen i) = ∑ α : Fin (deg i) → Fin P, B_term t α) ∧
            (∀ t : ℝ, cook t (gen j) = ∑ β : Fin (deg j) → Fin P, C_term t β) ∧
            (∀ t α β, ‖@inner ℂ PhysSpace _ (B_term t α) (C_term t β)‖ ≤
              ((deg i + deg j : ℕ) : ℝ) * η t)))
    (IsVacOrOneDense : DenseSub → Prop)
    (cook_nat_vac_one : ∀ t : ℝ, ∀ ψ : DenseSub, IsVacOrOneDense ψ → cook t ψ = natFull (embed ψ))
    (vacOne_in_closure : VacOneSpace ⊆ closure (embed '' {ψ : DenseSub | IsVacOrOneDense ψ}))
    (boostInterp : Poincare → ℝ → ℝ → DenseSub → PhysSpace)
    (boostInterpDeriv : Poincare → ℝ → ℝ → DenseSub → PhysSpace)
    (boostInterp_zero : ∀ g t ψ, boostInterp g t 0 ψ = U_phys_act g (cook t ψ))
    (boostInterp_one : ∀ g t ψ, boostInterp g t 1 ψ = cook t (U_dense g ψ))
    (boostInterp_hasDerivAt : ∀ g t ψ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => boostInterp g t u ψ) (boostInterpDeriv g t s ψ) s)
    (hboost_ibp :
      ∀ g ψ,
        ∃ (M0 M2_cap : ℝ), 0 ≤ M0 ∧ 0 ≤ M2_cap ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            (∀ t : ℝ, |t| ≤ 1 → ‖boostInterpDeriv g t s ψ‖ ≤ M0) ∧
            ∃ (K : ℕ) (a b : Fin K → ℝ) (φ φ' : Fin K → ℝ → ℝ) (h : Fin K → Fin 3 → ℝ → ℂ),
              (∀ j : Fin K, a j ≤ b j) ∧
              (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ j) (φ' j k) k) ∧
              (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), φ' j k ≠ 0) ∧
              (∀ j : Fin K, ContinuousOn (φ j) (Set.Icc (a j) (b j))) ∧
              (∀ j : Fin K, ∀ m : Fin 3, ContinuousOn (h j m) (Set.Icc (a j) (b j))) ∧
              (∀ j : Fin K, ∀ m : Fin 2, ∀ k ∈ Set.Icc (a j) (b j),
                HasDerivAt (fun x => h j m.castSucc x / (Complex.I * (φ' j x : ℂ))) (h j m.succ k) k) ∧
              (∀ j : Fin K, ∀ m : Fin 2, h j m.castSucc (a j) = 0 ∧ h j m.castSucc (b j) = 0) ∧
              (∑ j : Fin K, ∫ k in a j..b j, ‖h j (Fin.last 2) k‖) ≤ M2_cap ∧
              (∀ t : ℝ, 1 ≤ |t| →
                ‖boostInterpDeriv g t s ψ‖ ≤ ∑ j : Fin K,
                  ‖∫ k in a j..b j, h j 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ j k : ℂ))‖))
    (w_scat : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
    (hw_cont : Continuous w_scat) (hw_nn : ∀ q, 0 ≤ w_scat q)
    (hw_pos : ∀ q, q.1 ≠ q.2 → 0 < w_scat q) :
    let m : ℝ := bulk.spectralLowerEdge bulk.centered
    let μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
      MeasureTheory.volume.withDensity (fun q => ENNReal.ofReal
        (w_scat q / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
          Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))))
    (∀ h : ℝ, 0 < h → ∃ lam ∈ massSpec, lam < m + h) ∧
    ((∃ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        (∀ f : bulk.Test,
          Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) ∧
        IsOSReconstructionOf W X ∧ ¬ IsGaussianWightman W) ∧
      (∀ v : PhysSpace,
        (∀ t : ℝ, 0 ≤ t → bulk.pair t v v = bulk.pair 0 v v) →
        bulk.pair 0 (bulk.centeredPart v) (bulk.centeredPart v) = 0) ∧
      0 < m ∧ (∃ Λ : ℝ, 0 < Λ ∧ m ≤ Λ)) ∧
    (∀ y : ℝ, 0 < y → y < 2 * m →
      ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
        ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
          ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
            C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
    ((∀ b : ℝ, b < 2 * m →
        FiniteShellsUpTo massSpec multiplicity m b ∧
        (∀ lam ∈ massSpec ∩ Set.Icc m b,
          IsolatedInMassSpec massSpec lam ∧ 0 < multiplicity lam ∧ multiplicity lam < ⊤)) ∧
      IsolatedInMassSpec massSpec m ∧ 0 < multiplicity m ∧ multiplicity m < ⊤) ∧
    (0 < (spinMeasure {m}).toReal ∧
      (∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
        ∀ r : ℝ, 1 ≤ r →
          |spinCov r - (spinMeasure {m}).toReal * yukawaKernel r m| ≤
            C * (Real.exp (-(m + ε) * r) / r)) ∧
      (∀ r : ℝ, 1 ≤ r → 0 < spinCov r) ∧
      Filter.Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * spinCov r)
        Filter.atTop (nhds (spinMeasure {m}).toReal) ∧
      Filter.Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * spinCov r))
        Filter.atTop (nhds m)) ∧
    (∃ W_in W_out : FockSpace →ₗᵢ[ℂ] PhysSpace,
      (∀ ψ : DenseSub,
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atBot (nhds (W_in (embed ψ))) ∧
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atTop (nhds (W_out (embed ψ)))) ∧
      (∀ x ∈ VacOneSpace, W_in x = natFull x ∧ W_out x = natFull x) ∧
      (∀ g : Poincare, ∀ x : FockSpace,
        U_phys_act g (W_in x) = W_in (U_fock_act g x) ∧
        U_phys_act g (W_out x) = W_out (U_fock_act g x))) ∧
    (MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) MeasureTheory.volume ∧
      measureSupport (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) = Set.Ici (2 * m) ∧
      (∀ M : ℝ, (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) {M} = 0)) :=
  Proofs.sec2_to_sec5_unified_main_theorem_v4_wave8_discharge_proof bulk smulTest schwartzSemi C_semi C_mean hC_semi hC_mean hsemi_nn hproxy_nn hproxy_homog hproxy_le hprob_real IsOSReconstructionOf IsGaussianWightman os_reconstruction IsCompactTest hcompact_L4 hslab_proxy_and_wick E hE_ν spec perron perronVec isConcrete c_lo c_hi hc_lo hcle k_loc w_loc h_mid_reindex_and_huang h_square_reindex Obs normInf normInf_nonneg AdmissibleSpan expCyl expCube expBulk k_c42 w_c42 h_local_concentric_dlr h_obs_dlr massSpec multiplicity massSpec_ge_m multiplicity_pos fiber fiber_m fiber_b fiber_spec fiber_mult h_cyl_obs_rep_pointwise spinCov spinCov3D spinMeasure N_temp spinMeasure_supported h_spin_temp h_spin_3d_disint h_spin_axis linShellWeight h_linShell embed embed_dense embed_norm VacOneSpace vacOne_nonempty natFull poincare_nonempty U_dense U_fock_act U_phys_act embed_U cook cookDeriv cook_hasDerivAt hcook_ibp gen deg hgen_span hgen_wick IsVacOrOneDense cook_nat_vac_one vacOne_in_closure boostInterp boostInterpDeriv boostInterp_zero boostInterp_one boostInterp_hasDerivAt hboost_ibp w_scat hw_cont hw_nn hw_pos


/-! ### Sections 4.2 & 5.2 single-cut boundary average & reflected-window trimming -/

/-- Section 4.2 (standalone): General finite-Ising weighted spatial Markov identity.
For any `FiniteIsingModel V`, pairwise disjoint `I, B, U : Finset V` with `B` separating `I` from
`V \ (I ∪ B)`, and any nonnegative `U`-local weight `H` with `M.expect H = 1`, the single
`f`-independent probability distribution `lam b = ∑_{σ|_B = b} M.prob σ * H σ` on `SpinConfig B`
satisfies `M.expect (H * f) = ∑ b, lam b * M.condExpect B b f` for every `I`-local `f`. -/
theorem finite_ising_weighted_dlr_boundary_average {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (I B U : Finset V)
    (hIB : Disjoint I B) (hIU : Disjoint I U) (hBU : Disjoint B U)
    (hsep : ∀ x ∈ I, ∀ y : V, y ∉ I ∪ B → M.J x y = 0)
    (H : SpinConfig V → ℝ)
    (hH_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ U, σ₁ v = σ₂ v) → H σ₁ = H σ₂)
    (hH_nn : ∀ σ : SpinConfig V, 0 ≤ H σ)
    (hH_norm : M.expect H = 1) :
    let lam : SpinConfig B → ℝ := fun b => ∑ σ ∈ pinConfigs B b, M.prob σ * H σ
    (∀ b : SpinConfig B, 0 ≤ lam b) ∧
    (∑ b : SpinConfig B, lam b) = 1 ∧
    (∀ f : SpinConfig V → ℝ,
      (∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ I, σ₁ v = σ₂ v) → f σ₁ = f σ₂) →
      M.expect (fun σ => H σ * f σ) = ∑ b : SpinConfig B, lam b * M.condExpect B b f) :=
  Proofs.finite_ising_weighted_dlr_boundary_average_proof M I B U hIB hIU hBU hsep H hH_loc hH_nn hH_norm

/-- Section 4.2 (standalone): Exact single-cut stationary cylinder and periodic cube boundary
averages on the single reference periodic cube `M₀ = torusBoxModel w w w R` (`w ≥ 100`, `R ≥ 3`,
`β > 0`, `h : ℝ`) for ANY concrete Perron–Frobenius spectrum `IsConcreteTorusSpectrum w w R β h S lam ξ`.
Cuts the directed time edge from `r_B + 1` to `r_B + 2` (both full spatial rows strictly outside
`[-r_B, r_B]`) using `H(s) = Z · π(s₀) / P(s_{N-1}, s₀)` (`Z = tr(T^N) / λ^N`) to derive TWO
observable-independent probability distributions `lam_cyl, lam_cube : SpinConfig B₀ → ℝ` matching
the exact `N`-row stationary cylinder expectation and the exact periodic cube expectation for EVERY
observable `f` supported strictly inside `B₀` (with zero cylinder-length limit). -/
theorem torus_single_cut_cylinder_and_cube_boundary_average
    (w R : ℕ) (hw : 100 ≤ w) (hR : 3 ≤ R) (β h : ℝ) (hβ : 0 < β)
    {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ)
    (ξ : let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
         letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
         SpinConfig (TorusRow w w R) → ℝ)
    (hC : let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
          letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
          IsConcreteTorusSpectrum w w R β h S lam ξ) :
    let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
    letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
    let N : ℕ := w * R
    let M0 := torusBoxModel w w w R hw1 hw1 hw1 hR β h hβ.le
    let T := torusTransferMatrix w w R β h
    let P := markovKernelOfPerron T lam ξ
    let π := stationaryLawOfPerron ξ
    let r_B : ℕ := (9 * w * R) / 20
    let k_off : ℕ := N - 2 * r_B - 2
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
      fun u =>
        (((u.1.1 : ZMod N) - (r_B : ZMod N)),
         ((u.2.1.1 : ZMod N) - (r_B : ZMod N)),
         ((u.2.2.1 : ZMod N) - (r_B : ZMod N)))
    let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
      max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
    let B0 := (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
    ∃ (lam_cyl lam_cube : SpinConfig B0 → ℝ),
      (∀ j, 0 ≤ lam_cyl j) ∧ (∑ j : SpinConfig B0, lam_cyl j) = 1 ∧
      (∀ j, 0 ≤ lam_cube j) ∧ (∑ j : SpinConfig B0, lam_cube j) = 1 ∧
      ∀ (f : SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) → ℝ),
        (∀ τ₁ τ₂, (∀ u, centerDist u < r_B → τ₁ u = τ₂ u) → f τ₁ = f τ₂) →
        (∑ s : Fin N → SpinConfig (TorusRow w w R),
          (π (s (Fin.ofNat N 0)) *
            ∏ k : Fin (N - 1), P (s (Fin.ofNat N k.1)) (s (Fin.ofNat N (k.1 + 1)))) *
          f (fun u => s (Fin.ofNat N (k_off + u.2.2.1))
            (((u.1.1 : ZMod N) - (r_B : ZMod N)),
             ((u.2.1.1 : ZMod N) - (r_B : ZMod N))))) =
          (∑ j : SpinConfig B0, lam_cyl j * M0.condExpect B0 j (fun σ => f (fun u => σ (emb0 u)))) ∧
        M0.expect (fun σ => f (fun u => σ (emb0 u))) =
          (∑ j : SpinConfig B0, lam_cube j * M0.condExpect B0 j (fun σ => f (fun u => σ (emb0 u)))) :=
  Proofs.torus_single_cut_cylinder_and_cube_boundary_average_proof w R hw hR β h hβ S lam ξ hC

/-- Section 5.2 (standalone): Exact reflected-window trimming for finite-window cylinder sampling
`E_cyl step` (`step = 0` with shared row `0`, AND `step ≥ 1` with `P ^ step`).
Trims unused leading and trailing rows by stationarity and stochasticity, sums intervening `step`
edges to `P ^ step`, and connects `(E_cyl step).re` and `(E_cyl step).im` directly to the exact
observable-independent `B₀`-boundary mixture `lam_cyl` from Theorem 2 whenever `2 * L + step ≤ 2 * r_A`
and spatial supports lie inside `[-r_A, r_A]²`. -/
theorem stationary_cylinder_reflected_window_trimming
    (w R : ℕ) (hw : 100 ≤ w) (hR : 3 ≤ R) (β h_ext : ℝ) (hβ : 0 < β)
    {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ)
    (ξ : let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
         letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
         SpinConfig (TorusRow w w R) → ℝ)
    (hC : let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
          letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
          IsConcreteTorusSpectrum w w R β h_ext S lam ξ) :
    let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
    letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
    let N : ℕ := w * R
    let M0 := torusBoxModel w w w R hw1 hw1 hw1 hR β h_ext hβ.le
    let T := torusTransferMatrix w w R β h_ext
    let P := markovKernelOfPerron T lam ξ
    let π := stationaryLawOfPerron ξ
    let r_A : ℕ := (7 * w * R) / 20
    let r_B : ℕ := (9 * w * R) / 20
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
      fun u =>
        (((u.1.1 : ZMod N) - (r_B : ZMod N)),
         ((u.2.1.1 : ZMod N) - (r_B : ZMod N)),
         ((u.2.2.1 : ZMod N) - (r_B : ZMod N)))
    let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
      max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
    let B0 := (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
    let SpatialA : Finset (TorusRow w w R) :=
      (Finset.univ.filter (fun p : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
        distNat p.1.1 r_B ≤ r_A ∧ distNat p.2.1 r_B ≤ r_A)).image
        (fun p => (((p.1.1 : ZMod N) - (r_B : ZMod N)), ((p.2.1 : ZMod N) - (r_B : ZMod N))))
    (∀ (L step t0 : ℕ), t0 + 2 * L + step < N →
      ∀ (F_L F_R : (Fin (L + 1) → SpinConfig (TorusRow w w R)) → ℂ),
        (∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w R),
         ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w R),
           ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
             (P ^ step) (pathL (Fin.last L)) (pathR 0) *
             (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
           star (F_L (fun m => pathL m.rev)) * F_R pathR) =
        ∑ s : Fin N → SpinConfig (TorusRow w w R),
          ((π (s (Fin.ofNat N 0)) *
            ∏ k : Fin (N - 1), P (s (Fin.ofNat N k.1)) (s (Fin.ofNat N (k.1 + 1))) : ℝ) : ℂ) *
          star (F_L (fun m => s (Fin.ofNat N (t0 + m.rev.1)))) *
          F_R (fun m => s (Fin.ofNat N (t0 + L + step + m.1)))) ∧
    (∃ lam_cyl : SpinConfig B0 → ℝ,
      (∀ j, 0 ≤ lam_cyl j) ∧ (∑ j : SpinConfig B0, lam_cyl j) = 1 ∧
      ∀ (L step : ℕ), 2 * L + step ≤ 2 * r_A →
        ∀ (B_L B_R : ℝ) (F_L F_R : (Fin (L + 1) → SpinConfig (TorusRow w w R)) → ℂ),
          (∀ path, ‖F_L path‖ ≤ B_L) → (∀ path, ‖F_R path‖ ≤ B_R) →
          0 ≤ B_L → 0 ≤ B_R →
          (∀ path₁ path₂, (∀ m i, i ∈ SpatialA → path₁ m i = path₂ m i) → F_L path₁ = F_L path₂) →
          (∀ path₁ path₂, (∀ m i, i ∈ SpatialA → path₁ m i = path₂ m i) → F_R path₁ = F_R path₂) →
          let E_cyl : ℂ :=
            ∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w R),
            ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w R),
              ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
                (P ^ step) (pathL (Fin.last L)) (pathR 0) *
                (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
              star (F_L (fun m => pathL m.rev)) * F_R pathR
          ∃ f_re f_im : SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) → ℝ,
            (∀ τ, |f_re τ| ≤ B_L * B_R) ∧ (∀ τ, |f_im τ| ≤ B_L * B_R) ∧
            (∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) → f_re τ₁ = f_re τ₂) ∧
            (∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) → f_im τ₁ = f_im τ₂) ∧
            E_cyl.re =
              ∑ j : SpinConfig B0, lam_cyl j * M0.condExpect B0 j (fun σ => f_re (fun u => σ (emb0 u))) ∧
            E_cyl.im =
              ∑ j : SpinConfig B0, lam_cyl j * M0.condExpect B0 j (fun σ => f_im (fun u => σ (emb0 u)))) :=
  Proofs.stationary_cylinder_reflected_window_trimming_proof w R hw hR β h_ext hβ S lam ξ hC

/-- Section 4.2 (conditional Lemma 4.2 bridge discharging ALL THREE boundary mixtures `lam_cyl`,
`lam_cube`, `lam_bulk` directly from concrete single-cut transfer matrix + periodic cube +
periodic-box local convergence):
Replaces the abstract boundary-mixture hypothesis `h_obs_dlr` of Section 4.2 (`#113`) by the concrete
physical identifications of `expCyl` (stationary `N`-row cylinder expectation), `expCube` (`M₀.expect`),
and `expBulk` (periodic torus-box limit `Tendsto`), discharging `lam_cyl`, `lam_cube`, and `lam_bulk`
and invoking Section 4.2 Theorem 2 directly to prove Lemma 4.2. -/
theorem sec4_concentric_cubes_to_cylinder_bulk_compare_from_single_cut_and_periodic_exhaustion
    {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq)
    (M_bd : ℝ) (hMbd : 1 ≤ M_bd)
    (Obs : Type) (normInf : Obs → ℝ) (normInf_nonneg : ∀ G, 0 ≤ normInf G)
    (AdmissibleSpan : ℕ → Obs → Prop)
    (expCyl expCube : ℕ → ℕ → Obs → ℝ) (expBulk : ℕ → Obs → ℝ)
    (k_loc w_loc : ℕ)
    (h_local_concentric_dlr :
      ∀ (k w : ℕ), k_loc ≤ k → ∀ (hw : max w_loc 100 ≤ w),
        let R := seq.R k
        let hw1 : 1 ≤ w :=
          Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w_loc 100) hw))
        letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
        let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
          (seq.β k) (seq.h k) (seq.β_pos k).le
        let r_A : ℕ := (7 * w * R) / 20
        let r_L : ℕ := (8 * w * R) / 20
        let r_B : ℕ := (9 * w * R) / 20
        let rad_L : ℕ := (w * R + 39) / 40
        let rad_s : ℕ := 4 * R
        let s_A : ℕ := (2 * r_A) / R + 1
        let s_L : ℕ := (2 * r_L) / R + 1
        let p : ℕ := s_A * s_A * s_A
        let q : ℕ := 6 * (s_L * s_L)
        let d : ℝ := (w : ℝ) / 40
        let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
        let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
          fun u =>
            (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
             ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
             ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
        let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
          max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
        let A0 := (Finset.univ.filter (fun u => centerDist u ≤ r_A)).image emb0
        let A_pat0 : Fin p → Finset (TorusBox w w w R) := fun a =>
          let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
          let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
          (Finset.univ.filter (fun u =>
            centerDist u ≤ r_A ∧
            (u.1.1 - (r_B - r_A)) / R = p1.1.1 ∧
            (u.2.1.1 - (r_B - r_A)) / R = p1.2.1 ∧
            (u.2.2.1 - (r_B - r_A)) / R = p12.2.1)).image emb0
        let L_pat0 : Fin q → Finset (TorusBox w w w R) := fun b =>
          let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
          let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
          let faceP : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → Prop := fun u =>
            if fb.1.1 = 0 then u.1.1 = r_B - r_L ∧ distNat u.2.1.1 r_B ≤ r_L ∧ distNat u.2.2.1 r_B ≤ r_L
            else if fb.1.1 = 1 then u.1.1 = r_B + r_L ∧ distNat u.2.1.1 r_B ≤ r_L ∧ distNat u.2.2.1 r_B ≤ r_L
            else if fb.1.1 = 2 then distNat u.1.1 r_B < r_L ∧ u.2.1.1 = r_B - r_L ∧ distNat u.2.2.1 r_B ≤ r_L
            else if fb.1.1 = 3 then distNat u.1.1 r_B < r_L ∧ u.2.1.1 = r_B + r_L ∧ distNat u.2.2.1 r_B ≤ r_L
            else if fb.1.1 = 4 then distNat u.1.1 r_B < r_L ∧ distNat u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B - r_L
            else distNat u.1.1 r_B < r_L ∧ distNat u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B + r_L
          let t1 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
            if fb.1.1 < 2 then u.2.1.1 else u.1.1
          let t2 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
            if fb.1.1 < 4 then u.2.2.1 else u.2.1.1
          (Finset.univ.filter (fun u =>
            faceP u ∧
            (t1 u - (r_B - r_L)) / R = ij.1.1 ∧
            (t2 u - (r_B - r_L)) / R = ij.2.1)).image emb0
        let S_L0 : Fin q → Finset (TorusBox w w w R) := fun b =>
          let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
          let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
          let c1 : ℕ := r_B - r_L + ij.1.1 * R
          let c2 : ℕ := r_B - r_L + ij.2.1 * R
          let cb : ℕ × ℕ × ℕ :=
            if fb.1.1 = 0 then (r_B - r_L, c1, c2)
            else if fb.1.1 = 1 then (r_B + r_L, c1, c2)
            else if fb.1.1 = 2 then (c1, r_B - r_L, c2)
            else if fb.1.1 = 3 then (c1, r_B + r_L, c2)
            else if fb.1.1 = 4 then (c1, c2, r_B - r_L)
            else (c1, c2, r_B + r_L)
          (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
            max (distNat u.1.1 cb.1) (max (distNat u.2.1.1 cb.2.1) (distNat u.2.2.1 cb.2.2)) = rad_L)).image emb0
        let S_s0 : Fin p → Finset (TorusBox w w w R) := fun a =>
          let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
          let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
          let c1 : ℕ := r_B - r_A + p1.1.1 * R
          let c2 : ℕ := r_B - r_A + p1.2.1 * R
          let c3 : ℕ := r_B - r_A + p12.2.1 * R
          (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
            max (distNat u.1.1 c1) (max (distNat u.2.1.1 c2) (distNat u.2.2.1 c3)) = rad_s)).image emb0
        (∀ b : Fin q,
          ∃ (g_L : E.Geom k d) (A_L : Bool → Set (E.Ω k))
            (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
            (D_L : BIdx → Set (E.Ω k)),
            (∀ u : Bool, A_L u ∈ E.EventB k d g_L ∧ 0 < (E.prob k (A_L u)).toReal) ∧
            (∀ idx : BIdx,
              @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d g_L)) (D_L idx) ∧
              0 < (E.prob k (D_L idx)).toReal) ∧
            (∀ (u : Bool) (b_cfg : SpinConfig (S_L0 b)),
              ∃ idx : BIdx,
                M0.condExpect (S_L0 b) b_cfg
                  (fun σ => if ∀ v : L_pat0 b, σ v.1 = u then (1 : ℝ) else 0) =
                (E.prob k (A_L u ∩ D_L idx)).toReal / (E.prob k (D_L idx)).toReal)) ∧
        (∀ (hA0_u : Finset.univ.biUnion A_pat0 = A0) (i0 : SpinConfig A0) (a : Fin p),
          let C_a0 := prefixSubset A_pat0 a.1
          let τ_a0 := restrictToPrefix A_pat0 hA0_u i0 a.1
          let M0_a := pinnedPrefixModel M0 C_a0 τ_a0
          let D_a0 := A_pat0 a
          let τD0 := restrictToPatch A_pat0 hA0_u i0 a
          ∃ m_s : ℝ, 0 < m_s ∧
            ∀ b_cfg : SpinConfig (S_s0 a),
              m_s ≤ M0_a.condExpect (S_s0 a) b_cfg
                (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ∧
              M0_a.condExpect (S_s0 a) b_cfg
                (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ≤ M_bd * m_s))
    (h_obs_concrete :
      ∀ (k w : ℕ), k_loc ≤ k → ∀ (hw : max w_loc 100 ≤ w),
        ∀ G : Obs, AdmissibleSpan w G →
          let R := seq.R k
          let N := w * R
          let hw1 : 1 ≤ w :=
            Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w_loc 100) hw))
          letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
          let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          let r_A : ℕ := (7 * w * R) / 20
          let r_B : ℕ := (9 * w * R) / 20
          let k_off : ℕ := N - 2 * r_B - 2
          let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
          let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
            fun u =>
              (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
               ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
               ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
          let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
            max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
          ∃ (f_G : SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) → ℝ),
            (∀ τ, |f_G τ| ≤ normInf G) ∧
            (∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) → f_G τ₁ = f_G τ₂) ∧
            (∃ (Mdim : ℕ) (hMdim : 0 < Mdim) (S : TransferSpectrum Mdim hMdim) (lam : ℝ)
               (ξ : SpinConfig (TorusRow w w R) → ℝ),
               IsConcreteTorusSpectrum w w R (seq.β k) (seq.h k) S lam ξ ∧
               let T := torusTransferMatrix w w R (seq.β k) (seq.h k)
               let P := markovKernelOfPerron T lam ξ
               let π := stationaryLawOfPerron ξ
               expCyl k w G =
                 ∑ s : Fin N → SpinConfig (TorusRow w w R),
                   (π (s (Fin.ofNat N 0)) *
                     ∏ m : Fin (N - 1), P (s (Fin.ofNat N m.1)) (s (Fin.ofNat N (m.1 + 1)))) *
                   f_G (fun u => s (Fin.ofNat N (k_off + u.2.2.1))
                     (((u.1.1 : ZMod N) - (r_B : ZMod N)),
                      ((u.2.1.1 : ZMod N) - (r_B : ZMod N))))) ∧
            expCube k w G = M0.expect (fun σ => f_G (fun u => σ (emb0 u))) ∧
            (∃ (W1 W2 W3 : ℕ → ℕ)
               (hW1 : ∀ n, w ≤ W1 n) (hW2 : ∀ n, w ≤ W2 n) (hW3 : ∀ n, w ≤ W3 n),
               Filter.Tendsto
                 (fun n : ℕ =>
                   let hW1' : 1 ≤ W1 n := le_trans hw1 (hW1 n)
                   let hW2' : 1 ≤ W2 n := le_trans hw1 (hW2 n)
                   let hW3' : 1 ≤ W3 n := le_trans hw1 (hW3 n)
                   letI : NeZero (W1 n * R) := neZero_mul_of_ge hW1' (seq.R_ge_three k)
                   letI : NeZero (W2 n * R) := neZero_mul_of_ge hW2' (seq.R_ge_three k)
                   letI : NeZero (W3 n * R) := neZero_mul_of_ge hW3' (seq.R_ge_three k)
                   let Mn := torusBoxModel (W1 n) (W2 n) (W3 n) R hW1' hW2' hW3'
                     (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le
                   let embn : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) →
                       TorusBox (W1 n) (W2 n) (W3 n) R := fun u =>
                     (((u.1.1 : ZMod (W1 n * R)) - (r_B : ZMod (W1 n * R))),
                      ((u.2.1.1 : ZMod (W2 n * R)) - (r_B : ZMod (W2 n * R))),
                      ((u.2.2.1 : ZMod (W3 n * R)) - (r_B : ZMod (W3 n * R))))
                   Mn.expect (fun σ => f_G (fun u => σ (embn u))))
                 Filter.atTop (nhds (expBulk k G)))) :
    (∃ (C_patch : ℝ) (k0 w0 : ℕ), 0 < C_patch ∧
      (∀ k w : ℕ, k0 ≤ k → w0 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
        |expCyl k w G - expBulk k G| ≤
          C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40) * normInf G) ∧
      (∀ k w : ℕ, k0 ≤ k → w0 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
        |expCube k w G - expBulk k G| ≤
          C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40) * normInf G)) ∧
    (∃ C c : ℝ, ∃ k1 w1 : ℕ, 0 < C ∧ 0 < c ∧
      ∀ k w : ℕ, k1 ≤ k → w1 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
        |expCyl k w G - expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * normInf G ∧
        |expCube k w G - expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * normInf G) :=
  Proofs.sec4_concentric_cubes_to_cylinder_bulk_compare_from_single_cut_and_periodic_exhaustion_proof
    E M_bd hMbd Obs normInf normInf_nonneg AdmissibleSpan expCyl expCube expBulk
    k_loc w_loc h_local_concentric_dlr h_obs_concrete


/-! ### Section 2 two-kernel tilt/Schur, 441/M^2 cutoff, 5th-moment truncation -/

/-- Section 2.1 (standalone): Passes `finite_ising_tilt_log_laplace_kernel_and_schur_proof`
(`S734–746`) to the infinite-volume limit along finite volumes `Λ_n` and dominates by the uniform
scale comparison `c_scale * s_R ≤ S` (`P246–251`) BEFORE taking the mesh limit `k → ∞` (avoiding
any assumption that `s_R / S` converges). Two separate kernels are used: `G_crit` dominates the
covariances for every tilt `t ∈ [0, 1]`, has no row-sum bound, and gives the log-Laplace bound
(`P244`); `G_pair` dominates the covariances of `M n` itself (`t = 0` only), has row sums at most
`C_row`, and gives the variance bound (`P237`). -/
theorem sec2_finite_volume_tilt_and_uniform_scale_to_proxy_and_var :
    (∀ (R : ℕ) (_hR : 3 ≤ R) (S s_R c_scale C_row C_row_scale : ℝ)
      (_hS : 0 < S) (_hsR : 0 < s_R) (_hc : 0 < c_scale)
      (_hscale : c_scale * s_R ≤ S)
      (_hCrow_nn : 0 ≤ C_row) (_hCrs_nn : 0 ≤ C_row_scale)
      (_hCrow_le : C_row * (R : ℝ) ^ 3 ≤ C_row_scale * s_R ^ 2)
      (f : ℝ × ℝ × ℝ → ℝ)
      (G_crit G_pair : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ)
      (_hGcrit_symm : ∀ i j, G_crit i j = G_crit j i)
      (_hGpair_symm : ∀ i j, G_pair i j = G_pair j i)
      (Λ : ℕ → Finset (ℤ × ℤ × ℤ))
      (M : ∀ n : ℕ, FiniteIsingModel ↥(Λ n))
      (_hGcrit_dom : ∀ n : ℕ,
        let c_n : ↥(Λ n) → ℝ := fun i =>
          f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / S
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : ↥(Λ n),
          (tiltedFiniteIsing (M n) c_n t).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤
            G_crit i.1 j.1)
      (_hGpair_dom : ∀ n : ℕ, ∀ i j : ↥(Λ n),
        (M n).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_pair i.1 j.1)
      (_hGpair_row : ∀ n : ℕ, ∀ i : ↥(Λ n), (∑ j : ↥(Λ n), G_pair i.1 j.1) ≤ C_row)
      (logLaplace_k critKer_k var_k meshL2_k : ℝ),
      Filter.Tendsto
        (fun n : ℕ =>
          let c_n : ↥(Λ n) → ℝ := fun i =>
            f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / S
          let S_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
            ∑ i : ↥(Λ n), c_n i * (spinVal (σ i) - (M n).expect (fun τ => spinVal (τ i)))
          Real.log ((M n).expect (fun σ => Real.exp (S_n σ))))
        Filter.atTop (nhds logLaplace_k) →
      Filter.Tendsto
        (fun n : ℕ =>
          (1 / s_R ^ 2) *
            ∑ i : ↥(Λ n), ∑ j : ↥(Λ n),
              |f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ))| *
              |f ((j.1.1 : ℝ) / (R : ℝ), (j.1.2.1 : ℝ) / (R : ℝ), (j.1.2.2 : ℝ) / (R : ℝ))| *
              G_crit i.1 j.1)
        Filter.atTop (nhds critKer_k) →
      Filter.Tendsto
        (fun n : ℕ =>
          let c_n : ↥(Λ n) → ℝ := fun i =>
            f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / S
          let S_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
            ∑ i : ↥(Λ n), c_n i * (spinVal (σ i) - (M n).expect (fun τ => spinVal (τ i)))
          (M n).cov S_n S_n)
        Filter.atTop (nhds var_k) →
      Filter.Tendsto
        (fun n : ℕ =>
          (1 / (R : ℝ) ^ 3) *
            ∑ i : ↥(Λ n),
              (f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ))) ^ 2)
        Filter.atTop (nhds meshL2_k) →
      logLaplace_k ≤ (1 / (2 * c_scale ^ 2)) * critKer_k ∧
      var_k ≤ (C_row_scale / c_scale ^ 2) * meshL2_k) ∧
    (∀ (c_scale C_crit C_row_scale proxyKernelInt l2Norm logLaplace_lim var_lim : ℝ)
      (logLaplace_R critKer_R var_R meshL2_R : ℕ → ℝ),
      0 < c_scale →
      (∀ k, logLaplace_R k ≤ (1 / (2 * c_scale ^ 2)) * critKer_R k) →
      (∀ k, var_R k ≤ (C_row_scale / c_scale ^ 2) * meshL2_R k) →
      Filter.Tendsto logLaplace_R Filter.atTop (nhds logLaplace_lim) →
      Filter.Tendsto critKer_R Filter.atTop (nhds (C_crit * proxyKernelInt)) →
      Filter.Tendsto var_R Filter.atTop (nhds var_lim) →
      Filter.Tendsto meshL2_R Filter.atTop (nhds (l2Norm ^ 2)) →
      logLaplace_lim ≤ (C_crit / (2 * c_scale ^ 2)) * proxyKernelInt ∧
      var_lim ≤ (C_row_scale / c_scale ^ 2) * l2Norm ^ 2) :=
  Proofs.sec2_finite_volume_tilt_and_uniform_scale_to_proxy_and_var_proof

/-- Section 2.2 (standalone): Connects `finite_ising_local_tilt_cutoff_bound_proof` (`S1292–1320`)
and `sec2_thermal_uniform_cutoff_441_bound_proof` (`S1325–1350`) along finite-volume exhaustions
at every positive cutoff `M ≥ 1`, and handles `M = 0` separately via `‖charFn‖ ≤ 1`, deriving
the uniform characteristic-function cutoff error `‖charFn_R k - charFn_M k M‖ ≤ e M → 0`. -/
theorem sec2_thermal_cutoff_441_to_uniform_charFn_err
    (u P_f : ℝ) (hPf : 0 ≤ P_f)
    (f : ℝ × ℝ × ℝ → ℝ)
    (hf_sch : ∀ x : ℝ × ℝ × ℝ,
      (1 + (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * |f x| *
        ((1 + |x.1|) ^ 2 * (1 + |x.2.1|) ^ 2 * (1 + |x.2.2|) ^ 2) ≤ P_f)
    (charFn_R : ℕ → ℂ) (charFn_M : ℕ → ℕ → ℂ)
    (hchar_M0 : ∀ k : ℕ, ‖charFn_R k‖ ≤ 1 ∧ ‖charFn_M k 0‖ ≤ 1)
    (hfin_cutoff : ∀ k M : ℕ, 1 ≤ M →
      ∃ (R : ℕ) (_ : 3 ≤ R) (ξ χ S : ℝ),
        0 < χ ∧ S ^ 2 = (R : ℝ) ^ 3 * χ ∧ 0 ≤ ξ ∧ ξ / (R : ℝ) ≤ 7 / 6 ∧
        ∃ (Λ : ℕ → Finset (ℤ × ℤ × ℤ)) (L : ℕ → ℕ)
          (M_low : ∀ n : ℕ, FiniteIsingModel ↥(Λ n))
          (G : ℕ → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ)
          (c_M : ℕ → (ℤ × ℤ × ℤ) → ℝ),
          (∀ n, ∀ i ∈ Λ n, i.1 ∈ Finset.Icc (-(L n : ℤ)) (L n : ℤ) ∧
                           i.2.1 ∈ Finset.Icc (-(L n : ℤ)) (L n : ℤ) ∧
                           i.2.2 ∈ Finset.Icc (-(L n : ℤ)) (L n : ℤ)) ∧
          (∀ n, ∀ i ∈ Λ n, ∀ j ∈ Λ n, 0 ≤ G n i j) ∧
          (∀ n, ∀ i ∈ Λ n, (∑ j ∈ Λ n, G n i j) ≤ χ) ∧
          (∀ n, ∀ i ∈ Λ n, (∑ j ∈ Λ n,
            (((j.1 - i.1 : ℤ) : ℝ) ^ 2 + ((j.2.1 - i.2.1 : ℤ) : ℝ) ^ 2 +
              ((j.2.2 - i.2.2 : ℤ) : ℝ) ^ 2) * G n i j) ≤ 6 * χ * ξ ^ 2) ∧
          (∀ n, ∀ j ∈ Λ n, 0 ≤ c_M n j) ∧
          (∀ n, ∀ j ∈ Λ n, c_M n j ≤
            (((j.1 : ℝ) ^ 2 + (j.2.1 : ℝ) ^ 2 + (j.2.2 : ℝ) ^ 2) / ((M : ℝ) * (R : ℝ)) ^ 2)) ∧
          (∀ n,
            let δh_n : ↥(Λ n) → ℝ := fun j => |u| * c_M n j.1 / |S|
            ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : ↥(Λ n),
              (tiltedFiniteIsing (M_low n) δh_n t).cov
                (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G n i.1 j.1) ∧
          Filter.Tendsto
            (fun n : ℕ =>
              let X_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
                ∑ i : ↥(Λ n),
                  (f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / |S|) *
                    spinVal (σ i)
              ∑ σ : SpinConfig ↥(Λ n), ((M_low n).prob σ : ℂ) * Complex.exp (Complex.I * (X_n σ : ℂ)))
            Filter.atTop (nhds (charFn_M k M)) ∧
          Filter.Tendsto
            (fun n : ℕ =>
              let δh_n : ↥(Λ n) → ℝ := fun j => |u| * c_M n j.1 / |S|
              let M1_n := tiltedFiniteIsing (M_low n) δh_n 1
              let X_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
                ∑ i : ↥(Λ n),
                  (f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / |S|) *
                    spinVal (σ i)
              ∑ τ : SpinConfig ↥(Λ n), (M1_n.prob τ : ℂ) * Complex.exp (Complex.I * (X_n τ : ℂ)))
            Filter.atTop (nhds (charFn_R k))) :
    let e : ℕ → ℝ := fun M => if M = 0 then 2 else 441 * |u| * P_f / (M : ℝ) ^ 2
    Filter.Tendsto e Filter.atTop (nhds 0) ∧
    ∀ k M : ℕ, ‖charFn_R k - charFn_M k M‖ ≤ e M :=
  Proofs.sec2_thermal_cutoff_441_to_uniform_charFn_err_proof u P_f hPf f hf_sch charFn_R charFn_M
    hchar_M0 hfin_cutoff

/-- Section 2.2 (standalone): Fifth-moment truncation inequality (`j ∈ {1, 2, 3, 4}`, `T ≥ 1`),
uniform fifth absolute moment from uniform two-sided centered exponential bounds and bounded means,
and short-distance `L¹`-coupling → all four moment differences → `0` + 4th-cumulant transfer. -/
theorem sec2_fifth_moment_truncation_and_exp_bound_to_short_dist_cumulant :
    (∀ (x y T : ℝ), 1 ≤ T → ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      |x ^ j - y ^ j| ≤ (j : ℝ) * T ^ (j - 1) * |x - y| + (|x| + |y|) ^ 5 / T) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      (X Y : Ω → ℝ) (T : ℝ), 1 ≤ T → ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      MeasureTheory.Integrable (fun ω => (X ω) ^ j) μ →
      MeasureTheory.Integrable (fun ω => (Y ω) ^ j) μ →
      MeasureTheory.Integrable (fun ω => |X ω - Y ω|) μ →
      MeasureTheory.Integrable (fun ω => (|X ω| + |Y ω|) ^ 5) μ →
      |(∫ ω, (X ω) ^ j ∂μ) - (∫ ω, (Y ω) ^ j ∂μ)| ≤
        (j : ℝ) * T ^ (j - 1) * (∫ ω, |X ω - Y ω| ∂μ) +
        (∫ ω, (|X ω| + |Y ω|) ^ 5 ∂μ) / T) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ]
      (W : Ω → ℝ) (μ_W C_exp M_mean : ℝ),
      |μ_W| ≤ M_mean → 0 ≤ C_exp → 0 ≤ M_mean →
      MeasureTheory.Integrable (fun ω => |W ω| ^ 5) μ →
      MeasureTheory.Integrable (fun ω => Real.exp (W ω - μ_W)) μ →
      MeasureTheory.Integrable (fun ω => Real.exp (-(W ω - μ_W))) μ →
      (∫ ω, Real.exp (W ω - μ_W) ∂μ) ≤ C_exp →
      (∫ ω, Real.exp (-(W ω - μ_W)) ∂μ) ≤ C_exp →
      (∫ ω, |W ω| ^ 5 ∂μ) ≤ 7680 * C_exp + 32 * M_mean ^ 5 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        MeasureTheory.Integrable (fun ω => (W ω) ^ j) μ →
        |∫ ω, (W ω) ^ j ∂μ| ≤ 1 + 7680 * C_exp + 32 * M_mean ^ 5) ∧
    (∀ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (μ : ∀ n, MeasureTheory.Measure (Ω n))
      (_ : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n))
      (X Y : ∀ n, Ω n → ℝ) (μX μY : ℕ → ℝ) (C_exp M_mean crit : ℝ),
      0 ≤ C_exp → 0 ≤ M_mean →
      (∀ n, |μX n| ≤ M_mean ∧ |μY n| ≤ M_mean) →
      (∀ n, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        MeasureTheory.Integrable (fun ω => (X n ω) ^ j) (μ n) ∧
        MeasureTheory.Integrable (fun ω => (Y n ω) ^ j) (μ n)) →
      (∀ n,
        MeasureTheory.Integrable (fun ω => |X n ω - Y n ω|) (μ n) ∧
        MeasureTheory.Integrable (fun ω => |X n ω| ^ 5) (μ n) ∧
        MeasureTheory.Integrable (fun ω => |Y n ω| ^ 5) (μ n) ∧
        MeasureTheory.Integrable (fun ω => (|X n ω| + |Y n ω|) ^ 5) (μ n) ∧
        MeasureTheory.Integrable (fun ω => Real.exp (X n ω - μX n)) (μ n) ∧
        MeasureTheory.Integrable (fun ω => Real.exp (-(X n ω - μX n))) (μ n) ∧
        MeasureTheory.Integrable (fun ω => Real.exp (Y n ω - μY n)) (μ n) ∧
        MeasureTheory.Integrable (fun ω => Real.exp (-(Y n ω - μY n))) (μ n)) →
      (∀ n,
        (∫ ω, Real.exp (X n ω - μX n) ∂(μ n)) ≤ C_exp ∧
        (∫ ω, Real.exp (-(X n ω - μX n)) ∂(μ n)) ≤ C_exp ∧
        (∫ ω, Real.exp (Y n ω - μY n) ∂(μ n)) ≤ C_exp ∧
        (∫ ω, Real.exp (-(Y n ω - μY n)) ∂(μ n)) ≤ C_exp) →
      Filter.Tendsto (fun n => ∫ ω, |X n ω - Y n ω| ∂(μ n)) Filter.atTop (nhds 0) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        Filter.Tendsto
          (fun n => (∫ ω, (X n ω) ^ j ∂(μ n)) - (∫ ω, (Y n ω) ^ j ∂(μ n)))
          Filter.atTop (nhds 0) ∧
        ∀ n, |∫ ω, (Y n ω) ^ j ∂(μ n)| ≤ 1 + 7680 * C_exp + 32 * M_mean ^ 5) ∧
      (Filter.Tendsto
        (fun n =>
          (∫ ω, (Y n ω) ^ 4 ∂(μ n)) -
          4 * (∫ ω, (Y n ω) ^ 3 ∂(μ n)) * (∫ ω, (Y n ω) ^ 1 ∂(μ n)) -
          3 * (∫ ω, (Y n ω) ^ 2 ∂(μ n)) ^ 2 +
          12 * (∫ ω, (Y n ω) ^ 2 ∂(μ n)) * (∫ ω, (Y n ω) ^ 1 ∂(μ n)) ^ 2 -
          6 * (∫ ω, (Y n ω) ^ 1 ∂(μ n)) ^ 4)
        Filter.atTop (nhds crit) →
       Filter.Tendsto
        (fun n =>
          (∫ ω, (X n ω) ^ 4 ∂(μ n)) -
          4 * (∫ ω, (X n ω) ^ 3 ∂(μ n)) * (∫ ω, (X n ω) ^ 1 ∂(μ n)) -
          3 * (∫ ω, (X n ω) ^ 2 ∂(μ n)) ^ 2 +
          12 * (∫ ω, (X n ω) ^ 2 ∂(μ n)) * (∫ ω, (X n ω) ^ 1 ∂(μ n)) ^ 2 -
          6 * (∫ ω, (X n ω) ^ 1 ∂(μ n)) ^ 4)
        Filter.atTop (nhds crit))) :=
  Proofs.sec2_fifth_moment_truncation_and_exp_bound_to_short_dist_cumulant_proof

/-- Section 2 (conditional Section 2 Theorem 2.1 bridge using concrete finite-volume tilt + uniform
scale comparison `S734–746`/`P246–251`, concrete thermal cutoff `441 |u_eff| P_f / M²` `S1292–1350`
with `M = 0` separate, and fifth-moment truncation from `L¹` coupling + uniform two-sided centered
exponential bounds + bounded means; exports all Theorem 2.1 conclusions directly on the supplied
inputs including `1 / 2 < delta ∧ delta < 3 / 4`). -/
theorem sec2_bulk_scaling_limit_from_deep_finite_volume_reductions
    {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    (delta : ℝ) (hdelta : 1 / 2 < delta ∧ delta < 3 / 4)
    (Test Eucl : Type) (act : Eucl → Test → Test) (translate : (ℝ × ℝ × ℝ) → Eucl)
    (l2Norm proxyKernelInt : Test → ℝ)
    (LimitLaw : Type)
    (lawCharFn : LimitLaw → Test → ℂ)
    (lawMom : LimitLaw → (j : ℕ) → (Fin j → Test) → ℝ)
    (charFn_R : ℕ → Test → ℂ)
    (charFn_M : ℕ → ℕ → Test → ℂ)
    (charFn_lim_M : ℕ → Test → ℂ)
    (hcutoff_441 : ∀ f : Test,
      ∃ (u_eff P_f : ℝ) (f_fn : ℝ × ℝ × ℝ → ℝ),
        0 ≤ P_f ∧
        (∀ x : ℝ × ℝ × ℝ,
          (1 + (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * |f_fn x| *
            ((1 + |x.1|) ^ 2 * (1 + |x.2.1|) ^ 2 * (1 + |x.2.2|) ^ 2) ≤ P_f) ∧
        (∀ k : ℕ, ‖charFn_R k f‖ ≤ 1 ∧ ‖charFn_M k 0 f‖ ≤ 1) ∧
        (∀ k M : ℕ, 1 ≤ M →
          ∃ (R : ℕ) (_ : 3 ≤ R) (ξ χ S : ℝ),
            0 < χ ∧ S ^ 2 = (R : ℝ) ^ 3 * χ ∧ 0 ≤ ξ ∧ ξ / (R : ℝ) ≤ 7 / 6 ∧
            ∃ (Λ : ℕ → Finset (ℤ × ℤ × ℤ)) (L : ℕ → ℕ)
              (M_low : ∀ n : ℕ, FiniteIsingModel ↥(Λ n))
              (G : ℕ → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ)
              (c_M : ℕ → (ℤ × ℤ × ℤ) → ℝ),
              (∀ n, ∀ i ∈ Λ n, i.1 ∈ Finset.Icc (-(L n : ℤ)) (L n : ℤ) ∧
                               i.2.1 ∈ Finset.Icc (-(L n : ℤ)) (L n : ℤ) ∧
                               i.2.2 ∈ Finset.Icc (-(L n : ℤ)) (L n : ℤ)) ∧
              (∀ n, ∀ i ∈ Λ n, ∀ j ∈ Λ n, 0 ≤ G n i j) ∧
              (∀ n, ∀ i ∈ Λ n, (∑ j ∈ Λ n, G n i j) ≤ χ) ∧
              (∀ n, ∀ i ∈ Λ n, (∑ j ∈ Λ n,
                (((j.1 - i.1 : ℤ) : ℝ) ^ 2 + ((j.2.1 - i.2.1 : ℤ) : ℝ) ^ 2 +
                  ((j.2.2 - i.2.2 : ℤ) : ℝ) ^ 2) * G n i j) ≤ 6 * χ * ξ ^ 2) ∧
              (∀ n, ∀ j ∈ Λ n, 0 ≤ c_M n j) ∧
              (∀ n, ∀ j ∈ Λ n, c_M n j ≤
                (((j.1 : ℝ) ^ 2 + (j.2.1 : ℝ) ^ 2 + (j.2.2 : ℝ) ^ 2) / ((M : ℝ) * (R : ℝ)) ^ 2)) ∧
              (∀ n,
                let δh_n : ↥(Λ n) → ℝ := fun j => |u_eff| * c_M n j.1 / |S|
                ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : ↥(Λ n),
                  (tiltedFiniteIsing (M_low n) δh_n t).cov
                    (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G n i.1 j.1) ∧
              Filter.Tendsto
                (fun n : ℕ =>
                  let X_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
                    ∑ i : ↥(Λ n),
                      (f_fn ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / |S|) *
                        spinVal (σ i)
                  ∑ σ : SpinConfig ↥(Λ n), ((M_low n).prob σ : ℂ) * Complex.exp (Complex.I * (X_n σ : ℂ)))
                Filter.atTop (nhds (charFn_M k M f)) ∧
              Filter.Tendsto
                (fun n : ℕ =>
                  let δh_n : ↥(Λ n) → ℝ := fun j => |u_eff| * c_M n j.1 / |S|
                  let M1_n := tiltedFiniteIsing (M_low n) δh_n 1
                  let X_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
                    ∑ i : ↥(Λ n),
                      (f_fn ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / |S|) *
                        spinVal (σ i)
                  ∑ τ : SpinConfig ↥(Λ n), (M1_n.prob τ : ℂ) * Complex.exp (Complex.I * (X_n τ : ℂ)))
                Filter.atTop (nhds (charFn_R k f))))
    (cutoff_R_tendsto : ∀ (M : ℕ) (f : Test),
      Filter.Tendsto (fun k => charFn_M k M f) Filter.atTop (nhds (charFn_lim_M M f)))
    (charFn_eucl_err : ∀ (g : Eucl) (f : Test),
      Filter.Tendsto (fun k => charFn_R k (act g f) - charFn_R k f) Filter.atTop (nhds 0))
    (continuity_bridge :
      (∀ f : Test, ∃ z : ℂ, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds z)) →
      ∃ X : LimitLaw, ∀ f : Test,
        Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f)))
    (jointMom_R : ℕ → (j : ℕ) → (Fin j → Test) → ℝ)
    (jointMom_eucl_err : ∀ (g : Eucl) (j : ℕ) (fs : Fin j → Test),
      Filter.Tendsto (fun k => jointMom_R k j (fun i => act g (fs i)) - jointMom_R k j fs)
        Filter.atTop (nhds 0))
    (var_R : ℕ → Test → ℝ) (var_lim : Test → ℝ)
    (logLaplace_R : ℕ → Test → ℝ) (logLaplace_lim : Test → ℝ)
    (critKer_R meshL2_R : ℕ → Test → ℝ)
    (c_scale C_crit C_row_scale : ℝ)
    (hc_scale : 0 < c_scale) (hC_crit : 0 ≤ C_crit) (hC_row_scale : 0 ≤ C_row_scale)
    (hfin_tilt_exhaust : ∀ (k : ℕ) (f : Test),
      ∃ (s_R C_row : ℝ) (f_fn : ℝ × ℝ × ℝ → ℝ)
        (G_crit G_pair : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ)
        (Λ : ℕ → Finset (ℤ × ℤ × ℤ))
        (M : ∀ n : ℕ, FiniteIsingModel ↥(Λ n)),
        0 < s_R ∧ c_scale * s_R ≤ seq.S k ∧ 0 ≤ C_row ∧
        C_row * (seq.R k : ℝ) ^ 3 ≤ C_row_scale * s_R ^ 2 ∧
        (∀ i j, G_crit i j = G_crit j i) ∧
        (∀ i j, G_pair i j = G_pair j i) ∧
        (∀ n : ℕ,
          let c_n : ↥(Λ n) → ℝ := fun i =>
            f_fn ((i.1.1 : ℝ) / (seq.R k : ℝ), (i.1.2.1 : ℝ) / (seq.R k : ℝ), (i.1.2.2 : ℝ) / (seq.R k : ℝ)) /
              seq.S k
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : ↥(Λ n),
            (tiltedFiniteIsing (M n) c_n t).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤
              G_crit i.1 j.1) ∧
        (∀ n : ℕ, ∀ i j : ↥(Λ n),
          (M n).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_pair i.1 j.1) ∧
        (∀ n : ℕ, ∀ i : ↥(Λ n), (∑ j : ↥(Λ n), G_pair i.1 j.1) ≤ C_row) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            let c_n : ↥(Λ n) → ℝ := fun i =>
              f_fn ((i.1.1 : ℝ) / (seq.R k : ℝ), (i.1.2.1 : ℝ) / (seq.R k : ℝ), (i.1.2.2 : ℝ) / (seq.R k : ℝ)) /
                seq.S k
            let S_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
              ∑ i : ↥(Λ n), c_n i * (spinVal (σ i) - (M n).expect (fun τ => spinVal (τ i)))
            Real.log ((M n).expect (fun σ => Real.exp (S_n σ))))
          Filter.atTop (nhds (logLaplace_R k f)) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            (1 / s_R ^ 2) *
              ∑ i : ↥(Λ n), ∑ j : ↥(Λ n),
                |f_fn ((i.1.1 : ℝ) / (seq.R k : ℝ), (i.1.2.1 : ℝ) / (seq.R k : ℝ), (i.1.2.2 : ℝ) / (seq.R k : ℝ))| *
                |f_fn ((j.1.1 : ℝ) / (seq.R k : ℝ), (j.1.2.1 : ℝ) / (seq.R k : ℝ), (j.1.2.2 : ℝ) / (seq.R k : ℝ))| *
                G_crit i.1 j.1)
          Filter.atTop (nhds (critKer_R k f)) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            let c_n : ↥(Λ n) → ℝ := fun i =>
              f_fn ((i.1.1 : ℝ) / (seq.R k : ℝ), (i.1.2.1 : ℝ) / (seq.R k : ℝ), (i.1.2.2 : ℝ) / (seq.R k : ℝ)) /
                seq.S k
            let S_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
              ∑ i : ↥(Λ n), c_n i * (spinVal (σ i) - (M n).expect (fun τ => spinVal (τ i)))
            (M n).cov S_n S_n)
          Filter.atTop (nhds (var_R k f)) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            (1 / (seq.R k : ℝ) ^ 3) *
              ∑ i : ↥(Λ n),
                (f_fn ((i.1.1 : ℝ) / (seq.R k : ℝ), (i.1.2.1 : ℝ) / (seq.R k : ℝ), (i.1.2.2 : ℝ) / (seq.R k : ℝ))) ^ 2)
          Filter.atTop (nhds (meshL2_R k f)))
    (critKer_tendsto : ∀ f : Test,
      Filter.Tendsto (fun k => critKer_R k f) Filter.atTop (nhds (C_crit * proxyKernelInt f)))
    (meshL2_tendsto : ∀ f : Test,
      Filter.Tendsto (fun k => meshL2_R k f) Filter.atTop (nhds ((l2Norm f) ^ 2)))
    (var_R_tendsto : ∀ f : Test,
      Filter.Tendsto (fun k => var_R k f) Filter.atTop (nhds (var_lim f)))
    (logLaplace_R_tendsto : ∀ f : Test,
      Filter.Tendsto (fun k => logLaplace_R k f) Filter.atTop (nhds (logLaplace_lim f)))
    (uniform_integrability_moments : ∀ X : LimitLaw,
      (∀ f : Test, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f))) →
      (∀ f : Test, logLaplace_lim f ≤ (C_crit / (2 * c_scale ^ 2)) * proxyKernelInt f) →
      ∀ (j : ℕ) (fs : Fin j → Test),
        Filter.Tendsto (fun k => jointMom_R k j fs) Filter.atTop (nhds (lawMom X j fs)))
    (shortDistTest : ℕ → Test) (shortDistScale : ℕ → ℝ)
    (critFourthCumulant : ℝ) (hcrit_ne : critFourthCumulant ≠ 0)
    (hshortDist_coupling : ∀ X : LimitLaw,
      (∀ f : Test, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f))) →
      ∃ (b_sc : ℕ → ℝ) (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
        (μ : ∀ n, MeasureTheory.Measure (Ω n))
        (_ : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n))
        (X_sc Y_sc : ∀ n, Ω n → ℝ) (μX μY : ℕ → ℝ) (C_exp M_mean : ℝ),
        0 ≤ C_exp ∧ 0 ≤ M_mean ∧
        (∀ n, shortDistScale n = (b_sc n) ^ 4) ∧
        (∀ n, |μX n| ≤ M_mean ∧ |μY n| ≤ M_mean) ∧
        (∀ n, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
          (b_sc n) ^ j * lawMom X j (fun _ => shortDistTest n) = ∫ ω, (X_sc n ω) ^ j ∂(μ n)) ∧
        (∀ n, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
          MeasureTheory.Integrable (fun ω => (X_sc n ω) ^ j) (μ n) ∧
          MeasureTheory.Integrable (fun ω => (Y_sc n ω) ^ j) (μ n)) ∧
        (∀ n,
          MeasureTheory.Integrable (fun ω => |X_sc n ω - Y_sc n ω|) (μ n) ∧
          MeasureTheory.Integrable (fun ω => |X_sc n ω| ^ 5) (μ n) ∧
          MeasureTheory.Integrable (fun ω => |Y_sc n ω| ^ 5) (μ n) ∧
          MeasureTheory.Integrable (fun ω => (|X_sc n ω| + |Y_sc n ω|) ^ 5) (μ n) ∧
          MeasureTheory.Integrable (fun ω => Real.exp (X_sc n ω - μX n)) (μ n) ∧
          MeasureTheory.Integrable (fun ω => Real.exp (-(X_sc n ω - μX n))) (μ n) ∧
          MeasureTheory.Integrable (fun ω => Real.exp (Y_sc n ω - μY n)) (μ n) ∧
          MeasureTheory.Integrable (fun ω => Real.exp (-(Y_sc n ω - μY n))) (μ n)) ∧
        (∀ n,
          (∫ ω, Real.exp (X_sc n ω - μX n) ∂(μ n)) ≤ C_exp ∧
          (∫ ω, Real.exp (-(X_sc n ω - μX n)) ∂(μ n)) ≤ C_exp ∧
          (∫ ω, Real.exp (Y_sc n ω - μY n) ∂(μ n)) ≤ C_exp ∧
          (∫ ω, Real.exp (-(Y_sc n ω - μY n)) ∂(μ n)) ≤ C_exp) ∧
        Filter.Tendsto (fun n => ∫ ω, |X_sc n ω - Y_sc n ω| ∂(μ n)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun n =>
            (∫ ω, (Y_sc n ω) ^ 4 ∂(μ n)) -
            4 * (∫ ω, (Y_sc n ω) ^ 3 ∂(μ n)) * (∫ ω, (Y_sc n ω) ^ 1 ∂(μ n)) -
            3 * (∫ ω, (Y_sc n ω) ^ 2 ∂(μ n)) ^ 2 +
            12 * (∫ ω, (Y_sc n ω) ^ 2 ∂(μ n)) * (∫ ω, (Y_sc n ω) ^ 1 ∂(μ n)) ^ 2 -
            6 * (∫ ω, (Y_sc n ω) ^ 1 ∂(μ n)) ^ 4)
          Filter.atTop (nhds critFourthCumulant))
    (isPosTime centered isCylinder isLinear : PhysSpace → Prop)
    (centeredPart : PhysSpace → PhysSpace)
    (centered_centeredPart : ∀ v : PhysSpace, centered (centeredPart v))
    (pair : ℝ → PhysSpace → PhysSpace → ℝ)
    (reflForm_R : ℕ → PhysSpace → ℝ)
    (reflForm_R_nonneg : ∀ k : ℕ, ∀ v : PhysSpace, isPosTime v → 0 ≤ reflForm_R k v)
    (reflForm_tendsto : ∀ v : PhysSpace, isPosTime v →
      Filter.Tendsto (fun k => reflForm_R k v) Filter.atTop (nhds (pair 0 v v)))
    (pair_nonneg_of_posTime : (∀ v : PhysSpace, isPosTime v → 0 ≤ pair 0 v v) →
      ∀ t : ℝ, 0 ≤ t → ∀ v : PhysSpace, 0 ≤ pair t v v)
    (invariant_centeredPart : ∀ v : PhysSpace,
      (∀ t : ℝ, 0 ≤ t → pair t v v = pair 0 v v) →
      ∀ t : ℝ, 0 ≤ t → pair t (centeredPart v) (centeredPart v) = pair 0 (centeredPart v) (centeredPart v))
    (semigroup_cs : ∀ t : ℝ, 0 ≤ t → ∀ v : PhysSpace, (pair t v v) ^ 2 ≤ pair 0 v v * pair (2 * t) v v)
    (semigroup_uniform_bound : ∀ v : PhysSpace, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ M)
    (decayRate : ℝ) (hdecayRate : 0 < decayRate)
    (linear_exp_decay : ∀ w : PhysSpace, centered w → isLinear w →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t w w ≤ C * Real.exp (-decayRate * t))
    (cyl_dominated_by_linear : ∀ v : PhysSpace, centered v → isCylinder v →
      ∃ w : PhysSpace, ∃ C : ℝ, centered w ∧ isLinear w ∧ 0 ≤ C ∧
        ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * pair t w w)
    (decay_on_cyl_to_centered : ∀ r : ℝ,
      (∀ v : PhysSpace, centered v → isCylinder v →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)) →
      ∀ v : PhysSpace, centered v →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t))
    (linear_lower_witness : ∃ w : PhysSpace, ∃ c : ℝ, ∃ Λ : ℝ,
      centered w ∧ isLinear w ∧ 0 < c ∧ 0 < Λ ∧
        ∀ t : ℝ, 0 ≤ t → c * Real.exp (-Λ * t) ≤ pair t w w) :
    (1 / 2 < delta ∧ delta < 3 / 4) ∧
    ((∃ X : LimitLaw,
        (∀ f : Test,
          Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f)) ∧
          ∀ g : Eucl, lawCharFn X (act g f) = lawCharFn X f) ∧
        (∀ (j : ℕ) (fs : Fin j → Test),
          Filter.Tendsto (fun k => jointMom_R k j fs) Filter.atTop (nhds (lawMom X j fs)) ∧
          ∀ g : Eucl, lawMom X j (fun i => act g (fs i)) = lawMom X j fs) ∧
        (∀ (a : ℝ × ℝ × ℝ) (f : Test),
          lawMom X 1 (fun _ => act (translate a) f) = lawMom X 1 (fun _ => f)) ∧
        (∀ f : Test, var_lim f ≤ (C_row_scale / c_scale ^ 2) * (l2Norm f) ^ 2) ∧
        (∀ f : Test, logLaplace_lim f ≤ (C_crit / (2 * c_scale ^ 2)) * proxyKernelInt f) ∧
        (∃ f : Test,
          let m1 := lawMom X 1 (fun _ => f)
          let m2 := lawMom X 2 (fun _ => f)
          let m3 := lawMom X 3 (fun _ => f)
          let m4 := lawMom X 4 (fun _ => f)
          m4 - 4 * m3 * m1 - 3 * m2 ^ 2 + 12 * m2 * m1 ^ 2 - 6 * m1 ^ 4 ≠ 0)) ∧
      ((∀ v : PhysSpace, isPosTime v → 0 ≤ pair 0 v v) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ v : PhysSpace, pair t v v ≤ pair 0 v v) ∧
       (∀ v : PhysSpace,
         (∀ t : ℝ, 0 ≤ t → pair t v v = pair 0 v v) →
         pair 0 (centeredPart v) (centeredPart v) = 0) ∧
       0 < sSup {r : ℝ | ∀ v : PhysSpace, centered v →
         ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)} ∧
       (∃ Λ : ℝ, 0 < Λ ∧ sSup {r : ℝ | ∀ v : PhysSpace, centered v →
         ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)} ≤ Λ) ∧
       sSup {r : ℝ | ∀ v : PhysSpace, centered v →
         ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)} =
         sSup {r : ℝ | ∀ w : PhysSpace, (centered w ∧ isLinear w) →
           ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t w w ≤ C * Real.exp (-r * t)})) :=
  Proofs.sec2_bulk_scaling_limit_from_deep_finite_volume_reductions_proof
    delta hdelta Test Eucl act translate l2Norm proxyKernelInt LimitLaw lawCharFn lawMom
    charFn_R charFn_M charFn_lim_M hcutoff_441 cutoff_R_tendsto charFn_eucl_err
    continuity_bridge jointMom_R jointMom_eucl_err var_R var_lim logLaplace_R logLaplace_lim
    critKer_R meshL2_R c_scale C_crit C_row_scale hc_scale hC_crit hC_row_scale
    hfin_tilt_exhaust critKer_tendsto meshL2_tendsto var_R_tendsto logLaplace_R_tendsto
    uniform_integrability_moments shortDistTest shortDistScale critFourthCumulant hcrit_ne
    hshortDist_coupling isPosTime centered isCylinder isLinear centeredPart centered_centeredPart
    pair reflForm_R reflForm_R_nonneg reflForm_tendsto pair_nonneg_of_posTime
    invariant_centeredPart semigroup_cs semigroup_uniform_bound decayRate hdecayRate
    linear_exp_decay cyl_dominated_by_linear decay_on_cyl_to_centered linear_lower_witness


/-! ### (Section 4 (torus spectrum) concrete free-cube & torus local-spec isomorphism) -/

/-- Section 4.2 (standalone): Existence, zero-wraparound, interior/boundary partition & separation,
and uniqueness of the concrete non-periodic free `ℤ³` cube `FiniteIsingModel` on
`Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)`. -/
theorem free_cube_ising_model_exists_and_unique (rad : ℕ) (β h : ℝ) (hβ : 0 ≤ β) :
    let V := Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    let J_free : V → V → ℝ := fun u v =>
      if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
      then β else 0
    let FreeInt : Finset V := Finset.univ.filter (fun u =>
      0 < u.1.1 ∧ u.1.1 < 2 * rad ∧ 0 < u.2.1.1 ∧ u.2.1.1 < 2 * rad ∧
      0 < u.2.2.1 ∧ u.2.2.1 < 2 * rad)
    let FreeBd : Finset V := Finset.univ.filter (fun u =>
      u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
      u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
    (∃ M_free : FiniteIsingModel V, (∀ u v, M_free.J u v = J_free u v) ∧ (∀ u, M_free.h u = h)) ∧
    (Disjoint FreeInt FreeBd ∧ FreeInt ∪ FreeBd = Finset.univ ∧
      (∀ M_free : FiniteIsingModel V,
        (∀ u v, M_free.J u v = J_free u v) → (∀ u, M_free.h u = h) →
        (∀ u ∈ FreeInt, ∀ v : V, v ∉ FreeInt ∪ FreeBd → M_free.J u v = 0) ∧
        (1 ≤ rad →
          ∀ u v : V,
            ((u.1.1 = 0 ∧ v.1.1 = 2 * rad) ∨ (u.2.1.1 = 0 ∧ v.2.1.1 = 2 * rad) ∨
             (u.2.2.1 = 0 ∧ v.2.2.1 = 2 * rad)) → M_free.J u v = 0))) ∧
    (∀ M₁ M₂ : FiniteIsingModel V,
      (∀ u v, M₁.J u v = J_free u v) → (∀ u, M₁.h u = h) →
      (∀ u v, M₂.J u v = J_free u v) → (∀ u, M₂.h u = h) →
      (∀ σ, M₁.hamiltonian σ = M₂.hamiltonian σ) ∧
      (∀ σ, M₁.prob σ = M₂.prob σ) ∧
      (∀ f, M₁.expect f = M₂.expect f) ∧
      (∀ S τ f, M₁.condExpect S τ f = M₂.condExpect S τ f)) :=
  Proofs.free_cube_ising_model_exists_and_unique_proof rad β h hβ

/-- Section 4.2 (standalone): Exact torus-cube → non-periodic free-cube local-specification
isomorphism (both unpinned and pinned-prefix, plus exact central `R × R` patch correspondence). -/
theorem torus_box_cube_to_free_cube_local_spec_iso
    (W1 W2 W3 R : ℕ) (hW1 : 1 ≤ W1) (hW2 : 1 ≤ W2) (hW3 : 1 ≤ W3) (hR : 3 ≤ R)
    [NeZero (W1 * R)] [NeZero (W2 * R)] [NeZero (W3 * R)]
    (β h : ℝ) (hβ : 0 ≤ β)
    (rad : ℕ) (hrad : 1 ≤ rad)
    (hfit1 : 2 * rad < W1 * R) (hfit2 : 2 * rad < W2 * R) (hfit3 : 2 * rad < W3 * R)
    (c : TorusBox W1 W2 W3 R)
    (M_free : FiniteIsingModel (Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)))
    (hJ_free : ∀ u v : Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1),
      M_free.J u v =
        if (if v.1.1 ≤ u.1.1 then u.1.1 - v.1.1 else v.1.1 - u.1.1) +
           (if v.2.1.1 ≤ u.2.1.1 then u.2.1.1 - v.2.1.1 else v.2.1.1 - u.2.1.1) +
           (if v.2.2.1 ≤ u.2.2.1 then u.2.2.1 - v.2.2.1 else v.2.2.1 - u.2.2.1) = 1
        then β else 0)
    (hh_free : ∀ u, M_free.h u = h) :
    let Mbox := torusBoxModel W1 W2 W3 R hW1 hW2 hW3 hR β h hβ
    let Vfree := Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)
    let emb : Vfree → TorusBox W1 W2 W3 R := fun u =>
      (c.1 + (u.1.1 : ZMod (W1 * R)) - (rad : ZMod (W1 * R)),
       c.2.1 + (u.2.1.1 : ZMod (W2 * R)) - (rad : ZMod (W2 * R)),
       c.2.2 + (u.2.2.1 : ZMod (W3 * R)) - (rad : ZMod (W3 * R)))
    let Int_c : Finset (TorusBox W1 W2 W3 R) :=
      Finset.univ.filter (fun x =>
        min (x.1 - c.1).val (c.1 - x.1).val < rad ∧
        min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val < rad ∧
        min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val < rad)
    let Bd_c : Finset (TorusBox W1 W2 W3 R) :=
      Finset.univ.filter (fun x =>
        min (x.1 - c.1).val (c.1 - x.1).val ≤ rad ∧
        min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val ≤ rad ∧
        min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val ≤ rad ∧
        ¬(min (x.1 - c.1).val (c.1 - x.1).val < rad ∧
          min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val < rad ∧
          min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val < rad))
    let FreeInt : Finset Vfree := Finset.univ.filter (fun u =>
      0 < u.1.1 ∧ u.1.1 < 2 * rad ∧ 0 < u.2.1.1 ∧ u.2.1.1 < 2 * rad ∧
      0 < u.2.2.1 ∧ u.2.2.1 < 2 * rad)
    let FreeBd : Finset Vfree := Finset.univ.filter (fun u =>
      u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
      u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
    Disjoint Int_c Bd_c ∧
    (∀ x ∈ Int_c, ∀ y : TorusBox W1 W2 W3 R, y ∉ Int_c ∪ Bd_c → Mbox.J x y = 0) ∧
    ∃ (eInt : Int_c ≃ FreeInt) (eBd : Bd_c ≃ FreeBd),
      (∀ u : FreeInt, (eInt.symm u).1 = emb u.1) ∧
      (∀ u : FreeBd, (eBd.symm u).1 = emb u.1) ∧
      (∀ x y : Int_c, Mbox.J x.1 y.1 = M_free.J (eInt x).1 (eInt y).1) ∧
      (∀ (x : Int_c) (y : Bd_c), Mbox.J x.1 y.1 = M_free.J (eInt x).1 (eBd y).1) ∧
      (∀ x : Int_c, Mbox.h x.1 = M_free.h (eInt x).1) ∧
      (∀ (C : Finset (TorusBox W1 W2 W3 R)) (τ : SpinConfig C),
        let C_free : Finset Vfree := Finset.univ.filter (fun u => emb u ∈ C)
        let τ_free : SpinConfig C_free := fun u => τ ⟨emb u.1, (Finset.mem_filter.mp u.2).2⟩
        let M_pin := pinnedPrefixModel Mbox C τ
        let M_free_pin := pinnedPrefixModel M_free C_free τ_free
        (∀ x y : Int_c, M_pin.J x.1 y.1 = M_free_pin.J (eInt x).1 (eInt y).1) ∧
        (∀ (x : Int_c) (y : Bd_c), M_pin.J x.1 y.1 = M_free_pin.J (eInt x).1 (eBd y).1) ∧
        (∀ x : Int_c, M_pin.h x.1 = M_free_pin.h (eInt x).1)) ∧
      (∀ (i1 i2 : ℕ), i1 < W1 → i2 < W2 → R ≤ rad →
        c.1 = ((i1 * R : ℕ) : ZMod (W1 * R)) → c.2.1 = ((i2 * R : ℕ) : ZMod (W2 * R)) →
        let PatchFree : Finset Vfree := Finset.univ.filter (fun u =>
          rad ≤ u.1.1 ∧ u.1.1 < rad + R ∧ rad ≤ u.2.1.1 ∧ u.2.1.1 < rad + R ∧ u.2.2.1 = rad)
        PatchFree ⊆ FreeInt ∧
        ∀ x : Int_c,
          (x.1.2.2 = c.2.2 ∧ x.1.1.val / R = i1 ∧ x.1.2.1.val / R = i2) ↔
            (eInt x).1 ∈ PatchFree) :=
  Proofs.torus_box_cube_to_free_cube_local_spec_iso_proof
    W1 W2 W3 R hW1 hW2 hW3 hR β h hβ rad hrad hfit1 hfit2 hfit3 c M_free hJ_free hh_free

/-- Section 4.2–4.3 (conditional Section 4 (torus spectrum) `#110` concrete free-cube bridge):
Eliminates all existential `(V_ref, M_ref, eInt, eBd)` and `(V_s, M_s, eInt_s, eBd_s)` (and the
`∀ t, ∃ eInt eBd` loop) by stating bulk Gibbs local matching and Huang Cor. 14.10 directly on the
concrete non-periodic free `ℤ³` cube `M_free` and `pinnedPrefixModel M_free C_free τ_free`,
discharging BOTH `#103`'s `h_local_mid_small` (with `M_bd = c_hi / c_lo ≥ 1`) AND `hlocal_dlr`. -/
theorem sec4_group3_discharge_from_concrete_free_cube
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (hm : 0 < m)
    (E : ∀ ν : ℝ, 0 < ν → ν < m → ExteriorComparisonSystem reg seq)
    (hE_ν : ∀ ν (h1 : 0 < ν) (h2 : ν < m), (E ν h1 h2).ν = ν)
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi)
    (k_loc w_loc : ℕ)
    (h_mid_free_cube_and_huang :
      ∀ (h1 : 0 < m / 2) (h2 : m / 2 < m),
        let E_half := E (m / 2) h1 h2
        ∀ (K w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          1 ≤ K → w_loc ≤ w → k_loc ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          16 ≤ lw →
          let R := seq.R k
          let d : ℝ := (lw : ℝ) / 8
          let r_L : ℕ := (lw * R + 7) / 8
          let r_s : ℕ := 4 * R
          let VL := Fin (2 * r_L + 1) × Fin (2 * r_L + 1) × Fin (2 * r_L + 1)
          let Vs := Fin (2 * r_s + 1) × Fin (2 * r_s + 1) × Fin (2 * r_s + 1)
          let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
          let FreeBd_L : Finset VL := Finset.univ.filter (fun u =>
            u.1.1 = 0 ∨ u.1.1 = 2 * r_L ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * r_L ∨
            u.2.2.1 = 0 ∨ u.2.2.1 = 2 * r_L)
          let Patch_L : Finset VL := Finset.univ.filter (fun u =>
            r_L ≤ u.1.1 ∧ u.1.1 < r_L + R ∧ r_L ≤ u.2.1.1 ∧ u.2.1.1 < r_L + R ∧ u.2.2.1 = r_L)
          let FreeBd_s : Finset Vs := Finset.univ.filter (fun u =>
            u.1.1 = 0 ∨ u.1.1 = 2 * r_s ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * r_s ∨
            u.2.2.1 = 0 ∨ u.2.2.1 = 2 * r_s)
          let Patch_s : Finset Vs := Finset.univ.filter (fun u =>
            r_s ≤ u.1.1 ∧ u.1.1 < r_s + R ∧ r_s ≤ u.2.1.1 ∧ u.2.1.1 < r_s + R ∧ u.2.2.1 = r_s)
          ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → 2 * lw ≤ t →
            letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
            letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
            letI : NeZero (t * R) := neZero_mul_of_ge ht (seq.R_ge_three k)
            (∀ (M_free_L : FiniteIsingModel VL),
              (∀ u v : VL, M_free_L.J u v =
                if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
                then seq.β k else 0) →
              (∀ u : VL, M_free_L.h u = seq.h k) →
              ∀ _b : Fin (2 * (w1 * w2)),
                ∃ (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
                  (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
                  (D_L : BIdx → Set (E_half.Ω k)),
                  (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                    0 < (E_half.prob k (A_L u)).toReal) ∧
                  (∀ idx : BIdx,
                    @MeasurableSet (E_half.Ω k)
                      (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                    0 < (E_half.prob k (D_L idx)).toReal) ∧
                  (∀ (u : Bool) (b_ref : SpinConfig FreeBd_L),
                    ∃ idx : BIdx,
                      M_free_L.condExpect FreeBd_L b_ref
                        (fun σ => if ∀ v : Patch_L, σ v.1 = u then (1 : ℝ) else 0) =
                      (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                        (E_half.prob k (D_L idx)).toReal)) ∧
            (∀ (M_free_s : FiniteIsingModel Vs),
              (∀ u v : Vs, M_free_s.J u v =
                if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
                then seq.β k else 0) →
              (∀ u : Vs, M_free_s.h u = seq.h k) →
              ∀ (i : SpinConfig (torusBoxRow0 w1 w2 t R)) (a : Fin (w1 * w2)),
                let A_pat : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a' =>
                  let ij := finProdFinEquiv.symm a'
                  Finset.univ.filter (fun x => x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
                ∀ (hA_union : Finset.univ.biUnion A_pat = torusBoxRow0 w1 w2 t R),
                  let ij := finProdFinEquiv.symm a
                  let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
                  let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
                  let emb_s : Vs → TorusBox w1 w2 t R := fun u =>
                    (c1 + (u.1.1 : ZMod (w1 * R)) - (r_s : ZMod (w1 * R)),
                     c2 + (u.2.1.1 : ZMod (w2 * R)) - (r_s : ZMod (w2 * R)),
                     (0 : ZMod (t * R)) + (u.2.2.1 : ZMod (t * R)) - (r_s : ZMod (t * R)))
                  let C_a := prefixSubset A_pat a.1
                  let τ_a := restrictToPrefix A_pat hA_union i a.1
                  let C_free : Finset Vs := Finset.univ.filter (fun u => emb_s u ∈ C_a)
                  let τ_free : SpinConfig C_free := fun u => τ_a ⟨emb_s u.1, (Finset.mem_filter.mp u.2).2⟩
                  let M_s_pin := pinnedPrefixModel M_free_s C_free τ_free
                  ∀ (τD_free : SpinConfig Patch_s),
                    (∀ u : Patch_s, ∀ (hmem : emb_s u.1 ∈ torusBoxRow0 w1 w2 t R),
                      τD_free u = i ⟨emb_s u.1, hmem⟩) →
                    ∀ b_ref : SpinConfig FreeBd_s,
                      c_lo * (∑ σ ∈ pinConfigs Patch_s τD_free, M_s_pin.prob σ) *
                          (∑ σ ∈ pinConfigs FreeBd_s b_ref, M_s_pin.prob σ) ≤
                        M_s_pin.jointMarginalProb Patch_s FreeBd_s τD_free b_ref ∧
                      M_s_pin.jointMarginalProb Patch_s FreeBd_s τD_free b_ref ≤
                        c_hi * (∑ σ ∈ pinConfigs Patch_s τD_free, M_s_pin.prob σ) *
                          (∑ σ ∈ pinConfigs FreeBd_s b_ref, M_s_pin.prob σ)))
    (h_square_free_cube :
      ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < m),
        ∃ k_pat w_pat : ℕ,
          ∀ (k w : ℕ) (_hw : 1 ≤ w), k_pat ≤ k → max w_pat 8 ≤ w →
            let R : ℕ := seq.R k
            let l : ℕ := w / 4
            let d : ℝ := (l : ℝ) - 1
            let rad : ℕ := (l - 1) * R
            let Vfree := Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)
            let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
            let RefBd : Finset Vfree :=
              Finset.univ.filter (fun u =>
                u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨
                u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
                u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
            let PatchFree : Finset Vfree := Finset.univ.filter (fun u =>
              rad ≤ u.1.1 ∧ u.1.1 < rad + R ∧ rad ≤ u.2.1.1 ∧ u.2.1.1 < rad + R ∧ u.2.2.1 = rad)
            ∀ (M_free : FiniteIsingModel Vfree),
              (∀ u v : Vfree, M_free.J u v =
                if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
                then seq.β k else 0) →
              (∀ u : Vfree, M_free.h u = seq.h k) →
              ∃ (g_p : Fin (w * w) → (E ν hν0 hνm).Geom k d)
                (A_p : Fin (w * w) → Bool → Set ((E ν hν0 hνm).Ω k))
                (D_p : Fin (w * w) → SpinConfig RefBd → Set ((E ν hν0 hνm).Ω k)),
                (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                        0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
                (∀ j b_ref, @MeasurableSet ((E ν hν0 hνm).Ω k)
                    (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j)))
                    (D_p j b_ref) ∧
                    0 < ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b_ref)).toReal ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b_ref)).toReal) ∧
                (∀ j e (b_ref : SpinConfig RefBd),
                  M_free.condExpect RefBd b_ref
                    (fun σ => if ∀ v : PatchFree, σ v.1 = e then (1 : ℝ) else 0) =
                  ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j b_ref)).toReal /
                    ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal)) :
    (1 ≤ c_hi / c_lo ∧
      ∀ (h1 : 0 < m / 2) (h2 : m / 2 < m),
        let E_half := E (m / 2) h1 h2
        ∀ (K w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          1 ≤ K → w_loc ≤ w → k_loc ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          16 ≤ lw →
          let d : ℝ := (lw : ℝ) / 8
          ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → 2 * lw ≤ t →
            letI : NeZero (w1 * seq.R k) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
            letI : NeZero (w2 * seq.R k) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
            letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
            let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            let A := torusBoxRow0 w1 w2 t (seq.R k)
            let L := torusBoxMidLayers w1 w2 t (seq.R k) (seq.R k * lw)
            let B := torusBoxRowAt w1 w2 t (seq.R k) (seq.R k * lw)
            ∃ (p q : ℕ) (_ : 1 ≤ p) (A_pat : Fin p → Finset (TorusBox w1 w2 t (seq.R k)))
              (L_pat : Fin q → Finset (TorusBox w1 w2 t (seq.R k))),
              (p : ℝ) ≤ 4 * (w : ℝ) ^ 2 ∧ (q : ℝ) ≤ 8 * (w : ℝ) ^ 2 ∧
              (∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) ∧
              (∃ hA_union : Finset.univ.biUnion A_pat = A,
                (∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
                Finset.univ.biUnion L_pat = L ∧
                (∀ b : Fin q,
                  ∃ (Int_L S_L : Finset (TorusBox w1 w2 t (seq.R k)))
                    (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
                    (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
                    (D_L : BIdx → Set (E_half.Ω k)),
                    L_pat b ⊆ Int_L ∧ Disjoint Int_L S_L ∧
                    Disjoint Int_L A ∧ Disjoint S_L A ∧
                    Disjoint Int_L B ∧ Disjoint S_L B ∧
                    (∀ x ∈ Int_L, ∀ y : TorusBox w1 w2 t (seq.R k),
                      y ∉ Int_L ∪ S_L → Mbox.J x y = 0) ∧
                    (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                      0 < (E_half.prob k (A_L u)).toReal) ∧
                    (∀ idx : BIdx,
                      @MeasurableSet (E_half.Ω k)
                        (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                      0 < (E_half.prob k (D_L idx)).toReal) ∧
                    (∀ (u : Bool) (b_cfg : SpinConfig S_L),
                      ∃ idx : BIdx,
                        Mbox.condExpect S_L b_cfg
                          (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0) =
                        (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                          (E_half.prob k (D_L idx)).toReal)) ∧
                (∀ (i : SpinConfig A) (a : Fin p),
                  let C_a := prefixSubset A_pat a.1
                  let τ_a := restrictToPrefix A_pat hA_union i a.1
                  let M_a := pinnedPrefixModel Mbox C_a τ_a
                  let D_a := A_pat a
                  let τD := restrictToPatch A_pat hA_union i a
                  ∃ (Int_s S_s : Finset (TorusBox w1 w2 t (seq.R k))) (m_s : ℝ),
                    0 < m_s ∧ D_a ⊆ Int_s ∧ Disjoint Int_s S_s ∧
                    Disjoint Int_s L ∧ Disjoint S_s L ∧
                    (∀ x ∈ Int_s, ∀ y : TorusBox w1 w2 t (seq.R k),
                      y ∉ Int_s ∪ S_s → M_a.J x y = 0) ∧
                    (∀ b_cfg : SpinConfig S_s,
                      m_s ≤ M_a.condExpect S_s b_cfg
                        (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ∧
                      M_a.condExpect S_s b_cfg
                        (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ≤
                        (c_hi / c_lo) * m_s)))) ∧
    (∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < m),
      ∃ C_pat : ℝ, ∃ k_pat w_pat : ℕ, 0 < C_pat ∧
        ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → w_pat ≤ w →
          letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
          let l : ℕ := w / 4
          let d : ℝ := (l : ℝ) - 1
          ∃ (p : ℕ) (g_p : Fin p → (E ν hν0 hνm).Geom k d)
            (A_p : Fin p → Bool → Set ((E ν hν0 hνm).Ω k))
            (BIdx : Fin p → Type) (_ : ∀ j, Fintype (BIdx j)) (_ : ∀ j, Nonempty (BIdx j))
            (D_p : ∀ j, BIdx j → Set ((E ν hν0 hνm).Ω k)) (t0 : ℕ),
            (p : ℝ) ≤ C_pat * (w : ℝ) ^ 2 ∧
            (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
            (∀ j b, @MeasurableSet ((E ν hν0 hνm).Ω k)
                (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j))) (D_p j b) ∧
                0 < ((E ν hν0 hνm).prob k (D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b)).toReal) ∧
            ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t →
              letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
              let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k)
                (seq.β k) (seq.h k) (seq.β_pos k).le
              ∃ (U Int Bd : Fin p → Finset (TorusBox w w t (seq.R k))),
                (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
                Finset.univ.biUnion U = torusBoxRow0 w w t (seq.R k) ∧
                ∀ j : Fin p,
                  U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
                  Disjoint (Int j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  Disjoint (Bd j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  (∀ x ∈ Int j, ∀ y : TorusBox w w t (seq.R k), y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
                  ∀ (e : Bool) (b : SpinConfig (Bd j)),
                    ∃ idx : BIdx j,
                      Mbox.condExpect (Bd j) b
                        (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) =
                      ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j idx)).toReal /
                        ((E ν hν0 hνm).prob k (D_p j idx)).toReal) :=
  Proofs.sec4_group3_discharge_from_concrete_free_cube_proof
    m hm E hE_ν c_lo c_hi hc_lo hcle k_loc w_loc h_mid_free_cube_and_huang h_square_free_cube


/-! ### Section 3 (general-B enlargement, finite tree, and Theorem 3.1 bridge) -/

theorem sec3_general_B_enlargement_finite_tree_and_obs_recurrence :
    -- Clause 1: General-`B` initial enlargement `#83(3) → #99(1) → #82` on `FiniteIsingModel V`
    (∀ {V ι : Type} [Fintype V] [DecidableEq V]
       (M : FiniteIsingModel V) (B_fin Outer₀ Ext : Finset V) (e : Bool)
       (B : ι → Finset V) (dist : ι → ℝ)
       {p₀ : ℕ} (V_pat₀ : Fin p₀ → Finset V) (C_idx₀ : Fin p₀ → ι) (H₀ : ℝ)
       (ρ c1 c2 α ν M_term d : ℝ) (s d_shift : ℕ),
       0 < ρ → ρ < 1 / 4 → 1 ≤ s →
       0 ≤ c1 → 0 ≤ c2 → 0 < α → c1 * c2 ≤ α → 0 ≤ M_term →
       0 < ν → α ≤ Real.exp (-ν * ((1 + 2 * ρ) * (s : ℝ))) →
       (d_shift : ℝ) + 2 * (s : ℝ) ≤ d →
       Ext ⊆ Outer₀ →
       (∀ j : Fin p₀, V_pat₀ j ⊆ B (C_idx₀ j)) →
       (∀ i j : Fin p₀, i ≠ j → Disjoint (V_pat₀ i) (V_pat₀ j)) →
       Disjoint Outer₀ (Finset.univ.biUnion V_pat₀) →
       Disjoint Outer₀ B_fin →
       Disjoint (Finset.univ.biUnion V_pat₀) B_fin →
       (∀ x ∈ Outer₀, ∀ y : V, y ∉ Outer₀ ∪ Finset.univ.biUnion V_pat₀ → M.J x y = 0) →
       0 ≤ H₀ →
       (∀ (eB : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat₀)),
         M.condExpect (Finset.univ.biUnion V_pat₀) τ
           (fun σ => if ∀ v : B_fin, σ v.1 = eB then
             (∑ ρ ∈ pinConfigs B_fin (fun _ => eB), M.prob ρ)⁻¹ else 0) ≤ H₀) →
       (∀ j : Fin p₀, d - (d_shift : ℝ) ≤ dist (C_idx₀ j)) →
       (∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
         let pUe : ℝ := ∑ ρ ∈ pinConfigs Ext (fun _ => e), M.prob ρ
         let W : SpinConfig V → ℝ :=
           fun σ => spinVal e * (if ∀ u : Ext, σ u.1 = e then 1 else 0) / pUe
         M.pinOsc W (B z) ≤ M_term) →
       (∀ z : ι, 2 * (s : ℝ) ≤ dist z →
         ∃ (Int E Outer : Finset V)
           (p₁ : ℕ) (U B_cube : Fin p₁ → Finset V)
           (p₂ : ℕ) (V_pat : Fin p₂ → Finset V) (C_idx : Fin p₂ → ι) (H : ℝ),
           B z ⊆ Int ∧ Int ⊆ E ∧ Ext ⊆ Outer ∧
           (∀ i, U i ⊆ E) ∧ (∀ i, U i ⊆ B_cube i) ∧
           (∀ i j : Fin p₁, i ≠ j → Disjoint (U i) (U j)) ∧
           Disjoint Int (Finset.univ.biUnion U) ∧ Disjoint E Outer ∧
           (∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Finset.univ.biUnion U → M.J x y = 0) ∧
           (∑ i : Fin p₁,
             max (M.pinOsc (fun σ => if ∀ v : B z, σ v.1 = true then
                    (∑ τ ∈ pinConfigs (B z) (fun _ => true), M.prob τ)⁻¹ else 0) (B_cube i))
                 (M.pinOsc (fun σ => if ∀ v : B z, σ v.1 = false then
                    -(∑ τ ∈ pinConfigs (B z) (fun _ => false), M.prob τ)⁻¹ else 0) (B_cube i))) ≤
             c1 ∧
           0 ≤ H ∧ H * (p₂ : ℝ) ≤ c2 ∧
           (∀ j, V_pat j ⊆ B (C_idx j)) ∧
           (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
           Disjoint Outer (Finset.univ.biUnion V_pat) ∧
           Disjoint (Finset.univ.biUnion V_pat) E ∧
           (∀ x ∈ Outer, ∀ y : V, y ∉ Outer ∪ Finset.univ.biUnion V_pat → M.J x y = 0) ∧
           (∀ (eE : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat)),
             M.condExpect (Finset.univ.biUnion V_pat) τ
               (fun σ => if ∀ v : E, σ v.1 = eE then
                 (∑ ρ ∈ pinConfigs E (fun _ => eE), M.prob ρ)⁻¹ else 0) ≤ H) ∧
           (∀ j : Fin p₂, dist z - (1 + 2 * ρ) * (s : ℝ) ≤ dist (C_idx j))) →
       let h : ℝ := (1 + 2 * ρ) * (s : ℝ)
       let n : ℕ := Nat.floor ((d - (d_shift : ℝ) - 2 * (s : ℝ)) / h)
       let pUe : ℝ := ∑ ρ ∈ pinConfigs Ext (fun _ => e), M.prob ρ
       let W : SpinConfig V → ℝ :=
         fun σ => spinVal e * (if ∀ u : Ext, σ u.1 = e then 1 else 0) / pUe
       let C_gen : ℝ :=
         H₀ * (p₀ : ℝ) * M_term * Real.exp (ν * ((d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ)))
       M.pinOsc W B_fin ≤ (H₀ * (p₀ : ℝ) * M_term) * α ^ n ∧
       M.pinOsc W B_fin ≤ C_gen * Real.exp (-ν * d) ∧
       ∀ i : SpinConfig B_fin,
         let pB : ℝ := ∑ σ ∈ pinConfigs B_fin i, M.prob σ
         |M.jointMarginalProb B_fin Ext i (fun _ => e) / (pB * pUe) - 1| ≤
           (H₀ * (p₀ : ℝ) * M_term) * α ^ n ∧
         |M.jointMarginalProb B_fin Ext i (fun _ => e) / (pB * pUe) - 1| ≤
           C_gen * Real.exp (-ν * d)) ∧
    -- Clause 2: Depth-`n` stopping arithmetic + finite-tree strict-slack exhaustion
    ((∀ (ρ ν α d : ℝ) (s d_shift : ℕ),
        0 < ρ → ρ < 1 / 4 → 1 ≤ s → 0 < ν → 0 < α →
        α ≤ Real.exp (-ν * ((1 + 2 * ρ) * (s : ℝ))) →
        (d_shift : ℝ) + 2 * (s : ℝ) ≤ d →
        let h : ℝ := (1 + 2 * ρ) * (s : ℝ)
        let n : ℕ := Nat.floor ((d - (d_shift : ℝ) - 2 * (s : ℝ)) / h)
        2 * (s : ℝ) + (n : ℝ) * h ≤ d - (d_shift : ℝ) ∧
        (1 - 2 * ρ) * (s : ℝ) ≤ d - (d_shift : ℝ) - ((n + 1 : ℕ) : ℝ) * h ∧
        d - (d_shift : ℝ) - ((n + 1 : ℕ) : ℝ) * h < 2 * (s : ℝ) ∧
        α ^ n ≤ Real.exp (ν * ((d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ))) * Real.exp (-ν * d)) ∧
      (∀ {T ι_ev : Type} [Fintype T]
         (a_seq : ℕ → T → ℝ) (a_lim : T → ℝ) (α : ℝ),
         (∀ t : T, Filter.Tendsto (fun n => a_seq n t) Filter.atTop (nhds (a_lim t))) →
         (∀ t : T, a_lim t < α) →
         ∀ (P_seq : ℕ → ι_ev → ℝ) (P_lim : ι_ev → ℝ),
           (∀ e : ι_ev, Filter.Tendsto (fun n => P_seq n e) Filter.atTop (nhds (P_lim e))) →
           ∃ N_tree : ℕ,
             (∀ n : ℕ, N_tree ≤ n → ∀ t : T, a_seq n t ≤ α) ∧
             (∀ e : ι_ev,
               Filter.Tendsto (fun n => P_seq (n + N_tree) e) Filter.atTop (nhds (P_lim e))))) ∧
    -- Clause 3: Concrete finite-Ising observable enlargement & FKG covariance recurrence
    (∀ {V : Type} [Fintype V] [DecidableEq V]
       (M : FiniteIsingModel V) {p₂ : ℕ}
       (B₀ E Ext : Finset V) (V_pat C_cube : Fin p₂ → Finset V)
       (Z : SpinConfig V → ℝ) (e : Bool)
       (C_L H K_loc J M_sup : ℝ),
       0 < C_L → 0 ≤ H → H * (p₂ : ℝ) ≤ C_L → 0 ≤ M_sup →
       Monotone Z →
       (∀ σ₁ σ₂, (∀ v ∈ Ext, σ₁ v = σ₂ v) → Z σ₁ = Z σ₂) →
       (∀ j : Fin p₂, V_pat j ⊆ C_cube j) →
       (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) →
       Disjoint Ext (Finset.univ.biUnion V_pat) →
       Disjoint Ext E →
       Disjoint (Finset.univ.biUnion V_pat) E →
       (∀ x ∈ Ext, ∀ y : V, y ∉ Ext ∪ Finset.univ.biUnion V_pat → M.J x y = 0) →
       (∀ (eE : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat)),
         M.condExpect (Finset.univ.biUnion V_pat) τ
           (fun σ => if ∀ v : E, σ v.1 = eE then
             (∑ ρ ∈ pinConfigs E (fun _ => eE), M.prob ρ)⁻¹ else 0) ≤ H) →
       (∀ j : Fin p₂, M.pinOsc Z (C_cube j) ≤ M_sup) →
       M.pinOsc Z B₀ ≤ (1 / (4 * C_L)) * M.pinOsc Z E + K_loc * J →
       let pBe : ℝ := ∑ σ ∈ pinConfigs B₀ (fun _ => e), M.prob σ
       let W_e : SpinConfig V → ℝ :=
         fun σ => spinVal e * (if ∀ v : B₀, σ v.1 = e then 1 else 0) / pBe
       0 ≤ M.cov W_e Z ∧
       M.cov W_e Z ≤ M.pinOsc Z B₀ ∧
       M.pinOsc Z B₀ ≤ (1 / 4 : ℝ) * M_sup + K_loc * J ∧
       M.cov W_e Z ≤ (1 / 4 : ℝ) * M_sup + K_loc * J) :=
  Proofs.sec3_general_B_enlargement_finite_tree_and_obs_recurrence_proof


/-! ### Section 3 (non-vacuous finite-tree exhaustion to Theorem 3.1) -/

theorem sec3_general_B_finite_tree_exhaustion_to_theorem31
    (m ν : ℝ) (hm : 0 < m) (hν0 : 0 < ν) (hνm : ν < m)
    -- Section 3.2 pin/enlargement + rotated-bump/lattice-tail inputs
    (C_L K_loc U_init V_init c_lat C_lat C_bump r_0 : ℝ)
    (hCL_pos : 0 < C_L) (hK_pos : 0 < K_loc)
    (hUi : 0 ≤ U_init) (hVi : 0 ≤ V_init)
    (hc_lat : 0 < c_lat) (hClat : 0 ≤ C_lat) (hCbump : 0 ≤ C_bump) (_hr0 : 0 ≤ r_0)
    (U V J : ℝ → ℝ) (J_R : ℕ → ℝ → ℝ)
    (hU_nn : ∀ s, 0 ≤ U s) (hV_nn : ∀ s, 0 ≤ V s)
    (hU_base : ∀ s, 1 / 2 ≤ s → s < 1 → U s ≤ U_init)
    (hV_base : ∀ s, 1 / 2 ≤ s → s < 1 → V s ≤ V_init)
    (hU_pin_enl : ∀ s : ℝ, 1 ≤ s →
      ∃ U_enl : ℝ,
        U s ≤ (1 / (4 * C_L)) * U_enl + K_loc * J s ∧
        U_enl ≤ C_L * U (s - min (1 / 4) (Real.log 2 / (2 * m))))
    (hV_pin_enl : ∀ s : ℝ, 1 ≤ s →
      ∃ V_enl : ℝ,
        V s ≤ (1 / (4 * C_L)) * V_enl + K_loc * U s ∧
        V_enl ≤ C_L * V (s - min (1 / 4) (Real.log 2 / (2 * m))))
    (hJ_bump : ∀ (s M_cut : ℝ), 1 ≤ s → s ≤ M_cut →
      ∃ k0 : ℕ, ∀ k ≥ k0, ∀ r : ℝ, s ≤ r → r ≤ M_cut →
        J_R k r ≤ C_bump * Real.exp (-m * (r - 2 * r_0)))
    (hJ_lat : ∀ (k : ℕ) (r : ℝ), 1 ≤ r → J_R k r ≤ C_lat * Real.exp (-c_lat * r))
    (hJ_env : ∀ (s B_bound : ℝ), 1 ≤ s →
      (∃ k0 : ℕ, ∀ k ≥ k0, ∀ r : ℝ, s ≤ r → J_R k r ≤ B_bound) → J s ≤ B_bound)
    -- Infinite-volume spaces & general-`B` + non-vacuous strict-slack finite-tree exhaustion
    (Ω : ℕ → Type) (instMS : ∀ k : ℕ, MeasurableSpace (Ω k))
    (prob : ∀ k : ℕ, @MeasureTheory.Measure (Ω k) (instMS k))
    (isProb : ∀ k : ℕ, @MeasureTheory.IsProbabilityMeasure (Ω k) (instMS k) (prob k))
    (Geom : ℕ → ℝ → Type)
    (EventB : ∀ k d, Geom k d → Set (Set (Ω k)))
    (FinCylU : ∀ k d, Geom k d → Set (Set (Ω k)))
    (eventB_meas : ∀ k d (g : Geom k d), ∀ A ∈ EventB k d g, @MeasurableSet (Ω k) (instMS k) A)
    (finCylU_alg : ∀ k d (g : Geom k d), IsSetAlgebra (FinCylU k d g))
    (finCylU_meas : ∀ k d (g : Geom k d), ∀ D ∈ FinCylU k d g, @MeasurableSet (Ω k) (instMS k) D)
    (C_shell C_init M_small : ℝ) (hCshell : 0 < C_shell) (hCinit : 0 < C_init) (hMsmall : 0 < M_small)
    (d_shift : ℕ) (k_step : ℕ → ℝ → ℕ)
    (h_general_B_tree_exhaust :
      let ρ : ℝ := min (1 / 8) ((m - ν) / (4 * ν))
      ∀ (s : ℕ), 1 ≤ s → ∀ (α : ℝ), 0 < α →
        C_shell * (s : ℝ) ^ 6 * max (V (s : ℝ)) (4 * K_loc * U (s : ℝ)) < α →
        ∀ (k : ℕ) (d : ℝ), k_step s α ≤ k → ((d_shift + 2 * s + 1 : ℕ) : ℝ) ≤ d →
        ∀ (g : Geom k d) (A : Set (Ω k)) (D : Set (Ω k)),
          A ∈ EventB k d g → D ∈ FinCylU k d g →
          0 < (prob k A).toReal → 0 < (prob k D).toReal →
          ∃ (B_set U_set : Type) (_ : Fintype B_set) (_ : Fintype U_set)
            (_ : DecidableEq B_set) (_ : DecidableEq U_set)
            (μ : FiniteJointDist (SpinConfig B_set) (SpinConfig U_set))
            (Af : Finset (SpinConfig B_set)) (Df : Finset (SpinConfig U_set)),
            Af.Nonempty ∧ Df.Nonempty ∧
            (prob k (A ∩ D)).toReal = μ.jointProb Af Df ∧
            (prob k A).toReal = μ.margA Af ∧
            (prob k D).toReal = μ.margB Df ∧
            ∃ (Ext : ℕ → Type) (_ : ∀ n, Fintype (Ext n)) (_ : ∀ n, DecidableEq (Ext n))
              (M_n : ∀ n, FiniteIsingModel (B_set ⊕ U_set ⊕ Ext n))
              -- Actual finite patch tree `[Fintype ι]` of centers with strict slack on limiting law
              (ι : Type) (_ : Fintype ι) (dist : ι → ℝ)
              (c2 : ℝ) (a_lim : ι → ℝ) (c1_seq : ℕ → Bool → ι → ℝ),
              0 ≤ c2 ∧
              (∀ z : ι, a_lim z * c2 < α) ∧
              (∀ (n : ℕ) (e : Bool) (z : ι), 0 ≤ c1_seq n e z) ∧
              (∀ (e : Bool) (z : ι),
                Filter.Tendsto (fun n => c1_seq n e z) Filter.atTop (nhds (a_lim z))) ∧
              (∀ (i : SpinConfig B_set) (j : SpinConfig U_set),
                Filter.Tendsto (fun n =>
                  let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
                  let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                    Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                      Sum.inr_injective.comp Sum.inl_injective⟩
                  let i_fin : SpinConfig B_fin := fun v =>
                    Sum.elim i (fun _ => false) v.1
                  let j_fin : SpinConfig U_fin := fun v =>
                    Sum.elim (fun _ => false) (Sum.elim j (fun _ => false)) v.1
                  (M_n n).jointMarginalProb B_fin U_fin i_fin j_fin)
                  Filter.atTop (nhds (μ.p i j))) ∧
              -- On every finite model `M_n n`, general-`B` `#83(3)` + per-center shells bounded by `c1_seq n e z`
              ∀ (n : ℕ) (e : Bool),
                let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
                let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                  Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                    Sum.inr_injective.comp Sum.inl_injective⟩
                ∃ (Outer₀ : Finset (B_set ⊕ U_set ⊕ Ext n))
                  (B_fam : ι → Finset (B_set ⊕ U_set ⊕ Ext n))
                  (p₀ : ℕ) (V_pat₀ : Fin p₀ → Finset (B_set ⊕ U_set ⊕ Ext n))
                  (C_idx₀ : Fin p₀ → ι) (H₀ : ℝ),
                  U_fin ⊆ Outer₀ ∧
                  (∀ j : Fin p₀, V_pat₀ j ⊆ B_fam (C_idx₀ j)) ∧
                  (∀ i j : Fin p₀, i ≠ j → Disjoint (V_pat₀ i) (V_pat₀ j)) ∧
                  Disjoint Outer₀ (Finset.univ.biUnion V_pat₀) ∧
                  Disjoint Outer₀ B_fin ∧
                  Disjoint (Finset.univ.biUnion V_pat₀) B_fin ∧
                  (∀ x ∈ Outer₀, ∀ y : B_set ⊕ U_set ⊕ Ext n,
                    y ∉ Outer₀ ∪ Finset.univ.biUnion V_pat₀ → (M_n n).J x y = 0) ∧
                  0 ≤ H₀ ∧ H₀ * (p₀ : ℝ) ≤ C_init ∧
                  (∀ (eB : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat₀)),
                    (M_n n).condExpect (Finset.univ.biUnion V_pat₀) τ
                      (fun σ => if ∀ v : B_fin, σ v.1 = eB then
                        (∑ ρ' ∈ pinConfigs B_fin (fun _ => eB), (M_n n).prob ρ')⁻¹ else 0) ≤ H₀) ∧
                  (∀ j : Fin p₀, d - (d_shift : ℝ) ≤ dist (C_idx₀ j)) ∧
                  (∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
                    let pUe : ℝ := ∑ ρ' ∈ pinConfigs U_fin (fun _ => e), (M_n n).prob ρ'
                    let W : SpinConfig (B_set ⊕ U_set ⊕ Ext n) → ℝ :=
                      fun σ => spinVal e * (if ∀ u : U_fin, σ u.1 = e then 1 else 0) / pUe
                    (M_n n).pinOsc W (B_fam z) ≤ M_small) ∧
                  (∀ z : ι, 2 * (s : ℝ) ≤ dist z →
                    ∃ (Int E_set Outer : Finset (B_set ⊕ U_set ⊕ Ext n))
                      (p₁ : ℕ) (U_p B_cube : Fin p₁ → Finset (B_set ⊕ U_set ⊕ Ext n))
                      (p₂ : ℕ) (V_pat : Fin p₂ → Finset (B_set ⊕ U_set ⊕ Ext n))
                      (C_idx : Fin p₂ → ι) (H : ℝ),
                      B_fam z ⊆ Int ∧ Int ⊆ E_set ∧ U_fin ⊆ Outer ∧
                      (∀ i, U_p i ⊆ E_set) ∧ (∀ i, U_p i ⊆ B_cube i) ∧
                      (∀ i j : Fin p₁, i ≠ j → Disjoint (U_p i) (U_p j)) ∧
                      Disjoint Int (Finset.univ.biUnion U_p) ∧ Disjoint E_set Outer ∧
                      (∀ x ∈ Int, ∀ y : B_set ⊕ U_set ⊕ Ext n,
                        y ∉ Int ∪ Finset.univ.biUnion U_p → (M_n n).J x y = 0) ∧
                      (∑ i : Fin p₁,
                        max ((M_n n).pinOsc (fun σ => if ∀ v : B_fam z, σ v.1 = true then
                               (∑ τ ∈ pinConfigs (B_fam z) (fun _ => true), (M_n n).prob τ)⁻¹
                               else 0) (B_cube i))
                            ((M_n n).pinOsc (fun σ => if ∀ v : B_fam z, σ v.1 = false then
                               -(∑ τ ∈ pinConfigs (B_fam z) (fun _ => false), (M_n n).prob τ)⁻¹
                               else 0) (B_cube i))) ≤ c1_seq n e z ∧
                      0 ≤ H ∧ H * (p₂ : ℝ) ≤ c2 ∧
                      (∀ j, V_pat j ⊆ B_fam (C_idx j)) ∧
                      (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
                      Disjoint Outer (Finset.univ.biUnion V_pat) ∧
                      Disjoint (Finset.univ.biUnion V_pat) E_set ∧
                      (∀ x ∈ Outer, ∀ y : B_set ⊕ U_set ⊕ Ext n,
                        y ∉ Outer ∪ Finset.univ.biUnion V_pat → (M_n n).J x y = 0) ∧
                      (∀ (eE : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat)),
                        (M_n n).condExpect (Finset.univ.biUnion V_pat) τ
                          (fun σ => if ∀ v : E_set, σ v.1 = eE then
                            (∑ ρ' ∈ pinConfigs E_set (fun _ => eE), (M_n n).prob ρ')⁻¹
                            else 0) ≤ H) ∧
                      (∀ j : Fin p₂, dist z - (1 + 2 * ρ) * (s : ℝ) ≤ dist (C_idx j)))) :
    ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
      ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
        ∀ (g : Geom k d) (A : Set (Ω k)) (D : Set (Ω k)),
          A ∈ EventB k d g →
          @MeasurableSet (Ω k) (MeasurableSpace.generateFrom (FinCylU k d g)) D →
          0 < (prob k A).toReal → 0 < (prob k D).toReal →
          0 < (prob k (A ∩ D)).toReal ∧
          |Real.log ((prob k (A ∩ D)).toReal / ((prob k A).toReal * (prob k D).toReal))| ≤
            C * Real.exp (-ν * d) :=
  Proofs.sec3_general_B_finite_tree_exhaustion_to_theorem31_proof m ν hm hν0 hνm C_L K_loc U_init V_init c_lat C_lat C_bump r_0 hCL_pos hK_pos hUi hVi hc_lat hClat hCbump _hr0 U V J J_R hU_nn hV_nn hU_base hV_base hU_pin_enl hV_pin_enl hJ_bump hJ_lat hJ_env Ω instMS prob isProb Geom EventB FinCylU eventB_meas finCylU_alg finCylU_meas C_shell C_init M_small hCshell hCinit hMsmall d_shift k_step h_general_B_tree_exhaust


/-! ### Section 5.4 (C^2 non-stationary phase IBP chain & relativistic phase) -/

theorem sec5_c2_nonstationary_ibp_chain_and_relativistic_phase :
    -- Clause 1: General `C²` amplitude + `C³` non-stationary phase -> `N = 2` IBP chain
    (∀ (a b : ℝ), a ≤ b →
       ∀ (φ φ' φ'' φ''' : ℝ → ℝ) (c_φ M2 M3 : ℝ),
       0 < c_φ → 0 ≤ M2 → 0 ≤ M3 →
       (∀ k ∈ Set.Icc a b, HasDerivAt φ (φ' k) k) →
       (∀ k ∈ Set.Icc a b, HasDerivAt φ' (φ'' k) k) →
       (∀ k ∈ Set.Icc a b, HasDerivAt φ'' (φ''' k) k) →
       ContinuousOn φ (Set.Icc a b) → ContinuousOn φ' (Set.Icc a b) →
       ContinuousOn φ'' (Set.Icc a b) → ContinuousOn φ''' (Set.Icc a b) →
       (∀ k ∈ Set.Icc a b, c_φ ≤ |φ' k|) →
       (∀ k ∈ Set.Icc a b, |φ'' k| ≤ M2) →
       (∀ k ∈ Set.Icc a b, |φ''' k| ≤ M3) →
       ∀ (h0 h0' h0'' : ℝ → ℂ) (A0 A1 A2 : ℝ),
       0 ≤ A0 → 0 ≤ A1 → 0 ≤ A2 →
       (∀ k ∈ Set.Icc a b, HasDerivAt h0 (h0' k) k) →
       (∀ k ∈ Set.Icc a b, HasDerivAt h0' (h0'' k) k) →
       ContinuousOn h0 (Set.Icc a b) → ContinuousOn h0' (Set.Icc a b) →
       ContinuousOn h0'' (Set.Icc a b) →
       (h0 a = 0 ∧ h0 b = 0) → (h0' a = 0 ∧ h0' b = 0) →
       (∀ k ∈ Set.Icc a b, ‖h0 k‖ ≤ A0) →
       (∀ k ∈ Set.Icc a b, ‖h0' k‖ ≤ A1) →
       (∀ k ∈ Set.Icc a b, ‖h0'' k‖ ≤ A2) →
       let B2 : ℝ := A2 / c_φ ^ 2 + 3 * A1 * M2 / c_φ ^ 3 +
         A0 * (M3 / c_φ ^ 3 + 3 * M2 ^ 2 / c_φ ^ 4)
       ∃ h : Fin 3 → ℝ → ℂ,
         h 0 = h0 ∧
         (∀ k ∈ Set.Icc a b, φ' k ≠ 0) ∧
         (∀ m : Fin 3, ContinuousOn (h m) (Set.Icc a b)) ∧
         (∀ m : Fin 2, ∀ k ∈ Set.Icc a b,
           HasDerivAt (fun x => h m.castSucc x / (Complex.I * (φ' x : ℂ))) (h m.succ k) k) ∧
         (∀ m : Fin 2, h m.castSucc a = 0 ∧ h m.castSucc b = 0) ∧
         (∀ k ∈ Set.Icc a b, ‖h (Fin.last 2) k‖ ≤ B2) ∧
         (∫ k in a..b, ‖h (Fin.last 2) k‖) ≤ (b - a) * B2 ∧
         (∀ t : ℝ, t ≠ 0 →
           ‖∫ k in a..b, h0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
             ((b - a) * B2) / |t| ^ 2)) ∧
    -- Clause 2: Relativistic mass-shell phase `φ(p₁) = √(m² + p₁² + p₂²) - v₁ p₁ - v₂ p₂`
    (∀ (m p2 v1 v2 : ℝ), 0 < m →
       let ω : ℝ → ℝ := fun p1 => Real.sqrt (m ^ 2 + p1 ^ 2 + p2 ^ 2)
       let φ : ℝ → ℝ := fun p1 => ω p1 - v1 * p1 - v2 * p2
       let φ' : ℝ → ℝ := fun p1 => p1 / ω p1 - v1
       let φ'' : ℝ → ℝ := fun p1 => (m ^ 2 + p2 ^ 2) / (ω p1) ^ 3
       let φ''' : ℝ → ℝ := fun p1 => -(3 * p1 * (m ^ 2 + p2 ^ 2)) / (ω p1) ^ 5
       (∀ p1 : ℝ, HasDerivAt φ (φ' p1) p1) ∧
       (∀ p1 : ℝ, HasDerivAt φ' (φ'' p1) p1) ∧
       (∀ p1 : ℝ, HasDerivAt φ'' (φ''' p1) p1) ∧
       (∀ p1 : ℝ, 0 < φ'' p1 ∧ |φ'' p1| ≤ 1 / m) ∧
       (∀ p1 : ℝ, |φ''' p1| ≤ 3 / m ^ 2) ∧
       ∀ (a b δ : ℝ), a ≤ b → 0 < δ → (∀ p1 ∈ Set.Icc a b, δ ≤ |p1 / ω p1 - v1|) →
         ∀ (h0 h0' h0'' : ℝ → ℂ) (A0 A1 A2 : ℝ),
         0 ≤ A0 → 0 ≤ A1 → 0 ≤ A2 →
         (∀ k ∈ Set.Icc a b, HasDerivAt h0 (h0' k) k) →
         (∀ k ∈ Set.Icc a b, HasDerivAt h0' (h0'' k) k) →
         ContinuousOn h0 (Set.Icc a b) → ContinuousOn h0' (Set.Icc a b) →
         ContinuousOn h0'' (Set.Icc a b) →
         (h0 a = 0 ∧ h0 b = 0) → (h0' a = 0 ∧ h0' b = 0) →
         (∀ k ∈ Set.Icc a b, ‖h0 k‖ ≤ A0) →
         (∀ k ∈ Set.Icc a b, ‖h0' k‖ ≤ A1) →
         (∀ k ∈ Set.Icc a b, ‖h0'' k‖ ≤ A2) →
         let B_rel : ℝ := A2 / δ ^ 2 + 3 * A1 * (1 / m) / δ ^ 3 +
           A0 * ((3 / m ^ 2) / δ ^ 3 + 3 * (1 / m) ^ 2 / δ ^ 4)
         ∀ t : ℝ, t ≠ 0 →
           ‖∫ p1 in a..b, h0 p1 * Complex.exp (Complex.I * (t : ℂ) * (φ p1 : ℂ))‖ ≤
             ((b - a) * B_rel) / |t| ^ 2) ∧
    -- Clause 3: Finite-sum `C²` non-stationary oscillatory domination -> `C / (1 + t²)` bound
    (∀ {PhysSpace : Type} [NormedAddCommGroup PhysSpace]
       (v : ℝ → PhysSpace) (M0 : ℝ), 0 ≤ M0 →
       (∀ t : ℝ, |t| ≤ 1 → ‖v t‖ ≤ M0) →
       ∀ (K : ℕ) (a b : Fin K → ℝ), (∀ j : Fin K, a j ≤ b j) →
       ∀ (φ φ' φ'' φ''' : Fin K → ℝ → ℝ) (c_φ M2 M3 : Fin K → ℝ),
       (∀ j : Fin K, 0 < c_φ j ∧ 0 ≤ M2 j ∧ 0 ≤ M3 j) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ j) (φ' j k) k) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ' j) (φ'' j k) k) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ'' j) (φ''' j k) k) →
       (∀ j : Fin K, ContinuousOn (φ j) (Set.Icc (a j) (b j)) ∧
         ContinuousOn (φ' j) (Set.Icc (a j) (b j)) ∧
         ContinuousOn (φ'' j) (Set.Icc (a j) (b j)) ∧
         ContinuousOn (φ''' j) (Set.Icc (a j) (b j))) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j),
         c_φ j ≤ |φ' j k| ∧ |φ'' j k| ≤ M2 j ∧ |φ''' j k| ≤ M3 j) →
       ∀ (h0 h0' h0'' : Fin K → ℝ → ℂ) (A0 A1 A2 : Fin K → ℝ),
       (∀ j : Fin K, 0 ≤ A0 j ∧ 0 ≤ A1 j ∧ 0 ≤ A2 j) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (h0 j) (h0' j k) k) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (h0' j) (h0'' j k) k) →
       (∀ j : Fin K, ContinuousOn (h0 j) (Set.Icc (a j) (b j)) ∧
         ContinuousOn (h0' j) (Set.Icc (a j) (b j)) ∧
         ContinuousOn (h0'' j) (Set.Icc (a j) (b j))) →
       (∀ j : Fin K, h0 j (a j) = 0 ∧ h0 j (b j) = 0 ∧ h0' j (a j) = 0 ∧ h0' j (b j) = 0) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j),
         ‖h0 j k‖ ≤ A0 j ∧ ‖h0' j k‖ ≤ A1 j ∧ ‖h0'' j k‖ ≤ A2 j) →
       (∀ t : ℝ, 1 ≤ |t| →
         ‖v t‖ ≤ ∑ j : Fin K,
           ‖∫ k in a j..b j, h0 j k * Complex.exp (Complex.I * (t : ℂ) * (φ j k : ℂ))‖) →
       let M2_sum : ℝ := ∑ j : Fin K, (b j - a j) *
         (A2 j / c_φ j ^ 2 + 3 * A1 j * M2 j / c_φ j ^ 3 +
           A0 j * (M3 j / c_φ j ^ 3 + 3 * M2 j ^ 2 / c_φ j ^ 4))
       0 ≤ 2 * max M0 M2_sum ∧ ∀ t : ℝ, ‖v t‖ ≤ (2 * max M0 M2_sum) / (1 + t ^ 2)) :=
  Proofs.sec5_c2_nonstationary_ibp_chain_and_relativistic_phase_proof


/-! ### Section 5.4 (arbitrary-order polynomial-in-t non-stationary phase IBP) -/

theorem sec5_poly_in_t_arbitrary_order_nonstationary_ibp :
    -- Clause 1: arbitrary-order IBP chain from finite smoothness and interior support
    (∀ (a b : ℝ), a ≤ b → ∀ (N : ℕ) (φ : ℝ → ℝ) (h0 : ℝ → ℂ),
       (∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) φ x) →
       (∀ x ∈ Set.Icc a b, deriv φ x ≠ 0) →
       (∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N : ℕ) : WithTop ℕ∞) h0 x) →
       ∀ δ : ℝ, 0 < δ → (∀ k : ℝ, (k < a + δ ∨ b - δ < k) → h0 k = 0) →
       ∃ (h : Fin (N + 1) → ℝ → ℂ) (C_N : ℝ),
         h 0 = h0 ∧
         (∀ m : Fin N,
           h m.succ = deriv (fun y : ℝ => h m.castSucc y / (Complex.I * ((deriv φ y : ℝ) : ℂ)))) ∧
         (∀ m : Fin N, ∀ k ∈ Set.Icc a b,
           HasDerivAt (fun y : ℝ => h m.castSucc y / (Complex.I * ((deriv φ y : ℝ) : ℂ)))
             (h m.succ k) k) ∧
         (∀ m : Fin (N + 1), ContinuousOn (h m) (Set.Icc a b)) ∧
         (∀ m : Fin (N + 1), ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → h m k = 0) ∧
         C_N = (∫ k in a..b, ‖h (Fin.last N) k‖) ∧
         0 ≤ C_N ∧
         ∀ t : ℝ, t ≠ 0 →
           ‖∫ k in a..b, h0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
             C_N / |t| ^ N) ∧
    -- Clause 2: arbitrary-degree polynomial-in-`t` amplitude, `C / t²` and `C / (1 + t²)`
    (∀ (a b : ℝ), a ≤ b → ∀ (q : ℕ) (φ : ℝ → ℝ) (a_coeff : Fin (q + 1) → ℝ → ℂ),
       (∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((q + 3 : ℕ) : WithTop ℕ∞) φ x) →
       (∀ x ∈ Set.Icc a b, deriv φ x ≠ 0) →
       (∀ j : Fin (q + 1), ∀ x ∈ Set.Icc a b,
         ContDiffAt ℝ ((j.1 + 2 : ℕ) : WithTop ℕ∞) (a_coeff j) x) →
       (∀ j : Fin (q + 1), ∃ δ : ℝ, 0 < δ ∧
         ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → a_coeff j k = 0) →
       ∃ C : ℝ, 0 ≤ C ∧
         (∀ t : ℝ, 1 ≤ |t| →
           ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
             Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤ C / t ^ 2) ∧
         (∀ t : ℝ,
           ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
             Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤ C / (1 + t ^ 2))) ∧
    -- Clause 3: one constant, chosen from `(a, b, q, c_φ, P, A)` alone, for every parameter family
    (∀ (a b : ℝ), a ≤ b → ∀ (q : ℕ) (c_φ P A : ℝ), 0 < c_φ → 0 ≤ P → 0 ≤ A →
       ∃ C : ℝ, 0 ≤ C ∧
         ∀ (Λ : Type) (φ : Λ → ℝ → ℝ) (a_coeff : Λ → Fin (q + 1) → ℝ → ℂ),
         (∀ lam : Λ, ∀ x ∈ Set.Icc a b,
           ContDiffAt ℝ ((q + 3 : ℕ) : WithTop ℕ∞) (φ lam) x) →
         (∀ lam : Λ, ∀ x ∈ Set.Icc a b, c_φ ≤ |deriv (φ lam) x|) →
         (∀ lam : Λ, ∀ x ∈ Set.Icc a b, ∀ r : ℕ, 1 ≤ r → r ≤ q + 3 →
           |iteratedDeriv r (φ lam) x| ≤ P) →
         (∀ lam : Λ, ∀ j : Fin (q + 1), ∀ x ∈ Set.Icc a b,
           ContDiffAt ℝ ((j.1 + 2 : ℕ) : WithTop ℕ∞) (a_coeff lam j) x) →
         (∀ lam : Λ, ∀ j : Fin (q + 1), ∃ δ : ℝ, 0 < δ ∧
           ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → a_coeff lam j k = 0) →
         (∀ lam : Λ, ∀ j : Fin (q + 1), ∀ x ∈ Set.Icc a b, ∀ r : ℕ, r ≤ j.1 + 2 →
           ‖iteratedDeriv r (a_coeff lam j) x‖ ≤ A) →
         ∀ lam : Λ,
           (∀ t : ℝ, 1 ≤ |t| →
             ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff lam j k) *
               Complex.exp (Complex.I * (t : ℂ) * (φ lam k : ℂ))‖ ≤ C / t ^ 2) ∧
           (∀ t : ℝ,
             ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff lam j k) *
               Complex.exp (Complex.I * (t : ℂ) * (φ lam k : ℂ))‖ ≤ C / (1 + t ^ 2))) :=
  Proofs.sec5_poly_in_t_arbitrary_order_nonstationary_ibp_proof


/-! ### bulk-match bridge (Z^3 bulk match & direct Gibbs cylinder boundary average) -/

/-- Section 4 (standalone), on spin configurations of `ℤ³` with the product measurable space.
`GibbsOnCube β h hβ x r` is the Gibbs law (I1) of `μ` on one closed cube `Q_r(x)`: each boundary
assignment on the faces has positive probability, and given it, events in the open cube have the
conditional probabilities of the free cube model (coupling `β` at lattice distance one, field `h`).

1. Near events `EventB_Z3 R x` and far events `FinCylU_Z3 R d x` are measurable, and the far events
 form an algebra of sets.
2. Bulk match: if `0 ≤ d` and `d * R ≤ r`, then for any `U ⊆ Q_R(x)` inside the open cube, the event
 `σ = u` on `U` is near, the event `σ = b` on the faces is far, both and their intersection have
 positive probability, and the conditional probability is the free-cube conditional expectation.
3. The three radii used in Section 4 satisfy `0 ≤ d`, `d * R ≤ r` and `1 ≤ r`; and the mean under
 `μ` of any observable of the open cube is the average over boundary assignments of its free-cube
 conditional expectations, with no limit of periodic boxes. -/
theorem sec4_z3_bulk_match_and_gibbs_cylinder_average
    (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)) [MeasureTheory.IsProbabilityMeasure μ] :
    let cubePts : ℤ × ℤ × ℤ → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
      Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ)) ×ˢ
        Finset.Icc (x.2.1 - (r : ℤ)) (x.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (x.2.2 - (r : ℤ)) (x.2.2 + (r : ℤ))
    let cubeFaces : ℤ × ℤ × ℤ → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
      (cubePts x r).filter (fun y =>
        |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
    let cubeInt : ℤ × ℤ × ℤ → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
      (cubePts x r).filter (fun y =>
        |y.1 - x.1| < (r : ℤ) ∧ |y.2.1 - x.2.1| < (r : ℤ) ∧ |y.2.2 - x.2.2| < (r : ℤ))
    let freeCubeModel : (x : ℤ × ℤ × ℤ) → (r : ℕ) → (β h : ℝ) → 0 ≤ β →
        FiniteIsingModel ↥(cubePts x r) := fun _ _ β h hβ =>
      { J := fun u v =>
          if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1 then β else 0
        J_symm := fun u v =>
          congrArg (fun n : ℤ => if n = 1 then β else 0)
            (congrArg₂ (fun a b : ℤ => a + b)
              (congrArg₂ (fun a b : ℤ => a + b)
                (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
              (abs_sub_comm u.1.2.2 v.1.2.2))
        J_nonneg := fun _ _ => ite_nonneg hβ le_rfl
        J_diag := fun u =>
          (congrArg (fun n : ℤ => if n = 1 then β else 0)
            (congrArg₂ (fun a b : ℤ => a + b)
              (congrArg₂ (fun a b : ℤ => a + b)
                ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
              ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans (ite_eq_right zero_ne_one)
        h := fun _ => h }
    let cubeFaces_sub : (x : ℤ × ℤ × ℤ) → (r : ℕ) → Finset ↥(cubePts x r) := fun x r =>
      Finset.univ.filter (fun v => v.1 ∈ cubeFaces x r)
    let facePin : (x : ℤ × ℤ × ℤ) → (r : ℕ) → SpinConfig ↥(cubeFaces x r) →
        SpinConfig ↥(cubeFaces_sub x r) := fun _ _ b v =>
      b ⟨v.1.1, (Finset.mem_filter.mp v.2).2⟩
    let intRestrict : (x : ℤ × ℤ × ℤ) → (r : ℕ) → SpinConfig ↥(cubePts x r) →
        SpinConfig ↥(cubeInt x r) := fun _ _ τ v =>
      τ ⟨v.1, Finset.mem_of_mem_filter v.1 v.2⟩
    let EventB_Z3 : ℕ → ℤ × ℤ × ℤ → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R x =>
      {A | ∃ Af : Finset (SpinConfig ↥(cubePts x R)),
        A = {σ | (fun v : ↥(cubePts x R) => σ v.1) ∈ Af}}
    let FinCylU_Z3 : ℕ → ℝ → ℤ × ℤ × ℤ → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
      {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
        (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤
          ((y.1 - x.1 : ℤ) : ℝ) ^ 2 + ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 +
            ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
        D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
    let GibbsOnCube : (β : ℝ) → ℝ → 0 ≤ β → ℤ × ℤ × ℤ → ℕ → Prop := fun β h hβ x r =>
      ∀ (b : SpinConfig ↥(cubeFaces x r)) (E_set : Finset (SpinConfig ↥(cubeInt x r))),
        0 < (μ {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal ∧
        (μ ({σ | (fun v : ↥(cubeInt x r) => σ v.1) ∈ E_set} ∩
            {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v})).toReal /
          (μ {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal =
        (freeCubeModel x r β h hβ).condExpect (cubeFaces_sub x r) (facePin x r b)
          (fun τ => if intRestrict x r τ ∈ E_set then 1 else 0)
    -- Clause 1: measurability and the set algebra of far events
    (∀ (R : ℕ) (d : ℝ) (x : ℤ × ℤ × ℤ),
      (∀ A ∈ EventB_Z3 R x, MeasurableSet A) ∧
      IsSetAlgebra (FinCylU_Z3 R d x) ∧
      (∀ D ∈ FinCylU_Z3 R d x, MeasurableSet D)) ∧
    -- Clause 2: the bulk match, for any subset `U` of `Q_R(x)` inside the open cube
    (∀ (β h : ℝ) (hβ : 0 ≤ β) (x : ℤ × ℤ × ℤ) (r : ℕ), 1 ≤ r → GibbsOnCube β h hβ x r →
      ∀ (R : ℕ) (d : ℝ), 0 ≤ d → d * (R : ℝ) ≤ (r : ℝ) →
      ∀ (U : Finset (ℤ × ℤ × ℤ)), U ⊆ cubePts x R → ∀ (hU : U ⊆ cubeInt x r)
        (u : SpinConfig ↥U) (b : SpinConfig ↥(cubeFaces x r)),
        let A : Set ((ℤ × ℤ × ℤ) → Bool) := {σ | ∀ v : ↥U, σ v.1 = u v}
        let D : Set ((ℤ × ℤ × ℤ) → Bool) := {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}
        A ∈ EventB_Z3 R x ∧ D ∈ FinCylU_Z3 R d x ∧
        0 < (μ A).toReal ∧ 0 < (μ D).toReal ∧ 0 < (μ (A ∩ D)).toReal ∧
        (μ (A ∩ D)).toReal / (μ D).toReal =
          (freeCubeModel x r β h hβ).condExpect (cubeFaces_sub x r) (facePin x r b)
            (fun τ => if ∀ v : ↥U, τ ⟨v.1, Finset.mem_of_mem_filter v.1 (hU v.2)⟩ = u v
              then 1 else 0)) ∧
    -- Clause 3: the three Section 4 radii
    ((∀ l_w R : ℕ, 1 ≤ l_w → 1 ≤ R →
        0 ≤ (l_w : ℝ) / 8 ∧
        (l_w : ℝ) / 8 * (R : ℝ) ≤ (((l_w * R + 7) / 8 : ℕ) : ℝ) ∧
        1 ≤ (l_w * R + 7) / 8) ∧
      (∀ l R : ℕ, 2 ≤ l → 1 ≤ R →
        0 ≤ ((l - 1 : ℕ) : ℝ) ∧
        ((l - 1 : ℕ) : ℝ) * (R : ℝ) ≤ (((l - 1) * R : ℕ) : ℝ) ∧
        1 ≤ (l - 1) * R) ∧
      (∀ w R : ℕ, 40 ≤ w → 1 ≤ R →
        0 ≤ (w : ℝ) / 40 ∧
        (w : ℝ) / 40 * (R : ℝ) ≤ (((w * R + 39) / 40 : ℕ) : ℝ) ∧
        1 ≤ (w * R + 39) / 40)) ∧
    -- Clause 3, continued: the bulk mean as an average over boundary assignments
    (∀ (β h : ℝ) (hβ : 0 ≤ β) (x : ℤ × ℤ × ℤ) (r : ℕ), 1 ≤ r → GibbsOnCube β h hβ x r →
      ∀ f : SpinConfig ↥(cubeInt x r) → ℝ,
        (∑ τ_int : SpinConfig ↥(cubeInt x r),
          (μ {σ | ∀ v : ↥(cubeInt x r), σ v.1 = τ_int v}).toReal * f τ_int) =
        ∑ b : SpinConfig ↥(cubeFaces x r),
          (μ {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal *
            (freeCubeModel x r β h hβ).condExpect (cubeFaces_sub x r) (facePin x r b)
              (fun τ => f (intRestrict x r τ))) :=
  Proofs.sec4_z3_bulk_match_and_gibbs_cylinder_average_proof μ


/-! ### concentric-cube bridge (concentric-cube arbitrary-patch transfer & Huang I3 pinned ratios) -/

end IsingStableParticles
