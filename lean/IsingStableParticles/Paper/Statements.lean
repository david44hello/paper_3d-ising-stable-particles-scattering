-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Paper.StatementsPart1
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

/-- Concentric-cube theorem (standalone): General arbitrary-subset (`D ⊆ Int_c`, 3D, possibly clipped
or empty) conditional-expectation transfer between `torusBoxModel W1 W2 W3 R` (unpinned AND
arbitrary pinned-prefix `pinnedPrefixModel Mbox C τ`) and the concrete non-periodic free `ℤ³` cube
`M_free` of radius `rad` (`1 ≤ rad`, `2 * rad < W_i * R`), for any center `c`. -/
theorem torus_box_free_cube_arbitrary_patch_condExpect_transfer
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
    (hh_free : ∀ u, M_free.h u = h)
    (D : Finset (TorusBox W1 W2 W3 R))
    (hD : D ⊆ Finset.univ.filter (fun x =>
      min (x.1 - c.1).val (c.1 - x.1).val < rad ∧
      min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val < rad ∧
      min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val < rad)) :
    let Mbox := torusBoxModel W1 W2 W3 R hW1 hW2 hW3 hR β h hβ
    let Vfree := Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    let emb : Vfree → TorusBox W1 W2 W3 R := fun u =>
      (c.1 + (u.1.1 : ZMod (W1 * R)) - (rad : ZMod (W1 * R)),
       c.2.1 + (u.2.1.1 : ZMod (W2 * R)) - (rad : ZMod (W2 * R)),
       c.2.2 + (u.2.2.1 : ZMod (W3 * R)) - (rad : ZMod (W3 * R)))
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
    let D_free : Finset Vfree := Finset.univ.filter (fun u => emb u ∈ D)
    D_free ⊆ FreeInt ∧
    Disjoint D_free FreeBd ∧
    (D.Nonempty ↔ D_free.Nonempty) ∧
    (∀ s : ℕ,
      (∀ x ∈ D,
        min (x.1 - c.1).val (c.1 - x.1).val ≤ s ∧
        min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val ≤ s ∧
        min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val ≤ s) ↔
      (∀ u ∈ D_free,
        distNat u.1.1 rad ≤ s ∧ distNat u.2.1.1 rad ≤ s ∧ distNat u.2.2.1 rad ≤ s)) ∧
    ∃ eBd : Bd_c ≃ FreeBd,
      (∀ u : FreeBd, (eBd.symm u).1 = emb u.1) ∧
      (∀ (u : Bool) (b_cfg : SpinConfig Bd_c),
        Mbox.condExpect Bd_c b_cfg
          (fun σ => if ∀ v : D, σ v.1 = u then (1 : ℝ) else 0) =
        M_free.condExpect FreeBd (fun w => b_cfg (eBd.symm w))
          (fun σ => if ∀ v : D_free, σ v.1 = u then (1 : ℝ) else 0)) ∧
      (∀ (C : Finset (TorusBox W1 W2 W3 R)) (τ : SpinConfig C) (τD : SpinConfig D)
          (b_cfg : SpinConfig Bd_c),
        let C_free : Finset Vfree := Finset.univ.filter (fun u => emb u ∈ C)
        let τ_free : SpinConfig C_free := fun u => τ ⟨emb u.1, (Finset.mem_filter.mp u.2).2⟩
        let τD_free : SpinConfig D_free := fun u => τD ⟨emb u.1, (Finset.mem_filter.mp u.2).2⟩
        (Disjoint C D → Disjoint C_free D_free) ∧
        (pinnedPrefixModel Mbox C τ).condExpect Bd_c b_cfg
          (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) =
        (pinnedPrefixModel M_free C_free τ_free).condExpect FreeBd (fun w => b_cfg (eBd.symm w))
          (fun σ => if ∀ v : D_free, σ v.1 = τD_free v then (1 : ℝ) else 0)) :=
  Proofs.torus_box_free_cube_arbitrary_patch_condExpect_transfer_proof W1 W2 W3 R hW1 hW2 hW3 hR β h hβ rad hrad hfit1 hfit2 hfit3 c M_free hJ_free hh_free D hD

/-- Concentric-cube theorem (standalone): Exact identity linking `pinnedPrefixModel M C ηC` to
`M.condExpect (C ∪ S)` and `M.condExpect C` for any disjoint `D, C`, arbitrary `S` (including pins
lying on `S ∩ C`), and any indicator on `D`. -/
theorem pinnedPrefixModel_condExpect_and_marginal_eq_condExpect
    {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (D C S : Finset V) (hDC : Disjoint D C)
    (ηC : SpinConfig C) (τD : SpinConfig D) (b : SpinConfig S) :
    let M_pin := pinnedPrefixModel M C ηC
    let indD : SpinConfig V → ℝ := fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0
    let η : SpinConfig ↥(C ∪ S) := fun v =>
      if hv : v.1 ∈ C then ηC ⟨v.1, hv⟩
      else b ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
    0 < M.condExpect C ηC indD ∧
    M_pin.condExpect S b indD = M.condExpect (C ∪ S) η indD ∧
    (∑ σ ∈ pinConfigs D τD, M_pin.prob σ) = M.condExpect C ηC indD :=
  Proofs.pinnedPrefixModel_condExpect_and_marginal_eq_condExpect_proof M D C S hDC ηC τD b

/-- Concentric-cube theorem (standalone): Transfers the `Q_{4R}(0)` Huang Cor. 14.10 `(I3)`
premise (comparing `M4.condExpect C ηC indD` against `M4.condExpect (C ∪ S) η indD`) directly to
the concrete `Fin (2 * (4 * R) + 1)³` free cube, automatically proving `c_lo ≤ c_hi`,
`1 ≤ c_hi / c_lo`, BOTH the `pinnedPrefixModel` joint-marginal ratio bound (feeding Section 4 (torus spectrum))
AND the uniform boundary-independent `m_s` lower/upper `condExpect` bound (feeding Section 4.2). -/
theorem huang_I3_cubePts_to_free_cube_pinned_ratio
    {reg : Regime} {seq : RegimeSequence reg}
    (c_lo c_hi : ℝ) (k_H : ℕ) (hc_lo : 0 < c_lo) (_hc_hi : 0 < c_hi)
    (hI3_huang :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
          Finset.Icc (x.2.2 - r) (x.2.2 + r)
      let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        (cubePts x r).filter (fun y =>
          |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
      let freeCubeModel : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ),
          FiniteIsingModel ↥(cubePts x r) := fun k _ _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
      ∀ k : ℕ, k_H ≤ k →
        let M4 := freeCubeModel k (0, 0, 0) (4 * seq.R k)
        let S : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k)) :=
          (Finset.univ : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))).filter
            (fun u => u.1 ∈ cubeFaces (0, 0, 0) (4 * seq.R k))
        ∀ (D C : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))),
          D.Nonempty → (∀ u ∈ D, u.1 ∈ cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
          ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
            let indD : SpinConfig ↥(cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
              fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
            let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
            c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧
            M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD) :
    c_lo ≤ c_hi ∧ 1 ≤ c_hi / c_lo ∧
    ∀ (k : ℕ), k_H ≤ k →
      let R := seq.R k
      let r_s : ℕ := 4 * R
      let Vs := Fin (2 * r_s + 1) × Fin (2 * r_s + 1) × Fin (2 * r_s + 1)
      let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
      let FreeBd_s : Finset Vs := Finset.univ.filter (fun u =>
        u.1.1 = 0 ∨ u.1.1 = 2 * r_s ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * r_s ∨
        u.2.2.1 = 0 ∨ u.2.2.1 = 2 * r_s)
      ∀ (M_free_s : FiniteIsingModel Vs),
        (∀ u v : Vs, M_free_s.J u v =
          if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
          then seq.β k else 0) →
        (∀ u : Vs, M_free_s.h u = seq.h k) →
        ∀ (D C_free : Finset Vs),
          D.Nonempty →
          (∀ v ∈ D, distNat v.1.1 r_s ≤ R ∧ distNat v.2.1.1 r_s ≤ R ∧ distNat v.2.2.1 r_s ≤ R) →
          Disjoint C_free D →
          ∀ (τ_free : SpinConfig C_free) (τD : SpinConfig D),
            let M_s_pin := pinnedPrefixModel M_free_s C_free τ_free
            (∀ b_ref : SpinConfig FreeBd_s,
              c_lo * (∑ σ ∈ pinConfigs D τD, M_s_pin.prob σ) *
                  (∑ σ ∈ pinConfigs FreeBd_s b_ref, M_s_pin.prob σ) ≤
                M_s_pin.jointMarginalProb D FreeBd_s τD b_ref ∧
              M_s_pin.jointMarginalProb D FreeBd_s τD b_ref ≤
                c_hi * (∑ σ ∈ pinConfigs D τD, M_s_pin.prob σ) *
                  (∑ σ ∈ pinConfigs FreeBd_s b_ref, M_s_pin.prob σ)) ∧
            (∃ m_s : ℝ, 0 < m_s ∧
              ∀ b_ref : SpinConfig FreeBd_s,
                m_s ≤ M_s_pin.condExpect FreeBd_s b_ref
                  (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) ∧
                M_s_pin.condExpect FreeBd_s b_ref
                  (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) ≤
                  (c_hi / c_lo) * m_s) :=
  Proofs.huang_I3_cubePts_to_free_cube_pinned_ratio_proof (reg := reg) (seq := seq) c_lo c_hi k_H hc_lo _hc_hi hI3_huang

/-- Concentric-cube theorem (standalone): Concentric-cube pinned small-cube ratio bounds for `A_pat0`
and `S_s0` (`rad_s = 4 * R`, covering 3D possibly clipped cells) directly from the
`Q_{4R}(0)` Huang Cor. 14.10 `(I3)` premise. -/
theorem sec4_concentric_cubes_pinned_small_cube_ratio_from_huang
    {reg : Regime} {seq : RegimeSequence reg}
    (c_lo c_hi : ℝ) (k_H : ℕ) (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hI3_huang :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
          Finset.Icc (x.2.2 - r) (x.2.2 + r)
      let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        (cubePts x r).filter (fun y =>
          |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
      let freeCubeModel : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ),
          FiniteIsingModel ↥(cubePts x r) := fun k _ _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
      ∀ k : ℕ, k_H ≤ k →
        let M4 := freeCubeModel k (0, 0, 0) (4 * seq.R k)
        let S : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k)) :=
          (Finset.univ : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))).filter
            (fun u => u.1 ∈ cubeFaces (0, 0, 0) (4 * seq.R k))
        ∀ (D C : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))),
          D.Nonempty → (∀ u ∈ D, u.1 ∈ cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
          ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
            let indD : SpinConfig ↥(cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
              fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
            let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
            c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧
            M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD) :
    1 ≤ c_hi / c_lo ∧
    ∀ (k w : ℕ), k_H ≤ k → ∀ (hw : 100 ≤ w),
      let R := seq.R k
      let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
      letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
      let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
        (seq.β k) (seq.h k) (seq.β_pos k).le
      let r_A : ℕ := (7 * w * R) / 20
      let r_B : ℕ := (9 * w * R) / 20
      let rad_s : ℕ := 4 * R
      let s_A : ℕ := (2 * r_A) / R + 1
      let p : ℕ := s_A * s_A * s_A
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
      let S_s0 : Fin p → Finset (TorusBox w w w R) := fun a =>
        let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
        let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
        let c1 : ℕ := r_B - r_A + p1.1.1 * R
        let c2 : ℕ := r_B - r_A + p1.2.1 * R
        let c3 : ℕ := r_B - r_A + p12.2.1 * R
        (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
          max (distNat u.1.1 c1) (max (distNat u.2.1.1 c2) (distNat u.2.2.1 c3)) = rad_s)).image emb0
      ∀ (hA0_u : Finset.univ.biUnion A_pat0 = A0) (i0 : SpinConfig A0) (a : Fin p),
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
              (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ≤
              (c_hi / c_lo) * m_s :=
  Proofs.sec4_concentric_cubes_pinned_small_cube_ratio_from_huang_proof (reg := reg) (seq := seq) c_lo c_hi k_H hc_lo hc_hi hI3_huang

/-- Concentric-cube theorem (conditional Section 4.2 concentric-cube discharge): Discharges BOTH halves of
`h_local_concentric_dlr` (byte-for-byte identical to the input of `Wave8Lemma42ConcentricCubes`
and `Wave9SingleCutCylinderBoundary`) — unpinned `(L_pat0 b, S_L0 b)` at `rad_L = (w * R + 39) / 40`
(handling clipped and empty face patches) AND pinned `(A_pat0 a, S_s0 a)` at `rad_s = 4 * R` —
directly from the free-cube bulk match on arbitrary `U ⊆ V_L` inside `Q_R(0)` and the
`Q_{4R}(0)` Huang Cor. 14.10 `(I3)` premise. -/
theorem sec4_concentric_cubes_local_dlr_from_free_cube_and_huang
    {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq)
    (c_lo c_hi : ℝ) (k_H : ℕ) (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (k_loc w_loc : ℕ) (hk_H : k_H ≤ k_loc)
    -- (i) Free-cube bulk match at radius `rad_L = (w * R + 39) / 40`, `d = w / 40`, for arbitrary
    -- (possibly clipped or empty) `U ⊆ V_L` with `distNat v.i rad_L < R` (hence `U ⊆ Q_R(0) ∩ FreeInt`).
    (h_large_free_cube_match :
      ∀ (k w : ℕ), k_loc ≤ k → max w_loc 100 ≤ w →
        let R := seq.R k
        let rad_L : ℕ := (w * R + 39) / 40
        let d : ℝ := (w : ℝ) / 40
        let VL := Fin (2 * rad_L + 1) × Fin (2 * rad_L + 1) × Fin (2 * rad_L + 1)
        let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
        let FreeBd_L : Finset VL := Finset.univ.filter (fun u =>
          u.1.1 = 0 ∨ u.1.1 = 2 * rad_L ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad_L ∨
          u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad_L)
        ∀ (M_free_L : FiniteIsingModel VL),
          (∀ u v : VL, M_free_L.J u v =
            if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
            then seq.β k else 0) →
          (∀ u : VL, M_free_L.h u = seq.h k) →
          ∀ (U : Finset VL),
            (∀ v ∈ U, distNat v.1.1 rad_L < R ∧ distNat v.2.1.1 rad_L < R ∧
              distNat v.2.2.1 rad_L < R) →
            ∃ (g_L : E.Geom k d) (A_L : Bool → Set (E.Ω k))
              (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
              (D_L : BIdx → Set (E.Ω k)),
              (∀ u : Bool, A_L u ∈ E.EventB k d g_L ∧ 0 < (E.prob k (A_L u)).toReal) ∧
              (∀ idx : BIdx,
                @MeasurableSet (E.Ω k)
                  (MeasurableSpace.generateFrom (E.FinCylU k d g_L)) (D_L idx) ∧
                0 < (E.prob k (D_L idx)).toReal) ∧
              (∀ (u : Bool) (b_ref : SpinConfig FreeBd_L),
                ∃ idx : BIdx,
                  M_free_L.condExpect FreeBd_L b_ref
                    (fun σ => if ∀ v : U, σ v.1 = u then (1 : ℝ) else 0) =
                  (E.prob k (A_L u ∩ D_L idx)).toReal / (E.prob k (D_L idx)).toReal))
    -- (ii) `Q_{4R}(0)` Huang Cor. 14.10 `(I3)` premise.
    (hI3_huang :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
          Finset.Icc (x.2.2 - r) (x.2.2 + r)
      let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        (cubePts x r).filter (fun y =>
          |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
      let freeCubeModel : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ),
          FiniteIsingModel ↥(cubePts x r) := fun k _ _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
      ∀ k : ℕ, k_H ≤ k →
        let M4 := freeCubeModel k (0, 0, 0) (4 * seq.R k)
        let S : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k)) :=
          (Finset.univ : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))).filter
            (fun u => u.1 ∈ cubeFaces (0, 0, 0) (4 * seq.R k))
        ∀ (D C : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))),
          D.Nonempty → (∀ u ∈ D, u.1 ∈ cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
          ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
            let indD : SpinConfig ↥(cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
              fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
            let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
            c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧
            M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD) :
    1 ≤ c_hi / c_lo ∧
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
              (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ≤
              (c_hi / c_lo) * m_s) :=
  Proofs.sec4_concentric_cubes_local_dlr_from_free_cube_and_huang_proof E c_lo c_hi k_H hc_lo hc_hi k_loc w_loc hk_H h_large_free_cube_match hI3_huang

/-- Free-cube connector (`Fin (2*r+1)³` ↔ `cubePts x r` unpinned `condExpect` transfer):
Transfers unpinned `M_free.condExpect FreeBd b_ref (ind_U = u)` on `Fin (2 * r + 1)³` directly
to the `cubePts x r` free-cube model used by bulk-match bridge and Section 4 closure (for any center `x ∈ ℤ³`, any
radius `r`, and any subset `U ⊆ FreeInt`, including clipped or empty patches). -/
theorem free_cube_fin_to_cubePts_condExpect_transfer
    (r : ℕ) (β h : ℝ) (hβ : 0 ≤ β) (x : ℤ × ℤ × ℤ)
    (M_free : FiniteIsingModel (Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1)))
    (hJ_free : ∀ u v : Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1),
      M_free.J u v =
        if (if v.1.1 ≤ u.1.1 then u.1.1 - v.1.1 else v.1.1 - u.1.1) +
           (if v.2.1.1 ≤ u.2.1.1 then u.2.1.1 - v.2.1.1 else v.2.1.1 - u.2.1.1) +
           (if v.2.2.1 ≤ u.2.2.1 then u.2.2.1 - v.2.2.1 else v.2.2.1 - u.2.2.1) = 1
        then β else 0)
    (hh_free : ∀ u, M_free.h u = h)
    (U : Finset (Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1)))
    (hU_int : U ⊆ Finset.univ.filter (fun u =>
      0 < u.1.1 ∧ u.1.1 < 2 * r ∧ 0 < u.2.1.1 ∧ u.2.1.1 < 2 * r ∧
      0 < u.2.2.1 ∧ u.2.2.1 < 2 * r)) :
    let Vfree := Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1)
    let distNat : ℕ → ℕ → ℕ := fun a b => if b ≤ a then a - b else b - a
    let FreeBd : Finset Vfree := Finset.univ.filter (fun u =>
      u.1.1 = 0 ∨ u.1.1 = 2 * r ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * r ∨
      u.2.2.1 = 0 ∨ u.2.2.1 = 2 * r)
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c rad =>
      Finset.Icc (c.1 - rad) (c.1 + rad) ×ˢ Finset.Icc (c.2.1 - rad) (c.2.1 + rad) ×ˢ
        Finset.Icc (c.2.2 - rad) (c.2.2 + rad)
    let cubeFaces : Finset (ℤ × ℤ × ℤ) := (cubePts x r).filter (fun y =>
      |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
    let cubeInt : Finset (ℤ × ℤ × ℤ) := (cubePts x r).filter (fun y =>
      |y.1 - x.1| < (r : ℤ) ∧ |y.2.1 - x.2.1| < (r : ℤ) ∧ |y.2.2 - x.2.2| < (r : ℤ))
    let M_Z3 : FiniteIsingModel ↥(cubePts x r) :=
      { J := fun u v =>
          if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1 then β else 0
        h := fun _ => h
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
              ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
            (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
    let embZ3 : Vfree → ℤ × ℤ × ℤ := fun u =>
      (x.1 + (u.1.1 : ℤ) - (r : ℤ), x.2.1 + (u.2.1.1 : ℤ) - (r : ℤ), x.2.2 + (u.2.2.1 : ℤ) - (r : ℤ))
    let U_Z3 : Finset (ℤ × ℤ × ℤ) := U.image embZ3
    ∃ (hUZ3 : U_Z3 ⊆ cubeInt),
      (∀ s : ℕ,
        (∀ v ∈ U, distNat v.1.1 r ≤ s ∧ distNat v.2.1.1 r ≤ s ∧ distNat v.2.2.1 r ≤ s) →
        U_Z3 ⊆ cubePts x s) ∧
      ∀ (b_ref : SpinConfig FreeBd),
        ∃ b_Z3 : SpinConfig ↥cubeFaces,
          ∀ (u : Bool),
            M_free.condExpect FreeBd b_ref
              (fun σ => if ∀ v : U, σ v.1 = u then (1 : ℝ) else 0) =
            M_Z3.condExpect
              ((Finset.univ : Finset ↥(cubePts x r)).filter (fun w => w.1 ∈ cubeFaces))
              (fun w => b_Z3 ⟨w.1.1, (Finset.mem_filter.mp w.2).2⟩)
              (fun τ => if ∀ v : ↥U_Z3, τ ⟨v.1, Finset.mem_of_mem_filter v.1 (hUZ3 v.2)⟩ = u
                then (1 : ℝ) else 0) :=
  Proofs.free_cube_fin_to_cubePts_condExpect_transfer_proof r β h hβ x M_free hJ_free hh_free U hU_int


/-! ### Section 4 closure (Section 4 COMPLETE CLOSURE from (I1)-(I4) ONLY) -/

/-- **Section 4 closure — Section 4 complete closure (`Theorem 4.1`, `Lemma 4.2`, `Lemma 4.3`, `Lemma 4.4`)** from ONLY `(I1)` Gibbs law on `ℤ³`, `(I2)` finite-volume Ising marginals, `(I3)` distant-boundary Huang Cor. 14.10 on `Q_{4R}(0)`, and `(I4)` printed Theorem 3.1 (`b = 1`) for every `0 < ν < m` (without an abstract `ExteriorComparisonSystem`, abstract matches, abstract torus spectra or a limit of periodic boxes). Note on Lemma 4.2 placement: every bulk center `x ∈ ℤ³` is covered; in the cylinder and periodic cube the box sits at one canonical centered placement (other placements follow by torus translation). -/
theorem sec4_groups3_and_4_closed_from_gibbs_huang_and_thm31
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (hm : 0 < m)
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [∀ k : ℕ, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    -- (I1) Gibbs law on ℤ³ at `(seq.β k, seq.h k)` on every cube `Q_r(x)` (`r ≥ 1`)
    (hI1_gibbs :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
          Finset.Icc (x.2.2 - r) (x.2.2 + r)
      let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        (cubePts x r).filter (fun y =>
          |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
      let cubeInt : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        (cubePts x r).filter (fun y =>
          |y.1 - x.1| < (r : ℤ) ∧ |y.2.1 - x.2.1| < (r : ℤ) ∧ |y.2.2 - x.2.2| < (r : ℤ))
      let freeCubeModel : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ),
          FiniteIsingModel ↥(cubePts x r) := fun k x r =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
      ∀ (k : ℕ) (x : ℤ × ℤ × ℤ) (r : ℕ), 1 ≤ r →
        ∀ (b : SpinConfig ↥(cubeFaces x r)) (E_set : Finset (SpinConfig ↥(cubeInt x r))),
          0 < (μ k {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal ∧
          (μ k ({σ | (fun v : ↥(cubeInt x r) => σ v.1) ∈ E_set} ∩
                {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v})).toReal /
            (μ k {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal =
          (freeCubeModel k x r).condExpect
            ((Finset.univ : Finset ↥(cubePts x r)).filter (fun u => u.1 ∈ cubeFaces x r))
            (fun u => b ⟨u.1, (Finset.mem_filter.mp u.2).2⟩)
            (fun τ => if (fun v : ↥(cubeInt x r) =>
              τ ⟨v.1, (Finset.mem_filter.mp v.2).1⟩) ∈ E_set then (1 : ℝ) else 0))
    -- (I2) Positive finite marginals of `μ k` as entrywise limits of finite ferromagnetic Ising models
    (hI2_fin_marginals :
      ∀ (k : ℕ) (B_fin U_fin : Finset (ℤ × ℤ × ℤ)), Disjoint B_fin U_fin →
        (∀ (i : SpinConfig ↥B_fin) (j : SpinConfig ↥U_fin),
          0 < (μ k {σ | (∀ v : ↥B_fin, σ v.1 = i v) ∧ (∀ v : ↥U_fin, σ v.1 = j v)}).toReal) ∧
        ∃ (Ext : ℕ → Type) (_ : ∀ n, Fintype (Ext n)) (_ : ∀ n, DecidableEq (Ext n))
          (M_n : ∀ n, FiniteIsingModel (↥B_fin ⊕ ↥U_fin ⊕ Ext n)),
          ∀ (i : SpinConfig ↥B_fin) (j : SpinConfig ↥U_fin),
            Filter.Tendsto (fun n =>
              let B_s : Finset (↥B_fin ⊕ ↥U_fin ⊕ Ext n) :=
                Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
              let U_s : Finset (↥B_fin ⊕ ↥U_fin ⊕ Ext n) :=
                Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                  Sum.inr_injective.comp Sum.inl_injective⟩
              let i_s : SpinConfig B_s := fun v => Sum.elim i (fun _ => false) v.1
              let j_s : SpinConfig U_s := fun v =>
                Sum.elim (fun _ => false) (Sum.elim j (fun _ => false)) v.1
              (M_n n).jointMarginalProb B_s U_s i_s j_s)
              Filter.atTop
              (nhds ((μ k {σ | (∀ v : ↥B_fin, σ v.1 = i v) ∧
                (∀ v : ↥U_fin, σ v.1 = j v)}).toReal)))
    -- (I3) Huang Corollary 14.10 on the free cube of radius `4 R` (`S := faces` of `Q_{4R}(0)`):
    -- for every nonempty `D ⊆ Q_R(0)`, every `C` disjoint from `D`, every `i` on `D`, and every `η` on `C ∪ S`:
    -- `c_lo * P(D = i | C = η|_C) ≤ P(D = i | C ∪ S = η) ≤ c_hi * P(D = i | C = η|_C)`
    (hI3_huang :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
          Finset.Icc (x.2.2 - r) (x.2.2 + r)
      let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        (cubePts x r).filter (fun y =>
          |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
      let freeCubeModel : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ),
          FiniteIsingModel ↥(cubePts x r) := fun k x r =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
      ∃ (c_lo c_hi : ℝ) (k_H : ℕ), 0 < c_lo ∧ 0 < c_hi ∧
        ∀ k : ℕ, k_H ≤ k →
          let M4 := freeCubeModel k (0, 0, 0) (4 * seq.R k)
          let S : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k)) :=
            (Finset.univ : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))).filter
              (fun u => u.1 ∈ cubeFaces (0, 0, 0) (4 * seq.R k))
          ∀ (D C : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))),
            D.Nonempty → (∀ u ∈ D, u.1 ∈ cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
            ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
              let indD : SpinConfig ↥(cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
                fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
              let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
              c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧
              M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD)
    -- (I4) Printed Theorem 3.1 (`b = 1`) for `μ k` at every `0 < ν < m`
    (hI4_thm31 :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
          Finset.Icc (x.2.2 - r) (x.2.2 + r)
      let EventB_Z3 : ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R x =>
        {A | ∃ Af : Finset (SpinConfig ↥(cubePts x R)),
          A = {σ | (fun v : ↥(cubePts x R) => σ v.1) ∈ Af}}
      let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
        {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
          (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
            ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
          D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
      ∀ ν : ℝ, 0 < ν → ν < m →
        ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
          ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
            ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
              A ∈ EventB_Z3 (seq.R k) x → D ∈ FinCylU_Z3 (seq.R k) d x →
              0 < (μ k A).toReal → 0 < (μ k D).toReal →
              0 < (μ k (A ∩ D)).toReal ∧
              |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
                C * Real.exp (-ν * d)) :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
      Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
        Finset.Icc (x.2.2 - r) (x.2.2 + r)
    ∃ (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        letI := prod_neZero_of_pos seq k w1 hw1
        letI := prod_neZero_of_pos seq k w2 hw2
        TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
          (torusConfig_card_pos seq k w1 w2 hw1 hw2))
      (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
      (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        letI := prod_neZero_of_pos seq k w1 hw1
        letI := prod_neZero_of_pos seq k w2 hw2
        SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ),
      -- Concrete Perron–Frobenius spectrum for every torus `(k, w1, w2)`
      (∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        letI := prod_neZero_of_pos seq k w1 hw1
        letI := prod_neZero_of_pos seq k w2 hw2
        IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
          (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2)) ∧
      -- Lemma 4.3 (`lem:cyltrace`): rectangular torus trace bound
      (∃ K : ℕ, ∃ c : ℝ, ∃ w0 k0 : ℕ, 1 ≤ K ∧ 0 < c ∧
        ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2), w0 ≤ w → k0 ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          ∀ t : ℝ, (lw : ℝ) ≤ t →
            0 ≤ (spec k w1 w2 hw1 hw2).traceAt t - 1 ∧
            (spec k w1 w2 hw1 hw2).traceAt t - 1 ≤ Real.exp (-c * t)) ∧
      -- Lemma 4.4 (`lem:cylgap`): sharp square-cylinder spectral gap
      (∀ γ : ℝ, 0 < γ → γ < m →
        ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
          (spec k w w hw hw).HasGapAtLeast γ) ∧
      -- Theorem 4.1 (`thm:count`): dyadic square-torus state count
      (∀ y : ℝ, 0 < y → y < 2 * m →
        ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
          ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
            ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
              C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
      -- Lemma 4.2 (`lem:compare`): stationary cylinder & periodic cube vs bulk `μ k` for every box `Q_{r_A}(x)`
      (∃ C c : ℝ, ∃ k0 w0 : ℕ, 0 < C ∧ 0 < c ∧
        ∀ (k w : ℕ), k0 ≤ k → ∀ (hw : max w0 100 ≤ w),
          let R := seq.R k
          let hw1 : 1 ≤ w :=
            Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w0 100) hw))
          letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
          let N : ℕ := w * R
          let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          let P := markovKernelOfPerron (torusTransferMatrix w w R (seq.β k) (seq.h k))
            (perron k w w hw1 hw1) (perronVec k w w hw1 hw1)
          let π := stationaryLawOfPerron (perronVec k w w hw1 hw1)
          let r_A : ℕ := (7 * w * R) / 20
          let r_B : ℕ := (9 * w * R) / 20
          let k_off : ℕ := N - 2 * r_B - 2
          ∀ (x : ℤ × ℤ × ℤ) (f : SpinConfig ↥(cubePts x r_A) → ℝ) (B_f : ℝ),
            (∀ τ, |f τ| ≤ B_f) →
            let emb_A : ↥(cubePts x r_A) → TorusBox w w w R := fun u =>
              (((u.1.1 - x.1 : ℤ) : ZMod N),
               ((u.1.2.1 - x.2.1 : ℤ) : ZMod N),
               ((u.1.2.2 - x.2.2 : ℤ) : ZMod N))
            let emb_A_cyl : ↥(cubePts x r_A) → Fin N × TorusRow w w R := fun u =>
              (Fin.ofNat N (k_off + Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ))),
               (((u.1.1 - x.1 : ℤ) : ZMod N), ((u.1.2.1 - x.2.1 : ℤ) : ZMod N)))
            let E_cyl : ℝ :=
              ∑ s : Fin N → SpinConfig (TorusRow w w R),
                (π (s (Fin.ofNat N 0)) *
                  ∏ j : Fin (N - 1), P (s (Fin.ofNat N j.1)) (s (Fin.ofNat N (j.1 + 1)))) *
                f (fun u => s (emb_A_cyl u).1 (emb_A_cyl u).2)
            let E_cube : ℝ := M0.expect (fun σ => f (fun u => σ (emb_A u)))
            let E_bulk : ℝ :=
              ∑ τ : SpinConfig ↥(cubePts x r_A),
                (μ k {σ | ∀ u : ↥(cubePts x r_A), σ u.1 = τ u}).toReal * f τ
            |E_cyl - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f ∧
            |E_cube - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f) :=
  Proofs.sec4_groups3_and_4_closed_from_gibbs_huang_and_thm31_proof m hm μ hI1_gibbs hI2_fin_marginals hI3_huang hI4_thm31


/-! ### Section 3 (cube-boundary enlargement partition & limsup U/V recurrence) -/

/-- **Section 3.2, `(3.3)` geometry and `(3.5)` (`P450–510`, standalone).**
1. *Cube-boundary partition.* The boundary layer `Bd` of the cube of radius `3 L a` about `z ∈ ℤ³`
 splits into `p₂ ≤ 6 (6 L + 1)²` disjoint patches, each nonempty one inside the cube of radius `a`
 about one of its sites `w j`. The layer is disjoint from the cube of radius `L a` and separates
 the open cube from the complement of the closed cube for nearest-neighbor bonds.
2. *Recurrence passage.* Finite-scale recurrences for `U_R`, `V_R` on `|z| ≥ R_k`, the smooth-tail
 bound `(3.4)` for `J_R`, and boundedness on `|z| ≥ R_k / 2` give the recurrences for the
 `limsup sup` envelopes `U_lim`, `V_lim`, the decay `max (V_lim s) (4 K U_lim s) ≤ C_P e^{-m s}`
 with `C_P` independent of `s`, and the uniform finite-`k` bound `(3.5)` for each fixed `s ≥ 1`. -/
theorem sec3_cube_enlargement_partition_and_limsup_uv_recurrence :
    -- Clause 1: concrete `ℤ³` separating cube-boundary partition for the enlargement `(3.3)`
    (∀ (L a : ℕ) (z : ℤ × ℤ × ℤ), 1 ≤ L → 1 ≤ a →
      let cubePts : (ℤ × ℤ × ℤ) → ℤ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - r) (c.1 + r) ×ˢ Finset.Icc (c.2.1 - r) (c.2.1 + r) ×ˢ
          Finset.Icc (c.2.2 - r) (c.2.2 + r)
      let Bd : Finset (ℤ × ℤ × ℤ) :=
        (cubePts z (3 * (L : ℤ) * (a : ℤ))).filter (fun y =>
          |y.1 - z.1| = 3 * (L : ℤ) * (a : ℤ) ∨ |y.2.1 - z.2.1| = 3 * (L : ℤ) * (a : ℤ) ∨
            |y.2.2 - z.2.2| = 3 * (L : ℤ) * (a : ℤ))
      let Inner : Finset (ℤ × ℤ × ℤ) := cubePts z ((L : ℤ) * (a : ℤ))
      let ClosedOuter : Finset (ℤ × ℤ × ℤ) := cubePts z (3 * (L : ℤ) * (a : ℤ))
      ∃ (p₂ : ℕ) (V_pat : Fin p₂ → Finset (ℤ × ℤ × ℤ)) (w : Fin p₂ → ℤ × ℤ × ℤ),
        p₂ ≤ 6 * (6 * L + 1) ^ 2 ∧
        (∀ i j, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
        Finset.univ.biUnion V_pat = Bd ∧
        (∀ j, (V_pat j).Nonempty → w j ∈ Bd ∧ V_pat j ⊆ cubePts (w j) (a : ℤ)) ∧
        (∀ j, |(w j).1 - z.1| ≤ 3 * (L : ℤ) * (a : ℤ) ∧
          |(w j).2.1 - z.2.1| ≤ 3 * (L : ℤ) * (a : ℤ) ∧
          |(w j).2.2 - z.2.2| ≤ 3 * (L : ℤ) * (a : ℤ)) ∧
        Disjoint Inner Bd ∧
        (∀ x ∈ ClosedOuter, x ∉ Bd → ∀ y : ℤ × ℤ × ℤ, y ∉ ClosedOuter →
          |x.1 - y.1| + |x.2.1 - y.2.1| + |x.2.2 - y.2.2| ≠ 1)) ∧
    -- Clause 2: finite-scale `U_R`, `V_R` recurrences to the `limsup sup` envelopes and `(3.5)`
    (∀ (m q K_loc U_init V_init C_J M_bdd : ℝ) (R : ℕ → ℕ)
      (U_R V_R J_R : ℕ → (ℤ × ℤ × ℤ) → ℝ),
      0 < m → 0 < q → q < 1 / 2 → Real.exp (m * q) < 2 → 0 < K_loc →
      0 ≤ U_init → 0 ≤ V_init → 0 ≤ C_J →
      (∀ k, 1 ≤ R k) →
      (∀ k z, 0 ≤ U_R k z) → (∀ k z, 0 ≤ V_R k z) → (∀ k z, 0 ≤ J_R k z) →
      -- Uniform base bounds on `R_k / 2 ≤ |z| < R_k`
      (∀ (k : ℕ) (z : ℤ × ℤ × ℤ),
        (1 / 2 : ℝ) * (R k : ℝ) ≤
          Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) < (R k : ℝ) →
        U_R k z ≤ U_init ∧ V_R k z ≤ V_init) →
      -- Uniform boundedness for `|z| ≥ R_k / 2` (`P467`)
      (∀ (k : ℕ) (z : ℤ × ℤ × ℤ),
        (1 / 2 : ℝ) * (R k : ℝ) ≤
          Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        U_R k z ≤ M_bdd ∧ V_R k z ≤ M_bdd) →
      -- Finite-scale recurrences on `|z| ≥ R_k`
      (∃ k_rec : ℕ, ∀ k ≥ k_rec, ∀ z : ℤ × ℤ × ℤ,
        (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        U_R k z ≤ (1 / 4 : ℝ) * sSup (U_R k '' {w : ℤ × ℤ × ℤ |
            Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
              ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R k : ℝ)}) + K_loc * J_R k z ∧
        V_R k z ≤ (1 / 4 : ℝ) * sSup (V_R k '' {w : ℤ × ℤ × ℤ |
            Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
              ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R k : ℝ)}) + K_loc * U_R k z) →
      -- Smooth-tail bound `(3.4)`
      (∀ s : ℝ, 1 ≤ s → ∀ ε > 0, ∃ k0 : ℕ, ∀ k ≥ k0, ∀ z : ℤ × ℤ × ℤ,
        s * (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        J_R k z ≤ C_J * Real.exp (-m * s) + ε) →
      let U_lim : ℝ → ℝ := fun s => sInf {B : ℝ | ∃ k0 : ℕ, ∀ k ≥ k0, ∀ z : ℤ × ℤ × ℤ,
        s * (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        U_R k z ≤ B}
      let V_lim : ℝ → ℝ := fun s => sInf {B : ℝ | ∃ k0 : ℕ, ∀ k ≥ k0, ∀ z : ℤ × ℤ × ℤ,
        s * (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        V_R k z ≤ B}
      ∃ C_P : ℝ, 0 < C_P ∧
        (∀ s, 1 ≤ s →
          U_lim s ≤ (1 / 4 : ℝ) * U_lim (s - q) + K_loc * (C_J * Real.exp (-m * s))) ∧
        (∀ s, 1 ≤ s → V_lim s ≤ (1 / 4 : ℝ) * V_lim (s - q) + K_loc * U_lim s) ∧
        (∀ s, 1 / 2 ≤ s →
          max (V_lim s) (4 * K_loc * U_lim s) ≤ C_P * Real.exp (-m * s)) ∧
        -- Sharp `(3.5)`: uniform in `z` for every `k ≥ k_s`
        (∀ s : ℝ, 1 ≤ s → ∃ k_s : ℕ, ∀ k ≥ k_s, ∀ z : ℤ × ℤ × ℤ,
          s * (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
          V_R k z ≤ (C_P + 1) * Real.exp (-m * s) ∧
          4 * K_loc * U_R k z ≤ (C_P + 1) * Real.exp (-m * s))) :=
  Proofs.sec3_cube_enlargement_partition_and_limsup_uv_recurrence_proof


/-! ### Section 3 (smooth-bump tail (3.4), paper shells P517-523, linked (3.5)) -/

/-- Section 3.2 `(3.4)`, `(3.5)` and Section 3.3 geometry (standalone).

1. **Smooth-bump tail `(3.4)` (`P481–494`).** Let `J_R k` be majorized by `C_1` times a bump
 covariance that converges along convergent displacements, let the limit decay like
 `C_bump * exp (-m (|x| - 2 r_0))` for `|x| ≥ 1`, and let `J_R k` satisfy the lattice bound
 `(2.2)` for `|z| ≥ R k`. Then for every `s ≥ 1` and `ε > 0`, for all large `k` and all `z` with
 `|z| ≥ s R k`, `J_R k z ≤ (C_1 * C_bump * exp (2 m r_0) + 1) * exp (-m s) + ε`.
 Premises (b) and (c) are assumptions here. In the paper they come from Theorem 2.1 (the bulk
 limit and its reflection semigroup), so this step still depends on Section 2.
2. **The paper's two shells on `ℤ³` (`P517–538`).** Let `E_ball` be the sites with
 `|x - z₀| < s R + 1`, `Shell₁` those with `s R ≤ |x - z₀| < s R + 1`, and `Shell₂` those with
 `(1 + ρ) s R ≤ |x - z₀| < (1 + ρ) s R + 1`. Assume `√3 a ≤ ρ s R`. Then: (i) every nearest
 neighbor of a site inside a shell stays in the ball bounded by that shell; (ii) the cube of
 radius `a` about `z₀` lies strictly inside `Shell₁`; (iii) `E_ball` misses `Shell₂`, and their
 distance is at least `ρ s R - 1`; (iv) grid cubes of side `a` split the shells into at most
 `(2 (s R + 1) / a + 1) ^ 3`, respectively `(2 (r_out + 1) / a + 1) ^ 3`, disjoint patches, each
 in the cube of radius `a` about one of its sites. Centers on `Shell₁` are at distance at least
 `s R` from `z₀`. Centers on `Shell₂` are at distance less than `(1 + 2 ρ) s R`, so passing from
 `z₀` to such a center lowers a distance by at most `(1 + 2 ρ) s R`.
3. **Linked pin bound `(3.5)` (`P471–511`).** The finite-scale recurrences for the nonnegative
 families `U_R`, `V_R`, their uniform bound `M_bdd` on `|z| ≥ R k / 2`, and premises (a)–(d) of
 clause 1 give one constant `C_P`, independent of `s`, such that for each `s ≥ 1`, all large `k`
 and all `z` with `|z| ≥ s R k`, both `V_R k z` and `4 K_loc U_R k z` are at most
 `(C_P + 1) * exp (-m s)`. As in clause 1, premises (b) and (c) come from Theorem 2.1. -/
theorem sec3_smooth_bump_tail_and_euclidean_two_shell_partition :
    -- Clause 1: smooth-bump tail `(3.4)`
    (∀ (m c_lat C_1 C_bump C_lat r_0 : ℝ),
      0 < m → 0 < c_lat → 0 ≤ C_1 → 0 ≤ C_bump → 0 ≤ C_lat →
      ∀ (R : ℕ → ℕ), (∀ k, 1 ≤ R k) →
      ∀ (J_R : ℕ → (ℤ × ℤ × ℤ) → ℝ) (cov_bump : ℕ → (ℝ × ℝ × ℝ) → ℝ)
        (C_lim : (ℝ × ℝ × ℝ) → ℝ),
      -- (a) FKG / bump majorization
      (∀ k z, J_R k z ≤ C_1 * cov_bump k
        ((z.1 : ℝ) / (R k : ℝ), (z.2.1 : ℝ) / (R k : ℝ), (z.2.2 : ℝ) / (R k : ℝ))) →
      -- (b) bulk limit along convergent displacements (from Theorem 2.1, Section 2)
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (x : ℕ → ℝ × ℝ × ℝ) (x₀ : ℝ × ℝ × ℝ),
        Filter.Tendsto x Filter.atTop (nhds x₀) →
          Filter.Tendsto (fun n => cov_bump (φ n) (x n)) Filter.atTop (nhds (C_lim x₀))) →
      -- (c) reflection-semigroup decay of the rotated limiting bump covariance
      -- (from Theorem 2.1, Section 2)
      (∀ x : ℝ × ℝ × ℝ, 1 ≤ Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) →
        C_lim x ≤ C_bump *
          Real.exp (-m * (Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) - 2 * r_0))) →
      -- (d) lattice exponential tail `(2.2)`
      (∀ k z, (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        J_R k z ≤ C_lat * Real.exp (-c_lat *
          (Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) / (R k : ℝ)))) →
      ∀ s : ℝ, 1 ≤ s → ∀ ε : ℝ, 0 < ε →
        ∃ k0 : ℕ, ∀ k ≥ k0, ∀ z : ℤ × ℤ × ℤ,
          s * (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
            J_R k z ≤ (C_1 * C_bump * Real.exp (2 * m * r_0) + 1) * Real.exp (-m * s) + ε) ∧
    -- Clause 2: the paper's Euclidean shells of thickness one on `ℤ³`
    (∀ (R a s : ℕ) (ρ : ℝ) (z₀ : ℤ × ℤ × ℤ),
      3 ≤ R → 1 ≤ a → 1 ≤ s → 0 < ρ → ρ < 1 / 4 →
      Real.sqrt 3 * (a : ℝ) ≤ ρ * (s : ℝ) * (R : ℝ) →
      let sqDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        ((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v => Real.sqrt (sqDist u v)
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let r_out : ℕ := Nat.floor ((1 + ρ) * (s : ℝ) * (R : ℝ))
      -- `|x - z₀| < s R + 1`
      let E_ball : Finset (ℤ × ℤ × ℤ) :=
        (cubePts z₀ (s * R + 1)).filter (fun x => eucDist x z₀ < (s : ℝ) * (R : ℝ) + 1)
      -- `s R ≤ |x - z₀| < s R + 1`
      let Shell₁ : Finset (ℤ × ℤ × ℤ) :=
        E_ball.filter (fun x => (s : ℝ) * (R : ℝ) ≤ eucDist x z₀)
      -- `|x - z₀| < (1 + ρ) s R + 1`
      let OuterBall : Finset (ℤ × ℤ × ℤ) :=
        (cubePts z₀ (r_out + 1)).filter
          (fun x => eucDist x z₀ < (1 + ρ) * (s : ℝ) * (R : ℝ) + 1)
      -- `(1 + ρ) s R ≤ |x - z₀| < (1 + ρ) s R + 1`
      let Shell₂ : Finset (ℤ × ℤ × ℤ) :=
        OuterBall.filter (fun x => (1 + ρ) * (s : ℝ) * (R : ℝ) ≤ eucDist x z₀)
      -- (i) nearest-neighbor separation
      ((∀ x ∈ E_ball \ Shell₁, ∀ y : ℤ × ℤ × ℤ,
          |x.1 - y.1| + |x.2.1 - y.2.1| + |x.2.2 - y.2.2| = 1 → y ∈ E_ball) ∧
        (∀ x ∈ OuterBall \ Shell₂, ∀ y : ℤ × ℤ × ℤ,
          |x.1 - y.1| + |x.2.1 - y.2.1| + |x.2.2 - y.2.2| = 1 → y ∈ OuterBall)) ∧
      -- (ii) the center cube lies strictly inside the first shell
      cubePts z₀ a ⊆ E_ball \ Shell₁ ∧
      -- (iii) quantitative separation of `E_ball` from the second shell
      (E_ball ⊆ OuterBall ∧ Disjoint E_ball Shell₂ ∧
        ∀ x ∈ E_ball, ∀ y ∈ Shell₂, ρ * (s : ℝ) * (R : ℝ) - 1 ≤ eucDist x y) ∧
      -- (iv) grid-cube partitions of both shells and distance bounds for the centers
      ∃ (p₁ p₂ : ℕ) (U_pat : Fin p₁ → Finset (ℤ × ℤ × ℤ))
        (V_pat : Fin p₂ → Finset (ℤ × ℤ × ℤ))
        (w₁ : Fin p₁ → ℤ × ℤ × ℤ) (w₂ : Fin p₂ → ℤ × ℤ × ℤ),
        (∀ i j : Fin p₁, i ≠ j → Disjoint (U_pat i) (U_pat j)) ∧
        (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
        Finset.univ.biUnion U_pat = Shell₁ ∧
        Finset.univ.biUnion V_pat = Shell₂ ∧
        p₁ ≤ (2 * (s * R + 1) / a + 1) ^ 3 ∧
        p₂ ≤ (2 * (r_out + 1) / a + 1) ^ 3 ∧
        (∀ i, (U_pat i).Nonempty →
          w₁ i ∈ Shell₁ ∧ U_pat i ⊆ cubePts (w₁ i) a ∧
            (s : ℝ) * (R : ℝ) ≤ eucDist (w₁ i) z₀) ∧
        (∀ j, (V_pat j).Nonempty →
          w₂ j ∈ Shell₂ ∧ V_pat j ⊆ cubePts (w₂ j) a ∧
            eucDist (w₂ j) z₀ < (1 + 2 * ρ) * (s : ℝ) * (R : ℝ)) ∧
        (∀ y : ℤ × ℤ × ℤ, ∀ j, (V_pat j).Nonempty →
          eucDist y z₀ - (1 + 2 * ρ) * (s : ℝ) * (R : ℝ) ≤ eucDist y (w₂ j))) ∧
    -- Clause 3: clause 1 linked with the `U_R`, `V_R` recurrences gives `(3.5)`
    (∀ (m q K_loc M_bdd c_lat C_1 C_bump C_lat r_0 : ℝ) (R : ℕ → ℕ)
      (U_R V_R J_R : ℕ → (ℤ × ℤ × ℤ) → ℝ) (cov_bump : ℕ → (ℝ × ℝ × ℝ) → ℝ)
      (C_lim : (ℝ × ℝ × ℝ) → ℝ),
      0 < m → 0 < q → q < 1 / 2 → Real.exp (m * q) < 2 → 0 < K_loc →
      0 < c_lat → 0 ≤ C_1 → 0 ≤ C_bump → 0 ≤ C_lat →
      (∀ k, 1 ≤ R k) → (∀ k z, 0 ≤ U_R k z) → (∀ k z, 0 ≤ V_R k z) →
      -- Uniform boundedness for `|z| ≥ R_k / 2` (`P467`)
      (∀ (k : ℕ) (z : ℤ × ℤ × ℤ),
        (1 / 2 : ℝ) * (R k : ℝ) ≤
          Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        U_R k z ≤ M_bdd ∧ V_R k z ≤ M_bdd) →
      -- Finite-scale recurrences on `|z| ≥ R_k` (`P471–476`)
      (∃ k_rec : ℕ, ∀ k ≥ k_rec, ∀ z : ℤ × ℤ × ℤ,
        (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        U_R k z ≤ (1 / 4 : ℝ) * sSup (U_R k '' {w : ℤ × ℤ × ℤ |
            Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
              ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R k : ℝ)}) + K_loc * J_R k z ∧
        V_R k z ≤ (1 / 4 : ℝ) * sSup (V_R k '' {w : ℤ × ℤ × ℤ |
            Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
              ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R k : ℝ)}) + K_loc * U_R k z) →
      -- (a) FKG / bump majorization
      (∀ k z, J_R k z ≤ C_1 * cov_bump k
        ((z.1 : ℝ) / (R k : ℝ), (z.2.1 : ℝ) / (R k : ℝ), (z.2.2 : ℝ) / (R k : ℝ))) →
      -- (b) bulk limit along convergent displacements (from Theorem 2.1, Section 2)
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (x : ℕ → ℝ × ℝ × ℝ) (x₀ : ℝ × ℝ × ℝ),
        Filter.Tendsto x Filter.atTop (nhds x₀) →
          Filter.Tendsto (fun n => cov_bump (φ n) (x n)) Filter.atTop (nhds (C_lim x₀))) →
      -- (c) reflection-semigroup decay of the rotated limiting bump covariance
      -- (from Theorem 2.1, Section 2)
      (∀ x : ℝ × ℝ × ℝ, 1 ≤ Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) →
        C_lim x ≤ C_bump *
          Real.exp (-m * (Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) - 2 * r_0))) →
      -- (d) lattice exponential tail `(2.2)`
      (∀ k z, (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        J_R k z ≤ C_lat * Real.exp (-c_lat *
          (Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) / (R k : ℝ)))) →
      -- Sharp `(3.5)`, uniform in `z` for every `k ≥ k_s`
      ∃ C_P : ℝ, 0 < C_P ∧
        ∀ s : ℝ, 1 ≤ s → ∃ k_s : ℕ, ∀ k ≥ k_s, ∀ z : ℤ × ℤ × ℤ,
          s * (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
          V_R k z ≤ (C_P + 1) * Real.exp (-m * s) ∧
          4 * K_loc * U_R k z ≤ (C_P + 1) * Real.exp (-m * s)) :=
  Proofs.sec3_smooth_bump_tail_and_euclidean_two_shell_partition_proof


/-! ### Section 3 (uniform interior-field interpolation, sharper form of #69) -/

theorem sec3_local_test_interior_field_interpolation
    {V : Type*} [Fintype V] [DecidableEq V] :
    let condCov : FiniteIsingModel V → (B : Finset V) → SpinConfig B →
        (SpinConfig V → ℝ) → (SpinConfig V → ℝ) → ℝ :=
      fun M B τ f g =>
        M.condExpect B τ (fun σ => (f σ - M.condExpect B τ f) * (g σ - M.condExpect B τ g))
    -- Clause 1: exact derivatives under the field interpolation
    (∀ (M₀ : FiniteIsingModel V) (c : V → ℝ) (f Z : SpinConfig V → ℝ),
       let M : ℝ → FiniteIsingModel V := fun t => tiltedFiniteIsing M₀ c t
       let Y : SpinConfig V → ℝ := fun σ => ∑ i : V, c i * spinVal (σ i)
       (∀ t : ℝ, HasDerivAt (fun s : ℝ => (M s).expect f) ((M t).cov f Y) t) ∧
       (∀ (B : Finset V) (τ : SpinConfig B),
          let Y_rest : SpinConfig V → ℝ :=
            fun σ => ∑ i ∈ Finset.univ \ B, c i * spinVal (σ i)
          ∀ t : ℝ, HasDerivAt (fun s : ℝ => (M s).condExpect B τ f)
            (condCov (M t) B τ f Y_rest) t) ∧
       (∀ t : ℝ, HasDerivAt (fun s : ℝ => (M s).cov f Z)
          ((M t).expect (fun σ =>
            (f σ - (M t).expect f) * (Z σ - (M t).expect Z) * (Y σ - (M t).expect Y))) t)) ∧
    -- Clause 2: Cauchy–Schwarz bounds on the derivatives
    (∀ (M₀ : FiniteIsingModel V) (c : V → ℝ) (f Z : SpinConfig V → ℝ) (D_LB : ℝ), 0 ≤ D_LB →
       (∀ σ₁ σ₂ : SpinConfig V, |f σ₁ - f σ₂| ≤ D_LB) →
       let M : ℝ → FiniteIsingModel V := fun t => tiltedFiniteIsing M₀ c t
       let Y : SpinConfig V → ℝ := fun σ => ∑ i : V, c i * spinVal (σ i)
       ∀ t ∈ Set.Icc (0 : ℝ) 1,
         (∀ (B : Finset V) (τ : SpinConfig B) (V_Y : ℝ), 0 ≤ V_Y →
            let Y_rest : SpinConfig V → ℝ :=
              fun σ => ∑ i ∈ Finset.univ \ B, c i * spinVal (σ i)
            condCov (M t) B τ Y_rest Y_rest ≤ V_Y →
            |condCov (M t) B τ f Y_rest| ≤ D_LB * Real.sqrt V_Y) ∧
         (∀ V_Y V_Z : ℝ, 0 ≤ V_Y → 0 ≤ V_Z →
            (M t).cov Y Y ≤ V_Y → (M t).cov Z Z ≤ V_Z →
            |(M t).expect (fun σ =>
              (f σ - (M t).expect f) * (Z σ - (M t).expect Z) * (Y σ - (M t).expect Y))| ≤
              D_LB * Real.sqrt V_Z * Real.sqrt V_Y)) ∧
    -- Clause 3: transfer of the local test `(3.2)` to the restored interior field, same `K`
    (∀ (M₀ : FiniteIsingModel V) (B LB : Finset V) (f Z_B : SpinConfig V → ℝ)
       (h_int D_LB η K C_Y C_Z s_La : ℝ),
       0 ≤ K → 0 ≤ C_Y → 0 ≤ C_Z → 0 ≤ s_La →
       (∀ σ₁ σ₂ : SpinConfig V, |f σ₁ - f σ₂| ≤ D_LB) →
       let M : ℝ → FiniteIsingModel V :=
         fun t => tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) t
       let Y_raw : SpinConfig V → ℝ := fun σ => ∑ i ∈ LB, spinVal (σ i)
       M₀.pinOsc f B ≤ (η / 2) * D_LB + K * M₀.cov f Z_B →
       (∀ t ∈ Set.Icc (0 : ℝ) 1,
         (∀ e : Bool, condCov (M t) B (fun _ => e) Y_raw Y_raw ≤ C_Y * s_La ^ 2) ∧
         (M t).cov Y_raw Y_raw ≤ C_Y * s_La ^ 2 ∧
         (M t).cov Z_B Z_B ≤ C_Z) →
       (2 + K * Real.sqrt C_Z) * Real.sqrt C_Y * |h_int| * s_La ≤ η / 2 →
       ((∀ i ∈ LB, M₀.h i = 0) →
          ∀ i : V, (M 1).h i = if i ∈ LB then h_int else M₀.h i) ∧
       (M 1).pinOsc f B ≤ η * D_LB + K * (M 1).cov f Z_B) :=
  Proofs.sec3_local_test_interior_field_interpolation_proof


/-! ### Section 3 (limiting shell slack a_lim * c2 < alpha & mu_k U/V recurrence) -/

/-- **Section 3, limiting shell slack and the `U`, `V` recurrences for the infinite-volume law
(standalone).**
1. *Limiting shell sums.* If `ν (1 + 2 ρ) < m`, then `C_1 C_2 C_P s⁶ e^{-m s} < e^{-ν (1 + 2 ρ) s}`
 for all large `s`. Whenever the left side is below `α`, shells with at most `C_1 s³` inner patches,
 limiting patch oscillations in `[0, C_P e^{-m s}]` and outer cap `c2 ≤ C_2 s³` satisfy
 `0 ≤ a_lim z` and `a_lim z * c2 < α` at every center `z`.
2. *Finite volume to infinite volume.* The finite-volume `U`, `V` recurrences pass to entrywise
 limits, with the maximum over the patches and with the supremum over the ball of radius `q R`
 about `z`. If the marginals of `M n` on a finite support `S` converge to a table `μ`, then `cov`
 of `S`-local observables converges to the covariance of the table, and `pinOsc` converges to the
 pin oscillation of the table for every pin set to which `μ` gives positive plus and minus mass. -/
theorem sec3_limiting_shell_slack_and_mu_uv_recurrence :
    -- Clause 1: limiting shell sums give the strict slack `a_lim z * c2 < α`
    (∀ (m ν C_1 C_2 C_P ρ : ℝ), 0 < m → 0 < ν → ν < m → 0 < C_1 → 0 < C_2 → 0 < C_P →
      0 < ρ → ρ < 1 / 4 → ν * (1 + 2 * ρ) < m →
      -- (a) Exponential domination of `s ^ 6`
      (∃ s0 : ℕ, 1 ≤ s0 ∧ ∀ s : ℕ, s0 ≤ s →
        (C_1 * C_2 * C_P) * (s : ℝ) ^ 6 * Real.exp (-m * (s : ℝ)) <
          Real.exp (-ν * (1 + 2 * ρ) * (s : ℝ))) ∧
      -- (b) Strict slack at every center of a finite patch tree
      (∀ (s : ℕ) (α : ℝ), 1 ≤ s → 0 < α →
        (C_1 * C_2 * C_P) * (s : ℝ) ^ 6 * Real.exp (-m * (s : ℝ)) < α →
        ∀ {ι : Type} [Fintype ι] (p₁ : ι → ℕ) (c2 : ℝ) (v_lim : (z : ι) → Fin (p₁ z) → ℝ),
          (∀ z : ι, (p₁ z : ℝ) ≤ C_1 * (s : ℝ) ^ 3) →
          0 ≤ c2 → c2 ≤ C_2 * (s : ℝ) ^ 3 →
          (∀ (z : ι) (i : Fin (p₁ z)),
            0 ≤ v_lim z i ∧ v_lim z i ≤ C_P * Real.exp (-m * (s : ℝ))) →
          let a_lim : ι → ℝ := fun z => ∑ i : Fin (p₁ z), v_lim z i
          ∀ z : ι, 0 ≤ a_lim z ∧ a_lim z * c2 < α)) ∧
    -- Clause 2: finite-volume recurrences and local observables pass to the infinite-volume law
    ((∀ (p₂ : ℕ) (K_loc : ℝ) (u_seq j_seq v_seq : ℕ → ℝ) (u_pat_seq v_pat_seq : ℕ → Fin p₂ → ℝ)
        (u_lim j_lim v_lim : ℝ) (u_pat_lim v_pat_lim : Fin p₂ → ℝ),
        0 ≤ K_loc →
        Filter.Tendsto u_seq Filter.atTop (nhds u_lim) →
        Filter.Tendsto j_seq Filter.atTop (nhds j_lim) →
        Filter.Tendsto v_seq Filter.atTop (nhds v_lim) →
        (∀ r : Fin p₂, Filter.Tendsto (fun n => u_pat_seq n r) Filter.atTop
          (nhds (u_pat_lim r))) →
        (∀ r : Fin p₂, Filter.Tendsto (fun n => v_pat_seq n r) Filter.atTop
          (nhds (v_pat_lim r))) →
        (∀ n : ℕ,
          u_seq n ≤ (1 / 4 : ℝ) * (if h : (Finset.univ : Finset (Fin p₂)).Nonempty then
            Finset.univ.sup' h (u_pat_seq n) else 0) + K_loc * j_seq n ∧
          v_seq n ≤ (1 / 4 : ℝ) * (if h : (Finset.univ : Finset (Fin p₂)).Nonempty then
            Finset.univ.sup' h (v_pat_seq n) else 0) + K_loc * u_seq n) →
        -- The limits satisfy the same recurrences with the maximum over the patches
        u_lim ≤ (1 / 4 : ℝ) * (if h : (Finset.univ : Finset (Fin p₂)).Nonempty then
          Finset.univ.sup' h u_pat_lim else 0) + K_loc * j_lim ∧
        v_lim ≤ (1 / 4 : ℝ) * (if h : (Finset.univ : Finset (Fin p₂)).Nonempty then
          Finset.univ.sup' h v_pat_lim else 0) + K_loc * u_lim ∧
        -- and with the supremum over the ball of radius `q R` about `z`
        (∀ (q : ℝ) (R : ℕ) (z : ℤ × ℤ × ℤ) (w : Fin p₂ → ℤ × ℤ × ℤ)
          (U_μ V_μ : (ℤ × ℤ × ℤ) → ℝ),
          let ball : Set (ℤ × ℤ × ℤ) :=
            {w' | Real.sqrt (((w'.1 - z.1 : ℤ) : ℝ) ^ 2 + ((w'.2.1 - z.2.1 : ℤ) : ℝ) ^ 2 +
              ((w'.2.2 - z.2.2 : ℤ) : ℝ) ^ 2) ≤ q * (R : ℝ)}
          (∀ r : Fin p₂, w r ∈ ball) →
          BddAbove (U_μ '' ball) → BddAbove (V_μ '' ball) →
          (∀ w' : ℤ × ℤ × ℤ, 0 ≤ U_μ w') → (∀ w' : ℤ × ℤ × ℤ, 0 ≤ V_μ w') →
          (∀ r : Fin p₂, u_pat_lim r ≤ U_μ (w r)) → (∀ r : Fin p₂, v_pat_lim r ≤ V_μ (w r)) →
          u_lim ≤ (1 / 4 : ℝ) * sSup (U_μ '' ball) + K_loc * j_lim ∧
          v_lim ≤ (1 / 4 : ℝ) * sSup (V_μ '' ball) + K_loc * u_lim)) ∧
      -- `cov` and `pinOsc` of local observables converge along a finite-Ising exhaustion
      (∀ (S : Type) [Fintype S] [DecidableEq S] (V : ℕ → Type) [∀ n, Fintype (V n)]
        [∀ n, DecidableEq (V n)] (M : ∀ n, FiniteIsingModel (V n)) (emb : ∀ n, S ↪ V n)
        (μ : SpinConfig S → ℝ),
        (∀ τ : SpinConfig S, Filter.Tendsto
          (fun n => ∑ σ ∈ Finset.univ.filter
            (fun σ : SpinConfig (V n) => ∀ x : S, σ (emb n x) = τ x), (M n).prob σ)
          Filter.atTop (nhds (μ τ))) →
        let localObs : (SpinConfig S → ℝ) → (n : ℕ) → SpinConfig (V n) → ℝ :=
          fun f n σ => f (fun x => σ (emb n x))
        let covμ : (SpinConfig S → ℝ) → (SpinConfig S → ℝ) → ℝ :=
          fun f g => (∑ τ, μ τ * (f τ * g τ)) - (∑ τ, μ τ * f τ) * (∑ τ, μ τ * g τ)
        let pinOscμ : (SpinConfig S → ℝ) → Finset S → ℝ :=
          fun f B =>
            (∑ τ ∈ pinConfigs B (fun _ => true), μ τ * f τ) /
                (∑ τ ∈ pinConfigs B (fun _ => true), μ τ) -
              (∑ τ ∈ pinConfigs B (fun _ => false), μ τ * f τ) /
                (∑ τ ∈ pinConfigs B (fun _ => false), μ τ)
        (∀ f g : SpinConfig S → ℝ,
          Filter.Tendsto (fun n => (M n).cov (localObs f n) (localObs g n)) Filter.atTop
            (nhds (covμ f g))) ∧
        (∀ (f : SpinConfig S → ℝ) (B : Finset S),
          (∀ b : Bool, 0 < ∑ τ ∈ pinConfigs B (fun _ => b), μ τ) →
          Filter.Tendsto (fun n => (M n).pinOsc (localObs f n) (B.map (emb n))) Filter.atTop
            (nhds (pinOscμ f B))))) :=
  Proofs.sec3_limiting_shell_slack_and_mu_uv_recurrence_proof


/-! ### Section 2 (bulk-law uniqueness P171-178 from ordered couplings, [DSS], [ADS]) -/

/-- **Section 2 (`P171–178`), bulk-law uniqueness from ordered couplings, `[DSS]`, and `[ADS]`
(standalone).**
1. *Ordered coupling control.* Any ordered coupling between `p_minus` and `p_plus` on a finite
 subset `Λ ⊆ ℤ³` controls every bounded observable and every single marginal by the sum of
 spin-expectation gaps `∑ v ∈ Λ, (E_+ σ_v - E_- σ_v)`.
2. *Sandwiching uniqueness.* For any two probability measures `μ₁, μ₂` on `ℤ³ → Bool`, if along a
 diverging sequence `r n → ∞` the marginals of both `μ₁` and `μ₂` are sandwiched in ordered
 coupling between `p_minus (r n) Λ` and `p_plus (r n) Λ`, whose spin gaps are bounded by
 `2 * m_crit_plus (r n) v` with `m_crit_plus L v → 0`, then `μ₁ = μ₂` as probability measures on
 `ℤ³ → Bool` and both `p_minus`, `p_plus` converge to the common marginals.
*Note:* Premise (a) (existence of the ordered couplings from Holley/FKG + Gibbs DLR) is
assumed here as an input, along with `[DSS, Thm 1.1]` (premise (b)) and `[ADS]` (premise (c)).
Inhomogeneous fields are covered insofar as the hypotheses do not restrict the field. -/
theorem sec2_gibbs_uniqueness_from_dss_ads_and_ordered_coupling :
    let OrderedCoupling : (Λ : Finset (ℤ × ℤ × ℤ)) →
        (SpinConfig ↥Λ → ℝ) → (SpinConfig ↥Λ → ℝ) → Prop :=
      fun Λ p q => ∃ γ : SpinConfig ↥Λ → SpinConfig ↥Λ → ℝ,
        (∀ σ τ, 0 ≤ γ σ τ) ∧ (∀ σ, ∑ τ, γ σ τ = p σ) ∧ (∀ τ, ∑ σ, γ σ τ = q τ) ∧
        (∀ σ τ, γ σ τ ≠ 0 → ∀ v : ↥Λ, σ v ≤ τ v)
    let marginal : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi →
        (Λ : Finset (ℤ × ℤ × ℤ)) → SpinConfig ↥Λ → ℝ :=
      fun μ Λ α => (μ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal
    -- Clause 1: ordered couplings control every observable by the spin gaps
    (∀ (Λ : Finset (ℤ × ℤ × ℤ)) (p_minus p_plus : SpinConfig ↥Λ → ℝ),
       (∀ σ, 0 ≤ p_minus σ) → ∑ σ, p_minus σ = 1 →
       (∀ τ, 0 ≤ p_plus τ) → ∑ τ, p_plus τ = 1 →
       OrderedCoupling Λ p_minus p_plus →
       (∀ v : ↥Λ,
          0 ≤ ∑ τ, p_plus τ * spinVal (τ v) - ∑ σ, p_minus σ * spinVal (σ v)) ∧
       (∀ (f : SpinConfig ↥Λ → ℝ) (M_f : ℝ), 0 ≤ M_f → (∀ σ, |f σ| ≤ M_f) →
          |∑ τ, p_plus τ * f τ - ∑ σ, p_minus σ * f σ| ≤
            M_f * ∑ v : ↥Λ,
              (∑ τ, p_plus τ * spinVal (τ v) - ∑ σ, p_minus σ * spinVal (σ v))) ∧
       (∀ α : SpinConfig ↥Λ,
          |p_plus α - p_minus α| ≤
            ∑ v : ↥Λ, (∑ τ, p_plus τ * spinVal (τ v) - ∑ σ, p_minus σ * spinVal (σ v)))) ∧
    -- Clause 2: sandwiching between the extreme boundary conditions gives uniqueness
    (∀ (μ₁ μ₂ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
       MeasureTheory.IsProbabilityMeasure μ₁ → MeasureTheory.IsProbabilityMeasure μ₂ →
       ∀ (r : ℕ → ℕ) (p_minus p_plus : ℕ → (Λ : Finset (ℤ × ℤ × ℤ)) → SpinConfig ↥Λ → ℝ)
         (m_crit_plus : ℕ → (ℤ × ℤ × ℤ) → ℝ),
       Filter.Tendsto r Filter.atTop Filter.atTop →
       (∀ Λ : Finset (ℤ × ℤ × ℤ), ∃ n0 : ℕ, ∀ n ≥ n0,
          ((∀ σ, 0 ≤ p_minus (r n) Λ σ) ∧ ∑ σ, p_minus (r n) Λ σ = 1) ∧
          ((∀ τ, 0 ≤ p_plus (r n) Λ τ) ∧ ∑ τ, p_plus (r n) Λ τ = 1) ∧
          -- (a) ordered couplings with the two extreme boundary conditions
          (OrderedCoupling Λ (p_minus (r n) Λ) (marginal μ₁ Λ) ∧
            OrderedCoupling Λ (marginal μ₁ Λ) (p_plus (r n) Λ)) ∧
          (OrderedCoupling Λ (p_minus (r n) Λ) (marginal μ₂ Λ) ∧
            OrderedCoupling Λ (marginal μ₂ Λ) (p_plus (r n) Λ)) ∧
          -- (b) comparison of boundary influences with the zero-field critical magnetization
          (∀ v : ↥Λ,
            0 ≤ ∑ τ, p_plus (r n) Λ τ * spinVal (τ v) -
                  ∑ σ, p_minus (r n) Λ σ * spinVal (σ v) ∧
            ∑ τ, p_plus (r n) Λ τ * spinVal (τ v) -
                  ∑ σ, p_minus (r n) Λ σ * spinVal (σ v) ≤ 2 * m_crit_plus (r n) v.1)) →
       -- (c) vanishing critical plus magnetization
       (∀ v : ℤ × ℤ × ℤ, Filter.Tendsto (fun L => m_crit_plus L v) Filter.atTop (nhds 0)) →
       (∀ (Λ : Finset (ℤ × ℤ × ℤ)) (α : SpinConfig ↥Λ),
          (μ₁ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal =
            (μ₂ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal) ∧
       (∀ (Λ : Finset (ℤ × ℤ × ℤ)) (Af : Finset (SpinConfig ↥Λ)),
          (μ₁ {σ | (fun v : ↥Λ => σ v.1) ∈ Af}).toReal =
            (μ₂ {σ | (fun v : ↥Λ => σ v.1) ∈ Af}).toReal ∧
          μ₁ {σ | (fun v : ↥Λ => σ v.1) ∈ Af} = μ₂ {σ | (fun v : ↥Λ => σ v.1) ∈ Af}) ∧
       (∀ (Λ : Finset (ℤ × ℤ × ℤ)) (α : SpinConfig ↥Λ),
          Filter.Tendsto (fun n => p_minus (r n) Λ α) Filter.atTop
            (nhds (μ₁ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal) ∧
          Filter.Tendsto (fun n => p_plus (r n) Λ α) Filter.atTop
            (nhds (μ₁ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal)) ∧
       μ₁ = μ₂) :=
  Proofs.sec2_gibbs_uniqueness_from_dss_ads_and_ordered_coupling_proof


/-! ### Section 3 (P416-428 F -> f = E[F | sigma_LB] reduction & field restoration) -/

/-- **Section 3.1 (`P416–428`), reduction from an increasing `F` to `f(σ) = E[F | σ_{LB}]` and
interior-field restoration for `F` itself (standalone).**
1. *Field invariance on `LB`.* Adding any field `c` supported on `LB` leaves
 `f(σ) = E[F | σ_{LB}]` pointwise unchanged.
2. *Monotonicity and range.* If `F` is increasing, then `f` is increasing with oscillation
 `|f σ₁ - f σ₂| ≤ M₀.pinOsc F LB`, and `pinOsc F LB` is unchanged by any field shift on `LB`.
3. *Tower identities.* Under every finite Ising model `M`, `F` and `f M` have identical
 `condExpect B τ`, `pinOsc · B`, `expect`, and `cov · Z` for any `LB`-local `Z`.
4. *Restoration of `(3.2)` for `F` itself.* Combining Clauses 1–3 with uniform interior-field
 interpolation (`Wave9Group2FieldInterpLocalTest`) restores the interior field `h_int` on `LB`
 from `(η / 2) * pinOsc F LB + K * cov F Z` to `η * pinOsc F LB + K * cov F Z` with the same
 constant `K` (assuming the `t = 0` bound from `[Therm, Lemma 2.3]`, the `t ∈ [0, 1]`
 variance caps, and a small enough interior field:
 `(2 + K √C_Z) √C_Y |h_int| s_La ≤ η / 2`). -/
theorem sec3_local_test_cond_expect_reduction_and_field_restoration
    {V : Type} [Fintype V] [DecidableEq V] (M₀ : FiniteIsingModel V) (B LB : Finset V)
    (hB : B ⊆ LB) (F Z : SpinConfig V → ℝ)
    (hZ : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ LB, σ₁ v = σ₂ v) → Z σ₁ = Z σ₂) :
    let f : FiniteIsingModel V → SpinConfig V → ℝ :=
      fun M σ => M.condExpect LB (fun v => σ v.1) F
    -- Clause 1: the field on `LB` does not change `f`
    (∀ c : V → ℝ, (∀ v, v ∉ LB → c v = 0) →
       ∀ (t : ℝ) (σ : SpinConfig V), f (tiltedFiniteIsing M₀ c t) σ = f M₀ σ) ∧
    -- Clause 2: `f` is increasing with range at most `D(F, LB)`, which the field does not change
    ((Monotone F →
        Monotone (f M₀) ∧
        ∀ σ₁ σ₂ : SpinConfig V, |f M₀ σ₁ - f M₀ σ₂| ≤ M₀.pinOsc F LB) ∧
     (∀ c : V → ℝ, (∀ v, v ∉ LB → c v = 0) →
        ∀ t : ℝ, (tiltedFiniteIsing M₀ c t).pinOsc F LB = M₀.pinOsc F LB)) ∧
    -- Clause 3: averaging over the spins in `LB`, under every model
    (∀ M : FiniteIsingModel V,
       (∀ τ : SpinConfig B, M.condExpect B τ F = M.condExpect B τ (f M)) ∧
       M.pinOsc F B = M.pinOsc (f M) B ∧
       M.expect F = M.expect (f M) ∧
       M.cov F Z = M.cov (f M) Z) ∧
    -- Clause 4: `(3.2)` for `F` itself with the interior field restored, same `K`
    (Monotone F → ∀ h_int η K C_Y C_Z s_La : ℝ,
       0 ≤ K → 0 ≤ C_Y → 0 ≤ C_Z → 0 ≤ s_La →
       let M : ℝ → FiniteIsingModel V :=
         fun t => tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) t
       let Y_raw : SpinConfig V → ℝ := fun σ => ∑ i ∈ LB, spinVal (σ i)
       let condVar : FiniteIsingModel V → SpinConfig B → (SpinConfig V → ℝ) → ℝ :=
         fun M' τ g =>
           M'.condExpect B τ (fun σ => (g σ - M'.condExpect B τ g) * (g σ - M'.condExpect B τ g))
       M₀.pinOsc F B ≤ (η / 2) * M₀.pinOsc F LB + K * M₀.cov F Z →
       (∀ t ∈ Set.Icc (0 : ℝ) 1,
         (∀ e : Bool, condVar (M t) (fun _ => e) Y_raw ≤ C_Y * s_La ^ 2) ∧
         (M t).cov Y_raw Y_raw ≤ C_Y * s_La ^ 2 ∧
         (M t).cov Z Z ≤ C_Z) →
       (2 + K * Real.sqrt C_Z) * Real.sqrt C_Y * |h_int| * s_La ≤ η / 2 →
       ((∀ i ∈ LB, M₀.h i = 0) →
          ∀ i : V, (M 1).h i = if i ∈ LB then h_int else M₀.h i) ∧
       (M 1).pinOsc F B ≤ η * (M 1).pinOsc F LB + K * (M 1).cov F Z) :=
  Proofs.sec3_local_test_cond_expect_reduction_and_field_restoration_proof M₀ B LB hB F Z hZ

theorem sec3_group2_p1_variance_caps_and_lambda_choice :
    -- Clause 1: variance caps from the pair bound, with or without pins
    ((∀ (z : ℤ × ℤ × ℤ) (a : ℕ),
        (a : ℝ) ^ 3 ≤ ((Finset.Icc (z.1 - (a : ℤ)) (z.1 + (a : ℤ)) ×ˢ
          Finset.Icc (z.2.1 - (a : ℤ)) (z.2.1 + (a : ℤ)) ×ˢ
            Finset.Icc (z.2.2 - (a : ℤ)) (z.2.2 + (a : ℤ))).card : ℝ)) ∧
     (∀ (V : Type) [Fintype V] [DecidableEq V] (M : FiniteIsingModel V),
        let condCov : (C : Finset V) → SpinConfig C →
            (SpinConfig V → ℝ) → (SpinConfig V → ℝ) → ℝ :=
          fun C τ f g =>
            M.condExpect C τ (fun σ => (f σ - M.condExpect C τ f) * (g σ - M.condExpect C τ g))
        let spin : V → SpinConfig V → ℝ := fun i σ => spinVal (σ i)
        let Y_raw : Finset V → SpinConfig V → ℝ := fun S σ => ∑ i ∈ S, spinVal (σ i)
        -- the variance of a spin sum is the double sum of the pair covariances
        (∀ S : Finset V,
           M.cov (Y_raw S) (Y_raw S) = ∑ i ∈ S, ∑ j ∈ S, M.cov (spin i) (spin j) ∧
           ∀ (C : Finset V) (τ : SpinConfig C),
             condCov C τ (Y_raw S) (Y_raw S) = ∑ i ∈ S, ∑ j ∈ S, condCov C τ (spin i) (spin j)) ∧
        -- the raw spin sum on `LB`
        (∀ (LB : Finset V) (K_pair : V → V → ℝ) (s_La : ℝ), 0 ≤ s_La →
           (∑ i ∈ LB, ∑ j ∈ LB, K_pair i j) ≤ Real.exp 6 * s_La ^ 2 →
           ((∀ i ∈ LB, ∀ j ∈ LB, M.cov (spin i) (spin j) ≤ K_pair i j) →
              M.cov (Y_raw LB) (Y_raw LB) ≤ Real.exp 6 * s_La ^ 2) ∧
           ∀ (C : Finset V) (τ : SpinConfig C),
             (∀ i ∈ LB, ∀ j ∈ LB, condCov C τ (spin i) (spin j) ≤ K_pair i j) →
             condCov C τ (Y_raw LB) (Y_raw LB) ≤ Real.exp 6 * s_La ^ 2) ∧
        -- the normalized block spin on `B`
        (∀ (B : Finset V) (K_pair : V → V → ℝ) (s_a A_a C_s : ℝ) (a : ℕ),
           0 ≤ s_a → 0 < A_a → 0 < C_s → 1 ≤ a →
           (∑ i ∈ B, ∑ j ∈ B, K_pair i j) ≤ Real.exp 6 * s_a ^ 2 →
           s_a ≤ C_s * (a : ℝ) ^ 3 * Real.sqrt A_a → (a : ℝ) ^ 3 ≤ (B.card : ℝ) →
           let Z_B : SpinConfig V → ℝ :=
             fun σ => (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A_a)
           ((∀ i ∈ B, ∀ j ∈ B, M.cov (spin i) (spin j) ≤ K_pair i j) →
              M.cov Z_B Z_B ≤ Real.exp 6 * C_s ^ 2) ∧
           ∀ (C : Finset V) (τ : SpinConfig C),
             (∀ i ∈ B, ∀ j ∈ B, condCov C τ (spin i) (spin j) ≤ K_pair i j) →
             condCov C τ Z_B Z_B ≤ Real.exp 6 * C_s ^ 2))) ∧
    -- Clause 2: cost of the interior field
    (∀ (p_plus C_s c_S C_A lam A_La A_R s_La S : ℝ) (L R a : ℕ),
       0 < p_plus → p_plus < 3 / 2 → 0 < C_s → 0 < c_S → 0 < C_A → 0 < lam →
       1 ≤ L → 1 ≤ R → 1 ≤ a → (a : ℝ) ≤ lam * (R : ℝ) →
       0 < A_La → 0 < A_R → 0 < s_La → 0 < S →
       s_La ≤ C_s * ((L * a : ℕ) : ℝ) ^ 3 * Real.sqrt A_La →
       c_S * (R : ℝ) ^ 3 * Real.sqrt A_R ≤ S →
       A_La / A_R ≤ C_A * ((R : ℝ) / ((L * a : ℕ) : ℝ)) ^ p_plus →
       s_La / S ≤ (C_s * Real.sqrt C_A / c_S) * ((L : ℝ) * lam) ^ (3 - p_plus / 2) ∧
       ∀ u h_int : ℝ, |h_int| ≤ |u| / S →
         |h_int| * s_La ≤
           (C_s * Real.sqrt C_A / c_S) * |u| * ((L : ℝ) * lam) ^ (3 - p_plus / 2)) ∧
    -- Clause 3: one choice of `lam` after all other constants are fixed
    (∀ (m η K C_Z C_field u p_plus c_δ M_win : ℝ) (L : ℕ),
       0 < m → 1 ≤ L → 0 < η → 0 ≤ K → 0 ≤ C_Z → 0 ≤ C_field →
       0 < p_plus → p_plus < 3 / 2 → 0 < c_δ → 1 ≤ M_win →
       ∃ lam : ℝ, (0 < lam ∧ lam ≤ 1 / 4) ∧
         -- (i) the window fits in the stability length
         M_win * (L : ℝ) * lam ≤ c_δ ∧
         -- (ii) the cost of restoring the field is at most `η / 2`
         (2 + K * Real.sqrt C_Z) * Real.exp 3 * C_field * |u| *
           ((L : ℝ) * lam) ^ (3 - p_plus / 2) ≤ η / 2 ∧
         -- (iii) the averaging radius `q` in `(3.5)`
         (let q : ℝ := 3 * Real.sqrt 3 * (L : ℝ) * lam
          0 < q ∧ q < 1 / 2 ∧ Real.exp (m * q) < 2) ∧
         -- (iv) separation of the enlarged cube from `B_0` when `|z| ≥ R`
         (4 * (L : ℝ) + 1) * Real.sqrt 3 * lam < 1 / 2 ∧
         -- (v) block diameter in the lattice tail
         Real.sqrt 3 * lam ≤ 1 / 8) :=
  Proofs.sec3_group2_p1_variance_caps_and_lambda_choice_proof

/-- **Section 3.2: the `U`, `V` recurrences and the uniform bound for the infinite-volume law
`μ` (standalone).**

1. *Scaling, and limits when `W_e` depends on `n`.* `D(c F, B) = c D(F, B)` for every real `c`. Let
 the marginals of `M n` on a finite support `S` converge to a table `μ` that gives positive mass
 to both constant pins of `B₀` and of `B_z`. Then `P_n(B₀ = e) → P_μ(B₀ = e)`, and the weight
 `W_n = ± 1_{B₀ = e} / P_n(B₀ = e)`, whose normalization varies with `n`, satisfies
 `D_n(W_n, B_z) → D_μ(W_μ, B_z) ≥ 0`. Also `D_n(Z_{B₀}, B_z) → D_μ(Z_{B₀}, B_z) ≥ 0` and
 `Cov_n(Z_{B₀}, Z_{B_z}) → Cov_μ(Z_{B₀}, Z_{B_z})`.

Clauses 2 and 3 concern a probability law `μ` on `{±1}^{ℤ³}` whose cylinder probabilities are
invariant under translations and under `x ↦ -x`. Here `B_w = Q_a(w)`,
`Z_w = (∑_{i ∈ B_w} σ_i) / (|B_w| √A_a)` and `W_e = ± 1_{B_0 = e} / μ(B_0 = e)`.

2. *Reflection.* `D_μ(Z_z, B_0) = D_μ(Z_0, B_z)`. If finite ferromagnetic models exhaust `μ` on some
 finite `S ⊇ B_0 ∪ B_z` and `B_0` has positive constant-pin masses, then
 `0 ≤ Cov_μ(W_e, Z_z) ≤ D_μ(Z_z, B_0) = D_μ(Z_0, B_z)`.
3. *Recurrences.* Let `a ≤ λ R` and `(4 L + 1) √3 λ < 1 / 2`, let `μ` have positive finite
 marginals, and let the free cubes `Q_n(0)` exhaust `μ`. Assume, for all large `n` depending on
 `z`:
 (i) the local test `(3.2)` at `B_z ⊆ Q_{L a}(z)` with `η = 1 / (4 C_L)`, `C_L = 6 c₁ (6 L + 1)²`,
 for `F = Z_0` and for the finite-volume weights `F = W_e`, when `|z| ≥ R`;
 (ii) the ratio bound `c₁` for `Q_{L a}(z)` given the faces of `Q_{3 L a}(z)` when `|z| ≥ R`, and
 the ratio bound `c_half` for `B_z` given `B_0` when `|z| ≥ R / 2`.
 Assume also (iii) `|E σ_i| ≤ C_m S / R³`, `Var Z_0 ≤ C_Z` and
 `C_m S / (R³ √A_a) + √C_Z ≤ C_Z1`. Then:
 * `B_0` misses `Q_{4 L a}(z)` for `|z| ≥ R`; for the pairs of sets in (ii) the diameter is at
 most the distance in the maximum norm;
 * `E|Z_0| ≤ C_Z1` by Cauchy–Schwarz, and `U`, `V`, `J` are nonnegative everywhere;
 * (a) `U ≤ 2 c_half C_Z1` and `V ≤ 2 c_half` on `|z| ≥ R / 2`;
 * (b) with `q = 3 √3 L λ`, on `|z| ≥ R`, `U z ≤ (1/4) sup_{|w - z| ≤ q R} U w + K J z` and
 `V z ≤ (1/4) sup_{|w - z| ≤ q R} V w + K U z`. -/
theorem sec3_group2_p2_mu_uv_recurrences_and_mbdd :
    -- Clause 1: scaling of `D`, and limits along an exhaustion with `W_n` depending on `n`
    ((∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) (F : SpinConfig V → ℝ)
        (B : Finset V) (c : ℝ), M.pinOsc (fun σ => c * F σ) B = c * M.pinOsc F B) ∧
      (∀ (S : Type) [Fintype S] [DecidableEq S] (V : ℕ → Type) [∀ n, Fintype (V n)]
        [∀ n, DecidableEq (V n)] (M : ∀ n, FiniteIsingModel (V n)) (emb : ∀ n, S ↪ V n)
        (μ : SpinConfig S → ℝ) (B₀ B_z : Finset S) (A_a : ℝ),
        (∀ τ : SpinConfig S, Filter.Tendsto
          (fun n => ∑ σ ∈ Finset.univ.filter
            (fun σ : SpinConfig (V n) => ∀ x : S, σ (emb n x) = τ x), (M n).prob σ)
          Filter.atTop (nhds (μ τ))) →
        (∀ e : Bool, 0 < ∑ τ ∈ pinConfigs B₀ (fun _ => e), μ τ) →
        (∀ e : Bool, 0 < ∑ τ ∈ pinConfigs B_z (fun _ => e), μ τ) →
        let localObs : (SpinConfig S → ℝ) → (n : ℕ) → SpinConfig (V n) → ℝ :=
          fun f n σ => f (fun x => σ (emb n x))
        let covμ : (SpinConfig S → ℝ) → (SpinConfig S → ℝ) → ℝ :=
          fun f g => (∑ τ, μ τ * (f τ * g τ)) - (∑ τ, μ τ * f τ) * (∑ τ, μ τ * g τ)
        let pinOscμ : (SpinConfig S → ℝ) → Finset S → ℝ := fun f B =>
          (∑ τ ∈ pinConfigs B (fun _ => true), μ τ * f τ) /
              (∑ τ ∈ pinConfigs B (fun _ => true), μ τ) -
            (∑ τ ∈ pinConfigs B (fun _ => false), μ τ * f τ) /
              (∑ τ ∈ pinConfigs B (fun _ => false), μ τ)
        let p_n : Bool → ℕ → ℝ := fun e n =>
          ∑ σ ∈ pinConfigs (B₀.map (emb n)) (fun _ => e), (M n).prob σ
        let p_μ : Bool → ℝ := fun e => ∑ τ ∈ pinConfigs B₀ (fun _ => e), μ τ
        let W_n : Bool → (n : ℕ) → SpinConfig (V n) → ℝ := fun e n σ =>
          spinVal e * (if ∀ v : B₀, σ (emb n v.1) = e then 1 else 0) / p_n e n
        let W_μ : Bool → SpinConfig S → ℝ := fun e τ =>
          spinVal e * (if ∀ v : B₀, τ v.1 = e then 1 else 0) / p_μ e
        let Z : Finset S → SpinConfig S → ℝ := fun B τ =>
          (∑ v ∈ B, spinVal (τ v)) / ((B.card : ℝ) * Real.sqrt A_a)
        (∀ e : Bool,
          Filter.Tendsto (p_n e) Filter.atTop (nhds (p_μ e)) ∧
          Filter.Tendsto (fun n => (M n).pinOsc (W_n e n) (B_z.map (emb n))) Filter.atTop
            (nhds (pinOscμ (W_μ e) B_z)) ∧
          0 ≤ pinOscμ (W_μ e) B_z) ∧
        Filter.Tendsto (fun n => (M n).pinOsc (localObs (Z B₀) n) (B_z.map (emb n))) Filter.atTop
          (nhds (pinOscμ (Z B₀) B_z)) ∧
        0 ≤ pinOscμ (Z B₀) B_z ∧
        Filter.Tendsto (fun n => (M n).cov (localObs (Z B₀) n) (localObs (Z B_z) n)) Filter.atTop
          (nhds (covμ (Z B₀) (Z B_z))))) ∧
    -- Clauses 2 and 3: a law on `{±1}^{ℤ³}` invariant under translations and `x ↦ -x`
    (∀ (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)) [MeasureTheory.IsProbabilityMeasure μ]
      (a : ℕ) (A_a : ℝ),
      (∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool) (t : ℤ × ℤ × ℤ),
        μ {σ | ∀ i ∈ U, σ (i + t) = u i} = μ {σ | ∀ i ∈ U, σ i = u i}) →
      (∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool),
        μ {σ | ∀ i ∈ U, σ (-i) = u i} = μ {σ | ∀ i ∈ U, σ i = u i}) →
      let cubePts : ℤ × ℤ × ℤ → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ)) ×ˢ
          Finset.Icc (x.2.1 - (r : ℤ)) (x.2.1 + (r : ℤ)) ×ˢ
            Finset.Icc (x.2.2 - (r : ℤ)) (x.2.2 + (r : ℤ))
      let covμ : (((ℤ × ℤ × ℤ) → Bool) → ℝ) → (((ℤ × ℤ × ℤ) → Bool) → ℝ) → ℝ :=
        fun F G => (∫ σ, F σ * G σ ∂μ) - (∫ σ, F σ ∂μ) * (∫ σ, G σ ∂μ)
      let pinOscμ : (((ℤ × ℤ × ℤ) → Bool) → ℝ) → Finset (ℤ × ℤ × ℤ) → ℝ := fun F B =>
        (∫ σ in {σ | ∀ i ∈ B, σ i = true}, F σ ∂μ) / (μ {σ | ∀ i ∈ B, σ i = true}).toReal -
          (∫ σ in {σ | ∀ i ∈ B, σ i = false}, F σ ∂μ) / (μ {σ | ∀ i ∈ B, σ i = false}).toReal
      let Z : ℤ × ℤ × ℤ → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun w σ =>
        (∑ i ∈ cubePts w a, spinVal (σ i)) / (((cubePts w a).card : ℝ) * Real.sqrt A_a)
      let W : Bool → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun e σ =>
        spinVal e * (if ∀ i ∈ cubePts (0, 0, 0) a, σ i = e then 1 else 0) /
          (μ {σ | ∀ i ∈ cubePts (0, 0, 0) a, σ i = e}).toReal
      -- Clause 2: `D_μ(Z_z, B_0) = D_μ(Z_0, B_z)`, and it bounds `Cov_μ(W_e, Z_z)`
      (∀ z : ℤ × ℤ × ℤ,
        pinOscμ (Z z) (cubePts (0, 0, 0) a) = pinOscμ (Z (0, 0, 0)) (cubePts z a) ∧
        ∀ S : Finset (ℤ × ℤ × ℤ), cubePts (0, 0, 0) a ⊆ S → cubePts z a ⊆ S →
          ∀ (V : ℕ → Type) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
            (M : ∀ n, FiniteIsingModel (V n)) (emb : ∀ n, ↥S ↪ V n),
          (∀ τ : SpinConfig ↥S, Filter.Tendsto
            (fun n => ∑ σ ∈ Finset.univ.filter
              (fun σ : SpinConfig (V n) => ∀ x : ↥S, σ (emb n x) = τ x), (M n).prob σ)
            Filter.atTop (nhds (μ {σ | ∀ x : ↥S, σ x.1 = τ x}).toReal)) →
          (∀ e : Bool, 0 < (μ {σ | ∀ i ∈ cubePts (0, 0, 0) a, σ i = e}).toReal) →
          ∀ e : Bool, 0 ≤ covμ (W e) (Z z) ∧
            covμ (W e) (Z z) ≤ pinOscμ (Z z) (cubePts (0, 0, 0) a) ∧
            covμ (W e) (Z z) ≤ pinOscμ (Z (0, 0, 0)) (cubePts z a)) ∧
      -- Clause 3: the recurrences on `|z| ≥ R` and the uniform bound on `|z| ≥ R / 2`
      (∀ (R L : ℕ) (lam β h K_loc c₁ c_half S C_m C_Z C_Z1 : ℝ) (hβ : 0 ≤ β),
        1 ≤ L → 1 ≤ a → (a : ℝ) ≤ lam * (R : ℝ) →
        (4 * (L : ℝ) + 1) * Real.sqrt 3 * lam < 1 / 2 →
        0 ≤ K_loc → 0 < c₁ → 0 ≤ c_half →
        let cubeFaces : ℤ × ℤ × ℤ → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
          (cubePts x r).filter (fun y =>
            |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
        let freeCubeModel : (x : ℤ × ℤ × ℤ) → (r : ℕ) → FiniteIsingModel ↥(cubePts x r) :=
          fun _ _ =>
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
                  ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
                (ite_eq_right zero_ne_one)
            h := fun _ => h }
        let M : (n : ℕ) → FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
          fun n => freeCubeModel (0, 0, 0) n
        -- The vertices of `Q_n(0)` that lie in `B`
        let lift : (n : ℕ) → Finset (ℤ × ℤ × ℤ) → Finset ↥(cubePts (0, 0, 0) n) :=
          fun _ B => Finset.univ.filter fun v => v.1 ∈ B
        let Z_n : (n : ℕ) → ℤ × ℤ × ℤ → SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ := fun n w σ =>
          (∑ v ∈ lift n (cubePts w a), spinVal (σ v)) /
            (((lift n (cubePts w a)).card : ℝ) * Real.sqrt A_a)
        let W_n : (n : ℕ) → Bool → SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ := fun n e σ =>
          spinVal e * (if ∀ v : ↥(lift n (cubePts (0, 0, 0) a)), σ v.1 = e then 1 else 0) /
            ∑ ρ ∈ pinConfigs (lift n (cubePts (0, 0, 0) a)) (fun _ => e), (M n).prob ρ
        let eucNorm : ℤ × ℤ × ℤ → ℝ := fun z =>
          Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2)
        -- `diam E ≤ dist (E, D)` in the maximum norm
        let DiamLeDist : Finset (ℤ × ℤ × ℤ) → Finset (ℤ × ℤ × ℤ) → Prop := fun E D =>
          ∀ x ∈ E, ∀ x' ∈ E, ∀ y ∈ D,
            max |x.1 - x'.1| (max |x.2.1 - x'.2.1| |x.2.2 - x'.2.2|) ≤
              max |x.1 - y.1| (max |x.2.1 - y.2.1| |x.2.2 - y.2.2|)
        -- `(3.2)` for `F` at `B_z ⊆ Q_{L a}(z)` with `η = 1 / (4 C_L)`, `C_L = 6 c₁ (6 L + 1)²`
        let LocalTest : (n : ℕ) → ℤ × ℤ × ℤ → (SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ) → Prop :=
          fun n z F => (M n).pinOsc F (lift n (cubePts z a)) ≤
            1 / (4 * (c₁ * 6 * (6 * (L : ℝ) + 1) ^ 2)) *
              (M n).pinOsc F (lift n (cubePts z (L * a))) + K_loc * (M n).cov F (Z_n n z)
        -- `P(E = e | σ_D) ≤ c P(E = e)` in `Q_n(0)` for both constant pins of `E`
        let RatioBound : ℕ → Finset (ℤ × ℤ × ℤ) → Finset (ℤ × ℤ × ℤ) → ℝ → Prop :=
          fun n E D c => ∀ (e : Bool) (τ : SpinConfig ↥(lift n D)),
            (M n).condExpect (lift n D) τ (fun σ => if ∀ v : ↥(lift n E), σ v.1 = e then
              (∑ ρ ∈ pinConfigs (lift n E) (fun _ => e), (M n).prob ρ)⁻¹ else 0) ≤ c
        -- positive finite marginals, and exhaustion by the free cubes `Q_n(0)`
        (∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool),
          0 < (μ {σ | ∀ i ∈ U, σ i = u i}).toReal) →
        (∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool), Filter.Tendsto
          (fun n => ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
            ∀ v, v.1 ∈ U → σ v = u v.1), (M n).prob σ)
          Filter.atTop (nhds (μ {σ | ∀ i ∈ U, σ i = u i}).toReal)) →
        -- (i) the local test with the interior field restored
        (∀ z, (R : ℝ) ≤ eucNorm z → ∀ᶠ n in Filter.atTop,
          LocalTest n z (Z_n n (0, 0, 0)) ∧ ∀ e : Bool, LocalTest n z (W_n n e)) →
        -- (ii) the two ratio bounds
        (∀ z, (R : ℝ) ≤ eucNorm z → ∀ᶠ n in Filter.atTop,
          RatioBound n (cubePts z (L * a)) (cubeFaces z (3 * L * a)) c₁) →
        (∀ z, (1 / 2 : ℝ) * (R : ℝ) ≤ eucNorm z → ∀ᶠ n in Filter.atTop,
          RatioBound n (cubePts z a) (cubePts (0, 0, 0) a) c_half) →
        -- (iii) one-point bound and variance of `Z_0`
        (∀ i, |∫ σ, spinVal (σ i) ∂μ| ≤ C_m * S / (R : ℝ) ^ 3) →
        covμ (Z (0, 0, 0)) (Z (0, 0, 0)) ≤ C_Z →
        C_m * S / ((R : ℝ) ^ 3 * Real.sqrt A_a) + Real.sqrt C_Z ≤ C_Z1 →
        let q : ℝ := 3 * Real.sqrt 3 * (L : ℝ) * lam
        let U : ℤ × ℤ × ℤ → ℝ := fun z => pinOscμ (Z (0, 0, 0)) (cubePts z a)
        let V : ℤ × ℤ × ℤ → ℝ := fun z =>
          max (pinOscμ (W true) (cubePts z a)) (pinOscμ (W false) (cubePts z a))
        let J : ℤ × ℤ × ℤ → ℝ := fun z => covμ (Z (0, 0, 0)) (Z z)
        -- Geometry: support separation, and `diam ≤ dist` for the pairs used in (ii)
        ((∀ z, (R : ℝ) ≤ eucNorm z →
            Disjoint (cubePts (0, 0, 0) a) (cubePts z (4 * L * a))) ∧
          (∀ z, DiamLeDist (cubePts z (L * a)) (cubeFaces z (3 * L * a))) ∧
          (∀ z, (1 / 2 : ℝ) * (R : ℝ) ≤ eucNorm z →
            DiamLeDist (cubePts z a) (cubePts (0, 0, 0) a) ∧
            DiamLeDist (cubePts (0, 0, 0) a) (cubePts z a))) ∧
        -- Cauchy–Schwarz, and signs
        ∫ σ, |Z (0, 0, 0) σ| ∂μ ≤ C_Z1 ∧
        (∀ z, 0 ≤ U z ∧ 0 ≤ V z ∧ 0 ≤ J z) ∧
        -- (a) uniform bound on `|z| ≥ R / 2`
        (∀ z, (1 / 2 : ℝ) * (R : ℝ) ≤ eucNorm z →
          U z ≤ 2 * c_half * C_Z1 ∧ V z ≤ 2 * c_half) ∧
        -- (b) recurrences on `|z| ≥ R`
        (∀ z, (R : ℝ) ≤ eucNorm z →
          U z ≤ (1 / 4 : ℝ) * sSup (U '' {w : ℤ × ℤ × ℤ |
              Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
                ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R : ℝ)}) + K_loc * J z ∧
          V z ≤ (1 / 4 : ℝ) * sSup (V '' {w : ℤ × ℤ × ℤ |
              Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
                ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R : ℝ)}) + K_loc * U z))) :=
  Proofs.sec3_group2_p2_mu_uv_recurrences_and_mbdd_proof

theorem sec3_group2_p3_j_bounds_and_shifted_35 :
    -- Clause 1: bound (a), smooth-bump majorization of `J`
    (∀ (R a : ℕ) (lam S A_a : ℝ),
      1 ≤ R → 1 ≤ a → 0 < lam → (a : ℝ) ≤ lam * (R : ℝ) → 0 < S → 0 < A_a →
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let B : (ℤ × ℤ × ℤ) → Finset (ℤ × ℤ × ℤ) := fun w => cubePts w a
      -- `J_z ≤ C_1 * cov_bump_z`
      (∀ (φ : (ℝ × ℝ × ℝ) → ℝ) (covSpin : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ),
        (∀ x, 0 ≤ φ x) →
        (∀ x : ℝ × ℝ × ℝ,
          Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) ≤ Real.sqrt 3 * lam → 1 ≤ φ x) →
        -- association
        (∀ i j, 0 ≤ covSpin i j) →
        ∀ (z : ℤ × ℤ × ℤ) (Λ : Finset (ℤ × ℤ × ℤ)), B 0 ∪ B z ⊆ Λ →
        let J_z : ℝ := (∑ i ∈ B 0, ∑ j ∈ B z, covSpin i j) /
          ((((B 0).card : ℝ) * Real.sqrt A_a) ^ 2)
        let cov_bump_z : ℝ := (1 / S ^ 2) * ∑ i ∈ Λ, ∑ j ∈ Λ,
          φ ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ)) *
            φ (((j.1 - z.1 : ℤ) : ℝ) / (R : ℝ), ((j.2.1 - z.2.1 : ℤ) : ℝ) / (R : ℝ),
              ((j.2.2 - z.2.2 : ℤ) : ℝ) / (R : ℝ)) * covSpin i j
        ∀ C_1 : ℝ, (S / (((B 0).card : ℝ) * Real.sqrt A_a)) ^ 2 ≤ C_1 →
          J_z ≤ C_1 * cov_bump_z) ∧
      -- the prefactor is bounded independently of `R`
      (∀ C_S A_R C_ratio : ℝ,
        S ≤ C_S * (R : ℝ) ^ 3 * Real.sqrt A_R → A_R / A_a ≤ C_ratio →
        lam / 2 * (R : ℝ) ≤ (a : ℝ) →
        (S / (((B 0).card : ℝ) * Real.sqrt A_a)) ^ 2 ≤ C_S ^ 2 * (2 / lam) ^ 6 * C_ratio)) ∧
    -- Clause 2: bound (d), lattice exponential tail of `J`
    (∀ (R a : ℕ) (lam A_a A_R C_cov C_short c_lat C_ratio : ℝ),
      1 ≤ R → 1 ≤ a → 0 < lam → (a : ℝ) ≤ lam * (R : ℝ) → Real.sqrt 3 * lam ≤ 1 / 8 →
      0 < A_a → 0 < A_R → 0 < C_cov → 0 < C_short → 0 < c_lat → A_R / A_a ≤ C_ratio →
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let B : (ℤ × ℤ × ℤ) → Finset (ℤ × ℤ × ℤ) := fun w => cubePts w a
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
      ∀ covSpin : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ,
      -- (i) pair bound `(2.2)`
      (∀ i j, (R : ℝ) ≤ eucDist i j →
        covSpin i j ≤ C_cov * A_R * Real.exp (-c_lat * (eucDist i j / (R : ℝ)))) →
      -- (ii) pair bound at distances in `[R / 2, R)`
      (∀ i j, eucDist i j < (R : ℝ) → (1 / 2 : ℝ) * (R : ℝ) ≤ eucDist i j →
        covSpin i j ≤ C_short * A_R) →
      ∀ z : ℤ × ℤ × ℤ, (R : ℝ) ≤ eucDist z 0 →
        (∀ i ∈ B 0, ∀ j ∈ B z,
          eucDist z 0 - (1 / 4 : ℝ) * (R : ℝ) ≤ eucDist i j ∧
          (3 / 4 : ℝ) * eucDist z 0 ≤ eucDist z 0 - (1 / 4 : ℝ) * (R : ℝ) ∧
          (1 / 2 : ℝ) * (R : ℝ) ≤ (3 / 4 : ℝ) * eucDist z 0) ∧
        (∑ i ∈ B 0, ∑ j ∈ B z, covSpin i j) / ((((B 0).card : ℝ) * Real.sqrt A_a) ^ 2) ≤
          max (C_cov * Real.exp (c_lat / 4)) (C_short * Real.exp (5 * c_lat / 4)) * C_ratio *
            Real.exp (-c_lat * (eucDist z 0 / (R : ℝ)))) ∧
    -- Clause 3: `(3.5)` when the premises hold only for `k ≥ k₁`
    (∀ (m q K_loc M_bdd c_lat C_1 C_bump C_lat r_0 : ℝ) (k₁ : ℕ) (R : ℕ → ℕ)
      (U_R V_R J_R : ℕ → (ℤ × ℤ × ℤ) → ℝ) (cov_bump : ℕ → (ℝ × ℝ × ℝ) → ℝ)
      (C_lim : (ℝ × ℝ × ℝ) → ℝ),
      0 < m → 0 < q → q < 1 / 2 → Real.exp (m * q) < 2 → 0 < K_loc →
      0 < c_lat → 0 ≤ C_1 → 0 ≤ C_bump → 0 ≤ C_lat →
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
      (∀ k ≥ k₁, 1 ≤ R k) →
      -- Nonnegativity and uniform boundedness for `|z| ≥ R_k / 2` (`P467`)
      (∀ k ≥ k₁, ∀ z : ℤ × ℤ × ℤ, (1 / 2 : ℝ) * (R k : ℝ) ≤ eucDist z 0 →
        0 ≤ U_R k z ∧ 0 ≤ V_R k z) →
      (∀ k ≥ k₁, ∀ z : ℤ × ℤ × ℤ, (1 / 2 : ℝ) * (R k : ℝ) ≤ eucDist z 0 →
        U_R k z ≤ M_bdd ∧ V_R k z ≤ M_bdd) →
      -- Finite-scale recurrences on `|z| ≥ R_k` (`P471–476`)
      (∃ k_rec : ℕ, ∀ k ≥ k_rec, ∀ z : ℤ × ℤ × ℤ, (R k : ℝ) ≤ eucDist z 0 →
        U_R k z ≤ (1 / 4 : ℝ) * sSup (U_R k '' {w : ℤ × ℤ × ℤ | eucDist w z ≤ q * (R k : ℝ)}) +
          K_loc * J_R k z ∧
        V_R k z ≤ (1 / 4 : ℝ) * sSup (V_R k '' {w : ℤ × ℤ × ℤ | eucDist w z ≤ q * (R k : ℝ)}) +
          K_loc * U_R k z) →
      -- (a) FKG / bump majorization
      (∀ k ≥ k₁, ∀ z : ℤ × ℤ × ℤ, J_R k z ≤ C_1 * cov_bump k
        ((z.1 : ℝ) / (R k : ℝ), (z.2.1 : ℝ) / (R k : ℝ), (z.2.2 : ℝ) / (R k : ℝ))) →
      -- (b) bulk limit along convergent displacements (from Theorem 2.1, Section 2)
      (∀ (φ : ℕ → ℕ), StrictMono φ → (∀ n, k₁ ≤ φ n) →
        ∀ (x : ℕ → ℝ × ℝ × ℝ) (x₀ : ℝ × ℝ × ℝ), Filter.Tendsto x Filter.atTop (nhds x₀) →
          Filter.Tendsto (fun n => cov_bump (φ n) (x n)) Filter.atTop (nhds (C_lim x₀))) →
      -- (c) reflection-semigroup decay of the rotated limiting bump covariance
      -- (from Theorem 2.1, Section 2)
      (∀ x : ℝ × ℝ × ℝ, 1 ≤ Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) →
        C_lim x ≤ C_bump *
          Real.exp (-m * (Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) - 2 * r_0))) →
      -- (d) lattice exponential tail `(2.2)`
      (∀ k ≥ k₁, ∀ z : ℤ × ℤ × ℤ, (R k : ℝ) ≤ eucDist z 0 →
        J_R k z ≤ C_lat * Real.exp (-c_lat * (eucDist z 0 / (R k : ℝ)))) →
      -- Sharp `(3.5)`, uniform in `z` for every `k ≥ k_s`
      ∃ C_P : ℝ, 0 < C_P ∧
        ∀ s : ℝ, 1 ≤ s → ∃ k_s : ℕ, k₁ ≤ k_s ∧ ∀ k ≥ k_s, ∀ z : ℤ × ℤ × ℤ,
          s * (R k : ℝ) ≤ eucDist z 0 →
          V_R k z ≤ (C_P + 1) * Real.exp (-m * s) ∧
          4 * K_loc * U_R k z ≤ (C_P + 1) * Real.exp (-m * s)) :=
  Proofs.sec3_group2_p3_j_bounds_and_shifted_35_proof

/-- Section 3.3 geometry for the closing step of Theorem 3.1 (standalone, no Ising input).
`eucDist` is the Euclidean distance on `ℤ³`, `cubePts c r` the closed cube of radius `r` about `c`.

1. **Two-shell step at scale `s` (`P517–538`).** Take the shells of thickness one about `z₀` at
 radii `s R` and `(1 + ρ) s R`, and a mesh `a` with `(λ / 2) R ≤ a` and `√3 a ≤ ρ s R`. Then
 `Shell₁` and `Shell₂` split into at most `(6 / λ + 1)³ s³`, respectively `(8 / λ + 1)³ s³`,
 disjoint nonempty patches, each in the cube of radius `a` about one of its sites. Moreover
 `diam E_ball ≤ 2 (s R + 1) ≤ 4 s R` and `dist (E_ball, Shell₂) ≥ (1 - 1 / √3) ρ s R`, so
 `diam E_ball ≤ κ(ρ) dist (E_ball, Shell₂)` with `κ(ρ) = 4 / ((1 - 1 / √3) ρ)`. None of the
 constants depends on `s` or `R`.
2. **First separating boundary for a general box (`P551–554`).** For a box `B` in the cube of
 radius `r_b = ⌈b R⌉`, the faces of the cube of radius `r_sep = ⌈3 (b + 1) R⌉` separate `B` from
 the outside. They split into at most `6 (12 (b + 2) / λ + 1)²` disjoint nonempty patches, each in
 the cube of radius `a` about one of its sites. The faces are at distance at least
 `r_sep - r_b ≥ (2 b + 2) R` from the cube of radius `r_b`, whose diameter is at most `√3` times
 that distance. Passing from `x` to a patch center lowers a distance by at most `d_shift R`.
3. **Finite patch tree.** Let `U_fin` be at distance at least `d_0 R` from every starting center,
 and let `child z` list the finitely many next centers, all within `(1 + 2 ρ) s R` of `z`. There
 is a finite type of nodes of depth at most `D_max` with labels `d_0 - depth * (1 + 2 ρ) s`. Each
 starting center is a node of depth `0`, and each node with label at least `2 s` has all its next
 centers as nodes, one level deeper. The label times `R` is at most the distance from the center
 to `U_fin`. Hence `U_fin` misses the outer ball about each node with label at least `2 s`. At each
 node with label at least `(1 - 2 ρ) s`, the center cube has distance at least `s R / 4` from
 `U_fin` and diameter at most twice that distance. If `d_0 ≥ (1 - 2 ρ) s`, this covers every
 node. -/
theorem sec3_group2_p4_two_shell_tree_and_general_b_step :
    -- Clause 1: `C s³` patches and the diameter-to-distance ratio for the two shells
    (∀ (R a s : ℕ) (ρ lam : ℝ) (z₀ : ℤ × ℤ × ℤ),
      3 ≤ R → 1 ≤ a → 1 ≤ s → 0 < ρ → ρ < 1 / 4 → 0 < lam →
      lam / 2 * (R : ℝ) ≤ (a : ℝ) →
      Real.sqrt 3 * (a : ℝ) ≤ ρ * (s : ℝ) * (R : ℝ) →
      let sqDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        ((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v => Real.sqrt (sqDist u v)
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let r_out : ℕ := Nat.floor ((1 + ρ) * (s : ℝ) * (R : ℝ))
      -- `|x - z₀| < s R + 1`
      let E_ball : Finset (ℤ × ℤ × ℤ) :=
        (cubePts z₀ (s * R + 1)).filter (fun x => eucDist x z₀ < (s : ℝ) * (R : ℝ) + 1)
      -- `s R ≤ |x - z₀| < s R + 1`
      let Shell₁ : Finset (ℤ × ℤ × ℤ) :=
        E_ball.filter (fun x => (s : ℝ) * (R : ℝ) ≤ eucDist x z₀)
      -- `|x - z₀| < (1 + ρ) s R + 1`
      let OuterBall : Finset (ℤ × ℤ × ℤ) :=
        (cubePts z₀ (r_out + 1)).filter
          (fun x => eucDist x z₀ < (1 + ρ) * (s : ℝ) * (R : ℝ) + 1)
      -- `(1 + ρ) s R ≤ |x - z₀| < (1 + ρ) s R + 1`
      let Shell₂ : Finset (ℤ × ℤ × ℤ) :=
        OuterBall.filter (fun x => (1 + ρ) * (s : ℝ) * (R : ℝ) ≤ eucDist x z₀)
      -- (i) patches of both shells, with counts independent of `R`
      (∃ (p₁ p₂ : ℕ) (U_pat : Fin p₁ → Finset (ℤ × ℤ × ℤ))
        (V_pat : Fin p₂ → Finset (ℤ × ℤ × ℤ))
        (w₁ : Fin p₁ → ℤ × ℤ × ℤ) (w₂ : Fin p₂ → ℤ × ℤ × ℤ),
        (∀ i j : Fin p₁, i ≠ j → Disjoint (U_pat i) (U_pat j)) ∧
        (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
        Finset.univ.biUnion U_pat = Shell₁ ∧
        Finset.univ.biUnion V_pat = Shell₂ ∧
        (p₁ ≤ (2 * (s * R + 1) / a + 1) ^ 3 ∧
          (p₁ : ℝ) ≤ (6 / lam + 1) ^ 3 * (s : ℝ) ^ 3) ∧
        (p₂ ≤ (2 * (r_out + 1) / a + 1) ^ 3 ∧
          (p₂ : ℝ) ≤ (8 / lam + 1) ^ 3 * (s : ℝ) ^ 3) ∧
        (∀ i, (U_pat i).Nonempty ∧ w₁ i ∈ Shell₁ ∧ U_pat i ⊆ cubePts (w₁ i) a ∧
          (s : ℝ) * (R : ℝ) ≤ eucDist (w₁ i) z₀) ∧
        (∀ j, (V_pat j).Nonempty ∧ w₂ j ∈ Shell₂ ∧ V_pat j ⊆ cubePts (w₂ j) a ∧
          eucDist (w₂ j) z₀ < (1 + 2 * ρ) * (s : ℝ) * (R : ℝ))) ∧
      -- (ii) diameter of `E_ball`, separation from `Shell₂`, and their ratio
      (∀ x ∈ E_ball, ∀ y ∈ E_ball, eucDist x y ≤ 2 * ((s : ℝ) * (R : ℝ) + 1)) ∧
      2 * ((s : ℝ) * (R : ℝ) + 1) ≤ 4 * (s : ℝ) * (R : ℝ) ∧
      (∀ x ∈ E_ball, ∀ y ∈ Shell₂,
        (1 - 1 / Real.sqrt 3) * ρ * (s : ℝ) * (R : ℝ) ≤ eucDist x y) ∧
      (∀ x ∈ E_ball, ∀ x' ∈ E_ball, ∀ u ∈ E_ball, ∀ v ∈ Shell₂,
        eucDist x x' ≤ 4 / ((1 - 1 / Real.sqrt 3) * ρ) * eucDist u v)) ∧
    -- Clause 2: first separating cube boundary for a box in the cube of radius `⌈b R⌉`
    (∀ (b lam : ℝ) (R a : ℕ) (x : ℤ × ℤ × ℤ) (B : Finset (ℤ × ℤ × ℤ)),
      0 < b → 0 < lam → 3 ≤ R → 1 ≤ a → lam / 2 * (R : ℝ) ≤ (a : ℝ) →
      let sqDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        ((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v => Real.sqrt (sqDist u v)
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        (cubePts c r).filter (fun y =>
          |y.1 - c.1| = (r : ℤ) ∨ |y.2.1 - c.2.1| = (r : ℤ) ∨ |y.2.2 - c.2.2| = (r : ℤ))
      let cubeInt : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        (cubePts c r).filter (fun y =>
          |y.1 - c.1| < (r : ℤ) ∧ |y.2.1 - c.2.1| < (r : ℤ) ∧ |y.2.2 - c.2.2| < (r : ℤ))
      let r_b : ℕ := Nat.ceil (b * (R : ℝ))
      let r_sep : ℕ := Nat.ceil (3 * (b + 1) * (R : ℝ))
      let d_shift : ℕ := Nat.ceil (3 * Real.sqrt 3 * (b + 1)) + 1
      let InitInt : Finset (ℤ × ℤ × ℤ) := cubeInt x r_sep
      let InitBd : Finset (ℤ × ℤ × ℤ) := cubeFaces x r_sep
      B ⊆ cubePts x r_b →
      -- (i) the faces separate `B` from the outside
      (B ⊆ InitInt ∧ Disjoint InitInt InitBd ∧
        ∀ u ∈ InitInt, ∀ v : ℤ × ℤ × ℤ,
          |u.1 - v.1| + |u.2.1 - v.2.1| + |u.2.2 - v.2.2| = 1 → v ∈ InitInt ∪ InitBd) ∧
      -- (ii) patches of the faces, with a count independent of `R`, and the distance shift
      (∃ (m_init : ℕ) (InitPat : Fin m_init → Finset (ℤ × ℤ × ℤ))
        (w_init : Fin m_init → ℤ × ℤ × ℤ),
        (∀ i j : Fin m_init, i ≠ j → Disjoint (InitPat i) (InitPat j)) ∧
        Finset.univ.biUnion InitPat = InitBd ∧
        m_init ≤ 6 * (2 * r_sep / a + 1) ^ 2 ∧
        (m_init : ℝ) ≤ 6 * (12 * (b + 2) / lam + 1) ^ 2 ∧
        (∀ r, (InitPat r).Nonempty ∧ w_init r ∈ InitBd ∧ InitPat r ⊆ cubePts (w_init r) a) ∧
        ∀ (d : ℝ) (y : ℤ × ℤ × ℤ), d * (R : ℝ) ≤ eucDist y x →
          ∀ r, (d - (d_shift : ℝ)) * (R : ℝ) ≤ eucDist y (w_init r)) ∧
      -- (iii) diameter of the inner cube, separation from the faces, and their ratio
      (∀ u ∈ cubePts x r_b, ∀ u' ∈ cubePts x r_b,
        eucDist u u' ≤ 2 * Real.sqrt 3 * (r_b : ℝ)) ∧
      (2 * b + 2) * (R : ℝ) ≤ (r_sep : ℝ) - (r_b : ℝ) ∧
      (∀ u ∈ cubePts x r_b, ∀ v ∈ InitBd, (r_sep : ℝ) - (r_b : ℝ) ≤ eucDist u v) ∧
      (∀ u ∈ cubePts x r_b, ∀ u' ∈ cubePts x r_b, ∀ w ∈ cubePts x r_b, ∀ v ∈ InitBd,
        eucDist u u' ≤ Real.sqrt 3 * eucDist w v)) ∧
    -- Clause 3: finite patch tree with tree-depth distance labels
    (∀ (R a s m_init : ℕ) (ρ d_0 : ℝ) (U_fin : Finset (ℤ × ℤ × ℤ))
      (w_init : Fin m_init → ℤ × ℤ × ℤ) (p₂ : (ℤ × ℤ × ℤ) → ℕ)
      (child : ∀ z : ℤ × ℤ × ℤ, Fin (p₂ z) → ℤ × ℤ × ℤ),
      3 ≤ R → 1 ≤ s → 0 < ρ → ρ < 1 / 4 →
      Real.sqrt 3 * (a : ℝ) ≤ ρ * (s : ℝ) * (R : ℝ) →
      let sqDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        ((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v => Real.sqrt (sqDist u v)
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let OuterBall : (ℤ × ℤ × ℤ) → Finset (ℤ × ℤ × ℤ) := fun z =>
        (cubePts z (Nat.floor ((1 + ρ) * (s : ℝ) * (R : ℝ)) + 1)).filter
          (fun x => eucDist x z < (1 + ρ) * (s : ℝ) * (R : ℝ) + 1)
      let D_max : ℕ := Nat.floor (max d_0 0 / ((1 + 2 * ρ) * (s : ℝ))) + 1
      (∀ r, ∀ y ∈ U_fin, d_0 * (R : ℝ) ≤ eucDist y (w_init r)) →
      (∀ z j, eucDist (child z j) z < (1 + 2 * ρ) * (s : ℝ) * (R : ℝ)) →
      ∃ (ι : Type) (_ : Fintype ι) (depth : ι → Fin (D_max + 1)) (dist : ι → ℝ)
        (center : ι → ℤ × ℤ × ℤ) (root : Fin m_init → ι),
        -- labels, roots and children
        (∀ z : ι, dist z = d_0 - ((depth z : ℕ) : ℝ) * ((1 + 2 * ρ) * (s : ℝ))) ∧
        (∀ r, (depth (root r) : ℕ) = 0 ∧ center (root r) = w_init r ∧ dist (root r) = d_0) ∧
        (∀ z : ι, 2 * (s : ℝ) ≤ dist z →
          ∃ C_idx : Fin (p₂ (center z)) → ι, ∀ j,
            center (C_idx j) = child (center z) j ∧
            dist (C_idx j) = dist z - (1 + 2 * ρ) * (s : ℝ)) ∧
        -- the label times `R` is a lower bound for the distance to `U_fin`
        (∀ z : ι, ∀ y ∈ U_fin, dist z * (R : ℝ) ≤ eucDist y (center z)) ∧
        (∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z → ∀ y ∈ U_fin,
          (1 - 2 * ρ) * (s : ℝ) * (R : ℝ) ≤ eucDist y (center z)) ∧
        -- nodes with a further step: `U_fin` is outside the outer ball
        (∀ z : ι, 2 * (s : ℝ) ≤ dist z → Disjoint U_fin (OuterBall (center z))) ∧
        -- all remaining nodes: separation of the center cube from `U_fin`, and the ratio
        (∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
          ∀ y ∈ U_fin, ∀ v ∈ cubePts (center z) a,
            1 / 4 * (s : ℝ) * (R : ℝ) ≤ eucDist y v ∧
            ∀ u ∈ cubePts (center z) a, ∀ u' ∈ cubePts (center z) a,
              eucDist u u' ≤ 2 * eucDist y v) ∧
        ((1 - 2 * ρ) * (s : ℝ) ≤ d_0 → ∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z)) :=
  Proofs.sec3_group2_p4_two_shell_tree_and_general_b_step_proof

theorem sec3_group2_p5a_local_test_on_free_cubes :
    -- Clause 1: cube-sum bound `∑_{i,j ∈ Q_d(z)} G_c(i - j) ≤ exp 6 * s_d^2`
    (∀ (d : ℕ) (z : ℤ × ℤ × ℤ) (G_c : (ℤ × ℤ × ℤ) → ℝ) (s_d : ℝ),
      1 ≤ d → (∀ v, 0 ≤ G_c v) →
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let sqNorm : (ℤ × ℤ × ℤ) → ℝ := fun v =>
        (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2 : ℝ) ^ 2
      (∑ i ∈ cubePts (0, 0, 0) d, ∑ j ∈ cubePts (0, 0, 0) d,
        Real.exp (-((sqNorm i + sqNorm j) / (d : ℝ) ^ 2)) * G_c (i - j)) ≤ s_d ^ 2 →
      (∑ i ∈ cubePts z d, ∑ j ∈ cubePts z d, G_c (i - j)) ≤ Real.exp 6 * s_d ^ 2) ∧
    -- Clause 2: choice of `lam` AFTER `(η, K, δ, c_δ)` are fixed, giving restored `(3.2)` via P1 + the Section 3.1 field-restoration theorem
    (∀ (m C_s c_S C_A p_plus u : ℝ) (L : ℕ) (M_win η K c_δ : ℝ),
      0 < m → 0 < C_s → 0 < c_S → 0 < C_A → 0 < p_plus → p_plus < 3 / 2 →
      1 ≤ L → 1 ≤ M_win → 0 < η → 0 ≤ K → 0 < c_δ →
      ∃ lam : ℝ, (0 < lam ∧ lam ≤ 1 / 4) ∧
        M_win * (L : ℝ) * lam ≤ c_δ ∧
        (let q : ℝ := 3 * Real.sqrt 3 * (L : ℝ) * lam
         0 < q ∧ q < 1 / 2 ∧ Real.exp (m * q) < 2) ∧
        (4 * (L : ℝ) + 1) * Real.sqrt 3 * lam < 1 / 2 ∧
        Real.sqrt 3 * lam ≤ 1 / 8 ∧
        ∀ (R a : ℕ) (A_a A_La A_R s_a s_La S h_int : ℝ),
          3 ≤ R → 1 ≤ a → (a : ℝ) ≤ lam * (R : ℝ) →
          0 < A_a → 0 < A_La → 0 < A_R → 0 < s_a → 0 < s_La → 0 < S →
          s_a ≤ C_s * (a : ℝ) ^ 3 * Real.sqrt A_a →
          s_La ≤ C_s * ((L * a : ℕ) : ℝ) ^ 3 * Real.sqrt A_La →
          c_S * (R : ℝ) ^ 3 * Real.sqrt A_R ≤ S →
          A_La / A_R ≤ C_A * ((R : ℝ) / ((L * a : ℕ) : ℝ)) ^ p_plus →
          |h_int| ≤ |u| / S →
          ∀ {V : Type} [Fintype V] [DecidableEq V] (M₀ : FiniteIsingModel V)
            (B LB : Finset V), B ⊆ LB → (a : ℝ) ^ 3 ≤ (B.card : ℝ) →
            (∀ i ∈ LB, M₀.h i = 0) →
            let M₁ : FiniteIsingModel V :=
              tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) 1
            let Z_B : SpinConfig V → ℝ :=
              fun σ => (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A_a)
            let condCov : FiniteIsingModel V → (C : Finset V) → SpinConfig C →
                (SpinConfig V → ℝ) → (SpinConfig V → ℝ) → ℝ :=
              fun M' C τ f g =>
                M'.condExpect C τ (fun σ => (f σ - M'.condExpect C τ f) * (g σ - M'.condExpect C τ g))
            (∀ t ∈ Set.Icc (0 : ℝ) 1,
              let Mt := tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) t
              ∃ K_pair : V → V → ℝ,
                (∑ i ∈ LB, ∑ j ∈ LB, K_pair i j) ≤ Real.exp 6 * s_La ^ 2 ∧
                (∑ i ∈ B, ∑ j ∈ B, K_pair i j) ≤ Real.exp 6 * s_a ^ 2 ∧
                (∀ i ∈ LB, ∀ j ∈ LB, Mt.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ K_pair i j) ∧
                (∀ e : Bool, ∀ i ∈ LB, ∀ j ∈ LB,
                  condCov Mt B (fun _ => e) (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ K_pair i j)) →
            ∀ F : SpinConfig V → ℝ, Monotone F →
              M₀.pinOsc F B ≤ (η / 2) * M₀.pinOsc F LB + K * M₀.cov F Z_B →
              M₁.pinOsc F B ≤ η * M₁.pinOsc F LB + K * M₁.cov F Z_B) :=
  Proofs.sec3_group2_p5a_local_test_on_free_cubes_proof

/-- **Section 3, Theorem 3.1 for the infinite-volume laws `μ k`, from the free-cube inputs.**
Hypotheses, for a scaling sequence `seq` with scales `R k` and mesh `a = ⌊λ R⌋`:
* `ha_good`: `1 ≤ a` and `(λ / 2) R ≤ a` for `k ≥ k₁`;
* `(J1)`: the marginals of the free nearest-neighbor models on the cubes `Q_n(0)` converge to those
 of `μ k`, whose finite marginals are positive and translation invariant;
* `(J5)`: Huang's comparison on every free cube. If `diam D ≤ κ dist (D, S)`, then conditioning on
 the spins in `S` multiplies the probability of a constant pin of `D` by at most `c_H κ`;
* `(3.5)`: for each `s ≥ 1` and all large `k`, the oscillation of the normalized pin probability
 between two mesh cubes at distance at least `s R` is at most `(C_P + 1) e^{-m s}`.

Conclusion: for every `0 < ν < m` there are `C > 0`, `k0` and `d0 ≥ 1` such that, for `k ≥ k0` and
`d ≥ d0`, every event `A` of the box of radius `⌈b R⌉` about any site `x` and every event `D`
measurable with respect to the spins at distance at least `d R` from `x`, both of positive
probability, satisfy `P(A ∩ D) > 0` and `|log (P(A ∩ D) / (P(A) P(D)))| ≤ C e^{-ν d}`. -/
theorem sec3_group2_p5b_free_cube_tree_to_printed_thm31
    {reg : Regime} {seq : RegimeSequence reg}
    (m b ν lam C_P : ℝ) (hm : 0 < m) (hb : 0 < b) (hν0 : 0 < ν) (hνm : ν < m)
    (hlam0 : 0 < lam) (hlam_le : lam ≤ 1 / 4) (hCP : 0 < C_P)
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [∀ k : ℕ, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    (k₁ : ℕ)
    -- `a k = Nat.floor (lam * R k)` satisfies `1 ≤ a k` and `(lam / 2) * R k ≤ a k` for `k ≥ k₁`
    (ha_good : ∀ k ≥ k₁,
      let a : ℕ := Nat.floor (lam * (seq.R k : ℝ))
      1 ≤ a ∧ (lam / 2) * (seq.R k : ℝ) ≤ (a : ℝ))
    -- `(J1)` Free-cube exhaustion `M_{k,n} → μ k` with positive finite marginals & translation invariance
    (hJ1_exhaust :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let freeCubeModel : ℕ → ∀ (n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun k _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
      -- Positive finite marginals
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        0 < (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      -- Translation invariance of `μ k` on finite cylinder events
      (∀ (k : ℕ) (shift : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        (μ k {σ | ∀ v : ↥S, σ (v.1.1 + shift.1, v.1.2.1 + shift.2.1, v.1.2.2 + shift.2.2) = τ v}).toReal =
          (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      -- Entrywise convergence of free-cube marginals on every finite `S`
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
        ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
          ∀ (τ : SpinConfig ↥S),
            Filter.Tendsto (fun n =>
              if hS : S ⊆ cubePts (0, 0, 0) n then
                ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                    ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                  (freeCubeModel k n).prob σ
              else 0)
              Filter.atTop
              (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))))
    -- `(J5)` General Huang Corollary 14.10 on `M_{k,n}`: `diam(D) ≤ κ * dist(D, S) → P(D=e, S=η) ≤ c_H κ * P(D=e) * P(S=η)`
    (hJ5_huang :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
      let freeCubeModel : ℕ → ∀ (n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun k _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
      ∃ c_H : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → 1 ≤ c_H κ) ∧
        ∀ (k n : ℕ) (κ : ℝ), 0 < κ →
          let M := freeCubeModel k n
          ∀ (D S : Finset ↥(cubePts (0, 0, 0) n)), Disjoint D S →
            (∀ u ∈ D, ∀ u' ∈ D, ∀ x ∈ D, ∀ y ∈ S, eucDist u.1 u'.1 ≤ κ * eucDist x.1 y.1) →
            ∀ (e : Bool) (η : SpinConfig S),
              M.condExpect S η
                (fun σ => if ∀ v : D, σ v.1 = e then
                  (∑ ρ' ∈ pinConfigs D (fun _ => e), M.prob ρ')⁻¹ else 0) ≤ c_H κ)
    -- Sharp `(3.5)` pin bound on `μ k` (output of `P2 + P3 + the Section 3.2 smooth-bump tail theorem Clause 3`)
    (h35 :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
      ∀ s : ℕ, 1 ≤ s → ∃ k_s : ℕ, k₁ ≤ k_s ∧ ∀ k ≥ k_s,
        let a : ℕ := Nat.floor (lam * (seq.R k : ℝ))
        ∀ z : ℤ × ℤ × ℤ, (s : ℝ) * (seq.R k : ℝ) ≤ eucDist z 0 →
          let B0 := cubePts (0, 0, 0) a
          let Bz := cubePts z a
          ∀ e : Bool,
            let p0 : ℝ := (μ k {σ | ∀ v : ↥B0, σ v.1 = e}).toReal
            let pzP : ℝ := (μ k {σ | ∀ v : ↥Bz, σ v.1 = true}).toReal
            let pzM : ℝ := (μ k {σ | ∀ v : ↥Bz, σ v.1 = false}).toReal
            let p0zP : ℝ := (μ k ({σ | ∀ v : ↥B0, σ v.1 = e} ∩ {σ | ∀ v : ↥Bz, σ v.1 = true})).toReal
            let p0zM : ℝ := (μ k ({σ | ∀ v : ↥B0, σ v.1 = e} ∩ {σ | ∀ v : ↥Bz, σ v.1 = false})).toReal
            |p0zP / (p0 * pzP) - p0zM / (p0 * pzM)| ≤ (C_P + 1) * Real.exp (-m * (s : ℝ))) :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let EventB_b : ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R x =>
      {A | ∃ Af : Finset (SpinConfig ↥(cubePts x (Nat.ceil (b * (R : ℝ))))),
        A = {σ | (fun v : ↥(cubePts x (Nat.ceil (b * (R : ℝ)))) => σ v.1) ∈ Af}}
    let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
      {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
        (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
          ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
        D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
    -- Printed Theorem 3.1 on `(ℤ³ → Bool, μ k)` for every `x`, `A` on `Q_{⌈bR⌉}(x)`, and finite OR infinite measurable exterior `D`!
    ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
      ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
        ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
          A ∈ EventB_b (seq.R k) x →
          @MeasurableSet ((ℤ × ℤ × ℤ) → Bool)
            (MeasurableSpace.generateFrom (FinCylU_Z3 (seq.R k) d x)) D →
          0 < (μ k A).toReal → 0 < (μ k D).toReal →
          0 < (μ k (A ∩ D)).toReal ∧
          |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
            C * Real.exp (-ν * d) :=
  Proofs.sec3_group2_p5b_free_cube_tree_to_printed_thm31_proof m b ν lam C_P hm hb hν0 hνm hlam0 hlam_le hCP μ k₁ ha_good hJ1_exhaust hJ5_huang h35

set_option linter.unusedVariables false in
theorem sec3_group2_closed_theorem31_from_J1_to_J7
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (hm : 0 < m)
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [∀ k : ℕ, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (A : ℕ → ℝ)
    -- `(J1)` The law: positive marginals, translation & inversion (`z ↦ -z`) invariance, free-cube exhaustion `M_{k,n} → μ_k`
    (hJ1_law :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let freeCubeModel : ℕ → ∀ (n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun k _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
      -- Positive finite marginals
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        0 < (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      -- Translation invariance on finite cylinder events
      (∀ (k : ℕ) (shift : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        (μ k {σ | ∀ v : ↥S, σ (v.1.1 + shift.1, v.1.2.1 + shift.2.1, v.1.2.2 + shift.2.2) = τ v}).toReal =
          (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      -- Spatial inversion invariance (`z ↦ -z`) on finite cylinder events
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        (μ k {σ | ∀ v : ↥S, σ (-v.1.1, -v.1.2.1, -v.1.2.2) = τ v}).toReal =
          (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      -- Entrywise convergence of free-cube marginals `M_{k,n} → μ_k` on every finite `S`
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
        ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
          ∀ (τ : SpinConfig ↥S),
            Filter.Tendsto (fun n =>
              if hS : S ⊆ cubePts (0, 0, 0) n then
                ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                    ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                  (freeCubeModel k n).prob σ
              else 0)
              Filter.atTop
              (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))))
    -- `(J2)` [DSS, Cor. 1.3]: `0 ≤ Cov(σ_i, σ_j) ≤ G_c(i - j)` in every finite free cube with coupling `seq.β k`,
    -- in ANY external field `h_ext`, and after ANY pins on any `C`
    (hJ2_dss :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let freeCubeWithField : ∀ (k n : ℕ), (↥(cubePts (0, 0, 0) n) → ℝ) →
          FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun k _ h_ext =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := h_ext
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
      let condCov : ∀ {V : Type} [Fintype V] [DecidableEq V], FiniteIsingModel V →
          (C : Finset V) → SpinConfig C → (SpinConfig V → ℝ) → (SpinConfig V → ℝ) → ℝ :=
        fun M' C τ f g =>
          M'.condExpect C τ (fun σ => (f σ - M'.condExpect C τ f) * (g σ - M'.condExpect C τ g))
      (∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v) ∧
      (∀ (k n : ℕ) (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
        let M := freeCubeWithField k n h_ext
        (∀ i j : ↥(cubePts (0, 0, 0) n),
          0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1)) ∧
        (∀ (C : Finset ↥(cubePts (0, 0, 0) n)) (τ : SpinConfig C)
          (i j : ↥(cubePts (0, 0, 0) n)),
          0 ≤ condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1))))
    -- `(J3)` Scales (`P203–212` and `P222`): `G_c ≍ A`, `A_l/A_L` power bounds (`p_+ < 3/2`),
    -- Gaussian-weighted `s_d ≍ d³√A_d`, and `S ≍ s_R`
    (hJ3_scales :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let sqNorm : (ℤ × ℤ × ℤ) → ℝ := fun v =>
        (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2 : ℝ) ^ 2
      ∃ (c_G C_G c_A C_A p_minus p_plus c_s C_s c_S C_S : ℝ),
        0 < c_G ∧ 0 < C_G ∧ 0 < c_A ∧ 0 < C_A ∧
        0 < p_minus ∧ p_minus ≤ p_plus ∧ p_plus < 3 / 2 ∧
        0 < c_s ∧ 0 < C_s ∧ 0 < c_S ∧ 0 < C_S ∧
        (∀ l : ℕ, 1 ≤ l → 0 < A l ∧ 0 < seq.s_scale l) ∧
        (∀ v : ℤ × ℤ × ℤ,
          let d := max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))
          c_G * A d ≤ G_c v ∧ G_c v ≤ C_G * A d) ∧
        (∀ l L : ℕ, 1 ≤ l → l ≤ L →
          c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
          A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) ∧
        (∀ d : ℕ, 1 ≤ d →
          (∑ i ∈ cubePts (0, 0, 0) d, ∑ j ∈ cubePts (0, 0, 0) d,
            Real.exp (-((sqNorm i + sqNorm j) / (d : ℝ) ^ 2)) * G_c (i - j)) ≤
              (seq.s_scale d) ^ 2) ∧
        (∀ l : ℕ, 1 ≤ l →
          c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
          seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l)) ∧
        (∀ k : ℕ,
          c_S * seq.s_scale (seq.R k) ≤ seq.S k ∧ seq.S k ≤ C_S * seq.s_scale (seq.R k)))
    -- `(J4a)` Display `eq:stable` (`P217`): for each tolerance `δ > 0`, stability holds through `c_δ R_k`
    (hJ4a_eq_stable :
      ∀ δ : ℝ, 0 < δ → ∃ (c_δ : ℝ) (k_δ : ℕ), 0 < c_δ ∧
        ∀ k ≥ k_δ, ∀ v : ℤ × ℤ × ℤ,
          let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
          1 ≤ d → (d : ℝ) ≤ c_δ * (seq.R k : ℝ) →
          0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d)
    -- `(J4b)` [Therm, Lemma 2.3] AS PRINTED (separate from `eq:stable`; zero field on `LB`, arbitrary field off `LB`,
    -- window fitting inside the stability length, increasing `F` supported off `LB`)
    (hJ4b_lemma23 :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let freeCubeWithField : ∀ (k n : ℕ), (↥(cubePts (0, 0, 0) n) → ℝ) →
          FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun k _ h_ext =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := h_ext
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
      ∃ L : ℕ, 1 ≤ L ∧
        ∀ a₀ : ℝ, 0 < a₀ → ∃ (δ K M_win : ℝ), 0 < δ ∧ 0 < K ∧ 1 ≤ M_win ∧
          ∀ (k n a : ℕ) (z : ℤ × ℤ × ℤ), 1 ≤ a →
            -- Window of size `M_win * (L * a)` fits in the `δ`-stability length
            (∀ v : ℤ × ℤ × ℤ,
              let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
              1 ≤ d → (d : ℝ) ≤ M_win * ((L * a : ℕ) : ℝ) →
              0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d) →
            -- Free box contains the window `Q_{4La}(z)`
            cubePts z (4 * L * a) ⊆ cubePts (0, 0, 0) n →
            ∀ (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
              (∀ v : ↥(cubePts (0, 0, 0) n), v.1 ∈ cubePts z (L * a) → h_ext v = 0) →
              let M₀ := freeCubeWithField k n h_ext
              let B : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z a)
              let LB : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z (L * a))
              let Z_B : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ :=
                fun σ => (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt (A a))
              ∀ F : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ, Monotone F →
                (∀ σ₁ σ₂, (∀ v, v ∉ LB → σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
                M₀.pinOsc F B ≤ a₀ * M₀.pinOsc F LB + K * M₀.cov F Z_B)
    -- `(J5)` [Huang, Cor. 14.10] general ratio bound `κ ↦ c_H κ` on `M_{k,n}`
    (hJ5_huang :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
      let freeCubeModel : ℕ → ∀ (n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun k _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
      ∃ c_H : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → 1 ≤ c_H κ) ∧
        ∀ (k n : ℕ) (κ : ℝ), 0 < κ →
          let M := freeCubeModel k n
          ∀ (D S : Finset ↥(cubePts (0, 0, 0) n)), Disjoint D S →
            (∀ u ∈ D, ∀ u' ∈ D, ∀ x ∈ D, ∀ y ∈ S, eucDist u.1 u'.1 ≤ κ * eucDist x.1 y.1) →
            ∀ (e : Bool) (η : SpinConfig S),
              M.condExpect S η
                (fun σ => if ∀ v : D, σ v.1 = e then
                  (∑ ρ' ∈ pinConfigs D (fun _ => e), M.prob ρ')⁻¹ else 0) ≤ c_H κ)
    -- `(J6)` Display `(2.2)` (`P232–235`) for `μ_k` (for sufficiently large `k ≥ k₂`): magnetization bound & long-range pair decay (`|i - j| ≥ R_k`)
    (hJ6_display22 :
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
      ∃ (C_22 c_22 : ℝ) (k₂ : ℕ), 0 < C_22 ∧ 0 < c_22 ∧
        ∀ k ≥ k₂,
          (∀ i : ℤ × ℤ × ℤ,
            |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_22 * seq.S k / (seq.R k : ℝ) ^ 3) ∧
          (∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist i j →
            4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
              (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤
              C_22 * A (seq.R k) * Real.exp (-c_22 * (eucDist i j / (seq.R k : ℝ)))))
    -- `(J7)` Theorem 2.1 (Section 2) for smooth compactly supported radial bumps `φ ≥ 0`:
    -- for every `r_0 ∈ (0, 1/2)`, bump covariance converges along subsequences `x_n → x_0` to `C_lim x_0`
    -- with decay `C_lim x ≤ C_bump * exp(-m * (|x| - 2 r_0))` for `|x| ≥ 1`
    (hJ7_thm21_bump :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let norm3 : (ℝ × ℝ × ℝ) → ℝ := fun x => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
      let covSpin : ℕ → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun k i j =>
        4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
          (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal)
      ∀ r_0 : ℝ, 0 < r_0 → r_0 < 1 / 2 →
        ∃ (φ : (ℝ × ℝ × ℝ) → ℝ) (C_lim : (ℝ × ℝ × ℝ) → ℝ) (C_bump : ℝ),
          0 ≤ C_bump ∧
          (∀ x, 0 ≤ φ x) ∧
          (∀ x, norm3 x ≤ r_0 / 2 → 1 ≤ φ x) ∧
          (∀ x, r_0 < norm3 x → φ x = 0) ∧
          let cov_bump : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
            let rN := Nat.ceil (r_0 * (seq.R k : ℝ)) + 1
            let cX : ℤ × ℤ × ℤ :=
              (Int.floor (x.1 * (seq.R k : ℝ)),
               Int.floor (x.2.1 * (seq.R k : ℝ)),
               Int.floor (x.2.2 * (seq.R k : ℝ)))
            (1 / (seq.S k) ^ 2) *
              ∑ i ∈ cubePts (0, 0, 0) rN, ∑ j ∈ cubePts cX rN,
                φ ((i.1 : ℝ) / (seq.R k : ℝ), (i.2.1 : ℝ) / (seq.R k : ℝ), (i.2.2 : ℝ) / (seq.R k : ℝ)) *
                φ ((j.1 : ℝ) / (seq.R k : ℝ) - x.1, (j.2.1 : ℝ) / (seq.R k : ℝ) - x.2.1,
                   (j.2.2 : ℝ) / (seq.R k : ℝ) - x.2.2) *
                covSpin k i j
          (∀ (ψ : ℕ → ℕ), StrictMono ψ →
            ∀ (x : ℕ → ℝ × ℝ × ℝ) (x₀ : ℝ × ℝ × ℝ), Filter.Tendsto x Filter.atTop (nhds x₀) →
              Filter.Tendsto (fun n => cov_bump (ψ n) (x n)) Filter.atTop (nhds (C_lim x₀))) ∧
          (∀ x : ℝ × ℝ × ℝ, 1 ≤ norm3 x →
            C_lim x ≤ C_bump * Real.exp (-m * (norm3 x - 2 * r_0)))) :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let EventB_b : ℝ → ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun b R x =>
      {A | ∃ Af : Finset (SpinConfig ↥(cubePts x (Nat.ceil (b * (R : ℝ))))),
        A = {σ | (fun v : ↥(cubePts x (Nat.ceil (b * (R : ℝ)))) => σ v.1) ∈ Af}}
    let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
      {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
        (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
          ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
        D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
    -- Printed Theorem 3.1 on `(ℤ³ → Bool, μ_k)` for EVERY `b > 0` and EVERY `0 < ν < m`!
    ∀ (b ν : ℝ), 0 < b → 0 < ν → ν < m →
      ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
        ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
          ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
            A ∈ EventB_b b (seq.R k) x →
            @MeasurableSet ((ℤ × ℤ × ℤ) → Bool)
              (MeasurableSpace.generateFrom (FinCylU_Z3 (seq.R k) d x)) D →
            0 < (μ k A).toReal → 0 < (μ k D).toReal →
            0 < (μ k (A ∩ D)).toReal ∧
            |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
              C * Real.exp (-ν * d) :=
  Proofs.sec3_group2_closed_theorem31_from_J1_to_J7_proof m hm μ G_c G_β A hJ1_law hJ2_dss hJ3_scales hJ4a_eq_stable hJ4b_lemma23 hJ5_huang hJ6_display22 hJ7_thm21_bump

/-- Section 2 Step 1, Theorem 1 (standalone probability):
Let `X k : Ω k → Fin d → ℝ` (`k : ℕ`) and `X_lim : Ω_lim → Fin d → ℝ` be measurable random vectors
on probability spaces `(Ω k, P k)` and `(Ω_lim, P_lim)`. Suppose:
1. Joint characteristic functions converge pointwise:
 `∀ t : Fin d → ℝ, E_k[exp(i ∑ t_j X_k,j)] → E_lim[exp(i ∑ t_j X_lim,j)]`.
2. Every coordinate has uniform exponential moments of all real orders:
 `∀ i a, ∃ M, ∀ k, Integrable (exp(a X_k,i)) (P k) ∧ E_k[exp(a X_k,i)] ≤ M`.

Then:
- **(a) Automatic joint exponential integrability** for `X k` (uniformly) AND for the limit `X_lim`;
- **(b) Master convergence** for every continuous exponentially-bounded `g : (Fin d → ℝ) → ℂ`
 (and `g : (Fin d → ℝ) → ℝ`): integrability under `P k` and `P_lim` and `E_k[g(X_k)] → E_lim[g(X_lim)]`;
- **(c) All mixed moments converge:** `∀ m : Fin d → ℕ`, integrability and `E_k[∏ X_k,i^{m i}] → E_lim[∏ X_lim,i^{m i}]`;
- **(d) Means, covariances, and variances converge** for all `i, j : Fin d`;
- **(e) Uncentered and centered log-Laplace transforms converge** for all `t : Fin d → ℝ`
 (with strictly positive Laplace transforms under `P k` and `P_lim`). -/
theorem charFun_expMom_to_moments_var_logLaplace
    {d : ℕ}
    {Ω : ℕ → Type*} {mΩ : ∀ k, MeasurableSpace (Ω k)}
    (P : ∀ k, MeasureTheory.Measure (Ω k)) [∀ k, MeasureTheory.IsProbabilityMeasure (P k)]
    {Ω_lim : Type*} {mΩ_lim : MeasurableSpace Ω_lim}
    (P_lim : MeasureTheory.Measure Ω_lim) [MeasureTheory.IsProbabilityMeasure P_lim]
    (X : ∀ k, Ω k → Fin d → ℝ) (X_lim : Ω_lim → Fin d → ℝ)
    (hX_meas : ∀ k, AEMeasurable (X k) (P k))
    (hX_lim_meas : AEMeasurable X_lim P_lim)
    (hchar : ∀ t : Fin d → ℝ,
      Filter.Tendsto
        (fun k => ∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X k ω i : ℝ) : ℂ)) ∂(P k))
        Filter.atTop
        (nhds (∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X_lim ω i : ℝ) : ℂ)) ∂P_lim)))
    (hexp : ∀ (i : Fin d) (a : ℝ), ∃ M : ℝ, ∀ k : ℕ,
      MeasureTheory.Integrable (fun ω => Real.exp (a * X k ω i)) (P k) ∧
      ∫ ω, Real.exp (a * X k ω i) ∂(P k) ≤ M) :
    (∀ a : ℝ, 0 ≤ a → ∃ M : ℝ,
      (∀ k : ℕ,
        MeasureTheory.Integrable (fun ω => Real.exp (a * ∑ i : Fin d, |X k ω i|)) (P k) ∧
        ∫ ω, Real.exp (a * ∑ i : Fin d, |X k ω i|) ∂(P k) ≤ M) ∧
      MeasureTheory.Integrable (fun ω => Real.exp (a * ∑ i : Fin d, |X_lim ω i|)) P_lim ∧
      ∫ ω, Real.exp (a * ∑ i : Fin d, |X_lim ω i|) ∂P_lim ≤ M) ∧
    (∀ (g : (Fin d → ℝ) → ℂ) (C α : ℝ),
      Continuous g → 0 ≤ C → 0 ≤ α →
      (∀ x : Fin d → ℝ, ‖g x‖ ≤ C * Real.exp (α * ∑ i : Fin d, |x i|)) →
      (∀ k : ℕ, MeasureTheory.Integrable (fun ω => g (X k ω)) (P k)) ∧
      MeasureTheory.Integrable (fun ω => g (X_lim ω)) P_lim ∧
      Filter.Tendsto (fun k => ∫ ω, g (X k ω) ∂(P k)) Filter.atTop
        (nhds (∫ ω, g (X_lim ω) ∂P_lim))) ∧
    (∀ (g : (Fin d → ℝ) → ℝ) (C α : ℝ),
      Continuous g → 0 ≤ C → 0 ≤ α →
      (∀ x : Fin d → ℝ, |g x| ≤ C * Real.exp (α * ∑ i : Fin d, |x i|)) →
      (∀ k : ℕ, MeasureTheory.Integrable (fun ω => g (X k ω)) (P k)) ∧
      MeasureTheory.Integrable (fun ω => g (X_lim ω)) P_lim ∧
      Filter.Tendsto (fun k => ∫ ω, g (X k ω) ∂(P k)) Filter.atTop
        (nhds (∫ ω, g (X_lim ω) ∂P_lim))) ∧
    (∀ m : Fin d → ℕ,
      (∀ k : ℕ, MeasureTheory.Integrable (fun ω => ∏ i : Fin d, (X k ω i) ^ (m i)) (P k)) ∧
      MeasureTheory.Integrable (fun ω => ∏ i : Fin d, (X_lim ω i) ^ (m i)) P_lim ∧
      Filter.Tendsto
        (fun k => ∫ ω, (∏ i : Fin d, (X k ω i) ^ (m i)) ∂(P k))
        Filter.atTop
        (nhds (∫ ω, (∏ i : Fin d, (X_lim ω i) ^ (m i)) ∂P_lim))) ∧
    (∀ i j : Fin d,
      Filter.Tendsto
        (fun k =>
          (∫ ω, X k ω i * X k ω j ∂(P k)) -
            (∫ ω, X k ω i ∂(P k)) * (∫ ω, X k ω j ∂(P k)))
        Filter.atTop
        (nhds ((∫ ω, X_lim ω i * X_lim ω j ∂P_lim) -
          (∫ ω, X_lim ω i ∂P_lim) * (∫ ω, X_lim ω j ∂P_lim))) ∧
      Filter.Tendsto
        (fun k => ∫ ω, (X k ω i - ∫ ω', X k ω' i ∂(P k)) ^ 2 ∂(P k))
        Filter.atTop
        (nhds (∫ ω, (X_lim ω i - ∫ ω', X_lim ω' i ∂P_lim) ^ 2 ∂P_lim))) ∧
    (∀ t : Fin d → ℝ,
      (∀ k : ℕ, 0 < ∫ ω, Real.exp (∑ i : Fin d, t i * X k ω i) ∂(P k)) ∧
      0 < ∫ ω, Real.exp (∑ i : Fin d, t i * X_lim ω i) ∂P_lim ∧
      Filter.Tendsto
        (fun k => Real.log (∫ ω, Real.exp (∑ i : Fin d, t i * X k ω i) ∂(P k)))
        Filter.atTop
        (nhds (Real.log (∫ ω, Real.exp (∑ i : Fin d, t i * X_lim ω i) ∂P_lim))) ∧
      Filter.Tendsto
        (fun k => Real.log (∫ ω,
          Real.exp (∑ i : Fin d, t i * (X k ω i - ∫ ω', X k ω' i ∂(P k))) ∂(P k)))
        Filter.atTop
        (nhds (Real.log (∫ ω,
          Real.exp (∑ i : Fin d, t i * (X_lim ω i - ∫ ω', X_lim ω' i ∂P_lim)) ∂P_lim)))) :=
  Proofs.charFun_expMom_to_moments_var_logLaplace_proof P P_lim X X_lim hX_meas hX_lim_meas hchar hexp

/-- Section 2 Step 1, Theorem 2 (standalone probability — exponentially tilted laws with `u_k → u`):
For real random pairs `(Y k : Ω k → Fin d → ℝ, Z k : Ω k → ℝ)` converging in joint characteristic
function to `(Y_lim, Z_lim)` with uniform exponential moments of every real order, and ANY real
sequence `u : ℕ → ℝ` converging to `u_lim : ℝ`:
- **(a) Normalizing constants** `N_k := E_k[exp(u_k Z_k)] > 0` converge to `N_lim := E_lim[exp(u_lim Z_lim)] > 0`;
- **(b) Tilted expectations** of every continuous exponentially-bounded `g : (Fin d → ℝ) → ℂ`
 (and `g : (Fin d → ℝ) → ℝ`) converge:
 `E_k[exp(u_k Z_k) g(Y_k)] / E_k[exp(u_k Z_k)] → E_lim[exp(u_lim Z_lim) g(Y_lim)] / E_lim[exp(u_lim Z_lim)]`;
- **(c) Tilted joint characteristic functions converge** (supplying `cutoff_R_tendsto`, P263–270);
- **(d) Tilted mixed moments converge** for all `m : Fin d → ℕ`. -/
theorem charFun_expMom_tilted_law_tendsto
    {d : ℕ}
    {Ω : ℕ → Type*} {mΩ : ∀ k, MeasurableSpace (Ω k)}
    (P : ∀ k, MeasureTheory.Measure (Ω k)) [∀ k, MeasureTheory.IsProbabilityMeasure (P k)]
    {Ω_lim : Type*} {mΩ_lim : MeasurableSpace Ω_lim}
    (P_lim : MeasureTheory.Measure Ω_lim) [MeasureTheory.IsProbabilityMeasure P_lim]
    (Y : ∀ k, Ω k → Fin d → ℝ) (Z : ∀ k, Ω k → ℝ)
    (Y_lim : Ω_lim → Fin d → ℝ) (Z_lim : Ω_lim → ℝ)
    (hY_meas : ∀ k, AEMeasurable (Y k) (P k))
    (hZ_meas : ∀ k, AEMeasurable (Z k) (P k))
    (hY_lim_meas : AEMeasurable Y_lim P_lim)
    (hZ_lim_meas : AEMeasurable Z_lim P_lim)
    (hchar : ∀ (t : Fin d → ℝ) (s : ℝ),
      Filter.Tendsto
        (fun k => ∫ ω, Complex.exp (Complex.I *
          ((s * Z k ω + ∑ i : Fin d, t i * Y k ω i : ℝ) : ℂ)) ∂(P k))
        Filter.atTop
        (nhds (∫ ω, Complex.exp (Complex.I *
          ((s * Z_lim ω + ∑ i : Fin d, t i * Y_lim ω i : ℝ) : ℂ)) ∂P_lim)))
    (hexpY : ∀ (i : Fin d) (a : ℝ), ∃ M : ℝ, ∀ k : ℕ,
      MeasureTheory.Integrable (fun ω => Real.exp (a * Y k ω i)) (P k) ∧
      ∫ ω, Real.exp (a * Y k ω i) ∂(P k) ≤ M)
    (hexpZ : ∀ a : ℝ, ∃ M : ℝ, ∀ k : ℕ,
      MeasureTheory.Integrable (fun ω => Real.exp (a * Z k ω)) (P k) ∧
      ∫ ω, Real.exp (a * Z k ω) ∂(P k) ≤ M)
    (u : ℕ → ℝ) (u_lim : ℝ) (hu : Filter.Tendsto u Filter.atTop (nhds u_lim)) :
    let normK : ℕ → ℝ := fun k => ∫ ω, Real.exp (u k * Z k ω) ∂(P k)
    let normLim : ℝ := ∫ ω, Real.exp (u_lim * Z_lim ω) ∂P_lim
    ((∀ k : ℕ, MeasureTheory.Integrable (fun ω => Real.exp (u k * Z k ω)) (P k) ∧ 0 < normK k) ∧
      MeasureTheory.Integrable (fun ω => Real.exp (u_lim * Z_lim ω)) P_lim ∧
      0 < normLim ∧
      Filter.Tendsto normK Filter.atTop (nhds normLim)) ∧
    (∀ (g : (Fin d → ℝ) → ℂ) (C α : ℝ),
      Continuous g → 0 ≤ C → 0 ≤ α →
      (∀ x : Fin d → ℝ, ‖g x‖ ≤ C * Real.exp (α * ∑ i : Fin d, |x i|)) →
      (∀ k : ℕ, MeasureTheory.Integrable (fun ω => (Real.exp (u k * Z k ω) : ℂ) * g (Y k ω)) (P k)) ∧
      MeasureTheory.Integrable (fun ω => (Real.exp (u_lim * Z_lim ω) : ℂ) * g (Y_lim ω)) P_lim ∧
      Filter.Tendsto
        (fun k => (∫ ω, (Real.exp (u k * Z k ω) : ℂ) * g (Y k ω) ∂(P k)) / (normK k : ℂ))
        Filter.atTop
        (nhds ((∫ ω, (Real.exp (u_lim * Z_lim ω) : ℂ) * g (Y_lim ω) ∂P_lim) / (normLim : ℂ)))) ∧
    (∀ (g : (Fin d → ℝ) → ℝ) (C α : ℝ),
      Continuous g → 0 ≤ C → 0 ≤ α →
      (∀ x : Fin d → ℝ, |g x| ≤ C * Real.exp (α * ∑ i : Fin d, |x i|)) →
      (∀ k : ℕ, MeasureTheory.Integrable (fun ω => Real.exp (u k * Z k ω) * g (Y k ω)) (P k)) ∧
      MeasureTheory.Integrable (fun ω => Real.exp (u_lim * Z_lim ω) * g (Y_lim ω)) P_lim ∧
      Filter.Tendsto
        (fun k => (∫ ω, Real.exp (u k * Z k ω) * g (Y k ω) ∂(P k)) / normK k)
        Filter.atTop
        (nhds ((∫ ω, Real.exp (u_lim * Z_lim ω) * g (Y_lim ω) ∂P_lim) / normLim))) ∧
    (∀ t : Fin d → ℝ,
      Filter.Tendsto
        (fun k =>
          (∫ ω, (Real.exp (u k * Z k ω) : ℂ) *
            Complex.exp (Complex.I * ((∑ i : Fin d, t i * Y k ω i : ℝ) : ℂ)) ∂(P k)) / (normK k : ℂ))
        Filter.atTop
        (nhds
          ((∫ ω, (Real.exp (u_lim * Z_lim ω) : ℂ) *
            Complex.exp (Complex.I * ((∑ i : Fin d, t i * Y_lim ω i : ℝ) : ℂ)) ∂P_lim) / (normLim : ℂ)))) ∧
    (∀ m : Fin d → ℕ,
      Filter.Tendsto
        (fun k =>
          (∫ ω, Real.exp (u k * Z k ω) * (∏ i : Fin d, (Y k ω i) ^ (m i)) ∂(P k)) / normK k)
        Filter.atTop
        (nhds
          ((∫ ω, Real.exp (u_lim * Z_lim ω) * (∏ i : Fin d, (Y_lim ω i) ^ (m i)) ∂P_lim) / normLim))) :=
  Proofs.charFun_expMom_tilted_law_tendsto_proof P P_lim Y Z Y_lim Z_lim hY_meas hZ_meas hY_lim_meas hZ_lim_meas hchar hexpY hexpZ u u_lim hu

/-- Section 2 Step 1b (concrete a.s. `ℝ`-linear random-field connector). -/
theorem sec2_random_field_charFun_expMom_connector
    {Test : Type*} [AddCommGroup Test] [Module ℝ Test]
    {Ω : ℕ → Type*} {mΩ : ∀ k, MeasurableSpace (Ω k)}
    (P : ∀ k, MeasureTheory.Measure (Ω k)) [∀ k, MeasureTheory.IsProbabilityMeasure (P k)]
    {Ω_lim : Type*} {mΩ_lim : MeasurableSpace Ω_lim}
    (P_lim : MeasureTheory.Measure Ω_lim) [MeasureTheory.IsProbabilityMeasure P_lim]
    (X : ∀ k, Test → Ω k → ℝ) (X_lim : Test → Ω_lim → ℝ)
    (hX_meas : ∀ k f, AEMeasurable (X k f) (P k))
    (hX_lim_meas : ∀ f, AEMeasurable (X_lim f) P_lim)
    (hX_zero : ∀ k, X k 0 =ᵐ[P k] 0)
    (hX_add : ∀ k f g, X k (f + g) =ᵐ[P k] fun ω => X k f ω + X k g ω)
    (hX_smul : ∀ k (a : ℝ) f, X k (a • f) =ᵐ[P k] fun ω => a * X k f ω)
    (hX_lim_zero : X_lim 0 =ᵐ[P_lim] 0)
    (hX_lim_add : ∀ f g, X_lim (f + g) =ᵐ[P_lim] fun ω => X_lim f ω + X_lim g ω)
    (hX_lim_smul : ∀ (a : ℝ) f, X_lim (a • f) =ᵐ[P_lim] fun ω => a * X_lim f ω)
    (hchar1 : ∀ f : Test,
      Filter.Tendsto
        (fun k => ∫ ω, Complex.exp (Complex.I * (X k f ω : ℂ)) ∂(P k))
        Filter.atTop
        (nhds (∫ ω, Complex.exp (Complex.I * (X_lim f ω : ℂ)) ∂P_lim)))
    (hexp1 : ∀ f : Test, ∃ M : ℝ, ∀ k : ℕ,
      MeasureTheory.Integrable (fun ω => Real.exp (X k f ω)) (P k) ∧
      ∫ ω, Real.exp (X k f ω) ∂(P k) ≤ M) :
    (∀ (d : ℕ) (fs : Fin d → Test) (t : Fin d → ℝ),
      Filter.Tendsto
        (fun k => ∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X k (fs i) ω : ℝ) : ℂ)) ∂(P k))
        Filter.atTop
        (nhds (∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X_lim (fs i) ω : ℝ) : ℂ)) ∂P_lim))) ∧
    (∀ (j : ℕ) (fs : Fin j → Test),
      (∀ k : ℕ, MeasureTheory.Integrable (fun ω => ∏ i : Fin j, X k (fs i) ω) (P k)) ∧
      MeasureTheory.Integrable (fun ω => ∏ i : Fin j, X_lim (fs i) ω) P_lim ∧
      Filter.Tendsto
        (fun k => ∫ ω, (∏ i : Fin j, X k (fs i) ω) ∂(P k))
        Filter.atTop
        (nhds (∫ ω, (∏ i : Fin j, X_lim (fs i) ω) ∂P_lim))) ∧
    (∀ f g : Test,
      Filter.Tendsto
        (fun k =>
          (∫ ω, X k f ω * X k g ω ∂(P k)) -
            (∫ ω, X k f ω ∂(P k)) * (∫ ω, X k g ω ∂(P k)))
        Filter.atTop
        (nhds ((∫ ω, X_lim f ω * X_lim g ω ∂P_lim) -
          (∫ ω, X_lim f ω ∂P_lim) * (∫ ω, X_lim g ω ∂P_lim))) ∧
      Filter.Tendsto
        (fun k => ∫ ω, (X k f ω - ∫ ω', X k f ω' ∂(P k)) ^ 2 ∂(P k))
        Filter.atTop
        (nhds (∫ ω, (X_lim f ω - ∫ ω', X_lim f ω' ∂P_lim) ^ 2 ∂P_lim))) ∧
    (∀ f : Test,
      (∀ k : ℕ, 0 < ∫ ω, Real.exp (X k f ω) ∂(P k)) ∧
      0 < ∫ ω, Real.exp (X_lim f ω) ∂P_lim ∧
      Filter.Tendsto
        (fun k => Real.log (∫ ω, Real.exp (X k f ω) ∂(P k)))
        Filter.atTop
        (nhds (Real.log (∫ ω, Real.exp (X_lim f ω) ∂P_lim))) ∧
      Filter.Tendsto
        (fun k => Real.log (∫ ω, Real.exp (X k f ω - ∫ ω', X k f ω' ∂(P k)) ∂(P k)))
        Filter.atTop
        (nhds (Real.log (∫ ω, Real.exp (X_lim f ω - ∫ ω', X_lim f ω' ∂P_lim) ∂P_lim)))) ∧
    (∀ (f η : Test) (u : ℕ → ℝ) (u_lim : ℝ),
      Filter.Tendsto u Filter.atTop (nhds u_lim) →
      (∀ k : ℕ, 0 < ∫ ω, Real.exp (u k * X k η ω) ∂(P k)) ∧
      0 < ∫ ω, Real.exp (u_lim * X_lim η ω) ∂P_lim ∧
      Filter.Tendsto
        (fun k =>
          (∫ ω, (Real.exp (u k * X k η ω) : ℂ) * Complex.exp (Complex.I * (X k f ω : ℂ)) ∂(P k)) /
            ((∫ ω, Real.exp (u k * X k η ω) ∂(P k) : ℝ) : ℂ))
        Filter.atTop
        (nhds
          ((∫ ω, (Real.exp (u_lim * X_lim η ω) : ℂ) * Complex.exp (Complex.I * (X_lim f ω : ℂ)) ∂P_lim) /
            ((∫ ω, Real.exp (u_lim * X_lim η ω) ∂P_lim : ℝ) : ℂ)))) :=
  Proofs.sec2_random_field_charFun_expMom_connector_proof P P_lim X X_lim hX_meas hX_lim_meas hX_zero hX_add hX_smul hX_lim_zero hX_lim_add hX_lim_smul hchar1 hexp1

/-- Section 2 Step 2a (P317–324, finite ferromagnetic Ising Lipschitz-cylinder covariance bound). -/
theorem finite_ising_lipschitz_cylinder_cov_le_linear_majorant
    {V : Type*} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) :
    (∀ (F G : SpinConfig V → ℝ) (a b : V → ℝ),
      (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
      (∀ i σ, |F (Function.update σ i true) - F (Function.update σ i false)| ≤ 2 * a i) →
      (∀ j σ, |G (Function.update σ j true) - G (Function.update σ j false)| ≤ 2 * b j) →
      |M.cov F G| ≤
        ∑ i : V, ∑ j : V, a i * b j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j))) ∧
    (∀ {r s : ℕ} (φ : (Fin r → ℝ) → ℝ) (ψ : (Fin s → ℝ) → ℝ)
      (L : Fin r → ℝ) (K : Fin s → ℝ)
      (c : Fin r → V → ℝ) (d : Fin s → V → ℝ),
      (∀ m, 0 ≤ L m) → (∀ n, 0 ≤ K n) →
      (∀ x y : Fin r → ℝ, |φ x - φ y| ≤ ∑ m : Fin r, L m * |x m - y m|) →
      (∀ x y : Fin s → ℝ, |ψ x - ψ y| ≤ ∑ n : Fin s, K n * |x n - y n|) →
      let F : SpinConfig V → ℝ := fun σ => φ (fun m => ∑ i : V, c m i * spinVal (σ i))
      let G : SpinConfig V → ℝ := fun σ => ψ (fun n => ∑ j : V, d n j * spinVal (σ j))
      let a : V → ℝ := fun i => ∑ m : Fin r, L m * |c m i|
      let b : V → ℝ := fun j => ∑ n : Fin s, K n * |d n j|
      |M.cov F G| ≤
        ∑ i : V, ∑ j : V, a i * b j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j))) ∧
    (∀ (F G : SpinConfig V → ℝ) (a b w_a w_b : V → ℝ),
      (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
      (∀ i, a i ≤ w_a i) → (∀ j, b j ≤ w_b j) →
      (∀ i σ, |F (Function.update σ i true) - F (Function.update σ i false)| ≤ 2 * a i) →
      (∀ j σ, |G (Function.update σ j true) - G (Function.update σ j false)| ≤ 2 * b j) →
      |M.cov F G| ≤
        M.cov (fun σ => ∑ i : V, w_a i * spinVal (σ i))
              (fun σ => ∑ j : V, w_b j * spinVal (σ j))) :=
  Proofs.finite_ising_lipschitz_cylinder_cov_le_linear_majorant_proof M

/-- Section 2 Step 2b (P307–316, P326–339, reflection-positive semigroup block on `(Ω, P)`). -/
theorem reflection_positive_semigroup_block_and_sharp_decay
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (ϑ : Ω → Ω) (τ : ℝ → Ω → Ω)
    (hϑ_mp : MeasureTheory.MeasurePreserving ϑ P P)
    (hτ_mp : ∀ t : ℝ, MeasureTheory.MeasurePreserving (τ t) P P)
    (hϑ_inv : ∀ ω, ϑ (ϑ ω) = ω)
    (hτ_zero : ∀ ω, τ 0 ω = ω)
    (hτ_add : ∀ s t ω, τ (s + t) ω = τ s (τ t ω))
    (hϑτ : ∀ t ω, ϑ (τ t ω) = τ (-t) (ϑ ω))
    (𝒜 : Set (Ω → ℂ))
    (h𝒜_L2 : ∀ F ∈ 𝒜, MeasureTheory.MemLp F 2 P)
    (h𝒜_one : (fun _ : Ω => (1 : ℂ)) ∈ 𝒜)
    (h𝒜_add : ∀ F ∈ 𝒜, ∀ G ∈ 𝒜, (fun ω => F ω + G ω) ∈ 𝒜)
    (h𝒜_smul : ∀ (c : ℂ), ∀ F ∈ 𝒜, (fun ω => c * F ω) ∈ 𝒜)
    (h𝒜_shift : ∀ t : ℝ, 0 ≤ t → ∀ F ∈ 𝒜, (fun ω => F (τ t ω)) ∈ 𝒜)
    (hRP : ∀ F ∈ 𝒜,
      (∫ ω, star (F (ϑ ω)) * F ω ∂P).im = 0 ∧
      0 ≤ (∫ ω, star (F (ϑ ω)) * F ω ∂P).re) :
    let B : (Ω → ℂ) → (Ω → ℂ) → ℂ := fun F G => ∫ ω, star (F (ϑ ω)) * G ω ∂P
    let T : ℝ → (Ω → ℂ) → (Ω → ℂ) := fun t F ω => F (τ t ω)
    let pair : ℝ → (Ω → ℂ) → (Ω → ℂ) → ℝ := fun t F G => (B F (T t G)).re
    let centeredPart : (Ω → ℂ) → (Ω → ℂ) := fun F ω => F ω - ∫ ω', F ω' ∂P
    ((∀ t : ℝ, 0 ≤ t → ∀ F ∈ 𝒜, ∀ G ∈ 𝒜, B (T t F) G = B F (T t G)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ F ∈ 𝒜, 0 ≤ pair t F F)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ F ∈ 𝒜, (pair t F F) ^ 2 ≤ pair 0 F F * pair (2 * t) F F) ∧
    (∀ F ∈ 𝒜, ∀ t : ℝ, 0 ≤ t →
      pair t F F ≤ pair 0 F F ∧ pair t F F ≤ ∫ ω, ‖F ω‖ ^ 2 ∂P) ∧
    (∀ F ∈ 𝒜, centeredPart F ∈ 𝒜 ∧ (∫ ω, centeredPart F ω ∂P) = 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        pair t (centeredPart F) (centeredPart F) = pair t F F - ‖∫ ω, F ω ∂P‖ ^ 2) ∧
    (∀ (r : ℝ), 0 ≤ r → ∀ (Cyl₀ : Set (Ω → ℂ)), Cyl₀ ⊆ 𝒜 →
      (∀ w ∈ Cyl₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t w w ≤ C * Real.exp (-r * t)) →
      ∀ v ∈ 𝒜,
        (∀ ε : ℝ, 0 < ε → ∃ w ∈ Cyl₀, pair 0 (fun ω => v ω - w ω) (fun ω => v ω - w ω) < ε) →
        ∀ t : ℝ, 0 ≤ t → pair t v v ≤ pair 0 v v * Real.exp (-r * t)) :=
  Proofs.reflection_positive_semigroup_block_and_sharp_decay_proof P ϑ τ hϑ_mp hτ_mp hϑ_inv hτ_zero hτ_add hϑτ 𝒜 h𝒜_L2 h𝒜_one h𝒜_add h𝒜_smul h𝒜_shift hRP

/-- Section 2 Step 2c (P323–337):
- `(a)` If the covariances of the real part and of the imaginary part of `F` at all times `t ≥ 0` are
 bounded in absolute value by those of a real `W`, the reflection pairing of the centered `F` is at
 most twice the pairing of the centered `W` (`cyl_dominated_by_linear`);
- `(b)` Separated-support lattice `(2.2)` exponential decay for real separation `D ≥ R` (no
 short-distance `C_0 * A_R` cap needed; applies directly to real `t ≥ 1` with `D = t * R`). -/
theorem sec2_reflection_cyl_domination_and_lattice_linear_exp_decay
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (ϑ : Ω → Ω) (τ : ℝ → Ω → Ω)
    (hϑ_mp : MeasureTheory.MeasurePreserving ϑ P P)
    (hτ_mp : ∀ t : ℝ, MeasureTheory.MeasurePreserving (τ t) P P) :
    (∀ (F : Ω → ℂ) (W : Ω → ℝ),
      MeasureTheory.MemLp F 2 P → MeasureTheory.MemLp W 2 P →
      let F0 : Ω → ℂ := fun ω => F ω - ∫ ω', F ω' ∂P
      let W0 : Ω → ℂ := fun ω => ((W ω - ∫ ω', W ω' ∂P : ℝ) : ℂ)
      let covR : (Ω → ℝ) → (Ω → ℝ) → ℝ := fun f g =>
        (∫ ω, f ω * g ω ∂P) - (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P)
      (∀ t : ℝ, 0 ≤ t →
        |covR (fun ω => (F (ϑ ω)).re) (fun ω => (F (τ t ω)).re)| ≤
          covR (fun ω => W (ϑ ω)) (fun ω => W (τ t ω)) ∧
        |covR (fun ω => (F (ϑ ω)).im) (fun ω => (F (τ t ω)).im)| ≤
          covR (fun ω => W (ϑ ω)) (fun ω => W (τ t ω))) →
      ∀ t : ℝ, 0 ≤ t →
        (∫ ω, star (F0 (ϑ ω)) * F0 (τ t ω) ∂P).re ≤
          2 * (∫ ω, star (W0 (ϑ ω)) * W0 (τ t ω) ∂P).re) ∧
    (∀ (R : ℕ), 1 ≤ R → ∀ (A_R C_cov c_lat D : ℝ),
      0 ≤ A_R → 0 ≤ C_cov → 0 ≤ c_lat → (R : ℝ) ≤ D →
      ∀ (covSpin : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ),
        (∀ x y, (R : ℝ) ≤ |((y.2.2 - x.2.2 : ℤ) : ℝ)| →
          covSpin x y ≤ C_cov * A_R * Real.exp (-c_lat * |((y.2.2 - x.2.2 : ℤ) : ℝ)| / (R : ℝ))) →
        ∀ (S_a S_b : Finset (ℤ × ℤ × ℤ)) (a b : (ℤ × ℤ × ℤ) → ℝ),
          (∀ i ∈ S_a, 0 ≤ a i) →
          (∀ j ∈ S_b, 0 ≤ b j) →
          (∀ i ∈ S_a, ∀ j ∈ S_b, D ≤ ((j.2.2 - i.2.2 : ℤ) : ℝ)) →
          ∑ i ∈ S_a, ∑ j ∈ S_b, a i * b j * covSpin i j ≤
            C_cov * A_R * Real.exp (-c_lat * D / (R : ℝ)) *
              (∑ i ∈ S_a, a i) * (∑ j ∈ S_b, b j)) :=
  Proofs.sec2_reflection_cyl_domination_and_lattice_linear_exp_decay_proof P ϑ τ hϑ_mp hτ_mp

theorem sec2_free_cube_plane_reflection_positivity (N : ℕ) :
    let V := Fin (2 * N + 1) × Fin (2 * N + 1) × Fin (2 * N + 1)
    let θ : V → V := fun u => (u.1, u.2.1, Fin.rev u.2.2)
    let ϑ : SpinConfig V → SpinConfig V := fun σ u => σ (θ u)
    let P₀ : Finset V := Finset.univ.filter (fun u => u.2.2.1 = N)
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    (∀ (M : FiniteIsingModel V),
      (∀ u v : V, M.J (θ u) (θ v) = M.J u v) →
      (∀ u : V, M.h (θ u) = M.h u) →
      (∀ u v : V, N < u.2.2.1 → v.2.2.1 < N → M.J u v = 0) →
      let p_plane : SpinConfig P₀ → ℝ := fun τ => ∑ σ ∈ pinConfigs P₀ τ, M.prob σ
      let condE_C : SpinConfig P₀ → (SpinConfig V → ℂ) → ℂ := fun τ G =>
        (∑ σ ∈ pinConfigs P₀ τ, (M.weight σ : ℂ) * G σ) /
          ((∑ σ ∈ pinConfigs P₀ τ, M.weight σ : ℝ) : ℂ)
      ((∀ σ, M.hamiltonian (ϑ σ) = M.hamiltonian σ) ∧
        (∀ σ, M.prob (ϑ σ) = M.prob σ) ∧
        (∀ τ : SpinConfig P₀, 0 < p_plane τ) ∧
        (∑ τ : SpinConfig P₀, p_plane τ) = 1) ∧
      (∀ G H : SpinConfig V → ℂ,
        (∑ σ : SpinConfig V, (M.prob σ : ℂ) * star (G (ϑ σ)) * H σ) =
          star (∑ σ : SpinConfig V, (M.prob σ : ℂ) * star (H (ϑ σ)) * G σ)) ∧
      (∀ G : SpinConfig V → ℂ,
        (∀ σ σ' : SpinConfig V, (∀ u : V, N < u.2.2.1 → σ u = σ' u) → G σ = G σ') →
        (∑ σ : SpinConfig V, (M.prob σ : ℂ) * star (G (ϑ σ)) * G σ) =
          (∑ τ : SpinConfig P₀, (p_plane τ : ℂ) * ((‖condE_C τ G‖ ^ 2 : ℝ) : ℂ)) ∧
        (∑ σ : SpinConfig V, (M.prob σ : ℂ) * star (G (ϑ σ)) * G σ).im = 0 ∧
        0 ≤ (∑ σ : SpinConfig V, (M.prob σ : ℂ) * star (G (ϑ σ)) * G σ).re) ∧
      (∀ f : SpinConfig V → ℝ,
        (∀ σ σ' : SpinConfig V, (∀ u : V, N < u.2.2.1 → σ u = σ' u) → f σ = f σ') →
        M.expect (fun σ => f (ϑ σ) * f σ) =
          ∑ τ : SpinConfig P₀, p_plane τ * (M.condExpect P₀ τ f) ^ 2 ∧
        0 ≤ M.expect (fun σ => f (ϑ σ) * f σ))) ∧
    (∀ (β h : ℝ), 0 ≤ β →
      ∃ M_free : FiniteIsingModel V,
        (∀ u v : V, M_free.J u v =
          if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
          then β else 0) ∧
        (∀ u : V, M_free.h u = h) ∧
        (∀ u v : V, M_free.J (θ u) (θ v) = M_free.J u v) ∧
        (∀ u : V, M_free.h (θ u) = M_free.h u) ∧
        (∀ u v : V, N < u.2.2.1 → v.2.2.1 < N → M_free.J u v = 0)) :=
  Proofs.sec2_free_cube_plane_reflection_positivity_proof N

set_option linter.unusedVariables false in
theorem sec2_concrete_reflection_block_and_helper10_from_K1_to_K5
    {mΩ : MeasurableSpace (((ℝ × ℝ × ℝ) → ℝ) → ℝ)}
    (P : MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ))
    [MeasureTheory.IsProbabilityMeasure P]
    {Ω_k : ℕ → Type} {mΩ_k : ∀ k, MeasurableSpace (Ω_k k)}
    (P_k : ∀ k, MeasureTheory.Measure (Ω_k k))
    [∀ k, MeasureTheory.IsProbabilityMeasure (P_k k)]
    (R : ℕ → ℕ) (hR : ∀ k, 1 ≤ R k)
    (S_norm : ℕ → ℝ) (hS_pos : ∀ k, 0 < S_norm k)
    (X_k : ∀ k, ((ℝ × ℝ × ℝ) → ℝ) → Ω_k k → ℝ)
    (M_cube : ∀ k n : ℕ,
      FiniteIsingModel (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)))
    (covSpin : ℕ → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ) :
    -- Concrete model primitives
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
     let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
     let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
     let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
     let eucNorm : (ℝ × ℝ × ℝ) → ℝ := fun x =>
      Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
     let matApply : Matrix (Fin 3) (Fin 3) ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun O x =>
      (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2,
       O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
       O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)
     let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
     let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
     let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
     let coord : ∀ n : ℕ, (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) → ℤ × ℤ × ℤ :=
      fun n u => ((u.1.1 : ℤ) - (n : ℤ), (u.2.1.1 : ℤ) - (n : ℤ), (u.2.2.1 : ℤ) - (n : ℤ))
     let scaledCoord : ∀ k n : ℕ,
      (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) → ℝ × ℝ × ℝ := fun k n u =>
      (((coord n u).1 : ℝ) / (R k : ℝ),
       ((coord n u).2.1 : ℝ) / (R k : ℝ),
       ((coord n u).2.2 : ℝ) / (R k : ℝ))
     let X_cube : ∀ k n : ℕ, ((ℝ × ℝ × ℝ) → ℝ) →
      SpinConfig (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) → ℝ :=
      fun k n f σ => (S_norm k)⁻¹ * ∑ u, f (scaledCoord k n u) * spinVal (σ u)
     let siteSpin : ∀ n : ℕ, (ℤ × ℤ × ℤ) →
      SpinConfig (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) → ℝ :=
      fun n i σ => ∑ u, if coord n u = i then spinVal (σ u) else 0
     let covP : ((ℝ × ℝ × ℝ) → ℝ) → ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun f g =>
      (∫ ω, ω f * ω g ∂P) - (∫ ω, ω f ∂P) * (∫ ω, ω g ∂P)
     let covPk : ∀ k, ((ℝ × ℝ × ℝ) → ℝ) → ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun k f g =>
      (∫ ω, X_k k f ω * X_k k g ω ∂(P_k k)) -
        (∫ ω, X_k k f ω ∂(P_k k)) * (∫ ω, X_k k g ω ∂(P_k k))
     let box : ℕ → Finset (ℤ × ℤ × ℤ) := fun L =>
      Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ
        Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ
        Finset.Icc (-(L : ℤ)) (L : ℤ)
     -- (K1) Free-cube reflection-symmetry, plane-separation, and n -> ∞ exhaustion to P_k & covSpin
     (∀ k n : ℕ,
       let θ_n : (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) →
         (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) :=
         fun u => (u.1, u.2.1, Fin.rev u.2.2)
       (∀ u v, (M_cube k n).J (θ_n u) (θ_n v) = (M_cube k n).J u v) ∧
       (∀ u, (M_cube k n).h (θ_n u) = (M_cube k n).h u) ∧
       (∀ u v, n < u.2.2.1 → v.2.2.1 < n → (M_cube k n).J u v = 0)) →
     (∀ k f, IsTest f → AEMeasurable (X_k k f) (P_k k)) →
     (∀ f, IsTest f → AEMeasurable (fun ω : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) => ω f) P) →
     (∀ (k d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
       ∀ H : (Fin d → ℝ) → ℂ, Continuous H →
         Filter.Tendsto
           (fun n => ∑ σ, ((M_cube k n).prob σ : ℂ) * H (fun l => X_cube k n (g l) σ))
           Filter.atTop
           (nhds (∫ ω, H (fun l => X_k k (g l) ω) ∂(P_k k)))) →
     (∀ k (i j : ℤ × ℤ × ℤ),
       Filter.Tendsto
         (fun n => (M_cube k n).cov (siteSpin n i) (siteSpin n j))
         Filter.atTop
         (nhds (covSpin k i j))) →
     -- (K2) Joint charFun convergence + uniform exponential moments of all real orders
     (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
       ∀ t : Fin d → ℝ,
         Filter.Tendsto
           (fun k => ∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_k k (g l) ω : ℝ) : ℂ)) ∂(P_k k))
           Filter.atTop
           (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) →
     (∀ g, IsTest g → ∀ a : ℝ, ∃ M : ℝ, ∀ k : ℕ,
       MeasureTheory.Integrable (fun ω => Real.exp (a * X_k k g ω)) (P_k k) ∧
       ∫ ω, Real.exp (a * X_k k g ω) ∂(P_k k) ≤ M) →
     -- (K3) Uniform lattice-mesh second-moment bound
     (∃ C_K3 : ℝ, 0 ≤ C_K3 ∧ ∀ (k B : ℕ) (g : (ℝ × ℝ × ℝ) → ℝ),
       IsTest g →
       (∀ y : ℝ × ℝ × ℝ, g y ≠ 0 → |y.1| ≤ (B : ℝ) ∧ |y.2.1| ≤ (B : ℝ) ∧ |y.2.2| ≤ (B : ℝ)) →
       ∫ ω, (X_k k g ω) ^ 2 ∂(P_k k) ≤
         C_K3 * ((((R k : ℝ) ^ 3)⁻¹ *
             ∑ i ∈ box (B * R k),
               (g ((i.1 : ℝ) / (R k : ℝ), (i.2.1 : ℝ) / (R k : ℝ), (i.2.2 : ℝ) / (R k : ℝ))) ^ 2) +
           ((((R k : ℝ) ^ 3)⁻¹ *
             ∑ i ∈ box (B * R k),
               |g ((i.1 : ℝ) / (R k : ℝ), (i.2.1 : ℝ) / (R k : ℝ), (i.2.2 : ℝ) / (R k : ℝ))|) ^ 2))) →
     -- (K4) Display (2.2) long-distance spin-covariance decay + scaling bound A_R R^6 ≤ C S^2
     (∃ (C_cov c_lat C_scale : ℝ) (A_R : ℕ → ℝ),
       0 ≤ C_cov ∧ 0 < c_lat ∧ 0 ≤ C_scale ∧
       (∀ k, 0 ≤ A_R k ∧ A_R k * (R k : ℝ) ^ 6 ≤ C_scale * (S_norm k) ^ 2) ∧
       (∀ k (i j : ℤ × ℤ × ℤ),
         (R k : ℝ) ≤ |((j.2.2 - i.2.2 : ℤ) : ℝ)| →
         covSpin k i j ≤
           C_cov * A_R k * Real.exp (-c_lat * |((j.2.2 - i.2.2 : ℤ) : ℝ)| / (R k : ℝ)))) →
     -- (K5) Reflection + 3D translation invariance of P, SO(3) invariance of Cov_P, nondegeneracy
     MeasureTheory.MeasurePreserving ϑ P P →
     (∀ a : ℝ × ℝ × ℝ, MeasureTheory.MeasurePreserving (transΩ a) P P) →
     (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 →
       ∀ f g, IsTest f → IsTest g →
         covP (fun x => f (matApply O x)) (fun x => g (matApply O x)) = covP f g) →
     (∃ w₀ : (ℝ × ℝ × ℝ) → ℝ, IsPosTest w₀ ∧ 0 < covP (fun x => w₀ (refl3 x)) w₀) →
     -- Concrete complex Lipschitz cylinder class 𝒜_cyl
     let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
        (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
        (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
        ∀ ω, G ω = F (fun l => ω (f l))}
     let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
     ∃ (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
       (_ : CompleteSpace H_OS)
       (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
       (S : ℝ → (H_OS →L[ℝ] H_OS))
       (m : ℝ),
       let oneVec : H_OS := ι (fun _ => (1 : ℂ))
       let iVec : H_OS := ι (fun _ => Complex.I)
       let Centered : Set H_OS :=
        {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
       let R_centered : Set ℝ :=
        {r : ℝ | ∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t → ‖S t v‖ ≤ Real.exp (-r * t) * ‖v‖}
       let R_linear : Set ℝ :=
        {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
          ‖S t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
       -- (1) Concrete OS–GNS Hilbert space, density (incl. bounded cylinders), and semigroup
       (closure (ι '' 𝒜_cyl) = Set.univ ∧
        closure (ι '' {G ∈ 𝒜_cyl | ∃ M : ℝ, ∀ ω, ‖G ω‖ ≤ M}) = Set.univ ∧
        ι (fun _ => (0 : ℂ)) = 0 ∧
        (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl, ι (fun ω => G ω + H ω) = ι G + ι H) ∧
        (∀ (c : ℝ), ∀ G ∈ 𝒜_cyl, ι (fun ω => (c : ℂ) * G ω) = c • ι G) ∧
        (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
          @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S t (ι G) = ι (fun ω => G (τ t ω))) ∧
        S 0 = ContinuousLinearMap.id ℝ H_OS ∧
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S t u) v = @inner ℝ H_OS _ u (S t v)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S t u‖ ≤ ‖u‖) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S t u)) ∧
        (∀ u : H_OS, ContinuousOn (fun t : ℝ => S t u) (Set.Ici 0))) ∧
       -- (2) Conclusions (i)–(iv): sharp mass gap 0 < m < ∞, attainment, uniqueness of vac, linear equality
       (0 < m ∧ BddAbove R_centered ∧ m = sSup R_centered ∧
        (∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t →
          ‖S t v‖ ≤ Real.exp (-m * t) * ‖v‖ ∧
          @inner ℝ H_OS _ v (S t v) ≤ Real.exp (-m * t) * ‖v‖ ^ 2) ∧
        (∀ u : H_OS, (∃ t : ℝ, 0 < t ∧ S t u = u) → ∃ a b : ℝ, u = a • oneVec + b • iVec) ∧
        BddAbove R_linear ∧ sSup R_linear = m) ∧
       -- (3) the Section 3.2 smooth-bump tail theorem premise (c): radial covariance exponential decay with constant Var(X(φ))
       (∀ (φ : (ℝ × ℝ × ℝ) → ℝ) (r₀ r₁ : ℝ),
         IsTest φ → 0 < r₀ → r₀ < r₁ →
         (∀ x y : ℝ × ℝ × ℝ, eucNorm x = eucNorm y → φ x = φ y) →
         tsupport φ ⊆ {y : ℝ × ℝ × ℝ | eucNorm y ≤ r₀} →
         ∀ x : ℝ × ℝ × ℝ,
           |covP φ (fun y => φ (trans3 x y))| ≤
             covP φ φ * Real.exp (-m * (eucNorm x - 2 * r₁)) ∧
           (2 * r₁ ≤ eucNorm x → 0 ≤ covP φ (fun y => φ (trans3 x y)))) ∧
       -- (4) the Section 3.2 smooth-bump tail theorem premise (b): covariance convergence along x_seq → x
       (∀ (φ : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) (x_seq : ℕ → ℝ × ℝ × ℝ),
         IsTest φ →
         Filter.Tendsto x_seq Filter.atTop (nhds x) →
         Filter.Tendsto
           (fun k => covPk k φ (fun y => φ (trans3 (x_seq k) y)))
           Filter.atTop
           (nhds (covP φ (fun y => φ (trans3 x y))))) :=
  Proofs.sec2_concrete_reflection_block_and_helper10_from_K1_to_K5_proof P P_k R hR S_norm hS_pos X_k M_cube covSpin

/-- Section 2 (standalone), `P232–280`: actual lattice smears
`X_{R,S}(f)(σ) = S⁻¹ ∑_i f(i / R) σ_i` of the free nearest-neighbor Ising model on the closed cube
`Q_n(0)` of `ℤ³` (coupling `β` at lattice distance one, field `h`). `‖·‖` is the sup norm on
`ℝ × ℝ × ℝ` and on `ℤ × ℤ × ℤ`. `TiltDominated Λ M c G` says that `G (i - j)` bounds the pair
covariances of `M` with added field `t c`, for every `t ∈ [0, 1]` (the premise `[DSS, Cor. 1.3]`).

1. Log-Laplace bound `(2.1)`, variance bound `(2.2)` and second-moment bound for the smear, for
 every real `f`, `n` and `h`. The kernel `G_crit` is used along the tilt, `G_pair` only at zero
 tilt.
2. If `f` vanishes for `‖x‖ > L`, the smear reads only the spins in `Q_{L R}(0)`. If the marginals
 of the finite cubes on `Q_{L R}(0)` converge to those of `μ` as `n → ∞`, then the characteristic
 function, mean, variance, second moment and log-Laplace function converge to those of `μ`, and
 the three bounds of Clause 1 hold for `μ`.
3. Riemann sums on the mesh `ℤ³ / R` of a continuous `g` that vanishes for `‖x‖ > L` converge to the
 integral of `g` over `[-L, L]³`; so do the mesh `L²` and `L¹` sums. Sites outside `Q_{L R}(0)` do
 not contribute.
4. Cutoff coupling for `u ≥ 0`: the field `(u / S) η(i / R)`, with `η = 1` for `‖x‖ ≤ m`, against the
 constant field `u / S`. The characteristic functions of the smear differ by at most the kernel mass
 between `Q_{L R}(0)` and the complement of `Q_{m R}(0)`. If the kernel decays exponentially on
 scale `R` with amplitude `C_cov * A_R`, `A_R * R ^ 3 ≤ C_chi * S ^ 2 / R ^ 3` and `L + 1 ≤ m`, this is at
 most `C_fu * exp (-(c_lat / 2) * (m - L))`, with `C_fu` and the rate
 independent of `n`, `R`, `S`, `β`, `A_R`, `η` and the kernel. The same comparison holds for the
 limits `n → ∞`, in a form valid for every `m`, and the bound tends to `0` as `m → ∞`. -/
theorem sec2_group1_actual_lattice_smears_bounds_and_cutoff :
    let cubePts : ℤ × ℤ × ℤ → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
      Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ)) ×ˢ
        Finset.Icc (x.2.1 - (r : ℤ)) (x.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (x.2.2 - (r : ℤ)) (x.2.2 + (r : ℤ))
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
    -- the cube `Q_n(0)`, the mesh point `i / R`, and the smear over a finite set of sites
    let Q : ℕ → Finset (ℤ × ℤ × ℤ) := fun n => cubePts (0, 0, 0) n
    let pt : ℕ → ℤ × ℤ × ℤ → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let smear : (Λ : Finset (ℤ × ℤ × ℤ)) → ℕ → ℝ → (ℝ × ℝ × ℝ → ℝ) → SpinConfig ↥Λ → ℝ :=
      fun Λ R S f σ => S⁻¹ * ∑ i : ↥Λ, f (pt R i.1) * spinVal (σ i)
    let meshL2 : ℕ → ℕ → (ℝ × ℝ × ℝ → ℝ) → ℝ := fun n R f =>
      (1 / (R : ℝ) ^ 3) * ∑ i ∈ Q n, (f (pt R i)) ^ 2
    let meshL1 : ℕ → ℕ → (ℝ × ℝ × ℝ → ℝ) → ℝ := fun n R f =>
      (1 / (R : ℝ) ^ 3) * ∑ i ∈ Q n, |f (pt R i)|
    let kernelForm : ℕ → ℕ → (ℝ × ℝ × ℝ → ℝ) → (ℤ × ℤ × ℤ → ℝ) → ℝ := fun n R f G =>
      ∑ i ∈ Q n, ∑ j ∈ Q n, |f (pt R i)| * |f (pt R j)| * G (i - j)
    -- `[DSS, Cor. 1.3]` along the tilt `t c`, `t ∈ [0, 1]`
    let TiltDominated : (Λ : Finset (ℤ × ℤ × ℤ)) → FiniteIsingModel ↥Λ → (↥Λ → ℝ) →
        (ℤ × ℤ × ℤ → ℝ) → Prop := fun _ M c G =>
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
        (tiltedFiniteIsing M c t).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤
          G (i.1 - j.1)
    -- zero-tilt kernel bound with row sums at most `C_row * R ^ 3 * A_R`
    let PairDominated : (n R : ℕ) → FiniteIsingModel ↥(Q n) → (ℤ × ℤ × ℤ → ℝ) → ℝ → ℝ → Prop :=
      fun n R M G C_row A_R =>
        (∀ i j, M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G (i.1 - j.1)) ∧
        (∀ i ∈ Q n, ∑ j ∈ Q n, G (i - j) ≤ C_row * (R : ℝ) ^ 3 * A_R)
    let charFn : (Λ : Finset (ℤ × ℤ × ℤ)) → FiniteIsingModel ↥Λ → (SpinConfig ↥Λ → ℝ) → ℂ :=
      fun _ M X => ∑ σ, (M.prob σ : ℂ) * Complex.exp (Complex.I * (X σ : ℂ))
    -- Clause 1: finite-cube bounds for the actual smear
    (∀ (n R : ℕ) (S β h : ℝ) (hβ : 0 ≤ β) (f : ℝ × ℝ × ℝ → ℝ) (G_crit G_pair : ℤ × ℤ × ℤ → ℝ)
      (C_row c_S A_R : ℝ),
      1 ≤ R → 0 < S → 0 ≤ C_row → 0 < c_S → c_S * (R : ℝ) ^ 6 * A_R ≤ S ^ 2 →
      (∀ v, G_crit (-v) = G_crit v) → (∀ v, G_pair (-v) = G_pair v) →
      let M := freeCubeModel (0, 0, 0) n β h hβ
      let X := smear (Q n) R S f
      TiltDominated (Q n) M (fun i => S⁻¹ * f (pt R i.1)) G_crit →
      PairDominated n R M G_pair C_row A_R →
      Real.log (M.expect (fun σ => Real.exp (X σ - M.expect X))) ≤
        (1 / (2 * S ^ 2)) * kernelForm n R f G_crit ∧
      M.cov X X ≤ (C_row / c_S) * meshL2 n R f ∧
      (∀ C_mean : ℝ,
        (∀ i, |M.expect (fun σ => spinVal (σ i))| ≤ C_mean * S / (R : ℝ) ^ 3) →
        M.expect (fun σ => (X σ) ^ 2) ≤
          (C_row / c_S) * meshL2 n R f + (C_mean * meshL1 n R f) ^ 2)) ∧
    -- Clause 2: passage to a law `μ` on `ℤ³ → Bool` along the cubes `Q_n(0)`, `n → ∞`
    (∀ (L R : ℕ) (S β h : ℝ) (hβ : 0 ≤ β) (f : ℝ × ℝ × ℝ → ℝ)
      (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)),
      MeasureTheory.IsProbabilityMeasure μ → 1 ≤ R → 0 < S →
      (∀ x, (L : ℝ) < ‖x‖ → f x = 0) →
      let M := fun n => freeCubeModel (0, 0, 0) n β h hβ
      let X := fun n => smear (Q n) R S f
      let Xμ : ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun σ => smear (Q (L * R)) R S f (fun v => σ v.1)
      -- convergence of the marginals on `Q_{L R}(0)`
      (∀ α : SpinConfig ↥(Q (L * R)), Filter.Tendsto
        (fun n => (M n).expect (fun σ =>
          if ∀ (v : ↥(Q (L * R))) (hv : v.1 ∈ Q n), σ ⟨v.1, hv⟩ = α v then 1 else 0))
        Filter.atTop (nhds (μ {σ | ∀ v : ↥(Q (L * R)), σ v.1 = α v}).toReal)) →
      (∀ n, L * R ≤ n → ∀ σ : (ℤ × ℤ × ℤ) → Bool, X n (fun v => σ v.1) = Xμ σ) ∧
      Filter.Tendsto (fun n => charFn (Q n) (M n) (X n)) Filter.atTop
        (nhds (∫ σ, Complex.exp (Complex.I * (Xμ σ : ℂ)) ∂μ)) ∧
      Filter.Tendsto (fun n => (M n).expect (X n)) Filter.atTop (nhds (∫ σ, Xμ σ ∂μ)) ∧
      Filter.Tendsto (fun n => (M n).cov (X n) (X n)) Filter.atTop
        (nhds (∫ σ, (Xμ σ - ∫ τ, Xμ τ ∂μ) ^ 2 ∂μ)) ∧
      Filter.Tendsto (fun n => (M n).expect (fun σ => (X n σ) ^ 2)) Filter.atTop
        (nhds (∫ σ, (Xμ σ) ^ 2 ∂μ)) ∧
      Filter.Tendsto
        (fun n => Real.log ((M n).expect (fun σ => Real.exp (X n σ - (M n).expect (X n)))))
        Filter.atTop (nhds (Real.log (∫ σ, Real.exp (Xμ σ - ∫ τ, Xμ τ ∂μ) ∂μ))) ∧
      (∀ (G_crit G_pair : ℤ × ℤ × ℤ → ℝ) (C_row c_S A_R : ℝ),
        0 ≤ C_row → 0 < c_S → c_S * (R : ℝ) ^ 6 * A_R ≤ S ^ 2 →
        (∀ v, G_crit (-v) = G_crit v) → (∀ v, G_pair (-v) = G_pair v) →
        (∀ᶠ n in Filter.atTop,
          TiltDominated (Q n) (M n) (fun i => S⁻¹ * f (pt R i.1)) G_crit ∧
          PairDominated n R (M n) G_pair C_row A_R) →
        Real.log (∫ σ, Real.exp (Xμ σ - ∫ τ, Xμ τ ∂μ) ∂μ) ≤
          (1 / (2 * S ^ 2)) * kernelForm (L * R) R f G_crit ∧
        ∫ σ, (Xμ σ - ∫ τ, Xμ τ ∂μ) ^ 2 ∂μ ≤ (C_row / c_S) * meshL2 (L * R) R f ∧
        (∀ C_mean : ℝ,
          (∀ᶠ n in Filter.atTop, ∀ i,
            |(M n).expect (fun σ => spinVal (σ i))| ≤ C_mean * S / (R : ℝ) ^ 3) →
          ∫ σ, (Xμ σ) ^ 2 ∂μ ≤
            (C_row / c_S) * meshL2 (L * R) R f + (C_mean * meshL1 (L * R) R f) ^ 2))) ∧
    -- Clause 3: Riemann sums, and the mesh `L²` and `L¹` limits
    (∀ (L : ℕ) (g : ℝ × ℝ × ℝ → ℝ), Continuous g → (∀ x, (L : ℝ) < ‖x‖ → g x = 0) →
      let boxIntegral : (ℝ × ℝ × ℝ → ℝ) → ℝ := fun F =>
        ∫ x in Set.Icc (-L : ℝ) L, ∫ y in Set.Icc (-L : ℝ) L, ∫ z in Set.Icc (-L : ℝ) L,
          F (x, y, z)
      (∀ R : ℕ → ℕ, Filter.Tendsto R Filter.atTop Filter.atTop →
        Filter.Tendsto
          (fun k => (1 / (R k : ℝ) ^ 3) * ∑ i ∈ cubePts (0, 0, 0) (L * R k), g (pt (R k) i))
          Filter.atTop (nhds (boxIntegral g)) ∧
        Filter.Tendsto (fun k => meshL2 (L * R k) (R k) g) Filter.atTop
          (nhds (boxIntegral (fun x => (g x) ^ 2))) ∧
        Filter.Tendsto (fun k => meshL1 (L * R k) (R k) g) Filter.atTop
          (nhds (boxIntegral (fun x => |g x|)))) ∧
      (∀ n R : ℕ, 1 ≤ R → L * R ≤ n →
        meshL2 n R g = meshL2 (L * R) R g ∧ meshL1 n R g = meshL1 (L * R) R g)) ∧
    -- Clause 4: cutoff field `(u / S) η(i / R)` against the constant field `u / S`
    (∀ (L : ℕ) (u C_cov C_chi c_lat F_sup : ℝ) (f : ℝ × ℝ × ℝ → ℝ),
      0 ≤ u → 0 ≤ C_cov → 0 < c_lat →
      (∀ x, (L : ℝ) < ‖x‖ → f x = 0) → (∀ x, |f x| ≤ F_sup) →
      let C_fu : ℝ := |u| * C_cov * C_chi * F_sup * (2 * (L : ℝ) + 1) ^ 3 *
        (2 * (1 + 6 / c_lat)) ^ 3
      (∀ (m R : ℕ) (S β : ℝ) (hβ : 0 ≤ β) (η : ℝ × ℝ × ℝ → ℝ) (G : ℤ × ℤ × ℤ → ℝ),
        1 ≤ R → 0 < S →
        (∀ x, ‖x‖ ≤ (m : ℝ) → η x = 1) → (∀ x, 0 ≤ η x ∧ η x ≤ 1) → (∀ v, G (-v) = G v) →
        let M_hom : (n : ℕ) → FiniteIsingModel ↥(Q n) := fun n =>
          freeCubeModel (0, 0, 0) n β (u / S) hβ
        let M_cut : (n : ℕ) → FiniteIsingModel ↥(Q n) := fun n =>
          { freeCubeModel (0, 0, 0) n β 0 hβ with h := fun i => u / S * η (pt R i.1) }
        let restored : (n : ℕ) → ↥(Q n) → ℝ := fun _ i => u / S * (1 - η (pt R i.1))
        let X := fun n => smear (Q n) R S f
        -- the tilt by `(u / S) (1 - η)` joins the cutoff model to the homogeneous one
        (∀ n, tiltedFiniteIsing (M_cut n) (restored n) 0 = M_cut n ∧
          tiltedFiniteIsing (M_cut n) (restored n) 1 = M_hom n) ∧
        (∀ n, L * R ≤ n → TiltDominated (Q n) (M_cut n) (restored n) G →
          ‖charFn (Q n) (M_hom n) (X n) - charFn (Q n) (M_cut n) (X n)‖ ≤
            (|u| / S ^ 2) * ∑ i ∈ Q (L * R), |f (pt R i)| *
              ∑ j ∈ Q n \ Q (m * R), G (j - i)) ∧
        (∀ A_R : ℝ, 0 ≤ A_R →
          (∀ v : ℤ × ℤ × ℤ, (R : ℝ) ≤ ‖v‖ →
            G v ≤ C_cov * A_R * Real.exp (-c_lat * ‖v‖ / (R : ℝ))) →
          A_R * (R : ℝ) ^ 3 ≤ C_chi * S ^ 2 / (R : ℝ) ^ 3 →
          ((L : ℝ) + 1 ≤ m → ∀ n, L * R ≤ n → TiltDominated (Q n) (M_cut n) (restored n) G →
            ‖charFn (Q n) (M_hom n) (X n) - charFn (Q n) (M_cut n) (X n)‖ ≤
              C_fu * Real.exp (-(c_lat / 2) * ((m : ℝ) - L))) ∧
          -- the limits `n → ∞`, for every cutoff `m`
          ((∀ᶠ n in Filter.atTop, TiltDominated (Q n) (M_cut n) (restored n) G) →
            ∀ φ_hom φ_cut : ℂ,
            Filter.Tendsto (fun n => charFn (Q n) (M_hom n) (X n)) Filter.atTop (nhds φ_hom) →
            Filter.Tendsto (fun n => charFn (Q n) (M_cut n) (X n)) Filter.atTop (nhds φ_cut) →
            ‖φ_hom - φ_cut‖ ≤
              (2 + C_fu) * Real.exp (-(c_lat / 2) * ((m : ℝ) - L - 1))))) ∧
      Filter.Tendsto
        (fun m : ℕ => (2 + C_fu) * Real.exp (-(c_lat / 2) * ((m : ℝ) - L - 1)))
        Filter.atTop (nhds 0)) :=
  Proofs.sec2_group1_actual_lattice_smears_bounds_and_cutoff_proof

/-- **Critical pair sum to the continuum proxy integral** (standalone, Section 2 Step 4,
`P244–252`). The ratio `s_R / S` is not assumed to converge.

Here `K_cont x y = |x - y| ^ (-2 Δ)` with the Euclidean distance and `1 / 2 < Δ < 3 / 4` (in Lean
the value on the diagonal is `0`, which does not affect the integral), and
`I_cont φ = ∫∫ φ(x) φ(y) |x - y| ^ (-2 Δ) dx dy` is the Bochner integral for Lebesgue measure on
`ℝ³ × ℝ³`.

**Assumed:**
- `c_S s_R ≤ S` with `c_S > 0` (from `S ≍ s_R`, cited earlier papers of the same author);
- a weight `w ≥ 0` for which `w(x) w(y) K_cont x y` is integrable, together with the uniform lattice
 bound `s_R ^ (-2) ∑ w(i / R) w(j / R) G_c(i - j) ≤ M_K` (from the scale comparisons of `[Huang]`);
- `|f| ≤ B_f w`, and approximants `g m ≥ 0` with `|g m - |f|| ≤ δ m w` and `δ m → 0`;
- for each `g m`, the critical limit of the pair sum is `C_crit I_cont (g m)`, which is what
 `[Huang, Thm 1.1]` supplies.

**Proved:**
- `|f(x)| |f(y)| K_cont x y` and `g m(x) g m(y) K_cont x y` are integrable, and
 `|I_cont (g m) - I_cont |f|| ≤ (∫∫ w w K_cont) δ m (2 B_f + δ m)`;
- (a) the pair sum for `|f|` converges to `C_crit I_cont |f|`;
- (b) for every `ε > 0`, eventually
 `(2 S ^ 2) ^ (-1) ∑ |f(i / R)| |f(j / R)| G_c(i - j) ≤ C_crit / (2 c_S ^ 2) I_cont |f| + ε`;
- (c) if `L_R` is at most the left side of (b) and `L_R → L_lim`, then
 `L_lim ≤ C_crit / (2 c_S ^ 2) I_cont |f|`.

**Open step outside this theorem:** for a given Schwartz function `f`, the existence of smooth
nonnegative approximants `g m` with `|g m x - |f x|| ≤ δ m * (1 + |x|) ^ (-4)` and `δ m → 0` is a
hypothesis here and is not proved. Integrability of `w(x) w(y) K_cont x y` is also a hypothesis, to
be supplied for the chosen weight. -/
theorem sec2_critical_pair_sum_to_proxy_integral :
    ∀ (Δ c_S C_crit M_K : ℝ), 1 / 2 < Δ ∧ Δ < 3 / 4 → 0 < c_S → 0 ≤ C_crit → 0 ≤ M_K →
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    ∀ (R : ℕ → ℕ) (s_R S : ℕ → ℝ) (Λ : ℕ → Finset (ℤ × ℤ × ℤ))
      (G_c : (ℤ × ℤ × ℤ) → ℝ) (w : (ℝ × ℝ × ℝ) → ℝ),
      (∀ k, 1 ≤ R k) → (∀ k, 0 < s_R k) → (∀ k, c_S * s_R k ≤ S k) →
      (∀ v, 0 ≤ G_c v) → (∀ x, 0 ≤ w x) →
      MeasureTheory.AEStronglyMeasurable w MeasureTheory.volume →
      MeasureTheory.Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        w p.1 * w p.2 * K_cont p.1 p.2) MeasureTheory.volume →
      -- Uniform weighted lattice critical-kernel sum bound
      (∀ k, (1 / (s_R k) ^ 2) * ∑ i ∈ Λ k, ∑ j ∈ Λ k,
        w ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k) *
          w ((j.1 : ℝ) / R k, (j.2.1 : ℝ) / R k, (j.2.2 : ℝ) / R k) * G_c (i - j) ≤ M_K) →
      ∀ (f : (ℝ × ℝ × ℝ) → ℝ) (g : ℕ → (ℝ × ℝ × ℝ) → ℝ) (δ : ℕ → ℝ) (B_f : ℝ),
        MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume →
        (∀ m, MeasureTheory.AEStronglyMeasurable (g m) MeasureTheory.volume) →
        0 ≤ B_f → (∀ x, |f x| ≤ B_f * w x) →
        (∀ m x, 0 ≤ g m x ∧ |g m x - (|f x|)| ≤ δ m * w x) →
        (∀ m, 0 ≤ δ m) → Filter.Tendsto δ Filter.atTop (nhds 0) →
        -- Critical field limit for each approximant `g m` (`[Huang, Thm 1.1]`)
        (∀ m, Filter.Tendsto (fun k =>
          (1 / (s_R k) ^ 2) * ∑ i ∈ Λ k, ∑ j ∈ Λ k,
            g m ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k) *
              g m ((j.1 : ℝ) / R k, (j.2.1 : ℝ) / R k, (j.2.2 : ℝ) / R k) * G_c (i - j))
          Filter.atTop (nhds (C_crit * I_cont (g m)))) →
        -- Continuum integral: integrability and continuity in the weighted uniform norm
        (MeasureTheory.Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
            |f p.1| * |f p.2| * K_cont p.1 p.2) MeasureTheory.volume ∧
          (∀ m, MeasureTheory.Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
            g m p.1 * g m p.2 * K_cont p.1 p.2) MeasureTheory.volume) ∧
          (∀ m, |I_cont (g m) - I_cont (fun x => |f x|)| ≤
            (∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), w p.1 * w p.2 * K_cont p.1 p.2
              ∂MeasureTheory.volume) * δ m * (2 * B_f + δ m))) ∧
        -- (a) Exact critical limit for `|f|`
        Filter.Tendsto (fun k =>
          (1 / (s_R k) ^ 2) * ∑ i ∈ Λ k, ∑ j ∈ Λ k,
            |f ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)| *
              |f ((j.1 : ℝ) / R k, (j.2.1 : ℝ) / R k, (j.2.2 : ℝ) / R k)| * G_c (i - j))
          Filter.atTop (nhds (C_crit * I_cont (fun x => |f x|))) ∧
        -- (b) Asymptotic upper bound; `s_R / S` need not converge
        (∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k ≥ k0,
          (1 / (2 * (S k) ^ 2)) * ∑ i ∈ Λ k, ∑ j ∈ Λ k,
            |f ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)| *
              |f ((j.1 : ℝ) / R k, (j.2.1 : ℝ) / R k, (j.2.2 : ℝ) / R k)| * G_c (i - j) ≤
          (C_crit / (2 * c_S ^ 2)) * I_cont (fun x => |f x|) + ε) ∧
        -- (c) Passage to the limiting log-Laplace functional
        (∀ (L_R : ℕ → ℝ) (L_lim : ℝ),
          (∀ k, L_R k ≤ (1 / (2 * (S k) ^ 2)) * ∑ i ∈ Λ k, ∑ j ∈ Λ k,
            |f ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)| *
              |f ((j.1 : ℝ) / R k, (j.2.1 : ℝ) / R k, (j.2.2 : ℝ) / R k)| * G_c (i - j)) →
          Filter.Tendsto L_R Filter.atTop (nhds L_lim) →
          L_lim ≤ (C_crit / (2 * c_S ^ 2)) * I_cont (fun x => |f x|)) :=
  Proofs.sec2_critical_pair_sum_to_proxy_integral_proof

/-- Theorem 1 (standalone, Section 2 Step 5a, `P285–290`):
1. **Rotation invariance from radial cutoffs:** Let `P₀` be a probability measure on `Ω`, `Test` a
 real vector space with linear rotation action `act r`, `X : Test → Ω → ℝ` a.s. `ℝ`-linear,
 `charFn₀ (act r f) = charFn₀ f` for all `r, f`, and `η : ℕ → Test` rotation-invariant
 (`act r (η M) = η M`) with all exponential moments of `X (η M)`. Then for every `M`, `u : ℝ`,
 the tilted law has identical characteristic function at `act r f` and `f`:
 `(∫ ω, exp(I X(act r f) + u X(η M)) ∂P₀) / (∫ ω, exp(u X(η M)) ∂P₀) =
 (∫ ω, exp(I X(f) + u X(η M)) ∂P₀) / (∫ ω, exp(u X(η M)) ∂P₀)`.
 Consequently any pointwise `M → ∞` limit `charFn_X` is rotation-invariant (`charFn_X (act r f) = charFn_X f`).
2. **Translation invariance from homogeneous lattice + compactly supported Lipschitz tests:**
 For any `f : (ℝ × ℝ × ℝ) → ℝ` supported inside `[-L, L]³` and `K_lip`-Lipschitz (in `ℓ∞` or `ℓ²`),
 with `discErr k g h := Real.sqrt (meshL2 k (g - h)) + meshL1 k (g - h)` where `meshL2` and
 `meshL1` are the `R_k^{-3}`-normalized lattice sums on `cubePts 0 ((L + ⌈|a|∞⌉ + 2) * R_k)`:
 proves that for `v_k = (⌊a₁ R_k⌋, ⌊a₂ R_k⌋, ⌊a₃ R_k⌋)`, `discErr k (shift a f) (shift (v_k/R_k) f) → 0`
 as `R_k → ∞`, hence from lattice translation invariance + `‖charFn_k g - charFn_k h‖ ≤ C * discErr k g h`,
 `charFn_k (shift a f) - charFn_k f → 0` and any limit `charFn_X` is translation-invariant! -/
theorem sec2_rotation_and_translation_invariance_to_limit :
    -- Clause 1: rotation invariance of the tilted cutoff laws and their `M → ∞` limit
    (∀ (Ω Test Rot : Type) [MeasurableSpace Ω] (P₀ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure P₀]
      [AddCommGroup Test] [Module ℝ Test]
      (act : Rot → Test →ₗ[ℝ] Test)
      (X : Test → Ω → ℝ),
      (∀ f, AEMeasurable (X f) P₀) →
      (∀ (a b : ℝ) (f g : Test),
        (fun ω => X (a • f + b • g) ω) =ᵐ[P₀] (fun ω => a * X f ω + b * X g ω)) →
      -- Zero-field characteristic functional is `Rot`-invariant
      (∀ (r : Rot) (f : Test),
        (∫ ω, Complex.exp (Complex.I * (X (act r f) ω : ℂ)) ∂P₀) =
          ∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂P₀) →
      ∀ (u : ℝ) (η : ℕ → Test),
        (∀ M r, act r (η M) = η M) →
        (∀ M, MeasureTheory.Integrable (fun ω => Real.exp (u * X (η M) ω)) P₀) →
        let charFn_M : ℕ → Test → ℂ := fun M f =>
          (∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) * ((Real.exp (u * X (η M) ω) : ℝ) : ℂ) ∂P₀) /
            ((∫ ω, Real.exp (u * X (η M) ω) ∂P₀ : ℝ) : ℂ)
        (∀ M r f, charFn_M M (act r f) = charFn_M M f) ∧
        (∀ (charFn_X : Test → ℂ),
          (∀ f, Filter.Tendsto (fun M => charFn_M M f) Filter.atTop (nhds (charFn_X f))) →
          ∀ r f, charFn_X (act r f) = charFn_X f)) ∧
    -- Clause 2: translation invariance from lattice shifts + proved `discErr → 0` for compactly supported Lipschitz `f`
    (∀ (R : ℕ → ℕ) (charFn_k : ℕ → ((ℝ × ℝ × ℝ) → ℝ) → ℂ) (C_cont : ℝ),
      (∀ k, 1 ≤ R k) → Filter.Tendsto R Filter.atTop Filter.atTop → 0 ≤ C_cont →
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let shift : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) → ℝ) → ((ℝ × ℝ × ℝ) → ℝ) :=
        fun a f x => f (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
      let meshL2 : ℕ → ℕ → ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun k M_box g =>
        (1 / (R k : ℝ) ^ 3) * ∑ i ∈ cubePts (0, 0, 0) (M_box * R k),
          (g ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)) ^ 2
      let meshL1 : ℕ → ℕ → ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun k M_box g =>
        (1 / (R k : ℝ) ^ 3) * ∑ i ∈ cubePts (0, 0, 0) (M_box * R k),
          |g ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)|
      -- Lattice translation invariance for tests vanishing outside a bounded box
      (∀ (k : ℕ) (M_s : ℕ) (v : ℤ × ℤ × ℤ) (g : (ℝ × ℝ × ℝ) → ℝ),
        (∀ x : ℝ × ℝ × ℝ, (M_s : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
        charFn_k k (shift ((v.1 : ℝ) / R k, (v.2.1 : ℝ) / R k, (v.2.2 : ℝ) / R k) g) =
          charFn_k k g) →
      ∀ (L : ℕ) (K_lip : ℝ) (f : (ℝ × ℝ × ℝ) → ℝ) (a : ℝ × ℝ × ℝ),
        1 ≤ L → 0 ≤ K_lip →
        -- `f` supported in `[-L, L]³` and `K_lip`-Lipschitz in `ℓ∞`
        (∀ x : ℝ × ℝ × ℝ, (L : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → f x = 0) →
        (∀ x y : ℝ × ℝ × ℝ,
          |f x - f y| ≤ K_lip * max |x.1 - y.1| (max |x.2.1 - y.2.1| |x.2.2 - y.2.2|)) →
        let M_box : ℕ := L + Nat.ceil (max |a.1| (max |a.2.1| |a.2.2|)) + 2
        let roundShift : ℕ → ℤ × ℤ × ℤ := fun k =>
          (Int.floor (a.1 * (R k : ℝ)), Int.floor (a.2.1 * (R k : ℝ)), Int.floor (a.2.2 * (R k : ℝ)))
        let discErr : ℕ → ((ℝ × ℝ × ℝ) → ℝ) → ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun k g h =>
          Real.sqrt (meshL2 k M_box (fun x => g x - h x)) + meshL1 k M_box (fun x => g x - h x)
        -- Proved: `discErr → 0`
        Filter.Tendsto (fun k =>
          discErr k (shift a f)
            (shift (((roundShift k).1 : ℝ) / R k, ((roundShift k).2.1 : ℝ) / R k,
              ((roundShift k).2.2 : ℝ) / R k) f)) Filter.atTop (nhds 0) ∧
        -- Under the Step 3 continuity bound (for `g, h` vanishing outside `[-M_box, M_box]³`),
        -- `charFn_k (shift a f) - charFn_k f → 0` and any limit is shift-invariant
        ((∀ k g h,
            (∀ x : ℝ × ℝ × ℝ, (M_box : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
            (∀ x : ℝ × ℝ × ℝ, (M_box : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → h x = 0) →
            ‖charFn_k k g - charFn_k k h‖ ≤ C_cont * discErr k g h) →
          Filter.Tendsto (fun k => charFn_k k (shift a f) - charFn_k k f) Filter.atTop (nhds 0) ∧
          ∀ charFn_X : ((ℝ × ℝ × ℝ) → ℝ) → ℂ,
            Filter.Tendsto (fun k => charFn_k k f) Filter.atTop (nhds (charFn_X f)) →
            Filter.Tendsto (fun k => charFn_k k (shift a f)) Filter.atTop (nhds (charFn_X (shift a f))) →
            charFn_X (shift a f) = charFn_X f)) :=
  Proofs.sec2_rotation_and_translation_invariance_to_limit_proof

/-- Theorem 2 (standalone, Section 2 Step 5b, `P292–305`):
1. **Numerical part of the lattice comparison + scaling `‖f_b‖₁ = ‖f‖₁`:** The numerical bound
 `(1/S) ∑_i |f(i/R)| diffMean i ≤ u * C_χ * meshL1(f)` from `diffMean i ≤ (u/S) ∑_j G_β(j-i)` and
 `∑_j G_β ≤ C_χ S²/R³`, plus continuum scaling `∫ |b⁻³ f(x/b)| = ∫ |f|` (`‖f_b‖₁ = ‖f‖₁`); the
 coupling of the two laws is an input of Clauses 2 and 3.
2. **Non-Gaussianity (thermal regime):** From the Clause 1 coupling bound on the two limit laws `P, P₀`,
 uniform exponential moments of `b^Δ X(f_b)` (from scale-invariant `(2.1)`), and `[Hot, Thm 1.1]`
 (first 4 moments of `b^Δ X^0(f_b)` converge with 4th cumulant `κ ≠ 0`), chains with `#123`
 (`sec2_fifth_moment_truncation_and_exp_bound_to_short_dist_cumulant`) to prove that the 4th
 cumulant of `b^Δ X(f_b)` under `P` converges to `κ ≠ 0`, hence some `f_b` has nonzero 4th cumulant!
3. **Scalar covariance estimate used for the thermal reflection vector:** From the same short-distance coupling
 and uniform exponential moments for a positive-time test `w ≥ 0` and its reflection `ϑ w`, plus
 `[Hot, Thm 1.1]` giving `b^{2Δ} Cov_{P₀}(X^0(ϑ w_b), X^0(w_b)) → c_crit > 0`, proves
 `b^{2Δ} Cov_P(X(ϑ w_b), X(w_b)) → c_crit > 0`, hence `0 < Cov_P(X(ϑ w_b), X(w_b))` for small `b`!
4. **Magnetic axis weighted lower bound (`[Mag, (1.3)]`):** For nonnegative separated weights `w_ref, w_pos`
 and `c_lo ≤ covSpin i j` on `supp(w_ref) × supp(w_pos)`, proves
 `(1 / S²) ∑_{i, j} w_ref i * w_pos j * covSpin i j ≥ c_lo * (∑ w_ref) * (∑ w_pos) / S²`
 for finite sums. A strictly positive limiting bound requires additional control of both sums of weights and the limit. -/
theorem sec2_short_distance_coupling_nongaussian_and_positive_linear_vector :
    -- Clause 1: lattice comparison `u * C_χ * meshL1(f)` AND continuum scaling `‖f_b‖₁ = ‖f‖₁`
    ((∀ (u S C_χ : ℝ) (R : ℕ) (Λ : Finset (ℤ × ℤ × ℤ))
        (f : (ℝ × ℝ × ℝ) → ℝ) (G_β : (ℤ × ℤ × ℤ) → ℝ) (diffMean : (ℤ × ℤ × ℤ) → ℝ),
        0 ≤ u → 0 < S → 0 ≤ C_χ → 1 ≤ R →
        (∀ i ∈ Λ, 0 ≤ diffMean i ∧ diffMean i ≤ (u / S) * ∑ j ∈ Λ, G_β (j - i)) →
        (∀ i ∈ Λ, ∑ j ∈ Λ, G_β (j - i) ≤ C_χ * S ^ 2 / (R : ℝ) ^ 3) →
        (1 / S) * ∑ i ∈ Λ, |f ((i.1 : ℝ) / R, (i.2.1 : ℝ) / R, (i.2.2 : ℝ) / R)| * diffMean i ≤
          u * C_χ * ((1 / (R : ℝ) ^ 3) * ∑ i ∈ Λ,
            |f ((i.1 : ℝ) / R, (i.2.1 : ℝ) / R, (i.2.2 : ℝ) / R)|)) ∧
     (∀ (b : ℝ) (f : (ℝ × ℝ × ℝ) → ℝ), 0 < b →
        (∫ x : ℝ × ℝ × ℝ, |b ^ (-3 : ℤ) * f (x.1 / b, x.2.1 / b, x.2.2 / b)|) =
          ∫ x : ℝ × ℝ × ℝ, |f x|)) ∧
    -- Clause 2: thermal non-Gaussianity via Clause 1 + `#123` + `[Hot, Thm 1.1]`
    (∀ (Δ u C_χ L1 : ℝ) (b : ℕ → ℝ)
      (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure P]
      (X X0 : ℕ → Ω → ℝ) (m1 m2 m3 m4 : ℕ → ℝ) (κ M_exp : ℝ),
      0 < Δ → 0 ≤ C_χ → 0 ≤ L1 → 0 < M_exp → κ ≠ 0 →
      (∀ n, 0 < b n) → Filter.Tendsto b Filter.atTop (nhds 0) →
      (∀ n, AEMeasurable (X n) P ∧ AEMeasurable (X0 n) P) →
      (∀ n, MeasureTheory.Integrable (fun ω => |X n ω - X0 n ω|) P) →
      (∀ n, (∫ ω, |X n ω - X0 n ω| ∂P) ≤ |u| * C_χ * L1) →
      -- Uniform exponential moment of rescaled variables `b^Δ X_n` and `b^Δ X0_n` (from scale-invariant `(2.1)`)
      (∀ n, MeasureTheory.Integrable (fun ω => Real.exp (|(b n) ^ Δ * X n ω|)) P ∧
        (∫ ω, Real.exp (|(b n) ^ Δ * X n ω|) ∂P) ≤ M_exp) ∧
      (∀ n, MeasureTheory.Integrable (fun ω => Real.exp (|(b n) ^ Δ * X0 n ω|)) P ∧
        (∫ ω, Real.exp (|(b n) ^ Δ * X0 n ω|) ∂P) ≤ M_exp) →
      -- `[Hot, Thm 1.1]`: rescaled zero-field moments bounded and 4th cumulant → `κ ≠ 0`
      (∀ n, m1 n = ∫ ω, (b n) ^ Δ * X0 n ω ∂P ∧
            m2 n = ∫ ω, ((b n) ^ Δ * X0 n ω) ^ 2 ∂P ∧
            m3 n = ∫ ω, ((b n) ^ Δ * X0 n ω) ^ 3 ∂P ∧
            m4 n = ∫ ω, ((b n) ^ Δ * X0 n ω) ^ 4 ∂P) →
      Filter.Tendsto (fun n => m4 n - 4 * m3 n * m1 n - 3 * (m2 n) ^ 2 +
        12 * m2 n * (m1 n) ^ 2 - 6 * (m1 n) ^ 4) Filter.atTop (nhds κ) →
      let k4_P : ℕ → ℝ := fun n =>
        let a1 := ∫ ω, (b n) ^ Δ * X n ω ∂P
        let a2 := ∫ ω, ((b n) ^ Δ * X n ω) ^ 2 ∂P
        let a3 := ∫ ω, ((b n) ^ Δ * X n ω) ^ 3 ∂P
        let a4 := ∫ ω, ((b n) ^ Δ * X n ω) ^ 4 ∂P
        a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4
      Filter.Tendsto k4_P Filter.atTop (nhds κ) ∧
      ∃ n : ℕ,
        let a1 := ∫ ω, X n ω ∂P
        let a2 := ∫ ω, (X n ω) ^ 2 ∂P
        let a3 := ∫ ω, (X n ω) ^ 3 ∂P
        let a4 := ∫ ω, (X n ω) ^ 4 ∂P
        a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0) ∧
    -- Clause 3: thermal covariance estimate for the reflection vector (convergence of `b^{2Δ} Cov(X(ϑ w_b), X(w_b))`)
    (∀ (Δ u C_χ L1 c_crit M_exp : ℝ) (b : ℕ → ℝ)
      (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure P]
      (X_pos X_ref X0_pos X0_ref : ℕ → Ω → ℝ),
      0 < Δ → 0 ≤ C_χ → 0 ≤ L1 → 0 < c_crit → 0 < M_exp →
      (∀ n, 0 < b n) → Filter.Tendsto b Filter.atTop (nhds 0) →
      (∀ n, AEMeasurable (X_pos n) P ∧ AEMeasurable (X_ref n) P ∧
        AEMeasurable (X0_pos n) P ∧ AEMeasurable (X0_ref n) P) →
      (∀ n, MeasureTheory.Integrable (fun ω => |X_pos n ω - X0_pos n ω|) P ∧
        (∫ ω, |X_pos n ω - X0_pos n ω| ∂P) ≤ |u| * C_χ * L1) →
      (∀ n, MeasureTheory.Integrable (fun ω => |X_ref n ω - X0_ref n ω|) P ∧
        (∫ ω, |X_ref n ω - X0_ref n ω| ∂P) ≤ |u| * C_χ * L1) →
      (∀ n, MeasureTheory.Integrable (fun ω => Real.exp (|(b n) ^ Δ * X_pos n ω|)) P ∧
        (∫ ω, Real.exp (|(b n) ^ Δ * X_pos n ω|) ∂P) ≤ M_exp) →
      (∀ n, MeasureTheory.Integrable (fun ω => Real.exp (|(b n) ^ Δ * X_ref n ω|)) P ∧
        (∫ ω, Real.exp (|(b n) ^ Δ * X_ref n ω|) ∂P) ≤ M_exp) →
      (∀ n, MeasureTheory.Integrable (fun ω => Real.exp (|(b n) ^ Δ * X0_pos n ω|)) P ∧
        (∫ ω, Real.exp (|(b n) ^ Δ * X0_pos n ω|) ∂P) ≤ M_exp) →
      (∀ n, MeasureTheory.Integrable (fun ω => Real.exp (|(b n) ^ Δ * X0_ref n ω|)) P ∧
        (∫ ω, Real.exp (|(b n) ^ Δ * X0_ref n ω|) ∂P) ≤ M_exp) →
      let covP : (Ω → ℝ) → (Ω → ℝ) → ℝ := fun Y Z =>
        (∫ ω, Y ω * Z ω ∂P) - (∫ ω, Y ω ∂P) * (∫ ω, Z ω ∂P)
      Filter.Tendsto (fun n => (b n) ^ (2 * Δ) * covP (X0_ref n) (X0_pos n))
        Filter.atTop (nhds c_crit) →
      Filter.Tendsto (fun n => (b n) ^ (2 * Δ) * covP (X_ref n) (X_pos n))
        Filter.atTop (nhds c_crit) ∧
      ∃ n : ℕ, 0 < covP (X_ref n) (X_pos n)) ∧
    -- Clause 4. Finite weighted covariance bound used in the magnetic regime ([Mag, (1.3)]).
    (∀ (c_lo S : ℝ) (Λ : Finset (ℤ × ℤ × ℤ)) (w_ref w_pos : (ℤ × ℤ × ℤ) → ℝ)
      (covSpin : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ),
      0 < c_lo → 0 < S →
      (∀ i ∈ Λ, 0 ≤ w_ref i) → (∀ j ∈ Λ, 0 ≤ w_pos j) →
      (∀ i ∈ Λ, ∀ j ∈ Λ, 0 ≤ covSpin i j) →
      (∀ i ∈ Λ, ∀ j ∈ Λ, w_ref i * w_pos j ≠ 0 → c_lo ≤ covSpin i j) →
      c_lo * (∑ i ∈ Λ, w_ref i) * (∑ j ∈ Λ, w_pos j) / S ^ 2 ≤
        (1 / S ^ 2) * ∑ i ∈ Λ, ∑ j ∈ Λ, w_ref i * w_pos j * covSpin i j) :=
  Proofs.sec2_short_distance_coupling_nongaussian_and_positive_linear_vector_proof

/-- **Tilt comparison, quantile coupling, smooth approximation of `|f|`, and equality of joint laws**
(standalone, Section 2).

1. (a) For the smear `X_f = S⁻¹ ∑_i f_i σ_i` of a finite ferromagnetic Ising model and a
 `1`-Lipschitz `g`, switching on the constant field `h_val` changes `E[g(X_f)]` by at most
 `(|h_val| / S) C_row ∑_i |f_i|`, if all row sums of the spin covariances along the tilt are at
 most `C_row`.
 (b) If `P, Q` on `ℝ` have finite first moments and `|∫ g dP - ∫ g dQ| ≤ ε` for all bounded
 `1`-Lipschitz `g`, then `P` and `Q` are the laws of two functions `X, Y` on `([0, 1], Lebesgue)`
 with `∫ |X - Y| ≤ ε`.
2. (a) If `|f x| ≤ C_f (1 + |x|) ^ (-5)`, then `g_m = √(f² + ε_m²) - ε_m` with `ε_m = 1 / (m + 1)`
 satisfies `0 ≤ g_m ≤ |f|`, vanishes where `f` does, inherits continuity and smoothness from `f`,
 and `(1 + |x|) ^ 4 |g_m x - |f x|| ≤ δ_m` for all `x`, with `δ_m → 0`.
 (b) For `0 < Δ < 3 / 4` the function `(1 + |x|) ^ (-4) (1 + |y|) ^ (-4) |x - y| ^ (-2 Δ)` is
 integrable on `ℝ³ × ℝ³` (`|·|` is the Euclidean length; the value on the diagonal is set to `0`).
3. (a) Let `X` be an almost surely linear random field and let `act g` be linear on test vectors with
 `E[exp(i X(act g f))] = E[exp(i X(f))]` for all `f`. Then `(X(act g f_i))_i` and `(X(f_i))_i` have
 the same joint law for every finite family, hence the same expectations of measurable functions.
 (b) Let `P` be a law on `I → ℝ` whose coordinates outside `Tset` vanish almost surely, and let
 `act` preserve `Tset` and its complement. If `act` preserves the joint law of every finite family
 of coordinates in `Tset`, then `ω ↦ ω ∘ act` preserves `P`. -/
theorem sec2_g1_quantile_coupling_smooth_approx_and_charfun_law :
    -- Clause 1a: Lipschitz observables of a smear along a field tilt, on a finite volume
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M₀ : FiniteIsingModel V)
      (h_val S C_row : ℝ) (f : V → ℝ) (g : ℝ → ℝ),
      0 < S → 0 ≤ C_row → (∀ i, M₀.h i = 0) →
      (∀ x y : ℝ, |g x - g y| ≤ |x - y|) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        let Mt := tiltedFiniteIsing M₀ (fun _ => h_val) t
        (∀ i j : V, 0 ≤ Mt.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j))) ∧
        (∀ i : V, ∑ j : V, Mt.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ C_row)) →
      let M₁ := tiltedFiniteIsing M₀ (fun _ => h_val) 1
      let X_f : SpinConfig V → ℝ := fun σ => (1 / S) * ∑ i : V, f i * spinVal (σ i)
      |M₁.expect (fun σ => g (X_f σ)) - M₀.expect (fun σ => g (X_f σ))| ≤
        (|h_val| / S) * C_row * ∑ i : V, |f i|) ∧
    -- Clause 1b: 1D Quantile Coupling (Kantorovich-Rubinstein on `ℝ`, shared space `([0, 1], Lebesgue)`)
    (∀ (P Q : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P]
      [MeasureTheory.IsProbabilityMeasure Q] (ε : ℝ),
      0 ≤ ε →
      MeasureTheory.Integrable (fun x : ℝ => |x|) P →
      MeasureTheory.Integrable (fun x : ℝ => |x|) Q →
      (∀ g : ℝ → ℝ, (∀ x y : ℝ, |g x - g y| ≤ |x - y|) →
        (∃ M_g : ℝ, ∀ x : ℝ, |g x| ≤ M_g) →
        |∫ x, g x ∂P - ∫ x, g x ∂Q| ≤ ε) →
      let μ01 : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
      ∃ X Y : ℝ → ℝ,
        Measurable X ∧ Measurable Y ∧
        μ01.map X = P ∧ μ01.map Y = Q ∧
        ∫ u, |X u - Y u| ∂μ01 ≤ ε) ∧
    -- Clause 2: Smooth weighted approximation `g_m → |f|` in `(1 + |x|)^(-4)` norm + weight integrability
    ((∀ (f : (ℝ × ℝ × ℝ) → ℝ) (C_f : ℝ),
      0 ≤ C_f →
      (∀ x : ℝ × ℝ × ℝ,
        |f x| ≤ C_f / (1 + Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) ^ 5) →
      let g : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun m x =>
        Real.sqrt ((f x) ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2) - 1 / ((m : ℝ) + 1)
      (∀ m x, 0 ≤ g m x ∧ g m x ≤ |f x|) ∧
      (∀ m x, f x = 0 → g m x = 0) ∧
      (Continuous f → ∀ m, Continuous (g m)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) f → ∀ m, ContDiff ℝ (⊤ : ℕ∞) (g m)) ∧
      ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
        ∀ m : ℕ, ∀ x : ℝ × ℝ × ℝ,
          (1 + Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) ^ 4 * |g m x - (|f x|)| ≤ δ m) ∧
     (∀ Δ : ℝ, 0 < Δ → Δ < 3 / 4 →
      let w : (ℝ × ℝ × ℝ) → ℝ := fun x =>
        (1 + Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) ^ (-(4 : ℝ))
      let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
        let r := Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)
        if r = 0 then 0 else r ^ (-(2 * Δ))
      MeasureTheory.Integrable
        (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => w p.1 * w p.2 * K_cont p.1 p.2)
        (MeasureTheory.volume.prod MeasureTheory.volume))) ∧
    -- Clause 3a: Characteristic-functional invariance (with a.e. linearity `=ᵐ[P]`) -> equal finite-dimensional joint laws & expectations
    ((∀ {Ω Test G : Type*} [MeasurableSpace Ω]
      (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
      [AddCommGroup Test] [Module ℝ Test]
      (X : Test → Ω → ℝ) (act : G → Test → Test),
      (∀ f : Test, Measurable (X f)) →
      (∀ (a b : ℝ) (f1 f2 : Test),
        (fun ω => X (a • f1 + b • f2) ω) =ᵐ[P] (fun ω => a * X f1 ω + b * X f2 ω)) →
      (∀ (g : G) (a b : ℝ) (f1 f2 : Test),
        act g (a • f1 + b • f2) = a • act g f1 + b • act g f2) →
      (∀ (g : G) (f : Test),
        ∫ ω, Complex.exp (Complex.I * (X (act g f) ω : ℂ)) ∂P =
        ∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂P) →
      ∀ (g : G) (j : ℕ) (fs : Fin j → Test),
        P.map (fun ω (i : Fin j) => X (act g (fs i)) ω) =
          P.map (fun ω (i : Fin j) => X (fs i) ω) ∧
        ∀ (F : (Fin j → ℝ) → ℝ),
          AEMeasurable F (P.map (fun ω (i : Fin j) => X (fs i) ω)) →
          ∫ ω, F (fun i => X (act g (fs i)) ω) ∂P =
            ∫ ω, F (fun i => X (fs i) ω) ∂P) ∧
     -- Clause 3b: a relabelling of the coordinates preserves the law on `Ω = I → ℝ`
     (∀ {I : Type*} (P : @MeasureTheory.Measure (I → ℝ) MeasurableSpace.pi)
      [@MeasureTheory.IsProbabilityMeasure (I → ℝ) MeasurableSpace.pi P]
      (act : I → I) (Tset : Set I),
      (∀ i ∈ Tset, act i ∈ Tset) →
      (∀ i, i ∉ Tset → act i ∉ Tset) →
      (∀ i, i ∉ Tset → (fun ω : I → ℝ => ω i) =ᵐ[P] 0) →
      (∀ (J : Finset I), (∀ i ∈ J, i ∈ Tset) →
        P.map (fun ω (i : ↥J) => ω (act i.1)) = P.map (fun ω (i : ↥J) => ω i.1)) →
      @MeasureTheory.MeasurePreserving (I → ℝ) (I → ℝ) MeasurableSpace.pi MeasurableSpace.pi
        (fun ω i => ω (act i)) P P)) :=
  Proofs.sec2_g1_quantile_coupling_smooth_approx_and_charfun_law_proof

/-- **Bulk law on `ℤ³`, displays `(2.2)`, and the bulk Schur bound** (standalone, Section 2,
Section 2.1).

1. **Bulk law.** Fix `β ≥ 0` and a field `h`. If the gap of every spin mean between the `+` and `-`
 boundary conditions on the faces of `Q_{n+1}(0)` is at most `2 m_n(v) → 0`, then there is a
 probability measure `μ` on `{±1}^{ℤ³}` with positive cylinder probabilities, invariant under all
 translations and under `z ↦ -z`, and the cylinder probabilities of the free cubes `Q_n(0)`
 converge to those of `μ`.
2. **Thermal regime.** Let `μ_k` be the limits of the free cubes at `(β_k, h_k)`. Suppose the spin
 covariances in every free cube and every constant field lie between `0` and `G_β k (i - j)`, with
 `∑ G_β k ≤ χ_k`. Then `|E_{μ_k}[σ_i]| ≤ |u| S_k / R_k³`, the pair covariances of `μ_k` inherit
 the exponential bound assumed for `G_β` at distance at least `R_k`, and `S_k ≍ s_{R_k}`, for
 `k ≥ k₂`.
3. **Row sums and Schur bound.**
 (a) The kernel that equals `G_c ≤ C_G A` below distance `R` and `C_22 A_R e^{-c_22 |v| / R}` from
 there on has row sums at most `C_row R³ A_R`, where `C_row` depends only on the constants.
 (b) If the pair covariances of a law `μ` are nonnegative and dominated by a symmetric kernel with
 such row sums, and `c_S R⁶ A_R ≤ S²`, then the smear `S⁻¹ ∑_i f(i / R) σ_i` has variance at most
 `(C_row / c_S)` times the mesh `L²` norm squared of `f`. If also `|E_μ[σ_i]| ≤ C_m S / R³`, its
 second moment is at most this plus `(C_m · mesh L¹ norm)²`.

The vanishing spin gap in 1, the covariance bounds and scale comparisons in 2, and the regularity of
`A` in 3 are inputs. -/
theorem sec2_g1_connectorA_bulk_law_display22_and_bulk_schur :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      (cubePts c r).filter (fun y =>
        |y.1 - c.1| = (r : ℤ) ∨ |y.2.1 - c.2.1| = (r : ℤ) ∨ |y.2.2 - c.2.2| = (r : ℤ))
    let freeCubeWithField : ∀ (n : ℕ) (β : ℝ) (_ : 0 ≤ β),
        (↥(cubePts (0, 0, 0) n) → ℝ) → FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun _ β hβ h_ext =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1 then β else 0
          h := h_ext
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then β else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg hβ le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then β else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
    let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
      Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
        ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
    -- Clause A1: bulk law `μ` on `{±1}^{ℤ³}` from `E⁺_n σ_v - E⁻_n σ_v ≤ 2 m_n(v) → 0`:
    -- positive marginals, invariance under translations and `z ↦ -z`, free-cube exhaustion
    (∀ (β h : ℝ) (hβ : 0 ≤ β),
      let M_free : ∀ n : ℕ, FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
        fun n => freeCubeWithField n β hβ (fun _ => h)
      let lift : ∀ n : ℕ, Finset (ℤ × ℤ × ℤ) → Finset ↥(cubePts (0, 0, 0) n) :=
        fun _ B => Finset.univ.filter (fun v => v.1 ∈ B)
      (∀ v : ℤ × ℤ × ℤ, ∃ m_seq : ℕ → ℝ, Filter.Tendsto m_seq Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, v ∈ cubePts (0, 0, 0) n → ∀ hv1 : v ∈ cubePts (0, 0, 0) (n + 1),
          let F_bd := lift (n + 1) (cubeFaces (0, 0, 0) (n + 1))
          (M_free (n + 1)).condExpect F_bd (fun _ => true) (fun σ => spinVal (σ ⟨v, hv1⟩)) -
          (M_free (n + 1)).condExpect F_bd (fun _ => false) (fun σ => spinVal (σ ⟨v, hv1⟩)) ≤
            2 * m_seq n) →
      ∃ (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
        (_ : @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi μ),
        (∀ (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
          0 < (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
        (∀ (shift : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
          (μ {σ | ∀ v : ↥S, σ (v.1.1 + shift.1, v.1.2.1 + shift.2.1, v.1.2.2 + shift.2.2) = τ v}).toReal =
            (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
        (∀ (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
          (μ {σ | ∀ v : ↥S, σ (-v.1.1, -v.1.2.1, -v.1.2.2) = τ v}).toReal =
            (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
        (∀ (S : Finset (ℤ × ℤ × ℤ)),
          ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
            ∀ (τ : SpinConfig ↥S),
              Filter.Tendsto (fun n =>
                if hS : S ⊆ cubePts (0, 0, 0) n then
                  ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                      ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                    (M_free n).prob σ
                else 0)
                Filter.atTop
                (nhds ((μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal)))) ∧
    -- Clause A2: Thermal regime displays `(2.2)` and `S ≍ s_R` from `[DSS, Cor. 1.3]` + `[Hot]`
    (∀ (u : ℝ) (seq : RegimeSequence (.thermal u))
      (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
      [∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
      (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ) (A : ℕ → ℝ)
      (c_χ C_χ C_hot c_hot c_s C_s : ℝ) (k₂ : ℕ),
      0 < c_χ → 0 < C_χ → 0 < C_hot → 0 < c_hot → 0 < c_s → 0 < C_s →
      -- Free-cube exhaustion `M_{k,n} → μ_k`
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
        ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
          ∀ (τ : SpinConfig ↥S),
            Filter.Tendsto (fun n =>
              if hS : S ⊆ cubePts (0, 0, 0) n then
                ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                    ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                  (freeCubeWithField n (seq.β k) (seq.β_pos k).le (fun _ => seq.h k)).prob σ
              else 0)
              Filter.atTop
              (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) →
      -- `[DSS, Cor. 1.3]` in every free cube & every constant field `h_val`
      (∀ (k n : ℕ) (h_val : ℝ) (i j : ↥(cubePts (0, 0, 0) n)),
        let M := freeCubeWithField n (seq.β k) (seq.β_pos k).le (fun _ => h_val)
        0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
        M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_β k (i.1 - j.1)) →
      -- `∑ G_β ≤ χ`
      (∀ (k : ℕ) (S_box : Finset (ℤ × ℤ × ℤ)), ∑ v ∈ S_box, G_β k v ≤ seq.χ k) →
      -- Scales & `[Hot]` for `k ≥ k₂`
      (∀ l : ℕ, 1 ≤ l → 0 < A l ∧ c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
        seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l)) →
      (∀ k ≥ k₂,
        c_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ≤ seq.χ k ∧
        seq.χ k ≤ C_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ∧
        ∀ v : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist v 0 →
          G_β k v ≤ C_hot * A (seq.R k) * Real.exp (-c_hot * (eucDist v 0 / (seq.R k : ℝ)))) →
      -- Conclusions: `(2.2)` for `μ_k` (`k ≥ k₂`) AND `S ≍ s_R` (`k ≥ k₂`)
      (∀ k ≥ k₂,
        (∀ i : ℤ × ℤ × ℤ,
          |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ |u| * seq.S k / (seq.R k : ℝ) ^ 3) ∧
        (∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist i j →
          4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
            (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤
            C_hot * A (seq.R k) * Real.exp (-c_hot * (eucDist i j / (seq.R k : ℝ))))) ∧
      ∃ (c_S C_S : ℝ), 0 < c_S ∧ 0 < C_S ∧
        ∀ k ≥ k₂, c_S * seq.s_scale (seq.R k) ≤ seq.S k ∧ seq.S k ≤ C_S * seq.s_scale (seq.R k)) ∧
    -- Clause A3: row sum of the piecewise kernel, and the bulk Schur variance and second-moment bound
    ((∀ (C_G C_A C_22 c_22 p_plus : ℝ),
        0 < C_G → 0 < C_A → 0 < C_22 → 0 < c_22 → 0 < p_plus → p_plus < 3 / 2 →
        ∃ C_row : ℝ, 0 < C_row ∧
          ∀ (R : ℕ) (A : ℕ → ℝ) (G_c : (ℤ × ℤ × ℤ) → ℝ),
            1 ≤ R → (∀ l : ℕ, 1 ≤ l → 0 < A l) →
            (∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧
              G_c v ≤ C_G * A (max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)))) →
            (∀ l : ℕ, 1 ≤ l → l ≤ R → A l / A R ≤ C_A * ((R : ℝ) / (l : ℝ)) ^ p_plus) →
            let G : (ℤ × ℤ × ℤ) → ℝ := fun v =>
              if eucDist v 0 < (R : ℝ) then G_c v
              else C_22 * A R * Real.exp (-c_22 * (eucDist v 0 / (R : ℝ)))
            ∀ (Λ : Finset (ℤ × ℤ × ℤ)), ∀ i ∈ Λ,
              ∑ j ∈ Λ, G (i - j) ≤ C_row * (R : ℝ) ^ 3 * A R) ∧
     (∀ (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
        [@MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi μ]
        (L R : ℕ) (S C_row c_S A_R : ℝ) (G : (ℤ × ℤ × ℤ) → ℝ) (f : (ℝ × ℝ × ℝ) → ℝ),
        1 ≤ R → 0 < S → 0 ≤ C_row → 0 < c_S → 0 ≤ A_R → c_S * (R : ℝ) ^ 6 * A_R ≤ S ^ 2 →
        (∀ v, 0 ≤ G v ∧ G (-v) = G v) →
        let Q_LR := cubePts (0, 0, 0) (L * R)
        let covSpin : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun i j =>
          4 * ((μ {σ | σ i = true ∧ σ j = true}).toReal -
            (μ {σ | σ i = true}).toReal * (μ {σ | σ j = true}).toReal)
        (∀ i ∈ Q_LR, ∀ j ∈ Q_LR, 0 ≤ covSpin i j ∧ covSpin i j ≤ G (i - j)) →
        (∀ i ∈ Q_LR, ∑ j ∈ Q_LR, G (i - j) ≤ C_row * (R : ℝ) ^ 3 * A_R) →
        let pt : (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun i =>
          ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
        let Xμ : ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun σ =>
          S⁻¹ * ∑ i ∈ Q_LR, f (pt i) * spinVal (σ i)
        let meshL2 : ℝ := (1 / (R : ℝ) ^ 3) * ∑ i ∈ Q_LR, (f (pt i)) ^ 2
        let meshL1 : ℝ := (1 / (R : ℝ) ^ 3) * ∑ i ∈ Q_LR, |f (pt i)|
        (∫ σ, (Xμ σ - ∫ τ, Xμ τ ∂μ) ^ 2 ∂μ ≤ (C_row / c_S) * meshL2) ∧
        (∀ C_m : ℝ, 0 ≤ C_m →
          (∀ i ∈ Q_LR, |2 * (μ {σ | σ i = true}).toReal - 1| ≤ C_m * S / (R : ℝ) ^ 3) →
          ∫ σ, (Xμ σ) ^ 2 ∂μ ≤ (C_row / c_S) * meshL2 + (C_m * meshL1) ^ 2))) :=
  Proofs.sec2_g1_connectorA_bulk_law_display22_and_bulk_schur_proof

/-- **The thermal joint limit, and rounding of `ξ_k` to `R_k`** (standalone, Section 2).

1. Let `X_k` be almost surely linear random fields under laws `P_k` and `P0_k`, with uniform
 exponential moments of every real order. Suppose that under `P0_k` the characteristic functionals
 converge to that of `X₀`, and that the characteristic functional under `P_k` differs from that of
 `P0_k` tilted by `exp (u X_k(η_M))` by at most `e_M`, where `e_M → 0` and `e_M` does not depend
 on `k`. Then
 (a) for each `M` the tilted characteristic functionals converge as `k → ∞`;
 (b) the characteristic functionals under `P_k` converge as `k → ∞`, and the limits in (a)
 converge as `M → ∞` to the same functional `charFn_lim`;
 (c) for every almost surely linear field `X` with characteristic functional `charFn_lim`, all
 joint characteristic functions, joint moments and centered log-Laplace transforms of `X_k` under
 `P_k` converge to those of `X`.
2. Let `R_k / ξ_k → 1` and `S_{R_k} / S_{ξ_k} → 1`, and let `f` be continuous with support in
 `[-L, L]³`. Put `f_k x = (S_{R_k} / S_{ξ_k}) f((R_k / ξ_k) x)`. If the smears of continuous
 functions supported in a box are square-integrable and satisfy the second-moment bound
 `E[X_k(g)²] ≤ C (‖g‖²_{L², mesh} + ‖g‖²_{L¹, mesh})`, then `E[(X_k(f_k) - X_k(f))²] → 0`, and the
 difference of the characteristic functions of `X_k(f_k)` and `X_k(f)` tends to `0`.
 Square-integrability is a separate hypothesis because the integral of a function that is not
 integrable is `0` by convention, so the bound alone says nothing about such smears. -/
theorem sec2_g1_connectorB_thermal_joint_limit_and_xi_rounding :
    -- Clause B1: Thermal regime joint charFun & joint-moment convergence (`(K2)`)
    (∀ {Test : Type} [AddCommGroup Test] [Module ℝ Test]
      {Ω_k : ℕ → Type} [∀ k, MeasurableSpace (Ω_k k)]
      (P_k P0_k : ∀ k, MeasureTheory.Measure (Ω_k k))
      [∀ k, MeasureTheory.IsProbabilityMeasure (P_k k)]
      [∀ k, MeasureTheory.IsProbabilityMeasure (P0_k k)]
      {Ω₀ : Type} [MeasurableSpace Ω₀]
      (P₀ : MeasureTheory.Measure Ω₀) [MeasureTheory.IsProbabilityMeasure P₀]
      (X_k : ∀ k, Test → Ω_k k → ℝ)
      (X₀ : Test → Ω₀ → ℝ)
      (u : ℝ) (η : ℕ → Test),
      -- Measurability & a.e. linearity
      (∀ k f, Measurable (X_k k f)) →
      (∀ f, Measurable (X₀ f)) →
      (∀ k (a b : ℝ) (f g : Test),
        (fun ω => X_k k (a • f + b • g) ω) =ᵐ[P_k k] (fun ω => a * X_k k f ω + b * X_k k g ω)) →
      (∀ k (a b : ℝ) (f g : Test),
        (fun ω => X_k k (a • f + b • g) ω) =ᵐ[P0_k k] (fun ω => a * X_k k f ω + b * X_k k g ω)) →
      (∀ (a b : ℝ) (f g : Test),
        (fun ω => X₀ (a • f + b • g) ω) =ᵐ[P₀] (fun ω => a * X₀ f ω + b * X₀ g ω)) →
      -- `[Hot, Theorem 1.1]`: zero-field characteristic functional convergence
      (∀ f : Test, Filter.Tendsto
        (fun k => ∫ ω, Complex.exp (Complex.I * (X_k k f ω : ℂ)) ∂(P0_k k))
        Filter.atTop
        (nhds (∫ ω, Complex.exp (Complex.I * (X₀ f ω : ℂ)) ∂P₀))) →
      -- Uniform exponential moments of all real orders under `P0_k` and `P_k`
      (∀ (f : Test) (a : ℝ), ∃ M : ℝ, ∀ k : ℕ,
        MeasureTheory.Integrable (fun ω => Real.exp (a * X_k k f ω)) (P0_k k) ∧
        ∫ ω, Real.exp (a * X_k k f ω) ∂(P0_k k) ≤ M) →
      (∀ (f : Test) (a : ℝ), ∃ M : ℝ, ∀ k : ℕ,
        MeasureTheory.Integrable (fun ω => Real.exp (a * X_k k f ω)) (P_k k) ∧
        ∫ ω, Real.exp (a * X_k k f ω) ∂(P_k k) ≤ M) →
      -- Uniform cutoff error between `P_k` and the `M`-cutoff tilt of `P0_k` (from Step 3 Clause 4)
      let charFn_k : ℕ → Test → ℂ := fun k f =>
        ∫ ω, Complex.exp (Complex.I * (X_k k f ω : ℂ)) ∂(P_k k)
      let charFn_k_M : ℕ → ℕ → Test → ℂ := fun k M f =>
        (∫ ω, Complex.exp (Complex.I * (X_k k f ω : ℂ)) *
          ((Real.exp (u * X_k k (η M) ω) : ℝ) : ℂ) ∂(P0_k k)) /
        ((∫ ω, Real.exp (u * X_k k (η M) ω) ∂(P0_k k) : ℝ) : ℂ)
      let charFn_lim_M : ℕ → Test → ℂ := fun M f =>
        (∫ ω, Complex.exp (Complex.I * (X₀ f ω : ℂ)) *
          ((Real.exp (u * X₀ (η M) ω) : ℝ) : ℂ) ∂P₀) /
        ((∫ ω, Real.exp (u * X₀ (η M) ω) ∂P₀ : ℝ) : ℂ)
      (∀ f : Test, ∃ e : ℕ → ℝ, Filter.Tendsto e Filter.atTop (nhds 0) ∧
        ∀ k M : ℕ, ‖charFn_k k f - charFn_k_M k M f‖ ≤ e M) →
      -- Conclusions (independent of any continuity theorem):
      -- (1) Fixed-cutoff convergence `charFn_k_M k M f → charFn_lim_M M f`
      (∀ M f, Filter.Tendsto (fun k => charFn_k_M k M f) Filter.atTop (nhds (charFn_lim_M M f))) ∧
      -- (2) Pointwise limit `charFn_lim f` of BOTH `charFn_k k f` and `charFn_lim_M M f`
      (∃ charFn_lim : Test → ℂ,
        (∀ f, Filter.Tendsto (fun k => charFn_k k f) Filter.atTop (nhds (charFn_lim f))) ∧
        (∀ f, Filter.Tendsto (fun M => charFn_lim_M M f) Filter.atTop (nhds (charFn_lim f))) ∧
        -- (3) Given any limit probability space `(Ω, P, X)` realizing `charFn_lim`
        -- (supplied by the nuclear Schwartz continuity theorem), ALL joint charFns, joint moments,
        -- and log-Laplace transforms converge
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure P] (X : Test → Ω → ℝ),
          (∀ f, Measurable (X f)) →
          (∀ (a b : ℝ) (f g : Test),
            (fun ω => X (a • f + b • g) ω) =ᵐ[P] (fun ω => a * X f ω + b * X g ω)) →
          (∀ f, ∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂P = charFn_lim f) →
          (∀ (d : ℕ) (g : Fin d → Test) (t : Fin d → ℝ),
            Filter.Tendsto
              (fun k => ∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_k k (g l) ω : ℝ) : ℂ)) ∂(P_k k))
              Filter.atTop
              (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X (g l) ω : ℝ) : ℂ)) ∂P))) ∧
          (∀ (d : ℕ) (g : Fin d → Test),
            Filter.Tendsto
              (fun k => ∫ ω, ∏ l : Fin d, X_k k (g l) ω ∂(P_k k))
              Filter.atTop
              (nhds (∫ ω, ∏ l : Fin d, X (g l) ω ∂P))) ∧
          (∀ f : Test,
            Filter.Tendsto
              (fun k => Real.log (∫ ω, Real.exp (X_k k f ω - ∫ ω', X_k k f ω' ∂(P_k k)) ∂(P_k k)))
              Filter.atTop
              (nhds (Real.log (∫ ω, Real.exp (X f ω - ∫ ω', X f ω' ∂P) ∂P)))))) ∧
    -- Clause B2: Rounding `ξ_k` to `R_k` (`P256–261`) under the `(K3)` second-moment bound
    (∀ {Ω_k : ℕ → Type} [∀ k, MeasurableSpace (Ω_k k)]
      (P_k : ∀ k, MeasureTheory.Measure (Ω_k k))
      [∀ k, MeasureTheory.IsProbabilityMeasure (P_k k)]
      (R : ℕ → ℕ) (ξ S_R S_ξ : ℕ → ℝ) (C_K3 : ℝ)
      (X_k : ∀ k, ((ℝ × ℝ × ℝ) → ℝ) → Ω_k k → ℝ),
      (∀ k, 1 ≤ R k) → (∀ k, 0 < ξ k) → (∀ k, 0 < S_R k) → (∀ k, 0 < S_ξ k) → 0 ≤ C_K3 →
      Filter.Tendsto R Filter.atTop Filter.atTop →
      Filter.Tendsto (fun k => (R k : ℝ) / ξ k) Filter.atTop (nhds 1) →
      Filter.Tendsto (fun k => S_R k / S_ξ k) Filter.atTop (nhds 1) →
      (∀ k f, Measurable (X_k k f)) →
      (∀ (k B : ℕ) (f g : (ℝ × ℝ × ℝ) → ℝ),
        (∀ x : ℝ × ℝ × ℝ, (B : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → f x = 0) →
        (∀ x : ℝ × ℝ × ℝ, (B : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
        (fun ω => X_k k (fun x => f x - g x) ω) =ᵐ[P_k k] (fun ω => X_k k f ω - X_k k g ω)) →
      let cubePts : ℕ → Finset (ℤ × ℤ × ℤ) := fun r =>
        Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)
      let meshL2 : ℕ → ℕ → ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun k B g =>
        ((R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ cubePts (B * R k),
          (g ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)) ^ 2
      let meshL1 : ℕ → ℕ → ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun k B g =>
        ((R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ cubePts (B * R k),
          |g ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)|
      -- square-integrability of these smears (without it the bound `(K3)` on the integral is vacuous)
      (∀ (k B : ℕ) (g : (ℝ × ℝ × ℝ) → ℝ), Continuous g →
        (∀ x : ℝ × ℝ × ℝ, (B : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
        MeasureTheory.Integrable (fun ω => (X_k k g ω) ^ 2) (P_k k)) →
      -- `(K3)` second-moment bound for continuous tests supported in `[-B, B]³`
      (∀ (k B : ℕ) (g : (ℝ × ℝ × ℝ) → ℝ), Continuous g →
        (∀ x : ℝ × ℝ × ℝ, (B : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
        ∫ ω, (X_k k g ω) ^ 2 ∂(P_k k) ≤ C_K3 * (meshL2 k B g + (meshL1 k B g) ^ 2)) →
      ∀ (L : ℕ) (f : (ℝ × ℝ × ℝ) → ℝ), 1 ≤ L → Continuous f →
        (∀ x : ℝ × ℝ × ℝ, (L : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → f x = 0) →
        let f_dil : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
          (S_R k / S_ξ k) * f ((R k : ℝ) / ξ k * x.1, (R k : ℝ) / ξ k * x.2.1, (R k : ℝ) / ξ k * x.2.2)
        Filter.Tendsto (fun k => ∫ ω, (X_k k (f_dil k) ω - X_k k f ω) ^ 2 ∂(P_k k))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k =>
          (∫ ω, Complex.exp (Complex.I * (X_k k (f_dil k) ω : ℂ)) ∂(P_k k)) -
          (∫ ω, Complex.exp (Complex.I * (X_k k f ω : ℂ)) ∂(P_k k)))
          Filter.atTop (nhds 0)) :=
  Proofs.sec2_g1_connectorB_thermal_joint_limit_and_xi_rounding_proof

theorem sec2_g1_connectorD_schwartz_extension :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let norm3 : (ℝ × ℝ × ℝ) → ℝ := fun x => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
    let pt : ℕ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let w_wt : (ℝ × ℝ × ℝ) → ℝ := fun x => (1 + norm3 x) ^ (-(4 : ℝ))
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let matApply : Matrix (Fin 3) (Fin 3) ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun O x =>
      (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2,
       O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
       O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)
    let IsEuclMap : ((ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) → Prop := fun T =>
      (∃ a : ℝ × ℝ × ℝ, T = trans3 a) ∨
      T = refl3 ∨
      (∃ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 ∧ O.det = 1 ∧ T = matApply O)
    -- Clause D1: From (C3) scale bounds alone, `s_R^{-2} ∑_{Q_N} w(i/R) w(j/R) G_c(i - j) ≤ M_K`
    -- uniformly in `R ≥ 1` and `N` (split at `|i - j| = R`)
    ((∀ (C_G c_A C_A p_minus p_plus c_s : ℝ),
        0 < C_G → 0 < c_A → 0 < C_A → 0 < p_minus → p_minus ≤ p_plus → p_plus < 3 / 2 → 0 < c_s →
        ∃ M_K : ℝ, 0 ≤ M_K ∧
          ∀ (R N : ℕ) (A : ℕ → ℝ) (s_R : ℝ) (G_c : (ℤ × ℤ × ℤ) → ℝ),
            1 ≤ R → 0 < s_R →
            (∀ l : ℕ, 1 ≤ l → 0 < A l) →
            (∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧
              G_c v ≤ C_G * A (max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)))) →
            (∀ l L : ℕ, 1 ≤ l → l ≤ L →
              c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
              A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) →
            c_s * (R : ℝ) ^ 3 * Real.sqrt (A R) ≤ s_R →
            (1 / s_R ^ 2) * ∑ i ∈ cubePts (0, 0, 0) N, ∑ j ∈ cubePts (0, 0, 0) N,
              w_wt (pt R i) * w_wt (pt R j) * G_c (i - j) ≤ M_K) ∧
     -- Clauses D2 & D3: Extension of `X_k` and `P` from `IsTest` to all `SchwartzMap (ℝ × ℝ × ℝ) ℝ`
     (∀ (Δ C_K3 C_proxy C_var c_mean : ℝ)
        (R : ℕ → ℕ) (S : ℕ → ℝ)
        (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
        [∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
        (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
        [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P],
        1 / 2 < Δ → Δ < 3 / 4 → 0 ≤ C_K3 → 0 ≤ C_proxy → 0 ≤ C_var →
        (∀ k, 1 ≤ R k) → Filter.Tendsto R Filter.atTop Filter.atTop → (∀ k, 0 < S k) →
        let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
          (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
        let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
          ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
        -- Finite-box and absolutely-convergent full-lattice smears for any Schwartz test
        let X_box : ℕ → ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k L f σ =>
          (S k)⁻¹ * ∑ i ∈ cubePts (0, 0, 0) (L * R k), f (pt (R k) i) * spinVal (σ i)
        let X_k : ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k f σ =>
          (S k)⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt (R k) i) * spinVal (σ i)
        -- Box-level uniform `(K3)` second-moment bound (from Connector A3 directly!)
        (∀ (k L : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          ∫ σ, (X_box k L f σ) ^ 2 ∂(μ k) ≤
            C_K3 * ((((R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ cubePts (0, 0, 0) (L * R k), (f (pt (R k) i)) ^ 2) +
              ((((R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ cubePts (0, 0, 0) (L * R k), |f (pt (R k) i)|) ^ 2))) →
        -- Box-level uniform exponential moment bound across ALL `k` AND `L` (from Step 3 + D1!)
        (∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (a : ℝ), ∃ M_exp : ℝ, ∀ (k L : ℕ),
          MeasureTheory.Integrable (fun σ => Real.exp (a * X_box k L f σ)) (μ k) ∧
          ∫ σ, Real.exp (a * X_box k L f σ) ∂(μ k) ≤ M_exp) →
        -- Existing limit law `P` on `IsTest` (from Connector C): a.e. linear, joint charFns,
        -- `(2.1)`, `(2.2)`, `E ω(g) = c_mean * ∫ g`, and Euclidean invariance
        (∀ (a b : ℝ) (g1 g2 : (ℝ × ℝ × ℝ) → ℝ), IsTest g1 → IsTest g2 →
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * g1 x + b * g2 x)) =ᵐ[P]
            (fun ω => a * ω g1 + b * ω g2)) →
        (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          (∀ l, HasCompactSupport ((g l : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ)) →
          ∀ t : Fin d → ℝ,
            Filter.Tendsto
              (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_k k (g l) σ : ℝ) : ℂ)) ∂(μ k))
              Filter.atTop
              (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) →
        (∀ g : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
          HasCompactSupport ((g : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
          Real.log (∫ ω, Real.exp (ω g - ∫ ω', ω' g ∂P) ∂P) ≤ C_proxy * I_cont (fun x => |g x|) ∧
          (∫ ω, (ω g - ∫ ω', ω' g ∂P) ^ 2 ∂P) ≤ C_var * ∫ x : ℝ × ℝ × ℝ, (g x) ^ 2 ∂MeasureTheory.volume ∧
          (∫ ω, ω g ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, g x ∂MeasureTheory.volume) →
        (∀ (T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)), IsEuclMap T →
          ∀ g : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
            HasCompactSupport ((g : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
            (∫ ω, Complex.exp (Complex.I * (ω (fun x => g (T x)) : ℂ)) ∂P) =
              ∫ ω, Complex.exp (Complex.I * (ω g : ℂ)) ∂P) →
        -- Conclusions D2 & D3: extended field `X_bar` over ALL `SchwartzMap (ℝ × ℝ × ℝ) ℝ` on `(Ω, P)`
        ∃ X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ,
          (∀ f, AEMeasurable (X_bar f) P) ∧
          (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
            HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
            X_bar f =ᵐ[P] (fun ω => ω f)) ∧
          (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
            X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) ∧
          (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
            Filter.Tendsto
              (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_k k (g l) σ : ℝ) : ℂ)) ∂(μ k))
              Filter.atTop
              (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P))) ∧
          (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
            Filter.Tendsto
              (fun k => ∫ σ, ∏ l : Fin d, X_k k (g l) σ ∂(μ k))
              Filter.atTop
              (nhds (∫ ω, ∏ l : Fin d, X_bar (g l) ω ∂P))) ∧
          (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
            (∀ a : ℝ, MeasureTheory.Integrable
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
            Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
              C_proxy * I_cont (fun x => |f x|) ∧
            (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
              C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
            (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) ∧
          (∀ (T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)), IsEuclMap T →
            ∀ (f f' : SchwartzMap (ℝ × ℝ × ℝ) ℝ), (∀ x, f' x = f (T x)) →
              (∫ ω, Complex.exp (Complex.I * (X_bar f' ω : ℂ)) ∂P) =
                ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P))) :=
  Proofs.sec2_g1_connectorD_schwartz_extension_proof

/-- From positive finite marginals, the free-cube limits and Theorem 3.1 for the laws `μ_k`,
this derives the three inputs of `sec4_groups3_and_4_closed_from_gibbs_huang_and_thm31`: the Gibbs
property on every cube, finite-volume approximation of all finite marginals, and Theorem 3.1 at
`b = 1`. Positive marginals, the limits and Theorem 3.1 are hypotheses here. -/
theorem sec4_connectorE_J1_and_thm31_to_I1_I2_I4
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (hm : 0 < m)
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [∀ k : ℕ, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    -- `(J1)` positive finite marginals & free-cube exhaustion `M_{k,n} → μ_k` (exact text of Section 3 Closing)
    (hJ1_pos_and_exhaust :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let freeCubeModel : ℕ → ∀ (n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun k _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        0 < (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
        ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
          ∀ (τ : SpinConfig ↥S),
            Filter.Tendsto (fun n =>
              if hS : S ⊆ cubePts (0, 0, 0) n then
                ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                    ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                  (freeCubeModel k n).prob σ
              else 0)
              Filter.atTop
              (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))))
    -- Theorem 3.1 conclusion of `sec3_group2_closed_theorem31_from_J1_to_J7` (`Wave10Group2Closing`)
    (hThm31_g2 :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let EventB_b : ℝ → ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun b R x =>
        {A | ∃ Af : Finset (SpinConfig ↥(cubePts x (Nat.ceil (b * (R : ℝ))))),
          A = {σ | (fun v : ↥(cubePts x (Nat.ceil (b * (R : ℝ)))) => σ v.1) ∈ Af}}
      let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
        {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
          (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
            ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
          D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
      ∀ (b ν : ℝ), 0 < b → 0 < ν → ν < m →
        ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
          ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
            ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
              A ∈ EventB_b b (seq.R k) x →
              @MeasurableSet ((ℤ × ℤ × ℤ) → Bool)
                (MeasurableSpace.generateFrom (FinCylU_Z3 (seq.R k) d x)) D →
              0 < (μ k A).toReal → 0 < (μ k D).toReal →
              0 < (μ k (A ∩ D)).toReal ∧
              |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
                C * Real.exp (-ν * d)) :
    -- Conclusions: exact `(I1)`, `(I2)`, and `(I4)` of Section Section `#139`!
    -- (I1) Gibbs DLR equation on every cube `Q_r(x)` (`r ≥ 1`)
    (let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
       Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
         Finset.Icc (x.2.2 - r) (x.2.2 + r)
     let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
       (cubePts x r).filter (fun y =>
         |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
     let cubeInt : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
       (cubePts x r).filter (fun y =>
         |y.1 - x.1| < (r : ℤ) ∧ |y.2.1 - x.2.1| < (r : ℤ) ∧ |y.2.2 - x.2.2| < (r : ℤ))
     let freeCubeModel : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ),
         FiniteIsingModel ↥(cubePts x r) := fun k _ _ =>
       { J := fun u v =>
           if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
           then seq.β k else 0
         h := fun _ => seq.h k
         J_symm := fun u v =>
           congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b)
               (congrArg₂ (fun a b : ℤ => a + b)
                 (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
               (abs_sub_comm u.1.2.2 v.1.2.2))
         J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
         J_diag := fun u =>
           (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b)
               (congrArg₂ (fun a b : ℤ => a + b)
                 ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                 ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
               ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
             (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
     ∀ (k : ℕ) (x : ℤ × ℤ × ℤ) (r : ℕ), 1 ≤ r →
       ∀ (b : SpinConfig ↥(cubeFaces x r)) (E_set : Finset (SpinConfig ↥(cubeInt x r))),
         0 < (μ k {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal ∧
         (μ k ({σ | (fun v : ↥(cubeInt x r) => σ v.1) ∈ E_set} ∩
               {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v})).toReal /
           (μ k {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal =
         (freeCubeModel k x r).condExpect
           ((Finset.univ : Finset ↥(cubePts x r)).filter (fun u => u.1 ∈ cubeFaces x r))
           (fun u => b ⟨u.1, (Finset.mem_filter.mp u.2).2⟩)
           (fun τ => if (fun v : ↥(cubeInt x r) =>
             τ ⟨v.1, (Finset.mem_filter.mp v.2).1⟩) ∈ E_set then (1 : ℝ) else 0)) ∧
    -- (I2) Finite-volume ferromagnetic Ising marginals on `↥B_fin ⊕ ↥U_fin ⊕ Ext n`
    (∀ (k : ℕ) (B_fin U_fin : Finset (ℤ × ℤ × ℤ)), Disjoint B_fin U_fin →
      (∀ (i : SpinConfig ↥B_fin) (j : SpinConfig ↥U_fin),
        0 < (μ k {σ | (∀ v : ↥B_fin, σ v.1 = i v) ∧ (∀ v : ↥U_fin, σ v.1 = j v)}).toReal) ∧
      ∃ (Ext : ℕ → Type) (_ : ∀ n, Fintype (Ext n)) (_ : ∀ n, DecidableEq (Ext n))
        (M_n : ∀ n, FiniteIsingModel (↥B_fin ⊕ ↥U_fin ⊕ Ext n)),
        ∀ (i : SpinConfig ↥B_fin) (j : SpinConfig ↥U_fin),
          Filter.Tendsto (fun n =>
            let B_s : Finset (↥B_fin ⊕ ↥U_fin ⊕ Ext n) :=
              Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
            let U_s : Finset (↥B_fin ⊕ ↥U_fin ⊕ Ext n) :=
              Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                Sum.inr_injective.comp Sum.inl_injective⟩
            let i_s : SpinConfig B_s := fun v => Sum.elim i (fun _ => false) v.1
            let j_s : SpinConfig U_s := fun v =>
              Sum.elim (fun _ => false) (Sum.elim j (fun _ => false)) v.1
            (M_n n).jointMarginalProb B_s U_s i_s j_s)
            Filter.atTop
            (nhds ((μ k {σ | (∀ v : ↥B_fin, σ v.1 = i v) ∧
              (∀ v : ↥U_fin, σ v.1 = j v)}).toReal))) ∧
    -- (I4) Printed Theorem 3.1 at `b = 1` on `EventB_Z3` and `FinCylU_Z3`
    (let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
       Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
         Finset.Icc (x.2.2 - r) (x.2.2 + r)
     let EventB_Z3 : ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R x =>
       {A | ∃ Af : Finset (SpinConfig ↥(cubePts x R)),
         A = {σ | (fun v : ↥(cubePts x R) => σ v.1) ∈ Af}}
     let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
       {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
         (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
           ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
         D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
     ∀ ν : ℝ, 0 < ν → ν < m →
       ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
         ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
           ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
             A ∈ EventB_Z3 (seq.R k) x → D ∈ FinCylU_Z3 (seq.R k) d x →
             0 < (μ k A).toReal → 0 < (μ k D).toReal →
             0 < (μ k (A ∩ D)).toReal ∧
             |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
               C * Real.exp (-ν * d)) :=
  Proofs.sec4_connectorE_J1_and_thm31_to_I1_I2_I4_proof m hm μ hJ1_pos_and_exhaust hThm31_g2

set_option linter.unusedVariables false in
theorem sec2_group1_closed_theorem21_from_cited_inputs
    (reg : Regime) (seq : RegimeSequence reg)
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (A : ℕ → ℝ) :
    -- Concrete geometric & functional primitives
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      (cubePts c r).filter (fun y =>
        |y.1 - c.1| = (r : ℤ) ∨ |y.2.1 - c.2.1| = (r : ℤ) ∨ |y.2.2 - c.2.2| = (r : ℤ))
    let freeCubeGen : ∀ (n : ℕ) (β : ℝ), 0 ≤ β → (↥(cubePts (0, 0, 0) n) → ℝ) →
        FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun _ β hβ h_ext =>
      { J := fun u v =>
          if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
          then β else 0
        h := h_ext
        J_symm := fun u v =>
          congrArg (fun z : ℤ => if z = 1 then β else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
              (abs_sub_comm u.1.2.2 v.1.2.2))
        J_nonneg := fun _ _ => ite_nonneg hβ le_rfl
        J_diag := fun u =>
          (congrArg (fun z : ℤ => if z = 1 then β else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
              ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
            (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
    let freeCubeWithField : ∀ (k n : ℕ), (↥(cubePts (0, 0, 0) n) → ℝ) →
        FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun k n h_ext => freeCubeGen n (seq.β k) (seq.β_pos k).le h_ext
    let freeCubeModel : ∀ (k n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun k n => freeCubeWithField k n (fun _ => seq.h k)
    let lift : ∀ (n : ℕ), Finset (ℤ × ℤ × ℤ) → Finset ↥(cubePts (0, 0, 0) n) :=
      fun _ B => Finset.univ.filter (fun v => v.1 ∈ B)
    let pmDiff : ∀ (β : ℝ), 0 ≤ β → ℝ → ∀ (n : ℕ) (v : ℤ × ℤ × ℤ),
        v ∈ cubePts (0, 0, 0) (n + 1) → ℝ := fun β hβ h_val n v hv1 =>
      let M := freeCubeGen (n + 1) β hβ (fun _ => h_val)
      let F_bd := lift (n + 1) (cubeFaces (0, 0, 0) (n + 1))
      M.condExpect F_bd (fun _ => true) (fun σ => spinVal (σ ⟨v, hv1⟩)) -
      M.condExpect F_bd (fun _ => false) (fun σ => spinVal (σ ⟨v, hv1⟩))
    let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
      Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
        ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
    let sqNorm : (ℤ × ℤ × ℤ) → ℝ := fun v =>
      (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2 : ℝ) ^ 2
    let norm3 : (ℝ × ℝ × ℝ) → ℝ := fun x => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let matApply : Matrix (Fin 3) (Fin 3) ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun O x =>
      (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2,
       O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
       O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    let pt : ℕ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let ptReal : ℝ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun L i =>
      ((i.1 : ℝ) / L, (i.2.1 : ℝ) / L, (i.2.2 : ℝ) / L)
    -- Concrete lattice smear `(S_k)⁻¹ ∑ᶠ i, f(i / R_k) σ_i` (zero Classical.choose!)
    let smearInf : ∀ (k : ℕ), ((ℝ × ℝ × ℝ) → ℝ) → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k f σ =>
      (seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    -- (C1) Three separate cited facts: [DSS, Thm 1.1], Griffiths, and [ADS]
    ((∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)),
        pmDiff (seq.β k) (seq.β_pos k).le (seq.h k) n v hv1 ≤
          pmDiff (seq.β k) (seq.β_pos k).le 0 n v hv1) ∧
      (∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)),
        pmDiff (seq.β k) (seq.β_pos k).le 0 n v hv1 ≤
          pmDiff seq.β_c seq.hβc.le 0 n v hv1) ∧
      (∀ v : ℤ × ℤ × ℤ, ∃ m_seq : ℕ → ℝ, Filter.Tendsto m_seq Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, v ∈ cubePts (0, 0, 0) n → ∀ hv1 : v ∈ cubePts (0, 0, 0) (n + 1),
          pmDiff seq.β_c seq.hβc.le 0 n v hv1 ≤ 2 * m_seq n)) →
    -- (C2) [DSS, Cor. 1.3]: `0 ≤ Cov ≤ G_c` AND `Cov ≤ G_β k` in EVERY external field `h_ext`
    ((∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧ G_c (-v) = G_c v) ∧
      (∀ (k n : ℕ) (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ) (i j : ↥(cubePts (0, 0, 0) n)),
        let M := freeCubeWithField k n h_ext
        0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
        M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1) ∧
        M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_β k (i.1 - j.1))) →
    -- (C3) Scales (`[Huang]`, `[Mag §2]`, `[Therm (1.3)-(1.5)]`) + finite Gaussian sum bounds using `s_r²`
    (∃ (c_G C_G c_A C_A p_minus p_plus c_s C_s : ℝ),
      0 < c_G ∧ 0 < C_G ∧ 0 < c_A ∧ 0 < C_A ∧
      0 < p_minus ∧ p_minus ≤ p_plus ∧ p_plus < 3 / 2 ∧
      0 < c_s ∧ 0 < C_s ∧
      (∀ l : ℕ, 1 ≤ l → 0 < A l ∧ 0 < seq.s_scale l) ∧
      (∀ v : ℤ × ℤ × ℤ,
        let d := max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))
        c_G * A d ≤ G_c v ∧ G_c v ≤ C_G * A d) ∧
      (∀ l L : ℕ, 1 ≤ l → l ≤ L →
        c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
        A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) ∧
      (∀ (r N : ℕ), 1 ≤ r →
        (∑ i ∈ cubePts (0, 0, 0) N, ∑ j ∈ cubePts (0, 0, 0) N,
          Real.exp (-((sqNorm i + sqNorm j) / (r : ℝ) ^ 2)) * G_c (i - j)) ≤
            (seq.s_scale r) ^ 2) ∧
      (∀ l : ℕ, 1 ≤ l →
        c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
        seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l))) →
    -- (C4) [Huang, Theorem 1.1]: critical pair sum limit AND critical field `Φ` (moments, mean 0, 2-pt kernel `c_Φ |x-y|^{-2Δ}`, strictly negative 4th cumulant)
    (∃ (C_crit c_Φ : ℝ)
      (P_Φ : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P_Φ),
      0 ≤ C_crit ∧ 0 < c_Φ ∧
      (∀ g : (ℝ × ℝ × ℝ) → ℝ, IsTest g → (∀ x, 0 ≤ g x) →
        ∀ L : ℕ, (∀ x : ℝ × ℝ × ℝ, (L : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
          Filter.Tendsto (fun k =>
            (1 / (seq.s_scale (seq.R k)) ^ 2) *
              ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), ∑ j ∈ cubePts (0, 0, 0) (L * seq.R k),
                g (pt (seq.R k) i) * g (pt (seq.R k) j) * G_c (i - j))
            Filter.atTop (nhds (C_crit * I_cont g))) ∧
      (∀ f, IsTest f → (∫ ω, ω f ∂P_Φ) = 0) ∧
      (∀ f g, IsTest f → IsTest g →
        (∫ ω, ω f * ω g ∂P_Φ) =
          c_Φ * ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), f p.1 * g p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume) ∧
      (∀ f, IsTest f → (∀ x, 0 ≤ f x) → (∃ x, 0 < f x) →
        let a2 := ∫ ω, (ω f) ^ 2 ∂P_Φ
        let a4 := ∫ ω, (ω f) ^ 4 ∂P_Φ
        a4 - 3 * a2 ^ 2 < 0) ∧
      -- (C5) Regime-specific cited inputs (can reference `P_Φ` from `[Huang, Thm 1.1]`)
      (match reg with
      | .thermal _ =>
        -- `[Hot, Prop. 3.3, Thm 7.1, (8.1)]`
        (∃ (c_χ C_χ C_hot c_hot : ℝ) (k₂ : ℕ),
          0 < c_χ ∧ 0 < C_χ ∧ 0 < C_hot ∧ 0 < c_hot ∧
          (∀ (k : ℕ) (S_box : Finset (ℤ × ℤ × ℤ)), ∑ v ∈ S_box, G_β k v ≤ seq.χ k) ∧
          (∀ k ≥ k₂,
            c_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ≤ seq.χ k ∧
            seq.χ k ≤ C_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ∧
            ∀ v : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist v 0 →
              G_β k v ≤ C_hot * A (seq.R k) * Real.exp (-c_hot * (eucDist v 0 / (seq.R k : ℝ))))) ∧
        -- `[Hot, Theorem 1.1]`: zero-field scaling limit `P₀` in units of `ξ` + short-distance convergence in law `b^Δ X⁰(f_b) → c_sd Φ(f)`
        (∃ (P₀ : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
          (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P₀)
          (c_sd : ℝ),
          0 < c_sd ∧
          (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
            (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P₀]
              (fun ω => a * ω f + b * ω g)) ∧
          (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 →
            ∀ f, IsTest f →
              (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P₀) =
                ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀) ∧
          -- Zero-field lattice charFn convergence in units of `ξ` as printed in `[Hot, Thm 1.1]`
          (∀ (μ0 : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
            (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ0 k)) →
            (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
              ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
                ∀ (τ : SpinConfig ↥S),
                  Filter.Tendsto (fun n =>
                    if hS : S ⊆ cubePts (0, 0, 0) n then
                      ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                          ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                        (freeCubeWithField k n (fun _ => 0)).prob σ
                    else 0)
                    Filter.atTop (nhds ((μ0 k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) →
            ∀ f, IsTest f →
              let smearXi : ∀ k : ℕ, ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k σ =>
                (Real.sqrt (seq.χ k * (seq.ξ k) ^ 3))⁻¹ *
                  ∑ᶠ i : ℤ × ℤ × ℤ, f (ptReal (seq.ξ k) i) * spinVal (σ i)
              Filter.Tendsto
                (fun k => ∫ σ, Complex.exp (Complex.I * (smearXi k σ : ℂ)) ∂(μ0 k))
                Filter.atTop (nhds (∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀))) ∧
          -- Short-distance convergence in law `[Hot, Thm 1.1]`: `b^Δ X⁰(f_b) → c_sd Φ(f)`
          (∀ f, IsTest f → ∀ (b : ℕ → ℝ), (∀ n, 0 < b n) → Filter.Tendsto b Filter.atTop (nhds 0) →
            let fb : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun n x =>
              (b n) ^ (-3 : ℤ) * f (x.1 / b n, x.2.1 / b n, x.2.2 / b n)
            Filter.Tendsto
              (fun n => ∫ ω, Complex.exp (Complex.I * (((b n) ^ Δ * ω (fb n) : ℝ) : ℂ)) ∂P₀)
              Filter.atTop
              (nhds (∫ ω, Complex.exp (Complex.I * ((c_sd * ω f : ℝ) : ℂ)) ∂P_Φ)))) ∧
        -- Outside named input: Bochner–Minlos continuity theorem WITH explicit continuity at 0
        (∀ (φ_lim : ((ℝ × ℝ × ℝ) → ℝ) → ℂ)
          (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
          (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)) →
          (∀ f, IsTest f → Filter.Tendsto
            (fun k => ∫ σ, Complex.exp (Complex.I * (smearInf k f σ : ℂ)) ∂(μ k))
            Filter.atTop (nhds (φ_lim f))) →
          (∃ C : ℝ, ∀ f, IsTest f →
            ‖φ_lim f - 1‖ ≤ C * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
              ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume)) →
          ∃ (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
            (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P),
            (∀ f, ¬ IsTest f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧
            (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
                (fun ω => a * ω f + b * ω g)) ∧
            (∀ f, IsTest f → ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P = φ_lim f))
      | .magnetic _ _ =>
        -- `[Mag, Theorems 1.1 & 1.2, (1.3), (2.3), proof of Theorem 1.1]`
        (∀ (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
          (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)) →
          (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
            ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
              ∀ (τ : SpinConfig ↥S),
                Filter.Tendsto (fun n =>
                  if hS : S ⊆ cubePts (0, 0, 0) n then
                    ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                        ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                      (freeCubeModel k n).prob σ
                  else 0)
                  Filter.atTop (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) →
          -- `[Mag, Thm 1.2, (2.3), (1.3)]`
          (∃ (C_mag c_mag c_lo : ℝ) (k₂ : ℕ),
            0 < C_mag ∧ 0 < c_mag ∧ 0 < c_lo ∧
            ∀ k ≥ k₂,
              (∀ i : ℤ × ℤ × ℤ,
                |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_mag * seq.S k / (seq.R k : ℝ) ^ 3) ∧
              (∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist i j →
                4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                  (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤
                  C_mag * A (seq.R k) * Real.exp (-c_mag * (eucDist i j / (seq.R k : ℝ)))) ∧
              (∀ i j : ℤ × ℤ × ℤ,
                norm3 (pt (seq.R k) i - (0, 0, -2)) ≤ 1 / 2 →
                norm3 (pt (seq.R k) j - (0, 0, 2)) ≤ 1 / 2 →
                c_lo * A (seq.R k) ≤
                  4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                    (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal))) ∧
          -- `[Mag, Theorem 1.1]` & `[Mag, proof of Theorem 1.1]` (4th cumulant)
          (∃ (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
            (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P),
            (∀ f, ¬ IsTest f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧
            (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
                (fun ω => a * ω f + b * ω g)) ∧
            (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
              ∀ t : Fin d → ℝ,
                Filter.Tendsto
                  (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearInf k (g l) σ : ℝ) : ℂ)) ∂(μ k))
                  Filter.atTop
                  (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) ∧
            (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 →
              ∀ f, IsTest f →
                (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P) =
                  ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P) ∧
            (∃ f_ng, IsTest f_ng ∧
              let a1 := ∫ ω, ω f_ng ∂P
              let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
              let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
              let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
              a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0))))) →
    -- =========================================================================
    -- CONCLUSIONS: Concrete Theorem 2.1 (a)-(g) on `IsTest` + (J1), (J6), S ≍ s_R (all k), (J7)!
    -- =========================================================================
    ∃ (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
      (_ : ∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k))
      (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P)
      (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
      (_ : CompleteSpace H_OS)
      (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
      (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
      (m : ℝ),
      -- (0) Bulk laws `μ_k`: `(J1)`, `(J6)`, and `S ≍ s_R` for EVERY `k` (exact fit for Section 3!)
      ((∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
          0 < (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
        (∀ (k : ℕ) (shift : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
          (μ k {σ | ∀ v : ↥S, σ (v.1.1 + shift.1, v.1.2.1 + shift.2.1, v.1.2.2 + shift.2.2) = τ v}).toReal =
            (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
        (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
          (μ k {σ | ∀ v : ↥S, σ (-v.1.1, -v.1.2.1, -v.1.2.2) = τ v}).toReal =
            (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
        (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
          ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
            ∀ (τ : SpinConfig ↥S),
              Filter.Tendsto (fun n =>
                if hS : S ⊆ cubePts (0, 0, 0) n then
                  ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                      ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                    (freeCubeModel k n).prob σ
                else 0)
                Filter.atTop (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) ∧
        (∃ (C_22 c_22 : ℝ) (k₂ : ℕ), 0 < C_22 ∧ 0 < c_22 ∧
          ∀ k ≥ k₂,
            (∀ i : ℤ × ℤ × ℤ,
              |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_22 * seq.S k / (seq.R k : ℝ) ^ 3) ∧
            (∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist i j →
              4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤
                C_22 * A (seq.R k) * Real.exp (-c_22 * (eucDist i j / (seq.R k : ℝ))))) ∧
        (∃ (c_S C_S : ℝ), 0 < c_S ∧ 0 < C_S ∧
          ∀ k : ℕ, c_S * seq.s_scale (seq.R k) ≤ seq.S k ∧ seq.S k ≤ C_S * seq.s_scale (seq.R k))) ∧
      -- (a) Convergence of joint characteristic functions AND all joint moments on `IsTest`
      ((∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
          ∀ t : Fin d → ℝ,
            Filter.Tendsto
              (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearInf k (g l) σ : ℝ) : ℂ)) ∂(μ k))
              Filter.atTop
              (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) ∧
        (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
          Filter.Tendsto
            (fun k => ∫ σ, ∏ l : Fin d, smearInf k (g l) σ ∂(μ k))
            Filter.atTop
            (nhds (∫ ω, ∏ l : Fin d, ω (g l) ∂P)))) ∧
      -- (b) Exponential integrability, continuum proxy bound `(2.1)` (`1/2 < Δ < 3/4`), and variance bound `(2.2)`
      ((∀ f, IsTest f → ∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * ω f)) P) ∧
        (∃ C_proxy : ℝ, 0 ≤ C_proxy ∧ ∀ f, IsTest f →
          Real.log (∫ ω, Real.exp (ω f - ∫ ω', ω' f ∂P) ∂P) ≤ C_proxy * I_cont (fun x => |f x|)) ∧
        (∃ C_var : ℝ, 0 ≤ C_var ∧ ∀ f, IsTest f →
          (∫ ω, (ω f - ∫ ω', ω' f ∂P) ^ 2 ∂P) ≤
            C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume)) ∧
      -- (c) Constant mean density `E X(f) = c_mean * ∫ f`
      (∃ c_mean : ℝ, ∀ f, IsTest f →
        (∫ ω, ω f ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) ∧
      -- (d) Euclidean invariance (`transΩ`, `ϑ`, `SO(3)`) & reflection positivity
      (@MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
          MeasurableSpace.pi MeasurableSpace.pi ϑ P P ∧
        (∀ a : ℝ × ℝ × ℝ,
          @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
            MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) ∧
        (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 →
          ∀ f, IsTest f →
            (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P) =
              ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P)) ∧
      -- (e) Non-Gaussianity (`∃ f ∈ IsTest, κ₄(X f) ≠ 0`)
      (∃ f_ng, IsTest f_ng ∧
        let a1 := ∫ ω, ω f_ng ∂P
        let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
        let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
        let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
        a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0) ∧
      -- (f) Concrete OS–GNS Hilbert space, semigroup `S_semi`, and sharp spectral gap `0 < m < ∞`
      (let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
        {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
          (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
          (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
          ∀ ω, G ω = F (fun l => ω (f l))}
       let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
        fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
       let oneVec : H_OS := ι (fun _ => (1 : ℂ))
       let iVec : H_OS := ι (fun _ => Complex.I)
       let Centered : Set H_OS :=
        {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
       let R_centered : Set ℝ :=
        {r : ℝ | ∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t → ‖S_semi t v‖ ≤ Real.exp (-r * t) * ‖v‖}
       let R_linear : Set ℝ :=
        {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
          ‖S_semi t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
       closure (ι '' 𝒜_cyl) = Set.univ ∧
       (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
         @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) ∧
       S_semi 0 = ContinuousLinearMap.id ℝ H_OS ∧
       (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S_semi t u)) ∧
       (∀ u : H_OS, ContinuousOn (fun t : ℝ => S_semi t u) (Set.Ici 0)) ∧
       0 < m ∧ BddAbove R_centered ∧ m = sSup R_centered ∧
       (∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t →
         ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖ ∧
         @inner ℝ H_OS _ v (S_semi t v) ≤ Real.exp (-m * t) * ‖v‖ ^ 2) ∧
       (∀ u : H_OS, (∃ t : ℝ, 0 < t ∧ S_semi t u = u) → ∃ a b : ℝ, u = a • oneVec + b • iVec) ∧
       BddAbove R_linear ∧ sSup R_linear = m) ∧
      -- (g) `(J7)` WORD FOR WORD with the EXACT SAME `m`!
      (let covSpin : ℕ → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun k i j =>
         4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
           (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal)
       ∀ r_0 : ℝ, 0 < r_0 → r_0 < 1 / 2 →
         ∃ (φ : (ℝ × ℝ × ℝ) → ℝ) (C_lim : (ℝ × ℝ × ℝ) → ℝ) (C_bump : ℝ),
           0 ≤ C_bump ∧
           (∀ x, 0 ≤ φ x) ∧
           (∀ x, norm3 x ≤ r_0 / 2 → 1 ≤ φ x) ∧
           (∀ x, r_0 < norm3 x → φ x = 0) ∧
           let cov_bump : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
             let rN := Nat.ceil (r_0 * (seq.R k : ℝ)) + 1
             let cX : ℤ × ℤ × ℤ :=
               (Int.floor (x.1 * (seq.R k : ℝ)),
                Int.floor (x.2.1 * (seq.R k : ℝ)),
                Int.floor (x.2.2 * (seq.R k : ℝ)))
             (1 / (seq.S k) ^ 2) *
               ∑ i ∈ cubePts (0, 0, 0) rN, ∑ j ∈ cubePts cX rN,
                 φ ((i.1 : ℝ) / (seq.R k : ℝ), (i.2.1 : ℝ) / (seq.R k : ℝ), (i.2.2 : ℝ) / (seq.R k : ℝ)) *
                 φ ((j.1 : ℝ) / (seq.R k : ℝ) - x.1, (j.2.1 : ℝ) / (seq.R k : ℝ) - x.2.1,
                    (j.2.2 : ℝ) / (seq.R k : ℝ) - x.2.2) *
                 covSpin k i j
           (∀ (ψ : ℕ → ℕ), StrictMono ψ →
             ∀ (x : ℕ → ℝ × ℝ × ℝ) (x₀ : ℝ × ℝ × ℝ), Filter.Tendsto x Filter.atTop (nhds x₀) →
               Filter.Tendsto (fun n => cov_bump (ψ n) (x n)) Filter.atTop (nhds (C_lim x₀))) ∧
           (∀ x : ℝ × ℝ × ℝ, 1 ≤ norm3 x →
             C_lim x ≤ C_bump * Real.exp (-m * (norm3 x - 2 * r_0)))) :=
  Proofs.sec2_group1_closed_theorem21_from_cited_inputs_proof reg seq Δ hΔ G_c G_β A

set_option linter.unusedVariables false in
/-- **Theorems 2.1, 3.1, 4.1 and Lemmas 4.2–4.4 from cited inputs only.** Theorem 1.1, the
main theorem of the paper, is not part of this statement.

Proves six of the ten numbered results of the paper in one unified Lean theorem for one shared
`(μ, P, X_bar, H_OS, S_semi, m)` directly from cited inputs alone (zero intermediate arguments of
this paper as premises):
- **Theorem 2.1:** convergence of all joint characteristic functions and moments of finitely many
 Schwartz tests (`SchwartzMap (ℝ × ℝ × ℝ) ℝ`) to an a.s.-linear field `X_bar` on `(Ω, P)`, with
 exponential integrability, `(2.1)`, `(2.2)`, constant mean, Euclidean invariance, non-Gaussianity,
 complete OS-GNS Hilbert space, semigroup, and sharp mass gap `0 < m < ∞`. The last step, from the
 joint laws of finitely many Schwartz tests to a law on `S'(ℝ³)`, is not part of this theorem. It is
 `sec2_thm21_lattice_field_dist_continuous_and_sprime_convergence`, which
 takes Lévy's continuity theorem on `S'(ℝ³)` as a cited input.
- **Theorem 3.1:** exterior boundary comparison for every `b > 0`, every `0 < ν < m`, and every
 finite or infinite measurable exterior event `D`, with both event probabilities positive.
- **Theorem 4.1, Lemma 4.2, Lemma 4.3, and Lemma 4.4:** on constructed concrete 3D Ising torus
 spectra for the same `μ` and `m` (Lemma 4.2 covers every bulk center `x ∈ ℤ³` and one canonical
 centered placement in the cylinder and periodic cube; other placements follow by torus translation).

The conclusion has no clause that `μ k` is the infinite-volume limit of the Ising models on the free
cubes. `main_results_all_10_from_cited_inputs_Froehlich_and_SNAG` states it in `PART I-0`.

Citation note: `hΔ` (`1/2 < Δ < 3/4`) is from `[Huang]`; `[Therm]`, `[Hot]`, and `[Mag]` are cited
earlier papers of the same author; `[DSS]`, `[ADS]`, and `[Huang]` are cited papers of other authors;
the Bochner-Minlos continuity theorem (with explicit continuity at 0, proved inside Section 2) is a
named outside theorem in the thermal regime. `G_c`, `G_β`, `A`, and `χ, ξ, s_scale` of `seq` are
parameters, and the cited inputs hold for the physical ones (with `(4)` thermal stated in units of
`R ≍ N`, and `(5)` citing `[Hot, Prop. 3.3 and Thm 7.1]` with `[Therm, (1.5)]` in the thermal
regime and `β_k = β_c` on the magnetic axis). -/
theorem thm21_thm31_thm41_lem42_43_44_from_cited_inputs
    (reg : Regime) (seq : RegimeSequence reg)
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (A : ℕ → ℝ) :
    -- Shared concrete geometric & functional primitives
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      (cubePts c r).filter (fun y =>
        |y.1 - c.1| = (r : ℤ) ∨ |y.2.1 - c.2.1| = (r : ℤ) ∨ |y.2.2 - c.2.2| = (r : ℤ))
    let freeCubeGen : ∀ (n : ℕ) (β : ℝ), 0 ≤ β → (↥(cubePts (0, 0, 0) n) → ℝ) →
        FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun _ β hβ h_ext =>
      { J := fun u v =>
          if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
          then β else 0
        h := h_ext
        J_symm := fun u v =>
          congrArg (fun z : ℤ => if z = 1 then β else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
              (abs_sub_comm u.1.2.2 v.1.2.2))
        J_nonneg := fun _ _ => ite_nonneg hβ le_rfl
        J_diag := fun u =>
          (congrArg (fun z : ℤ => if z = 1 then β else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
              ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
            (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
    let freeCubeWithField : ∀ (k n : ℕ), (↥(cubePts (0, 0, 0) n) → ℝ) →
        FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun k n h_ext => freeCubeGen n (seq.β k) (seq.β_pos k).le h_ext
    let freeCubeModel : ∀ (k n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun k n => freeCubeWithField k n (fun _ => seq.h k)
    let condCov : ∀ {V : Type} [Fintype V] [DecidableEq V], FiniteIsingModel V →
        (C : Finset V) → SpinConfig C → (SpinConfig V → ℝ) → (SpinConfig V → ℝ) → ℝ :=
      fun M' C τ f g =>
        M'.condExpect C τ (fun σ => (f σ - M'.condExpect C τ f) * (g σ - M'.condExpect C τ g))
    let lift : ∀ (n : ℕ), Finset (ℤ × ℤ × ℤ) → Finset ↥(cubePts (0, 0, 0) n) :=
      fun _ B => Finset.univ.filter (fun v => v.1 ∈ B)
    let pmDiff : ∀ (β : ℝ), 0 ≤ β → ℝ → ∀ (n : ℕ) (v : ℤ × ℤ × ℤ),
        v ∈ cubePts (0, 0, 0) (n + 1) → ℝ := fun β hβ h_val n v hv1 =>
      let M := freeCubeGen (n + 1) β hβ (fun _ => h_val)
      let F_bd := lift (n + 1) (cubeFaces (0, 0, 0) (n + 1))
      M.condExpect F_bd (fun _ => true) (fun σ => spinVal (σ ⟨v, hv1⟩)) -
      M.condExpect F_bd (fun _ => false) (fun σ => spinVal (σ ⟨v, hv1⟩))
    let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
      Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
        ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
    let sqNorm : (ℤ × ℤ × ℤ) → ℝ := fun v =>
      (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2 : ℝ) ^ 2
    let norm3 : (ℝ × ℝ × ℝ) → ℝ := fun x => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let matApply : Matrix (Fin 3) (Fin 3) ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun O x =>
      (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2,
       O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
       O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)
    let IsEuclMap : ((ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) → Prop := fun T =>
      (∃ a : ℝ × ℝ × ℝ, T = trans3 a) ∨
      T = refl3 ∨
      (∃ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 ∧ O.det = 1 ∧ T = matApply O)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    let pt : ℕ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let ptReal : ℝ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun L i =>
      ((i.1 : ℝ) / L, (i.2.1 : ℝ) / L, (i.2.2 : ℝ) / L)
    let smearInf : ∀ (k : ℕ), ((ℝ × ℝ × ℝ) → ℝ) → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k f σ =>
      (seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    let smearSchwartz : ∀ (k : ℕ), SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ :=
      fun k f σ => (seq.S k)⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    -- =========================================================================
    -- CITED INPUTS ONLY (zero of our own intermediate arguments!)
    -- =========================================================================
    -- (1) [DSS, Thm 1.1], Griffiths, and [ADS]: vanishing boundary-pin magnetization difference
    ((∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)),
        pmDiff (seq.β k) (seq.β_pos k).le (seq.h k) n v hv1 ≤
          pmDiff (seq.β k) (seq.β_pos k).le 0 n v hv1) ∧
      (∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)),
        pmDiff (seq.β k) (seq.β_pos k).le 0 n v hv1 ≤
          pmDiff seq.β_c seq.hβc.le 0 n v hv1) ∧
      (∀ v : ℤ × ℤ × ℤ, ∃ m_seq : ℕ → ℝ, Filter.Tendsto m_seq Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, v ∈ cubePts (0, 0, 0) n → ∀ hv1 : v ∈ cubePts (0, 0, 0) (n + 1),
          pmDiff seq.β_c seq.hβc.le 0 n v hv1 ≤ 2 * m_seq n)) →
    -- (2) [DSS, Cor. 1.3]: `0 ≤ Cov ≤ G_c` (unpinned & after any pins) and `Cov ≤ G_β k` in EVERY external field
    ((∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧ G_c (-v) = G_c v) ∧
      (∀ (k n : ℕ) (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
        let M := freeCubeWithField k n h_ext
        (∀ i j : ↥(cubePts (0, 0, 0) n),
          0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1) ∧
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_β k (i.1 - j.1)) ∧
        (∀ (C : Finset ↥(cubePts (0, 0, 0) n)) (τ : SpinConfig C)
          (i j : ↥(cubePts (0, 0, 0) n)),
          0 ≤ condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1)))) →
    -- (3) Scales (`[Huang]`, cited earlier papers of the same author `[Mag §2]` and `[Therm (1.3)-(1.5)]`) + upper bounds on finite Gaussian sums by `s_r²`
    (∃ (c_G C_G c_A C_A p_minus p_plus c_s C_s : ℝ),
      0 < c_G ∧ 0 < C_G ∧ 0 < c_A ∧ 0 < C_A ∧
      0 < p_minus ∧ p_minus ≤ p_plus ∧ p_plus < 3 / 2 ∧
      0 < c_s ∧ 0 < C_s ∧
      (∀ l : ℕ, 1 ≤ l → 0 < A l ∧ 0 < seq.s_scale l) ∧
      (∀ v : ℤ × ℤ × ℤ,
        let d := max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))
        c_G * A d ≤ G_c v ∧ G_c v ≤ C_G * A d) ∧
      (∀ l L : ℕ, 1 ≤ l → l ≤ L →
        c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
        A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) ∧
      (∀ (r N : ℕ), 1 ≤ r →
        (∑ i ∈ cubePts (0, 0, 0) N, ∑ j ∈ cubePts (0, 0, 0) N,
          Real.exp (-((sqNorm i + sqNorm j) / (r : ℝ) ^ 2)) * G_c (i - j)) ≤
            (seq.s_scale r) ^ 2) ∧
      (∀ l : ℕ, 1 ≤ l →
        c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
        seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l))) →
    -- (4) [Huang, Theorem 1.1] + regime-specific `[Hot]` (+ Bochner–Minlos) or `[Mag]`
    (∃ (C_crit c_Φ : ℝ)
      (P_Φ : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P_Φ),
      0 ≤ C_crit ∧ 0 < c_Φ ∧
      (∀ g : (ℝ × ℝ × ℝ) → ℝ, IsTest g → (∀ x, 0 ≤ g x) →
        ∀ L : ℕ, (∀ x : ℝ × ℝ × ℝ, (L : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
          Filter.Tendsto (fun k =>
            (1 / (seq.s_scale (seq.R k)) ^ 2) *
              ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), ∑ j ∈ cubePts (0, 0, 0) (L * seq.R k),
                g (pt (seq.R k) i) * g (pt (seq.R k) j) * G_c (i - j))
            Filter.atTop (nhds (C_crit * I_cont g))) ∧
      (∀ f, IsTest f → (∫ ω, ω f ∂P_Φ) = 0) ∧
      (∀ f g, IsTest f → IsTest g →
        (∫ ω, ω f * ω g ∂P_Φ) =
          c_Φ * ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), f p.1 * g p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume) ∧
      (∀ f, IsTest f → (∀ x, 0 ≤ f x) → (∃ x, 0 < f x) →
        let a2 := ∫ ω, (ω f) ^ 2 ∂P_Φ
        let a4 := ∫ ω, (ω f) ^ 4 ∂P_Φ
        a4 - 3 * a2 ^ 2 < 0) ∧
      (match reg with
      | .thermal _ =>
        -- `[Hot, Prop. 3.3, Thm 7.1, (8.1)]` (cited earlier paper of the same author)
        (∃ (c_χ C_χ C_hot c_hot : ℝ) (k₂ : ℕ),
          0 < c_χ ∧ 0 < C_χ ∧ 0 < C_hot ∧ 0 < c_hot ∧
          (∀ (k : ℕ) (S_box : Finset (ℤ × ℤ × ℤ)), ∑ v ∈ S_box, G_β k v ≤ seq.χ k) ∧
          (∀ k ≥ k₂,
            c_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ≤ seq.χ k ∧
            seq.χ k ≤ C_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ∧
            ∀ v : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist v 0 →
              G_β k v ≤ C_hot * A (seq.R k) * Real.exp (-c_hot * (eucDist v 0 / (seq.R k : ℝ))))) ∧
        -- `[Hot, Theorem 1.1]` (cited earlier paper of the same author, in units of `ξ` + short-distance `b^Δ X⁰(f_b) → c_sd Φ(f)`)
        (∃ (P₀ : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
          (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P₀)
          (c_sd : ℝ),
          0 < c_sd ∧
          (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
            (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P₀]
              (fun ω => a * ω f + b * ω g)) ∧
          (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 →
            ∀ f, IsTest f →
              (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P₀) =
                ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀) ∧
          (∀ (μ0 : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
            (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ0 k)) →
            (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
              ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
                ∀ (τ : SpinConfig ↥S),
                  Filter.Tendsto (fun n =>
                    if hS : S ⊆ cubePts (0, 0, 0) n then
                      ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                          ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                        (freeCubeWithField k n (fun _ => 0)).prob σ
                    else 0)
                    Filter.atTop (nhds ((μ0 k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) →
            ∀ f, IsTest f →
              let smearXi : ∀ k : ℕ, ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k σ =>
                (Real.sqrt (seq.χ k * (seq.ξ k) ^ 3))⁻¹ *
                  ∑ᶠ i : ℤ × ℤ × ℤ, f (ptReal (seq.ξ k) i) * spinVal (σ i)
              Filter.Tendsto
                (fun k => ∫ σ, Complex.exp (Complex.I * (smearXi k σ : ℂ)) ∂(μ0 k))
                Filter.atTop (nhds (∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀))) ∧
          (∀ f, IsTest f → ∀ (b : ℕ → ℝ), (∀ n, 0 < b n) → Filter.Tendsto b Filter.atTop (nhds 0) →
            let fb : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun n x =>
              (b n) ^ (-3 : ℤ) * f (x.1 / b n, x.2.1 / b n, x.2.2 / b n)
            Filter.Tendsto
              (fun n => ∫ ω, Complex.exp (Complex.I * (((b n) ^ Δ * ω (fb n) : ℝ) : ℂ)) ∂P₀)
              Filter.atTop
              (nhds (∫ ω, Complex.exp (Complex.I * ((c_sd * ω f : ℝ) : ℂ)) ∂P_Φ)))) ∧
        -- Named outside input: Bochner–Minlos continuity theorem with continuity at 0
        (∀ (φ_lim : ((ℝ × ℝ × ℝ) → ℝ) → ℂ)
          (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
          (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)) →
          (∀ f, IsTest f → Filter.Tendsto
            (fun k => ∫ σ, Complex.exp (Complex.I * (smearInf k f σ : ℂ)) ∂(μ k))
            Filter.atTop (nhds (φ_lim f))) →
          (∃ C : ℝ, ∀ f, IsTest f →
            ‖φ_lim f - 1‖ ≤ C * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
              ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume)) →
          ∃ (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
            (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P),
            (∀ f, ¬ IsTest f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧
            (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
                (fun ω => a * ω f + b * ω g)) ∧
            (∀ f, IsTest f → ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P = φ_lim f))
      | .magnetic _ _ =>
        -- `[Mag, Theorems 1.1 & 1.2, (1.3), (2.3), proof of Theorem 1.1]` (cited earlier paper of the same author)
        (∀ (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
          (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)) →
          (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
            ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
              ∀ (τ : SpinConfig ↥S),
                Filter.Tendsto (fun n =>
                  if hS : S ⊆ cubePts (0, 0, 0) n then
                    ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                        ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                      (freeCubeModel k n).prob σ
                  else 0)
                  Filter.atTop (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) →
          (∃ (C_mag c_mag c_lo : ℝ) (k₂ : ℕ),
            0 < C_mag ∧ 0 < c_mag ∧ 0 < c_lo ∧
            ∀ k ≥ k₂,
              (∀ i : ℤ × ℤ × ℤ,
                |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_mag * seq.S k / (seq.R k : ℝ) ^ 3) ∧
              (∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist i j →
                4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                  (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤
                  C_mag * A (seq.R k) * Real.exp (-c_mag * (eucDist i j / (seq.R k : ℝ)))) ∧
              (∀ i j : ℤ × ℤ × ℤ,
                norm3 (pt (seq.R k) i - (0, 0, -2)) ≤ 1 / 2 →
                norm3 (pt (seq.R k) j - (0, 0, 2)) ≤ 1 / 2 →
                c_lo * A (seq.R k) ≤
                  4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                    (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal))) ∧
          (∃ (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
            (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P),
            (∀ f, ¬ IsTest f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧
            (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
                (fun ω => a * ω f + b * ω g)) ∧
            (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
              ∀ t : Fin d → ℝ,
                Filter.Tendsto
                  (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearInf k (g l) σ : ℝ) : ℂ)) ∂(μ k))
                  Filter.atTop
                  (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) ∧
            (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 →
              ∀ f, IsTest f →
                (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P) =
                  ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P) ∧
            (∃ f_ng, IsTest f_ng ∧
              let a1 := ∫ ω, ω f_ng ∂P
              let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
              let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
              let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
              a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0))))) →
    -- (5) Thermal: [Hot, Prop. 3.3 and Thm 7.1], with stability as in [Therm, (1.5)]: at every small
    -- tolerance the first loss N is at least a constant times ξ. Magnetic axis: β_k = β_c.
    (match reg with
     | .thermal _ =>
       ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
         ∃ (c_N : ℝ) (k_δ : ℕ), 0 < c_N ∧
           ∀ k ≥ k_δ, ∃ N : ℕ, c_N * seq.ξ k ≤ (N : ℝ) ∧
             ∀ v : ℤ × ℤ × ℤ,
               let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
               1 ≤ d → d < N → 0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d
     | .magnetic _ _ => ∀ (k : ℕ) (v : ℤ × ℤ × ℤ), G_β k v = G_c v) →
    -- (6) `[Therm, Lemma 2.3]` as printed (cited earlier paper of the same author)
    (∃ L : ℕ, 1 ≤ L ∧
      ∀ a₀ : ℝ, 0 < a₀ → ∃ (δ K M_win : ℝ), 0 < δ ∧ 0 < K ∧ 1 ≤ M_win ∧
        ∀ (k n a : ℕ) (z : ℤ × ℤ × ℤ), 1 ≤ a →
          (∀ v : ℤ × ℤ × ℤ,
            let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
            1 ≤ d → (d : ℝ) ≤ M_win * ((L * a : ℕ) : ℝ) →
            0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d) →
          cubePts z (4 * L * a) ⊆ cubePts (0, 0, 0) n →
          ∀ (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
            (∀ v : ↥(cubePts (0, 0, 0) n), v.1 ∈ cubePts z (L * a) → h_ext v = 0) →
            let M₀ := freeCubeWithField k n h_ext
            let B : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z a)
            let LB : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z (L * a))
            let Z_B : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ :=
              fun σ => (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt (A a))
            ∀ F : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ, Monotone F →
              (∀ σ₁ σ₂, (∀ v, v ∉ LB → σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
              M₀.pinOsc F B ≤ a₀ * M₀.pinOsc F LB + K * M₀.cov F Z_B) →
    -- (7) `[Huang, Corollary 14.10]` general ratio bound `κ ↦ c_H κ` on `M_{k,n}`
    (∃ c_H : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → 1 ≤ c_H κ) ∧
      ∀ (k n : ℕ) (κ : ℝ), 0 < κ →
        let M := freeCubeModel k n
        ∀ (D S : Finset ↥(cubePts (0, 0, 0) n)), Disjoint D S →
          (∀ u ∈ D, ∀ u' ∈ D, ∀ x ∈ D, ∀ y ∈ S, eucDist u.1 u'.1 ≤ κ * eucDist x.1 y.1) →
          ∀ (e : Bool) (η : SpinConfig S),
            M.condExpect S η
              (fun σ => if ∀ v : D, σ v.1 = e then
                (∑ ρ' ∈ pinConfigs D (fun _ => e), M.prob ρ')⁻¹ else 0) ≤ c_H κ) →
    -- (8) `[Huang, Corollary 14.10]` two-sided pinned ratio bound on `Q_{4 R_k}(0)` (`(I3)` of `#139`)
    (let freeCubeAt : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ), FiniteIsingModel ↥(cubePts x r) := fun k _ _ =>
       { J := fun u v =>
           if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
           then seq.β k else 0
         h := fun _ => seq.h k
         J_symm := fun u v =>
           congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b)
               (congrArg₂ (fun a b : ℤ => a + b)
                 (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
               (abs_sub_comm u.1.2.2 v.1.2.2))
         J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
         J_diag := fun u =>
           (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b)
               (congrArg₂ (fun a b : ℤ => a + b)
                 ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                 ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
               ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
             (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
     ∃ (c_lo c_hi : ℝ) (k_H : ℕ), 0 < c_lo ∧ 0 < c_hi ∧
       ∀ k : ℕ, k_H ≤ k →
         let M4 := freeCubeAt k (0, 0, 0) (4 * seq.R k)
         let S : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k)) :=
           (Finset.univ : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))).filter
             (fun u => u.1 ∈ cubeFaces (0, 0, 0) (4 * seq.R k))
         ∀ (D C : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))),
           D.Nonempty → (∀ u ∈ D, u.1 ∈ cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
           ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
             let indD : SpinConfig ↥(cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
               fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
             let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
             c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧
             M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD) →
    -- =========================================================================
    -- UNIFIED CONCLUSIONS FOR ONE SHARED (μ, P, H_OS, S_semi, m, X_bar):
    -- I. Theorem 2.1 (all Schwartz tests + OS-GNS Hilbert space, semigroup, sharp gap m)
    -- II. Theorem 3.1 (all b > 0, all 0 < ν < m, finite & infinite measurable exteriors)
    -- III. Theorem 4.1, Lemma 4.2, Lemma 4.3, and Lemma 4.4 (concrete 3D Ising torus spectra)
    -- =========================================================================
    ∃ (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
      (_ : ∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k))
      (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P)
      (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
      (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
      (_ : CompleteSpace H_OS)
      (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
      (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
      (m : ℝ),
      -- PART I: Theorem 2.1 (all Schwartz tests, exponential integrability, symmetries, non-Gaussianity, sharp gap `m`)
      ((∀ f, AEMeasurable (X_bar f) P) ∧
        (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
          HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
          X_bar f =ᵐ[P] (fun ω => ω f)) ∧
        (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) ∧
        (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
          Filter.Tendsto
            (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearSchwartz k (g l) σ : ℝ) : ℂ)) ∂(μ k))
            Filter.atTop
            (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P))) ∧
        (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          Filter.Tendsto
            (fun k => ∫ σ, ∏ l : Fin d, smearSchwartz k (g l) σ ∂(μ k))
            Filter.atTop
            (nhds (∫ ω, ∏ l : Fin d, X_bar (g l) ω ∂P))) ∧
        (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧
          ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
            (∀ a : ℝ, MeasureTheory.Integrable
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
            Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
              C_proxy * I_cont (fun x => |f x|) ∧
            (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
              C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
            (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) ∧
        (∀ (T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)), IsEuclMap T →
          ∀ (f f' : SchwartzMap (ℝ × ℝ × ℝ) ℝ), (∀ x, f' x = f (T x)) →
            (∫ ω, Complex.exp (Complex.I * (X_bar f' ω : ℂ)) ∂P) =
              ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P) ∧
        @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
          MeasurableSpace.pi MeasurableSpace.pi ϑ P P ∧
        (∀ a : ℝ × ℝ × ℝ,
          @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
            MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) ∧
        (∃ f_ng, IsTest f_ng ∧
          let a1 := ∫ ω, ω f_ng ∂P
          let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
          let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
          let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
          a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0) ∧
        (let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
            (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
            (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
            ∀ ω, G ω = F (fun l => ω (f l))}
         let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
         let oneVec : H_OS := ι (fun _ => (1 : ℂ))
         let iVec : H_OS := ι (fun _ => Complex.I)
         let Centered : Set H_OS :=
          {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
         let R_centered : Set ℝ :=
          {r : ℝ | ∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t → ‖S_semi t v‖ ≤ Real.exp (-r * t) * ‖v‖}
         let R_linear : Set ℝ :=
          {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
            ‖S_semi t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
         closure (ι '' 𝒜_cyl) = Set.univ ∧
         (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
           @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) ∧
         S_semi 0 = ContinuousLinearMap.id ℝ H_OS ∧
         (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S_semi t u)) ∧
         (∀ u : H_OS, ContinuousOn (fun t : ℝ => S_semi t u) (Set.Ici 0)) ∧
         0 < m ∧ BddAbove R_centered ∧ m = sSup R_centered ∧
         (∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t →
           ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖ ∧
           @inner ℝ H_OS _ v (S_semi t v) ≤ Real.exp (-m * t) * ‖v‖ ^ 2) ∧
         (∀ u : H_OS, (∃ t : ℝ, 0 < t ∧ S_semi t u = u) → ∃ a b : ℝ, u = a • oneVec + b • iVec) ∧
         BddAbove R_linear ∧ sSup R_linear = m)) ∧
      -- PART II: Theorem 3.1 (every `b > 0`, every `0 < ν < m`, finite or infinite measurable exterior `D`)
      (let EventB_b : ℝ → ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun b R x =>
         {A | ∃ Af : Finset (SpinConfig ↥(cubePts x (Nat.ceil (b * (R : ℝ))))),
           A = {σ | (fun v : ↥(cubePts x (Nat.ceil (b * (R : ℝ)))) => σ v.1) ∈ Af}}
       let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
         {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
           (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
             ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
           D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
       ∀ (b ν : ℝ), 0 < b → 0 < ν → ν < m →
         ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
           ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
             ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
               A ∈ EventB_b b (seq.R k) x →
               @MeasurableSet ((ℤ × ℤ × ℤ) → Bool)
                 (MeasurableSpace.generateFrom (FinCylU_Z3 (seq.R k) d x)) D →
               0 < (μ k A).toReal → 0 < (μ k D).toReal →
               0 < (μ k (A ∩ D)).toReal ∧
               |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
                 C * Real.exp (-ν * d)) ∧
      -- PART III: Theorem 4.1, Lemma 4.2, Lemma 4.3, and Lemma 4.4 (exact conclusion of `#139` for the SAME `μ` and `m`!)
      (∃ (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
            (torusConfig_card_pos seq k w1 w2 hw1 hw2))
        (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
        (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ),
        (∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
            (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2)) ∧
        (∃ K : ℕ, ∃ c : ℝ, ∃ w0 k0 : ℕ, 1 ≤ K ∧ 0 < c ∧
          ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2), w0 ≤ w → k0 ≤ k →
            let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
            lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
            ∀ t : ℝ, (lw : ℝ) ≤ t →
              0 ≤ (spec k w1 w2 hw1 hw2).traceAt t - 1 ∧
              (spec k w1 w2 hw1 hw2).traceAt t - 1 ≤ Real.exp (-c * t)) ∧
        (∀ γ : ℝ, 0 < γ → γ < m →
          ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
            (spec k w w hw hw).HasGapAtLeast γ) ∧
        (∀ y : ℝ, 0 < y → y < 2 * m →
          ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
            ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
              ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
                C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
        (∃ C c : ℝ, ∃ k0 w0 : ℕ, 0 < C ∧ 0 < c ∧
          ∀ (k w : ℕ), k0 ≤ k → ∀ (hw : max w0 100 ≤ w),
            let R := seq.R k
            let hw1 : 1 ≤ w :=
              Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w0 100) hw))
            letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
            let N : ℕ := w * R
            let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            let P_tr := markovKernelOfPerron (torusTransferMatrix w w R (seq.β k) (seq.h k))
              (perron k w w hw1 hw1) (perronVec k w w hw1 hw1)
            let π := stationaryLawOfPerron (perronVec k w w hw1 hw1)
            let r_A : ℕ := (7 * w * R) / 20
            let r_B : ℕ := (9 * w * R) / 20
            let k_off : ℕ := N - 2 * r_B - 2
            ∀ (x : ℤ × ℤ × ℤ) (f : SpinConfig ↥(cubePts x r_A) → ℝ) (B_f : ℝ),
              (∀ τ, |f τ| ≤ B_f) →
              let emb_A : ↥(cubePts x r_A) → TorusBox w w w R := fun u =>
                (((u.1.1 - x.1 : ℤ) : ZMod N),
                 ((u.1.2.1 - x.2.1 : ℤ) : ZMod N),
                 ((u.1.2.2 - x.2.2 : ℤ) : ZMod N))
              let emb_A_cyl : ↥(cubePts x r_A) → Fin N × TorusRow w w R := fun u =>
                (Fin.ofNat N (k_off + Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ))),
                 (((u.1.1 - x.1 : ℤ) : ZMod N), ((u.1.2.1 - x.2.1 : ℤ) : ZMod N)))
              let E_cyl : ℝ :=
                ∑ s : Fin N → SpinConfig (TorusRow w w R),
                  (π (s (Fin.ofNat N 0)) *
                    ∏ j : Fin (N - 1), P_tr (s (Fin.ofNat N j.1)) (s (Fin.ofNat N (j.1 + 1)))) *
                  f (fun u => s (emb_A_cyl u).1 (emb_A_cyl u).2)
              let E_cube : ℝ := M0.expect (fun σ => f (fun u => σ (emb_A u)))
              let E_bulk : ℝ :=
                ∑ τ : SpinConfig ↥(cubePts x r_A),
                  (μ k {σ | ∀ u : ↥(cubePts x r_A), σ u.1 = τ u}).toReal * f τ
              |E_cyl - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f ∧
              |E_cube - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f)) :=
  Proofs.main_results_thm21_thm31_thm41_lem42_43_44_from_cited_inputs_proof reg seq Δ hΔ G_c G_β A


/-! ### Section 5 & Full 10/10 Closure (Theorems 1.1(a)–(e), 2.1, 3.1, 4.1; Lemmas 4.2–4.4, 5.2; Propositions 5.3–5.4) -/

/-- **Section 2 (Theorem 2.1 Schwartz Levy-Fernique continuity hypotheses).**
Verifies the hypotheses of the Schwartz-space Levy continuity theorem from the limiting random field: continuous linear lattice functionals, measurability, pointwise characteristic convergence, L^2 + L^1 modulus bound, and continuity at 0. -/
theorem sec2_thm21_schwartz_levy_continuity_hypotheses
    (reg : Regime) (seq : RegimeSequence reg)
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ) :
    let pt : ℕ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let smearSchwartz : ∀ (_ : ℕ), SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ :=
      fun k f σ => (seq.S k)⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    let L : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
      fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
    -- Part I clauses of Theorem F (one shortened by dropping unused C_proxy)
    (∀ f, AEMeasurable (X_bar f) P) →
    (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
      Filter.Tendsto
        (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearSchwartz k (g l) σ : ℝ) : ℂ)) ∂(μ k))
        Filter.atTop
        (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P))) →
    (∃ (C_var c_mean : ℝ), 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    -- Conclusion (Statement 2)
    (∀ (k : ℕ) (σ : (ℤ × ℤ × ℤ) → Bool),
      ∃ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, ∀ f, T f = smearSchwartz k f σ) ∧
    (∀ (k : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ), Measurable (smearSchwartz k f)) ∧
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      Filter.Tendsto
        (fun k => ∫ σ, Complex.exp (Complex.I * (smearSchwartz k f σ : ℂ)) ∂(μ k))
        Filter.atTop (nhds (L f))) ∧
    (∃ C : ℝ, ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      ‖L f - 1‖ ≤ C * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
        ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume)) ∧
    ContinuousAt L 0 :=
  Proofs.sec2_thm21_schwartz_levy_continuity_hypotheses_proof reg seq μ P X_bar

/-- **Section 5.1 (complex structure J and spatial translation group V on H_OS).**
Constructs the orthogonal complex structure J (J^2 = -1) and strongly continuous unitary spatial translation group V on the reflection Hilbert space H_OS commuting with S_semi. -/
theorem sec5_step1_complex_structure_and_spatial_translations_on_HOS
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) :
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
        (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
        (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
        ∀ ω, G ω = F (fun l => ω (f l))}
    let oneVec : H_OS := ι (fun _ => (1 : ℂ))
    -- Part I clauses of Theorem F (one shortened by dropping unused C_proxy)
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
    (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) →
    (∃ (C_var c_mean : ℝ), 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi ϑ P P →
    (∀ a : ℝ × ℝ × ℝ,
      @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
        MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) →
    closure (ι '' 𝒜_cyl) = Set.univ →
    (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) →
    -- Conclusion (Statement 1)
    ∃ (J : H_OS →L[ℝ] H_OS) (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS)),
      (∀ G ∈ 𝒜_cyl, J (ι G) = ι (fun ω => Complex.I * G ω)) ∧
      (∀ u : H_OS, J (J u) = -u) ∧
      (∀ u v : H_OS, @inner ℝ H_OS _ (J u) (J v) = @inner ℝ H_OS _ u v) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, J (S_semi t u) = S_semi t (J u)) ∧
      (∀ (a : ℝ × ℝ), ∀ G ∈ 𝒜_cyl, V a (ι G) = ι (fun ω => G (transΩ (a.1, a.2, 0) ω))) ∧
      V (0, 0) = ContinuousLinearMap.id ℝ H_OS ∧
      (∀ (a b : ℝ × ℝ) (u : H_OS), V (a + b) u = V a (V b u)) ∧
      (∀ (a : ℝ × ℝ) (u v : H_OS), @inner ℝ H_OS _ (V a u) (V a v) = @inner ℝ H_OS _ u v) ∧
      (∀ (a : ℝ × ℝ) (t : ℝ), 0 ≤ t → ∀ u : H_OS, V a (S_semi t u) = S_semi t (V a u)) ∧
      (∀ (a : ℝ × ℝ) (u : H_OS), V a (J u) = J (V a u)) ∧
      (∀ (a : ℝ × ℝ), V a oneVec = oneVec) ∧
      (∀ u : H_OS, Continuous (fun a : ℝ × ℝ => V a u)) :=
  Proofs.sec5_step1_complex_structure_and_spatial_translations_on_HOS_proof P X_bar H_OS ι S_semi

/-- **Section 5.1 (moment growth (5.1) and factorial OS linear growth).**
Derives the real sub-Gaussian L^q moment growth (5.1) and Osterwalder-Schrader sqrt(n!) linear growth bound directly from the continuum proxy bound (2.1) and variance bound (2.2). -/
theorem sec5_step2_moment_growth_and_os_linear_growth_from_F
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ) :
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    -- Part I clauses of Theorem F (word for word)
    (∀ f, AEMeasurable (X_bar f) P) →
    (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) →
    (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
          C_proxy * I_cont (fun x => |f x|) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    -- Conclusion (Step 2)
    ∃ (C_q C_sp C_1 C_2 : ℝ), 0 < C_q ∧ 0 < C_sp ∧ 0 < C_1 ∧ 0 < C_2 ∧
      (∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (q : ℝ), 2 ≤ q →
        MeasureTheory.Integrable (fun ω => |X_bar f ω| ^ q) P ∧
        (∫ ω, |X_bar f ω| ^ q ∂P) ^ (1 / q) ≤
          C_q * (∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume) +
          C_q * Real.sqrt q * Real.sqrt (I_cont (fun x => |f x|))) ∧
      (∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (M_inf : ℝ),
        (∀ x : ℝ × ℝ × ℝ, |f x| ≤ M_inf) →
        Real.sqrt (I_cont (fun x => |f x|)) ≤
          C_sp * ((∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume) + M_inf)) ∧
      (∀ (j : ℕ) (f : Fin j → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (M_inf : Fin j → ℝ),
        (∀ i : Fin j, ∀ x : ℝ × ℝ × ℝ, |f i x| ≤ M_inf i) →
        MeasureTheory.Integrable (fun ω => ∏ i : Fin j, X_bar (f i) ω) P ∧
        |∫ ω, ∏ i : Fin j, X_bar (f i) ω ∂P| ≤
          (C_1 * Real.sqrt ((j : ℝ) + 1)) ^ j *
            ∏ i : Fin j, ((∫ x : ℝ × ℝ × ℝ, |f i x| ∂MeasureTheory.volume) + M_inf i) ∧
        |∫ ω, ∏ i : Fin j, X_bar (f i) ω ∂P| ≤
          C_2 ^ j * Real.sqrt (Nat.factorial j : ℝ) *
            ∏ i : Fin j, ((∫ x : ℝ × ℝ × ℝ, |f i x| ∂MeasureTheory.volume) + M_inf i)) :=
  Proofs.sec5_step2_moment_growth_and_os_linear_growth_from_F_proof Δ hΔ P X_bar

/-- **Section 5.1 (regularity H1, exponential reflection positivity H3, and clustering H4).**
Proves regularity (H1), exponential reflection positivity on {t > 0} (H3), and, for compactly supported tests, exponential clustering at rate m (H4) directly from the scaling-limit theorem. -/
theorem sec5_steps2_3p_4p_jaffe_hypotheses_from_F
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (m : ℝ) :
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
        (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
        (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
        ∀ ω, G ω = F (fun l => ω (f l))}
    let oneVec : H_OS := ι (fun _ => (1 : ℂ))
    let iVec : H_OS := ι (fun _ => Complex.I)
    let Centered : Set H_OS :=
      {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
    let L : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
      fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
    -- Part I clauses of Theorem F
    (∀ f, AEMeasurable (X_bar f) P) →
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
    (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) →
    (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
          C_proxy * I_cont (fun x => |f x|) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi ϑ P P →
    (∀ a : ℝ × ℝ × ℝ,
      @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
        MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) →
    (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) →
    0 < m →
    (∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t →
      ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖) →
    -- Conclusion: (H1), (H3), and (H4)
    (∃ (r : ℕ) (C_1 C_2 : ℝ), 0 < C_1 ∧ 0 < C_2 ∧
      ∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
        let p_r : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℝ := fun g =>
          ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1),
            SchwartzMap.seminorm ℝ a b g
        MeasureTheory.Integrable (fun ω => ∏ i : Fin n, X_bar (f i) ω) P ∧
        |∫ ω, ∏ i : Fin n, X_bar (f i) ω ∂P| ≤
          (C_1 * Real.sqrt ((n : ℝ) + 1)) ^ n * ∏ i : Fin n, p_r (f i) ∧
        |∫ ω, ∏ i : Fin n, X_bar (f i) ω ∂P| ≤
          C_2 ^ n * Real.sqrt (Nat.factorial n : ℝ) * ∏ i : Fin n, p_r (f i)) ∧
    (∀ (n : ℕ) (f f_refl : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (c : Fin n → ℂ),
      (∀ i, tsupport (f i : (ℝ × ℝ × ℝ) → ℝ) ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}) →
      (∀ i x, f_refl i x = f i (refl3 x)) →
      0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * L (f j - f_refl i)).re) ∧
    (∀ (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
      HasCompactSupport (g : (ℝ × ℝ × ℝ) → ℝ) →
      ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 ≤ t →
        ∀ (g_t : SchwartzMap (ℝ × ℝ × ℝ) ℝ), (∀ x, g_t x = g (trans3 (0, 0, t) x)) →
          ‖L (f + g_t) - L f * L g‖ ≤ C * Real.exp (-m * t)) :=
  Proofs.sec5_steps2_3p_4p_jaffe_hypotheses_from_F_proof Δ hΔ P X_bar H_OS ι S_semi m

/-- **Section 5.1 (isometric embedding j : H -> H_OS and coincident-strip fourth-cumulant vanishing).**
Constructs the R-linear isometry j : H -> H_OS intertwining i with J, R_t with S_semi, and spatial translations with V (with centered linear smear matching), and proves that the ordered 4-point Wick identity forces the fourth cumulant of every smooth compact test to vanish. -/
theorem sec5_step6p_isometric_embedding_HW_into_HOS_and_nongaussian
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (J : H_OS →L[ℝ] H_OS)
    (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS))
    (H_W : Type) [NormedAddCommGroup H_W] [InnerProductSpace ℂ H_W] [CompleteSpace H_W]
    (R_t : ℝ → (H_W →L[ℂ] H_W))
    (U_sp : ℝ × ℝ → (H_W →L[ℂ] H_W))
    (p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H_W) :
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let IsOrderedList : List ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun L =>
      (∀ f ∈ L, IsPosTest f) ∧
      ∀ (i j : Fin L.length), i < j →
        ∀ x ∈ tsupport (L.get i), ∀ y ∈ tsupport (L.get j), x.2.2 < y.2.2
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
        (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
        (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
        ∀ ω, G ω = F (fun l => ω (f l))}
    let oneVec : H_OS := ι (fun _ => (1 : ℂ))
    let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
    -- Part I of Theorem F + Step 1 (J, V)
    (∀ f, AEMeasurable (X_bar f) P) →
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
    (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) →
    (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
          C_proxy * I_cont (fun x => |f x|) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi ϑ P P →
    (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) →
    (∀ G ∈ 𝒜_cyl, J (ι G) = ι (fun ω => Complex.I * G ω)) →
    (∀ u : H_OS, J (J u) = -u) →
    (∀ u v : H_OS, @inner ℝ H_OS _ (J u) (J v) = @inner ℝ H_OS _ u v) →
    (∀ (a : ℝ × ℝ), ∀ G ∈ 𝒜_cyl, V a (ι G) = ι (fun ω => G (transΩ (a.1, a.2, 0) ω))) →
    -- W9 clauses of the cited reconstruction theorem
    closure (Submodule.span ℂ {v : H_W | ∃ L, IsOrderedList L ∧ v = p_ord L} : Set H_W) = Set.univ →
    (∀ L₁ L₂, IsOrderedList L₁ → IsOrderedList L₂ →
      @inner ℂ H_W _ (p_ord L₁) (p_ord L₂) =
        ((∫ ω, (L₁.map (fun f => ω (fun x => f (refl3 x)))).prod *
               (L₂.map (fun g => ω g)).prod ∂P : ℝ) : ℂ)) →
    (∀ t : ℝ, 0 ≤ t → ∀ L, IsOrderedList L →
      R_t t (p_ord L) = p_ord (L.map (fun f x => f (trans3 (0, 0, t) x)))) →
    (∀ (a : ℝ × ℝ) (L : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L →
      U_sp a (p_ord L) = p_ord (L.map (fun f x => f (trans3 (a.1, a.2, 0) x)))) →
    -- Conclusion (Step 6': isometric embedding j + coincident-strip non-Gaussianity)
    (∃ j : H_W →L[ℝ] H_OS,
      (∀ u v : H_W, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H_W _ u v).re) ∧
      (∀ u : H_W, j (Complex.I • u) = J (j u)) ∧
      j (p_ord []) = oneVec ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u : H_W, j (R_t t u) = S_semi t (j u)) ∧
      (∀ (a : ℝ × ℝ) (u : H_W), j (U_sp a u) = V a (j u)) ∧
      (∀ f, IsPosTest f →
        j (p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • p_ord []) = ι (linCentered f))) ∧
    (∀ f, IsTest f →
      (∀ g : Fin 4 → (ℝ × ℝ × ℝ) → ℝ,
        (∀ l, IsTest (g l)) →
        (∀ l₁ l₂, l₁ < l₂ → ∀ x ∈ tsupport (g l₁), ∀ y ∈ tsupport (g l₂), x.2.2 < y.2.2) →
        let m1 : Fin 4 → ℝ := fun l => ∫ ω, ω (g l) ∂P
        let c2 : Fin 4 → Fin 4 → ℝ := fun i j => ∫ ω, (ω (g i) - m1 i) * (ω (g j) - m1 j) ∂P
        (∫ ω, ∏ l : Fin 4, (ω (g l) - m1 l) ∂P) =
          c2 0 1 * c2 2 3 + c2 0 2 * c2 1 3 + c2 0 3 * c2 1 2) →
      let a1 := ∫ ω, ω f ∂P
      let a2 := ∫ ω, (ω f) ^ 2 ∂P
      let a3 := ∫ ω, (ω f) ^ 3 ∂P
      let a4 := ∫ ω, (ω f) ^ 4 ∂P
      a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 = 0) :=
  Proofs.sec5_step6p_isometric_embedding_HW_into_HOS_and_nongaussian_proof Δ hΔ P X_bar H_OS ι S_semi J V H_W R_t U_sp p_ord

/-- **Section 5.2 (hyperboloid mass lower edge m from Lorentz invariance and energy gap).**
Proves that Lorentz boost covariance and energy gap k^0 >= m off the vacuum force the invariant-mass spectral support to satisfy mass >= m. -/
theorem sec5_step7_mass_lower_edge_from_lorentz_and_gap
    (m : ℝ) (hm : 0 < m)
    (S : Set (ℝ × ℝ × ℝ)) :
    let lorentzBoost : ℝ → ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun θ η q =>
      let ppar := Real.cos θ * q.2.1 + Real.sin θ * q.2.2
      let pperp := -Real.sin θ * q.2.1 + Real.cos θ * q.2.2
      let E' := Real.cosh η * q.1 + Real.sinh η * ppar
      let ppar' := Real.sinh η * q.1 + Real.cosh η * ppar
      (E', Real.cos θ * ppar' - Real.sin θ * pperp, Real.sin θ * ppar' + Real.cos θ * pperp)
    let massOf : (ℝ × ℝ × ℝ) → ℝ := fun q =>
      Real.sqrt (q.1 ^ 2 - (q.2.1 ^ 2 + q.2.2 ^ 2))
    S.Nonempty →
    (∀ q ∈ S, Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2) ≤ q.1) →
    (∀ q ∈ S, m ≤ q.1) →
    (∀ ε : ℝ, 0 < ε → ∃ q ∈ S, q.1 < m + ε) →
    (∀ (θ η : ℝ) (q : ℝ × ℝ × ℝ), q ∈ S → lorentzBoost θ η q ∈ S) →
    -- Conclusion (Step 7)
    (∀ q ∈ S, m ^ 2 ≤ q.1 ^ 2 - (q.2.1 ^ 2 + q.2.2 ^ 2)) ∧
    (∀ q ∈ S, m ≤ massOf q) ∧
    (∀ ε : ℝ, 0 < ε → ∃ q ∈ S, massOf q < m + ε) ∧
    sInf (massOf '' S) = m :=
  Proofs.sec5_step7_mass_lower_edge_from_lorentz_and_gap_proof m hm S

/-- **Section 5.4 (velocity homeomorphism onto open unit disk, null diagonal, and disjoint-velocity tensor density).**
Proves that the velocity map is a homeomorphism onto the open unit disk with explicit inverse, proves null measure of coincident-velocity diagonals, and proves density of pairwise velocity-separated tensor combinations. -/
theorem sec5_step13_velocity_diffeo_null_diagonal_and_disjoint_tensor_density :
    (∀ lam : ℝ, 0 < lam →
      let vel : (ℝ × ℝ) → (ℝ × ℝ) := fun p =>
        let ω := Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)
        (p.1 / ω, p.2 / ω)
      let invVel : (ℝ × ℝ) → (ℝ × ℝ) := fun u =>
        let s := lam / Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2))
        (s * u.1, s * u.2)
      (∀ p : ℝ × ℝ, (vel p).1 ^ 2 + (vel p).2 ^ 2 < 1) ∧
      (∀ p : ℝ × ℝ, invVel (vel p) = p) ∧
      (∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 < 1 → vel (invVel u) = u) ∧
      Continuous vel ∧
      ContinuousOn invVel {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 < 1}) ∧
    (∀ (r : ℕ) (lam : Fin r → ℝ), (∀ i, 0 < lam i) →
      let vel : Fin r → (ℝ × ℝ) → (ℝ × ℝ) := fun i p =>
        let ω := Real.sqrt ((lam i) ^ 2 + p.1 ^ 2 + p.2 ^ 2)
        (p.1 / ω, p.2 / ω)
      let D_coinc : Set (Fin r → ℝ × ℝ) :=
        {p | ∃ i j : Fin r, i ≠ j ∧ vel i (p i) = vel j (p j)}
      (MeasureTheory.volume : MeasureTheory.Measure (Fin r → ℝ × ℝ)) D_coinc = 0) ∧
    (∀ (r : ℕ) (lam : Fin r → ℝ), (∀ i, 0 < lam i) →
      let vel : Fin r → (ℝ × ℝ) → (ℝ × ℝ) := fun i p =>
        let ω := Real.sqrt ((lam i) ^ 2 + p.1 ^ 2 + p.2 ^ 2)
        (p.1 / ω, p.2 / ω)
      ∀ (Ψ : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (Fin r → ℝ × ℝ)))
        (ε : ℝ), 0 < ε →
        ∃ (M : ℕ) (c : Fin M → ℂ) (f : Fin M → Fin r → (ℝ × ℝ) → ℂ),
          (∀ α i, ContDiff ℝ (⊤ : ℕ∞) (f α i) ∧ HasCompactSupport (f α i)) ∧
          (∀ α i j, i ≠ j →
            Disjoint (vel i '' tsupport (f α i)) (vel j '' tsupport (f α j))) ∧
          (∫ p : Fin r → ℝ × ℝ,
            ‖(Ψ : (Fin r → ℝ × ℝ) → ℂ) p - ∑ α : Fin M, c α * ∏ i : Fin r, f α i (p i)‖ ^ 2
              ∂MeasureTheory.volume) < ε ^ 2) :=
  Proofs.sec5_step13_velocity_diffeo_null_diagonal_and_disjoint_tensor_density_proof

/-- **Section 5.2 (boost-only mass gap, atomless spatial momentum, flat vectors, Lemma 5.2, and Prop. 5.3).**
Proves mass >= m off the vacuum, atomless spatial-momentum projections, flat-vector construction on [-a, a]^2, Lemma 5.2 for disjoint mass sets, and, given a uniform flat-vector cap and nonzero vectors orthogonal to the vacuum with mass in [m, m + eps] for every eps > 0, a finite set F_b in [m, b] with m in F_b that contains all masses in [m, b] (replacing the direct-integral decomposition by boost-only spectral analysis). -/
theorem sec5_steps7p_8p_lemma52_and_prop53_without_direct_integral
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℝ) (hm : 0 < m)
    (Ω : H) (hΩ : ‖Ω‖ = 1)
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (R : ℝ → (H →L[ℂ] H))
    (B₁ B₂ : ℝ → (H →L[ℂ] H))
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ_spec : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ_spec ψ)] :
    let Λ₁ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)
    let Λ₂ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k a =>
      k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let ForwardCone : Set (ℝ × ℝ × ℝ) :=
      {k | 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2}
    -- Translations U: unitary group (W7)
    (U (0, 0, 0) = ContinuousLinearMap.id ℂ H) →
    (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) →
    (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) →
    -- Boosts: unitary, strongly continuous, fix Ω, Lorentz-covariant spectral measure
    (∀ η ψ, ‖B₁ η ψ‖ = ‖ψ‖) →
    (∀ η ψ, ‖B₂ η ψ‖ = ‖ψ‖) →
    (∀ ψ, Continuous (fun η => B₁ η ψ)) →
    (∀ ψ, Continuous (fun η => B₂ η ψ)) →
    (∀ η, B₁ η Ω = Ω) →
    (∀ η, B₂ η Ω = Ω) →
    (∀ η ψ, μ_spec (B₁ η ψ) = MeasureTheory.Measure.map (Λ₁ η) (μ_spec ψ)) →
    (∀ η ψ, μ_spec (B₂ η ψ) = MeasureTheory.Measure.map (Λ₂ η) (μ_spec ψ)) →
    -- Spectral measure E & μ_spec (textbook spectral theorem for U, R)
    (∀ A, MeasurableSet A → ∀ ψ, ((μ_spec ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ_spec ψ A).toReal) →
    (∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ)) →
    (∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ∀ ψ₁ ψ₂, @inner ℂ H _ (E A ψ₁) (E B ψ₂) = 0) →
    (∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)) →
    (∀ A, MeasurableSet A → ∀ t, 0 ≤ t → ∀ ψ, R t (E A ψ) = E A (R t ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, @inner ℂ H _ Ω ψ = 0 → @inner ℂ H _ Ω (E A ψ) = 0) →
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ_spec ψ)) →
    (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R t ψ) =
      ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ_spec ψ) : ℝ) : ℂ)) →
    (∀ ψ, μ_spec ψ ForwardConeᶜ = 0) →
    (∀ ψ, @inner ℂ H _ Ω ψ = 0 → μ_spec ψ {k | k.2.2 < m} = 0) →
    -- Functional calculus L²(μ_spec ψ) → H (part of the textbook spectral theorem for U)
    (∀ ψ, ∃ Φ_fc : MeasureTheory.Lp ℂ 2 (μ_spec ψ) →L[ℂ] H,
      (∀ f g, @inner ℂ H _ (Φ_fc f) (Φ_fc g) = @inner ℂ _ _ f g) ∧
      (∀ f (A : Set (ℝ × ℝ × ℝ)), MeasurableSet A →
        μ_spec (Φ_fc f) A =
          ∫⁻ k in A, ENNReal.ofReal (‖(f : (ℝ × ℝ × ℝ) → ℂ) k‖ ^ 2) ∂(μ_spec ψ)) ∧
      (∀ f, @inner ℂ H _ Ω ψ = 0 → @inner ℂ H _ Ω (Φ_fc f) = 0)) →
    -- Conclusions: Steps 7', 8'a, 8'b, 8'c (Lemma 5.2), and Proposition 5.3!
    -- (1) Step 7': mass ≥ m off the vacuum
    (∀ ψ, @inner ℂ H _ Ω ψ = 0 →
      μ_spec ψ {k | k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) < m ^ 2} = 0) ∧
    -- (2) Step 8'a: Lebesgue-null spatial momentum sets annihilate ψ ⊥ Ω
    (∀ ψ, @inner ℂ H _ Ω ψ = 0 →
      ∀ N : Set (ℝ × ℝ), MeasurableSet N →
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 →
        E {k : ℝ × ℝ × ℝ | (k.1, k.2.1) ∈ N} ψ = 0) ∧
    -- (3) Step 8'b: Flat vector on [-a, a]² preserving mass support I
    (∀ ψ, @inner ℂ H _ Ω ψ = 0 → ψ ≠ 0 →
      ∀ I : Set ℝ, MeasurableSet I → I ⊆ Set.Ici m →
        μ_spec ψ {k | mass k ∉ I} = 0 →
        ∀ a : ℝ, 0 < a →
          ∃ ξ : H, @inner ℂ H _ Ω ξ = 0 ∧
            μ_spec ξ {k | mass k ∉ I} = 0 ∧
            μ_spec ξ {k | a < |k.1| ∨ a < |k.2.1|} = 0 ∧
            ∀ x : ℝ × ℝ, @inner ℂ H _ ξ (U (x.1, x.2, 0) ξ) =
              ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
                ∫ p in (Set.Icc (-a) a ×ˢ Set.Icc (-a) a),
                  Complex.exp (-Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ))
                    ∂MeasureTheory.volume) ∧
    -- (4) Step 8'c (Lemma 5.2): n flat vectors from n disjoint mass sets I_1, ..., I_n ⊆ [m, b]
    (∀ (b y₀ a : ℝ), m ≤ b → 0 < y₀ → 0 < a → b ^ 2 + 2 * a ^ 2 ≤ y₀ ^ 2 →
      ∀ (n : ℕ) (I : Fin n → Set ℝ) (ψ : Fin n → H),
        (∀ j, MeasurableSet (I j) ∧ I j ⊆ Set.Icc m b) →
        (∀ i j, i ≠ j → Disjoint (I i) (I j)) →
        (∀ j, @inner ℂ H _ Ω (ψ j) = 0 ∧ ψ j ≠ 0 ∧ μ_spec (ψ j) {k | mass k ∉ I j} = 0) →
        ∃ ξ : Fin n → H,
          (∀ j, @inner ℂ H _ Ω (ξ j) = 0 ∧ μ_spec (ξ j) {k | mass k ∉ I j} = 0) ∧
          (∀ (j k : Fin n) (x y : ℤ × ℤ),
            @inner ℂ H _
              (U ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a), 0) (ξ j))
              (U ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a), 0) (ξ k)) =
            if j = k ∧ x = y then 1 else 0) ∧
          (∀ (t : ℝ), 0 ≤ t → ∀ j, Real.exp (-t * y₀) ≤ (@inner ℂ H _ (ξ j) (R t (ξ j))).re)) ∧
    -- (5) Proposition 5.3 (from Step 9' uniform cap N_cap on flat vectors at (y₀, a) + shell near m)
    (∀ (b y₀ a : ℝ), m ≤ b → b < 2 * m → 0 < y₀ → 0 < a → b ^ 2 + 2 * a ^ 2 ≤ y₀ ^ 2 →
      ∀ N_cap : ℕ,
        (∀ (n : ℕ) (ξ : Fin n → H),
          (∀ (j k : Fin n) (x y : ℤ × ℤ),
            @inner ℂ H _
              (U ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a), 0) (ξ j))
              (U ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a), 0) (ξ k)) =
            if j = k ∧ x = y then 1 else 0) →
          (∀ (t : ℝ), 0 ≤ t → ∀ j, Real.exp (-t * y₀) ≤ (@inner ℂ H _ (ξ j) (R t (ξ j))).re) →
          n ≤ N_cap) →
        (∀ ε : ℝ, 0 < ε → ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧
          μ_spec ψ {k | mass k ∉ Set.Icc m (m + ε)} = 0) →
        ∃ F_b : Finset ℝ,
          (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
          m ∈ F_b ∧
          (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
            μ_spec ψ {k | m ≤ mass k ∧ mass k ≤ b ∧ mass k ∉ (F_b : Set ℝ)} = 0) ∧
          (∀ lam ∈ F_b, ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧
            μ_spec ψ {k | mass k ≠ lam} = 0)) :=
  Proofs.sec5_steps7p_8p_lemma52_and_prop53_without_direct_integral_proof m hm Ω hΩ U R B₁ B₂ E μ_spec

/-- **Section 5.2 (Hahn-Hellinger multiplicity families to mutually orthogonal flat vectors).**
Converts any Hahn-Hellinger multiplicity family of size n (same momentum spectral measure and mutually orthogonal translates) into n mutually orthogonal flat vectors on [-a, a]^2 preserving mass support. -/
theorem sec5_step8pd_multfam_to_orthogonal_flat_vectors
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℝ) (hm : 0 < m)
    (Ω : H) (hΩ : ‖Ω‖ = 1)
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (B₁ B₂ : ℝ → (H →L[ℂ] H))
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ_spec : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ_spec ψ)] :
    let Λ₁ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)
    let Λ₂ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k a =>
      k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let ForwardCone : Set (ℝ × ℝ × ℝ) :=
      {k | 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2}
    let MultFam : ∀ n : ℕ, (Fin n → H) → Set ℝ → Prop := fun n ψ S =>
      (∀ i : Fin n, @inner ℂ H _ Ω (ψ i) = 0 ∧ ψ i ≠ 0 ∧ μ_spec (ψ i) {k | mass k ∉ S} = 0) ∧
      (∀ i j : Fin n, μ_spec (ψ i) = μ_spec (ψ j)) ∧
      (∀ i j : Fin n, i ≠ j → ∀ a : ℝ × ℝ × ℝ, @inner ℂ H _ (ψ i) (U a (ψ j)) = 0)
    -- Translations U: unitary group (W7)
    (U (0, 0, 0) = ContinuousLinearMap.id ℂ H) →
    (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) →
    (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) →
    -- Boosts: unitary, strongly continuous, fix Ω, Lorentz-covariant with U and μ_spec (W7 + g1)
    (B₁ 0 = ContinuousLinearMap.id ℂ H) →
    (B₂ 0 = ContinuousLinearMap.id ℂ H) →
    (∀ η η' ψ, B₁ (η + η') ψ = B₁ η (B₁ η' ψ)) →
    (∀ η η' ψ, B₂ (η + η') ψ = B₂ η (B₂ η' ψ)) →
    (∀ η ψ, ‖B₁ η ψ‖ = ‖ψ‖) →
    (∀ η ψ, ‖B₂ η ψ‖ = ‖ψ‖) →
    (∀ ψ, Continuous (fun η => B₁ η ψ)) →
    (∀ ψ, Continuous (fun η => B₂ η ψ)) →
    (∀ η, B₁ η Ω = Ω) →
    (∀ η, B₂ η Ω = Ω) →
    (∀ η a ψ, B₁ η (U a ψ) = U (Λ₁ η a) (B₁ η ψ)) →
    (∀ η a ψ, B₂ η (U a ψ) = U (Λ₂ η a) (B₂ η ψ)) →
    (∀ η ψ, μ_spec (B₁ η ψ) = MeasureTheory.Measure.map (Λ₁ η) (μ_spec ψ)) →
    (∀ η ψ, μ_spec (B₂ η ψ) = MeasureTheory.Measure.map (Λ₂ η) (μ_spec ψ)) →
    -- Spectral measure E & μ_spec (W8 + g2)
    (∀ A, MeasurableSet A → ∀ ψ, ((μ_spec ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ_spec ψ A).toReal) →
    (∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ)) →
    (∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ∀ ψ₁ ψ₂, @inner ℂ H _ (E A ψ₁) (E B ψ₂) = 0) →
    (∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, @inner ℂ H _ Ω ψ = 0 → @inner ℂ H _ Ω (E A ψ) = 0) →
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ_spec ψ)) →
    (∀ ψ, μ_spec ψ ForwardConeᶜ = 0) →
    (∀ ψ, @inner ℂ H _ Ω ψ = 0 → μ_spec ψ {k | k.2.2 < m} = 0) →
    -- Conclusion (Step 8'd)
    ∀ (n : ℕ) (ψ : Fin n → H) (I : Set ℝ),
      MeasurableSet I → I ⊆ Set.Ici m → MultFam n ψ I →
      ∀ a : ℝ, 0 < a →
        ∃ ξ : Fin n → H,
          (∀ i : Fin n, @inner ℂ H _ Ω (ξ i) = 0 ∧
            μ_spec (ξ i) {k | mass k ∉ I} = 0 ∧
            μ_spec (ξ i) {k | a < |k.1| ∨ a < |k.2.1|} = 0) ∧
          (∀ (i j : Fin n) (x : ℝ × ℝ),
            @inner ℂ H _ (ξ i) (U (x.1, x.2, 0) (ξ j)) =
              if i = j then
                ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
                  ∫ p in (Set.Icc (-a) a ×ˢ Set.Icc (-a) a),
                    Complex.exp (-Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ))
                      ∂MeasureTheory.volume
              else 0) :=
  Proofs.sec5_step8pd_multfam_to_orthogonal_flat_vectors_proof m hm Ω hΩ U B₁ B₂ E μ_spec

/-- **Section 5.2 (rounded time shifts and uniform flat-vector multiplicity cap in H_OS).**
Proves lattice time-shift rounding and a uniform finite upper bound n <= N on orthonormal (pi/a)Z^2-translate flat-vector families in H_OS below energy 2m directly from Theorem 4.1 and Lemma 4.2. -/
theorem sec5_step9p_flat_vector_cap_in_HOS_from_F
    (reg : Regime) (seq : RegimeSequence reg)
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (J : H_OS →L[ℝ] H_OS)
    (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS))
    (m : ℝ) (hm : 0 < m)
    -- Concrete torus spectra from Part III of Theorem F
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
    (y₀ a : ℝ) (ha : 0 < a) (hy : y₀ < 2 * m) :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let pt : ℕ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let smearSchwartz : ∀ (k : ℕ), SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ :=
      fun k f σ => (seq.S k)⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K_lip : Fin d → ℝ),
        (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K_lip l) ∧
        (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K_lip l * |x l - y l|) ∧
        ∀ ω, G ω = F (fun l => ω (f l))}
    let innerC : H_OS → H_OS → ℂ := fun u v =>
      ((@inner ℝ H_OS _ u v : ℝ) : ℂ) + Complex.I * ((@inner ℝ H_OS _ (J u) v : ℝ) : ℂ)
    -- Scale decay premise (follows from premises (3)-(4) of Theorem F)
    Filter.Tendsto (fun k => ((seq.R k : ℝ) ^ 2) / seq.S k) Filter.atTop (nhds 0) →
    -- Part I clauses of Theorem F
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
    (∀ (a b_s : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b_s • g) =ᵐ[P] (fun ω => a * X_bar f ω + b_s * X_bar g ω)) →
    (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
      Filter.Tendsto
        (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearSchwartz k (g l) σ : ℝ) : ℂ)) ∂(μ k))
        Filter.atTop
        (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P))) →
    (∃ (C_var c_mean : ℝ), 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi ϑ P P →
    (∀ a : ℝ × ℝ × ℝ,
      @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
        MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) →
    closure (ι '' 𝒜_cyl) = Set.univ →
    (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) →
    (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖) →
    -- Step 1 clauses (J, V)
    (∀ G ∈ 𝒜_cyl, J (ι G) = ι (fun ω => Complex.I * G ω)) →
    (∀ u : H_OS, J (J u) = -u) →
    (∀ u v : H_OS, @inner ℝ H_OS _ (J u) (J v) = @inner ℝ H_OS _ u v) →
    (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, J (S_semi t u) = S_semi t (J u)) →
    (∀ (a : ℝ × ℝ), ∀ G ∈ 𝒜_cyl, V a (ι G) = ι (fun ω => G (transΩ (a.1, a.2, 0) ω))) →
    (∀ (a : ℝ × ℝ) (u v : H_OS), @inner ℝ H_OS _ (V a u) (V a v) = @inner ℝ H_OS _ u v) →
    (∀ (a : ℝ × ℝ) (t : ℝ), 0 ≤ t → ∀ u : H_OS, V a (S_semi t u) = S_semi t (V a u)) →
    (∀ (a : ℝ × ℝ) (u : H_OS), V a (J u) = J (V a u)) →
    -- Part III clauses of Theorem F (concrete torus spectra, Theorem 4.1, Lemma 4.2)
    (∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
        (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2)) →
    (∀ y : ℝ, 0 < y → y < 2 * m →
      ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
        ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
          ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
            C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) →
    (∃ C c : ℝ, ∃ k0 w0 : ℕ, 0 < C ∧ 0 < c ∧
      ∀ (k w : ℕ), k0 ≤ k → ∀ (hw : max w0 100 ≤ w),
        let R := seq.R k
        let hw1 : 1 ≤ w :=
          Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w0 100) hw))
        letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
        let N : ℕ := w * R
        let P_tr := markovKernelOfPerron (torusTransferMatrix w w R (seq.β k) (seq.h k))
          (perron k w w hw1 hw1) (perronVec k w w hw1 hw1)
        let π := stationaryLawOfPerron (perronVec k w w hw1 hw1)
        let r_A : ℕ := (7 * w * R) / 20
        let r_B : ℕ := (9 * w * R) / 20
        let k_off : ℕ := N - 2 * r_B - 2
        ∀ (x : ℤ × ℤ × ℤ) (f : SpinConfig ↥(cubePts x r_A) → ℝ) (B_f : ℝ),
          (∀ τ_c, |f τ_c| ≤ B_f) →
          let emb_A_cyl : ↥(cubePts x r_A) → Fin N × TorusRow w w R := fun u =>
            (Fin.ofNat N (k_off + Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ))),
             (((u.1.1 - x.1 : ℤ) : ZMod N), ((u.1.2.1 - x.2.1 : ℤ) : ZMod N)))
          let E_cyl : ℝ :=
            ∑ s : Fin N → SpinConfig (TorusRow w w R),
              (π (s (Fin.ofNat N 0)) *
                ∏ j : Fin (N - 1), P_tr (s (Fin.ofNat N j.1)) (s (Fin.ofNat N (j.1 + 1)))) *
              f (fun u => s (emb_A_cyl u).1 (emb_A_cyl u).2)
          let E_bulk : ℝ :=
            ∑ τ_c : SpinConfig ↥(cubePts x r_A),
              (μ k {σ | ∀ u : ↥(cubePts x r_A), σ u.1 = τ_c u}).toReal * f τ_c
          |E_cyl - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f) →
    -- Conclusion (Step 9': rounding + uniform cap N on flat vectors in H_OS)
    (∀ G ∈ 𝒜_cyl, ∀ t : ℝ, 0 < t →
      Filter.Tendsto
        (fun k => ‖ι (fun ω => G (τ (((Nat.floor ((seq.R k : ℝ) * t) : ℕ) : ℝ) / (seq.R k : ℝ)) ω)) -
          ι (fun ω => G (τ t ω))‖)
        Filter.atTop (nhds 0)) ∧
    (∃ N : ℕ, ∀ (n : ℕ) (ξ : Fin n → H_OS),
      (∀ (j k : Fin n) (x y : ℤ × ℤ),
        innerC (V ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a)) (ξ j))
               (V ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a)) (ξ k)) =
          if j = k ∧ x = y then 1 else 0) →
      (∀ (t : ℝ), 0 ≤ t → ∀ j, Real.exp (-t * y₀) ≤ @inner ℝ H_OS _ (ξ j) (S_semi t (ξ j))) →
      n ≤ N) :=
  Proofs.sec5_step9p_flat_vector_cap_in_HOS_from_F_proof reg seq μ P X_bar H_OS ι S_semi J V m hm spec perron perronVec y₀ a ha hy

/-- **Section 5.3 (Euclidean Kallen-Lehmann mass representation (5.3) from reflection positivity).**
Constructs the nonnegative Borel mass measure sigma supported on [m, infinity) satisfying the exact Yukawa covariance representation (5.3) for disjoint compact Schwartz tests directly from Euclidean invariance, reflection positivity, and the energy measures tau_f of the linear smears (which are a premise here and are supplied by the glue theorem). -/
theorem sec5_step10a_mass_representation_from_F
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (m : ℝ) :
    let norm3 : (ℝ × ℝ × ℝ) → ℝ := fun x => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let matApply : Matrix (Fin 3) (Fin 3) ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun O x =>
      (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2,
       O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
       O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)
    let IsEuclMap : ((ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) → Prop := fun T =>
      (∃ a : ℝ × ℝ × ℝ, T = trans3 a) ∨
      T = refl3 ∨
      (∃ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 ∧ O.det = 1 ∧ T = matApply O)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
        (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
        (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
        ∀ ω, G ω = F (fun l => ω (f l))}
    let oneVec : H_OS := ι (fun _ => (1 : ℂ))
    let iVec : H_OS := ι (fun _ => Complex.I)
    let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
    let Centered : Set H_OS :=
      {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
    -- Part I clauses of Theorem F
    (∀ f, AEMeasurable (X_bar f) P) →
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
    (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) →
    (∃ (C_var c_mean : ℝ), 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    (∀ (T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)), IsEuclMap T →
      ∀ (f f' : SchwartzMap (ℝ × ℝ × ℝ) ℝ), (∀ x, f' x = f (T x)) →
        (∫ ω, Complex.exp (Complex.I * (X_bar f' ω : ℂ)) ∂P) =
          ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P) →
    @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi ϑ P P →
    (∀ a : ℝ × ℝ × ℝ,
      @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
        MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) →
    (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) →
    S_semi 0 = ContinuousLinearMap.id ℝ H_OS →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)) →
    (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)) →
    (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖) →
    (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S_semi t u)) →
    (∀ u : H_OS, ContinuousOn (fun t : ℝ => S_semi t u) (Set.Ici 0)) →
    0 < m →
    (∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t →
      ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖) →
    -- Spectral representation of `S_semi` on positive-time linear smears (from W8 + embedding j)
    (∀ f, IsPosTest f → ∃ τ_f : MeasureTheory.Measure ℝ,
      MeasureTheory.IsFiniteMeasure τ_f ∧
      τ_f (Set.Iio m) = 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        @inner ℝ H_OS _ (ι (linCentered f)) (S_semi t (ι (linCentered f))) =
          ∫ E : ℝ, Real.exp (-t * E) ∂τ_f) →
    -- Conclusion (Step 10a: display (5.3) tied directly to X_bar)
    ∃ σ : MeasureTheory.Measure ℝ,
      σ (Set.Iio m) = 0 ∧
      (∀ r : ℝ, 0 < r → MeasureTheory.IntegrableOn (fun lam => yukawaKernel r lam) (Set.Ici m) σ) ∧
      ∀ f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
        HasCompactSupport (g : (ℝ × ℝ × ℝ) → ℝ) →
        Disjoint (tsupport (f : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (g : (ℝ × ℝ × ℝ) → ℝ)) →
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) * (X_bar g ω - ∫ ω', X_bar g ω' ∂P) ∂P) =
          ∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ,
            f x * g y * kallenLehmannCov σ m (norm3 (x - y))
              ∂MeasureTheory.volume ∂MeasureTheory.volume :=
  Proofs.sec5_step10a_mass_representation_from_F_proof P X_bar H_OS ι S_semi m

/-- **Section 5.3 (polarized two-test reflection pairing from reflection inner product).**
Derives the polarized off-diagonal reflection pairing <iota(lin f), S_t iota(lin g)> for distinct positive-time tests f, g from the reflection inner product on cylinder functions. -/
theorem sec5_polarized_linear_pairing_from_reflection_inner
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) :
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
        (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
        (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
        ∀ ω, G ω = F (fun l => ω (f l))}
    let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
    @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi ϑ P P →
    (∀ a : ℝ × ℝ × ℝ,
      @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
        MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) →
    (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) →
    ∀ f g, IsPosTest f → IsPosTest g → ∀ t : ℝ, 0 ≤ t →
      @inner ℝ H_OS _ (ι (linCentered f)) (S_semi t (ι (linCentered g))) =
        ∫ ω, (ω (fun x => f (refl3 x)) - ∫ ω', ω' (fun x => f (refl3 x)) ∂P) *
             (ω (fun x => g (trans3 (0, 0, t) x)) - ∫ ω', ω' (fun x => g (trans3 (0, 0, t) x)) ∂P) ∂P :=
  Proofs.sec5_polarized_linear_pairing_from_reflection_inner_proof P H_OS ι S_semi

/-- **Section 5.3 (vanishing spin spectrum in (m, m+2eps), Z = sigma({m}) > 0, and Theorem 1.1(c) asymptotics).**
Proves sigma((m, m + 2eps)) = 0 from the spectral gap above m, deduces 0 < sigma({m}) < infinity from the sharp linear edge sSup R_linear = m, and establishes the sharp Yukawa asymptotic with residue and mass-gap recovery. -/
theorem sec5_steps10b_10c_spin_residue_pos_and_asymptotics_of_polarized_pairing
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (H_W : Type) [NormedAddCommGroup H_W] [InnerProductSpace ℂ H_W] [CompleteSpace H_W]
    (Ω : H_W) (U : (ℝ × ℝ × ℝ) → (H_W →L[ℂ] H_W)) (R_t : ℝ → (H_W →L[ℂ] H_W))
    (μ_spec : H_W → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ_spec ψ)]
    (j : H_W →L[ℝ] H_OS)
    (p_lin : ((ℝ × ℝ × ℝ) → ℝ) → H_W)
    (σ : MeasureTheory.Measure ℝ)
    (m ε : ℝ) (hm : 0 < m) (hε : 0 < ε) :
    let norm3 : (ℝ × ℝ × ℝ) → ℝ := fun x => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k a =>
      k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
    let R_linear : Set ℝ :=
      {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
        ‖S_semi t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
    -- From Step 10a
    σ (Set.Iio m) = 0 →
    (∀ r : ℝ, 0 < r → MeasureTheory.IntegrableOn (fun lam => yukawaKernel r lam) (Set.Ici m) σ) →
    (∀ f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
      HasCompactSupport (g : (ℝ × ℝ × ℝ) → ℝ) →
      Disjoint (tsupport (f : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (g : (ℝ × ℝ × ℝ) → ℝ)) →
      (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) * (X_bar g ω - ∫ ω', X_bar g ω' ∂P) ∂P) =
        ∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ,
          f x * g y * kallenLehmannCov σ m (norm3 (x - y))
            ∂MeasureTheory.volume ∂MeasureTheory.volume) →
    -- From Part I of Theorem F + Step 6' embedding
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
    (∀ f g, IsPosTest f → IsPosTest g → ∀ t : ℝ, 0 ≤ t →
      @inner ℝ H_OS _ (ι (linCentered f)) (S_semi t (ι (linCentered g))) =
        ∫ ω, (ω (fun x => f (refl3 x)) - ∫ ω', ω' (fun x => f (refl3 x)) ∂P) *
             (ω (fun x => g (trans3 (0, 0, t) x)) - ∫ ω', ω' (fun x => g (trans3 (0, 0, t) x)) ∂P) ∂P) →
    (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)) →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)) →
    (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖) →
    BddAbove R_linear →
    sSup R_linear = m →
    (∀ u v : H_W, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H_W _ u v).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ u : H_W, j (R_t t u) = S_semi t (j u)) →
    (∀ f, IsPosTest f → @inner ℂ H_W _ Ω (p_lin f) = 0 ∧ j (p_lin f) = ι (linCentered f)) →
    (∀ f, IsPosTest f → ∀ x : ℝ × ℝ,
      U (x.1, x.2, 0) (p_lin f) = p_lin (fun y => f (trans3 (x.1, x.2, 0) y))) →
    -- Spectral measure of H_W + Proposition 5.3 gap in (m, m + 2ε)
    (∀ ψ a, @inner ℂ H_W _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ_spec ψ)) →
    (∀ ψ t, 0 ≤ t → @inner ℂ H_W _ ψ (R_t t ψ) =
      ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ_spec ψ) : ℝ) : ℂ)) →
    (∀ ψ, @inner ℂ H_W _ Ω ψ = 0 →
      μ_spec ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 ∧ m ≤ mass k)} = 0) →
    (∀ ψ, @inner ℂ H_W _ Ω ψ = 0 →
      μ_spec ψ {k | m < mass k ∧ mass k < m + 2 * ε} = 0) →
    -- Conclusion (Steps 10b & 10c / Theorem 1.1(c))
    σ (Set.Ioo m (m + 2 * ε)) = 0 ∧
    0 < (σ {m}).toReal ∧ σ {m} ≠ ⊤ ∧
    (∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      |kallenLehmannCov σ m r - (σ {m}).toReal * yukawaKernel r m| ≤
        C * Real.exp (-(m + ε) * r) / r) ∧
    Filter.Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r)
      Filter.atTop (nhds (σ {m}).toReal) ∧
    Filter.Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * kallenLehmannCov σ m r))
      Filter.atTop (nhds m) :=
  Proofs.sec5_steps10b_10c_spin_residue_pos_and_asymptotics_of_polarized_pairing_proof P X_bar H_OS ι S_semi H_W Ω U R_t μ_spec j p_lin σ m ε hm hε

/-- Section 5.4. For each fixed positive enlargement of the velocity box, the packets decay
rapidly, uniformly in s, outside the enlarged box scaled by t. -/
theorem sec5_step11A_packet_localized_on_velocity_box
    {S : Type} (h : S → (ℝ × ℝ × ℝ) → ℝ) (fh : (ℝ × ℝ × ℝ) → ℂ) (c d lo hi : ℝ × ℝ × ℝ)
    (hfh : ContDiff ℝ (⊤ : ℕ∞) fh)
    (hsupp : tsupport fh ⊆
      {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
        c.2.2 < k.2.2 ∧ k.2.2 < d.2.2})
    (hh : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (h s))
    (hbd : ∀ n : ℕ, 1 ≤ n → ∃ P : ℝ, ∀ s, ∀ k ∈ Set.Icc c d,
      ‖iteratedFDeriv ℝ n (h s) k‖ ≤ P)
    (hvel : ∀ s, ∀ k ∈ Set.Icc c d,
      (-(fderiv ℝ (h s) k (1, 0, 0)), -(fderiv ℝ (h s) k (0, 1, 0)), fderiv ℝ (h s) k (0, 0, 1))
        ∈ Set.Icc lo hi) :
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
      k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
    let Box : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ → Set (ℝ × ℝ × ℝ) := fun a b δ =>
      Set.Icc (a.1 - δ, a.2.1 - δ, a.2.2 - δ) (b.1 + δ, b.2.1 + δ, b.2.2 + δ)
    let pkt : S → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun s t x =>
      ∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h s k - mink k x : ℝ) : ℂ))
        ∂MeasureTheory.volume
    (∀ s t, Continuous (pkt s t)) ∧
    (∃ C : ℝ, ∀ s t x, ‖pkt s t x‖ ≤ C) ∧
    (∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ s t x,
      (¬ ∃ w ∈ Box lo hi δ, x = t • w) → ‖pkt s t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N) :=
  Proofs.sec5_step11A_packet_localized_on_velocity_box_proof h fh c d lo hi hfh hsupp hh hbd hvel

/-- **Section 5.4 (continuity and polynomial growth of translated Wightman strings).**
Proves continuity and polynomial norm growth in translation displacements for Wightman field strings. -/
theorem sec5_step11B_translated_strings_continuous_polynomial_growth
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (T : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (hlin : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b : ℂ)
      (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (r : ℕ) (U : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) :
    let Ψ : (Fin r → ℝ × ℝ × ℝ) → H := fun x =>
      Φ (List.ofFn (fun j => (U j).map (T (x j)))).flatten
    Continuous Ψ ∧ ∃ (C : ℝ) (M : ℕ), ∀ x, ‖Ψ x‖ ≤ C * (1 + ‖x‖) ^ M :=
  Proofs.sec5_step11B_translated_strings_continuous_polynomial_growth_proof Φ T hT hlin hbound r U

/-- **Section 5.4 (large-time spacelike separation of velocity boxes with spacelike differences).**
Proves that velocity boxes whose points differ by spacelike vectors yield pairwise spacelike-separated support regions for all sufficiently large |t|. -/
theorem sec5_step11C_velocity_boxes_spacelike_for_large_times
    (lo hi lo' hi' : ℝ × ℝ × ℝ)
    (hsep : ∀ w ∈ Set.Icc lo hi, ∀ w' ∈ Set.Icc lo' hi',
      (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) :
    let Sl : (ℝ × ℝ × ℝ) → Prop := fun z => z.2.2 ^ 2 < z.1 ^ 2 + z.2.1 ^ 2
    let Box : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ → Set (ℝ × ℝ × ℝ) := fun a b δ =>
      Set.Icc (a.1 - δ, a.2.1 - δ, a.2.2 - δ) (b.1 + δ, b.2.1 + δ, b.2.2 + δ)
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, ∃ T0 : ℝ, ∀ t : ℝ, T0 ≤ |t| →
      ∀ w ∈ Box lo hi δ, ∀ w' ∈ Box lo' hi' δ, ∀ y : ℝ × ℝ × ℝ, ‖y‖ ≤ ρ →
        Sl (t • w - t • w' + y) :=
  Proofs.sec5_step11C_velocity_boxes_spacelike_for_large_times_proof lo hi lo' hi' hsep

/-- **Section 5.4 (rapid decay of the commutator of two neighbouring packets with separate velocities in any
Wightman string, uniform in s).**
Proves that swapping two neighbouring packets with separate velocities (spacelike separated velocity boxes) in any Wightman
string of packets costs O((1 + |t|)^{-M}) for every M, uniformly in the boost interpolation parameter s, with zero external amplitude premises for real packets. -/
theorem sec5_step11D_commutator_decay_in_any_string_and_real_packets
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (T : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (hlin : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b : ℂ)
      (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hloc : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
      Φ (P ++ f :: g :: Q) = Φ (P ++ g :: f :: Q)) :
    let Sl : (ℝ × ℝ × ℝ) → Prop := fun z => z.2.2 ^ 2 < z.1 ^ 2 + z.2.1 ^ 2
    let Box : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ → Set (ℝ × ℝ × ℝ) := fun a b δ =>
      Set.Icc (a.1 - δ, a.2.1 - δ, a.2.2 - δ) (b.1 + δ, b.2.1 + δ, b.2.2 + δ)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
      k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
    -- Clause 1: General amplitude family (serving both Step 11 and Step 14 uniform in s)
    (∀ {S : Type} (r : ℕ) (U : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      (∀ j, ∀ f ∈ U j, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) →
      ∀ (amp : S → Fin r → ℝ → (ℝ × ℝ × ℝ) → ℂ) (lo hi : Fin r → ℝ × ℝ × ℝ),
        (∀ s j t, Continuous (amp s j t)) →
        (∃ (C : ℝ) (a : ℕ), ∀ s j t x, ‖amp s j t x‖ ≤ C * (1 + |t|) ^ a) →
        (∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ s j t x,
          (¬ ∃ w ∈ Box (lo j) (hi j) δ, x = t • w) → ‖amp s j t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N) →
        ∀ (i i' : Fin r), i'.val = i.val + 1 →
        (∀ w ∈ Set.Icc (lo i) (hi i), ∀ w' ∈ Set.Icc (lo i') (hi i'), Sl (w - w')) →
        let integrand : Equiv.Perm (Fin r) → S → ℝ → (Fin r → ℝ × ℝ × ℝ) → H := fun e s t x =>
          (∏ j, amp s (e j) t (x j)) •
            Φ (List.ofFn (fun j => (U (e j)).map (T (x j)))).flatten
        (∀ e s t, MeasureTheory.Integrable (integrand e s t) MeasureTheory.volume) ∧
        ∀ N : ℕ, ∃ C : ℝ, ∀ s t,
          ‖(∫ x, integrand (Equiv.refl _) s t x ∂MeasureTheory.volume) -
            (∫ x, integrand (Equiv.swap i i') s t x ∂MeasureTheory.volume)‖ ≤
            C / (1 + |t|) ^ N) ∧
    -- Clause 2: Real-packet corollary (packet, adjoint conjugate, or time derivative; zero amplitude premises)
    (∀ (r : ℕ) (U : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      (∀ j, ∀ f ∈ U j, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) →
      ∀ (lam : Fin r → ℝ), (∀ j, 0 < lam j) →
      ∀ (fh : Fin r → (ℝ × ℝ × ℝ) → ℂ) (c d : Fin r → ℝ × ℝ × ℝ)
        (isAdj isDeriv : Fin r → Bool),
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (fh j)) →
        (∀ j, tsupport (fh j) ⊆
          {k : ℝ × ℝ × ℝ | (c j).1 < k.1 ∧ k.1 < (d j).1 ∧
            (c j).2.1 < k.2.1 ∧ k.2.1 < (d j).2.1 ∧
            (c j).2.2 < k.2.2 ∧ k.2.2 < (d j).2.2}) →
        ∀ (lo hi : Fin r → ℝ × ℝ × ℝ),
        (∀ j, ∀ k ∈ Set.Icc (c j) (d j),
          let ω := Real.sqrt ((lam j) ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
          (k.1 / ω, k.2.1 / ω, (1 : ℝ)) ∈ Set.Icc (lo j) (hi j)) →
        ∀ (i i' : Fin r), i'.val = i.val + 1 →
        (∀ w ∈ Set.Icc (lo i) (hi i), ∀ w' ∈ Set.Icc (lo i') (hi i'), Sl (w - w')) →
        let h_rel : Fin r → (ℝ × ℝ × ℝ) → ℝ := fun j k =>
          k.2.2 - Real.sqrt ((lam j) ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
        let amp_real : Fin r → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun j t x =>
          let coeff : (ℝ × ℝ × ℝ) → ℂ := fun k =>
            if isDeriv j then Complex.I * ((h_rel j k : ℝ) : ℂ) * fh j k else fh j k
          let raw := ∫ k : ℝ × ℝ × ℝ,
            coeff k * Complex.exp (Complex.I * ((t * h_rel j k - mink k x : ℝ) : ℂ))
              ∂MeasureTheory.volume
          if isAdj j then star raw else raw
        let integrand : Equiv.Perm (Fin r) → ℝ → (Fin r → ℝ × ℝ × ℝ) → H := fun e t x =>
          (∏ j, amp_real (e j) t (x j)) •
            Φ (List.ofFn (fun j => (U (e j)).map (T (x j)))).flatten
        (∀ e t, MeasureTheory.Integrable (integrand e t) MeasureTheory.volume) ∧
        ∀ N : ℕ, ∃ C : ℝ, ∀ t,
          ‖(∫ x, integrand (Equiv.refl _) t x ∂MeasureTheory.volume) -
            (∫ x, integrand (Equiv.swap i i') t x ∂MeasureTheory.volume)‖ ≤
            C / (1 + |t|) ^ N) :=
  Proofs.sec5_step11D_commutator_decay_in_any_string_and_real_packets_proof Φ T hT hlin hbound hloc

/-- **Section 5.4 (spectral projection Lemma S, exact pair relation (5.4), and vacuum annihilation).**
Proves spectral localization for smeared list operators, the exact pair relation (5.4), and vacuum annihilation for adjoint and time-derivative creation packets. -/
theorem sec5_step12_exact_pair_and_vacuum_annihilation_for_lists
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℝ) (hm : 0 < m)
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (T : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (conjS : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hconj : ∀ f x, conjS f x = star (f x))
    (hlin : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b : ℂ)
      (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hvac_norm : ‖Φ []‖ = 1)
    (hshift : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℂ) (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      @inner ℂ H _ (Φ P) (Φ (f :: Q)) = @inner ℂ H _ (Φ (conjS f :: P)) (Φ Q))
    (hdense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ)
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (hU_iso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖)
    (hU_zero : U (0, 0, 0) = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ a b ψ, U (a + b) ψ = U a (U b ψ))
    (hU_cont : ∀ ψ, Continuous (fun a => U a ψ))
    (hU_Φ : ∀ a L, U a (Φ L) = Φ (L.map (T a)))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)] :
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
      k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let adj : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) :=
      fun L => (L.map conjS).reverse
    let h_rel : ℝ → (ℝ × ℝ × ℝ) → ℝ := fun lam k =>
      k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
    let pkt : ℝ → ((ℝ × ℝ × ℝ) → ℂ) → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun lam fh t x =>
      ∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h_rel lam k - mink k x : ℝ) : ℂ))
        ∂MeasureTheory.volume
    let pktDeriv : ℝ → ((ℝ × ℝ × ℝ) → ℂ) → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun lam fh t x =>
      ∫ k : ℝ × ℝ × ℝ,
        Complex.I * ((h_rel lam k : ℝ) : ℂ) * fh k *
          Complex.exp (Complex.I * ((t * h_rel lam k - mink k x : ℝ) : ℂ))
        ∂MeasureTheory.volume
    -- Spectral representation, Step 7' mass gap, and unique vacuum
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ ψ)) →
    (∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink k k))} = 0) →
    (∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ []) →
    -- Conclusions (Lemma S + Statement 12 Clauses 1, 2, 3)
    (∀ (G : (ℝ × ℝ × ℝ) → ℂ) (w : H),
      Continuous G →
      (∀ N : ℕ, ∃ C : ℝ, ∀ x : ℝ × ℝ × ℝ, ‖G x‖ ≤ C / (1 + ‖x‖) ^ N) →
      ‖∫ x : ℝ × ℝ × ℝ, G x • U x w ∂MeasureTheory.volume‖ ^ 2 =
        ∫ k : ℝ × ℝ × ℝ,
          ‖∫ x : ℝ × ℝ × ℝ, G x * Complex.exp (Complex.I * ((mink k x : ℝ) : ℂ))
            ∂MeasureTheory.volume‖ ^ 2 ∂(μ w)) ∧
    (∀ (lam_i lam_j α β : ℝ), 0 < lam_i → 0 < lam_j → 0 < α → α < β → β - α < m →
      ∀ (U_i U_j L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ))
        (fh_i fh_j : (ℝ × ℝ × ℝ) → ℂ),
        ContDiff ℝ (⊤ : ℕ∞) fh_i → HasCompactSupport fh_i →
        ContDiff ℝ (⊤ : ℕ∞) fh_j → HasCompactSupport fh_j →
        tsupport fh_i ⊆ {k | 0 < k.2.2 ∧ α ^ 2 < mink k k ∧ mink k k < β ^ 2} →
        tsupport fh_j ⊆ {k | 0 < k.2.2 ∧ α ^ 2 < mink k k ∧ mink k k < β ^ 2} →
        ∀ t : ℝ,
          let a_i := pkt lam_i fh_i t
          let a_j := pkt lam_j fh_j t
          let b_i : H := ∫ x : ℝ × ℝ × ℝ, a_i x • Φ (U_i.map (T x)) ∂MeasureTheory.volume
          let b_j : H := ∫ y : ℝ × ℝ × ℝ, a_j y • Φ (U_j.map (T y)) ∂MeasureTheory.volume
          (∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ,
            (star (a_i x) * a_j y) • Φ (L ++ (adj U_i).map (T x) ++ U_j.map (T y))
              ∂MeasureTheory.volume ∂MeasureTheory.volume) =
          (@inner ℂ H _ b_i b_j) • Φ L) ∧
    (∀ (lam_i : ℝ), 0 < lam_i →
      ∀ (U_i L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (fh_i : (ℝ × ℝ × ℝ) → ℂ),
        ContDiff ℝ (⊤ : ℕ∞) fh_i → HasCompactSupport fh_i →
        tsupport fh_i ⊆ {k | 0 < k.2.2} →
        ∀ t : ℝ,
          (∫ x : ℝ × ℝ × ℝ,
            star (pkt lam_i fh_i t x) • Φ (L ++ (adj U_i).map (T x))
              ∂MeasureTheory.volume) = 0) ∧
    (∀ (lam_j : ℝ), 0 < lam_j →
      ∀ (U_j L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (fh_j : (ℝ × ℝ × ℝ) → ℂ),
        ContDiff ℝ (⊤ : ℕ∞) fh_j → HasCompactSupport fh_j →
        tsupport fh_j ⊆ {k | 0 < k.2.2} →
        (∀ ψ : H, μ ψ {k | k ∈ tsupport fh_j ∧ mass k ≠ lam_j} = 0) →
        ∀ t : ℝ,
          (∫ y : ℝ × ℝ × ℝ,
            pktDeriv lam_j fh_j t y • Φ (L ++ U_j.map (T y))
              ∂MeasureTheory.volume) = 0 ∧
          (∫ y : ℝ × ℝ × ℝ, pkt lam_j fh_j t y • Φ (U_j.map (T y)) ∂MeasureTheory.volume) =
          (∫ y : ℝ × ℝ × ℝ, pkt lam_j fh_j 0 y • Φ (U_j.map (T y)) ∂MeasureTheory.volume)) :=
  Proofs.sec5_step12_exact_pair_and_vacuum_annihilation_for_lists_proof m hm Φ T hT conjS hconj hlin hbound hvac_norm hshift hdense U hU_iso hU_zero hU_add hU_cont hU_Φ μ

/-- **Section 5.2 (lattice scale ratio R_k^2 / S_k -> 0).**
Uses growing R_k ≥ 1, A positive at positive indices, its ratio bound with 0 < p_+ < 3/2,
and both lower scale comparisons to derive R_k^2 / S_k → 0. -/
theorem sec5_scale_R_sq_div_S_tendsto_zero
    (R : ℕ → ℕ) (S_norm s_scale A : ℕ → ℝ)
    (hR_top : Filter.Tendsto (fun k => (R k : ℝ)) Filter.atTop Filter.atTop)
    (hR_ge1 : ∀ k, 1 ≤ R k)
    (hA_pos : ∀ l, 1 ≤ l → 0 < A l)
    (hp : ∃ (C_A p_plus : ℝ), 0 < C_A ∧ 0 < p_plus ∧ p_plus < 3 / 2 ∧
      ∀ l L : ℕ, 1 ≤ l → l ≤ L → A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus)
    (hs : ∃ c_s : ℝ, 0 < c_s ∧ ∀ l : ℕ, 1 ≤ l →
      c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ s_scale l)
    (hS : ∃ (c_S : ℝ) (k₀ : ℕ), 0 < c_S ∧ ∀ k ≥ k₀, c_S * s_scale (R k) ≤ S_norm k) :
    Filter.Tendsto (fun k => ((R k : ℝ) ^ 2) / S_norm k) Filter.atTop (nhds 0) :=
  Proofs.sec5_scale_R_sq_div_S_tendsto_zero_proof R S_norm s_scale A hR_top hR_ge1 hA_pos hp hs hS

/-- **Section 5.4 (universal symmetric Fock-space linear isometry packaging).**
Packages multilinear maps with bosonic permanent inner products into unique linear isometries that intertwine actions compatible on all finite products. -/
theorem sec5_fock_isometry_packaging
    {K₁ F H : Type}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : ∀ r : ℕ, (Fin r → K₁) → F)
    (W : ∀ r : ℕ, (Fin r → K₁) → H)
    (he_dense : closure (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : Fin r → K₁), v = e r ψ} : Set F) = Set.univ)
    (he_inner : ∀ (r s : ℕ) (ψ : Fin r → K₁) (φ : Fin s → K₁),
      @inner ℂ F _ (e r ψ) (e s φ) =
        if h : r = s then
          ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ K₁ _ (ψ i) (φ (h ▸ σ i))
        else 0)
    (hW_inner : ∀ (r s : ℕ) (ψ : Fin r → K₁) (φ : Fin s → K₁),
      @inner ℂ H _ (W r ψ) (W s φ) =
        if h : r = s then
          ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ K₁ _ (ψ i) (φ (h ▸ σ i))
        else 0) :
    ∃! Iso : F →ₗᵢ[ℂ] H,
      (∀ (r : ℕ) (ψ : Fin r → K₁), Iso (e r ψ) = W r ψ) ∧
      (∀ (U_F : F →L[ℂ] F) (U_H : H →L[ℂ] H) (u_1 : K₁ → K₁),
        (∀ (r : ℕ) (ψ : Fin r → K₁), U_F (e r ψ) = e r (fun i => u_1 (ψ i))) →
        (∀ (r : ℕ) (ψ : Fin r → K₁), U_H (W r ψ) = W r (fun i => u_1 (ψ i))) →
        ∀ v : F, U_H (Iso v) = Iso (U_F v)) :=
  Proofs.sec5_fock_isometry_packaging_proof e W he_dense he_inner hW_inner

/-- **Section 5.4 (local cyclicity of isolated-shell letters and separated-letter tensor density).**
Proves local cyclicity of admissible isolated-shell letters on open velocity sets and density of pairwise velocity-separated letter tensors. -/
theorem sec5_step13ab_local_cyclicity_and_separated_letter_density
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m b : ℝ) (hm : 0 < m) (hmb : m ≤ b) (hb2m : b < 2 * m)
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (T : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (hlin : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b_c : ℂ)
      (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      Φ (P ++ (a • f + b_c • g) :: Q) = a • Φ (P ++ f :: Q) + b_c • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hdense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ)
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (hU_iso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖)
    (hU_zero : U (0, 0, 0) = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ a b_v ψ, U (a + b_v) ψ = U a (U b_v ψ))
    (hU_cont : ∀ ψ, Continuous (fun a => U a ψ))
    (hU_Φ : ∀ a L, U a (Φ L) = Φ (L.map (T a)))
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
    (F_b : Finset ℝ) (hFb : ∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) :
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
      k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let velOf : ℝ → (ℝ × ℝ × ℝ) → ℝ × ℝ := fun lam k =>
      let ω := Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
      (k.1 / ω, k.2.1 / ω)
    let h_rel : ℝ → (ℝ × ℝ × ℝ) → ℝ := fun lam k =>
      k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
    let pkt : ℝ → ((ℝ × ℝ × ℝ) → ℂ) → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun lam fh t x =>
      ∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h_rel lam k - mink k x : ℝ) : ℂ))
        ∂MeasureTheory.volume
    let IsAdmissibleLetter : ℝ → ℝ → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → ℝ →
        ((ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop :=
      fun α β U_l lam fh c d lo hi =>
        (∀ f ∈ U_l, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) ∧
        lam ∈ F_b ∧
        ContDiff ℝ (⊤ : ℕ∞) fh ∧
        tsupport fh ⊆
          {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
            c.2.2 < k.2.2 ∧ k.2.2 < d.2.2} ∧
        (∀ k ∈ Set.Icc c d, 0 < k.2.2 ∧ α ^ 2 < mink k k ∧ mink k k < β ^ 2) ∧
        (∀ ψ, μ ψ {k | k ∈ Set.Icc c d ∧ mass k ≠ lam} = 0) ∧
        (∀ k ∈ Set.Icc c d, ((velOf lam k).1, (velOf lam k).2, (1 : ℝ)) ∈ Set.Icc lo hi)
    -- Spectral measure E & μ + Step 8'a atomless spatial momentum + Step 7' forward cone
    (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal) →
    (∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ)) →
    (∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ∀ ψ₁ ψ₂, @inner ℂ H _ (E A ψ₁) (E B ψ₂) = 0) →
    (∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)) →
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ ψ)) →
    (∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink k k))} = 0) →
    (∀ ψ, μ ψ {k | mass k ∉ (F_b : Set ℝ)} = 0 →
      ∀ N : Set (ℝ × ℝ), MeasurableSet N →
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 →
        E {k : ℝ × ℝ × ℝ | (k.1, k.2.1) ∈ N} ψ = 0) →
    -- Mass interval parameters (α, β) with 0 < α < m, b < β, β - α < m
    ∀ (α β : ℝ), 0 < α → α < m → b < β → β - α < m →
    (∀ ψ, μ ψ {k | α < mass k ∧ mass k < β ∧ mass k ∉ (F_b : Set ℝ)} = 0) →
    -- Conclusion 1 (13a: local cyclicity)
    (∀ (lam : ℝ), lam ∈ F_b → ∀ (O : Set (ℝ × ℝ)), IsOpen O →
      let PatchSet : Set (ℝ × ℝ × ℝ) :=
        {k | 0 < k.2.2 ∧ mass k = lam ∧ velOf lam k ∈ O}
      let LetterVecs : Set H :=
        {v | ∃ (U_l : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (fh : (ℝ × ℝ × ℝ) → ℂ)
          (c d lo hi : ℝ × ℝ × ℝ),
          IsAdmissibleLetter α β U_l lam fh c d lo hi ∧
          (∀ w ∈ Set.Icc lo hi, (w.1, w.2.1) ∈ O) ∧
          v = ∫ x : ℝ × ℝ × ℝ, pkt lam fh 0 x • Φ (U_l.map (T x)) ∂MeasureTheory.volume}
      ∀ η : H, E PatchSet η = η →
        (∀ v ∈ LetterVecs, @inner ℂ H _ v η = 0) → η = 0) ∧
    -- Conclusion 2 (13b: coincident velocities do not matter)
    (∀ (r : ℕ) (ψ : Fin r → H),
      (∀ i, μ (ψ i) {k | mass k ∉ (F_b : Set ℝ)} = 0) →
      ∀ ε : ℝ, 0 < ε →
        ∃ (M : ℕ) (coef : Fin M → ℂ)
          (U_l : Fin M → Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ))
          (lam_l : Fin M → Fin r → ℝ)
          (fh_l : Fin M → Fin r → (ℝ × ℝ × ℝ) → ℂ)
          (c_l d_l lo_l hi_l : Fin M → Fin r → ℝ × ℝ × ℝ),
          (∀ γ i, IsAdmissibleLetter α β (U_l γ i) (lam_l γ i) (fh_l γ i)
            (c_l γ i) (d_l γ i) (lo_l γ i) (hi_l γ i)) ∧
          (∀ γ i j, i ≠ j →
            ∀ w ∈ Set.Icc (lo_l γ i) (hi_l γ i),
            ∀ w' ∈ Set.Icc (lo_l γ j) (hi_l γ j),
              (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) ∧
          let bvec : Fin M → Fin r → H := fun γ i =>
            ∫ x : ℝ × ℝ × ℝ, pkt (lam_l γ i) (fh_l γ i) 0 x • Φ ((U_l γ i).map (T x))
              ∂MeasureTheory.volume
          let normSq : ℝ :=
            ((∏ i : Fin r, @inner ℂ H _ (ψ i) (ψ i)) -
             (∑ γ : Fin M, coef γ * ∏ i : Fin r, @inner ℂ H _ (ψ i) (bvec γ i)) -
             (∑ γ : Fin M, star (coef γ) * ∏ i : Fin r, @inner ℂ H _ (bvec γ i) (ψ i)) +
             (∑ γ₁ : Fin M, ∑ γ₂ : Fin M,
               star (coef γ₁) * coef γ₂ * ∏ i : Fin r, @inner ℂ H _ (bvec γ₁ i) (bvec γ₂ i))).re
          normSq < ε ^ 2) :=
  Proofs.sec5_step13ab_local_cyclicity_and_separated_letter_density_proof m b hm hmb hb2m Φ T hT hlin hbound hdense U hU_iso hU_zero hU_add hU_cont hU_Φ E μ F_b hFb

/-- **Section 5.4 (two-particle continuum on [2m, infinity) from scattering maps).**
Proves that two-particle scattering states on the mass-m shell have mass support in [2m, infinity), Lebesgue-absolutely-continuous (atomless) mass distribution, and, for every open interval meeting [2m, infinity), some two-particle state with positive spectral mass there. -/
theorem sec5_step2P_two_particle_continuum_from_SC
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℝ) (hm : 0 < m)
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
    (W2 : H → H → H) :
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
      k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let K_m : Set H := {ψ | μ ψ {k | ¬ (0 < k.2.2 ∧ mass k = m)} = 0}
    -- Spectral measure + Step 8'a + Step 8'b on mass m + SC clauses 1 & 3 for W2
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) →
    (∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ)) →
    (∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ∀ ψ₁ ψ₂, @inner ℂ H _ (E A ψ₁) (E B ψ₂) = 0) →
    (∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)) →
    (∀ ψ ∈ K_m, ∀ N : Set (ℝ × ℝ), MeasurableSet N →
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 →
      E {k : ℝ × ℝ × ℝ | (k.1, k.2.1) ∈ N} ψ = 0) →
    (∀ a : ℝ, 0 < a → ∃ ξ ∈ K_m,
      μ ξ {k | a < |k.1| ∨ a < |k.2.1|} = 0 ∧
      ∀ x : ℝ × ℝ, @inner ℂ H _ ξ (U (x.1, x.2, 0) ξ) =
        ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
          ∫ p in (Set.Icc (-a) a ×ˢ Set.Icc (-a) a),
            Complex.exp (-Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ))
              ∂MeasureTheory.volume) →
    (∀ ψ₁ φ₁ ψ₂ φ₂, ψ₁ ∈ K_m → φ₁ ∈ K_m → ψ₂ ∈ K_m → φ₂ ∈ K_m →
      @inner ℂ H _ (W2 ψ₁ φ₁) (W2 ψ₂ φ₂) =
        @inner ℂ H _ ψ₁ ψ₂ * @inner ℂ H _ φ₁ φ₂ +
        @inner ℂ H _ ψ₁ φ₂ * @inner ℂ H _ φ₁ ψ₂) →
    (∀ ψ φ a, ψ ∈ K_m → φ ∈ K_m → U a (W2 ψ φ) = W2 (U a ψ) (U a φ)) →
    (∀ ψ₁ ψ₂ φ, ψ₁ ∈ K_m → ψ₂ ∈ K_m → φ ∈ K_m → W2 (ψ₁ + ψ₂) φ = W2 ψ₁ φ + W2 ψ₂ φ) →
    (∀ ψ φ₁ φ₂, ψ ∈ K_m → φ₁ ∈ K_m → φ₂ ∈ K_m → W2 ψ (φ₁ + φ₂) = W2 ψ φ₁ + W2 ψ φ₂) →
    -- Conclusion (Statement 2P)
    (∀ ψ ∈ K_m, ∀ φ ∈ K_m,
      μ (W2 ψ φ) {k | mass k < 2 * m} = 0 ∧
      MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map mass (μ (W2 ψ φ))) MeasureTheory.volume ∧
      ∀ M : ℝ, μ (W2 ψ φ) {k | mass k = M} = 0) ∧
    (∀ u v : ℝ, u < v → (Set.Ioo u v ∩ Set.Ici (2 * m)).Nonempty →
      ∃ ψ ∈ K_m, ∃ φ ∈ K_m, 0 < μ (W2 ψ φ) {k | mass k ∈ Set.Ioo u v}) :=
  Proofs.sec5_step2P_two_particle_continuum_from_SC_proof m hm U E μ W2

/-- **Section 5.4 (Haag-Ruelle Cook limits, bosonic permanent pairing, and W_in/W_out extension).**
Proves norm convergence of Haag-Ruelle scattering strings of packets, under the conditions of clause (G7.4), as t -> ±infinity, asymptotic bosonic permanent pairing, and extension to translation-covariant multilinear scattering maps W_in, W_out on K_1. -/
theorem sec5_stepS123_cook_limits_pairing_and_W_extension
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℝ) (hm : 0 < m)
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (T : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (conjS : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hconj : ∀ f x, conjS f x = star (f x))
    (hlin : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b_c : ℂ)
      (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      Φ (P ++ (a • f + b_c • g) :: Q) = a • Φ (P ++ f :: Q) + b_c • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hvac_norm : ‖Φ []‖ = 1)
    (hvac_norm : ‖Φ []‖ = 1)
    (hshift : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℂ) (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      @inner ℂ H _ (Φ P) (Φ (f :: Q)) = @inner ℂ H _ (Φ (conjS f :: P)) (Φ Q))
    (hdense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ)
    (hloc : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
      Φ (P ++ f :: g :: Q) = Φ (P ++ g :: f :: Q))
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (hU_iso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖)
    (hU_zero : U (0, 0, 0) = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ a b_v ψ, U (a + b_v) ψ = U a (U b_v ψ))
    (hU_cont : ∀ ψ, Continuous (fun a => U a ψ))
    (hU_Φ : ∀ a L, U a (Φ L) = Φ (L.map (T a)))
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)] :
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
      k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let velOf : ℝ → (ℝ × ℝ × ℝ) → ℝ × ℝ := fun lam k =>
      let ω := Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
      (k.1 / ω, k.2.1 / ω)
    let h_rel : ℝ → (ℝ × ℝ × ℝ) → ℝ := fun lam k =>
      k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
    let pkt : ℝ → ((ℝ × ℝ × ℝ) → ℂ) → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun lam fh t x =>
      ∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h_rel lam k - mink k x : ℝ) : ℂ))
        ∂MeasureTheory.volume
    let K₁ : Set H := {ψ | μ ψ {k | ¬ (0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m)} = 0}
    let IsLetter : ℝ → ℝ → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → ℝ →
        ((ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop :=
      fun α β U_l lam fh c d lo hi =>
        (∀ f ∈ U_l, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) ∧
        m ≤ lam ∧ lam < 2 * m ∧
        ContDiff ℝ (⊤ : ℕ∞) fh ∧
        tsupport fh ⊆
          {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
            c.2.2 < k.2.2 ∧ k.2.2 < d.2.2} ∧
        (∀ k ∈ Set.Icc c d, 0 < k.2.2 ∧ α ^ 2 < mink k k ∧ mink k k < β ^ 2) ∧
        (∀ ψ, μ ψ {k | k ∈ Set.Icc c d ∧ mass k ≠ lam} = 0) ∧
        (∀ k ∈ Set.Icc c d, ((velOf lam k).1, (velOf lam k).2, (1 : ℝ)) ∈ Set.Icc lo hi)
    let stringOf : ∀ (r : ℕ), (Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) →
        (Fin r → ℝ) → (Fin r → (ℝ × ℝ × ℝ) → ℂ) → ℝ → H :=
      fun r U_l lam_l fh_l t =>
        ∫ x : Fin r → ℝ × ℝ × ℝ,
          (∏ j : Fin r, pkt (lam_l j) (fh_l j) t (x j)) •
            Φ (List.ofFn (fun j : Fin r => (U_l j).map (T (x j)))).flatten
          ∂MeasureTheory.volume
    -- Spectral measure, Step 7', Step 8'a, and Proposition 5.3 finite isolated masses below 2m
    (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal) →
    (∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ)) →
    (∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ∀ ψ₁ ψ₂, @inner ℂ H _ (E A ψ₁) (E B ψ₂) = 0) →
    (∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)) →
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ ψ)) →
    (∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink k k))} = 0) →
    (∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ []) →
    (∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ []) →
    (∀ ψ ∈ K₁, ∀ N : Set (ℝ × ℝ), MeasurableSet N →
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 →
      E {k : ℝ × ℝ × ℝ | (k.1, k.2.1) ∈ N} ψ = 0) →
    (∀ b : ℝ, m ≤ b → b < 2 * m →
      ∃ F_b : Finset ℝ, (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
        ∀ ψ : H, @inner ℂ H _ (Φ []) ψ = 0 →
          μ ψ {k | m ≤ mass k ∧ mass k ≤ b ∧ mass k ∉ (F_b : Set ℝ)} = 0) →
    -- Conclusion (S1 + S2 + S3: W_in and W_out with inner products, vacuum/1-particle, translations, and Cook limits)
    ∃ (W_in W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H),
      (∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H),
        (∀ i, ψ i ∈ K₁) → (∀ j, φ j ∈ K₁) →
        @inner ℂ H _ (W_out r ψ) (W_out s φ) =
          (if h : r = s then ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ σ i)) else 0) ∧
        @inner ℂ H _ (W_in r ψ) (W_in s φ) =
          (if h : r = s then ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ σ i)) else 0)) ∧
      (∀ ψ : Fin 0 → H, W_out 0 ψ = Φ [] ∧ W_in 0 ψ = Φ []) ∧
      (∀ ψ : H, ψ ∈ K₁ → W_out 1 (fun _ => ψ) = ψ ∧ W_in 1 (fun _ => ψ) = ψ) ∧
      (∀ (a : ℝ × ℝ × ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ K₁) →
        U a (W_out r ψ) = W_out r (fun i => U a (ψ i)) ∧
        U a (W_in r ψ) = W_in r (fun i => U a (ψ i))) ∧
      (∀ (r : ℕ) (α β : ℝ), 0 < α → α < m → α < β → β - α < m →
        ∀ (U_l : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ))
          (lam_l : Fin r → ℝ) (fh_l : Fin r → (ℝ × ℝ × ℝ) → ℂ)
          (c_l d_l lo_l hi_l : Fin r → ℝ × ℝ × ℝ),
          (∀ j, IsLetter α β (U_l j) (lam_l j) (fh_l j) (c_l j) (d_l j) (lo_l j) (hi_l j)) →
          (∀ i j, i ≠ j →
            ∀ w ∈ Set.Icc (lo_l i) (hi_l i), ∀ w' ∈ Set.Icc (lo_l j) (hi_l j),
              (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) →
          let bvec : Fin r → H := fun j =>
            ∫ x : ℝ × ℝ × ℝ, pkt (lam_l j) (fh_l j) 0 x • Φ ((U_l j).map (T x))
              ∂MeasureTheory.volume
          Filter.Tendsto (stringOf r U_l lam_l fh_l) Filter.atTop (nhds (W_out r bvec)) ∧
          Filter.Tendsto (stringOf r U_l lam_l fh_l) Filter.atBot (nhds (W_in r bvec))) :=
  Proofs.sec5_stepS123_cook_limits_pairing_and_W_extension_proof m hm Φ T hT conjS hconj hlin hbound hvac_norm hvac_norm hshift hdense hloc U hU_iso hU_zero hU_add hU_cont hU_Φ E μ

/-- **Section 5.4 (full Lorentz boost covariance of W_in and W_out via small boosts).**
Proves full boost covariance of W_in and W_out under B_1 and B_2 for all rapidities eta by linear phase interpolation for small boosts and connectedness of the rapidity line. -/
theorem sec5_step14_boost_covariance_of_W_in_out
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℝ) (hm : 0 < m)
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (T : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (conjS : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hconj : ∀ f x, conjS f x = star (f x))
    (hlin : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b_c : ℂ)
      (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      Φ (P ++ (a • f + b_c • g) :: Q) = a • Φ (P ++ f :: Q) + b_c • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hvac_norm : ‖Φ []‖ = 1)
    (hshift : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℂ) (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      @inner ℂ H _ (Φ P) (Φ (f :: Q)) = @inner ℂ H _ (Φ (conjS f :: P)) (Φ Q))
    (hdense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ)
    (hloc : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
      Φ (P ++ f :: g :: Q) = Φ (P ++ g :: f :: Q))
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (hU_iso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖)
    (hU_zero : U (0, 0, 0) = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ a b_v ψ, U (a + b_v) ψ = U a (U b_v ψ))
    (hU_cont : ∀ ψ, Continuous (fun a => U a ψ))
    (hU_Φ : ∀ a L, U a (Φ L) = Φ (L.map (T a)))
    (B₁ B₂ : ℝ → (H →L[ℂ] H))
    (L₁ L₂ : ℝ → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
    (W_in W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H) :
    let Λ₁ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)
    let Λ₂ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
      k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let velOf : ℝ → (ℝ × ℝ × ℝ) → ℝ × ℝ := fun lam k =>
      let ω := Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
      (k.1 / ω, k.2.1 / ω)
    let h_rel : ℝ → (ℝ × ℝ × ℝ) → ℝ := fun lam k =>
      k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
    let pkt : ℝ → ((ℝ × ℝ × ℝ) → ℂ) → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun lam fh t x =>
      ∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h_rel lam k - mink k x : ℝ) : ℂ))
        ∂MeasureTheory.volume
    let K₁ : Set H := {ψ | μ ψ {k | ¬ (0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m)} = 0}
    let IsLetter : ℝ → ℝ → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → ℝ →
        ((ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop :=
      fun α β U_l lam fh c d lo hi =>
        (∀ f ∈ U_l, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) ∧
        m ≤ lam ∧ lam < 2 * m ∧
        ContDiff ℝ (⊤ : ℕ∞) fh ∧
        tsupport fh ⊆
          {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
            c.2.2 < k.2.2 ∧ k.2.2 < d.2.2} ∧
        (∀ k ∈ Set.Icc c d, 0 < k.2.2 ∧ α ^ 2 < mink k k ∧ mink k k < β ^ 2) ∧
        (∀ ψ, μ ψ {k | k ∈ Set.Icc c d ∧ mass k ≠ lam} = 0) ∧
        (∀ k ∈ Set.Icc c d, ((velOf lam k).1, (velOf lam k).2, (1 : ℝ)) ∈ Set.Icc lo hi)
    let stringOf : ∀ (r : ℕ), (Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) →
        (Fin r → ℝ) → (Fin r → (ℝ × ℝ × ℝ) → ℂ) → ℝ → H :=
      fun r U_l lam_l fh_l t =>
        ∫ x : Fin r → ℝ × ℝ × ℝ,
          (∏ j : Fin r, pkt (lam_l j) (fh_l j) t (x j)) •
            Φ (List.ofFn (fun j : Fin r => (U_l j).map (T (x j)))).flatten
          ∂MeasureTheory.volume
    -- Boost group properties & covariance with Φ (W7)
    (∀ η f x, L₁ η f x = f (Λ₁ (-η) x)) →
    (∀ η f x, L₂ η f x = f (Λ₂ (-η) x)) →
    (∀ η ψ, ‖B₁ η ψ‖ = ‖ψ‖) →
    (∀ η ψ, ‖B₂ η ψ‖ = ‖ψ‖) →
    (∀ ψ, Continuous (fun η => B₁ η ψ)) →
    (∀ ψ, Continuous (fun η => B₂ η ψ)) →
    (B₁ 0 = ContinuousLinearMap.id ℂ H) →
    (B₂ 0 = ContinuousLinearMap.id ℂ H) →
    (∀ η₁ η₂ ψ, B₁ (η₁ + η₂) ψ = B₁ η₁ (B₁ η₂ ψ)) →
    (∀ η₁ η₂ ψ, B₂ (η₁ + η₂) ψ = B₂ η₁ (B₂ η₂ ψ)) →
    (∀ η L, B₁ η (Φ L) = Φ (L.map (L₁ η))) →
    (∀ η L, B₂ η (Φ L) = Φ (L.map (L₂ η))) →
    (∀ η ψ, μ (B₁ η ψ) = MeasureTheory.Measure.map (Λ₁ η) (μ ψ)) →
    (∀ η ψ, μ (B₂ η ψ) = MeasureTheory.Measure.map (Λ₂ η) (μ ψ)) →
    -- Spectral measure, Proposition 5.3, Step 8'a, and Statement S3 conclusions for W_in, W_out
    (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal) →
    (∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ)) →
    (∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ∀ ψ₁ ψ₂, @inner ℂ H _ (E A ψ₁) (E B ψ₂) = 0) →
    (∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)) →
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ ψ)) →
    (∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink k k))} = 0) →
    (∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ []) →
    (∀ ψ ∈ K₁, ∀ N : Set (ℝ × ℝ), MeasurableSet N →
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 →
      E {k : ℝ × ℝ × ℝ | (k.1, k.2.1) ∈ N} ψ = 0) →
    (∀ b : ℝ, m ≤ b → b < 2 * m →
      ∃ F_b : Finset ℝ, (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
        ∀ ψ : H, @inner ℂ H _ (Φ []) ψ = 0 →
          μ ψ {k | m ≤ mass k ∧ mass k ≤ b ∧ mass k ∉ (F_b : Set ℝ)} = 0) →
    (∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H),
      (∀ i, ψ i ∈ K₁) → (∀ j, φ j ∈ K₁) →
      @inner ℂ H _ (W_out r ψ) (W_out s φ) =
        (if h : r = s then ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ σ i)) else 0) ∧
      @inner ℂ H _ (W_in r ψ) (W_in s φ) =
        (if h : r = s then ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ σ i)) else 0)) →
    (∀ (r : ℕ) (α β : ℝ), 0 < α → α < m → α < β → β - α < m →
      ∀ (U_l : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ))
        (lam_l : Fin r → ℝ) (fh_l : Fin r → (ℝ × ℝ × ℝ) → ℂ)
        (c_l d_l lo_l hi_l : Fin r → ℝ × ℝ × ℝ),
        (∀ j, IsLetter α β (U_l j) (lam_l j) (fh_l j) (c_l j) (d_l j) (lo_l j) (hi_l j)) →
        (∀ i j, i ≠ j →
          ∀ w ∈ Set.Icc (lo_l i) (hi_l i), ∀ w' ∈ Set.Icc (lo_l j) (hi_l j),
            (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) →
        let bvec : Fin r → H := fun j =>
          ∫ x : ℝ × ℝ × ℝ, pkt (lam_l j) (fh_l j) 0 x • Φ ((U_l j).map (T x))
            ∂MeasureTheory.volume
        Filter.Tendsto (stringOf r U_l lam_l fh_l) Filter.atTop (nhds (W_out r bvec)) ∧
        Filter.Tendsto (stringOf r U_l lam_l fh_l) Filter.atBot (nhds (W_in r bvec))) →
    -- Conclusion (Statement 14: full boost covariance of W_in and W_out)
    ∀ (η : ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ K₁) →
      B₁ η (W_out r ψ) = W_out r (fun i => B₁ η (ψ i)) ∧
      B₁ η (W_in r ψ) = W_in r (fun i => B₁ η (ψ i)) ∧
      B₂ η (W_out r ψ) = W_out r (fun i => B₂ η (ψ i)) ∧
      B₂ η (W_in r ψ) = W_in r (fun i => B₂ η (ψ i)) :=
  Proofs.sec5_step14_boost_covariance_of_W_in_out_proof m hm Φ T hT conjS hconj hlin hbound hvac_norm hshift hdense hloc U hU_iso hU_zero hU_add hU_cont hU_Φ B₁ B₂ L₁ L₂ E μ W_in W_out

/-- **Section 5 (spectral covariance, projection algebra, functional calculus, unique vacuum, and cone support).**
Derives boost covariance of spectral measures, spectral projection identities, L^2 functional calculus, unique vacuum from spectral support at 0, and, given mass >= m off the vacuum, full mass-gap spectral support from the Wightman and spectral clauses. -/
theorem sec5_glue_g1_to_g5_from_reconstruction_W1_to_W8
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℝ) (hm : 0 < m)
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (B₁ B₂ : ℝ → (H →L[ℂ] H))
    (R_t : ℝ → (H →L[ℂ] H))
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)] :
    let Λ₁ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)
    let Λ₂ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k a =>
      k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
    -- W3 + W7 + W8 clauses of (R)
    ‖Φ []‖ = 1 →
    U (0, 0, 0) = ContinuousLinearMap.id ℂ H →
    (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) →
    (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) →
    (∀ ψ, Continuous (fun a => U a ψ)) →
    (∀ a, U a (Φ []) = Φ []) →
    (B₁ 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B₁ (η + η') ψ = B₁ η (B₁ η' ψ)) ∧
     (∀ η ψ, ‖B₁ η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B₁ η ψ)) ∧
     (∀ η a ψ, B₁ η (U a ψ) = U (Λ₁ η a) (B₁ η ψ)) ∧ (∀ η, B₁ η (Φ []) = Φ [])) →
    (B₂ 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B₂ (η + η') ψ = B₂ η (B₂ η' ψ)) ∧
     (∀ η ψ, ‖B₂ η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B₂ η ψ)) ∧
     (∀ η a ψ, B₂ η (U a ψ) = U (Λ₂ η a) (B₂ η ψ)) ∧ (∀ η, B₂ η (Φ []) = Φ [])) →
    (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)) →
    (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)) →
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ ψ)) →
    (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
      ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ ψ) : ℝ) : ℂ)) →
    (∀ ψ, μ ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) →
    (∀ ψ, @inner ℂ H _ (Φ []) ψ = 0 → μ ψ {k | k.2.2 < m} = 0) →
    -- Conclusions: g1, g2, g3, g4, and g5 (g5 takes Step 7' off-vacuum mass gap)
    -- (g1) Boost covariance of spectral measures
    ((∀ η ψ, μ (B₁ η ψ) = MeasureTheory.Measure.map (Λ₁ η) (μ ψ)) ∧
     (∀ η ψ, μ (B₂ η ψ) = MeasureTheory.Measure.map (Λ₂ η) (μ ψ))) ∧
    -- (g2) Spectral projection identities
    ((∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal) ∧
     (∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
       ∀ ψ₁ ψ₂, @inner ℂ H _ (E A ψ₁) (E B ψ₂) = 0) ∧
     (∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)) ∧
     (∀ A, MeasurableSet A → ∀ t, 0 ≤ t → ∀ ψ, R_t t (E A ψ) = E A (R_t t ψ)) ∧
     (∀ A, MeasurableSet A → ∀ ψ, @inner ℂ H _ (Φ []) ψ = 0 → @inner ℂ H _ (Φ []) (E A ψ) = 0)) ∧
    -- (g3) Functional calculus L²(μ ψ) →L[ℂ] H
    (∀ ψ, ∃ Φ_fc : MeasureTheory.Lp ℂ 2 (μ ψ) →L[ℂ] H,
      (∀ f g, @inner ℂ H _ (Φ_fc f) (Φ_fc g) = @inner ℂ _ _ f g) ∧
      (∀ f (A : Set (ℝ × ℝ × ℝ)), MeasurableSet A →
        μ (Φ_fc f) A = ∫⁻ k in A, ENNReal.ofReal (‖(f : (ℝ × ℝ × ℝ) → ℂ) k‖ ^ 2) ∂(μ ψ)) ∧
      (∀ f, @inner ℂ H _ (Φ []) ψ = 0 → @inner ℂ H _ (Φ []) (Φ_fc f) = 0)) ∧
    -- (g4) Unique vacuum `hvac`
    (∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ []) ∧
    -- (g5) Full spectral support `hspec` from Step 7'
    ((∀ ψ, @inner ℂ H _ (Φ []) ψ = 0 → μ ψ {k | k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) < m ^ 2} = 0) →
      ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink k k))} = 0) :=
  Proofs.sec5_glue_g1_to_g5_from_reconstruction_W1_to_W8_proof m hm Φ U B₁ B₂ R_t E μ

/-- **Section 5 (compact-test field agreement, centered one-particle vectors p_lin, and energy measures tau_f).**
Connects compact-test agreement X_bar = omega a.e. to time-ordered inner products, constructs the centered linear vectors p_lin, and builds the energy spectral measures tau_f on [m, infinity). -/
theorem sec5_glue_g6_g11_g14_plin_and_tau
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : H) (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)) (R_t : ℝ → (H →L[ℂ] H))
    (p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H)
    (μ_spec : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ_spec ψ)]
    (m : ℝ) :
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let IsOrderedList : List ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun L =>
      (∀ f ∈ L, IsPosTest f) ∧
      ∀ (i j : Fin L.length), i < j →
        ∀ x ∈ tsupport (L.get i), ∀ y ∈ tsupport (L.get j), x.2.2 < y.2.2
    let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
    -- Premises: compact test agreement + translation invariance + W9 (for X_bar) + W8
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
    (∀ a : ℝ × ℝ × ℝ,
      @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
        MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) →
    p_ord [] = Ω →
    ‖Ω‖ = 1 →
    (∀ (L₁ L₂ : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L₁ → IsOrderedList L₂ →
      ∀ (s₁ s₂ : List (SchwartzMap (ℝ × ℝ × ℝ) ℝ))
        (hs₁ : s₁.length = L₁.length) (hs₂ : s₂.length = L₂.length),
        (∀ (i : Fin L₁.length) (x : ℝ × ℝ × ℝ),
          (s₁.get ⟨i.1, hs₁.symm ▸ i.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₁.get i (refl3 x)) →
        (∀ (j : Fin L₂.length) (x : ℝ × ℝ × ℝ),
          (s₂.get ⟨j.1, hs₂.symm ▸ j.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₂.get j x) →
        @inner ℂ H _ (p_ord L₁) (p_ord L₂) =
          ((∫ ω, (s₁.map (fun f => X_bar f ω)).prod * (s₂.map (fun g => X_bar g ω)).prod ∂P : ℝ) : ℂ)) →
    (∀ (a : ℝ × ℝ) (L' : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L' →
      U (a.1, a.2, 0) (p_ord L') = p_ord (L'.map (fun f x => f (trans3 (a.1, a.2, 0) x)))) →
    (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
      ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ_spec ψ) : ℝ) : ℂ)) →
    (∀ ψ, @inner ℂ H _ Ω ψ = 0 → μ_spec ψ {k | k.2.2 < m} = 0) →
    -- Conclusion 1 (g14): W9 inner product for ω
    (∀ L₁ L₂, IsOrderedList L₁ → IsOrderedList L₂ →
      @inner ℂ H _ (p_ord L₁) (p_ord L₂) =
        ((∫ ω, (L₁.map (fun f => ω (fun x => f (refl3 x)))).prod *
               (L₂.map (fun g => ω g)).prod ∂P : ℝ) : ℂ)) ∧
    -- Conclusion 2 (g6 + g11): given any embedding j from Step 6'
    (∀ (j : H →L[ℝ] H_OS),
      (∀ u v : H, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H _ u v).re) →
      (∀ t : ℝ, 0 ≤ t → ∀ u : H, j (R_t t u) = S_semi t (j u)) →
      (∀ f, IsPosTest f →
        j (p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • Ω) = ι (linCentered f)) →
      let p_lin : ((ℝ × ℝ × ℝ) → ℝ) → H := fun f =>
        p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • Ω
      (∀ f, IsPosTest f → @inner ℂ H _ Ω (p_lin f) = 0 ∧ j (p_lin f) = ι (linCentered f)) ∧
      (∀ f, IsPosTest f → ∀ x : ℝ × ℝ,
        U (x.1, x.2, 0) (p_lin f) = p_lin (fun y => f (trans3 (x.1, x.2, 0) y))) ∧
      (∀ f, IsPosTest f → ∃ τ_f : MeasureTheory.Measure ℝ,
        MeasureTheory.IsFiniteMeasure τ_f ∧
        τ_f (Set.Iio m) = 0 ∧
        ∀ t : ℝ, 0 ≤ t →
          @inner ℝ H_OS _ (ι (linCentered f)) (S_semi t (ι (linCentered f))) =
            ∫ E : ℝ, Real.exp (-t * E) ∂τ_f)) :=
  Proofs.sec5_glue_g6_g11_g14_plin_and_tau_proof P X_bar H_OS ι S_semi Ω U R_t p_ord μ_spec m

/-- **Section 5 (spectral edge near m, cap transfer, shell isolation, K_1 invariance, energy box, and Fock model).**
Proves spectral mass arbitrarily close to m from sSup R_linear = m, transfers the flat-vector cap from H_OS to H, proves shell isolation and a spectral-gap interval (m, m + 2eps) given the finite mass sets F_b, proves K_1 invariance and energy-box bounds, and constructs a symmetric Fock-space model over K_1 from given maps W_out with the bosonic inner products. -/
theorem sec5_glue_g7_to_g13_and_G4_G8_helpers
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (J : H_OS →L[ℝ] H_OS)
    (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : H) (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (B₁ B₂ : ℝ → (H →L[ℂ] H))
    (R_t : ℝ → (H →L[ℂ] H))
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ_spec : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ_spec ψ)]
    (j : H →L[ℝ] H_OS)
    (p_lin : ((ℝ × ℝ × ℝ) → ℝ) → H)
    (m : ℝ) (hm : 0 < m) :
    let Λ₁ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)
    let Λ₂ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k a =>
      k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
    let R_linear : Set ℝ :=
      {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
        ‖S_semi t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
    let innerC : H_OS → H_OS → ℂ := fun u v =>
      ((@inner ℝ H_OS _ u v : ℝ) : ℂ) + Complex.I * ((@inner ℝ H_OS _ (J u) v : ℝ) : ℂ)
    let K₁ : Set H := {ψ | μ_spec ψ {k | ¬ (0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m)} = 0}
    let K₁_sub : Submodule ℂ H :=
      LinearMap.range (E {k : ℝ × ℝ × ℝ | 0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m}).toLinearMap
    -- Premises from F + Step 1 + Step 6' + W7-W8 + g1-g2 + Step 7'
    BddAbove R_linear →
    sSup R_linear = m →
    (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)) →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)) →
    (∀ u v : H, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H _ u v).re) →
    (∀ u : H, j (Complex.I • u) = J (j u)) →
    (∀ t : ℝ, 0 ≤ t → ∀ u : H, j (R_t t u) = S_semi t (j u)) →
    (∀ (a : ℝ × ℝ) (u : H), j (U (a.1, a.2, 0) u) = V a (j u)) →
    (∀ f, IsPosTest f → @inner ℂ H _ Ω (p_lin f) = 0 ∧ j (p_lin f) = ι (linCentered f)) →
    (∀ A, MeasurableSet A → ∀ ψ, ((μ_spec ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ_spec ψ A).toReal) →
    (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)) →
    (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)) →
    (∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, @inner ℂ H _ Ω ψ = 0 → @inner ℂ H _ Ω (E A ψ) = 0) →
    (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
      ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ_spec ψ) : ℝ) : ℂ)) →
    (∀ ψ, μ_spec ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) →
    (∀ ψ, @inner ℂ H _ Ω ψ = 0 →
      μ_spec ψ {k | k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) < m ^ 2} = 0) →
    (∀ η ψ, μ_spec (B₁ η ψ) = MeasureTheory.Measure.map (Λ₁ η) (μ_spec ψ)) →
    (∀ η ψ, μ_spec (B₂ η ψ) = MeasureTheory.Measure.map (Λ₂ η) (μ_spec ψ)) →
    U (0, 0, 0) = ContinuousLinearMap.id ℂ H →
    (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) →
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ_spec ψ)) →
    (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) →
    -- Conclusions:
    -- (g7) Masses arbitrarily close to m
    (∀ ε : ℝ, 0 < ε → ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧
      μ_spec ψ {k | mass k ∉ Set.Icc m (m + ε)} = 0) ∧
    -- (g8) Transfer Step 9' cap from H_OS to H
    (∀ (y₀ a : ℝ) (N_cap : ℕ),
      (∀ (n : ℕ) (ξ' : Fin n → H_OS),
        (∀ (i k : Fin n) (x y : ℤ × ℤ),
          innerC (V ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a)) (ξ' i))
                 (V ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a)) (ξ' k)) =
            if i = k ∧ x = y then 1 else 0) →
        (∀ (t : ℝ), 0 ≤ t → ∀ i, Real.exp (-t * y₀) ≤ @inner ℝ H_OS _ (ξ' i) (S_semi t (ξ' i))) →
        n ≤ N_cap) →
      ∀ (n : ℕ) (ξ : Fin n → H),
        (∀ (i k : Fin n) (x y : ℤ × ℤ),
          @inner ℂ H _
            (U ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a), 0) (ξ i))
            (U ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a), 0) (ξ k)) =
          if i = k ∧ x = y then 1 else 0) →
        (∀ (t : ℝ), 0 ≤ t → ∀ i, Real.exp (-t * y₀) ≤ (@inner ℂ H _ (ξ i) (R_t t (ξ i))).re) →
        n ≤ N_cap) ∧
    -- (g9) Isolation G5.4 and free interval (m, m + 2ε) for Step 10b
    ((∀ b : ℝ, m ≤ b → b < 2 * m →
        ∃ F_b : Finset ℝ, m ∈ F_b ∧ (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
          ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
            μ_spec ψ {k | m ≤ mass k ∧ mass k ≤ b ∧ mass k ∉ (F_b : Set ℝ)} = 0) →
      (∀ (b : ℝ) (F_b : Finset ℝ), m ≤ b → b < 2 * m →
        (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) →
        (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
          μ_spec ψ {k | m ≤ mass k ∧ mass k ≤ b ∧ mass k ∉ (F_b : Set ℝ)} = 0) →
        ∀ lam ∈ F_b, ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
          μ_spec ψ {k | 0 < |mass k - lam| ∧ |mass k - lam| < δ} = 0) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
        μ_spec ψ {k | m < mass k ∧ mass k < m + 2 * ε} = 0)) ∧
    -- (g13 + G8.0) K₁ invariance under U, B₁, B₂ and K₁_sub membership equivalence
    ((∀ ψ ∈ K₁, (∀ a : ℝ × ℝ × ℝ, U a ψ ∈ K₁) ∧ (∀ η : ℝ, B₁ η ψ ∈ K₁) ∧ (∀ η : ℝ, B₂ η ψ ∈ K₁)) ∧
     (∀ ψ : H, ψ ∈ K₁_sub ↔ ψ ∈ K₁)) ∧
    -- (G4 energy box + G10 helper): flat vector on [-a, a]^2 with mass in [m, b] has
    -- norm 1, energy <= y₀ (whenever b^2 + 2 a^2 <= y₀^2), exp(-t y₀) <= <ξ, R_t ξ>, and orthonormal (π/a)Z^2 translates
    (∀ (b y₀ a : ℝ), m ≤ b → 0 < y₀ → 0 < a → b ^ 2 + 2 * a ^ 2 ≤ y₀ ^ 2 →
      ∀ (n : ℕ) (ξ : Fin n → H),
        (∀ i, @inner ℂ H _ Ω (ξ i) = 0 ∧
          μ_spec (ξ i) {k | mass k ∉ Set.Icc m b} = 0 ∧
          μ_spec (ξ i) {k | a < |k.1| ∨ a < |k.2.1|} = 0) →
        (∀ (i k : Fin n) (x : ℝ × ℝ),
          @inner ℂ H _ (ξ i) (U (x.1, x.2, 0) (ξ k)) =
            if i = k then
              ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
                ∫ p in (Set.Icc (-a) a ×ˢ Set.Icc (-a) a),
                  Complex.exp (-Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ))
                    ∂MeasureTheory.volume
            else 0) →
        (∀ i, ‖ξ i‖ = 1 ∧ μ_spec (ξ i) {k | y₀ < k.2.2} = 0 ∧
          ∀ t : ℝ, 0 ≤ t → Real.exp (-t * y₀) ≤ (@inner ℂ H _ (ξ i) (R_t t (ξ i))).re) ∧
        (∀ (i k : Fin n) (x y : ℤ × ℤ),
          @inner ℂ H _
            (U ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a), 0) (ξ i))
            (U ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a), 0) (ξ k)) =
          if i = k ∧ x = y then 1 else 0)) ∧
    -- (G8.1) Existence of a symmetric Fock space model (F, e) over K₁_sub from W_out
    (∀ (W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H),
      (∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H),
        (∀ i, ψ i ∈ K₁) → (∀ i_s, φ i_s ∈ K₁) →
        @inner ℂ H _ (W_out r ψ) (W_out s φ) =
          if h : r = s then ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ perm i)) else 0) →
      ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
        (e : ∀ r : ℕ, (Fin r → ↥K₁_sub) → F),
        closure (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : Fin r → ↥K₁_sub), v = e r ψ} : Set F) = Set.univ ∧
        ∀ (r s : ℕ) (ψ : Fin r → ↥K₁_sub) (φ : Fin s → ↥K₁_sub),
          @inner ℂ F _ (e r ψ) (e s φ) =
            if h : r = s then
              ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ (↥K₁_sub) _ (ψ i) (φ (h ▸ perm i))
            else 0) :=
  Proofs.sec5_glue_g7_to_g13_and_G4_G8_helpers_proof P H_OS ι S_semi J V Ω U B₁ B₂ R_t E μ_spec j p_lin m hm

/-- **Section 5.1 (Frohlich 1974 Axioms B, C1, and C2 from the scaling limit).**
Proves closed-half-space reflection positivity (Axiom B), time-slice L^1 two-point bound (Axiom C1, using 2*Delta < 2), and exponential slab bound (Axiom C2, using 2*Delta > 1) directly from the scaling limit. -/
theorem sec5_D0_froehlich_axioms_from_F
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ) :
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let L : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
      fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
    let p_r : ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℝ := fun r g =>
      ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1),
        SchwartzMap.seminorm ℝ a b g
    let q_r : ℕ → SchwartzMap (ℝ × ℝ) ℝ → ℝ := fun r h =>
      ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1),
        SchwartzMap.seminorm ℝ a b h
    -- Premises from Theorem F Part I + H1 + H3 ({t > 0})
    (∀ f, AEMeasurable (X_bar f) P) →
    (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b • g) =ᵐ[P] fun ω => a * X_bar f ω + b * X_bar g ω) →
    (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
          C_proxy * I_cont (fun x => |f x|) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    (∃ (r : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      MeasureTheory.Integrable (fun ω => ∏ i : Fin n, X_bar (f i) ω) P ∧
      |∫ ω, ∏ i : Fin n, X_bar (f i) ω ∂P| ≤
        C ^ n * Real.sqrt (Nat.factorial n : ℝ) * ∏ i : Fin n, p_r r (f i)) →
    (∀ (n : ℕ) (f f_refl : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (c : Fin n → ℂ),
      (∀ i, tsupport (f i : (ℝ × ℝ × ℝ) → ℝ) ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}) →
      (∀ i x, f_refl i x = f i (refl3 x)) →
      0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * L (f j - f_refl i)).re) →
    -- Conclusion: Fröhlich Axioms B, C1, and C2
    -- (B) Reflection positivity on {t ≥ 0}
    (∀ (n : ℕ) (f f_refl : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (c : Fin n → ℂ),
      (∀ i, tsupport (f i : (ℝ × ℝ × ℝ) → ℝ) ⊆ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2}) →
      (∀ i x, f_refl i x = f i (refl3 x)) →
      0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * L (f j - f_refl i)).re) ∧
    -- (C1) Time-slice L¹ bound on the two-point function
    (∀ h₁ h₂ : SchwartzMap (ℝ × ℝ) ℝ, ∃ C : ℝ,
      ∀ α β : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α →
        ContDiff ℝ (⊤ : ℕ∞) β → HasCompactSupport β →
        ∀ F₁ F₂ : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
          (∀ x : ℝ × ℝ × ℝ, F₁ x = h₁ (x.1, x.2.1) * α x.2.2) →
          (∀ x : ℝ × ℝ × ℝ, F₂ x = h₂ (x.1, x.2.1) * β x.2.2) →
          |∫ ω, X_bar F₁ ω * X_bar F₂ ω ∂P| ≤
            C * (∫ t : ℝ, |α t| ∂MeasureTheory.volume) * (∫ t : ℝ, |β t| ∂MeasureTheory.volume)) ∧
    -- (C2) Exponential slab bound E exp(±X_bar(h ⊗ g_T)) ≤ K exp(c T)
    (∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1) ∧
      (∀ t : ℝ, g (-t) = g t) ∧
      (∀ t : ℝ, 1 ≤ |t| → g t = 0) ∧
      (∀ t : ℝ, |t| ≤ 1 / 2 → g t = 1) ∧
      ∃ (r : ℕ) (A c : ℝ), 0 < A ∧
        ∀ h : SchwartzMap (ℝ × ℝ) ℝ, A * q_r r h ≤ 1 →
          ∃ K : ℝ, ∀ T : ℝ, 0 ≤ T →
            ∀ F : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
              (∀ x : ℝ × ℝ × ℝ,
                F x = h (x.1, x.2.1) * (if |x.2.2| ≤ T then 1 else g (|x.2.2| - T))) →
              MeasureTheory.Integrable (fun ω => Real.exp (X_bar F ω)) P ∧
              MeasureTheory.Integrable (fun ω => Real.exp (-X_bar F ω)) P ∧
              (∫ ω, Real.exp (X_bar F ω) ∂P) ≤ K * Real.exp (c * T) ∧
              (∫ ω, Real.exp (-X_bar F ω) ∂P) ≤ K * Real.exp (c * T)) :=
  Proofs.sec5_D0_froehlich_axioms_from_F_proof Δ hΔ P X_bar

/-- **Section 5.1 (vector temperedness W2 from vacuum-expectation temperedness and hermiticity).**
Derives vector temperedness ||Phi L|| <= C * prod p_J(f) from vacuum-expectation temperedness and hermiticity W4. -/
theorem sec5_D1_W2_temperedness_from_vev
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H) :
    let p_c : ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℂ → ℝ := fun J g =>
      ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
        SchwartzMap.seminorm ℂ i j g
    -- W4 hermitian field
    (∀ f f_c : SchwartzMap (ℝ × ℝ × ℝ) ℂ, (∀ x, f_c x = star (f x)) →
      ∀ P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
        @inner ℂ H _ (Φ P) (Φ (f :: Q')) = @inner ℂ H _ (Φ (f_c :: P)) (Φ Q')) →
    -- a2 VEV temperedness
    (∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L'.length = n → ‖@inner ℂ H _ (Φ []) (Φ L')‖ ≤ C * (L'.map (p_c J)).prod) →
    -- Conclusion: W2 vector temperedness
    (∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L'.length = n → ‖Φ L'‖ ≤ C * (L'.map (p_c J)).prod) :=
  Proofs.sec5_D1_W2_temperedness_from_vev_proof Φ

/-- **Section 5.1 (joint spectrum and semigroup from SNAG, a3 and b).**
Combines SNAG for translations with a3 and b to obtain the Minkowski spectral measure, forward-cone support, and semigroup formula R_t = exp(-tH). -/
theorem sec5_D2a_W8_from_SNAG_and_a3_b
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (R_t : ℝ → (H →L[ℂ] H)) :
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k a =>
      k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
    -- SNAG output for U (standard Euclidean dot product in exponent)
    (∃ (E₀ : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
      (μ₀ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
      (_ : ∀ ψ, MeasureTheory.IsFiniteMeasure (μ₀ ψ)),
      (∀ A, MeasurableSet A → ∀ ψ, ((μ₀ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E₀ A ψ)) ∧
      (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E₀ A ψ) φ = @inner ℂ H _ ψ (E₀ A φ)) ∧
      (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E₀ (A ∩ A') ψ = E₀ A (E₀ A' ψ)) ∧
      (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
        ∫ k : ℝ × ℝ × ℝ,
          Complex.exp (Complex.I * ((k.1 * a.1 + k.2.1 * a.2.1 + k.2.2 * a.2.2 : ℝ) : ℂ))
            ∂(μ₀ ψ))) →
    -- (a3) Spectrum in closed forward cone
    (∀ (ψ : H) (ν : MeasureTheory.Measure (ℝ × ℝ × ℝ)),
      MeasureTheory.IsFiniteMeasure ν →
      (∀ a, @inner ℂ H _ ψ (U a ψ) =
        ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂ν) →
      ν {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) →
    -- (b) R_t = exp(-t H)
    (∀ (ψ : H) (ν : MeasureTheory.Measure (ℝ × ℝ × ℝ)),
      MeasureTheory.IsFiniteMeasure ν →
      (∀ a, @inner ℂ H _ ψ (U a ψ) =
        ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂ν) →
      ∀ t : ℝ, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
        ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂ν : ℝ) : ℂ)) →
    -- Conclusion: W8 (without gap, which comes from D2b or a4+a5)
    ∃ (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
      (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
      (_ : ∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)),
      (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) ∧
      (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)) ∧
      (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)) ∧
      (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
        ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ ψ)) ∧
      (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
        ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ ψ) : ℝ) : ℂ)) ∧
      (∀ ψ, μ ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) :=
  Proofs.sec5_D2a_W8_from_SNAG_and_a3_b_proof U R_t

/-- **Section 5.1 (reconstructed energy gap k^0 >= m off vacuum from S_semi gap via embedding j).**
Transfers the exponential semigroup decay gap m on H_OS to the reconstructed Wightman Hilbert space H via the isometric embedding j. -/
theorem sec5_D2b_mass_gap_from_F_via_embedding
    {H H_OS : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (Ω : H)
    (R_t : ℝ → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
    (oneVec iVec : H_OS)
    (J : H_OS →L[ℝ] H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (j : H →L[ℝ] H_OS)
    (m : ℝ) :
    (∀ u v : H, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H _ u v).re) →
    (∀ u : H, j (Complex.I • u) = J (j u)) →
    j Ω = oneVec →
    J oneVec = iVec →
    (∀ t : ℝ, 0 ≤ t → ∀ u : H, j (R_t t u) = S_semi t (j u)) →
    (∀ v : H_OS, @inner ℝ H_OS _ oneVec v = 0 → @inner ℝ H_OS _ iVec v = 0 →
      ∀ t : ℝ, 0 ≤ t → ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖) →
    (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
      ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ ψ) : ℝ) : ℂ)) →
    (∀ ψ, μ ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) →
    ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 → μ ψ {k | k.2.2 < m} = 0 :=
  Proofs.sec5_D2b_mass_gap_from_F_via_embedding_proof Ω R_t μ oneVec iVec J S_semi j m

/-- **Section 5.1 (density, inner products, and shifts of separate time-ordered tests).**
Proves that the vectors of products of separate time-ordered positive-time smooth compact tests have a dense complex
linear span in the reconstructed Hilbert space and satisfy the reflected Schwinger inner-product and shift identities. -/
theorem sec5_D3_W9_separate_ordered_tests_density
    (Q : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi Q]
    (X : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : H)
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (R_t : ℝ → (H →L[ℂ] H))
    (P_ord : ∀ n : ℕ, ((Fin n → ℝ × ℝ × ℝ) → ℂ) → H)
    (S_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ × ℝ) → ℂ) :
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let IsOrderedList : List ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun L =>
      (∀ f ∈ L, IsPosTest f) ∧
      ∀ (i j : Fin L.length), i < j →
        ∀ x ∈ tsupport (L.get i), ∀ y ∈ tsupport (L.get j), x.2.2 < y.2.2
    let NC : ∀ n : ℕ, Set (Fin n → ℝ × ℝ × ℝ) := fun _ => {x | Function.Injective x}
    let Ord : ∀ n : ℕ, Set (Fin n → ℝ × ℝ × ℝ) := fun _ =>
      {x | (∀ i, 0 < (x i).2.2) ∧ ∀ i j, i < j → (x i).2.2 < (x j).2.2}
    let OrdTest : ∀ n : ℕ, ((Fin n → ℝ × ℝ × ℝ) → ℂ) → Prop := fun n f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ord n
    -- (c0–c5, including c2_cont) Reconstruction on the ordered tests and continuity
    P_ord 0 (fun _ => (1 : ℂ)) = Ω →
    (∀ (n : ℕ) (a b : ℂ) (f g : (Fin n → ℝ × ℝ × ℝ) → ℂ),
      OrdTest n f → OrdTest n g →
      P_ord n (fun x => a * f x + b * g x) = a • P_ord n f + b • P_ord n g) →
    closure (Submodule.span ℂ {v : H | ∃ (n : ℕ) (f : SchwartzMap (Fin n → ℝ × ℝ × ℝ) ℂ),
      (∀ x, x ∉ Ord n → f x = 0) ∧ v = P_ord n f} : Set H) = Set.univ →
    (∀ n : ℕ, ContinuousOn (fun f : SchwartzMap (Fin n → ℝ × ℝ × ℝ) ℂ => P_ord n f)
      {f | ∀ x, x ∉ Ord n → f x = 0}) →
    (∀ (k n : ℕ) (g : (Fin k → ℝ × ℝ × ℝ) → ℂ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ),
      OrdTest k g → OrdTest n f →
      @inner ℂ H _ (P_ord k g) (P_ord n f) =
        ∫ y : Fin k → ℝ × ℝ × ℝ, ∫ x : Fin n → ℝ × ℝ × ℝ,
          star (g y) * f x * S_fn (k + n) (Fin.append (fun i => refl3 (y i)) x)
            ∂MeasureTheory.volume ∂MeasureTheory.volume) →
    (∀ (t : ℝ), 0 ≤ t → ∀ (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f →
      R_t t (P_ord n f) = P_ord n (fun x => f (fun i => trans3 (0, 0, t) (x i)))) →
    (∀ (a : ℝ × ℝ) (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f →
      U (a.1, a.2, 0) (P_ord n f) = P_ord n (fun x => f (fun i => trans3 (a.1, a.2, 0) (x i)))) →
    -- (d1-d2) Continuous Schwinger functions away from coincident points
    (∀ n : ℕ, ContinuousOn (S_fn n) (NC n)) →
    (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℝ)) →
      (∀ i j, i ≠ j → Disjoint (tsupport (f i : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (f j : (ℝ × ℝ × ℝ) → ℝ))) →
      ((∫ ω, ∏ i : Fin n, X (f i) ω ∂Q : ℝ) : ℂ) =
        ∫ x : Fin n → ℝ × ℝ × ℝ,
          S_fn n x * ∏ i : Fin n, ((f i (x i) : ℝ) : ℂ) ∂MeasureTheory.volume) →
    -- Conclusion: W9 verbatim
    ∃ p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H,
      p_ord [] = Ω ∧
      closure (Submodule.span ℂ {v : H | ∃ L', IsOrderedList L' ∧ v = p_ord L'} : Set H) = Set.univ ∧
      (∀ (L₁ L₂ : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L₁ → IsOrderedList L₂ →
        ∀ (s₁ s₂ : List (SchwartzMap (ℝ × ℝ × ℝ) ℝ))
          (hs₁ : s₁.length = L₁.length) (hs₂ : s₂.length = L₂.length),
          (∀ (i : Fin L₁.length) (x : ℝ × ℝ × ℝ),
            (s₁.get ⟨i.1, hs₁.symm ▸ i.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₁.get i (refl3 x)) →
          (∀ (j : Fin L₂.length) (x : ℝ × ℝ × ℝ),
            (s₂.get ⟨j.1, hs₂.symm ▸ j.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₂.get j x) →
          @inner ℂ H _ (p_ord L₁) (p_ord L₂) =
            ((∫ ω, (s₁.map (fun f => X f ω)).prod * (s₂.map (fun g => X g ω)).prod ∂Q : ℝ) : ℂ)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ L', IsOrderedList L' →
        R_t t (p_ord L') = p_ord (L'.map (fun f x => f (trans3 (0, 0, t) x)))) ∧
      (∀ (a : ℝ × ℝ) (L' : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L' →
        U (a.1, a.2, 0) (p_ord L') = p_ord (L'.map (fun f x => f (trans3 (a.1, a.2, 0) x)))) :=
  Proofs.sec5_D3_W9_separate_ordered_tests_density_proof Q X Ω U R_t P_ord S_fn

/-- **Section 5.1 (holomorphic vanishing on the upper half-plane from pointwise vertical zero limits).**
Proves that a holomorphic function on the open upper half-plane whose vertical boundary limits vanish at every real point is identically zero. -/
theorem sec5_D4_holomorphic_zero_of_vertical_limits_zero
    (h : ℂ → ℂ)
    (hd : DifferentiableOn ℂ h {w : ℂ | 0 < w.im})
    (hl : ∀ s : ℝ,
      Filter.Tendsto (fun ε : ℝ => h ((s : ℂ) + (ε : ℂ) * Complex.I))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds 0)) :
    ∀ w : ℂ, 0 < w.im → h w = 0 :=
  Proofs.sec5_D4_holomorphic_zero_of_vertical_limits_zero_proof h hd hl

/-- **Section 5.1 (analytic continuation of the 4-point Wick identity from Wightman to ordered Schwinger).**
Proves that the centered 4-point Gaussian Wick identity passes from Wightman functions to strictly time-ordered Schwinger functions via analytic continuation in time and vertical boundary vanishing. -/
theorem sec5_D5_W11_four_point_identity_from_analytic_cont
    (Q : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi Q]
    (X : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (S_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ × ℝ) → ℂ)
    (V_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ) → (Fin n → ℂ) → ℂ) :
    let DomD : ∀ n : ℕ, Set (Fin n → ℂ) := fun _ =>
      {τ | ∀ i j, i < j → (τ i).im < (τ j).im}
    let spaceOf : ∀ {n : ℕ}, (Fin n → ℝ × ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun x i =>
      ((x i).1, (x i).2.1)
    -- Product integrability (from H1)
    (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      MeasureTheory.Integrable (fun ω => ∏ i : Fin n, X (f i) ω) Q) →
    -- (d2) Schwinger functions on disjoint compact real Schwartz tests
    (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℝ)) →
      (∀ i j, i ≠ j → Disjoint (tsupport (f i : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (f j : (ℝ × ℝ × ℝ) → ℝ))) →
      ((∫ ω, ∏ i : Fin n, X (f i) ω ∂Q : ℝ) : ℂ) =
        ∫ x : Fin n → ℝ × ℝ × ℝ,
          S_fn n x * ∏ i : Fin n, ((f i (x i) : ℝ) : ℂ) ∂MeasureTheory.volume) →
    -- (e1–e4) Analytic continuation and identification at imaginary ordered times
    (∀ n : ℕ, ContinuousOn (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℂ) => V_fn n p.1 p.2)
      (Set.univ ×ˢ DomD n)) →
    (∀ (n : ℕ) (x_sp : Fin n → ℝ × ℝ), DifferentiableOn ℂ (V_fn n x_sp) (DomD n)) →
    (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℂ) (s : Fin n → ℝ),
      (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℂ)) →
      (∀ i j, i < j → s i < s j) →
      Filter.Tendsto
        (fun ε : ℝ =>
          ∫ x : Fin n → ℝ × ℝ × ℝ,
            V_fn n (spaceOf x) (fun l => ((x l).2.2 : ℂ) + ((ε * s l : ℝ) : ℂ) * Complex.I) *
              ∏ l : Fin n, f l (x l) ∂MeasureTheory.volume)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (@inner ℂ H _ (Φ []) (Φ (List.ofFn f))))) →
    (∀ (n : ℕ) (x : Fin n → ℝ × ℝ × ℝ),
      (∀ i j, i < j → (x i).2.2 < (x j).2.2) →
      S_fn n x = V_fn n (spaceOf x) (fun l => (((x l).2.2 : ℝ) : ℂ) * Complex.I)) →
    -- Statement of D4 (proved separately in Wave11SplitRD4)
    (∀ (h : ℂ → ℂ), DifferentiableOn ℂ h {w : ℂ | 0 < w.im} →
      (∀ s : ℝ, Filter.Tendsto (fun ε : ℝ => h ((s : ℂ) + (ε : ℂ) * Complex.I))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds 0)) →
      ∀ w : ℂ, 0 < w.im → h w = 0) →
    -- Conclusion: W11 verbatim
    ((∀ f : Fin 4 → SchwartzMap (ℝ × ℝ × ℝ) ℂ,
        let w1 : Fin 4 → ℂ := fun i => @inner ℂ H _ (Φ []) (Φ [f i])
        let w2 : Fin 4 → Fin 4 → ℂ := fun i j => @inner ℂ H _ (Φ []) (Φ [f i, f j])
        let w3 : Fin 4 → Fin 4 → Fin 4 → ℂ := fun i j k => @inner ℂ H _ (Φ []) (Φ [f i, f j, f k])
        let w4 : ℂ := @inner ℂ H _ (Φ []) (Φ [f 0, f 1, f 2, f 3])
        let W2c : Fin 4 → Fin 4 → ℂ := fun i j => w2 i j - w1 i * w1 j
        let W4c : ℂ :=
          w4 - w1 0 * w3 1 2 3 - w1 1 * w3 0 2 3 - w1 2 * w3 0 1 3 - w1 3 * w3 0 1 2 +
          w1 0 * w1 1 * w2 2 3 + w1 0 * w1 2 * w2 1 3 + w1 0 * w1 3 * w2 1 2 +
          w1 1 * w1 2 * w2 0 3 + w1 1 * w1 3 * w2 0 2 + w1 2 * w1 3 * w2 0 1 -
          3 * w1 0 * w1 1 * w1 2 * w1 3
        W4c = W2c 0 1 * W2c 2 3 + W2c 0 2 * W2c 1 3 + W2c 0 3 * W2c 1 2) →
      ∀ g : Fin 4 → SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ l, HasCompactSupport (g l : (ℝ × ℝ × ℝ) → ℝ)) →
        (∀ l₁ l₂, l₁ < l₂ →
          ∀ x ∈ tsupport (g l₁ : (ℝ × ℝ × ℝ) → ℝ),
          ∀ y ∈ tsupport (g l₂ : (ℝ × ℝ × ℝ) → ℝ), x.2.2 < y.2.2) →
        let m1 : Fin 4 → ℝ := fun l => ∫ ω, X (g l) ω ∂Q
        let c2 : Fin 4 → Fin 4 → ℝ := fun i j =>
          ∫ ω, (X (g i) ω - m1 i) * (X (g j) ω - m1 j) ∂Q
        (∫ ω, ∏ l : Fin 4, (X (g l) ω - m1 l) ∂Q) =
          c2 0 1 * c2 2 3 + c2 0 2 * c2 1 3 + c2 0 3 * c2 1 2) :=
  Proofs.sec5_D5_W11_four_point_identity_from_analytic_cont_proof Q X Φ S_fn V_fn

/-- **Section 2 (Theorem 2.1 strong-topology continuity of lattice field maps and convergence in law on S'(R^3)).**
Constructs the continuous lattice field maps fieldDist k : ((Z^3) -> Bool) -> S'(R^3) in the strong dual topology, proves Borel measurability and characteristic-functional identity for their pushforward laws, and deduces convergence in law on S'(R^3) from the cited continuity theorem of Bierme, Durieu, and Wang (arXiv:1706.09326v1, Theorem 2.3). -/
theorem sec2_thm21_lattice_field_dist_continuous_and_sprime_convergence
    (reg : Regime) (seq : RegimeSequence reg)
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ) :
    let pt : ℕ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let smearSchwartz : ∀ (_ : ℕ), SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ :=
      fun k f σ => (seq.S k)⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    let L_char : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
      fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
    letI : MeasurableSpace (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) := borel _
    -- From Part I-b (`sec2_thm21_schwartz_levy_continuity_hypotheses`)
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      Filter.Tendsto
        (fun k => ∫ σ, Complex.exp (Complex.I * (smearSchwartz k f σ : ℂ)) ∂(μ k))
        Filter.atTop (nhds (L_char f))) →
    ContinuousAt L_char 0 →
    -- Cited Input 3: Biermé–Durieu–Wang (arXiv:1706.09326v1), Theorem 2.3
    (∀ (ν_seq : ℕ → MeasureTheory.Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
      [∀ k, MeasureTheory.IsProbabilityMeasure (ν_seq k)]
      (L_fn : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ),
      (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        Filter.Tendsto
          (fun k => ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ,
            Complex.exp (Complex.I * (T f : ℂ)) ∂(ν_seq k))
          Filter.atTop (nhds (L_fn f))) →
      ContinuousAt L_fn 0 →
      ∃ (ν : MeasureTheory.Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
        (_ : MeasureTheory.IsProbabilityMeasure ν),
        (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
          ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ,
            Complex.exp (Complex.I * (T f : ℂ)) ∂ν = L_fn f) ∧
        ∀ (φ : BoundedContinuousFunction (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) ℝ),
          Filter.Tendsto
            (fun k => ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂(ν_seq k))
            Filter.atTop
            (nhds (∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂ν))) →
    -- Conclusion: continuous lattice map `fieldDist k` + convergence in law on `S'(ℝ³)`!
    ∃ (fieldDist : ℕ → ((ℤ × ℤ × ℤ) → Bool) → (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
      (ν : MeasureTheory.Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
      (_ : MeasureTheory.IsProbabilityMeasure ν),
      (∀ k, Continuous (fieldDist k)) ∧
      (∀ k σ f, fieldDist k σ f = smearSchwartz k f σ) ∧
      (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ,
          Complex.exp (Complex.I * (T f : ℂ)) ∂ν = L_char f) ∧
      ∀ (φ : BoundedContinuousFunction (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) ℝ),
        Filter.Tendsto
          (fun k => ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T
            ∂(MeasureTheory.Measure.map (fieldDist k) (μ k)))
          Filter.atTop
          (nhds (∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂ν)) :=
  Proofs.sec2_thm21_lattice_field_dist_continuous_and_sprime_convergence_proof reg seq μ P X_bar

/-- **Section 5.1 (surjective isometric equivalence j : H -> H_OS, proving H = H_OS).**
Proves that the R-linear isometry j : H ->L[R] H_OS intertwining i with J, vacuum with oneVec, R_t with S_semi, spatial translations with V, and centered linear smears is surjective (Function.Surjective j), identifying the reconstructed Wightman Hilbert space H with the reflection space H_OS via polynomial density in L^2(P) and smooth time-slab ordering. -/
theorem sec5_step6p_isometric_equiv_HW_eq_HOS
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (J : H_OS →L[ℝ] H_OS)
    (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS))
    (H_W : Type) [NormedAddCommGroup H_W] [InnerProductSpace ℂ H_W] [CompleteSpace H_W]
    (R_t : ℝ → (H_W →L[ℂ] H_W))
    (U_sp : ℝ × ℝ → (H_W →L[ℂ] H_W))
    (p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H_W) :
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let IsOrderedList : List ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun L =>
      (∀ f ∈ L, IsPosTest f) ∧
      ∀ (i j_idx : Fin L.length), i < j_idx →
        ∀ x ∈ tsupport (L.get i), ∀ y ∈ tsupport (L.get j_idx), x.2.2 < y.2.2
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
        (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
        (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
        ∀ ω, G ω = F (fun l => ω (f l))}
    let oneVec : H_OS := ι (fun _ => (1 : ℂ))
    let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
    -- Part I of Theorem F + Step 1 (J, V)
    (∀ f, AEMeasurable (X_bar f) P) →
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
    (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) →
    (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
          C_proxy * I_cont (fun x => |f x|) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi ϑ P P →
    closure (ι '' 𝒜_cyl) = Set.univ →
    (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) →
    (∀ G ∈ 𝒜_cyl, J (ι G) = ι (fun ω => Complex.I * G ω)) →
    (∀ u : H_OS, J (J u) = -u) →
    (∀ u v : H_OS, @inner ℝ H_OS _ (J u) (J v) = @inner ℝ H_OS _ u v) →
    (∀ (a : ℝ × ℝ), ∀ G ∈ 𝒜_cyl, V a (ι G) = ι (fun ω => G (transΩ (a.1, a.2, 0) ω))) →
    -- W9 clauses
    closure (Submodule.span ℂ {v : H_W | ∃ L, IsOrderedList L ∧ v = p_ord L} : Set H_W) = Set.univ →
    (∀ L₁ L₂, IsOrderedList L₁ → IsOrderedList L₂ →
      @inner ℂ H_W _ (p_ord L₁) (p_ord L₂) =
        ((∫ ω, (L₁.map (fun f => ω (fun x => f (refl3 x)))).prod *
               (L₂.map (fun g => ω g)).prod ∂P : ℝ) : ℂ)) →
    (∀ t : ℝ, 0 ≤ t → ∀ L, IsOrderedList L →
      R_t t (p_ord L) = p_ord (L.map (fun f x => f (trans3 (0, 0, t) x)))) →
    (∀ (a : ℝ × ℝ) (L : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L →
      U_sp a (p_ord L) = p_ord (L.map (fun f x => f (trans3 (a.1, a.2, 0) x)))) →
    -- Conclusion: isometric bijection j : H_W ->L[ℝ] H_OS with Function.Surjective j!
    ∃ j : H_W →L[ℝ] H_OS,
      (∀ u v : H_W, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H_W _ u v).re) ∧
      (∀ u : H_W, j (Complex.I • u) = J (j u)) ∧
      j (p_ord []) = oneVec ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u : H_W, j (R_t t u) = S_semi t (j u)) ∧
      (∀ (a : ℝ × ℝ) (u : H_W), j (U_sp a u) = V a (j u)) ∧
      (∀ f, IsPosTest f →
        j (p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • p_ord []) = ι (linCentered f)) ∧
      Function.Surjective j :=
  Proofs.sec5_step6p_isometric_equiv_HW_eq_HOS_proof Δ hΔ P X_bar H_OS ι S_semi J V H_W R_t U_sp p_ord

/-- **All 10 Numbered Results (Theorems 1.1(a)–(e), 2.1, 3.1, 4.1; Lemmas 4.2, 4.3, 4.4, 5.2;
Propositions 5.3, 5.4) from Cited Inputs, Fröhlich (1974) Theorem 2.6, SNAG, and Lévy's Continuity
Theorem on `S'(ℝ³)`.**

Proves all ten numbered results of the paper on one shared scaling limit `(μ, P, X_bar, H_OS, ι, S_semi, m)`
and reconstructed Wightman theory `(H, Φ, U, B₁, B₂, R_t, p_ord, S_fn, V_fn, E, μ_spec, j)` from
cited inputs alone:
- Cited inputs `(1)–(8)` of Sections 2–4 (where `[Therm]`, `[Hot]`, `[Mag]` are earlier papers
 of the same author; `[DSS]`, `[ADS]`, `[Huang]` are cited papers of other authors; Griffiths'
 inequalities, positive association, and Kolmogorov extension with Lévy's continuity theorem
 in the thermal regime are standard textbook results).
- **Input 1:** J. Fröhlich, *Verification of Axioms for Euclidean and Relativistic Fields and
 Haag's Theorem in a Class of P(φ)₂-Models*, Ann. Inst. H. Poincaré A 21 (1974), 271–317,
 Theorem 2.6 with its Remark. Printed for `d = 2`, used for `d = 3` by the sentence on p. 273:
 *"The results of Sections 1 and 2 do not depend on the value of d"*. Every clause is printed
 there, or is one textbook step from what is printed there. The steps: boosts (restrict the
 Poincaré representation to a one-parameter group); `a2` (a continuous multilinear form is
 bounded by seminorms); `a3` (uniqueness of the Fourier transform of a finite measure); `b`
 (spectral theorem); `c3` (reflected pairing via nuclear theorem and symmetry of `S`); `d1` (analytic, so continuous);
 `d2` (partition of unity); `e1, e2` (holomorphic in the forward tube); `e3` (boundary values).
 `c2` supplies Schwartz ordered-test density and `c2_cont` continuity. The library derives compact ordered-test density. `c3` gives the reflected pairing.
 Axiom `C1` is stated as an `L¹` bound for all times; by `L¹`–`L^∞` duality this implies the
 printed condition near `t₁ = t₂`. The moment growth hypothesis `(H1)` is kept as an extra
 hypothesis, although the source does not ask for it.
- **Input 2:** Joint spectral theorem (SNAG) for a strongly continuous unitary representation of
 `ℝ³` (`Bekka–de la Harpe, arXiv:1912.07262, Theorem 2.C.2 (1)`).
- **Input 3:** Lévy continuity theorem on `S'(ℝ³)` in the strong dual topology
 (`H. Biermé, O. Durieu, Y. Wang, arXiv:1706.09326v1, Theorem 2.3`). Continuity and Borel
 measurability of the lattice field maps `fieldDist k : ((ℤ × ℤ × ℤ) → Bool) → S'(ℝ³)` are
 proved in Lean.

Open notes on scope:
- The parameters `χ, ξ, β_c, s_scale, G_c, G_β, A, Δ` are arbitrary parameters satisfying the
 cited properties (more general than the paper; the cited results say that the physical values
 satisfy the stated premise bundle).
- The reconstructed Hilbert space `H` is identified with the reflection space `H_OS` via the
 surjective `ℝ`-linear isometry `j : H →L[ℝ] H_OS` (`j Ω = oneVec`, `j (R_t t u) = S_semi t (j u)`,
 `Function.Surjective j`, and intertwining multiplication by `i` and spatial translations
 `U (a.1, a.2, 0)` on `ι G` for all `G ∈ 𝒜_cyl` in `G1`), so Lemma 5.2 and Propositions 5.3–5.4
 hold literally on `H_OS` with its complex structure, vacuum, energy, and momentum.
- In Theorem 1.1(e) (`G9`), no pair of particles from the shells in `[m, 2m)` (`ψ, φ ∈ K₁`) has
 mass below `2m`, and pairs of the lightest mass (`K_m`) fill `[2m, ∞)` with an absolutely
 continuous mass distribution.
- Lemma 5.2 as printed says "unless there are finitely many shells of finite multiplicity, ...";
 for `b < 2m` the first case always holds (by `G5`), and the content of the lemma is the
 flat-packet construction `G4`.
- Three arguments of the paper are replaced by different self-contained proofs: the direct
 integral (boost-only spectral decomposition and Hahn–Hellinger multiplicity families), the
 Wightman route to the mass formula `(5.3)` (radial smoothing and reflection positivity), and
 interpolated phases for large boosts (small boosts and an open-and-closed argument on the real line). -/
theorem main_results_all_10_from_cited_inputs_Froehlich_and_SNAG
    (reg : Regime) (seq : RegimeSequence reg)
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (A : ℕ → ℝ) :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      (cubePts c r).filter (fun y =>
        |y.1 - c.1| = (r : ℤ) ∨ |y.2.1 - c.2.1| = (r : ℤ) ∨ |y.2.2 - c.2.2| = (r : ℤ))
    let freeCubeGen : ∀ (n : ℕ) (β : ℝ), 0 ≤ β → (↥(cubePts (0, 0, 0) n) → ℝ) →
        FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun _ β hβ h_ext =>
      { J := fun u v =>
          if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
          then β else 0
        h := h_ext
        J_symm := fun u v =>
          congrArg (fun z : ℤ => if z = 1 then β else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
              (abs_sub_comm u.1.2.2 v.1.2.2))
        J_nonneg := fun _ _ => ite_nonneg hβ le_rfl
        J_diag := fun u =>
          (congrArg (fun z : ℤ => if z = 1 then β else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
              ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
            (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
    let freeCubeWithField : ∀ (k n : ℕ), (↥(cubePts (0, 0, 0) n) → ℝ) →
        FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun k n h_ext => freeCubeGen n (seq.β k) (seq.β_pos k).le h_ext
    let freeCubeModel : ∀ (k n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun k n => freeCubeWithField k n (fun _ => seq.h k)
    let condCov : ∀ {V : Type} [Fintype V] [DecidableEq V], FiniteIsingModel V →
        (C : Finset V) → SpinConfig C → (SpinConfig V → ℝ) → (SpinConfig V → ℝ) → ℝ :=
      fun M' C τ f g =>
        M'.condExpect C τ (fun σ => (f σ - M'.condExpect C τ f) * (g σ - M'.condExpect C τ g))
    let lift : ∀ (n : ℕ), Finset (ℤ × ℤ × ℤ) → Finset ↥(cubePts (0, 0, 0) n) :=
      fun _ B => Finset.univ.filter (fun v => v.1 ∈ B)
    let pmDiff : ∀ (β : ℝ), 0 ≤ β → ℝ → ∀ (n : ℕ) (v : ℤ × ℤ × ℤ),
        v ∈ cubePts (0, 0, 0) (n + 1) → ℝ := fun β hβ h_val n v hv1 =>
      let M := freeCubeGen (n + 1) β hβ (fun _ => h_val)
      let F_bd := lift (n + 1) (cubeFaces (0, 0, 0) (n + 1))
      M.condExpect F_bd (fun _ => true) (fun σ => spinVal (σ ⟨v, hv1⟩)) -
      M.condExpect F_bd (fun _ => false) (fun σ => spinVal (σ ⟨v, hv1⟩))
    let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
      Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
        ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
    let sqNorm : (ℤ × ℤ × ℤ) → ℝ := fun v =>
      (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2 : ℝ) ^ 2
    let norm3 : (ℝ × ℝ × ℝ) → ℝ := fun x => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let matApply : Matrix (Fin 3) (Fin 3) ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun O x =>
      (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2,
       O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
       O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)
    let IsEuclMap : ((ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) → Prop := fun T =>
      (∃ a : ℝ × ℝ × ℝ, T = trans3 a) ∨
      T = refl3 ∨
      (∃ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 ∧ O.det = 1 ∧ T = matApply O)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    let pt : ℕ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let ptReal : ℝ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun L i =>
      ((i.1 : ℝ) / L, (i.2.1 : ℝ) / L, (i.2.2 : ℝ) / L)
    let smearInf : ∀ (k : ℕ), ((ℝ × ℝ × ℝ) → ℝ) → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k f σ =>
      (seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    let smearSchwartz : ∀ (k : ℕ), SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ :=
      fun k f σ => (seq.S k)⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    let IsOrderedList : List ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun L =>
      (∀ f ∈ L, IsPosTest f) ∧
      ∀ (i j : Fin L.length), i < j →
        ∀ x ∈ tsupport (L.get i), ∀ y ∈ tsupport (L.get j), x.2.2 < y.2.2
    let Λ₁ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)
    let Λ₂ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k a =>
      k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let velOf : ℝ → (ℝ × ℝ × ℝ) → ℝ × ℝ := fun lam k =>
      let ω := Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
      (k.1 / ω, k.2.1 / ω)
    let h_rel : ℝ → (ℝ × ℝ × ℝ) → ℝ := fun lam k =>
      k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
    let pkt : ℝ → ((ℝ × ℝ × ℝ) → ℂ) → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun lam fh t x =>
      ∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h_rel lam k - mink k x : ℝ) : ℂ))
        ∂MeasureTheory.volume
    let p_r : ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℝ := fun r g =>
      ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1),
        SchwartzMap.seminorm ℝ a b g
    let q_r : ℕ → SchwartzMap (ℝ × ℝ) ℝ → ℝ := fun r h =>
      ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1),
        SchwartzMap.seminorm ℝ a b h
    let p_c : ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℂ → ℝ := fun J g =>
      ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
        SchwartzMap.seminorm ℂ i j g
    let NC : ∀ n : ℕ, Set (Fin n → ℝ × ℝ × ℝ) := fun _ => {x | Function.Injective x}
    let Ord : ∀ n : ℕ, Set (Fin n → ℝ × ℝ × ℝ) := fun _ =>
      {x | (∀ i, 0 < (x i).2.2) ∧ ∀ i j, i < j → (x i).2.2 < (x j).2.2}
    let OrdTest : ∀ n : ℕ, ((Fin n → ℝ × ℝ × ℝ) → ℂ) → Prop := fun n f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ord n
    let DomD : ∀ n : ℕ, Set (Fin n → ℂ) := fun _ =>
      {τ | ∀ i j, i < j → (τ i).im < (τ j).im}
    let spaceOf : ∀ {n : ℕ}, (Fin n → ℝ × ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun x i =>
      ((x i).1, (x i).2.1)
    -- =========================================================================
    -- CITED INPUTS ONLY (zero of our own intermediate arguments!)
    -- =========================================================================
    -- (1) [DSS, Thm 1.1], Griffiths, and [ADS]: vanishing boundary-pin magnetization difference
    ((∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)),
        pmDiff (seq.β k) (seq.β_pos k).le (seq.h k) n v hv1 ≤
          pmDiff (seq.β k) (seq.β_pos k).le 0 n v hv1) ∧
      (∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)),
        pmDiff (seq.β k) (seq.β_pos k).le 0 n v hv1 ≤
          pmDiff seq.β_c seq.hβc.le 0 n v hv1) ∧
      (∀ v : ℤ × ℤ × ℤ, ∃ m_seq : ℕ → ℝ, Filter.Tendsto m_seq Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, v ∈ cubePts (0, 0, 0) n → ∀ hv1 : v ∈ cubePts (0, 0, 0) (n + 1),
          pmDiff seq.β_c seq.hβc.le 0 n v hv1 ≤ 2 * m_seq n)) →
    -- (2) [DSS, Cor. 1.3]: `0 ≤ Cov ≤ G_c` (unpinned & after any pins) and `Cov ≤ G_β k` in EVERY external field
    ((∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧ G_c (-v) = G_c v) ∧
      (∀ (k n : ℕ) (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
        let M := freeCubeWithField k n h_ext
        (∀ i j : ↥(cubePts (0, 0, 0) n),
          0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1) ∧
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_β k (i.1 - j.1)) ∧
        (∀ (C : Finset ↥(cubePts (0, 0, 0) n)) (τ : SpinConfig C)
          (i j : ↥(cubePts (0, 0, 0) n)),
          0 ≤ condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1)))) →
    -- (3) Scales (`[Huang]`, earlier papers of the same author `[Mag §2]` and `[Therm (1.3)-(1.5)]`) + upper bounds on finite Gaussian sums by `s_r²`
    (∃ (c_G C_G c_A C_A p_minus p_plus c_s C_s : ℝ),
      0 < c_G ∧ 0 < C_G ∧ 0 < c_A ∧ 0 < C_A ∧
      0 < p_minus ∧ p_minus ≤ p_plus ∧ p_plus < 3 / 2 ∧
      0 < c_s ∧ 0 < C_s ∧
      (∀ l : ℕ, 1 ≤ l → 0 < A l ∧ 0 < seq.s_scale l) ∧
      (∀ v : ℤ × ℤ × ℤ,
        let d := max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))
        c_G * A d ≤ G_c v ∧ G_c v ≤ C_G * A d) ∧
      (∀ l L : ℕ, 1 ≤ l → l ≤ L →
        c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
        A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) ∧
      (∀ (r N : ℕ), 1 ≤ r →
        (∑ i ∈ cubePts (0, 0, 0) N, ∑ j ∈ cubePts (0, 0, 0) N,
          Real.exp (-((sqNorm i + sqNorm j) / (r : ℝ) ^ 2)) * G_c (i - j)) ≤
            (seq.s_scale r) ^ 2) ∧
      (∀ l : ℕ, 1 ≤ l →
        c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
        seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l))) →
    -- (4) [Huang, Theorem 1.1] + regime-specific `[Hot]` (earlier paper of the same author, with Kolmogorov extension and Lévy's continuity theorem) or `[Mag]` (earlier paper of the same author)
    (∃ (C_crit c_Φ : ℝ)
      (P_Φ : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P_Φ),
      0 ≤ C_crit ∧ 0 < c_Φ ∧
      (∀ g : (ℝ × ℝ × ℝ) → ℝ, IsTest g → (∀ x, 0 ≤ g x) →
        ∀ L : ℕ, (∀ x : ℝ × ℝ × ℝ, (L : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
          Filter.Tendsto (fun k =>
            (1 / (seq.s_scale (seq.R k)) ^ 2) *
              ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), ∑ j ∈ cubePts (0, 0, 0) (L * seq.R k),
                g (pt (seq.R k) i) * g (pt (seq.R k) j) * G_c (i - j))
            Filter.atTop (nhds (C_crit * I_cont g))) ∧
      (∀ f, IsTest f → (∫ ω, ω f ∂P_Φ) = 0) ∧
      (∀ f g, IsTest f → IsTest g →
        (∫ ω, ω f * ω g ∂P_Φ) =
          c_Φ * ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), f p.1 * g p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume) ∧
      (∀ f, IsTest f → (∀ x, 0 ≤ f x) → (∃ x, 0 < f x) →
        let a2 := ∫ ω, (ω f) ^ 2 ∂P_Φ
        let a4 := ∫ ω, (ω f) ^ 4 ∂P_Φ
        a4 - 3 * a2 ^ 2 < 0) ∧
      (match reg with
      | .thermal _ =>
        -- `[Hot, Prop. 3.3, Thm 7.1, (8.1)]` (earlier paper of the same author)
        (∃ (c_χ C_χ C_hot c_hot : ℝ) (k₂ : ℕ),
          0 < c_χ ∧ 0 < C_χ ∧ 0 < C_hot ∧ 0 < c_hot ∧
          (∀ (k : ℕ) (S_box : Finset (ℤ × ℤ × ℤ)), ∑ v ∈ S_box, G_β k v ≤ seq.χ k) ∧
          (∀ k ≥ k₂,
            c_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ≤ seq.χ k ∧
            seq.χ k ≤ C_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ∧
            ∀ v : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist v 0 →
              G_β k v ≤ C_hot * A (seq.R k) * Real.exp (-c_hot * (eucDist v 0 / (seq.R k : ℝ))))) ∧
        -- `[Hot, Theorem 1.1]` (earlier paper of the same author, in units of `ξ` + short-distance `b^Δ X⁰(f_b) → c_sd Φ(f)`)
        (∃ (P₀ : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
          (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P₀)
          (c_sd : ℝ),
          0 < c_sd ∧
          (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
            (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P₀]
              (fun ω => a * ω f + b * ω g)) ∧
          (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 →
            ∀ f, IsTest f →
              (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P₀) =
                ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀) ∧
          (∀ (μ0 : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
            (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ0 k)) →
            (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
              ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
                ∀ (τ : SpinConfig ↥S),
                  Filter.Tendsto (fun n =>
                    if hS : S ⊆ cubePts (0, 0, 0) n then
                      ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                          ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                        (freeCubeWithField k n (fun _ => 0)).prob σ
                    else 0)
                    Filter.atTop (nhds ((μ0 k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) →
            ∀ f, IsTest f →
              let smearXi : ∀ k : ℕ, ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k σ =>
                (Real.sqrt (seq.χ k * (seq.ξ k) ^ 3))⁻¹ *
                  ∑ᶠ i : ℤ × ℤ × ℤ, f (ptReal (seq.ξ k) i) * spinVal (σ i)
              Filter.Tendsto
                (fun k => ∫ σ, Complex.exp (Complex.I * (smearXi k σ : ℂ)) ∂(μ0 k))
                Filter.atTop (nhds (∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀))) ∧
          (∀ f, IsTest f → ∀ (b : ℕ → ℝ), (∀ n, 0 < b n) → Filter.Tendsto b Filter.atTop (nhds 0) →
            let fb : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun n x =>
              (b n) ^ (-3 : ℤ) * f (x.1 / b n, x.2.1 / b n, x.2.2 / b n)
            Filter.Tendsto
              (fun n => ∫ ω, Complex.exp (Complex.I * (((b n) ^ Δ * ω (fb n) : ℝ) : ℂ)) ∂P₀)
              Filter.atTop
              (nhds (∫ ω, Complex.exp (Complex.I * ((c_sd * ω f : ℝ) : ℂ)) ∂P_Φ)))) ∧
        -- Named outside input: Kolmogorov extension with Lévy's continuity theorem (continuity at 0)
        (∀ (φ_lim : ((ℝ × ℝ × ℝ) → ℝ) → ℂ)
          (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
          (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)) →
          (∀ f, IsTest f → Filter.Tendsto
            (fun k => ∫ σ, Complex.exp (Complex.I * (smearInf k f σ : ℂ)) ∂(μ k))
            Filter.atTop (nhds (φ_lim f))) →
          (∃ C : ℝ, ∀ f, IsTest f →
            ‖φ_lim f - 1‖ ≤ C * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
              ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume)) →
          ∃ (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
            (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P),
            (∀ f, ¬ IsTest f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧
            (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
                (fun ω => a * ω f + b * ω g)) ∧
            (∀ f, IsTest f → ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P = φ_lim f))
      | .magnetic _ _ =>
        -- `[Mag, Theorems 1.1 & 1.2, (1.3), (2.3), proof of Theorem 1.1]` (earlier paper of the same author)
        (∀ (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
          (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)) →
          (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
            ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
              ∀ (τ : SpinConfig ↥S),
                Filter.Tendsto (fun n =>
                  if hS : S ⊆ cubePts (0, 0, 0) n then
                    ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                        ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                      (freeCubeModel k n).prob σ
                  else 0)
                  Filter.atTop (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) →
          (∃ (C_mag c_mag c_lo : ℝ) (k₂ : ℕ),
            0 < C_mag ∧ 0 < c_mag ∧ 0 < c_lo ∧
            ∀ k ≥ k₂,
              (∀ i : ℤ × ℤ × ℤ,
                |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_mag * seq.S k / (seq.R k : ℝ) ^ 3) ∧
              (∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist i j →
                4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                  (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤
                  C_mag * A (seq.R k) * Real.exp (-c_mag * (eucDist i j / (seq.R k : ℝ)))) ∧
              (∀ i j : ℤ × ℤ × ℤ,
                norm3 (pt (seq.R k) i - (0, 0, -2)) ≤ 1 / 2 →
                norm3 (pt (seq.R k) j - (0, 0, 2)) ≤ 1 / 2 →
                c_lo * A (seq.R k) ≤
                  4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                    (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal))) ∧
          (∃ (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
            (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P),
            (∀ f, ¬ IsTest f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧
            (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
                (fun ω => a * ω f + b * ω g)) ∧
            (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
              ∀ t : Fin d → ℝ,
                Filter.Tendsto
                  (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearInf k (g l) σ : ℝ) : ℂ)) ∂(μ k))
                  Filter.atTop
                  (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) ∧
            (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 →
              ∀ f, IsTest f →
                (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P) =
                  ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P) ∧
            (∃ f_ng, IsTest f_ng ∧
              let a1 := ∫ ω, ω f_ng ∂P
              let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
              let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
              let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
              a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0))))) →
    -- (5) Thermal: [Hot, Prop. 3.3 and Thm 7.1], with stability as in [Therm, (1.5)] (earlier papers of the same author): at every small
    -- tolerance the first loss N is at least a constant times ξ. Magnetic axis: β_k = β_c.
    (match reg with
     | .thermal _ =>
       ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
         ∃ (c_N : ℝ) (k_δ : ℕ), 0 < c_N ∧
           ∀ k ≥ k_δ, ∃ N : ℕ, c_N * seq.ξ k ≤ (N : ℝ) ∧
             ∀ v : ℤ × ℤ × ℤ,
               let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
               1 ≤ d → d < N → 0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d
     | .magnetic _ _ => ∀ (k : ℕ) (v : ℤ × ℤ × ℤ), G_β k v = G_c v) →
    -- (6) `[Therm, Lemma 2.3]` as printed (earlier paper of the same author)
    (∃ L : ℕ, 1 ≤ L ∧
      ∀ a₀ : ℝ, 0 < a₀ → ∃ (δ K M_win : ℝ), 0 < δ ∧ 0 < K ∧ 1 ≤ M_win ∧
        ∀ (k n a : ℕ) (z : ℤ × ℤ × ℤ), 1 ≤ a →
          (∀ v : ℤ × ℤ × ℤ,
            let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
            1 ≤ d → (d : ℝ) ≤ M_win * ((L * a : ℕ) : ℝ) →
            0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d) →
          cubePts z (4 * L * a) ⊆ cubePts (0, 0, 0) n →
          ∀ (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
            (∀ v : ↥(cubePts (0, 0, 0) n), v.1 ∈ cubePts z (L * a) → h_ext v = 0) →
            let M₀ := freeCubeWithField k n h_ext
            let B : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z a)
            let LB : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z (L * a))
            let Z_B : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ :=
              fun σ => (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt (A a))
            ∀ F : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ, Monotone F →
              (∀ σ₁ σ₂, (∀ v, v ∉ LB → σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
              M₀.pinOsc F B ≤ a₀ * M₀.pinOsc F LB + K * M₀.cov F Z_B) →
    -- (7) `[Huang, Corollary 14.10]` general ratio bound `κ ↦ c_H κ` on `M_{k,n}`
    (∃ c_H : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → 1 ≤ c_H κ) ∧
      ∀ (k n : ℕ) (κ : ℝ), 0 < κ →
        let M := freeCubeModel k n
        ∀ (D S : Finset ↥(cubePts (0, 0, 0) n)), Disjoint D S →
          (∀ u ∈ D, ∀ u' ∈ D, ∀ x ∈ D, ∀ y ∈ S, eucDist u.1 u'.1 ≤ κ * eucDist x.1 y.1) →
          ∀ (e : Bool) (η : SpinConfig S),
            M.condExpect S η
              (fun σ => if ∀ v : D, σ v.1 = e then
                (∑ ρ' ∈ pinConfigs D (fun _ => e), M.prob ρ')⁻¹ else 0) ≤ c_H κ) →
    -- (8) `[Huang, Corollary 14.10]` two-sided pinned ratio bound on `Q_{4 R_k}(0)`
    (let freeCubeAt : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ), FiniteIsingModel ↥(cubePts x r) := fun k _ _ =>
       { J := fun u v =>
           if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
           then seq.β k else 0
         h := fun _ => seq.h k
         J_symm := fun u v =>
           congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b)
               (congrArg₂ (fun a b : ℤ => a + b)
                 (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
               (abs_sub_comm u.1.2.2 v.1.2.2))
         J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
         J_diag := fun u =>
           (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b)
               (congrArg₂ (fun a b : ℤ => a + b)
                 ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                 ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
               ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
             (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
     ∃ (c_lo c_hi : ℝ) (k_H : ℕ), 0 < c_lo ∧ 0 < c_hi ∧
       ∀ k : ℕ, k_H ≤ k →
         let M4 := freeCubeAt k (0, 0, 0) (4 * seq.R k)
         let S : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k)) :=
           (Finset.univ : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))).filter
             (fun u => u.1 ∈ cubeFaces (0, 0, 0) (4 * seq.R k))
         ∀ (D C : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))),
           D.Nonempty → (∀ u ∈ D, u.1 ∈ cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
           ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
             let indD : SpinConfig ↥(cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
               fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
             let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
             c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧
             M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD) →
    -- =========================================================================
    -- PRINTED INPUT 1: Fröhlich (1974), Theorem 2.6 with its Remark
    -- (Osterwalder-Schrader / Wightman reconstruction with construction; no gap or unique vacuum)
    -- =========================================================================
    (∀ (Q : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi Q]
      (X : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ),
      let L : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
        fun f => ∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂Q
      -- H0 random field
      (∀ f, AEMeasurable (X f) Q) →
      (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
        X (a • f + b • g) =ᵐ[Q] fun ω => a * X f ω + b * X g ω) →
      -- H1 regularity (OS moment growth)
      (∃ (r : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
        MeasureTheory.Integrable (fun ω => ∏ i : Fin n, X (f i) ω) Q ∧
        |∫ ω, ∏ i : Fin n, X (f i) ω ∂Q| ≤
          C ^ n * Real.sqrt (Nat.factorial n : ℝ) * ∏ i : Fin n, p_r r (f i)) →
      -- Axiom A: Euclidean invariance of L
      (∀ T, IsEuclMap T → ∀ (f f' : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
        (∀ x, f' x = f (T x)) → L f' = L f) →
      -- Axiom B: Reflection positivity on {t ≥ 0}
      (∀ (n : ℕ) (f f_refl : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (c : Fin n → ℂ),
        (∀ i, tsupport (f i : (ℝ × ℝ × ℝ) → ℝ) ⊆ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2}) →
        (∀ i x, f_refl i x = f i (refl3 x)) →
        0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * L (f j - f_refl i)).re) →
      -- Axiom C1: Time-slice L¹ bound on the two-point function
      (∀ h₁ h₂ : SchwartzMap (ℝ × ℝ) ℝ, ∃ C : ℝ,
        ∀ α β : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α →
          ContDiff ℝ (⊤ : ℕ∞) β → HasCompactSupport β →
          ∀ F₁ F₂ : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
            (∀ x : ℝ × ℝ × ℝ, F₁ x = h₁ (x.1, x.2.1) * α x.2.2) →
            (∀ x : ℝ × ℝ × ℝ, F₂ x = h₂ (x.1, x.2.1) * β x.2.2) →
            |∫ ω, X F₁ ω * X F₂ ω ∂Q| ≤
              C * (∫ t : ℝ, |α t| ∂MeasureTheory.volume) * (∫ t : ℝ, |β t| ∂MeasureTheory.volume)) →
      -- Axiom C2: Exponential slab bound
      (∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
        (∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1) ∧
        (∀ t : ℝ, g (-t) = g t) ∧
        (∀ t : ℝ, 1 ≤ |t| → g t = 0) ∧
        (∀ t : ℝ, |t| ≤ 1 / 2 → g t = 1) ∧
        ∃ (r : ℕ) (A_f c_f : ℝ), 0 < A_f ∧
          ∀ h : SchwartzMap (ℝ × ℝ) ℝ, A_f * q_r r h ≤ 1 →
            ∃ K : ℝ, ∀ T : ℝ, 0 ≤ T →
              ∀ F : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
                (∀ x : ℝ × ℝ × ℝ,
                  F x = h (x.1, x.2.1) * (if |x.2.2| ≤ T then 1 else g (|x.2.2| - T))) →
                MeasureTheory.Integrable (fun ω => Real.exp (X F ω)) Q ∧
                MeasureTheory.Integrable (fun ω => Real.exp (-X F ω)) Q ∧
                (∫ ω, Real.exp (X F ω) ∂Q) ≤ K * Real.exp (c_f * T) ∧
                (∫ ω, Real.exp (-X F ω) ∂Q) ≤ K * Real.exp (c_f * T)) →
      -- Conclusion of Fröhlich Theorem 2.6 + Remark: Wightman axioms (minus unique vacuum/gap),
      -- R_t = exp(-tH), OS Hilbert space construction, Schwinger functions & analytic continuation
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
        (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
        (B₁ B₂ : ℝ → (H →L[ℂ] H))
        (R_t : ℝ → (H →L[ℂ] H))
        (P_ord : ∀ n : ℕ, ((Fin n → ℝ × ℝ × ℝ) → ℂ) → H)
        (S_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ × ℝ) → ℂ)
        (V_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ) → (Fin n → ℂ) → ℂ),
        -- (a1) W1, W3, W4, W5, W6, W7
        (∀ (P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b : ℂ)
          (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
          Φ (P ++ (a • f + b • g) :: Q') = a • Φ (P ++ f :: Q') + b • Φ (P ++ g :: Q')) ∧
        ‖Φ []‖ = 1 ∧
        (∀ f f_c : SchwartzMap (ℝ × ℝ × ℝ) ℂ, (∀ x, f_c x = star (f x)) →
          ∀ P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            @inner ℂ H _ (Φ P) (Φ (f :: Q')) = @inner ℂ H _ (Φ (f_c :: P)) (Φ Q')) ∧
        closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ ∧
        (∀ (P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
          (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
            (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
          Φ (P ++ f :: g :: Q') = Φ (P ++ g :: f :: Q')) ∧
        U (0, 0, 0) = ContinuousLinearMap.id ℂ H ∧
        (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) ∧
        (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) ∧
        (∀ ψ, Continuous (fun a => U a ψ)) ∧
        (∀ a (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
          (∀ f x, T f x = f (x - a)) → ∀ L', U a (Φ L') = Φ (L'.map T)) ∧
        (B₁ 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B₁ (η + η') ψ = B₁ η (B₁ η' ψ)) ∧
         (∀ η ψ, ‖B₁ η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B₁ η ψ)) ∧
         (∀ η a ψ, B₁ η (U a ψ) = U (Λ₁ η a) (B₁ η ψ)) ∧
         (∀ η (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
           (∀ f x, T f x = f (Λ₁ (-η) x)) → ∀ L', B₁ η (Φ L') = Φ (L'.map T))) ∧
        (B₂ 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B₂ (η + η') ψ = B₂ η (B₂ η' ψ)) ∧
         (∀ η ψ, ‖B₂ η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B₂ η ψ)) ∧
         (∀ η a ψ, B₂ η (U a ψ) = U (Λ₂ η a) (B₂ η ψ)) ∧
         (∀ η (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
           (∀ f x, T f x = f (Λ₂ (-η) x)) → ∀ L', B₂ η (Φ L') = Φ (L'.map T))) ∧
        -- (a2) Vacuum expectation values are tempered
        (∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
          L'.length = n → ‖@inner ℂ H _ (Φ []) (Φ L')‖ ≤ C * (L'.map (p_c J)).prod) ∧
        -- (a3) Spectrum in closed forward cone
        (∀ (ψ : H) (ν : MeasureTheory.Measure (ℝ × ℝ × ℝ)),
          MeasureTheory.IsFiniteMeasure ν →
          (∀ a, @inner ℂ H _ ψ (U a ψ) =
            ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂ν) →
          ν {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) ∧
        -- (b) R_t = exp(-t H)
        (∀ (ψ : H) (ν : MeasureTheory.Measure (ℝ × ℝ × ℝ)),
          MeasureTheory.IsFiniteMeasure ν →
          (∀ a, @inner ℂ H _ ψ (U a ψ) =
            ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂ν) →
          ∀ t : ℝ, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
            ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂ν : ℝ) : ℂ)) ∧
        -- (c0–c5, including c2_cont) Reconstruction on the ordered tests and continuity
        P_ord 0 (fun _ => (1 : ℂ)) = Φ [] ∧
        (∀ (n : ℕ) (a b : ℂ) (f g : (Fin n → ℝ × ℝ × ℝ) → ℂ),
          OrdTest n f → OrdTest n g →
          P_ord n (fun x => a * f x + b * g x) = a • P_ord n f + b • P_ord n g) ∧
        closure (Submodule.span ℂ {v : H | ∃ (n : ℕ) (f : SchwartzMap (Fin n → ℝ × ℝ × ℝ) ℂ),
          (∀ x, x ∉ Ord n → f x = 0) ∧ v = P_ord n f} : Set H) = Set.univ ∧
        (∀ n : ℕ, ContinuousOn (fun f : SchwartzMap (Fin n → ℝ × ℝ × ℝ) ℂ => P_ord n f)
          {f | ∀ x, x ∉ Ord n → f x = 0}) ∧
        (∀ (k n : ℕ) (g : (Fin k → ℝ × ℝ × ℝ) → ℂ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ),
          OrdTest k g → OrdTest n f →
          @inner ℂ H _ (P_ord k g) (P_ord n f) =
            ∫ y : Fin k → ℝ × ℝ × ℝ, ∫ x : Fin n → ℝ × ℝ × ℝ,
              star (g y) * f x * S_fn (k + n) (Fin.append (fun i => refl3 (y i)) x)
                ∂MeasureTheory.volume ∂MeasureTheory.volume) ∧
        (∀ (t : ℝ), 0 ≤ t → ∀ (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f →
          R_t t (P_ord n f) = P_ord n (fun x => f (fun i => trans3 (0, 0, t) (x i)))) ∧
        (∀ (a : ℝ × ℝ) (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f →
          U (a.1, a.2, 0) (P_ord n f) = P_ord n (fun x => f (fun i => trans3 (a.1, a.2, 0) (x i)))) ∧
        -- (d1-d2) Continuous Schwinger functions away from coincident points
        (∀ n : ℕ, ContinuousOn (S_fn n) (NC n)) ∧
        (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℝ)) →
          (∀ i j, i ≠ j → Disjoint (tsupport (f i : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (f j : (ℝ × ℝ × ℝ) → ℝ))) →
          ((∫ ω, ∏ i : Fin n, X (f i) ω ∂Q : ℝ) : ℂ) =
            ∫ x : Fin n → ℝ × ℝ × ℝ,
              S_fn n x * ∏ i : Fin n, ((f i (x i) : ℝ) : ℂ) ∂MeasureTheory.volume) ∧
        -- (e1–e4) Analytic continuation and identification at imaginary ordered times
        (∀ n : ℕ, ContinuousOn (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℂ) => V_fn n p.1 p.2)
          (Set.univ ×ˢ DomD n)) ∧
        (∀ (n : ℕ) (x_sp : Fin n → ℝ × ℝ), DifferentiableOn ℂ (V_fn n x_sp) (DomD n)) ∧
        (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℂ) (s : Fin n → ℝ),
          (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℂ)) →
          (∀ i j, i < j → s i < s j) →
          Filter.Tendsto
            (fun ε : ℝ =>
              ∫ x : Fin n → ℝ × ℝ × ℝ,
                V_fn n (spaceOf x) (fun l => ((x l).2.2 : ℂ) + ((ε * s l : ℝ) : ℂ) * Complex.I) *
                  ∏ l : Fin n, f l (x l) ∂MeasureTheory.volume)
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
            (nhds (@inner ℂ H _ (Φ []) (Φ (List.ofFn f))))) ∧
        (∀ (n : ℕ) (x : Fin n → ℝ × ℝ × ℝ),
          (∀ i j, i < j → (x i).2.2 < (x j).2.2) →
          S_fn n x = V_fn n (spaceOf x) (fun l => (((x l).2.2 : ℝ) : ℂ) * Complex.I))) →
    -- PRINTED INPUT 2 (SNAG): Joint spectral theorem for unitary ℝ³ reps
    -- =========================================================================
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)),
      U (0, 0, 0) = ContinuousLinearMap.id ℂ H →
      (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) →
      (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) →
      (∀ ψ, Continuous (fun a => U a ψ)) →
      ∃ (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
        (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
        (_ : ∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)),
        (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) ∧
        (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)) ∧
        (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)) ∧
        (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
          ∫ k : ℝ × ℝ × ℝ,
            Complex.exp (Complex.I * ((k.1 * a.1 + k.2.1 * a.2.1 + k.2.2 * a.2.2 : ℝ) : ℂ))
              ∂(μ ψ))) →
    -- =========================================================================
    -- PRINTED INPUT 3: Biermé–Durieu–Wang (arXiv:1706.09326v1), Theorem 2.3
    -- (Lévy's continuity theorem on S'(ℝ³) in the strong dual topology)
    -- =========================================================================
    (letI : MeasurableSpace (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) := borel _
     ∀ (ν_seq : ℕ → MeasureTheory.Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
       [∀ k, MeasureTheory.IsProbabilityMeasure (ν_seq k)]
       (L_fn : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ),
       (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
         Filter.Tendsto
           (fun k => ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ,
             Complex.exp (Complex.I * (T f : ℂ)) ∂(ν_seq k))
           Filter.atTop (nhds (L_fn f))) →
       ContinuousAt L_fn 0 →
       ∃ (ν : MeasureTheory.Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
         (_ : MeasureTheory.IsProbabilityMeasure ν),
         (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
           ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ,
             Complex.exp (Complex.I * (T f : ℂ)) ∂ν = L_fn f) ∧
         ∀ (φ : BoundedContinuousFunction (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) ℝ),
           Filter.Tendsto
             (fun k => ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂(ν_seq k))
             Filter.atTop
             (nhds (∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂ν))) →
    -- =========================================================================
    ∃ (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
      (_ : ∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k))
      (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P)
      (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
      (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
      (_ : CompleteSpace H_OS)
      (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
      (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
      (m : ℝ),
      -- PART I-0: Free-cube 3D Ising thermodynamic limit defining `μ k`
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
        ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
          ∀ (τ : SpinConfig ↥S),
            Filter.Tendsto (fun n =>
              if hS : S ⊆ cubePts (0, 0, 0) n then
                ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                    ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                  (freeCubeModel k n).prob σ
              else 0)
              Filter.atTop (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) ∧
      -- PART I: Theorem 2.1 (all Schwartz tests, exponential integrability, symmetries, non-Gaussianity, sharp gap `m`)
      ((∀ f, AEMeasurable (X_bar f) P) ∧
        (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
          HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
          X_bar f =ᵐ[P] (fun ω => ω f)) ∧
        (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) ∧
        (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
          Filter.Tendsto
            (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearSchwartz k (g l) σ : ℝ) : ℂ)) ∂(μ k))
            Filter.atTop
            (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P))) ∧
        (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          Filter.Tendsto
            (fun k => ∫ σ, ∏ l : Fin d, smearSchwartz k (g l) σ ∂(μ k))
            Filter.atTop
            (nhds (∫ ω, ∏ l : Fin d, X_bar (g l) ω ∂P))) ∧
        (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧
          ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
            (∀ a : ℝ, MeasureTheory.Integrable
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
            Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
              C_proxy * I_cont (fun x => |f x|) ∧
            (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
              C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
            (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) ∧
        (∀ (T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)), IsEuclMap T →
          ∀ (f f' : SchwartzMap (ℝ × ℝ × ℝ) ℝ), (∀ x, f' x = f (T x)) →
            (∫ ω, Complex.exp (Complex.I * (X_bar f' ω : ℂ)) ∂P) =
              ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P) ∧
        @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
          MeasurableSpace.pi MeasurableSpace.pi ϑ P P ∧
        (∀ a : ℝ × ℝ × ℝ,
          @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
            MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) ∧
        (∃ f_ng, IsTest f_ng ∧
          let a1 := ∫ ω, ω f_ng ∂P
          let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
          let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
          let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
          a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0) ∧
        (let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
            (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
            (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
            ∀ ω, G ω = F (fun l => ω (f l))}
         let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
         let oneVec : H_OS := ι (fun _ => (1 : ℂ))
         let iVec : H_OS := ι (fun _ => Complex.I)
         let Centered : Set H_OS :=
          {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
         let R_centered : Set ℝ :=
          {r : ℝ | ∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t → ‖S_semi t v‖ ≤ Real.exp (-r * t) * ‖v‖}
         let R_linear : Set ℝ :=
          {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
            ‖S_semi t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
         closure (ι '' 𝒜_cyl) = Set.univ ∧
         (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
           @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) ∧
         S_semi 0 = ContinuousLinearMap.id ℝ H_OS ∧
         (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S_semi t u)) ∧
         (∀ u : H_OS, ContinuousOn (fun t : ℝ => S_semi t u) (Set.Ici 0)) ∧
         0 < m ∧ BddAbove R_centered ∧ m = sSup R_centered ∧
         (∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t →
           ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖ ∧
           @inner ℝ H_OS _ v (S_semi t v) ≤ Real.exp (-m * t) * ‖v‖ ^ 2) ∧
         (∀ u : H_OS, (∃ t : ℝ, 0 < t ∧ S_semi t u = u) → ∃ a b : ℝ, u = a • oneVec + b • iVec) ∧
         BddAbove R_linear ∧ sSup R_linear = m)) ∧
      -- PART I-b: Theorem 2.1 Lévy–Fernique continuity hypotheses on 𝒮(ℝ³)
      (let L_char : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
         fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
       (∀ (k : ℕ) (σ_spin : (ℤ × ℤ × ℤ) → Bool),
         ∃ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, ∀ f, T f = smearSchwartz k f σ_spin) ∧
       (∀ (k : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ), Measurable (smearSchwartz k f)) ∧
       (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
         Filter.Tendsto
           (fun k => ∫ σ_spin, Complex.exp (Complex.I * (smearSchwartz k f σ_spin : ℂ)) ∂(μ k))
           Filter.atTop (nhds (L_char f))) ∧
       (∃ C : ℝ, ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
         ‖L_char f - 1‖ ≤ C * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
           ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume)) ∧
       ContinuousAt L_char 0) ∧
      -- PART I-c: Theorem 2.1 convergence in law on S'(ℝ³) (strong dual topology, Borel σ-field)
      (letI : MeasurableSpace (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) := borel _
       let L_char : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
         fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
       ∃ (fieldDist : ℕ → ((ℤ × ℤ × ℤ) → Bool) → (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
         (ν : MeasureTheory.Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
         (_ : MeasureTheory.IsProbabilityMeasure ν),
         (∀ k, Continuous (fieldDist k)) ∧
         (∀ k σ f, fieldDist k σ f = smearSchwartz k f σ) ∧
         (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
           ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ,
             Complex.exp (Complex.I * (T f : ℂ)) ∂ν = L_char f) ∧
         ∀ (φ : BoundedContinuousFunction (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) ℝ),
           Filter.Tendsto
             (fun k => ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T
               ∂(MeasureTheory.Measure.map (fieldDist k) (μ k)))
             Filter.atTop
             (nhds (∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂ν))) ∧
      -- PART II: Theorem 3.1 (every `b > 0`, every `0 < ν < m`, finite or infinite measurable exterior `D`)
      (let EventB_b : ℝ → ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun b R x =>
         {A | ∃ Af : Finset (SpinConfig ↥(cubePts x (Nat.ceil (b * (R : ℝ))))),
           A = {σ | (fun v : ↥(cubePts x (Nat.ceil (b * (R : ℝ)))) => σ v.1) ∈ Af}}
       let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
         {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
           (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
             ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
           D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
       ∀ (b ν : ℝ), 0 < b → 0 < ν → ν < m →
         ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
           ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
             ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
               A ∈ EventB_b b (seq.R k) x →
               @MeasurableSet ((ℤ × ℤ × ℤ) → Bool)
                 (MeasurableSpace.generateFrom (FinCylU_Z3 (seq.R k) d x)) D →
               0 < (μ k A).toReal → 0 < (μ k D).toReal →
               0 < (μ k (A ∩ D)).toReal ∧
               |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
                 C * Real.exp (-ν * d)) ∧
      -- PART III: Theorem 4.1, Lemma 4.2, Lemma 4.3, and Lemma 4.4 (for the SAME `μ` and `m`)
      (∃ (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
            (torusConfig_card_pos seq k w1 w2 hw1 hw2))
        (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
        (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ),
        (∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
            (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2)) ∧
        (∃ K : ℕ, ∃ c : ℝ, ∃ w0 k0 : ℕ, 1 ≤ K ∧ 0 < c ∧
          ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2), w0 ≤ w → k0 ≤ k →
            let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
            lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
            ∀ t : ℝ, (lw : ℝ) ≤ t →
              0 ≤ (spec k w1 w2 hw1 hw2).traceAt t - 1 ∧
              (spec k w1 w2 hw1 hw2).traceAt t - 1 ≤ Real.exp (-c * t)) ∧
        (∀ γ : ℝ, 0 < γ → γ < m →
          ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
            (spec k w w hw hw).HasGapAtLeast γ) ∧
        (∀ y : ℝ, 0 < y → y < 2 * m →
          ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
            ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
              ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
                C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
        (∃ C c : ℝ, ∃ k0 w0 : ℕ, 0 < C ∧ 0 < c ∧
          ∀ (k w : ℕ), k0 ≤ k → ∀ (hw : max w0 100 ≤ w),
            let R := seq.R k
            let hw1 : 1 ≤ w :=
              Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w0 100) hw))
            letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
            let N : ℕ := w * R
            let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            let P_tr := markovKernelOfPerron (torusTransferMatrix w w R (seq.β k) (seq.h k))
              (perron k w w hw1 hw1) (perronVec k w w hw1 hw1)
            let π := stationaryLawOfPerron (perronVec k w w hw1 hw1)
            let r_A : ℕ := (7 * w * R) / 20
            let r_B : ℕ := (9 * w * R) / 20
            let k_off : ℕ := N - 2 * r_B - 2
            ∀ (x : ℤ × ℤ × ℤ) (f : SpinConfig ↥(cubePts x r_A) → ℝ) (B_f : ℝ),
              (∀ τ, |f τ| ≤ B_f) →
              let emb_A : ↥(cubePts x r_A) → TorusBox w w w R := fun u =>
                (((u.1.1 - x.1 : ℤ) : ZMod N),
                 ((u.1.2.1 - x.2.1 : ℤ) : ZMod N),
                 ((u.1.2.2 - x.2.2 : ℤ) : ZMod N))
              let emb_A_cyl : ↥(cubePts x r_A) → Fin N × TorusRow w w R := fun u =>
                (Fin.ofNat N (k_off + Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ))),
                 (((u.1.1 - x.1 : ℤ) : ZMod N), ((u.1.2.1 - x.2.1 : ℤ) : ZMod N)))
              let E_cyl : ℝ :=
                ∑ s : Fin N → SpinConfig (TorusRow w w R),
                  (π (s (Fin.ofNat N 0)) *
                    ∏ j : Fin (N - 1), P_tr (s (Fin.ofNat N j.1)) (s (Fin.ofNat N (j.1 + 1)))) *
                  f (fun u => s (emb_A_cyl u).1 (emb_A_cyl u).2)
              let E_cube : ℝ := M0.expect (fun σ => f (fun u => σ (emb_A u)))
              let E_bulk : ℝ :=
                ∑ τ : SpinConfig ↥(cubePts x r_A),
                  (μ k {σ | ∀ u : ↥(cubePts x r_A), σ u.1 = τ u}).toReal * f τ
              |E_cyl - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f ∧
              |E_cube - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f)) ∧
      -- =======================================================================
      -- PART IV: Theorem 1.1(a)-(e), Lemma 5.2, Proposition 5.3, Proposition 5.4
      -- Clauses G1 to G9 on the SAME shared (P, X_bar, H_OS, ι, S_semi, m)
      -- =======================================================================
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
        (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
        (B₁ B₂ : ℝ → (H →L[ℂ] H))
        (R_t : ℝ → (H →L[ℂ] H))
        (p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H)
        (S_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ × ℝ) → ℂ)
        (V_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ) → (Fin n → ℂ) → ℂ)
        (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
        (μ_spec : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
        (_ : ∀ ψ, MeasureTheory.IsFiniteMeasure (μ_spec ψ))
        (j : H →L[ℝ] H_OS),
        let Ω : H := Φ []
        let K₁ : Set H := {ψ | μ_spec ψ {k | ¬ (0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m)} = 0}
        let K_m : Set H := {ψ | μ_spec ψ {k | ¬ (0 < k.2.2 ∧ mass k = m)} = 0}
        let MultFam : ∀ n : ℕ, (Fin n → H) → Set ℝ → Prop := fun n ψ S =>
          (∀ i : Fin n, @inner ℂ H _ Ω (ψ i) = 0 ∧ ψ i ≠ 0 ∧ μ_spec (ψ i) {k | mass k ∉ S} = 0) ∧
          (∀ i j_idx : Fin n, μ_spec (ψ i) = μ_spec (ψ j_idx)) ∧
          (∀ i j_idx : Fin n, i ≠ j_idx → ∀ a : ℝ × ℝ × ℝ, @inner ℂ H _ (ψ i) (U a (ψ j_idx)) = 0)
        let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
            (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
            (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
            ∀ ω, G ω = F (fun l => ω (f l))}
        let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
        let oneVec : H_OS := ι (fun _ => (1 : ℂ))
        -- G1: Local scalar Wightman theory (W1-W9), link to X_bar (d1-d2, e1-e4),
        -- unique vacuum, and isometric bijection j : H -> H_OS (H = H_OS)
        ((∀ (P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b : ℂ)
            (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            Φ (P' ++ (a • f + b • g) :: Q') = a • Φ (P' ++ f :: Q') + b • Φ (P' ++ g :: Q')) ∧
          (∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            L'.length = n → ‖Φ L'‖ ≤ C * (L'.map (p_c J)).prod) ∧
          ‖Ω‖ = 1 ∧
          (∀ f f_c : SchwartzMap (ℝ × ℝ × ℝ) ℂ, (∀ x, f_c x = star (f x)) →
            ∀ P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
              @inner ℂ H _ (Φ P') (Φ (f :: Q')) = @inner ℂ H _ (Φ (f_c :: P')) (Φ Q')) ∧
          closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ ∧
          (∀ (P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
              (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
            Φ (P' ++ f :: g :: Q') = Φ (P' ++ g :: f :: Q')) ∧
          U (0, 0, 0) = ContinuousLinearMap.id ℂ H ∧
          (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) ∧
          (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) ∧
          (∀ ψ, Continuous (fun a => U a ψ)) ∧
          (∀ a (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            (∀ f x, T f x = f (x - a)) → ∀ L', U a (Φ L') = Φ (L'.map T)) ∧
          (B₁ 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B₁ (η + η') ψ = B₁ η (B₁ η' ψ)) ∧
           (∀ η ψ, ‖B₁ η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B₁ η ψ)) ∧
           (∀ η a ψ, B₁ η (U a ψ) = U (Λ₁ η a) (B₁ η ψ)) ∧
           (∀ η (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
             (∀ f x, T f x = f (Λ₁ (-η) x)) → ∀ L', B₁ η (Φ L') = Φ (L'.map T))) ∧
          (B₂ 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B₂ (η + η') ψ = B₂ η (B₂ η' ψ)) ∧
           (∀ η ψ, ‖B₂ η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B₂ η ψ)) ∧
           (∀ η a ψ, B₂ η (U a ψ) = U (Λ₂ η a) (B₂ η ψ)) ∧
           (∀ η (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
             (∀ f x, T f x = f (Λ₂ (-η) x)) → ∀ L', B₂ η (Φ L') = Φ (L'.map T))) ∧
          (∀ A, MeasurableSet A → ∀ ψ, ((μ_spec ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) ∧
          (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)) ∧
          (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)) ∧
          (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
            ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ_spec ψ)) ∧
          (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
            ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ_spec ψ) : ℝ) : ℂ)) ∧
          (∀ ψ, μ_spec ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) ∧
          p_ord [] = Ω ∧
          closure (Submodule.span ℂ {v : H | ∃ L', IsOrderedList L' ∧ v = p_ord L'} : Set H) = Set.univ ∧
          (∀ (L₁ L₂ : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L₁ → IsOrderedList L₂ →
            ∀ (s₁ s₂ : List (SchwartzMap (ℝ × ℝ × ℝ) ℝ))
              (hs₁ : s₁.length = L₁.length) (hs₂ : s₂.length = L₂.length),
              (∀ (i : Fin L₁.length) (x : ℝ × ℝ × ℝ),
                (s₁.get ⟨i.1, hs₁.symm ▸ i.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₁.get i (refl3 x)) →
              (∀ (j_idx : Fin L₂.length) (x : ℝ × ℝ × ℝ),
                (s₂.get ⟨j_idx.1, hs₂.symm ▸ j_idx.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₂.get j_idx x) →
              @inner ℂ H _ (p_ord L₁) (p_ord L₂) =
                ((∫ ω, (s₁.map (fun f => X_bar f ω)).prod * (s₂.map (fun g => X_bar g ω)).prod ∂P : ℝ) : ℂ)) ∧
          (∀ t : ℝ, 0 ≤ t → ∀ L', IsOrderedList L' →
            R_t t (p_ord L') = p_ord (L'.map (fun f x => f (trans3 (0, 0, t) x)))) ∧
          (∀ (a : ℝ × ℝ) (L' : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L' →
            U (a.1, a.2, 0) (p_ord L') = p_ord (L'.map (fun f x => f (trans3 (a.1, a.2, 0) x)))) ∧
          -- Link clauses d1-d2, e1-e4 tying Φ to the moments of X_bar
          (∀ n : ℕ, ContinuousOn (S_fn n) (NC n)) ∧
          (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
            (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℝ)) →
            (∀ i j_idx, i ≠ j_idx → Disjoint (tsupport (f i : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (f j_idx : (ℝ × ℝ × ℝ) → ℝ))) →
            ((∫ ω, ∏ i : Fin n, X_bar (f i) ω ∂P : ℝ) : ℂ) =
              ∫ x : Fin n → ℝ × ℝ × ℝ,
                S_fn n x * ∏ i : Fin n, ((f i (x i) : ℝ) : ℂ) ∂MeasureTheory.volume) ∧
          (∀ n : ℕ, ContinuousOn (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℂ) => V_fn n p.1 p.2)
            (Set.univ ×ˢ DomD n)) ∧
          (∀ (n : ℕ) (x_sp : Fin n → ℝ × ℝ), DifferentiableOn ℂ (V_fn n x_sp) (DomD n)) ∧
          (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℂ) (s : Fin n → ℝ),
            (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℂ)) →
            (∀ i j_idx, i < j_idx → s i < s j_idx) →
            Filter.Tendsto
              (fun ε : ℝ =>
                ∫ x : Fin n → ℝ × ℝ × ℝ,
                  V_fn n (spaceOf x) (fun l => ((x l).2.2 : ℂ) + ((ε * s l : ℝ) : ℂ) * Complex.I) *
                    ∏ l : Fin n, f l (x l) ∂MeasureTheory.volume)
              (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
              (nhds (@inner ℂ H _ Ω (Φ (List.ofFn f))))) ∧
          (∀ (n : ℕ) (x : Fin n → ℝ × ℝ × ℝ),
            (∀ i j_idx, i < j_idx → (x i).2.2 < (x j_idx).2.2) →
            S_fn n x = V_fn n (spaceOf x) (fun l => (((x l).2.2 : ℝ) : ℂ) * Complex.I)) ∧
          -- Unique vacuum
          (∀ ψ : H, (∀ a : ℝ × ℝ × ℝ, U a ψ = ψ) → ∃ c : ℂ, ψ = c • Ω) ∧
          -- Isometric bijection j : H ->L[ℝ] H_OS (H = H_OS, complex structure and spatial translations)
          (∀ u v : H, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H _ u v).re) ∧
          j Ω = oneVec ∧
          (∀ t : ℝ, 0 ≤ t → ∀ u : H, j (R_t t u) = S_semi t (j u)) ∧
          (∀ f, IsPosTest f →
            j (p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • Ω) = ι (linCentered f)) ∧
          Function.Surjective j ∧
          (∀ (u : H) (G : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ), G ∈ 𝒜_cyl → j u = ι G →
            j (Complex.I • u) = ι (fun ω => Complex.I * G ω) ∧
            ∀ a : ℝ × ℝ, j (U (a.1, a.2, 0) u) = ι (fun ω => G (transΩ (a.1, a.2, 0) ω)))) ∧
        -- G2: Sharp mass gap m
        (0 < m ∧
          (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 → μ_spec ψ {k | k.2.2 < m} = 0) ∧
          (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
            μ_spec ψ {k | k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) < m ^ 2} = 0) ∧
          (∀ ε : ℝ, 0 < ε → ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧
            μ_spec ψ {k | m + ε < k.2.2} = 0)) ∧
        -- G3: Non-Gaussian (4-point Wightman Wick identity fails for some f : Fin 4 -> 𝒮)
        (∃ f : Fin 4 → SchwartzMap (ℝ × ℝ × ℝ) ℂ,
          let w1 : Fin 4 → ℂ := fun i => @inner ℂ H _ Ω (Φ [f i])
          let w2 : Fin 4 → Fin 4 → ℂ := fun i j_idx => @inner ℂ H _ Ω (Φ [f i, f j_idx])
          let w3 : Fin 4 → Fin 4 → Fin 4 → ℂ := fun i j_idx k_idx =>
            @inner ℂ H _ Ω (Φ [f i, f j_idx, f k_idx])
          let w4 : ℂ := @inner ℂ H _ Ω (Φ [f 0, f 1, f 2, f 3])
          let W2c : Fin 4 → Fin 4 → ℂ := fun i j_idx => w2 i j_idx - w1 i * w1 j_idx
          let W4c : ℂ :=
            w4 - w1 0 * w3 1 2 3 - w1 1 * w3 0 2 3 - w1 2 * w3 0 1 3 - w1 3 * w3 0 1 2 +
            w1 0 * w1 1 * w2 2 3 + w1 0 * w1 2 * w2 1 3 + w1 0 * w1 3 * w2 1 2 +
            w1 1 * w1 2 * w2 0 3 + w1 1 * w1 3 * w2 0 2 + w1 2 * w1 3 * w2 0 1 -
            3 * w1 0 * w1 1 * w1 2 * w1 3
          W4c ≠ W2c 0 1 * W2c 2 3 + W2c 0 2 * W2c 1 3 + W2c 0 3 * W2c 1 2) ∧
        -- G4: Lemma 5.2 (both disjoint mass sets AND Hahn-Hellinger multiplicity families MultFam)
        (∀ (b y₀ a : ℝ), m ≤ b → b < y₀ → y₀ < 2 * m → 0 < a → b ^ 2 + 2 * a ^ 2 < y₀ ^ 2 →
          ∀ (n : ℕ),
            ((∃ (I : Fin n → Set ℝ) (ψ : Fin n → H),
                (∀ i, MeasurableSet (I i) ∧ I i ⊆ Set.Icc m b) ∧
                (∀ i j_idx, i ≠ j_idx → Disjoint (I i) (I j_idx)) ∧
                (∀ i, @inner ℂ H _ Ω (ψ i) = 0 ∧ ψ i ≠ 0 ∧ μ_spec (ψ i) {k | mass k ∉ I i} = 0)) ∨
             (∃ ψ : Fin n → H, MultFam n ψ (Set.Icc m b))) →
            ∃ ξ : Fin n → H,
              (∀ i, ‖ξ i‖ = 1 ∧ @inner ℂ H _ Ω (ξ i) = 0 ∧ μ_spec (ξ i) {k | y₀ < k.2.2} = 0) ∧
              (∀ (i j_idx : Fin n) (x y : ℤ × ℤ),
                @inner ℂ H _
                  (U ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a), 0) (ξ i))
                  (U ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a), 0) (ξ j_idx)) =
                if i = j_idx ∧ x = y then 1 else 0)) ∧
        -- G5: Proposition 5.3 (finitely many isolated masses in [m, b], m in F_b, finite multiplicity)
        (∀ b : ℝ, m ≤ b → b < 2 * m →
          ∃ F_b : Finset ℝ,
            m ∈ F_b ∧
            (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
            (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
              μ_spec ψ {k | m ≤ mass k ∧ mass k ≤ b ∧ mass k ∉ (F_b : Set ℝ)} = 0) ∧
            (∀ lam ∈ F_b, ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧
              μ_spec ψ {k | mass k ≠ lam} = 0) ∧
            (∀ lam ∈ F_b, ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
              μ_spec ψ {k | 0 < |mass k - lam| ∧ |mass k - lam| < δ} = 0) ∧
            (∃ N : ℕ, ∀ (n : ℕ) (ψ : Fin n → H), MultFam n ψ (Set.Icc m b) → n ≤ N)) ∧
        -- G6: Theorem 1.1(c) (mass representation (5.3), Z = σ({m}) > 0, sharp Yukawa asymptotic)
        (∃ σ : MeasureTheory.Measure ℝ,
          σ (Set.Iio m) = 0 ∧
          (∀ r : ℝ, 0 < r → MeasureTheory.IntegrableOn (fun lam => yukawaKernel r lam) (Set.Ici m) σ) ∧
          (∀ f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
            HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
            HasCompactSupport (g : (ℝ × ℝ × ℝ) → ℝ) →
            Disjoint (tsupport (f : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (g : (ℝ × ℝ × ℝ) → ℝ)) →
            (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) * (X_bar g ω - ∫ ω', X_bar g ω' ∂P) ∂P) =
              ∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ,
                f x * g y * kallenLehmannCov σ m (norm3 (x - y))
                  ∂MeasureTheory.volume ∂MeasureTheory.volume) ∧
          (∃ (Z ε C : ℝ), 0 < Z ∧ 0 < ε ∧ 0 < C ∧
            σ {m} = ENNReal.ofReal Z ∧
            ∀ r : ℝ, 1 ≤ r →
              |kallenLehmannCov σ m r - Z * yukawaKernel r m| ≤
                C * Real.exp (-(m + ε) * r) / r) ∧
          Filter.Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r)
            Filter.atTop (nhds (σ {m}).toReal) ∧
          Filter.Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * kallenLehmannCov σ m r))
            Filter.atTop (nhds m)) ∧
        -- G7, G8, G9: Proposition 5.4, Theorem 1.1(d) (Fock isometries), Theorem 1.1(e) (2-particle continuum)
        (∃ (W_in W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H),
          -- G7.1: Bosonic permanent inner products, vacuum, 1-particle identity
          (∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H),
            (∀ i, ψ i ∈ K₁) → (∀ i_s, φ i_s ∈ K₁) →
            @inner ℂ H _ (W_out r ψ) (W_out s φ) =
              (if h : r = s then ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ perm i)) else 0) ∧
            @inner ℂ H _ (W_in r ψ) (W_in s φ) =
              (if h : r = s then ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ perm i)) else 0)) ∧
          (∀ ψ : Fin 0 → H, W_out 0 ψ = Ω ∧ W_in 0 ψ = Ω) ∧
          (∀ ψ : H, ψ ∈ K₁ → W_out 1 (fun _ => ψ) = ψ ∧ W_in 1 (fun _ => ψ) = ψ) ∧
          -- G7.2: K₁ is invariant under U, B₁, B₂
          (∀ ψ ∈ K₁, (∀ a : ℝ × ℝ × ℝ, U a ψ ∈ K₁) ∧ (∀ η : ℝ, B₁ η ψ ∈ K₁) ∧ (∀ η : ℝ, B₂ η ψ ∈ K₁)) ∧
          -- G7.3: Full Poincaré covariance on K₁
          (∀ (a : ℝ × ℝ × ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ K₁) →
            U a (W_out r ψ) = W_out r (fun i => U a (ψ i)) ∧
            U a (W_in r ψ) = W_in r (fun i => U a (ψ i))) ∧
          (∀ (η : ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ K₁) →
            B₁ η (W_out r ψ) = W_out r (fun i => B₁ η (ψ i)) ∧
            B₁ η (W_in r ψ) = W_in r (fun i => B₁ η (ψ i)) ∧
            B₂ η (W_out r ψ) = W_out r (fun i => B₂ η (ψ i)) ∧
            B₂ η (W_in r ψ) = W_in r (fun i => B₂ η (ψ i))) ∧
          -- G7.4: Cook-limit characterization for t → +∞ (W_out) and t → -∞ (W_in)
          (∀ (T_sh : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            (∀ a f x, T_sh a f x = f (x - a)) →
            let IsLetter : ℝ → ℝ → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → ℝ →
                ((ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop :=
              fun α β U_l lam fh c d lo hi =>
                (∀ f ∈ U_l, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) ∧
                m ≤ lam ∧ lam < 2 * m ∧
                ContDiff ℝ (⊤ : ℕ∞) fh ∧
                tsupport fh ⊆
                  {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
                    c.2.2 < k.2.2 ∧ k.2.2 < d.2.2} ∧
                (∀ k ∈ Set.Icc c d, 0 < k.2.2 ∧ α ^ 2 < mink k k ∧ mink k k < β ^ 2) ∧
                (∀ ψ, μ_spec ψ {k | k ∈ Set.Icc c d ∧ mass k ≠ lam} = 0) ∧
                (∀ k ∈ Set.Icc c d, ((velOf lam k).1, (velOf lam k).2, (1 : ℝ)) ∈ Set.Icc lo hi)
            let stringOf : ∀ (r : ℕ), (Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) →
                (Fin r → ℝ) → (Fin r → (ℝ × ℝ × ℝ) → ℂ) → ℝ → H :=
              fun r U_l lam_l fh_l t =>
                ∫ x : Fin r → ℝ × ℝ × ℝ,
                  (∏ i : Fin r, pkt (lam_l i) (fh_l i) t (x i)) •
                    Φ (List.ofFn (fun i : Fin r => (U_l i).map (T_sh (x i)))).flatten
                  ∂MeasureTheory.volume
            ∀ (r : ℕ) (α β : ℝ), 0 < α → α < m → α < β → β - α < m →
              ∀ (U_l : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ))
                (lam_l : Fin r → ℝ) (fh_l : Fin r → (ℝ × ℝ × ℝ) → ℂ)
                (c_l d_l lo_l hi_l : Fin r → ℝ × ℝ × ℝ),
                (∀ i, IsLetter α β (U_l i) (lam_l i) (fh_l i) (c_l i) (d_l i) (lo_l i) (hi_l i)) →
                (∀ i j_idx, i ≠ j_idx →
                  ∀ w ∈ Set.Icc (lo_l i) (hi_l i), ∀ w' ∈ Set.Icc (lo_l j_idx) (hi_l j_idx),
                    (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) →
                let bvec : Fin r → H := fun i =>
                  ∫ x : ℝ × ℝ × ℝ, pkt (lam_l i) (fh_l i) 0 x • Φ ((U_l i).map (T_sh x))
                    ∂MeasureTheory.volume
                Filter.Tendsto (stringOf r U_l lam_l fh_l) Filter.atTop (nhds (W_out r bvec)) ∧
                Filter.Tendsto (stringOf r U_l lam_l fh_l) Filter.atBot (nhds (W_in r bvec))) ∧
          -- G8: Symmetric Fock space over K₁ (existence of a model + unique intertwining isometries)
          (let K₁_sub : Submodule ℂ H :=
             LinearMap.range (E {k : ℝ × ℝ × ℝ | 0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m}).toLinearMap
           (∀ ψ : H, ψ ∈ K₁_sub ↔ ψ ∈ K₁) ∧
           (∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
              (e : ∀ r : ℕ, (Fin r → ↥K₁_sub) → F),
              closure (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : Fin r → ↥K₁_sub), v = e r ψ} : Set F) = Set.univ ∧
              ∀ (r s : ℕ) (ψ : Fin r → ↥K₁_sub) (φ : Fin s → ↥K₁_sub),
                @inner ℂ F _ (e r ψ) (e s φ) =
                  if h : r = s then
                    ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ (↥K₁_sub) _ (ψ i) (φ (h ▸ perm i))
                  else 0) ∧
           (∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
              (e : ∀ r : ℕ, (Fin r → ↥K₁_sub) → F),
              closure (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : Fin r → ↥K₁_sub), v = e r ψ} : Set F) = Set.univ →
              (∀ (r s : ℕ) (ψ : Fin r → ↥K₁_sub) (φ : Fin s → ↥K₁_sub),
                @inner ℂ F _ (e r ψ) (e s φ) =
                  if h : r = s then
                    ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ (↥K₁_sub) _ (ψ i) (φ (h ▸ perm i))
                  else 0) →
              (∃! Iso_out : F →ₗᵢ[ℂ] H,
                (∀ (r : ℕ) (ψ : Fin r → ↥K₁_sub), Iso_out (e r ψ) = W_out r (fun i => (ψ i).1)) ∧
                (∀ (U_F : F →L[ℂ] F) (U_H : H →L[ℂ] H) (u_1 : ↥K₁_sub → ↥K₁_sub),
                  (∀ (r : ℕ) (ψ : Fin r → ↥K₁_sub), U_F (e r ψ) = e r (fun i => u_1 (ψ i))) →
                  (∀ (r : ℕ) (ψ : Fin r → ↥K₁_sub), U_H (W_out r (fun i => (ψ i).1)) = W_out r (fun i => (u_1 (ψ i)).1)) →
                  ∀ v : F, U_H (Iso_out v) = Iso_out (U_F v))) ∧
              (∃! Iso_in : F →ₗᵢ[ℂ] H,
                (∀ (r : ℕ) (ψ : Fin r → ↥K₁_sub), Iso_in (e r ψ) = W_in r (fun i => (ψ i).1)) ∧
                (∀ (U_F : F →L[ℂ] F) (U_H : H →L[ℂ] H) (u_1 : ↥K₁_sub → ↥K₁_sub),
                  (∀ (r : ℕ) (ψ : Fin r → ↥K₁_sub), U_F (e r ψ) = e r (fun i => u_1 (ψ i))) →
                  (∀ (r : ℕ) (ψ : Fin r → ↥K₁_sub), U_H (W_in r (fun i => (ψ i).1)) = W_in r (fun i => (u_1 (ψ i)).1)) →
                  ∀ v : F, U_H (Iso_in v) = Iso_in (U_F v))))) ∧
          -- G9: Theorem 1.1(e) — Two-particle continuum on [2m, ∞) for both W_out and W_in
          (let W2_out : H → H → H := fun ψ φ => W_out 2 (fun i => if i = 0 then ψ else φ)
           let W2_in : H → H → H := fun ψ φ => W_in 2 (fun i => if i = 0 then ψ else φ)
           (∀ ψ ∈ K₁, ∀ φ ∈ K₁,
             μ_spec (W2_out ψ φ) {k | mass k < 2 * m} = 0 ∧
             μ_spec (W2_in ψ φ) {k | mass k < 2 * m} = 0) ∧
           (∀ ψ ∈ K_m, ∀ φ ∈ K_m,
             μ_spec (W2_out ψ φ) {k | mass k < 2 * m} = 0 ∧
             MeasureTheory.Measure.AbsolutelyContinuous
               (MeasureTheory.Measure.map mass (μ_spec (W2_out ψ φ))) MeasureTheory.volume ∧
             (∀ M : ℝ, μ_spec (W2_out ψ φ) {k | mass k = M} = 0) ∧
             μ_spec (W2_in ψ φ) {k | mass k < 2 * m} = 0 ∧
             MeasureTheory.Measure.AbsolutelyContinuous
               (MeasureTheory.Measure.map mass (μ_spec (W2_in ψ φ))) MeasureTheory.volume ∧
             (∀ M : ℝ, μ_spec (W2_in ψ φ) {k | mass k = M} = 0)) ∧
           (∀ u v : ℝ, u < v → (Set.Ioo u v ∩ Set.Ici (2 * m)).Nonempty →
             (∃ ψ ∈ K_m, ∃ φ ∈ K_m, 0 < μ_spec (W2_out ψ φ) {k | mass k ∈ Set.Ioo u v}) ∧
             (∃ ψ ∈ K_m, ∃ φ ∈ K_m, 0 < μ_spec (W2_in ψ φ) {k | mass k ∈ Set.Ioo u v})))) :=
  Proofs.main_results_all_10_from_cited_inputs_Froehlich_and_SNAG_proof reg seq Δ hΔ G_c G_β A

end IsingStableParticles
