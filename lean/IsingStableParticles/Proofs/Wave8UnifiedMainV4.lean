-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.BulkExterior
public import IsingStableParticles.Proofs.Wave6WickDescentAndResolvent
public import IsingStableParticles.Proofs.Wave7UnifiedMainV3
public import IsingStableParticles.Proofs.Wave8Group3ReindexAndHuangRatio
public import IsingStableParticles.Proofs.Wave8Group5SlabSumAndCompactTransfer
public import IsingStableParticles.Proofs.Wave8KLShellDisintegration
public import IsingStableParticles.Proofs.Wave8Lemma42ConcentricCubes
public import IsingStableParticles.Proofs.Wave8Lemma42SamplingAndIBPCook
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.MetricSpace.Basic

/-!
# Unified Main Theorem v4: Full Sections 1–5 Conditional Assembly

Chains all six discharge modules directly into `#103`
(`sec2_to_sec5_unified_main_theorem_v3_full_discharge_proof`), simultaneously discharging:
1. **Section 5.1 (`Wave8Group5SlabSumAndCompactTransfer`):** `hcompact_approx` and `hordered_wick`
 from `L⁴` compact-test approximation + `Real.smoothTransition` smooth slab partitions and
 linearity of a common field `Φ`.
2. **Section 4 (torus spectrum) (`Wave8TorusBoxGridGeometry` + `Wave8Group3ReindexAndHuangRatio`):** `hlocal_dlr`,
 `h_local_mid_small`, and `M_bd := c_hi / c_lo ≥ 1` from finite-cube reindexing and Huang
 Cor. 14.10 on finite free `4 R`-cubes.
3. **Section 4.2 + Section 5.2 (`Wave8Lemma42ConcentricCubes` + pointwise fixed-`w` bulk convergence):**
 `h_cyl_sampling` (all four real/imaginary cylinder-vs-bulk exponential error bounds and
 fixed-`w` uniform-in-`k` bulk approximation) via Lemma 4.2 on the concrete concentric cubes in
 `M₀ = torusBoxModel w w w (seq.R k)` together with finite intersection (`Finset.sup`) over all
 `(p, q)` pairs and both times `0, t`.
4. **Section 5.3 (`Wave8KLShellDisintegration` + `Wave8Lemma42SamplingAndIBPCook`):**
 `spinMeasure_integrable_one` and `spinCov_eq_kl` from polynomial temperedness and 3D Fourier–
 Laplace shell disintegration, `spinMeasure (Set.Iio m) = 0` from `massSpec_ge_m` and
 `spinMeasure_supported`, and construction of `linSpecMeasure` discharging
 `linSpecMeasure_finite`, `linSpecMeasure_pair_eq`, `linSpecMeasure_energy_ge_mass`, and
 `linSpecMeasure_mass_ac`.
5. **Section 5.4 (`Wave8Lemma42SamplingAndIBPCook` + `#95`):** `cook_deriv_bound`,
 `boostInterp_deriv_bound`, and `hgen_gram` directly from `N = 2` non-stationary-phase IBP
 and velocity-partition swap-Wick bounds.

All remaining physical realizations and explicit inputs (OS reconstruction, `BulkScalingSystem`,
`ExteriorComparisonSystem` family, finite-cube reference matches and Huang ratio, concentric-cube
boundary-mixture representations, pointwise fixed-`w` bulk convergence, spectral fibers,
polynomial temperedness & 3D/linear shell weights, and scattering commutator/IBP majorants)
remain explicit hypotheses.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open MeasureTheory Complex
open scoped BigOperators

theorem sec2_to_sec5_unified_main_theorem_v4_wave8_discharge_proof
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
      (∀ M : ℝ, (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) {M} = 0)) := by
  let m : ℝ := bulk.spectralLowerEdge bulk.centered
  -- Step 0: Positive mass gap `0 < m` from Theorem 2.1 (`bulk_scaling_limit_proof`)
  have hm : 0 < m := (bulk_scaling_limit_proof bulk).2.2.2.2.2.2.2.1
  -- Step 1 (Section 5.1): Discharge `hcompact_approx` and `hordered_wick`
  have hg5 := sec5_slab_partition_L4_cap_and_compact_transfer_discharge_proof
    bulk IsOSReconstructionOf IsGaussianWightman IsCompactTest hcompact_L4 hslab_proxy_and_wick
  have hcompact_approx := hg5.2.2.1
  have hordered_wick := hg5.2.2.2.1
  -- Step 2 (Section 4 (torus spectrum)): Discharge `M_bd = c_hi / c_lo ≥ 1`, `h_local_mid_small`, and `hlocal_dlr`
  have hg3 := sec4_finite_cube_reindexing_and_huang_ratio_discharge_proof
    m hm E hE_ν c_lo c_hi hc_lo hcle k_loc w_loc h_mid_reindex_and_huang h_square_reindex
  have hMbd : 1 ≤ c_hi / c_lo := hg3.2.2.1.1
  have h_local_mid_small := hg3.2.2.1.2
  have hlocal_dlr := hg3.2.2.2
  -- Step 3 (Section 4.2 + Section 5.2): Discharge `h_cyl_sampling` via Lemma 4.2 concentric cubes
  -- and pointwise fixed-`w` bulk convergence + finite intersection over `(p, q)` and times `0, t`
  have hm_half_pos : 0 < m / 2 := half_pos hm
  have hm_half_lt : m / 2 < m := half_lt_self hm
  have hg4 := (sec4_concentric_cubes_to_cylinder_bulk_compare_system_proof
    (E (m / 2) hm_half_pos hm_half_lt) (c_hi / c_lo) hMbd
    Obs normInf normInf_nonneg AdmissibleSpan expCyl expCube expBulk
    k_c42 w_c42 (h_local_concentric_dlr hm_half_pos hm_half_lt) h_obs_dlr).2
  obtain ⟨C_42, c_42, k1, w1, hC42, hc42, h42⟩ := hg4
  have h_cyl_sampling :
      ∀ (b : ℝ) (h1 : m ≤ b) (h2 : b < 2 * m),
        ∀ (y0 y a t ε : ℝ), b < y0 → y0 < y → y < 2 * m → 0 < a →
          b ^ 2 + 2 * a ^ 2 < y0 ^ 2 → 0 < t → 0 < ε →
          ∀ (n : ℕ), 1 ≤ n →
          ∀ (e : Fin n → (fiber b h1 h2).Fiber),
            (∀ lam p1 p2 : ℝ, m ≤ lam → lam ≤ b →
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
                          Real.exp (-c_cmp * (w : ℝ)) := by
    intro b h1 h2 y0 y a t ε hby0 hy0y hy2m ha hba ht hε n hn e hsqrt horth
    obtain ⟨B_obs, w_obs, hBobs, hdyad⟩ :=
      h_cyl_obs_rep_pointwise b h1 h2 y0 y a t ε hby0 hy0y hy2m ha hba ht hε n hn e hsqrt horth
    refine ⟨C_42, B_obs, c_42, max w_obs w1, hC42.le, hBobs, hc42, fun j hj => ?_⟩
    dsimp only
    intro hgrid
    let w : ℕ := 2 ^ j
    have hw : 1 ≤ w := Nat.one_le_two_pow
    have hw_obs : w_obs ≤ w := le_trans (le_max_left _ _) hj
    have hw1 : w1 ≤ w := le_trans (le_max_right _ _) hj
    obtain ⟨v_grid, aVec_grid, T_H, G0_re, G0_im, Gt_re, Gt_im,
      hv_orth, hTH, hv_diag, haVec_err, hconv_bulk, k_obs, hk_obs⟩ := hdyad j hw_obs hgrid
    -- Finite intersection over all `(p, q)` pairs and both times `0, t` at tolerance `exp(-c_42 * w) > 0`
    have htol_pos : 0 < Real.exp (-c_42 * (w : ℝ)) := Real.exp_pos _
    have hpair_N : ∀ pq : (Fin n × Fin (Nat.floor (a * (w : ℝ) / (4 * Real.pi))) ×
          Fin (Nat.floor (a * (w : ℝ) / (4 * Real.pi)))) ×
          (Fin n × Fin (Nat.floor (a * (w : ℝ) / (4 * Real.pi))) ×
          Fin (Nat.floor (a * (w : ℝ) / (4 * Real.pi)))),
        ∃ N_pq : ℕ, ∀ k : ℕ, N_pq ≤ k →
          ‖(⟨expBulk k (G0_re k pq.1 pq.2), expBulk k (G0_im k pq.1 pq.2)⟩ : ℂ) -
            @inner ℂ PhysSpace _ (aVec_grid pq.1) (aVec_grid pq.2)‖ ≤
            Real.exp (-c_42 * (w : ℝ)) ∧
          ‖(⟨expBulk k (Gt_re k pq.1 pq.2), expBulk k (Gt_im k pq.1 pq.2)⟩ : ℂ) -
            @inner ℂ PhysSpace _ (aVec_grid pq.1) (T_H (aVec_grid pq.2))‖ ≤
            Real.exp (-c_42 * (w : ℝ)) := by
      intro pq
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp (hconv_bulk pq.1 pq.2).1
        (Real.exp (-c_42 * (w : ℝ))) htol_pos
      obtain ⟨Nt, hNt⟩ := Metric.tendsto_atTop.mp (hconv_bulk pq.1 pq.2).2
        (Real.exp (-c_42 * (w : ℝ))) htol_pos
      refine ⟨max N0 Nt, fun k hk => ⟨?_, ?_⟩⟩
      · have h0 := hN0 k (le_trans (le_max_left _ _) hk)
        rw [dist_eq_norm] at h0
        exact h0.le
      · have ht' := hNt k (le_trans (le_max_right _ _) hk)
        rw [dist_eq_norm] at ht'
        exact ht'.le
    choose N_pq hN_pq using hpair_N
    let k_conv : ℕ := Finset.univ.sup N_pq
    refine ⟨v_grid, aVec_grid, T_H, hv_orth, hTH, hv_diag, haVec_err,
      max (max k_obs k1) k_conv, fun k hk => ?_⟩
    have hk_o : k_obs ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
    have hk_1 : k1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    have hk_c : k_conv ≤ k := le_trans (le_max_right _ _) hk
    let _ : NeZero (w * seq.R k) := prod_neZero_of_pos seq k w hw
    obtain ⟨L, F, hF_bd, hobs⟩ := hk_obs k hk_o
    refine ⟨L, F,
      fun p q => (⟨expBulk k (G0_re k p q), expBulk k (G0_im k p q)⟩ : ℂ),
      fun p q => (⟨expBulk k (Gt_re k p q), expBulk k (Gt_im k p q)⟩ : ℂ),
      hF_bd, fun p q => ?_⟩
    have ho := hobs p q
    have hbulk_err := hN_pq (p, q) k (le_trans (Finset.le_sup (Finset.mem_univ (p, q))) hk_c)
    have hmul_le : ∀ {G : Obs}, AdmissibleSpan w G → normInf G ≤ B_obs ^ 2 →
        |expCyl k w G - expBulk k G| ≤ C_42 * B_obs ^ 2 * Real.exp (-c_42 * (w : ℝ)) := by
      intro G hspan hnorm
      have h1 := (h42 k w hk_1 hw1 G hspan).1
      calc |expCyl k w G - expBulk k G|
          ≤ C_42 * Real.exp (-c_42 * (w : ℝ)) * normInf G := h1
        _ ≤ C_42 * Real.exp (-c_42 * (w : ℝ)) * B_obs ^ 2 :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = C_42 * B_obs ^ 2 * Real.exp (-c_42 * (w : ℝ)) := by ring
    refine ⟨?_, ?_, hbulk_err.1, ?_, ?_, hbulk_err.2⟩
    · rw [← ho.2.2.1]; exact hmul_le ho.1 ho.2.1
    · rw [← ho.2.2.2.2.2.1]; exact hmul_le ho.2.2.2.1 ho.2.2.2.2.1
    · rw [← ho.2.2.2.2.2.2.2.2.1]; exact hmul_le ho.2.2.2.2.2.2.1 ho.2.2.2.2.2.2.2.1
    · rw [← ho.2.2.2.2.2.2.2.2.2.2.2]; exact hmul_le ho.2.2.2.2.2.2.2.2.2.1 ho.2.2.2.2.2.2.2.2.2.2.1
  -- Step 4 (Section 5.3): Discharge `spinMeasure_integrable_one`, `spinCov_eq_kl`, and `linSpecMeasure`
  have hg7_kl := sec5_tempered_kl_shell_disintegration_and_3d_yukawa_bridge_proof.2.2.1
    m hm spinMeasure N_temp h_spin_temp spinCov3D spinCov h_spin_3d_disint h_spin_axis
  have spinMeasure_integrable_one :
      MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici m) spinMeasure := hg7_kl.1
  have spinCov_eq_kl : ∀ r : ℝ, 0 < r → spinCov r = kallenLehmannCov spinMeasure m r := hg7_kl.2.1
  have hbelow : spinMeasure (Set.Iio m) = 0 :=
    spinMeasure_supported (Set.Iio m) measurableSet_Iio
      (Set.disjoint_left.mpr fun lam hlt hmem => not_le_of_gt hlt (massSpec_ge_m lam hmem))
  let shellMap : ℝ × (ℝ × ℝ) → ℝ × ℝ :=
    fun x => (Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2), x.1)
  let linSpecMeasure : PhysSpace → MeasureTheory.Measure (ℝ × ℝ) := fun w =>
    MeasureTheory.Measure.map shellMap
      ((spinMeasure.prod MeasureTheory.volume).withDensity
        (fun x => ENNReal.ofReal (linShellWeight w x.1 x.2)))
  have hlin_all : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      MeasureTheory.IsFiniteMeasure (linSpecMeasure w) ∧
      (∀ᵐ p : ℝ × ℝ ∂(linSpecMeasure w), p.2 ≤ p.1) ∧
      MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map Prod.snd (linSpecMeasure w)) spinMeasure ∧
      (∀ t : ℝ, 0 ≤ t → bulk.pair t w w = ∫ p : ℝ × ℝ, Real.exp (-t * p.1) ∂(linSpecMeasure w)) := by
    intro w hwc hwl
    obtain ⟨hmeas, hnn, hint, hpair⟩ := h_linShell w hwc hwl
    have h7p := sec5_linear_energy_mass_marginal_ac_from_shell_weight_proof
      spinMeasure m hm hbelow spinMeasure_integrable_one (linShellWeight w) hmeas hnn hint
    exact ⟨h7p.1, h7p.2.1, h7p.2.2.1, fun t ht => (hpair t ht).trans (h7p.2.2.2 t ht).symm⟩
  -- Step 5 (Section 5.4): Discharge `cook_deriv_bound`, `boostInterp_deriv_bound`, and `hgen_gram`
  have hcook_deriv_bound : ∀ ψ : DenseSub, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ‖cookDeriv t ψ‖ ≤ C / (1 + t ^ 2) := by
    intro ψ
    obtain ⟨M0, K, a, b, φ, φ', h, hM0, hcomp, hab, hφd, hφne, hφc, hhc, hhd, hhbd, htail⟩ :=
      hcook_ibp ψ
    have hbd := sec5_ibp_and_swap_wick_to_haag_ruelle_scattering_proof.1
      (fun t => cookDeriv t ψ) M0 hM0 hcomp K a b hab φ φ' h hφd hφne hφc hhc hhd hhbd htail
    exact ⟨_, hbd.1, hbd.2⟩
  have hboost_deriv_bound : ∀ g ψ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖boostInterpDeriv g t s ψ‖ ≤ C / (1 + t ^ 2) := by
    intro g ψ
    obtain ⟨M0, M2_cap, hM0, hM2_cap, hs_rep⟩ := hboost_ibp g ψ
    refine ⟨2 * max M0 M2_cap, by positivity, fun t s hs => ?_⟩
    obtain ⟨hcomp, K, a, b, φ, φ', h, hab, hφd, hφne, hφc, hhc, hhd, hhbd, hM2_le, htail⟩ :=
      hs_rep s hs
    have hbd := (sec5_ibp_and_swap_wick_to_haag_ruelle_scattering_proof.1
      (fun t => boostInterpDeriv g t s ψ) M0 hM0 hcomp K a b hab φ φ' h
      hφd hφne hφc hhc hhd hhbd htail).2 t
    have hmax_le : 2 * max M0 (∑ j : Fin K, ∫ k in a j..b j, ‖h j (Fin.last 2) k‖) ≤
        2 * max M0 M2_cap := by
      have : max M0 (∑ j : Fin K, ∫ k in a j..b j, ‖h j (Fin.last 2) k‖) ≤ max M0 M2_cap :=
        max_le_max_left M0 hM2_le
      linarith
    exact le_trans hbd (div_le_div_of_nonneg_right hmax_le (by positivity))
  have hgen_gram : ∀ i j : ι,
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atBot
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))) ∧
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atTop
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))) := by
    intro i j
    by_cases hdeg : deg i = deg j
    · obtain ⟨P, ψ_v, φ_v, ψ_p, φ_p, B_term, C_term, K, η, hK, hη_nn, hη_bot, hη_top,
        hinner_eq, hψ_sum, hφ_sum, hBi, hCj, hmatch⟩ := (hgen_wick i j).1 hdeg
      have hbd := sec5_two_letter_swap_orthogonality_and_quotient_descent_proof.2.1
        ψ_v φ_v ψ_p φ_p hψ_sum hφ_sum B_term C_term K η hK hη_nn hmatch
      let C_fac : ℝ := (P : ℝ) ^ (2 * deg i) *
        (2 * (deg i : ℝ) + ((deg i * (deg i - 1) / 2 : ℕ) : ℝ) +
          2 * (deg i : ℝ) ^ 2 * K ^ deg i)
      have hconv : ∀ (l : Filter ℝ), Filter.Tendsto η l (nhds 0) →
          Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) l
            (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))) := by
        intro l hηl
        rw [hinner_eq, tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_)
          (by simpa using hηl.const_mul C_fac)
        rw [hBi t, hCj t]
        exact hbd t
      exact ⟨hconv Filter.atBot hη_bot, hconv Filter.atTop hη_top⟩
    · obtain ⟨hzero, P, B_term, C_term, η, hη_bot, hη_top, hBi, hCj, hterm⟩ :=
        (hgen_wick i j).2 hdeg
      have h95_3 := sec5_two_letter_swap_orthogonality_and_quotient_descent_proof.2.2.1
        B_term C_term η hterm
      rw [hzero]
      have hrew : (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) =
          fun t => @inner ℂ PhysSpace _ (∑ α : Fin (deg i) → Fin P, B_term t α)
            (∑ β : Fin (deg j) → Fin P, C_term t β) := funext fun t => by rw [hBi t, hCj t]
      rw [hrew]
      exact ⟨h95_3.2 Filter.atBot hη_bot, h95_3.2 Filter.atTop hη_top⟩
  -- Step 6: Invoke `#103` (`sec2_to_sec5_unified_main_theorem_v3_full_discharge_proof`)
  exact sec2_to_sec5_unified_main_theorem_v3_full_discharge_proof
    bulk smulTest schwartzSemi C_semi C_mean hC_semi hC_mean hsemi_nn hproxy_nn hproxy_homog
    hproxy_le hprob_real IsOSReconstructionOf IsGaussianWightman os_reconstruction
    IsCompactTest hcompact_approx hordered_wick E hE_ν spec perron perronVec isConcrete
    hlocal_dlr (c_hi / c_lo) hMbd k_loc w_loc h_local_mid_small
    massSpec multiplicity massSpec_ge_m multiplicity_pos fiber fiber_m fiber_b fiber_spec
    fiber_mult h_cyl_sampling spinCov spinMeasure spinCov_eq_kl spinMeasure_supported
    spinMeasure_integrable_one linSpecMeasure
    (fun w hwc hwl => (hlin_all w hwc hwl).1)
    (fun w hwc hwl => (hlin_all w hwc hwl).2.2.2)
    (fun w hwc hwl => (hlin_all w hwc hwl).2.1)
    (fun w hwc hwl => (hlin_all w hwc hwl).2.2.1)
    embed embed_dense embed_norm VacOneSpace vacOne_nonempty natFull poincare_nonempty
    U_dense U_fock_act U_phys_act embed_U cook cookDeriv cook_hasDerivAt hcook_deriv_bound
    gen hgen_span hgen_gram IsVacOrOneDense cook_nat_vac_one vacOne_in_closure
    boostInterp boostInterpDeriv boostInterp_zero boostInterp_one boostInterp_hasDerivAt
    hboost_deriv_bound w_scat hw_cont hw_nn hw_pos

end IsingStableParticles.Proofs
