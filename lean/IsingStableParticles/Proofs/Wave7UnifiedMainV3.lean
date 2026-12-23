-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.Wave6LocalDiagSamplingAndMainV2
public import IsingStableParticles.Proofs.Wave7SamplingAndGaussianBridge

/-!
# Sections 1–5 conditional bridge (`#103`)

Derives all conclusions of `#93` (`sec2_to_sec5_unified_main_theorem_v2_no_lower_edge_or_diag`)
after additionally replacing BOTH remaining high-level Section 5 interface assumptions:
1. **`AllShellsSystem.cylinder_sampling_approx`** — discharged directly via `#92`
 (`sec5_stationary_chain_sampling_columns_and_centered_grid_proof`) from `L`-step bounded
 complex cylinder observables `F` on the centered `n d²`-index subset of
 `(π/a) ℤ² ∩ [-w/8, w/8]²` (the full intersection has `d + 1` per coordinate for even `d`) with real/imaginary cylinder comparison and fixed-`w` bulk-to-continuum error.
2. **`MainTheoremSystem.gaussian_transfer`** — discharged directly via `#98`
 (`sec5_ordered_wick_to_non_gaussian_wightman_bridge_proof`) from compact-test 1st–4th moment
 approximation and separated-slab ordered Wick approximations on probability spaces.

Together with `#93`'s 10 discharged fields (`markov_ratio_at_lw`,
`cylinder_patch_revelation_bayes`, `schwinger_holder_bound`, `schwinger_perm_symm`,
`spinMeasure_atom_ne_top`, `cook_norm_neg`, `cook_norm_pos`, `twoParticleMom_ac`,
`twoParticleMom_pos_open`, `m_is_lower_edge`), this theorem discharges **12** interface record
fields simultaneously (along with `0 < m` and both gap equalities), proving all 5 parts of
Theorem 1.1(a)–(e) (including two-particle pushforward AC), Theorem 4.1, and `#77` exact residue
& logarithmic mass-gap recovery.
Remaining physical realizations and explicit inputs (OS reconstruction, exterior family, local
square/midpoint/small-cube DLR controls, centered-grid observable/bulk error inputs, compact-test
and separated-slab ordered Wick inputs, spectral fibers, spin representation, actions,
derivatives, generators, and Gram limits) remain hypotheses of this theorem.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

theorem sec2_to_sec5_unified_main_theorem_v3_full_discharge_proof
    {reg : Regime} {seq : RegimeSequence reg}
    {DenseSub FockSpace PhysSpace Poincare ι : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    -- Section 2 & 5.1: BulkScalingSystem + probability realization + OS reconstruction + ordered Wick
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
    -- Compact-test approximation & separated-slab ordered Wick (discharging `gaussian_transfer`)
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
    -- Section 3 & 4: ExteriorComparisonSystem family + concrete torus spectra + local DLR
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
    -- Local unpinned midpoint & small-cube DLR inputs (discharging `hfinite_box_4_2` via `#91`)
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
    -- Section 5.2: Spectral fibers & centered-grid observable/bulk error inputs (discharging `cylinder_sampling_approx`)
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
    -- Section 5.3: Källén–Lehmann spin covariance & joint energy–mass spectral measure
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
    -- Section 5.4: Cook + boost interpolation + generator Gram + weighted mass-shell measure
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
    -- Proved `m_is_lower_edge` directly exposed
    (∀ h : ℝ, 0 < h → ∃ lam ∈ massSpec, lam < m + h) ∧
    -- Theorem 1.1(a)
    ((∃ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        (∀ f : bulk.Test,
          Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) ∧
        IsOSReconstructionOf W X ∧ ¬ IsGaussianWightman W) ∧
      (∀ v : PhysSpace,
        (∀ t : ℝ, 0 ≤ t → bulk.pair t v v = bulk.pair 0 v v) →
        bulk.pair 0 (bulk.centeredPart v) (bulk.centeredPart v) = 0) ∧
      0 < m ∧ (∃ Λ : ℝ, 0 < Λ ∧ m ≤ Λ)) ∧
    -- Theorem 4.1
    (∀ y : ℝ, 0 < y → y < 2 * m →
      ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
        ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
          ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
            C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
    -- Theorem 1.1(b)
    ((∀ b : ℝ, b < 2 * m →
        FiniteShellsUpTo massSpec multiplicity m b ∧
        (∀ lam ∈ massSpec ∩ Set.Icc m b,
          IsolatedInMassSpec massSpec lam ∧ 0 < multiplicity lam ∧ multiplicity lam < ⊤)) ∧
      IsolatedInMassSpec massSpec m ∧ 0 < multiplicity m ∧ multiplicity m < ⊤) ∧
    -- Theorem 1.1(c) + `#77`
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
    -- Theorem 1.1(d)
    (∃ W_in W_out : FockSpace →ₗᵢ[ℂ] PhysSpace,
      (∀ ψ : DenseSub,
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atBot (nhds (W_in (embed ψ))) ∧
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atTop (nhds (W_out (embed ψ)))) ∧
      (∀ x ∈ VacOneSpace, W_in x = natFull x ∧ W_out x = natFull x) ∧
      (∀ g : Poincare, ∀ x : FockSpace,
        U_phys_act g (W_in x) = W_in (U_fock_act g x) ∧
        U_phys_act g (W_out x) = W_out (U_fock_act g x))) ∧
    -- Theorem 1.1(e) + AC
    (MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) MeasureTheory.volume ∧
      measureSupport (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) = Set.Ici (2 * m) ∧
      (∀ M : ℝ, (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) {M} = 0)) := by
  -- Step 1: Discharge `gaussian_transfer` directly via `#98`!
  have hgaussian_transfer :
      ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → IsGaussianWightman W →
        ∀ f : bulk.Test, bulk.fourthCumulantLaw X f = 0 :=
    (sec5_ordered_wick_to_non_gaussian_wightman_bridge_proof
      bulk IsOSReconstructionOf IsGaussianWightman IsCompactTest hcompact_approx hordered_wick).1
  -- Step 2: Discharge `cylinder_sampling_approx` directly via `#92`!
  have hcylinder_sampling_approx :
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
                          C_n * Real.exp (-c_cmp * (w : ℝ)) := by
    intro b h1 h2 y0 y a t ε hby0 hy0y hy2m ha hba ht hε n hn e hsqrt horth
    obtain ⟨C_cmp, B_obs, c_cmp, w_s, hCcmp, hBobs, hccmp, hdyad⟩ :=
      h_cyl_sampling b h1 h2 y0 y a t ε hby0 hy0y hy2m ha hba ht hε n hn e hsqrt horth
    refine ⟨2 * C_cmp * B_obs ^ 2 + 1, c_cmp, w_s, by positivity, hccmp, fun j hj => ?_⟩
    set w := 2 ^ j
    have hw : 1 ≤ w := Nat.one_le_two_pow
    set d := Nat.floor (a * (w : ℝ) / (4 * Real.pi))
    have hgrid := sec5_stationary_chain_sampling_columns_and_centered_grid_proof.2.2.1 a ha n w
    obtain ⟨v_grid, aVec_grid, T_H, hv_orth, hTH, hv_diag, haVec_err, k_s, hk_s⟩ :=
      hdyad j hj hgrid.2
    let eqIdx : Fin (n * d ^ 2) ≃ (Fin n × Fin d × Fin d) :=
      (finCongr hgrid.1.symm).trans (Fintype.equivFin (Fin n × Fin d × Fin d)).symm
    refine ⟨fun p => v_grid (eqIdx p), fun p => aVec_grid (eqIdx p), T_H,
      fun p q => by simpa [eqIdx.injective.eq_iff] using hv_orth (eqIdx p) (eqIdx q),
      hTH, fun p => hv_diag (eqIdx p), fun p => haVec_err (eqIdx p), k_s, fun k hk => ?_⟩
    let _ : NeZero (w * seq.R k) := prod_neZero_of_pos seq k w hw
    obtain ⟨L, F, z_bulk_0, z_bulk_t, _, herr⟩ := hk_s k hk
    let P := markovKernelOfPerron
      (torusTransferMatrix w w (seq.R k) (seq.β k) (seq.h k))
      (perron k w w hw hw) (perronVec k w w hw hw)
    let f : Fin (n * d ^ 2) → SpinConfig (TorusRow w w (seq.R k)) → ℂ := fun p s0 =>
      ∑ path : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
        if path 0 = s0 then
          ((∏ r : Fin L, P (path r.castSucc) (path r.succ) : ℝ) : ℂ) * F (eqIdx p) path
        else 0
    have hcols := sec5_stationary_chain_sampling_columns_and_centered_grid_proof.1
      w w (seq.R k) hw hw (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k)
      (spec k w w hw hw) (perron k w w hw hw) (perronVec k w w hw hw)
      (isConcrete k w w hw hw) f
    obtain ⟨a_R, haR_h, haR_0, haR_t⟩ := hcols
    have hred := sec5_stationary_chain_sampling_columns_and_centered_grid_proof.2.1
      w w (seq.R k) hw hw (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k)
      (spec k w w hw hw) (perron k w w hw hw) (perronVec k w w hw hw)
      (isConcrete k w w hw hw) (fun p => F (eqIdx p))
    refine ⟨a_R, fun p q => ?_⟩
    have hpq := herr (eqIdx p) (eqIdx q)
    have h0_eq : (∑ r : Fin (Fintype.card (SpinConfig (TorusRow w w (seq.R k)))),
          star (a_R p r) * a_R q r) =
        ∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
        ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
          ((stationaryLawOfPerron (perronVec k w w hw hw) (pathL 0) *
            (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
            (P ^ 0) (pathL (Fin.last L)) (pathR 0) *
            (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
          star (F (eqIdx p) (fun m => pathL m.rev)) * F (eqIdx q) pathR := by
      have h1 := haR_h 0 p q
      simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero,
        Complex.ofReal_one, mul_one] at h1
      rw [← h1, ← hred 0 p q]
    have ht_eq : (∑ r : Fin (Fintype.card (SpinConfig (TorusRow w w (seq.R k)))),
          star (a_R p r) *
            ((Real.exp (-(((Nat.floor ((seq.R k : ℝ) * t) : ℕ) : ℝ) / (seq.R k : ℝ)) *
              (spec k w w hw hw).E r) : ℝ) : ℂ) * a_R q r) =
        ∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
        ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
          ((stationaryLawOfPerron (perronVec k w w hw hw) (pathL 0) *
            (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
            (P ^ Nat.floor ((seq.R k : ℝ) * t)) (pathL (Fin.last L)) (pathR 0) *
            (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
          star (F (eqIdx p) (fun m => pathL m.rev)) * F (eqIdx q) pathR := by
      rw [← haR_t t p q, ← hred (Nat.floor ((seq.R k : ℝ) * t)) p q]
    constructor
    · rw [h0_eq]
      exact sec5_stationary_chain_sampling_columns_and_centered_grid_proof.2.2.2
        C_cmp B_obs c_cmp (w : ℝ) _ (z_bulk_0 (eqIdx p) (eqIdx q))
        (@inner ℂ PhysSpace _ (aVec_grid (eqIdx p)) (aVec_grid (eqIdx q)))
        hCcmp hBobs hpq.1 hpq.2.1 hpq.2.2.1
    · rw [ht_eq]
      exact sec5_stationary_chain_sampling_columns_and_centered_grid_proof.2.2.2
        C_cmp B_obs c_cmp (w : ℝ) _ (z_bulk_t (eqIdx p) (eqIdx q))
        (@inner ℂ PhysSpace _ (aVec_grid (eqIdx p)) (T_H (aVec_grid (eqIdx q))))
        hCcmp hBobs hpq.2.2.2.1 hpq.2.2.2.2.1 hpq.2.2.2.2.2
  -- Step 3: Invoke `#93` (`sec2_to_sec5_unified_main_theorem_v2_no_lower_edge_or_diag_proof`)!
  exact sec2_to_sec5_unified_main_theorem_v2_no_lower_edge_or_diag_proof
    bulk smulTest schwartzSemi C_semi C_mean hC_semi hC_mean hsemi_nn hproxy_nn hproxy_homog
    hproxy_le hprob_real IsOSReconstructionOf IsGaussianWightman os_reconstruction
    hgaussian_transfer E hE_ν spec perron perronVec isConcrete hlocal_dlr M_bd hMbd k_loc w_loc
    h_local_mid_small massSpec multiplicity massSpec_ge_m multiplicity_pos fiber fiber_m fiber_b
    fiber_spec fiber_mult hcylinder_sampling_approx spinCov spinMeasure spinCov_eq_kl
    spinMeasure_supported spinMeasure_integrable_one linSpecMeasure linSpecMeasure_finite
    linSpecMeasure_pair_eq linSpecMeasure_energy_ge_mass linSpecMeasure_mass_ac embed embed_dense
    embed_norm VacOneSpace vacOne_nonempty natFull poincare_nonempty U_dense U_fock_act U_phys_act
    embed_U cook cookDeriv cook_hasDerivAt cook_deriv_bound gen hgen_span hgen_gram
    IsVacOrOneDense cook_nat_vac_one vacOne_in_closure boostInterp boostInterpDeriv
    boostInterp_zero boostInterp_one boostInterp_hasDerivAt boostInterp_deriv_bound w_scat
    hw_cont hw_nn hw_pos

end IsingStableParticles.Proofs
