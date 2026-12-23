-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Proofs.BulkExteriorCore
public import IsingStableParticles.Proofs.SpectralScatteringCore
public import IsingStableParticles.Proofs.SpectralApplication
public import IsingStableParticles.Proofs.SpectralScattering

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### #78: Lorentz-Invariant Two-Particle Momentum Measure Discharge -/

/-- Concrete weighted product of two-particle mass-shell densities
`w(p₁, p₂) / (4 ω_m(p₁) ω_m(p₂))` on `(ℝ × ℝ) × (ℝ × ℝ)` (Section 5.4). -/
private noncomputable def lorentzTwoParticleDensity (m : ℝ)
    (w : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  w q / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
    Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))

private lemma continuous_lorentzTwoParticleDensity (m : ℝ) (hm : 0 < m)
    (w : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) (hw_cont : Continuous w) :
    Continuous (lorentzTwoParticleDensity m w) := by
  unfold lorentzTwoParticleDensity
  have h1 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2)) :=
    Real.continuous_sqrt.comp
      (((continuous_const.add ((continuous_fst.comp continuous_fst).pow 2)).add
        ((continuous_snd.comp continuous_fst).pow 2)))
  have h2 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) :=
    Real.continuous_sqrt.comp
      (((continuous_const.add ((continuous_fst.comp continuous_snd).pow 2)).add
        ((continuous_snd.comp continuous_snd).pow 2)))
  refine hw_cont.div ((continuous_const.mul h1).mul h2) fun q => ?_
  have hpos1 : 0 < Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hpos2 : 0 < Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  positivity

private lemma continuous_twoParticleInvMass_w4 (m : ℝ) :
    Continuous (twoParticleInvMass m) := by
  have heq : twoParticleInvMass m = fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      Real.sqrt ((Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) +
        Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) ^ 2 -
        (q.1.1 + q.2.1) ^ 2 - (q.1.2 + q.2.2) ^ 2) := by
    funext q
    unfold twoParticleInvMass MinkowskiVec.onShell MinkowskiVec.add MinkowskiVec.normSq
      MinkowskiVec.dot
    congr 1; ring
  rw [heq]
  have h1 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2)) :=
    Real.continuous_sqrt.comp
      (((continuous_const.add ((continuous_fst.comp continuous_fst).pow 2)).add
        ((continuous_snd.comp continuous_fst).pow 2)))
  have h2 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) :=
    Real.continuous_sqrt.comp
      (((continuous_const.add ((continuous_fst.comp continuous_snd).pow 2)).add
        ((continuous_snd.comp continuous_snd).pow 2)))
  have hpx : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 + q.2.1) :=
    (continuous_fst.comp continuous_fst).add (continuous_fst.comp continuous_snd)
  have hpy : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2 + q.2.2) :=
    (continuous_snd.comp continuous_fst).add (continuous_snd.comp continuous_snd)
  exact Real.continuous_sqrt.comp ((((h1.add h2).pow 2).sub (hpx.pow 2)).sub (hpy.pow 2))

private lemma twoParticleInvMass_ge_two_m_w4 (m : ℝ) (hm : 0 < m) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    2 * m ≤ twoParticleInvMass m q := by
  have hsupp := (two_particle_mass_support m hm).1
  let k1 : MinkowskiVec := ⟨Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2), q.1.1, q.1.2⟩
  let k2 : MinkowskiVec := ⟨Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2), q.2.1, q.2.2⟩
  have hk1 : k1.OnMassShell m := by
    refine ⟨Real.sqrt_pos.mpr (by positivity), ?_⟩
    dsimp [MinkowskiVec.normSq, MinkowskiVec.dot, k1]
    rw [← sq, Real.sq_sqrt (by positivity)]; ring
  have hk2 : k2.OnMassShell m := by
    refine ⟨Real.sqrt_pos.mpr (by positivity), ?_⟩
    dsimp [MinkowskiVec.normSq, MinkowskiVec.dot, k2]
    rw [← sq, Real.sq_sqrt (by positivity)]; ring
  have hge := hsupp k1 k2 hk1 hk2
  have heq : Real.sqrt (k1.add k2).normSq = twoParticleInvMass m q := by
    dsimp [MinkowskiVec.add, MinkowskiVec.normSq, MinkowskiVec.dot,
      twoParticleInvMass, MinkowskiVec.onShell, k1, k2]
  rwa [heq] at hge

/-- Section 5.4 (`#78`): Concrete weighted product of two-particle mass-shell measures discharge.
For `m > 0` and any continuous nonnegative weight `w : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ` strictly positive
on distinct-velocity pairs `q.1 ≠ q.2`, the concrete measure
`μ₂ = volume.withDensity (fun q => ENNReal.ofReal (w q / (4 ω_m(q.1) ω_m(q.2))))` satisfies
(physical identification, boost invariance of `w`, and bosonic symmetrization are not part of this theorem):
1. `μ₂ ≪ volume` (`HaagRuelleSystem.twoParticleMom_ac`);
2. `0 < μ₂ V` for every open `V` containing a distinct-velocity pair `q ∈ V` with `q.1 ≠ q.2`
 (`HaagRuelleSystem.twoParticleMom_pos_open`);
3. Its invariant-mass pushforward `ν = Measure.map (twoParticleInvMass m) μ₂` satisfies
 `ν ≪ volume` (`P1360–1363`, strictly stronger than atomlessness), is atomless (`∀ M, ν {M} = 0`),
 vanishes on `(-∞, 2m)`, is strictly positive on every open interval meeting `[2m, ∞)`, and has
 exact topological support `measureSupport ν = Set.Ici (2 * m)`. -/
theorem sec5_lorentz_two_particle_measure_discharge_proof (m : ℝ) (hm : 0 < m)
    (w : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
    (hw_cont : Continuous w) (_hw_nn : ∀ q, 0 ≤ w q) (hw_pos : ∀ q, q.1 ≠ q.2 → 0 < w q) :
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
    measureSupport ν = Set.Ici (2 * m) := by
  intro μ₂ ν
  have hac : MeasureTheory.Measure.AbsolutelyContinuous μ₂ MeasureTheory.volume :=
    MeasureTheory.withDensity_absolutelyContinuous _ _
  have hρ_cont : Continuous (lorentzTwoParticleDensity m w) :=
    continuous_lorentzTwoParticleDensity m hm w hw_cont
  have hpos_open : ∀ V : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsOpen V → (∃ q ∈ V, q.1 ≠ q.2) → 0 < μ₂ V := by
    intro V hV_open ⟨q0, hq0V, hq0_ne⟩
    have hρ0_pos : 0 < lorentzTwoParticleDensity m w q0 := by
      unfold lorentzTwoParticleDensity
      have h1 : 0 < Real.sqrt (m ^ 2 + q0.1.1 ^ 2 + q0.1.2 ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have h2 : 0 < Real.sqrt (m ^ 2 + q0.2.1 ^ 2 + q0.2.2 ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      exact div_pos (hw_pos q0 hq0_ne) (by positivity)
    set c : ℝ := lorentzTwoParticleDensity m w q0 / 2 with hc_def
    have hc_pos : 0 < c := half_pos hρ0_pos
    let U : Set ((ℝ × ℝ) × (ℝ × ℝ)) := V ∩ (lorentzTwoParticleDensity m w) ⁻¹' (Set.Ioi c)
    have hU_open : IsOpen U := hV_open.inter (isOpen_Ioi.preimage hρ_cont)
    have hq0U : q0 ∈ U := ⟨hq0V, by change c < lorentzTwoParticleDensity m w q0; rw [hc_def]; linarith⟩
    have hU_vol_pos : 0 < (MeasureTheory.volume : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ))) U :=
      hU_open.measure_pos MeasureTheory.volume ⟨q0, hq0U⟩
    have hle_U : ENNReal.ofReal c * MeasureTheory.volume U ≤ μ₂ U := by
      dsimp [μ₂]
      rw [MeasureTheory.withDensity_apply _ hU_open.measurableSet]
      have hconst : ENNReal.ofReal c * MeasureTheory.volume U =
          ∫⁻ _ in U, ENNReal.ofReal c ∂MeasureTheory.volume := by
        rw [MeasureTheory.setLIntegral_const]
      rw [hconst]
      refine MeasureTheory.setLIntegral_mono' hU_open.measurableSet fun x hx => ?_
      exact ENNReal.ofReal_le_ofReal (le_of_lt hx.2)
    have hprod_pos : (0 : ENNReal) < ENNReal.ofReal c * MeasureTheory.volume U :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hU_vol_pos.ne'
    have hU_le_V : μ₂ U ≤ μ₂ V := MeasureTheory.measure_mono Set.inter_subset_left
    exact lt_of_lt_of_le (lt_of_lt_of_le hprod_pos hle_U) hU_le_V
  have hν_ac : MeasureTheory.Measure.AbsolutelyContinuous ν MeasureTheory.volume :=
    sec5_two_particle_mass_pushforward_ac m hm μ₂ hac
  have hν_atomless : ∀ M : ℝ, ν {M} = 0 := fun M => hν_ac (MeasureTheory.measure_singleton M)
  have hΦ_cont : Continuous (twoParticleInvMass m) := continuous_twoParticleInvMass_w4 m
  have hΦ_meas : Measurable (twoParticleInvMass m) := hΦ_cont.measurable
  have hν_below : ν (Set.Iio (2 * m)) = 0 := by
    dsimp [ν]
    rw [MeasureTheory.Measure.map_apply hΦ_meas measurableSet_Iio]
    have hempty : (twoParticleInvMass m) ⁻¹' Set.Iio (2 * m) = ∅ := by
      ext q; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
      exact twoParticleInvMass_ge_two_m_w4 m hm q
    rw [hempty, MeasureTheory.measure_empty]
  have hν_pos_Ioo : ∀ M : ℝ, 2 * m ≤ M → ∀ ε : ℝ, 0 < ε → 0 < ν (Set.Ioo (M - ε) (M + ε)) := by
    intro M hM ε hε
    set M' : ℝ := M + ε / 2 with hM'_def
    have hM'_gt : 2 * m < M' := by rw [hM'_def]; linarith
    obtain ⟨p1, p2, hΦeq, hne_imp⟩ := (two_particle_mass_support m hm).2 M' (le_of_lt hM'_gt)
    have hp_ne : p1 ≠ p2 := hne_imp hM'_gt
    let V := (twoParticleInvMass m) ⁻¹' Set.Ioo (M - ε) (M + ε)
    have hV_open : IsOpen V := isOpen_Ioo.preimage hΦ_cont
    have hp_mem : (p1, p2) ∈ V := by
      change twoParticleInvMass m (p1, p2) ∈ Set.Ioo (M - ε) (M + ε)
      rw [hΦeq, hM'_def]; exact ⟨by linarith, by linarith⟩
    dsimp [ν]
    rw [MeasureTheory.Measure.map_apply hΦ_meas measurableSet_Ioo]
    exact hpos_open V hV_open ⟨(p1, p2), hp_mem, hp_ne⟩
  have hsupp : measureSupport ν = Set.Ici (2 * m) := by
    ext M
    simp only [measureSupport, Set.mem_Ici]
    constructor
    · intro hsup
      by_contra hlt; push Not at hlt
      have hpos := hsup (Set.Iio (2 * m)) isOpen_Iio hlt
      rw [hν_below] at hpos
      exact lt_irrefl _ hpos
    · intro hM U hU hMU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU M hMU
      have hsub : Set.Ioo (M - ε) (M + ε) ⊆ U := by
        intro x hx
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact lt_of_lt_of_le (hν_pos_Ioo M hM ε hε) (MeasureTheory.measure_mono hsub)
  exact ⟨hac, hpos_open, hν_ac, hν_atomless, hν_below, hν_pos_Ioo, hsupp⟩

/-! ### #79: Cook + IBP + Lorentz Weight -> Proposition 5.4 Conditional Bridge -/

private lemma dense_gram_norm_tendsto {H F : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {m : ℕ} (c : Fin m → ℂ) (u : Fin m → ℝ → H) (v : Fin m → F) (l : Filter ℝ)
    (hgram : ∀ a b : Fin m, Filter.Tendsto (fun t => @inner ℂ H _ (u a t) (u b t)) l
      (nhds (@inner ℂ F _ (v a) (v b)))) :
    Filter.Tendsto (fun t => ‖∑ a : Fin m, c a • u a t‖) l (nhds ‖∑ a : Fin m, c a • v a‖) := by
  have hsq_u : ∀ t : ℝ, ‖∑ a : Fin m, c a • u a t‖ ^ 2 =
      (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ H _ (u a t) (u b t)).re := by
    intro t
    have h1 : ((‖∑ a : Fin m, c a • u a t‖ ^ 2 : ℝ) : ℂ) =
        @inner ℂ H _ (∑ a : Fin m, c a • u a t) (∑ b : Fin m, c b • u b t) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    rw [sum_inner] at h1
    have h2 : (∑ a : Fin m, @inner ℂ H _ (c a • u a t) (∑ b : Fin m, c b • u b t)) =
        ∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ H _ (u a t) (u b t) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_smul_left, inner_smul_right]; simp only [Complex.star_def]; ring
    rw [h2] at h1
    simpa only [Complex.ofReal_re] using congrArg Complex.re h1
  have hsq_v : ‖∑ a : Fin m, c a • v a‖ ^ 2 =
      (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ F _ (v a) (v b)).re := by
    have h1 : ((‖∑ a : Fin m, c a • v a‖ ^ 2 : ℝ) : ℂ) =
        @inner ℂ F _ (∑ a : Fin m, c a • v a) (∑ b : Fin m, c b • v b) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    rw [sum_inner] at h1
    have h2 : (∑ a : Fin m, @inner ℂ F _ (c a • v a) (∑ b : Fin m, c b • v b)) =
        ∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ F _ (v a) (v b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_smul_left, inner_smul_right]; simp only [Complex.star_def]; ring
    rw [h2] at h1
    simpa only [Complex.ofReal_re] using congrArg Complex.re h1
  have hsum_lim : Filter.Tendsto
      (fun t => ∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ H _ (u a t) (u b t)) l
      (nhds (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ F _ (v a) (v b))) :=
    tendsto_finsetSum Finset.univ fun a _ =>
      tendsto_finsetSum Finset.univ fun b _ =>
        (hgram a b).const_mul (star (c a) * c b)
  have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
  have hrt_lim := Real.continuous_sqrt.continuousAt.tendsto.comp hre_lim
  rw [← hsq_v, Real.sqrt_sq (norm_nonneg _)] at hrt_lim
  refine hrt_lim.congr fun t => ?_
  change Real.sqrt ((∑ a : Fin m, ∑ b : Fin m,
    star (c a) * c b * @inner ℂ H _ (u a t) (u b t)).re) = ‖∑ a : Fin m, c a • u a t‖
  rw [← hsq_u t, Real.sqrt_sq (norm_nonneg _)]

/-- Section 5.4 (`#79`, Proposition 5.4 conditional bridge):
given dense-subspace/Poincaré data, supplied `O((1 + t²)^{-1})` Cook & boost-interpolation
derivative bounds (no IBP is invoked inside this proof), a fixed generating family `gen : ι → DenseSub`
spanning `DenseSub` by finite `ℂ`-linear combinations with pairwise Gram convergence
`⟨cook t (gen i), cook t (gen j)⟩ → ⟨embed (gen i), embed (gen j)⟩` on generator pairs only at
`t → ±∞` (deriving `HaagRuelleSystem.cook_norm_neg` & `cook_norm_pos` on ALL of `DenseSub` by
linearity of `cook t` and `embed`!), and a concrete weighted product of mass-shell measures `w`
(discharging `twoParticleMom_ac` & `twoParticleMom_pos_open` via `#78`), constructs a concrete
`HaagRuelleSystem` and invokes `haag_ruelle_scattering_proof` to obtain incoming/outgoing linear
isometries intertwining the supplied Poincaré actions and the atomless two-particle continuum
`[2m, ∞)` (physical group and packet identification are not part of this theorem). -/
theorem sec5_cook_ibp_to_haag_ruelle_scattering_proof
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
    (∀ M : ℝ, (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) {M} = 0) := by
  intro μ₂
  have hdis := sec5_lorentz_two_particle_measure_discharge_proof m hm w hw_cont hw_nn hw_pos
  have hnorm_neg : ∀ ψ : DenseSub,
      Filter.Tendsto (fun t : ℝ => ‖cook t ψ‖) Filter.atBot (nhds ‖embed ψ‖) := by
    intro ψ
    obtain ⟨k, c, idx, hψ⟩ := hgen_span ψ
    have hu : ∀ t : ℝ, cook t ψ = ∑ a : Fin k, c a • cook t (gen (idx a)) := fun t => by
      rw [hψ, map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    have hv : embed ψ = ∑ a : Fin k, c a • embed (gen (idx a)) := by
      rw [hψ, map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    have h1 := dense_gram_norm_tendsto c (fun a t => cook t (gen (idx a)))
      (fun a => embed (gen (idx a))) Filter.atBot (fun a b => (hgen_gram (idx a) (idx b)).1)
    rw [← hv] at h1
    exact h1.congr fun t => by rw [hu t]
  have hnorm_pos : ∀ ψ : DenseSub,
      Filter.Tendsto (fun t : ℝ => ‖cook t ψ‖) Filter.atTop (nhds ‖embed ψ‖) := by
    intro ψ
    obtain ⟨k, c, idx, hψ⟩ := hgen_span ψ
    have hu : ∀ t : ℝ, cook t ψ = ∑ a : Fin k, c a • cook t (gen (idx a)) := fun t => by
      rw [hψ, map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    have hv : embed ψ = ∑ a : Fin k, c a • embed (gen (idx a)) := by
      rw [hψ, map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    have h1 := dense_gram_norm_tendsto c (fun a t => cook t (gen (idx a)))
      (fun a => embed (gen (idx a))) Filter.atTop (fun a b => (hgen_gram (idx a) (idx b)).2)
    rw [← hv] at h1
    exact h1.congr fun t => by rw [hu t]
  let S : HaagRuelleSystem DenseSub FockSpace PhysSpace :=
    { m := m
      hm := hm
      embed := embed
      embed_dense := embed_dense
      embed_norm := embed_norm
      VacOneSpace := VacOneSpace
      vacOne_nonempty := vacOne_nonempty
      natFull := natFull
      Poincare := Poincare
      poincare_nonempty := poincare_nonempty
      U_dense := U_dense
      U_fock_act := U_fock_act
      U_phys_act := U_phys_act
      embed_U := embed_U
      cook := cook
      cookDeriv := cookDeriv
      cook_hasDerivAt := cook_hasDerivAt
      cook_deriv_bound := cook_deriv_bound
      cook_norm_neg := hnorm_neg
      cook_norm_pos := hnorm_pos
      IsVacOrOneDense := IsVacOrOneDense
      cook_nat_vac_one := cook_nat_vac_one
      vacOne_in_closure := vacOne_in_closure
      boostInterp := boostInterp
      boostInterpDeriv := boostInterpDeriv
      boostInterp_zero := boostInterp_zero
      boostInterp_one := boostInterp_one
      boostInterp_hasDerivAt := boostInterp_hasDerivAt
      boostInterp_deriv_bound := boostInterp_deriv_bound
      twoParticleMomMeasure := μ₂
      twoParticleMom_pos_open := hdis.2.1
      twoParticleMom_ac := hdis.1 }
  exact haag_ruelle_scattering_proof S

/-! ### #80: Reflection-Positive OS Cauchy–Schwarz, Contraction & Gap Sharpening -/

/-- Section 2.3 & 5.1 (`#80`): Reflection-positive bilinear form OS Cauchy–Schwarz (discharging
`BulkScalingSystem.semigroup_cs`), exact semigroup contraction via `reflection_cs_contraction`,
OS spectral-gap sharpening for each real `r` with a bound `B x (T t x) ≤ C * exp(-r t)` for all
`t ≥ 0` (`B x (T t x) ≤ B x x * exp(-r t)` and
`B (T t x) (T t x) ≤ B x x * exp(-2 r t)`), AND dense-cylinder closure extension (discharging the
`BulkScalingSystem.decay_on_cyl_to_centered` shape for every `r : ℝ` by passing the uniform
`B y y` prefactor from any subset `D` to `closure D`; GNS quotient/completion is not part of this theorem). -/
theorem sec2_os_gns_hilbert_and_semigroup_contraction_proof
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
        B x (T t x) ≤ B x x * Real.exp (-r * t)) := by
  have hB_add_right : ∀ x y z : A, B x (y + z) = B x y + B x z := fun x y z => by
    rw [hB_symm x (y + z), hB_add_left, hB_symm y x, hB_symm z x]
  have hB_smul_right : ∀ (c : ℝ) (x y : A), B x (c • y) = c * B x y := fun c x y => by
    rw [hB_symm x (c • y), hB_smul_left, hB_symm y x]
  have hcs : ∀ x y : A, (B x y) ^ 2 ≤ B x x * B y y := by
    intro x y
    have hquad : ∀ s : ℝ, 0 ≤ B x x * s ^ 2 + 2 * B x y * s + B y y := by
      intro s
      have h := hB_pos (s • x + y)
      rw [hB_add_left, hB_add_right, hB_add_right, hB_smul_left, hB_smul_left,
        hB_smul_right, hB_smul_right, hB_symm y x] at h
      linarith
    rcases eq_or_lt_of_le (hB_pos x) with hx0 | hx_pos
    · by_contra hgt; push Not at hgt
      rw [← hx0, zero_mul] at hgt
      have hne : B x y ≠ 0 := by intro h0; rw [h0] at hgt; norm_num at hgt
      have h1 := hquad (-(B y y + 1) / (2 * B x y))
      rw [← hx0, zero_mul, zero_add] at h1
      have h2 : 2 * B x y * (-(B y y + 1) / (2 * B x y)) = -(B y y + 1) :=
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)
      linarith
    · have h1 := hquad (-B x y / B x x)
      have h2 : B x x * (-B x y / B x x) ^ 2 + 2 * B x y * (-B x y / B x x) + B y y =
          (B x x * B y y - (B x y) ^ 2) / B x x := by
        field_simp [hx_pos.ne']; ring
      rw [h2] at h1
      have h3 := (div_nonneg_iff.mp h1)
      rcases h3 with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hT_sq : ∀ (x : A) (t : ℝ), 0 ≤ t → B (T t x) (T t x) = B x (T (2 * t) x) := by
    intro x t ht
    rw [hT_symm t ht x (T t x), ← hT_add t t ht ht x, two_mul]
  have hos_cs : ∀ (x : A) (t : ℝ), 0 ≤ t →
      0 ≤ B x (T t x) ∧ (B x (T t x)) ^ 2 ≤ B x x * B x (T (2 * t) x) := by
    intro x t ht
    have hhalf_nn : 0 ≤ t / 2 := div_nonneg ht (by norm_num)
    have hnonneg : 0 ≤ B x (T t x) := by
      have hrew : t = 2 * (t / 2) := by ring
      rw [hrew, ← hT_sq x (t / 2) hhalf_nn]
      exact hB_pos (T (t / 2) x)
    have hsq : (B x (T t x)) ^ 2 ≤ B x x * B x (T (2 * t) x) := by
      rw [← hT_sq x t ht]
      exact hcs x (T t x)
    exact ⟨hnonneg, hsq⟩
  have hcontr : ∀ (x : A) (M : ℝ), 0 ≤ M → (∀ t : ℝ, 0 ≤ t → B x (T t x) ≤ M) →
      ∀ t : ℝ, 0 ≤ t → B x (T t x) ≤ B x x ∧ B (T t x) (T t x) ≤ B x x := by
    intro x M _ hM t ht
    have h1 := reflection_cs_contraction (fun s => B x (T s x)) M
      (fun s hs => (hos_cs x s hs).1) hM
      (fun s hs => by simpa only [hT_zero] using (hos_cs x s hs).2)
    have h2 := h1 t ht
    have h3 := h1 (2 * t) (by linarith)
    rw [hT_zero] at h2 h3
    rw [hT_sq x t ht]
    exact ⟨h2, h3⟩
  have hsharp : ∀ (x : A) (C r : ℝ), 0 ≤ C →
      (∀ t : ℝ, 0 ≤ t → B x (T t x) ≤ C * Real.exp (-r * t)) →
      ∀ t : ℝ, 0 ≤ t → B x (T t x) ≤ B x x * Real.exp (-r * t) := by
    intro x C r _ hdecay t ht
    let f : ℝ → ℝ := fun s => Real.exp (r * s) * B x (T s x)
    have hf_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ f s := fun s hs =>
      mul_nonneg (Real.exp_pos _).le (hos_cs x s hs).1
    have hf_bd : ∀ s : ℝ, 0 ≤ s → f s ≤ C := fun s hs => by
      dsimp [f]
      have h1 := mul_le_mul_of_nonneg_left (hdecay s hs) (Real.exp_pos (r * s)).le
      have hcancel : Real.exp (r * s) * (C * Real.exp (-r * s)) = C := by
        calc Real.exp (r * s) * (C * Real.exp (-r * s))
            = C * (Real.exp (r * s) * Real.exp (-r * s)) := by ring
          _ = C * Real.exp (r * s + -r * s) := by rw [← Real.exp_add]
          _ = C := by simp
      linarith
    have hf_cs : ∀ s : ℝ, 0 ≤ s → (f s) ^ 2 ≤ f 0 * f (2 * s) := fun s hs => by
      dsimp [f]
      rw [mul_zero, Real.exp_zero, one_mul, hT_zero, mul_pow]
      have hexp2 : (Real.exp (r * s)) ^ 2 = Real.exp (r * (2 * s)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp2]
      have h1 := mul_le_mul_of_nonneg_left (hos_cs x s hs).2 (Real.exp_pos (r * (2 * s))).le
      linarith
    have hle := reflection_cs_contraction f C hf_nn hf_bd hf_cs t ht
    dsimp [f] at hle
    rw [mul_zero, Real.exp_zero, one_mul, hT_zero] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-r * t)).le
    have hcancel : Real.exp (-r * t) * (Real.exp (r * t) * B x (T t x)) = B x (T t x) := by
      calc Real.exp (-r * t) * (Real.exp (r * t) * B x (T t x))
          = (Real.exp (-r * t) * Real.exp (r * t)) * B x (T t x) := by ring
        _ = Real.exp (-r * t + r * t) * B x (T t x) := by rw [← Real.exp_add]
        _ = B x (T t x) := by simp
    linarith
  refine ⟨hcs, hos_cs, hcontr, fun x C r hC hdecay t ht => ?_, ?_⟩
  · have h1 := hsharp x C r hC hdecay t ht
    have h2 := hsharp x C r hC hdecay (2 * t) (by linarith)
    rw [hT_sq x t ht]
    exact ⟨h1, by simpa only [show -r * (2 * t) = -2 * r * t by ring] using h2⟩
  · intro _ D r hcont0 hcontT hD x hx t ht
    have hclosed : IsClosed {z : A | B z (T t z) ≤ B z z * Real.exp (-r * t)} :=
      isClosed_le (hcontT t ht) (hcont0.mul continuous_const)
    have hsub : D ⊆ {z : A | B z (T t z) ≤ B z z * Real.exp (-r * t)} := by
      intro y hy
      obtain ⟨C, hC, hdec⟩ := hD y hy
      exact hsharp y C r hC hdec t ht
    exact closure_minimal hsub hclosed hx

end IsingStableParticles.Proofs
