-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import IsingStableParticles.Proofs.SpectralScatteringCore
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# (Section 5.2, Steps 7', 8'a, 8'b, 8'c, and Proposition 5.3), without direct integrals

1. **Step 7'.** A point of the forward cone below the mass-`m` hyperboloid has a rational pair of
 boosts that brings its energy below `m`. The energy gap makes each of these countably many
 sets null.
2. **Step 8'a.** For a timelike momentum the map from the pair of boost parameters to the spatial
 momentum is triangular, and each one-dimensional factor is a rescaled, translated hyperbolic
 sine. So it pulls null sets back to null sets, and only null sets. Tonelli's theorem and
 strong continuity of the boosts then give absolute continuity of the spatial spectral marginal.
3. **Step 8'b.** The rational boosts of a nonzero vector jointly detect Lebesgue null sets.
 Radon-Nikodym densities on pairwise disjoint pieces of the square, together with the functional
 calculus, give orthogonal vectors whose sum has flat spatial marginal on `[-a, a]²`.
4. **Step 8'c (Lemma 5.2).** Flat vectors from disjoint mass sets are orthogonal, and Fourier
 orthogonality on the square handles the translates of one vector. The energy bound uses only
 the mean of the squared energy, so it holds already when `b² + (2/3) a² ≤ y₀²`.
5. **Proposition 5.3.** The slack between `(2/3) a²` and `2 a²` lets the cap act on a mass window
 slightly larger than `[m, b]`. So the mass spectrum there is finite, its points are isolated,
 and each of them (in particular `m`, also when `b = m`) carries an eigenvector.
-/

public section

namespace IsingStableParticles.Proofs

open MeasureTheory
open scoped BigOperators ENNReal

section BoostGeometry

/-- A one-dimensional boost orbit is a rescaled, translated hyperbolic sine. -/
private lemma boost_eq_sinh {pp ee : ℝ} (hlt : |pp| < ee) (η : ℝ) :
    Real.cosh η * pp + Real.sinh η * ee =
      √(ee ^ 2 - pp ^ 2) * Real.sinh (η + Real.arsinh (pp / √(ee ^ 2 - pp ^ 2))) := by
  have hpos : 0 < ee ^ 2 - pp ^ 2 := by
    nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
  have hee : 0 < ee := (abs_nonneg pp).trans_lt hlt
  set cc : ℝ := √(ee ^ 2 - pp ^ 2) with hcc
  have hcpos : 0 < cc := Real.sqrt_pos.mpr hpos
  have hcsq : cc ^ 2 = ee ^ 2 - pp ^ 2 := Real.sq_sqrt hpos.le
  have hcosh : √(1 + (pp / cc) ^ 2) = ee / cc := by
    have hsq : 1 + (pp / cc) ^ 2 = (ee / cc) ^ 2 := by
      field_simp
      linarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [Real.sinh_add, Real.sinh_arsinh, Real.cosh_arsinh, hcosh]
  field_simp
  ring

/-- A one-dimensional boost orbit pulls null sets back to null sets, and only null sets. -/
private lemma volume_boost_preimage_eq_zero_iff {pp ee : ℝ} (hlt : |pp| < ee) (S : Set ℝ) :
    volume ((fun η : ℝ => Real.cosh η * pp + Real.sinh η * ee) ⁻¹' S) = 0 ↔ volume S = 0 := by
  have hpos : 0 < ee ^ 2 - pp ^ 2 := by
    nlinarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
  have hform := boost_eq_sinh hlt
  set cc : ℝ := √(ee ^ 2 - pp ^ 2) with hcc
  have hcpos : 0 < cc := Real.sqrt_pos.mpr hpos
  set shift : ℝ := Real.arsinh (pp / cc) with hshift
  set orbit : ℝ → ℝ := fun η => Real.cosh η * pp + Real.sinh η * ee with horbit
  set back : ℝ → ℝ := fun yy => Real.arsinh (yy / cc) - shift with hback
  have hright : ∀ yy, orbit (back yy) = yy := by
    intro yy
    change Real.cosh (back yy) * pp + Real.sinh (back yy) * ee = yy
    rw [hform]
    simp only [hback, sub_add_cancel, Real.sinh_arsinh]
    field_simp
  have hleft : ∀ η, back (orbit η) = η := by
    intro η
    change Real.arsinh ((Real.cosh η * pp + Real.sinh η * ee) / cc) - shift = η
    rw [hform, mul_div_cancel_left₀ _ hcpos.ne', Real.arsinh_sinh, add_sub_cancel_right]
  have horbit_diff : Differentiable ℝ orbit :=
    (Real.differentiable_cosh.mul_const _).add (Real.differentiable_sinh.mul_const _)
  have hback_diff : Differentiable ℝ back := by
    intro yy
    exact ((differentiableAt_id.div_const cc).arsinh).sub_const shift
  constructor
  · intro hnull
    rw [← Set.image_preimage_eq S (fun yy => ⟨back yy, hright yy⟩ : Function.Surjective orbit)]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      horbit_diff.differentiableOn hnull
  · intro hnull
    have himage : orbit ⁻¹' S = back '' S :=
      (congrFun (Set.image_eq_preimage_of_inverse hright hleft) S).symm
    rw [himage]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      hback_diff.differentiableOn hnull

/-- Fubini for null sets, with the two orders of slicing. -/
private lemma ae_slice_null_comm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] {S : Set (α × β)}
    (hS : MeasurableSet S) :
    (∀ᵐ xx ∂μ, ν {yy | (xx, yy) ∈ S} = 0) ↔ (∀ᵐ yy ∂ν, μ {xx | (xx, yy) ∈ S} = 0) := by
  have h1 : (μ.prod ν) S = 0 ↔ ∀ᵐ xx ∂μ, ν {yy | (xx, yy) ∈ S} = 0 :=
    Measure.measure_prod_null hS
  have h2 : (ν.prod μ) (Prod.swap ⁻¹' S) = 0 ↔ ∀ᵐ yy ∂ν, μ {xx | (xx, yy) ∈ S} = 0 :=
    Measure.measure_prod_null (measurable_swap hS)
  rw [← h1, ← h2, ← Measure.map_apply measurable_swap hS, Measure.prod_swap]

/-- A planar set is null iff almost every horizontal slice is null. -/
private lemma volume_eq_zero_iff_slices {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    volume S = 0 ↔ ∀ᵐ yy : ℝ, volume {xx : ℝ | (xx, yy) ∈ S} = 0 := by
  rw [← ae_slice_null_comm volume volume hS, Measure.volume_eq_prod]
  exact Measure.measure_prod_null hS

/-- The energy after a boost along the second axis dominates the first momentum. -/
private lemma abs_lt_boosted_energy {p₁ p₂ p₀ : ℝ} (hp₀ : 0 < p₀)
    (hcone : p₁ ^ 2 + p₂ ^ 2 < p₀ ^ 2) (η : ℝ) :
    |p₁| < Real.sinh η * p₂ + Real.cosh η * p₀ := by
  have habs : |p₂| < p₀ := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p₁]) hp₀.le
  have hpos : 0 < Real.sinh η * p₂ + Real.cosh η * p₀ := by
    have hform : Real.sinh η * p₂ + Real.cosh η * p₀ =
        (Real.exp η * (p₀ + p₂) + Real.exp (-η) * (p₀ - p₂)) / 2 := by
      rw [Real.sinh_eq, Real.cosh_eq]
      ring
    have h1 : 0 < p₀ + p₂ := by linarith [(abs_lt.mp habs).1]
    have h2 : 0 < p₀ - p₂ := by linarith [(abs_lt.mp habs).2]
    rw [hform]
    positivity
  refine abs_lt_of_sq_lt_sq ?_ hpos.le
  nlinarith [Real.cosh_sq η, sq_nonneg (Real.cosh η * p₂ + Real.sinh η * p₀)]

/-- The orbit map `(η₁, η₂) ↦` spatial part of the boosted momentum pulls null sets back to null
sets, and only null sets. -/
private lemma volume_orbit_eq_zero_iff {kk : ℝ × ℝ × ℝ} (hk₀ : 0 < kk.2.2)
    (hcone : kk.1 ^ 2 + kk.2.1 ^ 2 < kk.2.2 ^ 2) {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) :
    volume {η : ℝ × ℝ | (Real.cosh η.1 * kk.1 + Real.sinh η.1 *
        (Real.sinh η.2 * kk.2.1 + Real.cosh η.2 * kk.2.2),
      Real.cosh η.2 * kk.2.1 + Real.sinh η.2 * kk.2.2) ∈ N} = 0 ↔ volume N = 0 := by
  have hmeas : MeasurableSet {η : ℝ × ℝ | (Real.cosh η.1 * kk.1 + Real.sinh η.1 *
        (Real.sinh η.2 * kk.2.1 + Real.cosh η.2 * kk.2.2),
      Real.cosh η.2 * kk.2.1 + Real.sinh η.2 * kk.2.2) ∈ N} := by
    refine hN.preimage (Continuous.measurable ?_)
    fun_prop
  have habs : |kk.2.1| < kk.2.2 :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg kk.1]) hk₀.le
  rw [volume_eq_zero_iff_slices hmeas, volume_eq_zero_iff_slices hN]
  have hslice : ∀ yy : ℝ, volume {xx : ℝ | (xx, yy) ∈ {η : ℝ × ℝ |
        (Real.cosh η.1 * kk.1 + Real.sinh η.1 *
          (Real.sinh η.2 * kk.2.1 + Real.cosh η.2 * kk.2.2),
        Real.cosh η.2 * kk.2.1 + Real.sinh η.2 * kk.2.2) ∈ N}} = 0 ↔
      volume {xx : ℝ | (xx, Real.cosh yy * kk.2.1 + Real.sinh yy * kk.2.2) ∈ N} = 0 := by
    intro yy
    exact volume_boost_preimage_eq_zero_iff (abs_lt_boosted_energy hk₀ hcone yy)
      {xx : ℝ | (xx, Real.cosh yy * kk.2.1 + Real.sinh yy * kk.2.2) ∈ N}
  simp only [hslice, ae_iff]
  exact volume_boost_preimage_eq_zero_iff habs {yy : ℝ | ¬ volume {xx : ℝ | (xx, yy) ∈ N} = 0}

/-- Some boost brings the energy below any level above the invariant mass. -/
private lemma exists_small_boost {pp ee δ : ℝ} (hle : |pp| ≤ ee) (hδ : 0 < δ)
    (hmass : ee ^ 2 - pp ^ 2 < δ ^ 2) :
    ∃ η : ℝ, Real.sinh η * pp + Real.cosh η * ee < δ := by
  have hplus : 0 ≤ ee + pp := by linarith [(abs_le.mp hle).1]
  have hminus : 0 ≤ ee - pp := by linarith [(abs_le.mp hle).2]
  have hform : ∀ ss : ℝ, 0 < ss → Real.sinh (Real.log ss) * pp + Real.cosh (Real.log ss) * ee =
      (ss * (ee + pp) + (ee - pp) / ss) / 2 := by
    intro ss hss
    rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_log hss]
    field_simp
    ring
  rcases hplus.eq_or_lt with hzero | hpos
  · refine ⟨Real.log ((ee - pp + 1) / δ), ?_⟩
    have hss : 0 < (ee - pp + 1) / δ := by positivity
    rw [hform _ hss, ← hzero, mul_zero, zero_add, div_div_eq_mul_div, div_div,
      div_lt_iff₀ (by positivity)]
    nlinarith
  · refine ⟨Real.log (δ / (ee + pp)), ?_⟩
    have hss : 0 < δ / (ee + pp) := by positivity
    rw [hform _ hss, div_mul_cancel₀ _ hpos.ne', div_div_eq_mul_div, div_lt_iff₀ two_pos,
      ← sub_pos]
    have hquot : (ee - pp) * (ee + pp) / δ < δ := by
      rw [div_lt_iff₀ hδ]
      nlinarith
    linarith

/-- A point of the closed forward cone below the mass-`m` hyperboloid has a rational pair of boosts
that brings its energy below `m`. -/
private lemma exists_rat_boost_lt {m : ℝ} (hm : 0 < m) {kk : ℝ × ℝ × ℝ} (hk₀ : 0 ≤ kk.2.2)
    (hcone : kk.1 ^ 2 + kk.2.1 ^ 2 ≤ kk.2.2 ^ 2)
    (hmass : kk.2.2 ^ 2 - (kk.1 ^ 2 + kk.2.1 ^ 2) < m ^ 2) :
    ∃ q₁ q₂ : ℚ, Real.sinh (q₁ : ℝ) * kk.1 + Real.cosh (q₁ : ℝ) *
      (Real.sinh (q₂ : ℝ) * kk.2.1 + Real.cosh (q₂ : ℝ) * kk.2.2) < m := by
  have hlevel : 0 < m ^ 2 + kk.1 ^ 2 := by positivity
  have habs : |kk.2.1| ≤ kk.2.2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg kk.1]) hk₀
  obtain ⟨η₂, hη₂⟩ := exists_small_boost (δ := √(m ^ 2 + kk.1 ^ 2)) habs
    (Real.sqrt_pos.mpr hlevel) (by rw [Real.sq_sqrt hlevel.le]; linarith)
  set ee : ℝ := Real.sinh η₂ * kk.2.1 + Real.cosh η₂ * kk.2.2 with hee
  have hee_nonneg : 0 ≤ ee := by
    have hform : ee =
        (Real.exp η₂ * (kk.2.2 + kk.2.1) + Real.exp (-η₂) * (kk.2.2 - kk.2.1)) / 2 := by
      rw [hee, Real.sinh_eq, Real.cosh_eq]
      ring
    have h1 : 0 ≤ kk.2.2 + kk.2.1 := by linarith [(abs_le.mp habs).1]
    have h2 : 0 ≤ kk.2.2 - kk.2.1 := by linarith [(abs_le.mp habs).2]
    rw [hform]
    positivity
  have hee_sq : ee ^ 2 < m ^ 2 + kk.1 ^ 2 := by
    have hsq := pow_lt_pow_left₀ hη₂ hee_nonneg two_ne_zero
    rwa [Real.sq_sqrt hlevel.le] at hsq
  have hee_abs : |kk.1| ≤ ee := by
    refine abs_le_of_sq_le_sq ?_ hee_nonneg
    rw [hee]
    nlinarith [Real.cosh_sq η₂, sq_nonneg (Real.cosh η₂ * kk.2.1 + Real.sinh η₂ * kk.2.2)]
  obtain ⟨η₁, hη₁⟩ := exists_small_boost hee_abs hm (by linarith)
  have hcont : Continuous (fun η : ℝ × ℝ => Real.sinh η.1 * kk.1 + Real.cosh η.1 *
      (Real.sinh η.2 * kk.2.1 + Real.cosh η.2 * kk.2.2)) := by
    fun_prop
  have hopen : IsOpen {η : ℝ × ℝ | Real.sinh η.1 * kk.1 + Real.cosh η.1 *
      (Real.sinh η.2 * kk.2.1 + Real.cosh η.2 * kk.2.2) < m} := isOpen_lt hcont continuous_const
  have hdense : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  obtain ⟨qq, hqq⟩ := hdense.exists_mem_open hopen ⟨(η₁, η₂), hη₁⟩
  exact ⟨qq.1, qq.2, hqq⟩

/-- Averaging over boosts: a spatial set is null for almost every boosted spectral measure iff it
is Lebesgue null (or the spectral measure vanishes). -/
private lemma ae_boost_null_iff (μ : Measure (ℝ × ℝ × ℝ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ kk ∂μ, 0 < kk.2.2 ∧ kk.1 ^ 2 + kk.2.1 ^ 2 < kk.2.2 ^ 2)
    {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) :
    (∀ᵐ η : ℝ × ℝ, μ {kk | (Real.cosh η.1 * kk.1 + Real.sinh η.1 *
        (Real.sinh η.2 * kk.2.1 + Real.cosh η.2 * kk.2.2),
      Real.cosh η.2 * kk.2.1 + Real.sinh η.2 * kk.2.2) ∈ N} = 0) ↔
      ∀ᵐ _kk ∂μ, volume N = 0 := by
  have hmeas : MeasurableSet {pair : (ℝ × ℝ) × (ℝ × ℝ × ℝ) |
      (Real.cosh pair.1.1 * pair.2.1 + Real.sinh pair.1.1 *
        (Real.sinh pair.1.2 * pair.2.2.1 + Real.cosh pair.1.2 * pair.2.2.2),
      Real.cosh pair.1.2 * pair.2.2.1 + Real.sinh pair.1.2 * pair.2.2.2) ∈ N} := by
    refine hN.preimage (Continuous.measurable ?_)
    fun_prop
  refine (ae_slice_null_comm volume μ hmeas).trans (Filter.eventually_congr ?_)
  filter_upwards [hμ] with kk hkk
  exact volume_orbit_eq_zero_iff hkk.1 hkk.2 hN

end BoostGeometry

section FlatWeights

/-- Countably many absolutely continuous planar measures that jointly detect Lebesgue null sets can
be reweighted on pairwise disjoint pieces so that together they give `cc` times Lebesgue measure
on `Q`. -/
private lemma exists_flat_weights (ν : ℕ → Measure (ℝ × ℝ)) [∀ ll, IsFiniteMeasure (ν ll)]
    (hac : ∀ ll, ν ll ≪ volume)
    (hfull : ∀ N : Set (ℝ × ℝ), MeasurableSet N → (∀ ll, ν ll N = 0) → volume N = 0)
    {Q : Set (ℝ × ℝ)} (hQ : MeasurableSet Q) {cc : ℝ≥0∞} (hcc : cc ≠ ⊤) :
    ∃ (B : ℕ → Set (ℝ × ℝ)) (weight : ℕ → ℝ × ℝ → ℝ),
      (∀ ll, MeasurableSet (B ll)) ∧
      Pairwise (Function.onFun Disjoint B) ∧
      (∀ ll, Measurable (weight ll)) ∧
      (∀ ll (A : Set (ℝ × ℝ)), MeasurableSet A →
        ∫⁻ pp in A, ENNReal.ofReal (weight ll pp ^ 2) ∂(ν ll) = cc * volume (A ∩ B ll)) ∧
      (∀ A : Set (ℝ × ℝ), MeasurableSet A → ∑' ll, volume (A ∩ B ll) = volume (A ∩ Q)) := by
  classical
  set ρ : ℕ → ℝ × ℝ → ℝ≥0∞ := fun ll => (ν ll).rnDeriv volume with hρ
  have hρ_meas : ∀ ll, Measurable (ρ ll) := fun ll => Measure.measurable_rnDeriv _ _
  have hν : ∀ ll, volume.withDensity (ρ ll) = ν ll := fun ll =>
    Measure.withDensity_rnDeriv_eq _ _ (hac ll)
  set P : ℕ → Set (ℝ × ℝ) := fun ll => {pp | ρ ll pp ≠ 0 ∧ ρ ll pp ≠ ⊤} with hP
  have hP_meas : ∀ ll, MeasurableSet (P ll) := fun ll =>
    ((hρ_meas ll) (measurableSet_singleton 0).compl).inter
      ((hρ_meas ll) (measurableSet_singleton ⊤).compl)
  have hD_meas : ∀ ll, MeasurableSet (disjointed P ll) := fun ll =>
    MeasurableSet.disjointed hP_meas ll
  have hrest : volume (⋃ ll, P ll)ᶜ = 0 := by
    refine hfull _ (MeasurableSet.iUnion hP_meas).compl fun ll => ?_
    rw [← hν ll, withDensity_apply _ (MeasurableSet.iUnion hP_meas).compl,
      lintegral_eq_zero_iff (hρ_meas ll), Filter.EventuallyEq,
      ae_restrict_iff' (MeasurableSet.iUnion hP_meas).compl]
    filter_upwards [Measure.rnDeriv_lt_top (ν ll) volume] with pp hpp hmem
    by_contra hne
    exact hmem (Set.mem_iUnion.mpr ⟨ll, hne, hpp.ne⟩)
  set B : ℕ → Set (ℝ × ℝ) := fun ll => Q ∩ disjointed P ll with hB
  have hB_meas : ∀ ll, MeasurableSet (B ll) := fun ll => hQ.inter (hD_meas ll)
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun ii jj hij =>
    (disjoint_disjointed P hij).mono Set.inter_subset_right Set.inter_subset_right
  refine ⟨B, fun ll => (B ll).indicator fun pp => √((cc / ρ ll pp).toReal), hB_meas, hB_disj,
    fun ll => ?_, fun ll A hA => ?_, fun A hA => ?_⟩
  · exact Measurable.indicator
      ((measurable_const.div (hρ_meas ll)).ennreal_toReal.sqrt) (hB_meas ll)
  · have hweight_meas : Measurable fun pp => ENNReal.ofReal
        ((B ll).indicator (fun pp => √((cc / ρ ll pp).toReal)) pp ^ 2) :=
      ((Measurable.indicator ((measurable_const.div (hρ_meas ll)).ennreal_toReal.sqrt)
        (hB_meas ll)).pow_const 2).ennreal_ofReal
    rw [← hν ll, restrict_withDensity hA,
      lintegral_withDensity_eq_lintegral_mul _ (hρ_meas ll) hweight_meas]
    have hpoint : ∀ pp, (ρ ll * fun pp => ENNReal.ofReal
        ((B ll).indicator (fun pp => √((cc / ρ ll pp).toReal)) pp ^ 2)) pp =
        (B ll).indicator (fun _ => cc) pp := by
      intro pp
      by_cases hpp : pp ∈ B ll
      · obtain ⟨hne0, hnetop⟩ : pp ∈ P ll := disjointed_subset P ll hpp.2
        rw [Pi.mul_apply, Set.indicator_of_mem hpp, Set.indicator_of_mem hpp,
          Real.sq_sqrt ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ENNReal.div_ne_top hcc hne0),
          ENNReal.mul_div_cancel hne0 hnetop]
      · rw [Pi.mul_apply, Set.indicator_of_notMem hpp, Set.indicator_of_notMem hpp]
        simp
    rw [lintegral_congr hpoint, lintegral_indicator (hB_meas ll), setLIntegral_const,
      Measure.restrict_apply (hB_meas ll), Set.inter_comm]
  · rw [← measure_iUnion (fun ii jj hij => (hB_disj hij).mono Set.inter_subset_right
      Set.inter_subset_right) (fun ll => hA.inter (hB_meas ll))]
    have hsplit : ⋃ ll, A ∩ B ll = (A ∩ Q) ∩ ⋃ ll, P ll := by
      rw [← Set.inter_iUnion, hB, ← Set.inter_iUnion, iUnion_disjointed, Set.inter_assoc]
    rw [hsplit]
    refine measure_inter_conull' ?_
    exact measure_mono_null (fun pp hpp => hpp.2) hrest

end FlatWeights

section SpectralCalculus

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Norm-preserving operators preserve inner products. -/
private lemma inner_map_of_norm (T : H →L[ℂ] H) (hT : ∀ ψ, ‖T ψ‖ = ‖ψ‖) (ψ₁ ψ₂ : H) :
    inner ℂ (T ψ₁) (T ψ₂) = inner ℂ ψ₁ ψ₂ :=
  (LinearMap.norm_map_iff_inner_map_map T).mp hT ψ₁ ψ₂

/-- Pythagoras for a convergent series of pairwise orthogonal vectors. -/
private lemma hasSum_norm_sq {vv : ℕ → H} {ww : H} (hsum : HasSum vv ww)
    (horth : Pairwise fun ii jj => inner ℂ (vv ii) (vv jj) = 0) :
    HasSum (fun ll => ‖vv ll‖ ^ 2) (‖ww‖ ^ 2) := by
  have h1 : ∀ ll, inner ℂ (vv ll) ww = ((‖vv ll‖ ^ 2 : ℝ) : ℂ) := by
    intro ll
    have hleft : HasSum (fun jj => inner ℂ (vv ll) (vv jj)) (inner ℂ (vv ll) ww) :=
      hsum.mapL (innerSL ℂ (vv ll))
    have hright : HasSum (fun jj => inner ℂ (vv ll) (vv jj)) (inner ℂ (vv ll) (vv ll)) :=
      hasSum_single ll fun jj hjj => horth hjj.symm
    rw [hleft.unique hright, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h2 : HasSum (fun ll => inner ℂ ww (vv ll)) (inner ℂ ww ww) := hsum.mapL (innerSL ℂ ww)
  have h3 : HasSum (fun ll => ((‖vv ll‖ ^ 2 : ℝ) : ℂ)) ((‖ww‖ ^ 2 : ℝ) : ℂ) := by
    convert h2 using 1
    · funext ll
      rw [← inner_conj_symm, h1, Complex.conj_ofReal]
    · rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
  exact Complex.hasSum_ofReal.mp h3

/-- Pairwise orthogonal vectors with summable squared norms are summable. -/
private lemma summable_of_orthogonal [CompleteSpace H] {vv : ℕ → H}
    (horth : Pairwise fun ii jj => inner ℂ (vv ii) (vv jj) = 0)
    (hsq : Summable fun ll => ‖vv ll‖ ^ 2) : Summable vv := by
  have hfam : OrthogonalFamily ℂ (fun ll => (ℂ ∙ vv ll : Submodule ℂ H))
      (fun ll => (ℂ ∙ vv ll).subtypeₗᵢ) := by
    refine OrthogonalFamily.of_pairwise fun ii jj hij => Submodule.isOrtho_span.mpr ?_
    intro uu huu ww hww
    rw [Set.mem_singleton_iff] at huu hww
    rw [huu, hww]
    exact horth hij
  exact (hfam.summable_iff_norm_sq_summable
    fun ll => ⟨vv ll, Submodule.mem_span_singleton_self _⟩).mpr hsq

variable {E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H)} {μs : H → Measure (ℝ × ℝ × ℝ)}

/-- The spectral projection fixes a vector whose spectral measure lives on the set. -/
private lemma proj_eq_self (htotal : ∀ ψ, (μs ψ Set.univ).toReal = ‖ψ‖ ^ 2)
    (hexp : ∀ A, MeasurableSet A → ∀ ψ, ((μs ψ A).toReal : ℂ) = inner ℂ ψ (E A ψ))
    (hsq : ∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μs ψ A).toReal)
    {A : Set (ℝ × ℝ × ℝ)} (hA : MeasurableSet A) {ψ : H} (hnull : μs ψ Aᶜ = 0) :
    E A ψ = ψ := by
  have hfull : μs ψ A = μs ψ Set.univ := by
    rw [← measure_add_measure_compl hA, hnull, add_zero]
  have hzero : ‖ψ - E A ψ‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, ← hexp A hA ψ, hsq A hA ψ, hfull, htotal ψ]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hzero))).symm

/-- A spectral projection annihilates a vector iff its spectral measure misses the set. -/
private lemma proj_eq_zero_iff [∀ ψ, IsFiniteMeasure (μs ψ)]
    (hsq : ∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μs ψ A).toReal)
    {A : Set (ℝ × ℝ × ℝ)} (hA : MeasurableSet A) (ψ : H) :
    E A ψ = 0 ↔ μs ψ A = 0 := by
  rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, hsq A hA ψ, ENNReal.toReal_eq_zero_iff]
  exact ⟨fun hor => hor.resolve_right (measure_ne_top _ _), Or.inl⟩

/-- The functional calculus applied to a real square-integrable weight. -/
private lemma exists_weighted_vector {Ω ψ : H} (hψ : inner ℂ Ω ψ = 0)
    (hfc : ∃ Φ_fc : Lp ℂ 2 (μs ψ) →L[ℂ] H,
      (∀ f g, inner ℂ (Φ_fc f) (Φ_fc g) = inner ℂ f g) ∧
      (∀ f (A : Set (ℝ × ℝ × ℝ)), MeasurableSet A →
        μs (Φ_fc f) A =
          ∫⁻ kk in A, ENNReal.ofReal (‖(f : (ℝ × ℝ × ℝ) → ℂ) kk‖ ^ 2) ∂(μs ψ)) ∧
      (∀ f, inner ℂ Ω ψ = 0 → inner ℂ Ω (Φ_fc f) = 0))
    {weight : ℝ × ℝ × ℝ → ℝ} (hmeas : Measurable weight)
    (hfin : ∫⁻ kk, ENNReal.ofReal (weight kk ^ 2) ∂(μs ψ) ≠ ⊤) :
    ∃ ζ : H, inner ℂ Ω ζ = 0 ∧ ∀ A, MeasurableSet A →
      μs ζ A = ∫⁻ kk in A, ENNReal.ofReal (weight kk ^ 2) ∂(μs ψ) := by
  obtain ⟨Φ_fc, -, hmeasure, hperp⟩ := hfc
  have hcmeas : Measurable fun kk => (weight kk : ℂ) := Complex.measurable_ofReal.comp hmeas
  have hnorm : ∀ kk, ‖(weight kk : ℂ)‖ ^ 2 = weight kk ^ 2 := by
    intro kk
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hLp : MemLp (fun kk => (weight kk : ℂ)) 2 (μs ψ) := by
    rw [memLp_two_iff_integrable_sq_norm hcmeas.aestronglyMeasurable]
    simp only [hnorm]
    refine ⟨(hmeas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun kk => sq_nonneg _)]
    exact lt_top_iff_ne_top.mpr hfin
  refine ⟨Φ_fc hLp.toLp, hperp _ hψ, fun A hA => ?_⟩
  rw [hmeasure _ A hA]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hLp.coeFn_toLp] with kk hkk
  rw [hkk, hnorm]

/-- **Flat vector.** Countably many vectors whose spatial spectral marginals are absolutely
continuous and jointly detect Lebesgue null sets can be reweighted and summed to a vector whose
spatial spectral marginal is exactly `cc` times Lebesgue measure on `Q`. -/
private lemma exists_flat_vector [CompleteSpace H] [∀ ψ, IsFiniteMeasure (μs ψ)]
    (htotal : ∀ ψ, (μs ψ Set.univ).toReal = ‖ψ‖ ^ 2)
    (hexp : ∀ A, MeasurableSet A → ∀ ψ, ((μs ψ A).toReal : ℂ) = inner ℂ ψ (E A ψ))
    (hsq : ∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μs ψ A).toReal)
    (hinter : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ))
    (hdisj : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ∀ ψ₁ ψ₂, inner ℂ (E A ψ₁) (E B ψ₂) = 0)
    {Ω : H} {φ : ℕ → H}
    (hweight : ∀ (ll : ℕ) (weight : ℝ × ℝ × ℝ → ℝ), Measurable weight →
      ∫⁻ kk, ENNReal.ofReal (weight kk ^ 2) ∂(μs (φ ll)) ≠ ⊤ →
      ∃ ζ : H, inner ℂ Ω ζ = 0 ∧ ∀ A, MeasurableSet A →
        μs ζ A = ∫⁻ kk in A, ENNReal.ofReal (weight kk ^ 2) ∂(μs (φ ll)))
    (hac : ∀ (ll : ℕ) (N : Set (ℝ × ℝ)), MeasurableSet N → volume N = 0 →
      μs (φ ll) {kk | (kk.1, kk.2.1) ∈ N} = 0)
    (hfull : ∀ N : Set (ℝ × ℝ), MeasurableSet N →
      (∀ ll, μs (φ ll) {kk | (kk.1, kk.2.1) ∈ N} = 0) → volume N = 0)
    {Q : Set (ℝ × ℝ)} (hQ : MeasurableSet Q) (hQfin : volume Q ≠ ⊤)
    {cc : ℝ≥0∞} (hcc : cc ≠ ⊤) :
    ∃ ξ : H, inner ℂ Ω ξ = 0 ∧
      (∀ A, MeasurableSet A → (∀ ll, μs (φ ll) A = 0) → μs ξ A = 0) ∧
      (∀ S : Set (ℝ × ℝ), MeasurableSet S →
        μs ξ {kk | (kk.1, kk.2.1) ∈ S} = cc * volume (S ∩ Q)) := by
  have hproj : Measurable fun kk : ℝ × ℝ × ℝ => (kk.1, kk.2.1) := by fun_prop
  have hpre : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S →
      MeasurableSet {kk : ℝ × ℝ × ℝ | (kk.1, kk.2.1) ∈ S} := fun hS => hproj hS
  obtain ⟨B, weight, hB_meas, hB_disj, hw_meas, hw_int, hB_sum⟩ :=
    exists_flat_weights (fun ll => (μs (φ ll)).map fun kk => (kk.1, kk.2.1))
      (fun ll => Measure.AbsolutelyContinuous.mk fun N hN hnull => by
        rw [Measure.map_apply hproj hN]
        exact hac ll N hN hnull)
      (fun N hN hnull => hfull N hN fun ll => by
        have hll := hnull ll
        rwa [Measure.map_apply hproj hN] at hll) hQ hcc
  have hint : ∀ ll (S : Set (ℝ × ℝ)), MeasurableSet S →
      ∫⁻ kk in {kk : ℝ × ℝ × ℝ | (kk.1, kk.2.1) ∈ S},
        ENNReal.ofReal (weight ll (kk.1, kk.2.1) ^ 2) ∂(μs (φ ll)) = cc * volume (S ∩ B ll) := by
    intro ll S hS
    rw [← hw_int ll S hS, setLIntegral_map hS ((hw_meas ll).pow_const 2).ennreal_ofReal hproj]
    rfl
  have hBfin : ∀ ll, volume (B ll) ≠ ⊤ := by
    intro ll
    refine ne_top_of_le_ne_top hQfin ?_
    have hle := ENNReal.le_tsum (f := fun jj => volume (Set.univ ∩ B jj)) ll
    rw [hB_sum Set.univ MeasurableSet.univ] at hle
    simpa only [Set.univ_inter] using hle
  have hchoice : ∀ ll, ∃ ζ : H, inner ℂ Ω ζ = 0 ∧ ∀ A, MeasurableSet A →
      μs ζ A = ∫⁻ kk in A, ENNReal.ofReal (weight ll (kk.1, kk.2.1) ^ 2) ∂(μs (φ ll)) := by
    intro ll
    refine hweight ll _ ((hw_meas ll).comp hproj) ?_
    have huniv := hint ll Set.univ MeasurableSet.univ
    simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ, Set.univ_inter] at huniv
    rw [huniv]
    exact ENNReal.mul_ne_top hcc (hBfin ll)
  choose ζ hζ_perp hζ_meas using hchoice
  have hζ_spatial : ∀ ll (S : Set (ℝ × ℝ)), MeasurableSet S →
      μs (ζ ll) {kk | (kk.1, kk.2.1) ∈ S} = cc * volume (S ∩ B ll) := fun ll S hS => by
    rw [hζ_meas ll _ (hpre hS), hint ll S hS]
  have hζ_univ : ∀ ll, μs (ζ ll) Set.univ = cc * volume (Set.univ ∩ B ll) := fun ll =>
    hζ_spatial ll Set.univ MeasurableSet.univ
  have hζ_fix : ∀ ll, E {kk | (kk.1, kk.2.1) ∈ B ll} (ζ ll) = ζ ll := by
    intro ll
    refine proj_eq_self htotal hexp hsq (hpre (hB_meas ll)) ?_
    have hcompl := hζ_spatial ll (B ll)ᶜ (hB_meas ll).compl
    rw [Set.compl_inter_self, measure_empty, mul_zero] at hcompl
    exact hcompl
  have horth : ∀ A, MeasurableSet A →
      Pairwise fun ii jj => inner ℂ (E A (ζ ii)) (E A (ζ jj)) = 0 := by
    intro A hA ii jj hij
    rw [← hζ_fix ii, ← hζ_fix jj, ← hinter A _ hA (hpre (hB_meas ii)),
      ← hinter A _ hA (hpre (hB_meas jj))]
    refine hdisj _ _ (hA.inter (hpre (hB_meas ii))) (hA.inter (hpre (hB_meas jj))) ?_ _ _
    rw [Set.disjoint_left]
    rintro kk ⟨-, hii⟩ ⟨-, hjj⟩
    exact Set.disjoint_left.mp (hB_disj hij) hii hjj
  have hE_univ : ∀ ψ, E Set.univ ψ = ψ := fun ψ =>
    proj_eq_self htotal hexp hsq MeasurableSet.univ (by rw [Set.compl_univ, measure_empty])
  have hmass_sum : ∑' ll, μs (ζ ll) Set.univ ≠ ⊤ := by
    simp only [hζ_univ]
    rw [ENNReal.tsum_mul_left, hB_sum Set.univ MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.mul_ne_top hcc hQfin
  have hsummable : Summable ζ := by
    refine summable_of_orthogonal ?_ ?_
    · have huniv := horth Set.univ MeasurableSet.univ
      simpa only [hE_univ] using huniv
    · simp only [← htotal]
      exact ENNReal.summable_toReal hmass_sum
  obtain ⟨ξ, hξ⟩ := hsummable
  have hμξ : ∀ A, MeasurableSet A → μs ξ A = ∑' ll, μs (ζ ll) A := by
    intro A hA
    have hfin : ∑' ll, μs (ζ ll) A ≠ ⊤ :=
      ne_top_of_le_ne_top hmass_sum
        (ENNReal.tsum_le_tsum fun ll => measure_mono (Set.subset_univ A))
    have hleft : HasSum (fun ll => (μs (ζ ll) A).toReal) (μs ξ A).toReal := by
      simp only [← hsq A hA]
      exact hasSum_norm_sq (hξ.mapL (E A)) (horth A hA)
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfin,
      ENNReal.tsum_toReal_eq fun ll => measure_ne_top _ _]
    exact hleft.tsum_eq.symm
  refine ⟨ξ, ?_, fun A hA hnull => ?_, fun S hS => ?_⟩
  · have hinner : HasSum (fun ll => inner ℂ Ω (ζ ll)) (inner ℂ Ω ξ) := hξ.mapL (innerSL ℂ Ω)
    simp only [hζ_perp] at hinner
    exact hinner.unique hasSum_zero
  · rw [hμξ A hA, ENNReal.tsum_eq_zero]
    intro ll
    rw [hζ_meas ll A hA]
    exact setLIntegral_measure_zero A _ (hnull ll)
  · rw [hμξ _ (hpre hS)]
    simp only [hζ_spatial _ S hS]
    rw [ENNReal.tsum_mul_left, hB_sum S hS]

end SpectralCalculus

section SquareIntegrals

/-- Plane waves with momenta in the dual lattice are orthonormal on the square `[-a, a]²`. -/
private lemma fourier_square {a : ℝ} (ha : 0 < a) (z₁ z₂ : ℤ) :
    ((1 / (4 * a ^ 2) : ℝ) : ℂ) * ∫ pp in (Set.Icc (-a) a ×ˢ Set.Icc (-a) a),
      Complex.exp (-Complex.I * (((z₁ : ℝ) * (Real.pi / a) * pp.1 +
        (z₂ : ℝ) * (Real.pi / a) * pp.2 : ℝ) : ℂ)) ∂(volume : Measure (ℝ × ℝ)) =
      if z₁ = 0 ∧ z₂ = 0 then 1 else 0 := by
  have hbase := spatial_fourier_orthonormal_square a ha 0 0 z₁ z₂
  have hle : -a ≤ a := by linarith
  have hint : IntegrableOn (fun pp : ℝ × ℝ => Complex.exp (-Complex.I *
      (((z₁ : ℝ) * (Real.pi / a) * pp.1 + (z₂ : ℝ) * (Real.pi / a) * pp.2 : ℝ) : ℂ)))
      (Set.Icc (-a) a ×ˢ Set.Icc (-a) a) (volume.prod volume) := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    exact Continuous.continuousOn (by fun_prop)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hcond : (z₁ = 0 ∧ z₂ = 0) ↔ ((0 : ℤ) = z₁ ∧ (0 : ℤ) = z₂) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
  simp only [hcond]
  rw [← hbase]
  congr 1
  refine intervalIntegral.integral_congr fun p1 _ => intervalIntegral.integral_congr fun p2 _ => ?_
  unfold spatialPhase
  simp only [Int.cast_zero, zero_mul, zero_div, add_zero, Complex.ofReal_zero, mul_zero, neg_zero,
    Complex.exp_zero, star_one, one_mul]
  congr 1
  push_cast
  ring

/-- The mean of a quadratic polynomial over the square `[-a, a]²`. -/
private lemma quadratic_square {a : ℝ} (ha : 0 < a) (c₀ c₁ : ℝ) :
    (1 / (4 * a ^ 2)) * ∫ pp in (Set.Icc (-a) a ×ˢ Set.Icc (-a) a),
      (c₀ + c₁ * (pp.1 ^ 2 + pp.2 ^ 2)) ∂(volume : Measure (ℝ × ℝ)) =
      c₀ + c₁ * (2 / 3 * a ^ 2) := by
  have hle : -a ≤ a := by linarith
  have hint : IntegrableOn (fun pp : ℝ × ℝ => c₀ + c₁ * (pp.1 ^ 2 + pp.2 ^ 2))
      (Set.Icc (-a) a ×ˢ Set.Icc (-a) a) (volume.prod volume) := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    exact Continuous.continuousOn (by fun_prop)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hinner : ∀ p1 : ℝ, ∫ p2 in (-a)..a, (c₀ + c₁ * (p1 ^ 2 + p2 ^ 2)) =
      (2 * a * c₀ + c₁ * (2 / 3 * a ^ 3)) + (2 * a * c₁) * p1 ^ 2 := by
    intro p1
    have hfun : (fun p2 : ℝ => c₀ + c₁ * (p1 ^ 2 + p2 ^ 2)) =
        fun p2 : ℝ => (c₀ + c₁ * p1 ^ 2) + c₁ * p2 ^ 2 := by
      funext p2
      ring
    rw [hfun, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_pow, smul_eq_mul]
    norm_num
    ring
  simp only [hinner]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow, smul_eq_mul]
  norm_num
  field_simp
  ring

/-- Integrals of functions of the spatial momentum against a flat spectral measure. -/
private lemma integral_flat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (ℝ × ℝ × ℝ)} {a : ℝ}
    (hflat : ∀ S : Set (ℝ × ℝ), MeasurableSet S → μ {kk | (kk.1, kk.2.1) ∈ S} =
      ENNReal.ofReal (1 / (4 * a ^ 2)) * volume (S ∩ Set.Icc (-a) a ×ˢ Set.Icc (-a) a))
    {gg : ℝ × ℝ → F} (hgg : Continuous gg) :
    Integrable (fun kk : ℝ × ℝ × ℝ => gg (kk.1, kk.2.1)) μ ∧
      ∫ kk, gg (kk.1, kk.2.1) ∂μ =
        (1 / (4 * a ^ 2)) • ∫ pp in (Set.Icc (-a) a ×ˢ Set.Icc (-a) a), gg pp ∂volume := by
  have hproj : Measurable fun kk : ℝ × ℝ × ℝ => (kk.1, kk.2.1) := by fun_prop
  have hmap : μ.map (fun kk : ℝ × ℝ × ℝ => (kk.1, kk.2.1)) =
      ENNReal.ofReal (1 / (4 * a ^ 2)) •
        volume.restrict (Set.Icc (-a) a ×ˢ Set.Icc (-a) a) := by
    ext S hS
    rw [Measure.map_apply hproj hS, Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul]
    exact hflat S hS
  have hint : Integrable gg (μ.map fun kk : ℝ × ℝ × ℝ => (kk.1, kk.2.1)) := by
    rw [hmap]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact hgg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine ⟨hint.comp_measurable hproj, ?_⟩
  rw [← integral_map hproj.aemeasurable hint.aestronglyMeasurable, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

/-- Energy bound for a flat spectral measure: the mean energy is at most `y₀`, so the Laplace
transform of the energy is at least `exp (-t y₀)`. -/
private lemma energy_bound {μ : Measure (ℝ × ℝ × ℝ)} [IsFiniteMeasure μ] {a b y₀ tt : ℝ}
    (ha : 0 < a) (hy₀ : 0 < y₀) (hby : b ^ 2 + 2 / 3 * a ^ 2 ≤ y₀ ^ 2) (htt : 0 ≤ tt)
    (hflat : ∀ S : Set (ℝ × ℝ), MeasurableSet S → μ {kk | (kk.1, kk.2.1) ∈ S} =
      ENNReal.ofReal (1 / (4 * a ^ 2)) * volume (S ∩ Set.Icc (-a) a ×ˢ Set.Icc (-a) a))
    (hshell : ∀ᵐ kk ∂μ, 0 ≤ kk.2.2 ∧ kk.2.2 ^ 2 ≤ b ^ 2 + (kk.1 ^ 2 + kk.2.1 ^ 2)) :
    Real.exp (-tt * y₀) ≤ ∫ kk, Real.exp (-tt * kk.2.2) ∂μ := by
  set c₁ : ℝ := -(Real.exp (-tt * y₀) * tt / (2 * y₀)) with hc₁
  set c₀ : ℝ := Real.exp (-tt * y₀) + c₁ * (b ^ 2 - y₀ ^ 2) with hc₀
  obtain ⟨hint, hval⟩ := integral_flat hflat
    (gg := fun pp : ℝ × ℝ => c₀ + c₁ * (pp.1 ^ 2 + pp.2 ^ 2)) (by fun_prop)
  rw [smul_eq_mul, quadratic_square ha] at hval
  have hc₁_nonpos : c₁ ≤ 0 := by
    rw [hc₁]
    have : 0 ≤ Real.exp (-tt * y₀) * tt / (2 * y₀) := by positivity
    linarith
  have hexp_int : Integrable (fun kk : ℝ × ℝ × ℝ => Real.exp (-tt * kk.2.2)) μ := by
    refine Integrable.of_bound (C := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hshell] with kk hkk
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_nonneg htt hkk.1]
  have hlower : c₀ + c₁ * (2 / 3 * a ^ 2) ≤ ∫ kk, Real.exp (-tt * kk.2.2) ∂μ := by
    rw [← hval]
    refine integral_mono_ae hint hexp_int ?_
    filter_upwards [hshell] with kk hkk
    have hsplit : Real.exp (-tt * kk.2.2) =
        Real.exp (-tt * y₀) * Real.exp (-tt * (kk.2.2 - y₀)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have htangent : 1 - tt * (kk.2.2 - y₀) ≤ Real.exp (-tt * (kk.2.2 - y₀)) := by
      have hadd := Real.add_one_le_exp (-tt * (kk.2.2 - y₀))
      linarith
    have hmean : kk.2.2 - y₀ ≤ (b ^ 2 + (kk.1 ^ 2 + kk.2.1 ^ 2) - y₀ ^ 2) / (2 * y₀) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (kk.2.2 - y₀), hkk.2]
    have hstep : 1 - tt * ((b ^ 2 + (kk.1 ^ 2 + kk.2.1 ^ 2) - y₀ ^ 2) / (2 * y₀)) ≤
        Real.exp (-tt * (kk.2.2 - y₀)) := by
      have := mul_le_mul_of_nonneg_left hmean htt
      linarith
    change c₀ + c₁ * (kk.1 ^ 2 + kk.2.1 ^ 2) ≤ Real.exp (-tt * kk.2.2)
    rw [hsplit]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le)
    rw [hc₀, hc₁]
    field_simp
    ring
  refine le_trans ?_ hlower
  rw [hc₀]
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hc₁_nonpos (sub_nonpos.mpr hby)]

end SquareIntegrals

section MassSpectrum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H)} {μs : H → Measure (ℝ × ℝ × ℝ)}

/-- Twice a small positive number is eventually below any positive level. -/
private lemma eventually_two_mul_le {level : ℝ} (hlevel : 0 < level) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 * δ ≤ level := by
  filter_upwards [Ioo_mem_nhdsGT (half_pos hlevel)] with δ hδ
  linarith [hδ.2]

/-- **Finite mass spectrum from a uniform cap.** If at most `N_cap` pairwise disjoint mass sets in
`[m, b₂]` can carry nonzero vectors orthogonal to `Ω`, then the mass spectrum in `[m, b]`, `b < b₂`,
is a finite set of eigenvalues. -/
private lemma finite_mass_spectrum [∀ ψ, IsFiniteMeasure (μs ψ)]
    (hsq : ∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μs ψ A).toReal)
    (hinter : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ))
    {Ω : H} (hperp : ∀ A, MeasurableSet A → ∀ ψ, inner ℂ Ω ψ = 0 → inner ℂ Ω (E A ψ) = 0)
    {mass : ℝ × ℝ × ℝ → ℝ} (hmass : Measurable mass) {m b b₂ : ℝ} (hmb : m ≤ b) (hbb₂ : b < b₂)
    (hlow : ∀ ψ, inner ℂ Ω ψ = 0 → μs ψ {kk | mass kk < m} = 0) {N_cap : ℕ}
    (hcap : ∀ (n : ℕ) (I : Fin n → Set ℝ) (ψ : Fin n → H),
      (∀ jj, MeasurableSet (I jj) ∧ I jj ⊆ Set.Icc m b₂) →
      (∀ ii jj, ii ≠ jj → Disjoint (I ii) (I jj)) →
      (∀ jj, inner ℂ Ω (ψ jj) = 0 ∧ ψ jj ≠ 0 ∧ μs (ψ jj) {kk | mass kk ∉ I jj} = 0) →
      n ≤ N_cap)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ ψ : H, inner ℂ Ω ψ = 0 ∧ ψ ≠ 0 ∧
      μs ψ {kk | mass kk ∉ Set.Icc m (m + ε)} = 0) :
    ∃ F_b : Finset ℝ,
      (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
      m ∈ F_b ∧
      (∀ ψ : H, inner ℂ Ω ψ = 0 →
        μs ψ {kk | m ≤ mass kk ∧ mass kk ≤ b ∧ mass kk ∉ (F_b : Set ℝ)} = 0) ∧
      (∀ lam ∈ F_b, ∃ ψ : H, inner ℂ Ω ψ = 0 ∧ ψ ≠ 0 ∧ μs ψ {kk | mass kk ≠ lam} = 0) := by
  classical
  set b₁ : ℝ := (b + b₂) / 2 with hb₁
  have hbb₁ : b < b₁ := by rw [hb₁]; linarith
  have hb₁b₂ : b₁ < b₂ := by rw [hb₁]; linarith
  set G : Set ℝ := {lam | lam ∈ Set.Icc m b₁ ∧ ∀ δ : ℝ, 0 < δ → ∃ ψ : H, inner ℂ Ω ψ = 0 ∧
    ψ ≠ 0 ∧ μs ψ {kk | mass kk ∉ Set.Ioo (lam - δ) (lam + δ)} = 0} with hG
  -- every finite part of the enlarged mass spectrum has at most `N_cap` points
  have hcard : ∀ S : Finset ℝ, (S : Set ℝ) ⊆ G → S.card ≤ N_cap := by
    intro S hS
    have hsep : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ pair ∈ S.offDiag, 2 * δ ≤ |pair.1 - pair.2| := by
      rw [Filter.eventually_all_finset]
      intro pair hpair
      exact eventually_two_mul_le (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hpair).2.2))
    obtain ⟨δ, ⟨hδsep, hδb⟩, hδ⟩ := ((hsep.and (eventually_two_mul_le (sub_pos.mpr hb₁b₂))).and
      self_mem_nhdsWithin).exists
    have hδ0 : (0 : ℝ) < δ := hδ
    set point : Fin S.card → ℝ := fun jj => (S.equivFin.symm jj : ℝ) with hpoint
    have hpoint_mem : ∀ jj, point jj ∈ S := fun jj => (S.equivFin.symm jj).2
    choose ψ hψ_perp hψ_ne hψ_null using fun jj => (hS (hpoint_mem jj)).2 δ hδ0
    refine hcap S.card (fun jj => Set.Ioo (point jj - δ) (point jj + δ) ∩ Set.Ici m) ψ
      (fun jj => ⟨measurableSet_Ioo.inter measurableSet_Ici, ?_⟩) (fun ii jj hij => ?_)
      (fun jj => ⟨hψ_perp jj, hψ_ne jj, ?_⟩)
    · rintro xx ⟨hxx, hmx⟩
      have hle : point jj ≤ b₁ := (hS (hpoint_mem jj)).1.2
      exact ⟨hmx, by linarith [hxx.2]⟩
    · rw [Set.disjoint_left]
      rintro xx ⟨hii, -⟩ ⟨hjj, -⟩
      have hne : point ii ≠ point jj := fun heq =>
        hij (S.equivFin.symm.injective (Subtype.ext heq))
      have hfar := hδsep (point ii, point jj)
        (Finset.mem_offDiag.mpr ⟨hpoint_mem ii, hpoint_mem jj, hne⟩)
      have hclose : |point ii - point jj| < 2 * δ := by
        rw [abs_lt]
        constructor <;> linarith [hii.1, hii.2, hjj.1, hjj.2]
      exact absurd hfar (not_le.mpr hclose)
    · refine measure_mono_null (fun kk hkk => ?_)
        (measure_union_null (hψ_null jj) (hlow (ψ jj) (hψ_perp jj)))
      by_cases hmem : mass kk ∈ Set.Ioo (point jj - δ) (point jj + δ)
      · by_cases hlt : mass kk < m
        · exact Or.inr hlt
        · exact (hkk ⟨hmem, not_lt.mp hlt⟩).elim
      · exact Or.inl hmem
  have hfin : G.Finite := by
    by_contra hinf
    obtain ⟨S, hSG, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (N_cap + 1)
    have := hcard S hSG
    omega
  -- off the enlarged mass spectrum there is no spectral mass in `[m, b₁]`
  have hoff : ∀ ψ, inner ℂ Ω ψ = 0 → μs ψ {kk | mass kk ∈ Set.Icc m b₁ \ G} = 0 := by
    intro ψ hψ
    have hmeasG : MeasurableSet (Set.Icc m b₁ \ G) := measurableSet_Icc.diff hfin.measurableSet
    have hmap : (μs ψ).map mass (Set.Icc m b₁ \ G) = 0 := by
      refine measure_null_of_locally_null _ fun xx hxx => ?_
      have hnot : ¬ ∀ δ : ℝ, 0 < δ → ∃ ψ : H, inner ℂ Ω ψ = 0 ∧
          ψ ≠ 0 ∧ μs ψ {kk | mass kk ∉ Set.Ioo (xx - δ) (xx + δ)} = 0 :=
        fun hall => hxx.2 ⟨hxx.1, hall⟩
      push Not at hnot
      obtain ⟨δ, hδ, hnone⟩ := hnot
      refine ⟨Set.Ioo (xx - δ) (xx + δ), mem_nhdsWithin_of_mem_nhds
        (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
      rw [Measure.map_apply hmass measurableSet_Ioo]
      have hAmeas : MeasurableSet (mass ⁻¹' Set.Ioo (xx - δ) (xx + δ)) := hmass measurableSet_Ioo
      by_contra hne
      refine hnone (E (mass ⁻¹' Set.Ioo (xx - δ) (xx + δ)) ψ) (hperp _ hAmeas ψ hψ)
        (fun hzero => hne ((proj_eq_zero_iff hsq hAmeas ψ).mp hzero)) ?_
      change μs _ (mass ⁻¹' Set.Ioo (xx - δ) (xx + δ))ᶜ = 0
      rw [← proj_eq_zero_iff hsq hAmeas.compl, ← hinter _ _ hAmeas.compl hAmeas,
        Set.compl_inter_self, proj_eq_zero_iff hsq MeasurableSet.empty, measure_empty]
    rwa [Measure.map_apply hmass hmeasG] at hmap
  refine ⟨hfin.toFinset.filter (· ≤ b), fun lam hlam => ?_, ?_, fun ψ hψ => ?_, fun lam hlam => ?_⟩
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hlam
    exact ⟨hlam.1.1.1, hlam.2⟩
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨⟨⟨le_rfl, by linarith⟩, fun δ hδ => ?_⟩, hmb⟩
    obtain ⟨ψ, hψ_perp, hψ_ne, hψ_null⟩ := hnear (δ / 2) (by linarith)
    have hsub : {kk | mass kk ∉ Set.Ioo (m - δ) (m + δ)} ⊆
        {kk | mass kk ∉ Set.Icc m (m + δ / 2)} := fun kk hkk hmem =>
      hkk ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    exact ⟨ψ, hψ_perp, hψ_ne, measure_mono_null hsub hψ_null⟩
  · refine measure_mono_null (fun kk hkk => ?_) (hoff ψ hψ)
    obtain ⟨hmk, hkb, hnot⟩ := hkk
    refine ⟨⟨hmk, by linarith⟩, fun hmem => hnot ?_⟩
    rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨hmem, hkb⟩
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hlam
    have hsep : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ yy ∈ hfin.toFinset.erase lam, 2 * δ ≤ |yy - lam| := by
      rw [Filter.eventually_all_finset]
      intro yy hyy
      exact eventually_two_mul_le (abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hyy)))
    obtain ⟨δ, ⟨hδsep, hδb⟩, hδ⟩ := ((hsep.and (eventually_two_mul_le (sub_pos.mpr hbb₁))).and
      self_mem_nhdsWithin).exists
    have hδ0 : (0 : ℝ) < δ := hδ
    obtain ⟨ψ, hψ_perp, hψ_ne, hψ_null⟩ := hlam.1.2 δ hδ0
    refine ⟨ψ, hψ_perp, hψ_ne, measure_mono_null (fun kk hkk => ?_)
      (measure_union_null (measure_union_null hψ_null (hlow ψ hψ_perp)) (hoff ψ hψ_perp))⟩
    by_cases hmem : mass kk ∈ Set.Ioo (lam - δ) (lam + δ)
    · by_cases hlt : mass kk < m
      · exact Or.inl (Or.inr hlt)
      · refine Or.inr ⟨⟨not_lt.mp hlt, by linarith [hmem.2, hlam.2]⟩, fun hkG => ?_⟩
        have hfar := hδsep (mass kk)
          (Finset.mem_erase.mpr ⟨hkk, hfin.mem_toFinset.mpr hkG⟩)
        have hclose : |mass kk - lam| < 2 * δ := by
          rw [abs_lt]
          constructor <;> linarith [hmem.1, hmem.2]
        exact absurd hfar (not_le.mpr hclose)
    · exact Or.inl (Or.inl hmem)

end MassSpectrum

/-- Two strongly continuous families, the outer one isometric, compose jointly continuously. -/
private lemma continuous_boosts {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {B₁ B₂ : ℝ → (H →L[ℂ] H)} (hnorm : ∀ η ψ, ‖B₁ η ψ‖ = ‖ψ‖)
    (hcont₁ : ∀ ψ, Continuous (fun η => B₁ η ψ)) (hcont₂ : ∀ ψ, Continuous (fun η => B₂ η ψ))
    (ψ : H) : Continuous fun η : ℝ × ℝ => B₁ η.1 (B₂ η.2 ψ) := by
  rw [continuous_iff_continuousAt]
  intro η₀
  have hsmall : Filter.Tendsto (fun η : ℝ × ℝ => B₁ η.1 (B₂ η.2 ψ - B₂ η₀.2 ψ)) (nhds η₀)
      (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hnorm]
    have hdiff := ((((hcont₂ ψ).comp continuous_snd).tendsto η₀).sub_const (B₂ η₀.2 ψ)).norm
    simpa only [Function.comp_apply, sub_self, norm_zero] using hdiff
  have hmain : Filter.Tendsto (fun η : ℝ × ℝ => B₁ η.1 (B₂ η₀.2 ψ)) (nhds η₀)
      (nhds (B₁ η₀.1 (B₂ η₀.2 ψ))) := ((hcont₁ _).comp continuous_fst).tendsto η₀
  have hsum := hsmall.add hmain
  change Filter.Tendsto (fun η : ℝ × ℝ => B₁ η.1 (B₂ η.2 ψ)) (nhds η₀)
    (nhds (B₁ η₀.1 (B₂ η₀.2 ψ)))
  simpa only [map_sub, sub_add_cancel, zero_add] using hsum

/-- **Section 5.2, Steps 7', 8'a, 8'b, 8'c (Lemma 5.2 without direct integrals) and Proposition 5.3
for the reconstructed theory.**
Given a complex Hilbert space `H` with unit vacuum `Ω`, strongly continuous unitary translations
`U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)`, contraction semigroup `R : ℝ → (H →L[ℂ] H)` (`t ≥ 0`), strongly
continuous unitary boosts `B₁, B₂ : ℝ → (H →L[ℂ] H)` fixing `Ω`, and the textbook joint spectral
measure `E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H)` of `(P₁, P₂, H)` (with finite spectral measures
`μ_ψ(A) = (⟪ψ, E A ψ⟫).re`, supported on the closed forward cone, on `k⁰ ≥ m` for `ψ ⊥ Ω`,
covariant under `B₁, B₂`, and functional calculus `op : ∀ ψ, L²(μ_ψ) → H` sending `1_A` to `E A ψ`):
1. **(Step 7')** For every `ψ ⊥ Ω`, `μ_ψ {k | k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) < m ^ 2} = 0`;
2. **(Step 8'a)** For every `ψ ⊥ Ω` and every Lebesgue-null measurable `N ⊆ ℝ × ℝ`,
 `E {k | (k.1, k.2.1) ∈ N} ψ = 0`;
3. **(Step 8'b)** For every `ψ ⊥ Ω` with `ψ ≠ 0`, measurable `I ⊆ Set.Ici m` with
 `μ_ψ {k | mass(k) ∉ I} = 0`, and `a > 0`, there exists `ξ ⊥ Ω` with `μ_ξ {k | mass(k) ∉ I} = 0`,
 `μ_ξ {k | a < |k.1| ∨ a < |k.2.1|} = 0`, and
 `∀ x : ℝ × ℝ, ⟪ξ, U (x.1, x.2, 0) ξ⟫ = (1 / (4 * a^2)) * ∫ p in [-a,a]², exp(-i (x₁ p₁ + x₂ p₂)) dp`;
4. **(Step 8'c — Lemma 5.2)** For any `m ≤ b < y₀`, `a > 0` with `b² + 2a² ≤ y₀²`, and any `n`
 nonzero vectors `ψ : Fin n → H` orthogonal to `Ω` supported on pairwise disjoint measurable
 mass sets `I : Fin n → Set ℝ` (`I j ⊆ Set.Icc m b`), there exist `ξ : Fin n → H` with
 orthonormal `(π/a) ℤ²` spatial translates and `∀ t ≥ 0, ∀ j, exp(-t y₀) ≤ (⟪ξ j, R t (ξ j)⟫).re`;
5. **(Proposition 5.3 from Step 9' cap)** Given a uniform cap `N_cap : ℕ` on flat-vector families
 at `(y₀, a)` (from Step 9' via the embedding `j : H_W → H_OS`), and vectors with mass arbitrarily
 close to `m` (from Theorem F's `sSup R_linear = m`):
 - there is a finite set `F_b : Finset ℝ` (`∀ λ ∈ F_b, m ≤ λ ∧ λ ≤ b`) such that
 `∀ ψ ⊥ Ω, μ_ψ {k | m ≤ mass(k) ∧ mass(k) ≤ b ∧ mass(k) ∉ (F_b : Set ℝ)} = 0` and
 every `λ ∈ F_b` has a nonzero `ψ ⊥ Ω` with `μ_ψ {k | mass(k) ≠ λ} = 0`;
 - `m ∈ F_b`. -/
theorem sec5_steps7p_8p_lemma52_and_prop53_without_direct_integral_proof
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
            μ_spec ψ {k | mass k ≠ lam} = 0)) := by
  intro Λ₁ Λ₂ mink mass ForwardCone hU0 hUadd hUnorm hB₁norm hB₂norm hB₁cont hB₂cont hB₁Ω hB₂Ω
    hB₁cov hB₂cov hexp hsq hinter hdisj hUcomm _hRcomm hperp hUchar hRchar hcone hgap hfc
  -- measurability
  have hΛ₁ : ∀ η, Measurable (Λ₁ η) := fun η => by
    change Measurable fun kk : ℝ × ℝ × ℝ =>
      (Real.cosh η * kk.1 + Real.sinh η * kk.2.2, kk.2.1, Real.sinh η * kk.1 + Real.cosh η * kk.2.2)
    fun_prop
  have hΛ₂ : ∀ η, Measurable (Λ₂ η) := fun η => by
    change Measurable fun kk : ℝ × ℝ × ℝ =>
      (kk.1, Real.cosh η * kk.2.1 + Real.sinh η * kk.2.2,
        Real.sinh η * kk.2.1 + Real.cosh η * kk.2.2)
    fun_prop
  have hmass_meas : Measurable mass := by
    change Measurable fun kk : ℝ × ℝ × ℝ => Real.sqrt (kk.2.2 ^ 2 - (kk.1 ^ 2 + kk.2.1 ^ 2))
    fun_prop
  have hspatial : ∀ {N : Set (ℝ × ℝ)}, MeasurableSet N →
      MeasurableSet {kk : ℝ × ℝ × ℝ | (kk.1, kk.2.1) ∈ N} := fun {N} hN =>
    (show Measurable fun kk : ℝ × ℝ × ℝ => (kk.1, kk.2.1) by fun_prop) hN
  -- total mass of the spectral measures, and boosts of vectors orthogonal to the vacuum
  have htotal : ∀ ψ, (μ_spec ψ Set.univ).toReal = ‖ψ‖ ^ 2 := by
    intro ψ
    have hchar := hUchar ψ (0, 0, 0)
    have hone : ∀ kk, Complex.exp (Complex.I * ((mink kk (0, 0, 0) : ℝ) : ℂ)) = 1 := by
      intro kk
      have hzero : mink kk (0, 0, 0) = 0 := by
        change kk.2.2 * 0 - kk.1 * 0 - kk.2.1 * 0 = 0
        ring
      rw [hzero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hself : inner ℂ ψ ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    simp only [hone, integral_const, hU0, ContinuousLinearMap.id_apply, hself,
      Complex.real_smul, mul_one, Measure.real] at hchar
    exact (Complex.ofReal_injective hchar).symm
  have hperpB : ∀ η₁ η₂ ψ, inner ℂ Ω ψ = 0 → inner ℂ Ω (B₁ η₁ (B₂ η₂ ψ)) = 0 := by
    intro η₁ η₂ ψ hψ
    have h1 := inner_map_of_norm (B₁ η₁) (hB₁norm η₁) Ω (B₂ η₂ ψ)
    have h2 := inner_map_of_norm (B₂ η₂) (hB₂norm η₂) Ω ψ
    rw [hB₁Ω] at h1
    rw [hB₂Ω] at h2
    rw [h1, h2, hψ]
  have hboost : ∀ η₁ η₂ ψ A, MeasurableSet A →
      μ_spec (B₁ η₁ (B₂ η₂ ψ)) A = μ_spec ψ {kk | Λ₁ η₁ (Λ₂ η₂ kk) ∈ A} := by
    intro η₁ η₂ ψ A hA
    rw [hB₁cov, hB₂cov, Measure.map_apply (hΛ₁ η₁) hA, Measure.map_apply (hΛ₂ η₂) (hΛ₁ η₁ hA)]
    rfl
  -- Step 7'
  have hstep7 : ∀ ψ, inner ℂ Ω ψ = 0 →
      μ_spec ψ {kk | kk.2.2 ^ 2 - (kk.1 ^ 2 + kk.2.1 ^ 2) < m ^ 2} = 0 := by
    intro ψ hψ
    have hrat : ∀ qq : ℚ × ℚ,
        μ_spec ψ {kk | (Λ₁ (qq.1 : ℝ) (Λ₂ (qq.2 : ℝ) kk)).2.2 < m} = 0 := by
      intro qq
      have hlow := hgap _ (hperpB qq.1 qq.2 ψ hψ)
      rwa [hboost _ _ _ _ (measurableSet_lt (by fun_prop) measurable_const)] at hlow
    refine measure_mono_null (fun kk hkk => ?_)
      (measure_union_null (hcone ψ) (measure_iUnion_null hrat))
    by_cases hkc : kk ∈ ForwardCone
    · obtain ⟨q₁, q₂, hqq⟩ := exists_rat_boost_lt hm hkc.1 hkc.2 hkk
      exact Or.inr (Set.mem_iUnion.mpr ⟨(q₁, q₂), hqq⟩)
    · exact Or.inl hkc
  have htime : ∀ ψ, inner ℂ Ω ψ = 0 →
      ∀ᵐ kk ∂(μ_spec ψ), 0 < kk.2.2 ∧ kk.1 ^ 2 + kk.2.1 ^ 2 < kk.2.2 ^ 2 := by
    intro ψ hψ
    have hfwd : ∀ᵐ kk ∂(μ_spec ψ), kk ∈ ForwardCone := hcone ψ
    have habove : ∀ᵐ kk ∂(μ_spec ψ), ¬ (kk.2.2 ^ 2 - (kk.1 ^ 2 + kk.2.1 ^ 2) < m ^ 2) := by
      rw [ae_iff]
      simpa only [not_not] using hstep7 ψ hψ
    filter_upwards [hfwd, habove] with kk hk1 hk2
    have hlt : kk.1 ^ 2 + kk.2.1 ^ 2 < kk.2.2 ^ 2 := by
      nlinarith [pow_pos hm 2]
    refine ⟨lt_of_le_of_ne hk1.1 fun hzero => ?_, hlt⟩
    rw [← hzero] at hlt
    nlinarith [sq_nonneg kk.1, sq_nonneg kk.2.1]
  have hjoint : ∀ (A : Set (ℝ × ℝ × ℝ)) (ψ : H),
      Continuous fun η : ℝ × ℝ => E A (B₁ η.1 (B₂ η.2 ψ)) := fun A ψ =>
    (E A).continuous.comp (continuous_boosts hB₁norm hB₁cont hB₂cont ψ)
  -- Step 8'a
  have hstep8a : ∀ ψ, inner ℂ Ω ψ = 0 → ∀ N : Set (ℝ × ℝ), MeasurableSet N → volume N = 0 →
      μ_spec ψ {kk | (kk.1, kk.2.1) ∈ N} = 0 := by
    intro ψ hψ N hN hnull
    have hae := (ae_boost_null_iff (μ_spec ψ) (htime ψ hψ) hN).mpr
      (Filter.Eventually.of_forall fun _ => hnull)
    have hzero : (fun η : ℝ × ℝ => E {kk | (kk.1, kk.2.1) ∈ N} (B₁ η.1 (B₂ η.2 ψ))) =
        fun _ => 0 := by
      refine (Continuous.ae_eq_iff_eq volume (hjoint _ ψ) continuous_const).mp ?_
      filter_upwards [hae] with η hη
      rw [proj_eq_zero_iff hsq (hspatial hN), hboost _ _ _ _ (hspatial hN)]
      exact hη
    have horigin := congrFun hzero (0, 0)
    rw [proj_eq_zero_iff hsq (hspatial hN), hboost _ _ _ _ (hspatial hN)] at horigin
    have hid : ∀ kk, Λ₁ 0 (Λ₂ 0 kk) = kk := by
      intro kk
      change (Real.cosh 0 * kk.1 + Real.sinh 0 * (Real.sinh 0 * kk.2.1 + Real.cosh 0 * kk.2.2),
        Real.cosh 0 * kk.2.1 + Real.sinh 0 * kk.2.2,
        Real.sinh 0 * kk.1 + Real.cosh 0 * (Real.sinh 0 * kk.2.1 + Real.cosh 0 * kk.2.2)) = kk
      simp only [Real.cosh_zero, Real.sinh_zero, one_mul, zero_mul, add_zero, zero_add]
    simp only [hid] at horigin
    exact horigin
  have hmassinv : ∀ η₁ η₂ kk, mass (Λ₁ η₁ (Λ₂ η₂ kk)) = mass kk := by
    intro η₁ η₂ kk
    refine congrArg Real.sqrt ?_
    change (Real.sinh η₁ * kk.1 + Real.cosh η₁ *
          (Real.sinh η₂ * kk.2.1 + Real.cosh η₂ * kk.2.2)) ^ 2 -
        ((Real.cosh η₁ * kk.1 + Real.sinh η₁ *
          (Real.sinh η₂ * kk.2.1 + Real.cosh η₂ * kk.2.2)) ^ 2 +
        (Real.cosh η₂ * kk.2.1 + Real.sinh η₂ * kk.2.2) ^ 2) =
      kk.2.2 ^ 2 - (kk.1 ^ 2 + kk.2.1 ^ 2)
    linear_combination ((Real.sinh η₂ * kk.2.1 + Real.cosh η₂ * kk.2.2) ^ 2 - kk.1 ^ 2) *
      Real.cosh_sq η₁ + (kk.2.2 ^ 2 - kk.2.1 ^ 2) * Real.cosh_sq η₂
  -- Step 8'b, in terms of the spatial marginal of the spectral measure
  have hstep8b : ∀ ψ, inner ℂ Ω ψ = 0 → ψ ≠ 0 → ∀ a : ℝ, 0 < a →
      ∃ ξ : H, inner ℂ Ω ξ = 0 ∧
        (∀ I : Set ℝ, MeasurableSet I → μ_spec ψ {kk | mass kk ∉ I} = 0 →
          μ_spec ξ {kk | mass kk ∉ I} = 0) ∧
        (∀ S : Set (ℝ × ℝ), MeasurableSet S → μ_spec ξ {kk | (kk.1, kk.2.1) ∈ S} =
          ENNReal.ofReal (1 / (4 * a ^ 2)) *
            volume (S ∩ Set.Icc (-a) a ×ˢ Set.Icc (-a) a)) := by
    intro ψ hψ hψne a _ha
    obtain ⟨qq, hqq⟩ := exists_surjective_nat (ℚ × ℚ)
    obtain ⟨ξ, hξ_perp, hξ_null, hξ_flat⟩ := exists_flat_vector (Ω := Ω)
      (φ := fun ll => B₁ ((qq ll).1 : ℝ) (B₂ ((qq ll).2 : ℝ) ψ))
      htotal hexp hsq hinter hdisj
      (fun ll weight hw_meas hw_fin =>
        exists_weighted_vector (hperpB _ _ ψ hψ) (hfc _) hw_meas hw_fin)
      (fun ll N hN hnull => hstep8a _ (hperpB _ _ ψ hψ) N hN hnull)
      (fun N hN hnull => by
        have hzero : (fun η : ℝ × ℝ => E {kk | (kk.1, kk.2.1) ∈ N} (B₁ η.1 (B₂ η.2 ψ))) =
            fun _ => 0 := by
          have hdense : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
            Rat.denseRange_cast.prodMap Rat.denseRange_cast
          refine hdense.equalizer (hjoint _ ψ) continuous_const (funext fun pair => ?_)
          obtain ⟨ll, rfl⟩ := hqq pair
          exact (proj_eq_zero_iff hsq (hspatial hN) _).mpr (hnull ll)
        have hae := (ae_boost_null_iff (μ_spec ψ) (htime ψ hψ) hN).mp
          (Filter.Eventually.of_forall fun η => by
            have hη := congrFun hzero η
            rw [proj_eq_zero_iff hsq (hspatial hN), hboost _ _ _ _ (hspatial hN)] at hη
            exact hη)
        by_contra hne
        have huniv : μ_spec ψ Set.univ = 0 := by
          rw [ae_iff] at hae
          simpa only [hne, not_false_eq_true, Set.ofPred_true] using hae
        have hnorm := htotal ψ
        rw [huniv, ENNReal.toReal_zero] at hnorm
        exact hψne (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hnorm.symm)))
      (Q := Set.Icc (-a) a ×ˢ Set.Icc (-a) a) (measurableSet_Icc.prod measurableSet_Icc)
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
      (cc := ENNReal.ofReal (1 / (4 * a ^ 2))) ENNReal.ofReal_ne_top
    refine ⟨ξ, hξ_perp, fun I hI hnull => ?_, hξ_flat⟩
    have hmeas : MeasurableSet {kk | mass kk ∉ I} := hmass_meas hI.compl
    refine hξ_null _ hmeas fun ll => ?_
    rw [hboost _ _ _ _ hmeas]
    simpa only [Set.mem_ofPred_eq, hmassinv] using hnull
  have hchar : ∀ (ξ : H) (a : ℝ), 0 < a →
      (∀ S : Set (ℝ × ℝ), MeasurableSet S → μ_spec ξ {kk | (kk.1, kk.2.1) ∈ S} =
        ENNReal.ofReal (1 / (4 * a ^ 2)) * volume (S ∩ Set.Icc (-a) a ×ˢ Set.Icc (-a) a)) →
      ∀ xx : ℝ × ℝ, inner ℂ ξ (U (xx.1, xx.2, 0) ξ) = ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
        ∫ pp in (Set.Icc (-a) a ×ˢ Set.Icc (-a) a),
          Complex.exp (-Complex.I * ((xx.1 * pp.1 + xx.2 * pp.2 : ℝ) : ℂ)) ∂volume := by
    intro ξ a _ha hflat xx
    have hval := (integral_flat hflat (gg := fun pp : ℝ × ℝ =>
      Complex.exp (-Complex.I * ((xx.1 * pp.1 + xx.2 * pp.2 : ℝ) : ℂ))) (by fun_prop)).2
    rw [Complex.real_smul] at hval
    rw [hUchar, ← hval]
    refine integral_congr_ae (Filter.Eventually.of_forall fun kk => ?_)
    change Complex.exp (Complex.I *
        ((kk.2.2 * 0 - kk.1 * xx.1 - kk.2.1 * xx.2 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((xx.1 * kk.1 + xx.2 * kk.2.1 : ℝ) : ℂ))
    congr 1
    push_cast
    ring
  -- Step 8'c with the sharper mean-energy condition `b² + (2/3) a² ≤ y₀²`
  have hstep8c : ∀ (b y₀ a : ℝ), 0 < y₀ → 0 < a → b ^ 2 + 2 / 3 * a ^ 2 ≤ y₀ ^ 2 →
      ∀ (n : ℕ) (I : Fin n → Set ℝ) (ψ : Fin n → H),
        (∀ jj, MeasurableSet (I jj) ∧ I jj ⊆ Set.Icc m b) →
        (∀ ii jj, ii ≠ jj → Disjoint (I ii) (I jj)) →
        (∀ jj, inner ℂ Ω (ψ jj) = 0 ∧ ψ jj ≠ 0 ∧ μ_spec (ψ jj) {kk | mass kk ∉ I jj} = 0) →
        ∃ ξ : Fin n → H,
          (∀ jj, inner ℂ Ω (ξ jj) = 0 ∧ μ_spec (ξ jj) {kk | mass kk ∉ I jj} = 0) ∧
          (∀ (j k : Fin n) (x y : ℤ × ℤ),
            inner ℂ (U ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a), 0) (ξ j))
              (U ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a), 0) (ξ k)) =
            if j = k ∧ x = y then 1 else 0) ∧
          (∀ (t : ℝ), 0 ≤ t → ∀ j,
            Real.exp (-t * y₀) ≤ (inner ℂ (ξ j) (R t (ξ j)) : ℂ).re) := by
    intro b y₀ a hy₀ ha hby n I ψ hI hIdisj hψ
    choose ξ hξ_perp hξ_mass hξ_flat using fun jj =>
      hstep8b (ψ jj) (hψ jj).1 (hψ jj).2.1 a ha
    have hξ_null : ∀ jj, μ_spec (ξ jj) {kk | mass kk ∉ I jj} = 0 := fun jj =>
      hξ_mass jj (I jj) (hI jj).1 (hψ jj).2.2
    have hM : ∀ jj, MeasurableSet (mass ⁻¹' I jj) := fun jj => hmass_meas (hI jj).1
    have hfix : ∀ jj, E (mass ⁻¹' I jj) (ξ jj) = ξ jj := fun jj =>
      proj_eq_self htotal hexp hsq (hM jj) (hξ_null jj)
    refine ⟨ξ, fun jj => ⟨hξ_perp jj, hξ_null jj⟩, fun j k x y => ?_, fun t ht j => ?_⟩
    · have hshift : U ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a), 0) (ξ k) =
          U ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a), 0)
            (U (((y.1 - x.1 : ℤ) : ℝ) * (Real.pi / a),
              ((y.2 - x.2 : ℤ) : ℝ) * (Real.pi / a), 0) (ξ k)) := by
        rw [← hUadd]
        congr 2
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change (y.1 : ℝ) * (Real.pi / a) =
            (x.1 : ℝ) * (Real.pi / a) + ((y.1 - x.1 : ℤ) : ℝ) * (Real.pi / a)
          push_cast
          ring
        · change (y.2 : ℝ) * (Real.pi / a) =
            (x.2 : ℝ) * (Real.pi / a) + ((y.2 - x.2 : ℤ) : ℝ) * (Real.pi / a)
          push_cast
          ring
        · change (0 : ℝ) = 0 + 0
          ring
      rw [hshift, inner_map_of_norm _ (hUnorm _)]
      by_cases hjk : j = k
      · subst hjk
        have hcond : (j = j ∧ x = y) ↔ (y.1 - x.1 = 0 ∧ y.2 - x.2 = 0) := by
          rw [Prod.ext_iff]
          constructor
          · rintro ⟨-, h1, h2⟩
            omega
          · rintro ⟨h1, h2⟩
            exact ⟨rfl, by omega, by omega⟩
        rw [if_congr hcond rfl rfl, ← fourier_square ha (y.1 - x.1) (y.2 - x.2)]
        exact hchar (ξ j) a ha (hξ_flat j)
          (((y.1 - x.1 : ℤ) : ℝ) * (Real.pi / a), ((y.2 - x.2 : ℤ) : ℝ) * (Real.pi / a))
      · rw [ite_eq_right fun hand => hjk hand.1]
        have hzero := hdisj _ _ (hM j) (hM k) ((hIdisj j k hjk).preimage mass) (ξ j)
          (U (((y.1 - x.1 : ℤ) : ℝ) * (Real.pi / a),
            ((y.2 - x.2 : ℤ) : ℝ) * (Real.pi / a), 0) (ξ k))
        rwa [hfix j, ← hUcomm _ (hM k), hfix k] at hzero
    · rw [hRchar _ t ht, Complex.ofReal_re]
      refine energy_bound (b := b) ha hy₀ hby ht (hξ_flat j) ?_
      have hfwd : ∀ᵐ kk ∂(μ_spec (ξ j)), kk ∈ ForwardCone := hcone (ξ j)
      have hin : ∀ᵐ kk ∂(μ_spec (ξ j)), mass kk ∈ I j := hξ_null j
      filter_upwards [hfwd, hin] with kk hk1 hk2
      refine ⟨hk1.1, ?_⟩
      have hle : mass kk ≤ b := ((hI j).2 hk2).2
      have hnonneg : 0 ≤ mass kk := Real.sqrt_nonneg _
      have hmsq : mass kk ^ 2 = kk.2.2 ^ 2 - (kk.1 ^ 2 + kk.2.1 ^ 2) :=
        Real.sq_sqrt (sub_nonneg.mpr hk1.2)
      have hsqle := pow_le_pow_left₀ hnonneg hle 2
      linarith
  refine ⟨hstep7, fun ψ hψ N hN hnull => ?_, fun ψ hψ hψne I hI _ hnull a ha => ?_,
    fun b y₀ a _ hy₀ ha hby n I ψ hI hIdisj hψ => ?_,
    fun b y₀ a hmb _ hy₀ ha hby N_cap hcap hnear => ?_⟩
  · exact (proj_eq_zero_iff hsq (hspatial hN) ψ).mpr (hstep8a ψ hψ N hN hnull)
  · obtain ⟨ξ, hξ_perp, hξ_mass, hξ_flat⟩ := hstep8b ψ hψ hψne a ha
    refine ⟨ξ, hξ_perp, hξ_mass I hI hnull, ?_, hchar ξ a ha hξ_flat⟩
    have hfst : MeasurableSet {pp : ℝ × ℝ | a < |pp.1|} :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).measurableSet
    have hsnd : MeasurableSet {pp : ℝ × ℝ | a < |pp.2|} :=
      (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).measurableSet
    have hout := hξ_flat {pp | a < |pp.1| ∨ a < |pp.2|} (hfst.union hsnd)
    have hempty : {pp : ℝ × ℝ | a < |pp.1| ∨ a < |pp.2|} ∩
        Set.Icc (-a) a ×ˢ Set.Icc (-a) a = ∅ := by
      ext pp
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hor, h1, h2⟩
      rcases hor with hlt | hlt
      · exact absurd (abs_le.mpr h1) (not_le.mpr hlt)
      · exact absurd (abs_le.mpr h2) (not_le.mpr hlt)
    rw [hempty, measure_empty, mul_zero] at hout
    exact hout
  · exact hstep8c b y₀ a hy₀ ha (by nlinarith [sq_nonneg a]) n I ψ hI hIdisj hψ
  · have hlevel : 0 ≤ b ^ 2 + 4 / 3 * a ^ 2 := by positivity
    have hbb₂ : b < √(b ^ 2 + 4 / 3 * a ^ 2) := by
      rw [Real.lt_sqrt (hm.le.trans hmb)]
      have : 0 < 4 / 3 * a ^ 2 := by positivity
      linarith
    refine finite_mass_spectrum (N_cap := N_cap) hsq hinter hperp hmass_meas hmb hbb₂
      (fun ψ hψ => ?_)
      (fun n I ψ hI hIdisj hψ => ?_) hnear
    · refine measure_mono_null (fun kk hkk => ?_) (hstep7 ψ hψ)
      exact (Real.sqrt_lt' hm).mp hkk
    · obtain ⟨ξ, -, horth, henergy⟩ := hstep8c (√(b ^ 2 + 4 / 3 * a ^ 2)) y₀ a hy₀ ha
        (by rw [Real.sq_sqrt hlevel]; linarith) n I ψ hI hIdisj hψ
      exact hcap n ξ horth henergy

end IsingStableParticles.Proofs
