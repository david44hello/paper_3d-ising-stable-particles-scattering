-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.Wave2Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import IsingStableParticles.Proofs.FiniteIsing
import IsingStableParticles.Proofs.Wave9PieceABulkMatch
import IsingStableParticles.Proofs.Wave9Group1CharFunExpMomTilt
import IsingStableParticles.Proofs.Wave9Group1FieldConnectorAndReflectionCylinders
import IsingStableParticles.Proofs.Wave9Group1ConcreteReflectionBlock
import IsingStableParticles.Proofs.Wave10Group1ConnectorA
import IsingStableParticles.Proofs.Wave10Group1ConnectorB
import IsingStableParticles.Proofs.Wave10Group1Step3Smears
import IsingStableParticles.Proofs.Wave10Group1CubeRPAndCritInt
import IsingStableParticles.Proofs.Wave10Group1Step5SymmShortDist
import IsingStableParticles.Proofs.Wave10Group1QuantileApproxCharFun
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 2, closing theorem: Theorem 2.1 (a)–(g) from the cited inputs

Joins the Section 2 modules, with no new `Defs`. The main theorem is
`sec2_group1_closed_theorem21_from_cited_inputs_proof`; everything else in this file is private.

1. **One scale.** Smears are finite sums over a cube, so means over the free cubes converge to means
 under the bulk law `μ_k` (`Exhausts.tendsto`). Covariance bounds, the log-Laplace bound, time
 reflection and lattice shifts all pass to `μ_k`.
2. **Tests.** Closure of smooth compactly supported functions under the Euclidean group and
 dilations, radial cutoffs, Riemann sums, and the form `∫∫ f g |x - y| ^ (-2 Δ)`.
3. **All scales** (`ScaledLaws`). For the sequence shifted by the index from which `(2.2)` holds:
 uniform exponential moments, continuity of the characteristic functional in the mesh norms, and,
 for any limit field, `(2.1)`, `(2.2)`, the constant mean and the exact symmetries.
4. **Reflection block.** Step 2d applied to the smears of `μ_k`, and `(J7)` from its last two
 conclusions with a radial bump.
5. **Short distances** (thermal regime). The characteristic functionals with and without field
 differ by at most `2 |u| ∫ |f|`, which tends to `0` for `b ^ Δ f_b`. With uniform exponential
 moments, the rescaled moments of the limit field therefore converge to those of the critical
 field. This gives a nonzero fourth cumulant, and, by polarization over nonnegative tests, a
 positive reflected covariance.
6. **Thermal limit.** Zero-field convergence in units of `ξ_k` is passed to units of `R_k`; the
 cutoff error is uniform in the mesh for either sign of `u`; Connector B1 gives the limit
 functional, and the continuity theorem its law.
7. **Magnetic limit.** The limit law is cited; the lower bound `[Mag, (1.3)]` gives the positive
 reflected covariance.
-/

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators

/-! ### Lattice smears, free cubes and the bulk law -/

/-- The cube `Q_n(0)`. -/
private abbrev boxQ (n : ℕ) : Finset (ℤ × ℤ × ℤ) := PieceA.cubePts (0, 0, 0) n

/-- The free nearest-neighbour model on `Q_n(0)` with an arbitrary external field. -/
private def cubeModel (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hext : ↥(boxQ n) → ℝ) :
    FiniteIsingModel ↥(boxQ n) :=
  { PieceA.freeCubeModel (0, 0, 0) n β 0 hβ with h := hext }

/-- The mesh point `i / R`. -/
private noncomputable def meshPt (R : ℕ) (i : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ :=
  ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))

/-- The lattice smear `S⁻¹ ∑ᶠ i, f(i / R) σ_i`. -/
private noncomputable def smr (R : ℕ) (S : ℝ) (f : (ℝ × ℝ × ℝ) → ℝ) (σ : (ℤ × ℤ × ℤ) → Bool) : ℝ :=
  S⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, f (meshPt R i) * spinVal (σ i)

/-- `f` vanishes off the sup-norm ball of radius `L`. -/
private def SuppIn (L : ℕ) (f : (ℝ × ℝ × ℝ) → ℝ) : Prop := ∀ x, (L : ℝ) < ‖x‖ → f x = 0

/-- The function `F` reads only the spins in `Λ`. -/
private def LocalOn {E : Type*} (Λ : Finset (ℤ × ℤ × ℤ)) (F : ((ℤ × ℤ × ℤ) → Bool) → E) : Prop :=
  ∀ σ σ' : (ℤ × ℤ × ℤ) → Bool, (∀ v ∈ Λ, σ v = σ' v) → F σ = F σ'

/-- Extension of a configuration on `Λ` by `-1`. -/
private def extCfg {Λ : Finset (ℤ × ℤ × ℤ)} (σ : SpinConfig ↥Λ) : (ℤ × ℤ × ℤ) → Bool :=
  fun v => if hv : v ∈ Λ then σ ⟨v, hv⟩ else false

/-- Mean over a free cube of a function of the spins on `ℤ³`. -/
private noncomputable def cubeAvg {E : Type*} [AddCommMonoid E] [Module ℝ E] (n : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hext : ↥(boxQ n) → ℝ) (F : ((ℤ × ℤ × ℤ) → Bool) → E) : E :=
  ∑ σ, (cubeModel n β hβ hext).prob σ • F (extCfg σ)

/-- The free cubes at `(β, h)` exhaust `μ`. -/
private def Exhausts (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) (β : ℝ) (hβ : 0 ≤ β) (h : ℝ) : Prop :=
  ∀ S : Finset (ℤ × ℤ × ℤ), ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ boxQ n) ∧ ∀ τ : SpinConfig ↥S,
    Tendsto (fun n => if hS : S ⊆ boxQ n then
        ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(boxQ n) => ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
          (cubeModel n β hβ (fun _ => h)).prob σ
      else 0) atTop (𝓝 ((μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))

/-- The spin covariance of a law on `{±1}^{ℤ³}`. -/
private noncomputable def covS (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) (i j : ℤ × ℤ × ℤ) : ℝ :=
  4 * ((μ {σ | σ i = true ∧ σ j = true}).toReal -
    (μ {σ | σ i = true}).toReal * (μ {σ | σ j = true}).toReal)

private lemma mem_boxQ_iff (i : ℤ × ℤ × ℤ) (r : ℕ) : i ∈ boxQ r ↔ ‖i‖ ≤ r := by
  rw [PieceA.mem_cubePts, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  simp only [sub_zero, Int.norm_eq_abs]
  norm_cast

private lemma norm_meshPt (R : ℕ) (hR : 1 ≤ R) (i : ℤ × ℤ × ℤ) : ‖meshPt R i‖ = ‖i‖ / R := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  simp only [meshPt, Prod.norm_def, Real.norm_eq_abs, Int.norm_eq_abs, abs_div, abs_of_pos hR0]
  rw [max_div_div_right hR0.le, max_div_div_right hR0.le]

private lemma SuppIn.sample_zero {L R : ℕ} (hR : 1 ≤ R) {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f)
    (i : ℤ × ℤ × ℤ) (hi : i ∉ boxQ (L * R)) : f (meshPt R i) = 0 := by
  refine hf _ ?_
  rw [mem_boxQ_iff, not_le] at hi
  rw [norm_meshPt R hR, lt_div_iff₀ (Nat.cast_pos.mpr hR)]
  exact_mod_cast hi

private lemma boxQ_mono {r r' : ℕ} (h : r ≤ r') : boxQ r ⊆ boxQ r' := fun i hi => by
  rw [mem_boxQ_iff] at hi ⊢
  exact hi.trans (Nat.cast_le.mpr h)

private lemma SuppIn.mono {L L' : ℕ} (h : L ≤ L') {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) : SuppIn L' f :=
  fun x hx => hf x (lt_of_le_of_lt (Nat.cast_le.mpr h) hx)

private lemma spinVal_ne_zero (b : Bool) : spinVal b ≠ 0 := by cases b <;> norm_num [spinVal]

private lemma abs_spinVal (b : Bool) : |spinVal b| = 1 := by cases b <;> simp [spinVal]

private lemma measurable_spin (i : ℤ × ℤ × ℤ) :
    Measurable fun σ : (ℤ × ℤ × ℤ) → Bool => spinVal (σ i) :=
  (measurable_of_finite spinVal).comp (measurable_pi_apply i)

private lemma smr_eq_sum (R : ℕ) (S : ℝ) {f : (ℝ × ℝ × ℝ) → ℝ} {Λ : Finset (ℤ × ℤ × ℤ)}
    (hf : ∀ i, i ∉ Λ → f (meshPt R i) = 0) (σ : (ℤ × ℤ × ℤ) → Bool) :
    smr R S f σ = S⁻¹ * ∑ i ∈ Λ, f (meshPt R i) * spinVal (σ i) := by
  unfold smr
  rw [finsum_eq_sum_of_support_subset]
  intro i hi
  by_contra hn
  exact hi (by simp only [hf i hn, zero_mul])

private lemma smr_eq_box {L R : ℕ} (hR : 1 ≤ R) (S : ℝ) {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f)
    (σ : (ℤ × ℤ × ℤ) → Bool) :
    smr R S f σ = S⁻¹ * ∑ i ∈ boxQ (L * R), f (meshPt R i) * spinVal (σ i) :=
  smr_eq_sum R S (hf.sample_zero hR) σ

private lemma measurable_smr (R : ℕ) (S : ℝ) (f : (ℝ × ℝ × ℝ) → ℝ) : Measurable (smr R S f) := by
  by_cases hfin : {i : ℤ × ℤ × ℤ | f (meshPt R i) ≠ 0}.Finite
  · have heq : smr R S f = fun σ => S⁻¹ * ∑ i ∈ hfin.toFinset, f (meshPt R i) * spinVal (σ i) :=
      funext fun σ => smr_eq_sum R S (fun i hi => by simpa using hi) σ
    rw [heq]
    exact (Finset.measurable_sum _ fun i _ => (measurable_spin i).const_mul _).const_mul _
  · have heq : smr R S f = fun _ => 0 := by
      funext σ
      unfold smr
      have hsupp : (Function.support fun i : ℤ × ℤ × ℤ => f (meshPt R i) * spinVal (σ i)) =
          {i | f (meshPt R i) ≠ 0} := by
        ext i
        simp [spinVal_ne_zero]
      rw [finsum_of_infinite_support (by rw [hsupp]; exact hfin), mul_zero]
    rw [heq]
    exact measurable_const

private lemma smr_linear {L R : ℕ} (hR : 1 ≤ R) (S : ℝ) {f g : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f)
    (hg : SuppIn L g) (a b : ℝ) (σ : (ℤ × ℤ × ℤ) → Bool) :
    smr R S (fun x => a * f x + b * g x) σ = a * smr R S f σ + b * smr R S g σ := by
  have hfg : SuppIn L (fun x => a * f x + b * g x) := fun x hx => by
    simp only [hf x hx, hg x hx, mul_zero, add_zero]
  rw [smr_eq_box hR S hf, smr_eq_box hR S hg, smr_eq_box hR S hfg]
  have hsum : ∑ i ∈ boxQ (L * R), (a * f (meshPt R i) + b * g (meshPt R i)) * spinVal (σ i) =
      a * ∑ i ∈ boxQ (L * R), f (meshPt R i) * spinVal (σ i) +
        b * ∑ i ∈ boxQ (L * R), g (meshPt R i) * spinVal (σ i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

private lemma localOn_smr {L R : ℕ} (hR : 1 ≤ R) (S : ℝ) {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) :
    LocalOn (boxQ (L * R)) (smr R S f) := fun σ σ' h => by
  rw [smr_eq_box hR S hf, smr_eq_box hR S hf]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [h i hi])

private lemma LocalOn.comp {E E' : Type*} {Λ : Finset (ℤ × ℤ × ℤ)} {F : ((ℤ × ℤ × ℤ) → Bool) → E}
    (hF : LocalOn Λ F) (g : E → E') : LocalOn Λ (fun σ => g (F σ)) :=
  fun σ σ' h => congrArg g (hF σ σ' h)

private lemma localOn_spin (i : ℤ × ℤ × ℤ) : LocalOn {i} fun σ => spinVal (σ i) :=
  fun _ _ h => congrArg spinVal (h i (Finset.mem_singleton_self i))

private lemma localOn_spin_mul (i j : ℤ × ℤ × ℤ) :
    LocalOn {i, j} fun σ => spinVal (σ i) * spinVal (σ j) := fun _ _ h => by
  dsimp only
  rw [h i (Finset.mem_insert_self _ _),
    h j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]

private lemma extCfg_of_mem {Λ : Finset (ℤ × ℤ × ℤ)} (σ : SpinConfig ↥Λ) {v : ℤ × ℤ × ℤ} (hv : v ∈ Λ) :
    extCfg σ v = σ ⟨v, hv⟩ := by
  unfold extCfg
  rw [dite_eq_left hv]

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The mean of a function of finitely many spins is a finite sum. -/
private lemma integral_localOn (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) [IsProbabilityMeasure μ]
    {Λ : Finset (ℤ × ℤ × ℤ)} {F : ((ℤ × ℤ × ℤ) → Bool) → E} (hF : LocalOn Λ F) :
    Integrable F μ ∧ ∫ σ, F σ ∂μ =
      ∑ α : SpinConfig ↥Λ, (μ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal • F (extCfg α) := by
  have hmeas : Measurable (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥Λ) => σ v.1) :=
    measurable_pi_iff.mpr fun v => measurable_pi_apply v.1
  have hfac : F = fun σ => (fun α : SpinConfig ↥Λ => F (extCfg α)) (fun v : ↥Λ => σ v.1) :=
    funext fun σ => hF _ _ fun v hv =>
      (extCfg_of_mem (fun v : ↥Λ => σ v.1) hv).symm
  have : IsProbabilityMeasure (μ.map (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥Λ) => σ v.1)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hint : Integrable (fun α : SpinConfig ↥Λ => F (extCfg α))
      (μ.map (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥Λ) => σ v.1)) := Integrable.of_finite
  refine ⟨by rw [hfac]; exact hint.comp_measurable hmeas, ?_⟩
  conv_lhs => rw [hfac]
  rw [← integral_map hmeas.aemeasurable hint.aestronglyMeasurable, integral_fintype hint]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Measure.real, Measure.map_apply hmeas (measurableSet_singleton α)]
  congr 3
  ext σ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]

/-- Means over the free cubes converge to the mean under the bulk law. -/
private lemma Exhausts.tendsto {μ : Measure ((ℤ × ℤ × ℤ) → Bool)} [IsProbabilityMeasure μ] {β h : ℝ}
    {hβ : 0 ≤ β} (hμ : Exhausts μ β hβ h) {Λ : Finset (ℤ × ℤ × ℤ)}
    {F : ((ℤ × ℤ × ℤ) → Bool) → E} (hF : LocalOn Λ F) :
    Tendsto (fun n => cubeAvg n β hβ (fun _ => h) F) atTop (𝓝 (∫ σ, F σ ∂μ)) := by
  obtain ⟨n0, hsub, hlim⟩ := hμ Λ
  rw [(integral_localOn μ hF).2]
  refine Tendsto.congr' ?_
    (tendsto_finsetSum Finset.univ fun α _ => (hlim α).smul_const (F (extCfg α)))
  filter_upwards [eventually_ge_atTop n0] with n hn
  have hΛ := hsub n hn
  unfold cubeAvg
  simp only [dite_eq_left hΛ, Finset.sum_filter, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (fun v : ↥Λ => σ ⟨v.1, hΛ v.2⟩)]
  · rw [ite_eq_left fun _ => rfl]
    refine congrArg _ (hF _ _ fun v hv => ?_)
    rw [extCfg_of_mem _ hv, extCfg_of_mem _ (hΛ hv)]
  · intro α _ hne
    rw [ite_eq_right, zero_smul]
    exact fun hall => hne (funext fun v => (hall v).symm)
  · exact fun hnot => absurd (Finset.mem_univ _) hnot

end Limits

private lemma Exhausts.eventually_subset {μ : Measure ((ℤ × ℤ × ℤ) → Bool)} {β h : ℝ} {hβ : 0 ≤ β}
    (hμ : Exhausts μ β hβ h) (Λ : Finset (ℤ × ℤ × ℤ)) : ∀ᶠ n in atTop, Λ ⊆ boxQ n := by
  obtain ⟨n0, hsub, -⟩ := hμ Λ
  exact eventually_atTop.mpr ⟨n0, hsub⟩

section Spins

variable (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) [IsProbabilityMeasure μ]

private lemma integrable_spin (i : ℤ × ℤ × ℤ) : Integrable (fun σ => spinVal (σ i)) μ :=
  (integral_localOn μ (localOn_spin i)).1

private lemma integrable_spin_mul (i j : ℤ × ℤ × ℤ) :
    Integrable (fun σ => spinVal (σ i) * spinVal (σ j)) μ :=
  (integral_localOn μ (localOn_spin_mul i j)).1

private lemma measurableSet_spin (i : ℤ × ℤ × ℤ) :
    MeasurableSet {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true} := by
  have hset : {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true} =
      (fun σ : (ℤ × ℤ × ℤ) → Bool => σ i) ⁻¹' {true} := Set.ext fun _ => Iff.rfl
  rw [hset]
  exact (measurable_pi_apply (X := fun _ : ℤ × ℤ × ℤ => Bool) i) (measurableSet_singleton true)

private lemma integral_spin (i : ℤ × ℤ × ℤ) :
    ∫ σ, spinVal (σ i) ∂μ = 2 * (μ {σ | σ i = true}).toReal - 1 := by
  have hpt : ∀ σ : (ℤ × ℤ × ℤ) → Bool, spinVal (σ i) =
      2 * {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true}.indicator (fun _ => (1 : ℝ)) σ - 1 := by
    intro σ
    by_cases hi : σ i = true
    · rw [Set.indicator_of_mem (by exact hi), hi]
      norm_num [spinVal]
    · rw [Set.indicator_of_notMem (by exact hi), Bool.eq_false_of_not_eq_true hi]
      norm_num [spinVal]
  have hint : Integrable ({σ : (ℤ × ℤ × ℤ) → Bool | σ i = true}.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_spin i)
  simp only [hpt]
  rw [integral_sub (hint.const_mul 2) (integrable_const _), integral_const_mul,
    integral_indicator_const _ (measurableSet_spin i), integral_const]
  simp [Measure.real]

private lemma integral_spin_mul (i j : ℤ × ℤ × ℤ) :
    ∫ σ, spinVal (σ i) * spinVal (σ j) ∂μ =
      4 * (μ {σ | σ i = true ∧ σ j = true}).toReal - 2 * (μ {σ | σ i = true}).toReal -
        2 * (μ {σ | σ j = true}).toReal + 1 := by
  have hmeas : MeasurableSet {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true ∧ σ j = true} :=
    (measurableSet_spin i).inter (measurableSet_spin j)
  have hpt : ∀ σ : (ℤ × ℤ × ℤ) → Bool, spinVal (σ i) * spinVal (σ j) =
      4 * {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true ∧ σ j = true}.indicator (fun _ => (1 : ℝ)) σ -
        spinVal (σ i) - spinVal (σ j) - 1 := by
    intro σ
    by_cases hij : σ i = true ∧ σ j = true
    · rw [Set.indicator_of_mem (by exact hij), hij.1, hij.2]
      norm_num [spinVal]
    · rw [Set.indicator_of_notMem (by exact hij)]
      by_cases hi : σ i = true
      · rw [hi, Bool.eq_false_of_not_eq_true fun hj => hij ⟨hi, hj⟩]
        norm_num [spinVal]
      · rw [Bool.eq_false_of_not_eq_true hi]
        cases σ j <;> norm_num [spinVal]
  have hint : Integrable ({σ : (ℤ × ℤ × ℤ) → Bool | σ i = true ∧ σ j = true}.indicator
      fun _ => (1 : ℝ)) μ := (integrable_const (1 : ℝ)).indicator hmeas
  have hint1 : Integrable (fun σ : (ℤ × ℤ × ℤ) → Bool =>
      4 * {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true ∧ σ j = true}.indicator (fun _ => (1 : ℝ)) σ -
        spinVal (σ i)) μ := (hint.const_mul 4).sub (integrable_spin μ i)
  have hint2 : Integrable (fun σ : (ℤ × ℤ × ℤ) → Bool =>
      4 * {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true ∧ σ j = true}.indicator (fun _ => (1 : ℝ)) σ -
        spinVal (σ i) - spinVal (σ j)) μ := hint1.sub (integrable_spin μ j)
  simp only [hpt]
  rw [integral_sub hint2 (integrable_const _), integral_sub hint1 (integrable_spin μ j),
    integral_sub (hint.const_mul 4) (integrable_spin μ i), integral_const_mul,
    integral_indicator_const _ hmeas, integral_const, integral_spin, integral_spin]
  simp only [Measure.real, smul_eq_mul, measure_univ, ENNReal.toReal_one]
  ring

private lemma covS_eq (i j : ℤ × ℤ × ℤ) :
    covS μ i j = (∫ σ, spinVal (σ i) * spinVal (σ j) ∂μ) -
      (∫ σ, spinVal (σ i) ∂μ) * ∫ σ, spinVal (σ j) ∂μ := by
  rw [integral_spin_mul, integral_spin, integral_spin, covS]
  ring

end Spins

private lemma cubeAvg_spin (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hext : ↥(boxQ n) → ℝ) (i : ↥(boxQ n)) :
    cubeAvg n β hβ hext (fun σ => spinVal (σ i.1)) =
      (cubeModel n β hβ hext).expect (fun σ => spinVal (σ i)) := by
  unfold cubeAvg FiniteIsingModel.expect
  exact Finset.sum_congr rfl fun σ _ => by
    dsimp only
    rw [extCfg_of_mem σ i.2, smul_eq_mul]

private lemma cubeAvg_spin_mul (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hext : ↥(boxQ n) → ℝ) (i j : ↥(boxQ n)) :
    cubeAvg n β hβ hext (fun σ => spinVal (σ i.1) * spinVal (σ j.1)) =
      (cubeModel n β hβ hext).expect (fun σ => spinVal (σ i) * spinVal (σ j)) := by
  unfold cubeAvg FiniteIsingModel.expect
  exact Finset.sum_congr rfl fun σ _ => by
    dsimp only
    rw [extCfg_of_mem σ i.2, extCfg_of_mem σ j.2, smul_eq_mul]

/-- Free-cube covariances converge to the covariance under the bulk law. -/
private lemma Exhausts.tendsto_cov {μ : Measure ((ℤ × ℤ × ℤ) → Bool)} [IsProbabilityMeasure μ] {β h : ℝ}
    {hβ : 0 ≤ β} (hμ : Exhausts μ β hβ h) (i j : ℤ × ℤ × ℤ) :
    Tendsto (fun n => cubeAvg n β hβ (fun _ => h) (fun σ => spinVal (σ i) * spinVal (σ j))
      - cubeAvg n β hβ (fun _ => h) (fun σ => spinVal (σ i)) *
        cubeAvg n β hβ (fun _ => h) (fun σ => spinVal (σ j))) atTop (𝓝 (covS μ i j)) := by
  rw [covS_eq]
  exact (hμ.tendsto (localOn_spin_mul i j)).sub
    ((hμ.tendsto (localOn_spin i)).mul (hμ.tendsto (localOn_spin j)))

/-- Free-cube covariance bounds pass to the bulk law. -/
private lemma Exhausts.covS_bounds {μ : Measure ((ℤ × ℤ × ℤ) → Bool)} [IsProbabilityMeasure μ] {β h : ℝ}
    {hβ : 0 ≤ β} (hμ : Exhausts μ β hβ h) {G : ℤ × ℤ × ℤ → ℝ}
    (hcov : ∀ (n : ℕ) (i j : ↥(boxQ n)),
      0 ≤ (cubeModel n β hβ (fun _ => h)).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
      (cubeModel n β hβ (fun _ => h)).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤
        G (i.1 - j.1)) (i j : ℤ × ℤ × ℤ) :
    0 ≤ covS μ i j ∧ covS μ i j ≤ G (i - j) := by
  have hlim := hμ.tendsto_cov i j
  have hev : ∀ᶠ n in atTop, 0 ≤ cubeAvg n β hβ (fun _ => h) (fun σ => spinVal (σ i) * spinVal (σ j))
      - cubeAvg n β hβ (fun _ => h) (fun σ => spinVal (σ i)) *
        cubeAvg n β hβ (fun _ => h) (fun σ => spinVal (σ j)) ∧
      cubeAvg n β hβ (fun _ => h) (fun σ => spinVal (σ i) * spinVal (σ j))
      - cubeAvg n β hβ (fun _ => h) (fun σ => spinVal (σ i)) *
        cubeAvg n β hβ (fun _ => h) (fun σ => spinVal (σ j)) ≤ G (i - j) := by
    filter_upwards [hμ.eventually_subset {i, j}] with n hn
    have hi : i ∈ boxQ n := hn (Finset.mem_insert_self _ _)
    have hj : j ∈ boxQ n := hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h1 := cubeAvg_spin_mul n β hβ (fun _ => h) ⟨i, hi⟩ ⟨j, hj⟩
    have h2 := cubeAvg_spin n β hβ (fun _ => h) ⟨i, hi⟩
    have h3 := cubeAvg_spin n β hβ (fun _ => h) ⟨j, hj⟩
    dsimp only at h1 h2 h3
    rw [h1, h2, h3]
    exact hcov n ⟨i, hi⟩ ⟨j, hj⟩
  exact ⟨ge_of_tendsto hlim (hev.mono fun _ hn => hn.1),
    le_of_tendsto hlim (hev.mono fun _ hn => hn.2)⟩

/-! ### Relabelling, spin flip and tilting of a finite Ising model -/

section FiniteModel

private lemma prob_comp_equiv {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (M : FiniteIsingModel V) (N : FiniteIsingModel W) (e : V ≃ W)
    (hJ : ∀ u v, M.J u v = N.J (e u) (e v)) (hh : ∀ u, M.h u = N.h (e u)) (σ : SpinConfig W) :
    M.prob (fun u => σ (e u)) = N.prob σ := by
  have hham : ∀ σ : SpinConfig W, M.hamiltonian (fun u => σ (e u)) = N.hamiltonian σ := by
    intro σ
    unfold FiniteIsingModel.hamiltonian
    congr 1
    · congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun v _ => by rw [hJ]
    · rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun u _ => by rw [hh]
  have hpart : M.partFn = N.partFn := by
    unfold FiniteIsingModel.partFn FiniteIsingModel.weight
    rw [← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Bool)).symm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact congrArg Real.exp (hham σ)
  unfold FiniteIsingModel.prob FiniteIsingModel.weight
  rw [hham, hpart]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The model `M` with its field replaced by `c`. -/
private def withField (M : FiniteIsingModel V) (c : V → ℝ) : FiniteIsingModel V := { M with h := c }

private lemma spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := by cases b <;> simp [spinVal]

private lemma prob_flip (M : FiniteIsingModel V) (c : V → ℝ) (σ : SpinConfig V) :
    (withField M (fun v => -c v)).prob σ = (withField M c).prob (fun v => !σ v) := by
  have hham : ∀ σ : SpinConfig V, (withField M (fun v => -c v)).hamiltonian σ =
      (withField M c).hamiltonian (fun v => !σ v) := by
    intro σ
    unfold FiniteIsingModel.hamiltonian withField
    simp only [spinVal_not]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    · exact Finset.sum_congr rfl fun u _ => by ring
  let e : SpinConfig V ≃ SpinConfig V :=
    ⟨fun σ v => !σ v, fun σ v => !σ v, fun σ => funext fun v => Bool.not_not _,
      fun σ => funext fun v => Bool.not_not _⟩
  have hpart : (withField M (fun v => -c v)).partFn = (withField M c).partFn := by
    unfold FiniteIsingModel.partFn FiniteIsingModel.weight
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hham]
    refine congrArg (fun τ => Real.exp ((withField M c).hamiltonian τ)) ?_
    exact funext fun v => Bool.not_not _
  unfold FiniteIsingModel.prob FiniteIsingModel.weight
  rw [hham, hpart]

private lemma sum_prob_flip {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : FiniteIsingModel V)
    (c : V → ℝ) (F : SpinConfig V → E) :
    ∑ σ, (withField M (fun v => -c v)).prob σ • F σ =
      ∑ σ, (withField M c).prob σ • F (fun v => !σ v) := by
  let e : SpinConfig V ≃ SpinConfig V :=
    ⟨fun σ v => !σ v, fun σ v => !σ v, fun σ => funext fun v => Bool.not_not _,
      fun σ => funext fun v => Bool.not_not _⟩
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prob_flip]
  refine congrArg (fun τ => (withField M c).prob τ • F (e σ)) ?_
  exact funext fun v => Bool.not_not _

private lemma weight_withField (M : FiniteIsingModel V) (c : V → ℝ) (σ : SpinConfig V) :
    (withField M c).weight σ =
      (withField M (fun _ => 0)).weight σ * Real.exp (∑ v, c v * spinVal (σ v)) := by
  unfold FiniteIsingModel.weight FiniteIsingModel.hamiltonian withField
  rw [← Real.exp_add]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]

/-- Expectations with field `c` are tilted zero-field expectations. -/
private lemma sum_prob_tilt {E : Type*} [AddCommGroup E] [Module ℝ E] (M : FiniteIsingModel V)
    (c : V → ℝ) (F : SpinConfig V → E) :
    ∑ σ, (withField M c).prob σ • F σ =
      (∑ σ, (withField M (fun _ => 0)).prob σ • Real.exp (∑ v, c v * spinVal (σ v)))⁻¹ •
        ∑ σ, (withField M (fun _ => 0)).prob σ • (Real.exp (∑ v, c v * spinVal (σ v)) • F σ) := by
  have hZ : (withField M (fun _ => 0)).partFn ≠ 0 := (finiteIsing_partFn_pos _).ne'
  have hZc : (withField M c).partFn = (withField M (fun _ => 0)).partFn *
      ∑ σ, (withField M (fun _ => 0)).prob σ • Real.exp (∑ v, c v * spinVal (σ v)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [weight_withField, smul_eq_mul, FiniteIsingModel.prob, ← mul_assoc, mul_div_cancel₀ _ hZ]
  have hne : (∑ σ, (withField M (fun _ => 0)).prob σ • Real.exp (∑ v, c v * spinVal (σ v))) ≠ 0 :=
    fun h0 => (finiteIsing_partFn_pos (withField M c)).ne' (by rw [hZc, h0, mul_zero])
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  unfold FiniteIsingModel.prob at hne hZc ⊢
  rw [hZc, weight_withField]
  field_simp

end FiniteModel

/-! ### Mesh sums and the bounds on one smear -/

/-- Mesh `L²` sum over `Q_{L R}(0)`. -/
private noncomputable def mL2 (L R : ℕ) (f : (ℝ × ℝ × ℝ) → ℝ) : ℝ :=
  (1 / (R : ℝ) ^ 3) * ∑ i ∈ boxQ (L * R), (f (meshPt R i)) ^ 2

/-- Mesh `L¹` sum over `Q_{L R}(0)`. -/
private noncomputable def mL1 (L R : ℕ) (f : (ℝ × ℝ × ℝ) → ℝ) : ℝ :=
  (1 / (R : ℝ) ^ 3) * ∑ i ∈ boxQ (L * R), |f (meshPt R i)|

/-- Mesh sum over `Q_{L R}(0)`. -/
private noncomputable def mL0 (L R : ℕ) (f : (ℝ × ℝ × ℝ) → ℝ) : ℝ :=
  (1 / (R : ℝ) ^ 3) * ∑ i ∈ boxQ (L * R), f (meshPt R i)

private lemma mL2_nonneg (L R : ℕ) (f : (ℝ × ℝ × ℝ) → ℝ) : 0 ≤ mL2 L R f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma mL1_nonneg (L R : ℕ) (f : (ℝ × ℝ × ℝ) → ℝ) : 0 ≤ mL1 L R f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- The absolute critical pair sum of a test function over `Q_{L R}(0)`. -/
private noncomputable def pairSum (L R : ℕ) (G : ℤ × ℤ × ℤ → ℝ) (f : (ℝ × ℝ × ℝ) → ℝ) : ℝ :=
  ∑ i ∈ boxQ (L * R), ∑ j ∈ boxQ (L * R), |f (meshPt R i)| * |f (meshPt R j)| * G (i - j)

section OneScale

variable (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) [IsProbabilityMeasure μ]

private lemma integrable_smr_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L R : ℕ} (hR : 1 ≤ R) (S : ℝ) {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) (g : ℝ → E) :
    Integrable (fun σ => g (smr R S f σ)) μ :=
  (integral_localOn μ ((localOn_smr hR S hf).comp g)).1

private lemma integral_smr {L R : ℕ} (hR : 1 ≤ R) (S : ℝ) {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) :
    ∫ σ, smr R S f σ ∂μ =
      S⁻¹ * ∑ i ∈ boxQ (L * R), f (meshPt R i) * (2 * (μ {σ | σ i = true}).toReal - 1) := by
  simp only [smr_eq_box hR S hf]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (integrable_spin μ i).const_mul _]
  simp only [integral_const_mul, integral_spin]

private lemma abs_integral_smr_le {L R : ℕ} (hR : 1 ≤ R) {S C : ℝ} (hS : 0 < S)
    {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f)
    (hmean : ∀ i, |2 * (μ {σ | σ i = true}).toReal - 1| ≤ C * S / (R : ℝ) ^ 3) :
    |∫ σ, smr R S f σ ∂μ| ≤ C * mL1 L R f := by
  rw [integral_smr μ hR S hf, abs_mul, abs_of_pos (inv_pos.mpr hS), inv_mul_le_iff₀ hS]
  calc |∑ i ∈ boxQ (L * R), f (meshPt R i) * (2 * (μ {σ | σ i = true}).toReal - 1)|
      ≤ ∑ i ∈ boxQ (L * R), |f (meshPt R i)| * (C * S / (R : ℝ) ^ 3) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hmean i) (abs_nonneg _)
    _ = S * (C * mL1 L R f) := by
        rw [← Finset.sum_mul, mL1]
        ring

/-- Variance and second moment of a smear, from a summable covariance kernel. -/
private lemma smr_var_second_le {R : ℕ} (hR : 1 ≤ R) {S C_row c_S A_R : ℝ} (hS : 0 < S)
    (hC : 0 ≤ C_row) (hc : 0 < c_S) (hA : 0 ≤ A_R) (hscale : c_S * (R : ℝ) ^ 6 * A_R ≤ S ^ 2)
    {G : ℤ × ℤ × ℤ → ℝ} (hG : ∀ v, 0 ≤ G v ∧ G (-v) = G v)
    (hcov : ∀ i j, 0 ≤ covS μ i j ∧ covS μ i j ≤ G (i - j))
    (hrow : ∀ Λ : Finset (ℤ × ℤ × ℤ), ∀ i ∈ Λ, ∑ j ∈ Λ, G (i - j) ≤ C_row * (R : ℝ) ^ 3 * A_R)
    {L : ℕ} {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) :
    ∫ σ, (smr R S f σ - ∫ τ, smr R S f τ ∂μ) ^ 2 ∂μ ≤ (C_row / c_S) * mL2 L R f ∧
    ∀ C_m : ℝ, 0 ≤ C_m →
      (∀ i, |2 * (μ {σ | σ i = true}).toReal - 1| ≤ C_m * S / (R : ℝ) ^ 3) →
      ∫ σ, (smr R S f σ) ^ 2 ∂μ ≤ (C_row / c_S) * mL2 L R f + (C_m * mL1 L R f) ^ 2 := by
  have hA3 := sec2_g1_connectorA_bulk_law_display22_and_bulk_schur_proof.2.2.2 μ L R S C_row c_S A_R
    G f hR hS hC hc hA hscale hG (fun i _ j _ => hcov i j) (fun i hi => hrow _ i hi)
  simp only [smr_eq_box hR S hf]
  exact ⟨hA3.1, fun C_m hC_m hm => hA3.2 C_m hC_m fun i _ => hm i⟩

end OneScale

/-- On a free cube containing the support, the smear is the finite sum of `Step 3`. -/
private lemma smr_extCfg {L R n : ℕ} (hR : 1 ≤ R) (hn : L * R ≤ n) (S : ℝ) {f : (ℝ × ℝ × ℝ) → ℝ}
    (hf : SuppIn L f) (σ : SpinConfig ↥(boxQ n)) :
    smr R S f (extCfg σ) = S⁻¹ * ∑ i : ↥(boxQ n), f (meshPt R i.1) * spinVal (σ i) := by
  rw [smr_eq_sum R S (Λ := boxQ n) fun i hi =>
    hf.sample_zero hR i fun hi' => hi (boxQ_mono hn hi')]
  rw [← Finset.sum_coe_sort (boxQ n) fun i => f (meshPt R i) * spinVal (extCfg σ i)]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [extCfg_of_mem σ i.2])

private lemma pairSum_of_le {L R n : ℕ} (hR : 1 ≤ R) (hn : L * R ≤ n) (G : ℤ × ℤ × ℤ → ℝ)
    {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) :
    ∑ i ∈ boxQ n, ∑ j ∈ boxQ n, |f (meshPt R i)| * |f (meshPt R j)| * G (i - j) =
      pairSum L R G f := by
  symm
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (Finset.sum_subset (boxQ_mono hn) fun i _ hi => ?_)
  · refine Finset.sum_subset (boxQ_mono hn) fun j _ hj => ?_
    rw [hf.sample_zero hR j hj, abs_zero, mul_zero, zero_mul]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [hf.sample_zero hR i hi, abs_zero, zero_mul, zero_mul]

/-- Covariances of all free cubes at inverse temperature `β` lie between `0` and `G`, in every
external field (`[DSS, Cor. 1.3]`). -/
private def CovDominated (β : ℝ) (hβ : 0 ≤ β) (G : ℤ × ℤ × ℤ → ℝ) : Prop :=
  ∀ (n : ℕ) (hext : ↥(boxQ n) → ℝ) (i j : ↥(boxQ n)),
    0 ≤ (cubeModel n β hβ hext).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
    (cubeModel n β hβ hext).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G (i.1 - j.1)

private lemma log_integral_exp_center {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (m : ℝ) (hpos : 0 < ∫ ω, Real.exp (X ω) ∂P) :
    Real.log (∫ ω, Real.exp (X ω - m) ∂P) = Real.log (∫ ω, Real.exp (X ω) ∂P) - m := by
  have h1 : ∀ ω, Real.exp (X ω - m) = Real.exp (-m) * Real.exp (X ω) := fun ω => by
    rw [sub_eq_neg_add, Real.exp_add]
  simp only [h1]
  rw [integral_const_mul, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  ring

/-- The log-Laplace bound of a smear by the critical pair sum. -/
private lemma smr_logLaplace_le (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) [IsProbabilityMeasure μ] {β h : ℝ}
    {hβ : 0 ≤ β} (hμ : Exhausts μ β hβ h) {G : ℤ × ℤ × ℤ → ℝ} (hG : ∀ v, G (-v) = G v)
    (hdom : CovDominated β hβ G) {L R : ℕ} (hR : 1 ≤ R) {S : ℝ} (hS : 0 < S)
    {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) :
    Real.log (∫ σ, Real.exp (smr R S f σ - ∫ τ, smr R S f τ ∂μ) ∂μ) ≤
      (1 / (2 * S ^ 2)) * pairSum L R G f := by
  have hloc := localOn_smr hR S hf
  have hexp := hμ.tendsto (hloc.comp Real.exp)
  have hmean := hμ.tendsto hloc
  have hpos : 0 < ∫ σ, Real.exp (smr R S f σ) ∂μ :=
    integral_exp_pos (integrable_smr_comp μ hR S hf Real.exp)
  rw [log_integral_exp_center μ _ _ hpos]
  refine le_of_tendsto ((hexp.log hpos.ne').sub hmean) ?_
  filter_upwards [eventually_ge_atTop (max 1 (L * R))] with n hn
  have hnL : L * R ≤ n := le_of_max_le_right hn
  -- the finite-cube bound of Step 3, with crude row sums that depend on `n`
  have hS2 : (0 : ℝ) < S ^ 2 := pow_pos hS 2
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hG0 : ∀ i ∈ boxQ n, ∀ j ∈ boxQ n, 0 ≤ G (i - j) := fun i hi j hj =>
    (hdom n (fun _ => h) ⟨i, hi⟩ ⟨j, hj⟩).1.trans (hdom n (fun _ => h) ⟨i, hi⟩ ⟨j, hj⟩).2
  have hstep := (sec2_group1_actual_lattice_smears_bounds_and_cutoff_proof.1 n R S β h hβ f G G
    ((∑ i ∈ boxQ n, ∑ j ∈ boxQ n, G (i - j)) * (R : ℝ) ^ 3 / S ^ 2) 1 (S ^ 2 / (R : ℝ) ^ 6)
    hR hS (div_nonneg (mul_nonneg (Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      hG0 i hi j hj) (by positivity)) hS2.le) one_pos (le_of_eq (by field_simp)) hG hG
    (fun t _ i j => (hdom n _ i j).2)
    ⟨fun i j => (hdom n _ i j).2, fun i hi => by
      have hle : ∑ j ∈ boxQ n, G (i - j) ≤ ∑ i ∈ boxQ n, ∑ j ∈ boxQ n, G (i - j) :=
        Finset.single_le_sum (f := fun i => ∑ j ∈ boxQ n, G (i - j))
          (fun i hi => Finset.sum_nonneg fun j hj => hG0 i hi j hj) hi
      refine hle.trans (le_of_eq ?_)
      field_simp⟩).1
  rw [← pairSum_of_le hR hnL G hf]
  refine le_trans (le_of_eq ?_) hstep
  let M := cubeModel n β hβ (fun _ => h)
  let X : SpinConfig ↥(boxQ n) → ℝ := fun σ =>
    S⁻¹ * ∑ i : ↥(boxQ n), f (meshPt R i.1) * spinVal (σ i)
  have hX : ∀ σ, smr R S f (extCfg σ) = X σ := smr_extCfg hR hnL S hf
  have hsumpos : 0 < ∑ σ, M.prob σ * Real.exp (X σ) :=
    Finset.sum_pos (fun σ _ => mul_pos (finiteIsing_prob_pos M σ) (Real.exp_pos _))
      Finset.univ_nonempty
  change Real.log (∑ σ, M.prob σ * Real.exp (smr R S f (extCfg σ))) -
      ∑ σ, M.prob σ * smr R S f (extCfg σ) =
    Real.log (∑ σ, M.prob σ * Real.exp (X σ - ∑ σ, M.prob σ * X σ))
  simp only [hX]
  generalize hm : ∑ σ, M.prob σ * X σ = m
  have h1 : ∑ σ, M.prob σ * Real.exp (X σ - m) =
      Real.exp (-m) * ∑ σ, M.prob σ * Real.exp (X σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [sub_eq_neg_add, Real.exp_add]
    ring
  rw [h1, Real.log_mul (Real.exp_pos _).ne' hsumpos.ne', Real.log_exp]
  ring

/-! ### Reflection and translation invariance of the bulk law -/

/-- Time reflection of `ℤ³`. -/
private def reflZ (i : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (i.1, i.2.1, -i.2.2)

private lemma reflZ_reflZ (i : ℤ × ℤ × ℤ) : reflZ (reflZ i) = i := by simp [reflZ]

private lemma reflZ_mem {n : ℕ} {i : ℤ × ℤ × ℤ} (hi : i ∈ boxQ n) : reflZ i ∈ boxQ n := by
  rw [PieceA.mem_cubePts] at hi ⊢
  simpa [reflZ] using hi

/-- Means of functions of finitely many spins are invariant under time reflection. -/
private lemma Exhausts.integral_refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure ((ℤ × ℤ × ℤ) → Bool)} [IsProbabilityMeasure μ] {β h : ℝ}
    {hβ : 0 ≤ β} (hμ : Exhausts μ β hβ h) {Λ : Finset (ℤ × ℤ × ℤ)}
    {F : ((ℤ × ℤ × ℤ) → Bool) → E} (hF : LocalOn Λ F) :
    ∫ σ, F (fun i => σ (reflZ i)) ∂μ = ∫ σ, F σ ∂μ := by
  have hloc : LocalOn (Λ.image reflZ) (fun σ => F (fun i => σ (reflZ i))) := fun σ σ' h' =>
    hF _ _ fun v hv => h' _ (Finset.mem_image_of_mem _ hv)
  refine tendsto_nhds_unique (hμ.tendsto hloc) ((hμ.tendsto hF).congr fun n => ?_)
  let e : ↥(boxQ n) ≃ ↥(boxQ n) :=
    ⟨fun i => ⟨reflZ i.1, reflZ_mem i.2⟩, fun i => ⟨reflZ i.1, reflZ_mem i.2⟩,
      fun i => Subtype.ext (reflZ_reflZ i.1), fun i => Subtype.ext (reflZ_reflZ i.1)⟩
  unfold cubeAvg
  rw [← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Bool)).symm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprob := prob_comp_equiv (cubeModel n β hβ fun _ => h) (cubeModel n β hβ fun _ => h) e
    (fun u v => ?_) (fun _ => rfl) σ
  · have hcfg : extCfg (fun u => σ (e u)) = fun i => extCfg σ (reflZ i) := by
      funext i
      unfold extCfg
      by_cases hi : i ∈ boxQ n
      · rw [dite_eq_left hi, dite_eq_left (reflZ_mem hi)]
        rfl
      · rw [dite_eq_right hi, dite_eq_right fun hi' => hi (reflZ_reflZ i ▸ reflZ_mem hi')]
    change (cubeModel n β hβ fun _ => h).prob (fun u => σ (e u)) • F (extCfg fun u => σ (e u)) =
      (cubeModel n β hβ fun _ => h).prob σ • F (fun i => extCfg σ (reflZ i))
    rw [hprob, hcfg]
  · change (if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1 then β else 0) =
      if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |-u.1.2.2 - -v.1.2.2| = 1 then β else 0
    rw [show -u.1.2.2 - -v.1.2.2 = v.1.2.2 - u.1.2.2 by ring, abs_sub_comm v.1.2.2]

/-- Translation invariance of the cylinder probabilities. -/
private def TransInv (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) : Prop :=
  ∀ (shift : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
    (μ {σ | ∀ v : ↥S, σ (v.1.1 + shift.1, v.1.2.1 + shift.2.1, v.1.2.2 + shift.2.2) = τ v}).toReal =
      (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal

private lemma TransInv.integral_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure ((ℤ × ℤ × ℤ) → Bool)} [IsProbabilityMeasure μ]
    (hμ : TransInv μ) (s : ℤ × ℤ × ℤ) {Λ : Finset (ℤ × ℤ × ℤ)}
    {F : ((ℤ × ℤ × ℤ) → Bool) → E} (hF : LocalOn Λ F) :
    ∫ σ, F (fun i => σ (i.1 + s.1, i.2.1 + s.2.1, i.2.2 + s.2.2)) ∂μ = ∫ σ, F σ ∂μ := by
  rw [(integral_localOn μ hF).2]
  have hmeas : Measurable (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥Λ) =>
      σ (v.1.1 + s.1, v.1.2.1 + s.2.1, v.1.2.2 + s.2.2)) :=
    measurable_pi_iff.mpr fun v => measurable_pi_apply _
  have hfac : (fun σ : (ℤ × ℤ × ℤ) → Bool =>
      F (fun i => σ (i.1 + s.1, i.2.1 + s.2.1, i.2.2 + s.2.2))) =
      fun σ => (fun α : SpinConfig ↥Λ => F (extCfg α))
        (fun v : ↥Λ => σ (v.1.1 + s.1, v.1.2.1 + s.2.1, v.1.2.2 + s.2.2)) :=
    funext fun σ => hF _ _ fun v hv => (extCfg_of_mem
      (fun v : ↥Λ => σ (v.1.1 + s.1, v.1.2.1 + s.2.1, v.1.2.2 + s.2.2)) hv).symm
  rw [hfac]
  have : IsProbabilityMeasure (μ.map (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥Λ) =>
      σ (v.1.1 + s.1, v.1.2.1 + s.2.1, v.1.2.2 + s.2.2))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hint : Integrable (fun α : SpinConfig ↥Λ => F (extCfg α))
      (μ.map (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥Λ) =>
        σ (v.1.1 + s.1, v.1.2.1 + s.2.1, v.1.2.2 + s.2.2))) := Integrable.of_finite
  rw [← integral_map hmeas.aemeasurable hint.aestronglyMeasurable, integral_fintype hint]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Measure.real, Measure.map_apply hmeas (measurableSet_singleton α), ← hμ s Λ α]
  congr 3
  ext σ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]

private lemma smr_refl {L R : ℕ} (hR : 1 ≤ R) (S : ℝ) {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f)
    (σ : (ℤ × ℤ × ℤ) → Bool) :
    smr R S (fun x => f (x.1, x.2.1, -x.2.2)) σ = smr R S f (fun i => σ (reflZ i)) := by
  have hf' : SuppIn L (fun x => f (x.1, x.2.1, -x.2.2)) := fun x hx => hf _ (by
    simpa only [Prod.norm_def, norm_neg] using hx)
  rw [smr_eq_box hR S hf, smr_eq_box hR S hf']
  congr 1
  refine Finset.sum_nbij' reflZ reflZ (fun i hi => reflZ_mem hi) (fun i hi => reflZ_mem hi)
    (fun i _ => reflZ_reflZ i) (fun i _ => reflZ_reflZ i) fun i _ => ?_
  rw [reflZ_reflZ]
  simp only [meshPt, reflZ, Int.cast_neg, neg_div]

private lemma smr_shift {L R : ℕ} (hR : 1 ≤ R) (S : ℝ) {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f)
    (v : ℤ × ℤ × ℤ) (σ : (ℤ × ℤ × ℤ) → Bool) :
    smr R S (fun x => f (x.1 - (v.1 : ℝ) / R, x.2.1 - (v.2.1 : ℝ) / R, x.2.2 - (v.2.2 : ℝ) / R)) σ =
      smr R S f (fun i => σ (i.1 + v.1, i.2.1 + v.2.1, i.2.2 + v.2.2)) := by
  let shiftBy : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun i => (i.1 + v.1, i.2.1 + v.2.1, i.2.2 + v.2.2)
  have hpt : ∀ i : ℤ × ℤ × ℤ, ((meshPt R i).1 - (v.1 : ℝ) / R, (meshPt R i).2.1 - (v.2.1 : ℝ) / R,
      (meshPt R i).2.2 - (v.2.2 : ℝ) / R) = meshPt R (i.1 - v.1, i.2.1 - v.2.1, i.2.2 - v.2.2) := by
    intro i
    simp only [meshPt, Int.cast_sub, sub_div]
  have hsum := smr_eq_sum R S
    (f := fun x => f (x.1 - (v.1 : ℝ) / R, x.2.1 - (v.2.1 : ℝ) / R, x.2.2 - (v.2.2 : ℝ) / R))
    (Λ := (boxQ (L * R)).image shiftBy) (fun i hi => by
      rw [hpt]
      refine hf.sample_zero hR _ fun hmem => hi (Finset.mem_image.mpr ⟨_, hmem, ?_⟩)
      simp [shiftBy]) σ
  rw [hsum, smr_eq_box hR S hf, Finset.sum_image]
  · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [hpt]
    simp [shiftBy]
  · intro a _ b _ hab
    simp only [shiftBy, Prod.mk.injEq, add_left_inj] at hab
    exact Prod.ext hab.1 (Prod.ext hab.2.1 hab.2.2)

/-! ### Smooth compactly supported tests on `ℝ³` -/

/-- Smooth compactly supported tests. -/
private def TestF (f : (ℝ × ℝ × ℝ) → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f

/-- Tests supported at positive time. -/
private def PosTestF (f : (ℝ × ℝ × ℝ) → ℝ) : Prop :=
  TestF f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}

/-- Euclidean square norm. -/
private def sqN (x : ℝ × ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2

/-- Matrix action on `ℝ³`. -/
private def matR (O : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2,
   O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
   O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)

/-- The `L¹`-normalized dilation `b⁻³ f(x / b)`. -/
private noncomputable def dilF (b : ℝ) (f : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  b ^ (-3 : ℤ) * f (x.1 / b, x.2.1 / b, x.2.2 / b)

/-- The kernel `|x - y| ^ (-2 Δ)`. -/
private noncomputable def kerR (Δ : ℝ) (x y : ℝ × ℝ × ℝ) : ℝ :=
  (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))

/-- The bilinear form of the kernel `|x - y| ^ (-2 Δ)`. -/
private noncomputable def formR (Δ : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ) : ℝ :=
  ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), f p.1 * g p.2 * kerR Δ p.1 p.2 ∂volume

private lemma isAddHaar_r3 : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))).IsAddHaarMeasure

private lemma isAddHaar_r6 : (volume : Measure ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))).IsAddHaarMeasure :=
  have h3 := isAddHaar_r3
  have hs : SFinite (volume : Measure (ℝ × ℝ × ℝ)) :=
    inferInstanceAs (SFinite ((volume : Measure ℝ).prod
      ((volume : Measure ℝ).prod (volume : Measure ℝ))))
  @Measure.prod.instIsAddHaarMeasure _ _ _ _ _ _ _ _ _ _ h3 h3 hs _ _

private lemma TestF.continuous {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) : Continuous f := hf.1.continuous

private lemma TestF.suppIn {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) : ∃ L : ℕ, 1 ≤ L ∧ SuppIn L f := by
  obtain ⟨r, hr⟩ := hf.2.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
  refine ⟨max 1 (Nat.ceil r), le_max_left _ _, fun x hx => ?_⟩
  by_contra hne
  have h1 : ‖x‖ ≤ r := by simpa [dist_zero_right] using hr (subset_tsupport f hne)
  have h2 : (Nat.ceil r : ℝ) ≤ ((max 1 (Nat.ceil r) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  linarith [Nat.le_ceil r]

private lemma testF_of_suppIn {f : (ℝ × ℝ × ℝ) → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) f) {L : ℕ}
    (h2 : SuppIn L f) : TestF f :=
  ⟨h1, HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ × ℝ) (L : ℝ)) fun x hx =>
    h2 x (by simpa [dist_zero_right] using hx)⟩

private lemma norm3_max (x : ℝ × ℝ × ℝ) : ‖x‖ = max |x.1| (max |x.2.1| |x.2.2|) := rfl

private lemma suppIn_iff_max {L : ℕ} {f : (ℝ × ℝ × ℝ) → ℝ} :
    SuppIn L f ↔ ∀ x : ℝ × ℝ × ℝ, (L : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → f x = 0 := Iff.rfl

private lemma sqN_nonneg (x : ℝ × ℝ × ℝ) : 0 ≤ sqN x := by unfold sqN; positivity

private lemma norm_le_sqrt_sqN (x : ℝ × ℝ × ℝ) : ‖x‖ ≤ Real.sqrt (sqN x) := by
  refine max_le ?_ (max_le ?_ ?_) <;> rw [Real.norm_eq_abs] <;>
    exact Real.abs_le_sqrt (by
      unfold sqN; nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2])

private lemma sqN_le (x : ℝ × ℝ × ℝ) : sqN x ≤ 3 * ‖x‖ ^ 2 := by
  have h1 : |x.1| ≤ ‖x‖ := le_max_left _ _
  have h2 : |x.2.1| ≤ ‖x‖ := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : |x.2.2| ≤ ‖x‖ := (le_max_right _ _).trans (le_max_right _ _)
  have h : ∀ a : ℝ, |a| ≤ ‖x‖ → a ^ 2 ≤ ‖x‖ ^ 2 := fun a ha => by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) ha 2
  unfold sqN
  linarith [h _ h1, h _ h2, h _ h3]

private lemma sqN_matR {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O.transpose * O = 1) (x : ℝ × ℝ × ℝ) :
    sqN (matR O x) = sqN x := by
  have hentry : ∀ i j : Fin 3,
      O 0 i * O 0 j + O 1 i * O 1 j + O 2 i * O 2 j = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun hO i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three] using h
  have h00 := hentry 0 0; have h11 := hentry 1 1; have h22 := hentry 2 2
  have h01 := hentry 0 1; have h02 := hentry 0 2; have h12 := hentry 1 2
  simp only [↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide] at h00 h11 h22 h01 h02 h12
  unfold sqN matR
  calc (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2) ^ 2 +
        (O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2) ^ 2 +
        (O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2) ^ 2
      = (O 0 0 * O 0 0 + O 1 0 * O 1 0 + O 2 0 * O 2 0) * x.1 ^ 2 +
        (O 0 1 * O 0 1 + O 1 1 * O 1 1 + O 2 1 * O 2 1) * x.2.1 ^ 2 +
        (O 0 2 * O 0 2 + O 1 2 * O 1 2 + O 2 2 * O 2 2) * x.2.2 ^ 2 +
        2 * (O 0 0 * O 0 1 + O 1 0 * O 1 1 + O 2 0 * O 2 1) * x.1 * x.2.1 +
        2 * (O 0 0 * O 0 2 + O 1 0 * O 1 2 + O 2 0 * O 2 2) * x.1 * x.2.2 +
        2 * (O 0 1 * O 0 2 + O 1 1 * O 1 2 + O 2 1 * O 2 2) * x.2.1 * x.2.2 := by ring
    _ = x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 := by
        rw [h00, h11, h22, h01, h02, h12]; ring

private lemma norm_le_matR {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O.transpose * O = 1) (x : ℝ × ℝ × ℝ) :
    ‖x‖ ≤ 2 * ‖matR O x‖ := by
  refine (norm_le_sqrt_sqN x).trans ?_
  rw [← sqN_matR hO x, Real.sqrt_le_left (by positivity)]
  nlinarith [sqN_le (matR O x), sq_nonneg ‖matR O x‖]

private lemma TestF.refl {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) :
    TestF (fun x => f (x.1, x.2.1, -x.2.2)) := by
  obtain ⟨L, -, hL⟩ := hf.suppIn
  refine testF_of_suppIn (hf.1.comp ?_) (L := L) fun x hx => hL _ ?_
  · exact contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_snd).neg)
  · simpa only [Prod.norm_def, norm_neg] using hx

private lemma TestF.trans {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) (a : ℝ × ℝ × ℝ) :
    TestF (fun x => f (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)) := by
  obtain ⟨L, -, hL⟩ := hf.suppIn
  refine testF_of_suppIn (hf.1.comp ?_) (L := L + Nat.ceil ‖a‖) fun x hx => hL _ ?_
  · exact (contDiff_fst.sub contDiff_const).prodMk
      (((contDiff_fst.comp contDiff_snd).sub contDiff_const).prodMk
        ((contDiff_snd.comp contDiff_snd).sub contDiff_const))
  · change (L : ℝ) < ‖x - a‖
    push_cast at hx
    linarith [Nat.le_ceil ‖a‖, norm_sub_norm_le x a]

private lemma TestF.mat {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) {O : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : O.transpose * O = 1) : TestF (fun x => f (matR O x)) := by
  obtain ⟨L, -, hL⟩ := hf.suppIn
  refine testF_of_suppIn (hf.1.comp ?_) (L := 2 * L) fun x hx => hL _ ?_
  · unfold matR
    fun_prop
  · push_cast at hx
    linarith [norm_le_matR hO x]

private lemma TestF.lin {f g : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) (hg : TestF g) (a b : ℝ) :
    TestF (fun x => a * f x + b * g x) := by
  obtain ⟨L, -, hL⟩ := hf.suppIn
  obtain ⟨L', -, hL'⟩ := hg.suppIn
  refine testF_of_suppIn ((contDiff_const.mul hf.1).add (contDiff_const.mul hg.1)) (L := max L L')
    fun x hx => ?_
  rw [hL.mono (le_max_left _ _) x hx, hL'.mono (le_max_right _ _) x hx, mul_zero, mul_zero,
    add_zero]

private lemma TestF.smul {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) (a : ℝ) : TestF (fun x => a * f x) := by
  obtain ⟨L, -, hL⟩ := hf.suppIn
  exact testF_of_suppIn (contDiff_const.mul hf.1) (L := L) fun x hx => by rw [hL x hx, mul_zero]

private lemma TestF.dil {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) {b : ℝ} (hb : 0 < b) : TestF (dilF b f) := by
  obtain ⟨L, -, hL⟩ := hf.suppIn
  refine testF_of_suppIn (contDiff_const.mul (hf.1.comp ?_)) (L := Nat.ceil (b * L)) fun x hx => ?_
  · exact (contDiff_fst.div_const b).prodMk (((contDiff_fst.comp contDiff_snd).div_const b).prodMk
      ((contDiff_snd.comp contDiff_snd).div_const b))
  · unfold dilF
    rw [hL _ ?_, mul_zero]
    have h1 : ((x.1 / b, x.2.1 / b, x.2.2 / b) : ℝ × ℝ × ℝ) = b⁻¹ • x := by
      ext <;> simp [div_eq_inv_mul]
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), lt_inv_mul_iff₀ hb]
    exact (Nat.le_ceil _).trans_lt hx

private lemma PosTestF.dil {f : (ℝ × ℝ × ℝ) → ℝ} (hf : PosTestF f) {b : ℝ} (hb : 0 < b) :
    PosTestF (dilF b f) := by
  refine ⟨hf.1.dil hb, ?_⟩
  have hcont : Continuous fun x : ℝ × ℝ × ℝ => ((x.1 / b, x.2.1 / b, x.2.2 / b) : ℝ × ℝ × ℝ) := by
    fun_prop
  have hsub : tsupport (dilF b f) ⊆
      (fun x : ℝ × ℝ × ℝ => ((x.1 / b, x.2.1 / b, x.2.2 / b) : ℝ × ℝ × ℝ)) ⁻¹' tsupport f := by
    refine closure_minimal (fun x hx => subset_tsupport f fun h0 => hx ?_)
      ((isClosed_tsupport f).preimage hcont)
    change b ^ (-3 : ℤ) * f (x.1 / b, x.2.1 / b, x.2.2 / b) = 0
    rw [h0, mul_zero]
  intro x hx
  have h2 : 0 < x.2.2 / b := hf.2 (hsub hx)
  exact (div_pos_iff_of_pos_right hb).mp h2

/-- A smooth radial cutoff: `1` for `|x|² ≤ r`, `0` for `|x|² ≥ s`. -/
private noncomputable def radCut (r s : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((s - sqN x) / (s - r))

private lemma radCut_mem (r s : ℝ) (x : ℝ × ℝ × ℝ) : 0 ≤ radCut r s x ∧ radCut r s x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma radCut_eq_one {r s : ℝ} (hrs : r < s) {x : ℝ × ℝ × ℝ} (hx : sqN x ≤ r) :
    radCut r s x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma radCut_eq_zero {r s : ℝ} (hrs : r < s) {x : ℝ × ℝ × ℝ} (hx : s ≤ sqN x) :
    radCut r s x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private lemma contDiff_sqN : ContDiff ℝ (⊤ : ℕ∞) sqN := by unfold sqN; fun_prop

private lemma radCut_contDiff (r s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radCut r s) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_sqN).div_const _)

private lemma radCut_suppIn {r s : ℝ} (hrs : r < s) {L : ℕ} (hL : s ≤ (L : ℝ) ^ 2) :
    SuppIn L (radCut r s) := fun x hx => by
  refine radCut_eq_zero hrs (hL.trans ?_)
  have h1 : (L : ℝ) ≤ Real.sqrt (sqN x) := hx.le.trans (norm_le_sqrt_sqN x)
  calc (L : ℝ) ^ 2 ≤ Real.sqrt (sqN x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg L) h1 2
    _ = sqN x := Real.sq_sqrt (sqN_nonneg x)

private lemma radCut_testF {r s : ℝ} (hrs : r < s) : TestF (radCut r s) := by
  refine testF_of_suppIn (radCut_contDiff r s) (radCut_suppIn hrs (L := Nat.ceil (max 1 s)) ?_)
  have h1 : max 1 s ≤ (Nat.ceil (max 1 s) : ℝ) := Nat.le_ceil _
  have h2 : (1 : ℝ) ≤ max 1 s := le_max_left _ _
  have h3 : s ≤ max 1 s := le_max_right _ _
  nlinarith

/-- Cutoffs equal to `1` on the sup-norm ball of radius `M`. -/
private noncomputable def cutM (M : ℕ) : (ℝ × ℝ × ℝ) → ℝ := radCut (3 * (M : ℝ) ^ 2) (3 * (M : ℝ) ^ 2 + 1)

private lemma cutM_testF (M : ℕ) : TestF (cutM M) := radCut_testF (by linarith)

private lemma cutM_eq_one {M : ℕ} {x : ℝ × ℝ × ℝ} (hx : ‖x‖ ≤ M) : cutM M x = 1 :=
  radCut_eq_one (by linarith) ((sqN_le x).trans (by
    have := pow_le_pow_left₀ (norm_nonneg x) hx 2
    linarith))

private lemma cutM_mat {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O.transpose * O = 1) (M : ℕ)
    (x : ℝ × ℝ × ℝ) : cutM M (matR O x) = cutM M x := by
  unfold cutM radCut
  rw [sqN_matR hO]

/-! ### Integrals and Riemann sums of tests -/

private lemma TestF.integrable {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) : Integrable f :=
  hf.continuous.integrable_of_hasCompactSupport hf.2

private lemma boxIntegral_eq {L : ℕ} {F : (ℝ × ℝ × ℝ) → ℝ} (hF : Continuous F) (hL : SuppIn L F) :
    ∫ x in Set.Icc (-L : ℝ) L, ∫ y in Set.Icc (-L : ℝ) L, ∫ z in Set.Icc (-L : ℝ) L, F (x, y, z) =
      ∫ x, F x := by
  have hint : IntegrableOn F (Set.Icc (-L : ℝ) L ×ˢ (Set.Icc (-L : ℝ) L ×ˢ Set.Icc (-L : ℝ) L)) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hsupp : ∫ x in Set.Icc (-L : ℝ) L ×ˢ (Set.Icc (-L : ℝ) L ×ˢ Set.Icc (-L : ℝ) L), F x =
      ∫ x, F x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hL x ?_
    by_contra hle
    rw [not_lt, norm3_max, max_le_iff, max_le_iff, abs_le, abs_le, abs_le] at hle
    exact hx ⟨hle.1, hle.2.1, hle.2.2⟩
  rw [← hsupp]
  have h1 := setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ))) F hint
  refine Eq.trans ?_ h1.symm
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  have hsec : IntegrableOn (fun q : ℝ × ℝ => F (x, q)) (Set.Icc (-L : ℝ) L ×ˢ Set.Icc (-L : ℝ) L) :=
    (hF.comp (Continuous.prodMk_right x)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  exact (setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun q : ℝ × ℝ => F (x, q)) hsec).symm

/-- Mesh sums converge to integrals. -/
private lemma mesh_tendsto {L : ℕ} {f : (ℝ × ℝ × ℝ) → ℝ} (hf : Continuous f) (hL : SuppIn L f)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) :
    Tendsto (fun k => mL0 L (R k) f) atTop (𝓝 (∫ x, f x)) ∧
    Tendsto (fun k => mL2 L (R k) f) atTop (𝓝 (∫ x, (f x) ^ 2)) ∧
    Tendsto (fun k => mL1 L (R k) f) atTop (𝓝 (∫ x, |f x|)) := by
  have h3 := (sec2_group1_actual_lattice_smears_bounds_and_cutoff_proof.2.2.1 L f hf hL).1 R hR
  rw [← boxIntegral_eq hf hL, ← boxIntegral_eq (F := fun x => (f x) ^ 2) (hf.pow 2)
    (fun x hx => by dsimp only; rw [hL x hx, zero_pow two_ne_zero]),
    ← boxIntegral_eq (F := fun x => |f x|) hf.abs
      (fun x hx => by dsimp only; rw [hL x hx, abs_zero])]
  exact h3

private lemma integral_abs_dilF (f : (ℝ × ℝ × ℝ) → ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ x, |dilF b f x| = ∫ x, |f x| :=
  sec2_short_distance_coupling_nongaussian_and_positive_linear_vector_proof.1.2 b f hb

/-! ### The kernel form -/

private lemma kerR_nonneg (Δ : ℝ) (x y : ℝ × ℝ × ℝ) : 0 ≤ kerR Δ x y :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

private lemma kerR_symm (Δ : ℝ) (x y : ℝ × ℝ × ℝ) : kerR Δ x y = kerR Δ y x := by
  unfold kerR
  rw [show (x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2 =
    (y.1 - x.1) ^ 2 + (y.2.1 - x.2.1) ^ 2 + (y.2.2 - x.2.2) ^ 2 by ring]

private lemma measurable_kerR (Δ : ℝ) :
    Measurable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => kerR Δ p.1 p.2) := by
  unfold kerR
  exact Measurable.pow_const (by fun_prop) _

private lemma integrable_box_ker {Δ : ℝ} (h0 : 0 < Δ) (h1 : Δ < 3 / 4) :
    Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      (1 + Real.sqrt (sqN p.1)) ^ (-(4 : ℝ)) * (1 + Real.sqrt (sqN p.2)) ^ (-(4 : ℝ)) *
        kerR Δ p.1 p.2) volume := by
  refine (sec2_g1_quantile_coupling_smooth_approx_and_charfun_law_proof.{0, 0, 0, 0}.2.2.1.2
    Δ h0 h1).congr (Eventually.of_forall fun p => ?_)
  dsimp only
  unfold kerR sqN
  by_cases hr : Real.sqrt ((p.1.1 - p.2.1) ^ 2 + (p.1.2.1 - p.2.2.1) ^ 2 +
      (p.1.2.2 - p.2.2.2) ^ 2) = 0
  · rw [ite_eq_left hr, hr, Real.zero_rpow (by linarith)]
  · rw [ite_eq_right hr]

private lemma bounded_wt {L : ℕ} {f : (ℝ × ℝ × ℝ) → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B)
    (hL : SuppIn L f) (x : ℝ × ℝ × ℝ) :
    |f x| ≤ B * (1 + 2 * (L : ℝ)) ^ 4 * (1 + Real.sqrt (sqN x)) ^ (-(4 : ℝ)) := by
  by_cases hx : (L : ℝ) < ‖x‖
  · rw [hL x hx, abs_zero]
    positivity
  · rw [not_lt] at hx
    have hs : Real.sqrt (sqN x) ≤ 2 * L := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sqN_le x, pow_le_pow_left₀ (norm_nonneg x) hx 2, sq_nonneg (L : ℝ)]
    have h1 : 0 < 1 + Real.sqrt (sqN x) := by positivity
    rw [Real.rpow_neg h1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1 _),
      show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact mul_le_mul (hB x) (pow_le_pow_left₀ h1.le (by linarith) 4) (by positivity) hB0

/-- Products of bounded compactly supported functions are integrable against the kernel. -/
private lemma integrable_form {Δ : ℝ} (h0 : 0 < Δ) (h1 : Δ < 3 / 4) {f g : (ℝ × ℝ × ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) {L : ℕ} (hfL : SuppIn L f) (hgL : SuppIn L g) :
    Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => f p.1 * g p.2 * kerR Δ p.1 p.2) volume := by
  have hbound : ∀ {f : (ℝ × ℝ × ℝ) → ℝ}, Continuous f → SuppIn L f →
      ∃ B, 0 ≤ B ∧ ∀ x, |f x| ≤ B := fun {f} hc hs => by
    obtain ⟨B, hB⟩ := (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ × ℝ) (L : ℝ))
      fun x hx => hs x (by simpa [dist_zero_right] using hx) :
        HasCompactSupport f).exists_bound_of_continuous hc
    exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩
  obtain ⟨B, hB0, hB⟩ := hbound hf hfL
  obtain ⟨B', hB0', hB'⟩ := hbound hg hgL
  refine ((integrable_box_ker h0 h1).const_mul
    ((B * (1 + 2 * (L : ℝ)) ^ 4) * (B' * (1 + 2 * (L : ℝ)) ^ 4))).mono' ?_
    (Eventually.of_forall fun p => ?_)
  · exact (((hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)).mul
      (measurable_kerR Δ)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (kerR_nonneg Δ _ _)]
    have h2 := mul_le_mul (bounded_wt hB0 hB hfL p.1) (bounded_wt hB0' hB' hgL p.2)
      (abs_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_right h2 (kerR_nonneg Δ _ _)).trans (le_of_eq (by ring))

private lemma TestF.integrable_form {Δ : ℝ} (h0 : 0 < Δ) (h1 : Δ < 3 / 4) {f g : (ℝ × ℝ × ℝ) → ℝ}
    (hf : TestF f) (hg : TestF g) :
    Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => f p.1 * g p.2 * kerR Δ p.1 p.2) volume := by
  obtain ⟨L, -, hL⟩ := hf.suppIn
  obtain ⟨L', -, hL'⟩ := hg.suppIn
  exact Proofs.integrable_form h0 h1 hf.continuous hg.continuous (hL.mono (le_max_left L L'))
    (hL'.mono (le_max_right L L'))

private lemma formR_symm (Δ : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ) : formR Δ f g = formR Δ g f := by
  unfold formR
  have h := integral_prod_swap (μ := (volume : Measure (ℝ × ℝ × ℝ)))
    (ν := (volume : Measure (ℝ × ℝ × ℝ)))
    (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => f p.1 * g p.2 * kerR Δ p.1 p.2)
  refine Eq.trans h.symm (integral_congr_ae (Eventually.of_forall fun p => ?_))
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [kerR_symm Δ p.2 p.1]
  ring

private lemma kerR_scale (Δ : ℝ) {b : ℝ} (hb : 0 < b) (x y : ℝ × ℝ × ℝ) :
    kerR Δ x y = b ^ (-(2 * Δ)) * kerR Δ (b⁻¹ • x) (b⁻¹ • y) := by
  unfold kerR
  rw [← Real.mul_rpow hb.le (Real.sqrt_nonneg _)]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (b⁻¹ * x.1 - b⁻¹ * y.1) ^ 2 + (b⁻¹ * x.2.1 - b⁻¹ * y.2.1) ^ 2 +
      (b⁻¹ * x.2.2 - b⁻¹ * y.2.2) ^ 2 = b⁻¹ ^ 2 *
      ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hb.le), ← mul_assoc,
    mul_inv_cancel₀ hb.ne', one_mul]

/-- Scaling of the kernel form under `L¹`-normalized dilations. -/
private lemma formR_dilF (Δ : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ) {b : ℝ} (hb : 0 < b) :
    formR Δ (dilF b f) (dilF b g) = b ^ (-(2 * Δ)) * formR Δ f g := by
  have := isAddHaar_r6
  have hdim : Module.finrank ℝ ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) = 6 := by simp
  have h := Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)))
    (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => f p.1 * g p.2 * kerR Δ p.1 p.2) hb.le
  rw [hdim, smul_eq_mul] at h
  have hpt : ∀ x : ℝ × ℝ × ℝ, ((x.1 / b, x.2.1 / b, x.2.2 / b) : ℝ × ℝ × ℝ) = b⁻¹ • x := by
    intro x
    ext <;> simp [div_eq_inv_mul]
  have hint : ∀ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), dilF b f p.1 * dilF b g p.2 * kerR Δ p.1 p.2 =
      (b ^ (-3 : ℤ) * b ^ (-3 : ℤ) * b ^ (-(2 * Δ))) *
        (f (b⁻¹ • p).1 * g (b⁻¹ • p).2 * kerR Δ (b⁻¹ • p).1 (b⁻¹ • p).2) := by
    intro p
    rw [dilF, dilF, hpt, hpt, kerR_scale Δ hb p.1 p.2]
    simp only [Prod.smul_fst, Prod.smul_snd]
    ring
  unfold formR
  simp only [hint]
  rw [integral_const_mul, h, ← mul_assoc]
  congr 1
  have hb6 : b ^ (-3 : ℤ) * b ^ (-3 : ℤ) * b ^ 6 = 1 := by
    rw [zpow_neg]
    have : b ^ (3 : ℤ) = b ^ (3 : ℕ) := by exact_mod_cast zpow_natCast b 3
    rw [this]
    field_simp
  calc b ^ (-3 : ℤ) * b ^ (-3 : ℤ) * b ^ (-(2 * Δ)) * b ^ 6
      = b ^ (-3 : ℤ) * b ^ (-3 : ℤ) * b ^ 6 * b ^ (-(2 * Δ)) := by ring
    _ = b ^ (-(2 * Δ)) := by rw [hb6, one_mul]

/-- A nonnegative positive-time test that is positive somewhere has strictly positive form against its reflection,
for `0 < Δ < 3/4`. -/
private lemma formR_refl_pos {Δ : ℝ} (h0 : 0 < Δ) (h1 : Δ < 3 / 4) {w : (ℝ × ℝ × ℝ) → ℝ}
    (hw : PosTestF w) (hw0 : ∀ x, 0 ≤ w x) (hne : ∃ x, 0 < w x) :
    0 < formR Δ (fun x => w (x.1, x.2.1, -x.2.2)) w := by
  have := isAddHaar_r6
  have hrefl := hw.1.refl
  rw [formR, integral_pos_iff_support_of_nonneg
    (fun p => mul_nonneg (mul_nonneg (hw0 _) (hw0 _)) (kerR_nonneg Δ _ _))
    (hrefl.integrable_form h0 h1 hw.1)]
  obtain ⟨x0, hx0⟩ := hne
  let U : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    {p | 0 < w (p.1.1, p.1.2.1, -p.1.2.2)} ∩ {p | 0 < w p.2}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (hrefl.continuous.comp continuous_fst)).inter
      (isOpen_lt continuous_const (hw.1.continuous.comp continuous_snd))
  have hUne : U.Nonempty := ⟨((x0.1, x0.2.1, -x0.2.2), x0), by simpa [U] using hx0⟩
  refine (hU.measure_pos volume hUne).trans_le (measure_mono fun p hp => ?_)
  have hpos1 : 0 < -p.1.2.2 := hw.2 (subset_tsupport w hp.1.ne')
  have hpos2 : 0 < p.2.2.2 := hw.2 (subset_tsupport w hp.2.ne')
  have hker : 0 < kerR Δ p.1 p.2 := by
    refine Real.rpow_pos_of_pos (Real.sqrt_pos.mpr ?_) _
    have : 0 < (p.1.2.2 - p.2.2.2) ^ 2 := by
      have hne : p.1.2.2 - p.2.2.2 ≠ 0 := by linarith
      positivity
    positivity
  exact (mul_pos (mul_pos hp.1 hp.2) hker).ne'

private lemma TestF.lipschitz {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ × ℝ × ℝ,
      |f x - f y| ≤ K * max |x.1 - y.1| (max |x.2.1 - y.2.1| |x.2.2 - y.2.2|) := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf.2 hf.1 (by simp)
  refine ⟨K, K.2, fun x y => ?_⟩
  have h := hK.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h

/-! ### A sequence of bulk laws with uniform bounds -/

/-- Bulk laws `μ k` at mesh `R k` and normalization `S k`, with bounds that hold for every `k`:
variance and mean bounds from `(2.2)`, covariances dominated by the critical kernel `G` in every
external field, and the critical scale `sR` with its pair-sum limit. -/
private structure ScaledLaws (R : ℕ → ℕ) (S β h : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)) (G : ℤ × ℤ × ℤ → ℝ) (sR : ℕ → ℝ)
    (C_K C_m c_S C_crit Δ : ℝ) : Prop where
  prob : ∀ k, IsProbabilityMeasure (μ k)
  R_pos : ∀ k, 1 ≤ R k
  R_lim : Tendsto R atTop atTop
  S_pos : ∀ k, 0 < S k
  exh : ∀ k, Exhausts (μ k) (β k) (hβ k) (h k)
  trans : ∀ k, TransInv (μ k)
  dom : ∀ k, CovDominated (β k) (hβ k) G
  G_symm : ∀ v, G (-v) = G v
  G_nonneg : ∀ v, 0 ≤ G v
  C_K_nonneg : 0 ≤ C_K
  C_m_nonneg : 0 ≤ C_m
  var : ∀ (k L : ℕ) (f : (ℝ × ℝ × ℝ) → ℝ), SuppIn L f →
    ∫ σ, (smr (R k) (S k) f σ - ∫ τ, smr (R k) (S k) f τ ∂(μ k)) ^ 2 ∂(μ k) ≤ C_K * mL2 L (R k) f
  mean : ∀ k i, |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_m * S k / (R k : ℝ) ^ 3
  c_S_pos : 0 < c_S
  sR_pos : ∀ k, 0 < sR k
  scale : ∀ k, c_S * sR k ≤ S k
  gauss : ∀ k N : ℕ, ∑ i ∈ boxQ N, ∑ j ∈ boxQ N,
    Real.exp (-((((i.1 : ℝ) ^ 2 + (i.2.1 : ℝ) ^ 2 + (i.2.2 : ℝ) ^ 2) +
      ((j.1 : ℝ) ^ 2 + (j.2.1 : ℝ) ^ 2 + (j.2.2 : ℝ) ^ 2)) / (R k : ℝ) ^ 2)) * G (i - j) ≤ sR k ^ 2
  crit : ∀ g : (ℝ × ℝ × ℝ) → ℝ, TestF g → (∀ x, 0 ≤ g x) → ∀ L : ℕ, SuppIn L g →
    Tendsto (fun k => (1 / sR k ^ 2) * ∑ i ∈ boxQ (L * R k), ∑ j ∈ boxQ (L * R k),
      g (meshPt (R k) i) * g (meshPt (R k) j) * G (i - j)) atTop (𝓝 (C_crit * formR Δ g g))
  C_crit_nonneg : 0 ≤ C_crit
  Δ_mem : 1 / 2 < Δ ∧ Δ < 3 / 4

private lemma smr_smul {L R : ℕ} (hR : 1 ≤ R) (S : ℝ) {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) (a : ℝ)
    (σ : (ℤ × ℤ × ℤ) → Bool) : smr R S (fun x => a * f x) σ = a * smr R S f σ := by
  have h := smr_linear hR S hf hf a 0 σ
  simpa only [zero_mul, add_zero] using h

private lemma smr_sub {L R : ℕ} (hR : 1 ≤ R) (S : ℝ) {f g : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f)
    (hg : SuppIn L g) (σ : (ℤ × ℤ × ℤ) → Bool) :
    smr R S (fun x => f x - g x) σ = smr R S f σ - smr R S g σ := by
  have h := smr_linear hR S hf hg 1 (-1) σ
  simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using h

private lemma card_boxQ (r : ℕ) : (boxQ r).card = (2 * r + 1) ^ 3 := by
  unfold boxQ PieceA.cubePts
  rw [Finset.card_product, Finset.card_product, Int.card_Icc]
  have : ((0 : ℤ) + r + 1 - (0 - r)).toNat = 2 * r + 1 := by omega
  rw [this]; ring

private lemma mL1_le {L R : ℕ} (hR : 1 ≤ R) {f : (ℝ × ℝ × ℝ) → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, |f x| ≤ B) : mL1 L R f ≤ B * (2 * (L : ℝ) + 1) ^ 3 := by
  have hR0 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : ∑ i ∈ boxQ (L * R), |f (meshPt R i)| ≤ (2 * ((L * R : ℕ) : ℝ) + 1) ^ 3 * B := by
    refine (Finset.sum_le_card_nsmul _ _ B fun i _ => hB _).trans (le_of_eq ?_)
    rw [card_boxQ, nsmul_eq_mul]
    push_cast
    ring
  have h2 : (2 * ((L * R : ℕ) : ℝ) + 1) ^ 3 ≤ (R * (2 * (L : ℝ) + 1)) ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    push_cast
    nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  unfold mL1
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  calc ∑ i ∈ boxQ (L * R), |f (meshPt R i)| ≤ (2 * ((L * R : ℕ) : ℝ) + 1) ^ 3 * B := h1
    _ ≤ (R * (2 * (L : ℝ) + 1)) ^ 3 * B := mul_le_mul_of_nonneg_right h2 hB0
    _ = (R : ℝ) ^ 3 * (B * (2 * (L : ℝ) + 1) ^ 3) := by ring

/-- Characteristic functions are Lipschitz for the `L²` distance. -/
private lemma norm_charFun_sub_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : Measurable U) (hV : Measurable V)
    (hint : Integrable (fun ω => (U ω - V ω) ^ 2) P) :
    ‖(∫ ω, Complex.exp (Complex.I * (U ω : ℂ)) ∂P) - ∫ ω, Complex.exp (Complex.I * (V ω : ℂ)) ∂P‖ ≤
      √(∫ ω, (U ω - V ω) ^ 2 ∂P) := by
  have hcexp : ∀ {Y : Ω → ℝ}, Measurable Y →
      Integrable (fun ω => Complex.exp (Complex.I * (Y ω : ℂ))) P := fun {Y} hY =>
    Integrable.of_bound (by fun_prop) 1
      (Eventually.of_forall fun ω => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hdist : Integrable (fun ω => |U ω - V ω|) P :=
    (((memLp_two_iff_integrable_sq (hU.sub hV).aestronglyMeasurable).2 hint).integrable
      one_le_two).abs
  have hpoint : ∀ ω, ‖Complex.exp (Complex.I * (U ω : ℂ)) - Complex.exp (Complex.I * (V ω : ℂ))‖ ≤
      |U ω - V ω| := by
    intro ω
    have hfac : Complex.exp (Complex.I * (U ω : ℂ)) - Complex.exp (Complex.I * (V ω : ℂ)) =
        Complex.exp ((V ω : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((U ω - V ω : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2 <;> push_cast <;> ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [← integral_sub (hcexp hU) (hcexp hV)]
  refine (norm_integral_le_of_norm_le hdist (Eventually.of_forall hpoint)).trans
    (Real.le_sqrt_of_sq_le ?_)
  set m : ℝ := ∫ ω, |U ω - V ω| ∂P with hm
  have hvar : ∫ ω, (|U ω - V ω| - m) ^ 2 ∂P = (∫ ω, (U ω - V ω) ^ 2 ∂P) - m ^ 2 := by
    have hexpand : ∀ ω, (|U ω - V ω| - m) ^ 2 = (U ω - V ω) ^ 2 - 2 * m * |U ω - V ω| + m ^ 2 := by
      intro ω
      rw [sub_sq, sq_abs]
      ring
    have hlin : Integrable (fun ω => 2 * m * |U ω - V ω|) P := hdist.const_mul _
    have hquad : Integrable (fun ω => (U ω - V ω) ^ 2 - 2 * m * |U ω - V ω|) P := hint.sub hlin
    simp_rw [hexpand]
    rw [integral_add hquad (integrable_const _), integral_sub hint hlin, integral_const_mul, ← hm,
      integral_const, probReal_univ, one_smul]
    ring
  have hnonneg : 0 ≤ ∫ ω, (|U ω - V ω| - m) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  linarith

private lemma sqrt_mesh_le {C a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(C * (a + b ^ 2)) ≤ √C * (√a + b) := by
  rw [Real.sqrt_mul' _ (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sqrt_nonneg a, mul_nonneg (Real.sqrt_nonneg a) hb]

namespace ScaledLaws

variable {R : ℕ → ℕ} {S β h : ℕ → ℝ} {hβ : ∀ k, 0 ≤ β k}
  {μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)} {G : ℤ × ℤ × ℤ → ℝ} {sR : ℕ → ℝ}
  {C_K C_m c_S C_crit Δ : ℝ} (H : ScaledLaws R S β h hβ μ G sR C_K C_m c_S C_crit Δ)

include H

private lemma abs_mean_le {k L : ℕ} {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) :
    |∫ σ, smr (R k) (S k) f σ ∂(μ k)| ≤ C_m * mL1 L (R k) f :=
  have := H.prob k
  abs_integral_smr_le (μ k) (H.R_pos k) (H.S_pos k) hf (H.mean k)

/-- The second-moment bound `(K3)`. -/
private lemma second_le {k L : ℕ} {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) :
    ∫ σ, (smr (R k) (S k) f σ) ^ 2 ∂(μ k) ≤
      (C_K + C_m ^ 2) * (mL2 L (R k) f + (mL1 L (R k) f) ^ 2) := by
  have := H.prob k
  have hv := H.var k L f hf
  have hm := H.abs_mean_le (k := k) hf
  set m := ∫ σ, smr (R k) (S k) f σ ∂(μ k) with hmdef
  have hX : Integrable (fun σ => smr (R k) (S k) f σ) (μ k) :=
    integrable_smr_comp (μ k) (H.R_pos k) (S k) hf id
  have hX2 : Integrable (fun σ => (smr (R k) (S k) f σ - m) ^ 2) (μ k) :=
    integrable_smr_comp (μ k) (H.R_pos k) (S k) hf fun x => (x - m) ^ 2
  have hsplit : ∫ σ, (smr (R k) (S k) f σ) ^ 2 ∂(μ k) =
      ∫ σ, (smr (R k) (S k) f σ - m) ^ 2 ∂(μ k) + m ^ 2 := by
    have hexp : ∀ σ, (smr (R k) (S k) f σ) ^ 2 =
        (smr (R k) (S k) f σ - m) ^ 2 + (2 * m * smr (R k) (S k) f σ - m ^ 2) := fun σ => by ring
    simp only [hexp]
    have hlin : Integrable (fun σ => 2 * m * smr (R k) (S k) f σ) (μ k) := hX.const_mul _
    have hrest : Integrable (fun σ => 2 * m * smr (R k) (S k) f σ - m ^ 2) (μ k) :=
      hlin.sub (integrable_const _)
    rw [integral_add hX2 hrest, integral_sub hlin (integrable_const _), integral_const_mul, ← hmdef,
      integral_const, probReal_univ, one_smul]
    ring
  have hm2 : m ^ 2 ≤ (C_m * mL1 L (R k) f) ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hm).1])
    (abs_le.mp hm).2
  rw [hsplit]
  have h1 := mL2_nonneg L (R k) f
  nlinarith [mul_nonneg H.C_K_nonneg (sq_nonneg (mL1 L (R k) f)), mul_nonneg (sq_nonneg C_m) h1]

/-- Continuity of the characteristic functional in the mesh norms. -/
private lemma charFn_sub_le {k L : ℕ} {f g : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) (hg : SuppIn L g) :
    ‖(∫ σ, Complex.exp (Complex.I * (smr (R k) (S k) f σ : ℂ)) ∂(μ k)) -
        ∫ σ, Complex.exp (Complex.I * (smr (R k) (S k) g σ : ℂ)) ∂(μ k)‖ ≤
      √(C_K + C_m ^ 2) * (√(mL2 L (R k) fun x => f x - g x) + mL1 L (R k) fun x => f x - g x) := by
  have := H.prob k
  have hfg : SuppIn L (fun x => f x - g x) := fun x hx => by
    dsimp only
    rw [hf x hx, hg x hx, sub_zero]
  have hsub : ∀ σ, smr (R k) (S k) f σ - smr (R k) (S k) g σ =
      smr (R k) (S k) (fun x => f x - g x) σ := fun σ => (smr_sub (H.R_pos k) (S k) hf hg σ).symm
  have hint : Integrable (fun σ => (smr (R k) (S k) f σ - smr (R k) (S k) g σ) ^ 2) (μ k) := by
    simp only [hsub]
    exact integrable_smr_comp (μ k) (H.R_pos k) (S k) hfg fun x => x ^ 2
  refine (norm_charFun_sub_le (μ k) (measurable_smr _ _ _) (measurable_smr _ _ _) hint).trans ?_
  simp only [hsub]
  exact (Real.sqrt_le_sqrt (H.second_le hfg)).trans (sqrt_mesh_le (mL2_nonneg _ _ _)
    (mL1_nonneg _ _ _))

/-- Crude bound of the critical pair sum over a cube of side `L R`. -/
private lemma boxSum_le (k L : ℕ) :
    ∑ i ∈ boxQ (L * R k), ∑ j ∈ boxQ (L * R k), G (i - j) ≤
      Real.exp (6 * (L : ℝ) ^ 2) * sR k ^ 2 := by
  have hR0 : (0 : ℝ) < R k := Nat.cast_pos.mpr (H.R_pos k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.gauss k (L * R k)) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hsq : ∀ i ∈ boxQ (L * R k), ((i.1 : ℝ) ^ 2 + (i.2.1 : ℝ) ^ 2 + (i.2.2 : ℝ) ^ 2) ≤
      3 * (L : ℝ) ^ 2 * (R k : ℝ) ^ 2 := by
    intro i hi
    have hn := (mem_boxQ_iff i _).mp hi
    have hc : sqN ((i.1 : ℝ), (i.2.1 : ℝ), (i.2.2 : ℝ)) ≤ 3 * ‖i‖ ^ 2 := sqN_le _
    have h2 := pow_le_pow_left₀ (norm_nonneg i) hn 2
    push_cast at h2
    unfold sqN at hc
    dsimp only at hc
    linarith [mul_pow (L : ℝ) (R k : ℝ) 2]
  rw [← mul_assoc, ← Real.exp_add]
  refine le_mul_of_one_le_left (H.G_nonneg _) (Real.one_le_exp ?_)
  have hdiv : (((i.1 : ℝ) ^ 2 + (i.2.1 : ℝ) ^ 2 + (i.2.2 : ℝ) ^ 2) +
      ((j.1 : ℝ) ^ 2 + (j.2.1 : ℝ) ^ 2 + (j.2.2 : ℝ) ^ 2)) / (R k : ℝ) ^ 2 ≤ 6 * (L : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hsq i hi, hsq j hj]
  linarith

private lemma pairSum_le (k : ℕ) {L : ℕ} {f : (ℝ × ℝ × ℝ) → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    pairSum L (R k) G f ≤ B ^ 2 * (Real.exp (6 * (L : ℝ) ^ 2) * sR k ^ 2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.boxSum_le k L) (sq_nonneg B))
  unfold pairSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (H.G_nonneg _)
  rw [sq]
  exact mul_le_mul (hB _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hB 0))

private lemma logLaplace_le (k : ℕ) {L : ℕ} {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) :
    Real.log (∫ σ, Real.exp (smr (R k) (S k) f σ - ∫ τ, smr (R k) (S k) f τ ∂(μ k)) ∂(μ k)) ≤
      (1 / (2 * S k ^ 2)) * pairSum L (R k) G f :=
  have := H.prob k
  smr_logLaplace_le (μ k) (H.exh k) H.G_symm (H.dom k) (H.R_pos k) (H.S_pos k) hf

/-- Uniform exponential moments of all real orders. -/
private lemma expMom {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) (a : ℝ) : ∃ M : ℝ, ∀ k : ℕ,
    Integrable (fun σ => Real.exp (a * smr (R k) (S k) f σ)) (μ k) ∧
    ∫ σ, Real.exp (a * smr (R k) (S k) f σ) ∂(μ k) ≤ M := by
  have hg := hf.smul a
  obtain ⟨L, -, hL⟩ := hf.suppIn
  have hgL : SuppIn L (fun x => a * f x) := fun x hx => by
    dsimp only
    rw [hL x hx, mul_zero]
  obtain ⟨B, hB⟩ := hg.2.exists_bound_of_continuous hg.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨Real.exp (B ^ 2 * Real.exp (6 * (L : ℝ) ^ 2) / (2 * c_S ^ 2) +
    C_m * (B * (2 * (L : ℝ) + 1) ^ 3)), fun k => ?_⟩
  have := H.prob k
  have hint := integrable_smr_comp (μ k) (H.R_pos k) (S k) hL (fun x => Real.exp (a * x))
  refine ⟨hint, ?_⟩
  have hpos := integral_exp_pos hint
  rw [← Real.log_le_iff_le_exp hpos]
  have hlog := H.logLaplace_le k hgL
  simp only [smr_smul (H.R_pos k) (S k) hL] at hlog
  rw [log_integral_exp_center (μ k) _ _ hpos] at hlog
  have hmean := H.abs_mean_le (k := k) hgL
  simp only [smr_smul (H.R_pos k) (S k) hL] at hmean
  have hmL1 := mul_le_mul_of_nonneg_left (mL1_le (L := L) (H.R_pos k) hB0 hB) H.C_m_nonneg
  have hSk := H.S_pos k
  have hsR := H.sR_pos k
  have hc := H.c_S_pos
  have hpair : (1 / (2 * S k ^ 2)) * pairSum L (R k) G (fun x => a * f x) ≤
      B ^ 2 * Real.exp (6 * (L : ℝ) ^ 2) / (2 * c_S ^ 2) := by
    have hratio : sR k ^ 2 / S k ^ 2 ≤ 1 / c_S ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (H.scale k) 2
    calc (1 / (2 * S k ^ 2)) * pairSum L (R k) G (fun x => a * f x)
        ≤ (1 / (2 * S k ^ 2)) * (B ^ 2 * (Real.exp (6 * (L : ℝ) ^ 2) * sR k ^ 2)) :=
          mul_le_mul_of_nonneg_left (H.pairSum_le k hB) (by positivity)
      _ = B ^ 2 * Real.exp (6 * (L : ℝ) ^ 2) / 2 * (sR k ^ 2 / S k ^ 2) := by
          field_simp
      _ ≤ B ^ 2 * Real.exp (6 * (L : ℝ) ^ 2) / 2 * (1 / c_S ^ 2) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = B ^ 2 * Real.exp (6 * (L : ℝ) ^ 2) / (2 * c_S ^ 2) := by field_simp
  linarith [(abs_le.mp hmean).2]

/-- Exact reflection invariance of the lattice characteristic functional. -/
private lemma charFn_refl (k : ℕ) {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) :
    ∫ σ, Complex.exp (Complex.I * (smr (R k) (S k) (fun x => f (x.1, x.2.1, -x.2.2)) σ : ℂ)) ∂(μ k) =
      ∫ σ, Complex.exp (Complex.I * (smr (R k) (S k) f σ : ℂ)) ∂(μ k) := by
  have := H.prob k
  obtain ⟨L, -, hL⟩ := hf.suppIn
  simp only [smr_refl (H.R_pos k) (S k) hL]
  exact (H.exh k).integral_refl ((localOn_smr (H.R_pos k) (S k) hL).comp
    fun x => Complex.exp (Complex.I * (x : ℂ)))

/-- Exact invariance of the lattice characteristic functional under lattice shifts. -/
private lemma charFn_shift (k : ℕ) (v : ℤ × ℤ × ℤ) {L : ℕ} {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) :
    ∫ σ, Complex.exp (Complex.I * (smr (R k) (S k) (fun x =>
        f (x.1 - (v.1 : ℝ) / R k, x.2.1 - (v.2.1 : ℝ) / R k, x.2.2 - (v.2.2 : ℝ) / R k)) σ : ℂ)) ∂(μ k) =
      ∫ σ, Complex.exp (Complex.I * (smr (R k) (S k) f σ : ℂ)) ∂(μ k) := by
  have := H.prob k
  simp only [smr_shift (H.R_pos k) (S k) hf]
  exact (H.trans k).integral_shift v ((localOn_smr (H.R_pos k) (S k) hf).comp
    fun x => Complex.exp (Complex.I * (x : ℂ)))

/-- The mean of a smear is the common spin mean times the mesh sum. -/
private lemma mean_eq (k : ℕ) {L : ℕ} {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) :
    ∫ σ, smr (R k) (S k) f σ ∂(μ k) =
      ((S k)⁻¹ * (R k : ℝ) ^ 3 * ∫ σ, spinVal (σ (0, 0, 0)) ∂(μ k)) * mL0 L (R k) f := by
  have := H.prob k
  have hspin : ∀ i : ℤ × ℤ × ℤ, 2 * (μ k {σ | σ i = true}).toReal - 1 =
      ∫ σ, spinVal (σ (0, 0, 0)) ∂(μ k) := fun i => by
    rw [← integral_spin, ← (H.trans k).integral_shift i (localOn_spin (0, 0, 0))]
    simp only [zero_add]
  rw [integral_smr (μ k) (H.R_pos k) (S k) hf]
  simp only [hspin]
  rw [← Finset.sum_mul, mL0]
  have hR0 : (R k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := H.R_pos k; omega)
  field_simp

end ScaledLaws

/-! ### The limit field -/

private lemma TestF.add {f g : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) (hg : TestF g) :
    TestF (fun x => f x + g x) := by
  have h := hf.lin hg 1 1
  simp only [one_mul] at h
  exact h

private lemma testF_zero : TestF fun _ => 0 := testF_of_suppIn contDiff_const (L := 0) fun _ _ => rfl

/-- The tests as a real vector space. -/
private def testSub : Submodule ℝ ((ℝ × ℝ × ℝ) → ℝ) where
  carrier := {f | TestF f}
  add_mem' := fun hf hg => TestF.add hf hg
  zero_mem' := testF_zero
  smul_mem' := fun c _ hf => TestF.smul hf c

/-- A probability law on `(ℝ³ → ℝ) → ℝ` whose coordinates are almost surely linear on tests. -/
private structure LimitField (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) : Prop where
  prob : IsProbabilityMeasure P
  lin : ∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), TestF f → TestF g →
    (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
      fun ω => a * ω f + b * ω g

/-- Convergence of the characteristic functional of the smears on tests. -/
private def ConvTo (R : ℕ → ℕ) (S : ℕ → ℝ) (μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool))
    (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) : Prop :=
  ∀ f, TestF f → Tendsto
    (fun k => ∫ σ, Complex.exp (Complex.I * (smr (R k) (S k) f σ : ℂ)) ∂(μ k)) atTop
    (𝓝 (∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P))

/-- The covariance form of a law on `(ℝ³ → ℝ) → ℝ`. -/
private noncomputable def covF (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) (f g : (ℝ × ℝ × ℝ) → ℝ) : ℝ :=
  (∫ ω, ω f * ω g ∂P) - (∫ ω, ω f ∂P) * ∫ ω, ω g ∂P

namespace LimitField

variable {P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)} (hP : LimitField P)

include hP

private lemma smul {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) (a : ℝ) :
    (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x)) =ᵐ[P] fun ω => a * ω f := by
  have h := hP.lin a 0 f f hf hf
  simpa only [zero_mul, add_zero] using h

private lemma add {f g : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) (hg : TestF g) :
    (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => f x + g x)) =ᵐ[P] fun ω => ω f + ω g := by
  have h := hP.lin 1 1 f g hf hg
  simpa only [one_mul] using h

/-- Invariance of the characteristic functional under a linear relabelling of the tests gives
invariance of the law and of the covariance form. -/
private lemma measurePreserving_act (hvan : ∀ f, ¬ TestF f →
      (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0)
    (act : ((ℝ × ℝ × ℝ) → ℝ) → ((ℝ × ℝ × ℝ) → ℝ))
    (hact : ∀ f, TestF f → TestF (act f)) (hact' : ∀ f, TestF (act f) → TestF f)
    (hlin : ∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ),
      act (fun x => a * f x + b * g x) = fun x => a * act f x + b * act g x)
    (hchar : ∀ f, TestF f → ∫ ω, Complex.exp (Complex.I * (ω (act f) : ℂ)) ∂P =
      ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P) :
    MeasurePreserving (fun (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ) f => ω (act f)) P P ∧
    ∀ f g, TestF f → TestF g → covF P (act f) (act g) = covF P f g := by
  have := hP.prob
  have h21 := sec2_g1_quantile_coupling_smooth_approx_and_charfun_law_proof.{0, 0, 0, 0}.2.2.2
  let X : testSub → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ := fun f ω => ω f.1
  let actT : Unit → testSub → testSub := fun _ f => ⟨act f.1, hact f.1 f.2⟩
  have hjoint := h21.1 P X actT (fun f => measurable_pi_apply f.1)
    (fun a b f g => hP.lin a b f.1 g.1 f.2 g.2)
    (fun _ a b f g => Subtype.ext (hlin a b f.1 g.1)) (fun _ f => hchar f.1 f.2) ()
  constructor
  · refine h21.2 P act {f | TestF f} (fun f hf => hact f hf) (fun f hf hf' => hf (hact' f hf')) hvan
      fun J hJ => ?_
    let e := J.equivFin
    let fs : Fin J.card → testSub := fun m => ⟨(e.symm m).1, hJ _ (e.symm m).2⟩
    have hlaw := (hjoint J.card fs).1
    have hperm : Measurable fun (v : Fin J.card → ℝ) (i : ↥J) => v (e i) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
    have h1 : Measurable fun (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ) (m : Fin J.card) =>
        X (actT () (fs m)) ω := measurable_pi_iff.mpr fun m => measurable_pi_apply _
    have h2 : Measurable fun (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ) (m : Fin J.card) => X (fs m) ω :=
      measurable_pi_iff.mpr fun m => measurable_pi_apply _
    have hmap := congrArg (Measure.map fun (v : Fin J.card → ℝ) (i : ↥J) => v (e i)) hlaw
    rw [Measure.map_map hperm h1, Measure.map_map hperm h2] at hmap
    have e1 : (fun (v : Fin J.card → ℝ) (i : ↥J) => v (e i)) ∘
        (fun (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ) (m : Fin J.card) => X (actT () (fs m)) ω) =
        fun ω (i : ↥J) => ω (act i.1) := by
      funext ω i
      change ω (act (e.symm (e i)).1) = ω (act i.1)
      rw [Equiv.symm_apply_apply]
    have e2 : (fun (v : Fin J.card → ℝ) (i : ↥J) => v (e i)) ∘
        (fun (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ) (m : Fin J.card) => X (fs m) ω) =
        fun ω (i : ↥J) => ω i.1 := by
      funext ω i
      change ω (e.symm (e i)).1 = ω i.1
      rw [Equiv.symm_apply_apply]
    rwa [e1, e2] at hmap
  · intro f g hf hg
    let fs : Fin 2 → testSub := ![⟨f, hf⟩, ⟨g, hg⟩]
    have hF := (hjoint 2 fs).2
    have hm : ∀ F : (Fin 2 → ℝ) → ℝ, Measurable F →
        ∫ ω, F (fun i => X (actT () (fs i)) ω) ∂P = ∫ ω, F (fun i => X (fs i) ω) ∂P :=
      fun F hF' => hF F hF'.aemeasurable
    have e1 := hm (fun v => v 0 * v 1) ((measurable_pi_apply 0).mul (measurable_pi_apply 1))
    have e2 := hm (fun v => v 0) (measurable_pi_apply 0)
    have e3 := hm (fun v => v 1) (measurable_pi_apply 1)
    unfold covF
    exact congrArg₂ (· - ·) e1 (congrArg₂ (· * ·) e2 e3)

end LimitField

namespace ScaledLaws

variable {R : ℕ → ℕ} {S β h : ℕ → ℝ} {hβ : ∀ k, 0 ≤ β k}
  {μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)} {G : ℤ × ℤ × ℤ → ℝ} {sR : ℕ → ℝ}
  {C_K C_m c_S C_crit Δ : ℝ} (H : ScaledLaws R S β h hβ μ G sR C_K C_m c_S C_crit Δ)
  {P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)} (hP : LimitField P) (hc : ConvTo R S μ P)

include H hP hc

/-- Joint characteristic functions, joint moments, covariances and log-Laplace functions
converge to those of the limit field (`Step 1b`). -/
private lemma limit_facts :
    (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, TestF (g l)) → ∀ t : Fin d → ℝ,
      Tendsto (fun k => ∫ σ, Complex.exp (Complex.I *
          ((∑ l : Fin d, t l * smr (R k) (S k) (g l) σ : ℝ) : ℂ)) ∂(μ k)) atTop
        (𝓝 (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) ∧
    (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, TestF (g l)) →
      Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ∏ l : Fin d, ω (g l)) P ∧
      Tendsto (fun k => ∫ σ, ∏ l : Fin d, smr (R k) (S k) (g l) σ ∂(μ k)) atTop
        (𝓝 (∫ ω, ∏ l : Fin d, ω (g l) ∂P))) ∧
    (∀ f g, TestF f → TestF g →
      Tendsto (fun k => (∫ σ, smr (R k) (S k) f σ * smr (R k) (S k) g σ ∂(μ k)) -
          (∫ σ, smr (R k) (S k) f σ ∂(μ k)) * ∫ σ, smr (R k) (S k) g σ ∂(μ k)) atTop
        (𝓝 (covF P f g)) ∧
      Tendsto (fun k => ∫ σ, (smr (R k) (S k) f σ - ∫ τ, smr (R k) (S k) f τ ∂(μ k)) ^ 2 ∂(μ k))
        atTop (𝓝 (∫ ω, (ω f - ∫ ω', ω' f ∂P) ^ 2 ∂P))) ∧
    (∀ f, TestF f → 0 < ∫ ω, Real.exp (ω f) ∂P ∧
      Tendsto (fun k => Real.log (∫ σ, Real.exp (smr (R k) (S k) f σ -
          ∫ τ, smr (R k) (S k) f τ ∂(μ k)) ∂(μ k))) atTop
        (𝓝 (Real.log (∫ ω, Real.exp (ω f - ∫ ω', ω' f ∂P) ∂P)))) := by
  have := H.prob
  have := hP.prob
  have hsupp : ∀ f : testSub, ∃ L : ℕ, 1 ≤ L ∧ SuppIn L f.1 := fun f => TestF.suppIn f.2
  have hstep := sec2_random_field_charFun_expMom_connector_proof (Test := testSub) μ P
    (fun k f σ => smr (R k) (S k) f.1 σ) (fun f ω => ω f.1)
    (fun k f => (measurable_smr _ _ _).aemeasurable) (fun f => (measurable_pi_apply f.1).aemeasurable)
    (fun k => Eventually.of_forall fun σ => by
      have h0 := smr_eq_box (L := 0) (H.R_pos k) (S k) (f := fun _ => 0) (fun _ _ => rfl) σ
      simp only [zero_mul, Finset.sum_const_zero, mul_zero] at h0
      exact h0)
    (fun k f g => Eventually.of_forall fun σ => by
      obtain ⟨L, -, hL⟩ := hsupp f
      obtain ⟨L', -, hL'⟩ := hsupp g
      have h1 := smr_linear (H.R_pos k) (S k) (hL.mono (le_max_left L L'))
        (hL'.mono (le_max_right L L')) 1 1 σ
      simp only [one_mul] at h1
      exact h1)
    (fun k a f => Eventually.of_forall fun σ => by
      obtain ⟨L, -, hL⟩ := hsupp f
      exact smr_smul (H.R_pos k) (S k) hL a σ)
    (by
      have h0 := hP.smul (f := fun _ => 0) testSub.zero_mem 0
      simp only [zero_mul] at h0
      exact h0)
    (fun f g => hP.add f.2 g.2) (fun a f => hP.smul f.2 a) (fun f => hc f.1 f.2)
    (fun f => by
      obtain ⟨M, hM⟩ := H.expMom f.2 1
      simp only [one_mul] at hM
      exact ⟨M, hM⟩)
  obtain ⟨h1, h2, h3, h4, -⟩ := hstep
  refine ⟨fun d g hg t => h1 d (fun l => ⟨g l, hg l⟩) t,
    fun d g hg => (h2 d fun l => ⟨g l, hg l⟩).2, fun f g hf hg => h3 ⟨f, hf⟩ ⟨g, hg⟩,
    fun f hf => ⟨(h4 ⟨f, hf⟩).2.1, (h4 ⟨f, hf⟩).2.2.2⟩⟩

private lemma mean_tendsto {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) :
    Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) P ∧
    Tendsto (fun k => ∫ σ, smr (R k) (S k) f σ ∂(μ k)) atTop (𝓝 (∫ ω, ω f ∂P)) := by
  have h := (H.limit_facts hP hc).2.1 1 (fun _ => f) fun _ => hf
  simpa only [Finset.univ_unique, Finset.prod_const, Finset.card_singleton, pow_one] using h

/-- Exponential integrability of the limit field. -/
private lemma integrable_exp {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) (a : ℝ) :
    Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * ω f)) P := by
  have hpos := ((H.limit_facts hP hc).2.2.2 _ (hf.smul a)).1
  have hint : Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (ω fun x => a * f x)) P := by
    by_contra hn
    rw [integral_undef hn] at hpos
    exact lt_irrefl _ hpos
  refine hint.congr ((hP.smul hf a).mono fun ω hω => ?_)
  dsimp only at hω ⊢
  rw [hω]

private lemma mean_le {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) : |∫ ω, ω f ∂P| ≤ C_m * ∫ x, |f x| := by
  obtain ⟨L, -, hL⟩ := hf.suppIn
  exact le_of_tendsto_of_tendsto (H.mean_tendsto hP hc hf).2.abs
    ((mesh_tendsto hf.continuous hL H.R_lim).2.2.const_mul C_m)
    (Eventually.of_forall fun k => H.abs_mean_le hL)

private lemma var_le {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) :
    ∫ ω, (ω f - ∫ ω', ω' f ∂P) ^ 2 ∂P ≤ C_K * ∫ x, (f x) ^ 2 := by
  obtain ⟨L, -, hL⟩ := hf.suppIn
  exact le_of_tendsto_of_tendsto ((H.limit_facts hP hc).2.2.1 f f hf hf).2
    ((mesh_tendsto hf.continuous hL H.R_lim).2.1.const_mul C_K)
    (Eventually.of_forall fun k => H.var k L f hL)

/-- The mean is a constant multiple of Lebesgue measure. -/
private lemma mean_const : ∃ c : ℝ, ∀ f, TestF f → ∫ ω, ω f ∂P = c * ∫ x, f x := by
  have hf0 := cutM_testF 1
  obtain ⟨L0, -, hL0⟩ := hf0.suppIn
  have hpos : 0 < ∫ x, cutM 1 x := by
    have := isAddHaar_r3
    exact hf0.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hf0.2
      (fun x => (radCut_mem _ _ x).1) (x := 0)
      (by rw [cutM_eq_one (by simp)]; exact one_ne_zero)
  have hmesh0 := (mesh_tendsto hf0.continuous hL0 H.R_lim).1
  have hmean0 := (H.mean_tendsto hP hc hf0).2
  refine ⟨(∫ ω, ω (cutM 1) ∂P) / ∫ x, cutM 1 x, fun f hf => ?_⟩
  obtain ⟨L, -, hL⟩ := hf.suppIn
  have hmesh := (mesh_tendsto hf.continuous hL H.R_lim).1
  refine tendsto_nhds_unique (H.mean_tendsto hP hc hf).2
    (((hmean0.div hmesh0 hpos.ne').mul hmesh).congr' ?_)
  filter_upwards [hmesh0.eventually_ne hpos.ne'] with k hk
  simp only [Pi.div_apply]
  rw [H.mean_eq k hL0, H.mean_eq k hL, mul_div_assoc, div_self hk, mul_one]

/-- The proxy bound `(2.1)` for the limit field. -/
private lemma logLaplace_limit_le {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) :
    Real.log (∫ ω, Real.exp (ω f - ∫ ω', ω' f ∂P) ∂P) ≤
      (C_crit / (2 * c_S ^ 2)) * formR Δ (fun x => |f x|) fun x => |f x| := by
  obtain ⟨L, -, hL⟩ := hf.suppIn
  obtain ⟨B, hB⟩ := hf.2.exists_bound_of_continuous hf.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hΔ0 : 0 < Δ := by linarith [H.Δ_mem.1]
  -- smooth approximation of `|f|`
  obtain ⟨hg01, hgz, -, hgsm, δ, hδlim, hδ⟩ :=
    sec2_g1_quantile_coupling_smooth_approx_and_charfun_law_proof.{0, 0, 0, 0}.2.2.1.1 f
      (B * (1 + 2 * (L : ℝ)) ^ 5) (by positivity) (fun x => by
        by_cases hx : (L : ℝ) < ‖x‖
        · rw [hL x hx, abs_zero]
          positivity
        · rw [not_lt] at hx
          have hs : Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) ≤ 2 * L := by
            rw [Real.sqrt_le_left (by positivity)]
            have h3 := sqN_le x
            unfold sqN at h3
            nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx 2, sq_nonneg (L : ℝ)]
          have h1 : 0 < 1 + Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) := by positivity
          rw [le_div_iff₀ (pow_pos h1 5)]
          exact mul_le_mul (hB x) (pow_le_pow_left₀ h1.le (by linarith) 5) (by positivity) hB0)
  set g : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun m x =>
    Real.sqrt ((f x) ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2) - 1 / ((m : ℝ) + 1) with hgdef
  have hgL : ∀ m, SuppIn L (g m) := fun m x hx => hgz m x (hL x hx)
  have hgT : ∀ m, TestF (g m) := fun m => testF_of_suppIn (hgsm hf.1 m) (hgL m)
  have hδ0 : ∀ m, 0 ≤ δ m := fun m =>
    (mul_nonneg (by positivity) (abs_nonneg _)).trans (hδ m 0)
  have hwT := cutM_testF L
  have h17 := (sec2_critical_pair_sum_to_proxy_integral_proof Δ c_S C_crit
    (Real.exp (6 * (L : ℝ) ^ 2)) H.Δ_mem H.c_S_pos H.C_crit_nonneg (Real.exp_pos _).le R sR S
    (fun k => boxQ (L * R k)) G (cutM L) H.R_pos H.sR_pos H.scale H.G_nonneg
    (fun x => (radCut_mem _ _ x).1) hwT.continuous.aestronglyMeasurable
    (hwT.integrable_form hΔ0 H.Δ_mem.2 hwT) (fun k => by
      have hs := H.sR_pos k
      rw [one_div, inv_mul_le_iff₀ (by positivity), mul_comm (sR k ^ 2)]
      refine le_trans ?_ (H.boxSum_le k L)
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine mul_le_of_le_one_left (H.G_nonneg _) ?_
      exact (mul_le_of_le_one_right (radCut_mem _ _ _).1 (radCut_mem _ _ _).2).trans
        (radCut_mem _ _ _).2)
    f g δ B hf.continuous.aestronglyMeasurable (fun m => (hgT m).continuous.aestronglyMeasurable)
    hB0 (fun x => by
      by_cases hx : (L : ℝ) < ‖x‖
      · rw [hL x hx, abs_zero]
        exact mul_nonneg hB0 (radCut_mem _ _ x).1
      · rw [cutM_eq_one (not_lt.mp hx), mul_one]
        exact hB x)
    (fun m x => ⟨(hg01 m x).1, by
      by_cases hx : (L : ℝ) < ‖x‖
      · rw [hL x hx, hgL m x hx, abs_zero, sub_zero, abs_zero]
        exact mul_nonneg (hδ0 m) (radCut_mem _ _ x).1
      · rw [cutM_eq_one (not_lt.mp hx), mul_one]
        refine le_trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ ?_)) (hδ m x)
        linarith [Real.sqrt_nonneg (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)]⟩)
    hδ0 hδlim (fun m => H.crit (g m) (hgT m) (fun x => (hg01 m x).1) L (hgL m))).2.2.2
  exact h17 _ _ (fun k => H.logLaplace_le k hL) ((H.limit_facts hP hc).2.2.2 f hf).2

omit hP in
private lemma charFn_limit_refl {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) :
    ∫ ω, Complex.exp (Complex.I * (ω (fun x => f (x.1, x.2.1, -x.2.2)) : ℂ)) ∂P =
      ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P :=
  tendsto_nhds_unique (hc _ hf.refl) ((hc f hf).congr fun k => (H.charFn_refl k hf).symm)

omit hP in
private lemma charFn_limit_trans {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) (a : ℝ × ℝ × ℝ) :
    ∫ ω, Complex.exp (Complex.I *
        (ω (fun x => f (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)) : ℂ)) ∂P =
      ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P := by
  obtain ⟨L, hL1, hL⟩ := hf.suppIn
  obtain ⟨K, hK0, hK⟩ := hf.lipschitz
  have h18 := (sec2_rotation_and_translation_invariance_to_limit_proof.2 R
    (fun k g => ∫ σ, Complex.exp (Complex.I * (smr (R k) (S k) g σ : ℂ)) ∂(μ k))
    (√(C_K + C_m ^ 2)) H.R_pos H.R_lim (Real.sqrt_nonneg _)
    (fun k M_s v g hg => H.charFn_shift k v (suppIn_iff_max.mpr hg)) L K f a hL1 hK0
    (suppIn_iff_max.mp hL) hK).2
    (fun k g g' hg hg' => H.charFn_sub_le (suppIn_iff_max.mpr hg) (suppIn_iff_max.mpr hg'))
  exact h18.2 (fun g => ∫ ω, Complex.exp (Complex.I * (ω g : ℂ)) ∂P) (hc f hf)
    (hc _ (hf.trans a))

end ScaledLaws

/-! ### The free cubes on `Fin (2 n + 1) ^ 3` -/

/-- The canonical bijection of `Fin (2 n + 1) ^ 3` with `Q_n(0)`. -/
private def finBox (n : ℕ) : Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1) ≃ ↥(boxQ n) :=
  (PieceA.cubeEquiv (0, 0, 0) n).symm

private lemma finBox_val (n : ℕ) (u : Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) :
    (finBox n u).1 = ((u.1.1 : ℤ) - (n : ℤ), (u.2.1.1 : ℤ) - (n : ℤ), (u.2.2.1 : ℤ) - (n : ℤ)) := by
  change ((0 : ℤ) + (u.1.1 : ℤ) - n, (0 : ℤ) + (u.2.1.1 : ℤ) - n, (0 : ℤ) + (u.2.2.1 : ℤ) - n) = _
  simp only [zero_add]

/-- The free cube model read on `Fin (2 n + 1) ^ 3`. -/
private def finCube (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) (h : ℝ) :
    FiniteIsingModel (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) where
  J := fun u v => (cubeModel n β hβ fun _ => h).J (finBox n u) (finBox n v)
  J_symm := fun _ _ => (cubeModel n β hβ fun _ => h).J_symm _ _
  J_nonneg := fun _ _ => (cubeModel n β hβ fun _ => h).J_nonneg _ _
  J_diag := fun _ => (cubeModel n β hβ fun _ => h).J_diag _
  h := fun _ => h

private lemma finCube_J (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) (h : ℝ)
    (u v : Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) :
    (finCube n β hβ h).J u v =
      if |(u.1.1 : ℤ) - v.1.1| + |(u.2.1.1 : ℤ) - v.2.1.1| + |(u.2.2.1 : ℤ) - v.2.2.1| = 1
      then β else 0 := by
  change (if |(finBox n u).1.1 - (finBox n v).1.1| + |(finBox n u).1.2.1 - (finBox n v).1.2.1| +
    |(finBox n u).1.2.2 - (finBox n v).1.2.2| = 1 then β else 0) = _
  rw [finBox_val, finBox_val]
  dsimp only
  simp only [sub_sub_sub_cancel_right]

private lemma sum_finCube {E : Type*} [AddCommMonoid E] [Module ℝ E] (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) (h : ℝ)
    (Φ : SpinConfig (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) → E) :
    ∑ σ, (finCube n β hβ h).prob σ • Φ σ =
      ∑ τ, (cubeModel n β hβ fun _ => h).prob τ • Φ (fun u => τ (finBox n u)) := by
  rw [← Equiv.sum_comp (Equiv.arrowCongr (finBox n) (Equiv.refl Bool)).symm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hprob := prob_comp_equiv (finCube n β hβ h) (cubeModel n β hβ fun _ => h) (finBox n)
    (fun _ _ => rfl) (fun _ => rfl) τ
  change (finCube n β hβ h).prob (fun u => τ (finBox n u)) • Φ (fun u => τ (finBox n u)) = _
  rw [hprob]

/-- The covariance of two smears under a law on `{±1}^{ℤ³}`. -/
private noncomputable def covK (R : ℕ) (S : ℝ) (μ : Measure ((ℤ × ℤ × ℤ) → Bool))
    (f g : (ℝ × ℝ × ℝ) → ℝ) : ℝ :=
  (∫ σ, smr R S f σ * smr R S g σ ∂μ) - (∫ σ, smr R S f σ ∂μ) * ∫ σ, smr R S g σ ∂μ

/-- The covariance of two smears is a finite double sum of spin covariances. -/
private lemma covK_eq (R : ℕ) (S : ℝ) (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) [IsProbabilityMeasure μ]
    {f g : (ℝ × ℝ × ℝ) → ℝ} {Λ Λ' : Finset (ℤ × ℤ × ℤ)} (hf : ∀ i, i ∉ Λ → f (meshPt R i) = 0)
    (hg : ∀ i, i ∉ Λ' → g (meshPt R i) = 0) :
    covK R S μ f g =
      (1 / S ^ 2) * ∑ i ∈ Λ, ∑ j ∈ Λ', f (meshPt R i) * g (meshPt R j) * covS μ i j := by
  have hmul : ∀ σ : (ℤ × ℤ × ℤ) → Bool, smr R S f σ * smr R S g σ =
      (1 / S ^ 2) * ∑ i ∈ Λ, ∑ j ∈ Λ', f (meshPt R i) * g (meshPt R j) *
        (spinVal (σ i) * spinVal (σ j)) := by
    intro σ
    rw [smr_eq_sum R S hf, smr_eq_sum R S hg, mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    · rw [one_div, sq, mul_inv]
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hI : ∀ {f : (ℝ × ℝ × ℝ) → ℝ} {Λ : Finset (ℤ × ℤ × ℤ)},
      (∀ i, i ∉ Λ → f (meshPt R i) = 0) →
      ∫ σ, smr R S f σ ∂μ = S⁻¹ * ∑ i ∈ Λ, f (meshPt R i) * ∫ σ, spinVal (σ i) ∂μ := by
    intro f Λ hf
    simp only [smr_eq_sum R S hf]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (integrable_spin μ i).const_mul _]
    simp only [integral_const_mul]
  unfold covK
  simp only [hmul]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_spin_mul μ i j).const_mul _, hI hf, hI hg, mul_mul_mul_comm, Finset.sum_mul_sum,
    show S⁻¹ * S⁻¹ = 1 / S ^ 2 by rw [one_div, sq, mul_inv], ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_finsetSum _ fun j _ => (integrable_spin_mul μ i j).const_mul _,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, covS_eq]
  ring

/-! ### The reflection block -/

/-- Conclusion (f): the OS–GNS Hilbert space, its semigroup and the sharp gap `m`. -/
private def OSBlock (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) (H_OS : Type) [NormedAddCommGroup H_OS]
    [InnerProductSpace ℝ H_OS] (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) (m : ℝ) : Prop :=
  let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
    {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
      (∀ l, PosTestF (f l)) ∧ (∀ l, 0 ≤ K l) ∧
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
    {r : ℝ | ∀ f, PosTestF f → ∀ t : ℝ, 0 ≤ t →
      ‖S_semi t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
  closure (ι '' 𝒜_cyl) = Set.univ ∧
  (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
    @inner ℝ H_OS _ (ι G) (ι H) =
      (∫ ω, star (G (fun f => ω (fun x => f (x.1, x.2.1, -x.2.2)))) * H ω ∂P).re) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) =
    ι (fun ω => G (fun f => ω (fun x => f (x.1 - 0, x.2.1 - 0, x.2.2 - t))))) ∧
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
  BddAbove R_linear ∧ sSup R_linear = m

/-- Radial covariance decay of the limit field at rate `m`. -/
private def RadialDecay (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) (m : ℝ) : Prop :=
  ∀ (φ : (ℝ × ℝ × ℝ) → ℝ) (r₀ r₁ : ℝ), TestF φ → 0 < r₀ → r₀ < r₁ →
    (∀ x y : ℝ × ℝ × ℝ, Real.sqrt (sqN x) = Real.sqrt (sqN y) → φ x = φ y) →
    tsupport φ ⊆ {y : ℝ × ℝ × ℝ | Real.sqrt (sqN y) ≤ r₀} → ∀ x : ℝ × ℝ × ℝ,
      |covF P φ (fun y => φ (y.1 - x.1, y.2.1 - x.2.1, y.2.2 - x.2.2))| ≤
        covF P φ φ * Real.exp (-m * (Real.sqrt (sqN x) - 2 * r₁))

/-- Convergence of the smear covariances along convergent translations. -/
private def CovConv (R : ℕ → ℕ) (S : ℕ → ℝ) (μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool))
    (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) : Prop :=
  ∀ (φ : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) (xs : ℕ → ℝ × ℝ × ℝ), TestF φ →
    Tendsto xs atTop (𝓝 x) →
    Tendsto (fun k => covK (R k) (S k) (μ k) φ
        (fun y => φ (y.1 - (xs k).1, y.2.1 - (xs k).2.1, y.2.2 - (xs k).2.2))) atTop
      (𝓝 (covF P φ (fun y => φ (y.1 - x.1, y.2.1 - x.2.1, y.2.2 - x.2.2))))

namespace ScaledLaws

variable {R : ℕ → ℕ} {S β h : ℕ → ℝ} {hβ : ∀ k, 0 ≤ β k}
  {μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)} {G : ℤ × ℤ × ℤ → ℝ} {sR : ℕ → ℝ}
  {C_K C_m c_S C_crit Δ : ℝ} (H : ScaledLaws R S β h hβ μ G sR C_K C_m c_S C_crit Δ)

include H

/-- Means of continuous functions of finitely many cube smears converge as `n → ∞`. -/
private lemma finCube_tendsto (k d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ) (hg : ∀ l, TestF (g l))
    (F : (Fin d → ℝ) → ℂ) :
    Tendsto (fun n => ∑ σ, ((finCube n (β k) (hβ k) (h k)).prob σ : ℂ) *
        F (fun l => (S k)⁻¹ * ∑ u : Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1),
          g l ((((u.1.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) / (R k : ℝ),
            (((u.2.1.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) / (R k : ℝ),
            (((u.2.2.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) / (R k : ℝ)) * spinVal (σ u))) atTop
      (𝓝 (∫ σ, F (fun l => smr (R k) (S k) (g l) σ) ∂(μ k))) := by
  have := H.prob k
  choose Ls hLs1 hLs using fun l => (hg l).suppIn
  let L := Finset.univ.sup Ls
  have hL : ∀ l, SuppIn L (g l) := fun l => (hLs l).mono (Finset.le_sup (Finset.mem_univ l))
  have hloc : LocalOn (boxQ (L * R k)) (fun σ => F fun l => smr (R k) (S k) (g l) σ) :=
    fun σ σ' h' => congrArg F (funext fun l => localOn_smr (H.R_pos k) (S k) (hL l) σ σ' h')
  refine ((H.exh k).tendsto hloc).congr' ?_
  filter_upwards [eventually_ge_atTop (L * R k)] with n hn
  simp only [← Complex.real_smul]
  rw [sum_finCube n (β k) (hβ k) (h k)]
  unfold cubeAvg
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine congrArg _ (congrArg F (funext fun l => ?_))
  rw [smr_extCfg (H.R_pos k) hn (S k) (hL l), ← Equiv.sum_comp (finBox n)]
  refine congrArg _ (Finset.sum_congr rfl fun u _ => ?_)
  rw [meshPt, finBox_val]

/-- Two-spin covariances of the cubes converge as `n → ∞`. -/
private lemma finCube_cov_tendsto (k : ℕ) (i j : ℤ × ℤ × ℤ) :
    Tendsto (fun n => (finCube n (β k) (hβ k) (h k)).cov
        (fun σ => ∑ u : Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1),
          if ((u.1.1 : ℤ) - (n : ℤ), (u.2.1.1 : ℤ) - (n : ℤ), (u.2.2.1 : ℤ) - (n : ℤ)) = i
          then spinVal (σ u) else 0)
        (fun σ => ∑ u : Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1),
          if ((u.1.1 : ℤ) - (n : ℤ), (u.2.1.1 : ℤ) - (n : ℤ), (u.2.2.1 : ℤ) - (n : ℤ)) = j
          then spinVal (σ u) else 0)) atTop (𝓝 (covS (μ k) i j)) := by
  have := H.prob k
  refine ((H.exh k).tendsto_cov i j).congr' ?_
  filter_upwards [(H.exh k).eventually_subset {i, j}] with n hn
  have hi : i ∈ boxQ n := hn (Finset.mem_insert_self _ _)
  have hj : j ∈ boxQ n := hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hsite : ∀ (i : ℤ × ℤ × ℤ), i ∈ boxQ n → ∀ τ : SpinConfig ↥(boxQ n),
      (∑ u : Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1),
        if ((u.1.1 : ℤ) - (n : ℤ), (u.2.1.1 : ℤ) - (n : ℤ), (u.2.2.1 : ℤ) - (n : ℤ)) = i
        then spinVal (τ (finBox n u)) else 0) = spinVal (extCfg τ i) := by
    intro i hi τ
    simp only [← finBox_val]
    rw [Equiv.sum_comp (finBox n) (fun v : ↥(boxQ n) => if v.1 = i then spinVal (τ v) else 0),
      Finset.sum_eq_single ⟨i, hi⟩, ite_eq_left rfl, extCfg_of_mem τ hi]
    · intro v _ hv
      exact ite_eq_right fun h0 => hv (Subtype.ext h0)
    · exact fun h0 => absurd (Finset.mem_univ _) h0
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  simp only [← smul_eq_mul (a := (finCube n (β k) (hβ k) (h k)).prob _)]
  rw [sum_finCube n (β k) (hβ k) (h k), sum_finCube n (β k) (hβ k) (h k),
    sum_finCube n (β k) (hβ k) (h k)]
  simp only [hsite i hi, hsite j hj]
  rfl

end ScaledLaws

/-! ### Applying the concrete reflection block (`Step 2d`) -/

private lemma matR_matR (O O' : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ × ℝ × ℝ) :
    matR O (matR O' x) = matR (O * O') x := by
  simp only [matR, Matrix.mul_apply, Fin.sum_univ_three]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

private lemma matR_one (x : ℝ × ℝ × ℝ) : matR 1 x = x := by simp [matR]

private lemma testF_of_mat {f : (ℝ × ℝ × ℝ) → ℝ} {O : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : O.transpose * O = 1) (hf : TestF fun x => f (matR O x)) : TestF f := by
  have hO' : O * O.transpose = 1 := mul_eq_one_comm.mp hO
  have h := hf.mat (O := O.transpose) (by rw [Matrix.transpose_transpose]; exact hO')
  simp only [matR_matR, hO', matR_one] at h
  exact h

private lemma testF_of_refl {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF fun x => f (x.1, x.2.1, -x.2.2)) :
    TestF f := by
  have h := hf.refl
  simp only [neg_neg] at h
  exact h

private lemma testF_of_trans {f : (ℝ × ℝ × ℝ) → ℝ} (a : ℝ × ℝ × ℝ)
    (hf : TestF fun x => f (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)) : TestF f := by
  have h := hf.trans (-a.1, -a.2.1, -a.2.2)
  simp only [sub_neg_eq_add, add_sub_cancel_right] at h
  exact h

private lemma boxQ_eq (L : ℕ) : boxQ L = Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ
    Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
  simp only [boxQ, PieceA.cubePts, zero_sub, zero_add]

namespace ScaledLaws

variable {R : ℕ → ℕ} {S β h : ℕ → ℝ} {hβ : ∀ k, 0 ≤ β k}
  {μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)} {G : ℤ × ℤ × ℤ → ℝ} {sR : ℕ → ℝ}
  {C_K C_m c_S C_crit Δ : ℝ} (H : ScaledLaws R S β h hβ μ G sR C_K C_m c_S C_crit Δ)
  {P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)} (hP : LimitField P) (hc : ConvTo R S μ P)

include H hP hc

/-- Reflection and translation invariance of the limit law, the OS–GNS space with its sharp gap,
radial covariance decay at that rate, and covariance convergence. -/
private theorem reflection_block
    (hvan : ∀ f, ¬ TestF f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0)
    {C_cov c_lat C_scale : ℝ} {A_R : ℕ → ℝ} (hCcov : 0 ≤ C_cov) (hclat : 0 < c_lat)
    (hCscale : 0 ≤ C_scale)
    (hA : ∀ k, 0 ≤ A_R k ∧ A_R k * (R k : ℝ) ^ 6 ≤ C_scale * (S k) ^ 2)
    (hdecay : ∀ (k : ℕ) (i j : ℤ × ℤ × ℤ), (R k : ℝ) ≤ |((j.2.2 - i.2.2 : ℤ) : ℝ)| →
      covS (μ k) i j ≤
        C_cov * A_R k * Real.exp (-c_lat * |((j.2.2 - i.2.2 : ℤ) : ℝ)| / (R k : ℝ)))
    (hrot : ∀ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 → O.det = 1 → ∀ f, TestF f →
      ∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matR O x)) : ℂ)) ∂P =
        ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P)
    (hpos : ∃ w₀, PosTestF w₀ ∧ 0 < covF P (fun x => w₀ (x.1, x.2.1, -x.2.2)) w₀) :
    MeasurePreserving (fun (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ) f => ω (fun x => f (x.1, x.2.1, -x.2.2))) P P ∧
    (∀ a : ℝ × ℝ × ℝ, MeasurePreserving (fun (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ) f =>
      ω (fun x => f (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2))) P P) ∧
    ∃ (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
      (_ : CompleteSpace H_OS) (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
      (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) (m : ℝ),
      OSBlock P H_OS ι S_semi m ∧ RadialDecay P m ∧ CovConv R S μ P := by
  have hprob := H.prob
  have hprobP := hP.prob
  have hrefl := (hP.measurePreserving_act hvan (fun f x => f (x.1, x.2.1, -x.2.2))
    (fun f hf => hf.refl) (fun f hf => testF_of_refl hf) (fun _ _ _ _ => rfl)
    fun f hf => H.charFn_limit_refl hc hf).1
  have htrans : ∀ a : ℝ × ℝ × ℝ, MeasurePreserving (fun (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ) f =>
      ω (fun x => f (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2))) P P := fun a =>
    (hP.measurePreserving_act hvan (fun f x => f (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2))
      (fun f hf => hf.trans a) (fun f hf => testF_of_trans a hf) (fun _ _ _ _ => rfl)
      fun f hf => H.charFn_limit_trans hc hf a).1
  have hcovrot : ∀ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 → O.det = 1 →
      ∀ f g, TestF f → TestF g →
        covF P (fun x => f (matR O x)) (fun x => g (matR O x)) = covF P f g := fun O hO hdet =>
    (hP.measurePreserving_act hvan (fun f x => f (matR O x)) (fun f hf => hf.mat hO)
      (fun f hf => testF_of_mat hO hf) (fun _ _ _ _ => rfl) fun f hf => hrot O hO hdet f hf).2
  refine ⟨hrefl, htrans, ?_⟩
  obtain ⟨H_OS, i1, i2, i3, ι, S_semi, m, h1, h2, h3, h4⟩ :=
    sec2_concrete_reflection_block_and_helper10_from_K1_to_K5_proof P μ R H.R_pos S H.S_pos
      (fun k => smr (R k) (S k)) (fun k n => finCube n (β k) (hβ k) (h k)) (fun k => covS (μ k))
      (fun k n => ⟨fun u v => by
          rw [finCube_J, finCube_J]
          have hu := u.2.2.2
          have hv := v.2.2.2
          have h3 : |((Fin.rev u.2.2).1 : ℤ) - (Fin.rev v.2.2).1| = |(u.2.2.1 : ℤ) - v.2.2.1| := by
            rw [Fin.val_rev, Fin.val_rev, abs_sub_comm (u.2.2.1 : ℤ)]
            congr 1
            omega
          dsimp only
          rw [h3], fun _ => rfl, fun u v hu hv => by
          rw [finCube_J, ite_eq_right]
          have h3 : 2 ≤ |(u.2.2.1 : ℤ) - v.2.2.1| := by
            rw [abs_of_nonneg (by omega)]
            omega
          have ha := abs_nonneg ((u.1.1 : ℤ) - v.1.1)
          have hb := abs_nonneg ((u.2.1.1 : ℤ) - v.2.1.1)
          omega⟩)
      (fun k f _ => (measurable_smr _ _ _).aemeasurable)
      (fun f _ => (measurable_pi_apply f).aemeasurable)
      (fun k d g hg F _ => H.finCube_tendsto k d g hg F)
      (fun k i j => H.finCube_cov_tendsto k i j)
      (H.limit_facts hP hc).1 (fun g hg a => H.expMom hg a)
      ⟨C_K + C_m ^ 2, add_nonneg H.C_K_nonneg (sq_nonneg _), fun k B g _ hB => by
        have hs : SuppIn B g := fun x hx => by
          by_contra hne
          obtain ⟨b1, b2, b3⟩ := hB x hne
          exact absurd (max_le b1 (max_le b2 b3)) (not_le.mpr hx)
        have hsec := H.second_le (k := k) hs
        unfold mL2 mL1 at hsec
        rw [boxQ_eq, one_div] at hsec
        exact hsec⟩
      ⟨C_cov, c_lat, C_scale, A_R, hCcov, hclat, hCscale, hA, hdecay⟩
      hrefl htrans hcovrot hpos
  refine ⟨H_OS, i1, i2, i3, ι, S_semi, m, ?_, fun φ r₀ r₁ hφ h0 h01 hrad hsup x =>
    (h3 φ r₀ r₁ hφ h0 h01 hrad hsup x).1, fun φ x xs hφ hx => h4 φ x xs hφ hx⟩
  obtain ⟨a1, -, -, -, -, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h1
  exact ⟨a1, a6, a7, a8, a9, a10, a11, a12, a13, h2⟩

end ScaledLaws

/-! ### The bump covariances (`(J7)`) -/

private lemma bump_covK_eq {R : ℕ} (hR : 1 ≤ R) (S : ℝ) (μ : Measure ((ℤ × ℤ × ℤ) → Bool))
    [IsProbabilityMeasure μ] {φ : (ℝ × ℝ × ℝ) → ℝ} {r : ℝ}
    (hφ : ∀ x : ℝ × ℝ × ℝ, r < ‖x‖ → φ x = 0) (x : ℝ × ℝ × ℝ) :
    covK R S μ φ (fun y => φ (y.1 - x.1, y.2.1 - x.2.1, y.2.2 - x.2.2)) =
      (1 / S ^ 2) * ∑ i ∈ PieceA.cubePts (0, 0, 0) (Nat.ceil (r * (R : ℝ)) + 1),
        ∑ j ∈ PieceA.cubePts (Int.floor (x.1 * (R : ℝ)), Int.floor (x.2.1 * (R : ℝ)),
            Int.floor (x.2.2 * (R : ℝ))) (Nat.ceil (r * (R : ℝ)) + 1),
          φ (meshPt R i) * φ ((meshPt R j).1 - x.1, (meshPt R j).2.1 - x.2.1,
            (meshPt R j).2.2 - x.2.2) * covS μ i j := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hceil : r * R ≤ (Nat.ceil (r * (R : ℝ)) : ℝ) := Nat.le_ceil _
  refine covK_eq R S μ (fun i hi => hφ _ ?_) (fun j hj => hφ _ ?_)
  · rw [norm_meshPt R hR, lt_div_iff₀ hR0]
    rw [mem_boxQ_iff, not_le] at hi
    push_cast at hi
    linarith
  · by_contra hle
    rw [not_lt, norm3_max, max_le_iff, max_le_iff] at hle
    refine hj ((PieceA.mem_cubePts).mpr ?_)
    have key : ∀ (jj : ℤ) (t : ℝ), |(jj : ℝ) / R - t| ≤ r →
        |jj - Int.floor (t * R)| ≤ ((Nat.ceil (r * (R : ℝ)) + 1 : ℕ) : ℤ) := by
      intro jj t ht
      have h1 : |(jj : ℝ) - t * R| ≤ r * R := by
        have h2 : (jj : ℝ) - t * R = ((jj : ℝ) / R - t) * R := by field_simp
        rw [h2, abs_mul, abs_of_pos hR0]
        exact mul_le_mul_of_nonneg_right ht hR0.le
      have h3 := abs_le.mp h1
      have h4 := Int.floor_le (t * R)
      have h5 := Int.lt_floor_add_one (t * R)
      have h6 : |((jj - Int.floor (t * R) : ℤ) : ℝ)| ≤ ((Nat.ceil (r * (R : ℝ)) + 1 : ℕ) : ℝ) := by
        push_cast
        rw [abs_le]
        constructor <;> linarith [h3.1, h3.2]
      exact_mod_cast h6
    exact ⟨key _ _ hle.1, key _ _ hle.2.1, key _ _ hle.2.2⟩

/-- `(J7)`: bump covariances along subsequences and convergent centres. -/
private theorem bump_block {R : ℕ → ℕ} {S : ℕ → ℝ} {μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)}
    {P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)} {m : ℝ} (hR : ∀ k, 1 ≤ R k)
    (hprob : ∀ k, IsProbabilityMeasure (μ k)) (κ : ℕ) (hdecay : RadialDecay P m)
    (hconv : CovConv (fun k => R (k + κ)) (fun k => S (k + κ)) (fun k => μ (k + κ)) P)
    (r_0 : ℝ) (hr0 : 0 < r_0) :
    ∃ (φ : (ℝ × ℝ × ℝ) → ℝ) (C_lim : (ℝ × ℝ × ℝ) → ℝ) (C_bump : ℝ),
      0 ≤ C_bump ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, Real.sqrt (sqN x) ≤ r_0 / 2 → 1 ≤ φ x) ∧
      (∀ x, r_0 < Real.sqrt (sqN x) → φ x = 0) ∧
      (∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (x : ℕ → ℝ × ℝ × ℝ) (x₀ : ℝ × ℝ × ℝ),
        Tendsto x atTop (𝓝 x₀) →
        Tendsto (fun n => (1 / S (ψ n) ^ 2) *
          ∑ i ∈ PieceA.cubePts (0, 0, 0) (Nat.ceil (r_0 * (R (ψ n) : ℝ)) + 1),
            ∑ j ∈ PieceA.cubePts (Int.floor ((x n).1 * (R (ψ n) : ℝ)),
              Int.floor ((x n).2.1 * (R (ψ n) : ℝ)), Int.floor ((x n).2.2 * (R (ψ n) : ℝ)))
              (Nat.ceil (r_0 * (R (ψ n) : ℝ)) + 1),
            φ (meshPt (R (ψ n)) i) * φ ((meshPt (R (ψ n)) j).1 - (x n).1,
              (meshPt (R (ψ n)) j).2.1 - (x n).2.1, (meshPt (R (ψ n)) j).2.2 - (x n).2.2) *
              covS (μ (ψ n)) i j) atTop (𝓝 (C_lim x₀))) ∧
      ∀ x : ℝ × ℝ × ℝ, 1 ≤ Real.sqrt (sqN x) →
        C_lim x ≤ C_bump * Real.exp (-m * (Real.sqrt (sqN x) - 2 * r_0)) := by
  have hrs : (r_0 / 2) ^ 2 < (9 / 10 * r_0) ^ 2 := by nlinarith
  let φ := radCut ((r_0 / 2) ^ 2) ((9 / 10 * r_0) ^ 2)
  have hφT : TestF φ := radCut_testF hrs
  have hzero : ∀ x, 9 / 10 * r_0 ≤ Real.sqrt (sqN x) → φ x = 0 := fun x hx => by
    refine radCut_eq_zero hrs ?_
    rw [← Real.sq_sqrt (sqN_nonneg x)]
    exact pow_le_pow_left₀ (by positivity) hx 2
  have hcont : Continuous fun y : ℝ × ℝ × ℝ => Real.sqrt (sqN y) := contDiff_sqN.continuous.sqrt
  have hsup : tsupport φ ⊆ {y : ℝ × ℝ × ℝ | Real.sqrt (sqN y) ≤ 9 / 10 * r_0} := by
    refine closure_minimal (fun y hy => ?_) (isClosed_le hcont continuous_const)
    by_contra hn
    exact hy (hzero y (not_le.mp hn).le)
  have hrad : ∀ x y : ℝ × ℝ × ℝ, Real.sqrt (sqN x) = Real.sqrt (sqN y) → φ x = φ y := by
    intro x y hxy
    have hsq : sqN x = sqN y := by
      rw [← Real.sq_sqrt (sqN_nonneg x), hxy, Real.sq_sqrt (sqN_nonneg y)]
    simp only [φ, radCut, hsq]
  have hdec := hdecay φ (9 / 10 * r_0) r_0 hφT (by positivity) (by linarith) hrad hsup
  refine ⟨φ, fun x => covF P φ (fun y => φ (y.1 - x.1, y.2.1 - x.2.1, y.2.2 - x.2.2)), covF P φ φ,
    ?_, fun x => (radCut_mem _ _ x).1, fun x hx => ?_, fun x hx => hzero x (by linarith), ?_,
    fun x _ => (le_abs_self _).trans (hdec x)⟩
  · exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hdec 0)) (Real.exp_pos _)
  · refine (radCut_eq_one hrs ?_).ge
    rw [← Real.sq_sqrt (sqN_nonneg x)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  · intro ψ hψ x x₀ hx
    -- extend `x ∘ ψ⁻¹` by `x₀` to all shifted indices
    classical
    let xs : ℕ → ℝ × ℝ × ℝ := fun k => if hk : ∃ n, ψ n = k + κ then x hk.choose else x₀
    have hxs : Tendsto xs atTop (𝓝 x₀) := by
      rw [tendsto_nhds]
      intro U hU hxU
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.eventually_mem (hU.mem_nhds hxU))
      refine eventually_atTop.mpr ⟨ψ N, fun k hk => ?_⟩
      by_cases hex : ∃ n, ψ n = k + κ
      · simp only [xs, dite_eq_left hex]
        refine hN _ (hψ.le_iff_le.mp ?_)
        rw [hex.choose_spec]
        omega
      · simp only [xs, dite_eq_right hex]
        exact hxU
    have hlim := hconv φ x₀ xs hφT hxs
    have hshift : Tendsto (fun n => ψ n - κ) atTop atTop :=
      (tendsto_sub_atTop_nat κ).comp hψ.tendsto_atTop
    refine (hlim.comp hshift).congr' ?_
    filter_upwards [eventually_ge_atTop κ] with n hn
    have hn' : ψ n - κ + κ = ψ n := Nat.sub_add_cancel (hn.trans hψ.le_apply)
    have hxn : xs (ψ n - κ) = x n := by
      have hex : ∃ n', ψ n' = ψ n - κ + κ := ⟨n, hn'.symm⟩
      simp only [xs, dite_eq_left hex]
      exact congrArg x (hψ.injective (hex.choose_spec.trans hn'))
    have := hprob (ψ n)
    simp only [Function.comp_apply]
    rw [hn', hxn]
    exact bump_covK_eq (hR _) _ (μ (ψ n)) (r := r_0) (fun y hy => hzero y (by
      linarith [norm_le_sqrt_sqN y])) (x n)

/-! ### Comparison of the bulk laws with and without field -/

/-- Switching on the constant field `h` changes the mean of a `1`-Lipschitz function of a smear by
at most `|h| χ` times the normalized `ℓ¹` norm of the test. -/
private lemma lipschitz_compare {μ μ0 : Measure ((ℤ × ℤ × ℤ) → Bool)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ0] {β h : ℝ} {hβ : 0 ≤ β} (hμ : Exhausts μ β hβ h)
    (hμ0 : Exhausts μ0 β hβ 0) {K : ℤ × ℤ × ℤ → ℝ} (hdom : CovDominated β hβ K) {χ : ℝ}
    (hχ : 0 ≤ χ) (hsum : ∀ T : Finset (ℤ × ℤ × ℤ), ∑ v ∈ T, K v ≤ χ) {L R : ℕ} (hR : 1 ≤ R)
    {S : ℝ} (hS : 0 < S) {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) {g : ℝ → ℝ}
    (hg : ∀ x y, |g x - g y| ≤ |x - y|) :
    |∫ σ, g (smr R S f σ) ∂μ - ∫ σ, g (smr R S f σ) ∂μ0| ≤
      |h| / S * χ * ∑ i ∈ boxQ (L * R), |f (meshPt R i)| := by
  have hloc := (localOn_smr hR S hf).comp g
  refine le_of_tendsto ((hμ.tendsto hloc).sub (hμ0.tendsto hloc)).abs ?_
  filter_upwards [eventually_ge_atTop (L * R)] with n hn
  have hfield : ∀ t : ℝ, tiltedFiniteIsing (cubeModel n β hβ fun _ => 0) (fun _ => h) t =
      cubeModel n β hβ fun _ => 0 + t * h := fun _ => rfl
  have h21 := sec2_g1_quantile_coupling_smooth_approx_and_charfun_law_proof.{0, 0, 0, 0}.1
    (cubeModel n β hβ fun _ => 0) h S χ (fun i => f (meshPt R i.1)) g hS hχ (fun _ => rfl) hg
    (fun t _ => ⟨fun i j => (hdom n _ i j).1, fun i => by
      refine (Finset.sum_le_sum fun j _ => (hdom n _ i j).2).trans ?_
      have hinj : Function.Injective fun j : ↥(boxQ n) => i.1 - j.1 :=
        fun a b hab => Subtype.ext (sub_right_injective hab)
      exact (Finset.sum_map Finset.univ ⟨_, hinj⟩ K).symm.trans_le (hsum _)⟩)
  dsimp only at h21
  rw [hfield, show (fun _ : ↥(boxQ n) => 0 + 1 * h) = fun _ => h from funext fun _ => by ring] at h21
  have hsmr : ∀ hext : ↥(boxQ n) → ℝ, cubeAvg n β hβ hext (fun σ => g (smr R S f σ)) =
      (cubeModel n β hβ hext).expect
        (fun σ => g (1 / S * ∑ i : ↥(boxQ n), f (meshPt R i.1) * spinVal (σ i))) := by
    intro hext
    unfold cubeAvg FiniteIsingModel.expect
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only
    rw [smr_extCfg hR hn S hf, one_div, smul_eq_mul]
  rw [hsmr, hsmr]
  refine h21.trans (le_of_eq ?_)
  rw [Finset.sum_coe_sort (boxQ n) fun i => |f (meshPt R i)|]
  congr 1
  exact (Finset.sum_subset (boxQ_mono hn) fun i _ hi => by
    rw [hf.sample_zero hR i hi, abs_zero]).symm

/-- The same comparison for characteristic functions. -/
private lemma charFn_compare {μ μ0 : Measure ((ℤ × ℤ × ℤ) → Bool)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ0] {β h : ℝ} {hβ : 0 ≤ β} (hμ : Exhausts μ β hβ h)
    (hμ0 : Exhausts μ0 β hβ 0) {K : ℤ × ℤ × ℤ → ℝ} (hdom : CovDominated β hβ K) {χ : ℝ}
    (hχ : 0 ≤ χ) (hsum : ∀ T : Finset (ℤ × ℤ × ℤ), ∑ v ∈ T, K v ≤ χ) {L R : ℕ} (hR : 1 ≤ R)
    {S : ℝ} (hS : 0 < S) {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) :
    ‖(∫ σ, Complex.exp (Complex.I * (smr R S f σ : ℂ)) ∂μ) -
        ∫ σ, Complex.exp (Complex.I * (smr R S f σ : ℂ)) ∂μ0‖ ≤
      2 * (|h| / S * χ * ∑ i ∈ boxQ (L * R), |f (meshPt R i)|) := by
  have hsplit : ∀ (ν : Measure ((ℤ × ℤ × ℤ) → Bool)) [IsProbabilityMeasure ν],
      ∫ σ, Complex.exp (Complex.I * (smr R S f σ : ℂ)) ∂ν =
        ((∫ σ, Real.cos (smr R S f σ) ∂ν : ℝ) : ℂ) +
          ((∫ σ, Real.sin (smr R S f σ) ∂ν : ℝ) : ℂ) * Complex.I := by
    intro ν _
    have h1 : ∀ σ, Complex.exp (Complex.I * (smr R S f σ : ℂ)) =
        ((Real.cos (smr R S f σ) : ℝ) : ℂ) + ((Real.sin (smr R S f σ) : ℝ) : ℂ) * Complex.I := by
      intro σ
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    simp only [h1]
    rw [integral_add (integrable_smr_comp ν hR S hf fun x => ((Real.cos x : ℝ) : ℂ))
      (integrable_smr_comp ν hR S hf fun x => ((Real.sin x : ℝ) : ℂ) * Complex.I),
      integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  rw [hsplit μ, hsplit μ0]
  have hc := lipschitz_compare hμ hμ0 hdom hχ hsum hR hS hf Real.abs_cos_sub_cos_le
  have hs := lipschitz_compare hμ hμ0 hdom hχ hsum hR hS hf Real.abs_sin_sub_sin_le
  set a := ∫ σ, Real.cos (smr R S f σ) ∂μ
  set b := ∫ σ, Real.cos (smr R S f σ) ∂μ0
  set c := ∫ σ, Real.sin (smr R S f σ) ∂μ
  set d := ∫ σ, Real.sin (smr R S f σ) ∂μ0
  have h2 : ((a : ℂ) + (c : ℂ) * Complex.I) - ((b : ℂ) + (d : ℂ) * Complex.I) =
      ((a - b : ℝ) : ℂ) + ((c - d : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith

/-! ### Short distances: the cumulant and the reflected covariance -/

private lemma dilF_smul (b t : ℝ) (f : (ℝ × ℝ × ℝ) → ℝ) :
    dilF b (fun x => t * f x) = fun x => t * dilF b f x := by
  funext x
  unfold dilF
  ring

private lemma abs_dilF {b : ℝ} (hb : 0 < b) (f : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) :
    |dilF b f x| = dilF b (fun y => |f y|) x := by
  unfold dilF
  rw [abs_mul, abs_of_pos (zpow_pos hb _)]

private lemma formR_smul (Δ a : ℝ) (f : (ℝ × ℝ × ℝ) → ℝ) :
    formR Δ (fun x => a * f x) (fun x => a * f x) = a ^ 2 * formR Δ f f := by
  unfold formR
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p => by ring)

/-- The rescaled dilation `b ^ Δ f_b`. -/
private noncomputable def sdF (Δ b : ℝ) (f : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) : ℝ := b ^ Δ * dilF b f x

private lemma TestF.sd {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) (Δ : ℝ) {b : ℝ} (hb : 0 < b) :
    TestF (sdF Δ b f) := (hf.dil hb).smul (b ^ Δ)

private lemma formR_sdF (Δ : ℝ) (f : (ℝ × ℝ × ℝ) → ℝ) {b : ℝ} (hb : 0 < b) :
    formR Δ (fun x => |sdF Δ b f x|) (fun x => |sdF Δ b f x|) =
      formR Δ (fun x => |f x|) fun x => |f x| := by
  have h1 : (fun x => |sdF Δ b f x|) = fun x => b ^ Δ * dilF b (fun y => |f y|) x := by
    funext x
    rw [sdF, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb Δ), abs_dilF hb]
  rw [h1, formR_smul, formR_dilF Δ _ _ hb, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_mul hb.le,
    ← Real.rpow_add hb]
  have h2 : Δ * ((2 : ℕ) : ℝ) + -(2 * Δ) = 0 := by push_cast; ring
  rw [h2, Real.rpow_zero, one_mul]

/-- A limit field with the bounds used at short distances. -/
private structure ShortBounds (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) (Δ C_p C_m : ℝ) : Prop where
  field : LimitField P
  exp_int : ∀ f, TestF f → ∀ a : ℝ,
    Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * ω f)) P
  proxy : ∀ f, TestF f → Real.log (∫ ω, Real.exp (ω f - ∫ ω', ω' f ∂P) ∂P) ≤
    C_p * formR Δ (fun x => |f x|) fun x => |f x|
  mean : ∀ f, TestF f → |∫ ω, ω f ∂P| ≤ C_m * ∫ x, |f x|
  C_m_nonneg : 0 ≤ C_m

/-- Rescaled exponential moments are bounded uniformly in the dilation `b ≤ 1`. -/
private lemma ShortBounds.expMom {P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)} {Δ C_p C_m : ℝ}
    (hB : ShortBounds P Δ C_p C_m) (hΔ : 0 < Δ) {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) (a : ℝ) :
    ∃ M : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * ω (sdF Δ b f))) P ∧
      ∫ ω, Real.exp (a * ω (sdF Δ b f)) ∂P ≤ M := by
  have := hB.field.prob
  refine ⟨Real.exp (C_p * (a ^ 2 * formR Δ (fun x => |f x|) fun x => |f x|) +
    C_m * (|a| * ∫ x, |f x|)), fun b hb hb1 => ?_⟩
  have hsd := hf.sd Δ hb
  have hint := hB.exp_int _ hsd a
  refine ⟨hint, ?_⟩
  have hg := hsd.smul a
  have hae := hB.field.smul hsd a
  have hpos := integral_exp_pos hint
  rw [← Real.log_le_iff_le_exp hpos]
  have hexp : ∫ ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ, Real.exp (ω fun x => a * sdF Δ b f x) ∂P =
      ∫ ω, Real.exp (a * ω (sdF Δ b f)) ∂P :=
    integral_congr_ae (hae.mono fun ω hω => congrArg Real.exp hω)
  have hproxy := hB.proxy _ hg
  rw [log_integral_exp_center P _ _ (by rw [hexp]; exact hpos), hexp] at hproxy
  have hform : formR Δ (fun x => |a * sdF Δ b f x|) (fun x => |a * sdF Δ b f x|) =
      a ^ 2 * formR Δ (fun x => |f x|) fun x => |f x| := by
    simp only [abs_mul a]
    rw [formR_smul, formR_sdF Δ f hb, sq_abs]
  have hL1 : ∫ x, |a * sdF Δ b f x| ≤ |a| * ∫ x, |f x| := by
    have h1 : ∀ x, |a * sdF Δ b f x| = |a| * (b ^ Δ * |dilF b f x|) := fun x => by
      rw [abs_mul, sdF, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb Δ)]
    simp only [h1]
    rw [integral_const_mul, integral_const_mul, integral_abs_dilF f hb]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (integral_nonneg fun x => abs_nonneg _)
      (Real.rpow_le_one hb.le hb1 hΔ.le)) (abs_nonneg _)
  have hmean := hB.mean _ hg
  rw [hform] at hproxy
  have h2 := mul_le_mul_of_nonneg_left hL1 hB.C_m_nonneg
  linarith [(abs_le.mp hmean).2]

/-- The critical field of `[Huang, Thm 1.1]`, multiplied by `c_sd > 0` in the short-distance limit of `P₀`
(`[Hot, Thm 1.1]`). -/
private structure CritField (PΦ P₀ : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) (Δ c_Φ c_sd : ℝ) : Prop where
  prob : IsProbabilityMeasure PΦ
  c_pos : 0 < c_Φ
  sd_pos : 0 < c_sd
  mean : ∀ f, TestF f → ∫ ω, ω f ∂PΦ = 0
  two : ∀ f g, TestF f → TestF g → ∫ ω, ω f * ω g ∂PΦ = c_Φ * formR Δ f g
  four : ∀ f, TestF f → (∀ x, 0 ≤ f x) → (∃ x, 0 < f x) →
    (∫ ω, (ω f) ^ 4 ∂PΦ) - 3 * (∫ ω, (ω f) ^ 2 ∂PΦ) ^ 2 < 0
  short : ∀ f, TestF f → ∀ b : ℕ → ℝ, (∀ n, 0 < b n) → Tendsto b atTop (𝓝 0) →
    Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * (((b n) ^ Δ * ω (dilF (b n) f) : ℝ) : ℂ)) ∂P₀)
      atTop (𝓝 (∫ ω, Complex.exp (Complex.I * ((c_sd * ω f : ℝ) : ℂ)) ∂PΦ))

section Short

variable {PΦ P₀ P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)} {Δ c_Φ c_sd C_p C_m C_d : ℝ}

/-- Homogeneity of the critical field on nonnegative tests, from its two-point function. -/
private lemma CritField.smul (hΦ : CritField PΦ P₀ Δ c_Φ c_sd) {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f)
    (hf0 : ∀ x, 0 ≤ f x) (hfp : ∃ x, 0 < f x) {t : ℝ} (ht : t ≠ 0) :
    (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => t * f x)) =ᵐ[PΦ] fun ω => t * ω f := by
  have hm : ∀ g : (ℝ × ℝ × ℝ) → ℝ,
      Measurable fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω g := fun g => measurable_pi_apply g
  have h4 := hΦ.four f hf hf0 hfp
  have h40 : 0 ≤ ∫ ω, (ω f) ^ 4 ∂PΦ := integral_nonneg fun ω => by positivity
  have hne : ∫ ω, (ω f) ^ 2 ∂PΦ ≠ 0 := fun h0 => by
    rw [h0] at h4
    linarith
  have hsq : ∀ g, TestF g → ∫ ω, (ω g) ^ 2 ∂PΦ = c_Φ * formR Δ g g := fun g hg => by
    simp only [sq]
    exact hΦ.two g g hg hg
  have htf := hf.smul t
  have hne' : ∫ ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ, (ω fun x => t * f x) ^ 2 ∂PΦ ≠ 0 := by
    rw [hsq _ htf, formR_smul, mul_left_comm, ← hsq f hf]
    exact mul_ne_zero (pow_ne_zero 2 ht) hne
  have hI1 : Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => (ω f) ^ 2) PΦ :=
    not_imp_comm.mp integral_undef hne
  have hI2 : Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => (ω fun x => t * f x) ^ 2) PΦ :=
    not_imp_comm.mp integral_undef hne'
  have hI3 : Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => (ω fun x => t * f x) * ω f) PΦ :=
    ((memLp_two_iff_integrable_sq (hm _).aestronglyMeasurable).2 hI2).integrable_mul
      ((memLp_two_iff_integrable_sq (hm _).aestronglyMeasurable).2 hI1)
  have hcross : ∫ ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ, (ω fun x => t * f x) * ω f ∂PΦ =
      t * ∫ ω, (ω f) ^ 2 ∂PΦ := by
    rw [hΦ.two _ _ htf hf, hsq f hf]
    unfold formR
    rw [mul_left_comm, ← integral_const_mul t]
    exact congrArg _ (integral_congr_ae (Eventually.of_forall fun p => by ring))
  have hzero : ∫ ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ, ((ω fun x => t * f x) - t * ω f) ^ 2 ∂PΦ = 0 := by
    have hexp : ∀ ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ, ((ω fun x => t * f x) - t * ω f) ^ 2 =
        (ω fun x => t * f x) ^ 2 -
          (2 * t * ((ω fun x => t * f x) * ω f) - t ^ 2 * (ω f) ^ 2) := fun ω => by ring
    simp only [hexp]
    have hI4 : Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ =>
        2 * t * ((ω fun x => t * f x) * ω f)) PΦ := hI3.const_mul _
    have hI5 : Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => t ^ 2 * (ω f) ^ 2) PΦ := hI1.const_mul _
    have hI6 : Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ =>
        2 * t * ((ω fun x => t * f x) * ω f) - t ^ 2 * (ω f) ^ 2) PΦ := hI4.sub hI5
    rw [integral_sub hI2 hI6, integral_sub hI4 hI5, integral_const_mul, integral_const_mul, hcross,
      hsq _ htf, formR_smul, hsq f hf]
    ring
  have hint : Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ =>
      ((ω fun x => t * f x) - t * ω f) ^ 2) PΦ := by
    refine (memLp_two_iff_integrable_sq ((hm _).sub ((hm f).const_mul t)).aestronglyMeasurable).1 ?_
    exact ((memLp_two_iff_integrable_sq (hm _).aestronglyMeasurable).2 hI2).sub
      (((memLp_two_iff_integrable_sq (hm _).aestronglyMeasurable).2 hI1).const_mul t)
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).mp hzero
  filter_upwards [hae] with ω hω
  have h0 : ((ω fun x => t * f x) - t * ω f) ^ 2 = 0 := hω
  linarith [pow_eq_zero_iff (two_ne_zero) |>.mp h0]

/-- The dilation parameters `b_n = 1 / (n + 1)`. -/
private noncomputable def bSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma bSeq_pos (n : ℕ) : 0 < bSeq n := by unfold bSeq; positivity

private lemma bSeq_le_one (n : ℕ) : bSeq n ≤ 1 := by
  unfold bSeq
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private lemma bSeq_tendsto : Tendsto bSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Rescaled moments of the limit field at short distances converge to those of the critical
field. The two laws `P` and `P₀` are compared through their characteristic functionals. -/
private lemma short_moments (hΦ : CritField PΦ P₀ Δ c_Φ c_sd) (hP₀ : LimitField P₀)
    (hB : ShortBounds P Δ C_p C_m) (hΔ : 0 < Δ)
    (hcmp : ∀ f, TestF f → ‖(∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P) -
      ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀‖ ≤ C_d * ∫ x, |f x|)
    {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) (hf0 : ∀ x, 0 ≤ f x) (hfp : ∃ x, 0 < f x) (j : ℕ) :
    (∀ n, Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => (ω (sdF Δ (bSeq n) f)) ^ j) P) ∧
    Tendsto (fun n => ∫ ω, (ω (sdF Δ (bSeq n) f)) ^ j ∂P) atTop
      (𝓝 (c_sd ^ j * ∫ ω, (ω f) ^ j ∂PΦ)) := by
  have := hB.field.prob
  have := hP₀.prob
  have := hΦ.prob
  have hchar : ∀ t : ℝ, Tendsto
      (fun n => ∫ ω, Complex.exp (Complex.I * ((t * ω (sdF Δ (bSeq n) f) : ℝ) : ℂ)) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (Complex.I * ((t * (c_sd * ω f) : ℝ) : ℂ)) ∂PΦ)) := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    have htf := hf.smul t
    -- the critical limit under `P₀`
    have h0 := hΦ.short _ htf bSeq bSeq_pos bSeq_tendsto
    have hlim : ∫ ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ,
        Complex.exp (Complex.I * ((c_sd * ω (fun x => t * f x) : ℝ) : ℂ)) ∂PΦ =
        ∫ ω, Complex.exp (Complex.I * ((t * (c_sd * ω f) : ℝ) : ℂ)) ∂PΦ :=
      integral_congr_ae ((hΦ.smul hf hf0 hfp ht).mono fun ω hω => by
        dsimp only at hω ⊢
        rw [hω, mul_left_comm])
    rw [hlim] at h0
    -- both functionals, read on `t b ^ Δ f_b`
    have hread : ∀ (Q : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)), LimitField Q → ∀ n,
        ∫ ω, Complex.exp (Complex.I * ((t * ω (sdF Δ (bSeq n) f) : ℝ) : ℂ)) ∂Q =
          ∫ ω, Complex.exp (Complex.I * (ω (fun x => t * sdF Δ (bSeq n) f x) : ℂ)) ∂Q :=
      fun Q hQ n => integral_congr_ae ((hQ.smul (hf.sd Δ (bSeq_pos n)) t).mono fun ω hω => by
        dsimp only at hω ⊢
        rw [hω])
    have hread0 : ∀ n, ∫ ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ, Complex.exp (Complex.I *
        (((bSeq n) ^ Δ * ω (dilF (bSeq n) fun x => t * f x) : ℝ) : ℂ)) ∂P₀ =
          ∫ ω, Complex.exp (Complex.I * (ω (fun x => t * sdF Δ (bSeq n) f x) : ℂ)) ∂P₀ := by
      intro n
      have hfun : (fun x => (bSeq n) ^ Δ * dilF (bSeq n) (fun x => t * f x) x) =
          fun x => t * sdF Δ (bSeq n) f x := by
        funext x
        rw [dilF_smul, sdF]
        ring
      refine integral_congr_ae ((hP₀.smul (htf.dil (bSeq_pos n)) ((bSeq n) ^ Δ)).mono fun ω hω => ?_)
      dsimp only at hω ⊢
      rw [← hω, hfun]
    simp only [hread0] at h0
    simp only [hread P hB.field]
    have hdiff : Tendsto (fun n =>
        (∫ ω, Complex.exp (Complex.I * (ω (fun x => t * sdF Δ (bSeq n) f x) : ℂ)) ∂P) -
          ∫ ω, Complex.exp (Complex.I * (ω (fun x => t * sdF Δ (bSeq n) f x) : ℂ)) ∂P₀) atTop
        (𝓝 0) := by
      have hbound : ∀ n, ‖(∫ ω, Complex.exp (Complex.I *
            (ω (fun x => t * sdF Δ (bSeq n) f x) : ℂ)) ∂P) -
          ∫ ω, Complex.exp (Complex.I * (ω (fun x => t * sdF Δ (bSeq n) f x) : ℂ)) ∂P₀‖ ≤
          C_d * (|t| * ((bSeq n) ^ Δ * ∫ x, |f x|)) := by
        intro n
        refine (hcmp _ ((hf.sd Δ (bSeq_pos n)).smul t)).trans (le_of_eq ?_)
        have h1 : ∀ x, |t * sdF Δ (bSeq n) f x| = |t| * ((bSeq n) ^ Δ * |dilF (bSeq n) f x|) :=
          fun x => by
            rw [abs_mul, sdF, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (bSeq_pos n) Δ)]
        simp only [h1]
        rw [integral_const_mul, integral_const_mul, integral_abs_dilF f (bSeq_pos n)]
      refine squeeze_zero_norm hbound ?_
      have hpow : Tendsto (fun n => (bSeq n) ^ Δ) atTop (𝓝 0) := by
        have h1 := (Real.continuousAt_rpow_const 0 Δ (Or.inr hΔ.le)).tendsto.comp bSeq_tendsto
        rwa [Real.zero_rpow hΔ.ne'] at h1
      have h2 := ((hpow.mul_const (∫ x, |f x|)).const_mul |t|).const_mul C_d
      simpa only [zero_mul, mul_zero] using h2
    have hsum := hdiff.add h0
    simpa only [sub_add_cancel, zero_add] using hsum
  have hmeas : Measurable fun (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ) (_ : Fin 1) => c_sd * ω f :=
    measurable_pi_iff.mpr fun _ =>
      have hm : Measurable fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f := measurable_pi_apply f
      hm.const_mul c_sd
  have hstep := (charFun_expMom_to_moments_var_logLaplace_proof (d := 1) (fun _ => P) PΦ
    (fun n ω _ => ω (sdF Δ (bSeq n) f)) (fun ω _ => c_sd * ω f)
    (fun n => (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).aemeasurable)
    hmeas.aemeasurable
    (fun t => by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      exact hchar _)
    (fun _ a => by
      obtain ⟨M, hM⟩ := hB.expMom hΔ hf a
      exact ⟨M, fun n => hM (bSeq n) (bSeq_pos n) (bSeq_le_one n)⟩)).2.2.2.1 (fun _ => j)
  simp only [Finset.univ_unique, Finset.prod_singleton, mul_pow, integral_const_mul] at hstep
  exact ⟨hstep.1, hstep.2.2⟩

/-- Non-Gaussianity of the limit field in the thermal regime. -/
private lemma short_nongaussian (hΦ : CritField PΦ P₀ Δ c_Φ c_sd) (hP₀ : LimitField P₀)
    (hB : ShortBounds P Δ C_p C_m) (hΔ : 0 < Δ)
    (hcmp : ∀ f, TestF f → ‖(∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P) -
      ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀‖ ≤ C_d * ∫ x, |f x|)
    {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) (hf0 : ∀ x, 0 ≤ f x) (hfp : ∃ x, 0 < f x) :
    ∃ f_ng, TestF f_ng ∧
      (∫ ω, (ω f_ng) ^ 4 ∂P) - 4 * (∫ ω, (ω f_ng) ^ 3 ∂P) * (∫ ω, ω f_ng ∂P) -
        3 * (∫ ω, (ω f_ng) ^ 2 ∂P) ^ 2 +
        12 * (∫ ω, (ω f_ng) ^ 2 ∂P) * (∫ ω, ω f_ng ∂P) ^ 2 - 6 * (∫ ω, ω f_ng ∂P) ^ 4 ≠ 0 := by
  have hmom := fun j => (short_moments hΦ hP₀ hB hΔ hcmp hf hf0 hfp j).2
  have h1 := hmom 1
  simp only [pow_one, hΦ.mean f hf, mul_zero] at h1
  have hlim := ((((hmom 4).sub (((hmom 3).const_mul 4).mul h1)).sub (((hmom 2).pow 2).const_mul 3)).add
    (((hmom 2).const_mul 12).mul (h1.pow 2))).sub ((h1.pow 4).const_mul 6)
  have hneg : c_sd ^ 4 * (∫ ω, (ω f) ^ 4 ∂PΦ) - 4 * (c_sd ^ 3 * ∫ ω, (ω f) ^ 3 ∂PΦ) * 0 -
      3 * (c_sd ^ 2 * ∫ ω, (ω f) ^ 2 ∂PΦ) ^ 2 + 12 * (c_sd ^ 2 * ∫ ω, (ω f) ^ 2 ∂PΦ) * 0 ^ 2 -
      6 * 0 ^ 4 < 0 := by
    have h4 := mul_neg_of_pos_of_neg (pow_pos hΦ.sd_pos 4) (hΦ.four f hf hf0 hfp)
    nlinarith [h4]
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hneg).exists
  exact ⟨_, hf.sd Δ (bSeq_pos n), hn.ne⟩

/-- A positive-time test with strictly positive reflected covariance, in the thermal regime. -/
private lemma short_reflected_pos (hΦ : CritField PΦ P₀ Δ c_Φ c_sd) (hP₀ : LimitField P₀)
    (hB : ShortBounds P Δ C_p C_m) (hΔ : 0 < Δ) (hΔ' : Δ < 3 / 4)
    (hcmp : ∀ f, TestF f → ‖(∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P) -
      ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀‖ ≤ C_d * ∫ x, |f x|)
    {w : (ℝ × ℝ × ℝ) → ℝ} (hw : PosTestF w) (hw0 : ∀ x, 0 ≤ w x) (hwp : ∃ x, 0 < w x) :
    ∃ w₀, PosTestF w₀ ∧ 0 < covF P (fun x => w₀ (x.1, x.2.1, -x.2.2)) w₀ := by
  have := hB.field.prob
  let w' : (ℝ × ℝ × ℝ) → ℝ := fun x => w (x.1, x.2.1, -x.2.2)
  let s : (ℝ × ℝ × ℝ) → ℝ := fun x => w' x + w x
  have hw' : TestF w' := hw.1.refl
  have hs : TestF s := hw'.add hw.1
  have hw'0 : ∀ x, 0 ≤ w' x := fun x => hw0 _
  obtain ⟨x0, hx0⟩ := hwp
  have hw'p : ∃ x, 0 < w' x := ⟨(x0.1, x0.2.1, -x0.2.2), by simpa [w'] using hx0⟩
  have hs0 : ∀ x, 0 ≤ s x := fun x => add_nonneg (hw'0 x) (hw0 x)
  have hsp : ∃ x, 0 < s x := ⟨x0, add_pos_of_nonneg_of_pos (hw'0 x0) hx0⟩
  -- limits of the rescaled variances
  have hvar : ∀ f, TestF f → (∀ x, 0 ≤ f x) → (∃ x, 0 < f x) →
      Tendsto (fun n => (∫ ω, (ω (sdF Δ (bSeq n) f)) ^ 2 ∂P) -
        (∫ ω, ω (sdF Δ (bSeq n) f) ∂P) ^ 2) atTop (𝓝 (c_sd ^ 2 * (c_Φ * formR Δ f f))) := by
    intro f hf hf0 hfp
    have h2 := (short_moments hΦ hP₀ hB hΔ hcmp hf hf0 hfp 2).2
    have h1 := (short_moments hΦ hP₀ hB hΔ hcmp hf hf0 hfp 1).2
    simp only [pow_one, hΦ.mean f hf, mul_zero] at h1
    have h22 : ∫ ω, (ω f) ^ 2 ∂PΦ = c_Φ * formR Δ f f := by
      simp only [sq]
      exact hΦ.two f f hf hf
    rw [h22] at h2
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using
      h2.sub (h1.pow 2)
  have hform : formR Δ s s = formR Δ w' w' + 2 * formR Δ w' w + formR Δ w w := by
    have h1 := hw'.integrable_form hΔ hΔ' hw'
    have h2 := hw'.integrable_form hΔ hΔ' hw.1
    have h3 := hw.1.integrable_form hΔ hΔ' hw'
    have h4 := hw.1.integrable_form hΔ hΔ' hw.1
    have hsplit : formR Δ s s = formR Δ w' w' + formR Δ w' w + (formR Δ w w' + formR Δ w w) := by
      have h12 : Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        w' p.1 * w' p.2 * kerR Δ p.1 p.2 + w' p.1 * w p.2 * kerR Δ p.1 p.2) volume := h1.add h2
      have h34 : Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        w p.1 * w' p.2 * kerR Δ p.1 p.2 + w p.1 * w p.2 * kerR Δ p.1 p.2) volume := h3.add h4
      unfold formR
      rw [← integral_add h1 h2, ← integral_add h3 h4, ← integral_add h12 h34]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [s]
      ring
    rw [hsplit, formR_symm Δ w w']
    ring
  have hlim := ((hvar s hs hs0 hsp).sub (hvar w' hw' hw'0 hw'p)).sub (hvar w hw.1 hw0 ⟨x0, hx0⟩)
  have hposlim : 0 < c_sd ^ 2 * (c_Φ * formR Δ s s) - c_sd ^ 2 * (c_Φ * formR Δ w' w') -
      c_sd ^ 2 * (c_Φ * formR Δ w w) := by
    rw [hform]
    have h1 := mul_pos (pow_pos hΦ.sd_pos 2)
      (mul_pos hΦ.c_pos (formR_refl_pos hΔ hΔ' hw hw0 ⟨x0, hx0⟩))
    have h2 : c_sd ^ 2 * (c_Φ * (formR Δ w' w' + 2 * formR Δ w' w + formR Δ w w)) -
        c_sd ^ 2 * (c_Φ * formR Δ w' w') - c_sd ^ 2 * (c_Φ * formR Δ w w) =
        2 * (c_sd ^ 2 * (c_Φ * formR Δ w' w)) := by ring
    rw [h2]
    exact mul_pos two_pos h1
  obtain ⟨n, hn⟩ := (hlim.eventually_const_lt hposlim).exists
  have hbn := bSeq_pos n
  have hWpos : PosTestF (sdF Δ (bSeq n) w) := by
    refine ⟨hw.1.sd Δ hbn, ?_⟩
    refine (closure_mono fun x hx => ?_).trans (hw.dil hbn).2
    exact fun h0 => hx (by change (bSeq n) ^ Δ * dilF (bSeq n) w x = 0; rw [h0, mul_zero])
  refine ⟨sdF Δ (bSeq n) w, hWpos, ?_⟩
  have hreflect : (fun x : ℝ × ℝ × ℝ => sdF Δ (bSeq n) w (x.1, x.2.1, -x.2.2)) =
      sdF Δ (bSeq n) w' := by
    funext x
    simp only [sdF, dilF, w', neg_div]
  rw [hreflect]
  set U : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ := fun ω => ω (sdF Δ (bSeq n) w') with hU
  set V : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ := fun ω => ω (sdF Δ (bSeq n) w) with hV
  have hadd : (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (sdF Δ (bSeq n) s)) =ᵐ[P] fun ω => U ω + V ω := by
    have h := hB.field.add (hw'.sd Δ hbn) (hw.1.sd Δ hbn)
    have hfun : (fun x => sdF Δ (bSeq n) w' x + sdF Δ (bSeq n) w x) = sdF Δ (bSeq n) s := by
      funext x
      simp only [sdF, dilF, s]
      ring
    rw [hfun] at h
    exact h
  have hUV := fun (f : (ℝ × ℝ × ℝ) → ℝ) (hf : TestF f) (hf0 : ∀ x, 0 ≤ f x) (hfp : ∃ x, 0 < f x)
    (j : ℕ) => (short_moments hΦ hP₀ hB hΔ hcmp hf hf0 hfp j).1 n
  have hU1 : Integrable U P := by simpa only [pow_one] using hUV w' hw' hw'0 hw'p 1
  have hV1 : Integrable V P := by simpa only [pow_one] using hUV w hw.1 hw0 ⟨x0, hx0⟩ 1
  have hU2 : Integrable (fun ω => U ω ^ 2) P := hUV w' hw' hw'0 hw'p 2
  have hV2 : Integrable (fun ω => V ω ^ 2) P := hUV w hw.1 hw0 ⟨x0, hx0⟩ 2
  have hUVi : Integrable (fun ω => U ω * V ω) P :=
    ((memLp_two_iff_integrable_sq (measurable_pi_apply _).aestronglyMeasurable).2 hU2).integrable_mul
      ((memLp_two_iff_integrable_sq (measurable_pi_apply _).aestronglyMeasurable).2 hV2)
  have hs2 : ∫ ω, (ω (sdF Δ (bSeq n) s)) ^ 2 ∂P =
      (∫ ω, U ω ^ 2 ∂P) + (2 * ∫ ω, U ω * V ω ∂P) + ∫ ω, V ω ^ 2 ∂P := by
    rw [integral_congr_ae (hadd.mono fun ω hω => congrArg (· ^ 2) hω)]
    have hexp : ∀ ω, (U ω + V ω) ^ 2 = U ω ^ 2 + 2 * (U ω * V ω) + V ω ^ 2 := fun ω => by ring
    have hI : Integrable (fun ω => 2 * (U ω * V ω)) P := hUVi.const_mul 2
    have hI' : Integrable (fun ω => U ω ^ 2 + 2 * (U ω * V ω)) P := hU2.add hI
    simp only [hexp]
    rw [integral_add hI' hV2, integral_add hU2 hI, integral_const_mul]
  have hs1 : ∫ ω, ω (sdF Δ (bSeq n) s) ∂P = (∫ ω, U ω ∂P) + ∫ ω, V ω ∂P := by
    rw [integral_congr_ae hadd, integral_add hU1 hV1]
  rw [hs2, hs1] at hn
  change 0 < (∫ ω, U ω * V ω ∂P) - (∫ ω, U ω ∂P) * ∫ ω, V ω ∂P
  nlinarith [hn]

end Short

/-! ### Uniform bounds from displays `(2.2)` -/

/-- Euclidean distance on `ℤ³`. -/
private noncomputable def distZ (u v : ℤ × ℤ × ℤ) : ℝ :=
  Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
    ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)

private lemma distZ_sub_zero (i j : ℤ × ℤ × ℤ) : distZ (i - j) 0 = distZ i j := by simp [distZ]

private lemma distZ_neg_zero (v : ℤ × ℤ × ℤ) : distZ (-v) 0 = distZ v 0 := by simp [distZ]

private lemma norm_le_distZ (v : ℤ × ℤ × ℤ) : ‖v‖ ≤ distZ v 0 := by
  have h := norm_le_sqrt_sqN ((v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ))
  have h1 : distZ v 0 = Real.sqrt (sqN ((v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ))) := by
    simp [distZ, sqN]
  rw [h1]
  exact h

private lemma abs_time_le_distZ (i j : ℤ × ℤ × ℤ) : |((j.2.2 - i.2.2 : ℤ) : ℝ)| ≤ distZ i j := by
  rw [← distZ_sub_zero]
  refine le_trans ?_ (norm_le_distZ (i - j))
  have h1 : |((j.2.2 - i.2.2 : ℤ) : ℝ)| = ‖(i - j).2.2‖ := by
    rw [← Int.cast_abs, abs_sub_comm, Int.norm_eq_abs, Int.cast_abs]
    rfl
  rw [h1]
  exact (norm_snd_le _).trans (norm_snd_le _)

/-- Displays `(2.2)` together with critical domination and the scale comparisons give the uniform
variance bound. -/
private lemma var_bound_of_display22 {C_G C_A C_22 c_22 p_plus c_0 : ℝ} (hCG : 0 < C_G) (hCA : 0 < C_A)
    (hC22 : 0 < C_22) (hc22 : 0 < c_22) (hp0 : 0 < p_plus) (hp : p_plus < 3 / 2) (hc0 : 0 < c_0)
    {A : ℕ → ℝ} (hApos : ∀ l : ℕ, 1 ≤ l → 0 < A l) {G : ℤ × ℤ × ℤ → ℝ}
    (hG : ∀ v, 0 ≤ G v ∧ G (-v) = G v)
    (hGA : ∀ v : ℤ × ℤ × ℤ, G v ≤ C_G * A (max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))))
    (hratio : ∀ l L : ℕ, 1 ≤ l → l ≤ L → A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ (R : ℕ) (S β h : ℝ) (hβ : 0 ≤ β)
      (μ : Measure ((ℤ × ℤ × ℤ) → Bool)), IsProbabilityMeasure μ → 1 ≤ R → 0 < S →
      Exhausts μ β hβ h → CovDominated β hβ G → c_0 * (R : ℝ) ^ 6 * A R ≤ S ^ 2 →
      (∀ i j : ℤ × ℤ × ℤ, (R : ℝ) ≤ distZ i j →
        covS μ i j ≤ C_22 * A R * Real.exp (-c_22 * (distZ i j / (R : ℝ)))) →
      ∀ (L : ℕ) (f : (ℝ × ℝ × ℝ) → ℝ), SuppIn L f →
        ∫ σ, (smr R S f σ - ∫ τ, smr R S f τ ∂μ) ^ 2 ∂μ ≤ C_K * mL2 L R f := by
  obtain ⟨C_row, hCrow, hrow⟩ :=
    sec2_g1_connectorA_bulk_law_display22_and_bulk_schur_proof.2.2.1 C_G C_A C_22 c_22 p_plus
      hCG hCA hC22 hc22 hp0 hp
  refine ⟨C_row / c_0, by positivity, fun R S β h hβ μ hμ hR hS hexh hdom hscale hfar L f hf => ?_⟩
  have hAR := hApos R hR
  let K : ℤ × ℤ × ℤ → ℝ := fun v => if distZ v 0 < (R : ℝ) then G v
    else C_22 * A R * Real.exp (-c_22 * (distZ v 0 / (R : ℝ)))
  have hK : ∀ v, 0 ≤ K v ∧ K (-v) = K v := by
    intro v
    constructor
    · simp only [K]
      split_ifs
      · exact (hG v).1
      · positivity
    · simp only [K, distZ_neg_zero, (hG v).2]
  have hcov : ∀ i j, 0 ≤ covS μ i j ∧ covS μ i j ≤ K (i - j) := by
    intro i j
    have hb := hexh.covS_bounds (fun n i j => hdom n _ i j) i j
    refine ⟨hb.1, ?_⟩
    simp only [K, distZ_sub_zero]
    split_ifs with hlt
    · exact hb.2
    · exact hfar i j (not_lt.mp hlt)
  exact (smr_var_second_le μ hR hS hCrow.le hc0 hAR.le hscale hK hcov
    (hrow R A G hR hApos (fun v => ⟨(hG v).1, hGA v⟩) (fun l h1 h2 => hratio l R h1 h2)) hf).1

/-! ### The cutoff error, for either sign of the field -/

section Cutoff

variable {μ μ0 : Measure ((ℤ × ℤ × ℤ) → Bool)} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ0]

private lemma smr_neg {L R : ℕ} (hR : 1 ≤ R) (S : ℝ) {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f)
    (σ : (ℤ × ℤ × ℤ) → Bool) : smr R S (fun x => -f x) σ = -smr R S f σ := by
  have h := smr_smul hR S hf (-1) σ
  simpa only [neg_mul, one_mul] using h

/-- Zero-field means tilted by `exp (u X(η))` are limits of the cubes with field `(u / S) η`. -/
private lemma cutoff_limit {β : ℝ} {hβ : 0 ≤ β} (hμ0 : Exhausts μ0 β hβ 0) {R : ℕ} (hR : 1 ≤ R) {S : ℝ}
    {η : (ℝ × ℝ × ℝ) → ℝ} {Lη : ℕ} (hη : SuppIn Lη η) (u : ℝ) {L : ℕ} {f : (ℝ × ℝ × ℝ) → ℝ}
    (hf : SuppIn L f) :
    Tendsto (fun n => ∑ σ : SpinConfig ↥(boxQ n),
        ((cubeModel n β hβ fun i => u / S * η (meshPt R i.1)).prob σ : ℂ) *
          Complex.exp (Complex.I *
            ((S⁻¹ * ∑ i : ↥(boxQ n), f (meshPt R i.1) * spinVal (σ i) : ℝ) : ℂ))) atTop
      (𝓝 ((∫ σ, Complex.exp (Complex.I * (smr R S f σ : ℂ)) *
          ((Real.exp (u * smr R S η σ) : ℝ) : ℂ) ∂μ0) /
        ((∫ σ, Real.exp (u * smr R S η σ) ∂μ0 : ℝ) : ℂ))) := by
  have hfm := hf.mono (le_max_left L Lη)
  have hηm := hη.mono (le_max_right L Lη)
  have hlocf := localOn_smr hR S hfm
  have hlocη := localOn_smr hR S hηm
  have h1 : LocalOn (boxQ (max L Lη * R)) (fun σ => Real.exp (u * smr R S η σ)) :=
    hlocη.comp fun x => Real.exp (u * x)
  have h2 : LocalOn (boxQ (max L Lη * R)) (fun σ => Real.exp (u * smr R S η σ) •
      Complex.exp (Complex.I * (smr R S f σ : ℂ))) := fun σ σ' h => by
    dsimp only
    rw [hlocf σ σ' h, hlocη σ σ' h]
  have hpos : 0 < ∫ σ, Real.exp (u * smr R S η σ) ∂μ0 := integral_exp_pos (integral_localOn μ0 h1).1
  have hlim := ((hμ0.tendsto h1).inv₀ hpos.ne').smul (hμ0.tendsto h2)
  have hval : (∫ σ, Real.exp (u * smr R S η σ) ∂μ0)⁻¹ •
      ∫ σ, Real.exp (u * smr R S η σ) • Complex.exp (Complex.I * (smr R S f σ : ℂ)) ∂μ0 =
      (∫ σ, Complex.exp (Complex.I * (smr R S f σ : ℂ)) *
          ((Real.exp (u * smr R S η σ) : ℝ) : ℂ) ∂μ0) /
        ((∫ σ, Real.exp (u * smr R S η σ) ∂μ0 : ℝ) : ℂ) := by
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    refine congrArg _ (integral_congr_ae (Eventually.of_forall fun σ => ?_))
    dsimp only
    rw [Complex.real_smul, mul_comm]
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max L Lη * R)] with n hn
  let c : ↥(boxQ n) → ℝ := fun i => u / S * η (meshPt R i.1)
  have htilt := sum_prob_tilt (cubeModel n β hβ fun _ => 0) c (fun σ => Complex.exp (Complex.I *
    ((S⁻¹ * ∑ i : ↥(boxQ n), f (meshPt R i.1) * spinVal (σ i) : ℝ) : ℂ)))
  have hc : ∀ σ : SpinConfig ↥(boxQ n), ∑ i, c i * spinVal (σ i) = u * smr R S η (extCfg σ) := by
    intro σ
    rw [smr_extCfg hR hn S hηm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c]
    ring
  simp only [hc, ← smr_extCfg hR hn S hfm] at htilt ⊢
  simp only [← Complex.real_smul]
  exact htilt.symm

/-- The limit of the homogeneous cubes, in the form used by the cutoff comparison. -/
private lemma hom_limit {β h : ℝ} {hβ : 0 ≤ β} (hμ : Exhausts μ β hβ h) {R : ℕ} (hR : 1 ≤ R) (S : ℝ)
    {L : ℕ} {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) :
    Tendsto (fun n => ∑ σ : SpinConfig ↥(boxQ n), ((cubeModel n β hβ fun _ => h).prob σ : ℂ) *
        Complex.exp (Complex.I *
          ((S⁻¹ * ∑ i : ↥(boxQ n), f (meshPt R i.1) * spinVal (σ i) : ℝ) : ℂ))) atTop
      (𝓝 (∫ σ, Complex.exp (Complex.I * (smr R S f σ : ℂ)) ∂μ)) := by
  refine (hμ.tendsto ((localOn_smr hR S hf).comp
    fun x => Complex.exp (Complex.I * (x : ℂ)))).congr' ?_
  filter_upwards [eventually_ge_atTop (L * R)] with n hn
  simp only [← smr_extCfg hR hn S hf, ← Complex.real_smul]
  rfl

/-- Spin flip in a cube: reversing the field reverses the test. -/
private lemma cube_flip (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) (c : ↥(boxQ n) → ℝ) (R : ℕ) (S : ℝ)
    (f : (ℝ × ℝ × ℝ) → ℝ) :
    ∑ σ : SpinConfig ↥(boxQ n), ((cubeModel n β hβ fun i => -c i).prob σ : ℂ) *
        Complex.exp (Complex.I *
          ((S⁻¹ * ∑ i : ↥(boxQ n), f (meshPt R i.1) * spinVal (σ i) : ℝ) : ℂ)) =
      ∑ σ : SpinConfig ↥(boxQ n), ((cubeModel n β hβ c).prob σ : ℂ) *
        Complex.exp (Complex.I *
          ((S⁻¹ * ∑ i : ↥(boxQ n), -f (meshPt R i.1) * spinVal (σ i) : ℝ) : ℂ)) := by
  simp only [← Complex.real_smul]
  refine (sum_prob_flip (cubeModel n β hβ fun _ => 0) c _).trans ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [spinVal_not, mul_neg, neg_mul]
  rfl

/-- The cutoff error constant. -/
private noncomputable def cutConst (u C_cov C_chi c_lat F : ℝ) (L : ℕ) : ℝ :=
  2 + |u| * C_cov * C_chi * F * (2 * (L : ℝ) + 1) ^ 3 * (2 * (1 + 6 / c_lat)) ^ 3

/-- The characteristic functional with field `u / S` differs from the one tilted by the cutoff
field by an error that decays in the cutoff radius, uniformly in the mesh. -/
private lemma cutoff_compare {β S u : ℝ} {hβ : 0 ≤ β} (hμ : Exhausts μ β hβ (u / S))
    (hμ0 : Exhausts μ0 β hβ 0) (hS : 0 < S) {K : ℤ × ℤ × ℤ → ℝ} (hdom : CovDominated β hβ K)
    (hK : ∀ v, K (-v) = K v) {R : ℕ} (hR : 1 ≤ R) {C_cov C_chi c_lat A_R : ℝ} (hCcov : 0 ≤ C_cov)
    (hclat : 0 < c_lat) (hA : 0 ≤ A_R)
    (hdecay : ∀ v : ℤ × ℤ × ℤ, (R : ℝ) ≤ ‖v‖ →
      K v ≤ C_cov * A_R * Real.exp (-c_lat * ‖v‖ / (R : ℝ)))
    (hchi : A_R * (R : ℝ) ^ 3 ≤ C_chi * S ^ 2 / (R : ℝ) ^ 3)
    {L : ℕ} {f : (ℝ × ℝ × ℝ) → ℝ} (hf : SuppIn L f) {F : ℝ} (hF : ∀ x, |f x| ≤ F) (M : ℕ) :
    ‖(∫ σ, Complex.exp (Complex.I * (smr R S f σ : ℂ)) ∂μ) -
      (∫ σ, Complex.exp (Complex.I * (smr R S f σ : ℂ)) *
          ((Real.exp (u * smr R S (cutM M) σ) : ℝ) : ℂ) ∂μ0) /
        ((∫ σ, Real.exp (u * smr R S (cutM M) σ) ∂μ0 : ℝ) : ℂ)‖ ≤
      cutConst u C_cov C_chi c_lat F L * Real.exp (-(c_lat / 2) * ((M : ℝ) - L - 1)) := by
  obtain ⟨Lη, -, hη⟩ := (cutM_testF M).suppIn
  have hhom := hom_limit hμ hR S hf
  have hcut := cutoff_limit hμ0 hR (S := S) hη u hf
  -- the comparison of Step 3 for a nonnegative field
  have key : ∀ (u' : ℝ), 0 ≤ u' → ∀ f' : (ℝ × ℝ × ℝ) → ℝ, SuppIn L f' → (∀ x, |f' x| ≤ F) →
      ∀ φ_hom φ_cut : ℂ,
      Tendsto (fun n => ∑ σ : SpinConfig ↥(boxQ n),
        ((cubeModel n β hβ fun _ => u' / S).prob σ : ℂ) * Complex.exp (Complex.I *
          ((S⁻¹ * ∑ i : ↥(boxQ n), f' (meshPt R i.1) * spinVal (σ i) : ℝ) : ℂ))) atTop (𝓝 φ_hom) →
      Tendsto (fun n => ∑ σ : SpinConfig ↥(boxQ n),
        ((cubeModel n β hβ fun i => u' / S * cutM M (meshPt R i.1)).prob σ : ℂ) *
          Complex.exp (Complex.I *
          ((S⁻¹ * ∑ i : ↥(boxQ n), f' (meshPt R i.1) * spinVal (σ i) : ℝ) : ℂ))) atTop (𝓝 φ_cut) →
      ‖φ_hom - φ_cut‖ ≤
        cutConst u' C_cov C_chi c_lat F L * Real.exp (-(c_lat / 2) * ((M : ℝ) - L - 1)) := by
    intro u' hu' f' hf' hF' φ_hom φ_cut h1 h2
    exact ((((sec2_group1_actual_lattice_smears_bounds_and_cutoff_proof.2.2.2 L u' C_cov C_chi
      c_lat F f' hu' hCcov hclat hf' hF').1 M R S β hβ (cutM M) K hR hS (fun x hx => cutM_eq_one hx)
      (fun x => radCut_mem _ _ x) hK).2.2 A_R hA hdecay hchi).2
      (Eventually.of_forall fun n t _ i j => (hdom n _ i j).2)) φ_hom φ_cut h1 h2
  rcases le_total 0 u with hu | hu
  · exact key u hu f hf hF _ _ hhom hcut
  · have habs : cutConst (-u) C_cov C_chi c_lat F L = cutConst u C_cov C_chi c_lat F L := by
      unfold cutConst
      rw [abs_neg]
    rw [← habs]
    refine key (-u) (neg_nonneg.mpr hu) (fun x => -f x) (fun x hx => by
      dsimp only
      rw [hf x hx, neg_zero]) (fun x => by rw [abs_neg]; exact hF x) _ _
      (hhom.congr fun n => ?_) (hcut.congr fun n => ?_)
    · have h := cube_flip n β hβ (fun _ => -u / S) R S f
      simp only [neg_div, neg_neg] at h ⊢
      exact h
    · have h := cube_flip n β hβ (fun i => -u / S * cutM M (meshPt R i.1)) R S f
      simp only [neg_div, neg_mul, neg_neg] at h ⊢
      exact h

private lemma cutoff_error_tendsto (C c_lat : ℝ) (hc : 0 < c_lat) (L : ℕ) :
    Tendsto (fun M : ℕ => C * Real.exp (-(c_lat / 2) * ((M : ℝ) - L - 1))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun M : ℕ => (M : ℝ) - L - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  have h2 := h1.const_mul_atTop_of_neg (r := -(c_lat / 2)) (by linarith)
  have h3 : Tendsto (fun M : ℕ => C * Real.exp (-(c_lat / 2) * ((M : ℝ) - L - 1))) atTop
      (𝓝 (C * 0)) := (Real.tendsto_exp_atBot.comp h2).const_mul C
  rwa [mul_zero] at h3

end Cutoff

/-! ### Zero-field convergence in units of `R`, and the thermal limit functional -/

/-- `R_k / ξ_k → 1` and `S_{R_k} / S_{ξ_k} → 1` for `R_k = ⌊ξ_k + 1/2⌋ → ∞`. -/
private lemma xi_ratios {R : ℕ → ℕ} {ξ χ S : ℕ → ℝ} (hRt : Tendsto R atTop atTop) (hξ : ∀ k, 0 < ξ k)
    (hχ : ∀ k, 0 < χ k) (hR : ∀ k, R k = Nat.floor (ξ k + 1 / 2)) (hS : ∀ k, 0 < S k)
    (hS2 : ∀ k, S k ^ 2 = (R k : ℝ) ^ 3 * χ k) :
    Tendsto (fun k => (R k : ℝ) / ξ k) atTop (𝓝 1) ∧
    Tendsto (fun k => S k / Real.sqrt (χ k * ξ k ^ 3)) atTop (𝓝 1) := by
  have hclose : ∀ k, |(R k : ℝ) - ξ k| ≤ 1 := by
    intro k
    have h1 := Nat.floor_le (show 0 ≤ ξ k + 1 / 2 by linarith [hξ k])
    have h2 := Nat.lt_floor_add_one (ξ k + 1 / 2)
    rw [← hR k] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hRr : Tendsto (fun k => (R k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hRt
  have hξt : Tendsto ξ atTop atTop :=
    tendsto_atTop_mono (fun k => by linarith [(abs_le.mp (hclose k)).2])
      (tendsto_atTop_add_const_right _ (-1) hRr)
  have hratio : Tendsto (fun k => (R k : ℝ) / ξ k) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k => ((R k : ℝ) - ξ k) / ξ k) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) hξt.inv_tendsto_atTop
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hξ k), Pi.inv_apply, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (hξ k).le) (hclose k)
    have h2 := h1.add_const 1
    simp only [zero_add] at h2
    refine h2.congr fun k => ?_
    rw [sub_div, div_self (hξ k).ne', sub_add_cancel]
  refine ⟨hratio, ?_⟩
  have h3 := (hratio.pow 3).sqrt
  simp only [one_pow, Real.sqrt_one] at h3
  refine h3.congr fun k => ?_
  have hx := hξ k
  have hc := hχ k
  rw [← Real.sqrt_sq (hS k).le, hS2 k, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

namespace ScaledLaws

variable {R : ℕ → ℕ} {S β h : ℕ → ℝ} {hβ : ∀ k, 0 ≤ β k}
  {μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)} {G : ℤ × ℤ × ℤ → ℝ} {sR : ℕ → ℝ}
  {C_K C_m c_S C_crit Δ : ℝ} (H : ScaledLaws R S β h hβ μ G sR C_K C_m c_S C_crit Δ)

include H

/-- Convergence of the smears in units of `ξ_k` passes to units of `R_k` (`Connector B2`). -/
private lemma convTo_of_xi {P₀ : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)} {ξ χ : ℕ → ℝ} (hξ : ∀ k, 0 < ξ k)
    (hχ : ∀ k, 0 < χ k) (hR : ∀ k, R k = Nat.floor (ξ k + 1 / 2))
    (hS2 : ∀ k, S k ^ 2 = (R k : ℝ) ^ 3 * χ k)
    (hconv : ∀ f, TestF f → Tendsto (fun k => ∫ σ, Complex.exp (Complex.I *
        (((Real.sqrt (χ k * ξ k ^ 3))⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ,
          f ((i.1 : ℝ) / ξ k, (i.2.1 : ℝ) / ξ k, (i.2.2 : ℝ) / ξ k) * spinVal (σ i) : ℝ) : ℂ)) ∂(μ k))
      atTop (𝓝 (∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀))) :
    ConvTo R S μ P₀ := by
  intro f hf
  have := H.prob
  obtain ⟨L, hL1, hL⟩ := hf.suppIn
  obtain ⟨hr1, hr2⟩ := xi_ratios H.R_lim hξ hχ hR H.S_pos hS2
  have hB2 := (sec2_g1_connectorB_thermal_joint_limit_and_xi_rounding_proof.2 μ R ξ S
    (fun k => Real.sqrt (χ k * ξ k ^ 3)) (C_K + C_m ^ 2) (fun k => smr (R k) (S k))
    H.R_pos hξ H.S_pos (fun k => Real.sqrt_pos.mpr (mul_pos (hχ k) (pow_pos (hξ k) 3)))
    (add_nonneg H.C_K_nonneg (sq_nonneg _)) H.R_lim hr1 hr2 (fun k g => measurable_smr _ _ g)
    (fun k B g g' hg hg' => Eventually.of_forall fun σ =>
      smr_sub (H.R_pos k) (S k) (suppIn_iff_max.mpr hg) (suppIn_iff_max.mpr hg') σ)
    (fun k B g _ hg => integrable_smr_comp (μ k) (H.R_pos k) (S k) (suppIn_iff_max.mpr hg)
      fun x => x ^ 2)
    (fun k B g _ hg => by
      have hsec := H.second_le (k := k) (suppIn_iff_max.mpr hg)
      unfold mL2 mL1 at hsec
      rw [boxQ_eq, one_div] at hsec
      exact hsec) L f hL1 hf.continuous (suppIn_iff_max.mp hL)).2
  have hread : ∀ k σ, smr (R k) (S k) (fun x => S k / Real.sqrt (χ k * ξ k ^ 3) *
      f ((R k : ℝ) / ξ k * x.1, (R k : ℝ) / ξ k * x.2.1, (R k : ℝ) / ξ k * x.2.2)) σ =
      (Real.sqrt (χ k * ξ k ^ 3))⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ,
        f ((i.1 : ℝ) / ξ k, (i.2.1 : ℝ) / ξ k, (i.2.2 : ℝ) / ξ k) * spinVal (σ i) := by
    intro k σ
    have hRk : (R k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := H.R_pos k; omega)
    have hSk := (H.S_pos k).ne'
    unfold smr
    simp only [mul_assoc]
    rw [← mul_finsum, ← mul_assoc]
    congr 1
    · rw [div_eq_mul_inv, inv_mul_cancel_left₀ hSk]
    · refine finsum_congr fun i => ?_
      have hcoord : ∀ t : ℝ, (R k : ℝ) / ξ k * (t / (R k : ℝ)) = t / ξ k := fun t => by
        field_simp
      simp only [meshPt, hcoord]
  simp only [hread] at hB2
  have hsum := (hconv f hf).sub hB2
  simp only [sub_sub_cancel, sub_zero] at hsum
  exact hsum

/-- The bound that puts the limit functional in the range of the continuity theorem. -/
private lemma charFn_limit_near_one {f : (ℝ × ℝ × ℝ) → ℝ} (hf : TestF f) {z : ℂ}
    (hz : Tendsto (fun k => ∫ σ, Complex.exp (Complex.I * (smr (R k) (S k) f σ : ℂ)) ∂(μ k))
      atTop (𝓝 z)) :
    ‖z - 1‖ ≤ √(C_K + C_m ^ 2) * (√(∫ x, (f x) ^ 2) + ∫ x, |f x|) := by
  obtain ⟨L, -, hL⟩ := hf.suppIn
  obtain ⟨-, h2, h1⟩ := mesh_tendsto hf.continuous hL H.R_lim
  refine le_of_tendsto_of_tendsto (hz.sub_const 1).norm ((h2.sqrt.add h1).const_mul _)
    (Eventually.of_forall fun k => ?_)
  have := H.prob k
  have h0 : SuppIn L fun _ : ℝ × ℝ × ℝ => (0 : ℝ) := fun _ _ => rfl
  have hle := H.charFn_sub_le (k := k) hL h0
  have hzero : ∀ σ, smr (R k) (S k) (fun _ => 0) σ = 0 := fun σ => by
    rw [smr_eq_box (H.R_pos k) (S k) h0]
    simp only [zero_mul, Finset.sum_const_zero, mul_zero]
  simp only [hzero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, integral_const, probReal_univ,
    one_smul, sub_zero] at hle
  exact hle

end ScaledLaws

/-- Proper rotations. -/
private abbrev Rot3 : Type := {O : Matrix (Fin 3) (Fin 3) ℝ // O.transpose * O = 1 ∧ O.det = 1}

/-- Rotations act linearly on tests. -/
private def rotAct (r : Rot3) : testSub →ₗ[ℝ] testSub where
  toFun := fun f => ⟨fun x => f.1 (matR r.1 x), TestF.mat f.2 r.2.1⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- The characteristic functionals under the field laws converge, and the limit is invariant under
rotations (`Connector B1` and `Step 5`). -/
private theorem thermal_limit {R : ℕ → ℕ} {S β h : ℕ → ℝ} {hβ : ∀ k, 0 ≤ β k}
    {μ μ0 : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)} {G : ℤ × ℤ × ℤ → ℝ} {sR : ℕ → ℝ}
    {C_K C_m C_K0 C_m0 c_S C_crit Δ : ℝ}
    (H : ScaledLaws R S β h hβ μ G sR C_K C_m c_S C_crit Δ)
    (H0 : ScaledLaws R S β (fun _ => 0) hβ μ0 G sR C_K0 C_m0 c_S C_crit Δ)
    {P₀ : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)} (hP₀ : LimitField P₀) (hc0 : ConvTo R S μ0 P₀) (u : ℝ)
    (hcut : ∀ f, TestF f → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ k M : ℕ,
      ‖(∫ σ, Complex.exp (Complex.I * (smr (R k) (S k) f σ : ℂ)) ∂(μ k)) -
        (∫ σ, Complex.exp (Complex.I * (smr (R k) (S k) f σ : ℂ)) *
            ((Real.exp (u * smr (R k) (S k) (cutM M) σ) : ℝ) : ℂ) ∂(μ0 k)) /
          ((∫ σ, Real.exp (u * smr (R k) (S k) (cutM M) σ) ∂(μ0 k) : ℝ) : ℂ)‖ ≤ e M)
    (hrot : ∀ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 → O.det = 1 → ∀ f, TestF f →
      ∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matR O x)) : ℂ)) ∂P₀ =
        ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀) :
    ∃ φ_lim : ((ℝ × ℝ × ℝ) → ℝ) → ℂ,
      (∀ f, TestF f → Tendsto
        (fun k => ∫ σ, Complex.exp (Complex.I * (smr (R k) (S k) f σ : ℂ)) ∂(μ k)) atTop
        (𝓝 (φ_lim f))) ∧
      ∀ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 → O.det = 1 → ∀ f, TestF f →
        φ_lim (fun x => f (matR O x)) = φ_lim f := by
  have := H.prob
  have := H0.prob
  have := hP₀.prob
  have hlin : ∀ (k : ℕ) (a b : ℝ) (f g : testSub) (σ : (ℤ × ℤ × ℤ) → Bool),
      smr (R k) (S k) (a • f + b • g : testSub).1 σ =
        a * smr (R k) (S k) f.1 σ + b * smr (R k) (S k) g.1 σ := by
    intro k a b f g σ
    obtain ⟨L, -, hL⟩ := TestF.suppIn f.2
    obtain ⟨L', -, hL'⟩ := TestF.suppIn g.2
    exact smr_linear (H.R_pos k) (S k) (hL.mono (le_max_left L L'))
      (hL'.mono (le_max_right L L')) a b σ
  let η : ℕ → testSub := fun M => ⟨cutM M, cutM_testF M⟩
  obtain ⟨-, φ, hφ1, hφ2, -⟩ := sec2_g1_connectorB_thermal_joint_limit_and_xi_rounding_proof.1
    (Test := testSub) μ μ0 P₀ (fun k f => smr (R k) (S k) f.1) (fun f ω => ω f.1) u η
    (fun k f => measurable_smr _ _ _) (fun f => measurable_pi_apply f.1)
    (fun k a b f g => Eventually.of_forall (hlin k a b f g))
    (fun k a b f g => Eventually.of_forall (hlin k a b f g))
    (fun a b f g => hP₀.lin a b f.1 g.1 f.2 g.2) (fun f => hc0 f.1 f.2)
    (fun f a => H0.expMom f.2 a) (fun f a => H.expMom f.2 a) (fun f => hcut f.1 f.2)
  have h18 := (sec2_rotation_and_translation_invariance_to_limit_proof.1
    (((ℝ × ℝ × ℝ) → ℝ) → ℝ) testSub Rot3 P₀ rotAct (fun f ω => ω f.1)
    (fun f => (measurable_pi_apply f.1).aemeasurable)
    (fun a b f g => hP₀.lin a b f.1 g.1 f.2 g.2)
    (fun r f => hrot r.1 r.2.1 r.2.2 f.1 f.2) u η
    (fun M r => Subtype.ext (funext fun x => cutM_mat r.2.1 M x))
    (fun M => H0.integrable_exp hP₀ hc0 (cutM_testF M) u)).2 φ hφ2
  classical
  refine ⟨fun f => if hf : f ∈ testSub then φ ⟨f, hf⟩ else 0, fun f hf => ?_,
    fun O hO hdet f hf => ?_⟩
  · have hf' : f ∈ testSub := hf
    simp only [dite_eq_left hf']
    exact hφ1 ⟨f, hf'⟩
  · have hf' : f ∈ testSub := hf
    have hr' : (fun x => f (matR O x)) ∈ testSub := hf.mat hO
    simp only [dite_eq_left hf', dite_eq_left hr']
    exact h18 ⟨O, hO, hdet⟩ ⟨f, hf'⟩

/-! ### The conclusions, from uniform bounds and a limit field -/

/-- All conclusions of the closing theorem for one choice of laws, limit field and Hilbert space. -/
private def Conclusions (R : ℕ → ℕ) (S β h : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (s A : ℕ → ℝ) (Δ : ℝ)
    (μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)) (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ))
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS) (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) (m : ℝ) : Prop :=
  -- (0) bulk laws
  ((∀ (k : ℕ) (T : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥T),
      0 < (μ k {σ | ∀ v : ↥T, σ v.1 = τ v}).toReal) ∧
    (∀ k : ℕ, TransInv (μ k)) ∧
    (∀ (k : ℕ) (T : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥T),
      (μ k {σ | ∀ v : ↥T, σ (-v.1.1, -v.1.2.1, -v.1.2.2) = τ v}).toReal =
        (μ k {σ | ∀ v : ↥T, σ v.1 = τ v}).toReal) ∧
    (∀ k : ℕ, Exhausts (μ k) (β k) (hβ k) (h k)) ∧
    (∃ (C_22 c_22 : ℝ) (k₂ : ℕ), 0 < C_22 ∧ 0 < c_22 ∧ ∀ k ≥ k₂,
      (∀ i : ℤ × ℤ × ℤ,
        |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_22 * S k / (R k : ℝ) ^ 3) ∧
      (∀ i j : ℤ × ℤ × ℤ, (R k : ℝ) ≤ distZ i j →
        covS (μ k) i j ≤ C_22 * A (R k) * Real.exp (-c_22 * (distZ i j / (R k : ℝ))))) ∧
    (∃ c_S C_S : ℝ, 0 < c_S ∧ 0 < C_S ∧
      ∀ k : ℕ, c_S * s (R k) ≤ S k ∧ S k ≤ C_S * s (R k))) ∧
  -- (a) joint characteristic functions and moments
  ((∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, TestF (g l)) → ∀ t : Fin d → ℝ,
      Tendsto (fun k => ∫ σ, Complex.exp (Complex.I *
          ((∑ l : Fin d, t l * smr (R k) (S k) (g l) σ : ℝ) : ℂ)) ∂(μ k)) atTop
        (𝓝 (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) ∧
    (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, TestF (g l)) →
      Tendsto (fun k => ∫ σ, ∏ l : Fin d, smr (R k) (S k) (g l) σ ∂(μ k)) atTop
        (𝓝 (∫ ω, ∏ l : Fin d, ω (g l) ∂P)))) ∧
  -- (b) exponential integrability, `(2.1)` and `(2.2)`
  ((∀ f, TestF f → ∀ a : ℝ,
      Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * ω f)) P) ∧
    (∃ C_proxy : ℝ, 0 ≤ C_proxy ∧ ∀ f, TestF f →
      Real.log (∫ ω, Real.exp (ω f - ∫ ω', ω' f ∂P) ∂P) ≤
        C_proxy * formR Δ (fun x => |f x|) fun x => |f x|) ∧
    (∃ C_var : ℝ, 0 ≤ C_var ∧ ∀ f, TestF f →
      (∫ ω, (ω f - ∫ ω', ω' f ∂P) ^ 2 ∂P) ≤ C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2)) ∧
  -- (c) constant mean
  (∃ c_mean : ℝ, ∀ f, TestF f → (∫ ω, ω f ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x) ∧
  -- (d) Euclidean invariance
  (MeasurePreserving
      (fun (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ) f => ω (fun x => f (x.1, x.2.1, -x.2.2))) P P ∧
    (∀ a : ℝ × ℝ × ℝ, MeasurePreserving (fun (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ) f =>
      ω (fun x => f (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2))) P P) ∧
    (∀ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 → O.det = 1 → ∀ f, TestF f →
      ∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matR O x)) : ℂ)) ∂P =
        ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P)) ∧
  -- (e) non-Gaussianity
  (∃ f_ng, TestF f_ng ∧
    (∫ ω, (ω f_ng) ^ 4 ∂P) - 4 * (∫ ω, (ω f_ng) ^ 3 ∂P) * (∫ ω, ω f_ng ∂P) -
      3 * (∫ ω, (ω f_ng) ^ 2 ∂P) ^ 2 +
      12 * (∫ ω, (ω f_ng) ^ 2 ∂P) * (∫ ω, ω f_ng ∂P) ^ 2 - 6 * (∫ ω, ω f_ng ∂P) ^ 4 ≠ 0) ∧
  -- (f) OS–GNS block
  OSBlock P H_OS ι S_semi m ∧
  -- (g) `(J7)`
  ∀ r_0 : ℝ, 0 < r_0 → r_0 < 1 / 2 →
    ∃ (φ : (ℝ × ℝ × ℝ) → ℝ) (C_lim : (ℝ × ℝ × ℝ) → ℝ) (C_bump : ℝ),
      0 ≤ C_bump ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, Real.sqrt (sqN x) ≤ r_0 / 2 → 1 ≤ φ x) ∧
      (∀ x, r_0 < Real.sqrt (sqN x) → φ x = 0) ∧
      (∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (x : ℕ → ℝ × ℝ × ℝ) (x₀ : ℝ × ℝ × ℝ),
        Tendsto x atTop (𝓝 x₀) →
        Tendsto (fun n => (1 / S (ψ n) ^ 2) *
          ∑ i ∈ PieceA.cubePts (0, 0, 0) (Nat.ceil (r_0 * (R (ψ n) : ℝ)) + 1),
            ∑ j ∈ PieceA.cubePts (Int.floor ((x n).1 * (R (ψ n) : ℝ)),
              Int.floor ((x n).2.1 * (R (ψ n) : ℝ)), Int.floor ((x n).2.2 * (R (ψ n) : ℝ)))
              (Nat.ceil (r_0 * (R (ψ n) : ℝ)) + 1),
            φ (meshPt (R (ψ n)) i) * φ ((meshPt (R (ψ n)) j).1 - (x n).1,
              (meshPt (R (ψ n)) j).2.1 - (x n).2.1, (meshPt (R (ψ n)) j).2.2 - (x n).2.2) *
              covS (μ (ψ n)) i j) atTop (𝓝 (C_lim x₀))) ∧
      ∀ x : ℝ × ℝ × ℝ, 1 ≤ Real.sqrt (sqN x) →
        C_lim x ≤ C_bump * Real.exp (-m * (Real.sqrt (sqN x) - 2 * r_0))

/-- The conclusions follow from the bulk laws, the uniform bounds of the sequence shifted by `κ`, and
a limit field with rotation invariance, a non-Gaussian test and a positive reflected test. -/
private theorem conclusions_of_limit {R : ℕ → ℕ} {S β h : ℕ → ℝ} {hβ : ∀ k, 0 ≤ β k} {s A : ℕ → ℝ} {Δ : ℝ}
    {μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)} (hprob : ∀ k, IsProbabilityMeasure (μ k))
    (hR : ∀ k, 1 ≤ R k)
    (hposc : ∀ (k : ℕ) (T : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥T),
      0 < (μ k {σ | ∀ v : ↥T, σ v.1 = τ v}).toReal)
    (htrans : ∀ k, TransInv (μ k))
    (hneg : ∀ (k : ℕ) (T : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥T),
      (μ k {σ | ∀ v : ↥T, σ (-v.1.1, -v.1.2.1, -v.1.2.2) = τ v}).toReal =
        (μ k {σ | ∀ v : ↥T, σ v.1 = τ v}).toReal)
    (hexh : ∀ k, Exhausts (μ k) (β k) (hβ k) (h k))
    {C_22 c_22 : ℝ} {κ : ℕ} (hC22 : 0 < C_22) (hc22 : 0 < c_22)
    (h22 : ∀ k ≥ κ, (∀ i : ℤ × ℤ × ℤ,
        |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_22 * S k / (R k : ℝ) ^ 3) ∧
      (∀ i j : ℤ × ℤ × ℤ, (R k : ℝ) ≤ distZ i j →
        covS (μ k) i j ≤ C_22 * A (R k) * Real.exp (-c_22 * (distZ i j / (R k : ℝ)))))
    (hscale : ∃ c_S C_S : ℝ, 0 < c_S ∧ 0 < C_S ∧
      ∀ k : ℕ, c_S * s (R k) ≤ S k ∧ S k ≤ C_S * s (R k))
    (hApos : ∀ l : ℕ, 1 ≤ l → 0 < A l) {C_scale : ℝ} (hCscale : 0 ≤ C_scale)
    (hAS : ∀ k, A (R (k + κ)) * (R (k + κ) : ℝ) ^ 6 ≤ C_scale * S (k + κ) ^ 2)
    {G : ℤ × ℤ × ℤ → ℝ} {C_K C_m c_S C_crit : ℝ}
    (H : ScaledLaws (fun k => R (k + κ)) (fun k => S (k + κ)) (fun k => β (k + κ))
      (fun k => h (k + κ)) (fun k => hβ (k + κ)) (fun k => μ (k + κ)) G (fun k => s (R (k + κ)))
      C_K C_m c_S C_crit Δ)
    {P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)} (hP : LimitField P)
    (hvan : ∀ f, ¬ TestF f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0)
    (hc : ConvTo (fun k => R (k + κ)) (fun k => S (k + κ)) (fun k => μ (k + κ)) P)
    (hrot : ∀ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 → O.det = 1 → ∀ f, TestF f →
      ∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matR O x)) : ℂ)) ∂P =
        ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P)
    (hng : ∃ f_ng, TestF f_ng ∧
      (∫ ω, (ω f_ng) ^ 4 ∂P) - 4 * (∫ ω, (ω f_ng) ^ 3 ∂P) * (∫ ω, ω f_ng ∂P) -
        3 * (∫ ω, (ω f_ng) ^ 2 ∂P) ^ 2 +
        12 * (∫ ω, (ω f_ng) ^ 2 ∂P) * (∫ ω, ω f_ng ∂P) ^ 2 - 6 * (∫ ω, ω f_ng ∂P) ^ 4 ≠ 0)
    (hpos : ∃ w₀, PosTestF w₀ ∧ 0 < covF P (fun x => w₀ (x.1, x.2.1, -x.2.2)) w₀) :
    ∃ (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
      (_ : CompleteSpace H_OS) (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
      (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) (m : ℝ),
      Conclusions R S β h hβ s A Δ μ P H_OS ι S_semi m := by
  obtain ⟨hrefl, htr, H_OS, i1, i2, i3, ι, S_semi, m, hOS, hrad, hconv⟩ :=
    H.reflection_block hP hc hvan (A_R := fun k => A (R (k + κ))) hC22.le hc22 hCscale
      (fun k => ⟨(hApos _ (hR _)).le, hAS k⟩)
      (fun k i j hij => by
        have hAk := hApos _ (hR (k + κ))
        have hRk : (0 : ℝ) < R (k + κ) := Nat.cast_pos.mpr (hR _)
        have htime := abs_time_le_distZ i j
        refine ((h22 (k + κ) (Nat.le_add_left _ _)).2 i j (hij.trans htime)).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [mul_div_assoc, neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htime hRk.le) hc22.le)
      hrot hpos
  obtain ⟨hjoint, hprod, -, -⟩ := H.limit_facts hP hc
  refine ⟨H_OS, i1, i2, i3, ι, S_semi, m, ⟨hposc, htrans, hneg, hexh, ⟨C_22, c_22, κ, hC22, hc22, h22⟩,
    hscale⟩, ⟨fun d g hg t => ?_, fun d g hg => ?_⟩,
    ⟨fun f hf a => H.integrable_exp hP hc hf a, ⟨C_crit / (2 * c_S ^ 2),
      div_nonneg H.C_crit_nonneg (by have := H.c_S_pos; positivity),
      fun f hf => H.logLaplace_limit_le hP hc hf⟩,
      ⟨C_K, H.C_K_nonneg, fun f hf => H.var_le hP hc hf⟩⟩,
    H.mean_const hP hc, ⟨hrefl, htr, hrot⟩, hng, hOS, fun r_0 hr0 _ =>
      bump_block hR hprob κ hrad hconv r_0 hr0⟩
  · exact (tendsto_add_atTop_iff_nat κ).mp (hjoint d g hg t)
  · exact (tendsto_add_atTop_iff_nat κ).mp (hprod d g hg).2

/-! ### A positive-time bump, and scales -/

/-- A smooth bump supported in the ball of radius `1/2` around `(0, 0, 2)`. -/
private noncomputable def bumpW (x : ℝ × ℝ × ℝ) : ℝ := radCut 0 (1 / 4) (x.1, x.2.1, x.2.2 - 2)

private lemma bumpW_nonneg (x : ℝ × ℝ × ℝ) : 0 ≤ bumpW x := (radCut_mem _ _ _).1

private lemma bumpW_pos : 0 < bumpW (0, 0, 2) := by
  unfold bumpW
  rw [radCut_eq_one (by norm_num) (by simp [sqN])]
  exact one_pos

private lemma bumpW_eq_zero {x : ℝ × ℝ × ℝ} (hx : 1 / 4 ≤ sqN (x.1, x.2.1, x.2.2 - 2)) : bumpW x = 0 :=
  radCut_eq_zero (by norm_num) hx

private lemma bumpW_posTest : PosTestF bumpW := by
  have hT : TestF bumpW := by
    have h := (radCut_testF (r := 0) (s := 1 / 4) (by norm_num)).trans (0, 0, 2)
    simp only [sub_zero] at h
    exact h
  refine ⟨hT, ?_⟩
  have hsub : tsupport bumpW ⊆ {x : ℝ × ℝ × ℝ | 1 ≤ x.2.2} := by
    refine closure_minimal (fun x hx => ?_)
      (isClosed_le continuous_const (continuous_snd.comp continuous_snd))
    by_contra hn
    refine hx (bumpW_eq_zero ?_)
    have h1 : x.2.2 < 1 := not_le.mp hn
    unfold sqN
    dsimp only
    nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]
  intro x hx
  have h1 : 1 ≤ x.2.2 := hsub hx
  change 0 < x.2.2
  linarith

/-- A comparison valid from some index on extends to all indices. -/
private lemma scale_all {S t : ℕ → ℝ} (hS : ∀ k, 0 < S k) (ht : ∀ k, 0 < t k) {c C : ℝ} (hc : 0 < c)
    (hC : 0 < C) (k₂ : ℕ) (h : ∀ k ≥ k₂, c * t k ≤ S k ∧ S k ≤ C * t k) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ k, c' * t k ≤ S k ∧ S k ≤ C' * t k := by
  induction k₂ generalizing c C with
  | zero => exact ⟨c, C, hc, hC, fun k => h k (Nat.zero_le k)⟩
  | succ n ih =>
    have hr : 0 < S n / t n := div_pos (hS n) (ht n)
    refine ih (c := min c (S n / t n)) (C := max C (S n / t n)) (lt_min hc hr)
      (lt_max_of_lt_left hC) fun k hk => ?_
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · constructor
      · calc min c (S n / t n) * t n ≤ S n / t n * t n :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (ht n).le
          _ = S n := div_mul_cancel₀ _ (ht n).ne'
      · calc S n = S n / t n * t n := (div_mul_cancel₀ _ (ht n).ne').symm
          _ ≤ max C (S n / t n) * t n := mul_le_mul_of_nonneg_right (le_max_right _ _) (ht n).le
    · obtain ⟨h1, h2⟩ := h k hlt
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (ht k).le).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (ht k).le)⟩

/-- The scale comparison `(c_S c_s)² R⁶ A_R ≤ S²`. -/
private lemma sq_scale_le {c_S c_s Rr a s S : ℝ} (hcS : 0 < c_S) (hcs : 0 < c_s) (hR : 0 < Rr) (ha : 0 < a)
    (h1 : c_s * Rr ^ 3 * Real.sqrt a ≤ s) (h2 : c_S * s ≤ S) :
    (c_S * c_s) ^ 2 * Rr ^ 6 * a ≤ S ^ 2 := by
  have h3 : c_S * (c_s * Rr ^ 3 * Real.sqrt a) ≤ S := (mul_le_mul_of_nonneg_left h1 hcS.le).trans h2
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  calc (c_S * c_s) ^ 2 * Rr ^ 6 * a = (c_S * (c_s * Rr ^ 3 * Real.sqrt a)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le]
        ring
    _ ≤ S ^ 2 := h4

/-! ### The cited inputs common to both regimes -/

/-- The gap of the spin mean at `v` between the `+` and `-` conditions on the faces of
`Q_{n+1}(0)`. -/
private noncomputable def gapPM (β : ℝ) (hβ : 0 ≤ β) (h : ℝ) (n : ℕ) (v : ℤ × ℤ × ℤ)
    (hv1 : v ∈ boxQ (n + 1)) : ℝ :=
  (cubeModel (n + 1) β hβ fun _ => h).condExpect
      (Finset.univ.filter fun w : ↥(boxQ (n + 1)) => w.1 ∈ PieceA.cubeFaces (0, 0, 0) (n + 1))
      (fun _ => true) (fun σ => spinVal (σ ⟨v, hv1⟩)) -
    (cubeModel (n + 1) β hβ fun _ => h).condExpect
      (Finset.univ.filter fun w : ↥(boxQ (n + 1)) => w.1 ∈ PieceA.cubeFaces (0, 0, 0) (n + 1))
      (fun _ => false) (fun σ => spinVal (σ ⟨v, hv1⟩))

/-- Existence of the bulk law from a vanishing gap (`Connector A1`). -/
private lemma exists_bulk (β h : ℝ) (hβ : 0 ≤ β)
    (hgap : ∀ v : ℤ × ℤ × ℤ, ∃ m_seq : ℕ → ℝ, Tendsto m_seq atTop (𝓝 0) ∧
      ∀ n : ℕ, v ∈ boxQ n → ∀ hv1 : v ∈ boxQ (n + 1), gapPM β hβ h n v hv1 ≤ 2 * m_seq n) :
    ∃ μ : Measure ((ℤ × ℤ × ℤ) → Bool), IsProbabilityMeasure μ ∧
      (∀ (T : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥T),
        0 < (μ {σ | ∀ v : ↥T, σ v.1 = τ v}).toReal) ∧
      TransInv μ ∧
      (∀ (T : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥T),
        (μ {σ | ∀ v : ↥T, σ (-v.1.1, -v.1.2.1, -v.1.2.2) = τ v}).toReal =
          (μ {σ | ∀ v : ↥T, σ v.1 = τ v}).toReal) ∧
      Exhausts μ β hβ h := by
  obtain ⟨μ, hμ, h1, h2, h3, h4⟩ :=
    sec2_g1_connectorA_bulk_law_display22_and_bulk_schur_proof.1 β h hβ hgap
  exact ⟨μ, hμ, h1, h2, h3, h4⟩

/-- Cited inputs `(C1)`–`(C4)` in the notation of this file. -/
private structure CommonInputs {reg : Regime} (seq : RegimeSequence reg) (Δ : ℝ) (G_c : ℤ × ℤ × ℤ → ℝ)
    (G_β : ℕ → ℤ × ℤ × ℤ → ℝ) (A : ℕ → ℝ) (C_G C_A p_plus c_s C_s C_crit : ℝ) : Prop where
  Δ_mem : 1 / 2 < Δ ∧ Δ < 3 / 4
  gap_field : ∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ boxQ (n + 1)),
    gapPM (seq.β k) (seq.β_pos k).le (seq.h k) n v hv1 ≤ gapPM (seq.β k) (seq.β_pos k).le 0 n v hv1
  gap_temp : ∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ boxQ (n + 1)),
    gapPM (seq.β k) (seq.β_pos k).le 0 n v hv1 ≤ gapPM seq.β_c seq.hβc.le 0 n v hv1
  gap_crit : ∀ v : ℤ × ℤ × ℤ, ∃ m_seq : ℕ → ℝ, Tendsto m_seq atTop (𝓝 0) ∧
    ∀ n : ℕ, v ∈ boxQ n → ∀ hv1 : v ∈ boxQ (n + 1),
      gapPM seq.β_c seq.hβc.le 0 n v hv1 ≤ 2 * m_seq n
  G_props : ∀ v, 0 ≤ G_c v ∧ G_c (-v) = G_c v
  dom : ∀ k, CovDominated (seq.β k) (seq.β_pos k).le G_c
  domβ : ∀ k, CovDominated (seq.β k) (seq.β_pos k).le (G_β k)
  C_G_pos : 0 < C_G
  C_A_pos : 0 < C_A
  p_pos : 0 < p_plus
  p_lt : p_plus < 3 / 2
  c_s_pos : 0 < c_s
  C_s_pos : 0 < C_s
  A_pos : ∀ l : ℕ, 1 ≤ l → 0 < A l
  s_pos : ∀ l : ℕ, 1 ≤ l → 0 < seq.s_scale l
  G_upper : ∀ v : ℤ × ℤ × ℤ,
    G_c v ≤ C_G * A (max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)))
  A_ratio : ∀ l L : ℕ, 1 ≤ l → l ≤ L → A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus
  gauss : ∀ r N : ℕ, 1 ≤ r → ∑ i ∈ boxQ N, ∑ j ∈ boxQ N,
    Real.exp (-((((i.1 : ℝ) ^ 2 + (i.2.1 : ℝ) ^ 2 + (i.2.2 : ℝ) ^ 2) +
      ((j.1 : ℝ) ^ 2 + (j.2.1 : ℝ) ^ 2 + (j.2.2 : ℝ) ^ 2)) / (r : ℝ) ^ 2)) * G_c (i - j) ≤
      seq.s_scale r ^ 2
  s_scale : ∀ l : ℕ, 1 ≤ l → c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
    seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l)
  C_crit_nonneg : 0 ≤ C_crit
  crit : ∀ g : (ℝ × ℝ × ℝ) → ℝ, TestF g → (∀ x, 0 ≤ g x) → ∀ L : ℕ, SuppIn L g →
    Tendsto (fun k => (1 / seq.s_scale (seq.R k) ^ 2) * ∑ i ∈ boxQ (L * seq.R k),
      ∑ j ∈ boxQ (L * seq.R k), g (meshPt (seq.R k) i) * g (meshPt (seq.R k) j) * G_c (i - j))
      atTop (𝓝 (C_crit * formR Δ g g))

namespace CommonInputs

variable {reg : Regime} {seq : RegimeSequence reg} {Δ : ℝ} {G_c : ℤ × ℤ × ℤ → ℝ}
  {G_β : ℕ → ℤ × ℤ × ℤ → ℝ} {A : ℕ → ℝ} {C_G C_A p_plus c_s C_s C_crit : ℝ}
  (I : CommonInputs seq Δ G_c G_β A C_G C_A p_plus c_s C_s C_crit)

include I

private lemma exists_laws : ∃ μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool), ∀ k, IsProbabilityMeasure (μ k) ∧
      (∀ (T : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥T),
        0 < (μ k {σ | ∀ v : ↥T, σ v.1 = τ v}).toReal) ∧
      TransInv (μ k) ∧
      (∀ (T : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥T),
        (μ k {σ | ∀ v : ↥T, σ (-v.1.1, -v.1.2.1, -v.1.2.2) = τ v}).toReal =
          (μ k {σ | ∀ v : ↥T, σ v.1 = τ v}).toReal) ∧
      Exhausts (μ k) (seq.β k) (seq.β_pos k).le (seq.h k) := by
  have hall := fun k => exists_bulk (seq.β k) (seq.h k) (seq.β_pos k).le fun v => by
    obtain ⟨m_seq, hm, hb⟩ := I.gap_crit v
    exact ⟨m_seq, hm, fun n hn hv1 =>
      ((I.gap_field k n v hv1).trans (I.gap_temp k n v hv1)).trans (hb n hn hv1)⟩
  choose μ hμ using hall
  exact ⟨μ, hμ⟩

private lemma exists_zero_laws : ∃ μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool), ∀ k,
    IsProbabilityMeasure (μ k) ∧ TransInv (μ k) ∧
      Exhausts (μ k) (seq.β k) (seq.β_pos k).le 0 := by
  have hall := fun k => exists_bulk (seq.β k) 0 (seq.β_pos k).le fun v => by
    obtain ⟨m_seq, hm, hb⟩ := I.gap_crit v
    exact ⟨m_seq, hm, fun n hn hv1 => (I.gap_temp k n v hv1).trans (hb n hn hv1)⟩
  choose μ hμ using hall
  exact ⟨μ, fun k => ⟨(hμ k).1, (hμ k).2.2.1, (hμ k).2.2.2.2⟩⟩

private lemma scale_sq {c_S : ℝ} (hcS : 0 < c_S) {k : ℕ} (h : c_S * seq.s_scale (seq.R k) ≤ seq.S k) :
    (c_S * c_s) ^ 2 * (seq.R k : ℝ) ^ 6 * A (seq.R k) ≤ seq.S k ^ 2 :=
  sq_scale_le hcS I.c_s_pos (Nat.cast_pos.mpr (seq.R_pos k)) (I.A_pos _ (seq.R_pos k))
    (I.s_scale _ (seq.R_pos k)).1 h

/-- The uniform bounds for the sequence shifted by `κ`. -/
private lemma scaledLaws {h' : ℕ → ℝ} {μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)}
    (hprob : ∀ k, IsProbabilityMeasure (μ k)) (htrans : ∀ k, TransInv (μ k))
    (hexh : ∀ k, Exhausts (μ k) (seq.β k) (seq.β_pos k).le (h' k)) {C_22 c_22 C_m c_S : ℝ} {κ : ℕ}
    (hC22 : 0 < C_22) (hc22 : 0 < c_22) (hCm : 0 ≤ C_m) (hcS : 0 < c_S)
    (hmean : ∀ k ≥ κ, ∀ i : ℤ × ℤ × ℤ,
      |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_m * seq.S k / (seq.R k : ℝ) ^ 3)
    (hfar : ∀ k ≥ κ, ∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ distZ i j →
      covS (μ k) i j ≤ C_22 * A (seq.R k) * Real.exp (-c_22 * (distZ i j / (seq.R k : ℝ))))
    (hscale : ∀ k, c_S * seq.s_scale (seq.R k) ≤ seq.S k) :
    ∃ C_K : ℝ, ScaledLaws (fun k => seq.R (k + κ)) (fun k => seq.S (k + κ))
      (fun k => seq.β (k + κ)) (fun k => h' (k + κ)) (fun k => (seq.β_pos (k + κ)).le)
      (fun k => μ (k + κ)) G_c (fun k => seq.s_scale (seq.R (k + κ))) C_K C_m c_S C_crit Δ := by
  obtain ⟨C_K, hCK, hvar⟩ := var_bound_of_display22 I.C_G_pos I.C_A_pos hC22 hc22 I.p_pos I.p_lt
    (c_0 := (c_S * c_s) ^ 2) (pow_pos (mul_pos hcS I.c_s_pos) 2) I.A_pos I.G_props I.G_upper I.A_ratio
  refine ⟨C_K, ?_⟩
  exact
    { prob := fun k => hprob _
      R_pos := fun k => seq.R_pos _
      R_lim := seq.R_tendsto.comp (tendsto_add_atTop_nat κ)
      S_pos := fun k => seq.S_pos _
      exh := fun k => hexh _
      trans := fun k => htrans _
      dom := fun k => I.dom _
      G_symm := fun v => (I.G_props v).2
      G_nonneg := fun v => (I.G_props v).1
      C_K_nonneg := hCK
      C_m_nonneg := hCm
      var := fun k L f hf => hvar _ _ _ _ _ _ (hprob _) (seq.R_pos _) (seq.S_pos _) (hexh _)
        (I.dom _) (I.scale_sq hcS (hscale _)) (hfar _ (Nat.le_add_left _ _)) L f hf
      mean := fun k i => hmean _ (Nat.le_add_left _ _) i
      c_S_pos := hcS
      sR_pos := fun k => I.s_pos _ (seq.R_pos _)
      scale := fun k => hscale _
      gauss := fun k N => I.gauss _ N (seq.R_pos _)
      crit := fun g hg hg0 L hL => (I.crit g hg hg0 L hL).comp (tendsto_add_atTop_nat κ)
      C_crit_nonneg := I.C_crit_nonneg
      Δ_mem := I.Δ_mem }

private lemma scale_mul {c_S : ℝ} (hcS : 0 < c_S) {k : ℕ} (h : c_S * seq.s_scale (seq.R k) ≤ seq.S k) :
    A (seq.R k) * (seq.R k : ℝ) ^ 6 ≤ 1 / (c_S * c_s) ^ 2 * seq.S k ^ 2 := by
  have h1 := I.scale_sq hcS h
  have h2 : 0 < (c_S * c_s) ^ 2 := pow_pos (mul_pos hcS I.c_s_pos) 2
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h2]
  linarith

end CommonInputs

/-! ### The magnetic regime -/

/-- A uniform lower bound for the covariances of two separated bumps survives the limit
(`[Mag, (1.3)]`). -/
private lemma magnetic_reflected_pos {R : ℕ → ℕ} {S β h : ℕ → ℝ} {hβ : ∀ k, 0 ≤ β k}
    {μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)} {G : ℤ × ℤ × ℤ → ℝ} {sR : ℕ → ℝ}
    {C_K C_m c_S C_crit Δ : ℝ} (H : ScaledLaws R S β h hβ μ G sR C_K C_m c_S C_crit Δ)
    {P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)} (hP : LimitField P) (hc : ConvTo R S μ P)
    {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) {c_lo C_0 : ℝ} (hclo : 0 < c_lo) (hC0 : 0 < C_0)
    (hS : ∀ k, S k ^ 2 ≤ C_0 * ((R k : ℝ) ^ 6 * a k))
    (hlow : ∀ (k : ℕ) (i j : ℤ × ℤ × ℤ),
      Real.sqrt (sqN (meshPt (R k) i - (0, 0, -2))) ≤ 1 / 2 →
      Real.sqrt (sqN (meshPt (R k) j - (0, 0, 2))) ≤ 1 / 2 → c_lo * a k ≤ covS (μ k) i j) :
    ∃ w₀, PosTestF w₀ ∧ 0 < covF P (fun x => w₀ (x.1, x.2.1, -x.2.2)) w₀ := by
  refine ⟨bumpW, bumpW_posTest, ?_⟩
  have hT := bumpW_posTest.1
  have hT' := hT.refl
  obtain ⟨L1, -, hL1⟩ := hT.suppIn
  obtain ⟨L2, -, hL2⟩ := hT'.suppIn
  let L := max L1 L2
  have hw : SuppIn L bumpW := hL1.mono (le_max_left _ _)
  have hw' : SuppIn L (fun x => bumpW (x.1, x.2.1, -x.2.2)) := hL2.mono (le_max_right _ _)
  have hm := (mesh_tendsto hT.continuous hw H.R_lim).1
  have hm' := (mesh_tendsto hT'.continuous hw' H.R_lim).1
  have hadd := isAddHaar_r3
  have hint : 0 < ∫ x, bumpW x := hT.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hT.2
    bumpW_nonneg (x := (0, 0, 2)) bumpW_pos.ne'
  have hint' : 0 < ∫ x : ℝ × ℝ × ℝ, bumpW (x.1, x.2.1, -x.2.2) :=
    hT'.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hT'.2
      (fun x => bumpW_nonneg _) (x := (0, 0, -2)) (by simpa using bumpW_pos.ne')
  have hcov := ((H.limit_facts hP hc).2.2.1 _ _ hT' hT).1
  refine lt_of_lt_of_le (mul_pos (div_pos hclo hC0) (mul_pos hint' hint))
    (le_of_tendsto_of_tendsto ((hm'.mul hm).const_mul (c_lo / C_0)) hcov
      (Eventually.of_forall fun k => ?_))
  have := H.prob k
  have hR0 : (0 : ℝ) < R k := Nat.cast_pos.mpr (H.R_pos k)
  have hSk := H.S_pos k
  have hak := ha k
  have heq := covK_eq (R k) (S k) (μ k) (f := fun x => bumpW (x.1, x.2.1, -x.2.2)) (g := bumpW)
    (hw'.sample_zero (H.R_pos k)) (hw.sample_zero (H.R_pos k))
  change _ ≤ covK (R k) (S k) (μ k) (fun x => bumpW (x.1, x.2.1, -x.2.2)) bumpW
  rw [heq]
  have hterm : ∀ i j : ℤ × ℤ × ℤ,
      bumpW ((meshPt (R k) i).1, (meshPt (R k) i).2.1, -(meshPt (R k) i).2.2) *
        bumpW (meshPt (R k) j) * (c_lo * a k) ≤
      bumpW ((meshPt (R k) i).1, (meshPt (R k) i).2.1, -(meshPt (R k) i).2.2) *
        bumpW (meshPt (R k) j) * covS (μ k) i j := by
    intro i j
    have hnear : ∀ y : ℝ × ℝ × ℝ, bumpW y ≠ 0 → sqN (y.1, y.2.1, y.2.2 - 2) ≤ (1 / 2) ^ 2 :=
      fun y hy => by
        by_contra hn
        exact hy (bumpW_eq_zero (by linarith [not_le.mp hn]))
    by_cases h1 : bumpW ((meshPt (R k) i).1, (meshPt (R k) i).2.1, -(meshPt (R k) i).2.2) = 0
    · rw [h1]
      simp only [zero_mul, le_refl]
    by_cases h2 : bumpW (meshPt (R k) j) = 0
    · rw [h2]
      simp only [mul_zero, zero_mul, le_refl]
    refine mul_le_mul_of_nonneg_left (hlow k i j ?_ ?_)
      (mul_nonneg (bumpW_nonneg _) (bumpW_nonneg _))
    · rw [Real.sqrt_le_left (by norm_num)]
      have h3 := hnear _ h1
      unfold sqN at h3 ⊢
      simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add] at h3 ⊢
      linarith
    · rw [Real.sqrt_le_left (by norm_num)]
      have h3 := hnear _ h2
      unfold sqN at h3 ⊢
      simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at h3 ⊢
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ boxQ (L * R k)) =>
    Finset.sum_le_sum fun j (_ : j ∈ boxQ (L * R k)) => hterm i j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / S k ^ 2))
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  have hB0 : 0 ≤ ∑ i ∈ boxQ (L * R k),
      bumpW ((meshPt (R k) i).1, (meshPt (R k) i).2.1, -(meshPt (R k) i).2.2) :=
    Finset.sum_nonneg fun _ _ => bumpW_nonneg _
  have hB1 : 0 ≤ ∑ j ∈ boxQ (L * R k), bumpW (meshPt (R k) j) :=
    Finset.sum_nonneg fun _ _ => bumpW_nonneg _
  unfold mL0
  set B0 := ∑ i ∈ boxQ (L * R k),
    bumpW ((meshPt (R k) i).1, (meshPt (R k) i).2.1, -(meshPt (R k) i).2.2)
  set B1 := ∑ j ∈ boxQ (L * R k), bumpW (meshPt (R k) j)
  have hcoef : 1 / (C_0 * (R k : ℝ) ^ 6) ≤ a k / S k ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    linarith [hS k]
  calc c_lo / C_0 * (1 / (R k : ℝ) ^ 3 * B0 * (1 / (R k : ℝ) ^ 3 * B1))
      = c_lo * (B0 * B1) * (1 / (C_0 * (R k : ℝ) ^ 6)) := by field_simp
    _ ≤ c_lo * (B0 * B1) * (a k / S k ^ 2) := mul_le_mul_of_nonneg_left hcoef (by positivity)
    _ = 1 / S k ^ 2 * (B0 * B1 * (c_lo * a k)) := by ring

/-- The closing theorem in the magnetic regime. -/
private theorem closing_magnetic {u : ℝ} {hu : u ≠ 0} {seq : RegimeSequence (.magnetic u hu)} {Δ : ℝ}
    {G_c : ℤ × ℤ × ℤ → ℝ} {G_β : ℕ → ℤ × ℤ × ℤ → ℝ} {A : ℕ → ℝ} {C_G C_A p_plus c_s C_s C_crit : ℝ}
    (I : CommonInputs seq Δ G_c G_β A C_G C_A p_plus c_s C_s C_crit)
    (hmag : ∀ μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool), (∀ k, IsProbabilityMeasure (μ k)) →
      (∀ k, Exhausts (μ k) (seq.β k) (seq.β_pos k).le (seq.h k)) →
      (∃ (C_mag c_mag c_lo : ℝ) (k₂ : ℕ), 0 < C_mag ∧ 0 < c_mag ∧ 0 < c_lo ∧ ∀ k ≥ k₂,
        (∀ i : ℤ × ℤ × ℤ,
          |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_mag * seq.S k / (seq.R k : ℝ) ^ 3) ∧
        (∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ distZ i j →
          covS (μ k) i j ≤
            C_mag * A (seq.R k) * Real.exp (-c_mag * (distZ i j / (seq.R k : ℝ)))) ∧
        (∀ i j : ℤ × ℤ × ℤ, Real.sqrt (sqN (meshPt (seq.R k) i - (0, 0, -2))) ≤ 1 / 2 →
          Real.sqrt (sqN (meshPt (seq.R k) j - (0, 0, 2))) ≤ 1 / 2 →
          c_lo * A (seq.R k) ≤ covS (μ k) i j)) ∧
      ∃ (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) (_ : IsProbabilityMeasure P),
        (∀ f, ¬ TestF f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧
        (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), TestF f → TestF g →
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
            fun ω => a * ω f + b * ω g) ∧
        (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, TestF (g l)) → ∀ t : Fin d → ℝ,
          Tendsto (fun k => ∫ σ, Complex.exp (Complex.I *
              ((∑ l : Fin d, t l * smr (seq.R k) (seq.S k) (g l) σ : ℝ) : ℂ)) ∂(μ k)) atTop
            (𝓝 (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) ∧
        (∀ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 → O.det = 1 → ∀ f, TestF f →
          ∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matR O x)) : ℂ)) ∂P =
            ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P) ∧
        ∃ f_ng, TestF f_ng ∧
          (∫ ω, (ω f_ng) ^ 4 ∂P) - 4 * (∫ ω, (ω f_ng) ^ 3 ∂P) * (∫ ω, ω f_ng ∂P) -
            3 * (∫ ω, (ω f_ng) ^ 2 ∂P) ^ 2 +
            12 * (∫ ω, (ω f_ng) ^ 2 ∂P) * (∫ ω, ω f_ng ∂P) ^ 2 - 6 * (∫ ω, ω f_ng ∂P) ^ 4 ≠ 0) :
    ∃ (μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)) (_ : ∀ k, IsProbabilityMeasure (μ k))
      (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) (_ : IsProbabilityMeasure P)
      (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
      (_ : CompleteSpace H_OS) (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
      (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) (m : ℝ),
      Conclusions seq.R seq.S seq.β seq.h (fun k => (seq.β_pos k).le) seq.s_scale A Δ μ P
        H_OS ι S_semi m := by
  obtain ⟨μ, hμ⟩ := I.exists_laws
  have hprob := fun k => (hμ k).1
  have hexh := fun k => (hμ k).2.2.2.2
  obtain ⟨⟨C_mag, c_mag, c_lo, κ, hC, hcm, hclo, h22⟩, P, hPprob, hvan, hlin, hjoint, hrot, hng⟩ :=
    hmag μ hprob hexh
  have hSs : ∀ k, seq.S k = seq.s_scale (seq.R k) := fun k => (seq.β_regime k).2
  obtain ⟨C_K, H⟩ := I.scaledLaws (h' := seq.h) hprob (fun k => (hμ k).2.2.1) hexh hC hcm hC.le
    one_pos (fun k hk => (h22 k hk).1) (fun k hk => (h22 k hk).2.1)
    (fun k => by rw [one_mul, hSs k])
  have hP : LimitField P := ⟨hPprob, hlin⟩
  have hc : ConvTo (fun k => seq.R (k + κ)) (fun k => seq.S (k + κ)) (fun k => μ (k + κ)) P := by
    intro f hf
    have h1 := (hjoint 1 (fun _ => f) (fun _ => hf) fun _ => 1).comp (tendsto_add_atTop_nat κ)
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at h1
    exact h1
  have hpos := magnetic_reflected_pos H hP hc (a := fun k => A (seq.R (k + κ)))
    (fun k => I.A_pos _ (seq.R_pos _)) hclo (pow_pos I.C_s_pos 2) (fun k => by
      have hRk : (0 : ℝ) < seq.R (k + κ) := Nat.cast_pos.mpr (seq.R_pos _)
      have hAk := I.A_pos _ (seq.R_pos (k + κ))
      have h1 := (I.s_scale _ (seq.R_pos (k + κ))).2
      rw [← hSs] at h1
      calc seq.S (k + κ) ^ 2 ≤ (C_s * (seq.R (k + κ) : ℝ) ^ 3 * Real.sqrt (A (seq.R (k + κ)))) ^ 2 :=
            pow_le_pow_left₀ (seq.S_pos _).le h1 2
        _ = C_s ^ 2 * ((seq.R (k + κ) : ℝ) ^ 6 * A (seq.R (k + κ))) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hAk.le]
            ring)
    (fun k => (h22 (k + κ) (Nat.le_add_left _ _)).2.2)
  refine ⟨μ, hprob, P, hPprob, conclusions_of_limit hprob (fun k => seq.R_pos k)
    (fun k => (hμ k).2.1) (fun k => (hμ k).2.2.1) (fun k => (hμ k).2.2.2.1) hexh hC hcm
    (fun k hk => ⟨(h22 k hk).1, (h22 k hk).2.1⟩)
    ⟨1, 1, one_pos, one_pos, fun k => by rw [one_mul, hSs k]; exact ⟨le_rfl, le_rfl⟩⟩ I.A_pos
    (by positivity) (fun k => I.scale_mul one_pos (by rw [one_mul, hSs])) H hP hvan hc hrot hng hpos⟩

/-! ### The thermal regime -/

/-- The zero-field companion of a thermal sequence. -/
private def zeroFieldSeq {u : ℝ} (seq : RegimeSequence (.thermal u)) : RegimeSequence (.thermal 0) where
  β_c := seq.β_c
  hβc := seq.hβc
  β := seq.β
  χ := seq.χ
  ξ := seq.ξ
  s_scale := seq.s_scale
  R := seq.R
  S := seq.S
  h := fun _ => 0
  R_ge_three := seq.R_ge_three
  R_tendsto := seq.R_tendsto
  S_pos := seq.S_pos
  h_def := fun _ => (zero_div _).symm
  β_regime := seq.β_regime

private lemma cov_comm {V : Type*} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
    (f g : SpinConfig V → ℝ) : M.cov f g = M.cov g f := by
  unfold FiniteIsingModel.cov
  rw [mul_comm (M.expect f)]
  exact congrArg (· - M.expect g * M.expect f)
    (congrArg M.expect (funext fun σ => mul_comm (f σ) (g σ)))

/-- The closing theorem in the thermal regime. -/
private theorem closing_thermal {u : ℝ} {seq : RegimeSequence (.thermal u)} {Δ : ℝ}
    {G_c : ℤ × ℤ × ℤ → ℝ} {G_β : ℕ → ℤ × ℤ × ℤ → ℝ} {A : ℕ → ℝ} {C_G C_A p_plus c_s C_s C_crit : ℝ}
    (I : CommonInputs seq Δ G_c G_β A C_G C_A p_plus c_s C_s C_crit)
    {c_χ C_χ C_hot c_hot : ℝ} {κ : ℕ} (hcχ : 0 < c_χ) (hCχ : 0 < C_χ) (hChot : 0 < C_hot)
    (hchot : 0 < c_hot)
    (hGβsum : ∀ (k : ℕ) (T : Finset (ℤ × ℤ × ℤ)), ∑ v ∈ T, G_β k v ≤ seq.χ k)
    (hhot : ∀ k ≥ κ, c_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ≤ seq.χ k ∧
      seq.χ k ≤ C_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ∧
      ∀ v : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ distZ v 0 →
        G_β k v ≤ C_hot * A (seq.R k) * Real.exp (-c_hot * (distZ v 0 / (seq.R k : ℝ))))
    {PΦ P₀ : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)} {c_Φ c_sd : ℝ}
    (hΦ : CritField PΦ P₀ Δ c_Φ c_sd) (hP₀ : LimitField P₀)
    (hrot₀ : ∀ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 → O.det = 1 → ∀ f, TestF f →
      ∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matR O x)) : ℂ)) ∂P₀ =
        ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀)
    (hxi : ∀ μ0 : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool), (∀ k, IsProbabilityMeasure (μ0 k)) →
      (∀ k, Exhausts (μ0 k) (seq.β k) (seq.β_pos k).le 0) → ∀ f, TestF f →
      Tendsto (fun k => ∫ σ, Complex.exp (Complex.I *
        (((Real.sqrt (seq.χ k * seq.ξ k ^ 3))⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ,
          f ((i.1 : ℝ) / seq.ξ k, (i.2.1 : ℝ) / seq.ξ k, (i.2.2 : ℝ) / seq.ξ k) *
            spinVal (σ i) : ℝ) : ℂ)) ∂(μ0 k))
        atTop (𝓝 (∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀)))
    (hminlos : ∀ (φ_lim : ((ℝ × ℝ × ℝ) → ℝ) → ℂ) (μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)),
      (∀ k, IsProbabilityMeasure (μ k)) →
      (∀ f, TestF f → Tendsto
        (fun k => ∫ σ, Complex.exp (Complex.I * (smr (seq.R k) (seq.S k) f σ : ℂ)) ∂(μ k)) atTop
        (𝓝 (φ_lim f))) →
      (∃ C : ℝ, ∀ f, TestF f →
        ‖φ_lim f - 1‖ ≤ C * (√(∫ x : ℝ × ℝ × ℝ, (f x) ^ 2) + ∫ x : ℝ × ℝ × ℝ, |f x|)) →
      ∃ (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) (_ : IsProbabilityMeasure P),
        (∀ f, ¬ TestF f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧
        (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), TestF f → TestF g →
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
            fun ω => a * ω f + b * ω g) ∧
        ∀ f, TestF f → ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P = φ_lim f) :
    ∃ (μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)) (_ : ∀ k, IsProbabilityMeasure (μ k))
      (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) (_ : IsProbabilityMeasure P)
      (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
      (_ : CompleteSpace H_OS) (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
      (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) (m : ℝ),
      Conclusions seq.R seq.S seq.β seq.h (fun k => (seq.β_pos k).le) seq.s_scale A Δ μ P
        H_OS ι S_semi m := by
  obtain ⟨μ, hμ⟩ := I.exists_laws
  obtain ⟨μ0, hμ0⟩ := I.exists_zero_laws
  have hprob := fun k => (hμ k).1
  have hexh := fun k => (hμ k).2.2.2.2
  have hprob0 := fun k => (hμ0 k).1
  have hexh0 := fun k => (hμ0 k).2.2
  have hreg := seq.β_regime.1
  have hRr : ∀ k, (0 : ℝ) < seq.R k := fun k => Nat.cast_pos.mpr (seq.R_pos k)
  have hscales : ∀ l : ℕ, 1 ≤ l → 0 < A l ∧ c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
      seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l) := fun l hl =>
    ⟨I.A_pos l hl, I.s_scale l hl⟩
  -- displays `(2.2)` with and without field
  obtain ⟨h22, c_S, C_S, hcS, hCS, hSs⟩ :=
    sec2_g1_connectorA_bulk_law_display22_and_bulk_schur_proof.2.1 u seq μ G_β A c_χ C_χ C_hot c_hot
      c_s C_s κ hcχ hCχ hChot hchot I.c_s_pos I.C_s_pos hexh
      (fun k n h_val i j => I.domβ k n (fun _ => h_val) i j) hGβsum hscales hhot
  obtain ⟨h22', -⟩ :=
    sec2_g1_connectorA_bulk_law_display22_and_bulk_schur_proof.2.1 0 (zeroFieldSeq seq) μ0 G_β A
      c_χ C_χ C_hot c_hot c_s C_s κ hcχ hCχ hChot hchot I.c_s_pos I.C_s_pos hexh0
      (fun k n h_val i j => I.domβ k n (fun _ => h_val) i j) hGβsum hscales hhot
  obtain ⟨c_S', C_S', hcS', hCS', hSs'⟩ := scale_all seq.S_pos (fun k => I.s_pos _ (seq.R_pos k))
    hcS hCS κ hSs
  obtain ⟨C_K, H⟩ := I.scaledLaws (h' := seq.h) hprob (fun k => (hμ k).2.2.1) hexh hChot hchot
    (abs_nonneg u) hcS' (fun k hk => (h22 k hk).1) (fun k hk => (h22 k hk).2) fun k => (hSs' k).1
  obtain ⟨C_K0, H0⟩ := I.scaledLaws (h' := fun _ => 0) hprob0 (fun k => (hμ0 k).2.1) hexh0 hChot
    hchot (abs_nonneg 0) hcS' (fun k hk => (h22' k hk).1) (fun k hk => (h22' k hk).2)
    fun k => (hSs' k).1
  -- zero-field convergence in units of `R`
  have hc0 := H0.convTo_of_xi (P₀ := P₀) (ξ := fun k => seq.ξ (k + κ)) (χ := fun k => seq.χ (k + κ))
    (fun k => (hreg _).2.2.2.1) (fun k => (hreg _).2.2.1) (fun k => (hreg _).2.2.2.2.1)
    (fun k => (hreg _).2.2.2.2.2)
    (fun f hf => (hxi μ0 hprob0 hexh0 f hf).comp (tendsto_add_atTop_nat κ))
  -- the uniform cutoff error
  have hcut : ∀ f, TestF f → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ k M : ℕ,
      ‖(∫ σ, Complex.exp (Complex.I * (smr (seq.R (k + κ)) (seq.S (k + κ)) f σ : ℂ)) ∂(μ (k + κ))) -
        (∫ σ, Complex.exp (Complex.I * (smr (seq.R (k + κ)) (seq.S (k + κ)) f σ : ℂ)) *
            ((Real.exp (u * smr (seq.R (k + κ)) (seq.S (k + κ)) (cutM M) σ) : ℝ) : ℂ) ∂(μ0 (k + κ))) /
          ((∫ σ, Real.exp (u * smr (seq.R (k + κ)) (seq.S (k + κ)) (cutM M) σ) ∂(μ0 (k + κ)) : ℝ) :
            ℂ)‖ ≤ e M := by
    intro f hf
    obtain ⟨L, -, hL⟩ := hf.suppIn
    obtain ⟨F, hF⟩ := hf.2.exists_bound_of_continuous hf.continuous
    refine ⟨fun M => cutConst u C_hot (1 / c_χ) c_hot F L *
      Real.exp (-(c_hot / 2) * ((M : ℝ) - L - 1)), cutoff_error_tendsto _ _ hchot L, fun k M => ?_⟩
    have hk := hhot (k + κ) (Nat.le_add_left _ _)
    have hAk := I.A_pos _ (seq.R_pos (k + κ))
    have hRk := hRr (k + κ)
    have := hprob (k + κ)
    have := hprob0 (k + κ)
    have hexhk := hexh (k + κ)
    rw [seq.h_def] at hexhk
    refine cutoff_compare (K := fun v => min (G_β (k + κ) v) (G_β (k + κ) (-v))) hexhk
      (hexh0 _) (seq.S_pos _) (fun n hext i j => ⟨(I.domβ _ n hext i j).1, le_min
        (I.domβ _ n hext i j).2 ?_⟩) (fun v => by rw [neg_neg, min_comm]) (seq.R_pos _) hChot.le
      hchot hAk.le (fun v hv => (min_le_left _ _).trans ((hk.2.2 v (hv.trans
        (norm_le_distZ v))).trans ?_)) ?_ hL hF M
    · have hsymm := (I.domβ (k + κ) n hext j i).2
      rw [neg_sub]
      exact (cov_comm _ _ _).trans_le hsymm
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [mul_div_assoc, neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (norm_le_distZ v) hRk.le) hchot.le
    · rw [(hreg (k + κ)).2.2.2.2.2]
      have h1 : 1 / c_χ * ((seq.R (k + κ) : ℝ) ^ 3 * seq.χ (k + κ)) / (seq.R (k + κ) : ℝ) ^ 3 =
          seq.χ (k + κ) / c_χ := by
        field_simp
      rw [h1, le_div_iff₀ hcχ]
      linarith [hk.1]
  obtain ⟨φ_lim, hφ, hφrot⟩ := thermal_limit H H0 hP₀ hc0 u hcut hrot₀
  obtain ⟨P, hPprob, hvan, hlin, hchar⟩ := hminlos φ_lim μ hprob
    (fun f hf => (tendsto_add_atTop_iff_nat κ).mp (hφ f hf))
    ⟨√(C_K + |u| ^ 2), fun f hf => H.charFn_limit_near_one hf (hφ f hf)⟩
  have hP : LimitField P := ⟨hPprob, hlin⟩
  have hc : ConvTo (fun k => seq.R (k + κ)) (fun k => seq.S (k + κ)) (fun k => μ (k + κ)) P :=
    fun f hf => by rw [hchar f hf]; exact hφ f hf
  have hrot : ∀ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 → O.det = 1 → ∀ f, TestF f →
      ∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matR O x)) : ℂ)) ∂P =
        ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P := fun O hO hdet f hf => by
    rw [hchar f hf, hchar _ (hf.mat hO)]
    exact hφrot O hO hdet f hf
  -- short distances
  have hB : ShortBounds P Δ (C_crit / (2 * c_S' ^ 2)) |u| :=
    { field := hP
      exp_int := fun f hf a => H.integrable_exp hP hc hf a
      proxy := fun f hf => H.logLaplace_limit_le hP hc hf
      mean := fun f hf => H.mean_le hP hc hf
      C_m_nonneg := abs_nonneg u }
  have hcmp : ∀ f, TestF f → ‖(∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P) -
      ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀‖ ≤ 2 * |u| * ∫ x, |f x| := by
    intro f hf
    obtain ⟨L, -, hL⟩ := hf.suppIn
    refine le_of_tendsto_of_tendsto ((hc f hf).sub (hc0 f hf)).norm
      ((mesh_tendsto hf.continuous hL H.R_lim).2.2.const_mul (2 * |u|))
      (Eventually.of_forall fun k => ?_)
    have := hprob (k + κ)
    have := hprob0 (k + κ)
    have hSk := seq.S_pos (k + κ)
    have hRk := hRr (k + κ)
    have hχk := (hreg (k + κ)).2.2.1
    refine (charFn_compare (hexh (k + κ)) (hexh0 (k + κ)) (I.domβ (k + κ)) hχk.le
      (hGβsum (k + κ)) (seq.R_pos _) hSk hL).trans (le_of_eq ?_)
    have hh : |seq.h (k + κ)| = |u| / seq.S (k + κ) := by
      rw [seq.h_def, abs_div, abs_of_pos hSk]
      rfl
    have hcoef : |u| / seq.S (k + κ) / seq.S (k + κ) * seq.χ (k + κ) =
        |u| * (1 / (seq.R (k + κ) : ℝ) ^ 3) := by
      rw [div_div, ← sq, (hreg (k + κ)).2.2.2.2.2]
      field_simp
    rw [hh, hcoef]
    change _ = 2 * |u| * ((1 / (seq.R (k + κ) : ℝ) ^ 3) *
      ∑ i ∈ boxQ (L * seq.R (k + κ)), |f (meshPt (seq.R (k + κ)) i)|)
    ring
  have hΔ0 : 0 < Δ := by linarith [I.Δ_mem.1]
  have hng := short_nongaussian hΦ hP₀ hB hΔ0 hcmp (cutM_testF 1) (fun x => (radCut_mem _ _ x).1)
    ⟨0, by rw [cutM_eq_one (by simp)]; exact one_pos⟩
  have hpos := short_reflected_pos hΦ hP₀ hB hΔ0 I.Δ_mem.2 hcmp bumpW_posTest bumpW_nonneg
    ⟨_, bumpW_pos⟩
  -- one constant for both parts of `(2.2)`
  have hC : 0 < max |u| C_hot := lt_max_of_lt_right hChot
  refine ⟨μ, hprob, P, hPprob, conclusions_of_limit (C_22 := max |u| C_hot) (c_22 := c_hot) hprob
    (fun k => seq.R_pos k) (fun k => (hμ k).2.1) (fun k => (hμ k).2.2.1) (fun k => (hμ k).2.2.2.1)
    hexh hC hchot (fun k hk => ⟨fun i => ((h22 k hk).1 i).trans ?_,
      fun i j hij => ((h22 k hk).2 i j hij).trans ?_⟩) ⟨c_S', C_S', hcS', hCS', hSs'⟩ I.A_pos
    (by positivity) (fun k => I.scale_mul hcS' (hSs' _).1) H hP hvan hc hrot hng hpos⟩
  · have hSk := seq.S_pos k
    have hRk := hRr k
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hSk.le)
      (by positivity)
  · have hAk := I.A_pos _ (seq.R_pos k)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hAk.le)
      (Real.exp_pos _).le

public section

/-! ### The closing theorem -/

-- The statement names four binders `k` that it does not use (in the types of
-- `freeCubeWithField`, `freeCubeModel`, `smearInf` and `smearXi`).
set_option linter.unusedVariables false in
/-- **Section 2, Theorem 2.1 (a)–(g) on smooth compactly supported tests, from cited inputs only
(closing theorem of Section 2).** For a scaling sequence `seq` in either regime, assume:
* `(C1)`: the gap of a spin mean between `+` and `-` boundary conditions is at most the gap at zero field
 (`[DSS, Thm 1.1]`), which is at most the one at `β_c` (Griffiths), and that one vanishes in the limit (`[ADS]`);
* `(C2)`: in every free cube and every external field, pair covariances lie between `0` and both
 `G_c (i - j)` and `G_β k (i - j)` (`[DSS, Cor. 1.3]`);
* `(C3)`: `G_c ≍ A`, power bounds for `A_l / A_L` with upper exponent less than `3 / 2`, the upper bounds
 on finite Gaussian sums by the square of `s_r`, and `s_l ≍ l ^ 3 √A_l`;
* `(C4)`: the critical pair-sum limit and the critical field of `[Huang, Thm 1.1]`;
* `(C5)`, thermal: the bounds of `[Hot]` for `G_β` and `χ`, the zero-field limit `P₀` in units of
 `ξ` with its short-distance limit (`[Hot, Thm 1.1]`), and the Bochner–Minlos continuity theorem;
* `(C5)`, magnetic: `[Mag, Thms 1.1 and 1.2, (1.3), (2.3)]` and the fourth cumulant from the proof
 of `[Mag, Thm 1.1]`.

Then there are bulk laws `μ k` and a limit law `P` on `(ℝ³ → ℝ) → ℝ` with:
* (0) `(J1)`, `(J6)` (display `(2.2)`), and `S ≍ s_R` for every `k`;
* (a) convergence of all joint characteristic functions and joint moments of the smears;
* (b) exponential integrability, the bound `(2.1)` by the form of `|x - y| ^ (-2 Δ)`, and the
 variance bound;
* (c) constant mean density;
* (d) invariance of `P` under time reflection and translations, and of its characteristic functional
 under proper rotations;
* (e) a test with nonzero fourth cumulant;
* (f) the OS–GNS Hilbert space, its positive self-adjoint semigroup, and the sharp gap
 `0 < m < ∞`, also attained as the supremum of the rates of centered linear smears;
* (g) `(J7)`: convergence of the bump covariances and their exponential decay with the same `m`.

**Scope.** The tests here are smooth with compact support; Schwartz tests are not treated. -/
theorem sec2_group1_closed_theorem21_from_cited_inputs_proof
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
             C_lim x ≤ C_bump * Real.exp (-m * (norm3 x - 2 * r_0)))) := by
  have common : ∀ {C_G C_A p_minus p_plus c_s C_s C_crit : ℝ}
      (_ : (∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ boxQ (n + 1)),
          gapPM (seq.β k) (seq.β_pos k).le (seq.h k) n v hv1 ≤
            gapPM (seq.β k) (seq.β_pos k).le 0 n v hv1) ∧
        (∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ boxQ (n + 1)),
          gapPM (seq.β k) (seq.β_pos k).le 0 n v hv1 ≤ gapPM seq.β_c seq.hβc.le 0 n v hv1) ∧
        ∀ v : ℤ × ℤ × ℤ, ∃ m_seq : ℕ → ℝ, Tendsto m_seq atTop (𝓝 0) ∧
          ∀ n : ℕ, v ∈ boxQ n → ∀ hv1 : v ∈ boxQ (n + 1),
            gapPM seq.β_c seq.hβc.le 0 n v hv1 ≤ 2 * m_seq n)
      (_ : (∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧ G_c (-v) = G_c v) ∧
        ∀ (k n : ℕ) (hext : ↥(boxQ n) → ℝ) (i j : ↥(boxQ n)),
          0 ≤ (cubeModel n (seq.β k) (seq.β_pos k).le hext).cov
              (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          (cubeModel n (seq.β k) (seq.β_pos k).le hext).cov
              (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1) ∧
          (cubeModel n (seq.β k) (seq.β_pos k).le hext).cov
              (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_β k (i.1 - j.1)),
      0 < C_G → 0 < C_A → 0 < p_minus → p_minus ≤ p_plus → p_plus < 3 / 2 → 0 < c_s → 0 < C_s →
      (∀ l : ℕ, 1 ≤ l → 0 < A l ∧ 0 < seq.s_scale l) →
      (∀ v : ℤ × ℤ × ℤ,
        G_c v ≤ C_G * A (max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)))) →
      (∀ l L : ℕ, 1 ≤ l → l ≤ L → A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) →
      (∀ r N : ℕ, 1 ≤ r → ∑ i ∈ boxQ N, ∑ j ∈ boxQ N,
        Real.exp (-((((i.1 : ℝ) ^ 2 + (i.2.1 : ℝ) ^ 2 + (i.2.2 : ℝ) ^ 2) +
          ((j.1 : ℝ) ^ 2 + (j.2.1 : ℝ) ^ 2 + (j.2.2 : ℝ) ^ 2)) / (r : ℝ) ^ 2)) * G_c (i - j) ≤
          seq.s_scale r ^ 2) →
      (∀ l : ℕ, 1 ≤ l → c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
        seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l)) →
      0 ≤ C_crit →
      (∀ g : (ℝ × ℝ × ℝ) → ℝ, TestF g → (∀ x, 0 ≤ g x) → ∀ L : ℕ, SuppIn L g →
        Tendsto (fun k => (1 / seq.s_scale (seq.R k) ^ 2) * ∑ i ∈ boxQ (L * seq.R k),
          ∑ j ∈ boxQ (L * seq.R k),
            g (meshPt (seq.R k) i) * g (meshPt (seq.R k) j) * G_c (i - j))
          atTop (𝓝 (C_crit * formR Δ g g))) →
      CommonInputs seq Δ G_c G_β A C_G C_A p_plus c_s C_s C_crit := by
    intro C_G C_A p_minus p_plus c_s C_s C_crit hC1 hC2 hCG hCA hpm hpmp hpp hcs hCs hpos hGA hratio
      hgauss hs hCcrit hcrit
    exact
      { Δ_mem := hΔ
        gap_field := hC1.1
        gap_temp := hC1.2.1
        gap_crit := hC1.2.2
        G_props := hC2.1
        dom := fun k n hext i j => ⟨(hC2.2 k n hext i j).1, (hC2.2 k n hext i j).2.1⟩
        domβ := fun k n hext i j => ⟨(hC2.2 k n hext i j).1, (hC2.2 k n hext i j).2.2⟩
        C_G_pos := hCG
        C_A_pos := hCA
        p_pos := hpm.trans_le hpmp
        p_lt := hpp
        c_s_pos := hcs
        C_s_pos := hCs
        A_pos := fun l hl => (hpos l hl).1
        s_pos := fun l hl => (hpos l hl).2
        G_upper := hGA
        A_ratio := hratio
        gauss := hgauss
        s_scale := hs
        C_crit_nonneg := hCcrit
        crit := hcrit }
  intro cubePts cubeFaces freeCubeGen freeCubeWithField freeCubeModel lift pmDiff eucDist sqNorm
    norm3 IsTest IsPosTest refl3 trans3 matApply ϑ transΩ τ K_cont I_cont pt ptReal smearInf
    hC1 hC2 hC3 hC4
  obtain ⟨_, C_G, _, C_A, p_minus, p_plus, c_s, C_s, _, hCG, _, hCA, hpm, hpmp, hpp, hcs, hCs,
    hpos, hGA, hratio, hgauss, hs⟩ := hC3
  obtain ⟨C_crit, c_Φ, PΦ, hPΦ, hCcrit, hcΦ, hcrit, hΦ1, hΦ2, hΦ4, hreg⟩ := hC4
  have I := common hC1 hC2 hCG hCA hpm hpmp hpp hcs hCs hpos (fun v => (hGA v).2)
    (fun l L h1 h2 => (hratio l L h1 h2).2) hgauss hs hCcrit hcrit
  clear common
  cases reg with
  | thermal u =>
    obtain ⟨⟨c_χ, C_χ, C_hot, c_hot, k₂, h1, h2, h3, h4, h5, h6⟩,
      ⟨P₀, hP₀, c_sd, hsd, hlin, hrot, hxi, hshort⟩, hminlos⟩ := hreg
    exact closing_thermal I h1 h2 h3 h4 h5 h6 ⟨hPΦ, hcΦ, hsd, hΦ1, hΦ2, hΦ4, hshort⟩ ⟨hP₀, hlin⟩
      hrot hxi hminlos
  | magnetic u hu => exact closing_magnetic I hreg

end

end IsingStableParticles.Proofs
