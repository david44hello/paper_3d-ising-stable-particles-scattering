-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# (Section 5.2, Step 7 and Section 5.4, Step 13)

1. **Step 7.** A joint spectrum in the closed forward cone that is boost invariant and has energy
 gap `m` lies above the mass hyperboloid of mass `m`. Rotate the momentum onto the boost axis.
 A null point can be boosted to arbitrarily small energy, which contradicts the gap; a timelike
 point can be boosted to rest, where its energy is its mass.
2. **Step 13.** The relativistic velocity map is a homeomorphism onto the open unit disk. The set
 of coincident velocities is null: fix all momenta except the `i`-th, and the slice is at most
 one point. Density: indicators of finite-measure sets are approximated, off the null closed
 coincidence set, by finite unions of open product boxes with pairwise disjoint velocity images.
 Inclusion-exclusion writes those as linear combinations of box indicators, and each box
 indicator is approximated by a product of smooth bump functions.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Step 7: the mass gap from Lorentz invariance and the energy gap -/

section StepSeven

/-- If every boost along the momentum axis keeps the energy at least `m`, then the invariant mass
is at least `m`. -/
private lemma sq_le_of_forall_boost {m E r : ℝ} (hm : 0 < m) (hr : 0 ≤ r) (hrE : r ≤ E)
    (hboost : ∀ η : ℝ, m ≤ Real.cosh η * E + Real.sinh η * r) :
    m ^ 2 ≤ E ^ 2 - r ^ 2 := by
  rcases hrE.eq_or_lt with heq | hlt
  · -- null point: boost the energy down to `m / 2`
    exfalso
    subst heq
    have hrpos : 0 < r := by
      have h0 := hboost 0
      rw [Real.cosh_zero, Real.sinh_zero] at h0
      linarith
    have hη := hboost (Real.log (m / (2 * r)))
    have hexp : Real.cosh (Real.log (m / (2 * r))) * r + Real.sinh (Real.log (m / (2 * r))) * r
        = m / 2 := by
      rw [← add_mul, Real.cosh_add_sinh, Real.exp_log (by positivity)]
      field_simp
    linarith
  · -- timelike point: boost to rest
    have hpos : 0 < E ^ 2 - r ^ 2 := by nlinarith
    set mass : ℝ := Real.sqrt (E ^ 2 - r ^ 2) with hmass
    have hmass_pos : 0 < mass := Real.sqrt_pos.mpr hpos
    have hmass_sq : mass ^ 2 = E ^ 2 - r ^ 2 := Real.sq_sqrt hpos.le
    have hE : 0 < E := hr.trans_lt hlt
    have hη := hboost (Real.arsinh (-r / mass))
    have hcosh : Real.cosh (Real.arsinh (-r / mass)) = E / mass := by
      rw [Real.cosh_arsinh]
      have hsq : 1 + (-r / mass) ^ 2 = (E / mass) ^ 2 := by
        field_simp
        linarith
      rw [hsq, Real.sqrt_sq (by positivity)]
    rw [hcosh, Real.sinh_arsinh] at hη
    have hrest : E / mass * E + -r / mass * r = mass := by
      field_simp
      linarith
    rw [hrest] at hη
    rw [← hmass_sq]
    exact pow_le_pow_left₀ hm.le hη 2

/-- Some rotation puts the planar momentum on the positive first axis. -/
private lemma exists_angle (p₁ p₂ : ℝ) :
    ∃ θ : ℝ, Real.cos θ * p₁ + Real.sin θ * p₂ = Real.sqrt (p₁ ^ 2 + p₂ ^ 2) := by
  set zz : ℂ := ⟨p₁, p₂⟩ with hzz
  have hnorm : ‖zz‖ = Real.sqrt (p₁ ^ 2 + p₂ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    ring
  have hre : ‖zz‖ * Real.cos zz.arg = p₁ := Complex.norm_mul_cos_arg zz
  have him : ‖zz‖ * Real.sin zz.arg = p₂ := Complex.norm_mul_sin_arg zz
  refine ⟨zz.arg, ?_⟩
  rw [← hnorm]
  calc Real.cos zz.arg * p₁ + Real.sin zz.arg * p₂
      = Real.cos zz.arg * (‖zz‖ * Real.cos zz.arg)
        + Real.sin zz.arg * (‖zz‖ * Real.sin zz.arg) := by rw [hre, him]
    _ = ‖zz‖ * (Real.sin zz.arg ^ 2 + Real.cos zz.arg ^ 2) := by ring
    _ = ‖zz‖ := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- **Section 5.2, Step 7 (Mass `≥ m` off the vacuum and `inf spec M = m`).**
For a nonvacuum energy-momentum joint spectrum `S ⊆ ℝ × ℝ × ℝ` (written `(E, p₁, p₂)`) lying in
the closed forward light cone `E ≥ √(p₁² + p₂²)`, invariant under `(1, 2)` Lorentz boosts in every
spatial direction, with spectral energy gap `m > 0` (`∀ q ∈ S, m ≤ q.1`) and `inf {q.1 | q ∈ S} = m`:
1. Every point `(E, p₁, p₂) ∈ S` satisfies `E² - (p₁² + p₂²) ≥ m²` (timelike points boosted to
 rest, nonzero null points boosted to arbitrarily small positive energy);
2. The mass spectrum `{√(q.1² - q.2.1² - q.2.2²) | q ∈ S}` lies in `[m, ∞)` and has infimum `m`. -/
theorem sec5_step7_mass_lower_edge_from_lorentz_and_gap_proof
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
    sInf (massOf '' S) = m := by
  intro lorentzBoost massOf hne hcone hgap hinf hinv
  have hsq : ∀ q ∈ S, m ^ 2 ≤ q.1 ^ 2 - (q.2.1 ^ 2 + q.2.2 ^ 2) := by
    intro q hq
    obtain ⟨θ, hθ⟩ := exists_angle q.2.1 q.2.2
    have hkey := sq_le_of_forall_boost (r := Real.sqrt (q.2.1 ^ 2 + q.2.2 ^ 2)) hm
      (Real.sqrt_nonneg _) (hcone q hq) (fun η => by
        have hmem := hgap _ (hinv θ η q hq)
        have hval : (lorentzBoost θ η q).1
            = Real.cosh η * q.1 + Real.sinh η * (Real.cos θ * q.2.1 + Real.sin θ * q.2.2) := rfl
        rw [hval, hθ] at hmem
        exact hmem)
    rwa [Real.sq_sqrt (by positivity)] at hkey
  have hle : ∀ q ∈ S, m ≤ massOf q := fun q hq => Real.le_sqrt_of_sq_le (hsq q hq)
  have hmassE : ∀ q ∈ S, massOf q ≤ q.1 := by
    intro q hq
    have hq1 : 0 ≤ q.1 := hm.le.trans (hgap q hq)
    refine Real.sqrt_le_iff.mpr ⟨hq1, ?_⟩
    nlinarith [sq_nonneg q.2.1, sq_nonneg q.2.2]
  have hlt : ∀ ε : ℝ, 0 < ε → ∃ q ∈ S, massOf q < m + ε := by
    intro ε hε
    obtain ⟨q, hq, hqlt⟩ := hinf ε hε
    exact ⟨q, hq, (hmassE q hq).trans_lt hqlt⟩
  refine ⟨hsq, hle, hlt, ?_⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (hne.image massOf) ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact hle q hq
  · intro ww hww
    obtain ⟨q, hq, hqlt⟩ := hlt (ww - m) (by linarith)
    exact ⟨massOf q, ⟨q, hq, rfl⟩, by linarith⟩

end StepSeven

/-! ### Step 13, clause 1: the velocity map -/

section VelocityMap

/-- The relativistic velocity `p / √(lam² + |p|²)`. -/
private noncomputable def velMap (lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2), p.2 / Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2))

/-- The inverse velocity map `(lam / √(1 - |u|²)) u`. -/
private noncomputable def invVelMap (lam : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (lam / Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2)) * u.1, lam / Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2)) * u.2)

private lemma energy_pos {lam : ℝ} (hlam : 0 < lam) (p : ℝ × ℝ) :
    0 < lam ^ 2 + p.1 ^ 2 + p.2 ^ 2 := by positivity

/-- `1 - |v|² = lam² / ω²`. -/
private lemma one_sub_velMap_sq {lam : ℝ} (hlam : 0 < lam) (p : ℝ × ℝ) :
    1 - ((velMap lam p).1 ^ 2 + (velMap lam p).2 ^ 2)
      = (lam / Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by
  have hpos := energy_pos hlam p
  have hω : 0 < Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq := Real.sq_sqrt hpos.le
  simp only [velMap, div_pow, hsq]
  field_simp
  ring

private lemma velMap_sq_lt_one {lam : ℝ} (hlam : 0 < lam) (p : ℝ × ℝ) :
    (velMap lam p).1 ^ 2 + (velMap lam p).2 ^ 2 < 1 := by
  have hω : 0 < Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.mpr (energy_pos hlam p)
  have hpos : 0 < (lam / Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by positivity
  linarith [one_sub_velMap_sq hlam p]

private lemma invVelMap_velMap {lam : ℝ} (hlam : 0 < lam) (p : ℝ × ℝ) :
    invVelMap lam (velMap lam p) = p := by
  have hω : 0 < Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.mpr (energy_pos hlam p)
  have hscale : lam / Real.sqrt (1 - ((velMap lam p).1 ^ 2 + (velMap lam p).2 ^ 2))
      = Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2) := by
    rw [one_sub_velMap_sq hlam p, Real.sqrt_sq (by positivity)]
    field_simp
  unfold invVelMap
  rw [hscale]
  refine Prod.ext ?_ ?_
  · exact mul_div_cancel₀ _ hω.ne'
  · exact mul_div_cancel₀ _ hω.ne'

private lemma velMap_invVelMap {lam : ℝ} (hlam : 0 < lam) (u : ℝ × ℝ)
    (hu : u.1 ^ 2 + u.2 ^ 2 < 1) : velMap lam (invVelMap lam u) = u := by
  have hD : 0 < 1 - (u.1 ^ 2 + u.2 ^ 2) := by linarith
  set root : ℝ := Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2)) with hroot
  have hroot_pos : 0 < root := Real.sqrt_pos.mpr hD
  have hroot_sq : root ^ 2 = 1 - (u.1 ^ 2 + u.2 ^ 2) := Real.sq_sqrt hD.le
  have hs : 0 < lam / root := by positivity
  have henergy : Real.sqrt (lam ^ 2 + (lam / root * u.1) ^ 2 + (lam / root * u.2) ^ 2)
      = lam / root := by
    have hsq : lam ^ 2 + (lam / root * u.1) ^ 2 + (lam / root * u.2) ^ 2 = (lam / root) ^ 2 := by
      field_simp
      linarith
    rw [hsq, Real.sqrt_sq hs.le]
  unfold velMap invVelMap
  simp only [← hroot, henergy]
  refine Prod.ext ?_ ?_
  · exact mul_div_cancel_left₀ _ hs.ne'
  · exact mul_div_cancel_left₀ _ hs.ne'

private lemma continuous_velMap {lam : ℝ} (hlam : 0 < lam) : Continuous (velMap lam) := by
  have hω : ∀ p : ℝ × ℝ, Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2) ≠ 0 :=
    fun p => (Real.sqrt_pos.mpr (energy_pos hlam p)).ne'
  unfold velMap
  exact (Continuous.div (by fun_prop) (by fun_prop) hω).prodMk
    (Continuous.div (by fun_prop) (by fun_prop) hω)

private lemma continuousOn_invVelMap (lam : ℝ) :
    ContinuousOn (invVelMap lam) {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 < 1} := by
  have hroot : ∀ u ∈ {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 < 1},
      Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2)) ≠ 0 := by
    intro u hu
    have hu' : u.1 ^ 2 + u.2 ^ 2 < 1 := hu
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have hscale : ContinuousOn (fun u : ℝ × ℝ => lam / Real.sqrt (1 - (u.1 ^ 2 + u.2 ^ 2)))
      {u : ℝ × ℝ | u.1 ^ 2 + u.2 ^ 2 < 1} :=
    ContinuousOn.div (by fun_prop) (by fun_prop) hroot
  unfold invVelMap
  exact (hscale.mul (by fun_prop)).prodMk (hscale.mul (by fun_prop))

private lemma injective_velMap {lam : ℝ} (hlam : 0 < lam) : Function.Injective (velMap lam) :=
  Function.LeftInverse.injective (invVelMap_velMap hlam)

end VelocityMap

/-! ### Step 13, clause 2: coincident velocities are null -/

section Coincidence

variable {r : ℕ}

/-- Two different coordinates with injective continuous maps agree only on a null set. -/
private lemma volume_pair_coincidence (vel : Fin r → ℝ × ℝ → ℝ × ℝ)
    (hcont : ∀ i, Continuous (vel i)) (hinj : ∀ i, Function.Injective (vel i))
    (i j : Fin r) (hij : i ≠ j) :
    MeasureTheory.volume {p : Fin r → ℝ × ℝ | vel i (p i) = vel j (p j)} = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by have := i.pos; omega⟩
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  set graph : Set ((ℝ × ℝ) × (Fin n → ℝ × ℝ)) :=
    {z | vel i z.1 = vel (i.succAbove k) (z.2 k)} with hgraph
  have hclosed : IsClosed graph :=
    isClosed_eq ((hcont i).comp continuous_fst)
      ((hcont _).comp ((continuous_apply k).comp continuous_snd))
  have hnull : MeasureTheory.volume graph = 0 := by
    rw [MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.Measure.prod_apply_symm hclosed.measurableSet]
    have hslice : ∀ y : Fin n → ℝ × ℝ,
        MeasureTheory.volume ((fun x : ℝ × ℝ => (x, y)) ⁻¹' graph) = 0 := by
      intro y
      have : MeasureTheory.NullSingletonClass
          (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) := by
        rw [MeasureTheory.Measure.volume_eq_prod]
        infer_instance
      refine Set.Subsingleton.measure_zero (fun x hx x' hx' => hinj i ?_) _
      have hx1 : vel i x = vel (i.succAbove k) (y k) := hx
      have hx2 : vel i x' = vel (i.succAbove k) (y k) := hx'
      rw [hx1, hx2]
    simp only [hslice, MeasureTheory.lintegral_zero]
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × ℝ) i
  have hpre := hmp.measure_preimage hclosed.measurableSet.nullMeasurableSet
  rw [hnull] at hpre
  exact hpre

/-- The full coincidence set is null. -/
private lemma volume_coincidence (vel : Fin r → ℝ × ℝ → ℝ × ℝ)
    (hcont : ∀ i, Continuous (vel i)) (hinj : ∀ i, Function.Injective (vel i)) :
    MeasureTheory.volume
      {p : Fin r → ℝ × ℝ | ∃ i j : Fin r, i ≠ j ∧ vel i (p i) = vel j (p j)} = 0 := by
  have hsub : {p : Fin r → ℝ × ℝ | ∃ i j : Fin r, i ≠ j ∧ vel i (p i) = vel j (p j)}
      ⊆ ⋃ i : Fin r, ⋃ j : Fin r, ⋃ _ : i ≠ j,
        {p : Fin r → ℝ × ℝ | vel i (p i) = vel j (p j)} := by
    rintro p ⟨i, j, hij, hp⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hij, hp⟩⟩⟩
  refine MeasureTheory.measure_mono_null hsub ?_
  refine MeasureTheory.measure_iUnion_null fun i => MeasureTheory.measure_iUnion_null fun j =>
    MeasureTheory.measure_iUnion_null fun hij => ?_
  exact volume_pair_coincidence vel hcont hinj i j hij

/-- The coincidence set is closed. -/
private lemma isClosed_coincidence (vel : Fin r → ℝ × ℝ → ℝ × ℝ)
    (hcont : ∀ i, Continuous (vel i)) :
    IsClosed {p : Fin r → ℝ × ℝ | ∃ i j : Fin r, i ≠ j ∧ vel i (p i) = vel j (p j)} := by
  have heq : {p : Fin r → ℝ × ℝ | ∃ i j : Fin r, i ≠ j ∧ vel i (p i) = vel j (p j)}
      = ⋃ i : Fin r, ⋃ j : Fin r, {p : Fin r → ℝ × ℝ | i ≠ j ∧ vel i (p i) = vel j (p j)} := by
    ext p
    simp only [Set.mem_iUnion]
    exact Iff.rfl
  rw [heq]
  refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
  exact isClosed_const.and (isClosed_eq ((hcont i).comp (continuous_apply i))
    ((hcont j).comp (continuous_apply j)))

end Coincidence

/-! ### Step 13, clause 3: density of disjoint-velocity product tensors -/

section Density

variable {r : ℕ}

/-- Elementary product tensors with smooth compactly supported factors whose velocity supports are
pairwise disjoint. -/
private def tensorSet (vel : Fin r → ℝ × ℝ → ℝ × ℝ) : Set ((Fin r → ℝ × ℝ) → ℂ) :=
  {g | ∃ f : Fin r → (ℝ × ℝ) → ℂ,
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i) ∧ HasCompactSupport (f i)) ∧
    (∀ i j, i ≠ j → Disjoint (vel i '' tsupport (f i)) (vel j '' tsupport (f j))) ∧
    g = fun p => ∏ i : Fin r, f i (p i)}

/-- Functions approximable in `L²` by linear combinations of admissible product tensors. -/
private def Approx (vel : Fin r → ℝ × ℝ → ℝ × ℝ) (h : (Fin r → ℝ × ℝ) → ℂ) : Prop :=
  ∀ δ : ENNReal, δ ≠ 0 → ∃ g ∈ Submodule.span ℂ (tensorSet vel),
    MeasureTheory.eLpNorm (g - h) 2 MeasureTheory.volume ≤ δ

/-- Open bounded product boxes with pairwise disjoint velocity images. -/
private def boxSet (vel : Fin r → ℝ × ℝ → ℝ × ℝ) : Set (Set (Fin r → ℝ × ℝ)) :=
  {B | ∃ U : Fin r → Set (ℝ × ℝ), (∀ i, IsOpen (U i) ∧ Bornology.IsBounded (U i)) ∧
    (∀ i j, i ≠ j → Disjoint (vel i '' U i) (vel j '' U j)) ∧ B = Set.univ.pi U}

private lemma approx_add {vel : Fin r → ℝ × ℝ → ℝ × ℝ} {h₁ h₂ : (Fin r → ℝ × ℝ) → ℂ}
    (H₁ : Approx vel h₁) (H₂ : Approx vel h₂) : Approx vel (h₁ + h₂) := by
  intro δ hδ
  have hhalf : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
  obtain ⟨g₁, hg₁, hle₁⟩ := H₁ _ hhalf
  obtain ⟨g₂, hg₂, hle₂⟩ := H₂ _ hhalf
  refine ⟨g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, ?_⟩
  have hsplit : g₁ + g₂ - (h₁ + h₂) = (g₁ - h₁) + (g₂ - h₂) := by abel
  rw [hsplit]
  calc _ ≤ _ := MeasureTheory.eLpNorm_add_le one_le_two
    _ ≤ δ / 2 + δ / 2 := add_le_add hle₁ hle₂
    _ = δ := ENNReal.add_halves δ

private lemma approx_smul {vel : Fin r → ℝ × ℝ → ℝ × ℝ} {h : (Fin r → ℝ × ℝ) → ℂ}
    (H : Approx vel h) (cc : ℂ) : Approx vel (cc • h) := by
  intro δ hδ
  obtain ⟨g, hg, hle⟩ := H (δ / ‖cc‖ₑ) (ENNReal.div_ne_zero.mpr ⟨hδ, enorm_ne_top⟩)
  refine ⟨cc • g, Submodule.smul_mem _ cc hg, ?_⟩
  rw [← smul_sub]
  calc _ ≤ _ := MeasureTheory.eLpNorm_const_smul_le
    _ ≤ ‖cc‖ₑ * (δ / ‖cc‖ₑ) := by gcongr
    _ ≤ δ := ENNReal.mul_div_le

private lemma approx_of_near {vel : Fin r → ℝ × ℝ → ℝ × ℝ} {h : (Fin r → ℝ × ℝ) → ℂ}
    (H : ∀ δ : ENNReal, δ ≠ 0 → ∃ h', Approx vel h' ∧
      MeasureTheory.eLpNorm (h' - h) 2 MeasureTheory.volume ≤ δ) : Approx vel h := by
  intro δ hδ
  have hhalf : δ / 2 ≠ 0 := (ENNReal.half_pos hδ).ne'
  obtain ⟨h', Hh', hle'⟩ := H _ hhalf
  obtain ⟨g, hg, hle⟩ := Hh' _ hhalf
  refine ⟨g, hg, ?_⟩
  have hsplit : g - h = (g - h') + (h' - h) := by abel
  rw [hsplit]
  calc _ ≤ _ := MeasureTheory.eLpNorm_add_le one_le_two
    _ ≤ δ / 2 + δ / 2 := add_le_add hle hle'
    _ = δ := ENNReal.add_halves δ

/-- A function bounded by one that vanishes off a set of measure at most `δ²` has `L²` size at
most `δ`. -/
private lemma eLpNorm_le_of_small_set {h : (Fin r → ℝ × ℝ) → ℂ} {bad : Set (Fin r → ℝ × ℝ)}
    {δ : ENNReal} (hmeas : MeasureTheory.AEStronglyMeasurable h MeasureTheory.volume)
    (hbad : MeasurableSet bad) (hbound : ∀ x, ‖h x‖ ≤ 1) (hoff : ∀ x, x ∉ bad → h x = 0)
    (hsize : MeasureTheory.volume bad ≤ δ ^ 2) :
    MeasureTheory.eLpNorm h 2 MeasureTheory.volume ≤ δ := by
  calc MeasureTheory.eLpNorm h 2 MeasureTheory.volume
      ≤ MeasureTheory.eLpNorm (bad.indicator fun _ => (1 : ℝ)) 2 MeasureTheory.volume := by
        refine MeasureTheory.eLpNorm_mono_real hmeas fun x => ?_
        by_cases hx : x ∈ bad
        · rw [Set.indicator_of_mem hx]
          exact hbound x
        · rw [Set.indicator_of_notMem hx, hoff x hx, norm_zero]
    _ ≤ ‖(1 : ℝ)‖ₑ * MeasureTheory.volume bad ^ (1 / (2 : ENNReal).toReal) :=
        MeasureTheory.eLpNorm_indicator_const_le _ _ hbad.nullMeasurableSet
    _ = MeasureTheory.volume bad ^ (1 / 2 : ℝ) := by simp
    _ ≤ (δ ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hsize (by norm_num)
    _ = δ := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- A smooth cutoff equal to one on a compact set and compactly supported in an open set. -/
private lemma exists_cutoff {U compactPart : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hK : IsCompact compactPart) (hKU : compactPart ⊆ U) :
    ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ x ∈ compactPart, f x = 1) ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞))
    (modelWithCornersSelf ℝ (ℝ × ℝ)) (s := (interior L)ᶜ) (t := compactPart)
    isOpen_interior.isClosed_compl hK.isClosed
    (Set.disjoint_left.mpr fun x hx hxK => hx (hKL hxK))
  have hsupp : Function.support f ⊆ L := by
    intro x hx
    by_contra hxL
    exact hx (hf0 fun hxint => hxL (interior_subset hxint))
  have htsupp : tsupport f ⊆ L := closure_minimal hsupp hL.isClosed
  exact ⟨f, f.contMDiff.contDiff, hL.of_isClosed_subset (isClosed_tsupport f) htsupp,
    htsupp.trans hLU, fun x hx => hf1 hx, hf01⟩

/-- Indicators of admissible boxes are approximable. -/
private lemma approx_box {vel : Fin r → ℝ × ℝ → ℝ × ℝ} {B : Set (Fin r → ℝ × ℝ)}
    (hB : B ∈ boxSet vel) : Approx vel (B.indicator fun _ => 1) := by
  obtain ⟨U, hU, hdisj, rfl⟩ := hB
  intro δ hδ
  have hopen : IsOpen (Set.univ.pi U) := isOpen_set_pi Set.finite_univ fun i _ => (hU i).1
  have hfin : MeasureTheory.volume (Set.univ.pi U) ≠ ⊤ :=
    (Bornology.IsBounded.pi fun i => (hU i).2).measure_lt_top.ne
  obtain ⟨core, hcoreB, hcore, hsmall⟩ :=
    hopen.measurableSet.exists_isCompact_sdiff_lt hfin (pow_ne_zero 2 hδ)
  have hcut : ∀ i : Fin r, ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ U i ∧ (∀ x ∈ (fun p : Fin r → ℝ × ℝ => p i) '' core, f x = 1) ∧
      ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    refine exists_cutoff (hU i).1 (hcore.image (continuous_apply i)) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hcoreB hp i (Set.mem_univ i)
  choose f hsmooth hcompact hsuppU hone hrange using hcut
  have htsupp : ∀ i, tsupport (fun x => (f i x : ℂ)) ⊆ tsupport (f i) := fun i =>
    closure_mono fun x hx hx0 => hx (by simp only [hx0, Complex.ofReal_zero])
  have hprod_cont : Continuous fun p : Fin r → ℝ × ℝ => ∏ i : Fin r, ((f i (p i) : ℝ) : ℂ) :=
    continuous_finsetProd _ fun i _ => Complex.continuous_ofReal.comp
      ((hsmooth i).continuous.comp (continuous_apply i))
  refine ⟨fun p => ∏ i : Fin r, ((f i (p i) : ℝ) : ℂ), Submodule.subset_span
    ⟨fun i x => (f i x : ℂ), fun i => ⟨?_, ?_⟩, fun i j hij => ?_, rfl⟩, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (hsmooth i)
  · exact (hcompact i).of_isClosed_subset (isClosed_tsupport _) (htsupp i)
  · exact (hdisj i j hij).mono (Set.image_mono ((htsupp i).trans (hsuppU i)))
      (Set.image_mono ((htsupp j).trans (hsuppU j)))
  · refine eLpNorm_le_of_small_set (bad := Set.univ.pi U \ core) ?_
      (hopen.measurableSet.diff hcore.measurableSet) ?_ ?_ hsmall.le
    · exact hprod_cont.aestronglyMeasurable.sub
        (MeasureTheory.aestronglyMeasurable_const.indicator hopen.measurableSet)
    · intro p
      have h0 : 0 ≤ ∏ i : Fin r, f i (p i) := Finset.prod_nonneg fun i _ => (hrange i (p i)).1
      have h1 : ∏ i : Fin r, f i (p i) ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ => (hrange i (p i)).1) fun i _ => (hrange i (p i)).2
      by_cases hp : p ∈ Set.univ.pi U
      · rw [Pi.sub_apply, Set.indicator_of_mem hp, ← Complex.ofReal_prod, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      · rw [Pi.sub_apply, Set.indicator_of_notMem hp, ← Complex.ofReal_prod, sub_zero,
          Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
    · intro p hp
      by_cases hpU : p ∈ Set.univ.pi U
      · have hpcore : p ∈ core := by
          by_contra hpc
          exact hp ⟨hpU, hpc⟩
        have hval : ∏ i : Fin r, ((f i (p i) : ℝ) : ℂ) = 1 := by
          refine Finset.prod_eq_one fun i _ => ?_
          rw [hone i (p i) ⟨p, hpcore, rfl⟩, Complex.ofReal_one]
        rw [Pi.sub_apply, Set.indicator_of_mem hpU, hval, sub_self]
      · obtain ⟨i, hi⟩ : ∃ i, p i ∉ U i := by
          by_contra hall
          push Not at hall
          exact hpU fun i _ => hall i
        have hzero : f i (p i) = 0 := by
          by_contra hne
          exact hi (hsuppU i (subset_tsupport (f i) hne))
        have hval : ∏ i : Fin r, ((f i (p i) : ℝ) : ℂ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hzero, Complex.ofReal_zero])
        rw [Pi.sub_apply, Set.indicator_of_notMem hpU, hval, sub_self]

private lemma boxSet_inter {vel : Fin r → ℝ × ℝ → ℝ × ℝ} {B₁ B₂ : Set (Fin r → ℝ × ℝ)}
    (h₁ : B₁ ∈ boxSet vel) (h₂ : B₂ ∈ boxSet vel) : B₁ ∩ B₂ ∈ boxSet vel := by
  obtain ⟨U₁, hU₁, hdisj₁, rfl⟩ := h₁
  obtain ⟨U₂, hU₂, -, rfl⟩ := h₂
  refine ⟨fun i => U₁ i ∩ U₂ i, fun i => ⟨(hU₁ i).1.inter (hU₂ i).1,
    (hU₁ i).2.subset Set.inter_subset_left⟩, fun i j hij => ?_, Set.pi_inter_distrib.symm⟩
  exact (hdisj₁ i j hij).mono (Set.image_mono Set.inter_subset_left)
    (Set.image_mono Set.inter_subset_left)

private lemma isOpen_of_mem_boxSet {vel : Fin r → ℝ × ℝ → ℝ × ℝ} {B : Set (Fin r → ℝ × ℝ)}
    (hB : B ∈ boxSet vel) : IsOpen B := by
  obtain ⟨U, hU, -, rfl⟩ := hB
  exact isOpen_set_pi Set.finite_univ fun i _ => (hU i).1

/-- Indicators of finite unions of admissible boxes are approximable (inclusion-exclusion). -/
private lemma approx_iUnion_box {vel : Fin r → ℝ × ℝ → ℝ × ℝ} {ι : Type*} (tt : Finset ι) :
    ∀ B : ι → Set (Fin r → ℝ × ℝ), (∀ i ∈ tt, B i ∈ boxSet vel) →
      Approx vel ((⋃ i ∈ tt, B i).indicator fun _ => 1) := by
  classical
  induction tt using Finset.induction_on with
  | empty =>
    intro B _ δ _
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    simp
  | insert a tt _ ih =>
    intro B hB
    have ha : B a ∈ boxSet vel := hB a (Finset.mem_insert_self a tt)
    have hrest : ∀ i ∈ tt, B i ∈ boxSet vel := fun i hi => hB i (Finset.mem_insert_of_mem hi)
    have hH := approx_add (approx_add (approx_box ha) (ih B hrest))
      (approx_smul (ih (fun i => B a ∩ B i) fun i hi => boxSet_inter ha (hrest i hi)) (-1))
    have hinter : (⋃ i ∈ tt, B a ∩ B i) = B a ∩ ⋃ i ∈ tt, B i := by
      simp only [Set.inter_iUnion]
    have hident : ((⋃ i ∈ insert a tt, B i).indicator fun _ => (1 : ℂ))
        = (B a).indicator (fun _ => 1) + (⋃ i ∈ tt, B i).indicator (fun _ => 1)
          + (-1 : ℂ) • (⋃ i ∈ tt, B a ∩ B i).indicator (fun _ => 1) := by
      rw [hinter, Finset.set_biUnion_insert, ← Set.indicator_union_add_inter, neg_one_smul]
      abel
    rw [hident]
    exact hH

/-- Every point of an open set off the coincidence set has an admissible box around it inside the
open set. -/
private lemma exists_box {vel : Fin r → ℝ × ℝ → ℝ × ℝ} (hcont : ∀ i, Continuous (vel i))
    {V : Set (Fin r → ℝ × ℝ)} (hV : IsOpen V)
    (hoff : ∀ p ∈ V, ∀ i j : Fin r, i ≠ j → vel i (p i) ≠ vel j (p j)) (x : Fin r → ℝ × ℝ)
    (hx : x ∈ V) : ∃ B ∈ boxSet vel, x ∈ B ∧ B ⊆ V := by
  obtain ⟨O, hO, hOdisj⟩ := (Set.finite_range fun i => vel i (x i)).t2_separation
  obtain ⟨W, hW, hWV⟩ := isOpen_pi_iff'.mp hV x hx
  refine ⟨Set.univ.pi fun i => (vel i ⁻¹' O (vel i (x i)) ∩ Metric.ball (x i) 1) ∩ W i,
    ⟨_, fun i => ⟨?_, ?_⟩, fun i j hij => ?_, rfl⟩, fun i _ => ?_, ?_⟩
  · exact (((hO _).2.preimage (hcont i)).inter Metric.isOpen_ball).inter (hW i).1
  · exact Metric.isBounded_ball.subset
      (Set.inter_subset_left.trans Set.inter_subset_right)
  · refine (hOdisj ⟨i, rfl⟩ ⟨j, rfl⟩ (hoff x hx i j hij)).mono ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hy.1.1
    · rintro _ ⟨y, hy, rfl⟩
      exact hy.1.1
  · exact ⟨⟨(hO _).1, Metric.mem_ball_self one_pos⟩, (hW i).2⟩
  · exact (Set.pi_mono fun i _ => Set.inter_subset_right).trans hWV

/-- Indicators of finite-measure sets are approximable. -/
private lemma approx_indicator {vel : Fin r → ℝ × ℝ → ℝ × ℝ} (hcont : ∀ i, Continuous (vel i))
    (hinj : ∀ i, Function.Injective (vel i)) {s : Set (Fin r → ℝ × ℝ)} (hs : MeasurableSet s)
    (hfin : MeasureTheory.volume s < ⊤) : Approx vel (s.indicator fun _ => 1) := by
  set coinc : Set (Fin r → ℝ × ℝ) :=
    {p | ∃ i j : Fin r, i ≠ j ∧ vel i (p i) = vel j (p j)} with hcoinc
  have hnull : MeasureTheory.volume coinc = 0 := volume_coincidence vel hcont hinj
  have hclosed : IsClosed coinc := isClosed_coincidence vel hcont
  refine approx_of_near fun δ hδ => ?_
  have hη : δ ^ 2 / 2 ≠ 0 := (ENNReal.half_pos (pow_ne_zero 2 hδ)).ne'
  have hs' : MeasurableSet (s \ coinc) := hs.diff hclosed.measurableSet
  have hfin' : MeasureTheory.volume (s \ coinc) ≠ ⊤ :=
    MeasureTheory.measure_ne_top_of_subset Set.sdiff_subset hfin.ne
  obtain ⟨core, hcore_sub, hcore, hinner⟩ := hs'.exists_isCompact_sdiff_lt hfin' hη
  obtain ⟨outer, hcore_outer, houter, -, houter_small⟩ :=
    hcore.measurableSet.exists_isOpen_sdiff_lt (μ := MeasureTheory.volume)
      hcore.measure_lt_top.ne hη
  have hV : IsOpen (outer ∩ coincᶜ) := houter.inter hclosed.isOpen_compl
  have hboxes := exists_box hcont hV fun p hp i j hij heq => hp.2 ⟨i, j, hij, heq⟩
  choose! B hBbox hBmem hBsub using hboxes
  have hcoreV : core ⊆ outer ∩ coincᶜ := fun p hp => ⟨hcore_outer hp, (hcore_sub hp).2⟩
  obtain ⟨tt, htt, hcover⟩ := hcore.elim_nhds_subcover B fun p hp =>
    (isOpen_of_mem_boxSet (hBbox p (hcoreV hp))).mem_nhds (hBmem p (hcoreV hp))
  set cover : Set (Fin r → ℝ × ℝ) := ⋃ p ∈ tt, B p with hcover_def
  have hcover_open : IsOpen cover := isOpen_biUnion fun p hp =>
    isOpen_of_mem_boxSet (hBbox p (hcoreV (htt p hp)))
  have hcover_outer : cover ⊆ outer := Set.iUnion₂_subset fun p hp =>
    (hBsub p (hcoreV (htt p hp))).trans Set.inter_subset_left
  refine ⟨cover.indicator fun _ => 1,
    approx_iUnion_box tt B fun p hp => hBbox p (hcoreV (htt p hp)), ?_⟩
  refine eLpNorm_le_of_small_set (bad := ((s \ coinc) \ core ∪ outer \ core) ∪ coinc) ?_ ?_ ?_ ?_ ?_
  · exact (MeasureTheory.aestronglyMeasurable_const.indicator hcover_open.measurableSet).sub
      (MeasureTheory.aestronglyMeasurable_const.indicator hs)
  · exact ((hs'.diff hcore.measurableSet).union
      (houter.measurableSet.diff hcore.measurableSet)).union hclosed.measurableSet
  · intro p
    by_cases hpc : p ∈ cover <;> by_cases hps : p ∈ s <;> simp [hpc, hps]
  · intro p hp
    have hiff : p ∈ cover ↔ p ∈ s := by
      constructor
      · intro hpc
        by_contra hps
        exact hp (Or.inl (Or.inr ⟨hcover_outer hpc, fun hpk => hps (hcore_sub hpk).1⟩))
      · intro hps
        by_contra hpc
        by_cases hpD : p ∈ coinc
        · exact hp (Or.inr hpD)
        · exact hp (Or.inl (Or.inl ⟨⟨hps, hpD⟩, fun hpk => hpc (hcover hpk)⟩))
    by_cases hps : p ∈ s
    · simp [hiff.mpr hps, hps]
    · simp [mt hiff.mp hps, hps]
  · calc MeasureTheory.volume (((s \ coinc) \ core ∪ outer \ core) ∪ coinc)
        ≤ MeasureTheory.volume ((s \ coinc) \ core) + MeasureTheory.volume (outer \ core)
          + MeasureTheory.volume coinc :=
          (MeasureTheory.measure_union_le _ _).trans
            (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)
      _ ≤ δ ^ 2 / 2 + δ ^ 2 / 2 + 0 :=
          add_le_add (add_le_add hinner.le houter_small.le) hnull.le
      _ = δ ^ 2 := by rw [add_zero, ENNReal.add_halves]

/-- An element of the span is a finite linear combination indexed by some `Fin M`. -/
private lemma exists_fin_combination {vel : Fin r → ℝ × ℝ → ℝ × ℝ} {g : (Fin r → ℝ × ℝ) → ℂ}
    (hg : g ∈ Submodule.span ℂ (tensorSet vel)) :
    ∃ (M : ℕ) (c : Fin M → ℂ) (f : Fin M → Fin r → (ℝ × ℝ) → ℂ),
      (∀ α i, ContDiff ℝ (⊤ : ℕ∞) (f α i) ∧ HasCompactSupport (f α i)) ∧
      (∀ α i j, i ≠ j → Disjoint (vel i '' tsupport (f α i)) (vel j '' tsupport (f α j))) ∧
      ∀ p, g p = ∑ α : Fin M, c α * ∏ i : Fin r, f α i (p i) := by
  obtain ⟨M, c, gs, hsum⟩ := Submodule.mem_span_set'.mp hg
  choose f hf hdisj hval using fun α => (gs α).2
  refine ⟨M, c, f, hf, hdisj, fun p => ?_⟩
  rw [← hsum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Pi.smul_apply, hval α, smul_eq_mul]

/-- `L²` density of disjoint-velocity product tensors, for continuous injective velocity maps. -/
private lemma density_of_disjoint_tensors {vel : Fin r → ℝ × ℝ → ℝ × ℝ}
    (hcont : ∀ i, Continuous (vel i)) (hinj : ∀ i, Function.Injective (vel i))
    (Ψ : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (Fin r → ℝ × ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (c : Fin M → ℂ) (f : Fin M → Fin r → (ℝ × ℝ) → ℂ),
      (∀ α i, ContDiff ℝ (⊤ : ℕ∞) (f α i) ∧ HasCompactSupport (f α i)) ∧
      (∀ α i j, i ≠ j → Disjoint (vel i '' tsupport (f α i)) (vel j '' tsupport (f α j))) ∧
      (∫ p : Fin r → ℝ × ℝ,
        ‖(Ψ : (Fin r → ℝ × ℝ) → ℂ) p - ∑ α : Fin M, c α * ∏ i : Fin r, f α i (p i)‖ ^ 2
          ∂MeasureTheory.volume) < ε ^ 2 := by
  have hhalf : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨g, hgle, hg⟩ := MeasureTheory.MemLp.induction_dense (p := 2) ENNReal.ofNat_ne_top
    (fun g => g ∈ Submodule.span ℂ (tensorSet vel))
    (fun cc s hs hsfin δ hδ => by
      obtain ⟨g, hg, hle⟩ := approx_smul (approx_indicator hcont hinj hs hsfin) cc δ hδ
      refine ⟨g, ?_, hg⟩
      have hident : (s.indicator fun _ => cc) = cc • s.indicator (fun _ => (1 : ℂ)) := by
        ext p
        by_cases hp : p ∈ s <;> simp [hp]
      rw [hident]
      exact hle)
    (fun g₁ g₂ => Submodule.add_mem _) (MeasureTheory.Lp.memLp Ψ) hhalf
  obtain ⟨M, c, f, hf, hdisj, hval⟩ := exists_fin_combination hg
  refine ⟨M, c, f, hf, hdisj, ?_⟩
  have hfinite : MeasureTheory.eLpNorm ((Ψ : (Fin r → ℝ × ℝ) → ℂ) - g) 2 MeasureTheory.volume < ⊤ :=
    hgle.trans_lt ENNReal.ofReal_lt_top
  have hmem : MeasureTheory.MemLp ((Ψ : (Fin r → ℝ × ℝ) → ℂ) - g) 2 MeasureTheory.volume :=
    MeasureTheory.memLp_iff.mpr hfinite
  rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top] at hgle
  set total : ℝ := ∫ p : Fin r → ℝ × ℝ,
    ‖(Ψ : (Fin r → ℝ × ℝ) → ℂ) p - ∑ α : Fin M, c α * ∏ i : Fin r, f α i (p i)‖ ^ 2
      ∂MeasureTheory.volume with htotal
  have htotal_nonneg : 0 ≤ total := MeasureTheory.integral_nonneg fun p => by positivity
  have hrewrite : (∫ p, ‖((Ψ : (Fin r → ℝ × ℝ) → ℂ) - g) p‖ ^ (2 : ENNReal).toReal
      ∂MeasureTheory.volume) = total := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, hval p, ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [hrewrite, ENNReal.toReal_ofNat, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hgle
  have hsqrt : Real.sqrt total ≤ ε / 2 := by
    rwa [Real.sqrt_eq_rpow, one_div]
  have hsq : total ≤ (ε / 2) ^ 2 := (Real.sqrt_le_left (by positivity)).mp hsqrt
  nlinarith

end Density

/-- **Section 5.4, Step 13 (Velocity diffeomorphism, measure-zero coincident velocities, and
density of pairwise disjoint-velocity tensors in `L²((ℝ²)^r; K)`).**
For any positive masses `λ : Fin r → ℝ` (`∀ i, 0 < λ i`):
1. For each `lam > 0`, the relativistic velocity map `v_lam (p₁, p₂) = (p₁ / √(lam² + p₁² + p₂²),
 p₂ / √(lam² + p₁² + p₂²))` is a smooth bijection (`Homeomorph` / `C^∞` with smooth inverse
 `u ↦ (lam / √(1 - ‖u‖²)) • u`) from `ℝ × ℝ` onto the open unit disk `{u : ℝ × ℝ | u.1² + u.2² < 1}`;
2. For any `r : ℕ` and positive masses `λ : Fin r → ℝ`, the coincident-velocity set
 `D_coinc = {p : Fin r → ℝ × ℝ | ∃ i j : Fin r, i ≠ j ∧ v_{λ i} (p i) = v_{λ j} (p j)}`
 has Lebesgue measure `0` on `Fin r → ℝ × ℝ`;
3. For any complex Hilbert spaces `K : Fin r → Type`, every `Ψ ∈ Lp (Fin r → ℝ × ℝ) 2 volume`
 (scalar `ℂ`-valued `L²`, or finite-dimensional fiber) is approximated arbitrarily closely in
 `L²` by finite linear combinations of elementary product tensors `p ↦ ∏ i, f α i (p i)` where
 each `f α i : ℝ × ℝ → ℂ` is smooth, compactly supported, and for each term `α` the velocity
 images `v_{λ i} '' tsupport (f α i)` (`i : Fin r`) are pairwise disjoint compact subsets of the
 open unit disk.

Scope of the formal statement: clause 1 gives a bijection onto the open disk with continuous map
and continuous inverse (smoothness is not part of the type), and clause 3 is for scalar
`ℂ`-valued `Ψ`. -/
theorem sec5_step13_velocity_diffeo_null_diagonal_and_disjoint_tensor_density_proof :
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
              ∂MeasureTheory.volume) < ε ^ 2) := by
  refine ⟨fun lam hlam => ?_, fun r lam hlam => ?_, fun r lam hlam => ?_⟩
  · exact ⟨velMap_sq_lt_one hlam, invVelMap_velMap hlam, velMap_invVelMap hlam,
      continuous_velMap hlam, continuousOn_invVelMap lam⟩
  · exact volume_coincidence (fun i => velMap (lam i)) (fun i => continuous_velMap (hlam i))
      fun i => injective_velMap (hlam i)
  · intro vel Ψ ε hε
    exact density_of_disjoint_tensors (vel := fun i => velMap (lam i))
      (fun i => continuous_velMap (hlam i)) (fun i => injective_velMap (hlam i)) Ψ ε hε

end IsingStableParticles.Proofs
