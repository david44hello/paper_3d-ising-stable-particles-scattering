-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology

/-!
# Section 2, Theorem 2.1: strong continuity of the lattice field map & convergence in law on `S'(ℝ³)`

`sec2_thm21_lattice_field_dist_continuous_and_sprime_convergence_proof`: the lattice field is a
continuous map from spin configurations into the strong dual `S'(ℝ³)`. Its laws are therefore Borel
probability measures on `S'(ℝ³)`, and the cited continuity theorem
(`[Biermé–Durieu–Wang, arXiv:1706.09326, Theorem 2.3]`) gives their convergence in law.
-/

/-- Schwartz functions sampled on the lattice `R⁻¹ ℤ³` are dominated by one summable weight times
one Schwartz seminorm. -/
private lemma w11sd_exists_lattice_weight {R : ℕ} (hR : 1 ≤ R) :
    ∃ w : ℤ × ℤ × ℤ → ℝ, Summable w ∧ (∀ i, 0 ≤ w i) ∧
      ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (i : ℤ × ℤ × ℤ),
        |f ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))| ≤
          w i * ((Finset.Iic ((6, 0) : ℕ × ℕ)).sup
            (schwartzSeminormFamily ℝ (ℝ × ℝ × ℝ) ℝ)) f := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  let u : ℤ → ℝ := fun n => ((1 + |(n : ℝ)|) ^ 2)⁻¹
  have hu0 : ∀ n, 0 ≤ u n := fun n => by positivity
  have hnat : Summable fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  have hu : Summable u := by
    refine Summable.of_nat_of_neg ?_ ?_ <;>
      simpa [u, add_comm] using hnat
  have hw : Summable fun i : ℤ × ℤ × ℤ => u i.1 * (u i.2.1 * u i.2.2) :=
    hu.mul_of_nonneg (hu.mul_of_nonneg hu hu0 hu0) hu0
      fun i => mul_nonneg (hu0 i.1) (hu0 i.2)
  refine ⟨fun i => (R : ℝ) ^ 6 * 2 ^ 6 * (u i.1 * (u i.2.1 * u i.2.2)), hw.mul_left _,
    fun i => mul_nonneg (by positivity) (mul_nonneg (hu0 _) (mul_nonneg (hu0 _) (hu0 _))),
    fun f i => ?_⟩
  set x : ℝ × ℝ × ℝ := ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
  have hdecay := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (6, 0)) (k := 6)
    (n := 0) le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hdecay
  change (1 + ‖x‖) ^ 6 * |f x| ≤ 2 ^ 6 * ((Finset.Iic ((6, 0) : ℕ × ℕ)).sup
    (schwartzSeminormFamily ℝ (ℝ × ℝ × ℝ) ℝ)) f at hdecay
  have hcoord : ∀ n : ℤ, |(n : ℝ) / (R : ℝ)| ≤ ‖x‖ → 1 + |(n : ℝ)| ≤ R * (1 + ‖x‖) := by
    intro n hn
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hR0] at hn
    linarith
  have h1 := hcoord i.1 (le_max_left _ _)
  have h2 := hcoord i.2.1 ((le_max_left _ _).trans (le_max_right _ _))
  have h3 := hcoord i.2.2 ((le_max_right _ _).trans (le_max_right _ _))
  have hprod : (1 + |(i.1 : ℝ)|) ^ 2 * ((1 + |(i.2.1 : ℝ)|) ^ 2 * (1 + |(i.2.2 : ℝ)|) ^ 2) ≤
      (R : ℝ) ^ 6 * (1 + ‖x‖) ^ 6 := by
    calc _ ≤ (R * (1 + ‖x‖)) ^ 2 * ((R * (1 + ‖x‖)) ^ 2 * (R * (1 + ‖x‖)) ^ 2) := by gcongr
      _ = (R : ℝ) ^ 6 * (1 + ‖x‖) ^ 6 := by ring
  have hpos : 0 < (1 + |(i.1 : ℝ)|) ^ 2 * ((1 + |(i.2.1 : ℝ)|) ^ 2 * (1 + |(i.2.2 : ℝ)|) ^ 2) := by
    positivity
  have huprod : u i.1 * (u i.2.1 * u i.2.2) =
      ((1 + |(i.1 : ℝ)|) ^ 2 * ((1 + |(i.2.1 : ℝ)|) ^ 2 * (1 + |(i.2.2 : ℝ)|) ^ 2))⁻¹ := by
    simp only [u, mul_inv]
  beta_reduce
  rw [huprod, mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc _ ≤ |f x| * ((R : ℝ) ^ 6 * (1 + ‖x‖) ^ 6) :=
        mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
    _ = (R : ℝ) ^ 6 * ((1 + ‖x‖) ^ 6 * |f x|) := by ring
    _ ≤ (R : ℝ) ^ 6 * (2 ^ 6 * ((Finset.Iic ((6, 0) : ℕ × ℕ)).sup
          (schwartzSeminormFamily ℝ (ℝ × ℝ × ℝ) ℝ)) f) := by gcongr
    _ = _ := by ring

/-- The lattice field at scale `R` with prefactor `c`, as a continuous map from spin
configurations into the strong dual `S'(ℝ³)`. -/
private lemma w11sd_exists_continuous_field {R : ℕ} (hR : 1 ≤ R) (c : ℝ) :
    ∃ T : ((ℤ × ℤ × ℤ) → Bool) → (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ), Continuous T ∧
      ∀ σ f, T σ f = c * ∑' i : ℤ × ℤ × ℤ,
        f ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ)) *
          spinVal (σ i) := by
  obtain ⟨w, hw, hw0, hfw⟩ := w11sd_exists_lattice_weight hR
  set q := (Finset.Iic ((6, 0) : ℕ × ℕ)).sup (schwartzSeminormFamily ℝ (ℝ × ℝ × ℝ) ℝ)
  let pt : ℤ × ℤ × ℤ → ℝ × ℝ × ℝ := fun i =>
    ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
  have hspin : ∀ b : Bool, |spinVal b| = 1 := fun b => by cases b <;> simp [spinVal]
  -- Termwise domination and summability for any bounded coefficients
  have hterm : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (σ : (ℤ × ℤ × ℤ) → Bool) (i : ℤ × ℤ × ℤ),
      ‖f (pt i) * spinVal (σ i)‖ ≤ w i * q f := fun f σ i => by
    rw [Real.norm_eq_abs, abs_mul, hspin, mul_one]; exact hfw f i
  have hsumm : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (σ : (ℤ × ℤ × ℤ) → Bool),
      Summable fun i => f (pt i) * spinVal (σ i) := fun f σ =>
    Summable.of_norm_bounded (hw.mul_right (q f)) (hterm f σ)
  -- The field at a fixed configuration is a tempered distribution
  have hT : ∀ σ : (ℤ × ℤ × ℤ) → Bool, ∃ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ,
      ∀ f, T f = c * ∑' i, f (pt i) * spinVal (σ i) := by
    intro σ
    refine ⟨SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℝ)
      (fun f : SchwartzMap (ℝ × ℝ × ℝ) ℝ => c * ∑' i, f (pt i) * spinVal (σ i))
      (fun f g => ?_) (fun a f => ?_)
      ⟨Finset.Iic ((6, 0) : ℕ × ℕ), |c| * ∑' i, w i,
        mul_nonneg (abs_nonneg c) (tsum_nonneg hw0), fun f => ?_⟩, fun f => rfl⟩
    · simp only [add_apply, add_mul]
      rw [(hsumm f σ).tsum_add (hsumm g σ), mul_add]
    · simp only [smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
      rw [tsum_mul_left]; ring
    · rw [norm_mul, Real.norm_eq_abs c, mul_assoc, ← tsum_mul_right]
      exact mul_le_mul_of_nonneg_left
        (tsum_of_norm_bounded (hw.mul_right (q f)).hasSum (hterm f σ)) (abs_nonneg c)
  choose T hT using hT
  refine ⟨T, continuous_iff_continuousAt.2 fun σ₀ => ?_, hT⟩
  -- Strong continuity: the deviation on a bounded set is controlled by one continuous function
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  refine (ContinuousLinearMap.hasBasis_nhds_zero_of_basis
    Metric.nhds_basis_ball).tendsto_right_iff.2 ?_
  rintro ⟨B, ε⟩ ⟨hB, hε⟩
  obtain ⟨M, hM0, hM⟩ := (schwartz_withSeminorms ℝ (ℝ × ℝ × ℝ)
    ℝ).isVonNBounded_iff_finset_seminorm_bounded.1 hB (Finset.Iic ((6, 0) : ℕ × ℕ))
  have hdiff : ∀ (σ : (ℤ × ℤ × ℤ) → Bool) (i : ℤ × ℤ × ℤ),
      |spinVal (σ i) - spinVal (σ₀ i)| ≤ 2 := fun σ i => by
    refine (abs_sub _ _).trans ?_
    rw [hspin, hspin]; norm_num
  have hdom : ∀ (σ : (ℤ × ℤ × ℤ) → Bool) (i : ℤ × ℤ × ℤ),
      ‖w i * |spinVal (σ i) - spinVal (σ₀ i)|‖ ≤ w i * 2 := fun σ i => by
    rw [norm_mul, Real.norm_of_nonneg (hw0 i), Real.norm_eq_abs, abs_abs]
    exact mul_le_mul_of_nonneg_left (hdiff σ i) (hw0 i)
  have hspin_cont : ∀ i : ℤ × ℤ × ℤ, Continuous fun σ : (ℤ × ℤ × ℤ) → Bool => spinVal (σ i) :=
    fun i => (continuous_of_discreteTopology (f := spinVal)).comp (continuous_apply i)
  have hcont : Continuous fun σ : (ℤ × ℤ × ℤ) → Bool =>
      |c| * (M * ∑' i, w i * |spinVal (σ i) - spinVal (σ₀ i)|) :=
    continuous_const.mul (continuous_const.mul (continuous_tsum
      (fun i => continuous_const.mul ((hspin_cont i).sub continuous_const).abs)
      (hw.mul_right 2) fun i σ => hdom σ i))
  have hsmall : ∀ᶠ σ in 𝓝 σ₀,
      |c| * (M * ∑' i, w i * |spinVal (σ i) - spinVal (σ₀ i)|) < ε :=
    hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  filter_upwards [hsmall] with σ hσ f hf
  rw [mem_ball_zero_iff, sub_apply, hT, hT, ← mul_sub,
    ← (hsumm f σ).tsum_sub (hsumm f σ₀), norm_mul, Real.norm_eq_abs c]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)) hσ
  rw [← tsum_mul_left]
  refine tsum_of_norm_bounded
    ((Summable.of_norm_bounded (hw.mul_right 2) (hdom σ)).mul_left M).hasSum fun i => ?_
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc, mul_comm M]
  exact mul_le_mul_of_nonneg_right
    ((hfw f i).trans (mul_le_mul_of_nonneg_left (hM f hf).le (hw0 i))) (abs_nonneg _)

/-- **Section 2, Theorem 2.1 (`S'(ℝ³)` continuity, Borel pushforward, and convergence in law).**
The lattice field map `fieldDist k` is continuous into the strong dual `S'(ℝ³)` and realizes
`smearSchwartz k`. Its laws `Measure.map (fieldDist k) (μ k)` are therefore Borel probability
measures on `S'(ℝ³)`. Given the Part I-b Lévy continuity hypotheses and the cited theorem of
Biermé–Durieu–Wang (`arXiv:1706.09326v1`, Theorem 2.3), they converge in law to a Borel probability
measure `ν` on `S'(ℝ³)` with characteristic functional `L_char f = ∫ ω, exp (i * X_bar f ω) ∂P`. -/
theorem sec2_thm21_lattice_field_dist_continuous_and_sprime_convergence_proof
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
          (nhds (∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂ν)) := by
  intro pt smearSchwartz L_char hconv hL0 hBDW
  let : MeasurableSpace (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) := borel _
  have : BorelSpace (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) := ⟨rfl⟩
  choose fieldDist hcont happly using fun k : ℕ =>
    w11sd_exists_continuous_field (le_trans (by norm_num) (seq.R_ge_three k)) (seq.S k)⁻¹
  have hmeas : ∀ k, Measurable (fieldDist k) := fun k => (hcont k).measurable
  have hchar : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (k : ℕ),
      ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ,
        Complex.exp (Complex.I * (T f : ℂ)) ∂(Measure.map (fieldDist k) (μ k)) =
      ∫ σ, Complex.exp (Complex.I * (smearSchwartz k f σ : ℂ)) ∂(μ k) := by
    intro f k
    have hexp : Continuous fun T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ =>
        Complex.exp (Complex.I * (T f : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_eval_const f)))
    rw [integral_map (hmeas k).aemeasurable hexp.aestronglyMeasurable]
    simp only [happly, smearSchwartz, pt]
  obtain ⟨ν, hν, hνchar, hνconv⟩ := hBDW (fun k => Measure.map (fieldDist k) (μ k)) L_char
    (fun f => by simpa only [hchar f] using hconv f) hL0
  exact ⟨fieldDist, ν, hν, hcont, happly, hνchar, hνconv⟩

end IsingStableParticles.Proofs
