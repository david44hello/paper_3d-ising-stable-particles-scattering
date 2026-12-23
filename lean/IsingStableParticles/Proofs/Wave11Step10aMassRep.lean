-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
-- Imported so that the normed structure on `ℂ` elaborates along the same instance path here as in
-- `Paper/Statements.lean`, which makes the two statement types syntactically identical.
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step 10a: the Euclidean mass representation from Theorem F, Part I

Standalone Section 5.3 theorem; no new `Defs`. Write `B f g` for the covariance of the field
smeared with `f` and with `g`. The hypotheses give: `B` is bilinear, `L²`-bounded, invariant under
translations and rotations, and on positive-time tests it is a Laplace transform supported on
`[m, ∞)`.

1. `vague_compact`: measures on `[m, ∞)` with uniformly bounded `∫ e^{-rλ}` for each `r > 0` have a
 limit along an ultrafilter, and the limit passes through every continuous `Φ` with
 `|Φ λ| ≤ C e^{-dλ}`, `d > 0`.
2. `functional_superpose`: a bounded functional commutes with superpositions of translates.
3. `Cov.Q_radial`, `Cov.Q_cont`, `Cov.Q_decay`: for a radial bump `ρ` of radius `ε` the function
 `Q z = B ρ (ρ (· - z))` is radial, continuous and exponentially small.
4. `Cov.plane_laplace`: averaging over large plane boxes and using 1 shows that the plane integral
 of `Q` at height `4ε + t` is `∫ e^{-tE} dτ(E)`.
5. `Cov.Q_rep`: differentiating in the height gives `Q z = ∫ e^{-λ|z|} / (4π|z|) dσ_ε(λ)` for
 `|z| > 4ε`.
6. `Cov.mass_rep`: a second use of 1, now for `ε → 0`, gives one measure `σ` that represents `B f g`
 for all tests `f`, `g` a positive distance apart. The uniform bounds come from two fixed
 nonnegative bumps, so no mean-value formula for the kernel and no uniqueness of Laplace
 transforms is needed.
7. `cov_of` checks the hypotheses on `B`; equality of characteristic functions gives equality in
 law, and polarization gives the invariance of `B`.
-/

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Set
open scoped BigOperators Topology CompactlySupported

namespace Step10aMassRep

/-! ### Compactness of mass measures with uniform exponential tails -/

/-- Tent cut-off: `1` on `[-R, R]`, `0` outside `[-(R+1), R+1]`. -/
lemma tent_exists (R : ℝ) : ∃ χ : ℝ → ℝ, Continuous χ ∧ HasCompactSupport χ ∧
    (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ (∀ x, |x| ≤ R → χ x = 1) := by
  refine ⟨fun x => max 0 (min 1 (R + 1 - |x|)), by fun_prop, ?_, fun x => le_max_left _ _,
    fun x => max_le zero_le_one (min_le_left _ _), ?_⟩
  · refine HasCompactSupport.intro (isCompact_Icc (a := -(R+1)) (b := R+1)) ?_
    intro x hx
    have : R + 1 < |x| := by
      by_contra h
      exact hx (abs_le.mp (not_lt.mp h))
    rw [max_eq_left]
    exact (min_le_right _ _).trans (by linarith)
  · intro x hx
    show max 0 (min 1 (R + 1 - |x|)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma vague_compact {ι : Type*} (U : Ultrafilter ι) (μ : ι → Measure ℝ) (m : ℝ)
    (hsupp : ∀ i, μ i (Iio m) = 0)
    (hb : ∀ r : ℝ, 0 < r → ∃ M : ℝ, ∀ᶠ i in (U : Filter ι),
      Integrable (fun x => Real.exp (-r * x)) (μ i) ∧ ∫ x, Real.exp (-r * x) ∂(μ i) ≤ M) :
    ∃ σ : Measure ℝ, IsLocallyFiniteMeasure σ ∧ σ (Iio m) = 0 ∧
      (∀ r : ℝ, 0 < r → Integrable (fun x => Real.exp (-r * x)) σ) ∧
      ∀ (Φ : ℝ → ℝ) (C d : ℝ), 0 < d → ContinuousOn Φ (Ici m) →
        (∀ x, m ≤ x → |Φ x| ≤ C * Real.exp (-d * x)) →
        Tendsto (fun i => ∫ x, Φ x ∂(μ i)) U (𝓝 (∫ x, Φ x ∂σ)) := by
  classical
  have hbd : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |φ x| ≤ C * Real.exp (-1 * x) := by
    intro φ hφ hc
    have h1 : Continuous (fun x => φ x * Real.exp x) := by fun_prop
    have h2 : HasCompactSupport (fun x => φ x * Real.exp x) := hc.mul_right
    obtain ⟨C, hC⟩ := h2.exists_bound_of_continuous h1
    refine ⟨C, (norm_nonneg _).trans (hC 0), fun x => ?_⟩
    have h3 := hC x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos x)] at h3
    calc |φ x| = |φ x| * Real.exp x * Real.exp (-1 * x) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := by gcongr
  obtain ⟨M1, hM1⟩ := hb 1 one_pos
  have hint : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ᶠ i in (U : Filter ι), Integrable φ (μ i) := by
    intro φ hφ hc
    obtain ⟨C, hC0, hC⟩ := hbd φ hφ hc
    filter_upwards [hM1] with i hi
    exact (hi.1.const_mul C).mono' hφ.aestronglyMeasurable (Eventually.of_forall hC)
  have hlim : ∀ φ : C_c(ℝ, ℝ), ∃ l : ℝ, Tendsto (fun i => ∫ x, φ x ∂(μ i)) U (𝓝 l) := by
    intro φ
    obtain ⟨C, hC0, hC⟩ := hbd φ φ.continuous φ.hasCompactSupport
    have hK : IsCompact (Icc (-(C * M1)) (C * M1)) := isCompact_Icc
    have := hK.ultrafilter_le_nhds' (U.map (fun i => ∫ x, φ x ∂(μ i))) (by
      rw [Ultrafilter.mem_map]
      filter_upwards [hM1] with i hi
      have : |∫ x, φ x ∂(μ i)| ≤ C * M1 := by
        rw [← Real.norm_eq_abs]
        calc ‖∫ x, φ x ∂(μ i)‖ ≤ ∫ x, C * Real.exp (-1 * x) ∂(μ i) :=
              norm_integral_le_of_norm_le (hi.1.const_mul C) (Eventually.of_forall hC)
          _ = C * ∫ x, Real.exp (-1 * x) ∂(μ i) := integral_const_mul _ _
          _ ≤ C * M1 := by gcongr; exact hi.2
      exact abs_le.mp this)
    obtain ⟨l, -, hl⟩ := this
    exact ⟨l, hl⟩
  choose L hL using hlim
  let Λ0 : C_c(ℝ, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := by
        intro φ ψ
        refine tendsto_nhds_unique (hL (φ + ψ)) (((hL φ).add (hL ψ)).congr' ?_)
        filter_upwards [hint φ φ.continuous φ.hasCompactSupport,
          hint ψ ψ.continuous ψ.hasCompactSupport] with i h1 h2
        exact (integral_add h1 h2).symm
      map_smul' := by
        intro c φ
        refine tendsto_nhds_unique (hL (c • φ)) (((hL φ).const_mul c).congr' ?_)
        refine Eventually.of_forall fun i => ?_
        exact (integral_const_mul c _).symm }
  let Λ : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ0 (by
    intro φ hφ
    refine ge_of_tendsto (hL φ) (Eventually.of_forall fun i => integral_nonneg fun x => ?_)
    exact hφ x)
  let σ := RealRMK.rieszMeasure Λ
  have hσ : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun i => ∫ x, φ x ∂(μ i)) U (𝓝 (∫ x, φ x ∂σ)) := by
    intro φ hφ hc
    have h1 := RealRMK.integral_rieszMeasure Λ ⟨⟨φ, hφ⟩, hc⟩
    have h2 := hL ⟨⟨φ, hφ⟩, hc⟩
    have h3 : ∫ x, φ x ∂σ = L ⟨⟨φ, hφ⟩, hc⟩ := h1
    rw [h3]
    exact h2
  have hlf : IsLocallyFiniteMeasure σ := by
    have : IsFiniteMeasureOnCompacts σ := by
      infer_instance
    infer_instance
  have hσm : σ (Iio m) = 0 := by
    have h1 : ∀ n : ℕ, σ (Ioo (-(n:ℝ)) m) = 0 := by
      intro n
      let g : ℝ → ℝ := fun x => max 0 (min (m - x) (x + n))
      have hg : Continuous g := by fun_prop
      have hgc : HasCompactSupport g := by
        refine HasCompactSupport.intro (isCompact_Icc (a := -(n:ℝ)) (b := m)) ?_
        intro x hx
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        apply max_eq_left
        rcases hx with hx | hx
        · exact (min_le_right _ _).trans (by linarith)
        · exact (min_le_left _ _).trans (by linarith)
      have h2 : ∫ x, g x ∂σ = 0 := by
        refine tendsto_nhds_unique (hσ g hg hgc) ?_
        refine tendsto_const_nhds.congr fun i => ?_
        symm
        apply integral_eq_zero_of_ae
        have h3 : ∀ᵐ x ∂(μ i), x ∉ Iio m := measure_eq_zero_iff_ae_notMem.mp (hsupp i)
        filter_upwards [h3] with x hx
        rw [mem_Iio, not_lt] at hx
        exact max_eq_left ((min_le_left _ _).trans (by linarith))
      have hg0 : (0 : ℝ → ℝ) ≤ g := fun x => le_max_left _ _
      rw [integral_eq_zero_iff_of_nonneg hg0 (hg.integrable_of_hasCompactSupport hgc)] at h2
      refine measure_mono_null ?_ (ae_iff.mp h2)
      intro x hx
      have h4 : 0 < min (m - x) (x + n) := lt_min (by linarith [hx.2]) (by linarith [hx.1])
      have h5 : 0 < g x := lt_max_of_lt_right h4
      exact h5.ne'
    have h6 : Iio m ⊆ ⋃ n : ℕ, Ioo (-(n:ℝ)) m := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact mem_iUnion.mpr ⟨n, by linarith, hx⟩
    exact measure_mono_null h6 (measure_iUnion_null h1)
  have hσi : ∀ r : ℝ, 0 < r → Integrable (fun x => Real.exp (-r * x)) σ := by
    intro r hr
    obtain ⟨M, hM⟩ := hb r hr
    have hexp : Continuous (fun x : ℝ => Real.exp (-r * x)) := by fun_prop
    refine (aecover_Icc (μ := σ) (l := atTop) (a := fun n : ℕ => -(n:ℝ)) (b := fun n : ℕ => (n:ℝ))
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop).integrable_of_integral_bounded_of_nonneg_ae M
      (fun n => hexp.continuousOn.integrableOn_compact isCompact_Icc)
      (Eventually.of_forall fun x => (Real.exp_pos _).le) (Eventually.of_forall fun n => ?_)
    obtain ⟨χ, hχc, hχs, hχ0, hχ1, hχR⟩ := tent_exists n
    have hc1 : Continuous (fun x => χ x * Real.exp (-r * x)) := hχc.mul hexp
    have hc2 : HasCompactSupport (fun x => χ x * Real.exp (-r * x)) := hχs.mul_right
    have h1 : ∫ x, χ x * Real.exp (-r * x) ∂σ ≤ M := by
      refine le_of_tendsto (hσ _ hc1 hc2) ?_
      filter_upwards [hM, hint _ hc1 hc2] with i hi hi2
      refine (integral_mono hi2 hi.1 fun x => ?_).trans hi.2
      exact mul_le_of_le_one_left (Real.exp_pos _).le (hχ1 x)
    refine le_trans ?_ h1
    rw [← integral_indicator measurableSet_Icc]
    refine integral_mono ((integrable_indicator_iff measurableSet_Icc).mpr
      (hexp.continuousOn.integrableOn_compact isCompact_Icc))
      (hc1.integrable_of_hasCompactSupport hc2) fun x => ?_
    by_cases hx : x ∈ Icc (-(n:ℝ)) n
    · rw [indicator_of_mem hx]
      show _ ≤ χ x * Real.exp (-r * x)
      rw [hχR x (abs_le.mpr hx), one_mul]
    · rw [indicator_of_notMem hx]
      exact mul_nonneg (hχ0 x) (Real.exp_pos _).le
  refine ⟨σ, hlf, hσm, hσi, ?_⟩
  -- reduction to globally continuous `Φ`
  have main : ∀ (Φ : ℝ → ℝ) (C d : ℝ), 0 < d → Continuous Φ → 0 ≤ C →
      (∀ x, m ≤ x → |Φ x| ≤ C * Real.exp (-d * x)) →
      Tendsto (fun i => ∫ x, Φ x ∂(μ i)) U (𝓝 (∫ x, Φ x ∂σ)) := by
    intro Φ C d hd hΦ hC hΦb
    obtain ⟨M, hM⟩ := hb (d/2) (by positivity)
    set M' := ∫ x, Real.exp (-(d/2) * x) ∂σ with hM'
    have hM'0 : 0 ≤ M' := integral_nonneg fun x => (Real.exp_pos _).le
    -- uniform tail bound
    have tail : ∀ (ν : Measure ℝ), ν (Iio m) = 0 → Integrable (fun x => Real.exp (-(d/2) * x)) ν →
        ∀ (R : ℝ), |m| ≤ R → ∀ χ : ℝ → ℝ, Continuous χ → (∀ x, 0 ≤ χ x) → (∀ x, χ x ≤ 1) →
          (∀ x, |x| ≤ R → χ x = 1) →
          |∫ x, Φ x ∂ν - ∫ x, χ x * Φ x ∂ν| ≤
            C * Real.exp (-(d/2) * R) * ∫ x, Real.exp (-(d/2) * x) ∂ν := by
      intro ν hν hνi R hR χ hχc hχ0 hχ1 hχR
      have hae : ∀ᵐ x ∂ν, m ≤ x := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν] with x hx
        exact not_lt.mp hx
      have hΦ2 : ∀ x, m ≤ x → |Φ x| ≤ C * Real.exp (|d/2 * m|) * Real.exp (-(d/2) * x) := by
        intro x hx
        refine (hΦb x hx).trans ?_
        rw [mul_assoc, ← Real.exp_add]
        gcongr
        have : -(d/2 * x) ≤ -(d/2*m) := by nlinarith
        have h2 := neg_abs_le (d/2*m)
        have h3 := le_abs_self (-(d/2*m))
        rw [abs_neg] at h3
        nlinarith
      have hI1 : Integrable Φ ν :=
        (hνi.const_mul _).mono' hΦ.aestronglyMeasurable (hae.mono fun x hx => hΦ2 x hx)
      have hI2 : Integrable (fun x => χ x * Φ x) ν := by
        refine hI1.norm.mono' (hχc.mul hΦ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        rw [norm_mul, Real.norm_of_nonneg (hχ0 x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)
      rw [← integral_sub hI1 hI2, ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hνi.const_mul _) (hae.mono fun x hx => ?_)
      by_cases hxR : |x| ≤ R
      · rw [hχR x hxR]; simp; positivity
      · have hx2 : R < x := by
          rcases lt_abs.mp (not_le.mp hxR) with h | h
          · exact h
          · have := neg_abs_le m; linarith
        have h1 : ‖Φ x - χ x * Φ x‖ ≤ |Φ x| := by
          have : Φ x - χ x * Φ x = (1 - χ x) * Φ x := by ring
          rw [this, norm_mul, Real.norm_of_nonneg (by linarith [hχ1 x])]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hχ0 x])
        refine h1.trans ((hΦb x hx).trans ?_)
        rw [mul_assoc, ← Real.exp_add]
        gcongr
        nlinarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hdecay : Tendsto (fun R : ℝ => C * Real.exp (-(d/2) * R) * (max M 0 + M')) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => Real.exp (-(d/2) * R)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        exact tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (h1.const_mul C).mul_const (max M 0 + M')
    obtain ⟨R, hR1, hR2⟩ := ((hdecay.eventually (gt_mem_nhds (half_pos hε))).and
      (eventually_ge_atTop |m|)).exists
    obtain ⟨χ, hχc, hχs, hχ0, hχ1, hχR⟩ := tent_exists R
    have hconv := hσ (fun x => χ x * Φ x) (hχc.mul hΦ) hχs.mul_right
    filter_upwards [hM, (Metric.tendsto_nhds.mp hconv) (ε/2) (half_pos hε)] with i hi1 hi2
    have t1 := tail (μ i) (hsupp i) hi1.1 R hR2 χ hχc hχ0 hχ1 hχR
    have t2 := tail σ hσm (hσi _ (half_pos hd)) R hR2 χ hχc hχ0 hχ1 hχR
    rw [Real.dist_eq] at hi2 ⊢
    have hc : 0 ≤ C * Real.exp (-(d/2) * R) := by positivity
    have t3 : C * Real.exp (-(d/2) * R) * ∫ x, Real.exp (-(d/2) * x) ∂(μ i) ≤
        C * Real.exp (-(d/2) * R) * max M 0 := by
      gcongr
      exact hi1.2.trans (le_max_left _ _)
    have t4 : C * Real.exp (-(d/2) * R) * max M 0 + C * Real.exp (-(d/2) * R) * M' < ε/2 := by
      rw [← mul_add]; exact hR1
    rw [abs_lt] at hi2 ⊢
    rw [abs_le] at t1 t2
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, hi2.1, hi2.2]
  intro Φ C d hd hΦ hΦb
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hΦb m le_rfl)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hcont : Continuous (fun x => Φ (max m x)) := by
    refine hΦ.comp_continuous (by fun_prop) fun x => ?_
    exact mem_Ici.mpr (le_max_left m x)
  have key := main (fun x => Φ (max m x)) C d hd hcont hC (fun x hx => by
    simp only [max_eq_right hx]; exact hΦb x hx)
  have hcongr : ∀ ν : Measure ℝ, ν (Iio m) = 0 → ∫ x, Φ (max m x) ∂ν = ∫ x, Φ x ∂ν := by
    intro ν hν
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν] with x hx
    rw [max_eq_right (not_lt.mp hx)]
  rw [hcongr σ hσm] at key
  exact key.congr fun i => hcongr (μ i) (hsupp i)

/-! ### Test functions and the kernel of an `L²`-bounded functional -/

/-- Smooth compactly supported functions on `ℝ³`. -/
def IsT (f : ℝ × ℝ × ℝ → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f

lemma IsT.memLp {f : ℝ × ℝ × ℝ → ℝ} (hf : IsT f) (p : ENNReal) : MemLp f p volume :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2

lemma IsT.lin {f g : ℝ × ℝ × ℝ → ℝ} (hf : IsT f) (hg : IsT g) (a b : ℝ) :
    IsT (fun x => a * f x + b * g x) :=
  ⟨(contDiff_const.mul hf.1).add (contDiff_const.mul hg.1), (hf.2.mul_left).add (hg.2.mul_left)⟩

lemma IsT.zero : IsT (fun _ => (0:ℝ)) := ⟨contDiff_const, HasCompactSupport.zero⟩

lemma IsT.shift {f : ℝ × ℝ × ℝ → ℝ} (hf : IsT f) (a : ℝ × ℝ × ℝ) : IsT (fun x => f (x - a)) := by
  refine ⟨hf.1.comp (contDiff_id.sub contDiff_const), ?_⟩
  exact hf.2.comp_homeomorph (Homeomorph.subRight a)

/-- Riesz representation: an `L²`-bounded linear functional on test functions is given by a kernel. -/
lemma riesz_kernel (l : (ℝ × ℝ × ℝ → ℝ) → ℝ) (C : ℝ)
    (hlin : ∀ (a b : ℝ) (f g : ℝ × ℝ × ℝ → ℝ), IsT f → IsT g →
      l (fun x => a * f x + b * g x) = a * l f + b * l g)
    (hbd : ∀ f, IsT f → |l f| ≤ C * Real.sqrt (∫ x, f x ^ 2)) :
    ∃ k : ℝ × ℝ × ℝ → ℝ, MemLp k 2 volume ∧ ∀ f, IsT f → l f = ∫ x, k x * f x := by
  let T : Submodule ℝ (ℝ × ℝ × ℝ → ℝ) :=
    { carrier := {f | IsT f}
      add_mem' := by
        intro f g hf hg
        have := IsT.lin hf hg 1 1
        simp only [one_mul] at this
        exact this
      zero_mem' := IsT.zero
      smul_mem' := by
        intro c f hf
        have := IsT.lin hf IsT.zero c 0
        simp only [mul_zero, add_zero] at this
        exact this }
  let J : T →ₗ[ℝ] Lp ℝ 2 (volume : Measure (ℝ × ℝ × ℝ)) :=
    { toFun := fun f => (IsT.memLp f.2 2).toLp f.1
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  let l' : T →ₗ[ℝ] ℝ :=
    { toFun := fun f => l f.1
      map_add' := by
        intro f g
        have := hlin 1 1 f.1 g.1 f.2 g.2
        simp only [one_mul] at this
        exact this
      map_smul' := by
        intro c f
        have := hlin c 0 f.1 f.1 f.2 f.2
        simp only [zero_mul, add_zero] at this
        exact this }
  have hnorm : ∀ f : T, ‖J f‖ = Real.sqrt (∫ x, f.1 x ^ 2) := by
    intro f
    have h1 : ‖J f‖ ^ 2 = ∫ x, f.1 x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(IsT.memLp f.2 2).coeFn_toLp] with x hx
      have h2 : (J f : ℝ × ℝ × ℝ → ℝ) x = f.1 x := hx
      rw [h2]
      simp [pow_two]
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hb : ∃ C : ℝ, ∀ f : T, ‖l' f‖ ≤ C * ‖J f‖ :=
    ⟨C, fun f => by rw [hnorm]; exact hbd f.1 f.2⟩
  obtain ⟨g, hg⟩ := StrongDual.exists_extension (LinearMap.range J) (l'.compLeftInverse J)
  let k := (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ × ℝ)))).symm g
  refine ⟨k, Lp.memLp k, fun f hf => ?_⟩
  have h1 : g (J ⟨f, hf⟩) = l f := by
    have h2 := hg ⟨J ⟨f, hf⟩, LinearMap.mem_range_self J _⟩
    rw [LinearMap.compLeftInverse_apply_of_bdd _ _ hb _ _ rfl] at h2
    exact h2
  have h3 : g (J ⟨f, hf⟩) = inner ℝ k (J ⟨f, hf⟩) := by
    rw [InnerProductSpace.toDual_symm_apply]
  rw [← h1, h3, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(IsT.memLp hf 2).coeFn_toLp] with x hx
  have h2 : (J ⟨f, hf⟩ : ℝ × ℝ × ℝ → ℝ) x = f x := hx
  rw [h2]
  simp [mul_comm]

local instance haar3 : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := by
  have h2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.volume_eq_prod]; infer_instance

/-- `L²` size of a translate. -/
lemma integral_sq_shift (f : ℝ × ℝ × ℝ → ℝ) (a : ℝ × ℝ × ℝ) :
    ∫ x, f (x - a) ^ 2 = ∫ x, f x ^ 2 :=
  integral_sub_right_eq_self (fun x => f x ^ 2) a

/-- Exchange of a bounded functional with a superposition of translates. -/
lemma functional_superpose (l : (ℝ × ℝ × ℝ → ℝ) → ℝ) (C : ℝ)
    (hlin : ∀ (a b : ℝ) (f g : ℝ × ℝ × ℝ → ℝ), IsT f → IsT g →
      l (fun x => a * f x + b * g x) = a * l f + b * l g)
    (hbd : ∀ f, IsT f → |l f| ≤ C * Real.sqrt (∫ x, f x ^ 2))
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] (w : α → ℝ) (hw : Integrable w μ)
    (φ : α → ℝ × ℝ × ℝ) (hφ : Measurable φ) (ρ : ℝ × ℝ × ℝ → ℝ) (hρ : IsT ρ)
    (hG : IsT (fun x => ∫ u, w u * ρ (x - φ u) ∂μ)) :
    l (fun x => ∫ u, w u * ρ (x - φ u) ∂μ) = ∫ u, w u * l (fun x => ρ (x - φ u)) ∂μ := by
  obtain ⟨k, hk, hkl⟩ := riesz_kernel l C hlin hbd
  rw [hkl _ hG]
  simp_rw [hkl _ (hρ.shift _), ← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun u => integral_congr_ae
      (Eventually.of_forall fun x => ?_))
    simp only
    ring
  -- integrability on the product
  have hρm : Measurable ρ := hρ.1.continuous.measurable
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (x : ℝ × ℝ × ℝ) (u : α) =>
      k x * (w u * ρ (x - φ u))) (volume.prod μ) := by
    refine (hk.aestronglyMeasurable.comp_fst).mul ((hw.1.comp_snd).mul ?_)
    exact (hρm.comp (measurable_fst.sub (hφ.comp measurable_snd))).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  have hsec : ∀ u, Integrable (fun x => k x * ρ (x - φ u)) volume := fun u =>
    hk.integrable_mul ((hρ.shift (φ u)).memLp 2)
  constructor
  · refine Eventually.of_forall fun u => ?_
    refine ((hsec u).const_mul (w u)).congr (Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry]
    ring
  · have hsq : Integrable (fun x => k x ^ 2) volume := hk.integrable_sq
    have hρsq : Integrable (fun x => ρ x ^ 2) volume := (hρ.memLp 2).integrable_sq
    refine (hw.norm.mul_const ((∫ x, k x ^ 2) + ∫ x, ρ x ^ 2)).mono' ?_
      (Eventually.of_forall fun u => ?_)
    · exact (hmeas.norm.prod_swap).integral_prod_right'
    · rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
      have h1 : ∀ x, ‖Function.uncurry (fun (x : ℝ × ℝ × ℝ) (u : α) =>
          k x * (w u * ρ (x - φ u))) (x, u)‖ = ‖w u‖ * ‖k x * ρ (x - φ u)‖ := by
        intro x
        simp only [Function.uncurry, norm_mul]
        ring
      simp_rw [h1]
      rw [integral_const_mul]
      gcongr
      rw [← integral_sq_shift ρ (φ u), ← integral_add hsq
        ((hρ.shift (φ u)).memLp 2).integrable_sq]
      refine integral_mono (hsec u).norm (hsq.add ((hρ.shift (φ u)).memLp 2).integrable_sq)
        fun x => ?_
      simp only [norm_mul, Real.norm_eq_abs]
      nlinarith [sq_abs (k x), sq_abs (ρ (x - φ u)), sq_nonneg (|k x| - |ρ (x - φ u)|),
        sq_nonneg (k x), sq_nonneg (ρ (x - φ u))]

/-! ### Radial bumps and the smeared two-point function -/

/-- Euclidean length on `ℝ × ℝ × ℝ`. -/
noncomputable def n3 (x : ℝ × ℝ × ℝ) : ℝ := Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)

lemma n3_nonneg (x : ℝ × ℝ × ℝ) : 0 ≤ n3 x := Real.sqrt_nonneg _

lemma n3_sq (x : ℝ × ℝ × ℝ) : n3 x ^ 2 = x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma n3_neg (x : ℝ × ℝ × ℝ) : n3 (-x) = n3 x := by simp [n3]

lemma n3_cont : Continuous n3 := by unfold n3; fun_prop

lemma n3_add (x y : ℝ × ℝ × ℝ) : n3 (x + y) ≤ n3 x + n3 y := by
  have hx := n3_nonneg x
  have hy := n3_nonneg y
  have h1 : x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2 ≤ n3 x * n3 y := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, n3_sq, n3_sq]
    nlinarith [sq_nonneg (x.1 * y.2.1 - x.2.1 * y.1), sq_nonneg (x.1 * y.2.2 - x.2.2 * y.1),
      sq_nonneg (x.2.1 * y.2.2 - x.2.2 * y.2.1)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [n3_sq, add_sq, n3_sq, n3_sq]
  simp only [Prod.fst_add, Prod.snd_add]
  nlinarith

lemma abs1_le_n3 (x : ℝ × ℝ × ℝ) : |x.1| ≤ n3 x :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2])
lemma abs2_le_n3 (x : ℝ × ℝ × ℝ) : |x.2.1| ≤ n3 x :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2])
lemma abs3_le_n3 (x : ℝ × ℝ × ℝ) : |x.2.2| ≤ n3 x :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg x.2.1, sq_nonneg x.1])

lemma norm_le_n3 (x : ℝ × ℝ × ℝ) : ‖x‖ ≤ n3 x := by
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le (abs1_le_n3 x) (max_le (abs2_le_n3 x) (abs3_le_n3 x))

/-- Radial smooth probability bump of Euclidean radius `ε`. -/
structure Bump (ρ : ℝ × ℝ × ℝ → ℝ) (ε : ℝ) : Prop where
  test : IsT ρ
  nonneg : ∀ x, 0 ≤ ρ x
  mass : ∫ x, ρ x = 1
  supp : ∀ x, ε < n3 x → ρ x = 0
  radial : ∀ x y, n3 x = n3 y → ρ x = ρ y

lemma bump_exists (ε : ℝ) (hε : 0 < ε) : ∃ ρ, Bump ρ ε := by
  let g : ℝ × ℝ × ℝ → ℝ := fun x =>
    Real.smoothTransition (ε ^ 2 - (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2))
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
    refine Real.smoothTransition.contDiff.comp ?_
    fun_prop
  have hg0 : ∀ x, 0 ≤ g x := fun x => Real.smoothTransition.nonneg _
  have hgs : ∀ x, ε < n3 x → g x = 0 := by
    intro x hx
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [← n3_sq]
    nlinarith
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ × ℝ) ε) fun x hx => ?_
    refine hgs x (lt_of_lt_of_le ?_ (norm_le_n3 x))
    simpa using hx
  have hpos : 0 < ∫ x, g x := by
    refine hg.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hgc hg0 (x := 0) ?_
    exact (Real.smoothTransition.pos_of_pos (by simp; positivity)).ne'
  refine ⟨fun x => (∫ x, g x)⁻¹ * g x, ⟨contDiff_const.mul hg, hgc.mul_left⟩,
    fun x => mul_nonneg (inv_nonneg.mpr hpos.le) (hg0 x), ?_, fun x hx => by simp [hgs x hx], ?_⟩
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · intro x y hxy
    have : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 := by
      rw [← n3_sq, ← n3_sq, hxy]
    simp only [g, this]

/-- The facts about the covariance form that the analysis uses. -/
structure Cov (B : (ℝ × ℝ × ℝ → ℝ) → (ℝ × ℝ × ℝ → ℝ) → ℝ) (m : ℝ) : Prop where
  lin : ∀ (h : ℝ × ℝ × ℝ → ℝ), IsT h → ∀ (a b : ℝ) (f g : ℝ × ℝ × ℝ → ℝ), IsT f → IsT g →
    B h (fun x => a * f x + b * g x) = a * B h f + b * B h g
  symm : ∀ f g, B f g = B g f
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ f g, IsT f → IsT g →
    |B f g| ≤ C * Real.sqrt (∫ x, f x ^ 2) * Real.sqrt (∫ x, g x ^ 2)
  trans : ∀ (a : ℝ × ℝ × ℝ) (f g : ℝ × ℝ × ℝ → ℝ), IsT f → IsT g →
    B (fun x => f (x - a)) (fun x => g (x - a)) = B f g
  rot1 : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → ∀ (f g : ℝ × ℝ × ℝ → ℝ), IsT f → IsT g →
    B (fun x => f (c * x.1 + s * x.2.1, -s * x.1 + c * x.2.1, x.2.2))
      (fun x => g (c * x.1 + s * x.2.1, -s * x.1 + c * x.2.1, x.2.2)) = B f g
  rot2 : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → ∀ (f g : ℝ × ℝ × ℝ → ℝ), IsT f → IsT g →
    B (fun x => f (c * x.1 + s * x.2.2, x.2.1, -s * x.1 + c * x.2.2))
      (fun x => g (c * x.1 + s * x.2.2, x.2.1, -s * x.1 + c * x.2.2)) = B f g
  spec : ∀ f, IsT f → tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2} → ∃ τ : Measure ℝ,
    IsFiniteMeasure τ ∧ τ (Iio m) = 0 ∧ ∀ t : ℝ, 0 ≤ t →
      B (fun x => f (x.1, x.2.1, -x.2.2)) (fun x => f (x - (0, 0, t))) =
        ∫ E, Real.exp (-t * E) ∂τ

section
variable {B : (ℝ × ℝ × ℝ → ℝ) → (ℝ × ℝ × ℝ → ℝ) → ℝ} {m : ℝ}

lemma Cov.superpose (hB : Cov B m) (h : ℝ × ℝ × ℝ → ℝ) (hh : IsT h)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ] (w : α → ℝ) (hw : Integrable w μ)
    (φ : α → ℝ × ℝ × ℝ) (hφ : Measurable φ) (ρ : ℝ × ℝ × ℝ → ℝ) (hρ : IsT ρ)
    (hG : IsT (fun x => ∫ u, w u * ρ (x - φ u) ∂μ)) :
    B h (fun x => ∫ u, w u * ρ (x - φ u) ∂μ) = ∫ u, w u * B h (fun x => ρ (x - φ u)) ∂μ := by
  obtain ⟨C, hC, hb⟩ := hB.bound
  exact functional_superpose (B h) (C * Real.sqrt (∫ x, h x ^ 2)) (hB.lin h hh)
    (fun f hf => hb h f hh hf) μ w hw φ hφ ρ hρ hG

/-- Smeared two-point function. -/
def Q (B : (ℝ × ℝ × ℝ → ℝ) → (ℝ × ℝ × ℝ → ℝ) → ℝ) (ρ : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  B ρ (fun x => ρ (x - z))

lemma Cov.shift_eq (hB : Cov B m) {ρ : ℝ × ℝ × ℝ → ℝ} (hρ : IsT ρ) (a b : ℝ × ℝ × ℝ) :
    B (fun x => ρ (x - a)) (fun x => ρ (x - b)) = Q B ρ (b - a) := by
  have := hB.trans a ρ (fun x => ρ (x - (b - a))) hρ (hρ.shift _)
  simp only [sub_sub, add_sub_cancel] at this
  exact this

lemma planar (a b : ℝ) : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c * a + s * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
    -s * a + c * b = 0 := by
  by_cases h : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨1, 0, by simp, by simp [ha, hb], by simp [hb]⟩
  · have hp : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    set r := Real.sqrt (a ^ 2 + b ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr hp
    have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hp.le
    refine ⟨a / r, b / r, ?_, ?_, ?_⟩
    · field_simp; exact hr2.symm
    · field_simp; exact hr2.symm
    · field_simp; ring

lemma Cov.Q_radial (hB : Cov B m) {ρ : ℝ × ℝ × ℝ → ℝ} {ε : ℝ} (hρ : Bump ρ ε)
    (z : ℝ × ℝ × ℝ) : Q B ρ z = Q B ρ (0, 0, n3 z) := by
  obtain ⟨c, s, hcs, h1, h2⟩ := planar z.1 z.2.1
  have step1 : Q B ρ z = Q B ρ (Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2), 0, z.2.2) := by
    have h3 := hB.rot1 c s hcs ρ (fun x => ρ (x - (Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2), 0, z.2.2)))
      hρ.test (hρ.test.shift _)
    unfold Q
    rw [← h3]
    congr 1
    · funext x
      refine hρ.radial _ _ ?_
      unfold n3
      congr 1
      simp only
      linear_combination (-(x.1 ^ 2 + x.2.1 ^ 2)) * hcs
    · funext x
      refine hρ.radial _ _ ?_
      unfold n3
      congr 1
      rw [← h1, ← h2]
      simp only [Prod.fst_sub, Prod.snd_sub]
      linear_combination (-((x.1 - z.1) ^ 2 + (x.2.1 - z.2.1) ^ 2)) * hcs
  rw [step1]
  set a := Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) with ha
  have ha2 : a ^ 2 = z.1 ^ 2 + z.2.1 ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨c, s, hcs, h1, h2⟩ := planar z.2.2 a
  have hn : Real.sqrt (z.2.2 ^ 2 + a ^ 2) = n3 z := by
    unfold n3; congr 1; rw [ha2]; ring
  rw [hn] at h1
  have h3 := hB.rot2 c (-s) (by simpa using hcs) ρ (fun x => ρ (x - (0, 0, n3 z)))
      hρ.test (hρ.test.shift _)
  unfold Q
  rw [← h3]
  congr 1
  · funext x
    refine hρ.radial _ _ ?_
    unfold n3
    congr 1
    simp only
    linear_combination (-(x.1 ^ 2 + x.2.2 ^ 2)) * hcs
  · funext x
    refine hρ.radial _ _ ?_
    rw [← h1]
    have h2' : (0:ℝ) = c * a + -s * z.2.2 := by linarith
    unfold n3
    congr 1
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
    linear_combination (-((x.1 - a) ^ 2 + (x.2.2 - z.2.2) ^ 2)) * hcs +
      (2 * (c * x.1 - s * x.2.2) - (c * a - s * z.2.2)) * h2'

lemma Cov.Q_cont (hB : Cov B m) {ρ : ℝ × ℝ × ℝ → ℝ} (hρ : IsT ρ) : Continuous (Q B ρ) := by
  obtain ⟨C, hC, hb⟩ := hB.bound
  obtain ⟨k, hk, hkl⟩ := riesz_kernel (B ρ) (C * Real.sqrt (∫ x, ρ x ^ 2)) (hB.lin ρ hρ)
    (fun f hf => hb ρ f hρ hf)
  have h1 : Q B ρ = MeasureTheory.convolution k (fun v => ρ (-v)) (ContinuousLinearMap.mul ℝ ℝ)
      volume := by
    funext z
    unfold Q
    rw [hkl _ (hρ.shift z)]
    unfold MeasureTheory.convolution
    simp
  rw [h1]
  refine HasCompactSupport.continuous_convolution_right _ ?_ ?_ ?_
  · exact hρ.2.comp_homeomorph (Homeomorph.neg _)
  · exact hk.locallyIntegrable (by norm_num)
  · exact hρ.1.continuous.comp continuous_neg

end

/-! ### Averages over large plane boxes -/

lemma haar2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- Averages over a large box in the plane converge to the full plane integral. -/
lemma plane_average (q χ : ℝ × ℝ → ℝ) (hq : Integrable q) (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ *
      ∫ v, χ (((n : ℝ) + 1)⁻¹ • v) * ∫ u, χ (((n : ℝ) + 1)⁻¹ • u) * q (v - u))
      atTop (𝓝 ((∫ v, χ v ^ 2) * ∫ w, q w)) := by
  have := haar2
  obtain ⟨M, hM⟩ := hχc.exists_bound_of_continuous hχ
  have hχi : Integrable χ := hχ.integrable_of_hasCompactSupport hχc
  let A : ℝ × ℝ → ℝ := fun z => ∫ v, χ v * χ (v - z)
  have hAc : Continuous A := by
    refine continuous_of_dominated (bound := fun v => M * ‖χ v‖) ?_ ?_ ?_ ?_
    · intro z
      exact (hχ.mul (hχ.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
    · intro z
      refine Eventually.of_forall fun v => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · exact hχi.norm.const_mul M
    · refine Eventually.of_forall fun v => ?_
      exact continuous_const.mul (hχ.comp (continuous_const.sub continuous_id))
  have hAb : ∀ z, ‖A z‖ ≤ M * ∫ v, ‖χ v‖ := by
    intro z
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hχi.norm.const_mul M) (Eventually.of_forall fun v => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have key : ∀ n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹ *
      ∫ v, χ (((n : ℝ) + 1)⁻¹ • v) * ∫ u, χ (((n : ℝ) + 1)⁻¹ • u) * q (v - u) =
      ∫ w, q w * A (((n : ℝ) + 1)⁻¹ • w) := by
    intro n
    set R : ℝ := (n : ℝ) + 1 with hR
    have hRp : 0 < R := by positivity
    have hsc : Continuous fun v : ℝ × ℝ => χ (R⁻¹ • v) := hχ.comp (continuous_const_smul _)
    have hsci : Integrable fun v : ℝ × ℝ => χ (R⁻¹ • v) :=
      hχi.comp_smul (inv_ne_zero hRp.ne')
    have e1 : ∀ v : ℝ × ℝ, ∫ u, χ (R⁻¹ • u) * q (v - u) = ∫ w, χ (R⁻¹ • (v - w)) * q w := by
      intro v
      rw [← integral_sub_left_eq_self (fun u => χ (R⁻¹ • u) * q (v - u)) volume v]
      simp
    simp_rw [e1, ← integral_const_mul]
    rw [integral_integral_swap]
    · refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only
      have e2 : ∀ v : ℝ × ℝ, (R ^ 2)⁻¹ * (χ (R⁻¹ • v) * (χ (R⁻¹ • (v - w)) * q w)) =
          (R ^ 2)⁻¹ * q w * (fun v' => χ v' * χ (v' - R⁻¹ • w)) (R⁻¹ • v) := by
        intro v
        simp only [smul_sub]
        ring
      simp_rw [e2]
      have hfr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
      have e3 := Measure.integral_comp_inv_smul (volume : Measure (ℝ × ℝ))
        (fun v' => χ v' * χ (v' - R⁻¹ • w)) R
      rw [hfr, abs_of_pos (by positivity), smul_eq_mul] at e3
      rw [integral_const_mul, e3]
      show _ = q w * ∫ v, χ v * χ (v - R⁻¹ • w)
      field_simp
    · have h1 : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (M * (R ^ 2)⁻¹) *
          (‖χ (R⁻¹ • p.1)‖ * ‖q p.2‖)) (volume.prod volume) :=
        (hsci.norm.mul_prod hq.norm).const_mul _
      refine h1.mono' ?_ (Eventually.of_forall fun p => ?_)
      · refine aestronglyMeasurable_const.mul ((hsc.aestronglyMeasurable.comp_fst).mul ?_)
        refine AEStronglyMeasurable.mul ?_ hq.1.comp_snd
        have hc3 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => χ (R⁻¹ • (p.1 - p.2)) :=
          hχ.comp (by fun_prop)
        exact hc3.aestronglyMeasurable
      · simp only [Function.uncurry, norm_mul]
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (R ^ 2)⁻¹)]
        have := hM (R⁻¹ • (p.1 - p.2))
        have h3 : 0 ≤ (R ^ 2)⁻¹ * (‖χ (R⁻¹ • p.1)‖ * ‖q p.2‖) := by positivity
        nlinarith
  simp_rw [key]
  have hA0 : A 0 = ∫ v, χ v ^ 2 := by
    simp only [A, sub_zero, pow_two]
  rw [← hA0, mul_comm, ← integral_mul_const]
  refine tendsto_integral_of_dominated_convergence (fun w => ‖q w‖ * (M * ∫ v, ‖χ v‖)) ?_ ?_ ?_ ?_
  · intro n
    exact hq.1.mul (hAc.comp (continuous_const_smul _)).aestronglyMeasurable
  · exact hq.norm.mul_const _
  · intro n
    refine Eventually.of_forall fun w => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hAb _) (norm_nonneg _)
  · refine Eventually.of_forall fun w => ?_
    refine Tendsto.const_mul _ ?_
    refine (hAc.tendsto 0).comp ?_
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using h1.smul_const w

/-! ### The plane integral of a radial function and its derivative -/

lemma radial_integrable (q : ℝ → ℝ) (h0 K m : ℝ) (hm : 0 < m) (hh0 : 0 < h0) (hq : Continuous q)
    (hb : ∀ r, h0 ≤ r → |q r| ≤ K * Real.exp (-m * r)) (h : ℝ) (hh : h0 ≤ h) :
    Integrable (fun p : ℝ × ℝ => q (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + h ^ 2))) := by
  have hexp : Integrable (fun x : ℝ => Real.exp (-(m/2) * |x|)) := by
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-(m/2) * x)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
    constructor
    · have h2 : IntegrableOn (fun x : ℝ => Real.exp ((m/2) * x)) (Iic 0) :=
        integrableOn_exp_mul_Iic (by linarith) 0
      refine h2.congr_fun (fun x hx => ?_) measurableSet_Iic
      simp only [abs_of_nonpos (mem_Iic.mp hx)]
      ring_nf
    · refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [abs_of_pos (mem_Ioi.mp hx)]
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb h0 le_rfl)) (Real.exp_pos _)
  have h1 : Integrable (fun p : ℝ × ℝ => K * (Real.exp (-(m/2) * |p.1|) * Real.exp (-(m/2) * |p.2|)))
      (volume.prod volume) := (hexp.mul_prod hexp).const_mul K
  refine h1.mono' (by fun_prop) (Eventually.of_forall fun p => ?_)
  have h2 : h0 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + h ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
  refine (hb _ h2).trans ?_
  rw [← Real.exp_add]
  have h3 : |p.1| ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + h ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg h, sq_nonneg p.2])
  have h4 : |p.2| ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + h ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg h, sq_nonneg p.1])
  gcongr
  nlinarith

lemma radial_integrable_line (q : ℝ → ℝ) (h0 K m : ℝ) (hm : 0 < m) (hh0 : 0 < h0) (hq : Continuous q)
    (hb : ∀ r, h0 ≤ r → |q r| ≤ K * Real.exp (-m * r)) (h : ℝ) (hh : h0 ≤ h) :
    IntegrableOn (fun u => u * q u) (Ioi h) := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb h0 le_rfl)) (Real.exp_pos _)
  have h1 : IntegrableOn (fun u : ℝ => (K * (2/m)) * Real.exp (-(m/2) * u)) (Ioi h) := by
    exact (integrableOn_exp_mul_Ioi (by linarith) h).const_mul _
  refine h1.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : h < u := hu
  have hu0 : 0 < u := by linarith
  rw [norm_mul, Real.norm_of_nonneg hu0.le]
  calc u * ‖q u‖ ≤ u * (K * Real.exp (-m * u)) := by
        gcongr; exact hb u (by linarith)
    _ = K * (2/m) * ((m/2*u) * Real.exp (-m*u)) := by field_simp
    _ ≤ K * (2/m) * (Real.exp (m/2*u) * Real.exp (-m*u)) := by
        gcongr
        linarith [Real.add_one_le_exp (m/2*u)]
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma plane_polar (q : ℝ → ℝ) (h0 K m : ℝ) (hm : 0 < m) (hh0 : 0 < h0) (hq : Continuous q)
    (hb : ∀ r, h0 ≤ r → |q r| ≤ K * Real.exp (-m * r)) (h : ℝ) (hh : h0 ≤ h) :
    ∫ p : ℝ × ℝ, q (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + h ^ 2)) =
      2 * Real.pi * ∫ u in Ioi h, u * q u := by
  have hhp : 0 < h := by linarith
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have e1 : ∀ p : ℝ × ℝ, p.1 • q (Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2
      + h ^ 2)) = (p.1 * q (Real.sqrt (p.1 ^ 2 + h ^ 2))) * (1:ℝ) := by
    intro p
    rw [polarCoord_symm_apply, smul_eq_mul, mul_one]
    congr 3
    simp only
    linear_combination (p.1 ^ 2) * (Real.sin_sq_add_cos_sq p.2)
  simp_rw [e1]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun r => r * q (Real.sqrt (r ^ 2 + h ^ 2)))
    (fun _ => (1:ℝ))]
  have e2 : ∫ _ in Ioo (-Real.pi) Real.pi, (1:ℝ) = 2 * Real.pi := by
    simp [Real.pi_pos.le]; ring
  rw [e2, mul_comm]
  congr 1
  -- substitution
  have hpos : ∀ r : ℝ, 0 < r ^ 2 + h ^ 2 := fun r => by positivity
  let f : ℝ → ℝ := fun r => Real.sqrt (r ^ 2 + h ^ 2)
  let f' : ℝ → ℝ := fun r => r / Real.sqrt (r ^ 2 + h ^ 2)
  have hf0 : f 0 = h := by simp [f, Real.sqrt_sq hhp.le]
  have hfc : Continuous f := by fun_prop
  have hfd : ∀ r, HasDerivAt f (f' r) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + h ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (h ^ 2)
    have h2 := h1.sqrt (hpos r).ne'
    convert h2 using 1
    simp only [f']
    field_simp
  have hle : ∀ r, h ≤ f r := fun r => Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])
  have hge : ∀ r, 0 ≤ r → r ≤ f r := fun r _ => Real.le_sqrt_of_sq_le (by nlinarith)
  have hmul : ∀ r, ((fun u => u * q u) ∘ f) r * f' r = r * q (Real.sqrt (r ^ 2 + h ^ 2)) := by
    intro r
    have := (Real.sqrt_pos.mpr (hpos r)).ne'
    simp only [Function.comp, f, f']
    field_simp
  have key := integral_comp_mul_deriv_Ioi (a := 0) (f := f) (f' := f') (g := fun u => u * q u)
    hfc.continuousOn (tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (0:ℝ)).mono hge) tendsto_id)
    (fun r _ => (hfd r).hasDerivWithinAt) (by fun_prop) ?_ ?_
  · rw [hf0] at key
    rw [← key]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ => (hmul r).symm
  · have h3 : IntegrableOn (fun u => u * q u) (Ici h) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (radial_integrable_line q h0 K m hm hh0 hq hb h hh)
    refine h3.mono_set ?_
    rintro _ ⟨r, -, rfl⟩
    exact hle r
  · have hK : 0 ≤ K :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb h0 le_rfl)) (Real.exp_pos _)
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have h1 : IntegrableOn (fun u : ℝ => (K * (2/m)) * Real.exp (-(m/2) * u)) (Ioi 0) := by
      exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
    refine Integrable.congr ?_ (Eventually.of_forall fun r => (hmul r).symm)
    refine h1.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (0:ℝ) < u := hu
    rw [norm_mul, Real.norm_of_nonneg hu0.le]
    calc u * ‖q (f u)‖ ≤ u * (K * Real.exp (-m * u)) := by
          gcongr
          refine (hb _ (hh.trans (hle u))).trans ?_
          have := hge u hu0.le
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hK
      _ = K * (2/m) * ((m/2*u) * Real.exp (-m*u)) := by field_simp
      _ ≤ K * (2/m) * (Real.exp (m/2*u) * Real.exp (-m*u)) := by
          gcongr
          linarith [Real.add_one_le_exp (m/2*u)]
      _ = _ := by rw [← Real.exp_add]; ring_nf

lemma plane_deriv (q : ℝ → ℝ) (h0 K m : ℝ) (hm : 0 < m) (hh0 : 0 < h0) (hq : Continuous q)
    (hb : ∀ r, h0 ≤ r → |q r| ≤ K * Real.exp (-m * r)) (h : ℝ) (hh : h0 < h) :
    HasDerivAt (fun h : ℝ => ∫ p : ℝ × ℝ, q (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + h ^ 2)))
      (-(2 * Real.pi * (h * q h))) h := by
  have hcont : Continuous (fun u => u * q u) := by fun_prop
  have hI := radial_integrable_line q h0 K m hm hh0 hq hb h0 le_rfl
  have h1 : (fun h : ℝ => ∫ p : ℝ × ℝ, q (Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + h ^ 2))) =ᶠ[𝓝 h]
      fun h => 2 * Real.pi * ((∫ u in Ioi h0, u * q u) - ∫ u in h0..h, u * q u) := by
    filter_upwards [lt_mem_nhds hh] with y hy
    rw [plane_polar q h0 K m hm hh0 hq hb y hy.le]
    congr 1
    rw [intervalIntegral.integral_of_le hy.le, eq_sub_iff_add_eq, add_comm,
      ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi hy.le)),
      Ioc_union_Ioi_eq_Ioi hy.le]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h1
  have h2 := (hcont.integral_hasStrictDerivAt h0 h).hasDerivAt
  have h3 := (h2.const_sub (∫ u in Ioi h0, u * q u)).const_mul (2 * Real.pi)
  convert h3 using 1
  ring

/-! ### Mass representation of the smeared two-point function -/

/-- Superposition of translates over a horizontal plane at height `s`. -/
noncomputable def plane (χ : ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ → ℝ) (s : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  ∫ u : ℝ × ℝ, χ u * ρ (x - (u.1, u.2, s))

lemma plane_test {χ : ℝ × ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    {ρ : ℝ × ℝ × ℝ → ℝ} (hρ : IsT ρ) (s : ℝ) : IsT (plane χ ρ s) := by
  have := haar2
  obtain ⟨R1, hR1⟩ := hχc.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨R2, hR2⟩ := hρ.2.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
  have z1 : ∀ u : ℝ × ℝ, R1 < ‖u‖ → χ u = 0 := by
    intro u hu
    by_contra h
    have := hR1 (subset_tsupport _ h)
    rw [mem_closedBall_zero_iff] at this
    linarith
  have z2 : ∀ x : ℝ × ℝ × ℝ, R2 < ‖x‖ → ρ x = 0 := by
    intro u hu
    by_contra h
    have := hR2 (subset_tsupport _ h)
    rw [mem_closedBall_zero_iff] at this
    linarith
  constructor
  · -- smoothness through the convolution lemma with parameter
    let g : ℝ → ℝ × ℝ → ℝ := fun p v => ρ (v.1, v.2, p - s)
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (univ ×ˢ univ) := by
      have : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g) := by
        have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ => (q.2.1, q.2.2, q.1 - s)) := by fun_prop
        exact hρ.1.comp h2
      exact this.contDiffOn
    have hcv := contDiffOn_convolution_right_with_param (μ := (volume : Measure (ℝ × ℝ)))
      (f := χ) (ContinuousLinearMap.mul ℝ ℝ) (g := g) isOpen_univ
      (isCompact_closedBall (0 : ℝ × ℝ) R2) (by
        intro p v _ hv
        refine z2 _ ?_
        have hv' : R2 < ‖v‖ := by simpa using hv
        refine hv'.trans_le ?_
        rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
        exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
      hχ.locallyIntegrable hg
    rw [univ_prod_univ, contDiffOn_univ] at hcv
    have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ × ℝ => (x.2.2, (x.1, x.2.1))) := by fun_prop
    have h4 := hcv.comp h3
    have h5 : plane χ ρ s = (fun q : ℝ × (ℝ × ℝ) => (MeasureTheory.convolution χ (g q.1)
        (ContinuousLinearMap.mul ℝ ℝ) volume) q.2) ∘ fun x : ℝ × ℝ × ℝ => (x.2.2, (x.1, x.2.1)) := by
      funext x
      simp only [plane, Function.comp, MeasureTheory.convolution, g]
      rfl
    rw [h5]
    exact h4
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ × ℝ) (R1 + R2 + |s|)) fun x hx => ?_
    have hx' : R1 + R2 + |s| < ‖x‖ := by simpa using hx
    refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : R1 < ‖u‖
    · simp [z1 u hu]
    · have h5 : ρ (x - (u.1, u.2, s)) = 0 := by
        refine z2 _ ?_
        have h6 : ‖((u.1, u.2, s) : ℝ × ℝ × ℝ)‖ ≤ ‖u‖ + |s| := by
          rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
          have a1 := abs_nonneg s
          have a2 := le_max_left ‖u.1‖ ‖u.2‖
          have a3 := le_max_right ‖u.1‖ ‖u.2‖
          have a4 := (norm_nonneg _).trans a2
          refine max_le (by linarith) (max_le (by linarith) ?_)
          simp only [Real.norm_eq_abs] at *
          linarith
        have h7 := norm_sub_norm_le x ((u.1, u.2, s) : ℝ × ℝ × ℝ)
        linarith [not_lt.mp hu]
      simp [h5]

lemma plane_tsupport {χ : ℝ × ℝ → ℝ} {ρ : ℝ × ℝ × ℝ → ℝ} {ε : ℝ} (hρ : Bump ρ ε) {s : ℝ}
    (hs : ε < s) : tsupport (plane χ ρ s) ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2} := by
  have h1 : tsupport (plane χ ρ s) ⊆ {x : ℝ × ℝ × ℝ | s - ε ≤ x.2.2} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
    intro x hx
    by_contra h
    rw [mem_ofPred_eq, not_le] at h
    apply hx
    refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
    have h2 : ρ (x - (u.1, u.2, s)) = 0 := by
      refine hρ.supp _ (lt_of_lt_of_le ?_ (abs3_le_n3 _))
      simp only [Prod.snd_sub]
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    simp [h2]
  intro x hx
  have := h1 hx
  simp only [mem_ofPred_eq] at this ⊢
  linarith

section
variable {B : (ℝ × ℝ × ℝ → ℝ) → (ℝ × ℝ × ℝ → ℝ) → ℝ} {m : ℝ}

lemma Cov.plane_form (hB : Cov B m) {χ : ℝ × ℝ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) {ρ : ℝ × ℝ × ℝ → ℝ} (hρ : IsT ρ) (s1 s2 : ℝ) :
    B (plane χ ρ s1) (plane χ ρ s2) =
      ∫ v : ℝ × ℝ, χ v * ∫ u : ℝ × ℝ, χ u * Q B ρ (v.1 - u.1, v.2 - u.2, s2 - s1) := by
  have hχi : Integrable χ := hχ.integrable_of_hasCompactSupport hχc
  have h1 := hB.superpose (plane χ ρ s1) (plane_test hχ hχc hρ s1) volume χ hχi
    (fun u => (u.1, u.2, s2)) (by fun_prop) ρ hρ (plane_test hχ hχc hρ s2)
  refine h1.trans (integral_congr_ae (Eventually.of_forall fun v => ?_))
  simp only
  congr 1
  rw [hB.symm]
  have h2 := hB.superpose (fun x => ρ (x - (v.1, v.2, s2))) (hρ.shift _) volume χ hχi
    (fun u => (u.1, u.2, s1)) (by fun_prop) ρ hρ (plane_test hχ hχc hρ s1)
  refine h2.trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
  simp only
  rw [hB.symm, hB.shift_eq hρ]
  rfl

/-- Laplace representation of the plane-averaged form. -/
lemma Cov.plane_spec (hB : Cov B m) {χ : ℝ × ℝ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) {ρ : ℝ × ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hρ : Bump ρ ε) :
    ∃ τ : Measure ℝ, IsFiniteMeasure τ ∧ τ (Iio m) = 0 ∧ ∀ t : ℝ, 0 ≤ t →
      ∫ v : ℝ × ℝ, χ v * ∫ u : ℝ × ℝ, χ u * Q B ρ (v.1 - u.1, v.2 - u.2, 4 * ε + t) =
        ∫ E, Real.exp (-t * E) ∂τ := by
  obtain ⟨τ, h1, h2, h3⟩ := hB.spec (plane χ ρ (2 * ε)) (plane_test hχ hχc hρ.test _)
    (plane_tsupport hρ (by linarith))
  refine ⟨τ, h1, h2, fun t ht => ?_⟩
  rw [← h3 t ht]
  have e1 : (fun x : ℝ × ℝ × ℝ => plane χ ρ (2 * ε) (x.1, x.2.1, -x.2.2)) =
      plane χ ρ (-(2 * ε)) := by
    funext x
    unfold plane
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    congr 1
    refine hρ.radial _ _ ?_
    unfold n3
    congr 1
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  have e2 : (fun x : ℝ × ℝ × ℝ => plane χ ρ (2 * ε) (x - (0, 0, t))) =
      plane χ ρ (2 * ε + t) := by
    funext x
    unfold plane
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    congr 2
    ext <;> simp
    ring
  rw [e1, e2, hB.plane_form hχ hχc hρ.test]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  congr 3
  ring_nf

lemma exp_integrable_of_finite {τ : Measure ℝ} [IsFiniteMeasure τ] (hm : 0 < m)
    (hτ : τ (Iio m) = 0) {t : ℝ} (ht : 0 ≤ t) : Integrable (fun E => Real.exp (-t * E)) τ := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hτ] with x hx
  have hx' : m ≤ x := not_lt.mp hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith [hm.le.trans hx']

lemma Cov.Q_decay (hB : Cov B m) {ρ : ℝ × ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hρ : Bump ρ ε) :
    ∃ K : ℝ, ∀ r, 4 * ε ≤ r → |Q B ρ (0, 0, r)| ≤ K * Real.exp (-m * r) := by
  have hsupp : tsupport (fun x => ρ (x - (0, 0, 2 * ε))) ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2} := by
    have h1 : tsupport (fun x => ρ (x - (0, 0, 2 * ε))) ⊆ {x : ℝ × ℝ × ℝ | ε ≤ x.2.2} := by
      refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
      intro x hx
      by_contra h
      rw [mem_ofPred_eq, not_le] at h
      apply hx
      refine hρ.supp _ (lt_of_lt_of_le ?_ (abs3_le_n3 _))
      simp only [Prod.snd_sub]
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    intro x hx
    have := h1 hx
    simp only [mem_ofPred_eq] at this ⊢
    linarith
  obtain ⟨τ, h1, h2, h3⟩ := hB.spec _ (hρ.test.shift (0, 0, 2 * ε)) hsupp
  refine ⟨τ.real univ * Real.exp (m * (4 * ε)), fun r hr => ?_⟩
  have ht : 0 ≤ r - 4 * ε := by linarith
  have h4 := h3 (r - 4 * ε) ht
  have e1 : (fun x : ℝ × ℝ × ℝ => ρ ((x.1, x.2.1, -x.2.2) - (0, 0, 2 * ε))) =
      fun x => ρ (x - (0, 0, -(2 * ε))) := by
    funext x
    refine hρ.radial _ _ ?_
    unfold n3
    congr 1
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  have e2 : (fun x : ℝ × ℝ × ℝ => ρ (x - (0, 0, r - 4 * ε) - (0, 0, 2 * ε))) =
      fun x => ρ (x - (0, 0, r - 2 * ε)) := by
    funext x
    congr 1
    ext <;> simp
    ring
  rw [e1, e2, hB.shift_eq hρ.test] at h4
  have e3 : ((0, 0, r - 2 * ε) - (0, 0, -(2 * ε)) : ℝ × ℝ × ℝ) = (0, 0, r) := by
    ext <;> simp
  rw [e3] at h4
  rw [h4, ← Real.norm_eq_abs]
  have h5 : ‖∫ E, Real.exp (-(r - 4 * ε) * E) ∂τ‖ ≤ ∫ E, Real.exp (-m * (r - 4 * ε)) ∂τ := by
    refine norm_integral_le_of_norm_le (integrable_const _) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h2] with x hx
    have hx' : m ≤ x := not_lt.mp hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  refine h5.trans ?_
  rw [integral_const, smul_eq_mul, mul_assoc, ← Real.exp_add]
  refine le_of_eq ?_
  congr 2
  ring

lemma exists_window : ∃ χ : ℝ × ℝ → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ ∫ v, χ v ^ 2 = 1 := by
  have := haar2
  let g : ℝ × ℝ → ℝ := fun v => max 0 (1 - ‖v‖)
  have hg : Continuous g := by fun_prop
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) 1) fun x hx => ?_
    have hx' : 1 < ‖x‖ := by simpa using hx
    exact max_eq_left (by linarith)
  have hpos : 0 < ∫ v, g v ^ 2 := by
    have h1 : HasCompactSupport (fun v => g v ^ 2) := by
      simp_rw [pow_two]; exact hgc.mul_left
    refine (hg.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero h1
      (fun v => sq_nonneg _) (x := 0) ?_
    simp [g]
  set a := ∫ v, g v ^ 2 with ha
  refine ⟨fun v => (Real.sqrt a)⁻¹ * g v, by fun_prop, hgc.mul_left, ?_⟩
  simp_rw [mul_pow]
  rw [integral_const_mul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Laplace representation of the full plane integral. -/
lemma Cov.plane_laplace (hB : Cov B m) (hm : 0 < m) {ρ : ℝ × ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hρ : Bump ρ ε) :
    ∃ τ : Measure ℝ, IsLocallyFiniteMeasure τ ∧ τ (Iio m) = 0 ∧
      (∀ r : ℝ, 0 < r → Integrable (fun E => Real.exp (-r * E)) τ) ∧
      ∀ t : ℝ, 0 < t → ∫ p : ℝ × ℝ, Q B ρ (0, 0, Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + (4 * ε + t) ^ 2)) =
        ∫ E, Real.exp (-t * E) ∂τ := by
  obtain ⟨K, hK⟩ := hB.Q_decay hε hρ
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_window
  have hqc : Continuous fun r => Q B ρ (0, 0, r) := (hB.Q_cont hρ.test).comp (by fun_prop)
  let χn : ℕ → ℝ × ℝ → ℝ := fun n v => χ (((n : ℝ) + 1)⁻¹ • v)
  have hn0 : ∀ n : ℕ, (0:ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hχn : ∀ n, Continuous (χn n) := fun n => hχ.comp (continuous_const_smul _)
  have hχnc : ∀ n, HasCompactSupport (χn n) := fun n =>
    hχc.comp_smul (inv_ne_zero (hn0 n).ne')
  choose τ hτf hτm hτ using fun n => hB.plane_spec (hχn n) (hχnc n) hε hρ
  let μ : ℕ → Measure ℝ := fun n => ENNReal.ofReal ((((n : ℝ) + 1) ^ 2)⁻¹) • τ n
  let H : ℝ → ℝ := fun h => ∫ p : ℝ × ℝ, Q B ρ (0, 0, Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + h ^ 2))
  have hint : ∀ n t, 0 ≤ t → Integrable (fun E => Real.exp (-t * E)) (μ n) := by
    intro n t ht
    have := hτf n
    exact (exp_integrable_of_finite hm (hτm n) ht).smul_measure ENNReal.ofReal_ne_top
  have hlim : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun n => ∫ E, Real.exp (-t * E) ∂(μ n)) atTop (𝓝 (H (4 * ε + t))) := by
    intro t ht
    have h1 := plane_average (fun w => Q B ρ (0, 0, Real.sqrt (w.1 ^ 2 + w.2 ^ 2 + (4 * ε + t) ^ 2)))
      χ (radial_integrable (fun r => Q B ρ (0, 0, r)) (4 * ε) K m hm (by linarith) hqc hK
        (4 * ε + t) (by linarith)) hχ hχc
    rw [hχ1, one_mul] at h1
    refine h1.congr fun n => ?_
    simp only [μ]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← hτ n t ht]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    rw [hB.Q_radial hρ (v.1 - u.1, v.2 - u.2, 4 * ε + t)]
    rfl
  obtain ⟨σ, h1, h2, h3, h4⟩ := vague_compact (Ultrafilter.of (atTop : Filter ℕ)) μ m
    (fun n => by simp only [μ, Measure.smul_apply, hτm n, smul_zero])
    (fun r hr => ⟨H (4 * ε + r) + 1, by
      have h5 := (hlim r hr.le).eventually (ge_mem_nhds (lt_add_one _))
      exact (Ultrafilter.of_le (atTop : Filter ℕ)) (h5.mono fun n hn => ⟨hint n r hr.le, hn⟩)⟩)
  refine ⟨σ, h1, h2, h3, fun t ht => ?_⟩
  have h5 := h4 (fun E => Real.exp (-t * E)) 1 t ht (by fun_prop) (fun x _ => by
    rw [one_mul, abs_of_pos (Real.exp_pos _)])
  exact tendsto_nhds_unique ((hlim t ht.le).mono_left (Ultrafilter.of_le _)) h5

/-- Mass representation of the smeared two-point function. -/
lemma Cov.Q_rep (hB : Cov B m) (hm : 0 < m) {ρ : ℝ × ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hρ : Bump ρ ε) :
    ∃ σ : Measure ℝ, SFinite σ ∧ σ (Iio m) = 0 ∧ ∀ r : ℝ, 4 * ε < r →
      Integrable (fun E => Real.exp (-r * E)) σ ∧
      Q B ρ (0, 0, r) = ∫ E, Real.exp (-E * r) / (4 * Real.pi * r) ∂σ := by
  obtain ⟨K, hK⟩ := hB.Q_decay hε hρ
  obtain ⟨τ, hτl, hτm, hτi, hτ⟩ := hB.plane_laplace hm hε hρ
  have hqc : Continuous fun r => Q B ρ (0, 0, r) := (hB.Q_cont hρ.test).comp (by fun_prop)
  have hae : ∀ᵐ E ∂τ, 0 ≤ E := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hτm] with x hx
    exact hm.le.trans (not_lt.mp hx)
  have hdm : Measurable fun E : ℝ => ENNReal.ofReal (2 * E * Real.exp (4 * ε * E)) := by fun_prop
  refine ⟨τ.withDensity fun E => ENNReal.ofReal (2 * E * Real.exp (4 * ε * E)), inferInstance,
    withDensity_absolutelyContinuous _ _ hτm, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hsub : Iio (0:ℝ) ⊆ interior (ProbabilityTheory.integrableExpSet id τ) := by
    refine interior_maximal ?_ isOpen_Iio
    intro t ht
    have := hτi (-t) (by simpa using ht)
    simpa [ProbabilityTheory.integrableExpSet] using this
  have hmem : -(r - 4 * ε) ∈ interior (ProbabilityTheory.integrableExpSet id τ) :=
    hsub (by simp only [mem_Iio]; linarith)
  have hEi : Integrable (fun E => E * Real.exp (-(r - 4 * ε) * E)) τ := by
    simpa using ProbabilityTheory.integrable_pow_mul_exp_of_mem_interior_integrableExpSet hmem 1
  -- derivative computed in two ways
  have d1 := plane_deriv (fun r => Q B ρ (0, 0, r)) (4 * ε) K m hm (by linarith) hqc hK r hr
  have d2 : HasDerivAt (fun h => ProbabilityTheory.mgf id τ (-(h - 4 * ε)))
      (-(∫ E, E * Real.exp (-(r - 4 * ε) * E) ∂τ)) r := by
    have h1 := ProbabilityTheory.hasDerivAt_mgf hmem
    have h2 : HasDerivAt (fun h : ℝ => -(h - 4 * ε)) (-1) r :=
      ((hasDerivAt_id r).sub_const (4 * ε)).neg
    have h3 := h1.comp r h2
    have h4 : HasDerivAt (fun h => ProbabilityTheory.mgf id τ (-(h - 4 * ε)))
        ((∫ x, (fun E => id E * Real.exp (-(r - 4 * ε) * id E)) x ∂τ) * -1) r := h3
    refine h4.congr_deriv ?_
    simp
  have d3 : HasDerivAt (fun h : ℝ => ∫ p : ℝ × ℝ, Q B ρ (0, 0, Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + h ^ 2)))
      (-(∫ E, E * Real.exp (-(r - 4 * ε) * E) ∂τ)) r := by
    refine d2.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with h hh
    have h4 := hτ (h - 4 * ε) (by linarith)
    rw [add_sub_cancel] at h4
    rw [h4]
    simp [ProbabilityTheory.mgf]
  have d4 := d1.unique d3
  have hpt : ∀ᵐ E ∂τ, (ENNReal.ofReal (2 * E * Real.exp (4 * ε * E))).toReal =
      2 * E * Real.exp (4 * ε * E) := by
    filter_upwards [hae] with E hE
    exact ENNReal.toReal_ofReal (by positivity)
  have hexp : ∀ E, Real.exp (4 * ε * E) * Real.exp (-r * E) = Real.exp (-(r - 4 * ε) * E) := by
    intro E
    rw [← Real.exp_add]; ring_nf
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' hdm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (hEi.const_mul 2).congr ?_
    filter_upwards [hpt] with E hE
    rw [hE, smul_eq_mul, ← hexp]
    ring
  · rw [integral_withDensity_eq_integral_toReal_smul hdm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have e1 : ∫ E, (ENNReal.ofReal (2 * E * Real.exp (4 * ε * E))).toReal •
        (Real.exp (-E * r) / (4 * Real.pi * r)) ∂τ =
        ∫ E, (2 * Real.pi * r)⁻¹ * (E * Real.exp (-(r - 4 * ε) * E)) ∂τ := by
      refine integral_congr_ae ?_
      filter_upwards [hpt] with E hE
      rw [hE, smul_eq_mul, ← hexp, show -E * r = -r * E by ring]
      have := Real.pi_pos.ne'
      field_simp
      ring
    rw [e1, integral_const_mul, ← neg_inj.mp d4]
    have := Real.pi_pos.ne'
    field_simp

end

/-! ### Removal of the smearing -/

/-- Smearing by a bump. -/
noncomputable def cv (f ρ : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  ∫ u : ℝ × ℝ × ℝ, f u * ρ (x - u)

lemma cv_test {f ρ : ℝ × ℝ × ℝ → ℝ} (hf : IsT f) (hρ : IsT ρ) : IsT (cv f ρ) := by
  have hl : LocallyIntegrable f volume := hf.1.continuous.locallyIntegrable
  have h2 := HasCompactSupport.contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hρ.2 hl hρ.1
  have h3 := HasCompactSupport.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) hf.2 hρ.2
  have h1 : cv f ρ = MeasureTheory.convolution f ρ (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext x; simp [cv, MeasureTheory.convolution]
  constructor
  · convert h2 using 1
  · convert h3 using 1

lemma cv_close {f : ℝ × ℝ × ℝ → ℝ} (hf : IsT f) :
    ∃ V : ℝ, ∀ η : ℝ, 0 < η → ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ (ε : ℝ) (ρ : ℝ × ℝ × ℝ → ℝ), ε ≤ ε0 → Bump ρ ε →
      ∫ x, (cv f ρ x - f x) ^ 2 ≤ η ^ 2 * V := by
  obtain ⟨R, hR⟩ := hf.2.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
  have z1 : ∀ u : ℝ × ℝ × ℝ, R < ‖u‖ → f u = 0 := by
    intro u hu
    by_contra h
    have := hR (subset_tsupport _ h)
    rw [mem_closedBall_zero_iff] at this
    linarith
  refine ⟨volume.real (Metric.closedBall (0 : ℝ × ℝ × ℝ) (R + 1)), fun η hη => ?_⟩
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.mp
    (hf.2.uniformContinuous_of_continuous hf.1.continuous) η hη
  refine ⟨min (δ / 2) 1, by positivity, fun ε ρ hε hρ => ?_⟩
  have hεδ : ε < δ := by linarith [hε.trans (min_le_left _ _)]
  have hε1 : ε ≤ 1 := hε.trans (min_le_right _ _)
  have hρ0 : ∀ x, ε < ‖x‖ → ρ x = 0 := fun x hx => hρ.supp x (hx.trans_le (norm_le_n3 x))
  have hρi : Integrable ρ := (hρ.test.1.continuous).integrable_of_hasCompactSupport hρ.test.2
  have hρxi : ∀ x, Integrable fun u => ρ (x - u) := fun x => hρi.comp_sub_left x
  have hρx1 : ∀ x, ∫ u, ρ (x - u) = 1 := fun x => by
    rw [integral_sub_left_eq_self ρ volume x]; exact hρ.mass
  have hfi : ∀ x, Integrable fun u => f u * ρ (x - u) := fun x => by
    have h1 : Continuous fun u => f u * ρ (x - u) :=
      hf.1.continuous.mul (hρ.test.1.continuous.comp (by fun_prop))
    exact h1.integrable_of_hasCompactSupport hf.2.mul_right
  have hpt : ∀ x, |cv f ρ x - f x| ≤ η := by
    intro x
    have h1 : cv f ρ x - f x = ∫ u, (f u - f x) * ρ (x - u) := by
      simp_rw [sub_mul]
      rw [integral_sub (hfi x) ((hρxi x).const_mul _), integral_const_mul, hρx1, mul_one]
      rfl
    rw [h1, ← Real.norm_eq_abs]
    have h2 : ‖∫ u, (f u - f x) * ρ (x - u)‖ ≤ ∫ u, η * ρ (x - u) := by
      refine norm_integral_le_of_norm_le ((hρxi x).const_mul η) (Eventually.of_forall fun u => ?_)
      by_cases hu : ε < ‖x - u‖
      · simp [hρ0 _ hu]
      · rw [norm_mul, Real.norm_of_nonneg (hρ.nonneg _)]
        refine mul_le_mul_of_nonneg_right ?_ (hρ.nonneg _)
        have := @hδf u x (by rw [dist_comm, dist_eq_norm]; linarith [not_lt.mp hu])
        rw [Real.dist_eq] at this
        exact this.le
    rwa [integral_const_mul, hρx1, mul_one] at h2
  have hz : ∀ x : ℝ × ℝ × ℝ, x ∉ Metric.closedBall (0 : ℝ × ℝ × ℝ) (R + 1) →
      (cv f ρ x - f x) ^ 2 = 0 := by
    intro x hx
    have hx' : R + 1 < ‖x‖ := by simpa using hx
    have h1 : cv f ρ x = 0 := by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
      by_cases hu : R < ‖u‖
      · simp [z1 u hu]
      · have := norm_sub_norm_le x u
        simp [hρ0 (x - u) (by linarith [not_lt.mp hu])]
    rw [h1, z1 x (by linarith)]; simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, mul_comm, ← smul_eq_mul,
    ← setIntegral_const]
  have hc : Continuous fun x => (cv f ρ x - f x) ^ 2 :=
    ((cv_test hf hρ.test).1.continuous.sub hf.1.continuous).pow 2
  have hK : IsCompact (Metric.closedBall (0 : ℝ × ℝ × ℝ) (R + 1)) := isCompact_closedBall _ _
  refine setIntegral_mono_on (hc.continuousOn.integrableOn_compact hK)
    (integrableOn_const hK.measure_lt_top.ne) measurableSet_closedBall fun x _ => ?_
  exact sq_le_sq' (by linarith [(abs_le.mp (hpt x)).1]) (abs_le.mp (hpt x)).2

lemma cv_tendsto {f : ℝ × ℝ × ℝ → ℝ} (hf : IsT f) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (ρ : ℕ → ℝ × ℝ × ℝ → ℝ) (hρ : ∀ n, Bump (ρ n) (ε n)) :
    Tendsto (fun n => Real.sqrt (∫ x, (cv f (ρ n) x - f x) ^ 2)) atTop (𝓝 0) := by
  obtain ⟨V, hV⟩ := cv_close hf
  rw [← Real.sqrt_zero]
  refine (Real.continuous_sqrt.tendsto 0).comp ?_
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hpos : 0 < δ / (2 * (|V| + 1)) := by positivity
  obtain ⟨ε0, h0, h1⟩ := hV (Real.sqrt (δ / (2 * (|V| + 1)))) (Real.sqrt_pos.mpr hpos)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hε) ε0 h0
  refine ⟨N, fun n hn => ?_⟩
  have h2 := h1 (ε n) (ρ n) (by
    have := hN n hn
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le) (hρ n)
  rw [Real.sq_sqrt hpos.le] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  refine h2.trans_lt ?_
  calc δ / (2 * (|V| + 1)) * V ≤ δ / (2 * (|V| + 1)) * (|V| + 1) := by
        gcongr; linarith [le_abs_self V]
    _ = δ / 2 := by field_simp
    _ < δ := by linarith

section
variable {B : (ℝ × ℝ × ℝ → ℝ) → (ℝ × ℝ × ℝ → ℝ) → ℝ} {m : ℝ}

lemma Cov.cv_lim (hB : Cov B m) {f g : ℝ × ℝ × ℝ → ℝ} (hf : IsT f) (hg : IsT g)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (ρ : ℕ → ℝ × ℝ × ℝ → ℝ) (hρ : ∀ n, Bump (ρ n) (ε n)) :
    Tendsto (fun n => B (cv f (ρ n)) (cv g (ρ n))) atTop (𝓝 (B f g)) := by
  obtain ⟨C, hC, hb⟩ := hB.bound
  have ha := cv_tendsto hf ε hε ρ hρ
  have hb' := cv_tendsto hg ε hε ρ hρ
  set a : ℕ → ℝ := fun n => Real.sqrt (∫ x, (cv f (ρ n) x - f x) ^ 2)
  set b : ℕ → ℝ := fun n => Real.sqrt (∫ x, (cv g (ρ n) x - g x) ^ 2)
  set F := Real.sqrt (∫ x, f x ^ 2)
  set G := Real.sqrt (∫ x, g x ^ 2)
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun n => C * a n * b n + C * a n * G + C * F * b n) atTop (𝓝 0) := by
    have h1 := ((ha.const_mul C).mul hb').add ((ha.const_mul C).mul_const G)
    have h2 := h1.add (hb'.const_mul (C * F))
    simpa using h2
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hlim
  have hfn := cv_test hf (hρ n).test
  have hgn := cv_test hg (hρ n).test
  have hdf : IsT fun x => cv f (ρ n) x - f x := by
    have := hfn.lin hf 1 (-1)
    simpa [sub_eq_add_neg] using this
  have hdg : IsT fun x => cv g (ρ n) x - g x := by
    have := hgn.lin hg 1 (-1)
    simpa [sub_eq_add_neg] using this
  have l1 : ∀ h, IsT h → B h (cv g (ρ n)) = B h (fun x => cv g (ρ n) x - g x) + B h g := by
    intro h hh
    have := hB.lin h hh 1 1 _ g hdg hg
    simpa using this
  have l2 : ∀ h, IsT h → B (cv f (ρ n)) h = B (fun x => cv f (ρ n) x - f x) h + B f h := by
    intro h hh
    have := hB.lin h hh 1 1 _ f hdf hf
    rw [hB.symm, hB.symm _ h, hB.symm f h]
    simpa using this
  have e : B (cv f (ρ n)) (cv g (ρ n)) - B f g =
      B (fun x => cv f (ρ n) x - f x) (fun x => cv g (ρ n) x - g x) +
      B (fun x => cv f (ρ n) x - f x) g + B f (fun x => cv g (ρ n) x - g x) := by
    rw [l2 _ hgn, l1 _ hdf, l1 _ hf]; ring
  rw [Real.dist_eq, e]
  refine (abs_add_three _ _ _).trans ?_
  exact add_le_add (add_le_add (hb _ _ hdf hdg) (hb _ _ hdf hg)) (hb _ _ hf hdg)

lemma Cov.cv_form (hB : Cov B m) {f g ρ : ℝ × ℝ × ℝ → ℝ} {ε : ℝ} (hf : IsT f) (hg : IsT g)
    (hρ : Bump ρ ε) :
    B (cv f ρ) (cv g ρ) = ∫ x, ∫ y, f x * g y * Q B ρ (0, 0, n3 (x - y)) := by
  have hfi : Integrable f := hf.1.continuous.integrable_of_hasCompactSupport hf.2
  have hgi : Integrable g := hg.1.continuous.integrable_of_hasCompactSupport hg.2
  rw [hB.symm]
  have h1 := hB.superpose (cv g ρ) (cv_test hg hρ.test) volume f hfi id measurable_id ρ hρ.test
    (cv_test hf hρ.test)
  refine h1.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only
  rw [hB.symm]
  have h2 := hB.superpose (fun y => ρ (y - x)) (hρ.test.shift _) volume g hgi id measurable_id ρ
    hρ.test (cv_test hg hρ.test)
  have h3 : B (fun y => ρ (y - id x)) (cv g ρ) = ∫ y, g y * B (fun z => ρ (z - x))
    (fun z => ρ (z - id y)) := h2
  rw [h3, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [id]
  rw [hB.shift_eq hρ.test, hB.Q_radial hρ, ← n3_neg (y - x), neg_sub, mul_assoc]

end

/-- The mass-smearing function `Φ(λ)`. -/
noncomputable def Ph (f g : ℝ × ℝ × ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), f p.1 * g p.2 *
    (Real.exp (-lam * n3 (p.1 - p.2)) / (4 * Real.pi * n3 (p.1 - p.2)))

section
variable {f g : ℝ × ℝ × ℝ → ℝ} {d m : ℝ}

lemma ph_pt (hd : 0 < d) (hsep : ∀ x y, f x ≠ 0 → g y ≠ 0 → d ≤ n3 (x - y))
    {lam : ℝ} (hl : 0 ≤ lam) (p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    ‖f p.1 * g p.2 * (Real.exp (-lam * n3 (p.1 - p.2)) / (4 * Real.pi * n3 (p.1 - p.2)))‖ ≤
      ‖f p.1‖ * ‖g p.2‖ * ((4 * Real.pi * d)⁻¹ * Real.exp (-d * lam)) := by
  have hpi := Real.pi_pos
  by_cases h1 : f p.1 = 0
  · simp [h1]
  by_cases h2 : g p.2 = 0
  · simp [h2]
  have h3 := hsep _ _ h1 h2
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h4 : 0 < n3 (p.1 - p.2) := hd.trans_le h3
  rw [Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
  · gcongr
  · refine Real.exp_le_exp.mpr ?_
    nlinarith

lemma fg_int (hf : IsT f) (hg : IsT g) :
    Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => ‖f p.1‖ * ‖g p.2‖) := by
  have hfi : Integrable f := hf.1.continuous.integrable_of_hasCompactSupport hf.2
  have hgi : Integrable g := hg.1.continuous.integrable_of_hasCompactSupport hg.2
  exact hfi.norm.mul_prod hgi.norm

lemma ph_meas (hf : IsT f) (hg : IsT g) : Measurable
    (fun q : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × ℝ => f q.1.1 * g q.1.2 *
      (Real.exp (-q.2 * n3 (q.1.1 - q.1.2)) / (4 * Real.pi * n3 (q.1.1 - q.1.2)))) := by
  have h1 := hf.1.continuous.measurable
  have h2 := hg.1.continuous.measurable
  have h3 := n3_cont.measurable
  fun_prop

lemma ph_bound (hm : 0 < m) (hf : IsT f) (hg : IsT g) (hd : 0 < d)
    (hsep : ∀ x y, f x ≠ 0 → g y ≠ 0 → d ≤ n3 (x - y)) :
    ∃ C : ℝ, ∀ lam, m ≤ lam → |Ph f g lam| ≤ C * Real.exp (-d * lam) := by
  refine ⟨(∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ‖f p.1‖ * ‖g p.2‖) * (4 * Real.pi * d)⁻¹,
    fun lam hl => ?_⟩
  rw [mul_assoc, ← integral_mul_const, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le ((fg_int hf hg).mul_const _)
    (Eventually.of_forall (ph_pt hd hsep (hm.le.trans hl)))

lemma ph_cont (hm : 0 < m) (hf : IsT f) (hg : IsT g) (hd : 0 < d)
    (hsep : ∀ x y, f x ≠ 0 → g y ≠ 0 → d ≤ n3 (x - y)) : ContinuousOn (Ph f g) (Ici m) := by
  refine continuousOn_of_dominated (bound := fun p => ‖f p.1‖ * ‖g p.2‖ * (4 * Real.pi * d)⁻¹)
    ?_ ?_ ((fg_int hf hg).mul_const _) ?_
  · intro lam _
    exact ((ph_meas hf hg).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · intro lam hl
    have hl0 : 0 ≤ lam := hm.le.trans hl
    refine Eventually.of_forall fun p => (ph_pt hd hsep hl0 p).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_of_le_one_right (by have := Real.pi_pos; positivity) ?_
    rw [Real.exp_le_one_iff]; nlinarith
  · exact Eventually.of_forall fun p => by fun_prop

lemma ph_swap (hm : 0 < m) (hf : IsT f) (hg : IsT g) (hd : 0 < d)
    (hsep : ∀ x y, f x ≠ 0 → g y ≠ 0 → d ≤ n3 (x - y)) (σ : Measure ℝ) [SFinite σ]
    (hσ : σ (Iio m) = 0) (hσd : Integrable (fun lam => Real.exp (-d * lam)) σ) :
    Integrable (Ph f g) σ ∧ ∫ lam, Ph f g lam ∂σ =
      ∫ x, ∫ y, f x * g y *
        ∫ lam, Real.exp (-lam * n3 (x - y)) / (4 * Real.pi * n3 (x - y)) ∂σ := by
  have hae : ∀ᵐ lam ∂σ, 0 ≤ lam := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hσ] with x hx
    exact hm.le.trans (not_lt.mp hx)
  have hI : Integrable (fun q : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × ℝ => f q.1.1 * g q.1.2 *
      (Real.exp (-q.2 * n3 (q.1.1 - q.1.2)) / (4 * Real.pi * n3 (q.1.1 - q.1.2))))
      ((volume : Measure ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))).prod σ) := by
    refine ((fg_int hf hg).mul_prod (hσd.const_mul (4 * Real.pi * d)⁻¹)).mono'
      (ph_meas hf hg).aestronglyMeasurable ?_
    have h1 : ∀ᵐ q ∂((volume : Measure ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))).prod σ), 0 ≤ q.2 :=
      Measure.quasiMeasurePreserving_snd.ae hae
    filter_upwards [h1] with q hq
    exact ph_pt hd hsep hq q.1
  refine ⟨hI.integral_prod_right, ?_⟩
  have h2 := integral_integral_swap (f := fun (p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (lam : ℝ) =>
    f p.1 * g p.2 * (Real.exp (-lam * n3 (p.1 - p.2)) / (4 * Real.pi * n3 (p.1 - p.2)))) hI
  have h3 : ∫ lam, Ph f g lam ∂σ = _ := h2.symm
  rw [h3]
  have h4 := hI.integral_prod_left
  rw [Measure.volume_eq_prod] at h4 ⊢
  rw [integral_prod _ h4]
  simp_rw [integral_const_mul]

end

section
variable {B : (ℝ × ℝ × ℝ → ℝ) → (ℝ × ℝ × ℝ → ℝ) → ℝ} {m : ℝ}

/-- Mass representation of the unsmeared form at positive distance. -/
lemma Cov.mass_rep (hB : Cov B m) (hm : 0 < m)
    (hrep : ∀ (ρ : ℝ × ℝ × ℝ → ℝ) (ε : ℝ), 0 < ε → Bump ρ ε →
      ∃ σ : Measure ℝ, SFinite σ ∧ σ (Iio m) = 0 ∧ ∀ r : ℝ, 4 * ε < r →
        Integrable (fun E => Real.exp (-r * E)) σ ∧
        Q B ρ (0, 0, r) = ∫ E, Real.exp (-E * r) / (4 * Real.pi * r) ∂σ) :
    ∃ σ : Measure ℝ, SFinite σ ∧ σ (Iio m) = 0 ∧
      (∀ r : ℝ, 0 < r → Integrable (fun E => Real.exp (-r * E)) σ) ∧
      ∀ (f g : ℝ × ℝ × ℝ → ℝ) (d : ℝ), IsT f → IsT g → 0 < d →
        (∀ x y, f x ≠ 0 → g y ≠ 0 → d ≤ n3 (x - y)) →
        B f g = ∫ x, ∫ y, f x * g y *
          ∫ lam, Real.exp (-lam * n3 (x - y)) / (4 * Real.pi * n3 (x - y)) ∂σ := by
  have hpi := Real.pi_pos
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε4 : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop, 4 * ε n < d := by
    intro d hd
    have : Tendsto (fun n => 4 * ε n) atTop (𝓝 0) := by simpa using hε.const_mul 4
    exact this.eventually (gt_mem_nhds hd)
  choose ρ hρ using fun n => bump_exists (ε n) (hε0 n)
  choose σ hσs hσm hσr using fun n => hrep (ρ n) (ε n) (hε0 n) (hρ n)
  -- smeared form as an integral against `σ n`
  have hform : ∀ (f g : ℝ × ℝ × ℝ → ℝ) (d : ℝ), IsT f → IsT g → 0 < d →
      (∀ x y, f x ≠ 0 → g y ≠ 0 → d ≤ n3 (x - y)) → ∀ n, 4 * ε n < d →
      Integrable (Ph f g) (σ n) ∧
        B (cv f (ρ n)) (cv g (ρ n)) = ∫ lam, Ph f g lam ∂(σ n) := by
    intro f g d hf hg hd hsep n hn
    have := hσs n
    obtain ⟨h1, h2⟩ := ph_swap hm hf hg hd hsep (σ n) (hσm n) (hσr n d hn).1
    refine ⟨h1, ?_⟩
    rw [h2, hB.cv_form hf hg (hρ n)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    by_cases hx : f x = 0
    · simp [hx]
    by_cases hy : g y = 0
    · simp [hy]
    rw [(hσr n (n3 (x - y)) (hn.trans_le (hsep x y hx hy))).2]
  have hbd : ∀ r : ℝ, 0 < r → ∃ M : ℝ, ∀ᶠ n in atTop,
      Integrable (fun x => Real.exp (-r * x)) (σ n) ∧ ∫ x, Real.exp (-r * x) ∂(σ n) ≤ M := by
    intro r hr
    obtain ⟨f, hf⟩ := bump_exists (r / 8) (by positivity)
    have hg : IsT fun x => f (x - (0, 0, r / 2)) := hf.test.shift _
    have hc : n3 ((0, 0, r / 2) : ℝ × ℝ × ℝ) = r / 2 := by
      have h1 : n3 ((0, 0, r / 2) : ℝ × ℝ × ℝ) = Real.sqrt ((r / 2) ^ 2) := by simp [n3]
      rw [h1, Real.sqrt_sq (by positivity)]
    have hnear : ∀ x y, f x ≠ 0 → f (y - (0, 0, r / 2)) ≠ 0 →
        r / 4 ≤ n3 (x - y) ∧ n3 (x - y) ≤ r := by
      intro x y hx hy
      have h1 : n3 x ≤ r / 8 := not_lt.mp fun h => hx (hf.supp x h)
      have h2 : n3 (y - (0, 0, r / 2)) ≤ r / 8 := not_lt.mp fun h => hy (hf.supp _ h)
      have h3 := n3_add (x - y) (-x + (y - (0, 0, r / 2)))
      have h4 := n3_add (-x) (y - (0, 0, r / 2))
      have h5 : x - y + (-x + (y - (0, 0, r / 2))) = -((0, 0, r / 2) : ℝ × ℝ × ℝ) := by abel
      rw [h5, n3_neg, hc] at h3
      rw [n3_neg] at h4
      have h6 := n3_add x (-(y - (0, 0, r / 2)) + -((0, 0, r / 2) : ℝ × ℝ × ℝ))
      have h7 := n3_add (-(y - (0, 0, r / 2))) (-((0, 0, r / 2) : ℝ × ℝ × ℝ))
      have h8 : x + (-(y - (0, 0, r / 2)) + -((0, 0, r / 2) : ℝ × ℝ × ℝ)) = x - y := by abel
      rw [h8] at h6
      rw [n3_neg, n3_neg, hc] at h7
      constructor <;> linarith
    have hsep := fun x y hx hy => (hnear x y hx hy).1
    have hlow : ∀ lam, m ≤ lam → (4 * Real.pi * r)⁻¹ * Real.exp (-r * lam) ≤
        Ph f (fun x => f (x - (0, 0, r / 2))) lam := by
      intro lam hl
      have hl0 : 0 ≤ lam := hm.le.trans hl
      have hfi : Integrable f := hf.test.1.continuous.integrable_of_hasCompactSupport hf.test.2
      have hgi : Integrable fun x => f (x - (0, 0, r / 2)) :=
        hg.1.continuous.integrable_of_hasCompactSupport hg.2
      have hgm : ∫ x, f (x - (0, 0, r / 2)) = 1 := by
        rw [integral_sub_right_eq_self f]; exact hf.mass
      have h1 : ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), f p.1 * f (p.2 - (0, 0, r / 2)) *
          ((4 * Real.pi * r)⁻¹ * Real.exp (-r * lam)) =
          (4 * Real.pi * r)⁻¹ * Real.exp (-r * lam) := by
        rw [integral_mul_const, Measure.volume_eq_prod,
          integral_prod_mul f (fun x => f (x - (0, 0, r / 2))), hgm, hf.mass]
        ring
      rw [← h1]
      refine integral_mono ((hfi.mul_prod hgi).mul_const _) ?_ fun p => ?_
      · refine ((fg_int hf.test hg).mul_const _).mono' ?_
          (Eventually.of_forall (ph_pt (d := r / 4) (by positivity) hsep hl0))
        exact ((ph_meas hf.test hg).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      · simp only
        by_cases hx : f p.1 = 0
        · simp [hx]
        by_cases hy : f (p.2 - (0, 0, r / 2)) = 0
        · simp [hy]
        obtain ⟨h2, h3⟩ := hnear _ _ hx hy
        have h4 : 0 < n3 (p.1 - p.2) := lt_of_lt_of_le (by positivity) h2
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hf.nonneg _) (hf.nonneg _))
        rw [div_eq_inv_mul]
        refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
        · gcongr
        · refine Real.exp_le_exp.mpr ?_
          nlinarith
    have hlim := hB.cv_lim hf.test hg ε hε ρ hρ
    refine ⟨4 * Real.pi * r * (B f (fun x => f (x - (0, 0, r / 2))) + 1), ?_⟩
    filter_upwards [hlim.eventually (ge_mem_nhds (lt_add_one _)), hε4 (r / 4) (by positivity),
      hε4 r hr] with n h1 h2 h3
    obtain ⟨h4, h5⟩ := hform f _ (r / 4) hf.test hg (by positivity) hsep n h2
    refine ⟨(hσr n r h3).1, ?_⟩
    rw [h5] at h1
    have h6 : (4 * Real.pi * r)⁻¹ * ∫ x, Real.exp (-r * x) ∂(σ n) ≤
        B f (fun x => f (x - (0, 0, r / 2))) + 1 := by
      refine le_trans ?_ h1
      rw [← integral_const_mul]
      refine integral_mono_ae ((hσr n r h3).1.const_mul _) h4 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hσm n)] with x hx
      exact hlow x (not_lt.mp hx)
    rwa [inv_mul_le_iff₀ (by positivity)] at h6
  obtain ⟨σ', h1, h2, h3, h4⟩ := vague_compact (Ultrafilter.of (atTop : Filter ℕ)) σ m hσm
    (fun r hr => by
      obtain ⟨M, hM⟩ := hbd r hr
      exact ⟨M, (Ultrafilter.of_le (atTop : Filter ℕ)) hM⟩)
  refine ⟨σ', inferInstance, h2, h3, fun f g d hf hg hd hsep => ?_⟩
  obtain ⟨C, hC⟩ := ph_bound hm hf hg hd hsep
  have h5 := h4 (Ph f g) C d hd (ph_cont hm hf hg hd hsep) hC
  rw [← (ph_swap hm hf hg hd hsep σ' h2 (h3 d hd)).2]
  refine tendsto_nhds_unique ?_ h5
  refine ((hB.cv_lim hf hg ε hε ρ hρ).congr' ?_).mono_left (Ultrafilter.of_le _)
  filter_upwards [hε4 d hd] with n hn
  exact (hform f g d hf hg hd hsep n hn).2

end

/-! ### The covariance form of a field with Euclidean invariant law -/

lemma n3_le_two_norm (x : ℝ × ℝ × ℝ) : n3 x ≤ 2 * ‖x‖ := by
  have h1 : |x.1| ≤ ‖x‖ := norm_fst_le x
  have h0 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
  have h2 : |x.2.1| ≤ ‖x‖ := (norm_fst_le x.2).trans h0
  have h3 : |x.2.2| ≤ ‖x‖ := (norm_snd_le x.2).trans h0
  have hn := norm_nonneg x
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have := sq_le_sq' (by linarith [abs_nonneg x.1]) h1
  have := sq_le_sq' (by linarith [abs_nonneg x.2.1]) h2
  have := sq_le_sq' (by linarith [abs_nonneg x.2.2]) h3
  simp only [sq_abs] at *
  nlinarith

lemma IsT.comp_iso {f : ℝ × ℝ × ℝ → ℝ} (hf : IsT f) {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hT : ContDiff ℝ (⊤ : ℕ∞) T) (hn : ∀ x, n3 (T x) = n3 x) : IsT (fun x => f (T x)) := by
  refine ⟨hf.1.comp hT, ?_⟩
  obtain ⟨R, hR⟩ := hf.2.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ × ℝ) (2 * R)) fun x hx => ?_
  by_contra h
  have h1 := hR (subset_tsupport _ h)
  rw [mem_closedBall_zero_iff] at h1
  apply hx
  rw [mem_closedBall_zero_iff]
  calc ‖x‖ ≤ n3 x := norm_le_n3 x
    _ = n3 (T x) := (hn x).symm
    _ ≤ 2 * ‖T x‖ := n3_le_two_norm _
    _ ≤ 2 * R := by linarith

lemma rot1_n3 {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (x : ℝ × ℝ × ℝ) :
    n3 (c * x.1 + s * x.2.1, -s * x.1 + c * x.2.1, x.2.2) = n3 x := by
  unfold n3; congr 1; simp only
  linear_combination (x.1 ^ 2 + x.2.1 ^ 2) * h

lemma rot2_n3 {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (x : ℝ × ℝ × ℝ) :
    n3 (c * x.1 + s * x.2.2, x.2.1, -s * x.1 + c * x.2.2) = n3 x := by
  unfold n3; congr 1; simp only
  linear_combination (x.1 ^ 2 + x.2.2 ^ 2) * h

lemma refl_n3 (x : ℝ × ℝ × ℝ) : n3 (x.1, x.2.1, -x.2.2) = n3 x := by
  unfold n3; congr 1; simp only; ring

section
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (Y : (ℝ × ℝ × ℝ → ℝ) → Ω → ℝ)

/-- Equality in law under a symmetry, from equality of characteristic functions. -/
lemma law_inv (hY2 : ∀ f, IsT f → MemLp (Y f) 2 P)
    (hYlin : ∀ (a b : ℝ) (f g : ℝ × ℝ × ℝ → ℝ), IsT f → IsT g →
      Y (fun x => a * f x + b * g x) =ᵐ[P] fun ω => a * Y f ω + b * Y g ω)
    (T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hchar : ∀ f, IsT f → IsT (fun x => f (T x)) →
      ∫ ω, Complex.exp (Complex.I * (Y (fun x => f (T x)) ω : ℂ)) ∂P =
        ∫ ω, Complex.exp (Complex.I * (Y f ω : ℂ)) ∂P)
    (f : ℝ × ℝ × ℝ → ℝ) (hf : IsT f) (hfT : IsT (fun x => f (T x))) :
    P.map (Y (fun x => f (T x))) = P.map (Y f) := by
  have hm1 := (hY2 _ hf).aestronglyMeasurable.aemeasurable
  have hm2 := (hY2 _ hfT).aestronglyMeasurable.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_apply_real, integral_map hm1 (by fun_prop),
    integral_map hm2 (by fun_prop)]
  have h1 := hchar (fun x => t * f x + 0 * f x) (hf.lin hf t 0) (hfT.lin hfT t 0)
  have e1 : ∫ ω, Complex.exp (Complex.I * (Y (fun x => t * f (T x) + 0 * f (T x)) ω : ℂ)) ∂P =
      ∫ ω, Complex.exp (t * (Y (fun x => f (T x)) ω : ℂ) * Complex.I) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hYlin t 0 _ _ hfT hfT] with ω hω
    rw [hω]; congr 1; push_cast; ring
  have e2 : ∫ ω, Complex.exp (Complex.I * (Y (fun x => t * f x + 0 * f x) ω : ℂ)) ∂P =
      ∫ ω, Complex.exp (t * (Y f ω : ℂ) * Complex.I) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hYlin t 0 _ _ hf hf] with ω hω
    rw [hω]; congr 1; push_cast; ring
  rw [← e1, ← e2]
  exact h1

lemma cov_of (m : ℝ) (hY2 : ∀ f, IsT f → MemLp (Y f) 2 P)
    (hYlin : ∀ (a b : ℝ) (f g : ℝ × ℝ × ℝ → ℝ), IsT f → IsT g →
      Y (fun x => a * f x + b * g x) =ᵐ[P] fun ω => a * Y f ω + b * Y g ω)
    (hvar : ∃ C : ℝ, 0 ≤ C ∧ ∀ f, IsT f →
      ∫ ω, (Y f ω - ∫ ω', Y f ω' ∂P) ^ 2 ∂P ≤ C * ∫ x, f x ^ 2)
    (E : (ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) → Prop)
    (hchar : ∀ T, E T → ∀ f, IsT f → IsT (fun x => f (T x)) →
      ∫ ω, Complex.exp (Complex.I * (Y (fun x => f (T x)) ω : ℂ)) ∂P =
        ∫ ω, Complex.exp (Complex.I * (Y f ω : ℂ)) ∂P)
    (hE1 : ∀ a : ℝ × ℝ × ℝ, E (fun x => x - a))
    (hE2 : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
      E (fun x => (c * x.1 + s * x.2.1, -s * x.1 + c * x.2.1, x.2.2)))
    (hE3 : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
      E (fun x => (c * x.1 + s * x.2.2, x.2.1, -s * x.1 + c * x.2.2)))
    (hE4 : E (fun x => (x.1, x.2.1, -x.2.2)))
    (hspec : ∀ f, IsT f → tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2} → ∃ τ : Measure ℝ,
      IsFiniteMeasure τ ∧ τ (Iio m) = 0 ∧ ∀ t : ℝ, 0 ≤ t →
        ∫ ω, (Y (fun x => f (x.1, x.2.1, -x.2.2)) ω - ∫ ω', Y f ω' ∂P) *
          (Y (fun x => f (x - (0, 0, t))) ω - ∫ ω', Y f ω' ∂P) ∂P =
          ∫ E, Real.exp (-t * E) ∂τ) :
    Cov (fun f g => ∫ ω, (Y f ω - ∫ ω', Y f ω' ∂P) * (Y g ω - ∫ ω', Y g ω' ∂P) ∂P) m := by
  set B : (ℝ × ℝ × ℝ → ℝ) → (ℝ × ℝ × ℝ → ℝ) → ℝ :=
    fun f g => ∫ ω, (Y f ω - ∫ ω', Y f ω' ∂P) * (Y g ω - ∫ ω', Y g ω' ∂P) ∂P with hB
  have hYi : ∀ f, IsT f → Integrable (Y f) P := fun f hf => (hY2 f hf).integrable (by norm_num)
  have hc2 : ∀ f, IsT f → MemLp (fun ω => Y f ω - ∫ ω', Y f ω' ∂P) 2 P := fun f hf =>
    (hY2 f hf).sub (memLp_const _)
  have hsymm : ∀ f g, B f g = B g f := fun f g =>
    integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  have hlin : ∀ h, IsT h → ∀ (a b : ℝ) (f g : ℝ × ℝ × ℝ → ℝ), IsT f → IsT g →
      B h (fun x => a * f x + b * g x) = a * B h f + b * B h g := by
    intro h hh a b f g hf hg
    have h1 : ∫ ω', Y (fun x => a * f x + b * g x) ω' ∂P =
        a * (∫ ω', Y f ω' ∂P) + b * ∫ ω', Y g ω' ∂P := by
      rw [integral_congr_ae (hYlin a b f g hf hg), integral_add ((hYi f hf).const_mul a)
        ((hYi g hg).const_mul b), integral_const_mul, integral_const_mul]
    have i1 := ((hc2 h hh).integrable_mul (hc2 f hf)).const_mul a
    have i2 := ((hc2 h hh).integrable_mul (hc2 g hg)).const_mul b
    simp only [hB]
    rw [← integral_const_mul, ← integral_const_mul]
    refine Eq.trans ?_ (integral_add i1 i2)
    refine integral_congr_ae ?_
    filter_upwards [hYlin a b f g hf hg] with ω hω
    rw [hω, h1]
    ring
  have hlinl : ∀ h, IsT h → ∀ (a b : ℝ) (f g : ℝ × ℝ × ℝ → ℝ), IsT f → IsT g →
      B (fun x => a * f x + b * g x) h = a * B f h + b * B g h := by
    intro h hh a b f g hf hg
    rw [hsymm, hlin h hh a b f g hf hg, hsymm h f, hsymm h g]
  have hquad : ∀ f g, IsT f → IsT g → ∀ t : ℝ,
      B (fun x => 1 * f x + t * g x) (fun x => 1 * f x + t * g x) =
        B f f + 2 * t * B f g + t ^ 2 * B g g := by
    intro f g hf hg t
    rw [hlin _ (hf.lin hg 1 t) 1 t f g hf hg, hlinl f hf 1 t f g hf hg, hlinl g hg 1 t f g hf hg,
      hsymm g f]
    ring
  have hnn : ∀ f, 0 ≤ B f f := fun f => integral_nonneg fun ω => mul_self_nonneg _
  have hCS : ∀ f g, IsT f → IsT g → B f g ^ 2 ≤ B f f * B g g := by
    intro f g hf hg
    have h1 := discrim_le_zero (a := B g g) (b := 2 * B f g) (c := B f f) (fun t => by
      have h2 := hquad f g hf hg t
      have h3 := hnn (fun x => 1 * f x + t * g x)
      rw [h2] at h3
      linarith)
    unfold discrim at h1
    nlinarith
  -- invariance
  have hinv : ∀ T, E T → ∀ f, IsT f → IsT (fun x => f (T x)) →
      B (fun x => f (T x)) (fun x => f (T x)) = B f f ∧
        ∫ ω, Y (fun x => f (T x)) ω ∂P = ∫ ω, Y f ω ∂P := by
    intro T hT f hf hfT
    have hl := law_inv P Y hY2 hYlin T (hchar T hT) f hf hfT
    have hm1 := (hY2 _ hf).aestronglyMeasurable.aemeasurable
    have hm2 := (hY2 _ hfT).aestronglyMeasurable.aemeasurable
    have h1 : ∫ ω, Y (fun x => f (T x)) ω ∂P = ∫ ω, Y f ω ∂P := by
      have a1 := integral_map (φ := Y (fun x => f (T x))) (f := fun y : ℝ => y) hm2 (by fun_prop)
      have a2 := integral_map (φ := Y f) (f := fun y : ℝ => y) hm1 (by fun_prop)
      rw [← a1, ← a2, hl]
    refine ⟨?_, h1⟩
    have a1 := integral_map (φ := Y (fun x => f (T x)))
      (f := fun y : ℝ => (y - ∫ ω, Y f ω ∂P) * (y - ∫ ω, Y f ω ∂P)) hm2 (by fun_prop)
    have a2 := integral_map (φ := Y f)
      (f := fun y : ℝ => (y - ∫ ω, Y f ω ∂P) * (y - ∫ ω, Y f ω ∂P)) hm1 (by fun_prop)
    simp only [hB]
    rw [h1, ← a1, ← a2, hl]
  have hinv2 : ∀ T, E T → ∀ f g, IsT f → IsT g → IsT (fun x => f (T x)) → IsT (fun x => g (T x)) →
      B (fun x => f (T x)) (fun x => g (T x)) = B f g := by
    intro T hT f g hf hg hfT hgT
    have h1 := hquad f g hf hg 1
    have h2 := hquad _ _ hfT hgT 1
    have h3 := (hinv T hT (fun x => 1 * f x + 1 * g x) (hf.lin hg 1 1) (hfT.lin hgT 1 1)).1
    have h4 := (hinv T hT f hf hfT).1
    have h5 := (hinv T hT g hg hgT).1
    linarith
  refine ⟨hlin, hsymm, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨C, hC, hv⟩ := hvar
    refine ⟨C, hC, fun f g hf hg => ?_⟩
    have hv' : ∀ f, IsT f → B f f ≤ C * ∫ x, f x ^ 2 := by
      intro f hf
      refine le_trans (le_of_eq ?_) (hv f hf)
      exact integral_congr_ae (Eventually.of_forall fun ω => (pow_two _).symm)
    have p1 : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun x => sq_nonneg _
    have p2 : 0 ≤ ∫ x, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine (hCS f g hf hg).trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt p1, Real.sq_sqrt p2]
    calc B f f * B g g ≤ (C * ∫ x, f x ^ 2) * (C * ∫ x, g x ^ 2) :=
          mul_le_mul (hv' f hf) (hv' g hg) (hnn g) (by positivity)
      _ = _ := by ring
  · intro a f g hf hg
    exact hinv2 _ (hE1 a) f g hf hg (hf.shift a) (hg.shift a)
  · intro c s h f g hf hg
    exact hinv2 _ (hE2 c s h) f g hf hg (hf.comp_iso (by fun_prop) (rot1_n3 h))
      (hg.comp_iso (by fun_prop) (rot1_n3 h))
  · intro c s h f g hf hg
    exact hinv2 _ (hE3 c s h) f g hf hg (hf.comp_iso (by fun_prop) (rot2_n3 h))
      (hg.comp_iso (by fun_prop) (rot2_n3 h))
  · intro f hf hs
    obtain ⟨τ, h1, h2, h3⟩ := hspec f hf hs
    refine ⟨τ, h1, h2, fun t ht => ?_⟩
    rw [← h3 t ht]
    simp only [hB]
    rw [(hinv _ hE4 f hf (hf.comp_iso (by fun_prop) refl_n3)).2, (hinv _ (hE1 (0, 0, t)) f hf
      (hf.shift _)).2]

end

lemma sq_le_exp_add (x : ℝ) : x ^ 2 ≤ 2 * (Real.exp (1 * x) + Real.exp (-1 * x)) := by
  have h1 := Real.exp_pos (1 * x)
  have h2 := Real.exp_pos (-1 * x)
  rcases le_total 0 x with h | h
  · have := Real.quadratic_le_exp_of_nonneg h
    rw [one_mul] at *
    nlinarith
  · have := Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr h)
    rw [neg_one_mul] at *
    nlinarith

end Step10aMassRep

open Step10aMassRep

public section

/-- **Section 5.3, Step 10a (Euclidean mass representation `(5.3)` from Theorem F Part I alone).**
From Part I of Theorem F (measurability, compact tests, linearity, moment bounds `(2.2)` & `c_mean`,
Euclidean invariance under `IsEuclMap`, reflection inner product on `𝒜_cyl`, strongly continuous
self-adjoint contractive positive semigroup `S_semi`, exponential decay `e^{-mt}` on `Centered`,
and `m > 0`), constructs a nonnegative Borel measure `σ` on `ℝ` with `σ (Set.Iio m) = 0`,
`∀ r > 0, IntegrableOn (yukawaKernel r) (Set.Ici m) σ`, and exact connected two-point kernel
`Cov_P(X_bar f, X_bar g) = ∫ x, ∫ y, f x * g y * kallenLehmannCov σ m (norm3 (x - y))` for all
compactly supported Schwartz tests `f, g` with disjoint supports.
(Replaces the paper's Wightman/Lorentz route to `(5.3)` by radial smoothing, plane integration,
and reflection positivity alone.) -/
theorem sec5_step10a_mass_representation_from_F_proof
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
              ∂MeasureTheory.volume ∂MeasureTheory.volume := by
  intro norm3 IsTest IsPosTest refl3 trans3 matApply IsEuclMap ϑ transΩ τ 𝒜_cyl oneVec iVec linCentered
    Centered hXm hXc hXlin hXmom hXchar _hϑ _htr hinner hsemi _hS0 _hSadd _hSsa _hScon _hSpos _hSc hm
    _hdec hspec
  obtain ⟨Cv, cm, hCv, hmom⟩ := hXmom
  -- evaluation at a test function
  let Y : (ℝ × ℝ × ℝ → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ := fun f ω => ω f
  have hXY : ∀ (f : ℝ × ℝ × ℝ → ℝ) (hf : IsT f), X_bar (hf.2.toSchwartzMap hf.1) =ᵐ[P] Y f :=
    fun f hf => hXc _ hf.2
  have hY2 : ∀ f, IsT f → MemLp (Y f) 2 P := by
    intro f hf
    refine MemLp.ae_eq (hXY f hf) ?_
    have hmeas := (hXm (hf.2.toSchwartzMap hf.1)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas]
    have h1 := (hmom (hf.2.toSchwartzMap hf.1)).1 1
    have h2 := (hmom (hf.2.toSchwartzMap hf.1)).1 (-1)
    refine ((h1.add h2).const_mul 2).mono' (hmeas.pow 2) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_exp_add _
  have hYlin : ∀ (a b : ℝ) (f g : ℝ × ℝ × ℝ → ℝ), IsT f → IsT g →
      Y (fun x => a * f x + b * g x) =ᵐ[P] fun ω => a * Y f ω + b * Y g ω := by
    intro a b f g hf hg
    have h1 := hXlin a b (hf.2.toSchwartzMap hf.1) (hg.2.toSchwartzMap hg.1)
    have h2 := hXc (a • hf.2.toSchwartzMap hf.1 + b • hg.2.toSchwartzMap hg.1)
      (hf.lin hg a b).2
    have h3 : Y (fun x => a * f x + b * g x) =ᵐ[P]
        X_bar (a • hf.2.toSchwartzMap hf.1 + b • hg.2.toSchwartzMap hg.1) := h2.symm
    filter_upwards [h1, h3, hXY f hf, hXY g hg] with ω e1 e2 e3 e4
    rw [e2, e1, e3, e4]
  have hYmean : ∀ (f : ℝ × ℝ × ℝ → ℝ) (hf : IsT f),
      ∫ ω, X_bar (hf.2.toSchwartzMap hf.1) ω ∂P = ∫ ω, Y f ω ∂P :=
    fun f hf => integral_congr_ae (hXY f hf)
  have hvar : ∃ C : ℝ, 0 ≤ C ∧ ∀ f, IsT f →
      ∫ ω, (Y f ω - ∫ ω', Y f ω' ∂P) ^ 2 ∂P ≤ C * ∫ x, f x ^ 2 := by
    refine ⟨Cv, hCv, fun f hf => ?_⟩
    refine le_trans (le_of_eq ?_) (hmom (hf.2.toSchwartzMap hf.1)).2.1
    rw [hYmean f hf]
    refine integral_congr_ae ?_
    filter_upwards [hXY f hf] with ω hω
    rw [hω]
  have hchar : ∀ T, IsEuclMap T → ∀ f, IsT f → IsT (fun x => f (T x)) →
      ∫ ω, Complex.exp (Complex.I * (Y (fun x => f (T x)) ω : ℂ)) ∂P =
        ∫ ω, Complex.exp (Complex.I * (Y f ω : ℂ)) ∂P := by
    intro T hT f hf hfT
    have h1 := hXchar T hT (hf.2.toSchwartzMap hf.1) (hfT.2.toSchwartzMap hfT.1) (fun x => rfl)
    have h2 : ∫ ω, Complex.exp (Complex.I * (Y (fun x => f (T x)) ω : ℂ)) ∂P =
        ∫ ω, Complex.exp (Complex.I * (X_bar (hfT.2.toSchwartzMap hfT.1) ω : ℂ)) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hXY _ hfT] with ω hω
      rw [hω]
    have h3 : ∫ ω, Complex.exp (Complex.I * (X_bar (hf.2.toSchwartzMap hf.1) ω : ℂ)) ∂P =
        ∫ ω, Complex.exp (Complex.I * (Y f ω : ℂ)) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hXY _ hf] with ω hω
      rw [hω]
    rw [h2, ← h3]
    exact h1
  have hE2 : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
      IsEuclMap (fun x => (c * x.1 + s * x.2.1, -s * x.1 + c * x.2.1, x.2.2)) := by
    intro c s h
    refine Or.inr (Or.inr ⟨!![c, s, 0; -s, c, 0; 0, 0, 1], ?_, ?_, ?_⟩)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
        first | linear_combination h | ring
    · rw [Matrix.det_fin_three]
      simp
      linear_combination h
    · funext x
      simp [matApply]
  have hE3 : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
      IsEuclMap (fun x => (c * x.1 + s * x.2.2, x.2.1, -s * x.1 + c * x.2.2)) := by
    intro c s h
    refine Or.inr (Or.inr ⟨!![c, 0, s; 0, 1, 0; -s, 0, c], ?_, ?_, ?_⟩)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
        first | linear_combination h | ring
    · rw [Matrix.det_fin_three]
      simp
      linear_combination h
    · funext x
      simp [matApply]
  -- Osterwalder-Schrader inner products as covariances
  have hcyl : ∀ f, IsPosTest f → ∀ c : ℝ,
      (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ((ω f - c : ℝ) : ℂ)) ∈ 𝒜_cyl := by
    intro f hf c
    refine ⟨1, fun _ => f, fun v => ((v 0 - c : ℝ) : ℂ), fun _ => 1, fun _ => hf,
      fun _ => zero_le_one, fun x y => ?_, fun ω => rfl⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp
  have hspec' : ∀ f, IsT f → tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2} → ∃ τ : Measure ℝ,
      IsFiniteMeasure τ ∧ τ (Iio m) = 0 ∧ ∀ t : ℝ, 0 ≤ t →
        ∫ ω, (Y (fun x => f (x.1, x.2.1, -x.2.2)) ω - ∫ ω', Y f ω' ∂P) *
          (Y (fun x => f (x - (0, 0, t))) ω - ∫ ω', Y f ω' ∂P) ∂P =
          ∫ E, Real.exp (-t * E) ∂τ := by
    intro f hf hs
    obtain ⟨τf, h1, h2, h3⟩ := hspec f ⟨hf, hs⟩
    refine ⟨τf, h1, h2, fun t ht => ?_⟩
    rw [← h3 t ht]
    have hG : linCentered f ∈ 𝒜_cyl := hcyl f ⟨hf, hs⟩ _
    rw [hsemi t ht _ hG]
    have hpos : IsPosTest (fun x => f (x - (0, 0, t))) := by
      refine ⟨hf.shift _, fun x hx => ?_⟩
      have h4 : x - (0, 0, t) ∈ tsupport f :=
        tsupport_comp_subset_preimage f (f := fun x : ℝ × ℝ × ℝ => x - (0, 0, t))
          (by fun_prop) hx
      have h5 := hs h4
      simp only [mem_ofPred_eq, Prod.snd_sub] at h5 ⊢
      linarith
    have hH : (fun ω => linCentered f (τ t ω)) ∈ 𝒜_cyl := hcyl _ hpos _
    rw [hinner _ hG _ hH]
    have h6 : ∀ ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ, star (linCentered f (ϑ ω)) * linCentered f (τ t ω) =
        (((Y (fun x => f (x.1, x.2.1, -x.2.2)) ω - ∫ ω', Y f ω' ∂P) *
          (Y (fun x => f (x - (0, 0, t))) ω - ∫ ω', Y f ω' ∂P) : ℝ) : ℂ) := by
      intro ω
      rw [Complex.ofReal_mul]
      congr 1
      exact Complex.conj_ofReal _
    simp_rw [h6]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  have hcov := cov_of P Y m hY2 hYlin hvar IsEuclMap hchar (fun a => Or.inl ⟨a, rfl⟩) hE2 hE3
    (Or.inr (Or.inl rfl)) hspec'
  obtain ⟨σ, hσs, hσm, hσi, hrep⟩ := hcov.mass_rep hm
    (fun ρ ε hε hρ => hcov.Q_rep hm hε hρ)
  refine ⟨σ, hσm, fun r hr => ?_, fun f g hf hg hdis => ?_⟩
  · refine (((hσi r hr).const_mul (4 * Real.pi * r)⁻¹).congr
      (Eventually.of_forall fun lam => ?_)).integrableOn
    simp only [yukawaKernel]
    rw [div_eq_inv_mul]
    congr 2
    ring
  · have hft : IsT (f : ℝ × ℝ × ℝ → ℝ) := ⟨f.smooth _, hf⟩
    have hgt : IsT (g : ℝ × ℝ × ℝ → ℝ) := ⟨g.smooth _, hg⟩
    obtain ⟨d, hd, hsep⟩ := Metric.exists_pos_forall_lt_edist hf.isCompact
      (isClosed_tsupport (g : ℝ × ℝ × ℝ → ℝ)) hdis
    have hsep' : ∀ x y, f x ≠ 0 → g y ≠ 0 → (d : ℝ) ≤ n3 (x - y) := by
      intro x y hx hy
      have h1 := hsep x (subset_tsupport _ hx) y (subset_tsupport _ hy)
      rw [edist_nndist, ENNReal.coe_lt_coe] at h1
      have h2 : (d : ℝ) < dist x y := by exact_mod_cast h1
      rw [dist_eq_norm] at h2
      exact h2.le.trans (norm_le_n3 _)
    have h1 := hrep f g d hft hgt (by exact_mod_cast hd) hsep'
    have e1 := hXc f hf
    have e2 := hXc g hg
    have e3 : ∫ ω, X_bar f ω ∂P = ∫ ω, Y f ω ∂P := integral_congr_ae e1
    have e4 : ∫ ω, X_bar g ω ∂P = ∫ ω, Y g ω ∂P := integral_congr_ae e2
    rw [e3, e4]
    have e5 : ∫ ω, (X_bar f ω - ∫ ω, Y f ω ∂P) * (X_bar g ω - ∫ ω, Y g ω ∂P) ∂P =
        ∫ ω, (Y f ω - ∫ ω, Y f ω ∂P) * (Y g ω - ∫ ω, Y g ω ∂P) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [e1, e2] with ω h2 h3
      rw [h2, h3]
    rw [e5]
    refine h1.trans ?_
    have e6 : ∀ r, kallenLehmannCov σ m r =
        ∫ lam, Real.exp (-lam * r) / (4 * Real.pi * r) ∂σ := by
      intro r
      unfold kallenLehmannCov yukawaKernel
      rw [← compl_Iio, Measure.restrict_eq_self_of_ae_mem]
      exact measure_eq_zero_iff_ae_notMem.mp hσm
    simp_rw [e6]
    rfl

end

end IsingStableParticles.Proofs
