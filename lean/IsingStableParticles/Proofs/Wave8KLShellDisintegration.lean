-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Proofs.Wave5HyperboloidAndGNS

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Complex
open scoped BigOperators

/-!
# (`#106`): Tempered Källén–Lehmann Shell Disintegration & Full 3D Yukawa Bridge

This file proves `#106` (`sec5_tempered_kl_shell_disintegration_and_3d_yukawa_bridge`, Section 5.3
Eq. `(5.3)`):

1. **Polynomial temperedness → Yukawa integrability for ALL `r > 0` (`spinMeasure_integrable_one`):**
 From a single polynomial temperedness bound `IntegrableOn (fun lam => ((1 + lam) ^ N)⁻¹) (Set.Ici m) σ`
 (`0 < m`), dominates `yukawaKernel r lam` by `(exp r · N! / (4 π r^(N+1))) · ((1 + lam) ^ N)⁻¹`
 via `Real.pow_div_factorial_le_exp`, proving `IntegrableOn (yukawaKernel r) (Set.Ici m) σ` for
 EVERY `r > 0` (and in particular discharging `MainTheoremSystem.spinMeasure_integrable_one` at
 `r = 1` without assuming finite total mass).

2. **Full 3D Euclidean Källén–Lehmann Fourier–Laplace integral at arbitrary displacement `(t, x₁, x₂)`
 (`t > 0`, `λ > 0`):**
 Extends `#86` (`x₁ = x₂ = 0`) to arbitrary `(t, x₁, x₂) ∈ ℝ³` (`t > 0`) via the Schwinger
 proper-time identity (`∫₀^∞ (4πs)^{-1/2} exp(-t²/(4s) - a² s) ds = exp(-t a)/(2 a)`, proved via
 the 1D Glasser–Cauchy–Schlömilch bijection `w = a u - b/u`), Mathlib's complex Gaussian Fourier
 transform `integral_cexp_neg_mul_sq_add_real_mul_I`, and Fubini–Tonelli on `(0, ∞) × ℝ²`,
 proving both Lebesgue integrability on `ℝ × ℝ` and exact equality with
 `(yukawaKernel (Real.sqrt (t ^ 2 + x1 ^ 2 + x2 ^ 2)) lam : ℂ)`.

3. **Direct discharge of `MainTheoremSystem.spinMeasure_integrable_one` & `spinCov_eq_kl`:**
 From polynomial temperedness plus either (a) positive-time 3D spectral shell disintegration or
 (b) real axis shell disintegration + Euclidean radial invariance, directly discharges BOTH
 `spinMeasure_integrable_one` and `spinCov_eq_kl` for `#103` (and, for `t > 0`, proves from (a)
 `spinCov3D (t, x₁, x₂) = kallenLehmannCov σ m √(t² + x₁² + x₂²)`).
-/

/-! ### Part 1: Polynomial temperedness → Yukawa integrability -/

private lemma yukawaKernel_le_tempered {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (N : ℕ)
    {lam : ℝ} (hlam : lam ∈ Set.Ici m) :
    0 ≤ yukawaKernel r lam ∧
    yukawaKernel r lam ≤
      (Real.exp r * (N.factorial : ℝ) / (4 * Real.pi * r ^ (N + 1))) * ((1 + lam) ^ N)⁻¹ := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le hm hlam
  have h1lam_pos : 0 < 1 + lam := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  constructor
  · unfold yukawaKernel; positivity
  · have hpow := Real.pow_div_factorial_le_exp (r * (1 + lam)) (by positivity) N
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    have hexp_split : Real.exp (r * (1 + lam)) = Real.exp r * Real.exp (lam * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_neg : Real.exp (-lam * r) = (Real.exp (lam * r))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    have hle1 : (r * (1 + lam)) ^ N ≤ (N.factorial : ℝ) * Real.exp (r * (1 + lam)) := by
      have h0 := (div_le_iff₀ hfac_pos).mp hpow
      linarith
    rw [mul_pow, hexp_split] at hle1
    have hden_pos : 0 < r ^ N * (1 + lam) ^ N * Real.exp (lam * r) := by positivity
    have hexp_bound : Real.exp (-lam * r) ≤
        (Real.exp r * (N.factorial : ℝ) / r ^ N) * ((1 + lam) ^ N)⁻¹ := by
      rw [hexp_neg]
      have h1 : (Real.exp (lam * r))⁻¹ * (r ^ N * (1 + lam) ^ N) ≤
          Real.exp r * (N.factorial : ℝ) := by
        have hpos_e : 0 < Real.exp (lam * r) := Real.exp_pos _
        calc (Real.exp (lam * r))⁻¹ * (r ^ N * (1 + lam) ^ N)
            ≤ (Real.exp (lam * r))⁻¹ * ((N.factorial : ℝ) * (Real.exp r * Real.exp (lam * r))) :=
              mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hpos_e.le)
          _ = Real.exp r * (N.factorial : ℝ) * ((Real.exp (lam * r))⁻¹ * Real.exp (lam * r)) := by
              ring
          _ = Real.exp r * (N.factorial : ℝ) := by rw [inv_mul_cancel₀ hpos_e.ne', mul_one]
      have h2 : (Real.exp (lam * r))⁻¹ ≤
          (Real.exp r * (N.factorial : ℝ)) / (r ^ N * (1 + lam) ^ N) :=
        (le_div_iff₀ (by positivity)).mpr h1
      calc (Real.exp (lam * r))⁻¹
          ≤ (Real.exp r * (N.factorial : ℝ)) / (r ^ N * (1 + lam) ^ N) := h2
        _ = (Real.exp r * (N.factorial : ℝ) / r ^ N) * ((1 + lam) ^ N)⁻¹ := by
            field_simp [(pow_pos hr N).ne', (pow_pos h1lam_pos N).ne']
    unfold yukawaKernel
    have h4pir : 0 < 4 * Real.pi * r := by positivity
    calc Real.exp (-lam * r) / (4 * Real.pi * r)
        ≤ ((Real.exp r * (N.factorial : ℝ) / r ^ N) * ((1 + lam) ^ N)⁻¹) / (4 * Real.pi * r) :=
          div_le_div_of_nonneg_right hexp_bound h4pir.le
      _ = (Real.exp r * (N.factorial : ℝ) / (4 * Real.pi * r ^ (N + 1))) * ((1 + lam) ^ N)⁻¹ := by
          rw [pow_succ]
          field_simp [hpi_pos.ne', hr.ne', (pow_pos hr N).ne', (pow_pos h1lam_pos N).ne']

private lemma integrableOn_yukawaKernel_of_tempered {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (σ : MeasureTheory.Measure ℝ) (N : ℕ)
    (h_temp : IntegrableOn (fun lam : ℝ => ((1 + lam) ^ N)⁻¹) (Set.Ici m) σ) :
    IntegrableOn (yukawaKernel r) (Set.Ici m) σ := by
  have hcont : Continuous (yukawaKernel r) := by
    unfold yukawaKernel
    exact (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).div_const _
  have hmeas : AEStronglyMeasurable (yukawaKernel r) (σ.restrict (Set.Ici m)) :=
    hcont.aestronglyMeasurable
  have hdom : IntegrableOn
      (fun lam : ℝ => (Real.exp r * (N.factorial : ℝ) / (4 * Real.pi * r ^ (N + 1))) *
        ((1 + lam) ^ N)⁻¹) (Set.Ici m) σ :=
    h_temp.const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with lam hlam
  have hbd := yukawaKernel_le_tempered hm hr N hlam
  rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]
  exact hbd.2

/-! ### Part 2: 1D Glasser identity, Schwinger proper-time kernel, and 2D Gaussian Fourier transform -/

/-- 1D Glasser–Cauchy–Schlömilch identity: for `a > 0` and `b > 0`,
`∫ u in Ioi 0, exp (-(a * u - b / u) ^ 2) = √π / (2 * a)`. -/
private lemma glasser_integral_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => Real.exp (-(a * u - b / u) ^ 2)) (Set.Ioi 0) volume ∧
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(a * u - b / u) ^ 2)) = Real.sqrt Real.pi / (2 * a) := by
  -- Bijection `ψ(u) = a * u - b / u` mapping `Ioi 0` onto `univ` with `ψ'(u) = a + b / u^2 > 0`.
  let ψ : ℝ → ℝ := fun u => a * u - b / u
  let ψ' : ℝ → ℝ := fun u => a + b / u ^ 2
  have hψ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' u) (Set.Ioi 0) u := by
    intro u hu
    have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have h1 : HasDerivAt (fun x : ℝ => a * x) a u := by simpa using (hasDerivAt_id u).const_mul a
    have h2 : HasDerivAt (fun x : ℝ => b / x) (-b / u ^ 2) u := by
      have hi : HasDerivAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu_ne
      have hm := hi.const_mul b
      have hfun : (fun x : ℝ => b * x⁻¹) = (fun x : ℝ => b / x) := by funext x; rw [div_eq_mul_inv]
      rw [hfun] at hm
      convert hm using 1; ring
    have hsub := (h1.sub h2).hasDerivWithinAt (s := Set.Ioi 0)
    convert hsub using 1; dsimp only [ψ']; ring
  have hψ_inj : Set.InjOn ψ (Set.Ioi 0) := by
    intro u hu v hv heq
    have hu_pos : 0 < u := hu
    have hv_pos : 0 < v := hv
    have hdiff : (u - v) * (a + b / (u * v)) = 0 := by
      have : a * u - b / u = a * v - b / v := heq
      have hmul : a * u - a * v + (b / v - b / u) = 0 := by linarith
      have hfrac : b / v - b / u = (u - v) * (b / (u * v)) := by
        field_simp [hu_pos.ne', hv_pos.ne']
      linarith
    have hpos : 0 < a + b / (u * v) := by positivity
    have huv0 : u - v = 0 := (mul_eq_zero.mp hdiff).resolve_right hpos.ne'
    linarith
  have hψ_img : ψ '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext w
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true]
    let disc := Real.sqrt (w ^ 2 + 4 * a * b)
    have hdisc_gt : |w| < disc := by
      have hlt : w ^ 2 < w ^ 2 + 4 * a * b := by linarith [mul_pos ha hb]
      have hsq : Real.sqrt (w ^ 2) < disc := Real.sqrt_lt_sqrt (sq_nonneg w) hlt
      rwa [Real.sqrt_sq_eq_abs] at hsq
    let u := (w + disc) / (2 * a)
    have hu_pos : 0 < u := by
      dsimp only [u]
      have hw_lt : -w < disc := lt_of_le_of_lt (neg_le_abs w) hdisc_gt
      exact div_pos (by linarith) (by positivity)
    refine ⟨u, hu_pos, ?_⟩
    have hdisc_sq : disc ^ 2 = w ^ 2 + 4 * a * b := Real.sq_sqrt (by positivity)
    dsimp only [ψ, u]
    have hwd_ne : w + disc ≠ 0 := by
      have hw_lt : -w < disc := lt_of_le_of_lt (neg_le_abs w) hdisc_gt
      linarith
    field_simp [ha.ne', hwd_ne]
    nlinarith [hdisc_sq]
  -- Integral via substitution `w = ψ(u)`
  have hsub_tot :
      (∫ u in Set.Ioi (0 : ℝ), (a + b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2)) =
      Real.sqrt Real.pi := by
    have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_inj
      (fun w : ℝ => Real.exp (-w ^ 2))
    rw [hψ_img, Measure.restrict_univ] at hchg
    have hgauss : (∫ w : ℝ, Real.exp (-w ^ 2)) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hgauss] at hchg
    rw [hchg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hψ'_pos : 0 < ψ' u := by dsimp only [ψ']; have : 0 < u := hu; positivity
    simp only [smul_eq_mul, abs_of_pos hψ'_pos, ψ, ψ']
  -- Integrability of `exp(-(a*u - b/u)^2)` on `Ioi 0`: bounded by `(1/a) * (a + b/u^2) * exp(...)`
  have htot_lint :
      (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((a + b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2))) =
      ENNReal.ofReal (Real.sqrt Real.pi) := by
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hψ_deriv hψ_inj
      (fun w : ℝ => ENNReal.ofReal (Real.exp (-w ^ 2)))
    rw [hψ_img, Measure.restrict_univ] at hchg
    have hgauss_int : Integrable (fun w : ℝ => Real.exp (-w ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (zero_lt_one : (0 : ℝ) < 1)
    have hgauss_lint : (∫⁻ w : ℝ, ENNReal.ofReal (Real.exp (-w ^ 2))) =
        ENNReal.ofReal (Real.sqrt Real.pi) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hgauss_int
        (Filter.Eventually.of_forall fun w => (Real.exp_pos _).le)]
      simpa using congrArg ENNReal.ofReal (integral_gaussian (1 : ℝ))
    rw [hgauss_lint] at hchg
    rw [hchg]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hψ'_pos : 0 < ψ' u := by dsimp only [ψ']; have : 0 < u := hu; positivity
    rw [abs_of_pos hψ'_pos, ← ENNReal.ofReal_mul hψ'_pos.le]
  have htot_int : IntegrableOn
      (fun u : ℝ => (a + b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2)) (Set.Ioi 0) volume := by
    have hcont : ContinuousOn
        (fun u : ℝ => (a + b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2)) (Set.Ioi 0) := by
      intro u hu
      have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
      have h1 : ContinuousAt (fun x : ℝ => a + b / x ^ 2) u :=
        continuousAt_const.add (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu_ne))
      have h2 : ContinuousAt (fun x : ℝ => Real.exp (-(a * x - b / x) ^ 2)) u :=
        Real.continuous_exp.continuousAt.comp
          ((((continuousAt_const.mul continuousAt_id).sub
            (continuousAt_const.div continuousAt_id hu_ne)).pow 2).neg)
      exact (h1.mul h2).continuousWithinAt
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · rw [htot_lint]; exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have : 0 < u := hu; positivity
  have hf_cont : ContinuousOn (fun u : ℝ => Real.exp (-(a * u - b / u) ^ 2)) (Set.Ioi 0) := by
    intro u hu
    have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    exact (Real.continuous_exp.continuousAt.comp
      ((((continuousAt_const.mul continuousAt_id).sub
        (continuousAt_const.div continuousAt_id hu_ne)).pow 2).neg)).continuousWithinAt
  have hf_int : IntegrableOn (fun u : ℝ => Real.exp (-(a * u - b / u) ^ 2)) (Set.Ioi 0) volume := by
    refine (htot_int.const_mul a⁻¹).mono' (hf_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hle : a ≤ a + b / u ^ 2 := le_add_of_nonneg_right (by positivity)
    calc Real.exp (-(a * u - b / u) ^ 2)
        = a⁻¹ * (a * Real.exp (-(a * u - b / u) ^ 2)) := by field_simp [ha.ne']
      _ ≤ a⁻¹ * ((a + b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le) (inv_nonneg.mpr ha.le)
  -- Inversion `φ(u) = b / (a * u)` shows `∫ (b / u^2) exp(...) = a * ∫ exp(...)`
  let φ : ℝ → ℝ := fun u => b / (a * u)
  let φ' : ℝ → ℝ := fun u => -b / (a * u ^ 2)
  have hφ_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' u) (Set.Ioi 0) u := by
    intro u hu
    have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have hi : HasDerivAt (fun x : ℝ => x⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu_ne
    have hm := hi.const_mul (b / a)
    have hfun : (fun x : ℝ => b / a * x⁻¹) = φ := by funext x; dsimp only [φ]; ring
    rw [hfun] at hm
    convert hm.hasDerivWithinAt (s := Set.Ioi 0) using 1
    dsimp only [φ']; field_simp [ha.ne', hu_ne]
  have hφ_inj : Set.InjOn φ (Set.Ioi 0) := by
    intro u hu v hv heq
    have hu_pos : 0 < u := hu
    have hv_pos : 0 < v := hv
    dsimp only [φ] at heq
    have hmul : b * (a * v) = b * (a * u) := by
      have h1 := (div_eq_div_iff (by positivity) (by positivity)).mp heq
      linarith
    have hba_pos : 0 < b * a := mul_pos hb ha
    have : (b * a) * v = (b * a) * u := by linarith
    exact (mul_left_cancel₀ hba_pos.ne' this).symm
  have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext v
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; dsimp only [φ]; positivity
    · intro hv
      refine ⟨b / (a * v), by positivity, ?_⟩
      dsimp only [φ]
      field_simp [ha.ne', hb.ne', hv.ne']
  have hinv_eq :
      (∫ u in Set.Ioi (0 : ℝ), (b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2)) =
      a * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(a * u - b / u) ^ 2) := by
    have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj
      (fun v : ℝ => Real.exp (-(a * v - b / v) ^ 2))
    rw [hφ_img] at hchg
    have hcongr : (∫ u in Set.Ioi (0 : ℝ), |φ' u| • Real.exp (-(a * φ u - b / φ u) ^ 2)) =
        a⁻¹ * ∫ u in Set.Ioi (0 : ℝ), (b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu_pos : 0 < u := hu
      have habs : |φ' u| = a⁻¹ * (b / u ^ 2) := by
        dsimp only [φ']
        rw [abs_div, abs_neg, abs_of_pos hb, abs_of_pos (by positivity : 0 < a * u ^ 2)]
        field_simp [ha.ne', hu_pos.ne']
      have hsq : (a * φ u - b / φ u) ^ 2 = (a * u - b / u) ^ 2 := by
        dsimp only [φ]
        have heq : a * (b / (a * u)) - b / (b / (a * u)) = -(a * u - b / u) := by
          field_simp [ha.ne', hb.ne', hu_pos.ne']; ring
        rw [heq, neg_sq]
      simp only [smul_eq_mul, habs, hsq, mul_assoc]
    rw [hcongr] at hchg
    have hmul := congrArg (fun x => a * x) hchg.symm
    rwa [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hmul
  have hg_int : IntegrableOn
      (fun u : ℝ => (b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2)) (Set.Ioi 0) volume := by
    have hsub : (fun u : ℝ => (b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2)) =
        fun u => (a + b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2) -
          a * Real.exp (-(a * u - b / u) ^ 2) := by funext u; ring
    rw [hsub]
    exact htot_int.sub (hf_int.const_mul a)
  have hsum_eq :
      (∫ u in Set.Ioi (0 : ℝ), (a + b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2)) =
      2 * a * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(a * u - b / u) ^ 2) := by
    have hfun : (fun u : ℝ => (a + b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2)) =
        fun u => a * Real.exp (-(a * u - b / u) ^ 2) +
          (b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2) := by funext u; ring
    rw [hfun, integral_add (hf_int.const_mul a) hg_int, integral_const_mul, hinv_eq]
    ring
  refine ⟨hf_int, ?_⟩
  rw [hsum_eq] at hsub_tot
  exact (eq_div_iff (by positivity : 2 * a ≠ 0)).mpr (by linarith)

/-- Schwinger proper-time identity (order `s^{-1/2}`): for `t > 0` and `a > 0`,
`∫ s in Ioi 0, (1 / √(4 π s)) * exp(-t² / (4 s) - a² s) = exp(-t a) / (2 a)`. -/
private lemma schwinger_proper_time_half {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    (∫ s in Set.Ioi (0 : ℝ),
      (1 / Real.sqrt (4 * Real.pi * s)) * Real.exp (-(t ^ 2 / (4 * s)) - a ^ 2 * s)) =
    Real.exp (-t * a) / (2 * a) := by
  let g : ℝ → ℝ := fun u => u ^ 2
  have hg_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g (2 * u) (Set.Ioi 0) u := fun u _ => by
    simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt (s := Set.Ioi 0)
  have hg_inj : Set.InjOn g (Set.Ioi 0) := by
    intro u hu v hv heq
    have hu_pos : 0 < u := hu
    have hv_pos : 0 < v := hv
    have hsq : u ^ 2 = v ^ 2 := heq
    nlinarith
  have hg_img : g '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact sq_pos_of_pos hu
    · intro hs; exact ⟨Real.sqrt s, Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le⟩
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj
    (fun s : ℝ => (1 / Real.sqrt (4 * Real.pi * s)) * Real.exp (-(t ^ 2 / (4 * s)) - a ^ 2 * s))
  rw [hg_img] at hchg
  rw [hchg]
  have hcongr :
      (∫ u in Set.Ioi (0 : ℝ),
        |2 * u| • ((1 / Real.sqrt (4 * Real.pi * g u)) *
          Real.exp (-(t ^ 2 / (4 * g u)) - a ^ 2 * g u))) =
      (Real.exp (-t * a) / Real.sqrt Real.pi) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(a * u - (t / 2) / u) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := hu
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsqrt : Real.sqrt (4 * Real.pi * u ^ 2) = 2 * Real.sqrt Real.pi * u := by
      have h1 : 4 * Real.pi * u ^ 2 = (2 * u) ^ 2 * Real.pi := by ring
      rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    have hexp : Real.exp (-(t ^ 2 / (4 * u ^ 2)) - a ^ 2 * u ^ 2) =
        Real.exp (-t * a) * Real.exp (-(a * u - (t / 2) / u) ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hu_pos.ne']
      ring
    simp only [smul_eq_mul, g, abs_of_pos (by positivity : 0 < 2 * u), hsqrt, hexp]
    field_simp [hu_pos.ne', (Real.sqrt_pos.mpr hpi_pos).ne']
  rw [hcongr, (glasser_integral_Ioi ha (half_pos ht)).2]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsqrt_ne, ha.ne']

/-- Schwinger proper-time identity (order `s^{-3/2}`): for `r > 0` and `lam > 0`,
`∫ s in Ioi 0, (1 / (8 * π * √(π * s) * s)) * exp(-r² / (4 s) - lam² s) = yukawaKernel r lam`. -/
private lemma schwinger_proper_time_three_halves {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) :
    (∫ s in Set.Ioi (0 : ℝ),
      (1 / (8 * Real.pi * Real.sqrt (Real.pi * s) * s)) *
        Real.exp (-(r ^ 2 / (4 * s)) - lam ^ 2 * s)) =
    yukawaKernel r lam := by
  let g : ℝ → ℝ := fun u => r ^ 2 / (4 * u ^ 2)
  let g' : ℝ → ℝ := fun u => -(r ^ 2 / (2 * u ^ 3))
  have hg_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g (g' u) (Set.Ioi 0) u := by
    intro u hu
    have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
    have hp : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * u) / (u ^ 2) ^ 2) u := by
      have h0 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * u ^ (2 - 1)) / (u ^ 2) ^ 2) u :=
        (hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu_ne)
      convert h0 using 1; ring
    have hm := hp.const_mul (r ^ 2 / 4)
    have hfun : (fun x : ℝ => r ^ 2 / 4 * (x ^ 2)⁻¹) = g := by
      funext x; dsimp only [g]; field_simp
    rw [hfun] at hm
    convert hm.hasDerivWithinAt (s := Set.Ioi 0) using 1
    dsimp only [g']; field_simp [hu_ne]; ring
  have hg_inj : Set.InjOn g (Set.Ioi 0) := by
    intro u hu v hv heq
    have hu_pos : 0 < u := hu
    have hv_pos : 0 < v := hv
    dsimp only [g] at heq
    have h1 := (div_eq_div_iff (by positivity) (by positivity)).mp heq
    have hsq : u ^ 2 = v ^ 2 := by nlinarith [sq_pos_of_pos hr]
    nlinarith
  have hg_img : g '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; dsimp only [g]; positivity
    · intro hs
      refine ⟨r / (2 * Real.sqrt s), by positivity, ?_⟩
      dsimp only [g]
      rw [div_pow, mul_pow, Real.sq_sqrt hs.le]
      field_simp [hr.ne', hs.ne']
      ring
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj
    (fun s : ℝ => (1 / (8 * Real.pi * Real.sqrt (Real.pi * s) * s)) *
      Real.exp (-(r ^ 2 / (4 * s)) - lam ^ 2 * s))
  rw [hg_img] at hchg
  rw [hchg]
  have hcongr :
      (∫ u in Set.Ioi (0 : ℝ),
        |g' u| • ((1 / (8 * Real.pi * Real.sqrt (Real.pi * g u) * g u)) *
          Real.exp (-(r ^ 2 / (4 * g u)) - lam ^ 2 * g u))) =
      (Real.exp (-lam * r) / (2 * Real.pi * Real.sqrt Real.pi * r)) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 * u - (lam * r / 2) / u) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := hu
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have habs : |g' u| = r ^ 2 / (2 * u ^ 3) := by
      dsimp only [g']; rw [abs_neg, abs_of_pos (by positivity)]
    have hsqrt : Real.sqrt (Real.pi * g u) = Real.sqrt Real.pi * (r / (2 * u)) := by
      dsimp only [g]
      have h1 : Real.pi * (r ^ 2 / (4 * u ^ 2)) = Real.pi * (r / (2 * u)) ^ 2 := by ring
      rw [h1, Real.sqrt_mul hpi_pos.le, Real.sqrt_sq (by positivity)]
    have hexp : Real.exp (-(r ^ 2 / (4 * g u)) - lam ^ 2 * g u) =
        Real.exp (-lam * r) * Real.exp (-(1 * u - (lam * r / 2) / u) ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [g]
      field_simp [hr.ne', hu_pos.ne']
      ring
    simp only [smul_eq_mul, habs, hsqrt, hexp]
    dsimp only [g]
    field_simp [hr.ne', hu_pos.ne', hpi_pos.ne', (Real.sqrt_pos.mpr hpi_pos).ne']
    ring
  rw [hcongr, (glasser_integral_Ioi zero_lt_one (by positivity : 0 < lam * r / 2)).2]
  unfold yukawaKernel
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  field_simp [hsqrt_ne, hpi_pos.ne', hr.ne']
  ring

/-- 1D complex Gaussian Fourier integral for `s > 0` and `x ∈ ℝ`:
`∫ p : ℝ, cexp (-(s * p ^ 2 : ℝ) + I * (x * p : ℝ)) = √(π / s) * cexp (-(x ^ 2 / (4 * s) : ℝ))`. -/
private lemma gaussian_fourier_1d {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (∫ p : ℝ, Complex.exp ((-(s * p ^ 2 : ℝ) : ℂ) + Complex.I * ((x * p : ℝ) : ℂ))) =
    ((Real.sqrt (Real.pi / s) * Real.exp (-(x ^ 2 / (4 * s))) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < (s : ℂ).re := by simpa using hs
  have h := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (-x / (2 * s))
  have hfun : (fun p : ℝ => Complex.exp ((-(s * p ^ 2 : ℝ) : ℂ) + Complex.I * ((x * p : ℝ) : ℂ))) =
      fun p : ℝ =>
        ((Real.exp (-(x ^ 2 / (4 * s))) : ℝ) : ℂ) *
          Complex.exp (-(s : ℂ) * ((p : ℂ) + ((-x / (2 * s) : ℝ) : ℂ) * Complex.I) ^ 2) := by
    funext p
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    field_simp [hs_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hfun, integral_const_mul, h]
  have hpow : ((Real.pi : ℂ) / (s : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / s) : ℝ) : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [← Complex.ofReal_div, hhalf, ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hs.le),
        Real.sqrt_eq_rpow]
  rw [hpow]
  push_cast
  ring

/-- Full 3D Euclidean Källén–Lehmann Fourier–Laplace integral at arbitrary spatial displacement
`(t, x₁, x₂)` with `t > 0` and `lam > 0` (Section 5.3 Eq. `(5.3)`). -/
private lemma full_3d_yukawa_fourier_laplace (t x1 x2 lam : ℝ) (ht : 0 < t) (hlam : 0 < lam) :
    Integrable
      (fun p : ℝ × ℝ =>
        Complex.exp ((-(t * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) +
          Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ)) /
        (((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ))
      volume ∧
    (∫ p : ℝ × ℝ,
      Complex.exp ((-(t * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) +
        Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ)) /
      (((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ)) =
    (yukawaKernel (Real.sqrt (t ^ 2 + x1 ^ 2 + x2 ^ 2)) lam : ℂ) := by
  have h86 := sec5_2d_hyperboloid_kallen_lehmann_integral_proof t lam ht hlam
  let fC : ℝ × ℝ → ℂ := fun p =>
    Complex.exp ((-(t * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) +
      Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ)) /
    (((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ)
  have hfC_cont : Continuous fC := by
    have hrad : Continuous (fun p : ℝ × ℝ => Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) :=
      Real.continuous_sqrt.comp
        ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))
    have hden_ne : ∀ p : ℝ × ℝ,
        (((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ) ≠ 0 := by
      intro p
      apply Complex.ofReal_ne_zero.mpr
      have hsq : 0 < Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hnum : Continuous (fun p : ℝ × ℝ =>
        Complex.exp ((-(t * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) +
          Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul hrad).neg).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))))
    have hden : Continuous (fun p : ℝ × ℝ =>
        (((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul hrad))
    exact hnum.div hden hden_ne
  have hfC_int : Integrable fC volume := by
    refine h86.1.mono' hfC_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [fC]
    rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : ((-(t * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) +
        Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ)).re =
        -t * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2) := by
      simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im]
    have hden_pos : 0 < (2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) := by
      have hsq : 0 < Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    rw [hre, abs_of_pos hden_pos]
  -- Define Schwinger kernel `K(s, p)` on `Ioi 0 × (ℝ × ℝ)`
  let K : ℝ → (ℝ × ℝ) → ℂ := fun s p =>
    (((1 / ((2 * Real.pi) ^ 2 * Real.sqrt (4 * Real.pi * s))) *
      Real.exp (-(t ^ 2 / (4 * s)) - lam ^ 2 * s) : ℝ) : ℂ) *
    Complex.exp ((-(s * p.1 ^ 2 : ℝ) : ℂ) + Complex.I * ((x1 * p.1 : ℝ) : ℂ)) *
    Complex.exp ((-(s * p.2 ^ 2 : ℝ) : ℂ) + Complex.I * ((x2 * p.2 : ℝ) : ℂ))
  let K_abs : ℝ → (ℝ × ℝ) → ℝ := fun s p =>
    (1 / ((2 * Real.pi) ^ 2 * Real.sqrt (4 * Real.pi * s))) *
      Real.exp (-(t ^ 2 / (4 * s)) - (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2) * s)
  have hK_norm : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ p : ℝ × ℝ, ‖K s p‖ = K_abs s p := by
    intro s hs p
    have hs_pos : 0 < s := hs
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    dsimp only [K, K_abs]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), Complex.norm_exp, Complex.norm_exp]
    have hre1 : ((-(s * p.1 ^ 2 : ℝ) : ℂ) + Complex.I * ((x1 * p.1 : ℝ) : ℂ)).re = -(s * p.1 ^ 2) := by
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
                 Complex.I_im, Complex.ofReal_im]
      ring
    have hre2 : ((-(s * p.2 ^ 2 : ℝ) : ℂ) + Complex.I * ((x2 * p.2 : ℝ) : ℂ)).re = -(s * p.2 ^ 2) := by
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
                 Complex.I_im, Complex.ofReal_im]
      ring
    rw [hre1, hre2, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2; ring
  -- For fixed `p`, `∫ s in Ioi 0, K s p = fC p`
  have hK_int_s : ∀ p : ℝ × ℝ, (∫ s in Set.Ioi (0 : ℝ), K s p) = fC p := by
    intro p
    let ω := Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
    have hω_sq : ω ^ 2 = lam ^ 2 + p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hfactor : ∀ s ∈ Set.Ioi (0 : ℝ),
        K s p =
        (Complex.exp (Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ)) /
          (((2 * Real.pi) ^ 2 : ℝ) : ℂ)) *
        (((1 / Real.sqrt (4 * Real.pi * s)) *
          Real.exp (-(t ^ 2 / (4 * s)) - ω ^ 2 * s) : ℝ) : ℂ) := by
      intro s _
      dsimp only [K]
      rw [mul_assoc, ← Complex.exp_add]
      have hexp :
          ((-(s * p.1 ^ 2 : ℝ) : ℂ) + Complex.I * ((x1 * p.1 : ℝ) : ℂ)) +
          ((-(s * p.2 ^ 2 : ℝ) : ℂ) + Complex.I * ((x2 * p.2 : ℝ) : ℂ)) =
          ((-(s * (p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ) + Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_mul]
      have hrexp : Real.exp (-(t ^ 2 / (4 * s)) - lam ^ 2 * s) * Real.exp (-(s * (p.1 ^ 2 + p.2 ^ 2))) =
          Real.exp (-(t ^ 2 / (4 * s)) - ω ^ 2 * s) := by
        rw [← Real.exp_add, hω_sq]; congr 1; ring
      have hrexpC : ((Real.exp (-(t ^ 2 / (4 * s)) - lam ^ 2 * s) : ℝ) : ℂ) *
          ((Real.exp (-(s * (p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℝ) : ℂ) =
          ((Real.exp (-(t ^ 2 / (4 * s)) - ω ^ 2 * s) : ℝ) : ℂ) := by
        exact_mod_cast hrexp
      calc ((1 / ((2 * Real.pi) ^ 2 * Real.sqrt (4 * Real.pi * s)) : ℝ) : ℂ) *
            ((Real.exp (-(t ^ 2 / (4 * s)) - lam ^ 2 * s) : ℝ) : ℂ) *
            (((Real.exp (-(s * (p.1 ^ 2 + p.2 ^ 2))) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ)))
          = (Complex.exp (Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ)) /
              (((2 * Real.pi) ^ 2 : ℝ) : ℂ)) *
            (((1 / Real.sqrt (4 * Real.pi * s) : ℝ) : ℂ) *
              (((Real.exp (-(t ^ 2 / (4 * s)) - lam ^ 2 * s) : ℝ) : ℂ) *
                ((Real.exp (-(s * (p.1 ^ 2 + p.2 ^ 2))) : ℝ) : ℂ))) := by
            push_cast; ring
        _ = (Complex.exp (Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ)) /
              (((2 * Real.pi) ^ 2 : ℝ) : ℂ)) *
            (((1 / Real.sqrt (4 * Real.pi * s) : ℝ) : ℂ) *
              ((Real.exp (-(t ^ 2 / (4 * s)) - ω ^ 2 * s) : ℝ) : ℂ)) := by rw [hrexpC]
        _ = _ := by rw [Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hfactor, integral_const_mul]
    have hreal : (∫ s in Set.Ioi (0 : ℝ),
        (((1 / Real.sqrt (4 * Real.pi * s)) *
          Real.exp (-(t ^ 2 / (4 * s)) - ω ^ 2 * s) : ℝ) : ℂ)) =
        ((∫ s in Set.Ioi (0 : ℝ),
          (1 / Real.sqrt (4 * Real.pi * s)) *
            Real.exp (-(t ^ 2 / (4 * s)) - ω ^ 2 * s) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hreal, schwinger_proper_time_half ht hω_pos]
    dsimp only [fC, ω]
    rw [Complex.exp_add, ← Complex.ofReal_exp, neg_mul]
    push_cast
    ring
  -- Joint integrability of `K` on `(volume.restrict (Set.Ioi 0)).prod volume` via Tonelli
  have hK_joint_int : Integrable (Function.uncurry K)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (ℝ × ℝ))) := by
    have hK_meas : AEStronglyMeasurable (Function.uncurry K)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (ℝ × ℝ))) := by
      have hcont : ContinuousOn (Function.uncurry K) (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ))) := by
        intro q hq
        have hs_pos : 0 < q.1 := hq.1
        have hden_ne : (2 * Real.pi) ^ 2 * Real.sqrt (4 * Real.pi * q.1) ≠ 0 := by
          have hpi := Real.pi_pos
          have hsq := Real.sqrt_pos.mpr (by positivity : 0 < 4 * Real.pi * q.1)
          positivity
        have hc1 : ContinuousAt (fun x : ℝ × (ℝ × ℝ) =>
            (((1 / ((2 * Real.pi) ^ 2 * Real.sqrt (4 * Real.pi * x.1))) *
              Real.exp (-(t ^ 2 / (4 * x.1)) - lam ^ 2 * x.1) : ℝ) : ℂ)) q :=
          Complex.continuous_ofReal.continuousAt.comp
            ((continuousAt_const.div
              (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
                (continuousAt_const.mul continuousAt_fst))) hden_ne).mul
              (Real.continuous_exp.continuousAt.comp
                (((continuousAt_const.div (continuousAt_const.mul continuousAt_fst)
                  (mul_ne_zero (by norm_num) hs_pos.ne')).neg).sub
                  (continuousAt_const.mul continuousAt_fst))))
        have hc2 : ContinuousAt (fun x : ℝ × (ℝ × ℝ) =>
            Complex.exp ((-(x.1 * x.2.1 ^ 2 : ℝ) : ℂ) + Complex.I * ((x1 * x.2.1 : ℝ) : ℂ))) q :=
          Complex.continuous_exp.continuousAt.comp
            (((Complex.continuous_ofReal.continuousAt.comp
              (continuousAt_fst.mul ((continuousAt_fst.comp continuousAt_snd).pow 2))).neg).add
              (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
                (continuousAt_const.mul (continuousAt_fst.comp continuousAt_snd)))))
        have hc3 : ContinuousAt (fun x : ℝ × (ℝ × ℝ) =>
            Complex.exp ((-(x.1 * x.2.2 ^ 2 : ℝ) : ℂ) + Complex.I * ((x2 * x.2.2 : ℝ) : ℂ))) q :=
          Complex.continuous_exp.continuousAt.comp
            (((Complex.continuous_ofReal.continuousAt.comp
              (continuousAt_fst.mul ((continuousAt_snd.comp continuousAt_snd).pow 2))).neg).add
              (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
                (continuousAt_const.mul (continuousAt_snd.comp continuousAt_snd)))))
        exact ((hc1.mul hc2).mul hc3).continuousWithinAt
      have hprod_eq : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (ℝ × ℝ)) =
          volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ))) := by
        rw [Measure.restrict_prod_eq_prod_univ]
        rfl
      rw [hprod_eq]
      exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
    refine ⟨hK_meas, ?_⟩
    rw [HasFiniteIntegral]
    have hlint_eq :
        (∫⁻ q, ‖Function.uncurry K q‖ₑ ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume : Measure (ℝ × ℝ)))) =
        ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (K_abs s p) := by
      rw [lintegral_prod _ hK_meas.enorm]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      refine lintegral_congr fun p => ?_
      rw [← ofReal_norm, Function.uncurry_apply_pair, hK_norm s hs p]
    rw [hlint_eq]
    -- Inner `p`-lintegral for each `s > 0` equals `(1 / (8 π √(π s) s)) * exp(-t^2/(4s) - lam^2 s)`
    have hinner_p : ∀ s ∈ Set.Ioi (0 : ℝ),
        (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (K_abs s p)) =
        ENNReal.ofReal ((1 / (8 * Real.pi * Real.sqrt (Real.pi * s) * s)) *
          Real.exp (-(t ^ 2 / (4 * s)) - lam ^ 2 * s)) := by
      intro s hs
      have hs_pos : 0 < s := hs
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hsplit : ∀ p : ℝ × ℝ,
          K_abs s p =
          ((1 / ((2 * Real.pi) ^ 2 * Real.sqrt (4 * Real.pi * s))) *
            Real.exp (-(t ^ 2 / (4 * s)) - lam ^ 2 * s)) *
          (Real.exp (-s * p.1 ^ 2) * Real.exp (-s * p.2 ^ 2)) := by
        intro p
        dsimp only [K_abs]
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; ring
      have hgauss_int : Integrable (fun u : ℝ => Real.exp (-s * u ^ 2)) volume :=
        integrable_exp_neg_mul_sq hs_pos
      have hgauss_lint : (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-s * u ^ 2))) =
          ENNReal.ofReal (Real.sqrt (Real.pi / s)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hgauss_int
          (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le), integral_gaussian s]
      have hprod_lint :
          (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-s * p.1 ^ 2) * Real.exp (-s * p.2 ^ 2))) =
          ENNReal.ofReal (Real.pi / s) := by
        have hm : AEMeasurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal (Real.exp (-s * p.1 ^ 2) * Real.exp (-s * p.2 ^ 2)))
            ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
          (ENNReal.continuous_ofReal.comp
            ((Real.continuous_exp.comp (continuous_const.mul (continuous_fst.pow 2))).mul
              (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.pow 2))))).aemeasurable
        change (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-s * p.1 ^ 2) * Real.exp (-s * p.2 ^ 2))
            ∂((volume : Measure ℝ).prod (volume : Measure ℝ))) = _
        rw [lintegral_prod _ hm]
        have hstep : ∀ p1 : ℝ,
            (∫⁻ p2 : ℝ, ENNReal.ofReal (Real.exp (-s * p1 ^ 2) * Real.exp (-s * p2 ^ 2))) =
            ENNReal.ofReal (Real.exp (-s * p1 ^ 2)) * ENNReal.ofReal (Real.sqrt (Real.pi / s)) := by
          intro p1
          simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hgauss_lint]
        simp_rw [hstep]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          hgauss_lint, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          Real.mul_self_sqrt (by positivity)]
      simp_rw [hsplit, ENNReal.ofReal_mul (by positivity :
        0 ≤ (1 / ((2 * Real.pi) ^ 2 * Real.sqrt (4 * Real.pi * s))) *
          Real.exp (-(t ^ 2 / (4 * s)) - lam ^ 2 * s))]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        hprod_lint, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hsqrt4 : Real.sqrt (4 * Real.pi * s) = 2 * Real.sqrt (Real.pi * s) := by
        have : 4 * Real.pi * s = 2 ^ 2 * (Real.pi * s) := by ring
        rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
      rw [hsqrt4]
      field_simp [hpi_pos.ne', hs_pos.ne', (Real.sqrt_pos.mpr (mul_pos hpi_pos hs_pos)).ne']
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_p]
    -- Outer `s`-lintegral is finite because `s^{-3/2} exp(-t²/(4s) - lam² s)` integrates to `yukawaKernel t lam`!
    -- Specifically, dominate by `g(s)` using `schwinger_proper_time_three_halves` on `t`? Wait:
    -- `schwinger_proper_time_three_halves` is a Bochner integral; check finiteness directly via `u = t/(2√s)`!
    let g : ℝ → ℝ := fun u => t ^ 2 / (4 * u ^ 2)
    let g' : ℝ → ℝ := fun u => -(t ^ 2 / (2 * u ^ 3))
    have hg_deriv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g (g' u) (Set.Ioi 0) u := by
      intro u hu
      have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
      have hp : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * u) / (u ^ 2) ^ 2) u := by
        have h0 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * u ^ (2 - 1)) / (u ^ 2) ^ 2) u :=
          (hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu_ne)
        convert h0 using 1; ring
      have hm := hp.const_mul (t ^ 2 / 4)
      have hfun : (fun x : ℝ => t ^ 2 / 4 * (x ^ 2)⁻¹) = g := by
        funext x; dsimp only [g]; field_simp
      rw [hfun] at hm
      convert hm.hasDerivWithinAt (s := Set.Ioi 0) using 1
      dsimp only [g']; field_simp [hu_ne]; ring
    have hg_inj : Set.InjOn g (Set.Ioi 0) := by
      intro u hu v hv heq
      have hu_pos : 0 < u := hu; have hv_pos : 0 < v := hv
      dsimp only [g] at heq
      have h1 := (div_eq_div_iff (by positivity) (by positivity)).mp heq
      have hsq : u ^ 2 = v ^ 2 := by nlinarith [sq_pos_of_pos ht]
      nlinarith
    have hg_img : g '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext s; simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨u, hu, rfl⟩; dsimp only [g]; positivity
      · intro hs
        refine ⟨t / (2 * Real.sqrt s), by positivity, ?_⟩
        dsimp only [g]; rw [div_pow, mul_pow, Real.sq_sqrt hs.le]
        field_simp [ht.ne', hs.ne']; ring
    have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hg_deriv hg_inj
      (fun s : ℝ => ENNReal.ofReal ((1 / (8 * Real.pi * Real.sqrt (Real.pi * s) * s)) *
        Real.exp (-(t ^ 2 / (4 * s)) - lam ^ 2 * s)))
    rw [hg_img] at hchg
    rw [hchg]
    have hgl := glasser_integral_Ioi zero_lt_one (by positivity : 0 < lam * t / 2)
    have hgl_lint :
        (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(1 * u - (lam * t / 2) / u) ^ 2))) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hgl.1
        (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top
    have hcongr_l :
        (∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal |g' u| *
            ENNReal.ofReal ((1 / (8 * Real.pi * Real.sqrt (Real.pi * g u) * g u)) *
              Real.exp (-(t ^ 2 / (4 * g u)) - lam ^ 2 * g u))) =
        ENNReal.ofReal (Real.exp (-lam * t) / (2 * Real.pi * Real.sqrt Real.pi * t)) *
          ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(1 * u - (lam * t / 2) / u) ^ 2)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu_pos : 0 < u := hu
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have habs : |g' u| = t ^ 2 / (2 * u ^ 3) := by
        dsimp only [g']; rw [abs_neg, abs_of_pos (by positivity)]
      have hsqrt : Real.sqrt (Real.pi * g u) = Real.sqrt Real.pi * (t / (2 * u)) := by
        dsimp only [g]
        have h1 : Real.pi * (t ^ 2 / (4 * u ^ 2)) = Real.pi * (t / (2 * u)) ^ 2 := by ring
        rw [h1, Real.sqrt_mul hpi_pos.le, Real.sqrt_sq (by positivity)]
      have hexp : Real.exp (-(t ^ 2 / (4 * g u)) - lam ^ 2 * g u) =
          Real.exp (-lam * t) * Real.exp (-(1 * u - (lam * t / 2) / u) ^ 2) := by
        rw [← Real.exp_add]; congr 1; dsimp only [g]
        field_simp [ht.ne', hu_pos.ne']; ring
      rw [habs, hsqrt, hexp]; dsimp only [g]
      field_simp [ht.ne', hu_pos.ne', hpi_pos.ne', (Real.sqrt_pos.mpr hpi_pos).ne']; ring
    rw [hcongr_l]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgl_lint
  -- Now apply Fubini (`integral_integral_swap`)!
  refine ⟨hfC_int, ?_⟩
  have hswap := integral_integral_swap hK_joint_int
  have hlhs : (∫ p : ℝ × ℝ, fC p) = ∫ p : ℝ × ℝ, ∫ s in Set.Ioi (0 : ℝ), K s p := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => (hK_int_s p).symm)
  rw [hlhs, ← hswap]
  -- Evaluate the inner `p`-integral for each `s > 0` via 1D Gaussian Fourier transform twice!
  have hinner_eval : ∀ s ∈ Set.Ioi (0 : ℝ),
      (∫ p : ℝ × ℝ, K s p) =
      (((1 / (8 * Real.pi * Real.sqrt (Real.pi * s) * s)) *
        Real.exp (-((t ^ 2 + x1 ^ 2 + x2 ^ 2) / (4 * s)) - lam ^ 2 * s) : ℝ) : ℂ) := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    let c0 : ℂ := (((1 / ((2 * Real.pi) ^ 2 * Real.sqrt (4 * Real.pi * s))) *
        Real.exp (-(t ^ 2 / (4 * s)) - lam ^ 2 * s) : ℝ) : ℂ)
    have hK_eq : (fun p : ℝ × ℝ => K s p) = fun p =>
        c0 * (Complex.exp ((-(s * p.1 ^ 2 : ℝ) : ℂ) + Complex.I * ((x1 * p.1 : ℝ) : ℂ)) *
              Complex.exp ((-(s * p.2 ^ 2 : ℝ) : ℂ) + Complex.I * ((x2 * p.2 : ℝ) : ℂ))) := by
      funext p; dsimp only [K, c0]; ring
    rw [hK_eq, integral_const_mul]
    have hprod_eval :
        (∫ p : ℝ × ℝ,
          Complex.exp ((-(s * p.1 ^ 2 : ℝ) : ℂ) + Complex.I * ((x1 * p.1 : ℝ) : ℂ)) *
          Complex.exp ((-(s * p.2 ^ 2 : ℝ) : ℂ) + Complex.I * ((x2 * p.2 : ℝ) : ℂ))) =
        (∫ p1 : ℝ, Complex.exp ((-(s * p1 ^ 2 : ℝ) : ℂ) + Complex.I * ((x1 * p1 : ℝ) : ℂ))) *
        (∫ p2 : ℝ, Complex.exp ((-(s * p2 ^ 2 : ℝ) : ℂ) + Complex.I * ((x2 * p2 : ℝ) : ℂ))) := by
      exact integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (fun p1 : ℝ => Complex.exp ((-(s * p1 ^ 2 : ℝ) : ℂ) + Complex.I * ((x1 * p1 : ℝ) : ℂ)))
        (fun p2 : ℝ => Complex.exp ((-(s * p2 ^ 2 : ℝ) : ℂ) + Complex.I * ((x2 * p2 : ℝ) : ℂ)))
    rw [hprod_eval, gaussian_fourier_1d hs_pos x1, gaussian_fourier_1d hs_pos x2]
    dsimp only [c0]
    norm_cast
    have hsqrt4 : Real.sqrt (4 * Real.pi * s) = 2 * Real.sqrt (Real.pi * s) := by
      have : 4 * Real.pi * s = 2 ^ 2 * (Real.pi * s) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    have hsq_pis : Real.sqrt (Real.pi / s) * Real.sqrt (Real.pi / s) = Real.pi / s :=
      Real.mul_self_sqrt (by positivity)
    have hexp_comb :
        Real.exp (-(t ^ 2 / (4 * s)) - lam ^ 2 * s) *
          Real.exp (-(x1 ^ 2 / (4 * s))) * Real.exp (-(x2 ^ 2 / (4 * s))) =
        Real.exp (-((t ^ 2 + x1 ^ 2 + x2 ^ 2) / (4 * s)) - lam ^ 2 * s) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; field_simp [hs_pos.ne']; ring
    calc (1 / ((2 * Real.pi) ^ 2 * Real.sqrt (4 * Real.pi * s))) *
          Real.exp (-(t ^ 2 / (4 * s)) - lam ^ 2 * s) *
          (Real.sqrt (Real.pi / s) * Real.exp (-(x1 ^ 2 / (4 * s))) *
            (Real.sqrt (Real.pi / s) * Real.exp (-(x2 ^ 2 / (4 * s)))))
        = (1 / ((2 * Real.pi) ^ 2 * (2 * Real.sqrt (Real.pi * s)))) *
          (Real.sqrt (Real.pi / s) * Real.sqrt (Real.pi / s)) *
          (Real.exp (-(t ^ 2 / (4 * s)) - lam ^ 2 * s) *
            Real.exp (-(x1 ^ 2 / (4 * s))) * Real.exp (-(x2 ^ 2 / (4 * s)))) := by
          rw [hsqrt4]; ring
      _ = (1 / ((2 * Real.pi) ^ 2 * (2 * Real.sqrt (Real.pi * s)))) * (Real.pi / s) *
          Real.exp (-((t ^ 2 + x1 ^ 2 + x2 ^ 2) / (4 * s)) - lam ^ 2 * s) := by
          rw [hsq_pis, hexp_comb]
      _ = (1 / (8 * Real.pi * Real.sqrt (Real.pi * s) * s)) *
          Real.exp (-((t ^ 2 + x1 ^ 2 + x2 ^ 2) / (4 * s)) - lam ^ 2 * s) := by
          field_simp [hpi_pos.ne', hs_pos.ne', (Real.sqrt_pos.mpr (mul_pos hpi_pos hs_pos)).ne']
          ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_eval]
  have hreal_outer :
      (∫ s in Set.Ioi (0 : ℝ),
        (((1 / (8 * Real.pi * Real.sqrt (Real.pi * s) * s)) *
          Real.exp (-((t ^ 2 + x1 ^ 2 + x2 ^ 2) / (4 * s)) - lam ^ 2 * s) : ℝ) : ℂ)) =
      ((∫ s in Set.Ioi (0 : ℝ),
        (1 / (8 * Real.pi * Real.sqrt (Real.pi * s) * s)) *
          Real.exp (-((t ^ 2 + x1 ^ 2 + x2 ^ 2) / (4 * s)) - lam ^ 2 * s) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hreal_outer]
  let r : ℝ := Real.sqrt (t ^ 2 + x1 ^ 2 + x2 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = t ^ 2 + x1 ^ 2 + x2 ^ 2 := Real.sq_sqrt (by positivity)
  have hfinal := schwinger_proper_time_three_halves hr_pos hlam
  rw [hr_sq] at hfinal
  exact congrArg (fun y : ℝ => (y : ℂ)) hfinal

/-- `#106` (`sec5_tempered_kl_shell_disintegration_and_3d_yukawa_bridge`, Section 5.3 Eq. `(5.3)`):
1. **Polynomial temperedness → Yukawa integrability for all `r > 0`:** for any `m > 0`, measure
 `σ`, and `N : ℕ` with `IntegrableOn (fun lam => ((1 + lam) ^ N)⁻¹) (Set.Ici m) σ`, proves
 `IntegrableOn (yukawaKernel r) (Set.Ici m) σ` for EVERY `r > 0` (directly discharging
 `MainTheoremSystem.spinMeasure_integrable_one` at `r = 1` without finite total mass).
2. **Full 3D Euclidean Källén–Lehmann Fourier–Laplace integral at arbitrary displacement
 `(t, x₁, x₂)` (`t > 0`, `lam > 0`):** extends `#86` from `x = 0` to general `(t, x₁, x₂) ∈ ℝ³`
 via Schwinger proper-time representation and 1D complex Gaussian Fourier transform, proving
 Lebesgue integrability on `ℝ × ℝ` and exact evaluation `(yukawaKernel √(t² + x₁² + x₂²) lam : ℂ)`.
3. **Direct discharge of `MainTheoremSystem.spinMeasure_integrable_one` & `spinCov_eq_kl`:**
 from polynomial temperedness plus either positive-time 3D spectral shell disintegration OR real
 axis shell disintegration (`#86`), directly proves `spinMeasure_integrable_one` and
 `spinCov_eq_kl` (`∀ r > 0, spinCov r = kallenLehmannCov σ m r`). For `t > 0`, the 3D formula also gives
 `spinCov3D (t, x₁, x₂) = (kallenLehmannCov σ m √(t² + x₁² + x₂²) : ℂ)`. -/
theorem sec5_tempered_kl_shell_disintegration_and_3d_yukawa_bridge_proof :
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
        (∀ r : ℝ, 0 < r → spinCov r = kallenLehmannCov σ m r)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Clause 1: Temperedness -> Yukawa integrability for all r > 0 and r = 1
    intro m hm σ N htemp
    exact ⟨fun r hr => integrableOn_yukawaKernel_of_tempered hm hr σ N htemp,
      integrableOn_yukawaKernel_of_tempered hm zero_lt_one σ N htemp⟩
  · -- Clause 2: Full 3D Euclidean KL Fourier-Laplace integral
    intro t x1 x2 lam ht hlam
    exact full_3d_yukawa_fourier_laplace t x1 x2 lam ht hlam
  · -- Clause 3: 3D complex shell disintegration -> spinMeasure_integrable_one, spinCov_eq_kl, and spinCov3D for t > 0
    intro m hm σ N htemp spinCov3D spinCov hdisint haxis
    have hint1 : IntegrableOn (yukawaKernel 1) (Set.Ici m) σ :=
      integrableOn_yukawaKernel_of_tempered hm zero_lt_one σ N htemp
    have h3d : ∀ (t x1 x2 : ℝ), 0 < t →
        spinCov3D (t, x1, x2) =
          (kallenLehmannCov σ m (Real.sqrt (t ^ 2 + x1 ^ 2 + x2 ^ 2)) : ℂ) := by
      intro t x1 x2 ht
      rw [hdisint t x1 x2 ht]
      have hcongr :
          (∫ lam in Set.Ici m,
            (∫ p : ℝ × ℝ,
              Complex.exp ((-(t * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) +
                Complex.I * ((x1 * p.1 + x2 * p.2 : ℝ) : ℂ)) /
              (((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ))
            ∂σ) =
          ∫ lam in Set.Ici m, (yukawaKernel (Real.sqrt (t ^ 2 + x1 ^ 2 + x2 ^ 2)) lam : ℂ) ∂σ :=
        setIntegral_congr_fun measurableSet_Ici fun lam hlam =>
          (full_3d_yukawa_fourier_laplace t x1 x2 lam ht (lt_of_lt_of_le hm hlam)).2
      rw [hcongr]
      have hreal_kl :
          (∫ lam in Set.Ici m, (yukawaKernel (Real.sqrt (t ^ 2 + x1 ^ 2 + x2 ^ 2)) lam : ℂ) ∂σ) =
          ((∫ lam in Set.Ici m, yukawaKernel (Real.sqrt (t ^ 2 + x1 ^ 2 + x2 ^ 2)) lam ∂σ : ℝ) : ℂ) :=
        integral_ofReal
      rw [hreal_kl]
      rfl
    have hkl : ∀ r : ℝ, 0 < r → spinCov r = kallenLehmannCov σ m r := by
      intro r hr
      have h1 := haxis r hr
      rw [h3d r 0 0 hr] at h1
      have hsq : Real.sqrt (r ^ 2 + 0 ^ 2 + 0 ^ 2) = r := by
        simp [Real.sqrt_sq hr.le]
      rw [hsq] at h1
      exact Complex.ofReal_injective h1
    exact ⟨hint1, hkl, h3d⟩
  · -- Clause 4: Real axis shell disintegration via #86 -> spinMeasure_integrable_one & spinCov_eq_kl
    intro m hm σ N htemp spinCov hdisint
    have hint1 : IntegrableOn (yukawaKernel 1) (Set.Ici m) σ :=
      integrableOn_yukawaKernel_of_tempered hm zero_lt_one σ N htemp
    have hkl : ∀ r : ℝ, 0 < r → spinCov r = kallenLehmannCov σ m r := by
      intro r hr
      rw [hdisint r hr]
      unfold kallenLehmannCov
      exact setIntegral_congr_fun measurableSet_Ici fun lam hlam =>
        (sec5_2d_hyperboloid_kallen_lehmann_integral_proof r lam hr (lt_of_lt_of_le hm hlam)).2
    exact ⟨hint1, hkl⟩

end IsingStableParticles.Proofs
