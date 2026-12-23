-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Proofs.Wave3SpectralAndIsing
public import IsingStableParticles.Proofs.Wave8Lemma42SamplingAndIBPCook

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# (Section 5.4 Deep Closure): Concrete `C²` Non-Stationary-Phase `N = 2` IBP Chain &
Relativistic Mass-Shell Phase Derivative Bounds

A standalone theorem for Section 5.4 (no interface records):
1. **General `C²` amplitude + `C³` non-stationary phase → concrete `N = 2` IBP chain (`Clause 1`):**
 From any `C²` complex amplitude `h₀` vanishing with `h₀'` at the endpoints of `[a, b]` and any
 `C³` real phase `φ` with `|φ'| ≥ c_φ > 0`, `|φ''| ≤ M₂`, `|φ'''| ≤ M₃` on `[a, b]`, explicitly
 constructs the `N = 2` IBP derivative chain `h : Fin 3 → ℝ → ℂ` (`h 0 = h₀`, `h 1`, `h 2`),
 proves all continuity, `HasDerivAt`, and endpoint-vanishing conditions, proves the explicit
 pointwise bound `‖h 2 k‖ ≤ A₂ / c_φ² + 3 A₁ M₂ / c_φ³ + A₀ (M₃ / c_φ³ + 3 M₂² / c_φ⁴)`, and
 deduces `‖∫ k in a..b, h₀ k * exp(I t φ(k))‖ ≤ ((b - a) * B₂) / |t|²` for all `t ≠ 0`.
2. **Concrete relativistic mass-shell phase `φ(p₁) = √(m² + p₁² + p₂²) - v₁ p₁ - v₂ p₂` (`Clause 2`):**
 Computes exact 1st, 2nd, and 3rd derivatives `φ'(p₁) = p₁ / ω - v₁`,
 `φ''(p₁) = (m² + p₂²) / ω³`, `φ'''(p₁) = -3 p₁ (m² + p₂²) / ω⁵` (`ω = √(m² + p₁² + p₂²)`),
 proves global uniform bounds `0 < φ''(p₁) ≤ 1 / m` and `|φ'''(p₁)| ≤ 3 / m²`, and plugs directly
 into Clause 1 on any compact interval outside the velocity cone (`|p₁ / ω - v₁| ≥ δ > 0`).
3. **Finite-sum `C²` non-stationary oscillatory domination → `C / (1 + t²)` bound (`Clause 3`):**
 Chains Clause 1 into `#108(1)` to discharge the `C / (1 + t²)` Cook / boost-interpolation
 derivative bound directly from `C²` amplitudes and non-stationary phases without manually
 supplying `h 1, h 2`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open Complex
open scoped BigOperators

private lemma ofReal_hasDerivAt_local {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y : ℝ => (f y : ℂ)) (f' : ℂ) x :=
  hf.ofReal_comp

private lemma c2_ibp_chain_construction
    (a b : ℝ) (hab : a ≤ b)
    (φ φ' φ'' φ''' : ℝ → ℝ) (c_φ M2 M3 : ℝ)
    (hc_φ : 0 < c_φ) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3)
    (hφ1 : ∀ k ∈ Set.Icc a b, HasDerivAt φ (φ' k) k)
    (hφ2 : ∀ k ∈ Set.Icc a b, HasDerivAt φ' (φ'' k) k)
    (hφ3 : ∀ k ∈ Set.Icc a b, HasDerivAt φ'' (φ''' k) k)
    (hφ_c : ContinuousOn φ (Set.Icc a b))
    (hφ'_c : ContinuousOn φ' (Set.Icc a b))
    (hφ''_c : ContinuousOn φ'' (Set.Icc a b))
    (hφ'''_c : ContinuousOn φ''' (Set.Icc a b))
    (hφ'_lb : ∀ k ∈ Set.Icc a b, c_φ ≤ |φ' k|)
    (hφ''_ub : ∀ k ∈ Set.Icc a b, |φ'' k| ≤ M2)
    (hφ'''_ub : ∀ k ∈ Set.Icc a b, |φ''' k| ≤ M3)
    (h0 h0' h0'' : ℝ → ℂ) (A0 A1 A2 : ℝ)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (hh1 : ∀ k ∈ Set.Icc a b, HasDerivAt h0 (h0' k) k)
    (hh2 : ∀ k ∈ Set.Icc a b, HasDerivAt h0' (h0'' k) k)
    (hh0_c : ContinuousOn h0 (Set.Icc a b))
    (hh0'_c : ContinuousOn h0' (Set.Icc a b))
    (hh0''_c : ContinuousOn h0'' (Set.Icc a b))
    (hh0_bd : h0 a = 0 ∧ h0 b = 0)
    (hh0'_bd : h0' a = 0 ∧ h0' b = 0)
    (hh0_ub : ∀ k ∈ Set.Icc a b, ‖h0 k‖ ≤ A0)
    (hh0'_ub : ∀ k ∈ Set.Icc a b, ‖h0' k‖ ≤ A1)
    (hh0''_ub : ∀ k ∈ Set.Icc a b, ‖h0'' k‖ ≤ A2) :
    let B2 : ℝ := A2 / c_φ ^ 2 + 3 * A1 * M2 / c_φ ^ 3 + A0 * (M3 / c_φ ^ 3 + 3 * M2 ^ 2 / c_φ ^ 4)
    ∃ h : Fin 3 → ℝ → ℂ,
      h 0 = h0 ∧
      (∀ k ∈ Set.Icc a b, φ' k ≠ 0) ∧
      (∀ m : Fin 3, ContinuousOn (h m) (Set.Icc a b)) ∧
      (∀ m : Fin 2, ∀ k ∈ Set.Icc a b,
        HasDerivAt (fun x => h m.castSucc x / (Complex.I * (φ' x : ℂ))) (h m.succ k) k) ∧
      (∀ m : Fin 2, h m.castSucc a = 0 ∧ h m.castSucc b = 0) ∧
      (∀ k ∈ Set.Icc a b, ‖h (Fin.last 2) k‖ ≤ B2) ∧
      (∫ k in a..b, ‖h (Fin.last 2) k‖) ≤ (b - a) * B2 ∧
      (∀ t : ℝ, t ≠ 0 →
        ‖∫ k in a..b, h0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
          ((b - a) * B2) / |t| ^ 2) := by
  intro B2
  have hφ'_ne : ∀ k ∈ Set.Icc a b, φ' k ≠ 0 := fun k hk h0k => by
    have hlb := hφ'_lb k hk
    rw [h0k, abs_zero] at hlb
    linarith
  have hIφ'_ne : ∀ k ∈ Set.Icc a b, Complex.I * (φ' k : ℂ) ≠ 0 := fun k hk =>
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hφ'_ne k hk))
  let h1 : ℝ → ℂ := fun x =>
    (h0' x * (φ' x : ℂ) - h0 x * (φ'' x : ℂ)) / (Complex.I * ((φ' x : ℂ) ^ 2))
  let h2 : ℝ → ℂ := fun x =>
    -(h0'' x / ((φ' x : ℂ) ^ 2) -
      3 * h0' x * (φ'' x : ℂ) / ((φ' x : ℂ) ^ 3) -
      h0 x * (φ''' x : ℂ) / ((φ' x : ℂ) ^ 3) +
      3 * h0 x * ((φ'' x : ℂ) ^ 2) / ((φ' x : ℂ) ^ 4))
  let h : Fin 3 → ℝ → ℂ := ![h0, h1, h2]
  have hφ'_cC : ContinuousOn (fun x => (φ' x : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hφ'_c
  have hφ''_cC : ContinuousOn (fun x => (φ'' x : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hφ''_c
  have hφ'''_cC : ContinuousOn (fun x => (φ''' x : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hφ'''_c
  have hh1_c : ContinuousOn h1 (Set.Icc a b) := by
    dsimp only [h1]
    refine ((hh0'_c.mul hφ'_cC).sub (hh0_c.mul hφ''_cC)).div
      (continuousOn_const.mul (hφ'_cC.pow 2)) fun x hx => ?_
    exact mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hφ'_ne x hx)))
  have hh2_c : ContinuousOn h2 (Set.Icc a b) := by
    dsimp only [h2]
    refine ContinuousOn.neg ?_
    have t1 : ContinuousOn (fun x => h0'' x / (φ' x : ℂ) ^ 2) (Set.Icc a b) :=
      hh0''_c.div (hφ'_cC.pow 2) fun x hx =>
        pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hφ'_ne x hx))
    have t2 : ContinuousOn (fun x => 3 * h0' x * (φ'' x : ℂ) / (φ' x : ℂ) ^ 3) (Set.Icc a b) :=
      ((continuousOn_const.mul hh0'_c).mul hφ''_cC).div (hφ'_cC.pow 3) fun x hx =>
        pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (hφ'_ne x hx))
    have t3 : ContinuousOn (fun x => h0 x * (φ''' x : ℂ) / (φ' x : ℂ) ^ 3) (Set.Icc a b) :=
      (hh0_c.mul hφ'''_cC).div (hφ'_cC.pow 3) fun x hx =>
        pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (hφ'_ne x hx))
    have t4 : ContinuousOn (fun x => 3 * h0 x * (φ'' x : ℂ) ^ 2 / (φ' x : ℂ) ^ 4) (Set.Icc a b) :=
      ((continuousOn_const.mul hh0_c).mul (hφ''_cC.pow 2)).div (hφ'_cC.pow 4) fun x hx =>
        pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (hφ'_ne x hx))
    exact ((t1.sub t2).sub t3).add t4
  have hderiv0 : ∀ k ∈ Set.Icc a b,
      HasDerivAt (fun x => h0 x / (Complex.I * (φ' x : ℂ))) (h1 k) k := by
    intro k hk
    have hden_d : HasDerivAt (fun x => Complex.I * (φ' x : ℂ)) (Complex.I * (φ'' k : ℂ)) k :=
      (ofReal_hasDerivAt_local (hφ2 k hk)).const_mul Complex.I
    have hq := (hh1 k hk).div hden_d (hIφ'_ne k hk)
    convert hq using 1
    dsimp only [h1]
    have hne : (φ' k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ'_ne k hk)
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hne, hI]
  have hderiv1 : ∀ k ∈ Set.Icc a b,
      HasDerivAt (fun x => h1 x / (Complex.I * (φ' x : ℂ))) (h2 k) k := by
    intro k hk
    have hne : (φ' k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ'_ne k hk)
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hfun_eq : (fun x => h1 x / (Complex.I * (φ' x : ℂ))) =
        fun x => -(h0' x * (φ' x : ℂ) - h0 x * (φ'' x : ℂ)) / ((φ' x : ℂ) ^ 3) := by
      funext x
      dsimp only [h1]
      rw [div_div]
      have hden_eq : Complex.I * (φ' x : ℂ) ^ 2 * (Complex.I * (φ' x : ℂ)) =
          -((φ' x : ℂ) ^ 3) := by
        calc Complex.I * (φ' x : ℂ) ^ 2 * (Complex.I * (φ' x : ℂ))
            = Complex.I ^ 2 * (φ' x : ℂ) ^ 3 := by ring
          _ = -((φ' x : ℂ) ^ 3) := by rw [Complex.I_sq]; ring
      rw [hden_eq, div_neg, neg_div]
    rw [hfun_eq]
    have hd_num1 : HasDerivAt (fun x => h0' x * (φ' x : ℂ))
        (h0'' k * (φ' k : ℂ) + h0' k * (φ'' k : ℂ)) k :=
      (hh2 k hk).mul (ofReal_hasDerivAt_local (hφ2 k hk))
    have hd_num2 : HasDerivAt (fun x => h0 x * (φ'' x : ℂ))
        (h0' k * (φ'' k : ℂ) + h0 k * (φ''' k : ℂ)) k :=
      (hh1 k hk).mul (ofReal_hasDerivAt_local (hφ3 k hk))
    have hd_num : HasDerivAt (fun x => -(h0' x * (φ' x : ℂ) - h0 x * (φ'' x : ℂ)))
        (-(h0'' k * (φ' k : ℂ) + h0' k * (φ'' k : ℂ) -
          (h0' k * (φ'' k : ℂ) + h0 k * (φ''' k : ℂ)))) k :=
      (hd_num1.sub hd_num2).neg
    have hd_den : HasDerivAt (fun x => (φ' x : ℂ) ^ 3)
        (3 * (φ' k : ℂ) ^ 2 * (φ'' k : ℂ)) k := by
      simpa using (ofReal_hasDerivAt_local (hφ2 k hk)).fun_pow 3
    have hq := hd_num.div hd_den (pow_ne_zero 3 hne)
    convert hq using 1
    dsimp only [h2]
    field_simp [hne]
    ring
  have hh1_bd : h1 a = 0 ∧ h1 b = 0 := by
    dsimp only [h1]
    constructor <;> simp [hh0_bd.1, hh0_bd.2, hh0'_bd.1, hh0'_bd.2]
  have hh2_ub : ∀ k ∈ Set.Icc a b, ‖h2 k‖ ≤ B2 := by
    intro k hk
    dsimp only [h2, B2]
    rw [norm_neg]
    have hφk_lb : c_φ ≤ ‖(φ' k : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hφ'_lb k hk
    have hφk_pos : 0 < ‖(φ' k : ℂ)‖ := lt_of_lt_of_le hc_φ hφk_lb
    have hφ2_ub : ‖(φ'' k : ℂ)‖ ≤ M2 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hφ''_ub k hk
    have hφ3_ub : ‖(φ''' k : ℂ)‖ ≤ M3 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hφ'''_ub k hk
    have h1_bd : ‖h0'' k / (φ' k : ℂ) ^ 2‖ ≤ A2 / c_φ ^ 2 := by
      rw [norm_div, norm_pow]
      exact div_le_div₀ hA2 (hh0''_ub k hk) (by positivity) (pow_le_pow_left₀ hc_φ.le hφk_lb 2)
    have h2_bd : ‖3 * h0' k * (φ'' k : ℂ) / (φ' k : ℂ) ^ 3‖ ≤ 3 * A1 * M2 / c_φ ^ 3 := by
      rw [norm_div, norm_mul, norm_mul, norm_pow]
      have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [h3]
      refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hc_φ.le hφk_lb 3)
      have h12 : 3 * ‖h0' k‖ * ‖(φ'' k : ℂ)‖ ≤ 3 * A1 * M2 := by
        have ha : 3 * ‖h0' k‖ ≤ 3 * A1 := by linarith [hh0'_ub k hk]
        exact mul_le_mul ha hφ2_ub (norm_nonneg _) (by positivity)
      exact h12
    have h3_bd : ‖h0 k * (φ''' k : ℂ) / (φ' k : ℂ) ^ 3‖ ≤ A0 * M3 / c_φ ^ 3 := by
      rw [norm_div, norm_mul, norm_pow]
      exact div_le_div₀ (by positivity)
        (mul_le_mul (hh0_ub k hk) hφ3_ub (norm_nonneg _) hA0)
        (by positivity) (pow_le_pow_left₀ hc_φ.le hφk_lb 3)
    have h4_bd : ‖3 * h0 k * (φ'' k : ℂ) ^ 2 / (φ' k : ℂ) ^ 4‖ ≤ 3 * A0 * M2 ^ 2 / c_φ ^ 4 := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
      have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [h3]
      refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hc_φ.le hφk_lb 4)
      have ha : 3 * ‖h0 k‖ ≤ 3 * A0 := by linarith [hh0_ub k hk]
      exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) hφ2_ub 2) (by positivity) (by positivity)
    have htri1 := norm_add_le
      (h0'' k / (φ' k : ℂ) ^ 2 - 3 * h0' k * (φ'' k : ℂ) / (φ' k : ℂ) ^ 3 -
        h0 k * (φ''' k : ℂ) / (φ' k : ℂ) ^ 3)
      (3 * h0 k * (φ'' k : ℂ) ^ 2 / (φ' k : ℂ) ^ 4)
    have htri2 := norm_sub_le
      (h0'' k / (φ' k : ℂ) ^ 2 - 3 * h0' k * (φ'' k : ℂ) / (φ' k : ℂ) ^ 3)
      (h0 k * (φ''' k : ℂ) / (φ' k : ℂ) ^ 3)
    have htri3 := norm_sub_le
      (h0'' k / (φ' k : ℂ) ^ 2)
      (3 * h0' k * (φ'' k : ℂ) / (φ' k : ℂ) ^ 3)
    have hcomb : A2 / c_φ ^ 2 + 3 * A1 * M2 / c_φ ^ 3 + A0 * M3 / c_φ ^ 3 +
        3 * A0 * M2 ^ 2 / c_φ ^ 4 =
        A2 / c_φ ^ 2 + 3 * A1 * M2 / c_φ ^ 3 + A0 * (M3 / c_φ ^ 3 + 3 * M2 ^ 2 / c_φ ^ 4) := by
      ring
    linarith
  have hcont_all : ∀ m : Fin 3, ContinuousOn (h m) (Set.Icc a b) := by
    intro m; fin_cases m
    · exact hh0_c
    · exact hh1_c
    · exact hh2_c
  have hderiv_all : ∀ m : Fin 2, ∀ k ∈ Set.Icc a b,
      HasDerivAt (fun x => h m.castSucc x / (Complex.I * (φ' x : ℂ))) (h m.succ k) k := by
    intro m k hk; fin_cases m
    · exact hderiv0 k hk
    · exact hderiv1 k hk
  have hbd_all : ∀ m : Fin 2, h m.castSucc a = 0 ∧ h m.castSucc b = 0 := by
    intro m; fin_cases m
    · exact hh0_bd
    · exact hh1_bd
  have hint_le : (∫ k in a..b, ‖h (Fin.last 2) k‖) ≤ (b - a) * B2 := by
    have hnorm_c : ContinuousOn (fun k => ‖h2 k‖) (Set.Icc a b) := hh2_c.norm
    have hle_int := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
      (hnorm_c.intervalIntegrable_of_Icc hab)
      intervalIntegrable_const
      (fun k hk => hh2_ub k hk)
    simpa [h, intervalIntegral.integral_const, smul_eq_mul] using hle_int
  refine ⟨h, rfl, hφ'_ne, hcont_all, hderiv_all, hbd_all, fun k hk => hh2_ub k hk, hint_le, ?_⟩
  intro t ht
  have hibp := sec5_asymptotic_wick_and_nonstationary_ibp_proof.2.2.2
    a b hab 2 φ φ' h hφ1 hφ'_ne hφ_c hcont_all hderiv_all hbd_all t ht
  exact le_trans hibp (div_le_div_of_nonneg_right hint_le (by positivity))

private lemma relativistic_phase_deriv_bounds (m p2 v1 v2 : ℝ) (hm : 0 < m) :
    let ω : ℝ → ℝ := fun p1 => Real.sqrt (m ^ 2 + p1 ^ 2 + p2 ^ 2)
    let φ : ℝ → ℝ := fun p1 => ω p1 - v1 * p1 - v2 * p2
    let φ' : ℝ → ℝ := fun p1 => p1 / ω p1 - v1
    let φ'' : ℝ → ℝ := fun p1 => (m ^ 2 + p2 ^ 2) / (ω p1) ^ 3
    let φ''' : ℝ → ℝ := fun p1 => -(3 * p1 * (m ^ 2 + p2 ^ 2)) / (ω p1) ^ 5
    (∀ p1 : ℝ, m ≤ ω p1 ∧ 0 < ω p1) ∧
    (∀ p1 : ℝ, HasDerivAt φ (φ' p1) p1) ∧
    (∀ p1 : ℝ, HasDerivAt φ' (φ'' p1) p1) ∧
    (∀ p1 : ℝ, HasDerivAt φ'' (φ''' p1) p1) ∧
    Continuous φ ∧ Continuous φ' ∧ Continuous φ'' ∧ Continuous φ''' ∧
    (∀ p1 : ℝ, 0 < φ'' p1 ∧ |φ'' p1| ≤ 1 / m) ∧
    (∀ p1 : ℝ, |φ''' p1| ≤ 3 / m ^ 2) := by
  intro ω φ φ' φ'' φ'''
  have hω_ge : ∀ p1 : ℝ, m ≤ ω p1 ∧ 0 < ω p1 := fun p1 => by
    have hle : m ^ 2 ≤ m ^ 2 + p1 ^ 2 + p2 ^ 2 := by nlinarith [sq_nonneg p1, sq_nonneg p2]
    have h1 : m ≤ Real.sqrt (m ^ 2 + p1 ^ 2 + p2 ^ 2) := by
      have := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq hm.le] at this
    exact ⟨h1, lt_of_lt_of_le hm h1⟩
  have hω_sq : ∀ p1 : ℝ, (ω p1) ^ 2 = m ^ 2 + p1 ^ 2 + p2 ^ 2 := fun p1 =>
    Real.sq_sqrt (by positivity)
  have hω_d : ∀ p1 : ℝ, HasDerivAt ω (p1 / ω p1) p1 := fun p1 => by
    have hrad_pos : 0 < m ^ 2 + p1 ^ 2 + p2 ^ 2 := by positivity
    have hinner : HasDerivAt (fun x : ℝ => m ^ 2 + x ^ 2 + p2 ^ 2) (2 * p1) p1 := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * p1) p1 := by
        simpa using (hasDerivAt_pow 2 p1)
      have h2 := h1.const_add (m ^ 2)
      have h3 := h2.add_const (p2 ^ 2)
      simpa using h3
    have hrp := hinner.rpow_const (p := (1 : ℝ) / 2) (Or.inl hrad_pos.ne')
    have hfun : (fun x : ℝ => (m ^ 2 + x ^ 2 + p2 ^ 2) ^ ((1 : ℝ) / 2)) = ω :=
      funext fun x => (Real.sqrt_eq_rpow _).symm
    rw [hfun] at hrp
    convert hrp using 1
    have hωp := (hω_ge p1).2.ne'
    have hpow_neg : (m ^ 2 + p1 ^ 2 + p2 ^ 2) ^ ((1 : ℝ) / 2 - 1) = (ω p1)⁻¹ := by
      have hsub : ((1 : ℝ) / 2 - 1) = -((1 : ℝ) / 2) := by ring
      rw [hsub, Real.rpow_neg hrad_pos.le, ← Real.sqrt_eq_rpow]
    rw [hpow_neg]
    field_simp [hωp]
  have hφ1 : ∀ p1 : ℝ, HasDerivAt φ (φ' p1) p1 := fun p1 => by
    have h1 := (hω_d p1).fun_sub ((hasDerivAt_id' p1).const_mul v1)
    have h2 := h1.sub_const (v2 * p2)
    convert h2 using 1
    dsimp only [φ']; ring
  have hφ2 : ∀ p1 : ℝ, HasDerivAt φ' (φ'' p1) p1 := fun p1 => by
    have hωp := (hω_ge p1).2.ne'
    have hq := ((hasDerivAt_id' p1).fun_div (hω_d p1) hωp).sub_const v1
    convert hq using 1
    dsimp only [φ'']
    have hsq := hω_sq p1
    field_simp [hωp]
    nlinarith [hsq]
  have hφ3 : ∀ p1 : ℝ, HasDerivAt φ'' (φ''' p1) p1 := fun p1 => by
    have hωp := (hω_ge p1).2.ne'
    have hden : HasDerivAt (fun x : ℝ => (ω x) ^ 3) (3 * (ω p1) ^ 2 * (p1 / ω p1)) p1 := by
      simpa using (hω_d p1).fun_pow 3
    have hq := (hasDerivAt_const p1 (m ^ 2 + p2 ^ 2)).div hden (pow_ne_zero 3 hωp)
    convert hq using 1
    dsimp only [φ''']
    field_simp [hωp]
    ring
  have hω_c : Continuous ω :=
    Real.continuous_sqrt.comp ((continuous_const.add (continuous_pow 2)).add continuous_const)
  have hφ_c : Continuous φ :=
    (hω_c.sub (continuous_const.mul continuous_id)).sub continuous_const
  have hφ'_c : Continuous φ' :=
    (continuous_id.div hω_c fun p1 => (hω_ge p1).2.ne').sub continuous_const
  have hφ''_c : Continuous φ'' :=
    continuous_const.div (hω_c.pow 3) fun p1 => pow_ne_zero 3 (hω_ge p1).2.ne'
  have hφ'''_c : Continuous φ''' :=
    (((continuous_const.mul continuous_id).mul continuous_const).neg).div (hω_c.pow 5)
      fun p1 => pow_ne_zero 5 (hω_ge p1).2.ne'
  have hφ2_bd : ∀ p1 : ℝ, 0 < φ'' p1 ∧ |φ'' p1| ≤ 1 / m := fun p1 => by
    have hωm := (hω_ge p1).1
    have hωp := (hω_ge p1).2
    have hpos : 0 < φ'' p1 := by dsimp only [φ'']; positivity
    refine ⟨hpos, ?_⟩
    rw [abs_of_pos hpos]
    dsimp only [φ'']
    have hle_num : m ^ 2 + p2 ^ 2 ≤ (ω p1) ^ 2 := by linarith [hω_sq p1, sq_nonneg p1]
    calc (m ^ 2 + p2 ^ 2) / (ω p1) ^ 3
        ≤ (ω p1) ^ 2 / (ω p1) ^ 3 := div_le_div_of_nonneg_right hle_num (by positivity)
      _ = 1 / ω p1 := by field_simp [hωp.ne']
      _ ≤ 1 / m := one_div_le_one_div_of_le hm hωm
  have hφ3_bd : ∀ p1 : ℝ, |φ''' p1| ≤ 3 / m ^ 2 := fun p1 => by
    have hωm := (hω_ge p1).1
    have hωp := (hω_ge p1).2
    dsimp only [φ''']
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (by positivity : 0 < m ^ 2 + p2 ^ 2), abs_of_pos (pow_pos hωp 5)]
    have hp1_le : |p1| ≤ ω p1 := by
      have hsq1 : |p1| ^ 2 ≤ (ω p1) ^ 2 := by
        rw [sq_abs, hω_sq p1]; linarith [sq_nonneg m, sq_nonneg p2]
      exact le_of_sq_le_sq hsq1 hωp.le
    have hnum_le : m ^ 2 + p2 ^ 2 ≤ (ω p1) ^ 2 := by linarith [hω_sq p1, sq_nonneg p1]
    have hprod : 3 * |p1| * (m ^ 2 + p2 ^ 2) ≤ 3 * (ω p1) ^ 3 := by
      have h1 : 3 * |p1| ≤ 3 * ω p1 := by linarith
      calc 3 * |p1| * (m ^ 2 + p2 ^ 2)
          ≤ (3 * ω p1) * (ω p1) ^ 2 := mul_le_mul h1 hnum_le (by positivity) (by positivity)
        _ = 3 * (ω p1) ^ 3 := by ring
    calc 3 * |p1| * (m ^ 2 + p2 ^ 2) / (ω p1) ^ 5
        ≤ 3 * (ω p1) ^ 3 / (ω p1) ^ 5 := div_le_div_of_nonneg_right hprod (by positivity)
      _ = 3 / (ω p1) ^ 2 := by field_simp [hωp.ne']
      _ ≤ 3 / m ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ hm.le hωm 2)
  exact ⟨hω_ge, hφ1, hφ2, hφ3, hφ_c, hφ'_c, hφ''_c, hφ'''_c, hφ2_bd, hφ3_bd⟩

/-- Section 5.4 deep closure (`STANDALONE`, zero external interface records):
1. **Concrete `C²` amplitude + `C³` non-stationary phase → `N = 2` IBP chain & `O(|t|⁻²)` decay:**
 Explicitly constructs `h : Fin 3 → ℝ → ℂ` (`h 0 = h₀`, `h 1`, `h 2`) and proves its explicit
 pointwise/integral norm bound and `((b - a) * B₂) / |t|²` decay for all `t ≠ 0`.
2. **Concrete relativistic mass-shell phase `φ(p₁) = √(m² + p₁² + p₂²) - v₁ p₁ - v₂ p₂`:**
 Proves exact derivatives `φ', φ'', φ'''`, uniform global bounds `0 < φ'' ≤ 1 / m` and
 `|φ'''| ≤ 3 / m²`, and on any compact interval outside the velocity cone (`|p₁/ω - v₁| ≥ δ > 0`)
 directly produces the `N = 2` IBP chain and `O(|t|⁻²)` decay for any `C²` boundary-vanishing
 amplitude `h₀`.
3. **Finite-sum `C²` oscillatory domination → `C / (1 + t²)` bound:**
 Chains Clause 1 into `#108(1)` to discharge the `C / (1 + t²)` Cook / boost-interpolation
 derivative bound directly from `C²` amplitudes and non-stationary phases without manually
 supplying `h 1, h 2`. -/
theorem sec5_c2_nonstationary_ibp_chain_and_relativistic_phase_proof :
    -- Clause 1: General `C²` amplitude + `C³` non-stationary phase -> `N = 2` IBP chain
    (∀ (a b : ℝ), a ≤ b →
       ∀ (φ φ' φ'' φ''' : ℝ → ℝ) (c_φ M2 M3 : ℝ),
       0 < c_φ → 0 ≤ M2 → 0 ≤ M3 →
       (∀ k ∈ Set.Icc a b, HasDerivAt φ (φ' k) k) →
       (∀ k ∈ Set.Icc a b, HasDerivAt φ' (φ'' k) k) →
       (∀ k ∈ Set.Icc a b, HasDerivAt φ'' (φ''' k) k) →
       ContinuousOn φ (Set.Icc a b) → ContinuousOn φ' (Set.Icc a b) →
       ContinuousOn φ'' (Set.Icc a b) → ContinuousOn φ''' (Set.Icc a b) →
       (∀ k ∈ Set.Icc a b, c_φ ≤ |φ' k|) →
       (∀ k ∈ Set.Icc a b, |φ'' k| ≤ M2) →
       (∀ k ∈ Set.Icc a b, |φ''' k| ≤ M3) →
       ∀ (h0 h0' h0'' : ℝ → ℂ) (A0 A1 A2 : ℝ),
       0 ≤ A0 → 0 ≤ A1 → 0 ≤ A2 →
       (∀ k ∈ Set.Icc a b, HasDerivAt h0 (h0' k) k) →
       (∀ k ∈ Set.Icc a b, HasDerivAt h0' (h0'' k) k) →
       ContinuousOn h0 (Set.Icc a b) → ContinuousOn h0' (Set.Icc a b) →
       ContinuousOn h0'' (Set.Icc a b) →
       (h0 a = 0 ∧ h0 b = 0) → (h0' a = 0 ∧ h0' b = 0) →
       (∀ k ∈ Set.Icc a b, ‖h0 k‖ ≤ A0) →
       (∀ k ∈ Set.Icc a b, ‖h0' k‖ ≤ A1) →
       (∀ k ∈ Set.Icc a b, ‖h0'' k‖ ≤ A2) →
       let B2 : ℝ := A2 / c_φ ^ 2 + 3 * A1 * M2 / c_φ ^ 3 +
         A0 * (M3 / c_φ ^ 3 + 3 * M2 ^ 2 / c_φ ^ 4)
       ∃ h : Fin 3 → ℝ → ℂ,
         h 0 = h0 ∧
         (∀ k ∈ Set.Icc a b, φ' k ≠ 0) ∧
         (∀ m : Fin 3, ContinuousOn (h m) (Set.Icc a b)) ∧
         (∀ m : Fin 2, ∀ k ∈ Set.Icc a b,
           HasDerivAt (fun x => h m.castSucc x / (Complex.I * (φ' x : ℂ))) (h m.succ k) k) ∧
         (∀ m : Fin 2, h m.castSucc a = 0 ∧ h m.castSucc b = 0) ∧
         (∀ k ∈ Set.Icc a b, ‖h (Fin.last 2) k‖ ≤ B2) ∧
         (∫ k in a..b, ‖h (Fin.last 2) k‖) ≤ (b - a) * B2 ∧
         (∀ t : ℝ, t ≠ 0 →
           ‖∫ k in a..b, h0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
             ((b - a) * B2) / |t| ^ 2)) ∧
    -- Clause 2: Relativistic mass-shell phase `φ(p₁) = √(m² + p₁² + p₂²) - v₁ p₁ - v₂ p₂`
    (∀ (m p2 v1 v2 : ℝ), 0 < m →
       let ω : ℝ → ℝ := fun p1 => Real.sqrt (m ^ 2 + p1 ^ 2 + p2 ^ 2)
       let φ : ℝ → ℝ := fun p1 => ω p1 - v1 * p1 - v2 * p2
       let φ' : ℝ → ℝ := fun p1 => p1 / ω p1 - v1
       let φ'' : ℝ → ℝ := fun p1 => (m ^ 2 + p2 ^ 2) / (ω p1) ^ 3
       let φ''' : ℝ → ℝ := fun p1 => -(3 * p1 * (m ^ 2 + p2 ^ 2)) / (ω p1) ^ 5
       (∀ p1 : ℝ, HasDerivAt φ (φ' p1) p1) ∧
       (∀ p1 : ℝ, HasDerivAt φ' (φ'' p1) p1) ∧
       (∀ p1 : ℝ, HasDerivAt φ'' (φ''' p1) p1) ∧
       (∀ p1 : ℝ, 0 < φ'' p1 ∧ |φ'' p1| ≤ 1 / m) ∧
       (∀ p1 : ℝ, |φ''' p1| ≤ 3 / m ^ 2) ∧
       ∀ (a b δ : ℝ), a ≤ b → 0 < δ → (∀ p1 ∈ Set.Icc a b, δ ≤ |p1 / ω p1 - v1|) →
         ∀ (h0 h0' h0'' : ℝ → ℂ) (A0 A1 A2 : ℝ),
         0 ≤ A0 → 0 ≤ A1 → 0 ≤ A2 →
         (∀ k ∈ Set.Icc a b, HasDerivAt h0 (h0' k) k) →
         (∀ k ∈ Set.Icc a b, HasDerivAt h0' (h0'' k) k) →
         ContinuousOn h0 (Set.Icc a b) → ContinuousOn h0' (Set.Icc a b) →
         ContinuousOn h0'' (Set.Icc a b) →
         (h0 a = 0 ∧ h0 b = 0) → (h0' a = 0 ∧ h0' b = 0) →
         (∀ k ∈ Set.Icc a b, ‖h0 k‖ ≤ A0) →
         (∀ k ∈ Set.Icc a b, ‖h0' k‖ ≤ A1) →
         (∀ k ∈ Set.Icc a b, ‖h0'' k‖ ≤ A2) →
         let B_rel : ℝ := A2 / δ ^ 2 + 3 * A1 * (1 / m) / δ ^ 3 +
           A0 * ((3 / m ^ 2) / δ ^ 3 + 3 * (1 / m) ^ 2 / δ ^ 4)
         ∀ t : ℝ, t ≠ 0 →
           ‖∫ p1 in a..b, h0 p1 * Complex.exp (Complex.I * (t : ℂ) * (φ p1 : ℂ))‖ ≤
             ((b - a) * B_rel) / |t| ^ 2) ∧
    -- Clause 3: Finite-sum `C²` non-stationary oscillatory domination -> `C / (1 + t²)` bound
    (∀ {PhysSpace : Type} [NormedAddCommGroup PhysSpace]
       (v : ℝ → PhysSpace) (M0 : ℝ), 0 ≤ M0 →
       (∀ t : ℝ, |t| ≤ 1 → ‖v t‖ ≤ M0) →
       ∀ (K : ℕ) (a b : Fin K → ℝ), (∀ j : Fin K, a j ≤ b j) →
       ∀ (φ φ' φ'' φ''' : Fin K → ℝ → ℝ) (c_φ M2 M3 : Fin K → ℝ),
       (∀ j : Fin K, 0 < c_φ j ∧ 0 ≤ M2 j ∧ 0 ≤ M3 j) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ j) (φ' j k) k) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ' j) (φ'' j k) k) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ'' j) (φ''' j k) k) →
       (∀ j : Fin K, ContinuousOn (φ j) (Set.Icc (a j) (b j)) ∧
         ContinuousOn (φ' j) (Set.Icc (a j) (b j)) ∧
         ContinuousOn (φ'' j) (Set.Icc (a j) (b j)) ∧
         ContinuousOn (φ''' j) (Set.Icc (a j) (b j))) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j),
         c_φ j ≤ |φ' j k| ∧ |φ'' j k| ≤ M2 j ∧ |φ''' j k| ≤ M3 j) →
       ∀ (h0 h0' h0'' : Fin K → ℝ → ℂ) (A0 A1 A2 : Fin K → ℝ),
       (∀ j : Fin K, 0 ≤ A0 j ∧ 0 ≤ A1 j ∧ 0 ≤ A2 j) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (h0 j) (h0' j k) k) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (h0' j) (h0'' j k) k) →
       (∀ j : Fin K, ContinuousOn (h0 j) (Set.Icc (a j) (b j)) ∧
         ContinuousOn (h0' j) (Set.Icc (a j) (b j)) ∧
         ContinuousOn (h0'' j) (Set.Icc (a j) (b j))) →
       (∀ j : Fin K, h0 j (a j) = 0 ∧ h0 j (b j) = 0 ∧ h0' j (a j) = 0 ∧ h0' j (b j) = 0) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j),
         ‖h0 j k‖ ≤ A0 j ∧ ‖h0' j k‖ ≤ A1 j ∧ ‖h0'' j k‖ ≤ A2 j) →
       (∀ t : ℝ, 1 ≤ |t| →
         ‖v t‖ ≤ ∑ j : Fin K,
           ‖∫ k in a j..b j, h0 j k * Complex.exp (Complex.I * (t : ℂ) * (φ j k : ℂ))‖) →
       let M2_sum : ℝ := ∑ j : Fin K, (b j - a j) *
         (A2 j / c_φ j ^ 2 + 3 * A1 j * M2 j / c_φ j ^ 3 +
           A0 j * (M3 j / c_φ j ^ 3 + 3 * M2 j ^ 2 / c_φ j ^ 4))
       0 ≤ 2 * max M0 M2_sum ∧ ∀ t : ℝ, ‖v t‖ ≤ (2 * max M0 M2_sum) / (1 + t ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Clause 1
    intro a b hab φ φ' φ'' φ''' c_φ M2 M3 hc_φ hM2 hM3
      hφ1 hφ2 hφ3 hφc hφ'c hφ''c hφ'''c hlb hub2 hub3
      h0 h0' h0'' A0 A1 A2 hA0 hA1 hA2 hh1 hh2 hh0c hh0'c hh0''c hh0b hh0'b hu0 hu1 hu2
    exact c2_ibp_chain_construction a b hab φ φ' φ'' φ''' c_φ M2 M3 hc_φ hM2 hM3
      hφ1 hφ2 hφ3 hφc hφ'c hφ''c hφ'''c hlb hub2 hub3
      h0 h0' h0'' A0 A1 A2 hA0 hA1 hA2 hh1 hh2 hh0c hh0'c hh0''c hh0b hh0'b hu0 hu1 hu2
  · -- Clause 2
    intro m p2 v1 v2 hm
    have hr := relativistic_phase_deriv_bounds m p2 v1 v2 hm
    refine ⟨hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2, ?_⟩
    intro a b δ hab hδ hlb h0 h0' h0'' A0 A1 A2 hA0 hA1 hA2
      hh1 hh2 hh0c hh0'c hh0''c hh0b hh0'b hu0 hu1 hu2
    dsimp only
    intro t ht
    have hch := c2_ibp_chain_construction a b hab _ _ _ _ δ (1 / m) (3 / m ^ 2)
      hδ (by positivity) (by positivity)
      (fun k _ => hr.2.1 k) (fun k _ => hr.2.2.1 k) (fun k _ => hr.2.2.2.1 k)
      hr.2.2.2.2.1.continuousOn hr.2.2.2.2.2.1.continuousOn
      hr.2.2.2.2.2.2.1.continuousOn hr.2.2.2.2.2.2.2.1.continuousOn
      hlb (fun k _ => (hr.2.2.2.2.2.2.2.2.1 k).2) (fun k _ => hr.2.2.2.2.2.2.2.2.2 k)
      h0 h0' h0'' A0 A1 A2 hA0 hA1 hA2 hh1 hh2 hh0c hh0'c hh0''c hh0b hh0'b hu0 hu1 hu2
    obtain ⟨_, _, _, _, _, _, _, _, hdec⟩ := hch
    exact hdec t ht
  · -- Clause 3
    intro PhysSpace _ v M0 hM0 hv_comp K a b hab φ φ' φ'' φ''' c_φ M2 M3 hcM
      hφ1 hφ2 hφ3 hφc hφb h0 h0' h0'' A0 A1 A2 hA hh1 hh2 hhc hhb hhu hv_tail
    have hch_all : ∀ j : Fin K,
        ∃ h : Fin 3 → ℝ → ℂ,
          h 0 = h0 j ∧
          (∀ k ∈ Set.Icc (a j) (b j), φ' j k ≠ 0) ∧
          (∀ m : Fin 3, ContinuousOn (h m) (Set.Icc (a j) (b j))) ∧
          (∀ m : Fin 2, ∀ k ∈ Set.Icc (a j) (b j),
            HasDerivAt (fun x => h m.castSucc x / (Complex.I * (φ' j x : ℂ))) (h m.succ k) k) ∧
          (∀ m : Fin 2, h m.castSucc (a j) = 0 ∧ h m.castSucc (b j) = 0) ∧
          (∫ k in a j..b j, ‖h (Fin.last 2) k‖) ≤ (b j - a j) *
            (A2 j / c_φ j ^ 2 + 3 * A1 j * M2 j / c_φ j ^ 3 +
              A0 j * (M3 j / c_φ j ^ 3 + 3 * M2 j ^ 2 / c_φ j ^ 4)) := by
      intro j
      obtain ⟨h, hh0, hne, hcm, hdm, hbdm, _, hint, _⟩ :=
        c2_ibp_chain_construction (a j) (b j) (hab j)
          (φ j) (φ' j) (φ'' j) (φ''' j) (c_φ j) (M2 j) (M3 j)
          (hcM j).1 (hcM j).2.1 (hcM j).2.2
          (hφ1 j) (hφ2 j) (hφ3 j) (hφc j).1 (hφc j).2.1 (hφc j).2.2.1 (hφc j).2.2.2
          (fun k hk => (hφb j k hk).1) (fun k hk => (hφb j k hk).2.1) (fun k hk => (hφb j k hk).2.2)
          (h0 j) (h0' j) (h0'' j) (A0 j) (A1 j) (A2 j) (hA j).1 (hA j).2.1 (hA j).2.2
          (hh1 j) (hh2 j) (hhc j).1 (hhc j).2.1 (hhc j).2.2
          ⟨(hhb j).1, (hhb j).2.1⟩ ⟨(hhb j).2.2.1, (hhb j).2.2.2⟩
          (fun k hk => (hhu j k hk).1) (fun k hk => (hhu j k hk).2.1) (fun k hk => (hhu j k hk).2.2)
      exact ⟨h, hh0, hne, hcm, hdm, hbdm, hint⟩
    choose h hh0 hne hcm hdm hbdm hint using hch_all
    have h108 := sec5_ibp_and_swap_wick_to_haag_ruelle_scattering_proof.1
      v M0 hM0 hv_comp K a b hab φ φ' h hφ1 hne (fun j => (hφc j).1) hcm hdm hbdm
      (fun t ht => by
        refine le_trans (hv_tail t ht) (le_of_eq ?_)
        refine Finset.sum_congr rfl fun j _ => by rw [hh0 j])
    have hsum_le : (∑ j : Fin K, ∫ k in a j..b j, ‖h j (Fin.last 2) k‖) ≤
        ∑ j : Fin K, (b j - a j) *
          (A2 j / c_φ j ^ 2 + 3 * A1 j * M2 j / c_φ j ^ 3 +
            A0 j * (M3 j / c_φ j ^ 3 + 3 * M2 j ^ 2 / c_φ j ^ 4)) :=
      Finset.sum_le_sum fun j _ => hint j
    have hmax_le : max M0 (∑ j : Fin K, ∫ k in a j..b j, ‖h j (Fin.last 2) k‖) ≤
        max M0 (∑ j : Fin K, (b j - a j) *
          (A2 j / c_φ j ^ 2 + 3 * A1 j * M2 j / c_φ j ^ 3 +
            A0 j * (M3 j / c_φ j ^ 3 + 3 * M2 j ^ 2 / c_φ j ^ 4))) :=
      max_le_max_left M0 hsum_le
    refine ⟨by positivity, fun t => ?_⟩
    exact le_trans (h108.2 t) (div_le_div_of_nonneg_right (by linarith) (by positivity))

end IsingStableParticles.Proofs
