-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Section 5.1 core deduction -/

/-- Section 5.1 (linear-growth factorial bound): for every `C > 0` there exists `C₁ > 0` such that
`(C √(j + 1))^j ≤ C₁^j (j!)^{1/2}` for all `j : ℕ`. -/
theorem linear_growth_factorial_bound (C : ℝ) (hC : 0 < C) :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ j : ℕ, (C * Real.sqrt ((j : ℝ) + 1)) ^ j ≤ C1 ^ j * Real.sqrt (Nat.factorial j : ℝ) := by
  refine ⟨C * Real.exp 1, by positivity, ?_⟩
  intro j
  cases j with
  | zero =>
    simp
  | succ k =>
    set n : ℕ := k + 1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have htaylor : ((n : ℝ) + 1) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤
        Real.exp ((n : ℝ) + 1) :=
      Real.pow_div_factorial_le_exp ((n : ℝ) + 1) (le_of_lt hn_pos) (n + 1)
    have hfac_succ : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hpow_le : ((n : ℝ) + 1) ^ n ≤ Real.exp ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
      have hpow_succ : ((n : ℝ) + 1) ^ (n + 1) = ((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) :=
        pow_succ ((n : ℝ) + 1) n
      have hdiv : ((n : ℝ) + 1) ^ n / (Nat.factorial n : ℝ) =
          ((n : ℝ) + 1) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
        rw [hpow_succ, hfac_succ]
        field_simp [ne_of_gt hn_pos, ne_of_gt hfac_pos]
      rw [← hdiv] at htaylor
      exact (div_le_iff₀ hfac_pos).mp htaylor
    have hexp_le : Real.exp ((n : ℝ) + 1) ≤ (Real.exp 1) ^ (2 * n) := by
      have h1 : Real.exp ((n : ℝ) + 1) ≤ Real.exp (((2 * n : ℕ) : ℝ)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
      have h2 : Real.exp (((2 * n : ℕ) : ℝ)) = (Real.exp 1) ^ (2 * n) := by
        rw [← Real.exp_nat_mul]
        simp
      linarith
    have hpow_le2 : ((n : ℝ) + 1) ^ n ≤ (Real.exp 1) ^ (2 * n) * (Nat.factorial n : ℝ) := by
      calc
        ((n : ℝ) + 1) ^ n ≤ Real.exp ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := hpow_le
        _ ≤ (Real.exp 1) ^ (2 * n) * (Nat.factorial n : ℝ) :=
            mul_le_mul_of_nonneg_right hexp_le (le_of_lt hfac_pos)
    have hsqrt_le : Real.sqrt (((n : ℝ) + 1) ^ n) ≤
        (Real.exp 1) ^ n * Real.sqrt (Nat.factorial n : ℝ) := by
      calc
        Real.sqrt (((n : ℝ) + 1) ^ n)
            ≤ Real.sqrt ((Real.exp 1) ^ (2 * n) * (Nat.factorial n : ℝ)) :=
              Real.sqrt_le_sqrt hpow_le2
        _ = Real.sqrt (((Real.exp 1) ^ n) ^ 2 * (Nat.factorial n : ℝ)) := by
              congr 1; ring
        _ = Real.sqrt (((Real.exp 1) ^ n) ^ 2) * Real.sqrt (Nat.factorial n : ℝ) :=
              Real.sqrt_mul (by positivity) _
        _ = (Real.exp 1) ^ n * Real.sqrt (Nat.factorial n : ℝ) := by
              rw [Real.sqrt_sq (by positivity)]
    have hsqrt_pow : (Real.sqrt ((n : ℝ) + 1)) ^ n = Real.sqrt (((n : ℝ) + 1) ^ n) := by
      have haux : ∀ m : ℕ, (Real.sqrt ((n : ℝ) + 1)) ^ m = Real.sqrt (((n : ℝ) + 1) ^ m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, pow_succ, ihm, Real.sqrt_mul (pow_nonneg (le_of_lt hn_pos) m)]
      exact haux n
    calc
      (C * Real.sqrt ((n : ℝ) + 1)) ^ n
          = C ^ n * (Real.sqrt ((n : ℝ) + 1)) ^ n := mul_pow _ _ _
      _ = C ^ n * Real.sqrt (((n : ℝ) + 1) ^ n) := by rw [hsqrt_pow]
      _ ≤ C ^ n * ((Real.exp 1) ^ n * Real.sqrt (Nat.factorial n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (C * Real.exp 1) ^ n * Real.sqrt (Nat.factorial n : ℝ) := by
            rw [mul_pow]; ring

/-! ### Section 5.2 core deductions -/

private lemma fourier_1d_orth (a : ℝ) (ha : 0 < a) (k l : ℤ) :
    (∫ p in (-a)..a,
      Complex.exp (Complex.I * ((((k - l : ℤ) : ℝ) * Real.pi / a : ℝ) : ℂ) * (p : ℂ))) =
    if k = l then ((2 * a : ℝ) : ℂ) else 0 := by
  by_cases hkl : k = l
  · subst hkl
    simp only [sub_self, Int.cast_zero, zero_mul, zero_div, Complex.ofReal_zero, mul_zero,
      zero_mul, Complex.exp_zero, ↓reduceIte]
    rw [intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast
    ring
  · simp only [hkl, ↓reduceIte]
    set n : ℤ := k - l with hn_def
    have hn_ne : n ≠ 0 := sub_ne_zero.mpr hkl
    set ω : ℝ := (n : ℝ) * Real.pi / a with hω_def
    have hω_ne : ω ≠ 0 := by
      have hn_r : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn_ne
      exact div_ne_zero (mul_ne_zero hn_r Real.pi_ne_zero) (ne_of_gt ha)
    set c : ℂ := Complex.I * (ω : ℂ) with hc_def
    have hc_ne : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω_ne)
    have hderiv : ∀ x ∈ Set.uIcc (-a) a,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x :=
        Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) (c * 1) x := h1.const_mul c
      rw [mul_one] at h2
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (x : ℂ)) * c) x := h2.cexp
      have h4 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (x : ℂ)) * c / c) x := h3.div_const c
      rwa [mul_div_cancel_right₀ _ hc_ne] at h4
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        MeasureTheory.volume (-a) a := by
      have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      exact hcont.intervalIntegrable (-a) a
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hftc]
    have hca : c * (a : ℂ) = (((n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      rw [hc_def, hω_def]
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
      push_cast
      field_simp [ha_ne]
    have hcna : c * ((-a : ℝ) : ℂ) = (-((n : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      rw [hc_def, hω_def]
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
      push_cast
      field_simp [ha_ne]
    have hexp_eq : Complex.exp (c * (a : ℂ)) = Complex.exp (c * ((-a : ℝ) : ℂ)) := by
      rw [hca, hcna, Complex.exp_mul_I, Complex.exp_mul_I]
      have hsin : Complex.sin (((n : ℝ) * Real.pi : ℝ) : ℂ) = 0 := by
        rw [← Complex.ofReal_sin]
        have : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi n
        simp [this]
      rw [Complex.cos_neg, Complex.sin_neg, hsin]
      ring
    rw [hexp_eq, sub_self]

/-- Section 5.2 (2D Fourier plane-wave orthogonality on `[-a, a]²`): for `a > 0` and integer
lattice indices `k₁, k₂, l₁, l₂ ∈ ℤ`,
`(1 / (4 a²)) ∫_{-a}^a ∫_{-a}^a conj(e^{-i (π/a) k · p}) e^{-i (π/a) l · p} dp₂ dp₁ = δ_{k, l}`. -/
theorem spatial_fourier_orthonormal_square (a : ℝ) (ha : 0 < a) (k1 k2 l1 l2 : ℤ) :
    ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
      (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
        star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
          spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) =
    if (k1 = l1 ∧ k2 = l2) then 1 else 0 := by
  have hprod : ∀ p1 p2 : ℝ,
      star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
        spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2 =
      Complex.exp (Complex.I * ((((k1 - l1 : ℤ) : ℝ) * Real.pi / a : ℝ) : ℂ) * (p1 : ℂ)) *
        Complex.exp (Complex.I * ((((k2 - l2 : ℤ) : ℝ) * Real.pi / a : ℝ) : ℂ) * (p2 : ℂ)) := by
    intro p1 p2
    unfold spatialPhase
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hprod]
  have hinner : ∀ p1 : ℝ,
      (∫ p2 in (-a)..a,
        Complex.exp (Complex.I * ((((k1 - l1 : ℤ) : ℝ) * Real.pi / a : ℝ) : ℂ) * (p1 : ℂ)) *
          Complex.exp (Complex.I * ((((k2 - l2 : ℤ) : ℝ) * Real.pi / a : ℝ) : ℂ) * (p2 : ℂ))) =
      Complex.exp (Complex.I * ((((k1 - l1 : ℤ) : ℝ) * Real.pi / a : ℝ) : ℂ) * (p1 : ℂ)) *
        (∫ p2 in (-a)..a,
          Complex.exp (Complex.I * ((((k2 - l2 : ℤ) : ℝ) * Real.pi / a : ℝ) : ℂ) * (p2 : ℂ))) := by
    intro p1
    exact intervalIntegral.integral_const_mul _ _
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const]
  rw [fourier_1d_orth a ha k1 l1, fourier_1d_orth a ha k2 l2]
  by_cases h1 : k1 = l1 <;> by_cases h2 : k2 = l2
  · simp only [h1, h2, and_self, ↓reduceIte]
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
    push_cast
    field_simp [ha_ne]
    ring
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Section 5.2 (trace-norm sampling contradiction): if `C_y w² ≥ n * ⌊a w / (4π)⌋² * δ` holds
for arbitrarily large dyadic `w = 2^j` with `a > 0`, `δ > 0`, `C_y > 0`, then no such family can
hold for all `n ≥ 1`. -/
theorem sampling_rank_contradiction (C_y a δ : ℝ) (hCy : 0 < C_y) (ha : 0 < a) (hδ : 0 < δ)
    (h : ∀ n : ℕ, 1 ≤ n → ∃ w_s : ℕ, ∀ j : ℕ, w_s ≤ 2 ^ j →
      (n : ℝ) * ((Nat.floor (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi)) : ℕ) : ℝ) ^ 2 * δ ≤
        C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) :
    False := by
  have _ := hCy
  set c : ℝ := a / (8 * Real.pi) with hc_def
  have hc_pos : 0 < c := by positivity
  have hden_pos : 0 < c ^ 2 * δ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C_y / (c ^ 2 * δ))
  set n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hn_gt : C_y / (c ^ 2 * δ) < (n : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
  have hCy_lt : C_y < (n : ℝ) * c ^ 2 * δ := by
    have h1 := (div_lt_iff₀ hden_pos).mp hn_gt
    linarith
  obtain ⟨w_s, hw_s⟩ := h n hn1
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * Real.pi / a)
  set j : ℕ := max w_s M
  have h2j_ge_ws : w_s ≤ 2 ^ j :=
    le_trans (le_max_left w_s M) (le_of_lt (Nat.lt_two_pow_self (n := j)))
  have h2j_ge_M : M ≤ 2 ^ j :=
    le_trans (le_max_right w_s M) (le_of_lt (Nat.lt_two_pow_self (n := j)))
  have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  have h2j_gt : 8 * Real.pi / a < ((2 ^ j : ℕ) : ℝ) :=
    lt_of_lt_of_le hM (by exact_mod_cast h2j_ge_M)
  have harg_ge_two : 2 ≤ a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi) := by
    have h1 : 8 * Real.pi < ((2 ^ j : ℕ) : ℝ) * a := (div_lt_iff₀ ha).mp h2j_gt
    have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
    rw [le_div_iff₀ h4pi]
    linarith
  have hfloor_ge : c * ((2 ^ j : ℕ) : ℝ) ≤
      ((Nat.floor (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi)) : ℕ) : ℝ) := by
    have h1 := Nat.sub_one_lt_floor (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi))
    have hhalf : c * ((2 ^ j : ℕ) : ℝ) = (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi)) / 2 := by
      rw [hc_def]; ring
    linarith
  have hsq_ge : (c * ((2 ^ j : ℕ) : ℝ)) ^ 2 ≤
      ((Nat.floor (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi)) : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hfloor_ge 2
  have hbound := hw_s j h2j_ge_ws
  have hmul_le : (n : ℝ) * (c * ((2 ^ j : ℕ) : ℝ)) ^ 2 * δ ≤ C_y * ((2 ^ j : ℕ) : ℝ) ^ 2 := by
    have h1 : (n : ℝ) * (c * ((2 ^ j : ℕ) : ℝ)) ^ 2 ≤
        (n : ℝ) * ((Nat.floor (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi)) : ℕ) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_ge (by positivity)
    have h2 : (n : ℝ) * (c * ((2 ^ j : ℕ) : ℝ)) ^ 2 * δ ≤
        (n : ℝ) * ((Nat.floor (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi)) : ℕ) : ℝ) ^ 2 * δ :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hδ)
    linarith
  have hrewrite : (n : ℝ) * (c * ((2 ^ j : ℕ) : ℝ)) ^ 2 * δ =
      ((n : ℝ) * c ^ 2 * δ) * ((2 ^ j : ℕ) : ℝ) ^ 2 := by ring
  rw [hrewrite] at hmul_le
  have hcancel : (n : ℝ) * c ^ 2 * δ ≤ C_y :=
    le_of_mul_le_mul_right hmul_le (by positivity)
  linarith

/-! ### Section 5.3 core deduction -/

/-- Section 5.3 (Yukawa polar Laplace integral): for `r > 0` and `λ > 0`, the radial integral
`∫_{0}^{∞} ρ exp(-r √(λ² + ρ²)) / (4π √(λ² + ρ²)) dρ = exp(-r λ) / (4π r)`. -/
theorem yukawa_radial_laplace_integral (r lam : ℝ) (hr : 0 < r) (hlam : 0 < lam) :
    (∫ ρ in Set.Ioi (0 : ℝ),
      ρ * Real.exp (-r * Real.sqrt (lam ^ 2 + ρ ^ 2)) /
        (4 * Real.pi * Real.sqrt (lam ^ 2 + ρ ^ 2))) =
    yukawaKernel r lam := by
  let F : ℝ → ℝ := fun ρ => -Real.exp (-r * Real.sqrt (lam ^ 2 + ρ ^ 2)) / (4 * Real.pi * r)
  let f : ℝ → ℝ := fun ρ =>
    ρ * Real.exp (-r * Real.sqrt (lam ^ 2 + ρ ^ 2)) / (4 * Real.pi * Real.sqrt (lam ^ 2 + ρ ^ 2))
  have hF_deriv : ∀ ρ ∈ Set.Ioi (0 : ℝ), HasDerivAt F (f ρ) ρ := by
    intro ρ _
    have hrad_pos : 0 < lam ^ 2 + ρ ^ 2 := by positivity
    have hsqrt_pos : 0 < Real.sqrt (lam ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr hrad_pos
    have h1 : HasDerivAt (fun x : ℝ => lam ^ 2 + x ^ 2) (2 * ρ) ρ := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ ^ (2 - 1)) ρ := hasDerivAt_pow 2 ρ
      simpa using hsq.const_add (lam ^ 2)
    have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (lam ^ 2 + x ^ 2))
        (1 / (2 * Real.sqrt (lam ^ 2 + ρ ^ 2)) * (2 * ρ)) ρ :=
      (Real.hasDerivAt_sqrt (ne_of_gt hrad_pos)).comp ρ h1
    have h3 : HasDerivAt (fun x : ℝ => -r * Real.sqrt (lam ^ 2 + x ^ 2))
        (-r * (1 / (2 * Real.sqrt (lam ^ 2 + ρ ^ 2)) * (2 * ρ))) ρ :=
      h2.const_mul (-r)
    have h4 : HasDerivAt (fun x : ℝ => Real.exp (-r * Real.sqrt (lam ^ 2 + x ^ 2)))
        (Real.exp (-r * Real.sqrt (lam ^ 2 + ρ ^ 2)) *
          (-r * (1 / (2 * Real.sqrt (lam ^ 2 + ρ ^ 2)) * (2 * ρ)))) ρ :=
      h3.exp
    have h5 : HasDerivAt F
        (-(Real.exp (-r * Real.sqrt (lam ^ 2 + ρ ^ 2)) *
          (-r * (1 / (2 * Real.sqrt (lam ^ 2 + ρ ^ 2)) * (2 * ρ)))) / (4 * Real.pi * r)) ρ :=
      h4.neg.div_const (4 * Real.pi * r)
    convert h5 using 1
    simp only [f]
    have h4pi_ne : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hsq_ne : Real.sqrt (lam ^ 2 + ρ ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
    field_simp [h4pi_ne, hr_ne, hsq_ne]
  have hf_nonneg : ∀ ρ ∈ Set.Ioi (0 : ℝ), 0 ≤ f ρ := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hρ
    have hsq_pos : 0 < Real.sqrt (lam ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    simp only [f]
    positivity
  have hF_cont : ContinuousAt F 0 := by
    have hcont : Continuous F := by
      unfold F
      fun_prop
    exact hcont.continuousAt
  have hF_tendsto_zero : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun ρ : ℝ => -Real.exp (-r * ρ) / (4 * Real.pi * r))
        Filter.atTop (nhds 0) := by
      have hexp : Filter.Tendsto (fun ρ : ℝ => Real.exp (-r * ρ)) Filter.atTop (nhds 0) := by
        have hlin : Filter.Tendsto (fun ρ : ℝ => -r * ρ) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
        exact Real.tendsto_exp_atBot.comp hlin
      simpa using (hexp.neg.div_const (4 * Real.pi * r))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with ρ hρ
      have hsq_ge : ρ ≤ Real.sqrt (lam ^ 2 + ρ ^ 2) := by
        calc
          ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ).symm
          _ ≤ Real.sqrt (lam ^ 2 + ρ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      have hexp_le : Real.exp (-r * Real.sqrt (lam ^ 2 + ρ ^ 2)) ≤ Real.exp (-r * ρ) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hden : 0 < 4 * Real.pi * r := by positivity
      exact div_le_div_of_nonneg_right (neg_le_neg hexp_le) (le_of_lt hden)
    · filter_upwards with ρ
      have hden : 0 < 4 * Real.pi * r := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt (Real.exp_pos _)))
        (le_of_lt hden)
  have hint_eq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    hF_cont.continuousWithinAt hF_deriv hf_nonneg hF_tendsto_zero
  rw [hint_eq]
  simp only [F, zero_sub, neg_div, neg_neg, pow_two, mul_zero, add_zero]
  rw [← pow_two, Real.sqrt_sq (le_of_lt hlam)]
  unfold yukawaKernel
  congr 1
  congr 1
  ring

/-! ### Section 5.4 core deductions -/

/-- Section 5.4 (Wightman null-space left ideal): for any positive functional `W` on a `*-ring`
satisfying Cauchy–Schwarz, `W(a* a) = 0` implies `W((c a)* (c a)) = 0`. -/
theorem wightman_null_left_ideal {A : Type*} [Ring A] [StarRing A]
    (F : PositiveStarFunctional A) (a c : A) (ha : F.W (star a * a) = 0) :
    F.W (star (c * a) * (c * a)) = 0 := by
  have heq : star (c * a) * (c * a) = star a * (star c * c * a) := by
    rw [star_mul]
    simp only [mul_assoc]
  rw [heq]
  have hcs := F.cauchy_schwarz a (star c * c * a)
  rw [ha, zero_mul] at hcs
  nlinarith

private lemma minkowski_dot_ge_sqrt (k l : MinkowskiVec)
    (hk : k.IsFutureTimelike) (hl : l.IsFutureTimelike) :
    Real.sqrt (k.normSq * l.normSq) ≤ k.dot l := by
  rcases hk with ⟨hke, hkn⟩
  rcases hl with ⟨hle, hln⟩
  set pk : ℝ := Real.sqrt k.spatialNormSq with hpk_def
  set pl : ℝ := Real.sqrt l.spatialNormSq with hpl_def
  have hksp_nonneg : 0 ≤ k.spatialNormSq := by
    unfold MinkowskiVec.spatialNormSq; positivity
  have hlsp_nonneg : 0 ≤ l.spatialNormSq := by
    unfold MinkowskiVec.spatialNormSq; positivity
  have hpk_nonneg : 0 ≤ pk := Real.sqrt_nonneg _
  have hpl_nonneg : 0 ≤ pl := Real.sqrt_nonneg _
  have hpk_sq : pk ^ 2 = k.p1 ^ 2 + k.p2 ^ 2 := by
    rw [hpk_def, Real.sq_sqrt hksp_nonneg]; rfl
  have hpl_sq : pl ^ 2 = l.p1 ^ 2 + l.p2 ^ 2 := by
    rw [hpl_def, Real.sq_sqrt hlsp_nonneg]; rfl
  have hkn_eq : k.normSq = k.e ^ 2 - pk ^ 2 := by
    unfold MinkowskiVec.normSq MinkowskiVec.dot
    linarith [hpk_sq]
  have hln_eq : l.normSq = l.e ^ 2 - pl ^ 2 := by
    unfold MinkowskiVec.normSq MinkowskiVec.dot
    linarith [hpl_sq]
  have hpk_lt : pk < k.e := by nlinarith
  have hpl_lt : pl < l.e := by nlinarith
  have hspatial_cs : k.p1 * l.p1 + k.p2 * l.p2 ≤ pk * pl := by
    have hsq : (k.p1 * l.p1 + k.p2 * l.p2) ^ 2 ≤ (pk * pl) ^ 2 := by
      have hlag : (k.p1 * l.p1 + k.p2 * l.p2) ^ 2 + (k.p1 * l.p2 - k.p2 * l.p1) ^ 2 =
          (k.p1 ^ 2 + k.p2 ^ 2) * (l.p1 ^ 2 + l.p2 ^ 2) := by ring
      have hnonneg : 0 ≤ (k.p1 * l.p2 - k.p2 * l.p1) ^ 2 := sq_nonneg _
      have hprod_sq : (pk * pl) ^ 2 = (k.p1 ^ 2 + k.p2 ^ 2) * (l.p1 ^ 2 + l.p2 ^ 2) := by
        rw [mul_pow, hpk_sq, hpl_sq]
      linarith
    nlinarith [mul_nonneg hpk_nonneg hpl_nonneg]
  have hdot_ge : k.e * l.e - pk * pl ≤ k.dot l := by
    unfold MinkowskiVec.dot
    linarith
  have hdiff_pos : 0 < k.e * l.e - pk * pl := by nlinarith
  have hsq_ge : k.normSq * l.normSq ≤ (k.e * l.e - pk * pl) ^ 2 := by
    rw [hkn_eq, hln_eq]
    have hid : (k.e * l.e - pk * pl) ^ 2 - (k.e ^ 2 - pk ^ 2) * (l.e ^ 2 - pl ^ 2) =
        (k.e * pl - l.e * pk) ^ 2 := by ring
    nlinarith [sq_nonneg (k.e * pl - l.e * pk)]
  have hsq_dot : k.normSq * l.normSq ≤ (k.dot l) ^ 2 := by
    calc
      k.normSq * l.normSq ≤ (k.e * l.e - pk * pl) ^ 2 := hsq_ge
      _ ≤ (k.dot l) ^ 2 := pow_le_pow_left₀ (le_of_lt hdiff_pos) hdot_ge 2
  have hdot_nonneg : 0 ≤ k.dot l := by linarith
  calc
    Real.sqrt (k.normSq * l.normSq) ≤ Real.sqrt ((k.dot l) ^ 2) := Real.sqrt_le_sqrt hsq_dot
    _ = k.dot l := Real.sqrt_sq hdot_nonneg

/-- Section 5.4 (Minkowski reverse Cauchy–Schwarz): for future timelike vectors `k, l ∈ ℝ^{1, 2}`,
`(k - l)² ≤ (√(k²) - √(l²))²`. -/
theorem minkowski_reverse_cauchy_schwarz (k l : MinkowskiVec)
    (hk : k.IsFutureTimelike) (hl : l.IsFutureTimelike) :
    (k.sub l).normSq ≤ (Real.sqrt k.normSq - Real.sqrt l.normSq) ^ 2 := by
  have hdot := minkowski_dot_ge_sqrt k l hk hl
  have hkn : 0 ≤ k.normSq := le_of_lt hk.2
  have hln : 0 ≤ l.normSq := le_of_lt hl.2
  have hsub_expand : (k.sub l).normSq = k.normSq + l.normSq - 2 * k.dot l := by
    unfold MinkowskiVec.sub MinkowskiVec.normSq MinkowskiVec.dot
    ring
  have hrhs_expand : (Real.sqrt k.normSq - Real.sqrt l.normSq) ^ 2 =
      k.normSq + l.normSq - 2 * Real.sqrt (k.normSq * l.normSq) := by
    rw [sub_sq, Real.sq_sqrt hkn, Real.sq_sqrt hln, Real.sqrt_mul hkn]
    ring
  rw [hsub_expand, hrhs_expand]
  linarith

private lemma spacelike_iff_exp_bounds (u v : MinkowskiVec) (d a b : ℝ)
    (hu : u.IsUnitFuture) (hv : v.IsUnitFuture) (hd : 0 < d) (hdot : u.dot v = Real.cosh d)
    (hb : 0 < b) :
    ((u.smul a).sub (v.smul b)).IsSpacelike ↔
      Real.exp (-d) * b < a ∧ a < Real.exp d * b := by
  have hnorm : ((u.smul a).sub (v.smul b)).normSq =
      (a - Real.exp d * b) * (a - Real.exp (-d) * b) := by
    have hexp : ((u.smul a).sub (v.smul b)).normSq =
        a ^ 2 * u.normSq + b ^ 2 * v.normSq - 2 * a * b * u.dot v := by
      unfold MinkowskiVec.smul MinkowskiVec.sub MinkowskiVec.normSq MinkowskiVec.dot
      ring
    rw [hexp, hu.2, hv.2, hdot, Real.cosh_eq]
    have hprod : Real.exp d * Real.exp (-d) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      a ^ 2 * 1 + b ^ 2 * 1 - 2 * a * b * ((Real.exp d + Real.exp (-d)) / 2)
          = a ^ 2 - a * b * (Real.exp d + Real.exp (-d)) + (Real.exp d * Real.exp (-d)) * b ^ 2 := by
            rw [hprod]; ring
      _ = (a - Real.exp d * b) * (a - Real.exp (-d) * b) := by ring
  unfold MinkowskiVec.IsSpacelike
  rw [hnorm]
  have hexp_lt : Real.exp (-d) < Real.exp d := Real.exp_lt_exp.mpr (by linarith)
  have hbound_lt : Real.exp (-d) * b < Real.exp d * b :=
    mul_lt_mul_of_pos_right hexp_lt hb
  constructor
  · intro hneg
    constructor
    · by_contra hle
      push Not at hle
      have h1 : a - Real.exp d * b ≤ 0 := by linarith
      have h2 : a - Real.exp (-d) * b ≤ 0 := by linarith
      nlinarith
    · by_contra hle
      push Not at hle
      have h1 : 0 ≤ a - Real.exp d * b := by linarith
      have h2 : 0 ≤ a - Real.exp (-d) * b := by linarith
      nlinarith
  · rintro ⟨hlo, hhi⟩
    have h1 : a - Real.exp d * b < 0 := by linarith
    have h2 : 0 < a - Real.exp (-d) * b := by linarith
    nlinarith

/-- Section 5.4 (Lorentz linear-interpolation spacelike separation): for unit future timelike
vectors `u, v` with `u · v = cosh d` (`d > 0`) and positive scales `a₀, b₀, a₁, b₁ > 0`, if
`a₀ u - b₀ v` and `a₁ u - b₁ v` are spacelike, then every convex combination
`((1 - s) a₀ + s a₁) u - ((1 - s) b₀ + s b₁) v` (`s ∈ [0, 1]`) is spacelike. -/
theorem lorentz_interp_spacelike (u v : MinkowskiVec) (d a0 b0 a1 b1 s : ℝ)
    (hu : u.IsUnitFuture) (hv : v.IsUnitFuture) (hd : 0 < d) (hdot : u.dot v = Real.cosh d)
    (ha0 : 0 < a0) (hb0 : 0 < b0) (ha1 : 0 < a1) (hb1 : 0 < b1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h0 : ((u.smul a0).sub (v.smul b0)).IsSpacelike)
    (h1 : ((u.smul a1).sub (v.smul b1)).IsSpacelike) :
    ((u.smul ((1 - s) * a0 + s * a1)).sub (v.smul ((1 - s) * b0 + s * b1))).IsSpacelike := by
  have _ := ha0
  have _ := ha1
  have hb0_iff := (spacelike_iff_exp_bounds u v d a0 b0 hu hv hd hdot hb0).mp h0
  have hb1_iff := (spacelike_iff_exp_bounds u v d a1 b1 hu hv hd hdot hb1).mp h1
  have hbs_pos : 0 < (1 - s) * b0 + s * b1 := by
    by_cases hs_zero : s = 0
    · subst hs_zero; simpa using hb0
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      nlinarith
  rw [spacelike_iff_exp_bounds u v d ((1 - s) * a0 + s * a1) ((1 - s) * b0 + s * b1)
    hu hv hd hdot hbs_pos]
  constructor
  · have h_lhs : Real.exp (-d) * ((1 - s) * b0 + s * b1) =
        (1 - s) * (Real.exp (-d) * b0) + s * (Real.exp (-d) * b1) := by ring
    rw [h_lhs]
    by_cases hs_zero : s = 0
    · subst hs_zero; simpa using hb0_iff.1
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      nlinarith [hb0_iff.1, hb1_iff.1]
  · have h_rhs : Real.exp d * ((1 - s) * b0 + s * b1) =
        (1 - s) * (Real.exp d * b0) + s * (Real.exp d * b1) := by ring
    rw [h_rhs]
    by_cases hs_zero : s = 0
    · subst hs_zero; simpa using hb0_iff.2
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      nlinarith [hb0_iff.2, hb1_iff.2]

/-- Section 5.4 (two-particle invariant mass threshold `[2m, ∞)`): for `m > 0`, any pair of
on-shell future momenta of mass `m` has sum invariant mass at least `2m`, every `M ≥ 2m` is
attained by a pair of opposite-momentum on-shell particles, and every `M > 2m` is attained by a
distinct-velocity opposite-momentum pair. -/
theorem two_particle_mass_support (m : ℝ) (hm : 0 < m) :
    (∀ k1 k2 : MinkowskiVec,
      k1.OnMassShell m → k2.OnMassShell m →
      2 * m ≤ Real.sqrt (k1.add k2).normSq) ∧
    (∀ M : ℝ, 2 * m ≤ M →
      ∃ p1 p2 : ℝ × ℝ, twoParticleInvMass m (p1, p2) = M ∧ (2 * m < M → p1 ≠ p2)) := by
  constructor
  · intro k1 k2 hk1 hk2
    have hft1 : k1.IsFutureTimelike := ⟨hk1.1, by rw [hk1.2]; positivity⟩
    have hft2 : k2.IsFutureTimelike := ⟨hk2.1, by rw [hk2.2]; positivity⟩
    have hdot := minkowski_dot_ge_sqrt k1 k2 hft1 hft2
    rw [hk1.2, hk2.2] at hdot
    have hsq_m : Real.sqrt (m ^ 2 * m ^ 2) = m ^ 2 := by
      rw [← pow_two, Real.sqrt_sq (by positivity)]
    rw [hsq_m] at hdot
    have hadd_expand : (k1.add k2).normSq = k1.normSq + k2.normSq + 2 * k1.dot k2 := by
      unfold MinkowskiVec.add MinkowskiVec.normSq MinkowskiVec.dot
      ring
    have hge : (2 * m) ^ 2 ≤ (k1.add k2).normSq := by
      rw [hadd_expand, hk1.2, hk2.2]
      linarith
    calc
      2 * m = Real.sqrt ((2 * m) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (k1.add k2).normSq := Real.sqrt_le_sqrt hge
  · intro M hM
    have hrad_nonneg : 0 ≤ (M / 2) ^ 2 - m ^ 2 := by nlinarith
    set r : ℝ := Real.sqrt ((M / 2) ^ 2 - m ^ 2) with hr_def
    refine ⟨(r, 0), (-r, 0), ?_, ?_⟩
    · unfold twoParticleInvMass MinkowskiVec.onShell MinkowskiVec.add MinkowskiVec.normSq
        MinkowskiVec.dot
      have hsq_r : r ^ 2 = (M / 2) ^ 2 - m ^ 2 := Real.sq_sqrt hrad_nonneg
      have hE1 : Real.sqrt (m ^ 2 + r ^ 2 + 0 ^ 2) = M / 2 := by
        have h1 : m ^ 2 + r ^ 2 + 0 ^ 2 = (M / 2) ^ 2 := by linarith
        rw [h1, Real.sqrt_sq (by linarith)]
      have hE2 : Real.sqrt (m ^ 2 + (-r) ^ 2 + 0 ^ 2) = M / 2 := by
        have h1 : m ^ 2 + (-r) ^ 2 + 0 ^ 2 = (M / 2) ^ 2 := by linarith
        rw [h1, Real.sqrt_sq (by linarith)]
      rw [hE1, hE2]
      have hval : (M / 2 + M / 2) * (M / 2 + M / 2) - (r + -r) * (r + -r) - (0 + 0) * (0 + 0) =
          M ^ 2 := by ring
      rw [hval, Real.sqrt_sq (by linarith)]
    · intro hM_gt heq
      have hr_eq : r = -r := congrArg Prod.fst heq
      have hr_zero : r = 0 := by linarith
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
      linarith

end IsingStableParticles.Proofs
