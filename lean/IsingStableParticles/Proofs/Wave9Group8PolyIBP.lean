-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Proofs.Wave3SpectralAndIsing
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.4: arbitrary-order non-stationary-phase integration by parts with
polynomial-in-`t` amplitudes, uniformly in a parameter

Standalone Section 5.4 theorem (P1270–1282 and P1346–1349); no new `Defs`, no interface records.

1. **Clause 1 (order `N` from finite smoothness).** For a `C^{N+1}` phase `φ` with `φ' ≠ 0` on
 `[a, b]` and a `C^N` amplitude `h₀` that vanishes within `δ` of both endpoints, the chain
 `h_{m+1} = (h_m / (i φ'))'` is built, keeps the same `δ`-support, and gives
 `‖∫ h₀ e^{itφ}‖ ≤ (∫ ‖h_N‖) / |t|^N` through the general-`N` clause of
 `sec5_asymptotic_wick_and_nonstationary_ibp_proof`.
2. **Clause 2 (degree-`q` polynomial in `t`).** The amplitude `∑_{j ≤ q} t^j a_j` still gives
 `C / t²` for `|t| ≥ 1` and `C / (1 + t²)` for all `t`, by Clause 1 with `N = j + 2` on term `j`.
3. **Clause 3 (uniform in a parameter).** With `|φ'| ≥ c_φ` and uniform bounds `P`, `A` on the
 derivatives of the phases and amplitudes, one constant depending only on
 `(a, b, q, c_φ, P, A)` serves every member of every parameter family.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-- One integration by parts sends the amplitude `h` to `(h / (i φ'))'`. -/
private noncomputable def ibpStep (φ : ℝ → ℝ) (h : ℝ → ℂ) : ℝ → ℂ :=
  deriv (fun y : ℝ => h y / (Complex.I * ((deriv φ y : ℝ) : ℂ)))

private lemma natCast_le_smoothness {m n : ℕ} (hmn : m ≤ n) :
    ((m : ℕ) : WithTop ℕ∞) ≤ ((n : ℕ) : WithTop ℕ∞) := by
  exact_mod_cast hmn

/-- Leibniz bound at a point for the first `n` derivatives of a product. -/
private lemma iteratedDeriv_mul_bound (n : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f g : ℝ → ℂ) (x : ℝ)
    (hf : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) f x)
    (hg : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) g x)
    (hfA : ∀ r ≤ n, ‖iteratedDeriv r f x‖ ≤ A)
    (hgB : ∀ r ≤ n, ‖iteratedDeriv r g x‖ ≤ B) :
    ∀ r ≤ n, ‖iteratedDeriv r (fun y => f y * g y) x‖ ≤ 2 ^ n * A * B := by
  intro r hr
  have hrn := natCast_le_smoothness hr
  rw [iteratedDeriv_fun_mul (hf.of_le hrn) (hg.of_le hrn)]
  calc ‖∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (r - i) g x‖
      ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (A * B) := by
        refine norm_sum_le_of_le _ fun i hi => ?_
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hfA i (hir.trans hr)) (hgB (r - i) ((Nat.sub_le r i).trans hr))
            (norm_nonneg _) hA) (Nat.cast_nonneg _)
    _ = 2 ^ r * (A * B) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose r
    _ ≤ 2 ^ n * A * B := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hr) (mul_nonneg hA hB)

/-- Bound at a point for the first `n` derivatives of a reciprocal, with a constant that
depends only on `n`, the lower bound `c` and the derivative bound `P`. -/
private lemma iteratedDeriv_inv_bound (c P : ℝ) (hc : 0 < c) (hP : 0 ≤ P) (n : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (ψ : ℝ → ℂ) (x : ℝ),
      ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) ψ x → c ≤ ‖ψ x‖ →
      (∀ r ≤ n, ‖iteratedDeriv r ψ x‖ ≤ P) →
      ∀ r ≤ n, ‖iteratedDeriv r (fun y => (ψ y)⁻¹) x‖ ≤ R := by
  induction n with
  | zero =>
    refine ⟨1 / c, by positivity, fun ψ x _ hcx _ r hr => ?_⟩
    obtain rfl : r = 0 := Nat.le_zero.mp hr
    rw [iteratedDeriv_zero, norm_inv, ← one_div]
    exact one_div_le_one_div_of_le hc hcx
  | succ n ih =>
    obtain ⟨R, hR, hRb⟩ := ih
    refine ⟨1 / c + 2 ^ n * P * (2 ^ n * R * R), by positivity, fun ψ x hψ hcx hPx r hr => ?_⟩
    have hne : ψ x ≠ 0 := norm_pos_iff.mp (hc.trans_le hcx)
    have hψn : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) ψ x :=
      hψ.of_le (natCast_le_smoothness n.le_succ)
    have hψd : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (deriv ψ) x :=
      hψ.derivWithin (by exact_mod_cast le_rfl)
    rcases r with _ | s
    · rw [iteratedDeriv_zero, norm_inv, ← one_div]
      exact (one_div_le_one_div_of_le hc hcx).trans (le_add_of_nonneg_right (by positivity))
    · have hs : s ≤ n := Nat.succ_le_succ_iff.mp hr
      have hev : deriv (fun y => (ψ y)⁻¹) =ᶠ[nhds x]
          fun y => -(deriv ψ y * ((ψ y)⁻¹ * (ψ y)⁻¹)) := by
        filter_upwards [hψ.eventually (by exact_mod_cast ENat.natCast_ne_top (n + 1)),
          hψ.continuousAt.eventually_ne hne] with y hy hyne
        have hdiff : DifferentiableAt ℝ ψ y :=
          hy.differentiableAt (by exact_mod_cast n.succ_ne_zero)
        rw [(hdiff.hasDerivAt.fun_inv hyne).deriv]
        field_simp
      have hinv := hψn.fun_inv hne
      have hRx := hRb ψ x hψn hcx fun i hi => hPx i (hi.trans n.le_succ)
      have hsq := iteratedDeriv_mul_bound n R R hR hR _ _ x hinv hinv hRx hRx
      have hdψ : ∀ i ≤ n, ‖iteratedDeriv i (deriv ψ) x‖ ≤ P := fun i hi => by
        rw [← iteratedDeriv_succ']
        exact hPx (i + 1) (Nat.succ_le_succ hi)
      have hmain := iteratedDeriv_mul_bound n P (2 ^ n * R * R) hP (by positivity) _ _ x
        hψd (hinv.mul hinv) hdψ hsq s hs
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq s, iteratedDeriv_fun_neg, norm_neg]
      exact hmain.trans (le_add_of_nonneg_left (by positivity))

private lemma ofReal_deriv_contDiffAt (n : ℕ) (φ : ℝ → ℝ) (x : ℝ)
    (hφ : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ x) :
    ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (fun y : ℝ => Complex.I * ((deriv φ y : ℝ) : ℂ)) x := by
  have hd : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (deriv φ) x :=
    hφ.derivWithin (by exact_mod_cast le_rfl)
  exact contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hd)

private lemma norm_iteratedDeriv_I_mul_deriv (n : ℕ) (φ : ℝ → ℝ) (x : ℝ)
    (hφ : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ x) (r : ℕ) (hr : r ≤ n) :
    ‖iteratedDeriv r (fun y : ℝ => Complex.I * ((deriv φ y : ℝ) : ℂ)) x‖ =
      |iteratedDeriv (r + 1) φ x| := by
  have hrn := natCast_le_smoothness hr
  have hd : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (deriv φ) x :=
    hφ.derivWithin (by exact_mod_cast le_rfl)
  have hdC : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (fun y : ℝ => ((deriv φ y : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hd
  have hiso : ‖iteratedFDeriv ℝ r (fun y : ℝ => ((deriv φ y : ℝ) : ℂ)) x‖ =
      ‖iteratedFDeriv ℝ r (deriv φ) x‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hd hrn
  rw [iteratedDeriv_const_mul _ (hdC.of_le hrn), norm_mul, Complex.norm_I, one_mul,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hiso,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ', Real.norm_eq_abs]

private lemma I_mul_deriv_ne_zero {φ : ℝ → ℝ} {x : ℝ} (hne : deriv φ x ≠ 0) :
    Complex.I * ((deriv φ x : ℝ) : ℂ) ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hne)

private lemma ibpQuotient_contDiffAt (n : ℕ) (φ : ℝ → ℝ) (h : ℝ → ℂ) (x : ℝ)
    (hφ : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ x) (hne : deriv φ x ≠ 0)
    (hh : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) h x) :
    ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞)
      (fun y : ℝ => h y / (Complex.I * ((deriv φ y : ℝ) : ℂ))) x := by
  simp only [div_eq_mul_inv]
  exact hh.mul ((ofReal_deriv_contDiffAt n φ x hφ).fun_inv (I_mul_deriv_ne_zero hne))

private lemma ibpStep_contDiffAt (n : ℕ) (φ : ℝ → ℝ) (h : ℝ → ℂ) (x : ℝ)
    (hφ : ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) φ x) (hne : deriv φ x ≠ 0)
    (hh : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) h x) :
    ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (ibpStep φ h) x :=
  (ibpQuotient_contDiffAt (n + 1) φ h x hφ hne hh).derivWithin (by exact_mod_cast le_rfl)

private lemma ibpIter_contDiffAt (φ : ℝ → ℝ) (x : ℝ) (hne : deriv φ x ≠ 0) (m : ℕ) :
    ∀ (n : ℕ) (h : ℝ → ℂ), ContDiffAt ℝ ((m + n + 1 : ℕ) : WithTop ℕ∞) φ x →
      ContDiffAt ℝ ((m + n : ℕ) : WithTop ℕ∞) h x →
      ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) ((ibpStep φ)^[m] h) x := by
  induction m with
  | zero => intro n h _ hh; exact hh.of_le (natCast_le_smoothness (by omega))
  | succ m ih =>
    intro n h hφ hh
    rw [Function.iterate_succ_apply]
    exact ih n (ibpStep φ h) (hφ.of_le (natCast_le_smoothness (by omega)))
      (ibpStep_contDiffAt (m + n) φ h x (hφ.of_le (natCast_le_smoothness (by omega))) hne
        (hh.of_le (natCast_le_smoothness (by omega))))

private lemma ibpStep_support (φ : ℝ → ℝ) (a b δ : ℝ) (h : ℝ → ℂ)
    (hh : ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → h k = 0) :
    ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → ibpStep φ h k = 0 := by
  intro k hk
  have hopen : IsOpen {y : ℝ | y < a + δ ∨ b - δ < y} := isOpen_Iio.union isOpen_Ioi
  have hev : (fun y : ℝ => h y / (Complex.I * ((deriv φ y : ℝ) : ℂ))) =ᶠ[nhds k]
      fun _ => (0 : ℂ) := by
    filter_upwards [hopen.mem_nhds hk] with y hy
    rw [hh y hy, zero_div]
  rw [ibpStep, hev.deriv_eq, deriv_const]

private lemma ibpIter_support (φ : ℝ → ℝ) (a b δ : ℝ) (h : ℝ → ℂ)
    (hh : ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → h k = 0) (m : ℕ) :
    ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → (ibpStep φ)^[m] h k = 0 := by
  induction m with
  | zero => exact hh
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ibpStep_support φ a b δ _ ih

/-- Bound at a point for the first `n` derivatives of one integration-by-parts step. -/
private lemma ibpStep_bound (c P A : ℝ) (hc : 0 < c) (hP : 0 ≤ P) (hA : 0 ≤ A) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : ℝ → ℝ) (h : ℝ → ℂ) (x : ℝ),
      ContDiffAt ℝ ((n + 2 : ℕ) : WithTop ℕ∞) φ x →
      ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) h x →
      c ≤ |deriv φ x| →
      (∀ r : ℕ, 1 ≤ r → r ≤ n + 2 → |iteratedDeriv r φ x| ≤ P) →
      (∀ r ≤ n + 1, ‖iteratedDeriv r h x‖ ≤ A) →
      ∀ r ≤ n, ‖iteratedDeriv r (ibpStep φ h) x‖ ≤ B := by
  obtain ⟨R, hR, hRb⟩ := iteratedDeriv_inv_bound c P hc hP (n + 1)
  refine ⟨2 ^ (n + 1) * A * R, by positivity, fun φ h x hφ hh hcx hPx hAx r hr => ?_⟩
  have hψ := ofReal_deriv_contDiffAt (n + 1) φ x hφ
  have hψ_lb : c ≤ ‖Complex.I * ((deriv φ x : ℝ) : ℂ)‖ := by
    rwa [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hψ_ne : Complex.I * ((deriv φ x : ℝ) : ℂ) ≠ 0 := norm_pos_iff.mp (hc.trans_le hψ_lb)
  have hψ_ub : ∀ i ≤ n + 1,
      ‖iteratedDeriv i (fun y : ℝ => Complex.I * ((deriv φ y : ℝ) : ℂ)) x‖ ≤ P := fun i hi => by
    rw [norm_iteratedDeriv_I_mul_deriv (n + 1) φ x hφ i hi]
    exact hPx (i + 1) (Nat.le_add_left 1 i) (Nat.succ_le_succ hi)
  have hmain := iteratedDeriv_mul_bound (n + 1) A R hA hR _ _ x hh (hψ.fun_inv hψ_ne) hAx
    (hRb _ x hψ hψ_lb hψ_ub) (r + 1) (Nat.succ_le_succ hr)
  rw [ibpStep, ← iteratedDeriv_succ']
  simpa only [div_eq_mul_inv] using hmain

/-- Bound at a point for the `N`-th integration-by-parts amplitude, with a constant that depends
only on `N`, `c`, `P` and `A`. -/
private lemma ibpIter_bound (c P : ℝ) (hc : 0 < c) (hP : 0 ≤ P) (N : ℕ) :
    ∀ A : ℝ, 0 ≤ A → ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : ℝ → ℝ) (h : ℝ → ℂ) (x : ℝ),
      ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) φ x →
      ContDiffAt ℝ ((N : ℕ) : WithTop ℕ∞) h x →
      c ≤ |deriv φ x| →
      (∀ r : ℕ, 1 ≤ r → r ≤ N + 1 → |iteratedDeriv r φ x| ≤ P) →
      (∀ r ≤ N, ‖iteratedDeriv r h x‖ ≤ A) →
      ‖(ibpStep φ)^[N] h x‖ ≤ B := by
  induction N with
  | zero =>
    intro A hA
    refine ⟨A, hA, fun φ h x _ _ _ _ hAx => ?_⟩
    simpa using hAx 0 le_rfl
  | succ N ih =>
    intro A hA
    obtain ⟨A1, hA1, hstep⟩ := ibpStep_bound c P A hc hP hA N
    obtain ⟨B, hB, hiter⟩ := ih A1 hA1
    refine ⟨B, hB, fun φ h x hφ hh hcx hPx hAx => ?_⟩
    have hne : deriv φ x ≠ 0 := abs_pos.mp (hc.trans_le hcx)
    rw [Function.iterate_succ_apply]
    exact hiter φ (ibpStep φ h) x (hφ.of_le (natCast_le_smoothness (Nat.le_succ _)))
      (ibpStep_contDiffAt N φ h x hφ hne hh) hcx
      (fun r h1 hr => hPx r h1 (hr.trans (Nat.le_succ _)))
      (hstep φ h x hφ hh hcx hPx hAx)

private lemma continuousOn_of_contDiffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {n : ℕ} {f : ℝ → E}
    (hf : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) f x) :
    ContinuousOn f (Set.Icc a b) :=
  fun x hx => (hf x hx).continuousAt.continuousWithinAt

private lemma ibpIter_continuousOn (a b : ℝ) (N : ℕ) (φ : ℝ → ℝ) (h0 : ℝ → ℂ)
    (hφ : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) φ x)
    (hne : ∀ x ∈ Set.Icc a b, deriv φ x ≠ 0)
    (hh0 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N : ℕ) : WithTop ℕ∞) h0 x) (m : ℕ) (hm : m ≤ N) :
    ContinuousOn ((ibpStep φ)^[m] h0) (Set.Icc a b) :=
  continuousOn_of_contDiffAt (n := 0) fun x hx =>
    ibpIter_contDiffAt φ x (hne x hx) m 0 h0
      ((hφ x hx).of_le (natCast_le_smoothness (by omega)))
      ((hh0 x hx).of_le (natCast_le_smoothness (by omega)))

private lemma ibpIter_hasDerivAt (a b : ℝ) (N : ℕ) (φ : ℝ → ℝ) (h0 : ℝ → ℂ)
    (hφ : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) φ x)
    (hne : ∀ x ∈ Set.Icc a b, deriv φ x ≠ 0)
    (hh0 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N : ℕ) : WithTop ℕ∞) h0 x) (m : ℕ) (hm : m < N)
    (x : ℝ) (hx : x ∈ Set.Icc a b) :
    HasDerivAt (fun y : ℝ => (ibpStep φ)^[m] h0 y / (Complex.I * ((deriv φ y : ℝ) : ℂ)))
      ((ibpStep φ)^[m + 1] h0 x) x := by
  have hsmooth := ibpIter_contDiffAt φ x (hne x hx) m 1 h0
    ((hφ x hx).of_le (natCast_le_smoothness (by omega)))
    ((hh0 x hx).of_le (natCast_le_smoothness (by omega)))
  have hquot := ibpQuotient_contDiffAt 1 φ _ x
    ((hφ x hx).of_le (natCast_le_smoothness (by omega))) (hne x hx) hsmooth
  rw [Function.iterate_succ_apply']
  exact (hquot.differentiableAt (by simp)).hasDerivAt

/-- Order-`N` decay with the explicit constant `∫ ‖h_N‖`, through the general-`N` clause. -/
private lemma ibpIter_decay (a b : ℝ) (hab : a ≤ b) (N : ℕ) (φ : ℝ → ℝ) (h0 : ℝ → ℂ)
    (hφ : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) φ x)
    (hne : ∀ x ∈ Set.Icc a b, deriv φ x ≠ 0)
    (hh0 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N : ℕ) : WithTop ℕ∞) h0 x)
    (δ : ℝ) (hδ : 0 < δ) (hsupp : ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → h0 k = 0)
    (t : ℝ) (ht : t ≠ 0) :
    ‖∫ k in a..b, h0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
      (∫ k in a..b, ‖(ibpStep φ)^[N] h0 k‖) / |t| ^ N := by
  have hφ_deriv : ∀ k ∈ Set.Icc a b, HasDerivAt φ (deriv φ k) k := fun k hk =>
    ((hφ k hk).differentiableAt (by exact_mod_cast N.succ_ne_zero)).hasDerivAt
  exact sec5_asymptotic_wick_and_nonstationary_ibp_proof.2.2.2 a b hab N φ (deriv φ)
    (fun m => (ibpStep φ)^[m.1] h0) hφ_deriv hne (continuousOn_of_contDiffAt hφ)
    (fun m => ibpIter_continuousOn a b N φ h0 hφ hne hh0 m.1 (Nat.lt_succ_iff.mp m.2))
    (fun m k hk => ibpIter_hasDerivAt a b N φ h0 hφ hne hh0 m.1 m.2 k hk)
    (fun m => ⟨ibpIter_support φ a b δ h0 hsupp m.1 a (Or.inl (by linarith)),
      ibpIter_support φ a b δ h0 hsupp m.1 b (Or.inr (by linarith))⟩) t ht

private lemma norm_oscillatory_factor (t y : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))‖ = 1 := by
  have harg : Complex.I * (t : ℂ) * (y : ℂ) = ((t * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma oscillatory_continuousOn (a b t : ℝ) (φ : ℝ → ℝ)
    (hφ : ContinuousOn φ (Set.Icc a b)) :
    ContinuousOn (fun k : ℝ => Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) (Set.Icc a b) :=
  Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ))

private lemma norm_oscillatory_integral_le (a b : ℝ) (hab : a ≤ b) (φ : ℝ → ℝ) (f : ℝ → ℂ)
    (t : ℝ) :
    ‖∫ k in a..b, f k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
      ∫ k in a..b, ‖f k‖ := by
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans (le_of_eq ?_)
  simp only [norm_mul, norm_oscillatory_factor, mul_one]

/-- The triangle inequality for a polynomial-in-`t` amplitude. -/
private lemma norm_poly_integral_le_sum (a b : ℝ) (hab : a ≤ b) (q : ℕ) (φ : ℝ → ℝ)
    (a_coeff : Fin (q + 1) → ℝ → ℂ) (hφ : ContinuousOn φ (Set.Icc a b))
    (ha : ∀ j : Fin (q + 1), ContinuousOn (a_coeff j) (Set.Icc a b)) (t : ℝ) :
    ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
        Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
      ∑ j : Fin (q + 1), |t| ^ j.1 *
        ‖∫ k in a..b, a_coeff j k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ := by
  have hsplit : (∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
        Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) =
      ∑ j : Fin (q + 1), (t : ℂ) ^ j.1 *
        ∫ k in a..b, a_coeff j k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)) := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (q + 1))), IntervalIntegrable
        (fun k : ℝ => (t : ℂ) ^ j.1 *
          (a_coeff j k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))))
        MeasureTheory.volume a b := fun j _ =>
      (continuousOn_const.mul ((ha j).mul
        (oscillatory_continuousOn a b t φ hφ))).intervalIntegrable_of_Icc hab
    simp only [Finset.sum_mul, mul_assoc ((t : ℂ) ^ _)]
    rw [intervalIntegral.integral_finsetSum hterm]
    exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  rw [hsplit]
  refine norm_sum_le_of_le _ fun j _ => le_of_eq ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]

/-- Termwise decay `S j / |t| ^ (j + 2)` and termwise size `D j` give the two bounds with
`C = 2 ∑ (S j + D j)`. -/
private lemma poly_decay_of_termwise (a b : ℝ) (hab : a ≤ b) (q : ℕ) (φ : ℝ → ℝ)
    (a_coeff : Fin (q + 1) → ℝ → ℂ) (hφ : ContinuousOn φ (Set.Icc a b))
    (ha : ∀ j : Fin (q + 1), ContinuousOn (a_coeff j) (Set.Icc a b))
    (S D : Fin (q + 1) → ℝ) (hS : ∀ j, 0 ≤ S j) (hD : ∀ j, 0 ≤ D j)
    (hSb : ∀ (j : Fin (q + 1)) (t : ℝ), t ≠ 0 →
      ‖∫ k in a..b, a_coeff j k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
        S j / |t| ^ (j.1 + 2))
    (hDb : ∀ j : Fin (q + 1), (∫ k in a..b, ‖a_coeff j k‖) ≤ D j) :
    (∀ t : ℝ, 1 ≤ |t| →
      ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
        Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤ (2 * ∑ j, (S j + D j)) / t ^ 2) ∧
    (∀ t : ℝ,
      ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
        Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
        (2 * ∑ j, (S j + D j)) / (1 + t ^ 2)) := by
  have hSnn : 0 ≤ ∑ j, S j := Finset.sum_nonneg fun j _ => hS j
  have hDnn : 0 ≤ ∑ j, D j := Finset.sum_nonneg fun j _ => hD j
  have hlarge : ∀ t : ℝ, 1 ≤ |t| →
      ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
        Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤ (∑ j, S j) / t ^ 2 := by
    intro t ht
    have htpos : 0 < |t| := zero_lt_one.trans_le ht
    refine (norm_poly_integral_le_sum a b hab q φ a_coeff hφ ha t).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    calc |t| ^ j.1 * ‖∫ k in a..b, a_coeff j k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖
        ≤ |t| ^ j.1 * (S j / |t| ^ (j.1 + 2)) :=
          mul_le_mul_of_nonneg_left (hSb j t (abs_pos.mp htpos)) (by positivity)
      _ = S j / t ^ 2 := by
          rw [← sq_abs t, pow_add]
          field_simp
  have hsmall : ∀ t : ℝ, |t| ≤ 1 →
      ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
        Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤ ∑ j, D j := by
    intro t ht
    refine (norm_poly_integral_le_sum a b hab q φ a_coeff hφ ha t).trans
      (Finset.sum_le_sum fun j _ => ?_)
    calc |t| ^ j.1 * ‖∫ k in a..b, a_coeff j k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖
        ≤ 1 * D j :=
          mul_le_mul (pow_le_one₀ (abs_nonneg t) ht)
            ((norm_oscillatory_integral_le a b hab φ (a_coeff j) t).trans (hDb j))
            (norm_nonneg _) zero_le_one
      _ = D j := one_mul _
  rw [Finset.sum_add_distrib]
  refine ⟨fun t ht => (hlarge t ht).trans ?_, fun t => ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
  · rcases le_total |t| 1 with ht | ht
    · refine (hsmall t ht).trans ?_
      have hsq : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).mpr ht
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    · refine (hlarge t ht).trans ?_
      have hsq : 1 ≤ t ^ 2 := (one_le_sq_iff_one_le_abs t).mpr ht
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hSnn (sub_nonneg.mpr hsq), mul_nonneg hDnn (sq_nonneg t)]

private lemma integral_norm_le_of_bound (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ) (M : ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) (hM : ∀ k ∈ Set.Icc a b, ‖f k‖ ≤ M) :
    (∫ k in a..b, ‖f k‖) ≤ (b - a) * M := by
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    (hf.norm.intervalIntegrable_of_Icc hab) intervalIntegrable_const hM
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hle

/-- Section 5.4 (P1270–1282, P1346–1349): arbitrary-order non-stationary-phase integration by
parts for amplitudes that are polynomial in `t` of any degree, with a constant uniform over
parameter families. -/
theorem sec5_poly_in_t_arbitrary_order_nonstationary_ibp_proof :
    -- Clause 1: arbitrary-order IBP chain from finite smoothness and interior support
    (∀ (a b : ℝ), a ≤ b → ∀ (N : ℕ) (φ : ℝ → ℝ) (h0 : ℝ → ℂ),
       (∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) φ x) →
       (∀ x ∈ Set.Icc a b, deriv φ x ≠ 0) →
       (∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((N : ℕ) : WithTop ℕ∞) h0 x) →
       ∀ δ : ℝ, 0 < δ → (∀ k : ℝ, (k < a + δ ∨ b - δ < k) → h0 k = 0) →
       ∃ (h : Fin (N + 1) → ℝ → ℂ) (C_N : ℝ),
         h 0 = h0 ∧
         (∀ m : Fin N,
           h m.succ = deriv (fun y : ℝ => h m.castSucc y / (Complex.I * ((deriv φ y : ℝ) : ℂ)))) ∧
         (∀ m : Fin N, ∀ k ∈ Set.Icc a b,
           HasDerivAt (fun y : ℝ => h m.castSucc y / (Complex.I * ((deriv φ y : ℝ) : ℂ)))
             (h m.succ k) k) ∧
         (∀ m : Fin (N + 1), ContinuousOn (h m) (Set.Icc a b)) ∧
         (∀ m : Fin (N + 1), ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → h m k = 0) ∧
         C_N = (∫ k in a..b, ‖h (Fin.last N) k‖) ∧
         0 ≤ C_N ∧
         ∀ t : ℝ, t ≠ 0 →
           ‖∫ k in a..b, h0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
             C_N / |t| ^ N) ∧
    -- Clause 2: arbitrary-degree polynomial-in-`t` amplitude, `C / t²` and `C / (1 + t²)`
    (∀ (a b : ℝ), a ≤ b → ∀ (q : ℕ) (φ : ℝ → ℝ) (a_coeff : Fin (q + 1) → ℝ → ℂ),
       (∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((q + 3 : ℕ) : WithTop ℕ∞) φ x) →
       (∀ x ∈ Set.Icc a b, deriv φ x ≠ 0) →
       (∀ j : Fin (q + 1), ∀ x ∈ Set.Icc a b,
         ContDiffAt ℝ ((j.1 + 2 : ℕ) : WithTop ℕ∞) (a_coeff j) x) →
       (∀ j : Fin (q + 1), ∃ δ : ℝ, 0 < δ ∧
         ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → a_coeff j k = 0) →
       ∃ C : ℝ, 0 ≤ C ∧
         (∀ t : ℝ, 1 ≤ |t| →
           ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
             Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤ C / t ^ 2) ∧
         (∀ t : ℝ,
           ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff j k) *
             Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤ C / (1 + t ^ 2))) ∧
    -- Clause 3: one constant, chosen from `(a, b, q, c_φ, P, A)` alone, for every parameter family
    (∀ (a b : ℝ), a ≤ b → ∀ (q : ℕ) (c_φ P A : ℝ), 0 < c_φ → 0 ≤ P → 0 ≤ A →
       ∃ C : ℝ, 0 ≤ C ∧
         ∀ (Λ : Type) (φ : Λ → ℝ → ℝ) (a_coeff : Λ → Fin (q + 1) → ℝ → ℂ),
         (∀ lam : Λ, ∀ x ∈ Set.Icc a b,
           ContDiffAt ℝ ((q + 3 : ℕ) : WithTop ℕ∞) (φ lam) x) →
         (∀ lam : Λ, ∀ x ∈ Set.Icc a b, c_φ ≤ |deriv (φ lam) x|) →
         (∀ lam : Λ, ∀ x ∈ Set.Icc a b, ∀ r : ℕ, 1 ≤ r → r ≤ q + 3 →
           |iteratedDeriv r (φ lam) x| ≤ P) →
         (∀ lam : Λ, ∀ j : Fin (q + 1), ∀ x ∈ Set.Icc a b,
           ContDiffAt ℝ ((j.1 + 2 : ℕ) : WithTop ℕ∞) (a_coeff lam j) x) →
         (∀ lam : Λ, ∀ j : Fin (q + 1), ∃ δ : ℝ, 0 < δ ∧
           ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → a_coeff lam j k = 0) →
         (∀ lam : Λ, ∀ j : Fin (q + 1), ∀ x ∈ Set.Icc a b, ∀ r : ℕ, r ≤ j.1 + 2 →
           ‖iteratedDeriv r (a_coeff lam j) x‖ ≤ A) →
         ∀ lam : Λ,
           (∀ t : ℝ, 1 ≤ |t| →
             ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff lam j k) *
               Complex.exp (Complex.I * (t : ℂ) * (φ lam k : ℂ))‖ ≤ C / t ^ 2) ∧
           (∀ t : ℝ,
             ‖∫ k in a..b, (∑ j : Fin (q + 1), (t : ℂ) ^ j.1 * a_coeff lam j k) *
               Complex.exp (Complex.I * (t : ℂ) * (φ lam k : ℂ))‖ ≤ C / (1 + t ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab N φ h0 hφ hne hh0 δ hδ hsupp
    exact ⟨fun m => (ibpStep φ)^[m.1] h0, ∫ k in a..b, ‖(ibpStep φ)^[N] h0 k‖, rfl,
      fun m => Function.iterate_succ_apply' (ibpStep φ) m.1 h0,
      fun m k hk => ibpIter_hasDerivAt a b N φ h0 hφ hne hh0 m.1 m.2 k hk,
      fun m => ibpIter_continuousOn a b N φ h0 hφ hne hh0 m.1 (Nat.lt_succ_iff.mp m.2),
      fun m => ibpIter_support φ a b δ h0 hsupp m.1, rfl,
      intervalIntegral.integral_nonneg hab fun k _ => norm_nonneg _,
      ibpIter_decay a b hab N φ h0 hφ hne hh0 δ hδ hsupp⟩
  · intro a b hab q φ a_coeff hφ hne ha hsupp
    have hint_nn : ∀ f : ℝ → ℂ, 0 ≤ ∫ k in a..b, ‖f k‖ := fun f =>
      intervalIntegral.integral_nonneg hab fun k _ => norm_nonneg _
    refine ⟨2 * ∑ j : Fin (q + 1), ((∫ k in a..b, ‖(ibpStep φ)^[j.1 + 2] (a_coeff j) k‖) +
        ∫ k in a..b, ‖a_coeff j k‖),
      mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => add_nonneg (hint_nn _) (hint_nn _)),
      poly_decay_of_termwise a b hab q φ a_coeff (continuousOn_of_contDiffAt hφ)
        (fun j => continuousOn_of_contDiffAt (ha j)) _ _ (fun j => hint_nn _) (fun j => hint_nn _)
        (fun j t ht => ?_) (fun j => le_rfl)⟩
    obtain ⟨δ, hδ, hδsupp⟩ := hsupp j
    exact ibpIter_decay a b hab (j.1 + 2) φ (a_coeff j)
      (fun x hx => (hφ x hx).of_le (natCast_le_smoothness (by omega))) hne (ha j) δ hδ hδsupp t ht
  · intro a b hab q c_φ P A hc hP hA
    choose B hB hBb using fun N : ℕ => ibpIter_bound c_φ P hc hP N A hA
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    refine ⟨2 * ∑ j : Fin (q + 1), ((b - a) * B (j.1 + 2) + (b - a) * A),
      mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ =>
        add_nonneg (mul_nonneg hba (hB _)) (mul_nonneg hba hA)), ?_⟩
    intro Λ φ a_coeff hφ hφ_lb hφ_ub ha hsupp ha_ub lam
    have hne : ∀ x ∈ Set.Icc a b, deriv (φ lam) x ≠ 0 := fun x hx =>
      abs_pos.mp (hc.trans_le (hφ_lb lam x hx))
    refine poly_decay_of_termwise a b hab q (φ lam) (a_coeff lam)
      (continuousOn_of_contDiffAt (hφ lam)) (fun j => continuousOn_of_contDiffAt (ha lam j)) _ _
      (fun j => mul_nonneg hba (hB _)) (fun j => mul_nonneg hba hA) (fun j t ht => ?_)
      (fun j => integral_norm_le_of_bound a b hab _ A (continuousOn_of_contDiffAt (ha lam j))
        fun k hk => by simpa using ha_ub lam j k hk 0 (Nat.zero_le _))
    have hφj : ∀ x ∈ Set.Icc a b,
        ContDiffAt ℝ ((j.1 + 2 + 1 : ℕ) : WithTop ℕ∞) (φ lam) x := fun x hx =>
      (hφ lam x hx).of_le (natCast_le_smoothness (by omega))
    obtain ⟨δ, hδ, hδsupp⟩ := hsupp lam j
    refine (ibpIter_decay a b hab (j.1 + 2) (φ lam) (a_coeff lam j) hφj hne (ha lam j) δ hδ
      hδsupp t ht).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact integral_norm_le_of_bound a b hab _ _
      (ibpIter_continuousOn a b (j.1 + 2) (φ lam) (a_coeff lam j) hφj hne (ha lam j) _ le_rfl)
      fun k hk => hBb (j.1 + 2) (φ lam) (a_coeff lam j) k (hφj k hk) (ha lam j k hk)
        (hφ_lb lam k hk) (fun r h1 hr => hφ_ub lam k hk r h1 (by omega)) (ha_ub lam j k hk)

end IsingStableParticles.Proofs
