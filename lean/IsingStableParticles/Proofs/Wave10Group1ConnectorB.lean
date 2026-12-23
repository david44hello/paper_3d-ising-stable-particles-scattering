-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import IsingStableParticles.Proofs.BulkExteriorCore
import IsingStableParticles.Proofs.Wave9Group1CharFunExpMomTilt

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators

/-!
# Section 2: the thermal joint limit, and rounding `ξ_k` to `R_k`

One standalone theorem, `sec2_g1_connectorB_thermal_joint_limit_and_xi_rounding_proof`, with two
independent clauses.

1. **Thermal joint limit.** For a fixed cutoff the tilted laws converge, by the joint convergence of
 `(X_k(f), X_k(η_M))` and uniform exponential moments. The cutoff error is uniform in `k`, so the
 limits in `k` and in `M` agree. Almost sure linearity turns convergence for single test vectors
 into joint convergence, and uniform exponential moments give moments and log-Laplace transforms.
2. **Rounding.** The dilated test function converges uniformly to `f` and both vanish outside one
 fixed box, so the second-moment bound makes `X_k(f_dil k) - X_k(f)` tend to `0` in `L²`.
-/

/-! ### Part 1: almost surely linear fields -/

/-- An almost surely linear field is almost surely additive over finite linear combinations. -/
private lemma ae_sum_smul_h24 {Test Ω : Type*} [AddCommGroup Test] [Module ℝ Test]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Test → Ω → ℝ}
    (hlin : ∀ (a b : ℝ) (f g : Test),
      (fun ω => X (a • f + b • g) ω) =ᵐ[P] (fun ω => a * X f ω + b * X g ω))
    {d : ℕ} (g : Fin d → Test) (t : Fin d → ℝ) :
    (fun ω => X (∑ l, t l • g l) ω) =ᵐ[P] (fun ω => ∑ l, t l * X (g l) ω) := by
  classical
  suffices hsub : ∀ s : Finset (Fin d),
      (fun ω => X (∑ l ∈ s, t l • g l) ω) =ᵐ[P] (fun ω => ∑ l ∈ s, t l * X (g l) ω) from
    hsub Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [hlin 0 0 0 0] with ω hω
    simpa only [zero_smul, add_zero, zero_mul, Finset.sum_empty] using hω
  | insert a s ha ih =>
    filter_upwards [hlin (t a) 1 (g a) (∑ l ∈ s, t l • g l), ih] with ω hω hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← hih]
    simpa only [one_smul, one_mul] using hω

/-- The joint characteristic function is the characteristic functional of the combination. -/
private lemma integral_cexp_sum_h24 {Test Ω : Type*} [AddCommGroup Test] [Module ℝ Test]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Test → Ω → ℝ}
    (hlin : ∀ (a b : ℝ) (f g : Test),
      (fun ω => X (a • f + b • g) ω) =ᵐ[P] (fun ω => a * X f ω + b * X g ω))
    {d : ℕ} (g : Fin d → Test) (t : Fin d → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X (g l) ω : ℝ) : ℂ)) ∂P =
      ∫ ω, Complex.exp (Complex.I * (X (∑ l, t l • g l) ω : ℂ)) ∂P := by
  refine integral_congr_ae ?_
  filter_upwards [ae_sum_smul_h24 hlin g t] with ω hω
  rw [hω]

/-- The same for the pair formed by a tilt vector `e` and one test vector `f`. -/
private lemma integral_cexp_pair_h24 {Test Ω : Type*} [AddCommGroup Test] [Module ℝ Test]
    [MeasurableSpace Ω] {P : Measure Ω} {X : Test → Ω → ℝ}
    (hlin : ∀ (a b : ℝ) (f g : Test),
      (fun ω => X (a • f + b • g) ω) =ᵐ[P] (fun ω => a * X f ω + b * X g ω))
    (e f : Test) (t : Fin 1 → ℝ) (s : ℝ) :
    ∫ ω, Complex.exp (Complex.I * ((s * X e ω + ∑ i : Fin 1, t i * X f ω : ℝ) : ℂ)) ∂P =
      ∫ ω, Complex.exp (Complex.I * (X (s • e + t 0 • f) ω : ℂ)) ∂P := by
  refine integral_congr_ae ?_
  filter_upwards [hlin s (t 0) e f] with ω hω
  rw [hω, Fin.sum_univ_one]

/-! ### Part 2: the thermal joint limit -/

/-- **Fixed cutoff.** Convergence of the characteristic functionals and uniform exponential moments
give convergence of the characteristic functionals of the laws tilted by `exp (u X(e))`. -/
private lemma tilted_charFun_tendsto_h24 {Test : Type} [AddCommGroup Test] [Module ℝ Test]
    {Ω_k : ℕ → Type} [∀ k, MeasurableSpace (Ω_k k)]
    (P0_k : ∀ k, Measure (Ω_k k)) [∀ k, IsProbabilityMeasure (P0_k k)]
    {Ω₀ : Type} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (X_k : ∀ k, Test → Ω_k k → ℝ) (X₀ : Test → Ω₀ → ℝ) (u : ℝ) (e f : Test)
    (hmeas : ∀ k f, Measurable (X_k k f)) (hmeas₀ : ∀ f, Measurable (X₀ f))
    (hlin : ∀ k (a b : ℝ) (f g : Test),
      (fun ω => X_k k (a • f + b • g) ω) =ᵐ[P0_k k] (fun ω => a * X_k k f ω + b * X_k k g ω))
    (hlin₀ : ∀ (a b : ℝ) (f g : Test),
      (fun ω => X₀ (a • f + b • g) ω) =ᵐ[P₀] (fun ω => a * X₀ f ω + b * X₀ g ω))
    (hchar : ∀ f : Test, Tendsto
      (fun k => ∫ ω, Complex.exp (Complex.I * (X_k k f ω : ℂ)) ∂(P0_k k)) atTop
      (nhds (∫ ω, Complex.exp (Complex.I * (X₀ f ω : ℂ)) ∂P₀)))
    (hexp : ∀ (f : Test) (a : ℝ), ∃ M : ℝ, ∀ k : ℕ,
      Integrable (fun ω => Real.exp (a * X_k k f ω)) (P0_k k) ∧
      ∫ ω, Real.exp (a * X_k k f ω) ∂(P0_k k) ≤ M) :
    Tendsto
      (fun k => (∫ ω, Complex.exp (Complex.I * (X_k k f ω : ℂ)) *
          ((Real.exp (u * X_k k e ω) : ℝ) : ℂ) ∂(P0_k k)) /
        ((∫ ω, Real.exp (u * X_k k e ω) ∂(P0_k k) : ℝ) : ℂ))
      atTop
      (nhds ((∫ ω, Complex.exp (Complex.I * (X₀ f ω : ℂ)) *
          ((Real.exp (u * X₀ e ω) : ℝ) : ℂ) ∂P₀) /
        ((∫ ω, Real.exp (u * X₀ e ω) ∂P₀ : ℝ) : ℂ))) := by
  have key := (charFun_expMom_tilted_law_tendsto_proof (d := 1) P0_k P₀
    (fun k ω _ => X_k k f ω) (fun k ω => X_k k e ω) (fun ω _ => X₀ f ω) (fun ω => X₀ e ω)
    (fun k => (Measurable.of_eval fun _ => hmeas k f).aemeasurable)
    (fun k => (hmeas k e).aemeasurable)
    (Measurable.of_eval fun _ => hmeas₀ f).aemeasurable (hmeas₀ e).aemeasurable
    (fun t s => by
      rw [integral_cexp_pair_h24 hlin₀ e f t s]
      exact (hchar (s • e + t 0 • f)).congr fun k => (integral_cexp_pair_h24 (hlin k) e f t s).symm)
    (fun _ a => hexp f a) (fun a => hexp e a) (fun _ => u) u tendsto_const_nhds).2.2.2.1 (fun _ => 1)
  simp only [Fin.sum_univ_one, one_mul] at key
  simp only [mul_comm (Complex.exp _)]
  exact key

/-- **Exchange of the limits** `k → ∞` and `M → ∞` under a cutoff error that is uniform in `k`. -/
private lemma cutoff_limits_agree_h24 (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ) (c : ℕ → ℂ) (e : ℕ → ℝ)
    (he : Tendsto e atTop (nhds 0)) (hcut : ∀ k M : ℕ, ‖a k - b k M‖ ≤ e M)
    (hlim : ∀ M : ℕ, Tendsto (fun k => b k M) atTop (nhds (c M))) :
    ∃ z : ℂ, Tendsto a atTop (nhds z) ∧ Tendsto c atTop (nhds z) := by
  obtain ⟨z, hz⟩ := cutoff_diagonal_limit a b c e he hcut hlim
  refine ⟨z, hz, tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) he)⟩
  rw [norm_sub_rev]
  exact le_of_tendsto' (hz.sub (hlim M)).norm fun k => hcut k M

/-! ### Part 3: rounding -/

/-- The dilated function `x ↦ b f(a x)` vanishes outside `[-2 L, 2 L]³` if `f` vanishes outside
`[-L, L]³` and `a ≥ 1 / 2`. -/
private lemma dilation_eq_zero_h24 {a b L : ℝ} (ha : 1 / 2 ≤ a) {f : (ℝ × ℝ × ℝ) → ℝ}
    (hsupp : ∀ x : ℝ × ℝ × ℝ, L < max |x.1| (max |x.2.1| |x.2.2|) → f x = 0)
    (x : ℝ × ℝ × ℝ) (hx : 2 * L < max |x.1| (max |x.2.1| |x.2.2|)) :
    b * f (a * x.1, a * x.2.1, a * x.2.2) = 0 := by
  have ha0 : 0 ≤ a := by linarith
  rw [hsupp, mul_zero]
  simp only [abs_mul, abs_of_nonneg ha0, ← mul_max_of_nonneg _ _ ha0]
  have hmax : 0 ≤ max |x.1| (max |x.2.1| |x.2.2|) := (abs_nonneg _).trans (le_max_left _ _)
  nlinarith

/-- **Uniform convergence of the dilations.** If `a_k → 1` and `b_k → 1`, then
`b_k f(a_k x) → f x` uniformly in `x`, for `f` continuous and vanishing outside a box. -/
private lemma dilation_uniformly_close_h24 {a b : ℕ → ℝ} (ha : Tendsto a atTop (nhds 1))
    (hb : Tendsto b atTop (nhds 1)) {L : ℝ} (hL : 0 ≤ L) {f : (ℝ × ℝ × ℝ) → ℝ}
    (hf : Continuous f)
    (hsupp : ∀ x : ℝ × ℝ × ℝ, L < max |x.1| (max |x.2.1| |x.2.2|) → f x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : ℝ × ℝ × ℝ,
      |b k * f (a k * x.1, a k * x.2.1, a k * x.2.2) - f x| ≤ ε := by
  have hbox : ∀ᶠ p : ℝ × ℝ in nhds (1, 1), ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) (2 * L),
      |p.2 * f (p.1 * x.1, p.1 * x.2.1, p.1 * x.2.2) - f x| < ε := by
    refine (isCompact_closedBall (0 : ℝ × ℝ × ℝ) (2 * L)).eventually_forall_of_forall_eventually
      fun x _ => ?_
    have hcont : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        |z.1.2 * f (z.1.1 * z.2.1, z.1.1 * z.2.2.1, z.1.1 * z.2.2.2) - f z.2| := by fun_prop
    refine (hcont.tendsto ((1, 1), x)).eventually_lt_const ?_
    simpa using hε
  filter_upwards [(ha.prodMk_nhds hb).eventually hbox,
    ha.eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num)] with k hk hak x
  by_cases hx : 2 * L < max |x.1| (max |x.2.1| |x.2.2|)
  · rw [dilation_eq_zero_h24 hak hsupp x hx, hsupp x (by linarith), sub_zero, abs_zero]
    exact hε.le
  · refine (hk x ?_).le
    rw [mem_closedBall_zero_iff]
    exact not_lt.1 hx

/-- A Riemann sum over the mesh points of `[-B, B]³` is at most the largest value times
`(2 B + 1)³`. -/
private lemma mesh_sum_le_h24 {R : ℕ} (hR : 1 ≤ R) (B : ℕ) (φ : ℤ × ℤ × ℤ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hφ : ∀ i, φ i ≤ c) :
    ((R : ℝ) ^ 3)⁻¹ * ∑ i ∈ Finset.Icc (-((B * R : ℕ) : ℤ)) ((B * R : ℕ) : ℤ) ×ˢ
        Finset.Icc (-((B * R : ℕ) : ℤ)) ((B * R : ℕ) : ℤ) ×ˢ
          Finset.Icc (-((B * R : ℕ) : ℤ)) ((B * R : ℕ) : ℤ), φ i ≤
      (2 * (B : ℝ) + 1) ^ 3 * c := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hcard : (Finset.Icc (-((B * R : ℕ) : ℤ)) ((B * R : ℕ) : ℤ)).card = 2 * (B * R) + 1 := by
    rw [Int.card_Icc]
    omega
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ φ c fun i _ => hφ i)
    (by positivity)).trans ?_
  rw [Finset.card_product, Finset.card_product, hcard, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hc
  rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
  have hle : (2 * ((B : ℝ) * R) + 1) ≤ R * (2 * (B : ℝ) + 1) := by nlinarith
  calc (((2 * (B * R) + 1) * ((2 * (B * R) + 1) * (2 * (B * R) + 1)) : ℕ) : ℝ)
      = (2 * ((B : ℝ) * R) + 1) ^ 3 := by push_cast; ring
    _ ≤ (R * (2 * (B : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ (by positivity) hle 3

/-- Characteristic functions are Lipschitz for the `L²` distance. -/
private lemma norm_charFun_sub_le_h24 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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

/-! ### The theorem -/

/-- **The thermal joint limit, and rounding of `ξ_k` to `R_k`** (standalone, Section 2).

1. Let `X_k` be almost surely linear random fields under laws `P_k` and `P0_k`, with uniform
 exponential moments of every real order. Suppose that under `P0_k` the characteristic functionals
 converge to that of `X₀`, and that the characteristic functional under `P_k` differs from that of
 `P0_k` tilted by `exp (u X_k(η_M))` by at most `e_M`, where `e_M → 0` and `e_M` does not depend
 on `k`. Then
 (a) for each `M` the tilted characteristic functionals converge as `k → ∞`;
 (b) the characteristic functionals under `P_k` converge as `k → ∞`, and the limits in (a)
 converge as `M → ∞` to the same functional `charFn_lim`;
 (c) for every almost surely linear field `X` with characteristic functional `charFn_lim`, all
 joint characteristic functions, joint moments and centered log-Laplace transforms of `X_k` under
 `P_k` converge to those of `X`.
2. Let `R_k / ξ_k → 1` and `S_{R_k} / S_{ξ_k} → 1`, and let `f` be continuous with support in
 `[-L, L]³`. Put `f_k x = (S_{R_k} / S_{ξ_k}) f((R_k / ξ_k) x)`. If the smears of continuous
 functions supported in a box are square-integrable and satisfy the second-moment bound
 `E[X_k(g)²] ≤ C (‖g‖²_{L², mesh} + ‖g‖²_{L¹, mesh})`, then `E[(X_k(f_k) - X_k(f))²] → 0`, and the
 difference of the characteristic functions of `X_k(f_k)` and `X_k(f)` tends to `0`.
 Square-integrability is a separate hypothesis because the integral of a function that is not
 integrable is `0` by convention, so the bound alone says nothing about such smears. -/
theorem sec2_g1_connectorB_thermal_joint_limit_and_xi_rounding_proof :
    -- Clause B1: Thermal regime joint charFun & joint-moment convergence (`(K2)`)
    (∀ {Test : Type} [AddCommGroup Test] [Module ℝ Test]
      {Ω_k : ℕ → Type} [∀ k, MeasurableSpace (Ω_k k)]
      (P_k P0_k : ∀ k, MeasureTheory.Measure (Ω_k k))
      [∀ k, MeasureTheory.IsProbabilityMeasure (P_k k)]
      [∀ k, MeasureTheory.IsProbabilityMeasure (P0_k k)]
      {Ω₀ : Type} [MeasurableSpace Ω₀]
      (P₀ : MeasureTheory.Measure Ω₀) [MeasureTheory.IsProbabilityMeasure P₀]
      (X_k : ∀ k, Test → Ω_k k → ℝ)
      (X₀ : Test → Ω₀ → ℝ)
      (u : ℝ) (η : ℕ → Test),
      -- Measurability & a.e. linearity
      (∀ k f, Measurable (X_k k f)) →
      (∀ f, Measurable (X₀ f)) →
      (∀ k (a b : ℝ) (f g : Test),
        (fun ω => X_k k (a • f + b • g) ω) =ᵐ[P_k k] (fun ω => a * X_k k f ω + b * X_k k g ω)) →
      (∀ k (a b : ℝ) (f g : Test),
        (fun ω => X_k k (a • f + b • g) ω) =ᵐ[P0_k k] (fun ω => a * X_k k f ω + b * X_k k g ω)) →
      (∀ (a b : ℝ) (f g : Test),
        (fun ω => X₀ (a • f + b • g) ω) =ᵐ[P₀] (fun ω => a * X₀ f ω + b * X₀ g ω)) →
      -- `[Hot, Theorem 1.1]`: zero-field characteristic functional convergence
      (∀ f : Test, Filter.Tendsto
        (fun k => ∫ ω, Complex.exp (Complex.I * (X_k k f ω : ℂ)) ∂(P0_k k))
        Filter.atTop
        (nhds (∫ ω, Complex.exp (Complex.I * (X₀ f ω : ℂ)) ∂P₀))) →
      -- Uniform exponential moments of all real orders under `P0_k` and `P_k`
      (∀ (f : Test) (a : ℝ), ∃ M : ℝ, ∀ k : ℕ,
        MeasureTheory.Integrable (fun ω => Real.exp (a * X_k k f ω)) (P0_k k) ∧
        ∫ ω, Real.exp (a * X_k k f ω) ∂(P0_k k) ≤ M) →
      (∀ (f : Test) (a : ℝ), ∃ M : ℝ, ∀ k : ℕ,
        MeasureTheory.Integrable (fun ω => Real.exp (a * X_k k f ω)) (P_k k) ∧
        ∫ ω, Real.exp (a * X_k k f ω) ∂(P_k k) ≤ M) →
      -- Uniform cutoff error between `P_k` and the `M`-cutoff tilt of `P0_k` (from Step 3 Clause 4)
      let charFn_k : ℕ → Test → ℂ := fun k f =>
        ∫ ω, Complex.exp (Complex.I * (X_k k f ω : ℂ)) ∂(P_k k)
      let charFn_k_M : ℕ → ℕ → Test → ℂ := fun k M f =>
        (∫ ω, Complex.exp (Complex.I * (X_k k f ω : ℂ)) *
          ((Real.exp (u * X_k k (η M) ω) : ℝ) : ℂ) ∂(P0_k k)) /
        ((∫ ω, Real.exp (u * X_k k (η M) ω) ∂(P0_k k) : ℝ) : ℂ)
      let charFn_lim_M : ℕ → Test → ℂ := fun M f =>
        (∫ ω, Complex.exp (Complex.I * (X₀ f ω : ℂ)) *
          ((Real.exp (u * X₀ (η M) ω) : ℝ) : ℂ) ∂P₀) /
        ((∫ ω, Real.exp (u * X₀ (η M) ω) ∂P₀ : ℝ) : ℂ)
      (∀ f : Test, ∃ e : ℕ → ℝ, Filter.Tendsto e Filter.atTop (nhds 0) ∧
        ∀ k M : ℕ, ‖charFn_k k f - charFn_k_M k M f‖ ≤ e M) →
      -- Conclusions (independent of any continuity theorem):
      -- (1) Fixed-cutoff convergence `charFn_k_M k M f → charFn_lim_M M f`
      (∀ M f, Filter.Tendsto (fun k => charFn_k_M k M f) Filter.atTop (nhds (charFn_lim_M M f))) ∧
      -- (2) Pointwise limit `charFn_lim f` of BOTH `charFn_k k f` and `charFn_lim_M M f`
      (∃ charFn_lim : Test → ℂ,
        (∀ f, Filter.Tendsto (fun k => charFn_k k f) Filter.atTop (nhds (charFn_lim f))) ∧
        (∀ f, Filter.Tendsto (fun M => charFn_lim_M M f) Filter.atTop (nhds (charFn_lim f))) ∧
        -- (3) Given any limit probability space `(Ω, P, X)` realizing `charFn_lim`
        -- (supplied by the nuclear Schwartz continuity theorem), ALL joint charFns, joint moments,
        -- and log-Laplace transforms converge
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure P] (X : Test → Ω → ℝ),
          (∀ f, Measurable (X f)) →
          (∀ (a b : ℝ) (f g : Test),
            (fun ω => X (a • f + b • g) ω) =ᵐ[P] (fun ω => a * X f ω + b * X g ω)) →
          (∀ f, ∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂P = charFn_lim f) →
          (∀ (d : ℕ) (g : Fin d → Test) (t : Fin d → ℝ),
            Filter.Tendsto
              (fun k => ∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_k k (g l) ω : ℝ) : ℂ)) ∂(P_k k))
              Filter.atTop
              (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X (g l) ω : ℝ) : ℂ)) ∂P))) ∧
          (∀ (d : ℕ) (g : Fin d → Test),
            Filter.Tendsto
              (fun k => ∫ ω, ∏ l : Fin d, X_k k (g l) ω ∂(P_k k))
              Filter.atTop
              (nhds (∫ ω, ∏ l : Fin d, X (g l) ω ∂P))) ∧
          (∀ f : Test,
            Filter.Tendsto
              (fun k => Real.log (∫ ω, Real.exp (X_k k f ω - ∫ ω', X_k k f ω' ∂(P_k k)) ∂(P_k k)))
              Filter.atTop
              (nhds (Real.log (∫ ω, Real.exp (X f ω - ∫ ω', X f ω' ∂P) ∂P)))))) ∧
    -- Clause B2: Rounding `ξ_k` to `R_k` (`P256–261`) under the `(K3)` second-moment bound
    (∀ {Ω_k : ℕ → Type} [∀ k, MeasurableSpace (Ω_k k)]
      (P_k : ∀ k, MeasureTheory.Measure (Ω_k k))
      [∀ k, MeasureTheory.IsProbabilityMeasure (P_k k)]
      (R : ℕ → ℕ) (ξ S_R S_ξ : ℕ → ℝ) (C_K3 : ℝ)
      (X_k : ∀ k, ((ℝ × ℝ × ℝ) → ℝ) → Ω_k k → ℝ),
      (∀ k, 1 ≤ R k) → (∀ k, 0 < ξ k) → (∀ k, 0 < S_R k) → (∀ k, 0 < S_ξ k) → 0 ≤ C_K3 →
      Filter.Tendsto R Filter.atTop Filter.atTop →
      Filter.Tendsto (fun k => (R k : ℝ) / ξ k) Filter.atTop (nhds 1) →
      Filter.Tendsto (fun k => S_R k / S_ξ k) Filter.atTop (nhds 1) →
      (∀ k f, Measurable (X_k k f)) →
      (∀ (k B : ℕ) (f g : (ℝ × ℝ × ℝ) → ℝ),
        (∀ x : ℝ × ℝ × ℝ, (B : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → f x = 0) →
        (∀ x : ℝ × ℝ × ℝ, (B : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
        (fun ω => X_k k (fun x => f x - g x) ω) =ᵐ[P_k k] (fun ω => X_k k f ω - X_k k g ω)) →
      let cubePts : ℕ → Finset (ℤ × ℤ × ℤ) := fun r =>
        Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)
      let meshL2 : ℕ → ℕ → ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun k B g =>
        ((R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ cubePts (B * R k),
          (g ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)) ^ 2
      let meshL1 : ℕ → ℕ → ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun k B g =>
        ((R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ cubePts (B * R k),
          |g ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)|
      -- square-integrability of these smears (without it the bound `(K3)` on the integral is vacuous)
      (∀ (k B : ℕ) (g : (ℝ × ℝ × ℝ) → ℝ), Continuous g →
        (∀ x : ℝ × ℝ × ℝ, (B : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
        MeasureTheory.Integrable (fun ω => (X_k k g ω) ^ 2) (P_k k)) →
      -- `(K3)` second-moment bound for continuous tests supported in `[-B, B]³`
      (∀ (k B : ℕ) (g : (ℝ × ℝ × ℝ) → ℝ), Continuous g →
        (∀ x : ℝ × ℝ × ℝ, (B : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
        ∫ ω, (X_k k g ω) ^ 2 ∂(P_k k) ≤ C_K3 * (meshL2 k B g + (meshL1 k B g) ^ 2)) →
      ∀ (L : ℕ) (f : (ℝ × ℝ × ℝ) → ℝ), 1 ≤ L → Continuous f →
        (∀ x : ℝ × ℝ × ℝ, (L : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → f x = 0) →
        let f_dil : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
          (S_R k / S_ξ k) * f ((R k : ℝ) / ξ k * x.1, (R k : ℝ) / ξ k * x.2.1, (R k : ℝ) / ξ k * x.2.2)
        Filter.Tendsto (fun k => ∫ ω, (X_k k (f_dil k) ω - X_k k f ω) ^ 2 ∂(P_k k))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k =>
          (∫ ω, Complex.exp (Complex.I * (X_k k (f_dil k) ω : ℂ)) ∂(P_k k)) -
          (∫ ω, Complex.exp (Complex.I * (X_k k f ω : ℂ)) ∂(P_k k)))
          Filter.atTop (nhds 0)) := by
  constructor
  · intro Test _ _ Ω_k _ P_k P0_k _ _ Ω₀ _ P₀ _ X_k X₀ u η hmeas hmeas₀ hlinP hlinP0 hlin₀ hchar0
      hexp0 hexpP charFn_k charFn_k_M charFn_lim_M hcut
    have hfixed : ∀ M f, Tendsto (fun k => charFn_k_M k M f) atTop (nhds (charFn_lim_M M f)) :=
      fun M f => tilted_charFun_tendsto_h24 P0_k P₀ X_k X₀ u (η M) f hmeas hmeas₀ hlinP0 hlin₀
        hchar0 hexp0
    have hlimits : ∀ f, ∃ z : ℂ, Tendsto (fun k => charFn_k k f) atTop (nhds z) ∧
        Tendsto (fun M => charFn_lim_M M f) atTop (nhds z) := by
      intro f
      obtain ⟨e, he, hcutf⟩ := hcut f
      exact cutoff_limits_agree_h24 (fun k => charFn_k k f) (fun k M => charFn_k_M k M f)
        (fun M => charFn_lim_M M f) e he hcutf fun M => hfixed M f
    choose charFn_lim hlim_k hlim_M using hlimits
    refine ⟨hfixed, charFn_lim, hlim_k, hlim_M, ?_⟩
    intro Ω _ P _ X hX hXlin hXchar
    have hjoint : ∀ (d : ℕ) (g : Fin d → Test) (t : Fin d → ℝ),
        Tendsto
          (fun k => ∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_k k (g l) ω : ℝ) : ℂ))
            ∂(P_k k)) atTop
          (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X (g l) ω : ℝ) : ℂ)) ∂P)) := by
      intro d g t
      rw [integral_cexp_sum_h24 hXlin g t, hXchar]
      exact (hlim_k _).congr fun k => (integral_cexp_sum_h24 (hlinP k) g t).symm
    refine ⟨hjoint, fun d g => ?_, fun f => ?_⟩
    · have key := ((charFun_expMom_to_moments_var_logLaplace_proof P_k P
        (fun k ω l => X_k k (g l) ω) (fun ω l => X (g l) ω)
        (fun k => (Measurable.of_eval fun l => hmeas k (g l)).aemeasurable)
        (Measurable.of_eval fun l => hX (g l)).aemeasurable
        (hjoint d g) fun l a => hexpP (g l) a).2.2.2.1 fun _ => 1).2.2
      simpa only [pow_one] using key
    · have key := ((charFun_expMom_to_moments_var_logLaplace_proof (d := 1) P_k P
        (fun k ω _ => X_k k f ω) (fun ω _ => X f ω)
        (fun k => (Measurable.of_eval fun _ => hmeas k f).aemeasurable)
        (Measurable.of_eval fun _ => hX f).aemeasurable
        (hjoint 1 fun _ => f) fun _ a => hexpP f a).2.2.2.2.2 fun _ => 1).2.2.2
      simpa only [Fin.sum_univ_one, one_mul] using key
  · intro Ω_k _ P_k _ R ξ S_R S_ξ C_K3 X_k hR _ _ _ hC _ hRξ hS hmeas hlin cubePts meshL2 meshL1
      hint hK3 L f _ hf hsupp f_dil
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hdil_cont : ∀ k, Continuous (f_dil k) := fun k => by
      change Continuous fun x : ℝ × ℝ × ℝ =>
        (S_R k / S_ξ k) * f ((R k : ℝ) / ξ k * x.1, (R k : ℝ) / ξ k * x.2.1, (R k : ℝ) / ξ k * x.2.2)
      fun_prop
    -- from some `k` on, both functions vanish outside the box `[-2 L, 2 L]³`
    have hbox : ∀ᶠ k in atTop,
        (∀ x : ℝ × ℝ × ℝ, ((2 * L : ℕ) : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → f_dil k x = 0) ∧
        (∀ x : ℝ × ℝ × ℝ, ((2 * L : ℕ) : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → f x = 0) := by
      filter_upwards [hRξ.eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num)] with k hk
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      exact ⟨fun x hx => dilation_eq_zero_h24 hk hsupp x hx, fun x hx => hsupp x (by linarith)⟩
    -- the difference of the smears is the smear of the difference
    have hdiff : ∀ᶠ k in atTop,
        Integrable (fun ω => (X_k k (f_dil k) ω - X_k k f ω) ^ 2) (P_k k) ∧
        ∫ ω, (X_k k (f_dil k) ω - X_k k f ω) ^ 2 ∂(P_k k) ≤
          C_K3 * (meshL2 k (2 * L) (fun x => f_dil k x - f x) +
            (meshL1 k (2 * L) (fun x => f_dil k x - f x)) ^ 2) := by
      filter_upwards [hbox] with k hk
      have hzero : ∀ x : ℝ × ℝ × ℝ, ((2 * L : ℕ) : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) →
          f_dil k x - f x = 0 := fun x hx => by rw [hk.1 x hx, hk.2 x hx, sub_zero]
      have hae : (fun ω => (X_k k (fun x => f_dil k x - f x) ω) ^ 2) =ᵐ[P_k k]
          fun ω => (X_k k (f_dil k) ω - X_k k f ω) ^ 2 := by
        filter_upwards [hlin k (2 * L) (f_dil k) f hk.1 hk.2] with ω hω
        rw [hω]
      refine ⟨(hint k (2 * L) _ ((hdil_cont k).sub hf) hzero).congr hae, ?_⟩
      rw [← integral_congr_ae hae]
      exact hK3 k (2 * L) _ ((hdil_cont k).sub hf) hzero
    have hsq : Tendsto (fun k => ∫ ω, (X_k k (f_dil k) ω - X_k k f ω) ^ 2 ∂(P_k k)) atTop
        (nhds 0) := by
      refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun k =>
        hc.trans_le (integral_nonneg fun ω => sq_nonneg _), fun δ hδ => ?_⟩
      set K : ℝ := (2 * ((2 * L : ℕ) : ℝ) + 1) ^ 3
      have hsmall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          C_K3 * (K * ε ^ 2 + (K * ε) ^ 2) < δ := by
        have hcont : Continuous fun ε : ℝ => C_K3 * (K * ε ^ 2 + (K * ε) ^ 2) := by fun_prop
        exact ((hcont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const hδ
      obtain ⟨ε, hεδ, hε⟩ := (hsmall.and self_mem_nhdsWithin).exists
      have hε0 : (0 : ℝ) < ε := hε
      filter_upwards [hdiff, dilation_uniformly_close_h24 hRξ hS hL hf hsupp hε0] with k hk hclose
      refine (hk.2.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC)).trans_lt hεδ
      · exact mesh_sum_le_h24 (hR k) (2 * L) _ (sq_nonneg ε) fun i =>
          sq_le_sq.2 ((hclose _).trans (le_abs_self ε))
      · refine pow_le_pow_left₀ (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ => abs_nonneg _)) ?_ 2
        exact mesh_sum_le_h24 (hR k) (2 * L) _ hε0.le fun i => hclose _
    refine ⟨hsq, ?_⟩
    refine squeeze_zero_norm' ?_ (by simpa only [Real.sqrt_zero] using hsq.sqrt)
    filter_upwards [hdiff] with k hk
    exact norm_charFun_sub_le_h24 (P_k k) (hmeas k (f_dil k)) (hmeas k f) hk.1

end IsingStableParticles.Proofs
