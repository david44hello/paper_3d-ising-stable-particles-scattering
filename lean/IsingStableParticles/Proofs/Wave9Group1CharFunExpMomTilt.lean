-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators
open Filter MeasureTheory Topology

/-!
# Section 2 Step 1 (Standalone Probability Theorem): Joint Characteristic Functions + Uniform Exponential Moments

A standalone probability module (independent of Ising models) supplying the probability engine
behind `cutoff_R_tendsto`, `var_R_tendsto`, `logLaplace_R_tendsto`, and
`uniform_integrability_moments` in Section 2 (Theorem 2.1):

1. **`charFun_expMom_to_moments_var_logLaplace_proof`**:
 Given random vectors `X k : Ω k → Fin d → ℝ` and `X_lim : Ω_lim → Fin d → ℝ` (`AEMeasurable`)
 with pointwise convergent joint characteristic functions and uniform coordinate exponential
 moments of every real order (with NO moment assumption on `X_lim`), derives:
 - `(a)` Automatic uniform joint `ℓ¹`-exponential integrability passing to `X_lim`,
 - `(b1, b2)` Master convergence `E_k[g(X_k)] → E_lim[g(X_lim)]` (with integrability) for every
 continuous exponentially-bounded `g : (Fin d → ℝ) → ℂ` or `ℝ`,
 - `(c)` Convergence of all mixed moments `E_k[∏ X_{k,i}^{m_i}] → E_lim[∏ X_{lim,i}^{m_i}]`,
 - `(d)` Convergence of all covariances and variances,
 - `(e)` Positivity and convergence of uncentered and centered log-Laplace transforms.

2. **`charFun_expMom_tilted_law_tendsto_proof`**:
 Given random pairs `(Y k : Ω k → Fin d → ℝ, Z k : Ω k → ℝ)` converging in joint characteristic
 function to `(Y_lim, Z_lim)` with uniform exponential moments of all real orders and any real
 tilt sequence `u k → u_lim`, derives:
 - `(a)` Positivity and convergence of the normalizing constants `E_k[exp(u_k Z_k)] → E_lim[exp(u_lim Z_lim)] > 0`,
 - `(b1, b2)` Convergence of tilted expectations of every continuous exponentially-bounded `g(Y_k)`,
 - `(c)` Convergence of tilted joint characteristic functions,
 - `(d)` Convergence of all tilted mixed moments.
-/

/-! ### Part 1: Elementary Real & Exponential Inequalities -/

private lemma exp_mul_abs_le_sum_g1 (a x : ℝ) (_ha : 0 ≤ a) :
    Real.exp (a * |x|) ≤ Real.exp (a * x) + Real.exp ((-a) * x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos ((-a) * x)]
  · rw [abs_of_nonpos hx, show a * -x = (-a) * x by ring]
    linarith [Real.exp_pos (a * x)]

private lemma exp_mul_sum_abs_le_avg_g1 {d : ℕ} (hd : 0 < d) (a : ℝ) (x : Fin d → ℝ) :
    Real.exp (a * ∑ i : Fin d, |x i|) ≤
      ((d : ℝ)⁻¹) * ∑ i : Fin d, Real.exp ((d : ℝ) * a * |x i|) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsum_w : ∑ _i : Fin d, (d : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hd_pos.ne'
  have hconv := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := fun _ : Fin d => (d : ℝ)⁻¹) (p := fun i : Fin d => (d : ℝ) * a * |x i|)
    (fun _ _ => inv_nonneg.mpr hd_pos.le) hsum_w (fun _ _ => Set.mem_univ _)
  have harg : (∑ i : Fin d, (d : ℝ)⁻¹ • ((d : ℝ) * a * |x i|)) = a * ∑ i : Fin d, |x i| := by
    simp only [smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hd_pos.ne']
  rw [harg] at hconv
  simpa only [smul_eq_mul, Finset.mul_sum] using hconv

private lemma abs_exp_sub_one_le_g1 (a : ℝ) :
    |Real.exp a - 1| ≤ |a| * Real.exp |a| := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ha))]
    have h1 : -a + 1 ≤ Real.exp (-a) := Real.add_one_le_exp (-a)
    have h2 : (-a + 1) * Real.exp a ≤ Real.exp (-a) * Real.exp a :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos a).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  · rw [abs_of_nonpos ha, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ha))]
    have h1 : a + 1 ≤ Real.exp a := Real.add_one_le_exp a
    have h2 : (1 : ℝ) ≤ Real.exp (-a) := Real.one_le_exp (neg_nonneg.mpr ha)
    have h3 : -a ≤ -a * Real.exp (-a) := le_mul_of_one_le_right (neg_nonneg.mpr ha) h2
    linarith

private lemma pow_le_factorial_mul_exp_g1 (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ n ≤ (n.factorial : ℝ) * Real.exp r := by
  have hsum := Real.sum_le_exp_of_nonneg hr (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hterm : r ^ n / (n.factorial : ℝ) ≤ Real.exp r :=
    le_trans (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hr i) (Nat.cast_nonneg _)) hmem) hsum
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact (div_le_iff₀ hfac_pos).mp hterm |>.trans_eq (mul_comm _ _)

private lemma abs_prod_pow_le_exp_g1 {d : ℕ} (m : Fin d → ℕ) (x : Fin d → ℝ) :
    |∏ i : Fin d, (x i) ^ (m i)| ≤
      (((∑ i : Fin d, m i).factorial : ℝ)) * Real.exp (∑ i : Fin d, |x i|) := by
  let S : ℝ := ∑ i : Fin d, |x i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg (x i)
  have hprod : |∏ i : Fin d, (x i) ^ (m i)| ≤ S ^ (∑ i : Fin d, m i) := by
    rw [Finset.abs_prod]
    have haux : ∀ s : Finset (Fin d),
        (∏ i ∈ s, |(x i) ^ (m i)|) ≤ S ^ (∑ i ∈ s, m i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, abs_pow]
        have ha_le : |x a| ^ m a ≤ S ^ m a :=
          pow_le_pow_left₀ (abs_nonneg _)
            (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ a)) _
        exact mul_le_mul ha_le ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) (pow_nonneg hS _)
    exact haux Finset.univ
  exact hprod.trans (pow_le_factorial_mul_exp_g1 (∑ i : Fin d, m i) hS)

private lemma integral_exp_pos_of_integrable_g1
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf_meas : AEMeasurable f P)
    (hf_int : Integrable (fun ω => Real.exp (f ω)) P) :
    0 < ∫ ω, Real.exp (f ω) ∂P := by
  have hnonneg : 0 ≤ᵐ[P] fun ω => Real.exp (f ω) := ae_of_all P fun ω => (Real.exp_pos _).le
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hf_int.aestronglyMeasurable]
  refine ENNReal.toReal_pos ?_ ?_
  · intro hzero
    have hae : (fun ω => ENNReal.ofReal (Real.exp (f ω))) =ᵐ[P] 0 :=
      (lintegral_eq_zero_iff' (hf_meas.exp.ennreal_ofReal)).mp hzero
    have : (ae P).NeBot := inferInstance
    obtain ⟨ω, hω⟩ := hae.exists
    have hpos : (0 : ℝ) < Real.exp (f ω) := Real.exp_pos _
    have hle : Real.exp (f ω) ≤ 0 := ENNReal.ofReal_eq_zero.mp hω
    linarith
  · exact (hasFiniteIntegral_iff_ofReal hnonneg).mp hf_int.hasFiniteIntegral |>.ne

/-! ### Part 2: Weak Convergence on `Fin d → ℝ` from Joint Characteristic Functions -/

private lemma weak_tendsto_of_charFun_fin_g1
    {d : ℕ}
    {Ω : ℕ → Type*} {mΩ : ∀ k, MeasurableSpace (Ω k)}
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    {Ω_lim : Type*} {mΩ_lim : MeasurableSpace Ω_lim}
    (P_lim : Measure Ω_lim) [IsProbabilityMeasure P_lim]
    (X : ∀ k, Ω k → Fin d → ℝ) (X_lim : Ω_lim → Fin d → ℝ)
    (hX_meas : ∀ k, AEMeasurable (X k) (P k))
    (hX_lim_meas : AEMeasurable X_lim P_lim)
    (hchar : ∀ t : Fin d → ℝ,
      Tendsto
        (fun k => ∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X k ω i : ℝ) : ℂ)) ∂(P k))
        atTop
        (nhds (∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X_lim ω i : ℝ) : ℂ)) ∂P_lim))) :
    (∀ (g : (Fin d → ℝ) → ℝ) (B : ℝ), Continuous g → (∀ x, |g x| ≤ B) →
      Tendsto (fun k => ∫ ω, g (X k ω) ∂(P k)) atTop (nhds (∫ ω, g (X_lim ω) ∂P_lim))) ∧
    (∀ (g : (Fin d → ℝ) → ℂ) (B : ℝ), Continuous g → (∀ x, ‖g x‖ ≤ B) →
      Tendsto (fun k => ∫ ω, g (X k ω) ∂(P k)) atTop (nhds (∫ ω, g (X_lim ω) ∂P_lim))) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let Y : ∀ k, Ω k → EuclideanSpace ℝ (Fin d) := fun k ω => e.symm (X k ω)
  let Y_lim : Ω_lim → EuclideanSpace ℝ (Fin d) := fun ω => e.symm (X_lim ω)
  have hY_meas : ∀ k, AEMeasurable (Y k) (P k) := fun k => e.symm.continuous.measurable.comp_aemeasurable (hX_meas k)
  have hY_lim_meas : AEMeasurable Y_lim P_lim := e.symm.continuous.measurable.comp_aemeasurable hX_lim_meas
  let μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    fun k => ⟨(P k).map (Y k), ⟨by
      rw [Measure.map_apply_of_aemeasurable (hY_meas k) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  let μ_lim : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨P_lim.map Y_lim, ⟨by
      rw [Measure.map_apply_of_aemeasurable hY_lim_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  have hμ_coe : ∀ k, (μ k : Measure (EuclideanSpace ℝ (Fin d))) = (P k).map (Y k) := fun _ => rfl
  have hμ_lim_coe : (μ_lim : Measure (EuclideanSpace ℝ (Fin d))) = P_lim.map Y_lim := rfl
  have hinner : ∀ (t : EuclideanSpace ℝ (Fin d)) (x : Fin d → ℝ),
      inner ℝ (e.symm x) t = ∑ i : Fin d, t i * x i := by
    intro t x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [RCLike.inner_apply, e]
  have hchar_E : ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (fun k => charFun (μ k : Measure (EuclideanSpace ℝ (Fin d))) t) atTop
        (nhds (charFun (μ_lim : Measure (EuclideanSpace ℝ (Fin d))) t)) := by
    intro t
    have hstep_k : ∀ k, charFun (μ k : Measure (EuclideanSpace ℝ (Fin d))) t =
        ∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X k ω i : ℝ) : ℂ)) ∂(P k) := by
      intro k
      rw [charFun_apply, hμ_coe k, integral_map (hY_meas k)]
      · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        dsimp only [Y]
        rw [hinner t (X k ω), mul_comm]
      · exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).aestronglyMeasurable
    have hstep_lim : charFun (μ_lim : Measure (EuclideanSpace ℝ (Fin d))) t =
        ∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X_lim ω i : ℝ) : ℂ)) ∂P_lim := by
      rw [charFun_apply, hμ_lim_coe, integral_map hY_lim_meas]
      · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        dsimp only [Y_lim]
        rw [hinner t (X_lim ω), mul_comm]
      · exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).aestronglyMeasurable
    simp_rw [hstep_k, hstep_lim]
    exact hchar (fun i => t i)
  have hweak : Tendsto μ atTop (nhds μ_lim) := ProbabilityMeasure.tendsto_of_tendsto_charFun hchar_E
  constructor
  · intro g B hg_cont hg_bd
    let gb : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun y => g (e y), hg_cont.comp e.continuous⟩ (2 * max B 0)
        fun y₁ y₂ => by
          dsimp only [ContinuousMap.coe_mk]
          rw [Real.dist_eq]
          have h1 : |g (e y₁)| ≤ max B 0 := (hg_bd (e y₁)).trans (le_max_left B 0)
          have h2 : |g (e y₂)| ≤ max B 0 := (hg_bd (e y₂)).trans (le_max_left B 0)
          have h3 : |g (e y₁) - g (e y₂)| ≤ |g (e y₁)| + |g (e y₂)| := by
            simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (g (e y₁)) 0 (g (e y₂))
          linarith
    have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) gb
    have heq_k : ∀ k, (∫ y, gb y ∂(μ k : Measure (EuclideanSpace ℝ (Fin d)))) = ∫ ω, g (X k ω) ∂(P k) := by
      intro k
      rw [hμ_coe k, integral_map (hY_meas k) gb.continuous.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp [gb, Y]
    have heq_lim : (∫ y, gb y ∂(μ_lim : Measure (EuclideanSpace ℝ (Fin d)))) = ∫ ω, g (X_lim ω) ∂P_lim := by
      rw [hμ_lim_coe, integral_map hY_lim_meas gb.continuous.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp [gb, Y_lim]
    simpa only [heq_k, heq_lim] using hlim
  · intro g B hg_cont hg_bd
    let gb : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℂ :=
      BoundedContinuousFunction.mkOfBound ⟨fun y => g (e y), hg_cont.comp e.continuous⟩ (2 * max B 0)
        fun y₁ y₂ => by
          dsimp only [ContinuousMap.coe_mk]
          rw [dist_eq_norm]
          have h1 : ‖g (e y₁)‖ ≤ max B 0 := (hg_bd (e y₁)).trans (le_max_left B 0)
          have h2 : ‖g (e y₂)‖ ≤ max B 0 := (hg_bd (e y₂)).trans (le_max_left B 0)
          exact (norm_sub_le (g (e y₁)) (g (e y₂))).trans (by linarith)
    have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ |>.mp hweak) gb
    have heq_k : ∀ k, (∫ y, gb y ∂(μ k : Measure (EuclideanSpace ℝ (Fin d)))) = ∫ ω, g (X k ω) ∂(P k) := by
      intro k
      rw [hμ_coe k, integral_map (hY_meas k) gb.continuous.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp [gb, Y]
    have heq_lim : (∫ y, gb y ∂(μ_lim : Measure (EuclideanSpace ℝ (Fin d)))) = ∫ ω, g (X_lim ω) ∂P_lim := by
      rw [hμ_lim_coe, integral_map hY_lim_meas gb.continuous.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp [gb, Y_lim]
    simpa only [heq_k, heq_lim] using hlim

/-! ### Part 3: Theorem 1 — Joint Characteristic Functions + Exponential Moments → Moments, Variances & Log-Laplace -/

/-- Section 2 Step 1, Theorem 1 (standalone probability):
Let `X k : Ω k → Fin d → ℝ` (`k : ℕ`) and `X_lim : Ω_lim → Fin d → ℝ` be measurable random vectors
on probability spaces `(Ω k, P k)` and `(Ω_lim, P_lim)`. Suppose:
1. Joint characteristic functions converge pointwise:
 `∀ t : Fin d → ℝ, E_k[exp(i ∑ t_j X_k,j)] → E_lim[exp(i ∑ t_j X_lim,j)]`.
2. Every coordinate has uniform exponential moments of all real orders:
 `∀ i a, ∃ M, ∀ k, Integrable (exp(a X_k,i)) (P k) ∧ E_k[exp(a X_k,i)] ≤ M`.

Then:
- **(a) Automatic joint exponential integrability** for `X k` (uniformly) AND for the limit `X_lim`;
- **(b) Master convergence** for every continuous exponentially-bounded `g : (Fin d → ℝ) → ℂ`
 (and `g : (Fin d → ℝ) → ℝ`): integrability under `P k` and `P_lim` and `E_k[g(X_k)] → E_lim[g(X_lim)]`;
- **(c) All mixed moments converge:** `∀ m : Fin d → ℕ`, integrability and `E_k[∏ X_k,i^{m i}] → E_lim[∏ X_lim,i^{m i}]`;
- **(d) Means, covariances, and variances converge** for all `i, j : Fin d`;
- **(e) Uncentered and centered log-Laplace transforms converge** for all `t : Fin d → ℝ`
 (with strictly positive Laplace transforms under `P k` and `P_lim`). -/
theorem charFun_expMom_to_moments_var_logLaplace_proof
    {d : ℕ}
    {Ω : ℕ → Type*} {mΩ : ∀ k, MeasurableSpace (Ω k)}
    (P : ∀ k, MeasureTheory.Measure (Ω k)) [∀ k, MeasureTheory.IsProbabilityMeasure (P k)]
    {Ω_lim : Type*} {mΩ_lim : MeasurableSpace Ω_lim}
    (P_lim : MeasureTheory.Measure Ω_lim) [MeasureTheory.IsProbabilityMeasure P_lim]
    (X : ∀ k, Ω k → Fin d → ℝ) (X_lim : Ω_lim → Fin d → ℝ)
    (hX_meas : ∀ k, AEMeasurable (X k) (P k))
    (hX_lim_meas : AEMeasurable X_lim P_lim)
    (hchar : ∀ t : Fin d → ℝ,
      Filter.Tendsto
        (fun k => ∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X k ω i : ℝ) : ℂ)) ∂(P k))
        Filter.atTop
        (nhds (∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X_lim ω i : ℝ) : ℂ)) ∂P_lim)))
    (hexp : ∀ (i : Fin d) (a : ℝ), ∃ M : ℝ, ∀ k : ℕ,
      MeasureTheory.Integrable (fun ω => Real.exp (a * X k ω i)) (P k) ∧
      ∫ ω, Real.exp (a * X k ω i) ∂(P k) ≤ M) :
    (∀ a : ℝ, 0 ≤ a → ∃ M : ℝ,
      (∀ k : ℕ,
        MeasureTheory.Integrable (fun ω => Real.exp (a * ∑ i : Fin d, |X k ω i|)) (P k) ∧
        ∫ ω, Real.exp (a * ∑ i : Fin d, |X k ω i|) ∂(P k) ≤ M) ∧
      MeasureTheory.Integrable (fun ω => Real.exp (a * ∑ i : Fin d, |X_lim ω i|)) P_lim ∧
      ∫ ω, Real.exp (a * ∑ i : Fin d, |X_lim ω i|) ∂P_lim ≤ M) ∧
    (∀ (g : (Fin d → ℝ) → ℂ) (C α : ℝ),
      Continuous g → 0 ≤ C → 0 ≤ α →
      (∀ x : Fin d → ℝ, ‖g x‖ ≤ C * Real.exp (α * ∑ i : Fin d, |x i|)) →
      (∀ k : ℕ, MeasureTheory.Integrable (fun ω => g (X k ω)) (P k)) ∧
      MeasureTheory.Integrable (fun ω => g (X_lim ω)) P_lim ∧
      Filter.Tendsto (fun k => ∫ ω, g (X k ω) ∂(P k)) Filter.atTop
        (nhds (∫ ω, g (X_lim ω) ∂P_lim))) ∧
    (∀ (g : (Fin d → ℝ) → ℝ) (C α : ℝ),
      Continuous g → 0 ≤ C → 0 ≤ α →
      (∀ x : Fin d → ℝ, |g x| ≤ C * Real.exp (α * ∑ i : Fin d, |x i|)) →
      (∀ k : ℕ, MeasureTheory.Integrable (fun ω => g (X k ω)) (P k)) ∧
      MeasureTheory.Integrable (fun ω => g (X_lim ω)) P_lim ∧
      Filter.Tendsto (fun k => ∫ ω, g (X k ω) ∂(P k)) Filter.atTop
        (nhds (∫ ω, g (X_lim ω) ∂P_lim))) ∧
    (∀ m : Fin d → ℕ,
      (∀ k : ℕ, MeasureTheory.Integrable (fun ω => ∏ i : Fin d, (X k ω i) ^ (m i)) (P k)) ∧
      MeasureTheory.Integrable (fun ω => ∏ i : Fin d, (X_lim ω i) ^ (m i)) P_lim ∧
      Filter.Tendsto
        (fun k => ∫ ω, (∏ i : Fin d, (X k ω i) ^ (m i)) ∂(P k))
        Filter.atTop
        (nhds (∫ ω, (∏ i : Fin d, (X_lim ω i) ^ (m i)) ∂P_lim))) ∧
    (∀ i j : Fin d,
      Filter.Tendsto
        (fun k =>
          (∫ ω, X k ω i * X k ω j ∂(P k)) -
            (∫ ω, X k ω i ∂(P k)) * (∫ ω, X k ω j ∂(P k)))
        Filter.atTop
        (nhds ((∫ ω, X_lim ω i * X_lim ω j ∂P_lim) -
          (∫ ω, X_lim ω i ∂P_lim) * (∫ ω, X_lim ω j ∂P_lim))) ∧
      Filter.Tendsto
        (fun k => ∫ ω, (X k ω i - ∫ ω', X k ω' i ∂(P k)) ^ 2 ∂(P k))
        Filter.atTop
        (nhds (∫ ω, (X_lim ω i - ∫ ω', X_lim ω' i ∂P_lim) ^ 2 ∂P_lim))) ∧
    (∀ t : Fin d → ℝ,
      (∀ k : ℕ, 0 < ∫ ω, Real.exp (∑ i : Fin d, t i * X k ω i) ∂(P k)) ∧
      0 < ∫ ω, Real.exp (∑ i : Fin d, t i * X_lim ω i) ∂P_lim ∧
      Filter.Tendsto
        (fun k => Real.log (∫ ω, Real.exp (∑ i : Fin d, t i * X k ω i) ∂(P k)))
        Filter.atTop
        (nhds (Real.log (∫ ω, Real.exp (∑ i : Fin d, t i * X_lim ω i) ∂P_lim))) ∧
      Filter.Tendsto
        (fun k => Real.log (∫ ω,
          Real.exp (∑ i : Fin d, t i * (X k ω i - ∫ ω', X k ω' i ∂(P k))) ∂(P k)))
        Filter.atTop
        (nhds (Real.log (∫ ω,
          Real.exp (∑ i : Fin d, t i * (X_lim ω i - ∫ ω', X_lim ω' i ∂P_lim)) ∂P_lim)))) := by
  obtain ⟨hweak_R, hweak_C⟩ := weak_tendsto_of_charFun_fin_g1 P P_lim X X_lim hX_meas hX_lim_meas hchar
  -- Step (a): Uniform joint `ℓ¹`-exponential moment bound for `X k` AND automatically for `X_lim`
  have hjoint_exp : ∀ a : ℝ, 0 ≤ a → ∃ M : ℝ,
      (∀ k : ℕ,
        Integrable (fun ω => Real.exp (a * ∑ i : Fin d, |X k ω i|)) (P k) ∧
        ∫ ω, Real.exp (a * ∑ i : Fin d, |X k ω i|) ∂(P k) ≤ M) ∧
      Integrable (fun ω => Real.exp (a * ∑ i : Fin d, |X_lim ω i|)) P_lim ∧
      ∫ ω, Real.exp (a * ∑ i : Fin d, |X_lim ω i|) ∂P_lim ≤ M := by
    intro a ha
    have hcont_exp : Continuous (fun x : Fin d → ℝ => Real.exp (a * ∑ i : Fin d, |x i|)) :=
      Real.continuous_exp.comp (continuous_const.mul
        (continuous_finsetSum Finset.univ fun i _ => continuous_abs.comp (continuous_apply i)))
    -- First obtain uniform bound `M` for all `k`
    have hk_unif : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ,
        Integrable (fun ω => Real.exp (a * ∑ i : Fin d, |X k ω i|)) (P k) ∧
        ∫ ω, Real.exp (a * ∑ i : Fin d, |X k ω i|) ∂(P k) ≤ M := by
      by_cases hd : d = 0
      · subst hd
        refine ⟨1, zero_le_one, fun k => ?_⟩
        simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero]
        exact ⟨integrable_const 1, by simp⟩
      · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
        have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        have hda_nonneg : 0 ≤ (d : ℝ) * a := mul_nonneg hd_real_pos.le ha
        choose Mpos hMpos using fun i : Fin d => hexp i ((d : ℝ) * a)
        choose Mneg hMneg using fun i : Fin d => hexp i (-((d : ℝ) * a))
        let M : ℝ := max (((d : ℝ)⁻¹) * ∑ i : Fin d, (Mpos i + Mneg i)) 0
        refine ⟨M, le_max_right _ _, fun k => ?_⟩
        have hdom_int : Integrable (fun ω =>
            ((d : ℝ)⁻¹) * ∑ i : Fin d,
              (Real.exp (((d : ℝ) * a) * X k ω i) + Real.exp ((-((d : ℝ) * a)) * X k ω i))) (P k) :=
          (integrable_finsetSum Finset.univ fun i _ =>
            (hMpos i k).1.add (hMneg i k).1).const_mul _
        have hle_pt : ∀ ω, Real.exp (a * ∑ i : Fin d, |X k ω i|) ≤
            ((d : ℝ)⁻¹) * ∑ i : Fin d,
              (Real.exp (((d : ℝ) * a) * X k ω i) + Real.exp ((-((d : ℝ) * a)) * X k ω i)) := by
          intro ω
          refine (exp_mul_sum_abs_le_avg_g1 hd_pos a (X k ω)).trans ?_
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.mpr hd_real_pos.le)
          exact exp_mul_abs_le_sum_g1 ((d : ℝ) * a) (X k ω i) hda_nonneg
        have hmeas_k : AEStronglyMeasurable (fun ω => Real.exp (a * ∑ i : Fin d, |X k ω i|)) (P k) :=
          (hcont_exp.measurable.comp_aemeasurable (hX_meas k)).aestronglyMeasurable
        have hint_k : Integrable (fun ω => Real.exp (a * ∑ i : Fin d, |X k ω i|)) (P k) :=
          hdom_int.mono' hmeas_k (ae_of_all _ fun ω => by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle_pt ω)
        refine ⟨hint_k, ?_⟩
        calc ∫ ω, Real.exp (a * ∑ i : Fin d, |X k ω i|) ∂(P k)
            ≤ ∫ ω, ((d : ℝ)⁻¹) * ∑ i : Fin d,
                (Real.exp (((d : ℝ) * a) * X k ω i) + Real.exp ((-((d : ℝ) * a)) * X k ω i)) ∂(P k) :=
              integral_mono hint_k hdom_int hle_pt
          _ = ((d : ℝ)⁻¹) * ∑ i : Fin d,
                ((∫ ω, Real.exp (((d : ℝ) * a) * X k ω i) ∂(P k)) +
                 (∫ ω, Real.exp ((-((d : ℝ) * a)) * X k ω i) ∂(P k))) := by
              rw [integral_const_mul, integral_finsetSum]
              · congr 1
                exact Finset.sum_congr rfl fun i _ => integral_add (hMpos i k).1 (hMneg i k).1
              · exact fun i _ => (hMpos i k).1.add (hMneg i k).1
          _ ≤ ((d : ℝ)⁻¹) * ∑ i : Fin d, (Mpos i + Mneg i) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.mpr hd_real_pos.le)
              exact add_le_add (hMpos i k).2 (hMneg i k).2
          _ ≤ M := le_max_left _ _
    obtain ⟨M, hM_nn, hk_bd⟩ := hk_unif
    -- Pass the bound to `X_lim` via bounded truncations + weak convergence + Monotone Convergence
    have htrunc_lim : ∀ n : ℕ,
        ∫ ω, min (Real.exp (a * ∑ i : Fin d, |X_lim ω i|)) (n : ℝ) ∂P_lim ≤ M := by
      intro n
      let g_n : (Fin d → ℝ) → ℝ := fun x => min (Real.exp (a * ∑ i : Fin d, |x i|)) (n : ℝ)
      have hg_cont : Continuous g_n := hcont_exp.min continuous_const
      have hg_bd : ∀ x, |g_n x| ≤ (n : ℝ) := fun x => by
        have hnn : 0 ≤ g_n x := le_min (Real.exp_pos _).le (Nat.cast_nonneg n)
        rw [abs_of_nonneg hnn]
        exact min_le_right _ _
      have htend := hweak_R g_n (n : ℝ) hg_cont hg_bd
      have hle_k : ∀ k : ℕ, ∫ ω, g_n (X k ω) ∂(P k) ≤ M := fun k => by
        have hg_int : Integrable (fun ω => g_n (X k ω)) (P k) :=
          Integrable.of_bound (hg_cont.measurable.comp_aemeasurable (hX_meas k)).aestronglyMeasurable
            (n : ℝ) (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hg_bd _)
        exact (integral_mono hg_int (hk_bd k).1 fun ω => min_le_left _ _).trans (hk_bd k).2
      exact le_of_tendsto htend (Eventually.of_forall hle_k)
    have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (a * ∑ i : Fin d, |X_lim ω i|)) ∂P_lim ≤
        ENNReal.ofReal M := by
      let F : ℕ → Ω_lim → ENNReal := fun n ω =>
        ENNReal.ofReal (min (Real.exp (a * ∑ i : Fin d, |X_lim ω i|)) (n : ℝ))
      have hF_meas : ∀ n, AEMeasurable (F n) P_lim := fun n =>
        ((hcont_exp.min continuous_const).measurable.comp_aemeasurable hX_lim_meas).ennreal_ofReal
      have hF_mono : Monotone F := fun m n hmn ω =>
        ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn))
      have hsup : (fun ω => ENNReal.ofReal (Real.exp (a * ∑ i : Fin d, |X_lim ω i|))) =
          fun ω => ⨆ n : ℕ, F n ω := by
        funext ω
        refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
        obtain ⟨n, hn⟩ := exists_nat_ge (Real.exp (a * ∑ i : Fin d, |X_lim ω i|))
        refine le_trans ?_ (le_iSup (fun m => F m ω) n)
        dsimp only [F]
        rw [min_eq_left hn]
      rw [hsup, lintegral_iSup' hF_meas (ae_of_all _ fun ω m n hmn => hF_mono hmn ω)]
      refine iSup_le fun n => ?_
      have hg_int : Integrable (fun ω => min (Real.exp (a * ∑ i : Fin d, |X_lim ω i|)) (n : ℝ)) P_lim :=
        Integrable.of_bound
          ((hcont_exp.min continuous_const).measurable.comp_aemeasurable hX_lim_meas).aestronglyMeasurable
          (n : ℝ) (ae_of_all _ fun ω => by
            rw [Real.norm_of_nonneg (le_min (Real.exp_pos _).le (Nat.cast_nonneg n))]
            exact min_le_right _ _)
      have hof := ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_of_all _ fun ω => le_min (Real.exp_pos _).le (Nat.cast_nonneg n))
      rw [← hof]
      exact ENNReal.ofReal_le_ofReal (htrunc_lim n)
    have hmeas_lim : AEStronglyMeasurable (fun ω => Real.exp (a * ∑ i : Fin d, |X_lim ω i|)) P_lim :=
      (hcont_exp.measurable.comp_aemeasurable hX_lim_meas).aestronglyMeasurable
    have hfin_lim : HasFiniteIntegral (fun ω => Real.exp (a * ∑ i : Fin d, |X_lim ω i|)) P_lim := by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (Real.exp_pos _).le)]
      exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
    have hint_lim : Integrable (fun ω => Real.exp (a * ∑ i : Fin d, |X_lim ω i|)) P_lim :=
      ⟨hmeas_lim, hfin_lim⟩
    have hint_le_M : ∫ ω, Real.exp (a * ∑ i : Fin d, |X_lim ω i|) ∂P_lim ≤ M := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) hmeas_lim]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq (ENNReal.toReal_ofReal hM_nn)
    exact ⟨M, hk_bd, hint_lim, hint_le_M⟩
  -- Step (b1): Master convergence for continuous exponentially-bounded `g : (Fin d → ℝ) → ℂ`
  have hmaster_C : ∀ (g : (Fin d → ℝ) → ℂ) (C α : ℝ),
      Continuous g → 0 ≤ C → 0 ≤ α →
      (∀ x : Fin d → ℝ, ‖g x‖ ≤ C * Real.exp (α * ∑ i : Fin d, |x i|)) →
      (∀ k : ℕ, Integrable (fun ω => g (X k ω)) (P k)) ∧
      Integrable (fun ω => g (X_lim ω)) P_lim ∧
      Tendsto (fun k => ∫ ω, g (X k ω) ∂(P k)) atTop (nhds (∫ ω, g (X_lim ω) ∂P_lim)) := by
    intro g C α hg_cont hC hα hg_bd
    obtain ⟨Mα, hMα_k, hMα_lim_int, _⟩ := hjoint_exp α hα
    obtain ⟨M1, hM1_k, hM1_lim_int, hM1_lim_bd⟩ := hjoint_exp (α + 1) (by linarith)
    have hM1_nn : 0 ≤ M1 := le_trans (integral_nonneg fun _ => (Real.exp_pos _).le) hM1_lim_bd
    have hint_k : ∀ k, Integrable (fun ω => g (X k ω)) (P k) := fun k =>
      ((hMα_k k).1.const_mul C).mono' (hg_cont.measurable.comp_aemeasurable (hX_meas k)).aestronglyMeasurable
        (ae_of_all _ fun ω => hg_bd (X k ω))
    have hint_lim : Integrable (fun ω => g (X_lim ω)) P_lim :=
      (hMα_lim_int.const_mul C).mono' (hg_cont.measurable.comp_aemeasurable hX_lim_meas).aestronglyMeasurable
        (ae_of_all _ fun ω => hg_bd (X_lim ω))
    refine ⟨hint_k, hint_lim, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    let D : ℝ := C * M1 + 1
    have hD_pos : 0 < D := by positivity
    -- Choose cutoff `R ≥ 1` with `C * Real.exp (-R) * M1 < ε / 3`
    let R : ℝ := max 1 (Real.log (3 * D / ε) + 1)
    have hR_gt : Real.log (3 * D / ε) < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hexpR : Real.exp (-R) * D < ε / 3 := by
      have h1 : 3 * D / ε < Real.exp R := by
        rw [← Real.exp_log (div_pos (by positivity) hε)]
        exact Real.exp_lt_exp.mpr hR_gt
      have h2 : 3 * D < Real.exp R * ε := (div_lt_iff₀ hε).mp h1
      rw [Real.exp_neg]
      have hpos := Real.exp_pos R
      rw [inv_mul_eq_div, div_lt_iff₀ hpos]
      linarith
    have htail_eps : C * Real.exp (-R) * M1 < ε / 3 := by
      have hle : C * M1 ≤ D := by dsimp only [D]; linarith
      have h1 : C * Real.exp (-R) * M1 = Real.exp (-R) * (C * M1) := by ring
      rw [h1]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le) hexpR
    -- Smooth-like continuous cutoff `χ_R(x) = max 0 (min 1 (R + 1 - ∑ |x_i|))`
    let norm1 : (Fin d → ℝ) → ℝ := fun x => ∑ i : Fin d, |x i|
    have hnorm1_cont : Continuous norm1 :=
      continuous_finsetSum Finset.univ fun i _ => continuous_abs.comp (continuous_apply i)
    let χ : (Fin d → ℝ) → ℝ := fun x => max 0 (min 1 (R + 1 - norm1 x))
    have hχ_cont : Continuous χ := continuous_const.max (continuous_const.min (continuous_const.sub hnorm1_cont))
    let g_R : (Fin d → ℝ) → ℂ := fun x => (χ x : ℂ) * g x
    have hgR_cont : Continuous g_R := (Complex.continuous_ofReal.comp hχ_cont).mul hg_cont
    have hgR_bd : ∀ x, ‖g_R x‖ ≤ C * Real.exp (α * (R + 1)) := by
      intro x
      dsimp only [g_R]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hχ_nn : 0 ≤ χ x := le_max_left 0 _
      have hχ_le1 : χ x ≤ 1 := max_le zero_le_one (min_le_left 1 _)
      rw [abs_of_nonneg hχ_nn]
      by_cases hbig : R + 1 ≤ norm1 x
      · have hχ0 : χ x = 0 := by
          dsimp only [χ]
          have : min 1 (R + 1 - norm1 x) ≤ 0 := (min_le_right _ _).trans (by linarith)
          exact max_eq_left this
        rw [hχ0, zero_mul]; positivity
      · push Not at hbig
        calc χ x * ‖g x‖
            ≤ 1 * (C * Real.exp (α * norm1 x)) :=
              mul_le_mul hχ_le1 (hg_bd x) (norm_nonneg _) zero_le_one
          _ = C * Real.exp (α * norm1 x) := one_mul _
          _ ≤ C * Real.exp (α * (R + 1)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbig.le hα)) hC
    -- Pointwise tail estimate `‖g x - g_R x‖ ≤ C * exp(-R) * exp((α + 1) * norm1 x)`
    have htail_pt : ∀ x : Fin d → ℝ,
        ‖g x - g_R x‖ ≤ (C * Real.exp (-R)) * Real.exp ((α + 1) * norm1 x) := by
      intro x
      have hsub : g x - g_R x = ((1 - χ x : ℝ) : ℂ) * g x := by
        dsimp only [g_R]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hχ_nn : 0 ≤ χ x := le_max_left 0 _
      have hχ_le1 : χ x ≤ 1 := max_le zero_le_one (min_le_left 1 _)
      rw [abs_of_nonneg (sub_nonneg.mpr hχ_le1)]
      by_cases hsmall : norm1 x ≤ R
      · have hχ1 : χ x = 1 := by
          dsimp only [χ]
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        rw [hχ1, sub_self, zero_mul]; positivity
      · push Not at hsmall
        have h1_le : (1 : ℝ) ≤ Real.exp (norm1 x - R) := Real.one_le_exp (by linarith)
        calc (1 - χ x) * ‖g x‖
            ≤ 1 * (C * Real.exp (α * norm1 x)) :=
              mul_le_mul (by linarith) (hg_bd x) (norm_nonneg _) zero_le_one
          _ ≤ Real.exp (norm1 x - R) * (C * Real.exp (α * norm1 x)) := by
              rw [one_mul]; exact le_mul_of_one_le_left (by positivity) h1_le
          _ = (C * Real.exp (-R)) * Real.exp ((α + 1) * norm1 x) := by
              rw [show (α + 1) * norm1 x = (norm1 x - R) + R + α * norm1 x by ring]
              rw [Real.exp_add, Real.exp_add]
              have hcancel : Real.exp (-R) * Real.exp R = 1 := by
                rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
              calc Real.exp (norm1 x - R) * (C * Real.exp (α * norm1 x))
                  = C * (Real.exp (-R) * Real.exp R) * Real.exp (norm1 x - R) * Real.exp (α * norm1 x) := by
                    rw [hcancel]; ring
                _ = C * Real.exp (-R) * (Real.exp (norm1 x - R) * Real.exp R * Real.exp (α * norm1 x)) := by ring
    -- Apply weak convergence to `g_R`
    have hweak_gR := Metric.tendsto_atTop.mp (hweak_C g_R (C * Real.exp (α * (R + 1))) hgR_cont hgR_bd)
      (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := hweak_gR
    refine ⟨K, fun k hk => ?_⟩
    have hgR_int_k : Integrable (fun ω => g_R (X k ω)) (P k) :=
      Integrable.of_bound (hgR_cont.measurable.comp_aemeasurable (hX_meas k)).aestronglyMeasurable
        (C * Real.exp (α * (R + 1))) (ae_of_all _ fun ω => hgR_bd _)
    have hgR_int_lim : Integrable (fun ω => g_R (X_lim ω)) P_lim :=
      Integrable.of_bound (hgR_cont.measurable.comp_aemeasurable hX_lim_meas).aestronglyMeasurable
        (C * Real.exp (α * (R + 1))) (ae_of_all _ fun ω => hgR_bd _)
    have herr_k : dist (∫ ω, g (X k ω) ∂(P k)) (∫ ω, g_R (X k ω) ∂(P k)) < ε / 3 := by
      rw [dist_eq_norm, ← integral_sub (hint_k k) hgR_int_k]
      calc ‖∫ ω, (g (X k ω) - g_R (X k ω)) ∂(P k)‖
          ≤ ∫ ω, ‖g (X k ω) - g_R (X k ω)‖ ∂(P k) := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (C * Real.exp (-R)) * Real.exp ((α + 1) * norm1 (X k ω)) ∂(P k) :=
            integral_mono ((hint_k k).sub hgR_int_k).norm ((hM1_k k).1.const_mul _)
              (fun ω => htail_pt (X k ω))
        _ = (C * Real.exp (-R)) * ∫ ω, Real.exp ((α + 1) * norm1 (X k ω)) ∂(P k) :=
            integral_const_mul _ _
        _ ≤ (C * Real.exp (-R)) * M1 := mul_le_mul_of_nonneg_left (hM1_k k).2 (by positivity)
        _ < ε / 3 := htail_eps
    have herr_lim : dist (∫ ω, g_R (X_lim ω) ∂P_lim) (∫ ω, g (X_lim ω) ∂P_lim) < ε / 3 := by
      rw [dist_comm, dist_eq_norm, ← integral_sub hint_lim hgR_int_lim]
      calc ‖∫ ω, (g (X_lim ω) - g_R (X_lim ω)) ∂P_lim‖
          ≤ ∫ ω, ‖g (X_lim ω) - g_R (X_lim ω)‖ ∂P_lim := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (C * Real.exp (-R)) * Real.exp ((α + 1) * norm1 (X_lim ω)) ∂P_lim :=
            integral_mono (hint_lim.sub hgR_int_lim).norm (hM1_lim_int.const_mul _)
              (fun ω => htail_pt (X_lim ω))
        _ = (C * Real.exp (-R)) * ∫ ω, Real.exp ((α + 1) * norm1 (X_lim ω)) ∂P_lim :=
            integral_const_mul _ _
        _ ≤ (C * Real.exp (-R)) * M1 := mul_le_mul_of_nonneg_left hM1_lim_bd (by positivity)
        _ < ε / 3 := htail_eps
    have hmid := hK k hk
    calc dist (∫ ω, g (X k ω) ∂(P k)) (∫ ω, g (X_lim ω) ∂P_lim)
        ≤ dist (∫ ω, g (X k ω) ∂(P k)) (∫ ω, g_R (X k ω) ∂(P k)) +
          dist (∫ ω, g_R (X k ω) ∂(P k)) (∫ ω, g_R (X_lim ω) ∂P_lim) +
          dist (∫ ω, g_R (X_lim ω) ∂P_lim) (∫ ω, g (X_lim ω) ∂P_lim) := by
            linarith [dist_triangle (∫ ω, g (X k ω) ∂(P k)) (∫ ω, g_R (X k ω) ∂(P k))
                (∫ ω, g (X_lim ω) ∂P_lim),
              dist_triangle (∫ ω, g_R (X k ω) ∂(P k)) (∫ ω, g_R (X_lim ω) ∂P_lim)
                (∫ ω, g (X_lim ω) ∂P_lim)]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  -- Step (b2): Real-valued master convergence from (b1) via `Complex.re`
  have hmaster_R : ∀ (g : (Fin d → ℝ) → ℝ) (C α : ℝ),
      Continuous g → 0 ≤ C → 0 ≤ α →
      (∀ x : Fin d → ℝ, |g x| ≤ C * Real.exp (α * ∑ i : Fin d, |x i|)) →
      (∀ k : ℕ, Integrable (fun ω => g (X k ω)) (P k)) ∧
      Integrable (fun ω => g (X_lim ω)) P_lim ∧
      Tendsto (fun k => ∫ ω, g (X k ω) ∂(P k)) atTop (nhds (∫ ω, g (X_lim ω) ∂P_lim)) := by
    intro g C α hg_cont hC hα hg_bd
    obtain ⟨hk_C, hlim_C, htend_C⟩ := hmaster_C (fun x => (g x : ℂ)) C α
      (Complex.continuous_ofReal.comp hg_cont) hC hα (fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hg_bd x)
    have hint_k : ∀ k, Integrable (fun ω => g (X k ω)) (P k) := fun k => by
      simpa only [RCLike.re_to_complex, Complex.ofReal_re] using (hk_C k).re
    have hint_lim : Integrable (fun ω => g (X_lim ω)) P_lim := by
      simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hlim_C.re
    refine ⟨hint_k, hint_lim, ?_⟩
    have hre := Complex.continuous_re.continuousAt.tendsto.comp htend_C
    have hre_k : ∀ k, (∫ ω, (g (X k ω) : ℂ) ∂(P k)).re = ∫ ω, g (X k ω) ∂(P k) := fun k => by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    have hre_lim : (∫ ω, (g (X_lim ω) : ℂ) ∂P_lim).re = ∫ ω, g (X_lim ω) ∂P_lim := by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    simpa only [Function.comp_def, hre_k, hre_lim] using hre
  -- Step (c): All mixed moments converge
  have hmoments : ∀ m : Fin d → ℕ,
      (∀ k : ℕ, Integrable (fun ω => ∏ i : Fin d, (X k ω i) ^ (m i)) (P k)) ∧
      Integrable (fun ω => ∏ i : Fin d, (X_lim ω i) ^ (m i)) P_lim ∧
      Tendsto (fun k => ∫ ω, (∏ i : Fin d, (X k ω i) ^ (m i)) ∂(P k)) atTop
        (nhds (∫ ω, (∏ i : Fin d, (X_lim ω i) ^ (m i)) ∂P_lim)) := fun m =>
    hmaster_R (fun x => ∏ i : Fin d, (x i) ^ (m i)) ((∑ i : Fin d, m i).factorial : ℝ) 1
      (continuous_finsetProd Finset.univ fun i _ => (continuous_apply i).pow (m i))
      (Nat.cast_nonneg _) zero_le_one
      (fun x => by simpa only [one_mul] using abs_prod_pow_le_exp_g1 m x)
  -- Step (d): Covariances and variances converge
  have hcov_var : ∀ i j : Fin d,
      Tendsto
        (fun k =>
          (∫ ω, X k ω i * X k ω j ∂(P k)) -
            (∫ ω, X k ω i ∂(P k)) * (∫ ω, X k ω j ∂(P k)))
        atTop
        (nhds ((∫ ω, X_lim ω i * X_lim ω j ∂P_lim) -
          (∫ ω, X_lim ω i ∂P_lim) * (∫ ω, X_lim ω j ∂P_lim))) ∧
      Tendsto
        (fun k => ∫ ω, (X k ω i - ∫ ω', X k ω' i ∂(P k)) ^ 2 ∂(P k))
        atTop
        (nhds (∫ ω, (X_lim ω i - ∫ ω', X_lim ω' i ∂P_lim) ^ 2 ∂P_lim)) := by
    intro i j
    have hxi := hmaster_R (fun x => x i) 1 1 (continuous_apply i) zero_le_one zero_le_one fun x => by
      rw [one_mul, one_mul]
      have h1 : |x i| ≤ ∑ l : Fin d, |x l| :=
        Finset.single_le_sum (fun l _ => abs_nonneg (x l)) (Finset.mem_univ i)
      linarith [Real.add_one_le_exp (∑ l : Fin d, |x l|)]
    have hxj := hmaster_R (fun x => x j) 1 1 (continuous_apply j) zero_le_one zero_le_one fun x => by
      rw [one_mul, one_mul]
      have h1 : |x j| ≤ ∑ l : Fin d, |x l| :=
        Finset.single_le_sum (fun l _ => abs_nonneg (x l)) (Finset.mem_univ j)
      linarith [Real.add_one_le_exp (∑ l : Fin d, |x l|)]
    have hxij := hmaster_R (fun x => x i * x j) 2 1
      ((continuous_apply i).mul (continuous_apply j)) zero_le_two zero_le_one fun x => by
        rw [one_mul, abs_mul]
        have hi : |x i| ≤ ∑ l : Fin d, |x l| :=
          Finset.single_le_sum (fun l _ => abs_nonneg (x l)) (Finset.mem_univ i)
        have hj : |x j| ≤ ∑ l : Fin d, |x l| :=
          Finset.single_le_sum (fun l _ => abs_nonneg (x l)) (Finset.mem_univ j)
        have hS : 0 ≤ ∑ l : Fin d, |x l| := Finset.sum_nonneg fun l _ => abs_nonneg _
        have hsq : |x i| * |x j| ≤ (∑ l : Fin d, |x l|) ^ 2 := by
          rw [sq]; exact mul_le_mul hi hj (abs_nonneg _) hS
        have h2 := pow_le_factorial_mul_exp_g1 2 hS
        norm_num [Nat.factorial] at h2
        exact hsq.trans h2
    have hxi2 := hmaster_R (fun x => (x i) ^ 2) 2 1
      ((continuous_apply i).pow 2) zero_le_two zero_le_one fun x => by
        rw [one_mul, abs_pow]
        have hi : |x i| ≤ ∑ l : Fin d, |x l| :=
          Finset.single_le_sum (fun l _ => abs_nonneg (x l)) (Finset.mem_univ i)
        have hS : 0 ≤ ∑ l : Fin d, |x l| := Finset.sum_nonneg fun l _ => abs_nonneg _
        have hsq : |x i| ^ 2 ≤ (∑ l : Fin d, |x l|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
        have h2 := pow_le_factorial_mul_exp_g1 2 hS
        norm_num [Nat.factorial] at h2
        exact hsq.trans h2
    refine ⟨hxij.2.2.sub (hxi.2.2.mul hxj.2.2), ?_⟩
    have hvar_k : ∀ k, (∫ ω, (X k ω i - ∫ ω', X k ω' i ∂(P k)) ^ 2 ∂(P k)) =
        (∫ ω, (X k ω i) ^ 2 ∂(P k)) - (∫ ω', X k ω' i ∂(P k)) ^ 2 := by
      intro k
      let μk : ℝ := ∫ ω', X k ω' i ∂(P k)
      have hexp_sq : (fun ω => (X k ω i - μk) ^ 2) =
          fun ω => (X k ω i) ^ 2 - (2 * μk) * X k ω i + μk ^ 2 := funext fun ω => by ring
      have hsub_int : Integrable (fun ω => (X k ω i) ^ 2 - (2 * μk) * X k ω i) (P k) :=
        (hxi2.1 k).sub ((hxi.1 k).const_mul (2 * μk))
      rw [hexp_sq, integral_add hsub_int (integrable_const _),
          integral_sub (hxi2.1 k) ((hxi.1 k).const_mul (2 * μk)), integral_const_mul, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      dsimp only [μk]; ring
    have hvar_lim : (∫ ω, (X_lim ω i - ∫ ω', X_lim ω' i ∂P_lim) ^ 2 ∂P_lim) =
        (∫ ω, (X_lim ω i) ^ 2 ∂P_lim) - (∫ ω', X_lim ω' i ∂P_lim) ^ 2 := by
      let μl : ℝ := ∫ ω', X_lim ω' i ∂P_lim
      have hexp_sq : (fun ω => (X_lim ω i - μl) ^ 2) =
          fun ω => (X_lim ω i) ^ 2 - (2 * μl) * X_lim ω i + μl ^ 2 := funext fun ω => by ring
      have hsub_int : Integrable (fun ω => (X_lim ω i) ^ 2 - (2 * μl) * X_lim ω i) P_lim :=
        hxi2.2.1.sub (hxi.2.1.const_mul (2 * μl))
      rw [hexp_sq, integral_add hsub_int (integrable_const _),
          integral_sub hxi2.2.1 (hxi.2.1.const_mul (2 * μl)), integral_const_mul, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      dsimp only [μl]; ring
    simp_rw [hvar_k, hvar_lim]
    exact hxi2.2.2.sub (hxi.2.2.pow 2)
  -- Step (e): Uncentered and centered log-Laplace transforms converge
  have hlogLap : ∀ t : Fin d → ℝ,
      (∀ k : ℕ, 0 < ∫ ω, Real.exp (∑ i : Fin d, t i * X k ω i) ∂(P k)) ∧
      0 < ∫ ω, Real.exp (∑ i : Fin d, t i * X_lim ω i) ∂P_lim ∧
      Tendsto
        (fun k => Real.log (∫ ω, Real.exp (∑ i : Fin d, t i * X k ω i) ∂(P k)))
        atTop
        (nhds (Real.log (∫ ω, Real.exp (∑ i : Fin d, t i * X_lim ω i) ∂P_lim))) ∧
      Tendsto
        (fun k => Real.log (∫ ω,
          Real.exp (∑ i : Fin d, t i * (X k ω i - ∫ ω', X k ω' i ∂(P k))) ∂(P k)))
        atTop
        (nhds (Real.log (∫ ω,
          Real.exp (∑ i : Fin d, t i * (X_lim ω i - ∫ ω', X_lim ω' i ∂P_lim)) ∂P_lim))) := by
    intro t
    let α : ℝ := ∑ i : Fin d, |t i|
    have hα : 0 ≤ α := Finset.sum_nonneg fun i _ => abs_nonneg (t i)
    have hlap := hmaster_R (fun x => Real.exp (∑ i : Fin d, t i * x i)) 1 α
      (Real.continuous_exp.comp
        (continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_apply i)))
      zero_le_one hα fun x => by
        rw [one_mul, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        calc ∑ i : Fin d, t i * x i
            ≤ ∑ i : Fin d, |t i * x i| := Finset.sum_le_sum fun i _ => le_abs_self _
          _ = ∑ i : Fin d, |t i| * |x i| := Finset.sum_congr rfl fun i _ => abs_mul _ _
          _ ≤ ∑ i : Fin d, α * |x i| := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right
                (Finset.single_le_sum (fun j _ => abs_nonneg (t j)) (Finset.mem_univ i)) (abs_nonneg _)
          _ = α * ∑ i : Fin d, |x i| := (Finset.mul_sum _ _ _).symm
    have hpos_k : ∀ k, 0 < ∫ ω, Real.exp (∑ i : Fin d, t i * X k ω i) ∂(P k) := fun k =>
      integral_exp_pos_of_integrable_g1 (P k)
        ((continuous_finsetSum Finset.univ fun i _ =>
          continuous_const.mul (continuous_apply i)).measurable.comp_aemeasurable (hX_meas k))
        (hlap.1 k)
    have hpos_lim : 0 < ∫ ω, Real.exp (∑ i : Fin d, t i * X_lim ω i) ∂P_lim :=
      integral_exp_pos_of_integrable_g1 P_lim
        ((continuous_finsetSum Finset.univ fun i _ =>
          continuous_const.mul (continuous_apply i)).measurable.comp_aemeasurable hX_lim_meas)
        hlap.2.1
    have hlog_uncent :
        Tendsto (fun k => Real.log (∫ ω, Real.exp (∑ i : Fin d, t i * X k ω i) ∂(P k))) atTop
          (nhds (Real.log (∫ ω, Real.exp (∑ i : Fin d, t i * X_lim ω i) ∂P_lim))) :=
      (Real.continuousAt_log hpos_lim.ne').tendsto.comp hlap.2.2
    have hcent_k : ∀ k, Real.log (∫ ω,
          Real.exp (∑ i : Fin d, t i * (X k ω i - ∫ ω', X k ω' i ∂(P k))) ∂(P k)) =
        Real.log (∫ ω, Real.exp (∑ i : Fin d, t i * X k ω i) ∂(P k)) -
          ∑ i : Fin d, t i * (∫ ω', X k ω' i ∂(P k)) := by
      intro k
      have hfactor : (fun ω => Real.exp (∑ i : Fin d, t i * (X k ω i - ∫ ω', X k ω' i ∂(P k)))) =
          fun ω => Real.exp (-(∑ i : Fin d, t i * ∫ ω', X k ω' i ∂(P k))) *
            Real.exp (∑ i : Fin d, t i * X k ω i) := funext fun ω => by
        rw [← Real.exp_add]
        congr 1
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hfactor, integral_const_mul, Real.log_mul (Real.exp_pos _).ne' (hpos_k k).ne',
          Real.log_exp]
      ring
    have hcent_lim : Real.log (∫ ω,
          Real.exp (∑ i : Fin d, t i * (X_lim ω i - ∫ ω', X_lim ω' i ∂P_lim)) ∂P_lim) =
        Real.log (∫ ω, Real.exp (∑ i : Fin d, t i * X_lim ω i) ∂P_lim) -
          ∑ i : Fin d, t i * (∫ ω', X_lim ω' i ∂P_lim) := by
      have hfactor : (fun ω => Real.exp (∑ i : Fin d, t i * (X_lim ω i - ∫ ω', X_lim ω' i ∂P_lim))) =
          fun ω => Real.exp (-(∑ i : Fin d, t i * ∫ ω', X_lim ω' i ∂P_lim)) *
            Real.exp (∑ i : Fin d, t i * X_lim ω i) := funext fun ω => by
        rw [← Real.exp_add]
        congr 1
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hfactor, integral_const_mul, Real.log_mul (Real.exp_pos _).ne' hpos_lim.ne',
          Real.log_exp]
      ring
    have hmean_sum : Tendsto (fun k => ∑ i : Fin d, t i * (∫ ω', X k ω' i ∂(P k))) atTop
        (nhds (∑ i : Fin d, t i * (∫ ω', X_lim ω' i ∂P_lim))) := by
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      have hmi := (hmaster_R (fun x => x i) 1 1 (continuous_apply i) zero_le_one zero_le_one fun x => by
        rw [one_mul, one_mul]
        have h1 : |x i| ≤ ∑ l : Fin d, |x l| :=
          Finset.single_le_sum (fun l _ => abs_nonneg (x l)) (Finset.mem_univ i)
        linarith [Real.add_one_le_exp (∑ l : Fin d, |x l|)]).2.2
      exact hmi.const_mul (t i)
    refine ⟨hpos_k, hpos_lim, hlog_uncent, ?_⟩
    simp_rw [hcent_k, hcent_lim]
    exact hlog_uncent.sub hmean_sum
  exact ⟨hjoint_exp, hmaster_C, hmaster_R, hmoments, hcov_var, hlogLap⟩

/-! ### Part 4: Theorem 2 — Exponentially Tilted Laws with Varying Tilt `u_k → u_lim` -/

/-- Section 2 Step 1, Theorem 2 (standalone probability — exponentially tilted laws with `u_k → u`):
For real random pairs `(Y k : Ω k → Fin d → ℝ, Z k : Ω k → ℝ)` converging in joint characteristic
function to `(Y_lim, Z_lim)` with uniform exponential moments of every real order, and ANY real
sequence `u : ℕ → ℝ` converging to `u_lim : ℝ`:
- **(a) Normalizing constants** `N_k := E_k[exp(u_k Z_k)] > 0` converge to `N_lim := E_lim[exp(u_lim Z_lim)] > 0`;
- **(b) Tilted expectations** of every continuous exponentially-bounded `g : (Fin d → ℝ) → ℂ`
 (and `g : (Fin d → ℝ) → ℝ`) converge:
 `E_k[exp(u_k Z_k) g(Y_k)] / E_k[exp(u_k Z_k)] → E_lim[exp(u_lim Z_lim) g(Y_lim)] / E_lim[exp(u_lim Z_lim)]`;
- **(c) Tilted joint characteristic functions converge** (supplying `cutoff_R_tendsto`, P263–270);
- **(d) Tilted mixed moments converge** for all `m : Fin d → ℕ`. -/
theorem charFun_expMom_tilted_law_tendsto_proof
    {d : ℕ}
    {Ω : ℕ → Type*} {mΩ : ∀ k, MeasurableSpace (Ω k)}
    (P : ∀ k, MeasureTheory.Measure (Ω k)) [∀ k, MeasureTheory.IsProbabilityMeasure (P k)]
    {Ω_lim : Type*} {mΩ_lim : MeasurableSpace Ω_lim}
    (P_lim : MeasureTheory.Measure Ω_lim) [MeasureTheory.IsProbabilityMeasure P_lim]
    (Y : ∀ k, Ω k → Fin d → ℝ) (Z : ∀ k, Ω k → ℝ)
    (Y_lim : Ω_lim → Fin d → ℝ) (Z_lim : Ω_lim → ℝ)
    (hY_meas : ∀ k, AEMeasurable (Y k) (P k))
    (hZ_meas : ∀ k, AEMeasurable (Z k) (P k))
    (hY_lim_meas : AEMeasurable Y_lim P_lim)
    (hZ_lim_meas : AEMeasurable Z_lim P_lim)
    (hchar : ∀ (t : Fin d → ℝ) (s : ℝ),
      Filter.Tendsto
        (fun k => ∫ ω, Complex.exp (Complex.I *
          ((s * Z k ω + ∑ i : Fin d, t i * Y k ω i : ℝ) : ℂ)) ∂(P k))
        Filter.atTop
        (nhds (∫ ω, Complex.exp (Complex.I *
          ((s * Z_lim ω + ∑ i : Fin d, t i * Y_lim ω i : ℝ) : ℂ)) ∂P_lim)))
    (hexpY : ∀ (i : Fin d) (a : ℝ), ∃ M : ℝ, ∀ k : ℕ,
      MeasureTheory.Integrable (fun ω => Real.exp (a * Y k ω i)) (P k) ∧
      ∫ ω, Real.exp (a * Y k ω i) ∂(P k) ≤ M)
    (hexpZ : ∀ a : ℝ, ∃ M : ℝ, ∀ k : ℕ,
      MeasureTheory.Integrable (fun ω => Real.exp (a * Z k ω)) (P k) ∧
      ∫ ω, Real.exp (a * Z k ω) ∂(P k) ≤ M)
    (u : ℕ → ℝ) (u_lim : ℝ) (hu : Filter.Tendsto u Filter.atTop (nhds u_lim)) :
    let normK : ℕ → ℝ := fun k => ∫ ω, Real.exp (u k * Z k ω) ∂(P k)
    let normLim : ℝ := ∫ ω, Real.exp (u_lim * Z_lim ω) ∂P_lim
    ((∀ k : ℕ, MeasureTheory.Integrable (fun ω => Real.exp (u k * Z k ω)) (P k) ∧ 0 < normK k) ∧
      MeasureTheory.Integrable (fun ω => Real.exp (u_lim * Z_lim ω)) P_lim ∧
      0 < normLim ∧
      Filter.Tendsto normK Filter.atTop (nhds normLim)) ∧
    (∀ (g : (Fin d → ℝ) → ℂ) (C α : ℝ),
      Continuous g → 0 ≤ C → 0 ≤ α →
      (∀ x : Fin d → ℝ, ‖g x‖ ≤ C * Real.exp (α * ∑ i : Fin d, |x i|)) →
      (∀ k : ℕ, MeasureTheory.Integrable (fun ω => (Real.exp (u k * Z k ω) : ℂ) * g (Y k ω)) (P k)) ∧
      MeasureTheory.Integrable (fun ω => (Real.exp (u_lim * Z_lim ω) : ℂ) * g (Y_lim ω)) P_lim ∧
      Filter.Tendsto
        (fun k => (∫ ω, (Real.exp (u k * Z k ω) : ℂ) * g (Y k ω) ∂(P k)) / (normK k : ℂ))
        Filter.atTop
        (nhds ((∫ ω, (Real.exp (u_lim * Z_lim ω) : ℂ) * g (Y_lim ω) ∂P_lim) / (normLim : ℂ)))) ∧
    (∀ (g : (Fin d → ℝ) → ℝ) (C α : ℝ),
      Continuous g → 0 ≤ C → 0 ≤ α →
      (∀ x : Fin d → ℝ, |g x| ≤ C * Real.exp (α * ∑ i : Fin d, |x i|)) →
      (∀ k : ℕ, MeasureTheory.Integrable (fun ω => Real.exp (u k * Z k ω) * g (Y k ω)) (P k)) ∧
      MeasureTheory.Integrable (fun ω => Real.exp (u_lim * Z_lim ω) * g (Y_lim ω)) P_lim ∧
      Filter.Tendsto
        (fun k => (∫ ω, Real.exp (u k * Z k ω) * g (Y k ω) ∂(P k)) / normK k)
        Filter.atTop
        (nhds ((∫ ω, Real.exp (u_lim * Z_lim ω) * g (Y_lim ω) ∂P_lim) / normLim))) ∧
    (∀ t : Fin d → ℝ,
      Filter.Tendsto
        (fun k =>
          (∫ ω, (Real.exp (u k * Z k ω) : ℂ) *
            Complex.exp (Complex.I * ((∑ i : Fin d, t i * Y k ω i : ℝ) : ℂ)) ∂(P k)) / (normK k : ℂ))
        Filter.atTop
        (nhds
          ((∫ ω, (Real.exp (u_lim * Z_lim ω) : ℂ) *
            Complex.exp (Complex.I * ((∑ i : Fin d, t i * Y_lim ω i : ℝ) : ℂ)) ∂P_lim) / (normLim : ℂ)))) ∧
    (∀ m : Fin d → ℕ,
      Filter.Tendsto
        (fun k =>
          (∫ ω, Real.exp (u k * Z k ω) * (∏ i : Fin d, (Y k ω i) ^ (m i)) ∂(P k)) / normK k)
        Filter.atTop
        (nhds
          ((∫ ω, Real.exp (u_lim * Z_lim ω) * (∏ i : Fin d, (Y_lim ω i) ^ (m i)) ∂P_lim) / normLim))) := by
  intro normK normLim
  -- Pack `(Z, Y)` into `W : Fin (d + 1) → ℝ` via `Fin.cons`
  let W : ∀ k, Ω k → Fin (d + 1) → ℝ := fun k ω => Fin.cons (Z k ω) (Y k ω)
  let W_lim : Ω_lim → Fin (d + 1) → ℝ := fun ω => Fin.cons (Z_lim ω) (Y_lim ω)
  have hcons_cont : Continuous (fun p : ℝ × (Fin d → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
    refine continuous_pi fun j => ?_
    refine Fin.cases ?_ ?_ j
    · change Continuous (fun p : ℝ × (Fin d → ℝ) => p.1); exact continuous_fst
    · intro i; change Continuous (fun p : ℝ × (Fin d → ℝ) => p.2 i); exact (continuous_apply i).comp continuous_snd
  have hW_meas : ∀ k, AEMeasurable (W k) (P k) := fun k =>
    hcons_cont.measurable.comp_aemeasurable ((hZ_meas k).prodMk (hY_meas k))
  have hW_lim_meas : AEMeasurable W_lim P_lim :=
    hcons_cont.measurable.comp_aemeasurable (hZ_lim_meas.prodMk hY_lim_meas)
  have hcharW : ∀ τ : Fin (d + 1) → ℝ,
      Tendsto
        (fun k => ∫ ω, Complex.exp (Complex.I * ((∑ j : Fin (d + 1), τ j * W k ω j : ℝ) : ℂ)) ∂(P k))
        atTop
        (nhds (∫ ω, Complex.exp (Complex.I * ((∑ j : Fin (d + 1), τ j * W_lim ω j : ℝ) : ℂ)) ∂P_lim)) := by
    intro τ
    have hsum_k : ∀ k ω, (∑ j : Fin (d + 1), τ j * W k ω j) =
        τ 0 * Z k ω + ∑ i : Fin d, τ i.succ * Y k ω i := fun k ω => by
      rw [Fin.sum_univ_succ]; rfl
    have hsum_lim : ∀ ω, (∑ j : Fin (d + 1), τ j * W_lim ω j) =
        τ 0 * Z_lim ω + ∑ i : Fin d, τ i.succ * Y_lim ω i := fun ω => by
      rw [Fin.sum_univ_succ]; rfl
    simp_rw [hsum_k, hsum_lim]
    exact hchar (fun i => τ i.succ) (τ 0)
  have hexpW : ∀ (j : Fin (d + 1)) (a : ℝ), ∃ M : ℝ, ∀ k : ℕ,
      Integrable (fun ω => Real.exp (a * W k ω j)) (P k) ∧
      ∫ ω, Real.exp (a * W k ω j) ∂(P k) ≤ M := fun j a =>
    Fin.cases (hexpZ a) (fun i => hexpY i a) j
  obtain ⟨hjointW, hmasterW_C, _, _, _, _⟩ :=
    charFun_expMom_to_moments_var_logLaplace_proof P P_lim W W_lim hW_meas hW_lim_meas hcharW hexpW
  -- Uniform bound `|u k| ≤ U` and `|u_lim| ≤ U`
  obtain ⟨U0, hU0⟩ := Metric.isBounded_range_of_tendsto u hu |>.subset_closedBall 0
  let U : ℝ := max U0 |u_lim|
  have hU_nn : 0 ≤ U := le_trans (abs_nonneg u_lim) (le_max_right _ _)
  have hu_lim_le : |u_lim| ≤ U := le_max_right _ _
  have hu_le : ∀ k : ℕ, |u k| ≤ U := fun k => by
    have hmem : u k ∈ Metric.closedBall (0 : ℝ) U0 := hU0 ⟨k, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hmem.trans (le_max_left _ _)
  -- Helper: varying-tilt convergence for any continuous exponentially-bounded `g : (Fin d → ℝ) → ℂ`
  have htilt_num_C : ∀ (g : (Fin d → ℝ) → ℂ) (C α : ℝ),
      Continuous g → 0 ≤ C → 0 ≤ α →
      (∀ x : Fin d → ℝ, ‖g x‖ ≤ C * Real.exp (α * ∑ i : Fin d, |x i|)) →
      (∀ k : ℕ, Integrable (fun ω => (Real.exp (u k * Z k ω) : ℂ) * g (Y k ω)) (P k)) ∧
      Integrable (fun ω => (Real.exp (u_lim * Z_lim ω) : ℂ) * g (Y_lim ω)) P_lim ∧
      Tendsto
        (fun k => ∫ ω, (Real.exp (u k * Z k ω) : ℂ) * g (Y k ω) ∂(P k))
        atTop
        (nhds (∫ ω, (Real.exp (u_lim * Z_lim ω) : ℂ) * g (Y_lim ω) ∂P_lim)) := by
    intro g C α hg_cont hC hα hg_bd
    -- Fixed-tilt function `G(w) := exp(u_lim * w 0) * g (fun i => w i.succ)`
    let G : (Fin (d + 1) → ℝ) → ℂ := fun w =>
      (Real.exp (u_lim * w 0) : ℂ) * g (fun i => w i.succ)
    have hG_cont : Continuous G :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0)))).mul
        (hg_cont.comp (continuous_pi fun i => continuous_apply i.succ))
    have hG_bd : ∀ w : Fin (d + 1) → ℝ,
        ‖G w‖ ≤ C * Real.exp ((U + α) * ∑ j : Fin (d + 1), |w j|) := by
      intro w
      dsimp only [G]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Fin.sum_univ_succ]
      have h1 : Real.exp (u_lim * w 0) ≤ Real.exp (U * |w 0|) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu_lim_le (abs_nonneg _)))
      have h2 := hg_bd (fun i => w i.succ)
      calc Real.exp (u_lim * w 0) * ‖g (fun i => w i.succ)‖
          ≤ Real.exp (U * |w 0|) * (C * Real.exp (α * ∑ i : Fin d, |w i.succ|)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
        _ = C * Real.exp (U * |w 0| + α * ∑ i : Fin d, |w i.succ|) := by
            rw [Real.exp_add]; ring
        _ ≤ C * Real.exp ((U + α) * (|w 0| + ∑ i : Fin d, |w i.succ|)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
            have hS : 0 ≤ ∑ i : Fin d, |w i.succ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
            nlinarith [abs_nonneg (w 0)]
    obtain ⟨hG_int_k, hG_int_lim, hG_tend⟩ := hmasterW_C G C (U + α) hG_cont hC (add_nonneg hU_nn hα) hG_bd
    -- Integrability of varying-tilt integrand for each `k`
    obtain ⟨M_ub, hM_ub_k, _, _⟩ := hjointW (U + α) (add_nonneg hU_nn hα)
    have hvar_int_k : ∀ k, Integrable (fun ω => (Real.exp (u k * Z k ω) : ℂ) * g (Y k ω)) (P k) := by
      intro k
      have hmeas : AEStronglyMeasurable (fun ω => (Real.exp (u k * Z k ω) : ℂ) * g (Y k ω)) (P k) :=
        ((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
          (hg_cont.comp continuous_snd)).measurable.comp_aemeasurable
          ((hZ_meas k).prodMk (hY_meas k)) |>.aestronglyMeasurable
      refine ((hM_ub_k k).1.const_mul C).mono' hmeas (ae_of_all _ fun ω => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Fin.sum_univ_succ]
      have h1 : Real.exp (u k * Z k ω) ≤ Real.exp (U * |Z k ω|) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu_le k) (abs_nonneg _)))
      have h2 := hg_bd (Y k ω)
      calc Real.exp (u k * Z k ω) * ‖g (Y k ω)‖
          ≤ Real.exp (U * |Z k ω|) * (C * Real.exp (α * ∑ i : Fin d, |Y k ω i|)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
        _ = C * Real.exp (U * |Z k ω| + α * ∑ i : Fin d, |Y k ω i|) := by rw [Real.exp_add]; ring
        _ ≤ C * Real.exp ((U + α) * (|W k ω 0| + ∑ i : Fin d, |W k ω i.succ|)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
            have hS : 0 ≤ ∑ i : Fin d, |Y k ω i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
            simp only [W, Fin.cons_zero, Fin.cons_succ]
            nlinarith [abs_nonneg (Z k ω)]
    -- Difference between varying tilt `u k` and fixed tilt `u_lim` tends to `0`
    obtain ⟨M_diff, hM_diff_k, _, hM_diff_lim⟩ := hjointW (3 * U + α + 1) (by linarith)
    have hM_diff_nn : 0 ≤ M_diff := le_trans (integral_nonneg fun _ => (Real.exp_pos _).le) hM_diff_lim
    have hdiff_bound : ∀ k,
        ‖(∫ ω, (Real.exp (u k * Z k ω) : ℂ) * g (Y k ω) ∂(P k)) -
         (∫ ω, G (W k ω) ∂(P k))‖ ≤ |u k - u_lim| * (C * M_diff) := by
      intro k
      rw [← integral_sub (hvar_int_k k) (hG_int_k k)]
      have hpt : ∀ ω, ‖(Real.exp (u k * Z k ω) : ℂ) * g (Y k ω) - G (W k ω)‖ ≤
          (|u k - u_lim| * C) * Real.exp ((3 * U + α + 1) * ∑ j : Fin (d + 1), |W k ω j|) := by
        intro ω
        have hsub : (Real.exp (u k * Z k ω) : ℂ) * g (Y k ω) - G (W k ω) =
            ((Real.exp (u_lim * Z k ω) * (Real.exp ((u k - u_lim) * Z k ω) - 1) : ℝ) : ℂ) * g (Y k ω) := by
          simp only [G, W, Fin.cons_zero, Fin.cons_succ]
          rw [← sub_mul, ← Complex.ofReal_sub]
          congr 1
          congr 1
          have heq : Real.exp (u_lim * Z k ω) * Real.exp ((u k - u_lim) * Z k ω) = Real.exp (u k * Z k ω) := by
            rw [← Real.exp_add]; congr 1; ring
          linarith
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.exp_pos _)]
        have hdu : |u k - u_lim| ≤ 2 * U := by
          calc |u k - u_lim| ≤ |u k| + |u_lim| := abs_sub _ _
            _ ≤ U + U := add_le_add (hu_le k) hu_lim_le
            _ = 2 * U := by ring
        have h1 : Real.exp (u_lim * Z k ω) ≤ Real.exp (U * |Z k ω|) :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu_lim_le (abs_nonneg _)))
        have h2 : |Real.exp ((u k - u_lim) * Z k ω) - 1| ≤ |u k - u_lim| * |Z k ω| * Real.exp (2 * U * |Z k ω|) := by
          have ha := abs_exp_sub_one_le_g1 ((u k - u_lim) * Z k ω)
          rw [abs_mul] at ha
          refine ha.trans ?_
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdu (abs_nonneg _)))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        have hz_le : |Z k ω| ≤ Real.exp |Z k ω| := by linarith [Real.add_one_le_exp |Z k ω|]
        have h3 := hg_bd (Y k ω)
        have hS : 0 ≤ ∑ i : Fin d, |Y k ω i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        calc Real.exp (u_lim * Z k ω) * |Real.exp ((u k - u_lim) * Z k ω) - 1| * ‖g (Y k ω)‖
            ≤ Real.exp (U * |Z k ω|) * (|u k - u_lim| * Real.exp |Z k ω| * Real.exp (2 * U * |Z k ω|)) *
                (C * Real.exp (α * ∑ i : Fin d, |Y k ω i|)) := by
              refine mul_le_mul ?_ h3 (norm_nonneg _) (by positivity)
              refine mul_le_mul h1 ?_ (abs_nonneg _) (Real.exp_pos _).le
              exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_le (abs_nonneg _)) (Real.exp_pos _).le)
          _ = (|u k - u_lim| * C) *
                Real.exp ((3 * U + 1) * |Z k ω| + α * ∑ i : Fin d, |Y k ω i|) := by
              rw [show (3 * U + 1) * |Z k ω| + α * ∑ i : Fin d, |Y k ω i| =
                  U * |Z k ω| + |Z k ω| + 2 * U * |Z k ω| + α * ∑ i : Fin d, |Y k ω i| by ring,
                  Real.exp_add, Real.exp_add, Real.exp_add]
              ring
          _ ≤ (|u k - u_lim| * C) * Real.exp ((3 * U + α + 1) * ∑ j : Fin (d + 1), |W k ω j|) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              rw [Fin.sum_univ_succ]; simp only [W, Fin.cons_zero, Fin.cons_succ]
              nlinarith [abs_nonneg (Z k ω)]
      calc ‖∫ ω, ((Real.exp (u k * Z k ω) : ℂ) * g (Y k ω) - G (W k ω)) ∂(P k)‖
          ≤ ∫ ω, ‖(Real.exp (u k * Z k ω) : ℂ) * g (Y k ω) - G (W k ω)‖ ∂(P k) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (|u k - u_lim| * C) * Real.exp ((3 * U + α + 1) * ∑ j : Fin (d + 1), |W k ω j|) ∂(P k) :=
            integral_mono ((hvar_int_k k).sub (hG_int_k k)).norm ((hM_diff_k k).1.const_mul _) hpt
        _ = (|u k - u_lim| * C) * ∫ ω, Real.exp ((3 * U + α + 1) * ∑ j : Fin (d + 1), |W k ω j|) ∂(P k) :=
            integral_const_mul _ _
        _ ≤ (|u k - u_lim| * C) * M_diff := mul_le_mul_of_nonneg_left (hM_diff_k k).2 (by positivity)
        _ = |u k - u_lim| * (C * M_diff) := by ring
    have hdiff_zero : Tendsto (fun k =>
        (∫ ω, (Real.exp (u k * Z k ω) : ℂ) * g (Y k ω) ∂(P k)) - (∫ ω, G (W k ω) ∂(P k))) atTop (nhds 0) := by
      refine squeeze_zero_norm hdiff_bound ?_
      have h0 : Tendsto (fun k => |u k - u_lim| * (C * M_diff)) atTop (nhds (|u_lim - u_lim| * (C * M_diff))) :=
        ((hu.sub tendsto_const_nhds).abs).mul_const _
      simpa only [sub_self, abs_zero, zero_mul] using h0
    have hfinal : Tendsto (fun k => ∫ ω, (Real.exp (u k * Z k ω) : ℂ) * g (Y k ω) ∂(P k)) atTop
        (nhds (∫ ω, G (W_lim ω) ∂P_lim)) := by
      have hadd := hdiff_zero.add hG_tend
      simpa only [sub_add_cancel, zero_add] using hadd
    exact ⟨hvar_int_k, hG_int_lim, hfinal⟩
  -- Real-valued numerator helper from `htilt_num_C`
  have htilt_num_R : ∀ (g : (Fin d → ℝ) → ℝ) (C α : ℝ),
      Continuous g → 0 ≤ C → 0 ≤ α →
      (∀ x : Fin d → ℝ, |g x| ≤ C * Real.exp (α * ∑ i : Fin d, |x i|)) →
      (∀ k : ℕ, Integrable (fun ω => Real.exp (u k * Z k ω) * g (Y k ω)) (P k)) ∧
      Integrable (fun ω => Real.exp (u_lim * Z_lim ω) * g (Y_lim ω)) P_lim ∧
      Tendsto
        (fun k => ∫ ω, Real.exp (u k * Z k ω) * g (Y k ω) ∂(P k))
        atTop
        (nhds (∫ ω, Real.exp (u_lim * Z_lim ω) * g (Y_lim ω) ∂P_lim)) := by
    intro g C α hg_cont hC hα hg_bd
    obtain ⟨hk_C, hlim_C, htend_C⟩ := htilt_num_C (fun x => (g x : ℂ)) C α
      (Complex.continuous_ofReal.comp hg_cont) hC hα (fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hg_bd x)
    have hint_k : ∀ k, Integrable (fun ω => Real.exp (u k * Z k ω) * g (Y k ω)) (P k) := fun k => by
      have hre := (hk_C k).re
      have heq : (fun ω => RCLike.re ((Real.exp (u k * Z k ω) : ℂ) * (g (Y k ω) : ℂ))) =
          fun ω => Real.exp (u k * Z k ω) * g (Y k ω) := funext fun ω => by
        rw [RCLike.re_to_complex, ← Complex.ofReal_mul, Complex.ofReal_re]
      rwa [heq] at hre
    have hint_lim : Integrable (fun ω => Real.exp (u_lim * Z_lim ω) * g (Y_lim ω)) P_lim := by
      have hre := hlim_C.re
      have heq : (fun ω => RCLike.re ((Real.exp (u_lim * Z_lim ω) : ℂ) * (g (Y_lim ω) : ℂ))) =
          fun ω => Real.exp (u_lim * Z_lim ω) * g (Y_lim ω) := funext fun ω => by
        rw [RCLike.re_to_complex, ← Complex.ofReal_mul, Complex.ofReal_re]
      rwa [heq] at hre
    refine ⟨hint_k, hint_lim, ?_⟩
    have hre := Complex.continuous_re.continuousAt.tendsto.comp htend_C
    have hre_k : ∀ k, (∫ ω, (Real.exp (u k * Z k ω) : ℂ) * (g (Y k ω) : ℂ) ∂(P k)).re =
        ∫ ω, Real.exp (u k * Z k ω) * g (Y k ω) ∂(P k) := fun k => by
      simp_rw [← Complex.ofReal_mul]; rw [integral_complex_ofReal, Complex.ofReal_re]
    have hre_lim : (∫ ω, (Real.exp (u_lim * Z_lim ω) : ℂ) * (g (Y_lim ω) : ℂ) ∂P_lim).re =
        ∫ ω, Real.exp (u_lim * Z_lim ω) * g (Y_lim ω) ∂P_lim := by
      simp_rw [← Complex.ofReal_mul]; rw [integral_complex_ofReal, Complex.ofReal_re]
    simpa only [Function.comp_def, hre_k, hre_lim] using hre
  -- Clause (a): Normalizing constants `normK k → normLim > 0`
  obtain ⟨hZ_int_k_raw, hZ_int_lim_raw, hnorm_tend_raw⟩ :=
    htilt_num_R (fun _ => (1 : ℝ)) 1 0 continuous_const zero_le_one le_rfl fun _ => by simp
  have hZ_int_k : ∀ k, Integrable (fun ω => Real.exp (u k * Z k ω)) (P k) := fun k => by
    simpa only [mul_one] using hZ_int_k_raw k
  have hZ_int_lim : Integrable (fun ω => Real.exp (u_lim * Z_lim ω)) P_lim := by
    simpa only [mul_one] using hZ_int_lim_raw
  have hnorm_pos_k : ∀ k, 0 < normK k := fun k =>
    integral_exp_pos_of_integrable_g1 (P k) ((hZ_meas k).const_mul (u k)) (hZ_int_k k)
  have hnorm_pos_lim : 0 < normLim :=
    integral_exp_pos_of_integrable_g1 P_lim (hZ_lim_meas.const_mul u_lim) hZ_int_lim
  have hnorm_tend : Tendsto normK atTop (nhds normLim) := by
    simpa only [mul_one] using hnorm_tend_raw
  have hnorm_tend_C : Tendsto (fun k => (normK k : ℂ)) atTop (nhds (normLim : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hnorm_tend
  have hnorm_ne_C : (normLim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos_lim.ne'
  -- Clauses (b1) and (b2)
  have hb1 : ∀ (g : (Fin d → ℝ) → ℂ) (C α : ℝ),
      Continuous g → 0 ≤ C → 0 ≤ α →
      (∀ x : Fin d → ℝ, ‖g x‖ ≤ C * Real.exp (α * ∑ i : Fin d, |x i|)) →
      (∀ k : ℕ, Integrable (fun ω => (Real.exp (u k * Z k ω) : ℂ) * g (Y k ω)) (P k)) ∧
      Integrable (fun ω => (Real.exp (u_lim * Z_lim ω) : ℂ) * g (Y_lim ω)) P_lim ∧
      Tendsto
        (fun k => (∫ ω, (Real.exp (u k * Z k ω) : ℂ) * g (Y k ω) ∂(P k)) / (normK k : ℂ))
        atTop
        (nhds ((∫ ω, (Real.exp (u_lim * Z_lim ω) : ℂ) * g (Y_lim ω) ∂P_lim) / (normLim : ℂ))) := by
    intro g C α hg_cont hC hα hg_bd
    obtain ⟨hk, hlim, htend⟩ := htilt_num_C g C α hg_cont hC hα hg_bd
    exact ⟨hk, hlim, htend.div hnorm_tend_C hnorm_ne_C⟩
  have hb2 : ∀ (g : (Fin d → ℝ) → ℝ) (C α : ℝ),
      Continuous g → 0 ≤ C → 0 ≤ α →
      (∀ x : Fin d → ℝ, |g x| ≤ C * Real.exp (α * ∑ i : Fin d, |x i|)) →
      (∀ k : ℕ, Integrable (fun ω => Real.exp (u k * Z k ω) * g (Y k ω)) (P k)) ∧
      Integrable (fun ω => Real.exp (u_lim * Z_lim ω) * g (Y_lim ω)) P_lim ∧
      Tendsto
        (fun k => (∫ ω, Real.exp (u k * Z k ω) * g (Y k ω) ∂(P k)) / normK k)
        atTop
        (nhds ((∫ ω, Real.exp (u_lim * Z_lim ω) * g (Y_lim ω) ∂P_lim) / normLim)) := by
    intro g C α hg_cont hC hα hg_bd
    obtain ⟨hk, hlim, htend⟩ := htilt_num_R g C α hg_cont hC hα hg_bd
    exact ⟨hk, hlim, htend.div hnorm_tend hnorm_pos_lim.ne'⟩
  -- Clause (c): Tilted joint characteristic functions converge
  have hc : ∀ t : Fin d → ℝ,
      Tendsto
        (fun k =>
          (∫ ω, (Real.exp (u k * Z k ω) : ℂ) *
            Complex.exp (Complex.I * ((∑ i : Fin d, t i * Y k ω i : ℝ) : ℂ)) ∂(P k)) / (normK k : ℂ))
        atTop
        (nhds
          ((∫ ω, (Real.exp (u_lim * Z_lim ω) : ℂ) *
            Complex.exp (Complex.I * ((∑ i : Fin d, t i * Y_lim ω i : ℝ) : ℂ)) ∂P_lim) / (normLim : ℂ))) := by
    intro t
    exact (hb1 (fun x => Complex.exp (Complex.I * ((∑ i : Fin d, t i * x i : ℝ) : ℂ))) 1 0
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_apply i)))))
      zero_le_one le_rfl fun x => by
        rw [zero_mul, Real.exp_zero, mul_one, mul_comm, Complex.norm_exp_ofReal_mul_I]).2.2
  -- Clause (d): Tilted mixed moments converge
  have hd : ∀ m : Fin d → ℕ,
      Tendsto
        (fun k =>
          (∫ ω, Real.exp (u k * Z k ω) * (∏ i : Fin d, (Y k ω i) ^ (m i)) ∂(P k)) / normK k)
        atTop
        (nhds
          ((∫ ω, Real.exp (u_lim * Z_lim ω) * (∏ i : Fin d, (Y_lim ω i) ^ (m i)) ∂P_lim) / normLim)) := fun m =>
    (hb2 (fun x => ∏ i : Fin d, (x i) ^ (m i)) ((∑ i : Fin d, m i).factorial : ℝ) 1
      (continuous_finsetProd Finset.univ fun i _ => (continuous_apply i).pow (m i))
      (Nat.cast_nonneg _) zero_le_one
      (fun x => by simpa only [one_mul] using abs_prod_pow_le_exp_g1 m x)).2.2
  exact ⟨⟨fun k => ⟨hZ_int_k k, hnorm_pos_k k⟩, hZ_int_lim, hnorm_pos_lim, hnorm_tend⟩, hb1, hb2, hc, hd⟩

end IsingStableParticles.Proofs
