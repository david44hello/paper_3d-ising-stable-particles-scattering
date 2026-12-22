-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

import IsingStableParticles.Proofs.BulkExteriorCore
import IsingStableParticles.Proofs.Wave4BulkAndKL
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Section 5.3, Steps 10b and 10c, with a polarised pairing hypothesis

**The covariance formula is a hypothesis for two tests `f`, `g`, and not only for `f = g`.**

*The clause.* The covariance formula for `⟪ι (lin f), S_semi t (ι (lin f))⟫` alone, with the same
`f` in both slots, would not be enough. Neither `ι ∘ lin` nor
`p_lin` is assumed linear, so nothing relates `⟪p_lin f, U (x, 0) (p_lin f)⟫ = ⟪p_lin f, p_lin f_x⟫`
to the field `P`. The proof of Step 10b needs exactly that quantity. Here the clause is assumed
for `⟪ι (lin f), S_semi t (ι (lin g))⟫` with two positive-time tests `f`, `g`.

*Counterexample with the formula for `f = g` alone.* Let `σ = δ_m + δ_{m+ε}`, let `P` be the centred Gaussian
law with covariance `(-Δ + m²)⁻¹ + (-Δ + (m+ε)²)⁻¹` on tests (zero on non-tests), and let
`X_bar f ω = ω f`. For a positive-time test `f`, the pairing is `∫ exp (-t E) dρ_f(E)` for a
finite measure `ρ_f` on `[m, ∞)`, unchanged by spatial translation of `f`. Let `ν_f` be the image
of `ρ_f` under `E ↦ (√(E² - m²), 0, E)`, a measure carried by the single shell `mass = m`. Take
`H_W = ℂ Ω ⊕ (⊕ L²(ν_f))`, one summand for each spatial-translation orbit of tests, with `U`,
`R_t` the multiplication operators, and let `μ_spec` be the resulting spectral measures. On an
orbit with representative `f₀` put `p_lin (f₀ (· - x)) = U (x, 0) 1`, which is well defined since
only `f = 0` has a nontrivial stabiliser. Let `H_OS = H_W` as a real space, `j = id`,
`S_semi = R_t`, `ι (lin f) = p_lin f`. All hypotheses hold, with `sSup R_linear = m`, but
`σ (Ioo m (m + 2ε)) = 1`. (This argument is on paper; it is not formalised here.)

*The clause for two tests costs nothing upstream.*
`sec5_polarized_linear_pairing_from_reflection_inner_proof` derives it from clauses that Step 10a
already takes from Theorem F Part I.

## Method

1. **Step 10b.** Plateau tests `f_L = θ (x / L) η (x₃)`. After division by `L²`, the pairing of
 `f_L` with its translate by `(a, t)` tends to `∫ exp (-t λ) dτ(λ)`, where `τ` has a positive
 density with respect to `σ`; the limit does not depend on the spatial shift `a`. Hence
 `∫ (1 - cos (a · p)) → 0` for the rescaled spectral measures. Below energy `m + 2ε` they live on
 the shell of mass `m`, where a bump in `exp (-E)` is bounded by a multiple of
 `(1 - cos (p₁/b)) + (1 - cos (p₂/b))`. Weierstrass approximation in `exp (-E)` passes this to
 `τ`, so `τ`, and with it `σ`, vanishes on `(m, m + 2ε)`.
2. **Step 10c.** If `σ {m} = 0`, then `σ` starts at `m + 2ε`, every pairing decays like
 `exp (-(m + 2ε) t)`, and reflection Cauchy--Schwarz puts `m + ε` in `R_linear`, contradicting
 `sSup R_linear = m`. The asymptotics are `sec5_kallen_lehmann_gap_and_residue_recovery_proof`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped ENNReal

/-! ### The plane integral of the Yukawa kernel -/

private lemma w11s10_radial (h lam : ℝ) (hh : 0 < h) (hlam : 0 < lam) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal
        (r * (Real.exp (-lam * √(r ^ 2 + h ^ 2)) / (4 * Real.pi * √(r ^ 2 + h ^ 2)))) =
      ENNReal.ofReal (Real.exp (-lam * h) / (4 * Real.pi * lam)) := by
  have hpi := Real.pi_pos
  have hsq : ∀ r : ℝ, 0 < r ^ 2 + h ^ 2 := fun r => by positivity
  have hs : ∀ r : ℝ, 0 < √(r ^ 2 + h ^ 2) := fun r => Real.sqrt_pos.mpr (hsq r)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt
      (fun r : ℝ => -(Real.exp (-lam * √(r ^ 2 + h ^ 2)) / (4 * Real.pi * lam)))
      (x * (Real.exp (-lam * √(x ^ 2 + h ^ 2)) / (4 * Real.pi * √(x ^ 2 + h ^ 2)))) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + h ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (h ^ 2)
    have h2 := h1.sqrt (hsq x).ne'
    have h3 := ((h2.const_mul (-lam)).exp.div_const (4 * Real.pi * lam)).neg
    refine h3.congr_deriv ?_
    have := (hs x).ne'
    field_simp
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ),
      0 ≤ x * (Real.exp (-lam * √(x ^ 2 + h ^ 2)) / (4 * Real.pi * √(x ^ 2 + h ^ 2))) := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    have := hs x
    positivity
  have hlim : Tendsto (fun r : ℝ => -(Real.exp (-lam * √(r ^ 2 + h ^ 2)) / (4 * Real.pi * lam)))
      atTop (𝓝 0) := by
    have hle : ∀ᶠ r : ℝ in atTop, r ≤ √(r ^ 2 + h ^ 2) := by
      filter_upwards [eventually_ge_atTop 0] with r hr
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg h])
    have h1 : Tendsto (fun r : ℝ => √(r ^ 2 + h ^ 2)) atTop atTop :=
      tendsto_atTop_mono' _ hle tendsto_id
    have h2 : Tendsto (fun r : ℝ => -lam * √(r ^ 2 + h ^ 2)) atTop atBot :=
      h1.const_mul_atTop_of_neg (by linarith)
    have h3 := ((Real.tendsto_exp_atBot.comp h2).div_const (4 * Real.pi * lam)).neg
    simpa using h3
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnn)), hval]
  congr 1
  simp [Real.sqrt_sq hh.le]

private lemma w11s10_plane (h lam : ℝ) (hh : 0 < h) (hlam : 0 < lam) :
    ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (yukawaKernel (√(z.1 ^ 2 + z.2 ^ 2 + h ^ 2)) lam) =
      ENNReal.ofReal (Real.exp (-lam * h) / (2 * lam)) := by
  have hpi := Real.pi_pos
  rw [← lintegral_comp_polarCoord_symm]
  have hcongr : ∀ q ∈ polarCoord.target,
      ENNReal.ofReal q.1 • ENNReal.ofReal (yukawaKernel
        (√((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 + h ^ 2)) lam) =
      ENNReal.ofReal (q.1 * (Real.exp (-lam * √(q.1 ^ 2 + h ^ 2)) /
        (4 * Real.pi * √(q.1 ^ 2 + h ^ 2)))) := by
    intro q hq
    have hq1 : 0 < q.1 := hq.1
    have htrig : (polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2 = q.1 ^ 2 := by
      simp only [polarCoord_symm_apply]
      linear_combination q.1 ^ 2 * Real.cos_sq_add_sin_sq q.2
    rw [htrig, smul_eq_mul, ← ENNReal.ofReal_mul hq1.le]
    rfl
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioo]
  rw [lintegral_mul_const _ (by fun_prop), w11s10_radial h lam hh hlam,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-! ### Finiteness of the mass measure on bounded intervals -/

private lemma w11s10_sigmaFinite (σ : Measure ℝ) (m : ℝ) (hbelow : σ (Set.Iio m) = 0)
    (hint : IntegrableOn (yukawaKernel 1) (Set.Ici m) σ) : SigmaFinite σ := by
  have hpos : ∀ lam : ℝ, 0 < yukawaKernel 1 lam := fun lam => by
    unfold yukawaKernel; have := Real.pi_pos; positivity
  have hrestr : σ.restrict (Set.Ici m) = σ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hbelow
    simpa using hx
  have hint' : Integrable (yukawaKernel 1) σ := by
    rw [IntegrableOn, hrestr] at hint; exact hint
  obtain ⟨t, ht, hzero, hfin⟩ := (Integrable.aefinStronglyMeasurable hint').exists_set_sigmaFinite
  have hnull : σ tᶜ = 0 := by
    have h1 : ∀ᵐ x ∂(σ.restrict tᶜ), False := by
      filter_upwards [hzero] with x hx
      exact (hpos x).ne' hx
    rw [ae_iff] at h1
    simpa using h1
  have hrt : σ.restrict t = σ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    exact hnull
  rwa [hrt] at hfin

/-! ### Large-plateau limit of the reflected two-point pairing -/

/-- `ofReal`-valued Yukawa kernel at planar separation `z`, time separation `h`, mass `lam`. -/
private noncomputable def w11s10_k (z : ℝ × ℝ) (h lam : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (yukawaKernel (√(z.1 ^ 2 + z.2 ^ 2 + h ^ 2)) lam)

@[fun_prop]
private lemma w11s10_k_meas {α : Type*} [MeasurableSpace α] {z : α → ℝ × ℝ} {h l : α → ℝ}
    (hz : Measurable z) (hh : Measurable h) (hl : Measurable l) :
    Measurable (fun a => w11s10_k (z a) (h a) (l a)) := by
  unfold w11s10_k yukawaKernel
  fun_prop

/-- Laplace weight of the time profile. -/
private noncomputable def w11s10_W (H : ℝ → ℝ≥0∞) (lam : ℝ) : ℝ≥0∞ :=
  ∫⁻ s, H s * ENNReal.ofReal (Real.exp (-lam * s))

@[fun_prop]
private lemma w11s10_W_meas {H : ℝ → ℝ≥0∞} (hH : Measurable H) : Measurable (w11s10_W H) := by
  unfold w11s10_W
  fun_prop

/-- Time-smeared kernel as a function of the planar separation. -/
private noncomputable def w11s10_Psi (σ : Measure ℝ) (H : ℝ → ℝ≥0∞) (t : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ∫⁻ s', H (-s) * H (s' - t) * ∫⁻ lam, w11s10_k z (s - s') lam ∂σ

private lemma w11s10_Psi_meas (σ : Measure ℝ) [SFinite σ] {H : ℝ → ℝ≥0∞} (hH : Measurable H)
    (t : ℝ) : Measurable (w11s10_Psi σ H t) := by
  unfold w11s10_Psi
  fun_prop

/-- Exact value of the total integral of the time-smeared kernel. -/
private lemma w11s10_Psi_integral (σ : Measure ℝ) [SFinite σ] (m : ℝ) (hm : 0 < m)
    (hσ : ∀ᵐ lam ∂σ, m ≤ lam) {H : ℝ → ℝ≥0∞} (hH : Measurable H)
    (hHpos : ∀ s, s ≤ 0 → H s = 0) (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ z, w11s10_Psi σ H t z =
      ∫⁻ lam, ENNReal.ofReal (Real.exp (-lam * t)) *
        (w11s10_W H lam ^ 2 * ENNReal.ofReal (1 / (2 * lam))) ∂σ := by
  -- move the planar integral inside
  have step1 : ∫⁻ z, w11s10_Psi σ H t z =
      ∫⁻ s, ∫⁻ s', H (-s) * H (s' - t) * ∫⁻ lam, (∫⁻ z : ℝ × ℝ, w11s10_k z (s - s') lam) ∂σ := by
    unfold w11s10_Psi
    rw [lintegral_lintegral_swap
      (f := fun z s => ∫⁻ s', H (-s) * H (s' - t) * ∫⁻ lam, w11s10_k z (s - s') lam ∂σ)
      (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
    refine lintegral_congr fun s => ?_
    rw [lintegral_lintegral_swap
      (f := fun z s' => H (-s) * H (s' - t) * ∫⁻ lam, w11s10_k z (s - s') lam ∂σ)
      (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
    refine lintegral_congr fun s' => ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    congr 1
    rw [lintegral_lintegral_swap (f := fun z lam => w11s10_k z (s - s') lam)
      (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
  -- evaluate the planar integral
  have step2 : ∀ s s', H (-s) * H (s' - t) * ∫⁻ lam, (∫⁻ z : ℝ × ℝ, w11s10_k z (s - s') lam) ∂σ =
      ∫⁻ lam, (H (-s) * ENNReal.ofReal (Real.exp (-lam * (-s)))) *
        ((H (s' - t) * ENNReal.ofReal (Real.exp (-lam * (s' - t)))) *
        (ENNReal.ofReal (Real.exp (-lam * t)) * ENNReal.ofReal (1 / (2 * lam)))) ∂σ := by
    intro s s'
    by_cases h0 : H (-s) * H (s' - t) = 0
    · rw [h0, zero_mul]
      symm
      rw [lintegral_eq_zero_iff' (by fun_prop)]
      refine Eventually.of_forall fun lam => ?_
      show _ * _ = (0 : ℝ≥0∞)
      calc _ = (H (-s) * H (s' - t)) * (ENNReal.ofReal (Real.exp (-lam * (-s))) *
            (ENNReal.ofReal (Real.exp (-lam * (s' - t))) *
            (ENNReal.ofReal (Real.exp (-lam * t)) * ENNReal.ofReal (1 / (2 * lam))))) := by ring
        _ = 0 := by rw [h0, zero_mul]
    · have hs : s < 0 := by
        by_contra hcon
        exact h0 (by rw [hHpos (-s) (by linarith), zero_mul])
      have hs' : t < s' := by
        by_contra hcon
        exact h0 (by rw [hHpos (s' - t) (by linarith), mul_zero])
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr_ae ?_
      filter_upwards [hσ] with lam hlam
      have hlam0 : 0 < lam := lt_of_lt_of_le hm hlam
      have hpl : ∫⁻ z : ℝ × ℝ, w11s10_k z (s - s') lam =
          ENNReal.ofReal (Real.exp (-lam * (s' - s)) / (2 * lam)) := by
        rw [← w11s10_plane (s' - s) lam (by linarith) hlam0]
        refine lintegral_congr fun z => ?_
        unfold w11s10_k
        rw [show (s - s') ^ 2 = (s' - s) ^ 2 by ring]
      rw [hpl]
      have hexp : Real.exp (-lam * (s' - s)) / (2 * lam) =
          Real.exp (-lam * (-s)) * (Real.exp (-lam * (s' - t)) *
            (Real.exp (-lam * t) * (1 / (2 * lam)))) := by
        rw [show -lam * (s' - s) = -lam * (-s) + (-lam * (s' - t) + -lam * t) by ring,
          Real.exp_add, Real.exp_add]
        ring
      rw [hexp, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring
  rw [step1]
  simp_rw [step2]
  -- swap the mass integral outside
  have step3 : ∀ s, (∫⁻ s', ∫⁻ lam, (H (-s) * ENNReal.ofReal (Real.exp (-lam * (-s)))) *
        ((H (s' - t) * ENNReal.ofReal (Real.exp (-lam * (s' - t)))) *
        (ENNReal.ofReal (Real.exp (-lam * t)) * ENNReal.ofReal (1 / (2 * lam)))) ∂σ) =
      ∫⁻ lam, (H (-s) * ENNReal.ofReal (Real.exp (-lam * (-s)))) *
        (w11s10_W H lam *
        (ENNReal.ofReal (Real.exp (-lam * t)) * ENNReal.ofReal (1 / (2 * lam)))) ∂σ := by
    intro s
    rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
    refine lintegral_congr fun lam => ?_
    rw [lintegral_const_mul _ (by fun_prop), lintegral_mul_const _ (by fun_prop)]
    congr 2
    exact lintegral_sub_right_eq_self
      (fun s' => H s' * ENNReal.ofReal (Real.exp (-lam * s'))) t
  simp_rw [step3]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
  refine lintegral_congr fun lam => ?_
  rw [lintegral_mul_const _ (by fun_prop)]
  have hneg : ∫⁻ s, H (-s) * ENNReal.ofReal (Real.exp (-lam * (-s))) = w11s10_W H lam :=
    lintegral_neg_eq_self (fun s => H s * ENNReal.ofReal (Real.exp (-lam * s)))
  rw [hneg]
  ring

private lemma w11s10_lintegral_three {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ u : ℝ × ℝ, ∫⁻ s : ℝ, F (u.1, u.2, s) := by
  have h := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure ℝ)).lintegral_comp hF
  have h2 : ∫⁻ x, F x = ∫⁻ x, F x ∂((volume : Measure ℝ).prod
    ((volume : Measure ℝ).prod (volume : Measure ℝ))) := rfl
  rw [h2, ← h, lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]
  rfl

/-- Autocorrelation of the planar profile. -/
private noncomputable def w11s10_A (Θ : ℝ × ℝ → ℝ≥0∞) (w : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ u, Θ u * Θ (u - w)

@[fun_prop]
private lemma w11s10_A_meas {Θ : ℝ × ℝ → ℝ≥0∞} (hΘ : Measurable Θ) :
    Measurable (w11s10_A Θ) := by
  unfold w11s10_A
  fun_prop

private lemma w11s10_scale {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) (L : ℝ) (hL : 0 < L) :
    ∫⁻ u, G (L⁻¹ • u) = ENNReal.ofReal (L ^ 2) * ∫⁻ u, G u := by
  have h := Measure.map_addHaar_smul (volume : Measure (ℝ × ℝ)) (inv_ne_zero hL.ne')
  have h1 : ∫⁻ u, G (L⁻¹ • u) = ∫⁻ u, G u ∂(Measure.map (L⁻¹ • ·) volume) :=
    (lintegral_map hG (by fun_prop)).symm
  rw [h1, h, lintegral_smul_measure, smul_eq_mul]
  congr 2
  simp [abs_of_pos hL]

/-- The reflected pairing of two plateau functions, as an integral over the planar separation. -/
private lemma w11s10_total (σ : Measure ℝ) [SFinite σ] {Θ : ℝ × ℝ → ℝ≥0∞} (hΘ : Measurable Θ)
    {H : ℝ → ℝ≥0∞} (hH : Measurable H) (L : ℝ) (hL : 0 < L) (a : ℝ × ℝ) (t : ℝ) :
    ∫⁻ x : ℝ × ℝ × ℝ, ∫⁻ y : ℝ × ℝ × ℝ,
        (Θ (L⁻¹ • (x.1, x.2.1)) * H (-x.2.2)) *
          (Θ (L⁻¹ • ((y.1, y.2.1) - a)) * H (y.2.2 - t)) *
          ∫⁻ lam, w11s10_k ((x.1, x.2.1) - (y.1, y.2.1)) (x.2.2 - y.2.2) lam ∂σ =
      ENNReal.ofReal (L ^ 2) *
        ∫⁻ z, w11s10_Psi σ H t z * w11s10_A Θ (L⁻¹ • (z + a)) := by
  have hΨ := w11s10_Psi_meas σ hH t
  rw [w11s10_lintegral_three (by fun_prop)]
  have step1 : ∀ u : ℝ × ℝ, (∫⁻ s : ℝ, ∫⁻ y : ℝ × ℝ × ℝ,
        (Θ (L⁻¹ • (u.1, u.2)) * H (-s)) *
          (Θ (L⁻¹ • ((y.1, y.2.1) - a)) * H (y.2.2 - t)) *
          ∫⁻ lam, w11s10_k ((u.1, u.2) - (y.1, y.2.1)) (s - y.2.2) lam ∂σ) =
      ∫⁻ z, w11s10_Psi σ H t z * (Θ (L⁻¹ • u) * Θ (L⁻¹ • u - L⁻¹ • (z + a))) := by
    intro u
    have h1 : ∀ s : ℝ, (∫⁻ y : ℝ × ℝ × ℝ,
        (Θ (L⁻¹ • (u.1, u.2)) * H (-s)) *
          (Θ (L⁻¹ • ((y.1, y.2.1) - a)) * H (y.2.2 - t)) *
          ∫⁻ lam, w11s10_k ((u.1, u.2) - (y.1, y.2.1)) (s - y.2.2) lam ∂σ) =
        ∫⁻ v : ℝ × ℝ, ∫⁻ s' : ℝ, (Θ (L⁻¹ • u) * Θ (L⁻¹ • (v - a))) *
          (H (-s) * H (s' - t) * ∫⁻ lam, w11s10_k (u - v) (s - s') lam ∂σ) := by
      intro s
      rw [w11s10_lintegral_three (by fun_prop)]
      refine lintegral_congr fun v => lintegral_congr fun s' => ?_
      ring
    simp_rw [h1]
    rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
    have h2 : ∀ v : ℝ × ℝ, (∫⁻ s : ℝ, ∫⁻ s' : ℝ, (Θ (L⁻¹ • u) * Θ (L⁻¹ • (v - a))) *
          (H (-s) * H (s' - t) * ∫⁻ lam, w11s10_k (u - v) (s - s') lam ∂σ)) =
        (Θ (L⁻¹ • u) * Θ (L⁻¹ • (v - a))) * w11s10_Psi σ H t (u - v) := by
      intro v
      unfold w11s10_Psi
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun s => ?_
      rw [← lintegral_const_mul _ (by fun_prop)]
    simp_rw [h2]
    rw [← lintegral_sub_left_eq_self
      (fun v => (Θ (L⁻¹ • u) * Θ (L⁻¹ • (v - a))) * w11s10_Psi σ H t (u - v)) u]
    refine lintegral_congr fun z => ?_
    have e1 : u - (u - z) = z := by abel
    have e2 : L⁻¹ • (u - z - a) = L⁻¹ • u - L⁻¹ • (z + a) := by
      rw [← smul_sub]; congr 1; abel
    rw [e1, e2]
    ring
  simp_rw [step1]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop)),
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun z => ?_
  rw [lintegral_const_mul _ (by fun_prop),
    w11s10_scale (G := fun u => Θ u * Θ (u - L⁻¹ • (z + a))) (by fun_prop) L hL]
  unfold w11s10_A
  ring

private lemma w11s10_A_tendsto {θ : ℝ × ℝ → ℝ} (hθ : Continuous θ) {M : ℝ}
    (hM : ∀ u, θ u ≤ M) (hfin : ∫⁻ u, ENNReal.ofReal (θ u) ≠ ⊤)
    {w : ℕ → ℝ × ℝ} (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => w11s10_A (fun u => ENNReal.ofReal (θ u)) (w n)) atTop
      (𝓝 (w11s10_A (fun u => ENNReal.ofReal (θ u)) 0)) := by
  unfold w11s10_A
  refine tendsto_lintegral_of_dominated_convergence
    (fun u => ENNReal.ofReal (θ u) * ENNReal.ofReal M) (fun n => by fun_prop)
    (fun n => Eventually.of_forall fun u => ?_) ?_ (Eventually.of_forall fun u => ?_)
  · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hM _)) _
  · rw [lintegral_mul_const _ (by fun_prop)]
    exact ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top
  · refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
    refine (ENNReal.continuous_ofReal.tendsto _).comp ((hθ.tendsto _).comp ?_)
    exact tendsto_const_nhds.sub hw

private lemma w11s10_limit {θ : ℝ × ℝ → ℝ} (hθ : Continuous θ) {M : ℝ}
    (hM : ∀ u, θ u ≤ M) (hfin : ∫⁻ u, ENNReal.ofReal (θ u) ≠ ⊤)
    {Ψ : ℝ × ℝ → ℝ≥0∞} (hΨ : Measurable Ψ) (hΨfin : ∫⁻ z, Ψ z ≠ ⊤) (a : ℝ × ℝ) :
    Tendsto (fun n : ℕ => ∫⁻ z, Ψ z *
        w11s10_A (fun u => ENNReal.ofReal (θ u)) (((n : ℝ) + 1)⁻¹ • (z + a))) atTop
      (𝓝 (∫⁻ z, Ψ z * w11s10_A (fun u => ENNReal.ofReal (θ u)) 0)) := by
  have hΘ : Measurable (fun u => ENNReal.ofReal (θ u)) := by fun_prop
  refine tendsto_lintegral_of_dominated_convergence
    (fun z => Ψ z * ((∫⁻ u, ENNReal.ofReal (θ u)) * ENNReal.ofReal M)) (fun n => by fun_prop)
    (fun n => Eventually.of_forall fun z => ?_) ?_ ?_
  · refine mul_le_mul_right ?_ _
    unfold w11s10_A
    rw [← lintegral_mul_const _ (by fun_prop)]
    exact lintegral_mono fun u => mul_le_mul_right (ENNReal.ofReal_le_ofReal (hM _)) _
  · rw [lintegral_mul_const _ hΨ]
    exact ENNReal.mul_ne_top hΨfin (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top)
  · filter_upwards [ae_lt_top hΨ hΨfin] with z hz
    refine ENNReal.Tendsto.const_mul (w11s10_A_tendsto hθ hM hfin ?_) (Or.inr hz.ne)
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using h1.smul_const (z + a)

/-! ### Passing from Bochner integrals to `lintegral` -/

private lemma w11s10_kl_eq (σ : Measure ℝ) (m : ℝ) (hσ : ∀ᵐ lam ∂σ, m ≤ lam) (z : ℝ × ℝ)
    (h : ℝ) : kallenLehmannCov σ m (√(z.1 ^ 2 + z.2 ^ 2 + h ^ 2)) =
      (∫⁻ lam, w11s10_k z h lam ∂σ).toReal := by
  have hrestr : σ.restrict (Set.Ici m) = σ := Measure.restrict_eq_self_of_ae_mem hσ
  unfold kallenLehmannCov w11s10_k
  rw [hrestr, integral_eq_lintegral_of_nonneg_ae]
  · refine Eventually.of_forall fun lam => ?_
    have := Real.pi_pos
    simp only [Pi.zero_apply, yukawaKernel]
    positivity
  · unfold yukawaKernel
    exact Measurable.aestronglyMeasurable (by fun_prop)

private lemma w11s10_toReal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {G : X × Y → ℝ≥0∞} (hG : Measurable G)
    (hfin : ∫⁻ x, ∫⁻ y, G (x, y) ∂ν ∂μ ≠ ⊤) :
    ∫ x, ∫ y, (G (x, y)).toReal ∂ν ∂μ = (∫⁻ x, ∫⁻ y, G (x, y) ∂ν ∂μ).toReal := by
  have hm : Measurable (fun x => ∫⁻ y, G (x, y) ∂ν) := by fun_prop
  have hae := ae_lt_top hm hfin
  rw [← integral_toReal hm.aemeasurable hae]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  exact integral_toReal (by fun_prop) (ae_lt_top (by fun_prop) hx.ne)

/-! ### The plateau test functions -/

private lemma w11s10_lintegral_ne_zero {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure] {g : X → ℝ}
    (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x) {x0 : X} (hx0 : 0 < g x0) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≠ 0 := by
  intro h
  rw [lintegral_eq_zero_iff (by fun_prop)] at h
  have h1 : g =ᵐ[μ] fun _ => (0 : ℝ) := by
    filter_upwards [h] with x hx
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hg0 x)
  have h2 := (hg.ae_eq_iff_eq μ continuous_const).mp h1
  exact hx0.ne' (congrFun h2 x0)

private lemma w11s10_plateau (σ : Measure ℝ) (m : ℝ) (hm : 0 < m)
    (hbelow : σ (Set.Iio m) = 0)
    (hint : ∀ r : ℝ, 0 < r → IntegrableOn (fun lam => yukawaKernel r lam) (Set.Ici m) σ) :
    ∃ (f : ℕ → (ℝ × ℝ × ℝ) → ℝ) (τ : Measure ℝ), IsFiniteMeasure τ ∧ σ ≪ τ ∧ τ ≪ σ ∧
      (∀ n, (ContDiff ℝ (⊤ : ℕ∞) (f n) ∧ HasCompactSupport (f n)) ∧
        tsupport (f n) ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}) ∧
      ∀ (a : ℝ × ℝ) (t : ℝ), 0 ≤ t →
        Tendsto (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ *
          ∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ,
            f n (x.1, x.2.1, -x.2.2) * f n (y.1 - a.1, y.2.1 - a.2, y.2.2 - t) *
              kallenLehmannCov σ m
                (√((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)))
          atTop (𝓝 (∫ lam, Real.exp (-t * lam) ∂τ)) := by
  have hpi := Real.pi_pos
  have hσ : ∀ᵐ lam ∂σ, m ≤ lam := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hbelow
    simpa using hx
  have hrestr : σ.restrict (Set.Ici m) = σ := Measure.restrict_eq_self_of_ae_mem hσ
  have : SigmaFinite σ := w11s10_sigmaFinite σ m hbelow (hint 1 one_pos)
  let θ : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let η : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set Θ : ℝ × ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (θ u) with hΘdef
  set H : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (η s) with hHdef
  have hθc : Continuous θ := θ.continuous
  have hηc : Continuous η := η.continuous
  have hΘ : Measurable Θ := by fun_prop
  have hH : Measurable H := by fun_prop
  have hΘfin : ∫⁻ u, Θ u ≠ ⊤ :=
    ((hθc.integrable_of_hasCompactSupport θ.hasCompactSupport).lintegral_lt_top).ne
  have hHfin : ∫⁻ s, H s ≠ ⊤ :=
    ((hηc.integrable_of_hasCompactSupport η.hasCompactSupport).lintegral_lt_top).ne
  have hη1 : ∀ s, η s ≠ 0 → 1 < s := by
    intro s hs
    have h1 : s ∈ Function.support η := hs
    rw [η.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h1
    have : η.rOut = 1 := rfl
    linarith [h1.1]
  have hH1 : ∀ s, H s ≠ 0 → 1 < s := by
    intro s hs
    refine hη1 s fun h => hs ?_
    simp [hHdef, h]
  have hHpos : ∀ s, s ≤ 0 → H s = 0 := by
    intro s hs
    by_contra h
    linarith [hH1 s h]
  -- the limiting density
  set g : ℝ → ℝ≥0∞ := fun lam => w11s10_W H lam ^ 2 * ENNReal.ofReal (1 / (2 * lam)) with hgdef
  have hg : Measurable g := by fun_prop
  have hA0 : w11s10_A Θ 0 ≠ 0 := by
    have h1 : w11s10_A Θ 0 = ∫⁻ u, ENNReal.ofReal (θ u * θ u) := by
      unfold w11s10_A
      refine lintegral_congr fun u => ?_
      rw [sub_zero, hΘdef, ENNReal.ofReal_mul θ.nonneg]
    rw [h1]
    refine w11s10_lintegral_ne_zero (by fun_prop)
      (fun u => mul_nonneg θ.nonneg θ.nonneg) (x0 := 0) ?_
    have h0 : θ 0 = 1 := θ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [θ]))
    rw [h0]; norm_num
  have hAle : ∀ w, w11s10_A Θ w ≤ (∫⁻ u, Θ u) * ENNReal.ofReal 1 := by
    intro w
    unfold w11s10_A
    rw [← lintegral_mul_const _ hΘ]
    exact lintegral_mono fun u => mul_le_mul_right (ENNReal.ofReal_le_ofReal θ.le_one) _
  have hAbd : (∫⁻ u, Θ u) * ENNReal.ofReal 1 ≠ ⊤ :=
    ENNReal.mul_ne_top hΘfin ENNReal.ofReal_ne_top
  have hA0fin : w11s10_A Θ 0 ≠ ⊤ := ((hAle 0).trans_lt (lt_top_iff_ne_top.mpr hAbd)).ne
  have hWle : ∀ lam, 0 ≤ lam →
      w11s10_W H lam ≤ (∫⁻ s, H s) * ENNReal.ofReal (Real.exp (-lam)) := by
    intro lam hlam
    unfold w11s10_W
    rw [← lintegral_mul_const _ hH]
    refine lintegral_mono fun s => ?_
    by_cases hs : H s = 0
    · simp [hs]
    · have h1 := hH1 s hs
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
      nlinarith
  have hgfin : ∫⁻ lam, g lam ∂σ ≠ ⊤ := by
    have h2 := (hint 2 two_pos)
    rw [IntegrableOn, hrestr] at h2
    have h3 : ∫⁻ lam, g lam ∂σ ≤ ∫⁻ lam, ((∫⁻ s, H s) ^ 2 * ENNReal.ofReal (4 * Real.pi / m)) *
        ENNReal.ofReal (yukawaKernel 2 lam) ∂σ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hσ] with lam hlam
      have hlam0 : 0 < lam := lt_of_lt_of_le hm hlam
      calc g lam ≤ ((∫⁻ s, H s) * ENNReal.ofReal (Real.exp (-lam))) ^ 2 *
            ENNReal.ofReal (1 / (2 * lam)) := by
              exact mul_le_mul_left (pow_le_pow_left' (hWle lam hlam0.le) 2) _
        _ = (∫⁻ s, H s) ^ 2 * ENNReal.ofReal (Real.exp (-lam) ^ 2 * (1 / (2 * lam))) := by
              rw [mul_pow, mul_assoc, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
                ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ (∫⁻ s, H s) ^ 2 *
            ENNReal.ofReal ((4 * Real.pi / m) * yukawaKernel 2 lam) := by
              refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
              have e1 : (4 * Real.pi / m) * yukawaKernel 2 lam =
                  Real.exp (-lam) ^ 2 * (1 / (2 * m)) := by
                unfold yukawaKernel
                rw [← Real.exp_nat_mul]
                rw [show ((2 : ℕ) : ℝ) * -lam = -lam * 2 by push_cast; ring]
                field_simp
              rw [e1]
              gcongr
        _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    refine (h3.trans_lt ?_).ne
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top hHfin)
      ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top hHfin) ENNReal.ofReal_ne_top)) (Integrable.lintegral_lt_top h2)
  have hdens : Measurable (fun lam => w11s10_A Θ 0 * g lam) := by fun_prop
  have hτfin : IsFiniteMeasure (σ.withDensity (fun lam => w11s10_A Θ 0 * g lam)) := by
    refine isFiniteMeasure_withDensity ?_
    rw [lintegral_const_mul _ hg]
    exact ENNReal.mul_ne_top hA0fin hgfin
  have hτac : σ.withDensity (fun lam => w11s10_A Θ 0 * g lam) ≪ σ :=
    withDensity_absolutelyContinuous _ _
  have hστ : σ ≪ σ.withDensity (fun lam => w11s10_A Θ 0 * g lam) := by
    refine withDensity_absolutelyContinuous' hdens.aemeasurable ?_
    filter_upwards [hσ] with lam hlam
    have hlam0 : 0 < lam := lt_of_lt_of_le hm hlam
    refine mul_ne_zero hA0 (mul_ne_zero (pow_ne_zero 2 ?_) ?_)
    · have h1 : w11s10_W H lam = ∫⁻ s, ENNReal.ofReal (η s * Real.exp (-lam * s)) := by
        unfold w11s10_W
        refine lintegral_congr fun s => ?_
        rw [ENNReal.ofReal_mul η.nonneg]
      rw [h1]
      refine w11s10_lintegral_ne_zero (by fun_prop)
        (fun s => mul_nonneg η.nonneg (Real.exp_pos _).le) (x0 := 2) ?_
      have h0 : η 2 = 1 :=
        η.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [η]))
      rw [h0]; positivity
    · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine ⟨fun n x => θ (((n : ℝ) + 1)⁻¹ • (x.1, x.2.1)) * η x.2.2,
    σ.withDensity (fun lam => w11s10_A Θ 0 * g lam), hτfin, hστ, hτac, ?_, ?_⟩
  · intro n
    have hL : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsub : Function.support (fun x : ℝ × ℝ × ℝ =>
        θ (((n : ℝ) + 1)⁻¹ • (x.1, x.2.1)) * η x.2.2) ⊆
        Metric.closedBall (0 : ℝ) (2 * ((n : ℝ) + 1)) ×ˢ
          (Metric.closedBall (0 : ℝ) (2 * ((n : ℝ) + 1)) ×ˢ Metric.closedBall (2 : ℝ) 1) := by
      intro x hx
      have h1 : θ (((n : ℝ) + 1)⁻¹ • (x.1, x.2.1)) ≠ 0 := left_ne_zero_of_mul hx
      have h2 : η x.2.2 ≠ 0 := right_ne_zero_of_mul hx
      have h1' : ((n : ℝ) + 1)⁻¹ • (x.1, x.2.1) ∈ Function.support θ := h1
      have h2' : x.2.2 ∈ Function.support η := h2
      rw [θ.support_eq, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hL.le,
        inv_mul_lt_iff₀ hL] at h1'
      rw [η.support_eq] at h2'
      have h3 : ‖(x.1, x.2.1)‖ ≤ 2 * ((n : ℝ) + 1) := by
        have : θ.rOut = 2 := rfl
        rw [this] at h1'
        linarith
      refine ⟨?_, ?_, Metric.ball_subset_closedBall h2'⟩
      · exact mem_closedBall_zero_iff.mpr ((norm_fst_le (x.1, x.2.1)).trans h3)
      · exact mem_closedBall_zero_iff.mpr ((norm_snd_le (x.1, x.2.1)).trans h3)
    have hcpt : IsCompact (Metric.closedBall (0 : ℝ) (2 * ((n : ℝ) + 1)) ×ˢ
          (Metric.closedBall (0 : ℝ) (2 * ((n : ℝ) + 1)) ×ˢ Metric.closedBall (2 : ℝ) 1)) :=
      (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    have htsub := closure_minimal hsub hcpt.isClosed
    refine ⟨⟨?_, hcpt.of_isClosed_subset (isClosed_tsupport _) htsub⟩, ?_⟩
    · exact (θ.contDiff.comp (by fun_prop)).mul (η.contDiff.comp (by fun_prop))
    · intro x hx
      have h1 := (htsub hx).2.2
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at h1
      show 0 < x.2.2
      linarith [h1.1]
  · intro a t ht
    have hΨ := w11s10_Psi_meas σ hH t
    have hΨint := w11s10_Psi_integral σ m hm hσ hH hHpos t ht
    have hΨfin : ∫⁻ z, w11s10_Psi σ H t z ≠ ⊤ := by
      rw [hΨint]
      refine (lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hgfin)).ne
      refine lintegral_mono_ae ?_
      filter_upwards [hσ] with lam hlam
      have hlam0 : 0 < lam := lt_of_lt_of_le hm hlam
      calc ENNReal.ofReal (Real.exp (-lam * t)) * g lam ≤ 1 * g lam := by
            refine mul_le_mul_left ?_ _
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
            nlinarith
        _ = g lam := one_mul _
    have hlim := w11s10_limit hθc (M := 1) (fun u => θ.le_one) hΘfin hΨ hΨfin a
    have hIfin : ∀ w : ℝ × ℝ → ℝ × ℝ,
        ∫⁻ z, w11s10_Psi σ H t z * w11s10_A Θ (w z) ≠ ⊤ := by
      intro w
      refine (lt_of_le_of_lt (lintegral_mono fun z => mul_le_mul_right (hAle _) _) ?_).ne
      rw [lintegral_mul_const _ hΨ]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hΨfin) (lt_top_iff_ne_top.mpr hAbd)
    have hval : (∫⁻ z, w11s10_Psi σ H t z * w11s10_A Θ 0).toReal =
        ∫ lam, Real.exp (-t * lam) ∂(σ.withDensity (fun lam => w11s10_A Θ 0 * g lam)) := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun lam => (Real.exp_pos _).le) (by fun_prop),
        lintegral_withDensity_eq_lintegral_mul _ hdens (by fun_prop),
        lintegral_mul_const _ hΨ, hΨint, ← lintegral_mul_const _ (by fun_prop)]
      congr 1
      refine lintegral_congr fun lam => ?_
      simp only [Pi.mul_apply]
      rw [show -t * lam = -lam * t by ring]
      ring
    rw [← hval]
    refine ((ENNReal.tendsto_toReal (hIfin fun _ => 0)).comp hlim).congr fun n => ?_
    have hL : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have htot := w11s10_total σ hΘ hH ((n : ℝ) + 1) hL a t
    have htotfin : ENNReal.ofReal (((n : ℝ) + 1) ^ 2) *
        ∫⁻ z, w11s10_Psi σ H t z * w11s10_A Θ (((n : ℝ) + 1)⁻¹ • (z + a)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hIfin _)
    have hreal := w11s10_toReal (μ := (volume : Measure (ℝ × ℝ × ℝ)))
      (ν := (volume : Measure (ℝ × ℝ × ℝ)))
      (G := fun p => (Θ (((n : ℝ) + 1)⁻¹ • (p.1.1, p.1.2.1)) * H (-p.1.2.2)) *
          (Θ (((n : ℝ) + 1)⁻¹ • ((p.2.1, p.2.2.1) - a)) * H (p.2.2.2 - t)) *
          ∫⁻ lam, w11s10_k ((p.1.1, p.1.2.1) - (p.2.1, p.2.2.1)) (p.1.2.2 - p.2.2.2) lam ∂σ)
      (by fun_prop) (by simpa only [htot] using htotfin)
    simp only [htot] at hreal
    rw [Function.comp_apply, eq_inv_mul_iff_mul_eq₀ (by positivity)]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    rw [← hreal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hkl := w11s10_kl_eq σ m hσ ((x.1, x.2.1) - (y.1, y.2.1)) (x.2.2 - y.2.2)
    simp only [Prod.mk_sub_mk] at hkl
    simp only [ENNReal.toReal_mul, hΘdef, hHdef, ENNReal.toReal_ofReal θ.nonneg,
      ENNReal.toReal_ofReal η.nonneg, Prod.mk_sub_mk, ← hkl]
    rfl

/-! ### From Laplace transforms and momentum concentration to the gap of the mass measure -/

private lemma w11s10_exp_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {E : X → ℝ} (hE : Measurable E) (hE0 : ∀ᵐ x ∂μ, 0 ≤ E x)
    {φ : ℝ → ℝ} (hφ : Continuous φ) : Integrable (fun x => φ (Real.exp (-E x))) μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφ.continuousOn
  refine (integrable_const C).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [hE0] with x hx
  exact hC _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩

private lemma w11s10_gap (m ε : ℝ) (hm : 0 < m) (hε : 0 < ε) (τ : Measure ℝ) [IsFiniteMeasure τ]
    (hτ : ∀ᵐ lam ∂τ, m ≤ lam) (ν : ℕ → Measure (ℝ × ℝ × ℝ)) [∀ n, IsFiniteMeasure (ν n)]
    (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n)
    (hν : ∀ n, ∀ᵐ k ∂(ν n), m ≤ k.2.2 ∧
      (k.2.2 < m + 2 * ε → k.1 ^ 2 + k.2.1 ^ 2 = k.2.2 ^ 2 - m ^ 2))
    (hE : ∀ i : ℕ, Tendsto (fun n => s n * ∫ k, Real.exp (-(i : ℝ) * k.2.2) ∂(ν n)) atTop
      (𝓝 (∫ lam, Real.exp (-(i : ℝ) * lam) ∂τ)))
    (h1 : Tendsto (fun n => s n * ∫ k, (1 - Real.cos ((m + 2 * ε)⁻¹ * k.1)) ∂(ν n)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => s n * ∫ k, (1 - Real.cos ((m + 2 * ε)⁻¹ * k.2.1)) ∂(ν n)) atTop
      (𝓝 0)) :
    τ (Set.Ioo m (m + 2 * ε)) = 0 := by
  have hpi := Real.pi_pos
  set b : ℝ := m + 2 * ε with hb
  have hb0 : 0 < b := by positivity
  have hτ0 : ∀ᵐ lam ∂τ, (0 : ℝ) ≤ lam := by
    filter_upwards [hτ] with lam h using hm.le.trans h
  have hν0 : ∀ n, ∀ᵐ k ∂(ν n), (0 : ℝ) ≤ k.2.2 := fun n => by
    filter_upwards [hν n] with k h using hm.le.trans h.1
  have hintτ : ∀ {φ : ℝ → ℝ}, Continuous φ → Integrable (fun lam => φ (Real.exp (-lam))) τ :=
    fun hφ => w11s10_exp_integrable measurable_id hτ0 hφ
  have hintν : ∀ {φ : ℝ → ℝ}, Continuous φ → ∀ n,
      Integrable (fun k : ℝ × ℝ × ℝ => φ (Real.exp (-k.2.2))) (ν n) :=
    fun hφ n => w11s10_exp_integrable (by fun_prop) (hν0 n) hφ
  -- polynomial test functions
  have hpoly : ∀ p : Polynomial ℝ,
      Tendsto (fun n => s n * ∫ k, p.eval (Real.exp (-k.2.2)) ∂(ν n)) atTop
        (𝓝 (∫ lam, p.eval (Real.exp (-lam)) ∂τ)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      rw [integral_add (hintτ p.continuous) (hintτ q.continuous)]
      refine (hp.add hq).congr fun n => ?_
      rw [integral_add (hintν p.continuous n) (hintν q.continuous n)]
      ring
    | monomial i c =>
      have e1 : ∀ x : ℝ, (Polynomial.monomial i c).eval (Real.exp (-x)) =
          c * Real.exp (-(i : ℝ) * x) := by
        intro x
        rw [Polynomial.eval_monomial, ← Real.exp_nat_mul]
        congr 2; ring
      simp only [e1, integral_const_mul]
      refine ((hE i).const_mul c).congr fun n => ?_
      ring
  -- the bump in the variable `exp (-E)`
  set g : ℝ → ℝ := fun u => max 0 (min (u - Real.exp (-b)) (Real.exp (-m) - u)) with hg
  have hgc : Continuous g := by fun_prop
  have hg0 : ∀ u, 0 ≤ g u := fun u => le_max_left _ _
  have hgpos : ∀ lam ∈ Set.Ioo m b, 0 < g (Real.exp (-lam)) := by
    intro lam hlam
    refine lt_max_of_lt_right (lt_min ?_ ?_)
    · exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [hlam.2]))
    · exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [hlam.1]))
  set D : ℝ := Real.pi ^ 2 * b ^ 2 / (4 * m) with hD
  have hD0 : 0 ≤ D := by positivity
  have hgle : ∀ n, ∀ᵐ k ∂(ν n), g (Real.exp (-k.2.2)) ≤
      D * ((1 - Real.cos (b⁻¹ * k.1)) + (1 - Real.cos (b⁻¹ * k.2.1))) := by
    intro n
    filter_upwards [hν n] with k hk
    have hc1 := Real.cos_le_one (b⁻¹ * k.1)
    have hc2 := Real.cos_le_one (b⁻¹ * k.2.1)
    have hrhs : 0 ≤ D * ((1 - Real.cos (b⁻¹ * k.1)) + (1 - Real.cos (b⁻¹ * k.2.1))) :=
      mul_nonneg hD0 (by linarith)
    by_cases hkb : k.2.2 < b
    · have hshell := hk.2 hkb
      have hEm := hk.1
      have hE2 : k.2.2 ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (hm.le.trans hEm) hkb.le 2
      have habs : ∀ q : ℝ, q ^ 2 ≤ b ^ 2 → |b⁻¹ * q| ≤ Real.pi := by
        intro q hq
        have h3 : |q| ≤ b := abs_le_of_sq_le_sq hq hb0.le
        rw [abs_mul, abs_of_pos (inv_pos.mpr hb0)]
        calc b⁻¹ * |q| ≤ b⁻¹ * b := by gcongr
          _ = 1 := inv_mul_cancel₀ hb0.ne'
          _ ≤ Real.pi := by linarith [Real.two_le_pi]
      have h4 := Real.cos_le_one_sub_mul_cos_sq
        (habs k.1 (by nlinarith [sq_nonneg k.2.1, sq_nonneg m]))
      have h5 := Real.cos_le_one_sub_mul_cos_sq
        (habs k.2.1 (by nlinarith [sq_nonneg k.1, sq_nonneg m]))
      have h6 : D * (2 / Real.pi ^ 2 * (b⁻¹ * k.1) ^ 2 + 2 / Real.pi ^ 2 * (b⁻¹ * k.2.1) ^ 2) =
          (k.1 ^ 2 + k.2.1 ^ 2) / (2 * m) := by
        rw [hD]; field_simp; ring
      have h7 : k.2.2 - m ≤ (k.1 ^ 2 + k.2.1 ^ 2) / (2 * m) := by
        rw [hshell, le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hEm) (sub_nonneg.mpr hEm)]
      have h8 : g (Real.exp (-k.2.2)) ≤ k.2.2 - m := by
        refine max_le (by linarith) ((min_le_right _ _).trans ?_)
        have e1 : Real.exp (-k.2.2) = Real.exp (-m) * Real.exp (-(k.2.2 - m)) := by
          rw [← Real.exp_add]; congr 1; ring
        have e2 := Real.add_one_le_exp (-(k.2.2 - m))
        have e3 : Real.exp (-m) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have e4 := Real.exp_pos (-m)
        have e5 : Real.exp (-(k.2.2 - m)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        rw [e1]
        nlinarith [mul_nonneg (sub_nonneg.mpr e3) (sub_nonneg.mpr e5)]
      calc g (Real.exp (-k.2.2)) ≤ (k.1 ^ 2 + k.2.1 ^ 2) / (2 * m) := h8.trans h7
        _ = D * (2 / Real.pi ^ 2 * (b⁻¹ * k.1) ^ 2 + 2 / Real.pi ^ 2 * (b⁻¹ * k.2.1) ^ 2) :=
            h6.symm
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ hD0
            linarith
    · have h3 : g (Real.exp (-k.2.2)) = 0 := by
        refine max_eq_left ((min_le_left _ _).trans ?_)
        exact sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith [not_lt.mp hkb]))
      rw [h3]; exact hrhs
  have hcosint : ∀ n (q : ℝ × ℝ × ℝ → ℝ), Measurable q →
      Integrable (fun k => 1 - Real.cos (b⁻¹ * q k)) (ν n) := by
    intro n q hq
    refine (integrable_const (2 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine Eventually.of_forall fun k => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.cos_le_one (b⁻¹ * q k), Real.neg_one_le_cos (b⁻¹ * q k)]
  set J : ℝ := ∫ lam, g (Real.exp (-lam)) ∂τ with hJ
  set T : ℝ := ∫ _, (1 : ℝ) ∂τ with hT
  have hTlim : Tendsto (fun n => s n * ∫ _, (1 : ℝ) ∂(ν n)) atTop (𝓝 T) := by
    have h3 := hE 0
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero] at h3
    exact h3
  have hT0 : 0 ≤ T := integral_nonneg fun _ => zero_le_one
  have key : ∀ δ : ℝ, 0 < δ → J ≤ 2 * δ * T := by
    intro δ hδ
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hgc.continuousOn δ hδ
    have hp' : ∀ x : ℝ, 0 ≤ x → |p.eval (Real.exp (-x)) - g (Real.exp (-x))| < δ := fun x hx =>
      hp _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    have hJ1 : J ≤ (∫ lam, p.eval (Real.exp (-lam)) ∂τ) + δ * T := by
      rw [hJ, hT, ← integral_const_mul, ← integral_add (hintτ p.continuous)
        ((integrable_const _).const_mul _)]
      refine integral_mono_ae (hintτ hgc) ((hintτ p.continuous).add
        ((integrable_const _).const_mul _)) ?_
      filter_upwards [hτ0] with lam hlam
      have := (abs_lt.mp (hp' lam hlam)).1
      linarith
    have hJ2 : (∫ lam, p.eval (Real.exp (-lam)) ∂τ) ≤ δ * T := by
      have hlim := ((h1.add h2).const_mul D).add (hTlim.const_mul δ)
      simp only [add_zero, mul_zero, zero_add] at hlim
      refine le_of_tendsto_of_tendsto' (hpoly p) hlim fun n => ?_
      have hle : ∫ k, p.eval (Real.exp (-k.2.2)) ∂(ν n) ≤
          D * ((∫ k, (1 - Real.cos (b⁻¹ * k.1)) ∂(ν n)) +
            ∫ k, (1 - Real.cos (b⁻¹ * k.2.1)) ∂(ν n)) + δ * ∫ _, (1 : ℝ) ∂(ν n) := by
        have hi1 : Integrable (fun k : ℝ × ℝ × ℝ => 1 - Real.cos (b⁻¹ * k.1)) (ν n) :=
          hcosint n _ measurable_fst
        have hi2 : Integrable (fun k : ℝ × ℝ × ℝ => 1 - Real.cos (b⁻¹ * k.2.1)) (ν n) :=
          hcosint n (fun k => k.2.1) (by fun_prop)
        have hi3 : Integrable (fun k : ℝ × ℝ × ℝ =>
            D * ((1 - Real.cos (b⁻¹ * k.1)) + (1 - Real.cos (b⁻¹ * k.2.1)))) (ν n) :=
          (hi1.add hi2).const_mul D
        have hi4 : Integrable (fun _ : ℝ × ℝ × ℝ => δ * (1 : ℝ)) (ν n) := integrable_const _
        rw [← integral_add hi1 hi2, ← integral_const_mul, ← integral_const_mul,
          ← integral_add hi3 hi4]
        refine integral_mono_ae (hintν p.continuous n) (hi3.add hi4) ?_
        filter_upwards [hν0 n, hgle n] with k hk0 hk1
        have := (abs_lt.mp (hp' _ hk0)).2
        linarith
      calc s n * ∫ k, p.eval (Real.exp (-k.2.2)) ∂(ν n) ≤ s n * _ :=
            mul_le_mul_of_nonneg_left hle (hs n)
        _ = _ := by ring
    linarith
  have hJ0 : J ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have h3 := key (J / (4 * (T + 1))) (by positivity)
    have h4 : 2 * (J / (4 * (T + 1))) * T ≤ J / 2 := by
      rw [show 2 * (J / (4 * (T + 1))) * T = (J / 2) * (T / (T + 1)) by field_simp; ring]
      have : T / (T + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      nlinarith
    linarith
  have hJeq : J = 0 := le_antisymm hJ0 (integral_nonneg fun _ => hg0 _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => hg0 _) (hintτ hgc)).mp hJeq
  rw [Filter.EventuallyEq, ae_iff] at hae
  refine measure_mono_null (fun lam hlam => ?_) hae
  exact (hgpos lam hlam).ne'

/-! ### Exponential decay of the reflected pairing when the mass measure starts at `M` -/

private lemma w11s10_kl_decay (σ : Measure ℝ) (m M : ℝ) (hσ : ∀ᵐ lam ∂σ, m ≤ lam)
    (hσM : ∀ᵐ lam ∂σ, M ≤ lam)
    (hint : ∀ r : ℝ, 0 < r → IntegrableOn (fun lam => yukawaKernel r lam) (Set.Ici m) σ)
    (r0 r : ℝ) (hr0 : 0 < r0) (hr : r0 ≤ r) :
    0 ≤ kallenLehmannCov σ m r ∧
      kallenLehmannCov σ m r ≤ Real.exp (-M * (r - r0)) * kallenLehmannCov σ m r0 := by
  have hpi := Real.pi_pos
  have hrp : 0 < r := hr0.trans_le hr
  have hrestr : σ.restrict (Set.Ici m) = σ := Measure.restrict_eq_self_of_ae_mem hσ
  unfold kallenLehmannCov
  constructor
  · refine integral_nonneg fun lam => ?_
    simp only [Pi.zero_apply, yukawaKernel]; positivity
  · rw [← integral_const_mul]
    refine integral_mono_ae (hint r hrp) ((hint r0 hr0).const_mul _) ?_
    rw [hrestr]
    filter_upwards [hσM] with lam hlam
    unfold yukawaKernel
    have h1 : Real.exp (-lam * r) ≤ Real.exp (-M * (r - r0)) * Real.exp (-lam * r0) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_nonneg (sub_nonneg.mpr hlam) (sub_nonneg.mpr hr)]
    calc Real.exp (-lam * r) / (4 * Real.pi * r)
        ≤ (Real.exp (-M * (r - r0)) * Real.exp (-lam * r0)) / (4 * Real.pi * r0) := by gcongr
      _ = _ := by rw [mul_div_assoc]

private lemma w11s10_pair_decay (σ : Measure ℝ) (m M : ℝ) (hM : 0 ≤ M)
    (hσ : ∀ᵐ lam ∂σ, m ≤ lam) (hσM : ∀ᵐ lam ∂σ, M ≤ lam)
    (hint : ∀ r : ℝ, 0 < r → IntegrableOn (fun lam => yukawaKernel r lam) (Set.Ici m) σ)
    (f : ℝ × ℝ × ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hpos : tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      (∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ,
        f (x.1, x.2.1, -x.2.2) * f (y.1 - 0, y.2.1 - 0, y.2.2 - t) *
          kallenLehmannCov σ m
            (√((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2))) ≤
        C * Real.exp (-M * t) := by
  have hinv : (volume : Measure (ℝ × ℝ × ℝ)).IsAddRightInvariant :=
    inferInstanceAs (((volume : Measure ℝ).prod
      ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddRightInvariant)
  -- clearance of the support from the time-zero plane
  obtain ⟨δ, hδ, hclear⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x, f x ≠ 0 → δ ≤ x.2.2 := by
    rcases (tsupport f).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun x hx => ?_⟩
      have : x ∈ tsupport f := subset_tsupport f hx
      rw [he] at this
      exact absurd this (Set.notMem_empty x)
    · obtain ⟨x0, hx0, hmin⟩ := IsCompact.exists_isMinOn hfs hne
        (f := fun x : ℝ × ℝ × ℝ => x.2.2) (by fun_prop)
      exact ⟨x0.2.2, hpos hx0, fun x hx => hmin (subset_tsupport f hx)⟩
  set K0 : ℝ := kallenLehmannCov σ m (2 * δ) with hK0
  have hK0nn : 0 ≤ K0 := (w11s10_kl_decay σ m M hσ hσM hint (2 * δ) (2 * δ)
    (by positivity) le_rfl).1
  have hfi : Integrable (fun x => |f x|) volume :=
    (hfc.integrable_of_hasCompactSupport hfs).abs
  let e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
    (Homeomorph.refl ℝ).prodCongr ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ))
  have hfr : Integrable (fun x : ℝ × ℝ × ℝ => |f (x.1, x.2.1, -x.2.2)|) volume := by
    have hc : Continuous (fun x : ℝ × ℝ × ℝ => f (x.1, x.2.1, -x.2.2)) := by fun_prop
    have hs : HasCompactSupport (fun x : ℝ × ℝ × ℝ => f (x.1, x.2.1, -x.2.2)) :=
      hfs.comp_homeomorph e
    exact (hc.integrable_of_hasCompactSupport hs).abs
  refine ⟨(∫ x : ℝ × ℝ × ℝ, |f (x.1, x.2.1, -x.2.2)|) * (K0 * ∫ y, |f y|), fun t ht => ?_⟩
  have htr : ∀ y : ℝ × ℝ × ℝ, (y.1 - 0, y.2.1 - 0, y.2.2 - t) = y - (0, 0, t) := fun y => rfl
  have hfti : Integrable (fun y : ℝ × ℝ × ℝ => |f (y.1 - 0, y.2.1 - 0, y.2.2 - t)|) volume := by
    simp only [htr]
    exact hfi.comp_sub_right (0, 0, t)
  have hft : ∫ y : ℝ × ℝ × ℝ, |f (y.1 - 0, y.2.1 - 0, y.2.2 - t)| = ∫ y, |f y| := by
    simp only [htr]
    exact integral_sub_right_eq_self (fun y => |f y|) (0, 0, t)
  have hpt : ∀ x y : ℝ × ℝ × ℝ,
      ‖f (x.1, x.2.1, -x.2.2) * f (y.1 - 0, y.2.1 - 0, y.2.2 - t) *
          kallenLehmannCov σ m
            (√((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2))‖ ≤
        (|f (x.1, x.2.1, -x.2.2)| * (K0 * Real.exp (-M * t))) *
          |f (y.1 - 0, y.2.1 - 0, y.2.2 - t)| := by
    intro x y
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    by_cases hx : f (x.1, x.2.1, -x.2.2) = 0
    · simp [hx]
    by_cases hy : f (y.1 - 0, y.2.1 - 0, y.2.2 - t) = 0
    · rw [hy]; simp
    have h1 : δ ≤ -x.2.2 := hclear _ hx
    have h2 : δ ≤ y.2.2 - t := hclear _ hy
    have h3 : 2 * δ + t ≤
        √((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2.1 - y.2.1)]
    obtain ⟨h4, h5⟩ := w11s10_kl_decay σ m M hσ hσM hint (2 * δ) _ (by positivity)
      ((by linarith : 2 * δ ≤ 2 * δ + t).trans h3)
    have h6 : kallenLehmannCov σ m
        (√((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ≤
        K0 * Real.exp (-M * t) := by
      refine h5.trans ?_
      rw [mul_comm K0]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hK0nn
      nlinarith
    rw [abs_of_nonneg h4]
    calc _ ≤ |f (x.1, x.2.1, -x.2.2)| * |f (y.1 - 0, y.2.1 - 0, y.2.2 - t)| *
          (K0 * Real.exp (-M * t)) := by gcongr
      _ = _ := by ring
  have hinner : ∀ x : ℝ × ℝ × ℝ, ‖∫ y : ℝ × ℝ × ℝ,
      f (x.1, x.2.1, -x.2.2) * f (y.1 - 0, y.2.1 - 0, y.2.2 - t) *
          kallenLehmannCov σ m
            (√((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2))‖ ≤
      |f (x.1, x.2.1, -x.2.2)| * (K0 * Real.exp (-M * t) * ∫ y, |f y|) := by
    intro x
    refine (norm_integral_le_of_norm_le (hfti.const_mul _)
      (Eventually.of_forall fun y => hpt x y)).trans_eq ?_
    rw [integral_const_mul, hft]
    ring
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hfr.mul_const _)
    (Eventually.of_forall hinner)).trans_eq ?_
  rw [integral_mul_const]
  ring

/-! ### Translates and reflections of positive-time tests -/

private lemma w11s10_shift_test {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f) (a : ℝ × ℝ × ℝ) :
    (ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ × ℝ × ℝ => f (y.1 - a.1, y.2.1 - a.2.1, y.2.2 - a.2.2)) ∧
      HasCompactSupport (fun y : ℝ × ℝ × ℝ => f (y.1 - a.1, y.2.1 - a.2.1, y.2.2 - a.2.2))) ∧
    ∀ y ∈ tsupport (fun y : ℝ × ℝ × ℝ => f (y.1 - a.1, y.2.1 - a.2.1, y.2.2 - a.2.2)),
      (y.1 - a.1, y.2.1 - a.2.1, y.2.2 - a.2.2) ∈ tsupport f := by
  refine ⟨⟨hf.1.comp (by fun_prop), hf.2.comp_homeomorph (Homeomorph.subRight a)⟩, ?_⟩
  intro y hy
  have h1 : IsClosed ((fun y : ℝ × ℝ × ℝ => (y.1 - a.1, y.2.1 - a.2.1, y.2.2 - a.2.2)) ⁻¹'
      tsupport f) := (isClosed_tsupport f).preimage (by fun_prop)
  have h2 : Function.support
      (fun y : ℝ × ℝ × ℝ => f (y.1 - a.1, y.2.1 - a.2.1, y.2.2 - a.2.2)) ⊆
      (fun y : ℝ × ℝ × ℝ => (y.1 - a.1, y.2.1 - a.2.1, y.2.2 - a.2.2)) ⁻¹' tsupport f :=
    fun z hz => subset_tsupport f hz
  exact closure_minimal h2 h1 hy

private lemma w11s10_refl_test {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f) :
    (ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ × ℝ => f (x.1, x.2.1, -x.2.2)) ∧
      HasCompactSupport (fun x : ℝ × ℝ × ℝ => f (x.1, x.2.1, -x.2.2))) ∧
    ∀ x ∈ tsupport (fun x : ℝ × ℝ × ℝ => f (x.1, x.2.1, -x.2.2)),
      (x.1, x.2.1, -x.2.2) ∈ tsupport f := by
  refine ⟨⟨hf.1.comp (by fun_prop), hf.2.comp_homeomorph
    ((Homeomorph.refl ℝ).prodCongr ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)))⟩, ?_⟩
  intro x hx
  have h1 : IsClosed ((fun x : ℝ × ℝ × ℝ => (x.1, x.2.1, -x.2.2)) ⁻¹' tsupport f) :=
    (isClosed_tsupport f).preimage (by fun_prop)
  have h2 : Function.support (fun x : ℝ × ℝ × ℝ => f (x.1, x.2.1, -x.2.2)) ⊆
      (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1, -x.2.2)) ⁻¹' tsupport f :=
    fun z hz => subset_tsupport f hz
  exact closure_minimal h2 h1 hx

private lemma w11s10_re_fourier (μ : Measure (ℝ × ℝ × ℝ)) [IsFiniteMeasure μ]
    {q : ℝ × ℝ × ℝ → ℝ} (hq : Measurable q) :
    (∫ k, Complex.exp (Complex.I * ((q k : ℝ) : ℂ)) ∂μ).re = ∫ k, Real.cos (q k) ∂μ := by
  have hi : Integrable (fun k => Complex.exp (Complex.I * ((q k : ℝ) : ℂ))) μ := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine Eventually.of_forall fun k => ?_
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h := Complex.reCLM.integral_comp_comm hi
  simp only [Complex.reCLM_apply] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

/-- Sharpened contraction: a decay bound on `⟪v, S_t v⟫` upgrades to the same-rate norm bound. -/
private lemma w11s10_sharpen {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : ℝ → (V →L[ℝ] V))
    (hsymm : ∀ t : ℝ, 0 ≤ t → ∀ u v : V, @inner ℝ V _ (S t u) v = @inner ℝ V _ u (S t v))
    (hsemi : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t))
    (v : V) (hS0 : S 0 v = v) (r M C : ℝ) (hrM : r ≤ M)
    (hC : ∀ t : ℝ, 0 ≤ t → @inner ℝ V _ v (S t v) ≤ C * Real.exp (-M * t)) :
    ∀ t : ℝ, 0 ≤ t → ‖S t v‖ ≤ Real.exp (-r * t) * ‖v‖ := by
  have hsq : ∀ t : ℝ, 0 ≤ t → ‖S t v‖ ^ 2 = @inner ℝ V _ v (S (2 * t) v) := by
    intro t ht
    rw [← real_inner_self_eq_norm_sq, hsymm t ht, two_mul, hsemi t t ht ht]
    rfl
  have hC0 : 0 ≤ C := by
    have h1 := hC 0 le_rfl
    rw [hS0, real_inner_self_eq_norm_sq] at h1
    simp only [mul_zero, Real.exp_zero, mul_one] at h1
    exact (sq_nonneg _).trans h1
  intro t ht
  have hmain := reflection_cs_contraction (fun t => Real.exp (r * t) * ‖S t v‖) (C + 1)
    (fun t _ => by positivity)
    (fun t ht => by
      have h1 : (Real.exp (r * t) * ‖S t v‖) ^ 2 ≤ C := by
        rw [mul_pow, hsq t ht]
        calc Real.exp (r * t) ^ 2 * @inner ℝ V _ v (S (2 * t) v)
            ≤ Real.exp (r * t) ^ 2 * (C * Real.exp (-M * (2 * t))) := by
              gcongr; exact hC _ (by positivity)
          _ = C * Real.exp (2 * (r - M) * t) := by
              rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
              congr 2; push_cast; ring
          _ ≤ C * 1 := by
              gcongr
              exact Real.exp_le_one_iff.mpr (by nlinarith)
          _ = C := mul_one C
      nlinarith [sq_nonneg (Real.exp (r * t) * ‖S t v‖ - 1)])
    (fun t ht => by
      have h1 : ‖S t v‖ ^ 2 ≤ ‖v‖ * ‖S (2 * t) v‖ := by
        rw [hsq t ht]; exact real_inner_le_norm _ _
      simp only [mul_zero, Real.exp_zero, one_mul, hS0]
      calc (Real.exp (r * t) * ‖S t v‖) ^ 2
          = Real.exp (r * (2 * t)) * ‖S t v‖ ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
        _ ≤ Real.exp (r * (2 * t)) * (‖v‖ * ‖S (2 * t) v‖) := by gcongr
        _ = _ := by ring) t ht
  simp only [mul_zero, Real.exp_zero, one_mul, hS0] at hmain
  calc ‖S t v‖ = Real.exp (-r * t) * (Real.exp (r * t) * ‖S t v‖) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ _ := by gcongr

/-- **The polarised pairing clause from Theorem F Part I.** The one hypothesis below that differs
from the frozen Step 10b/10c text follows from clauses already present in Step 10a: invariance of
`P` under time reflection and translation, the reflection inner product on `𝒜_cyl`, and the action
of `S_semi` on `ι '' 𝒜_cyl`. -/
theorem sec5_polarized_linear_pairing_from_reflection_inner_proof
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) :
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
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
    let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
    @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi ϑ P P →
    (∀ a : ℝ × ℝ × ℝ,
      @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
        MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) →
    (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) →
    ∀ f g, IsPosTest f → IsPosTest g → ∀ t : ℝ, 0 ≤ t →
      @inner ℝ H_OS _ (ι (linCentered f)) (S_semi t (ι (linCentered g))) =
        ∫ ω, (ω (fun x => f (refl3 x)) - ∫ ω', ω' (fun x => f (refl3 x)) ∂P) *
             (ω (fun x => g (trans3 (0, 0, t) x)) - ∫ ω', ω' (fun x => g (trans3 (0, 0, t) x)) ∂P) ∂P := by
  intro IsTest IsPosTest refl3 trans3 ϑ transΩ τ 𝒜_cyl linCentered hϑ htr hinner hS f g hf hg t ht
  have hmem : ∀ h, IsPosTest h → ∀ c : ℝ,
      (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ((ω h - c : ℝ) : ℂ)) ∈ 𝒜_cyl := by
    intro h hh c
    refine ⟨1, fun _ => h, fun v => ((v 0 - c : ℝ) : ℂ), fun _ => 1, fun _ => hh,
      fun _ => zero_le_one, fun x y => ?_, fun ω => rfl⟩
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp
  have hmean : ∀ T : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ),
      MeasurePreserving T P P → ∀ h : (ℝ × ℝ × ℝ) → ℝ, ∫ ω, T ω h ∂P = ∫ ω, ω h ∂P := by
    intro T hT h
    have h1 := integral_map (μ := P) hT.measurable.aemeasurable
      (f := fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω h)
      (measurable_pi_apply h).aestronglyMeasurable
    rw [hT.map_eq] at h1
    exact h1.symm
  have hmf : ∫ ω', ω' (fun x => f (refl3 x)) ∂P = ∫ ω', ω' f ∂P := hmean ϑ hϑ f
  have hmg : ∫ ω', ω' (fun x => g (trans3 (0, 0, t) x)) ∂P = ∫ ω', ω' g ∂P :=
    hmean _ (htr (0, 0, t)) g
  have hgT : IsPosTest (fun x => g (trans3 (0, 0, t) x)) := by
    obtain ⟨h1, h2⟩ := w11s10_shift_test hg.1 (0, 0, t)
    refine ⟨h1, fun y hy => ?_⟩
    have h3 : 0 < y.2.2 - t := hg.2 (h2 y hy)
    show 0 < y.2.2
    linarith
  rw [hS t ht _ (hmem g hg _), hmf, hmg]
  refine (hinner _ (hmem f hf _) _ (hmem _ hgT (∫ ω', ω' g ∂P))).trans ?_
  have hre : ∀ ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ,
      star (((ϑ ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)) *
        ((ω (fun x => g (trans3 (0, 0, t) x)) - ∫ ω', ω' g ∂P : ℝ) : ℂ) =
      (((ω (fun x => f (refl3 x)) - ∫ ω', ω' f ∂P) *
        (ω (fun x => g (trans3 (0, 0, t) x)) - ∫ ω', ω' g ∂P) : ℝ) : ℂ) := by
    intro ω
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  rw [integral_congr_ae (Eventually.of_forall hre), integral_complex_ofReal, Complex.ofReal_re]

/-- **Section 5.3, Steps 10b and 10c, with the polarised pairing clause.** The covariance formula for
`S_semi` is assumed for two positive-time tests `f`, `g`, and not only for `f = g`; the module
documentation says why the case `f = g` does not suffice. Conclusions: no mass in
`(m, m + 2ε)`, a finite nonzero atom at `m`, and the Yukawa asymptotics with residue and mass-gap
recovery. -/
theorem sec5_steps10b_10c_spin_residue_pos_and_asymptotics_of_polarized_pairing_proof
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (H_W : Type) [NormedAddCommGroup H_W] [InnerProductSpace ℂ H_W] [CompleteSpace H_W]
    (Ω : H_W) (U : (ℝ × ℝ × ℝ) → (H_W →L[ℂ] H_W)) (R_t : ℝ → (H_W →L[ℂ] H_W))
    (μ_spec : H_W → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ_spec ψ)]
    (j : H_W →L[ℝ] H_OS)
    (p_lin : ((ℝ × ℝ × ℝ) → ℝ) → H_W)
    (σ : MeasureTheory.Measure ℝ)
    (m ε : ℝ) (hm : 0 < m) (hε : 0 < ε) :
    let norm3 : (ℝ × ℝ × ℝ) → ℝ := fun x => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k a =>
      k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
    let R_linear : Set ℝ :=
      {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
        ‖S_semi t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
    -- From Step 10a
    σ (Set.Iio m) = 0 →
    (∀ r : ℝ, 0 < r → MeasureTheory.IntegrableOn (fun lam => yukawaKernel r lam) (Set.Ici m) σ) →
    (∀ f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
      HasCompactSupport (g : (ℝ × ℝ × ℝ) → ℝ) →
      Disjoint (tsupport (f : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (g : (ℝ × ℝ × ℝ) → ℝ)) →
      (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) * (X_bar g ω - ∫ ω', X_bar g ω' ∂P) ∂P) =
        ∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ,
          f x * g y * kallenLehmannCov σ m (norm3 (x - y))
            ∂MeasureTheory.volume ∂MeasureTheory.volume) →
    -- From Part I of Theorem F + Step 6' embedding
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
    (∀ f g, IsPosTest f → IsPosTest g → ∀ t : ℝ, 0 ≤ t →
      @inner ℝ H_OS _ (ι (linCentered f)) (S_semi t (ι (linCentered g))) =
        ∫ ω, (ω (fun x => f (refl3 x)) - ∫ ω', ω' (fun x => f (refl3 x)) ∂P) *
             (ω (fun x => g (trans3 (0, 0, t) x)) - ∫ ω', ω' (fun x => g (trans3 (0, 0, t) x)) ∂P) ∂P) →
    (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)) →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)) →
    (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖) →
    BddAbove R_linear →
    sSup R_linear = m →
    (∀ u v : H_W, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H_W _ u v).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ u : H_W, j (R_t t u) = S_semi t (j u)) →
    (∀ f, IsPosTest f → @inner ℂ H_W _ Ω (p_lin f) = 0 ∧ j (p_lin f) = ι (linCentered f)) →
    (∀ f, IsPosTest f → ∀ x : ℝ × ℝ,
      U (x.1, x.2, 0) (p_lin f) = p_lin (fun y => f (trans3 (x.1, x.2, 0) y))) →
    -- Spectral measure of H_W + Proposition 5.3 gap in (m, m + 2ε)
    (∀ ψ a, @inner ℂ H_W _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ_spec ψ)) →
    (∀ ψ t, 0 ≤ t → @inner ℂ H_W _ ψ (R_t t ψ) =
      ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ_spec ψ) : ℝ) : ℂ)) →
    (∀ ψ, @inner ℂ H_W _ Ω ψ = 0 →
      μ_spec ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 ∧ m ≤ mass k)} = 0) →
    (∀ ψ, @inner ℂ H_W _ Ω ψ = 0 →
      μ_spec ψ {k | m < mass k ∧ mass k < m + 2 * ε} = 0) →
    -- Conclusion (Steps 10b & 10c / Theorem 1.1(c))
    σ (Set.Ioo m (m + 2 * ε)) = 0 ∧
    0 < (σ {m}).toReal ∧ σ {m} ≠ ⊤ ∧
    (∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      |kallenLehmannCov σ m r - (σ {m}).toReal * yukawaKernel r m| ≤
        C * Real.exp (-(m + ε) * r) / r) ∧
    Filter.Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r)
      Filter.atTop (nhds (σ {m}).toReal) ∧
    Filter.Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * kallenLehmannCov σ m r))
      Filter.atTop (nhds m) := by
  intro norm3 IsTest IsPosTest refl3 trans3 mink mass linCentered R_linear hbelow hint hcov hXbar
    hpair hsymm hsemi _hcontr hbdd hsup hj hjR hplin hU hFT hLap hsupp hgapW
  have hσ : ∀ᵐ lam ∂σ, m ≤ lam := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hbelow
    simpa using hx
  -- the pairing in terms of the Källén–Lehmann kernel
  have hpairK : ∀ f g, IsPosTest f → IsPosTest g → ∀ t : ℝ, 0 ≤ t →
      @inner ℝ H_OS _ (ι (linCentered f)) (S_semi t (ι (linCentered g))) =
        ∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ,
          f (x.1, x.2.1, -x.2.2) * g (y.1 - 0, y.2.1 - 0, y.2.2 - t) *
            kallenLehmannCov σ m
              (√((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) := by
    intro f g hf hg t ht
    obtain ⟨⟨hF1, hF2⟩, hF3⟩ := w11s10_refl_test hf.1
    obtain ⟨⟨hG1, hG2⟩, hG3⟩ := w11s10_shift_test hg.1 (0, 0, t)
    have hdisj : Disjoint
        (tsupport (fun x : ℝ × ℝ × ℝ => f (x.1, x.2.1, -x.2.2)))
        (tsupport (fun y : ℝ × ℝ × ℝ => g (y.1 - 0, y.2.1 - 0, y.2.2 - t))) := by
      rw [Set.disjoint_left]
      intro x hx hy
      have h1 : 0 < -x.2.2 := hf.2 (hF3 x hx)
      have h2 : 0 < x.2.2 - t := hg.2 (hG3 x hy)
      linarith
    have hXF := hXbar (hF2.toSchwartzMap hF1) hF2
    have hXG := hXbar (hG2.toSchwartzMap hG1) hG2
    have hc := hcov (hF2.toSchwartzMap hF1) (hG2.toSchwartzMap hG1) hF2 hG2 hdisj
    rw [hpair f g hf hg t ht]
    refine Eq.trans ?_ hc
    rw [integral_congr_ae hXF, integral_congr_ae hXG]
    refine integral_congr_ae ?_
    filter_upwards [hXF, hXG] with ω h1 h2
    rw [h1, h2]
    rfl
  -- translates of positive tests are positive tests
  have hshiftPos : ∀ f, IsPosTest f → ∀ a : ℝ × ℝ,
      IsPosTest (fun y => f (trans3 (a.1, a.2, 0) y)) := by
    intro f hf a
    obtain ⟨h1, h2⟩ := w11s10_shift_test hf.1 (a.1, a.2, 0)
    refine ⟨h1, fun y hy => ?_⟩
    have h3 : 0 < y.2.2 - 0 := hf.2 (h2 y hy)
    show 0 < y.2.2
    linarith
  -- `S 0` fixes the linear smears
  have hS0 : ∀ f, IsPosTest f → S_semi 0 (ι (linCentered f)) = ι (linCentered f) := by
    intro f hf
    have hU0 : U (0, 0, 0) (p_lin f) = p_lin f := by
      have h1 := hU f hf (0, 0)
      refine h1.trans (congrArg p_lin (funext fun y => ?_))
      simp only [trans3, sub_zero]
    have h1 := hFT (p_lin f) (0, 0, 0)
    have h2 := hLap (p_lin f) 0 le_rfl
    have h3 : @inner ℂ H_W _ (p_lin f) (p_lin f) = @inner ℂ H_W _ (p_lin f) (R_t 0 (p_lin f)) := by
      rw [hU0] at h1
      rw [h1, h2]
      simp [mink]
    have h4 : @inner ℝ H_OS _ (ι (linCentered f)) (S_semi 0 (ι (linCentered f))) =
        ‖ι (linCentered f)‖ ^ 2 := by
      rw [← (hplin f hf).2, ← hjR 0 le_rfl, hj, ← h3, ← hj, real_inner_self_eq_norm_sq]
    have h5 : ‖S_semi 0 (ι (linCentered f)) - ι (linCentered f)‖ ^ 2 ≤ 0 := by
      have h6 := _hcontr 0 le_rfl (ι (linCentered f))
      rw [norm_sub_sq_real, real_inner_comm, h4]
      nlinarith [norm_nonneg (S_semi 0 (ι (linCentered f)))]
    have h7 : ‖S_semi 0 (ι (linCentered f)) - ι (linCentered f)‖ = 0 := by
      nlinarith [norm_nonneg (S_semi 0 (ι (linCentered f)) - ι (linCentered f))]
    exact sub_eq_zero.mp (norm_eq_zero.mp h7)
  -- energy distribution of a linear smear
  have hener : ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
      ∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ_spec (p_lin f)) =
        ∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ,
          f (x.1, x.2.1, -x.2.2) * f (y.1 - 0, y.2.1 - 0, y.2.2 - t) *
            kallenLehmannCov σ m
              (√((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) := by
    intro f hf t ht
    rw [← hpairK f f hf hf t ht, ← (hplin f hf).2, ← hjR t ht, hj, hLap _ t ht, Complex.ofReal_re]
  -- momentum distribution of a linear smear
  have hmom : ∀ f, IsPosTest f → ∀ a : ℝ × ℝ,
      ∫ k : ℝ × ℝ × ℝ, Real.cos (k.1 * a.1 + k.2.1 * a.2) ∂(μ_spec (p_lin f)) =
        ∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ,
          f (x.1, x.2.1, -x.2.2) * f (y.1 - a.1, y.2.1 - a.2, y.2.2 - 0) *
            kallenLehmannCov σ m
              (√((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) := by
    intro f hf a
    have hfa := hshiftPos f hf a
    have h1 : (@inner ℂ H_W _ (p_lin f) (U (a.1, a.2, 0) (p_lin f))).re =
        ∫ k : ℝ × ℝ × ℝ, Real.cos (k.1 * a.1 + k.2.1 * a.2) ∂(μ_spec (p_lin f)) := by
      rw [hFT, w11s10_re_fourier _ (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      simp only [mink]
      rw [← Real.cos_neg]
      congr 1; ring
    rw [← h1, ← hj, hU f hf a, (hplin f hf).2, (hplin _ hfa).2, ← hS0 f hf, hsymm 0 le_rfl,
      hpairK f _ hf hfa 0 le_rfl]
    simp only [trans3, sub_zero]
  -- Step 10b
  have hstepb : σ (Set.Ioo m (m + 2 * ε)) = 0 := by
    obtain ⟨f, τ, hτfin, hστ, hτσ, hftest, hlim⟩ := w11s10_plateau σ m hm hbelow hint
    have hcos : ∀ a : ℝ × ℝ, Tendsto (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ *
        ∫ k : ℝ × ℝ × ℝ, Real.cos (k.1 * a.1 + k.2.1 * a.2) ∂(μ_spec (p_lin (f n)))) atTop
        (𝓝 (∫ lam, Real.exp (-0 * lam) ∂τ)) := by
      intro a
      refine (hlim a 0 le_rfl).congr fun n => ?_
      rw [hmom (f n) (hftest n) a]
    have hdiff : ∀ a : ℝ × ℝ, Tendsto (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹ *
        ∫ k : ℝ × ℝ × ℝ, (1 - Real.cos (k.1 * a.1 + k.2.1 * a.2)) ∂(μ_spec (p_lin (f n)))) atTop
        (𝓝 0) := by
      intro a
      have h1 := (hcos (0, 0)).sub (hcos a)
      rw [sub_self] at h1
      refine h1.congr fun n => ?_
      have hi : Integrable (fun k : ℝ × ℝ × ℝ => Real.cos (k.1 * a.1 + k.2.1 * a.2))
          (μ_spec (p_lin (f n))) := by
        refine (integrable_const (1 : ℝ)).mono'
          (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        exact Eventually.of_forall fun k => Real.abs_cos_le_one _
      rw [integral_sub (integrable_const _) hi]
      simp only [mul_zero, add_zero, Real.cos_zero]
      ring
    refine hστ (w11s10_gap m ε hm hε τ (hτσ.ae_le hσ) (fun n => μ_spec (p_lin (f n)))
      (fun n => (((n : ℝ) + 1) ^ 2)⁻¹) (fun n => by positivity) ?_ ?_ ?_ ?_)
    · intro n
      have hperp := (hplin (f n) (hftest n)).1
      have h1 := hsupp _ hperp
      have h2 := hgapW _ hperp
      have h1' : ∀ᵐ k ∂(μ_spec (p_lin (f n))),
          0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 ∧ m ≤ mass k := by
        rw [ae_iff]; exact h1
      have h2' : ∀ᵐ k ∂(μ_spec (p_lin (f n))), ¬ (m < mass k ∧ mass k < m + 2 * ε) := by
        rw [ae_iff]; simpa only [not_not] using h2
      filter_upwards [h1', h2'] with k hk1 hk2
      obtain ⟨hk0, hkc, hkm⟩ := hk1
      have hmassle : mass k ≤ k.2.2 := by
        refine Real.sqrt_le_iff.mpr ⟨hk0, ?_⟩
        nlinarith [sq_nonneg k.1, sq_nonneg k.2.1]
      refine ⟨hkm.trans hmassle, fun hlt => ?_⟩
      have hmeq : mass k = m := by
        rcases hkm.lt_or_eq with h | h
        · exact absurd ⟨h, hmassle.trans_lt hlt⟩ hk2
        · exact h.symm
      have hsq : mass k ^ 2 = k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) :=
        Real.sq_sqrt (by linarith)
      rw [hmeq] at hsq
      linarith
    · intro i
      refine (hlim (0, 0) (i : ℝ) (Nat.cast_nonneg i)).congr fun n => ?_
      rw [hener (f n) (hftest n) (i : ℝ) (Nat.cast_nonneg i)]
    · refine (hdiff ((m + 2 * ε)⁻¹, 0)).congr fun n => ?_
      simp only [mul_zero, add_zero, mul_comm]
    · refine (hdiff (0, (m + 2 * ε)⁻¹)).congr fun n => ?_
      simp only [mul_zero, zero_add, mul_comm]
  -- Step 10c
  have hsf : SigmaFinite σ := w11s10_sigmaFinite σ m hbelow (hint 1 one_pos)
  have hfin : σ {m} ≠ ⊤ := measure_singleton_lt_top.ne
  have hpos : 0 < (σ {m}).toReal := by
    by_contra hcon
    have hz : σ {m} = 0 := by
      have h1 : (σ {m}).toReal = 0 := le_antisymm (not_lt.mp hcon) ENNReal.toReal_nonneg
      exact ((ENNReal.toReal_eq_zero_iff _).mp h1).resolve_right hfin
    have hσM : ∀ᵐ lam ∂σ, m + 2 * ε ≤ lam := by
      rw [ae_iff]
      refine measure_mono_null (t := Set.Iio m ∪ ({m} ∪ Set.Ioo m (m + 2 * ε))) (fun x hx => ?_)
        (measure_union_null hbelow (measure_union_null hz hstepb))
      have hx' : x < m + 2 * ε := not_le.mp hx
      rcases lt_trichotomy x m with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h, hx'⟩)
    have hmem : m + ε ∈ R_linear := by
      intro f hf
      obtain ⟨C, hC⟩ := w11s10_pair_decay σ m (m + 2 * ε) (by positivity) hσ hσM hint f
        hf.1.1.continuous hf.1.2 hf.2
      exact w11s10_sharpen S_semi hsymm hsemi (ι (linCentered f)) (hS0 f hf) (m + ε)
        (m + 2 * ε) C (by linarith) fun t ht => (hpairK f f hf hf t ht).trans_le (hC t ht)
    have h1 := le_csSup hbdd hmem
    rw [hsup] at h1
    linarith
  obtain ⟨_, _, ⟨C, hC0, hC⟩, hres, hgap⟩ :=
    sec5_kallen_lehmann_gap_and_residue_recovery_proof σ m ε hm hε hstepb (hint 1 one_pos)
  refine ⟨hstepb, hpos, hfin, ⟨C + 1, by linarith, fun r hr => (hC r hr).trans ?_⟩, hres,
    (hgap hpos).2⟩
  have hr0 : 0 < r := by linarith
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end IsingStableParticles.Proofs
