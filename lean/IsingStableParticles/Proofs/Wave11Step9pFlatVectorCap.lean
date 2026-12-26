-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
-- Imported so that the normed structure on `ℂ` elaborates along the same instance path here as in
-- `Paper/Statements.lean`, which makes the two statement types syntactically identical.
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
import IsingStableParticles.Proofs.Wave3SpectralAndIsing
import IsingStableParticles.Proofs.Wave6LocalDiagSamplingAndMainV2
import IsingStableParticles.Proofs.Wave9SingleCutCylinderBoundary
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Step 9': time-shift rounding and the uniform cap on flat vectors in `H_OS`

Section 5.2 (Proposition 5.3 core), proved directly from Parts I and III of Theorem F and Step 1.

1. **Rounding.** Reflection Cauchy-Schwarz bounds distances in `H_OS` by `L²(P)` distances. For a
 Lipschitz cylinder function these reduce to second moments of the field on differences of
 translated tests, which vanish by the variance bound and continuity of translations.
2. **Uniform cap.** Flat vectors are approximated by bounded Lipschitz cylinder vectors and sampled
 on the centered `(π/a) ℤ²` grid of a box of side `w = 2^j`. One family of transfer-matrix columns
 (`lattice_columns_h30`) represents all reflected pairings up to the error of Lemma 4.2, and
 Lévy continuity identifies the bulk pairings with those of `H_OS`. The trace-norm rank bound
 (5.2) and Theorem 4.1 then give `n d² (α - β) / 4 ≤ C_y w²` with `d ~ a w / (4 π)`.

The energy cutoff is tested at time `t = 1`, which is exactly `R_k` lattice steps, so Clause 2 needs
no time rounding.
-/

namespace IsingStableParticles.Proofs

open scoped BigOperators
open Filter MeasureTheory Topology

/-- Euclidean three-space in the coordinates of the statement. -/
private abbrev E3_h30 := ℝ × ℝ × ℝ

/-- Sample space of the limiting field. -/
private abbrev Om_h30 := ((ℝ × ℝ × ℝ) → ℝ) → ℝ

private def refl_h30 (x : E3_h30) : E3_h30 := (x.1, x.2.1, -x.2.2)

private def tr_h30 (a x : E3_h30) : E3_h30 := (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)

private def th_h30 (ω : Om_h30) : Om_h30 := fun f => ω (fun x => f (refl_h30 x))

private def trO_h30 (a : E3_h30) (ω : Om_h30) : Om_h30 := fun f => ω (fun x => f (tr_h30 a x))

private def Test_h30 (f : E3_h30 → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f

private def PosTest_h30 (f : E3_h30 → ℝ) : Prop :=
  Test_h30 f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}

/-- `(f, F, K)` presents a Lipschitz cylinder function on positive-time tests. -/
private def Pres_h30 {d : ℕ} (f : Fin d → E3_h30 → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ) : Prop :=
  (∀ l, PosTest_h30 (f l)) ∧ (∀ l, 0 ≤ K l) ∧
    (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|)

private def Acyl_h30 : Set (Om_h30 → ℂ) :=
  {G | ∃ (d : ℕ) (f : Fin d → E3_h30 → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
    (∀ l, PosTest_h30 (f l)) ∧ (∀ l, 0 ≤ K l) ∧
      (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
      ∀ ω, G ω = F (fun l => ω (f l))}

/-! ### Test functions under reflection and translation -/

private lemma contDiff_refl_h30 : ContDiff ℝ (⊤ : ℕ∞) refl_h30 := by
  unfold refl_h30; fun_prop

private lemma contDiff_tr_h30 (a : E3_h30) : ContDiff ℝ (⊤ : ℕ∞) (tr_h30 a) := by
  unfold tr_h30; fun_prop

private def reflHomeo_h30 : E3_h30 ≃ₜ E3_h30 where
  toFun := refl_h30
  invFun := refl_h30
  left_inv x := by simp [refl_h30]
  right_inv x := by simp [refl_h30]
  continuous_toFun := contDiff_refl_h30.continuous
  continuous_invFun := contDiff_refl_h30.continuous

private def trHomeo_h30 (a : E3_h30) : E3_h30 ≃ₜ E3_h30 where
  toFun := tr_h30 a
  invFun := tr_h30 (-a)
  left_inv x := by simp [tr_h30]
  right_inv x := by simp [tr_h30]
  continuous_toFun := (contDiff_tr_h30 a).continuous
  continuous_invFun := (contDiff_tr_h30 (-a)).continuous

private lemma test_refl_h30 {f : E3_h30 → ℝ} (hf : Test_h30 f) :
    Test_h30 (fun x => f (refl_h30 x)) :=
  ⟨hf.1.comp contDiff_refl_h30, hf.2.comp_homeomorph reflHomeo_h30⟩

private lemma test_tr_h30 (a : E3_h30) {f : E3_h30 → ℝ} (hf : Test_h30 f) :
    Test_h30 (fun x => f (tr_h30 a x)) :=
  ⟨hf.1.comp (contDiff_tr_h30 a), hf.2.comp_homeomorph (trHomeo_h30 a)⟩

private lemma posTest_tr_h30 (a : E3_h30) (ha : 0 ≤ a.2.2) {f : E3_h30 → ℝ} (hf : PosTest_h30 f) :
    PosTest_h30 (fun x => f (tr_h30 a x)) := by
  refine ⟨test_tr_h30 a hf.1, ?_⟩
  intro x hx
  have h1 : tr_h30 a x ∈ tsupport f :=
    tsupport_comp_subset_preimage f (contDiff_tr_h30 a).continuous hx
  have h2 : 0 < (tr_h30 a x).2.2 := hf.2 h1
  have h3 : (tr_h30 a x).2.2 = x.2.2 - a.2.2 := rfl
  show 0 < x.2.2
  linarith

private lemma acyl_tr_h30 (a : E3_h30) (ha : 0 ≤ a.2.2) {G : Om_h30 → ℂ} (hG : G ∈ Acyl_h30) :
    (fun ω => G (trO_h30 a ω)) ∈ Acyl_h30 := by
  obtain ⟨d, f, F, K, hf, hK, hF, hGF⟩ := hG
  exact ⟨d, fun l x => f l (tr_h30 a x), F, K, fun l => posTest_tr_h30 a ha (hf l), hK, hF,
    fun ω => hGF _⟩

private lemma acyl_I_h30 {G : Om_h30 → ℂ} (hG : G ∈ Acyl_h30) :
    (fun ω => Complex.I * G ω) ∈ Acyl_h30 := by
  obtain ⟨d, f, F, K, hf, hK, hF, hGF⟩ := hG
  refine ⟨d, f, fun x => Complex.I * F x, K, hf, hK, fun x y => ?_, fun ω => by simp only [hGF]⟩
  rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]
  exact hF x y

private lemma lip_continuous_h30 {d : ℕ} {F : (Fin d → ℝ) → ℂ} {K : Fin d → ℝ}
    (hF : ∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => hF y x) ?_
  have h1 : Continuous fun y : Fin d → ℝ => ∑ l : Fin d, K l * |y l - x l| := by fun_prop
  have h2 := h1.tendsto x
  simpa using h2

/-! ### `L²` facts for the limiting field -/

section Field

variable (P : Measure Om_h30)
  (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → Om_h30 → ℝ)

/-- `ω ↦ ω f` is square integrable for a compactly supported smooth test. -/
private lemma memLp_eval_h30
    (hX : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f))
    (hexp : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (a : ℝ),
      Integrable (fun ω : Om_h30 => Real.exp (a * X_bar f ω)) P)
    {f : E3_h30 → ℝ} (hf : Test_h30 f) : MemLp (fun ω : Om_h30 => ω f) 2 P := by
  have hmeas : Measurable (fun ω : Om_h30 => ω f) := measurable_pi_apply f
  let g : SchwartzMap (ℝ × ℝ × ℝ) ℝ := hf.2.toSchwartzMap hf.1
  have hg : X_bar g =ᵐ[P] (fun ω => ω f) := hX g hf.2
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have h1 := hexp g 1
  have h2 := hexp g (-1)
  refine ((h1.add h2).const_mul 2).mono' (hmeas.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hg] with ω hω
  simp only [Pi.add_apply]
  rw [hω, Real.norm_of_nonneg (sq_nonneg _)]
  set t := ω f
  have e1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg t)
  rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at e1
    have := Real.exp_pos (-1 * t)
    rw [one_mul]; nlinarith
  · rw [h] at e1
    have := Real.exp_pos (1 * t)
    rw [neg_one_mul]; nlinarith

private lemma measurable_acyl_h30 {G : Om_h30 → ℂ} (hG : G ∈ Acyl_h30) : Measurable G := by
  obtain ⟨d, f, F, K, hf, hK, hF, hGF⟩ := hG
  have h1 : G = fun ω : Om_h30 => F (fun l => ω (f l)) := funext hGF
  rw [h1]
  exact (lip_continuous_h30 hF).measurable.comp (measurable_pi_iff.mpr fun l => measurable_pi_apply (f l))

private lemma memLp_acyl_h30 [IsProbabilityMeasure P]
    (hX : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f))
    (hexp : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (a : ℝ),
      Integrable (fun ω : Om_h30 => Real.exp (a * X_bar f ω)) P)
    {G : Om_h30 → ℂ} (hG : G ∈ Acyl_h30) : MemLp G 2 P := by
  have hm := measurable_acyl_h30 hG
  obtain ⟨d, f, F, K, hf, hK, hF, hGF⟩ := hG
  have h1 : MemLp (fun ω : Om_h30 => ‖F 0‖ + ∑ l : Fin d, K l * ‖ω (f l)‖) 2 P := by
    refine (memLp_const _).add (memLp_finsetSum _ fun l _ => ?_)
    exact (memLp_eval_h30 P X_bar hX hexp (hf l).1).norm.const_mul (K l)
  refine h1.mono hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have h2 := hF (fun l => ω (f l)) 0
  have h3 : ‖F (fun l => ω (f l))‖ ≤ ‖F 0‖ + ‖F (fun l => ω (f l)) - F 0‖ := by
    have := norm_add_le (F 0) (F (fun l => ω (f l)) - F 0)
    simpa using this
  rw [hGF]
  refine le_trans (h3.trans ?_) (le_abs_self _)
  simpa using h2

/-- The reflected pairing is controlled by the `L²` norm. -/
private lemma integral_refl_le_h30 (hth : MeasurePreserving th_h30 P P)
    {D : Om_h30 → ℂ} (hDm : Measurable D) (hD : MemLp D 2 P) :
    (∫ ω, star (D (th_h30 ω)) * D ω ∂P).re ≤ ∫ ω, ‖D ω‖ ^ 2 ∂P := by
  have hD2 : Integrable (fun ω => ‖D ω‖ ^ 2) P := hD.norm.integrable_sq
  have hDt2 : Integrable (fun ω => ‖D (th_h30 ω)‖ ^ 2) P := (hth.integrable_comp
    (g := fun ω => ‖D ω‖ ^ 2) hD2.aestronglyMeasurable).mpr hD2
  have heq : ∫ ω, ‖D (th_h30 ω)‖ ^ 2 ∂P = ∫ ω, ‖D ω‖ ^ 2 ∂P := by
    have h1 := integral_map (μ := P) hth.measurable.aemeasurable
      (f := fun y => ‖D y‖ ^ 2) (hDm.norm.pow_const 2).aestronglyMeasurable
    rw [hth.map_eq] at h1
    exact h1.symm
  calc (∫ ω, star (D (th_h30 ω)) * D ω ∂P).re
      ≤ ‖∫ ω, star (D (th_h30 ω)) * D ω ∂P‖ := Complex.re_le_norm _
    _ ≤ ∫ ω, (1 / 2 : ℝ) * (‖D (th_h30 ω)‖ ^ 2 + ‖D ω‖ ^ 2) ∂P := by
        refine norm_integral_le_of_norm_le ((hDt2.add hD2).const_mul _) (ae_of_all _ fun ω => ?_)
        rw [norm_mul, norm_star]
        nlinarith [sq_nonneg (‖D (th_h30 ω)‖ - ‖D ω‖)]
    _ = ∫ ω, ‖D ω‖ ^ 2 ∂P := by
        rw [integral_const_mul, integral_add hDt2 hD2, heq]; ring

variable {H_OS : Type} [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS]
  (ι : (Om_h30 → ℂ) → H_OS)

private lemma integrable_pair_h30 (hth : MeasurePreserving th_h30 P P)
    {G H : Om_h30 → ℂ} (hG : MemLp G 2 P) (hH : MemLp H 2 P) :
    Integrable (fun ω => star (G (th_h30 ω)) * H ω) P := by
  have h1 : MemLp (fun ω => star (G (th_h30 ω))) 2 P := (hG.comp_measurePreserving hth).star
  exact h1.integrable_mul hH

/-- Distances in `H_OS` are bounded by `L²(P)` distances on cylinder functions. -/
private lemma norm_iota_sub_sq_le_h30 (hth : MeasurePreserving th_h30 P P)
    (hinner : ∀ G ∈ Acyl_h30, ∀ H ∈ Acyl_h30,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (th_h30 ω)) * H ω ∂P).re)
    (hL2 : ∀ G ∈ Acyl_h30, MemLp G 2 P)
    {G H : Om_h30 → ℂ} (hG : G ∈ Acyl_h30) (hH : H ∈ Acyl_h30) :
    ‖ι G - ι H‖ ^ 2 ≤ ∫ ω, ‖G ω - H ω‖ ^ 2 ∂P := by
  have hGH := integrable_pair_h30 P hth (hL2 G hG) (hL2 H hH)
  have hHG := integrable_pair_h30 P hth (hL2 H hH) (hL2 G hG)
  have hGG := integrable_pair_h30 P hth (hL2 G hG) (hL2 G hG)
  have hHH := integrable_pair_h30 P hth (hL2 H hH) (hL2 H hH)
  have hexpand : ∫ ω, star ((fun ω => G ω - H ω) (th_h30 ω)) * (fun ω => G ω - H ω) ω ∂P =
      (∫ ω, star (G (th_h30 ω)) * G ω ∂P) - (∫ ω, star (G (th_h30 ω)) * H ω ∂P) -
        (∫ ω, star (H (th_h30 ω)) * G ω ∂P) + (∫ ω, star (H (th_h30 ω)) * H ω ∂P) := by
    have e1 := integral_add (μ := P) ((hGG.sub hGH).sub hHG) hHH
    have e2 := integral_sub (μ := P) (hGG.sub hGH) hHG
    have e3 := integral_sub (μ := P) hGG hGH
    simp only [Pi.sub_apply] at e1 e2 e3
    rw [← e3, ← e2, ← e1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [star_sub]
    ring
  have h1 := integral_refl_le_h30 P hth ((measurable_acyl_h30 hG).sub (measurable_acyl_h30 hH))
    ((hL2 G hG).sub (hL2 H hH))
  have h2 : ‖ι G - ι H‖ ^ 2 =
      (∫ ω, star ((fun ω => G ω - H ω) (th_h30 ω)) * (fun ω => G ω - H ω) ω ∂P).re := by
    rw [hexpand, Complex.add_re, Complex.sub_re, Complex.sub_re, ← hinner G hG G hG,
      ← hinner G hG H hH, ← hinner H hH G hG, ← hinner H hH H hH, norm_sub_sq_real,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (ι G) (ι H)]
    ring
  rw [h2]
  exact h1

/-! ### Rounded time shifts -/

/-- Second moment of a difference of field values for two tests with the same integral. -/
private lemma second_moment_h30
    (hX : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f))
    (hlin : ∀ (a b_s : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b_s • g) =ᵐ[P] (fun ω => a * X_bar f ω + b_s * X_bar g ω))
    (Cv cm : ℝ)
    (hvar : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤ Cv * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2)
    (hmean : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      (∫ ω, X_bar f ω ∂P) = cm * ∫ x : ℝ × ℝ × ℝ, f x)
    {f g : E3_h30 → ℝ} (hf : Test_h30 f) (hg : Test_h30 g) (hfg : ∫ x, f x = ∫ x, g x) :
    ∫ ω : Om_h30, (ω f - ω g) ^ 2 ∂P ≤ Cv * ∫ x, (f x - g x) ^ 2 := by
  let sf : SchwartzMap (ℝ × ℝ × ℝ) ℝ := hf.2.toSchwartzMap hf.1
  let sg : SchwartzMap (ℝ × ℝ × ℝ) ℝ := hg.2.toSchwartzMap hg.1
  let h : SchwartzMap (ℝ × ℝ × ℝ) ℝ := (1 : ℝ) • sf + (-1 : ℝ) • sg
  have hh : ∀ x, h x = f x - g x := by
    intro x
    show (1 : ℝ) • f x + (-1 : ℝ) • g x = _
    simp [sub_eq_add_neg]
  have h1 : X_bar h =ᵐ[P] fun ω => ω f - ω g := by
    filter_upwards [hlin 1 (-1) sf sg, hX sf hf.2, hX sg hg.2] with ω e1 e2 e3
    rw [show X_bar h ω = X_bar ((1 : ℝ) • sf + (-1 : ℝ) • sg) ω from rfl, e1, e2, e3]
    show 1 * ω f + -1 * ω g = _
    ring
  have hif : Integrable f := hf.1.continuous.integrable_of_hasCompactSupport hf.2
  have hig : Integrable g := hg.1.continuous.integrable_of_hasCompactSupport hg.2
  have h2 : ∫ ω, X_bar h ω ∂P = 0 := by
    rw [hmean h]
    simp_rw [hh]
    rw [integral_sub hif hig, hfg, sub_self, mul_zero]
  have h3 := hvar h
  rw [h2] at h3
  simp_rw [hh] at h3
  refine le_trans (le_of_eq ?_) h3
  refine integral_congr_ae ?_
  filter_upwards [h1] with ω e1
  rw [e1, sub_zero]

/-- Time translation is continuous in `L²(ℝ³)` on tests. -/
private lemma tendsto_shift_L2_h30 {f : E3_h30 → ℝ} (hf : Test_h30 f) (t : ℝ) :
    Tendsto (fun s : ℝ => ∫ x, (f (tr_h30 (0, 0, s) x) - f (tr_h30 (0, 0, t) x)) ^ 2)
      (𝓝 t) (𝓝 0) := by
  have hc : Continuous f := hf.1.continuous
  let m : E3_h30 × ℝ → E3_h30 := fun p => (p.1.1, p.1.2.1, p.1.2.2 + p.2)
  have hm : Continuous m := by fun_prop
  let k : Set E3_h30 := m '' (tsupport f ×ˢ Set.Icc (t - 1) (t + 1))
  have hk : IsCompact k := (hf.2.isCompact.prod isCompact_Icc).image hm
  have hzero : ∀ s ∈ Set.Icc (t - 1) (t + 1), ∀ x, x ∉ k → f (tr_h30 (0, 0, s) x) = 0 := by
    intro s hs x hx
    by_contra hne
    refine hx ⟨(tr_h30 (0, 0, s) x, s), ⟨subset_tsupport f hne, hs⟩, ?_⟩
    simp [m, tr_h30]
  have ht : t ∈ Set.Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn
      (fun s : ℝ => ∫ x, (f (tr_h30 (0, 0, s) x) - f (tr_h30 (0, 0, t) x)) ^ 2)
      (Set.Icc (t - 1) (t + 1)) := by
    refine continuousOn_integral_of_compact_support (k := k) hk ?_ ?_
    · refine Continuous.continuousOn ?_
      unfold Function.uncurry tr_h30
      fun_prop
    · intro s x hs hx
      rw [hzero s hs x hx, hzero t ht x hx]
      norm_num
  have h1 := (hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).tendsto
  simpa using h1

private lemma isAddHaar_h30 : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := by
  have h2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  exact inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))).IsAddHaarMeasure

private lemma integral_tr_h30 (a : E3_h30) (f : E3_h30 → ℝ) :
    ∫ x, f (tr_h30 a x) = ∫ x, f x := by
  have := isAddHaar_h30
  exact integral_sub_right_eq_self f a

/-- Clause 1: time shifts are strongly continuous on cylinder vectors. -/
private lemma tendsto_iota_shift_h30 [IsProbabilityMeasure P] (hth : MeasurePreserving th_h30 P P)
    (hinner : ∀ G ∈ Acyl_h30, ∀ H ∈ Acyl_h30,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (th_h30 ω)) * H ω ∂P).re)
    (hX : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f))
    (hexp : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (a : ℝ),
      Integrable (fun ω : Om_h30 => Real.exp (a * X_bar f ω)) P)
    (hlin : ∀ (a b_s : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b_s • g) =ᵐ[P] (fun ω => a * X_bar f ω + b_s * X_bar g ω))
    (Cv cm : ℝ)
    (hvar : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤ Cv * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2)
    (hmean : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      (∫ ω, X_bar f ω ∂P) = cm * ∫ x : ℝ × ℝ × ℝ, f x)
    {G : Om_h30 → ℂ} (hG : G ∈ Acyl_h30) (t : ℝ) (ht : 0 < t) (s : ℕ → ℝ) (hs0 : ∀ k, 0 ≤ s k)
    (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun k => ‖ι (fun ω => G (trO_h30 (0, 0, s k) ω)) -
      ι (fun ω => G (trO_h30 (0, 0, t) ω))‖) atTop (𝓝 0) := by
  have hL2 : ∀ G ∈ Acyl_h30, MemLp G 2 P := fun G hG => memLp_acyl_h30 P X_bar hX hexp hG
  have hGs : ∀ k, (fun ω => G (trO_h30 (0, 0, s k) ω)) ∈ Acyl_h30 := fun k => acyl_tr_h30 _ (hs0 k) hG
  have hGt : (fun ω => G (trO_h30 (0, 0, t) ω)) ∈ Acyl_h30 := acyl_tr_h30 _ ht.le hG
  obtain ⟨d, f, F, K, hf, hK, hF, hGF⟩ := hG
  let I : Fin d → ℝ → ℝ := fun l r => ∫ x, (f l (tr_h30 (0, 0, r) x) - f l (tr_h30 (0, 0, t) x)) ^ 2
  have hdiff : ∀ k l, MemLp (fun ω : Om_h30 => ω (fun x => f l (tr_h30 (0, 0, s k) x)) -
      ω (fun x => f l (tr_h30 (0, 0, t) x))) 2 P := fun k l =>
    (memLp_eval_h30 P X_bar hX hexp (test_tr_h30 _ (hf l).1)).sub
      (memLp_eval_h30 P X_bar hX hexp (test_tr_h30 _ (hf l).1))
  have hbound : ∀ k, ‖ι (fun ω => G (trO_h30 (0, 0, s k) ω)) - ι (fun ω => G (trO_h30 (0, 0, t) ω))‖ ^ 2 ≤
      (d : ℝ) * ∑ l : Fin d, K l ^ 2 * (Cv * I l (s k)) := by
    intro k
    refine (norm_iota_sub_sq_le_h30 P ι hth hinner hL2 (hGs k) hGt).trans ?_
    have hint : ∀ l, Integrable (fun ω : Om_h30 => K l ^ 2 * (ω (fun x => f l (tr_h30 (0, 0, s k) x)) -
        ω (fun x => f l (tr_h30 (0, 0, t) x))) ^ 2) P := fun l => (hdiff k l).integrable_sq.const_mul _
    calc ∫ ω, ‖G (trO_h30 (0, 0, s k) ω) - G (trO_h30 (0, 0, t) ω)‖ ^ 2 ∂P
        ≤ ∫ ω : Om_h30, (d : ℝ) * ∑ l : Fin d, K l ^ 2 * (ω (fun x => f l (tr_h30 (0, 0, s k) x)) -
            ω (fun x => f l (tr_h30 (0, 0, t) x))) ^ 2 ∂P := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
            ((integrable_finsetSum _ fun l _ => hint l).const_mul _) (ae_of_all _ fun ω => ?_)
          dsimp only
          rw [hGF, hGF]
          have h1 := hF (fun l => trO_h30 (0, 0, s k) ω (f l)) (fun l => trO_h30 (0, 0, t) ω (f l))
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          refine h2.trans ?_
          have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
            (f := fun l => K l * |trO_h30 (0, 0, s k) ω (f l) - trO_h30 (0, 0, t) ω (f l)|)
          refine h3.trans (le_of_eq ?_)
          rw [Finset.card_univ, Fintype.card_fin]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [mul_pow, sq_abs]
          rfl
      _ = (d : ℝ) * ∑ l : Fin d, K l ^ 2 * ∫ ω : Om_h30, (ω (fun x => f l (tr_h30 (0, 0, s k) x)) -
            ω (fun x => f l (tr_h30 (0, 0, t) x))) ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun l _ => hint l]
          simp_rw [integral_const_mul]
      _ ≤ (d : ℝ) * ∑ l : Fin d, K l ^ 2 * (Cv * I l (s k)) := by
          gcongr with l _
          exact second_moment_h30 P X_bar hX hlin Cv cm hvar hmean (test_tr_h30 _ (hf l).1)
            (test_tr_h30 _ (hf l).1) (by rw [integral_tr_h30, integral_tr_h30])
  have hlim : Tendsto (fun k => (d : ℝ) * ∑ l : Fin d, K l ^ 2 * (Cv * I l (s k))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (d : ℝ) * ∑ l : Fin d, K l ^ 2 * (Cv * I l (s k))) atTop
        (𝓝 ((d : ℝ) * ∑ l : Fin d, K l ^ 2 * (Cv * 0))) :=
      (tendsto_finsetSum _ fun l _ => (((tendsto_shift_L2_h30 (hf l).1 t).comp hs).const_mul
        Cv).const_mul (K l ^ 2)).const_mul _
    simpa using h1
  have hsq := squeeze_zero (fun k => sq_nonneg _) hbound hlim
  have h2 := hsq.sqrt
  simpa using h2

/-! ### Bounded cylinder approximants -/

private def clampR_h30 (B r : ℝ) : ℝ := max (-B) (min B r)

private def clamp_h30 (B : ℝ) (z : ℂ) : ℂ := ⟨clampR_h30 B z.re, clampR_h30 B z.im⟩

private lemma clampR_sub_le_h30 (B r s : ℝ) : |clampR_h30 B r - clampR_h30 B s| ≤ |r - s| := by
  have h1 : LipschitzWith 1 (fun r : ℝ => max (-B) (min B r)) :=
    (LipschitzWith.id.const_min B).const_max (-B)
  have h2 := h1.dist_le_mul r s
  simpa [Real.dist_eq, clampR_h30] using h2

private lemma clamp_sub_le_h30 (B : ℝ) (z w : ℂ) : ‖clamp_h30 B z - clamp_h30 B w‖ ≤ 2 * ‖z - w‖ := by
  have h1 := Complex.norm_le_abs_re_add_abs_im (clamp_h30 B z - clamp_h30 B w)
  have h2 := clampR_sub_le_h30 B z.re w.re
  have h3 := clampR_sub_le_h30 B z.im w.im
  have h4 := Complex.abs_re_le_norm (z - w)
  have h5 := Complex.abs_im_le_norm (z - w)
  simp only [Complex.sub_re, Complex.sub_im, clamp_h30] at h1 h4 h5
  have h6 : ‖clamp_h30 B z - clamp_h30 B w‖ ≤ _ := h1
  linarith

private lemma clampR_abs_le_h30 {B : ℝ} (hB : 0 ≤ B) (r : ℝ) : |clampR_h30 B r| ≤ B := by
  unfold clampR_h30
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clamp_norm_le_h30 {B : ℝ} (hB : 0 ≤ B) (z : ℂ) : ‖clamp_h30 B z‖ ≤ 2 * B := by
  have h1 := Complex.norm_le_abs_re_add_abs_im (clamp_h30 B z)
  have h2 := clampR_abs_le_h30 hB z.re
  have h3 := clampR_abs_le_h30 hB z.im
  have h4 : ‖clamp_h30 B z‖ ≤ |clampR_h30 B z.re| + |clampR_h30 B z.im| := h1
  linarith

private lemma clamp_eq_h30 {B : ℝ} {z : ℂ} (hz : ‖z‖ ≤ B) : clamp_h30 B z = z := by
  have h1 : ∀ r : ℝ, |r| ≤ B → clampR_h30 B r = r := by
    intro r hr
    rw [abs_le] at hr
    unfold clampR_h30
    rw [min_eq_right hr.2, max_eq_right hr.1]
  apply Complex.ext
  · exact h1 _ ((Complex.abs_re_le_norm z).trans hz)
  · exact h1 _ ((Complex.abs_im_le_norm z).trans hz)

/-- Every vector of `H_OS` is approximated by a cylinder vector with a bounded profile. -/
private lemma exists_bounded_approx_h30 (hth : MeasurePreserving th_h30 P P)
    (hinner : ∀ G ∈ Acyl_h30, ∀ H ∈ Acyl_h30,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (th_h30 ω)) * H ω ∂P).re)
    (hL2 : ∀ G ∈ Acyl_h30, MemLp G 2 P)
    (hdense : closure (ι '' Acyl_h30) = Set.univ) (ξ : H_OS) (ε : ℝ) (hε : 0 < ε) :
    ∃ (d : ℕ) (f : Fin d → E3_h30 → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ) (B : ℝ),
      Pres_h30 f F K ∧ (∀ x, ‖F x‖ ≤ B) ∧ ‖ι (fun ω => F (fun l => ω (f l))) - ξ‖ ≤ ε := by
  have h1 : ξ ∈ closure (ι '' Acyl_h30) := by rw [hdense]; trivial
  obtain ⟨_, ⟨G, hG, rfl⟩, hGξ⟩ := Metric.mem_closure_iff.mp h1 (ε / 2) (half_pos hε)
  have hGL2 := hL2 G hG
  have hGm := measurable_acyl_h30 hG
  have hG' := hG
  obtain ⟨d, f, F, K, hf, hK, hF, hGF⟩ := hG
  have hpres : ∀ n : ℕ, Pres_h30 f (fun x => clamp_h30 n (F x)) (fun l => 2 * K l) := by
    intro n
    refine ⟨hf, fun l => mul_nonneg zero_le_two (hK l), fun x y => ?_⟩
    refine (clamp_sub_le_h30 n (F x) (F y)).trans ?_
    calc 2 * ‖F x - F y‖ ≤ 2 * ∑ l : Fin d, K l * |x l - y l| := by gcongr; exact hF x y
      _ = ∑ l : Fin d, 2 * K l * |x l - y l| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
  have hmem : ∀ n : ℕ, (fun ω : Om_h30 => clamp_h30 n (F (fun l => ω (f l)))) ∈ Acyl_h30 := fun n =>
    ⟨d, f, _, _, (hpres n).1, (hpres n).2.1, (hpres n).2.2, fun _ => rfl⟩
  have hlim : Tendsto (fun n : ℕ => ∫ ω : Om_h30, ‖clamp_h30 n (F (fun l => ω (f l))) - G ω‖ ^ 2 ∂P)
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => ∫ ω : Om_h30, ‖clamp_h30 n (F (fun l => ω (f l))) - G ω‖ ^ 2 ∂P)
        atTop (𝓝 (∫ _ : Om_h30, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω => 9 * ‖G ω‖ ^ 2) ?_
        (hGL2.norm.integrable_sq.const_mul 9) ?_ ?_
      · intro n
        exact (((measurable_acyl_h30 (hmem n)).sub hGm).norm.pow_const 2).aestronglyMeasurable
      · intro n
        refine ae_of_all _ fun ω => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _), ← hGF]
        have h3 := clamp_sub_le_h30 (n : ℝ) (G ω) 0
        rw [clamp_eq_h30 (B := (n : ℝ)) (z := 0) (by simp), sub_zero, sub_zero] at h3
        have h4 := norm_sub_le (clamp_h30 (n : ℝ) (G ω)) (G ω)
        have h5 : ‖clamp_h30 (n : ℝ) (G ω) - G ω‖ ≤ 3 * ‖G ω‖ := by linarith
        calc _ ≤ (3 * ‖G ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
          _ = _ := by ring
      · refine ae_of_all _ fun ω => ?_
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖G ω‖
        filter_upwards [eventually_ge_atTop n₀] with n hn
        rw [← hGF, clamp_eq_h30 (hn₀.trans (by exact_mod_cast hn)), sub_self, norm_zero]
        norm_num
    simpa using h2
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < (ε / 2) ^ 2 by positivity))).exists
  refine ⟨d, f, fun x => clamp_h30 n (F x), fun l => 2 * K l, 2 * n, hpres n,
    fun x => clamp_norm_le_h30 (Nat.cast_nonneg n) _, ?_⟩
  have h6 := (norm_iota_sub_sq_le_h30 P ι hth hinner hL2 (hmem n) hG').trans hn.le
  have h7 : ‖ι (fun ω : Om_h30 => clamp_h30 n (F (fun l => ω (f l)))) - ι G‖ ≤ ε / 2 :=
    le_of_sq_le_sq h6 (by positivity)
  rw [dist_eq_norm] at hGξ
  calc ‖ι (fun ω : Om_h30 => clamp_h30 n (F (fun l => ω (f l)))) - ξ‖
      = ‖(ι (fun ω : Om_h30 => clamp_h30 n (F (fun l => ω (f l)))) - ι G) - (ξ - ι G)‖ := by
        congr 1; abel
    _ ≤ _ := norm_sub_le _ _
    _ ≤ ε := by linarith

end Field


/-! ### Lattice smears -/

private abbrev Z3_h30 := ℤ × ℤ × ℤ

private noncomputable def pt_h30 (R : ℕ) (i : Z3_h30) : ℝ × ℝ × ℝ :=
  ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))

/-- Lattice smear of a test at scale `R` with normalization `S`. -/
private noncomputable def smr_h30 (R : ℕ) (S : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (σ : Z3_h30 → Bool) : ℝ :=
  S⁻¹ * ∑' i : Z3_h30, f (pt_h30 R i) * spinVal (σ i)

private lemma smr_congr_h30 (R : ℕ) (S : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (σ σ' : Z3_h30 → Bool)
    (h : ∀ i, f (pt_h30 R i) ≠ 0 → σ i = σ' i) : smr_h30 R S f σ = smr_h30 R S f σ' := by
  unfold smr_h30
  congr 1
  refine tsum_congr fun i => ?_
  by_cases hi : f (pt_h30 R i) = 0
  · rw [hi, zero_mul, zero_mul]
  · rw [h i hi]

private def reflZ_h30 (i : Z3_h30) : Z3_h30 := (i.1, i.2.1, -i.2.2)

private def shiftZ_h30 (h : ℕ) (i : Z3_h30) : Z3_h30 := (i.1, i.2.1, i.2.2 + (h : ℤ))

private lemma smr_refl_h30 (R : ℕ) (S : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (σ : Z3_h30 → Bool) :
    smr_h30 R S (fun x => f (x.1, x.2.1, -x.2.2)) σ = smr_h30 R S f (fun i => σ (reflZ_h30 i)) := by
  unfold smr_h30
  congr 1
  let e : Z3_h30 ≃ Z3_h30 :=
    ⟨reflZ_h30, reflZ_h30, fun i => by simp [reflZ_h30], fun i => by simp [reflZ_h30]⟩
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun i => ?_
  have h1 : (fun x : ℝ × ℝ × ℝ => f (x.1, x.2.1, -x.2.2)) (pt_h30 R (e i)) = f (pt_h30 R i) := by
    have h2 : e i = reflZ_h30 i := rfl
    simp only [h2, pt_h30, reflZ_h30]
    congr 3
    push_cast
    ring
  rw [h1]
  rfl

private lemma smr_shift_h30 (R : ℕ) (S : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (h : ℕ) (σ : Z3_h30 → Bool) :
    smr_h30 R S (fun x => f (x.1, x.2.1, x.2.2 - (h : ℝ) / (R : ℝ))) σ =
      smr_h30 R S f (fun i => σ (shiftZ_h30 h i)) := by
  unfold smr_h30
  congr 1
  let e : Z3_h30 ≃ Z3_h30 :=
    ⟨shiftZ_h30 h, fun i => (i.1, i.2.1, i.2.2 - (h : ℤ)), fun i => by simp [shiftZ_h30],
      fun i => by simp [shiftZ_h30]⟩
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun i => ?_
  have h1 : (fun x : ℝ × ℝ × ℝ => f (x.1, x.2.1, x.2.2 - (h : ℝ) / (R : ℝ))) (pt_h30 R (e i)) =
      f (pt_h30 R i) := by
    have h2 : e i = shiftZ_h30 h i := rfl
    simp only [h2, pt_h30, shiftZ_h30]
    congr 3
    push_cast
    ring
  rw [h1]
  rfl

/-- Only finitely many lattice points see a compactly supported test. -/
private lemma finite_support_pt_h30 (R : ℕ) (hR : 0 < R) (f : ℝ × ℝ × ℝ → ℝ)
    (hf : HasCompactSupport f) : {i : Z3_h30 | f (pt_h30 R i) ≠ 0}.Finite := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  let n : ℤ := ⌈r * R⌉
  refine (((Set.finite_Icc (-n) n).prod ((Set.finite_Icc (-n) n).prod (Set.finite_Icc (-n) n)))).subset ?_
  intro i hi
  have h1 := hr (subset_tsupport f hi)
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff] at h1
  have key : ∀ z : ℤ, ‖(z : ℝ) / (R : ℝ)‖ ≤ r → z ∈ Set.Icc (-n) n := by
    intro z hz
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR', div_le_iff₀ hR'] at hz
    have h2 : |(z : ℝ)| ≤ (n : ℝ) := hz.trans (Int.le_ceil _)
    have h3 : |z| ≤ n := by exact_mod_cast h2
    exact ⟨(abs_le.mp h3).1, (abs_le.mp h3).2⟩
  exact ⟨key _ h1.1, key _ h1.2.1, key _ h1.2.2⟩

private lemma measurable_smr_h30 (R : ℕ) (hR : 0 < R) (S : ℝ) (f : ℝ × ℝ × ℝ → ℝ)
    (hf : HasCompactSupport f) : Measurable (smr_h30 R S f) := by
  have hfin := finite_support_pt_h30 R hR f hf
  have h1 : smr_h30 R S f = fun σ => S⁻¹ * ∑ i ∈ hfin.toFinset, f (pt_h30 R i) * spinVal (σ i) := by
    funext σ
    unfold smr_h30
    congr 1
    refine tsum_eq_sum fun i hi => ?_
    have : f (pt_h30 R i) = 0 := by
      by_contra h
      exact hi (hfin.mem_toFinset.mpr h)
    rw [this, zero_mul]
  rw [h1]
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun i _ => Measurable.const_mul ?_ _) _
  exact (measurable_of_finite spinVal).comp (measurable_pi_apply i)

/-! ### Weak convergence from joint characteristic functions -/

private lemma weak_tendsto_of_charFun_h30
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
        (nhds (∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X_lim ω i : ℝ) : ℂ)) ∂P_lim)))
    (g : (Fin d → ℝ) → ℂ) (B : ℝ) (hg_cont : Continuous g) (hg_bd : ∀ x, ‖g x‖ ≤ B) :
    Tendsto (fun k => ∫ ω, g (X k ω) ∂(P k)) atTop (nhds (∫ ω, g (X_lim ω) ∂P_lim)) := by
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

/-- Bounded continuous functions of finitely many lattice smears converge in mean to the same
function of the limiting field. -/
private lemma tendsto_cyl_mean_h30 (R : ℕ → ℕ) (hR : ∀ k, 0 < R k) (S : ℕ → ℝ)
    (μ : ℕ → Measure (Z3_h30 → Bool)) [∀ k, IsProbabilityMeasure (μ k)]
    (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) [IsProbabilityMeasure P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (hX : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f))
    (hchar : ∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
      Tendsto
        (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smr_h30 (R k) (S k) (g l) σ : ℝ) : ℂ)) ∂(μ k))
        atTop
        (𝓝 (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P)))
    {d : ℕ} (f : Fin d → ℝ × ℝ × ℝ → ℝ)
    (hf : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (f l) ∧ HasCompactSupport (f l))
    (g : (Fin d → ℝ) → ℂ) (B : ℝ) (hg : Continuous g) (hgB : ∀ x, ‖g x‖ ≤ B) :
    Tendsto (fun k => ∫ σ, g (fun l => smr_h30 (R k) (S k) (f l) σ) ∂(μ k)) atTop
      (𝓝 (∫ ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ, g (fun l => ω (f l)) ∂P)) := by
  refine weak_tendsto_of_charFun_h30 μ P (fun k σ l => smr_h30 (R k) (S k) (f l) σ)
    (fun ω l => ω (f l)) (fun k => ?_) ?_ (fun t => ?_) g B hg hgB
  · exact (measurable_pi_iff.mpr fun l => measurable_smr_h30 (R k) (hR k) (S k) (f l) (hf l).2).aemeasurable
  · exact (measurable_pi_iff.mpr fun l => measurable_pi_apply (f l)).aemeasurable
  · have h1 := hchar d (fun l => (hf l).2.toSchwartzMap (hf l).1) t
    have h2 : ∀ l, X_bar ((hf l).2.toSchwartzMap (hf l).1) =ᵐ[P] fun ω => ω (f l) := fun l =>
      hX _ (hf l).2
    have h3 : (∫ ω, Complex.exp (Complex.I *
        ((∑ l : Fin d, t l * X_bar ((hf l).2.toSchwartzMap (hf l).1) ω : ℝ) : ℂ)) ∂P) =
        ∫ ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (f l) : ℝ) : ℂ)) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr h2] with ω hω
      simp only [hω]
    rw [h3] at h1
    exact h1

/-! ### Transfer-matrix columns against bulk means -/

/-- The cube of Lemma 4.2. -/
private def cube_h30 (c : ℤ × ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
    Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
    Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))

private lemma mem_cube_h30 (r : ℕ) (i : Z3_h30) (h1 : |i.1| ≤ r) (h2 : |i.2.1| ≤ r)
    (h3 : |i.2.2| ≤ r) : i ∈ cube_h30 (0, 0, 0) r := by
  rw [abs_le] at h1 h2 h3
  simp only [cube_h30, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Extension of a cube configuration by `-1`. -/
private def ext_h30 {Λ : Finset (ℤ × ℤ × ℤ)} (τ : SpinConfig ↥Λ) (i : Z3_h30) : Bool :=
  if hi : i ∈ Λ then τ ⟨i, hi⟩ else false

private lemma ext_of_mem_h30 {Λ : Finset (ℤ × ℤ × ℤ)} (τ : SpinConfig ↥Λ) (i : Z3_h30) (hi : i ∈ Λ) :
    ext_h30 τ i = τ ⟨i, hi⟩ := by
  simp only [ext_h30, hi, dite_true]

/-- The mean of a cylinder function is a finite sum over the assignments of its base. -/
private lemma integral_cylinder_h30 (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) [IsProbabilityMeasure μ]
    (Λ : Finset (ℤ × ℤ × ℤ)) (Φ : SpinConfig ↥Λ → ℂ) :
    ∫ σ, Φ (fun v => σ v.1) ∂μ =
      ∑ α : SpinConfig ↥Λ, (μ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal • Φ α := by
  have hmeas : Measurable (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥Λ) => σ v.1) :=
    measurable_pi_iff.mpr fun v => measurable_pi_apply v.1
  have : IsProbabilityMeasure (μ.map (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥Λ) => σ v.1)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hint : Integrable Φ (μ.map (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥Λ) => σ v.1)) :=
    Integrable.of_finite
  rw [← integral_map hmeas.aemeasurable hint.aestronglyMeasurable, integral_fintype hint]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Measure.real, Measure.map_apply hmeas (measurableSet_singleton α)]
  congr 3
  ext σ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]

/-- Weight of a stationary `N`-row chain. -/
private noncomputable def wt_h30 {α : Type} (N : ℕ) [NeZero N] (Q : Matrix α α ℝ) (π : α → ℝ)
    (s : Fin N → α) : ℝ :=
  π (s (Fin.ofNat N 0)) *
    ∏ j : Fin (N - 1), Q (s (Fin.ofNat N j.1)) (s (Fin.ofNat N (j.1 + 1)))

/-- Position of a cube site in the cylinder (the embedding of Lemma 4.2 at `x = 0`). -/
private def emb_h30 (N : ℕ) [NeZero N] (k_off r_B : ℕ) (x i : ℤ × ℤ × ℤ) : Fin N × (ZMod N × ZMod N) :=
  (Fin.ofNat N (k_off + Int.toNat (i.2.2 - x.2.2 + (r_B : ℤ))),
    (((i.1 - x.1 : ℤ) : ZMod N), ((i.2.1 - x.2.1 : ℤ) : ZMod N)))

/-- Lattice configuration read off from a window of `L + 1` rows. -/
private def lift_h30 {N L : ℕ} (path : Fin (L + 1) → SpinConfig (ZMod N × ZMod N)) (i : Z3_h30) : Bool :=
  path (Fin.ofNat (L + 1) i.2.2.toNat) (((i.1 : ℤ) : ZMod N), ((i.2.1 : ℤ) : ZMod N))

/-- A complex difference of weighted sums is bounded by its real and imaginary parts. -/
private lemma norm_split_h30 {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (a : κ₁ → ℝ) (z : κ₁ → ℂ)
    (b : κ₂ → ℝ) (y : κ₂ → ℂ) (E : ℝ)
    (hre : |(∑ s, a s * (z s).re) - ∑ t, b t * (y t).re| ≤ E)
    (him : |(∑ s, a s * (z s).im) - ∑ t, b t * (y t).im| ≤ E) :
    ‖(∑ s, ((a s : ℝ) : ℂ) * z s) - ∑ t, b t • y t‖ ≤ 2 * E := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : ((∑ s, ((a s : ℝ) : ℂ) * z s) - ∑ t, b t • y t).re =
      (∑ s, a s * (z s).re) - ∑ t, b t * (y t).re := by
    simp [Complex.re_sum]
  have h2 : ((∑ s, ((a s : ℝ) : ℂ) * z s) - ∑ t, b t • y t).im =
      (∑ s, a s * (z s).im) - ∑ t, b t * (y t).im := by
    simp [Complex.im_sum]
  rw [h1, h2]
  linarith

/-- For cylinder observables whose supports fit in the cube of Lemma 4.2, one family of spectral
columns represents every reflected and `h`-shifted pairing up to the error of Lemma 4.2. -/
private lemma lattice_columns_h30
    (R w : ℕ) (hR : 3 ≤ R) (hw : 100 ≤ w) (hw1 : 1 ≤ w) (β h_ext : ℝ) (hβ : 0 < β) [NeZero (w * R)]
    (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) [IsProbabilityMeasure μ]
    {M : ℕ} {hM : 0 < M} (Sp : TransferSpectrum M hM) (lam : ℝ)
    (ξ : SpinConfig (TorusRow w w R) → ℝ)
    (hC : IsConcreteTorusSpectrum w w R β h_ext Sp lam ξ)
    (E : ℝ)
    (hL42 : ∀ (g : SpinConfig ↥(cube_h30 (0, 0, 0) ((7 * w * R) / 20)) → ℝ) (B_f : ℝ),
      (∀ τ, |g τ| ≤ B_f) →
      |(∑ s : Fin (w * R) → SpinConfig (TorusRow w w R),
          wt_h30 (w * R) (markovKernelOfPerron (torusTransferMatrix w w R β h_ext) lam ξ)
            (stationaryLawOfPerron ξ) s *
          g (fun u => s (emb_h30 (w * R) (w * R - 2 * ((9 * w * R) / 20) - 2) ((9 * w * R) / 20) (0, 0, 0) u.1).1
            (emb_h30 (w * R) (w * R - 2 * ((9 * w * R) / 20) - 2) ((9 * w * R) / 20) (0, 0, 0) u.1).2)) -
        ∑ τ : SpinConfig ↥(cube_h30 (0, 0, 0) ((7 * w * R) / 20)),
          (μ {σ | ∀ u : ↥(cube_h30 (0, 0, 0) ((7 * w * R) / 20)), σ u.1 = τ u}).toReal * g τ| ≤ E * B_f)
    (S : ℝ) {n : ℕ} (d : Fin n → ℕ) (f : ∀ p, Fin (d p) → ℝ × ℝ × ℝ → ℝ)
    (F : ∀ p, (Fin (d p) → ℝ) → ℂ) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ p x, ‖F p x‖ ≤ B) (L : ℕ)
    (hsupp : ∀ p l i, f p l (pt_h30 R i) ≠ 0 →
      |i.1| ≤ (((7 * w * R) / 20 : ℕ) : ℤ) ∧ |i.2.1| ≤ (((7 * w * R) / 20 : ℕ) : ℤ) ∧
        0 ≤ i.2.2 ∧ i.2.2 ≤ (L : ℤ)) :
    ∃ a_R : Fin n → Fin M → ℂ, ∀ h : ℕ, L + h ≤ (7 * w * R) / 20 → ∀ p q : Fin n,
      ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-(h : ℝ) * Sp.E r / (R : ℝ)) : ℝ) : ℂ) * a_R q r) -
        ∫ σ, star (F p (fun l => smr_h30 R S (fun x => f p l (x.1, x.2.1, -x.2.2)) σ)) *
          F q (fun l => smr_h30 R S (fun x => f q l (x.1, x.2.1, x.2.2 - (h : ℝ) / (R : ℝ))) σ) ∂μ‖ ≤
        2 * (E * B ^ 2) := by
  classical
  have e7 : 7 * w * R = 7 * (w * R) := Nat.mul_assoc _ _ _
  have e9 : 9 * w * R = 9 * (w * R) := Nat.mul_assoc _ _ _
  have hN300 : 300 ≤ w * R := Nat.mul_le_mul hw hR
  let obs : Fin n → (Fin (L + 1) → SpinConfig (TorusRow w w R)) → ℂ := fun p path =>
    F p (fun l => smr_h30 R S (f p l) (lift_h30 path))
  obtain ⟨a_R, ha, -, -⟩ := (sec5_stationary_chain_sampling_columns_and_centered_grid_proof).1
    w w R hw1 hw1 hR β h_ext hβ Sp lam ξ hC (fun p s0 =>
      ∑ path : Fin (L + 1) → SpinConfig (TorusRow w w R),
        if path 0 = s0 then
          ((∏ j : Fin L, markovKernelOfPerron (torusTransferMatrix w w R β h_ext) lam ξ
            (path j.castSucc) (path j.succ) : ℝ) : ℂ) * obs p path
        else 0)
  refine ⟨a_R, fun h hLh p q => ?_⟩
  have h2 := (sec5_stationary_chain_sampling_columns_and_centered_grid_proof).2.1
    w w R hw1 hw1 hR β h_ext hβ Sp lam ξ hC obs h p q
  have ht0 : (w * R - 2 * ((9 * w * R) / 20) - 2 + (9 * w * R) / 20 - L) + 2 * L + h < w * R := by omega
  have h3 := (stationary_cylinder_reflected_window_trimming_proof w R hw hR β h_ext hβ Sp lam ξ hC).1
    L h (w * R - 2 * ((9 * w * R) / 20) - 2 + (9 * w * R) / 20 - L) ht0 (obs p) (obs q)
  let Φ : (Z3_h30 → Bool) → ℂ := fun σ =>
    star (F p (fun l => smr_h30 R S (fun x => f p l (x.1, x.2.1, -x.2.2)) σ)) *
      F q (fun l => smr_h30 R S (fun x => f q l (x.1, x.2.1, x.2.2 - (h : ℝ) / (R : ℝ))) σ)
  let g : SpinConfig ↥(cube_h30 (0, 0, 0) ((7 * w * R) / 20)) → ℂ := fun τ => Φ (ext_h30 τ)
  -- `Φ` depends on the reflected and the shifted configuration only on the supports
  have hΦcongr : ∀ (σ σ₁ σ₂ : Z3_h30 → Bool),
      (∀ i : Z3_h30, |i.1| ≤ (((7 * w * R) / 20 : ℕ) : ℤ) → |i.2.1| ≤ (((7 * w * R) / 20 : ℕ) : ℤ) →
        0 ≤ i.2.2 → i.2.2 ≤ (L : ℤ) → σ (reflZ_h30 i) = σ₁ i ∧ σ (shiftZ_h30 h i) = σ₂ i) →
      Φ σ = star (F p (fun l => smr_h30 R S (f p l) σ₁)) * F q (fun l => smr_h30 R S (f q l) σ₂) := by
    intro σ σ₁ σ₂ hσ
    have e1 : (fun l => smr_h30 R S (fun x => f p l (x.1, x.2.1, -x.2.2)) σ) =
        fun l => smr_h30 R S (f p l) σ₁ := by
      funext l
      rw [smr_refl_h30]
      refine smr_congr_h30 _ _ _ _ _ fun i hi => ?_
      obtain ⟨k1, k2, k3, k4⟩ := hsupp p l i hi
      exact (hσ i k1 k2 k3 k4).1
    have e2 : (fun l => smr_h30 R S (fun x => f q l (x.1, x.2.1, x.2.2 - (h : ℝ) / (R : ℝ))) σ) =
        fun l => smr_h30 R S (f q l) σ₂ := by
      funext l
      rw [smr_shift_h30]
      refine smr_congr_h30 _ _ _ _ _ fun i hi => ?_
      obtain ⟨k1, k2, k3, k4⟩ := hsupp q l i hi
      exact (hσ i k1 k2 k3 k4).2
    show star (F p _) * F q _ = _
    rw [e1, e2]
  have hmem : ∀ i : Z3_h30, |i.1| ≤ (((7 * w * R) / 20 : ℕ) : ℤ) → |i.2.1| ≤ (((7 * w * R) / 20 : ℕ) : ℤ) →
      0 ≤ i.2.2 → i.2.2 ≤ (L : ℤ) → reflZ_h30 i ∈ cube_h30 (0, 0, 0) ((7 * w * R) / 20) ∧
        shiftZ_h30 h i ∈ cube_h30 (0, 0, 0) ((7 * w * R) / 20) := by
    intro i k1 k2 k3 k4
    refine ⟨mem_cube_h30 _ _ k1 k2 ?_, mem_cube_h30 _ _ k1 k2 ?_⟩
    · show |(-i.2.2 : ℤ)| ≤ _
      rw [abs_neg, abs_of_nonneg k3]; omega
    · show |(i.2.2 + (h : ℤ) : ℤ)| ≤ _
      rw [abs_of_nonneg (by omega)]; omega
  have hΦrestrict : ∀ σ : Z3_h30 → Bool, Φ σ = g (fun v => σ v.1) := by
    intro σ
    rw [hΦcongr σ (fun i => σ (reflZ_h30 i)) (fun i => σ (shiftZ_h30 h i)) fun _ _ _ _ _ => ⟨rfl, rfl⟩]
    refine (hΦcongr _ _ _ fun i k1 k2 k3 k4 => ?_).symm
    obtain ⟨m1, m2⟩ := hmem i k1 k2 k3 k4
    exact ⟨ext_of_mem_h30 _ _ m1, ext_of_mem_h30 _ _ m2⟩
  have hbulk : ∫ σ, Φ σ ∂μ = ∑ τ : SpinConfig ↥(cube_h30 (0, 0, 0) ((7 * w * R) / 20)),
      (μ {σ | ∀ u : ↥(cube_h30 (0, 0, 0) ((7 * w * R) / 20)), σ u.1 = τ u}).toReal • g τ := by
    rw [← integral_cylinder_h30]
    exact integral_congr_ae (ae_of_all _ hΦrestrict)
  have hcyl : ∀ s : Fin (w * R) → SpinConfig (TorusRow w w R),
      star (obs p (fun m => s (Fin.ofNat (w * R)
        ((w * R - 2 * ((9 * w * R) / 20) - 2 + (9 * w * R) / 20 - L) + m.rev.1)))) *
        obs q (fun m => s (Fin.ofNat (w * R)
          ((w * R - 2 * ((9 * w * R) / 20) - 2 + (9 * w * R) / 20 - L) + L + h + m.1))) =
      g (fun u => s (emb_h30 (w * R) (w * R - 2 * ((9 * w * R) / 20) - 2) ((9 * w * R) / 20) (0, 0, 0) u.1).1
            (emb_h30 (w * R) (w * R - 2 * ((9 * w * R) / 20) - 2) ((9 * w * R) / 20) (0, 0, 0) u.1).2) := by
    intro s
    refine (hΦcongr _ _ _ fun i k1 k2 k3 k4 => ?_).symm
    obtain ⟨m1, m2⟩ := hmem i k1 k2 k3 k4
    have hi3 : i.2.2.toNat % (L + 1) = i.2.2.toNat := Nat.mod_eq_of_lt (by omega)
    rw [ext_of_mem_h30 _ _ m1, ext_of_mem_h30 _ _ m2]
    constructor
    · have r1 : w * R - 2 * ((9 * w * R) / 20) - 2 + Int.toNat (-i.2.2 - 0 + (((9 * w * R) / 20 : ℕ) : ℤ)) =
          (w * R - 2 * ((9 * w * R) / 20) - 2 + (9 * w * R) / 20 - L) +
            (Fin.ofNat (L + 1) i.2.2.toNat).rev.1 := by
        rw [Fin.val_rev, Fin.val_ofNat, hi3]
        omega
      show s (Fin.ofNat (w * R) (w * R - 2 * ((9 * w * R) / 20) - 2 +
        Int.toNat (-i.2.2 - 0 + (((9 * w * R) / 20 : ℕ) : ℤ)))) (((i.1 - 0 : ℤ) : ZMod (w * R)),
          ((i.2.1 - 0 : ℤ) : ZMod (w * R))) = s (Fin.ofNat (w * R) _) (((i.1 : ℤ) : ZMod (w * R)),
          ((i.2.1 : ℤ) : ZMod (w * R)))
      rw [r1, sub_zero, sub_zero]
    · have r2 : w * R - 2 * ((9 * w * R) / 20) - 2 + Int.toNat (i.2.2 + (h : ℤ) - 0 + (((9 * w * R) / 20 : ℕ) : ℤ)) =
          (w * R - 2 * ((9 * w * R) / 20) - 2 + (9 * w * R) / 20 - L) + L + h +
            (Fin.ofNat (L + 1) i.2.2.toNat).1 := by
        rw [Fin.val_ofNat, hi3]
        omega
      show s (Fin.ofNat (w * R) (w * R - 2 * ((9 * w * R) / 20) - 2 +
        Int.toNat (i.2.2 + (h : ℤ) - 0 + (((9 * w * R) / 20 : ℕ) : ℤ)))) (((i.1 - 0 : ℤ) : ZMod (w * R)),
          ((i.2.1 - 0 : ℤ) : ZMod (w * R))) = s (Fin.ofNat (w * R) _) (((i.1 : ℤ) : ZMod (w * R)),
          ((i.2.1 : ℤ) : ZMod (w * R)))
      rw [r2, sub_zero, sub_zero]
  -- the spectral pairing is a cylinder mean of `g`
  have hspec : (∑ r : Fin M, star (a_R p r) *
      ((Real.exp (-(h : ℝ) * Sp.E r / (R : ℝ)) : ℝ) : ℂ) * a_R q r) =
      ∑ s : Fin (w * R) → SpinConfig (TorusRow w w R),
        ((wt_h30 (w * R) (markovKernelOfPerron (torusTransferMatrix w w R β h_ext) lam ξ)
          (stationaryLawOfPerron ξ) s : ℝ) : ℂ) *
        g (fun u => s (emb_h30 (w * R) (w * R - 2 * ((9 * w * R) / 20) - 2) ((9 * w * R) / 20) (0, 0, 0) u.1).1
            (emb_h30 (w * R) (w * R - 2 * ((9 * w * R) / 20) - 2) ((9 * w * R) / 20) (0, 0, 0) u.1).2) := by
    refine (ha h p q).symm.trans (h2.symm.trans (h3.trans ?_))
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hcyl s, ← mul_assoc]
    rfl
  have hgB : ∀ τ, ‖g τ‖ ≤ B ^ 2 := by
    intro τ
    show ‖star (F p _) * F q _‖ ≤ _
    rw [norm_mul, norm_star, sq]
    exact mul_le_mul (hB _ _) (hB _ _) (norm_nonneg _) hB0
  have hre := hL42 (fun τ => (g τ).re) (B ^ 2) fun τ => (Complex.abs_re_le_norm _).trans (hgB τ)
  have him := hL42 (fun τ => (g τ).im) (B ^ 2) fun τ => (Complex.abs_im_le_norm _).trans (hgB τ)
  show ‖_ - ∫ σ, Φ σ ∂μ‖ ≤ _
  rw [hspec, hbulk]
  exact norm_split_h30 _ _ _ _ _ hre him

/-! ### Rank bound for a real Hilbert space with a complex structure -/

/-- The complex pairing carried by an orthogonal complex structure `J`. -/
private noncomputable def innC_h30 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H →L[ℝ] H) (u v : H) : ℂ :=
  ((@inner ℝ H _ u v : ℝ) : ℂ) + Complex.I * ((@inner ℝ H _ (J u) v : ℝ) : ℂ)

/-- The complex vector space structure defined by `J`. -/
@[reducible] private noncomputable def modC_h30 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H →L[ℝ] H) (hJJ : ∀ u, J (J u) = -u) : Module ℂ H where
  smul z u := z.re • u + z.im • J u
  one_smul u := by
    show (1 : ℂ).re • u + (1 : ℂ).im • J u = u
    simp
  mul_smul z w u := by
    show (z * w).re • u + (z * w).im • J u =
      z.re • (w.re • u + w.im • J u) + z.im • J (w.re • u + w.im • J u)
    simp only [Complex.mul_re, Complex.mul_im, map_add, map_smul, hJJ]
    module
  smul_zero z := by
    show z.re • (0 : H) + z.im • J 0 = 0
    simp
  smul_add z u v := by
    show z.re • (u + v) + z.im • J (u + v) = (z.re • u + z.im • J u) + (z.re • v + z.im • J v)
    simp only [map_add]
    module
  add_smul z w u := by
    show (z + w).re • u + (z + w).im • J u = (z.re • u + z.im • J u) + (w.re • u + w.im • J u)
    simp only [Complex.add_re, Complex.add_im]
    module
  zero_smul u := by
    show (0 : ℂ).re • u + (0 : ℂ).im • J u = 0
    simp

/-- `sec5_trace_norm_rank_contradiction_from_5_2`, Clause 3, for `H` with complex structure `J`. -/
private lemma rank_bound_J_h30 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H →L[ℝ] H) (hJJ : ∀ u, J (J u) = -u)
    (hJ : ∀ u v : H, @inner ℝ H _ (J u) (J v) = @inner ℝ H _ u v)
    (T : H →L[ℝ] H) (hTJ : ∀ u, J (T u) = T (J u)) (hT : ∀ u, ‖T u‖ ≤ ‖u‖)
    {N M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM)
    (y t_R α ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (ht : 0 ≤ t_R)
    (v a : Fin N → H)
    (hv : ∀ p q : Fin N, innC_h30 J (v p) (v q) = if p = q then 1 else 0)
    (hα : ∀ p : Fin N, α ≤ @inner ℝ H _ (v p) (T (v p)))
    (ha : ∀ p : Fin N, ‖a p - v p‖ ≤ ε)
    (a_R : Fin N → Fin M → ℂ)
    (hG : ∀ p q : Fin N, ‖(∑ r : Fin M, star (a_R p r) * a_R q r) - innC_h30 J (a p) (a q)‖ ≤ δ)
    (hD : ∀ p q : Fin N,
      ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
        innC_h30 J (a p) (T (a q))‖ ≤ δ) :
    (N : ℝ) * (α - Real.exp (-t_R * y) - (2 + Real.exp (-t_R * y)) * ((2 + ε) * ε)) - (N : ℝ) * δ -
      (Real.exp (-t_R * y) * (N : ℝ) + (N : ℝ) * Real.sqrt (N : ℝ)) * δ ≤ (S.eigCount y : ℝ) := by
  have hskew : ∀ u v : H, @inner ℝ H _ (J u) v = -@inner ℝ H _ u (J v) := by
    intro u v
    have h1 := hJ u (J v)
    rw [hJJ, inner_neg_right] at h1
    linarith
  have hself : ∀ u : H, @inner ℝ H _ (J u) u = 0 := by
    intro u
    have h1 := hskew u u
    rw [real_inner_comm] at h1
    have h2 : @inner ℝ H _ (J u) u = @inner ℝ H _ u (J u) := real_inner_comm _ _
    linarith
  let mC : Module ℂ H := modC_h30 J hJJ
  have hsmul : ∀ (z : ℂ) (u : H), z • u = z.re • u + z.im • J u := fun _ _ => rfl
  let iC : InnerProductSpace ℂ H :=
    { mC with
      norm_smul_le := by
        intro z u
        have h1 : ‖z • u‖ ^ 2 = (‖z‖ * ‖u‖) ^ 2 := by
          rw [hsmul, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
            real_inner_comm, hself u]
          have h2 : ‖J u‖ ^ 2 = ‖u‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ]
          rw [mul_pow, mul_pow, mul_pow, h2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
            Complex.sq_norm, Complex.normSq_apply]
          simp
          ring
        exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h1)
      inner := innC_h30 J
      norm_sq_eq_re_inner := by
        intro u
        show ‖u‖ ^ 2 = (innC_h30 J u u).re
        rw [innC_h30, hself, real_inner_self_eq_norm_sq, Complex.ofReal_zero, mul_zero, add_zero,
          Complex.ofReal_re]
      conj_inner_symm := by
        intro u v
        show (starRingEnd ℂ) (innC_h30 J v u) = innC_h30 J u v
        have h1 : @inner ℝ H _ (J v) u = -@inner ℝ H _ (J u) v := by
          rw [hskew v u, real_inner_comm]
        have h2 : @inner ℝ H _ v u = @inner ℝ H _ u v := real_inner_comm _ _
        apply Complex.ext <;> simp [innC_h30, h1, h2]
      add_left := by
        intro u v w
        show innC_h30 J (u + v) w = innC_h30 J u w + innC_h30 J v w
        simp only [innC_h30, map_add, inner_add_left]
        push_cast
        ring
      smul_left := by
        intro u v z
        show innC_h30 J (z • u) v = (starRingEnd ℂ) z * innC_h30 J u v
        rw [hsmul]
        have h1 : J (z.re • u + z.im • J u) = z.re • J u - z.im • u := by
          rw [map_add, map_smul, map_smul, hJJ]; module
        apply Complex.ext
        · simp [innC_h30, h1, inner_add_left, inner_sub_left, inner_smul_left]
        · simp [innC_h30, h1, inner_add_left, inner_sub_left, inner_smul_left]
          ring }
  let TC : H →L[ℂ] H :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := by
        intro z u
        show T (z • u) = z • T u
        rw [hsmul, hsmul, map_add, map_smul, map_smul, hTJ]
      cont := T.continuous }
  have hinn : ∀ u v : H, @inner ℂ H iC.toInner u v = innC_h30 J u v := fun _ _ => rfl
  have h3 := (sec5_trace_norm_rank_contradiction_from_5_2_proof).2.2.1 (PhysSpace := H) S y t_R α ε δ δ
    hε hδ hδ ht v a TC (fun p q => hv p q) hT (fun p => by
      refine (hα p).trans (le_of_eq ?_)
      show _ = (innC_h30 J (v p) (T (v p))).re
      simp [innC_h30]) ha a_R hG hD
  exact h3

/-! ### Elementary estimates for the final count -/

/-- A grid count of order `w²` with density bounded below caps the multiplicity `n`. -/
private lemma count_cap_h30 (Cy a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) (n : ℕ)
    (h : ∃ w_s : ℕ, ∀ j : ℕ, w_s ≤ 2 ^ j →
      (n : ℝ) * ((Nat.floor (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi)) : ℕ) : ℝ) ^ 2 * δ ≤
        Cy * ((2 ^ j : ℕ) : ℝ) ^ 2) :
    n ≤ Nat.ceil (Cy * (8 * Real.pi / a) ^ 2 / δ) := by
  obtain ⟨w_s, hw⟩ := h
  have hpi := Real.pi_pos
  let j : ℕ := max w_s (Nat.ceil (8 * Real.pi / a))
  have hj : j < 2 ^ j := Nat.lt_two_pow_self
  have h1 := hw j ((le_max_left _ _).trans hj.le)
  set W : ℝ := ((2 ^ j : ℕ) : ℝ) with hW
  have hWpos : 0 < W := by rw [hW]; positivity
  have h2 : 8 * Real.pi / a ≤ W :=
    (Nat.le_ceil _).trans (by rw [hW]; exact_mod_cast (le_max_right _ _).trans hj.le)
  have h3 : 8 * Real.pi ≤ W * a := (div_le_iff₀ ha).mp h2
  have h4 : 2 ≤ a * W / (4 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h5 : a * W / (4 * Real.pi) / 2 ≤ ((Nat.floor (a * W / (4 * Real.pi)) : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (a * W / (4 * Real.pi))
    linarith
  have h6 : (n : ℝ) * (a * W / (4 * Real.pi) / 2) ^ 2 * δ ≤ Cy * W ^ 2 := by
    refine le_trans ?_ h1
    gcongr
  have h7 : (n : ℝ) ≤ Cy * (8 * Real.pi / a) ^ 2 / δ := by
    rw [le_div_iff₀ hδ]
    have h8 : (a * W / (4 * Real.pi) / 2) ^ 2 = (a / (8 * Real.pi)) ^ 2 * W ^ 2 := by
      field_simp; ring
    rw [h8] at h6
    have h9 : ((n : ℝ) * (a / (8 * Real.pi)) ^ 2 * δ) * W ^ 2 ≤ Cy * W ^ 2 := by linarith
    have h10 := le_of_mul_le_mul_right h9 (by positivity)
    have h11 : (n : ℝ) * δ = ((n : ℝ) * (a / (8 * Real.pi)) ^ 2 * δ) * (8 * Real.pi / a) ^ 2 := by
      field_simp
    rw [h11]
    gcongr
  exact_mod_cast h7.trans (Nat.le_ceil _)

/-- Exponential errors beat the size of the sampling grid. -/
private lemma grid_error_h30 (A A' c κ : ℝ) (hc : 0 < c) (hκ : 0 < κ) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → (A + A' * (w : ℝ) ^ 2) * Real.exp (-c * w) ≤ κ := by
  have h0 : Tendsto (fun w : ℕ => c * (w : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h0).const_mul A
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h0).const_mul (A' / c ^ 2)
  have h3 := h1.add h2
  rw [mul_zero, mul_zero, add_zero] at h3
  obtain ⟨w₀, hw₀⟩ := eventually_atTop.mp (h3.eventually (ge_mem_nhds hκ))
  refine ⟨w₀, fun w hw => ?_⟩
  refine le_trans (le_of_eq ?_) (hw₀ w hw)
  simp only [Function.comp_apply]
  rw [show -c * (w : ℝ) = -(c * w) by ring]
  field_simp

/-- A tolerance for the comparison (5.2), depending only on the two exponentials. -/
private lemma exists_eps_h30 (α b : ℝ) (hb : 0 < b) (hba : b < α) :
    ∃ ε : ℝ, 0 < ε ∧ (2 + b) * ((2 + ε) * ε) ≤ (α - b) / 2 := by
  have h1 : 0 < (α - b) / (6 * (2 + b)) := div_pos (by linarith) (by linarith)
  refine ⟨min 1 ((α - b) / (6 * (2 + b))), lt_min one_pos h1, ?_⟩
  set ε := min 1 ((α - b) / (6 * (2 + b))) with hε
  have h2 : ε ≤ 1 := min_le_left _ _
  have h3 : ε ≤ (α - b) / (6 * (2 + b)) := min_le_right _ _
  have h4 : 0 < ε := lt_min one_pos h1
  have h5 : ε * (6 * (2 + b)) ≤ α - b := (le_div_iff₀ (by linarith)).mp h3
  have h6 : (2 + ε) * ε ≤ 3 * ε := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 2 + b by linarith)]

/-- Finitely many compactly supported positive-time tests share one integer support radius. -/
private lemma exists_radius_h30 {n : ℕ} (d : Fin n → ℕ) (f : ∀ j, Fin (d j) → E3_h30 → ℝ)
    (hf : ∀ j l, PosTest_h30 (f j l)) :
    ∃ ρ : ℕ, ∀ j l x, f j l x ≠ 0 →
      |x.1| ≤ (ρ : ℝ) ∧ |x.2.1| ≤ (ρ : ℝ) ∧ 0 < x.2.2 ∧ x.2.2 ≤ (ρ : ℝ) := by
  have h1 : ∀ j l, ∃ r : ℝ, ∀ x, f j l x ≠ 0 → ‖x‖ ≤ r := by
    intro j l
    obtain ⟨r, hr⟩ := (hf j l).1.2.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
    exact ⟨r, fun x hx => mem_closedBall_zero_iff.mp (hr (subset_tsupport _ hx))⟩
  choose r hr using h1
  refine ⟨Nat.ceil (∑ j, ∑ l, |r j l|), fun j l x hx => ?_⟩
  have h2 : ‖x‖ ≤ (Nat.ceil (∑ j, ∑ l, |r j l|) : ℝ) := by
    refine (hr j l x hx).trans ((le_abs_self _).trans (le_trans ?_ (Nat.le_ceil _)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ l, |r j l|)
      (fun j _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun l => |r j l|) (fun l _ => abs_nonneg _) (Finset.mem_univ l)
  rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff] at h2
  have h3 : 0 < x.2.2 := (hf j l).2 (subset_tsupport _ hx)
  exact ⟨h2.1, h2.2.1, h3, (le_abs_self _).trans h2.2.2⟩

/-- Weak convergence for a product of two bounded cylinder observables. -/
private lemma tendsto_pair_h30 (R : ℕ → ℕ) (hR : ∀ k, 0 < R k) (S : ℕ → ℝ)
    (μ : ℕ → Measure (Z3_h30 → Bool)) [∀ k, IsProbabilityMeasure (μ k)]
    (P : Measure Om_h30) [IsProbabilityMeasure P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → Om_h30 → ℝ)
    (hX : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f))
    (hchar : ∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
      Tendsto
        (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smr_h30 (R k) (S k) (g l) σ : ℝ) : ℂ)) ∂(μ k))
        atTop
        (𝓝 (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P)))
    {d₁ d₂ : ℕ} (f₁ : Fin d₁ → E3_h30 → ℝ) (f₂ : Fin d₂ → E3_h30 → ℝ)
    (hf₁ : ∀ l, Test_h30 (f₁ l)) (hf₂ : ∀ l, Test_h30 (f₂ l))
    (F₁ : (Fin d₁ → ℝ) → ℂ) (F₂ : (Fin d₂ → ℝ) → ℂ) (B : ℝ) (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hB₁ : ∀ x, ‖F₁ x‖ ≤ B) (hB₂ : ∀ x, ‖F₂ x‖ ≤ B) :
    Tendsto (fun k => ∫ σ, star (F₁ (fun l => smr_h30 (R k) (S k) (f₁ l) σ)) *
        F₂ (fun l => smr_h30 (R k) (S k) (f₂ l) σ) ∂(μ k)) atTop
      (𝓝 (∫ ω : Om_h30, star (F₁ (fun l => ω (f₁ l))) * F₂ (fun l => ω (f₂ l)) ∂P)) := by
  let f : Fin (d₁ + d₂) → E3_h30 → ℝ := Fin.append f₁ f₂
  have hf : ∀ l, Test_h30 (f l) := by
    intro l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [f, Fin.append_left]; exact hf₁ i
    · simp only [f, Fin.append_right]; exact hf₂ i
  let g : (Fin (d₁ + d₂) → ℝ) → ℂ := fun x =>
    star (F₁ (fun l => x (Fin.castAdd d₂ l))) * F₂ (fun l => x (Fin.natAdd d₁ l))
  have hg : Continuous g := by
    refine Continuous.mul (continuous_star.comp (hF₁.comp ?_)) (hF₂.comp ?_) <;> fun_prop
  have hgB : ∀ x, ‖g x‖ ≤ B * B := by
    intro x
    rw [norm_mul, norm_star]
    exact mul_le_mul (hB₁ _) (hB₂ _) (norm_nonneg _) ((norm_nonneg _).trans (hB₁ 0))
  have h1 := tendsto_cyl_mean_h30 R hR S μ P X_bar hX hchar f hf g (B * B) hg hgB
  simpa only [g, f, Fin.append_left, Fin.append_right] using h1

/-- On cylinder vectors the complex pairing is the reflected mean. -/
private lemma innC_iota_h30 {H_OS : Type} [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS]
    (P : Measure Om_h30) (ι : (Om_h30 → ℂ) → H_OS) (J : H_OS →L[ℝ] H_OS)
    (hinner : ∀ G ∈ Acyl_h30, ∀ H ∈ Acyl_h30,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (th_h30 ω)) * H ω ∂P).re)
    (hJι : ∀ G ∈ Acyl_h30, J (ι G) = ι (fun ω => Complex.I * G ω))
    {G H : Om_h30 → ℂ} (hG : G ∈ Acyl_h30) (hH : H ∈ Acyl_h30) :
    innC_h30 J (ι G) (ι H) = ∫ ω, star (G (th_h30 ω)) * H ω ∂P := by
  have h1 : ∫ ω, star ((fun ω => Complex.I * G ω) (th_h30 ω)) * H ω ∂P =
      -Complex.I * ∫ ω, star (G (th_h30 ω)) * H ω ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [star_mul']
    rw [Complex.star_def, Complex.conj_I]
    ring
  rw [innC_h30, hJι G hG, hinner G hG H hH, hinner _ (acyl_I_h30 hG) H hH, h1]
  apply Complex.ext <;> simp

/-- Lattice sites seen by a translated test lie in the cube of Lemma 4.2. -/
private lemma supp_lattice_h30 (R w ρ : ℕ) (hR : 0 < R) (hw : 5 * ρ + 100 ≤ w) (x₁ x₂ : ℝ)
    (hx₁ : |x₁| ≤ (w : ℝ) / 8) (hx₂ : |x₂| ≤ (w : ℝ) / 8) (i : Z3_h30)
    (h1 : |(i.1 : ℝ) / (R : ℝ) - x₁| ≤ (ρ : ℝ)) (h2 : |(i.2.1 : ℝ) / (R : ℝ) - x₂| ≤ (ρ : ℝ))
    (h3 : 0 < (i.2.2 : ℝ) / (R : ℝ) - 0) (h4 : (i.2.2 : ℝ) / (R : ℝ) - 0 ≤ (ρ : ℝ)) :
    |i.1| ≤ (((7 * w * R) / 20 : ℕ) : ℤ) ∧ |i.2.1| ≤ (((7 * w * R) / 20 : ℕ) : ℤ) ∧
      0 ≤ i.2.2 ∧ i.2.2 ≤ ((R * ρ : ℕ) : ℤ) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hw' : 5 * (ρ : ℝ) + 100 ≤ w := by exact_mod_cast hw
  have key : ∀ (z : ℤ) (x : ℝ), |x| ≤ (w : ℝ) / 8 → |(z : ℝ) / (R : ℝ) - x| ≤ (ρ : ℝ) →
      |z| ≤ (((7 * w * R) / 20 : ℕ) : ℤ) := by
    intro z x hx hz
    have k1 : |(z : ℝ) / (R : ℝ)| ≤ ρ + w / 8 := by
      have k2 := abs_add_le ((z : ℝ) / (R : ℝ) - x) x
      rw [sub_add_cancel] at k2
      linarith
    rw [abs_div, abs_of_pos hR', div_le_iff₀ hR'] at k1
    have k3 : |(z : ℝ)| * 20 ≤ 7 * w * R := by nlinarith
    have k4 : z.natAbs * 20 ≤ 7 * w * R := by
      have : ((z.natAbs * 20 : ℕ) : ℝ) ≤ ((7 * w * R : ℕ) : ℝ) := by
        push_cast [Nat.cast_natAbs]
        exact k3
      exact_mod_cast this
    have k5 : z.natAbs ≤ (7 * w * R) / 20 := (Nat.le_div_iff_mul_le (by norm_num)).mpr k4
    rw [Int.abs_eq_natAbs]
    exact_mod_cast k5
  rw [sub_zero] at h3 h4
  refine ⟨key _ _ hx₁ h1, key _ _ hx₂ h2, ?_, ?_⟩
  · have : (0 : ℝ) < i.2.2 := by
      have := mul_pos h3 hR'
      rwa [div_mul_cancel₀ _ hR'.ne'] at this
    exact_mod_cast this.le
  · rw [div_le_iff₀ hR'] at h4
    have : (i.2.2 : ℝ) ≤ ((R * ρ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- The rank bound on one box: `n` flat vectors, sampled on the centered grid of side `~ w / 4`,
force about `n d²` transfer-matrix energies below `y`. -/
private lemma box_bound_h30
    (R : ℕ → ℕ) (hR : ∀ k, 3 ≤ R k) (S : ℕ → ℝ)
    (μ : ℕ → Measure (Z3_h30 → Bool)) [∀ k, IsProbabilityMeasure (μ k)]
    (P : Measure Om_h30) [IsProbabilityMeasure P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → Om_h30 → ℝ)
    (hX : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f))
    (hchar : ∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
      Tendsto
        (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smr_h30 (R k) (S k) (g l) σ : ℝ) : ℂ)) ∂(μ k))
        atTop
        (𝓝 (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P)))
    {H_OS : Type} [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS]
    (ι : (Om_h30 → ℂ) → H_OS) (T J : H_OS →L[ℝ] H_OS) (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS))
    (hinner : ∀ G ∈ Acyl_h30, ∀ H ∈ Acyl_h30,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (th_h30 ω)) * H ω ∂P).re)
    (hTι : ∀ G ∈ Acyl_h30, T (ι G) = ι (fun ω => G (trO_h30 (0, 0, 1) ω)))
    (hTc : ∀ u, ‖T u‖ ≤ ‖u‖)
    (hJι : ∀ G ∈ Acyl_h30, J (ι G) = ι (fun ω => Complex.I * G ω))
    (hJJ : ∀ u, J (J u) = -u)
    (hJ : ∀ u v : H_OS, @inner ℝ H_OS _ (J u) (J v) = @inner ℝ H_OS _ u v)
    (hJT : ∀ u, J (T u) = T (J u))
    (hVι : ∀ (a : ℝ × ℝ), ∀ G ∈ Acyl_h30, V a (ι G) = ι (fun ω => G (trO_h30 (a.1, a.2, 0) ω)))
    (hV : ∀ (a : ℝ × ℝ) (u v : H_OS), @inner ℝ H_OS _ (V a u) (V a v) = @inner ℝ H_OS _ u v)
    (hVT : ∀ (a : ℝ × ℝ) (u : H_OS), V a (T u) = T (V a u))
    (a y α Cy E η ε B : ℝ) (ha : 0 < a) (hE : 0 ≤ E) (hη : 0 < η) (hε : 0 < ε) (hB0 : 0 ≤ B)
    (k₁ w ρ : ℕ) (hw : 5 * ρ + 100 ≤ w)
    (hcols : ∀ k : ℕ, k₁ ≤ k →
      ∃ (M : ℕ) (hM : 0 < M) (Sp : TransferSpectrum M hM),
        (Sp.eigCount y : ℝ) ≤ Cy * (w : ℝ) ^ 2 ∧
        ∀ {n : ℕ} (d : Fin n → ℕ) (f : ∀ p, Fin (d p) → ℝ × ℝ × ℝ → ℝ)
          (F : ∀ p, (Fin (d p) → ℝ) → ℂ) (B : ℝ), 0 ≤ B → (∀ p x, ‖F p x‖ ≤ B) → ∀ L : ℕ,
          (∀ p l i, f p l (pt_h30 (R k) i) ≠ 0 →
            |i.1| ≤ (((7 * w * R k) / 20 : ℕ) : ℤ) ∧ |i.2.1| ≤ (((7 * w * R k) / 20 : ℕ) : ℤ) ∧
              0 ≤ i.2.2 ∧ i.2.2 ≤ (L : ℤ)) →
          ∃ a_R : Fin n → Fin M → ℂ, ∀ h : ℕ, L + h ≤ (7 * w * R k) / 20 → ∀ p q : Fin n,
            ‖(∑ r : Fin M, star (a_R p r) *
                ((Real.exp (-(h : ℝ) * Sp.E r / (R k : ℝ)) : ℝ) : ℂ) * a_R q r) -
              ∫ σ, star (F p (fun l => smr_h30 (R k) (S k) (fun x => f p l (x.1, x.2.1, -x.2.2)) σ)) *
                F q (fun l => smr_h30 (R k) (S k)
                  (fun x => f q l (x.1, x.2.1, x.2.2 - (h : ℝ) / (R k : ℝ))) σ) ∂(μ k)‖ ≤
              2 * (E * B ^ 2))
    {n : ℕ} (ξ : Fin n → H_OS)
    (hξ : ∀ (j k : Fin n) (x y : ℤ × ℤ),
      innC_h30 J (V ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a)) (ξ j))
        (V ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a)) (ξ k)) =
          if j = k ∧ x = y then 1 else 0)
    (hTξ : ∀ j, α ≤ @inner ℝ H_OS _ (ξ j) (T (ξ j)))
    (d : Fin n → ℕ) (f : ∀ j, Fin (d j) → E3_h30 → ℝ) (F : ∀ j, (Fin (d j) → ℝ) → ℂ)
    (K : ∀ j, Fin (d j) → ℝ) (hpres : ∀ j, Pres_h30 (f j) (F j) (K j)) (hB : ∀ j x, ‖F j x‖ ≤ B)
    (happ : ∀ j, ‖ι (fun ω => F j (fun l => ω (f j l))) - ξ j‖ ≤ ε)
    (hρ : ∀ j l x, f j l x ≠ 0 →
      |x.1| ≤ (ρ : ℝ) ∧ |x.2.1| ≤ (ρ : ℝ) ∧ 0 < x.2.2 ∧ x.2.2 ≤ (ρ : ℝ))
    (N : ℕ) (hN : N = n * (Nat.floor (a * (w : ℝ) / (4 * Real.pi))) ^ 2) :
    (N : ℝ) * (α - Real.exp (-1 * y) - (2 + Real.exp (-1 * y)) * ((2 + ε) * ε)) -
      (N : ℝ) * (2 * (E * B ^ 2) + η) -
      (Real.exp (-1 * y) * (N : ℝ) + (N : ℝ) * Real.sqrt (N : ℝ)) * (2 * (E * B ^ 2) + η) ≤
      Cy * (w : ℝ) ^ 2 := by
  classical
  obtain ⟨hcard, hgrid⟩ :=
    (sec5_stationary_chain_sampling_columns_and_centered_grid_proof).2.2.1 a ha n w
  set dd : ℕ := Nat.floor (a * (w : ℝ) / (4 * Real.pi)) with hdd
  let e : (Fin n × Fin dd × Fin dd) ≃ Fin N := Fintype.equivFinOfCardEq (hcard.trans hN.symm)
  let jj : Fin N → Fin n := fun p => (e.symm p).1
  let zz : Fin N → ℤ × ℤ := fun p =>
    ((((e.symm p).2.1 : ℕ) : ℤ) - ((dd / 2 : ℕ) : ℤ), (((e.symm p).2.2 : ℕ) : ℤ) - ((dd / 2 : ℕ) : ℤ))
  let xx : Fin N → ℝ × ℝ := fun p =>
    (((zz p).1 : ℝ) * (Real.pi / a), ((zz p).2 : ℝ) * (Real.pi / a))
  have hxx : ∀ p, |(xx p).1| ≤ (w : ℝ) / 8 ∧ |(xx p).2| ≤ (w : ℝ) / 8 := fun p =>
    ⟨(hgrid (e.symm p).2.1).2, (hgrid (e.symm p).2.2).2⟩
  have hinj : ∀ p q : Fin N, (jj p = jj q ∧ zz p = zz q) ↔ p = q := by
    intro p q
    constructor
    · rintro ⟨h1, h2⟩
      apply e.symm.injective
      have h3 : (((e.symm p).2.1 : ℕ) : ℤ) - ((dd / 2 : ℕ) : ℤ) =
        (((e.symm q).2.1 : ℕ) : ℤ) - ((dd / 2 : ℕ) : ℤ) := congrArg Prod.fst h2
      have h4 : (((e.symm p).2.2 : ℕ) : ℤ) - ((dd / 2 : ℕ) : ℤ) =
        (((e.symm q).2.2 : ℕ) : ℤ) - ((dd / 2 : ℕ) : ℤ) := congrArg Prod.snd h2
      exact Prod.ext h1 (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · rintro rfl
      exact ⟨rfl, rfl⟩
  let g : ∀ p : Fin N, Fin (d (jj p)) → E3_h30 → ℝ := fun p l x =>
    f (jj p) l (tr_h30 ((xx p).1, (xx p).2, 0) x)
  have hg : ∀ p l, PosTest_h30 (g p l) := fun p l => posTest_tr_h30 _ le_rfl ((hpres (jj p)).1 l)
  let Gp : Fin N → Om_h30 → ℂ := fun p ω => F (jj p) (fun l => ω (g p l))
  have hGp : ∀ p, Gp p ∈ Acyl_h30 := fun p =>
    ⟨d (jj p), g p, F (jj p), K (jj p), hg p, (hpres (jj p)).2.1, (hpres (jj p)).2.2, fun _ => rfl⟩
  have hG0 : ∀ j, (fun ω : Om_h30 => F j (fun l => ω (f j l))) ∈ Acyl_h30 := fun j =>
    ⟨d j, f j, F j, K j, (hpres j).1, (hpres j).2.1, (hpres j).2.2, fun _ => rfl⟩
  have hVG : ∀ p, V (xx p) (ι (fun ω => F (jj p) (fun l => ω (f (jj p) l)))) = ι (Gp p) := fun p =>
    hVι (xx p) _ (hG0 (jj p))
  have hshift : ∀ p l, (fun x : E3_h30 => g p l (tr_h30 (0, 0, 1) x)) =
      fun x => g p l (x.1, x.2.1, x.2.2 - 1) := by
    intro p l
    funext x
    simp only [tr_h30, sub_zero]
  have hTG : ∀ p, T (ι (Gp p)) =
      ι (fun ω => F (jj p) (fun l => ω (fun x => g p l (x.1, x.2.1, x.2.2 - 1)))) := by
    intro p
    rw [hTι _ (hGp p)]
    congr 1
    funext ω
    show F (jj p) (fun l => ω (fun x => g p l (tr_h30 (0, 0, 1) x))) = _
    simp only [hshift]
  have hTGmem : ∀ p, (fun ω : Om_h30 =>
      F (jj p) (fun l => ω (fun x => g p l (x.1, x.2.1, x.2.2 - 1)))) ∈ Acyl_h30 := by
    intro p
    refine ⟨d (jj p), fun l x => g p l (x.1, x.2.1, x.2.2 - 1), F (jj p), K (jj p), fun l => ?_,
      (hpres (jj p)).2.1, (hpres (jj p)).2.2, fun _ => rfl⟩
    show PosTest_h30 (fun x => g p l (x.1, x.2.1, x.2.2 - 1))
    rw [← hshift]
    exact posTest_tr_h30 _ zero_le_one (hg p l)
  -- bulk convergence of all pairings
  let Λ : ℝ → Fin N → Fin N → ℂ := fun s p q =>
    ∫ ω : Om_h30, star (F (jj p) (fun l => ω (fun x => g p l (x.1, x.2.1, -x.2.2)))) *
      F (jj q) (fun l => ω (fun x => g q l (x.1, x.2.1, x.2.2 - s))) ∂P
  have hshiftTest : ∀ (s : ℝ) q l, Test_h30 (fun x => g q l (x.1, x.2.1, x.2.2 - s)) := by
    intro s q l
    have h1 := test_tr_h30 (0, 0, s) (hg q l).1
    simpa only [tr_h30, sub_zero] using h1
  have hlim : ∀ s p q, Tendsto (fun k =>
      ∫ σ, star (F (jj p) (fun l => smr_h30 (R k) (S k) (fun x => g p l (x.1, x.2.1, -x.2.2)) σ)) *
        F (jj q) (fun l => smr_h30 (R k) (S k) (fun x => g q l (x.1, x.2.1, x.2.2 - s)) σ) ∂(μ k))
      atTop (𝓝 (Λ s p q)) := fun s p q =>
    tendsto_pair_h30 R (fun k => lt_of_lt_of_le (by norm_num) (hR k)) S μ P X_bar hX hchar
      (fun l x => g p l (x.1, x.2.1, -x.2.2)) (fun l x => g q l (x.1, x.2.1, x.2.2 - s))
      (fun l => test_refl_h30 (hg p l).1) (hshiftTest s q) (F (jj p)) (F (jj q)) B
      (lip_continuous_h30 (hpres (jj p)).2.2) (lip_continuous_h30 (hpres (jj q)).2.2)
      (hB (jj p)) (hB (jj q))
  have hev : ∀ s, ∀ᶠ k in atTop, ∀ p q,
      ‖(∫ σ, star (F (jj p) (fun l => smr_h30 (R k) (S k) (fun x => g p l (x.1, x.2.1, -x.2.2)) σ)) *
        F (jj q) (fun l => smr_h30 (R k) (S k) (fun x => g q l (x.1, x.2.1, x.2.2 - s)) σ) ∂(μ k)) -
        Λ s p q‖ ≤ η := by
    intro s
    rw [eventually_all]
    intro p
    rw [eventually_all]
    intro q
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (hlim s p q)).eventually (ge_mem_nhds hη)
  obtain ⟨k, ⟨hk0, hk1⟩, hk⟩ := (((hev 0).and (hev 1)).and (eventually_ge_atTop k₁)).exists
  obtain ⟨M, hM, Sp, heig, hcol⟩ := hcols k hk
  have hRk : 0 < R k := lt_of_lt_of_le (by norm_num) (hR k)
  have hRk' : (R k : ℝ) ≠ 0 := by exact_mod_cast hRk.ne'
  obtain ⟨a_R, haR⟩ := hcol (fun p => d (jj p)) g (fun p => F (jj p)) B hB0 (fun p x => hB (jj p) x)
    (R k * ρ) (by
      intro p l i hi
      obtain ⟨h1, h2, h3, h4⟩ := hρ (jj p) l _ hi
      exact supp_lattice_h30 (R k) w ρ hRk hw (xx p).1 (xx p).2 (hxx p).1 (hxx p).2 i h1 h2 h3 h4)
  have hroom : R k * ρ + R k ≤ (7 * w * R k) / 20 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc (R k * ρ + R k) * 20 = (20 * ρ + 20) * R k := by ring
      _ ≤ (7 * w) * R k := Nat.mul_le_mul_right _ (by omega)
  have hT0 := haR 0 (by omega)
  have hT1 := haR (R k) hroom
  have hz0 : ((0 : ℕ) : ℝ) / (R k : ℝ) = 0 := by simp
  have hz1 : (R k : ℝ) / (R k : ℝ) = 1 := div_self hRk'
  simp only [hz0] at hT0
  simp only [hz1] at hT1
  have hVnorm : ∀ x u, ‖V x u‖ = ‖u‖ := by
    intro x u
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, hV,
      real_inner_self_eq_norm_sq]
  refine (rank_bound_J_h30 J hJJ hJ T hJT hTc Sp y 1 α ε (2 * (E * B ^ 2) + η) hε.le (by positivity)
    zero_le_one (fun p => V (xx p) (ξ (jj p))) (fun p => ι (Gp p)) ?_ ?_ ?_ a_R ?_ ?_).trans heig
  · intro p q
    refine (hξ (jj p) (jj q) (zz p) (zz q)).trans ?_
    simp only [hinj]
  · intro p
    rw [← hVT, hV]
    exact hTξ (jj p)
  · intro p
    rw [← hVG, ← map_sub, hVnorm]
    exact happ (jj p)
  · intro p q
    have h1 : innC_h30 J (ι (Gp p)) (ι (Gp q)) = Λ 0 p q := by
      rw [innC_iota_h30 P ι J hinner hJι (hGp p) (hGp q)]
      simp only [Λ, sub_zero]
      rfl
    have h2 : (∑ r : Fin M, star (a_R p r) * a_R q r) =
        ∑ r : Fin M, star (a_R p r) *
          ((Real.exp (-((0 : ℕ) : ℝ) * Sp.E r / (R k : ℝ)) : ℝ) : ℂ) * a_R q r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp
    rw [h1, h2]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hT0 p q) (hk0 p q))
  · intro p q
    have h1 : innC_h30 J (ι (Gp p)) (T (ι (Gp q))) = Λ 1 p q := by
      rw [hTG, innC_iota_h30 P ι J hinner hJι (hGp p) (hTGmem q)]
      rfl
    have h2 : (∑ r : Fin M, star (a_R p r) * ((Real.exp (-1 * Sp.E r) : ℝ) : ℂ) * a_R q r) =
        ∑ r : Fin M, star (a_R p r) *
          ((Real.exp (-(R k : ℝ) * Sp.E r / (R k : ℝ)) : ℝ) : ℂ) * a_R q r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show -(R k : ℝ) * Sp.E r / (R k : ℝ) = -1 * Sp.E r by field_simp]
    rw [h1, h2]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hT1 p q) (hk1 p q))

/-- The uniform cap on flat families, from the torus column comparison at all dyadic widths. -/
private lemma flat_cap_h30
    (R : ℕ → ℕ) (hR : ∀ k, 3 ≤ R k) (S : ℕ → ℝ)
    (μ : ℕ → Measure (Z3_h30 → Bool)) [∀ k, IsProbabilityMeasure (μ k)]
    (P : Measure Om_h30) [IsProbabilityMeasure P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → Om_h30 → ℝ)
    (hX : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f))
    (hexp : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (a : ℝ),
      Integrable (fun ω : Om_h30 => Real.exp (a * X_bar f ω)) P)
    (hchar : ∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
      Tendsto
        (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smr_h30 (R k) (S k) (g l) σ : ℝ) : ℂ)) ∂(μ k))
        atTop
        (𝓝 (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P)))
    {H_OS : Type} [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS]
    (ι : (Om_h30 → ℂ) → H_OS) (T J : H_OS →L[ℝ] H_OS) (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS))
    (hth : MeasurePreserving th_h30 P P)
    (hdense : closure (ι '' Acyl_h30) = Set.univ)
    (hinner : ∀ G ∈ Acyl_h30, ∀ H ∈ Acyl_h30,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (th_h30 ω)) * H ω ∂P).re)
    (hTι : ∀ G ∈ Acyl_h30, T (ι G) = ι (fun ω => G (trO_h30 (0, 0, 1) ω)))
    (hTc : ∀ u, ‖T u‖ ≤ ‖u‖)
    (hJι : ∀ G ∈ Acyl_h30, J (ι G) = ι (fun ω => Complex.I * G ω))
    (hJJ : ∀ u, J (J u) = -u)
    (hJ : ∀ u v : H_OS, @inner ℝ H_OS _ (J u) (J v) = @inner ℝ H_OS _ u v)
    (hJT : ∀ u, J (T u) = T (J u))
    (hVι : ∀ (a : ℝ × ℝ), ∀ G ∈ Acyl_h30, V a (ι G) = ι (fun ω => G (trO_h30 (a.1, a.2, 0) ω)))
    (hV : ∀ (a : ℝ × ℝ) (u v : H_OS), @inner ℝ H_OS _ (V a u) (V a v) = @inner ℝ H_OS _ u v)
    (hVT : ∀ (a : ℝ × ℝ) (u : H_OS), V a (T u) = T (V a u))
    (a y y₀ Cy C c : ℝ) (ha : 0 < a) (hy : y₀ < y) (hC : 0 < C) (hc : 0 < c) (k₁ w₁ : ℕ)
    (hcols : ∀ k j : ℕ, k₁ ≤ k → w₁ ≤ 2 ^ j →
      ∃ (M : ℕ) (hM : 0 < M) (Sp : TransferSpectrum M hM),
        (Sp.eigCount y : ℝ) ≤ Cy * ((2 ^ j : ℕ) : ℝ) ^ 2 ∧
        ∀ {n : ℕ} (d : Fin n → ℕ) (f : ∀ p, Fin (d p) → ℝ × ℝ × ℝ → ℝ)
          (F : ∀ p, (Fin (d p) → ℝ) → ℂ) (B : ℝ), 0 ≤ B → (∀ p x, ‖F p x‖ ≤ B) → ∀ L : ℕ,
          (∀ p l i, f p l (pt_h30 (R k) i) ≠ 0 →
            |i.1| ≤ (((7 * 2 ^ j * R k) / 20 : ℕ) : ℤ) ∧ |i.2.1| ≤ (((7 * 2 ^ j * R k) / 20 : ℕ) : ℤ) ∧
              0 ≤ i.2.2 ∧ i.2.2 ≤ (L : ℤ)) →
          ∃ a_R : Fin n → Fin M → ℂ, ∀ h : ℕ, L + h ≤ (7 * 2 ^ j * R k) / 20 → ∀ p q : Fin n,
            ‖(∑ r : Fin M, star (a_R p r) *
                ((Real.exp (-(h : ℝ) * Sp.E r / (R k : ℝ)) : ℝ) : ℂ) * a_R q r) -
              ∫ σ, star (F p (fun l => smr_h30 (R k) (S k) (fun x => f p l (x.1, x.2.1, -x.2.2)) σ)) *
                F q (fun l => smr_h30 (R k) (S k)
                  (fun x => f q l (x.1, x.2.1, x.2.2 - (h : ℝ) / (R k : ℝ))) σ) ∂(μ k)‖ ≤
              2 * (C * Real.exp (-c * ((2 ^ j : ℕ) : ℝ)) * B ^ 2)) :
    ∃ N : ℕ, ∀ (n : ℕ) (ξ : Fin n → H_OS),
      (∀ (j k : Fin n) (x y : ℤ × ℤ),
        innC_h30 J (V ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a)) (ξ j))
          (V ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a)) (ξ k)) =
            if j = k ∧ x = y then 1 else 0) →
      (∀ j, Real.exp (-1 * y₀) ≤ @inner ℝ H_OS _ (ξ j) (T (ξ j))) → n ≤ N := by
  have hbpos : 0 < Real.exp (-1 * y) := Real.exp_pos _
  have hba : Real.exp (-1 * y) < Real.exp (-1 * y₀) := Real.exp_lt_exp.mpr (by linarith)
  set α := Real.exp (-1 * y₀) with hα
  set b := Real.exp (-1 * y) with hb
  obtain ⟨ε, hε, hεb⟩ := exists_eps_h30 α b hbpos hba
  have hκ : 0 < (α - b) / 4 := by linarith
  have hL2 : ∀ G ∈ Acyl_h30, MemLp G 2 P := fun G hG => memLp_acyl_h30 P X_bar hX hexp hG
  refine ⟨Nat.ceil (Cy * (8 * Real.pi / a) ^ 2 / ((α - b) / 4)), fun n ξ hξ hTξ => ?_⟩
  refine count_cap_h30 Cy a ((α - b) / 4) ha hκ n ?_
  choose d f F K B₀ hpres hB₀ happ using fun j : Fin n =>
    exists_bounded_approx_h30 P ι hth hinner hL2 hdense (ξ j) ε hε
  let B : ℝ := ∑ j, |B₀ j|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : ∀ j x, ‖F j x‖ ≤ B := fun j x => (hB₀ j x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |B₀ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
  obtain ⟨ρ, hρ⟩ := exists_radius_h30 d f (fun j l => (hpres j).1 l)
  let C' : ℝ := 2 * (C * B ^ 2) + 1
  have hC' : 0 < C' := by positivity
  obtain ⟨w₂, hw₂⟩ := grid_error_h30 ((3 + b) * C') ((n : ℝ) * a ^ 2 * C') c ((α - b) / 4) hc hκ
  refine ⟨max w₁ (max w₂ (5 * ρ + 100)), fun j hj => ?_⟩
  have hj1 : w₁ ≤ 2 ^ j := (le_max_left _ _).trans hj
  have hj2 : w₂ ≤ 2 ^ j := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
  have hj3 : 5 * ρ + 100 ≤ 2 ^ j := (le_max_right _ _).trans ((le_max_right _ _).trans hj)
  have hbox := box_bound_h30 R hR S μ P X_bar hX hchar ι T J V hinner hTι hTc hJι hJJ hJ hJT hVι hV hVT
    a y α Cy (C * Real.exp (-c * ((2 ^ j : ℕ) : ℝ))) (Real.exp (-c * ((2 ^ j : ℕ) : ℝ))) ε B ha
    (by positivity) (Real.exp_pos _) hε hB0 k₁ (2 ^ j) ρ hj3 (fun k hk => hcols k j hk hj1) ξ hξ hTξ
    d f F K hpres hB happ hρ _ rfl
  have herr := hw₂ (2 ^ j) hj2
  set w : ℕ := 2 ^ j with hw
  set dd : ℕ := Nat.floor (a * (w : ℝ) / (4 * Real.pi)) with hdd
  have hNcast : ((n * dd ^ 2 : ℕ) : ℝ) = (n : ℝ) * (dd : ℝ) ^ 2 := by push_cast; ring
  have hN0 : (0 : ℝ) ≤ ((n * dd ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hddle : (dd : ℝ) ≤ a * w := by
    have h1 : (dd : ℝ) ≤ a * (w : ℝ) / (4 * Real.pi) := Nat.floor_le (by positivity)
    refine h1.trans (div_le_self (by positivity) ?_)
    have := Real.pi_gt_three
    linarith
  have hNle : ((n * dd ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) * a ^ 2 * (w : ℝ) ^ 2 := by
    rw [hNcast]
    calc (n : ℝ) * (dd : ℝ) ^ 2 ≤ (n : ℝ) * (a * w) ^ 2 := by gcongr
      _ = _ := by ring
  rw [← hNcast]
  generalize ((n * dd ^ 2 : ℕ) : ℝ) = Ng at hbox hN0 hNle ⊢
  have hsqrt : Real.sqrt Ng ≤ 1 + Ng := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hq : 0 < Real.exp (-c * (w : ℝ)) := Real.exp_pos _
  generalize Real.exp (-c * (w : ℝ)) = q at hbox herr hq
  have hδ : 2 * (C * q * B ^ 2) + q = C' * q := by simp only [C']; ring
  rw [hδ] at hbox
  have h51 : 1 + b + Real.sqrt Ng ≤ (3 + b) + (n : ℝ) * a ^ 2 * (w : ℝ) ^ 2 := by linarith
  have h52 : 0 ≤ C' * q := by positivity
  have h5 : (1 + b + Real.sqrt Ng) * (C' * q) ≤ (α - b) / 4 :=
    calc (1 + b + Real.sqrt Ng) * (C' * q)
        ≤ ((3 + b) + (n : ℝ) * a ^ 2 * (w : ℝ) ^ 2) * (C' * q) := by gcongr
      _ = ((3 + b) * C' + (n : ℝ) * a ^ 2 * C' * (w : ℝ) ^ 2) * q := by ring
      _ ≤ (α - b) / 4 := herr
  have h6 := mul_le_mul_of_nonneg_left h5 hN0
  have h7 := mul_le_mul_of_nonneg_left hεb hN0
  linarith

/-- Rounded lattice times converge to the target time. -/
private lemma tendsto_floor_h30 (R : ℕ → ℕ) (hR : Tendsto R atTop atTop) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun k => ((Nat.floor ((R k : ℝ) * t) : ℕ) : ℝ) / (R k : ℝ)) atTop (𝓝 t) := by
  have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) ht.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hR)
  refine h1.congr fun k => ?_
  simp only [Function.comp_apply, mul_comm t]


/-! ### The statement -/

/-- **Section 5.2, Step 9' (Rounded time shifts and uniform upper bound `n ≤ N` on flat vectors
in `H_OS`, wired directly to Theorem F Parts I & III + Step 1 + `R_k² / S_k → 0`).**
Takes directly the Part I and Part III conclusions of Theorem F (`μ, P, X_bar, H_OS, ι, S_semi, m`,
concrete torus spectra `spec`, Theorem 4.1 state count, and Lemma 4.2 cylinder-vs-bulk comparison),
the Step 1 complex structure `J` and spatial translations `V` on `H_OS`, and the scale decay
`((seq.R k : ℝ)^2) / seq.S k → 0` (which follows from premises (3)–(4) of Theorem F), and proves
for every `a > 0` and `y₀ < 2 * m`:
1. **Time-shift rounding (`P1117–1121`):** for any bounded Lipschitz cylinder `G ∈ 𝒜_cyl` on
 positive-time tests and any `t > 0`, as `R_k → ∞` with `t_k = ⌊R_k t⌋ / R_k`,
 `‖ι (fun ω => G (τ t_k ω)) - ι (fun ω => G (τ t ω))‖ → 0`;
2. **Uniform flat-vector bound (`Proposition 5.3` core in `H_OS`):** there exists `N : ℕ` such
 that every family `ξ : Fin n → H_OS` with orthonormal `(π/a) ℤ²` spatial translates under `V`
 (for the complex inner product `innerC u v = ⟪u, v⟫ + i ⟪J u, v⟫`) and energy at most `y₀`
 (`∀ t ≥ 0, ∀ j, exp(-t * y₀) ≤ ⟪ξ j, S_semi t (ξ j)⟫`) satisfies `n ≤ N`. -/
public theorem sec5_step9p_flat_vector_cap_in_HOS_from_F_proof
    (reg : Regime) (seq : RegimeSequence reg)
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (J : H_OS →L[ℝ] H_OS)
    (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS))
    (m : ℝ) (hm : 0 < m)
    -- Concrete torus spectra from Part III of Theorem F
    (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
        (torusConfig_card_pos seq k w1 w2 hw1 hw2))
    (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
    (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ)
    (y₀ a : ℝ) (ha : 0 < a) (hy : y₀ < 2 * m) :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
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
    let pt : ℕ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let smearSchwartz : ∀ (k : ℕ), SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ :=
      fun k f σ => (seq.S k)⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K_lip : Fin d → ℝ),
        (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K_lip l) ∧
        (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K_lip l * |x l - y l|) ∧
        ∀ ω, G ω = F (fun l => ω (f l))}
    let innerC : H_OS → H_OS → ℂ := fun u v =>
      ((@inner ℝ H_OS _ u v : ℝ) : ℂ) + Complex.I * ((@inner ℝ H_OS _ (J u) v : ℝ) : ℂ)
    -- Scale decay premise (follows from premises (3)-(4) of Theorem F)
    Filter.Tendsto (fun k => ((seq.R k : ℝ) ^ 2) / seq.S k) Filter.atTop (nhds 0) →
    -- Part I clauses of Theorem F
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
    (∀ (a b_s : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b_s • g) =ᵐ[P] (fun ω => a * X_bar f ω + b_s * X_bar g ω)) →
    (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
      Filter.Tendsto
        (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearSchwartz k (g l) σ : ℝ) : ℂ)) ∂(μ k))
        Filter.atTop
        (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P))) →
    (∃ (C_var c_mean : ℝ), 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi ϑ P P →
    (∀ a : ℝ × ℝ × ℝ,
      @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
        MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) →
    closure (ι '' 𝒜_cyl) = Set.univ →
    (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) →
    (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖) →
    -- Step 1 clauses (J, V)
    (∀ G ∈ 𝒜_cyl, J (ι G) = ι (fun ω => Complex.I * G ω)) →
    (∀ u : H_OS, J (J u) = -u) →
    (∀ u v : H_OS, @inner ℝ H_OS _ (J u) (J v) = @inner ℝ H_OS _ u v) →
    (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, J (S_semi t u) = S_semi t (J u)) →
    (∀ (a : ℝ × ℝ), ∀ G ∈ 𝒜_cyl, V a (ι G) = ι (fun ω => G (transΩ (a.1, a.2, 0) ω))) →
    (∀ (a : ℝ × ℝ) (u v : H_OS), @inner ℝ H_OS _ (V a u) (V a v) = @inner ℝ H_OS _ u v) →
    (∀ (a : ℝ × ℝ) (t : ℝ), 0 ≤ t → ∀ u : H_OS, V a (S_semi t u) = S_semi t (V a u)) →
    (∀ (a : ℝ × ℝ) (u : H_OS), V a (J u) = J (V a u)) →
    -- Part III clauses of Theorem F (concrete torus spectra, Theorem 4.1, Lemma 4.2)
    (∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
        (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2)) →
    (∀ y : ℝ, 0 < y → y < 2 * m →
      ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
        ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
          ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
            C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) →
    (∃ C c : ℝ, ∃ k0 w0 : ℕ, 0 < C ∧ 0 < c ∧
      ∀ (k w : ℕ), k0 ≤ k → ∀ (hw : max w0 100 ≤ w),
        let R := seq.R k
        let hw1 : 1 ≤ w :=
          Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w0 100) hw))
        letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
        let N : ℕ := w * R
        let P_tr := markovKernelOfPerron (torusTransferMatrix w w R (seq.β k) (seq.h k))
          (perron k w w hw1 hw1) (perronVec k w w hw1 hw1)
        let π := stationaryLawOfPerron (perronVec k w w hw1 hw1)
        let r_A : ℕ := (7 * w * R) / 20
        let r_B : ℕ := (9 * w * R) / 20
        let k_off : ℕ := N - 2 * r_B - 2
        ∀ (x : ℤ × ℤ × ℤ) (f : SpinConfig ↥(cubePts x r_A) → ℝ) (B_f : ℝ),
          (∀ τ_c, |f τ_c| ≤ B_f) →
          let emb_A_cyl : ↥(cubePts x r_A) → Fin N × TorusRow w w R := fun u =>
            (Fin.ofNat N (k_off + Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ))),
             (((u.1.1 - x.1 : ℤ) : ZMod N), ((u.1.2.1 - x.2.1 : ℤ) : ZMod N)))
          let E_cyl : ℝ :=
            ∑ s : Fin N → SpinConfig (TorusRow w w R),
              (π (s (Fin.ofNat N 0)) *
                ∏ j : Fin (N - 1), P_tr (s (Fin.ofNat N j.1)) (s (Fin.ofNat N (j.1 + 1)))) *
              f (fun u => s (emb_A_cyl u).1 (emb_A_cyl u).2)
          let E_bulk : ℝ :=
            ∑ τ_c : SpinConfig ↥(cubePts x r_A),
              (μ k {σ | ∀ u : ↥(cubePts x r_A), σ u.1 = τ_c u}).toReal * f τ_c
          |E_cyl - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f) →
    -- Conclusion (Step 9': rounding + uniform cap N on flat vectors in H_OS)
    (∀ G ∈ 𝒜_cyl, ∀ t : ℝ, 0 < t →
      Filter.Tendsto
        (fun k => ‖ι (fun ω => G (τ (((Nat.floor ((seq.R k : ℝ) * t) : ℕ) : ℝ) / (seq.R k : ℝ)) ω)) -
          ι (fun ω => G (τ t ω))‖)
        Filter.atTop (nhds 0)) ∧
    (∃ N : ℕ, ∀ (n : ℕ) (ξ : Fin n → H_OS),
      (∀ (j k : Fin n) (x y : ℤ × ℤ),
        innerC (V ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a)) (ξ j))
               (V ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a)) (ξ k)) =
          if j = k ∧ x = y then 1 else 0) →
      (∀ (t : ℝ), 0 ≤ t → ∀ j, Real.exp (-t * y₀) ≤ @inner ℝ H_OS _ (ξ j) (S_semi t (ξ j))) →
      n ≤ N) := by
  intro cubePts IsTest IsPosTest refl3 trans3 ϑ transΩ τ pt smearSchwartz 𝒜_cyl innerC
    _hdecay hX hlin hchar hvar hth _htr hdense hinner hSι hSc hJι hJJ hJ hJS hVι hV hVS _hVJ
    hconc h41 h42
  obtain ⟨Cv, cm, _hCv, hmom⟩ := hvar
  constructor
  · intro G hG t ht
    exact tendsto_iota_shift_h30 P X_bar ι hth hinner hX (fun f a => (hmom f).1 a) hlin Cv cm
      (fun f => (hmom f).2.1) (fun f => (hmom f).2.2) hG t ht
      (fun k => ((Nat.floor ((seq.R k : ℝ) * t) : ℕ) : ℝ) / (seq.R k : ℝ))
      (fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (tendsto_floor_h30 seq.R seq.R_tendsto t ht)
  · have hy₁ : y₀ ≤ max y₀ 0 := le_max_left _ _
    have hy₂ : 0 ≤ max y₀ 0 := le_max_right _ _
    have hy₃ : max y₀ 0 < 2 * m := max_lt hy (by linarith)
    obtain ⟨Cy, k_y, w_y, _hCy, hcount⟩ := h41 ((max y₀ 0 + 2 * m) / 2) (by linarith) (by linarith)
    obtain ⟨C, c, k0, w0, hC, hc, hcomp⟩ := h42
    obtain ⟨N, hN⟩ := flat_cap_h30 seq.R seq.R_ge_three seq.S μ P X_bar hX
      (fun f a => (hmom f).1 a) hchar ι (S_semi 1) J V hth hdense hinner (hSι 1 zero_le_one)
      (hSc 1 zero_le_one) hJι hJJ hJ (hJS 1 zero_le_one) hVι hV (fun a => hVS a 1 zero_le_one)
      a ((max y₀ 0 + 2 * m) / 2) y₀ Cy C c ha (by linarith) hC hc (max k_y k0) (max w_y (max w0 100))
      (by
        intro k j hk hj
        have hk₁ : k_y ≤ k := (le_max_left _ _).trans hk
        have hk₂ : k0 ≤ k := (le_max_right _ _).trans hk
        have hj₁ : w_y ≤ 2 ^ j := (le_max_left _ _).trans hj
        have hj₂ : max w0 100 ≤ 2 ^ j := (le_max_right _ _).trans hj
        have hj₃ : 100 ≤ 2 ^ j := (le_max_right _ _).trans hj₂
        have := prod_neZero_of_pos seq k (2 ^ j) Nat.one_le_two_pow
        refine ⟨_, _, spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow,
          hcount k j hk₁ hj₁, ?_⟩
        intro n d f F B hB0 hB L hsupp
        exact lattice_columns_h30 (seq.R k) (2 ^ j) (seq.R_ge_three k) hj₃ Nat.one_le_two_pow
          (seq.β k) (seq.h k) (seq.β_pos k) (μ k)
          (spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow)
          (perron k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow)
          (perronVec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow)
          (hconc k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow)
          (C * Real.exp (-c * ((2 ^ j : ℕ) : ℝ)))
          (fun g B_f hg => hcomp k (2 ^ j) hk₂ hj₂ (0, 0, 0) g B_f hg)
          (seq.S k) d f F B hB0 hB L hsupp)
    exact ⟨N, fun n ξ hξ hen => hN n ξ hξ fun j => hen 1 zero_le_one j⟩

end IsingStableParticles.Proofs
