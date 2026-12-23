-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
-- Imported so that the normed structure on `ℂ` elaborates along the same instance path here as in
-- `Paper/Statements.lean`, which makes the two statement types syntactically identical.
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
import IsingStableParticles.Proofs.Wave11Step2MomentGrowth

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# (Section 5), joining lemma D0: Fröhlich's Axioms B, C1 and C2 from Theorem F, Part I

1. **Kernel bounds.** Write `z = (z₁, z₂, z₃)` with `(z₁, z₂) ≠ 0`. The kernel `|z|^{-2Δ}` is at
 most `1 + d0Near (z₁, z₂)`, where `d0Near` is the local part of `‖·‖^{-2Δ}` on the plane. It is
 integrable because `2Δ < 2`. For `|z₃| > 1` the kernel is also at most `|z₃|^{-2Δ}`, which is
 integrable at infinity because `2Δ > 1`.
2. **Energy.** If `∫ |F q| |p - q|^{-2Δ} dq ≤ B` for every `p`, then `I_cont |F| ≤ B ∫ |F|`
 (Tonelli). The kernel bounds supply `B` for `F = h ⊗ α` (C1) and for `F = h ⊗ g_T` (C2).
3. **C1.** The Step 2 theorem with `q = 2` bounds the `L²` norm of `X_bar F` by
 `∫ |F| + √(I_cont |F|)`, up to a constant. Then apply the Cauchy-Schwarz inequality.
4. **C2.** The log-Laplace bound `(2.1)` gives
 `E exp (X_bar F) ≤ exp (|c_mean| ∫ |F| + C_proxy I_cont |F|)`. Both terms are `O(T + 1)`.
5. **B.** Shift the tests by `ε > 0` in the time direction and apply `H3`. A shift preserves the
 integral, so the variance bound controls the error by the `L²` norm of the difference, which is
 `O(√ε)`.
-/

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

/-! ### Notation -/

private abbrev D0Pt : Type := ℝ × ℝ × ℝ
private abbrev D0Om : Type := (D0Pt → ℝ) → ℝ

/-- The kernel `|p - q|^{-2Δ}` (Euclidean distance). -/
private noncomputable abbrev d0K (Δ : ℝ) (p q : D0Pt) : ℝ :=
  (Real.sqrt ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2)) ^ (-(2 * Δ))

/-- The energy `I_cont |F|`. -/
private noncomputable abbrev d0I (Δ : ℝ) (F : D0Pt → ℝ) : ℝ :=
  ∫ p : D0Pt × D0Pt, |F p.1| * |F p.2| * d0K Δ p.1 p.2 ∂volume

private lemma d0_haar3 : (volume : Measure D0Pt).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod
    ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure

private lemma d0_haar2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure

/-! ### Kernel bounds -/

/-- Local part of the kernel on the plane: `‖z‖^{-2Δ}` on the open unit ball, zero outside. -/
private noncomputable def d0Near (Δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (Set.Iio (1 : ℝ)).indicator (fun rad => rad ^ (-(2 * Δ))) ‖z‖

/-- Tail of the kernel in the time direction: `|u|^{-2Δ}` for `|u| > 1`, zero otherwise. -/
private noncomputable def d0Tail (Δ : ℝ) (u : ℝ) : ℝ :=
  (Set.Ioi (1 : ℝ)).indicator (fun rad => rad ^ (-(2 * Δ))) ‖u‖

/-- Indicator of the time interval `[-1, 1]`. -/
private noncomputable def d0Unit (u : ℝ) : ℝ := (Set.Icc (-1 : ℝ) 1).indicator (fun _ => 1) u

private lemma d0Near_nonneg (Δ : ℝ) (z : ℝ × ℝ) : 0 ≤ d0Near Δ z :=
  Set.indicator_apply_nonneg fun _ => Real.rpow_nonneg (norm_nonneg z) _

private lemma d0Tail_nonneg (Δ u : ℝ) : 0 ≤ d0Tail Δ u :=
  Set.indicator_apply_nonneg fun _ => Real.rpow_nonneg (norm_nonneg u) _

private lemma d0Unit_nonneg (u : ℝ) : 0 ≤ d0Unit u :=
  Set.indicator_apply_nonneg fun _ => zero_le_one

private lemma d0Unit_integrable : Integrable d0Unit volume :=
  (integrable_indicator_iff measurableSet_Icc).2 (by simp)

private lemma d0Unit_integral : ∫ u, d0Unit u ∂volume = 2 := by
  unfold d0Unit
  rw [integral_indicator measurableSet_Icc]
  simp
  norm_num

private lemma d0Near_measurable (Δ : ℝ) : Measurable (d0Near Δ) :=
  ((measurable_id.pow_const _).indicator measurableSet_Iio).comp measurable_norm

private lemma d0Tail_measurable (Δ : ℝ) : Measurable (d0Tail Δ) :=
  ((measurable_id.pow_const _).indicator measurableSet_Ioi).comp measurable_norm

private lemma d0Unit_measurable : Measurable d0Unit :=
  measurable_const.indicator measurableSet_Icc

private lemma d0Near_integrable (Δ : ℝ) (hΔ : Δ < 1) :
    Integrable (d0Near Δ) (volume : Measure (ℝ × ℝ)) := by
  have := d0_haar2
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  unfold d0Near
  rw [integrable_fun_norm_addHaar (volume : Measure (ℝ × ℝ))
    (f := (Set.Iio (1 : ℝ)).indicator (fun rad => rad ^ (-(2 * Δ)))), hdim]
  have hbase : IntegrableOn (fun rad : ℝ => rad ^ (1 - 2 * Δ)) (Set.Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hind : IntegrableOn
      ((Set.Iio (1 : ℝ)).indicator (fun rad : ℝ => rad ^ (1 - 2 * Δ))) (Set.Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi]
    exact hbase
  refine hind.congr_fun (fun rad hrad => ?_) measurableSet_Ioi
  have hpos : (0 : ℝ) < rad := hrad
  by_cases hlt : rad < 1
  · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hlt), Set.indicator_of_mem (Set.mem_Iio.mpr hlt),
      smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hpos]
    congr 1
    push_cast
    ring
  · rw [Set.indicator_of_notMem (by simpa using hlt), Set.indicator_of_notMem (by simpa using hlt),
      smul_zero]

private lemma d0Tail_integrable (Δ : ℝ) (hΔ : 1 / 2 < Δ) :
    Integrable (d0Tail Δ) (volume : Measure ℝ) := by
  unfold d0Tail
  rw [integrable_fun_norm_addHaar (volume : Measure ℝ)
    (f := (Set.Ioi (1 : ℝ)).indicator (fun rad => rad ^ (-(2 * Δ)))), Module.finrank_self]
  simp only [Nat.sub_self, pow_zero, one_smul]
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi]
  exact (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).mono_set Set.inter_subset_left

/-- The kernel is at most `1 + d0Near` of the space part. -/
private lemma d0K_le_near (Δ : ℝ) (hΔ : 0 < Δ) (p q : D0Pt) (hne : q.1 ≠ p.1) :
    d0K Δ p q ≤ 1 + d0Near Δ ((p.1, p.2.1) - (q.1, q.2.1)) := by
  set z : ℝ × ℝ := (p.1, p.2.1) - (q.1, q.2.1) with hz
  have hz1 : z.1 = p.1 - q.1 := rfl
  have hz2 : z.2 = p.2.1 - q.2.1 := rfl
  have hexp : -(2 * Δ) ≤ 0 := by linarith
  have hle : ‖z‖ ≤ Real.sqrt ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2) := by
    rw [Prod.norm_def, hz1, hz2]
    refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs] <;> refine Real.abs_le_sqrt ?_ <;>
      nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2.1 - q.2.1), sq_nonneg (p.2.2 - q.2.2)]
  have hpos : 0 < ‖z‖ := by
    refine norm_pos_iff.2 fun h0 => hne ?_
    have h1 : z.1 = 0 := by rw [h0]; rfl
    rw [hz1] at h1
    linarith
  rcases lt_or_ge ‖z‖ 1 with hlt | hge
  · have h1 : d0Near Δ z = ‖z‖ ^ (-(2 * Δ)) := Set.indicator_of_mem (Set.mem_Iio.mpr hlt) _
    rw [h1]
    linarith [Real.rpow_le_rpow_of_nonpos hpos hle hexp]
  · linarith [Real.rpow_le_one_of_one_le_of_nonpos (hge.trans hle) hexp, d0Near_nonneg Δ z]

/-- The kernel splits into a part on `|time| ≤ 1` and an integrable tail. -/
private lemma d0K_le_split (Δ : ℝ) (hΔ : 0 < Δ) (p q : D0Pt) (hne : q.1 ≠ p.1) :
    d0K Δ p q ≤ (1 + d0Near Δ ((p.1, p.2.1) - (q.1, q.2.1))) * d0Unit (p.2.2 - q.2.2) +
      d0Tail Δ (p.2.2 - q.2.2) := by
  rcases le_or_gt |p.2.2 - q.2.2| 1 with hle | hgt
  · have h1 : d0Unit (p.2.2 - q.2.2) = 1 := Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 hle)) _
    rw [h1, mul_one]
    linarith [d0K_le_near Δ hΔ p q hne, d0Tail_nonneg Δ (p.2.2 - q.2.2)]
  · have h1 : d0Tail Δ (p.2.2 - q.2.2) = |p.2.2 - q.2.2| ^ (-(2 * Δ)) :=
      Set.indicator_of_mem (Set.mem_Ioi.2 hgt) _
    have h2 : d0K Δ p q ≤ |p.2.2 - q.2.2| ^ (-(2 * Δ)) := by
      refine Real.rpow_le_rpow_of_nonpos (by linarith) (Real.abs_le_sqrt ?_) (by linarith)
      nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2.1 - q.2.1)]
    rw [h1]
    linarith [mul_nonneg (add_nonneg zero_le_one
      (d0Near_nonneg Δ ((p.1, p.2.1) - (q.1, q.2.1)))) (d0Unit_nonneg (p.2.2 - q.2.2))]

/-! ### Tonelli bounds -/

/-- A product of a space function and a time function integrates to the product of integrals. -/
private lemma d0_lintegral_split {A : ℝ × ℝ → ℝ≥0∞} {B : ℝ → ℝ≥0∞} (hA : Measurable A)
    (hB : Measurable B) :
    ∫⁻ q : D0Pt, A (q.1, q.2.1) * B q.2.2 ∂volume =
      (∫⁻ y, A y ∂volume) * ∫⁻ s, B s ∂volume := by
  have hm : Measurable fun q : D0Pt => A (q.1, q.2.1) * B q.2.2 := by fun_prop
  have h := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure ℝ)).lintegral_comp hm
  rw [← lintegral_prod_mul hA.aemeasurable hB.aemeasurable]
  exact h.symm

private lemma d0_integral_le {κ : Type*} [MeasurableSpace κ] {m : Measure κ} {f : κ → ℝ} {A : ℝ}
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (hA : 0 ≤ A)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂m ≤ ENNReal.ofReal A) : ∫ x, f x ∂m ≤ A := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hA h

private lemma d0K_nonneg (Δ : ℝ) (p q : D0Pt) : 0 ≤ d0K Δ p q :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

private lemma d0K_measurable (Δ : ℝ) : Measurable fun p : D0Pt × D0Pt => d0K Δ p.1 p.2 := by
  unfold d0K
  fun_prop

/-- `I_cont |F| ≤ A B` when `∫ |F| ≤ A` and `∫ |F q| |p - q|^{-2Δ} dq ≤ B` for every `p`. -/
private lemma d0_energy_le (Δ : ℝ) {F : D0Pt → ℝ} (hF : Measurable F) {A B : ℝ} (hA0 : 0 ≤ A)
    (hB0 : 0 ≤ B) (hA : ∫⁻ p, ENNReal.ofReal |F p| ∂volume ≤ ENNReal.ofReal A)
    (hB : ∀ p, ∫⁻ q, ENNReal.ofReal (|F q| * d0K Δ p q) ∂volume ≤ ENNReal.ofReal B) :
    d0I Δ F ≤ A * B := by
  have hK := d0K_measurable Δ
  have hm : Measurable fun p : D0Pt × D0Pt => |F p.1| * |F p.2| * d0K Δ p.1 p.2 :=
    ((hF.comp measurable_fst).norm.mul (hF.comp measurable_snd).norm).mul hK
  refine d0_integral_le hm (fun p => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (d0K_nonneg _ _ _)) (mul_nonneg hA0 hB0) ?_
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  have h1 : ∀ p : D0Pt, ∫⁻ q, ENNReal.ofReal (|F p| * |F q| * d0K Δ p q) ∂volume ≤
      ENNReal.ofReal |F p| * ENNReal.ofReal B := by
    intro p
    simp_rw [mul_assoc, ENNReal.ofReal_mul (abs_nonneg (F p))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (hB p) _
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hA0]
  exact mul_le_mul_left hA _

/-- Riesz potential on the plane: `∫ |h y| (1 + d0Near (x - y)) dy ≤ ‖h‖₁ + M ∫ d0Near`. -/
private lemma d0_planar (Δ : ℝ) (hΔ : Δ < 1) (h : SchwartzMap (ℝ × ℝ) ℝ) {M : ℝ}
    (hM : ∀ y, |h y| ≤ M) (x : ℝ × ℝ) :
    ∫⁻ y, ENNReal.ofReal (|h y| * (1 + d0Near Δ (x - y))) ∂volume ≤
      ENNReal.ofReal ((∫ y, |h y| ∂volume) + M * ∫ z, d0Near Δ z ∂volume) := by
  have := d0_haar2
  have hi1 : Integrable (fun y => |h y|) volume := h.integrable.abs
  have hi2 : Integrable (fun y => M * d0Near Δ (x - y)) volume :=
    ((d0Near_integrable Δ hΔ).comp_sub_left x).const_mul M
  have hval : ∫ y, (|h y| + M * d0Near Δ (x - y)) ∂volume =
      (∫ y, |h y| ∂volume) + M * ∫ z, d0Near Δ z ∂volume := by
    rw [integral_add hi1 hi2, integral_const_mul, integral_sub_left_eq_self (d0Near Δ) volume x]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hlin : ENNReal.ofReal (∫ y, (|h y| + M * d0Near Δ (x - y)) ∂volume) =
      ∫⁻ y, ENNReal.ofReal (|h y| + M * d0Near Δ (x - y)) ∂volume :=
    ofReal_integral_eq_lintegral_ofReal (hi1.add hi2) (Eventually.of_forall fun y =>
      add_nonneg (abs_nonneg _) (mul_nonneg hM0 (d0Near_nonneg _ _)))
  rw [← hval, hlin]
  refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  rw [mul_add, mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hM y) (d0Near_nonneg _ _))

private lemma d0_ae_ne (a : ℝ) : ∀ᵐ q : D0Pt ∂volume, q.1 ≠ a := by
  have h0 : ∀ᵐ u : ℝ ∂volume, u ≠ a := by simp [ae_iff]
  exact Measure.quasiMeasurePreserving_fst.ae h0

/-- Energy of a product test `h ⊗ α` with `∫ |α| ≤ A` (used for C1). -/
private lemma d0_energy_slice (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ : Δ < 1) (h : SchwartzMap (ℝ × ℝ) ℝ)
    {M : ℝ} (hM : ∀ y, |h y| ≤ M) {α : ℝ → ℝ} (hα : Integrable α volume) (hαm : Measurable α)
    (F : SchwartzMap D0Pt ℝ) (hF : ∀ x : D0Pt, F x = h (x.1, x.2.1) * α x.2.2) :
    (∫ x, |F x| ∂volume) ≤ (∫ y, |h y| ∂volume) * ∫ t, |α t| ∂volume ∧
    d0I Δ F ≤ ((∫ y, |h y| ∂volume) * ∫ t, |α t| ∂volume) *
      (((∫ y, |h y| ∂volume) + M * ∫ z, d0Near Δ z ∂volume) * ∫ t, |α t| ∂volume) := by
  have := d0_haar2
  have hH0 : 0 ≤ ∫ y, |h y| ∂volume := integral_nonneg fun _ => abs_nonneg _
  have hA0 : 0 ≤ ∫ t, |α t| ∂volume := integral_nonneg fun _ => abs_nonneg _
  have hN0 : 0 ≤ ∫ z, d0Near Δ z ∂volume := integral_nonneg fun _ => d0Near_nonneg _ _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hhm : Measurable h := h.continuous.measurable
  have hFm : Measurable F := F.continuous.measurable
  have hαl : ∫⁻ t, ENNReal.ofReal |α t| ∂volume = ENNReal.ofReal (∫ t, |α t| ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hα.abs (Eventually.of_forall fun _ => abs_nonneg _)).symm
  have hL : ∫⁻ p, ENNReal.ofReal |F p| ∂volume ≤
      ENNReal.ofReal ((∫ y, |h y| ∂volume) * ∫ t, |α t| ∂volume) := by
    have h1 : ∀ p : D0Pt, ENNReal.ofReal |F p| =
        (fun y => ENNReal.ofReal |h y|) (p.1, p.2.1) * (fun t => ENNReal.ofReal |α t|) p.2.2 :=
      fun p => by simp only [hF, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    simp_rw [h1]
    rw [d0_lintegral_split (A := fun y => ENNReal.ofReal |h y|)
      (B := fun t => ENNReal.ofReal |α t|) hhm.norm.ennreal_ofReal hαm.norm.ennreal_ofReal, hαl,
      ENNReal.ofReal_mul hH0, ofReal_integral_eq_lintegral_ofReal h.integrable.abs
        (Eventually.of_forall fun _ => abs_nonneg _)]
  refine ⟨d0_integral_le hFm.norm (fun _ => abs_nonneg _) (by positivity) hL,
    d0_energy_le Δ hFm (by positivity) (by positivity) hL fun p => ?_⟩
  have hnm := d0Near_measurable Δ
  have h1 : ∀ᵐ q : D0Pt ∂volume, ENNReal.ofReal (|F q| * d0K Δ p q) ≤
      (fun y => ENNReal.ofReal (|h y| * (1 + d0Near Δ ((p.1, p.2.1) - y)))) (q.1, q.2.1) *
        (fun t => ENNReal.ofReal |α t|) q.2.2 := by
    filter_upwards [d0_ae_ne p.1] with q hq
    rw [← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _)
      (add_nonneg zero_le_one (d0Near_nonneg _ _)))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hF, abs_mul]
    have h2 := mul_le_mul_of_nonneg_left (d0K_le_near Δ hΔ0 p q hq)
      (mul_nonneg (abs_nonneg (h (q.1, q.2.1))) (abs_nonneg (α q.2.2)))
    linarith
  refine (lintegral_mono_ae h1).trans ?_
  rw [d0_lintegral_split (A := fun y => ENNReal.ofReal (|h y| * (1 + d0Near Δ ((p.1, p.2.1) - y))))
    (B := fun t => ENNReal.ofReal |α t|) (by fun_prop) hαm.norm.ennreal_ofReal, hαl,
    ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left (d0_planar Δ hΔ h hM _) _

/-- Energy of a slab test: `|F| ≤ |h|` with time support in `[-(T + 1), T + 1]` (used for C2). -/
private lemma d0_energy_slab (Δ : ℝ) (hΔ0 : 1 / 2 < Δ) (hΔ : Δ < 1) (h : SchwartzMap (ℝ × ℝ) ℝ)
    {M : ℝ} (hM : ∀ y, |h y| ≤ M) {T : ℝ} (hT : 0 ≤ T) (F : SchwartzMap D0Pt ℝ)
    (hF : ∀ x : D0Pt, |F x| ≤ |h (x.1, x.2.1)|) (hF0 : ∀ x : D0Pt, T + 1 < |x.2.2| → F x = 0) :
    (∫ x, |F x| ∂volume) ≤ (∫ y, |h y| ∂volume) * (2 * T + 2) ∧
    d0I Δ F ≤ ((∫ y, |h y| ∂volume) * (2 * T + 2)) *
      (((∫ y, |h y| ∂volume) + M * ∫ z, d0Near Δ z ∂volume) * 2 +
        (∫ y, |h y| ∂volume) * ∫ u, d0Tail Δ u ∂volume) := by
  have := d0_haar2
  have hH0 : 0 ≤ ∫ y, |h y| ∂volume := integral_nonneg fun _ => abs_nonneg _
  have hN0 : 0 ≤ ∫ z, d0Near Δ z ∂volume := integral_nonneg fun _ => d0Near_nonneg _ _
  have hS0 : 0 ≤ ∫ u, d0Tail Δ u ∂volume := integral_nonneg fun _ => d0Tail_nonneg _ _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hhm : Measurable h := h.continuous.measurable
  have hFm : Measurable F := F.continuous.measurable
  have hhl : ∫⁻ y, ENNReal.ofReal |h y| ∂volume = ENNReal.ofReal (∫ y, |h y| ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal h.integrable.abs
      (Eventually.of_forall fun _ => abs_nonneg _)).symm
  have hL : ∫⁻ p, ENNReal.ofReal |F p| ∂volume ≤
      ENNReal.ofReal ((∫ y, |h y| ∂volume) * (2 * T + 2)) := by
    have h1 : ∀ p : D0Pt, ENNReal.ofReal |F p| ≤
        (fun y => ENNReal.ofReal |h y|) (p.1, p.2.1) *
          (Set.Icc (-(T + 1)) (T + 1)).indicator (fun _ => (1 : ℝ≥0∞)) p.2.2 := by
      intro p
      rcases le_or_gt |p.2.2| (T + 1) with hle | hgt
      · rw [Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 hle)), mul_one]
        exact ENNReal.ofReal_le_ofReal (hF p)
      · simp [hF0 p hgt]
    refine (lintegral_mono h1).trans ?_
    rw [d0_lintegral_split (A := fun y => ENNReal.ofReal |h y|) hhm.norm.ennreal_ofReal
      (measurable_const.indicator measurableSet_Icc), hhl, ENNReal.ofReal_mul hH0,
      lintegral_indicator measurableSet_Icc]
    refine mul_le_mul_right (le_of_eq ?_) _
    rw [setLIntegral_const, Real.volume_Icc, one_mul]
    congr 1
    ring
  refine ⟨d0_integral_le hFm.norm (fun _ => abs_nonneg _) (by positivity) hL,
    d0_energy_le Δ hFm (by positivity) (by positivity) hL fun p => ?_⟩
  have hnm := d0Near_measurable Δ
  have htm := d0Tail_measurable Δ
  have hum := d0Unit_measurable
  have hU : ∫⁻ s, ENNReal.ofReal (d0Unit (p.2.2 - s)) ∂volume = ENNReal.ofReal 2 := by
    rw [lintegral_sub_left_eq_self (fun s => ENNReal.ofReal (d0Unit s)) p.2.2,
      ← ofReal_integral_eq_lintegral_ofReal d0Unit_integrable
        (Eventually.of_forall d0Unit_nonneg), d0Unit_integral]
  have hS : ∫⁻ s, ENNReal.ofReal (d0Tail Δ (p.2.2 - s)) ∂volume =
      ENNReal.ofReal (∫ u, d0Tail Δ u ∂volume) := by
    rw [lintegral_sub_left_eq_self (fun s => ENNReal.ofReal (d0Tail Δ s)) p.2.2,
      ← ofReal_integral_eq_lintegral_ofReal (d0Tail_integrable Δ hΔ0)
        (Eventually.of_forall (d0Tail_nonneg Δ))]
  have h1 : ∀ᵐ q : D0Pt ∂volume, ENNReal.ofReal (|F q| * d0K Δ p q) ≤
      (fun y => ENNReal.ofReal (|h y| * (1 + d0Near Δ ((p.1, p.2.1) - y)))) (q.1, q.2.1) *
        (fun s => ENNReal.ofReal (d0Unit (p.2.2 - s))) q.2.2 +
      (fun y => ENNReal.ofReal |h y|) (q.1, q.2.1) *
        (fun s => ENNReal.ofReal (d0Tail Δ (p.2.2 - s))) q.2.2 := by
    filter_upwards [d0_ae_ne p.1] with q hq
    have e1 : 0 ≤ |h (q.1, q.2.1)| * (1 + d0Near Δ ((p.1, p.2.1) - (q.1, q.2.1))) :=
      mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one (d0Near_nonneg _ _))
    rw [← ENNReal.ofReal_mul e1, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg e1 (d0Unit_nonneg _))
        (mul_nonneg (abs_nonneg _) (d0Tail_nonneg _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := mul_le_mul (hF q) (d0K_le_split Δ (by linarith) p q hq) (d0K_nonneg _ _ _)
      (abs_nonneg _)
    linarith
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_add_left (by fun_prop),
    d0_lintegral_split (A := fun y => ENNReal.ofReal (|h y| * (1 + d0Near Δ ((p.1, p.2.1) - y))))
      (B := fun s => ENNReal.ofReal (d0Unit (p.2.2 - s))) (by fun_prop) (by fun_prop),
    d0_lintegral_split (A := fun y => ENNReal.ofReal |h y|)
      (B := fun s => ENNReal.ofReal (d0Tail Δ (p.2.2 - s))) (by fun_prop) (by fun_prop),
    hU, hS, hhl, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hH0]
  exact add_le_add (mul_le_mul_left (d0_planar Δ hΔ h hM _) _) le_rfl

/-! ### Probabilistic bounds -/

/-- The characteristic functional. -/
private noncomputable abbrev d0L (P : Measure D0Om) (X : SchwartzMap D0Pt ℝ → D0Om → ℝ)
    (f : SchwartzMap D0Pt ℝ) : ℂ := ∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂P

private lemma d0_memLp {P : Measure D0Om} [IsProbabilityMeasure P]
    {X : SchwartzMap D0Pt ℝ → D0Om → ℝ}
    (hexp : ∀ (f : SchwartzMap D0Pt ℝ) (a : ℝ), Integrable (fun ω => Real.exp (a * X f ω)) P)
    (f : SchwartzMap D0Pt ℝ) : MemLp (X f) 2 P := by
  have h1 : ProbabilityTheory.integrableExpSet (X f) P = Set.univ :=
    Set.eq_univ_of_forall fun a => hexp f a
  have h2 := ProbabilityTheory.memLp_of_mem_interior_integrableExpSet (X := X f) (μ := P)
    (by rw [h1, interior_univ]; trivial) 2
  simpa using h2

/-- The log-Laplace bound `(2.1)` and the mean formula give the exponential moment bound. -/
private lemma d0_exp_le {P : Measure D0Om} [IsProbabilityMeasure P]
    {X : SchwartzMap D0Pt ℝ → D0Om → ℝ} {Δ Cp cm : ℝ}
    (hexp : ∀ (f : SchwartzMap D0Pt ℝ) (a : ℝ), Integrable (fun ω => Real.exp (a * X f ω)) P)
    (hlog : ∀ f : SchwartzMap D0Pt ℝ,
      Real.log (∫ ω, Real.exp (X f ω - ∫ ω', X f ω' ∂P) ∂P) ≤ Cp * d0I Δ f)
    (hmean : ∀ f : SchwartzMap D0Pt ℝ, (∫ ω, X f ω ∂P) = cm * ∫ x : D0Pt, f x ∂volume)
    (f : SchwartzMap D0Pt ℝ) :
    Integrable (fun ω => Real.exp (X f ω)) P ∧
      ∫ ω, Real.exp (X f ω) ∂P ≤ Real.exp (|cm| * (∫ x, |f x| ∂volume) + Cp * d0I Δ f) := by
  have hi : Integrable (fun ω => Real.exp (X f ω)) P := by simpa using hexp f 1
  refine ⟨hi, ?_⟩
  set mean : ℝ := ∫ ω, X f ω ∂P with hm
  have hsplit : ∀ ω, Real.exp (X f ω - mean) = Real.exp (-mean) * Real.exp (X f ω) := fun ω => by
    rw [← Real.exp_add]; congr 1; ring
  have hi' : Integrable (fun ω => Real.exp (X f ω - mean)) P := by
    simp_rw [hsplit]; exact hi.const_mul _
  have hpos : 0 < ∫ ω, Real.exp (X f ω - mean) ∂P := integral_exp_pos hi'
  have h1 : ∫ ω, Real.exp (X f ω - mean) ∂P ≤ Real.exp (Cp * d0I Δ f) :=
    (Real.log_le_iff_le_exp hpos).1 (hlog f)
  have h2 : ∫ ω, Real.exp (X f ω) ∂P = Real.exp mean * ∫ ω, Real.exp (X f ω - mean) ∂P := by
    simp_rw [hsplit]
    rw [integral_const_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h3 : mean ≤ |cm| * ∫ x, |f x| ∂volume := by
    rw [hm, hmean f]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg _)
  rw [h2, Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.2 h3) h1 hpos.le (Real.exp_pos _).le

/-- Cauchy-Schwarz in the form produced by the Step 2 theorem. -/
private lemma d0_two_point {P : Measure D0Om} {Y Z : D0Om → ℝ} (hY : MemLp Y 2 P)
    (hZ : MemLp Z 2 P) {a b : ℝ} (ha : (∫ ω, |Y ω| ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤ a)
    (hb : (∫ ω, |Z ω| ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤ b) : |∫ ω, Y ω * Z ω ∂P| ≤ a * b := by
  have h1 := integral_mul_norm_le_Lp_mul_Lq (μ := P) (f := Y) (g := Z)
    Real.HolderConjugate.two_two (by simpa using hY) (by simpa using hZ)
  simp only [Real.norm_eq_abs] at h1
  have h2 : |∫ ω, Y ω * Z ω ∂P| ≤ ∫ ω, |Y ω| * |Z ω| ∂P := by
    refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
    simp_rw [abs_mul]
  have h0 : ∀ W : D0Om → ℝ, 0 ≤ (∫ ω, |W ω| ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := fun W =>
    Real.rpow_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _) _
  exact (h2.trans h1).trans (mul_le_mul ha hb (h0 Z) ((h0 Y).trans ha))

private lemma d0_exp_lipschitz (u v : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ))‖ ≤ |u - v| := by
  have h1 : Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ)) =
      Complex.exp (Complex.I * (v : ℂ)) * (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast; ring
  rw [h1, norm_mul, mul_comm Complex.I (v : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (Real.norm_eq_abs _).le

private lemma d0_exp_integrable {P : Measure D0Om} [IsProbabilityMeasure P] {u : D0Om → ℝ}
    (hu : AEMeasurable u P) : Integrable (fun ω => Complex.exp (Complex.I * (u ω : ℂ))) P := by
  refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
  · exact (Complex.continuous_exp.measurable.comp_aemeasurable
      ((Complex.measurable_ofReal.comp_aemeasurable hu).const_mul Complex.I)).aestronglyMeasurable
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- For tests with the same integral, `|L f - L g|` is at most `√(C_var ∫ (f - g)²)`. -/
private lemma d0_L_sub_le {P : Measure D0Om} [IsProbabilityMeasure P]
    {X : SchwartzMap D0Pt ℝ → D0Om → ℝ} {Cv cm : ℝ} (hmeas : ∀ f, AEMeasurable (X f) P)
    (hlin : ∀ (a b : ℝ) (f g : SchwartzMap D0Pt ℝ),
      X (a • f + b • g) =ᵐ[P] fun ω => a * X f ω + b * X g ω)
    (hexp : ∀ (f : SchwartzMap D0Pt ℝ) (a : ℝ), Integrable (fun ω => Real.exp (a * X f ω)) P)
    (hvar : ∀ f : SchwartzMap D0Pt ℝ, (∫ ω, (X f ω - ∫ ω', X f ω' ∂P) ^ 2 ∂P) ≤
      Cv * ∫ x : D0Pt, (f x) ^ 2 ∂volume)
    (hmean : ∀ f : SchwartzMap D0Pt ℝ, (∫ ω, X f ω ∂P) = cm * ∫ x : D0Pt, f x ∂volume)
    (f g : SchwartzMap D0Pt ℝ) (hfg : ∫ x, (f - g) x ∂volume = 0) :
    ‖d0L P X f - d0L P X g‖ ≤ Real.sqrt (Cv * ∫ x : D0Pt, ((f - g) x) ^ 2 ∂volume) := by
  have hsub : X (f - g) =ᵐ[P] fun ω => X f ω - X g ω := by
    have h := hlin 1 (-1) f g
    rw [one_smul, neg_one_smul, ← sub_eq_add_neg] at h
    filter_upwards [h] with ω hω
    rw [hω]; ring
  have hL2 := d0_memLp hexp (f - g)
  have h0 : ∫ ω, X (f - g) ω ∂P = 0 := by rw [hmean, hfg, mul_zero]
  have hv := hvar (f - g)
  simp only [h0, sub_zero] at hv
  have h1 : ‖d0L P X f - d0L P X g‖ ≤ ∫ ω, |X (f - g) ω| ∂P := by
    rw [d0L, d0L, ← integral_sub (d0_exp_integrable (hmeas f)) (d0_exp_integrable (hmeas g))]
    refine norm_integral_le_of_norm_le (hL2.integrable (by norm_num)).abs ?_
    filter_upwards [hsub] with ω hω
    rw [hω]
    exact d0_exp_lipschitz _ _
  refine h1.trans (Real.le_sqrt_of_sq_le (le_trans ?_ hv))
  have hi1 : Integrable (fun ω => |X (f - g) ω|) P := (hL2.integrable (by norm_num)).abs
  have hi2 : Integrable (fun ω => (X (f - g) ω) ^ 2) P := hL2.integrable_sq
  set avg : ℝ := ∫ ω, |X (f - g) ω| ∂P with havg
  have h3 : 0 ≤ ∫ ω, (|X (f - g) ω| - avg) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h5 : (fun ω => (|X (f - g) ω| - avg) ^ 2) =
      fun ω => ((X (f - g) ω) ^ 2 - 2 * avg * |X (f - g) ω|) + avg ^ 2 := by
    funext ω; rw [← sq_abs (X (f - g) ω)]; ring
  have h6 : Integrable (fun ω => (X (f - g) ω) ^ 2 - 2 * avg * |X (f - g) ω|) P :=
    hi2.sub (hi1.const_mul _)
  rw [h5, integral_add h6 (integrable_const _), integral_sub hi2 (hi1.const_mul _),
    integral_const_mul, ← havg] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  linarith

/-! ### Time shifts of Schwartz functions -/

/-- The `L²` modulus of continuity of a Schwartz function under translation. -/
private lemma d0_shift_sq (f : SchwartzMap D0Pt ℝ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ v : D0Pt,
      ∫ x, (f (x - v) - f x) ^ 2 ∂volume ≤ S * ‖v‖ := by
  have := d0_haar3
  set D : ℝ := SchwartzMap.seminorm ℝ 0 1 f with hD
  have hD0 : 0 ≤ D := apply_nonneg _ _
  have hlip : ∀ x v : D0Pt, |f (x - v) - f x| ≤ D * ‖v‖ := by
    intro x v
    have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := D)
      (s := Set.univ) (x := x) (y := x - v) (fun y _ => f.differentiableAt)
      (fun y _ => by
        have h2 := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f 1 y
        rwa [norm_iteratedFDeriv_one] at h2) convex_univ trivial trivial
    simpa [Real.norm_eq_abs] using h1
  have hi : Integrable (fun x => |f x|) volume := f.integrable.abs
  refine ⟨D * (2 * ∫ x, |f x| ∂volume),
    mul_nonneg hD0 (mul_nonneg zero_le_two (integral_nonneg fun _ => abs_nonneg _)), fun v => ?_⟩
  have hi2 : Integrable (fun x => |f (x - v)|) volume := hi.comp_sub_right v
  have h1 : ∫ x, (f (x - v) - f x) ^ 2 ∂volume ≤
      ∫ x, D * ‖v‖ * (|f (x - v)| + |f x|) ∂volume := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
      ((hi2.add hi).const_mul _) (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← sq_abs, sq]
    exact mul_le_mul (hlip x v) (abs_sub _ _) (abs_nonneg _)
      (mul_nonneg hD0 (norm_nonneg _))
  refine h1.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add hi2 hi,
    integral_sub_right_eq_self (fun x => |f x|) v]
  ring

/-- Reflection positivity passes from tests supported in `{t > 0}` to `{t ≥ 0}`. -/
private lemma d0_axiomB {P : Measure D0Om} [IsProbabilityMeasure P]
    {X : SchwartzMap D0Pt ℝ → D0Om → ℝ} {Cv cm : ℝ} (hmeas : ∀ f, AEMeasurable (X f) P)
    (hlin : ∀ (a b : ℝ) (f g : SchwartzMap D0Pt ℝ),
      X (a • f + b • g) =ᵐ[P] fun ω => a * X f ω + b * X g ω)
    (hexp : ∀ (f : SchwartzMap D0Pt ℝ) (a : ℝ), Integrable (fun ω => Real.exp (a * X f ω)) P)
    (hCv : 0 ≤ Cv)
    (hvar : ∀ f : SchwartzMap D0Pt ℝ, (∫ ω, (X f ω - ∫ ω', X f ω' ∂P) ^ 2 ∂P) ≤
      Cv * ∫ x : D0Pt, (f x) ^ 2 ∂volume)
    (hmean : ∀ f : SchwartzMap D0Pt ℝ, (∫ ω, X f ω ∂P) = cm * ∫ x : D0Pt, f x ∂volume)
    (hrp : ∀ (n : ℕ) (f f_refl : Fin n → SchwartzMap D0Pt ℝ) (c : Fin n → ℂ),
      (∀ i, tsupport (f i : D0Pt → ℝ) ⊆ {x : D0Pt | 0 < x.2.2}) →
      (∀ i x, f_refl i x = f i (x.1, x.2.1, -x.2.2)) →
      0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * d0L P X (f j - f_refl i)).re)
    (n : ℕ) (f f_refl : Fin n → SchwartzMap D0Pt ℝ) (c : Fin n → ℂ)
    (hf : ∀ i, tsupport (f i : D0Pt → ℝ) ⊆ {x : D0Pt | 0 ≤ x.2.2})
    (hrefl : ∀ i x, f_refl i x = f i (x.1, x.2.1, -x.2.2)) :
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * d0L P X (f j - f_refl i)).re := by
  have := d0_haar3
  let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have heps0 : ∀ k, 0 < eps k := fun k => by positivity
  have heps : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let shift : ℝ → D0Pt := fun t => (0, 0, t)
  have hshift : ∀ t, ‖shift t‖ = |t| := fun t => by simp [shift, Prod.norm_def]
  let up : ℕ → Fin n → SchwartzMap D0Pt ℝ := fun k i =>
    SchwartzMap.compSubConstCLM ℝ (shift (eps k)) (f i)
  let dn : ℕ → Fin n → SchwartzMap D0Pt ℝ := fun k i =>
    SchwartzMap.compSubConstCLM ℝ (shift (-eps k)) (f_refl i)
  have hup : ∀ k i x, up k i x = f i (x - shift (eps k)) := fun _ _ _ => rfl
  have hdn : ∀ k i x, dn k i x = f_refl i (x - shift (-eps k)) := fun _ _ _ => rfl
  have hnn : ∀ k, 0 ≤ (∑ i : Fin n, ∑ j : Fin n,
      star (c i) * c j * d0L P X (up k j - dn k i)).re := by
    intro k
    refine hrp n (up k) (dn k) c (fun i => ?_) (fun i x => ?_)
    · have hclosed : IsClosed {x : D0Pt | eps k ≤ x.2.2} :=
        isClosed_le continuous_const (by fun_prop)
      refine (closure_minimal (fun x hx => ?_) hclosed).trans
        fun x (hx : eps k ≤ x.2.2) => (heps0 k).trans_le hx
      have h1 : f i (x - shift (eps k)) ≠ 0 := hx
      have h2 : 0 ≤ (x - shift (eps k)).2.2 := hf i (subset_tsupport _ h1)
      have h3 : (x - shift (eps k)).2.2 = x.2.2 - eps k := rfl
      rw [h3] at h2
      change eps k ≤ x.2.2
      linarith
    · rw [hdn, hup, hrefl]
      congr 1
      simp [shift]
      ring
  have hlim : ∀ i j, Tendsto (fun k => d0L P X (up k j - dn k i)) atTop
      (𝓝 (d0L P X (f j - f_refl i))) := by
    intro i j
    obtain ⟨S1, hS1, hb1⟩ := d0_shift_sq (f j)
    obtain ⟨S2, hS2, hb2⟩ := d0_shift_sq (f_refl i)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ k, ‖d0L P X (up k j - dn k i) - d0L P X (f j - f_refl i)‖ ≤
        Real.sqrt (Cv * (2 * (S1 + S2) * eps k)) := by
      intro k
      have hval : ∀ x, ((up k j - dn k i) - (f j - f_refl i)) x =
          (f j (x - shift (eps k)) - f j x) -
            (f_refl i (x - shift (-eps k)) - f_refl i x) := fun x => by
        simp only [sub_apply, hup, hdn]
        ring
      have hiu : Integrable (fun x => f j (x - shift (eps k)) - f j x) volume :=
        ((f j).integrable.comp_sub_right _).sub (f j).integrable
      have hid : Integrable (fun x => f_refl i (x - shift (-eps k)) - f_refl i x) volume :=
        ((f_refl i).integrable.comp_sub_right _).sub (f_refl i).integrable
      have hzero : ∫ x, ((up k j - dn k i) - (f j - f_refl i)) x ∂volume = 0 := by
        simp_rw [hval]
        rw [integral_sub hiu hid, integral_sub ((f j).integrable.comp_sub_right _) (f j).integrable,
          integral_sub ((f_refl i).integrable.comp_sub_right _) (f_refl i).integrable,
          integral_sub_right_eq_self (fun x => f j x), integral_sub_right_eq_self
            (fun x => f_refl i x)]
        ring
      refine (d0_L_sub_le hmeas hlin hexp hvar hmean _ _ hzero).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hCv))
      have hsu : Integrable (fun x => (f j (x - shift (eps k)) - f j x) ^ 2) volume :=
        ((up k j - f j).memLp 2 volume).integrable_sq
      have hsd : Integrable (fun x => (f_refl i (x - shift (-eps k)) - f_refl i x) ^ 2) volume :=
        ((dn k i - f_refl i).memLp 2 volume).integrable_sq
      have h1 : ∫ x, (((up k j - dn k i) - (f j - f_refl i)) x) ^ 2 ∂volume ≤
          ∫ x, (2 * (f j (x - shift (eps k)) - f j x) ^ 2 +
            2 * (f_refl i (x - shift (-eps k)) - f_refl i x) ^ 2) ∂volume := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
          ((hsu.const_mul 2).add (hsd.const_mul 2)) (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hval]
        nlinarith [sq_nonneg ((f j (x - shift (eps k)) - f j x) +
          (f_refl i (x - shift (-eps k)) - f_refl i x))]
      rw [integral_add (hsu.const_mul 2) (hsd.const_mul 2), integral_const_mul,
        integral_const_mul] at h1
      have h2 := hb1 (shift (eps k))
      have h3 := hb2 (shift (-eps k))
      rw [hshift, abs_of_pos (heps0 k)] at h2
      rw [hshift, abs_neg, abs_of_pos (heps0 k)] at h3
      linarith
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    have h4 := (Real.continuous_sqrt.tendsto _).comp
      ((heps.const_mul (2 * (S1 + S2))).const_mul Cv)
    simpa [Function.comp_def] using h4
  have hsum : Tendsto (fun k => (∑ i : Fin n, ∑ j : Fin n,
      star (c i) * c j * d0L P X (up k j - dn k i)).re) atTop
      (𝓝 (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * d0L P X (f j - f_refl i)).re) :=
    (Complex.continuous_re.tendsto _).comp
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hlim i j).const_mul _)
  exact ge_of_tendsto' hsum hnn

/-! ### The time cutoff and the `L¹` seminorm bound -/

/-- The smooth even cutoff `g`: equal to `1` on `[-1/2, 1/2]` and `0` outside `(-1, 1)`. -/
private noncomputable def d0g (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * t) * Real.smoothTransition (2 + 2 * t)

private lemma d0g_contDiff : ContDiff ℝ (⊤ : ℕ∞) d0g :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma d0g_mem (t : ℝ) : 0 ≤ d0g t ∧ d0g t ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

private lemma d0g_even (t : ℝ) : d0g (-t) = d0g t := by
  unfold d0g
  rw [mul_comm]
  congr 2 <;> ring

private lemma d0g_zero (t : ℝ) (ht : 1 ≤ |t|) : d0g t = 0 := by
  unfold d0g
  rcases le_abs.1 ht with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 2 * t ≤ 0), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 + 2 * t ≤ 0), mul_zero]

private lemma d0g_one (t : ℝ) (ht : |t| ≤ 1 / 2) : d0g t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  unfold d0g
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- One Schwartz norm `q_r` controls both `sup |h|` and `∫ |h|`. -/
private lemma d0_norm_control : ∃ (r : ℕ) (A : ℝ), 0 < A ∧ ∀ h : SchwartzMap (ℝ × ℝ) ℝ,
    A * (∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1), SchwartzMap.seminorm ℝ a b h) ≤ 1 →
      (∀ y, |h y| ≤ 1) ∧ ∫ y, |h y| ∂volume ≤ 1 := by
  have := d0_haar2
  set r : ℕ := (volume : Measure (ℝ × ℝ)).integrablePower with hr
  set C : ℝ := 2 ^ r * ∫ x : ℝ × ℝ, (1 + ‖x‖) ^ (-(r : ℝ)) ∂volume with hC
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun x => by positivity)
  refine ⟨r, 1 + 2 * C, by positivity, fun h hA => ?_⟩
  set q : ℝ := ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1),
    SchwartzMap.seminorm ℝ a b h with hq
  have hle : ∀ a ∈ Finset.range (r + 1), SchwartzMap.seminorm ℝ a 0 h ≤ q := by
    intro a ha
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range (r + 1),
      SchwartzMap.seminorm ℝ a b h) (fun a _ => Finset.sum_nonneg fun b _ => apply_nonneg _ _) ha)
    exact Finset.single_le_sum (f := fun b => SchwartzMap.seminorm ℝ a b h)
      (fun b _ => apply_nonneg _ _) (Finset.mem_range.2 (Nat.succ_pos r))
  have h0 := hle 0 (Finset.mem_range.2 (Nat.succ_pos r))
  have h1 := hle r (Finset.mem_range.2 (Nat.lt_succ_self r))
  have hq0 : 0 ≤ q := (apply_nonneg _ _).trans h0
  have h2 : 0 ≤ C * q := mul_nonneg hC0 hq0
  refine ⟨fun y => ?_, ?_⟩
  · have h3 := SchwartzMap.norm_le_seminorm ℝ h y
    rw [Real.norm_eq_abs] at h3
    linarith
  · have h3 := SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ (volume : Measure (ℝ × ℝ)) h 0 0
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs, zero_add] at h3
    rw [← hr, ← hC] at h3
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h0 h1) hC0
    linarith

/-! ### Joining lemma D0 -/

/-- **Section 5, Joining Lemma D0 (Fröhlich 1974 Axioms B, C1, C2 from Theorem F Part I).**
From Part I of Theorem F (`X_bar` a.e. measurable & a.s. linear, `(2.1)`/`(2.2)`/`c_mean` on all
Schwartz tests, `1/2 < Δ < 3/4`, `H1` moment growth, and `H3` reflection positivity on `{t > 0}`),
proves Fröhlich's Axioms `B` (reflection positivity on `{t ≥ 0}`), `C1` (time-slice `L¹` two-point
bound, via `2Δ < 2`), and `C2` (exponential slab bound `E exp(±X(h ⊗ g_T)) ≤ K exp(c T)`, via
`2Δ > 1`). -/
theorem sec5_D0_froehlich_axioms_from_F_proof
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ) :
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let L : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
      fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
    let p_r : ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℝ := fun r g =>
      ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1),
        SchwartzMap.seminorm ℝ a b g
    let q_r : ℕ → SchwartzMap (ℝ × ℝ) ℝ → ℝ := fun r h =>
      ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1),
        SchwartzMap.seminorm ℝ a b h
    -- Premises from Theorem F Part I + H1 + H3 ({t > 0})
    (∀ f, AEMeasurable (X_bar f) P) →
    (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b • g) =ᵐ[P] fun ω => a * X_bar f ω + b * X_bar g ω) →
    (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
          C_proxy * I_cont (fun x => |f x|) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    (∃ (r : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      MeasureTheory.Integrable (fun ω => ∏ i : Fin n, X_bar (f i) ω) P ∧
      |∫ ω, ∏ i : Fin n, X_bar (f i) ω ∂P| ≤
        C ^ n * Real.sqrt (Nat.factorial n : ℝ) * ∏ i : Fin n, p_r r (f i)) →
    (∀ (n : ℕ) (f f_refl : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (c : Fin n → ℂ),
      (∀ i, tsupport (f i : (ℝ × ℝ × ℝ) → ℝ) ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}) →
      (∀ i x, f_refl i x = f i (refl3 x)) →
      0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * L (f j - f_refl i)).re) →
    -- Conclusion: Fröhlich Axioms B, C1, and C2
    -- (B) Reflection positivity on {t ≥ 0}
    (∀ (n : ℕ) (f f_refl : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (c : Fin n → ℂ),
      (∀ i, tsupport (f i : (ℝ × ℝ × ℝ) → ℝ) ⊆ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2}) →
      (∀ i x, f_refl i x = f i (refl3 x)) →
      0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * L (f j - f_refl i)).re) ∧
    -- (C1) Time-slice L¹ bound on the two-point function
    (∀ h₁ h₂ : SchwartzMap (ℝ × ℝ) ℝ, ∃ C : ℝ,
      ∀ α β : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α →
        ContDiff ℝ (⊤ : ℕ∞) β → HasCompactSupport β →
        ∀ F₁ F₂ : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
          (∀ x : ℝ × ℝ × ℝ, F₁ x = h₁ (x.1, x.2.1) * α x.2.2) →
          (∀ x : ℝ × ℝ × ℝ, F₂ x = h₂ (x.1, x.2.1) * β x.2.2) →
          |∫ ω, X_bar F₁ ω * X_bar F₂ ω ∂P| ≤
            C * (∫ t : ℝ, |α t| ∂MeasureTheory.volume) * (∫ t : ℝ, |β t| ∂MeasureTheory.volume)) ∧
    -- (C2) Exponential slab bound E exp(±X_bar(h ⊗ g_T)) ≤ K exp(c T)
    (∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1) ∧
      (∀ t : ℝ, g (-t) = g t) ∧
      (∀ t : ℝ, 1 ≤ |t| → g t = 0) ∧
      (∀ t : ℝ, |t| ≤ 1 / 2 → g t = 1) ∧
      ∃ (r : ℕ) (A c : ℝ), 0 < A ∧
        ∀ h : SchwartzMap (ℝ × ℝ) ℝ, A * q_r r h ≤ 1 →
          ∃ K : ℝ, ∀ T : ℝ, 0 ≤ T →
            ∀ F : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
              (∀ x : ℝ × ℝ × ℝ,
                F x = h (x.1, x.2.1) * (if |x.2.2| ≤ T then 1 else g (|x.2.2| - T))) →
              MeasureTheory.Integrable (fun ω => Real.exp (X_bar F ω)) P ∧
              MeasureTheory.Integrable (fun ω => Real.exp (-X_bar F ω)) P ∧
              (∫ ω, Real.exp (X_bar F ω) ∂P) ≤ K * Real.exp (c * T) ∧
              (∫ ω, Real.exp (-X_bar F ω) ∂P) ≤ K * Real.exp (c * T)) := by
  intro K_cont I_cont refl3 L p_r q_r hmeas hlin hpart _ hrp
  obtain ⟨C_q, _, _, _, hCq, _, _, _, hLq, _, _⟩ :=
    sec5_step2_moment_growth_and_os_linear_growth_from_F_proof Δ hΔ P X_bar hmeas hlin hpart
  obtain ⟨C_proxy, C_var, c_mean, hCp, hCv, hF⟩ := hpart
  have hexp : ∀ (f : SchwartzMap D0Pt ℝ) (a : ℝ),
      Integrable (fun ω => Real.exp (a * X_bar f ω)) P := fun f => (hF f).1
  have hlog : ∀ f : SchwartzMap D0Pt ℝ,
      Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤ C_proxy * d0I Δ f :=
    fun f => (hF f).2.1
  have hmean : ∀ f : SchwartzMap D0Pt ℝ,
      (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : D0Pt, f x ∂volume := fun f => (hF f).2.2.2
  have hΔ0 : 0 < Δ := by linarith [hΔ.1]
  have hΔ1 : Δ < 1 := by linarith [hΔ.2]
  have hN0 : 0 ≤ ∫ z, d0Near Δ z ∂volume := integral_nonneg fun _ => d0Near_nonneg _ _
  have hS0 : 0 ≤ ∫ u, d0Tail Δ u ∂volume := integral_nonneg fun _ => d0Tail_nonneg _ _
  refine ⟨fun n f f_refl c hf hrefl => d0_axiomB hmeas hlin hexp hCv (fun f => (hF f).2.2.1) hmean
    hrp n f f_refl c hf hrefl, fun h₁ h₂ => ?_, d0g, d0g_contDiff, d0g_mem, d0g_even, d0g_zero,
    d0g_one, ?_⟩
  · -- (C1): the `L²` norm of `X_bar (h ⊗ α)` is at most a constant times `∫ |α|`
    have hslice : ∀ h : SchwartzMap (ℝ × ℝ) ℝ, ∃ D : ℝ, ∀ α : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α →
        HasCompactSupport α → ∀ F : SchwartzMap D0Pt ℝ,
          (∀ x : D0Pt, F x = h (x.1, x.2.1) * α x.2.2) →
          (∫ ω, |X_bar F ω| ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤ D * ∫ t, |α t| ∂volume := by
      intro h
      set H : ℝ := ∫ y, |h y| ∂volume with hH
      set M : ℝ := SchwartzMap.seminorm ℝ 0 0 h with hM
      have hH0 : 0 ≤ H := integral_nonneg fun _ => abs_nonneg _
      have hM0 : 0 ≤ M := apply_nonneg _ _
      have hhM : ∀ y, |h y| ≤ M := fun y => SchwartzMap.norm_le_seminorm ℝ h y
      set R : ℝ := H * (H + M * ∫ z, d0Near Δ z ∂volume) with hR
      have hR0 : 0 ≤ R := by positivity
      refine ⟨C_q * H + C_q * Real.sqrt 2 * Real.sqrt R, fun α hα hαc F hFα => ?_⟩
      have hA0 : 0 ≤ ∫ t, |α t| ∂volume := integral_nonneg fun _ => abs_nonneg _
      obtain ⟨e1, e2⟩ := d0_energy_slice Δ hΔ0 hΔ1 h hhM
        (hα.continuous.integrable_of_hasCompactSupport hαc) hα.continuous.measurable F hFα
      have e3 : Real.sqrt (d0I Δ F) ≤ Real.sqrt R * ∫ t, |α t| ∂volume := by
        refine (Real.sqrt_le_sqrt (e2.trans (le_of_eq ?_))).trans (le_of_eq
          ((Real.sqrt_mul hR0 ((∫ t, |α t| ∂volume) ^ 2)).trans (by rw [Real.sqrt_sq hA0])))
        rw [hR]; ring
      have e4 := (hLq F 2 le_rfl).2
      refine e4.trans ?_
      have e5 := mul_le_mul_of_nonneg_left e1 hCq.le
      have e6 := mul_le_mul_of_nonneg_left e3 (mul_nonneg hCq.le (Real.sqrt_nonneg 2))
      calc _ ≤ C_q * (H * ∫ t, |α t| ∂volume) +
            C_q * Real.sqrt 2 * (Real.sqrt R * ∫ t, |α t| ∂volume) := add_le_add e5 e6
        _ = _ := by ring
    obtain ⟨D₁, hD₁⟩ := hslice h₁
    obtain ⟨D₂, hD₂⟩ := hslice h₂
    refine ⟨D₁ * D₂, fun α β hα hαc hβ hβc F₁ F₂ hF₁ hF₂ => ?_⟩
    refine (d0_two_point (d0_memLp hexp F₁) (d0_memLp hexp F₂) (hD₁ α hα hαc F₁ hF₁)
      (hD₂ β hβ hβc F₂ hF₂)).trans (le_of_eq (by ring))
  · -- (C2): both terms of the exponent are `O(T + 1)`, uniformly for `A * q_r r h ≤ 1`
    obtain ⟨r, A, hA, hcontrol⟩ := d0_norm_control
    set B : ℝ := (1 + 1 * ∫ z, d0Near Δ z ∂volume) * 2 + 1 * ∫ u, d0Tail Δ u ∂volume with hB
    have hB0 : 0 ≤ B := by positivity
    set S : ℝ := |c_mean| + C_proxy * B with hS
    refine ⟨r, A, 2 * S, hA, fun h hh => ⟨Real.exp (2 * S), fun T hT F hFh => ?_⟩⟩
    obtain ⟨hsup, hL1⟩ := hcontrol h hh
    have hH0 : 0 ≤ ∫ y, |h y| ∂volume := integral_nonneg fun _ => abs_nonneg _
    have hcut : ∀ t : ℝ, 0 ≤ (if |t| ≤ T then 1 else d0g (|t| - T)) ∧
        (if |t| ≤ T then 1 else d0g (|t| - T)) ≤ 1 := by
      intro t
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact d0g_mem _
    obtain ⟨e1, e2⟩ := d0_energy_slab Δ hΔ.1 hΔ1 h hsup hT F
      (fun x => by
        rw [hFh, abs_mul, abs_of_nonneg (hcut _).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hcut _).2)
      (fun x hx => by
        rw [hFh, ite_eq_right (by linarith), d0g_zero _ (by
          rw [abs_of_nonneg (by linarith)]; linarith), mul_zero])
    have hT2 : 0 ≤ 2 * T + 2 := by linarith
    have e3 : ∫ x, |F x| ∂volume ≤ 2 * T + 2 :=
      e1.trans (mul_le_of_le_one_left hT2 hL1)
    have e4 : d0I Δ F ≤ (2 * T + 2) * B := by
      refine e2.trans (mul_le_mul (mul_le_of_le_one_left hT2 hL1) ?_ (by positivity) hT2)
      rw [hB]
      gcongr
    have hexpo : ∀ G : SchwartzMap D0Pt ℝ, (∫ x, |G x| ∂volume) = ∫ x, |F x| ∂volume →
        d0I Δ G = d0I Δ F → Integrable (fun ω => Real.exp (X_bar G ω)) P ∧
          ∫ ω, Real.exp (X_bar G ω) ∂P ≤ Real.exp (2 * S) * Real.exp (2 * S * T) := by
      intro G hG1 hG2
      obtain ⟨g1, g2⟩ := d0_exp_le hexp hlog hmean G
      refine ⟨g1, g2.trans ?_⟩
      rw [← Real.exp_add, hG1, hG2]
      refine Real.exp_le_exp.2 ?_
      have g3 := mul_le_mul_of_nonneg_left e3 (abs_nonneg c_mean)
      have g4 := mul_le_mul_of_nonneg_left e4 hCp
      rw [hS]
      linarith
    obtain ⟨p1, p2⟩ := hexpo F rfl rfl
    have hneg : X_bar ((-1 : ℝ) • F) =ᵐ[P] fun ω => -X_bar F ω := by
      have h1 := hlin (-1) 0 F F
      rw [zero_smul, add_zero] at h1
      filter_upwards [h1] with ω hω
      rw [hω]; ring
    have habs : ∀ x, |((-1 : ℝ) • F) x| = |F x| := fun x => by simp
    obtain ⟨m1, m2⟩ := hexpo ((-1 : ℝ) • F) (by simp_rw [habs]) (by simp_rw [d0I, habs])
    have hneg' : (fun ω => Real.exp (X_bar ((-1 : ℝ) • F) ω)) =ᵐ[P]
        fun ω => Real.exp (-X_bar F ω) := by
      filter_upwards [hneg] with ω hω
      rw [hω]
    exact ⟨p1, m1.congr hneg', p2, (integral_congr_ae hneg').symm.trans_le m2⟩

end IsingStableParticles.Proofs
