-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Proofs.Wave4MainClosures
public import IsingStableParticles.Proofs.Wave7SamplingAndGaussianBridge
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open MeasureTheory
open scoped BigOperators

/-!
# Section 5.1 Closure: Smooth Time-Slab Partition, `#85` `L⁴` Moment Cap & Compact-Test 4-Moment Transfer

Closes Section 5.1:

1. **Concrete `C^∞` smooth time-slab partition of unity (`Clause 1`, standalone):**
 For any `t_min < t_max`, `δ > 0`, and `M = Nat.ceil ((t_max - t_min) / δ) + 1`, constructs the
 explicit `C^∞` smooth partition of unity via `Real.smoothTransition`:
 `χ a t = Real.smoothTransition ((t - t_min) / δ - (a : ℝ) + 1) - Real.smoothTransition ((t - t_min) / δ - (a : ℝ))`,
 proving:
 - `∀ n : ℕ∞, ContDiff ℝ n (χ a)` (`C^∞` smooth cutoffs),
 - `0 ≤ χ a t ≤ 1`, support inside `[t_min + (a - 1) δ, t_min + (a + 1) δ]` (width `2 δ`),
 - strict time separation of supports whenever `|(a : ℤ) - (b : ℤ)| > 2`,
 - exact telescoping partition of unity `∑ a : Fin M, χ a t = 1` on `[t_min, t_max]`,
 - count bound `(M : ℝ) * δ ≤ (t_max - t_min) + 2 * δ`.

2. **Compact-test 4-moment transfer from `L⁴` approximation (`Clause 2`, standalone):**
 On any probability space `(Ω, μ)`, if `A n` and `B` are `L⁴(μ)`-integrable random variables
 with `∫ ω, (A n ω - B ω) ^ 4 ∂μ → 0`, proves `∫ ω, (A n ω) ^ k ∂μ → ∫ ω, (B ω) ^ k ∂μ` for
 all `k = 1, 2, 3, 4` via repeated Cauchy–Schwarz.

3. **Direct Section 5.1 closure into `#98` (`Clause 3`):**
 Given a common linear field `Φ` on `(ℝ × (ℝ × ℝ) → ℝ)` realizing the first four moments of `g`,
 PROVES pointwise `∑ a, χ a p.1 * g_fn p = g_fn p` from `∑ a, χ a = 1`, defines the centered
 slab variables `Y a ω = Φ (g_slab a) ω - ∫ Φ (g_slab a) ∂μ`, DERIVES all four shifted slab-sum
 moment identities `bulk.lawMom X k (fun _ => g) = ∫ (m₁ + ∑ a, Y a) ^ k ∂μ` (`k = 1..4`) from
 linearity of `Φ`, applies `#85` (`sec5_2d_spatial_kernel_integrable_and_slab_L2j`, `j = 2`,
 `mean_sq = 0`) for the explicit `C_slab⁴ δ⁴` fourth-moment bound on every smooth slab, and
 chains into `#98` (`sec5_ordered_wick_to_non_gaussian_wightman_bridge_proof`) to discharge BOTH
 `hcompact_approx` and `hordered_wick` (and hence `gaussian_transfer` and `¬ IsGaussianWightman W`),
 keeping ordered Euclidean Wick continuation (`LIBRARY`) and `L⁴` compact approximation explicit.
-/

/-! ### Part 1: Concrete `C^∞` smooth time-slab partition of unity via `Real.smoothTransition` -/

private lemma smooth_slab_partition_properties {t_min t_max δ : ℝ} (ht : t_min < t_max) (hδ : 0 < δ) :
    let N : ℕ := Nat.ceil ((t_max - t_min) / δ)
    let M : ℕ := N + 1
    let χ : Fin M → ℝ → ℝ := fun a t =>
      Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ) + 1) -
      Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ))
    1 ≤ N ∧
    (M : ℝ) * δ ≤ (t_max - t_min) + 2 * δ ∧
    (∀ (a : Fin M) (n : ℕ∞), ContDiff ℝ n (χ a)) ∧
    (∀ a t, 0 ≤ χ a t ∧ χ a t ≤ 1) ∧
    (∀ a t, t ∉ Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ) → χ a t = 0) ∧
    (∀ a b : Fin M, (2 : ℤ) < |((a.1 : ℤ) - (b.1 : ℤ))| →
      Disjoint (Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ))
               (Set.Icc (t_min + ((b.1 : ℝ) - 1) * δ) (t_min + ((b.1 : ℝ) + 1) * δ))) ∧
    (∀ t ∈ Set.Icc t_min t_max, (∑ a : Fin M, χ a t) = 1) := by
  intro N M χ
  have hpos_div : 0 < (t_max - t_min) / δ := div_pos (by linarith) hδ
  have hN_pos : 1 ≤ N := by
    have h0 : (0 : ℕ) < N := Nat.ceil_pos.mpr hpos_div
    omega
  have hN_ge : (t_max - t_min) / δ ≤ (N : ℝ) := Nat.le_ceil _
  have hN_lt : (N : ℝ) < (t_max - t_min) / δ + 1 := Nat.ceil_lt_add_one hpos_div.le
  have hMδ : (M : ℝ) * δ ≤ (t_max - t_min) + 2 * δ := by
    have hM_cast : (M : ℝ) = (N : ℝ) + 1 := by dsimp only [M]; push_cast; ring
    rw [hM_cast]
    have hmul : (N : ℝ) * δ < ((t_max - t_min) / δ + 1) * δ :=
      mul_lt_mul_of_pos_right hN_lt hδ
    have hsimp : ((t_max - t_min) / δ + 1) * δ = (t_max - t_min) + δ := by
      field_simp [hδ.ne']
    linarith
  have hsmooth : ∀ (a : Fin M) (n : ℕ∞), ContDiff ℝ n (χ a) := by
    intro a n
    have hlin : ContDiff ℝ n (fun t : ℝ => (t - t_min) / δ) :=
      (contDiff_id.sub contDiff_const).div_const δ
    have h1 : ContDiff ℝ n (fun t : ℝ => Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ) + 1)) :=
      Real.smoothTransition.contDiff.comp ((hlin.sub contDiff_const).add contDiff_const)
    have h2 : ContDiff ℝ n (fun t : ℝ => Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ))) :=
      Real.smoothTransition.contDiff.comp (hlin.sub contDiff_const)
    exact h1.sub h2
  have hbd : ∀ a t, 0 ≤ χ a t ∧ χ a t ≤ 1 := by
    intro a t
    dsimp only [χ]
    constructor
    · have hmono := Real.smoothTransition.monotone
        (show (t - t_min) / δ - (a.1 : ℝ) ≤ (t - t_min) / δ - (a.1 : ℝ) + 1 by linarith)
      linarith
    · have hle1 := Real.smoothTransition.le_one ((t - t_min) / δ - (a.1 : ℝ) + 1)
      have hnn := Real.smoothTransition.nonneg ((t - t_min) / δ - (a.1 : ℝ))
      linarith
  have hsupp : ∀ a t,
      t ∉ Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ) → χ a t = 0 := by
    intro a t ht_out
    dsimp only [χ]
    rw [Set.mem_Icc, not_and_or] at ht_out
    rcases ht_out with hlt | hgt
    · push Not at hlt
      have hu1 : (t - t_min) / δ - (a.1 : ℝ) + 1 ≤ 0 := by
        have h1 : (t - t_min) / δ ≤ (a.1 : ℝ) - 1 :=
          (div_le_iff₀ hδ).mpr (by linarith)
        linarith
      have hu0 : (t - t_min) / δ - (a.1 : ℝ) ≤ 0 := by linarith
      rw [Real.smoothTransition.zero_of_nonpos hu1, Real.smoothTransition.zero_of_nonpos hu0,
          sub_self]
    · push Not at hgt
      have hu0 : 1 ≤ (t - t_min) / δ - (a.1 : ℝ) := by
        have h1 : (a.1 : ℝ) + 1 ≤ (t - t_min) / δ :=
          (le_div_iff₀ hδ).mpr (by linarith)
        linarith
      have hu1 : 1 ≤ (t - t_min) / δ - (a.1 : ℝ) + 1 := by linarith
      rw [Real.smoothTransition.one_of_one_le hu1, Real.smoothTransition.one_of_one_le hu0,
          sub_self]
  have hdisj : ∀ a b : Fin M, (2 : ℤ) < |((a.1 : ℤ) - (b.1 : ℤ))| →
      Disjoint (Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ))
               (Set.Icc (t_min + ((b.1 : ℝ) - 1) * δ) (t_min + ((b.1 : ℝ) + 1) * δ)) := by
    intro a b hsep
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hcases : (a.1 : ℤ) - (b.1 : ℤ) > 2 ∨ (b.1 : ℤ) - (a.1 : ℤ) > 2 := by
      rcases le_or_gt 0 ((a.1 : ℤ) - (b.1 : ℤ)) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hsep; exact Or.inl hsep
      · rw [abs_of_neg hneg] at hsep; exact Or.inr (by linarith)
    rcases hcases with hgt | hgt
    · have hreal : ((b.1 : ℝ) + 1) < ((a.1 : ℝ) - 1) := by
        have : (b.1 : ℝ) + 2 < (a.1 : ℝ) := by exact_mod_cast (by omega : b.1 + 2 < a.1)
        linarith
      have : t_min + ((b.1 : ℝ) + 1) * δ < t_min + ((a.1 : ℝ) - 1) * δ := by
        linarith [mul_lt_mul_of_pos_right hreal hδ]
      linarith [hxa.1, hxb.2]
    · have hreal : ((a.1 : ℝ) + 1) < ((b.1 : ℝ) - 1) := by
        have : (a.1 : ℝ) + 2 < (b.1 : ℝ) := by exact_mod_cast (by omega : a.1 + 2 < b.1)
        linarith
      have : t_min + ((a.1 : ℝ) + 1) * δ < t_min + ((b.1 : ℝ) - 1) * δ := by
        linarith [mul_lt_mul_of_pos_right hreal hδ]
      linarith [hxb.1, hxa.2]
  have hsum : ∀ t ∈ Set.Icc t_min t_max, (∑ a : Fin M, χ a t) = 1 := by
    intro t ht_mem
    let u : ℝ := (t - t_min) / δ
    let F : ℕ → ℝ := fun k => Real.smoothTransition (u - (k : ℝ) + 1)
    have hterm : ∀ a : Fin M, χ a t = F a.1 - F (a.1 + 1) := by
      intro a
      dsimp only [χ, F, u]
      congr 2
      push_cast
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => F k - F (k + 1)) M]
    rw [Finset.sum_range_sub' F M]
    dsimp only [F, M, u]
    have hu_nn : 0 ≤ (t - t_min) / δ := div_nonneg (by linarith [ht_mem.1]) hδ.le
    have hu_le : (t - t_min) / δ ≤ (N : ℝ) :=
      le_trans (div_le_div_of_nonneg_right (by linarith [ht_mem.2]) hδ.le) hN_ge
    have h0 : 1 ≤ (t - t_min) / δ - (0 : ℕ) + 1 := by simp; linarith
    have hM_le : (t - t_min) / δ - ((N + 1 : ℕ) : ℝ) + 1 ≤ 0 := by push_cast; linarith
    rw [Real.smoothTransition.one_of_one_le h0, Real.smoothTransition.zero_of_nonpos hM_le,
        sub_zero]
  exact ⟨hN_pos, hMδ, hsmooth, hbd, hsupp, hdisj, hsum⟩

/-! ### Part 2: Compact-test 4-moment transfer from `L⁴` approximation via Cauchy–Schwarz -/

private lemma integral_abs_mul_le_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {u v : Ω → ℝ}
    (hu_meas : AEStronglyMeasurable u μ) (hv_meas : AEStronglyMeasurable v μ)
    (hu2 : Integrable (fun ω => (u ω) ^ 2) μ) (hv2 : Integrable (fun ω => (v ω) ^ 2) μ) :
    Integrable (fun ω => u ω * v ω) μ ∧
    |∫ ω, u ω * v ω ∂μ| ≤ Real.sqrt (∫ ω, (u ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (v ω) ^ 2 ∂μ) := by
  have huv_int : Integrable (fun ω => u ω * v ω) μ := by
    have hdom : Integrable (fun ω => (1 / 2 : ℝ) * ((u ω) ^ 2 + (v ω) ^ 2)) μ :=
      (hu2.add hv2).const_mul (1 / 2 : ℝ)
    refine hdom.mono' (hu_meas.mul hv_meas) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    have hsq : 0 ≤ (|u ω| - |v ω|) ^ 2 := sq_nonneg _
    have habs : |u ω * v ω| = |u ω| * |v ω| := abs_mul _ _
    rw [habs]
    have h1 : |u ω| ^ 2 = (u ω) ^ 2 := sq_abs _
    have h2 : |v ω| ^ 2 = (v ω) ^ 2 := sq_abs _
    nlinarith
  refine ⟨huv_int, ?_⟩
  let A := ∫ ω, (u ω) ^ 2 ∂μ
  let B := ∫ ω, (v ω) ^ 2 ∂μ
  let C := ∫ ω, u ω * v ω ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun ω => sq_nonneg (u ω)
  have hB_nn : 0 ≤ B := integral_nonneg fun ω => sq_nonneg (v ω)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * C + B := by
    intro t
    have hnn : 0 ≤ ∫ ω, (t * u ω + v ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have hexp : (fun ω => (t * u ω + v ω) ^ 2) =
        fun ω => (t ^ 2 * (u ω) ^ 2 + (2 * t) * (u ω * v ω)) + (v ω) ^ 2 := by
      funext ω; ring
    have hi1 : Integrable (fun ω => t ^ 2 * (u ω) ^ 2) μ := hu2.const_mul (t ^ 2)
    have hi2 : Integrable (fun ω => (2 * t) * (u ω * v ω)) μ := huv_int.const_mul (2 * t)
    have hi12 : Integrable (fun ω => t ^ 2 * (u ω) ^ 2 + (2 * t) * (u ω * v ω)) μ := hi1.add hi2
    rw [hexp, integral_add hi12 hv2, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hdisc : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hC0 : C = 0 := by
        by_contra hne
        have h1 := hquad (-(B + 1) / (2 * C))
        rw [hA0, mul_zero, zero_add] at h1
        have hsimp : 2 * (-(B + 1) / (2 * C)) * C = -(B + 1) := by field_simp [hne]
        linarith
      rw [hC0, hA0]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have h1 := hquad (-C / A)
      have hsimp : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp [hA_pos.ne']; ring
      rw [hsimp] at h1
      have hnum : 0 ≤ A * B - C ^ 2 := (div_nonneg_iff.mp h1).resolve_right
        (fun h => not_lt.mpr h.2 hA_pos) |>.1
      linarith
  have hsq_rhs : (Real.sqrt A * Real.sqrt B) ^ 2 = A * B := by
    rw [mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
  have hrhs_nn : 0 ≤ Real.sqrt A * Real.sqrt B := by positivity
  have habs_sq : |C| ^ 2 ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := by
    rw [sq_abs, hsq_rhs]; exact hdisc
  nlinarith [abs_nonneg C]

private lemma integrable_lower_of_pow_four {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hμ : μ Set.univ = 1) {X : Ω → ℝ}
    (hXm : AEStronglyMeasurable X μ) (hX4 : Integrable (fun ω => (X ω) ^ 4) μ) :
    Integrable X μ ∧ Integrable (fun ω => (X ω) ^ 2) μ ∧ Integrable (fun ω => (X ω) ^ 3) μ := by
  have : IsProbabilityMeasure μ := ⟨hμ⟩
  have hdom : Integrable (fun ω => (1 : ℝ) + (X ω) ^ 4) μ := (integrable_const (1 : ℝ)).add hX4
  have hle : ∀ x : ℝ, |x| ≤ 1 + x ^ 4 ∧ x ^ 2 ≤ 1 + x ^ 4 ∧ |x ^ 3| ≤ 1 + x ^ 4 := by
    intro x
    have hx2 : x ^ 2 ≤ 1 + x ^ 4 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
    have hx1 : |x| ≤ 1 + x ^ 4 := by
      have h := sq_nonneg (|x| - 1)
      have : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith
    have hx3 : |x ^ 3| ≤ 1 + x ^ 4 := by
      rw [abs_pow]
      by_cases h1 : |x| ≤ 1
      · have h3 : |x| ^ 3 ≤ 1 := by
          calc |x| ^ 3 = |x| * |x| * |x| := by ring
            _ ≤ 1 * 1 * 1 := by nlinarith [abs_nonneg x]
            _ = 1 := by norm_num
        linarith [pow_nonneg (sq_nonneg x) 2]
      · push Not at h1
        have h4 : |x| ^ 3 ≤ |x| ^ 4 := by
          have : |x| ^ 3 * 1 ≤ |x| ^ 3 * |x| :=
            mul_le_mul_of_nonneg_left h1.le (pow_nonneg (abs_nonneg x) 3)
          linarith [show |x| ^ 3 * |x| = |x| ^ 4 by ring]
        have hsq4 : |x| ^ 4 = x ^ 4 := by
          calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
            _ = (x ^ 2) ^ 2 := by rw [sq_abs]
            _ = x ^ 4 := by ring
        linarith
    exact ⟨hx1, hx2, hx3⟩
  refine ⟨hdom.mono' hXm (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]; exact (hle (X ω)).1),
          hdom.mono' (hXm.pow 2) (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (hle (X ω)).2.1),
          hdom.mono' (hXm.pow 3) (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]; exact (hle (X ω)).2.2)⟩

private lemma l4_tendsto_implies_four_moments_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (hμ : μ Set.univ = 1)
    (A : ℕ → Ω → ℝ) (B : Ω → ℝ)
    (hA_meas : ∀ n, AEStronglyMeasurable (A n) μ)
    (hB_meas : AEStronglyMeasurable B μ)
    (hA_int4 : ∀ n, Integrable (fun ω => (A n ω) ^ 4) μ)
    (hB_int4 : Integrable (fun ω => (B ω) ^ 4) μ)
    (hL4_diff : Filter.Tendsto (fun n => ∫ ω, (A n ω - B ω) ^ 4 ∂μ) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ∫ ω, A n ω ∂μ) Filter.atTop (nhds (∫ ω, B ω ∂μ)) ∧
    Filter.Tendsto (fun n => ∫ ω, (A n ω) ^ 2 ∂μ) Filter.atTop (nhds (∫ ω, (B ω) ^ 2 ∂μ)) ∧
    Filter.Tendsto (fun n => ∫ ω, (A n ω) ^ 3 ∂μ) Filter.atTop (nhds (∫ ω, (B ω) ^ 3 ∂μ)) ∧
    Filter.Tendsto (fun n => ∫ ω, (A n ω) ^ 4 ∂μ) Filter.atTop (nhds (∫ ω, (B ω) ^ 4 ∂μ)) := by
  have : IsProbabilityMeasure μ := ⟨hμ⟩
  have h1_val : (∫ _ : Ω, (1 : ℝ) ^ 2 ∂μ) = 1 := by simp [integral_const]
  obtain ⟨hB1, hB2, hB3⟩ := integrable_lower_of_pow_four μ hμ hB_meas hB_int4
  let D : ℕ → Ω → ℝ := fun n ω => A n ω - B ω
  have hD_meas : ∀ n, AEStronglyMeasurable (D n) μ := fun n => (hA_meas n).sub hB_meas
  have hD_int4 : ∀ n, Integrable (fun ω => (D n ω) ^ 4) μ := fun n => by
    have hdom : Integrable (fun ω => 8 * ((A n ω) ^ 4 + (B ω) ^ 4)) μ :=
      ((hA_int4 n).add hB_int4).const_mul 8
    refine hdom.mono' ((hD_meas n).pow 4) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (D n ω) ^ 4)]
    have h1 : (A n ω - B ω) ^ 2 ≤ 2 * ((A n ω) ^ 2 + (B ω) ^ 2) := by
      nlinarith [sq_nonneg (A n ω + B ω)]
    have h2 : ((A n ω) ^ 2 + (B ω) ^ 2) ^ 2 ≤ 2 * ((A n ω) ^ 4 + (B ω) ^ 4) := by
      nlinarith [sq_nonneg ((A n ω) ^ 2 - (B ω) ^ 2)]
    have h3 : (D n ω) ^ 4 = ((A n ω - B ω) ^ 2) ^ 2 := by dsimp only [D]; ring
    rw [h3]
    nlinarith [sq_nonneg (A n ω - B ω)]
  have hD_lower : ∀ n, Integrable (D n) μ ∧ Integrable (fun ω => (D n ω) ^ 2) μ ∧
      Integrable (fun ω => (D n ω) ^ 3) μ :=
    fun n => integrable_lower_of_pow_four μ hμ (hD_meas n) (hD_int4 n)
  let I4 : ℕ → ℝ := fun n => ∫ ω, (D n ω) ^ 4 ∂μ
  let B4 : ℝ := ∫ ω, (B ω) ^ 4 ∂μ
  have h1_sq_int : Integrable (fun _ : Ω => (1 : ℝ) ^ 2) μ := integrable_const _
  have hD2_meas : ∀ n, AEStronglyMeasurable (fun ω => (D n ω) ^ 2) μ := fun n => (hD_meas n).pow 2
  have hB2_meas : AEStronglyMeasurable (fun ω => (B ω) ^ 2) μ := hB_meas.pow 2
  have hDB_meas : ∀ n, AEStronglyMeasurable (fun ω => D n ω * B ω) μ :=
    fun n => (hD_meas n).mul hB_meas
  have hD_sq2 : ∀ n, Integrable (fun ω => ((D n ω) ^ 2) ^ 2) μ := fun n => by
    have hfun : (fun ω => ((D n ω) ^ 2) ^ 2) = fun ω => (D n ω) ^ 4 := by funext ω; ring
    rw [hfun]; exact hD_int4 n
  have hB_sq2 : Integrable (fun ω => ((B ω) ^ 2) ^ 2) μ := by
    have hfun : (fun ω => ((B ω) ^ 2) ^ 2) = fun ω => (B ω) ^ 4 := by funext ω; ring
    rw [hfun]; exact hB_int4
  have hD2_le : ∀ n, (∫ ω, (D n ω) ^ 2 ∂μ) ≤ Real.sqrt (I4 n) := fun n => by
    have hcs := (integral_abs_mul_le_sqrt_sq μ (hD2_meas n) aestronglyMeasurable_const
      (hD_sq2 n) h1_sq_int).2
    have hsq1 : (fun ω => (D n ω) ^ 2 * (1 : ℝ)) = fun ω => (D n ω) ^ 2 := by funext ω; ring
    have hsq4 : (fun ω => ((D n ω) ^ 2) ^ 2) = fun ω => (D n ω) ^ 4 := by funext ω; ring
    rw [hsq1, hsq4, h1_val, Real.sqrt_one, mul_one,
        abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)] at hcs
    exact hcs
  have hD2_tendsto : Filter.Tendsto (fun n => ∫ ω, (D n ω) ^ 2 ∂μ) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) hD2_le ?_
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hL4_diff
    rwa [Real.sqrt_zero] at h0
  have htendsto_of_abs_le : ∀ (u g : ℕ → ℝ), (∀ n, |u n| ≤ g n) →
      Filter.Tendsto g Filter.atTop (nhds 0) → Filter.Tendsto u Filter.atTop (nhds 0) :=
    fun u g hle hg => squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hle n) hg
  have hD1_tendsto : Filter.Tendsto (fun n => ∫ ω, D n ω ∂μ) Filter.atTop (nhds 0) := by
    refine htendsto_of_abs_le _ (fun n => Real.sqrt (∫ ω, (D n ω) ^ 2 ∂μ)) (fun n => ?_) ?_
    · have hcs := (integral_abs_mul_le_sqrt_sq μ (hD_meas n) aestronglyMeasurable_const
        (hD_lower n).2.1 h1_sq_int).2
      simpa [h1_val] using hcs
    · have h0 := (Real.continuous_sqrt.tendsto 0).comp hD2_tendsto
      rwa [Real.sqrt_zero] at h0
  have hDB_int : ∀ n, Integrable (fun ω => D n ω * B ω) μ := fun n =>
    (integral_abs_mul_le_sqrt_sq μ (hD_meas n) hB_meas (hD_lower n).2.1 hB2).1
  have hDB_tendsto : Filter.Tendsto (fun n => ∫ ω, D n ω * B ω ∂μ) Filter.atTop (nhds 0) := by
    refine htendsto_of_abs_le _
      (fun n => Real.sqrt (∫ ω, (D n ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (B ω) ^ 2 ∂μ))
      (fun n => (integral_abs_mul_le_sqrt_sq μ (hD_meas n) hB_meas (hD_lower n).2.1 hB2).2) ?_
    have h0 := ((Real.continuous_sqrt.tendsto 0).comp hD2_tendsto).mul_const
      (Real.sqrt (∫ ω, (B ω) ^ 2 ∂μ))
    simpa [Real.sqrt_zero] using h0
  have hD3_tendsto : Filter.Tendsto (fun n => ∫ ω, (D n ω) ^ 3 ∂μ) Filter.atTop (nhds 0) := by
    refine htendsto_of_abs_le _
      (fun n => Real.sqrt (∫ ω, (D n ω) ^ 2 ∂μ) * Real.sqrt (I4 n)) (fun n => ?_) ?_
    · have hcs := (integral_abs_mul_le_sqrt_sq μ (hD_meas n) (hD2_meas n)
        (hD_lower n).2.1 (hD_sq2 n)).2
      have hf1 : (fun ω => D n ω * (D n ω) ^ 2) = fun ω => (D n ω) ^ 3 := by funext ω; ring
      have hf2 : (fun ω => ((D n ω) ^ 2) ^ 2) = fun ω => (D n ω) ^ 4 := by funext ω; ring
      rw [hf1, hf2] at hcs; exact hcs
    · have h0 := ((Real.continuous_sqrt.tendsto 0).comp hD2_tendsto).mul
        ((Real.continuous_sqrt.tendsto 0).comp hL4_diff)
      simpa [Real.sqrt_zero] using h0
  have hD2B_int : ∀ n, Integrable (fun ω => (D n ω) ^ 2 * B ω) μ := fun n =>
    (integral_abs_mul_le_sqrt_sq μ (hD2_meas n) hB_meas (hD_sq2 n) hB2).1
  have hD2B_tendsto : Filter.Tendsto (fun n => ∫ ω, (D n ω) ^ 2 * B ω ∂μ) Filter.atTop (nhds 0) := by
    refine htendsto_of_abs_le _
      (fun n => Real.sqrt (I4 n) * Real.sqrt (∫ ω, (B ω) ^ 2 ∂μ)) (fun n => ?_) ?_
    · have hcs := (integral_abs_mul_le_sqrt_sq μ (hD2_meas n) hB_meas (hD_sq2 n) hB2).2
      have hf : (fun ω => ((D n ω) ^ 2) ^ 2) = fun ω => (D n ω) ^ 4 := by funext ω; ring
      rw [hf] at hcs; exact hcs
    · have h0 := ((Real.continuous_sqrt.tendsto 0).comp hL4_diff).mul_const
        (Real.sqrt (∫ ω, (B ω) ^ 2 ∂μ))
      simpa [Real.sqrt_zero] using h0
  have hDB2_int : ∀ n, Integrable (fun ω => D n ω * (B ω) ^ 2) μ := fun n =>
    (integral_abs_mul_le_sqrt_sq μ (hD_meas n) hB2_meas (hD_lower n).2.1 hB_sq2).1
  have hDB2_tendsto : Filter.Tendsto (fun n => ∫ ω, D n ω * (B ω) ^ 2 ∂μ) Filter.atTop (nhds 0) := by
    refine htendsto_of_abs_le _
      (fun n => Real.sqrt (∫ ω, (D n ω) ^ 2 ∂μ) * Real.sqrt B4) (fun n => ?_) ?_
    · have hcs := (integral_abs_mul_le_sqrt_sq μ (hD_meas n) hB2_meas
        (hD_lower n).2.1 hB_sq2).2
      have hf : (fun ω => ((B ω) ^ 2) ^ 2) = fun ω => (B ω) ^ 4 := by funext ω; ring
      rw [hf] at hcs; exact hcs
    · have h0 := ((Real.continuous_sqrt.tendsto 0).comp hD2_tendsto).mul_const (Real.sqrt B4)
      simpa [Real.sqrt_zero] using h0
  have hD2B2_int : ∀ n, Integrable (fun ω => (D n ω) ^ 2 * (B ω) ^ 2) μ := fun n =>
    (integral_abs_mul_le_sqrt_sq μ (hD2_meas n) hB2_meas (hD_sq2 n) hB_sq2).1
  have hDB_sq2 : ∀ n, Integrable (fun ω => (D n ω * B ω) ^ 2) μ := fun n => by
    have hfun : (fun ω => (D n ω * B ω) ^ 2) = fun ω => (D n ω) ^ 2 * (B ω) ^ 2 := by
      funext ω; ring
    rw [hfun]; exact hD2B2_int n
  have hD2B2_tendsto :
      Filter.Tendsto (fun n => ∫ ω, (D n ω) ^ 2 * (B ω) ^ 2 ∂μ) Filter.atTop (nhds 0) := by
    refine htendsto_of_abs_le _ (fun n => Real.sqrt (I4 n) * Real.sqrt B4) (fun n => ?_) ?_
    · have hcs := (integral_abs_mul_le_sqrt_sq μ (hD2_meas n) hB2_meas
        (hD_sq2 n) hB_sq2).2
      have hf1 : (fun ω => ((D n ω) ^ 2) ^ 2) = fun ω => (D n ω) ^ 4 := by funext ω; ring
      have hf2 : (fun ω => ((B ω) ^ 2) ^ 2) = fun ω => (B ω) ^ 4 := by funext ω; ring
      rw [hf1, hf2] at hcs; exact hcs
    · have h0 := ((Real.continuous_sqrt.tendsto 0).comp hL4_diff).mul_const (Real.sqrt B4)
      simpa [Real.sqrt_zero] using h0
  have hD3B_int : ∀ n, Integrable (fun ω => (D n ω) ^ 3 * B ω) μ := fun n => by
    have hcs := (integral_abs_mul_le_sqrt_sq μ (hD2_meas n) (hDB_meas n)
      (hD_sq2 n) (hDB_sq2 n)).1
    have hfun : (fun ω => (D n ω) ^ 2 * (D n ω * B ω)) = fun ω => (D n ω) ^ 3 * B ω := by
      funext ω; ring
    rwa [hfun] at hcs
  have hD3B_tendsto : Filter.Tendsto (fun n => ∫ ω, (D n ω) ^ 3 * B ω ∂μ) Filter.atTop (nhds 0) := by
    refine htendsto_of_abs_le _
      (fun n => Real.sqrt (I4 n) * Real.sqrt (∫ ω, (D n ω) ^ 2 * (B ω) ^ 2 ∂μ)) (fun n => ?_) ?_
    · have hcs := (integral_abs_mul_le_sqrt_sq μ (hD2_meas n) (hDB_meas n)
        (hD_sq2 n) (hDB_sq2 n)).2
      have hf1 : (fun ω => (D n ω) ^ 2 * (D n ω * B ω)) = fun ω => (D n ω) ^ 3 * B ω := by
        funext ω; ring
      have hf2 : (fun ω => ((D n ω) ^ 2) ^ 2) = fun ω => (D n ω) ^ 4 := by funext ω; ring
      have hf3 : (fun ω => (D n ω * B ω) ^ 2) = fun ω => (D n ω) ^ 2 * (B ω) ^ 2 := by
        funext ω; ring
      rw [hf1, hf2, hf3] at hcs; exact hcs
    · have h0 := ((Real.continuous_sqrt.tendsto 0).comp hL4_diff).mul
        ((Real.continuous_sqrt.tendsto 0).comp hD2B2_tendsto)
      simpa [Real.sqrt_zero] using h0
  have hDB3_int : ∀ n, Integrable (fun ω => D n ω * (B ω) ^ 3) μ := fun n => by
    have hcs := (integral_abs_mul_le_sqrt_sq μ (hDB_meas n) hB2_meas
      (hDB_sq2 n) hB_sq2).1
    have hfun : (fun ω => (D n ω * B ω) * (B ω) ^ 2) = fun ω => D n ω * (B ω) ^ 3 := by
      funext ω; ring
    rwa [hfun] at hcs
  have hDB3_tendsto : Filter.Tendsto (fun n => ∫ ω, D n ω * (B ω) ^ 3 ∂μ) Filter.atTop (nhds 0) := by
    refine htendsto_of_abs_le _
      (fun n => Real.sqrt (∫ ω, (D n ω) ^ 2 * (B ω) ^ 2 ∂μ) * Real.sqrt B4) (fun n => ?_) ?_
    · have hcs := (integral_abs_mul_le_sqrt_sq μ (hDB_meas n) hB2_meas
        (hDB_sq2 n) hB_sq2).2
      have hf1 : (fun ω => (D n ω * B ω) * (B ω) ^ 2) = fun ω => D n ω * (B ω) ^ 3 := by
        funext ω; ring
      have hf2 : (fun ω => (D n ω * B ω) ^ 2) = fun ω => (D n ω) ^ 2 * (B ω) ^ 2 := by
        funext ω; ring
      have hf3 : (fun ω => ((B ω) ^ 2) ^ 2) = fun ω => (B ω) ^ 4 := by funext ω; ring
      rw [hf1, hf2, hf3] at hcs; exact hcs
    · have h0 := ((Real.continuous_sqrt.tendsto 0).comp hD2B2_tendsto).mul_const (Real.sqrt B4)
      simpa [Real.sqrt_zero] using h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hEq : (fun n => ∫ ω, A n ω ∂μ) = fun n => (∫ ω, B ω ∂μ) + (∫ ω, D n ω ∂μ) := by
      funext n
      have hf : A n = fun ω => B ω + D n ω := by funext ω; dsimp only [D]; ring
      rw [hf, integral_add hB1 (hD_lower n).1]
    rw [hEq]
    simpa using (tendsto_const_nhds (x := ∫ ω, B ω ∂μ)).add hD1_tendsto
  · have hEq : (fun n => ∫ ω, (A n ω) ^ 2 ∂μ) =
        fun n => ((∫ ω, (B ω) ^ 2 ∂μ) + 2 * (∫ ω, D n ω * B ω ∂μ)) + (∫ ω, (D n ω) ^ 2 ∂μ) := by
      funext n
      have hf : (fun ω => (A n ω) ^ 2) =
          fun ω => ((B ω) ^ 2 + 2 * (D n ω * B ω)) + (D n ω) ^ 2 := by
        funext ω; dsimp only [D]; ring
      have hi1 : Integrable (fun ω => 2 * (D n ω * B ω)) μ := (hDB_int n).const_mul 2
      have hi12 : Integrable (fun ω => (B ω) ^ 2 + 2 * (D n ω * B ω)) μ := hB2.add hi1
      rw [hf, integral_add hi12 (hD_lower n).2.1, integral_add hB2 hi1, integral_const_mul]
    rw [hEq]
    simpa using ((tendsto_const_nhds (x := ∫ ω, (B ω) ^ 2 ∂μ)).add
      (hDB_tendsto.const_mul 2)).add hD2_tendsto
  · have hEq : (fun n => ∫ ω, (A n ω) ^ 3 ∂μ) =
        fun n => (((∫ ω, (B ω) ^ 3 ∂μ) + 3 * (∫ ω, D n ω * (B ω) ^ 2 ∂μ)) +
          3 * (∫ ω, (D n ω) ^ 2 * B ω ∂μ)) + (∫ ω, (D n ω) ^ 3 ∂μ) := by
      funext n
      have hf : (fun ω => (A n ω) ^ 3) =
          fun ω => (((B ω) ^ 3 + 3 * (D n ω * (B ω) ^ 2)) + 3 * ((D n ω) ^ 2 * B ω)) +
            (D n ω) ^ 3 := by
        funext ω; dsimp only [D]; ring
      have hi1 : Integrable (fun ω => 3 * (D n ω * (B ω) ^ 2)) μ := (hDB2_int n).const_mul 3
      have hi2 : Integrable (fun ω => 3 * ((D n ω) ^ 2 * B ω)) μ := (hD2B_int n).const_mul 3
      have hi12 : Integrable (fun ω => (B ω) ^ 3 + 3 * (D n ω * (B ω) ^ 2)) μ := hB3.add hi1
      have hi123 : Integrable
          (fun ω => ((B ω) ^ 3 + 3 * (D n ω * (B ω) ^ 2)) + 3 * ((D n ω) ^ 2 * B ω)) μ :=
        hi12.add hi2
      rw [hf, integral_add hi123 (hD_lower n).2.2, integral_add hi12 hi2, integral_add hB3 hi1,
          integral_const_mul, integral_const_mul]
    rw [hEq]
    simpa using (((tendsto_const_nhds (x := ∫ ω, (B ω) ^ 3 ∂μ)).add
      (hDB2_tendsto.const_mul 3)).add (hD2B_tendsto.const_mul 3)).add hD3_tendsto
  · have hEq : (fun n => ∫ ω, (A n ω) ^ 4 ∂μ) =
        fun n => ((((∫ ω, (B ω) ^ 4 ∂μ) + 4 * (∫ ω, D n ω * (B ω) ^ 3 ∂μ)) +
          6 * (∫ ω, (D n ω) ^ 2 * (B ω) ^ 2 ∂μ)) + 4 * (∫ ω, (D n ω) ^ 3 * B ω ∂μ)) +
          (∫ ω, (D n ω) ^ 4 ∂μ) := by
      funext n
      have hf : (fun ω => (A n ω) ^ 4) =
          fun ω => ((((B ω) ^ 4 + 4 * (D n ω * (B ω) ^ 3)) +
            6 * ((D n ω) ^ 2 * (B ω) ^ 2)) + 4 * ((D n ω) ^ 3 * B ω)) + (D n ω) ^ 4 := by
        funext ω; dsimp only [D]; ring
      have hi1 : Integrable (fun ω => 4 * (D n ω * (B ω) ^ 3)) μ := (hDB3_int n).const_mul 4
      have hi2 : Integrable (fun ω => 6 * ((D n ω) ^ 2 * (B ω) ^ 2)) μ := (hD2B2_int n).const_mul 6
      have hi3 : Integrable (fun ω => 4 * ((D n ω) ^ 3 * B ω)) μ := (hD3B_int n).const_mul 4
      have ha1 : Integrable (fun ω => (B ω) ^ 4 + 4 * (D n ω * (B ω) ^ 3)) μ := hB_int4.add hi1
      have ha2 : Integrable
          (fun ω => ((B ω) ^ 4 + 4 * (D n ω * (B ω) ^ 3)) +
            6 * ((D n ω) ^ 2 * (B ω) ^ 2)) μ := ha1.add hi2
      have ha3 : Integrable
          (fun ω => (((B ω) ^ 4 + 4 * (D n ω * (B ω) ^ 3)) +
            6 * ((D n ω) ^ 2 * (B ω) ^ 2)) + 4 * ((D n ω) ^ 3 * B ω)) μ := ha2.add hi3
      rw [hf, integral_add ha3 (hD_int4 n), integral_add ha2 hi3, integral_add ha1 hi2,
          integral_add hB_int4 hi1, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hEq]
    simpa using ((((tendsto_const_nhds (x := ∫ ω, (B ω) ^ 4 ∂μ)).add
      (hDB3_tendsto.const_mul 4)).add (hD2B2_tendsto.const_mul 6)).add
        (hD3B_tendsto.const_mul 4)).add hL4_diff

/-! ### Part 3: Main Section 5.1 closure theorem (`Smooth slab partition + linearity + #85 L⁴ cap + compact L⁴ transfer -> #98`) -/

/-- **Section 5.1 Closure (`sec5_slab_partition_L4_cap_and_compact_transfer_discharge`, Section 5.1):**
1. **Standalone `C^∞` smooth time-slab partition of unity (`Clause 1`):** for any `t_min < t_max`
 and `δ > 0`, constructs `M = ⌈(t_max - t_min) / δ⌉ + 1` smooth cutoffs
 `χ a t = Real.smoothTransition ((t - t_min) / δ - a + 1) - Real.smoothTransition ((t - t_min) / δ - a)`
 with `∀ n : ℕ∞, ContDiff ℝ n (χ a)`, `0 ≤ χ a t ≤ 1`, support inside
 `[t_min + (a - 1) δ, t_min + (a + 1) δ]` (width `2 δ`), strict support disjointness for
 `|a - b| > 2`, exact telescoping `∑ a, χ a t = 1` on `[t_min, t_max]`, and
 `M δ ≤ (t_max - t_min) + 2 δ`.
2. **Standalone compact-test 4-moment transfer from `L⁴` convergence (`Clause 2`):** on any
 probability space `(Ω, μ)`, `∫ (A n - B) ^ 4 ∂μ → 0` with `L⁴` integrability implies
 `∫ (A n) ^ k ∂μ → ∫ B ^ k ∂μ` for all `k = 1, 2, 3, 4`.
3. **Direct Section 5.1 closure into `#98` (`Clause 3`):** from a common linear field `Φ` realizing
 `g`'s first 4 moments, derives pointwise `∑ a, χ a p.1 * g_fn p = g_fn p`, constructs centered
 slab variables `Y a ω = Φ (g_slab a) ω - ∫ Φ (g_slab a)`, DERIVES all four shifted slab-sum
 moment identities from linearity of `Φ` (no passthrough!), applies `#85` (`j = 2, mean_sq = 0`)
 for `∫ (Y a)⁴ ≤ C_slab⁴ δ⁴`, and chains into `#98` to discharge `hcompact_approx`,
 `hordered_wick`, `gaussian_transfer`, and `¬ IsGaussianWightman W`. -/
theorem sec5_slab_partition_L4_cap_and_compact_transfer_discharge_proof
    {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    (bulk : BulkScalingSystem reg seq PhysSpace)
    (IsOSReconstructionOf : ReconstructedWightmanData bulk.Test PhysSpace → bulk.LimitLaw → Prop)
    (IsGaussianWightman : ReconstructedWightmanData bulk.Test PhysSpace → Prop)
    (IsCompactTest : bulk.Test → Prop)
    -- `L⁴` compact-test approximation on a probability realization of each limit law `X`
    (hcompact_L4 :
      ∀ (X : bulk.LimitLaw) (f : bulk.Test),
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
          (g : ℕ → bulk.Test) (A : ℕ → Ω → ℝ) (B : Ω → ℝ),
          μ Set.univ = 1 ∧
          (∀ n : ℕ, IsCompactTest (g n)) ∧
          (∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (A n) μ) ∧
          MeasureTheory.AEStronglyMeasurable B μ ∧
          (∀ n : ℕ, MeasureTheory.Integrable (fun ω => (A n ω) ^ 4) μ) ∧
          MeasureTheory.Integrable (fun ω => (B ω) ^ 4) μ ∧
          (∀ n : ℕ,
            bulk.lawMom X 1 (fun _ => g n) = ∫ ω, A n ω ∂μ ∧
            bulk.lawMom X 2 (fun _ => g n) = ∫ ω, (A n ω) ^ 2 ∂μ ∧
            bulk.lawMom X 3 (fun _ => g n) = ∫ ω, (A n ω) ^ 3 ∂μ ∧
            bulk.lawMom X 4 (fun _ => g n) = ∫ ω, (A n ω) ^ 4 ∂μ) ∧
          (bulk.lawMom X 1 (fun _ => f) = ∫ ω, B ω ∂μ ∧
           bulk.lawMom X 2 (fun _ => f) = ∫ ω, (B ω) ^ 2 ∂μ ∧
           bulk.lawMom X 3 (fun _ => f) = ∫ ω, (B ω) ^ 3 ∂μ ∧
           bulk.lawMom X 4 (fun _ => f) = ∫ ω, (B ω) ^ 4 ∂μ) ∧
          Filter.Tendsto (fun n => ∫ ω, (A n ω - B ω) ^ 4 ∂μ) Filter.atTop (nhds 0))
    -- Common linear field `Φ` + `#85` `(5.1)` kernel proxy bound + ordered Euclidean Wick (`LIBRARY`)
    (hslab_proxy_and_wick :
      ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → IsGaussianWightman W →
        ∀ g : bulk.Test, IsCompactTest g →
          ∃ (t_min t_max R Δ C_G M_g C_2 : ℝ)
            (g_fn : ℝ × (ℝ × ℝ) → ℝ)
            (G : (ℝ × (ℝ × ℝ)) → (ℝ × (ℝ × ℝ)) → ℝ)
            (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
            (Φ : (ℝ × (ℝ × ℝ) → ℝ) → Ω → ℝ),
            t_min < t_max ∧ 0 < R ∧ 0 < Δ ∧ Δ < 1 ∧ 0 ≤ C_G ∧ 0 ≤ M_g ∧ 0 ≤ C_2 ∧
            μ Set.univ = 1 ∧
            (∀ p, p ∈ Set.Icc t_min t_max ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) →
              |g_fn p| ≤ M_g) ∧
            (∀ p, p ∉ Set.Icc t_min t_max ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) →
              g_fn p = 0) ∧
            -- Common field `Φ` realizes `g`'s first 4 moments
            (bulk.lawMom X 1 (fun _ => g) = ∫ ω, Φ g_fn ω ∂μ ∧
             bulk.lawMom X 2 (fun _ => g) = ∫ ω, (Φ g_fn ω) ^ 2 ∂μ ∧
             bulk.lawMom X 3 (fun _ => g) = ∫ ω, (Φ g_fn ω) ^ 3 ∂μ ∧
             bulk.lawMom X 4 (fun _ => g) = ∫ ω, (Φ g_fn ω) ^ 4 ∂μ) ∧
            -- On each smooth slab decomposition of width `2 δ` (`0 < δ ≤ 1`):
            ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
              let N : ℕ := Nat.ceil ((t_max - t_min) / δ)
              let M : ℕ := N + 1
              let χ : Fin M → ℝ → ℝ := fun a t =>
                Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ) + 1) -
                Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ))
              let g_slab : Fin M → ℝ × (ℝ × ℝ) → ℝ := fun a p => χ a p.1 * g_fn p
              let S_a : Fin M → Set (ℝ × (ℝ × ℝ)) := fun a =>
                Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ) ×ˢ
                  (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
              let Y : Fin M → Ω → ℝ := fun a ω => Φ (g_slab a) ω - ∫ ω', Φ (g_slab a) ω' ∂μ
              -- Linearity of `Φ` on the finite smooth slab sum & slab `L⁴` integrability
              (∀ ω : Ω, Φ (fun p => ∑ a : Fin M, g_slab a p) ω = ∑ a : Fin M, Φ (g_slab a) ω) ∧
              (∀ a : Fin M, MeasureTheory.AEStronglyMeasurable (Φ (g_slab a)) μ) ∧
              (∀ a : Fin M, MeasureTheory.Integrable (fun ω => (Φ (g_slab a) ω) ^ 4) μ) ∧
              -- Kernel measurability & dominance on each smooth slab `S_a` for `#85`
              (∀ a : Fin M,
                (∀ q ∈ S_a a, MeasureTheory.AEStronglyMeasurable
                  (fun p => |g_slab a p| * |g_slab a q| * G p q)
                  (MeasureTheory.volume.restrict (S_a a))) ∧
                (∀ q ∈ S_a a, ∀ p ∈ S_a a, 0 ≤ G p q) ∧
                (∀ q ∈ S_a a, ∀ p ∈ S_a a, p.2.1 ≠ q.2.1 → p.2.2 ≠ q.2.2 →
                  G p q ≤ C_G * ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2) ^ (-Δ)) ∧
                MeasureTheory.AEStronglyMeasurable
                  (fun q => ∫ p in S_a a, |g_slab a p| * |g_slab a q| * G p q)
                  (MeasureTheory.volume.restrict (S_a a)) ∧
                -- Eq. `(5.1)` centered slab 4th-moment proxy bound on `Y a`
                (∫ ω, (Y a ω) ^ 4 ∂μ) ≤
                  C_2 * (∫ q in S_a a, ∫ p in S_a a, |g_slab a p| * |g_slab a q| * G p q) ^ 2) ∧
              -- `LIBRARY`: ordered Euclidean Wick on strictly time-separated smooth slabs (`|α u - α v| > 2`)
              (∀ α : Fin 4 → Fin M,
                (∀ u v : Fin 4, u ≠ v →
                  Disjoint (Set.Icc (t_min + (((α u).1 : ℝ) - 1) * δ)
                                    (t_min + (((α u).1 : ℝ) + 1) * δ))
                           (Set.Icc (t_min + (((α v).1 : ℝ) - 1) * δ)
                                    (t_min + (((α v).1 : ℝ) + 1) * δ))) →
                (∫ ω, Y (α 0) ω * Y (α 1) ω * Y (α 2) ω * Y (α 3) ω ∂μ) =
                  (∫ ω, Y (α 0) ω * Y (α 1) ω ∂μ) * (∫ ω, Y (α 2) ω * Y (α 3) ω ∂μ) +
                  (∫ ω, Y (α 0) ω * Y (α 2) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 3) ω ∂μ) +
                  (∫ ω, Y (α 0) ω * Y (α 3) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 2) ω ∂μ))) :
    -- Clause 1: Standalone `C^∞` smooth time-slab partition of unity
    (∀ (t_min t_max δ : ℝ), t_min < t_max → 0 < δ →
      let N : ℕ := Nat.ceil ((t_max - t_min) / δ)
      let M : ℕ := N + 1
      let χ : Fin M → ℝ → ℝ := fun a t =>
        Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ) + 1) -
        Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ))
      1 ≤ N ∧
      (M : ℝ) * δ ≤ (t_max - t_min) + 2 * δ ∧
      (∀ (a : Fin M) (n : ℕ∞), ContDiff ℝ n (χ a)) ∧
      (∀ a t, 0 ≤ χ a t ∧ χ a t ≤ 1) ∧
      (∀ a t, t ∉ Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ) →
        χ a t = 0) ∧
      (∀ a b : Fin M, (2 : ℤ) < |((a.1 : ℤ) - (b.1 : ℤ))| →
        Disjoint (Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ))
                 (Set.Icc (t_min + ((b.1 : ℝ) - 1) * δ) (t_min + ((b.1 : ℝ) + 1) * δ))) ∧
      (∀ t ∈ Set.Icc t_min t_max, (∑ a : Fin M, χ a t) = 1)) ∧
    -- Clause 2: Standalone `L⁴` compact-test 4-moment transfer
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
      μ Set.univ = 1 →
      ∀ (A : ℕ → Ω → ℝ) (B : Ω → ℝ),
        (∀ n, MeasureTheory.AEStronglyMeasurable (A n) μ) →
        MeasureTheory.AEStronglyMeasurable B μ →
        (∀ n, MeasureTheory.Integrable (fun ω => (A n ω) ^ 4) μ) →
        MeasureTheory.Integrable (fun ω => (B ω) ^ 4) μ →
        Filter.Tendsto (fun n => ∫ ω, (A n ω - B ω) ^ 4 ∂μ) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n => ∫ ω, A n ω ∂μ) Filter.atTop (nhds (∫ ω, B ω ∂μ)) ∧
        Filter.Tendsto (fun n => ∫ ω, (A n ω) ^ 2 ∂μ) Filter.atTop (nhds (∫ ω, (B ω) ^ 2 ∂μ)) ∧
        Filter.Tendsto (fun n => ∫ ω, (A n ω) ^ 3 ∂μ) Filter.atTop (nhds (∫ ω, (B ω) ^ 3 ∂μ)) ∧
        Filter.Tendsto (fun n => ∫ ω, (A n ω) ^ 4 ∂μ) Filter.atTop (nhds (∫ ω, (B ω) ^ 4 ∂μ))) ∧
    -- Clause 3A: Direct discharge of `#98`/`#103`'s `hcompact_approx`
    (∀ (X : bulk.LimitLaw) (f : bulk.Test),
      ∃ g : ℕ → bulk.Test,
        (∀ n : ℕ, IsCompactTest (g n)) ∧
        Filter.Tendsto (fun n => bulk.lawMom X 1 (fun _ => g n)) Filter.atTop
          (nhds (bulk.lawMom X 1 (fun _ => f))) ∧
        Filter.Tendsto (fun n => bulk.lawMom X 2 (fun _ => g n)) Filter.atTop
          (nhds (bulk.lawMom X 2 (fun _ => f))) ∧
        Filter.Tendsto (fun n => bulk.lawMom X 3 (fun _ => g n)) Filter.atTop
          (nhds (bulk.lawMom X 3 (fun _ => f))) ∧
        Filter.Tendsto (fun n => bulk.lawMom X 4 (fun _ => g n)) Filter.atTop
          (nhds (bulk.lawMom X 4 (fun _ => f)))) ∧
    -- Clause 3B: Direct discharge of `#98`/`#103`'s `hordered_wick` (with `hmom_eq` DERIVED from `∑ χ = 1` + linearity!)
    (∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
      IsOSReconstructionOf W X → IsGaussianWightman W →
      ∀ g : bulk.Test, IsCompactTest g →
        ∃ (r : ℕ) (C T : ℝ), 0 ≤ C ∧ 0 ≤ T ∧
          ∀ δ0 : ℝ, 0 < δ0 →
            ∃ (δ : ℝ) (M : ℕ) (Ω : Type) (_ : MeasurableSpace Ω)
              (μ : MeasureTheory.Measure Ω) (Y : Fin M → Ω → ℝ),
              0 < δ ∧ δ ≤ δ0 ∧ (M : ℝ) * δ ≤ T ∧ μ Set.univ = 1 ∧
              (∀ a : Fin M, MeasureTheory.AEStronglyMeasurable (Y a) μ) ∧
              (∀ a : Fin M, MeasureTheory.Integrable (fun ω => (Y a ω) ^ 4) μ) ∧
              (∀ a : Fin M, (∫ ω, (Y a ω) ^ 4 ∂μ) ≤ C ^ 4 * δ ^ 4) ∧
              (let m1 := bulk.lawMom X 1 (fun _ => g)
               let S : Ω → ℝ := fun ω => ∑ a : Fin M, Y a ω
               bulk.lawMom X 1 (fun _ => g) = ∫ ω, (m1 + S ω) ∂μ ∧
               bulk.lawMom X 2 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 2 ∂μ ∧
               bulk.lawMom X 3 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 3 ∂μ ∧
               bulk.lawMom X 4 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 4 ∂μ) ∧
              (∀ α : Fin 4 → Fin M,
                (∀ u v : Fin 4, u ≠ v → (r : ℤ) < |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)|) →
                (∫ ω, Y (α 0) ω * Y (α 1) ω * Y (α 2) ω * Y (α 3) ω ∂μ) =
                  (∫ ω, Y (α 0) ω * Y (α 1) ω ∂μ) * (∫ ω, Y (α 2) ω * Y (α 3) ω ∂μ) +
                  (∫ ω, Y (α 0) ω * Y (α 2) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 3) ω ∂μ) +
                  (∫ ω, Y (α 0) ω * Y (α 3) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 2) ω ∂μ))) ∧
    -- Clause 3C: Direct discharge of `gaussian_transfer` & `¬ IsGaussianWightman W` via `#98`
    ((∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → IsGaussianWightman W →
        ∀ f : bulk.Test, bulk.fourthCumulantLaw X f = 0) ∧
      (∀ (X : bulk.LimitLaw),
        (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop
          (nhds (bulk.lawCharFn X f))) →
        ∀ (W : ReconstructedWightmanData bulk.Test PhysSpace),
          IsOSReconstructionOf W X → ¬ IsGaussianWightman W)) := by
  have hcomp_out :
      ∀ (X : bulk.LimitLaw) (f : bulk.Test),
        ∃ g : ℕ → bulk.Test,
          (∀ n : ℕ, IsCompactTest (g n)) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 1 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 1 (fun _ => f))) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 2 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 2 (fun _ => f))) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 3 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 3 (fun _ => f))) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 4 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 4 (fun _ => f))) := by
    intro X f
    obtain ⟨Ω, hΩ, μ, g, A, B, hμ, hg_comp, hA_m, hB_m, hA4, hB4, hAg, hBf, hL4⟩ :=
      hcompact_L4 X f
    have ht := l4_tendsto_implies_four_moments_tendsto μ hμ A B hA_m hB_m hA4 hB4 hL4
    refine ⟨g, hg_comp, ?_, ?_, ?_, ?_⟩
    · simpa only [funext fun n => (hAg n).1, hBf.1] using ht.1
    · simpa only [funext fun n => (hAg n).2.1, hBf.2.1] using ht.2.1
    · simpa only [funext fun n => (hAg n).2.2.1, hBf.2.2.1] using ht.2.2.1
    · simpa only [funext fun n => (hAg n).2.2.2, hBf.2.2.2] using ht.2.2.2
  have hwick_out :
      ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → IsGaussianWightman W →
        ∀ g : bulk.Test, IsCompactTest g →
          ∃ (r : ℕ) (C T : ℝ), 0 ≤ C ∧ 0 ≤ T ∧
            ∀ δ0 : ℝ, 0 < δ0 →
              ∃ (δ : ℝ) (M : ℕ) (Ω : Type) (_ : MeasurableSpace Ω)
                (μ : MeasureTheory.Measure Ω) (Y : Fin M → Ω → ℝ),
                0 < δ ∧ δ ≤ δ0 ∧ (M : ℝ) * δ ≤ T ∧ μ Set.univ = 1 ∧
                (∀ a : Fin M, MeasureTheory.AEStronglyMeasurable (Y a) μ) ∧
                (∀ a : Fin M, MeasureTheory.Integrable (fun ω => (Y a ω) ^ 4) μ) ∧
                (∀ a : Fin M, (∫ ω, (Y a ω) ^ 4 ∂μ) ≤ C ^ 4 * δ ^ 4) ∧
                (let m1 := bulk.lawMom X 1 (fun _ => g)
                 let S : Ω → ℝ := fun ω => ∑ a : Fin M, Y a ω
                 bulk.lawMom X 1 (fun _ => g) = ∫ ω, (m1 + S ω) ∂μ ∧
                 bulk.lawMom X 2 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 2 ∂μ ∧
                 bulk.lawMom X 3 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 3 ∂μ ∧
                 bulk.lawMom X 4 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 4 ∂μ) ∧
                (∀ α : Fin 4 → Fin M,
                  (∀ u v : Fin 4, u ≠ v → (r : ℤ) < |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)|) →
                  (∫ ω, Y (α 0) ω * Y (α 1) ω * Y (α 2) ω * Y (α 3) ω ∂μ) =
                    (∫ ω, Y (α 0) ω * Y (α 1) ω ∂μ) * (∫ ω, Y (α 2) ω * Y (α 3) ω ∂μ) +
                    (∫ ω, Y (α 0) ω * Y (α 2) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 3) ω ∂μ) +
                    (∫ ω, Y (α 0) ω * Y (α 3) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 2) ω ∂μ)) := by
    intro X W hOS hG g hg
    obtain ⟨t_min, t_max, R, Δ, C_G, M_g, C_2, g_fn, G, Ω, hΩ, μ, Φ,
      ht, hR, hΔ0, hΔ1, hCG, hMg, hC2, hμ, hg_bd, hg_out, hmom_g, hδ_data⟩ :=
      hslab_proxy_and_wick X W hOS hG g hg
    have : IsProbabilityMeasure μ := ⟨hμ⟩
    let K_sp : ℝ := 4 * M_g ^ 2 * C_G * (4 * R ^ 2) * (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2
    have hK_nn : 0 ≤ K_sp := by
      dsimp only [K_sp]
      have h1Δ : 0 < 1 - Δ := by linarith
      have hrp : 0 ≤ (2 * R) ^ (1 - Δ) := Real.rpow_nonneg (by positivity) _
      positivity
    let C_slab : ℝ := Real.sqrt (Real.sqrt (C_2 * K_sp ^ 2))
    have hCslab_nn : 0 ≤ C_slab := Real.sqrt_nonneg _
    have hCslab_pow4 : C_slab ^ 4 = C_2 * K_sp ^ 2 := by
      dsimp only [C_slab]
      have hprod_nn : 0 ≤ C_2 * K_sp ^ 2 := by positivity
      calc (Real.sqrt (Real.sqrt (C_2 * K_sp ^ 2))) ^ 4
          = ((Real.sqrt (Real.sqrt (C_2 * K_sp ^ 2))) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (C_2 * K_sp ^ 2)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = C_2 * K_sp ^ 2 := Real.sq_sqrt hprod_nn
    refine ⟨2, C_slab, (t_max - t_min) + 2, hCslab_nn, by linarith, fun δ0 hδ0 => ?_⟩
    let δ : ℝ := min δ0 1
    have hδ_pos : 0 < δ := lt_min hδ0 zero_lt_one
    have hδ_le0 : δ ≤ δ0 := min_le_left _ _
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hpart := smooth_slab_partition_properties ht hδ_pos
    let N : ℕ := Nat.ceil ((t_max - t_min) / δ)
    let M : ℕ := N + 1
    let χ : Fin M → ℝ → ℝ := fun a t =>
      Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ) + 1) -
      Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ))
    let g_slab : Fin M → ℝ × (ℝ × ℝ) → ℝ := fun a p => χ a p.1 * g_fn p
    let Y : Fin M → Ω → ℝ := fun a ω => Φ (g_slab a) ω - ∫ ω', Φ (g_slab a) ω' ∂μ
    obtain ⟨hΦ_lin, hΦ_meas, hΦ_int4, hslab85, hwick_disj⟩ := hδ_data δ hδ_pos hδ_le1
    -- Pointwise identity `∑ a, χ a p.1 * g_fn p = g_fn p` proved directly from `∑ a, χ a = 1`
    have hsum_g : (fun p : ℝ × (ℝ × ℝ) => ∑ a : Fin M, g_slab a p) = g_fn := by
      funext p
      dsimp only [g_slab]
      rw [← Finset.sum_mul]
      by_cases hp : p ∈ Set.Icc t_min t_max ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
      · rw [hpart.2.2.2.2.2.2 p.1 hp.1, one_mul]
      · rw [hg_out p hp, mul_zero]
    -- Pointwise field decomposition `Φ g_fn ω = ∑ a, Φ (g_slab a) ω`
    have hΦ_sum : ∀ ω : Ω, Φ g_fn ω = ∑ a : Fin M, Φ (g_slab a) ω := fun ω => by
      have h := hΦ_lin ω
      rwa [hsum_g] at h
    -- Integrability of `Φ (g_slab a)` and `Y a` (including `Y a ^ 4`)
    have hΦ_int1 : ∀ a : Fin M, Integrable (Φ (g_slab a)) μ :=
      fun a => (integrable_lower_of_pow_four μ hμ (hΦ_meas a) (hΦ_int4 a)).1
    have hY_meas : ∀ a : Fin M, AEStronglyMeasurable (Y a) μ :=
      fun a => (hΦ_meas a).sub aestronglyMeasurable_const
    have hY_int4 : ∀ a : Fin M, Integrable (fun ω => (Y a ω) ^ 4) μ := fun a => by
      let c_a := ∫ ω', Φ (g_slab a) ω' ∂μ
      have hdom : Integrable (fun ω => 8 * ((Φ (g_slab a) ω) ^ 4 + c_a ^ 4)) μ :=
        ((hΦ_int4 a).add (integrable_const (c_a ^ 4))).const_mul 8
      refine hdom.mono' ((hY_meas a).pow 4) (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (Y a ω) ^ 4)]
      have h1 : (Φ (g_slab a) ω - c_a) ^ 2 ≤ 2 * ((Φ (g_slab a) ω) ^ 2 + c_a ^ 2) := by
        nlinarith [sq_nonneg (Φ (g_slab a) ω + c_a)]
      have h2 : ((Φ (g_slab a) ω) ^ 2 + c_a ^ 2) ^ 2 ≤ 2 * ((Φ (g_slab a) ω) ^ 4 + c_a ^ 4) := by
        nlinarith [sq_nonneg ((Φ (g_slab a) ω) ^ 2 - c_a ^ 2)]
      have h3 : (Y a ω) ^ 4 = ((Φ (g_slab a) ω - c_a) ^ 2) ^ 2 := by dsimp only [Y, c_a]; ring
      rw [h3]
      nlinarith [sq_nonneg (Φ (g_slab a) ω - c_a)]
    -- DERIVE `m1 + ∑ a, Y a ω = Φ g_fn ω` identically for every `ω`!
    have hm1_eq_sum : bulk.lawMom X 1 (fun _ => g) = ∑ a : Fin M, ∫ ω', Φ (g_slab a) ω' ∂μ := by
      rw [hmom_g.1]
      have hfun : Φ g_fn = fun ω => ∑ a : Fin M, Φ (g_slab a) ω := funext hΦ_sum
      rw [hfun, integral_finsetSum Finset.univ (fun a _ => hΦ_int1 a)]
    have hshift_eq : ∀ ω : Ω,
        bulk.lawMom X 1 (fun _ => g) + (∑ a : Fin M, Y a ω) = Φ g_fn ω := by
      intro ω
      rw [hm1_eq_sum]
      dsimp only [Y]
      rw [Finset.sum_sub_distrib, hΦ_sum ω]
      ring
    refine ⟨δ, M, Ω, hΩ, μ, Y, hδ_pos, hδ_le0,
      le_trans hpart.2.1 (by linarith), hμ, hY_meas, hY_int4, ?_, ?_, ?_⟩
    · -- Prove `∫ (Y a)^4 ≤ C_slab^4 * δ^4` via `#85` (`j = 2`, `mean_sq = 0`)
      intro a
      obtain ⟨hmeas_in, hG_nn, hG_dom, hmeas_out, hproxy⟩ := hslab85 a
      let a_lo : ℝ := t_min + ((a.1 : ℝ) - 1) * δ
      let a_hi : ℝ := t_min + ((a.1 : ℝ) + 1) * δ
      have ha_le : a_lo ≤ a_hi := by dsimp only [a_lo, a_hi]; linarith
      have hwid : a_hi - a_lo = 2 * δ := by dsimp only [a_lo, a_hi]; ring
      have hg_slab_bd : ∀ p ∈ Set.Icc a_lo a_hi ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R),
          |g_slab a p| ≤ M_g := by
        intro p _
        dsimp only [g_slab]
        have hχ := hpart.2.2.2.1 a p.1
        rw [abs_mul, abs_of_nonneg hχ.1]
        by_cases hp_in : p ∈ Set.Icc t_min t_max ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
        · calc χ a p.1 * |g_fn p|
              ≤ 1 * M_g := mul_le_mul hχ.2 (hg_bd p hp_in) (abs_nonneg _) zero_le_one
            _ = M_g := one_mul _
        · rw [hg_out p hp_in, abs_zero, mul_zero]; exact hMg
      have h85 := (sec5_2d_spatial_kernel_integrable_and_slab_L2j.2.2
        Δ R a_lo a_hi C_G M_g (g_slab a) G
        hΔ0 hΔ1 hR ha_le hCG hMg hg_slab_bd hmeas_in hG_nn hG_dom).2 hmeas_out
      have hbd4 := h85.2 2 C_2 0 (∫ ω, (Y a ω) ^ 4 ∂μ) hC2 le_rfl (by rw [add_zero]; exact hproxy)
      rw [hwid, add_zero] at hbd4
      have hrhs_eq :
          C_2 * (M_g ^ 2 * C_G * (2 * δ) ^ 2 * (4 * R ^ 2) *
            (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2) ^ 2 = C_slab ^ 4 * δ ^ 4 := by
        rw [hCslab_pow4]; dsimp only [K_sp]; ring
      rwa [hrhs_eq] at hbd4
    · -- All four shifted slab-sum moment identities DERIVED from `hshift_eq`!
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [hshift_eq] using hmom_g.1
      · simpa only [hshift_eq] using hmom_g.2.1
      · simpa only [hshift_eq] using hmom_g.2.2.1
      · simpa only [hshift_eq] using hmom_g.2.2.2
    · -- Ordered Wick on `|α u - α v| > 2` via `hpart.2.2.2.2.2.1`
      intro α hsep
      exact hwick_disj α fun u v huv => hpart.2.2.2.2.2.1 (α u) (α v) (hsep u v huv)
  have h98 := sec5_ordered_wick_to_non_gaussian_wightman_bridge_proof
    bulk IsOSReconstructionOf IsGaussianWightman IsCompactTest hcomp_out hwick_out
  exact ⟨fun t_min t_max δ ht hδ => smooth_slab_partition_properties ht hδ,
         fun μ hμ A B hAm hBm hA4 hB4 hL4 =>
           l4_tendsto_implies_four_moments_tendsto μ hμ A B hAm hBm hA4 hB4 hL4,
         hcomp_out, hwick_out, ⟨h98.1, h98.2.1⟩⟩

end IsingStableParticles.Proofs
