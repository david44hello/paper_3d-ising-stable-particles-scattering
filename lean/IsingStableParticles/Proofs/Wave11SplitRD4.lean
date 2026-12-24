-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
-- Imported so that the normed structure on `ℂ` elaborates along the same instance path here as in
-- `Paper/Statements.lean`, which makes the two statement types syntactically identical.
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# (Section 5), joining lemma D4: a holomorphic function with zero vertical limits

Let `h` be holomorphic on the open upper half-plane, with `h (s + ε i) → 0` as `ε → 0⁺` for every
real `s`. Then `h = 0`. No uniformity in `s` is assumed.

1. **Baire category.** The sets `{s | ∀ ε ∈ (0, 1], ‖h (s + ε i)‖ ≤ N}` are closed and cover `ℝ`.
 One of them contains an interval `[a, b]` with `a < b`.
2. **Horizontal averages.** Put `G w = ∫ s in 0..η, h (w + s)`. It is holomorphic, bounded by
 `N η` over `[a, b - η]`, and on the line of height `δ` it is at most
 `M δ = ∫ s in a..b, ‖h (s + δ i)‖`. Dominated convergence gives `M δ → 0`.
3. **Maximum principle on a square.** Take a square centred at `c` whose bottom edge has height
 `δ`. The product of `G` with its three quarter-turn rotations about `c` is at most
 `M δ * (N η) ^ 3` on the boundary, and equals `G c ^ 4` at the centre. Let `δ → 0`: `G c = 0`.
4. **Conclusion.** Differentiate `G c = 0` in `η`: `h` vanishes on a nonempty open set, hence
 everywhere by the identity principle.
-/

public section

namespace IsingStableParticles.Proofs

open Filter MeasureTheory Metric Set
open scoped Topology Interval

/-- Maximum principle on a square, applied to the product of the four quarter-turn rotations of
`gg`: a bound `aa` on the bottom edge and a bound `bb` elsewhere control the value at the centre. -/
private lemma d4_square_rotation {gg : ℂ → ℂ} {rr aa bb : ℝ} (hr : 0 < rr)
    (hg : ∀ ζ : ℂ, |ζ.re| ≤ rr → |ζ.im| ≤ rr → DifferentiableAt ℂ gg ζ)
    (hb : ∀ ζ : ℂ, |ζ.re| ≤ rr → |ζ.im| ≤ rr → ‖gg ζ‖ ≤ bb)
    (ha : ∀ ζ : ℂ, |ζ.re| ≤ rr → ζ.im = -rr → ‖gg ζ‖ ≤ aa) :
    ‖gg 0‖ ^ 4 ≤ aa * bb ^ 3 := by
  have hbb : 0 ≤ bb :=
    (norm_nonneg _).trans (hb 0 (by simpa using hr.le) (by simpa using hr.le))
  have haa : 0 ≤ aa :=
    (norm_nonneg _).trans (ha (-(rr : ℂ) * Complex.I) (by simpa using hr.le) (by simp))
  have hprod : ∀ p₁ p₂ p₃ p₄ : ℝ, 0 ≤ p₂ → 0 ≤ p₃ → 0 ≤ p₄ →
      p₁ ≤ aa → p₂ ≤ bb → p₃ ≤ bb → p₄ ≤ bb → p₁ * p₂ * (p₃ * p₄) ≤ aa * bb ^ 3 := by
    intro p₁ p₂ p₃ p₄ h₂ h₃ h₄ k₁ k₂ k₃ k₄
    calc p₁ * p₂ * (p₃ * p₄) ≤ aa * bb * (bb * bb) :=
          mul_le_mul (mul_le_mul k₁ k₂ h₂ haa) (mul_le_mul k₃ k₄ h₄ hbb)
            (mul_nonneg h₃ h₄) (mul_nonneg haa hbb)
      _ = aa * bb ^ 3 := by ring
  let sq : Set ℂ := Ioo (-rr) rr ×ℂ Ioo (-rr) rr
  let pp : ℂ → ℂ := fun ζ => gg ζ * gg (Complex.I * ζ) * (gg (-ζ) * gg (-(Complex.I * ζ)))
  have hcl : ∀ ζ ∈ closure sq, |ζ.re| ≤ rr ∧ |ζ.im| ≤ rr := by
    intro ζ hζ
    have hne : -rr ≠ rr := by linarith
    rw [Complex.closure_reProdIm, closure_Ioo hne] at hζ
    exact ⟨abs_le.2 hζ.1, abs_le.2 hζ.2⟩
  have hopen : IsOpen sq := isOpen_Ioo.reProdIm isOpen_Ioo
  have hbounded : Bornology.IsBounded sq :=
    (Metric.isBounded_Ioo (-rr) rr).reProdIm (Metric.isBounded_Ioo (-rr) rr)
  have hdiff : DifferentiableOn ℂ pp (closure sq) := by
    intro ζ hζ
    obtain ⟨hre, him⟩ := hcl ζ hζ
    have h₁ : DifferentiableAt ℂ gg ζ := hg ζ hre him
    have h₂ : DifferentiableAt ℂ (fun z : ℂ => gg (Complex.I * z)) ζ :=
      DifferentiableAt.comp (g := gg) ζ (hg _ (by simpa using him) (by simpa using hre))
        (by fun_prop)
    have h₃ : DifferentiableAt ℂ (fun z : ℂ => gg (-z)) ζ :=
      DifferentiableAt.comp (g := gg) ζ (hg _ (by simpa using hre) (by simpa using him))
        (by fun_prop)
    have h₄ : DifferentiableAt ℂ (fun z : ℂ => gg (-(Complex.I * z))) ζ :=
      DifferentiableAt.comp (g := gg) ζ (hg _ (by simpa using him) (by simpa using hre))
        (by fun_prop)
    exact ((h₁.mul h₂).mul (h₃.mul h₄)).differentiableWithinAt
  have hfrontier : ∀ ζ ∈ frontier sq, ‖pp ζ‖ ≤ aa * bb ^ 3 := by
    intro ζ hζ
    rw [hopen.frontier_eq] at hζ
    obtain ⟨hre, him⟩ := hcl ζ hζ.1
    have b₁ : ‖gg ζ‖ ≤ bb := hb ζ hre him
    have b₂ : ‖gg (Complex.I * ζ)‖ ≤ bb := hb _ (by simpa using him) (by simpa using hre)
    have b₃ : ‖gg (-ζ)‖ ≤ bb := hb _ (by simpa using hre) (by simpa using him)
    have b₄ : ‖gg (-(Complex.I * ζ))‖ ≤ bb := hb _ (by simpa using him) (by simpa using hre)
    have hnorm : ‖pp ζ‖ =
        ‖gg ζ‖ * ‖gg (Complex.I * ζ)‖ * (‖gg (-ζ)‖ * ‖gg (-(Complex.I * ζ))‖) := by
      simp only [pp, norm_mul]
    have hedge : ζ.im = -rr ∨ ζ.im = rr ∨ ζ.re = -rr ∨ ζ.re = rr := by
      by_contra hcon
      push Not at hcon
      obtain ⟨n₁, n₂, n₃, n₄⟩ := hcon
      obtain ⟨re₁, re₂⟩ := abs_le.1 hre
      obtain ⟨im₁, im₂⟩ := abs_le.1 him
      exact hζ.2 ⟨⟨lt_of_le_of_ne re₁ n₃.symm, lt_of_le_of_ne re₂ n₄⟩,
        ⟨lt_of_le_of_ne im₁ n₁.symm, lt_of_le_of_ne im₂ n₂⟩⟩
    rw [hnorm]
    rcases hedge with hh | hh | hh | hh
    · exact hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (ha ζ hre hh) b₂ b₃ b₄
    · have a₃ : ‖gg (-ζ)‖ ≤ aa := ha _ (by simpa using hre) (by simp [hh])
      calc _ = ‖gg (-ζ)‖ * ‖gg ζ‖ * (‖gg (Complex.I * ζ)‖ * ‖gg (-(Complex.I * ζ))‖) := by ring
        _ ≤ _ := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) a₃ b₁ b₂ b₄
    · have a₂ : ‖gg (Complex.I * ζ)‖ ≤ aa := ha _ (by simpa using him) (by simp [hh])
      calc _ = ‖gg (Complex.I * ζ)‖ * ‖gg ζ‖ * (‖gg (-ζ)‖ * ‖gg (-(Complex.I * ζ))‖) := by ring
        _ ≤ _ := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) a₂ b₁ b₃ b₄
    · have a₄ : ‖gg (-(Complex.I * ζ))‖ ≤ aa := ha _ (by simpa using him) (by simp [hh])
      calc _ = ‖gg (-(Complex.I * ζ))‖ * ‖gg ζ‖ * (‖gg (Complex.I * ζ)‖ * ‖gg (-ζ)‖) := by ring
        _ ≤ _ := hprod _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) a₄ b₁ b₂ b₃
  have hzero : (0 : ℂ) ∈ closure sq :=
    subset_closure ⟨⟨by simpa using hr, by simpa using hr⟩, ⟨by simpa using hr, by simpa using hr⟩⟩
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hbounded hdiff.diffContOnCl
    hfrontier hzero
  calc ‖gg 0‖ ^ 4 = ‖pp 0‖ := by
        simp only [pp, mul_zero, neg_zero, norm_mul]
        ring
    _ ≤ aa * bb ^ 3 := hmax

variable {h : ℂ → ℂ}

/-- Horizontal lines at positive height are mapped continuously. -/
private lemma d4_continuous_horizontal (hd : DifferentiableOn ℂ h {w : ℂ | 0 < w.im})
    {ww : ℂ} (hw : 0 < ww.im) : Continuous (fun ss : ℝ => h (ww + (ss : ℂ))) :=
  hd.continuousOn.comp_continuous (by fun_prop) (fun ss => by simpa using hw)

/-- Horizontal averages of a holomorphic function are holomorphic. A large disc inside the upper
half-plane contains the segment of integration, and `h` has a primitive on that disc. -/
private lemma d4_average_differentiableAt (hd : DifferentiableOn ℂ h {w : ℂ | 0 < w.im})
    {len : ℝ} (hlen : 0 < len) {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    DifferentiableAt ℂ (fun ww : ℂ => ∫ ss in (0 : ℝ)..len, h (ww + (ss : ℂ))) w₀ := by
  obtain ⟨rad, hrad⟩ : ∃ rad : ℝ, len ^ 2 + w₀.im ^ 2 < 2 * rad * w₀.im := by
    refine ⟨(len ^ 2 + w₀.im ^ 2) / (2 * w₀.im) + 1, ?_⟩
    have heq : 2 * ((len ^ 2 + w₀.im ^ 2) / (2 * w₀.im) + 1) * w₀.im =
        len ^ 2 + w₀.im ^ 2 + 2 * w₀.im := by
      field_simp
    rw [heq]
    linarith
  have hradpos : 0 < rad := by
    by_contra hcon
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hcon)) hw₀.le, sq_nonneg len, sq_nonneg w₀.im]
  let cen : ℂ := (w₀.re : ℂ) + (rad : ℂ) * Complex.I
  have hsub : ball cen rad ⊆ {w : ℂ | 0 < w.im} := by
    intro zz hz
    have h₁ : |(zz - cen).im| < rad :=
      (Complex.abs_im_le_norm _).trans_lt (by simpa [dist_eq_norm] using hz)
    have h₂ : (zz - cen).im = zz.im - rad := by simp [cen]
    rw [h₂] at h₁
    have h₃ := (abs_lt.1 h₁).1
    change 0 < zz.im
    linarith
  have hmem : ∀ ss : ℝ, 0 ≤ ss → ss ≤ len → w₀ + (ss : ℂ) ∈ ball cen rad := by
    intro ss hs₀ hs₁
    rw [mem_ball, dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hradpos.le ?_
    have hre : (w₀ + (ss : ℂ) - cen).re = ss := by simp [cen]
    have him : (w₀ + (ss : ℂ) - cen).im = w₀.im - rad := by simp [cen]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    nlinarith
  obtain ⟨prim, hprim⟩ := (hd.mono hsub).isExactOn_ball
  have hstart : w₀ ∈ ball cen rad := by simpa using hmem 0 le_rfl hlen.le
  have hstop : w₀ + (len : ℂ) ∈ ball cen rad := hmem len hlen.le le_rfl
  have hev : (fun ww : ℂ => ∫ ss in (0 : ℝ)..len, h (ww + (ss : ℂ))) =ᶠ[𝓝 w₀]
      fun ww : ℂ => prim (ww + (len : ℂ)) - prim ww := by
    have hcont : ContinuousAt (fun ww : ℂ => ww + (len : ℂ)) w₀ := by fun_prop
    filter_upwards [isOpen_ball.mem_nhds hstart, hcont (isOpen_ball.mem_nhds hstop)] with ww h₁ h₂
    have h₂' : ww + (len : ℂ) ∈ ball cen rad := h₂
    have hseg : ∀ ss ∈ uIcc (0 : ℝ) len,
        HasDerivAt (fun tt : ℝ => prim (ww + (tt : ℂ))) (h (ww + (ss : ℂ))) ss := by
      intro ss hs
      rw [uIcc_of_le hlen.le] at hs
      have hin : ww + (ss : ℂ) ∈ ball cen rad := by
        have hconv := (convex_ball cen rad) h₁ h₂' (sub_nonneg.2 ((div_le_one hlen).2 hs.2))
          (div_nonneg hs.1 hlen.le) (sub_add_cancel 1 (ss / len))
        have heq : (1 - ss / len) • ww + (ss / len) • (ww + (len : ℂ)) = ww + (ss : ℂ) := by
          have hne : (len : ℂ) ≠ 0 := by exact_mod_cast hlen.ne'
          simp only [Complex.real_smul]
          push_cast
          field_simp
          ring
        rwa [heq] at hconv
      exact ((hprim _ hin).comp_const_add ww (ss : ℂ)).comp_ofReal
    have hint : IntervalIntegrable (fun ss : ℝ => h (ww + (ss : ℂ))) volume 0 len :=
      (d4_continuous_horizontal hd (hsub h₁)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hseg hint
    simpa using hftc
  have hdiff : DifferentiableAt ℂ (fun ww : ℂ => prim (ww + (len : ℂ)) - prim ww) w₀ :=
    ((hprim _ hstop).comp_add_const w₀ (len : ℂ)).differentiableAt.sub
      (hprim _ hstart).differentiableAt
  exact hdiff.congr_of_eventuallyEq hev

/-- Baire category: the vertical bound is uniform over some nondegenerate interval. -/
private lemma d4_uniform_bound (hd : DifferentiableOn ℂ h {w : ℂ | 0 < w.im})
    (hl : ∀ s : ℝ, Tendsto (fun ε : ℝ => h ((s : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0)) :
    ∃ (aa bb top : ℝ), aa < bb ∧ ∀ ss ∈ Icc aa bb, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ‖h ((ss : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ top := by
  let lev : ℕ → Set ℝ := fun nn =>
    {ss : ℝ | ∀ ε ∈ Ioc (0 : ℝ) 1, ‖h ((ss : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ (nn : ℝ)}
  have hclosed : ∀ nn, IsClosed (lev nn) := by
    intro nn
    simp only [lev, ofPred_forall]
    refine isClosed_iInter fun ε => isClosed_iInter fun hε => ?_
    have hcont : Continuous (fun ss : ℝ => h ((ss : ℂ) + (ε : ℂ) * Complex.I)) :=
      hd.continuousOn.comp_continuous (by fun_prop) (fun ss => by simpa using hε.1)
    exact isClosed_le hcont.norm continuous_const
  have hcover : ⋃ nn, lev nn = univ := by
    refine eq_univ_of_forall fun ss => ?_
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖h ((ss : ℂ) + (ε : ℂ) * Complex.I)‖ < 1 := by
      have hnorm := (hl ss).norm
      rw [norm_zero] at hnorm
      exact hnorm.eventually_lt_const one_pos
    obtain ⟨cut, hcut, hcutbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
    have hcut' : 0 < cut := hcut
    have hcont : ContinuousOn (fun ε : ℝ => h ((ss : ℂ) + (ε : ℂ) * Complex.I))
        (Icc (cut / 2) 1) := by
      refine hd.continuousOn.comp (by fun_prop) fun ε hε => ?_
      have hpos : 0 < ε := (half_pos hcut').trans_le hε.1
      simpa using hpos
    obtain ⟨big, hbig⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    obtain ⟨nn, hnn⟩ := exists_nat_ge (max big 1)
    refine mem_iUnion.2 ⟨nn, fun ε hε => ?_⟩
    rcases lt_or_ge ε cut with hlt | hge
    · have hone : ‖h ((ss : ℂ) + (ε : ℂ) * Complex.I)‖ < 1 := hcutbound ⟨hε.1, hlt⟩
      exact hone.le.trans ((le_max_right _ _).trans hnn)
    · exact (hbig ε ⟨by linarith, hε.2⟩).trans ((le_max_left _ _).trans hnn)
  obtain ⟨nn, pt, hpt⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨rad, hrad, hball⟩ := Metric.isOpen_iff.1 isOpen_interior pt hpt
  refine ⟨pt - rad / 2, pt + rad / 2, nn, by linarith, fun ss hs => ?_⟩
  have hin : ss ∈ ball pt rad := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  exact interior_subset (hball hin)

/-- Dominated convergence on the bottom edge. -/
private lemma d4_bottom_edge_tendsto (hd : DifferentiableOn ℂ h {w : ℂ | 0 < w.im})
    (hl : ∀ s : ℝ, Tendsto (fun ε : ℝ => h ((s : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0))
    {aa bb top : ℝ} (hab : aa < bb) (hbound : ∀ ss ∈ Icc aa bb, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ‖h ((ss : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ top) :
    Tendsto (fun δ : ℝ => ∫ ss in aa..bb, ‖h ((ss : ℂ) + (δ : ℂ) * Complex.I)‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hunit : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hlim : Tendsto (fun δ : ℝ => ∫ ss in aa..bb, ‖h ((ss : ℂ) + (δ : ℂ) * Complex.I)‖)
      (𝓝[>] 0) (𝓝 (∫ _ in aa..bb, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => top)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hunit] with δ hδ
      have hcont : Continuous (fun ss : ℝ => h ((ss : ℂ) + (δ : ℂ) * Complex.I)) :=
        hd.continuousOn.comp_continuous (by fun_prop) (fun ss => by simpa using hδ.1)
      exact hcont.norm.aestronglyMeasurable
    · filter_upwards [hunit] with δ hδ
      refine Eventually.of_forall fun ss hs => ?_
      rw [uIoc_of_le hab.le] at hs
      rw [norm_norm]
      exact hbound ss ⟨hs.1.le, hs.2⟩ δ hδ
    · refine Eventually.of_forall fun ss _ => ?_
      simpa using (hl ss).norm
  simpa using hlim

/-- Horizontal averages of `h` vanish near the interval where the vertical bound is uniform. -/
private lemma d4_average_eq_zero (hd : DifferentiableOn ℂ h {w : ℂ | 0 < w.im})
    (hl : ∀ s : ℝ, Tendsto (fun ε : ℝ => h ((s : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0))
    {aa bb top : ℝ} (hab : aa < bb) (hbound : ∀ ss ∈ Icc aa bb, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ‖h ((ss : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ top)
    {cen : ℂ} {len : ℝ} (hlen : 0 < len) (him : 0 < cen.im) (him' : cen.im ≤ 1 / 2)
    (hleft : aa ≤ cen.re - cen.im) (hright : cen.re + len + cen.im ≤ bb) :
    ∫ ss in (0 : ℝ)..len, h (cen + (ss : ℂ)) = 0 := by
  let avg : ℂ → ℂ := fun ww => ∫ ss in (0 : ℝ)..len, h (ww + (ss : ℂ))
  let mass : ℝ → ℝ := fun δ => ∫ ss in aa..bb, ‖h ((ss : ℂ) + (δ : ℂ) * Complex.I)‖
  have hsplit : ∀ (ζ : ℂ) (ss : ℝ), cen + ζ + (ss : ℂ) =
      ((cen.re + ζ.re + ss : ℝ) : ℂ) + ((cen.im + ζ.im : ℝ) : ℂ) * Complex.I := by
    intro ζ ss
    apply Complex.ext <;> simp
  have hkey : ∀ δ ∈ Ioo (0 : ℝ) cen.im, ‖avg cen‖ ^ 4 ≤ mass δ * (top * len) ^ 3 := by
    intro δ hδ
    have hrot := d4_square_rotation (gg := fun ζ => avg (cen + ζ)) (rr := cen.im - δ)
      (aa := mass δ) (bb := top * len) (by linarith [hδ.2]) ?_ ?_ ?_
    · simpa using hrot
    · intro ζ _ hζ
      have hpos : 0 < (cen + ζ).im := by
        rw [Complex.add_im]
        linarith [(abs_le.1 hζ).1, hδ.1]
      exact DifferentiableAt.comp (g := avg) ζ (d4_average_differentiableAt hd hlen hpos)
        (by fun_prop)
    · intro ζ hζre hζim
      obtain ⟨re₁, re₂⟩ := abs_le.1 hζre
      obtain ⟨im₁, im₂⟩ := abs_le.1 hζim
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := len)
        (f := fun ss : ℝ => h (cen + ζ + (ss : ℂ))) (C := top) fun ss hs => by
          rw [uIoc_of_le hlen.le] at hs
          rw [hsplit]
          exact hbound _ ⟨by linarith [hs.1, hδ.1], by linarith [hs.2, hδ.1]⟩ _
            ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
      simpa [avg, abs_of_pos hlen] using hnorm
    · intro ζ hζre hζim
      obtain ⟨re₁, re₂⟩ := abs_le.1 hζre
      have hheight : cen.im + ζ.im = δ := by rw [hζim]; ring
      let line : ℝ → ℝ := fun tt => ‖h ((tt : ℂ) + (δ : ℂ) * Complex.I)‖
      have hline : Continuous line :=
        (hd.continuousOn.comp_continuous (by fun_prop) (fun ss => by simpa using hδ.1)).norm
      calc ‖avg (cen + ζ)‖ ≤ ∫ ss in (0 : ℝ)..len, ‖h (cen + ζ + (ss : ℂ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm hlen.le
        _ = ∫ ss in (0 : ℝ)..len, line (cen.re + ζ.re + ss) := by
            refine intervalIntegral.integral_congr fun ss _ => ?_
            simp only [line]
            rw [hsplit, hheight]
        _ = ∫ tt in (cen.re + ζ.re + 0)..(cen.re + ζ.re + len), line tt :=
            intervalIntegral.integral_comp_add_left line (cen.re + ζ.re)
        _ ≤ mass δ :=
            intervalIntegral.integral_mono_interval (by linarith [hδ.1]) (by linarith)
              (by linarith [hδ.1]) (Eventually.of_forall fun tt => norm_nonneg _)
              (hline.intervalIntegrable _ _)
  have hlim : Tendsto (fun δ : ℝ => mass δ * (top * len) ^ 3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (d4_bottom_edge_tendsto hd hl hab hbound).mul_const ((top * len) ^ 3)
  have hle : ‖avg cen‖ ^ 4 ≤ 0 :=
    ge_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT him) hkey)
  have hpow : ‖avg cen‖ ^ 4 = 0 := le_antisymm hle (by positivity)
  exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 hpow)

/-- `h` vanishes on the open triangle-shaped region above the interval `[aa, bb]`. -/
private lemma d4_eq_zero_near_interval (hd : DifferentiableOn ℂ h {w : ℂ | 0 < w.im})
    (hl : ∀ s : ℝ, Tendsto (fun ε : ℝ => h ((s : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0))
    {aa bb top : ℝ} (hab : aa < bb) (hbound : ∀ ss ∈ Icc aa bb, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ‖h ((ss : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ top)
    {ww : ℂ} (him : 0 < ww.im) (him' : ww.im < 1 / 2)
    (hleft : aa + ww.im < ww.re) (hright : ww.re + ww.im < bb) : h ww = 0 := by
  let cen : ℂ := ((aa + ww.im : ℝ) : ℂ) + (ww.im : ℂ) * Complex.I
  have hre : cen.re = aa + ww.im := by simp [cen]
  have hcim : cen.im = ww.im := by simp [cen]
  let len₀ : ℝ := ww.re - (aa + ww.im)
  have hlen₀ : len₀ ∈ Ioo (0 : ℝ) (bb - ww.im - (aa + ww.im)) :=
    ⟨by simp only [len₀]; linarith, by simp only [len₀]; linarith⟩
  have hcont : Continuous (fun ss : ℝ => h (cen + (ss : ℂ))) :=
    d4_continuous_horizontal hd (by rw [hcim]; exact him)
  have hderiv : HasDerivAt (fun len : ℝ => ∫ ss in (0 : ℝ)..len, h (cen + (ss : ℂ)))
      (h (cen + (len₀ : ℂ))) len₀ :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hzero : (fun len : ℝ => ∫ ss in (0 : ℝ)..len, h (cen + (ss : ℂ))) =ᶠ[𝓝 len₀]
      fun _ => (0 : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hlen₀] with len hlen
    exact d4_average_eq_zero hd hl hab hbound hlen.1 (by rw [hcim]; exact him)
      (by rw [hcim]; exact him'.le) (by rw [hre, hcim]; linarith)
      (by rw [hre, hcim]; linarith [hlen.2])
  have hval : h (cen + (len₀ : ℂ)) = 0 :=
    hderiv.unique ((hasDerivAt_const len₀ (0 : ℂ)).congr_of_eventuallyEq hzero)
  have hpoint : cen + (len₀ : ℂ) = ww := by
    apply Complex.ext <;> simp [cen, len₀]
  rwa [hpoint] at hval

/-- **Section 5, joining lemma D4.** A holomorphic function on the open upper half-plane whose
vertical limit is zero at every real point is identically zero. -/
public theorem sec5_D4_holomorphic_zero_of_vertical_limits_zero_proof
    (h : ℂ → ℂ)
    (hd : DifferentiableOn ℂ h {w : ℂ | 0 < w.im})
    (hl : ∀ s : ℝ,
      Filter.Tendsto (fun ε : ℝ => h ((s : ℂ) + (ε : ℂ) * Complex.I))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds 0)) :
    ∀ w : ℂ, 0 < w.im → h w = 0 := by
  obtain ⟨aa, bb, top, hab, hbound⟩ := d4_uniform_bound hd hl
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨height, hpos, hquarter, hwidth⟩ :
      ∃ height : ℝ, 0 < height ∧ height < 1 / 2 ∧ height < (bb - aa) / 2 := by
    refine ⟨min (1 / 4) ((bb - aa) / 4), lt_min (by norm_num) (by linarith), ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · exact (min_le_right _ _).trans_lt (by linarith)
  let base : ℂ := (((aa + bb) / 2 : ℝ) : ℂ) + (height : ℂ) * Complex.I
  have hre : base.re = (aa + bb) / 2 := by simp [base]
  have him : base.im = height := by simp [base]
  have hbase : base ∈ {w : ℂ | 0 < w.im} := by
    change 0 < base.im
    rw [him]
    exact hpos
  have hnear : h =ᶠ[𝓝 base] 0 := by
    have ev₁ : ∀ᶠ w : ℂ in 𝓝 base, 0 < w.im := hopen.mem_nhds hbase
    have ev₂ : ∀ᶠ w : ℂ in 𝓝 base, w.im < 1 / 2 :=
      (isOpen_lt Complex.continuous_im continuous_const).mem_nhds
        (by change base.im < 1 / 2; rw [him]; exact hquarter)
    have ev₃ : ∀ᶠ w : ℂ in 𝓝 base, aa + w.im < w.re :=
      (isOpen_lt (continuous_const.add Complex.continuous_im) Complex.continuous_re).mem_nhds
        (by change aa + base.im < base.re; rw [him, hre]; linarith)
    have ev₄ : ∀ᶠ w : ℂ in 𝓝 base, w.re + w.im < bb :=
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const).mem_nhds
        (by change base.re + base.im < bb; rw [him, hre]; linarith)
    filter_upwards [ev₁, ev₂, ev₃, ev₄] with w h₁ h₂ h₃ h₄
    exact d4_eq_zero_near_interval hd hl hab hbound h₁ h₂ h₃ h₄
  have hconn : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
  exact fun w hw =>
    (hd.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hbase hnear hw

end IsingStableParticles.Proofs
