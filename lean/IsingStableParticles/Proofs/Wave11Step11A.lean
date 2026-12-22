-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
-- Imported so that the normed structure on `ℂ` elaborates along the same instance path here as in
-- `Paper/Statements.lean`, which makes the two statement types syntactically identical.
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
import IsingStableParticles.Proofs.Wave9Group8PolyIBP

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Step 11A: a packet is localized on `t • velocity box`, uniformly in a parameter

Standalone Section 5.4 theorem; no new `Defs`.

1. `s11A_line_decay`: arbitrary-order decay of a one-dimensional oscillatory integral, with one
 constant for all phases and amplitudes obeying the same bounds. This is Clause 3 of
 `sec5_poly_in_t_arbitrary_order_nonstationary_ibp_proof` for the amplitude `t ^ N * g`.
2. `s11A_direction_decay`: the packet integral is sliced along one coordinate direction `E`.
 The phase is divided by `|t| + |σ|`, with `σ` the slope of the linear part along `E`.
3. `s11A_velocity_gap`: if `y` is outside `t • [lo - δ, hi + δ]`, then `|y - t v|` is at least a
 fixed multiple of `|t| + |y|` for all `v ∈ [lo, hi]`.
4. The main theorem uses 2 and 3 for the three coordinate directions.
-/

public section

namespace IsingStableParticles.Proofs

open MeasureTheory
open scoped BigOperators

/-- A finite order of smoothness is below the smooth order. -/
private lemma s11A_natCast_le (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast (le_top : ((n : ℕ) : ℕ∞) ≤ ⊤)

/-- Compact support inside `(a, b)` leaves a positive margin at both endpoints. -/
private lemma s11A_margin (g : ℝ → ℂ) (a b : ℝ) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Set.Ioo a b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℝ, (k < a + δ ∨ b - δ < k) → g k = 0 := by
  obtain ⟨δ, hδ, hth⟩ := IsCompact.exists_thickening_subset_open hc isOpen_Ioo hs
  refine ⟨δ, hδ, fun k hk => ?_⟩
  by_contra hne
  have hkt : k ∈ tsupport g := subset_tsupport g hne
  have hkI := hs hkt
  rcases hk with hk | hk
  · have hmem : a ∈ Metric.thickening δ (tsupport g) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨k, hkt, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hkI.1]
    exact lt_irrefl a (hth hmem).1
  · have hmem : b ∈ Metric.thickening δ (tsupport g) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨k, hkt, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hkI.2]
    exact lt_irrefl b (hth hmem).2

/-- One-dimensional decay of order `N`, with a constant that depends only on the bounds. -/
private lemma s11A_line_decay (a b : ℝ) (hab : a ≤ b) (N : ℕ) (c P A : ℝ) (hc : 0 < c)
    (hP : 0 ≤ P) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : ℝ → ℝ) (g : ℝ → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ Set.Ioo a b →
      (∀ x ∈ Set.Icc a b, c ≤ |deriv φ x|) →
      (∀ x ∈ Set.Icc a b, ∀ r : ℕ, 1 ≤ r → r ≤ N + 3 → |iteratedDeriv r φ x| ≤ P) →
      (∀ x ∈ Set.Icc a b, ∀ r : ℕ, r ≤ N + 2 → ‖iteratedDeriv r g x‖ ≤ A) →
      ∀ t : ℝ, 1 ≤ t →
        ‖∫ k in a..b, g k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤ C / t ^ N := by
  obtain ⟨C, hC, H⟩ :=
    sec5_poly_in_t_arbitrary_order_nonstationary_ibp_proof.2.2 a b hab N c P A hc hP hA
  refine ⟨C, hC, fun φ g hφ hg hgc hgs hlow hφb hgb t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  obtain ⟨δ, hδ, hδg⟩ := s11A_margin g a b hgc hgs
  have hmain := (H Unit (fun _ => φ)
    (fun _ j => if j = Fin.last N then g else fun _ => 0)
    (fun _ x _ => (hφ.of_le (s11A_natCast_le _)).contDiffAt)
    (fun _ x hx => hlow x hx)
    (fun _ x hx r hr1 hr2 => hφb x hx r hr1 hr2)
    (fun _ j x _ => by
      by_cases hj : j = Fin.last N
      · simp only [hj, ite_true]
        exact (hg.of_le (s11A_natCast_le _)).contDiffAt
      · simp only [hj, ite_false]
        exact contDiffAt_const)
    (fun _ j => ⟨δ, hδ, fun k hk => by
      by_cases hj : j = Fin.last N
      · simp only [hj, ite_true]
        exact hδg k hk
      · simp only [hj, ite_false]⟩)
    (fun _ j x hx r hr => by
      by_cases hj : j = Fin.last N
      · simp only [hj, ite_true]
        refine hgb x hx r (hr.trans ?_)
        have := j.2
        omega
      · simp only [hj, ite_false]
        rw [iteratedDeriv_const]
        split_ifs <;> simpa using hA) ()).1 t (by rwa [abs_of_pos ht0])
  have hsum : ∀ k : ℝ,
      (∑ j : Fin (N + 1), (t : ℂ) ^ j.1 *
        ((if j = Fin.last N then g else fun _ => 0) : ℝ → ℂ) k) = (t : ℂ) ^ N * g k := by
    intro k
    rw [Finset.sum_eq_single (Fin.last N)]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  simp only [hsum, mul_assoc ((t : ℂ) ^ N)] at hmain
  rw [intervalIntegral.integral_const_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ht0.le] at hmain
  have htN : 0 < t ^ N := pow_pos ht0 N
  rw [le_div_iff₀ htN, mul_comm]
  refine hmain.trans (div_le_self hC ?_)
  exact one_le_pow₀ ht

/-- Derivatives along a line in a direction of norm at most one. -/
private lemma s11A_norm_iteratedDeriv_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × ℝ × ℝ → F) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k0 E : ℝ × ℝ × ℝ) (hE : ‖E‖ ≤ 1)
    (n : ℕ) (u : ℝ) :
    ‖iteratedDeriv n (fun u : ℝ => f (k0 + u • E)) u‖ ≤
      ‖iteratedFDeriv ℝ n f (k0 + u • E)‖ := by
  have h1 : (fun u : ℝ => f (k0 + u • E)) =
      (fun z => f (k0 + z)) ∘ (ContinuousLinearMap.toSpanSingleton ℝ E) := by
    ext u
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z => f (k0 + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, h1,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ h2 u (i := n) (mod_cast le_top),
    iteratedFDeriv_comp_add_left, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) hE

/-- First derivative along a line. -/
private lemma s11A_hasDerivAt_line (f : ℝ × ℝ × ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (k0 E : ℝ × ℝ × ℝ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => f (k0 + u • E)) (fderiv ℝ f (k0 + u • E) E) u := by
  have h1 : HasDerivAt (fun u : ℝ => k0 + u • E) E u := by
    simpa using ((hasDerivAt_id u).smul_const E).const_add k0
  have h2 : HasFDerivAt f (fderiv ℝ f (k0 + u • E)) (k0 + u • E) :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact h2.comp_hasDerivAt u h1

/-- Outside `t • [lo - δ, hi + δ]` the phase slope is at least a multiple of `|t| + |y|`. -/
private lemma s11A_velocity_gap (lo hi δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t y : ℝ, (¬ ∃ w ∈ Set.Icc (lo - δ) (hi + δ), y = t * w) →
      ∀ v ∈ Set.Icc lo hi, c * (|t| + |y|) ≤ |y - t * v| := by
  set M : ℝ := max |lo| |hi| with hM
  have hM0 : 0 ≤ M := (abs_nonneg lo).trans (le_max_left _ _)
  have hpos : 0 < 1 + δ + M := by positivity
  refine ⟨δ / (1 + δ + M), by positivity, fun t y hout v hv => ?_⟩
  have hvM : |v| ≤ M := abs_le_max_abs_abs hv.1 hv.2
  have hgap : δ * |t| ≤ |y - t * v| := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have hw : ¬ (y / t ∈ Set.Icc (lo - δ) (hi + δ)) := fun hmem =>
        hout ⟨y / t, hmem, by field_simp⟩
      have hd : δ ≤ |y / t - v| := by
        by_contra hlt
        rw [not_le, abs_lt] at hlt
        exact hw ⟨by linarith [hv.1, hlt.1], by linarith [hv.2, hlt.2]⟩
      have hfac : y - t * v = (y / t - v) * t := by field_simp
      rw [hfac, abs_mul]
      exact mul_le_mul_of_nonneg_right hd (abs_nonneg t)
  have hy : |y| ≤ |y - t * v| + M * |t| := by
    calc |y| = |(y - t * v) + t * v| := by ring_nf
      _ ≤ |y - t * v| + |t * v| := abs_add_le _ _
      _ ≤ |y - t * v| + M * |t| := by
        rw [abs_mul, mul_comm M]
        gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hy hδ.le, mul_le_mul_of_nonneg_left hgap hM0]

/-- The packet integral decays in `|t| + |σ|`, where `σ` is the slope of the linear phase along
one direction `E`, once the total phase slope along `E` is bounded below. -/
private lemma s11A_direction_decay {S : Type} (h : S → (ℝ × ℝ × ℝ) → ℝ)
    (fh : (ℝ × ℝ × ℝ) → ℂ) (c d : ℝ × ℝ × ℝ)
    (hfh : ContDiff ℝ (⊤ : ℕ∞) fh) (hsupp : tsupport fh ⊆ Set.Icc c d)
    (hh : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (h s))
    (hbd : ∀ n : ℕ, 1 ≤ n → ∃ P : ℝ, ∀ s, ∀ k ∈ Set.Icc c d,
      ‖iteratedFDeriv ℝ n (h s) k‖ ≤ P)
    (e : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ) (he : MeasurePreserving e volume volume)
    (hec : Continuous e) (E : ℝ × ℝ × ℝ) (hE : ‖E‖ ≤ 1)
    (heE : ∀ p u, e (p, u) = e (p, 0) + u • E)
    (K : Set (ℝ × ℝ)) (hKfin : volume K < ⊤) (a b : ℝ) (hab : a ≤ b)
    (hmem : ∀ p ∈ K, ∀ u ∈ Set.Icc a b, e (p, u) ∈ Set.Icc c d)
    (hsup : ∀ p u, e (p, u) ∈ tsupport fh → p ∈ K ∧ u ∈ Set.Ioo a b)
    (N : ℕ) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : S) (t : ℝ) (ℓ : ℝ × ℝ × ℝ → ℝ) (σ : ℝ), Continuous ℓ →
      (∀ k u, ℓ (k + u • E) = ℓ k + u * σ) →
      (∀ k ∈ Set.Icc c d, c₀ * (|t| + |σ|) ≤ |t * fderiv ℝ (h s) k E - σ|) →
      ‖∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h s k - ℓ k : ℝ) : ℂ))‖ ≤
        C / (1 + |t| + |σ|) ^ N := by
  have hcs : HasCompactSupport fh :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hsupp
  have hA : ∀ r : ℕ, ∃ A : ℝ, ∀ k, ‖iteratedFDeriv ℝ r fh k‖ ≤ A := fun r =>
    (hfh.continuous_iteratedFDeriv (m := r) (mod_cast le_top)).bounded_above_of_compact_support
      (hcs.iteratedFDeriv r)
  choose Af hAf using hA
  choose Pf hPf using hbd
  set A : ℝ := ∑ r ∈ Finset.range (N + 3), |Af r| with hAdef
  set P : ℝ := (∑ r ∈ Finset.range (N + 3), |Pf (r + 1) (Nat.le_add_left 1 r)|) + 1 with hPdef
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hP0 : 0 ≤ P := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one
  have hAle : ∀ r : ℕ, r ≤ N + 2 → ∀ k, ‖iteratedFDeriv ℝ r fh k‖ ≤ A := by
    intro r hr k
    refine (hAf r k).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun r => |Af r|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  have hPle : ∀ r : ℕ, r ≤ N + 2 → ∀ s, ∀ k ∈ Set.Icc c d,
      ‖iteratedFDeriv ℝ (r + 1) (h s) k‖ + 1 ≤ P := by
    intro r hr s k hk
    refine add_le_add ((hPf (r + 1) (Nat.le_add_left 1 r) s k hk).trans
      ((le_abs_self _).trans ?_)) le_rfl
    exact Finset.single_le_sum
      (f := fun r => |Pf (r + 1) (Nat.le_add_left 1 r)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  obtain ⟨C₁, hC₁, hline⟩ := s11A_line_decay a b hab N c₀ P A hc₀ hP0 hA0
  set C₀ : ℝ := ∫ k, ‖fh k‖ with hC₀def
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ => norm_nonneg _
  have hV : 0 ≤ (volume : Measure (ℝ × ℝ)).real K := measureReal_nonneg
  refine ⟨(C₀ + C₁ * (volume : Measure (ℝ × ℝ)).real K) * 2 ^ N, by positivity,
    fun s t ℓ σ hℓc hℓ hlow => ?_⟩
  set Λ : ℝ := |t| + |σ| with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hassoc : 1 + |t| + |σ| = 1 + Λ := by rw [hΛ]; ring
  rw [hassoc]
  set F : ℝ × ℝ × ℝ → ℂ := fun k =>
    fh k * Complex.exp (Complex.I * ((t * h s k - ℓ k : ℝ) : ℂ)) with hF
  have hexp : ∀ y : ℝ, ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := fun y => by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I y
  have hnF : ∀ k, ‖F k‖ = ‖fh k‖ := fun k => by
    simp only [hF, norm_mul, hexp, mul_one]
  have hFc : Continuous F := by
    refine hfh.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ?_)))
    exact (continuous_const.mul (hh s).continuous).sub hℓc
  have hpow : 0 < (1 + Λ) ^ N := by positivity
  rcases le_total Λ 1 with hsmall | hlarge
  · have h1 : ‖∫ k, F k‖ ≤ C₀ := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp only [hnF, hC₀def]
    refine h1.trans ?_
    rw [le_div_iff₀ hpow]
    have h2 : (1 + Λ) ^ N ≤ 2 ^ N := by
      gcongr
      linarith
    calc C₀ * (1 + Λ) ^ N ≤ C₀ * 2 ^ N := by gcongr
      _ ≤ (C₀ + C₁ * (volume : Measure (ℝ × ℝ)).real K) * 2 ^ N := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  · have hΛpos : 0 < Λ := lt_of_lt_of_le one_pos hlarge
    have hFcs : HasCompactSupport F := hcs.mul_right
    have hFi : Integrable F volume := hFc.integrable_of_hasCompactSupport hFcs
    have hFei : Integrable (fun z => F (e z)) (volume : Measure ((ℝ × ℝ) × ℝ)) :=
      (he.integrable_comp hFc.aestronglyMeasurable).2 hFi
    have hfub : ∫ k, F k = ∫ p : ℝ × ℝ, ∫ u : ℝ, F (e (p, u)) := by
      have h1 : ∫ k, F k = ∫ z, F (e z) := by
        rw [← integral_map hec.aemeasurable (by
          rw [he.map_eq]; exact hFc.aestronglyMeasurable), he.map_eq]
      rw [h1]
      exact integral_prod (fun z => F (e z)) hFei
    have hzero : ∀ p, p ∉ K → ∫ u : ℝ, F (e (p, u)) = 0 := by
      intro p hp
      have : ∀ u : ℝ, F (e (p, u)) = 0 := fun u => by
        have : fh (e (p, u)) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hin => hp (hsup p u hin).1
        simp [hF, this]
      simp [this]
    have hin : ∀ p ∈ K, ‖∫ u : ℝ, F (e (p, u))‖ ≤ C₁ / Λ ^ N := by
      intro p hp
      set k0 : ℝ × ℝ × ℝ := e (p, 0) with hk0
      have hlinec : Continuous fun u : ℝ => k0 + u • E := by fun_prop
      have hlineC : ContDiff ℝ (⊤ : ℕ∞) fun u : ℝ => k0 + u • E := by fun_prop
      set g : ℝ → ℂ := fun u => fh (k0 + u • E) with hg
      set H : ℝ → ℝ := fun u => h s (k0 + u • E) with hH
      set φ : ℝ → ℝ := fun u => t / Λ * H u - σ / Λ * u with hφ
      have hgC : ContDiff ℝ (⊤ : ℕ∞) g := hfh.comp hlineC
      have hHC : ContDiff ℝ (⊤ : ℕ∞) H := (hh s).comp hlineC
      have hφC : ContDiff ℝ (⊤ : ℕ∞) φ :=
        (contDiff_const.mul hHC).sub (contDiff_const.mul contDiff_id)
      have hgs : tsupport g ⊆ Set.Ioo a b := by
        intro u hu
        have h1 : k0 + u • E ∈ tsupport fh :=
          tsupport_comp_subset_preimage fh hlinec hu
        rw [hk0, ← heE] at h1
        exact (hsup p u h1).2
      have hgc : HasCompactSupport g :=
        IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
          (hgs.trans Set.Ioo_subset_Icc_self)
      have hbox : ∀ u ∈ Set.Icc a b, k0 + u • E ∈ Set.Icc c d := by
        intro u hu
        rw [hk0, ← heE]
        exact hmem p hp u hu
      have htΛ : |t / Λ| ≤ 1 := by
        rw [abs_div, abs_of_pos hΛpos, div_le_one hΛpos, hΛ]
        exact le_add_of_nonneg_right (abs_nonneg _)
      have hσΛ : |σ / Λ| ≤ 1 := by
        rw [abs_div, abs_of_pos hΛpos, div_le_one hΛpos, hΛ]
        exact le_add_of_nonneg_left (abs_nonneg _)
      have hφ' : ∀ u, deriv φ u = t / Λ * deriv H u - σ / Λ := by
        intro u
        have h1 : HasDerivAt H (deriv H u) u :=
          (hHC.differentiable (by simp)).differentiableAt.hasDerivAt
        have h2 : HasDerivAt φ (t / Λ * deriv H u - σ / Λ * 1) u :=
          (h1.const_mul (t / Λ)).sub ((hasDerivAt_id u).const_mul (σ / Λ))
        rw [h2.deriv, mul_one]
      have hlow' : ∀ u ∈ Set.Icc a b, c₀ ≤ |deriv φ u| := by
        intro u hu
        have h1 : deriv H u = fderiv ℝ (h s) (k0 + u • E) E :=
          (s11A_hasDerivAt_line (h s) (hh s) k0 E u).deriv
        have h2 : deriv φ u = (t * fderiv ℝ (h s) (k0 + u • E) E - σ) / Λ := by
          rw [hφ' u, h1]
          ring
        rw [h2, abs_div, abs_of_pos hΛpos, le_div_iff₀ hΛpos]
        exact hlow _ (hbox u hu)
      have hφb : ∀ u ∈ Set.Icc a b, ∀ r : ℕ, 1 ≤ r → r ≤ N + 3 →
          |iteratedDeriv r φ u| ≤ P := by
        intro u hu r hr1 hr2
        obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
        have hfun : deriv φ = fun u => t / Λ * deriv H u - σ / Λ := funext hφ'
        have hdH : ContDiff ℝ (⊤ : ℕ∞) (deriv H) := (contDiff_infty_iff_deriv.1 hHC).2
        have hsplit : iteratedDeriv (m + 1) φ u =
            t / Λ * iteratedDeriv (m + 1) H u - (if m = 0 then σ / Λ else 0) := by
          rw [iteratedDeriv_succ', hfun, iteratedDeriv_fun_sub
            ((contDiff_const.mul hdH).of_le (mod_cast le_top)).contDiffAt contDiffAt_const,
            iteratedDeriv_const_mul_field, iteratedDeriv_const, ← iteratedDeriv_succ']
        have hHb : |iteratedDeriv (m + 1) H u| ≤
            ‖iteratedFDeriv ℝ (m + 1) (h s) (k0 + u • E)‖ :=
          s11A_norm_iteratedDeriv_line (h s) (hh s) k0 E hE (m + 1) u
        have hite : |(if m = 0 then σ / Λ else 0 : ℝ)| ≤ 1 := by
          split_ifs
          · exact hσΛ
          · simp
        rw [hsplit]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        refine le_trans (add_le_add ?_ hite) (hPle m (by omega) s _ (hbox u hu))
        calc |t / Λ| * |iteratedDeriv (m + 1) H u| ≤ 1 * |iteratedDeriv (m + 1) H u| := by
              gcongr
          _ ≤ ‖iteratedFDeriv ℝ (m + 1) (h s) (k0 + u • E)‖ := by rwa [one_mul]
      have hgb : ∀ u ∈ Set.Icc a b, ∀ r : ℕ, r ≤ N + 2 → ‖iteratedDeriv r g u‖ ≤ A := by
        intro u _ r hr
        exact (s11A_norm_iteratedDeriv_line fh hfh k0 E hE r u).trans (hAle r hr _)
      have hdec := hline φ g hφC hgC hgc hgs hlow' hφb hgb Λ hlarge
      have hfac : ∀ u : ℝ, F (e (p, u)) = Complex.exp (Complex.I * ((-ℓ k0 : ℝ) : ℂ)) *
          (g u * Complex.exp (Complex.I * (Λ : ℂ) * (φ u : ℂ))) := by
        intro u
        have hphase : t * h s (k0 + u • E) - ℓ (k0 + u • E) = -ℓ k0 + Λ * φ u := by
          rw [hℓ]
          simp only [hφ, hH]
          field_simp
          ring
        simp only [hF]
        rw [heE p u, ← hk0, hphase, mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      have hsuppI : Function.support
          (fun u : ℝ => g u * Complex.exp (Complex.I * (Λ : ℂ) * (φ u : ℂ))) ⊆ Set.Ioc a b := by
        intro u hu
        have hgu : g u ≠ 0 := fun h0 => hu (by simp [h0])
        exact Set.Ioo_subset_Ioc_self (hgs (subset_tsupport g hgu))
      calc ‖∫ u : ℝ, F (e (p, u))‖
          = ‖∫ u : ℝ, g u * Complex.exp (Complex.I * (Λ : ℂ) * (φ u : ℂ))‖ := by
            simp only [hfac]
            rw [integral_const_mul, norm_mul, hexp, one_mul]
        _ = ‖∫ u in a..b, g u * Complex.exp (Complex.I * (Λ : ℂ) * (φ u : ℂ))‖ := by
            rw [intervalIntegral.integral_eq_integral_of_support_subset hsuppI]
        _ ≤ C₁ / Λ ^ N := hdec
    rw [hfub, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    refine (norm_setIntegral_le_of_norm_le_const hKfin hin).trans ?_
    have hΛN : 0 < Λ ^ N := pow_pos hΛpos N
    have h2 : (1 + Λ) ^ N ≤ 2 ^ N * Λ ^ N := by
      rw [← mul_pow]
      gcongr
      linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hΛN hpow]
    calc C₁ * (volume : Measure (ℝ × ℝ)).real K * (1 + Λ) ^ N
        ≤ C₁ * (volume : Measure (ℝ × ℝ)).real K * (2 ^ N * Λ ^ N) := by gcongr
      _ ≤ (C₀ + C₁ * (volume : Measure (ℝ × ℝ)).real K) * (2 ^ N * Λ ^ N) := by
        gcongr
        exact le_add_of_nonneg_left hC₀
      _ = (C₀ + C₁ * (volume : Measure (ℝ × ℝ)).real K) * 2 ^ N * Λ ^ N := by ring

/-- Slicing along the second coordinate preserves volume. -/
private lemma s11A_measurePreserving_mid :
    MeasurePreserving (fun z : (ℝ × ℝ) × ℝ => ((z.1.1, z.2, z.1.2) : ℝ × ℝ × ℝ))
      volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
      volume volume := measurePreserving_prodAssoc volume volume volume
  have h2 : MeasurePreserving (Prod.map id Prod.swap : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
      volume volume :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  exact h2.comp h1

/-- Change of the reference length: from `Y` to a comparable `X`. -/
private lemma s11A_compare (N : ℕ) (C C' R X Y : ℝ) (hC : 0 ≤ C) (hCC : C ≤ C')
    (hX : 0 < X) (hY : 0 < Y) (hXY : X ≤ R * Y) : C / Y ^ N ≤ C' * R ^ N / X ^ N := by
  have hpow : X ^ N ≤ R ^ N * Y ^ N := by
    rw [← mul_pow]
    gcongr
  rw [div_le_div_iff₀ (pow_pos hY N) (pow_pos hX N)]
  calc C * X ^ N ≤ C' * (R ^ N * Y ^ N) := by
        have := hC.trans hCC
        gcongr
    _ = C' * R ^ N * Y ^ N := by ring

/-- **Section 5.4, Step 11A (Packet localized on `t • velocity box`, uniform in `s`).**
For any smooth phase family `h : S → (ℝ × ℝ × ℝ) → ℝ` with uniformly bounded derivatives of all
orders `n ≥ 1` on a momentum box `Set.Icc c d` and velocity `(-∂₁ h, -∂₂ h, ∂₃ h) ∈ Set.Icc lo hi`,
and any smooth `fh : (ℝ × ℝ × ℝ) → ℂ` supported inside the open box `(c, d)`, the packet
`pkt s t x = ∫ k, fh k * exp(i (t * h s k - mink k x))` is continuous, uniformly bounded, and
decays faster than `(1 + |t| + ‖x‖)^{-N}` outside `t • Box lo hi δ` for every `δ > 0` and `N : ℕ`,
uniformly in `s, t, x`. -/
theorem sec5_step11A_packet_localized_on_velocity_box_proof
    {S : Type} (h : S → (ℝ × ℝ × ℝ) → ℝ) (fh : (ℝ × ℝ × ℝ) → ℂ) (c d lo hi : ℝ × ℝ × ℝ)
    (hfh : ContDiff ℝ (⊤ : ℕ∞) fh)
    (hsupp : tsupport fh ⊆
      {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
        c.2.2 < k.2.2 ∧ k.2.2 < d.2.2})
    (hh : ∀ s, ContDiff ℝ (⊤ : ℕ∞) (h s))
    (hbd : ∀ n : ℕ, 1 ≤ n → ∃ P : ℝ, ∀ s, ∀ k ∈ Set.Icc c d,
      ‖iteratedFDeriv ℝ n (h s) k‖ ≤ P)
    (hvel : ∀ s, ∀ k ∈ Set.Icc c d,
      (-(fderiv ℝ (h s) k (1, 0, 0)), -(fderiv ℝ (h s) k (0, 1, 0)), fderiv ℝ (h s) k (0, 0, 1))
        ∈ Set.Icc lo hi) :
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
      k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
    let Box : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ → Set (ℝ × ℝ × ℝ) := fun a b δ =>
      Set.Icc (a.1 - δ, a.2.1 - δ, a.2.2 - δ) (b.1 + δ, b.2.1 + δ, b.2.2 + δ)
    let pkt : S → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun s t x =>
      ∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h s k - mink k x : ℝ) : ℂ))
        ∂MeasureTheory.volume
    (∀ s t, Continuous (pkt s t)) ∧
    (∃ C : ℝ, ∀ s t x, ‖pkt s t x‖ ≤ C) ∧
    (∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ s t x,
      (¬ ∃ w ∈ Box lo hi δ, x = t • w) → ‖pkt s t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N) := by
  intro mink Box pkt
  have hsub : tsupport fh ⊆ Set.Icc c d := by
    intro k hk
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsupp hk
    exact ⟨⟨h1.le, h3.le, h5.le⟩, ⟨h2.le, h4.le, h6.le⟩⟩
  have hcs : HasCompactSupport fh :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hsub
  have hfi : Integrable fh volume := hfh.continuous.integrable_of_hasCompactSupport hcs
  have hexp : ∀ y : ℝ, ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := fun y => by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I y
  have hminkc : ∀ x, Continuous fun k => mink k x := fun x => by
    simp only [mink]
    fun_prop
  refine ⟨fun s t => ?_, ⟨∫ k, ‖fh k‖, fun s t x => ?_⟩, fun δ N hδ => ?_⟩
  · refine continuous_of_dominated (bound := fun k => ‖fh k‖) (fun x => ?_)
      (fun x => Filter.Eventually.of_forall fun k => ?_) hfi.norm
      (Filter.Eventually.of_forall fun k => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      exact hfh.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          ((continuous_const.mul (hh s).continuous).sub (hminkc x)))))
    · rw [norm_mul, hexp, mul_one]
    · simp only [mink]
      fun_prop
  · refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_mul, hexp, mul_one]
  · by_cases hne : ∃ k, fh k ≠ 0
    swap
    · push Not at hne
      refine ⟨0, fun s t x _ => ?_⟩
      simp [pkt, hne]
    obtain ⟨q, hq⟩ := hne
    obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩ := hsupp (subset_tsupport fh hq)
    obtain ⟨g₁, hg₁, hgap₁⟩ := s11A_velocity_gap lo.1 hi.1 δ hδ
    obtain ⟨g₂, hg₂, hgap₂⟩ := s11A_velocity_gap lo.2.1 hi.2.1 δ hδ
    obtain ⟨g₃, hg₃, hgap₃⟩ := s11A_velocity_gap lo.2.2 hi.2.2 δ hδ
    obtain ⟨C₁, hC₁, hdec₁⟩ := s11A_direction_decay h fh c d hfh hsub hh hbd
      Prod.swap Measure.measurePreserving_swap continuous_swap (1, 0, 0)
      (by simp [Prod.norm_def]) (fun p u => by ext <;> simp)
      (Set.Icc c.2 d.2) isCompact_Icc.measure_lt_top c.1 d.1 (hq1.trans hq2).le
      (fun p hp u hu => ⟨⟨hu.1, hp.1⟩, ⟨hu.2, hp.2⟩⟩)
      (fun p u hk => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsupp hk
        exact ⟨⟨⟨h3.le, h5.le⟩, ⟨h4.le, h6.le⟩⟩, ⟨h1, h2⟩⟩) N g₁ hg₁
    obtain ⟨C₂, hC₂, hdec₂⟩ := s11A_direction_decay h fh c d hfh hsub hh hbd
      (fun z => (z.1.1, z.2, z.1.2)) s11A_measurePreserving_mid (by fun_prop) (0, 1, 0)
      (by simp [Prod.norm_def]) (fun p u => by ext <;> simp)
      (Set.Icc (c.1, c.2.2) (d.1, d.2.2)) isCompact_Icc.measure_lt_top
      c.2.1 d.2.1 (hq3.trans hq4).le
      (fun p hp u hu => ⟨⟨hp.1.1, hu.1, hp.1.2⟩, ⟨hp.2.1, hu.2, hp.2.2⟩⟩)
      (fun p u hk => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsupp hk
        exact ⟨⟨⟨h1.le, h5.le⟩, ⟨h2.le, h6.le⟩⟩, ⟨h3, h4⟩⟩) N g₂ hg₂
    obtain ⟨C₃, hC₃, hdec₃⟩ := s11A_direction_decay h fh c d hfh hsub hh hbd
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
      (measurePreserving_prodAssoc volume volume volume)
      (Homeomorph.prodAssoc ℝ ℝ ℝ).continuous (0, 0, 1)
      (by simp [Prod.norm_def])
      (fun p u => by ext <;> simp [MeasurableEquiv.prodAssoc])
      (Set.Icc (c.1, c.2.1) (d.1, d.2.1)) isCompact_Icc.measure_lt_top
      c.2.2 d.2.2 (hq5.trans hq6).le
      (fun p hp u hu => ⟨⟨hp.1.1, hp.1.2, hu.1⟩, ⟨hp.2.1, hp.2.2, hu.2⟩⟩)
      (fun p u hk => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsupp hk
        exact ⟨⟨⟨h1.le, h3.le⟩, ⟨h2.le, h4.le⟩⟩, ⟨h5, h6⟩⟩) N g₃ hg₃
    set M₁ : ℝ := max |lo.1 - δ| |hi.1 + δ| with hM₁
    set M₂ : ℝ := max |lo.2.1 - δ| |hi.2.1 + δ| with hM₂
    set M₃ : ℝ := max |lo.2.2 - δ| |hi.2.2 + δ| with hM₃
    have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (le_max_left _ _)
    have hM₂0 : 0 ≤ M₂ := (abs_nonneg _).trans (le_max_left _ _)
    have hM₃0 : 0 ≤ M₃ := (abs_nonneg _).trans (le_max_left _ _)
    set Q : ℝ := M₁ + M₂ + M₃ with hQ
    have hQ0 : 0 ≤ Q := by positivity
    refine ⟨(C₁ + C₂ + C₃) * (1 + Q) ^ N, fun s t x hout => ?_⟩
    -- decay along each coordinate that lies outside its interval
    have hb₁ : (¬ ∃ w ∈ Set.Icc (lo.1 - δ) (hi.1 + δ), x.1 = t * w) →
        ‖pkt s t x‖ ≤ C₁ / (1 + |t| + |x.1|) ^ N := by
      intro ho
      have := hdec₁ s t (fun k => mink k x) (-x.1) (hminkc x)
        (fun k u => by simp [mink]; ring)
        (fun k hk => by
          have hv := hvel s k hk
          have := hgap₁ t x.1 ho (-(fderiv ℝ (h s) k (1, 0, 0))) ⟨hv.1.1, hv.2.1⟩
          rw [abs_neg]
          refine this.trans (le_of_eq ?_)
          congr 1
          ring)
      rwa [abs_neg] at this
    have hb₂ : (¬ ∃ w ∈ Set.Icc (lo.2.1 - δ) (hi.2.1 + δ), x.2.1 = t * w) →
        ‖pkt s t x‖ ≤ C₂ / (1 + |t| + |x.2.1|) ^ N := by
      intro ho
      have := hdec₂ s t (fun k => mink k x) (-x.2.1) (hminkc x)
        (fun k u => by simp [mink]; ring)
        (fun k hk => by
          have hv := hvel s k hk
          have := hgap₂ t x.2.1 ho (-(fderiv ℝ (h s) k (0, 1, 0))) ⟨hv.1.2.1, hv.2.2.1⟩
          rw [abs_neg]
          refine this.trans (le_of_eq ?_)
          congr 1
          ring)
      rwa [abs_neg] at this
    have hb₃ : (¬ ∃ w ∈ Set.Icc (lo.2.2 - δ) (hi.2.2 + δ), x.2.2 = t * w) →
        ‖pkt s t x‖ ≤ C₃ / (1 + |t| + |x.2.2|) ^ N := by
      intro ho
      exact hdec₃ s t (fun k => mink k x) x.2.2 (hminkc x)
        (fun k u => by simp [mink]; ring)
        (fun k hk => by
          have hv := hvel s k hk
          have := hgap₃ t x.2.2 ho (fderiv ℝ (h s) k (0, 0, 1)) ⟨hv.1.2.2, hv.2.2.2⟩
          rwa [abs_sub_comm] at this)
    -- a coordinate inside its interval is at most `Q * |t|`
    have hinside : ∀ l r M y : ℝ, max |l| |r| = M → M ≤ Q →
        (∃ w ∈ Set.Icc l r, y = t * w) → |y| ≤ Q * |t| := by
      rintro l r M y hM hMQ ⟨w, hw, rfl⟩
      rw [abs_mul, mul_comm]
      gcongr
      exact ((abs_le_max_abs_abs hw.1 hw.2).trans hM.le).trans hMQ
    have hX : 0 < 1 + |t| + ‖x‖ := by positivity
    have hfinish : ∀ (C y : ℝ), 0 ≤ C → C ≤ C₁ + C₂ + C₃ → ‖x‖ ≤ |y| + Q * |t| →
        ‖pkt s t x‖ ≤ C / (1 + |t| + |y|) ^ N →
        ‖pkt s t x‖ ≤ (C₁ + C₂ + C₃) * (1 + Q) ^ N / (1 + |t| + ‖x‖) ^ N := by
      intro C y hC hCC hxy hp
      refine hp.trans (s11A_compare N C _ (1 + Q) _ _ hC hCC hX
        (by positivity) ?_)
      nlinarith [mul_nonneg hQ0 (abs_nonneg y)]
    have hQt : 0 ≤ Q * |t| := by positivity
    -- some coordinate is outside
    have hsome : (¬ ∃ w ∈ Set.Icc (lo.1 - δ) (hi.1 + δ), x.1 = t * w) ∨
        (¬ ∃ w ∈ Set.Icc (lo.2.1 - δ) (hi.2.1 + δ), x.2.1 = t * w) ∨
        (¬ ∃ w ∈ Set.Icc (lo.2.2 - δ) (hi.2.2 + δ), x.2.2 = t * w) := by
      by_contra hall
      push Not at hall
      obtain ⟨⟨w₁, hw₁, e₁⟩, ⟨w₂, hw₂, e₂⟩, ⟨w₃, hw₃, e₃⟩⟩ := hall
      refine hout ⟨(w₁, w₂, w₃), ⟨⟨hw₁.1, hw₂.1, hw₃.1⟩, ⟨hw₁.2, hw₂.2, hw₃.2⟩⟩, ?_⟩
      ext
      · simpa using e₁
      · simpa using e₂
      · simpa using e₃
    -- if `‖x‖` itself is at most `Q * |t|`, any outside coordinate is enough
    have hsmall : ‖x‖ ≤ Q * |t| →
        ‖pkt s t x‖ ≤ (C₁ + C₂ + C₃) * (1 + Q) ^ N / (1 + |t| + ‖x‖) ^ N := by
      intro hxQ
      rcases hsome with ho | ho | ho
      · exact hfinish C₁ x.1 hC₁ (by linarith) (by linarith [abs_nonneg x.1]) (hb₁ ho)
      · exact hfinish C₂ x.2.1 hC₂ (by linarith) (by linarith [abs_nonneg x.2.1]) (hb₂ ho)
      · exact hfinish C₃ x.2.2 hC₃ (by linarith) (by linarith [abs_nonneg x.2.2]) (hb₃ ho)
    have hnorm : ‖x‖ = |x.1| ∨ ‖x‖ = |x.2.1| ∨ ‖x‖ = |x.2.2| := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases max_choice |x.1| (max |x.2.1| |x.2.2|) with h1 | h1
      · exact Or.inl h1
      · rw [h1]
        exact Or.inr (max_choice _ _)
    rcases hnorm with hx | hx | hx
    · by_cases ho : ∃ w ∈ Set.Icc (lo.1 - δ) (hi.1 + δ), x.1 = t * w
      · exact hsmall (hx.le.trans (hinside _ _ M₁ _ rfl (by linarith) ho))
      · exact hfinish C₁ x.1 hC₁ (by linarith) (by linarith) (hb₁ ho)
    · by_cases ho : ∃ w ∈ Set.Icc (lo.2.1 - δ) (hi.2.1 + δ), x.2.1 = t * w
      · exact hsmall (hx.le.trans (hinside _ _ M₂ _ rfl (by linarith) ho))
      · exact hfinish C₂ x.2.1 hC₂ (by linarith) (by linarith) (hb₂ ho)
    · by_cases ho : ∃ w ∈ Set.Icc (lo.2.2 - δ) (hi.2.2 + δ), x.2.2 = t * w
      · exact hsmall (hx.le.trans (hinside _ _ M₃ _ rfl (by linarith) ho))
      · exact hfinish C₃ x.2.2 hC₃ (by linarith) (by linarith) (hb₃ ho)

end IsingStableParticles.Proofs
