-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.Wave2Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import IsingStableParticles.Proofs.FiniteIsing
import IsingStableParticles.Proofs.Wave9Group1FieldConnectorAndReflectionCylinders

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.CDF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators

/-!
# Section 2: tilt comparison, quantile coupling, smooth approximation, and joint laws

One standalone theorem, `sec2_g1_quantile_coupling_smooth_approx_and_charfun_law_proof`, with three
independent clauses.

1. **Tilt comparison and coupling.** Along a field tilt, `d/dt E_t[F] = Cov_t(F, ∑_j c_j σ_j)`, and
 the covariance of a Lipschitz observable is bounded by the spin covariances (FKG). On `ℝ`, the
 two quantile functions couple `P` and `Q` on `([0, 1], Lebesgue)`. Take the potential with slope
 `1` where `F_P < F_Q` and `-1` elsewhere, truncated to `[-M, M]`. Its difference between `X u`
 and `Y u` is exactly the distance of the two truncated values, so no Fubini argument is needed.
 Then `M → ∞`.
2. **Approximation of `|f|`** by `√(f² + ε²) - ε` in the norm with weight `(1 + |x|) ^ 4`, and
 integrability of `(1 + |x|) ^ (-4) (1 + |y|) ^ (-4) |x - y| ^ (-2 Δ)` on `ℝ³ × ℝ³`.
3. **Joint laws.** Equality of the one-dimensional characteristic functionals gives equality of all
 finite-dimensional laws; equality of finite-dimensional laws gives measure preservation on
 `I → ℝ` (uniqueness of projective limits).
-/

/-! ### Clause 1a: Lipschitz observables along a field tilt -/

section Tilt

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma tilt_weight_h21 (M : FiniteIsingModel V) (c : V → ℝ) (t : ℝ) (σ : SpinConfig V) :
    (tiltedFiniteIsing M c t).weight σ =
      M.weight σ * Real.exp (t * ∑ j, c j * spinVal (σ j)) := by
  unfold FiniteIsingModel.weight
  rw [← Real.exp_add]
  congr 1
  unfold FiniteIsingModel.hamiltonian tiltedFiniteIsing
  rw [add_assoc]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma tilt_zero_h21 (M : FiniteIsingModel V) (c : V → ℝ) :
    tiltedFiniteIsing M c 0 = M := by
  cases M
  simp only [tiltedFiniteIsing, zero_mul, add_zero]

private lemma expect_eq_div_h21 (M : FiniteIsingModel V) (F : SpinConfig V → ℝ) :
    M.expect F = (∑ σ, M.weight σ * F σ) / M.partFn := by
  unfold FiniteIsingModel.expect FiniteIsingModel.prob
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

private lemma partFn_pos_h21 (M : FiniteIsingModel V) : 0 < M.partFn :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩

/-- `d/dt ∑_σ w_t(σ) F(σ) = ∑_σ w_t(σ) F(σ) Y(σ)` for the tilt direction `Y = ∑_j c_j σ_j`. -/
private lemma hasDerivAt_weighted_sum_h21 (M : FiniteIsingModel V) (c : V → ℝ)
    (F : SpinConfig V → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ σ, (tiltedFiniteIsing M c s).weight σ * F σ)
      (∑ σ, (tiltedFiniteIsing M c t).weight σ * (F σ * ∑ j, c j * spinVal (σ j))) t := by
  simp only [tilt_weight_h21]
  refine HasDerivAt.fun_sum fun σ _ => ?_
  have hexp := ((hasDerivAt_id t).mul_const (∑ j, c j * spinVal (σ j))).exp
  refine ((hexp.const_mul (M.weight σ)).mul_const (F σ)).congr_deriv ?_
  simp only [id_eq]
  ring

/-- `d/dt E_t[F] = Cov_t(F, Y)`. -/
private lemma hasDerivAt_tilt_expect_h21 (M : FiniteIsingModel V) (c : V → ℝ)
    (F : SpinConfig V → ℝ) (t : ℝ) :
    HasDerivAt (fun s => (tiltedFiniteIsing M c s).expect F)
      ((tiltedFiniteIsing M c t).cov F (fun σ => ∑ j, c j * spinVal (σ j))) t := by
  have hZ : HasDerivAt (fun s => (tiltedFiniteIsing M c s).partFn)
      (∑ σ, (tiltedFiniteIsing M c t).weight σ * ∑ j, c j * spinVal (σ j)) t := by
    have h1 := hasDerivAt_weighted_sum_h21 M c (fun _ => 1) t
    simp only [mul_one, one_mul] at h1
    exact h1
  have hne := (partFn_pos_h21 (tiltedFiniteIsing M c t)).ne'
  have hquot := (hasDerivAt_weighted_sum_h21 M c F t).fun_div hZ hne
  simp only [← expect_eq_div_h21] at hquot
  refine hquot.congr_deriv ?_
  unfold FiniteIsingModel.cov
  simp only [expect_eq_div_h21]
  field_simp

private lemma spin_flip_h21 (a : V → ℝ) (i : V) (σ : SpinConfig V) :
    ∑ k, a k * spinVal (Function.update σ i true k) -
      ∑ k, a k * spinVal (Function.update σ i false k) = 2 * a i := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp only [Function.update_self, spinVal, ite_true, Bool.false_eq_true, ite_false]
    ring
  · intro j _ hji
    simp only [Function.update_of_ne hji, sub_self]
  · exact fun hi => absurd (Finset.mem_univ i) hi

private lemma tilt_lipschitz_expect_le_h21 (M : FiniteIsingModel V) (h_val S C_row : ℝ)
    (f : V → ℝ) (g : ℝ → ℝ) (hS : 0 < S) (hg : ∀ x y : ℝ, |g x - g y| ≤ |x - y|)
    (hrow : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : V,
      ∑ j : V, (tiltedFiniteIsing M (fun _ => h_val) t).cov
        (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ C_row) :
    |(tiltedFiniteIsing M (fun _ => h_val) 1).expect
        (fun σ => g ((1 / S) * ∑ i : V, f i * spinVal (σ i))) -
      M.expect (fun σ => g ((1 / S) * ∑ i : V, f i * spinVal (σ i)))| ≤
      (|h_val| / S) * C_row * ∑ i : V, |f i| := by
  set F : SpinConfig V → ℝ := fun σ => g ((1 / S) * ∑ i : V, f i * spinVal (σ i)) with hF
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(tiltedFiniteIsing M (fun _ => h_val) t).cov F (fun σ => ∑ j, h_val * spinVal (σ j))| ≤
        (|h_val| / S) * C_row * ∑ i : V, |f i| := by
    intro t ht
    have hcov := (finite_ising_lipschitz_cylinder_cov_le_linear_majorant_proof
      (tiltedFiniteIsing M (fun _ => h_val) t)).1 F (fun σ => ∑ j, h_val * spinVal (σ j))
      (fun i => |f i| / S) (fun _ => |h_val|) (fun i => div_nonneg (abs_nonneg _) hS.le)
      (fun _ => abs_nonneg _)
      (fun i σ => by
        refine (hg _ _).trans (le_of_eq ?_)
        rw [← mul_sub, spin_flip_h21, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hS),
          abs_of_pos (two_pos : (0 : ℝ) < 2)]
        ring)
      (fun j σ => by
        rw [spin_flip_h21 (fun _ => h_val), abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)])
    refine hcov.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hrow t ht i)
      (mul_nonneg (div_nonneg (abs_nonneg _) hS.le) (abs_nonneg _))).trans (le_of_eq ?_)
    ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s => (tiltedFiniteIsing M (fun _ => h_val) s).expect F)
    (fun t _ => (hasDerivAt_tilt_expect_h21 M (fun _ => h_val) F t).hasDerivWithinAt)
    (fun t ht => hbound t (Set.Ico_subset_Icc_self ht))
  simp only [tilt_zero_h21, Real.norm_eq_abs] at hmvt
  exact hmvt

end Tilt

/-! ### Clause 1b: quantile coupling on `([0, 1], Lebesgue)` -/

section Quantile

open ProbabilityTheory

/-- A measurable quantile function of `P`: on `(0, 1)` it satisfies `X u ≤ t ↔ u ≤ F_P t`. -/
private lemma exists_quantile_h21 (P : Measure ℝ) :
    ∃ X : ℝ → ℝ, Measurable X ∧
      ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, X u ≤ t ↔ u ≤ cdf P t := by
  classical
  have hgal : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, sInf {s : ℝ | u ≤ cdf P s} ≤ t ↔ u ≤ cdf P t := by
    intro u hu t
    have hne : {s : ℝ | u ≤ cdf P s}.Nonempty :=
      (((tendsto_cdf_atTop P).eventually (lt_mem_nhds hu.2)).exists).imp fun s hs => hs.le
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atBot P).eventually (gt_mem_nhds hu.1)).exists
    have hbdd : BddBelow {s : ℝ | u ≤ cdf P s} :=
      ⟨b, fun s hs => le_of_not_gt fun hsb =>
        absurd (hs.trans (monotone_cdf P hsb.le)) (not_le.mpr hb)⟩
    refine ⟨fun hle => ?_, fun hut => csInf_le hbdd hut⟩
    refine le_trans ?_ (monotone_cdf P hle)
    by_contra hlt
    have hright := (cdf P).right_continuous (sInf {s : ℝ | u ≤ cdf P s})
    have hev := (hright.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).eventually
      (gt_mem_nhds (not_le.mp hlt))
    obtain ⟨y, hy, hylt⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨s, hs, hsy⟩ := exists_lt_of_csInf_lt hne hylt
    exact absurd (hs.trans (monotone_cdf P hsy.le)) (not_le.mpr hy)
  refine ⟨fun u => if u ∈ Set.Ioo (0 : ℝ) 1 then sInf {s : ℝ | u ≤ cdf P s} else 0, ?_,
    fun u hu t => by
      change (if u ∈ Set.Ioo (0 : ℝ) 1 then sInf {s : ℝ | u ≤ cdf P s} else 0) ≤ t ↔ _
      rw [ite_eq_left hu]
      exact hgal u hu t⟩
  refine measurable_of_Iic fun t => ?_
  have hset : (fun u => if u ∈ Set.Ioo (0 : ℝ) 1 then sInf {s : ℝ | u ≤ cdf P s} else 0) ⁻¹'
      Set.Iic t = (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (cdf P t)) ∪
        ((Set.Ioo (0 : ℝ) 1)ᶜ ∩ {_u | (0 : ℝ) ≤ t}) := by
    ext u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · have h1 := hgal u hu t
      constructor
      · intro hmem
        rw [Set.mem_preimage, ite_eq_left hu] at hmem
        exact Or.inl ⟨hu, h1.mp hmem⟩
      · rintro (hmem | hmem)
        · rw [Set.mem_preimage, ite_eq_left hu]
          exact h1.mpr hmem.2
        · exact absurd hu hmem.1
    · constructor
      · intro hmem
        rw [Set.mem_preimage, ite_eq_right hu] at hmem
        exact Or.inr ⟨hu, hmem⟩
      · rintro (hmem | hmem)
        · exact absurd hmem.1 hu
        · rw [Set.mem_preimage, ite_eq_right hu]
          exact hmem.2
  rw [hset]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

private lemma map_quantile_h21 (P : Measure ℝ) [IsProbabilityMeasure P] {X : ℝ → ℝ}
    (hX : Measurable X) (hgal : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, X u ≤ t ↔ u ≤ cdf P t) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map X = P := by
  have : IsFiniteMeasure ((volume.restrict (Set.Icc (0 : ℝ) 1)).map X) := inferInstance
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hX measurableSet_Iic, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
    Measure.restrict_apply (hX measurableSet_Iic), ← ofReal_cdf P t]
  refine le_antisymm ?_ ?_
  · refine (measure_mono (t := Set.Ioc 0 (cdf P t)) fun u hu => ?_).trans ?_
    · exact ⟨hu.2.1, (hgal u hu.2 t).mp hu.1⟩
    · rw [Real.volume_Ioc, sub_zero]
  · refine le_trans ?_ (measure_mono (s := Set.Ioo 0 (cdf P t)) fun u hu => ?_)
    · rw [Real.volume_Ioo, sub_zero]
    · have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_le (cdf_le_one P t)⟩
      exact ⟨(hgal u hu01 t).mpr hu.2.le, hu01⟩

/-- Clamping to `[-M, M]`. -/
private def clamp_h21 (M x : ℝ) : ℝ := max (min x M) (-M)

private lemma clamp_lipschitz_h21 (M x y : ℝ) : |clamp_h21 M x - clamp_h21 M y| ≤ |x - y| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  exact max_le le_rfl (abs_nonneg _)

private lemma clamp_mono_h21 (M : ℝ) : Monotone (clamp_h21 M) := fun _ _ hxy =>
  max_le_max (min_le_min hxy le_rfl) le_rfl

private lemma abs_clamp_le_h21 {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clamp_h21 M x| ≤ M :=
  abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

private lemma clamp_of_abs_le_h21 {M x : ℝ} (hx : |x| ≤ M) : clamp_h21 M x = x := by
  unfold clamp_h21
  rw [min_eq_left (abs_le.mp hx).2, max_eq_left (abs_le.mp hx).1]

/-- Points strictly between two clamped values lie between the unclamped values. -/
private lemma between_clamp_h21 {M x y t : ℝ} (h1 : clamp_h21 M x < t) (h2 : t < clamp_h21 M y) :
    x < t ∧ t < y := by
  have h3 : min x M < t := (le_max_left _ _).trans_lt h1
  have h4 : -M < t := (le_max_right _ _).trans_lt h1
  have h5 : t < min y M := (lt_max_iff.mp h2).resolve_right (not_lt.mpr h4.le)
  exact ⟨(min_lt_iff.mp h3).resolve_right (not_lt.mpr (h5.le.trans (min_le_right _ _))),
    h5.trans_le (min_le_left _ _)⟩

/-- The Kantorovich slope: `1` where `F_P < F_Q` and `-1` elsewhere. -/
private noncomputable def slope_h21 (P Q : Measure ℝ) (t : ℝ) : ℝ :=
  open Classical in if cdf P t < cdf Q t then 1 else -1

private lemma slope_abs_h21 (P Q : Measure ℝ) (t : ℝ) : ‖slope_h21 P Q t‖ ≤ 1 := by
  unfold slope_h21
  split_ifs
  · rw [norm_one]
  · rw [norm_neg, norm_one]

private lemma slope_intervalIntegrable_h21 (P Q : Measure ℝ) (a b : ℝ) :
    IntervalIntegrable (slope_h21 P Q) volume a b := by
  have hmeas : Measurable (slope_h21 P Q) :=
    Measurable.ite (measurableSet_lt (monotone_cdf P).measurable (monotone_cdf Q).measurable)
      measurable_const measurable_const
  exact (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hmeas.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [norm_one]; exact slope_abs_h21 P Q t)

/-- The truncated Kantorovich potential. -/
private noncomputable def potential_h21 (P Q : Measure ℝ) (M x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..clamp_h21 M x, slope_h21 P Q t

private lemma potential_sub_h21 (P Q : Measure ℝ) (M x y : ℝ) :
    potential_h21 P Q M x - potential_h21 P Q M y =
      ∫ t in clamp_h21 M y..clamp_h21 M x, slope_h21 P Q t :=
  intervalIntegral.integral_interval_sub_left (slope_intervalIntegrable_h21 P Q _ _)
    (slope_intervalIntegrable_h21 P Q _ _)

private lemma potential_lipschitz_h21 (P Q : Measure ℝ) (M x y : ℝ) :
    |potential_h21 P Q M x - potential_h21 P Q M y| ≤ |x - y| := by
  rw [potential_sub_h21]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    fun t _ => slope_abs_h21 P Q t).trans ?_
  rw [one_mul]
  exact clamp_lipschitz_h21 M x y

private lemma potential_bounded_h21 (P Q : Measure ℝ) {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |potential_h21 P Q M x| ≤ M := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    fun t _ => slope_abs_h21 P Q t).trans ?_
  rw [one_mul, sub_zero]
  exact abs_clamp_le_h21 hM x

/-- Along the quantile coupling the potential difference is exactly the clamped distance. -/
private lemma potential_quantile_h21 (P Q : Measure ℝ) {X Y : ℝ → ℝ} {u : ℝ}
    (hX : ∀ t : ℝ, X u ≤ t ↔ u ≤ cdf P t) (hY : ∀ t : ℝ, Y u ≤ t ↔ u ≤ cdf Q t) (M : ℝ) :
    potential_h21 P Q M (X u) - potential_h21 P Q M (Y u) =
      |clamp_h21 M (X u) - clamp_h21 M (Y u)| := by
  rw [potential_sub_h21]
  rcases le_total (Y u) (X u) with hle | hle
  · have hcl := clamp_mono_h21 M hle
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (1 : ℝ)) hcl fun t ht => ?_,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, abs_of_nonneg (sub_nonneg.mpr hcl)]
    obtain ⟨hyt, htx⟩ := between_clamp_h21 ht.1 ht.2
    have h1 : cdf P t < u := not_le.mp fun h => absurd ((hX t).mpr h) (not_le.mpr htx)
    exact ite_eq_left (h1.trans_le ((hY t).mp hyt.le))
  · have hcl := clamp_mono_h21 M hle
    rw [intervalIntegral.integral_symm,
      intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (-1 : ℝ)) hcl fun t ht => ?_,
      intervalIntegral.integral_const, smul_eq_mul, abs_of_nonpos (sub_nonpos.mpr hcl)]
    · ring
    obtain ⟨hxt, hty⟩ := between_clamp_h21 ht.1 ht.2
    have h1 : cdf Q t < u := not_le.mp fun h => absurd ((hY t).mpr h) (not_le.mpr hty)
    exact ite_eq_right (not_lt.mpr (h1.le.trans ((hX t).mp hxt.le)))

private lemma quantile_coupling_h21 (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (ε : ℝ) (hP : Integrable (fun x : ℝ => |x|) P)
    (hQ : Integrable (fun x : ℝ => |x|) Q)
    (hKR : ∀ g : ℝ → ℝ, (∀ x y : ℝ, |g x - g y| ≤ |x - y|) →
      (∃ M_g : ℝ, ∀ x : ℝ, |g x| ≤ M_g) → |∫ x, g x ∂P - ∫ x, g x ∂Q| ≤ ε) :
    ∃ X Y : ℝ → ℝ, Measurable X ∧ Measurable Y ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map X = P ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map Y = Q ∧
      ∫ u, |X u - Y u| ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ ε := by
  obtain ⟨X, hXm, hX⟩ := exists_quantile_h21 P
  obtain ⟨Y, hYm, hY⟩ := exists_quantile_h21 Q
  have hXP := map_quantile_h21 P hXm hX
  have hYQ := map_quantile_h21 Q hYm hY
  refine ⟨X, Y, hXm, hYm, hXP, hYQ, ?_⟩
  set μ01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1) with hμ01
  have hXi : Integrable (fun u => |X u|) μ01 := by
    rw [← hXP] at hP
    exact hP.comp_measurable hXm
  have hYi : Integrable (fun u => |Y u|) μ01 := by
    rw [← hYQ] at hQ
    exact hQ.comp_measurable hYm
  have hae : ∀ᵐ u ∂μ01, u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hμ01, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hclamp : ∀ n : ℕ, ∫ u, |clamp_h21 n (X u) - clamp_h21 n (Y u)| ∂μ01 ≤ ε := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    set g := potential_h21 P Q n with hg
    have hgm : Measurable g := by
      refine Continuous.measurable (LipschitzWith.continuous (K := 1) ?_)
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact potential_lipschitz_h21 P Q n x y
    have hgi : ∀ Z : ℝ → ℝ, Measurable Z → Integrable (fun u => g (Z u)) μ01 := fun Z hZ =>
      Integrable.of_bound (hgm.comp hZ).aestronglyMeasurable (n : ℝ)
        (Eventually.of_forall fun u => potential_bounded_h21 P Q hn (Z u))
    have hkey := hKR g (potential_lipschitz_h21 P Q n) ⟨n, potential_bounded_h21 P Q hn⟩
    rw [← hXP, ← hYQ, integral_map hXm.aemeasurable hgm.aestronglyMeasurable,
      integral_map hYm.aemeasurable hgm.aestronglyMeasurable,
      ← integral_sub (hgi X hXm) (hgi Y hYm)] at hkey
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hkey)
    refine integral_congr_ae (hae.mono fun u hu => ?_)
    exact (potential_quantile_h21 P Q (hX u hu) (hY u hu) n).symm
  have hcm : ∀ n : ℕ, Measurable (clamp_h21 n) := fun n => (clamp_mono_h21 n).measurable
  have hlim : Tendsto (fun n : ℕ => ∫ u, |clamp_h21 n (X u) - clamp_h21 n (Y u)| ∂μ01) atTop
      (𝓝 (∫ u, |X u - Y u| ∂μ01)) := by
    refine tendsto_integral_of_dominated_convergence (fun u => |X u| + |Y u|)
      (fun n => (continuous_abs.measurable.comp
        (((hcm n).comp hXm).sub ((hcm n).comp hYm))).aestronglyMeasurable)
      (hXi.add hYi) (fun n => Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)
    · rw [Real.norm_eq_abs, abs_abs]
      exact (clamp_lipschitz_h21 n _ _).trans (abs_sub _ _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈max |X u| |Y u|⌉₊] with n hn
      have hmax : max |X u| |Y u| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      rw [clamp_of_abs_le_h21 ((le_max_left _ _).trans hmax),
        clamp_of_abs_le_h21 ((le_max_right _ _).trans hmax)]
  exact le_of_tendsto' hlim hclamp

end Quantile

/-! ### Clause 2: smooth weighted approximation of `|f|`, and integrability of the kernel -/

section Approx

private lemma sqrt_approx_bounds_h21 {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    0 ≤ Real.sqrt (y ^ 2 + ε ^ 2) - ε ∧ Real.sqrt (y ^ 2 + ε ^ 2) - ε ≤ |y| ∧
      |(Real.sqrt (y ^ 2 + ε ^ 2) - ε) - (|y|)| ≤ ε ∧
      |(Real.sqrt (y ^ 2 + ε ^ 2) - ε) - (|y|)| ≤ |y| := by
  have h1 : ε ≤ Real.sqrt (y ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg y])
  have h2 : |y| ≤ Real.sqrt (y ^ 2 + ε ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg ε])
  have h3 : Real.sqrt (y ^ 2 + ε ^ 2) ≤ |y| + ε := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_abs y, mul_nonneg (abs_nonneg y) hε.le]
  refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- If `e ≤ a ^ 5` and `e ≤ C / R ^ 5` with `R > 0`, then `R ^ 4 e ≤ (1 + C) a`. -/
private lemma weighted_error_le_h21 {R C a e : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (ha : 0 < a)
    (h1 : e ≤ a ^ 5) (h2 : e ≤ C / R ^ 5) : R ^ 4 * e ≤ (1 + C) * a := by
  rcases le_total (R * a) 1 with h | h
  · have hpow : (R * a) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h
    calc R ^ 4 * e ≤ R ^ 4 * a ^ 5 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (R * a) ^ 4 * a := by ring
      _ ≤ 1 * a := mul_le_mul_of_nonneg_right hpow ha.le
      _ ≤ (1 + C) * a := mul_le_mul_of_nonneg_right (by linarith) ha.le
  · calc R ^ 4 * e ≤ R ^ 4 * (C / R ^ 5) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C * (1 / R) := by field_simp
      _ ≤ C * a := mul_le_mul_of_nonneg_left ((div_le_iff₀ hR).mpr (by linarith)) hC
      _ ≤ (1 + C) * a := mul_le_mul_of_nonneg_right (by linarith) ha.le

private lemma smooth_approx_h21 (f : (ℝ × ℝ × ℝ) → ℝ) (C_f : ℝ) (hC : 0 ≤ C_f)
    (hf : ∀ x : ℝ × ℝ × ℝ,
      |f x| ≤ C_f / (1 + Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) ^ 5) :
    let g : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun m x =>
      Real.sqrt ((f x) ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2) - 1 / ((m : ℝ) + 1)
    (∀ m x, 0 ≤ g m x ∧ g m x ≤ |f x|) ∧
    (∀ m x, f x = 0 → g m x = 0) ∧
    (Continuous f → ∀ m, Continuous (g m)) ∧
    (ContDiff ℝ (⊤ : ℕ∞) f → ∀ m, ContDiff ℝ (⊤ : ℕ∞) (g m)) ∧
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ m : ℕ, ∀ x : ℝ × ℝ × ℝ,
        (1 + Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) ^ 4 * |g m x - (|f x|)| ≤ δ m := by
  intro g
  have hε : ∀ m : ℕ, 0 < 1 / ((m : ℝ) + 1) := fun m => Nat.one_div_pos_of_nat
  refine ⟨fun m x => ⟨(sqrt_approx_bounds_h21 (hε m) (f x)).1,
    (sqrt_approx_bounds_h21 (hε m) (f x)).2.1⟩, ?_, ?_, ?_, ?_⟩
  · intro m x hx
    change Real.sqrt ((f x) ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2) - 1 / ((m : ℝ) + 1) = 0
    rw [hx, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (hε m).le, sub_self]
  · exact fun hcont m => ((hcont.pow 2).add continuous_const).sqrt.sub continuous_const
  · intro hsmooth m
    refine (((hsmooth.pow 2).add contDiff_const).sqrt fun x => ?_).sub contDiff_const
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hε m) 2)).ne'
  · refine ⟨fun m => (1 + C_f) * (1 / ((m : ℝ) + 1)) ^ (1 / 5 : ℝ), ?_, fun m x => ?_⟩
    · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const
        (p := (1 / 5 : ℝ)) (Or.inr (by norm_num))
      rw [Real.zero_rpow (by norm_num)] at h1
      have h2 := h1.const_mul (1 + C_f)
      rwa [mul_zero] at h2
    · have hR : 0 < 1 + Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) :=
        add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)
      have hpow : ((1 / ((m : ℝ) + 1)) ^ (1 / 5 : ℝ)) ^ 5 = 1 / ((m : ℝ) + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hε m).le]
        norm_num
      exact weighted_error_le_h21 hR hC (Real.rpow_pos_of_pos (hε m) _)
        ((sqrt_approx_bounds_h21 (hε m) (f x)).2.2.1.trans (le_of_eq hpow.symm))
        ((sqrt_approx_bounds_h21 (hε m) (f x)).2.2.2.trans (hf x))

private lemma isAddHaar_r2_h21 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure

private lemma isAddHaar_r3_h21 : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
  have := isAddHaar_r2_h21
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))).IsAddHaarMeasure

/-- Euclidean length on `ℝ × ℝ × ℝ` (whose built-in norm is the sup norm). -/
private noncomputable def len_h21 (x : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)

private noncomputable def wt_h21 (x : ℝ × ℝ × ℝ) : ℝ := (1 + len_h21 x) ^ (-(4 : ℝ))

private noncomputable def ker_h21 (Δ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ := len_h21 z ^ (-(2 * Δ))

private lemma len_nonneg_h21 (x : ℝ × ℝ × ℝ) : 0 ≤ len_h21 x := Real.sqrt_nonneg _

private lemma norm_le_len_h21 (x : ℝ × ℝ × ℝ) : ‖x‖ ≤ len_h21 x := by
  refine max_le ?_ (max_le ?_ ?_) <;> rw [Real.norm_eq_abs] <;>
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2])

private lemma measurable_len_h21 : Measurable len_h21 := by unfold len_h21; fun_prop

private lemma measurable_wt_h21 : Measurable wt_h21 :=
  (measurable_len_h21.const_add 1).pow_const _

private lemma measurable_ker_h21 (Δ : ℝ) : Measurable (ker_h21 Δ) :=
  measurable_len_h21.pow_const _

private lemma wt_pos_h21 (x : ℝ × ℝ × ℝ) : 0 < wt_h21 x :=
  Real.rpow_pos_of_pos (by linarith [len_nonneg_h21 x]) _

private lemma wt_le_one_h21 (x : ℝ × ℝ × ℝ) : wt_h21 x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [len_nonneg_h21 x]) (by norm_num)

private lemma ker_nonneg_h21 (Δ : ℝ) (z : ℝ × ℝ × ℝ) : 0 ≤ ker_h21 Δ z :=
  Real.rpow_nonneg (len_nonneg_h21 z) _

private lemma finrank_r3_h21 : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp

private lemma integrable_wt_h21 : Integrable wt_h21 := by
  have := isAddHaar_r3_h21
  have h := integrable_one_add_norm (E := ℝ × ℝ × ℝ) (μ := volume) (r := 4)
    (by rw [finrank_r3_h21]; norm_num)
  refine h.mono' measurable_wt_h21.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (wt_pos_h21 x).le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_len_h21 x])
    (by norm_num)

private lemma integrableOn_ker_h21 {Δ : ℝ} (h0 : 0 < Δ) (h1 : Δ < 3 / 4) :
    IntegrableOn (ker_h21 Δ) (Metric.ball 0 1) := by
  have := isAddHaar_r3_h21
  refine integrableOn_ball_of_norm_le_rpow (E := ℝ × ℝ × ℝ) (C := 1) (α := 2 * Δ)
    (by rw [finrank_r3_h21]; norm_num) (by rw [finrank_r3_h21]; push_cast; linarith)
    (Eventually.of_forall fun z => ?_) (measurable_ker_h21 Δ).aestronglyMeasurable
  rw [Real.norm_of_nonneg (ker_nonneg_h21 Δ z), one_mul]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [ker_h21, len_h21]
  · exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) (norm_le_len_h21 z) (by linarith)

/-- Split at `|x - y| = 1`: a convolution of `L¹` functions inside, `w ⊗ w` outside. -/
private lemma integrable_weight_kernel_h21 {Δ : ℝ} (h0 : 0 < Δ) (h1 : Δ < 3 / 4) :
    Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      wt_h21 p.1 * wt_h21 p.2 * ker_h21 Δ (p.1 - p.2)) (volume.prod volume) := by
  have := isAddHaar_r3_h21
  have hg : Integrable ((Metric.ball (0 : ℝ × ℝ × ℝ) 1).indicator (ker_h21 Δ)) :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (integrableOn_ker_h21 h0 h1)
  have hc := integrable_wt_h21.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg
  have hp := integrable_wt_h21.mul_prod integrable_wt_h21
  refine (hc.add hp).mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact (((measurable_wt_h21.comp measurable_fst).mul
      (measurable_wt_h21.comp measurable_snd)).mul
      ((measurable_ker_h21 Δ).comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  · have hx := wt_pos_h21 p.1
    have hy := wt_pos_h21 p.2
    have hk := ker_nonneg_h21 Δ (p.1 - p.2)
    rw [Real.norm_of_nonneg (by positivity)]
    change _ ≤ wt_h21 p.2 * (Metric.ball (0 : ℝ × ℝ × ℝ) 1).indicator (ker_h21 Δ) (p.1 - p.2) +
      wt_h21 p.1 * wt_h21 p.2
    by_cases hz : p.1 - p.2 ∈ Metric.ball (0 : ℝ × ℝ × ℝ) 1
    · rw [Set.indicator_of_mem hz]
      nlinarith [mul_le_mul_of_nonneg_right (wt_le_one_h21 p.1) (mul_nonneg hy.le hk),
        mul_pos hx hy]
    · rw [Set.indicator_of_notMem hz]
      have hlen : 1 ≤ len_h21 (p.1 - p.2) := by
        have hle := norm_le_len_h21 (p.1 - p.2)
        rw [mem_ball_zero_iff, not_lt] at hz
        linarith
      have hk1 : ker_h21 Δ (p.1 - p.2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlen (by linarith)
      nlinarith [mul_pos hx hy]

end Approx

/-! ### Clause 3: equal finite-dimensional laws, and measure preservation on `I → ℝ` -/

section CharFun

variable {Ω Test G : Type*} [MeasurableSpace Ω] [AddCommGroup Test] [Module ℝ Test]

private lemma ae_linear_sum_h21 (P : Measure Ω) (X : Test → Ω → ℝ)
    (hX : ∀ (a b : ℝ) (f1 f2 : Test),
      (fun ω => X (a • f1 + b • f2) ω) =ᵐ[P] (fun ω => a * X f1 ω + b * X f2 ω))
    {ι : Type*} (s : Finset ι) (t : ι → ℝ) (fs : ι → Test) :
    (fun ω => X (∑ i ∈ s, t i • fs i) ω) =ᵐ[P] fun ω => ∑ i ∈ s, t i * X (fs i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := hX 0 0 0 0
    simp only [zero_smul, add_zero, zero_mul] at h0
    simpa only [Finset.sum_empty] using h0
  | insert a s ha ih =>
    have h1 := hX (t a) 1 (fs a) (∑ i ∈ s, t i • fs i)
    simp only [one_smul, one_mul] at h1
    simp only [Finset.sum_insert ha]
    filter_upwards [h1, ih] with ω h2 h3
    rw [h2, h3]

private lemma act_linear_sum_h21 (T : Test → Test)
    (hT : ∀ (a b : ℝ) (f1 f2 : Test), T (a • f1 + b • f2) = a • T f1 + b • T f2)
    {ι : Type*} (s : Finset ι) (t : ι → ℝ) (fs : ι → Test) :
    T (∑ i ∈ s, t i • fs i) = ∑ i ∈ s, t i • T (fs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [zero_smul, add_zero, Finset.sum_empty] using hT 0 0 0 0
  | insert a s ha ih =>
    have h1 := hT (t a) 1 (fs a) (∑ i ∈ s, t i • fs i)
    simp only [one_smul] at h1
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, ih]

private lemma charFunDual_joint_h21 (P : Measure Ω) (X : Test → Ω → ℝ)
    (hXm : ∀ f : Test, Measurable (X f))
    (hX : ∀ (a b : ℝ) (f1 f2 : Test),
      (fun ω => X (a • f1 + b • f2) ω) =ᵐ[P] (fun ω => a * X f1 ω + b * X f2 ω))
    {j : ℕ} (fs : Fin j → Test) (L : StrongDual ℝ (Fin j → ℝ)) :
    charFunDual (P.map (fun ω (i : Fin j) => X (fs i) ω)) L =
      ∫ ω, Complex.exp (Complex.I * (X (∑ i, L (Pi.single i 1) • fs i) ω : ℂ)) ∂P := by
  have hmeas : Measurable (fun ω (i : Fin j) => X (fs i) ω) :=
    Measurable.of_eval fun i => hXm (fs i)
  rw [charFunDual_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [ae_linear_sum_h21 P X hX Finset.univ (fun i => L (Pi.single i 1)) fs] with ω hω
  have hL : L (fun i => X (fs i) ω) = ∑ i, L (Pi.single i 1) * X (fs i) ω := by
    conv_lhs => rw [← Finset.univ_sum_single (fun i => X (fs i) ω)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : (Pi.single i (X (fs i) ω) : Fin j → ℝ) = X (fs i) ω • Pi.single i (1 : ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hs, map_smul, smul_eq_mul, mul_comm]
  rw [hω, hL, mul_comm]

private lemma joint_law_invariant_h21 (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Test → Ω → ℝ) (act : G → Test → Test) (hXm : ∀ f : Test, Measurable (X f))
    (hX : ∀ (a b : ℝ) (f1 f2 : Test),
      (fun ω => X (a • f1 + b • f2) ω) =ᵐ[P] (fun ω => a * X f1 ω + b * X f2 ω))
    (hact : ∀ (g : G) (a b : ℝ) (f1 f2 : Test),
      act g (a • f1 + b • f2) = a • act g f1 + b • act g f2)
    (hchar : ∀ (g : G) (f : Test),
      ∫ ω, Complex.exp (Complex.I * (X (act g f) ω : ℂ)) ∂P =
      ∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂P)
    (g : G) (j : ℕ) (fs : Fin j → Test) :
    P.map (fun ω (i : Fin j) => X (act g (fs i)) ω) = P.map (fun ω (i : Fin j) => X (fs i) ω) := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_joint_h21 P X hXm hX fs L,
    charFunDual_joint_h21 P X hXm hX (fun i => act g (fs i)) L,
    ← act_linear_sum_h21 (act g) (hact g), hchar]

end CharFun

section Projective

private lemma map_restrict_act_h21 {I : Type*} (P : Measure (I → ℝ)) (act : I → I) (Tset : Set I)
    (hout : ∀ i, i ∉ Tset → act i ∉ Tset)
    (hzero : ∀ i, i ∉ Tset → (fun ω : I → ℝ => ω i) =ᵐ[P] 0)
    (hlaw : ∀ (J : Finset I), (∀ i ∈ J, i ∈ Tset) →
      P.map (fun ω (i : ↥J) => ω (act i.1)) = P.map (fun ω (i : ↥J) => ω i.1))
    (K : Finset I) :
    P.map (fun ω (i : ↥K) => ω (act i.1)) = P.map (fun ω (i : ↥K) => ω i.1) := by
  classical
  let J : Finset I := K.filter (fun i => i ∈ Tset)
  have hJ : ∀ i ∈ J, i ∈ Tset := fun i hi => (Finset.mem_filter.mp hi).2
  -- extension by zero from the coordinates in `Tset`
  let φ : (↥J → ℝ) → ↥K → ℝ := fun v i => if hi : i.1 ∈ J then v ⟨i.1, hi⟩ else 0
  have hφ : Measurable φ := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i.1 ∈ J
    · simpa only [φ, dite_eq_left hi] using measurable_pi_apply (⟨i.1, hi⟩ : ↥J)
    · simpa only [φ, dite_eq_right hi] using measurable_const
  have hext : ∀ T : I → I, (∀ i, i ∉ Tset → T i ∉ Tset) →
      P.map (fun ω (i : ↥K) => ω (T i.1)) = (P.map (fun ω (i : ↥J) => ω (T i.1))).map φ := by
    intro T hT
    rw [Measure.map_map hφ (Measurable.of_eval fun i => measurable_pi_apply (T i.1))]
    refine Measure.map_congr ?_
    have hall : ∀ᵐ ω ∂P, ∀ i : ↥K, i.1 ∉ Tset → ω (T i.1) = 0 := by
      refine ae_all_iff.mpr fun i => ?_
      by_cases hi : i.1 ∈ Tset
      · exact Eventually.of_forall fun ω hn => absurd hi hn
      · exact (hzero _ (hT _ hi)).mono fun ω hω _ => hω
    filter_upwards [hall] with ω hω
    funext i
    change ω (T i.1) = if hi : i.1 ∈ J then ω (T i.1) else 0
    by_cases hi : i.1 ∈ J
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi]
      exact hω i fun hmem => hi (Finset.mem_filter.mpr ⟨i.2, hmem⟩)
  rw [hext act hout, hlaw J hJ]
  exact (hext id fun i hi => hi).symm

private lemma measurePreserving_act_h21 {I : Type*} (P : Measure (I → ℝ)) [IsProbabilityMeasure P]
    (act : I → I) (Tset : Set I) (hout : ∀ i, i ∉ Tset → act i ∉ Tset)
    (hzero : ∀ i, i ∉ Tset → (fun ω : I → ℝ => ω i) =ᵐ[P] 0)
    (hlaw : ∀ (J : Finset I), (∀ i ∈ J, i ∈ Tset) →
      P.map (fun ω (i : ↥J) => ω (act i.1)) = P.map (fun ω (i : ↥J) => ω i.1)) :
    MeasurePreserving (fun (ω : I → ℝ) i => ω (act i)) P P := by
  have hmeas : Measurable (fun (ω : I → ℝ) i => ω (act i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (act i)
  refine ⟨hmeas, ?_⟩
  refine IsProjectiveLimit.unique (P := fun K : Finset I => P.map K.restrict) (fun K => ?_)
    fun K => rfl
  rw [Measure.map_map (Finset.measurable_restrict K) hmeas]
  exact map_restrict_act_h21 P act Tset hout hzero hlaw K

end Projective

/-! ### The theorem -/

/-- **Tilt comparison, quantile coupling, smooth approximation of `|f|`, and equality of joint laws**
(standalone, Section 2).

1. (a) For the smear `X_f = S⁻¹ ∑_i f_i σ_i` of a finite ferromagnetic Ising model and a
 `1`-Lipschitz `g`, switching on the constant field `h_val` changes `E[g(X_f)]` by at most
 `(|h_val| / S) C_row ∑_i |f_i|`, if all row sums of the spin covariances along the tilt are at
 most `C_row`.
 (b) If `P, Q` on `ℝ` have finite first moments and `|∫ g dP - ∫ g dQ| ≤ ε` for all bounded
 `1`-Lipschitz `g`, then `P` and `Q` are the laws of two functions `X, Y` on `([0, 1], Lebesgue)`
 with `∫ |X - Y| ≤ ε`.
2. (a) If `|f x| ≤ C_f (1 + |x|) ^ (-5)`, then `g_m = √(f² + ε_m²) - ε_m` with `ε_m = 1 / (m + 1)`
 satisfies `0 ≤ g_m ≤ |f|`, vanishes where `f` does, inherits continuity and smoothness from `f`,
 and `(1 + |x|) ^ 4 |g_m x - |f x|| ≤ δ_m` for all `x`, with `δ_m → 0`.
 (b) For `0 < Δ < 3 / 4` the function `(1 + |x|) ^ (-4) (1 + |y|) ^ (-4) |x - y| ^ (-2 Δ)` is
 integrable on `ℝ³ × ℝ³` (`|·|` is the Euclidean length; the value on the diagonal is set to `0`).
3. (a) Let `X` be an almost surely linear random field and let `act g` be linear on test vectors with
 `E[exp(i X(act g f))] = E[exp(i X(f))]` for all `f`. Then `(X(act g f_i))_i` and `(X(f_i))_i` have
 the same joint law for every finite family, hence the same expectations of measurable functions.
 (b) Let `P` be a law on `I → ℝ` whose coordinates outside `Tset` vanish almost surely, and let
 `act` preserve `Tset` and its complement. If `act` preserves the joint law of every finite family
 of coordinates in `Tset`, then `ω ↦ ω ∘ act` preserves `P`. -/
theorem sec2_g1_quantile_coupling_smooth_approx_and_charfun_law_proof :
    -- Clause 1a: Lipschitz observables of a smear along a field tilt, on a finite volume
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M₀ : FiniteIsingModel V)
      (h_val S C_row : ℝ) (f : V → ℝ) (g : ℝ → ℝ),
      0 < S → 0 ≤ C_row → (∀ i, M₀.h i = 0) →
      (∀ x y : ℝ, |g x - g y| ≤ |x - y|) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        let Mt := tiltedFiniteIsing M₀ (fun _ => h_val) t
        (∀ i j : V, 0 ≤ Mt.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j))) ∧
        (∀ i : V, ∑ j : V, Mt.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ C_row)) →
      let M₁ := tiltedFiniteIsing M₀ (fun _ => h_val) 1
      let X_f : SpinConfig V → ℝ := fun σ => (1 / S) * ∑ i : V, f i * spinVal (σ i)
      |M₁.expect (fun σ => g (X_f σ)) - M₀.expect (fun σ => g (X_f σ))| ≤
        (|h_val| / S) * C_row * ∑ i : V, |f i|) ∧
    -- Clause 1b: 1D Quantile Coupling (Kantorovich-Rubinstein on `ℝ`, shared space `([0, 1], Lebesgue)`)
    (∀ (P Q : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P]
      [MeasureTheory.IsProbabilityMeasure Q] (ε : ℝ),
      0 ≤ ε →
      MeasureTheory.Integrable (fun x : ℝ => |x|) P →
      MeasureTheory.Integrable (fun x : ℝ => |x|) Q →
      (∀ g : ℝ → ℝ, (∀ x y : ℝ, |g x - g y| ≤ |x - y|) →
        (∃ M_g : ℝ, ∀ x : ℝ, |g x| ≤ M_g) →
        |∫ x, g x ∂P - ∫ x, g x ∂Q| ≤ ε) →
      let μ01 : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
      ∃ X Y : ℝ → ℝ,
        Measurable X ∧ Measurable Y ∧
        μ01.map X = P ∧ μ01.map Y = Q ∧
        ∫ u, |X u - Y u| ∂μ01 ≤ ε) ∧
    -- Clause 2: Smooth weighted approximation `g_m → |f|` in `(1 + |x|)^(-4)` norm + weight integrability
    ((∀ (f : (ℝ × ℝ × ℝ) → ℝ) (C_f : ℝ),
      0 ≤ C_f →
      (∀ x : ℝ × ℝ × ℝ,
        |f x| ≤ C_f / (1 + Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) ^ 5) →
      let g : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun m x =>
        Real.sqrt ((f x) ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2) - 1 / ((m : ℝ) + 1)
      (∀ m x, 0 ≤ g m x ∧ g m x ≤ |f x|) ∧
      (∀ m x, f x = 0 → g m x = 0) ∧
      (Continuous f → ∀ m, Continuous (g m)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) f → ∀ m, ContDiff ℝ (⊤ : ℕ∞) (g m)) ∧
      ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
        ∀ m : ℕ, ∀ x : ℝ × ℝ × ℝ,
          (1 + Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) ^ 4 * |g m x - (|f x|)| ≤ δ m) ∧
     (∀ Δ : ℝ, 0 < Δ → Δ < 3 / 4 →
      let w : (ℝ × ℝ × ℝ) → ℝ := fun x =>
        (1 + Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) ^ (-(4 : ℝ))
      let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
        let r := Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)
        if r = 0 then 0 else r ^ (-(2 * Δ))
      MeasureTheory.Integrable
        (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => w p.1 * w p.2 * K_cont p.1 p.2)
        (MeasureTheory.volume.prod MeasureTheory.volume))) ∧
    -- Clause 3a: Characteristic-functional invariance (with a.e. linearity `=ᵐ[P]`) -> equal finite-dimensional joint laws & expectations
    ((∀ {Ω Test G : Type*} [MeasurableSpace Ω]
      (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
      [AddCommGroup Test] [Module ℝ Test]
      (X : Test → Ω → ℝ) (act : G → Test → Test),
      (∀ f : Test, Measurable (X f)) →
      (∀ (a b : ℝ) (f1 f2 : Test),
        (fun ω => X (a • f1 + b • f2) ω) =ᵐ[P] (fun ω => a * X f1 ω + b * X f2 ω)) →
      (∀ (g : G) (a b : ℝ) (f1 f2 : Test),
        act g (a • f1 + b • f2) = a • act g f1 + b • act g f2) →
      (∀ (g : G) (f : Test),
        ∫ ω, Complex.exp (Complex.I * (X (act g f) ω : ℂ)) ∂P =
        ∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂P) →
      ∀ (g : G) (j : ℕ) (fs : Fin j → Test),
        P.map (fun ω (i : Fin j) => X (act g (fs i)) ω) =
          P.map (fun ω (i : Fin j) => X (fs i) ω) ∧
        ∀ (F : (Fin j → ℝ) → ℝ),
          AEMeasurable F (P.map (fun ω (i : Fin j) => X (fs i) ω)) →
          ∫ ω, F (fun i => X (act g (fs i)) ω) ∂P =
            ∫ ω, F (fun i => X (fs i) ω) ∂P) ∧
     -- Clause 3b: a relabelling of the coordinates preserves the law on `Ω = I → ℝ`
     (∀ {I : Type*} (P : @MeasureTheory.Measure (I → ℝ) MeasurableSpace.pi)
      [@MeasureTheory.IsProbabilityMeasure (I → ℝ) MeasurableSpace.pi P]
      (act : I → I) (Tset : Set I),
      (∀ i ∈ Tset, act i ∈ Tset) →
      (∀ i, i ∉ Tset → act i ∉ Tset) →
      (∀ i, i ∉ Tset → (fun ω : I → ℝ => ω i) =ᵐ[P] 0) →
      (∀ (J : Finset I), (∀ i ∈ J, i ∈ Tset) →
        P.map (fun ω (i : ↥J) => ω (act i.1)) = P.map (fun ω (i : ↥J) => ω i.1)) →
      @MeasureTheory.MeasurePreserving (I → ℝ) (I → ℝ) MeasurableSpace.pi MeasurableSpace.pi
        (fun ω i => ω (act i)) P P)) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro V _ _ M₀ h_val S C_row f g hS _ _ hg hrow
    exact tilt_lipschitz_expect_le_h21 M₀ h_val S C_row f g hS hg fun t ht => (hrow t ht).2
  · intro P Q _ _ ε _ hP hQ hKR
    exact quantile_coupling_h21 P Q ε hP hQ hKR
  · exact smooth_approx_h21
  · intro Δ h0 h1 w K_cont
    refine (integrable_weight_kernel_h21 h0 h1).congr (Eventually.of_forall fun p => ?_)
    have hK : ker_h21 Δ (p.1 - p.2) = K_cont p.1 p.2 := by
      change len_h21 (p.1 - p.2) ^ (-(2 * Δ)) =
        if len_h21 (p.1 - p.2) = 0 then 0 else len_h21 (p.1 - p.2) ^ (-(2 * Δ))
      split_ifs with hr
      · rw [hr, Real.zero_rpow (by linarith)]
      · rfl
    change wt_h21 p.1 * wt_h21 p.2 * ker_h21 Δ (p.1 - p.2) = w p.1 * w p.2 * K_cont p.1 p.2
    rw [hK]
    rfl
  · intro Ω Test G _ P _ _ _ X act hXm hX hact hchar g j fs
    have hlaw := joint_law_invariant_h21 P X act hXm hX hact hchar g j fs
    refine ⟨hlaw, fun F hF => ?_⟩
    have h1 : Measurable (fun ω (i : Fin j) => X (act g (fs i)) ω) :=
      Measurable.of_eval fun i => hXm _
    have h2 : Measurable (fun ω (i : Fin j) => X (fs i) ω) := Measurable.of_eval fun i => hXm _
    rw [← integral_map h2.aemeasurable hF.aestronglyMeasurable, ← hlaw,
      integral_map h1.aemeasurable (hlaw ▸ hF.aestronglyMeasurable)]
  · intro I P _ act Tset _ hout hzero hlaw
    exact measurePreserving_act_h21 P act Tset hout hzero hlaw

end IsingStableParticles.Proofs
