-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
import IsingStableParticles.Proofs.Wave9Group1CharFunExpMomTilt
import IsingStableParticles.Proofs.Wave10Group1QuantileApproxCharFun

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators

/-!
# Section 2, Connector D: extension of the scaling limit to all Schwartz tests

One standalone theorem, `sec2_g1_connectorD_schwartz_extension_proof`.

1. **Clause D1.** Split the pairs of `Q_N × Q_N` at `|i - j| = R`. Near pairs satisfy
 `G_c(v) ≤ C A_R (R / |v|)^(3/2)`, and the sum of `(R / |v|)^(3/2)` over `Q_R` is at most `C R³`.
 Far pairs use `A_l ≤ A_R / c_A`. The weight satisfies `∑_i w(i / R) ≤ 512 R³` (a product of
 one-dimensional telescoping sums).
2. **One estimate drives D2 and D3.** If `|f| ≤ D w`, then `(K3)` gives `E_k[(X_k f)²] ≤ C₀ D²`.
 The smooth cutoffs satisfy `|χ_n f - f| ≤ (D / (n + 1)) w`, so `ω (χ_n f)` is Cauchy in `L²(P)`,
 and the limit `X_bar f` satisfies `E_P[(ω g - X_bar f)²] ≤ C₀ E²` for every compactly supported `g`
 with `|g - f| ≤ E w`. Linearity and invariance follow by approximation.
3. **Limits.** Characteristic functions are `L²`-Lipschitz, so the limits `k → ∞` and `n → ∞` can be
 exchanged. Moments follow from `charFun_expMom_to_moments_var_logLaplace_proof`. Applied a second
 time along `n → ∞`, with uniform exponential moments from `(2.1)`, the same theorem gives
 `(2.1)`, `(2.2)` and the mean.
-/

/-! ### Lattice boxes, mesh points and the weight `(1 + |x|)^(-4)` -/

/-- Euclidean length on `ℝ × ℝ × ℝ` (whose Mathlib norm is the maximum norm). -/
private noncomputable def len_h26 (x : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)

/-- The weight `(1 + |x|)^(-4)`. -/
private noncomputable def wt_h26 (x : ℝ × ℝ × ℝ) : ℝ := (1 + len_h26 x) ^ (-(4 : ℝ))

/-- The mesh point `i / R`. -/
private noncomputable def pt_h26 (R : ℕ) (i : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ :=
  ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))

/-- The cube `Q_r(0)` of `ℤ³`. -/
private def box_h26 (r : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (0 - (r : ℤ)) (0 + (r : ℤ)) ×ˢ Finset.Icc (0 - (r : ℤ)) (0 + (r : ℤ)) ×ˢ
    Finset.Icc (0 - (r : ℤ)) (0 + (r : ℤ))

private lemma mem_box_h26 {r : ℕ} {i : ℤ × ℤ × ℤ} :
    i ∈ box_h26 r ↔ i.1.natAbs ≤ r ∧ i.2.1.natAbs ≤ r ∧ i.2.2.natAbs ≤ r := by
  simp only [box_h26, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma tendsto_box_h26 : Tendsto box_h26 atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun a b hab i hi => ?_) fun i => ?_
  · rw [mem_box_h26] at hi ⊢
    exact ⟨hi.1.trans hab, hi.2.1.trans hab, hi.2.2.trans hab⟩
  · refine ⟨max i.1.natAbs (max i.2.1.natAbs i.2.2.natAbs), ?_⟩
    rw [mem_box_h26]
    omega

private lemma len_nonneg_h26 (x : ℝ × ℝ × ℝ) : 0 ≤ len_h26 x := Real.sqrt_nonneg _

private lemma abs_le_len_h26 (x : ℝ × ℝ × ℝ) :
    |x.1| ≤ len_h26 x ∧ |x.2.1| ≤ len_h26 x ∧ |x.2.2| ≤ len_h26 x := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [len_h26]
    apply Real.abs_le_sqrt
    nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2]

private lemma norm_le_len_h26 (x : ℝ × ℝ × ℝ) : ‖x‖ ≤ len_h26 x := by
  obtain ⟨h1, h2, h3⟩ := abs_le_len_h26 x
  exact max_le h1 (max_le h2 h3)

private lemma len_le_norm_h26 (x : ℝ × ℝ × ℝ) : len_h26 x ≤ 2 * ‖x‖ := by
  have h1 : |x.1| ≤ ‖x‖ := le_max_left _ _
  have h2 : |x.2.1| ≤ ‖x‖ := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : |x.2.2| ≤ ‖x‖ := (le_max_right _ _).trans (le_max_right _ _)
  rw [len_h26]
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2, sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2,
    sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2, sq_nonneg ‖x‖]

private lemma one_add_len_pos_h26 (x : ℝ × ℝ × ℝ) : 0 < 1 + len_h26 x := by
  linarith [len_nonneg_h26 x]

private lemma wt_eq_h26 (x : ℝ × ℝ × ℝ) : wt_h26 x = ((1 + len_h26 x) ^ 4)⁻¹ := by
  rw [wt_h26, Real.rpow_neg (one_add_len_pos_h26 x).le]
  norm_cast

private lemma wt_pos_h26 (x : ℝ × ℝ × ℝ) : 0 < wt_h26 x :=
  Real.rpow_pos_of_pos (one_add_len_pos_h26 x) _

private lemma wt_le_one_h26 (x : ℝ × ℝ × ℝ) : wt_h26 x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [len_nonneg_h26 x]) (by norm_num)

private lemma continuous_wt_h26 : Continuous wt_h26 := by
  have h : wt_h26 = fun x => ((1 + len_h26 x) ^ 4)⁻¹ := funext wt_eq_h26
  rw [h]
  have hl : Continuous len_h26 := by unfold len_h26; fun_prop
  exact ((continuous_const.add hl).pow 4).inv₀ fun x => (pow_pos (one_add_len_pos_h26 x) 4).ne'

/-! ### Lattice sums -/

private lemma sum_Icc_natAbs_le_h26 (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (N : ℕ) :
    ∑ a ∈ Finset.Icc (0 - (N : ℤ)) (0 + (N : ℤ)), g a.natAbs ≤
      2 * ∑ n ∈ Finset.range (N + 1), g n := by
  have hsub : Finset.Icc (0 - (N : ℤ)) (0 + (N : ℤ)) ⊆
      (Finset.range (N + 1)).image (fun n : ℕ => (n : ℤ)) ∪
        (Finset.range (N + 1)).image (fun n : ℕ => -(n : ℤ)) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases Int.natAbs_eq a with h | h
    · exact Or.inl ⟨a.natAbs, Finset.mem_range.2 (by omega), h.symm⟩
    · exact Or.inr ⟨a.natAbs, Finset.mem_range.2 (by omega), h.symm⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg _).trans ?_
  have hu : ∀ s t : Finset ℤ, ∑ a ∈ s ∪ t, g a.natAbs ≤
      ∑ a ∈ s, g a.natAbs + ∑ a ∈ t, g a.natAbs := fun s t => by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hg _)
  refine (hu _ _).trans_eq ?_
  rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat_inj.1 h),
    Finset.sum_image (fun _ _ _ _ h => Int.ofNat_inj.1 (neg_injective h)), two_mul]
  simp only [Int.natAbs_natCast, Int.natAbs_neg]

private lemma sum_box_prod_h26 (g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ box_h26 N, g i.1.natAbs * g i.2.1.natAbs * g i.2.2.natAbs =
      (∑ a ∈ Finset.Icc (0 - (N : ℤ)) (0 + (N : ℤ)), g a.natAbs) ^ 3 := by
  rw [box_h26, Finset.sum_product]
  simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private lemma sum_box_prod_le_h26 (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (N : ℕ) {B : ℝ}
    (hB : ∑ n ∈ Finset.range (N + 1), g n ≤ B) :
    ∑ i ∈ box_h26 N, g i.1.natAbs * g i.2.1.natAbs * g i.2.2.natAbs ≤ (2 * B) ^ 3 := by
  rw [sum_box_prod_h26]
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hg _) ?_ 3
  exact (sum_Icc_natAbs_le_h26 g hg N).trans (mul_le_mul_of_nonneg_left hB (by norm_num))

/-- One telescoping step for `∑ (1 + n / R)^(-4/3)`. -/
private lemma rpow_step_h26 {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (v - u) * v ^ (-(4 / 3 : ℝ)) ≤ 3 * (u ^ (-(1 / 3 : ℝ)) - v ^ (-(1 / 3 : ℝ))) := by
  have hv : 0 < v := hu.trans_le huv
  have hcube : ∀ y : ℝ, 0 < y → y * (y ^ (-(1 / 3 : ℝ))) ^ 3 = 1 := fun y hy => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hy.ne']
  have hfour : v ^ (-(4 / 3 : ℝ)) = (v ^ (-(1 / 3 : ℝ))) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    norm_num
  have hpq : v ^ (-(1 / 3 : ℝ)) ≤ u ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hu huv (by norm_num)
  have hq : 0 < v ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hv _
  have h1 := hcube u hu
  have h2 := hcube v hv
  rw [hfour]
  generalize u ^ (-(1 / 3 : ℝ)) = pp at hpq h1 ⊢
  generalize v ^ (-(1 / 3 : ℝ)) = qq at hpq hq h2 ⊢
  have hp : 0 < pp := hq.trans_le hpq
  have key : (v - u) * qq ^ 4 = u * qq * (pp - qq) * (pp ^ 2 + pp * qq + qq ^ 2) := by
    linear_combination qq * h2 - qq * h1
  have hb : u * qq * (pp - qq) * (pp ^ 2 + pp * qq + qq ^ 2) ≤
      u * pp * (pp - qq) * (3 * pp ^ 2) := by
    have hd : 0 ≤ pp - qq := sub_nonneg.2 hpq
    gcongr
    nlinarith
  calc (v - u) * qq ^ 4 ≤ u * pp * (pp - qq) * (3 * pp ^ 2) := key ▸ hb
    _ = 3 * (pp - qq) := by linear_combination 3 * (pp - qq) * h1

/-- The one-dimensional profile `(1 + n / R)^(-4/3)`. -/
private noncomputable def prof_h26 (R n : ℕ) : ℝ := (1 + (n : ℝ) / (R : ℝ)) ^ (-(4 / 3 : ℝ))

private lemma prof_nonneg_h26 (R n : ℕ) : 0 ≤ prof_h26 R n :=
  Real.rpow_nonneg (by positivity) _

private lemma sum_prof_le_h26 {R : ℕ} (hR : 1 ≤ R) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), prof_h26 R n ≤ 4 * R := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hind : ∀ m : ℕ, ∑ n ∈ Finset.range (m + 1), prof_h26 R n ≤
      1 + 3 * R * (1 - (1 + (m : ℝ) / R) ^ (-(1 / 3 : ℝ))) := by
    intro m
    induction m with
    | zero => simp [prof_h26]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep := rpow_step_h26 (u := 1 + (m : ℝ) / R) (v := 1 + ((m + 1 : ℕ) : ℝ) / R)
        (by positivity) (by gcongr; exact Nat.le_succ m)
      have hdiff : (1 + ((m + 1 : ℕ) : ℝ) / R) - (1 + (m : ℝ) / R) = 1 / R := by
        push_cast
        ring
      rw [hdiff] at hstep
      have h2 := mul_le_mul_of_nonneg_left hstep hR0.le
      rw [← mul_assoc, mul_one_div_cancel hR0.ne', one_mul] at h2
      change _ + (1 + ((m + 1 : ℕ) : ℝ) / R) ^ (-(4 / 3 : ℝ)) ≤ _
      linarith
  have hpos : 0 ≤ (1 + (N : ℝ) / R) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by positivity) _
  nlinarith [hind N, mul_nonneg hR0.le hpos]

private lemma wt_pt_le_h26 (R : ℕ) (i : ℤ × ℤ × ℤ) :
    wt_h26 (pt_h26 R i) ≤
      prof_h26 R i.1.natAbs * prof_h26 R i.2.1.natAbs * prof_h26 R i.2.2.natAbs := by
  obtain ⟨h1, h2, h3⟩ := abs_le_len_h26 (pt_h26 R i)
  have hpos := one_add_len_pos_h26 (pt_h26 R i)
  have hstep : ∀ a : ℤ, |(a : ℝ) / (R : ℝ)| ≤ len_h26 (pt_h26 R i) →
      (1 + len_h26 (pt_h26 R i)) ^ (-(4 / 3 : ℝ)) ≤ prof_h26 R a.natAbs := fun a ha => by
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    rw [abs_div, Nat.abs_cast] at ha
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith
  have hsplit : wt_h26 (pt_h26 R i) = (1 + len_h26 (pt_h26 R i)) ^ (-(4 / 3 : ℝ)) *
      (1 + len_h26 (pt_h26 R i)) ^ (-(4 / 3 : ℝ)) *
      (1 + len_h26 (pt_h26 R i)) ^ (-(4 / 3 : ℝ)) := by
    rw [wt_h26, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
    norm_num
  have hn : 0 ≤ (1 + len_h26 (pt_h26 R i)) ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg hpos.le _
  rw [hsplit]
  exact mul_le_mul (mul_le_mul (hstep _ h1) (hstep _ h2) hn (prof_nonneg_h26 _ _)) (hstep _ h3) hn
    (mul_nonneg (prof_nonneg_h26 _ _) (prof_nonneg_h26 _ _))

private lemma sum_box_wt_le_h26 {R : ℕ} (hR : 1 ≤ R) (N : ℕ) :
    ∑ i ∈ box_h26 N, wt_h26 (pt_h26 R i) ≤ 512 * (R : ℝ) ^ 3 := by
  refine (Finset.sum_le_sum fun i _ => wt_pt_le_h26 R i).trans ?_
  refine (sum_box_prod_le_h26 _ (prof_nonneg_h26 R) N (sum_prof_le_h26 hR N)).trans_eq ?_
  ring

private lemma sum_wt_le_h26 {R : ℕ} (hR : 1 ≤ R) (s : Finset (ℤ × ℤ × ℤ)) :
    ∑ i ∈ s, wt_h26 (pt_h26 R i) ≤ 512 * (R : ℝ) ^ 3 := by
  obtain ⟨N, hN⟩ := (tendsto_box_h26.eventually (eventually_ge_atTop s)).exists
  exact (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => (wt_pos_h26 _).le).trans
    (sum_box_wt_le_h26 hR N)

private lemma summable_wt_h26 {R : ℕ} (hR : 1 ≤ R) :
    Summable fun i => wt_h26 (pt_h26 R i) :=
  summable_of_sum_le (fun _ => (wt_pos_h26 _).le) (sum_wt_le_h26 hR)

/-! ### Clause D1: the weighted double sum of the pair function -/

/-- The one-dimensional near profile `√(R / max 1 n)`. -/
private noncomputable def near_h26 (R n : ℕ) : ℝ := Real.sqrt ((R : ℝ) / ((max 1 n : ℕ) : ℝ))

private lemma sum_near_le_h26 {R : ℕ} (hR : 1 ≤ R) :
    ∑ n ∈ Finset.range (R + 1), near_h26 R n ≤ 3 * R := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.2 (by linarith)
  have hind : ∀ m : ℕ, ∑ n ∈ Finset.range (m + 1), near_h26 R n ≤
      Real.sqrt R * (1 + 2 * Real.sqrt m) := by
    intro m
    induction m with
    | zero => simp [near_h26]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hmax : max 1 (m + 1) = m + 1 := by omega
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hs1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hm1
      have hs2 : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have hs0 : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
      have hsq1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by
        rw [Real.sq_sqrt hm1.le]; push_cast; ring
      have hsq0 : Real.sqrt (m : ℝ) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
      have hinv : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
          2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
        rw [div_le_iff₀ hs1]
        nlinarith
      have hterm : near_h26 R (m + 1) = Real.sqrt R * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
        rw [near_h26, hmax, Real.sqrt_div (by linarith), mul_one_div]
      rw [hterm]
      nlinarith [mul_le_mul_of_nonneg_left hinv hsR.le]
  have h := hind R
  have hsq : Real.sqrt (R : ℝ) * Real.sqrt R = R := Real.mul_self_sqrt (by linarith)
  have hle : Real.sqrt (R : ℝ) ≤ R := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  nlinarith

/-- Pointwise bound of the pair function: near part plus far part. -/
private lemma pair_le_h26 {C_G c_A C_A p_minus p_plus : ℝ} (hCG : 0 < C_G) (hcA : 0 < c_A)
    (hCA : 0 < C_A) (hpm : 0 < p_minus) (hpp : p_plus < 3 / 2) {R : ℕ} (hR : 1 ≤ R)
    {A : ℕ → ℝ} {G_c : (ℤ × ℤ × ℤ) → ℝ} (hA : ∀ l : ℕ, 1 ≤ l → 0 < A l)
    (hG : ∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧
      G_c v ≤ C_G * A (max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))))
    (hratio : ∀ l L : ℕ, 1 ≤ l → l ≤ L →
      c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
      A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) (v : ℤ × ℤ × ℤ) :
    G_c v ≤ C_G * A R * (C_A * (if v ∈ box_h26 R then
      near_h26 R v.1.natAbs * near_h26 R v.2.1.natAbs * near_h26 R v.2.2.natAbs else 0) +
        1 / c_A) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hAR := hA R hR
  obtain ⟨l, hl⟩ : ∃ l, l = max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)) := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by omega
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hAl := hA l hl1
  have hGv := (hG v).2
  rw [← hl] at hGv
  by_cases hv : v ∈ box_h26 R
  · rw [ite_eq_left hv]
    rw [mem_box_h26] at hv
    have hlR : l ≤ R := by omega
    have h1 := (div_le_iff₀ hAR).1 (hratio l R hl1 hlR).2
    have hq1 : 1 ≤ (R : ℝ) / l := by
      rw [one_le_div hl0]
      exact_mod_cast hlR
    have hq0 : 0 ≤ (R : ℝ) / l := by linarith
    have h2 : ((R : ℝ) / l) ^ p_plus ≤ Real.sqrt ((R : ℝ) / l) * Real.sqrt ((R : ℝ) / l) *
        Real.sqrt ((R : ℝ) / l) := by
      refine (Real.rpow_le_rpow_of_exponent_le hq1 hpp.le).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
      norm_num
    have h3 : ∀ n : ℕ, n ≤ l → Real.sqrt ((R : ℝ) / l) ≤ near_h26 R n := fun n hn => by
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hR0.le (by positivity) ?_)
      exact_mod_cast (max_le hl1 hn)
    have hs : 0 ≤ Real.sqrt ((R : ℝ) / l) := Real.sqrt_nonneg _
    have hn : ∀ n, 0 ≤ near_h26 R n := fun n => Real.sqrt_nonneg _
    have h4 : ((R : ℝ) / l) ^ p_plus ≤
        near_h26 R v.1.natAbs * near_h26 R v.2.1.natAbs * near_h26 R v.2.2.natAbs :=
      h2.trans (mul_le_mul (mul_le_mul (h3 _ (by omega)) (h3 _ (by omega)) hs (hn _))
        (h3 _ (by omega)) hs (mul_nonneg (hn _) (hn _)))
    calc G_c v ≤ C_G * A l := hGv
      _ ≤ C_G * (C_A * ((R : ℝ) / l) ^ p_plus * A R) := by gcongr
      _ ≤ C_G * (C_A * (near_h26 R v.1.natAbs * near_h26 R v.2.1.natAbs *
            near_h26 R v.2.2.natAbs) * A R) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ C_G * A R * (1 / c_A) := by positivity
        linarith
  · rw [ite_eq_right hv, mul_zero, zero_add]
    rw [mem_box_h26] at hv
    have hRl : R ≤ l := by omega
    have h1 := (hratio R l hR hRl).1
    have hq1 : 1 ≤ ((l : ℝ) / R) ^ p_minus := by
      refine Real.one_le_rpow ?_ hpm.le
      rw [one_le_div hR0]
      exact_mod_cast hRl
    have h2 : c_A ≤ A R / A l := (le_mul_of_one_le_right hcA.le hq1).trans h1
    rw [le_div_iff₀ hAl] at h2
    have h3 : A l ≤ A R * (1 / c_A) := by
      rw [mul_one_div, le_div_iff₀ hcA]
      linarith
    calc G_c v ≤ C_G * A l := hGv
      _ ≤ C_G * (A R * (1 / c_A)) := by gcongr
      _ = _ := by ring

private lemma clauseD1_h26 (C_G c_A C_A p_minus p_plus c_s : ℝ)
    (hCG : 0 < C_G) (hcA : 0 < c_A) (hCA : 0 < C_A) (hpm : 0 < p_minus)
    (hpp : p_plus < 3 / 2) (hcs : 0 < c_s) :
    ∃ M_K : ℝ, 0 ≤ M_K ∧
      ∀ (R N : ℕ) (A : ℕ → ℝ) (s_R : ℝ) (G_c : (ℤ × ℤ × ℤ) → ℝ),
        1 ≤ R → 0 < s_R →
        (∀ l : ℕ, 1 ≤ l → 0 < A l) →
        (∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧
          G_c v ≤ C_G * A (max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)))) →
        (∀ l L : ℕ, 1 ≤ l → l ≤ L →
          c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
          A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) →
        c_s * (R : ℝ) ^ 3 * Real.sqrt (A R) ≤ s_R →
        (1 / s_R ^ 2) * ∑ i ∈ box_h26 N, ∑ j ∈ box_h26 N,
          wt_h26 (pt_h26 R i) * wt_h26 (pt_h26 R j) * G_c (i - j) ≤ M_K := by
  refine ⟨C_G * (C_A * 216 * 512 + 512 ^ 2 / c_A) / c_s ^ 2, by positivity, ?_⟩
  intro R N A s_R G_c hR hs hA hG hratio hsR
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hAR := hA R hR
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ × ℤ × ℤ → ℝ, Q = fun v => if v ∈ box_h26 R then
      near_h26 R v.1.natAbs * near_h26 R v.2.1.natAbs * near_h26 R v.2.2.natAbs else 0 := ⟨_, rfl⟩
  have hnear : ∀ n, 0 ≤ near_h26 R n := fun n => Real.sqrt_nonneg _
  have hQ0 : ∀ v, 0 ≤ Q v := fun v => by
    rw [hQ]
    dsimp only
    split_ifs
    · exact mul_nonneg (mul_nonneg (hnear _) (hnear _)) (hnear _)
    · exact le_rfl
  have hQout : ∀ v ∉ box_h26 R, Q v = 0 := fun v hv => by rw [hQ]; exact ite_eq_right hv
  have hQsum : ∑ v ∈ box_h26 R, Q v ≤ 216 * (R : ℝ) ^ 3 := by
    have h1 : ∑ v ∈ box_h26 R, Q v = ∑ v ∈ box_h26 R,
        near_h26 R v.1.natAbs * near_h26 R v.2.1.natAbs * near_h26 R v.2.2.natAbs :=
      Finset.sum_congr rfl fun v hv => by rw [hQ]; exact ite_eq_left hv
    rw [h1]
    refine (sum_box_prod_le_h26 _ hnear R (sum_near_le_h26 hR)).trans_eq ?_
    ring
  have hQsummable : Summable Q := summable_of_ne_finset_zero (s := box_h26 R) hQout
  have hQshift : ∀ i, ∑ j ∈ box_h26 N, Q (i - j) ≤ 216 * (R : ℝ) ^ 3 := fun i => by
    have hsm : Summable fun j => Q (i - j) := (Equiv.subLeft i).summable_iff.2 hQsummable
    calc ∑ j ∈ box_h26 N, Q (i - j) ≤ ∑' j, Q (i - j) := hsm.sum_le_tsum _ fun _ _ => hQ0 _
      _ = ∑' v, Q v := (Equiv.subLeft i).tsum_eq Q
      _ = ∑ v ∈ box_h26 R, Q v := tsum_eq_sum hQout
      _ ≤ _ := hQsum
  have hW := sum_box_wt_le_h26 hR N
  have hW0 : 0 ≤ ∑ i ∈ box_h26 N, wt_h26 (pt_h26 R i) :=
    Finset.sum_nonneg fun _ _ => (wt_pos_h26 _).le
  have hpt : ∀ i j, wt_h26 (pt_h26 R i) * wt_h26 (pt_h26 R j) * G_c (i - j) ≤
      C_G * A R * (C_A * (wt_h26 (pt_h26 R i) * Q (i - j)) +
        1 / c_A * (wt_h26 (pt_h26 R i) * wt_h26 (pt_h26 R j))) := fun i j => by
    have h1 := pair_le_h26 hCG hcA hCA hpm hpp hR hA hG hratio (i - j)
    have h2 : G_c (i - j) ≤ C_G * A R * (C_A * Q (i - j) + 1 / c_A) := by rw [hQ]; exact h1
    have hi := wt_pos_h26 (pt_h26 R i)
    have hj := wt_pos_h26 (pt_h26 R j)
    have hj1 := wt_le_one_h26 (pt_h26 R j)
    have hq := hQ0 (i - j)
    calc _ ≤ wt_h26 (pt_h26 R i) * wt_h26 (pt_h26 R j) *
          (C_G * A R * (C_A * Q (i - j) + 1 / c_A)) := by gcongr
      _ = C_G * A R * (C_A * (wt_h26 (pt_h26 R i) * Q (i - j)) * wt_h26 (pt_h26 R j) +
          1 / c_A * (wt_h26 (pt_h26 R i) * wt_h26 (pt_h26 R j))) := by ring
      _ ≤ _ := by
        have h3 : C_A * (wt_h26 (pt_h26 R i) * Q (i - j)) * wt_h26 (pt_h26 R j) ≤
            C_A * (wt_h26 (pt_h26 R i) * Q (i - j)) := mul_le_of_le_one_right (by positivity) hj1
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsum : ∑ i ∈ box_h26 N, ∑ j ∈ box_h26 N,
      wt_h26 (pt_h26 R i) * wt_h26 (pt_h26 R j) * G_c (i - j) ≤
      C_G * A R * ((C_A * 216 * 512 + 512 ^ 2 / c_A) * (R : ℝ) ^ 6) := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j).trans ?_
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have hfirst : ∑ i ∈ box_h26 N, wt_h26 (pt_h26 R i) * ∑ j ∈ box_h26 N, Q (i - j) ≤
        512 * (R : ℝ) ^ 3 * (216 * (R : ℝ) ^ 3) := by
      refine (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hQshift i) (wt_pos_h26 _).le).trans ?_
      rw [← Finset.sum_mul]
      gcongr
    have hsecond : (∑ i ∈ box_h26 N, wt_h26 (pt_h26 R i)) * ∑ i ∈ box_h26 N, wt_h26 (pt_h26 R i) ≤
        512 * (R : ℝ) ^ 3 * (512 * (R : ℝ) ^ 3) := by gcongr
    calc _ ≤ C_G * A R * (C_A * (512 * (R : ℝ) ^ 3 * (216 * (R : ℝ) ^ 3)) +
          1 / c_A * (512 * (R : ℝ) ^ 3 * (512 * (R : ℝ) ^ 3))) := by gcongr
      _ = _ := by ring
  have hs2 : c_s ^ 2 * ((R : ℝ) ^ 6 * A R) ≤ s_R ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsR 2
    rw [mul_pow, Real.sq_sqrt hAR.le] at h1
    calc _ = (c_s * (R : ℝ) ^ 3) ^ 2 * A R := by ring
      _ ≤ _ := h1
  rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ C_G * A R * ((C_A * 216 * 512 + 512 ^ 2 / c_A) * (R : ℝ) ^ 6) * c_s ^ 2 := by gcongr
    _ = C_G * (C_A * 216 * 512 + 512 ^ 2 / c_A) * (c_s ^ 2 * ((R : ℝ) ^ 6 * A R)) := by ring
    _ ≤ _ := by gcongr

/-! ### Smooth cutoffs of Schwartz functions -/

/-- A smooth bump equal to `1` on `‖x‖ ≤ n + 1` and to `0` off `‖x‖ < n + 2`. -/
private noncomputable def bump_h26 (n : ℕ) : ContDiffBump (0 : ℝ × ℝ × ℝ) :=
  ⟨(n : ℝ) + 1, (n : ℝ) + 2, Nat.cast_add_one_pos n, add_lt_add_right one_lt_two (n : ℝ)⟩

private lemma cut_compact_aux_h26 (n : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    HasCompactSupport (fun x => bump_h26 n x * f x) :=
  (bump_h26 n).hasCompactSupport.mul_right

private lemma cut_smooth_aux_h26 (n : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => bump_h26 n x * f x) :=
  (bump_h26 n).contDiff.mul f.smooth'

/-- The cutoff `f_n = χ_n f`, as a Schwartz function. -/
private noncomputable def cut_h26 (n : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    SchwartzMap (ℝ × ℝ × ℝ) ℝ :=
  (cut_compact_aux_h26 n f).toSchwartzMap (cut_smooth_aux_h26 n f)

private lemma cut_apply_h26 (n : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (x : ℝ × ℝ × ℝ) :
    cut_h26 n f x = bump_h26 n x * f x := rfl

private lemma cut_compact_h26 (n : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    HasCompactSupport (cut_h26 n f) := cut_compact_aux_h26 n f

private lemma abs_cut_le_h26 (n : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (x : ℝ × ℝ × ℝ) :
    |cut_h26 n f x| ≤ |f x| := by
  rw [cut_apply_h26, abs_mul, abs_of_nonneg (bump_h26 n).nonneg]
  exact mul_le_of_le_one_left (abs_nonneg _) (bump_h26 n).le_one

private lemma cut_linear_h26 (n : ℕ) (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    cut_h26 n (a • f + b • g) = a • cut_h26 n f + b • cut_h26 n g := by
  ext x
  simp only [cut_apply_h26, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma cut_smul_h26 (n : ℕ) (a : ℝ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    cut_h26 n (a • f) = a • cut_h26 n f := by
  ext x
  simp only [cut_apply_h26, smul_apply, smul_eq_mul]
  ring

private lemma exists_decay_h26 (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |f x| ≤ D / (1 + len_h26 x) ^ 5 := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ 5 * ((Finset.Iic ((5, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f := ⟨_, rfl⟩
  have h : ∀ x, (1 + ‖x‖) ^ 5 * |f x| ≤ D := fun x => by
    have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 0)) (k := 5) (n := 0)
      le_rfl le_rfl f x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    rw [hD]
    exact h1
  have hD0 : 0 ≤ D := (by positivity : (0 : ℝ) ≤ (1 + ‖(0 : ℝ × ℝ × ℝ)‖) ^ 5 * |f 0|).trans (h 0)
  refine ⟨2 ^ 5 * D, by positivity, fun x => ?_⟩
  have hl := one_add_len_pos_h26 x
  rw [le_div_iff₀ (by positivity)]
  have h2 : (1 + len_h26 x) ^ 5 ≤ (2 * (1 + ‖x‖)) ^ 5 :=
    pow_le_pow_left₀ hl.le (by linarith [len_le_norm_h26 x]) 5
  calc |f x| * (1 + len_h26 x) ^ 5 ≤ |f x| * (2 * (1 + ‖x‖)) ^ 5 := by gcongr
    _ = 2 ^ 5 * ((1 + ‖x‖) ^ 5 * |f x|) := by ring
    _ ≤ 2 ^ 5 * D := by gcongr; exact h x

private lemma dom_of_decay_h26 {f : (ℝ × ℝ × ℝ) → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x, |f x| ≤ D / (1 + len_h26 x) ^ 5) (x : ℝ × ℝ × ℝ) : |f x| ≤ D * wt_h26 x := by
  refine (h x).trans ?_
  rw [wt_eq_h26, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hD (pow_pos (one_add_len_pos_h26 x) 4)
    (pow_le_pow_right₀ (by linarith [len_nonneg_h26 x]) (by norm_num))

private lemma cut_sub_le_h26 {f : SchwartzMap (ℝ × ℝ × ℝ) ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x, |f x| ≤ D / (1 + len_h26 x) ^ 5) (n : ℕ) (x : ℝ × ℝ × ℝ) :
    |cut_h26 n f x - f x| ≤ D / ((n : ℝ) + 1) * wt_h26 x := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases le_or_gt ‖x‖ ((n : ℝ) + 1) with hx | hx
  · have h1 : bump_h26 n x = 1 :=
      (bump_h26 n).one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hx)
    rw [cut_apply_h26, h1, one_mul, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (wt_pos_h26 x).le
  · have hl := one_add_len_pos_h26 x
    have h1 : |cut_h26 n f x - f x| ≤ |f x| := by
      have h2 : cut_h26 n f x - f x = -((1 - bump_h26 n x) * f x) := by rw [cut_apply_h26]; ring
      have h3 := (bump_h26 n).nonneg (x := x)
      have h4 := (bump_h26 n).le_one (x := x)
      rw [h2, abs_neg, abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    refine (h1.trans (h x)).trans ?_
    rw [wt_eq_h26, ← div_eq_mul_inv, div_div]
    refine div_le_div_of_nonneg_left hD (by positivity) ?_
    rw [pow_succ' _ 4]
    have h5 : (n : ℝ) + 1 ≤ 1 + len_h26 x := by linarith [norm_le_len_h26 x]
    gcongr

private lemma isAddHaar_h26 : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := by
  have h2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  exact inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))).IsAddHaarMeasure

private lemma integrable_schwartz_h26 (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    Integrable (fun x => f x) (volume : Measure (ℝ × ℝ × ℝ)) := by
  have := isAddHaar_h26
  exact f.integrable

private lemma integrable_sq_schwartz_h26 (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    Integrable (fun x => f x ^ 2) (volume : Measure (ℝ × ℝ × ℝ)) := by
  have := isAddHaar_h26
  exact (f.memLp 2).integrable_sq

private lemma exists_cut_h26 (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ (∀ x, |f x| ≤ D * wt_h26 x) ∧
      ∀ (n : ℕ) (x : ℝ × ℝ × ℝ), |cut_h26 n f x - f x| ≤ D / ((n : ℝ) + 1) * wt_h26 x := by
  obtain ⟨D, hD, h⟩ := exists_decay_h26 f
  exact ⟨D, hD, dom_of_decay_h26 hD h, cut_sub_le_h26 hD h⟩

private lemma tendsto_div_succ_h26 (D : ℝ) :
    Tendsto (fun n : ℕ => D / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat D |>.comp (tendsto_add_atTop_nat 1) |>.congr fun n => by
    simp

/-! ### `L²` estimates on a probability space -/

section Prob

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma norm_toLp_sq_h26 {U : Ω → ℝ} (hU : MemLp U 2 P) :
    ‖hU.toLp U‖ ^ 2 = ∫ ω, U ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hU.coeFn_toLp] with ω hω
  rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma integral_abs_le_h26 {U : Ω → ℝ} (hU : MemLp U 2 P) {E : ℝ}
    (h : ∫ ω, U ω ^ 2 ∂P ≤ E) : ∫ ω, |U ω| ∂P ≤ Real.sqrt E := by
  have hA : MemLp (fun ω => |U ω|) 2 P := hU.abs
  have h1 := ProbabilityTheory.variance_nonneg (fun ω => |U ω|) P
  rw [ProbabilityTheory.variance_eq_sub hA] at h1
  have h2 : (∫ ω, ((fun ω => |U ω|) ^ 2) ω ∂P) = ∫ ω, U ω ^ 2 ∂P :=
    integral_congr_ae (ae_of_all _ fun ω => sq_abs _)
  rw [h2] at h1
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma norm_exp_sub_exp_le_h26 (u v : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ))‖ ≤ |u - v| := by
  have h : Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ)) =
      Complex.exp (Complex.I * (v : ℂ)) *
        (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma integrable_exp_I_h26 {U : Ω → ℝ} (hU : AEStronglyMeasurable U P) :
    Integrable (fun ω => Complex.exp (Complex.I * (U ω : ℂ))) P := by
  refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => ?_)
  · exact (by fun_prop : Continuous fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
      |>.comp_aestronglyMeasurable hU
  · rw [Complex.norm_exp_I_mul_ofReal]

/-- Characteristic functions are `L²`-Lipschitz. -/
private lemma charFun_sub_le_h26 {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) {E : ℝ}
    (h : ∫ ω, (U ω - V ω) ^ 2 ∂P ≤ E) :
    ‖(∫ ω, Complex.exp (Complex.I * (U ω : ℂ)) ∂P) - ∫ ω, Complex.exp (Complex.I * (V ω : ℂ)) ∂P‖ ≤
      Real.sqrt E := by
  have hUV : MemLp (fun ω => U ω - V ω) 2 P := hU.sub hV
  rw [← integral_sub (integrable_exp_I_h26 hU.aestronglyMeasurable)
    (integrable_exp_I_h26 hV.aestronglyMeasurable)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hUV.abs.integrable one_le_two) (ae_of_all _ fun ω => norm_exp_sub_exp_le_h26 _ _)).trans ?_
  exact integral_abs_le_h26 hUV h

omit [IsProbabilityMeasure P] in
private lemma ae_eq_of_sq_h26 {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (h : ∫ ω, (U ω - V ω) ^ 2 ∂P ≤ 0) : U =ᵐ[P] V := by
  have hUV : MemLp (fun ω => U ω - V ω) 2 P := hU.sub hV
  have h0 : (fun ω => (U ω - V ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hUV.integrable_sq).1
      (le_antisymm h (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [h0] with ω hω
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)

omit [IsProbabilityMeasure P] in
/-- **`L²` extension.** A field on compactly supported tests with a weighted-sup `L²` bound extends
to all Schwartz functions with the same bound. -/
private lemma extension_h26 (W : SchwartzMap (ℝ × ℝ × ℝ) ℝ → Ω → ℝ) {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hWm : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, HasCompactSupport f → MemLp (W f) 2 P)
    (hWd : ∀ (g1 g2 : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (E : ℝ), HasCompactSupport g1 →
      HasCompactSupport g2 → (∀ x, |g1 x - g2 x| ≤ E * wt_h26 x) →
        ∫ ω, (W g1 ω - W g2 ω) ^ 2 ∂P ≤ C0 * E ^ 2) :
    ∃ X : SchwartzMap (ℝ × ℝ × ℝ) ℝ → Ω → ℝ, (∀ f, MemLp (X f) 2 P) ∧
      ∀ (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (E : ℝ), HasCompactSupport g →
        (∀ x, |g x - f x| ≤ E * wt_h26 x) → ∫ ω, (W g ω - X f ω) ^ 2 ∂P ≤ C0 * E ^ 2 := by
  have hnorm : ∀ (g1 g2 : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (E : ℝ) (h1 : HasCompactSupport g1)
      (h2 : HasCompactSupport g2), (∀ x, |g1 x - g2 x| ≤ E * wt_h26 x) →
      ‖(hWm g1 h1).toLp (W g1) - (hWm g2 h2).toLp (W g2)‖ ≤ Real.sqrt C0 * E := by
    intro g1 g2 E h1 h2 h
    have hE : 0 ≤ E := by
      have h3 := (abs_nonneg _).trans (h 0)
      exact nonneg_of_mul_nonneg_left h3 (wt_pos_h26 0)
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [← MemLp.toLp_sub, norm_toLp_sq_h26, mul_pow, Real.sq_sqrt hC0]
    exact hWd g1 g2 E h1 h2 h
  have hex : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, ∃ F : Lp ℝ 2 P,
      ∀ (g : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (E : ℝ) (hg : HasCompactSupport g),
        (∀ x, |g x - f x| ≤ E * wt_h26 x) → ‖(hWm g hg).toLp (W g) - F‖ ≤ Real.sqrt C0 * E := by
    intro f
    obtain ⟨D, hD, -, hcut⟩ := exists_cut_h26 f
    obtain ⟨u, hu⟩ : ∃ u : ℕ → Lp ℝ 2 P,
      u = fun n => (hWm _ (cut_compact_h26 n f)).toLp (W (cut_h26 n f)) := ⟨_, rfl⟩
    have hgu : ∀ (g : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (E : ℝ) (hg : HasCompactSupport g),
        (∀ x, |g x - f x| ≤ E * wt_h26 x) → ∀ n : ℕ,
        ‖(hWm g hg).toLp (W g) - u n‖ ≤ Real.sqrt C0 * (E + D / ((n : ℝ) + 1)) := by
      intro g E hg h n
      rw [hu]
      refine hnorm _ _ _ hg (cut_compact_h26 n f) fun x => ?_
      have h1 := abs_sub_le (g x) (f x) (cut_h26 n f x)
      have h2 := hcut n x
      rw [abs_sub_comm] at h2
      linarith [h x]
    have hlim0 : Tendsto (fun N : ℕ => Real.sqrt C0 * (D / ((N : ℝ) + 1) + D / ((N : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using ((tendsto_div_succ_h26 D).add (tendsto_div_succ_h26 D)).const_mul (Real.sqrt C0)
    have hcauchy : CauchySeq u := by
      refine cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm => ?_) hlim0
      rw [dist_eq_norm]
      have h1 := hgu _ _ (cut_compact_h26 n f) (hcut n) m
      rw [hu] at h1 ⊢
      refine h1.trans ?_
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
      gcongr
    obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨F, fun g E hg h => ?_⟩
    have h1 : Tendsto (fun n => ‖(hWm g hg).toLp (W g) - u n‖) atTop
        (𝓝 ‖(hWm g hg).toLp (W g) - F‖) := (tendsto_const_nhds.sub hF).norm
    have h2 : Tendsto (fun n : ℕ => Real.sqrt C0 * (E + D / ((n : ℝ) + 1))) atTop
        (𝓝 (Real.sqrt C0 * E)) := by
      simpa using ((tendsto_div_succ_h26 D).const_add E).const_mul (Real.sqrt C0)
    exact le_of_tendsto_of_tendsto' h1 h2 (hgu g E hg h)
  choose F hF using hex
  refine ⟨fun f => F f, fun f => Lp.memLp (F f), fun f g E hg h => ?_⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hF f g E hg h) 2
  have h2 : (hWm g hg).toLp (W g) - F f =
      ((hWm g hg).sub (Lp.memLp (F f))).toLp (W g - ⇑(F f)) := by
    rw [MemLp.toLp_sub (hWm g hg) (Lp.memLp (F f)), Lp.toLp_coeFn]
  rw [h2, norm_toLp_sq_h26, mul_pow, Real.sq_sqrt hC0] at h1
  exact h1

end Prob

/-! ### Lattice smears of Schwartz functions -/

/-- The full lattice smear `S⁻¹ ∑_i f(i / R) σ_i`. -/
private noncomputable def Xk_h26 (S : ℝ) (R : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ)
    (σ : (ℤ × ℤ × ℤ) → Bool) : ℝ :=
  S⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt_h26 R i) * spinVal (σ i)

/-- The smear over the box `Q_{L R}`. -/
private noncomputable def Xb_h26 (S : ℝ) (R L : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ)
    (σ : (ℤ × ℤ × ℤ) → Bool) : ℝ :=
  S⁻¹ * ∑ i ∈ box_h26 (L * R), f (pt_h26 R i) * spinVal (σ i)

private lemma abs_mul_spin_h26 (a : ℝ) (b : Bool) : |a * spinVal b| = |a| := by
  cases b <;> simp [spinVal]

private lemma summable_abs_h26 {R : ℕ} (hR : 1 ≤ R) {f : (ℝ × ℝ × ℝ) → ℝ} {D : ℝ}
    (hf : ∀ x, |f x| ≤ D * wt_h26 x) : Summable fun i => |f (pt_h26 R i)| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => hf _) ((summable_wt_h26 hR).mul_left D)

private lemma summable_spin_h26 {R : ℕ} (hR : 1 ≤ R) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ)
    (σ : (ℤ × ℤ × ℤ) → Bool) : Summable fun i => f (pt_h26 R i) * spinVal (σ i) := by
  obtain ⟨D, -, hD, -⟩ := exists_cut_h26 f
  refine Summable.of_norm_bounded (summable_abs_h26 hR hD) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul_spin_h26]

private lemma tendsto_Xb_h26 (S : ℝ) {R : ℕ} (hR : 1 ≤ R) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ)
    (σ : (ℤ × ℤ × ℤ) → Bool) :
    Tendsto (fun L => Xb_h26 S R L f σ) atTop (𝓝 (Xk_h26 S R f σ)) := by
  have hL : Tendsto (fun L : ℕ => L * R) atTop atTop :=
    tendsto_atTop_mono (fun L => Nat.le_mul_of_pos_right L hR) tendsto_id
  exact ((summable_spin_h26 hR f σ).hasSum.comp (tendsto_box_h26.comp hL)).const_mul _

private lemma exists_bound_Xb_h26 (S : ℝ) {R : ℕ} (hR : 1 ≤ R) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    ∃ B : ℝ, ∀ L σ, |Xb_h26 S R L f σ| ≤ B := by
  obtain ⟨D, -, hD, -⟩ := exists_cut_h26 f
  refine ⟨|S⁻¹| * ∑' i, |f (pt_h26 R i)|, fun L σ => ?_⟩
  rw [Xb_h26, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul_spin_h26]
  exact (summable_abs_h26 hR hD).sum_le_tsum _ fun _ _ => abs_nonneg _

private lemma measurable_Xb_h26 (S : ℝ) (R L : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    Measurable (Xb_h26 S R L f) :=
  (Finset.measurable_sum _ fun i _ =>
    ((Measurable.of_discrete (f := spinVal)).comp (measurable_pi_apply i)).const_mul _).const_mul _

private lemma measurable_Xk_h26 (S : ℝ) {R : ℕ} (hR : 1 ≤ R) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    Measurable (Xk_h26 S R f) :=
  measurable_of_tendsto_metrizable (fun L => measurable_Xb_h26 S R L f)
    (tendsto_pi_nhds.2 fun σ => tendsto_Xb_h26 S hR f σ)

private lemma Xk_linear_h26 (S : ℝ) {R : ℕ} (hR : 1 ≤ R) (a b : ℝ)
    (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (σ : (ℤ × ℤ × ℤ) → Bool) :
    Xk_h26 S R (a • f + b • g) σ = a * Xk_h26 S R f σ + b * Xk_h26 S R g σ := by
  have h : ∀ i, (a • f + b • g) (pt_h26 R i) * spinVal (σ i) =
      a * (f (pt_h26 R i) * spinVal (σ i)) + b * (g (pt_h26 R i) * spinVal (σ i)) := fun i => by
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [Xk_h26, tsum_congr h, Summable.tsum_add ((summable_spin_h26 hR f σ).mul_left a)
    ((summable_spin_h26 hR g σ).mul_left b), tsum_mul_left, tsum_mul_left, Xk_h26, Xk_h26]
  ring

section Moments

variable {ν : Measure ((ℤ × ℤ × ℤ) → Bool)} [IsProbabilityMeasure ν]

private lemma memLp_Xk_h26 (S : ℝ) {R : ℕ} (hR : 1 ≤ R) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    MemLp (Xk_h26 S R f) 2 ν := by
  obtain ⟨B, hB⟩ := exists_bound_Xb_h26 S hR f
  refine MemLp.of_bound (measurable_Xk_h26 S hR f).aestronglyMeasurable B (ae_of_all _ fun σ => ?_)
  exact le_of_tendsto' (tendsto_Xb_h26 S hR f σ).abs fun L => hB L σ

/-- The box second-moment bound `(K3)` passes to the full smear, in the weighted-sup form. -/
private lemma Xk_second_h26 {S : ℝ} {R : ℕ} (hR : 1 ≤ R) {C_K3 : ℝ} (hC : 0 ≤ C_K3)
    {f : SchwartzMap (ℝ × ℝ × ℝ) ℝ} {D : ℝ} (hf : ∀ x, |f x| ≤ D * wt_h26 x)
    (hK3 : ∀ L : ℕ, ∫ σ, (Xb_h26 S R L f σ) ^ 2 ∂ν ≤
      C_K3 * ((((R : ℝ) ^ 3)⁻¹ * ∑ i ∈ box_h26 (L * R), (f (pt_h26 R i)) ^ 2) +
        ((((R : ℝ) ^ 3)⁻¹ * ∑ i ∈ box_h26 (L * R), |f (pt_h26 R i)|) ^ 2))) :
    ∫ σ, (Xk_h26 S R f σ) ^ 2 ∂ν ≤ C_K3 * (512 + 512 ^ 2) * D ^ 2 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf 0)) (wt_pos_h26 0)
  obtain ⟨B, hB⟩ := exists_bound_Xb_h26 S hR f
  have hlim : Tendsto (fun L => ∫ σ, (Xb_h26 S R L f σ) ^ 2 ∂ν) atTop
      (𝓝 (∫ σ, (Xk_h26 S R f σ) ^ 2 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
      (fun L => ((measurable_Xb_h26 S R L f).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun L => ae_of_all _ fun σ => ?_)
      (ae_of_all _ fun σ => (tendsto_Xb_h26 S hR f σ).pow 2)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB L σ) 2
  refine le_of_tendsto' hlim fun L => (hK3 L).trans ?_
  have hsum := sum_box_wt_le_h26 hR (L * R)
  have h1 : ((R : ℝ) ^ 3)⁻¹ * ∑ i ∈ box_h26 (L * R), |f (pt_h26 R i)| ≤ 512 * D := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ ∑ i ∈ box_h26 (L * R), D * wt_h26 (pt_h26 R i) := Finset.sum_le_sum fun i _ => hf _
      _ = D * ∑ i ∈ box_h26 (L * R), wt_h26 (pt_h26 R i) := by rw [Finset.mul_sum]
      _ ≤ D * (512 * (R : ℝ) ^ 3) := by gcongr
      _ = _ := by ring
  have h2 : ((R : ℝ) ^ 3)⁻¹ * ∑ i ∈ box_h26 (L * R), (f (pt_h26 R i)) ^ 2 ≤ 512 * D ^ 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    have h3 : ∀ x, (f x) ^ 2 ≤ D ^ 2 * wt_h26 x := fun x => by
      have h4 := pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
      rw [sq_abs, mul_pow] at h4
      have h5 : wt_h26 x ^ 2 ≤ wt_h26 x := by
        rw [sq]
        exact mul_le_of_le_one_left (wt_pos_h26 x).le (wt_le_one_h26 x)
      exact h4.trans (by gcongr)
    calc _ ≤ ∑ i ∈ box_h26 (L * R), D ^ 2 * wt_h26 (pt_h26 R i) :=
          Finset.sum_le_sum fun i _ => h3 _
      _ = D ^ 2 * ∑ i ∈ box_h26 (L * R), wt_h26 (pt_h26 R i) := by rw [Finset.mul_sum]
      _ ≤ D ^ 2 * (512 * (R : ℝ) ^ 3) := by gcongr
      _ = _ := by ring
  have h0 : 0 ≤ ((R : ℝ) ^ 3)⁻¹ * ∑ i ∈ box_h26 (L * R), |f (pt_h26 R i)| := by positivity
  calc _ ≤ C_K3 * (512 * D ^ 2 + (512 * D) ^ 2) := by gcongr
    _ = _ := by ring

/-- The box exponential-moment bound passes to the full smear. -/
private lemma Xk_exp_h26 {S : ℝ} {R : ℕ} (hR : 1 ≤ R) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (a : ℝ)
    {M : ℝ} (hM : ∀ L : ℕ, ∫ σ, Real.exp (a * Xb_h26 S R L f σ) ∂ν ≤ M) :
    Integrable (fun σ => Real.exp (a * Xk_h26 S R f σ)) ν ∧
      ∫ σ, Real.exp (a * Xk_h26 S R f σ) ∂ν ≤ M := by
  obtain ⟨B, hB⟩ := exists_bound_Xb_h26 S hR f
  have hbound : ∀ u : ℝ, |u| ≤ B → ‖Real.exp (a * u)‖ ≤ Real.exp (|a| * B) := fun u hu => by
    rw [Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have hXk : ∀ σ, |Xk_h26 S R f σ| ≤ B := fun σ =>
    le_of_tendsto' (tendsto_Xb_h26 S hR f σ).abs fun L => hB L σ
  have hlim : Tendsto (fun L => ∫ σ, Real.exp (a * Xb_h26 S R L f σ) ∂ν) atTop
      (𝓝 (∫ σ, Real.exp (a * Xk_h26 S R f σ) ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => Real.exp (|a| * B))
      (fun L => ((measurable_Xb_h26 S R L f).const_mul a).exp.aestronglyMeasurable)
      (integrable_const _) (fun L => ae_of_all _ fun σ => hbound _ (hB L σ))
      (ae_of_all _ fun σ => (Real.continuous_exp.tendsto _).comp
        ((tendsto_Xb_h26 S hR f σ).const_mul a))
  exact ⟨Integrable.of_bound ((measurable_Xk_h26 S hR f).const_mul a).exp.aestronglyMeasurable
    (Real.exp (|a| * B)) (ae_of_all _ fun σ => hbound _ (hXk σ)), le_of_tendsto' hlim hM⟩

end Moments

/-! ### Probability on the limit space -/

section Limit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A.e. linearity on pairs gives a.e. linearity on finite combinations. -/
private lemma ae_sum_h26 {X : SchwartzMap (ℝ × ℝ × ℝ) ℝ → Ω → ℝ}
    (hX : ∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X (a • f + b • g) =ᵐ[P] fun ω => a * X f ω + b * X g ω)
    {d : ℕ} (t : Fin d → ℝ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    X (∑ l : Fin d, t l • g l) =ᵐ[P] fun ω => ∑ l : Fin d, t l * X (g l) ω := by
  have key : ∀ s : Finset (Fin d),
      X (∑ l ∈ s, t l • g l) =ᵐ[P] fun ω => ∑ l ∈ s, t l * X (g l) ω := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h := hX 0 0 0 0
      rw [zero_smul, add_zero] at h
      filter_upwards [h] with ω hω
      rw [Finset.sum_empty, Finset.sum_empty, hω, zero_mul, add_zero]
    | insert a s ha ih =>
      have h := hX (t a) 1 (g a) (∑ l ∈ s, t l • g l)
      rw [one_smul] at h
      rw [Finset.sum_insert ha]
      filter_upwards [h, ih] with ω h1 h2
      rw [h1, h2, one_mul, Finset.sum_insert ha]
  exact key Finset.univ

private lemma tendsto_of_approx_h26 {a : ℕ → ℂ} {b : ℂ} {a' : ℕ → ℕ → ℂ} {b' : ℕ → ℂ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (ha : ∀ n k, ‖a' n k - a k‖ ≤ δ n) (hb : ∀ n, ‖b' n - b‖ ≤ δ n)
    (hlim : ∀ n, Tendsto (a' n) atTop (𝓝 (b' n))) : Tendsto a atTop (𝓝 b) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := (hδ.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hlim n) (ε / 3) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hN k hk
  have h2 := ha n k
  have h3 := hb n
  rw [dist_eq_norm] at h1 ⊢
  have h4 : a k - b = -(a' n k - a k) + (a' n k - b' n) + (b' n - b) := by ring
  rw [h4]
  refine (norm_add₃_le).trans_lt ?_
  rw [norm_neg]
  linarith

/-- The scalar case of the characteristic-function theorem. -/
private lemma scalar_limit_h26 [IsProbabilityMeasure P] {Ω' : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω' k)] (Q : ∀ k, Measure (Ω' k)) [∀ k, IsProbabilityMeasure (Q k)]
    (U : ∀ k, Ω' k → ℝ) (V : Ω → ℝ) (hU : ∀ k, AEMeasurable (U k) (Q k)) (hV : AEMeasurable V P)
    (hchar : ∀ t : ℝ, Tendsto
      (fun k => ∫ ω, Complex.exp (Complex.I * ((t * U k ω : ℝ) : ℂ)) ∂(Q k)) atTop
      (𝓝 (∫ ω, Complex.exp (Complex.I * ((t * V ω : ℝ) : ℂ)) ∂P)))
    (hexp : ∀ a : ℝ, ∃ M : ℝ, ∀ k, Integrable (fun ω => Real.exp (a * U k ω)) (Q k) ∧
      ∫ ω, Real.exp (a * U k ω) ∂(Q k) ≤ M) :
    MemLp V 2 P ∧ (∀ a : ℝ, Integrable (fun ω => Real.exp (a * V ω)) P) ∧
      Tendsto (fun k => ∫ ω, U k ω ∂(Q k)) atTop (𝓝 (∫ ω, V ω ∂P)) ∧
      Tendsto (fun k => ∫ ω, U k ω ^ 2 ∂(Q k)) atTop (𝓝 (∫ ω, V ω ^ 2 ∂P)) ∧
      Tendsto (fun k => ∫ ω, (U k ω - ∫ ω', U k ω' ∂(Q k)) ^ 2 ∂(Q k)) atTop
        (𝓝 (∫ ω, (V ω - ∫ ω', V ω' ∂P) ^ 2 ∂P)) ∧
      Tendsto (fun k => Real.log (∫ ω, Real.exp (U k ω - ∫ ω', U k ω' ∂(Q k)) ∂(Q k))) atTop
        (𝓝 (Real.log (∫ ω, Real.exp (V ω - ∫ ω', V ω' ∂P) ∂P))) := by
  obtain ⟨ha, -, hb, hc, hd, he⟩ := charFun_expMom_to_moments_var_logLaplace_proof (d := 1) Q P
    (fun k ω _ => U k ω) (fun ω _ => V ω) (fun k => AEMeasurable.of_eval fun _ => hU k)
    (AEMeasurable.of_eval fun _ => hV)
    (fun t => by simpa only [Fin.sum_univ_one] using hchar (t 0)) (fun _ a => hexp a)
  have h1 := hc fun _ => 1
  have h2 := hc fun _ => 2
  have h3 := (hd 0 0).2
  have h4 := (he fun _ => 1).2.2.2
  simp only [Fin.prod_univ_one, pow_one] at h1 h2
  simp only [Fin.sum_univ_one, one_mul] at h4
  refine ⟨(memLp_two_iff_integrable_sq hV.aestronglyMeasurable).2 h2.2.1, fun a => ?_, h1.2.2,
    h2.2.2, h3, h4⟩
  refine (hb (fun x => Real.exp (a * x 0)) 1 |a| (by fun_prop) zero_le_one (abs_nonneg a)
    fun x => ?_).2.1
  rw [Real.abs_exp, one_mul, Fin.sum_univ_one, ← abs_mul]
  exact Real.exp_le_exp.2 (le_abs_self _)

end Limit

/-! ### The continuum kernel functional -/

private noncomputable def K_h26 (Δ : ℝ) (x y : ℝ × ℝ × ℝ) : ℝ :=
  (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))

private noncomputable def I_h26 (Δ : ℝ) (φ : (ℝ × ℝ × ℝ) → ℝ) : ℝ :=
  ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_h26 Δ p.1 p.2 ∂volume

private lemma K_nonneg_h26 (Δ : ℝ) (x y : ℝ × ℝ × ℝ) : 0 ≤ K_h26 Δ x y :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

private lemma integrable_kernel_h26 {Δ : ℝ} (h0 : 0 < Δ) (h1 : Δ < 3 / 4)
    {φ : (ℝ × ℝ × ℝ) → ℝ} (hφ : Continuous φ) {D : ℝ} (hD : ∀ x, |φ x| ≤ D * wt_h26 x) :
    Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => |φ p.1| * |φ p.2| * K_h26 Δ p.1 p.2)
      volume := by
  have h := sec2_g1_quantile_coupling_smooth_approx_and_charfun_law_proof.{0, 0, 0, 0}.2.2.1.2
    Δ h0 h1
  have hint : Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      wt_h26 p.1 * wt_h26 p.2 * K_h26 Δ p.1 p.2) volume := by
    refine h.congr (ae_of_all _ fun p => ?_)
    dsimp only
    rw [K_h26]
    split_ifs with hr
    · rw [hr, Real.zero_rpow (by linarith)]
      rfl
    · rfl
  have hKm : Measurable fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => K_h26 Δ p.1 p.2 := by
    unfold K_h26
    exact Measurable.pow_const (by fun_prop) _
  refine (hint.const_mul (D ^ 2)).mono' (Measurable.aestronglyMeasurable ?_)
    (ae_of_all _ fun p => ?_)
  · exact ((hφ.comp continuous_fst).abs.mul (hφ.comp continuous_snd).abs).measurable.mul hKm
  · have hK := K_nonneg_h26 Δ p.1 p.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ D * wt_h26 p.1 * (D * wt_h26 p.2) * K_h26 Δ p.1 p.2 := by
          gcongr
          · exact (abs_nonneg _).trans (hD p.1)
          · exact hD _
          · exact hD _
      _ = _ := by ring

private lemma I_mono_h26 {Δ : ℝ} (h0 : 0 < Δ) (h1 : Δ < 3 / 4) {φ ψ : (ℝ × ℝ × ℝ) → ℝ}
    (hψ : Continuous ψ) {D : ℝ} (hD : ∀ x, |ψ x| ≤ D * wt_h26 x) (h : ∀ x, |φ x| ≤ |ψ x|) :
    I_h26 Δ (fun x => |φ x|) ≤ I_h26 Δ fun x => |ψ x| := by
  refine integral_mono_of_nonneg (ae_of_all _ fun p => ?_) (integrable_kernel_h26 h0 h1 hψ hD)
    (ae_of_all _ fun p => ?_)
  · exact mul_nonneg (by positivity) (K_nonneg_h26 _ _ _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul (h _) (h _) (abs_nonneg _) (abs_nonneg _))
      (K_nonneg_h26 _ _ _)

/-! ### Euclidean maps -/

private lemma len_bound_trans_h26 (a : ℝ × ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    1 + len_h26 x ≤ 2 * (1 + 2 * ‖a‖) *
      (1 + len_h26 (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)) := by
  have h1 := len_le_norm_h26 x
  have h2 : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by simpa using norm_add_le (x - a) a
  have h3 : ‖x - a‖ ≤ len_h26 (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2) := norm_le_len_h26 (x - a)
  have h4 := norm_nonneg a
  have h5 := norm_nonneg (x - a)
  nlinarith [mul_nonneg h4 (h5.trans h3)]

private lemma len_orthogonal_h26 {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O.transpose * O = 1)
    (x : ℝ × ℝ × ℝ) :
    len_h26 (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2,
      O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
      O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2) = len_h26 x := by
  have h : ∀ i j, O 0 i * O 0 j + O 1 i * O 1 j + O 2 i * O 2 j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by
    rw [← hO, Matrix.mul_apply, Fin.sum_univ_three]
    rfl
  have h00 := h 0 0
  have h11 := h 1 1
  have h22 := h 2 2
  have h01 := h 0 1
  have h02 := h 0 2
  have h12 := h 1 2
  simp only [Matrix.one_apply, Fin.isValue, reduceIte, Fin.reduceEq] at h00 h11 h22 h01 h02 h12
  rw [len_h26, len_h26]
  congr 1
  dsimp only
  linear_combination x.1 ^ 2 * h00 + x.2.1 ^ 2 * h11 + x.2.2 ^ 2 * h22 +
    2 * x.1 * x.2.1 * h01 + 2 * x.1 * x.2.2 * h02 + 2 * x.2.1 * x.2.2 * h12

private lemma wt_comp_le_h26 {T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)} {B : ℝ}
    (hT : ∀ x, 1 + len_h26 x ≤ B * (1 + len_h26 (T x))) (x : ℝ × ℝ × ℝ) :
    wt_h26 (T x) ≤ B ^ 4 * wt_h26 x := by
  have h1 := one_add_len_pos_h26 x
  have h2 := one_add_len_pos_h26 (T x)
  rw [wt_eq_h26, wt_eq_h26, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  calc (1 + len_h26 x) ^ 4 ≤ (B * (1 + len_h26 (T x))) ^ 4 := pow_le_pow_left₀ h1.le (hT x) 4
    _ = _ := by ring

private lemma compact_comp_h26 {T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)} {B : ℝ} (hB : 0 < B)
    (hT : ∀ x, 1 + len_h26 x ≤ B * (1 + len_h26 (T x))) {g : (ℝ × ℝ × ℝ) → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport fun x => g (T x) := by
  obtain ⟨r, hr⟩ := hg.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall 0 (B * (1 + 2 * r))) fun x hx => ?_
  by_contra hne
  apply hx
  have h1 : T x ∈ Metric.closedBall 0 r := hr (subset_tsupport g hne)
  rw [mem_closedBall_zero_iff] at h1 ⊢
  have h2 := len_le_norm_h26 (T x)
  have h3 := norm_le_len_h26 x
  have h4 : B * (1 + len_h26 (T x)) ≤ B * (1 + 2 * r) := by gcongr; linarith
  linarith [hT x]

/-! ### The extended field -/

section Core

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Clauses D2 and D3 for a field `W` on a probability space, given on compactly supported tests. -/
private lemma core_h26 {Δ C_K3 C_proxy C_var c_mean : ℝ} {R : ℕ → ℕ} {S : ℕ → ℝ}
    (μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)) [∀ k, IsProbabilityMeasure (μ k)]
    (W : SchwartzMap (ℝ × ℝ × ℝ) ℝ → Ω → ℝ) (hWmeas : ∀ f, Measurable (W f))
    (h0 : 0 < Δ) (h1 : Δ < 3 / 4) (hCK : 0 ≤ C_K3) (hCp : 0 ≤ C_proxy) (hCv : 0 ≤ C_var)
    (hR : ∀ k, 1 ≤ R k)
    (hK3 : ∀ (k L : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      ∫ σ, (Xb_h26 (S k) (R k) L f σ) ^ 2 ∂(μ k) ≤
        C_K3 * ((((R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ box_h26 (L * R k), (f (pt_h26 (R k) i)) ^ 2) +
          ((((R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ box_h26 (L * R k), |f (pt_h26 (R k) i)|) ^ 2)))
    (hexp : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (a : ℝ), ∃ M_exp : ℝ, ∀ (k L : ℕ),
      Integrable (fun σ => Real.exp (a * Xb_h26 (S k) (R k) L f σ)) (μ k) ∧
      ∫ σ, Real.exp (a * Xb_h26 (S k) (R k) L f σ) ∂(μ k) ≤ M_exp)
    (hlin : ∀ (a b : ℝ) (g1 g2 : SchwartzMap (ℝ × ℝ × ℝ) ℝ), HasCompactSupport g1 →
      HasCompactSupport g2 → W (a • g1 + b • g2) =ᵐ[P] fun ω => a * W g1 ω + b * W g2 ω)
    (hchar : ∀ g : SchwartzMap (ℝ × ℝ × ℝ) ℝ, HasCompactSupport g → ∀ t : ℝ,
      Tendsto (fun k => ∫ σ, Complex.exp (Complex.I *
          ((t * Xk_h26 (S k) (R k) g σ : ℝ) : ℂ)) ∂(μ k)) atTop
        (𝓝 (∫ ω, Complex.exp (Complex.I * ((t * W g ω : ℝ) : ℂ)) ∂P)))
    (hlaw : ∀ g : SchwartzMap (ℝ × ℝ × ℝ) ℝ, HasCompactSupport g →
      Real.log (∫ ω, Real.exp (W g ω - ∫ ω', W g ω' ∂P) ∂P) ≤ C_proxy * I_h26 Δ (fun x => |g x|) ∧
      (∫ ω, (W g ω - ∫ ω', W g ω' ∂P) ^ 2 ∂P) ≤ C_var * ∫ x : ℝ × ℝ × ℝ, (g x) ^ 2 ∂volume ∧
      (∫ ω, W g ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, g x ∂volume) :
    ∃ X : SchwartzMap (ℝ × ℝ × ℝ) ℝ → Ω → ℝ,
      (∀ f, AEMeasurable (X f) P) ∧
      (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, HasCompactSupport f → X f =ᵐ[P] W f) ∧
      (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
        X (a • f + b • g) =ᵐ[P] fun ω => a * X f ω + b * X g ω) ∧
      (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
        Tendsto (fun k => ∫ σ, Complex.exp (Complex.I *
            ((∑ l : Fin d, t l * Xk_h26 (S k) (R k) (g l) σ : ℝ) : ℂ)) ∂(μ k)) atTop
          (𝓝 (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X (g l) ω : ℝ) : ℂ)) ∂P))) ∧
      (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
        Tendsto (fun k => ∫ σ, ∏ l : Fin d, Xk_h26 (S k) (R k) (g l) σ ∂(μ k)) atTop
          (𝓝 (∫ ω, ∏ l : Fin d, X (g l) ω ∂P))) ∧
      (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, Integrable (fun ω => Real.exp (a * X f ω)) P) ∧
        Real.log (∫ ω, Real.exp (X f ω - ∫ ω', X f ω' ∂P) ∂P) ≤
          C_proxy * I_h26 Δ (fun x => |f x|) ∧
        (∫ ω, (X f ω - ∫ ω', X f ω' ∂P) ^ 2 ∂P) ≤ C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂volume ∧
        (∫ ω, X f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂volume) ∧
      -- any compactly supported approximation in the weighted sup norm converges in law
      (∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (g : ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (D : ℝ),
        (∀ n, HasCompactSupport (g n)) →
        (∀ (n : ℕ) x, |g n x - f x| ≤ D / ((n : ℝ) + 1) * wt_h26 x) →
          Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * (W (g n) ω : ℂ)) ∂P) atTop
            (𝓝 (∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂P))) := by
  obtain ⟨C0, hC0def⟩ : ∃ C0, C0 = C_K3 * (512 + 512 ^ 2) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C0 := by rw [hC0def]; positivity
  -- Uniform moment bounds of the full smears
  have hXk2 : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (D : ℝ), (∀ x, |f x| ≤ D * wt_h26 x) → ∀ k,
      ∫ σ, (Xk_h26 (S k) (R k) f σ) ^ 2 ∂(μ k) ≤ C0 * D ^ 2 := fun f D hf k => by
    rw [hC0def]
    exact Xk_second_h26 (hR k) hCK hf fun L => hK3 k L f
  have hXkexp : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (a : ℝ), ∃ M : ℝ, ∀ k,
      Integrable (fun σ => Real.exp (a * Xk_h26 (S k) (R k) f σ)) (μ k) ∧
      ∫ σ, Real.exp (a * Xk_h26 (S k) (R k) f σ) ∂(μ k) ≤ M := fun f a => by
    obtain ⟨M, hM⟩ := hexp f a
    exact ⟨M, fun k => Xk_exp_h26 (hR k) f a fun L => (hM k L).2⟩
  have hXkm : ∀ f k, AEMeasurable (Xk_h26 (S k) (R k) f) (μ k) := fun f k =>
    (measurable_Xk_h26 (S k) (hR k) f).aemeasurable
  -- Compactly supported tests: moments on the limit space
  have hW := fun (g : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (hg : HasCompactSupport g) =>
    scalar_limit_h26 (P := P) μ (fun k => Xk_h26 (S k) (R k) g) (W g) (hXkm g)
      (hWmeas g).aemeasurable (hchar g hg) (hXkexp g)
  have hW2 : ∀ (g : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (D : ℝ), HasCompactSupport g →
      (∀ x, |g x| ≤ D * wt_h26 x) → ∫ ω, W g ω ^ 2 ∂P ≤ C0 * D ^ 2 := fun g D hg hD =>
    le_of_tendsto' (hW g hg).2.2.2.1 (hXk2 g D hD)
  have hWd : ∀ (g1 g2 : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (E : ℝ), HasCompactSupport g1 →
      HasCompactSupport g2 → (∀ x, |g1 x - g2 x| ≤ E * wt_h26 x) →
        ∫ ω, (W g1 ω - W g2 ω) ^ 2 ∂P ≤ C0 * E ^ 2 := by
    intro g1 g2 E hg1 hg2 h
    have hval : ∀ x, ((1 : ℝ) • g1 + (-1 : ℝ) • g2) x = g1 x - g2 x := fun x => by
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have hcs : HasCompactSupport ((1 : ℝ) • g1 + (-1 : ℝ) • g2) := by
      rw [show ⇑((1 : ℝ) • g1 + (-1 : ℝ) • g2) = ⇑g1 - ⇑g2 from funext hval]
      exact hg1.sub hg2
    have h2 := hW2 _ E hcs fun x => by rw [hval]; exact h x
    refine (integral_congr_ae ?_).trans_le h2
    filter_upwards [hlin 1 (-1) g1 g2 hg1 hg2] with ω hω
    rw [hω]
    ring
  obtain ⟨X, hXm, hXd⟩ := extension_h26 (P := P) W hC0 (fun f hf => (hW f hf).1) hWd
  have hsqrt : ∀ D : ℝ, 0 ≤ D → Real.sqrt (C0 * D ^ 2) = Real.sqrt C0 * D := fun D hD => by
    rw [Real.sqrt_mul hC0, Real.sqrt_sq hD]
  have hratio : ∀ (D : ℝ), 0 ≤ D → ∀ n : ℕ, 0 ≤ D / ((n : ℝ) + 1) := fun D hD n => by positivity
  have hrate : ∀ c D : ℝ, Tendsto (fun n : ℕ => c * (Real.sqrt C0 * (D / ((n : ℝ) + 1)))) atTop
      (𝓝 0) := fun c D => by
    simpa using ((tendsto_div_succ_h26 D).const_mul (Real.sqrt C0)).const_mul c
  -- `L¹` distance between the extension and an approximation
  have hXL1 : ∀ (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (E : ℝ), 0 ≤ E → HasCompactSupport g →
      (∀ x, |g x - f x| ≤ E * wt_h26 x) →
        Integrable (fun ω => |W g ω - X f ω|) P ∧ ∫ ω, |W g ω - X f ω| ∂P ≤ Real.sqrt C0 * E := by
    intro f g E hE hg h
    have hm : MemLp (fun ω => W g ω - X f ω) 2 P := (hW g hg).1.sub (hXm f)
    refine ⟨(hm.integrable one_le_two).abs, ?_⟩
    rw [← hsqrt E hE]
    exact integral_abs_le_h26 hm (hXd f g E hg h)
  -- A.e. linearity
  have hXlin : ∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X (a • f + b • g) =ᵐ[P] fun ω => a * X f ω + b * X g ω := by
    intro a b f g
    obtain ⟨D1, hD1, -, hc1⟩ := exists_cut_h26 f
    obtain ⟨D2, hD2, -, hc2⟩ := exists_cut_h26 g
    obtain ⟨D3, hD3, -, hc3⟩ := exists_cut_h26 (a • f + b • g)
    have hi : Integrable (fun ω => X (a • f + b • g) ω - (a * X f ω + b * X g ω)) P :=
      ((hXm _).integrable one_le_two).sub ((((hXm f).integrable one_le_two).const_mul a).add
        (((hXm g).integrable one_le_two).const_mul b))
    have hle : ∀ n : ℕ, ∫ ω, |X (a • f + b • g) ω - (a * X f ω + b * X g ω)| ∂P ≤
        1 * (Real.sqrt C0 * (D3 / ((n : ℝ) + 1))) + |a| * (Real.sqrt C0 * (D1 / ((n : ℝ) + 1))) +
          |b| * (Real.sqrt C0 * (D2 / ((n : ℝ) + 1))) := by
      intro n
      obtain ⟨i1, b1⟩ := hXL1 f _ _ (hratio D1 hD1 n) (cut_compact_h26 n f) (hc1 n)
      obtain ⟨i2, b2⟩ := hXL1 g _ _ (hratio D2 hD2 n) (cut_compact_h26 n g) (hc2 n)
      obtain ⟨i3, b3⟩ := hXL1 _ _ _ (hratio D3 hD3 n) (cut_compact_h26 n (a • f + b • g)) (hc3 n)
      have hpt : ∀ᵐ ω ∂P, |X (a • f + b • g) ω - (a * X f ω + b * X g ω)| ≤
          |W (cut_h26 n (a • f + b • g)) ω - X (a • f + b • g) ω| +
            |a| * |W (cut_h26 n f) ω - X f ω| + |b| * |W (cut_h26 n g) ω - X g ω| := by
        filter_upwards [hlin a b _ _ (cut_compact_h26 n f) (cut_compact_h26 n g)] with ω hω
        rw [← cut_linear_h26] at hω
        have h1 : X (a • f + b • g) ω - (a * X f ω + b * X g ω) =
            -(W (cut_h26 n (a • f + b • g)) ω - X (a • f + b • g) ω) +
              a * (W (cut_h26 n f) ω - X f ω) + b * (W (cut_h26 n g) ω - X g ω) := by
          rw [hω]
          ring
        rw [h1, ← abs_mul, ← abs_mul, ← abs_neg (W (cut_h26 n (a • f + b • g)) ω - _)]
        exact abs_add_three _ _ _
      have i13 : Integrable (fun ω => |W (cut_h26 n (a • f + b • g)) ω - X (a • f + b • g) ω| +
          |a| * |W (cut_h26 n f) ω - X f ω|) P := i3.add (i1.const_mul _)
      refine (integral_mono_ae hi.abs (i13.add (i2.const_mul |b|)) hpt).trans ?_
      refine (integral_add i13 (i2.const_mul |b|)).trans_le ?_
      rw [integral_add i3 (i1.const_mul _), integral_const_mul, integral_const_mul, one_mul]
      gcongr
    have hlim := ((hrate 1 D3).add (hrate |a| D1)).add (hrate |b| D2)
    rw [add_zero, add_zero] at hlim
    have hzero := le_antisymm (ge_of_tendsto' hlim hle) (integral_nonneg fun _ => abs_nonneg _)
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi.abs).1 hzero
    filter_upwards [hae] with ω hω
    exact sub_eq_zero.1 (abs_eq_zero.1 hω)
  -- Characteristic functions of approximations
  have hXchar : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (g : ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (D : ℝ),
      (∀ n, HasCompactSupport (g n)) →
      (∀ (n : ℕ) x, |g n x - f x| ≤ D / ((n : ℝ) + 1) * wt_h26 x) →
      ∀ n, ‖(∫ ω, Complex.exp (Complex.I * (W (g n) ω : ℂ)) ∂P) -
        ∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂P‖ ≤
          1 * (Real.sqrt C0 * (D / ((n : ℝ) + 1))) := by
    intro f g D hg h n
    have hE : 0 ≤ D / ((n : ℝ) + 1) :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h n 0)) (wt_pos_h26 0)
    rw [one_mul, ← hsqrt _ hE]
    exact charFun_sub_le_h26 (hW _ (hg n)).1 (hXm f) (hXd f (g n) _ (hg n) (h n))
  -- Convergence of characteristic functions for one Schwartz test
  have hone : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      Tendsto (fun k => ∫ σ, Complex.exp (Complex.I * (Xk_h26 (S k) (R k) f σ : ℂ)) ∂(μ k)) atTop
        (𝓝 (∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂P)) := by
    intro f
    obtain ⟨D, hD, -, hc⟩ := exists_cut_h26 f
    refine tendsto_of_approx_h26 (hrate 1 D)
      (a' := fun n k => ∫ σ, Complex.exp (Complex.I *
        (Xk_h26 (S k) (R k) (cut_h26 n f) σ : ℂ)) ∂(μ k))
      (b' := fun n => ∫ ω, Complex.exp (Complex.I * (W (cut_h26 n f) ω : ℂ)) ∂P)
      (fun n k => ?_) (hXchar f _ D (fun n => cut_compact_h26 n f) hc) (fun n => ?_)
    · rw [one_mul, ← hsqrt _ (hratio D hD n)]
      refine charFun_sub_le_h26 (memLp_Xk_h26 _ (hR k) _) (memLp_Xk_h26 _ (hR k) _) ?_
      have h2 := hXk2 ((1 : ℝ) • cut_h26 n f + (-1 : ℝ) • f) (D / ((n : ℝ) + 1)) (fun x => by
        have h3 : ((1 : ℝ) • cut_h26 n f + (-1 : ℝ) • f) x = cut_h26 n f x - f x := by
          simp only [add_apply, smul_apply, smul_eq_mul]
          ring
        rw [h3]
        exact hc n x) k
      refine (integral_congr_ae (ae_of_all _ fun σ => ?_)).trans_le h2
      rw [Xk_linear_h26 _ (hR k)]
      ring
    · simpa only [one_mul] using hchar _ (cut_compact_h26 n f) 1
  -- Joint characteristic functions, by linearity
  have hjoint : ∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
      Tendsto (fun k => ∫ σ, Complex.exp (Complex.I *
          ((∑ l : Fin d, t l * Xk_h26 (S k) (R k) (g l) σ : ℝ) : ℂ)) ∂(μ k)) atTop
        (𝓝 (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X (g l) ω : ℝ) : ℂ)) ∂P)) := by
    intro d g t
    have h2 := hone (∑ l : Fin d, t l • g l)
    have h3 : (∫ ω, Complex.exp (Complex.I * (X (∑ l : Fin d, t l • g l) ω : ℂ)) ∂P) =
        ∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X (g l) ω : ℝ) : ℂ)) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [ae_sum_h26 hXlin t g] with ω hω
      rw [hω]
    rw [h3] at h2
    refine h2.congr fun k => integral_congr_ae ?_
    filter_upwards [ae_sum_h26 (P := μ k) (X := Xk_h26 (S k) (R k))
      (fun a b f g => ae_of_all _ (Xk_linear_h26 (S k) (hR k) a b f g)) t g] with σ hσ
    rw [hσ]
  refine ⟨X, fun f => (hXm f).aestronglyMeasurable.aemeasurable, fun f hf => ?_, hXlin, hjoint,
    fun d g => ?_, fun f => ?_, fun f g D hg h => ?_⟩
  · -- agreement on compactly supported tests
    refine (ae_eq_of_sq_h26 (hW f hf).1 (hXm f) ?_).symm
    refine (hXd f f 0 hf fun x => ?_).trans_eq (by ring)
    rw [sub_self, abs_zero, zero_mul]
  · -- joint moments
    have h2 := ((charFun_expMom_to_moments_var_logLaplace_proof (d := d) μ P
      (fun k σ l => Xk_h26 (S k) (R k) (g l) σ) (fun ω l => X (g l) ω)
      (fun k => AEMeasurable.of_eval fun l => hXkm (g l) k)
      (AEMeasurable.of_eval fun l => (hXm (g l)).aestronglyMeasurable.aemeasurable)
      (fun t => hjoint d g t) (fun l a => hXkexp (g l) a)).2.2.2.1 fun _ => 1).2.2
    simpa only [pow_one] using h2
  · -- the bounds for one Schwartz test, along the cutoffs
    obtain ⟨D, hD, hdom, hc⟩ := exists_cut_h26 f
    have hcs := fun n => cut_compact_h26 n f
    have hfi : Integrable (fun x => f x) (volume : Measure (ℝ × ℝ × ℝ)) := integrable_schwartz_h26 f
    have hscale : ∀ (a : ℝ) (n : ℕ),
        W (cut_h26 n (a • f)) =ᵐ[P] fun ω => a * W (cut_h26 n f) ω := by
      intro a n
      have h2 := hlin a 0 _ _ (hcs n) (hcs n)
      rw [zero_smul, add_zero, ← cut_smul_h26] at h2
      filter_upwards [h2] with ω hω
      rw [hω, zero_mul, add_zero]
    -- uniform exponential moments of the cutoffs
    have hunif : ∀ a : ℝ, ∃ M : ℝ, ∀ n, Integrable (fun ω => Real.exp (a * W (cut_h26 n f) ω)) P ∧
        ∫ ω, Real.exp (a * W (cut_h26 n f) ω) ∂P ≤ M := by
      intro a
      obtain ⟨D', -, hdom', -⟩ := exists_cut_h26 (a • f)
      refine ⟨Real.exp (|c_mean| * ∫ x, |(a • f) x|) *
        Real.exp (C_proxy * I_h26 Δ fun x => |(a • f) x|), fun n => ?_⟩
      refine ⟨(hW _ (hcs n)).2.1 a, ?_⟩
      obtain ⟨m, hm⟩ : ∃ m, m = ∫ ω', W (cut_h26 n (a • f)) ω' ∂P := ⟨_, rfl⟩
      obtain ⟨l1, -, l3⟩ := hlaw _ (cut_compact_h26 n (a • f))
      rw [← hm] at l1 l3
      have hi1 : Integrable (fun ω => Real.exp (W (cut_h26 n (a • f)) ω)) P := by
        simpa only [one_mul] using (hW _ (cut_compact_h26 n (a • f))).2.1 1
      have hi2 : Integrable (fun ω => Real.exp (W (cut_h26 n (a • f)) ω - m)) P := by
        simp_rw [Real.exp_sub]
        exact hi1.div_const _
      have hpos : 0 < ∫ ω, Real.exp (W (cut_h26 n (a • f)) ω - m) ∂P := integral_exp_pos hi2
      have hmle : m ≤ |c_mean| * ∫ x, |(a • f) x| := by
        rw [l3]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) (abs_nonneg _)
        exact integral_mono (integrable_schwartz_h26 _).abs (integrable_schwartz_h26 _).abs
          fun x => abs_cut_le_h26 n _ x
      calc ∫ ω, Real.exp (a * W (cut_h26 n f) ω) ∂P
          = ∫ ω, Real.exp m * Real.exp (W (cut_h26 n (a • f)) ω - m) ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [hscale a n] with ω hω
            rw [← Real.exp_add, hω]
            congr 1
            ring
        _ = Real.exp m * ∫ ω, Real.exp (W (cut_h26 n (a • f)) ω - m) ∂P := integral_const_mul _ _
        _ ≤ _ := by
            refine mul_le_mul (Real.exp_le_exp.2 hmle) ?_ hpos.le (Real.exp_pos _).le
            rw [← Real.log_le_iff_le_exp hpos]
            exact l1.trans (mul_le_mul_of_nonneg_left
              (I_mono_h26 h0 h1 (a • f).continuous hdom' (abs_cut_le_h26 n _)) hCp)
    have hcharn : ∀ t : ℝ, Tendsto
        (fun n => ∫ ω, Complex.exp (Complex.I * ((t * W (cut_h26 n f) ω : ℝ) : ℂ)) ∂P) atTop
        (𝓝 (∫ ω, Complex.exp (Complex.I * ((t * X f ω : ℝ) : ℂ)) ∂P)) := by
      intro t
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (hrate |t| D)
      have h2 : ∫ ω, (t * W (cut_h26 n f) ω - t * X f ω) ^ 2 ∂P ≤
          C0 * (|t| * (D / ((n : ℝ) + 1))) ^ 2 := by
        have h3 : ∀ ω, (t * W (cut_h26 n f) ω - t * X f ω) ^ 2 =
            t ^ 2 * (W (cut_h26 n f) ω - X f ω) ^ 2 := fun ω => by ring
        simp_rw [h3]
        rw [integral_const_mul, mul_pow, sq_abs]
        have h4 := mul_le_mul_of_nonneg_left (hXd f _ _ (hcs n) (hc n)) (sq_nonneg t)
        linarith
      refine (charFun_sub_le_h26 ((hW _ (hcs n)).1.const_mul t)
        ((hXm f).const_mul t) h2).trans_eq ?_
      rw [hsqrt _ (mul_nonneg (abs_nonneg t) (hratio D hD n))]
      ring
    obtain ⟨-, hexpX, hmean, -, hvar, hlog⟩ := scalar_limit_h26 (P := P) (fun _ => P)
      (fun n => W (cut_h26 n f)) (X f) (fun n => (hWmeas _).aemeasurable)
      (hXm f).aestronglyMeasurable.aemeasurable hcharn hunif
    refine ⟨hexpX, ?_, ?_, ?_⟩
    · refine le_of_tendsto' hlog fun n => (hlaw _ (hcs n)).1.trans ?_
      exact mul_le_mul_of_nonneg_left (I_mono_h26 h0 h1 f.continuous hdom (abs_cut_le_h26 n f)) hCp
    · refine le_of_tendsto' hvar fun n => (hlaw _ (hcs n)).2.1.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hCv
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ?_
        (ae_of_all _ fun x => ?_)
      · exact integrable_sq_schwartz_h26 f
      · exact sq_le_sq.2 (abs_cut_le_h26 n f x)
    · have h2 : Tendsto (fun n => ∫ x, cut_h26 n f x) atTop (𝓝 (∫ x, f x)) := by
        refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
          (fun n => (cut_h26 n f).continuous.aestronglyMeasurable) hfi.abs
          (fun n => ae_of_all _ fun x => abs_cut_le_h26 n f x) (ae_of_all _ fun x => ?_)
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hc n x) ?_
        simpa using (tendsto_div_succ_h26 D).mul_const (wt_h26 x)
      refine tendsto_nhds_unique hmean ((h2.const_mul c_mean).congr fun n => ?_)
      exact (hlaw _ (hcs n)).2.2.symm
  · -- convergence in law of approximations
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (hXchar f g D hg h) (hrate 1 D)

end Core

/-! ### The theorem -/

/-- **Section 2, extension of the scaling limit to all Schwartz tests (Connector D of Section 2).**

* **D1.** From the scale bounds `(C3)` alone, the weighted double sum
 `s_R⁻² ∑_{i, j ∈ Q_N} w(i / R) w(j / R) G_c(i - j)`, with `w x = (1 + |x|)⁻⁴`, is bounded
 uniformly in `R ≥ 1` and `N`.
* **D2.** Suppose that the box smears of every Schwartz function satisfy the second-moment bound
 `(K3)` and have uniform exponential moments, and that the limit law `P` on compactly supported
 smooth tests is a.e. linear and is the limit of the joint characteristic functions. Then there is
 a field `X_bar f`, a random variable on the same `(Ω, P)` for every Schwartz function `f`. It
 agrees a.e. with the coordinate `ω f` when `f` has compact support, it is a.e. linear, and it is
 the limit of the full lattice smears `X_k k f` in joint characteristic functions and in all joint
 moments.
* **D3.** `X_bar f` has exponential moments of every real order. The bounds `(2.1)` and `(2.2)`, the
 mean `c_mean ∫ f`, and the invariance of the characteristic functional under translations, the
 reflection `x₃ ↦ -x₃` and rotations extend from compactly supported tests to all Schwartz tests.

`X_bar f` is the `L²(P)` limit of `ω (χ_n f)` for smooth compactly supported cutoffs `χ_n`.

**Scope.** This builds a random field over Schwartz tests on `(Ω, P)`. The law on `S'(ℝ³)` is built in
`Proofs/Wave11Thm21SDistLaw.lean`. `(K3)`, the exponential moments
and the limit law on compactly supported tests are hypotheses here. -/
theorem sec2_g1_connectorD_schwartz_extension_proof :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let norm3 : (ℝ × ℝ × ℝ) → ℝ := fun x => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
    let pt : ℕ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let w_wt : (ℝ × ℝ × ℝ) → ℝ := fun x => (1 + norm3 x) ^ (-(4 : ℝ))
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let matApply : Matrix (Fin 3) (Fin 3) ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun O x =>
      (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2,
       O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
       O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)
    let IsEuclMap : ((ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) → Prop := fun T =>
      (∃ a : ℝ × ℝ × ℝ, T = trans3 a) ∨
      T = refl3 ∨
      (∃ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 ∧ O.det = 1 ∧ T = matApply O)
    -- Clause D1: From (C3) scale bounds alone, `s_R^{-2} ∑_{Q_N} w(i/R) w(j/R) G_c(i - j) ≤ M_K`
    -- uniformly in `R ≥ 1` and `N` (split at `|i - j| = R`)
    ((∀ (C_G c_A C_A p_minus p_plus c_s : ℝ),
        0 < C_G → 0 < c_A → 0 < C_A → 0 < p_minus → p_minus ≤ p_plus → p_plus < 3 / 2 → 0 < c_s →
        ∃ M_K : ℝ, 0 ≤ M_K ∧
          ∀ (R N : ℕ) (A : ℕ → ℝ) (s_R : ℝ) (G_c : (ℤ × ℤ × ℤ) → ℝ),
            1 ≤ R → 0 < s_R →
            (∀ l : ℕ, 1 ≤ l → 0 < A l) →
            (∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧
              G_c v ≤ C_G * A (max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)))) →
            (∀ l L : ℕ, 1 ≤ l → l ≤ L →
              c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
              A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) →
            c_s * (R : ℝ) ^ 3 * Real.sqrt (A R) ≤ s_R →
            (1 / s_R ^ 2) * ∑ i ∈ cubePts (0, 0, 0) N, ∑ j ∈ cubePts (0, 0, 0) N,
              w_wt (pt R i) * w_wt (pt R j) * G_c (i - j) ≤ M_K) ∧
     -- Clauses D2 & D3: Extension of `X_k` and `P` from `IsTest` to all `SchwartzMap (ℝ × ℝ × ℝ) ℝ`
     (∀ (Δ C_K3 C_proxy C_var c_mean : ℝ)
        (R : ℕ → ℕ) (S : ℕ → ℝ)
        (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
        [∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
        (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
        [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P],
        1 / 2 < Δ → Δ < 3 / 4 → 0 ≤ C_K3 → 0 ≤ C_proxy → 0 ≤ C_var →
        (∀ k, 1 ≤ R k) → Filter.Tendsto R Filter.atTop Filter.atTop → (∀ k, 0 < S k) →
        let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
          (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
        let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
          ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
        -- Finite-box and absolutely-convergent full-lattice smears for any Schwartz test
        let X_box : ℕ → ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k L f σ =>
          (S k)⁻¹ * ∑ i ∈ cubePts (0, 0, 0) (L * R k), f (pt (R k) i) * spinVal (σ i)
        let X_k : ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k f σ =>
          (S k)⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt (R k) i) * spinVal (σ i)
        -- Box-level uniform `(K3)` second-moment bound (from Connector A3 directly!)
        (∀ (k L : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          ∫ σ, (X_box k L f σ) ^ 2 ∂(μ k) ≤
            C_K3 * ((((R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ cubePts (0, 0, 0) (L * R k), (f (pt (R k) i)) ^ 2) +
              ((((R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ cubePts (0, 0, 0) (L * R k), |f (pt (R k) i)|) ^ 2))) →
        -- Box-level uniform exponential moment bound across ALL `k` AND `L` (from Step 3 + D1!)
        (∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (a : ℝ), ∃ M_exp : ℝ, ∀ (k L : ℕ),
          MeasureTheory.Integrable (fun σ => Real.exp (a * X_box k L f σ)) (μ k) ∧
          ∫ σ, Real.exp (a * X_box k L f σ) ∂(μ k) ≤ M_exp) →
        -- Existing limit law `P` on `IsTest` (from Connector C): a.e. linear, joint charFns,
        -- `(2.1)`, `(2.2)`, `E ω(g) = c_mean * ∫ g`, and Euclidean invariance
        (∀ (a b : ℝ) (g1 g2 : (ℝ × ℝ × ℝ) → ℝ), IsTest g1 → IsTest g2 →
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * g1 x + b * g2 x)) =ᵐ[P]
            (fun ω => a * ω g1 + b * ω g2)) →
        (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          (∀ l, HasCompactSupport ((g l : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ)) →
          ∀ t : Fin d → ℝ,
            Filter.Tendsto
              (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_k k (g l) σ : ℝ) : ℂ)) ∂(μ k))
              Filter.atTop
              (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) →
        (∀ g : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
          HasCompactSupport ((g : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
          Real.log (∫ ω, Real.exp (ω g - ∫ ω', ω' g ∂P) ∂P) ≤ C_proxy * I_cont (fun x => |g x|) ∧
          (∫ ω, (ω g - ∫ ω', ω' g ∂P) ^ 2 ∂P) ≤ C_var * ∫ x : ℝ × ℝ × ℝ, (g x) ^ 2 ∂MeasureTheory.volume ∧
          (∫ ω, ω g ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, g x ∂MeasureTheory.volume) →
        (∀ (T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)), IsEuclMap T →
          ∀ g : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
            HasCompactSupport ((g : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
            (∫ ω, Complex.exp (Complex.I * (ω (fun x => g (T x)) : ℂ)) ∂P) =
              ∫ ω, Complex.exp (Complex.I * (ω g : ℂ)) ∂P) →
        -- Conclusions D2 & D3: extended field `X_bar` over ALL `SchwartzMap (ℝ × ℝ × ℝ) ℝ` on `(Ω, P)`
        ∃ X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ,
          (∀ f, AEMeasurable (X_bar f) P) ∧
          (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
            HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
            X_bar f =ᵐ[P] (fun ω => ω f)) ∧
          (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
            X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) ∧
          (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
            Filter.Tendsto
              (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_k k (g l) σ : ℝ) : ℂ)) ∂(μ k))
              Filter.atTop
              (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P))) ∧
          (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
            Filter.Tendsto
              (fun k => ∫ σ, ∏ l : Fin d, X_k k (g l) σ ∂(μ k))
              Filter.atTop
              (nhds (∫ ω, ∏ l : Fin d, X_bar (g l) ω ∂P))) ∧
          (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
            (∀ a : ℝ, MeasureTheory.Integrable
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
            Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
              C_proxy * I_cont (fun x => |f x|) ∧
            (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
              C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
            (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) ∧
          (∀ (T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)), IsEuclMap T →
            ∀ (f f' : SchwartzMap (ℝ × ℝ × ℝ) ℝ), (∀ x, f' x = f (T x)) →
              (∫ ω, Complex.exp (Complex.I * (X_bar f' ω : ℂ)) ∂P) =
                ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P))) := by
  intro cubePts norm3 pt w_wt IsTest refl3 trans3 matApply IsEuclMap
  refine ⟨?_, ?_⟩
  · intro C_G c_A C_A p_minus p_plus c_s hCG hcA hCA hpm _ hpp hcs
    exact clauseD1_h26 C_G c_A C_A p_minus p_plus c_s hCG hcA hCA hpm hpp hcs
  · intro Δ C_K3 C_proxy C_var c_mean R S μ _ P _ hΔ0 hΔ1 hCK hCp hCv hR _ _
      K_cont I_cont X_box X_k hK3 hexp hlin hchar hlaw heucl
    obtain ⟨X, hXm, hXc, hXl, hXj, hXmom, hXlaw, hXapp⟩ :=
      core_h26 (P := P) (c_mean := c_mean) (S := S) μ
        (fun (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ) => ω f)
        (fun f => measurable_pi_apply _) (by linarith : (0 : ℝ) < Δ) hΔ1 hCK hCp hCv hR hK3 hexp
        (fun a b g1 g2 hg1 hg2 => by
          have hval : ((a • g1 + b • g2 : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) =
              fun x => a * g1 x + b * g2 x := funext fun x => by
            simp only [add_apply, smul_apply, smul_eq_mul]
          rw [hval]
          exact hlin a b g1 g2 ⟨g1.smooth', hg1⟩ ⟨g2.smooth', hg2⟩)
        (fun g hg t => by
          have h := hchar 1 (fun _ => g) (fun _ => hg) (fun _ => t)
          simp only [Fin.sum_univ_one] at h
          exact h)
        hlaw
    refine ⟨X, hXm, hXc, hXl, hXj, hXmom, hXlaw, ?_⟩
    intro T hT f f' hf'
    have hTprop : ContDiff ℝ (⊤ : ℕ∞) T ∧
        ∃ B : ℝ, 0 < B ∧ ∀ x, 1 + len_h26 x ≤ B * (1 + len_h26 (T x)) := by
      rcases hT with ⟨a, rfl⟩ | rfl | ⟨O, hO, -, rfl⟩
      · refine ⟨?_, 2 * (1 + 2 * ‖a‖), by positivity, len_bound_trans_h26 a⟩
        change ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × ℝ × ℝ => (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
        fun_prop
      · refine ⟨?_, 1, one_pos, fun x => ?_⟩
        · change ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × ℝ × ℝ => (x.1, x.2.1, -x.2.2)
          fun_prop
        · have hlen : len_h26 (refl3 x) = len_h26 x := by
            change Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + (-x.2.2) ^ 2) = _
            rw [neg_sq]
            rfl
          rw [hlen, one_mul]
      · refine ⟨?_, 1, one_pos, fun x => ?_⟩
        · change ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ × ℝ × ℝ =>
            (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2,
              O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
              O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)
          fun_prop
        · rw [one_mul]
          exact add_le_add_right (len_orthogonal_h26 hO x).ge 1
    obtain ⟨hTs, B, hB, hTB⟩ := hTprop
    obtain ⟨D, hD, -, hc⟩ := exists_cut_h26 f
    have hcomp := fun n => compact_comp_h26 hB hTB (cut_compact_h26 n f)
    have h1 := hXapp f' (fun n => (hcomp n).toSchwartzMap ((cut_h26 n f).smooth'.comp hTs))
      (D * B ^ 4) hcomp fun n x => by
        have h3 := hc n (T x)
        have h4 := mul_le_mul_of_nonneg_left (wt_comp_le_h26 hTB x)
          (by positivity : 0 ≤ D / ((n : ℝ) + 1))
        change |cut_h26 n f (T x) - f' x| ≤ _
        rw [hf']
        refine (h3.trans h4).trans_eq ?_
        ring
    have h2 := hXapp f (fun n => cut_h26 n f) D (fun n => cut_compact_h26 n f) hc
    exact tendsto_nhds_unique h1 (h2.congr fun n => (heucl T hT _ (cut_compact_h26 n f)).symm)

end IsingStableParticles.Proofs
