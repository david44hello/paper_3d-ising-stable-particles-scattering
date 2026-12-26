-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import IsingStableParticles.Proofs.Wave9Group1DeepReduction
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators

/-!
# Section 2 Step 5: Symmetry of the Limit, Short-Distance Non-Gaussianity, Linear Vector

This module proves two standalone theorems for Section 2 (Theorem 2.1, Section 2). It adds no `Defs`.

1. **`sec2_rotation_and_translation_invariance_to_limit_proof`**: rotation invariance of the tilted
 cutoff laws (uniqueness of the joint law of `(X f, X (η M))` from its characteristic function),
 and translation invariance from lattice shifts and `discErr → 0` for compactly supported
 Lipschitz tests.
2. **`sec2_short_distance_coupling_nongaussian_and_positive_linear_vector_proof`**: the numerical
 lattice bound and the `L¹` scaling, transfer of the fourth cumulant, transfer of the rescaled
 reflection covariance, and the magnetic lower bound.
-/

/-! ### Part 1: Uniqueness of the joint law and the tilted integrals -/

/-- If `(Y, Z)` and `(Y', Z)` have the same joint characteristic function, then the integrals of
`exp (I Y) exp (u Z)` and `exp (I Y') exp (u Z)` agree. -/
private lemma tilted_integral_eq_h18 {Ω : Type} [MeasurableSpace Ω] (P₀ : Measure Ω)
    [IsProbabilityMeasure P₀] (Y Y' Z : Ω → ℝ)
    (hY : AEMeasurable Y P₀) (hY' : AEMeasurable Y' P₀) (hZ : AEMeasurable Z P₀)
    (hchar : ∀ t s : ℝ,
      (∫ ω, Complex.exp (Complex.I * ((t * Y ω + s * Z ω : ℝ) : ℂ)) ∂P₀) =
        ∫ ω, Complex.exp (Complex.I * ((t * Y' ω + s * Z ω : ℝ) : ℂ)) ∂P₀) (u : ℝ) :
    (∫ ω, Complex.exp (Complex.I * (Y ω : ℂ)) * ((Real.exp (u * Z ω) : ℝ) : ℂ) ∂P₀) =
      ∫ ω, Complex.exp (Complex.I * (Y' ω : ℂ)) * ((Real.exp (u * Z ω) : ℝ) : ℂ) ∂P₀ := by
  have hYZ : AEMeasurable (fun ω => (Y ω, Z ω)) P₀ := hY.prodMk hZ
  have hYZ' : AEMeasurable (fun ω => (Y' ω, Z ω)) P₀ := hY'.prodMk hZ
  have hlaw : P₀.map (fun ω => (Y ω, Z ω)) = P₀.map (fun ω => (Y' ω, Z ω)) := by
    have := (Measure.isProbabilityMeasure_map_iff hYZ).mpr inferInstance
    have := (Measure.isProbabilityMeasure_map_iff hYZ').mpr inferInstance
    refine Measure.ext_of_charFunDual (funext fun ell => ?_)
    obtain ⟨coefY, coefZ, hell⟩ : ∃ coefY coefZ : ℝ, ∀ yy zz : ℝ,
        ell (yy, zz) = coefY * yy + coefZ * zz := by
      refine ⟨ell (1, 0), ell (0, 1), fun yy zz => ?_⟩
      have hdecomp : ((yy, zz) : ℝ × ℝ) = yy • ((1 : ℝ), (0 : ℝ)) + zz • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hcont : Continuous fun pp : ℝ × ℝ => Complex.exp ((ell pp : ℂ) * Complex.I) := by
      fun_prop
    rw [charFunDual_apply, charFunDual_apply,
      integral_map hYZ hcont.aestronglyMeasurable, integral_map hYZ' hcont.aestronglyMeasurable]
    have hts := hchar coefY coefZ
    simp only [mul_comm Complex.I] at hts
    simpa only [hell] using hts
  have hcont : Continuous fun pp : ℝ × ℝ =>
      Complex.exp (Complex.I * (pp.1 : ℂ)) * ((Real.exp (u * pp.2) : ℝ) : ℂ) := by
    fun_prop
  have hleft := integral_map hYZ
    (hcont.aestronglyMeasurable (μ := P₀.map (fun ω => (Y ω, Z ω))))
  have hright := integral_map hYZ'
    (hcont.aestronglyMeasurable (μ := P₀.map (fun ω => (Y' ω, Z ω))))
  rw [← hleft, hlaw, hright]

/-! ### Part 2: Mesh sums, rounded shifts and supports -/

/-- A normalized mesh sum over the cube of radius `M R` is at most `(2 M + 1)³` times a bound on
the summand. -/
private lemma mesh_sum_le_h18 (R M : ℕ) (hR : 1 ≤ R) (bound : ℝ) (hbound : 0 ≤ bound)
    (F : ℤ × ℤ × ℤ → ℝ) (hF : ∀ i, F i ≤ bound) :
    (1 / (R : ℝ) ^ 3) * ∑ i ∈ Finset.Icc ((0 : ℤ) - ((M * R : ℕ) : ℤ)) (0 + ((M * R : ℕ) : ℤ)) ×ˢ
        Finset.Icc ((0 : ℤ) - ((M * R : ℕ) : ℤ)) (0 + ((M * R : ℕ) : ℤ)) ×ˢ
        Finset.Icc ((0 : ℤ) - ((M * R : ℕ) : ℤ)) (0 + ((M * R : ℕ) : ℤ)), F i ≤
      (2 * (M : ℝ) + 1) ^ 3 * bound := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hcard : (Finset.Icc ((0 : ℤ) - ((M * R : ℕ) : ℤ)) (0 + ((M * R : ℕ) : ℤ))).card =
      2 * (M * R) + 1 := by
    rw [Int.card_Icc]
    omega
  have hsum := Finset.sum_le_card_nsmul
    (Finset.Icc ((0 : ℤ) - ((M * R : ℕ) : ℤ)) (0 + ((M * R : ℕ) : ℤ)) ×ˢ
        Finset.Icc ((0 : ℤ) - ((M * R : ℕ) : ℤ)) (0 + ((M * R : ℕ) : ℤ)) ×ˢ
        Finset.Icc ((0 : ℤ) - ((M * R : ℕ) : ℤ)) (0 + ((M * R : ℕ) : ℤ))) F bound
    (fun i _ => hF i)
  rw [Finset.card_product, Finset.card_product, hcard, nsmul_eq_mul] at hsum
  have hside : 2 * ((M : ℝ) * R) + 1 ≤ (2 * (M : ℝ) + 1) * R := by linarith
  have hcube : (2 * ((M : ℝ) * R) + 1) ^ 3 ≤ ((2 * (M : ℝ) + 1) * R) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hside 3
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  refine hsum.trans ?_
  push_cast
  calc _ = (2 * ((M : ℝ) * R) + 1) ^ 3 * bound := by ring
    _ ≤ ((2 * (M : ℝ) + 1) * R) ^ 3 * bound := mul_le_mul_of_nonneg_right hcube hbound
    _ = (R : ℝ) ^ 3 * ((2 * (M : ℝ) + 1) ^ 3 * bound) := by ring

/-- Rounding a shift down to the lattice of mesh `1 / R` moves it by at most `1 / R`. -/
private lemma floor_div_sub_le_h18 (shiftVal : ℝ) (R : ℕ) (hR : 1 ≤ R) :
    |((Int.floor (shiftVal * (R : ℝ)) : ℤ) : ℝ) / R - shiftVal| ≤ 1 / (R : ℝ) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hlow := Int.floor_le (shiftVal * (R : ℝ))
  have hupp := Int.lt_floor_add_one (shiftVal * (R : ℝ))
  have heq : ((Int.floor (shiftVal * (R : ℝ)) : ℤ) : ℝ) / R - shiftVal =
      (((Int.floor (shiftVal * (R : ℝ)) : ℤ) : ℝ) - shiftVal * R) / R := by
    field_simp
  rw [heq, abs_div, abs_of_pos hRpos]
  refine div_le_div_of_nonneg_right ?_ hRpos.le
  rw [abs_le]
  constructor <;> linarith

/-- Shifting by a vector of sup norm at most `W` maps the exterior of the box of size `M ≥ L + W`
into the exterior of the box of size `L`. -/
private lemma shift_exterior_h18 (L M W : ℝ) (hLM : L + W ≤ M) (x w : ℝ × ℝ × ℝ)
    (hw1 : |w.1| ≤ W) (hw2 : |w.2.1| ≤ W) (hw3 : |w.2.2| ≤ W)
    (hx : M < max |x.1| (max |x.2.1| |x.2.2|)) :
    L < max |x.1 - w.1| (max |x.2.1 - w.2.1| |x.2.2 - w.2.2|) := by
  rcases lt_max_iff.mp hx with h1 | h23
  · exact lt_max_of_lt_left (by linarith [abs_sub_abs_le_abs_sub x.1 w.1])
  · rcases lt_max_iff.mp h23 with h2 | h3
    · exact lt_max_of_lt_right
        (lt_max_of_lt_left (by linarith [abs_sub_abs_le_abs_sub x.2.1 w.2.1]))
    · exact lt_max_of_lt_right
        (lt_max_of_lt_right (by linarith [abs_sub_abs_le_abs_sub x.2.2 w.2.2]))

/-! ### Part 3: Moments from exponential moments, and stability of covariances -/

private lemma abs_pow_le_factorial_exp_h18 (x : ℝ) (j : ℕ) :
    |x| ^ j ≤ (Nat.factorial j : ℝ) * Real.exp |x| := by
  have hfac : (0 : ℝ) < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hle := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) j
  rw [div_le_iff₀ hfac] at hle
  linarith

private lemma integrable_pow_of_exp_abs_h18 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} (hW : AEMeasurable W P) (hexp : Integrable (fun ω => Real.exp |W ω|) P) (j : ℕ) :
    Integrable (fun ω => (W ω) ^ j) P := by
  refine (hexp.const_mul (Nat.factorial j : ℝ)).mono' (hW.pow_const j).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact abs_pow_le_factorial_exp_h18 (W ω) j

private lemma integrable_abs_pow_of_exp_abs_h18 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} (hW : AEMeasurable W P) (hexp : Integrable (fun ω => Real.exp |W ω|) P) (j : ℕ) :
    Integrable (fun ω => |W ω| ^ j) P := by
  simpa only [abs_pow] using (integrable_pow_of_exp_abs_h18 hW hexp j).abs

private lemma add_pow_five_le_h18 {aa bb : ℝ} (ha : 0 ≤ aa) (hb : 0 ≤ bb) :
    (aa + bb) ^ 5 ≤ 32 * (aa ^ 5 + bb ^ 5) := by
  rcases le_total aa bb with hab | hba
  · calc (aa + bb) ^ 5 ≤ (bb + bb) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      _ = 32 * bb ^ 5 := by ring
      _ ≤ 32 * (aa ^ 5 + bb ^ 5) := by linarith [pow_nonneg ha 5]
  · calc (aa + bb) ^ 5 ≤ (aa + aa) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      _ = 32 * aa ^ 5 := by ring
      _ ≤ 32 * (aa ^ 5 + bb ^ 5) := by linarith [pow_nonneg hb 5]

private lemma integrable_abs_add_abs_pow_five_h18 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {V W : Ω → ℝ} (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (hVexp : Integrable (fun ω => Real.exp |V ω|) P)
    (hWexp : Integrable (fun ω => Real.exp |W ω|) P) :
    Integrable (fun ω => (|V ω| + |W ω|) ^ 5) P := by
  refine (((integrable_abs_pow_of_exp_abs_h18 hV hVexp 5).add
    (integrable_abs_pow_of_exp_abs_h18 hW hWexp 5)).const_mul 32).mono'
    ((hV.norm.add hW.norm).pow_const 5).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact add_pow_five_le_h18 (abs_nonneg _) (abs_nonneg _)

/-- One-sided exponentials `exp (± (W - 0))` are dominated by `exp |W|`. -/
private lemma exp_centered_zero_h18 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} {M_exp : ℝ} (hW : AEMeasurable W P)
    (hexp : Integrable (fun ω => Real.exp |W ω|) P) (hle : (∫ ω, Real.exp |W ω| ∂P) ≤ M_exp) :
    Integrable (fun ω => Real.exp (W ω - 0)) P ∧
      Integrable (fun ω => Real.exp (-(W ω - 0))) P ∧
      (∫ ω, Real.exp (W ω - 0) ∂P) ≤ M_exp ∧ (∫ ω, Real.exp (-(W ω - 0)) ∂P) ≤ M_exp := by
  simp only [sub_zero]
  have hpos : Integrable (fun ω => Real.exp (W ω)) P := by
    refine hexp.mono' (Real.measurable_exp.comp_aemeasurable hW).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  have hneg : Integrable (fun ω => Real.exp (-W ω)) P := by
    refine hexp.mono' (Real.measurable_exp.comp_aemeasurable hW.neg).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (neg_le_abs _)
  exact ⟨hpos, hneg,
    (integral_mono hpos hexp fun ω => Real.exp_le_exp.mpr (le_abs_self _)).trans hle,
    (integral_mono hneg hexp fun ω => Real.exp_le_exp.mpr (neg_le_abs _)).trans hle⟩

private lemma sq_mul_le_exp_h18 (y z : ℝ) :
    |y| ^ 2 * |z| ≤ 4 * Real.exp |y| + 2 * Real.exp |z| := by
  have hy := abs_pow_le_factorial_exp_h18 y 3
  have hz := abs_pow_le_factorial_exp_h18 z 3
  have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at hy hz
  have hamgm : 0 ≤ (|y| - |z|) ^ 2 * (2 * |y| + |z|) := by positivity
  nlinarith

/-- Truncation at level `T`:
`|y| |z - z₀| ≤ T |z - z₀| + (8 exp |y| + 2 exp |z| + 2 exp |z₀|) / T`. -/
private lemma abs_mul_sub_le_trunc_h18 (y z z₀ T : ℝ) (hT : 0 < T) :
    |y| * |z - z₀| ≤
      T * |z - z₀| + (8 * Real.exp |y| + 2 * Real.exp |z| + 2 * Real.exp |z₀|) / T := by
  have hdiff : |z - z₀| ≤ |z| + |z₀| := abs_sub _ _
  have hlevel : |y| ≤ T + |y| ^ 2 / T := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hT]
    nlinarith [sq_nonneg (|y| - T), abs_nonneg y]
  have htail : |y| ^ 2 * |z - z₀| ≤ 8 * Real.exp |y| + 2 * Real.exp |z| + 2 * Real.exp |z₀| := by
    calc |y| ^ 2 * |z - z₀| ≤ |y| ^ 2 * (|z| + |z₀|) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = |y| ^ 2 * |z| + |y| ^ 2 * |z₀| := by ring
      _ ≤ _ := by linarith [sq_mul_le_exp_h18 y z, sq_mul_le_exp_h18 y z₀]
  calc |y| * |z - z₀| ≤ (T + |y| ^ 2 / T) * |z - z₀| :=
        mul_le_mul_of_nonneg_right hlevel (abs_nonneg _)
    _ = T * |z - z₀| + |y| ^ 2 * |z - z₀| / T := by ring
    _ ≤ _ := by linarith [div_le_div_of_nonneg_right htail hT.le]

private lemma integrable_mul_of_exp_abs_h18 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {V W : Ω → ℝ} (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (hVexp : Integrable (fun ω => Real.exp |V ω|) P)
    (hWexp : Integrable (fun ω => Real.exp |W ω|) P) :
    Integrable (fun ω => V ω * W ω) P := by
  refine ((integrable_pow_of_exp_abs_h18 hV hVexp 2).add
    (integrable_pow_of_exp_abs_h18 hW hWexp 2)).mono' (hV.mul hW).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  change ‖V ω * W ω‖ ≤ V ω ^ 2 + W ω ^ 2
  rw [Real.norm_eq_abs, abs_mul, ← sq_abs (V ω), ← sq_abs (W ω)]
  nlinarith [sq_nonneg (|V ω| - |W ω|), sq_nonneg (|V ω|), sq_nonneg (|W ω|)]

private lemma abs_integral_le_of_exp_abs_h18 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} {M_exp : ℝ} (hW : AEMeasurable W P)
    (hexp : Integrable (fun ω => Real.exp |W ω|) P) (hle : (∫ ω, Real.exp |W ω| ∂P) ≤ M_exp) :
    Integrable W P ∧ |∫ ω, W ω ∂P| ≤ M_exp := by
  have hint : Integrable W P := by
    simpa only [pow_one] using integrable_pow_of_exp_abs_h18 hW hexp 1
  refine ⟨hint, (abs_integral_le_integral_abs).trans ((integral_mono hint.abs hexp ?_).trans hle)⟩
  intro ω
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |W ω|)

private lemma abs_integral_sub_le_h18 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {V W : Ω → ℝ} {δ : ℝ} (hV : Integrable V P) (hW : Integrable W P)
    (hle : (∫ ω, |V ω - W ω| ∂P) ≤ δ) :
    |(∫ ω, V ω ∂P) - ∫ ω, W ω ∂P| ≤ δ := by
  rw [← integral_sub hV hW]
  exact abs_integral_le_integral_abs.trans hle

/-- Stability of `E[Y Z]` under an `L¹` perturbation, for uniformly bounded exponential moments. -/
private lemma abs_mixed_moment_sub_le_h18 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Z Y₀ Z₀ : Ω → ℝ} {M_exp δ T : ℝ} (hT : 0 < T)
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hY₀ : AEMeasurable Y₀ P) (hZ₀ : AEMeasurable Z₀ P)
    (hYe : Integrable (fun ω => Real.exp |Y ω|) P ∧ (∫ ω, Real.exp |Y ω| ∂P) ≤ M_exp)
    (hZe : Integrable (fun ω => Real.exp |Z ω|) P ∧ (∫ ω, Real.exp |Z ω| ∂P) ≤ M_exp)
    (hYe₀ : Integrable (fun ω => Real.exp |Y₀ ω|) P ∧ (∫ ω, Real.exp |Y₀ ω| ∂P) ≤ M_exp)
    (hZe₀ : Integrable (fun ω => Real.exp |Z₀ ω|) P ∧ (∫ ω, Real.exp |Z₀ ω| ∂P) ≤ M_exp)
    (hYd : Integrable (fun ω => |Y ω - Y₀ ω|) P ∧ (∫ ω, |Y ω - Y₀ ω| ∂P) ≤ δ)
    (hZd : Integrable (fun ω => |Z ω - Z₀ ω|) P ∧ (∫ ω, |Z ω - Z₀ ω| ∂P) ≤ δ) :
    |(∫ ω, Y ω * Z ω ∂P) - ∫ ω, Y₀ ω * Z₀ ω ∂P| ≤ 2 * T * δ + 24 * M_exp / T := by
  have hYZ := integrable_mul_of_exp_abs_h18 hY hZ hYe.1 hZe.1
  have hYZ₀ := integrable_mul_of_exp_abs_h18 hY₀ hZ₀ hYe₀.1 hZe₀.1
  have hpoint : ∀ ω, |Y ω * Z ω - Y₀ ω * Z₀ ω| ≤
      T * |Z ω - Z₀ ω| + T * |Y ω - Y₀ ω| +
        (10 / T * Real.exp |Y ω| + 2 / T * Real.exp |Z ω| + 2 / T * Real.exp |Y₀ ω| +
          10 / T * Real.exp |Z₀ ω|) := by
    intro ω
    have hsplit : Y ω * Z ω - Y₀ ω * Z₀ ω =
        Y ω * (Z ω - Z₀ ω) + Z₀ ω * (Y ω - Y₀ ω) := by ring
    have h1 := abs_mul_sub_le_trunc_h18 (Y ω) (Z ω) (Z₀ ω) T hT
    have h2 := abs_mul_sub_le_trunc_h18 (Z₀ ω) (Y ω) (Y₀ ω) T hT
    calc |Y ω * Z ω - Y₀ ω * Z₀ ω|
        ≤ |Y ω| * |Z ω - Z₀ ω| + |Z₀ ω| * |Y ω - Y₀ ω| := by
          rw [hsplit, ← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  have hi1 := hZd.1.const_mul T
  have hi2 := hYd.1.const_mul T
  have hi3 := hYe.1.const_mul (10 / T)
  have hi4 := hZe.1.const_mul (2 / T)
  have hi5 := hYe₀.1.const_mul (2 / T)
  have hi6 := hZe₀.1.const_mul (10 / T)
  have hi12 : Integrable (fun ω => T * |Z ω - Z₀ ω| + T * |Y ω - Y₀ ω|) P := hi1.add hi2
  have hi34 : Integrable (fun ω => 10 / T * Real.exp |Y ω| + 2 / T * Real.exp |Z ω|) P :=
    hi3.add hi4
  have hi35 : Integrable (fun ω => 10 / T * Real.exp |Y ω| + 2 / T * Real.exp |Z ω| +
      2 / T * Real.exp |Y₀ ω|) P := hi34.add hi5
  have hi36 : Integrable (fun ω => 10 / T * Real.exp |Y ω| + 2 / T * Real.exp |Z ω| +
      2 / T * Real.exp |Y₀ ω| + 10 / T * Real.exp |Z₀ ω|) P := hi35.add hi6
  rw [← integral_sub hYZ hYZ₀]
  calc |∫ ω, (Y ω * Z ω - Y₀ ω * Z₀ ω) ∂P|
      ≤ ∫ ω, |Y ω * Z ω - Y₀ ω * Z₀ ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (T * |Z ω - Z₀ ω| + T * |Y ω - Y₀ ω| +
        (10 / T * Real.exp |Y ω| + 2 / T * Real.exp |Z ω| + 2 / T * Real.exp |Y₀ ω| +
          10 / T * Real.exp |Z₀ ω|)) ∂P :=
        integral_mono (hYZ.sub hYZ₀).abs (hi12.add hi36) hpoint
    _ = T * (∫ ω, |Z ω - Z₀ ω| ∂P) + T * (∫ ω, |Y ω - Y₀ ω| ∂P) +
        (10 / T * (∫ ω, Real.exp |Y ω| ∂P) + 2 / T * (∫ ω, Real.exp |Z ω| ∂P) +
          2 / T * (∫ ω, Real.exp |Y₀ ω| ∂P) + 10 / T * (∫ ω, Real.exp |Z₀ ω| ∂P)) := by
        rw [integral_add hi12 hi36, integral_add hi1 hi2, integral_add hi35 hi6,
          integral_add hi34 hi5, integral_add hi3 hi4]
        simp only [integral_const_mul]
    _ ≤ T * δ + T * δ + (10 / T * M_exp + 2 / T * M_exp + 2 / T * M_exp + 10 / T * M_exp) := by
        gcongr
        exacts [hZd.2, hYd.2, hYe.2, hZe.2, hYe₀.2, hZe₀.2]
    _ = 2 * T * δ + 24 * M_exp / T := by ring

/-- Stability of covariances under an `L¹` perturbation. -/
private lemma abs_cov_sub_le_h18 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Y Z Y₀ Z₀ : Ω → ℝ} {M_exp δ T : ℝ} (hT : 0 < T)
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hY₀ : AEMeasurable Y₀ P) (hZ₀ : AEMeasurable Z₀ P)
    (hYe : Integrable (fun ω => Real.exp |Y ω|) P ∧ (∫ ω, Real.exp |Y ω| ∂P) ≤ M_exp)
    (hZe : Integrable (fun ω => Real.exp |Z ω|) P ∧ (∫ ω, Real.exp |Z ω| ∂P) ≤ M_exp)
    (hYe₀ : Integrable (fun ω => Real.exp |Y₀ ω|) P ∧ (∫ ω, Real.exp |Y₀ ω| ∂P) ≤ M_exp)
    (hZe₀ : Integrable (fun ω => Real.exp |Z₀ ω|) P ∧ (∫ ω, Real.exp |Z₀ ω| ∂P) ≤ M_exp)
    (hYd : Integrable (fun ω => |Y ω - Y₀ ω|) P ∧ (∫ ω, |Y ω - Y₀ ω| ∂P) ≤ δ)
    (hZd : Integrable (fun ω => |Z ω - Z₀ ω|) P ∧ (∫ ω, |Z ω - Z₀ ω| ∂P) ≤ δ) :
    |((∫ ω, Y ω * Z ω ∂P) - (∫ ω, Y ω ∂P) * ∫ ω, Z ω ∂P) -
        ((∫ ω, Y₀ ω * Z₀ ω ∂P) - (∫ ω, Y₀ ω ∂P) * ∫ ω, Z₀ ω ∂P)| ≤
      2 * T * δ + 24 * M_exp / T + 2 * M_exp * δ := by
  have hmix := abs_mixed_moment_sub_le_h18 hT hY hZ hY₀ hZ₀ hYe hZe hYe₀ hZe₀ hYd hZd
  obtain ⟨hYi, hYm⟩ := abs_integral_le_of_exp_abs_h18 hY hYe.1 hYe.2
  obtain ⟨hZi, -⟩ := abs_integral_le_of_exp_abs_h18 hZ hZe.1 hZe.2
  obtain ⟨hYi₀, -⟩ := abs_integral_le_of_exp_abs_h18 hY₀ hYe₀.1 hYe₀.2
  obtain ⟨hZi₀, hZm₀⟩ := abs_integral_le_of_exp_abs_h18 hZ₀ hZe₀.1 hZe₀.2
  have hdY := abs_integral_sub_le_h18 hYi hYi₀ hYd.2
  have hdZ := abs_integral_sub_le_h18 hZi hZi₀ hZd.2
  have hM : 0 ≤ M_exp := (abs_nonneg _).trans hYm
  have hprod : |(∫ ω, Y ω ∂P) * (∫ ω, Z ω ∂P) - (∫ ω, Y₀ ω ∂P) * ∫ ω, Z₀ ω ∂P| ≤
      2 * M_exp * δ := by
    have hsplit : (∫ ω, Y ω ∂P) * (∫ ω, Z ω ∂P) - (∫ ω, Y₀ ω ∂P) * (∫ ω, Z₀ ω ∂P) =
        (∫ ω, Y ω ∂P) * ((∫ ω, Z ω ∂P) - ∫ ω, Z₀ ω ∂P) +
          (∫ ω, Z₀ ω ∂P) * ((∫ ω, Y ω ∂P) - ∫ ω, Y₀ ω ∂P) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hYm hdZ (abs_nonneg _) hM
    have h2 := mul_le_mul hZm₀ hdY (abs_nonneg _) hM
    linarith
  have hregroup : ((∫ ω, Y ω * Z ω ∂P) - (∫ ω, Y ω ∂P) * ∫ ω, Z ω ∂P) -
        ((∫ ω, Y₀ ω * Z₀ ω ∂P) - (∫ ω, Y₀ ω ∂P) * ∫ ω, Z₀ ω ∂P) =
      ((∫ ω, Y ω * Z ω ∂P) - ∫ ω, Y₀ ω * Z₀ ω ∂P) -
        ((∫ ω, Y ω ∂P) * (∫ ω, Z ω ∂P) - (∫ ω, Y₀ ω ∂P) * ∫ ω, Z₀ ω ∂P) := by ring
  rw [hregroup]
  exact (abs_sub _ _).trans (add_le_add hmix hprod)

/-- The rescaling factors `b ^ Δ` are positive and tend to zero. -/
private lemma rpow_scale_tendsto_h18 {Δ : ℝ} {b : ℕ → ℝ} (hΔ : 0 < Δ)
    (hb0 : Tendsto b atTop (𝓝 0)) : Tendsto (fun n => (b n) ^ Δ) atTop (𝓝 0) := by
  have hcomp := (Real.continuousAt_rpow_const 0 Δ (Or.inr hΔ.le)).tendsto.comp hb0
  rw [Real.zero_rpow hΔ.ne'] at hcomp
  exact hcomp

/-- Rescaling an `L¹` coupling bound. -/
private lemma scaled_coupling_h18 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {V W : Ω → ℝ} {scale bound : ℝ} (hscale : 0 ≤ scale)
    (hint : Integrable (fun ω => |V ω - W ω|) P) (hle : (∫ ω, |V ω - W ω| ∂P) ≤ bound) :
    Integrable (fun ω => |scale * V ω - scale * W ω|) P ∧
      (∫ ω, |scale * V ω - scale * W ω| ∂P) ≤ scale * bound := by
  have heq : ∀ ω, |scale * V ω - scale * W ω| = scale * |V ω - W ω| := fun ω => by
    rw [← mul_sub, abs_mul, abs_of_nonneg hscale]
  simp only [heq, integral_const_mul]
  exact ⟨hint.const_mul scale, mul_le_mul_of_nonneg_left hle hscale⟩

/-! ### Main theorem 1 -/

/-- Theorem 1 (standalone, Section 2 Step 5a, `P285–290`):
1. **Rotation invariance from radial cutoffs:** Let `P₀` be a probability measure on `Ω`, `Test` a
 real vector space with linear rotation action `act r`, `X : Test → Ω → ℝ` a.s. `ℝ`-linear,
 `charFn₀ (act r f) = charFn₀ f` for all `r, f`, and `η : ℕ → Test` rotation-invariant
 (`act r (η M) = η M`) with all exponential moments of `X (η M)`. Then for every `M`, `u : ℝ`,
 the tilted law has identical characteristic function at `act r f` and `f`:
 `(∫ ω, exp(I X(act r f) + u X(η M)) ∂P₀) / (∫ ω, exp(u X(η M)) ∂P₀) =
 (∫ ω, exp(I X(f) + u X(η M)) ∂P₀) / (∫ ω, exp(u X(η M)) ∂P₀)`.
 Consequently any pointwise `M → ∞` limit `charFn_X` is rotation-invariant (`charFn_X (act r f) = charFn_X f`).
2. **Translation invariance from homogeneous lattice + compactly supported Lipschitz tests:**
 For any `f : (ℝ × ℝ × ℝ) → ℝ` supported inside `[-L, L]³` and `K_lip`-Lipschitz (in `ℓ∞` or `ℓ²`),
 with `discErr k g h := Real.sqrt (meshL2 k (g - h)) + meshL1 k (g - h)` where `meshL2` and
 `meshL1` are the `R_k^{-3}`-normalized lattice sums on `cubePts 0 ((L + ⌈|a|∞⌉ + 2) * R_k)`:
 proves that for `v_k = (⌊a₁ R_k⌋, ⌊a₂ R_k⌋, ⌊a₃ R_k⌋)`, `discErr k (shift a f) (shift (v_k/R_k) f) → 0`
 as `R_k → ∞`, hence from lattice translation invariance + `‖charFn_k g - charFn_k h‖ ≤ C * discErr k g h`,
 `charFn_k (shift a f) - charFn_k f → 0` and any limit `charFn_X` is translation-invariant! -/
theorem sec2_rotation_and_translation_invariance_to_limit_proof :
    -- Clause 1: rotation invariance of the tilted cutoff laws and their `M → ∞` limit
    (∀ (Ω Test Rot : Type) [MeasurableSpace Ω] (P₀ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure P₀]
      [AddCommGroup Test] [Module ℝ Test]
      (act : Rot → Test →ₗ[ℝ] Test)
      (X : Test → Ω → ℝ),
      (∀ f, AEMeasurable (X f) P₀) →
      (∀ (a b : ℝ) (f g : Test),
        (fun ω => X (a • f + b • g) ω) =ᵐ[P₀] (fun ω => a * X f ω + b * X g ω)) →
      -- Zero-field characteristic functional is `Rot`-invariant
      (∀ (r : Rot) (f : Test),
        (∫ ω, Complex.exp (Complex.I * (X (act r f) ω : ℂ)) ∂P₀) =
          ∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂P₀) →
      ∀ (u : ℝ) (η : ℕ → Test),
        (∀ M r, act r (η M) = η M) →
        (∀ M, MeasureTheory.Integrable (fun ω => Real.exp (u * X (η M) ω)) P₀) →
        let charFn_M : ℕ → Test → ℂ := fun M f =>
          (∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) * ((Real.exp (u * X (η M) ω) : ℝ) : ℂ) ∂P₀) /
            ((∫ ω, Real.exp (u * X (η M) ω) ∂P₀ : ℝ) : ℂ)
        (∀ M r f, charFn_M M (act r f) = charFn_M M f) ∧
        (∀ (charFn_X : Test → ℂ),
          (∀ f, Filter.Tendsto (fun M => charFn_M M f) Filter.atTop (nhds (charFn_X f))) →
          ∀ r f, charFn_X (act r f) = charFn_X f)) ∧
    -- Clause 2: translation invariance from lattice shifts + proved `discErr → 0` for compactly supported Lipschitz `f`
    (∀ (R : ℕ → ℕ) (charFn_k : ℕ → ((ℝ × ℝ × ℝ) → ℝ) → ℂ) (C_cont : ℝ),
      (∀ k, 1 ≤ R k) → Filter.Tendsto R Filter.atTop Filter.atTop → 0 ≤ C_cont →
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let shift : (ℝ × ℝ × ℝ) → ((ℝ × ℝ × ℝ) → ℝ) → ((ℝ × ℝ × ℝ) → ℝ) :=
        fun a f x => f (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
      let meshL2 : ℕ → ℕ → ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun k M_box g =>
        (1 / (R k : ℝ) ^ 3) * ∑ i ∈ cubePts (0, 0, 0) (M_box * R k),
          (g ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)) ^ 2
      let meshL1 : ℕ → ℕ → ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun k M_box g =>
        (1 / (R k : ℝ) ^ 3) * ∑ i ∈ cubePts (0, 0, 0) (M_box * R k),
          |g ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)|
      -- Lattice translation invariance for tests vanishing outside a bounded box
      (∀ (k : ℕ) (M_s : ℕ) (v : ℤ × ℤ × ℤ) (g : (ℝ × ℝ × ℝ) → ℝ),
        (∀ x : ℝ × ℝ × ℝ, (M_s : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
        charFn_k k (shift ((v.1 : ℝ) / R k, (v.2.1 : ℝ) / R k, (v.2.2 : ℝ) / R k) g) =
          charFn_k k g) →
      ∀ (L : ℕ) (K_lip : ℝ) (f : (ℝ × ℝ × ℝ) → ℝ) (a : ℝ × ℝ × ℝ),
        1 ≤ L → 0 ≤ K_lip →
        -- `f` supported in `[-L, L]³` and `K_lip`-Lipschitz in `ℓ∞`
        (∀ x : ℝ × ℝ × ℝ, (L : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → f x = 0) →
        (∀ x y : ℝ × ℝ × ℝ,
          |f x - f y| ≤ K_lip * max |x.1 - y.1| (max |x.2.1 - y.2.1| |x.2.2 - y.2.2|)) →
        let M_box : ℕ := L + Nat.ceil (max |a.1| (max |a.2.1| |a.2.2|)) + 2
        let roundShift : ℕ → ℤ × ℤ × ℤ := fun k =>
          (Int.floor (a.1 * (R k : ℝ)), Int.floor (a.2.1 * (R k : ℝ)), Int.floor (a.2.2 * (R k : ℝ)))
        let discErr : ℕ → ((ℝ × ℝ × ℝ) → ℝ) → ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun k g h =>
          Real.sqrt (meshL2 k M_box (fun x => g x - h x)) + meshL1 k M_box (fun x => g x - h x)
        -- Proved: `discErr → 0`
        Filter.Tendsto (fun k =>
          discErr k (shift a f)
            (shift (((roundShift k).1 : ℝ) / R k, ((roundShift k).2.1 : ℝ) / R k,
              ((roundShift k).2.2 : ℝ) / R k) f)) Filter.atTop (nhds 0) ∧
        -- Under the Step 3 continuity bound (for `g, h` vanishing outside `[-M_box, M_box]³`),
        -- `charFn_k (shift a f) - charFn_k f → 0` and any limit is shift-invariant
        ((∀ k g h,
            (∀ x : ℝ × ℝ × ℝ, (M_box : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
            (∀ x : ℝ × ℝ × ℝ, (M_box : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → h x = 0) →
            ‖charFn_k k g - charFn_k k h‖ ≤ C_cont * discErr k g h) →
          Filter.Tendsto (fun k => charFn_k k (shift a f) - charFn_k k f) Filter.atTop (nhds 0) ∧
          ∀ charFn_X : ((ℝ × ℝ × ℝ) → ℝ) → ℂ,
            Filter.Tendsto (fun k => charFn_k k f) Filter.atTop (nhds (charFn_X f)) →
            Filter.Tendsto (fun k => charFn_k k (shift a f)) Filter.atTop (nhds (charFn_X (shift a f))) →
            charFn_X (shift a f) = charFn_X f)) := by
  refine ⟨?_, ?_⟩
  · -- Clause 1
    intro Ω Test Rot _ P₀ _ _ _ act X hXm hXlin hchar u η hη _ charFn_M
    have hrot : ∀ M r f, charFn_M M (act r f) = charFn_M M f := by
      intro M r f
      have hjoint : ∀ t s : ℝ,
          (∫ ω, Complex.exp (Complex.I * ((t * X (act r f) ω + s * X (η M) ω : ℝ) : ℂ)) ∂P₀) =
            ∫ ω, Complex.exp (Complex.I * ((t * X f ω + s * X (η M) ω : ℝ) : ℂ)) ∂P₀ := by
        intro t s
        have hact : act r (t • f + s • η M) = t • act r f + s • η M := by
          rw [map_add, map_smul, map_smul, hη M r]
        have hinv := hchar r (t • f + s • η M)
        rw [hact] at hinv
        calc _ = ∫ ω, Complex.exp (Complex.I * (X (t • act r f + s • η M) ω : ℂ)) ∂P₀ :=
              integral_congr_ae ((hXlin t s (act r f) (η M)).mono fun ω hω => by
                simp only at hω ⊢; rw [hω])
          _ = ∫ ω, Complex.exp (Complex.I * (X (t • f + s • η M) ω : ℂ)) ∂P₀ := hinv
          _ = _ := integral_congr_ae ((hXlin t s f (η M)).mono fun ω hω => by
                simp only at hω ⊢; rw [hω])
      exact congrArg (· / ((∫ ω, Real.exp (u * X (η M) ω) ∂P₀ : ℝ) : ℂ))
        (tilted_integral_eq_h18 P₀ (X (act r f)) (X f) (X (η M)) (hXm _) (hXm _) (hXm _) hjoint u)
    refine ⟨hrot, fun charFn_X hlim r f => ?_⟩
    refine tendsto_nhds_unique (hlim (act r f)) ?_
    simpa only [hrot] using hlim f
  · -- Clause 2
    intro R charFn_k C_cont hR1 hRtend _ cubePts shift meshL2 meshL1 hinv L K_lip f a _ hK
      hsupp hlip M_box roundShift discErr
    have hRpos : ∀ k, (0 : ℝ) < (R k : ℝ) := fun k => by exact_mod_cast hR1 k
    have hdiff : ∀ k (x : ℝ × ℝ × ℝ),
        |shift a f x - shift (((roundShift k).1 : ℝ) / R k, ((roundShift k).2.1 : ℝ) / R k,
          ((roundShift k).2.2 : ℝ) / R k) f x| ≤ K_lip / R k := by
      intro k x
      have hstep : ∀ xx aa : ℝ,
          |(xx - aa) - (xx - ((Int.floor (aa * (R k : ℝ)) : ℤ) : ℝ) / R k)| ≤ 1 / (R k : ℝ) := by
        intro xx aa
        rw [show (xx - aa) - (xx - ((Int.floor (aa * (R k : ℝ)) : ℤ) : ℝ) / R k) =
          ((Int.floor (aa * (R k : ℝ)) : ℤ) : ℝ) / R k - aa by ring]
        exact floor_div_sub_le_h18 aa (R k) (hR1 k)
      refine (hlip _ _).trans ?_
      rw [div_eq_mul_one_div K_lip]
      exact mul_le_mul_of_nonneg_left
        (max_le (hstep x.1 a.1) (max_le (hstep x.2.1 a.2.1) (hstep x.2.2 a.2.2))) hK
    have hδ : Tendsto (fun k => K_lip / (R k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hRtend)
    have hdisc : Tendsto (fun k =>
        discErr k (shift a f)
          (shift (((roundShift k).1 : ℝ) / R k, ((roundShift k).2.1 : ℝ) / R k,
            ((roundShift k).2.2 : ℝ) / R k) f)) atTop (𝓝 0) := by
      have hupper : Tendsto (fun k =>
          Real.sqrt ((2 * (M_box : ℝ) + 1) ^ 3 * (K_lip / (R k : ℝ)) ^ 2) +
            (2 * (M_box : ℝ) + 1) ^ 3 * (K_lip / (R k : ℝ))) atTop (𝓝 0) := by
        have hsq := (Real.continuous_sqrt.tendsto _).comp
          ((hδ.pow 2).const_mul ((2 * (M_box : ℝ) + 1) ^ 3))
        have hadd := hsq.add (hδ.const_mul ((2 * (M_box : ℝ) + 1) ^ 3))
        simpa using hadd
      refine squeeze_zero (fun k => ?_) (fun k => ?_) hupper
      · have hRk := hRpos k
        refine add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) ?_)
        exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      · have hδnn : 0 ≤ K_lip / (R k : ℝ) := div_nonneg hK (hRpos k).le
        refine add_le_add (Real.sqrt_le_sqrt ?_) ?_
        · refine mesh_sum_le_h18 (R k) M_box (hR1 k) _ (by positivity) _ fun i => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdiff k _) 2
        · exact mesh_sum_le_h18 (R k) M_box (hR1 k) _ hδnn _ fun i => hdiff k _
    refine ⟨hdisc, fun hcontb => ?_⟩
    -- supports of the two shifted tests lie in the box of size `M_box`
    have hceil : max |a.1| (max |a.2.1| |a.2.2|) ≤
        (Nat.ceil (max |a.1| (max |a.2.1| |a.2.2|)) : ℝ) := Nat.le_ceil _
    have hMbox : (M_box : ℝ) =
        (L : ℝ) + (Nat.ceil (max |a.1| (max |a.2.1| |a.2.2|)) : ℝ) + 2 := by
      simp only [M_box]
      push_cast
      ring
    have ha1 : |a.1| ≤ max |a.1| (max |a.2.1| |a.2.2|) := le_max_left _ _
    have ha2 : |a.2.1| ≤ max |a.1| (max |a.2.1| |a.2.2|) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have ha3 : |a.2.2| ≤ max |a.1| (max |a.2.1| |a.2.2|) :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hvan : ∀ x : ℝ × ℝ × ℝ, (M_box : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) →
        shift a f x = 0 := by
      intro x hx
      exact hsupp _ (shift_exterior_h18 L M_box (max |a.1| (max |a.2.1| |a.2.2|))
        (by linarith) x a ha1 ha2 ha3 hx)
    have hround : ∀ k (aa : ℝ), |aa| ≤ max |a.1| (max |a.2.1| |a.2.2|) →
        |((Int.floor (aa * (R k : ℝ)) : ℤ) : ℝ) / R k| ≤
          max |a.1| (max |a.2.1| |a.2.2|) + 1 := by
      intro k aa haa
      have hfl := floor_div_sub_le_h18 aa (R k) (hR1 k)
      have hinvR : 1 / (R k : ℝ) ≤ 1 := by
        rw [div_le_one (hRpos k)]
        exact_mod_cast hR1 k
      have htri := abs_sub_abs_le_abs_sub (((Int.floor (aa * (R k : ℝ)) : ℤ) : ℝ) / R k) aa
      linarith
    have hvan' : ∀ k (x : ℝ × ℝ × ℝ), (M_box : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) →
        shift (((roundShift k).1 : ℝ) / R k, ((roundShift k).2.1 : ℝ) / R k,
          ((roundShift k).2.2 : ℝ) / R k) f x = 0 := by
      intro k x hx
      exact hsupp _ (shift_exterior_h18 L M_box (max |a.1| (max |a.2.1| |a.2.2|) + 1)
        (by linarith) x (((roundShift k).1 : ℝ) / R k, ((roundShift k).2.1 : ℝ) / R k,
          ((roundShift k).2.2 : ℝ) / R k)
        (hround k a.1 ha1) (hround k a.2.1 ha2) (hround k a.2.2 ha3) hx)
    have hmain : Tendsto (fun k => charFn_k k (shift a f) - charFn_k k f) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) (by simpa using hdisc.const_mul C_cont)
      have hbound := hcontb k _ _ hvan (hvan' k)
      rwa [hinv k L (roundShift k) f hsupp] at hbound
    exact ⟨hmain, fun charFn_X hf hsf =>
      sub_eq_zero.mp (tendsto_nhds_unique (hsf.sub hf) hmain)⟩

/-! ### Main theorem 2 -/

/-- Theorem 2 (standalone, Section 2 Step 5b, `P292–305`):
1. **Numerical part of the lattice comparison + scaling `‖f_b‖₁ = ‖f‖₁`:** The numerical bound
 `(1/S) ∑_i |f(i/R)| diffMean i ≤ u * C_χ * meshL1(f)` from `diffMean i ≤ (u/S) ∑_j G_β(j-i)` and
 `∑_j G_β ≤ C_χ S²/R³`, plus continuum scaling `∫ |b⁻³ f(x/b)| = ∫ |f|` (`‖f_b‖₁ = ‖f‖₁`); the
 coupling of the two laws is an input of Clauses 2 and 3.
2. **Non-Gaussianity (thermal regime):** From the Clause 1 coupling bound on the two limit laws `P, P₀`,
 uniform exponential moments of `b^Δ X(f_b)` (from scale-invariant `(2.1)`), and `[Hot, Thm 1.1]`
 (first 4 moments of `b^Δ X^0(f_b)` converge with 4th cumulant `κ ≠ 0`), chains with `#123`
 (`sec2_fifth_moment_truncation_and_exp_bound_to_short_dist_cumulant`) to prove that the 4th
 cumulant of `b^Δ X(f_b)` under `P` converges to `κ ≠ 0`, hence some `f_b` has nonzero 4th cumulant!
3. **Positive-norm linear reflection vector (thermal regime):** From the same short-distance coupling
 and uniform exponential moments for a positive-time test `w ≥ 0` and its reflection `ϑ w`, plus
 `[Hot, Thm 1.1]` giving `b^{2Δ} Cov_{P₀}(X^0(ϑ w_b), X^0(w_b)) → c_crit > 0`, proves
 `b^{2Δ} Cov_P(X(ϑ w_b), X(w_b)) → c_crit > 0`, hence `0 < Cov_P(X(ϑ w_b), X(w_b))` for small `b`!
4. **Magnetic axis uniform lower bound (`[Mag, (1.3)]`):** For nonnegative separated weights `w_ref, w_pos`
 and `c_lo ≤ covSpin i j` on `supp(w_ref) × supp(w_pos)`, proves
 `(1 / S²) ∑_{i, j} w_ref i * w_pos j * covSpin i j ≥ c_lo * (∑ w_ref) * (∑ w_pos) / S²`
 (which stays bounded below by a positive constant when `c_lo = c * A_R` and `S² ≤ C_S * R⁶ * A_R`,
 so the `k → ∞` limit is strictly positive!). -/
theorem sec2_short_distance_coupling_nongaussian_and_positive_linear_vector_proof :
    -- Clause 1: lattice comparison `u * C_χ * meshL1(f)` AND continuum scaling `‖f_b‖₁ = ‖f‖₁`
    ((∀ (u S C_χ : ℝ) (R : ℕ) (Λ : Finset (ℤ × ℤ × ℤ))
        (f : (ℝ × ℝ × ℝ) → ℝ) (G_β : (ℤ × ℤ × ℤ) → ℝ) (diffMean : (ℤ × ℤ × ℤ) → ℝ),
        0 ≤ u → 0 < S → 0 ≤ C_χ → 1 ≤ R →
        (∀ i ∈ Λ, 0 ≤ diffMean i ∧ diffMean i ≤ (u / S) * ∑ j ∈ Λ, G_β (j - i)) →
        (∀ i ∈ Λ, ∑ j ∈ Λ, G_β (j - i) ≤ C_χ * S ^ 2 / (R : ℝ) ^ 3) →
        (1 / S) * ∑ i ∈ Λ, |f ((i.1 : ℝ) / R, (i.2.1 : ℝ) / R, (i.2.2 : ℝ) / R)| * diffMean i ≤
          u * C_χ * ((1 / (R : ℝ) ^ 3) * ∑ i ∈ Λ,
            |f ((i.1 : ℝ) / R, (i.2.1 : ℝ) / R, (i.2.2 : ℝ) / R)|)) ∧
     (∀ (b : ℝ) (f : (ℝ × ℝ × ℝ) → ℝ), 0 < b →
        (∫ x : ℝ × ℝ × ℝ, |b ^ (-3 : ℤ) * f (x.1 / b, x.2.1 / b, x.2.2 / b)|) =
          ∫ x : ℝ × ℝ × ℝ, |f x|)) ∧
    -- Clause 2: thermal non-Gaussianity via Clause 1 + `#123` + `[Hot, Thm 1.1]`
    (∀ (Δ u C_χ L1 : ℝ) (b : ℕ → ℝ)
      (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure P]
      (X X0 : ℕ → Ω → ℝ) (m1 m2 m3 m4 : ℕ → ℝ) (κ M_exp : ℝ),
      0 < Δ → 0 ≤ C_χ → 0 ≤ L1 → 0 < M_exp → κ ≠ 0 →
      (∀ n, 0 < b n) → Filter.Tendsto b Filter.atTop (nhds 0) →
      (∀ n, AEMeasurable (X n) P ∧ AEMeasurable (X0 n) P) →
      (∀ n, MeasureTheory.Integrable (fun ω => |X n ω - X0 n ω|) P) →
      (∀ n, (∫ ω, |X n ω - X0 n ω| ∂P) ≤ |u| * C_χ * L1) →
      -- Uniform exponential moment of rescaled variables `b^Δ X_n` and `b^Δ X0_n` (from scale-invariant `(2.1)`)
      (∀ n, MeasureTheory.Integrable (fun ω => Real.exp (|(b n) ^ Δ * X n ω|)) P ∧
        (∫ ω, Real.exp (|(b n) ^ Δ * X n ω|) ∂P) ≤ M_exp) ∧
      (∀ n, MeasureTheory.Integrable (fun ω => Real.exp (|(b n) ^ Δ * X0 n ω|)) P ∧
        (∫ ω, Real.exp (|(b n) ^ Δ * X0 n ω|) ∂P) ≤ M_exp) →
      -- `[Hot, Thm 1.1]`: rescaled zero-field moments bounded and 4th cumulant → `κ ≠ 0`
      (∀ n, m1 n = ∫ ω, (b n) ^ Δ * X0 n ω ∂P ∧
            m2 n = ∫ ω, ((b n) ^ Δ * X0 n ω) ^ 2 ∂P ∧
            m3 n = ∫ ω, ((b n) ^ Δ * X0 n ω) ^ 3 ∂P ∧
            m4 n = ∫ ω, ((b n) ^ Δ * X0 n ω) ^ 4 ∂P) →
      Filter.Tendsto (fun n => m4 n - 4 * m3 n * m1 n - 3 * (m2 n) ^ 2 +
        12 * m2 n * (m1 n) ^ 2 - 6 * (m1 n) ^ 4) Filter.atTop (nhds κ) →
      let k4_P : ℕ → ℝ := fun n =>
        let a1 := ∫ ω, (b n) ^ Δ * X n ω ∂P
        let a2 := ∫ ω, ((b n) ^ Δ * X n ω) ^ 2 ∂P
        let a3 := ∫ ω, ((b n) ^ Δ * X n ω) ^ 3 ∂P
        let a4 := ∫ ω, ((b n) ^ Δ * X n ω) ^ 4 ∂P
        a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4
      Filter.Tendsto k4_P Filter.atTop (nhds κ) ∧
      ∃ n : ℕ,
        let a1 := ∫ ω, X n ω ∂P
        let a2 := ∫ ω, (X n ω) ^ 2 ∂P
        let a3 := ∫ ω, (X n ω) ^ 3 ∂P
        let a4 := ∫ ω, (X n ω) ^ 4 ∂P
        a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0) ∧
    -- Clause 3: thermal positive-norm linear reflection vector (convergence of `b^{2Δ} Cov(X(ϑ w_b), X(w_b))`)
    (∀ (Δ u C_χ L1 c_crit M_exp : ℝ) (b : ℕ → ℝ)
      (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure P]
      (X_pos X_ref X0_pos X0_ref : ℕ → Ω → ℝ),
      0 < Δ → 0 ≤ C_χ → 0 ≤ L1 → 0 < c_crit → 0 < M_exp →
      (∀ n, 0 < b n) → Filter.Tendsto b Filter.atTop (nhds 0) →
      (∀ n, AEMeasurable (X_pos n) P ∧ AEMeasurable (X_ref n) P ∧
        AEMeasurable (X0_pos n) P ∧ AEMeasurable (X0_ref n) P) →
      (∀ n, MeasureTheory.Integrable (fun ω => |X_pos n ω - X0_pos n ω|) P ∧
        (∫ ω, |X_pos n ω - X0_pos n ω| ∂P) ≤ |u| * C_χ * L1) →
      (∀ n, MeasureTheory.Integrable (fun ω => |X_ref n ω - X0_ref n ω|) P ∧
        (∫ ω, |X_ref n ω - X0_ref n ω| ∂P) ≤ |u| * C_χ * L1) →
      (∀ n, MeasureTheory.Integrable (fun ω => Real.exp (|(b n) ^ Δ * X_pos n ω|)) P ∧
        (∫ ω, Real.exp (|(b n) ^ Δ * X_pos n ω|) ∂P) ≤ M_exp) →
      (∀ n, MeasureTheory.Integrable (fun ω => Real.exp (|(b n) ^ Δ * X_ref n ω|)) P ∧
        (∫ ω, Real.exp (|(b n) ^ Δ * X_ref n ω|) ∂P) ≤ M_exp) →
      (∀ n, MeasureTheory.Integrable (fun ω => Real.exp (|(b n) ^ Δ * X0_pos n ω|)) P ∧
        (∫ ω, Real.exp (|(b n) ^ Δ * X0_pos n ω|) ∂P) ≤ M_exp) →
      (∀ n, MeasureTheory.Integrable (fun ω => Real.exp (|(b n) ^ Δ * X0_ref n ω|)) P ∧
        (∫ ω, Real.exp (|(b n) ^ Δ * X0_ref n ω|) ∂P) ≤ M_exp) →
      let covP : (Ω → ℝ) → (Ω → ℝ) → ℝ := fun Y Z =>
        (∫ ω, Y ω * Z ω ∂P) - (∫ ω, Y ω ∂P) * (∫ ω, Z ω ∂P)
      Filter.Tendsto (fun n => (b n) ^ (2 * Δ) * covP (X0_ref n) (X0_pos n))
        Filter.atTop (nhds c_crit) →
      Filter.Tendsto (fun n => (b n) ^ (2 * Δ) * covP (X_ref n) (X_pos n))
        Filter.atTop (nhds c_crit) ∧
      ∃ n : ℕ, 0 < covP (X_ref n) (X_pos n)) ∧
    -- Clause 4: magnetic regime uniform lower bound surviving `k → ∞` (`[Mag, (1.3)]`)
    (∀ (c_lo S : ℝ) (Λ : Finset (ℤ × ℤ × ℤ)) (w_ref w_pos : (ℤ × ℤ × ℤ) → ℝ)
      (covSpin : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ),
      0 < c_lo → 0 < S →
      (∀ i ∈ Λ, 0 ≤ w_ref i) → (∀ j ∈ Λ, 0 ≤ w_pos j) →
      (∀ i ∈ Λ, ∀ j ∈ Λ, 0 ≤ covSpin i j) →
      (∀ i ∈ Λ, ∀ j ∈ Λ, w_ref i * w_pos j ≠ 0 → c_lo ≤ covSpin i j) →
      c_lo * (∑ i ∈ Λ, w_ref i) * (∑ j ∈ Λ, w_pos j) / S ^ 2 ≤
        (1 / S ^ 2) * ∑ i ∈ Λ, ∑ j ∈ Λ, w_ref i * w_pos j * covSpin i j) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- Clause 1a: lattice comparison
    intro u S C_χ R Λ f G_β diffMean hu hS _ _ hdiff hsus
    have hterm : ∀ i ∈ Λ, |f ((i.1 : ℝ) / R, (i.2.1 : ℝ) / R, (i.2.2 : ℝ) / R)| * diffMean i ≤
        |f ((i.1 : ℝ) / R, (i.2.1 : ℝ) / R, (i.2.2 : ℝ) / R)| *
          ((u / S) * (C_χ * S ^ 2 / (R : ℝ) ^ 3)) := fun i hi =>
      mul_le_mul_of_nonneg_left ((hdiff i hi).2.trans
        (mul_le_mul_of_nonneg_left (hsus i hi) (div_nonneg hu hS.le))) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (one_div_pos.mpr hS).le).trans
      (le_of_eq ?_)
    rw [← Finset.sum_mul]
    field_simp
  · -- Clause 1b: continuum scaling
    intro b f hb
    have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
      Measure.prod.instIsAddHaarMeasure volume volume
    have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ × ℝ)) :=
      Measure.prod.instIsAddHaarMeasure volume volume
    have hscale := Measure.integral_comp_inv_smul (volume : Measure (ℝ × ℝ × ℝ))
      (fun x => |f x|) b
    have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp
    rw [hdim, abs_of_pos (pow_pos hb 3), smul_eq_mul] at hscale
    have hpt : ∀ x : ℝ × ℝ × ℝ, |b ^ (-3 : ℤ) * f (x.1 / b, x.2.1 / b, x.2.2 / b)| =
        (b ^ 3)⁻¹ * |f (b⁻¹ • x)| := by
      intro x
      have hzpow : b ^ (-3 : ℤ) = (b ^ 3)⁻¹ := by
        rw [zpow_neg]
        norm_cast
      have harg : ((x.1 / b, x.2.1 / b, x.2.2 / b) : ℝ × ℝ × ℝ) = b⁻¹ • x := by
        ext <;> simp [div_eq_inv_mul]
      rw [abs_mul, hzpow, harg, abs_of_pos (inv_pos.mpr (pow_pos hb 3))]
    simp only [hpt]
    rw [integral_const_mul, hscale, inv_mul_cancel_left₀ (pow_pos hb 3).ne']
  · -- Clause 2: non-Gaussianity
    intro Δ u C_χ L1 b Ω _ P _ X X0 m1 m2 m3 m4 κ M_exp hΔ _ _ hMexp hκ hb hb0 hXm hdi hdle
      hexp hmom hcrit k4_P
    obtain ⟨hXe, hXe0⟩ := hexp
    have hsc : ∀ n, 0 < (b n) ^ Δ := fun n => Real.rpow_pos_of_pos (hb n) Δ
    have hsc0 := rpow_scale_tendsto_h18 hΔ hb0
    have hYm : ∀ n, AEMeasurable (fun ω => (b n) ^ Δ * X n ω) P := fun n =>
      (hXm n).1.const_mul _
    have hYm0 : ∀ n, AEMeasurable (fun ω => (b n) ^ Δ * X0 n ω) P := fun n =>
      (hXm n).2.const_mul _
    have hcoup := fun n => scaled_coupling_h18 (hsc n).le (hdi n) (hdle n)
    have hL1 : Tendsto (fun n => ∫ ω, |(b n) ^ Δ * X n ω - (b n) ^ Δ * X0 n ω| ∂P)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _)
        (fun n => (hcoup n).2) ?_
      simpa using hsc0.mul_const (|u| * C_χ * L1)
    have hcum := (sec2_fifth_moment_truncation_and_exp_bound_to_short_dist_cumulant_proof.2.2.2
      (fun _ => Ω) (fun _ => inferInstance) (fun _ => P) (fun _ => inferInstance)
      (fun n ω => (b n) ^ Δ * X n ω) (fun n ω => (b n) ^ Δ * X0 n ω) (fun _ => 0) (fun _ => 0)
      M_exp 0 κ hMexp.le le_rfl (fun _ => by simp)
      (fun n j _ _ => ⟨integrable_pow_of_exp_abs_h18 (hYm n) (hXe n).1 j,
        integrable_pow_of_exp_abs_h18 (hYm0 n) (hXe0 n).1 j⟩)
      (fun n =>
        have hP := exp_centered_zero_h18 (hYm n) (hXe n).1 (hXe n).2
        have hP0 := exp_centered_zero_h18 (hYm0 n) (hXe0 n).1 (hXe0 n).2
        ⟨(hcoup n).1, integrable_abs_pow_of_exp_abs_h18 (hYm n) (hXe n).1 5,
          integrable_abs_pow_of_exp_abs_h18 (hYm0 n) (hXe0 n).1 5,
          integrable_abs_add_abs_pow_five_h18 (hYm n) (hYm0 n) (hXe n).1 (hXe0 n).1,
          hP.1, hP.2.1, hP0.1, hP0.2.1⟩)
      (fun n =>
        have hP := exp_centered_zero_h18 (hYm n) (hXe n).1 (hXe n).2
        have hP0 := exp_centered_zero_h18 (hYm0 n) (hXe0 n).1 (hXe0 n).2
        ⟨hP.2.2.1, hP.2.2.2, hP0.2.2.1, hP0.2.2.2⟩)
      hL1).2 (by
        simp only [pow_one]
        simpa only [fun n => (hmom n).1, fun n => (hmom n).2.1, fun n => (hmom n).2.2.1,
          fun n => (hmom n).2.2.2] using hcrit)
    simp only [pow_one] at hcum
    refine ⟨hcum, ?_⟩
    obtain ⟨n, hn⟩ := (hcum.eventually_ne hκ).exists
    refine ⟨n, fun hzero => hn ?_⟩
    simp only [mul_pow, integral_const_mul]
    calc _ = ((b n) ^ Δ) ^ 4 * ((∫ ω, (X n ω) ^ 4 ∂P) -
          4 * (∫ ω, (X n ω) ^ 3 ∂P) * (∫ ω, X n ω ∂P) - 3 * (∫ ω, (X n ω) ^ 2 ∂P) ^ 2 +
          12 * (∫ ω, (X n ω) ^ 2 ∂P) * (∫ ω, X n ω ∂P) ^ 2 - 6 * (∫ ω, X n ω ∂P) ^ 4) := by ring
      _ = 0 := by rw [hzero, mul_zero]
  · -- Clause 3: positive-norm linear reflection vector
    intro Δ u C_χ L1 c_crit M_exp b Ω _ P _ X_pos X_ref X0_pos X0_ref hΔ _ _ hcpos _ hb hb0
      hXm hdpos hdref hEpos hEref hEpos0 hEref0 covP hcrit
    have hsc : ∀ n, 0 < (b n) ^ Δ := fun n => Real.rpow_pos_of_pos (hb n) Δ
    have hsc0 := rpow_scale_tendsto_h18 hΔ hb0
    have hroot : ∀ n, 0 < Real.sqrt ((b n) ^ Δ) := fun n => Real.sqrt_pos.mpr (hsc n)
    have hroot_sq : ∀ n, Real.sqrt ((b n) ^ Δ) ^ 2 = (b n) ^ Δ := fun n =>
      Real.sq_sqrt (hsc n).le
    have hroot0 : Tendsto (fun n => Real.sqrt ((b n) ^ Δ)) atTop (𝓝 0) := by
      have hcomp := (Real.continuous_sqrt.tendsto 0).comp hsc0
      rw [Real.sqrt_zero] at hcomp
      exact hcomp
    have hcov_scale : ∀ n (V W : Ω → ℝ), (b n) ^ (2 * Δ) * covP V W =
        (∫ ω, ((b n) ^ Δ * V ω) * ((b n) ^ Δ * W ω) ∂P) -
          (∫ ω, (b n) ^ Δ * V ω ∂P) * ∫ ω, (b n) ^ Δ * W ω ∂P := by
      intro n V W
      have hprod : ∀ ω, ((b n) ^ Δ * V ω) * ((b n) ^ Δ * W ω) =
          ((b n) ^ Δ * (b n) ^ Δ) * (V ω * W ω) := fun ω => by ring
      simp only [hprod, integral_const_mul, covP]
      rw [two_mul, Real.rpow_add (hb n)]
      ring
    have hclose : ∀ n, ‖(b n) ^ (2 * Δ) * covP (X_ref n) (X_pos n) -
        (b n) ^ (2 * Δ) * covP (X0_ref n) (X0_pos n)‖ ≤
        (2 * (|u| * C_χ * L1) + 24 * M_exp) * Real.sqrt ((b n) ^ Δ) +
          2 * M_exp * (|u| * C_χ * L1) * (b n) ^ Δ := by
      intro n
      obtain ⟨hpos, href, hpos0, href0⟩ := hXm n
      rw [hcov_scale, hcov_scale, Real.norm_eq_abs]
      refine (abs_cov_sub_le_h18 (inv_pos.mpr (hroot n))
        (href.const_mul _) (hpos.const_mul _) (href0.const_mul _) (hpos0.const_mul _)
        (hEref n) (hEpos n) (hEref0 n) (hEpos0 n)
        (scaled_coupling_h18 (hsc n).le (hdref n).1 (hdref n).2)
        (scaled_coupling_h18 (hsc n).le (hdpos n).1 (hdpos n).2)).trans (le_of_eq ?_)
      have hcancel : (Real.sqrt ((b n) ^ Δ))⁻¹ * (b n) ^ Δ = Real.sqrt ((b n) ^ Δ) := by
        rw [inv_mul_eq_iff_eq_mul₀ (hroot n).ne', ← sq, hroot_sq]
      rw [div_inv_eq_mul]
      linear_combination 2 * (|u| * C_χ * L1) * hcancel
    have hdiff0 : Tendsto (fun n => (b n) ^ (2 * Δ) * covP (X_ref n) (X_pos n) -
        (b n) ^ (2 * Δ) * covP (X0_ref n) (X0_pos n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm hclose ?_
      simpa using (hroot0.const_mul (2 * (|u| * C_χ * L1) + 24 * M_exp)).add
        (hsc0.const_mul (2 * M_exp * (|u| * C_χ * L1)))
    have hlim : Tendsto (fun n => (b n) ^ (2 * Δ) * covP (X_ref n) (X_pos n))
        atTop (𝓝 c_crit) := by
      simpa only [sub_add_cancel, zero_add] using hdiff0.add hcrit
    refine ⟨hlim, ?_⟩
    obtain ⟨n, hn⟩ := (hlim.eventually_const_lt hcpos).exists
    exact ⟨n, pos_of_mul_pos_right hn (Real.rpow_pos_of_pos (hb n) _).le⟩
  · -- Clause 4: magnetic lower bound
    intro c_lo S Λ w_ref w_pos covSpin _ _ hwr hwp _ hlow
    have hterm : ∀ i ∈ Λ, ∀ j ∈ Λ,
        c_lo * (w_ref i * w_pos j) ≤ w_ref i * w_pos j * covSpin i j := by
      intro i hi j hj
      by_cases hzero : w_ref i * w_pos j = 0
      · simp [hzero]
      · rw [mul_comm c_lo]
        exact mul_le_mul_of_nonneg_left (hlow i hi j hj hzero)
          (mul_nonneg (hwr i hi) (hwp j hj))
    have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hterm i hi)
    have hfactor : ∑ i ∈ Λ, ∑ j ∈ Λ, c_lo * (w_ref i * w_pos j) =
        c_lo * (∑ i ∈ Λ, w_ref i) * ∑ j ∈ Λ, w_pos j := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    rw [hfactor] at hsum
    rw [div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)

end IsingStableParticles.Proofs
