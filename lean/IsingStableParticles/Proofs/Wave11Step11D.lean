-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Proofs.Wave11Step11A
public import IsingStableParticles.Proofs.Wave11Step11BC
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators

/-!
# Section 5.4, Step 11D — Commutator Decay in Any String on the Vacuum & Real-Packet Corollary

Assembly for Step 11D combining `Wave11Step11A` and `Wave11Step11BC`:
- **Clause 1:** General `s`-uniform amplitude family integrability and `O((1 + |t|)^{-N})`
 commutator decay when swapping adjacent blocks with spacelike-separated velocity boxes.
- **Clause 2:** Real-packet corollary (`h_j(k) = k⁰ - √(λ_j² + k₁² + k₂²)`, optional complex
 conjugate, optional time derivative `i h_j f̂_j`) with zero amplitude premises.
-/

/-! ### Part 1: Elementary norm, product, and 3D integral helpers -/

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ j ∈ s, 0 ≤ a j) :
    1 + ∑ j ∈ s, a j ≤ ∏ j ∈ s, (1 + a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.prod_insert hjs]
    have hj : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
    have hs : ∀ k ∈ s, 0 ≤ a k := fun k hk => ha k (Finset.mem_insert_of_mem hk)
    have hsum : 0 ≤ ∑ k ∈ s, a k := Finset.sum_nonneg hs
    have hih := ih hs
    nlinarith

private lemma one_add_pi_norm_pow_le_prod {r : ℕ} (x : Fin r → ℝ × ℝ × ℝ) (M : ℕ) :
    (1 + ‖x‖) ^ M ≤ ∏ j : Fin r, (1 + ‖x j‖) ^ M := by
  have hnorm : ‖x‖ ≤ ∑ j : Fin r, ‖x j‖ := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (x j))).2 ?_
    intro j
    exact Finset.single_le_sum (fun k _ => norm_nonneg (x k)) (Finset.mem_univ j)
  have h1 : 1 + ‖x‖ ≤ ∏ j : Fin r, (1 + ‖x j‖) := by
    calc 1 + ‖x‖ ≤ 1 + ∑ j : Fin r, ‖x j‖ := by linarith
      _ ≤ ∏ j : Fin r, (1 + ‖x j‖) :=
        one_add_sum_le_prod_one_add Finset.univ (fun j => ‖x j‖) (fun j _ => norm_nonneg (x j))
  calc (1 + ‖x‖) ^ M ≤ (∏ j : Fin r, (1 + ‖x j‖)) ^ M :=
        pow_le_pow_left₀ (by positivity) h1 M
    _ = ∏ j : Fin r, (1 + ‖x j‖) ^ M := (Finset.prod_pow _ _ _).symm

private lemma norm_pi_comp_perm {r : ℕ} (e : Equiv.Perm (Fin r)) (y : Fin r → ℝ × ℝ × ℝ) :
    ‖fun j => y (e j)‖ = ‖y‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun j => norm_le_pi_norm y (e j)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (fun k => y (e k)))).2 fun j => ?_
    have h := norm_le_pi_norm (fun k => y (e k)) (e.symm j)
    simpa using h

private lemma integrable_inv_one_add_sq_prod3 :
    Integrable
      (fun x : ℝ × ℝ × ℝ => (1 + x.1 ^ 2)⁻¹ * ((1 + x.2.1 ^ 2)⁻¹ * (1 + x.2.2 ^ 2)⁻¹))
      volume :=
  integrable_inv_one_add_sq.mul_prod
    (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq)

private lemma integral_inv_one_add_sq_prod3 :
    (∫ x : ℝ × ℝ × ℝ, (1 + x.1 ^ 2)⁻¹ * ((1 + x.2.1 ^ 2)⁻¹ * (1 + x.2.2 ^ 2)⁻¹) ∂volume) =
      Real.pi ^ 3 := by
  have h1 : (∫ p : ℝ × ℝ, (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹ ∂volume) = Real.pi * Real.pi := by
    rw [Measure.volume_eq_prod,
      integral_prod_mul (f := fun u : ℝ => (1 + u ^ 2)⁻¹) (g := fun v : ℝ => (1 + v ^ 2)⁻¹),
      integral_univ_inv_one_add_sq]
  rw [Measure.volume_eq_prod,
    integral_prod_mul (f := fun u : ℝ => (1 + u ^ 2)⁻¹)
      (g := fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, h1]
  ring

private lemma one_add_coord_sq_le_one_add_norm_sq (x : ℝ × ℝ × ℝ) :
    1 + x.1 ^ 2 ≤ (1 + ‖x‖) ^ 2 ∧
    1 + x.2.1 ^ 2 ≤ (1 + ‖x‖) ^ 2 ∧
    1 + x.2.2 ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
  have hx1 : |x.1| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le x
  have hx2 : |x.2.1| ≤ ‖x‖ := by
    have h1 : ‖x.2.1‖ ≤ ‖x.2‖ := norm_fst_le x.2
    have h2 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
    simpa [Real.norm_eq_abs] using h1.trans h2
  have hx3 : |x.2.2| ≤ ‖x‖ := by
    have h1 : ‖x.2.2‖ ≤ ‖x.2‖ := norm_snd_le x.2
    have h2 : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
    simpa [Real.norm_eq_abs] using h1.trans h2
  have hsq1 : x.1 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs x.1]; exact pow_le_pow_left₀ (abs_nonneg _) hx1 2
  have hsq2 : x.2.1 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs x.2.1]; exact pow_le_pow_left₀ (abs_nonneg _) hx2 2
  have hsq3 : x.2.2 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs x.2.2]; exact pow_le_pow_left₀ (abs_nonneg _) hx3 2
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma tail_kernel_bound (x : ℝ × ℝ × ℝ) (t : ℝ) (K M : ℕ) :
    (1 + ‖x‖) ^ M / (1 + |t| + ‖x‖) ^ (K + M + 6) ≤
      (1 / (1 + |t|) ^ K) *
        ((1 + x.1 ^ 2)⁻¹ * ((1 + x.2.1 ^ 2)⁻¹ * (1 + x.2.2 ^ 2)⁻¹)) := by
  have h1t : 0 < 1 + |t| := by positivity
  have h1tx : 0 < 1 + |t| + ‖x‖ := by positivity
  have h1x : 0 < 1 + ‖x‖ := by positivity
  have hp1 : 0 < 1 + x.1 ^ 2 := by positivity
  have hp2 : 0 < 1 + x.2.1 ^ 2 := by positivity
  have hp3 : 0 < 1 + x.2.2 ^ 2 := by positivity
  obtain ⟨h1, h2, h3⟩ := one_add_coord_sq_le_one_add_norm_sq x
  have hprod6 :
      (1 + x.1 ^ 2) * ((1 + x.2.1 ^ 2) * (1 + x.2.2 ^ 2)) ≤ (1 + |t| + ‖x‖) ^ 6 := by
    have h6 : (1 + x.1 ^ 2) * ((1 + x.2.1 ^ 2) * (1 + x.2.2 ^ 2)) ≤ (1 + ‖x‖) ^ 6 := by
      have h23 : (1 + x.2.1 ^ 2) * (1 + x.2.2 ^ 2) ≤ (1 + ‖x‖) ^ 2 * (1 + ‖x‖) ^ 2 :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
      have h123 := mul_le_mul h1 h23 (by positivity) (by positivity)
      linarith [show (1 + ‖x‖) ^ 2 * ((1 + ‖x‖) ^ 2 * (1 + ‖x‖) ^ 2) = (1 + ‖x‖) ^ 6 by ring]
    exact h6.trans (pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg t]) 6)
  have hK : (1 + |t|) ^ K ≤ (1 + |t| + ‖x‖) ^ K :=
    pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg x]) K
  have hM : (1 + ‖x‖) ^ M ≤ (1 + |t| + ‖x‖) ^ M :=
    pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg t]) M
  have hmul :
      (1 + ‖x‖) ^ M * ((1 + |t|) ^ K * ((1 + x.1 ^ 2) * ((1 + x.2.1 ^ 2) * (1 + x.2.2 ^ 2)))) ≤
        (1 + |t| + ‖x‖) ^ (K + M + 6) := by
    have hKM := mul_le_mul hM hK (by positivity) (by positivity)
    have hALL := mul_le_mul hKM hprod6 (by positivity) (by positivity)
    have hexp :
        (1 + |t| + ‖x‖) ^ M * (1 + |t| + ‖x‖) ^ K * (1 + |t| + ‖x‖) ^ 6 =
          (1 + |t| + ‖x‖) ^ (K + M + 6) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    linarith [show (1 + ‖x‖) ^ M * ((1 + |t|) ^ K *
      ((1 + x.1 ^ 2) * ((1 + x.2.1 ^ 2) * (1 + x.2.2 ^ 2)))) =
      (1 + ‖x‖) ^ M * (1 + |t|) ^ K *
      ((1 + x.1 ^ 2) * ((1 + x.2.1 ^ 2) * (1 + x.2.2 ^ 2))) by ring]
  have hden_pos :
      0 < (1 + |t|) ^ K * ((1 + x.1 ^ 2) * ((1 + x.2.1 ^ 2) * (1 + x.2.2 ^ 2))) := by
    positivity
  have hrew :
      (1 / (1 + |t|) ^ K) * ((1 + x.1 ^ 2)⁻¹ * ((1 + x.2.1 ^ 2)⁻¹ * (1 + x.2.2 ^ 2)⁻¹)) =
        1 / ((1 + |t|) ^ K * ((1 + x.1 ^ 2) * ((1 + x.2.1 ^ 2) * (1 + x.2.2 ^ 2)))) := by
    field_simp
  rw [hrew, div_le_div_iff₀ (by positivity) hden_pos, one_mul]
  exact hmul

private lemma cube3_measurableSet (B : ℝ) :
    MeasurableSet (Set.Icc (-B) B ×ˢ (Set.Icc (-B) B ×ˢ Set.Icc (-B) B)) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

private lemma cube3_volume {B : ℝ} (hB : 0 ≤ B) :
    volume (Set.Icc (-B) B ×ˢ (Set.Icc (-B) B ×ˢ Set.Icc (-B) B)) =
      ENNReal.ofReal ((2 * B) ^ 3) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc]
  have h2B : B - -B = 2 * B := by ring
  rw [h2B, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private lemma integrable_cube3_indicator {B A : ℝ} (hB : 0 ≤ B) :
    Integrable
      ((Set.Icc (-B) B ×ˢ (Set.Icc (-B) B ×ˢ Set.Icc (-B) B)).indicator
        (fun _ : ℝ × ℝ × ℝ => A)) volume := by
  refine (integrableOn_const ?_).integrable_indicator (cube3_measurableSet B)
  rw [cube3_volume hB]
  exact ENNReal.ofReal_ne_top

private lemma integral_cube3_indicator {B A : ℝ} (hB : 0 ≤ B) :
    (∫ x : ℝ × ℝ × ℝ,
      (Set.Icc (-B) B ×ˢ (Set.Icc (-B) B ×ˢ Set.Icc (-B) B)).indicator (fun _ => A) x ∂volume) =
      (2 * B) ^ 3 * A := by
  rw [integral_indicator (cube3_measurableSet B), setIntegral_const, smul_eq_mul,
    Measure.real_def, cube3_volume hB, ENNReal.toReal_ofReal (by positivity)]

private lemma mem_cube3_of_norm_le {B : ℝ} {x : ℝ × ℝ × ℝ} (hx : ‖x‖ ≤ B) :
    x ∈ Set.Icc (-B) B ×ˢ (Set.Icc (-B) B ×ˢ Set.Icc (-B) B) := by
  have hx1 : |x.1| ≤ B := (by simpa [Real.norm_eq_abs] using norm_fst_le x : |x.1| ≤ ‖x‖).trans hx
  have hx2 : |x.2.1| ≤ B :=
    ((by simpa [Real.norm_eq_abs] using (norm_fst_le x.2).trans (norm_snd_le x) : |x.2.1| ≤ ‖x‖)).trans hx
  have hx3 : |x.2.2| ≤ B :=
    ((by simpa [Real.norm_eq_abs] using (norm_snd_le x.2).trans (norm_snd_le x) : |x.2.2| ≤ ‖x‖)).trans hx
  exact ⟨abs_le.mp hx1, abs_le.mp hx2, abs_le.mp hx3⟩

private lemma box_norm_bound (a b : ℝ × ℝ × ℝ) (δ : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ w ∈ Set.Icc (a.1 - δ, a.2.1 - δ, a.2.2 - δ) (b.1 + δ, b.2.1 + δ, b.2.2 + δ),
      ‖w‖ ≤ R := by
  let lo' : ℝ × ℝ × ℝ := (a.1 - δ, a.2.1 - δ, a.2.2 - δ)
  let hi' : ℝ × ℝ × ℝ := (b.1 + δ, b.2.1 + δ, b.2.2 + δ)
  refine ⟨max 1 (max ‖lo'‖ ‖hi'‖), le_max_left _ _, fun w hw => ?_⟩
  have h1 : |w.1| ≤ max ‖lo'‖ ‖hi'‖ := by
    have hlo : -‖lo'‖ ≤ lo'.1 := by
      have := abs_le.mp (by simpa [Real.norm_eq_abs] using norm_fst_le lo' : |lo'.1| ≤ ‖lo'‖)
      exact this.1
    have hhi : hi'.1 ≤ ‖hi'‖ := by
      have := abs_le.mp (by simpa [Real.norm_eq_abs] using norm_fst_le hi' : |hi'.1| ≤ ‖hi'‖)
      exact this.2
    exact abs_le.mpr ⟨by linarith [hw.1.1, le_max_left ‖lo'‖ ‖hi'‖],
      by linarith [hw.2.1, le_max_right ‖lo'‖ ‖hi'‖]⟩
  have h2 : |w.2.1| ≤ max ‖lo'‖ ‖hi'‖ := by
    have hlo : -‖lo'‖ ≤ lo'.2.1 := by
      have := abs_le.mp
        (by simpa [Real.norm_eq_abs] using (norm_fst_le lo'.2).trans (norm_snd_le lo') :
          |lo'.2.1| ≤ ‖lo'‖)
      exact this.1
    have hhi : hi'.2.1 ≤ ‖hi'‖ := by
      have := abs_le.mp
        (by simpa [Real.norm_eq_abs] using (norm_fst_le hi'.2).trans (norm_snd_le hi') :
          |hi'.2.1| ≤ ‖hi'‖)
      exact this.2
    exact abs_le.mpr ⟨by linarith [hw.1.2.1, le_max_left ‖lo'‖ ‖hi'‖],
      by linarith [hw.2.2.1, le_max_right ‖lo'‖ ‖hi'‖]⟩
  have h3 : |w.2.2| ≤ max ‖lo'‖ ‖hi'‖ := by
    have hlo : -‖lo'‖ ≤ lo'.2.2 := by
      have := abs_le.mp
        (by simpa [Real.norm_eq_abs] using (norm_snd_le lo'.2).trans (norm_snd_le lo') :
          |lo'.2.2| ≤ ‖lo'‖)
      exact this.1
    have hhi : hi'.2.2 ≤ ‖hi'‖ := by
      have := abs_le.mp
        (by simpa [Real.norm_eq_abs] using (norm_snd_le hi'.2).trans (norm_snd_le hi') :
          |hi'.2.2| ≤ ‖hi'‖)
      exact this.2
    exact abs_le.mpr ⟨by linarith [hw.1.2.2, le_max_left ‖lo'‖ ‖hi'‖],
      by linarith [hw.2.2.2, le_max_right ‖lo'‖ ‖hi'‖]⟩
  have hw_le : ‖w‖ ≤ max ‖lo'‖ ‖hi'‖ := by
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (by simpa [Real.norm_eq_abs] using h1)
      (max_le (by simpa [Real.norm_eq_abs] using h2) (by simpa [Real.norm_eq_abs] using h3))
  exact hw_le.trans (le_max_right _ _)

/-! ### Part 2: List-block swap and locality helpers -/

private lemma list_ofFn_swap_adj {α : Type*} :
    ∀ {r : ℕ} (B : Fin r → α) (i i' : Fin r), i'.val = i.val + 1 →
      ∃ P Q : List α,
        List.ofFn B = P ++ B i :: B i' :: Q ∧
        List.ofFn (fun j => B (Equiv.swap i i' j)) = P ++ B i' :: B i :: Q
  | 0, _, i, _, _ => i.elim0
  | n + 1, B, i, i', hii' => by
    cases i using Fin.cases with
    | zero =>
      cases n with
      | zero => omega
      | succ m =>
        have hi' : i' = (0 : Fin (m + 1)).succ := Fin.ext (by simpa using hii')
        subst hi'
        refine ⟨[], List.ofFn (fun k : Fin m => B k.succ.succ), ?_, ?_⟩
        · rw [List.nil_append, List.ofFn_succ, List.ofFn_succ]
        · rw [List.nil_append, List.ofFn_succ, List.ofFn_succ]
          simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
          refine congrArg (B (0 : Fin (m + 1)).succ :: B 0 :: ·)
            (congrArg List.ofFn (funext fun k => ?_))
          have hk0 : k.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
          have hk1 : k.succ.succ ≠ (0 : Fin (m + 1)).succ := by
            intro h
            have := Fin.succ_injective _ h
            exact Fin.succ_ne_zero _ this
          rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
    | succ i₀ =>
      cases i' using Fin.cases with
      | zero => simp at hii'
      | succ i₀' =>
        have hii₀ : i₀'.val = i₀.val + 1 := by
          simp only [Fin.val_succ] at hii'
          omega
        obtain ⟨P₀, Q₀, h1, h2⟩ := list_ofFn_swap_adj (fun j : Fin n => B j.succ) i₀ i₀' hii₀
        refine ⟨B 0 :: P₀, Q₀, ?_, ?_⟩
        · rw [List.cons_append, List.ofFn_succ, h1]
        · rw [List.cons_append, List.ofFn_succ]
          have h0 : Equiv.swap i₀.succ i₀'.succ 0 = 0 :=
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
          rw [h0]
          congr 1
          have hsucc : (fun j : Fin n => B (Equiv.swap i₀.succ i₀'.succ j.succ)) =
              fun j : Fin n => B (Equiv.swap i₀ i₀' j).succ := by
            ext j
            by_cases hj1 : j = i₀
            · subst hj1; simp
            · by_cases hj2 : j = i₀'
              · subst hj2; simp
              · have hs1 : j.succ ≠ i₀.succ := fun h => hj1 (Fin.succ_injective _ h)
                have hs2 : j.succ ≠ i₀'.succ := fun h => hj2 (Fin.succ_injective _ h)
                rw [Equiv.swap_apply_of_ne_of_ne hs1 hs2, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
          rw [hsucc, h2]

private lemma phi_swap_elem_list
    {H : Type}
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (hloc : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
      Φ (P ++ f :: g :: Q) = Φ (P ++ g :: f :: Q))
    (f : SchwartzMap (ℝ × ℝ × ℝ) ℂ) :
    ∀ (L₂ P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      (∀ g ∈ L₂, ∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
      Φ (P ++ f :: L₂ ++ Q) = Φ (P ++ L₂ ++ f :: Q)
  | [], P, Q, _ => by simp
  | g :: L₂, P, Q, h => by
    have hg : ∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2 :=
      h g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ L₂, ∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ),
        ∀ y ∈ tsupport (g' : (ℝ × ℝ × ℝ) → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2 :=
      fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    have step1 : Φ (P ++ f :: g :: (L₂ ++ Q)) = Φ (P ++ g :: f :: (L₂ ++ Q)) :=
      hloc P (L₂ ++ Q) f g hg
    have step2 := phi_swap_elem_list Φ hloc f L₂ (P ++ [g]) Q hrest
    simpa [List.append_assoc] using step1.trans (by simpa [List.append_assoc] using step2)

private lemma phi_swap_blocks
    {H : Type}
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (hloc : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
      Φ (P ++ f :: g :: Q) = Φ (P ++ g :: f :: Q)) :
    ∀ (L₁ L₂ P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      (∀ f ∈ L₁, ∀ g ∈ L₂, ∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ),
        ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
      Φ (P ++ L₁ ++ L₂ ++ Q) = Φ (P ++ L₂ ++ L₁ ++ Q)
  | [], L₂, P, Q, _ => by simp
  | f :: L₁, L₂, P, Q, h => by
    have hf : ∀ g ∈ L₂, ∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ),
        ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2 :=
      fun g hg => h f (List.mem_cons_self ..) g hg
    have hL₁ : ∀ f' ∈ L₁, ∀ g ∈ L₂, ∀ x ∈ tsupport (f' : (ℝ × ℝ × ℝ) → ℂ),
        ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2 :=
      fun f' hf' => h f' (List.mem_cons_of_mem _ hf')
    have step1 := phi_swap_blocks Φ hloc L₁ L₂ (P ++ [f]) Q hL₁
    have step2 := phi_swap_elem_list Φ hloc f L₂ P (L₁ ++ Q) hf
    calc Φ (P ++ (f :: L₁) ++ L₂ ++ Q)
        = Φ ((P ++ [f]) ++ L₁ ++ L₂ ++ Q) := by simp [List.append_assoc]
      _ = Φ ((P ++ [f]) ++ L₂ ++ L₁ ++ Q) := step1
      _ = Φ (P ++ f :: L₂ ++ (L₁ ++ Q)) := by simp [List.append_assoc]
      _ = Φ (P ++ L₂ ++ f :: (L₁ ++ Q)) := step2
      _ = Φ (P ++ L₂ ++ (f :: L₁) ++ Q) := by simp [List.append_assoc]

private lemma exists_radius_list_compact_support :
    ∀ (L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      (∀ f ∈ L, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) →
      ∃ R : ℝ, 0 ≤ R ∧ ∀ f ∈ L, ∀ u ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ‖u‖ ≤ R
  | [], _ => ⟨0, le_rfl, by simp⟩
  | f :: L, hL => by
    have hf : IsCompact (tsupport (f : (ℝ × ℝ × ℝ) → ℂ)) := hL f (List.mem_cons_self ..)
    obtain ⟨R₁, hR₁⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ × ℝ) |>.1 hf.isBounded
    obtain ⟨R₂, hR₂_nn, hR₂⟩ :=
      exists_radius_list_compact_support L (fun g hg => hL g (List.mem_cons_of_mem _ hg))
    refine ⟨max R₁ R₂, le_trans hR₂_nn (le_max_right _ _), fun g hg u hu => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hgL
    · have hu' : u ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) R₁ := hR₁ hu
      rw [Metric.mem_closedBall, dist_zero_right] at hu'
      exact hu'.trans (le_max_left _ _)
    · exact (hR₂ g hgL u hu).trans (le_max_right _ _)

private lemma tsupport_translate_mem
    (T : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (a : ℝ × ℝ × ℝ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℂ) (x : ℝ × ℝ × ℝ)
    (hx : x ∈ tsupport (T a f : (ℝ × ℝ × ℝ) → ℂ)) :
    x - a ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ) := by
  have hsub : tsupport (T a f : (ℝ × ℝ × ℝ) → ℂ) ⊆
      (fun z : ℝ × ℝ × ℝ => z - a) ⁻¹' tsupport (f : (ℝ × ℝ × ℝ) → ℂ) := by
    refine closure_minimal ?_ (isClosed_tsupport _ |>.preimage (continuous_id.sub continuous_const))
    intro z hz
    simp only [Set.mem_preimage]
    refine subset_tsupport _ ?_
    simpa [Function.mem_support, hT a f z] using hz
  exact hsub hx

/-! ### Part 3: Real-packet smoothness and exact velocity helpers (for Clause 2) -/

private lemma isCompact_Icc_prod3 (c d : ℝ × ℝ × ℝ) : IsCompact (Set.Icc c d) := by
  have hEq : Set.Icc c d = Set.Icc c.1 d.1 ×ˢ (Set.Icc c.2.1 d.2.1 ×ˢ Set.Icc c.2.2 d.2.2) := by
    ext k
    simp only [Set.mem_Icc, Set.mem_prod, Prod.le_def]
    tauto
  rw [hEq]
  exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private lemma contDiff_h_rel (lam : ℝ) (hlam : 0 < lam) :
    ContDiff ℝ (⊤ : ℕ∞) (fun k : ℝ × ℝ × ℝ => k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun k : ℝ × ℝ × ℝ => lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) :=
    (contDiff_const.add (contDiff_fst.pow 2)).add ((contDiff_fst.comp contDiff_snd).pow 2)
  have hg_ne : ∀ k : ℝ × ℝ × ℝ, lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2 ≠ 0 := fun k => by positivity
  exact (contDiff_snd.comp contDiff_snd).sub (hg.sqrt hg_ne)

private lemma fderiv_h_rel_velocity (lam : ℝ) (hlam : 0 < lam) (k : ℝ × ℝ × ℝ) :
    let h : (ℝ × ℝ × ℝ) → ℝ := fun p => p.2.2 - Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2.1 ^ 2)
    let ω : ℝ := Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
    (-(fderiv ℝ h k (1, 0, 0)), -(fderiv ℝ h k (0, 1, 0)), fderiv ℝ h k (0, 0, 1)) =
      (k.1 / ω, k.2.1 / ω, (1 : ℝ)) := by
  dsimp only
  let p1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let p2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let p3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hp1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) p1 k := hasFDerivAt_fst
  have hp2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1) p2 k := hasFDerivAt_fst.comp k hasFDerivAt_snd
  have hp3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2) p3 k := hasFDerivAt_snd.comp k hasFDerivAt_snd
  have hsq1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1 ^ 2) ((2 * k.1) • p1) k := by
    simpa [pow_one, mul_assoc] using hp1.pow 2
  have hsq2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1 ^ 2) ((2 * k.2.1) • p2) k := by
    simpa [pow_one, mul_assoc] using hp2.pow 2
  have hg : HasFDerivAt (fun p : ℝ × ℝ × ℝ => lam ^ 2 + p.1 ^ 2 + p.2.1 ^ 2)
      ((2 * k.1) • p1 + (2 * k.2.1) • p2) k := by
    have h1 := (hasFDerivAt_const (lam ^ 2) k).fun_add hsq1
    simpa using h1.fun_add hsq2
  have hgk_ne : lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2 ≠ 0 := by positivity
  have hω_pos : 0 < Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsqrt : HasFDerivAt
      (fun p : ℝ × ℝ × ℝ => Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2.1 ^ 2))
      ((1 / (2 * Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2))) •
        ((2 * k.1) • p1 + (2 * k.2.1) • p2)) k :=
    (Real.hasDerivAt_sqrt hgk_ne).comp_hasFDerivAt k hg
  have hh := hp3.fun_sub hsqrt
  rw [hh.fderiv]
  simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add,
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    p1, p2, p3, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  ext <;> dsimp only
  · field_simp [hω_pos.ne']; ring
  · field_simp [hω_pos.ne']; ring
  · ring

/-! ### Part 4: Step 11D Core Assembly (Clause 1 + Clause 2) -/

/-- **Section 5.4, Step 11D Core Assembly (from Steps 11A, 11B, 11C).**
Proves both Clause 1 (general `s`-uniform amplitude family) and Clause 2 (real-packet corollary
with zero amplitude premises), parameterized by the Step 11A, 11B, and 11C statements. -/
private theorem sec5_step11D_from_ABC
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (T : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (hloc : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
      Φ (P ++ f :: g :: Q) = Φ (P ++ g :: f :: Q))
    (h11A : ∀ {S : Type} (h : S → (ℝ × ℝ × ℝ) → ℝ) (fh : (ℝ × ℝ × ℝ) → ℂ)
      (c d lo hi : ℝ × ℝ × ℝ),
      ContDiff ℝ (⊤ : ℕ∞) fh →
      tsupport fh ⊆
        {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
          c.2.2 < k.2.2 ∧ k.2.2 < d.2.2} →
      (∀ s, ContDiff ℝ (⊤ : ℕ∞) (h s)) →
      (∀ n : ℕ, 1 ≤ n → ∃ P : ℝ, ∀ s, ∀ k ∈ Set.Icc c d,
        ‖iteratedFDeriv ℝ n (h s) k‖ ≤ P) →
      (∀ s, ∀ k ∈ Set.Icc c d,
        (-(fderiv ℝ (h s) k (1, 0, 0)), -(fderiv ℝ (h s) k (0, 1, 0)),
          fderiv ℝ (h s) k (0, 0, 1)) ∈ Set.Icc lo hi) →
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
        (¬ ∃ w ∈ Box lo hi δ, x = t • w) → ‖pkt s t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N))
    (h11B : ∀ (r : ℕ) (U : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      let Ψ : (Fin r → ℝ × ℝ × ℝ) → H := fun x =>
        Φ (List.ofFn (fun j => (U j).map (T (x j)))).flatten
      Continuous Ψ ∧ ∃ (C : ℝ) (M : ℕ), ∀ x, ‖Ψ x‖ ≤ C * (1 + ‖x‖) ^ M)
    (h11C : ∀ (lo hi lo' hi' : ℝ × ℝ × ℝ),
      (∀ w ∈ Set.Icc lo hi, ∀ w' ∈ Set.Icc lo' hi',
        (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) →
      let Sl : (ℝ × ℝ × ℝ) → Prop := fun z => z.2.2 ^ 2 < z.1 ^ 2 + z.2.1 ^ 2
      let Box : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ → Set (ℝ × ℝ × ℝ) := fun a b δ =>
        Set.Icc (a.1 - δ, a.2.1 - δ, a.2.2 - δ) (b.1 + δ, b.2.1 + δ, b.2.2 + δ)
      ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, ∃ T0 : ℝ, ∀ t : ℝ, T0 ≤ |t| →
        ∀ w ∈ Box lo hi δ, ∀ w' ∈ Box lo' hi' δ, ∀ y : ℝ × ℝ × ℝ, ‖y‖ ≤ ρ →
          Sl (t • w - t • w' + y)) :
    let Sl : (ℝ × ℝ × ℝ) → Prop := fun z => z.2.2 ^ 2 < z.1 ^ 2 + z.2.1 ^ 2
    let Box : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ → Set (ℝ × ℝ × ℝ) := fun a b δ =>
      Set.Icc (a.1 - δ, a.2.1 - δ, a.2.2 - δ) (b.1 + δ, b.2.1 + δ, b.2.2 + δ)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
      k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
    (∀ {S : Type} (r : ℕ) (U : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      (∀ j, ∀ f ∈ U j, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) →
      ∀ (amp : S → Fin r → ℝ → (ℝ × ℝ × ℝ) → ℂ) (lo hi : Fin r → ℝ × ℝ × ℝ),
        (∀ s j t, Continuous (amp s j t)) →
        (∃ (C : ℝ) (a : ℕ), ∀ s j t x, ‖amp s j t x‖ ≤ C * (1 + |t|) ^ a) →
        (∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ s j t x,
          (¬ ∃ w ∈ Box (lo j) (hi j) δ, x = t • w) → ‖amp s j t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N) →
        ∀ (i i' : Fin r), i'.val = i.val + 1 →
        (∀ w ∈ Set.Icc (lo i) (hi i), ∀ w' ∈ Set.Icc (lo i') (hi i'), Sl (w - w')) →
        let integrand : Equiv.Perm (Fin r) → S → ℝ → (Fin r → ℝ × ℝ × ℝ) → H := fun e s t x =>
          (∏ j, amp s (e j) t (x j)) •
            Φ (List.ofFn (fun j => (U (e j)).map (T (x j)))).flatten
        (∀ e s t, MeasureTheory.Integrable (integrand e s t) MeasureTheory.volume) ∧
        ∀ N : ℕ, ∃ C : ℝ, ∀ s t,
          ‖(∫ x, integrand (Equiv.refl _) s t x ∂MeasureTheory.volume) -
            (∫ x, integrand (Equiv.swap i i') s t x ∂MeasureTheory.volume)‖ ≤
            C / (1 + |t|) ^ N) ∧
    (∀ (r : ℕ) (U : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      (∀ j, ∀ f ∈ U j, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) →
      ∀ (lam : Fin r → ℝ), (∀ j, 0 < lam j) →
      ∀ (fh : Fin r → (ℝ × ℝ × ℝ) → ℂ) (c d : Fin r → ℝ × ℝ × ℝ)
        (isAdj isDeriv : Fin r → Bool),
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (fh j)) →
        (∀ j, tsupport (fh j) ⊆
          {k : ℝ × ℝ × ℝ | (c j).1 < k.1 ∧ k.1 < (d j).1 ∧
            (c j).2.1 < k.2.1 ∧ k.2.1 < (d j).2.1 ∧
            (c j).2.2 < k.2.2 ∧ k.2.2 < (d j).2.2}) →
        ∀ (lo hi : Fin r → ℝ × ℝ × ℝ),
        (∀ j, ∀ k ∈ Set.Icc (c j) (d j),
          let ω := Real.sqrt ((lam j) ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
          (k.1 / ω, k.2.1 / ω, (1 : ℝ)) ∈ Set.Icc (lo j) (hi j)) →
        ∀ (i i' : Fin r), i'.val = i.val + 1 →
        (∀ w ∈ Set.Icc (lo i) (hi i), ∀ w' ∈ Set.Icc (lo i') (hi i'), Sl (w - w')) →
        let h_rel : Fin r → (ℝ × ℝ × ℝ) → ℝ := fun j k =>
          k.2.2 - Real.sqrt ((lam j) ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
        let amp_real : Fin r → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun j t x =>
          let coeff : (ℝ × ℝ × ℝ) → ℂ := fun k =>
            if isDeriv j then Complex.I * ((h_rel j k : ℝ) : ℂ) * fh j k else fh j k
          let raw := ∫ k : ℝ × ℝ × ℝ,
            coeff k * Complex.exp (Complex.I * ((t * h_rel j k - mink k x : ℝ) : ℂ))
              ∂MeasureTheory.volume
          if isAdj j then star raw else raw
        let integrand : Equiv.Perm (Fin r) → ℝ → (Fin r → ℝ × ℝ × ℝ) → H := fun e t x =>
          (∏ j, amp_real (e j) t (x j)) •
            Φ (List.ofFn (fun j => (U (e j)).map (T (x j)))).flatten
        (∀ e t, MeasureTheory.Integrable (integrand e t) MeasureTheory.volume) ∧
        ∀ N : ℕ, ∃ C : ℝ, ∀ t,
          ‖(∫ x, integrand (Equiv.refl _) t x ∂MeasureTheory.volume) -
            (∫ x, integrand (Equiv.swap i i') t x ∂MeasureTheory.volume)‖ ≤
            C / (1 + |t|) ^ N) := by
  dsimp only
  -- Clause 1: General amplitude family
  have hClause1 :
      ∀ {S : Type} (r : ℕ) (U : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
        (∀ j, ∀ f ∈ U j, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) →
        ∀ (amp : S → Fin r → ℝ → (ℝ × ℝ × ℝ) → ℂ) (lo hi : Fin r → ℝ × ℝ × ℝ),
          (∀ s j t, Continuous (amp s j t)) →
          (∃ (C : ℝ) (a : ℕ), ∀ s j t x, ‖amp s j t x‖ ≤ C * (1 + |t|) ^ a) →
          (∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ s j t x,
            (¬ ∃ w ∈ Set.Icc ((lo j).1 - δ, (lo j).2.1 - δ, (lo j).2.2 - δ)
              ((hi j).1 + δ, (hi j).2.1 + δ, (hi j).2.2 + δ), x = t • w) →
            ‖amp s j t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N) →
          ∀ (i i' : Fin r), i'.val = i.val + 1 →
          (∀ w ∈ Set.Icc (lo i) (hi i), ∀ w' ∈ Set.Icc (lo i') (hi i'),
            (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) →
          let integrand : Equiv.Perm (Fin r) → S → ℝ → (Fin r → ℝ × ℝ × ℝ) → H := fun e s t x =>
            (∏ j, amp s (e j) t (x j)) •
              Φ (List.ofFn (fun j => (U (e j)).map (T (x j)))).flatten
          (∀ e s t, MeasureTheory.Integrable (integrand e s t) MeasureTheory.volume) ∧
          ∀ N : ℕ, ∃ C : ℝ, ∀ s t,
            ‖(∫ x, integrand (Equiv.refl _) s t x ∂MeasureTheory.volume) -
              (∫ x, integrand (Equiv.swap i i') s t x ∂MeasureTheory.volume)‖ ≤
              C / (1 + |t|) ^ N := by
    intro S r U hU amp lo hi hcont hgrow hdecay i i' hii' hsep
    dsimp only
    let Box : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ → Set (ℝ × ℝ × ℝ) := fun a b δ =>
      Set.Icc (a.1 - δ, a.2.1 - δ, a.2.2 - δ) (b.1 + δ, b.2.1 + δ, b.2.2 + δ)
    let phi3 : (ℝ × ℝ × ℝ) → ℝ := fun x =>
      (1 + x.1 ^ 2)⁻¹ * ((1 + x.2.1 ^ 2)⁻¹ * (1 + x.2.2 ^ 2)⁻¹)
    obtain ⟨Cg0, a, hCg0⟩ := hgrow
    let Cg : ℝ := max Cg0 0
    have hCg_nn : 0 ≤ Cg := le_max_right _ _
    have hCg : ∀ s j t x, ‖amp s j t x‖ ≤ Cg * (1 + |t|) ^ a := fun s j t x =>
      (hCg0 s j t x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    -- Obtain δ > 0 and T0 from Step 11C
    obtain ⟨δ, hδ_pos, h11C_spec⟩ := h11C (lo i) (hi i) (lo i') (hi i') hsep
    -- Uniform box radius R_box ≥ 1 covering Box (lo j) (hi j) δ for all j : Fin r
    have hRbox_each : ∀ j : Fin r, ∃ R : ℝ, 1 ≤ R ∧ ∀ w ∈ Box (lo j) (hi j) δ, ‖w‖ ≤ R :=
      fun j => box_norm_bound (lo j) (hi j) δ
    choose R_each hR_ge1 hR_bd using hRbox_each
    let Rbox : ℝ := 1 + ∑ j : Fin r, R_each j
    have hRbox_ge1 : 1 ≤ Rbox := by
      have : 0 ≤ ∑ j : Fin r, R_each j :=
        Finset.sum_nonneg fun j _ => le_trans zero_le_one (hR_ge1 j)
      linarith
    have hRbox_bd : ∀ j : Fin r, ∀ w ∈ Box (lo j) (hi j) δ, ‖w‖ ≤ Rbox := fun j w hw => by
      have hj : R_each j ≤ ∑ k : Fin r, R_each k :=
        Finset.single_le_sum (fun k _ => le_trans zero_le_one (hR_ge1 k)) (Finset.mem_univ j)
      linarith [hR_bd j w hw]
    -- Helper: dominating integrable envelope for ‖amp s j t x‖ * (1 + ‖x‖) ^ M
    have hEnv : ∀ M : ℕ, ∃ (Cenv : ℝ), 0 ≤ Cenv ∧
        ∃ env : ℝ → (ℝ × ℝ × ℝ) → ℝ,
          (∀ t x, 0 ≤ env t x) ∧
          (∀ t, Integrable (env t) volume) ∧
          (∀ s j t x, ‖amp s j t x‖ * (1 + ‖x‖) ^ M ≤ env t x) ∧
          (∀ t, (∫ x, env t x ∂volume) ≤ Cenv * (1 + |t|) ^ (a + M + 3)) := by
      intro M
      obtain ⟨Cd0, hCd0⟩ := hdecay δ (0 + M + 6) hδ_pos
      let Cd : ℝ := max Cd0 0
      have hCd_nn : 0 ≤ Cd := le_max_right _ _
      let B : ℝ → ℝ := fun t => Rbox * (1 + |t|)
      let Q : ℝ → Set (ℝ × ℝ × ℝ) := fun t =>
        Set.Icc (-B t) (B t) ×ˢ (Set.Icc (-B t) (B t) ×ˢ Set.Icc (-B t) (B t))
      let env : ℝ → (ℝ × ℝ × ℝ) → ℝ := fun t x =>
        (Q t).indicator (fun _ => Cg * (1 + |t|) ^ a * (1 + B t) ^ M) x + Cd * phi3 x
      refine ⟨Cg * (2 * Rbox) ^ 3 * (2 * Rbox) ^ M + Cd * Real.pi ^ 3, by positivity, env, ?_, ?_, ?_, ?_⟩
      · intro t x
        have h1 : 0 ≤ (Q t).indicator (fun _ => Cg * (1 + |t|) ^ a * (1 + B t) ^ M) x :=
          Set.indicator_nonneg (fun _ _ => by positivity) x
        have h2 : 0 ≤ Cd * phi3 x := by
          dsimp only [phi3]; positivity
        linarith
      · intro t
        exact (integrable_cube3_indicator (B := B t) (by positivity)).add
          (integrable_inv_one_add_sq_prod3.const_mul Cd)
      · intro s j t x
        by_cases hx : ∃ w ∈ Box (lo j) (hi j) δ, x = t • w
        · obtain ⟨w, hw, rfl⟩ := hx
          have hnorm_tw : ‖t • w‖ ≤ B t := by
            rw [norm_smul, Real.norm_eq_abs]
            have hwR : ‖w‖ ≤ Rbox := hRbox_bd j w hw
            calc |t| * ‖w‖ ≤ |t| * Rbox := mul_le_mul_of_nonneg_left hwR (abs_nonneg t)
              _ ≤ (1 + |t|) * Rbox := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
              _ = B t := by ring
          have hmem : t • w ∈ Q t := mem_cube3_of_norm_le hnorm_tw
          have hamp_le := hCg s j t (t • w)
          have hpow_le : (1 + ‖t • w‖) ^ M ≤ (1 + B t) ^ M :=
            pow_le_pow_left₀ (by positivity) (by linarith) M
          have hphi_nn : 0 ≤ Cd * phi3 (t • w) := by dsimp only [phi3]; positivity
          have hprod_le : ‖amp s j t (t • w)‖ * (1 + ‖t • w‖) ^ M ≤
              Cg * (1 + |t|) ^ a * (1 + B t) ^ M :=
            mul_le_mul hamp_le hpow_le (by positivity) (by positivity)
          dsimp only [env]
          rw [Set.indicator_of_mem hmem]
          linarith
        · have hdec : ‖amp s j t x‖ ≤ Cd / (1 + |t| + ‖x‖) ^ (0 + M + 6) :=
            (hCd0 s j t x hx).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
          have htk := tail_kernel_bound x t 0 M
          simp only [pow_zero, div_one, one_mul] at htk
          have hmul : ‖amp s j t x‖ * (1 + ‖x‖) ^ M ≤ Cd * phi3 x := by
            calc ‖amp s j t x‖ * (1 + ‖x‖) ^ M
                ≤ (Cd / (1 + |t| + ‖x‖) ^ (0 + M + 6)) * (1 + ‖x‖) ^ M :=
                  mul_le_mul_of_nonneg_right hdec (by positivity)
              _ = Cd * ((1 + ‖x‖) ^ M / (1 + |t| + ‖x‖) ^ (0 + M + 6)) := by ring
              _ ≤ Cd * phi3 x := mul_le_mul_of_nonneg_left htk hCd_nn
          have hind_nn : 0 ≤ (Q t).indicator (fun _ => Cg * (1 + |t|) ^ a * (1 + B t) ^ M) x :=
            Set.indicator_nonneg (fun _ _ => by positivity) x
          dsimp only [env]
          linarith
      · intro t
        dsimp only [env]
        rw [integral_add (integrable_cube3_indicator (B := B t) (by positivity))
          (integrable_inv_one_add_sq_prod3.const_mul Cd),
          integral_cube3_indicator (by positivity),
          integral_const_mul, integral_inv_one_add_sq_prod3]
        have h1t_ge1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
        have h1B : 1 + B t ≤ (2 * Rbox) * (1 + |t|) := by
          dsimp only [B]; nlinarith
        have h1B_pow : (1 + B t) ^ M ≤ (2 * Rbox) ^ M * (1 + |t|) ^ M := by
          calc (1 + B t) ^ M ≤ ((2 * Rbox) * (1 + |t|)) ^ M :=
                pow_le_pow_left₀ (by positivity) h1B M
            _ = (2 * Rbox) ^ M * (1 + |t|) ^ M := mul_pow _ _ _
        have hcube_term :
            (2 * B t) ^ 3 * (Cg * (1 + |t|) ^ a * (1 + B t) ^ M) ≤
              Cg * (2 * Rbox) ^ 3 * (2 * Rbox) ^ M * (1 + |t|) ^ (a + M + 3) := by
          have h2B : (2 * B t) ^ 3 = (2 * Rbox) ^ 3 * (1 + |t|) ^ 3 := by
            dsimp only [B]; ring
          rw [h2B]
          have hstep :
              (2 * Rbox) ^ 3 * (1 + |t|) ^ 3 * (Cg * (1 + |t|) ^ a * (1 + B t) ^ M) ≤
                (2 * Rbox) ^ 3 * (1 + |t|) ^ 3 *
                  (Cg * (1 + |t|) ^ a * ((2 * Rbox) ^ M * (1 + |t|) ^ M)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h1B_pow (by positivity)) (by positivity)
          have heq :
              (2 * Rbox) ^ 3 * (1 + |t|) ^ 3 *
                (Cg * (1 + |t|) ^ a * ((2 * Rbox) ^ M * (1 + |t|) ^ M)) =
                Cg * (2 * Rbox) ^ 3 * (2 * Rbox) ^ M * (1 + |t|) ^ (a + M + 3) := by
            have hpow : (1 + |t|) ^ 3 * (1 + |t|) ^ a * (1 + |t|) ^ M = (1 + |t|) ^ (a + M + 3) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            calc (2 * Rbox) ^ 3 * (1 + |t|) ^ 3 *
                  (Cg * (1 + |t|) ^ a * ((2 * Rbox) ^ M * (1 + |t|) ^ M))
                = Cg * (2 * Rbox) ^ 3 * (2 * Rbox) ^ M *
                    ((1 + |t|) ^ 3 * (1 + |t|) ^ a * (1 + |t|) ^ M) := by ring
              _ = Cg * (2 * Rbox) ^ 3 * (2 * Rbox) ^ M * (1 + |t|) ^ (a + M + 3) := by rw [hpow]
          linarith
        have htail_term : Cd * Real.pi ^ 3 ≤ Cd * Real.pi ^ 3 * (1 + |t|) ^ (a + M + 3) := by
          have hp : 1 ≤ (1 + |t|) ^ (a + M + 3) := one_le_pow₀ h1t_ge1
          nlinarith [show 0 ≤ Cd * Real.pi ^ 3 by positivity]
        linarith
    -- Part 1A: Integrability of integrand e s t for every e, s, t
    have hInt : ∀ (e : Equiv.Perm (Fin r)) (s : S) (t : ℝ),
        MeasureTheory.Integrable
          (fun x : Fin r → ℝ × ℝ × ℝ =>
            (∏ j, amp s (e j) t (x j)) •
              Φ (List.ofFn (fun j => (U (e j)).map (T (x j)))).flatten)
          volume := by
      intro e s t
      obtain ⟨hΨ_cont, C_e0, M_e, hΨ_bd⟩ := h11B r (fun j => U (e j))
      let C_e : ℝ := max C_e0 0
      obtain ⟨_, _, env, _, henv_int, henv_bd, _⟩ := hEnv M_e
      have hcont_int : Continuous
          (fun x : Fin r → ℝ × ℝ × ℝ =>
            (∏ j, amp s (e j) t (x j)) •
              Φ (List.ofFn (fun j => (U (e j)).map (T (x j)))).flatten) := by
        refine Continuous.smul ?_ hΨ_cont
        exact continuous_finsetProd _ fun j _ => (hcont s (e j) t).comp (continuous_apply j)
      have hdom_int : Integrable (fun x : Fin r → ℝ × ℝ × ℝ => C_e * ∏ j : Fin r, env t (x j))
          volume :=
        (Integrable.fintype_prod (fun _ : Fin r => henv_int t)).const_mul C_e
      refine hdom_int.mono' hcont_int.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_smul, norm_prod]
      have h1 : ‖Φ (List.ofFn (fun j => (U (e j)).map (T (x j)))).flatten‖ ≤
          C_e * (1 + ‖x‖) ^ M_e :=
        (hΨ_bd x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      have h2 : (1 + ‖x‖) ^ M_e ≤ ∏ j : Fin r, (1 + ‖x j‖) ^ M_e :=
        one_add_pi_norm_pow_le_prod x M_e
      have h3 : (∏ j : Fin r, ‖amp s (e j) t (x j)‖) * (∏ j : Fin r, (1 + ‖x j‖) ^ M_e) ≤
          ∏ j : Fin r, env t (x j) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => henv_bd s (e j) t (x j))
      calc (∏ j, ‖amp s (e j) t (x j)‖) *
            ‖Φ (List.ofFn (fun j => (U (e j)).map (T (x j)))).flatten‖
          ≤ (∏ j, ‖amp s (e j) t (x j)‖) * (C_e * (1 + ‖x‖) ^ M_e) :=
            mul_le_mul_of_nonneg_left h1 (Finset.prod_nonneg fun j _ => norm_nonneg _)
        _ = C_e * ((∏ j, ‖amp s (e j) t (x j)‖) * (1 + ‖x‖) ^ M_e) := by ring
        _ ≤ C_e * ((∏ j, ‖amp s (e j) t (x j)‖) * (∏ j, (1 + ‖x j‖) ^ M_e)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h2 (Finset.prod_nonneg fun j _ => norm_nonneg _))
              (le_max_right _ _)
        _ ≤ C_e * ∏ j, env t (x j) := mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
    refine ⟨hInt, ?_⟩
    -- Part 1B: O((1 + |t|)^{-N}) commutator decay
    intro N
    let sw : Equiv.Perm (Fin r) := Equiv.swap i i'
    obtain ⟨hΨ1_cont, C1_0, M1, hΨ1_bd⟩ := h11B r U
    obtain ⟨hΨ2_cont, C2_0, M2, hΨ2_bd⟩ := h11B r (fun j => U (sw j))
    let M : ℕ := max M1 M2
    let CB : ℝ := max (max C1_0 C2_0) 0
    have hCB_nn : 0 ≤ CB := le_max_right _ _
    have hΨ1_M : ∀ y : Fin r → ℝ × ℝ × ℝ,
        ‖Φ (List.ofFn (fun j => (U j).map (T (y j)))).flatten‖ ≤ CB * (1 + ‖y‖) ^ M := by
      intro y
      have h1 := hΨ1_bd y
      have hC : C1_0 ≤ CB := le_trans (le_max_left _ _) (le_max_left _ _)
      have hpow : (1 + ‖y‖) ^ M1 ≤ (1 + ‖y‖) ^ M :=
        pow_le_pow_right₀ (by linarith [norm_nonneg y]) (le_max_left _ _)
      calc ‖Φ (List.ofFn (fun j => (U j).map (T (y j)))).flatten‖
          ≤ C1_0 * (1 + ‖y‖) ^ M1 := h1
        _ ≤ CB * (1 + ‖y‖) ^ M1 := mul_le_mul_of_nonneg_right hC (by positivity)
        _ ≤ CB * (1 + ‖y‖) ^ M := mul_le_mul_of_nonneg_left hpow hCB_nn
    have hΨ2_M : ∀ y : Fin r → ℝ × ℝ × ℝ,
        ‖Φ (List.ofFn (fun j => (U (sw j)).map (T (y (sw j))))).flatten‖ ≤
          CB * (1 + ‖y‖) ^ M := by
      intro y
      have h1 := hΨ2_bd (fun j => y (sw j))
      rw [norm_pi_comp_perm sw y] at h1
      have hC : C2_0 ≤ CB := le_trans (le_max_right _ _) (le_max_left _ _)
      have hpow : (1 + ‖y‖) ^ M2 ≤ (1 + ‖y‖) ^ M :=
        pow_le_pow_right₀ (by linarith [norm_nonneg y]) (le_max_right _ _)
      calc ‖Φ (List.ofFn (fun j => (U (sw j)).map (T (y (sw j))))).flatten‖
          ≤ C2_0 * (1 + ‖y‖) ^ M2 := h1
        _ ≤ CB * (1 + ‖y‖) ^ M2 := mul_le_mul_of_nonneg_right hC (by positivity)
        _ ≤ CB * (1 + ‖y‖) ^ M := mul_le_mul_of_nonneg_left hpow hCB_nn
    -- Compact support radius for U i and U i'
    obtain ⟨R_i, hRi_nn, hRi⟩ := exists_radius_list_compact_support (U i) (hU i)
    obtain ⟨R_i', hRi'_nn, hRi'⟩ := exists_radius_list_compact_support (U i') (hU i')
    let ρ : ℝ := R_i + R_i'
    obtain ⟨T0, hT0⟩ := h11C_spec ρ
    let T1 : ℝ := max T0 1
    have hT1_ge1 : 1 ≤ T1 := le_max_right _ _
    -- Locality cancellation when |t| ≥ T1 and both y i ∈ t•Box(i), y i' ∈ t•Box(i')
    have hCancel : ∀ (t : ℝ), T1 ≤ |t| → ∀ (y : Fin r → ℝ × ℝ × ℝ),
        (∃ w ∈ Box (lo i) (hi i) δ, y i = t • w) →
        (∃ w' ∈ Box (lo i') (hi i') δ, y i' = t • w') →
        Φ (List.ofFn (fun j => (U j).map (T (y j)))).flatten =
          Φ (List.ofFn (fun j => (U (sw j)).map (T (y (sw j))))).flatten := by
      intro t ht y ⟨w, hw, hyi⟩ ⟨w', hw', hyi'⟩
      let Bfun : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) := fun j => (U j).map (T (y j))
      obtain ⟨P, Q, hL1, hL2⟩ := list_ofFn_swap_adj Bfun i i' hii'
      change Φ (List.ofFn Bfun).flatten = Φ (List.ofFn (fun j => Bfun (sw j))).flatten
      rw [hL1, hL2]
      simp only [List.flatten_append, List.flatten_cons, ← List.append_assoc]
      refine phi_swap_blocks Φ hloc (Bfun i) (Bfun i') P.flatten Q.flatten ?_
      intro f hf g hg x hx z hz
      rcases List.mem_map.mp hf with ⟨f₀, hf₀, rfl⟩
      rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
      have hu : x - y i ∈ tsupport (f₀ : (ℝ × ℝ × ℝ) → ℂ) := tsupport_translate_mem T hT (y i) f₀ x hx
      have hv : z - y i' ∈ tsupport (g₀ : (ℝ × ℝ × ℝ) → ℂ) := tsupport_translate_mem T hT (y i') g₀ z hz
      have hnorm_uv : ‖(x - y i) - (z - y i')‖ ≤ ρ := by
        calc ‖(x - y i) - (z - y i')‖
            ≤ ‖x - y i‖ + ‖z - y i'‖ := norm_sub_le _ _
          _ ≤ R_i + R_i' := add_le_add (hRi f₀ hf₀ _ hu) (hRi' g₀ hg₀ _ hv)
      have hSl := hT0 t (le_trans (le_max_left _ _) ht) w hw w' hw' ((x - y i) - (z - y i')) hnorm_uv
      have hdiff : t • w - t • w' + ((x - y i) - (z - y i')) = x - z := by
        rw [← hyi, ← hyi']; abel
      rwa [hdiff] at hSl
    -- Envelopes and tail decay for K = N + r * (a + M + 3)
    obtain ⟨Cenv, hCenv_nn, env, henv_nn, henv_int, henv_bd, henv_int_bd⟩ := hEnv M
    let K : ℕ := N + r * (a + M + 3)
    obtain ⟨Ctail0, hCtail0⟩ := hdecay δ (K + M + 6) hδ_pos
    let Ctail : ℝ := max Ctail0 0
    have hCtail_nn : 0 ≤ Ctail := le_max_right _ _
    let tailF : ℝ → (ℝ × ℝ × ℝ) → ℝ := fun t x => (Ctail / (1 + |t|) ^ K) * phi3 x
    have htail_nn : ∀ t x, 0 ≤ tailF t x := fun t x => by dsimp only [tailF, phi3]; positivity
    have htail_int : ∀ t, Integrable (tailF t) volume := fun t =>
      integrable_inv_one_add_sq_prod3.const_mul (Ctail / (1 + |t|) ^ K)
    have htail_bd : ∀ s j t x, (¬ ∃ w ∈ Box (lo j) (hi j) δ, x = t • w) →
        ‖amp s j t x‖ * (1 + ‖x‖) ^ M ≤ tailF t x := by
      intro s j t x hx
      have h1 : ‖amp s j t x‖ ≤ Ctail / (1 + |t| + ‖x‖) ^ (K + M + 6) :=
        (hCtail0 s j t x hx).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      have h2 := tail_kernel_bound x t K M
      calc ‖amp s j t x‖ * (1 + ‖x‖) ^ M
          ≤ (Ctail / (1 + |t| + ‖x‖) ^ (K + M + 6)) * (1 + ‖x‖) ^ M :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Ctail * ((1 + ‖x‖) ^ M / (1 + |t| + ‖x‖) ^ (K + M + 6)) := by ring
        _ ≤ Ctail * ((1 / (1 + |t|) ^ K) * phi3 x) := mul_le_mul_of_nonneg_left h2 hCtail_nn
        _ = tailF t x := by dsimp only [tailF]; ring
    -- Choose final uniform constant C_final
    let Clarge : ℝ := 4 * CB * (Ctail * Real.pi ^ 3) * (max Cenv 1) ^ r
    let Csmall : ℝ := 2 * CB * (Cenv * (1 + T1) ^ (a + M + 3)) ^ r * (1 + T1) ^ N
    refine ⟨max Clarge Csmall, fun s t => ?_⟩
    -- Rewrite the second integral via measure-preserving permutation sw = Equiv.swap i i'
    have hmp : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ × ℝ × ℝ) sw) volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin r => ℝ × ℝ × ℝ) sw
    let f1 : (Fin r → ℝ × ℝ × ℝ) → H := fun y =>
      (∏ j, amp s j t (y j)) • Φ (List.ofFn (fun j => (U j).map (T (y j)))).flatten
    let f2 : (Fin r → ℝ × ℝ × ℝ) → H := fun y =>
      (∏ j, amp s j t (y j)) • Φ (List.ofFn (fun j => (U (sw j)).map (T (y (sw j))))).flatten
    have hrew2 :
        (∫ x : Fin r → ℝ × ℝ × ℝ, (∏ j, amp s (sw j) t (x j)) •
            Φ (List.ofFn (fun j => (U (sw j)).map (T (x j)))).flatten ∂volume) =
          ∫ y, f2 y ∂volume := by
      rw [← hmp.integral_comp']
      congr 1
      ext y
      have hcoord : ∀ j : Fin r,
          (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ × ℝ × ℝ) sw y) j = y (sw j) := by
        intro j
        change Equiv.piCongrLeft (fun _ : Fin r => ℝ × ℝ × ℝ) sw y j = y (sw j)
        have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin r => ℝ × ℝ × ℝ) sw y (sw j)
        simpa [sw] using h
      simp only [hcoord]
      have hprod : (∏ j : Fin r, amp s (sw j) t (y (sw j))) = ∏ j : Fin r, amp s j t (y j) :=
        Equiv.prod_comp sw (fun k => amp s k t (y k))
      rw [hprod]
    have hf1_int : Integrable f1 volume := by simpa [f1] using hInt (Equiv.refl _) s t
    have hf2_int : Integrable f2 volume := by
      have hsw_int := hInt sw s t
      have hcomp := (hmp.integrable_comp_emb
        (MeasurableEquiv.measurableEmbedding _)).2 hsw_int
      refine hcomp.congr (Filter.Eventually.of_forall fun y => ?_)
      have hcoord : ∀ j : Fin r,
          (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ × ℝ × ℝ) sw y) j = y (sw j) := by
        intro j
        change Equiv.piCongrLeft (fun _ : Fin r => ℝ × ℝ × ℝ) sw y j = y (sw j)
        have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin r => ℝ × ℝ × ℝ) sw y (sw j)
        simpa [sw] using h
      simp only [Function.comp_apply, hcoord]
      have hprod : (∏ j : Fin r, amp s (sw j) t (y (sw j))) = ∏ j : Fin r, amp s j t (y j) :=
        Equiv.prod_comp sw (fun k => amp s k t (y k))
      rw [hprod]
    have hsub_int :
        (∫ x : Fin r → ℝ × ℝ × ℝ, (∏ j, amp s ((Equiv.refl _) j) t (x j)) •
            Φ (List.ofFn (fun j => (U ((Equiv.refl _) j)).map (T (x j)))).flatten ∂volume) -
          (∫ x : Fin r → ℝ × ℝ × ℝ, (∏ j, amp s (sw j) t (x j)) •
            Φ (List.ofFn (fun j => (U (sw j)).map (T (x j)))).flatten ∂volume) =
          ∫ y, (f1 y - f2 y) ∂volume := by
      rw [hrew2]
      change (∫ y, f1 y ∂volume) - (∫ y, f2 y ∂volume) = ∫ y, (f1 y - f2 y) ∂volume
      exact (integral_sub hf1_int hf2_int).symm
    rw [hsub_int]
    -- Split into large |t| ≥ T1 and small |t| < T1
    by_cases ht : T1 ≤ |t|
    · -- Large |t| ≥ T1: pointwise domination by two factorized tail products
      let F_i : Fin r → (ℝ × ℝ × ℝ) → ℝ := fun j x => if j = i then tailF t x else env t x
      let F_i' : Fin r → (ℝ × ℝ × ℝ) → ℝ := fun j x => if j = i' then tailF t x else env t x
      have hFi_int : Integrable (fun y : Fin r → ℝ × ℝ × ℝ => ∏ j, F_i j (y j)) volume :=
        Integrable.fintype_prod fun j => by
          dsimp only [F_i]; split_ifs; exact htail_int t; exact henv_int t
      have hFi'_int : Integrable (fun y : Fin r → ℝ × ℝ × ℝ => ∏ j, F_i' j (y j)) volume :=
        Integrable.fintype_prod fun j => by
          dsimp only [F_i']; split_ifs; exact htail_int t; exact henv_int t
      have hdom_int : Integrable
          (fun y : Fin r → ℝ × ℝ × ℝ =>
            (2 * CB) * ((∏ j, F_i j (y j)) + (∏ j, F_i' j (y j)))) volume :=
        (hFi_int.add hFi'_int).const_mul (2 * CB)
      have hpt : ∀ y : Fin r → ℝ × ℝ × ℝ,
          ‖f1 y - f2 y‖ ≤ (2 * CB) * ((∏ j, F_i j (y j)) + (∏ j, F_i' j (y j))) := by
        intro y
        have hFi_nn : 0 ≤ ∏ j, F_i j (y j) := Finset.prod_nonneg fun j _ => by
          dsimp only [F_i]; split_ifs; exact htail_nn t _; exact henv_nn t _
        have hFi'_nn : 0 ≤ ∏ j, F_i' j (y j) := Finset.prod_nonneg fun j _ => by
          dsimp only [F_i']; split_ifs; exact htail_nn t _; exact henv_nn t _
        by_cases hbi : ∃ w ∈ Box (lo i) (hi i) δ, y i = t • w
        · by_cases hbi' : ∃ w' ∈ Box (lo i') (hi i') δ, y i' = t • w'
          · have hzero : f1 y - f2 y = 0 := by
              dsimp only [f1, f2]
              rw [hCancel t ht y hbi hbi', sub_self]
            rw [hzero, norm_zero]
            positivity
          · have hnorm_diff :
                ‖f1 y - f2 y‖ ≤
                  (2 * CB) * (∏ j, ‖amp s j t (y j)‖ * (1 + ‖y j‖) ^ M) := by
              dsimp only [f1, f2]
              rw [← smul_sub, norm_smul, norm_prod]
              have hvec :
                  ‖Φ (List.ofFn (fun j => (U j).map (T (y j)))).flatten -
                    Φ (List.ofFn (fun j => (U (sw j)).map (T (y (sw j))))).flatten‖ ≤
                    (2 * CB) * (1 + ‖y‖) ^ M := by
                calc _ ≤ ‖Φ (List.ofFn (fun j => (U j).map (T (y j)))).flatten‖ +
                        ‖Φ (List.ofFn (fun j => (U (sw j)).map (T (y (sw j))))).flatten‖ :=
                      norm_sub_le _ _
                  _ ≤ CB * (1 + ‖y‖) ^ M + CB * (1 + ‖y‖) ^ M :=
                      add_le_add (hΨ1_M y) (hΨ2_M y)
                  _ = (2 * CB) * (1 + ‖y‖) ^ M := by ring
              have hprod_le :
                  (∏ j, ‖amp s j t (y j)‖) * (1 + ‖y‖) ^ M ≤
                    ∏ j, ‖amp s j t (y j)‖ * (1 + ‖y j‖) ^ M := by
                rw [Finset.prod_mul_distrib]
                exact mul_le_mul_of_nonneg_left (one_add_pi_norm_pow_le_prod y M)
                  (Finset.prod_nonneg fun j _ => norm_nonneg _)
              calc (∏ j, ‖amp s j t (y j)‖) *
                    ‖Φ (List.ofFn (fun j => (U j).map (T (y j)))).flatten -
                      Φ (List.ofFn (fun j => (U (sw j)).map (T (y (sw j))))).flatten‖
                  ≤ (∏ j, ‖amp s j t (y j)‖) * ((2 * CB) * (1 + ‖y‖) ^ M) :=
                    mul_le_mul_of_nonneg_left hvec (Finset.prod_nonneg fun j _ => norm_nonneg _)
                _ = (2 * CB) * ((∏ j, ‖amp s j t (y j)‖) * (1 + ‖y‖) ^ M) := by ring
                _ ≤ (2 * CB) * (∏ j, ‖amp s j t (y j)‖ * (1 + ‖y j‖) ^ M) :=
                    mul_le_mul_of_nonneg_left hprod_le (by positivity)
            have hprod_i' :
                (∏ j, ‖amp s j t (y j)‖ * (1 + ‖y j‖) ^ M) ≤ ∏ j, F_i' j (y j) := by
              refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
              dsimp only [F_i']
              split_ifs with hj
              · rw [hj]; exact htail_bd s i' t (y i') hbi'
              · exact henv_bd s j t (y j)
            calc ‖f1 y - f2 y‖
                ≤ (2 * CB) * (∏ j, F_i' j (y j)) :=
                  hnorm_diff.trans (mul_le_mul_of_nonneg_left hprod_i' (by positivity))
              _ ≤ (2 * CB) * ((∏ j, F_i j (y j)) + (∏ j, F_i' j (y j))) := by
                  nlinarith
        · have hnorm_diff :
              ‖f1 y - f2 y‖ ≤
                (2 * CB) * (∏ j, ‖amp s j t (y j)‖ * (1 + ‖y j‖) ^ M) := by
            dsimp only [f1, f2]
            rw [← smul_sub, norm_smul, norm_prod]
            have hvec :
                ‖Φ (List.ofFn (fun j => (U j).map (T (y j)))).flatten -
                  Φ (List.ofFn (fun j => (U (sw j)).map (T (y (sw j))))).flatten‖ ≤
                  (2 * CB) * (1 + ‖y‖) ^ M := by
              calc _ ≤ ‖Φ (List.ofFn (fun j => (U j).map (T (y j)))).flatten‖ +
                      ‖Φ (List.ofFn (fun j => (U (sw j)).map (T (y (sw j))))).flatten‖ :=
                    norm_sub_le _ _
                _ ≤ CB * (1 + ‖y‖) ^ M + CB * (1 + ‖y‖) ^ M :=
                    add_le_add (hΨ1_M y) (hΨ2_M y)
                _ = (2 * CB) * (1 + ‖y‖) ^ M := by ring
            have hprod_le :
                (∏ j, ‖amp s j t (y j)‖) * (1 + ‖y‖) ^ M ≤
                  ∏ j, ‖amp s j t (y j)‖ * (1 + ‖y j‖) ^ M := by
              rw [Finset.prod_mul_distrib]
              exact mul_le_mul_of_nonneg_left (one_add_pi_norm_pow_le_prod y M)
                (Finset.prod_nonneg fun j _ => norm_nonneg _)
            calc (∏ j, ‖amp s j t (y j)‖) *
                  ‖Φ (List.ofFn (fun j => (U j).map (T (y j)))).flatten -
                    Φ (List.ofFn (fun j => (U (sw j)).map (T (y (sw j))))).flatten‖
                ≤ (∏ j, ‖amp s j t (y j)‖) * ((2 * CB) * (1 + ‖y‖) ^ M) :=
                  mul_le_mul_of_nonneg_left hvec (Finset.prod_nonneg fun j _ => norm_nonneg _)
              _ = (2 * CB) * ((∏ j, ‖amp s j t (y j)‖) * (1 + ‖y‖) ^ M) := by ring
              _ ≤ (2 * CB) * (∏ j, ‖amp s j t (y j)‖ * (1 + ‖y j‖) ^ M) :=
                  mul_le_mul_of_nonneg_left hprod_le (by positivity)
          have hprod_i :
              (∏ j, ‖amp s j t (y j)‖ * (1 + ‖y j‖) ^ M) ≤ ∏ j, F_i j (y j) := by
            refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
            dsimp only [F_i]
            split_ifs with hj
            · rw [hj]; exact htail_bd s i t (y i) hbi
            · exact henv_bd s j t (y j)
          calc ‖f1 y - f2 y‖
              ≤ (2 * CB) * (∏ j, F_i j (y j)) :=
                hnorm_diff.trans (mul_le_mul_of_nonneg_left hprod_i (by positivity))
            _ ≤ (2 * CB) * ((∏ j, F_i j (y j)) + (∏ j, F_i' j (y j))) := by
                nlinarith
      -- Integrate the pointwise bound using Fubini on Measure.pi
      have hbound_prod_int : ∀ (idx : Fin r) (F : Fin r → (ℝ × ℝ × ℝ) → ℝ),
          (∀ j x, F j x = if j = idx then tailF t x else env t x) →
          (∫ y : Fin r → ℝ × ℝ × ℝ, ∏ j, F j (y j) ∂volume) ≤
            (Ctail * Real.pi ^ 3) * (max Cenv 1) ^ r / (1 + |t|) ^ N := by
        intro idx F hF
        rw [integral_fintype_prod_volume_eq_prod]
        have htail_val : (∫ x, tailF t x ∂volume) = Ctail * Real.pi ^ 3 / (1 + |t|) ^ K := by
          dsimp only [tailF]
          rw [integral_const_mul, integral_inv_one_add_sq_prod3]
          ring
        have hsplit : (∏ j : Fin r, ∫ x, F j x ∂volume) =
            (∫ x, tailF t x ∂volume) *
              ∏ j ∈ Finset.univ.erase idx, ∫ x, env t x ∂volume := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
          congr 1
          · simp [hF]
          · refine Finset.prod_congr rfl fun j hj => ?_
            have hne : j ≠ idx := (Finset.mem_erase.mp hj).1
            simp [hF, hne]
        rw [hsplit, htail_val]
        have hrest :
            (∏ j ∈ Finset.univ.erase idx, ∫ x, env t x ∂volume) ≤
              (max Cenv 1) ^ r * (1 + |t|) ^ (r * (a + M + 3)) := by
          have h1 : ∀ j ∈ Finset.univ.erase idx,
              0 ≤ ∫ x, env t x ∂volume := fun j _ => integral_nonneg (henv_nn t)
          have h2 : ∀ j ∈ Finset.univ.erase idx,
              (∫ x, env t x ∂volume) ≤ max Cenv 1 * (1 + |t|) ^ (a + M + 3) := fun j _ =>
            (henv_int_bd t).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          have hprod := Finset.prod_le_prod₀ h1 h2
          have hbase_ge1 : 1 ≤ max Cenv 1 * (1 + |t|) ^ (a + M + 3) :=
            one_le_mul_of_one_le_of_one_le (le_max_right _ _)
              (one_le_pow₀ (by linarith [abs_nonneg t]))
          have hpow_le : (max Cenv 1 * (1 + |t|) ^ (a + M + 3)) ^ (r - 1) ≤
              (max Cenv 1 * (1 + |t|) ^ (a + M + 3)) ^ r :=
            pow_le_pow_right₀ hbase_ge1 (Nat.sub_le r 1)
          calc (∏ j ∈ Finset.univ.erase idx, ∫ x, env t x ∂volume)
              ≤ ∏ _j ∈ Finset.univ.erase idx, (max Cenv 1 * (1 + |t|) ^ (a + M + 3)) := hprod
            _ = (max Cenv 1 * (1 + |t|) ^ (a + M + 3)) ^ (r - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ idx),
                  Finset.card_univ, Fintype.card_fin]
            _ ≤ (max Cenv 1 * (1 + |t|) ^ (a + M + 3)) ^ r := hpow_le
            _ = (max Cenv 1) ^ r * ((1 + |t|) ^ (a + M + 3)) ^ r := mul_pow _ _ _
            _ = (max Cenv 1) ^ r * (1 + |t|) ^ (r * (a + M + 3)) := by
                rw [← pow_mul, mul_comm (a + M + 3) r]
        have hmul := mul_le_mul_of_nonneg_left hrest (show 0 ≤ Ctail * Real.pi ^ 3 / (1 + |t|) ^ K by positivity)
        have hcancel :
            (Ctail * Real.pi ^ 3 / (1 + |t|) ^ K) *
              ((max Cenv 1) ^ r * (1 + |t|) ^ (r * (a + M + 3))) =
              (Ctail * Real.pi ^ 3) * (max Cenv 1) ^ r / (1 + |t|) ^ N := by
          have hK_eq : (1 + |t|) ^ K = (1 + |t|) ^ N * (1 + |t|) ^ (r * (a + M + 3)) := by
            dsimp only [K]; rw [pow_add]
          rw [hK_eq]
          have hpos1 : (1 + |t|) ^ N ≠ 0 := by positivity
          have hpos2 : (1 + |t|) ^ (r * (a + M + 3)) ≠ 0 := by positivity
          field_simp [hpos1, hpos2]
        linarith
      have hI1 := hbound_prod_int i F_i (fun j x => rfl)
      have hI2 := hbound_prod_int i' F_i' (fun j x => rfl)
      have hnorm_le :
          ‖∫ y, (f1 y - f2 y) ∂volume‖ ≤
            ∫ y : Fin r → ℝ × ℝ × ℝ,
              (2 * CB) * ((∏ j, F_i j (y j)) + (∏ j, F_i' j (y j))) ∂volume :=
        (norm_integral_le_integral_norm _).trans
          (integral_mono (hf1_int.sub hf2_int).norm hdom_int hpt)
      rw [integral_const_mul, integral_add hFi_int hFi'_int] at hnorm_le
      have hClarge_bound :
          (2 * CB) * ((∫ y : Fin r → ℝ × ℝ × ℝ, ∏ j, F_i j (y j) ∂volume) +
            (∫ y : Fin r → ℝ × ℝ × ℝ, ∏ j, F_i' j (y j) ∂volume)) ≤
            Clarge / (1 + |t|) ^ N := by
        have hsum := add_le_add hI1 hI2
        have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * CB by positivity)
        dsimp only [Clarge]
        linarith [show (2 * CB) *
          ((Ctail * Real.pi ^ 3) * (max Cenv 1) ^ r / (1 + |t|) ^ N +
            (Ctail * Real.pi ^ 3) * (max Cenv 1) ^ r / (1 + |t|) ^ N) =
          4 * CB * (Ctail * Real.pi ^ 3) * (max Cenv 1) ^ r / (1 + |t|) ^ N by ring]
      exact (hnorm_le.trans hClarge_bound).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
    · -- Small |t| < T1: direct envelope bound
      have ht_lt : |t| < T1 := lt_of_not_ge ht
      have hdom_small : Integrable
          (fun y : Fin r → ℝ × ℝ × ℝ => (2 * CB) * ∏ j : Fin r, env t (y j)) volume :=
        (Integrable.fintype_prod (fun _ : Fin r => henv_int t)).const_mul (2 * CB)
      have hpt_small : ∀ y : Fin r → ℝ × ℝ × ℝ,
          ‖f1 y - f2 y‖ ≤ (2 * CB) * ∏ j : Fin r, env t (y j) := by
        intro y
        dsimp only [f1, f2]
        rw [← smul_sub, norm_smul, norm_prod]
        have hvec :
            ‖Φ (List.ofFn (fun j => (U j).map (T (y j)))).flatten -
              Φ (List.ofFn (fun j => (U (sw j)).map (T (y (sw j))))).flatten‖ ≤
              (2 * CB) * (1 + ‖y‖) ^ M := by
          calc _ ≤ ‖Φ (List.ofFn (fun j => (U j).map (T (y j)))).flatten‖ +
                  ‖Φ (List.ofFn (fun j => (U (sw j)).map (T (y (sw j))))).flatten‖ :=
                norm_sub_le _ _
            _ ≤ CB * (1 + ‖y‖) ^ M + CB * (1 + ‖y‖) ^ M := add_le_add (hΨ1_M y) (hΨ2_M y)
            _ = (2 * CB) * (1 + ‖y‖) ^ M := by ring
        have hprod_le :
            (∏ j, ‖amp s j t (y j)‖) * (1 + ‖y‖) ^ M ≤
              ∏ j, env t (y j) := by
          calc (∏ j, ‖amp s j t (y j)‖) * (1 + ‖y‖) ^ M
              ≤ (∏ j, ‖amp s j t (y j)‖) * (∏ j, (1 + ‖y j‖) ^ M) :=
                mul_le_mul_of_nonneg_left (one_add_pi_norm_pow_le_prod y M)
                  (Finset.prod_nonneg fun j _ => norm_nonneg _)
            _ = ∏ j, ‖amp s j t (y j)‖ * (1 + ‖y j‖) ^ M := (Finset.prod_mul_distrib).symm
            _ ≤ ∏ j, env t (y j) :=
                Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => henv_bd s j t (y j))
        calc (∏ j, ‖amp s j t (y j)‖) *
              ‖Φ (List.ofFn (fun j => (U j).map (T (y j)))).flatten -
                Φ (List.ofFn (fun j => (U (sw j)).map (T (y (sw j))))).flatten‖
            ≤ (∏ j, ‖amp s j t (y j)‖) * ((2 * CB) * (1 + ‖y‖) ^ M) :=
              mul_le_mul_of_nonneg_left hvec (Finset.prod_nonneg fun j _ => norm_nonneg _)
          _ = (2 * CB) * ((∏ j, ‖amp s j t (y j)‖) * (1 + ‖y‖) ^ M) := by ring
          _ ≤ (2 * CB) * ∏ j, env t (y j) := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      have hnorm_le :
          ‖∫ y, (f1 y - f2 y) ∂volume‖ ≤ (2 * CB) * ∏ _j : Fin r, ∫ x, env t x ∂volume := by
        calc ‖∫ y, (f1 y - f2 y) ∂volume‖
            ≤ ∫ y, (2 * CB) * ∏ j : Fin r, env t (y j) ∂volume :=
              (norm_integral_le_integral_norm _).trans
                (integral_mono (hf1_int.sub hf2_int).norm hdom_small hpt_small)
          _ = (2 * CB) * ∏ _j : Fin r, ∫ x, env t x ∂volume := by
              rw [integral_const_mul, integral_fintype_prod_volume_eq_prod]
      have hprod_small :
          (∏ _j : Fin r, ∫ x, env t x ∂volume) ≤ (Cenv * (1 + T1) ^ (a + M + 3)) ^ r := by
        have h1 : ∀ _j : Fin r, ∫ x, env t x ∂volume ≤ Cenv * (1 + T1) ^ (a + M + 3) := fun _ =>
          (henv_int_bd t).trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) _) hCenv_nn)
        calc (∏ _j : Fin r, ∫ x, env t x ∂volume)
            ≤ ∏ _j : Fin r, (Cenv * (1 + T1) ^ (a + M + 3)) :=
              Finset.prod_le_prod₀ (fun _ _ => integral_nonneg (henv_nn t)) (fun j _ => h1 j)
          _ = (Cenv * (1 + T1) ^ (a + M + 3)) ^ r := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hsmall_div :
          (2 * CB) * (Cenv * (1 + T1) ^ (a + M + 3)) ^ r ≤ Csmall / (1 + |t|) ^ N := by
        rw [le_div_iff₀ (by positivity)]
        dsimp only [Csmall]
        have hpow_le : (1 + |t|) ^ N ≤ (1 + T1) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith) N
        exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      exact (hnorm_le.trans (mul_le_mul_of_nonneg_left hprod_small (by positivity))).trans
        (hsmall_div.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))
  refine ⟨hClause1, ?_⟩
  -- Clause 2: Real-packet corollary via Step 11A + Clause 1 (with S = Unit)
  intro r U hU lam hlam fh c d isAdj isDeriv hfh hsupp lo hi hvel_hyp i i' hii' hsep
  let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
    k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
  let Box : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ → Set (ℝ × ℝ × ℝ) := fun a b δ =>
    Set.Icc (a.1 - δ, a.2.1 - δ, a.2.2 - δ) (b.1 + δ, b.2.1 + δ, b.2.2 + δ)
  let h_rel : Fin r → (ℝ × ℝ × ℝ) → ℝ := fun j k =>
    k.2.2 - Real.sqrt ((lam j) ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
  let coeff : Fin r → (ℝ × ℝ × ℝ) → ℂ := fun j k =>
    if isDeriv j then Complex.I * ((h_rel j k : ℝ) : ℂ) * fh j k else fh j k
  let raw : Fin r → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun j t x =>
    ∫ k : ℝ × ℝ × ℝ, coeff j k * Complex.exp (Complex.I * ((t * h_rel j k - mink k x : ℝ) : ℂ))
      ∂MeasureTheory.volume
  let amp_real : Fin r → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun j t x =>
    if isAdj j then star (raw j t x) else raw j t x
  -- Apply Step 11A (with S = Unit) to each packet j : Fin r
  have h11A_each : ∀ j : Fin r,
      (∀ t, Continuous (raw j t)) ∧
      (∃ C : ℝ, ∀ t x, ‖raw j t x‖ ≤ C) ∧
      (∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ t x,
        (¬ ∃ w ∈ Box (lo j) (hi j) δ, x = t • w) → ‖raw j t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N) := by
    intro j
    have hh_j : ContDiff ℝ (⊤ : ℕ∞) (h_rel j) := contDiff_h_rel (lam j) (hlam j)
    have hcoeff_j : ContDiff ℝ (⊤ : ℕ∞) (coeff j) := by
      dsimp only [coeff]
      split_ifs
      · exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hh_j)).mul (hfh j)
      · exact hfh j
    have hsupp_coeff_j : tsupport (coeff j) ⊆
        {k : ℝ × ℝ × ℝ | (c j).1 < k.1 ∧ k.1 < (d j).1 ∧
          (c j).2.1 < k.2.1 ∧ k.2.1 < (d j).2.1 ∧
          (c j).2.2 < k.2.2 ∧ k.2.2 < (d j).2.2} := by
      refine Set.Subset.trans ?_ (hsupp j)
      dsimp only [coeff]
      split_ifs
      · exact closure_mono (Function.support_mul_subset_right _ _)
      · exact Set.Subset.rfl
    have hbd_j : ∀ n : ℕ, 1 ≤ n → ∃ P : ℝ, ∀ _ : Unit, ∀ k ∈ Set.Icc (c j) (d j),
        ‖iteratedFDeriv ℝ n (h_rel j) k‖ ≤ P := by
      intro n _
      have hcont_n : Continuous (iteratedFDeriv ℝ n (h_rel j)) :=
        hh_j.continuous_iteratedFDeriv (m := n) (by simp)
      obtain ⟨P, hP⟩ := (isCompact_Icc_prod3 (c j) (d j)).exists_bound_of_continuousOn
        hcont_n.continuousOn
      exact ⟨P, fun _ k hk => hP k hk⟩
    have hvel_j : ∀ _ : Unit, ∀ k ∈ Set.Icc (c j) (d j),
        (-(fderiv ℝ (h_rel j) k (1, 0, 0)), -(fderiv ℝ (h_rel j) k (0, 1, 0)),
          fderiv ℝ (h_rel j) k (0, 0, 1)) ∈ Set.Icc (lo j) (hi j) := by
      intro _ k hk
      rw [fderiv_h_rel_velocity (lam j) (hlam j) k]
      exact hvel_hyp j k hk
    have hres := h11A (S := Unit) (fun _ => h_rel j) (coeff j) (c j) (d j) (lo j) (hi j)
      hcoeff_j hsupp_coeff_j (fun _ => hh_j) hbd_j hvel_j
    dsimp only at hres
    exact ⟨fun t => hres.1 () t,
      let ⟨C, hC⟩ := hres.2.1; ⟨C, fun t x => hC () t x⟩,
      fun δ N hδ => let ⟨C, hC⟩ := hres.2.2 δ N hδ; ⟨C, fun t x hx => hC () t x hx⟩⟩
  -- Assemble the Clause 1 premises for S = Unit and amp = fun _ => amp_real
  have hcont_real : ∀ (_ : Unit) (j : Fin r) (t : ℝ), Continuous (amp_real j t) := by
    intro _ j t
    dsimp only [amp_real]
    split_ifs
    · exact continuous_star.comp ((h11A_each j).1 t)
    · exact (h11A_each j).1 t
  have hgrow_real : ∃ (C : ℝ) (a : ℕ), ∀ (_ : Unit) (j : Fin r) (t : ℝ) (x : ℝ × ℝ × ℝ),
      ‖amp_real j t x‖ ≤ C * (1 + |t|) ^ a := by
    have hex : ∀ j : Fin r, ∃ C : ℝ, ∀ t x, ‖raw j t x‖ ≤ C := fun j => (h11A_each j).2.1
    choose Cj hCj using hex
    refine ⟨∑ j : Fin r, max (Cj j) 0, 0, fun _ j t x => ?_⟩
    rw [pow_zero, mul_one]
    have hnorm_eq : ‖amp_real j t x‖ = ‖raw j t x‖ := by
      dsimp only [amp_real]; split_ifs <;> simp
    rw [hnorm_eq]
    calc ‖raw j t x‖ ≤ max (Cj j) 0 := (hCj j t x).trans (le_max_left _ _)
      _ ≤ ∑ k : Fin r, max (Cj k) 0 :=
          Finset.single_le_sum (fun k _ => le_max_right _ _) (Finset.mem_univ j)
  have hdecay_real : ∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ,
      ∀ (_ : Unit) (j : Fin r) (t : ℝ) (x : ℝ × ℝ × ℝ),
        (¬ ∃ w ∈ Box (lo j) (hi j) δ, x = t • w) →
        ‖amp_real j t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N := by
    intro δ N hδ
    have hex : ∀ j : Fin r, ∃ C : ℝ, ∀ t x,
        (¬ ∃ w ∈ Box (lo j) (hi j) δ, x = t • w) → ‖raw j t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N :=
      fun j => (h11A_each j).2.2 δ N hδ
    choose Cj hCj using hex
    refine ⟨∑ j : Fin r, max (Cj j) 0, fun _ j t x hx => ?_⟩
    have hnorm_eq : ‖amp_real j t x‖ = ‖raw j t x‖ := by
      dsimp only [amp_real]; split_ifs <;> simp
    rw [hnorm_eq]
    have hCle : Cj j ≤ ∑ k : Fin r, max (Cj k) 0 :=
      (le_max_left _ _).trans
        (Finset.single_le_sum (fun k _ => le_max_right _ _) (Finset.mem_univ j))
    exact (hCj j t x hx).trans (div_le_div_of_nonneg_right hCle (by positivity))
  have hFinal := hClause1 (S := Unit) r U hU (fun _ => amp_real) lo hi
    hcont_real hgrow_real hdecay_real i i' hii' hsep
  exact ⟨fun e t => hFinal.1 e () t,
    fun N => let ⟨C, hC⟩ := hFinal.2 N; ⟨C, fun t => hC () t⟩⟩

/-- **Section 5.4, Step 11D (Commutator decay in any string on the vacuum, plus real-packet
corollary with zero amplitude premises).**
1. Given multilinear, tempered, local `Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H` and compactly
 supported polynomial blocks `U : Fin r → List 𝒮`, for any amplitude family `amp s j t x`
 satisfying the continuity, polynomial-in-`t` growth, and off-`t•Box` rapid-decay conclusions
 of Step 11A (including `t`-weighted `s`-interpolated derivatives), swapping adjacent blocks `i` and `i' = i + 1` with spacelike-separated velocity
 boxes gives integrability and `O((1 + |t|)^{-N})` norm decay for every `N : ℕ`, uniformly in `s`.
2. **Real-packet corollary (closing Step 11):** instantiating each `amp j` as a true relativistic
 mass-`λ_j` packet `pkt` (`h_j(k) = k⁰ - √(λ_j² + k₁² + k₂²)`), its complex conjugate (adjoint
 letter), or its time derivative (`i h_j f̂_j`),
 deduces integrability and `O((1 + |t|)^{-N})` commutator decay from `hlin`, `hbound`, and
 `hloc` alone (zero amplitude estimates assumed). -/
theorem sec5_step11D_commutator_decay_in_any_string_and_real_packets_proof
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (T : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (hlin : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b : ℂ)
      (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hloc : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
      Φ (P ++ f :: g :: Q) = Φ (P ++ g :: f :: Q)) :
    let Sl : (ℝ × ℝ × ℝ) → Prop := fun z => z.2.2 ^ 2 < z.1 ^ 2 + z.2.1 ^ 2
    let Box : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ → Set (ℝ × ℝ × ℝ) := fun a b δ =>
      Set.Icc (a.1 - δ, a.2.1 - δ, a.2.2 - δ) (b.1 + δ, b.2.1 + δ, b.2.2 + δ)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
      k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
    -- Clause 1: General amplitude family (serving both Step 11 and Step 14 uniform in s)
    (∀ {S : Type} (r : ℕ) (U : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      (∀ j, ∀ f ∈ U j, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) →
      ∀ (amp : S → Fin r → ℝ → (ℝ × ℝ × ℝ) → ℂ) (lo hi : Fin r → ℝ × ℝ × ℝ),
        (∀ s j t, Continuous (amp s j t)) →
        (∃ (C : ℝ) (a : ℕ), ∀ s j t x, ‖amp s j t x‖ ≤ C * (1 + |t|) ^ a) →
        (∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ s j t x,
          (¬ ∃ w ∈ Box (lo j) (hi j) δ, x = t • w) → ‖amp s j t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N) →
        ∀ (i i' : Fin r), i'.val = i.val + 1 →
        (∀ w ∈ Set.Icc (lo i) (hi i), ∀ w' ∈ Set.Icc (lo i') (hi i'), Sl (w - w')) →
        let integrand : Equiv.Perm (Fin r) → S → ℝ → (Fin r → ℝ × ℝ × ℝ) → H := fun e s t x =>
          (∏ j, amp s (e j) t (x j)) •
            Φ (List.ofFn (fun j => (U (e j)).map (T (x j)))).flatten
        (∀ e s t, MeasureTheory.Integrable (integrand e s t) MeasureTheory.volume) ∧
        ∀ N : ℕ, ∃ C : ℝ, ∀ s t,
          ‖(∫ x, integrand (Equiv.refl _) s t x ∂MeasureTheory.volume) -
            (∫ x, integrand (Equiv.swap i i') s t x ∂MeasureTheory.volume)‖ ≤
            C / (1 + |t|) ^ N) ∧
    -- Clause 2: Real-packet corollary (packet, adjoint conjugate, or time derivative; zero amplitude premises)
    (∀ (r : ℕ) (U : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      (∀ j, ∀ f ∈ U j, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) →
      ∀ (lam : Fin r → ℝ), (∀ j, 0 < lam j) →
      ∀ (fh : Fin r → (ℝ × ℝ × ℝ) → ℂ) (c d : Fin r → ℝ × ℝ × ℝ)
        (isAdj isDeriv : Fin r → Bool),
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (fh j)) →
        (∀ j, tsupport (fh j) ⊆
          {k : ℝ × ℝ × ℝ | (c j).1 < k.1 ∧ k.1 < (d j).1 ∧
            (c j).2.1 < k.2.1 ∧ k.2.1 < (d j).2.1 ∧
            (c j).2.2 < k.2.2 ∧ k.2.2 < (d j).2.2}) →
        ∀ (lo hi : Fin r → ℝ × ℝ × ℝ),
        (∀ j, ∀ k ∈ Set.Icc (c j) (d j),
          let ω := Real.sqrt ((lam j) ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
          (k.1 / ω, k.2.1 / ω, (1 : ℝ)) ∈ Set.Icc (lo j) (hi j)) →
        ∀ (i i' : Fin r), i'.val = i.val + 1 →
        (∀ w ∈ Set.Icc (lo i) (hi i), ∀ w' ∈ Set.Icc (lo i') (hi i'), Sl (w - w')) →
        let h_rel : Fin r → (ℝ × ℝ × ℝ) → ℝ := fun j k =>
          k.2.2 - Real.sqrt ((lam j) ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
        let amp_real : Fin r → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun j t x =>
          let coeff : (ℝ × ℝ × ℝ) → ℂ := fun k =>
            if isDeriv j then Complex.I * ((h_rel j k : ℝ) : ℂ) * fh j k else fh j k
          let raw := ∫ k : ℝ × ℝ × ℝ,
            coeff k * Complex.exp (Complex.I * ((t * h_rel j k - mink k x : ℝ) : ℂ))
              ∂MeasureTheory.volume
          if isAdj j then star raw else raw
        let integrand : Equiv.Perm (Fin r) → ℝ → (Fin r → ℝ × ℝ × ℝ) → H := fun e t x =>
          (∏ j, amp_real (e j) t (x j)) •
            Φ (List.ofFn (fun j => (U (e j)).map (T (x j)))).flatten
        (∀ e t, MeasureTheory.Integrable (integrand e t) MeasureTheory.volume) ∧
        ∀ N : ℕ, ∃ C : ℝ, ∀ t,
          ‖(∫ x, integrand (Equiv.refl _) t x ∂MeasureTheory.volume) -
            (∫ x, integrand (Equiv.swap i i') t x ∂MeasureTheory.volume)‖ ≤
            C / (1 + |t|) ^ N) :=
  sec5_step11D_from_ABC Φ T hT hloc
    (fun h fh c d lo hi hfh hsupp hh hbd hvel =>
      sec5_step11A_packet_localized_on_velocity_box_proof h fh c d lo hi hfh hsupp hh hbd hvel)
    (fun r U => sec5_step11B_translated_strings_continuous_polynomial_growth_proof
      Φ T hT hlin hbound r U)
    sec5_step11C_velocity_boxes_spacelike_for_large_times_proof

end IsingStableParticles.Proofs

end
