-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs
public import IsingStableParticles.Defs.Wave3Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import IsingStableParticles.Proofs.Wave2FiniteIsingBridge
import IsingStableParticles.Proofs.Wave10Group1Closing
import IsingStableParticles.Proofs.Wave10Group1ConnectorA
import IsingStableParticles.Proofs.Wave10Group1ConnectorDSchwartz
import IsingStableParticles.Proofs.Wave10Group2Closing
import IsingStableParticles.Proofs.Wave10ConnectorE
import IsingStableParticles.Proofs.Wave9PieceDGroups34Closing

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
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
# Main Results: Theorems 2.1, 3.1, 4.1 and Lemmas 4.2–4.4 from Cited Inputs (`thm21_thm31_thm41_lem42_43_44_from_cited_inputs`)

Assembles six numbered results of the paper in ONE single theorem for the SAME shared
`(μ, P, X_bar, H_OS, S_semi, m)` directly from cited inputs alone (zero intermediate results of
this paper as premises):

1. **Theorem 2.1 (all Schwartz tests):** convergence of all joint characteristic functions and all
 joint moments of finitely many Schwartz tests `SchwartzMap (ℝ × ℝ × ℝ) ℝ` to the a.s.-linear
 random field `X_bar` on `(Ω, P)`, exponential integrability, continuum proxy `(2.1)`, variance
 bound `(2.2)`, constant mean density, Euclidean invariance (`transΩ`, `ϑ`, `SO(3)`),
 non-Gaussianity (`κ₄ ≠ 0`), and the concrete OS–GNS Hilbert space, semigroup `S_semi`, and sharp
 spectral gap `0 < m < ∞`. (Note: Lean proves convergence of all joint characteristic functions
 and moments of finitely many Schwartz tests; the step from there to convergence in law on
 `S'(ℝ³)` is not part of this theorem. It is proved in `Proofs/Wave11Thm21SDistLaw.lean` from Lévy's
 continuity theorem on `S'(ℝ³)`, which is a cited input.)
2. **Theorem 3.1:** exponential mixing for every `b > 0`, every `0 < ν < m`, and every finite or
 infinite measurable exterior event `D`.
3. **Theorem 4.1, Lemma 4.2, Lemma 4.3, and Lemma 4.4:** on constructed concrete 3D Ising torus
 spectra for the same `μ` and `m`. (Note on Lemma 4.2 placement: every bulk center `x ∈ ℤ³` is
 covered; in the cylinder and periodic cube the box sits at one canonical centered placement;
 other placements follow by torus translation.)

The conclusion has no clause that `μ k` is the infinite-volume limit of the Ising models on the free
cubes. `main_results_all_10_from_cited_inputs_Froehlich_and_SNAG` states it in `PART I-0`.

Notes on cited inputs and parameters:
- `hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4` is a cited fact: the critical spin dimension (`[Huang]`).
- `G_c`, `G_β`, `A` and the fields `χ`, `ξ`, `s_scale` of `seq` are parameters; the cited facts
 hold for the physical ones.
- `[Therm]`, `[Hot]`, and `[Mag]` are cited earlier papers of the same author; `[DSS]`, `[ADS]`,
 and `[Huang]` are cited papers of other authors; Bochner–Minlos continuity (with explicit
 continuity at `0`, proved in Lean) is a named outside input in the thermal regime.
- Premise `(1)`: `[DSS, Thm 1.1]`, Griffiths, `[ADS]` (uniqueness is proved in Lean).
- Premise `(2)`: `[DSS, Cor. 1.3]` and Griffiths (passage to `μ_k` is proved in Lean).
- Premise `(3)`: `[Therm, (1.3)–(1.5)]`, `[Mag, Section 2]`.
- Premise `(4)`: `[Huang, Thm 1.1]` (step to `|f|` proved in Lean); in the thermal regime,
 `[Hot, Thm 1.1, Prop. 3.3, Thm 7.1, (8.1)]` (stated in units of `R ≍ N`, where `[Hot]` prints
 `χ ≍ N³ A_N` and `N ≍ ξ`) plus Bochner–Minlos continuity; in the magnetic regime,
 `[Mag, Thms 1.1 and 1.2, (2.3)]` and the proof of Thm 1.1 for the fourth cumulant.
- Premise `(5)`: in the thermal regime, `[Hot, Prop. 3.3 and Thm 7.1]` with stability as in
 `[Therm, (1.5)]` (at every small tolerance the first loss `N` is at least a constant times `ξ`;
 our display `eq:stable` is derived from this in Lean); on the magnetic axis, `β_k = β_c`, so
 `G_{β,k} = G_c`.
- Premise `(6)`: `[Therm, Lemma 2.3]` (restoring the field is proved in Lean).
- Premises `(7)` and `(8)`: `[Huang, Cor. 14.10]`.
-/

/-! ### Helper lemmas for extending Theorem 2.1 from compactly supported smooth tests to Schwartz tests -/

section BridgeHelpers

private noncomputable def mf_len (x : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)

private noncomputable def mf_wt (x : ℝ × ℝ × ℝ) : ℝ := (1 + mf_len x) ^ (-(4 : ℝ))

private noncomputable def mf_pt (R : ℕ) (i : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ :=
  ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))

private def mf_box (r : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (0 - (r : ℤ)) (0 + (r : ℤ)) ×ˢ
    Finset.Icc (0 - (r : ℤ)) (0 + (r : ℤ)) ×ˢ
    Finset.Icc (0 - (r : ℤ)) (0 + (r : ℤ))

private lemma mf_len_nonneg (x : ℝ × ℝ × ℝ) : 0 ≤ mf_len x := Real.sqrt_nonneg _

private lemma mf_abs_le_len (x : ℝ × ℝ × ℝ) :
    |x.1| ≤ mf_len x ∧ |x.2.1| ≤ mf_len x ∧ |x.2.2| ≤ mf_len x := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [mf_len]
    apply Real.abs_le_sqrt
    nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2]

private lemma mf_len_le_two_norm (x : ℝ × ℝ × ℝ) : mf_len x ≤ 2 * ‖x‖ := by
  have h1 : |x.1| ≤ ‖x‖ := le_max_left _ _
  have h2 : |x.2.1| ≤ ‖x‖ := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : |x.2.2| ≤ ‖x‖ := (le_max_right _ _).trans (le_max_right _ _)
  rw [mf_len]
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2,
    sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2,
    sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2, sq_nonneg ‖x‖]

private lemma mf_one_add_len_pos (x : ℝ × ℝ × ℝ) : 0 < 1 + mf_len x := by
  linarith [mf_len_nonneg x]

private lemma mf_wt_eq (x : ℝ × ℝ × ℝ) : mf_wt x = ((1 + mf_len x) ^ 4)⁻¹ := by
  rw [mf_wt, Real.rpow_neg (mf_one_add_len_pos x).le]
  norm_cast

private lemma mf_wt_pos (x : ℝ × ℝ × ℝ) : 0 < mf_wt x :=
  Real.rpow_pos_of_pos (mf_one_add_len_pos x) _

private lemma mf_exists_schwartz_wt (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |f x| ≤ D * mf_wt x := by
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ 4 * ((Finset.Iic ((4, 0) : ℕ × ℕ)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f := ⟨_, rfl⟩
  have h : ∀ x, (1 + ‖x‖) ^ 4 * |f x| ≤ D := fun x => by
    have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, 0)) (k := 4) (n := 0)
      le_rfl le_rfl f x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    rw [hD]
    exact h1
  have hD0 : 0 ≤ D := (by positivity : (0 : ℝ) ≤ (1 + ‖(0 : ℝ × ℝ × ℝ)‖) ^ 4 * |f 0|).trans (h 0)
  refine ⟨2 ^ 4 * D, by positivity, fun x => ?_⟩
  have hl := mf_one_add_len_pos x
  rw [mf_wt_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h2 : (1 + mf_len x) ^ 4 ≤ (2 * (1 + ‖x‖)) ^ 4 :=
    pow_le_pow_left₀ hl.le (by linarith [mf_len_le_two_norm x]) 4
  calc |f x| * (1 + mf_len x) ^ 4 ≤ |f x| * (2 * (1 + ‖x‖)) ^ 4 := by gcongr
    _ = 2 ^ 4 * ((1 + ‖x‖) ^ 4 * |f x|) := by ring
    _ ≤ 2 ^ 4 * D := by gcongr; exact h x

private lemma mf_rpow_step {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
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

private noncomputable def mf_prof (R n : ℕ) : ℝ := (1 + (n : ℝ) / (R : ℝ)) ^ (-(4 / 3 : ℝ))

private lemma mf_sum_box_wt_le {R : ℕ} (hR : 1 ≤ R) (N : ℕ) :
    ∑ i ∈ mf_box N, mf_wt (mf_pt R i) ≤ 512 * (R : ℝ) ^ 3 := by
  have hprof0 : ∀ n, 0 ≤ mf_prof R n := fun n => Real.rpow_nonneg (by positivity) _
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h1d : ∑ n ∈ Finset.range (N + 1), mf_prof R n ≤ 4 * R := by
    have hind : ∀ m : ℕ, ∑ n ∈ Finset.range (m + 1), mf_prof R n ≤
        1 + 3 * R * (1 - (1 + (m : ℝ) / R) ^ (-(1 / 3 : ℝ))) := by
      intro m
      induction m with
      | zero => simp [mf_prof]
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hstep := mf_rpow_step (u := 1 + (m : ℝ) / R) (v := 1 + ((m + 1 : ℕ) : ℝ) / R)
          (by positivity) (by gcongr; exact Nat.le_succ m)
        have hdiff : (1 + ((m + 1 : ℕ) : ℝ) / R) - (1 + (m : ℝ) / R) = 1 / R := by
          push_cast; ring
        rw [hdiff] at hstep
        have h2 := mul_le_mul_of_nonneg_left hstep hR0.le
        rw [← mul_assoc, mul_one_div_cancel hR0.ne', one_mul] at h2
        change _ + (1 + ((m + 1 : ℕ) : ℝ) / R) ^ (-(4 / 3 : ℝ)) ≤ _
        linarith
    have hpos : 0 ≤ (1 + (N : ℝ) / R) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith [hind N, mul_nonneg hR0.le hpos]
  have hIcc : ∑ a ∈ Finset.Icc (0 - (N : ℤ)) (0 + (N : ℤ)), mf_prof R a.natAbs ≤ 8 * R := by
    have hsub : Finset.Icc (0 - (N : ℤ)) (0 + (N : ℤ)) ⊆
        (Finset.range (N + 1)).image (fun n : ℕ => (n : ℤ)) ∪
          (Finset.range (N + 1)).image (fun n : ℕ => -(n : ℤ)) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases Int.natAbs_eq a with h | h
      · exact Or.inl ⟨a.natAbs, Finset.mem_range.2 (by omega), h.symm⟩
      · exact Or.inr ⟨a.natAbs, Finset.mem_range.2 (by omega), h.symm⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hprof0 _).trans ?_
    have hu : ∀ s t : Finset ℤ, ∑ a ∈ s ∪ t, mf_prof R a.natAbs ≤
        ∑ a ∈ s, mf_prof R a.natAbs + ∑ a ∈ t, mf_prof R a.natAbs := fun s t => by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hprof0 _)
    refine (hu _ _).trans ?_
    rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat_inj.1 h),
      Finset.sum_image (fun _ _ _ _ h => Int.ofNat_inj.1 (neg_injective h))]
    simp only [Int.natAbs_natCast, Int.natAbs_neg]
    linarith
  have hpt : ∀ i : ℤ × ℤ × ℤ, mf_wt (mf_pt R i) ≤
      mf_prof R i.1.natAbs * mf_prof R i.2.1.natAbs * mf_prof R i.2.2.natAbs := fun i => by
    obtain ⟨h1, h2, h3⟩ := mf_abs_le_len (mf_pt R i)
    have hpos := mf_one_add_len_pos (mf_pt R i)
    have hstep : ∀ a : ℤ, |(a : ℝ) / (R : ℝ)| ≤ mf_len (mf_pt R i) →
        (1 + mf_len (mf_pt R i)) ^ (-(4 / 3 : ℝ)) ≤ mf_prof R a.natAbs := fun a ha => by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      rw [abs_div, Nat.abs_cast] at ha
      rw [Nat.cast_natAbs, Int.cast_abs]
      linarith
    have hsplit : mf_wt (mf_pt R i) = (1 + mf_len (mf_pt R i)) ^ (-(4 / 3 : ℝ)) *
        (1 + mf_len (mf_pt R i)) ^ (-(4 / 3 : ℝ)) *
        (1 + mf_len (mf_pt R i)) ^ (-(4 / 3 : ℝ)) := by
      rw [mf_wt, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
      norm_num
    have hn : 0 ≤ (1 + mf_len (mf_pt R i)) ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg hpos.le _
    rw [hsplit]
    exact mul_le_mul (mul_le_mul (hstep _ h1) (hstep _ h2) hn (hprof0 _)) (hstep _ h3) hn
      (mul_nonneg (hprof0 _) (hprof0 _))
  refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
  have hprod : ∑ i ∈ mf_box N,
      mf_prof R i.1.natAbs * mf_prof R i.2.1.natAbs * mf_prof R i.2.2.natAbs =
      (∑ a ∈ Finset.Icc (0 - (N : ℤ)) (0 + (N : ℤ)), mf_prof R a.natAbs) ^ 3 := by
    rw [mf_box, Finset.sum_product]
    simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hprod]
  calc (∑ a ∈ Finset.Icc (0 - (N : ℤ)) (0 + (N : ℤ)), mf_prof R a.natAbs) ^ 3
      ≤ (8 * (R : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hprof0 _) hIcc 3
    _ = 512 * (R : ℝ) ^ 3 := by ring

private lemma mf_measurableSet_cyl (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S) :
    @MeasurableSet ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi
      {σ : (ℤ × ℤ × ℤ) → Bool | ∀ v : ↥S, σ v.1 = τ v} := by
  have heq : {σ : (ℤ × ℤ × ℤ) → Bool | ∀ v : ↥S, σ v.1 = τ v} =
      ⋂ v : ↥S, (fun σ : (ℤ × ℤ × ℤ) → Bool => σ v.1) ⁻¹' {τ v} := by
    ext σ; simp
  rw [heq]
  exact MeasurableSet.iInter fun v => (measurable_pi_apply v.1) (MeasurableSet.singleton (τ v))

private lemma mf_measurable_cyl_fn (S : Finset (ℤ × ℤ × ℤ)) (F : SpinConfig ↥S → ℝ) :
    @Measurable ((ℤ × ℤ × ℤ) → Bool) ℝ MeasurableSpace.pi inferInstance
      (fun σ => F (fun v : ↥S => σ v.1)) := by
  have h1 : @Measurable ((ℤ × ℤ × ℤ) → Bool) (SpinConfig ↥S) MeasurableSpace.pi inferInstance
      (fun σ (v : ↥S) => σ v.1) :=
    Measurable.of_eval fun (v : ↥S) => measurable_pi_apply v.1
  exact (measurable_of_finite F).comp h1

private lemma mf_integrable_cyl_fn
    (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi μ]
    (S : Finset (ℤ × ℤ × ℤ)) (F : SpinConfig ↥S → ℝ) :
    MeasureTheory.Integrable (fun σ => F (fun v : ↥S => σ v.1)) μ := by
  let B : ℝ := ∑ τ : SpinConfig ↥S, |F τ|
  refine MeasureTheory.Integrable.of_bound (mf_measurable_cyl_fn S F).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun σ => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun τ : SpinConfig ↥S => |F τ|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (fun v : ↥S => σ v.1))

private lemma mf_integral_cyl_fn
    (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi μ]
    (S : Finset (ℤ × ℤ × ℤ)) (F : SpinConfig ↥S → ℝ) :
    ∫ σ, F (fun v : ↥S => σ v.1) ∂μ =
      ∑ τ : SpinConfig ↥S, (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal * F τ := by
  have hdecomp : (fun σ : (ℤ × ℤ × ℤ) → Bool => F (fun v : ↥S => σ v.1)) =
      fun σ => ∑ τ : SpinConfig ↥S,
        Set.indicator {σ' | ∀ v : ↥S, σ' v.1 = τ v} (fun _ => F τ) σ := by
    ext σ
    rw [Finset.sum_eq_single (fun v : ↥S => σ v.1)]
    · rw [Set.indicator_of_mem]; intro v; rfl
    · intro τ _ hne
      rw [Set.indicator_of_notMem]
      intro hmem
      exact hne (funext fun v => (hmem v).symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdecomp, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MeasureTheory.integral_indicator (mf_measurableSet_cyl S τ),
      MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def]
  · intro τ _
    exact (MeasureTheory.integrable_const (F τ)).indicator (mf_measurableSet_cyl S τ)

private lemma mf_tendsto_expect_box
    (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi μ]
    (M : ∀ n : ℕ, FiniteIsingModel ↥(mf_box n))
    (S : Finset (ℤ × ℤ × ℤ))
    (hconv : ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ mf_box n) ∧
      ∀ (τ : SpinConfig ↥S),
        Filter.Tendsto (fun n =>
          if hS : S ⊆ mf_box n then
            ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(mf_box n) =>
                ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
              (M n).prob σ
          else 0)
          Filter.atTop (nhds ((μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal)))
    (F : SpinConfig ↥S → ℝ) :
    Filter.Tendsto (fun n =>
      if hS : S ⊆ mf_box n then
        (M n).expect (fun σ => F (fun v : ↥S => σ ⟨v.1, hS v.2⟩))
      else 0)
      Filter.atTop (nhds (∫ σ, F (fun v : ↥S => σ v.1) ∂μ)) := by
  obtain ⟨n0, hn0, hτ⟩ := hconv
  rw [mf_integral_cyl_fn μ S F]
  have hsum : Filter.Tendsto (fun n =>
      ∑ τ : SpinConfig ↥S,
        (if hS : S ⊆ mf_box n then
          ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(mf_box n) =>
              ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
            (M n).prob σ
        else 0) * F τ)
      Filter.atTop
      (nhds (∑ τ : SpinConfig ↥S, (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal * F τ)) :=
    tendsto_finsetSum _ fun τ _ => (hτ τ).mul_const (F τ)
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop n0] with n hn
  have hS : S ⊆ mf_box n := hn0 n hn
  simp only [dite_eq_left hS, FiniteIsingModel.expect]
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (SpinConfig ↥(mf_box n))))
    (t := (Finset.univ : Finset (SpinConfig ↥S)))
    (g := fun σ (v : ↥S) => σ ⟨v.1, hS v.2⟩)
    (fun _ _ => Finset.mem_univ _)
    (f := fun σ => (M n).prob σ * F (fun v : ↥S => σ ⟨v.1, hS v.2⟩))).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_mul]
  have hfilt : Finset.univ.filter (fun σ : SpinConfig ↥(mf_box n) =>
        (fun v : ↥S => σ ⟨v.1, hS v.2⟩) = τ) =
      Finset.univ.filter (fun σ : SpinConfig ↥(mf_box n) =>
        ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v) := by
    ext σ; simp [funext_iff]
  rw [hfilt]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσ' : (fun v : ↥S => σ ⟨v.1, hS v.2⟩) = τ := funext (Finset.mem_filter.mp hσ).2
  rw [hσ']

private lemma mf_integral_spinVal
    (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi μ]
    (i : ℤ × ℤ × ℤ) :
    ∫ σ, spinVal (σ i) ∂μ = 2 * (μ {σ | σ i = true}).toReal - 1 := by
  have h1 : ∫ σ, spinVal (σ i) ∂μ =
      (μ {σ | σ i = true}).toReal - (μ {σ | σ i = false}).toReal := by
    have heq := mf_integral_cyl_fn μ ({i} : Finset (ℤ × ℤ × ℤ))
      (fun τ => spinVal (τ ⟨i, Finset.mem_singleton_self i⟩))
    have hpt : (fun σ : (ℤ × ℤ × ℤ) → Bool => spinVal (σ i)) =
        (fun σ => spinVal (σ i)) := rfl
    rw [hpt, heq]
    let eB : SpinConfig ↥({i} : Finset (ℤ × ℤ × ℤ)) ≃ Bool :=
      { toFun := fun τ => τ ⟨i, Finset.mem_singleton_self i⟩
        invFun := fun b _ => b
        left_inv := fun τ => funext fun ⟨v, hv⟩ => by
          have : v = i := Finset.mem_singleton.mp hv; subst this; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv eB _ (fun b => (μ {σ | σ i = b}).toReal * spinVal b)]
    · simp only [Fintype.sum_bool, spinVal, ite_true, Bool.false_eq_true, ite_false]; ring
    · intro τ
      refine congrArg (fun s => (μ s).toReal * spinVal (eB τ)) ?_
      ext σ
      constructor
      · intro h; exact h ⟨i, Finset.mem_singleton_self i⟩
      · intro h ⟨v, hv⟩
        have hv' : v = i := Finset.mem_singleton.mp hv
        subst hv'
        exact h
  have hsum : (μ {σ | σ i = true}).toReal + (μ {σ | σ i = false}).toReal = 1 := by
    have hm : @MeasurableSet ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi {σ | σ i = true} :=
      show @MeasurableSet ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi
        ((fun σ : (ℤ × ℤ × ℤ) → Bool => σ i) ⁻¹' {true}) from
        (measurable_pi_apply i) (MeasurableSet.singleton true)
    have hcompl : {σ : (ℤ × ℤ × ℤ) → Bool | σ i = false} = {σ | σ i = true}ᶜ := by
      ext σ; simp
    rw [hcompl]
    have hun := measure_union (μ := μ)
      (Set.disjoint_left.mpr fun _ h1 h2 => h2 h1 :
        Disjoint {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true} {σ | σ i = true}ᶜ) hm.compl
    rw [Set.union_compl_self, measure_univ] at hun
    have hfin1 : μ {σ | σ i = true} ≠ ⊤ := measure_ne_top μ _
    have hfin2 : μ {σ | σ i = true}ᶜ ≠ ⊤ := measure_ne_top μ _
    have htr := congrArg ENNReal.toReal hun
    rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_one] at htr
    exact htr.symm
  linarith

private lemma mf_covSpin_eq_integral
    (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi μ]
    (i j : ℤ × ℤ × ℤ) :
    4 * ((μ {σ | σ i = true ∧ σ j = true}).toReal -
      (μ {σ | σ i = true}).toReal * (μ {σ | σ j = true}).toReal) =
    (∫ σ, spinVal (σ i) * spinVal (σ j) ∂μ) -
      (∫ σ, spinVal (σ i) ∂μ) * (∫ σ, spinVal (σ j) ∂μ) := by
  have hi := mf_integral_spinVal μ i
  have hj := mf_integral_spinVal μ j
  have hpt : ∀ σ : (ℤ × ℤ × ℤ) → Bool,
      spinVal (σ i) * spinVal (σ j) =
        4 * Set.indicator {σ' | σ' i = true ∧ σ' j = true} (fun _ => (1 : ℝ)) σ -
        2 * Set.indicator {σ' | σ' i = true} (fun _ => (1 : ℝ)) σ -
        2 * Set.indicator {σ' | σ' j = true} (fun _ => (1 : ℝ)) σ + 1 := by
    intro σ
    cases h1 : σ i <;> cases h2 : σ j <;>
      simp [spinVal, Set.indicator, h1, h2] <;> norm_num
  have hm1 : @MeasurableSet ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi {σ | σ i = true} :=
    show @MeasurableSet ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi
      ((fun σ : (ℤ × ℤ × ℤ) → Bool => σ i) ⁻¹' {true}) from
      (measurable_pi_apply i) (MeasurableSet.singleton true)
  have hm2 : @MeasurableSet ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi {σ | σ j = true} :=
    show @MeasurableSet ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi
      ((fun σ : (ℤ × ℤ × ℤ) → Bool => σ j) ⁻¹' {true}) from
      (measurable_pi_apply j) (MeasurableSet.singleton true)
  have hm12 : @MeasurableSet ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi
      {σ | σ i = true ∧ σ j = true} := hm1.inter hm2
  have hI1 : MeasureTheory.Integrable
      (Set.indicator {σ' : (ℤ × ℤ × ℤ) → Bool | σ' i = true} (fun _ => (1 : ℝ))) μ :=
    (MeasureTheory.integrable_const 1).indicator hm1
  have hI2 : MeasureTheory.Integrable
      (Set.indicator {σ' : (ℤ × ℤ × ℤ) → Bool | σ' j = true} (fun _ => (1 : ℝ))) μ :=
    (MeasureTheory.integrable_const 1).indicator hm2
  have hI12 : MeasureTheory.Integrable
      (Set.indicator {σ' : (ℤ × ℤ × ℤ) → Bool | σ' i = true ∧ σ' j = true} (fun _ => (1 : ℝ))) μ :=
    (MeasureTheory.integrable_const 1).indicator hm12
  have hprod : ∫ σ, spinVal (σ i) * spinVal (σ j) ∂μ =
      4 * (μ {σ | σ i = true ∧ σ j = true}).toReal -
      2 * (μ {σ | σ i = true}).toReal -
      2 * (μ {σ | σ j = true}).toReal + 1 := by
    have hfun : (fun σ : (ℤ × ℤ × ℤ) → Bool => spinVal (σ i) * spinVal (σ j)) =
        fun σ =>
          ((4 * Set.indicator {σ' | σ' i = true ∧ σ' j = true} (fun _ => (1 : ℝ)) σ -
            2 * Set.indicator {σ' | σ' i = true} (fun _ => (1 : ℝ)) σ) -
            2 * Set.indicator {σ' | σ' j = true} (fun _ => (1 : ℝ)) σ) + 1 := funext hpt
    rw [hfun]
    have hsub1 : MeasureTheory.Integrable
        (fun σ => 4 * Set.indicator {σ' | σ' i = true ∧ σ' j = true} (fun _ => (1 : ℝ)) σ -
          2 * Set.indicator {σ' | σ' i = true} (fun _ => (1 : ℝ)) σ) μ :=
      (hI12.const_mul 4).sub (hI1.const_mul 2)
    have hsub2 : MeasureTheory.Integrable
        (fun σ => (4 * Set.indicator {σ' | σ' i = true ∧ σ' j = true} (fun _ => (1 : ℝ)) σ -
          2 * Set.indicator {σ' | σ' i = true} (fun _ => (1 : ℝ)) σ) -
          2 * Set.indicator {σ' | σ' j = true} (fun _ => (1 : ℝ)) σ) μ :=
      hsub1.sub (hI2.const_mul 2)
    rw [MeasureTheory.integral_add hsub2 (MeasureTheory.integrable_const 1),
      MeasureTheory.integral_sub hsub1 (hI2.const_mul 2),
      MeasureTheory.integral_sub (hI12.const_mul 4) (hI1.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
      MeasureTheory.integral_indicator hm12, MeasureTheory.integral_indicator hm1,
      MeasureTheory.integral_indicator hm2]
    simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      measure_univ, ENNReal.toReal_one]
  rw [hprod, hi, hj]
  ring

private lemma mf_covSpin_bound_of_exhaust
    (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi μ]
    (M : ∀ n : ℕ, FiniteIsingModel ↥(mf_box n))
    (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (hconv : ∀ S : Finset (ℤ × ℤ × ℤ), ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ mf_box n) ∧
      ∀ (τ : SpinConfig ↥S),
        Filter.Tendsto (fun n =>
          if hS : S ⊆ mf_box n then
            ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(mf_box n) =>
                ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
              (M n).prob σ
          else 0)
          Filter.atTop (nhds ((μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal)))
    (hcov : ∀ (n : ℕ) (u v : ↥(mf_box n)),
      0 ≤ (M n).cov (fun σ => spinVal (σ u)) (fun σ => spinVal (σ v)) ∧
      (M n).cov (fun σ => spinVal (σ u)) (fun σ => spinVal (σ v)) ≤ G_c (u.1 - v.1))
    (i j : ℤ × ℤ × ℤ) :
    0 ≤ 4 * ((μ {σ | σ i = true ∧ σ j = true}).toReal -
          (μ {σ | σ i = true}).toReal * (μ {σ | σ j = true}).toReal) ∧
    4 * ((μ {σ | σ i = true ∧ σ j = true}).toReal -
          (μ {σ | σ i = true}).toReal * (μ {σ | σ j = true}).toReal) ≤ G_c (i - j) := by
  rw [mf_covSpin_eq_integral μ i j]
  let S : Finset (ℤ × ℤ × ℤ) := {i, j}
  have hiS : i ∈ S := Finset.mem_insert_self i {j}
  have hjS : j ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  obtain ⟨n0, hn0, hτ⟩ := hconv S
  have ht_ij := mf_tendsto_expect_box μ M S ⟨n0, hn0, hτ⟩
    (fun τ => spinVal (τ ⟨i, hiS⟩) * spinVal (τ ⟨j, hjS⟩))
  have ht_i := mf_tendsto_expect_box μ M S ⟨n0, hn0, hτ⟩ (fun τ => spinVal (τ ⟨i, hiS⟩))
  have ht_j := mf_tendsto_expect_box μ M S ⟨n0, hn0, hτ⟩ (fun τ => spinVal (τ ⟨j, hjS⟩))
  have ht_cov := ht_ij.sub (ht_i.mul ht_j)
  constructor
  · refine ge_of_tendsto ht_cov ?_
    filter_upwards [Filter.eventually_ge_atTop n0] with n hn
    have hS : S ⊆ mf_box n := hn0 n hn
    simp only [dite_eq_left hS]
    exact (hcov n ⟨i, hS hiS⟩ ⟨j, hS hjS⟩).1
  · refine le_of_tendsto ht_cov ?_
    filter_upwards [Filter.eventually_ge_atTop n0] with n hn
    have hS : S ⊆ mf_box n := hn0 n hn
    simp only [dite_eq_left hS]
    exact (hcov n ⟨i, hS hiS⟩ ⟨j, hS hjS⟩).2

private lemma mf_box_logLaplace_le
    (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi μ]
    (_β h : ℝ) (_hβ : 0 ≤ _β)
    (freeWith : ∀ (n : ℕ), (↥(mf_box n) → ℝ) → FiniteIsingModel ↥(mf_box n))
    (hfree_eq : ∀ (n : ℕ) (h_ext : ↥(mf_box n) → ℝ) (c : ↥(mf_box n) → ℝ) (t : ℝ),
      tiltedFiniteIsing (freeWith n h_ext) c t = freeWith n (fun u => h_ext u + t * c u))
    (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (hGc_nn : ∀ v, 0 ≤ G_c v) (hGc_symm : ∀ v, G_c (-v) = G_c v)
    (hcov_all : ∀ (n : ℕ) (h_ext : ↥(mf_box n) → ℝ) (u v : ↥(mf_box n)),
      (freeWith n h_ext).cov (fun σ => spinVal (σ u)) (fun σ => spinVal (σ v)) ≤ G_c (u.1 - v.1))
    (hconv : ∀ S : Finset (ℤ × ℤ × ℤ), ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ mf_box n) ∧
      ∀ (τ : SpinConfig ↥S),
        Filter.Tendsto (fun n =>
          if hS : S ⊆ mf_box n then
            ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(mf_box n) =>
                ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
              (freeWith n (fun _ => h)).prob σ
          else 0)
          Filter.atTop (nhds ((μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal)))
    (R L : ℕ) (S_val a : ℝ) (hS_pos : 0 < S_val) (f : (ℝ × ℝ × ℝ) → ℝ) :
    let Q := mf_box (L * R)
    let X : ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun σ =>
      S_val⁻¹ * ∑ i ∈ Q, f (mf_pt R i) * spinVal (σ i)
    Real.log (∫ σ, Real.exp (a * X σ - ∫ τ, a * X τ ∂μ) ∂μ) ≤
      (a ^ 2 / (2 * S_val ^ 2)) *
        ∑ i ∈ Q, ∑ j ∈ Q, |f (mf_pt R i)| * |f (mf_pt R j)| * G_c (i - j) := by
  intro Q X
  let M : ∀ n : ℕ, FiniteIsingModel ↥(mf_box n) := fun n => freeWith n (fun _ => h)
  let F_val : SpinConfig ↥Q → ℝ := fun τ =>
    a * (S_val⁻¹ * ∑ i : ↥Q, f (mf_pt R i.1) * spinVal (τ i))
  have hX_cyl : ∀ σ : (ℤ × ℤ × ℤ) → Bool, a * X σ = F_val (fun v : ↥Q => σ v.1) := fun σ => by
    simp only [X, F_val]
    congr 2
    exact (Finset.sum_coe_sort Q (fun i => f (mf_pt R i) * spinVal (σ i))).symm
  have hX_int : ∫ τ, a * X τ ∂μ = ∫ τ, F_val (fun v : ↥Q => τ v.1) ∂μ := by
    simp_rw [hX_cyl]
  obtain ⟨n0, hn0, hτ⟩ := hconv Q
  have hN0 : ∀ n ≥ max n0 (L * R), Q ⊆ mf_box n := fun n hn => hn0 n (le_trans (le_max_left _ _) hn)
  have ht_mean := mf_tendsto_expect_box μ M Q ⟨n0, hn0, hτ⟩ F_val
  have ht_exp := mf_tendsto_expect_box μ M Q ⟨n0, hn0, hτ⟩ (fun τ => Real.exp (F_val τ))
  have h_mean_pos : 0 < ∫ σ, Real.exp (F_val (fun v : ↥Q => σ v.1)) ∂μ := by
    let B : ℝ := ∑ τ : SpinConfig ↥Q, |F_val τ|
    have hlb : ∀ σ : (ℤ × ℤ × ℤ) → Bool,
        Real.exp (-B) ≤ Real.exp (F_val (fun v : ↥Q => σ v.1)) := fun σ => by
      refine Real.exp_le_exp.mpr ?_
      have habs : |F_val (fun v : ↥Q => σ v.1)| ≤ B :=
        Finset.single_le_sum (f := fun τ : SpinConfig ↥Q => |F_val τ|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      linarith [(abs_le.mp habs).1]
    have hint_const : MeasureTheory.Integrable (fun _ : (ℤ × ℤ × ℤ) → Bool => Real.exp (-B)) μ :=
      MeasureTheory.integrable_const _
    have hint_exp : MeasureTheory.Integrable
        (fun σ => Real.exp (F_val (fun v : ↥Q => σ v.1))) μ :=
      mf_integrable_cyl_fn μ Q (fun τ => Real.exp (F_val τ))
    have hle := MeasureTheory.integral_mono hint_const hint_exp hlb
    simp only [MeasureTheory.integral_const, smul_eq_mul, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_mul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hcent_eq : ∫ σ, Real.exp (a * X σ - ∫ τ, a * X τ ∂μ) ∂μ =
      Real.exp (-(∫ τ, F_val (fun v : ↥Q => τ v.1) ∂μ)) *
        ∫ σ, Real.exp (F_val (fun v : ↥Q => σ v.1)) ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext σ
    rw [hX_cyl, hX_int, sub_eq_add_neg, add_comm, Real.exp_add]
  have ht_cent : Filter.Tendsto (fun n =>
      Real.exp (-(if hS : Q ⊆ mf_box n then
          (M n).expect (fun σ => F_val (fun v : ↥Q => σ ⟨v.1, hS v.2⟩)) else 0)) *
        (if hS : Q ⊆ mf_box n then
          (M n).expect (fun σ => Real.exp (F_val (fun v : ↥Q => σ ⟨v.1, hS v.2⟩))) else 0))
      Filter.atTop (nhds (∫ σ, Real.exp (a * X σ - ∫ τ, a * X τ ∂μ) ∂μ)) := by
    rw [hcent_eq]
    exact (Real.continuous_exp.tendsto _ |>.comp ht_mean.neg).mul ht_exp
  have hcent_pos : 0 < ∫ σ, Real.exp (a * X σ - ∫ τ, a * X τ ∂μ) ∂μ := by
    rw [hcent_eq]; exact mul_pos (Real.exp_pos _) h_mean_pos
  have ht_log : Filter.Tendsto (fun n => Real.log (
      Real.exp (-(if hS : Q ⊆ mf_box n then
          (M n).expect (fun σ => F_val (fun v : ↥Q => σ ⟨v.1, hS v.2⟩)) else 0)) *
        (if hS : Q ⊆ mf_box n then
          (M n).expect (fun σ => Real.exp (F_val (fun v : ↥Q => σ ⟨v.1, hS v.2⟩))) else 0)))
      Filter.atTop (nhds (Real.log (∫ σ, Real.exp (a * X σ - ∫ τ, a * X τ ∂μ) ∂μ))) :=
    (Real.continuousAt_log hcent_pos.ne').tendsto.comp ht_cent
  refine le_of_tendsto ht_log ?_
  filter_upwards [Filter.eventually_ge_atTop (max n0 (L * R))] with n hn
  have hS : Q ⊆ mf_box n := hN0 n hn
  simp only [dite_eq_left hS]
  let c : ↥(mf_box n) → ℝ := fun u =>
    if u.1 ∈ Q then a * S_val⁻¹ * f (mf_pt R u.1) else 0
  let K : ↥(mf_box n) → ↥(mf_box n) → ℝ := fun u v => G_c (u.1 - v.1)
  have hK_symm : ∀ u v, K u v = K v u := fun u v => by
    simp only [K]; rw [← hGc_symm, neg_sub]
  have hK_dom : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u v : ↥(mf_box n),
      (tiltedFiniteIsing (M n) c t).cov (fun σ => spinVal (σ u)) (fun σ => spinVal (σ v)) ≤
        K u v := fun t _ u v => by
    change (tiltedFiniteIsing (freeWith n (fun _ => h)) c t).cov _ _ ≤ G_c (u.1 - v.1)
    rw [hfree_eq]
    exact hcov_all n _ u v
  let C_cov : ℝ := ∑ u : ↥(mf_box n), ∑ v : ↥(mf_box n), K u v
  have hK_row : ∀ u : ↥(mf_box n), ∑ v : ↥(mf_box n), K u v ≤ C_cov := fun u =>
    Finset.single_le_sum (f := fun u' : ↥(mf_box n) => ∑ v : ↥(mf_box n), K u' v)
      (fun u' _ => Finset.sum_nonneg fun v' _ => hGc_nn _) (Finset.mem_univ u)
  have hll := (finite_ising_tilt_log_laplace_kernel_and_schur_proof (M n) c K C_cov
    hK_symm hK_dom hK_row).1
  have hF_eq : ∀ σ : SpinConfig ↥(mf_box n),
      F_val (fun v : ↥Q => σ ⟨v.1, hS v.2⟩) = ∑ u : ↥(mf_box n), c u * spinVal (σ u) := by
    intro σ
    simp only [F_val, c]
    rw [Finset.mul_sum, Finset.mul_sum]
    have hrhs : ∑ u : ↥(mf_box n), (if u.1 ∈ Q then a * S_val⁻¹ * f (mf_pt R u.1) else 0) *
        spinVal (σ u) =
        ∑ u ∈ Finset.univ.filter (fun u : ↥(mf_box n) => u.1 ∈ Q),
          a * S_val⁻¹ * f (mf_pt R u.1) * spinVal (σ u) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    rw [hrhs]
    refine Finset.sum_bij (fun (i : ↥Q) _ => ⟨i.1, hS i.2⟩)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun i₁ _ i₂ _ h => Subtype.ext (congrArg (Subtype.val : ↥(mf_box n) → _) h))
      (fun u hu => ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun i _ => by ring)
  have hSf_eq : ∀ σ : SpinConfig ↥(mf_box n),
      ∑ u : ↥(mf_box n), c u * (spinVal (σ u) - (M n).expect (fun τ => spinVal (τ u))) =
        F_val (fun v : ↥Q => σ ⟨v.1, hS v.2⟩) -
          (M n).expect (fun τ => F_val (fun v : ↥Q => τ ⟨v.1, hS v.2⟩)) := by
    intro σ
    rw [hF_eq σ]
    simp_rw [hF_eq]
    unfold FiniteIsingModel.expect
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun τ _ => by ring
  have hexp_eq :
      Real.exp (-((M n).expect (fun σ => F_val (fun v : ↥Q => σ ⟨v.1, hS v.2⟩)))) *
        (M n).expect (fun σ => Real.exp (F_val (fun v : ↥Q => σ ⟨v.1, hS v.2⟩))) =
      (M n).expect (fun σ => Real.exp
        (∑ u : ↥(mf_box n), c u * (spinVal (σ u) - (M n).expect (fun τ => spinVal (τ u))))) := by
    have hpt : ∀ σ : SpinConfig ↥(mf_box n),
        Real.exp (-((M n).expect (fun τ => F_val (fun v : ↥Q => τ ⟨v.1, hS v.2⟩)))) *
          Real.exp (F_val (fun v : ↥Q => σ ⟨v.1, hS v.2⟩)) =
        Real.exp (∑ u : ↥(mf_box n), c u * (spinVal (σ u) - (M n).expect (fun τ => spinVal (τ u)))) := by
      intro σ
      rw [hSf_eq σ, sub_eq_add_neg, add_comm, Real.exp_add]
    unfold FiniteIsingModel.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 := hpt σ
    unfold FiniteIsingModel.expect at h1
    dsimp only
    rw [← h1]
    ring
  rw [hexp_eq]
  refine hll.trans (le_of_eq ?_)
  have hrhs_eq :
      ∑ u : ↥(mf_box n), ∑ v : ↥(mf_box n), |c u| * |c v| * K u v =
        (a ^ 2 / S_val ^ 2) *
          ∑ i ∈ Q, ∑ j ∈ Q, |f (mf_pt R i)| * |f (mf_pt R j)| * G_c (i - j) := by
    have hinner : ∀ u : ↥(mf_box n),
        ∑ v : ↥(mf_box n), |c u| * |c v| * K u v =
          if u.1 ∈ Q then
            (|a| * S_val⁻¹) ^ 2 *
              ∑ j ∈ Q, |f (mf_pt R u.1)| * |f (mf_pt R j)| * G_c (u.1 - j)
          else 0 := by
      intro u
      by_cases hu : u.1 ∈ Q
      · rw [ite_eq_left hu]
        have hstep : ∑ v : ↥(mf_box n), |c u| * |c v| * K u v =
            ∑ v ∈ Finset.univ.filter (fun v : ↥(mf_box n) => v.1 ∈ Q),
              |a * S_val⁻¹ * f (mf_pt R u.1)| * |a * S_val⁻¹ * f (mf_pt R v.1)| *
                G_c (u.1 - v.1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [c, K, ite_eq_left hu]
          split_ifs <;> simp
        rw [hstep, Finset.mul_sum]
        refine Finset.sum_bij (fun v _ => v.1)
          (fun v hv => (Finset.mem_filter.mp hv).2)
          (fun v₁ _ v₂ _ h => Subtype.ext h)
          (fun j hj => ⟨⟨j, hS hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
          (fun v _ => ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
        ring
      · rw [ite_eq_right hu]
        refine Finset.sum_eq_zero fun v _ => ?_
        simp [c, ite_eq_right hu]
    simp_rw [hinner]
    rw [← Finset.sum_filter]
    have hbij : ∑ u ∈ Finset.univ.filter (fun u : ↥(mf_box n) => u.1 ∈ Q),
        (|a| * S_val⁻¹) ^ 2 *
          ∑ j ∈ Q, |f (mf_pt R u.1)| * |f (mf_pt R j)| * G_c (u.1 - j) =
        (|a| * S_val⁻¹) ^ 2 *
          ∑ i ∈ Q, ∑ j ∈ Q, |f (mf_pt R i)| * |f (mf_pt R j)| * G_c (i - j) := by
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun u _ => u.1)
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun u₁ _ u₂ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, hS hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have ha2 : (|a| * S_val⁻¹) ^ 2 = a ^ 2 / S_val ^ 2 := by
      rw [mul_pow, sq_abs, inv_pow, div_eq_mul_inv]
    rw [ha2]
  rw [hrhs_eq]
  ring

private lemma mf_sq_le_two_exp (x : ℝ) : x ^ 2 ≤ 2 * (Real.exp x + Real.exp (-x)) := by
  have h2 : x ^ 2 / 2 ≤ Real.exp |x| := by
    have := Real.sum_le_exp_of_nonneg (x := |x|) (abs_nonneg x) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      zero_add] at this
    norm_num at this
    linarith [abs_nonneg x]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h2
    linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx] at h2
    linarith [Real.exp_pos x]

private lemma mf_integrable_prod_of_exp
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    (f g : (ℝ × ℝ × ℝ) → ℝ)
    (hf : ∀ a : ℝ, MeasureTheory.Integrable
      (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * ω f)) P)
    (hg : ∀ a : ℝ, MeasureTheory.Integrable
      (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * ω g)) P) :
    MeasureTheory.Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f * ω g) P := by
  have hm : AEStronglyMeasurable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f * ω g) P :=
    ((measurable_pi_apply f).mul (measurable_pi_apply g)).aestronglyMeasurable
  have hdom : MeasureTheory.Integrable
      (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ =>
        Real.exp (1 * ω f) + Real.exp ((-1) * ω f) +
          (Real.exp (1 * ω g) + Real.exp ((-1) * ω g))) P :=
    ((hf 1).add (hf (-1))).add ((hg 1).add (hg (-1)))
  refine hdom.mono' hm (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  simp only [one_mul, neg_mul]
  have h1 := mf_sq_le_two_exp (ω f)
  have h2 := mf_sq_le_two_exp (ω g)
  have h3 : |ω f * ω g| ≤ ((ω f) ^ 2 + (ω g) ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (ω f + ω g), sq_nonneg (ω f - ω g)]
  linarith

private lemma mf_ae_linear_of_joint_moments
    {reg : Regime} {seq : RegimeSequence reg}
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    (IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop)
    (hIsTest_lin : ∀ (a b : ℝ) (g1 g2 : (ℝ × ℝ × ℝ) → ℝ),
      IsTest g1 → IsTest g2 → IsTest (fun x => a * g1 x + b * g2 x))
    (hIsTest_cs : ∀ g, IsTest g → HasCompactSupport g)
    (hJmom : ∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
      Filter.Tendsto
        (fun k => ∫ σ, ∏ l : Fin d,
          ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, g l (mf_pt (seq.R k) i) * spinVal (σ i)) ∂(μ k))
        Filter.atTop (nhds (∫ ω, ∏ l : Fin d, ω (g l) ∂P)))
    (hexp : ∀ f, IsTest f → ∀ a : ℝ, MeasureTheory.Integrable
      (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * ω f)) P)
    (a b : ℝ) (g1 g2 : (ℝ × ℝ × ℝ) → ℝ) (hg1 : IsTest g1) (hg2 : IsTest g2) :
    (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * g1 x + b * g2 x)) =ᵐ[P]
      (fun ω => a * ω g1 + b * ω g2) := by
  let g0 : (ℝ × ℝ × ℝ) → ℝ := fun x => a * g1 x + b * g2 x
  have hg0 : IsTest g0 := hIsTest_lin a b g1 g2 hg1 hg2
  let gs : Fin 3 → (ℝ × ℝ × ℝ) → ℝ := ![g0, g1, g2]
  let cs : Fin 3 → ℝ := ![1, -a, -b]
  have hgs : ∀ l : Fin 3, IsTest (gs l) := fun l => by fin_cases l <;> assumption
  have hfin_supp : ∀ (k : ℕ) (g : (ℝ × ℝ × ℝ) → ℝ), HasCompactSupport g →
      ∀ σ : (ℤ × ℤ × ℤ) → Bool,
        (Function.support fun i : ℤ × ℤ × ℤ => g (mf_pt (seq.R k) i) * spinVal (σ i)).Finite := by
    intro k g hcs σ
    obtain ⟨B, hB⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
    let N : ℕ := Nat.ceil (max B 0 * (seq.R k : ℝ)) + 1
    refine (mf_box N).finite_toSet.subset fun i hi => ?_
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hi
    have hmem : mf_pt (seq.R k) i ∈ tsupport g := subset_tsupport g hi.1
    have hball := hB hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hRpos : (0 : ℝ) < seq.R k := by exact_mod_cast lt_of_lt_of_le (by norm_num) (seq.R_ge_three k)
    have hnorm : max |(i.1 : ℝ) / seq.R k| (max |(i.2.1 : ℝ) / seq.R k| |(i.2.2 : ℝ) / seq.R k|) ≤
        max B 0 := le_trans hball (le_max_left B 0)
    have hcoord : ∀ z : ℤ, |(z : ℝ) / seq.R k| ≤ max B 0 → |z| ≤ (N : ℤ) := fun z hz => by
      rw [abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos] at hz
      have h1 : ((|z| : ℤ) : ℝ) ≤ (N : ℝ) := by
        rw [Int.cast_abs]
        have hceil := Nat.le_ceil (max B 0 * (seq.R k : ℝ))
        have : (N : ℝ) = (Nat.ceil (max B 0 * (seq.R k : ℝ)) : ℝ) + 1 := by simp only [N]; push_cast; rfl
        linarith
      exact_mod_cast h1
    have h1 := hcoord i.1 (le_trans (le_max_left _ _) hnorm)
    have h2 := hcoord i.2.1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnorm))
    have h3 := hcoord i.2.2 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnorm))
    simp only [mf_box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, zero_sub, zero_add]
    exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩
  have hsmear_zero : ∀ (k : ℕ) (σ : (ℤ × ℤ × ℤ) → Bool),
      ∑ u : Fin 3, cs u *
        ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs u (mf_pt (seq.R k) i) * spinVal (σ i)) = 0 := by
    intro k σ
    simp only [Fin.sum_univ_three, cs, gs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul, neg_mul]
    have hfg1 := hfin_supp k g1 (hIsTest_cs g1 hg1) σ
    have hfg2 := hfin_supp k g2 (hIsTest_cs g2 hg2) σ
    have h1 : (fun i : ℤ × ℤ × ℤ => g0 (mf_pt (seq.R k) i) * spinVal (σ i)) =
        fun i => a * (g1 (mf_pt (seq.R k) i) * spinVal (σ i)) +
          b * (g2 (mf_pt (seq.R k) i) * spinVal (σ i)) := funext fun i => by simp only [g0]; ring
    rw [h1, finsum_add_distrib (hfg1.subset fun i hi => by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hi ⊢; exact hi.2)
      (hfg2.subset fun i hi => by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hi ⊢; exact hi.2),
      ← mul_finsum, ← mul_finsum]
    ring
  have hlim_pair : ∀ u v : Fin 3,
      Filter.Tendsto
        (fun k => ∫ σ,
          ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs u (mf_pt (seq.R k) i) * spinVal (σ i)) *
          ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs v (mf_pt (seq.R k) i) * spinVal (σ i)) ∂(μ k))
        Filter.atTop (nhds (∫ ω, ω (gs u) * ω (gs v) ∂P)) := by
    intro u v
    have h2 := hJmom 2 ![gs u, gs v] (fun l => by fin_cases l <;> exact hgs _)
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using h2
  have hsum_tendsto : Filter.Tendsto
      (fun k => ∑ u : Fin 3, ∑ v : Fin 3, cs u * cs v *
        ∫ σ,
          ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs u (mf_pt (seq.R k) i) * spinVal (σ i)) *
          ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs v (mf_pt (seq.R k) i) * spinVal (σ i)) ∂(μ k))
      Filter.atTop
      (nhds (∑ u : Fin 3, ∑ v : Fin 3, cs u * cs v * ∫ ω, ω (gs u) * ω (gs v) ∂P)) :=
    tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
      (hlim_pair u v).const_mul (cs u * cs v)
  have hsmear_int : ∀ (k : ℕ) (u v : Fin 3), MeasureTheory.Integrable
      (fun σ : (ℤ × ℤ × ℤ) → Bool =>
        ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs u (mf_pt (seq.R k) i) * spinVal (σ i)) *
        ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs v (mf_pt (seq.R k) i) * spinVal (σ i))) (μ k) := by
    intro k u v
    have hcyl : ∀ w : Fin 3, ∃ (S : Finset (ℤ × ℤ × ℤ)) (F : SpinConfig ↥S → ℝ),
        ∀ σ : (ℤ × ℤ × ℤ) → Bool,
          (seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs w (mf_pt (seq.R k) i) * spinVal (σ i) =
            F (fun x : ↥S => σ x.1) := by
      intro w
      obtain ⟨B, hB⟩ := (hIsTest_cs (gs w) (hgs w)).isCompact.isBounded.subset_closedBall
        (0 : ℝ × ℝ × ℝ)
      let N : ℕ := Nat.ceil (max B 0 * (seq.R k : ℝ)) + 1
      refine ⟨mf_box N, fun τ => (seq.S k)⁻¹ * ∑ x : ↥(mf_box N),
        gs w (mf_pt (seq.R k) x.1) * spinVal (τ x), fun σ => ?_⟩
      congr 1
      rw [finsum_eq_sum_of_support_subset _ (s := mf_box N)]
      · exact (Finset.sum_coe_sort (mf_box N) _).symm
      · intro i hi
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hi
        have hball := hB (subset_tsupport (gs w) hi.1)
        rw [Metric.mem_closedBall, dist_zero_right] at hball
        have hRpos : (0 : ℝ) < seq.R k := by
          exact_mod_cast lt_of_lt_of_le (by norm_num) (seq.R_ge_three k)
        have hnorm : max |(i.1 : ℝ) / seq.R k| (max |(i.2.1 : ℝ) / seq.R k| |(i.2.2 : ℝ) / seq.R k|) ≤
            max B 0 := le_trans hball (le_max_left B 0)
        have hcoord : ∀ z : ℤ, |(z : ℝ) / seq.R k| ≤ max B 0 → |z| ≤ (N : ℤ) := fun z hz => by
          rw [abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos] at hz
          have h1 : ((|z| : ℤ) : ℝ) ≤ (N : ℝ) := by
            rw [Int.cast_abs]
            have hceil := Nat.le_ceil (max B 0 * (seq.R k : ℝ))
            have : (N : ℝ) = (Nat.ceil (max B 0 * (seq.R k : ℝ)) : ℝ) + 1 := by simp only [N]; push_cast; rfl
            linarith
          exact_mod_cast h1
        have h1 := hcoord i.1 (le_trans (le_max_left _ _) hnorm)
        have h2 := hcoord i.2.1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnorm))
        have h3 := hcoord i.2.2 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnorm))
        simp only [mf_box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, zero_sub, zero_add]
        exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩
    obtain ⟨Su, Fu, hFu⟩ := hcyl u
    obtain ⟨Sv, Fv, hFv⟩ := hcyl v
    have hfun : (fun σ : (ℤ × ℤ × ℤ) → Bool =>
        ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs u (mf_pt (seq.R k) i) * spinVal (σ i)) *
        ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs v (mf_pt (seq.R k) i) * spinVal (σ i))) =
        fun σ =>
          Fu (fun x : ↥Su => (fun y : ↥(Su ∪ Sv) => σ y.1) ⟨x.1, Finset.mem_union_left Sv x.2⟩) *
          Fv (fun x : ↥Sv => (fun y : ↥(Su ∪ Sv) => σ y.1) ⟨x.1, Finset.mem_union_right Su x.2⟩) :=
      funext fun σ => by rw [hFu σ, hFv σ]
    rw [hfun]
    exact mf_integrable_cyl_fn (μ k) (Su ∪ Sv)
      (fun τ => Fu (fun x : ↥Su => τ ⟨x.1, Finset.mem_union_left Sv x.2⟩) *
        Fv (fun x : ↥Sv => τ ⟨x.1, Finset.mem_union_right Su x.2⟩))
  have hzero_k : ∀ k : ℕ,
      ∑ u : Fin 3, ∑ v : Fin 3, cs u * cs v *
        ∫ σ,
          ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs u (mf_pt (seq.R k) i) * spinVal (σ i)) *
          ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs v (mf_pt (seq.R k) i) * spinVal (σ i)) ∂(μ k) = 0 := by
    intro k
    have h1 : ∑ u : Fin 3, ∑ v : Fin 3, cs u * cs v *
        ∫ σ,
          ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs u (mf_pt (seq.R k) i) * spinVal (σ i)) *
          ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs v (mf_pt (seq.R k) i) * spinVal (σ i)) ∂(μ k) =
        ∫ σ, (∑ u : Fin 3, cs u *
          ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs u (mf_pt (seq.R k) i) * spinVal (σ i))) ^ 2 ∂(μ k) := by
      have hexp_sq : ∀ σ : (ℤ × ℤ × ℤ) → Bool,
          (∑ u : Fin 3, cs u *
            ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs u (mf_pt (seq.R k) i) * spinVal (σ i))) ^ 2 =
          ∑ u : Fin 3, ∑ v : Fin 3, cs u * cs v *
            (((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs u (mf_pt (seq.R k) i) * spinVal (σ i)) *
             ((seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, gs v (mf_pt (seq.R k) i) * spinVal (σ i))) := by
        intro σ; rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      simp_rw [hexp_sq]
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [MeasureTheory.integral_finsetSum]
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [MeasureTheory.integral_const_mul]
        · intro v _; exact (hsmear_int k u v).const_mul _
      · intro u _
        exact MeasureTheory.integrable_finsetSum _ fun v _ => (hsmear_int k u v).const_mul _
    rw [h1]
    simp_rw [hsmear_zero k, zero_pow two_ne_zero, MeasureTheory.integral_zero]
  have hlim_zero : ∑ u : Fin 3, ∑ v : Fin 3, cs u * cs v * ∫ ω, ω (gs u) * ω (gs v) ∂P = 0 :=
    tendsto_nhds_unique hsum_tendsto (by simp_rw [hzero_k]; exact tendsto_const_nhds)
  have hP_int : ∀ u v : Fin 3,
      MeasureTheory.Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (gs u) * ω (gs v)) P :=
    fun u v => mf_integrable_prod_of_exp P (gs u) (gs v) (hexp _ (hgs u)) (hexp _ (hgs v))
  have hsq_fun : (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => (ω g0 - (a * ω g1 + b * ω g2)) ^ 2) =
      fun ω => ∑ u : Fin 3, ∑ v : Fin 3, cs u * cs v * (ω (gs u) * ω (gs v)) := funext fun ω => by
    simp only [Fin.sum_univ_three, cs, gs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hsq_eq : ∫ ω, (ω g0 - (a * ω g1 + b * ω g2)) ^ 2 ∂P =
      ∑ u : Fin 3, ∑ v : Fin 3, cs u * cs v * ∫ ω, ω (gs u) * ω (gs v) ∂P := by
    rw [hsq_fun, MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [MeasureTheory.integral_const_mul]
      · intro v _; exact (hP_int u v).const_mul _
    · intro u _
      exact MeasureTheory.integrable_finsetSum _ fun v _ => (hP_int u v).const_mul _
  have hsq_int : MeasureTheory.Integrable
      (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => (ω g0 - (a * ω g1 + b * ω g2)) ^ 2) P := by
    rw [hsq_fun]
    exact MeasureTheory.integrable_finsetSum _ fun u _ =>
      MeasureTheory.integrable_finsetSum _ fun v _ => (hP_int u v).const_mul _
  have hsq_zero : ∫ ω, (ω g0 - (a * ω g1 + b * ω g2)) ^ 2 ∂P = 0 := hsq_eq.trans hlim_zero
  have hae : (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => (ω g0 - (a * ω g1 + b * ω g2)) ^ 2) =ᵐ[P] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => sq_nonneg _) hsq_int).mp hsq_zero
  filter_upwards [hae] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

private lemma mf_finsum_eq_tsum_of_compact
    (R : ℕ) (hR : 1 ≤ R) (g : (ℝ × ℝ × ℝ) → ℝ) (hcs : HasCompactSupport g)
    (σ : (ℤ × ℤ × ℤ) → Bool) :
    (∑ᶠ i : ℤ × ℤ × ℤ, g (mf_pt R i) * spinVal (σ i)) =
      ∑' i : ℤ × ℤ × ℤ, g (mf_pt R i) * spinVal (σ i) := by
  obtain ⟨B, hB⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
  let N : ℕ := Nat.ceil (max B 0 * (R : ℝ)) + 1
  have hfin : (Function.support fun i : ℤ × ℤ × ℤ => g (mf_pt R i) * spinVal (σ i)).Finite := by
    refine (mf_box N).finite_toSet.subset fun i hi => ?_
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hi
    have hball := hB (subset_tsupport g hi.1)
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
    have hnorm : max |(i.1 : ℝ) / R| (max |(i.2.1 : ℝ) / R| |(i.2.2 : ℝ) / R|) ≤ max B 0 :=
      le_trans hball (le_max_left B 0)
    have hcoord : ∀ z : ℤ, |(z : ℝ) / R| ≤ max B 0 → |z| ≤ (N : ℤ) := fun z hz => by
      rw [abs_div, abs_of_pos hRpos, div_le_iff₀ hRpos] at hz
      have h1 : ((|z| : ℤ) : ℝ) ≤ (N : ℝ) := by
        rw [Int.cast_abs]
        have hceil := Nat.le_ceil (max B 0 * (R : ℝ))
        have : (N : ℝ) = (Nat.ceil (max B 0 * (R : ℝ)) : ℝ) + 1 := by simp only [N]; push_cast; rfl
        linarith
      exact_mod_cast h1
    have h1 := hcoord i.1 (le_trans (le_max_left _ _) hnorm)
    have h2 := hcoord i.2.1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnorm))
    have h3 := hcoord i.2.2 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnorm))
    simp only [mf_box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, zero_sub, zero_add]
    exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩
  rw [finsum_eq_sum _ hfin, tsum_eq_sum (s := hfin.toFinset)]
  intro i hi
  rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hi
  exact hi

end BridgeHelpers

/-! ### Assembly of Theorems 2.1, 3.1, 4.1 and Lemmas 4.2–4.4 from the Section 2 limit -/

set_option maxHeartbeats 800000 in
public theorem master_theoremF_from_group1_closing
    (reg : Regime) (seq : RegimeSequence reg)
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (A : ℕ → ℝ) :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      (cubePts c r).filter (fun y =>
        |y.1 - c.1| = (r : ℤ) ∨ |y.2.1 - c.2.1| = (r : ℤ) ∨ |y.2.2 - c.2.2| = (r : ℤ))
    let freeCubeGen : ∀ (n : ℕ) (β : ℝ), 0 ≤ β → (↥(cubePts (0, 0, 0) n) → ℝ) →
        FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun _ β hβ h_ext =>
      { J := fun u v =>
          if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
          then β else 0
        h := h_ext
        J_symm := fun u v =>
          congrArg (fun z : ℤ => if z = 1 then β else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
              (abs_sub_comm u.1.2.2 v.1.2.2))
        J_nonneg := fun _ _ => ite_nonneg hβ le_rfl
        J_diag := fun u =>
          (congrArg (fun z : ℤ => if z = 1 then β else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
              ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
            (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
    let freeCubeWithField : ∀ (_ n : ℕ), (↥(cubePts (0, 0, 0) n) → ℝ) →
        FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun k n h_ext => freeCubeGen n (seq.β k) (seq.β_pos k).le h_ext
    let freeCubeModel : ∀ (_ n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun k n => freeCubeWithField k n (fun _ => seq.h k)
    let condCov : ∀ {V : Type} [Fintype V] [DecidableEq V], FiniteIsingModel V →
        (C : Finset V) → SpinConfig C → (SpinConfig V → ℝ) → (SpinConfig V → ℝ) → ℝ :=
      fun M' C τ f g =>
        M'.condExpect C τ (fun σ => (f σ - M'.condExpect C τ f) * (g σ - M'.condExpect C τ g))
    let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
      Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
        ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
    let sqNorm : (ℤ × ℤ × ℤ) → ℝ := fun v =>
      (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2 : ℝ) ^ 2
    let norm3 : (ℝ × ℝ × ℝ) → ℝ := fun x => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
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
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    let pt : ℕ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let smearInf : ∀ (_ : ℕ), ((ℝ × ℝ × ℝ) → ℝ) → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k f σ =>
      (seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    let smearSchwartz : ∀ (_ : ℕ), SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ :=
      fun k f σ => (seq.S k)⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    -- Premise (2)
    ((∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧ G_c (-v) = G_c v) ∧
      (∀ (k n : ℕ) (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
        let M := freeCubeWithField k n h_ext
        (∀ i j : ↥(cubePts (0, 0, 0) n),
          0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1) ∧
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_β k (i.1 - j.1)) ∧
        (∀ (C : Finset ↥(cubePts (0, 0, 0) n)) (τ : SpinConfig C)
          (i j : ↥(cubePts (0, 0, 0) n)),
          0 ≤ condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1)))) →
    -- Premise (3)
    (∃ (c_G C_G c_A C_A p_minus p_plus c_s C_s : ℝ),
      0 < c_G ∧ 0 < C_G ∧ 0 < c_A ∧ 0 < C_A ∧
      0 < p_minus ∧ p_minus ≤ p_plus ∧ p_plus < 3 / 2 ∧
      0 < c_s ∧ 0 < C_s ∧
      (∀ l : ℕ, 1 ≤ l → 0 < A l ∧ 0 < seq.s_scale l) ∧
      (∀ v : ℤ × ℤ × ℤ,
        let d := max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))
        c_G * A d ≤ G_c v ∧ G_c v ≤ C_G * A d) ∧
      (∀ l L : ℕ, 1 ≤ l → l ≤ L →
        c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
        A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) ∧
      (∀ (r N : ℕ), 1 ≤ r →
        (∑ i ∈ cubePts (0, 0, 0) N, ∑ j ∈ cubePts (0, 0, 0) N,
          Real.exp (-((sqNorm i + sqNorm j) / (r : ℝ) ^ 2)) * G_c (i - j)) ≤
            (seq.s_scale r) ^ 2) ∧
      (∀ l : ℕ, 1 ≤ l →
        c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
        seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l))) →
    -- (5) Thermal: [Hot, Prop. 3.3 and Thm 7.1], with stability as in [Therm, (1.5)]: at every small
    -- tolerance the first loss N is at least a constant times ξ. Magnetic axis: β_k = β_c.
    (match reg with
     | .thermal _ =>
       ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
         ∃ (c_N : ℝ) (k_δ : ℕ), 0 < c_N ∧
           ∀ k ≥ k_δ, ∃ N : ℕ, c_N * seq.ξ k ≤ (N : ℝ) ∧
             ∀ v : ℤ × ℤ × ℤ,
               let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
               1 ≤ d → d < N → 0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d
     | .magnetic _ _ => ∀ (k : ℕ) (v : ℤ × ℤ × ℤ), G_β k v = G_c v) →
    -- Premise (6)
    (∃ L : ℕ, 1 ≤ L ∧
      ∀ a₀ : ℝ, 0 < a₀ → ∃ (δ K M_win : ℝ), 0 < δ ∧ 0 < K ∧ 1 ≤ M_win ∧
        ∀ (k n a : ℕ) (z : ℤ × ℤ × ℤ), 1 ≤ a →
          (∀ v : ℤ × ℤ × ℤ,
            let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
            1 ≤ d → (d : ℝ) ≤ M_win * ((L * a : ℕ) : ℝ) →
            0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d) →
          cubePts z (4 * L * a) ⊆ cubePts (0, 0, 0) n →
          ∀ (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
            (∀ v : ↥(cubePts (0, 0, 0) n), v.1 ∈ cubePts z (L * a) → h_ext v = 0) →
            let M₀ := freeCubeWithField k n h_ext
            let B : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z a)
            let LB : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z (L * a))
            let Z_B : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ :=
              fun σ => (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt (A a))
            ∀ F : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ, Monotone F →
              (∀ σ₁ σ₂, (∀ v, v ∉ LB → σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
              M₀.pinOsc F B ≤ a₀ * M₀.pinOsc F LB + K * M₀.cov F Z_B) →
    -- Premise (7)
    (∃ c_H : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → 1 ≤ c_H κ) ∧
      ∀ (k n : ℕ) (κ : ℝ), 0 < κ →
        let M := freeCubeModel k n
        ∀ (D S : Finset ↥(cubePts (0, 0, 0) n)), Disjoint D S →
          (∀ u ∈ D, ∀ u' ∈ D, ∀ x ∈ D, ∀ y ∈ S, eucDist u.1 u'.1 ≤ κ * eucDist x.1 y.1) →
          ∀ (e : Bool) (η : SpinConfig S),
            M.condExpect S η
              (fun σ => if ∀ v : D, σ v.1 = e then
                (∑ ρ' ∈ pinConfigs D (fun _ => e), M.prob ρ')⁻¹ else 0) ≤ c_H κ) →
    -- Premise (8)
    (let freeCubeAt : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ), FiniteIsingModel ↥(cubePts x r) := fun k _ _ =>
       { J := fun u v =>
           if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
           then seq.β k else 0
         h := fun _ => seq.h k
         J_symm := fun u v =>
           congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b)
               (congrArg₂ (fun a b : ℤ => a + b)
                 (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
               (abs_sub_comm u.1.2.2 v.1.2.2))
         J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
         J_diag := fun u =>
           (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b)
               (congrArg₂ (fun a b : ℤ => a + b)
                 ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                 ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
               ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
             (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
     ∃ (c_lo c_hi : ℝ) (k_H : ℕ), 0 < c_lo ∧ 0 < c_hi ∧
       ∀ k : ℕ, k_H ≤ k →
         let M4 := freeCubeAt k (0, 0, 0) (4 * seq.R k)
         let S : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k)) :=
           (Finset.univ : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))).filter
             (fun u => u.1 ∈ cubeFaces (0, 0, 0) (4 * seq.R k))
         ∀ (D C : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))),
           D.Nonempty → (∀ u ∈ D, u.1 ∈ cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
           ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
             let indD : SpinConfig ↥(cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
               fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
             let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
             c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧
             M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD) →
    -- Output of Section 2 (Theorem 2.1 on smooth compactly supported tests + (J1), (J6), S ≍ s_R, (J7))
    (∃ (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
      (_ : ∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k))
      (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P)
      (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
      (_ : CompleteSpace H_OS)
      (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
      (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
      (m : ℝ),
      ((∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
          0 < (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
        (∀ (k : ℕ) (shift : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
          (μ k {σ | ∀ v : ↥S, σ (v.1.1 + shift.1, v.1.2.1 + shift.2.1, v.1.2.2 + shift.2.2) = τ v}).toReal =
            (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
        (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
          (μ k {σ | ∀ v : ↥S, σ (-v.1.1, -v.1.2.1, -v.1.2.2) = τ v}).toReal =
            (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
        (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
          ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
            ∀ (τ : SpinConfig ↥S),
              Filter.Tendsto (fun n =>
                if hS : S ⊆ cubePts (0, 0, 0) n then
                  ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                      ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                    (freeCubeModel k n).prob σ
                else 0)
                Filter.atTop (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) ∧
        (∃ (C_22 c_22 : ℝ) (k₂ : ℕ), 0 < C_22 ∧ 0 < c_22 ∧
          ∀ k ≥ k₂,
            (∀ i : ℤ × ℤ × ℤ,
              |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_22 * seq.S k / (seq.R k : ℝ) ^ 3) ∧
            (∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist i j →
              4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤
                C_22 * A (seq.R k) * Real.exp (-c_22 * (eucDist i j / (seq.R k : ℝ))))) ∧
        (∃ (c_S C_S : ℝ), 0 < c_S ∧ 0 < C_S ∧
          ∀ k : ℕ, c_S * seq.s_scale (seq.R k) ≤ seq.S k ∧ seq.S k ≤ C_S * seq.s_scale (seq.R k))) ∧
      ((∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
          ∀ t : Fin d → ℝ,
            Filter.Tendsto
              (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearInf k (g l) σ : ℝ) : ℂ)) ∂(μ k))
              Filter.atTop
              (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) ∧
        (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
          Filter.Tendsto
            (fun k => ∫ σ, ∏ l : Fin d, smearInf k (g l) σ ∂(μ k))
            Filter.atTop
            (nhds (∫ ω, ∏ l : Fin d, ω (g l) ∂P)))) ∧
      ((∀ f, IsTest f → ∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * ω f)) P) ∧
        (∃ C_proxy : ℝ, 0 ≤ C_proxy ∧ ∀ f, IsTest f →
          Real.log (∫ ω, Real.exp (ω f - ∫ ω', ω' f ∂P) ∂P) ≤ C_proxy * I_cont (fun x => |f x|)) ∧
        (∃ C_var : ℝ, 0 ≤ C_var ∧ ∀ f, IsTest f →
          (∫ ω, (ω f - ∫ ω', ω' f ∂P) ^ 2 ∂P) ≤
            C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume)) ∧
      (∃ c_mean : ℝ, ∀ f, IsTest f →
        (∫ ω, ω f ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) ∧
      (@MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
          MeasurableSpace.pi MeasurableSpace.pi ϑ P P ∧
        (∀ a : ℝ × ℝ × ℝ,
          @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
            MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) ∧
        (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 →
          ∀ f, IsTest f →
            (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P) =
              ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P)) ∧
      (∃ f_ng, IsTest f_ng ∧
        let a1 := ∫ ω, ω f_ng ∂P
        let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
        let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
        let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
        a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0) ∧
      (let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
        {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
          (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
          (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
          ∀ ω, G ω = F (fun l => ω (f l))}
       let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
        fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
       let oneVec : H_OS := ι (fun _ => (1 : ℂ))
       let iVec : H_OS := ι (fun _ => Complex.I)
       let Centered : Set H_OS :=
        {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
       let R_centered : Set ℝ :=
        {r : ℝ | ∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t → ‖S_semi t v‖ ≤ Real.exp (-r * t) * ‖v‖}
       let R_linear : Set ℝ :=
        {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
          ‖S_semi t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
       closure (ι '' 𝒜_cyl) = Set.univ ∧
       (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
         @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) ∧
       S_semi 0 = ContinuousLinearMap.id ℝ H_OS ∧
       (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S_semi t u)) ∧
       (∀ u : H_OS, ContinuousOn (fun t : ℝ => S_semi t u) (Set.Ici 0)) ∧
       0 < m ∧ BddAbove R_centered ∧ m = sSup R_centered ∧
       (∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t →
         ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖ ∧
         @inner ℝ H_OS _ v (S_semi t v) ≤ Real.exp (-m * t) * ‖v‖ ^ 2) ∧
       (∀ u : H_OS, (∃ t : ℝ, 0 < t ∧ S_semi t u = u) → ∃ a b : ℝ, u = a • oneVec + b • iVec) ∧
       BddAbove R_linear ∧ sSup R_linear = m) ∧
      (let covSpin : ℕ → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun k i j =>
         4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
           (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal)
       ∀ r_0 : ℝ, 0 < r_0 → r_0 < 1 / 2 →
         ∃ (φ : (ℝ × ℝ × ℝ) → ℝ) (C_lim : (ℝ × ℝ × ℝ) → ℝ) (C_bump : ℝ),
           0 ≤ C_bump ∧
           (∀ x, 0 ≤ φ x) ∧
           (∀ x, norm3 x ≤ r_0 / 2 → 1 ≤ φ x) ∧
           (∀ x, r_0 < norm3 x → φ x = 0) ∧
           let cov_bump : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
             let rN := Nat.ceil (r_0 * (seq.R k : ℝ)) + 1
             let cX : ℤ × ℤ × ℤ :=
               (Int.floor (x.1 * (seq.R k : ℝ)),
                Int.floor (x.2.1 * (seq.R k : ℝ)),
                Int.floor (x.2.2 * (seq.R k : ℝ)))
             (1 / (seq.S k) ^ 2) *
               ∑ i ∈ cubePts (0, 0, 0) rN, ∑ j ∈ cubePts cX rN,
                 φ ((i.1 : ℝ) / (seq.R k : ℝ), (i.2.1 : ℝ) / (seq.R k : ℝ), (i.2.2 : ℝ) / (seq.R k : ℝ)) *
                 φ ((j.1 : ℝ) / (seq.R k : ℝ) - x.1, (j.2.1 : ℝ) / (seq.R k : ℝ) - x.2.1,
                    (j.2.2 : ℝ) / (seq.R k : ℝ) - x.2.2) *
                 covSpin k i j
           (∀ (ψ : ℕ → ℕ), StrictMono ψ →
             ∀ (x : ℕ → ℝ × ℝ × ℝ) (x₀ : ℝ × ℝ × ℝ), Filter.Tendsto x Filter.atTop (nhds x₀) →
               Filter.Tendsto (fun n => cov_bump (ψ n) (x n)) Filter.atTop (nhds (C_lim x₀))) ∧
           (∀ x : ℝ × ℝ × ℝ, 1 ≤ norm3 x →
             C_lim x ≤ C_bump * Real.exp (-m * (norm3 x - 2 * r_0))))) →
    -- Joint conclusion for Theorems 2.1, 3.1, 4.1 and Lemmas 4.2–4.4
    ∃ (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
      (_ : ∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k))
      (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P)
      (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
      (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
      (_ : CompleteSpace H_OS)
      (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
      (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
      (m : ℝ),
      -- PART I-0: Free-cube 3D Ising thermodynamic limit defining `μ k`
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
        ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
          ∀ (τ : SpinConfig ↥S),
            Filter.Tendsto (fun n =>
              if hS : S ⊆ cubePts (0, 0, 0) n then
                ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                    ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                  (freeCubeModel k n).prob σ
              else 0)
              Filter.atTop (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) ∧
      -- PART I
      ((∀ f, AEMeasurable (X_bar f) P) ∧
        (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
          HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
          X_bar f =ᵐ[P] (fun ω => ω f)) ∧
        (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) ∧
        (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
          Filter.Tendsto
            (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearSchwartz k (g l) σ : ℝ) : ℂ)) ∂(μ k))
            Filter.atTop
            (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P))) ∧
        (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          Filter.Tendsto
            (fun k => ∫ σ, ∏ l : Fin d, smearSchwartz k (g l) σ ∂(μ k))
            Filter.atTop
            (nhds (∫ ω, ∏ l : Fin d, X_bar (g l) ω ∂P))) ∧
        (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧
          ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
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
              ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P) ∧
        @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
          MeasurableSpace.pi MeasurableSpace.pi ϑ P P ∧
        (∀ a : ℝ × ℝ × ℝ,
          @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
            MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) ∧
        (∃ f_ng, IsTest f_ng ∧
          let a1 := ∫ ω, ω f_ng ∂P
          let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
          let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
          let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
          a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0) ∧
        (let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
            (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
            (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
            ∀ ω, G ω = F (fun l => ω (f l))}
         let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
         let oneVec : H_OS := ι (fun _ => (1 : ℂ))
         let iVec : H_OS := ι (fun _ => Complex.I)
         let Centered : Set H_OS :=
          {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
         let R_centered : Set ℝ :=
          {r : ℝ | ∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t → ‖S_semi t v‖ ≤ Real.exp (-r * t) * ‖v‖}
         let R_linear : Set ℝ :=
          {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
            ‖S_semi t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
         closure (ι '' 𝒜_cyl) = Set.univ ∧
         (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
           @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) ∧
         S_semi 0 = ContinuousLinearMap.id ℝ H_OS ∧
         (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S_semi t u)) ∧
         (∀ u : H_OS, ContinuousOn (fun t : ℝ => S_semi t u) (Set.Ici 0)) ∧
         0 < m ∧ BddAbove R_centered ∧ m = sSup R_centered ∧
         (∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t →
           ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖ ∧
           @inner ℝ H_OS _ v (S_semi t v) ≤ Real.exp (-m * t) * ‖v‖ ^ 2) ∧
         (∀ u : H_OS, (∃ t : ℝ, 0 < t ∧ S_semi t u = u) → ∃ a b : ℝ, u = a • oneVec + b • iVec) ∧
         BddAbove R_linear ∧ sSup R_linear = m)) ∧
      -- PART II
      (let EventB_b : ℝ → ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun b R x =>
         {A | ∃ Af : Finset (SpinConfig ↥(cubePts x (Nat.ceil (b * (R : ℝ))))),
           A = {σ | (fun v : ↥(cubePts x (Nat.ceil (b * (R : ℝ)))) => σ v.1) ∈ Af}}
       let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
         {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
           (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
             ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
           D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
       ∀ (b ν : ℝ), 0 < b → 0 < ν → ν < m →
         ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
           ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
             ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
               A ∈ EventB_b b (seq.R k) x →
               @MeasurableSet ((ℤ × ℤ × ℤ) → Bool)
                 (MeasurableSpace.generateFrom (FinCylU_Z3 (seq.R k) d x)) D →
               0 < (μ k A).toReal → 0 < (μ k D).toReal →
               0 < (μ k (A ∩ D)).toReal ∧
               |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
                 C * Real.exp (-ν * d)) ∧
      -- PART III
      (∃ (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
            (torusConfig_card_pos seq k w1 w2 hw1 hw2))
        (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
        (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ),
        (∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
            (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2)) ∧
        (∃ K : ℕ, ∃ c : ℝ, ∃ w0 k0 : ℕ, 1 ≤ K ∧ 0 < c ∧
          ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2), w0 ≤ w → k0 ≤ k →
            let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
            lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
            ∀ t : ℝ, (lw : ℝ) ≤ t →
              0 ≤ (spec k w1 w2 hw1 hw2).traceAt t - 1 ∧
              (spec k w1 w2 hw1 hw2).traceAt t - 1 ≤ Real.exp (-c * t)) ∧
        (∀ γ : ℝ, 0 < γ → γ < m →
          ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
            (spec k w w hw hw).HasGapAtLeast γ) ∧
        (∀ y : ℝ, 0 < y → y < 2 * m →
          ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
            ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
              ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
                C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
        (∃ C c : ℝ, ∃ k0 w0 : ℕ, 0 < C ∧ 0 < c ∧
          ∀ (k w : ℕ), k0 ≤ k → ∀ (hw : max w0 100 ≤ w),
            let R := seq.R k
            let hw1 : 1 ≤ w :=
              Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w0 100) hw))
            letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
            let N : ℕ := w * R
            let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            let P_tr := markovKernelOfPerron (torusTransferMatrix w w R (seq.β k) (seq.h k))
              (perron k w w hw1 hw1) (perronVec k w w hw1 hw1)
            let π := stationaryLawOfPerron (perronVec k w w hw1 hw1)
            let r_A : ℕ := (7 * w * R) / 20
            let r_B : ℕ := (9 * w * R) / 20
            let k_off : ℕ := N - 2 * r_B - 2
            ∀ (x : ℤ × ℤ × ℤ) (f : SpinConfig ↥(cubePts x r_A) → ℝ) (B_f : ℝ),
              (∀ τ, |f τ| ≤ B_f) →
              let emb_A : ↥(cubePts x r_A) → TorusBox w w w R := fun u =>
                (((u.1.1 - x.1 : ℤ) : ZMod N),
                 ((u.1.2.1 - x.2.1 : ℤ) : ZMod N),
                 ((u.1.2.2 - x.2.2 : ℤ) : ZMod N))
              let emb_A_cyl : ↥(cubePts x r_A) → Fin N × TorusRow w w R := fun u =>
                (Fin.ofNat N (k_off + Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ))),
                 (((u.1.1 - x.1 : ℤ) : ZMod N), ((u.1.2.1 - x.2.1 : ℤ) : ZMod N)))
              let E_cyl : ℝ :=
                ∑ s : Fin N → SpinConfig (TorusRow w w R),
                  (π (s (Fin.ofNat N 0)) *
                    ∏ j : Fin (N - 1), P_tr (s (Fin.ofNat N j.1)) (s (Fin.ofNat N (j.1 + 1)))) *
                  f (fun u => s (emb_A_cyl u).1 (emb_A_cyl u).2)
              let E_cube : ℝ := M0.expect (fun σ => f (fun u => σ (emb_A u)))
              let E_bulk : ℝ :=
                ∑ τ : SpinConfig ↥(cubePts x r_A),
                  (μ k {σ | ∀ u : ↥(cubePts x r_A), σ u.1 = τ u}).toReal * f τ
              |E_cyl - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f ∧
              |E_cube - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f)) := by
  intro cubePts cubeFaces freeCubeGen freeCubeWithField freeCubeModel condCov eucDist sqNorm norm3
    IsTest IsPosTest refl3 trans3 matApply IsEuclMap ϑ transΩ τ K_cont I_cont pt smearInf
    smearSchwartz h2_dss h3_scales h5_stable h6_lem23 h7_huang h8_I3 hC_out
  obtain ⟨μ, hμ_prob, P, hP_prob, H_OS, hNorm, hInner, hComp, ι, S_semi, m,
    hC0, hCa, hCb, hCc, hCd, hCe, hCf, hCg⟩ := hC_out
  have : ∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k) :=
    hμ_prob
  have : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P :=
    hP_prob
  obtain ⟨hJ1_pos, hJ1_trans, hJ1_inv, hJ1_conv, hJ6_22, hS_eq⟩ := hC0
  obtain ⟨hCa_char, hCa_mom⟩ := hCa
  obtain ⟨hCb_exp, ⟨C_proxy, hC_proxy_nn, hCb_proxy⟩, ⟨C_var, hC_var_nn, hCb_var⟩⟩ := hCb
  obtain ⟨c_mean, hCc_mean⟩ := hCc
  obtain ⟨hCd_refl, hCd_trans, hCd_rot⟩ := hCd
  obtain ⟨c_G, C_G, c_A, C_A, p_minus, p_plus, c_s, C_s,
    hc_G, hC_G, hc_A, hC_A, hpm, hpmp, hpp, hc_s, hC_s, hAs_pos, hGc_bd, hA_rat, hsr_bd, hs_bd⟩ :=
    h3_scales
  obtain ⟨hGc_props, hcov_dss⟩ := h2_dss
  obtain ⟨C_22, c_22, k₂, hC_22, hc_22, h22_all⟩ := hJ6_22
  obtain ⟨c_S, C_S, hc_S, hC_S, hS_all⟩ := hS_eq
  have hm : 0 < m := hCf.2.2.2.2.2.2.2.2.2.1
  have hR_ge1 : ∀ k : ℕ, 1 ≤ seq.R k := fun k => le_trans (by norm_num) (seq.R_ge_three k)
  -- =========================================================================
  -- STEP 1: Bridge Section 2 output to the Schwartz extension (box-level (K3), exp moments,
  -- a.e. linearity on compactly supported smooth tests, and Euclidean invariance)
  -- =========================================================================
  -- 1a. Bulk Schur row-sum constant C_row > 0 for the piecewise kernel on k ≥ k₂
  obtain ⟨hA3_row, hA3_schur⟩ := sec2_g1_connectorA_bulk_law_display22_and_bulk_schur_proof.2.2
  obtain ⟨C_row, hC_row, hrow_all⟩ :=
    hA3_row C_G C_A C_22 c_22 p_plus hC_G hC_A hC_22 hc_22 (lt_of_lt_of_le hpm hpmp) hpp
  -- 1b. Weighted G_c double-sum constant M_K ≥ 0
  obtain ⟨hD1, hD23⟩ := sec2_g1_connectorD_schwartz_extension_proof
  obtain ⟨M_K, hM_K_nn, hMK_all⟩ := hD1 C_G c_A C_A p_minus p_plus c_s hC_G hc_A hC_A hpm hpmp hpp hc_s
  -- 1c. Uniform box-level (K3) and mean bound across ALL k and L
  let c_S_sq : ℝ := (c_S * c_s) ^ 2
  have hc_S_sq : 0 < c_S_sq := by positivity
  let C_fin_sq : ℝ := ∑ j ∈ Finset.range k₂, ((seq.R j : ℝ) ^ 3 / seq.S j) ^ 2
  let C_fin_lin : ℝ := ∑ j ∈ Finset.range k₂, ((seq.R j : ℝ) ^ 3 / seq.S j)
  let C_K3 : ℝ := max (C_row / c_S_sq) (C_22 ^ 2) + C_fin_sq
  let C_mean_all : ℝ := C_22 + C_fin_lin
  have hC_K3_nn : 0 ≤ C_K3 := by
    have h1 : 0 ≤ max (C_row / c_S_sq) (C_22 ^ 2) := le_max_of_le_right (sq_nonneg _)
    have h2 : 0 ≤ C_fin_sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hC_mean_nn : 0 ≤ C_mean_all := by
    have h1 : 0 ≤ C_fin_lin := Finset.sum_nonneg fun j _ => by
      have := seq.S_pos j; positivity
    linarith
  have hcov_bulk_Gc : ∀ (k : ℕ) (i j : ℤ × ℤ × ℤ),
      0 ≤ 4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
            (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ∧
      4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
            (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤ G_c (i - j) := by
    intro k i j
    exact mf_covSpin_bound_of_exhaust (μ k) (freeCubeModel k) G_c (hJ1_conv k)
      (fun n u v => ⟨((hcov_dss k n (fun _ => seq.h k)).1 u v).1,
        ((hcov_dss k n (fun _ => seq.h k)).1 u v).2.1⟩) i j
  have hK3_and_mean : ∀ (k L : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      let X_box : ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun σ =>
        (seq.S k)⁻¹ * ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), f (pt (seq.R k) i) * spinVal (σ i)
      let meshL2 : ℝ := ((seq.R k : ℝ) ^ 3)⁻¹ *
        ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), (f (pt (seq.R k) i)) ^ 2
      let meshL1 : ℝ := ((seq.R k : ℝ) ^ 3)⁻¹ *
        ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), |f (pt (seq.R k) i)|
      (∫ σ, (X_box σ) ^ 2 ∂(μ k) ≤ C_K3 * (meshL2 + meshL1 ^ 2)) ∧
      (|∫ σ, X_box σ ∂(μ k)| ≤ C_mean_all * meshL1) := by
    intro k L f X_box meshL2 meshL1
    have hRk1 : 1 ≤ seq.R k := hR_ge1 k
    have hRk0 : (0 : ℝ) < seq.R k := by exact_mod_cast hRk1
    have hSk0 : 0 < seq.S k := seq.S_pos k
    have hmeshL2_nn : 0 ≤ meshL2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hmeshL1_nn : 0 ≤ meshL1 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    by_cases hk : k₂ ≤ k
    · -- Case k ≥ k₂: apply bulk Schur bound directly
      let G_k : (ℤ × ℤ × ℤ) → ℝ := fun v =>
        if eucDist v 0 < (seq.R k : ℝ) then G_c v
        else C_22 * A (seq.R k) * Real.exp (-c_22 * (eucDist v 0 / (seq.R k : ℝ)))
      have hAR_pos : 0 < A (seq.R k) := (hAs_pos (seq.R k) hRk1).1
      have hscale_sq : c_S_sq * (seq.R k : ℝ) ^ 6 * A (seq.R k) ≤ (seq.S k) ^ 2 := by
        have h1 : c_S * (c_s * (seq.R k : ℝ) ^ 3 * Real.sqrt (A (seq.R k))) ≤ seq.S k :=
          le_trans (mul_le_mul_of_nonneg_left (hs_bd (seq.R k) hRk1).1 hc_S.le) (hS_all k).1
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        have h3 : (c_S * (c_s * (seq.R k : ℝ) ^ 3 * Real.sqrt (A (seq.R k)))) ^ 2 =
            c_S_sq * (seq.R k : ℝ) ^ 6 * A (seq.R k) := by
          simp only [c_S_sq]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hAR_pos.le]
          ring
        linarith
      have hGk_props : ∀ v : ℤ × ℤ × ℤ, 0 ≤ G_k v ∧ G_k (-v) = G_k v := fun v => by
        have heuc_neg : eucDist (-v) 0 = eucDist v 0 := by
          simp only [eucDist, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero, sub_zero,
            Int.cast_neg, neg_sq]
        constructor
        · simp only [G_k]
          split_ifs
          · exact (hGc_props v).1
          · positivity
        · simp only [G_k, heuc_neg, (hGc_props v).2]
      have hGk_cov : ∀ i ∈ cubePts (0, 0, 0) (L * seq.R k),
          ∀ j ∈ cubePts (0, 0, 0) (L * seq.R k),
            0 ≤ 4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                  (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ∧
            4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                  (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤ G_k (i - j) := by
        intro i _ j _
        refine ⟨(hcov_bulk_Gc k i j).1, ?_⟩
        simp only [G_k]
        split_ifs with hlt
        · exact (hcov_bulk_Gc k i j).2
        · have hge : (seq.R k : ℝ) ≤ eucDist i j := by
            have heq : eucDist (i - j) 0 = eucDist i j := by
              simp only [eucDist, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, sub_zero]
            rw [← heq]; exact not_lt.mp hlt
          have heq : eucDist (i - j) 0 = eucDist i j := by
            simp only [eucDist, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, sub_zero]
          rw [heq]
          exact (h22_all k hk).2 i j hge
      have hGk_row : ∀ i ∈ cubePts (0, 0, 0) (L * seq.R k),
          ∑ j ∈ cubePts (0, 0, 0) (L * seq.R k), G_k (i - j) ≤
            C_row * (seq.R k : ℝ) ^ 3 * A (seq.R k) :=
        hrow_all (seq.R k) A G_c hRk1 (fun l hl => (hAs_pos l hl).1)
          (fun v => ⟨(hGc_props v).1, (hGc_bd v).2⟩)
          (fun l hl1 hlR => (hA_rat l (seq.R k) hl1 hlR).2)
          (cubePts (0, 0, 0) (L * seq.R k))
      have hschur := (hA3_schur (μ k) L (seq.R k) (seq.S k) C_row c_S_sq (A (seq.R k)) G_k f
        hRk1 hSk0 hC_row.le hc_S_sq hAR_pos.le hscale_sq hGk_props hGk_cov hGk_row).2
        C_22 hC_22.le (fun i _ => (h22_all k hk).1 i)
      constructor
      · refine hschur.trans ?_
        have h1 : (1 / (seq.R k : ℝ) ^ 3) * ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), (f (pt (seq.R k) i)) ^ 2 =
            meshL2 := by simp only [meshL2, one_div]
        have h2 : (1 / (seq.R k : ℝ) ^ 3) * ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), |f (pt (seq.R k) i)| =
            meshL1 := by simp only [meshL1, one_div]
        rw [h1, h2, mul_pow]
        have hmax1 : C_row / c_S_sq ≤ C_K3 := by
          have : 0 ≤ C_fin_sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith [le_max_left (C_row / c_S_sq) (C_22 ^ 2)]
        have hmax2 : C_22 ^ 2 ≤ C_K3 := by
          have : 0 ≤ C_fin_sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith [le_max_right (C_row / c_S_sq) (C_22 ^ 2)]
        nlinarith [sq_nonneg meshL1]
      · -- Mean bound for k ≥ k₂
        have hint : ∀ i ∈ cubePts (0, 0, 0) (L * seq.R k),
            MeasureTheory.Integrable (fun σ : (ℤ × ℤ × ℤ) → Bool =>
              (seq.S k)⁻¹ * (f (pt (seq.R k) i) * spinVal (σ i))) (μ k) := fun i _ =>
          ((mf_integrable_cyl_fn (μ k) {i} (fun τ => spinVal (τ ⟨i, Finset.mem_singleton_self i⟩))).const_mul _).const_mul _
        have hX_sum : (fun σ : (ℤ × ℤ × ℤ) → Bool => X_box σ) =
            fun σ => ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k),
              (seq.S k)⁻¹ * (f (pt (seq.R k) i) * spinVal (σ i)) :=
          funext fun σ => by simp only [X_box, Finset.mul_sum]
        rw [hX_sum, MeasureTheory.integral_finsetSum _ hint]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ i ∈ cubePts (0, 0, 0) (L * seq.R k),
            |∫ σ, (seq.S k)⁻¹ * (f (pt (seq.R k) i) * spinVal (σ i)) ∂(μ k)| ≤
              C_22 * ((seq.R k : ℝ) ^ 3)⁻¹ * |f (pt (seq.R k) i)| := fun i _ => by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            mf_integral_spinVal (μ k) i, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hSk0)]
          have hmi := (h22_all k hk).1 i
          have hmul : (seq.S k)⁻¹ * (|f (pt (seq.R k) i)| * |2 * (μ k {σ | σ i = true}).toReal - 1|) ≤
              (seq.S k)⁻¹ * (|f (pt (seq.R k) i)| * (C_22 * seq.S k / (seq.R k : ℝ) ^ 3)) := by
            gcongr
          refine hmul.trans (le_of_eq ?_)
          field_simp
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum]
        have hfin_nn : 0 ≤ C_fin_lin := Finset.sum_nonneg fun j _ => by
          have := seq.S_pos j; positivity
        calc C_22 * ((seq.R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), |f (pt (seq.R k) i)|
            = C_22 * meshL1 := by simp only [meshL1]; ring
          _ ≤ C_mean_all * meshL1 := by
              have : C_22 ≤ C_mean_all := by linarith
              gcongr
    · -- Case k < k₂: deterministic bound |σ_i| = 1
      have hk_lt : k < k₂ := not_le.mp hk
      have hpt_bd : ∀ σ : (ℤ × ℤ × ℤ) → Bool,
          |X_box σ| ≤ ((seq.R k : ℝ) ^ 3 / seq.S k) * meshL1 := fun σ => by
        simp only [X_box, meshL1]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hSk0)]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_pos.mpr hSk0).le).trans ?_
        have hspin : ∀ i ∈ cubePts (0, 0, 0) (L * seq.R k),
            |f (pt (seq.R k) i) * spinVal (σ i)| = |f (pt (seq.R k) i)| := fun i _ => by
          rw [abs_mul]
          cases σ i <;> simp [spinVal]
        rw [Finset.sum_congr rfl hspin]
        have heq : (seq.S k)⁻¹ * ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), |f (pt (seq.R k) i)| =
            (seq.R k : ℝ) ^ 3 / seq.S k * (((seq.R k : ℝ) ^ 3)⁻¹ *
              ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), |f (pt (seq.R k) i)|) := by
          field_simp
        exact le_of_eq heq
      have hcoef_le_lin : (seq.R k : ℝ) ^ 3 / seq.S k ≤ C_mean_all := by
        have hmem := Finset.single_le_sum (f := fun j => (seq.R j : ℝ) ^ 3 / seq.S j)
          (fun j _ => by have := seq.S_pos j; positivity) (Finset.mem_range.mpr hk_lt)
        linarith
      have hcoef_le_sq : ((seq.R k : ℝ) ^ 3 / seq.S k) ^ 2 ≤ C_K3 := by
        have hmem := Finset.single_le_sum (f := fun j => ((seq.R j : ℝ) ^ 3 / seq.S j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hk_lt)
        have h1 : 0 ≤ max (C_row / c_S_sq) (C_22 ^ 2) := le_max_of_le_right (sq_nonneg _)
        linarith
      have hX_cyl : MeasureTheory.Integrable X_box (μ k) := by
        have hfun : X_box = fun σ =>
            (seq.S k)⁻¹ * ∑ i : ↥(cubePts (0, 0, 0) (L * seq.R k)),
              f (pt (seq.R k) i.1) * spinVal (σ i.1) := funext fun σ => by
          simp only [X_box]
          congr 1
          exact (Finset.sum_coe_sort _ _).symm
        rw [hfun]
        exact mf_integrable_cyl_fn (μ k) (cubePts (0, 0, 0) (L * seq.R k))
          (fun τ => (seq.S k)⁻¹ * ∑ i : ↥(cubePts (0, 0, 0) (L * seq.R k)),
            f (pt (seq.R k) i.1) * spinVal (τ i))
      have hX2_cyl : MeasureTheory.Integrable (fun σ => (X_box σ) ^ 2) (μ k) := by
        have hfun : (fun σ => (X_box σ) ^ 2) = fun σ =>
            ((seq.S k)⁻¹ * ∑ i : ↥(cubePts (0, 0, 0) (L * seq.R k)),
              f (pt (seq.R k) i.1) * spinVal (σ i.1)) ^ 2 := funext fun σ => by
          simp only [X_box]
          congr 2
          exact (Finset.sum_coe_sort _ _).symm
        rw [hfun]
        exact mf_integrable_cyl_fn (μ k) (cubePts (0, 0, 0) (L * seq.R k))
          (fun τ => ((seq.S k)⁻¹ * ∑ i : ↥(cubePts (0, 0, 0) (L * seq.R k)),
            f (pt (seq.R k) i.1) * spinVal (τ i)) ^ 2)
      constructor
      · have hmono := MeasureTheory.integral_mono hX2_cyl
          (MeasureTheory.integrable_const (((seq.R k : ℝ) ^ 3 / seq.S k * meshL1) ^ 2))
          (fun σ => by
            rw [← sq_abs (X_box σ)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hpt_bd σ) 2)
        simp only [MeasureTheory.integral_const, smul_eq_mul, Measure.real_def, measure_univ,
          ENNReal.toReal_one, one_mul] at hmono
        refine hmono.trans ?_
        rw [mul_pow]
        nlinarith [sq_nonneg meshL1]
      · refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
        have hmono := MeasureTheory.integral_mono hX_cyl.abs
          (MeasureTheory.integrable_const ((seq.R k : ℝ) ^ 3 / seq.S k * meshL1)) hpt_bd
        simp only [MeasureTheory.integral_const, smul_eq_mul, Measure.real_def, measure_univ,
          ENNReal.toReal_one, one_mul] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_right hcoef_le_lin hmeshL1_nn)
  -- 1d. Box-level uniform exponential moment bound across ALL k and L
  have hexp_box : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (a : ℝ), ∃ M_exp : ℝ, ∀ (k L : ℕ),
      let X_box : ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun σ =>
        (seq.S k)⁻¹ * ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), f (pt (seq.R k) i) * spinVal (σ i)
      MeasureTheory.Integrable (fun σ => Real.exp (a * X_box σ)) (μ k) ∧
      ∫ σ, Real.exp (a * X_box σ) ∂(μ k) ≤ M_exp := by
    intro f a
    obtain ⟨D, hD_nn, hDf⟩ := mf_exists_schwartz_wt f
    refine ⟨Real.exp (|a| * C_mean_all * (D * 512) + (a ^ 2 * D ^ 2 / (2 * c_S ^ 2)) * M_K),
      fun k L => ?_⟩
    intro X_box
    have hRk1 : 1 ≤ seq.R k := hR_ge1 k
    have hRk0 : (0 : ℝ) < seq.R k := by exact_mod_cast hRk1
    have hSk0 : 0 < seq.S k := seq.S_pos k
    have hsR_pos : 0 < seq.s_scale (seq.R k) := (hAs_pos (seq.R k) hRk1).2
    have hX_int_exp : MeasureTheory.Integrable (fun σ => Real.exp (a * X_box σ)) (μ k) := by
      have hfun : (fun σ => Real.exp (a * X_box σ)) = fun σ =>
          Real.exp (a * ((seq.S k)⁻¹ * ∑ i : ↥(cubePts (0, 0, 0) (L * seq.R k)),
            f (pt (seq.R k) i.1) * spinVal (σ i.1))) := funext fun σ => by
        simp only [X_box]; congr 3; exact (Finset.sum_coe_sort _ _).symm
      rw [hfun]
      exact mf_integrable_cyl_fn (μ k) (cubePts (0, 0, 0) (L * seq.R k))
        (fun τ => Real.exp (a * ((seq.S k)⁻¹ * ∑ i : ↥(cubePts (0, 0, 0) (L * seq.R k)),
          f (pt (seq.R k) i.1) * spinVal (τ i))))
    refine ⟨hX_int_exp, ?_⟩
    -- Step A: log-Laplace of centered a * X_box via direct finite-cube log-Laplace + exhaustion
    have hfree_eq : ∀ (n : ℕ) (h_ext : ↥(mf_box n) → ℝ) (c : ↥(mf_box n) → ℝ) (t : ℝ),
        tiltedFiniteIsing (freeCubeWithField k n h_ext) c t =
          freeCubeWithField k n (fun u => h_ext u + t * c u) := fun _ _ _ _ => rfl
    have hlog := mf_box_logLaplace_le (μ k) (seq.β k) (seq.h k) (seq.β_pos k).le
      (freeCubeWithField k) hfree_eq G_c (fun v => (hGc_props v).1) (fun v => (hGc_props v).2)
      (fun n h_ext u v => ((hcov_dss k n h_ext).1 u v).2.1)
      (hJ1_conv k) (seq.R k) L (seq.S k) a hSk0 f
    -- Step B: bound the RHS of hlog by D1 + c_S * s_R ≤ S k
    have hD1_bd : (1 / (seq.s_scale (seq.R k)) ^ 2) *
        ∑ i ∈ mf_box (L * seq.R k), ∑ j ∈ mf_box (L * seq.R k),
          mf_wt (mf_pt (seq.R k) i) * mf_wt (mf_pt (seq.R k) j) * G_c (i - j) ≤ M_K :=
      hMK_all (seq.R k) (L * seq.R k) A (seq.s_scale (seq.R k)) G_c hRk1 hsR_pos
        (fun l hl => (hAs_pos l hl).1)
        (fun v => ⟨(hGc_props v).1, (hGc_bd v).2⟩)
        hA_rat (hs_bd (seq.R k) hRk1).1
    have hker_le : ∑ i ∈ mf_box (L * seq.R k), ∑ j ∈ mf_box (L * seq.R k),
          |f (mf_pt (seq.R k) i)| * |f (mf_pt (seq.R k) j)| * G_c (i - j) ≤
        D ^ 2 * ((seq.s_scale (seq.R k)) ^ 2 * M_K) := by
      have hpt : ∀ i ∈ mf_box (L * seq.R k), ∀ j ∈ mf_box (L * seq.R k),
          |f (mf_pt (seq.R k) i)| * |f (mf_pt (seq.R k) j)| * G_c (i - j) ≤
            D ^ 2 * (mf_wt (mf_pt (seq.R k) i) * mf_wt (mf_pt (seq.R k) j) * G_c (i - j)) := by
        intro i _ j _
        have hi := hDf (mf_pt (seq.R k) i)
        have hj := hDf (mf_pt (seq.R k) j)
        have hG0 := (hGc_props (i - j)).1
        calc |f (mf_pt (seq.R k) i)| * |f (mf_pt (seq.R k) j)| * G_c (i - j)
            ≤ (D * mf_wt (mf_pt (seq.R k) i)) * (D * mf_wt (mf_pt (seq.R k) j)) * G_c (i - j) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hi hj (abs_nonneg _) (mul_nonneg hD_nn (mf_wt_pos _).le)) hG0
          _ = D ^ 2 * (mf_wt (mf_pt (seq.R k) i) * mf_wt (mf_pt (seq.R k) j) * G_c (i - j)) := by
              ring
      refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj).trans ?_
      simp_rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg D)
      have hmul := mul_le_mul_of_nonneg_left hD1_bd (sq_nonneg (seq.s_scale (seq.R k)))
      have hsimp : (seq.s_scale (seq.R k)) ^ 2 * ((1 / (seq.s_scale (seq.R k)) ^ 2) *
          ∑ i ∈ mf_box (L * seq.R k), ∑ j ∈ mf_box (L * seq.R k),
            mf_wt (mf_pt (seq.R k) i) * mf_wt (mf_pt (seq.R k) j) * G_c (i - j)) =
          ∑ i ∈ mf_box (L * seq.R k), ∑ j ∈ mf_box (L * seq.R k),
            mf_wt (mf_pt (seq.R k) i) * mf_wt (mf_pt (seq.R k) j) * G_c (i - j) := by
        field_simp
      linarith
    have hlog_bd : Real.log (∫ σ, Real.exp (a * X_box σ - ∫ τ, a * X_box τ ∂(μ k)) ∂(μ k)) ≤
        (a ^ 2 * D ^ 2 / (2 * c_S ^ 2)) * M_K := by
      refine hlog.trans ?_
      have hS_sq : (c_S * seq.s_scale (seq.R k)) ^ 2 ≤ (seq.S k) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hS_all k).1 2
      have hrat : (seq.s_scale (seq.R k)) ^ 2 / (seq.S k) ^ 2 ≤ 1 / c_S ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pow c_S (seq.s_scale (seq.R k)) 2]
      calc (a ^ 2 / (2 * (seq.S k) ^ 2)) *
            ∑ i ∈ mf_box (L * seq.R k), ∑ j ∈ mf_box (L * seq.R k),
              |f (mf_pt (seq.R k) i)| * |f (mf_pt (seq.R k) j)| * G_c (i - j)
          ≤ (a ^ 2 / (2 * (seq.S k) ^ 2)) * (D ^ 2 * ((seq.s_scale (seq.R k)) ^ 2 * M_K)) :=
            mul_le_mul_of_nonneg_left hker_le (by positivity)
        _ = (a ^ 2 * D ^ 2 * M_K / 2) * ((seq.s_scale (seq.R k)) ^ 2 / (seq.S k) ^ 2) := by ring
        _ ≤ (a ^ 2 * D ^ 2 * M_K / 2) * (1 / c_S ^ 2) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = (a ^ 2 * D ^ 2 / (2 * c_S ^ 2)) * M_K := by ring
    -- Step C: bound the mean |a * ∫ X_box ∂μ_k| ≤ |a| * C_mean_all * (D * 512)
    have hmean_bd : ∫ τ, a * X_box τ ∂(μ k) ≤ |a| * C_mean_all * (D * 512) := by
      rw [MeasureTheory.integral_const_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have hml1 := (hK3_and_mean k L f).2
      have hmesh_bd : ((seq.R k : ℝ) ^ 3)⁻¹ *
          ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), |f (pt (seq.R k) i)| ≤ D * 512 := by
        have hsum_le : ∑ i ∈ mf_box (L * seq.R k), |f (mf_pt (seq.R k) i)| ≤
            D * (512 * (seq.R k : ℝ) ^ 3) := by
          refine (Finset.sum_le_sum fun i _ => hDf (mf_pt (seq.R k) i)).trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (mf_sum_box_wt_le hRk1 (L * seq.R k)) hD_nn
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ ((seq.R k : ℝ) ^ 3)⁻¹)
        have hsimp : ((seq.R k : ℝ) ^ 3)⁻¹ * (D * (512 * (seq.R k : ℝ) ^ 3)) = D * 512 := by
          field_simp
        exact hmul.trans (le_of_eq hsimp)
      calc |a| * |∫ σ, X_box σ ∂(μ k)|
          ≤ |a| * (C_mean_all * (((seq.R k : ℝ) ^ 3)⁻¹ *
              ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), |f (pt (seq.R k) i)|)) :=
            mul_le_mul_of_nonneg_left hml1 (abs_nonneg a)
        _ ≤ |a| * (C_mean_all * (D * 512)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmesh_bd hC_mean_nn) (abs_nonneg a)
        _ = |a| * C_mean_all * (D * 512) := by ring
    -- Step D: exponentiate hlog_bd and combine with hmean_bd
    have hcent_pos : 0 < ∫ σ, Real.exp (a * X_box σ - ∫ τ, a * X_box τ ∂(μ k)) ∂(μ k) := by
      let F_val : SpinConfig ↥(mf_box (L * seq.R k)) → ℝ := fun τ =>
        a * ((seq.S k)⁻¹ * ∑ i : ↥(mf_box (L * seq.R k)), f (mf_pt (seq.R k) i.1) * spinVal (τ i)) -
          ∫ τ', a * X_box τ' ∂(μ k)
      let B : ℝ := ∑ τ : SpinConfig ↥(mf_box (L * seq.R k)), |F_val τ|
      have hfun : (fun σ => Real.exp (a * X_box σ - ∫ τ, a * X_box τ ∂(μ k))) =
          fun σ => Real.exp (F_val (fun v => σ v.1)) := funext fun σ => by
        simp only [F_val, X_box]; congr 4; exact (Finset.sum_coe_sort _ _).symm
      rw [hfun]
      have hmono := MeasureTheory.integral_mono
        (MeasureTheory.integrable_const (Real.exp (-B)))
        (mf_integrable_cyl_fn (μ k) (mf_box (L * seq.R k)) (fun τ => Real.exp (F_val τ)))
        (fun σ => Real.exp_le_exp.mpr <| by
          have habs : |F_val (fun v => σ v.1)| ≤ B :=
            Finset.single_le_sum (f := fun τ => |F_val τ|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
          linarith [(abs_le.mp habs).1])
      simp only [MeasureTheory.integral_const, smul_eq_mul, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_mul] at hmono
      exact lt_of_lt_of_le (Real.exp_pos _) hmono
    have hcent_le : ∫ σ, Real.exp (a * X_box σ - ∫ τ, a * X_box τ ∂(μ k)) ∂(μ k) ≤
        Real.exp ((a ^ 2 * D ^ 2 / (2 * c_S ^ 2)) * M_K) := by
      rw [← Real.exp_log hcent_pos]
      exact Real.exp_le_exp.mpr hlog_bd
    have hsplit : ∫ σ, Real.exp (a * X_box σ) ∂(μ k) =
        Real.exp (∫ τ, a * X_box τ ∂(μ k)) *
          ∫ σ, Real.exp (a * X_box σ - ∫ τ, a * X_box τ ∂(μ k)) ∂(μ k) := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext σ
      rw [← Real.exp_add]
      congr 1; ring
    rw [hsplit, Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr hmean_bd) hcent_le hcent_pos.le (Real.exp_pos _).le
  -- 1e. a.e. linearity on IsTest from C's (a) degree-2 joint moments
  have hae_lin : ∀ (a b : ℝ) (g1 g2 : (ℝ × ℝ × ℝ) → ℝ), IsTest g1 → IsTest g2 →
      (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * g1 x + b * g2 x)) =ᵐ[P]
        (fun ω => a * ω g1 + b * ω g2) :=
    mf_ae_linear_of_joint_moments μ P IsTest
      (fun a b g1 g2 hg1 hg2 => ⟨(hg1.1.const_smul a).add (hg2.1.const_smul b),
        (hg1.2.mul_left).add (hg2.2.mul_left)⟩)
      (fun _ hg => hg.2) hCa_mom hCb_exp
  -- 1f. Extend from compactly supported smooth tests to all Schwartz tests
  obtain ⟨X_bar, hD_aem, hD_agree, hD_lin, hD_char, hD_mom, hD_bounds, hD_eucl⟩ :=
    hD23 Δ C_K3 C_proxy C_var c_mean seq.R seq.S μ P
      hΔ.1 hΔ.2 hC_K3_nn hC_proxy_nn hC_var_nn hR_ge1 seq.R_tendsto seq.S_pos
      (fun k L f => (hK3_and_mean k L f).1)
      hexp_box
      hae_lin
      (fun d g hg t => by
        have h1 := hCa_char d (fun l => (g l : (ℝ × ℝ × ℝ) → ℝ))
          (fun l => ⟨(g l).smooth', hg l⟩) t
        refine h1.congr fun k => ?_
        congr 1; ext σ; congr 2; congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1; simp only [smearInf]
        congr 1
        exact mf_finsum_eq_tsum_of_compact (seq.R k) (hR_ge1 k) (g l) (hg l) σ)
      (fun g hg =>
        have hgt : IsTest g := ⟨g.smooth', hg⟩
        ⟨hCb_proxy g hgt, hCb_var g hgt, hCc_mean g hgt⟩)
      (fun T hT g hg => by
        have hgt : IsTest g := ⟨g.smooth', hg⟩
        have hmeas_eval : Measurable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ =>
            Complex.exp (Complex.I * (ω g : ℂ))) :=
          Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply _)))
        rcases hT with ⟨a, rfl⟩ | rfl | ⟨O, hO1, hO2, rfl⟩
        · have hmp := hCd_trans a
          have heq := MeasureTheory.integral_map (μ := P)
            (hmp.measurable.aemeasurable (μ := P))
            (hmeas_eval.aestronglyMeasurable (μ := MeasureTheory.Measure.map (transΩ a) P))
          rw [hmp.map_eq] at heq
          exact heq.symm
        · have heq := MeasureTheory.integral_map (μ := P)
            (hCd_refl.measurable.aemeasurable (μ := P))
            (hmeas_eval.aestronglyMeasurable (μ := MeasureTheory.Measure.map ϑ P))
          rw [hCd_refl.map_eq] at heq
          exact heq.symm
        · exact hCd_rot O hO1 hO2 g hgt)
  -- =========================================================================
  -- STEP 2: Derive (J4a) `eq:stable` from (5) and prove printed Theorem 3.1 (PART II)
  -- =========================================================================
  have hJ4a_eq_stable :
      ∀ δ : ℝ, 0 < δ → ∃ (c_δ : ℝ) (k_δ : ℕ), 0 < c_δ ∧
        ∀ k ≥ k_δ, ∀ v : ℤ × ℤ × ℤ,
          let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
          1 ≤ d → (d : ℝ) ≤ c_δ * (seq.R k : ℝ) →
          0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d := by
    intro δ hδ
    cases reg with
    | thermal u =>
      obtain ⟨δ₀, hδ₀, hstab⟩ := h5_stable
      have hδ'_pos : 0 < min δ δ₀ := lt_min hδ hδ₀
      obtain ⟨c_N, k_δ, hc_N, hk_N⟩ := hstab (min δ δ₀) hδ'_pos (min_le_right δ δ₀)
      refine ⟨c_N / 4, k_δ, by positivity, ?_⟩
      intro k hk v d hd1 hdle
      obtain ⟨N, hN_ge, hN_bd⟩ := hk_N k hk
      have hreg := seq.β_regime.1 k
      have hξ_pos : 0 < seq.ξ k := hreg.2.2.2.1
      have hR_eq : seq.R k = Nat.floor (seq.ξ k + 1 / 2) := hreg.2.2.2.2.1
      have hR_le : (seq.R k : ℝ) ≤ seq.ξ k + 1 / 2 := by
        rw [hR_eq]; exact Nat.floor_le (by linarith)
      have hR3 : (3 : ℝ) ≤ (seq.R k : ℝ) := by exact_mod_cast seq.R_ge_three k
      have hR_le_2ξ : (seq.R k : ℝ) ≤ 2 * seq.ξ k := by linarith
      have hd_lt_N : (d : ℝ) < (N : ℝ) := by nlinarith
      have hdN : d < N := Nat.cast_lt.mp hd_lt_N
      obtain ⟨hlo, hhi⟩ := hN_bd v hd1 hdN
      have hAd_pos : 0 < A d := (hAs_pos d hd1).1
      exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right (min_le_left δ δ₀) hAd_pos.le)⟩
    | magnetic u hu =>
      refine ⟨1, 0, one_pos, ?_⟩
      intro k _ v d hd1 _
      rw [h5_stable k v, sub_self]
      have hAd_pos : 0 < A d := (hAs_pos d hd1).1
      exact ⟨le_rfl, mul_nonneg hδ.le hAd_pos.le⟩
  have hPartII := sec3_group2_closed_theorem31_from_J1_to_J7_proof m hm μ G_c G_β A
    ⟨hJ1_pos, hJ1_trans, hJ1_inv, hJ1_conv⟩
    ⟨fun v => (hGc_props v).1, fun k n h_ext =>
      ⟨fun i j => ⟨((hcov_dss k n h_ext).1 i j).1, ((hcov_dss k n h_ext).1 i j).2.1⟩,
       (hcov_dss k n h_ext).2⟩⟩
    ⟨c_G, C_G, c_A, C_A, p_minus, p_plus, c_s, C_s, c_S, C_S,
      hc_G, hC_G, hc_A, hC_A, hpm, hpmp, hpp, hc_s, hC_s, hc_S, hC_S,
      hAs_pos, hGc_bd, hA_rat, fun d hd => hsr_bd d d hd, hs_bd, hS_all⟩
    hJ4a_eq_stable h6_lem23 h7_huang ⟨C_22, c_22, k₂, hC_22, hc_22, h22_all⟩ hCg
  -- =========================================================================
  -- STEP 3: Derive Gibbs DLR, finite-volume marginals, and b = 1 mixing for Section 4
  -- =========================================================================
  obtain ⟨hI1, hI2, hI4⟩ := sec4_connectorE_J1_and_thm31_to_I1_I2_I4_proof m hm μ
    ⟨hJ1_pos, hJ1_conv⟩ hPartII
  -- =========================================================================
  -- STEP 4: Prove Theorem 4.1 and Lemmas 4.2–4.4 on concrete 3D Ising torus spectra (PART III)
  -- =========================================================================
  have hPartIII := sec4_groups3_and_4_closed_from_gibbs_huang_and_thm31_proof m hm μ
    hI1 hI2 h8_I3 hI4
  -- =========================================================================
  -- STEP 5: Pack ONE shared (μ, P, X_bar, H_OS, S_semi, m) for Parts I, II, III!
  -- =========================================================================
  refine ⟨μ, hμ_prob, P, hP_prob, X_bar, H_OS, hNorm, hInner, hComp, ι, S_semi, m, hJ1_conv, ?_, hPartII, hPartIII⟩
  exact ⟨hD_aem, hD_agree, hD_lin, hD_char, hD_mom,
    ⟨C_proxy, C_var, c_mean, hC_proxy_nn, hC_var_nn, hD_bounds⟩,
    hD_eucl, hCd_refl, hCd_trans, hCe, hCf⟩

/-! ### Public unified main theorem (Theorems 2.1, 3.1, 4.1 and Lemmas 4.2–4.4 from cited inputs only) -/

-- The statement names unused binders `k` in the types of `freeCubeWithField`,
-- `freeCubeModel`, `smearInf`, `smearSchwartz`, and `smearXi`.
set_option linter.unusedVariables false in
/-- **Main Results (Theorems 2.1, 3.1, 4.1 and Lemmas 4.2–4.4 from cited inputs only).**
For a single scaling sequence `seq` in either regime (`thermal` or `magnetic`), from cited inputs
alone (zero intermediate results of this paper as premises), proves all six numbered results for
ONE shared `(μ, P, X_bar, H_OS, S_semi, m)`:

- **Part I (Theorem 2.1, all Schwartz tests):** a.s.-linear random field `X_bar` over Mathlib's
 `SchwartzMap (ℝ × ℝ × ℝ) ℝ` on `(Ω, P)`, convergence of all joint characteristic functions and
 all joint moments of finitely many Schwartz tests, exponential integrability, continuum proxy
 `(2.1)`, variance bound `(2.2)`, constant mean density, Euclidean invariance (`transΩ`, `ϑ`,
 `SO(3)`), non-Gaussianity (`κ₄ ≠ 0`), and the concrete OS–GNS Hilbert space, semigroup `S_semi`,
 and sharp spectral gap `0 < m < ∞`.
 *(Scope note: Lean proves convergence of all joint characteristic functions and moments of
 finitely many Schwartz tests; the step from there to convergence in law on `S'(ℝ³)` is not
 part of this theorem. It is proved in `Proofs/Wave11Thm21SDistLaw.lean` from Lévy's continuity theorem
 on `S'(ℝ³)`, which is a cited input.)*
- **Part II (Theorem 3.1):** exponential mixing for every `b > 0`, every `0 < ν < m`, and every
 finite or infinite measurable exterior event `D`, with both event probabilities positive.
- **Part III (Theorem 4.1, Lemma 4.2, Lemma 4.3, Lemma 4.4):** concrete 3D Ising torus spectra for
 the exact same `μ` and `m`.
 *(Note on Lemma 4.2 placement: every bulk center `x ∈ ℤ³` is covered; in the cylinder and
 periodic cube the box sits at one canonical centered placement; other placements follow by torus
 translation.)*

The conclusion has no clause that `μ k` is the infinite-volume limit of the Ising models on the free
cubes. `main_results_all_10_from_cited_inputs_Froehlich_and_SNAG` states it in `PART I-0`.

**Cited inputs and parameters:**
- `hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4`: critical spin dimension (`[Huang]`).
- `G_c`, `G_β`, `A` and the fields `χ`, `ξ`, `s_scale` of `seq` are parameters; the cited facts
 hold for the physical ones.
- `(1)`: `[DSS, Thm 1.1]`, Griffiths, `[ADS]` (uniqueness is proved in Lean).
- `(2)`: `[DSS, Cor. 1.3]` and Griffiths (passage to `μ_k` is proved in Lean).
- `(3)`: `[Therm, (1.3)–(1.5)]`, `[Mag, Section 2]`.
- `(4)`: `[Huang, Thm 1.1]` (step to `|f|` proved in Lean); thermal: `[Hot, Thm 1.1, Prop. 3.3,
 Thm 7.1, (8.1)]` (stated in units of `R ≍ N`, where `[Hot]` prints `χ ≍ N³ A_N` and `N ≍ ξ`)
 plus the Bochner–Minlos continuity theorem (continuity at `0` proved in Lean); magnetic:
 `[Mag, Thms 1.1 and 1.2, (2.3)]` and the proof of Thm 1.1 for the fourth cumulant.
- `(5)`: thermal: `[Hot, Prop. 3.3 and Thm 7.1]` with stability as in `[Therm, (1.5)]` (our display
 `eq:stable` is derived in Lean); magnetic: `β_k = β_c`, so `G_{β,k} = G_c`.
- `(6)`: `[Therm, Lemma 2.3]` (restoring the field is proved in Lean).
- `(7)`, `(8)`: `[Huang, Cor. 14.10]`. -/
theorem main_results_thm21_thm31_thm41_lem42_43_44_from_cited_inputs_proof
    (reg : Regime) (seq : RegimeSequence reg)
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (A : ℕ → ℝ) :
    -- Shared concrete geometric & functional primitives
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      (cubePts c r).filter (fun y =>
        |y.1 - c.1| = (r : ℤ) ∨ |y.2.1 - c.2.1| = (r : ℤ) ∨ |y.2.2 - c.2.2| = (r : ℤ))
    let freeCubeGen : ∀ (n : ℕ) (β : ℝ), 0 ≤ β → (↥(cubePts (0, 0, 0) n) → ℝ) →
        FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun _ β hβ h_ext =>
      { J := fun u v =>
          if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
          then β else 0
        h := h_ext
        J_symm := fun u v =>
          congrArg (fun z : ℤ => if z = 1 then β else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
              (abs_sub_comm u.1.2.2 v.1.2.2))
        J_nonneg := fun _ _ => ite_nonneg hβ le_rfl
        J_diag := fun u =>
          (congrArg (fun z : ℤ => if z = 1 then β else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
              ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
            (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
    let freeCubeWithField : ∀ (k n : ℕ), (↥(cubePts (0, 0, 0) n) → ℝ) →
        FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun k n h_ext => freeCubeGen n (seq.β k) (seq.β_pos k).le h_ext
    let freeCubeModel : ∀ (k n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun k n => freeCubeWithField k n (fun _ => seq.h k)
    let condCov : ∀ {V : Type} [Fintype V] [DecidableEq V], FiniteIsingModel V →
        (C : Finset V) → SpinConfig C → (SpinConfig V → ℝ) → (SpinConfig V → ℝ) → ℝ :=
      fun M' C τ f g =>
        M'.condExpect C τ (fun σ => (f σ - M'.condExpect C τ f) * (g σ - M'.condExpect C τ g))
    let lift : ∀ (n : ℕ), Finset (ℤ × ℤ × ℤ) → Finset ↥(cubePts (0, 0, 0) n) :=
      fun _ B => Finset.univ.filter (fun v => v.1 ∈ B)
    let pmDiff : ∀ (β : ℝ), 0 ≤ β → ℝ → ∀ (n : ℕ) (v : ℤ × ℤ × ℤ),
        v ∈ cubePts (0, 0, 0) (n + 1) → ℝ := fun β hβ h_val n v hv1 =>
      let M := freeCubeGen (n + 1) β hβ (fun _ => h_val)
      let F_bd := lift (n + 1) (cubeFaces (0, 0, 0) (n + 1))
      M.condExpect F_bd (fun _ => true) (fun σ => spinVal (σ ⟨v, hv1⟩)) -
      M.condExpect F_bd (fun _ => false) (fun σ => spinVal (σ ⟨v, hv1⟩))
    let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
      Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
        ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
    let sqNorm : (ℤ × ℤ × ℤ) → ℝ := fun v =>
      (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2 : ℝ) ^ 2
    let norm3 : (ℝ × ℝ × ℝ) → ℝ := fun x => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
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
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    let pt : ℕ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let ptReal : ℝ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun L i =>
      ((i.1 : ℝ) / L, (i.2.1 : ℝ) / L, (i.2.2 : ℝ) / L)
    let smearInf : ∀ (k : ℕ), ((ℝ × ℝ × ℝ) → ℝ) → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k f σ =>
      (seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    let smearSchwartz : ∀ (k : ℕ), SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ :=
      fun k f σ => (seq.S k)⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    -- =========================================================================
    -- CITED INPUTS ONLY (zero of our own intermediate arguments!)
    -- =========================================================================
    -- (1) [DSS, Thm 1.1], Griffiths, and [ADS]: vanishing boundary-pin magnetization difference
    ((∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)),
        pmDiff (seq.β k) (seq.β_pos k).le (seq.h k) n v hv1 ≤
          pmDiff (seq.β k) (seq.β_pos k).le 0 n v hv1) ∧
      (∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)),
        pmDiff (seq.β k) (seq.β_pos k).le 0 n v hv1 ≤
          pmDiff seq.β_c seq.hβc.le 0 n v hv1) ∧
      (∀ v : ℤ × ℤ × ℤ, ∃ m_seq : ℕ → ℝ, Filter.Tendsto m_seq Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, v ∈ cubePts (0, 0, 0) n → ∀ hv1 : v ∈ cubePts (0, 0, 0) (n + 1),
          pmDiff seq.β_c seq.hβc.le 0 n v hv1 ≤ 2 * m_seq n)) →
    -- (2) [DSS, Cor. 1.3]: `0 ≤ Cov ≤ G_c` (unpinned & after any pins) and `Cov ≤ G_β k` in EVERY external field
    ((∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧ G_c (-v) = G_c v) ∧
      (∀ (k n : ℕ) (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
        let M := freeCubeWithField k n h_ext
        (∀ i j : ↥(cubePts (0, 0, 0) n),
          0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1) ∧
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_β k (i.1 - j.1)) ∧
        (∀ (C : Finset ↥(cubePts (0, 0, 0) n)) (τ : SpinConfig C)
          (i j : ↥(cubePts (0, 0, 0) n)),
          0 ≤ condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1)))) →
    -- (3) Scales (`[Huang]`, cited earlier papers of the same author `[Mag §2]` and `[Therm (1.3)-(1.5)]`) + upper bounds on finite Gaussian sums by `s_r²`
    (∃ (c_G C_G c_A C_A p_minus p_plus c_s C_s : ℝ),
      0 < c_G ∧ 0 < C_G ∧ 0 < c_A ∧ 0 < C_A ∧
      0 < p_minus ∧ p_minus ≤ p_plus ∧ p_plus < 3 / 2 ∧
      0 < c_s ∧ 0 < C_s ∧
      (∀ l : ℕ, 1 ≤ l → 0 < A l ∧ 0 < seq.s_scale l) ∧
      (∀ v : ℤ × ℤ × ℤ,
        let d := max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))
        c_G * A d ≤ G_c v ∧ G_c v ≤ C_G * A d) ∧
      (∀ l L : ℕ, 1 ≤ l → l ≤ L →
        c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
        A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) ∧
      (∀ (r N : ℕ), 1 ≤ r →
        (∑ i ∈ cubePts (0, 0, 0) N, ∑ j ∈ cubePts (0, 0, 0) N,
          Real.exp (-((sqNorm i + sqNorm j) / (r : ℝ) ^ 2)) * G_c (i - j)) ≤
            (seq.s_scale r) ^ 2) ∧
      (∀ l : ℕ, 1 ≤ l →
        c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
        seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l))) →
    -- (4) [Huang, Theorem 1.1] + regime-specific `[Hot]` (+ Bochner–Minlos) or `[Mag]`
    (∃ (C_crit c_Φ : ℝ)
      (P_Φ : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P_Φ),
      0 ≤ C_crit ∧ 0 < c_Φ ∧
      (∀ g : (ℝ × ℝ × ℝ) → ℝ, IsTest g → (∀ x, 0 ≤ g x) →
        ∀ L : ℕ, (∀ x : ℝ × ℝ × ℝ, (L : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
          Filter.Tendsto (fun k =>
            (1 / (seq.s_scale (seq.R k)) ^ 2) *
              ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), ∑ j ∈ cubePts (0, 0, 0) (L * seq.R k),
                g (pt (seq.R k) i) * g (pt (seq.R k) j) * G_c (i - j))
            Filter.atTop (nhds (C_crit * I_cont g))) ∧
      (∀ f, IsTest f → (∫ ω, ω f ∂P_Φ) = 0) ∧
      (∀ f g, IsTest f → IsTest g →
        (∫ ω, ω f * ω g ∂P_Φ) =
          c_Φ * ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), f p.1 * g p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume) ∧
      (∀ f, IsTest f → (∀ x, 0 ≤ f x) → (∃ x, 0 < f x) →
        let a2 := ∫ ω, (ω f) ^ 2 ∂P_Φ
        let a4 := ∫ ω, (ω f) ^ 4 ∂P_Φ
        a4 - 3 * a2 ^ 2 < 0) ∧
      (match reg with
      | .thermal _ =>
        -- `[Hot, Prop. 3.3, Thm 7.1, (8.1)]` (cited earlier paper of the same author)
        (∃ (c_χ C_χ C_hot c_hot : ℝ) (k₂ : ℕ),
          0 < c_χ ∧ 0 < C_χ ∧ 0 < C_hot ∧ 0 < c_hot ∧
          (∀ (k : ℕ) (S_box : Finset (ℤ × ℤ × ℤ)), ∑ v ∈ S_box, G_β k v ≤ seq.χ k) ∧
          (∀ k ≥ k₂,
            c_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ≤ seq.χ k ∧
            seq.χ k ≤ C_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ∧
            ∀ v : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist v 0 →
              G_β k v ≤ C_hot * A (seq.R k) * Real.exp (-c_hot * (eucDist v 0 / (seq.R k : ℝ))))) ∧
        -- `[Hot, Theorem 1.1]` (cited earlier paper of the same author, in units of `ξ` + short-distance `b^Δ X⁰(f_b) → c_sd Φ(f)`)
        (∃ (P₀ : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
          (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P₀)
          (c_sd : ℝ),
          0 < c_sd ∧
          (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
            (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P₀]
              (fun ω => a * ω f + b * ω g)) ∧
          (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 →
            ∀ f, IsTest f →
              (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P₀) =
                ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀) ∧
          (∀ (μ0 : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
            (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ0 k)) →
            (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
              ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
                ∀ (τ : SpinConfig ↥S),
                  Filter.Tendsto (fun n =>
                    if hS : S ⊆ cubePts (0, 0, 0) n then
                      ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                          ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                        (freeCubeWithField k n (fun _ => 0)).prob σ
                    else 0)
                    Filter.atTop (nhds ((μ0 k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) →
            ∀ f, IsTest f →
              let smearXi : ∀ k : ℕ, ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k σ =>
                (Real.sqrt (seq.χ k * (seq.ξ k) ^ 3))⁻¹ *
                  ∑ᶠ i : ℤ × ℤ × ℤ, f (ptReal (seq.ξ k) i) * spinVal (σ i)
              Filter.Tendsto
                (fun k => ∫ σ, Complex.exp (Complex.I * (smearXi k σ : ℂ)) ∂(μ0 k))
                Filter.atTop (nhds (∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀))) ∧
          (∀ f, IsTest f → ∀ (b : ℕ → ℝ), (∀ n, 0 < b n) → Filter.Tendsto b Filter.atTop (nhds 0) →
            let fb : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun n x =>
              (b n) ^ (-3 : ℤ) * f (x.1 / b n, x.2.1 / b n, x.2.2 / b n)
            Filter.Tendsto
              (fun n => ∫ ω, Complex.exp (Complex.I * (((b n) ^ Δ * ω (fb n) : ℝ) : ℂ)) ∂P₀)
              Filter.atTop
              (nhds (∫ ω, Complex.exp (Complex.I * ((c_sd * ω f : ℝ) : ℂ)) ∂P_Φ)))) ∧
        -- Named outside input: Bochner–Minlos continuity theorem with continuity at 0
        (∀ (φ_lim : ((ℝ × ℝ × ℝ) → ℝ) → ℂ)
          (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
          (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)) →
          (∀ f, IsTest f → Filter.Tendsto
            (fun k => ∫ σ, Complex.exp (Complex.I * (smearInf k f σ : ℂ)) ∂(μ k))
            Filter.atTop (nhds (φ_lim f))) →
          (∃ C : ℝ, ∀ f, IsTest f →
            ‖φ_lim f - 1‖ ≤ C * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
              ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume)) →
          ∃ (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
            (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P),
            (∀ f, ¬ IsTest f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧
            (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
                (fun ω => a * ω f + b * ω g)) ∧
            (∀ f, IsTest f → ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P = φ_lim f))
      | .magnetic _ _ =>
        -- `[Mag, Theorems 1.1 & 1.2, (1.3), (2.3), proof of Theorem 1.1]` (cited earlier paper of the same author)
        (∀ (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
          (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)) →
          (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
            ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
              ∀ (τ : SpinConfig ↥S),
                Filter.Tendsto (fun n =>
                  if hS : S ⊆ cubePts (0, 0, 0) n then
                    ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                        ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                      (freeCubeModel k n).prob σ
                  else 0)
                  Filter.atTop (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) →
          (∃ (C_mag c_mag c_lo : ℝ) (k₂ : ℕ),
            0 < C_mag ∧ 0 < c_mag ∧ 0 < c_lo ∧
            ∀ k ≥ k₂,
              (∀ i : ℤ × ℤ × ℤ,
                |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_mag * seq.S k / (seq.R k : ℝ) ^ 3) ∧
              (∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist i j →
                4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                  (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤
                  C_mag * A (seq.R k) * Real.exp (-c_mag * (eucDist i j / (seq.R k : ℝ)))) ∧
              (∀ i j : ℤ × ℤ × ℤ,
                norm3 (pt (seq.R k) i - (0, 0, -2)) ≤ 1 / 2 →
                norm3 (pt (seq.R k) j - (0, 0, 2)) ≤ 1 / 2 →
                c_lo * A (seq.R k) ≤
                  4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                    (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal))) ∧
          (∃ (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
            (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P),
            (∀ f, ¬ IsTest f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧
            (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
                (fun ω => a * ω f + b * ω g)) ∧
            (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
              ∀ t : Fin d → ℝ,
                Filter.Tendsto
                  (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearInf k (g l) σ : ℝ) : ℂ)) ∂(μ k))
                  Filter.atTop
                  (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) ∧
            (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 →
              ∀ f, IsTest f →
                (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P) =
                  ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P) ∧
            (∃ f_ng, IsTest f_ng ∧
              let a1 := ∫ ω, ω f_ng ∂P
              let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
              let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
              let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
              a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0))))) →
    -- (5) Thermal: [Hot, Prop. 3.3 and Thm 7.1], with stability as in [Therm, (1.5)]: at every small
    -- tolerance the first loss N is at least a constant times ξ. Magnetic axis: β_k = β_c.
    (match reg with
     | .thermal _ =>
       ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
         ∃ (c_N : ℝ) (k_δ : ℕ), 0 < c_N ∧
           ∀ k ≥ k_δ, ∃ N : ℕ, c_N * seq.ξ k ≤ (N : ℝ) ∧
             ∀ v : ℤ × ℤ × ℤ,
               let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
               1 ≤ d → d < N → 0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d
     | .magnetic _ _ => ∀ (k : ℕ) (v : ℤ × ℤ × ℤ), G_β k v = G_c v) →
    -- (6) `[Therm, Lemma 2.3]` as printed (cited earlier paper of the same author)
    (∃ L : ℕ, 1 ≤ L ∧
      ∀ a₀ : ℝ, 0 < a₀ → ∃ (δ K M_win : ℝ), 0 < δ ∧ 0 < K ∧ 1 ≤ M_win ∧
        ∀ (k n a : ℕ) (z : ℤ × ℤ × ℤ), 1 ≤ a →
          (∀ v : ℤ × ℤ × ℤ,
            let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
            1 ≤ d → (d : ℝ) ≤ M_win * ((L * a : ℕ) : ℝ) →
            0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d) →
          cubePts z (4 * L * a) ⊆ cubePts (0, 0, 0) n →
          ∀ (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
            (∀ v : ↥(cubePts (0, 0, 0) n), v.1 ∈ cubePts z (L * a) → h_ext v = 0) →
            let M₀ := freeCubeWithField k n h_ext
            let B : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z a)
            let LB : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z (L * a))
            let Z_B : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ :=
              fun σ => (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt (A a))
            ∀ F : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ, Monotone F →
              (∀ σ₁ σ₂, (∀ v, v ∉ LB → σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
              M₀.pinOsc F B ≤ a₀ * M₀.pinOsc F LB + K * M₀.cov F Z_B) →
    -- (7) `[Huang, Corollary 14.10]` general ratio bound `κ ↦ c_H κ` on `M_{k,n}`
    (∃ c_H : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → 1 ≤ c_H κ) ∧
      ∀ (k n : ℕ) (κ : ℝ), 0 < κ →
        let M := freeCubeModel k n
        ∀ (D S : Finset ↥(cubePts (0, 0, 0) n)), Disjoint D S →
          (∀ u ∈ D, ∀ u' ∈ D, ∀ x ∈ D, ∀ y ∈ S, eucDist u.1 u'.1 ≤ κ * eucDist x.1 y.1) →
          ∀ (e : Bool) (η : SpinConfig S),
            M.condExpect S η
              (fun σ => if ∀ v : D, σ v.1 = e then
                (∑ ρ' ∈ pinConfigs D (fun _ => e), M.prob ρ')⁻¹ else 0) ≤ c_H κ) →
    -- (8) `[Huang, Corollary 14.10]` two-sided pinned ratio bound on `Q_{4 R_k}(0)` (`(I3)` of `#139`)
    (let freeCubeAt : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ), FiniteIsingModel ↥(cubePts x r) := fun k _ _ =>
       { J := fun u v =>
           if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
           then seq.β k else 0
         h := fun _ => seq.h k
         J_symm := fun u v =>
           congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b)
               (congrArg₂ (fun a b : ℤ => a + b)
                 (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
               (abs_sub_comm u.1.2.2 v.1.2.2))
         J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
         J_diag := fun u =>
           (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b)
               (congrArg₂ (fun a b : ℤ => a + b)
                 ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                 ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
               ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
             (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
     ∃ (c_lo c_hi : ℝ) (k_H : ℕ), 0 < c_lo ∧ 0 < c_hi ∧
       ∀ k : ℕ, k_H ≤ k →
         let M4 := freeCubeAt k (0, 0, 0) (4 * seq.R k)
         let S : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k)) :=
           (Finset.univ : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))).filter
             (fun u => u.1 ∈ cubeFaces (0, 0, 0) (4 * seq.R k))
         ∀ (D C : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))),
           D.Nonempty → (∀ u ∈ D, u.1 ∈ cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
           ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
             let indD : SpinConfig ↥(cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
               fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
             let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
             c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧
             M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD) →
    -- =========================================================================
    -- UNIFIED CONCLUSIONS FOR ONE SHARED (μ, P, H_OS, S_semi, m, X_bar):
    -- I. Theorem 2.1 (all Schwartz tests + OS-GNS Hilbert space, semigroup, sharp gap m)
    -- II. Theorem 3.1 (all b > 0, all 0 < ν < m, finite & infinite measurable exteriors)
    -- III. Theorem 4.1, Lemma 4.2, Lemma 4.3, and Lemma 4.4 (concrete 3D Ising torus spectra)
    -- =========================================================================
    ∃ (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
      (_ : ∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k))
      (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P)
      (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
      (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
      (_ : CompleteSpace H_OS)
      (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
      (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
      (m : ℝ),
      -- PART I: Theorem 2.1 (all Schwartz tests, exponential integrability, symmetries, non-Gaussianity, sharp gap `m`)
      ((∀ f, AEMeasurable (X_bar f) P) ∧
        (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
          HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
          X_bar f =ᵐ[P] (fun ω => ω f)) ∧
        (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) ∧
        (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
          Filter.Tendsto
            (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearSchwartz k (g l) σ : ℝ) : ℂ)) ∂(μ k))
            Filter.atTop
            (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P))) ∧
        (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          Filter.Tendsto
            (fun k => ∫ σ, ∏ l : Fin d, smearSchwartz k (g l) σ ∂(μ k))
            Filter.atTop
            (nhds (∫ ω, ∏ l : Fin d, X_bar (g l) ω ∂P))) ∧
        (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧
          ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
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
              ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P) ∧
        @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
          MeasurableSpace.pi MeasurableSpace.pi ϑ P P ∧
        (∀ a : ℝ × ℝ × ℝ,
          @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
            MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) ∧
        (∃ f_ng, IsTest f_ng ∧
          let a1 := ∫ ω, ω f_ng ∂P
          let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
          let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
          let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
          a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0) ∧
        (let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
            (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
            (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
            ∀ ω, G ω = F (fun l => ω (f l))}
         let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
         let oneVec : H_OS := ι (fun _ => (1 : ℂ))
         let iVec : H_OS := ι (fun _ => Complex.I)
         let Centered : Set H_OS :=
          {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
         let R_centered : Set ℝ :=
          {r : ℝ | ∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t → ‖S_semi t v‖ ≤ Real.exp (-r * t) * ‖v‖}
         let R_linear : Set ℝ :=
          {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
            ‖S_semi t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
         closure (ι '' 𝒜_cyl) = Set.univ ∧
         (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
           @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) ∧
         S_semi 0 = ContinuousLinearMap.id ℝ H_OS ∧
         (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S_semi t u)) ∧
         (∀ u : H_OS, ContinuousOn (fun t : ℝ => S_semi t u) (Set.Ici 0)) ∧
         0 < m ∧ BddAbove R_centered ∧ m = sSup R_centered ∧
         (∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t →
           ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖ ∧
           @inner ℝ H_OS _ v (S_semi t v) ≤ Real.exp (-m * t) * ‖v‖ ^ 2) ∧
         (∀ u : H_OS, (∃ t : ℝ, 0 < t ∧ S_semi t u = u) → ∃ a b : ℝ, u = a • oneVec + b • iVec) ∧
         BddAbove R_linear ∧ sSup R_linear = m)) ∧
      -- PART II: Theorem 3.1 (every `b > 0`, every `0 < ν < m`, finite or infinite measurable exterior `D`)
      (let EventB_b : ℝ → ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun b R x =>
         {A | ∃ Af : Finset (SpinConfig ↥(cubePts x (Nat.ceil (b * (R : ℝ))))),
           A = {σ | (fun v : ↥(cubePts x (Nat.ceil (b * (R : ℝ)))) => σ v.1) ∈ Af}}
       let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
         {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
           (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
             ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
           D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
       ∀ (b ν : ℝ), 0 < b → 0 < ν → ν < m →
         ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
           ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
             ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
               A ∈ EventB_b b (seq.R k) x →
               @MeasurableSet ((ℤ × ℤ × ℤ) → Bool)
                 (MeasurableSpace.generateFrom (FinCylU_Z3 (seq.R k) d x)) D →
               0 < (μ k A).toReal → 0 < (μ k D).toReal →
               0 < (μ k (A ∩ D)).toReal ∧
               |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
                 C * Real.exp (-ν * d)) ∧
      -- PART III: Theorem 4.1, Lemma 4.2, Lemma 4.3, and Lemma 4.4 (exact conclusion of `#139` for the SAME `μ` and `m`!)
      (∃ (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
            (torusConfig_card_pos seq k w1 w2 hw1 hw2))
        (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
        (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ),
        (∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
            (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2)) ∧
        (∃ K : ℕ, ∃ c : ℝ, ∃ w0 k0 : ℕ, 1 ≤ K ∧ 0 < c ∧
          ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2), w0 ≤ w → k0 ≤ k →
            let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
            lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
            ∀ t : ℝ, (lw : ℝ) ≤ t →
              0 ≤ (spec k w1 w2 hw1 hw2).traceAt t - 1 ∧
              (spec k w1 w2 hw1 hw2).traceAt t - 1 ≤ Real.exp (-c * t)) ∧
        (∀ γ : ℝ, 0 < γ → γ < m →
          ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
            (spec k w w hw hw).HasGapAtLeast γ) ∧
        (∀ y : ℝ, 0 < y → y < 2 * m →
          ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
            ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
              ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
                C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
        (∃ C c : ℝ, ∃ k0 w0 : ℕ, 0 < C ∧ 0 < c ∧
          ∀ (k w : ℕ), k0 ≤ k → ∀ (hw : max w0 100 ≤ w),
            let R := seq.R k
            let hw1 : 1 ≤ w :=
              Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w0 100) hw))
            letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
            let N : ℕ := w * R
            let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            let P_tr := markovKernelOfPerron (torusTransferMatrix w w R (seq.β k) (seq.h k))
              (perron k w w hw1 hw1) (perronVec k w w hw1 hw1)
            let π := stationaryLawOfPerron (perronVec k w w hw1 hw1)
            let r_A : ℕ := (7 * w * R) / 20
            let r_B : ℕ := (9 * w * R) / 20
            let k_off : ℕ := N - 2 * r_B - 2
            ∀ (x : ℤ × ℤ × ℤ) (f : SpinConfig ↥(cubePts x r_A) → ℝ) (B_f : ℝ),
              (∀ τ, |f τ| ≤ B_f) →
              let emb_A : ↥(cubePts x r_A) → TorusBox w w w R := fun u =>
                (((u.1.1 - x.1 : ℤ) : ZMod N),
                 ((u.1.2.1 - x.2.1 : ℤ) : ZMod N),
                 ((u.1.2.2 - x.2.2 : ℤ) : ZMod N))
              let emb_A_cyl : ↥(cubePts x r_A) → Fin N × TorusRow w w R := fun u =>
                (Fin.ofNat N (k_off + Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ))),
                 (((u.1.1 - x.1 : ℤ) : ZMod N), ((u.1.2.1 - x.2.1 : ℤ) : ZMod N)))
              let E_cyl : ℝ :=
                ∑ s : Fin N → SpinConfig (TorusRow w w R),
                  (π (s (Fin.ofNat N 0)) *
                    ∏ j : Fin (N - 1), P_tr (s (Fin.ofNat N j.1)) (s (Fin.ofNat N (j.1 + 1)))) *
                  f (fun u => s (emb_A_cyl u).1 (emb_A_cyl u).2)
              let E_cube : ℝ := M0.expect (fun σ => f (fun u => σ (emb_A u)))
              let E_bulk : ℝ :=
                ∑ τ : SpinConfig ↥(cubePts x r_A),
                  (μ k {σ | ∀ u : ↥(cubePts x r_A), σ u.1 = τ u}).toReal * f τ
              |E_cyl - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f ∧
              |E_cube - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f)) := by
  intro cubePts cubeFaces freeCubeGen freeCubeWithField freeCubeModel condCov lift pmDiff eucDist
    sqNorm norm3 IsTest IsPosTest refl3 trans3 matApply IsEuclMap ϑ transΩ τ K_cont I_cont pt
    ptReal smearInf smearSchwartz h1_bd h2_dss h3_scales h4_crit h5_stab h6_lem23 h7_huang h8_I3
  have hC := sec2_group1_closed_theorem21_from_cited_inputs_proof reg seq Δ hΔ G_c G_β A
    h1_bd
    ⟨h2_dss.1, fun k n h_ext i j => (h2_dss.2 k n h_ext).1 i j⟩
    h3_scales h4_crit
  obtain ⟨μ, hμ, P, hP, X_bar, H_OS, iN, iI, iC, ι, S_semi, m, _, hI, hII, hIII⟩ :=
    master_theoremF_from_group1_closing reg seq Δ hΔ G_c G_β A
      h2_dss h3_scales h5_stab h6_lem23 h7_huang h8_I3 hC
  exact ⟨μ, hμ, P, hP, X_bar, H_OS, iN, iI, iC, ι, S_semi, m, hI, hII, hIII⟩

end IsingStableParticles.Proofs
