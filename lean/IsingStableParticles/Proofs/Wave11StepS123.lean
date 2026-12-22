-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
-- Imported so that the normed structure on `ℂ` elaborates along the same instance path here as in
-- `Paper/Statements.lean`, which makes the two statement types syntactically identical.
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import IsingStableParticles.Proofs.SpectralApplication
import IsingStableParticles.Proofs.Wave11ScatSupport
import IsingStableParticles.Proofs.Wave11Step11A
import IsingStableParticles.Proofs.Wave11Step11BC
import IsingStableParticles.Proofs.Wave11Step11D
import IsingStableParticles.Proofs.Wave11Step12Lists
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# (Section 5.4), Statements S1, S2, S3: Cook limits, bosonic pairing, scattering maps

1. **String calculus** (`Str`, `jint`). A smeared string is an iterated integral with a fixed
 prefix list. It agrees with the joint integral over `Fin r → ℝ³` (`Dat.str_ofFn`). Letters
 that kill the vacuum annihilate a string from its right end (`str_right_zero`), an adjoint pair
 contracts there (`str_right_pair`), and the bra moves to the ket side (`Dat.inner_adj`).
2. **S1** (`Dat.cook`). The time derivative of a separated string is a sum of strings with one
 differentiated letter. Step 11D moves that letter to the right end at cost
 `O((1 + |t|)⁻²)`, where Step 12 gives zero.
3. **S2** (`Kl.wick`, `Kl.pairing`). A smooth partition of unity cuts every packet into pieces with
 small momentum boxes. Pieces that miss their mass shell vanish asymptotically
 (`Kl.off_lim`). The remaining pieces lie in one mass window, each is close in velocity to at
 most one piece of the other family, and induction on the length gives the permanent.
4. **S3** (`exists_W`, `Th.density`, `Th.scatter`). Symmetric tensors carry the permanent as Gram
 matrix, so S2 yields a contraction that is isometric on the closed span of the letter tensors.
 Statement 13b and the cutoffs `m ≤ mass ≤ b`, `b ↑ 2m`, show that this span contains every
 symmetric tensor over the one-particle region.
-/

namespace IsingStableParticles.Proofs

section

open MeasureTheory Filter Topology
open scoped BigOperators

/-! ### Letters and strings -/

private abbrev E3 : Type := ℝ × ℝ × ℝ

private abbrev Sch : Type := SchwartzMap (ℝ × ℝ × ℝ) ℂ

private instance haarR2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure

private instance haarE3 : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))).IsAddHaarMeasure

/-- An abstract letter: a block of tests and a time-dependent amplitude. -/
private structure Lt where
  B : List Sch
  a : ℝ → E3 → ℂ

/-- The conclusions of Step 11A for one amplitude. -/
private def Good (a : ℝ → E3 → ℂ) (lo hi : E3) : Prop :=
  (∀ t, Continuous (a t)) ∧
  (∃ (C : ℝ) (n : ℕ), ∀ t x, ‖a t x‖ ≤ C * (1 + |t|) ^ n) ∧
  (∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ t x,
    (¬ ∃ w ∈ Set.Icc (lo.1 - δ, lo.2.1 - δ, lo.2.2 - δ) (hi.1 + δ, hi.2.1 + δ, hi.2.2 + δ),
      x = t • w) → ‖a t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N)

private def Rg (x : Lt) (lo hi : E3) : Prop :=
  (∀ f ∈ x.B, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) ∧ Good x.a lo hi

private def Reg (x : Lt) : Prop := ∃ lo hi, Rg x lo hi

private def Spl (z : E3) : Prop := z.2.2 ^ 2 < z.1 ^ 2 + z.2.1 ^ 2

/-- Two letters with spacelike separated velocity boxes. -/
private def Sp (x y : Lt) : Prop :=
  ∃ lo hi lo' hi', Rg x lo hi ∧ Rg y lo' hi' ∧
    ∀ w ∈ Set.Icc lo hi, ∀ w' ∈ Set.Icc lo' hi', Spl (w - w')

private lemma Sp.left {x y : Lt} (h : Sp x y) : Reg x := by
  obtain ⟨lo, hi, _, _, h1, _⟩ := h; exact ⟨lo, hi, h1⟩

private lemma Sp.right {x y : Lt} (h : Sp x y) : Reg y := by
  obtain ⟨_, _, lo, hi, _, h1, _⟩ := h; exact ⟨lo, hi, h1⟩

private lemma Sp.symm {x y : Lt} (h : Sp x y) : Sp y x := by
  obtain ⟨lo, hi, lo', hi', h1, h2, h3⟩ := h
  refine ⟨lo', hi', lo, hi, h2, h1, fun w hw w' hw' => ?_⟩
  have := h3 w' hw' w hw
  simp only [Spl, Prod.fst_sub, Prod.snd_sub] at this ⊢
  nlinarith

/-- The basic data of the string calculus. -/
private structure Dat {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : List Sch → H) (T : E3 → Sch → Sch) (conjS : Sch → Sch) : Prop where
  hT : ∀ a f x, T a f x = f (x - a)
  hconj : ∀ f x, conjS f x = star (f x)
  hlin : ∀ (P Q : List Sch) (a b : ℂ) (f g : Sch),
    Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q)
  hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List Sch, L.length = n →
    ‖Φ L‖ ≤ C * (L.map (fun f => ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
      SchwartzMap.seminorm ℂ i j f)).prod
  hshift : ∀ (f : Sch) (P Q : List Sch),
    @inner ℂ H _ (Φ P) (Φ (f :: Q)) = @inner ℂ H _ (Φ (conjS f :: P)) (Φ Q)
  hloc : ∀ (P Q : List Sch) (f g : Sch),
    (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
      (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
    Φ (P ++ f :: g :: Q) = Φ (P ++ g :: f :: Q)

/-- Iterated smeared string with a fixed prefix. -/
private noncomputable def Str {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : List Sch → H) (T : E3 → Sch → Sch) (t : ℝ) : List Sch → List Lt → H
  | L, [] => Φ L
  | L, x :: w => ∫ y : E3, x.a t y • Str Φ T t (L ++ x.B.map (T y)) w

/-- Joint integrand of a smeared string with a fixed prefix. -/
private noncomputable def jint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : List Sch → H) (T : E3 → Sch → Sch) (L : List Sch) {r : ℕ} (l : Fin r → Lt) (t : ℝ)
    (x : Fin r → E3) : H :=
  (∏ j, (l j).a t (x j)) • Φ (L ++ (List.ofFn fun j => (l j).B.map (T (x j))).flatten)

/-! ### Amplitudes at bounded times -/

private lemma Good.local_decay {a : ℝ → E3 → ℂ} {lo hi : E3} (h : Good a lo hi) (R : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |t| ≤ R → ∀ x, ‖a t x‖ ≤ C / (1 + ‖x‖) ^ N := by
  obtain ⟨-, ⟨C₀, n, hC₀⟩, h3⟩ := h
  obtain ⟨C₁, hC₁⟩ := h3 1 N one_pos
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := ((lo.1 - 1, lo.2.1 - 1, lo.2.2 - 1) : E3))
    (b := ((hi.1 + 1, hi.2.1 + 1, hi.2.2 + 1) : E3))).isBounded.exists_norm_le
  refine ⟨|C₀| * (1 + |R|) ^ n * (1 + |R| * |M|) ^ N + |C₁|, by positivity, fun t ht x => ?_⟩
  have htR : |t| ≤ |R| := ht.trans (le_abs_self R)
  have hx : (0 : ℝ) < (1 + ‖x‖) ^ N := by positivity
  by_cases hw : ∃ w ∈ Set.Icc ((lo.1 - 1, lo.2.1 - 1, lo.2.2 - 1) : E3)
      (hi.1 + 1, hi.2.1 + 1, hi.2.2 + 1), x = t • w
  · obtain ⟨w, hw, rfl⟩ := hw
    have h1 : ‖t • w‖ ≤ |R| * |M| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul htR ((hM w hw).trans (le_abs_self M)) (norm_nonneg _) (abs_nonneg _)
    rw [le_div_iff₀ hx]
    have h2 : ‖a t (t • w)‖ ≤ |C₀| * (1 + |R|) ^ n := by
      refine (hC₀ t _).trans ?_
      gcongr
      exact le_abs_self C₀
    calc ‖a t (t • w)‖ * (1 + ‖t • w‖) ^ N
        ≤ (|C₀| * (1 + |R|) ^ n) * (1 + |R| * |M|) ^ N := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (abs_nonneg _)
  · refine (hC₁ t x hw).trans ?_
    have h4 : (0 : ℝ) ≤ |C₀| * (1 + |R|) ^ n * (1 + |R| * |M|) ^ N := by positivity
    calc C₁ / (1 + |t| + ‖x‖) ^ N ≤ |C₁| / (1 + |t| + ‖x‖) ^ N := by
          gcongr; exact le_abs_self C₁
      _ ≤ |C₁| / (1 + ‖x‖) ^ N := by
          gcongr
          linarith [abs_nonneg t]
      _ ≤ _ := by gcongr; linarith

private lemma one_add_pi_norm_le_prod {r : ℕ} (x : Fin r → E3) (M : ℕ) :
    (1 + ‖x‖) ^ M ≤ ∏ j : Fin r, (1 + ‖x j‖) ^ M := by
  have h0 : ∀ s : Finset (Fin r), 1 + ∑ j ∈ s, ‖x j‖ ≤ ∏ j ∈ s, (1 + ‖x j‖) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      have h1 : 0 ≤ ∑ k ∈ s, ‖x k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
      nlinarith [norm_nonneg (x j)]
  have hnorm : ‖x‖ ≤ ∑ j : Fin r, ‖x j‖ := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (x j))).2 ?_
    exact fun j => Finset.single_le_sum (fun k _ => norm_nonneg (x k)) (Finset.mem_univ j)
  rw [Finset.prod_pow]
  gcongr
  exact (add_le_add_right hnorm 1).trans (h0 Finset.univ)

private lemma integrable_wt : Integrable fun x : E3 => ((1 + ‖x‖) ^ 4)⁻¹ := by
  have hfin : ((Module.finrank ℝ E3 : ℕ) : ℝ) < 4 := by
    have : Module.finrank ℝ E3 = 3 := by simp [Module.finrank_prod]
    rw [this]; norm_num
  refine (integrable_one_add_norm (μ := MeasureTheory.volume) hfin).congr
    (Filter.Eventually.of_forall fun x => ?_)
  have h0 : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  change (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖) ^ 4)⁻¹
  rw [Real.rpow_neg h0]
  norm_cast

section Strings

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Φ : List Sch → H} {T : E3 → Sch → Sch} {conjS : Sch → Sch}

private lemma Dat.T_zero (D : Dat Φ T conjS) (f : Sch) : T 0 f = f := by
  ext x; rw [D.hT, sub_zero]

private lemma Dat.prefix_growth (D : Dat Φ T conjS) (L : List Sch) {r : ℕ} (l : Fin r → Lt) :
    Continuous (fun x : Fin r → E3 =>
      Φ (L ++ (List.ofFn fun j => (l j).B.map (T (x j))).flatten)) ∧
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ x : Fin r → E3,
      ‖Φ (L ++ (List.ofFn fun j => (l j).B.map (T (x j))).flatten)‖ ≤ C * (1 + ‖x‖) ^ M := by
  obtain ⟨h1, C, M, h2⟩ := sec5_step11B_translated_strings_continuous_polynomial_growth_proof
    Φ T D.hT D.hlin D.hbound (r + 1) (Fin.cons L fun j => (l j).B)
  have key : ∀ x : Fin r → E3,
      (List.ofFn fun j : Fin (r + 1) =>
        ((Fin.cons L fun j => (l j).B : Fin (r + 1) → List Sch) j).map
          (T ((Fin.cons 0 x : Fin (r + 1) → E3) j))).flatten =
      L ++ (List.ofFn fun j => (l j).B.map (T (x j))).flatten := by
    intro x
    rw [List.ofFn_succ, List.flatten_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]
    congr 1
    conv_rhs => rw [← List.map_id L]
    exact List.map_congr_left fun f _ => D.T_zero f
  have hc : Continuous fun x : Fin r → E3 => (Fin.cons 0 x : Fin (r + 1) → E3) := by
    refine continuous_pi (A := fun _ : Fin (r + 1) => E3) fun j => ?_
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using continuous_const
    · simpa using continuous_apply (A := fun _ : Fin r => E3) j
  refine ⟨?_, |C|, M, abs_nonneg _, fun x => ?_⟩
  · refine (h1.comp hc).congr fun x => ?_
    simp only [Function.comp_apply, key]
  · have h3 := h2 (Fin.cons 0 x)
    simp only [key] at h3
    refine h3.trans ?_
    have h4 : ‖(Fin.cons 0 x : Fin (r + 1) → E3)‖ ≤ ‖x‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simpa using norm_le_pi_norm x j
    gcongr
    exact le_abs_self C

private lemma Dat.jint_cont (D : Dat Φ T conjS) (L : List Sch) {r : ℕ} {l : Fin r → Lt}
    (hl : ∀ j, Reg (l j)) (t : ℝ) : Continuous (jint Φ T L l t) := by
  refine Continuous.smul (continuous_finsetProd _ fun j _ => ?_) (D.prefix_growth L l).1
  obtain ⟨lo, hi, h⟩ := hl j
  exact (h.2.1 t).comp (continuous_apply j)

private lemma Dat.jint_dom (D : Dat Φ T conjS) (L : List Sch) {r : ℕ} {l : Fin r → Lt}
    (hl : ∀ j, Reg (l j)) (R : ℝ) :
    ∃ g : (Fin r → E3) → ℝ, Integrable g ∧ ∀ t, |t| ≤ R → ∀ x, ‖jint Φ T L l t x‖ ≤ g x := by
  obtain ⟨-, C, M, hC0, hC⟩ := D.prefix_growth L l
  have h1 : ∀ j, ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |t| ≤ R → ∀ x, ‖(l j).a t x‖ ≤ K / (1 + ‖x‖) ^ (M + 4) :=
    fun j => by
      obtain ⟨lo, hi, h⟩ := hl j
      exact h.2.local_decay R (M + 4)
  choose K hK0 hK using h1
  refine ⟨fun x => C * ∏ j, (K j * ((1 + ‖x j‖) ^ 4)⁻¹), ?_, fun t ht x => ?_⟩
  · exact (Integrable.fintype_prod (f := fun j (y : E3) => K j * ((1 + ‖y‖) ^ 4)⁻¹)
      (fun j => integrable_wt.const_mul (K j))).const_mul C
  · rw [jint, norm_smul, norm_prod]
    calc (∏ j, ‖(l j).a t (x j)‖) *
          ‖Φ (L ++ (List.ofFn fun j => (l j).B.map (T (x j))).flatten)‖
        ≤ (∏ j, K j / (1 + ‖x j‖) ^ (M + 4)) * (C * ∏ j, (1 + ‖x j‖) ^ M) := by
          have h2 : ∀ j, 0 ≤ K j / (1 + ‖x j‖) ^ (M + 4) := fun j =>
            div_nonneg (hK0 j) (by positivity)
          refine mul_le_mul (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
            fun j _ => hK j t ht (x j)) ((hC x).trans ?_) (norm_nonneg _)
            (Finset.prod_nonneg fun j _ => h2 j)
          exact mul_le_mul_of_nonneg_left (one_add_pi_norm_le_prod x M) hC0
      _ = C * ∏ j, (K j * ((1 + ‖x j‖) ^ 4)⁻¹) := by
          rw [mul_left_comm, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          have : (0 : ℝ) < 1 + ‖x j‖ := by positivity
          rw [pow_add]
          field_simp

private lemma Dat.jint_int (D : Dat Φ T conjS) (L : List Sch) {r : ℕ} {l : Fin r → Lt}
    (hl : ∀ j, Reg (l j)) (t : ℝ) : Integrable (jint Φ T L l t) := by
  obtain ⟨g, hg, hb⟩ := D.jint_dom L hl |t|
  exact hg.mono' (D.jint_cont L hl t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hb t le_rfl x)

omit [InnerProductSpace ℂ H] in
private lemma jint_cons [InnerProductSpace ℂ H] (L : List Sch) {r : ℕ} (l : Fin (r + 1) → Lt) (t : ℝ)
    (y : E3) (x : Fin r → E3) :
    jint Φ T L l t (Fin.cons y x) =
      (l 0).a t y • jint Φ T (L ++ (l 0).B.map (T y)) (fun j => l j.succ) t x := by
  simp only [jint, Fin.prod_univ_succ, List.ofFn_succ, List.flatten_cons, Fin.cons_zero,
    Fin.cons_succ, List.append_assoc, mul_smul]

private lemma Dat.str_ofFn [CompleteSpace H] (D : Dat Φ T conjS) (t : ℝ) : ∀ {r : ℕ} (L : List Sch) {l : Fin r → Lt},
    (∀ j, Reg (l j)) → Str Φ T t L (List.ofFn l) = ∫ x, jint Φ T L l t x
  | 0, L, l, _ => by
    rw [List.ofFn_zero, Str]
    have h : ∀ x : Fin 0 → E3, jint Φ T L l t x = Φ L := fun x => by simp [jint]
    simp only [h]
    rw [volume_pi, Measure.pi_of_empty, integral_dirac]
  | r + 1, L, l, hl => by
    have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) => E3) 0).symm
    have hs : ∀ p : E3 × (Fin r → E3),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => E3) 0).symm p =
          (Fin.cons p.1 p.2 : Fin (r + 1) → E3) := fun p => by
      change Fin.insertNth (α := fun _ => E3) 0 p.1 p.2 = _
      rw [Fin.insertNth_zero]; rfl
    have hint : Integrable (fun p : E3 × (Fin r → E3) =>
        jint Φ T L l t (Fin.cons p.1 p.2)) := by
      have := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 (D.jint_int L hl t)
      refine this.congr (Filter.Eventually.of_forall fun p => ?_)
      simp only [Function.comp_apply, hs]
    rw [List.ofFn_succ, Str, ← mp.integral_comp']
    simp only [hs]
    rw [Measure.volume_eq_prod E3 (Fin r → E3)] at hint ⊢
    rw [integral_prod _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [jint_cons]
    rw [integral_smul, D.str_ofFn t _ fun j => hl j.succ]

private lemma Dat.front_int [CompleteSpace H] (D : Dat Φ T conjS) (t : ℝ) (L : List Sch) {b : Lt} {w : List Lt}
    (hb : Reg b) (hw : ∀ x ∈ w, Reg x) :
    Integrable fun y : E3 => b.a t y • Str Φ T t (L ++ b.B.map (T y)) w := by
  have hw' : ∀ j : Fin w.length, Reg (w.get j) := fun j => hw _ (List.get_mem w j)
  let l : Fin (w.length + 1) → Lt := Fin.cons b w.get
  have hl : ∀ j, Reg (l j) := fun j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hb
    · exact hw' j
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (w.length + 1) => E3) 0).symm
  have hint := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 (D.jint_int L hl t)
  rw [Measure.volume_eq_prod E3 (Fin w.length → E3)] at hint
  refine hint.integral_prod_left.congr (Filter.Eventually.of_forall fun y => ?_)
  have h1 : ∀ x : Fin w.length → E3, (jint Φ T L l t ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (w.length + 1) => E3) 0).symm) (y, x) =
      b.a t y • jint Φ T (L ++ b.B.map (T y)) w.get t x := fun x => by
    have h2 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (w.length + 1) => E3) 0).symm (y, x) =
        (Fin.cons y x : Fin (w.length + 1) → E3) := by
      change Fin.insertNth (α := fun _ => E3) 0 y x = _
      rw [Fin.insertNth_zero]; rfl
    rw [Function.comp_apply, h2, jint_cons]
    rfl
  simp only [h1]
  rw [integral_smul, ← D.str_ofFn t _ hw', List.ofFn_get]

/-! ### The right end of a string -/

private lemma str_right_zero {t : ℝ} {b : Lt}
    (hb : ∀ L, ∫ y : E3, b.a t y • Φ (L ++ b.B.map (T y)) = 0) :
    ∀ (w : List Lt) (L : List Sch), Str Φ T t L (w ++ [b]) = 0
  | [], L => by simpa [Str] using hb L
  | x :: w, L => by simp [Str, str_right_zero hb w]

private lemma str_right_pair {t : ℝ} {b c : Lt} {k : ℂ}
    (hb : ∀ L, ∫ x : E3, ∫ y : E3, (b.a t x * c.a t y) •
      Φ (L ++ b.B.map (T x) ++ c.B.map (T y)) = k • Φ L) :
    ∀ (w : List Lt) (L : List Sch), Str Φ T t L (w ++ [b, c]) = k • Str Φ T t L w
  | [], L => by
    rw [← show _ = k • Str Φ T t L [] from hb L]
    simp only [List.nil_append, Str, mul_smul, integral_smul]
  | x :: w, L => by
    simp only [List.cons_append, Str, str_right_pair hb w, smul_comm _ k, integral_smul]

/-! ### Adjoints -/

/-- The adjoint letter. -/
private def adjL (conjS : Sch → Sch) (x : Lt) : Lt :=
  ⟨(x.B.map conjS).reverse, fun t y => star (x.a t y)⟩

private lemma Dat.conj_conj (D : Dat Φ T conjS) (f : Sch) : conjS (conjS f) = f := by
  ext x; simp [D.hconj]

private lemma Dat.adj_map (D : Dat Φ T conjS) (B : List Sch) (y : E3) :
    ((B.map (T y)).map conjS).reverse = (B.map conjS).reverse.map (T y) := by
  rw [← List.map_reverse, ← List.map_reverse, ← List.map_reverse, List.map_map, List.map_map]
  refine List.map_congr_left fun f _ => ?_
  ext x
  simp [D.hconj, D.hT]

private lemma Dat.inner_block (D : Dat Φ T conjS) : ∀ (B P Q : List Sch),
    @inner ℂ H _ (Φ (B ++ P)) (Φ Q) = @inner ℂ H _ (Φ P) (Φ ((B.map conjS).reverse ++ Q))
  | [], P, Q => by simp
  | f :: B, P, Q => by
    have h1 := D.hshift (conjS f) (B ++ P) Q
    rw [D.conj_conj] at h1
    rw [List.cons_append, ← h1, D.inner_block B P (conjS f :: Q)]
    simp

variable [CompleteSpace H]

private lemma Dat.inner_left (D : Dat Φ T conjS) (t : ℝ) (B L : List Sch) : ∀ (w : List Lt),
    (∀ x ∈ w, Reg x) → ∀ M : List Sch,
    @inner ℂ H _ (Φ (B ++ L)) (Str Φ T t M w) =
      @inner ℂ H _ (Φ L) (Str Φ T t ((B.map conjS).reverse ++ M) w)
  | [], _, M => D.inner_block B L M
  | x :: w, hw, M => by
    have hx := hw x List.mem_cons_self
    have hw' : ∀ y ∈ w, Reg y := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    rw [Str, Str, ← integral_inner (D.front_int t M hx hw'),
      ← integral_inner (D.front_int t _ hx hw')]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [inner_smul_right]
    rw [D.inner_left t B L w hw', List.append_assoc]

private lemma integral_inner_left' {X : Type} [MeasurableSpace X] {ρ : Measure X} {f : X → H}
    (hf : Integrable f ρ) (z : H) :
    @inner ℂ H _ (∫ x, f x ∂ρ) z = ∫ x, @inner ℂ H _ (f x) z ∂ρ := by
  rw [← inner_conj_symm, ← integral_inner hf, ← integral_conj]
  simp only [inner_conj_symm]

private lemma Dat.inner_shift (D : Dat Φ T conjS) (t : ℝ) (B : List Sch) {w : List Lt}
    (hw : ∀ x ∈ w, Reg x) (M : List Sch) : ∀ (v : List Lt),
    (∀ x ∈ v, Reg x) → ∀ L : List Sch,
    @inner ℂ H _ (Str Φ T t (B ++ L) v) (Str Φ T t M w) =
      @inner ℂ H _ (Str Φ T t L v) (Str Φ T t ((B.map conjS).reverse ++ M) w)
  | [], _, L => D.inner_left t B L w hw M
  | x :: v, hv, L => by
    have hx := hv x List.mem_cons_self
    have hv' : ∀ y ∈ v, Reg y := fun y hy => hv y (List.mem_cons_of_mem _ hy)
    rw [Str, Str, integral_inner_left' (D.front_int t _ hx hv'),
      integral_inner_left' (D.front_int t _ hx hv')]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [inner_smul_left]
    rw [List.append_assoc, D.inner_shift t B hw M v hv']

private lemma Good.conj {a : ℝ → E3 → ℂ} {lo hi : E3} (h : Good a lo hi) :
    Good (fun t y => star (a t y)) lo hi :=
  ⟨fun t => (h.1 t).star, by simpa only [norm_star] using h.2.1,
    by simpa only [norm_star] using h.2.2⟩

omit [CompleteSpace H] in
private lemma Dat.rg_adj (D : Dat Φ T conjS) {x : Lt} {lo hi : E3} (h : Rg x lo hi) :
    Rg (adjL conjS x) lo hi := by
  refine ⟨fun f hf => ?_, h.2.conj⟩
  simp only [adjL, List.mem_reverse, List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  refine (h.1 g hg).mono fun x hx => ?_
  simpa [D.hconj] using hx

omit [CompleteSpace H] in
private lemma Dat.reg_adj (D : Dat Φ T conjS) {x : Lt} (h : Reg x) : Reg (adjL conjS x) := by
  obtain ⟨lo, hi, h⟩ := h; exact ⟨lo, hi, D.rg_adj h⟩

omit [CompleteSpace H] in
private lemma Dat.sp_adj (D : Dat Φ T conjS) {x y : Lt} (h : Sp x y) : Sp (adjL conjS x) y := by
  obtain ⟨lo, hi, lo', hi', h1, h2, h3⟩ := h
  exact ⟨lo, hi, lo', hi', D.rg_adj h1, h2, h3⟩

/-- Moving the first letter of the bra to the front of the ket. -/
private lemma Dat.inner_cons (D : Dat Φ T conjS) (t : ℝ) {x : Lt} {v w : List Lt} (hx : Reg x)
    (hv : ∀ y ∈ v, Reg y) (hw : ∀ y ∈ w, Reg y) :
    @inner ℂ H _ (Str Φ T t [] (x :: v)) (Str Φ T t [] w) =
      @inner ℂ H _ (Str Φ T t [] v) (Str Φ T t [] (adjL conjS x :: w)) := by
  rw [Str, Str, integral_inner_left' (D.front_int t _ hx hv),
    ← integral_inner (D.front_int t _ (D.reg_adj hx) hw)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [inner_smul_left, inner_smul_right]
  have h1 := D.inner_shift t (x.B.map (T y)) hw [] v hv []
  rw [List.append_nil, List.append_nil, D.adj_map] at h1
  rw [List.nil_append, h1]
  rfl

/-- The bra as an adjoint string on the ket side. -/
private lemma Dat.inner_adj (D : Dat Φ T conjS) (t : ℝ) : ∀ (v w : List Lt),
    (∀ y ∈ v, Reg y) → (∀ y ∈ w, Reg y) →
    @inner ℂ H _ (Str Φ T t [] v) (Str Φ T t [] w) =
      @inner ℂ H _ (Φ []) (Str Φ T t [] ((v.map (adjL conjS)).reverse ++ w))
  | [], w, _, _ => by simp [Str]
  | x :: v, w, hv, hw => by
    have hx := hv x List.mem_cons_self
    have hv' : ∀ y ∈ v, Reg y := fun y hy => hv y (List.mem_cons_of_mem _ hy)
    rw [D.inner_cons t hx hv' hw, D.inner_adj t v _ hv' ?_]
    · simp
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact D.reg_adj hx
      · exact hw y hy

end Strings

end

section

open MeasureTheory Filter Topology
open scoped BigOperators

/-! ### List bookkeeping -/

private lemma ofFn_swap_adj {α : Type*} :
    ∀ {r : ℕ} (B : Fin r → α) (i i' : Fin r), i'.val = i.val + 1 →
      ∃ P Q : List α, P.length = i.val ∧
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
        refine ⟨[], List.ofFn (fun k : Fin m => B k.succ.succ), rfl, ?_, ?_⟩
        · rw [List.nil_append, List.ofFn_succ, List.ofFn_succ]
        · rw [List.nil_append, List.ofFn_succ, List.ofFn_succ]
          simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
          refine congrArg (B (0 : Fin (m + 1)).succ :: B 0 :: ·)
            (congrArg List.ofFn (funext fun k => ?_))
          have hk0 : k.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
          have hk1 : k.succ.succ ≠ (0 : Fin (m + 1)).succ := fun h =>
            Fin.succ_ne_zero _ (Fin.succ_injective _ h)
          rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
    | succ i₀ =>
      cases i' using Fin.cases with
      | zero => simp at hii'
      | succ i₀' =>
        have hii₀ : i₀'.val = i₀.val + 1 := by
          simp only [Fin.val_succ] at hii'
          omega
        obtain ⟨P₀, Q₀, hl, h1, h2⟩ := ofFn_swap_adj (fun j : Fin n => B j.succ) i₀ i₀' hii₀
        refine ⟨B 0 :: P₀, Q₀, by simp [hl], ?_, ?_⟩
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

/-- Splitting a tuple at one index, with the remaining entries listed by `succAbove`. -/
private lemma ofFn_split {α : Type*} : ∀ {r : ℕ} (f : Fin (r + 1) → α) (i : Fin (r + 1)),
    ∃ P Q : List α, List.ofFn f = P ++ f i :: Q ∧
      List.ofFn (fun k => f (i.succAbove k)) = P ++ Q ∧
      ∀ d, List.ofFn (Function.update f i d) = P ++ d :: Q
  | r, f, i => by
    cases i using Fin.cases with
    | zero =>
      refine ⟨[], List.ofFn fun k => f k.succ, by rw [List.ofFn_succ]; rfl, by simp, fun d => ?_⟩
      rw [List.ofFn_succ]
      simp
    | succ i =>
      cases r with
      | zero => exact i.elim0
      | succ r =>
        obtain ⟨P, Q, h1, h2, h3⟩ := ofFn_split (fun k => f k.succ) i
        refine ⟨f 0 :: P, Q, ?_, ?_, fun d => ?_⟩
        · rw [List.ofFn_succ, h1]; rfl
        · rw [List.ofFn_succ]
          simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
          rw [h2]; rfl
        · rw [List.ofFn_succ]
          have h4 : (fun k : Fin (r + 1) => Function.update f i.succ d k.succ) =
              Function.update (fun k => f k.succ) i d := by
            ext k
            by_cases hk : k = i
            · subst hk; simp
            · rw [Function.update_of_ne hk, Function.update_of_ne]
              exact fun h => hk (Fin.succ_injective _ h)
          rw [h4, h3, Function.update_of_ne (Fin.succ_ne_zero i).symm]; rfl

/-! ### Closeness up to an integrable rate -/

/-- Two families differ by `O((1 + |t|)⁻²)`. -/
private def Cl {H : Type} [NormedAddCommGroup H] (f g : ℝ → H) : Prop :=
  ∃ C : ℝ, ∀ t, ‖f t - g t‖ ≤ C / (1 + |t|) ^ 2

private lemma Cl.refl {H : Type} [NormedAddCommGroup H] (f : ℝ → H) : Cl f f := ⟨0, fun t => by simp⟩

private lemma Cl.trans {H : Type} [NormedAddCommGroup H] {f g h : ℝ → H} (h1 : Cl f g) (h2 : Cl g h) :
    Cl f h := by
  obtain ⟨C, hC⟩ := h1
  obtain ⟨C', hC'⟩ := h2
  refine ⟨C + C', fun t => ?_⟩
  rw [add_div]
  calc ‖f t - h t‖ = ‖(f t - g t) + (g t - h t)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hC t) (hC' t))

private lemma Cl.tendsto {H : Type} [NormedAddCommGroup H] {f g : ℝ → H} (h : Cl f g) {F : Filter ℝ}
    (hF : Tendsto (fun t : ℝ => |t|) F atTop) : Tendsto (fun t => f t - g t) F (𝓝 0) := by
  obtain ⟨C, hC⟩ := h
  refine squeeze_zero_norm hC ?_
  have h1 : Tendsto (fun t : ℝ => (1 + |t|) ^ 2) F atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_left _ _ hF)
  exact h1.const_div_atTop C

section Strings

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Φ : List Sch → H} {T : E3 → Sch → Sch} {conjS : Sch → Sch}

/-- Swapping two adjacent letters with spacelike separated velocities (Step 11D). -/
private lemma Dat.swap (D : Dat Φ T conjS) {b c : Lt} (h : Sp b c) (P Q : List Lt)
    (hP : ∀ x ∈ P, Reg x) (hQ : ∀ x ∈ Q, Reg x) :
    Cl (fun t => Str Φ T t [] (P ++ b :: c :: Q)) (fun t => Str Φ T t [] (P ++ c :: b :: Q)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = P ++ b :: c :: Q := ⟨_, rfl⟩
  have hlen : w.length = P.length + (Q.length + 1 + 1) := by simp [hw]
  let l : Fin w.length → Lt := w.get
  let i : Fin w.length := ⟨P.length, by omega⟩
  let i' : Fin w.length := ⟨P.length + 1, by omega⟩
  have hii' : i'.val = i.val + 1 := rfl
  have hne : i ≠ i' := fun h => by simp [i, i', Fin.ext_iff] at h
  obtain ⟨P', Q', hP', h1, h2⟩ := ofFn_swap_adj l i i' hii'
  have hl : List.ofFn l = w := List.ofFn_get w
  have h3 : P' = P ∧ l i :: l i' :: Q' = b :: c :: Q :=
    List.append_inj (h1.symm.trans (hl.trans hw)) hP'
  obtain ⟨rfl, h4⟩ := h3
  simp only [List.cons.injEq] at h4
  obtain ⟨hb, hc, rfl⟩ := h4
  have hreg : ∀ j, Reg (l j) := fun j => by
    have hm : l j ∈ w := List.get_mem w j
    rw [hw, List.mem_append, List.mem_cons, List.mem_cons] at hm
    rcases hm with hm | hm | hm | hm
    · exact hP _ hm
    · rw [hm]; exact h.left
    · rw [hm]; exact h.right
    · exact hQ _ hm
  obtain ⟨lo, hi, hR, hsep⟩ : ∃ lo hi : Fin w.length → E3, (∀ j, Rg (l j) (lo j) (hi j)) ∧
      ∀ u ∈ Set.Icc (lo i) (hi i), ∀ u' ∈ Set.Icc (lo i') (hi i'), Spl (u - u') := by
    choose lo₀ hi₀ h₀ using hreg
    obtain ⟨lb, ub, lc, uc, g1, g2, g3⟩ := h
    refine ⟨Function.update (Function.update lo₀ i lb) i' lc,
      Function.update (Function.update hi₀ i ub) i' uc, fun j => ?_, ?_⟩
    · by_cases hj' : j = i'
      · subst hj'; simpa [hc] using g2
      · by_cases hj : j = i
        · subst hj; simpa [hne, hb] using g1
        · simpa [hj, hj'] using h₀ j
    · simpa [hne] using g3
  have hgrow : ∃ (C : ℝ) (a : ℕ), ∀ (_ : Unit) (j : Fin w.length) (t : ℝ) (x : E3),
      ‖(l j).a t x‖ ≤ C * (1 + |t|) ^ a := by
    choose C n hC using fun j => (hR j).2.2.1
    refine ⟨∑ j, |C j|, ∑ j, n j, fun _ j t x => (hC j t x).trans ?_⟩
    have h5 : |C j| ≤ ∑ j, |C j| :=
      Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    have h6 : n j ≤ ∑ j, n j :=
      Finset.single_le_sum (f := n) (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    have h7 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    exact mul_le_mul ((le_abs_self _).trans h5) (pow_le_pow_right₀ h7 h6) (by positivity)
      (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hdec : ∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ (_ : Unit) (j : Fin w.length) (t : ℝ) (x : E3),
      (¬ ∃ u ∈ Set.Icc (((lo j).1 - δ, (lo j).2.1 - δ, (lo j).2.2 - δ) : E3)
        ((hi j).1 + δ, (hi j).2.1 + δ, (hi j).2.2 + δ), x = t • u) →
      ‖(l j).a t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N := by
    intro δ N hδ
    choose C hC using fun j => (hR j).2.2.2 δ N hδ
    refine ⟨∑ j, |C j|, fun _ j t x hx => (hC j t x hx).trans ?_⟩
    have h5 : |C j| ≤ ∑ j, |C j| :=
      Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans h5) (by positivity)
  have key := (sec5_step11D_commutator_decay_in_any_string_and_real_packets_proof
    Φ T D.hT D.hlin D.hbound D.hloc).1 (S := Unit) w.length (fun j => (l j).B)
    (fun j => (hR j).1) (fun _ j => (l j).a) lo hi (fun _ j t => (hR j).2.1 t) hgrow hdec
    i i' hii' hsep
  obtain ⟨C, hC⟩ := key.2 2
  refine ⟨C, fun t => ?_⟩
  have e1 : Str Φ T t [] (P' ++ b :: c :: Q') = ∫ x, jint Φ T [] l t x := by
    rw [← D.str_ofFn t [] hreg, hl, hw]
  have e2 : Str Φ T t [] (P' ++ c :: b :: Q') =
      ∫ x, jint Φ T [] (fun j => l (Equiv.swap i i' j)) t x := by
    rw [← D.str_ofFn t [] fun j => hreg _, h2, hb, hc]
  beta_reduce
  rw [e1, e2]
  exact hC () t

/-- Moving a letter to the right through letters separated from it. -/
private lemma Dat.move (D : Dat Φ T conjS) {b : Lt} (R : List Lt) (hR : ∀ x ∈ R, Reg x) :
    ∀ (Q P : List Lt), (∀ x ∈ Q, Sp b x) → (∀ x ∈ P, Reg x) →
    Cl (fun t => Str Φ T t [] (P ++ b :: (Q ++ R))) (fun t => Str Φ T t [] (P ++ Q ++ b :: R))
  | [], P, _, _ => by simpa using Cl.refl _
  | x :: Q, P, hQ, hP => by
    have hx := hQ x List.mem_cons_self
    have hQ' : ∀ y ∈ Q, Sp b y := fun y hy => hQ y (List.mem_cons_of_mem _ hy)
    refine (D.swap hx P (Q ++ R) hP fun y hy => ?_).trans ?_
    · rcases List.mem_append.1 hy with hy | hy
      · exact (hQ' y hy).right
      · exact hR y hy
    have h1 := D.move R hR Q (P ++ [x]) hQ' fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      · exact hP y hy
      · rw [List.mem_singleton.1 hy]; exact hx.right
    simpa using h1

/-- Differentiation of a string in time, letter by letter. -/
private lemma Dat.str_deriv (D : Dat Φ T conjS) {r : ℕ} {l dl : Fin r → Lt}
    (hB : ∀ i, (dl i).B = (l i).B)
    (hd : ∀ i t x, HasDerivAt (fun t => (l i).a t x) ((dl i).a t x) t)
    (hl : ∀ i, Reg (l i)) (hdl : ∀ i, Reg (dl i)) (t : ℝ) :
    HasDerivAt (fun t => Str Φ T t [] (List.ofFn l))
      (∑ i, Str Φ T t [] (List.ofFn (Function.update l i (dl i)))) t := by
  have hu : ∀ i j, Reg (Function.update l i (dl i) j) := fun i j => by
    by_cases h : j = i
    · subst h; simpa using hdl j
    · simpa [h] using hl j
  have hpt : ∀ (s : ℝ) (x : Fin r → E3), HasDerivAt (fun s => jint Φ T [] l s x)
      (∑ i, jint Φ T [] (Function.update l i (dl i)) s x) s := by
    intro s x
    have h1 := (HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun j s => (l j).a s (x j))
      (f' := fun j => (dl j).a s (x j)) (x := s) fun j _ => hd j s (x j)).smul_const
        (Φ ([] ++ (List.ofFn fun j => (l j).B.map (T (x j))).flatten))
    refine h1.congr_deriv ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (fun j => (Function.update l i (dl i) j).B.map (T (x j))) =
        fun j => (l j).B.map (T (x j)) := by
      ext1 j
      by_cases h : j = i
      · subst h; simp [hB]
      · simp [h]
    rw [jint, h2]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      smul_eq_mul, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  choose g hg hgb using fun i => D.jint_dom [] (hu i) (|t| + 1)
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => jint Φ T [] l s x)
    (F' := fun s x => ∑ i, jint Φ T [] (Function.update l i (dl i)) s x) (x₀ := t)
    (bound := fun x => ∑ i, g i x) (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (D.jint_cont [] hl s).aestronglyMeasurable)
    (D.jint_int [] hl t)
    (continuous_finsetSum _ fun i _ => D.jint_cont [] (hu i) t).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => ?_) (integrable_finsetSum _ fun i _ => hg i)
    (Eventually.of_forall fun x s _ => hpt s x)).2
  · have e1 : (fun s => Str Φ T s [] (List.ofFn l)) = fun s => ∫ x, jint Φ T [] l s x :=
      funext fun s => D.str_ofFn s [] hl
    rw [e1]
    refine h1.congr_deriv ?_
    rw [integral_finsetSum _ fun i _ => D.jint_int [] (hu i) t]
    exact Finset.sum_congr rfl fun i _ => (D.str_ofFn t [] (hu i)).symm
  · have hs' : |s| ≤ |t| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have := abs_sub_abs_le_abs_sub s t
      linarith
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hgb i s hs' x)

/-- **Statement S1.** -/
private lemma Dat.cook (D : Dat Φ T conjS) {r : ℕ} {l dl : Fin r → Lt}
    (hB : ∀ i, (dl i).B = (l i).B)
    (hd : ∀ i t x, HasDerivAt (fun t => (l i).a t x) ((dl i).a t x) t)
    (hl : ∀ i, Reg (l i)) (hdl : ∀ i, Reg (dl i))
    (hsp : ∀ i j, i ≠ j → Sp (dl i) (l j))
    (hk : ∀ i t L, ∫ y : E3, (dl i).a t y • Φ (L ++ (dl i).B.map (T y)) = 0) :
    (∃ v, Tendsto (fun t => Str Φ T t [] (List.ofFn l)) atTop (𝓝 v)) ∧
    ∃ v, Tendsto (fun t => Str Φ T t [] (List.ofFn l)) atBot (𝓝 v) := by
  have h1 : ∀ i, ∃ C : ℝ, ∀ t,
      ‖Str Φ T t [] (List.ofFn (Function.update l i (dl i)))‖ ≤ C / (1 + |t|) ^ 2 := by
    intro i
    cases r with
    | zero => exact i.elim0
    | succ r =>
      obtain ⟨P, Q, h1, h2, h3⟩ := ofFn_split l i
      have hPQ : ∀ x ∈ P ++ Q, Sp (dl i) x := by
        intro x hx
        rw [← h2, List.mem_ofFn] at hx
        obtain ⟨k, rfl⟩ := hx
        exact hsp i _ (Fin.succAbove_ne i k).symm
      obtain ⟨C, hC⟩ := D.move (b := dl i) [] (by simp) Q P
        (fun x hx => hPQ x (List.mem_append_right _ hx))
        (fun x hx => (hPQ x (List.mem_append_left _ hx)).right)
      refine ⟨C, fun t => ?_⟩
      have h4 := hC t
      simp only at h4
      rw [List.append_nil, str_right_zero (fun L => hk i t L), sub_zero, ← h3] at h4
      exact h4
  choose C hC using h1
  have h2 := sec5_cook_cauchy_and_boost_deriv.1 (fun t => Str Φ T t [] (List.ofFn l)) _
    (∑ i, |C i|) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    (fun t => D.str_deriv hB hd hl hdl t) (fun t => ?_)
  · exact ⟨cauchy_map_iff_exists_tendsto.1 h2.2, cauchy_map_iff_exists_tendsto.1 h2.1⟩
  · have h3 : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
    rw [Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hC i t).trans ?_)
    calc C i / (1 + |t|) ^ 2 ≤ |C i| / (1 + |t|) ^ 2 := by gcongr; exact le_abs_self _
      _ ≤ |C i| / (1 + t ^ 2) := by gcongr

end Strings

end

section

open MeasureTheory Filter Topology
open scoped BigOperators

/-! ### Relativistic packets -/

private noncomputable def hr (lam : ℝ) (k : E3) : ℝ := k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)

private def mk3 (k x : E3) : ℝ := k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1

private noncomputable def massF (k : E3) : ℝ := Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))

private noncomputable def velF (lam : ℝ) (k : E3) : ℝ × ℝ :=
  (k.1 / Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2),
    k.2.1 / Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2))

private noncomputable def pktF (lam : ℝ) (fh : E3 → ℂ) (t : ℝ) (x : E3) : ℂ :=
  ∫ k : E3, fh k * Complex.exp (Complex.I * ((t * hr lam k - mk3 k x : ℝ) : ℂ))

private def OBox (c d : E3) : Set E3 :=
  {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
    c.2.2 < k.2.2 ∧ k.2.2 < d.2.2}

private lemma obox_subset (c d : E3) : OBox c d ⊆ Set.Icc c d := fun k hk => by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk
  exact ⟨⟨h1.le, h3.le, h5.le⟩, ⟨h2.le, h4.le, h6.le⟩⟩

private lemma compact_of_box {fh : E3 → ℂ} {c d : E3} (h : tsupport fh ⊆ OBox c d) :
    HasCompactSupport fh :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) (h.trans (obox_subset c d))

private lemma contDiff_hr {lam : ℝ} (hlam : 0 < lam) : ContDiff ℝ (⊤ : ℕ∞) (hr lam) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun k : ℝ × ℝ × ℝ => lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) :=
    (contDiff_const.add (contDiff_fst.pow 2)).add ((contDiff_fst.comp contDiff_snd).pow 2)
  exact (contDiff_snd.comp contDiff_snd).sub (hg.sqrt fun k => by positivity)

private lemma continuous_mk3 (x : E3) : Continuous fun k => mk3 k x := by unfold mk3; fun_prop

private lemma fderiv_hr {lam : ℝ} (hlam : 0 < lam) (k : E3) :
    (-(fderiv ℝ (hr lam) k (1, 0, 0)), -(fderiv ℝ (hr lam) k (0, 1, 0)),
      fderiv ℝ (hr lam) k (0, 0, 1)) = ((velF lam k).1, (velF lam k).2, (1 : ℝ)) := by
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
  have hh : HasFDerivAt (hr lam) _ k := hp3.fun_sub hsqrt
  rw [hh.fderiv]
  simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add,
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    p1, p2, p3, ContinuousLinearMap.comp_apply, velF,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  ext <;> dsimp only
  · field_simp [hω_pos.ne']; ring
  · field_simp [hω_pos.ne']; ring
  · ring

/-- Step 11A for one relativistic packet. -/
private lemma good_pkt {lam : ℝ} (hlam : 0 < lam) {fh : E3 → ℂ} {c d lo hi : E3}
    (hs : ContDiff ℝ (⊤ : ℕ∞) fh) (hsupp : tsupport fh ⊆ OBox c d)
    (hv : ∀ k ∈ Set.Icc c d, ((velF lam k).1, (velF lam k).2, (1 : ℝ)) ∈ Set.Icc lo hi) :
    Good (pktF lam fh) lo hi := by
  have hbd : ∀ n : ℕ, 1 ≤ n → ∃ P : ℝ, ∀ _ : Unit, ∀ k ∈ Set.Icc c d,
      ‖iteratedFDeriv ℝ n (hr lam) k‖ ≤ P := fun n _ => by
    obtain ⟨P, hP⟩ := (isCompact_Icc (a := c) (b := d)).exists_bound_of_continuousOn
      ((contDiff_hr hlam).continuous_iteratedFDeriv (m := n) (by simp)).continuousOn
    exact ⟨P, fun _ k hk => hP k hk⟩
  have hvel : ∀ _ : Unit, ∀ k ∈ Set.Icc c d,
      (-(fderiv ℝ (hr lam) k (1, 0, 0)), -(fderiv ℝ (hr lam) k (0, 1, 0)),
        fderiv ℝ (hr lam) k (0, 0, 1)) ∈ Set.Icc lo hi := fun _ k hk => by
    rw [fderiv_hr hlam k]
    exact hv k hk
  have hres := sec5_step11A_packet_localized_on_velocity_box_proof (S := Unit) (fun _ => hr lam)
    fh c d lo hi hs hsupp (fun _ => contDiff_hr hlam) hbd hvel
  exact ⟨fun t => hres.1 () t,
    let ⟨C, hC⟩ := hres.2.1; ⟨C, 0, fun t x => by rw [pow_zero, mul_one]; exact hC () t x⟩,
    fun δ N hδ => let ⟨C, hC⟩ := hres.2.2 δ N hδ; ⟨C, fun t x hx => hC () t x hx⟩⟩

private lemma norm_expI (y : ℝ) : ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I y

private lemma pkt_integrable {lam : ℝ} (hlam : 0 < lam) {fh : E3 → ℂ} (hc : Continuous fh)
    (hs : HasCompactSupport fh) (t : ℝ) (x : E3) :
    Integrable fun k : E3 => fh k * Complex.exp (Complex.I * ((t * hr lam k - mk3 k x : ℝ) : ℂ)) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ hs.mul_right
  have h1 := (contDiff_hr hlam).continuous
  have h2 := continuous_mk3 x
  fun_prop

private noncomputable def dfh (lam : ℝ) (fh : E3 → ℂ) (k : E3) : ℂ := Complex.I * ((hr lam k : ℝ) : ℂ) * fh k

private lemma contDiff_dfh {lam : ℝ} (hlam : 0 < lam) {fh : E3 → ℂ} (hs : ContDiff ℝ (⊤ : ℕ∞) fh) :
    ContDiff ℝ (⊤ : ℕ∞) (dfh lam fh) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_hr hlam))).mul hs

private lemma tsupport_dfh (lam : ℝ) (fh : E3 → ℂ) : tsupport (dfh lam fh) ⊆ tsupport fh :=
  closure_mono (Function.support_mul_subset_right _ _)

private lemma pkt_hasDerivAt {lam : ℝ} (hlam : 0 < lam) {fh : E3 → ℂ} (hc : Continuous fh)
    (hs : HasCompactSupport fh) (t : ℝ) (x : E3) :
    HasDerivAt (fun t => pktF lam fh t x) (pktF lam (dfh lam fh) t x) t := by
  have hcr := (contDiff_hr hlam).continuous
  have hcd : Continuous (dfh lam fh) := by unfold dfh; fun_prop
  have hsd : HasCompactSupport (dfh lam fh) :=
    hs.mono' ((subset_tsupport _).trans (tsupport_dfh lam fh))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s k => fh k * Complex.exp (Complex.I * ((s * hr lam k - mk3 k x : ℝ) : ℂ)))
    (F' := fun s k => dfh lam fh k * Complex.exp (Complex.I * ((s * hr lam k - mk3 k x : ℝ) : ℂ)))
    (x₀ := t) (bound := fun k => ‖dfh lam fh k‖) Filter.univ_mem
    (Eventually.of_forall fun s => (pkt_integrable hlam hc hs s x).aestronglyMeasurable)
    (pkt_integrable hlam hc hs t x) (pkt_integrable hlam hcd hsd t x).aestronglyMeasurable
    (Eventually.of_forall fun k s _ => by rw [norm_mul, norm_expI, mul_one])
    (hcd.integrable_of_hasCompactSupport hsd).norm
    (Eventually.of_forall fun k s _ => ?_)).2
  have h1 : HasDerivAt (fun s : ℝ => ((s * hr lam k - mk3 k x : ℝ) : ℂ)) ((hr lam k : ℝ) : ℂ) s := by
    have h0 := ((hasDerivAt_id s).mul_const (hr lam k)).sub_const (mk3 k x)
    rw [one_mul] at h0
    exact h0.ofReal_comp
  have h2 := ((h1.const_mul Complex.I).cexp).const_mul (fh k)
  refine h2.congr_deriv ?_
  unfold dfh; ring

private lemma pkt_sum {lam : ℝ} (hlam : 0 < lam) {ι : Type} [Fintype ι] {g : ι → E3 → ℂ}
    (hc : ∀ i, Continuous (g i)) (hs : ∀ i, HasCompactSupport (g i)) (t : ℝ) (x : E3) :
    pktF lam (fun k => ∑ i, g i k) t x = ∑ i, pktF lam (g i) t x := by
  unfold pktF
  rw [← integral_finsetSum _ fun i _ => pkt_integrable hlam (hc i) (hs i) t x]
  simp only [Finset.sum_mul]

/-! ### Packet letters -/

private structure Pk where
  U : List Sch
  lam : ℝ
  fh : E3 → ℂ
  c : E3
  d : E3

/-- Admissibility of a packet letter, without the choice of mass window and velocity box. -/
private structure PkOK {H : Type} (m : ℝ) (μ : H → Measure E3) (p : Pk) : Prop where
  hU : ∀ f ∈ p.U, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)
  hm : m ≤ p.lam
  hlt : p.lam < 2 * m
  smooth : ContDiff ℝ (⊤ : ℕ∞) p.fh
  supp : tsupport p.fh ⊆ OBox p.c p.d
  pos : ∀ k ∈ Set.Icc p.c p.d, 0 < k.2.2
  shell : ∀ ψ, μ ψ {k | k ∈ Set.Icc p.c p.d ∧ massF k ≠ p.lam} = 0

private noncomputable def Pk.lt (p : Pk) : Lt := ⟨p.U, pktF p.lam p.fh⟩

private noncomputable def Pk.dlt (p : Pk) : Lt := ⟨p.U, pktF p.lam (dfh p.lam p.fh)⟩

private noncomputable def Pk.vec {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : List Sch → H) (T : E3 → Sch → Sch) (p : Pk) : H :=
  ∫ x : E3, pktF p.lam p.fh 0 x • Φ (p.U.map (T x))

section Packets

variable {H : Type} {m : ℝ} {μ : H → Measure E3}

private lemma PkOK.rg (hm : 0 < m) {p : Pk} (h : PkOK m μ p) {lo hi : E3}
    (hv : ∀ k ∈ Set.Icc p.c p.d,
      ((velF p.lam k).1, (velF p.lam k).2, (1 : ℝ)) ∈ Set.Icc lo hi) :
    Rg p.lt lo hi ∧ Rg p.dlt lo hi :=
  have hl : 0 < p.lam := hm.trans_le h.hm
  ⟨⟨h.hU, good_pkt hl h.smooth h.supp hv⟩, ⟨h.hU, good_pkt hl (contDiff_dfh hl h.smooth)
    ((tsupport_dfh _ _).trans h.supp) hv⟩⟩

private lemma abs_vel_le {lam : ℝ} (hlam : 0 < lam) (k : E3) :
    |(velF lam k).1| ≤ 1 ∧ |(velF lam k).2| ≤ 1 := by
  have hω : 0 < Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · simp only [velF]
    rw [abs_div, abs_of_pos hω, div_le_one hω]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg lam, sq_nonneg k.2.1])
  · simp only [velF]
    rw [abs_div, abs_of_pos hω, div_le_one hω]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg lam, sq_nonneg k.1])

private lemma PkOK.reg (hm : 0 < m) {p : Pk} (h : PkOK m μ p) : Reg p.lt ∧ Reg p.dlt := by
  have h1 := h.rg hm (lo := (-1, -1, 1)) (hi := (1, 1, 1)) fun k _ => by
    obtain ⟨h1, h2⟩ := abs_vel_le (hm.trans_le h.hm) k
    rw [abs_le] at h1 h2
    exact ⟨⟨h1.1, h2.1, le_rfl⟩, ⟨h1.2, h2.2, le_rfl⟩⟩
  exact ⟨⟨_, _, h1.1⟩, ⟨_, _, h1.2⟩⟩

/-- Separation of two packet letters. -/
private def PSep (p q : Pk) : Prop := Sp p.lt q.lt ∧ Sp p.dlt q.lt

private lemma psep_of_box (hm : 0 < m) {p q : Pk} (hp : PkOK m μ p) (hq : PkOK m μ q)
    {lo hi lo' hi' : E3}
    (hv : ∀ k ∈ Set.Icc p.c p.d,
      ((velF p.lam k).1, (velF p.lam k).2, (1 : ℝ)) ∈ Set.Icc lo hi)
    (hv' : ∀ k ∈ Set.Icc q.c q.d,
      ((velF q.lam k).1, (velF q.lam k).2, (1 : ℝ)) ∈ Set.Icc lo' hi')
    (hsep : ∀ w ∈ Set.Icc lo hi, ∀ w' ∈ Set.Icc lo' hi', Spl (w - w')) : PSep p q :=
  ⟨⟨lo, hi, lo', hi', (hp.rg hm hv).1, (hq.rg hm hv').1, hsep⟩,
    ⟨lo, hi, lo', hi', (hp.rg hm hv).2, (hq.rg hm hv').1, hsep⟩⟩

/-- Velocity at the lower corner of the momentum box. -/
private noncomputable def ctr (p : Pk) : ℝ × ℝ := velF p.lam p.c

private lemma psep_of_ctr (hm : 0 < m) {p q : Pk} (hp : PkOK m μ p) (hq : PkOK m μ q) {δ : ℝ}
    (hv : ∀ k ∈ Set.Icc p.c p.d, dist (velF p.lam k) (ctr p) ≤ δ)
    (hv' : ∀ k ∈ Set.Icc q.c q.d, dist (velF q.lam k) (ctr q) ≤ δ)
    (hsep : 2 * δ < dist (ctr p) (ctr q)) : PSep p q := by
  have hbox : ∀ v u : ℝ × ℝ, dist v u ≤ δ →
      ((v.1, v.2, (1 : ℝ)) : E3) ∈ Set.Icc ((u.1 - δ, u.2 - δ, 1) : E3) (u.1 + δ, u.2 + δ, 1) := by
    intro v u h
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at h
    exact ⟨⟨by simp only; linarith, by simp only; linarith, le_rfl⟩,
      ⟨by simp only; linarith, by simp only; linarith, le_rfl⟩⟩
  refine psep_of_box hm hp hq (fun k hk => hbox _ _ (hv k hk)) (fun k hk => hbox _ _ (hv' k hk)) ?_
  intro w hw w' hw'
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hw
  obtain ⟨⟨a1', a2', a3'⟩, ⟨b1', b2', b3'⟩⟩ := hw'
  simp only at a1 a2 a3 b1 b2 b3 a1' a2' a3' b1' b2' b3'
  have h0 : w.2.2 - w'.2.2 = 0 := by linarith
  simp only [Spl, Prod.fst_sub, Prod.snd_sub]
  rw [h0, zero_pow two_ne_zero]
  by_contra hcon
  have h1 : w.1 - w'.1 = 0 := by nlinarith [sq_nonneg (w.1 - w'.1), sq_nonneg (w.2.1 - w'.2.1)]
  have h2 : w.2.1 - w'.2.1 = 0 := by
    nlinarith [sq_nonneg (w.1 - w'.1), sq_nonneg (w.2.1 - w'.2.1)]
  refine absurd hsep (not_lt.2 ?_)
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma hr_ne_zero {lam : ℝ} (hlam : 0 < lam) {k : E3} (h : massF k ≠ lam) :
    hr lam k ≠ 0 := by
  intro h0
  apply h
  have h1 : k.2.2 = Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) := sub_eq_zero.1 h0
  have h2 : k.2.2 ^ 2 = lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2 := by
    rw [h1, Real.sq_sqrt (by positivity)]
  rw [massF, h2, show lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) = lam ^ 2 by ring,
    Real.sqrt_sq hlam.le]

/-- Dividing by the phase away from the mass shell. -/
private lemma PkOK.divide (hm : 0 < m) {p : Pk} (h : PkOK m μ p)
    (hoff : ∀ k ∈ Set.Icc p.c p.d, massF k ≠ p.lam) :
    ∃ g : E3 → ℂ, PkOK m μ { p with fh := g } ∧ dfh p.lam g = p.fh := by
  have hl : 0 < p.lam := hm.trans_le h.hm
  have hne : ∀ k ∈ tsupport p.fh, Complex.I * ((hr p.lam k : ℝ) : ℂ) ≠ 0 := fun k hk =>
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2
      (hr_ne_zero hl (hoff k (obox_subset _ _ (h.supp hk)))))
  have hsupp : tsupport (fun k => p.fh k * (Complex.I * ((hr p.lam k : ℝ) : ℂ))⁻¹) ⊆
      tsupport p.fh := tsupport_mul_subset_left
  refine ⟨fun k => p.fh k * (Complex.I * ((hr p.lam k : ℝ) : ℂ))⁻¹,
    ⟨h.hU, h.hm, h.hlt, ?_, hsupp.trans h.supp, h.pos, h.shell⟩, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun k => ?_
    by_cases hk : k ∈ tsupport p.fh
    · have h1 : ContDiff ℝ (⊤ : ℕ∞) fun k => Complex.I * ((hr p.lam k : ℝ) : ℂ) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_hr hl))
      exact h.smooth.contDiffAt.mul (h1.contDiffAt.inv (hne k hk))
    · have h1 := notMem_tsupport_iff_eventuallyEq.1 hk
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [h1] with k' hk'
      rw [hk']; simp
  · ext k
    by_cases hk : k ∈ tsupport p.fh
    · change Complex.I * ((hr p.lam k : ℝ) : ℂ) *
        (p.fh k * (Complex.I * ((hr p.lam k : ℝ) : ℂ))⁻¹) = _
      rw [mul_comm (p.fh k), mul_inv_cancel_left₀ (hne k hk)]
    · change Complex.I * ((hr p.lam k : ℝ) : ℂ) *
        (p.fh k * (Complex.I * ((hr p.lam k : ℝ) : ℂ))⁻¹) = _
      rw [image_eq_zero_of_notMem_tsupport hk, zero_mul, mul_zero]

end Packets

end

section

open Filter Topology
open scoped BigOperators

/-! ### Permanent pairings -/

/-- The bosonic pairing of two tuples of possibly different lengths. -/
private noncomputable def pm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r s : ℕ}
    (ψ : Fin r → H) (φ : Fin s → H) : ℂ :=
  if h : r = s then ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ σ i)) else 0

section Perm

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma pm_self {r : ℕ} (ψ φ : Fin r → H) :
    pm ψ φ = ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (σ i)) := by
  simp [pm]

private lemma pm_zero (ψ φ : Fin 0 → H) : pm ψ φ = 1 := by simp [pm_self]

private lemma pm_ne {r s : ℕ} (h : r ≠ s) (ψ : Fin r → H) (φ : Fin s → H) : pm ψ φ = 0 := dite_eq_right h

private lemma pm_eq_zero {r s : ℕ} (ψ : Fin r → H) (φ : Fin s → H) (i : Fin r)
    (h : ∀ j, @inner ℂ H _ (ψ i) (φ j) = 0) : pm ψ φ = 0 := by
  by_cases hrs : r = s
  · subst hrs
    rw [pm_self]
    exact Finset.sum_eq_zero fun σ _ => Finset.prod_eq_zero (Finset.mem_univ i) (h _)
  · exact pm_ne hrs _ _

private lemma pm_eq_zero_right {r s : ℕ} (ψ : Fin r → H) (φ : Fin s → H) (j : Fin s)
    (h : ∀ i, @inner ℂ H _ (ψ i) (φ j) = 0) : pm ψ φ = 0 := by
  by_cases hrs : r = s
  · subst hrs
    rw [pm_self]
    refine Finset.sum_eq_zero fun σ _ => Finset.prod_eq_zero (Finset.mem_univ (σ.symm j)) ?_
    simpa using h _
  · exact pm_ne hrs _ _

/-- Expansion along the first row when only one entry survives. -/
private lemma pm_expand {r s : ℕ} (ψ : Fin (r + 1) → H) (φ : Fin (s + 1) → H) (j : Fin (s + 1))
    (h : ∀ k, k ≠ j → @inner ℂ H _ (ψ 0) (φ k) = 0) :
    pm ψ φ = @inner ℂ H _ (ψ 0) (φ j) *
      pm (fun i : Fin r => ψ i.succ) (fun k : Fin s => φ (j.succAbove k)) := by
  by_cases hrs : r = s
  · subst hrs
    rw [pm_self, pm_self]
    rw [← Equiv.sum_comp (Equiv.mulLeft j.cycleRange.symm)]
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
    refine (congrArg₂ (fun u v : ℂ => u + v) ?_ (Finset.sum_eq_zero ?_)).trans (add_zero _)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Fin.prod_univ_succ]
      simp [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
        Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ]
    · intro k _
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [Fin.prod_univ_succ]
      have h1 : (Equiv.mulLeft j.cycleRange.symm (Equiv.Perm.decomposeFin.symm (k.succ, e))) 0 =
          j.succAbove k := by
        simp [Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cycleRange_symm_succ]
      rw [h1, h _ (Fin.succAbove_ne j k), zero_mul]
  · rw [pm_ne (fun h' => hrs (Nat.succ_injective h')), pm_ne hrs, mul_zero]

/-! ### Symmetric tensors -/

/-- A model of the `r`-fold algebraic tensor power with its inner product. -/
private lemma exists_tensor_power (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r : ℕ) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
      (t : MultilinearMap ℂ (fun _ : Fin r => H) X),
      ∀ x y : Fin r → H, @inner ℂ X _ (t x) (t y) = ∏ i, @inner ℂ H _ (x i) (y i) := by
  induction r with
  | zero =>
    refine ⟨ℂ, inferInstance, inferInstance, MultilinearMap.constOfIsEmpty ℂ _ 1, fun x y => ?_⟩
    simp
  | succ r ih =>
    obtain ⟨X, iX, iX', t, ht⟩ := ih
    let L : H →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin r => H) (TensorProduct ℂ H X) :=
      { toFun := fun v => (TensorProduct.mk ℂ H X v).compMultilinearMap t
        map_add' := fun v w => by ext z; simp
        map_smul' := fun c v => by ext z; simp [TensorProduct.smul_tmul'] }
    refine ⟨TensorProduct ℂ H X, inferInstance, inferInstance, L.uncurryLeft, fun x y => ?_⟩
    rw [LinearMap.uncurryLeft_apply, LinearMap.uncurryLeft_apply, Fin.prod_univ_succ]
    change @inner ℂ (TensorProduct ℂ H X) _ (x 0 ⊗ₜ[ℂ] t (Fin.tail x)) (y 0 ⊗ₜ[ℂ] t (Fin.tail y))
      = _
    rw [TensorProduct.inner_tmul, ht]
    rfl

/-- Two families with the same Gram matrix are matched by a contraction, isometric on the closed
span of the first family. -/
private lemma exists_contraction_of_gram {ι F G : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (p : ι → F) (q : ι → G)
    (hg : ∀ i j, @inner ℂ F _ (p i) (p j) = @inner ℂ G _ (q i) (q j)) :
    ∃ J : F →L[ℂ] G, (∀ i, J (p i) = q i) ∧
      ∀ x ∈ closure (Submodule.span ℂ (Set.range p) : Set F),
      ∀ y ∈ closure (Submodule.span ℂ (Set.range p) : Set F),
        @inner ℂ G _ (J x) (J y) = @inner ℂ F _ x y := by
  let V : Submodule ℂ F := (Submodule.span ℂ (Set.range p)).topologicalClosure
  have hVc : IsClosed (V : Set F) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace V := hVc.completeSpace_coe
  have hpV : ∀ i, p i ∈ V := fun i =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  let ee : ι → V := fun i => ⟨p i, hpV i⟩
  have hnorm : ∀ c : ι →₀ ℂ, ‖Finsupp.linearCombination ℂ q c‖ =
      ‖Finsupp.linearCombination ℂ ee c‖ := by
    intro c
    have h1 : @inner ℂ G _ (Finsupp.linearCombination ℂ q c) (Finsupp.linearCombination ℂ q c)
        = @inner ℂ V _ (Finsupp.linearCombination ℂ ee c) (Finsupp.linearCombination ℂ ee c) := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
        inner_smul_left, inner_smul_right, ← hg]
      rfl
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h1]
  have hdr : DenseRange (Finsupp.linearCombination ℂ ee) := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 x.2 ε hε
    obtain ⟨c, rfl⟩ : ∃ c, Finsupp.linearCombination ℂ p c = y := by
      have : y ∈ LinearMap.range (Finsupp.linearCombination ℂ p) := by
        rw [Finsupp.range_linearCombination]; exact hy
      exact this
    refine ⟨_, ⟨c, rfl⟩, ?_⟩
    have h2 : ((Finsupp.linearCombination ℂ ee c : V) : F) = Finsupp.linearCombination ℂ p c := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum, ee]
    rw [Subtype.dist_eq, h2]
    exact hxy
  let Iso : V →ₗᵢ[ℂ] G := (Finsupp.linearCombination ℂ q).extendOfIsometry hdr hnorm
  have hIso : ∀ i, Iso (ee i) = q i := fun i => by
    have h := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ q) hdr hnorm
      (Finsupp.single i 1)
    simpa using h
  refine ⟨Iso.toContinuousLinearMap ∘L V.orthogonalProjectionOnto, fun i => ?_, fun x hx y hy => ?_⟩
  · have h1 : V.orthogonalProjectionOnto (p i) = ee i :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := V) (ee i)
    change Iso (V.orthogonalProjectionOnto (p i)) = q i
    rw [h1, hIso]
  · have h1 : V.orthogonalProjectionOnto x = ⟨x, hx⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := V) ⟨x, hx⟩
    have h2 : V.orthogonalProjectionOnto y = ⟨y, hy⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := V) ⟨y, hy⟩
    change @inner ℂ G _ (Iso (V.orthogonalProjectionOnto x)) (Iso (V.orthogonalProjectionOnto y)) = _
    rw [h1, h2, Iso.inner_map_map]
    rfl

/-- The symmetric tensors: a Hilbert space with a multilinear map whose Gram matrix is the bosonic
pairing, together with continuity and the comparison with the tensor power norm. -/
private lemma exists_sym_power (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (r : ℕ) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
      (e : MultilinearMap ℂ (fun _ : Fin r => H) F),
      (∀ x y : Fin r → H, @inner ℂ F _ (e x) (e y) = pm x y) ∧ Continuous e ∧
      ∀ (M : ℕ) (ψ : Fin r → H) (coef : Fin M → ℂ) (b : Fin M → Fin r → H) (ε : ℝ), 0 < ε →
        ((∏ i : Fin r, @inner ℂ H _ (ψ i) (ψ i)) -
          (∑ γ : Fin M, coef γ * ∏ i : Fin r, @inner ℂ H _ (ψ i) (b γ i)) -
          (∑ γ : Fin M, star (coef γ) * ∏ i : Fin r, @inner ℂ H _ (b γ i) (ψ i)) +
          (∑ γ₁ : Fin M, ∑ γ₂ : Fin M,
            star (coef γ₁) * coef γ₂ * ∏ i : Fin r, @inner ℂ H _ (b γ₁ i) (b γ₂ i))).re < ε ^ 2 →
        ‖e ψ - ∑ γ, coef γ • e (b γ)‖ ≤ (r.factorial : ℝ) * ε := by
  obtain ⟨X, iX, iX', t, ht⟩ := exists_tensor_power H r
  let F := UniformSpace.Completion X
  let ι : X →L[ℂ] F := UniformSpace.Completion.toComplL
  have hι : ∀ x y : X, @inner ℂ F _ (ι x) (ι y) = @inner ℂ X _ x y := fun x y =>
    UniformSpace.Completion.inner_coe x y
  let κ : ℂ := (((Real.sqrt (r.factorial : ℝ))⁻¹ : ℝ) : ℂ)
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have hκ : (starRingEnd ℂ) κ * κ * (r.factorial : ℂ) = 1 := by
    have h1 : (Real.sqrt (r.factorial : ℝ))⁻¹ * (Real.sqrt (r.factorial : ℝ))⁻¹ *
        (r.factorial : ℝ) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hfac.le, inv_mul_cancel₀ hfac.ne']
    simp only [κ, Complex.conj_ofReal]
    exact_mod_cast h1
  have hκ1 : ‖κ‖ ≤ 1 := by
    simp only [κ, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    refine inv_le_one_of_one_le₀ ?_
    rw [Real.one_le_sqrt]
    exact_mod_cast r.factorial_pos
  let e : MultilinearMap ℂ (fun _ : Fin r => H) F :=
    κ • ∑ σ : Equiv.Perm (Fin r), (ι.toLinearMap.compMultilinearMap t).domDomCongr σ
  have he : ∀ x : Fin r → H, e x = κ • ∑ σ : Equiv.Perm (Fin r), ι (t fun i => x (σ i)) := by
    intro x
    simp only [e, smul_apply, sum_apply]
    rfl
  have hgram : ∀ x y : Fin r → H, @inner ℂ F _ (e x) (e y) = pm x y := by
    intro x y
    rw [he, he, inner_smul_left, inner_smul_right, sum_inner]
    simp only [inner_sum, hι, ht]
    have h1 : ∀ σ : Equiv.Perm (Fin r), ∑ τ : Equiv.Perm (Fin r),
        ∏ i, @inner ℂ H _ (x (σ i)) (y (τ i)) = pm x y := by
      intro σ
      rw [pm_self, ← Equiv.sum_comp (Equiv.mulRight σ)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      exact Equiv.prod_comp σ fun i => @inner ℂ H _ (x i) (y (τ i))
    simp only [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, ← mul_assoc, hκ, one_mul]
  have hnt : ∀ x, ‖t x‖ = ∏ i, ‖x i‖ := by
    intro x
    have h1 := ht x x
    simp only [inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖t x‖ ^ 2 = (∏ i, ‖x i‖) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Complex.ofReal_injective ?_
      push_cast
      exact h1
    exact (pow_left_inj₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg _)
      two_ne_zero).1 h2
  have hct : Continuous t := t.continuous_of_bound 1 fun x => by rw [one_mul, hnt]
  refine ⟨F, inferInstance, inferInstance, inferInstance, e, hgram, ?_, ?_⟩
  · have h1 : (e : (Fin r → H) → F) =
        fun x => κ • ∑ σ : Equiv.Perm (Fin r), ι (t fun i => x (σ i)) := funext he
    rw [h1]
    refine Continuous.const_smul (continuous_finsetSum _ fun σ _ => ?_) κ
    exact ι.continuous.comp (hct.comp (continuous_pi fun i => continuous_apply (σ i)))
  · intro M ψ coef b ε hε hlt
    have hperm : ∀ σ : Equiv.Perm (Fin r),
        ‖t (fun i => ψ (σ i)) - ∑ γ, coef γ • t (fun i => b γ (σ i))‖ ≤ ε := by
      intro σ
      have h1 : ∀ x y : Fin r → H, @inner ℂ X _ (t fun i => x (σ i)) (t fun i => y (σ i)) =
          ∏ i, @inner ℂ H _ (x i) (y i) := fun x y => by
        rw [ht]; exact Equiv.prod_comp σ fun i => @inner ℂ H _ (x i) (y i)
      have h2 : ‖t (fun i => ψ (σ i)) - ∑ γ, coef γ • t (fun i => b γ (σ i))‖ ^ 2 < ε ^ 2 := by
        refine lt_of_eq_of_lt ?_ hlt
        rw [@norm_sq_eq_re_inner ℂ]
        change (_ : ℂ).re = _
        congr 1
        rw [inner_sub_left, inner_sub_right, inner_sub_right, sum_inner, inner_sum, sum_inner]
        simp only [inner_sum, inner_smul_left, inner_smul_right, h1, Complex.star_def]
        have h5 : ∀ x x_1 : Fin M, coef x_1 * ((starRingEnd ℂ) (coef x) *
            ∏ i, @inner ℂ H _ (b x i) (b x_1 i)) = (starRingEnd ℂ) (coef x) * coef x_1 *
            ∏ i, @inner ℂ H _ (b x i) (b x_1 i) := fun x x_1 => by ring
        simp only [h5]
        ring
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 h2 |>.le
    have h3 : e ψ - ∑ γ, coef γ • e (b γ) = κ • ∑ σ : Equiv.Perm (Fin r),
        ι (t (fun i => ψ (σ i)) - ∑ γ, coef γ • t (fun i => b γ (σ i))) := by
      simp only [he, map_sub, map_sum, map_smul, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun γ _ => ?_
      rw [smul_comm]
    rw [h3, norm_smul]
    have hιn : ∀ x : X, ‖ι x‖ = ‖x‖ := fun x => UniformSpace.Completion.norm_coe x
    calc ‖κ‖ * ‖∑ σ : Equiv.Perm (Fin r),
          ι (t (fun i => ψ (σ i)) - ∑ γ, coef γ • t (fun i => b γ (σ i)))‖
        ≤ 1 * ∑ _σ : Equiv.Perm (Fin r), ε := by
          refine mul_le_mul hκ1 ((norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_))
            (norm_nonneg _) zero_le_one
          rw [hιn]; exact hperm σ
      _ = (r.factorial : ℝ) * ε := by
          rw [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]

/-! ### Construction of the multilinear scattering maps -/

/-- From letter families with matching Gram matrices to multilinear maps, with a uniqueness
principle for the extension. -/
private lemma exists_W [CompleteSpace H] (K : Set H) (I : ℕ → Type) (b : ∀ r, I r → Fin r → H)
    (v : ∀ r, I r → H)
    (hgram : ∀ r s (i : I r) (j : I s), @inner ℂ H _ (v r i) (v s j) = pm (b r i) (b s j))
    (hdens : ∀ (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ K) →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (e : MultilinearMap ℂ (fun _ : Fin r => H) F), Continuous e →
        (∀ (M : ℕ) (ψ : Fin r → H) (coef : Fin M → ℂ) (b : Fin M → Fin r → H) (ε : ℝ), 0 < ε →
          ((∏ i : Fin r, @inner ℂ H _ (ψ i) (ψ i)) -
            (∑ γ : Fin M, coef γ * ∏ i : Fin r, @inner ℂ H _ (ψ i) (b γ i)) -
            (∑ γ : Fin M, star (coef γ) * ∏ i : Fin r, @inner ℂ H _ (b γ i) (ψ i)) +
            (∑ γ₁ : Fin M, ∑ γ₂ : Fin M,
              star (coef γ₁) * coef γ₂ * ∏ i : Fin r, @inner ℂ H _ (b γ₁ i) (b γ₂ i))).re < ε ^ 2 →
          ‖e ψ - ∑ γ, coef γ • e (b γ)‖ ≤ (r.factorial : ℝ) * ε) →
        e ψ ∈ closure (Submodule.span ℂ (Set.range fun i => e (b r i)) : Set F)) :
    ∃ W : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H,
      (∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H), (∀ i, ψ i ∈ K) → (∀ j, φ j ∈ K) →
        @inner ℂ H _ (W r ψ) (W s φ) = pm ψ φ) ∧
      (∀ r i, W r (b r i) = v r i) ∧
      (∀ ψ : H, ψ ∈ K → (∀ i, v 1 i = b 1 i 0) → W 1 (fun _ => ψ) = ψ) ∧
      (∀ (V : H →L[ℂ] H), (∀ x y, @inner ℂ H _ (V x) (V y) = @inner ℂ H _ x y) →
        ∀ r, (∀ i : I r, ∃ i' : I r, (∀ j, b r i' j = V (b r i j)) ∧ v r i' = V (v r i)) →
        ∀ ψ : Fin r → H, (∀ i, ψ i ∈ K) → V (W r ψ) = W r fun i => V (ψ i)) := by
  choose F i1 i2 i3 e he hec hecomp using fun r => exists_sym_power H r
  have hJ : ∀ r, ∃ J : F r →L[ℂ] H, (∀ i : I r, J (e r (b r i)) = v r i) ∧
      ∀ x ∈ closure (Submodule.span ℂ (Set.range fun i => e r (b r i)) : Set (F r)),
      ∀ y ∈ closure (Submodule.span ℂ (Set.range fun i => e r (b r i)) : Set (F r)),
        @inner ℂ H _ (J x) (J y) = @inner ℂ (F r) _ x y := fun r =>
    exists_contraction_of_gram (fun i : I r => e r (b r i)) (v r) fun i j => by
      rw [he, hgram]
  choose J hJv hJi using hJ
  have hmem : ∀ r (ψ : Fin r → H), (∀ i, ψ i ∈ K) →
      e r ψ ∈ closure (Submodule.span ℂ (Set.range fun i => e r (b r i)) : Set (F r)) :=
    fun r ψ hψ => hdens r ψ hψ (F r) (e r) (hec r) (hecomp r)
  refine ⟨fun r => (J r).toLinearMap.compMultilinearMap (e r), fun r s ψ φ hψ hφ => ?_, hJv,
    fun ψ hψ h1 => ?_, fun V hV r hVb ψ hψ => ?_⟩
  · change @inner ℂ H _ (J r (e r ψ)) (J s (e s φ)) = _
    by_cases hrs : r = s
    · subst hrs
      rw [hJi r _ (hmem r ψ hψ) _ (hmem r φ hφ), he]
    · rw [pm_ne hrs]
      have h1 : ∀ i : I r, @inner ℂ H _ (J r (e r (b r i))) (J s (e s φ)) = 0 := by
        intro i
        have h2 : Set.EqOn ((innerSL ℂ (J r (e r (b r i)))) ∘L (J s)) (0 : F s →L[ℂ] ℂ)
            (closure (Submodule.span ℂ (Set.range fun i => e s (b s i)) : Set (F s))) := by
          refine ContinuousLinearMap.eqOn_closure_span ?_
          rintro _ ⟨j, rfl⟩
          change @inner ℂ H _ (J r (e r (b r i))) (J s (e s (b s j))) = 0
          rw [hJv, hJv, hgram, pm_ne hrs]
        exact h2 (hmem s φ hφ)
      have h3 : Set.EqOn ((innerSL ℂ (J s (e s φ))) ∘L (J r)) (0 : F r →L[ℂ] ℂ)
          (closure (Submodule.span ℂ (Set.range fun i => e r (b r i)) : Set (F r))) := by
        refine ContinuousLinearMap.eqOn_closure_span ?_
        rintro _ ⟨i, rfl⟩
        change @inner ℂ H _ (J s (e s φ)) (J r (e r (b r i))) = 0
        rw [← inner_conj_symm, h1, map_zero]
      have h4 : @inner ℂ H _ (J s (e s φ)) (J r (e r ψ)) = 0 := h3 (hmem r ψ hψ)
      rw [← inner_conj_symm, h4, map_zero]
  · obtain ⟨A, hA, -⟩ := exists_contraction_of_gram (fun φ : Fin 1 → H => e 1 φ) (fun φ => φ 0)
      fun φ φ' => by rw [he, pm_self]; simp
    have h2 : Set.EqOn (J 1) A
        (closure (Submodule.span ℂ (Set.range fun i => e 1 (b 1 i)) : Set (F 1))) := by
      refine ContinuousLinearMap.eqOn_closure_span ?_
      rintro _ ⟨i, rfl⟩
      change J 1 (e 1 (b 1 i)) = A (e 1 (b 1 i))
      rw [hJv, hA, h1]
    exact (h2 (hmem 1 (fun _ => ψ) fun _ => hψ)).trans (hA _)
  · obtain ⟨Γ, hΓ, -⟩ := exists_contraction_of_gram (fun φ : Fin r → H => e r φ)
      (fun φ => e r fun i => V (φ i)) fun φ φ' => by
        rw [he, he, pm_self, pm_self]
        simp only [hV]
    have h2 : Set.EqOn (V ∘L J r) (J r ∘L Γ)
        (closure (Submodule.span ℂ (Set.range fun i => e r (b r i)) : Set (F r))) := by
      refine ContinuousLinearMap.eqOn_closure_span ?_
      rintro _ ⟨i, rfl⟩
      change V (J r (e r (b r i))) = J r (Γ (e r (b r i)))
      obtain ⟨i', hb, hv⟩ := hVb i
      have h5 := hJv r i'
      rw [funext hb] at h5
      rw [hΓ, hJv, h5, hv]
    have h6 := h2 (hmem r ψ hψ)
    change V (J r (e r ψ)) = J r (Γ (e r ψ)) at h6
    rw [hΓ] at h6
    exact h6

end Perm

end

section

open MeasureTheory Filter Topology
open scoped BigOperators

/-- Mass window of a packet letter. -/
private def Win (α β : ℝ) (p : Pk) : Prop :=
  ∀ k ∈ Set.Icc p.c p.d, α ^ 2 < mk3 k k ∧ mk3 k k < β ^ 2

/-- The string calculus together with the vacuum rules of Step 12 for packet letters. -/
private structure Kl {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (m : ℝ)
    (Φ : List Sch → H) (T : E3 → Sch → Sch) (conjS : Sch → Sch) (μ : H → Measure E3) : Prop where
  D : Dat Φ T conjS
  hm : 0 < m
  hvac : ‖Φ []‖ = 1
  pair : ∀ (p q : Pk) (α β : ℝ), PkOK m μ p → PkOK m μ q → 0 < α → α < β → β - α < m →
    Win α β p → Win α β q → ∀ t L,
    ∫ x : E3, ∫ y : E3, (star (pktF p.lam p.fh t x) * pktF q.lam q.fh t y) •
      Φ (L ++ ((p.U.map conjS).reverse).map (T x) ++ q.U.map (T y)) =
      @inner ℂ H _ (p.vec Φ T) (q.vec Φ T) • Φ L
  adj0 : ∀ p : Pk, PkOK m μ p → ∀ t L,
    ∫ x : E3, star (pktF p.lam p.fh t x) • Φ (L ++ ((p.U.map conjS).reverse).map (T x)) = 0
  der0 : ∀ p : Pk, PkOK m μ p → ∀ t L,
    ∫ y : E3, pktF p.lam (dfh p.lam p.fh) t y • Φ (L ++ p.U.map (T y)) = 0
  const : ∀ p : Pk, PkOK m μ p → ∀ t,
    ∫ y : E3, pktF p.lam p.fh t y • Φ (p.U.map (T y)) = p.vec Φ T

/-- Small letters: narrow mass window and narrow velocity range. -/
private structure Sm {H : Type} (m : ℝ) (μ : H → Measure E3) (α β δ : ℝ) (p : Pk) : Prop where
  ok : PkOK m μ p
  win : Win α β p
  vel : ∀ k ∈ Set.Icc p.c p.d, dist (velF p.lam k) (ctr p) ≤ δ

section Wick

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℝ}
  {Φ : List Sch → H} {T : E3 → Sch → Sch} {conjS : Sch → Sch} {μ : H → Measure E3}

/-- Statement S1 for packet letters. -/
private lemma Kl.cook (K : Kl m Φ T conjS μ) {r : ℕ} {p : Fin r → Pk} (hp : ∀ i, PkOK m μ (p i))
    (hsep : ∀ i j, i ≠ j → PSep (p i) (p j)) :
    (∃ v, Tendsto (fun t => Str Φ T t [] (List.ofFn fun i => (p i).lt)) atTop (𝓝 v)) ∧
    ∃ v, Tendsto (fun t => Str Φ T t [] (List.ofFn fun i => (p i).lt)) atBot (𝓝 v) :=
  K.D.cook (l := fun i => (p i).lt) (dl := fun i => (p i).dlt) (fun _ => rfl)
    (fun i t x => pkt_hasDerivAt (K.hm.trans_le (hp i).hm) (hp i).smooth.continuous
      (compact_of_box (hp i).supp) t x)
    (fun i => ((hp i).reg K.hm).1) (fun i => ((hp i).reg K.hm).2)
    (fun i j hij => (hsep i j hij).2) (fun i t L => K.der0 (p i) (hp i) t L)

omit [CompleteSpace H] in
/-- Letters supported away from their mass shell kill the vacuum. -/
private lemma Kl.off (K : Kl m Φ T conjS μ) {p : Pk} (hp : PkOK m μ p)
    (hoff : ∀ k ∈ Set.Icc p.c p.d, massF k ≠ p.lam) (t : ℝ) (L : List Sch) :
    ∫ y : E3, pktF p.lam p.fh t y • Φ (L ++ p.U.map (T y)) = 0 := by
  obtain ⟨g, hg, hgf⟩ := hp.divide K.hm hoff
  have h := K.der0 _ hg t L
  simp only [hgf] at h
  exact h

omit [CompleteSpace H] in
private lemma Kl.off_vec (K : Kl m Φ T conjS μ) {p : Pk} (hp : PkOK m μ p)
    (hoff : ∀ k ∈ Set.Icc p.c p.d, massF k ≠ p.lam) : p.vec Φ T = 0 :=
  K.off hp hoff 0 []

/-- A separated string with one off-shell letter vanishes asymptotically. -/
private lemma Kl.off_lim (K : Kl m Φ T conjS μ) {r : ℕ} {p : Fin r → Pk} (hp : ∀ i, PkOK m μ (p i))
    (hsep : ∀ i j, i ≠ j → PSep (p i) (p j)) (i : Fin r)
    (hoff : ∀ k ∈ Set.Icc (p i).c (p i).d, massF k ≠ (p i).lam) {F : Filter ℝ}
    (hF : Tendsto (fun t : ℝ => |t|) F atTop) :
    Tendsto (fun t => Str Φ T t [] (List.ofFn fun i => (p i).lt)) F (𝓝 0) := by
  cases r with
  | zero => exact i.elim0
  | succ r =>
    obtain ⟨P, Q, h1, h2, -⟩ := ofFn_split (fun i => (p i).lt) i
    have hPQ : ∀ x ∈ P ++ Q, Sp (p i).lt x := by
      intro x hx
      rw [← h2, List.mem_ofFn] at hx
      obtain ⟨k, rfl⟩ := hx
      exact (hsep i _ (Fin.succAbove_ne i k).symm).1
    have h3 := (K.D.move (b := (p i).lt) [] (by simp) Q P
      (fun x hx => hPQ x (List.mem_append_right _ hx))
      (fun x hx => (hPQ x (List.mem_append_left _ hx)).right)).tendsto hF
    refine h3.congr fun t => ?_
    rw [str_right_zero (fun L => K.off (hp i) hoff t L), sub_zero, List.append_nil, h1]

/-- Separated letters have orthogonal one-particle vectors. -/
private lemma Kl.orth (K : Kl m Φ T conjS μ) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβα : β - α < m)
    {p q : Pk} (hp : PkOK m μ p) (hq : PkOK m μ q) (hwp : Win α β p) (hwq : Win α β q)
    (hsep : PSep p q) : @inner ℂ H _ (p.vec Φ T) (q.vec Φ T) = 0 := by
  have h1 := (K.D.swap (K.D.sp_adj hsep.1) [] [] (by simp) (by simp)).tendsto
    (F := atTop) tendsto_abs_atTop_atTop
  have h2 : ∀ t, Str Φ T t [] ([] ++ [adjL conjS p.lt, q.lt]) - Str Φ T t []
      ([q.lt] ++ [adjL conjS p.lt]) = @inner ℂ H _ (p.vec Φ T) (q.vec Φ T) • Φ [] := fun t => by
    rw [str_right_pair (b := adjL conjS p.lt) (c := q.lt)
      (fun L => K.pair p q α β hp hq hα hαβ hβα hwp hwq t L) [] [],
      str_right_zero (b := adjL conjS p.lt) (fun L => K.adj0 p hp t L), sub_zero]
    rfl
  have h3 := tendsto_nhds_unique (h1.congr h2) tendsto_const_nhds
  have h4 : Φ [] ≠ 0 := fun h => by simpa [h] using K.hvac
  exact (smul_eq_zero.1 h3.symm).resolve_right h4

private lemma Kl.vac (K : Kl m Φ T conjS μ) {p : Pk} (hp : PkOK m μ p) {w : List Lt}
    (hw : ∀ x ∈ w, Reg x) (t : ℝ) :
    @inner ℂ H _ (Str Φ T t [] (p.lt :: w)) (Str Φ T t [] []) = 0 := by
  have h := str_right_zero (b := adjL conjS p.lt) (fun L => K.adj0 p hp t L) [] []
  rw [List.nil_append] at h
  rw [K.D.inner_cons t (hp.reg K.hm).1 hw (by simp), h, inner_zero_right]

/-- **Statement S2 for small letters.** -/
private lemma Kl.wick (K : Kl m Φ T conjS μ) {α β δ : ℝ} (hα : 0 < α) (hαβ : α < β) (hβα : β - α < m)
    (hδ : 0 ≤ δ) {F : Filter ℝ} (hF : Tendsto (fun t : ℝ => |t|) F atTop) :
    ∀ {r s : ℕ} (p : Fin r → Pk) (q : Fin s → Pk),
      (∀ i, Sm m μ α β δ (p i)) → (∀ j, Sm m μ α β δ (q j)) →
      (∀ i j, i ≠ j → 4 * δ < dist (ctr (p i)) (ctr (p j))) →
      (∀ i j, i ≠ j → 4 * δ < dist (ctr (q i)) (ctr (q j))) →
      Tendsto (fun t => @inner ℂ H _ (Str Φ T t [] (List.ofFn fun i => (p i).lt))
        (Str Φ T t [] (List.ofFn fun j => (q j).lt))) F
        (𝓝 (pm (fun i => (p i).vec Φ T) (fun j => (q j).vec Φ T))) := by
  have hsm : ∀ {a b : Pk}, Sm m μ α β δ a → Sm m μ α β δ b → 2 * δ < dist (ctr a) (ctr b) →
      PSep a b := fun ha hb h => psep_of_ctr K.hm ha.ok hb.ok ha.vel hb.vel h
  have hregL : ∀ {n : ℕ} (a : Fin n → Pk), (∀ i, Sm m μ α β δ (a i)) →
      ∀ x ∈ List.ofFn fun i => (a i).lt, Reg x := fun a ha x hx => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact ((ha i).ok.reg K.hm).1
  intro r
  induction r with
  | zero =>
    intro s p q hp hq _ _
    cases s with
    | zero =>
      rw [pm_zero]
      simp only [List.ofFn_zero, Str]
      rw [inner_self_eq_norm_sq_to_K, K.hvac]
      simpa using tendsto_const_nhds
    | succ s =>
      rw [pm_ne (by simp)]
      refine tendsto_const_nhds.congr fun t => ?_
      rw [List.ofFn_zero, List.ofFn_succ, ← inner_conj_symm, K.vac (hq 0).ok
        (hregL (fun j => q j.succ) fun j => hq _), map_zero]
  | succ r ih =>
    intro s p q hp hq hps hqs
    have hPr := hregL (fun i => p i.succ) fun i => hp _
    cases s with
    | zero =>
      rw [pm_ne (by simp)]
      refine tendsto_const_nhds.congr fun t => ?_
      rw [List.ofFn_zero, List.ofFn_succ, K.vac (hp 0).ok hPr]
    | succ s =>
      -- the bra as an adjoint prefix on the ket side
      obtain ⟨P, hP⟩ : ∃ P, P = ((List.ofFn fun i : Fin r => (p i.succ).lt).map
        (adjL conjS)).reverse := ⟨_, rfl⟩
      have hPreg : ∀ x ∈ P, Reg x := by
        intro x hx
        rw [hP, List.mem_reverse, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact K.D.reg_adj (hPr y hy)
      have e1 : ∀ (t : ℝ) (w : List Lt), (∀ x ∈ w, Reg x) →
          @inner ℂ H _ (Str Φ T t [] (List.ofFn fun i => (p i).lt)) (Str Φ T t [] w) =
            @inner ℂ H _ (Φ []) (Str Φ T t [] (P ++ adjL conjS (p 0).lt :: w)) := by
        intro t w hw
        rw [K.D.inner_adj t _ w (hregL p hp) hw, List.ofFn_succ, hP]
        simp
      have e2 : ∀ (t : ℝ) (w : List Lt), (∀ x ∈ w, Reg x) →
          @inner ℂ H _ (Str Φ T t [] (List.ofFn fun i : Fin r => (p i.succ).lt)) (Str Φ T t [] w) =
            @inner ℂ H _ (Φ []) (Str Φ T t [] (P ++ w)) := by
        intro t w hw
        rw [K.D.inner_adj t _ w hPr hw, hP]
      have hq' := hregL q hq
      by_cases hc : ∃ j, dist (ctr (p 0)) (ctr (q j)) ≤ 2 * δ
      · -- one matching letter
        obtain ⟨j, hj⟩ := hc
        have hfar : ∀ k, k ≠ j → 2 * δ < dist (ctr (p 0)) (ctr (q k)) := by
          intro k hk
          by_contra hcon
          have h1 := hqs k j hk
          have h2 := dist_triangle_left (ctr (q k)) (ctr (q j)) (ctr (p 0))
          linarith [not_lt.1 hcon]
        have hpsep : ∀ k, k ≠ j → PSep (p 0) (q k) := fun k hk => hsm (hp 0) (hq k) (hfar k hk)
        rw [pm_expand _ _ j fun k hk =>
          K.orth hα hαβ hβα (hp 0).ok (hq k).ok (hp 0).win (hq k).win (hpsep k hk)]
        have hIH := ih (fun i => p i.succ) (fun k => q (j.succAbove k)) (fun i => hp _)
          (fun k => hq _) (fun i i' h => hps _ _ fun h' => h (Fin.succ_injective _ h'))
          (fun k k' h => hqs _ _ fun h' => h (Fin.succAbove_right_injective h'))
        obtain ⟨Q₁, Q₂, h1, h2, -⟩ := ofFn_split (fun k => (q k).lt) j
        have hQ : ∀ x ∈ Q₁ ++ Q₂, ∃ k, k ≠ j ∧ x = (q k).lt := by
          intro x hx
          rw [← h2, List.mem_ofFn'] at hx
          obtain ⟨k, rfl⟩ := hx
          exact ⟨_, Fin.succAbove_ne j k, rfl⟩
        have hQreg : ∀ x ∈ Q₁ ++ Q₂, Reg x := fun x hx => by
          obtain ⟨k, -, rfl⟩ := hQ x hx
          exact ((hq k).ok.reg K.hm).1
        have hx0 : Reg (adjL conjS (p 0).lt) := K.D.reg_adj ((hp 0).ok.reg K.hm).1
        have hyreg : Reg (q j).lt := ((hq j).ok.reg K.hm).1
        -- move the matching ket letter to the right end
        have m1 := K.D.move (b := (q j).lt) [] (by simp) Q₂ (P ++ adjL conjS (p 0).lt :: Q₁)
          (fun x hx => by
            obtain ⟨k, hk, rfl⟩ := hQ x (List.mem_append_right _ hx)
            refine (hsm (hq j) (hq k) ?_).1
            linarith [hqs j k hk.symm])
          (fun x hx => by
            rcases List.mem_append.1 hx with hx | hx
            · exact hPreg x hx
            · rcases List.mem_cons.1 hx with rfl | hx
              · exact hx0
              · exact hQreg x (List.mem_append_left _ hx))
        -- move the adjoint letter next to it
        have m2 := K.D.move (b := adjL conjS (p 0).lt) [(q j).lt]
          (fun x hx => by rw [List.mem_singleton.1 hx]; exact hyreg) (Q₁ ++ Q₂) P
          (fun x hx => by
            obtain ⟨k, hk, rfl⟩ := hQ x hx
            exact K.D.sp_adj (hpsep k hk).1)
          hPreg
        have m3 : Cl (fun t => Str Φ T t [] (P ++ adjL conjS (p 0).lt ::
            (List.ofFn fun k => (q k).lt)))
            (fun t => @inner ℂ H _ ((p 0).vec Φ T) ((q j).vec Φ T) •
              Str Φ T t [] (P ++ (Q₁ ++ Q₂))) := by
          have h3 : ∀ t, Str Φ T t [] (P ++ (Q₁ ++ Q₂) ++ [adjL conjS (p 0).lt, (q j).lt]) =
              @inner ℂ H _ ((p 0).vec Φ T) ((q j).vec Φ T) • Str Φ T t [] (P ++ (Q₁ ++ Q₂)) :=
            fun t => str_right_pair (b := adjL conjS (p 0).lt) (c := (q j).lt)
              (fun L => K.pair (p 0) (q j) α β (hp 0).ok (hq j).ok hα hαβ hβα (hp 0).win
                (hq j).win t L) _ _
          simp only [← h3]
          rw [h1]
          simp only [List.append_assoc, List.cons_append, List.append_nil] at m1 m2 ⊢
          exact m1.trans m2
        have h4 := (Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := Φ []))
          (m3.tendsto hF)).add (hIH.const_mul (@inner ℂ H _ ((p 0).vec Φ T) ((q j).vec Φ T)))
        rw [inner_zero_right, zero_add] at h4
        refine h4.congr fun t => ?_
        rw [e1 t _ hq', h2, e2 t _ hQreg, inner_sub_right, inner_smul_right]
        ring
      · -- no matching letter
        push Not at hc
        have hpsep : ∀ k, PSep (p 0) (q k) := fun k => hsm (hp 0) (hq k) (hc k)
        rw [pm_eq_zero _ _ 0 fun k =>
          K.orth hα hαβ hβα (hp 0).ok (hq k).ok (hp 0).win (hq k).win (hpsep k)]
        have m1 := K.D.move (b := adjL conjS (p 0).lt) [] (by simp)
          (List.ofFn fun k => (q k).lt) P
          (fun x hx => by
            obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
            exact K.D.sp_adj (hpsep k).1)
          hPreg
        have h4 := Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := Φ [])) (m1.tendsto hF)
        rw [inner_zero_right] at h4
        refine h4.congr fun t => ?_
        rw [str_right_zero (b := adjL conjS (p 0).lt) (fun L => K.adj0 (p 0) (hp 0).ok t L),
          sub_zero, List.append_nil, e1 t _ hq']

end Wick

end

section

open MeasureTheory Filter Topology
open scoped BigOperators Manifold ContDiff

/-! ### Cutting a packet into small pieces -/

private lemma isOpen_obox (c d : E3) : IsOpen (OBox c d) := by
  unfold OBox
  simp only [Set.ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_))))
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

/-- Smooth decomposition subordinate to small boxes. -/
private lemma exists_cut {fh : E3 → ℂ} {c d : E3} (hs : ContDiff ℝ (⊤ : ℕ∞) fh)
    (hsupp : tsupport fh ⊆ OBox c d) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → E3 → ℂ) (c' d' : ι → E3),
      (∀ k, fh k = ∑ i, g i k) ∧ ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i) ∧
        tsupport (g i) ⊆ OBox (c' i) (d' i) ∧ c' i ≤ d' i ∧
        Set.Icc (c' i) (d' i) ⊆ Set.Icc c d ∧
        ∀ k ∈ Set.Icc (c' i) (d' i), ∀ k' ∈ Set.Icc (c' i) (d' i), dist k k' ≤ ρ := by
  let v : E3 := (ρ / 2, ρ / 2, ρ / 2)
  let Q : E3 → Set E3 := fun x => OBox (x - v) (x + v)
  have hQ : ∀ x, Q x ∈ 𝓝 x := fun x => (isOpen_obox _ _).mem_nhds (by
    have : 0 < ρ / 2 := by positivity
    simp only [OBox, v, Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)
  obtain ⟨S, -, hS⟩ := (isCompact_Icc (a := c) (b := d)).elim_nhds_subcover Q fun x _ => hQ x
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E3)) (M := E3)
    (isClosed_tsupport fh) (fun x : S => Q x) (fun x => isOpen_obox _ _) (by
      intro k hk
      obtain ⟨x, hx, hkx⟩ := Set.mem_iUnion₂.1 (hS (obox_subset c d (hsupp hk)))
      exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hkx⟩)
  let G : S → E3 → ℂ := fun x k => ((f x k : ℝ) : ℂ) * fh k
  let c' : S → E3 := fun x => c ⊔ ((x : E3) - v)
  let d' : S → E3 := fun x => d ⊓ ((x : E3) + v)
  have hG : ∀ x : S, ContDiff ℝ (⊤ : ℕ∞) (G x) := fun x => by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (f x) := (f x).contMDiff.contDiff
    exact (Complex.ofRealCLM.contDiff.comp h1).mul hs
  have hsub : ∀ x : S, tsupport (G x) ⊆ OBox (c' x) (d' x) := fun x k hk => by
    have h1 : k ∈ OBox c d := hsupp (tsupport_mul_subset_right hk)
    have h2 : k ∈ Q x := by
      refine hf x (closure_mono ?_ hk)
      intro k' hk'
      rw [Function.mem_support] at hk' ⊢
      intro h0
      apply hk'
      simp [G, h0]
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
    exact ⟨sup_lt_iff.2 ⟨a1, b1⟩, lt_inf_iff.2 ⟨a2, b2⟩, sup_lt_iff.2 ⟨a3, b3⟩,
      lt_inf_iff.2 ⟨a4, b4⟩, sup_lt_iff.2 ⟨a5, b5⟩, lt_inf_iff.2 ⟨a6, b6⟩⟩
  classical
  refine ⟨{x : S // c' x ≤ d' x}, inferInstance, fun x => G x.1, fun x => c' x.1,
    fun x => d' x.1, fun k => ?_, fun x => ⟨hG x.1, hsub x.1, x.2, ?_, ?_⟩⟩
  · rw [← Finset.sum_subtype (Finset.univ.filter fun x : S => c' x ≤ d' x) (by simp)
      fun x => G x k]
    rw [Finset.sum_filter_of_ne]
    · by_cases hk : k ∈ tsupport fh
      · have h1 := f.sum_eq_one hk
        rw [finsum_eq_sum_of_fintype] at h1
        simp only [G]
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, h1, Complex.ofReal_one, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hk]
        simp [G, image_eq_zero_of_notMem_tsupport hk]
    · intro x _ hx
      have h1 := obox_subset _ _ (hsub x (subset_tsupport _ hx))
      exact h1.1.trans h1.2
  · exact Set.Icc_subset_Icc le_sup_left inf_le_left
  · intro k hk k' hk'
    obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := (Set.Icc_subset_Icc le_sup_right inf_le_right hk :
      k ∈ Set.Icc ((x.1 : E3) - v) ((x.1 : E3) + v))
    obtain ⟨⟨a1', a2', a3'⟩, ⟨b1', b2', b3'⟩⟩ := (Set.Icc_subset_Icc le_sup_right inf_le_right hk' :
      k' ∈ Set.Icc ((x.1 : E3) - v) ((x.1 : E3) + v))
    simp only [v, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at a1 a2 a3 b1 b2 b3
    simp only [v, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at a1' a2' a3' b1' b2' b3'
    rw [Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq,
      Real.dist_eq, abs_le, abs_le, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Cutting a packet letter into small packet letters. -/
private lemma PkOK.cut {H : Type} {m : ℝ} {μ : H → Measure E3} {p : Pk} (hp : PkOK m μ p) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Pk), (∀ a, (P a).U = p.U ∧ (P a).lam = p.lam) ∧
      (∀ k, p.fh k = ∑ a, (P a).fh k) ∧ ∀ a, PkOK m μ (P a) ∧ (P a).c ≤ (P a).d ∧
        Set.Icc (P a).c (P a).d ⊆ Set.Icc p.c p.d ∧
        ∀ k ∈ Set.Icc (P a).c (P a).d, ∀ k' ∈ Set.Icc (P a).c (P a).d, dist k k' ≤ ρ := by
  obtain ⟨ι, _, g, c', d', h1, h2⟩ := exists_cut hp.smooth hp.supp hρ
  refine ⟨ι, inferInstance, fun a => ⟨p.U, p.lam, g a, c' a, d' a⟩, fun a => ⟨rfl, rfl⟩, h1,
    fun a => ?_⟩
  obtain ⟨h3, h4, h5, h6, h7⟩ := h2 a
  refine ⟨⟨hp.hU, hp.hm, hp.hlt, h3, h4, fun k hk => hp.pos k (h6 hk), fun ψ => ?_⟩, h5, h6, h7⟩
  refine measure_mono_null (fun k hk => ?_) (hp.shell ψ)
  exact ⟨h6 hk.1, hk.2⟩

section Expand

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {m : ℝ}
  {Φ : List Sch → H} {T : E3 → Sch → Sch} {conjS : Sch → Sch} {μ : H → Measure E3}

/-- Multilinear expansion of a string. -/
private lemma Kl.str_expand (K : Kl m Φ T conjS μ) {r : ℕ} {p : Fin r → Pk} (hp : ∀ i, PkOK m μ (p i))
    {ι : Fin r → Type} [∀ i, Fintype (ι i)] {P : ∀ i, ι i → Pk}
    (hP : ∀ i a, PkOK m μ (P i a)) (hU : ∀ i a, (P i a).U = (p i).U ∧ (P i a).lam = (p i).lam)
    (hsum : ∀ i k, (p i).fh k = ∑ a, (P i a).fh k) (t : ℝ) :
    Str Φ T t [] (List.ofFn fun i => (p i).lt) =
      ∑ f : ∀ i, ι i, Str Φ T t [] (List.ofFn fun i => (P i (f i)).lt) := by
  have hR : ∀ (f : ∀ i, ι i) i, Reg (P i (f i)).lt := fun f i => ((hP i (f i)).reg K.hm).1
  rw [K.D.str_ofFn t [] fun i => ((hp i).reg K.hm).1]
  simp only [fun f => K.D.str_ofFn t [] (hR f)]
  rw [← integral_finsetSum _ fun f _ => K.D.jint_int [] (hR f) t]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h1 : ∀ i, (p i).lt.a t (x i) = ∑ a, (P i a).lt.a t (x i) := fun i => by
    have h2 := pkt_sum (K.hm.trans_le (hp i).hm) (fun a => (hP i a).smooth.continuous)
      (fun a => compact_of_box (hP i a).supp) t (x i)
    rw [show (fun k => ∑ a, (P i a).fh k) = (p i).fh from funext fun k => (hsum i k).symm] at h2
    simp only [Pk.lt, (hU i _).2]
    exact h2
  simp only [jint, h1]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_smul]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Pk.lt, (hU _ _).1]

private lemma Kl.vec_expand (K : Kl m Φ T conjS μ) {p : Pk} (hp : PkOK m μ p)
    {ι : Type} [Fintype ι] {P : ι → Pk} (hP : ∀ a, PkOK m μ (P a))
    (hU : ∀ a, (P a).U = p.U ∧ (P a).lam = p.lam) (hsum : ∀ k, p.fh k = ∑ a, (P a).fh k) :
    p.vec Φ T = ∑ a, (P a).vec Φ T := by
  have h1 : ∀ q : Pk, PkOK m μ q → Integrable fun y : E3 =>
      pktF q.lam q.fh 0 y • Φ (q.U.map (T y)) := fun q hq =>
    K.D.front_int 0 [] (hq.reg K.hm).1 (w := []) (by simp)
  unfold Pk.vec
  rw [← integral_finsetSum _ fun a _ => h1 _ (hP a)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h2 := pkt_sum (K.hm.trans_le hp.hm) (fun a => (hP a).smooth.continuous)
    (fun a => compact_of_box (hP a).supp) 0 x
  rw [show (fun k => ∑ a, (P a).fh k) = p.fh from funext fun k => (hsum k).symm] at h2
  simp only [(hU _).1, (hU _).2]
  rw [h2, Finset.sum_smul]

omit [CompleteSpace H] in
private lemma pm_expand_sum {r s : ℕ} {ι : Fin r → Type} [∀ i, Fintype (ι i)] {κ : Fin s → Type}
    [∀ j, Fintype (κ j)] (x : ∀ i, ι i → H) (y : ∀ j, κ j → H) :
    pm (fun i => ∑ a, x i a) (fun j => ∑ b, y j b) =
      ∑ f : ∀ i, ι i, ∑ g : ∀ j, κ j, pm (fun i => x i (f i)) (fun j => y j (g j)) := by
  by_cases hrs : r = s
  · subst hrs
    obtain ⟨F, _, _, _, e, he, -, -⟩ := exists_sym_power H r
    simp only [← he]
    rw [MultilinearMap.map_sum, MultilinearMap.map_sum, sum_inner]
    simp only [inner_sum]
  · simp only [pm_ne hrs, Finset.sum_const_zero]

/-- Velocity separation of a tuple of packet letters. -/
private def VS {r : ℕ} (p : Fin r → Pk) : Prop :=
  ∀ i j, i ≠ j → ∃ D : ℝ, 0 < D ∧ ∀ k ∈ Set.Icc (p i).c (p i).d, ∀ k' ∈ Set.Icc (p j).c (p j).d,
    D < dist (velF (p i).lam k) (velF (p j).lam k')

private lemma VS.uniform {r : ℕ} {p : Fin r → Pk} (h : VS p) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      ∀ k ∈ Set.Icc (p i).c (p i).d, ∀ k' ∈ Set.Icc (p j).c (p j).d,
        4 * δ < dist (velF (p i).lam k) (velF (p j).lam k') := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => absurd hij h
  · obtain ⟨D, hD, h1⟩ := h i j hij
    have h2 : (0 : ℝ) < D / 4 := by positivity
    filter_upwards [Ioo_mem_nhdsGT h2] with δ hδ _ k hk k' hk'
    have := h1 k hk k' hk'
    linarith [hδ.2]

private lemma continuous_velF {lam : ℝ} (hlam : 0 < lam) : Continuous (velF lam) := by
  have h : ∀ k : E3, Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) ≠ 0 := fun k =>
    (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold velF
  exact (Continuous.div (by fun_prop) (by fun_prop) h).prodMk
    (Continuous.div (by fun_prop) (by fun_prop) h)

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma PkOK.modulus (hm : 0 < m) {p : Pk} (hp : PkOK m μ p) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ k ∈ Set.Icc p.c p.d, ∀ k' ∈ Set.Icc p.c p.d, dist k k' ≤ ρ →
      dist (velF p.lam k) (velF p.lam k') ≤ δ ∧ |mk3 k k - mk3 k' k'| < η := by
  have hc1 : ContinuousOn (velF p.lam) (Set.Icc p.c p.d) :=
    (continuous_velF (hm.trans_le hp.hm)).continuousOn
  have hc2 : ContinuousOn (fun k => mk3 k k) (Set.Icc p.c p.d) := by
    refine Continuous.continuousOn ?_
    unfold mk3; fun_prop
  obtain ⟨ρ₁, h1, h1'⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc1) δ hδ
  obtain ⟨ρ₂, h2, h2'⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc2) η hη
  filter_upwards [Ioo_mem_nhdsGT h1, Ioo_mem_nhdsGT h2] with ρ hρ₁ hρ₂ k hk k' hk' hkk
  exact ⟨(h1' k hk k' hk' (hkk.trans_lt hρ₁.2)).le, by
    simpa [Real.dist_eq] using h2' k hk k' hk' (hkk.trans_lt hρ₂.2)⟩

private lemma mk3_of_mass {lam : ℝ} (hlam : 0 < lam) {k : E3} (h : massF k = lam) : mk3 k k = lam ^ 2 := by
  have h1 : 0 < k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by
    rw [← Real.sqrt_pos]; rw [massF] at h; rw [h]; exact hlam
  rw [← h, massF, Real.sq_sqrt h1.le, mk3]
  ring

/-- **Statement S2.** -/
private lemma Kl.pairing (K : Kl m Φ T conjS μ) {F : Filter ℝ}
    (hF : Tendsto (fun t : ℝ => |t|) F atTop)
    (hFc : ∀ {r : ℕ} {p : Fin r → Pk}, (∀ i, PkOK m μ (p i)) →
      (∀ i j, i ≠ j → PSep (p i) (p j)) →
      ∃ v, Tendsto (fun t => Str Φ T t [] (List.ofFn fun i => (p i).lt)) F (𝓝 v))
    {r s : ℕ} {p : Fin r → Pk} {q : Fin s → Pk} (hp : ∀ i, PkOK m μ (p i))
    (hq : ∀ j, PkOK m μ (q j)) (hpv : VS p) (hqv : VS q) :
    Tendsto (fun t => @inner ℂ H _ (Str Φ T t [] (List.ofFn fun i => (p i).lt))
      (Str Φ T t [] (List.ofFn fun j => (q j).lt))) F
      (𝓝 (pm (fun i => (p i).vec Φ T) (fun j => (q j).vec Φ T))) := by
  have hm := K.hm
  -- a common mass window
  obtain ⟨b, ⟨hb1, hb2⟩, hbp, hbq⟩ : ∃ b : ℝ, (m < b ∧ b < 2 * m) ∧ (∀ i, (p i).lam ≤ b) ∧
      ∀ j, (q j).lam ≤ b := by
    have h1 : ∀ᶠ b in 𝓝[<] (2 * m), b ∈ Set.Ioo m (2 * m) := Ioo_mem_nhdsLT (by linarith)
    have h2 : ∀ᶠ b in 𝓝[<] (2 * m), ∀ i, (p i).lam ≤ b := eventually_all.2 fun i => by
      filter_upwards [Ioo_mem_nhdsLT (hp i).hlt] with b hb using hb.1.le
    have h3 : ∀ᶠ b in 𝓝[<] (2 * m), ∀ j, (q j).lam ≤ b := eventually_all.2 fun j => by
      filter_upwards [Ioo_mem_nhdsLT (hq j).hlt] with b hb using hb.1.le
    exact (h1.and (h2.and h3)).exists
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (2 * m - b) / 3 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hα : 0 < m - ε := by rw [hε]; linarith
  have hαβ : m - ε < b + ε := by linarith
  have hβα : b + ε - (m - ε) < m := by rw [hε]; linarith
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ m ^ 2 - (m - ε) ^ 2 ∧
      η ≤ (b + ε) ^ 2 - b ^ 2 :=
    ⟨min (m ^ 2 - (m - ε) ^ 2) ((b + ε) ^ 2 - b ^ 2), lt_min (by nlinarith) (by nlinarith),
      min_le_left _ _, min_le_right _ _⟩
  -- velocity resolution and momentum resolution
  obtain ⟨δ, ⟨hδp, hδq⟩, hδ0⟩ := ((hpv.uniform.and hqv.uniform).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  obtain ⟨ρ, ⟨hρp, hρq⟩, hρ0⟩ := (((eventually_all.2 fun i => (hp i).modulus hm hδ0 hη0).and
    (eventually_all.2 fun j => (hq j).modulus hm hδ0 hη0)).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  choose ι iι P hPU hPs hP using fun i => (hp i).cut hρ0
  choose κ iκ Q hQU hQs hQ using fun j => (hq j).cut hρ0
  -- properties of the pieces
  have hgen : ∀ {a a' : Pk}, PkOK m μ a → (a'.U = a.U ∧ a'.lam = a.lam) → a.lam ≤ b →
      (∀ k ∈ Set.Icc a.c a.d, ∀ k' ∈ Set.Icc a.c a.d, dist k k' ≤ ρ →
        dist (velF a.lam k) (velF a.lam k') ≤ δ ∧ |mk3 k k - mk3 k' k'| < η) →
      (PkOK m μ a' ∧ a'.c ≤ a'.d ∧ Set.Icc a'.c a'.d ⊆ Set.Icc a.c a.d ∧
        ∀ k ∈ Set.Icc a'.c a'.d, ∀ k' ∈ Set.Icc a'.c a'.d, dist k k' ≤ ρ) →
      (∀ k ∈ Set.Icc a'.c a'.d, dist (velF a'.lam k) (ctr a') ≤ δ) ∧
      ((∃ k ∈ Set.Icc a'.c a'.d, massF k = a'.lam) → Win (m - ε) (b + ε) a') := by
    intro a a' ha hU hab hmod ⟨h1, h2, h3, h4⟩
    refine ⟨fun k hk => ?_, ?_⟩
    · have hc : a'.c ∈ Set.Icc a'.c a'.d := ⟨le_rfl, h2⟩
      rw [ctr, hU.2]
      exact (hmod k (h3 hk) _ (h3 hc) (h4 k hk _ hc)).1
    · rintro ⟨k₀, hk₀, hmass⟩ k hk
      have h5 := (hmod k (h3 hk) k₀ (h3 hk₀) (h4 k hk k₀ hk₀)).2
      rw [mk3_of_mass (hm.trans_le h1.hm) hmass, abs_lt] at h5
      have h6 : m ^ 2 ≤ a'.lam ^ 2 := pow_le_pow_left₀ hm.le h1.hm 2
      have h7 : a'.lam ^ 2 ≤ b ^ 2 :=
        pow_le_pow_left₀ (hm.le.trans h1.hm) (by rw [hU.2]; exact hab) 2
      constructor <;> linarith [h5.1, h5.2]
  have gP := fun i a => hgen (hp i) (hPU i a) (hbp i) (hρp i) (hP i a)
  have gQ := fun j a => hgen (hq j) (hQU j a) (hbq j) (hρq j) (hQ j a)
  have cP : ∀ (f : ∀ i, ι i) i i', i ≠ i' →
      4 * δ < dist (ctr (P i (f i))) (ctr (P i' (f i'))) := fun f i i' hii => by
    rw [ctr, ctr, (hPU i _).2, (hPU i' _).2]
    exact hδp i i' hii _ ((hP i _).2.2.1 ⟨le_rfl, (hP i _).2.1⟩) _
      ((hP i' _).2.2.1 ⟨le_rfl, (hP i' _).2.1⟩)
  have cQ : ∀ (f : ∀ j, κ j) i i', i ≠ i' →
      4 * δ < dist (ctr (Q i (f i))) (ctr (Q i' (f i'))) := fun f i i' hii => by
    rw [ctr, ctr, (hQU i _).2, (hQU i' _).2]
    exact hδq i i' hii _ ((hQ i _).2.2.1 ⟨le_rfl, (hQ i _).2.1⟩) _
      ((hQ i' _).2.2.1 ⟨le_rfl, (hQ i' _).2.1⟩)
  have hδ0' : (0 : ℝ) < δ := hδ0
  have sP : ∀ (f : ∀ i, ι i) i i', i ≠ i' → PSep (P i (f i)) (P i' (f i')) := fun f i i' hii =>
    psep_of_ctr hm (hP i _).1 (hP i' _).1 (gP i _).1 (gP i' _).1 (by linarith [cP f i i' hii])
  have sQ : ∀ (f : ∀ j, κ j) i i', i ≠ i' → PSep (Q i (f i)) (Q i' (f i')) := fun f i i' hii =>
    psep_of_ctr hm (hQ i _).1 (hQ i' _).1 (gQ i _).1 (gQ i' _).1 (by linarith [cQ f i i' hii])
  -- expansion into pieces
  have e1 : (fun i => (p i).vec Φ T) = fun i => ∑ a, (P i a).vec Φ T := funext fun i =>
    K.vec_expand (hp i) (fun a => (hP i a).1) (hPU i) (hPs i)
  have e2 : (fun j => (q j).vec Φ T) = fun j => ∑ a, (Q j a).vec Φ T := funext fun j =>
    K.vec_expand (hq j) (fun a => (hQ j a).1) (hQU j) (hQs j)
  rw [e1, e2, pm_expand_sum]
  have e3 : ∀ t, @inner ℂ H _ (Str Φ T t [] (List.ofFn fun i => (p i).lt))
      (Str Φ T t [] (List.ofFn fun j => (q j).lt)) =
      ∑ f : ∀ i, ι i, ∑ g : ∀ j, κ j, @inner ℂ H _
        (Str Φ T t [] (List.ofFn fun i => (P i (f i)).lt))
        (Str Φ T t [] (List.ofFn fun j => (Q j (g j)).lt)) := fun t => by
    rw [K.str_expand hp (fun i a => (hP i a).1) hPU hPs t,
      K.str_expand hq (fun i a => (hQ i a).1) hQU hQs t, sum_inner]
    simp only [inner_sum]
  simp only [e3]
  refine tendsto_finsetSum _ fun f _ => tendsto_finsetSum _ fun g _ => ?_
  by_cases hon : ∀ i, ∃ k ∈ Set.Icc (P i (f i)).c (P i (f i)).d, massF k = (P i (f i)).lam
  · by_cases hon' : ∀ j, ∃ k ∈ Set.Icc (Q j (g j)).c (Q j (g j)).d, massF k = (Q j (g j)).lam
    · exact K.wick hα hαβ hβα hδ0'.le hF (fun i => P i (f i)) (fun j => Q j (g j))
        (fun i => ⟨(hP i _).1, (gP i _).2 (hon i), (gP i _).1⟩)
        (fun j => ⟨(hQ j _).1, (gQ j _).2 (hon' j), (gQ j _).1⟩) (cP f) (cQ g)
    · push Not at hon'
      obtain ⟨j, hj⟩ := hon'
      obtain ⟨v, hv⟩ := hFc (fun i => (hP i (f i)).1) (sP f)
      have h1 := hv.inner (𝕜 := ℂ) (K.off_lim (fun j => (hQ j (g j)).1) (sQ g) j hj hF)
      rw [inner_zero_right] at h1
      rwa [pm_eq_zero_right _ _ j fun i => by
        rw [K.off_vec (hQ j (g j)).1 hj, inner_zero_right]]
  · push Not at hon
    obtain ⟨i, hi⟩ := hon
    obtain ⟨v, hv⟩ := hFc (fun j => (hQ j (g j)).1) (sQ g)
    have h1 := (K.off_lim (fun i => (hP i (f i)).1) (sP f) i hi hF).inner (𝕜 := ℂ) hv
    rw [inner_zero_left] at h1
    rwa [pm_eq_zero _ _ i fun j => by
      rw [K.off_vec (hP i (f i)).1 hi, inner_zero_left]]

end Expand

end

section

open MeasureTheory Filter Topology
open scoped BigOperators

/-- The full set of hypotheses: string calculus, translations, spectral calculus, mass spectrum. -/
private structure Th {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (m : ℝ)
    (Φ : List Sch → H) (T : E3 → Sch → Sch) (conjS : Sch → Sch) (U : E3 → (H →L[ℂ] H))
    (E : Set E3 → (H →L[ℂ] H)) (μ : H → Measure E3) : Prop where
  K : Kl m Φ T conjS μ
  dense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ
  iso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖
  zero : U (0, 0, 0) = ContinuousLinearMap.id ℂ H
  add : ∀ a b ψ, U (a + b) ψ = U a (U b ψ)
  cont : ∀ ψ, Continuous (fun a => U a ψ)
  trans : ∀ a L, U a (Φ L) = Φ (L.map (T a))
  fin : ∀ ψ, IsFiniteMeasure (μ ψ)
  rep : ∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)
  nrm : ∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal
  mul : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ)
  orth : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
    ∀ ψ₁ ψ₂, @inner ℂ H _ (E A ψ₁) (E B ψ₂) = 0
  comm : ∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)
  urep : ∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
    ∫ k : E3, Complex.exp (Complex.I * ((mk3 k a : ℝ) : ℂ)) ∂(μ ψ)
  cone : ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mk3 k k))} = 0
  ac : ∀ ψ, μ ψ {k | ¬ (0 < k.2.2 ∧ m ≤ massF k ∧ massF k < 2 * m)} = 0 →
    ∀ N : Set (ℝ × ℝ), MeasurableSet N → (volume : Measure (ℝ × ℝ)) N = 0 →
      E {k : ℝ × ℝ × ℝ | (k.1, k.2.1) ∈ N} ψ = 0
  gap : ∀ b : ℝ, m ≤ b → b < 2 * m →
    ∃ F_b : Finset ℝ, (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
      ∀ ψ : H, @inner ℂ H _ (Φ []) ψ = 0 →
        μ ψ {k | m ≤ massF k ∧ massF k ≤ b ∧ massF k ∉ (F_b : Set ℝ)} = 0

/-- The one-particle region below the two-particle threshold. -/
private def K1 {H : Type} (m : ℝ) (μ : H → Measure E3) : Set H :=
  {ψ | μ ψ {k | ¬ (0 < k.2.2 ∧ m ≤ massF k ∧ massF k < 2 * m)} = 0}

private lemma continuous_massF : Continuous massF := by unfold massF; fun_prop

private lemma massF_zero : massF (0, 0, 0) = 0 := by simp [massF]

private lemma measurableSet_cut (m b : ℝ) :
    MeasurableSet {k : E3 | 0 < k.2.2 ∧ m ≤ massF k ∧ massF k ≤ b} := by
  have h1 : Measurable fun k : E3 => k.2.2 := measurable_snd.comp measurable_snd
  exact (measurableSet_lt measurable_const h1).inter
    ((measurableSet_le measurable_const continuous_massF.measurable).inter
      (measurableSet_le continuous_massF.measurable measurable_const))

section Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℝ}
  {Φ : List Sch → H} {T : E3 → Sch → Sch} {conjS : Sch → Sch} {U : E3 → (H →L[ℂ] H)}
  {E : Set E3 → (H →L[ℂ] H)} {μ : H → Measure E3}

private lemma Th.univ (S : Th m Φ T conjS U E μ) (ψ : H) : (μ ψ Set.univ).toReal = ‖ψ‖ ^ 2 := by
  have h1 := S.urep ψ (0, 0, 0)
  rw [S.zero] at h1
  have h2 : ∀ k : E3, Complex.exp (Complex.I * ((mk3 k (0, 0, 0) : ℝ) : ℂ)) = 1 := fun k => by
    simp [mk3]
  simp only [h2, ContinuousLinearMap.id_apply, integral_const] at h1
  rw [inner_self_eq_norm_sq_to_K] at h1
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_pow]
  refine Eq.trans ?_ h1.symm
  simp [Measure.real]

private lemma Th.sub_sq (S : Th m Φ T conjS U E μ) {A : Set E3} (hA : MeasurableSet A) (ψ : H) :
    ‖ψ - E A ψ‖ ^ 2 = (μ ψ Set.univ).toReal - (μ ψ A).toReal := by
  rw [@norm_sub_sq ℂ, ← S.rep A hA, S.nrm A hA, S.univ]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  ring

private lemma Th.fix (S : Th m Φ T conjS U E μ) {A : Set E3} (hA : MeasurableSet A) {ψ : H}
    (h : μ ψ Aᶜ = 0) : E A ψ = ψ := by
  have := S.fin ψ
  have h1 := S.sub_sq hA ψ
  rw [← measure_add_measure_compl hA, h, add_zero, sub_self] at h1
  exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))).symm

private lemma Th.mu_E (S : Th m Φ T conjS U E μ) {A B : Set E3} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (ψ : H) : μ (E A ψ) B = μ ψ (B ∩ A) := by
  have := S.fin ψ
  have := S.fin (E A ψ)
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  rw [← S.nrm B hB, ← S.mul B A hB hA, S.nrm _ (hB.inter hA)]

/-- The vacuum sits at zero momentum. -/
private lemma Th.vac_mu (S : Th m Φ T conjS U E μ) : μ (Φ []) {(0, 0, 0)}ᶜ = 0 := by
  have := S.fin (Φ [])
  have hcos : ∀ a : E3, ∀ᵐ k ∂(μ (Φ [])), Real.cos (mk3 k a) = 1 := by
    intro a
    have hmk : Continuous fun k => mk3 k a := continuous_mk3 a
    have h1 := S.urep (Φ []) a
    rw [S.trans, List.map_nil, inner_self_eq_norm_sq_to_K, S.K.hvac] at h1
    have hint : Integrable (fun k => Complex.exp (Complex.I * ((mk3 k a : ℝ) : ℂ))) (μ (Φ [])) := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun k => ?_)
      rw [norm_expI]
    have h2 : ∫ k, Real.cos (mk3 k a) ∂(μ (Φ [])) = 1 := by
      have h3 := congrArg Complex.re h1
      rw [← RCLike.re_eq_complex_re, ← integral_re hint] at h3
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun k => ?_)) (h3.symm.trans (by simp))
      change Real.cos (mk3 k a) = (Complex.exp (Complex.I * ((mk3 k a : ℝ) : ℂ))).re
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    have hic : Integrable (fun k => Real.cos (mk3 k a)) (μ (Φ [])) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop)
        (Eventually.of_forall fun k => Real.abs_cos_le_one _)
    have h4 : ∫ k, (1 - Real.cos (mk3 k a)) ∂(μ (Φ [])) = 0 := by
      rw [integral_sub (integrable_const _) hic, h2, integral_const]
      have h5 := S.univ (Φ [])
      rw [S.K.hvac] at h5
      simp only [Measure.real, h5]
      simp
    have h6 := (integral_eq_zero_iff_of_nonneg
      (fun k => sub_nonneg.2 (Real.cos_le_one _)) ((integrable_const _).sub hic)).1 h4
    filter_upwards [h6] with k hk
    have : 1 - Real.cos (mk3 k a) = 0 := hk
    linarith
  have hall : ∀ᵐ k ∂(μ (Φ [])), ∀ n : ℕ,
      Real.cos (mk3 k (1 / ((n : ℝ) + 1), 0, 0)) = 1 ∧
      Real.cos (mk3 k (0, 1 / ((n : ℝ) + 1), 0)) = 1 ∧
      Real.cos (mk3 k (0, 0, 1 / ((n : ℝ) + 1))) = 1 :=
    ae_all_iff.2 fun n => (hcos _).and ((hcos _).and (hcos _))
  have hz : ∀ x : ℝ, (∀ n : ℕ, Real.cos (x * (1 / ((n : ℝ) + 1))) = 1) → x = 0 := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : |x * (1 / ((n : ℝ) + 1))| < 1 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)), mul_one_div,
        div_lt_one hn0]
      linarith
    have hpi := Real.two_le_pi
    rw [abs_lt] at h1
    have h2 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 (hx n)
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (by positivity)
  have hae : ∀ᵐ k ∂(μ (Φ [])), k = ((0, 0, 0) : E3) := by
    filter_upwards [hall] with k hk
    have h1 := hz k.1 fun n => by
      have := (hk n).1
      simp only [mk3, mul_zero, zero_sub, sub_zero, Real.cos_neg] at this
      exact this
    have h2 := hz k.2.1 fun n => by
      have := (hk n).2.1
      simp only [mk3, mul_zero, zero_sub, sub_zero, Real.cos_neg] at this
      exact this
    have h3 := hz k.2.2 fun n => by
      have := (hk n).2.2
      simp only [mk3, mul_zero, sub_zero] at this
      exact this
    exact Prod.ext h1 (Prod.ext h2 h3)
  exact hae

private lemma Th.vac_orth (S : Th m Φ T conjS U E μ) {A : Set E3} (hA : MeasurableSet A)
    (h0 : ((0, 0, 0) : E3) ∉ A) (ψ : H) : @inner ℂ H _ (Φ []) (E A ψ) = 0 := by
  have h1 := S.fix (measurableSet_singleton _) S.vac_mu
  rw [← h1]
  exact S.orth _ _ (measurableSet_singleton _) hA (Set.disjoint_singleton_left.2 h0) _ _

/-- The mass spectrum up to `b₁` with an empty window above it. -/
private lemma Th.window (S : Th m Φ T conjS U E μ) {b₁ : ℝ} (hb : m ≤ b₁) (hb' : b₁ < 2 * m) :
    ∃ (F : Finset ℝ) (α β : ℝ), (∀ lam ∈ F, m ≤ lam ∧ lam ≤ b₁) ∧ 0 < α ∧ α < m ∧ b₁ < β ∧
      β - α < m ∧ (∀ ψ, μ ψ {k | α < massF k ∧ massF k < β ∧ massF k ∉ (F : Set ℝ)} = 0) := by
  classical
  have hm := S.K.hm
  obtain ⟨b₂, hb₂, hb₂'⟩ := exists_between hb'
  obtain ⟨F₂, hF₂, hgap⟩ := S.gap b₂ (hb.trans hb₂.le) hb₂'
  obtain ⟨β, hβ1, hβ2⟩ : ∃ β, (∀ lam ∈ F₂, b₁ < lam → β < lam) ∧ β ∈ Set.Ioo b₁ b₂ := by
    have h1 : ∀ᶠ β in 𝓝[>] b₁, ∀ lam ∈ F₂, b₁ < lam → β < lam := by
      refine (Finset.eventually_all F₂).2 fun lam _ => ?_
      by_cases h : b₁ < lam
      · filter_upwards [Ioo_mem_nhdsGT h] with β hβ _ using hβ.2
      · exact Eventually.of_forall fun _ h' => absurd h' h
    have h2 : ∀ᶠ β in 𝓝[>] b₁, β ∈ Set.Ioo b₁ b₂ := Ioo_mem_nhdsGT hb₂
    exact (h1.and h2).exists
  obtain ⟨α, hα1, hα2⟩ := exists_between (max_lt (by linarith [hβ2.2] : β - m < m) hm)
  have hα0 : 0 < α := (le_max_right _ _).trans_lt hα1
  have hαβ : β - m < α := (le_max_left _ _).trans_lt hα1
  refine ⟨F₂.filter (· ≤ b₁), α, β, fun lam hlam => ?_, hα0, hα2, hβ2.1, by linarith, fun ψ => ?_⟩
  · rw [Finset.mem_filter] at hlam
    exact ⟨(hF₂ lam hlam.1).1, hlam.2⟩
  · obtain ⟨A, hAdef⟩ : ∃ A : Set E3, A = {k | α < massF k ∧ massF k < β ∧
        massF k ∉ ((F₂.filter (· ≤ b₁) : Finset ℝ) : Set ℝ)} := ⟨_, rfl⟩
    have hmc := continuous_massF
    have hA : MeasurableSet A := by
      rw [hAdef]
      exact (measurableSet_lt measurable_const hmc.measurable).inter
        ((measurableSet_lt hmc.measurable measurable_const).inter
          (hmc.measurable (Finset.measurableSet _)).compl)
    have h0 : ((0, 0, 0) : E3) ∉ A := by
      rw [hAdef]
      intro h
      have h1 := h.1
      rw [massF_zero] at h1
      linarith
    have h1 := hgap (E A ψ) (S.vac_orth hA h0 ψ)
    have h2 := S.cone (E A ψ)
    have h3 : μ (E A ψ) A = 0 := by
      refine measure_mono_null (t := _ ∪ _) (fun k hk => ?_) (measure_union_null h1 h2)
      rw [hAdef] at hk
      obtain ⟨g1, g2, g3⟩ := hk
      by_cases hc : k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mk3 k k)
      · refine Or.inl ⟨?_, g2.le.trans hβ2.2.le, fun hmem => g3 ?_⟩
        · rcases hc with rfl | hc
          · rw [massF_zero] at g1; linarith
          · refine Real.le_sqrt_of_sq_le (hc.2.trans (le_of_eq ?_))
            unfold mk3; ring
        · rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨hmem, not_lt.1 fun hlt => ?_⟩
          exact absurd (hβ1 _ hmem hlt) (not_lt.2 g2.le)
      · exact Or.inr hc
    rw [← hAdef]
    rwa [S.mu_E hA hA, Set.inter_self] at h3

/-- The spectral cutoffs `m ≤ mass ≤ b` exhaust the one-particle region. -/
private lemma Th.exhaust (S : Th m Φ T conjS U E μ) {ψ : H} (hψ : ψ ∈ K1 m μ) {b : ℕ → ℝ}
    (hb : Monotone b) (hlim : Tendsto b atTop (𝓝 (2 * m))) :
    Tendsto (fun n => E {k | 0 < k.2.2 ∧ m ≤ massF k ∧ massF k ≤ b n} ψ) atTop (𝓝 ψ) := by
  have := S.fin ψ
  have hA : ∀ n, MeasurableSet {k : E3 | 0 < k.2.2 ∧ m ≤ massF k ∧ massF k ≤ b n} := fun n =>
    measurableSet_cut m (b n)
  have h1 : Tendsto (fun n => μ ψ {k : E3 | 0 < k.2.2 ∧ m ≤ massF k ∧ massF k ≤ b n}) atTop
      (𝓝 (μ ψ (⋃ n, {k : E3 | 0 < k.2.2 ∧ m ≤ massF k ∧ massF k ≤ b n}))) :=
    tendsto_measure_iUnion_atTop fun n n' hn k hk => ⟨hk.1, hk.2.1, hk.2.2.trans (hb hn)⟩
  have h2 : μ ψ (⋃ n, {k : E3 | 0 < k.2.2 ∧ m ≤ massF k ∧ massF k ≤ b n}) = μ ψ Set.univ := by
    have hU : MeasurableSet (⋃ n, {k : E3 | 0 < k.2.2 ∧ m ≤ massF k ∧ massF k ≤ b n}) :=
      MeasurableSet.iUnion hA
    rw [← measure_add_measure_compl hU]
    have h3 : μ ψ (⋃ n, {k : E3 | 0 < k.2.2 ∧ m ≤ massF k ∧ massF k ≤ b n})ᶜ = 0 := by
      refine measure_mono_null (fun k hk => ?_) hψ
      rintro ⟨g1, g2, g3⟩
      apply hk
      obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds g3)).exists
      exact Set.mem_iUnion.2 ⟨n, g1, g2, hn.le⟩
    rw [h3, add_zero]
  rw [h2] at h1
  have h4 := (ENNReal.tendsto_toReal (measure_ne_top (μ ψ) Set.univ)).comp h1
  have h5 : Tendsto (fun n => ‖ψ - E {k | 0 < k.2.2 ∧ m ≤ massF k ∧ massF k ≤ b n} ψ‖ ^ 2) atTop
      (𝓝 0) := by
    have h6 := (tendsto_const_nhds (x := (μ ψ Set.univ).toReal)).sub h4
    rw [sub_self] at h6
    exact h6.congr fun n => (S.sub_sq (hA n) ψ).symm
  have h7 : Tendsto (fun n => ‖ψ - E {k | 0 < k.2.2 ∧ m ≤ massF k ∧ massF k ≤ b n} ψ‖) atTop
      (𝓝 0) := by
    have h8 := (Real.continuous_sqrt.tendsto 0).comp h5
    rw [Real.sqrt_zero] at h8
    refine h8.congr fun n => ?_
    simp [Real.sqrt_sq]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (h7.congr fun n => norm_sub_rev _ _)

end Spectral

/-! ### Separated families -/

/-- Pairwise separated admissible letters, with their velocity boxes. -/
private def SepFam {H : Type} (m : ℝ) (μ : H → Measure E3) {r : ℕ} (p : Fin r → Pk) : Prop :=
  (∀ i, PkOK m μ (p i)) ∧ ∃ lo hi : Fin r → E3,
    (∀ i, ∀ k ∈ Set.Icc (p i).c (p i).d,
      ((velF (p i).lam k).1, (velF (p i).lam k).2, (1 : ℝ)) ∈ Set.Icc (lo i) (hi i)) ∧
    ∀ i j, i ≠ j → ∀ w ∈ Set.Icc (lo i) (hi i), ∀ w' ∈ Set.Icc (lo j) (hi j), Spl (w - w')

section Final

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {m : ℝ}
  {Φ : List Sch → H} {T : E3 → Sch → Sch} {conjS : Sch → Sch} {U : E3 → (H →L[ℂ] H)}
  {E : Set E3 → (H →L[ℂ] H)} {μ : H → Measure E3}

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
private lemma SepFam.psep (hm : 0 < m) {r : ℕ} {p : Fin r → Pk} (h : SepFam m μ p) :
    ∀ i j, i ≠ j → PSep (p i) (p j) := by
  obtain ⟨h1, lo, hi, h2, h3⟩ := h
  exact fun i j hij => psep_of_box hm (h1 i) (h1 j) (h2 i) (h2 j) (h3 i j hij)

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
private lemma SepFam.vs {r : ℕ} {p : Fin r → Pk} (h : SepFam m μ p) : VS p := by
  obtain ⟨-, lo, hi, h2, h3⟩ := h
  intro i j hij
  obtain ⟨δ, hδ, h4⟩ := sec5_step11C_velocity_boxes_spacelike_for_large_times_proof
    (lo i) (hi i) (lo j) (hi j) (h3 i j hij)
  obtain ⟨T0, hT0⟩ := h4 0
  refine ⟨δ, hδ, fun k hk k' hk' => ?_⟩
  by_contra hcon
  rw [not_lt, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hcon
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := h2 i k hk
  obtain ⟨⟨a1', a2', a3'⟩, ⟨b1', b2', b3'⟩⟩ := h2 j k' hk'
  simp only at a1 a2 a3 b1 b2 b3 a1' a2' a3' b1' b2' b3'
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩ := hcon
  have h5 := hT0 |T0| (by rw [abs_abs]; exact le_abs_self _)
    ((velF (p i).lam k).1, (velF (p i).lam k).2, 1)
    ⟨⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩,
      ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩⟩
    ((velF (p i).lam k).1, (velF (p i).lam k).2, 1)
    ⟨⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩,
      ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩⟩ 0 (by simp)
  simp at h5

/-! ### Translations -/

/-- The translated letter. -/
private def shL (a : E3) (x : Lt) : Lt := ⟨x.B, fun t y => x.a t (y - a)⟩

private lemma Th.str_trans [CompleteSpace H] (S : Th m Φ T conjS U E μ) (a : E3) (t : ℝ) :
    ∀ (w : List Lt) (L : List Sch), (∀ x ∈ w, Reg x) →
      U a (Str Φ T t L w) = Str Φ T t (L.map (T a)) (w.map (shL a))
  | [], L, _ => S.trans a L
  | x :: w, L, hw => by
    have hw' : ∀ y ∈ w, Reg y := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    have hB : ∀ y, (x.B.map (T y)).map (T a) = x.B.map (T (y + a)) := fun y => by
      rw [List.map_map]
      refine List.map_congr_left fun f _ => ?_
      ext z
      simp only [Function.comp_apply, S.K.D.hT]
      congr 1; abel
    rw [List.map_cons, Str, Str,
      ← ContinuousLinearMap.integral_comp_comm _ (S.K.D.front_int t L (hw x List.mem_cons_self) hw')]
    simp only [map_smul, S.str_trans a t w _ hw', List.map_append, hB]
    conv_rhs => rw [← integral_add_right_eq_self (μ := volume) _ a]
    simp only [shL, add_sub_cancel_right]

private noncomputable def Pk.sh (a : E3) (p : Pk) : Pk :=
  { p with fh := fun k => p.fh k * Complex.exp (Complex.I * ((mk3 k a : ℝ) : ℂ)) }

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
private lemma PkOK.sh {p : Pk} (h : PkOK m μ p) (a : E3) : PkOK m μ (p.sh a) := by
  refine ⟨h.hU, h.hm, h.hlt, h.smooth.mul ?_, tsupport_mul_subset_left.trans h.supp, h.pos, h.shell⟩
  refine Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_))
  change ContDiff ℝ (⊤ : ℕ∞) fun k : ℝ × ℝ × ℝ => k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
  fun_prop

private lemma lt_sh (p : Pk) (a : E3) : (p.sh a).lt = shL a p.lt := by
  unfold Pk.lt shL Pk.sh
  congr 1
  funext t x
  unfold pktF
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [mk3, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
private lemma SepFam.sh {r : ℕ} {p : Fin r → Pk} (h : SepFam m μ p) (a : E3) :
    SepFam m μ fun i => (p i).sh a :=
  ⟨fun i => (h.1 i).sh a, h.2⟩

omit [InnerProductSpace ℂ H] in
private lemma vec_eq [InnerProductSpace ℂ H] (p : Pk) : p.vec Φ T = Str Φ T 0 [] [p.lt] := rfl

private lemma Th.vec_sh [CompleteSpace H] (S : Th m Φ T conjS U E μ) {p : Pk} (hp : PkOK m μ p) (a : E3) :
    (p.sh a).vec Φ T = U a (p.vec Φ T) := by
  rw [vec_eq, vec_eq, S.str_trans a 0 [p.lt] [] (by simpa using (hp.reg S.K.hm).1), lt_sh]
  rfl

/-! ### Assembly -/

/-- Density of separated letter tensors. -/
private lemma Th.density [CompleteSpace H] (S : Th m Φ T conjS U E μ) {r : ℕ} (ψ : Fin r → H)
    (hψ : ∀ i, ψ i ∈ K1 m μ) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : MultilinearMap ℂ (fun _ : Fin r => H) F) (he : Continuous e)
    (hcomp : ∀ (M : ℕ) (ψ : Fin r → H) (coef : Fin M → ℂ) (b : Fin M → Fin r → H) (ε : ℝ), 0 < ε →
      ((∏ i : Fin r, @inner ℂ H _ (ψ i) (ψ i)) -
        (∑ γ : Fin M, coef γ * ∏ i : Fin r, @inner ℂ H _ (ψ i) (b γ i)) -
        (∑ γ : Fin M, star (coef γ) * ∏ i : Fin r, @inner ℂ H _ (b γ i) (ψ i)) +
        (∑ γ₁ : Fin M, ∑ γ₂ : Fin M,
          star (coef γ₁) * coef γ₂ * ∏ i : Fin r, @inner ℂ H _ (b γ₁ i) (b γ₂ i))).re < ε ^ 2 →
      ‖e ψ - ∑ γ, coef γ • e (b γ)‖ ≤ (r.factorial : ℝ) * ε) :
    e ψ ∈ closure (Submodule.span ℂ (Set.range fun p : {p : Fin r → Pk // SepFam m μ p} =>
      e fun i => (p.1 i).vec Φ T) : Set F) := by
  have hm := S.K.hm
  have hfin := S.fin
  have hmc := continuous_massF
  -- it is enough to treat the spectral cutoffs
  suffices hcut : ∀ b₁ : ℝ, m ≤ b₁ → b₁ < 2 * m →
      e (fun i => E {k | 0 < k.2.2 ∧ m ≤ massF k ∧ massF k ≤ b₁} (ψ i)) ∈
        closure (Submodule.span ℂ (Set.range fun p : {p : Fin r → Pk // SepFam m μ p} =>
          e fun i => (p.1 i).vec Φ T) : Set F) by
    let b : ℕ → ℝ := fun n => 2 * m - m * (1 / ((n : ℝ) + 1))
    have hb : Monotone b := fun n n' hn => by
      have h1 : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_le_one_div hn
      have h2 := mul_le_mul_of_nonneg_left h1 hm.le
      simp only [b]; linarith
    have hlim : Tendsto b atTop (𝓝 (2 * m)) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul m
      have h2 := (tendsto_const_nhds (x := 2 * m)).sub h1
      rw [mul_zero, sub_zero] at h2
      exact h2
    have h3 : Tendsto (fun n => e fun i =>
        E {k | 0 < k.2.2 ∧ m ≤ massF k ∧ massF k ≤ b n} (ψ i)) atTop (𝓝 (e ψ)) :=
      (he.tendsto ψ).comp (tendsto_pi_nhds.2 fun i => S.exhaust (hψ i) hb hlim)
    refine isClosed_closure.mem_of_tendsto h3 (Eventually.of_forall fun n => hcut _ ?_ ?_)
    · have h4 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [n.cast_nonneg (α := ℝ)]
      have := mul_le_mul_of_nonneg_left h4 hm.le
      simp only [b]; linarith
    · have h4 : 0 < m * (1 / ((n : ℝ) + 1)) := by positivity
      simp only [b]; linarith
  intro b₁ hb₁ hb₁'
  obtain ⟨F_b, α, β, hF, hα, hαm, hbβ, hβα, hwin⟩ := S.window hb₁ hb₁'
  have hA := measurableSet_cut m b₁
  have hB : MeasurableSet {k : E3 | massF k ∉ (F_b : Set ℝ)} :=
    (hmc.measurable (Finset.measurableSet F_b)).compl
  have hsupp : ∀ i, μ (E {k | 0 < k.2.2 ∧ m ≤ massF k ∧ massF k ≤ b₁} (ψ i))
      {k | massF k ∉ (F_b : Set ℝ)} = 0 := fun i => by
    rw [S.mu_E hA hB]
    refine measure_mono_null (fun k hk => ?_) (hwin (ψ i))
    exact ⟨hαm.trans_le hk.2.2.1, hk.2.2.2.trans_lt hbβ, hk.1⟩
  have hac : ∀ ψ, μ ψ {k | massF k ∉ (F_b : Set ℝ)} = 0 →
      ∀ N : Set (ℝ × ℝ), MeasurableSet N → (volume : Measure (ℝ × ℝ)) N = 0 →
        E {k : ℝ × ℝ × ℝ | (k.1, k.2.1) ∈ N} ψ = 0 := by
    intro φ hφ
    refine S.ac φ (measure_mono_null (t := _ ∪ _) (fun k hk => ?_) (measure_union_null hφ (S.cone φ)))
    by_cases hc : k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mk3 k k)
    · refine Or.inl fun hmem => hk ?_
      have h1 := hF _ hmem
      refine ⟨?_, h1.1, h1.2.trans_lt hb₁'⟩
      rcases hc with rfl | hc
      · rw [massF_zero] at h1; linarith [h1.1]
      · exact hc.1
    · exact Or.inr hc
  have key := (sec5_step13ab_local_cyclicity_and_separated_letter_density_proof m b₁ hm hb₁ hb₁'
    Φ T S.K.D.hT S.K.D.hlin S.K.D.hbound S.dense U S.iso S.zero S.add S.cont S.trans E μ F_b hF
    S.rep S.nrm S.mul S.orth S.comm S.urep S.cone hac α β hα hαm hbβ hβα hwin).2 r
    (fun i => E {k | 0 < k.2.2 ∧ m ≤ massF k ∧ massF k ≤ b₁} (ψ i)) hsupp
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast r.factorial_pos
  have hε' : 0 < ε / (2 * (r.factorial : ℝ)) := by positivity
  obtain ⟨M, coef, U_l, lam_l, fh_l, c_l, d_l, lo_l, hi_l, hadm, hsep, hlt⟩ := key _ hε'
  let P : Fin M → Fin r → Pk := fun γ i => ⟨U_l γ i, lam_l γ i, fh_l γ i, c_l γ i, d_l γ i⟩
  have hP : ∀ γ, SepFam m μ (P γ) := fun γ => by
    refine ⟨fun i => ?_, lo_l γ, hi_l γ, fun i => (hadm γ i).2.2.2.2.2.2, hsep γ⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := hadm γ i
    exact ⟨g1, (hF _ g2).1, (hF _ g2).2.trans_lt hb₁', g3, g4, fun k hk => (g5 k hk).1, g6⟩
  refine ⟨∑ γ, coef γ • e fun i => (P γ i).vec Φ T, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun γ _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨P γ, hP γ⟩, rfl⟩)
  · rw [dist_eq_norm]
    refine (hcomp M _ coef (fun γ i => (P γ i).vec Φ T) _ hε' hlt).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

/-- Scattering maps along one time direction. -/
private lemma Th.scatter [CompleteSpace H] (S : Th m Φ T conjS U E μ) {F : Filter ℝ} [F.NeBot]
    (hF : Tendsto (fun t : ℝ => |t|) F atTop)
    (hFc : ∀ {r : ℕ} {p : Fin r → Pk}, (∀ i, PkOK m μ (p i)) →
      (∀ i j, i ≠ j → PSep (p i) (p j)) →
      ∃ v, Tendsto (fun t => Str Φ T t [] (List.ofFn fun i => (p i).lt)) F (𝓝 v)) :
    ∃ W : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H,
      (∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H), (∀ i, ψ i ∈ K1 m μ) → (∀ j, φ j ∈ K1 m μ) →
        @inner ℂ H _ (W r ψ) (W s φ) = pm ψ φ) ∧
      (∀ ψ : Fin 0 → H, W 0 ψ = Φ []) ∧
      (∀ ψ : H, ψ ∈ K1 m μ → W 1 (fun _ => ψ) = ψ) ∧
      (∀ (a : E3) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ K1 m μ) →
        U a (W r ψ) = W r fun i => U a (ψ i)) ∧
      ∀ (r : ℕ) (p : Fin r → Pk), SepFam m μ p →
        Tendsto (fun t => Str Φ T t [] (List.ofFn fun i => (p i).lt)) F
          (𝓝 (W r fun i => (p i).vec Φ T)) := by
  have hm := S.K.hm
  choose v hv using fun (r : ℕ) (p : {p : Fin r → Pk // SepFam m μ p}) =>
    hFc p.2.1 (p.2.psep hm)
  obtain ⟨W, h1, h2, h3, h4⟩ := exists_W (K1 m μ) (fun r => {p : Fin r → Pk // SepFam m μ p})
    (fun r p i => (p.1 i).vec Φ T) v
    (fun r s p q => tendsto_nhds_unique ((hv r p).inner (𝕜 := ℂ) (hv s q))
      (S.K.pairing hF hFc p.2.1 q.2.1 p.2.vs q.2.vs))
    (fun r ψ hψ F _ _ _ e he hc => S.density ψ hψ F e he hc)
  refine ⟨W, h1, fun ψ => ?_, fun ψ hψ => h3 ψ hψ fun p => ?_, fun a r ψ hψ => ?_, fun r p hp => ?_⟩
  · let p₀ : {p : Fin 0 → Pk // SepFam m μ p} :=
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0⟩
    have h5 := h2 0 p₀
    have h6 : Tendsto (fun t => Str Φ T t [] (List.ofFn fun i => (p₀.1 i).lt)) F (𝓝 (Φ [])) := by
      simp only [List.ofFn_zero, Str]
      exact tendsto_const_nhds
    rw [tendsto_nhds_unique (hv 0 p₀) h6] at h5
    rw [← h5]
    exact congrArg (W 0) (Subsingleton.elim _ _)
  · refine tendsto_nhds_unique (hv 1 p) (tendsto_const_nhds.congr fun t => ?_)
    rw [← S.K.const _ (p.2.1 0) t]
    rfl
  · refine h4 (U a) (fun x y => ?_) r (fun p => ?_) ψ hψ
    · exact (⟨(U a).toLinearMap, S.iso a⟩ : H →ₗᵢ[ℂ] H).inner_map_map x y
    · refine ⟨⟨fun i => (p.1 i).sh a, p.2.sh a⟩, fun j => S.vec_sh (p.2.1 j) a, ?_⟩
      refine tendsto_nhds_unique (hv r _) ((((U a).continuous.tendsto _).comp (hv r p)).congr
        fun t => ?_)
      rw [Function.comp_apply, S.str_trans a t _ [] fun x hx => ?_]
      · rw [List.map_nil, List.map_ofFn]
        congr 1
        exact congrArg List.ofFn (funext fun i => (lt_sh (p.1 i) a).symm)
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact ((p.2.1 i).reg hm).1
  · have h5 := h2 r ⟨p, hp⟩
    simp only at h5
    rw [h5]
    exact hv r ⟨p, hp⟩

end Final

end

public section

open scoped BigOperators

/-- **Section 5.4, Statements S1, S2, S3 (Cook limits, bosonic permanent pairing, and extension to
multilinear scattering maps `W_in r, W_out r` on `K₁ = range (E {m ≤ mass < 2m})`).**
In the reconstructed theory (`Φ, T, conjS, hlin, hbound, hvac_norm, hshift, hdense, hloc, U, E, μ`)
with finite isolated mass spectrum `F_b ⊆ [m, b]` for every `b < 2m` (from Proposition 5.3) and
atomless spatial momentum distributions (from Step 8'a):
1. **(S1 — Cook limits):** For every `r : ℕ` and every `r`-tuple of pairwise velocity-separated
 admissible letters `ℓ`, the string `t ↦ ∫ x, (∏ j, a_j t (x j)) • Φ (List.ofFn (fun j => (U_j).map (T (x j)))).flatten`
 converges in norm in `H` both as `t → +∞` and as `t → -∞`.
2. **(S2 — Bosonic pairing):** For any two pairwise velocity-separated letter tuples `ℓ` (length `r`)
 and `ℓ'` (length `s`), the inner product `⟪string_t(ℓ), string_t(ℓ')⟫` converges as `t → ±∞`
 to `0` if `r ≠ s`, and to `∑ σ : Equiv.Perm (Fin r), ∏ i, ⟪b(ℓ i), b(ℓ' (σ i))⟫` if `r = s`.
3. **(S3 — Extension to `W_in r, W_out r` + translation covariance):** There exist multilinear
 maps `W_in W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H` (acting on `K₁`) satisfying:
 - `⟪W_± r ψ, W_± s φ⟫ = 0` for `r ≠ s`, and `= ∑ σ, ∏ i, ⟪ψ i, φ (σ i)⟫` for `r = s` (when
 all `ψ i, φ j ∈ K₁`);
 - `W_± 0 = fun _ => Φ []` and `W_± 1 (fun _ => ψ) = ψ` for `ψ ∈ K₁`;
 - `U a (W_± r ψ) = W_± r (fun i => U a (ψ i))` for all `a ∈ ℝ³` and `ψ i ∈ K₁`;
 - `W_out r (fun j => b(ℓ j))` (resp. `W_in r (fun j => b(ℓ j))`) equals the `t → +∞` (resp.
 `t → -∞`) norm limit of `string_t(ℓ)` for every pairwise velocity-separated admissible letter
 tuple `ℓ`. -/
theorem sec5_stepS123_cook_limits_pairing_and_W_extension_proof
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℝ) (hm : 0 < m)
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (T : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (conjS : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hconj : ∀ f x, conjS f x = star (f x))
    (hlin : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b_c : ℂ)
      (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      Φ (P ++ (a • f + b_c • g) :: Q) = a • Φ (P ++ f :: Q) + b_c • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hvac_norm : ‖Φ []‖ = 1)
    (hvac_norm : ‖Φ []‖ = 1)
    (hshift : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℂ) (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      @inner ℂ H _ (Φ P) (Φ (f :: Q)) = @inner ℂ H _ (Φ (conjS f :: P)) (Φ Q))
    (hdense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ)
    (hloc : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
      Φ (P ++ f :: g :: Q) = Φ (P ++ g :: f :: Q))
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (hU_iso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖)
    (hU_zero : U (0, 0, 0) = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ a b_v ψ, U (a + b_v) ψ = U a (U b_v ψ))
    (hU_cont : ∀ ψ, Continuous (fun a => U a ψ))
    (hU_Φ : ∀ a L, U a (Φ L) = Φ (L.map (T a)))
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)] :
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
      k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let velOf : ℝ → (ℝ × ℝ × ℝ) → ℝ × ℝ := fun lam k =>
      let ω := Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
      (k.1 / ω, k.2.1 / ω)
    let h_rel : ℝ → (ℝ × ℝ × ℝ) → ℝ := fun lam k =>
      k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
    let pkt : ℝ → ((ℝ × ℝ × ℝ) → ℂ) → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun lam fh t x =>
      ∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h_rel lam k - mink k x : ℝ) : ℂ))
        ∂MeasureTheory.volume
    let K₁ : Set H := {ψ | μ ψ {k | ¬ (0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m)} = 0}
    let IsLetter : ℝ → ℝ → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → ℝ →
        ((ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop :=
      fun α β U_l lam fh c d lo hi =>
        (∀ f ∈ U_l, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) ∧
        m ≤ lam ∧ lam < 2 * m ∧
        ContDiff ℝ (⊤ : ℕ∞) fh ∧
        tsupport fh ⊆
          {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
            c.2.2 < k.2.2 ∧ k.2.2 < d.2.2} ∧
        (∀ k ∈ Set.Icc c d, 0 < k.2.2 ∧ α ^ 2 < mink k k ∧ mink k k < β ^ 2) ∧
        (∀ ψ, μ ψ {k | k ∈ Set.Icc c d ∧ mass k ≠ lam} = 0) ∧
        (∀ k ∈ Set.Icc c d, ((velOf lam k).1, (velOf lam k).2, (1 : ℝ)) ∈ Set.Icc lo hi)
    let stringOf : ∀ (r : ℕ), (Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) →
        (Fin r → ℝ) → (Fin r → (ℝ × ℝ × ℝ) → ℂ) → ℝ → H :=
      fun r U_l lam_l fh_l t =>
        ∫ x : Fin r → ℝ × ℝ × ℝ,
          (∏ j : Fin r, pkt (lam_l j) (fh_l j) t (x j)) •
            Φ (List.ofFn (fun j : Fin r => (U_l j).map (T (x j)))).flatten
          ∂MeasureTheory.volume
    -- Spectral measure, Step 7', Step 8'a, and Proposition 5.3 finite isolated masses below 2m
    (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal) →
    (∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ)) →
    (∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ∀ ψ₁ ψ₂, @inner ℂ H _ (E A ψ₁) (E B ψ₂) = 0) →
    (∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)) →
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ ψ)) →
    (∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink k k))} = 0) →
    (∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ []) →
    (∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ []) →
    (∀ ψ ∈ K₁, ∀ N : Set (ℝ × ℝ), MeasurableSet N →
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 →
      E {k : ℝ × ℝ × ℝ | (k.1, k.2.1) ∈ N} ψ = 0) →
    (∀ b : ℝ, m ≤ b → b < 2 * m →
      ∃ F_b : Finset ℝ, (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
        ∀ ψ : H, @inner ℂ H _ (Φ []) ψ = 0 →
          μ ψ {k | m ≤ mass k ∧ mass k ≤ b ∧ mass k ∉ (F_b : Set ℝ)} = 0) →
    -- Conclusion (S1 + S2 + S3: W_in and W_out with inner products, vacuum/1-particle, translations, and Cook limits)
    ∃ (W_in W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H),
      (∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H),
        (∀ i, ψ i ∈ K₁) → (∀ j, φ j ∈ K₁) →
        @inner ℂ H _ (W_out r ψ) (W_out s φ) =
          (if h : r = s then ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ σ i)) else 0) ∧
        @inner ℂ H _ (W_in r ψ) (W_in s φ) =
          (if h : r = s then ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ σ i)) else 0)) ∧
      (∀ ψ : Fin 0 → H, W_out 0 ψ = Φ [] ∧ W_in 0 ψ = Φ []) ∧
      (∀ ψ : H, ψ ∈ K₁ → W_out 1 (fun _ => ψ) = ψ ∧ W_in 1 (fun _ => ψ) = ψ) ∧
      (∀ (a : ℝ × ℝ × ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ K₁) →
        U a (W_out r ψ) = W_out r (fun i => U a (ψ i)) ∧
        U a (W_in r ψ) = W_in r (fun i => U a (ψ i))) ∧
      (∀ (r : ℕ) (α β : ℝ), 0 < α → α < m → α < β → β - α < m →
        ∀ (U_l : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ))
          (lam_l : Fin r → ℝ) (fh_l : Fin r → (ℝ × ℝ × ℝ) → ℂ)
          (c_l d_l lo_l hi_l : Fin r → ℝ × ℝ × ℝ),
          (∀ j, IsLetter α β (U_l j) (lam_l j) (fh_l j) (c_l j) (d_l j) (lo_l j) (hi_l j)) →
          (∀ i j, i ≠ j →
            ∀ w ∈ Set.Icc (lo_l i) (hi_l i), ∀ w' ∈ Set.Icc (lo_l j) (hi_l j),
              (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) →
          let bvec : Fin r → H := fun j =>
            ∫ x : ℝ × ℝ × ℝ, pkt (lam_l j) (fh_l j) 0 x • Φ ((U_l j).map (T x))
              ∂MeasureTheory.volume
          Filter.Tendsto (stringOf r U_l lam_l fh_l) Filter.atTop (nhds (W_out r bvec)) ∧
          Filter.Tendsto (stringOf r U_l lam_l fh_l) Filter.atBot (nhds (W_in r bvec))) := by
  intro mink mass velOf h_rel pkt K₁ IsLetter stringOf hrep hnrm hmul horth hcomm hurep hcone hvac _
    hac hgap
  have D : Dat Φ T conjS := ⟨hT, hconj, hlin, hbound, hshift, hloc⟩
  obtain ⟨-, g1, g2, g3⟩ := sec5_step12_exact_pair_and_vacuum_annihilation_for_lists_proof m hm Φ T
    hT conjS hconj hlin hbound hvac_norm hshift hdense U hU_iso hU_zero hU_add hU_cont hU_Φ μ
    hurep hcone hvac
  have hg3 := fun (p : Pk) (hp : PkOK m μ p) (L : List Sch) (t : ℝ) =>
    g3 p.lam (hm.trans_le hp.hm) p.U L p.fh hp.smooth (compact_of_box hp.supp)
      (fun k hk => hp.pos k (obox_subset _ _ (hp.supp hk)))
      (fun ψ => by
        refine MeasureTheory.measure_mono_null (fun k hk => ?_) (hp.shell ψ)
        exact ⟨obox_subset _ _ (hp.supp hk.1), hk.2⟩) t
  have hconst : ∀ p : Pk, PkOK m μ p → ∀ t,
      ∫ y : E3, pktF p.lam p.fh t y • Φ (p.U.map (T y)) = p.vec Φ T :=
    fun p hp t => (hg3 p hp [] t).2
  have K : Kl m Φ T conjS μ :=
    { D := D
      hm := hm
      hvac := hvac_norm
      pair := fun p q α β hp hq hα hαβ hβα hwp hwq t L => by
        have h1 := g1 p.lam q.lam α β (hm.trans_le hp.hm) (hm.trans_le hq.hm) hα hαβ hβα p.U q.U L
          p.fh q.fh hp.smooth (compact_of_box hp.supp) hq.smooth (compact_of_box hq.supp)
          (fun k hk => ⟨hp.pos k (obox_subset _ _ (hp.supp hk)),
            hwp k (obox_subset _ _ (hp.supp hk))⟩)
          (fun k hk => ⟨hq.pos k (obox_subset _ _ (hq.supp hk)),
            hwq k (obox_subset _ _ (hq.supp hk))⟩) t
        rw [← hconst p hp t, ← hconst q hq t]
        exact h1
      adj0 := fun p hp t L => g2 p.lam (hm.trans_le hp.hm) p.U L p.fh hp.smooth
        (compact_of_box hp.supp) (fun k hk => hp.pos k (obox_subset _ _ (hp.supp hk))) t
      der0 := fun p hp t L => (hg3 p hp L t).1
      const := hconst }
  have S : Th m Φ T conjS U E μ :=
    { K := K, dense := hdense, iso := hU_iso, zero := hU_zero, add := hU_add, cont := hU_cont,
      trans := hU_Φ, fin := inferInstance, rep := hrep, nrm := hnrm, mul := hmul, orth := horth,
      comm := hcomm, urep := hurep, cone := hcone, ac := hac, gap := hgap }
  obtain ⟨W_out, o1, o2, o3, o4, o5⟩ := S.scatter (F := Filter.atTop)
    Filter.tendsto_abs_atTop_atTop fun hp hsep => (K.cook hp hsep).1
  obtain ⟨W_in, i1, i2, i3, i4, i5⟩ := S.scatter (F := Filter.atBot)
    Filter.tendsto_abs_atBot_atTop fun hp hsep => (K.cook hp hsep).2
  refine ⟨W_in, W_out, fun r s ψ φ hψ hφ => ⟨o1 r s ψ φ hψ hφ, i1 r s ψ φ hψ hφ⟩,
    fun ψ => ⟨o2 ψ, i2 ψ⟩, fun ψ hψ => ⟨o3 ψ hψ, i3 ψ hψ⟩,
    fun a r ψ hψ => ⟨o4 a r ψ hψ, i4 a r ψ hψ⟩, ?_⟩
  intro r α β _ _ _ _ U_l lam_l fh_l c_l d_l lo_l hi_l hlet hsep bvec
  let p : Fin r → Pk := fun j => ⟨U_l j, lam_l j, fh_l j, c_l j, d_l j⟩
  have hp : SepFam m μ p := by
    refine ⟨fun j => ?_, lo_l, hi_l, fun j => (hlet j).2.2.2.2.2.2.2, hsep⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hlet j
    exact ⟨h1, h2, h3, h4, h5, fun k hk => (h6 k hk).1, h7⟩
  have hstr : ∀ t, Str Φ T t [] (List.ofFn fun j => (p j).lt) = stringOf r U_l lam_l fh_l t :=
    fun t => D.str_ofFn t [] fun j => ((hp.1 j).reg hm).1
  exact ⟨(o5 r p hp).congr hstr, (i5 r p hp).congr hstr⟩

end

end IsingStableParticles.Proofs
