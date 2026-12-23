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
import IsingStableParticles.Proofs.SpectralScatteringCore
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 5.2 and 5.4: scale decay, Fock packaging, Statements 13a, 13b and 2P

1. **Scale decay.** The premises give `S_k ≥ c₀ R_k ^ (3 - p₊ / 2)`, so `R_k² / S_k` is at most a
 constant times `R_k ^ (-(1 - p₊ / 2))`.
2. **Fock packaging** (`exists_isometry_of_gram`). Two families with the same Gram matrix are
 matched by a linear isometry defined on finite combinations and extended by density.
3. **Statement 13a** (`local_cyclicity`). Smearing over all of `H` is controlled by compactly
 supported strings (`compact_strings_dense`), so orthogonality to the letters makes the spectral
 integral of every admissible bump vanish. Letter vectors are localised by Lemma S
 (`letter_localised`), which turns this into density (`mem_closure_letters`).
4. **Statement 13b** (`separated_density`). The product vector lives in a model of the tensor power
 (`exists_tensor_power`). The shell is cut into finitely many strips of small spectral weight
 (`exists_cells`); tuples with a repeated strip have small total weight (`sum_bad_le`), and
 distinct strips have disjoint open velocity sets, where 13a applies.
5. **Statement 2P.** For disjoint momentum supports the spectral measure of `W2 ψ φ` is the
 convolution of the two one-particle measures (`Two.measure_disjoint`). The threshold and
 absolute continuity pass to all pairs by the same strip decomposition
 (`Two.null_of_disjoint`), and flat vectors give full support (`Two.exists_pos`).

The Fourier inversion and Lemma S blocks are the ones of `Wave11Step12Lists`, whose helpers are
private to that file. Only the four final theorems are exported.
-/

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-- Momentum/position space `ℝ × ℝ × ℝ`, time coordinate last. -/
private abbrev E3 : Type := ℝ × ℝ × ℝ

/-- Two families with the same Gram matrix: the first one being total, there is a linear isometry
matching them. -/
private lemma exists_isometry_of_gram {ι F H : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ee : ι → F) (ww : ι → H)
    (hd : closure (Submodule.span ℂ (Set.range ee) : Set F) = Set.univ)
    (hg : ∀ i j, @inner ℂ F _ (ee i) (ee j) = @inner ℂ H _ (ww i) (ww j)) :
    ∃ Iso : F →ₗᵢ[ℂ] H, ∀ i, Iso (ee i) = ww i := by
  have hnorm : ∀ c : ι →₀ ℂ, ‖Finsupp.linearCombination ℂ ww c‖ =
      ‖Finsupp.linearCombination ℂ ee c‖ := by
    intro c
    have h1 : @inner ℂ H _ (Finsupp.linearCombination ℂ ww c) (Finsupp.linearCombination ℂ ww c)
        = @inner ℂ F _ (Finsupp.linearCombination ℂ ee c) (Finsupp.linearCombination ℂ ee c) := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
        inner_smul_left, inner_smul_right, hg]
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h1]
  have hdr : DenseRange (Finsupp.linearCombination ℂ ee) := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination, dense_iff_closure_eq]
    exact hd
  refine ⟨(Finsupp.linearCombination ℂ ww).extendOfIsometry hdr hnorm, fun i => ?_⟩
  have h := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ ww) hdr hnorm
    (Finsupp.single i 1)
  simpa using h

section Spectral


/-- Bare spectral calculus: scalar spectral measures represented by multiplicative operators. -/
private structure Spec {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Set E3 → (H →L[ℂ] H)) (μ : H → MeasureTheory.Measure E3) : Prop where
  fin : ∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)
  rep : ∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)
  mul : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : Set E3 → (H →L[ℂ] H)} {μ : H → MeasureTheory.Measure E3}

private lemma Spec.symm (S : Spec E μ) {A : Set E3} (hA : MeasurableSet A) (x y : H) :
    @inner ℂ H _ (E A x) y = @inner ℂ H _ x (E A y) := by
  have h : (E A : H →ₗ[ℂ] H).IsSymmetric := by
    rw [LinearMap.isSymmetric_iff_inner_map_self_real]
    intro v
    change (starRingEnd ℂ) (@inner ℂ H _ (E A v) v) = @inner ℂ H _ (E A v) v
    rw [← inner_conj_symm (E A v) v, ← S.rep A hA v]
    simp
  exact h x y

private lemma Spec.idem (S : Spec E μ) {A : Set E3} (hA : MeasurableSet A) (x : H) :
    E A (E A x) = E A x := by rw [← S.mul A A hA hA, Set.inter_self]

private lemma Spec.inner_eq (S : Spec E μ) {A B : Set E3} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (x y : H) :
    @inner ℂ H _ (E A x) (E B y) = @inner ℂ H _ x (E (A ∩ B) y) := by
  rw [S.symm hA, S.mul A B hA hB]

private lemma Spec.norm_sq (S : Spec E μ) {A : Set E3} (hA : MeasurableSet A) (x : H) :
    ‖E A x‖ ^ 2 = (μ x A).toReal := by
  have h := S.inner_eq hA hA x x
  rw [Set.inter_self, ← S.rep A hA, inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by rw [← h]; push_cast; rfl)

private lemma Spec.eq_zero_iff (S : Spec E μ) {A : Set E3} (hA : MeasurableSet A) (x : H) :
    E A x = 0 ↔ μ x A = 0 := by
  have := S.fin x
  rw [← norm_eq_zero, ← sq_eq_zero_iff, S.norm_sq hA, ENNReal.toReal_eq_zero_iff]
  simp [MeasureTheory.measure_ne_top]

private lemma Spec.empty (S : Spec E μ) (x : H) : E ∅ x = 0 := by
  rw [S.eq_zero_iff MeasurableSet.empty]; simp

private lemma Spec.orth (S : Spec E μ) {A B : Set E3} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) (x y : H) :
    @inner ℂ H _ (E A x) (E B y) = 0 := by
  rw [S.inner_eq hA hB, hAB.inter_eq, S.empty, inner_zero_right]

private lemma Spec.measure_eq (S : Spec E μ) {A B : Set E3} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (x : H) : μ (E A x) B = μ x (B ∩ A) := by
  have := S.fin x
  have := S.fin (E A x)
  rw [← ENNReal.toReal_eq_toReal_iff' (MeasureTheory.measure_ne_top _ _)
    (MeasureTheory.measure_ne_top _ _), ← S.norm_sq hB, ← S.norm_sq (hB.inter hA),
    S.mul B A hB hA]

private lemma Spec.measure_congr (S : Spec E μ) {x y : H}
    (h : E Set.univ x = E Set.univ y) : μ x = μ y := by
  have := S.fin x
  have := S.fin y
  refine MeasureTheory.Measure.ext fun A hA => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (MeasureTheory.measure_ne_top _ _)
    (MeasureTheory.measure_ne_top _ _), ← S.norm_sq hA, ← S.norm_sq hA,
    ← Set.inter_univ A, S.mul A _ hA MeasurableSet.univ, S.mul A _ hA MeasurableSet.univ, h]

/-- Finite additivity over a finite disjoint family. -/
private lemma Spec.sum_iUnion (S : Spec E μ) {ι : Type} [Fintype ι] {A : ι → Set E3}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (x : H) : ∑ i, E (A i) x = E (⋃ i, A i) x := by
  have h : (∑ i, (E (A i) : H →ₗ[ℂ] H)) = (E (⋃ i, A i) : H →ₗ[ℂ] H) := by
    rw [← sub_eq_zero, ← inner_map_self_eq_zero]
    intro v
    have := S.fin v
    rw [← inner_conj_symm, map_eq_zero, LinearMap.sub_apply, inner_sub_right, LinearMap.sum_apply,
      inner_sum]
    have h1 : ∀ i, @inner ℂ H _ v ((E (A i) : H →ₗ[ℂ] H) v) = ((μ v (A i)).toReal : ℂ) :=
      fun i => (S.rep _ (hA i) v).symm
    have h2 : @inner ℂ H _ v ((E (⋃ i, A i) : H →ₗ[ℂ] H) v) = ((μ v (⋃ i, A i)).toReal : ℂ) :=
      (S.rep _ (MeasurableSet.iUnion hA) v).symm
    simp only [h1]
    rw [h2, MeasureTheory.measure_iUnion hd hA, tsum_fintype,
      ENNReal.toReal_sum fun i _ => MeasureTheory.measure_ne_top _ _]
    push_cast
    exact sub_self _
  simpa using LinearMap.congr_fun h x

/-- If the complement of `A` is null then `E A` acts as `E univ`. -/
private lemma Spec.eq_univ_of_null (S : Spec E μ) {A : Set E3} (hA : MeasurableSet A) {x : H}
    (h : μ x Aᶜ = 0) : E A x = E Set.univ x := by
  have h1 := S.sum_iUnion (A := fun i : Bool => cond i A Aᶜ)
    (by rintro (_ | _); exacts [hA.compl, hA])
    (by
      rintro (_ | _) (_ | _) hij
      · exact absurd rfl hij
      · exact disjoint_compl_left
      · exact disjoint_compl_right
      · exact absurd rfl hij) x
  have hU : (⋃ i : Bool, cond i A Aᶜ) = Set.univ := by
    ext k
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hk : k ∈ A
    · exact ⟨true, hk⟩
    · exact ⟨false, hk⟩
  rw [hU, Fintype.sum_bool] at h1
  simp only [Bool.cond_true, Bool.cond_false] at h1
  rw [← h1, (S.eq_zero_iff hA.compl x).2 h, add_zero]

private lemma Spec.norm_le (S : Spec E μ) {A : Set E3} (hA : MeasurableSet A) (x : H) :
    ‖E A x‖ ≤ ‖x‖ := by
  by_cases h0 : ‖E A x‖ = 0
  · rw [h0]; exact norm_nonneg x
  have h1 : 0 < ‖E A x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have h2 : ‖E A x‖ ^ 2 ≤ ‖x‖ * ‖E A x‖ := by
    have h3 := norm_inner_le_norm (𝕜 := ℂ) x (E A x)
    have h4 := S.fin x
    rw [← S.rep A hA, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ← S.norm_sq hA] at h3
    exact h3
  rw [sq] at h2
  exact le_of_mul_le_mul_right h2 h1

/-- Pythagoras for a finite orthogonal family. -/
private lemma norm_sq_sum_of_orth {X ι : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [Fintype ι] (v : ι → X) (h : ∀ a b, a ≠ b → @inner ℂ X _ (v a) (v b) = 0) :
    ‖∑ a, v a‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  classical
  refine Complex.ofReal_injective ?_
  have h1 : @inner ℂ X _ (∑ a, v a) (∑ a, v a) = ∑ a, @inner ℂ X _ (v a) (v a) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    exact Finset.sum_eq_single a (fun b _ hb => h a b hb.symm)
      (fun ha => absurd (Finset.mem_univ a) ha)
  simp only [inner_self_eq_norm_sq_to_K] at h1
  push_cast
  exact h1

private lemma Spec.sum_norm_sq (S : Spec E μ) {ι : Type} [Fintype ι] {A : ι → Set E3}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A))
    (x : H) : ∑ i, ‖E (A i) x‖ ^ 2 = ‖E (⋃ i, A i) x‖ ^ 2 := by
  rw [← S.sum_iUnion hA hd]
  exact (norm_sq_sum_of_orth _ fun a b hab => S.orth (hA a) (hA b) (hd hab) x x).symm

private lemma Spec.eq_zero_of_null(S : Spec E μ) {A : Set E3} (hA : MeasurableSet A) {x : H}
    (h : μ x A = 0) : E A x = 0 := (S.eq_zero_iff hA x).2 h

end Spectral

section Partition

/-- A finite measure on the line without atoms has a finite partition into measurable cells of
small mass, all of which but one (`none`) are pairwise disjoint open intervals. -/
private lemma exists_small_partition (ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsFiniteMeasure ν] (hν : ∀ x, ν {x} = 0) {δ : ENNReal} (hδ : 0 < δ) :
    ∃ (N : ℕ) (lo hi : Fin N → ℝ),
      (∀ a b, a ≠ b → hi a ≤ lo b ∨ hi b ≤ lo a) ∧
      (∀ a, ν (Set.Ioo (lo a) (hi a)) ≤ δ) ∧
      ν (⋃ a, Set.Ioo (lo a) (hi a))ᶜ ≤ δ := by
  -- a large interval
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ν (Set.Icc (-(n : ℝ)) n)ᶜ < δ := by
    have h1 : Filter.Tendsto (fun n : ℕ => ν (Set.Icc (-(n : ℝ)) n)ᶜ) Filter.atTop
        (nhds (ν (⋂ n : ℕ, (Set.Icc (-(n : ℝ)) n)ᶜ))) := by
      refine MeasureTheory.tendsto_measure_iInter_atTop
        (fun n => (measurableSet_Icc.compl).nullMeasurableSet) ?_
        ⟨0, MeasureTheory.measure_ne_top _ _⟩
      intro i j hij
      refine Set.compl_subset_compl.2 (Set.Icc_subset_Icc ?_ ?_)
      · exact neg_le_neg (by exact_mod_cast hij)
      · exact_mod_cast hij
    have h2 : (⋂ n : ℕ, (Set.Icc (-(n : ℝ)) n)ᶜ) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_forall,
        not_not]
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact ⟨n, abs_le.1 hn⟩
    rw [h2, MeasureTheory.measure_empty] at h1
    exact (h1.eventually (gt_mem_nhds hδ)).exists
  -- small neighbourhoods and a Lebesgue number
  have hnb : ∀ x : ℝ, ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ ν V < δ := by
    intro x
    obtain ⟨V, hV, hVo, hVν⟩ := Set.exists_isOpen_lt_of_lt {x} δ (by rw [hν]; exact hδ)
    exact ⟨V, hVo, hV rfl, hVν⟩
  choose V hVo hxV hVν using hnb
  obtain ⟨η, hη, hL⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := -(n : ℝ)) (b := n))
    (c := V) hVo (fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩)
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * n + 1) / η)
  have hMη : (2 * (n : ℝ) + 1) < M * η := by rwa [div_lt_iff₀ hη] at hM
  -- the grid `-n + a η`, `a < M`
  refine ⟨M, fun a => -(n : ℝ) + a * η, fun a => -(n : ℝ) + (a + 1) * η, ?_, ?_, ?_⟩
  · intro a b hab
    rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h) : (a : ℕ) ≠ b) with h | h
    · left
      have : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast h
      nlinarith
    · right
      have : ((b : ℕ) : ℝ) + 1 ≤ (a : ℕ) := by exact_mod_cast h
      nlinarith
  · intro a
    by_cases hmem : ∃ y ∈ Set.Icc (-(n : ℝ)) n,
        y ∈ Set.Ioo (-(n : ℝ) + a * η) (-(n : ℝ) + (a + 1) * η)
    · obtain ⟨y, hy, hy'⟩ := hmem
      obtain ⟨i, hi⟩ := hL y hy
      refine (MeasureTheory.measure_mono (fun z hz => hi ?_)).trans (hVν i).le
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> nlinarith [hz.1, hz.2, hy'.1, hy'.2]
    · push Not at hmem
      exact (MeasureTheory.measure_mono (fun z hz hz' => hmem z hz' hz)).trans hn.le
  · have : MeasureTheory.NullSingletonClass ν := ⟨hν⟩
    have hsub : (⋃ a : Fin M, Set.Ioo (-(n : ℝ) + (a : ℕ) * η) (-(n : ℝ) + ((a : ℕ) + 1) * η))ᶜ ⊆
        (Set.Icc (-(n : ℝ)) n)ᶜ ∪ Set.range (fun a : ℕ => -(n : ℝ) + a * η) := by
      intro x hx
      by_contra hcon
      rw [Set.mem_union, not_or, Set.notMem_compl_iff] at hcon
      obtain ⟨hx1, hx2⟩ := hcon
      have h0 : 0 ≤ (x + n) / η := div_nonneg (by linarith [hx1.1]) hη.le
      have hfl := Nat.floor_le h0
      have hlt := Nat.lt_floor_add_one ((x + n) / η)
      rw [le_div_iff₀ hη] at hfl
      rw [div_lt_iff₀ hη] at hlt
      have hMlt : ⌊(x + n) / η⌋₊ < M := by
        have h1 : ((⌊(x + n) / η⌋₊ : ℕ) : ℝ) * η < M * η := by linarith [hx1.2]
        exact_mod_cast lt_of_mul_lt_mul_right h1 hη.le
      refine hx (Set.mem_iUnion.2 ⟨⟨_, hMlt⟩, ?_, ?_⟩)
      · refine lt_of_le_of_ne (by simpa using (by linarith :
          -(n : ℝ) + (⌊(x + n) / η⌋₊ : ℕ) * η ≤ x)) ?_
        intro heq
        exact hx2 ⟨_, heq⟩
      · change x < -(n : ℝ) + ((⌊(x + n) / η⌋₊ : ℕ) + 1) * η
        linarith
    refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans ?_)
    rw [(Set.countable_range _).measure_zero ν, add_zero]
    exact hn.le

end Partition

section Tensor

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

/-- A continuous multilinear map sends products of closed spans into closed spans. -/
private lemma multilinear_mem_closure {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] {r : ℕ}
    (t : MultilinearMap ℂ (fun _ : Fin r => H) X)
    (ht : ∀ x y : Fin r → H, @inner ℂ X _ (t x) (t y) = ∏ i, @inner ℂ H _ (x i) (y i))
    (B : Fin r → Set H) (V : Submodule ℂ X) (hV : IsClosed (V : Set X))
    (hB : ∀ y : Fin r → H, (∀ i, y i ∈ B i) → t y ∈ V)
    (x : Fin r → H) (hx : ∀ i, x i ∈ closure (Submodule.span ℂ (B i) : Set H)) : t x ∈ V := by
  have hnorm : ∀ x, ‖t x‖ ≤ 1 * ∏ i, ‖x i‖ := by
    intro x
    have h1 := ht x x
    simp only [inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖t x‖ ^ 2 = (∏ i, ‖x i‖) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Complex.ofReal_injective ?_
      push_cast
      exact h1
    rw [one_mul]
    exact ((pow_left_inj₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg _)
      two_ne_zero).1 h2).le
  have hcont : Continuous t := t.continuous_of_bound 1 hnorm
  have key : ∀ s : Finset (Fin r), ∀ x : Fin r → H,
      (∀ i ∈ s, x i ∈ closure (Submodule.span ℂ (B i) : Set H)) → (∀ i ∉ s, x i ∈ B i) →
      t x ∈ V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun x _ h => hB x fun i => h i (Finset.notMem_empty i)
    | insert j s hj ih =>
      intro x h1 h2
      have hclosed : IsClosed {v : H | t (Function.update x j v) ∈ V} :=
        hV.preimage (hcont.comp (continuous_const.update j continuous_id))
      have hspan : (Submodule.span ℂ (B j) : Set H) ⊆ {v : H | t (Function.update x j v) ∈ V} := by
        have h3 : Submodule.span ℂ (B j) ≤ V.comap (t.toLinearMap x j) := by
          rw [Submodule.span_le]
          intro v hv
          change t (Function.update x j v) ∈ V
          refine ih _ (fun i hi => ?_) (fun i hi => ?_)
          · have hij : i ≠ j := fun h => hj (h ▸ hi)
            rw [Function.update_of_ne hij]
            exact h1 i (Finset.mem_insert_of_mem hi)
          · by_cases hij : i = j
            · subst hij; rw [Function.update_self]; exact hv
            · rw [Function.update_of_ne hij]
              exact h2 i (by rw [Finset.mem_insert, not_or]; exact ⟨hij, hi⟩)
        exact h3
      have h4 := closure_minimal hspan hclosed (h1 j (Finset.mem_insert_self j s))
      simpa using h4
  exact key Finset.univ x (fun i _ => hx i) (fun i hi => absurd (Finset.mem_univ i) hi)

/-- Weight of the tuples whose `i`-th cell is prescribed by the other ones. -/
private lemma sum_constrained_le {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (w : Fin (r + 1) → ι → ℝ) (hw : ∀ i a, 0 ≤ w i a) {δ : ℝ} (i : Fin (r + 1))
    (hδ : ∀ a, w i a ≤ δ) (f : (Fin r → ι) → ι) :
    ∑ a : Fin (r + 1) → ι, (if a i = f (i.removeNth a) then ∏ k, w k (a k) else 0) ≤
      δ * ∏ k : Fin r, ∑ a, w (i.succAbove k) a := by
  rw [← (Fin.insertNthEquiv (fun _ => ι) i).sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
  refine Finset.sum_le_sum fun b _ => ?_
  have h1 : ∀ x : ι, (if (Fin.insertNthEquiv (fun _ => ι) i) (x, b) i =
      f (i.removeNth ((Fin.insertNthEquiv (fun _ => ι) i) (x, b))) then
        ∏ k, w k ((Fin.insertNthEquiv (fun _ => ι) i) (x, b) k) else 0) =
      if x = f b then w i x * ∏ k : Fin r, w (i.succAbove k) (b k) else 0 := by
    intro x
    have h2 : i.removeNth ((Fin.insertNthEquiv (fun _ => ι) i) (x, b)) = b := by
      funext k
      simp [Fin.removeNth]
    rw [h2]
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same,
      Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_succAbove]
  simp only [h1]
  rw [Finset.sum_ite_eq' Finset.univ (f b), ite_eq_left (Finset.mem_univ _)]
  exact mul_le_mul_of_nonneg_right (hδ _) (Finset.prod_nonneg fun k _ => hw _ _)

/-- Tuples of cells which are pairwise distinct and avoid the leftover cell `none`. -/
private def GoodTuple {κ : Type} {r : ℕ} (a : Fin r → Option κ) : Prop :=
  Function.Injective a ∧ ∀ i, a i ≠ none

open Classical in
/-- Total weight of the tuples which are not good. -/
private lemma sum_bad_le {κ : Type} [Fintype κ] {r : ℕ}
    (w : Fin r → Option κ → ℝ) (hw : ∀ i a, 0 ≤ w i a) {δ : ℝ} (hδ : ∀ i a, w i a ≤ δ)
    (T : Fin r → ℝ) (hT : ∀ i, ∑ a, w i a = T i) :
    ∑ a : Fin r → Option κ, (if GoodTuple a then 0 else ∏ k, w k (a k)) ≤
      δ * ∑ i : Fin r, (r : ℝ) * ∏ k ∈ Finset.univ.erase i, T k := by
  cases r with
  | zero =>
    refine le_of_eq ?_
    have h1 : ∀ a : Fin 0 → Option κ, GoodTuple a :=
      fun a => ⟨fun i => i.elim0, fun i => i.elim0⟩
    simp [h1]
  | succ r =>
    let f : Option (Fin r) → (Fin r → Option κ) → Option κ := fun c b => c.elim none b
    have h1 : ∀ a : Fin (r + 1) → Option κ, (if GoodTuple a then 0 else ∏ k, w k (a k)) ≤
        ∑ i : Fin (r + 1), ∑ c : Option (Fin r),
          (if a i = f c (i.removeNth a) then ∏ k, w k (a k) else 0) := by
      intro a
      have hP : 0 ≤ ∏ k, w k (a k) := Finset.prod_nonneg fun k _ => hw _ _
      have hnn : ∀ (i : Fin (r + 1)) (c : Option (Fin r)),
          0 ≤ (if a i = f c (i.removeNth a) then ∏ k, w k (a k) else 0) := by
        intro i c; split_ifs <;> [exact hP; exact le_rfl]
      by_cases hg : GoodTuple a
      · rw [ite_eq_left hg]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => hnn i c
      · rw [ite_eq_right hg]
        obtain ⟨i, c, hic⟩ : ∃ i c, a i = f c (i.removeNth a) := by
          by_contra hcon
          push Not at hcon
          refine hg ⟨fun i j hij => ?_, fun i => hcon i none⟩
          by_contra hne
          obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (fun h => hne h.symm : j ≠ i)
          refine hcon i (some j') ?_
          change a i = a (i.succAbove j')
          rw [hj', hij]
        calc ∏ k, w k (a k) = (if a i = f c (i.removeNth a) then ∏ k, w k (a k) else 0) := by
              rw [ite_eq_left hic]
          _ ≤ ∑ c : Option (Fin r), (if a i = f c (i.removeNth a) then ∏ k, w k (a k) else 0) :=
              Finset.single_le_sum (f := fun c => if a i = f c (i.removeNth a) then
                ∏ k, w k (a k) else 0) (fun c _ => hnn i c) (Finset.mem_univ c)
          _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ c : Option (Fin r),
                (if a i = f c (i.removeNth a) then ∏ k, w k (a k) else 0))
                (fun i _ => Finset.sum_nonneg fun c _ => hnn i c) (Finset.mem_univ i)
    refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ c : Option (Fin r), ∑ a : Fin (r + 1) → Option κ,
        (if a i = f c (i.removeNth a) then ∏ k, w k (a k) else 0) ≤
          δ * ∏ k ∈ Finset.univ.erase i, T k := by
      intro c
      refine (sum_constrained_le w hw i (hδ i) (f c)).trans (le_of_eq ?_)
      congr 1
      have h3 : (Finset.univ.erase i : Finset (Fin (r + 1))) =
          Finset.univ.map i.succAboveEmb := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and]
        exact ⟨fun h => Fin.exists_succAbove_eq h, fun ⟨j, hj⟩ => hj ▸ Fin.succAbove_ne i j⟩
      rw [h3, Finset.prod_map]
      exact Finset.prod_congr rfl fun k _ => hT _
    refine (Finset.sum_le_sum fun c _ => h2 c).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end Tensor

section Cutoff

/-- Compactly supported test functions are dense in the Schwartz space, seminorm by seminorm. -/
private lemma exists_compact_approx (f : SchwartzMap E3 ℂ) :
    ∃ g : ℕ → SchwartzMap E3 ℂ, (∀ n, HasCompactSupport (g n : E3 → ℂ)) ∧
      ∀ i j : ℕ, Filter.Tendsto (fun n => SchwartzMap.seminorm ℂ i j (g n - f)) Filter.atTop
        (nhds 0) := by
  let χ : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  let h : E3 → ℂ := fun x => ((χ x : ℝ) : ℂ)
  have hs : ContDiff ℝ (⊤ : ℕ∞) h := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hc : HasCompactSupport h :=
    χ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  have h1 : ∀ x : E3, ‖x‖ ≤ 1 → h x = 1 := by
    intro x hx
    have : χ x = 1 := χ.one_of_mem_closedBall (by simpa using hx)
    simp only [h, this, Complex.ofReal_one]
  -- derivatives of `h - 1` are bounded
  have hb : ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ l (fun x => h x - 1) x‖ ≤ C := by
    intro l
    obtain ⟨C, hC⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) l).exists_bound_of_continuous
      (hs.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    refine ⟨C + 1, by linarith [(norm_nonneg _).trans (hC 0)], fun x => ?_⟩
    have h2 : iteratedFDeriv ℝ l (fun x => h x - 1) x =
        iteratedFDeriv ℝ l h x - iteratedFDeriv ℝ l (fun _ => (1 : ℂ)) x :=
      iteratedFDeriv_sub_apply (hs.contDiffAt.of_le (by exact_mod_cast le_top)) contDiffAt_const
    have h3 : ‖iteratedFDeriv ℝ l (fun _ : E3 => (1 : ℂ)) x‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [norm_iteratedFDeriv_zero]; simp
      · rw [iteratedFDeriv_const_of_ne hl.ne']; simp
    rw [h2]
    exact (norm_sub_le _ _).trans (add_le_add (hC x) h3)
  choose C hC0 hC using hb
  -- the rescaled cutoffs
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ha0 : ∀ n, 0 < a n := fun n => by positivity
  have ha1 : ∀ n, a n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  have hsn : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => h (a n • x)) :=
    fun n => hs.comp (contDiff_const_smul (a n))
  have hcn : ∀ n, HasCompactSupport (fun x : E3 => h (a n • x)) := fun n =>
    hc.comp_homeomorph (Homeomorph.smulOfNeZero (a n) (ha0 n).ne')
  let u : ℕ → E3 → ℂ := fun n x => h (a n • x) - 1
  have hu : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (u n) := fun n => (hsn n).sub contDiff_const
  have hub : ∀ n l x, ‖iteratedFDeriv ℝ l (u n) x‖ ≤ C l * (a n * ‖x‖) := by
    intro n l x
    by_cases hx : a n * ‖x‖ < 1
    · have h2 : u n =ᶠ[nhds x] fun _ => 0 := by
        have h3 : ∀ᶠ y in nhds x, a n * ‖y‖ < 1 :=
          (continuous_const.mul continuous_norm).continuousAt.eventually (gt_mem_nhds hx)
        filter_upwards [h3] with y hy
        change h (a n • y) - 1 = 0
        rw [h1 _ (by rw [norm_smul, Real.norm_of_nonneg (ha0 n).le]; exact hy.le), sub_self]
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h2 l).eq_of_nhds]
      have h4 : iteratedFDeriv ℝ l (fun _ : E3 => (0 : ℂ)) x = 0 := by
        exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := E3) (F := ℂ) (n := l)) x
      rw [h4, norm_zero]
      have := hC0 l
      have := (ha0 n).le
      positivity
    · push Not at hx
      have h2 : iteratedFDeriv ℝ l (u n) x =
          a n ^ l • iteratedFDeriv ℝ l (fun x => h x - 1) (a n • x) :=
        congrFun (iteratedFDeriv_comp_const_smul (𝕜 := ℝ) (i := l) (f := fun x : E3 => h x - 1)
          (a n) ((hs.sub contDiff_const).of_le (by exact_mod_cast le_top))) x
      rw [h2, norm_smul, norm_pow, Real.norm_of_nonneg (ha0 n).le]
      calc a n ^ l * ‖iteratedFDeriv ℝ l (fun x => h x - 1) (a n • x)‖
          ≤ 1 * C l := by
            gcongr
            · exact pow_le_one₀ (ha0 n).le (ha1 n)
            · exact hC l _
        _ = C l * 1 := by ring
        _ ≤ C l * (a n * ‖x‖) := mul_le_mul_of_nonneg_left hx (hC0 l)
  have hgc : ∀ n, HasCompactSupport (fun x : E3 => h (a n • x) * f x) := fun n => (hcn n).mul_right
  have hgs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => h (a n • x) * f x) :=
    fun n => (hsn n).mul (f.smooth _)
  refine ⟨fun n => (hgc n).toSchwartzMap (hgs n), fun n => hgc n, fun i j => ?_⟩
  let K : ℝ := ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * C l *
    SchwartzMap.seminorm ℂ (i + 1) (j - l) f
  have hK : 0 ≤ K := Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC0 l)) (apply_nonneg _ _)
  have hbound : ∀ n, SchwartzMap.seminorm ℂ i j ((hgc n).toSchwartzMap (hgs n) - f) ≤ K * a n := by
    intro n
    refine SchwartzMap.seminorm_le_bound ℂ i j _ (mul_nonneg hK (ha0 n).le) fun x => ?_
    have h2 : (((hgc n).toSchwartzMap (hgs n) - f : SchwartzMap E3 ℂ) : E3 → ℂ) =
        fun x => u n x * f x := by
      funext y
      change h (a n • y) * f y - f y = (h (a n • y) - 1) * f y
      ring
    rw [h2]
    have h3 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (hu n) (f.smooth (⊤ : ℕ∞)) x (n := j)
      (by exact_mod_cast le_top)
    calc ‖x‖ ^ i * ‖iteratedFDeriv ℝ j (fun x => u n x * f x) x‖
        ≤ ‖x‖ ^ i * ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) *
            ‖iteratedFDeriv ℝ l (u n) x‖ * ‖iteratedFDeriv ℝ (j - l) f x‖ := by gcongr
      _ = ∑ l ∈ Finset.range (j + 1), ‖x‖ ^ i * ((j.choose l : ℝ) *
            ‖iteratedFDeriv ℝ l (u n) x‖ * ‖iteratedFDeriv ℝ (j - l) f x‖) := Finset.mul_sum _ _ _
      _ ≤ ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * C l *
            SchwartzMap.seminorm ℂ (i + 1) (j - l) f * a n := by
          refine Finset.sum_le_sum fun l _ => ?_
          have h4 := SchwartzMap.le_seminorm ℂ (i + 1) (j - l) f x
          have h5 := hub n l x
          have h6 := hC0 l
          have h7 := (ha0 n).le
          calc ‖x‖ ^ i * ((j.choose l : ℝ) *
                ‖iteratedFDeriv ℝ l (u n) x‖ * ‖iteratedFDeriv ℝ (j - l) f x‖)
              ≤ ‖x‖ ^ i * ((j.choose l : ℝ) *
                (C l * (a n * ‖x‖)) * ‖iteratedFDeriv ℝ (j - l) f x‖) := by gcongr
            _ = (j.choose l : ℝ) * C l *
                (‖x‖ ^ (i + 1) * ‖iteratedFDeriv ℝ (j - l) f x‖) * a n := by ring
            _ ≤ _ := by gcongr
      _ = K * a n := (Finset.sum_mul _ _ _).symm
  have hlim : Filter.Tendsto (fun n => K * a n) Filter.atTop (nhds 0) := by
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
    simpa [a, one_div] using h2
  exact squeeze_zero (fun n => apply_nonneg _ _) hbound hlim

/-- Vectors generated by compactly supported strings are dense. -/
private lemma compact_strings_dense {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : List (SchwartzMap E3 ℂ) → H)
    (hlin : ∀ (P Q : List (SchwartzMap E3 ℂ)) (a b : ℂ) (f g : SchwartzMap E3 ℂ),
      Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap E3 ℂ), L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f => ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
        SchwartzMap.seminorm ℂ i j f)).prod)
    (V : Submodule ℂ H) (hV : IsClosed (V : Set H))
    (hc : ∀ L : List (SchwartzMap E3 ℂ), (∀ f ∈ L, HasCompactSupport (f : E3 → ℂ)) → Φ L ∈ V)
    (Q : List (SchwartzMap E3 ℂ)) : ∀ P : List (SchwartzMap E3 ℂ),
      (∀ f ∈ P, HasCompactSupport (f : E3 → ℂ)) → Φ (P ++ Q) ∈ V := by
  induction Q with
  | nil => intro P hP; rw [List.append_nil]; exact hc P hP
  | cons f Q ih =>
    intro P hP
    obtain ⟨g, hg, hgf⟩ := exists_compact_approx f
    obtain ⟨C, J, hCJ⟩ := hbound (P ++ f :: Q).length
    let N : SchwartzMap E3 ℂ → ℝ := fun f => ∑ i ∈ Finset.range (J + 1),
      ∑ j ∈ Finset.range (J + 1), SchwartzMap.seminorm ℂ i j f
    have hN : Filter.Tendsto (fun n => N (g n - f)) Filter.atTop (nhds 0) := by
      have h1 := tendsto_finsetSum (Finset.range (J + 1)) fun i _ =>
        tendsto_finsetSum (Finset.range (J + 1)) fun j _ => hgf i j
      simpa using h1
    have hdiff : ∀ n, Φ (P ++ g n :: Q) - Φ (P ++ f :: Q) = Φ (P ++ (g n - f) :: Q) := by
      intro n
      have h1 := hlin P Q 1 (-1) (g n) f
      rw [one_smul, neg_one_smul, one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      exact h1.symm
    have hle : ∀ n, ‖Φ (P ++ g n :: Q) - Φ (P ++ f :: Q)‖ ≤
        C * (P.map N).prod * (Q.map N).prod * N (g n - f) := by
      intro n
      rw [hdiff]
      refine (hCJ (P ++ (g n - f) :: Q) (by simp)).trans (le_of_eq ?_)
      rw [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      change C * ((P.map N).prod * (N (g n - f) * (Q.map N).prod)) = _
      ring
    have hlim : Filter.Tendsto (fun n => Φ (P ++ g n :: Q)) Filter.atTop
        (nhds (Φ (P ++ f :: Q))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) hle ?_
      simpa using hN.const_mul (C * (P.map N).prod * (Q.map N).prod)
    refine hV.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
    have h1 := ih (P ++ [g n]) (by
      intro f' hf'
      rcases List.mem_append.1 hf' with h | h
      · exact hP f' h
      · rw [List.mem_singleton.1 h]; exact hg n)
    simpa using h1

end Cutoff

private instance haarR2 :
    (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _

private instance haarE3 :
    (MeasureTheory.volume : MeasureTheory.Measure E3).IsAddHaarMeasure :=
  MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _

/-- The Minkowski pairing. -/
private def mk3 (k x : E3) : ℝ := k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1

@[fun_prop]
private lemma continuous_mk3 : Continuous fun p : E3 × E3 => mk3 p.1 p.2 := by
  unfold mk3; fun_prop

/-- The plane wave `exp (i r)`. -/
private noncomputable def ph (r : ℝ) : ℂ := Complex.exp (Complex.I * (r : ℂ))

@[fun_prop]
private lemma continuous_ph : Continuous ph := by unfold ph; fun_prop

private lemma norm_ph (r : ℝ) : ‖ph r‖ = 1 := by
  unfold ph; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

private lemma ph_add (r s : ℝ) : ph (r + s) = ph r * ph s := by
  unfold ph; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma star_ph (r : ℝ) : star (ph r) = ph (-r) := by
  unfold ph
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

/-! ### Fourier inversion for the Minkowski pairing -/

/-- Linear changes of variables rescale integrals by a nonzero constant. -/
private lemma integral_comp_equiv {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasureTheory.MeasureSpace V] [BorelSpace V]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure V)]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasureTheory.MeasureSpace W] [BorelSpace W]
    [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure W)]
    (e : V ≃L[ℝ] W) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f : W → ℂ, ∫ v, f (e v) = c * ∫ w, f w := by
  have h1 : (MeasureTheory.Measure.map e MeasureTheory.volume).IsAddHaarMeasure :=
    e.isAddHaarMeasure_map _
  have h2 := MeasureTheory.Measure.isAddLeftInvariant_eq_smul
    (MeasureTheory.Measure.map e MeasureTheory.volume)
    (MeasureTheory.volume : MeasureTheory.Measure W)
  set c := (MeasureTheory.Measure.map e MeasureTheory.volume).addHaarScalarFactor
    (MeasureTheory.volume : MeasureTheory.Measure W)
  have hc : 0 < c := MeasureTheory.Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨((c : ℝ) : ℂ), by exact_mod_cast hc.ne', fun f => ?_⟩
  have h3 : ∫ w, f w ∂(MeasureTheory.Measure.map e MeasureTheory.volume) = ∫ v, f (e v) :=
    MeasureTheory.integral_map_equiv e.toHomeomorph.toMeasurableEquiv f
  rw [← h3, h2, MeasureTheory.integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

/-- Coordinates. -/
private noncomputable def coordEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v 0, v 1, v 2)
      invFun := fun p => !₂[p.1, p.2.1, p.2.2]
      map_add' := fun v w => rfl
      map_smul' := fun r v => rfl
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }

/-- The coordinates in which the Minkowski pairing is `2π` times the Euclidean one. -/
private noncomputable def dualEquiv : E3 ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => !₂[-(2 * Real.pi)⁻¹ * x.1, -(2 * Real.pi)⁻¹ * x.2.1,
        (2 * Real.pi)⁻¹ * x.2.2]
      invFun := fun v => (-(2 * Real.pi) * v 0, -(2 * Real.pi) * v 1, (2 * Real.pi) * v 2)
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x => by
        have h : (2 * Real.pi) ≠ 0 := by positivity
        ext <;> simp <;> field_simp
      right_inv := fun v => by
        have h : (2 * Real.pi) ≠ 0 := by positivity
        ext i; fin_cases i <;> simp <;> field_simp }

private lemma inner_dualEquiv (v : EuclideanSpace ℝ (Fin 3)) (x : E3) :
    2 * Real.pi * @inner ℝ _ _ v (dualEquiv x) = mk3 (coordEquiv v) x := by
  have h : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : @inner ℝ _ _ v (dualEquiv x) = v 0 * (-(2 * Real.pi)⁻¹ * x.1) +
      v 1 * (-(2 * Real.pi)⁻¹ * x.2.1) + v 2 * ((2 * Real.pi)⁻¹ * x.2.2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [dualEquiv, mul_comm]
  have h2 : mk3 (coordEquiv v) x = v 2 * x.2.2 - v 0 * x.1 - v 1 * x.2.1 := rfl
  rw [h1, h2]
  field_simp
  ring

/-- Smooth compactly supported momentum profiles have Schwartz wave packets, and the wave packet
transform is inverted (up to a nonzero constant) by the dual Minkowski transform. -/
private lemma exists_packet (F : E3 → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : HasCompactSupport F) :
    ∃ (S : SchwartzMap E3 ℂ) (c : ℂ), c ≠ 0 ∧
      (∀ x, S x = ∫ k, F k * ph (-(mk3 k x))) ∧
      ∀ k, ∫ x, S x * ph (mk3 k x) = c * F k := by
  obtain ⟨c₁, hc₁, h₁⟩ := integral_comp_equiv coordEquiv
  obtain ⟨c₂, hc₂, h₂⟩ := integral_comp_equiv dualEquiv
  have hcF : HasCompactSupport (F ∘ coordEquiv) :=
    hc.comp_homeomorph coordEquiv.toHomeomorph
  have hsF : ContDiff ℝ (⊤ : ℕ∞) (F ∘ coordEquiv) := hF.comp coordEquiv.contDiff
  let F' : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := hcF.toSchwartzMap hsF
  have hF' : ∀ v, F' v = F (coordEquiv v) := fun v => rfl
  let Fh : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := FourierTransform.fourier F'
  have hFh : ∀ w, Fh w = ∫ v, F (coordEquiv v) * ph (-(2 * Real.pi * @inner ℝ _ _ v w)) := by
    intro w
    have h0 : Fh w = FourierTransform.fourier (F' : EuclideanSpace ℝ (Fin 3) → ℂ) w := by
      rw [← SchwartzMap.fourier_coe]
    rw [h0, Real.fourier_eq']
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul, hF', ph]
    rw [mul_comm]
    congr 2
    push_cast; ring
  have hinv : ∀ v, ∫ w, Fh w * ph (2 * Real.pi * @inner ℝ _ _ v w) = F (coordEquiv v) := by
    intro v
    have h0 : FourierTransformInv.fourierInv Fh = F' := FourierTransform.fourierInv_fourier_eq F'
    have h1 : FourierTransformInv.fourierInv (Fh : EuclideanSpace ℝ (Fin 3) → ℂ) v =
        F (coordEquiv v) := by
      rw [← SchwartzMap.fourierInv_coe, h0, hF']
    rw [← h1, Real.fourierInv_eq']
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [smul_eq_mul, ph]
    rw [mul_comm, real_inner_comm]
    congr 2
    push_cast; ring
  refine ⟨c₁⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dualEquiv Fh, c₁⁻¹ * c₂,
    mul_ne_zero (inv_ne_zero hc₁) hc₂, fun x => ?_, fun k => ?_⟩
  · have h3 : (c₁⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dualEquiv Fh : SchwartzMap E3 ℂ) x
        = c₁⁻¹ * Fh (dualEquiv x) := rfl
    rw [h3, hFh]
    simp only [inner_dualEquiv]
    rw [h₁ fun k => F k * ph (-(mk3 k x)), inv_mul_cancel_left₀ hc₁]
  · have h3 : ∀ x, (c₁⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dualEquiv Fh :
        SchwartzMap E3 ℂ) x * ph (mk3 k x) =
        c₁⁻¹ * (Fh (dualEquiv x) *
          ph (2 * Real.pi * @inner ℝ _ _ (coordEquiv.symm k) (dualEquiv x))) := by
      intro x
      rw [inner_dualEquiv, ContinuousLinearEquiv.apply_symm_apply, ← mul_assoc]
      rfl
    simp only [h3]
    rw [MeasureTheory.integral_const_mul,
      h₂ fun w => Fh w * ph (2 * Real.pi * @inner ℝ _ _ (coordEquiv.symm k) w), hinv,
      ContinuousLinearEquiv.apply_symm_apply, mul_assoc]

/-! ### Rapid decrease, polynomial growth, integrability -/

/-- Continuous and rapidly decreasing. -/
private def RD (G : E3 → ℂ) : Prop :=
  Continuous G ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ x : E3, ‖G x‖ ≤ C / (1 + ‖x‖) ^ N

private lemma RD.weighted {G : E3 → ℂ} (hG : RD G) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖G x‖ * (1 + ‖x‖) ^ N ≤ C := by
  obtain ⟨C, hC⟩ := hG.2 N
  have h : ∀ x, ‖G x‖ * (1 + ‖x‖) ^ N ≤ C := fun x =>
    (le_div_iff₀ (by positivity)).1 (hC x)
  exact ⟨C, le_trans (by positivity) (h 0), h⟩

private lemma RD.star {G : E3 → ℂ} (hG : RD G) : RD fun x => star (G x) :=
  ⟨hG.1.star, fun N => by simpa only [norm_star] using hG.2 N⟩

private lemma RD.of_schwartz (S : SchwartzMap E3 ℂ) : RD S := by
  refine ⟨S.continuous, fun N => ⟨2 ^ N * ((Finset.Iic (N, 0)).sup
    (fun m : ℕ × ℕ => (SchwartzMap.seminorm ℂ m.1 m.2 : Seminorm ℂ (SchwartzMap E3 ℂ)))) S,
    fun x => (le_div_iff₀ (by positivity)).2 ?_⟩⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0)) le_rfl le_rfl S x
  rw [norm_iteratedFDeriv_zero, mul_comm] at h
  exact h

private lemma integrable_weight : MeasureTheory.Integrable fun x : E3 => ((1 + ‖x‖) ^ 4)⁻¹ := by
  have hfin : ((Module.finrank ℝ E3 : ℕ) : ℝ) < 4 := by
    have : Module.finrank ℝ E3 = 3 := by simp [Module.finrank_prod]
    rw [this]; norm_num
  refine (integrable_one_add_norm (μ := MeasureTheory.volume) hfin).congr
    (Filter.Eventually.of_forall fun x => ?_)
  have h0 : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  change (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖) ^ 4)⁻¹
  rw [Real.rpow_neg h0]
  norm_cast

private lemma RD.integrable_smul {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {G : E3 → ℂ} (hG : RD G) {v : E3 → H} (hv : Continuous v) (K : ℝ) (M : ℕ)
    (hK : ∀ x, ‖v x‖ ≤ K * (1 + ‖x‖) ^ M) :
    MeasureTheory.Integrable fun x => G x • v x := by
  obtain ⟨C, hC0, hC⟩ := hG.weighted (M + 4)
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0)
    simpa using this
  refine (integrable_weight.const_mul (C * K)).mono'
    (hG.1.smul hv).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hp : (0 : ℝ) < (1 + ‖x‖) ^ 4 := by positivity
  rw [norm_smul, ← div_eq_mul_inv, le_div_iff₀ hp]
  calc ‖G x‖ * ‖v x‖ * (1 + ‖x‖) ^ 4
      ≤ ‖G x‖ * (K * (1 + ‖x‖) ^ M) * (1 + ‖x‖) ^ 4 := by gcongr; exact hK x
    _ = (‖G x‖ * (1 + ‖x‖) ^ (M + 4)) * K := by ring
    _ ≤ C * K := by gcongr; exact hC x

private lemma RD.integrable {G : E3 → ℂ} (hG : RD G) : MeasureTheory.Integrable G := by
  have h := hG.integrable_smul (v := fun _ => (1 : ℂ)) continuous_const 1 0 (by simp)
  simpa using h

private lemma RD.integrable_smul_prod {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {a b : E3 → ℂ} (ha : RD a) (hb : RD b) {v : E3 × E3 → H} (hv : Continuous v) (K : ℝ) (M : ℕ)
    (hK : ∀ z, ‖v z‖ ≤ K * ((1 + ‖z.1‖) ^ M * (1 + ‖z.2‖) ^ M)) :
    MeasureTheory.Integrable (fun z : E3 × E3 => (a z.1 * b z.2) • v z)
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  obtain ⟨C, hC0, hC⟩ := ha.weighted (M + 4)
  obtain ⟨C', hC0', hC'⟩ := hb.weighted (M + 4)
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0)
    simpa using this
  refine ((integrable_weight.mul_prod integrable_weight).const_mul (C * C' * K)).mono'
    (Continuous.aestronglyMeasurable
      (((ha.1.comp continuous_fst).mul (hb.1.comp continuous_snd)).smul hv))
    (Filter.Eventually.of_forall fun z => ?_)
  have hp : (0 : ℝ) < (1 + ‖z.1‖) ^ 4 * (1 + ‖z.2‖) ^ 4 := by positivity
  rw [norm_smul, norm_mul, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hp]
  calc ‖a z.1‖ * ‖b z.2‖ * ‖v z‖ * ((1 + ‖z.1‖) ^ 4 * (1 + ‖z.2‖) ^ 4)
      ≤ ‖a z.1‖ * ‖b z.2‖ * (K * ((1 + ‖z.1‖) ^ M * (1 + ‖z.2‖) ^ M)) *
          ((1 + ‖z.1‖) ^ 4 * (1 + ‖z.2‖) ^ 4) := by gcongr; exact hK z
    _ = (‖a z.1‖ * (1 + ‖z.1‖) ^ (M + 4)) * (‖b z.2‖ * (1 + ‖z.2‖) ^ (M + 4)) * K := by ring
    _ ≤ C * C' * K := by gcongr; exacts [hC _, hC' _]

/-- The inner product of two Bochner integrals as a double integral. -/
private lemma inner_integral_integral {H X Y : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : MeasureTheory.Measure X} {ν : MeasureTheory.Measure Y}
    [MeasureTheory.SFinite ρ] [MeasureTheory.SFinite ν]
    {f : X → H} {g : Y → H} (hf : MeasureTheory.Integrable f ρ)
    (hg : MeasureTheory.Integrable g ν) :
    @inner ℂ H _ (∫ x, f x ∂ρ) (∫ y, g y ∂ν) =
      ∫ z : X × Y, @inner ℂ H _ (f z.1) (g z.2) ∂(ρ.prod ν) := by
  have hint : MeasureTheory.Integrable (fun z : X × Y => @inner ℂ H _ (f z.1) (g z.2))
      (ρ.prod ν) := by
    refine (hf.norm.mul_prod hg.norm).mono' ?_
      (Filter.Eventually.of_forall fun z => norm_inner_le_norm _ _)
    exact hf.aestronglyMeasurable.comp_fst.inner hg.aestronglyMeasurable.comp_snd
  rw [MeasureTheory.integral_prod_symm _ hint, ← integral_inner hg]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change @inner ℂ H _ (∫ x, f x ∂ρ) (g y) = ∫ x, @inner ℂ H _ (f x) (g y) ∂ρ
  rw [← inner_conj_symm, ← integral_inner hf, ← integral_conj]
  simp only [inner_conj_symm]

/-! ### The reconstruction data and Lemma S -/

/-- The reconstruction data: string map, translations, unitary group, spectral measures. -/
private structure Sys {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : List (SchwartzMap E3 ℂ) → H) (T : E3 → SchwartzMap E3 ℂ → SchwartzMap E3 ℂ)
    (U : E3 → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure E3) : Prop where
  hT : ∀ a f x, T a f x = f (x - a)
  hlin : ∀ (P Q : List (SchwartzMap E3 ℂ)) (a b : ℂ) (f g : SchwartzMap E3 ℂ),
    Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q)
  hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap E3 ℂ), L.length = n →
    ‖Φ L‖ ≤ C * (L.map (fun f => ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
      SchwartzMap.seminorm ℂ i j f)).prod
  hdense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ
  hU_iso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖
  hU_add : ∀ a b ψ, U (a + b) ψ = U a (U b ψ)
  hU_cont : ∀ ψ, Continuous (fun a => U a ψ)
  hU_Φ : ∀ a L, U a (Φ L) = Φ (L.map (T a))
  hfin : ∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)
  hrep : ∀ ψ a, @inner ℂ H _ ψ (U a ψ) = ∫ k, ph (mk3 k a) ∂(μ ψ)

section Data

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Φ : List (SchwartzMap E3 ℂ) → H} {T : E3 → SchwartzMap E3 ℂ → SchwartzMap E3 ℂ}
  {U : E3 → (H →L[ℂ] H)}
  {μ : H → MeasureTheory.Measure E3}

omit [CompleteSpace H] in
private lemma Sys.integrable_orbit (S : Sys Φ T U μ) {G : E3 → ℂ} (hG : RD G) (w : H) :
    MeasureTheory.Integrable fun x => G x • U x w :=
  hG.integrable_smul (S.hU_cont w) ‖w‖ 0 (fun x => by simp [S.hU_iso])

omit [CompleteSpace H] in
private lemma Sys.inner_orbit (S : Sys Φ T U μ) (w : H) (x y : E3) :
    @inner ℂ H _ (U x w) (U y w) = ∫ k, ph (mk3 k (y - x)) ∂(μ w) := by
  let V : H →ₗᵢ[ℂ] H := ⟨(U x).toLinearMap, S.hU_iso x⟩
  have h1 : U y w = U x (U (y - x) w) := by rw [← S.hU_add, add_sub_cancel]
  rw [h1, ← S.hrep]
  exact V.inner_map_map w (U (y - x) w)

private lemma mk3_sub (k x y : E3) : mk3 k (y - x) = -(mk3 k x) + mk3 k y := by
  unfold mk3; simp only [Prod.fst_sub, Prod.snd_sub]; ring

/-- **Lemma S.** -/
private lemma Sys.norm_sq_smear (S : Sys Φ T U μ) {G : E3 → ℂ} (hG : RD G) (w : H) :
    ‖∫ x, G x • U x w‖ ^ 2 = ∫ k, ‖∫ x, G x * ph (mk3 k x)‖ ^ 2 ∂(μ w) := by
  have := S.hfin w
  have hint := S.integrable_orbit hG w
  have hGi : MeasureTheory.Integrable G := hG.integrable
  have hstar : MeasureTheory.Integrable fun x => star (G x) := hG.star.integrable
  -- the triple integrand
  have hK : MeasureTheory.Integrable (Function.uncurry fun (k : E3) (z : E3 × E3) =>
      (star (G z.1) * G z.2) * ph (mk3 k (z.2 - z.1)))
      ((μ w).prod (MeasureTheory.volume.prod MeasureTheory.volume)) := by
    have h1 : MeasureTheory.Integrable (fun p : E3 × (E3 × E3) =>
        (1 : ℂ) * (star (G p.2.1) * G p.2.2))
        ((μ w).prod (MeasureTheory.volume.prod MeasureTheory.volume)) :=
      (MeasureTheory.integrable_const (1 : ℂ)).mul_prod (hstar.mul_prod hGi)
    refine h1.mono (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun p => ?_)
    · have hc := hG.1
      have hcs := hG.1.star
      have h2 : Continuous fun p : E3 × (E3 × E3) => ph (mk3 p.1 (p.2.2 - p.2.1)) :=
        continuous_ph.comp (continuous_mk3.comp (by fun_prop :
          Continuous fun p : E3 × (E3 × E3) => ((p.1, p.2.2 - p.2.1) : E3 × E3)))
      exact ((hcs.comp (continuous_fst.comp continuous_snd)).mul
        (hc.comp (continuous_snd.comp continuous_snd))).mul h2
    · simp only [Function.uncurry, norm_mul, norm_ph, mul_one, one_mul, le_refl]
  have hL : @inner ℂ H _ (∫ x, G x • U x w) (∫ x, G x • U x w) =
      ∫ z : E3 × E3, ∫ k, (star (G z.1) * G z.2) * ph (mk3 k (z.2 - z.1)) ∂(μ w)
        ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [inner_integral_integral hint hint]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change @inner ℂ H _ (G z.1 • U z.1 w) (G z.2 • U z.2 w) = _
    rw [inner_smul_left, inner_smul_right, S.inner_orbit, ← mul_assoc]
    exact (MeasureTheory.integral_const_mul _ _).symm
  have hR : ∀ k, (((‖∫ x, G x * ph (mk3 k x)‖ ^ 2 : ℝ)) : ℂ) =
      ∫ z : E3 × E3, (star (G z.1) * G z.2) * ph (mk3 k (z.2 - z.1))
        ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
    intro k
    have h1 : ∀ z : E3 × E3, (star (G z.1) * G z.2) * ph (mk3 k (z.2 - z.1)) =
        (starRingEnd ℂ) (G z.1 * ph (mk3 k z.1)) * (G z.2 * ph (mk3 k z.2)) := by
      intro z
      rw [mk3_sub, ph_add, map_mul, ← star_ph]
      simp only [Complex.star_def]
      ring
    simp only [h1]
    rw [MeasureTheory.integral_prod_mul (fun x => (starRingEnd ℂ) (G x * ph (mk3 k x)))
      (fun x => G x * ph (mk3 k x)), integral_conj, Complex.conj_mul']
    push_cast; rfl
  have hfinal : ((‖∫ x, G x • U x w‖ ^ 2 : ℝ) : ℂ) =
      ((∫ k, ‖∫ x, G x * ph (mk3 k x)‖ ^ 2 ∂(μ w) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [hR]
    rw [MeasureTheory.integral_integral_swap hK, ← hL, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  exact Complex.ofReal_injective hfinal

private lemma Sys.smear_eq_zero (S : Sys Φ T U μ) {G : E3 → ℂ} (hG : RD G) (w : H)
    (h0 : ∀ᵐ k ∂(μ w), ∫ x, G x * ph (mk3 k x) = 0) : ∫ x, G x • U x w = 0 := by
  have h1 := S.norm_sq_smear hG w
  have h2 : ∫ k, ‖∫ x, G x * ph (mk3 k x)‖ ^ 2 ∂(μ w) = 0 := by
    rw [MeasureTheory.integral_congr_ae (g := fun _ => (0 : ℝ))
      (h0.mono fun k hk => by simp only [hk, norm_zero]; norm_num),
      MeasureTheory.integral_zero]
  rw [h2] at h1
  exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h1)

end Data

section Letters

/-- Invariant mass. -/
private noncomputable def massF (k : E3) : ℝ := Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))

/-- Velocity of the spatial momentum on the shell of mass `lam`. -/
private noncomputable def velF (lam : ℝ) (k : E3) : ℝ × ℝ :=
  let ω := Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
  (k.1 / ω, k.2.1 / ω)

private noncomputable def hrF (lam : ℝ) (k : E3) : ℝ :=
  k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)

/-- Wave packet. -/
private noncomputable def pktF (lam : ℝ) (fh : E3 → ℂ) (t : ℝ) (x : E3) : ℂ :=
  ∫ k : E3, fh k * ph (t * hrF lam k - mk3 k x) ∂MeasureTheory.volume

/-- Admissible letters. -/
private def AdmF {H : Type} (μ : H → MeasureTheory.Measure E3) (F_b : Finset ℝ) (α β : ℝ)
    (U_l : List (SchwartzMap E3 ℂ)) (lam : ℝ) (fh : E3 → ℂ) (c d lo hi : E3) : Prop :=
  (∀ f ∈ U_l, HasCompactSupport (f : E3 → ℂ)) ∧
  lam ∈ F_b ∧
  ContDiff ℝ (⊤ : ℕ∞) fh ∧
  tsupport fh ⊆
    {k : E3 | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
      c.2.2 < k.2.2 ∧ k.2.2 < d.2.2} ∧
  (∀ k ∈ Set.Icc c d, 0 < k.2.2 ∧ α ^ 2 < mk3 k k ∧ mk3 k k < β ^ 2) ∧
  (∀ ψ, μ ψ {k | k ∈ Set.Icc c d ∧ massF k ≠ lam} = 0) ∧
  (∀ k ∈ Set.Icc c d, ((velF lam k).1, (velF lam k).2, (1 : ℝ)) ∈ Set.Icc lo hi)

/-- Mass-shell patch. -/
private def PatchF (lam : ℝ) (O : Set (ℝ × ℝ)) : Set E3 :=
  {k | 0 < k.2.2 ∧ massF k = lam ∧ velF lam k ∈ O}

@[fun_prop]
private lemma continuous_massF : Continuous massF := by unfold massF; fun_prop

private lemma continuous_velF {lam : ℝ} (hlam : 0 < lam) : Continuous (velF lam) := by
  have h1 : ∀ k : E3, Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) ≠ 0 := fun k =>
    (Real.sqrt_pos.2 (by positivity)).ne'
  unfold velF
  exact (continuous_fst.div (by fun_prop) h1).prodMk
    ((continuous_fst.comp continuous_snd).div (by fun_prop) h1)

private lemma measurableSet_patchF {lam : ℝ} (hlam : 0 < lam) {O : Set (ℝ × ℝ)} (hO : IsOpen O) :
    MeasurableSet (PatchF lam O) := by
  have h1 : MeasurableSet {k : E3 | 0 < k.2.2} := measurableSet_lt measurable_const (by fun_prop)
  exact h1.inter ((measurableSet_eq_fun continuous_massF.measurable measurable_const).inter
    (hO.preimage (continuous_velF hlam)).measurableSet)

private lemma hasCompactSupport_of_box {fh : E3 → ℂ} {c d : E3}
    (h : tsupport fh ⊆ {k : E3 | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
      c.2.2 < k.2.2 ∧ k.2.2 < d.2.2}) :
    HasCompactSupport fh ∧ ∀ k, fh k ≠ 0 → k ∈ Set.Icc c d := by
  have h1 : tsupport fh ⊆ Set.Icc c d := by
    intro k hk
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h hk
    exact ⟨⟨h1.le, h3.le, h5.le⟩, ⟨h2.le, h4.le, h6.le⟩⟩
  exact ⟨isCompact_Icc.of_isClosed_subset (isClosed_tsupport fh) h1,
    fun k hk => h1 (subset_tsupport _ hk)⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Φ : List (SchwartzMap E3 ℂ) → H} {T : E3 → SchwartzMap E3 ℂ → SchwartzMap E3 ℂ}
  {U : E3 → (H →L[ℂ] H)} {E : Set E3 → (H →L[ℂ] H)} {μ : H → MeasureTheory.Measure E3}

omit [CompleteSpace H] in
/-- A letter vector is the smearing of a string vector against a Schwartz packet. -/
private lemma letter_eq (S : Sys Φ T U μ) {fh : E3 → ℂ} (hs : ContDiff ℝ (⊤ : ℕ∞) fh)
    (hc : HasCompactSupport fh) (lam : ℝ) :
    ∃ (G : SchwartzMap E3 ℂ) (c : ℂ), c ≠ 0 ∧ (∀ k, ∫ x, G x * ph (mk3 k x) = c * fh k) ∧
      ∀ L, (∫ x : E3, pktF lam fh 0 x • Φ (L.map (T x))) = ∫ x : E3, G x • U x (Φ L) := by
  obtain ⟨G, c, hc0, hG, hinv⟩ := exists_packet fh hs hc
  refine ⟨G, c, hc0, hinv, fun L => ?_⟩
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h1 : pktF lam fh 0 x = G x := by
    rw [hG]
    unfold pktF
    simp only [zero_mul, zero_sub]
  change pktF lam fh 0 x • Φ (L.map (T x)) = G x • U x (Φ L)
  rw [h1, S.hU_Φ]

omit [CompleteSpace H] in
/-- The functional `w ↦ ⟪η, ∫ G x • U x w⟫` vanishes as soon as it vanishes on compact strings. -/
private lemma smear_orth_of_compact (S : Sys Φ T U μ) (G : SchwartzMap E3 ℂ) (η : H)
    (h : ∀ L : List (SchwartzMap E3 ℂ), (∀ f ∈ L, HasCompactSupport (f : E3 → ℂ)) →
      @inner ℂ H _ η (∫ x : E3, G x • U x (Φ L)) = 0) (w : H) :
    @inner ℂ H _ η (∫ x : E3, G x • U x w) = 0 := by
  have hG : RD G := RD.of_schwartz G
  have hint : ∀ w, MeasureTheory.Integrable fun x => G x • U x w := S.integrable_orbit hG
  let ℓ₀ : H →ₗ[ℂ] ℂ :=
    { toFun := fun w => @inner ℂ H _ η (∫ x : E3, G x • U x w)
      map_add' := fun v w => by
        simp only [map_add, smul_add]
        rw [MeasureTheory.integral_add (hint v) (hint w), inner_add_right]
      map_smul' := fun a w => by
        simp only [map_smul, RingHom.id_apply]
        simp_rw [smul_comm (_ : ℂ) a]
        rw [MeasureTheory.integral_smul, inner_smul_right, smul_eq_mul] }
  let ℓ : H →L[ℂ] ℂ := ℓ₀.mkContinuous (‖η‖ * ∫ x, ‖G x‖) (fun w => by
    change ‖@inner ℂ H _ η (∫ x : E3, G x • U x w)‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg η)
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_smul, S.hU_iso]
    exact MeasureTheory.integral_mul_const _ _)
  have hker : ∀ L : List (SchwartzMap E3 ℂ), Φ L ∈ LinearMap.ker (ℓ : H →ₗ[ℂ] ℂ) := by
    intro L
    have h1 := compact_strings_dense Φ S.hlin S.hbound (LinearMap.ker (ℓ : H →ₗ[ℂ] ℂ))
      ℓ.isClosed_ker (fun L hL => h L hL) L [] (by simp)
    simpa using h1
  have h2 : (Submodule.span ℂ (Set.range Φ) : Set H) ⊆ LinearMap.ker (ℓ : H →ₗ[ℂ] ℂ) := by
    have h3 : Submodule.span ℂ (Set.range Φ) ≤ LinearMap.ker (ℓ : H →ₗ[ℂ] ℂ) :=
      Submodule.span_le.2 (by rintro _ ⟨L, rfl⟩; exact hker L)
    exact h3
  have h3 : w ∈ closure (Submodule.span ℂ (Set.range Φ) : Set H) := by
    rw [S.hdense]; exact Set.mem_univ w
  exact closure_minimal h2 ℓ.isClosed_ker h3

/-- The smeared matrix element is the spectral integral of the profile. -/
private lemma inner_smear (S : Sys Φ T U μ) (G : SchwartzMap E3 ℂ) (η : H) :
    @inner ℂ H _ η (∫ x : E3, G x • U x η) = ∫ k, (∫ x, G x * ph (mk3 k x)) ∂(μ η) := by
  have := S.hfin η
  have hG : RD G := RD.of_schwartz G
  have h1 : MeasureTheory.Integrable (Function.uncurry fun (k : E3) (x : E3) =>
      G x * ph (mk3 k x)) ((μ η).prod MeasureTheory.volume) := by
    have h2 : MeasureTheory.Integrable (fun p : E3 × E3 => (1 : ℂ) * G p.2)
        ((μ η).prod MeasureTheory.volume) :=
      (MeasureTheory.integrable_const (1 : ℂ)).mul_prod hG.integrable
    refine h2.mono (Continuous.aestronglyMeasurable ?_) (Filter.Eventually.of_forall fun p => ?_)
    · exact (hG.1.comp continuous_snd).mul (continuous_ph.comp continuous_mk3)
    · simp only [Function.uncurry, norm_mul, norm_ph, mul_one, one_mul, le_refl]
  rw [MeasureTheory.integral_integral_swap h1, ← integral_inner (S.integrable_orbit hG η)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change @inner ℂ H _ η (G x • U x η) = ∫ k, G x * ph (mk3 k x) ∂(μ η)
  rw [inner_smul_right, S.hrep, MeasureTheory.integral_const_mul]

/-- **Statement 13a**, with letters whose velocity box is `[lo, hi] × {1}`. -/
private lemma local_cyclicity (S : Sys Φ T U μ) (P : Spec E μ) {F_b : Finset ℝ} {α β : ℝ}
    (hα : 0 < α) (hFb : ∀ lam ∈ F_b, α < lam ∧ lam < β)
    (hgap : ∀ ψ, μ ψ {k | α < massF k ∧ massF k < β ∧ massF k ∉ (F_b : Set ℝ)} = 0)
    {lam : ℝ} (hlam : lam ∈ F_b) {O : Set (ℝ × ℝ)} (hO : IsOpen O) (η : H)
    (hη : E (PatchF lam O) η = η)
    (h : ∀ (U_l : List (SchwartzMap E3 ℂ)) (fh : E3 → ℂ) (c d lo hi : E3),
      AdmF μ F_b α β U_l lam fh c d lo hi → lo.2.2 = 1 → hi.2.2 = 1 →
      (∀ w ∈ Set.Icc lo hi, (w.1, w.2.1) ∈ O) →
      @inner ℂ H _ η (∫ x : E3, pktF lam fh 0 x • Φ (U_l.map (T x))) = 0) : η = 0 := by
  have hfin := S.hfin η
  have hlam0 : 0 < lam := hα.trans (hFb lam hlam).1
  have hmeas := measurableSet_patchF hlam0 hO
  suffices hnull : μ η (PatchF lam O) = 0 by
    rw [← hη]; exact P.eq_zero_of_null hmeas hnull
  refine MeasureTheory.measure_null_of_locally_null _ fun k₀ hk₀ => ?_
  obtain ⟨hk0, hkm, hkv⟩ := hk₀
  -- velocity box
  obtain ⟨δ, hδ, hδO⟩ : ∃ δ > 0, Set.Icc ((velF lam k₀).1 - δ, (velF lam k₀).2 - δ)
      ((velF lam k₀).1 + δ, (velF lam k₀).2 + δ) ⊆ O := by
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO _ hkv
    refine ⟨ε / 2, half_pos hε, fun w hw => hεO ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hw
    simp only at h1 h2 h3 h4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- a good open neighbourhood
  let G : Set E3 := {k | 0 < k.2.2} ∩ ({k | α ^ 2 < mk3 k k} ∩ ({k | mk3 k k < β ^ 2} ∩
    ((massF ⁻¹' ((F_b.erase lam : Finset ℝ) : Set ℝ)ᶜ) ∩
      (velF lam ⁻¹' (Set.Ioo ((velF lam k₀).1 - δ) ((velF lam k₀).1 + δ) ×ˢ
        Set.Ioo ((velF lam k₀).2 - δ) ((velF lam k₀).2 + δ))))))
  have hmk : Continuous fun k : E3 => mk3 k k := by unfold mk3; fun_prop
  have hGo : IsOpen G := by
    refine (isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_lt continuous_const hmk).inter ((isOpen_lt hmk continuous_const).inter
        (IsOpen.inter ?_ ?_)))
    · exact (Finset.isClosed _).isOpen_compl.preimage continuous_massF
    · exact (isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_velF hlam0)
  have hmk0 : mk3 k₀ k₀ = lam ^ 2 := by
    have h1 : 0 < k₀.2.2 ^ 2 - (k₀.1 ^ 2 + k₀.2.1 ^ 2) := by
      apply Real.sqrt_pos.1
      change 0 < massF k₀
      rw [hkm]; exact hlam0
    have h2 := Real.sq_sqrt h1.le
    change massF k₀ ^ 2 = _ at h2
    rw [hkm] at h2
    rw [h2]; unfold mk3; ring
  have hk₀G : k₀ ∈ G := by
    refine ⟨hk0, ?_, ?_, ?_, ?_⟩
    · change α ^ 2 < mk3 k₀ k₀
      rw [hmk0]; exact pow_lt_pow_left₀ (hFb lam hlam).1 hα.le two_ne_zero
    · change mk3 k₀ k₀ < β ^ 2
      rw [hmk0]; exact pow_lt_pow_left₀ (hFb lam hlam).2 hlam0.le two_ne_zero
    · change massF k₀ ∉ ((F_b.erase lam : Finset ℝ) : Set ℝ)
      rw [hkm]; simp
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨ρ, hρ, hρG⟩ := Metric.isOpen_iff.1 hGo _ hk₀G
  -- the momentum box and the bump
  let c : E3 := (k₀.1 - ρ / 2, k₀.2.1 - ρ / 2, k₀.2.2 - ρ / 2)
  let d : E3 := (k₀.1 + ρ / 2, k₀.2.1 + ρ / 2, k₀.2.2 + ρ / 2)
  have hbox : Set.Icc c d ⊆ G := by
    intro k hk
    refine hρG ?_
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩ := hk
    simp only [c, d] at h1 h2 h3 h4 h5 h6
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Real.dist_eq,
      Real.dist_eq, Real.dist_eq, abs_lt, abs_lt, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let χ : ContDiffBump k₀ := ⟨ρ / 8, ρ / 4, by positivity, by linarith⟩
  let fh : E3 → ℂ := fun k => ((χ k : ℝ) : ℂ)
  have hfs : ContDiff ℝ (⊤ : ℕ∞) fh := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hsupp : tsupport fh ⊆ {k : E3 | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
      c.2.2 < k.2.2 ∧ k.2.2 < d.2.2} := by
    intro k hk
    have h1 : k ∈ tsupport χ :=
      closure_mono (fun y hy => by
        rw [Function.mem_support] at hy ⊢
        intro h0; exact hy (by simp only [fh, h0, Complex.ofReal_zero])) hk
    rw [χ.tsupport_eq, Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff,
      Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_le, abs_le, abs_le] at h1
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := h1
    have hr : χ.rOut = ρ / 4 := rfl
    rw [hr] at h1 h2 h3 h4 h5 h6
    simp only [c, d]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hfc := (hasCompactSupport_of_box hsupp).1
  let lo : E3 := ((velF lam k₀).1 - δ, (velF lam k₀).2 - δ, 1)
  let hi : E3 := ((velF lam k₀).1 + δ, (velF lam k₀).2 + δ, 1)
  have hadm : ∀ U_l : List (SchwartzMap E3 ℂ), (∀ f ∈ U_l, HasCompactSupport (f : E3 → ℂ)) →
      AdmF μ F_b α β U_l lam fh c d lo hi := by
    intro U_l hU_l
    refine ⟨hU_l, hlam, hfs, hsupp, fun k hk => ?_, fun ψ => ?_, fun k hk => ?_⟩
    · have h1 := hbox hk
      exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
    · refine MeasureTheory.measure_mono_null ?_ (hgap ψ)
      rintro k ⟨hk, hne⟩
      obtain ⟨-, h1, h2, h3, -⟩ := hbox hk
      have h4 : massF k = Real.sqrt (mk3 k k) := by
        unfold massF mk3; congr 1; ring
      have h5 : 0 < β := hlam0.trans (hFb lam hlam).2
      refine ⟨?_, ?_, fun h6 => h3 ?_⟩
      · rw [h4]; exact Real.lt_sqrt_of_sq_lt h1
      · rw [h4]; exact (Real.sqrt_lt' h5).2 h2
      · simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨h6, hne⟩
    · obtain ⟨-, -, -, -, h1, h2⟩ := hbox hk
      exact ⟨⟨h1.1.le, h2.1.le, le_rfl⟩, ⟨h1.2.le, h2.2.le, le_rfl⟩⟩
  have hvel : ∀ w ∈ Set.Icc lo hi, (w.1, w.2.1) ∈ O := by
    rintro w ⟨⟨h1, h2, -⟩, ⟨h3, h4, -⟩⟩
    exact hδO ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  -- the spectral integral of the bump vanishes
  obtain ⟨Gs, cc, hcc, hGs, hvec⟩ := letter_eq S hfs hfc lam
  have h1 : @inner ℂ H _ η (∫ x : E3, Gs x • U x η) = 0 := by
    refine smear_orth_of_compact S Gs η (fun L hL => ?_) η
    rw [← hvec]
    exact h L fh c d lo hi (hadm L hL) rfl rfl hvel
  rw [inner_smear S] at h1
  simp only [hGs] at h1
  rw [MeasureTheory.integral_const_mul, mul_eq_zero, or_iff_right hcc] at h1
  have h2 : ∫ k, χ k ∂(μ η) = 0 := by
    have h3 : ((∫ k, χ k ∂(μ η) : ℝ) : ℂ) = 0 := by rw [← integral_complex_ofReal]; exact h1
    exact_mod_cast h3
  have hint : MeasureTheory.Integrable (fun k => χ k) (μ η) :=
    χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  rw [MeasureTheory.integral_eq_zero_iff_of_nonneg (fun k => χ.nonneg) hint] at h2
  refine ⟨Metric.ball k₀ (ρ / 4), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity)),
    ?_⟩
  refine MeasureTheory.measure_mono_null ?_ (MeasureTheory.ae_iff.1 h2)
  intro k hk h0
  have h3 : k ∈ Function.support χ := by rw [χ.support_eq]; exact hk
  exact h3 h0

/-- Letter vectors with velocity box in `O` are localised on the patch over `O`. -/
private lemma letter_localised (S : Sys Φ T U μ) (P : Spec E μ)
    (hcomm : ∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ))
    (huniv : ∀ ψ, E Set.univ ψ = ψ) {F_b : Finset ℝ} {α β : ℝ}
    {lam : ℝ} (hlam0 : 0 < lam) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    {U_l : List (SchwartzMap E3 ℂ)} {fh : E3 → ℂ} {c d lo hi : E3}
    (hadm : AdmF μ F_b α β U_l lam fh c d lo hi)
    (hv : ∀ w ∈ Set.Icc lo hi, (w.1, w.2.1) ∈ O) :
    E (PatchF lam O) (∫ x : E3, pktF lam fh 0 x • Φ (U_l.map (T x))) =
      ∫ x : E3, pktF lam fh 0 x • Φ (U_l.map (T x)) := by
  obtain ⟨-, -, hfs, hsupp, hcone, hmass, hvbox⟩ := hadm
  obtain ⟨hfc, hfbox⟩ := hasCompactSupport_of_box hsupp
  have hmeas := measurableSet_patchF hlam0 hO
  obtain ⟨G, cc, hcc, hG, hvec⟩ := letter_eq S hfs hfc lam
  rw [hvec]
  have hRD : RD G := RD.of_schwartz G
  set v := ∫ x : E3, G x • U x (Φ U_l) with hv_def
  have h1 : E (PatchF lam O)ᶜ v = 0 := by
    rw [hv_def, ← ContinuousLinearMap.integral_comp_comm _ (S.integrable_orbit hRD _)]
    simp only [map_smul, ← hcomm _ hmeas.compl]
    refine S.smear_eq_zero hRD _ ?_
    rw [MeasureTheory.ae_iff, P.measure_eq hmeas.compl]
    · refine MeasureTheory.measure_mono_null ?_ (hmass (Φ U_l))
      rintro k ⟨hk1, hk2⟩
      change ¬ (∫ x, G x * ph (mk3 k x) = 0) at hk1
      rw [hG] at hk1
      have hk3 := hfbox k (right_ne_zero_of_mul hk1)
      refine ⟨hk3, fun hm => hk2 ⟨(hcone k hk3).1, hm, ?_⟩⟩
      exact hv _ (hvbox k hk3)
    · simp only [hG]
      exact (measurableSet_eq_fun (measurable_const.mul hfs.continuous.measurable)
        measurable_const).compl
  have h2 := P.eq_univ_of_null hmeas ((P.eq_zero_iff hmeas.compl v).1 h1)
  rw [h2, huniv]

/-- The letter vectors of mass `lam` and velocity box in `O × {1}`. -/
private def LetterSet (Φ : List (SchwartzMap E3 ℂ) → H)
    (T : E3 → SchwartzMap E3 ℂ → SchwartzMap E3 ℂ) (μ : H → MeasureTheory.Measure E3)
    (F_b : Finset ℝ) (α β : ℝ) (lam : ℝ) (O : Set (ℝ × ℝ)) : Set H :=
  {v | ∃ (U_l : List (SchwartzMap E3 ℂ)) (fh : E3 → ℂ) (c d lo hi : E3),
    AdmF μ F_b α β U_l lam fh c d lo hi ∧ lo.2.2 = 1 ∧ hi.2.2 = 1 ∧
    (∀ w ∈ Set.Icc lo hi, (w.1, w.2.1) ∈ O) ∧
    v = ∫ x : E3, pktF lam fh 0 x • Φ (U_l.map (T x))}

/-- Local cyclicity as a density statement. -/
private lemma mem_closure_letters (S : Sys Φ T U μ) (P : Spec E μ)
    (hcomm : ∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ))
    (huniv : ∀ ψ, E Set.univ ψ = ψ) {F_b : Finset ℝ} {α β : ℝ}
    (hα : 0 < α) (hFb : ∀ lam ∈ F_b, α < lam ∧ lam < β)
    (hgap : ∀ ψ, μ ψ {k | α < massF k ∧ massF k < β ∧ massF k ∉ (F_b : Set ℝ)} = 0)
    {lam : ℝ} (hlam : lam ∈ F_b) {O : Set (ℝ × ℝ)} (hO : IsOpen O) (η : H)
    (hη : E (PatchF lam O) η = η) :
    η ∈ (Submodule.span ℂ (LetterSet Φ T μ F_b α β lam O)).topologicalClosure := by
  have hlam0 : 0 < lam := hα.trans (hFb lam hlam).1
  have hmeas := measurableSet_patchF hlam0 hO
  set V := (Submodule.span ℂ (LetterSet Φ T μ F_b α β lam O)).topologicalClosure with hV
  have hVc : IsClosed (V : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace V := hVc.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal V, Submodule.mem_orthogonal]
  intro u hu
  have h1 : E (PatchF lam O) u = 0 := by
    refine local_cyclicity S P hα hFb hgap hlam hO _ (P.idem hmeas u) ?_
    intro U_l fh c d lo hi hadm h1 h2 h3
    rw [P.symm hmeas, letter_localised S P hcomm huniv hlam0 hO hadm h3]
    refine (Submodule.mem_orthogonal' V u).1 hu _ (Submodule.le_topologicalClosure _ ?_)
    exact Submodule.subset_span ⟨U_l, fh, c, d, lo, hi, hadm, h1, h2, h3, rfl⟩
  rw [← hη, ← P.symm hmeas, h1, inner_zero_left]

end Letters

section Separated

/-- Future momenta whose mass belongs to the finite spectrum. -/
private def ShellF (F_b : Finset ℝ) : Set E3 := {k | 0 < k.2.2 ∧ massF k ∈ (F_b : Set ℝ)}

/-- The strip of the shell over an interval of the first coordinate of `k / mass k`. -/
private def CellF (F_b : Finset ℝ) (lo hi : ℝ) : Set E3 :=
  ShellF F_b ∩ (fun k : E3 => k.1 / massF k) ⁻¹' Set.Ioo lo hi

/-- The corresponding open set of velocities. -/
private def VelStrip (lo hi : ℝ) : Set (ℝ × ℝ) :=
  {v | lo * Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2)) < v.1 ∧
    v.1 < hi * Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2))}

private lemma isOpen_velStrip (lo hi : ℝ) : IsOpen (VelStrip lo hi) := by
  have h1 : IsOpen {v : ℝ × ℝ | lo * Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2)) < v.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {v : ℝ × ℝ | v.1 < hi * Real.sqrt (1 - (v.1 ^ 2 + v.2 ^ 2))} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

private lemma velStrip_disjoint {lo hi lo' hi' : ℝ} (h : hi ≤ lo' ∨ hi' ≤ lo) {v : ℝ × ℝ}
    (hv : v ∈ VelStrip lo hi) (hv' : v ∈ VelStrip lo' hi') : False := by
  have h0 := Real.sqrt_nonneg (1 - (v.1 ^ 2 + v.2 ^ 2))
  obtain ⟨h1, h2⟩ := hv
  obtain ⟨h3, h4⟩ := hv'
  rcases h with h | h
  · have := mul_le_mul_of_nonneg_right h h0; linarith
  · have := mul_le_mul_of_nonneg_right h h0; linarith

private lemma velF_mem_strip {lam lo hi : ℝ} (hlam : 0 < lam) {k : E3}
    (hk : k.1 / lam ∈ Set.Ioo lo hi) : velF lam k ∈ VelStrip lo hi := by
  set ω := Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.2 (by positivity)
  have hωsq : ω ^ 2 = lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : Real.sqrt (1 - ((k.1 / ω) ^ 2 + (k.2.1 / ω) ^ 2)) = lam / ω := by
    have h2 : 1 - ((k.1 / ω) ^ 2 + (k.2.1 / ω) ^ 2) = (lam / ω) ^ 2 := by
      field_simp
      linarith
    rw [h2, Real.sqrt_sq (by positivity)]
  obtain ⟨h2, h3⟩ := hk
  rw [lt_div_iff₀ hlam] at h2
  rw [div_lt_iff₀ hlam] at h3
  change lo * Real.sqrt (1 - ((k.1 / ω) ^ 2 + (k.2.1 / ω) ^ 2)) < k.1 / ω ∧
    k.1 / ω < hi * Real.sqrt (1 - ((k.1 / ω) ^ 2 + (k.2.1 / ω) ^ 2))
  rw [h1, ← mul_div_assoc, ← mul_div_assoc]
  exact ⟨by gcongr, by gcongr⟩

private lemma measurable_ratio : Measurable fun k : E3 => k.1 / massF k :=
  measurable_fst.div continuous_massF.measurable

private lemma measurableSet_shellF (F_b : Finset ℝ) : MeasurableSet (ShellF F_b) := by
  have h1 : MeasurableSet {k : E3 | 0 < k.2.2} := measurableSet_lt measurable_const (by fun_prop)
  exact h1.inter (continuous_massF.measurable F_b.measurableSet)

private lemma measurableSet_cellF (F_b : Finset ℝ) (lo hi : ℝ) :
    MeasurableSet (CellF F_b lo hi) :=
  (measurableSet_shellF F_b).inter (measurable_ratio measurableSet_Ioo)

/-- Vertical lines are null. -/
private lemma volume_vertical (x : ℝ) :
    (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) {p | p.1 = x} = 0 := by
  have h1 : {p : ℝ × ℝ | p.1 = x} = {x} ×ˢ Set.univ := by ext p; simp
  rw [h1, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_singleton, zero_mul]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Φ : List (SchwartzMap E3 ℂ) → H} {T : E3 → SchwartzMap E3 ℂ → SchwartzMap E3 ℂ}
  {U : E3 → (H →L[ℂ] H)} {E : Set E3 → (H →L[ℂ] H)} {μ : H → MeasureTheory.Measure E3}

/-- Components in a cell are limits of letter vectors with velocities in the matching strip. -/
private lemma cell_mem_closure (S : Sys Φ T U μ) (P : Spec E μ)
    (hcomm : ∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ))
    (huniv : ∀ ψ, E Set.univ ψ = ψ) {F_b : Finset ℝ} {α β : ℝ}
    (hα : 0 < α) (hFb : ∀ lam ∈ F_b, α < lam ∧ lam < β)
    (hgap : ∀ ψ, μ ψ {k | α < massF k ∧ massF k < β ∧ massF k ∉ (F_b : Set ℝ)} = 0)
    (lo hi : ℝ) (x : H) :
    E (CellF F_b lo hi) x ∈ closure (Submodule.span ℂ
      (⋃ lam ∈ F_b, LetterSet Φ T μ F_b α β lam (VelStrip lo hi)) : Set H) := by
  let A : F_b → Set E3 := fun lam => CellF F_b lo hi ∩ massF ⁻¹' {(lam : ℝ)}
  have hA : ∀ lam, MeasurableSet (A lam) := fun lam =>
    (measurableSet_cellF F_b lo hi).inter
      (continuous_massF.measurable (measurableSet_singleton _))
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro l l' hne
    refine Set.disjoint_left.2 fun k hk hk' => hne (Subtype.ext ?_)
    exact (hk.2 : massF k = l).symm.trans hk'.2
  have hU : (⋃ lam, A lam) = CellF F_b lo hi := by
    ext k
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨_, hk⟩ => hk.1, fun hk => ⟨⟨massF k, hk.1.2⟩, hk, rfl⟩⟩
  rw [← hU, ← P.sum_iUnion hA hd]
  change _ ∈ (Submodule.span ℂ
    (⋃ lam ∈ F_b, LetterSet Φ T μ F_b α β lam (VelStrip lo hi))).topologicalClosure
  refine Submodule.sum_mem _ fun lam _ => ?_
  have hlam0 : 0 < (lam : ℝ) := hα.trans (hFb lam lam.2).1
  have hsub : A lam ⊆ PatchF lam (VelStrip lo hi) := by
    rintro k ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have h5 : massF k = lam := h4
    refine ⟨h1, h5, velF_mem_strip hlam0 ?_⟩
    rw [← h5]; exact h3
  have h1 := mem_closure_letters S P hcomm huniv hα hFb hgap lam.2 (isOpen_velStrip lo hi)
    (E (A lam) x) (by
      rw [← P.mul _ _ (measurableSet_patchF hlam0 (isOpen_velStrip lo hi)) (hA lam),
        Set.inter_eq_right.2 hsub])
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_) h1
  exact Set.subset_biUnion_of_mem (u := fun l => LetterSet Φ T μ F_b α β l (VelStrip lo hi)) lam.2

omit [CompleteSpace H] in
/-- A common partition of the shell into cells of small spectral weight. -/
private lemma exists_cells (P : Spec E μ) {F_b : Finset ℝ} {m : ℝ} (hm : 0 < m)
    (hFm : ∀ lam ∈ F_b, m ≤ lam)
    (hcone : ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mk3 k k))} = 0)
    (hac : ∀ ψ, μ ψ {k | massF k ∉ (F_b : Set ℝ)} = 0 →
      ∀ N : Set (ℝ × ℝ), MeasurableSet N →
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 →
        E {k : E3 | (k.1, k.2.1) ∈ N} ψ = 0)
    {r : ℕ} (ψ : Fin r → H) (hψ : ∀ i, μ (ψ i) {k | massF k ∉ (F_b : Set ℝ)} = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (lo hi : Fin N → ℝ),
      (∀ a b, a ≠ b → hi a ≤ lo b ∨ hi b ≤ lo a) ∧
      (∀ i a, ‖E (CellF F_b (lo a) (hi a)) (ψ i)‖ ^ 2 ≤ δ) ∧
      ∀ i, ‖E (⋃ a, CellF F_b (lo a) (hi a))ᶜ (ψ i)‖ ^ 2 ≤ δ := by
  have hfin := P.fin
  let ρ : MeasureTheory.Measure E3 :=
    MeasureTheory.Measure.sum fun i => (μ (ψ i)).restrict (ShellF F_b)
  have hρ : ∀ A, MeasurableSet A → ρ A = ∑ i, μ (ψ i) (A ∩ ShellF F_b) := by
    intro A hA
    rw [MeasureTheory.Measure.sum_apply _ hA, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => MeasureTheory.Measure.restrict_apply hA
  have hρfin : MeasureTheory.IsFiniteMeasure ρ := ⟨by
    rw [hρ _ MeasurableSet.univ]
    exact ENNReal.sum_lt_top.2 fun i _ => MeasureTheory.measure_lt_top _ _⟩
  let ν : MeasureTheory.Measure ℝ := ρ.map fun k => k.1 / massF k
  have hνA : ∀ A, MeasurableSet A →
      ν A = ∑ i, μ (ψ i) ((fun k : E3 => k.1 / massF k) ⁻¹' A ∩ ShellF F_b) := by
    intro A hA
    rw [MeasureTheory.Measure.map_apply measurable_ratio hA, hρ _ (measurable_ratio hA)]
  have hνfin : MeasureTheory.IsFiniteMeasure ν :=
    MeasureTheory.Measure.isFiniteMeasure_map ρ _
  have hν0 : ∀ x, ν {x} = 0 := by
    intro x
    rw [hνA _ (measurableSet_singleton x)]
    refine Finset.sum_eq_zero fun i _ => ?_
    let N : Set (ℝ × ℝ) := ⋃ lam ∈ F_b, {p | p.1 = x * lam}
    have hN : MeasurableSet N := Finset.measurableSet_biUnion _ fun lam _ =>
      measurableSet_eq_fun measurable_fst measurable_const
    have hN0 : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 :=
      (MeasureTheory.measure_biUnion_null_iff F_b.countable_toSet).2 fun lam _ => volume_vertical _
    have hπ : Measurable fun k : E3 => (k.1, k.2.1) := by fun_prop
    refine MeasureTheory.measure_mono_null ?_
      ((P.eq_zero_iff (hπ hN) (ψ i)).1 (hac _ (hψ i) N hN hN0))
    rintro k ⟨hk1, -, hk2⟩
    have hm0 : massF k ≠ 0 := (hm.trans_le (hFm _ hk2)).ne'
    refine Set.mem_biUnion hk2 ?_
    change k.1 = x * massF k
    rw [← (hk1 : k.1 / massF k = x), div_mul_cancel₀ _ hm0]
  have hle : ∀ i A, MeasurableSet A →
      μ (ψ i) ((fun k : E3 => k.1 / massF k) ⁻¹' A ∩ ShellF F_b) ≤ ν A := by
    intro i A hA
    rw [hνA A hA]
    exact Finset.single_le_sum
      (f := fun i => μ (ψ i) ((fun k : E3 => k.1 / massF k) ⁻¹' A ∩ ShellF F_b))
      (fun _ _ => bot_le) (Finset.mem_univ i)
  have hshell : ∀ i, μ (ψ i) (ShellF F_b)ᶜ = 0 := by
    intro i
    refine MeasureTheory.measure_mono_null (t := {k | massF k ∉ (F_b : Set ℝ)} ∪
      {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mk3 k k))}) ?_
      (MeasureTheory.measure_union_null (hψ i) (hcone _))
    intro k hk
    by_cases h1 : massF k ∈ (F_b : Set ℝ)
    · right
      rintro (h2 | h2)
      · have h3 : massF k = 0 := by rw [h2]; simp [massF]
        rw [h3] at h1
        exact absurd (hFm 0 h1) (not_le.2 hm)
      · exact hk ⟨h2.1, h1⟩
    · exact Or.inl h1
  obtain ⟨N, lo, hi, h1, h2, h3⟩ := exists_small_partition ν hν0 (ENNReal.ofReal_pos.2 hδ)
  refine ⟨N, lo, hi, h1, fun i a => ?_, fun i => ?_⟩
  · rw [P.norm_sq (measurableSet_cellF _ _ _)]
    refine ENNReal.toReal_le_of_le_ofReal hδ.le ?_
    rw [CellF, Set.inter_comm]
    exact (hle i _ measurableSet_Ioo).trans (h2 a)
  · have hm1 : MeasurableSet (⋃ a, CellF F_b (lo a) (hi a))ᶜ :=
      (MeasurableSet.iUnion fun a => measurableSet_cellF _ _ _).compl
    rw [P.norm_sq hm1]
    refine ENNReal.toReal_le_of_le_ofReal hδ.le ?_
    have hm2 : MeasurableSet (⋃ a, Set.Ioo (lo a) (hi a))ᶜ :=
      (MeasurableSet.iUnion fun a => measurableSet_Ioo).compl
    refine (MeasureTheory.measure_mono (t := (ShellF F_b)ᶜ ∪
      ((fun k : E3 => k.1 / massF k) ⁻¹' (⋃ a, Set.Ioo (lo a) (hi a))ᶜ ∩ ShellF F_b)) ?_).trans ?_
    · intro k hk
      by_cases hs : k ∈ ShellF F_b
      · refine Or.inr ⟨fun h4 => hk ?_, hs⟩
        obtain ⟨a, ha⟩ := Set.mem_iUnion.1 h4
        exact Set.mem_iUnion.2 ⟨a, hs, ha⟩
      · exact Or.inl hs
    · refine (MeasureTheory.measure_union_le _ _).trans ?_
      rw [hshell, zero_add]
      exact (hle i _ hm2).trans h3

/-- Tensors of letter vectors with pairwise spacelike separated velocity boxes. -/
private def SepTensors (Φ : List (SchwartzMap E3 ℂ) → H)
    (T : E3 → SchwartzMap E3 ℂ → SchwartzMap E3 ℂ) (μ : H → MeasureTheory.Measure E3)
    (F_b : Finset ℝ) (α β : ℝ) {r : ℕ} {X : Type} (t : (Fin r → H) → X) : Set X :=
  {z | ∃ (U_l : Fin r → List (SchwartzMap E3 ℂ)) (lam_l : Fin r → ℝ) (fh_l : Fin r → E3 → ℂ)
    (c_l d_l lo_l hi_l : Fin r → E3),
    (∀ i, AdmF μ F_b α β (U_l i) (lam_l i) (fh_l i) (c_l i) (d_l i) (lo_l i) (hi_l i)) ∧
    (∀ i j, i ≠ j → ∀ w ∈ Set.Icc (lo_l i) (hi_l i), ∀ w' ∈ Set.Icc (lo_l j) (hi_l j),
      (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) ∧
    z = t fun i => ∫ x : E3, pktF (lam_l i) (fh_l i) 0 x • Φ ((U_l i).map (T x))}

/-- The product vector is a limit of combinations of separated letter tensors. -/
private lemma tensor_mem_closure (S : Sys Φ T U μ) (P : Spec E μ)
    (hcomm : ∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ))
    (huniv : ∀ ψ, E Set.univ ψ = ψ) {F_b : Finset ℝ} {α β m : ℝ}
    (hα : 0 < α) (hFb : ∀ lam ∈ F_b, α < lam ∧ lam < β) (hm : 0 < m)
    (hFm : ∀ lam ∈ F_b, m ≤ lam)
    (hgap : ∀ ψ, μ ψ {k | α < massF k ∧ massF k < β ∧ massF k ∉ (F_b : Set ℝ)} = 0)
    (hcone : ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mk3 k k))} = 0)
    (hac : ∀ ψ, μ ψ {k | massF k ∉ (F_b : Set ℝ)} = 0 →
      ∀ N : Set (ℝ × ℝ), MeasurableSet N →
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 →
        E {k : E3 | (k.1, k.2.1) ∈ N} ψ = 0)
    {r : ℕ} (ψ : Fin r → H) (hψ : ∀ i, μ (ψ i) {k | massF k ∉ (F_b : Set ℝ)} = 0)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (t : MultilinearMap ℂ (fun _ : Fin r => H) X)
    (ht : ∀ x y : Fin r → H, @inner ℂ X _ (t x) (t y) = ∏ i, @inner ℂ H _ (x i) (y i)) :
    t ψ ∈ (Submodule.span ℂ (SepTensors Φ T μ F_b α β t)).topologicalClosure := by
  classical
  set V := (Submodule.span ℂ (SepTensors Φ T μ F_b α β t)).topologicalClosure with hV
  have hVc : IsClosed (V : Set X) := Submodule.isClosed_topologicalClosure _
  have hnorm : ∀ x : Fin r → H, ‖t x‖ ^ 2 = ∏ i, ‖x i‖ ^ 2 := by
    intro x
    have h1 := ht x x
    simp only [inner_self_eq_norm_sq_to_K] at h1
    refine Complex.ofReal_injective ?_
    push_cast
    exact h1
  let C : ℝ := ∑ i : Fin r, (r : ℝ) * ∏ k ∈ Finset.univ.erase i, ‖ψ k‖ ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun k _ => sq_nonneg _)
  suffices key : ∀ δ : ℝ, 0 < δ → ∃ y ∈ V, ‖t ψ - y‖ ^ 2 ≤ δ * C by
    have h1 : t ψ ∈ closure (V : Set X) := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨y, hy, hle⟩ := key (ε ^ 2 / (C + 1)) (by positivity)
      refine ⟨y, hy, ?_⟩
      rw [dist_eq_norm]
      refine lt_of_pow_lt_pow_left₀ 2 hε.le (hle.trans_lt ?_)
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos hε]
    rwa [hVc.closure_eq] at h1
  intro δ hδ
  obtain ⟨N, lo, hi, hsep, hsmall, hrest⟩ := exists_cells P hm hFm hcone hac ψ hψ hδ
  let A : Option (Fin N) → Set E3 := fun o =>
    o.elim (⋃ a, CellF F_b (lo a) (hi a))ᶜ fun a => CellF F_b (lo a) (hi a)
  have hA : ∀ o, MeasurableSet (A o) := by
    rintro (_ | a)
    · exact (MeasurableSet.iUnion fun a => measurableSet_cellF _ _ _).compl
    · exact measurableSet_cellF _ _ _
  have hd : Pairwise (Function.onFun Disjoint A) := by
    rintro (_ | a) (_ | b) hab
    · exact absurd rfl hab
    · exact Set.disjoint_left.2 fun k hk hk' => hk (Set.mem_iUnion.2 ⟨b, hk'⟩)
    · exact Set.disjoint_left.2 fun k hk hk' => hk' (Set.mem_iUnion.2 ⟨a, hk⟩)
    · refine Set.disjoint_left.2 fun k hk hk' => ?_
      have h1 : k.1 / massF k ∈ Set.Ioo (lo a) (hi a) := hk.2
      have h2 : k.1 / massF k ∈ Set.Ioo (lo b) (hi b) := hk'.2
      rcases hsep a b (fun h => hab (congrArg some h)) with h | h
      · linarith [h1.2, h2.1]
      · linarith [h1.1, h2.2]
  have hU : (⋃ o, A o) = Set.univ := by
    refine Set.eq_univ_of_forall fun k => ?_
    by_cases hk : k ∈ ⋃ a, CellF F_b (lo a) (hi a)
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hk
      exact Set.mem_iUnion.2 ⟨some a, ha⟩
    · exact Set.mem_iUnion.2 ⟨none, hk⟩
  -- expansion
  let v : (Fin r → Option (Fin N)) → X := fun a => t fun i => E (A (a i)) (ψ i)
  have hexp : t ψ = ∑ a, v a := by
    have h1 : ψ = fun i => ∑ o, E (A o) (ψ i) := by
      funext i
      rw [P.sum_iUnion hA hd, hU, huniv]
    conv_lhs => rw [h1]
    exact t.map_sum fun i o => E (A o) (ψ i)
  have horth : ∀ a b, a ≠ b → @inner ℂ X _ (v a) (v b) = 0 := by
    intro a b hab
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
    rw [ht]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (P.orth (hA _) (hA _) (hd hi) _ _)
  refine ⟨∑ a, if GoodTuple a then v a else 0, Submodule.sum_mem _ fun a _ => ?_, ?_⟩
  · split_ifs with hg
    · obtain ⟨hinj, hne⟩ := hg
      have hb : ∀ i, ∃ b, a i = some b := fun i => Option.ne_none_iff_exists'.1 (hne i)
      choose b hb using hb
      have hbinj : ∀ i j, i ≠ j → b i ≠ b j := fun i j hij h =>
        hij (hinj (by rw [hb i, hb j, h]))
      refine multilinear_mem_closure t ht (fun i => ⋃ lam ∈ F_b,
        LetterSet Φ T μ F_b α β lam (VelStrip (lo (b i)) (hi (b i)))) V hVc ?_ _ ?_
      · intro y hy
        have hy' : ∀ i, ∃ lam ∈ F_b,
            y i ∈ LetterSet Φ T μ F_b α β lam (VelStrip (lo (b i)) (hi (b i))) := fun i => by
          simpa only [Set.mem_iUnion, exists_prop] using hy i
        choose lam _ U_l fh c d lo' hi' hadm hlo hhi hvel hyv using hy'
        refine Submodule.le_topologicalClosure _ (Submodule.subset_span
          ⟨U_l, lam, fh, c, d, lo', hi', hadm, ?_, congrArg t (funext hyv)⟩)
        intro i j hij w hw w' hw'
        have h1 : w.2.2 = 1 := le_antisymm (hw.2.2.2.trans_eq (hhi i)) ((hlo i).symm.trans_le hw.1.2.2)
        have h2 : w'.2.2 = 1 :=
          le_antisymm (hw'.2.2.2.trans_eq (hhi j)) ((hlo j).symm.trans_le hw'.1.2.2)
        have h3 := hvel i w hw
        have h4 := hvel j w' hw'
        have h5 : (w - w').2.2 = 0 := by
          change w.2.2 - w'.2.2 = 0
          rw [h1, h2, sub_self]
        rw [h5]
        by_contra hcon
        have h6 : (w - w').1 = 0 ∧ (w - w').2.1 = 0 := by
          constructor <;> nlinarith [sq_nonneg (w - w').1, sq_nonneg (w - w').2.1]
        have h7 : (w.1, w.2.1) = (w'.1, w'.2.1) :=
          Prod.ext (sub_eq_zero.1 h6.1) (sub_eq_zero.1 h6.2)
        rw [← h7] at h4
        exact velStrip_disjoint (hsep _ _ (hbinj i j hij)) h3 h4
      · intro i
        have h1 := cell_mem_closure S P hcomm huniv hα hFb hgap (lo (b i)) (hi (b i)) (ψ i)
        have h2 : A (a i) = CellF F_b (lo (b i)) (hi (b i)) := by rw [hb i]; rfl
        rw [h2]; exact h1
    · exact V.zero_mem
  · have h1 : t ψ - ∑ a, (if GoodTuple a then v a else 0) =
        ∑ a, if GoodTuple a then 0 else v a := by
      rw [hexp, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    rw [h1, norm_sq_sum_of_orth]
    · have h2 : ∀ a : Fin r → Option (Fin N), ‖if GoodTuple a then (0 : X) else v a‖ ^ 2 =
          if GoodTuple a then 0 else ∏ i, ‖E (A (a i)) (ψ i)‖ ^ 2 := by
        intro a
        split_ifs
        · simp
        · exact hnorm _
      simp only [h2]
      refine sum_bad_le (fun i o => ‖E (A o) (ψ i)‖ ^ 2) (fun i o => sq_nonneg _) ?_
        (fun i => ‖ψ i‖ ^ 2) (fun i => ?_)
      · rintro i (_ | a)
        · exact hrest i
        · exact hsmall i a
      · rw [P.sum_norm_sq hA hd, hU, huniv]
    · intro a b hab
      split_ifs
      · exact inner_zero_left _
      · exact inner_zero_left _
      · exact inner_zero_right _
      · exact horth a b hab

/-- **Statement 13b.** -/
private lemma separated_density (S : Sys Φ T U μ) (P : Spec E μ)
    (hcomm : ∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ))
    (huniv : ∀ ψ, E Set.univ ψ = ψ) {F_b : Finset ℝ} {α β m : ℝ}
    (hα : 0 < α) (hFb : ∀ lam ∈ F_b, α < lam ∧ lam < β) (hm : 0 < m)
    (hFm : ∀ lam ∈ F_b, m ≤ lam)
    (hgap : ∀ ψ, μ ψ {k | α < massF k ∧ massF k < β ∧ massF k ∉ (F_b : Set ℝ)} = 0)
    (hcone : ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mk3 k k))} = 0)
    (hac : ∀ ψ, μ ψ {k | massF k ∉ (F_b : Set ℝ)} = 0 →
      ∀ N : Set (ℝ × ℝ), MeasurableSet N →
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 →
        E {k : E3 | (k.1, k.2.1) ∈ N} ψ = 0)
    (r : ℕ) (ψ : Fin r → H) (hψ : ∀ i, μ (ψ i) {k | massF k ∉ (F_b : Set ℝ)} = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (coef : Fin M → ℂ) (U_l : Fin M → Fin r → List (SchwartzMap E3 ℂ))
      (lam_l : Fin M → Fin r → ℝ) (fh_l : Fin M → Fin r → E3 → ℂ)
      (c_l d_l lo_l hi_l : Fin M → Fin r → E3),
      (∀ γ i, AdmF μ F_b α β (U_l γ i) (lam_l γ i) (fh_l γ i)
        (c_l γ i) (d_l γ i) (lo_l γ i) (hi_l γ i)) ∧
      (∀ γ i j, i ≠ j → ∀ w ∈ Set.Icc (lo_l γ i) (hi_l γ i),
        ∀ w' ∈ Set.Icc (lo_l γ j) (hi_l γ j),
          (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) ∧
      let bvec : Fin M → Fin r → H := fun γ i =>
        ∫ x : E3, pktF (lam_l γ i) (fh_l γ i) 0 x • Φ ((U_l γ i).map (T x))
          ∂MeasureTheory.volume
      let normSq : ℝ :=
        ((∏ i : Fin r, @inner ℂ H _ (ψ i) (ψ i)) -
         (∑ γ : Fin M, coef γ * ∏ i : Fin r, @inner ℂ H _ (ψ i) (bvec γ i)) -
         (∑ γ : Fin M, star (coef γ) * ∏ i : Fin r, @inner ℂ H _ (bvec γ i) (ψ i)) +
         (∑ γ₁ : Fin M, ∑ γ₂ : Fin M,
           star (coef γ₁) * coef γ₂ * ∏ i : Fin r, @inner ℂ H _ (bvec γ₁ i) (bvec γ₂ i))).re
      normSq < ε ^ 2 := by
  obtain ⟨X, _, _, t, ht⟩ := exists_tensor_power H r
  have h1 := tensor_mem_closure S P hcomm huniv hα hFb hm hFm hgap hcone hac ψ hψ t ht
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.1 h1 ε hε
  obtain ⟨M, coef, g, hg⟩ := Submodule.mem_span_set'.1 hz
  have h2 := fun γ => (g γ).2
  choose U_l lam_l fh_l c_l d_l lo_l hi_l hadm hsep hval using h2
  refine ⟨M, coef, U_l, lam_l, fh_l, c_l, d_l, lo_l, hi_l, hadm, hsep, ?_⟩
  intro bvec normSq
  have h3 : z = ∑ γ, coef γ • t (bvec γ) := by
    rw [← hg]
    exact Finset.sum_congr rfl fun γ _ => congrArg (coef γ • ·) (hval γ)
  have h4 : normSq = ‖t ψ - z‖ ^ 2 := by
    have h5 : (@inner ℂ X _ (t ψ - z) (t ψ - z)).re = ‖t ψ - z‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← h5]
    change Complex.re _ = _
    congr 1
    simp only [← ht]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h3]
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, Complex.star_def,
      Finset.mul_sum]
    have h6 : (∑ γ₁ : Fin M, ∑ γ₂ : Fin M, (starRingEnd ℂ) (coef γ₁) * coef γ₂ *
        @inner ℂ X _ (t (bvec γ₁)) (t (bvec γ₂))) =
        ∑ γ₂ : Fin M, ∑ γ₁ : Fin M, coef γ₂ * ((starRingEnd ℂ) (coef γ₁) *
          @inner ℂ X _ (t (bvec γ₁)) (t (bvec γ₂))) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h6]
    ring
  rw [h4]
  rw [dist_eq_norm] at hdist
  exact pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero

end Separated

section TwoParticle

/-- Fourier uniqueness for the Minkowski pairing. -/
private lemma measure_ext_mk3 {ρ σ : MeasureTheory.Measure E3} [MeasureTheory.IsFiniteMeasure ρ]
    [MeasureTheory.IsFiniteMeasure σ]
    (h : ∀ a, ∫ k, ph (mk3 k a) ∂ρ = ∫ k, ph (mk3 k a) ∂σ) : ρ = σ := by
  refine MeasureTheory.Measure.ext_of_charFunDual (funext fun L => ?_)
  have h1 : ∀ k : E3, Complex.exp (((L k : ℝ) : ℂ) * Complex.I) =
      ph (mk3 k (-L (1, 0, 0), -L (0, 1, 0), L (0, 0, 1))) := by
    intro k
    have h2 : k = k.1 • ((1, 0, 0) : E3) + k.2.1 • ((0, 1, 0) : E3) + k.2.2 • ((0, 0, 1) : E3) := by
      ext <;> simp
    have h3 : L k = k.1 * L (1, 0, 0) + k.2.1 * L (0, 1, 0) + k.2.2 * L (0, 0, 1) := by
      conv_lhs => rw [h2]
      simp only [map_add, map_smul, smul_eq_mul]
    unfold ph mk3
    rw [h3, mul_comm]
    congr 3
    ring
  rw [MeasureTheory.charFunDual_apply, MeasureTheory.charFunDual_apply]
  simp only [h1]
  exact h _

/-- Fourier uniqueness in the plane. -/
private lemma measure_ext_plane {ρ σ : MeasureTheory.Measure (ℝ × ℝ)}
    [MeasureTheory.IsFiniteMeasure ρ] [MeasureTheory.IsFiniteMeasure σ]
    (h : ∀ x : ℝ × ℝ, ∫ p, ph (-(x.1 * p.1 + x.2 * p.2)) ∂ρ =
      ∫ p, ph (-(x.1 * p.1 + x.2 * p.2)) ∂σ) : ρ = σ := by
  refine MeasureTheory.Measure.ext_of_charFunDual (funext fun L => ?_)
  have h1 : ∀ p : ℝ × ℝ, Complex.exp (((L p : ℝ) : ℂ) * Complex.I) =
      ph (-(((-L (1, 0), -L (0, 1)) : ℝ × ℝ).1 * p.1 + ((-L (1, 0), -L (0, 1)) : ℝ × ℝ).2 * p.2)) := by
    intro p
    have h2 : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    have h3 : L p = p.1 * L (1, 0) + p.2 * L (0, 1) := by
      conv_lhs => rw [h2]
      simp only [map_add, map_smul, smul_eq_mul]
    unfold ph
    rw [h3, mul_comm]
    congr 3
    ring
  rw [MeasureTheory.charFunDual_apply, MeasureTheory.charFunDual_apply]
  simp only [h1]
  exact h (-L (1, 0), -L (0, 1))

/-- The future shell of mass `m`. -/
private def Shell1 (m : ℝ) : Set E3 := {k | 0 < k.2.2 ∧ massF k = m}

private lemma measurableSet_shell1 (m : ℝ) : MeasurableSet (Shell1 m) := by
  have h1 : MeasurableSet {k : E3 | 0 < k.2.2} := measurableSet_lt measurable_const (by fun_prop)
  exact h1.inter (measurableSet_eq_fun continuous_massF.measurable measurable_const)

private def spat (k : E3) : ℝ × ℝ := (k.1, k.2.1)

private lemma measurable_spat : Measurable spat := by unfold spat; fun_prop

private lemma shell_energy {m : ℝ} (hm : 0 < m) {k : E3} (hk : k ∈ Shell1 m) :
    k.2.2 = Real.sqrt (m ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) ∧
      k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) = m ^ 2 := by
  obtain ⟨h1, h2⟩ := hk
  have h3 : 0 < k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by
    apply Real.sqrt_pos.1
    change 0 < massF k
    rw [h2]; exact hm
  have h4 : massF k ^ 2 = k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := Real.sq_sqrt h3.le
  rw [h2] at h4
  refine ⟨?_, h4.symm⟩
  have h5 : m ^ 2 + k.1 ^ 2 + k.2.1 ^ 2 = k.2.2 ^ 2 := by rw [h4]; ring
  rw [h5, Real.sqrt_sq h1.le]

/-- Two momenta on the shell have total mass at least `2m`. -/
private lemma two_mul_le_massF_add {m : ℝ} (hm : 0 < m) {k l : E3} (hk : k ∈ Shell1 m)
    (hl : l ∈ Shell1 m) : 2 * m ≤ massF (k + l) := by
  have h1 := (two_particle_mass_support m hm).1 ⟨k.2.2, k.1, k.2.1⟩ ⟨l.2.2, l.1, l.2.1⟩
    ⟨hk.1, by
      have := (shell_energy hm hk).2
      unfold MinkowskiVec.normSq MinkowskiVec.dot; linarith⟩
    ⟨hl.1, by
      have := (shell_energy hm hl).2
      unfold MinkowskiVec.normSq MinkowskiVec.dot; linarith⟩
  refine h1.trans (le_of_eq ?_)
  unfold massF MinkowskiVec.normSq MinkowskiVec.dot MinkowskiVec.add
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  ring

/-- On the shell the total mass is the two-particle invariant mass of the spatial momenta. -/
private lemma massF_add_eq {m : ℝ} (hm : 0 < m) {k l : E3} (hk : k ∈ Shell1 m)
    (hl : l ∈ Shell1 m) : massF (k + l) = twoParticleInvMass m (spat k, spat l) := by
  have h1 := (shell_energy hm hk).1
  have h2 := (shell_energy hm hl).1
  unfold massF twoParticleInvMass MinkowskiVec.normSq MinkowskiVec.dot MinkowskiVec.add
    MinkowskiVec.onShell spat
  simp only
  rw [← h1, ← h2]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  ring

private lemma continuous_invMass (m : ℝ) : Continuous (twoParticleInvMass m) := by
  unfold twoParticleInvMass MinkowskiVec.onShell MinkowskiVec.add MinkowskiVec.normSq
    MinkowskiVec.dot
  fun_prop

section Pushforward

variable {ρ σ : MeasureTheory.Measure E3} [MeasureTheory.IsFiniteMeasure ρ]
  [MeasureTheory.IsFiniteMeasure σ]

omit [MeasureTheory.IsFiniteMeasure ρ] in
private lemma prod_off_shell{m : ℝ} (hρ : ρ (Shell1 m)ᶜ = 0) (hσ : σ (Shell1 m)ᶜ = 0) :
    (ρ.prod σ) (Shell1 m ×ˢ Shell1 m)ᶜ = 0 := by
  have h1 : (Shell1 m ×ˢ Shell1 m)ᶜ ⊆ (Shell1 m)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (Shell1 m)ᶜ := by
    rintro ⟨k, l⟩ hkl
    by_cases hk : k ∈ Shell1 m
    · exact Or.inr ⟨trivial, fun hl => hkl ⟨hk, hl⟩⟩
    · exact Or.inl ⟨hk, trivial⟩
  refine MeasureTheory.measure_mono_null h1 (MeasureTheory.measure_union_null ?_ ?_)
  · rw [MeasureTheory.Measure.prod_prod, hρ, zero_mul]
  · rw [MeasureTheory.Measure.prod_prod, hσ, mul_zero]

omit [MeasureTheory.IsFiniteMeasure ρ] in
/-- No mass below the two-particle threshold. -/
private lemma map_add_below {m : ℝ} (hm : 0 < m) (hρ : ρ (Shell1 m)ᶜ = 0)
    (hσ : σ (Shell1 m)ᶜ = 0) :
    ((ρ.prod σ).map fun p => p.1 + p.2) {k | massF k < 2 * m} = 0 := by
  have h1 : MeasurableSet {k : E3 | massF k < 2 * m} :=
    measurableSet_lt continuous_massF.measurable measurable_const
  rw [MeasureTheory.Measure.map_apply (by fun_prop) h1]
  refine MeasureTheory.measure_mono_null ?_ (prod_off_shell hρ hσ)
  rintro ⟨k, l⟩ hkl ⟨hk, hl⟩
  exact absurd (two_mul_le_massF_add hm hk hl) (not_le.2 hkl)

omit [MeasureTheory.IsFiniteMeasure ρ] in
/-- The mass distribution of the sum is absolutely continuous. -/
private lemma map_add_null {m : ℝ} (hm : 0 < m) (hρ : ρ (Shell1 m)ᶜ = 0)
    (hσ : σ (Shell1 m)ᶜ = 0)
    (hρa : ∀ N : Set (ℝ × ℝ), MeasurableSet N → MeasureTheory.volume N = 0 → ρ (spat ⁻¹' N) = 0)
    (hσa : ∀ N : Set (ℝ × ℝ), MeasurableSet N → MeasureTheory.volume N = 0 → σ (spat ⁻¹' N) = 0)
    {N : Set ℝ} (hN : MeasurableSet N) (hN0 : MeasureTheory.volume N = 0) :
    ((ρ.prod σ).map fun p => p.1 + p.2) (massF ⁻¹' N) = 0 := by
  have hac : ∀ τ : MeasureTheory.Measure E3,
      (∀ N : Set (ℝ × ℝ), MeasurableSet N → MeasureTheory.volume N = 0 → τ (spat ⁻¹' N) = 0) →
      (τ.map spat).AbsolutelyContinuous MeasureTheory.volume := fun τ hτ =>
    MeasureTheory.Measure.AbsolutelyContinuous.mk fun N hN hN0 => by
      rw [MeasureTheory.Measure.map_apply measurable_spat hN]; exact hτ N hN hN0
  have h1 := sec5_two_particle_mass_pushforward_ac m hm ((ρ.map spat).prod (σ.map spat))
    ((hac ρ hρa).prod (hac σ hσa)) hN0
  rw [MeasureTheory.Measure.map_apply (continuous_invMass m).measurable hN,
    MeasureTheory.Measure.map_prod_map _ _ measurable_spat measurable_spat,
    MeasureTheory.Measure.map_apply (measurable_spat.prodMap measurable_spat)
      ((continuous_invMass m).measurable hN)] at h1
  rw [MeasureTheory.Measure.map_apply (by fun_prop) (continuous_massF.measurable hN)]
  refine MeasureTheory.measure_mono_null ?_
    (MeasureTheory.measure_union_null h1 (prod_off_shell hρ hσ))
  rintro ⟨k, l⟩ hkl
  by_cases h2 : (k, l) ∈ Shell1 m ×ˢ Shell1 m
  · left
    change twoParticleInvMass m (spat k, spat l) ∈ N
    rw [← massF_add_eq hm h2.1 h2.2]
    exact hkl
  · exact Or.inr h2

end Pushforward

/-- The data of Statement 2P. -/
private structure Two {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℝ) (U : E3 → (H →L[ℂ] H)) (E : Set E3 → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure E3) (W2 : H → H → H) : Prop where
  spec : Spec E μ
  hrep : ∀ ψ a, @inner ℂ H _ ψ (U a ψ) = ∫ k, ph (mk3 k a) ∂(μ ψ)
  hcomm : ∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)
  hac : ∀ ψ, μ ψ (Shell1 m)ᶜ = 0 → ∀ N : Set (ℝ × ℝ), MeasurableSet N →
    MeasureTheory.volume N = 0 → E (spat ⁻¹' N) ψ = 0
  hinner : ∀ ψ₁ φ₁ ψ₂ φ₂, μ ψ₁ (Shell1 m)ᶜ = 0 → μ φ₁ (Shell1 m)ᶜ = 0 →
    μ ψ₂ (Shell1 m)ᶜ = 0 → μ φ₂ (Shell1 m)ᶜ = 0 →
    @inner ℂ H _ (W2 ψ₁ φ₁) (W2 ψ₂ φ₂) =
      @inner ℂ H _ ψ₁ ψ₂ * @inner ℂ H _ φ₁ φ₂ + @inner ℂ H _ ψ₁ φ₂ * @inner ℂ H _ φ₁ ψ₂
  hcov : ∀ ψ φ a, μ ψ (Shell1 m)ᶜ = 0 → μ φ (Shell1 m)ᶜ = 0 → U a (W2 ψ φ) = W2 (U a ψ) (U a φ)
  hadd_left : ∀ ψ₁ ψ₂ φ, μ ψ₁ (Shell1 m)ᶜ = 0 → μ ψ₂ (Shell1 m)ᶜ = 0 → μ φ (Shell1 m)ᶜ = 0 →
    W2 (ψ₁ + ψ₂) φ = W2 ψ₁ φ + W2 ψ₂ φ
  hadd_right : ∀ ψ φ₁ φ₂, μ ψ (Shell1 m)ᶜ = 0 → μ φ₁ (Shell1 m)ᶜ = 0 → μ φ₂ (Shell1 m)ᶜ = 0 →
    W2 ψ (φ₁ + φ₂) = W2 ψ φ₁ + W2 ψ φ₂

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {m : ℝ} {U : E3 → (H →L[ℂ] H)} {E : Set E3 → (H →L[ℂ] H)}
  {μ : H → MeasureTheory.Measure E3} {W2 : H → H → H}

private lemma Two.mem_iff (D : Two m U E μ W2) (ψ : H) :
    μ ψ (Shell1 m)ᶜ = 0 ↔ E (Shell1 m)ᶜ ψ = 0 :=
  (D.spec.eq_zero_iff (measurableSet_shell1 m).compl ψ).symm

private lemma Two.mem_zero (D : Two m U E μ W2) : μ 0 (Shell1 m)ᶜ = 0 := by
  rw [D.mem_iff, map_zero]

private lemma Two.mem_sum (D : Two m U E μ W2) {ι : Type} (s : Finset ι) (x : ι → H)
    (hx : ∀ i, μ (x i) (Shell1 m)ᶜ = 0) : μ (∑ i ∈ s, x i) (Shell1 m)ᶜ = 0 := by
  rw [D.mem_iff, map_sum]
  exact Finset.sum_eq_zero fun i _ => (D.mem_iff _).1 (hx i)

private lemma Two.mem_E (D : Two m U E μ W2) {ψ : H} (hψ : μ ψ (Shell1 m)ᶜ = 0) {A : Set E3}
    (hA : MeasurableSet A) : μ (E A ψ) (Shell1 m)ᶜ = 0 := by
  rw [D.spec.measure_eq hA (measurableSet_shell1 m).compl]
  exact MeasureTheory.measure_mono_null Set.inter_subset_left hψ

private lemma Two.mem_U (D : Two m U E μ W2) {ψ : H} (hψ : μ ψ (Shell1 m)ᶜ = 0) (a : E3) :
    μ (U a ψ) (Shell1 m)ᶜ = 0 := by
  rw [D.mem_iff, ← D.hcomm _ (measurableSet_shell1 m).compl, (D.mem_iff _).1 hψ, map_zero]

private lemma Two.norm_sq_le (D : Two m U E μ W2) {ψ φ : H} (hψ : μ ψ (Shell1 m)ᶜ = 0)
    (hφ : μ φ (Shell1 m)ᶜ = 0) : ‖W2 ψ φ‖ ^ 2 ≤ 2 * (‖ψ‖ ^ 2 * ‖φ‖ ^ 2) := by
  have h1 : ‖@inner ℂ H _ (W2 ψ φ) (W2 ψ φ)‖ = ‖W2 ψ φ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [← h1, D.hinner _ _ _ _ hψ hφ hψ hφ]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc ‖@inner ℂ H _ ψ ψ‖ * ‖@inner ℂ H _ φ φ‖ + ‖@inner ℂ H _ ψ φ‖ * ‖@inner ℂ H _ φ ψ‖
      ≤ (‖ψ‖ * ‖ψ‖) * (‖φ‖ * ‖φ‖) + (‖ψ‖ * ‖φ‖) * (‖φ‖ * ‖ψ‖) := by
        gcongr <;> exact norm_inner_le_norm _ _
    _ = 2 * (‖ψ‖ ^ 2 * ‖φ‖ ^ 2) := by ring

private lemma Two.zero_left (D : Two m U E μ W2) {φ : H} (hφ : μ φ (Shell1 m)ᶜ = 0) :
    W2 0 φ = 0 := by
  have h1 := D.norm_sq_le D.mem_zero hφ
  rw [norm_zero] at h1
  have h2 : ‖W2 0 φ‖ ^ 2 = 0 := le_antisymm (h1.trans_eq (by ring)) (sq_nonneg _)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

private lemma Two.zero_right (D : Two m U E μ W2) {ψ : H} (hψ : μ ψ (Shell1 m)ᶜ = 0) :
    W2 ψ 0 = 0 := by
  have h1 := D.norm_sq_le hψ D.mem_zero
  rw [norm_zero] at h1
  have h2 : ‖W2 ψ 0‖ ^ 2 = 0 := le_antisymm (h1.trans_eq (by ring)) (sq_nonneg _)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

private lemma Two.sum_sum (D : Two m U E μ W2) {ι : Type} [Fintype ι] (x y : ι → H)
    (hx : ∀ i, μ (x i) (Shell1 m)ᶜ = 0) (hy : ∀ i, μ (y i) (Shell1 m)ᶜ = 0) :
    W2 (∑ i, x i) (∑ j, y j) = ∑ i, ∑ j, W2 (x i) (y j) := by
  classical
  have h1 : ∀ (s : Finset ι) (z : H), μ z (Shell1 m)ᶜ = 0 →
      W2 (∑ i ∈ s, x i) z = ∑ i ∈ s, W2 (x i) z := by
    intro s z hz
    induction s using Finset.induction_on with
    | empty => simpa using D.zero_left hz
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        D.hadd_left _ _ _ (hx a) (D.mem_sum s x hx) hz, ih]
  have h2 : ∀ (s : Finset ι) (z : H), μ z (Shell1 m)ᶜ = 0 →
      W2 z (∑ i ∈ s, y i) = ∑ i ∈ s, W2 z (y i) := by
    intro s z hz
    induction s using Finset.induction_on with
    | empty => simpa using D.zero_right hz
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        D.hadd_right _ _ _ hz (hy a) (D.mem_sum s y hy), ih]
  rw [h1 _ _ (D.mem_sum _ y hy)]
  exact Finset.sum_congr rfl fun i _ => h2 _ _ (hx i)

/-- The translation at the origin is the projection onto the support of the spectral calculus. -/
private lemma Two.U_zero (D : Two m U E μ W2) (v : H) : U 0 v = E Set.univ v := by
  have h : (U 0 : H →ₗ[ℂ] H) - (E Set.univ : H →ₗ[ℂ] H) = 0 := by
    rw [← inner_map_self_eq_zero]
    intro w
    have := D.spec.fin w
    rw [← inner_conj_symm, map_eq_zero, LinearMap.sub_apply, inner_sub_right]
    change @inner ℂ H _ w (U 0 w) - @inner ℂ H _ w (E Set.univ w) = 0
    rw [← D.spec.rep _ MeasurableSet.univ, D.hrep]
    have h1 : ∀ k : E3, ph (mk3 k 0) = 1 := fun k => by simp [ph, mk3]
    simp only [h1]
    rw [MeasureTheory.integral_const]
    simp [MeasureTheory.Measure.real]
  exact sub_eq_zero.1 (LinearMap.congr_fun h v)

/-- Only the part of the constituents seen by the spectral calculus matters. -/
private lemma Two.measure_proj (D : Two m U E μ W2) {ψ φ : H} (hψ : μ ψ (Shell1 m)ᶜ = 0)
    (hφ : μ φ (Shell1 m)ᶜ = 0) :
    μ (W2 ψ φ) = μ (W2 (E Set.univ ψ) (E Set.univ φ)) := by
  refine D.spec.measure_congr ?_
  have h1 : E Set.univ (W2 ψ φ) = W2 (E Set.univ ψ) (E Set.univ φ) := by
    rw [← D.U_zero, D.hcov _ _ _ hψ hφ, D.U_zero, D.U_zero]
  rw [← h1, D.spec.idem MeasurableSet.univ]

/-- For constituents with disjoint momentum supports the spectral measure is the convolution. -/
private lemma Two.measure_disjoint (D : Two m U E μ W2) {ψ φ : H} (hψ : μ ψ (Shell1 m)ᶜ = 0)
    (hφ : μ φ (Shell1 m)ᶜ = 0) {A B : Set E3} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (hAψ : E A ψ = ψ) (hBφ : E B φ = φ) :
    μ (W2 ψ φ) = ((μ ψ).prod (μ φ)).map fun p => p.1 + p.2 := by
  have h1 := D.spec.fin ψ
  have h2 := D.spec.fin φ
  have h3 := D.spec.fin (W2 ψ φ)
  have hadd : Measurable fun p : E3 × E3 => p.1 + p.2 := by fun_prop
  have h4 : MeasureTheory.IsFiniteMeasure (((μ ψ).prod (μ φ)).map fun p : E3 × E3 => p.1 + p.2) :=
    MeasureTheory.Measure.isFiniteMeasure_map _ _
  refine measure_ext_mk3 fun a => ?_
  have h5 : @inner ℂ H _ ψ (U a φ) = 0 := by
    rw [← hAψ, ← hBφ, D.hcomm _ hB]
    exact D.spec.orth hA hB hAB _ _
  have hph : Continuous fun k : E3 => ph (mk3 k a) := by unfold mk3; fun_prop
  rw [← D.hrep, D.hcov _ _ _ hψ hφ, D.hinner _ _ _ _ hψ hφ (D.mem_U hψ a) (D.mem_U hφ a), h5,
    zero_mul, add_zero, D.hrep, D.hrep, ← MeasureTheory.integral_prod_mul,
    MeasureTheory.integral_map hadd.aemeasurable hph.aestronglyMeasurable]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  change ph (mk3 p.1 a) * ph (mk3 p.2 a) = ph (mk3 (p.1 + p.2) a)
  rw [← ph_add]
  congr 1
  unfold mk3
  simp only [Prod.fst_add, Prod.snd_add]
  ring

private lemma Two.spat_null (D : Two m U E μ W2) {ψ : H} (hψ : μ ψ (Shell1 m)ᶜ = 0)
    (N : Set (ℝ × ℝ)) (hN : MeasurableSet N) (hN0 : MeasureTheory.volume N = 0) :
    μ ψ (spat ⁻¹' N) = 0 :=
  (D.spec.eq_zero_iff (measurable_spat hN) ψ).1 (D.hac ψ hψ N hN hN0)

/-- A set which is null for all pairs with disjoint supports is null for all pairs. -/
private lemma Two.null_of_disjoint (D : Two m U E μ W2) {Z : Set E3} (hZ : MeasurableSet Z)
    (h : ∀ ψ φ, μ ψ (Shell1 m)ᶜ = 0 → μ φ (Shell1 m)ᶜ = 0 →
      ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → E A ψ = ψ → E B φ = φ →
        μ (W2 ψ φ) Z = 0)
    {ψ φ : H} (hψ : μ ψ (Shell1 m)ᶜ = 0) (hφ : μ φ (Shell1 m)ᶜ = 0)
    (huψ : E Set.univ ψ = ψ) (huφ : E Set.univ φ = φ) : μ (W2 ψ φ) Z = 0 := by
  have P := D.spec
  have hfin := P.fin ψ
  rw [← P.eq_zero_iff hZ, ← norm_eq_zero, ← sq_eq_zero_iff]
  suffices key : ∀ δ : ℝ, 0 < δ → ‖E Z (W2 ψ φ)‖ ^ 2 ≤ δ * (2 * ‖φ‖ ^ 2) by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (sq_nonneg _)
    refine (key (ε / (2 * ‖φ‖ ^ 2 + 1)) (by positivity)).trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  intro δ hδ
  have hfst : Measurable fun k : E3 => k.1 := by fun_prop
  let ν : MeasureTheory.Measure ℝ := (μ ψ).map fun k => k.1
  have hνfin : MeasureTheory.IsFiniteMeasure ν := MeasureTheory.Measure.isFiniteMeasure_map _ _
  have hν0 : ∀ x, ν {x} = 0 := by
    intro x
    rw [MeasureTheory.Measure.map_apply hfst (measurableSet_singleton x)]
    exact D.spat_null hψ {p | p.1 = x} (measurableSet_eq_fun measurable_fst measurable_const)
      (volume_vertical x)
  obtain ⟨N, lo, hi, hsep, hsmall, hrest⟩ :=
    exists_small_partition ν hν0 (ENNReal.ofReal_pos.2 hδ)
  let A : Option (Fin N) → Set E3 := fun o =>
    o.elim ((fun k : E3 => k.1) ⁻¹' (⋃ a, Set.Ioo (lo a) (hi a))ᶜ)
      fun a => (fun k : E3 => k.1) ⁻¹' Set.Ioo (lo a) (hi a)
  have hrm : MeasurableSet (⋃ a, Set.Ioo (lo a) (hi a))ᶜ :=
    (MeasurableSet.iUnion fun a => measurableSet_Ioo).compl
  have hA : ∀ o, MeasurableSet (A o) := by
    rintro (_ | a)
    · exact hfst hrm
    · exact hfst measurableSet_Ioo
  have hd : Pairwise (Function.onFun Disjoint A) := by
    rintro (_ | a) (_ | b) hab
    · exact absurd rfl hab
    · exact Set.disjoint_left.2 fun k hk hk' => hk (Set.mem_iUnion.2 ⟨b, hk'⟩)
    · exact Set.disjoint_left.2 fun k hk hk' => hk' (Set.mem_iUnion.2 ⟨a, hk⟩)
    · refine Set.disjoint_left.2 fun k hk hk' => ?_
      have h1 : k.1 ∈ Set.Ioo (lo a) (hi a) := hk
      have h2 : k.1 ∈ Set.Ioo (lo b) (hi b) := hk'
      rcases hsep a b (fun h => hab (congrArg some h)) with h | h
      · linarith [h1.2, h2.1]
      · linarith [h1.1, h2.2]
  have hU : (⋃ o, A o) = Set.univ := by
    refine Set.eq_univ_of_forall fun k => ?_
    by_cases hk : k.1 ∈ ⋃ a, Set.Ioo (lo a) (hi a)
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hk
      exact Set.mem_iUnion.2 ⟨some a, ha⟩
    · exact Set.mem_iUnion.2 ⟨none, hk⟩
  have hAδ : ∀ o, ‖E (A o) ψ‖ ^ 2 ≤ δ := by
    intro o
    rw [P.norm_sq (hA o)]
    refine ENNReal.toReal_le_of_le_ofReal hδ.le ?_
    rcases o with _ | a
    · exact (MeasureTheory.Measure.map_apply hfst hrm).symm.trans_le hrest
    · exact (MeasureTheory.Measure.map_apply hfst measurableSet_Ioo).symm.trans_le (hsmall a)
  have hmψ : ∀ o, μ (E (A o) ψ) (Shell1 m)ᶜ = 0 := fun o => D.mem_E hψ (hA o)
  have hmφ : ∀ o, μ (E (A o) φ) (Shell1 m)ᶜ = 0 := fun o => D.mem_E hφ (hA o)
  have h1 : E Z (W2 ψ φ) = E Z (∑ o, W2 (E (A o) ψ) (E (A o) φ)) := by
    have h2 : W2 ψ φ = ∑ o, ∑ o', W2 (E (A o) ψ) (E (A o') φ) := by
      rw [← D.sum_sum _ _ hmψ hmφ, P.sum_iUnion hA hd, P.sum_iUnion hA hd, hU, huψ, huφ]
    rw [h2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_single o (fun o' _ hne => ?_) (fun ho => absurd (Finset.mem_univ o) ho)
    exact P.eq_zero_of_null hZ (h _ _ (hmψ o) (hmφ o') (A o) (A o') (hA o) (hA o')
      (hd hne.symm) (P.idem (hA o) ψ) (P.idem (hA o') φ))
  rw [h1]
  calc ‖E Z (∑ o, W2 (E (A o) ψ) (E (A o) φ))‖ ^ 2
      ≤ ‖∑ o, W2 (E (A o) ψ) (E (A o) φ)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (P.norm_le hZ _) 2
    _ = ∑ o, ‖W2 (E (A o) ψ) (E (A o) φ)‖ ^ 2 := by
        refine norm_sq_sum_of_orth _ fun a b hab => ?_
        rw [D.hinner _ _ _ _ (hmψ a) (hmφ a) (hmψ b) (hmφ b),
          P.orth (hA a) (hA b) (hd hab) ψ ψ, P.orth (hA a) (hA b) (hd hab) ψ φ, zero_mul,
          zero_mul, add_zero]
    _ ≤ ∑ o, δ * (2 * ‖E (A o) φ‖ ^ 2) := by
        refine Finset.sum_le_sum fun o _ => (D.norm_sq_le (hmψ o) (hmφ o)).trans ?_
        have h3 := mul_le_mul_of_nonneg_right (hAδ o) (sq_nonneg ‖E (A o) φ‖)
        linarith
    _ = δ * (2 * ‖φ‖ ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, P.sum_norm_sq hA hd, hU, huφ]

/-- Threshold and absolute continuity for all pairs. -/
private lemma Two.null_sets (D : Two m U E μ W2) (hm : 0 < m) {ψ φ : H}
    (hψ : μ ψ (Shell1 m)ᶜ = 0) (hφ : μ φ (Shell1 m)ᶜ = 0) :
    μ (W2 ψ φ) {k | massF k < 2 * m} = 0 ∧
      ∀ N : Set ℝ, MeasurableSet N → MeasureTheory.volume N = 0 →
        μ (W2 ψ φ) (massF ⁻¹' N) = 0 := by
  have hfin := D.spec.fin
  have hu : ∀ v, E Set.univ (E Set.univ v) = E Set.univ v := D.spec.idem MeasurableSet.univ
  have hψ' := D.mem_E hψ MeasurableSet.univ
  have hφ' := D.mem_E hφ MeasurableSet.univ
  rw [D.measure_proj hψ hφ]
  refine ⟨?_, fun N hN hN0 => ?_⟩
  · refine D.null_of_disjoint (measurableSet_lt continuous_massF.measurable measurable_const)
      (fun x y hx hy A B hA hB hAB hAx hBy => ?_) hψ' hφ' (hu _) (hu _)
    rw [D.measure_disjoint hx hy hA hB hAB hAx hBy]
    exact map_add_below hm hx hy
  · refine D.null_of_disjoint (continuous_massF.measurable hN)
      (fun x y hx hy A B hA hB hAB hAx hBy => ?_) hψ' hφ' (hu _) (hu _)
    rw [D.measure_disjoint hx hy hA hB hAB hAx hBy]
    exact map_add_null hm hx hy (D.spat_null hx) (D.spat_null hy) hN hN0

/-- The spatial momentum of a flat vector is uniformly distributed on the square. -/
private lemma flat_marginal {ρ : MeasureTheory.Measure E3} [MeasureTheory.IsFiniteMeasure ρ]
    {a : ℝ}
    (h : ∀ x : ℝ × ℝ, ∫ k, ph (mk3 k (x.1, x.2, 0)) ∂ρ = ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
      ∫ p in (Set.Icc (-a) a ×ˢ Set.Icc (-a) a),
        Complex.exp (-Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ)) ∂MeasureTheory.volume) :
    ρ.map spat = ENNReal.ofReal (1 / (4 * a ^ 2)) •
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).restrict
        (Set.Icc (-a) a ×ˢ Set.Icc (-a) a) := by
  have h1 : MeasureTheory.IsFiniteMeasure (ρ.map spat) :=
    MeasureTheory.Measure.isFiniteMeasure_map _ _
  have h2 : MeasureTheory.IsFiniteMeasure
      ((MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).restrict
        (Set.Icc (-a) a ×ˢ Set.Icc (-a) a)) :=
    ⟨by
      rw [MeasureTheory.Measure.restrict_apply_univ]
      exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩
  have h3 : MeasureTheory.IsFiniteMeasure (ENNReal.ofReal (1 / (4 * a ^ 2)) •
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).restrict
        (Set.Icc (-a) a ×ˢ Set.Icc (-a) a)) :=
    MeasureTheory.Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine measure_ext_plane fun x => ?_
  have h4 : Continuous fun p : ℝ × ℝ => ph (-(x.1 * p.1 + x.2 * p.2)) := by fun_prop
  rw [MeasureTheory.integral_map measurable_spat.aemeasurable h4.aestronglyMeasurable,
    MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  have h5 : ∀ k : E3, ph (-(x.1 * (spat k).1 + x.2 * (spat k).2)) = ph (mk3 k (x.1, x.2, 0)) := by
    intro k
    congr 1
    unfold mk3 spat
    ring
  simp only [h5]
  rw [h x]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  change Complex.exp (-Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ)) = ph _
  unfold ph
  congr 1
  push_cast
  ring

/-- **Full support** of the two-particle mass distribution above threshold. -/
private lemma Two.exists_pos (D : Two m U E μ W2) (hm : 0 < m)
    (hflat : ∀ a : ℝ, 0 < a → ∃ ξ, μ ξ (Shell1 m)ᶜ = 0 ∧
      ∀ x : ℝ × ℝ, @inner ℂ H _ ξ (U (x.1, x.2, 0) ξ) =
        ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
          ∫ p in (Set.Icc (-a) a ×ˢ Set.Icc (-a) a),
            Complex.exp (-Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ)) ∂MeasureTheory.volume)
    {u v : ℝ} (hne : (Set.Ioo u v ∩ Set.Ici (2 * m)).Nonempty) :
    ∃ ψ φ, μ ψ (Shell1 m)ᶜ = 0 ∧ μ φ (Shell1 m)ᶜ = 0 ∧
      0 < μ (W2 ψ φ) (massF ⁻¹' Set.Ioo u v) := by
  have hfin := D.spec.fin
  obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := hne
  have hy3' : 2 * m ≤ y := hy3
  obtain ⟨p₁, p₂, hM, hne12⟩ := (two_particle_mass_support m hm).2 ((y + v) / 2) (by linarith)
  have hp : p₁ ≠ p₂ := hne12 (by linarith)
  -- open neighbourhoods
  have hopen : IsOpen (twoParticleInvMass m ⁻¹' Set.Ioo u v) :=
    isOpen_Ioo.preimage (continuous_invMass m)
  obtain ⟨V₁, V₂, hV₁, hV₂, hp₁, hp₂, hV⟩ := isOpen_prod_iff.1 hopen p₁ p₂ (by
    change twoParticleInvMass m (p₁, p₂) ∈ Set.Ioo u v
    rw [hM]; exact ⟨by linarith, by linarith⟩)
  obtain ⟨O₁, O₂, hO₁, hO₂, hp₁', hp₂', hdis⟩ := t2_separation hp
  let U₁ := V₁ ∩ O₁
  let U₂ := V₂ ∩ O₂
  have hU₁ : IsOpen U₁ := hV₁.inter hO₁
  have hU₂ : IsOpen U₂ := hV₂.inter hO₂
  have hU12 : Disjoint U₁ U₂ := hdis.mono Set.inter_subset_right Set.inter_subset_right
  -- the flat vector
  let a : ℝ := 1 + ‖p₁‖ + ‖p₂‖
  have ha : 0 < a := by positivity
  obtain ⟨ξ, hξ, hξflat⟩ := hflat a ha
  have hmarg := flat_marginal (ρ := μ ξ) (a := a) (fun x => by rw [← D.hrep]; exact hξflat x)
  have hpos : ∀ (O : Set (ℝ × ℝ)) (p : ℝ × ℝ), IsOpen O → p ∈ O → ‖p‖ < a →
      0 < μ ξ (spat ⁻¹' O) := by
    intro O p hO hpO hpa
    rw [← MeasureTheory.Measure.map_apply measurable_spat hO.measurableSet, hmarg,
      MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.restrict_apply hO.measurableSet,
      smul_eq_mul]
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' ?_
    have h1 : 0 < (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))
        (O ∩ Set.Ioo (-a) a ×ˢ Set.Ioo (-a) a) := by
      refine (hO.inter (isOpen_Ioo.prod isOpen_Ioo)).measure_pos _ ⟨p, hpO, ?_, ?_⟩
      · exact abs_lt.1 ((norm_fst_le p).trans_lt hpa)
      · exact abs_lt.1 ((norm_snd_le p).trans_lt hpa)
    exact (h1.trans_le (MeasureTheory.measure_mono (Set.inter_subset_inter_right _
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)))).ne'
  have hm₁ : MeasurableSet (spat ⁻¹' U₁) := measurable_spat hU₁.measurableSet
  have hm₂ : MeasurableSet (spat ⁻¹' U₂) := measurable_spat hU₂.measurableSet
  have hsh := measurableSet_shell1 m
  -- positive weight of the shell pieces
  have hpos' : ∀ (O : Set (ℝ × ℝ)) (p : ℝ × ℝ), IsOpen O → p ∈ O → ‖p‖ < a →
      0 < μ (E (spat ⁻¹' O) ξ) (Shell1 m ∩ spat ⁻¹' O) := by
    intro O p hO hpO hpa
    rw [D.spec.measure_eq (measurable_spat hO.measurableSet)
      (hsh.inter (measurable_spat hO.measurableSet)), Set.inter_assoc, Set.inter_self]
    have h1 : μ ξ (spat ⁻¹' O) ≤ μ ξ (Shell1 m ∩ spat ⁻¹' O) + μ ξ (Shell1 m)ᶜ := by
      refine (MeasureTheory.measure_mono ?_).trans (MeasureTheory.measure_union_le _ _)
      intro k hk
      by_cases hs : k ∈ Shell1 m
      · exact Or.inl ⟨hs, hk⟩
      · exact Or.inr hs
    rw [hξ, add_zero] at h1
    exact (hpos O p hO hpO hpa).trans_le h1
  refine ⟨E (spat ⁻¹' U₁) ξ, E (spat ⁻¹' U₂) ξ, D.mem_E hξ hm₁, D.mem_E hξ hm₂, ?_⟩
  rw [D.measure_disjoint (D.mem_E hξ hm₁) (D.mem_E hξ hm₂) hm₁ hm₂ (hU12.preimage spat)
    (D.spec.idem hm₁ ξ) (D.spec.idem hm₂ ξ),
    MeasureTheory.Measure.map_apply (by fun_prop) (continuous_massF.measurable measurableSet_Ioo)]
  have h1 : (Shell1 m ∩ spat ⁻¹' U₁) ×ˢ (Shell1 m ∩ spat ⁻¹' U₂) ⊆
      (fun p : E3 × E3 => p.1 + p.2) ⁻¹' (massF ⁻¹' Set.Ioo u v) := by
    rintro ⟨k, l⟩ ⟨⟨hk1, hk2⟩, ⟨hl1, hl2⟩⟩
    change massF (k + l) ∈ Set.Ioo u v
    rw [massF_add_eq hm hk1 hl1]
    exact hV ⟨hk2.1, hl2.1⟩
  refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono h1)
  rw [MeasureTheory.Measure.prod_prod]
  refine ENNReal.mul_pos (hpos' U₁ p₁ hU₁ ⟨hp₁, hp₁'⟩ ?_).ne' (hpos' U₂ p₂ hU₂ ⟨hp₂, hp₂'⟩ ?_).ne'
  · have := norm_nonneg p₂; simp only [a]; linarith
  · have := norm_nonneg p₁; simp only [a]; linarith

end TwoParticle

public section

/-- **Section 5.2 (Scale decay `R_k² / S_k → 0` from Theorem F premises (3)–(4)).**
From `A(l) / A(L) ≤ C_A (L / l)^{p₊}` with `p₊ < 3 / 2`, `c_s l³ √(A l) ≤ s_scale l`,
`c_S s_scale (R_k) ≤ S_k`, and `R_k → ∞`, proves `((R_k : ℝ) ^ 2) / S_k → 0`. -/
theorem sec5_scale_R_sq_div_S_tendsto_zero_proof
    (R : ℕ → ℕ) (S_norm s_scale A : ℕ → ℝ)
    (hR_top : Filter.Tendsto (fun k => (R k : ℝ)) Filter.atTop Filter.atTop)
    (hR_ge1 : ∀ k, 1 ≤ R k)
    (hA_pos : ∀ l, 1 ≤ l → 0 < A l)
    (hp : ∃ (C_A p_plus : ℝ), 0 < C_A ∧ 0 < p_plus ∧ p_plus < 3 / 2 ∧
      ∀ l L : ℕ, 1 ≤ l → l ≤ L → A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus)
    (hs : ∃ c_s : ℝ, 0 < c_s ∧ ∀ l : ℕ, 1 ≤ l →
      c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ s_scale l)
    (hS : ∃ (c_S : ℝ) (k₀ : ℕ), 0 < c_S ∧ ∀ k ≥ k₀, c_S * s_scale (R k) ≤ S_norm k) :
    Filter.Tendsto (fun k => ((R k : ℝ) ^ 2) / S_norm k) Filter.atTop (nhds 0) := by
  obtain ⟨C_A, pp, hCA, hpp0, hpp1, hA⟩ := hp
  obtain ⟨c_s, hcs, hs⟩ := hs
  obtain ⟨c_S, k₀, hcS, hS⟩ := hS
  have hA1 : 0 < A 1 := hA_pos 1 le_rfl
  set c₀ : ℝ := c_S * (c_s * Real.sqrt (A 1 / C_A)) with hc₀
  have hc₀_pos : 0 < c₀ := by positivity
  have hlim : Filter.Tendsto (fun k => c₀⁻¹ * (R k : ℝ) ^ (-(1 - pp / 2))) Filter.atTop
      (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop (y := 1 - pp / 2) (by linarith)).comp hR_top
    simpa using h1.const_mul c₀⁻¹
  have hkey : ∀ k ≥ k₀, 0 < S_norm k ∧
      ((R k : ℝ) ^ 2) / S_norm k ≤ c₀⁻¹ * (R k : ℝ) ^ (-(1 - pp / 2)) := by
    intro k hk
    have hx : (0 : ℝ) < R k := by exact_mod_cast hR_ge1 k
    have hAk : 0 < A (R k) := hA_pos _ (hR_ge1 k)
    have h1 := hA 1 (R k) le_rfl (hR_ge1 k)
    rw [Nat.cast_one, div_one, div_le_iff₀ hAk] at h1
    have hpow : 0 < (R k : ℝ) ^ pp := Real.rpow_pos_of_pos hx _
    have h2 : A 1 / C_A * (R k : ℝ) ^ (-pp) ≤ A (R k) := by
      rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
      linarith
    have h3 : Real.sqrt (A 1 / C_A) * (R k : ℝ) ^ (-(pp / 2)) ≤ Real.sqrt (A (R k)) := by
      have h4 : (R k : ℝ) ^ (-(pp / 2)) = Real.sqrt ((R k : ℝ) ^ (-pp)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; congr 1; ring
      rw [h4, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt h2
    have h5 : c₀ * ((R k : ℝ) ^ 3 * (R k : ℝ) ^ (-(pp / 2))) ≤ S_norm k := by
      calc c₀ * ((R k : ℝ) ^ 3 * (R k : ℝ) ^ (-(pp / 2)))
          = c_S * (c_s * (R k : ℝ) ^ 3 *
              (Real.sqrt (A 1 / C_A) * (R k : ℝ) ^ (-(pp / 2)))) := by rw [hc₀]; ring
        _ ≤ c_S * (c_s * (R k : ℝ) ^ 3 * Real.sqrt (A (R k))) := by gcongr
        _ ≤ c_S * s_scale (R k) := by gcongr; exact hs _ (hR_ge1 k)
        _ ≤ S_norm k := hS k hk
    have h6 : 0 < c₀ * ((R k : ℝ) ^ 3 * (R k : ℝ) ^ (-(pp / 2))) := by positivity
    refine ⟨h6.trans_le h5, ?_⟩
    calc ((R k : ℝ) ^ 2) / S_norm k
        ≤ (R k : ℝ) ^ 2 / (c₀ * ((R k : ℝ) ^ 3 * (R k : ℝ) ^ (-(pp / 2)))) := by gcongr
      _ = c₀⁻¹ * (R k : ℝ) ^ (-(1 - pp / 2)) := by
          have h7 : (R k : ℝ) ^ (-(1 - pp / 2)) = ((R k : ℝ) * (R k : ℝ) ^ (-(pp / 2)))⁻¹ := by
            rw [Real.rpow_neg hx.le, Real.rpow_neg hx.le, Real.rpow_sub hx, Real.rpow_one]
            field_simp
          rw [h7]
          field_simp
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
    exact div_nonneg (sq_nonneg _) (hkey k hk).1.le
  · filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
    exact (hkey k hk).2

/-- **Section 5.4 (Fock-space packaging lemma).**
Given any complex Hilbert space `F` (model of the symmetric Fock space over `K₁`) with multilinear
generating families `e : ∀ r : ℕ, (Fin r → K₁) → F` whose span is dense in `F` and whose inner
products equal the bosonic permanent pairing `∑ σ : Equiv.Perm (Fin r), ∏ i, ⟪ψ i, φ (σ i)⟫`
(and `0` for `r ≠ s`), and any maps `W : ∀ r : ℕ, (Fin r → K₁) → H` with the exact same inner
products, constructs a unique linear isometry `Iso : F →ₗᵢ[ℂ] H` sending `e r ψ ↦ W r ψ` for all
`r, ψ`, and proves it intertwines any pair of unitary maps acting compatibly on `e` and `W`. -/
theorem sec5_fock_isometry_packaging_proof
    {K₁ F H : Type}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : ∀ r : ℕ, (Fin r → K₁) → F)
    (W : ∀ r : ℕ, (Fin r → K₁) → H)
    (he_dense : closure (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : Fin r → K₁), v = e r ψ} : Set F) = Set.univ)
    (he_inner : ∀ (r s : ℕ) (ψ : Fin r → K₁) (φ : Fin s → K₁),
      @inner ℂ F _ (e r ψ) (e s φ) =
        if h : r = s then
          ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ K₁ _ (ψ i) (φ (h ▸ σ i))
        else 0)
    (hW_inner : ∀ (r s : ℕ) (ψ : Fin r → K₁) (φ : Fin s → K₁),
      @inner ℂ H _ (W r ψ) (W s φ) =
        if h : r = s then
          ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ K₁ _ (ψ i) (φ (h ▸ σ i))
        else 0) :
    ∃! Iso : F →ₗᵢ[ℂ] H,
      (∀ (r : ℕ) (ψ : Fin r → K₁), Iso (e r ψ) = W r ψ) ∧
      (∀ (U_F : F →L[ℂ] F) (U_H : H →L[ℂ] H) (u_1 : K₁ → K₁),
        (∀ (r : ℕ) (ψ : Fin r → K₁), U_F (e r ψ) = e r (fun i => u_1 (ψ i))) →
        (∀ (r : ℕ) (ψ : Fin r → K₁), U_H (W r ψ) = W r (fun i => u_1 (ψ i))) →
        ∀ v : F, U_H (Iso v) = Iso (U_F v)) := by
  have hdense : Dense (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : Fin r → K₁), v = e r ψ} : Set F) :=
    dense_iff_closure_eq.2 he_dense
  have hrange : Set.range (fun p : Σ r : ℕ, Fin r → K₁ => e p.1 p.2) =
      {v : F | ∃ (r : ℕ) (ψ : Fin r → K₁), v = e r ψ} := by
    ext v
    constructor
    · rintro ⟨⟨r, ψ⟩, rfl⟩; exact ⟨r, ψ, rfl⟩
    · rintro ⟨r, ψ, rfl⟩; exact ⟨⟨r, ψ⟩, rfl⟩
  obtain ⟨Iso, hIso⟩ := exists_isometry_of_gram (fun p : Σ r : ℕ, Fin r → K₁ => e p.1 p.2)
    (fun p : Σ r : ℕ, Fin r → K₁ => W p.1 p.2) (by rw [hrange]; exact he_dense)
    (fun p q => (he_inner _ _ _ _).trans (hW_inner _ _ _ _).symm)
  have hIso' : ∀ (r : ℕ) (ψ : Fin r → K₁), Iso (e r ψ) = W r ψ := fun r ψ => hIso ⟨r, ψ⟩
  refine ⟨Iso, ⟨hIso', fun U_F U_H u_1 hF hH v => ?_⟩, fun J hJ => ?_⟩
  · have h1 : U_H ∘L Iso.toContinuousLinearMap = Iso.toContinuousLinearMap ∘L U_F := by
      refine ContinuousLinearMap.ext_on hdense ?_
      rintro _ ⟨r, ψ, rfl⟩
      change U_H (Iso (e r ψ)) = Iso (U_F (e r ψ))
      rw [hIso', hH, hF, hIso']
    exact congrArg (fun L : F →L[ℂ] H => L v) h1
  · have h1 : J.toContinuousLinearMap = Iso.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext_on hdense ?_
      rintro _ ⟨r, ψ, rfl⟩
      change J (e r ψ) = Iso (e r ψ)
      rw [hIso', hJ.1]
    ext v
    exact congrArg (fun L : F →L[ℂ] H => L v) h1

/-- **Section 5.4, Statements 13a & 13b (Local cyclicity of isolated-shell letters and density
of pairwise separated letter tensors).**
In the reconstructed theory (`Φ, T, hlin, hbound, hdense, U, E, μ`) with finite isolated mass
spectrum `F_b ⊆ [m, b]` (`b < 2m`) and atomless velocity distributions (from Step 8'a):
1. **(13a — Local cyclicity):** For any `λ ∈ F_b` and open velocity set `O ⊆ ℝ × ℝ`, the one-particle
 letter vectors `b(ℓ) = ∫ pkt λ fh 0 x • Φ (U.map (T x)) dx` for admissible letters `ℓ` of mass
 `λ` with velocity box contained in `O × {1}` span a dense subspace of
 `range (E {k | mass k = λ ∧ (k.1 / ω_λ, k.2.1 / ω_λ) ∈ O})`.
2. **(13b — Coincident velocities do not matter):** For any `r : ℕ`, any `ψ : Fin r → H` supported
 on `mass ∈ F_b`, and any `ε > 0`, there exist finitely many `r`-tuples of pairwise velocity-separated
 admissible letters and coefficients `c : Fin M → ℂ` approximating `ψ_1 ⊗ ... ⊗ ψ_r` within `ε`
 in the tensor-product inner product `⟨⊗ u_i, ⊗ v_i⟩ = ∏ i, ⟪u_i, v_i⟫`. -/
theorem sec5_step13ab_local_cyclicity_and_separated_letter_density_proof
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m b : ℝ) (hm : 0 < m) (hmb : m ≤ b) (hb2m : b < 2 * m)
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (T : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (hlin : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b_c : ℂ)
      (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      Φ (P ++ (a • f + b_c • g) :: Q) = a • Φ (P ++ f :: Q) + b_c • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hdense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ)
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (hU_iso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖)
    (hU_zero : U (0, 0, 0) = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ a b_v ψ, U (a + b_v) ψ = U a (U b_v ψ))
    (hU_cont : ∀ ψ, Continuous (fun a => U a ψ))
    (hU_Φ : ∀ a L, U a (Φ L) = Φ (L.map (T a)))
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
    (F_b : Finset ℝ) (hFb : ∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) :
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
    let IsAdmissibleLetter : ℝ → ℝ → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → ℝ →
        ((ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop :=
      fun α β U_l lam fh c d lo hi =>
        (∀ f ∈ U_l, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) ∧
        lam ∈ F_b ∧
        ContDiff ℝ (⊤ : ℕ∞) fh ∧
        tsupport fh ⊆
          {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
            c.2.2 < k.2.2 ∧ k.2.2 < d.2.2} ∧
        (∀ k ∈ Set.Icc c d, 0 < k.2.2 ∧ α ^ 2 < mink k k ∧ mink k k < β ^ 2) ∧
        (∀ ψ, μ ψ {k | k ∈ Set.Icc c d ∧ mass k ≠ lam} = 0) ∧
        (∀ k ∈ Set.Icc c d, ((velOf lam k).1, (velOf lam k).2, (1 : ℝ)) ∈ Set.Icc lo hi)
    -- Spectral measure E & μ + Step 8'a atomless spatial momentum + Step 7' forward cone
    (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal) →
    (∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ)) →
    (∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ∀ ψ₁ ψ₂, @inner ℂ H _ (E A ψ₁) (E B ψ₂) = 0) →
    (∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)) →
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ ψ)) →
    (∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink k k))} = 0) →
    (∀ ψ, μ ψ {k | mass k ∉ (F_b : Set ℝ)} = 0 →
      ∀ N : Set (ℝ × ℝ), MeasurableSet N →
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 →
        E {k : ℝ × ℝ × ℝ | (k.1, k.2.1) ∈ N} ψ = 0) →
    -- Mass interval parameters (α, β) with 0 < α < m, b < β, β - α < m
    ∀ (α β : ℝ), 0 < α → α < m → b < β → β - α < m →
    (∀ ψ, μ ψ {k | α < mass k ∧ mass k < β ∧ mass k ∉ (F_b : Set ℝ)} = 0) →
    -- Conclusion 1 (13a: local cyclicity)
    (∀ (lam : ℝ), lam ∈ F_b → ∀ (O : Set (ℝ × ℝ)), IsOpen O →
      let PatchSet : Set (ℝ × ℝ × ℝ) :=
        {k | 0 < k.2.2 ∧ mass k = lam ∧ velOf lam k ∈ O}
      let LetterVecs : Set H :=
        {v | ∃ (U_l : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (fh : (ℝ × ℝ × ℝ) → ℂ)
          (c d lo hi : ℝ × ℝ × ℝ),
          IsAdmissibleLetter α β U_l lam fh c d lo hi ∧
          (∀ w ∈ Set.Icc lo hi, (w.1, w.2.1) ∈ O) ∧
          v = ∫ x : ℝ × ℝ × ℝ, pkt lam fh 0 x • Φ (U_l.map (T x)) ∂MeasureTheory.volume}
      ∀ η : H, E PatchSet η = η →
        (∀ v ∈ LetterVecs, @inner ℂ H _ v η = 0) → η = 0) ∧
    -- Conclusion 2 (13b: coincident velocities do not matter)
    (∀ (r : ℕ) (ψ : Fin r → H),
      (∀ i, μ (ψ i) {k | mass k ∉ (F_b : Set ℝ)} = 0) →
      ∀ ε : ℝ, 0 < ε →
        ∃ (M : ℕ) (coef : Fin M → ℂ)
          (U_l : Fin M → Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ))
          (lam_l : Fin M → Fin r → ℝ)
          (fh_l : Fin M → Fin r → (ℝ × ℝ × ℝ) → ℂ)
          (c_l d_l lo_l hi_l : Fin M → Fin r → ℝ × ℝ × ℝ),
          (∀ γ i, IsAdmissibleLetter α β (U_l γ i) (lam_l γ i) (fh_l γ i)
            (c_l γ i) (d_l γ i) (lo_l γ i) (hi_l γ i)) ∧
          (∀ γ i j, i ≠ j →
            ∀ w ∈ Set.Icc (lo_l γ i) (hi_l γ i),
            ∀ w' ∈ Set.Icc (lo_l γ j) (hi_l γ j),
              (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) ∧
          let bvec : Fin M → Fin r → H := fun γ i =>
            ∫ x : ℝ × ℝ × ℝ, pkt (lam_l γ i) (fh_l γ i) 0 x • Φ ((U_l γ i).map (T x))
              ∂MeasureTheory.volume
          let normSq : ℝ :=
            ((∏ i : Fin r, @inner ℂ H _ (ψ i) (ψ i)) -
             (∑ γ : Fin M, coef γ * ∏ i : Fin r, @inner ℂ H _ (ψ i) (bvec γ i)) -
             (∑ γ : Fin M, star (coef γ) * ∏ i : Fin r, @inner ℂ H _ (bvec γ i) (ψ i)) +
             (∑ γ₁ : Fin M, ∑ γ₂ : Fin M,
               star (coef γ₁) * coef γ₂ * ∏ i : Fin r, @inner ℂ H _ (bvec γ₁ i) (bvec γ₂ i))).re
          normSq < ε ^ 2) := by
  intro mink mass velOf h_rel pkt IsAdmissibleLetter hrep hnorm hmul horth hcomm hUrep hcone hac
    α β hα hαm hbβ hβα hgap
  have P : Spec E μ := ⟨inferInstance, hrep, hmul⟩
  have S : Sys Φ T U μ :=
    { hT := hT, hlin := hlin, hbound := hbound, hdense := hdense, hU_iso := hU_iso,
      hU_add := hU_add, hU_cont := hU_cont, hU_Φ := hU_Φ, hfin := inferInstance, hrep := hUrep }
  have huniv : ∀ v, E Set.univ v = v := by
    have h : (E Set.univ : H →ₗ[ℂ] H) - LinearMap.id = 0 := by
      rw [← inner_map_self_eq_zero]
      intro w
      rw [← inner_conj_symm, map_eq_zero, LinearMap.sub_apply, inner_sub_right]
      change @inner ℂ H _ w (E Set.univ w) - @inner ℂ H _ w w = 0
      have h1 : @inner ℂ H _ w (U 0 w) = @inner ℂ H _ w w :=
        congrArg (fun L : H →L[ℂ] H => @inner ℂ H _ w (L w)) hU_zero
      have h2 : ∀ k : E3, ph (mk3 k 0) = 1 := fun k => by simp [ph, mk3]
      rw [← P.rep _ MeasurableSet.univ, ← h1, S.hrep]
      simp only [h2]
      rw [MeasureTheory.integral_const]
      simp [MeasureTheory.Measure.real]
    exact fun v => sub_eq_zero.1 (LinearMap.congr_fun h v)
  have hFb' : ∀ lam ∈ F_b, α < lam ∧ lam < β := fun lam hlam =>
    ⟨hαm.trans_le (hFb lam hlam).1, (hFb lam hlam).2.trans_lt hbβ⟩
  refine ⟨?_, ?_⟩
  · intro lam hlam O hO PatchSet LetterVecs η hη h
    refine local_cyclicity S P hα hFb' hgap hlam hO η hη ?_
    intro U_l fh c d lo hi hadm _ _ hv
    rw [← inner_conj_symm]
    exact (congrArg (starRingEnd ℂ) (h _ ⟨U_l, fh, c, d, lo, hi, hadm, hv, rfl⟩)).trans
      (map_zero _)
  · intro r ψ hψ ε hε
    exact separated_density S P hcomm huniv hα hFb' hm (fun lam hlam => (hFb lam hlam).1) hgap
      hcone hac r ψ hψ ε hε

/-- **Section 5.4, Statement 2P (Two-particle continuum on `[2m, ∞)` from Statement SC + Step 8'a).**
Given the scattering maps `W2 : H → H → H` on `K_m = range (E {mass = m})` (symmetric bosonic
pairing `⟪W2 ψ₁ φ₁, W2 ψ₂ φ₂⟫ = ⟪ψ₁, ψ₂⟫⟪φ₁, φ₂⟫ + ⟪ψ₁, φ₂⟫⟪φ₁, ψ₂⟫` and translation covariance
`U a (W2 ψ φ) = W2 (U a ψ) (U a φ)`), together with Step 8'a (atomless spatial momentum) and
Step 8'b (flat vectors on arbitrarily large squares `[-a, a]²` of mass `m`):
1. For every `ψ, φ ∈ K_m`, the spectral measure `μ (W2 ψ φ)` is supported on `{mass ≥ 2m}`, and
 its mass pushforward `Measure.map mass (μ (W2 ψ φ))` is absolutely continuous with respect to
 Lebesgue measure on `ℝ` (hence atomless);
2. For every open interval `Set.Ioo u v` meeting `Set.Ici (2 * m)`, there exist `ψ, φ ∈ K_m` with
 `0 < μ (W2 ψ φ) {k | mass k ∈ Set.Ioo u v}`. -/
theorem sec5_step2P_two_particle_continuum_from_SC_proof
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℝ) (hm : 0 < m)
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
    (W2 : H → H → H) :
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
      k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let K_m : Set H := {ψ | μ ψ {k | ¬ (0 < k.2.2 ∧ mass k = m)} = 0}
    -- Spectral measure + Step 8'a + Step 8'b on mass m + SC clauses 1 & 3 for W2
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) →
    (∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ)) →
    (∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ∀ ψ₁ ψ₂, @inner ℂ H _ (E A ψ₁) (E B ψ₂) = 0) →
    (∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)) →
    (∀ ψ ∈ K_m, ∀ N : Set (ℝ × ℝ), MeasurableSet N →
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 →
      E {k : ℝ × ℝ × ℝ | (k.1, k.2.1) ∈ N} ψ = 0) →
    (∀ a : ℝ, 0 < a → ∃ ξ ∈ K_m,
      μ ξ {k | a < |k.1| ∨ a < |k.2.1|} = 0 ∧
      ∀ x : ℝ × ℝ, @inner ℂ H _ ξ (U (x.1, x.2, 0) ξ) =
        ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
          ∫ p in (Set.Icc (-a) a ×ˢ Set.Icc (-a) a),
            Complex.exp (-Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ))
              ∂MeasureTheory.volume) →
    (∀ ψ₁ φ₁ ψ₂ φ₂, ψ₁ ∈ K_m → φ₁ ∈ K_m → ψ₂ ∈ K_m → φ₂ ∈ K_m →
      @inner ℂ H _ (W2 ψ₁ φ₁) (W2 ψ₂ φ₂) =
        @inner ℂ H _ ψ₁ ψ₂ * @inner ℂ H _ φ₁ φ₂ +
        @inner ℂ H _ ψ₁ φ₂ * @inner ℂ H _ φ₁ ψ₂) →
    (∀ ψ φ a, ψ ∈ K_m → φ ∈ K_m → U a (W2 ψ φ) = W2 (U a ψ) (U a φ)) →
    (∀ ψ₁ ψ₂ φ, ψ₁ ∈ K_m → ψ₂ ∈ K_m → φ ∈ K_m → W2 (ψ₁ + ψ₂) φ = W2 ψ₁ φ + W2 ψ₂ φ) →
    (∀ ψ φ₁ φ₂, ψ ∈ K_m → φ₁ ∈ K_m → φ₂ ∈ K_m → W2 ψ (φ₁ + φ₂) = W2 ψ φ₁ + W2 ψ φ₂) →
    -- Conclusion (Statement 2P)
    (∀ ψ ∈ K_m, ∀ φ ∈ K_m,
      μ (W2 ψ φ) {k | mass k < 2 * m} = 0 ∧
      MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map mass (μ (W2 ψ φ))) MeasureTheory.volume ∧
      ∀ M : ℝ, μ (W2 ψ φ) {k | mass k = M} = 0) ∧
    (∀ u v : ℝ, u < v → (Set.Ioo u v ∩ Set.Ici (2 * m)).Nonempty →
      ∃ ψ ∈ K_m, ∃ φ ∈ K_m, 0 < μ (W2 ψ φ) {k | mass k ∈ Set.Ioo u v}) := by
  intro mink mass K_m hUrep hrep hmul horth hcomm hac hflat hinner hcov hadd_left hadd_right
  have D : Two m U E μ W2 :=
    { spec := ⟨inferInstance, hrep, hmul⟩
      hrep := hUrep
      hcomm := hcomm
      hac := hac
      hinner := hinner
      hcov := hcov
      hadd_left := hadd_left
      hadd_right := hadd_right }
  refine ⟨fun ψ hψ φ hφ => ?_, fun u v _ hne => ?_⟩
  · obtain ⟨h1, h2⟩ := D.null_sets hm hψ hφ
    refine ⟨h1, ?_, fun M => h2 {M} (measurableSet_singleton M) Real.volume_singleton⟩
    refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
    have h3 : Measurable mass := continuous_massF.measurable
    rw [MeasureTheory.Measure.map_apply h3 hN]
    exact h2 N hN hN0
  · obtain ⟨ψ, φ, hψ, hφ, hpos⟩ := D.exists_pos hm
      (fun a ha => (hflat a ha).imp fun ξ hξ => ⟨hξ.1, hξ.2.2⟩) hne
    exact ⟨ψ, hψ, φ, hφ, hpos⟩

end

end IsingStableParticles.Proofs
