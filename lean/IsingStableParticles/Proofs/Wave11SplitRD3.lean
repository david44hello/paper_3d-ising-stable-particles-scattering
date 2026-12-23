-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
-- Imported so that the normed structure on `ℂ` elaborates along the same instance path here as in
-- `Paper/Statements.lean`, which makes the two statement types syntactically identical.
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Section 5: joining lemma D3, separate time-ordered tests

The input is a map `P_ord n` on joint compactly supported tests in the open time-ordered region,
with inner products given by continuous Schwinger functions `S_fn`. The output is the clause `W9`
for lists of one-point tests, with `p_ord L = P_ord L.length (∏ i, L i (x i))`.

1. **Inner products.** Reflect the left variables, join the two groups of variables with
 `Fin.append` (Fubini), and apply the disjoint-support formula `d2`.
2. **Norm bound.** On a compact `K` inside the ordered region, `S_fn` is bounded on the reflected
 pairs, so `‖P_ord n g‖ ≤ C sup |g|` for every test `g` supported in `K`.
3. **Density.** A smooth partition of unity with small supports on one-point space, multiplied over
 the `n` variables, approximates a joint test `f` uniformly by finite sums of separate products.
 Each product used sits in a small box around a point of `tsupport f`, so it is time ordered.
 By the norm bound the approximation passes to `P_ord n f`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-- Configurations with pairwise distinct entries form an open set. -/
theorem w11D3_isOpen_injective (n : ℕ) :
    IsOpen {x : Fin n → ℝ × ℝ × ℝ | Function.Injective x} := by
  have h : {x : Fin n → ℝ × ℝ × ℝ | Function.Injective x} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x : Fin n → ℝ × ℝ × ℝ | x i ≠ x j} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun hx i j hij h => hij (hx h), fun hx i j h => by_contra fun hij => hx i j hij h⟩
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- The strictly time-ordered region at positive times is open. -/
theorem w11D3_isOpen_ordered (n : ℕ) :
    IsOpen {x : Fin n → ℝ × ℝ × ℝ |
      (∀ i, 0 < (x i).2.2) ∧ ∀ i j, i < j → (x i).2.2 < (x j).2.2} := by
  have h : {x : Fin n → ℝ × ℝ × ℝ |
      (∀ i, 0 < (x i).2.2) ∧ ∀ i j, i < j → (x i).2.2 < (x j).2.2} =
      (⋂ i, {x : Fin n → ℝ × ℝ × ℝ | 0 < (x i).2.2}) ∩
        ⋂ i, ⋂ j, ⋂ (_ : i < j), {x : Fin n → ℝ × ℝ × ℝ | (x i).2.2 < (x j).2.2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [h]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop))

/-- A separate product of smooth compactly supported functions is smooth and compactly supported,
and its support lies in the product of the supports. -/
theorem w11D3_prod_test {n : ℕ} (g : Fin n → (ℝ × ℝ × ℝ) → ℝ)
    (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i)) (hc : ∀ i, HasCompactSupport (g i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ × ℝ × ℝ => ∏ i, ((g i (x i) : ℝ) : ℂ)) ∧
      HasCompactSupport (fun x : Fin n → ℝ × ℝ × ℝ => ∏ i, ((g i (x i) : ℝ) : ℂ)) ∧
      ∀ x ∈ tsupport (fun x : Fin n → ℝ × ℝ × ℝ => ∏ i, ((g i (x i) : ℝ) : ℂ)),
        ∀ i, x i ∈ tsupport (g i) := by
  have hcomp : IsCompact (Set.univ.pi fun i => tsupport (g i)) :=
    isCompact_univ_pi fun i => (hc i).isCompact
  have hsub : Function.support (fun x : Fin n → ℝ × ℝ × ℝ => ∏ i, ((g i (x i) : ℝ) : ℂ)) ⊆
      Set.univ.pi fun i => tsupport (g i) := by
    intro x hx i _
    refine subset_tsupport _ fun h0 => hx ?_
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, Complex.ofReal_zero])
  refine ⟨contDiff_prod fun i _ => ?_, HasCompactSupport.of_support_subset_isCompact hcomp hsub,
    fun x hx i => closure_minimal hsub hcomp.isClosed hx i (Set.mem_univ i)⟩
  exact Complex.ofRealCLM.contDiff.comp ((hs i).comp (contDiff_apply ℝ (fun _ : Fin n => ℝ × ℝ × ℝ) i))

/-- Joining two groups of variables: `∫ G = ∫∫ G (append y x)`. -/
theorem w11D3_integral_append (k n : ℕ) (G : (Fin (k + n) → ℝ × ℝ × ℝ) → ℂ)
    (hG : MeasureTheory.Integrable G) :
    ∫ z, G z = ∫ y : Fin k → ℝ × ℝ × ℝ, ∫ x : Fin n → ℝ × ℝ × ℝ, G (Fin.append y x) := by
  let e : (Fin k → ℝ × ℝ × ℝ) × (Fin n → ℝ × ℝ × ℝ) ≃ᵐ (Fin (k + n) → ℝ × ℝ × ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin n => ℝ × ℝ × ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + n) => ℝ × ℝ × ℝ) finSumFinEquiv)
  have he : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : Fin (k + n) => ℝ × ℝ × ℝ) finSumFinEquiv).comp
      (MeasureTheory.volume_measurePreserving_sumPiEquivProdPi_symm
        (fun _ : Fin k ⊕ Fin n => ℝ × ℝ × ℝ))
  have heq : ∀ p, e p = Fin.append p.1 p.2 := by
    intro p
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [Fin.append_left]
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + n) => ℝ × ℝ × ℝ) finSumFinEquiv
        ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin n => ℝ × ℝ × ℝ)).symm p) (Sum.inl a)
    · rw [Fin.append_right]
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + n) => ℝ × ℝ × ℝ) finSumFinEquiv
        ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin n => ℝ × ℝ × ℝ)).symm p) (Sum.inr b)
  have hint : MeasureTheory.Integrable
      (fun p : (Fin k → ℝ × ℝ × ℝ) × (Fin n → ℝ × ℝ × ℝ) => G (Fin.append p.1 p.2)) := by
    have h := (he.integrable_comp_emb e.measurableEmbedding).2 hG
    exact h.congr (Filter.Eventually.of_forall fun p => congrArg G (heq p))
  rw [← he.integral_comp' G]
  simp_rw [heq]
  exact MeasureTheory.integral_prod _ hint

/-- Time reflection of every variable preserves the integral. -/
theorem w11D3_integral_refl (k : ℕ) (G : (Fin k → ℝ × ℝ × ℝ) → ℂ) :
    ∫ y : Fin k → ℝ × ℝ × ℝ, G (fun i => ((y i).1, (y i).2.1, -(y i).2.2)) = ∫ y, G y := by
  let e : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ))
  have he : MeasureTheory.MeasurePreserving (e : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ))
      MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.MeasurePreserving.id MeasureTheory.volume).prod
      ((MeasureTheory.MeasurePreserving.id MeasureTheory.volume).prod
        (MeasureTheory.Measure.measurePreserving_neg MeasureTheory.volume))
  have hpi : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : Fin k => e)
      MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.volume_preserving_pi fun _ => he
  exact hpi.integral_comp' G

/-- A function continuous on an open set times a continuous function with compact support in that
set is integrable. -/
theorem w11D3_integrable_mul {n : ℕ} (S F : (Fin n → ℝ × ℝ × ℝ) → ℂ)
    (hS : ContinuousOn S {x | Function.Injective x}) (hF : Continuous F)
    (hFc : HasCompactSupport F) (hFs : tsupport F ⊆ {x | Function.Injective x}) :
    MeasureTheory.Integrable (fun z => S z * F z) := by
  have hcont : Continuous (fun z => S z * F z) := by
    refine continuous_of_tsupport fun x hx => ?_
    have hxN := hFs (tsupport_mul_subset_right hx)
    exact (hS.continuousAt ((w11D3_isOpen_injective n).mem_nhds hxN)).mul hF.continuousAt
  exact hcont.integrable_of_hasCompactSupport hFc.mul_left

/-- The reflected double integral of two separate products is the integral of `S` against the
joined product. -/
theorem w11D3_pairing {k n : ℕ} (S : (Fin (k + n) → ℝ × ℝ × ℝ) → ℂ)
    (hS : ContinuousOn S {x | Function.Injective x})
    (u : Fin k → (ℝ × ℝ × ℝ) → ℝ) (v : Fin n → (ℝ × ℝ × ℝ) → ℝ)
    (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Fin.append u v i))
    (hc : ∀ i, HasCompactSupport (Fin.append u v i))
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport (Fin.append u v i)) (tsupport (Fin.append u v j))) :
    (∫ y : Fin k → ℝ × ℝ × ℝ, ∫ x : Fin n → ℝ × ℝ × ℝ,
      star (∏ i, ((u i ((y i).1, (y i).2.1, -(y i).2.2) : ℝ) : ℂ)) * (∏ j, ((v j (x j) : ℝ) : ℂ)) *
        S (Fin.append (fun i => ((y i).1, (y i).2.1, -(y i).2.2)) x)) =
      ∫ z, S z * ∏ i, ((Fin.append u v i (z i) : ℝ) : ℂ) := by
  obtain ⟨hFs, hFc, hFt⟩ := w11D3_prod_test (Fin.append u v) hs hc
  have hint := w11D3_integrable_mul S _ hS hFs.continuous hFc (by
    intro x hx i j hij
    by_contra hne
    exact Set.disjoint_left.1 (hd i j hne) (hFt x hx i) (hij ▸ hFt x hx j))
  rw [w11D3_integral_append k n _ hint,
    ← w11D3_integral_refl k (fun y => ∫ x : Fin n → ℝ × ℝ × ℝ,
      S (Fin.append y x) * ∏ i, ((Fin.append u v i (Fin.append y x i) : ℝ) : ℂ))]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, star_prod, Complex.star_def,
    Complex.conj_ofReal]
  ring

/-- Uniform approximation of a joint compactly supported test by finite sums of separate products,
each supported in a `δ`-box around a point of `tsupport f`. -/
theorem w11D3_approx {n : ℕ} (f : (Fin n → ℝ × ℝ × ℝ) → ℂ) (hf : Continuous f)
    (hfc : HasCompactSupport f) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (ι : Type) (s : Finset ι) (a : ι → ℂ) (g : ι → Fin n → (ℝ × ℝ × ℝ) → ℝ),
      (∀ p i, ContDiff ℝ (⊤ : ℕ∞) (g p i) ∧ HasCompactSupport (g p i)) ∧
      (∀ p ∈ s, ∃ c ∈ tsupport f, ∀ i, tsupport (g p i) ⊆ Metric.ball (c i) δ) ∧
      ∀ x, ‖f x - ∑ p ∈ s, a p * ∏ i, ((g p i (x i) : ℝ) : ℂ)‖ ≤ ε := by
  classical
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuous_iff.1
    (hfc.uniformContinuous_of_continuous hf) ε hε
  let r : ℝ := min η δ
  have hr : 0 < r := lt_min hη hδ
  let A : Set (ℝ × ℝ × ℝ) := ⋃ i : Fin n, (fun x : Fin n → ℝ × ℝ × ℝ => x i) '' tsupport f
  have hA : IsCompact A :=
    isCompact_iUnion fun i => hfc.isCompact.image (continuous_apply i)
  obtain ⟨t, -, htfin, htcov⟩ := hA.finite_cover_balls hr
  have : Fintype t := htfin.fintype
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ (ℝ × ℝ × ℝ)) hA.isClosed
    (fun c : t => Metric.ball (c : ℝ × ℝ × ℝ) r) (fun c => Metric.isOpen_ball)
    (fun x hx => by
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (htcov hx)
      exact Set.mem_iUnion.2 ⟨⟨c, hc⟩, hxc⟩)
  have hρs : ∀ c : t, ContDiff ℝ (⊤ : ℕ∞) (ρ c : (ℝ × ℝ × ℝ) → ℝ) := fun c =>
    (ρ c).contMDiff.contDiff
  have hρc : ∀ c : t, HasCompactSupport (ρ c : (ℝ × ℝ × ℝ) → ℝ) := fun c =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (c : ℝ × ℝ × ℝ) r)
      ((subset_tsupport _).trans ((hρ c).trans Metric.ball_subset_closedBall))
  have hsum1 : ∀ x ∈ A, ∑ c, ρ c x = 1 := fun x hx => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one hx
  have hsumle : ∀ x, ∑ c, ρ c x ≤ 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_le_one x
  let a : (Fin n → t) → ℂ := fun p => f fun i => (p i : ℝ × ℝ × ℝ)
  refine ⟨Fin n → t, Finset.univ.filter fun p => a p ≠ 0, a, fun p i => ρ (p i),
    fun p i => ⟨hρs _, hρc _⟩, fun p hp => ?_, fun x => ?_⟩
  · refine ⟨fun i => (p i : ℝ × ℝ × ℝ), subset_tsupport _ (Finset.mem_filter.1 hp).2, fun i => ?_⟩
    exact (hρ (p i)).trans (Metric.ball_subset_ball (min_le_right _ _))
  · let w : (Fin n → t) → ℝ := fun p => ∏ i, ρ (p i) (x i)
    have hw0 : ∀ p, 0 ≤ w p := fun p => Finset.prod_nonneg fun i _ => ρ.nonneg _ _
    have hwsum : ∑ p, w p = ∏ i, ∑ c, ρ c (x i) := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    have hwle : ∑ p, w p ≤ 1 := by
      rw [hwsum]
      exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun c _ => ρ.nonneg _ _)
        fun i _ => hsumle _
    have hfw : f x = f x * ((∑ p, w p : ℝ) : ℂ) := by
      by_cases hx : f x = 0
      · rw [hx, zero_mul]
      · have hxA : ∀ i, x i ∈ A := fun i =>
          Set.mem_iUnion.2 ⟨i, x, subset_tsupport _ hx, rfl⟩
        rw [hwsum, Finset.prod_congr rfl fun i _ => hsum1 _ (hxA i), Finset.prod_const_one,
          Complex.ofReal_one, mul_one]
    have hrest : ∑ p ∈ Finset.univ.filter (fun p => a p ≠ 0),
        a p * ∏ i, ((ρ (p i) (x i) : ℝ) : ℂ) = ∑ p, a p * ((w p : ℝ) : ℂ) := by
      rw [Finset.sum_filter_of_ne fun p _ h => left_ne_zero_of_mul h]
      exact Finset.sum_congr rfl fun p _ => by rw [Complex.ofReal_prod]
    have hdiff : f x - ∑ p, a p * ((w p : ℝ) : ℂ) = ∑ p, (f x - a p) * ((w p : ℝ) : ℂ) := by
      conv_lhs => rw [hfw]
      rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    have hterm : ∀ p, ‖(f x - a p) * ((w p : ℝ) : ℂ)‖ ≤ ε * w p := by
      intro p
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 p)]
      by_cases hwp : w p = 0
      · rw [hwp, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right ?_ (hw0 p)
        have hdist : dist x (fun i => (p i : ℝ × ℝ × ℝ)) < η := by
          refine lt_of_lt_of_le ((dist_pi_lt_iff hr).2 fun i => ?_) (min_le_left η δ)
          exact hρ (p i) (subset_tsupport _ (Finset.prod_ne_zero_iff.1 hwp i (Finset.mem_univ i)))
        have h := hunif hdist
        rw [dist_eq_norm] at h
        exact h.le
    rw [hrest, hdiff]
    calc ‖∑ p, (f x - a p) * ((w p : ℝ) : ℂ)‖ ≤ ∑ p, ε * w p :=
          norm_sum_le_of_le _ fun p _ => hterm p
      _ = ε * ∑ p, w p := by rw [Finset.mul_sum]
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hwle hε.le
      _ = ε := mul_one ε

/-- A linear combination of time-ordered tests is a time-ordered test. -/
theorem w11D3_ordTest_lin {n : ℕ} (O : Set (Fin n → ℝ × ℝ × ℝ)) (a b : ℂ)
    (f g : (Fin n → ℝ × ℝ × ℝ) → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ O)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ O) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => a * f x + b * g x) ∧
      HasCompactSupport (fun x => a * f x + b * g x) ∧
      tsupport (fun x => a * f x + b * g x) ⊆ O := by
  have hcomp : IsCompact (tsupport f ∪ tsupport g) := hf.2.1.isCompact.union hg.2.1.isCompact
  have hsub : Function.support (fun x => a * f x + b * g x) ⊆ tsupport f ∪ tsupport g := by
    intro x hx
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    refine hx ?_
    change a * f x + b * g x = 0
    rw [image_eq_zero_of_notMem_tsupport hnot.1, image_eq_zero_of_notMem_tsupport hnot.2,
      mul_zero, mul_zero, add_zero]
  exact ⟨(contDiff_const.mul hf.1).add (contDiff_const.mul hg.1),
    HasCompactSupport.of_support_subset_isCompact hcomp hsub,
    (closure_minimal hsub hcomp.isClosed).trans (Set.union_subset hf.2.2 hg.2.2)⟩

/-- Finite linearity from two-term linearity on a linear class of tests. -/
theorem w11D3_map_sum {α H ι : Type} [AddCommGroup H] [Module ℂ H]
    (P : (α → ℂ) → H) (T : (α → ℂ) → Prop) (hT0 : T fun _ => 0)
    (hTlin : ∀ (a b : ℂ) (f g : α → ℂ), T f → T g → T fun x => a * f x + b * g x)
    (hlin : ∀ (a b : ℂ) (f g : α → ℂ), T f → T g →
      P (fun x => a * f x + b * g x) = a • P f + b • P g)
    (s : Finset ι) (a : ι → ℂ) (F : ι → α → ℂ) (hF : ∀ p ∈ s, T (F p)) :
    T (fun x => ∑ p ∈ s, a p * F p x) ∧
      P (fun x => ∑ p ∈ s, a p * F p x) = ∑ p ∈ s, a p • P (F p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨hT0, ?_⟩
    have h := hlin 0 0 _ _ hT0 hT0
    simpa only [mul_zero, add_zero, zero_smul] using h
  | insert q s hq ih =>
    obtain ⟨hTs, hPs⟩ := ih fun p hp => hF p (Finset.mem_insert_of_mem hp)
    have hTq := hF q (Finset.mem_insert_self q s)
    have hfun : (fun x => ∑ p ∈ insert q s, a p * F p x) =
        fun x => a q * F q x + 1 * ∑ p ∈ s, a p * F p x := by
      funext x
      rw [Finset.sum_insert hq, one_mul]
    rw [hfun, Finset.sum_insert hq]
    refine ⟨hTlin _ _ _ _ hTq hTs, ?_⟩
    rw [hlin _ _ _ _ hTq hTs, hPs, one_smul]

/-- On a compact `K` inside the ordered region the vector norm is bounded by the supremum norm. -/
theorem w11D3_norm_bound {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : ((Fin n → ℝ × ℝ × ℝ) → ℂ) → H) (S : (Fin (n + n) → ℝ × ℝ × ℝ) → ℂ)
    (hS : ContinuousOn S {x | Function.Injective x})
    (K : Set (Fin n → ℝ × ℝ × ℝ)) (hK : IsCompact K)
    (hKO : K ⊆ {x | (∀ i, 0 < (x i).2.2) ∧ ∀ i j, i < j → (x i).2.2 < (x j).2.2}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : (Fin n → ℝ × ℝ × ℝ) → ℂ, tsupport g ⊆ K →
      @inner ℂ H _ (P g) (P g) =
        ∫ y : Fin n → ℝ × ℝ × ℝ, ∫ x : Fin n → ℝ × ℝ × ℝ,
          star (g y) * g x * S (Fin.append (fun i => ((y i).1, (y i).2.1, -(y i).2.2)) x) →
      ∀ c : ℝ, 0 ≤ c → (∀ x, ‖g x‖ ≤ c) → ‖P g‖ ≤ C * c := by
  let J : (Fin n → ℝ × ℝ × ℝ) × (Fin n → ℝ × ℝ × ℝ) → (Fin (n + n) → ℝ × ℝ × ℝ) := fun p =>
    Fin.append (fun i => ((p.1 i).1, (p.1 i).2.1, -(p.1 i).2.2)) p.2
  have hJ : Continuous J := by
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [J, Fin.append_left]
      fun_prop
    · simp only [J, Fin.append_right]
      fun_prop
  have hord : ∀ x ∈ K, ∀ i j, (x i).2.2 = (x j).2.2 → i = j := by
    intro x hx i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij ((hKO hx).2 i j h).ne
    · exact h
    · exact absurd hij ((hKO hx).2 j i h).ne'
  have hJN : ∀ p ∈ K ×ˢ K, J p ∈ {x : Fin (n + n) → ℝ × ℝ × ℝ | Function.Injective x} := by
    rintro ⟨y, x⟩ ⟨hy, hx⟩
    change Function.Injective (Fin.append (fun i => ((y i).1, (y i).2.1, -(y i).2.2)) x)
    rw [Fin.append_injective_iff]
    refine ⟨fun i j hij => hord y hy i j ?_, fun i j hij => hord x hx i j ?_, fun i j hij => ?_⟩
    · exact neg_injective (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hij)
    · exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hij
    · have h : -(y i).2.2 = (x j).2.2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hij
      linarith [(hKO hy).1 i, (hKO hx).1 j]
  obtain ⟨M, hM⟩ := (hK.prod hK).exists_bound_of_continuousOn
    (hS.comp hJ.continuousOn hJN)
  let V : ℝ := MeasureTheory.volume.real K
  have hV : 0 ≤ V := MeasureTheory.measureReal_nonneg
  refine ⟨Real.sqrt (|M| * V * V), Real.sqrt_nonneg _, fun g hgK hinner c hc hgc => ?_⟩
  have hg0 : ∀ x, x ∉ K → g x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hgK h)
  have hbound : ‖@inner ℂ H _ (P g) (P g)‖ ≤ (c * c * |M| * V) * V := by
    rw [hinner, ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (fun y hy => by simp only [hg0 y hy, star_zero, zero_mul, MeasureTheory.integral_zero])]
    refine MeasureTheory.norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun y hy => ?_
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (fun x hx => by simp only [hg0 x hx, mul_zero, zero_mul])]
    refine MeasureTheory.norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun x hx => ?_
    rw [norm_mul, norm_mul, norm_star]
    have hSM : ‖S (Fin.append (fun i => ((y i).1, (y i).2.1, -(y i).2.2)) x)‖ ≤ |M| :=
      (hM (y, x) ⟨hy, hx⟩).trans (le_abs_self M)
    exact mul_le_mul (mul_le_mul (hgc y) (hgc x) (norm_nonneg _) hc) hSM (norm_nonneg _)
      (mul_nonneg hc hc)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at hbound
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) hc) |>.2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (abs_nonneg M) hV) hV)]
  linarith [hbound]

/-- Reading a product over a list through a list of the same length. -/
theorem w11D3_prod_get {α : Type} (F : α → ℝ) (s : List α) (n : ℕ) (h : s.length = n) :
    ∏ i : Fin n, F (s.get ⟨i.1, h.symm ▸ i.2⟩) = (s.map F).prod := by
  subst h
  exact Fin.prod_univ_fun_getElem s F

/-- The separate-product vector of a list depends only on its entries. -/
theorem w11D3_reindex {H : Type} (P_ord : ∀ n : ℕ, ((Fin n → ℝ × ℝ × ℝ) → ℂ) → H)
    (L : List ((ℝ × ℝ × ℝ) → ℝ)) (n : ℕ) (h : L.length = n) (g : Fin n → (ℝ × ℝ × ℝ) → ℝ)
    (hg : ∀ (i : ℕ) (hi : i < n), L.get ⟨i, h.symm ▸ hi⟩ = g ⟨i, hi⟩) :
    P_ord L.length (fun x => ∏ i, ((L.get i (x i) : ℝ) : ℂ)) =
      P_ord n (fun x => ∏ i, ((g i (x i) : ℝ) : ℂ)) := by
  subst h
  have hfun : L.get = g := funext fun i => hg i.1 i.2
  rw [hfun]

/-- **Section 5, Joining Lemma D3 (W9: density, inner products, and shifts of separate time-ordered
tests from `c1–c4` and `d1–d2`, proving `P984–989` without Schwartz topology or kernel theorem).**
Standalone local-premise lemma: takes ONLY clauses `c1–c4` and `d1–d2` of Input 1! -/
theorem sec5_D3_W9_separate_ordered_tests_density_proof
    (Q : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi Q]
    (X : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : H)
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (R_t : ℝ → (H →L[ℂ] H))
    (P_ord : ∀ n : ℕ, ((Fin n → ℝ × ℝ × ℝ) → ℂ) → H)
    (S_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ × ℝ) → ℂ) :
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let IsOrderedList : List ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun L =>
      (∀ f ∈ L, IsPosTest f) ∧
      ∀ (i j : Fin L.length), i < j →
        ∀ x ∈ tsupport (L.get i), ∀ y ∈ tsupport (L.get j), x.2.2 < y.2.2
    let NC : ∀ n : ℕ, Set (Fin n → ℝ × ℝ × ℝ) := fun _ => {x | Function.Injective x}
    let Ord : ∀ n : ℕ, Set (Fin n → ℝ × ℝ × ℝ) := fun _ =>
      {x | (∀ i, 0 < (x i).2.2) ∧ ∀ i j, i < j → (x i).2.2 < (x j).2.2}
    let OrdTest : ∀ n : ℕ, ((Fin n → ℝ × ℝ × ℝ) → ℂ) → Prop := fun n f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ord n
    -- (c1-c4) Hilbert space as completion of time-ordered joint compact tests
    P_ord 0 (fun _ => (1 : ℂ)) = Ω →
    (∀ (n : ℕ) (a b : ℂ) (f g : (Fin n → ℝ × ℝ × ℝ) → ℂ),
      OrdTest n f → OrdTest n g →
      P_ord n (fun x => a * f x + b * g x) = a • P_ord n f + b • P_ord n g) →
    closure (Submodule.span ℂ {v : H | ∃ (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ),
      OrdTest n f ∧ v = P_ord n f} : Set H) = Set.univ →
    (∀ (k n : ℕ) (g : (Fin k → ℝ × ℝ × ℝ) → ℂ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ),
      OrdTest k g → OrdTest n f →
      @inner ℂ H _ (P_ord k g) (P_ord n f) =
        ∫ y : Fin k → ℝ × ℝ × ℝ, ∫ x : Fin n → ℝ × ℝ × ℝ,
          star (g y) * f x * S_fn (k + n) (Fin.append (fun i => refl3 (y i)) x)
            ∂MeasureTheory.volume ∂MeasureTheory.volume) →
    (∀ (t : ℝ), 0 ≤ t → ∀ (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f →
      R_t t (P_ord n f) = P_ord n (fun x => f (fun i => trans3 (0, 0, t) (x i)))) →
    (∀ (a : ℝ × ℝ) (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f →
      U (a.1, a.2, 0) (P_ord n f) = P_ord n (fun x => f (fun i => trans3 (a.1, a.2, 0) (x i)))) →
    -- (d1-d2) Continuous Schwinger functions away from coincident points
    (∀ n : ℕ, ContinuousOn (S_fn n) (NC n)) →
    (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℝ)) →
      (∀ i j, i ≠ j → Disjoint (tsupport (f i : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (f j : (ℝ × ℝ × ℝ) → ℝ))) →
      ((∫ ω, ∏ i : Fin n, X (f i) ω ∂Q : ℝ) : ℂ) =
        ∫ x : Fin n → ℝ × ℝ × ℝ,
          S_fn n x * ∏ i : Fin n, ((f i (x i) : ℝ) : ℂ) ∂MeasureTheory.volume) →
    -- Conclusion: W9 verbatim
    ∃ p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H,
      p_ord [] = Ω ∧
      closure (Submodule.span ℂ {v : H | ∃ L', IsOrderedList L' ∧ v = p_ord L'} : Set H) = Set.univ ∧
      (∀ (L₁ L₂ : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L₁ → IsOrderedList L₂ →
        ∀ (s₁ s₂ : List (SchwartzMap (ℝ × ℝ × ℝ) ℝ))
          (hs₁ : s₁.length = L₁.length) (hs₂ : s₂.length = L₂.length),
          (∀ (i : Fin L₁.length) (x : ℝ × ℝ × ℝ),
            (s₁.get ⟨i.1, hs₁.symm ▸ i.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₁.get i (refl3 x)) →
          (∀ (j : Fin L₂.length) (x : ℝ × ℝ × ℝ),
            (s₂.get ⟨j.1, hs₂.symm ▸ j.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₂.get j x) →
          @inner ℂ H _ (p_ord L₁) (p_ord L₂) =
            ((∫ ω, (s₁.map (fun f => X f ω)).prod * (s₂.map (fun g => X g ω)).prod ∂Q : ℝ) : ℂ)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ L', IsOrderedList L' →
        R_t t (p_ord L') = p_ord (L'.map (fun f x => f (trans3 (0, 0, t) x)))) ∧
      (∀ (a : ℝ × ℝ) (L' : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L' →
        U (a.1, a.2, 0) (p_ord L') = p_ord (L'.map (fun f x => f (trans3 (a.1, a.2, 0) x)))) := by
  intro refl3 trans3 IsTest IsPosTest IsOrderedList NC Ord OrdTest hc1 hlin hc2 hc3 hc4R hc4U hd1 hd2
  let p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H := fun L =>
    P_ord L.length (fun x => ∏ i, ((L.get i (x i) : ℝ) : ℂ))
  -- separate products of ordered lists are time-ordered joint tests
  have hsep : ∀ L, IsOrderedList L →
      OrdTest L.length (fun x => ∏ i, ((L.get i (x i) : ℝ) : ℂ)) := by
    intro L hL
    have hpos : ∀ i : Fin L.length, IsPosTest (L.get i) := fun i => hL.1 _ (List.get_mem L i)
    obtain ⟨h1, h2, h3⟩ := w11D3_prod_test L.get (fun i => (hpos i).1.1) (fun i => (hpos i).1.2)
    exact ⟨h1, h2, fun x hx => ⟨fun i => (hpos i).2 (h3 x hx i),
      fun i j hij => hL.2 i j hij _ (h3 x hx i) _ (h3 x hx j)⟩⟩
  have hmap : ∀ (L : List ((ℝ × ℝ × ℝ) → ℝ)) (T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)),
      p_ord (L.map fun f x => f (T x)) =
        P_ord L.length (fun x => ∏ i, ((L.get i (T (x i)) : ℝ) : ℂ)) := by
    intro L T
    refine w11D3_reindex P_ord (L.map fun f x => f (T x)) L.length (List.length_map _)
      (fun i x => L.get i (T x)) fun i hi => ?_
    simp only [List.get_eq_getElem, List.getElem_map]
  refine ⟨p_ord, ?_, ?_, ?_, ?_, ?_⟩
  -- the empty list
  · rw [← hc1]
    change P_ord 0 _ = P_ord 0 _
    congr 1
  -- density
  · have hzero : ∀ n, OrdTest n fun _ => 0 := fun n =>
      ⟨contDiff_const, HasCompactSupport.zero, by
        rw [show (fun _ : Fin n → ℝ × ℝ × ℝ => (0 : ℂ)) = 0 from rfl, tsupport_zero]
        exact Set.empty_subset _⟩
    have hmem : ∀ (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f →
        P_ord n f ∈ closure
          (Submodule.span ℂ {v : H | ∃ L', IsOrderedList L' ∧ v = p_ord L'} : Set H) := by
      intro n f hf
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδO⟩ := hf.2.1.isCompact.exists_cthickening_subset_open
        (w11D3_isOpen_ordered n) hf.2.2
      have hK' : IsCompact (Metric.cthickening δ (tsupport f)) := hf.2.1.isCompact.cthickening
      obtain ⟨C, hC, hbd⟩ := w11D3_norm_bound (P_ord n) (S_fn (n + n)) (hd1 (n + n)) _ hK' hδO
      have hC1 : 0 < C + 1 := by linarith
      obtain ⟨ι, s, a, g, hgs, hgc, happ⟩ := w11D3_approx f hf.1.continuous hf.2.1
        (div_pos hε hC1) hδ
      -- a point of the box of an index in `s` is close to `tsupport f`
      have hbox : ∀ p ∈ s, ∀ x : Fin n → ℝ × ℝ × ℝ, (∀ i, x i ∈ tsupport (g p i)) →
          x ∈ Metric.cthickening δ (tsupport f) := by
        intro p hp x hx
        obtain ⟨c, hcK, hcb⟩ := hgc p hp
        refine Metric.mem_cthickening_of_dist_le x c δ _ hcK ?_
        exact (dist_pi_le_iff hδ.le).2 fun i => (hcb i (hx i)).le
      have hlist : ∀ p ∈ s, IsOrderedList (List.ofFn (g p)) := by
        intro p hp
        obtain ⟨c, hcK, hcb⟩ := hgc p hp
        have hnear : ∀ x : Fin n → ℝ × ℝ × ℝ, (∀ i, dist (x i) (c i) ≤ δ) → x ∈ Ord n :=
          fun x hx => hδO (Metric.mem_cthickening_of_dist_le x c δ _ hcK
            ((dist_pi_le_iff hδ.le).2 hx))
        have hself : ∀ i, dist (c i) (c i) ≤ δ := fun i => by
          rw [dist_self]
          exact hδ.le
        refine ⟨fun q hq => ?_, fun i j hij x hx y hy => ?_⟩
        · obtain ⟨i, rfl⟩ := (List.mem_ofFn' (g p) q).1 hq
          refine ⟨hgs p i, fun x hx => ?_⟩
          have h := (hnear (Function.update c i x) fun j => by
            by_cases hji : j = i
            · subst hji
              rw [Function.update_self]
              exact (hcb j hx).le
            · rw [Function.update_of_ne hji]
              exact hself j).1 i
          rwa [Function.update_self] at h
        · rw [List.get_ofFn] at hx hy
          have hne : Fin.cast List.length_ofFn i ≠ Fin.cast List.length_ofFn j := fun h =>
            hij.ne (Fin.cast_injective _ h)
          have h := (hnear (Function.update (Function.update c (Fin.cast List.length_ofFn i) x)
              (Fin.cast List.length_ofFn j) y) fun l => by
            by_cases hlj : l = Fin.cast List.length_ofFn j
            · subst hlj
              rw [Function.update_self]
              exact (hcb _ hy).le
            · rw [Function.update_of_ne hlj]
              by_cases hli : l = Fin.cast List.length_ofFn i
              · subst hli
                rw [Function.update_self]
                exact (hcb _ hx).le
              · rw [Function.update_of_ne hli]
                exact hself l).2 (Fin.cast List.length_ofFn i) (Fin.cast List.length_ofFn j) hij
          rwa [Function.update_self, Function.update_of_ne hne, Function.update_self] at h
      have hvec : ∀ p, p_ord (List.ofFn (g p)) =
          P_ord n (fun x => ∏ i, ((g p i (x i) : ℝ) : ℂ)) := fun p =>
        w11D3_reindex P_ord (List.ofFn (g p)) n List.length_ofFn (g p) fun i hi => by
          simp only [List.get_eq_getElem, List.getElem_ofFn]
      have hterm : ∀ p ∈ s, OrdTest n (fun x => ∏ i, ((g p i (x i) : ℝ) : ℂ)) := by
        intro p hp
        obtain ⟨h1, h2, h3⟩ := w11D3_prod_test (g p) (fun i => (hgs p i).1) (fun i => (hgs p i).2)
        exact ⟨h1, h2, fun x hx => hδO (hbox p hp x (h3 x hx))⟩
      obtain ⟨hTsum, hPsum⟩ := w11D3_map_sum (P_ord n) (OrdTest n) (hzero n)
        (fun a b f g => w11D3_ordTest_lin (Ord n) a b f g) (hlin n) s a
        (fun p x => ∏ i, ((g p i (x i) : ℝ) : ℂ)) hterm
      refine ⟨∑ p ∈ s, a p • p_ord (List.ofFn (g p)), ?_, ?_⟩
      · exact Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, hlist p hp, rfl⟩)
      · have hdT := w11D3_ordTest_lin (Ord n) 1 (-1) f _ hf hTsum
        have hdP := hlin n 1 (-1) f _ hf hTsum
        have hdsupp : tsupport (fun x => 1 * f x +
            -1 * ∑ p ∈ s, a p * ∏ i, ((g p i (x i) : ℝ) : ℂ)) ⊆
            Metric.cthickening δ (tsupport f) := by
          refine closure_minimal (fun x hx => ?_) Metric.isClosed_cthickening
          by_contra hnot
          refine hx ?_
          have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
            hnot (Metric.self_subset_cthickening _ h)
          have hsx : ∑ p ∈ s, a p * ∏ i, ((g p i (x i) : ℝ) : ℂ) = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            by_contra hne
            have hprod := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hne)
            exact hnot (hbox p hp x fun i => subset_tsupport _
              fun h0 => hprod i (Finset.mem_univ i) (by rw [h0, Complex.ofReal_zero]))
          change 1 * f x + -1 * ∑ p ∈ s, a p * ∏ i, ((g p i (x i) : ℝ) : ℂ) = 0
          rw [hfx, hsx, mul_zero, mul_zero, add_zero]
        have hnorm := hbd _ hdsupp (hc3 n n _ _ hdT hdT) (ε / (C + 1)) (div_pos hε hC1).le
          fun x => by
            have h := happ x
            rwa [show (1 : ℂ) * f x + -1 * ∑ p ∈ s, a p * ∏ i, ((g p i (x i) : ℝ) : ℂ) =
              f x - ∑ p ∈ s, a p * ∏ i, ((g p i (x i) : ℝ) : ℂ) by ring]
        rw [hdP, hPsum, one_smul, neg_one_smul, ← sub_eq_add_neg] at hnorm
        simp only [hvec]
        rw [dist_eq_norm]
        refine lt_of_le_of_lt hnorm ?_
        rw [mul_div_assoc', div_lt_iff₀ hC1]
        nlinarith
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hc2, ← Submodule.topologicalClosure_coe, ← Submodule.topologicalClosure_coe]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro v ⟨n, f, hf, rfl⟩
    exact hmem n f hf
  -- inner products
  · intro L₁ L₂ hL₁ hL₂ s₁ s₂ hs₁ hs₂ he₁ he₂
    let u : Fin L₁.length → SchwartzMap (ℝ × ℝ × ℝ) ℝ := fun i => s₁.get ⟨i.1, hs₁.symm ▸ i.2⟩
    let v : Fin L₂.length → SchwartzMap (ℝ × ℝ × ℝ) ℝ := fun j => s₂.get ⟨j.1, hs₂.symm ▸ j.2⟩
    have hrr : ∀ x, refl3 (refl3 x) = x := fun x => by
      simp only [refl3, neg_neg]
    have hreflc : Continuous refl3 := by
      simp only [refl3]
      fun_prop
    let Rh : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
      { toFun := refl3, invFun := refl3, left_inv := hrr, right_inv := hrr,
        continuous_toFun := hreflc, continuous_invFun := hreflc }
    have hv : ∀ j, (v j : (ℝ × ℝ × ℝ) → ℝ) = L₂.get j := fun j => funext fun x => he₂ j x
    have hu : ∀ i, (u i : (ℝ × ℝ × ℝ) → ℝ) = L₁.get i ∘ Rh := fun i => funext fun x => he₁ i x
    have hut : ∀ i, ∀ x ∈ tsupport (u i : (ℝ × ℝ × ℝ) → ℝ), refl3 x ∈ tsupport (L₁.get i) := by
      intro i x hx
      rw [hu i] at hx
      exact tsupport_comp_subset_preimage _ Rh.continuous hx
    have hpos₁ : ∀ i : Fin L₁.length, IsPosTest (L₁.get i) := fun i => hL₁.1 _ (List.get_mem L₁ i)
    have hpos₂ : ∀ j : Fin L₂.length, IsPosTest (L₂.get j) := fun j => hL₂.1 _ (List.get_mem L₂ j)
    have hneg : ∀ i, ∀ x ∈ tsupport (u i : (ℝ × ℝ × ℝ) → ℝ), x.2.2 < 0 := by
      intro i x hx
      have h : 0 < -x.2.2 := (hpos₁ i).2 (hut i x hx)
      linarith
    have hposv : ∀ j, ∀ x ∈ tsupport (v j : (ℝ × ℝ × ℝ) → ℝ), 0 < x.2.2 := by
      intro j x hx
      rw [hv j] at hx
      exact (hpos₂ j).2 hx
    have huc : ∀ i, HasCompactSupport (u i : (ℝ × ℝ × ℝ) → ℝ) := fun i => by
      rw [hu i]
      exact (hpos₁ i).1.2.comp_homeomorph Rh
    have hvc : ∀ j, HasCompactSupport (v j : (ℝ × ℝ × ℝ) → ℝ) := fun j => by
      rw [hv j]
      exact (hpos₂ j).1.2
    have hudisj : ∀ i j, i ≠ j → Disjoint (tsupport (u i : (ℝ × ℝ × ℝ) → ℝ))
        (tsupport (u j : (ℝ × ℝ × ℝ) → ℝ)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne hij with h | h
      · exact lt_irrefl _ (hL₁.2 i j h _ (hut i x hxi) _ (hut j x hxj))
      · exact lt_irrefl _ (hL₁.2 j i h _ (hut j x hxj) _ (hut i x hxi))
    have hvdisj : ∀ i j, i ≠ j → Disjoint (tsupport (v i : (ℝ × ℝ × ℝ) → ℝ))
        (tsupport (v j : (ℝ × ℝ × ℝ) → ℝ)) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      rw [hv i] at hxi
      rw [hv j] at hxj
      rcases lt_or_gt_of_ne hij with h | h
      · exact lt_irrefl _ (hL₂.2 i j h _ hxi _ hxj)
      · exact lt_irrefl _ (hL₂.2 j i h _ hxj _ hxi)
    have huvdisj : ∀ i j, Disjoint (tsupport (u i : (ℝ × ℝ × ℝ) → ℝ))
        (tsupport (v j : (ℝ × ℝ × ℝ) → ℝ)) := fun i j =>
      Set.disjoint_left.2 fun x hxi hxj => lt_asymm (hneg i x hxi) (hposv j x hxj)
    have hcomp : ∀ i, HasCompactSupport
        ((Fin.append u v i : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) := by
      refine Fin.addCases (fun i => ?_) (fun j => ?_)
      · rw [Fin.append_left]
        exact huc i
      · rw [Fin.append_right]
        exact hvc j
    have hdisj : ∀ i j, i ≠ j → Disjoint
        (tsupport ((Fin.append u v i : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ))
        (tsupport ((Fin.append u v j : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ)) := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) <;>
        intro hij <;> simp only [Fin.append_left, Fin.append_right]
      · exact hudisj i j fun h => hij (h ▸ rfl)
      · exact huvdisj i j
      · exact (huvdisj j i).symm
      · exact hvdisj i j fun h => hij (h ▸ rfl)
    have hcoe : ∀ i, (Fin.append (fun i => (u i : (ℝ × ℝ × ℝ) → ℝ))
        (fun j => (v j : (ℝ × ℝ × ℝ) → ℝ)) i) =
        ((Fin.append u v i : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) := by
      refine Fin.addCases (fun i => ?_) (fun j => ?_)
      · rw [Fin.append_left, Fin.append_left]
      · rw [Fin.append_right, Fin.append_right]
    have hpair := w11D3_pairing (S_fn (L₁.length + L₂.length)) (hd1 _)
      (fun i => (u i : (ℝ × ℝ × ℝ) → ℝ)) (fun j => (v j : (ℝ × ℝ × ℝ) → ℝ))
      (fun i => by rw [hcoe i]; exact (Fin.append u v i).smooth _)
      (fun i => by rw [hcoe i]; exact hcomp i)
      (fun i j hij => by rw [hcoe i, hcoe j]; exact hdisj i j hij)
    have hd2' := hd2 (L₁.length + L₂.length) (Fin.append u v) hcomp hdisj
    have hprod : ∀ ω, (s₁.map (fun f => X f ω)).prod * (s₂.map (fun g => X g ω)).prod =
        ∏ i, X (Fin.append u v i) ω := by
      intro ω
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [← w11D3_prod_get (fun f => X f ω) s₁ _ hs₁, ← w11D3_prod_get (fun f => X f ω) s₂ _ hs₂]
    simp_rw [hprod]
    rw [hd2', hc3 _ _ _ _ (hsep L₁ hL₁) (hsep L₂ hL₂)]
    simp_rw [hcoe] at hpair
    rw [← hpair]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hy : ∀ i, L₁.get i (y i) = u i ((y i).1, (y i).2.1, -(y i).2.2) := fun i => by
      have h := he₁ i (refl3 (y i))
      rw [hrr] at h
      exact h.symm
    simp only [hy, hv]
    rfl
  -- Euclidean time shifts
  · intro t ht L hL
    rw [hmap L (trans3 (0, 0, t))]
    exact hc4R t ht _ _ (hsep L hL)
  -- space shifts
  · intro a L hL
    rw [hmap L (trans3 (a.1, a.2, 0))]
    exact hc4U a _ _ (hsep L hL)

end IsingStableParticles.Proofs
