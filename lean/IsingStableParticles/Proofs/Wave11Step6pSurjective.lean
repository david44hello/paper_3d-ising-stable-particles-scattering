-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
-- `import all` makes the truncated ordered products and the time slabs of Step 6' available here.
import all IsingStableParticles.Proofs.Wave11JaffeH1H3H4And6p
import IsingStableParticles.Proofs.Wave11Step2MomentGrowth

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1, Step 6'': the embedding `H_W → H_OS` is onto

1. **Powers of one smear.** A smooth time-slab partition of width `2 δ` splits `ω g`. In the
 expansion of `(ω g) ^ k`, tuples of separated slabs are strictly time-ordered products. The
 `O(δ ^ (1 - k))` coincident tuples have `L²` norm `O(δ ^ k)` each, so `(ω g) ^ k` is an `L²`
 limit of combinations of ordered products (`spow_mem`).
2. **Characters and cylinders.** The exponential series gives `exp (i ω g)` in the same closed
 subspace. A vector orthogonal to all characters `exp (i ∑ t_l ω (f_l))` is orthogonal to every
 function of `ω (f_1), …, ω (f_d)`, because finite measures are determined by their
 characteristic functions (`sfourier`, `scyl_mem`).
3. **Transfer to `H_OS`.** The reflected form is bounded by the `L²(P)` norm, so the closure of the
 graph `{(G, ι G)}` in `L²(P) × H_OS` is the graph of a contraction (`sgraph_norm_le`). The
 functions `R` with `(R, j u)` in it for some `u` form a closed complex subspace that contains
 the ordered products, hence all cylinders (`ssurjective`).
-/

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators

/-! ### `L²(P)` norms and dominated convergence -/

private lemma snorm_sq {P : Measure JOm} {F : JOm → ℂ} (hF : MemLp F 2 P) :
    ‖hF.toLp F‖ ^ 2 = ∫ ω, ‖F ω‖ ^ 2 ∂P := by
  have h1 : @inner ℂ _ _ (hF.toLp F) (hF.toLp F) = ((∫ ω, ‖F ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with ω hω
    rw [hω, inner_self_eq_norm_sq_to_K]
    simp
  have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hF.toLp F)
  rw [h1] at h2
  exact Complex.ofReal_injective (by rw [h2]; push_cast; rfl)

private lemma stoLp_tendsto {P : Measure JOm} {F : ℕ → JOm → ℂ} {G : JOm → ℂ} {b : JOm → ℝ}
    (hF : ∀ n, MemLp (F n) 2 P) (hG : MemLp G 2 P) (hb : MemLp b 2 P)
    (hle : ∀ n ω, ‖F n ω - G ω‖ ≤ b ω)
    (hlim : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (G ω))) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hG.toLp G)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n => ∫ ω, ‖F n ω - G ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω => ‖F n ω - G ω‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun ω => b ω ^ 2)
      (fun n => ((hF n).sub hG).aestronglyMeasurable.norm.pow 2) hb.integrable_sq
      (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hle n ω) 2)
      (Eventually.of_forall fun ω => by
        simpa using (((hlim ω).sub_const (G ω)).norm.pow 2))
    simpa using h
  have h2 := (Real.continuous_sqrt.tendsto _).comp h1
  rw [Real.sqrt_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp]
  rw [← MemLp.toLp_sub (hF n) hG, ← Real.sqrt_sq (norm_nonneg (((hF n).sub hG).toLp _)), snorm_sq]
  rfl

/-- The class of a finite sum is the sum of the classes. -/
private lemma stoLp_sum {P : Measure JOm} {κ : Type*} (s : Finset κ) {F : κ → JOm → ℂ}
    (hF : ∀ k, MemLp (F k) 2 P) {G : JOm → ℂ} (hG : MemLp G 2 P)
    (hGF : G =ᵐ[P] fun ω => ∑ k ∈ s, F k ω) :
    hG.toLp G = ∑ k ∈ s, (hF k).toLp (F k) := by
  have h1 : MemLp (fun ω => ∑ k ∈ s, F k ω) 2 P := memLp_finsetSum s fun k _ => hF k
  rw [MemLp.toLp_congr hG h1 hGF]
  clear hGF hG
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (MemLp.toLp_eq_toLp_iff h1 (MemLp.zero (p := 2) (μ := P))).2 (by simp; rfl)
  | cons k s hk ih =>
    have h2 : MemLp (fun ω => ∑ k ∈ s, F k ω) 2 P := memLp_finsetSum s fun k _ => hF k
    rw [Finset.sum_cons, ← ih h2, ← MemLp.toLp_add (hF k) h2]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => by simp)

/-! ### Products over separated slabs are ordered products -/

/-- Product of the coordinates over a list of tests, as a complex observable. -/
private noncomputable def sP (l : List (JPt → ℝ)) : JOm → ℂ :=
  fun ω => (((l.map fun f => ω f).prod : ℝ) : ℂ)

private lemma sP_memLp {P : Measure JOm} [IsProbabilityMeasure P]
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    (l : List (JPt → ℝ)) (hl : ∀ f ∈ l, JTest f) : MemLp (sP l) 2 P := by
  have h := jeval_prod_memLp hev l hl 2
  exact MemLp.ofReal (K := ℂ) h

private lemma ssep_ordered {M k : ℕ} (fs : Fin M → JPt → ℝ) (hfs : ∀ a, JPos (fs a))
    (hord : ∀ a b : Fin M, a.1 + 2 < b.1 →
      ∀ x ∈ tsupport (fs a), ∀ y ∈ tsupport (fs b), x.2.2 < y.2.2)
    (ν : Fin k → Fin M)
    (hν : ∀ i j, i ≠ j → (ν i).1 + 2 < (ν j).1 ∨ (ν j).1 + 2 < (ν i).1) :
    ∃ L : List (JPt → ℝ), JOrd L ∧ ∀ ω : JOm, (L.map fun f => ω f).prod = ∏ r, ω (fs (ν r)) := by
  have hinj : Function.Injective ν := by
    intro i j hij
    by_contra hne
    have := hν i j hne
    rw [hij] at this
    omega
  set S : Finset (Fin M) := Finset.univ.image ν with hS
  have hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a.1 + 2 < b.1 := by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    have hne : i ≠ j := fun h => by rw [h] at hab; exact lt_irrefl _ hab
    have hab' : (ν i).1 < (ν j).1 := hab
    have := hν i j hne
    omega
  refine ⟨S.sort.map fs, ⟨fun f hf => ?_, fun i j hij => ?_⟩, fun ω => ?_⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
    exact hfs a
  · have hi : i.1 < S.sort.length := by simpa using i.2
    have hj : j.1 < S.sort.length := by simpa using j.2
    have h1 : S.sort[i.1] < S.sort[j.1] := S.sortedLT_sort.getElem_lt_getElem_of_lt hij
    have h2 := hord _ _ (hsep _ ((Finset.mem_sort _).1 (List.getElem_mem hi)) _
      ((Finset.mem_sort _).1 (List.getElem_mem hj)) h1)
    simpa using h2
  · rw [List.map_map]
    have h1 := List.prod_toFinset (fun a => ω (fs a)) S.sortedLT_sort.nodup
    rw [Finset.sort_toFinset] at h1
    change (S.sort.map fun a => ω (fs a)).prod = _
    rw [← h1, hS, Finset.prod_image fun i _ j _ h => hinj h]

/-! ### Counting coincident slab tuples -/

private lemma scoincident_card (M m : ℕ) :
    (Finset.univ.filter fun ν : Fin (m + 1) → Fin M =>
      ¬ ∀ i j, i ≠ j → (ν i).1 + 2 < (ν j).1 ∨ (ν j).1 + 2 < (ν i).1).card ≤
      (m + 1) * (m + 1) * (5 * M ^ m) := by
  classical
  have hpair : ∀ q : Fin (m + 1) × Fin (m + 1), (Finset.univ.filter fun ν : Fin (m + 1) → Fin M =>
      q.1 ≠ q.2 ∧ (ν q.2).1 ≤ (ν q.1).1 + 2 ∧ (ν q.1).1 ≤ (ν q.2).1 + 2).card ≤ 5 * M ^ m := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · simp [hij]
    let enc : (Fin (m + 1) → Fin M) → ℕ × ({r : Fin (m + 1) // r ≠ j} → Fin M) := fun ν =>
      ((ν j).1 + 2 - (ν i).1, fun r => ν r.1)
    have h1 := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun ν : Fin (m + 1) → Fin M =>
      i ≠ j ∧ (ν j).1 ≤ (ν i).1 + 2 ∧ (ν i).1 ≤ (ν j).1 + 2)
      (t := Finset.range 5 ×ˢ Finset.univ) enc (by
        intro ν hν
        have h2 := (Finset.mem_filter.1 hν).2
        simp only [enc, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
          Finset.mem_univ, and_true]
        omega) (by
        intro ν hν ν' hν' h
        have h2 := (Finset.mem_filter.1 hν).2
        have h3 := (Finset.mem_filter.1 hν').2
        have h4 : (ν j).1 + 2 - (ν i).1 = (ν' j).1 + 2 - (ν' i).1 := congrArg Prod.fst h
        have h5 : ∀ r, r ≠ j → ν r = ν' r := fun r hr => congrFun (congrArg Prod.snd h) ⟨r, hr⟩
        have h6 := h5 i hij
        funext r
        by_cases hr : r = j
        · subst hr
          rw [h6] at h4 h2
          exact Fin.ext (by omega)
        · exact h5 r hr)
    refine h1.trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin,
      Nat.add_sub_cancel]
  have hsub : (Finset.univ.filter fun ν : Fin (m + 1) → Fin M =>
      ¬ ∀ i j, i ≠ j → (ν i).1 + 2 < (ν j).1 ∨ (ν j).1 + 2 < (ν i).1) ⊆
      (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).biUnion fun q =>
        Finset.univ.filter fun ν : Fin (m + 1) → Fin M =>
          q.1 ≠ q.2 ∧ (ν q.2).1 ≤ (ν q.1).1 + 2 ∧ (ν q.1).1 ≤ (ν q.2).1 + 2 := by
    intro ν hν
    have h1 := (Finset.mem_filter.1 hν).2
    push Not at h1
    obtain ⟨i, j, hij, h2, h3⟩ := h1
    exact Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hij, h2, h3⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun q _ => hpair q).trans (le_of_eq ?_)
  simp [Finset.card_univ, Fintype.card_prod]

/-! ### Moments of one slab and the `L²` norm of a slab product -/

private lemma sslab_moment (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ} {Cq : ℝ} (hCq : 0 < Cq)
    (hcs : ∀ f : SchwartzMap JPt ℝ, HasCompactSupport (f : JPt → ℝ) →
      X f =ᵐ[P] (fun ω => ω f))
    (hLq : ∀ (f : SchwartzMap JPt ℝ) (q : ℝ), 2 ≤ q →
      Integrable (fun ω => |X f ω| ^ q) P ∧
      (∫ ω, |X f ω| ^ q ∂P) ^ (1 / q) ≤ Cq * (∫ x : JPt, |f x| ∂volume) +
        Cq * Real.sqrt q * Real.sqrt (∫ p : JPt × JPt, |f p.1| * |f p.2| *
          (Real.sqrt ((p.1.1 - p.2.1) ^ 2 + (p.1.2.1 - p.2.2.1) ^ 2 + (p.1.2.2 - p.2.2.2) ^ 2)) ^
            (-(2 * Δ)) ∂volume))
    {f : JPt → ℝ} (hf : JTest f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ s : ℝ) (χ : ℝ → ℝ) (u : JPt → ℝ), 0 < δ → JTest u →
      (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) → (∀ t, t ∉ Set.Icc (s - δ) (s + δ) → χ t = 0) →
      (∀ x : JPt, u x = χ x.2.2 * f x) →
      (∫ ω : JOm, |ω u| ^ (2 * (m + 1)) ∂P) ≤ (C * δ) ^ (2 * (m + 1)) := by
  obtain ⟨D, hD, hslab⟩ := jslab_energy Δ (by linarith [hΔ.1]) (by linarith [hΔ.2]) hf
  set q : ℝ := ((2 * (m + 1) : ℕ) : ℝ) with hq
  have hq2 : 2 ≤ q := by rw [hq]; push_cast; linarith [m.cast_nonneg (α := ℝ)]
  refine ⟨Cq * D + Cq * Real.sqrt q * D, by positivity, fun δ s χ u hδ hu hχb hχsupp hux => ?_⟩
  let g : SchwartzMap JPt ℝ := hu.2.toSchwartzMap hu.1
  have hXu : X g =ᵐ[P] fun ω => ω u := hcs g hu.2
  obtain ⟨hL1, hI⟩ := hslab δ s χ g hδ hχb hχsupp hux
  have hsqrt := (Real.sqrt_le_sqrt hI).trans (Real.sqrt_sq (by positivity : 0 ≤ D * δ)).le
  have h1 : (∫ ω, |X g ω| ^ q ∂P) ^ (1 / q) ≤ (Cq * D + Cq * Real.sqrt q * D) * δ := by
    refine (hLq g q hq2).2.trans ?_
    have e1 := mul_le_mul_of_nonneg_left hL1 hCq.le
    have e2 := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ Cq * Real.sqrt q)
    linarith
  have h2 : ∫ ω, |X g ω| ^ q ∂P = ∫ ω : JOm, |ω u| ^ (2 * (m + 1)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hXu] with ω hω
    rw [hω, hq, Real.rpow_natCast]
  rw [h2] at h1
  have h0 : 0 ≤ ∫ ω : JOm, |ω u| ^ (2 * (m + 1)) ∂P := integral_nonneg fun ω => by positivity
  have h3 := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h1 (2 * (m + 1))
  rwa [← Real.rpow_natCast, ← hq, ← Real.rpow_mul h0, one_div_mul_cancel (by linarith),
    Real.rpow_one] at h3

private lemma sprod_sq_le {m : ℕ} (y : Fin (m + 1) → ℝ) :
    (∏ r, y r) ^ 2 ≤ ∑ r, |y r| ^ (2 * (m + 1)) := by
  obtain ⟨r0, -, hr0⟩ := Finset.exists_max_image Finset.univ (fun r => |y r|) ⟨0, Finset.mem_univ _⟩
  have h1 : |∏ r, y r| ≤ |y r0| ^ (m + 1) := by
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) hr0).trans (le_of_eq ?_)
    simp
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_
  rw [← pow_mul, mul_comm (m + 1) 2]
  exact Finset.single_le_sum (f := fun r => |y r| ^ (2 * (m + 1))) (fun r _ => by positivity)
    (Finset.mem_univ r0)

private lemma sprod_norm_le {P : Measure JOm} [IsProbabilityMeasure P] {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    (g : Fin (m + 1) → JPt → ℝ) (hg : ∀ r, JTest (g r))
    (hb : ∀ r, (∫ ω : JOm, |ω (g r)| ^ (2 * (m + 1)) ∂P) ≤ B ^ (2 * (m + 1)))
    (hm : MemLp (fun ω : JOm => ((∏ r, ω (g r) : ℝ) : ℂ)) 2 P) :
    ‖hm.toLp _‖ ≤ ((m : ℝ) + 1) * B ^ (m + 1) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [snorm_sq]
  have hi : ∀ r, Integrable (fun ω : JOm => |ω (g r)| ^ (2 * (m + 1))) P := fun r => by
    refine (jeval_pow_integrable hev (hg r) (2 * (m + 1))).congr (Eventually.of_forall fun ω => ?_)
    exact (Even.pow_abs (even_two_mul _) _).symm
  have h1 : ∫ ω : JOm, ‖((∏ r, ω (g r) : ℝ) : ℂ)‖ ^ 2 ∂P ≤
      ∫ ω : JOm, ∑ r, |ω (g r)| ^ (2 * (m + 1)) ∂P := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
      (integrable_finsetSum _ fun r _ => hi r) (Eventually.of_forall fun ω => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact sprod_sq_le fun r => ω (g r)
  refine h1.trans ?_
  rw [integral_finsetSum _ fun r _ => hi r]
  refine (Finset.sum_le_sum fun r _ => hb r).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← pow_mul,
    mul_comm (m + 1) 2]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  push_cast
  nlinarith [m.cast_nonneg (α := ℝ)]

/-! ### Powers of one smear are limits of ordered products -/

private lemma spow_mem (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ} {Cq : ℝ} (hCq : 0 < Cq)
    (hcs : ∀ f : SchwartzMap JPt ℝ, HasCompactSupport (f : JPt → ℝ) →
      X f =ᵐ[P] (fun ω => ω f))
    (hlin : ∀ (a b : ℝ) (f g : SchwartzMap JPt ℝ),
      X (a • f + b • g) =ᵐ[P] (fun ω => a * X f ω + b * X g ω))
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    (hLq : ∀ (f : SchwartzMap JPt ℝ) (q : ℝ), 2 ≤ q →
      Integrable (fun ω => |X f ω| ^ q) P ∧
      (∫ ω, |X f ω| ^ q ∂P) ^ (1 / q) ≤ Cq * (∫ x : JPt, |f x| ∂volume) +
        Cq * Real.sqrt q * Real.sqrt (∫ p : JPt × JPt, |f p.1| * |f p.2| *
          (Real.sqrt ((p.1.1 - p.2.1) ^ 2 + (p.1.2.1 - p.2.2.1) ^ 2 + (p.1.2.2 - p.2.2.2) ^ 2)) ^
            (-(2 * Δ)) ∂volume))
    (Rs : Submodule ℂ (Lp ℂ 2 P)) (hRc : IsClosed (Rs : Set (Lp ℂ 2 P)))
    (hRo : ∀ L, JOrd L → ∀ hm : MemLp (sP L) 2 P, hm.toLp (sP L) ∈ Rs)
    {g : JPt → ℝ} (hg : JPos g) (k : ℕ) (hk : MemLp (fun ω : JOm => ((ω g : ℝ) : ℂ) ^ k) 2 P) :
    hk.toLp _ ∈ Rs := by
  rcases k with _ | m
  · have h1 := hRo [] jord_nil (sP_memLp hev [] (by simp))
    rwa [MemLp.toLp_congr hk (sP_memLp hev [] (by simp)) (Eventually.of_forall fun ω => by
      simp [sP])]
  obtain ⟨C, hC0, hslab⟩ := sslab_moment Δ hΔ hCq hcs hLq hg.1 m
  obtain ⟨T0, hT0', hT0⟩ := jtime_bound hg.1.2
  set T : ℝ := 2 * T0 + 2 with hT
  have hTnn : 0 ≤ T := by positivity
  set K : ℝ := ((m : ℝ) + 1) * ((m : ℝ) + 1) * 5 * ((m : ℝ) + 1) * C ^ (m + 1) * T ^ m with hK
  have hKnn : 0 ≤ K := by positivity
  have hbound : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ R ∈ Rs, ‖hk.toLp _ - R‖ ≤ K * δ := by
    intro δ hδ hδ1
    obtain ⟨-, hMδ, hχs, hχb, hχsupp, -, hχsum⟩ :=
      jslab_partition (t_min := -T0) (t_max := T0) (by linarith) hδ
    set M : ℕ := Nat.ceil ((T0 - -T0) / δ) + 1 with hM
    set χ : Fin M → ℝ → ℝ := fun a t =>
      Real.smoothTransition ((t - -T0) / δ - (a.1 : ℝ) + 1) -
      Real.smoothTransition ((t - -T0) / δ - (a.1 : ℝ)) with hχ
    let fs : Fin M → JPt → ℝ := fun a x => χ a x.2.2 * g x
    have hfs : ∀ a, JPos (fs a) := fun a =>
      ⟨⟨((hχs a ⊤).comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun x : JPt => x.2.2)).mul hg.1.1,
        hg.1.2.mul_left⟩, (tsupport_mul_subset_right).trans hg.2⟩
    have hts : ∀ a, ∀ x ∈ tsupport (fs a),
        x.2.2 ∈ Set.Icc (-T0 + ((a.1 : ℝ) - 1) * δ) (-T0 + ((a.1 : ℝ) + 1) * δ) := by
      intro a x hx
      have hcl : IsClosed {x : JPt |
          x.2.2 ∈ Set.Icc (-T0 + ((a.1 : ℝ) - 1) * δ) (-T0 + ((a.1 : ℝ) + 1) * δ)} :=
        isClosed_Icc.preimage (by fun_prop)
      refine closure_minimal (fun y hy => ?_) hcl hx
      by_contra hcon
      exact hy (by simp only [fs]; rw [hχsupp a _ hcon, zero_mul])
    have hord : ∀ a b : Fin M, a.1 + 2 < b.1 →
        ∀ x ∈ tsupport (fs a), ∀ y ∈ tsupport (fs b), x.2.2 < y.2.2 := by
      intro a b hab x hx y hy
      have h1 := (hts a x hx).2
      have h2 := (hts b y hy).1
      have h3 : (a.1 : ℝ) + 2 < (b.1 : ℝ) := by exact_mod_cast hab
      have h4 : ((a.1 : ℝ) + 1) * δ < ((b.1 : ℝ) - 1) * δ :=
        mul_lt_mul_of_pos_right (by linarith) hδ
      linarith
    have hsumae : (fun ω : JOm => ω g) =ᵐ[P] fun ω => ∑ a, ω (fs a) := by
      refine jeval_sum_ae hcs hlin hg.1 fs (fun a => (hfs a).1) fun x => ?_
      simp only [fs, ← Finset.sum_mul]
      by_cases hx : g x = 0
      · simp [hx]
      · have h2 := abs_lt.1 (hT0 x (subset_tsupport g hx))
        rw [hχsum _ ⟨h2.1.le, h2.2.le⟩, one_mul]
    -- slab products
    let Q : (Fin (m + 1) → Fin M) → JOm → ℂ := fun ν ω => ((∏ r, ω (fs (ν r)) : ℝ) : ℂ)
    have hQ : ∀ ν, MemLp (Q ν) 2 P := fun ν => by
      have h1 := sP_memLp hev (List.ofFn fun r => fs (ν r)) (by
        intro f hf
        obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hf
        exact (hfs _).1)
      refine (memLp_congr_ae (Eventually.of_forall fun ω => ?_)).1 h1
      simp only [sP, Q, List.map_ofFn, List.prod_ofFn, Function.comp]
    have hQn : ∀ ν, ‖(hQ ν).toLp (Q ν)‖ ≤ ((m : ℝ) + 1) * (C * δ) ^ (m + 1) := fun ν =>
      sprod_norm_le (by positivity) hev (fun r => fs (ν r)) (fun r => (hfs _).1)
        (fun r => hslab δ (-T0 + ((ν r).1 : ℝ) * δ) (χ (ν r)) _ hδ (hfs _).1 (hχb _)
          (fun t ht => hχsupp _ t (by convert ht using 3 <;> ring)) fun x => rfl) (hQ ν)
    have hexpand : hk.toLp _ = ∑ ν, (hQ ν).toLp (Q ν) := by
      refine stoLp_sum _ hQ hk ?_
      filter_upwards [hsumae] with ω hω
      rw [hω, ← Complex.ofReal_pow, Fintype.sum_pow, Complex.ofReal_sum]
    classical
    let sep : (Fin (m + 1) → Fin M) → Prop := fun ν =>
      ∀ i j, i ≠ j → (ν i).1 + 2 < (ν j).1 ∨ (ν j).1 + 2 < (ν i).1
    refine ⟨∑ ν ∈ Finset.univ.filter sep, (hQ ν).toLp (Q ν), Submodule.sum_mem _ fun ν hν => ?_, ?_⟩
    · obtain ⟨L, hL, hLp⟩ := ssep_ordered fs hfs hord ν (Finset.mem_filter.1 hν).2
      have h1 := hRo L hL (sP_memLp hev L fun f hf => (hL.1 f hf).1)
      rwa [MemLp.toLp_congr (hQ ν) (sP_memLp hev L fun f hf => (hL.1 f hf).1)
        (Eventually.of_forall fun ω => by simp only [Q, sP, hLp])]
    · rw [hexpand, ← Finset.sum_filter_add_sum_filter_not Finset.univ sep, add_sub_cancel_left]
      refine (norm_sum_le_of_le _ fun ν _ => hQn ν).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter fun ν => ¬ sep ν).card : ℝ) ≤
          ((m : ℝ) + 1) * ((m : ℝ) + 1) * (5 * (M : ℝ) ^ m) := by
        exact_mod_cast scoincident_card M m
      refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
      have hMT : ((M : ℝ) * δ) ^ m ≤ T ^ m :=
        pow_le_pow_left₀ (by positivity) (hMδ.trans (by rw [hT]; linarith)) m
      have h1 : ((m : ℝ) + 1) * ((m : ℝ) + 1) * (5 * (M : ℝ) ^ m) *
          (((m : ℝ) + 1) * (C * δ) ^ (m + 1)) =
          ((m : ℝ) + 1) * ((m : ℝ) + 1) * 5 * ((m : ℝ) + 1) * C ^ (m + 1) * ((M : ℝ) * δ) ^ m *
            δ := by
        rw [mul_pow, mul_pow, pow_succ δ]; ring
      rw [h1, hK]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMT (by positivity)) hδ.le
  refine hRc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have hδ : 0 < min 1 (ε / (K + 1)) := lt_min one_pos (by positivity)
  obtain ⟨R, hR, hle⟩ := hbound _ hδ (min_le_left _ _)
  refine ⟨R, hR, ?_⟩
  rw [dist_eq_norm]
  refine hle.trans_lt ((mul_le_mul_of_nonneg_left (min_le_right _ _) hKnn).trans_lt ?_)
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-! ### Finite measures and characteristic functions -/

/-- An integrable density whose image under `Y` has vanishing characteristic function annihilates
every function of `Y`. -/
private lemma sfourier {d : ℕ} {P : Measure JOm} {Y : JOm → Fin d → ℝ} (hY : Measurable Y)
    {ρ : JOm → ℝ} (hρ : Integrable ρ P)
    (h0 : ∀ L : StrongDual ℝ (Fin d → ℝ),
      ∫ ω, (ρ ω : ℂ) * Complex.exp ((L (Y ω) : ℂ) * Complex.I) ∂P = 0)
    {F : (Fin d → ℝ) → ℂ} (hF : Continuous F)
    (hi : Integrable (fun ω => (ρ ω : ℂ) * F (Y ω)) P) :
    ∫ ω, (ρ ω : ℂ) * F (Y ω) ∂P = 0 := by
  let μp : Measure (Fin d → ℝ) := (P.withDensity fun ω => ENNReal.ofReal (ρ ω)).map Y
  let μm : Measure (Fin d → ℝ) := (P.withDensity fun ω => ENNReal.ofReal (-ρ ω)).map Y
  have key : ∀ φ : (Fin d → ℝ) → ℂ, Continuous φ →
      Integrable (fun ω => (ρ ω : ℂ) * φ (Y ω)) P →
      ∫ ω, (ρ ω : ℂ) * φ (Y ω) ∂P = (∫ x, φ x ∂μp) - ∫ x, φ x ∂μm := by
    intro φ hφ hint
    have hmap : ∀ r : JOm → ℝ, AEMeasurable r P →
        ∫ x, φ x ∂((P.withDensity fun ω => ENNReal.ofReal (r ω)).map Y) =
          ∫ ω, max (r ω) 0 • φ (Y ω) ∂P := by
      intro r hr
      rw [integral_map hY.aemeasurable hφ.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul₀ hr.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal']
    have hpart : ∀ r : JOm → ℝ, AEMeasurable r P → (∀ ω, |r ω| ≤ |ρ ω|) →
        Integrable (fun ω => max (r ω) 0 • φ (Y ω)) P := by
      intro r hr hle
      refine hint.mono ((hr.max aemeasurable_const).aestronglyMeasurable.smul
        (hφ.measurable.comp hY).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hle ω)) (norm_nonneg _)
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    rw [hmap ρ hρ.aemeasurable, hmap (fun ω => -ρ ω) hρ.aemeasurable.neg,
      ← integral_sub (hpart ρ hρ.aemeasurable fun _ => le_rfl)
        (hpart (fun ω => -ρ ω) hρ.aemeasurable.neg fun ω => (abs_neg _).le)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have h1 : max (ρ ω) 0 - max (-ρ ω) 0 = ρ ω := by
      rcases le_total 0 (ρ ω) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    dsimp only
    rw [← sub_smul, h1, Complex.real_smul]
  have : IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (ρ ω)) :=
    isFiniteMeasure_withDensity_ofReal hρ.2
  have : IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (-ρ ω)) :=
    isFiniteMeasure_withDensity_ofReal hρ.neg.2
  have hμ : μp = μm := by
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    rw [charFunDual_apply, charFunDual_apply, ← sub_eq_zero, ← h0 L]
    refine (key (fun x => Complex.exp ((L x : ℂ) * Complex.I)) (by fun_prop) ?_).symm
    have hρc : Integrable (fun ω => ((ρ ω : ℝ) : ℂ)) P := hρ.ofReal
    refine hρc.mono (hρc.aestronglyMeasurable.mul
      ((by fun_prop : Continuous fun x : Fin d → ℝ =>
        Complex.exp ((L x : ℂ) * Complex.I)).measurable.comp hY).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [key F hF hi, hμ, sub_self]

/-! ### Cylinders are limits of polynomials in smears -/

private lemma scyl_memLp {P : Measure JOm} [IsProbabilityMeasure P]
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    {G : JOm → ℂ} (hG : G ∈ JCyl) : MemLp G 2 P := by
  have hGm := jcyl_measurable hG
  obtain ⟨d, f, F, K, hf, hK, hF, hG⟩ := hG
  have h1 : MemLp (fun ω : JOm => ‖F 0‖ + ∑ l, K l * |ω (f l)|) 2 P := by
    refine (memLp_const _).add (memLp_finsetSum _ fun l _ => ?_)
    have h2 : MemLp (fun ω : JOm => ω (f l)) 2 P := by simpa using hev _ (hf l).1 2
    exact h2.abs.const_mul (K l)
  refine h1.mono' hGm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [hG ω]
  have h2 := hF (fun l => ω (f l)) 0
  have h3 := norm_le_norm_add_norm_sub' (F fun l => ω (f l)) (F 0)
  simp only [Pi.zero_apply, sub_zero] at h2
  linarith

/-- Finite linear combinations of positive-time tests are positive-time tests. -/
private lemma spos_sum {d : ℕ} (f : Fin d → JPt → ℝ) (hf : ∀ l, JPos (f l)) (c : Fin d → ℝ) :
    JPos (fun x => ∑ l, c l * f l x) := by
  have hsub : Function.support (fun x => ∑ l, c l * f l x) ⊆ ⋃ l, tsupport (f l) := by
    intro x hx
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 hx)
    exact Set.mem_iUnion.2 ⟨l, subset_tsupport _ (right_ne_zero_of_mul hl)⟩
  refine ⟨⟨ContDiff.sum fun l _ => contDiff_const.mul (hf l).1.1,
    HasCompactSupport.of_support_subset_isCompact (isCompact_iUnion fun l => (hf l).1.2.isCompact)
      hsub⟩, ?_⟩
  exact (closure_minimal hsub (isClosed_iUnion_of_finite fun l => isClosed_tsupport _)).trans
    (Set.iUnion_subset fun l => (hf l).2)

private lemma seval_sum_ae {P : Measure JOm} {X : SchwartzMap JPt ℝ → JOm → ℝ}
    (hcs : ∀ f : SchwartzMap JPt ℝ, HasCompactSupport (f : JPt → ℝ) →
      X f =ᵐ[P] (fun ω => ω f))
    (hlin : ∀ (a b : ℝ) (f g : SchwartzMap JPt ℝ),
      X (a • f + b • g) =ᵐ[P] (fun ω => a * X f ω + b * X g ω))
    {d : ℕ} (f : Fin d → JPt → ℝ) (hf : ∀ l, JPos (f l)) (c : Fin d → ℝ) :
    (fun ω : JOm => ω fun x => ∑ l, c l * f l x) =ᵐ[P] fun ω => ∑ l, c l * ω (f l) := by
  have hcf : ∀ l, JTest fun x => c l * f l x := fun l =>
    ⟨contDiff_const.mul (hf l).1.1, (hf l).1.2.mul_left⟩
  have h1 := jeval_sum_ae hcs hlin (spos_sum f hf c).1 (fun l x => c l * f l x) hcf fun x => rfl
  have h2 : ∀ l, (fun ω : JOm => ω fun x => c l * f l x) =ᵐ[P] fun ω => c l * ω (f l) := by
    intro l
    let gl : SchwartzMap JPt ℝ := (hf l).1.2.toSchwartzMap (hf l).1.1
    have h3 := hlin (c l) 0 gl gl
    rw [zero_smul, add_zero] at h3
    have h4 := hcs gl (hf l).1.2
    have h5 := hcs (c l • gl) (hcf l).2
    filter_upwards [h3, h4, h5] with ω e3 e4 e5
    rw [e4, zero_mul, add_zero] at e3
    exact e5.symm.trans e3
  filter_upwards [h1, ae_all_iff.2 h2] with ω e1 e2
  rw [e1]
  exact Finset.sum_congr rfl fun l _ => e2 l

private lemma schar_mem {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ}
    (hcs : ∀ f : SchwartzMap JPt ℝ, HasCompactSupport (f : JPt → ℝ) →
      X f =ᵐ[P] (fun ω => ω f))
    (hexp : ∀ (f : SchwartzMap JPt ℝ) (a : ℝ), Integrable (fun ω => Real.exp (a * X f ω)) P)
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    (Rs : Submodule ℂ (Lp ℂ 2 P)) (hRc : IsClosed (Rs : Set (Lp ℂ 2 P)))
    (hRp : ∀ g, JPos g → ∀ (k : ℕ) (hk : MemLp (fun ω : JOm => ((ω g : ℝ) : ℂ) ^ k) 2 P),
      hk.toLp _ ∈ Rs)
    {g : JPt → ℝ} (hg : JPos g)
    (hm : MemLp (fun ω : JOm => Complex.exp (((ω g : ℝ) : ℂ) * Complex.I)) 2 P) :
    hm.toLp _ ∈ Rs := by
  have hpow : ∀ k : ℕ, MemLp (fun ω : JOm => ((ω g : ℝ) : ℂ) ^ k) 2 P := fun k => by
    have h1 := sP_memLp hev (List.replicate k g)
      (fun f hf => by rw [List.eq_of_mem_replicate hf]; exact hg.1)
    refine (memLp_congr_ae (Eventually.of_forall fun ω => ?_)).1 h1
    simp [sP]
  have hterm : ∀ k : ℕ, MemLp (fun ω : JOm =>
      (((ω g : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) 2 P := fun k => by
    refine (memLp_congr_ae (Eventually.of_forall fun ω => ?_)).1
      ((hpow k).const_mul (Complex.I ^ k / (k.factorial : ℂ)))
    rw [mul_pow]; ring
  have htmem : ∀ k, (hterm k).toLp _ ∈ Rs := fun k => by
    have h1 := Rs.smul_mem (Complex.I ^ k / (k.factorial : ℂ)) (hRp g hg k (hpow k))
    rw [← MemLp.toLp_const_smul] at h1
    rwa [MemLp.toLp_congr (hterm k) ((hpow k).const_smul (Complex.I ^ k / (k.factorial : ℂ)))
      (Eventually.of_forall fun ω => by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [mul_pow]; ring)]
  have hsum : ∀ n : ℕ, MemLp (fun ω : JOm => ∑ k ∈ Finset.range n,
      (((ω g : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) 2 P := fun n =>
    memLp_finsetSum _ fun k _ => hterm k
  have hexpL : ∀ a : ℝ, MemLp (fun ω : JOm => Real.exp (a * ω g)) 2 P := fun a => by
    have hmeas : Measurable fun ω : JOm => Real.exp (a * ω g) :=
      Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply g))
    rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
    refine (hexp (hg.1.2.toSchwartzMap hg.1.1) (2 * a)).congr ?_
    filter_upwards [jeval_ae hcs hg.1] with ω hω
    rw [hω, ← Real.exp_nat_mul]
    congr 1
    push_cast; ring
  have hlim := stoLp_tendsto hsum hm ((hexpL 1).add (hexpL (-1))) (fun n ω => by
      have h1 := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (((ω g : ℝ) : ℂ) * Complex.I) n
      rw [norm_sub_rev] at h1
      refine h1.trans ?_
      have h2 : ‖((ω g : ℝ) : ℂ) * Complex.I‖ = |ω g| := by simp
      rw [h2]
      have h3 : 0 ≤ ∑ k ∈ Finset.range n, |ω g| ^ k / (k.factorial : ℝ) :=
        Finset.sum_nonneg fun k _ => by positivity
      have h4 : Real.exp |ω g| ≤ Real.exp (1 * ω g) + Real.exp (-1 * ω g) := by
        rcases abs_cases (ω g) with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h, one_mul]; linarith [Real.exp_pos (-1 * ω g)]
        · rw [h, neg_one_mul]; linarith [Real.exp_pos (1 * ω g)]
      simp only [Pi.add_apply]
      linarith)
    (fun ω => by
      have h1 := (NormedSpace.expSeries_div_hasSum_exp
        (((ω g : ℝ) : ℂ) * Complex.I)).tendsto_sum_nat
      rwa [← Complex.exp_eq_exp_ℂ] at h1)
  refine hRc.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  rw [stoLp_sum (Finset.range n) hterm (hsum n) (Eventually.of_forall fun ω => rfl)]
  exact Submodule.sum_mem _ fun k _ => htmem k

private lemma scyl_mem {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ}
    (hcs : ∀ f : SchwartzMap JPt ℝ, HasCompactSupport (f : JPt → ℝ) →
      X f =ᵐ[P] (fun ω => ω f))
    (hlin : ∀ (a b : ℝ) (f g : SchwartzMap JPt ℝ),
      X (a • f + b • g) =ᵐ[P] (fun ω => a * X f ω + b * X g ω))
    (Rs : Submodule ℂ (Lp ℂ 2 P)) (hRc : IsClosed (Rs : Set (Lp ℂ 2 P)))
    (hRe : ∀ g, JPos g →
      ∀ hm : MemLp (fun ω : JOm => Complex.exp (((ω g : ℝ) : ℂ) * Complex.I)) 2 P,
        hm.toLp _ ∈ Rs)
    {G : JOm → ℂ} (hG : G ∈ JCyl) (hGm : MemLp G 2 P) : hGm.toLp G ∈ Rs := by
  have hcont : ∀ {d : ℕ} {F : (Fin d → ℝ) → ℂ} {K : Fin d → ℝ},
      (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) → Continuous F := by
    intro d F K hF
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => hF y x) ?_
    have : Continuous fun y : Fin d → ℝ => ∑ l : Fin d, K l * |y l - x l| := by fun_prop
    simpa using this.tendsto x
  obtain ⟨d, f, F, K, hf, -, hF, hGF⟩ := hG
  have hFc := hcont hF
  have : CompleteSpace Rs := hRc.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal Rs, Submodule.mem_orthogonal]
  intro u hu
  let Y : JOm → Fin d → ℝ := fun ω l => ω (f l)
  have hY : Measurable Y := Measurable.of_eval fun l => measurable_pi_apply (f l)
  have huL : MemLp u 2 P := Lp.memLp u
  have hu1 : Integrable u P := huL.integrable (by norm_num)
  have hEm : ∀ L : StrongDual ℝ (Fin d → ℝ),
      MemLp (fun ω => Complex.exp ((L (Y ω) : ℂ) * Complex.I)) 2 P := fun L => by
    refine MemLp.of_bound (C := 1) ((by fun_prop : Continuous fun x : Fin d → ℝ =>
      Complex.exp ((L x : ℂ) * Complex.I)).measurable.comp hY).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  -- orthogonality to the characters
  have hchar : ∀ L : StrongDual ℝ (Fin d → ℝ),
      ∫ ω, star (u ω) * Complex.exp ((L (Y ω) : ℂ) * Complex.I) ∂P = 0 := by
    intro L
    let c : Fin d → ℝ := fun l => L (Pi.single l 1)
    have hL : ∀ x : Fin d → ℝ, L x = ∑ l, c l * x l := fun x => by
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h1 : (Pi.single l (x l) : Fin d → ℝ) = x l • Pi.single l 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h1, map_smul, smul_eq_mul, mul_comm]
    have hae : (fun ω : JOm => Complex.exp (((ω fun x => ∑ l, c l * f l x : ℝ) : ℂ) *
        Complex.I)) =ᵐ[P] fun ω => Complex.exp ((L (Y ω) : ℂ) * Complex.I) := by
      filter_upwards [seval_sum_ae hcs hlin f hf c] with ω hω
      rw [hω, hL]
    have hm := (memLp_congr_ae hae).2 (hEm L)
    have h1 := (Submodule.mem_orthogonal' _ _).1 hu _ (hRe _ (spos_sum f hf c) hm)
    rw [MemLp.toLp_congr hm (hEm L) hae, L2.inner_def] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [(hEm L).coeFn_toLp] with ω hω
    rw [hω, RCLike.inner_apply']
    rfl
  -- the conjugate density
  have hchar' : ∀ L : StrongDual ℝ (Fin d → ℝ),
      ∫ ω, u ω * Complex.exp ((L (Y ω) : ℂ) * Complex.I) ∂P = 0 := by
    intro L
    have h1 := congrArg (starRingEnd ℂ) (hchar (-L))
    rw [← integral_conj, map_zero] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [map_mul, Complex.star_def, Complex.conj_conj, ← Complex.exp_conj]
    congr 2
    simp
  have hmulE : ∀ (w : JOm → ℂ), Integrable w P → ∀ L : StrongDual ℝ (Fin d → ℝ),
      Integrable (fun ω => w ω * Complex.exp ((L (Y ω) : ℂ) * Complex.I)) P := by
    intro w hw L
    refine hw.mono (hw.aestronglyMeasurable.mul (hEm L).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hstar : Integrable (fun ω => star (u ω)) P :=
    hu1.mono (continuous_star.comp_aestronglyMeasurable hu1.aestronglyMeasurable)
      (Eventually.of_forall fun ω => (norm_star _).le)
  have hre : ∀ L : StrongDual ℝ (Fin d → ℝ),
      ∫ ω, (((u ω).re : ℝ) : ℂ) * Complex.exp ((L (Y ω) : ℂ) * Complex.I) ∂P = 0 := by
    intro L
    have h1 : (fun ω => (((u ω).re : ℝ) : ℂ) * Complex.exp ((L (Y ω) : ℂ) * Complex.I)) =
        fun ω => (1 / 2 : ℂ) * (u ω * Complex.exp ((L (Y ω) : ℂ) * Complex.I) +
          star (u ω) * Complex.exp ((L (Y ω) : ℂ) * Complex.I)) := by
      funext ω
      rw [← add_mul, Complex.star_def, Complex.add_conj]
      push_cast; ring
    rw [h1, integral_const_mul, integral_add (hmulE _ hu1 L) (hmulE _ hstar L), hchar, hchar']
    simp
  have him : ∀ L : StrongDual ℝ (Fin d → ℝ),
      ∫ ω, (((u ω).im : ℝ) : ℂ) * Complex.exp ((L (Y ω) : ℂ) * Complex.I) ∂P = 0 := by
    intro L
    have h1 : (fun ω => (((u ω).im : ℝ) : ℂ) * Complex.exp ((L (Y ω) : ℂ) * Complex.I)) =
        fun ω => (1 / (2 * Complex.I) : ℂ) * (u ω * Complex.exp ((L (Y ω) : ℂ) * Complex.I) -
          star (u ω) * Complex.exp ((L (Y ω) : ℂ) * Complex.I)) := by
      funext ω
      rw [← sub_mul, Complex.star_def, Complex.sub_conj]
      field_simp [Complex.I_ne_zero]
      push_cast; ring
    rw [h1, integral_const_mul, integral_sub (hmulE _ hu1 L) (hmulE _ hstar L), hchar, hchar']
    simp
  -- apply the uniqueness of characteristic functions to both parts
  have hGi : ∀ ρ : JOm → ℝ, MemLp ρ 2 P → Integrable (fun ω => (ρ ω : ℂ) * F (Y ω)) P := by
    intro ρ hρ
    have h1 : MemLp (fun ω => ((ρ ω : ℝ) : ℂ)) 2 P := hρ.ofReal
    refine (h1.integrable_mul hGm).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]
    rw [hGF ω]
  have hreL : MemLp (fun ω => (u ω).re) 2 P := huL.re
  have himL : MemLp (fun ω => (u ω).im) 2 P := huL.im
  have h1 := sfourier hY (hreL.integrable (by norm_num)) hre hFc (hGi _ hreL)
  have h2 := sfourier hY (himL.integrable (by norm_num)) him hFc (hGi _ himL)
  rw [L2.inner_def]
  have h3 : ∫ ω, @inner ℂ _ _ (u ω) (hGm.toLp G ω) ∂P =
      ∫ ω, ((((u ω).re : ℝ) : ℂ) * F (Y ω) - Complex.I * ((((u ω).im : ℝ) : ℂ) * F (Y ω))) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hGm.coeFn_toLp] with ω hω
    rw [hω, RCLike.inner_apply', hGF ω]
    have h4 : (starRingEnd ℂ) (u ω) = (((u ω).re : ℝ) : ℂ) - (((u ω).im : ℝ) : ℂ) * Complex.I :=
      Complex.ext (by simp) (by simp)
    rw [h4]
    ring
  rw [h3, integral_sub (hGi _ hreL) ((hGi _ himL).const_mul _), integral_const_mul, h1, h2]
  simp

/-! ### The closed graph of `ι` in `L²(P) × H_OS` -/

/-- Closed real span of the pairs `(G, ι G)` over cylinder observables `G`. -/
private noncomputable def sgraph (P : Measure JOm) {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ι : (JOm → ℂ) → H) : Submodule ℝ (Lp ℂ 2 P × H) :=
  (Submodule.span ℝ {z | ∃ G ∈ JCyl, ∃ hG : MemLp G 2 P, z = (hG.toLp G, ι G)}).topologicalClosure

private lemma sgraph_isClosed {P : Measure JOm} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ι : (JOm → ℂ) → H) :
    IsClosed (sgraph P ι : Set (Lp ℂ 2 P × H)) := Submodule.isClosed_topologicalClosure _

private lemma sgraph_mem {P : Measure JOm} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ι : (JOm → ℂ) → H) {G : JOm → ℂ} (hG : G ∈ JCyl)
    (hGm : MemLp G 2 P) : (hGm.toLp G, ι G) ∈ sgraph P ι :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨G, hG, hGm, rfl⟩)

/-- By Cauchy-Schwarz for the reflected form, the closed graph is the graph of a contraction. -/
private lemma sgraph_norm_le {P : Measure JOm} [IsProbabilityMeasure P]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (JOm → ℂ) → H}
    (hrefl : MeasurePreserving (fun (ω : JOm) (f : JPt → ℝ) => ω (fun x => f (jrefl x))) P P)
    (hinner : ∀ G ∈ JCyl, ∀ G' ∈ JCyl, @inner ℝ H _ (ι G) (ι G') =
      (∫ ω : JOm, star (G (fun f => ω (fun x => f (jrefl x)))) * G' ω ∂P).re)
    {z : Lp ℂ 2 P × H} (hz : z ∈ sgraph P ι) : ‖z.2‖ ≤ ‖z.1‖ := by
  let Θ : Lp ℂ 2 P →ₗᵢ[ℂ] Lp ℂ 2 P := Lp.compMeasurePreservingₗᵢ ℂ _ hrefl
  have hreal : ∀ (r : ℝ) (R : Lp ℂ 2 P), r • R = (r : ℂ) • R := fun r R =>
    (algebraMap_smul ℂ r R).symm
  have hform : ∀ z ∈ Submodule.span ℝ
        {z : Lp ℂ 2 P × H | ∃ G ∈ JCyl, ∃ hG : MemLp G 2 P, z = (hG.toLp G, ι G)},
      ∀ w ∈ Submodule.span ℝ
        {z : Lp ℂ 2 P × H | ∃ G ∈ JCyl, ∃ hG : MemLp G 2 P, z = (hG.toLp G, ι G)},
      @inner ℝ H _ z.2 w.2 = (@inner ℂ _ _ (Θ z.1) w.1).re := by
    intro z hz w hw
    induction hz, hw using Submodule.span_induction₂ with
    | mem_mem z w hz hw =>
      obtain ⟨G, hG, hGm, rfl⟩ := hz
      obtain ⟨G', hG', hGm', rfl⟩ := hw
      rw [hinner G hG G' hG']
      change _ = (@inner ℂ _ _ (Lp.compMeasurePreserving _ hrefl (hGm.toLp G)) (hGm'.toLp G')).re
      rw [Lp.toLp_compMeasurePreserving, L2.inner_def]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [(hGm.comp_measurePreserving hrefl).coeFn_toLp, hGm'.coeFn_toLp] with ω e1 e2
      rw [e1, e2, RCLike.inner_apply']
      rfl
    | zero_left => simp
    | zero_right => simp
    | add_left x y w _ _ _ h1 h2 =>
      rw [Prod.snd_add, Prod.fst_add, inner_add_left, map_add, inner_add_left, Complex.add_re, h1,
        h2]
    | add_right x y w _ _ _ h1 h2 =>
      rw [Prod.snd_add, Prod.fst_add, inner_add_right, inner_add_right, Complex.add_re, h1, h2]
    | smul_left r x y _ _ h =>
      rw [Prod.smul_snd, Prod.smul_fst, real_inner_smul_left, h, hreal r x.1,
        map_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    | smul_right r x y _ _ h =>
      rw [Prod.smul_snd, Prod.smul_fst, real_inner_smul_right, h, hreal r y.1,
        inner_smul_right, Complex.re_ofReal_mul]
  have hcl : IsClosed {z : Lp ℂ 2 P × H | ‖z.2‖ ≤ ‖z.1‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal (fun z hz => ?_) hcl hz
  have h1 := hform z hz z hz
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 : (@inner ℂ _ _ (Θ z.1) z.1).re ≤ ‖z.1‖ * ‖z.1‖ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (le_of_eq ?_))
    rw [Θ.norm_map]
  change ‖z.2‖ ≤ ‖z.1‖
  exact le_of_sq_le_sq (by rw [h1, sq]; exact h2) (norm_nonneg _)

private lemma sgraph_I {P : Measure JOm} [IsProbabilityMeasure P]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (JOm → ℂ) → H} {J : H →L[ℝ] H}
    (hJ : ∀ G ∈ JCyl, J (ι G) = ι (fun ω => Complex.I * G ω))
    {z : Lp ℂ 2 P × H} (hz : z ∈ sgraph P ι) : (Complex.I • z.1, J z.2) ∈ sgraph P ι := by
  let A : (Lp ℂ 2 P × H) →L[ℝ] (Lp ℂ 2 P × H) :=
    ((Complex.I • ContinuousLinearMap.id ℂ (Lp ℂ 2 P)).restrictScalars ℝ).prodMap J
  have h1 : Submodule.span ℝ
      {z : Lp ℂ 2 P × H | ∃ G ∈ JCyl, ∃ hG : MemLp G 2 P, z = (hG.toLp G, ι G)} ≤
      (sgraph P ι).comap (A : (Lp ℂ 2 P × H) →ₗ[ℝ] (Lp ℂ 2 P × H)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨G, hG, hGm, rfl⟩
    change (Complex.I • hGm.toLp G, J (ι G)) ∈ sgraph P ι
    rw [hJ G hG, ← MemLp.toLp_const_smul]
    exact sgraph_mem ι (jcyl_const_mul hG Complex.I) (hGm.const_smul Complex.I)
  exact Submodule.topologicalClosure_minimal _ h1
    ((sgraph_isClosed ι).preimage A.continuous) hz

private lemma sgraph_list {P : Measure JOm} [IsProbabilityMeasure P]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (JOm → ℂ) → H}
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    (l : List (JPt → ℝ)) (hl : ∀ f ∈ l, JPos f) {v : H}
    (hv : Tendsto (fun n => ι (jG l n)) atTop (𝓝 v)) (hm : MemLp (sP l) 2 P) :
    (hm.toLp (sP l), v) ∈ sgraph P ι := by
  have hn : ∀ n, MemLp (jG l n) 2 P := fun n => scyl_memLp hev (jG_cyl l hl n)
  have h1 := stoLp_tendsto hn hm (hm.norm.const_mul 2) (fun n ω => by
      have h2 : ‖jG l n ω‖ ≤ ‖sP l ω‖ := by
        simp only [jG, sP, Complex.norm_real, Real.norm_eq_abs]
        exact jclip_prod_le l n fun f => ω f
      linarith [norm_sub_le (jG l n ω) (sP l ω)])
    (fun ω => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [jclip_prod_eventually l fun f => ω f] with n h2
      simp only [jG, sP, h2])
  exact (sgraph_isClosed ι).mem_of_tendsto (h1.prodMk_nhds hv)
    (Eventually.of_forall fun n => sgraph_mem ι (jG_cyl l hl n) (hn n))

/-! ### Surjectivity of an isometry that sends `p L` to the limit of the truncations -/

private lemma ssurjective {P : Measure JOm} [IsProbabilityMeasure P]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (JOm → ℂ) → H} {J : H →L[ℝ] H}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {p : List (JPt → ℝ) → W}
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    (hrefl : MeasurePreserving (fun (ω : JOm) (f : JPt → ℝ) => ω (fun x => f (jrefl x))) P P)
    (hclos : closure (ι '' JCyl) = Set.univ)
    (hinner : ∀ G ∈ JCyl, ∀ G' ∈ JCyl, @inner ℝ H _ (ι G) (ι G') =
      (∫ ω : JOm, star (G (fun f => ω (fun x => f (jrefl x)))) * G' ω ∂P).re)
    (hJ : ∀ G ∈ JCyl, J (ι G) = ι (fun ω => Complex.I * G ω))
    (hgen : ∀ Rs : Submodule ℂ (Lp ℂ 2 P), IsClosed (Rs : Set (Lp ℂ 2 P)) →
      (∀ L, JOrd L → ∀ hm : MemLp (sP L) 2 P, hm.toLp (sP L) ∈ Rs) →
      ∀ G ∈ JCyl, ∀ hGm : MemLp G 2 P, hGm.toLp G ∈ Rs)
    (j : W →L[ℝ] H) (hj1 : ∀ u v : W, @inner ℝ H _ (j u) (j v) = (@inner ℂ W _ u v).re)
    (hj2 : ∀ u : W, j (Complex.I • u) = J (j u))
    (hjp : ∀ L, JOrd L → Tendsto (fun n => ι (jG L n)) atTop (𝓝 (j (p L)))) :
    Function.Surjective j := by
  have hnorm : ∀ u, ‖j u‖ = ‖u‖ := fun u => by
    have h1 := hj1 u u
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 : (@inner ℂ W _ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
    rw [h2] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
  have hsplit : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (c : ℂ) (x : E),
      c • x = c.re • x + c.im • (Complex.I • x) := by
    intro E _ _ c x
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul]
    rfl
  let Rs : Submodule ℂ (Lp ℂ 2 P) :=
    { carrier := {R | ∃ u : W, (R, j u) ∈ sgraph P ι}
      zero_mem' := ⟨0, by rw [map_zero]; exact Submodule.zero_mem _⟩
      add_mem' := by
        rintro R R' ⟨u, hu⟩ ⟨u', hu'⟩
        exact ⟨u + u', by rw [map_add]; exact Submodule.add_mem _ hu hu'⟩
      smul_mem' := by
        rintro c R ⟨u, hu⟩
        refine ⟨c • u, ?_⟩
        rw [hsplit c R, hsplit c u, map_add, map_smul, map_smul, hj2]
        exact Submodule.add_mem _ (Submodule.smul_mem _ c.re hu)
          (Submodule.smul_mem _ c.im (sgraph_I hJ hu)) }
  have hRc : IsClosed (Rs : Set (Lp ℂ 2 P)) := by
    refine IsSeqClosed.isClosed fun R R0 hR hlim => ?_
    choose u hu using hR
    have hle : ∀ m n, ‖u m - u n‖ ≤ ‖R m - R n‖ := fun m n => by
      rw [← hnorm, map_sub]
      exact sgraph_norm_le hrefl hinner (Submodule.sub_mem _ (hu m) (hu n))
    have hcau : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
      refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
      rw [dist_eq_norm, dist_eq_norm]
      exact hle m n
    obtain ⟨u0, hu0⟩ := cauchySeq_tendsto_of_complete hcau
    exact ⟨u0, (sgraph_isClosed ι).mem_of_tendsto
      (hlim.prodMk_nhds ((j.continuous.tendsto _).comp hu0)) (Eventually.of_forall hu)⟩
  have hRo : ∀ L, JOrd L → ∀ hm : MemLp (sP L) 2 P, hm.toLp (sP L) ∈ Rs := fun L hL hm =>
    ⟨p L, sgraph_list hev L hL.1 (hjp L hL) hm⟩
  have hcyl : ι '' JCyl ⊆ Set.range j := by
    rintro _ ⟨G, hG, rfl⟩
    have hGm := scyl_memLp hev hG
    obtain ⟨u, hu⟩ := hgen Rs hRc hRo G hG hGm
    have h1 := sgraph_norm_le hrefl hinner (Submodule.sub_mem _ hu (sgraph_mem ι hG hGm))
    simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, norm_le_zero_iff] at h1
    exact ⟨u, sub_eq_zero.1 h1⟩
  have hrange : IsClosed (Set.range j) :=
    (AddMonoidHomClass.isometry_of_norm j hnorm).isClosedEmbedding.isClosed_range
  have h1 := closure_minimal hcyl hrange
  rw [hclos] at h1
  exact fun h => h1 (Set.mem_univ h)

/-! ### The embedding, with its values on all ordered products -/

/-- The embedding of Step 6', which also records that `j (p L)` is the limit of the truncated
ordered products for every ordered list `L`. -/
private lemma sembedding {P : Measure JOm} [IsProbabilityMeasure P]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : (JOm → ℂ) → H} {S : ℝ → (H →L[ℝ] H)} {J : H →L[ℝ] H} {V : ℝ × ℝ → (H →L[ℝ] H)}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {R : ℝ → (W →L[ℂ] W)} {U : ℝ × ℝ → (W →L[ℂ] W)} {p : List (JPt → ℝ) → W}
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    (hrefl : MeasurePreserving (fun (ω : JOm) (f : JPt → ℝ) => ω (fun x => f (jrefl x))) P P)
    (hinner : ∀ G ∈ JCyl, ∀ G' ∈ JCyl, @inner ℝ H _ (ι G) (ι G') =
      (∫ ω : JOm, star (G (fun f => ω (fun x => f (jrefl x)))) * G' ω ∂P).re)
    (hS : ∀ t : ℝ, 0 ≤ t → ∀ G ∈ JCyl,
      S t (ι G) = ι (fun ω => G (fun f => ω (fun x => f (jtrans (0, 0, t) x)))))
    (hJ : ∀ G ∈ JCyl, J (ι G) = ι (fun ω => Complex.I * G ω))
    (hJJ : ∀ u, J (J u) = -u)
    (hJi : ∀ u v, @inner ℝ H _ (J u) (J v) = @inner ℝ H _ u v)
    (hV : ∀ a : ℝ × ℝ, ∀ G ∈ JCyl,
      V a (ι G) = ι (fun ω => G (fun f => ω (fun x => f (jtrans (a.1, a.2, 0) x)))))
    (hdense : closure (Submodule.span ℂ {v : W | ∃ L, JOrd L ∧ v = p L} : Set W) = Set.univ)
    (hgram : ∀ L₁ L₂, JOrd L₁ → JOrd L₂ → @inner ℂ W _ (p L₁) (p L₂) = ((jM P L₁ L₂ : ℝ) : ℂ))
    (hR : ∀ t : ℝ, 0 ≤ t → ∀ L, JOrd L →
      R t (p L) = p (L.map (fun f x => f (jtrans (0, 0, t) x))))
    (hU : ∀ (a : ℝ × ℝ) L, JOrd L →
      U a (p L) = p (L.map (fun f x => f (jtrans (a.1, a.2, 0) x)))) :
    ∃ j : W →L[ℝ] H,
      (∀ u v : W, @inner ℝ H _ (j u) (j v) = (@inner ℂ W _ u v).re) ∧
      (∀ u : W, j (Complex.I • u) = J (j u)) ∧
      j (p []) = ι (fun _ => (1 : ℂ)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u : W, j (R t u) = S t (j u)) ∧
      (∀ (a : ℝ × ℝ) (u : W), j (U a u) = V a (j u)) ∧
      (∀ f, JPos f → j (p [f] - (((∫ ω : JOm, ω f ∂P : ℝ) : ℂ)) • p []) =
        ι (fun ω => ((ω f - ∫ ω' : JOm, ω' f ∂P : ℝ) : ℂ))) ∧
      ∀ L, JOrd L → Tendsto (fun n => ι (jG L n)) atTop (𝓝 (j (p L))) := by
  have hex : ∀ l : List (JPt → ℝ), (∀ f ∈ l, JPos f) →
      ∃ v : H, Tendsto (fun n => ι (jG l n)) atTop (𝓝 v) := fun l hl =>
    jlimit_exists hev hinner l hl
  choose! v hv using hex
  have hvv : ∀ l₁ l₂, (∀ f ∈ l₁, JPos f) → (∀ f ∈ l₂, JPos f) →
      @inner ℝ H _ (v l₁) (v l₂) = jM P l₁ l₂ := fun l₁ l₂ h1 h2 =>
    tendsto_nhds_unique ((hv l₁ h1).inner (hv l₂ h2))
      (jinner_tendsto_diag hev hinner l₁ l₂ h1 h2)
  have hvJ : ∀ l, (∀ f ∈ l, JPos f) →
      Tendsto (fun n => ι (fun ω => Complex.I * jG l n ω)) atTop (𝓝 (J (v l))) := fun l hl =>
    ((J.continuous.tendsto _).comp (hv l hl)).congr fun n => hJ _ (jG_cyl l hl n)
  have hJv : ∀ l₁ l₂, (∀ f ∈ l₁, JPos f) → (∀ f ∈ l₂, JPos f) →
      @inner ℝ H _ (J (v l₁)) (v l₂) = 0 := fun l₁ l₂ h1 h2 => by
    refine tendsto_nhds_unique ((hvJ l₁ h1).inner (hv l₂ h2)) (tendsto_const_nhds.congr fun n => ?_)
    rw [hinner _ (jcyl_const_mul (jG_cyl l₁ h1 n) Complex.I) _ (jG_cyl l₂ h2 n)]
    have h3 : (fun ω : JOm => star (Complex.I * jG l₁ n (fun f => ω (fun x => f (jrefl x)))) *
        jG l₂ n ω) = fun ω : JOm => -Complex.I *
        ((((l₁.map fun f => jclip n (ω (fun x => f (jrefl x)))).prod *
          (l₂.map fun f => jclip n (ω f)).prod : ℝ)) : ℂ) := by
      funext ω
      simp only [jG, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_mul]
      ring
    rw [h3, integral_const_mul, integral_complex_ofReal]
    simp
  -- generators `p L` and `I • p L` of `W` as a real space
  let κ := {L : List (JPt → ℝ) // JOrd L} ⊕ {L : List (JPt → ℝ) // JOrd L}
  let φ : κ → W := Sum.elim (fun L => p L.1) (fun L => Complex.I • p L.1)
  let ψ : κ → H := Sum.elim (fun L => v L.1) (fun L => J (v L.1))
  have hd : Dense (Submodule.span ℝ (Set.range φ) : Set W) := by
    refine (dense_iff_closure_eq.2 hdense).mono fun u hu => ?_
    have hI : ∀ u ∈ Submodule.span ℝ (Set.range φ),
        Complex.I • u ∈ Submodule.span ℝ (Set.range φ) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨L | L, rfl⟩ := hx
        · exact Submodule.subset_span ⟨Sum.inr L, rfl⟩
        · have h1 : Complex.I • φ (Sum.inr L) = -φ (Sum.inl L) := by
            simp only [φ, Sum.elim_inr, Sum.elim_inl, smul_smul, Complex.I_mul_I, neg_one_smul]
          rw [h1]
          exact Submodule.neg_mem _ (Submodule.subset_span ⟨Sum.inl L, rfl⟩)
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx
    have hu' : u ∈ Submodule.span ℂ {v : W | ∃ L, JOrd L ∧ v = p L} := hu
    change u ∈ Submodule.span ℝ (Set.range φ)
    clear hu
    induction hu' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨L, hL, rfl⟩ := hx
      exact Submodule.subset_span ⟨Sum.inl ⟨L, hL⟩, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have h1 : a • x = a.re • x + a.im • (Complex.I • x) := by
        conv_lhs => rw [← Complex.re_add_im a]
        rw [add_smul, mul_smul]
        rfl
      rw [h1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ (hI _ hx))
  let : InnerProductSpace ℝ W := InnerProductSpace.complexToReal
  have hre : ∀ u w : W, @inner ℝ W _ u w = (@inner ℂ W _ u w).re := fun u w => rfl
  obtain ⟨j, hj1, hj2⟩ := jgram φ ψ hd (by
    rintro (L | L) (L' | L')
    · simp only [φ, ψ, Sum.elim_inl]
      rw [hvv _ _ L.2.1 L'.2.1, hre, hgram _ _ L.2 L'.2, Complex.ofReal_re]
    · simp only [φ, ψ, Sum.elim_inl, Sum.elim_inr]
      rw [real_inner_comm, hJv _ _ L'.2.1 L.2.1, hre, inner_smul_right, hgram _ _ L.2 L'.2]
      simp
    · simp only [φ, ψ, Sum.elim_inl, Sum.elim_inr]
      rw [hJv _ _ L.2.1 L'.2.1, hre, inner_smul_left, hgram _ _ L.2 L'.2]
      simp
    · simp only [φ, ψ, Sum.elim_inr]
      rw [hJi, hvv _ _ L.2.1 L'.2.1, hre, inner_smul_left, inner_smul_right, hgram _ _ L.2 L'.2]
      simp)
  have hjp : ∀ L, JOrd L → j (p L) = v L := fun L hL => hj2 (Sum.inl ⟨L, hL⟩)
  have hjIp : ∀ L, JOrd L → j (Complex.I • p L) = J (v L) := fun L hL => hj2 (Sum.inr ⟨L, hL⟩)
  have hvnil : v [] = ι (fun _ => (1 : ℂ)) := by
    refine tendsto_nhds_unique (hv [] (by simp)) (tendsto_const_nhds.congr fun n => ?_)
    congr 1
  have hjI : ∀ u : W, j (Complex.I • u) = J (j u) := by
    have heq : j.comp ((Complex.I • ContinuousLinearMap.id ℂ W).restrictScalars ℝ) =
        J.comp j := by
      refine ContinuousLinearMap.ext_on hd ?_
      rintro _ ⟨L | L, rfl⟩
      · change j (Complex.I • p L.1) = J (j (p L.1))
        rw [hjIp _ L.2, hjp _ L.2]
      · change j (Complex.I • (Complex.I • p L.1)) = J (j (Complex.I • p L.1))
        rw [hjIp _ L.2, hJJ, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, hjp _ L.2]
    exact fun u => DFunLike.congr_fun heq u
  -- a shift intertwined on the generators is intertwined everywhere
  have hintertwine : ∀ (a : JPt), 0 ≤ a.2.2 → ∀ (T : H →L[ℝ] H) (A : W →L[ℂ] W),
      (∀ G ∈ JCyl, T (ι G) = ι (fun ω => G (fun f => ω (fun x => f (jtrans a x))))) →
      (∀ L, JOrd L → A (p L) = p (L.map (fun f x => f (jtrans a x)))) →
      ∀ u, j (A u) = T (j u) := by
    intro a ha T A hT hA
    have hTv : ∀ L, JOrd L → T (v L) = v (L.map (fun f x => f (jtrans a x))) := fun L hL => by
      refine tendsto_nhds_unique ((T.continuous.tendsto _).comp (hv L hL.1))
        ((hv _ (jord_shift hL a ha).1).congr fun n => ?_)
      simp only [Function.comp]
      rw [hT _ (jG_cyl L hL.1 n)]
      congr 1
      funext ω
      simp only [jG, List.map_map, Function.comp_def]
    have hTJv : ∀ L, JOrd L → T (J (v L)) = J (v (L.map (fun f x => f (jtrans a x)))) :=
        fun L hL => by
      refine tendsto_nhds_unique ((T.continuous.tendsto _).comp (hvJ L hL.1))
        ((hvJ _ (jord_shift hL a ha).1).congr fun n => ?_)
      simp only [Function.comp]
      rw [hT _ (jcyl_const_mul (jG_cyl L hL.1 n) Complex.I)]
      congr 1
      funext ω
      simp only [jG, List.map_map, Function.comp_def]
    have heq : j.comp (A.restrictScalars ℝ) = T.comp j := by
      refine ContinuousLinearMap.ext_on hd ?_
      rintro _ ⟨L | L, rfl⟩
      · change j (A (p L.1)) = T (j (p L.1))
        rw [hA _ L.2, hjp _ L.2, hjp _ (jord_shift L.2 a ha), hTv _ L.2]
      · change j (A (Complex.I • p L.1)) = T (j (Complex.I • p L.1))
        rw [map_smul, hA _ L.2, hjIp _ L.2, hjIp _ (jord_shift L.2 a ha), hTJv _ L.2]
    exact fun u => DFunLike.congr_fun heq u
  refine ⟨j, fun u w => (hj1 u w).trans (hre u w), hjI, by rw [hjp _ jord_nil, hvnil],
    fun t ht => hintertwine (0, 0, t) ht (S t) (R t) (hS t ht) (hR t ht),
    fun a => hintertwine (a.1, a.2, 0) le_rfl (V a) (U a) (hV a) (hU a), fun f hf => ?_,
    fun L hL => by rw [hjp L hL]; exact hv L hL.1⟩
  -- the centered linear cylinder: compare two elements of the closed graph over the same function
  set μ : ℝ := ∫ ω : JOm, ω f ∂P with hμ
  have hlin : (fun ω : JOm => ((ω f - μ : ℝ) : ℂ)) ∈ JCyl :=
    jcyl_single hf (fun r => ((r - μ : ℝ) : ℂ)) 1 zero_le_one fun x y => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul]
      simp
  have hsingle : ∀ g ∈ [f], JPos g := by simpa using hf
  have hnil : ∀ g ∈ ([] : List (JPt → ℝ)), JPos g := by simp
  have hm1 := sP_memLp hev [f] fun g hg => (hsingle g hg).1
  have hm0 := sP_memLp hev [] fun g hg => (hnil g hg).1
  have hmL := scyl_memLp hev hlin
  have h1 := Submodule.sub_mem _ (Submodule.sub_mem _ (sgraph_list hev [f] hsingle (hv _ hsingle) hm1)
    (Submodule.smul_mem _ μ (sgraph_list hev [] hnil (hv _ hnil) hm0))) (sgraph_mem ι hlin hmL)
  have h2 := sgraph_norm_le hrefl hinner h1
  have h3 : hm1.toLp (sP [f]) - μ • hm0.toLp (sP []) - hmL.toLp _ = 0 := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_sub, ← MemLp.toLp_sub]
    refine (MemLp.toLp_congr _ MemLp.zero (Eventually.of_forall fun ω => ?_)).trans
      (MemLp.toLp_zero _)
    simp [sP]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd] at h2
  rw [h3, norm_zero, norm_le_zero_iff, sub_eq_zero] at h2
  have h4 : ((μ : ℝ) : ℂ) • p [] = μ • p [] := rfl
  rw [h4, map_sub, map_smul, hjp _ (jord_single hf), hjp _ jord_nil]
  exact h2

/-! ### Main theorem -/

/-- **Section 5.1, Step 6'' (Isometric bijection `j : H_W →L[ℝ] H_OS` with `Function.Surjective j`,
proving `H = 𝓗 = H_OS` as in Section 5.1, TeX P984–1009).**
Takes ONLY Part I of Theorem F, Step 1 (`J, V`), and `W9` for `p_ord` (exact premises of Step `6'`
plus `closure (ι '' 𝒜_cyl) = Set.univ` from Part I of Theorem F), and constructs an `ℝ`-linear
isometry `j : H_W →L[ℝ] H_OS` satisfying all clauses of Step `6'` AND `Function.Surjective j`! -/
theorem sec5_step6p_isometric_equiv_HW_eq_HOS_proof
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (J : H_OS →L[ℝ] H_OS)
    (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS))
    (H_W : Type) [NormedAddCommGroup H_W] [InnerProductSpace ℂ H_W] [CompleteSpace H_W]
    (R_t : ℝ → (H_W →L[ℂ] H_W))
    (U_sp : ℝ × ℝ → (H_W →L[ℂ] H_W))
    (p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H_W) :
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let IsOrderedList : List ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun L =>
      (∀ f ∈ L, IsPosTest f) ∧
      ∀ (i j_idx : Fin L.length), i < j_idx →
        ∀ x ∈ tsupport (L.get i), ∀ y ∈ tsupport (L.get j_idx), x.2.2 < y.2.2
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
        (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
        (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
        ∀ ω, G ω = F (fun l => ω (f l))}
    let oneVec : H_OS := ι (fun _ => (1 : ℂ))
    let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
    -- Part I of Theorem F + Step 1 (J, V)
    (∀ f, AEMeasurable (X_bar f) P) →
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
    (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) →
    (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
          C_proxy * I_cont (fun x => |f x|) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi ϑ P P →
    closure (ι '' 𝒜_cyl) = Set.univ →
    (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) →
    (∀ G ∈ 𝒜_cyl, J (ι G) = ι (fun ω => Complex.I * G ω)) →
    (∀ u : H_OS, J (J u) = -u) →
    (∀ u v : H_OS, @inner ℝ H_OS _ (J u) (J v) = @inner ℝ H_OS _ u v) →
    (∀ (a : ℝ × ℝ), ∀ G ∈ 𝒜_cyl, V a (ι G) = ι (fun ω => G (transΩ (a.1, a.2, 0) ω))) →
    -- W9 clauses
    closure (Submodule.span ℂ {v : H_W | ∃ L, IsOrderedList L ∧ v = p_ord L} : Set H_W) = Set.univ →
    (∀ L₁ L₂, IsOrderedList L₁ → IsOrderedList L₂ →
      @inner ℂ H_W _ (p_ord L₁) (p_ord L₂) =
        ((∫ ω, (L₁.map (fun f => ω (fun x => f (refl3 x)))).prod *
               (L₂.map (fun g => ω g)).prod ∂P : ℝ) : ℂ)) →
    (∀ t : ℝ, 0 ≤ t → ∀ L, IsOrderedList L →
      R_t t (p_ord L) = p_ord (L.map (fun f x => f (trans3 (0, 0, t) x)))) →
    (∀ (a : ℝ × ℝ) (L : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L →
      U_sp a (p_ord L) = p_ord (L.map (fun f x => f (trans3 (a.1, a.2, 0) x)))) →
    -- Conclusion: isometric bijection j : H_W ->L[ℝ] H_OS with Function.Surjective j!
    ∃ j : H_W →L[ℝ] H_OS,
      (∀ u v : H_W, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H_W _ u v).re) ∧
      (∀ u : H_W, j (Complex.I • u) = J (j u)) ∧
      j (p_ord []) = oneVec ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u : H_W, j (R_t t u) = S_semi t (j u)) ∧
      (∀ (a : ℝ × ℝ) (u : H_W), j (U_sp a u) = V a (j u)) ∧
      (∀ f, IsPosTest f →
        j (p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • p_ord []) = ι (linCentered f)) ∧
      Function.Surjective j := by
  intro K_cont I_cont IsTest IsPosTest IsOrderedList refl3 trans3 ϑ transΩ τ 𝒜_cyl oneVec
    linCentered hmeas hcs hlin hpart hϑ hclos hinner hS hJ hJJ hJi hV hdense hgram hR hU
  have hpart' := hpart
  obtain ⟨C_proxy, C_var, c_mean, -, -, hF⟩ := hpart'
  have hexp : ∀ (f : SchwartzMap JPt ℝ) (a : ℝ),
      Integrable (fun ω => Real.exp (a * X_bar f ω)) P := fun f => (hF f).1
  have hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal,
      MemLp (fun ω : JOm => ω f) (p : ENNReal) P := fun f hf p => jeval_memLp hcs hexp hf p
  obtain ⟨C_q, -, -, -, hCq, -, -, -, hLq, -, -⟩ :=
    sec5_step2_moment_growth_and_os_linear_growth_from_F_proof Δ hΔ P X_bar hmeas hlin hpart
  obtain ⟨j, h1, h2, h3, h4, h5, h6, h7⟩ :=
    sembedding hev hϑ hinner hS hJ hJJ hJi hV hdense hgram hR hU
  refine ⟨j, h1, h2, h3, h4, h5, h6, ssurjective hev hϑ hclos hinner hJ ?_ j h1 h2 h7⟩
  intro Rs hRc hRo G hG hGm
  exact scyl_mem hcs hlin Rs hRc (fun g hg hm => schar_mem hcs hexp hev Rs hRc
    (fun g hg k hk => spow_mem Δ hΔ hCq hcs hlin hev hLq Rs hRc hRo hg k hk) hg hm) hG hGm

end IsingStableParticles.Proofs
