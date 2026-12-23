-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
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
# Section 5 Step 1 (`J`, `V` on `H_OS`) & Section 2 Theorem 2.1 Lévy Continuity Hypotheses

Two standalone theorems directly from the Part I clauses of Theorem F:

1. `sec5_step1_complex_structure_and_spatial_translations_on_HOS_proof`:
 Constructs the orthogonal complex structure `J : H_OS →L[ℝ] H_OS` (`J² = -1`,
 `J (ι G) = ι (i · G)` on `𝒜_cyl`, commuting with `S_semi t`) and the strongly continuous
 orthogonal spatial translation group `V : ℝ × ℝ → (H_OS →L[ℝ] H_OS)`
 (`V a (ι G) = ι (G ∘ transΩ (a.1, a.2, 0))`, commuting with `S_semi t` and `J`, fixing
 `oneVec`).
2. `sec2_thm21_schwartz_levy_continuity_hypotheses_proof`:
 Verifies the hypotheses of `[Biermé–Durieu–Wang, arXiv:1706.09326, Theorem 2.3]`: each lattice
 field `smearSchwartz k · σ` is a continuous linear functional on `SchwartzMap (ℝ × ℝ × ℝ) ℝ`
 measurable in `σ`, the lattice characteristic functionals converge pointwise to
 `L(f) = ∫ exp(i X_bar(f)) ∂P`, `‖L f - 1‖ ≤ C (√(∫ f²) + ∫ |f|)`, and `L` is continuous at `0`.
-/

/-! ### Part A: Extending an inner-product-preserving map from a dense image on a real Hilbert space -/

section HilbertExtension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `T₀ : α → α` preserves a subset `D ⊆ α` whose image `ι '' D` is dense in a real Hilbert
space `H`, and preserves real inner products on `ι '' D`, then `T₀` extends uniquely to a
continuous linear isometry `T : H →L[ℝ] H` with `T (ι x) = ι (T₀ x)` for all `x ∈ D` and
`⟪T u, T v⟫ = ⟪u, v⟫` for all `u, v ∈ H`. No linearity or injectivity of `ι` is assumed. -/
private lemma extend_isometry_from_dense_image {α : Type*} (D : Set α) (ι : α → H)
    (hdense : closure (ι '' D) = Set.univ) (T₀ : α → α)
    (_hD : ∀ x ∈ D, T₀ x ∈ D)
    (hinner : ∀ x ∈ D, ∀ y ∈ D, @inner ℝ H _ (ι (T₀ x)) (ι (T₀ y)) = @inner ℝ H _ (ι x) (ι y)) :
    ∃ T : H →L[ℝ] H,
      (∀ x ∈ D, T (ι x) = ι (T₀ x)) ∧
      (∀ u v : H, @inner ℝ H _ (T u) (T v) = @inner ℝ H _ u v) := by
  let E : Submodule ℝ H := Submodule.span ℝ (ι '' D)
  have hE_dense : Dense (E : Set H) := by
    rw [dense_iff_closure_eq]
    refine Set.eq_univ_of_univ_subset ?_
    rw [← hdense]
    exact closure_mono Submodule.subset_span
  -- Norm preservation on finite linear combinations indexed by `D`
  have hnorm_sum : ∀ (c : ↥D →₀ ℝ),
      ‖Finsupp.linearCombination ℝ (fun x : ↥D => ι (T₀ x.1)) c‖ =
        ‖Finsupp.linearCombination ℝ (fun x : ↥D => ι x.1) c‖ := by
    intro c
    have hsq : ∀ (f : ↥D → H),
        ‖Finsupp.linearCombination ℝ f c‖ ^ 2 =
          ∑ x ∈ c.support, ∑ y ∈ c.support, c x * c y * @inner ℝ H _ (f x) (f y) := by
      intro f
      rw [Finsupp.linearCombination_apply, Finsupp.sum, ← real_inner_self_eq_norm_sq,
        sum_inner]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
    have heq_sq : ‖Finsupp.linearCombination ℝ (fun x : ↥D => ι (T₀ x.1)) c‖ ^ 2 =
        ‖Finsupp.linearCombination ℝ (fun x : ↥D => ι x.1) c‖ ^ 2 := by
      rw [hsq, hsq]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hinner x.1 x.2 y.1 y.2]
    have h1 := norm_nonneg (Finsupp.linearCombination ℝ (fun x : ↥D => ι (T₀ x.1)) c)
    have h2 := norm_nonneg (Finsupp.linearCombination ℝ (fun x : ↥D => ι x.1) c)
    nlinarith
  -- Every element of `E` is in the range of `Finsupp.linearCombination ℝ (fun x : ↥D => ι x.1)`
  have hmem_range : ∀ u : E, ∃ c : ↥D →₀ ℝ,
      Finsupp.linearCombination ℝ (fun x : ↥D => ι x.1) c = u.1 := by
    intro ⟨u, hu⟩
    have hspan_eq : Submodule.span ℝ (Set.range (fun x : ↥D => ι x.1)) = E := by
      congr 1; ext y; simp [Set.mem_image, Set.mem_range]
    rw [← hspan_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hu
    obtain ⟨c, hc⟩ := hu
    exact ⟨c, by rw [Finsupp.linearCombination_apply]; exact hc⟩
  -- Well-definedness: equal combinations in `H` have equal images under `T₀`
  have hwelldef : ∀ c₁ c₂ : ↥D →₀ ℝ,
      Finsupp.linearCombination ℝ (fun x : ↥D => ι x.1) c₁ =
        Finsupp.linearCombination ℝ (fun x : ↥D => ι x.1) c₂ →
      Finsupp.linearCombination ℝ (fun x : ↥D => ι (T₀ x.1)) c₁ =
        Finsupp.linearCombination ℝ (fun x : ↥D => ι (T₀ x.1)) c₂ := by
    intro c₁ c₂ h
    have h0 : ‖Finsupp.linearCombination ℝ (fun x : ↥D => ι (T₀ x.1)) (c₁ - c₂)‖ = 0 := by
      rw [hnorm_sum (c₁ - c₂), map_sub, h, sub_self, norm_zero]
    rw [map_sub, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  -- Define linear isometry on `E`
  choose rep hrep using hmem_range
  let T_fun : E → H := fun u => Finsupp.linearCombination ℝ (fun x : ↥D => ι (T₀ x.1)) (rep u)
  have hT_eq : ∀ (u : E) (c : ↥D →₀ ℝ),
      Finsupp.linearCombination ℝ (fun x : ↥D => ι x.1) c = u.1 →
      T_fun u = Finsupp.linearCombination ℝ (fun x : ↥D => ι (T₀ x.1)) c := fun u c hc =>
    hwelldef (rep u) c ((hrep u).trans hc.symm)
  let T_lin : E →ₗ[ℝ] H :=
    { toFun := T_fun
      map_add' := fun u v => by
        rw [hT_eq (u + v) (rep u + rep v) (by rw [map_add, hrep u, hrep v]; rfl), map_add]
      map_smul' := fun r u => by
        rw [hT_eq (r • u) (r • rep u) (by rw [map_smul, hrep u]; rfl), map_smul]
        rfl }
  have hT_norm : ∀ u : E, ‖T_lin u‖ = ‖u‖ := fun u => by
    change ‖T_fun u‖ = ‖u.1‖
    rw [← hrep u]
    exact hnorm_sum (rep u)
  let T_cont : E →L[ℝ] H := T_lin.mkContinuous 1 (fun u => by rw [one_mul, hT_norm u])
  -- Extend from dense subspace `E` to all of `H` via `ContinuousLinearMap.extend`
  let incl : E →L[ℝ] H := E.subtypeL
  have hd_range : DenseRange incl := by
    rw [DenseRange]
    have hEq : Set.range incl = (E : Set H) := by ext x; simp [incl]
    rw [hEq]; exact hE_dense
  have hui : IsUniformInducing incl :=
    Isometry.isUniformInducing (fun _ _ => rfl)
  let T : H →L[ℝ] H := T_cont.extend incl
  have hT_on_E : ∀ u : E, T u.1 = T_cont u := fun u =>
    T_cont.extend_eq hd_range hui u
  have hT_on_D : ∀ x ∈ D, T (ι x) = ι (T₀ x) := by
    intro x hx
    let u : E := ⟨ι x, Submodule.subset_span ⟨x, hx, rfl⟩⟩
    have hu : T (ι x) = T_cont u := hT_on_E u
    rw [hu]
    change T_fun u = ι (T₀ x)
    rw [hT_eq u (Finsupp.single ⟨x, hx⟩ 1) (by simp [u])]
    simp
  have hT_norm_all : ∀ u : H, ‖T u‖ = ‖u‖ := by
    intro u
    have hclosed : IsClosed {w : H | ‖T w‖ = ‖w‖} :=
      isClosed_eq (T.continuous.norm) continuous_norm
    have hsub : (E : Set H) ⊆ {w : H | ‖T w‖ = ‖w‖} := fun w hw => by
      change ‖T w‖ = ‖w‖
      have := hT_on_E ⟨w, hw⟩
      rw [this]
      exact hT_norm ⟨w, hw⟩
    have huniv : {w : H | ‖T w‖ = ‖w‖} = Set.univ :=
      Set.eq_univ_of_univ_subset (by rw [← hE_dense.closure_eq]; exact closure_minimal hsub hclosed)
    exact (Set.eq_univ_iff_forall.mp huniv) u
  have hT_inner : ∀ u v : H, @inner ℝ H _ (T u) (T v) = @inner ℝ H _ u v := by
    intro u v
    have h1 := hT_norm_all (u + v)
    have h2 := hT_norm_all u
    have h3 := hT_norm_all v
    have hp1 : ‖T u + T v‖ ^ 2 = ‖T u‖ ^ 2 + 2 * @inner ℝ H _ (T u) (T v) + ‖T v‖ ^ 2 :=
      norm_add_sq_real (T u) (T v)
    have hp2 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * @inner ℝ H _ u v + ‖v‖ ^ 2 :=
      norm_add_sq_real u v
    rw [← map_add] at hp1
    rw [h1, h2, h3] at hp1
    linarith
  exact ⟨T, hT_on_D, hT_inner⟩

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Two continuous maps from `H` to `H` that agree on a dense set `S` agree everywhere. -/
private lemma eq_of_eq_on_dense {f g : H → H} (hf : Continuous f) (hg : Continuous g)
    {S : Set H} (hS : closure S = Set.univ) (heq : ∀ u ∈ S, f u = g u) :
    ∀ u : H, f u = g u := by
  have hclosed : IsClosed {u : H | f u = g u} := isClosed_eq hf hg
  have huniv : {u : H | f u = g u} = Set.univ :=
    Set.eq_univ_of_univ_subset (by rw [← hS]; exact closure_minimal heq hclosed)
  exact Set.eq_univ_iff_forall.mp huniv

end HilbertExtension

/-! ### Part B: Shared lattice weight & Schwartz decay helpers -/

section WeightHelpers

private noncomputable def w11_len (x : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)

private noncomputable def w11_wt (x : ℝ × ℝ × ℝ) : ℝ := (1 + w11_len x) ^ (-(4 : ℝ))

private noncomputable def w11_pt (R : ℕ) (i : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ :=
  ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))

private def w11_box (r : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (0 - (r : ℤ)) (0 + (r : ℤ)) ×ˢ
    Finset.Icc (0 - (r : ℤ)) (0 + (r : ℤ)) ×ˢ
    Finset.Icc (0 - (r : ℤ)) (0 + (r : ℤ))

private noncomputable def w11_semi4 : Seminorm ℝ (SchwartzMap (ℝ × ℝ × ℝ) ℝ) :=
  (Finset.Iic ((4, 0) : ℕ × ℕ)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2

private lemma w11_len_nonneg (x : ℝ × ℝ × ℝ) : 0 ≤ w11_len x := Real.sqrt_nonneg _

private lemma w11_one_add_len_pos (x : ℝ × ℝ × ℝ) : 0 < 1 + w11_len x := by
  linarith [w11_len_nonneg x]

private lemma w11_wt_pos (x : ℝ × ℝ × ℝ) : 0 < w11_wt x :=
  Real.rpow_pos_of_pos (w11_one_add_len_pos x) _

private lemma w11_wt_le_one (x : ℝ × ℝ × ℝ) : w11_wt x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [w11_len_nonneg x]) (by norm_num)

private lemma w11_abs_le_len (x : ℝ × ℝ × ℝ) :
    |x.1| ≤ w11_len x ∧ |x.2.1| ≤ w11_len x ∧ |x.2.2| ≤ w11_len x := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [w11_len]
    apply Real.abs_le_sqrt
    nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2]

private lemma w11_len_le_two_norm (x : ℝ × ℝ × ℝ) : w11_len x ≤ 2 * ‖x‖ := by
  have h1 : |x.1| ≤ ‖x‖ := le_max_left _ _
  have h2 : |x.2.1| ≤ ‖x‖ := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : |x.2.2| ≤ ‖x‖ := (le_max_right _ _).trans (le_max_right _ _)
  rw [w11_len]
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2,
    sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2,
    sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2, sq_nonneg ‖x‖]

private lemma w11_schwartz_abs_le_semi4 (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (x : ℝ × ℝ × ℝ) :
    |f x| ≤ 256 * w11_semi4 f * w11_wt x := by
  have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, 0)) (k := 4) (n := 0)
    le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  have hwt : w11_wt x = ((1 + w11_len x) ^ 4)⁻¹ := by
    rw [w11_wt, Real.rpow_neg (w11_one_add_len_pos x).le]; norm_cast
  rw [hwt, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (w11_one_add_len_pos x) 4)]
  have h2 : (1 + w11_len x) ^ 4 ≤ (2 * (1 + ‖x‖)) ^ 4 :=
    pow_le_pow_left₀ (w11_one_add_len_pos x).le (by linarith [w11_len_le_two_norm x]) 4
  calc |f x| * (1 + w11_len x) ^ 4 ≤ |f x| * (2 * (1 + ‖x‖)) ^ 4 := by gcongr
    _ = 16 * ((1 + ‖x‖) ^ 4 * |f x|) := by ring
    _ ≤ 16 * (2 ^ 4 * w11_semi4 f) := by
        have : (1 + ‖x‖) ^ 4 * |f x| ≤ 2 ^ 4 * w11_semi4 f := h1
        linarith
    _ = 256 * w11_semi4 f := by ring

private lemma w11_continuous_semi4 : Continuous (fun f : SchwartzMap (ℝ × ℝ × ℝ) ℝ => w11_semi4 f) := by
  have hcont : ∀ m : ℕ × ℕ, Continuous (fun f : SchwartzMap (ℝ × ℝ × ℝ) ℝ =>
      SchwartzMap.seminorm ℝ m.1 m.2 f) := fun m =>
    (schwartz_withSeminorms ℝ (ℝ × ℝ × ℝ) ℝ).continuous_seminorm m
  have hsup : ∀ s : Finset (ℕ × ℕ),
      Continuous (fun f : SchwartzMap (ℝ × ℝ × ℝ) ℝ =>
        (s.sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) f) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have : (fun f : SchwartzMap (ℝ × ℝ × ℝ) ℝ =>
          ((∅ : Finset (ℕ × ℕ)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) f) = fun _ => 0 :=
        funext fun _ => rfl
      rw [this]; exact continuous_const
    | @insert m s _ ih =>
      have : (fun f : SchwartzMap (ℝ × ℝ × ℝ) ℝ =>
          ((insert m s).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) f) =
          fun f => max (SchwartzMap.seminorm ℝ m.1 m.2 f)
            ((s.sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) f) :=
        funext fun f => by rw [Finset.sup_insert, Seminorm.sup_apply]
      rw [this]
      exact (hcont m).max ih
  exact hsup (Finset.Iic ((4, 0) : ℕ × ℕ))

private lemma w11_rpow_step {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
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

private noncomputable def w11_prof (R n : ℕ) : ℝ := (1 + (n : ℝ) / (R : ℝ)) ^ (-(4 / 3 : ℝ))

private lemma w11_sum_box_wt_le {R : ℕ} (hR : 1 ≤ R) (N : ℕ) :
    ∑ i ∈ w11_box N, w11_wt (w11_pt R i) ≤ 512 * (R : ℝ) ^ 3 := by
  have hprof0 : ∀ n, 0 ≤ w11_prof R n := fun n => Real.rpow_nonneg (by positivity) _
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h1d : ∑ n ∈ Finset.range (N + 1), w11_prof R n ≤ 4 * R := by
    have hind : ∀ m : ℕ, ∑ n ∈ Finset.range (m + 1), w11_prof R n ≤
        1 + 3 * R * (1 - (1 + (m : ℝ) / R) ^ (-(1 / 3 : ℝ))) := by
      intro m
      induction m with
      | zero => simp [w11_prof]
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hstep := w11_rpow_step (u := 1 + (m : ℝ) / R) (v := 1 + ((m + 1 : ℕ) : ℝ) / R)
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
  have hIcc : ∑ a ∈ Finset.Icc (0 - (N : ℤ)) (0 + (N : ℤ)), w11_prof R a.natAbs ≤ 8 * R := by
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
    have hu : ∀ s t : Finset ℤ, ∑ a ∈ s ∪ t, w11_prof R a.natAbs ≤
        ∑ a ∈ s, w11_prof R a.natAbs + ∑ a ∈ t, w11_prof R a.natAbs := fun s t => by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hprof0 _)
    refine (hu _ _).trans ?_
    rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat_inj.1 h),
      Finset.sum_image (fun _ _ _ _ h => Int.ofNat_inj.1 (neg_injective h))]
    simp only [Int.natAbs_natCast, Int.natAbs_neg]
    linarith
  have hpt : ∀ i : ℤ × ℤ × ℤ, w11_wt (w11_pt R i) ≤
      w11_prof R i.1.natAbs * w11_prof R i.2.1.natAbs * w11_prof R i.2.2.natAbs := fun i => by
    obtain ⟨h1, h2, h3⟩ := w11_abs_le_len (w11_pt R i)
    have hpos := w11_one_add_len_pos (w11_pt R i)
    have hstep : ∀ a : ℤ, |(a : ℝ) / (R : ℝ)| ≤ w11_len (w11_pt R i) →
        (1 + w11_len (w11_pt R i)) ^ (-(4 / 3 : ℝ)) ≤ w11_prof R a.natAbs := fun a ha => by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      rw [abs_div, Nat.abs_cast] at ha
      rw [Nat.cast_natAbs, Int.cast_abs]
      linarith
    have hsplit : w11_wt (w11_pt R i) = (1 + w11_len (w11_pt R i)) ^ (-(4 / 3 : ℝ)) *
        (1 + w11_len (w11_pt R i)) ^ (-(4 / 3 : ℝ)) *
        (1 + w11_len (w11_pt R i)) ^ (-(4 / 3 : ℝ)) := by
      rw [w11_wt, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
      norm_num
    have hn : 0 ≤ (1 + w11_len (w11_pt R i)) ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg hpos.le _
    rw [hsplit]
    exact mul_le_mul (mul_le_mul (hstep _ h1) (hstep _ h2) hn (hprof0 _)) (hstep _ h3) hn
      (mul_nonneg (hprof0 _) (hprof0 _))
  refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
  have hprod : ∑ i ∈ w11_box N,
      w11_prof R i.1.natAbs * w11_prof R i.2.1.natAbs * w11_prof R i.2.2.natAbs =
      (∑ a ∈ Finset.Icc (0 - (N : ℤ)) (0 + (N : ℤ)), w11_prof R a.natAbs) ^ 3 := by
    rw [w11_box, Finset.sum_product]
    simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hprod]
  calc (∑ a ∈ Finset.Icc (0 - (N : ℤ)) (0 + (N : ℤ)), w11_prof R a.natAbs) ^ 3
      ≤ (8 * (R : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hprof0 _) hIcc 3
    _ = 512 * (R : ℝ) ^ 3 := by ring

private lemma w11_tendsto_box : Tendsto w11_box atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun a b hab i hi => ?_) fun i => ?_
  · simp only [w11_box, Finset.mem_product, Finset.mem_Icc, zero_sub, zero_add] at hi ⊢
    omega
  · refine ⟨max i.1.natAbs (max i.2.1.natAbs i.2.2.natAbs), ?_⟩
    simp only [w11_box, Finset.mem_product, Finset.mem_Icc, zero_sub, zero_add]
    omega

private lemma w11_summable_wt {R : ℕ} (hR : 1 ≤ R) :
    Summable fun i : ℤ × ℤ × ℤ => w11_wt (w11_pt R i) := by
  refine summable_of_sum_le (c := 512 * (R : ℝ) ^ 3) (fun _ => (w11_wt_pos _).le) fun s => ?_
  obtain ⟨N, hN⟩ := (w11_tendsto_box.eventually (eventually_ge_atTop s)).exists
  exact (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => (w11_wt_pos _).le).trans
    (w11_sum_box_wt_le hR N)

private lemma w11_tsum_wt_le {R : ℕ} (hR : 1 ≤ R) :
    ∑' i : ℤ × ℤ × ℤ, w11_wt (w11_pt R i) ≤ 512 * (R : ℝ) ^ 3 := by
  refine (w11_summable_wt hR).tsum_le_of_sum_le (fun s => ?_)
  obtain ⟨N, hN⟩ := (w11_tendsto_box.eventually (eventually_ge_atTop s)).exists
  exact (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => (w11_wt_pos _).le).trans
    (w11_sum_box_wt_le hR N)

private lemma w11_integrable_wt :
    MeasureTheory.Integrable w11_wt (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)) := by
  let g1 : ℝ → ℝ := fun t => (1 + |t|) ^ (-(4 / 3 : ℝ))
  have hg1_int : MeasureTheory.Integrable g1 (MeasureTheory.volume : MeasureTheory.Measure ℝ) := by
    have hg1_cont : Continuous g1 := by
      have h : g1 = fun t => ((1 + |t|) ^ (4 / 3 : ℝ))⁻¹ := funext fun t => by
        simp only [g1, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |t|)]
      rw [h]
      exact ((continuous_const.add continuous_abs).rpow_const fun _ => Or.inr (by norm_num)).inv₀
        fun t => (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + |t|) _).ne'
    have hIcc : MeasureTheory.IntegrableOn g1 (Set.Icc 0 1) :=
      hg1_cont.continuousOn.integrableOn_Icc
    have hIoi : MeasureTheory.IntegrableOn g1 (Set.Ioi 1) := by
      have hdom := integrableOn_Ioi_rpow_of_lt (a := -(4 / 3 : ℝ)) (c := 1) (by norm_num) one_pos
      refine hdom.mono' hg1_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := Set.mem_Ioi.mp ht
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      refine Real.rpow_le_rpow_of_nonpos (by linarith) ?_ (by norm_num)
      rw [abs_of_pos (by linarith)]; linarith
    have hIci : MeasureTheory.IntegrableOn g1 (Set.Ici 0) := by
      have hun : Set.Ici (0 : ℝ) = Set.Icc 0 1 ∪ Set.Ioi 1 := by
        ext t; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
        constructor
        · intro h; rcases le_or_gt t 1 with h1 | h1; exact Or.inl ⟨h, h1⟩; exact Or.inr h1
        · rintro (⟨h, _⟩ | h); exact h; linarith
      rw [hun]; exact hIcc.union hIoi
    have hIic : MeasureTheory.IntegrableOn g1 (Set.Iic 0) := by
      have hneg : MeasureTheory.IntegrableOn (fun x : ℝ => g1 (-x)) (-Set.Ici (0 : ℝ)) :=
        hIci.comp_neg
      have hset : -Set.Ici (0 : ℝ) = Set.Iic 0 := by ext t; simp
      have hfn : (fun x : ℝ => g1 (-x)) = g1 := funext fun x => by simp [g1]
      rw [hset, hfn] at hneg
      exact hneg
    rw [← integrableOn_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hIic.union hIci
  have hprod : MeasureTheory.Integrable
      (fun x : ℝ × ℝ × ℝ => g1 x.1 * (g1 x.2.1 * g1 x.2.2))
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)) :=
    hg1_int.mul_prod (hg1_int.mul_prod hg1_int)
  have hmeas : AEStronglyMeasurable w11_wt (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)) := by
    have hcont : Continuous w11_wt := by
      have hl : Continuous w11_len := by unfold w11_len; fun_prop
      have h : w11_wt = fun x => ((1 + w11_len x) ^ 4)⁻¹ := funext fun x => by
        rw [w11_wt, Real.rpow_neg (w11_one_add_len_pos x).le]; norm_cast
      rw [h]
      exact ((continuous_const.add hl).pow 4).inv₀ fun x =>
        (pow_pos (w11_one_add_len_pos x) 4).ne'
    exact hcont.aestronglyMeasurable
  refine hprod.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (w11_wt_pos x)]
  obtain ⟨h1, h2, h3⟩ := w11_abs_le_len x
  have hpos := w11_one_add_len_pos x
  have hstep : ∀ t : ℝ, |t| ≤ w11_len x → (1 + w11_len x) ^ (-(4 / 3 : ℝ)) ≤ g1 t := fun t ht =>
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hsplit : w11_wt x = (1 + w11_len x) ^ (-(4 / 3 : ℝ)) *
      ((1 + w11_len x) ^ (-(4 / 3 : ℝ)) * (1 + w11_len x) ^ (-(4 / 3 : ℝ))) := by
    rw [w11_wt, ← Real.rpow_add hpos, ← Real.rpow_add hpos]; norm_num
  have hn : 0 ≤ (1 + w11_len x) ^ (-(4 / 3 : ℝ)) := Real.rpow_nonneg hpos.le _
  rw [hsplit]
  exact mul_le_mul (hstep _ h1)
    (mul_le_mul (hstep _ h2) (hstep _ h3) hn (Real.rpow_nonneg (by positivity) _))
    (mul_nonneg hn hn) (Real.rpow_nonneg (by positivity) _)

private lemma w11_integrable_wt_sq :
    MeasureTheory.Integrable (fun x : ℝ × ℝ × ℝ => (w11_wt x) ^ 2)
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)) := by
  refine w11_integrable_wt.mono' (w11_integrable_wt.aestronglyMeasurable.pow 2)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right (w11_wt_pos x).le (w11_wt_le_one x)

private lemma w11_sq_le_two_exp (x : ℝ) : x ^ 2 ≤ 2 * (Real.exp x + Real.exp (-x)) := by
  have h2 : x ^ 2 / 2 ≤ Real.exp |x| := by
    have := Real.sum_le_exp_of_nonneg (x := |x|) (abs_nonneg x) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      zero_add] at this
    norm_num at this
    linarith [abs_nonneg x]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h2; linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx] at h2; linarith [Real.exp_pos x]

private lemma w11_abs_le_exp_sum (x : ℝ) : |x| ≤ Real.exp x + Real.exp (-x) := by
  have h1 : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h1 ⊢; linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx] at h1 ⊢; linarith [Real.exp_pos x]

end WeightHelpers

/-! ### Theorem 1: Section 5, Step 1 (`J` and `V` on `H_OS`) -/

/-- **Section 5, Step 1 (Complex structure and spatial translations on `H_OS`).**
From the Part I clauses of Theorem F concerning `P`, `X_bar`, `𝒜_cyl`, `ι`, and `S_semi` alone
(no other premise), constructs:
- an orthogonal complex structure `J : H_OS →L[ℝ] H_OS` (`J² = -1`, `J (ι G) = ι (i · G)` on
 `𝒜_cyl`, commuting with `S_semi t` for all `t ≥ 0`); and
- a strongly continuous unitary (`ℝ`-orthogonal) spatial translation group
 `V : ℝ × ℝ → (H_OS →L[ℝ] H_OS)` (`V a (ι G) = ι (G ∘ transΩ (a.1, a.2, 0))` on `𝒜_cyl`,
 `V 0 = id`, `V (a + b) = V a ∘ V b`, commuting with `S_semi t` and `J`, fixing `oneVec`). -/
theorem sec5_step1_complex_structure_and_spatial_translations_on_HOS_proof
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) :
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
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
    -- Part I clauses of Theorem F (one shortened by dropping unused C_proxy)
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
    (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) →
    (∃ (C_var c_mean : ℝ), 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi ϑ P P →
    (∀ a : ℝ × ℝ × ℝ,
      @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
        MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) →
    closure (ι '' 𝒜_cyl) = Set.univ →
    (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) →
    -- Conclusion (Statement 1)
    ∃ (J : H_OS →L[ℝ] H_OS) (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS)),
      (∀ G ∈ 𝒜_cyl, J (ι G) = ι (fun ω => Complex.I * G ω)) ∧
      (∀ u : H_OS, J (J u) = -u) ∧
      (∀ u v : H_OS, @inner ℝ H_OS _ (J u) (J v) = @inner ℝ H_OS _ u v) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, J (S_semi t u) = S_semi t (J u)) ∧
      (∀ (a : ℝ × ℝ), ∀ G ∈ 𝒜_cyl, V a (ι G) = ι (fun ω => G (transΩ (a.1, a.2, 0) ω))) ∧
      V (0, 0) = ContinuousLinearMap.id ℝ H_OS ∧
      (∀ (a b : ℝ × ℝ) (u : H_OS), V (a + b) u = V a (V b u)) ∧
      (∀ (a : ℝ × ℝ) (u v : H_OS), @inner ℝ H_OS _ (V a u) (V a v) = @inner ℝ H_OS _ u v) ∧
      (∀ (a : ℝ × ℝ) (t : ℝ), 0 ≤ t → ∀ u : H_OS, V a (S_semi t u) = S_semi t (V a u)) ∧
      (∀ (a : ℝ × ℝ) (u : H_OS), V a (J u) = J (V a u)) ∧
      (∀ (a : ℝ × ℝ), V a oneVec = oneVec) ∧
      (∀ u : H_OS, Continuous (fun a : ℝ × ℝ => V a u)) := by
  intro IsTest IsPosTest refl3 trans3 ϑ transΩ τ 𝒜_cyl oneVec
    hagree hlin ⟨C_var, c_mean, hC_var_nn, hbounds⟩ hmp_refl hmp_trans hdense hinner_cyl hS_cyl
  -- 1. Basic closure & measurability properties of `IsPosTest` and `𝒜_cyl`
  have htrans_posTest : ∀ (a : ℝ × ℝ × ℝ), 0 ≤ a.2.2 → ∀ f, IsPosTest f →
      IsPosTest (fun x => f (trans3 a x)) := by
    intro a ha f ⟨⟨hsmooth, hcs⟩, hsupp⟩
    have hT_smooth : ContDiff ℝ (⊤ : ℕ∞) (trans3 a) := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ × ℝ => x.1 - a.1) :=
        contDiff_fst.sub contDiff_const
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ × ℝ => x.2.1 - a.2.1) :=
        (contDiff_fst.comp contDiff_snd).sub contDiff_const
      have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ × ℝ => x.2.2 - a.2.2) :=
        (contDiff_snd.comp contDiff_snd).sub contDiff_const
      exact h1.prodMk (h2.prodMk h3)
    let hHomeo : Homeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
      { toFun := trans3 a
        invFun := fun x => (x.1 + a.1, x.2.1 + a.2.1, x.2.2 + a.2.2)
        left_inv := fun ⟨x1, x2, x3⟩ => by simp [trans3]
        right_inv := fun ⟨x1, x2, x3⟩ => by simp [trans3]
        continuous_toFun := hT_smooth.continuous
        continuous_invFun := by fun_prop }
    have hcs' : HasCompactSupport (fun x => f (trans3 a x)) := by
      have hfun : (fun x => f (trans3 a x)) = f ∘ hHomeo := rfl
      rw [hfun]
      exact hcs.comp_homeomorph hHomeo
    have hsupp' : tsupport (fun x => f (trans3 a x)) ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2} := by
      intro x hx
      have hfun : (fun x => f (trans3 a x)) = f ∘ hHomeo := rfl
      have hx' : trans3 a x ∈ tsupport f :=
        tsupport_comp_subset_preimage f hHomeo.continuous (by rwa [← hfun])
      have hpos : 0 < (trans3 a x).2.2 := hsupp hx'
      simp only [trans3] at hpos
      change 0 < x.2.2
      linarith
    exact ⟨⟨hsmooth.comp hT_smooth, hcs'⟩, hsupp'⟩
  have h𝒜_mulI : ∀ G ∈ 𝒜_cyl, (fun ω => Complex.I * G ω) ∈ 𝒜_cyl := by
    rintro G ⟨d, f, F, K, hf, hK, hLip, hG⟩
    refine ⟨d, f, fun x => Complex.I * F x, K, hf, hK, fun x y => ?_, fun ω => by dsimp only; rw [hG ω]⟩
    rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]
    exact hLip x y
  have h𝒜_neg : ∀ G ∈ 𝒜_cyl, (fun ω => -G ω) ∈ 𝒜_cyl := by
    rintro G ⟨d, f, F, K, hf, hK, hLip, hG⟩
    refine ⟨d, f, fun x => -F x, K, hf, hK, fun x y => ?_, fun ω => by dsimp only; rw [hG ω]⟩
    rw [show -F x - -F y = -(F x - F y) by ring, norm_neg]
    exact hLip x y
  have h𝒜_trans : ∀ (a : ℝ × ℝ × ℝ), 0 ≤ a.2.2 → ∀ G ∈ 𝒜_cyl, (fun ω => G (transΩ a ω)) ∈ 𝒜_cyl := by
    rintro a ha G ⟨d, f, F, K, hf, hK, hLip, hG⟩
    exact ⟨d, fun l x => f l (trans3 a x), F, K, fun l => htrans_posTest a ha (f l) (hf l),
      hK, hLip, fun ω => by dsimp only; rw [hG (transΩ a ω)]⟩
  have h𝒜_sub : ∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl, (fun ω => G ω - H ω) ∈ 𝒜_cyl := by
    rintro G ⟨d1, f1, F1, K1, hf1, hK1, hLip1, hG⟩ H ⟨d2, f2, F2, K2, hf2, hK2, hLip2, hH⟩
    refine ⟨d1 + d2, Fin.append f1 f2,
      fun x => F1 (fun l => x (Fin.castAdd d2 l)) - F2 (fun l => x (Fin.natAdd d1 l)),
      Fin.append K1 K2,
      fun l => Fin.addCases (fun i => by simpa [Fin.append_left] using hf1 i)
        (fun j => by simpa [Fin.append_right] using hf2 j) l,
      fun l => Fin.addCases (fun i => by simpa [Fin.append_left] using hK1 i)
        (fun j => by simpa [Fin.append_right] using hK2 j) l,
      fun x y => ?_,
      fun ω => by
        dsimp only
        rw [hG ω, hH ω]
        congr 1 <;> [congr 1; congr 1] <;> ext l <;>
          simp [Fin.append_left, Fin.append_right]⟩
    calc ‖(F1 (fun l => x (Fin.castAdd d2 l)) - F2 (fun l => x (Fin.natAdd d1 l))) -
          (F1 (fun l => y (Fin.castAdd d2 l)) - F2 (fun l => y (Fin.natAdd d1 l)))‖
        = ‖(F1 (fun l => x (Fin.castAdd d2 l)) - F1 (fun l => y (Fin.castAdd d2 l))) -
          (F2 (fun l => x (Fin.natAdd d1 l)) - F2 (fun l => y (Fin.natAdd d1 l)))‖ := by
          congr 1; ring
      _ ≤ ‖F1 (fun l => x (Fin.castAdd d2 l)) - F1 (fun l => y (Fin.castAdd d2 l))‖ +
          ‖F2 (fun l => x (Fin.natAdd d1 l)) - F2 (fun l => y (Fin.natAdd d1 l))‖ :=
          norm_sub_le _ _
      _ ≤ (∑ l : Fin d1, K1 l * |x (Fin.castAdd d2 l) - y (Fin.castAdd d2 l)|) +
          (∑ l : Fin d2, K2 l * |x (Fin.natAdd d1 l) - y (Fin.natAdd d1 l)|) :=
          add_le_add (hLip1 _ _) (hLip2 _ _)
      _ = ∑ l : Fin (d1 + d2), Fin.append K1 K2 l * |x l - y l| := by
          rw [Fin.sum_univ_add]
          congr 1
          · refine Finset.sum_congr rfl fun l _ => by simp [Fin.append_left]
          · refine Finset.sum_congr rfl fun l _ => by simp [Fin.append_right]
  have h𝒜_one : (fun _ : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => (1 : ℂ)) ∈ 𝒜_cyl :=
    ⟨0, Fin.elim0, fun _ => 1, Fin.elim0, fun l => l.elim0, fun l => l.elim0,
      fun _ _ => by simp, fun _ => rfl⟩
  have h𝒜_meas : ∀ G ∈ 𝒜_cyl,
      @Measurable (((ℝ × ℝ × ℝ) → ℝ) → ℝ) ℂ MeasurableSpace.pi inferInstance G := by
    rintro G ⟨d, f, F, K, _, hK, hLip, hG⟩
    have hF_cont : Continuous F := by
      rw [Metric.continuous_iff]
      intro x ε hε
      let M : ℝ := ∑ l : Fin d, K l
      have hM_nn : 0 ≤ M := Finset.sum_nonneg fun l _ => hK l
      refine ⟨ε / (M + 1), by positivity, fun y hy => ?_⟩
      rw [dist_eq_norm] at hy ⊢
      have hle : ‖F y - F x‖ ≤ ∑ l : Fin d, K l * |y l - x l| := hLip y x
      have hterm : ∀ l : Fin d, K l * |y l - x l| ≤ K l * ‖y - x‖ := fun l => by
        refine mul_le_mul_of_nonneg_left ?_ (hK l)
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (y - x) l
      have hsum : ∑ l : Fin d, K l * |y l - x l| ≤ M * ‖y - x‖ := by
        refine (Finset.sum_le_sum fun l _ => hterm l).trans_eq ?_
        rw [← Finset.sum_mul]
      calc ‖F y - F x‖ ≤ M * ‖y - x‖ := hle.trans hsum
        _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hy.le hM_nn
        _ < (M + 1) * (ε / (M + 1)) := by nlinarith [div_pos hε (by linarith : 0 < M + 1)]
        _ = ε := mul_div_cancel₀ ε (by linarith)
    have hcoords : @Measurable (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (Fin d → ℝ) MeasurableSpace.pi inferInstance
        (fun ω l => ω (f l)) :=
      Measurable.of_eval fun l => measurable_pi_apply (f l)
    have hfun : G = fun ω => F (fun l => ω (f l)) := funext hG
    rw [hfun]
    exact hF_cont.measurable.comp hcoords
  -- Helper: `ι (-G) = -ι G` and `ι (G - H) = ι G - ι H` on `𝒜_cyl`
  have hι_neg : ∀ G ∈ 𝒜_cyl, ι (fun ω => -G ω) = -ι G := by
    intro G hG
    have hnegG := h𝒜_neg G hG
    have hsq : ‖ι (fun ω => -G ω) + ι G‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hinner_cyl _ hnegG _ hnegG, hinner_cyl _ hnegG _ hG, hinner_cyl _ hG _ hG]
      have h1 : (∫ ω, star (-G (ϑ ω)) * (-G ω) ∂P).re = (∫ ω, star (G (ϑ ω)) * G ω ∂P).re := by
        congr 2; ext ω; simp
      have h2 : (∫ ω, star (-G (ϑ ω)) * G ω ∂P).re = -(∫ ω, star (G (ϑ ω)) * G ω ∂P).re := by
        have hfun : (fun ω => star (-G (ϑ ω)) * G ω) = fun ω => -(star (G (ϑ ω)) * G ω) :=
          funext fun ω => by simp
        rw [hfun, MeasureTheory.integral_neg, Complex.neg_re]
      rw [h1, h2]; ring
    have h0 : ι (fun ω => -G ω) + ι G = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact eq_neg_of_add_eq_zero_left h0
  have hι_sub : ∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl, ι (fun ω => G ω - H ω) = ι G - ι H := by
    intro G hG H hH
    have hsub := h𝒜_sub G hG H hH
    -- Need integrability of `star (A (ϑ ω)) * B ω` for `A, B ∈ 𝒜_cyl`
    have hint_cyl_sq : ∀ A ∈ 𝒜_cyl, MeasureTheory.Integrable (fun ω => ‖A ω‖ ^ 2) P := by
      rintro A ⟨d, f, F, K, hf, hK, hLip, hA⟩
      have hA_meas := h𝒜_meas A ⟨d, f, F, K, hf, hK, hLip, hA⟩
      have hcoord_sq : ∀ l : Fin d, MeasureTheory.Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => (ω (f l)) ^ 2) P := by
        intro l
        let fl_s : SchwartzMap (ℝ × ℝ × ℝ) ℝ := (hf l).1.2.toSchwartzMap (hf l).1.1
        have hfl_eq : X_bar fl_s =ᵐ[P] (fun ω => ω (f l)) := hagree fl_s (hf l).1.2
        have hexp_l := (hbounds fl_s).1
        have hdom : MeasureTheory.Integrable
            (fun ω => 2 * (Real.exp (1 * X_bar fl_s ω) + Real.exp ((-1) * X_bar fl_s ω))) P :=
          ((hexp_l 1).add (hexp_l (-1))).const_mul 2
        refine hdom.mono' ((measurable_pi_apply (f l)).pow_const 2).aestronglyMeasurable ?_
        filter_upwards [hfl_eq] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hω]
        simpa only [one_mul, neg_mul] using w11_sq_le_two_exp (X_bar fl_s ω)
      have hsum_int : MeasureTheory.Integrable
          (fun ω => 2 * ‖F 0‖ ^ 2 + 2 * (∑ l : Fin d, K l ^ 2) * ∑ l : Fin d, (ω (f l)) ^ 2) P :=
        (MeasureTheory.integrable_const _).add
          ((MeasureTheory.integrable_finsetSum _ fun l _ => hcoord_sq l).const_mul _)
      refine hsum_int.mono' (hA_meas.norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hA ω]
      have htri : ‖F (fun l => ω (f l))‖ ≤ ‖F 0‖ + ∑ l : Fin d, K l * |ω (f l)| := by
        have h1 := hLip (fun l => ω (f l)) 0
        have h2 : ‖F (fun l => ω (f l))‖ ≤ ‖F 0‖ + ‖F (fun l => ω (f l)) - F 0‖ := by
          have := norm_add_le (F 0) (F (fun l => ω (f l)) - F 0)
          simpa only [add_sub_cancel] using this
        have h3 : ∑ l : Fin d, K l * |ω (f l) - (0 : Fin d → ℝ) l| = ∑ l : Fin d, K l * |ω (f l)| :=
          Finset.sum_congr rfl fun l _ => by simp
        linarith
      have hcs : (∑ l : Fin d, K l * |ω (f l)|) ^ 2 ≤
          (∑ l : Fin d, K l ^ 2) * ∑ l : Fin d, (ω (f l)) ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
          (fun l => K l) (fun l => |ω (f l)|)
        simpa only [sq_abs] using this
      have hsq_add : (‖F 0‖ + ∑ l : Fin d, K l * |ω (f l)|) ^ 2 ≤
          2 * ‖F 0‖ ^ 2 + 2 * (∑ l : Fin d, K l * |ω (f l)|) ^ 2 := by
        nlinarith [sq_nonneg (‖F 0‖ - ∑ l : Fin d, K l * |ω (f l)|)]
      have hle_sq : ‖F (fun l => ω (f l))‖ ^ 2 ≤ (‖F 0‖ + ∑ l : Fin d, K l * |ω (f l)|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith
    have hint_pair : ∀ A ∈ 𝒜_cyl, ∀ B ∈ 𝒜_cyl,
        MeasureTheory.Integrable (fun ω => star (A (ϑ ω)) * B ω) P := by
      intro A hA B hB
      have hAm := h𝒜_meas A hA
      have hBm := h𝒜_meas B hB
      have hA_refl_int : MeasureTheory.Integrable (fun ω => ‖A (ϑ ω)‖ ^ 2) P :=
        (MeasureTheory.integrable_map_measure (μ := P)
          ((hAm.norm.pow_const 2).aestronglyMeasurable (μ := MeasureTheory.Measure.map ϑ P))
          (hmp_refl.measurable.aemeasurable (μ := P))).mp (by rw [hmp_refl.map_eq]; exact hint_cyl_sq A hA)
      have hdom : MeasureTheory.Integrable (fun ω => (‖A (ϑ ω)‖ ^ 2 + ‖B ω‖ ^ 2) / 2) P :=
        (hA_refl_int.add (hint_cyl_sq B hB)).div_const 2
      have hmeas : AEStronglyMeasurable (fun ω => star (A (ϑ ω)) * B ω) P :=
        ((Complex.continuous_conj.measurable.comp (hAm.comp hmp_refl.measurable)).mul hBm).aestronglyMeasurable
      refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖A (ϑ ω)‖ - ‖B ω‖)]
    -- Check `‖ι (G - H) - (ι G - ι H)‖² = 0` by expanding the real inner product
    have hsq : ‖ι (fun ω => G ω - H ω) - (ι G - ι H)‖ ^ 2 = 0 := by
      have hexp : ‖ι (fun ω => G ω - H ω) - (ι G - ι H)‖ ^ 2 =
          @inner ℝ H_OS _ (ι (fun ω => G ω - H ω)) (ι (fun ω => G ω - H ω)) +
          @inner ℝ H_OS _ (ι G) (ι G) + @inner ℝ H_OS _ (ι H) (ι H) -
          2 * @inner ℝ H_OS _ (ι (fun ω => G ω - H ω)) (ι G) +
          2 * @inner ℝ H_OS _ (ι (fun ω => G ω - H ω)) (ι H) -
          2 * @inner ℝ H_OS _ (ι G) (ι H) := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right]
        rw [real_inner_comm (ι G) (ι (fun ω => G ω - H ω)),
          real_inner_comm (ι H) (ι (fun ω => G ω - H ω)),
          real_inner_comm (ι H) (ι G)]
        ring
      rw [hexp, hinner_cyl _ hsub _ hsub, hinner_cyl _ hG _ hG, hinner_cyl _ hH _ hH,
        hinner_cyl _ hsub _ hG, hinner_cyl _ hsub _ hH, hinner_cyl _ hG _ hH]
      have hI_GG := hint_pair G hG G hG
      have hI_GH := hint_pair G hG H hH
      have hI_HG := hint_pair H hH G hG
      have hI_HH := hint_pair H hH H hH
      have h1 : ∫ ω, star (G (ϑ ω) - H (ϑ ω)) * (G ω - H ω) ∂P =
          (∫ ω, star (G (ϑ ω)) * G ω ∂P) - (∫ ω, star (G (ϑ ω)) * H ω ∂P) -
          (∫ ω, star (H (ϑ ω)) * G ω ∂P) + (∫ ω, star (H (ϑ ω)) * H ω ∂P) := by
        have hf : (fun ω => star (G (ϑ ω) - H (ϑ ω)) * (G ω - H ω)) =
            fun ω => ((star (G (ϑ ω)) * G ω - star (G (ϑ ω)) * H ω) -
              star (H (ϑ ω)) * G ω) + star (H (ϑ ω)) * H ω := funext fun ω => by
          simp only [star_sub]; ring
        have hs1 : MeasureTheory.Integrable (fun ω => star (G (ϑ ω)) * G ω - star (G (ϑ ω)) * H ω) P :=
          hI_GG.sub hI_GH
        have hs2 : MeasureTheory.Integrable (fun ω =>
            (star (G (ϑ ω)) * G ω - star (G (ϑ ω)) * H ω) - star (H (ϑ ω)) * G ω) P :=
          hs1.sub hI_HG
        rw [hf, MeasureTheory.integral_add hs2 hI_HH,
          MeasureTheory.integral_sub hs1 hI_HG,
          MeasureTheory.integral_sub hI_GG hI_GH]
      have h2 : ∫ ω, star (G (ϑ ω) - H (ϑ ω)) * G ω ∂P =
          (∫ ω, star (G (ϑ ω)) * G ω ∂P) - (∫ ω, star (H (ϑ ω)) * G ω ∂P) := by
        have hf : (fun ω => star (G (ϑ ω) - H (ϑ ω)) * G ω) =
            fun ω => star (G (ϑ ω)) * G ω - star (H (ϑ ω)) * G ω := funext fun ω => by
          simp only [star_sub]; ring
        rw [hf, MeasureTheory.integral_sub hI_GG hI_HG]
      have h3 : ∫ ω, star (G (ϑ ω) - H (ϑ ω)) * H ω ∂P =
          (∫ ω, star (G (ϑ ω)) * H ω ∂P) - (∫ ω, star (H (ϑ ω)) * H ω ∂P) := by
        have hf : (fun ω => star (G (ϑ ω) - H (ϑ ω)) * H ω) =
            fun ω => star (G (ϑ ω)) * H ω - star (H (ϑ ω)) * H ω := funext fun ω => by
          simp only [star_sub]; ring
        rw [hf, MeasureTheory.integral_sub hI_GH hI_HH]
      have hsym : (∫ ω, star (H (ϑ ω)) * G ω ∂P).re = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re := by
        rw [← hinner_cyl H hH G hG, ← hinner_cyl G hG H hH, real_inner_comm]
      rw [h1, h2, h3]
      simp only [Complex.add_re, Complex.sub_re]
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  -- 2. Construct `J : H_OS →L[ℝ] H_OS`
  obtain ⟨J, hJ_cyl, hJ_inner⟩ := extend_isometry_from_dense_image 𝒜_cyl ι hdense
    (fun G ω => Complex.I * G ω) h𝒜_mulI (fun G hG H hH => by
      rw [hinner_cyl _ (h𝒜_mulI G hG) _ (h𝒜_mulI H hH), hinner_cyl G hG H hH]
      congr 2; ext ω
      simp only [star_mul', RCLike.star_def, Complex.conj_I]
      have : (-Complex.I * (starRingEnd ℂ) (G (ϑ ω))) * (Complex.I * H ω) =
          (-(Complex.I * Complex.I)) * ((starRingEnd ℂ) (G (ϑ ω)) * H ω) := by ring
      rw [this, Complex.I_mul_I]; ring)
  have hJ_sq : ∀ u : H_OS, J (J u) = -u :=
    eq_of_eq_on_dense (J.continuous.comp J.continuous) continuous_neg hdense (by
      rintro _ ⟨G, hG, rfl⟩
      rw [hJ_cyl G hG, hJ_cyl _ (h𝒜_mulI G hG)]
      have hfun : (fun ω => Complex.I * (Complex.I * G ω)) = fun ω => -G ω := funext fun ω => by
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
      rw [hfun]
      exact hι_neg G hG)
  have hJ_comm_S : ∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, J (S_semi t u) = S_semi t (J u) := fun t ht =>
    eq_of_eq_on_dense (J.continuous.comp (S_semi t).continuous) ((S_semi t).continuous.comp J.continuous)
      hdense (by
        rintro _ ⟨G, hG, rfl⟩
        rw [hS_cyl t ht G hG, hJ_cyl G hG, hJ_cyl _ (h𝒜_trans (0, 0, t) ht G hG),
          hS_cyl t ht _ (h𝒜_mulI G hG)])
  -- 3. Construct `V : ℝ × ℝ → (H_OS →L[ℝ] H_OS)`
  have htrans_comm_refl : ∀ (a : ℝ × ℝ) (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ),
      transΩ (a.1, a.2, 0) (ϑ ω) = ϑ (transΩ (a.1, a.2, 0) ω) := fun a ω => by
    ext f; simp only [transΩ, ϑ, trans3, refl3, sub_zero]
  have hV_exists : ∀ a : ℝ × ℝ, ∃ Va : H_OS →L[ℝ] H_OS,
      (∀ G ∈ 𝒜_cyl, Va (ι G) = ι (fun ω => G (transΩ (a.1, a.2, 0) ω))) ∧
      (∀ u v : H_OS, @inner ℝ H_OS _ (Va u) (Va v) = @inner ℝ H_OS _ u v) := fun a =>
    extend_isometry_from_dense_image 𝒜_cyl ι hdense
      (fun G ω => G (transΩ (a.1, a.2, 0) ω))
      (h𝒜_trans (a.1, a.2, 0) le_rfl)
      (fun G hG H hH => by
        rw [hinner_cyl _ (h𝒜_trans (a.1, a.2, 0) le_rfl G hG) _
            (h𝒜_trans (a.1, a.2, 0) le_rfl H hH), hinner_cyl G hG H hH]
        congr 1
        simp_rw [htrans_comm_refl a]
        have hmp := hmp_trans (a.1, a.2, 0)
        have hmeas_int : Measurable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => star (G (ϑ ω)) * H ω) :=
          (Complex.continuous_conj.measurable.comp
            ((h𝒜_meas G hG).comp hmp_refl.measurable)).mul (h𝒜_meas H hH)
        have heq := MeasureTheory.integral_map (μ := P)
          (hmp.measurable.aemeasurable (μ := P))
          (hmeas_int.aestronglyMeasurable (μ := MeasureTheory.Measure.map (transΩ (a.1, a.2, 0)) P))
        rw [hmp.map_eq] at heq
        exact heq.symm)
  choose V hV_cyl hV_inner using hV_exists
  have hV_zero : V (0, 0) = ContinuousLinearMap.id ℝ H_OS := by
    ext u
    exact eq_of_eq_on_dense (V (0, 0)).continuous continuous_id hdense (by
      rintro _ ⟨G, hG, rfl⟩
      rw [hV_cyl (0, 0) G hG]
      have hfun : (fun ω => G (transΩ (0, 0, 0) ω)) = G := funext fun ω => by
        congr 1; ext f; simp [transΩ, trans3]
      rw [hfun]; rfl) u
  have hV_add : ∀ (a b : ℝ × ℝ) (u : H_OS), V (a + b) u = V a (V b u) := fun a b =>
    eq_of_eq_on_dense (V (a + b)).continuous ((V a).continuous.comp (V b).continuous) hdense (by
      rintro _ ⟨G, hG, rfl⟩
      rw [hV_cyl (a + b) G hG, hV_cyl b G hG,
        hV_cyl a _ (h𝒜_trans (b.1, b.2, 0) le_rfl G hG)]
      congr 1; ext ω; congr 1; ext f
      simp only [transΩ, trans3, Prod.fst_add, Prod.snd_add]
      congr 1; ext x; simp only [sub_zero]; ring_nf)
  have hV_comm_S : ∀ (a : ℝ × ℝ) (t : ℝ), 0 ≤ t → ∀ u : H_OS, V a (S_semi t u) = S_semi t (V a u) :=
    fun a t ht =>
      eq_of_eq_on_dense ((V a).continuous.comp (S_semi t).continuous)
        ((S_semi t).continuous.comp (V a).continuous) hdense (by
          rintro _ ⟨G, hG, rfl⟩
          rw [hS_cyl t ht G hG, hV_cyl a _ (h𝒜_trans (0, 0, t) ht G hG),
            hV_cyl a G hG, hS_cyl t ht _ (h𝒜_trans (a.1, a.2, 0) le_rfl G hG)]
          congr 1; ext ω; congr 1; ext f
          simp only [τ, transΩ, trans3]
          congr 1; ext x; simp only [sub_zero])
  have hV_comm_J : ∀ (a : ℝ × ℝ) (u : H_OS), V a (J u) = J (V a u) := fun a =>
    eq_of_eq_on_dense ((V a).continuous.comp J.continuous) (J.continuous.comp (V a).continuous)
      hdense (by
        rintro _ ⟨G, hG, rfl⟩
        rw [hJ_cyl G hG, hV_cyl a _ (h𝒜_mulI G hG), hV_cyl a G hG,
          hJ_cyl _ (h𝒜_trans (a.1, a.2, 0) le_rfl G hG)])
  have hV_one : ∀ a : ℝ × ℝ, V a oneVec = oneVec := fun a => hV_cyl a _ h𝒜_one
  -- 4. Strong continuity of `a ↦ V a u`
  have hV_norm : ∀ (a : ℝ × ℝ) (u : H_OS), ‖V a u‖ = ‖u‖ := fun a u => by
    have hsq : ‖V a u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hV_inner a u u]
    nlinarith [norm_nonneg (V a u), norm_nonneg u]
  have hV_cont_zero_cyl : ∀ G ∈ 𝒜_cyl,
      Filter.Tendsto (fun a : ℝ × ℝ => V a (ι G)) (nhds (0, 0)) (nhds (ι G)) := by
    rintro G ⟨d, f, F, K, hf, hK, hLip, hG⟩
    have hG_mem : G ∈ 𝒜_cyl := ⟨d, f, F, K, hf, hK, hLip, hG⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    -- Show `‖V a (ι G) - ι G‖² → 0`
    have hsq_tendsto : Filter.Tendsto (fun a : ℝ × ℝ => ‖V a (ι G) - ι G‖ ^ 2) (nhds (0, 0)) (nhds 0) := by
      -- For each coordinate `l : Fin d`, `∫ (f l (x - (a.1, a.2, 0)) - f l x)² dx → 0` as `a → (0, 0)`
      have hL2_coord : ∀ l : Fin d, Filter.Tendsto
          (fun a : ℝ × ℝ => ∫ x : ℝ × ℝ × ℝ, (f l (trans3 (a.1, a.2, 0) x) - f l x) ^ 2 ∂MeasureTheory.volume)
          (nhds (0, 0)) (nhds 0) := by
        intro l
        obtain ⟨R0, hR0⟩ := (hf l).1.2.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
        have hfl_cont : Continuous (f l) := (hf l).1.1.continuous
        obtain ⟨M0, hM0⟩ := (hf l).1.2.isCompact.exists_bound_of_continuousOn hfl_cont.continuousOn
        have hM0_all : ∀ x : ℝ × ℝ × ℝ, |f l x| ≤ max M0 0 := fun x => by
          by_cases hx : x ∈ tsupport (f l)
          · exact le_trans (by simpa [Real.norm_eq_abs] using hM0 x hx) (le_max_left _ _)
          · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_right _ _
        let R1 : ℝ := max R0 0 + 1
        let dom : (ℝ × ℝ × ℝ) → ℝ :=
          Set.indicator (Metric.closedBall (0 : ℝ × ℝ × ℝ) R1) (fun _ => (2 * max M0 0) ^ 2)
        have hdom_int : MeasureTheory.Integrable dom
            (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)) :=
          (MeasureTheory.integrableOn_const (by exact (isCompact_closedBall _ _).measure_lt_top.ne)).integrable_indicator
            Metric.isClosed_closedBall.measurableSet
        have hlim : Filter.Tendsto
            (fun a : ℝ × ℝ => ∫ x : ℝ × ℝ × ℝ, (f l (trans3 (a.1, a.2, 0) x) - f l x) ^ 2 ∂MeasureTheory.volume)
            (nhds (0, 0)) (nhds (∫ _ : ℝ × ℝ × ℝ, (0 : ℝ) ∂MeasureTheory.volume)) := by
          refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
          · refine Filter.Eventually.of_forall fun a => ?_
            have hca : Continuous (fun x : ℝ × ℝ × ℝ => (f l (trans3 (a.1, a.2, 0) x) - f l x) ^ 2) := by
              have hT : Continuous (trans3 (a.1, a.2, 0)) := by unfold trans3; fun_prop
              exact ((hfl_cont.comp hT).sub hfl_cont).pow 2
            exact hca.aestronglyMeasurable
          · have hball_nhds : Metric.closedBall ((0, 0) : ℝ × ℝ) 1 ∈ nhds ((0, 0) : ℝ × ℝ) :=
              Metric.closedBall_mem_nhds _ one_pos
            filter_upwards [hball_nhds] with a ha
            refine Filter.Eventually.of_forall fun x => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            dsimp only [dom]
            by_cases hx : x ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) R1
            · rw [Set.indicator_of_mem hx]
              have h1 := hM0_all (trans3 (a.1, a.2, 0) x)
              have h2 := hM0_all x
              have hdiff : |f l (trans3 (a.1, a.2, 0) x) - f l x| ≤ 2 * max M0 0 :=
                (abs_sub _ _).trans (by linarith)
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
            · rw [Set.indicator_of_notMem hx]
              rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
              rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, Metric.mem_closedBall, dist_zero_right] at ha
              have hx_out : x ∉ tsupport (f l) := fun hm => by
                have hxb := hR0 hm
                rw [Metric.mem_closedBall, dist_zero_right] at hxb
                have : ‖x‖ ≤ R1 := by simp only [R1]; linarith [le_max_left R0 0]
                linarith
              have hxa_out : trans3 (a.1, a.2, 0) x ∉ tsupport (f l) := fun hm => by
                have hxb := hR0 hm
                rw [Metric.mem_closedBall, dist_zero_right] at hxb
                have hna : ‖((a.1, a.2, 0) : ℝ × ℝ × ℝ)‖ ≤ 1 := by
                  have ha1 : |a.1| ≤ 1 := le_trans (le_max_left _ _) ha
                  have ha2 : |a.2| ≤ 1 := le_trans (le_max_right _ _) ha
                  show max |a.1| (max |a.2| |(0 : ℝ)|) ≤ 1
                  simp only [abs_zero]
                  exact max_le ha1 (max_le ha2 zero_le_one)
                have hdiff_eq : x - (a.1, a.2, 0) = trans3 (a.1, a.2, 0) x := rfl
                have htri : ‖x‖ ≤ ‖trans3 (a.1, a.2, 0) x‖ + ‖((a.1, a.2, 0) : ℝ × ℝ × ℝ)‖ := by
                  rw [← hdiff_eq]; exact norm_le_norm_sub_add x _
                have : ‖x‖ ≤ R1 := by simp only [R1]; linarith [le_max_left R0 0]
                linarith
              rw [image_eq_zero_of_notMem_tsupport hx_out,
                image_eq_zero_of_notMem_tsupport hxa_out, sub_self, zero_pow two_ne_zero]
          · refine Filter.Eventually.of_forall fun x => ?_
            have hc : Continuous (fun a : ℝ × ℝ => (f l (trans3 (a.1, a.2, 0) x) - f l x) ^ 2) := by
              have hT : Continuous (fun a : ℝ × ℝ => trans3 (a.1, a.2, 0) x) := by
                unfold trans3; fun_prop
              exact ((hfl_cont.comp hT).sub continuous_const).pow 2
            have hlim0 := hc.continuousAt (x := ((0, 0) : ℝ × ℝ))
            simp only [ContinuousAt, trans3, sub_zero, sub_self, zero_pow two_ne_zero] at hlim0
            simpa only [trans3, sub_zero] using hlim0
        simpa only [MeasureTheory.integral_zero] using hlim
      -- Bound `‖V a (ι G) - ι G‖² ≤ C_var * (∑ K_l²) * ∑_l ∫ (f_l(x - a) - f_l(x))² dx`
      have hbound_a : ∀ a : ℝ × ℝ,
          ‖V a (ι G) - ι G‖ ^ 2 ≤
            C_var * (∑ l : Fin d, K l ^ 2) *
              ∑ l : Fin d, ∫ x : ℝ × ℝ × ℝ, (f l (trans3 (a.1, a.2, 0) x) - f l x) ^ 2 ∂MeasureTheory.volume := by
        intro a
        let Ga := fun ω => G (transΩ (a.1, a.2, 0) ω)
        have hGa_mem : Ga ∈ 𝒜_cyl := h𝒜_trans (a.1, a.2, 0) le_rfl G hG_mem
        let Ha := fun ω => Ga ω - G ω
        have hHa_mem : Ha ∈ 𝒜_cyl := h𝒜_sub Ga hGa_mem G hG_mem
        rw [hV_cyl a G hG_mem, ← hι_sub Ga hGa_mem G hG_mem, ← real_inner_self_eq_norm_sq,
          hinner_cyl Ha hHa_mem Ha hHa_mem]
        -- Bound `(∫ star (Ha (ϑ ω)) * Ha ω ∂P).re ≤ ∫ ‖Ha ω‖² ∂P`
        have hcoord_diff : ∀ l : Fin d,
            MeasureTheory.Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ =>
              (ω (fun x => f l (trans3 (a.1, a.2, 0) x)) - ω (f l)) ^ 2) P ∧
            ∫ ω, (ω (fun x => f l (trans3 (a.1, a.2, 0) x)) - ω (f l)) ^ 2 ∂P ≤
              C_var * ∫ x : ℝ × ℝ × ℝ, (f l (trans3 (a.1, a.2, 0) x) - f l x) ^ 2 ∂MeasureTheory.volume := by
          intro l
          let fl_s : SchwartzMap (ℝ × ℝ × ℝ) ℝ := (hf l).1.2.toSchwartzMap (hf l).1.1
          have hfl_a_pos := htrans_posTest (a.1, a.2, 0) le_rfl (f l) (hf l)
          let fla_s : SchwartzMap (ℝ × ℝ × ℝ) ℝ := hfl_a_pos.1.2.toSchwartzMap hfl_a_pos.1.1
          let diff_s : SchwartzMap (ℝ × ℝ × ℝ) ℝ := (1 : ℝ) • fla_s + (-1 : ℝ) • fl_s
          have hae_diff : X_bar diff_s =ᵐ[P]
              (fun ω => ω (fun x => f l (trans3 (a.1, a.2, 0) x)) - ω (f l)) := by
            filter_upwards [hlin 1 (-1) fla_s fl_s, hagree fla_s hfl_a_pos.1.2,
              hagree fl_s (hf l).1.2] with ω h1 h2 h3
            have h2' : X_bar fla_s ω = ω (fun x => f l (trans3 (a.1, a.2, 0) x)) := h2
            have h3' : X_bar fl_s ω = ω (f l) := h3
            rw [h1, h2', h3']; ring
          have hmean_zero : ∫ ω', X_bar diff_s ω' ∂P = 0 := by
            rw [(hbounds diff_s).2.2]
            have hdiff_val : ∀ x : ℝ × ℝ × ℝ, diff_s x = f l (trans3 (a.1, a.2, 0) x) - f l x := by
              intro x
              change (1 : ℝ) * f l (trans3 (a.1, a.2, 0) x) + (-1 : ℝ) * f l x = _
              ring
            simp_rw [hdiff_val]
            have hf_int : MeasureTheory.Integrable (f l)
                (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)) :=
              (hf l).1.1.continuous.integrable_of_hasCompactSupport (hf l).1.2
            have hfa_int : MeasureTheory.Integrable (fun x => f l (trans3 (a.1, a.2, 0) x))
                (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ × ℝ)) :=
              hfl_a_pos.1.1.continuous.integrable_of_hasCompactSupport hfl_a_pos.1.2
            rw [MeasureTheory.integral_sub hfa_int hf_int]
            have hshift : ∫ x : ℝ × ℝ × ℝ, f l (trans3 (a.1, a.2, 0) x) ∂MeasureTheory.volume =
                ∫ x : ℝ × ℝ × ℝ, f l x ∂MeasureTheory.volume := by
              rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod _ hfa_int,
                MeasureTheory.integral_prod _ hf_int]
              simp only [trans3, sub_zero]
              have hinner : ∀ x1 : ℝ,
                  ∫ p : ℝ × ℝ, f l (x1 - a.1, p.1 - a.2, p.2) ∂MeasureTheory.volume =
                  ∫ p : ℝ × ℝ, f l (x1 - a.1, p.1, p.2) ∂MeasureTheory.volume := by
                intro x1
                have hslice1 : MeasureTheory.Integrable
                    (fun p : ℝ × ℝ => f l (x1 - a.1, p.1 - a.2, p.2))
                    (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) := by
                  have hcs1 : HasCompactSupport (fun p : ℝ × ℝ => f l (x1 - a.1, p.1 - a.2, p.2)) := by
                    obtain ⟨R0, hR0⟩ := hfl_a_pos.1.2.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
                    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) (max R0 0)) ?_
                    intro p hp
                    have hmem : (x1, p.1, p.2) ∈ tsupport (fun x => f l (trans3 (a.1, a.2, 0) x)) :=
                      subset_tsupport _ (by simpa [trans3] using hp)
                    have hb := hR0 hmem
                    rw [Metric.mem_closedBall, dist_zero_right] at hb ⊢
                    exact le_trans (le_max_right _ _) (le_trans hb (le_max_left _ _))
                  have hc1 : Continuous (fun p : ℝ × ℝ => f l (x1 - a.1, p.1 - a.2, p.2)) := by
                    have hT : Continuous (fun p : ℝ × ℝ => (x1 - a.1, p.1 - a.2, p.2)) := by fun_prop
                    exact (hf l).1.1.continuous.comp hT
                  exact hc1.integrable_of_hasCompactSupport hcs1
                have hslice2 : MeasureTheory.Integrable
                    (fun p : ℝ × ℝ => f l (x1 - a.1, p.1, p.2))
                    (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) := by
                  have hcs2 : HasCompactSupport (fun p : ℝ × ℝ => f l (x1 - a.1, p.1, p.2)) := by
                    obtain ⟨R0, hR0⟩ := (hf l).1.2.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ)
                    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) (max R0 0)) ?_
                    intro p hp
                    have hb := hR0 (subset_tsupport _ hp)
                    rw [Metric.mem_closedBall, dist_zero_right] at hb ⊢
                    exact le_trans (le_max_right _ _) (le_trans hb (le_max_left _ _))
                  have hc2 : Continuous (fun p : ℝ × ℝ => f l (x1 - a.1, p.1, p.2)) := by
                    have hT : Continuous (fun p : ℝ × ℝ => (x1 - a.1, p.1, p.2)) := by fun_prop
                    exact (hf l).1.1.continuous.comp hT
                  exact hc2.integrable_of_hasCompactSupport hcs2
                rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod _ hslice1,
                  MeasureTheory.integral_prod _ hslice2]
                exact MeasureTheory.integral_sub_right_eq_self
                  (fun y => ∫ z : ℝ, f l (x1 - a.1, y, z) ∂MeasureTheory.volume) a.2
              simp_rw [hinner]
              exact MeasureTheory.integral_sub_right_eq_self
                (fun x1 => ∫ p : ℝ × ℝ, f l (x1, p.1, p.2) ∂MeasureTheory.volume) a.1
            rw [hshift, sub_self, mul_zero]
          have hint_diff_sq : MeasureTheory.Integrable (fun ω => (X_bar diff_s ω) ^ 2) P := by
            have hexp_d := (hbounds diff_s).1
            have hdom : MeasureTheory.Integrable
                (fun ω => 2 * (Real.exp (1 * X_bar diff_s ω) + Real.exp ((-1) * X_bar diff_s ω))) P :=
              ((hexp_d 1).add (hexp_d (-1))).const_mul 2
            have hmeas_d : AEStronglyMeasurable (fun ω => (X_bar diff_s ω) ^ 2) P :=
              (((measurable_pi_apply (fun x => f l (trans3 (a.1, a.2, 0) x))).sub
                (measurable_pi_apply (f l))).pow_const 2).aestronglyMeasurable.congr
                (hae_diff.symm.mono fun ω hω => by
                  dsimp only at hω ⊢
                  change (ω (fun x => f l (trans3 (a.1, a.2, 0) x)) - ω (f l)) ^ 2 = _
                  rw [hω])
            refine hdom.mono' hmeas_d (Filter.Eventually.of_forall fun ω => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            simpa only [one_mul, neg_mul] using w11_sq_le_two_exp (X_bar diff_s ω)
          have hsq_ae : (fun ω => (X_bar diff_s ω) ^ 2) =ᵐ[P]
              (fun ω => (ω (fun x => f l (trans3 (a.1, a.2, 0) x)) - ω (f l)) ^ 2) :=
            hae_diff.mono fun ω hω => by dsimp only; rw [hω]
          refine ⟨hint_diff_sq.congr hsq_ae, ?_⟩
          rw [← MeasureTheory.integral_congr_ae hsq_ae]
          have hvar := (hbounds diff_s).2.1
          rw [hmean_zero] at hvar
          simp only [sub_zero] at hvar
          refine hvar.trans (le_of_eq ?_)
          congr 1; congr 1; ext x
          have hx : diff_s x = f l (trans3 (a.1, a.2, 0) x) - f l x := by
            change (1 : ℝ) * f l (trans3 (a.1, a.2, 0) x) + (-1 : ℝ) * f l x = _
            ring
          rw [hx]
        have hHa_sq_bound : ∀ ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ,
            ‖Ha ω‖ ^ 2 ≤ (∑ l : Fin d, K l ^ 2) *
              ∑ l : Fin d, (ω (fun x => f l (trans3 (a.1, a.2, 0) x)) - ω (f l)) ^ 2 := fun ω => by
          have h1 : ‖Ha ω‖ ≤ ∑ l : Fin d, K l * |ω (fun x => f l (trans3 (a.1, a.2, 0) x)) - ω (f l)| := by
            simp only [Ha, Ga, hG]
            exact hLip _ _
          have h2 : ‖Ha ω‖ ^ 2 ≤ (∑ l : Fin d, K l * |ω (fun x => f l (trans3 (a.1, a.2, 0) x)) - ω (f l)|) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
            (fun l => K l) (fun l => |ω (fun x => f l (trans3 (a.1, a.2, 0) x)) - ω (f l)|)
          simpa only [sq_abs] using h2.trans h3
        have hHa_sq_int : MeasureTheory.Integrable (fun ω => ‖Ha ω‖ ^ 2) P := by
          have hdom : MeasureTheory.Integrable (fun ω => (∑ l : Fin d, K l ^ 2) *
              ∑ l : Fin d, (ω (fun x => f l (trans3 (a.1, a.2, 0) x)) - ω (f l)) ^ 2) P :=
            (MeasureTheory.integrable_finsetSum _ fun l _ => (hcoord_diff l).1).const_mul _
          refine hdom.mono' ((h𝒜_meas Ha hHa_mem).norm.pow_const 2).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hHa_sq_bound ω
        have hHa_refl_int : MeasureTheory.Integrable (fun ω => ‖Ha (ϑ ω)‖ ^ 2) P :=
          (MeasureTheory.integrable_map_measure (μ := P)
            (((h𝒜_meas Ha hHa_mem).norm.pow_const 2).aestronglyMeasurable
              (μ := MeasureTheory.Measure.map ϑ P))
            (hmp_refl.measurable.aemeasurable (μ := P))).mp (by rw [hmp_refl.map_eq]; exact hHa_sq_int)
        have hHa_prod_int : MeasureTheory.Integrable (fun ω => star (Ha (ϑ ω)) * Ha ω) P := by
          have hdom : MeasureTheory.Integrable (fun ω => (‖Ha (ϑ ω)‖ ^ 2 + ‖Ha ω‖ ^ 2) / 2) P :=
            (hHa_refl_int.add hHa_sq_int).div_const 2
          have hmeas : AEStronglyMeasurable (fun ω => star (Ha (ϑ ω)) * Ha ω) P :=
            ((Complex.continuous_conj.measurable.comp
              ((h𝒜_meas Ha hHa_mem).comp hmp_refl.measurable)).mul
                (h𝒜_meas Ha hHa_mem)).aestronglyMeasurable
          refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
          rw [norm_mul, norm_star]
          nlinarith [sq_nonneg (‖Ha (ϑ ω)‖ - ‖Ha ω‖)]
        have hre_le : (∫ ω, star (Ha (ϑ ω)) * Ha ω ∂P).re ≤ ∫ ω, ‖Ha ω‖ ^ 2 ∂P := by
          have h1 : (∫ ω, star (Ha (ϑ ω)) * Ha ω ∂P).re ≤ ‖∫ ω, star (Ha (ϑ ω)) * Ha ω ∂P‖ :=
            Complex.re_le_norm _
          have h2 : ‖∫ ω, star (Ha (ϑ ω)) * Ha ω ∂P‖ ≤ ∫ ω, ‖star (Ha (ϑ ω)) * Ha ω‖ ∂P :=
            MeasureTheory.norm_integral_le_integral_norm _
          have h3 : ∫ ω, ‖star (Ha (ϑ ω)) * Ha ω‖ ∂P ≤ ∫ ω, (‖Ha (ϑ ω)‖ ^ 2 + ‖Ha ω‖ ^ 2) / 2 ∂P :=
            MeasureTheory.integral_mono hHa_prod_int.norm ((hHa_refl_int.add hHa_sq_int).div_const 2)
              (fun ω => by rw [norm_mul, norm_star]; nlinarith [sq_nonneg (‖Ha (ϑ ω)‖ - ‖Ha ω‖)])
          have h4 : ∫ ω, (‖Ha (ϑ ω)‖ ^ 2 + ‖Ha ω‖ ^ 2) / 2 ∂P = ∫ ω, ‖Ha ω‖ ^ 2 ∂P := by
            rw [MeasureTheory.integral_div, MeasureTheory.integral_add hHa_refl_int hHa_sq_int]
            have hmp_eq : ∫ ω, ‖Ha (ϑ ω)‖ ^ 2 ∂P = ∫ ω, ‖Ha ω‖ ^ 2 ∂P := by
              have heq := MeasureTheory.integral_map (μ := P)
                (hmp_refl.measurable.aemeasurable (μ := P))
                (((h𝒜_meas Ha hHa_mem).norm.pow_const 2).aestronglyMeasurable
                  (μ := MeasureTheory.Measure.map ϑ P))
              rw [hmp_refl.map_eq] at heq
              exact heq.symm
            rw [hmp_eq]; ring
          linarith
        refine hre_le.trans ?_
        have hmono := MeasureTheory.integral_mono hHa_sq_int
          ((MeasureTheory.integrable_finsetSum _ fun l _ => (hcoord_diff l).1).const_mul _)
          hHa_sq_bound
        refine hmono.trans ?_
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_finsetSum _ fun l _ => (hcoord_diff l).1]
        calc (∑ l : Fin d, K l ^ 2) *
              ∑ l : Fin d, ∫ ω, (ω (fun x => f l (trans3 (a.1, a.2, 0) x)) - ω (f l)) ^ 2 ∂P
            ≤ (∑ l : Fin d, K l ^ 2) *
              ∑ l : Fin d, (C_var * ∫ x : ℝ × ℝ × ℝ, (f l (trans3 (a.1, a.2, 0) x) - f l x) ^ 2 ∂MeasureTheory.volume) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => (hcoord_diff l).2)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = C_var * (∑ l : Fin d, K l ^ 2) *
              ∑ l : Fin d, ∫ x : ℝ × ℝ × ℝ, (f l (trans3 (a.1, a.2, 0) x) - f l x) ^ 2 ∂MeasureTheory.volume := by
              rw [← Finset.mul_sum]; ring
      have hrhs_tendsto : Filter.Tendsto
          (fun a : ℝ × ℝ => C_var * (∑ l : Fin d, K l ^ 2) *
            ∑ l : Fin d, ∫ x : ℝ × ℝ × ℝ, (f l (trans3 (a.1, a.2, 0) x) - f l x) ^ 2 ∂MeasureTheory.volume)
          (nhds (0, 0)) (nhds 0) := by
        have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun l _ => hL2_coord l
        simpa only [Finset.sum_const_zero, mul_zero] using
          hsum.const_mul (C_var * ∑ l : Fin d, K l ^ 2)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tendsto
        (fun a => sq_nonneg _) hbound_a
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    simp only [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun a => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  have hV_cont_all : ∀ u : H_OS, Continuous (fun a : ℝ × ℝ => V a u) := by
    intro u
    rw [continuous_iff_continuousAt]
    intro a0
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    -- Pick `v ∈ ι '' 𝒜_cyl` within `ε / 3` of `u`
    have hu_mem : u ∈ closure (ι '' 𝒜_cyl) := by rw [hdense]; trivial
    rw [Metric.mem_closure_iff] at hu_mem
    obtain ⟨v, ⟨G, hG, rfl⟩, huv⟩ := hu_mem (ε / 3) (by positivity)
    rw [dist_eq_norm] at huv
    have hG_ev := Metric.tendsto_nhds.mp (hV_cont_zero_cyl G hG) (ε / 3) (by positivity)
    have hsub_cont : Filter.Tendsto (fun a : ℝ × ℝ => a - a0) (nhds a0) (nhds (0, 0)) := by
      have h1 : Continuous (fun a : ℝ × ℝ => a - a0) := continuous_id.sub continuous_const
      rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl]
      simpa only [ContinuousAt, sub_self] using h1.continuousAt (x := a0)
    filter_upwards [hsub_cont.eventually hG_ev] with a ha
    rw [dist_eq_norm] at ha ⊢
    have hshift : ‖V a u - V a0 u‖ = ‖V (a - a0) u - u‖ := by
      have h1 : V a u = V a0 (V (a - a0) u) := by
        rw [← hV_add a0 (a - a0) u, add_sub_cancel]
      rw [h1, ← map_sub, hV_norm a0]
    rw [hshift]
    calc ‖V (a - a0) u - u‖
        = ‖V (a - a0) (u - ι G) + (V (a - a0) (ι G) - ι G) + (ι G - u)‖ := by
          rw [map_sub]; abel_nf
      _ ≤ ‖V (a - a0) (u - ι G)‖ + ‖V (a - a0) (ι G) - ι G‖ + ‖ι G - u‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖u - ι G‖ + ‖V (a - a0) (ι G) - ι G‖ + ‖u - ι G‖ := by
          rw [hV_norm, norm_sub_rev (ι G) u]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  exact ⟨J, V, hJ_cyl, hJ_sq, hJ_inner, hJ_comm_S, hV_cyl, hV_zero, hV_add, hV_inner,
    hV_comm_S, hV_comm_J, hV_one, hV_cont_all⟩

/-! ### Theorem 2: Section 2, Theorem 2.1 Lévy continuity hypotheses on `𝒮(ℝ³)` -/

/-- **Section 2, Theorem 2.1 (Last step: Lévy continuity hypotheses on `𝒮(ℝ³)`).**
From the Part I clauses of Theorem F alone, verifies the hypotheses of the cited continuity
theorem on tempered distributions (`[Biermé–Durieu–Wang, arXiv:1706.09326, Theorem 2.3]`):
each lattice field `smearSchwartz k · σ` is a continuous linear functional on
`SchwartzMap (ℝ × ℝ × ℝ) ℝ` measurable in `σ`, the lattice characteristic functionals converge
pointwise to `L(f) = ∫ exp(i X_bar(f)) ∂P`, `L` satisfies the `L² + L¹` modulus bound
`‖L f - 1‖ ≤ C * (√(∫ f²) + ∫ |f|)`, and `L` is continuous at `0` in the Schwartz topology. -/
theorem sec2_thm21_schwartz_levy_continuity_hypotheses_proof
    (reg : Regime) (seq : RegimeSequence reg)
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ) :
    let pt : ℕ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let smearSchwartz : ∀ (_ : ℕ), SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ :=
      fun k f σ => (seq.S k)⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    let L : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
      fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
    -- Part I clauses of Theorem F (one shortened by dropping unused C_proxy)
    (∀ f, AEMeasurable (X_bar f) P) →
    (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
      Filter.Tendsto
        (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearSchwartz k (g l) σ : ℝ) : ℂ)) ∂(μ k))
        Filter.atTop
        (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P))) →
    (∃ (C_var c_mean : ℝ), 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    -- Conclusion (Statement 2)
    (∀ (k : ℕ) (σ : (ℤ × ℤ × ℤ) → Bool),
      ∃ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, ∀ f, T f = smearSchwartz k f σ) ∧
    (∀ (k : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ), Measurable (smearSchwartz k f)) ∧
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      Filter.Tendsto
        (fun k => ∫ σ, Complex.exp (Complex.I * (smearSchwartz k f σ : ℂ)) ∂(μ k))
        Filter.atTop (nhds (L f))) ∧
    (∃ C : ℝ, ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      ‖L f - 1‖ ≤ C * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
        ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume)) ∧
    ContinuousAt L 0 := by
  intro pt smearSchwartz L haemeas hchar ⟨C_var, c_mean, hC_var_nn, hbounds⟩
  have hR1 : ∀ k : ℕ, 1 ≤ seq.R k := fun k => le_trans (by norm_num) (seq.R_ge_three k)
  have hspin_abs : ∀ b : Bool, |spinVal b| = 1 := fun b => by cases b <;> simp [spinVal]
  -- Summability of `i ↦ f (pt (seq.R k) i) * spinVal (σ i)`
  have hsumm : ∀ (k : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (σ : (ℤ × ℤ × ℤ) → Bool),
      Summable (fun i : ℤ × ℤ × ℤ => f (pt (seq.R k) i) * spinVal (σ i)) := by
    intro k f σ
    refine Summable.of_norm_bounded (g := fun i => 256 * w11_semi4 f * w11_wt (w11_pt (seq.R k) i))
      ((w11_summable_wt (hR1 k)).mul_left _) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, hspin_abs, mul_one]
    exact w11_schwartz_abs_le_semi4 f (w11_pt (seq.R k) i)
  -- Clause 1: each `smearSchwartz k · σ` is a continuous linear functional on `𝒮(ℝ³)`
  have hclm : ∀ (k : ℕ) (σ : (ℤ × ℤ × ℤ) → Bool),
      ∃ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, ∀ f, T f = smearSchwartz k f σ := by
    intro k σ
    let Tlin : SchwartzMap (ℝ × ℝ × ℝ) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun f => smearSchwartz k f σ
        map_add' := fun f g => by
          simp only [smearSchwartz]
          have hpt : (fun i : ℤ × ℤ × ℤ => (f + g) (pt (seq.R k) i) * spinVal (σ i)) =
              fun i => f (pt (seq.R k) i) * spinVal (σ i) + g (pt (seq.R k) i) * spinVal (σ i) :=
            funext fun i => by simp [add_mul]
          rw [hpt, (hsumm k f σ).tsum_add (hsumm k g σ), mul_add]
        map_smul' := fun c f => by
          simp only [smearSchwartz, RingHom.id_apply, smul_eq_mul]
          have hpt : (fun i : ℤ × ℤ × ℤ => (c • f) (pt (seq.R k) i) * spinVal (σ i)) =
              fun i => c * (f (pt (seq.R k) i) * spinVal (σ i)) :=
            funext fun i => by simp [mul_assoc]
          rw [hpt, tsum_mul_left]; ring }
    have hbound_T : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        ‖Tlin f‖ ≤ (seq.S k)⁻¹ * (256 * (512 * (seq.R k : ℝ) ^ 3)) * w11_semi4 f := by
      intro f
      change |smearSchwartz k f σ| ≤ _
      simp only [smearSchwartz]
      rw [abs_mul, abs_of_pos (inv_pos.mpr (seq.S_pos k))]
      have htsum_le : |∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)| ≤
          256 * w11_semi4 f * (512 * (seq.R k : ℝ) ^ 3) := by
        have h1 : ‖∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)‖ ≤
            ∑' i : ℤ × ℤ × ℤ, ‖f (pt (seq.R k) i) * spinVal (σ i)‖ :=
          norm_tsum_le_tsum_norm (hsumm k f σ).norm
        have h2 : ∑' i : ℤ × ℤ × ℤ, ‖f (pt (seq.R k) i) * spinVal (σ i)‖ ≤
            ∑' i : ℤ × ℤ × ℤ, (256 * w11_semi4 f) * w11_wt (w11_pt (seq.R k) i) :=
          (hsumm k f σ).norm.tsum_le_tsum (fun i => by
            rw [Real.norm_eq_abs, abs_mul, hspin_abs, mul_one]
            exact w11_schwartz_abs_le_semi4 f (w11_pt (seq.R k) i))
            ((w11_summable_wt (hR1 k)).mul_left _)
        rw [tsum_mul_left] at h2
        have h3 := mul_le_mul_of_nonneg_left (w11_tsum_wt_le (hR1 k))
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 256) (apply_nonneg w11_semi4 f))
        rw [Real.norm_eq_abs] at h1
        exact (h1.trans h2).trans h3
      have hmul := mul_le_mul_of_nonneg_left htsum_le (inv_pos.mpr (seq.S_pos k)).le
      linarith
    have hcont0 : ContinuousAt Tlin 0 := by
      rw [ContinuousAt, map_zero, tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      have hsemi0 : Filter.Tendsto (fun f : SchwartzMap (ℝ × ℝ × ℝ) ℝ =>
          (seq.S k)⁻¹ * (256 * (512 * (seq.R k : ℝ) ^ 3)) * w11_semi4 f) (nhds 0) (nhds 0) := by
        have h0 : w11_semi4 0 = 0 := map_zero w11_semi4
        simpa only [ContinuousAt, h0, mul_zero] using
          (w11_continuous_semi4.continuousAt (x := 0)).const_mul
            ((seq.S k)⁻¹ * (256 * (512 * (seq.R k : ℝ) ^ 3)))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsemi0
        (fun _ => norm_nonneg _) hbound_T
    exact ⟨⟨Tlin, continuous_of_continuousAt_zero Tlin hcont0⟩, fun _ => rfl⟩
  -- Clause 2: measurability of `σ ↦ smearSchwartz k f σ`
  have hmeas_smear : ∀ (k : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ), Measurable (smearSchwartz k f) := by
    intro k f
    have hfin_meas : ∀ N : ℕ, Measurable (fun σ : (ℤ × ℤ × ℤ) → Bool =>
        (seq.S k)⁻¹ * ∑ i ∈ w11_box N, f (pt (seq.R k) i) * spinVal (σ i)) := fun N =>
      measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        measurable_const.mul ((measurable_of_finite spinVal).comp (measurable_pi_apply i)))
    refine measurable_of_tendsto_metrizable hfin_meas (tendsto_pi_nhds.mpr fun σ => ?_)
    have hsum_tendsto : Filter.Tendsto
        (fun N : ℕ => ∑ i ∈ w11_box N, f (pt (seq.R k) i) * spinVal (σ i))
        Filter.atTop (nhds (∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i))) :=
      (hsumm k f σ).hasSum.comp w11_tendsto_box
    exact hsum_tendsto.const_mul (seq.S k)⁻¹
  -- Clause 3: pointwise characteristic functional convergence
  have hL_tendsto : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      Filter.Tendsto
        (fun k => ∫ σ, Complex.exp (Complex.I * (smearSchwartz k f σ : ℂ)) ∂(μ k))
        Filter.atTop (nhds (L f)) := by
    intro f
    have h1 := hchar 1 (fun _ => f) (fun _ => 1)
    simpa only [Fin.sum_univ_one, one_mul] using h1
  -- Clause 4: `‖L f - 1‖ ≤ C * (√(∫ f²) + ∫ |f|)`
  have hL_bound : ∃ C : ℝ, ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      ‖L f - 1‖ ≤ C * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
        ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume) := by
    refine ⟨max (Real.sqrt C_var) |c_mean|, fun f => ?_⟩
    have hC_nn : 0 ≤ max (Real.sqrt C_var) |c_mean| := le_max_of_le_right (abs_nonneg _)
    have hexp_int : MeasureTheory.Integrable
        (fun ω => Complex.exp (Complex.I * (X_bar f ω : ℂ))) P := by
      have hm : AEStronglyMeasurable (fun ω => Complex.exp (Complex.I * (X_bar f ω : ℂ))) P :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.comp_aemeasurable
          (haemeas f)
      refine MeasureTheory.Integrable.of_bound hm 1 (Filter.Eventually.of_forall fun ω => ?_)
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hsub_eq : L f - 1 = ∫ ω, (Complex.exp (Complex.I * (X_bar f ω : ℂ)) - 1) ∂P := by
      rw [MeasureTheory.integral_sub hexp_int (MeasureTheory.integrable_const (1 : ℂ))]
      simp only [MeasureTheory.integral_const, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_smul, L]
    have hX_int : MeasureTheory.Integrable (X_bar f) P := by
      have hdom : MeasureTheory.Integrable
          (fun ω => Real.exp (1 * X_bar f ω) + Real.exp ((-1) * X_bar f ω)) P :=
        ((hbounds f).1 1).add ((hbounds f).1 (-1))
      refine hdom.mono' (haemeas f).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      simpa only [one_mul, neg_mul] using w11_abs_le_exp_sum (X_bar f ω)
    have hX_sq_int : MeasureTheory.Integrable
        (fun ω => (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2) P := by
      have hdom : MeasureTheory.Integrable
          (fun ω => 2 * (2 * (Real.exp (1 * X_bar f ω) + Real.exp ((-1) * X_bar f ω))) +
            2 * (∫ ω', X_bar f ω' ∂P) ^ 2) P :=
        ((((hbounds f).1 1).add ((hbounds f).1 (-1))).const_mul 2 |>.const_mul 2).add
          (MeasureTheory.integrable_const _)
      refine hdom.mono' (((haemeas f).aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2)
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := w11_sq_le_two_exp (X_bar f ω)
      simp only [one_mul, neg_mul]
      nlinarith [sq_nonneg (X_bar f ω + ∫ ω', X_bar f ω' ∂P)]
    have hpt_exp : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := fun x => by
      have hsq : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 = (2 * Real.sin (x / 2)) ^ 2 := by
        rw [mul_comm, Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq]
        have hre : (Complex.cos x + Complex.sin x * Complex.I - 1).re = Real.cos x - 1 := by
          simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
        have him : (Complex.cos x + Complex.sin x * Complex.I - 1).im = Real.sin x := by
          simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
        rw [Complex.normSq_apply, hre, him]
        have hsc := Real.sin_sq_add_cos_sq x
        have hcos2 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
          have h := Real.cos_two_mul' (x / 2)
          have h2 : 2 * (x / 2) = x := by ring
          rw [h2] at h
          linarith [Real.sin_sq_add_cos_sq (x / 2)]
        nlinarith
      have hsin : |2 * Real.sin (x / 2)| ≤ |x| := by
        have h2abs : |(2 : ℝ)| = 2 := by norm_num
        rw [abs_mul, h2abs]
        have h1 := Real.abs_sin_le_abs (x := x / 2)
        rw [abs_div, h2abs] at h1
        linarith
      have hnorm_eq : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ = |2 * Real.sin (x / 2)| := by
        have h1 := norm_nonneg (Complex.exp (Complex.I * (x : ℂ)) - 1)
        have h2 := abs_nonneg (2 * Real.sin (x / 2))
        have hsq' : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 = |2 * Real.sin (x / 2)| ^ 2 := by
          rw [sq_abs]; exact hsq
        nlinarith
      rw [hnorm_eq]; exact hsin
    have hL_le_abs : ‖L f - 1‖ ≤ ∫ ω, |X_bar f ω| ∂P := by
      rw [hsub_eq]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      exact MeasureTheory.integral_mono (hexp_int.sub (MeasureTheory.integrable_const 1)).norm
        hX_int.abs (fun ω => hpt_exp (X_bar f ω))
    have htri : ∫ ω, |X_bar f ω| ∂P ≤
        (∫ ω, |X_bar f ω - ∫ ω', X_bar f ω' ∂P| ∂P) + |∫ ω', X_bar f ω' ∂P| := by
      have hsub_int : MeasureTheory.Integrable (fun ω => |X_bar f ω - ∫ ω', X_bar f ω' ∂P|) P :=
        (hX_int.sub (MeasureTheory.integrable_const _)).abs
      have h1 : ∫ ω, |X_bar f ω| ∂P ≤
          ∫ ω, (|X_bar f ω - ∫ ω', X_bar f ω' ∂P| + |∫ ω', X_bar f ω' ∂P|) ∂P :=
        MeasureTheory.integral_mono hX_int.abs (hsub_int.add (MeasureTheory.integrable_const _))
          (fun ω => by
            have := abs_add_le (X_bar f ω - ∫ ω', X_bar f ω' ∂P) (∫ ω', X_bar f ω' ∂P)
            simpa only [sub_add_cancel] using this)
      rw [MeasureTheory.integral_add hsub_int (MeasureTheory.integrable_const _),
        MeasureTheory.integral_const, smul_eq_mul,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at h1
      exact h1
    -- Cauchy–Schwarz on probability space: `∫ |Z| ∂P ≤ √(∫ Z² ∂P)`
    have hcs_prob : ∫ ω, |X_bar f ω - ∫ ω', X_bar f ω' ∂P| ∂P ≤
        Real.sqrt (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) := by
      set V_int := ∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P
      have hV_nn : 0 ≤ V_int := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
      have h_eps : ∀ δ : ℝ, 0 < δ →
          ∫ ω, |X_bar f ω - ∫ ω', X_bar f ω' ∂P| ∂P ≤ Real.sqrt (V_int + δ) := by
        intro δ hδ
        have hs_pos : 0 < Real.sqrt (V_int + δ) := Real.sqrt_pos.mpr (by linarith)
        have hle := MeasureTheory.integral_mono
          (hX_int.sub (MeasureTheory.integrable_const (∫ ω', X_bar f ω' ∂P))).abs
          ((hX_sq_int.div_const (2 * Real.sqrt (V_int + δ))).add
            (MeasureTheory.integrable_const (Real.sqrt (V_int + δ) / 2)))
          (fun ω => by
            dsimp only
            have hdiv : 2 * Real.sqrt (V_int + δ) * |X_bar f ω - ∫ ω', X_bar f ω' ∂P| ≤
                (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 + (Real.sqrt (V_int + δ)) ^ 2 := by
              nlinarith [sq_nonneg (|X_bar f ω - ∫ ω', X_bar f ω' ∂P| - Real.sqrt (V_int + δ)),
                sq_abs (X_bar f ω - ∫ ω', X_bar f ω' ∂P)]
            have hpos2 : 0 < 2 * Real.sqrt (V_int + δ) := by positivity
            rw [← mul_le_mul_iff_right₀ hpos2]
            have hsq_r := Real.sq_sqrt (by linarith : 0 ≤ V_int + δ)
            have hrhs : (2 * Real.sqrt (V_int + δ)) *
                ((X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 / (2 * Real.sqrt (V_int + δ)) +
                  Real.sqrt (V_int + δ) / 2) =
                (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 + (Real.sqrt (V_int + δ)) ^ 2 := by
              field_simp [hs_pos.ne']
            change (2 * Real.sqrt (V_int + δ)) * |X_bar f ω - ∫ ω', X_bar f ω' ∂P| ≤
              (2 * Real.sqrt (V_int + δ)) *
                ((X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 / (2 * Real.sqrt (V_int + δ)) +
                  Real.sqrt (V_int + δ) / 2)
            rw [hrhs]
            linarith)
        simp only [Pi.sub_apply, Pi.add_apply] at hle
        rw [MeasureTheory.integral_add (hX_sq_int.div_const _) (MeasureTheory.integrable_const _),
          MeasureTheory.integral_div, MeasureTheory.integral_const, smul_eq_mul, Measure.real_def,
          measure_univ, ENNReal.toReal_one, one_mul] at hle
        refine hle.trans ?_
        have h1 : V_int / (2 * Real.sqrt (V_int + δ)) + Real.sqrt (V_int + δ) / 2 ≤
            (V_int + δ) / (2 * Real.sqrt (V_int + δ)) + Real.sqrt (V_int + δ) / 2 := by
          gcongr; linarith
        refine h1.trans (le_of_eq ?_)
        have hsq := Real.sq_sqrt (by linarith : 0 ≤ V_int + δ)
        field_simp [hs_pos.ne']
        linarith
      have htend : Filter.Tendsto (fun n : ℕ => Real.sqrt (V_int + 1 / ((n : ℝ) + 1)))
          Filter.atTop (nhds (Real.sqrt V_int)) := by
        have h0 : Filter.Tendsto (fun n : ℕ => V_int + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (V_int + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        exact (Real.continuous_sqrt.tendsto V_int).comp h0
      exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n => h_eps _ (by positivity))
    have hvar_bd : Real.sqrt (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
        Real.sqrt C_var * Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) := by
      rw [← Real.sqrt_mul hC_var_nn]
      exact Real.sqrt_le_sqrt (hbounds f).2.1
    have hmean_bd : |∫ ω', X_bar f ω' ∂P| ≤
        |c_mean| * ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume := by
      rw [(hbounds f).2.2, abs_mul]
      exact mul_le_mul_of_nonneg_left MeasureTheory.abs_integral_le_integral_abs (abs_nonneg _)
    have hsqrt_nn : 0 ≤ Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) :=
      Real.sqrt_nonneg _
    have habs_nn : 0 ≤ ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume :=
      MeasureTheory.integral_nonneg fun _ => abs_nonneg _
    calc ‖L f - 1‖
        ≤ (∫ ω, |X_bar f ω - ∫ ω', X_bar f ω' ∂P| ∂P) + |∫ ω', X_bar f ω' ∂P| :=
          hL_le_abs.trans htri
      _ ≤ Real.sqrt C_var * Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
          |c_mean| * ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume :=
          add_le_add (hcs_prob.trans hvar_bd) hmean_bd
      _ ≤ max (Real.sqrt C_var) |c_mean| * Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
          max (Real.sqrt C_var) |c_mean| * ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hsqrt_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) habs_nn)
      _ = max (Real.sqrt C_var) |c_mean| *
          (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
            ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume) := by ring
  -- Clause 5: `ContinuousAt L 0` in the Schwartz topology
  have hL_cont0 : ContinuousAt L 0 := by
    obtain ⟨C, hC⟩ := hL_bound
    have hL0 : L 0 = 1 := by
      have h0 := hC 0
      simp only [zero_apply, zero_pow two_ne_zero, abs_zero, MeasureTheory.integral_zero,
        Real.sqrt_zero, add_zero, mul_zero] at h0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    rw [ContinuousAt, hL0, tendsto_iff_norm_sub_tendsto_zero]
    let M1 : ℝ := ∫ x : ℝ × ℝ × ℝ, w11_wt x ∂MeasureTheory.volume
    let M2 : ℝ := ∫ x : ℝ × ℝ × ℝ, (w11_wt x) ^ 2 ∂MeasureTheory.volume
    have hM1_nn : 0 ≤ M1 := MeasureTheory.integral_nonneg fun x => (w11_wt_pos x).le
    have hM2_nn : 0 ≤ M2 := MeasureTheory.integral_nonneg fun x => sq_nonneg _
    have hbound_semi : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        ‖L f - 1‖ ≤ max C 0 * (256 * Real.sqrt M2 + 256 * M1) * w11_semi4 f := by
      intro f
      have hf1 : ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume ≤ 256 * M1 * w11_semi4 f := by
        have hdom := w11_integrable_wt.const_mul (256 * w11_semi4 f)
        have hmono := MeasureTheory.integral_mono
          (hdom.mono' f.continuous.abs.aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_abs]
              exact w11_schwartz_abs_le_semi4 f x))
          hdom (fun x => w11_schwartz_abs_le_semi4 f x)
        rw [MeasureTheory.integral_const_mul] at hmono
        linarith
      have hf2 : Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) ≤
          256 * Real.sqrt M2 * w11_semi4 f := by
        have hdom := w11_integrable_wt_sq.const_mul ((256 * w11_semi4 f) ^ 2)
        have hpt2 : ∀ x : ℝ × ℝ × ℝ, (f x) ^ 2 ≤ (256 * w11_semi4 f) ^ 2 * (w11_wt x) ^ 2 := fun x => by
          rw [← sq_abs (f x), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (w11_schwartz_abs_le_semi4 f x) 2
        have hmono := MeasureTheory.integral_mono
          (hdom.mono' (f.continuous.pow 2).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact hpt2 x))
          hdom hpt2
        rw [MeasureTheory.integral_const_mul] at hmono
        have hsq := Real.sqrt_le_sqrt hmono
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (by norm_num) (apply_nonneg w11_semi4 f))] at hsq
        simp only [Pi.pow_apply] at hsq
        linarith
      have hsum_nn : 0 ≤ Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
          ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume :=
        add_nonneg (Real.sqrt_nonneg _) (MeasureTheory.integral_nonneg fun _ => abs_nonneg _)
      calc ‖L f - 1‖
          ≤ C * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
              ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume) := hC f
        _ ≤ max C 0 * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
              ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume) :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) hsum_nn
        _ ≤ max C 0 * (256 * Real.sqrt M2 * w11_semi4 f + 256 * M1 * w11_semi4 f) :=
            mul_le_mul_of_nonneg_left (add_le_add hf2 hf1) (le_max_right C 0)
        _ = max C 0 * (256 * Real.sqrt M2 + 256 * M1) * w11_semi4 f := by ring
    have hrhs_tend : Filter.Tendsto
        (fun f : SchwartzMap (ℝ × ℝ × ℝ) ℝ =>
          max C 0 * (256 * Real.sqrt M2 + 256 * M1) * w11_semi4 f) (nhds 0) (nhds 0) := by
      have h0 : w11_semi4 0 = 0 := map_zero w11_semi4
      simpa only [ContinuousAt, h0, mul_zero] using
        (w11_continuous_semi4.continuousAt (x := 0)).const_mul
          (max C 0 * (256 * Real.sqrt M2 + 256 * M1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
      (fun _ => norm_nonneg _) hbound_semi
  exact ⟨hclm, hmeas_smear, hL_tendsto, hL_bound, hL_cont0⟩

end IsingStableParticles.Proofs
