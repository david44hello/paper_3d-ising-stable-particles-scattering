-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
-- Imported so that the normed structure on `ℂ` elaborates along the same instance path here as in
-- `Paper/Statements.lean`, which makes the two statement types syntactically identical.
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# (Section 5.4, Step 11B and Step 11C)

1. **Step 11B.** A multilinear, seminorm-bounded string map `Φ` evaluated on translated Schwartz
 entries `f_k(· - x_j)` is continuous in the translation parameters and grows at most
 polynomially. Growth uses `1 + ‖x‖ ≤ (1 + ‖x - a‖)(1 + ‖a‖)`. Continuity uses the
 mean-value bound `seminorm i j (T b f - T a f) ≤ K ‖b - a‖ (1 + ‖a‖ + ‖b‖)^i` with `K` built
 from the order-`(j + 1)` seminorms of `f`, followed by telescoping one list entry at a time.
2. **Step 11C.** If two closed velocity boxes have spacelike differences, some common
 `δ`-enlargement (with an extra shift of size `δ`) still does, by compactness; the large-time
 statement follows by factoring out `t`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Step 11B: translations on Schwartz space -/

section Translation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weighted derivative constant: controls `(1 + ‖x‖)^i ‖D^j f x‖`. -/
private noncomputable def weightConst (i j : ℕ) (f : SchwartzMap E ℂ) : ℝ :=
  2 ^ i * ((Finset.Iic (i, j)).sup
    (fun m : ℕ × ℕ => (SchwartzMap.seminorm ℂ m.1 m.2 : Seminorm ℂ (SchwartzMap E ℂ)))) f

private lemma weightConst_nonneg (i j : ℕ) (f : SchwartzMap E ℂ) : 0 ≤ weightConst i j f :=
  mul_nonneg (by positivity) (apply_nonneg _ _)

private lemma weighted_deriv_le (i j : ℕ) (f : SchwartzMap E ℂ) (x : E) :
    (1 + ‖x‖) ^ i * ‖iteratedFDeriv ℝ j f x‖ ≤ weightConst i j f :=
  SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (i, j)) le_rfl le_rfl f x

/-- Polynomial growth of one seminorm of a translate. -/
private lemma seminorm_translate_le (i j : ℕ) (f g : SchwartzMap E ℂ) (a : E)
    (hg : ∀ x, g x = f (x - a)) :
    SchwartzMap.seminorm ℂ i j g ≤ weightConst i j f * (1 + ‖a‖) ^ i := by
  have hfun : (g : E → ℂ) = fun x => f (x - a) := funext hg
  refine SchwartzMap.seminorm_le_bound ℂ i j g
    (mul_nonneg (weightConst_nonneg i j f) (by positivity)) fun x => ?_
  rw [hfun, iteratedFDeriv_comp_sub]
  have hx : ‖x‖ ≤ (1 + ‖x - a‖) * (1 + ‖a‖) := by
    have h1 : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by simpa using norm_add_le (x - a) a
    nlinarith [norm_nonneg (x - a), norm_nonneg a]
  calc ‖x‖ ^ i * ‖iteratedFDeriv ℝ j f (x - a)‖
      ≤ ((1 + ‖x - a‖) * (1 + ‖a‖)) ^ i * ‖iteratedFDeriv ℝ j f (x - a)‖ := by gcongr
    _ = ((1 + ‖x - a‖) ^ i * ‖iteratedFDeriv ℝ j f (x - a)‖) * (1 + ‖a‖) ^ i := by
        rw [mul_pow]; ring
    _ ≤ weightConst i j f * (1 + ‖a‖) ^ i := by
        gcongr; exact weighted_deriv_le i j f (x - a)

/-- A point of the segment between two translates of `x` has comparable weight. -/
private lemma weight_on_segment (x a b z : E) (hz : z ∈ segment ℝ (x - a) (x - b)) :
    1 + ‖x‖ ≤ (1 + ‖z‖) * (1 + ‖a‖ + ‖b‖) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have hx : x = (s • (x - a) + t • (x - b)) + (s • a + t • b) := by
    have h1 : (s + t) • x = x := by rw [hst, one_smul]
    calc x = (s + t) • x := h1.symm
      _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
  have hc : ‖s • a + t • b‖ ≤ ‖a‖ + ‖b‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    nlinarith [norm_nonneg a, norm_nonneg b]
  have h2 : ‖x‖ ≤ ‖s • (x - a) + t • (x - b)‖ + ‖s • a + t • b‖ := by
    conv_lhs => rw [hx]
    exact norm_add_le _ _
  nlinarith [norm_nonneg (s • (x - a) + t • (x - b)), norm_nonneg a, norm_nonneg b]

/-- Mean-value (Lipschitz) bound for one seminorm of a difference of translates. -/
private lemma seminorm_translate_sub_le (i j : ℕ) (f ga gb : SchwartzMap E ℂ) (a b : E)
    (hga : ∀ x, ga x = f (x - a)) (hgb : ∀ x, gb x = f (x - b)) :
    SchwartzMap.seminorm ℂ i j (gb - ga) ≤
      weightConst i (j + 1) f * (1 + ‖a‖ + ‖b‖) ^ i * ‖b - a‖ := by
  have hfa : (ga : E → ℂ) = fun x => f (x - a) := funext hga
  have hfb : (gb : E → ℂ) = fun x => f (x - b) := funext hgb
  have hK := weightConst_nonneg i (j + 1) f
  refine SchwartzMap.seminorm_le_bound ℂ i j (gb - ga) (by positivity) fun x => ?_
  have hsub : iteratedFDeriv ℝ j (gb - ga : SchwartzMap E ℂ) x =
      iteratedFDeriv ℝ j f (x - b) - iteratedFDeriv ℝ j f (x - a) := by
    have h0 : ((gb - ga : SchwartzMap E ℂ) : E → ℂ) = (gb : E → ℂ) - (ga : E → ℂ) := rfl
    rw [h0, iteratedFDeriv_sub_apply (gb.smooth j).contDiffAt (ga.smooth j).contDiffAt,
      hfa, hfb, iteratedFDeriv_comp_sub, iteratedFDeriv_comp_sub]
  have hw : 0 < (1 + ‖x‖) ^ i := by positivity
  have hmv : ‖iteratedFDeriv ℝ j f (x - b) - iteratedFDeriv ℝ j f (x - a)‖ ≤
      weightConst i (j + 1) f * (1 + ‖a‖ + ‖b‖) ^ i / (1 + ‖x‖) ^ i * ‖(x - b) - (x - a)‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (s := segment ℝ (x - a) (x - b)) (fun z _ => ?_) (fun z hz => ?_)
      (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    · exact ((f.smooth (j + 1)).differentiable_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self j)).differentiableAt
    · rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ hw]
      calc ‖iteratedFDeriv ℝ (j + 1) f z‖ * (1 + ‖x‖) ^ i
          ≤ ‖iteratedFDeriv ℝ (j + 1) f z‖ * ((1 + ‖z‖) * (1 + ‖a‖ + ‖b‖)) ^ i := by
            gcongr; exact weight_on_segment x a b z hz
        _ = ((1 + ‖z‖) ^ i * ‖iteratedFDeriv ℝ (j + 1) f z‖) * (1 + ‖a‖ + ‖b‖) ^ i := by
            rw [mul_pow]; ring
        _ ≤ weightConst i (j + 1) f * (1 + ‖a‖ + ‖b‖) ^ i := by
            gcongr; exact weighted_deriv_le i (j + 1) f z
  have hab : ‖(x - b) - (x - a)‖ = ‖b - a‖ := by
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
  rw [hsub]
  rw [hab] at hmv
  calc ‖x‖ ^ i * ‖iteratedFDeriv ℝ j f (x - b) - iteratedFDeriv ℝ j f (x - a)‖
      ≤ (1 + ‖x‖) ^ i * (weightConst i (j + 1) f * (1 + ‖a‖ + ‖b‖) ^ i / (1 + ‖x‖) ^ i *
          ‖b - a‖) := by
        gcongr
        linarith
    _ = weightConst i (j + 1) f * (1 + ‖a‖ + ‖b‖) ^ i * ‖b - a‖ := by
        field_simp

/-- Translation `a ↦ f(· - a)` is continuous into Schwartz space. -/
private lemma continuous_translate (T : E → SchwartzMap E ℂ → SchwartzMap E ℂ)
    (hT : ∀ a f x, T a f x = f (x - a)) (f : SchwartzMap E ℂ) :
    Continuous fun a => T a f := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  refine ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).2 ?_
  rintro ⟨i, j⟩ ε hε
  have hcont : Continuous fun b : E =>
      weightConst i (j + 1) f * (1 + ‖a‖ + ‖b‖) ^ i * ‖b - a‖ := by fun_prop
  have hlim := hcont.tendsto a
  rw [sub_self, norm_zero, mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with b hb
  exact (seminorm_translate_sub_le i j f (T a f) (T b f) a b (hT a f) (hT b f)).trans_lt hb

/-- The finite seminorm sum occurring in the temperedness bound. -/
private noncomputable def seminormSum (J : ℕ) (f : SchwartzMap E ℂ) : ℝ :=
  ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1), SchwartzMap.seminorm ℂ i j f

private lemma seminormSum_nonneg (J : ℕ) (f : SchwartzMap E ℂ) : 0 ≤ seminormSum J f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _

private lemma seminormSum_zero (J : ℕ) : seminormSum J (0 : SchwartzMap E ℂ) = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => map_zero _

private lemma continuous_seminormSum (J : ℕ) :
    Continuous (seminormSum J : SchwartzMap E ℂ → ℝ) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (i, j)

/-- Polynomial growth of the seminorm sum of a translate. -/
private lemma seminormSum_translate_le (T : E → SchwartzMap E ℂ → SchwartzMap E ℂ)
    (hT : ∀ a f x, T a f x = f (x - a)) (J : ℕ) (f : SchwartzMap E ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a, seminormSum J (T a f) ≤ K * (1 + ‖a‖) ^ J := by
  refine ⟨∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1), weightConst i j f,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => weightConst_nonneg _ _ _,
    fun a => ?_⟩
  unfold seminormSum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (seminorm_translate_le i j f (T a f) a (hT a f)).trans ?_
  have hiJ : i ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [norm_nonneg a]) hiJ) (weightConst_nonneg _ _ _)

/-- Polynomial growth of a product of seminorm sums of translates along a list. -/
private lemma listProd_translate_le {r : ℕ} (T : E → SchwartzMap E ℂ → SchwartzMap E ℂ)
    (hT : ∀ a f x, T a f x = f (x - a)) (J : ℕ) (L : List (Fin r × SchwartzMap E ℂ)) :
    ∃ (K : ℝ) (M : ℕ), 0 ≤ K ∧ ∀ x : Fin r → E,
      (L.map fun p => seminormSum J (T (x p.1) p.2)).prod ≤ K * (1 + ‖x‖) ^ M := by
  induction L with
  | nil => exact ⟨1, 0, zero_le_one, fun x => by simp⟩
  | cons p L ih =>
    obtain ⟨K, M, hK, hL⟩ := ih
    obtain ⟨K', hK', hp⟩ := seminormSum_translate_le T hT J p.2
    refine ⟨K' * K, J + M, mul_nonneg hK' hK, fun x => ?_⟩
    rw [List.map_cons, List.prod_cons]
    have hprod : 0 ≤ (L.map fun p => seminormSum J (T (x p.1) p.2)).prod := by
      refine List.prod_nonneg fun y hy => ?_
      obtain ⟨p', _, rfl⟩ := List.mem_map.1 hy
      exact seminormSum_nonneg _ _
    have h1 : seminormSum J (T (x p.1) p.2) ≤ K' * (1 + ‖x‖) ^ J := by
      refine (hp (x p.1)).trans ?_
      gcongr
      exact norm_le_pi_norm x p.1
    calc seminormSum J (T (x p.1) p.2) * (L.map fun p => seminormSum J (T (x p.1) p.2)).prod
        ≤ (K' * (1 + ‖x‖) ^ J) * (K * (1 + ‖x‖) ^ M) :=
          mul_le_mul h1 (hL x) hprod (by positivity)
      _ = K' * K * (1 + ‖x‖) ^ (J + M) := by rw [pow_add]; ring

/-- Telescoping: replacing the translated tail of a string by its value at `x₀` costs `o(1)`. -/
private lemma telescope_tendsto {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] {r : ℕ}
    (Φ : List (SchwartzMap E ℂ) → H)
    (T : E → SchwartzMap E ℂ → SchwartzMap E ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (hlin : ∀ (P Q : List (SchwartzMap E ℂ)) (a b : ℂ) (f g : SchwartzMap E ℂ),
      Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap E ℂ),
      L.length = n → ‖Φ L‖ ≤ C * (L.map (seminormSum J)).prod)
    (x₀ : Fin r → E) (Q : List (Fin r × SchwartzMap E ℂ)) :
    ∀ P : List (Fin r × SchwartzMap E ℂ),
      Filter.Tendsto (fun x : Fin r → E =>
        Φ ((P.map fun p => T (x p.1) p.2) ++ (Q.map fun p => T (x p.1) p.2)) -
          Φ ((P.map fun p => T (x p.1) p.2) ++ (Q.map fun p => T (x₀ p.1) p.2)))
        (nhds x₀) (nhds 0) := by
  induction Q with
  | nil =>
    intro P
    simp only [List.map_nil, sub_self]
    exact tendsto_const_nhds
  | cons q Q ih =>
    intro P
    have h1 := ih (P ++ [q])
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append] at h1
    have h2 : Filter.Tendsto (fun x : Fin r → E =>
        Φ ((P.map fun p => T (x p.1) p.2) ++
            T (x q.1) q.2 :: (Q.map fun p => T (x₀ p.1) p.2)) -
          Φ ((P.map fun p => T (x p.1) p.2) ++
            T (x₀ q.1) q.2 :: (Q.map fun p => T (x₀ p.1) p.2)))
        (nhds x₀) (nhds 0) := by
      obtain ⟨C, J, hC⟩ := hbound (P.length + (Q.length + 1))
      have hentry : ∀ p : Fin r × SchwartzMap E ℂ,
          Continuous fun x : Fin r → E => T (x p.1) p.2 := fun p =>
        (continuous_translate T hT p.2).comp (continuous_apply p.1)
      have hcont : Continuous fun x : Fin r → E =>
          C * ((P.map fun p => seminormSum J (T (x p.1) p.2)).prod *
            (seminormSum J (T (x q.1) q.2 - T (x₀ q.1) q.2) *
              (Q.map fun p => seminormSum J (T (x₀ p.1) p.2)).prod)) := by
        refine continuous_const.mul ((continuous_list_prod P fun p _ =>
          (continuous_seminormSum J).comp (hentry p)).mul (Continuous.mul ?_ continuous_const))
        exact (continuous_seminormSum J).comp ((hentry q).sub continuous_const)
      have hlim := hcont.tendsto x₀
      rw [sub_self, seminormSum_zero, zero_mul, mul_zero, mul_zero] at hlim
      refine squeeze_zero_norm (fun x => ?_) hlim
      have hdiff : T (x q.1) q.2 - T (x₀ q.1) q.2 =
          (1 : ℂ) • T (x q.1) q.2 + (-1 : ℂ) • T (x₀ q.1) q.2 := by
        rw [one_smul, neg_one_smul, sub_eq_add_neg]
      have hΦ := hlin (P.map fun p => T (x p.1) p.2) (Q.map fun p => T (x₀ p.1) p.2) 1 (-1)
        (T (x q.1) q.2) (T (x₀ q.1) q.2)
      rw [one_smul ℂ (Φ _), neg_one_smul ℂ (Φ _), ← sub_eq_add_neg, ← hdiff] at hΦ
      rw [← hΦ]
      refine (hC _ (by simp)).trans (le_of_eq ?_)
      simp only [List.map_append, List.map_cons, List.map_map, List.prod_append, List.prod_cons,
        Function.comp_def]
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun x => ?_
    simp only [List.map_cons, sub_add_sub_cancel]

end Translation

/-- **Section 5.4, Step 11B (Translated Wightman strings are continuous and polynomially bounded).**
For any multilinear tempered string map `Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H` and
translations `T a f x = f (x - a)`, the translated string
`Ψ x = Φ (List.ofFn (fun j => (U j).map (T (x j)))).flatten` is continuous in `x : Fin r → ℝ³`
and satisfies `‖Ψ x‖ ≤ C * (1 + ‖x‖)^M`. -/
theorem sec5_step11B_translated_strings_continuous_polynomial_growth_proof
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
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
    (r : ℕ) (U : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) :
    let Ψ : (Fin r → ℝ × ℝ × ℝ) → H := fun x =>
      Φ (List.ofFn (fun j => (U j).map (T (x j)))).flatten
    Continuous Ψ ∧ ∃ (C : ℝ) (M : ℕ), ∀ x, ‖Ψ x‖ ≤ C * (1 + ‖x‖) ^ M := by
  intro Ψ
  let L : List (Fin r × SchwartzMap (ℝ × ℝ × ℝ) ℂ) :=
    (List.ofFn fun j => (U j).map fun f => (j, f)).flatten
  have hΨ : ∀ x, Ψ x = Φ (L.map fun p => T (x p.1) p.2) := by
    intro x
    simp only [Ψ, L, List.map_flatten, List.map_ofFn, Function.comp_def, List.map_map]
  have hbound' : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L.length = n → ‖Φ L‖ ≤ C * (L.map (seminormSum J)).prod := hbound
  refine ⟨continuous_iff_continuousAt.2 fun x₀ => ?_, ?_⟩
  · have h := telescope_tendsto Φ T hT hlin hbound' x₀ L []
    simp only [List.map_nil, List.nil_append] at h
    refine tendsto_sub_nhds_zero_iff.1 (h.congr fun x => ?_)
    rw [hΨ x, hΨ x₀]
  · obtain ⟨C, J, hC⟩ := hbound' L.length
    obtain ⟨K, M, hK, hL⟩ := listProd_translate_le T hT J L
    refine ⟨|C| * K, M, fun x => ?_⟩
    have hprod : 0 ≤ (L.map fun p => seminormSum J (T (x p.1) p.2)).prod := by
      refine List.prod_nonneg fun y hy => ?_
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
      exact seminormSum_nonneg _ _
    have h1 := hC (L.map fun p => T (x p.1) p.2) (List.length_map _)
    rw [List.map_map] at h1
    rw [hΨ x]
    calc ‖Φ (L.map fun p => T (x p.1) p.2)‖
        ≤ C * (L.map fun p => seminormSum J (T (x p.1) p.2)).prod := h1
      _ ≤ |C| * (L.map fun p => seminormSum J (T (x p.1) p.2)).prod :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hprod
      _ ≤ |C| * (K * (1 + ‖x‖) ^ M) := mul_le_mul_of_nonneg_left (hL x) (abs_nonneg C)
      _ = |C| * K * (1 + ‖x‖) ^ M := by ring

/-! ### Step 11C: velocity boxes -/

/-- The `δ`-enlarged coordinate box. -/
private def fatBox (a b : ℝ × ℝ × ℝ) (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (a.1 - δ, a.2.1 - δ, a.2.2 - δ) (b.1 + δ, b.2.1 + δ, b.2.2 + δ)

private lemma fatBox_mono (a b : ℝ × ℝ × ℝ) {δ ε : ℝ} (h : δ ≤ ε) :
    fatBox a b δ ⊆ fatBox a b ε :=
  Set.Icc_subset_Icc
    ⟨sub_le_sub_left h _, sub_le_sub_left h _, sub_le_sub_left h _⟩
    ⟨add_le_add_right h _, add_le_add_right h _, add_le_add_right h _⟩

/-- A point in every enlarged box lies in the original box. -/
private lemma mem_Icc_of_forall_fatBox {a b w : ℝ × ℝ × ℝ}
    (h : ∀ δ : ℝ, 0 < δ → w ∈ fatBox a b δ) : w ∈ Set.Icc a b := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact le_of_forall_pos_le_add fun δ hδ => sub_le_iff_le_add.1 (h δ hδ).1.1
  · exact le_of_forall_pos_le_add fun δ hδ => sub_le_iff_le_add.1 (h δ hδ).1.2.1
  · exact le_of_forall_pos_le_add fun δ hδ => sub_le_iff_le_add.1 (h δ hδ).1.2.2
  · exact le_of_forall_pos_le_add fun δ hδ => (h δ hδ).2.1
  · exact le_of_forall_pos_le_add fun δ hδ => (h δ hδ).2.2.1
  · exact le_of_forall_pos_le_add fun δ hδ => (h δ hδ).2.2.2

/-- Compactness: a common enlargement of the boxes, with an extra shift, stays spacelike. -/
private lemma exists_uniform_spacelike_enlargement (lo hi lo' hi' : ℝ × ℝ × ℝ)
    (hsep : ∀ w ∈ Set.Icc lo hi, ∀ w' ∈ Set.Icc lo' hi',
      (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ fatBox lo hi δ, ∀ w' ∈ fatBox lo' hi' δ, ∀ u : ℝ × ℝ × ℝ, ‖u‖ ≤ δ →
      (w - w' + u).2.2 ^ 2 < (w - w' + u).1 ^ 2 + (w - w' + u).2.1 ^ 2 := by
  let K : ℝ → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) := fun δ =>
    fatBox lo hi δ ×ˢ fatBox lo' hi' δ ×ˢ Metric.closedBall 0 δ
  let bad : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    {p | (p.1 - p.2.1 + p.2.2).1 ^ 2 + (p.1 - p.2.1 + p.2.2).2.1 ^ 2 ≤
      (p.1 - p.2.1 + p.2.2).2.2 ^ 2}
  have hKcompact : ∀ δ, IsCompact (K δ) := fun δ =>
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 δ))
  have hKmono : ∀ {δ ε : ℝ}, δ ≤ ε → K δ ⊆ K ε := fun h =>
    Set.prod_mono (fatBox_mono _ _ h)
      (Set.prod_mono (fatBox_mono _ _ h) (Metric.closedBall_subset_closedBall h))
  have hbad : IsClosed bad := isClosed_le (by fun_prop) (by fun_prop)
  have hdir : Directed (· ⊇ ·) fun δ : Set.Ioi (0 : ℝ) => K δ ∩ bad := fun δ ε =>
    ⟨⟨min δ.1 ε.1, lt_min δ.2 ε.2⟩,
      Set.inter_subset_inter_left _ (hKmono (min_le_left _ _)),
      Set.inter_subset_inter_left _ (hKmono (min_le_right _ _))⟩
  have hempty : Disjoint (K 1) (⋂ δ : Set.Ioi (0 : ℝ), K δ ∩ bad) := by
    refine Set.disjoint_left.2 fun p _ hp => ?_
    have hp' : ∀ δ : ℝ, 0 < δ → p ∈ K δ ∩ bad := fun δ hδ => Set.mem_iInter.1 hp ⟨δ, hδ⟩
    have hw := mem_Icc_of_forall_fatBox fun δ hδ => (hp' δ hδ).1.1
    have hw' := mem_Icc_of_forall_fatBox fun δ hδ => (hp' δ hδ).1.2.1
    have hu : p.2.2 = 0 := by
      refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_)
      rw [zero_add]
      exact mem_closedBall_zero_iff.1 (hp' δ hδ).1.2.2
    have hle : (p.1 - p.2.1 + p.2.2).1 ^ 2 + (p.1 - p.2.1 + p.2.2).2.1 ^ 2 ≤
      (p.1 - p.2.1 + p.2.2).2.2 ^ 2 := (hp' 1 one_pos).2
    rw [hu, add_zero] at hle
    exact absurd (hsep _ hw _ hw') (not_lt.2 hle)
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  obtain ⟨δ₀, hδ₀⟩ := (hKcompact 1).elim_directed_family_closed
    (fun δ : Set.Ioi (0 : ℝ) => K δ ∩ bad)
    (fun δ => (hKcompact δ).isClosed.inter hbad) hempty hdir
  refine ⟨min δ₀.1 1, lt_min δ₀.2 one_pos, fun w hw w' hw' u hu => ?_⟩
  have hmem : ((w, w', u) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) ∈ K (min δ₀.1 1) :=
    ⟨hw, hw', mem_closedBall_zero_iff.2 hu⟩
  by_contra hcon
  exact Set.disjoint_left.1 hδ₀ (hKmono (min_le_right _ _) hmem)
    ⟨hKmono (min_le_left _ _) hmem, not_lt.1 hcon⟩

/-- **Section 5.4, Step 11C (Spacelike velocity boxes remain spacelike for large times).**
If every `w ∈ Set.Icc lo hi` and `w' ∈ Set.Icc lo' hi'` have spacelike difference
`(w - w').2.2² < (w - w').1² + (w - w').2.1²`, then there is `δ > 0` such that for every
compact-support radius `ρ`, for all sufficiently large `|t|`, `t • w - t • w' + y` is spacelike
for all `w ∈ Box lo hi δ`, `w' ∈ Box lo' hi' δ`, and `‖y‖ ≤ ρ`. -/
theorem sec5_step11C_velocity_boxes_spacelike_for_large_times_proof
    (lo hi lo' hi' : ℝ × ℝ × ℝ)
    (hsep : ∀ w ∈ Set.Icc lo hi, ∀ w' ∈ Set.Icc lo' hi',
      (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) :
    let Sl : (ℝ × ℝ × ℝ) → Prop := fun z => z.2.2 ^ 2 < z.1 ^ 2 + z.2.1 ^ 2
    let Box : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ → Set (ℝ × ℝ × ℝ) := fun a b δ =>
      Set.Icc (a.1 - δ, a.2.1 - δ, a.2.2 - δ) (b.1 + δ, b.2.1 + δ, b.2.2 + δ)
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, ∃ T0 : ℝ, ∀ t : ℝ, T0 ≤ |t| →
      ∀ w ∈ Box lo hi δ, ∀ w' ∈ Box lo' hi' δ, ∀ y : ℝ × ℝ × ℝ, ‖y‖ ≤ ρ →
        Sl (t • w - t • w' + y) := by
  intro Sl Box
  obtain ⟨δ, hδ, hpos⟩ := exists_uniform_spacelike_enlargement lo hi lo' hi' hsep
  refine ⟨δ, hδ, fun ρ => ⟨max 1 (|ρ| / δ), fun t ht w hw w' hw' y hy => ?_⟩⟩
  have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
  have habs : 0 < |t| := one_pos.trans_le ht1
  have ht0 : t ≠ 0 := abs_pos.1 habs
  have hu : ‖t⁻¹ • y‖ ≤ δ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ habs]
    have h1 : |ρ| ≤ |t| * δ := (div_le_iff₀ hδ).1 ((le_max_right _ _).trans ht)
    exact hy.trans ((le_abs_self ρ).trans h1)
  have h := hpos w hw w' hw' (t⁻¹ • y) hu
  have hfactor : t • w - t • w' + y = t • (w - w' + t⁻¹ • y) := by
    rw [smul_add, smul_sub, smul_inv_smul₀ ht0]
  change (t • w - t • w' + y).2.2 ^ 2 <
    (t • w - t • w' + y).1 ^ 2 + (t • w - t • w' + y).2.1 ^ 2
  rw [hfactor]
  have ht2 : 0 < t ^ 2 := by positivity
  calc (t • (w - w' + t⁻¹ • y)).2.2 ^ 2 = t ^ 2 * (w - w' + t⁻¹ • y).2.2 ^ 2 := mul_pow _ _ _
    _ < t ^ 2 * ((w - w' + t⁻¹ • y).1 ^ 2 + (w - w' + t⁻¹ • y).2.1 ^ 2) :=
        mul_lt_mul_of_pos_left h ht2
    _ = (t • (w - w' + t⁻¹ • y)).1 ^ 2 + (t • (w - w' + t⁻¹ • y)).2.1 ^ 2 := by
        rw [mul_add, ← mul_pow, ← mul_pow]; rfl

end IsingStableParticles.Proofs
