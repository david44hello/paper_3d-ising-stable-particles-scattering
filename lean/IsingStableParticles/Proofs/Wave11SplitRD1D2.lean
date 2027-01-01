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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: joining lemmas D1, D2a and D2b

1. **D1, vector temperedness.** The hermitian relation `W4` moves the entries of the left list to
 the right one at a time, so `⟪Φ L, Φ L⟫ = ⟪Φ [], Φ (rev (conj L) ++ L)⟫`. Conjugation preserves
 the Schwartz seminorms, so the vacuum bound for length `2n` bounds `‖Φ L‖ ^ 2` by a constant
 times the square of the seminorm product.
2. **D2a, spectral measure.** Push the SNAG measure forward by the reflection
 `(k₁, k₂, k₀) ↦ (-k₁, -k₂, k₀)`, which turns the Euclidean pairing into the Minkowski pairing.
 The cone support and the formula for `R_t` are the two uniqueness-type hypotheses applied to the
 new measure.
3. **D2b, mass gap.** For `ψ` orthogonal to `Ω` the embedding gives `‖R_t t ψ‖ ≤ exp (-m t) ‖ψ‖`,
 hence `∫ exp (-t k₀) dμ ≤ exp (-m t) ‖ψ‖ ^ 2`. By Markov's inequality, mass `c` on
 `{k₀ ≤ m - δ}` forces `c exp (δ t) ≤ ‖ψ‖ ^ 2` for all `t ≥ 0`, so `c = 0`.
-/

public section

namespace IsingStableParticles.Proofs

open MeasureTheory
open scoped BigOperators

/-- Pointwise complex conjugation on Schwartz functions. -/
private noncomputable def d1Conj (f : SchwartzMap (ℝ × ℝ × ℝ) ℂ) :
    SchwartzMap (ℝ × ℝ × ℝ) ℂ :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) f

private lemma d1Conj_apply (f : SchwartzMap (ℝ × ℝ × ℝ) ℂ) (x : ℝ × ℝ × ℝ) :
    d1Conj f x = star (f x) := rfl

private lemma d1Conj_conj (f : SchwartzMap (ℝ × ℝ × ℝ) ℂ) : d1Conj (d1Conj f) = f := by
  ext x
  rw [d1Conj_apply, d1Conj_apply, star_star]

private lemma d1_seminorm_conj_le (i j : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℂ) :
    SchwartzMap.seminorm ℂ i j (d1Conj f) ≤ SchwartzMap.seminorm ℂ i j f := by
  refine SchwartzMap.seminorm_le_bound ℂ i j _ (apply_nonneg _ _) fun x => ?_
  have hcomp : (⇑(d1Conj f) : ℝ × ℝ × ℝ → ℂ) = ⇑Complex.conjLIE ∘ ⇑f := rfl
  rw [hcomp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
  exact SchwartzMap.le_seminorm ℂ i j f x

/-- Conjugation preserves every Schwartz seminorm. -/
private lemma d1_seminorm_conj (i j : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℂ) :
    SchwartzMap.seminorm ℂ i j (d1Conj f) = SchwartzMap.seminorm ℂ i j f := by
  refine le_antisymm (d1_seminorm_conj_le i j f) ?_
  simpa only [d1Conj_conj] using d1_seminorm_conj_le i j (d1Conj f)

/-- Moving the whole left list to the right slot. -/
private lemma d1_inner_append {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (hW4 : ∀ f f_c : SchwartzMap (ℝ × ℝ × ℝ) ℂ, (∀ x, f_c x = star (f x)) →
      ∀ P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
        @inner ℂ H _ (Φ P) (Φ (f :: Q')) = @inner ℂ H _ (Φ (f_c :: P)) (Φ Q'))
    (P : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) :
    ∀ Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      @inner ℂ H _ (Φ P) (Φ Q') = @inner ℂ H _ (Φ []) (Φ ((P.map d1Conj).reverse ++ Q')) := by
  induction P with
  | nil => intro Q'; rfl
  | cons gg P ih =>
    intro Q'
    have hstep := hW4 (d1Conj gg) gg (fun x => by rw [d1Conj_apply, star_star]) P Q'
    rw [← hstep, ih]
    simp

/-- **Section 5, Joining Lemma D1 (W2 vector temperedness from VEV temperedness `a2` + `W4`).**
Standalone local-premise lemma: moving the entries of `Φ L'` from the left slot to the right slot
via hermitian adjoint `W4` expresses `‖Φ L'‖² = ⟪Φ [], Φ (rev(conj L') ++ L')⟫`, giving `W2`
from `a2` for length `2n` and `p_c J (conj f) = p_c J f`. -/
public theorem sec5_D1_W2_temperedness_from_vev_proof
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H) :
    let p_c : ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℂ → ℝ := fun J g =>
      ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
        SchwartzMap.seminorm ℂ i j g
    -- W4 hermitian field
    (∀ f f_c : SchwartzMap (ℝ × ℝ × ℝ) ℂ, (∀ x, f_c x = star (f x)) →
      ∀ P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
        @inner ℂ H _ (Φ P) (Φ (f :: Q')) = @inner ℂ H _ (Φ (f_c :: P)) (Φ Q')) →
    -- a2 VEV temperedness
    (∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L'.length = n → ‖@inner ℂ H _ (Φ []) (Φ L')‖ ≤ C * (L'.map (p_c J)).prod) →
    -- Conclusion: W2 vector temperedness
    (∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L'.length = n → ‖Φ L'‖ ≤ C * (L'.map (p_c J)).prod) := by
  intro p_c hW4 ha2 n
  obtain ⟨C₀, J, hbound⟩ := ha2 (n + n)
  refine ⟨Real.sqrt (max C₀ 0), J, fun L' hL' => ?_⟩
  have hpconj : p_c J ∘ d1Conj = p_c J := by
    funext gg
    simp only [p_c, Function.comp_apply, d1_seminorm_conj]
  have hprod_nonneg : 0 ≤ (L'.map (p_c J)).prod := by
    refine List.prod_nonneg fun aa haa => ?_
    obtain ⟨gg, -, rfl⟩ := List.mem_map.1 haa
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => apply_nonneg _ _
  have hprod : (((L'.map d1Conj).reverse ++ L').map (p_c J)).prod =
      (L'.map (p_c J)).prod ^ 2 := by
    rw [List.map_append, List.prod_append, List.map_reverse, List.prod_reverse, List.map_map,
      hpconj, sq]
  have hsq : ‖Φ L'‖ ^ 2 ≤ max C₀ 0 * (L'.map (p_c J)).prod ^ 2 := by
    calc ‖Φ L'‖ ^ 2 = ‖@inner ℂ H _ (Φ L') (Φ L')‖ := by
          rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
      _ = ‖@inner ℂ H _ (Φ []) (Φ ((L'.map d1Conj).reverse ++ L'))‖ := by
          rw [d1_inner_append Φ hW4]
      _ ≤ C₀ * (((L'.map d1Conj).reverse ++ L').map (p_c J)).prod :=
          hbound _ (by simp [hL'])
      _ = C₀ * (L'.map (p_c J)).prod ^ 2 := by rw [hprod]
      _ ≤ max C₀ 0 * (L'.map (p_c J)).prod ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) hprod_nonneg) two_ne_zero).1 ?_
  rwa [mul_pow, Real.sq_sqrt (le_max_right _ _)]

/-- **Section 5, Joining Lemma D2a (Spectral measure `(E, μ)` with Minkowski convention, forward
cone, and `R_t = e^{-tH}` from `SNAG` + `a3` + `b`).** -/
public theorem sec5_D2a_W8_from_SNAG_and_a3_b_proof
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (R_t : ℝ → (H →L[ℂ] H)) :
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k a =>
      k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
    -- SNAG output for U (standard Euclidean dot product in exponent)
    (∃ (E₀ : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
      (μ₀ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
      (_ : ∀ ψ, MeasureTheory.IsFiniteMeasure (μ₀ ψ)),
      (∀ A, MeasurableSet A → ∀ ψ, ((μ₀ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E₀ A ψ)) ∧
      (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E₀ A ψ) φ = @inner ℂ H _ ψ (E₀ A φ)) ∧
      (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E₀ (A ∩ A') ψ = E₀ A (E₀ A' ψ)) ∧
      (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
        ∫ k : ℝ × ℝ × ℝ,
          Complex.exp (Complex.I * ((k.1 * a.1 + k.2.1 * a.2.1 + k.2.2 * a.2.2 : ℝ) : ℂ))
            ∂(μ₀ ψ))) →
    -- (a3) Spectrum in closed forward cone
    (∀ (ψ : H) (ν : MeasureTheory.Measure (ℝ × ℝ × ℝ)),
      MeasureTheory.IsFiniteMeasure ν →
      (∀ a, @inner ℂ H _ ψ (U a ψ) =
        ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂ν) →
      ν {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) →
    -- (b) R_t = exp(-t H)
    (∀ (ψ : H) (ν : MeasureTheory.Measure (ℝ × ℝ × ℝ)),
      MeasureTheory.IsFiniteMeasure ν →
      (∀ a, @inner ℂ H _ ψ (U a ψ) =
        ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂ν) →
      ∀ t : ℝ, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
        ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂ν : ℝ) : ℂ)) →
    -- Conclusion: W8 (without gap, which comes from D2b or a4+a5)
    ∃ (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
      (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
      (_ : ∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)),
      (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) ∧
      (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)) ∧
      (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)) ∧
      (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
        ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ ψ)) ∧
      (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
        ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ ψ) : ℝ) : ℂ)) ∧
      (∀ ψ, μ ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) := by
  intro mink hsnag ha3 hb
  obtain ⟨E₀, μ₀, hfin, hmass, hsymm, hinter, hfourier⟩ := hsnag
  let flip3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun k => (-k.1, -k.2.1, k.2.2)
  have hflip : Measurable flip3 := by fun_prop
  have hfin' : ∀ ψ, IsFiniteMeasure (Measure.map flip3 (μ₀ ψ)) := fun ψ =>
    haveI := hfin ψ
    Measure.isFiniteMeasure_map (μ₀ ψ) flip3
  have hU : ∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ))
        ∂(Measure.map flip3 (μ₀ ψ)) := by
    intro ψ a
    have hcont : Continuous fun k : ℝ × ℝ × ℝ =>
        Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) := by
      simp only [mink]
      fun_prop
    rw [integral_map hflip.aemeasurable hcont.aestronglyMeasurable, hfourier]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    have hpair : k.1 * a.1 + k.2.1 * a.2.1 + k.2.2 * a.2.2 = mink (flip3 k) a := by
      simp only [mink, flip3]
      ring
    simp only [hpair]
  refine ⟨fun A => E₀ (flip3 ⁻¹' A), fun ψ => Measure.map flip3 (μ₀ ψ), hfin', ?_, ?_, ?_, hU,
    fun ψ => hb ψ _ (hfin' ψ) (hU ψ), fun ψ => ha3 ψ _ (hfin' ψ) (hU ψ)⟩
  · intro A hA ψ
    rw [Measure.map_apply hflip hA]
    exact hmass _ (hflip hA) ψ
  · exact fun A hA => hsymm _ (hflip hA)
  · exact fun A A' hA hA' => hinter _ _ (hflip hA) (hflip hA')

/-- A finite measure on `{0 ≤ e}` whose Laplace transform in `e` is at most `exp (-m t) M` has no
mass on `{e < m}`. -/
private lemma d2b_laplace_gap {X : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (en : X → ℝ) (hen : Measurable en) (hpos : ∀ᵐ k ∂ν, 0 ≤ en k) (mm M : ℝ)
    (hlap : ∀ t : ℝ, 0 ≤ t → ∫ k, Real.exp (-t * en k) ∂ν ≤ Real.exp (-mm * t) * M) :
    ν {k | en k < mm} = 0 := by
  have hint : ∀ t : ℝ, 0 ≤ t → Integrable (fun k => Real.exp (-t * en k)) ν := by
    intro t ht
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hpos] with k hk
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
    nlinarith [mul_nonneg ht hk]
  -- Mass on `{e ≤ m - δ}` would make `exp (δ t)` bounded.
  have hzero : ∀ δ : ℝ, 0 < δ → ν {k | en k ≤ mm - δ} = 0 := by
    intro δ hδ
    by_contra hne
    set cc : ℝ := ν.real {k | en k ≤ mm - δ} with hcc
    have hc : 0 < cc := ENNReal.toReal_pos hne (measure_ne_top _ _)
    have hexp : ∀ t : ℝ, 0 ≤ t → cc * Real.exp (δ * t) ≤ M := by
      intro t ht
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun k => (Real.exp_pos (-t * en k)).le) (hint t ht)
        (Real.exp (-t * (mm - δ)))
      have hsub : {k | en k ≤ mm - δ} ⊆
          {k | Real.exp (-t * (mm - δ)) ≤ Real.exp (-t * en k)} := by
        intro k hk
        have hk' : en k ≤ mm - δ := hk
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left hk' ht]
      have hchain : Real.exp (-t * (mm - δ)) * cc ≤ Real.exp (-mm * t) * M :=
        ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
          hmarkov).trans (hlap t ht)
      have hsplit : Real.exp (-t * (mm - δ)) = Real.exp (-mm * t) * Real.exp (δ * t) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hsplit, mul_assoc] at hchain
      have hcancel := le_of_mul_le_mul_left hchain (Real.exp_pos _)
      linarith [mul_comm cc (Real.exp (δ * t))]
    have hM : 0 ≤ M := by
      have hh := hexp 0 le_rfl
      rw [mul_zero, Real.exp_zero, mul_one] at hh
      exact hc.le.trans hh
    have hbig := hexp (M / (cc * δ)) (by positivity)
    have hlin := Real.add_one_le_exp (δ * (M / (cc * δ)))
    have hval : cc * (δ * (M / (cc * δ)) + 1) = M + cc := by
      field_simp
    have hmul := mul_le_mul_of_nonneg_left hlin hc.le
    linarith
  have hcover : {k | en k < mm} ⊆ ⋃ n : ℕ, {k | en k ≤ mm - 1 / ((n : ℝ) + 1)} := by
    intro k hk
    have hk' : en k < mm := hk
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hk')
    have hle : en k ≤ mm - 1 / ((n : ℝ) + 1) := by linarith
    exact Set.mem_iUnion.2 ⟨n, hle⟩
  exact measure_mono_null hcover (measure_iUnion_null fun n => hzero _ (by positivity))

/-- **Section 5, Joining Lemma D2b (Spectral gap `μ ψ {k⁰ < m} = 0` for `ψ ⊥ Ω` from Theorem F's
`S_semi` gap via the Step 6' isometric embedding `j : H →L[ℝ] H_OS`).**
Eliminates the need for `a4` (unique vacuum) and `a5` (mass gap) in Input 1! -/
public theorem sec5_D2b_mass_gap_from_F_via_embedding_proof
    {H H_OS : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (Ω : H)
    (R_t : ℝ → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
    (oneVec iVec : H_OS)
    (J : H_OS →L[ℝ] H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (j : H →L[ℝ] H_OS)
    (m : ℝ) :
    (∀ u v : H, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H _ u v).re) →
    (∀ u : H, j (Complex.I • u) = J (j u)) →
    j Ω = oneVec →
    J oneVec = iVec →
    (∀ t : ℝ, 0 ≤ t → ∀ u : H, j (R_t t u) = S_semi t (j u)) →
    (∀ v : H_OS, @inner ℝ H_OS _ oneVec v = 0 → @inner ℝ H_OS _ iVec v = 0 →
      ∀ t : ℝ, 0 ≤ t → ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖) →
    (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
      ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ ψ) : ℝ) : ℂ)) →
    (∀ ψ, μ ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) →
    ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 → μ ψ {k | k.2.2 < m} = 0 := by
  intro hj hjJ hΩ hJ hjR hgap hlaplace hcone ψ hψ
  have hnorm : ∀ u : H, ‖j u‖ = ‖u‖ := by
    intro u
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [← real_inner_self_eq_norm_sq, hj]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) u
  have horth_one : @inner ℝ H_OS _ oneVec (j ψ) = 0 := by
    rw [← hΩ, hj, hψ, Complex.zero_re]
  have horth_i : @inner ℝ H_OS _ iVec (j ψ) = 0 := by
    rw [← hJ, ← hΩ, ← hjJ, hj, inner_smul_left, hψ, mul_zero, Complex.zero_re]
  have hdecay : ∀ t : ℝ, 0 ≤ t → ‖R_t t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖ := by
    intro t ht
    rw [← hnorm (R_t t ψ), hjR t ht, ← hnorm ψ]
    exact hgap (j ψ) horth_one horth_i t ht
  refine d2b_laplace_gap (μ ψ) (fun k => k.2.2) (by fun_prop) ?_ m (‖ψ‖ ^ 2) fun t ht => ?_
  · have hae : ∀ᵐ k ∂(μ ψ), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 := ae_iff.2 (hcone ψ)
    exact hae.mono fun k hk => hk.1
  · have hre : ∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ ψ) =
        (@inner ℂ H _ ψ (R_t t ψ)).re := by
      rw [hlaplace ψ t ht, Complex.ofReal_re]
    calc ∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ ψ)
        = (@inner ℂ H _ ψ (R_t t ψ)).re := hre
      _ ≤ ‖@inner ℂ H _ ψ (R_t t ψ)‖ := Complex.re_le_norm _
      _ ≤ ‖ψ‖ * ‖R_t t ψ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ψ‖ * (Real.exp (-m * t) * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left (hdecay t ht) (norm_nonneg _)
      _ = Real.exp (-m * t) * ‖ψ‖ ^ 2 := by ring

end IsingStableParticles.Proofs
