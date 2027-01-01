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

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# (Section 5), joining lemma D5: the four-point Wick identity in Euclidean time

The input is the four-point Wick identity for Wightman functions on Schwartz tests. The output is
the same identity for the random field on four tests with strictly ordered time supports.

1. **Wick defect.** `d5Wick` is the four-point defect as a polynomial in the moments of all
 increasing sub-tuples of `(0, 1, 2, 3)`.
2. **Fubini.** Integrating the pointwise defect against a product of tests gives the defect of the
 smeared moments (`d5_wick_integral`).
3. **Analytic continuation.** The smeared moments along `τ l = t l + w * s l` are holomorphic in
 `w` on the upper half-plane, and their vertical limits at every real point are Wightman functions
 of time-shifted tests. So the smeared defect has zero vertical limits, and D4 gives zero.
4. **Points.** Testing against products of bump functions removes the smearing. At purely
 imaginary times this is the identity for the Schwinger functions at every time-ordered
 configuration.
5. **Field moments.** Smear with the real tests, apply `d2`, and expand the centred moments.
-/

public section

namespace IsingStableParticles.Proofs

open Filter MeasureTheory
open scoped BigOperators Topology

/-- A point of three-dimensional space-time, time last. -/
private abbrev D5Pt : Type := ℝ × ℝ × ℝ

/-- Lebesgue measure on finitely many space-time points is a Haar measure. -/
private lemma d5_haar (n : ℕ) : (volume : Measure (Fin n → D5Pt)).IsAddHaarMeasure := by
  have h2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have h3 : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))).IsAddHaarMeasure
  exact Measure.pi.isAddHaarMeasure fun _ : Fin n => (volume : Measure (ℝ × ℝ × ℝ))

/-! ### The Wick defect -/

/-- The four-point Wick defect: fourth joint cumulant of the raw moments `mm`, written as the raw
centred moment minus the three products of covariances. -/
private def d5Wick {R : Type} [CommRing R] (mm : ∀ n : ℕ, (Fin n → Fin 4) → R) : R :=
  (mm 4 id - mm 1 ![0] * mm 3 ![1, 2, 3] - mm 1 ![1] * mm 3 ![0, 2, 3] -
      mm 1 ![2] * mm 3 ![0, 1, 3] - mm 1 ![3] * mm 3 ![0, 1, 2] +
      mm 1 ![0] * mm 1 ![1] * mm 2 ![2, 3] + mm 1 ![0] * mm 1 ![2] * mm 2 ![1, 3] +
      mm 1 ![0] * mm 1 ![3] * mm 2 ![1, 2] + mm 1 ![1] * mm 1 ![2] * mm 2 ![0, 3] +
      mm 1 ![1] * mm 1 ![3] * mm 2 ![0, 2] + mm 1 ![2] * mm 1 ![3] * mm 2 ![0, 1] -
      3 * mm 1 ![0] * mm 1 ![1] * mm 1 ![2] * mm 1 ![3]) -
    ((mm 2 ![0, 1] - mm 1 ![0] * mm 1 ![1]) * (mm 2 ![2, 3] - mm 1 ![2] * mm 1 ![3]) +
      (mm 2 ![0, 2] - mm 1 ![0] * mm 1 ![2]) * (mm 2 ![1, 3] - mm 1 ![1] * mm 1 ![3]) +
      (mm 2 ![0, 3] - mm 1 ![0] * mm 1 ![3]) * (mm 2 ![1, 2] - mm 1 ![1] * mm 1 ![2]))

/-- The defect only sees strictly increasing index tuples. -/
private lemma d5Wick_congr {R : Type} [CommRing R] {mm mm' : ∀ n : ℕ, (Fin n → Fin 4) → R}
    (h : ∀ n (u : Fin n → Fin 4), StrictMono u → mm n u = mm' n u) : d5Wick mm = d5Wick mm' := by
  unfold d5Wick
  rw [h 4 id strictMono_id, h 1 ![0] (by decide), h 1 ![1] (by decide), h 1 ![2] (by decide),
    h 1 ![3] (by decide), h 2 ![0, 1] (by decide), h 2 ![0, 2] (by decide),
    h 2 ![0, 3] (by decide), h 2 ![1, 2] (by decide), h 2 ![1, 3] (by decide),
    h 2 ![2, 3] (by decide), h 3 ![0, 1, 2] (by decide), h 3 ![0, 1, 3] (by decide),
    h 3 ![0, 2, 3] (by decide), h 3 ![1, 2, 3] (by decide)]

/-- The defect is continuous in the moments. -/
private lemma d5Wick_tendsto {ι : Type} {ll : Filter ι} {mm : ∀ n : ℕ, (Fin n → Fin 4) → ι → ℂ}
    {aa : ∀ n : ℕ, (Fin n → Fin 4) → ℂ}
    (h : ∀ n (u : Fin n → Fin 4), StrictMono u → Tendsto (mm n u) ll (𝓝 (aa n u))) :
    Tendsto (fun i => d5Wick fun n u => mm n u i) ll (𝓝 (d5Wick aa)) := by
  have h4 := h 4 id strictMono_id
  have a0 := h 1 ![0] (by decide)
  have a1 := h 1 ![1] (by decide)
  have a2 := h 1 ![2] (by decide)
  have a3 := h 1 ![3] (by decide)
  have b01 := h 2 ![0, 1] (by decide)
  have b02 := h 2 ![0, 2] (by decide)
  have b03 := h 2 ![0, 3] (by decide)
  have b12 := h 2 ![1, 2] (by decide)
  have b13 := h 2 ![1, 3] (by decide)
  have b23 := h 2 ![2, 3] (by decide)
  have c012 := h 3 ![0, 1, 2] (by decide)
  have c013 := h 3 ![0, 1, 3] (by decide)
  have c023 := h 3 ![0, 2, 3] (by decide)
  have c123 := h 3 ![1, 2, 3] (by decide)
  exact ((((((((((((h4.sub (a0.mul c123)).sub (a1.mul c023)).sub (a2.mul c013)).sub
    (a3.mul c012)).add ((a0.mul a1).mul b23)).add ((a0.mul a2).mul b13)).add
    ((a0.mul a3).mul b12)).add ((a1.mul a2).mul b03)).add ((a1.mul a3).mul b02)).add
    ((a2.mul a3).mul b01)).sub ((((tendsto_const_nhds (x := (3 : ℂ))).mul a0).mul a1).mul a2
      |>.mul a3))).sub
    ((((b01.sub (a0.mul a1)).mul (b23.sub (a2.mul a3))).add
      ((b02.sub (a0.mul a2)).mul (b13.sub (a1.mul a3)))).add
      ((b03.sub (a0.mul a3)).mul (b12.sub (a1.mul a2))))

/-- The defect is holomorphic in a parameter when the moments are. -/
private lemma d5Wick_differentiableOn {U : Set ℂ} {mm : ∀ n : ℕ, (Fin n → Fin 4) → ℂ → ℂ}
    (h : ∀ n (u : Fin n → Fin 4), StrictMono u → DifferentiableOn ℂ (mm n u) U) :
    DifferentiableOn ℂ (fun w => d5Wick fun n u => mm n u w) U := by
  have h4 := h 4 id strictMono_id
  have a0 := h 1 ![0] (by decide)
  have a1 := h 1 ![1] (by decide)
  have a2 := h 1 ![2] (by decide)
  have a3 := h 1 ![3] (by decide)
  have b01 := h 2 ![0, 1] (by decide)
  have b02 := h 2 ![0, 2] (by decide)
  have b03 := h 2 ![0, 3] (by decide)
  have b12 := h 2 ![1, 2] (by decide)
  have b13 := h 2 ![1, 3] (by decide)
  have b23 := h 2 ![2, 3] (by decide)
  have c012 := h 3 ![0, 1, 2] (by decide)
  have c013 := h 3 ![0, 1, 3] (by decide)
  have c023 := h 3 ![0, 2, 3] (by decide)
  have c123 := h 3 ![1, 2, 3] (by decide)
  exact ((((((((((((h4.sub (a0.mul c123)).sub (a1.mul c023)).sub (a2.mul c013)).sub
    (a3.mul c012)).add ((a0.mul a1).mul b23)).add ((a0.mul a2).mul b13)).add
    ((a0.mul a3).mul b12)).add ((a1.mul a2).mul b03)).add ((a1.mul a3).mul b02)).add
    ((a2.mul a3).mul b01)).sub ((((differentiableOn_const (3 : ℂ)).mul a0).mul a1).mul a2
      |>.mul a3))).sub
    ((((b01.sub (a0.mul a1)).mul (b23.sub (a2.mul a3))).add
      ((b02.sub (a0.mul a2)).mul (b13.sub (a1.mul a3)))).add
      ((b03.sub (a0.mul a3)).mul (b12.sub (a1.mul a2))))

/-- The defect commutes with the inclusion of the reals. -/
private lemma d5Wick_ofReal (mm : ∀ n : ℕ, (Fin n → Fin 4) → ℝ) :
    ((d5Wick mm : ℝ) : ℂ) = d5Wick fun n u => ((mm n u : ℝ) : ℂ) := by
  unfold d5Wick
  push_cast
  rfl

/-! ### Integrals with values -/

/-- `ff` is integrable with integral `cc`. -/
private def D5HI {α 𝕜 : Type} [MeasurableSpace α] [RCLike 𝕜] (μ : Measure α) (ff : α → 𝕜)
    (cc : 𝕜) : Prop :=
  Integrable ff μ ∧ ∫ x, ff x ∂μ = cc

section HI

variable {α 𝕜 : Type} [MeasurableSpace α] [RCLike 𝕜] {μ : Measure α} {ff gg : α → 𝕜} {aa bb : 𝕜}

private lemma D5HI.add (hf : D5HI μ ff aa) (hg : D5HI μ gg bb) :
    D5HI μ (fun x => ff x + gg x) (aa + bb) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private lemma D5HI.sub (hf : D5HI μ ff aa) (hg : D5HI μ gg bb) :
    D5HI μ (fun x => ff x - gg x) (aa - bb) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

private lemma D5HI.smul (cc : 𝕜) (hf : D5HI μ ff aa) :
    D5HI μ (fun x => cc * ff x) (cc * aa) :=
  ⟨hf.1.const_mul cc, by rw [integral_const_mul, hf.2]⟩

private lemma D5HI.integral_eq (hf : D5HI μ ff aa) (h : ∀ x, gg x = ff x) (hab : aa = bb) :
    ∫ x, gg x ∂μ = bb := by
  rw [← hab, ← hf.2]
  exact integral_congr_ae (Eventually.of_forall h)

end HI

/-! ### Fubini for groups of variables -/

/-- If the index set splits into two groups, the integral of a product of functions of the two
groups of variables is the product of the integrals. -/
private lemma d5_split {ι ι₁ ι₂ : Type} [Fintype ι] [Fintype ι₁] [Fintype ι₂]
    (u : ι₁ → ι) (v : ι₂ → ι) (h : Function.Bijective (Sum.elim u v))
    {ff : (ι₁ → D5Pt) → ℂ} {gg : (ι₂ → D5Pt) → ℂ} {aa bb : ℂ}
    (hf : D5HI volume ff aa) (hg : D5HI volume gg bb) :
    D5HI volume (fun x : ι → D5Pt => ff (fun k => x (u k)) * gg (fun k => x (v k))) (aa * bb) := by
  let e : (ι₁ → D5Pt) × (ι₂ → D5Pt) ≃ᵐ (ι → D5Pt) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ => D5Pt)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : ι => D5Pt) (Equiv.ofBijective _ h))
  have he : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : ι => D5Pt) (Equiv.ofBijective _ h)).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι₁ ⊕ ι₂ => D5Pt))
  have h1 : ∀ p k, e p (u k) = p.1 k := fun p k =>
    Equiv.piCongrLeft_apply_apply (fun _ : ι => D5Pt) (Equiv.ofBijective _ h)
      ((Equiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ => D5Pt)).symm p) (Sum.inl k)
  have h2 : ∀ p k, e p (v k) = p.2 k := fun p k =>
    Equiv.piCongrLeft_apply_apply (fun _ : ι => D5Pt) (Equiv.ofBijective _ h)
      ((Equiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ => D5Pt)).symm p) (Sum.inr k)
  have hint : Integrable (fun p : (ι₁ → D5Pt) × (ι₂ → D5Pt) => ff p.1 * gg p.2) volume :=
    hf.1.mul_prod hg.1
  refine ⟨?_, ?_⟩
  · refine (he.integrable_comp_emb e.measurableEmbedding).1 (hint.congr ?_)
    exact Eventually.of_forall fun p => by simp only [Function.comp_apply, h1, h2]
  · rw [← he.integral_comp' (fun x : ι → D5Pt => ff (fun k => x (u k)) * gg (fun k => x (v k))),
      ← hf.2, ← hg.2]
    simp only [h1, h2]
    exact integral_prod_mul ff gg

/-- Three groups of variables. -/
private lemma d5_split3 {ι ι₁ ι₂ ι₃ : Type} [Fintype ι] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (u : ι₁ → ι) (v : ι₂ → ι) (w : ι₃ → ι)
    (h : Function.Bijective (Sum.elim u (Sum.elim v w)))
    {ff : (ι₁ → D5Pt) → ℂ} {gg : (ι₂ → D5Pt) → ℂ} {hh : (ι₃ → D5Pt) → ℂ} {aa bb cc : ℂ}
    (hf : D5HI volume ff aa) (hg : D5HI volume gg bb) (hh' : D5HI volume hh cc) :
    D5HI volume (fun x : ι → D5Pt =>
      ff (fun k => x (u k)) * (gg (fun k => x (v k)) * hh (fun k => x (w k))))
      (aa * (bb * cc)) := by
  have hid : Function.Bijective (Sum.elim (Sum.inl : ι₂ → ι₂ ⊕ ι₃) Sum.inr) := by
    rw [Sum.elim_inl_inr]
    exact Function.bijective_id
  exact d5_split u (Sum.elim v w) h hf (d5_split Sum.inl Sum.inr hid hg hh')

/-- Two pairs of groups of variables. -/
private lemma d5_split4 {ι ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] (u : ι₁ → ι) (v : ι₂ → ι) (w : ι₃ → ι) (z : ι₄ → ι)
    (h : Function.Bijective (Sum.elim (Sum.elim u v) (Sum.elim w z)))
    {f₁ : (ι₁ → D5Pt) → ℂ} {f₂ : (ι₂ → D5Pt) → ℂ} {f₃ : (ι₃ → D5Pt) → ℂ} {f₄ : (ι₄ → D5Pt) → ℂ}
    {aa bb cc dd : ℂ} (h₁ : D5HI volume f₁ aa) (h₂ : D5HI volume f₂ bb)
    (h₃ : D5HI volume f₃ cc) (h₄ : D5HI volume f₄ dd) :
    D5HI volume (fun x : ι → D5Pt =>
      (f₁ (fun k => x (u k)) * f₂ (fun k => x (v k))) *
        (f₃ (fun k => x (w k)) * f₄ (fun k => x (z k)))) ((aa * bb) * (cc * dd)) := by
  have hid : Function.Bijective (Sum.elim (Sum.inl : ι₁ → ι₁ ⊕ ι₂) Sum.inr) := by
    rw [Sum.elim_inl_inr]
    exact Function.bijective_id
  have hid' : Function.Bijective (Sum.elim (Sum.inl : ι₃ → ι₃ ⊕ ι₄) Sum.inr) := by
    rw [Sum.elim_inl_inr]
    exact Function.bijective_id
  exact d5_split (Sum.elim u v) (Sum.elim w z) h (d5_split Sum.inl Sum.inr hid h₁ h₂)
    (d5_split Sum.inl Sum.inr hid' h₃ h₄)

/-- Fubini for the Wick defect: smearing the pointwise defect gives the defect of the smeared
moments. -/
private lemma d5_wick_integral (kk : ∀ n : ℕ, (Fin n → Fin 4) → (Fin n → D5Pt) → ℂ)
    (φ : Fin 4 → D5Pt → ℂ)
    (hint : ∀ n (u : Fin n → Fin 4), StrictMono u →
      Integrable (fun y : Fin n → D5Pt => kk n u y * ∏ k, φ (u k) (y k)) volume) :
    ∫ x : Fin 4 → D5Pt, d5Wick (fun n u => kk n u (fun k => x (u k))) * ∏ l, φ l (x l) =
      d5Wick (fun n u => ∫ y : Fin n → D5Pt, kk n u y * ∏ k, φ (u k) (y k)) := by
  have hh : ∀ n (u : Fin n → Fin 4), StrictMono u →
      D5HI volume (fun y : Fin n → D5Pt => kk n u y * ∏ k, φ (u k) (y k))
        (∫ y : Fin n → D5Pt, kk n u y * ∏ k, φ (u k) (y k)) := fun n u hu => ⟨hint n u hu, rfl⟩
  have h4 := hh 4 id strictMono_id
  have a0 := hh 1 ![0] (by decide)
  have a1 := hh 1 ![1] (by decide)
  have a2 := hh 1 ![2] (by decide)
  have a3 := hh 1 ![3] (by decide)
  have b01 := hh 2 ![0, 1] (by decide)
  have b02 := hh 2 ![0, 2] (by decide)
  have b03 := hh 2 ![0, 3] (by decide)
  have b12 := hh 2 ![1, 2] (by decide)
  have b13 := hh 2 ![1, 3] (by decide)
  have b23 := hh 2 ![2, 3] (by decide)
  have c012 := hh 3 ![0, 1, 2] (by decide)
  have c013 := hh 3 ![0, 1, 3] (by decide)
  have c023 := hh 3 ![0, 2, 3] (by decide)
  have c123 := hh 3 ![1, 2, 3] (by decide)
  have t0 := d5_split (ι := Fin 4) ![0] ![1, 2, 3] (by decide) a0 c123
  have t1 := d5_split (ι := Fin 4) ![1] ![0, 2, 3] (by decide) a1 c023
  have t2 := d5_split (ι := Fin 4) ![2] ![0, 1, 3] (by decide) a2 c013
  have t3 := d5_split (ι := Fin 4) ![3] ![0, 1, 2] (by decide) a3 c012
  have p0 := d5_split (ι := Fin 4) ![0, 1] ![2, 3] (by decide) b01 b23
  have p1 := d5_split (ι := Fin 4) ![0, 2] ![1, 3] (by decide) b02 b13
  have p2 := d5_split (ι := Fin 4) ![0, 3] ![1, 2] (by decide) b03 b12
  have s01 := d5_split3 (ι := Fin 4) ![0] ![1] ![2, 3] (by decide) a0 a1 b23
  have s02 := d5_split3 (ι := Fin 4) ![0] ![2] ![1, 3] (by decide) a0 a2 b13
  have s03 := d5_split3 (ι := Fin 4) ![0] ![3] ![1, 2] (by decide) a0 a3 b12
  have s12 := d5_split3 (ι := Fin 4) ![1] ![2] ![0, 3] (by decide) a1 a2 b03
  have s13 := d5_split3 (ι := Fin 4) ![1] ![3] ![0, 2] (by decide) a1 a3 b02
  have s23 := d5_split3 (ι := Fin 4) ![2] ![3] ![0, 1] (by decide) a2 a3 b01
  have qq := d5_split4 (ι := Fin 4) ![0] ![1] ![2] ![3] (by decide) a0 a1 a2 a3
  have total := ((((((h4.sub t0).sub t1).sub t2).sub t3).add
    (((((s01.add s02).add s03).add s12).add s13).add s23 |>.smul 2)).sub
    ((p0.add p1).add p2)).sub (qq.smul 6)
  refine total.integral_eq (fun x => ?_) ?_
  · simp only [d5Wick, Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_two,
      Fin.prod_univ_one, id, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · unfold d5Wick
    ring

/-! ### Integrability and holomorphy of smeared kernels -/

/-- A product of continuous compactly supported functions of separate variables is continuous with
compact support, and vanishes off the product of the supports. -/
private lemma d5_prod_test {n : ℕ} (φ : Fin n → D5Pt → ℂ) (hφ : ∀ k, Continuous (φ k))
    (hc : ∀ k, HasCompactSupport (φ k)) :
    Continuous (fun y : Fin n → D5Pt => ∏ k, φ k (y k)) ∧
      HasCompactSupport (fun y : Fin n → D5Pt => ∏ k, φ k (y k)) ∧
      IsCompact (Set.univ.pi fun k => tsupport (φ k)) ∧
      ∀ y : Fin n → D5Pt, y ∉ (Set.univ.pi fun k => tsupport (φ k)) → ∏ k, φ k (y k) = 0 := by
  have hcomp : IsCompact (Set.univ.pi fun k => tsupport (φ k)) :=
    isCompact_univ_pi fun k => (hc k).isCompact
  have hzero : ∀ y : Fin n → D5Pt, y ∉ (Set.univ.pi fun k => tsupport (φ k)) →
      ∏ k, φ k (y k) = 0 := by
    intro y hy
    by_contra hne
    refine hy fun k _ => subset_tsupport _ ?_
    exact Finset.prod_ne_zero_iff.1 hne k (Finset.mem_univ k)
  refine ⟨continuous_finsetProd _ fun k _ => (hφ k).comp (continuous_apply k), ?_, hcomp, hzero⟩
  exact HasCompactSupport.intro hcomp hzero

/-- A kernel continuous on the product of the supports is integrable against the tests. -/
private lemma d5_integrable {n : ℕ} (kk : (Fin n → D5Pt) → ℂ) (φ : Fin n → D5Pt → ℂ)
    (hφ : ∀ k, Continuous (φ k)) (hc : ∀ k, HasCompactSupport (φ k))
    (hk : ContinuousOn kk (Set.univ.pi fun k => tsupport (φ k))) :
    Integrable (fun y : Fin n → D5Pt => kk y * ∏ k, φ k (y k)) volume := by
  obtain ⟨hcont, -, hcomp, hzero⟩ := d5_prod_test φ hφ hc
  refine (integrableOn_iff_integrable_of_support_subset ?_).1
    ((hk.mul hcont.continuousOn).integrableOn_compact hcomp)
  intro y hy
  by_contra hne
  exact hy (by simp only [hzero y hne, mul_zero])

/-- The integral of a jointly continuous kernel, holomorphic in a parameter, against a continuous
compactly supported function is holomorphic in the parameter. -/
private lemma d5_holo {α : Type} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ] {vv : α → ℂ → ℂ} {ψ : α → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hv : ContinuousOn (fun p : α × ℂ => vv p.1 p.2) (Set.univ ×ˢ U))
    (hd : ∀ y, DifferentiableOn ℂ (vv y) U) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    DifferentiableOn ℂ (fun w => ∫ y, vv y w * ψ y ∂μ) U := by
  intro w₀ hw₀
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU w₀ hw₀
  have hsub : Metric.closedBall w₀ (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrU
  obtain ⟨bd, hbd⟩ :=
    (hψc.isCompact.prod (isCompact_closedBall w₀ (r / 2))).exists_bound_of_continuousOn
    (hv.mono (Set.prod_mono (Set.subset_univ _) hsub))
  have hcont : ∀ w ∈ U, Continuous fun y => vv y w := fun w hw =>
    hv.comp_continuous (Continuous.prodMk_left w) fun y => ⟨Set.mem_univ _, hw⟩
  have hint : ∀ w ∈ U, Integrable (fun y => vv y w * ψ y) μ := fun w hw =>
    ((hcont w hw).mul hψ).integrable_of_hasCompactSupport hψc.mul_left
  have hderiv : ∀ y, ∀ w ∈ U, HasDerivAt (vv y) (deriv (vv y) w) w := fun y w hw =>
    ((hd y).differentiableAt (hU.mem_nhds hw)).hasDerivAt
  have hmeas : AEStronglyMeasurable (fun y => deriv (vv y) w₀ * ψ y) μ := by
    classical
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] w₀)
      (f := fun w y => if w ∈ U then (w - w₀)⁻¹ • (vv y w - vv y w₀) * ψ y else 0)
      (fun w => ?_) (Eventually.of_forall fun y => ?_)
    · by_cases hw : w ∈ U
      · simp only [ite_eq_left hw]
        exact ((((hcont w hw).sub (hcont w₀ hw₀)).const_smul (w - w₀)⁻¹).mul
          hψ).aestronglyMeasurable
      · simp only [ite_eq_right hw]
        exact aestronglyMeasurable_const
    · have h1 := ((hderiv y w₀ hw₀).tendsto_slope).mul_const (ψ y)
      refine h1.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hw₀)] with w hw
      rw [ite_eq_left hw, slope_def_module]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := μ)
    (F := fun w y => vv y w * ψ y) (F' := fun w y => deriv (vv y) w * ψ y)
    (bound := fun y => bd / (r / 4) * ‖ψ y‖) (x₀ := w₀) (s := Metric.ball w₀ (r / 4))
    (Metric.ball_mem_nhds _ (by positivity))
    (by
      filter_upwards [hU.mem_nhds hw₀] with w hw
      exact (hint w hw).aestronglyMeasurable)
    (hint w₀ hw₀) hmeas ?_ ?_ ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · refine Eventually.of_forall fun y w hw => ?_
    rw [norm_mul]
    by_cases hy : y ∈ tsupport ψ
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hball : Metric.closedBall w (r / 4) ⊆ Metric.closedBall w₀ (r / 2) := by
        intro z hz
        have h1 := Metric.mem_closedBall.1 hz
        have h2 := Metric.mem_ball.1 hw
        have h3 := dist_triangle z w w₀
        exact Metric.mem_closedBall.2 (by linarith)
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun z hz => ?_
      · refine DifferentiableOn.diffContOnCl ?_
        rw [closure_ball _ (by positivity)]
        exact (hd y).mono (hball.trans hsub)
      · exact hbd (y, z) ⟨hy, hball (Metric.sphere_subset_closedBall hz)⟩
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero, mul_zero, mul_zero]
  · exact (hψ.integrable_of_hasCompactSupport hψc).norm.const_mul _
  · refine Eventually.of_forall fun y w hw => ?_
    have hwU : w ∈ U := hsub (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)) hw)
    exact (hderiv y w hwU).mul_const (ψ y)

/-! ### Removing the smearing -/

/-- A continuous function which integrates to zero against all products of compactly supported
Schwartz functions is zero. -/
private lemma d5_delta (ff : (Fin 4 → D5Pt) → ℂ) (hf : Continuous ff)
    (h : ∀ φ : Fin 4 → SchwartzMap D5Pt ℂ, (∀ l, HasCompactSupport (φ l : D5Pt → ℂ)) →
      ∫ x : Fin 4 → D5Pt, ff x * ∏ l, φ l (x l) = 0) (x₀ : Fin 4 → D5Pt) : ff x₀ = 0 := by
  have := d5_haar 4
  by_contra hne
  have hcont : Continuous fun x => (star (ff x₀) * ff x).re :=
    Complex.continuous_re.comp (continuous_const.mul hf)
  have hpos : 0 < (star (ff x₀) * ff x₀).re := by
    have h1 : star (ff x₀) * ff x₀ = ((Complex.normSq (ff x₀) : ℝ) : ℂ) :=
      Complex.normSq_eq_conj_mul_self.symm
    rw [h1, Complex.ofReal_re]
    exact Complex.normSq_pos.2 hne
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont.continuousAt.eventually (lt_mem_nhds hpos))
  let bb : ∀ l, ContDiffBump (x₀ l) := fun l =>
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hbc : ∀ l, HasCompactSupport fun y => ((bb l y : ℝ) : ℂ) := fun l =>
    (bb l).hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have hbs : ∀ l, ContDiff ℝ (⊤ : ℕ∞) fun y => ((bb l y : ℝ) : ℂ) := fun l =>
    Complex.ofRealCLM.contDiff.comp (bb l).contDiff
  have h0 := h (fun l => (hbc l).toSchwartzMap (hbs l)) hbc
  have hprodc := d5_prod_test (fun l y => ((bb l y : ℝ) : ℂ))
    (fun l => (hbs l).continuous) hbc
  have hsupp : ∀ x : Fin 4 → D5Pt, ∏ l, bb l (x l) ≠ 0 → 0 < (star (ff x₀) * ff x).re := by
    intro x hx
    refine hball (lt_of_le_of_lt ((dist_pi_le_iff (by positivity : (0 : ℝ) ≤ r / 2)).2
      fun l => ?_) (by linarith : r / 2 < r))
    by_contra hd
    exact Finset.prod_ne_zero_iff.1 hx l (Finset.mem_univ l)
      ((bb l).zero_of_le_dist (not_le.1 hd).le)
  have hreal : ∀ x : Fin 4 → D5Pt, (star (ff x₀) * ff x).re * ∏ l, bb l (x l) =
      (star (ff x₀) * (ff x * ∏ l, ((bb l (x l) : ℝ) : ℂ))).re := by
    intro x
    rw [← mul_assoc, ← Complex.ofReal_prod, Complex.re_mul_ofReal]
  have hbcont : Continuous fun x : Fin 4 → D5Pt => ∏ l, bb l (x l) :=
    continuous_finsetProd _ fun l _ => (bb l).continuous.comp (continuous_apply l)
  have hpi : 0 < ∫ x : Fin 4 → D5Pt, (star (ff x₀) * ff x).re * ∏ l, bb l (x l) := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x₀)
      (hcont.mul hbcont) ?_ (fun x => ?_) ?_
    · refine HasCompactSupport.intro hprodc.2.2.1 fun x hx => ?_
      have h1 := hprodc.2.2.2 x hx
      rw [hreal, h1, mul_zero, mul_zero, Complex.zero_re]
    · by_cases hx : ∏ l, bb l (x l) = 0
      · simp only [hx, mul_zero, Pi.zero_apply, le_refl]
      · exact mul_nonneg (hsupp x hx).le (Finset.prod_nonneg fun l _ => (bb l).nonneg)
    · refine mul_ne_zero hpos.ne' (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
      exact ((bb l).pos_of_mem_ball (Metric.mem_ball_self (bb l).rOut_pos)).ne'
  have hint : Integrable (fun x : Fin 4 → D5Pt =>
      star (ff x₀) * (ff x * ∏ l, ((bb l (x l) : ℝ) : ℂ))) volume :=
    ((hf.mul hprodc.1).integrable_of_hasCompactSupport hprodc.2.1.mul_left).const_mul _
  have hz : ∫ x : Fin 4 → D5Pt, (star (ff x₀) * ff x).re * ∏ l, bb l (x l) = 0 := by
    simp only [hreal]
    have h1 := integral_re (𝕜 := ℂ) hint
    refine h1.trans ?_
    rw [integral_const_mul]
    have h2 : ∫ x : Fin 4 → D5Pt, ff x * ∏ l, ((bb l (x l) : ℝ) : ℂ) = 0 := h0
    rw [h2, mul_zero]
    rfl
  exact hpi.ne' hz

/-! ### Vertical limits of the smeared moments -/

/-- The smeared kernel at `s₀ + ε i` is the smeared kernel at `ε i` for the tests shifted in time by
`s₀ * s`. -/
private lemma d5_shift {n : ℕ} (vv : (Fin n → ℝ × ℝ) → (Fin n → ℂ) → ℂ) (φ φs : Fin n → D5Pt → ℂ)
    (s : Fin n → ℝ) (s₀ ε : ℝ) (hs : ∀ k y, φs k y = φ k (y + -(0, 0, s₀ * s k))) :
    ∫ y : Fin n → D5Pt, vv (fun k => ((y k).1, (y k).2.1))
        (fun k => ((y k).2.2 : ℂ) + ((s₀ : ℂ) + (ε : ℂ) * Complex.I) * (s k : ℂ)) *
          ∏ k, φ k (y k) =
      ∫ y : Fin n → D5Pt, vv (fun k => ((y k).1, (y k).2.1))
        (fun k => ((y k).2.2 : ℂ) + ((ε * s k : ℝ) : ℂ) * Complex.I) * ∏ k, φs k (y k) := by
  have := d5_haar n
  let aa : Fin n → D5Pt := fun k => (0, 0, s₀ * s k)
  rw [← integral_add_right_eq_self (μ := (volume : Measure (Fin n → D5Pt)))
    (fun y : Fin n → D5Pt => vv (fun k => ((y k).1, (y k).2.1))
        (fun k => ((y k).2.2 : ℂ) + ((ε * s k : ℝ) : ℂ) * Complex.I) * ∏ k, φs k (y k)) aa]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h1 : (fun k => (((y + aa) k).1, ((y + aa) k).2.1)) = fun k => ((y k).1, (y k).2.1) := by
    funext k
    simp only [aa, Pi.add_apply, Prod.fst_add, Prod.snd_add, add_zero]
  have h2 : (fun k => (((y + aa) k).2.2 : ℂ) + ((ε * s k : ℝ) : ℂ) * Complex.I) =
      fun k => ((y k).2.2 : ℂ) + ((s₀ : ℂ) + (ε : ℂ) * Complex.I) * (s k : ℂ) := by
    funext k
    simp only [aa, Pi.add_apply, Prod.snd_add]
    push_cast
    ring
  have h3 : ∀ k, φs k ((y + aa) k) = φ k (y k) := by
    intro k
    rw [hs k, Pi.add_apply]
    exact congrArg (φ k) (add_neg_cancel_right (y k) (aa k))
  simp only [h1, h2, h3]

/-- A compactly supported Schwartz function shifted in time is a compactly supported Schwartz
function. -/
private lemma d5_shift_test (φ : SchwartzMap D5Pt ℂ) (hc : HasCompactSupport (φ : D5Pt → ℂ))
    (aa : D5Pt) :
    ∃ φs : SchwartzMap D5Pt ℂ, HasCompactSupport (φs : D5Pt → ℂ) ∧ ∀ y, φs y = φ (y + aa) := by
  have h1 : HasCompactSupport fun y : D5Pt => φ (y + aa) :=
    hc.comp_homeomorph (Homeomorph.addRight aa)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun y : D5Pt => φ (y + aa) :=
    φ.smooth'.comp (contDiff_id.add contDiff_const)
  exact ⟨h1.toSchwartzMap h2, h1, fun _ => rfl⟩

/-! ### The kernel along complex time directions -/

/-- Along a strictly increasing direction, the times `t + w s` with `0 < im w` have strictly
increasing imaginary parts. -/
private lemma d5_dom {n : ℕ} {s : Fin n → ℝ} (hs : StrictMono s) (tt : Fin n → ℝ) {w : ℂ}
    (hw : 0 < w.im) (i j : Fin n) (hij : i < j) :
    ((tt i : ℂ) + w * (s i : ℂ)).im < ((tt j : ℂ) + w * (s j : ℂ)).im := by
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero,
    zero_add]
  exact mul_lt_mul_of_pos_left (hs hij) hw

/-- The Wick identity for smeared Wightman functions passes to the analytically continued functions
at the times `t + i s`, at every point. -/
private lemma d5_wick_continued (ww : ∀ n : ℕ, (Fin n → SchwartzMap D5Pt ℂ) → ℂ)
    (vv : ∀ n : ℕ, (Fin n → ℝ × ℝ) → (Fin n → ℂ) → ℂ)
    (e1 : ∀ n : ℕ, ContinuousOn (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℂ) => vv n p.1 p.2)
      (Set.univ ×ˢ {τ | ∀ i j, i < j → (τ i).im < (τ j).im}))
    (e2 : ∀ (n : ℕ) (x_sp : Fin n → ℝ × ℝ),
      DifferentiableOn ℂ (vv n x_sp) {τ | ∀ i j, i < j → (τ i).im < (τ j).im})
    (e3 : ∀ (n : ℕ) (φ : Fin n → SchwartzMap D5Pt ℂ) (s : Fin n → ℝ),
      (∀ i, HasCompactSupport (φ i : D5Pt → ℂ)) → (∀ i j, i < j → s i < s j) →
      Tendsto (fun ε : ℝ => ∫ x : Fin n → D5Pt,
          vv n (fun k => ((x k).1, (x k).2.1))
            (fun k => ((x k).2.2 : ℂ) + ((ε * s k : ℝ) : ℂ) * Complex.I) * ∏ k, φ k (x k))
        (𝓝[>] (0 : ℝ)) (𝓝 (ww n φ)))
    (hD4 : ∀ (h : ℂ → ℂ), DifferentiableOn ℂ h {w : ℂ | 0 < w.im} →
      (∀ s : ℝ, Tendsto (fun ε : ℝ => h ((s : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 0)) →
      ∀ w : ℂ, 0 < w.im → h w = 0)
    (hW : ∀ φ : Fin 4 → SchwartzMap D5Pt ℂ, d5Wick (fun n u => ww n fun k => φ (u k)) = 0)
    (s : Fin 4 → ℝ) (hs : StrictMono s) (x : Fin 4 → D5Pt) :
    d5Wick (fun n u => vv n (fun k => ((x (u k)).1, (x (u k)).2.1))
      (fun k => ((x (u k)).2.2 : ℂ) + Complex.I * (s (u k) : ℂ))) = 0 := by
  -- The kernel for one index tuple, at complex time parameter `w`.
  let kk : ℂ → ∀ n : ℕ, (Fin n → Fin 4) → (Fin n → D5Pt) → ℂ := fun w n u y =>
    vv n (fun k => ((y k).1, (y k).2.1)) (fun k => ((y k).2.2 : ℂ) + w * (s (u k) : ℂ))
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hjoint : ∀ n (u : Fin n → Fin 4), StrictMono u →
      ContinuousOn (fun p : (Fin n → D5Pt) × ℂ => kk p.2 n u p.1)
        (Set.univ ×ˢ {w : ℂ | 0 < w.im}) := by
    intro n u hu
    have hmap : Continuous fun p : (Fin n → D5Pt) × ℂ =>
        ((fun k => ((p.1 k).1, (p.1 k).2.1), fun k => ((p.1 k).2.2 : ℂ) + p.2 * (s (u k) : ℂ)) :
          (Fin n → ℝ × ℝ) × (Fin n → ℂ)) := by
      fun_prop
    exact (e1 n).comp hmap.continuousOn fun p hp =>
      ⟨Set.mem_univ _, d5_dom (hs.comp hu) (fun k => (p.1 k).2.2) hp.2⟩
  have hcont : ∀ w : ℂ, 0 < w.im → ∀ n (u : Fin n → Fin 4), StrictMono u →
      Continuous (kk w n u) := fun w hw n u hu =>
    (hjoint n u hu).comp_continuous (Continuous.prodMk_left w) fun y => ⟨Set.mem_univ _, hw⟩
  have hhol : ∀ n (u : Fin n → Fin 4), StrictMono u → ∀ y : Fin n → D5Pt,
      DifferentiableOn ℂ (fun w => kk w n u y) {w : ℂ | 0 < w.im} := by
    intro n u hu y
    have hline : Differentiable ℂ fun w : ℂ => fun k => ((y k).2.2 : ℂ) + w * (s (u k) : ℂ) :=
      differentiable_pi.2 fun k => (differentiable_id.mul_const _).const_add _
    exact (e2 n _).comp hline.differentiableOn fun w hw =>
      d5_dom (hs.comp hu) (fun k => (y k).2.2) hw
  have hI : (0 : ℝ) < Complex.I.im := by rw [Complex.I_im]; exact one_pos
  have hcontW : Continuous fun z : Fin 4 → D5Pt =>
      d5Wick fun n u => kk Complex.I n u fun k => z (u k) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    exact d5Wick_tendsto fun n u hu =>
      ((hcont _ hI n u hu).comp (continuous_pi fun k => continuous_apply (u k))).continuousAt
  refine d5_delta (fun z : Fin 4 → D5Pt => d5Wick fun n u => kk Complex.I n u fun k => z (u k))
    hcontW (fun φ hφc => ?_) x
  have hφ : ∀ l, Continuous (φ l : D5Pt → ℂ) := fun l => (φ l).continuous
  rw [d5_wick_integral (kk Complex.I) (fun l => φ l) fun n u hu =>
    d5_integrable _ _ (fun k => hφ (u k)) (fun k => hφc (u k)) (hcont _ hI n u hu).continuousOn]
  refine hD4 (fun w => d5Wick fun n u => ∫ y : Fin n → D5Pt, kk w n u y * ∏ k, φ (u k) (y k))
    (d5Wick_differentiableOn fun n u hu => ?_) (fun s₀ => ?_) Complex.I hI
  · obtain ⟨h1, h2, -, -⟩ := d5_prod_test (fun k => (φ (u k) : D5Pt → ℂ)) (fun k => hφ (u k))
      (fun k => hφc (u k))
    exact d5_holo (vv := fun y w => kk w n u y) hU (hjoint n u hu) (hhol n u hu) h1 h2
  · choose φs hφsc hφs using fun l => d5_shift_test (φ l) (hφc l) (-(0, 0, s₀ * s l))
    rw [← hW φs]
    refine d5Wick_tendsto fun n u hu => ?_
    refine (e3 n (fun k => φs (u k)) (fun k => s (u k)) (fun k => hφsc (u k))
      fun i j hij => hs (hu hij)).congr fun ε => ?_
    exact (d5_shift (vv n) (fun k => φ (u k)) (fun k => φs (u k)) (fun k => s (u k)) s₀ ε
      fun k y => hφs (u k) y).symm

/-! ### Centred moments of the field -/

/-- The Wick defect of the raw moments of four random variables is the centred fourth moment minus
the three products of covariances. -/
private lemma d5_centred {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (yy : Fin 4 → Ω → ℝ)
    (hint : ∀ n (u : Fin n → Fin 4), Integrable (fun ω => ∏ k, yy (u k) ω) Q)
    (h : d5Wick (fun _ u => ∫ ω, ∏ k, yy (u k) ω ∂Q) = 0) (m1 : Fin 4 → ℝ)
    (hm : ∀ l, m1 l = ∫ ω, yy l ω ∂Q) (c2 : Fin 4 → Fin 4 → ℝ)
    (hc : ∀ i j, c2 i j = ∫ ω, (yy i ω - m1 i) * (yy j ω - m1 j) ∂Q) :
    ∫ ω, ∏ l : Fin 4, (yy l ω - m1 l) ∂Q =
      c2 0 1 * c2 2 3 + c2 0 2 * c2 1 3 + c2 0 3 * c2 1 2 := by
  have hh : ∀ n (u : Fin n → Fin 4), D5HI Q (fun ω => ∏ k, yy (u k) ω)
      (∫ ω, ∏ k, yy (u k) ω ∂Q) := fun n u => ⟨hint n u, rfl⟩
  have hone : D5HI Q (fun _ => (1 : ℝ)) 1 :=
    ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]⟩
  have hm' : ∀ l, ∫ ω, ∏ k, yy (![l] k) ω ∂Q = m1 l := by
    intro l
    rw [hm l]
    exact integral_congr_ae (Eventually.of_forall fun ω => by
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero])
  have hcov : ∀ i j, c2 i j = ∫ ω, ∏ k, yy (![i, j] k) ω ∂Q - m1 i * m1 j := by
    intro i j
    have ai := hh 1 ![i]
    have aj := hh 1 ![j]
    rw [hm'] at ai aj
    rw [hc i j]
    refine ((((hh 2 ![i, j]).sub (aj.smul (m1 i))).sub (ai.smul (m1 j))).add
      (hone.smul (m1 i * m1 j))).integral_eq (fun ω => ?_) (by ring)
    simp only [Fin.prod_univ_one, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have a0 := hh 1 ![0]
  have a1 := hh 1 ![1]
  have a2 := hh 1 ![2]
  have a3 := hh 1 ![3]
  rw [hm'] at a0 a1 a2 a3
  have total := ((((((((hh 4 id).sub ((hh 3 ![1, 2, 3]).smul (m1 0))).sub
    ((hh 3 ![0, 2, 3]).smul (m1 1))).sub ((hh 3 ![0, 1, 3]).smul (m1 2))).sub
    ((hh 3 ![0, 1, 2]).smul (m1 3))).add
    (((((((hh 2 ![2, 3]).smul (m1 0 * m1 1)).add ((hh 2 ![1, 3]).smul (m1 0 * m1 2))).add
      ((hh 2 ![1, 2]).smul (m1 0 * m1 3))).add ((hh 2 ![0, 3]).smul (m1 1 * m1 2))).add
      ((hh 2 ![0, 2]).smul (m1 1 * m1 3))).add ((hh 2 ![0, 1]).smul (m1 2 * m1 3)))).sub
    (((a0.smul (m1 1 * m1 2 * m1 3)).add (a1.smul (m1 0 * m1 2 * m1 3))).add
      ((a2.smul (m1 0 * m1 1 * m1 3)).add (a3.smul (m1 0 * m1 1 * m1 2))))).add
    (hone.smul (m1 0 * m1 1 * m1 2 * m1 3)))
  refine total.integral_eq (fun ω => ?_) ?_
  · simp only [Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_one, id,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · unfold d5Wick at h
    simp only [hm'] at h
    simp only [hcov]
    linear_combination h

/-! ### The joining lemma -/

/-- **Section 5, Joining Lemma D5 (W11: 4-point Wick identity passes from Wightman to strictly
time-ordered Schwinger functions via `d2 + e1–e4 + D4`, proving `P1004–1008`).**
The hypotheses include `d2`, `e1–e4`, product integrability from `H1`, and `D4`.
The identification at imaginary ordered times uses `e4`. -/
public theorem sec5_D5_W11_four_point_identity_from_analytic_cont_proof
    (Q : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi Q]
    (X : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (S_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ × ℝ) → ℂ)
    (V_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ) → (Fin n → ℂ) → ℂ) :
    let DomD : ∀ n : ℕ, Set (Fin n → ℂ) := fun _ =>
      {τ | ∀ i j, i < j → (τ i).im < (τ j).im}
    let spaceOf : ∀ {n : ℕ}, (Fin n → ℝ × ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun x i =>
      ((x i).1, (x i).2.1)
    -- Product integrability (from H1)
    (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      MeasureTheory.Integrable (fun ω => ∏ i : Fin n, X (f i) ω) Q) →
    -- (d2) Schwinger functions on disjoint compact real Schwartz tests
    (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℝ)) →
      (∀ i j, i ≠ j → Disjoint (tsupport (f i : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (f j : (ℝ × ℝ × ℝ) → ℝ))) →
      ((∫ ω, ∏ i : Fin n, X (f i) ω ∂Q : ℝ) : ℂ) =
        ∫ x : Fin n → ℝ × ℝ × ℝ,
          S_fn n x * ∏ i : Fin n, ((f i (x i) : ℝ) : ℂ) ∂MeasureTheory.volume) →
    -- (e1–e4) Analytic continuation and identification at imaginary ordered times
    (∀ n : ℕ, ContinuousOn (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℂ) => V_fn n p.1 p.2)
      (Set.univ ×ˢ DomD n)) →
    (∀ (n : ℕ) (x_sp : Fin n → ℝ × ℝ), DifferentiableOn ℂ (V_fn n x_sp) (DomD n)) →
    (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℂ) (s : Fin n → ℝ),
      (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℂ)) →
      (∀ i j, i < j → s i < s j) →
      Filter.Tendsto
        (fun ε : ℝ =>
          ∫ x : Fin n → ℝ × ℝ × ℝ,
            V_fn n (spaceOf x) (fun l => ((x l).2.2 : ℂ) + ((ε * s l : ℝ) : ℂ) * Complex.I) *
              ∏ l : Fin n, f l (x l) ∂MeasureTheory.volume)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (@inner ℂ H _ (Φ []) (Φ (List.ofFn f))))) →
    (∀ (n : ℕ) (x : Fin n → ℝ × ℝ × ℝ),
      (∀ i j, i < j → (x i).2.2 < (x j).2.2) →
      S_fn n x = V_fn n (spaceOf x) (fun l => (((x l).2.2 : ℝ) : ℂ) * Complex.I)) →
    -- Statement of D4 (proved separately in Wave11SplitRD4)
    (∀ (h : ℂ → ℂ), DifferentiableOn ℂ h {w : ℂ | 0 < w.im} →
      (∀ s : ℝ, Filter.Tendsto (fun ε : ℝ => h ((s : ℂ) + (ε : ℂ) * Complex.I))
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds 0)) →
      ∀ w : ℂ, 0 < w.im → h w = 0) →
    -- Conclusion: W11 verbatim
    ((∀ f : Fin 4 → SchwartzMap (ℝ × ℝ × ℝ) ℂ,
        let w1 : Fin 4 → ℂ := fun i => @inner ℂ H _ (Φ []) (Φ [f i])
        let w2 : Fin 4 → Fin 4 → ℂ := fun i j => @inner ℂ H _ (Φ []) (Φ [f i, f j])
        let w3 : Fin 4 → Fin 4 → Fin 4 → ℂ := fun i j k => @inner ℂ H _ (Φ []) (Φ [f i, f j, f k])
        let w4 : ℂ := @inner ℂ H _ (Φ []) (Φ [f 0, f 1, f 2, f 3])
        let W2c : Fin 4 → Fin 4 → ℂ := fun i j => w2 i j - w1 i * w1 j
        let W4c : ℂ :=
          w4 - w1 0 * w3 1 2 3 - w1 1 * w3 0 2 3 - w1 2 * w3 0 1 3 - w1 3 * w3 0 1 2 +
          w1 0 * w1 1 * w2 2 3 + w1 0 * w1 2 * w2 1 3 + w1 0 * w1 3 * w2 1 2 +
          w1 1 * w1 2 * w2 0 3 + w1 1 * w1 3 * w2 0 2 + w1 2 * w1 3 * w2 0 1 -
          3 * w1 0 * w1 1 * w1 2 * w1 3
        W4c = W2c 0 1 * W2c 2 3 + W2c 0 2 * W2c 1 3 + W2c 0 3 * W2c 1 2) →
      ∀ g : Fin 4 → SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ l, HasCompactSupport (g l : (ℝ × ℝ × ℝ) → ℝ)) →
        (∀ l₁ l₂, l₁ < l₂ →
          ∀ x ∈ tsupport (g l₁ : (ℝ × ℝ × ℝ) → ℝ),
          ∀ y ∈ tsupport (g l₂ : (ℝ × ℝ × ℝ) → ℝ), x.2.2 < y.2.2) →
        let m1 : Fin 4 → ℝ := fun l => ∫ ω, X (g l) ω ∂Q
        let c2 : Fin 4 → Fin 4 → ℝ := fun i j =>
          ∫ ω, (X (g i) ω - m1 i) * (X (g j) ω - m1 j) ∂Q
        (∫ ω, ∏ l : Fin 4, (X (g l) ω - m1 l) ∂Q) =
          c2 0 1 * c2 2 3 + c2 0 2 * c2 1 3 + c2 0 3 * c2 1 2) := by
  intro DomD spaceOf hint d2 e1 e2 e3 e4 hD4 hW g hgc hgo m1 c2
  -- The Wick identity for the Wightman functions, as a vanishing defect.
  have hW' : ∀ φ : Fin 4 → SchwartzMap (ℝ × ℝ × ℝ) ℂ,
      d5Wick (fun n u => @inner ℂ H _ (Φ []) (Φ (List.ofFn fun k : Fin n => φ (u k)))) = 0 :=
    fun φ => sub_eq_zero.2 (hW φ)
  -- The Wick identity for the Schwinger functions at time-ordered points.
  have hS : ∀ x : Fin 4 → ℝ × ℝ × ℝ, (∀ i j, i < j → (x i).2.2 < (x j).2.2) →
      d5Wick (fun n u => S_fn n fun k => x (u k)) = 0 := by
    intro x hx
    have h1 := d5_wick_continued (fun n φ => @inner ℂ H _ (Φ []) (Φ (List.ofFn φ))) V_fn e1 e2 e3
      hD4 hW' (fun l => (x l).2.2) (fun i j hij => hx i j hij)
      (fun l => ((x l).1, (x l).2.1, 0))
    rw [← h1]
    refine d5Wick_congr fun n u hu => ?_
    rw [e4 n (fun k => x (u k)) fun i j hij => hx _ _ (hu hij)]
    refine congrArg (V_fn n _) (funext fun k => ?_)
    rw [Complex.ofReal_zero, zero_add, mul_comm]
  -- Facts about the tests.
  have hgcC : ∀ l, HasCompactSupport fun y : ℝ × ℝ × ℝ => ((g l y : ℝ) : ℂ) := fun l =>
    (hgc l).comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have hgC : ∀ l, Continuous fun y : ℝ × ℝ × ℝ => ((g l y : ℝ) : ℂ) := fun l =>
    Complex.continuous_ofReal.comp (g l).continuous
  have hts : ∀ l, tsupport (fun y : ℝ × ℝ × ℝ => ((g l y : ℝ) : ℂ)) ⊆
      tsupport (g l : (ℝ × ℝ × ℝ) → ℝ) := fun l =>
    closure_mono (Function.support_comp_subset Complex.ofReal_zero _)
  have hdisj : ∀ i j, i ≠ j → Disjoint (tsupport (g i : (ℝ × ℝ × ℝ) → ℝ))
      (tsupport (g j : (ℝ × ℝ × ℝ) → ℝ)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun y hyi hyj => ?_
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact lt_irrefl _ (hgo i j hlt y hyi y hyj)
    · exact lt_irrefl _ (hgo j i hlt y hyj y hyi)
  -- The Schwinger functions are continuous at time-ordered points.
  have hScont : ∀ n, ContinuousOn (S_fn n)
      {y : Fin n → ℝ × ℝ × ℝ | ∀ i j, i < j → (y i).2.2 < (y j).2.2} := by
    intro n
    have hmap : Continuous fun y : Fin n → ℝ × ℝ × ℝ =>
        ((fun k => ((y k).1, (y k).2.1), fun k => (((y k).2.2 : ℝ) : ℂ) * Complex.I) :
          (Fin n → ℝ × ℝ) × (Fin n → ℂ)) := by
      fun_prop
    refine ((e1 n).comp hmap.continuousOn fun y hy => ⟨Set.mem_univ _, fun i j hij => ?_⟩).congr
      fun y hy => e4 n y hy
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    exact hy i j hij
  -- Smear the pointwise identity.
  have hsm := d5_wick_integral (fun n _ => S_fn n) (fun l y => ((g l y : ℝ) : ℂ)) fun n u hu =>
    d5_integrable _ _ (fun k => hgC (u k)) (fun k => hgcC (u k))
      ((hScont n).mono fun y hy i j hij => hgo (u i) (u j) (hu hij) _
        (hts _ (hy i (Set.mem_univ i))) _ (hts _ (hy j (Set.mem_univ j))))
  have hzero : ∀ x : Fin 4 → ℝ × ℝ × ℝ,
      d5Wick (fun n u => S_fn n fun k => x (u k)) * ∏ l, ((g l (x l) : ℝ) : ℂ) = 0 := by
    intro x
    by_cases hx : x ∈ Set.univ.pi fun l => tsupport fun y : ℝ × ℝ × ℝ => ((g l y : ℝ) : ℂ)
    · rw [hS x fun i j hij => hgo i j hij _ (hts _ (hx i (Set.mem_univ i))) _
        (hts _ (hx j (Set.mem_univ j))), zero_mul]
    · rw [(d5_prod_test _ hgC hgcC).2.2.2 x hx, mul_zero]
  simp only [hzero, integral_zero] at hsm
  -- Identify the smeared Schwinger functions with the moments of the field.
  have hreal : d5Wick (fun n u => ∫ ω, ∏ k : Fin n, X (g (u k)) ω ∂Q) = 0 := by
    apply Complex.ofReal_injective
    rw [d5Wick_ofReal, Complex.ofReal_zero, hsm]
    exact d5Wick_congr fun n u hu => d2 n (fun k => g (u k)) (fun k => hgc (u k))
      fun i j hij => hdisj _ _ (hu.injective.ne hij)
  exact d5_centred (fun l => X (g l)) (fun n u => hint n fun k => g (u k)) hreal m1 (fun _ => rfl)
    c2 fun _ _ => rfl

end IsingStableParticles.Proofs
