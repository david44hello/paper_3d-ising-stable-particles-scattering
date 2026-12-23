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

import IsingStableParticles.Proofs.SpectralScatteringCore
import IsingStableParticles.Proofs.Wave11Step11BC
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# (Section 5.4, Step 12, in the language of lists)

1. **Fourier inversion** (`exists_packet`). A smooth compactly supported momentum profile has a
 Schwartz wave packet for the Minkowski pairing, and the dual transform returns the profile up to
 a nonzero constant. Obtained from inversion on `EuclideanSpace ℝ (Fin 3)` by linear changes of
 variables; the value of the constant is never needed.
2. **Lemma S** (`Sys.norm_sq_smear`). Expand the square, use unitarity and the group law, insert
 the spectral representation and exchange integrals.
3. **Prefix rule** (`Sys.prefix_rule`). Move the prefix to the left slot by hermiticity and use
 density of the vectors `Φ P`.
4. **Pair relation** (`Sys.pair_vacuum`, `Sys.pair`). The spectral measure of the smeared pair is
 carried by the momentum differences, whose Minkowski square is below `m²` by the reverse
 Cauchy-Schwarz inequality; the mass gap leaves only the origin.
5. **Annihilation** (`Sys.adjoint_kills`, `Sys.shell_kills`). The relevant transform vanishes
 almost everywhere for the spectral measure; `b_j t = b_j 0` uses the difference of two packets,
 so no differentiation under the integral sign is needed.

The helper lemmas are kept outside the public section, so only the final theorem is exported.
-/

namespace IsingStableParticles.Proofs

open scoped BigOperators

section Step12

/-- Momentum/position space `ℝ × ℝ × ℝ`, time coordinate last. -/
private abbrev E3 : Type := ℝ × ℝ × ℝ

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
    (conjS : SchwartzMap E3 ℂ → SchwartzMap E3 ℂ) (U : E3 → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure E3) : Prop where
  hT : ∀ a f x, T a f x = f (x - a)
  hconj : ∀ f x, conjS f x = star (f x)
  hlin : ∀ (P Q : List (SchwartzMap E3 ℂ)) (a b : ℂ) (f g : SchwartzMap E3 ℂ),
    Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q)
  hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap E3 ℂ), L.length = n →
    ‖Φ L‖ ≤ C * (L.map (fun f => ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
      SchwartzMap.seminorm ℂ i j f)).prod
  hshift : ∀ (f : SchwartzMap E3 ℂ) (P Q : List (SchwartzMap E3 ℂ)),
    @inner ℂ H _ (Φ P) (Φ (f :: Q)) = @inner ℂ H _ (Φ (conjS f :: P)) (Φ Q)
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
  {conjS : SchwartzMap E3 ℂ → SchwartzMap E3 ℂ} {U : E3 → (H →L[ℂ] H)}
  {μ : H → MeasureTheory.Measure E3}

omit [CompleteSpace H] in
private lemma Sys.integrable_orbit (S : Sys Φ T conjS U μ) {G : E3 → ℂ} (hG : RD G) (w : H) :
    MeasureTheory.Integrable fun x => G x • U x w :=
  hG.integrable_smul (S.hU_cont w) ‖w‖ 0 (fun x => by simp [S.hU_iso])

omit [CompleteSpace H] in
private lemma Sys.inner_orbit (S : Sys Φ T conjS U μ) (w : H) (x y : E3) :
    @inner ℂ H _ (U x w) (U y w) = ∫ k, ph (mk3 k (y - x)) ∂(μ w) := by
  let V : H →ₗᵢ[ℂ] H := ⟨(U x).toLinearMap, S.hU_iso x⟩
  have h1 : U y w = U x (U (y - x) w) := by rw [← S.hU_add, add_sub_cancel]
  rw [h1, ← S.hrep]
  exact V.inner_map_map w (U (y - x) w)

private lemma mk3_sub (k x y : E3) : mk3 k (y - x) = -(mk3 k x) + mk3 k y := by
  unfold mk3; simp only [Prod.fst_sub, Prod.snd_sub]; ring

/-- **Lemma S.** -/
private lemma Sys.norm_sq_smear (S : Sys Φ T conjS U μ) {G : E3 → ℂ} (hG : RD G) (w : H) :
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

private lemma Sys.smear_eq_zero (S : Sys Φ T conjS U μ) {G : E3 → ℂ} (hG : RD G) (w : H)
    (h0 : ∀ᵐ k ∂(μ w), ∫ x, G x * ph (mk3 k x) = 0) : ∫ x, G x • U x w = 0 := by
  have h1 := S.norm_sq_smear hG w
  have h2 : ∫ k, ‖∫ x, G x * ph (mk3 k x)‖ ^ 2 ∂(μ w) = 0 := by
    rw [MeasureTheory.integral_congr_ae (g := fun _ => (0 : ℝ))
      (h0.mono fun k hk => by simp only [hk, norm_zero]; norm_num),
      MeasureTheory.integral_zero]
  rw [h2] at h1
  exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h1)

/-! ### The prefix rule -/

omit [CompleteSpace H] in
private lemma Sys.inner_append (S : Sys Φ T conjS U μ) (L Q : List (SchwartzMap E3 ℂ)) :
    ∀ P, @inner ℂ H _ (Φ P) (Φ (L ++ Q)) =
      @inner ℂ H _ (Φ ((L.map conjS).reverse ++ P)) (Φ Q) := by
  induction L with
  | nil => intro P; simp
  | cons f L ih =>
    intro P
    rw [List.cons_append, S.hshift, ih, List.map_cons, List.reverse_cons, List.append_assoc]
    rfl

private lemma Sys.prefix_rule (S : Sys Φ T conjS U μ) {X : Type} [MeasurableSpace X]
    {ν : MeasureTheory.Measure X} {G : X → ℂ} {Q : X → List (SchwartzMap E3 ℂ)} {c : ℂ}
    (hi : ∀ L, MeasureTheory.Integrable (fun x => G x • Φ (L ++ Q x)) ν)
    (h0 : ∫ x, G x • Φ (Q x) ∂ν = c • Φ []) (L : List (SchwartzMap E3 ℂ)) :
    ∫ x, G x • Φ (L ++ Q x) ∂ν = c • Φ L := by
  have hi0 : MeasureTheory.Integrable (fun x => G x • Φ (Q x)) ν := hi []
  have key : ∀ P, @inner ℂ H _ (Φ P) (∫ x, G x • Φ (L ++ Q x) ∂ν - c • Φ L) = 0 := by
    intro P
    have h1 : @inner ℂ H _ (Φ P) (∫ x, G x • Φ (L ++ Q x) ∂ν) =
        @inner ℂ H _ (Φ ((L.map conjS).reverse ++ P)) (∫ x, G x • Φ (Q x) ∂ν) := by
      rw [← integral_inner (hi L), ← integral_inner hi0]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change @inner ℂ H _ (Φ P) (G x • Φ (L ++ Q x)) = @inner ℂ H _ _ (G x • Φ (Q x))
      rw [inner_smul_right, inner_smul_right, S.inner_append]
    have h2 : @inner ℂ H _ (Φ P) (Φ L) =
        @inner ℂ H _ (Φ ((L.map conjS).reverse ++ P)) (Φ []) := by
      rw [← S.inner_append, List.append_nil]
    rw [inner_sub_right, h1, h0, inner_smul_right, inner_smul_right, h2, sub_self]
  have hd : Dense (Submodule.span ℂ (Set.range Φ) : Set H) :=
    dense_iff_closure_eq.2 S.hdense
  refine sub_eq_zero.1 (hd.eq_zero_of_inner_right ℂ fun v hv => ?_)
  change @inner ℂ H _ v _ = 0
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨P, rfl⟩ := hx; exact key P
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

/-! ### Translated strings -/

omit [CompleteSpace H] in
private lemma Sys.T_zero (S : Sys Φ T conjS U μ) (f : SchwartzMap E3 ℂ) : T 0 f = f := by
  ext x; rw [S.hT, sub_zero]

omit [CompleteSpace H] in
private lemma Sys.T_T (S : Sys Φ T conjS U μ) (w x : E3) (f : SchwartzMap E3 ℂ) :
    T w (T x f) = T (x + w) f := by
  ext y; rw [S.hT, S.hT, S.hT]; congr 1; abel

omit [CompleteSpace H] in
/-- Translated strings are continuous and polynomially bounded (Step 11B). -/
private lemma Sys.strings (S : Sys Φ T conjS U μ) (L A B : List (SchwartzMap E3 ℂ)) :
    Continuous (fun z : E3 × E3 => Φ (L ++ (A.map (T z.1) ++ B.map (T z.2)))) ∧
      ∃ (K : ℝ) (M : ℕ), 0 ≤ K ∧ ∀ z : E3 × E3,
        ‖Φ (L ++ (A.map (T z.1) ++ B.map (T z.2)))‖ ≤
          K * ((1 + ‖z.1‖) ^ M * (1 + ‖z.2‖) ^ M) := by
  obtain ⟨hc, C, M, hC⟩ := sec5_step11B_translated_strings_continuous_polynomial_growth_proof
    Φ T S.hT S.hlin S.hbound 3 ![L, A, B]
  have hΨ : ∀ z : E3 × E3, Φ (List.ofFn (fun j : Fin 3 =>
      ((![L, A, B] : Fin 3 → List (SchwartzMap E3 ℂ)) j).map
        (T ((![0, z.1, z.2] : Fin 3 → E3) j)))).flatten =
      Φ (L ++ (A.map (T z.1) ++ B.map (T z.2))) := by
    intro z
    have hL : L.map (T 0) = L := by
      rw [show T 0 = id from funext fun f => S.T_zero f, List.map_id]
    simp [List.ofFn_succ, hL]
  have hcv : Continuous fun z : E3 × E3 => (![0, z.1, z.2] : Fin 3 → E3) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_snd
  refine ⟨(hc.comp hcv).congr hΨ, |C|, M, abs_nonneg C, fun z => ?_⟩
  rw [← hΨ z]
  refine (hC _).trans ?_
  have hn : ‖(![0, z.1, z.2] : Fin 3 → E3)‖ ≤ ‖z.1‖ + ‖z.2‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    fin_cases i
    · simpa using add_nonneg (norm_nonneg z.1) (norm_nonneg z.2)
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  rw [← mul_pow]
  have h1 : 1 + ‖(![0, z.1, z.2] : Fin 3 → E3)‖ ≤ (1 + ‖z.1‖) * (1 + ‖z.2‖) := by
    nlinarith [norm_nonneg z.1, norm_nonneg z.2, mul_nonneg (norm_nonneg z.1) (norm_nonneg z.2)]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) h1 M) (by positivity)
    (abs_nonneg C)

omit [CompleteSpace H] in
private lemma Sys.integrable_string (S : Sys Φ T conjS U μ) {G : E3 → ℂ} (hG : RD G)
    (L M : List (SchwartzMap E3 ℂ)) :
    MeasureTheory.Integrable fun x => G x • Φ (L ++ M.map (T x)) := by
  obtain ⟨hc, K, N, -, hK⟩ := S.strings L M []
  simp only [List.map_nil, List.append_nil] at hc hK
  refine hG.integrable_smul (hc.comp (by fun_prop : Continuous fun x : E3 => (x, (0 : E3)))) K N
    fun x => ?_
  simpa using hK (x, 0)

/-- A smeared letter whose dual transform vanishes `μ`-a.e. kills the vacuum in any string. -/
private lemma Sys.kills (S : Sys Φ T conjS U μ) {G : E3 → ℂ} (hG : RD G)
    (L M : List (SchwartzMap E3 ℂ))
    (h0 : ∀ᵐ k ∂(μ (Φ M)), ∫ x, G x * ph (mk3 k x) = 0) :
    ∫ x, G x • Φ (L ++ M.map (T x)) = 0 := by
  have h1 : ∫ x, G x • Φ (M.map (T x)) = (0 : ℂ) • Φ [] := by
    rw [zero_smul, ← S.smear_eq_zero hG (Φ M) h0]
    simp only [S.hU_Φ]
  rw [S.prefix_rule (fun L => S.integrable_string hG L M) h1 L, zero_smul]

end Data

/-- The averaged product of two packets only sees momentum differences. -/
private lemma packet_average_eq_zero {Fi Fj F g a b : E3 → ℂ} {c : ℂ}
    (hFi : Continuous Fi) (hFi' : HasCompactSupport Fi)
    (hFj : Continuous Fj) (hFj' : HasCompactSupport Fj) (hg : RD g)
    (ha : ∀ x, a x = ∫ k, Fi k * ph (-(mk3 k x))) (hb : ∀ x, b x = ∫ k, Fj k * ph (-(mk3 k x)))
    (hgF : ∀ k, ∫ x, g x * ph (mk3 k x) = c * F k)
    (h0 : ∀ k₁ ∈ tsupport Fi, ∀ k₂ ∈ tsupport Fj, F (k₂ - k₁) = 0) (x y : E3) :
    ∫ w, g w * (star (a (x - w)) * b (y - w)) = 0 := by
  have h1 : ∀ w, g w * (star (a (x - w)) * b (y - w)) =
      ∫ q : E3 × E3, g w * ((star (Fi q.1) * ph (mk3 q.1 (x - w))) *
        (Fj q.2 * ph (-(mk3 q.2 (y - w))))) ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
    intro w
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_prod_mul (fun k => star (Fi k) * ph (mk3 k (x - w)))
        (fun k => Fj k * ph (-(mk3 k (y - w)))), ha, hb]
    congr 2
    rw [Complex.star_def, ← integral_conj]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only [map_mul, ← Complex.star_def, star_ph, neg_neg]
  simp only [h1]
  have hiFi : MeasureTheory.Integrable fun k => star (Fi k) :=
    hFi.star.integrable_of_hasCompactSupport (hFi'.comp_left (g := star) (star_zero _))
  have hiFj : MeasureTheory.Integrable Fj := hFj.integrable_of_hasCompactSupport hFj'
  have hprod : MeasureTheory.Integrable (Function.uncurry fun (w : E3) (q : E3 × E3) =>
      g w * ((star (Fi q.1) * ph (mk3 q.1 (x - w))) * (Fj q.2 * ph (-(mk3 q.2 (y - w))))))
      (MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume)) := by
    refine (hg.integrable.mul_prod (hiFi.mul_prod hiFj)).mono (Continuous.aestronglyMeasurable ?_)
      (Filter.Eventually.of_forall fun p => ?_)
    · have hg1 := hg.1
      have h2 : Continuous fun p : E3 × (E3 × E3) => ph (mk3 p.2.1 (x - p.1)) :=
        continuous_ph.comp (continuous_mk3.comp (by fun_prop :
          Continuous fun p : E3 × (E3 × E3) => ((p.2.1, x - p.1) : E3 × E3)))
      have h3 : Continuous fun p : E3 × (E3 × E3) => ph (-(mk3 p.2.2 (y - p.1))) :=
        continuous_ph.comp (continuous_mk3.comp (by fun_prop :
          Continuous fun p : E3 × (E3 × E3) => ((p.2.2, y - p.1) : E3 × E3))).neg
      unfold Function.uncurry
      fun_prop
    · simp only [Function.uncurry, norm_mul, norm_ph, mul_one, le_refl]
  rw [MeasureTheory.integral_integral_swap hprod]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_)
  change ∫ w, g w * ((star (Fi q.1) * ph (mk3 q.1 (x - w))) *
    (Fj q.2 * ph (-(mk3 q.2 (y - w))))) = 0
  have h2 : ∀ w, g w * ((star (Fi q.1) * ph (mk3 q.1 (x - w))) *
      (Fj q.2 * ph (-(mk3 q.2 (y - w))))) =
      (star (Fi q.1) * Fj q.2 * ph (mk3 q.1 x - mk3 q.2 y)) * (g w * ph (mk3 (q.2 - q.1) w)) := by
    intro w
    have h3 : ph (mk3 q.1 (x - w)) * ph (-(mk3 q.2 (y - w))) =
        ph (mk3 q.1 x - mk3 q.2 y) * ph (mk3 (q.2 - q.1) w) := by
      rw [← ph_add, ← ph_add]
      congr 1
      unfold mk3
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    calc _ = g w * star (Fi q.1) * Fj q.2 *
          (ph (mk3 q.1 (x - w)) * ph (-(mk3 q.2 (y - w)))) := by ring
      _ = _ := by rw [h3]; ring
  simp only [h2]
  rw [MeasureTheory.integral_const_mul, hgF]
  by_cases h4 : q.1 ∈ tsupport Fi
  · by_cases h5 : q.2 ∈ tsupport Fj
    · rw [h0 _ h4 _ h5, mul_zero, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h5]; ring
  · rw [image_eq_zero_of_notMem_tsupport h4, star_zero]; ring

section Pair

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Φ : List (SchwartzMap E3 ℂ) → H} {T : E3 → SchwartzMap E3 ℂ → SchwartzMap E3 ℂ}
  {conjS : SchwartzMap E3 ℂ → SchwartzMap E3 ℂ} {U : E3 → (H →L[ℂ] H)}
  {μ : H → MeasureTheory.Measure E3}

/-! ### The exact pair relation -/

omit [CompleteSpace H] in
private lemma Sys.integrable_pair (S : Sys Φ T conjS U μ) {a b : E3 → ℂ} (ha : RD a) (hb : RD b)
    (L A B : List (SchwartzMap E3 ℂ)) :
    MeasureTheory.Integrable
      (fun z : E3 × E3 => (star (a z.1) * b z.2) • Φ (L ++ (A.map (T z.1) ++ B.map (T z.2))))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  obtain ⟨hc, K, M, -, hK⟩ := S.strings L A B
  exact ha.star.integrable_smul_prod hb hc K M hK

/-- Weights are transferred along a shift. -/
private lemma weight_shift {a : E3 → ℂ} {C : ℝ} {N : ℕ}
    (h : ∀ x, ‖a x‖ * (1 + ‖x‖) ^ N ≤ C) (x w : E3) :
    ‖a (x - w)‖ * (1 + ‖x‖) ^ N ≤ C * (1 + ‖w‖) ^ N := by
  have h1 : 1 + ‖x‖ ≤ (1 + ‖x - w‖) * (1 + ‖w‖) := by
    have h2 : ‖x‖ ≤ ‖x - w‖ + ‖w‖ := by simpa using norm_add_le (x - w) w
    nlinarith [norm_nonneg (x - w), norm_nonneg w]
  calc ‖a (x - w)‖ * (1 + ‖x‖) ^ N
      ≤ ‖a (x - w)‖ * ((1 + ‖x - w‖) * (1 + ‖w‖)) ^ N := by gcongr
    _ = (‖a (x - w)‖ * (1 + ‖x - w‖) ^ N) * (1 + ‖w‖) ^ N := by rw [mul_pow]; ring
    _ ≤ C * (1 + ‖w‖) ^ N := by gcongr; exact h _

/-- If the `w`-average of the shifted packets vanishes, so does the smeared orbit of the pair. -/
private lemma Sys.smear_pair_eq_zero (S : Sys Φ T conjS U μ) {a b g : E3 → ℂ} (ha : RD a)
    (hb : RD b) (hg : RD g) (A B : List (SchwartzMap E3 ℂ))
    (h0 : ∀ x y, ∫ w, g w * (star (a (x - w)) * b (y - w)) = 0) :
    ∫ w, g w • U w (∫ z : E3 × E3, (star (a z.1) * b z.2) • Φ (A.map (T z.1) ++ B.map (T z.2))
      ∂(MeasureTheory.volume.prod MeasureTheory.volume)) = 0 := by
  have hint := S.integrable_pair ha hb [] A B
  obtain ⟨hc, K, M, hK0, hK⟩ := S.strings [] A B
  simp only [List.nil_append] at hint hc hK
  set F : E3 × E3 → H := fun z => Φ (A.map (T z.1) ++ B.map (T z.2)) with hF
  change MeasureTheory.Integrable (fun z : E3 × E3 => (star (a z.1) * b z.2) • F z) _ at hint
  change ∫ w, g w • U w (∫ z : E3 × E3, (star (a z.1) * b z.2) • F z
      ∂(MeasureTheory.volume.prod MeasureTheory.volume)) = 0
  have hhaar : ((MeasureTheory.volume : MeasureTheory.Measure E3).prod
      (MeasureTheory.volume : MeasureTheory.Measure E3)).IsAddHaarMeasure :=
    MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
  have hright : ((MeasureTheory.volume : MeasureTheory.Measure E3).prod
      (MeasureTheory.volume : MeasureTheory.Measure E3)).IsAddRightInvariant :=
    MeasureTheory.IsAddLeftInvariant.isAddRightInvariant
  have hUF : ∀ w z, U w (F z) = F (z + (w, w)) := by
    intro w z
    simp only [hF, S.hU_Φ, List.map_append, List.map_map, Prod.fst_add, Prod.snd_add]
    congr 3 <;> exact funext fun f => S.T_T _ _ _
  -- move the translation onto the packets
  have h1 : ∀ w, g w • U w (∫ z : E3 × E3, (star (a z.1) * b z.2) • F z
      ∂(MeasureTheory.volume.prod MeasureTheory.volume)) =
      ∫ z : E3 × E3, (g w * (star (a (z.1 - w)) * b (z.2 - w))) • F z
        ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
    intro w
    rw [← ContinuousLinearMap.integral_comp_comm _ hint]
    have h2 := MeasureTheory.integral_add_right_eq_self
      (μ := (MeasureTheory.volume : MeasureTheory.Measure E3).prod MeasureTheory.volume)
      (fun z : E3 × E3 => (star (a (z.1 - w)) * b (z.2 - w)) • F z) (w, w)
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right] at h2
    simp only [map_smul, hUF, mul_smul (g w)]
    rw [MeasureTheory.integral_smul, ← h2]
  simp only [h1]
  -- integrability on the product
  obtain ⟨Ca, hCa0, hCa⟩ := ha.weighted (M + 4)
  obtain ⟨Cb, hCb0, hCb⟩ := hb.weighted (M + 4)
  obtain ⟨Cg, hCg0, hCg⟩ := hg.weighted ((M + 4) + (M + 4) + 4)
  have hprod : MeasureTheory.Integrable (Function.uncurry fun (w : E3) (z : E3 × E3) =>
      (g w * (star (a (z.1 - w)) * b (z.2 - w))) • F z)
      (MeasureTheory.volume.prod (MeasureTheory.volume.prod MeasureTheory.volume)) := by
    refine ((integrable_weight.mul_prod
      (integrable_weight.mul_prod integrable_weight)).const_mul (Cg * Ca * Cb * K)).mono' ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · have ha1 := ha.1
      have hb1 := hb.1
      have hg1 := hg.1
      exact Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)
    · obtain ⟨w, x, y⟩ := p
      have hxa := weight_shift hCa x w
      have hyb := weight_shift hCb y w
      have hp : (0 : ℝ) < (1 + ‖w‖) ^ 4 * ((1 + ‖x‖) ^ 4 * (1 + ‖y‖) ^ 4) := by positivity
      simp only [Function.uncurry]
      rw [norm_smul, norm_mul, norm_mul, norm_star, ← mul_inv, ← mul_inv, ← div_eq_mul_inv,
        le_div_iff₀ hp]
      calc ‖g w‖ * (‖a (x - w)‖ * ‖b (y - w)‖) * ‖F (x, y)‖ *
            ((1 + ‖w‖) ^ 4 * ((1 + ‖x‖) ^ 4 * (1 + ‖y‖) ^ 4))
          ≤ ‖g w‖ * (‖a (x - w)‖ * ‖b (y - w)‖) * (K * ((1 + ‖x‖) ^ M * (1 + ‖y‖) ^ M)) *
            ((1 + ‖w‖) ^ 4 * ((1 + ‖x‖) ^ 4 * (1 + ‖y‖) ^ 4)) := by gcongr; exact hK (x, y)
        _ = ‖g w‖ * (1 + ‖w‖) ^ 4 * (‖a (x - w)‖ * (1 + ‖x‖) ^ (M + 4)) *
            (‖b (y - w)‖ * (1 + ‖y‖) ^ (M + 4)) * K := by ring
        _ ≤ ‖g w‖ * (1 + ‖w‖) ^ 4 * (Ca * (1 + ‖w‖) ^ (M + 4)) *
            (Cb * (1 + ‖w‖) ^ (M + 4)) * K := by gcongr
        _ = ‖g w‖ * (1 + ‖w‖) ^ ((M + 4) + (M + 4) + 4) * Ca * Cb * K := by ring
        _ ≤ Cg * Ca * Cb * K := by gcongr; exact hCg w
  rw [MeasureTheory.integral_integral_swap hprod]
  simp only [integral_smul_const, h0, zero_smul, MeasureTheory.integral_zero]

end Pair

/-! ### Wave packets on the mass shell -/

/-- Distance (in energy) to the mass shell. -/
private noncomputable def hr (lam : ℝ) (k : E3) : ℝ :=
  k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)

private lemma contDiff_ph : ContDiff ℝ (⊤ : ℕ∞) ph :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private lemma contDiff_hr {lam : ℝ} (hlam : 0 < lam) : ContDiff ℝ (⊤ : ℕ∞) (hr lam) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun k : E3 => lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2 := by fun_prop
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun k : E3 => k.2.2 := by fun_prop
  exact h2.sub (h1.sqrt fun k => by positivity)

private lemma contDiff_ph_hr {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) fun k => ph (t * hr lam k) :=
  contDiff_ph.comp (contDiff_const.mul (contDiff_hr hlam))

/-- Wave packets with a smooth multiplier `q`. -/
private lemma exists_packet_mul {fh q : E3 → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) fh)
    (hc : HasCompactSupport fh) (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    ∃ (S : SchwartzMap E3 ℂ) (c : ℂ), c ≠ 0 ∧
      (∀ x, S x = ∫ k, (fh k * q k) * ph (-(mk3 k x))) ∧
      ∀ k, ∫ x, S x * ph (mk3 k x) = c * (fh k * q k) :=
  exists_packet (fun k => fh k * q k) (hf.mul hq) hc.mul_right

/-- On the forward half space, mass `lam` means being on the shell. -/
private lemma hr_eq_zero {lam : ℝ} (hlam : 0 < lam) {k : E3} (hk : 0 < k.2.2)
    (hm : Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2)) = lam) : hr lam k = 0 := by
  have h1 : 0 < k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := Real.sqrt_pos.1 (hm ▸ hlam)
  have h2 : lam ^ 2 = k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by rw [← hm, Real.sq_sqrt h1.le]
  have h3 : lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2 = k.2.2 ^ 2 := by rw [h2]; ring
  unfold hr
  rw [h3, Real.sqrt_sq hk.le, sub_self]

/-- Momentum differences inside a thin forward mass slab have small Minkowski square. -/
private lemma mk3_sub_lt {m α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hm : β - α < m) {k l : E3}
    (hk : 0 < k.2.2 ∧ α ^ 2 < mk3 k k ∧ mk3 k k < β ^ 2)
    (hl : 0 < l.2.2 ∧ α ^ 2 < mk3 l l ∧ mk3 l l < β ^ 2) :
    mk3 (l - k) (l - k) < m ^ 2 := by
  have hβ : 0 < β := hα.trans hαβ
  have key : mk3 (l - k) (l - k) ≤ (Real.sqrt (mk3 l l) - Real.sqrt (mk3 k k)) ^ 2 :=
    minkowski_reverse_cauchy_schwarz ⟨l.2.2, l.1, l.2.1⟩ ⟨k.2.2, k.1, k.2.1⟩
      ⟨hl.1, (by positivity : (0 : ℝ) < α ^ 2).trans hl.2.1⟩
      ⟨hk.1, (by positivity : (0 : ℝ) < α ^ 2).trans hk.2.1⟩
  have hk1 : α < Real.sqrt (mk3 k k) := Real.lt_sqrt_of_sq_lt hk.2.1
  have hl1 : α < Real.sqrt (mk3 l l) := Real.lt_sqrt_of_sq_lt hl.2.1
  have hk2 : Real.sqrt (mk3 k k) < β := (Real.sqrt_lt' hβ).2 hk.2.2
  have hl2 : Real.sqrt (mk3 l l) < β := (Real.sqrt_lt' hβ).2 hl.2.2
  exact key.trans_lt (sq_lt_sq' (by linarith) (by linarith))

/-- The spectral support argument: the smeared pair is a multiple of the vacuum. -/
private lemma Sys.pair_vacuum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    {Φ : List (SchwartzMap E3 ℂ) → H} {T : E3 → SchwartzMap E3 ℂ → SchwartzMap E3 ℂ}
    {conjS : SchwartzMap E3 ℂ → SchwartzMap E3 ℂ} {U : E3 → (H →L[ℂ] H)}
    {μ : H → MeasureTheory.Measure E3} (S : Sys Φ T conjS U μ) {m : ℝ}
    (hspec : ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mk3 k k))} = 0)
    (hvac : ∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ [])
    {Fi Fj : E3 → ℂ} (hFi : Continuous Fi) (hFi' : HasCompactSupport Fi)
    (hFj : Continuous Fj) (hFj' : HasCompactSupport Fj)
    (hD : ∀ k₁ ∈ tsupport Fi, ∀ k₂ ∈ tsupport Fj, mk3 (k₂ - k₁) (k₂ - k₁) < m ^ 2)
    {a b : E3 → ℂ} (ha : RD a) (hb : RD b)
    (haF : ∀ x, a x = ∫ k, Fi k * ph (-(mk3 k x))) (hbF : ∀ x, b x = ∫ k, Fj k * ph (-(mk3 k x)))
    (A B : List (SchwartzMap E3 ℂ)) :
    ∃ c : ℂ, ∫ z : E3 × E3, (star (a z.1) * b z.2) • Φ (A.map (T z.1) ++ B.map (T z.2))
      ∂(MeasureTheory.volume.prod MeasureTheory.volume) = c • Φ [] := by
  set ψ := ∫ z : E3 × E3, (star (a z.1) * b z.2) • Φ (A.map (T z.1) ++ B.map (T z.2))
      ∂(MeasureTheory.volume.prod MeasureTheory.volume) with hψ
  have := S.hfin ψ
  let D : Set E3 := (fun q : E3 × E3 => q.2 - q.1) '' (tsupport Fi ×ˢ tsupport Fj)
  have hDc : IsClosed D :=
    ((hFi'.isCompact.prod hFj'.isCompact).image (by fun_prop)).isClosed
  -- the spectral measure of `ψ` does not charge the complement of `D`
  have hnull : μ ψ Dᶜ = 0 := by
    refine MeasureTheory.measure_null_of_locally_null _ fun p hp => ?_
    obtain ⟨f, hfD, hfc, hfs, -, hfp⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hDc.isOpen_compl.mem_nhds hp)
    have hFs : ContDiff ℝ (⊤ : ℕ∞) fun k => ((f k : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hfs
    have hFc : HasCompactSupport fun k => ((f k : ℝ) : ℂ) :=
      hfc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
    obtain ⟨g, c, hc, -, hg⟩ := exists_packet _ hFs hFc
    have hz : ∫ w, g w • U w ψ = 0 := by
      refine S.smear_pair_eq_zero ha hb (RD.of_schwartz g) A B fun x y => ?_
      refine packet_average_eq_zero (F := fun k => ((f k : ℝ) : ℂ)) (c := c) hFi hFi' hFj hFj'
        (RD.of_schwartz g) haF hbF hg (fun k₁ h₁ k₂ h₂ => ?_) x y
      have h3 : k₂ - k₁ ∉ tsupport f := fun h => hfD h ⟨(k₁, k₂), ⟨h₁, h₂⟩, rfl⟩
      change ((f (k₂ - k₁) : ℝ) : ℂ) = 0
      rw [image_eq_zero_of_notMem_tsupport h3, Complex.ofReal_zero]
    have hS := S.norm_sq_smear (RD.of_schwartz g) ψ
    rw [hz, norm_zero] at hS
    simp only [hg] at hS
    have hcont : Continuous fun k => ‖c * ((f k : ℝ) : ℂ)‖ ^ 2 := by
      have := hFs.continuous
      fun_prop
    have hint : MeasureTheory.Integrable (fun k => ‖c * ((f k : ℝ) : ℂ)‖ ^ 2) (μ ψ) := by
      refine hcont.integrable_of_hasCompactSupport ?_
      exact hfc.comp_left (g := fun r : ℝ => ‖c * (r : ℂ)‖ ^ 2) (by simp)
    have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg
      (fun k => by positivity) hint).1 (by rw [← hS]; norm_num)
    refine ⟨{k | f k ≠ 0}, mem_nhdsWithin_of_mem_nhds
      ((hfs.continuous.isOpen_preimage _ isOpen_ne).mem_nhds (by simp [hfp])), ?_⟩
    refine MeasureTheory.measure_mono_null (fun k hk => ?_) (MeasureTheory.ae_iff.1 hae)
    intro h0
    apply hk
    have h1 : ‖c * ((f k : ℝ) : ℂ)‖ ^ 2 = 0 := h0
    have h2 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
    exact Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hc)
  refine hvac ψ (MeasureTheory.measure_mono_null (fun k hk => ?_)
    (MeasureTheory.measure_union_null hnull (hspec ψ)))
  by_cases hkD : k ∈ D
  · right
    rintro (h | ⟨-, h⟩)
    · exact hk h
    · obtain ⟨⟨k₁, k₂⟩, ⟨h₁, h₂⟩, rfl⟩ := hkD
      exact absurd (hD k₁ h₁ k₂ h₂) (not_lt.2 h)
  · exact Or.inl hkD

section Final

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Φ : List (SchwartzMap E3 ℂ) → H} {T : E3 → SchwartzMap E3 ℂ → SchwartzMap E3 ℂ}
  {conjS : SchwartzMap E3 ℂ → SchwartzMap E3 ℂ} {U : E3 → (H →L[ℂ] H)}
  {μ : H → MeasureTheory.Measure E3}

omit [CompleteSpace H] in
/-- Moving a translated adjoint string to the left slot. -/
private lemma Sys.inner_adj (S : Sys Φ T conjS U μ) (M Q : List (SchwartzMap E3 ℂ)) (x : E3) :
    @inner ℂ H _ (Φ []) (Φ (((M.map conjS).reverse).map (T x) ++ Q)) =
      @inner ℂ H _ (Φ (M.map (T x))) (Φ Q) := by
  rw [S.inner_append, List.append_nil]
  congr 2
  rw [← List.map_reverse, ← List.map_reverse, List.reverse_reverse, List.map_map, List.map_map]
  refine congrArg (fun F => List.map F M) (funext fun f => ?_)
  ext y
  simp only [Function.comp_apply, S.hconj, S.hT, star_star]

/-- The exact pair relation, for packets with general momentum profiles. -/
private lemma Sys.pair (S : Sys Φ T conjS U μ) {m : ℝ} (hvac_norm : ‖Φ []‖ = 1)
    (hspec : ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mk3 k k))} = 0)
    (hvac : ∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ [])
    {Fi Fj : E3 → ℂ} (hFi : Continuous Fi) (hFi' : HasCompactSupport Fi)
    (hFj : Continuous Fj) (hFj' : HasCompactSupport Fj)
    (hD : ∀ k₁ ∈ tsupport Fi, ∀ k₂ ∈ tsupport Fj, mk3 (k₂ - k₁) (k₂ - k₁) < m ^ 2)
    {a b : E3 → ℂ} (ha : RD a) (hb : RD b)
    (haF : ∀ x, a x = ∫ k, Fi k * ph (-(mk3 k x))) (hbF : ∀ x, b x = ∫ k, Fj k * ph (-(mk3 k x)))
    (M N L : List (SchwartzMap E3 ℂ)) :
    ∫ x, ∫ y, (star (a x) * b y) • Φ (L ++ ((M.map conjS).reverse).map (T x) ++ N.map (T y)) =
      (@inner ℂ H _ (∫ x, a x • Φ (M.map (T x))) (∫ y, b y • Φ (N.map (T y)))) • Φ L := by
  obtain ⟨c, hc⟩ := S.pair_vacuum hspec hvac hFi hFi' hFj hFj' hD ha hb haF hbF
    (M.map conjS).reverse N
  have hi := fun L => S.integrable_pair ha hb L (M.map conjS).reverse N
  have h1 := S.prefix_rule hi hc L
  rw [MeasureTheory.integral_prod _ (hi L)] at h1
  simp only [List.append_assoc]
  rw [h1]
  congr 1
  -- identify the constant
  have hvv : @inner ℂ H _ (Φ []) (Φ []) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hvac_norm]; norm_num
  have h2 : c = @inner ℂ H _ (Φ []) (c • Φ []) := by rw [inner_smul_right, hvv, mul_one]
  have hia : MeasureTheory.Integrable fun x => a x • Φ (M.map (T x)) :=
    S.integrable_string ha [] M
  have hib : MeasureTheory.Integrable fun y => b y • Φ (N.map (T y)) :=
    S.integrable_string hb [] N
  have hi0 : MeasureTheory.Integrable (fun z : E3 × E3 => (star (a z.1) * b z.2) •
      Φ (((M.map conjS).reverse).map (T z.1) ++ N.map (T z.2)))
      (MeasureTheory.volume.prod MeasureTheory.volume) := hi []
  rw [h2, ← hc, ← integral_inner hi0, inner_integral_integral hia hib]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change @inner ℂ H _ (Φ []) ((star (a z.1) * b z.2) •
      Φ (((M.map conjS).reverse).map (T z.1) ++ N.map (T z.2))) =
    @inner ℂ H _ (a z.1 • Φ (M.map (T z.1))) (b z.2 • Φ (N.map (T z.2)))
  rw [inner_smul_right, S.inner_adj, inner_smul_left, inner_smul_right, mul_assoc]
  rfl

/-- The adjoint letter kills the vacuum. -/
private lemma Sys.adjoint_kills (S : Sys Φ T conjS U μ) {m : ℝ}
    (hspec : ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mk3 k k))} = 0)
    {F : E3 → ℂ} (hF : tsupport F ⊆ {k | 0 < k.2.2}) (a : SchwartzMap E3 ℂ) {c : ℂ}
    (haF : ∀ k, ∫ x, a x * ph (mk3 k x) = c * F k) (M L : List (SchwartzMap E3 ℂ)) :
    ∫ x, star (a x) • Φ (L ++ M.map (T x)) = 0 := by
  refine S.kills (RD.of_schwartz a).star L M ?_
  have h1 : ∀ k, ∫ x, star (a x) * ph (mk3 k x) = star (c * F (-k)) := by
    intro k
    rw [← haF, Complex.star_def, ← integral_conj]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h2 : mk3 (-k) x = -(mk3 k x) := by
      unfold mk3; simp only [Prod.fst_neg, Prod.snd_neg]; ring
    simp only [map_mul, ← Complex.star_def, star_ph, h2, neg_neg]
  refine MeasureTheory.ae_iff.2 (MeasureTheory.measure_mono_null (fun k hk => ?_) (hspec (Φ M)))
  have h3 : -k ∈ tsupport F := by
    by_contra h
    apply hk
    rw [h1, image_eq_zero_of_notMem_tsupport h, mul_zero, star_zero]
  have h4 : 0 < (-k).2.2 := hF h3
  have h5 : k.2.2 < 0 := by simpa using h4
  rintro (h | ⟨h, -⟩)
  · rw [h] at h5; exact lt_irrefl _ h5
  · exact lt_asymm h h5

/-- A smeared letter whose profile vanishes on the mass shell kills the vacuum. -/
private lemma Sys.shell_kills (S : Sys Φ T conjS U μ) {lam : ℝ} (hlam : 0 < lam) {fh q : E3 → ℂ}
    (hf : tsupport fh ⊆ {k | 0 < k.2.2})
    (hmass : ∀ ψ : H, μ ψ {k | k ∈ tsupport fh ∧
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2)) ≠ lam} = 0)
    (hq : ∀ k, hr lam k = 0 → q k = 0) (a : SchwartzMap E3 ℂ) {c : ℂ}
    (haF : ∀ k, ∫ x, a x * ph (mk3 k x) = c * (fh k * q k)) (M L : List (SchwartzMap E3 ℂ)) :
    ∫ x, a x • Φ (L ++ M.map (T x)) = 0 := by
  refine S.kills (RD.of_schwartz a) L M
    (MeasureTheory.ae_iff.2 (MeasureTheory.measure_mono_null (fun k hk => ?_) (hmass (Φ M))))
  have h1 : k ∈ tsupport fh := by
    by_contra h
    apply hk
    rw [haF, image_eq_zero_of_notMem_tsupport h, zero_mul, mul_zero]
  refine ⟨h1, fun hm => hk ?_⟩
  rw [haF, hq k (hr_eq_zero hlam (hf h1) hm), mul_zero, mul_zero]

end Final

/-- Splitting the phase of a wave packet. -/
private lemma packet_phase (lam t : ℝ) (fh : E3 → ℂ) (x : E3) :
    ∫ k, fh k * ph (t * hr lam k - mk3 k x) =
      ∫ k, (fh k * ph (t * hr lam k)) * ph (-(mk3 k x)) := by
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change fh k * ph (t * hr lam k - mk3 k x) = _
  rw [sub_eq_add_neg, ph_add, ← mul_assoc]

private lemma packet_phase_deriv (lam t : ℝ) (fh : E3 → ℂ) (x : E3) :
    ∫ k, Complex.I * ((hr lam k : ℝ) : ℂ) * fh k * ph (t * hr lam k - mk3 k x) =
      ∫ k, (fh k * (Complex.I * ((hr lam k : ℝ) : ℂ) * ph (t * hr lam k))) * ph (-(mk3 k x)) := by
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change Complex.I * ((hr lam k : ℝ) : ℂ) * fh k * ph (t * hr lam k - mk3 k x) = _
  rw [sub_eq_add_neg, ph_add]
  ring

private lemma integrable_packet {F : E3 → ℂ} (hF : Continuous F) (hc : HasCompactSupport F)
    (x : E3) : MeasureTheory.Integrable fun k => F k * ph (-(mk3 k x)) := by
  have h1 : Continuous fun k => ph (-(mk3 k x)) := by unfold mk3; fun_prop
  exact (hF.mul h1).integrable_of_hasCompactSupport hc.mul_right

end Step12

public section

/-- **Section 5.4, Step 12 (Exact pair relation `(5.4)`, adjoint kills vacuum, and differentiated
letter kills vacuum, for unbounded Wightman polynomials in the language of lists).**
No operator `B : H → H` is assumed; adjoint letters are reversed lists of conjugated tests
`adj L = (L.map conjS).reverse`.
From `W1, W2, W4, W5, W7, W8` of the cited reconstruction theorem + Step 7' (`hspec`):
0. **(Lemma S)** For any continuous rapidly decreasing `G : ℝ³ → ℂ` and `w ∈ H`,
 `‖∫ x, G x • U x w‖² = ∫ k, ‖∫ x, G x * exp(i mink k x)‖² ∂(μ w)`;
1. **(Pair relation `(5.4)`)** If `tsupport fh_i, tsupport fh_j ⊆ {k | 0 < k.2.2 ∧ α² < mink k k < β²}`
 with `0 < α < β` and `β - α < m`, then for every `t : ℝ` and every prefix list `L`:
 `∫ x, ∫ y, (star (a_i t x) * a_j t y) • Φ (L ++ (adj U_i).map (T x) ++ U_j.map (T y)) = ⟪b_i t, b_j t⟫ • Φ L`;
2. **(Adjoint letter kills vacuum)** If `tsupport fh_i ⊆ {k | 0 < k.2.2}`, then for every `t` and `L`:
 `∫ x, star (a_i t x) • Φ (L ++ (adj U_i).map (T x)) = 0`;
3. **(Differentiated letter kills vacuum)** If `∀ ψ, μ ψ {k ∈ tsupport fh_j | mass k ≠ lam_j} = 0`
 and `tsupport fh_j ⊆ {k | 0 < k.2.2}`, then for every `t` and `L`:
 `∫ y, ∂_t a_j t y • Φ (L ++ U_j.map (T y)) = 0` and `b_j t = b_j 0`. -/
theorem sec5_step12_exact_pair_and_vacuum_annihilation_for_lists_proof
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℝ) (hm : 0 < m)
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (T : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (conjS : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (hconj : ∀ f x, conjS f x = star (f x))
    (hlin : ∀ (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b : ℂ)
      (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hvac_norm : ‖Φ []‖ = 1)
    (hshift : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℂ) (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      @inner ℂ H _ (Φ P) (Φ (f :: Q)) = @inner ℂ H _ (Φ (conjS f :: P)) (Φ Q))
    (hdense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ)
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (hU_iso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖)
    (hU_zero : U (0, 0, 0) = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ a b ψ, U (a + b) ψ = U a (U b ψ))
    (hU_cont : ∀ ψ, Continuous (fun a => U a ψ))
    (hU_Φ : ∀ a L, U a (Φ L) = Φ (L.map (T a)))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)] :
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
      k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let adj : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) :=
      fun L => (L.map conjS).reverse
    let h_rel : ℝ → (ℝ × ℝ × ℝ) → ℝ := fun lam k =>
      k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
    let pkt : ℝ → ((ℝ × ℝ × ℝ) → ℂ) → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun lam fh t x =>
      ∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h_rel lam k - mink k x : ℝ) : ℂ))
        ∂MeasureTheory.volume
    let pktDeriv : ℝ → ((ℝ × ℝ × ℝ) → ℂ) → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun lam fh t x =>
      ∫ k : ℝ × ℝ × ℝ,
        Complex.I * ((h_rel lam k : ℝ) : ℂ) * fh k *
          Complex.exp (Complex.I * ((t * h_rel lam k - mink k x : ℝ) : ℂ))
        ∂MeasureTheory.volume
    -- Spectral representation, Step 7' mass gap, and unique vacuum
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ ψ)) →
    (∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink k k))} = 0) →
    (∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ []) →
    -- Conclusions (Lemma S + Statement 12 Clauses 1, 2, 3)
    (∀ (G : (ℝ × ℝ × ℝ) → ℂ) (w : H),
      Continuous G →
      (∀ N : ℕ, ∃ C : ℝ, ∀ x : ℝ × ℝ × ℝ, ‖G x‖ ≤ C / (1 + ‖x‖) ^ N) →
      ‖∫ x : ℝ × ℝ × ℝ, G x • U x w ∂MeasureTheory.volume‖ ^ 2 =
        ∫ k : ℝ × ℝ × ℝ,
          ‖∫ x : ℝ × ℝ × ℝ, G x * Complex.exp (Complex.I * ((mink k x : ℝ) : ℂ))
            ∂MeasureTheory.volume‖ ^ 2 ∂(μ w)) ∧
    (∀ (lam_i lam_j α β : ℝ), 0 < lam_i → 0 < lam_j → 0 < α → α < β → β - α < m →
      ∀ (U_i U_j L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ))
        (fh_i fh_j : (ℝ × ℝ × ℝ) → ℂ),
        ContDiff ℝ (⊤ : ℕ∞) fh_i → HasCompactSupport fh_i →
        ContDiff ℝ (⊤ : ℕ∞) fh_j → HasCompactSupport fh_j →
        tsupport fh_i ⊆ {k | 0 < k.2.2 ∧ α ^ 2 < mink k k ∧ mink k k < β ^ 2} →
        tsupport fh_j ⊆ {k | 0 < k.2.2 ∧ α ^ 2 < mink k k ∧ mink k k < β ^ 2} →
        ∀ t : ℝ,
          let a_i := pkt lam_i fh_i t
          let a_j := pkt lam_j fh_j t
          let b_i : H := ∫ x : ℝ × ℝ × ℝ, a_i x • Φ (U_i.map (T x)) ∂MeasureTheory.volume
          let b_j : H := ∫ y : ℝ × ℝ × ℝ, a_j y • Φ (U_j.map (T y)) ∂MeasureTheory.volume
          (∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ,
            (star (a_i x) * a_j y) • Φ (L ++ (adj U_i).map (T x) ++ U_j.map (T y))
              ∂MeasureTheory.volume ∂MeasureTheory.volume) =
          (@inner ℂ H _ b_i b_j) • Φ L) ∧
    (∀ (lam_i : ℝ), 0 < lam_i →
      ∀ (U_i L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (fh_i : (ℝ × ℝ × ℝ) → ℂ),
        ContDiff ℝ (⊤ : ℕ∞) fh_i → HasCompactSupport fh_i →
        tsupport fh_i ⊆ {k | 0 < k.2.2} →
        ∀ t : ℝ,
          (∫ x : ℝ × ℝ × ℝ,
            star (pkt lam_i fh_i t x) • Φ (L ++ (adj U_i).map (T x))
              ∂MeasureTheory.volume) = 0) ∧
    (∀ (lam_j : ℝ), 0 < lam_j →
      ∀ (U_j L : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (fh_j : (ℝ × ℝ × ℝ) → ℂ),
        ContDiff ℝ (⊤ : ℕ∞) fh_j → HasCompactSupport fh_j →
        tsupport fh_j ⊆ {k | 0 < k.2.2} →
        (∀ ψ : H, μ ψ {k | k ∈ tsupport fh_j ∧ mass k ≠ lam_j} = 0) →
        ∀ t : ℝ,
          (∫ y : ℝ × ℝ × ℝ,
            pktDeriv lam_j fh_j t y • Φ (L ++ U_j.map (T y))
              ∂MeasureTheory.volume) = 0 ∧
          (∫ y : ℝ × ℝ × ℝ, pkt lam_j fh_j t y • Φ (U_j.map (T y)) ∂MeasureTheory.volume) =
          (∫ y : ℝ × ℝ × ℝ, pkt lam_j fh_j 0 y • Φ (U_j.map (T y)) ∂MeasureTheory.volume)) := by
  intro mink mass adj h_rel pkt pktDeriv hrep hspec hvac
  have S : Sys Φ T conjS U μ :=
    { hT := hT, hconj := hconj, hlin := hlin, hbound := hbound, hshift := hshift,
      hdense := hdense, hU_iso := hU_iso, hU_add := hU_add, hU_cont := hU_cont, hU_Φ := hU_Φ,
      hfin := inferInstance, hrep := hrep }
  have hspec' : ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mk3 k k))} = 0 := hspec
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G w hG hdec
    exact S.norm_sq_smear ⟨hG, hdec⟩ w
  · intro lam_i lam_j α β hli hlj hα hαβ hβα U_i U_j L fh_i fh_j hsi hci hsj hcj hti htj t
      a_i a_j b_i b_j
    obtain ⟨Si, ci, -, hSi, -⟩ := exists_packet_mul hsi hci (contDiff_ph_hr hli t)
    obtain ⟨Sj, cj, -, hSj, -⟩ := exists_packet_mul hsj hcj (contDiff_ph_hr hlj t)
    have hai : a_i = Si := funext fun x => (packet_phase lam_i t fh_i x).trans (hSi x).symm
    have haj : a_j = Sj := funext fun x => (packet_phase lam_j t fh_j x).trans (hSj x).symm
    have hD : ∀ k₁ ∈ tsupport (fun k => fh_i k * ph (t * hr lam_i k)),
        ∀ k₂ ∈ tsupport (fun k => fh_j k * ph (t * hr lam_j k)),
        mk3 (k₂ - k₁) (k₂ - k₁) < m ^ 2 := fun k₁ h₁ k₂ h₂ =>
      mk3_sub_lt hα hαβ hβα (hti (tsupport_mul_subset_left h₁)) (htj (tsupport_mul_subset_left h₂))
    have key := S.pair hvac_norm hspec' hvac
      (hsi.continuous.mul (contDiff_ph_hr hli t).continuous) hci.mul_right
      (hsj.continuous.mul (contDiff_ph_hr hlj t).continuous) hcj.mul_right hD
      (RD.of_schwartz Si) (RD.of_schwartz Sj) hSi hSj U_i U_j L
    rw [← hai, ← haj] at key
    exact key
  · intro lam_i hli U_i L fh_i hsi hci hti t
    obtain ⟨Si, ci, -, hSi, hSi'⟩ := exists_packet_mul hsi hci (contDiff_ph_hr hli t)
    have hai : pkt lam_i fh_i t = Si :=
      funext fun x => (packet_phase lam_i t fh_i x).trans (hSi x).symm
    have key := S.adjoint_kills hspec' (fun k hk => hti (tsupport_mul_subset_left hk)) Si hSi'
      (adj U_i) L
    rw [← hai] at key
    exact key
  · intro lam_j hlj U_j L fh_j hsj hcj htj hmass t
    refine ⟨?_, ?_⟩
    · have hq : ContDiff ℝ (⊤ : ℕ∞) fun k =>
          Complex.I * ((hr lam_j k : ℝ) : ℂ) * ph (t * hr lam_j k) :=
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_hr hlj))).mul
          (contDiff_ph_hr hlj t)
      obtain ⟨Sj, cj, -, hSj, hSj'⟩ := exists_packet_mul hsj hcj hq
      have haj : pktDeriv lam_j fh_j t = Sj :=
        funext fun x => (packet_phase_deriv lam_j t fh_j x).trans (hSj x).symm
      have key := S.shell_kills hlj htj hmass (fun k hk => by simp [hk]) Sj hSj' U_j L
      rw [← haj] at key
      exact key
    · have hq : ContDiff ℝ (⊤ : ℕ∞) fun k => ph (t * hr lam_j k) - ph (0 * hr lam_j k) :=
        (contDiff_ph_hr hlj t).sub (contDiff_ph_hr hlj 0)
      obtain ⟨Sd, cd, -, hSd, hSd'⟩ := exists_packet_mul hsj hcj hq
      obtain ⟨St, ct, -, hSt, -⟩ := exists_packet_mul hsj hcj (contDiff_ph_hr hlj t)
      obtain ⟨S0, c0, -, hS0, -⟩ := exists_packet_mul hsj hcj (contDiff_ph_hr hlj 0)
      have hat : pkt lam_j fh_j t = St :=
        funext fun x => (packet_phase lam_j t fh_j x).trans (hSt x).symm
      have ha0 : pkt lam_j fh_j 0 = S0 :=
        funext fun x => (packet_phase lam_j 0 fh_j x).trans (hS0 x).symm
      have hint : ∀ (s : ℝ) (x : E3), MeasureTheory.Integrable fun k =>
          (fh_j k * ph (s * hr lam_j k)) * ph (-(mk3 k x)) := fun s x =>
        integrable_packet (F := fun k => fh_j k * ph (s * hr lam_j k))
          (hsj.continuous.mul (contDiff_ph_hr hlj s).continuous) hcj.mul_right x
      have hd : ∀ x, Sd x = St x - S0 x := by
        intro x
        rw [hSd, hSt, hS0, ← MeasureTheory.integral_sub (hint t x) (hint 0 x)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        simp only [mul_sub, sub_mul]
      have key := S.shell_kills hlj htj hmass
        (fun k hk => by simp only [hk, mul_zero, sub_self]) Sd hSd' U_j []
      simp only [List.nil_append, hd, sub_smul] at key
      have hit : MeasureTheory.Integrable fun y => St y • Φ (U_j.map (T y)) :=
        S.integrable_string (RD.of_schwartz St) [] U_j
      have hi0 : MeasureTheory.Integrable fun y => S0 y • Φ (U_j.map (T y)) :=
        S.integrable_string (RD.of_schwartz S0) [] U_j
      rw [MeasureTheory.integral_sub hit hi0] at key
      rw [hat, ha0]
      exact sub_eq_zero.1 key

end

end IsingStableParticles.Proofs
