-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Proofs.Wave11Step11A
public import IsingStableParticles.Proofs.Wave11Step11BC
public import IsingStableParticles.Proofs.Wave11Step11D
public import IsingStableParticles.Proofs.Wave11Step12Lists
public import IsingStableParticles.Proofs.Wave11ScatSupport
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators

/-!
# Section 5.4, Statement 14 — Lorentz Boost Covariance of `W_in` and `W_out`

Proves full Lorentz boost covariance (`B₁ η` and `B₂ η` for all `η : ℝ`, `r : ℕ`, and
`ψ : Fin r → K₁`) of the multilinear Haag–Ruelle scattering maps `W_in, W_out` via:
1. Lorentz boost geometry, `det = 1` measure preservation, and preservation of distinct shell
 velocities;
2. Fourier inversion for compactly supported packets, Lemma 14.0 (only the mass shell matters),
 and prefix shell annihilation via Step 12 Lemma S;
3. Telescopic `ContDiffBump` partitions of unity and Lemma 14.1 (cutting around the shell);
4. Small-boost `s`-interpolated phase covariance via Steps 11A, 11D Clause 1, MVT, and prefix
 shell annihilation;
5. Closed-and-open lifting from small boosts to all boosts on separated letter tuples;
6. Density extension from separated letter tuples to all `ψ : Fin r → K₁`.
-/

/-! ### Part 1: Lorentz Boost Geometry, Measure Preservation, and Shell Velocities -/

private abbrev X3 : Type := ℝ × ℝ × ℝ

private instance haarR2_14 :
    (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _

private instance haarX3_14 :
    (MeasureTheory.volume : MeasureTheory.Measure X3).IsAddHaarMeasure :=
  MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _

private def mink3 (k x : X3) : ℝ := k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1

private noncomputable def mass3 (k : X3) : ℝ :=
  Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))

private noncomputable def vel3 (lam : ℝ) (k : X3) : ℝ × ℝ :=
  let ω := Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
  (k.1 / ω, k.2.1 / ω)

private noncomputable def hRel3 (lam : ℝ) (k : X3) : ℝ :=
  k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)

private noncomputable def ph3 (r : ℝ) : ℂ := Complex.exp (Complex.I * (r : ℂ))

private def openBox3 (c d : X3) : Set X3 :=
  {k : X3 | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧ c.2.2 < k.2.2 ∧ k.2.2 < d.2.2}

private lemma isOpen_openBox3 (c d : X3) : IsOpen (openBox3 c d) := by
  unfold openBox3
  have h1 : IsOpen {k : X3 | c.1 < k.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {k : X3 | k.1 < d.1} := isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {k : X3 | c.2.1 < k.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have h4 : IsOpen {k : X3 | k.2.1 < d.2.1} :=
    isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
  have h5 : IsOpen {k : X3 | c.2.2 < k.2.2} :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have h6 : IsOpen {k : X3 | k.2.2 < d.2.2} :=
    isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

private lemma openBox3_subset_Icc (c d : X3) : openBox3 c d ⊆ Set.Icc c d := by
  intro k hk
  exact ⟨⟨hk.1.le, hk.2.2.1.le, hk.2.2.2.2.1.le⟩, ⟨hk.2.1.le, hk.2.2.2.1.le, hk.2.2.2.2.2.le⟩⟩

private noncomputable def boostFn (isAxis2 : Bool) (η : ℝ) (k : X3) : X3 :=
  if isAxis2 then
    (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)
  else
    (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)

private lemma boostFn_zero (isAxis2 : Bool) (k : X3) : boostFn isAxis2 0 k = k := by
  cases isAxis2 <;> simp [boostFn]

private lemma boostFn_add (isAxis2 : Bool) (η₁ η₂ : ℝ) (k : X3) :
    boostFn isAxis2 (η₁ + η₂) k = boostFn isAxis2 η₁ (boostFn isAxis2 η₂ k) := by
  cases isAxis2 <;>
    simp only [boostFn, Bool.false_eq_true, ↓reduceIte, Real.cosh_add, Real.sinh_add] <;>
    ext <;> dsimp only <;> ring

private lemma boostFn_neg_cancel (isAxis2 : Bool) (η : ℝ) (k : X3) :
    boostFn isAxis2 η (boostFn isAxis2 (-η) k) = k := by
  rw [← boostFn_add, add_neg_cancel, boostFn_zero]

private lemma boostFn_cancel_neg (isAxis2 : Bool) (η : ℝ) (k : X3) :
    boostFn isAxis2 (-η) (boostFn isAxis2 η k) = k := by
  rw [← boostFn_add, neg_add_cancel, boostFn_zero]

private noncomputable def boostLinearEquiv (isAxis2 : Bool) (η : ℝ) : X3 ≃ₗ[ℝ] X3 where
  toFun := boostFn isAxis2 η
  invFun := boostFn isAxis2 (-η)
  map_add' x y := by cases isAxis2 <;> simp only [boostFn, Bool.false_eq_true, ↓reduceIte] <;>
    ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r x := by cases isAxis2 <;> simp only [boostFn, Bool.false_eq_true, ↓reduceIte,
    RingHom.id_apply] <;> ext <;> dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  left_inv := boostFn_cancel_neg isAxis2 η
  right_inv := boostFn_neg_cancel isAxis2 η

private noncomputable def boostCLE (isAxis2 : Bool) (η : ℝ) : X3 ≃L[ℝ] X3 :=
  (boostLinearEquiv isAxis2 η).toContinuousLinearEquiv

private lemma boostCLE_apply (isAxis2 : Bool) (η : ℝ) (k : X3) :
    boostCLE isAxis2 η k = boostFn isAxis2 η k := rfl

private lemma boostCLE_symm_apply (isAxis2 : Bool) (η : ℝ) (k : X3) :
    (boostCLE isAxis2 η).symm k = boostFn isAxis2 (-η) k := rfl

private lemma continuous_boostFn_uncurry (isAxis2 : Bool) :
    Continuous (fun p : ℝ × X3 => boostFn isAxis2 p.1 p.2) := by
  cases isAxis2 <;> simp only [boostFn, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private lemma mink3_boost_left (isAxis2 : Bool) (η : ℝ) (k x : X3) :
    mink3 (boostFn isAxis2 η k) x = mink3 k (boostFn isAxis2 (-η) x) := by
  cases isAxis2 <;>
    simp only [boostFn, mink3, Bool.false_eq_true, ↓reduceIte, Real.cosh_neg, Real.sinh_neg] <;>
    ring

private lemma mink3_boost_both (isAxis2 : Bool) (η : ℝ) (k x : X3) :
    mink3 (boostFn isAxis2 η k) (boostFn isAxis2 η x) = mink3 k x := by
  rw [mink3_boost_left, boostFn_cancel_neg]

private lemma mass3_boost (isAxis2 : Bool) (η : ℝ) (k : X3) :
    mass3 (boostFn isAxis2 η k) = mass3 k := by
  have h := mink3_boost_both isAxis2 η k k
  unfold mass3 mink3 at *
  have h1 : (boostFn isAxis2 η k).2.2 ^ 2 -
      ((boostFn isAxis2 η k).1 ^ 2 + (boostFn isAxis2 η k).2.1 ^ 2) =
      k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by linarith
  rw [h1]

private lemma boost_forward_timelike (isAxis2 : Bool) (η : ℝ) (k : X3)
    (hk0 : 0 < k.2.2) (hmk : 0 < mink3 k k) :
    0 < (boostFn isAxis2 η k).2.2 := by
  have hcosh_pos : 0 < Real.cosh η := Real.cosh_pos η
  have hcs : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
  have hsinh_lt : |Real.sinh η| < Real.cosh η := by
    have hsq : |Real.sinh η| ^ 2 < Real.cosh η ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (Real.sinh η)]
  unfold mink3 at hmk
  cases isAxis2
  · simp only [boostFn, Bool.false_eq_true, ↓reduceIte]
    have hk1_lt : |k.1| < k.2.2 := by
      have hsq : |k.1| ^ 2 < k.2.2 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg k.2.1]
      nlinarith [abs_nonneg k.1]
    have hprod : |Real.sinh η * k.1| < Real.cosh η * k.2.2 := by
      rw [abs_mul]
      exact mul_lt_mul'' hsinh_lt hk1_lt (abs_nonneg _) (abs_nonneg _)
    linarith [(abs_lt.mp hprod).1]
  · simp only [boostFn, ↓reduceIte]
    have hk2_lt : |k.2.1| < k.2.2 := by
      have hsq : |k.2.1| ^ 2 < k.2.2 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg k.1]
      nlinarith [abs_nonneg k.2.1]
    have hprod : |Real.sinh η * k.2.1| < Real.cosh η * k.2.2 := by
      rw [abs_mul]
      exact mul_lt_mul'' hsinh_lt hk2_lt (abs_nonneg _) (abs_nonneg _)
    linarith [(abs_lt.mp hprod).1]

private lemma boost_distinct_shell_vel (isAxis2 : Bool) (η : ℝ) (k l : X3)
    (hk0 : 0 < k.2.2) (hmk : 0 < mink3 k k) (hl0 : 0 < l.2.2) (hml : 0 < mink3 l l)
    (hne : (k.1 / k.2.2, k.2.1 / k.2.2) ≠ (l.1 / l.2.2, l.2.1 / l.2.2)) :
    ((boostFn isAxis2 η k).1 / (boostFn isAxis2 η k).2.2,
      (boostFn isAxis2 η k).2.1 / (boostFn isAxis2 η k).2.2) ≠
    ((boostFn isAxis2 η l).1 / (boostFn isAxis2 η l).2.2,
      (boostFn isAxis2 η l).2.1 / (boostFn isAxis2 η l).2.2) := by
  intro heq
  have hk'0 : 0 < (boostFn isAxis2 η k).2.2 := boost_forward_timelike isAxis2 η k hk0 hmk
  have hl'0 : 0 < (boostFn isAxis2 η l).2.2 := boost_forward_timelike isAxis2 η l hl0 hml
  have h1 : (boostFn isAxis2 η k).1 / (boostFn isAxis2 η k).2.2 =
      (boostFn isAxis2 η l).1 / (boostFn isAxis2 η l).2.2 := congrArg Prod.fst heq
  have h2 : (boostFn isAxis2 η k).2.1 / (boostFn isAxis2 η k).2.2 =
      (boostFn isAxis2 η l).2.1 / (boostFn isAxis2 η l).2.2 := congrArg Prod.snd heq
  let c : ℝ := (boostFn isAxis2 η k).2.2 / (boostFn isAxis2 η l).2.2
  have hc_pos : 0 < c := div_pos hk'0 hl'0
  have hscale : boostFn isAxis2 η k = c • boostFn isAxis2 η l := by
    ext
    · dsimp only [Prod.smul_fst, smul_eq_mul, c]
      have := (div_eq_div_iff hk'0.ne' hl'0.ne').mp h1
      field_simp [hl'0.ne']; linarith
    · dsimp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, c]
      have := (div_eq_div_iff hk'0.ne' hl'0.ne').mp h2
      field_simp [hl'0.ne']; linarith
    · dsimp only [Prod.smul_snd, smul_eq_mul, c]
      field_simp [hl'0.ne']
  have hkl : k = c • l := by
    have hmap := congrArg (boostLinearEquiv isAxis2 (-η)) hscale
    rw [map_smul] at hmap
    simpa [boostLinearEquiv, boostFn_cancel_neg] using hmap
  apply hne
  rw [hkl]
  ext <;> dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · field_simp [hc_pos.ne', hl0.ne']
  · field_simp [hc_pos.ne', hl0.ne']

private noncomputable def fin3EquivX3 : (Fin 3 → ℝ) ≃ₗ[ℝ] X3 where
  toFun v := (v 0, v 1, v 2)
  invFun x := ![x.1, x.2.1, x.2.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma det_boostLinearEquiv (isAxis2 : Bool) (η : ℝ) :
    LinearMap.det (boostLinearEquiv isAxis2 η : X3 →ₗ[ℝ] X3) = 1 := by
  let b : Module.Basis (Fin 3) ℝ X3 := (Pi.basisFun ℝ (Fin 3)).map fin3EquivX3
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    if isAxis2 then
      !![1, 0, 0; 0, Real.cosh η, Real.sinh η; 0, Real.sinh η, Real.cosh η]
    else
      !![Real.cosh η, 0, Real.sinh η; 0, 1, 0; Real.sinh η, 0, Real.cosh η]
  have hmat : LinearMap.toMatrix b b (boostLinearEquiv isAxis2 η : X3 →ₗ[ℝ] X3) = M := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hbj : b j = ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) 0,
        (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 1, (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 2) := by
      simp [b]; rfl
    have hrepr : ∀ x : X3, b.repr x i = (![x.1, x.2.1, x.2.2] : Fin 3 → ℝ) i := fun x => by
      simp [b]; rfl
    rw [hbj, hrepr]
    cases isAxis2 <;> fin_cases i <;> fin_cases j <;>
      simp [boostLinearEquiv, boostFn, M]
  rw [← LinearMap.det_toMatrix b, hmat]
  cases isAxis2
  · simp only [M, Bool.false_eq_true, ↓reduceIte, Matrix.det_fin_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
      Matrix.head_fin_const]
    have hcs := Real.cosh_sq_sub_sinh_sq η
    nlinarith
  · simp only [M, ↓reduceIte, Matrix.det_fin_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
      Matrix.head_fin_const]
    have hcs := Real.cosh_sq_sub_sinh_sq η
    nlinarith

private lemma measurePreserving_boost (isAxis2 : Bool) (η : ℝ) :
    MeasurePreserving (boostCLE isAxis2 η) volume volume := by
  have hmeas : Measurable (boostCLE isAxis2 η) := (boostCLE isAxis2 η).continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hpre := Measure.addHaar_preimage_linearEquiv (μ := (volume : Measure X3))
    (boostLinearEquiv isAxis2 η) s
  change volume ((boostLinearEquiv isAxis2 η) ⁻¹' s) = volume s
  have hsymm : ((boostLinearEquiv isAxis2 η).symm : X3 →ₗ[ℝ] X3) =
      (boostLinearEquiv isAxis2 (-η) : X3 →ₗ[ℝ] X3) := rfl
  rw [hpre, hsymm, det_boostLinearEquiv isAxis2 (-η)]
  simp

private lemma measurePreserving_boost_pi (isAxis2 : Bool) (η : ℝ) (r : ℕ) :
    MeasurePreserving (fun (x : Fin r → X3) (j : Fin r) => boostCLE isAxis2 η (x j))
      (volume : Measure (Fin r → X3)) volume :=
  measurePreserving_pi _ _ (fun _ : Fin r => measurePreserving_boost isAxis2 η)

private lemma vel3_eq_div_e_on_shell {lam : ℝ} (hlam : 0 < lam) {k : X3}
    (hk0 : 0 < k.2.2) (hm : mass3 k = lam) :
    vel3 lam k = (k.1 / k.2.2, k.2.1 / k.2.2) := by
  have hsq : k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) = lam ^ 2 := by
    have hnn : 0 ≤ k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by
      by_contra hlt
      push Not at hlt
      have h0 : mass3 k = 0 := Real.sqrt_eq_zero_of_nonpos hlt.le
      linarith
    have := congrArg (· ^ 2) hm
    simpa [mass3, Real.sq_sqrt hnn] using this
  have hω : Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) = k.2.2 := by
    have : lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2 = k.2.2 ^ 2 := by linarith
    rw [this, Real.sqrt_sq hk0.le]
  simp [vel3, hω]

private lemma hRel3_eq_zero_on_shell {lam : ℝ} (hlam : 0 < lam) {k : X3}
    (hk0 : 0 < k.2.2) (hm : mass3 k = lam) :
    hRel3 lam k = 0 := by
  have hsq : k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) = lam ^ 2 := by
    have hnn : 0 ≤ k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by
      by_contra hlt
      push Not at hlt
      have h0 : mass3 k = 0 := Real.sqrt_eq_zero_of_nonpos hlt.le
      linarith
    have := congrArg (· ^ 2) hm
    simpa [mass3, Real.sq_sqrt hnn] using this
  have hω : Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) = k.2.2 := by
    have : lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2 = k.2.2 ^ 2 := by linarith
    rw [this, Real.sqrt_sq hk0.le]
  simp [hRel3, hω]

/-! ### Part 2: Fourier Inversion, Lemma 14.0 (Shell Only), and Prefix Shell Annihilation -/

private lemma integral_comp_cle {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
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

private noncomputable def coordEquiv3 : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] X3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v 0, v 1, v 2)
      invFun := fun p => !₂[p.1, p.2.1, p.2.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }

private noncomputable def dualEquiv3 : X3 ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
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

private lemma inner_dualEquiv3 (v : EuclideanSpace ℝ (Fin 3)) (x : X3) :
    2 * Real.pi * @inner ℝ _ _ v (dualEquiv3 x) = mink3 (coordEquiv3 v) x := by
  have h : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : @inner ℝ _ _ v (dualEquiv3 x) = v 0 * (-(2 * Real.pi)⁻¹ * x.1) +
      v 1 * (-(2 * Real.pi)⁻¹ * x.2.1) + v 2 * ((2 * Real.pi)⁻¹ * x.2.2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [dualEquiv3, mul_comm]
  have h2 : mink3 (coordEquiv3 v) x = v 2 * x.2.2 - v 0 * x.1 - v 1 * x.2.1 := rfl
  rw [h1, h2]
  field_simp
  ring

private lemma exists_schwartz_packet3 (F : X3 → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) :
    ∃ (S : SchwartzMap X3 ℂ) (c : ℂ), c ≠ 0 ∧
      (∀ x, S x = ∫ k, F k * ph3 (-(mink3 k x))) ∧
      ∀ k, ∫ x, S x * ph3 (mink3 k x) = c * F k := by
  obtain ⟨c₁, hc₁, h₁⟩ := integral_comp_cle coordEquiv3
  obtain ⟨c₂, hc₂, h₂⟩ := integral_comp_cle dualEquiv3
  have hcF : HasCompactSupport (F ∘ coordEquiv3) :=
    hc.comp_homeomorph coordEquiv3.toHomeomorph
  have hsF : ContDiff ℝ (⊤ : ℕ∞) (F ∘ coordEquiv3) := hF.comp coordEquiv3.contDiff
  let F' : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := hcF.toSchwartzMap hsF
  have hF' : ∀ v, F' v = F (coordEquiv3 v) := fun _ => rfl
  let Fh : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := FourierTransform.fourier F'
  have hFh : ∀ w, Fh w = ∫ v, F (coordEquiv3 v) * ph3 (-(2 * Real.pi * @inner ℝ _ _ v w)) := by
    intro w
    have h0 : Fh w = FourierTransform.fourier (F' : EuclideanSpace ℝ (Fin 3) → ℂ) w := by
      rw [← SchwartzMap.fourier_coe]
    rw [h0, Real.fourier_eq']
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul, hF', ph3]
    rw [mul_comm]
    congr 2
    push_cast; ring
  have hinv : ∀ v, ∫ w, Fh w * ph3 (2 * Real.pi * @inner ℝ _ _ v w) = F (coordEquiv3 v) := by
    intro v
    have h0 : FourierTransformInv.fourierInv Fh = F' := FourierTransform.fourierInv_fourier_eq F'
    have h1 : FourierTransformInv.fourierInv (Fh : EuclideanSpace ℝ (Fin 3) → ℂ) v =
        F (coordEquiv3 v) := by
      rw [← SchwartzMap.fourierInv_coe, h0, hF']
    rw [← h1, Real.fourierInv_eq']
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [smul_eq_mul, ph3]
    rw [mul_comm, real_inner_comm]
    congr 2
    push_cast; ring
  refine ⟨c₁⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dualEquiv3 Fh, c₁⁻¹ * c₂,
    mul_ne_zero (inv_ne_zero hc₁) hc₂, fun x => ?_, fun k => ?_⟩
  · have h3 : (c₁⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dualEquiv3 Fh : SchwartzMap X3 ℂ) x
        = c₁⁻¹ * Fh (dualEquiv3 x) := rfl
    rw [h3, hFh]
    simp only [inner_dualEquiv3]
    rw [h₁ fun k => F k * ph3 (-(mink3 k x)), inv_mul_cancel_left₀ hc₁]
  · have h3 : ∀ x, (c₁⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dualEquiv3 Fh :
        SchwartzMap X3 ℂ) x * ph3 (mink3 k x) =
        c₁⁻¹ * (Fh (dualEquiv3 x) *
          ph3 (2 * Real.pi * @inner ℝ _ _ (coordEquiv3.symm k) (dualEquiv3 x))) := by
      intro x
      rw [inner_dualEquiv3, ContinuousLinearEquiv.apply_symm_apply, ← mul_assoc]
      rfl
    simp only [h3]
    rw [MeasureTheory.integral_const_mul,
      h₂ fun w => Fh w * ph3 (2 * Real.pi * @inner ℝ _ _ (coordEquiv3.symm k) w), hinv,
      ContinuousLinearEquiv.apply_symm_apply, mul_assoc]

private lemma schwartz_rapid_decay3 (S : SchwartzMap X3 ℂ) :
    Continuous (S : X3 → ℂ) ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ x : X3, ‖S x‖ ≤ C / (1 + ‖x‖) ^ N := by
  refine ⟨S.continuous, fun N => ?_⟩
  let C : ℝ := 2 ^ N * ((Finset.Iic (N, 0)).sup
    (fun m : ℕ × ℕ => (SchwartzMap.seminorm ℂ m.1 m.2 : Seminorm ℂ (SchwartzMap X3 ℂ)))) S
  refine ⟨C, fun x => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have hx := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 0)) le_rfl le_rfl S x
  rw [norm_iteratedFDeriv_zero] at hx
  linarith [mul_comm ‖S x‖ ((1 + ‖x‖) ^ N)]

private lemma integrable_schwartz_smul3 {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : SchwartzMap X3 ℂ) (f : X3 → H) (hf : Continuous f)
    (hgrow : ∃ (C : ℝ) (M : ℕ), ∀ x : X3, ‖f x‖ ≤ C * (1 + ‖x‖) ^ M) :
    Integrable (fun x : X3 => S x • f x) volume := by
  obtain ⟨Cf0, M, hCf⟩ := hgrow
  let Cf : ℝ := max Cf0 0
  obtain ⟨Cs0, hCs⟩ := (schwartz_rapid_decay3 S).2 (M + 6)
  let Cs : ℝ := max Cs0 0
  have hphi3 : Integrable
      (fun x : X3 => (1 + x.1 ^ 2)⁻¹ * ((1 + x.2.1 ^ 2)⁻¹ * (1 + x.2.2 ^ 2)⁻¹)) volume :=
    integrable_inv_one_add_sq.mul_prod
      (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq)
  refine (hphi3.const_mul (Cs * Cf)).mono'
    (S.continuous.smul hf).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  have h1 : ‖S x‖ ≤ Cs / (1 + ‖x‖) ^ (M + 6) :=
    (hCs x).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have h2 : ‖f x‖ ≤ Cf * (1 + ‖x‖) ^ M :=
    (hCf x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hx1 : 1 + x.1 ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
    have h : |x.1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_fst_le x
    have hsq : x.1 ^ 2 ≤ ‖x‖ ^ 2 := by rw [← sq_abs x.1]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith [norm_nonneg x]
  have hx2 : 1 + x.2.1 ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
    have h : |x.2.1| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using (norm_fst_le x.2).trans (norm_snd_le x)
    have hsq : x.2.1 ^ 2 ≤ ‖x‖ ^ 2 := by rw [← sq_abs x.2.1]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith [norm_nonneg x]
  have hx3 : 1 + x.2.2 ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
    have h : |x.2.2| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using (norm_snd_le x.2).trans (norm_snd_le x)
    have hsq : x.2.2 ^ 2 ≤ ‖x‖ ^ 2 := by rw [← sq_abs x.2.2]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith [norm_nonneg x]
  have h6 : (1 + x.1 ^ 2) * ((1 + x.2.1 ^ 2) * (1 + x.2.2 ^ 2)) ≤ (1 + ‖x‖) ^ 6 := by
    have h23 := mul_le_mul hx2 hx3 (by positivity) (by positivity)
    have h123 := mul_le_mul hx1 h23 (by positivity) (by positivity)
    linarith [show (1 + ‖x‖) ^ 2 * ((1 + ‖x‖) ^ 2 * (1 + ‖x‖) ^ 2) = (1 + ‖x‖) ^ 6 by ring]
  have hinv6 : (1 + ‖x‖) ^ M / (1 + ‖x‖) ^ (M + 6) ≤
      (1 + x.1 ^ 2)⁻¹ * ((1 + x.2.1 ^ 2)⁻¹ * (1 + x.2.2 ^ 2)⁻¹) := by
    have hrew : (1 + x.1 ^ 2)⁻¹ * ((1 + x.2.1 ^ 2)⁻¹ * (1 + x.2.2 ^ 2)⁻¹) =
        1 / ((1 + x.1 ^ 2) * ((1 + x.2.1 ^ 2) * (1 + x.2.2 ^ 2))) := by field_simp
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)
  calc ‖S x‖ * ‖f x‖
      ≤ (Cs / (1 + ‖x‖) ^ (M + 6)) * (Cf * (1 + ‖x‖) ^ M) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (Cs * Cf) * ((1 + ‖x‖) ^ M / (1 + ‖x‖) ^ (M + 6)) := by ring
    _ ≤ (Cs * Cf) * ((1 + x.1 ^ 2)⁻¹ * ((1 + x.2.1 ^ 2)⁻¹ * (1 + x.2.2 ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left hinv6 (by positivity)

private lemma inner_append_shift
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : List (SchwartzMap X3 ℂ) → H)
    (conjS : SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hshift : ∀ (f : SchwartzMap X3 ℂ) (P Q : List (SchwartzMap X3 ℂ)),
      @inner ℂ H _ (Φ P) (Φ (f :: Q)) = @inner ℂ H _ (Φ (conjS f :: P)) (Φ Q)) :
    ∀ (L P Q : List (SchwartzMap X3 ℂ)),
      @inner ℂ H _ (Φ P) (Φ (L ++ Q)) = @inner ℂ H _ (Φ ((L.map conjS).reverse ++ P)) (Φ Q)
  | [], P, Q => by simp
  | f :: L, P, Q => by
    simp only [List.cons_append, List.map_cons, List.reverse_cons, List.append_assoc,
      List.nil_append]
    rw [hshift f P (L ++ Q), inner_append_shift Φ conjS hshift L (conjS f :: P) Q]

/-- **Prefix rule + Lemma S shell annihilation:** if `F : X3 → ℂ` is smooth with compact support
and vanishes `μ (Φ M)`-a.e., then `∫ x, (∫ k, F k * exp(-i mink k x)) • Φ (L ++ M.map (T x)) = 0`
for every prefix list `L`. -/
private lemma prefix_shell_annihilation
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℝ) (hm : 0 < m)
    (Φ : List (SchwartzMap X3 ℂ) → H)
    (T : X3 → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (conjS : SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hconj : ∀ f x, conjS f x = star (f x))
    (hlin : ∀ (P Q : List (SchwartzMap X3 ℂ)) (a b : ℂ) (f g : SchwartzMap X3 ℂ),
      Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap X3 ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hvac_norm : ‖Φ []‖ = 1)
    (hshift : ∀ (f : SchwartzMap X3 ℂ) (P Q : List (SchwartzMap X3 ℂ)),
      @inner ℂ H _ (Φ P) (Φ (f :: Q)) = @inner ℂ H _ (Φ (conjS f :: P)) (Φ Q))
    (hdense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ)
    (U : X3 → (H →L[ℂ] H))
    (hU_iso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖)
    (hU_zero : U (0, 0, 0) = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ a b ψ, U (a + b) ψ = U a (U b ψ))
    (hU_cont : ∀ ψ, Continuous (fun a => U a ψ))
    (hU_Φ : ∀ a L, U a (Φ L) = Φ (L.map (T a)))
    (μ : H → Measure X3) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (hμ_spec : ∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : X3, Complex.exp (Complex.I * ((mink3 k a : ℝ) : ℂ)) ∂(μ ψ))
    (hμ_cone : ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink3 k k))} = 0)
    (hμ_vac : ∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ [])
    (F : X3 → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hF_cs : HasCompactSupport F)
    (L M : List (SchwartzMap X3 ℂ))
    (hF_ae : ∀ᵐ k ∂(μ (Φ M)), F k = 0) :
    (∫ x : X3, (∫ k : X3, F k * ph3 (-(mink3 k x)) ∂volume) •
      Φ (L ++ M.map (T x)) ∂volume) = 0 := by
  obtain ⟨S, c, hc_ne, hS_eq, hS_inv⟩ := exists_schwartz_packet3 F hF hF_cs
  have hS_rd := schwartz_rapid_decay3 S
  have hLemmaS := (sec5_step12_exact_pair_and_vacuum_annihilation_for_lists_proof
    m hm Φ T hT conjS hconj hlin hbound hvac_norm hshift hdense U hU_iso hU_zero hU_add hU_cont
    hU_Φ μ hμ_spec hμ_cone hμ_vac).1
  have hBase_zero : (∫ x : X3, S x • U x (Φ M) ∂volume) = 0 := by
    have hnorm := hLemmaS S (Φ M) hS_rd.1 hS_rd.2
    have hzero_int : (∫ k : X3,
        ‖∫ x : X3, S x * Complex.exp (Complex.I * ((mink3 k x : ℝ) : ℂ)) ∂volume‖ ^ 2
        ∂(μ (Φ M))) = 0 := by
      refine integral_eq_zero_of_ae (hF_ae.mono fun k hk => ?_)
      have hinv := hS_inv k
      change ‖∫ x : X3, S x * ph3 (mink3 k x) ∂volume‖ ^ 2 = 0
      rw [hinv, hk, mul_zero, norm_zero, zero_pow two_ne_zero]
    change ‖∫ x : X3, S x • U x (Φ M) ∂volume‖ ^ 2 =
      ∫ k : X3, ‖∫ x : X3, S x * Complex.exp (Complex.I * ((mink3 k x : ℝ) : ℂ)) ∂volume‖ ^ 2
        ∂(μ (Φ M)) at hnorm
    rw [hzero_int] at hnorm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  -- Show the prefixed integral is orthogonal to every Φ P, hence 0 by density
  have hΨ_cont_grow : Continuous (fun x : X3 => Φ (L ++ M.map (T x))) ∧
      ∃ (C : ℝ) (N : ℕ), ∀ x : X3, ‖Φ (L ++ M.map (T x))‖ ≤ C * (1 + ‖x‖) ^ N := by
    have h11B := sec5_step11B_translated_strings_continuous_polynomial_growth_proof
      Φ T hT hlin hbound 2 (fun j : Fin 2 => if j = 0 then L else M)
    have hT0 : ∀ f : SchwartzMap X3 ℂ, T (0, 0, 0) f = f := by
      intro f; ext x; rw [hT]
      have hx0 : x - (0, 0, 0) = x := by ext <;> simp
      rw [hx0]
    have hLmap : L.map (T (0, 0, 0)) = L := by
      rw [show T (0, 0, 0) = id from funext hT0, List.map_id]
    have hEq : (fun x : X3 => Φ (L ++ M.map (T x))) =
        (fun y : Fin 2 → X3 =>
          Φ (List.ofFn (fun j : Fin 2 => (if j = 0 then L else M).map (T (y j)))).flatten) ∘
        (fun x : X3 => fun j : Fin 2 => if j = 0 then (0, 0, 0) else x) := by
      ext x
      simp [List.ofFn_succ, hLmap]
    refine ⟨by rw [hEq]; exact h11B.1.comp (continuous_pi fun j => by
      fin_cases j
      · exact continuous_const
      · exact continuous_id), ?_⟩
    obtain ⟨C, N, hCN⟩ := h11B.2
    refine ⟨C, N, fun x => ?_⟩
    have hnx : ‖(fun j : Fin 2 => if j = 0 then (0, 0, 0) else x)‖ = ‖x‖ := by
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun j => ?_
        fin_cases j <;> simp [norm_nonneg]
      · simpa using norm_le_pi_norm (fun j : Fin 2 => if j = 0 then (0, 0, 0) else x) 1
    have hfx := hCN (fun j : Fin 2 => if j = 0 then (0, 0, 0) else x)
    rw [hnx] at hfx
    have hx_eq := congrFun hEq x
    dsimp only [Function.comp_apply] at hx_eq
    rw [hx_eq]
    exact hfx
  have hInt_pref : Integrable (fun x : X3 => S x • Φ (L ++ M.map (T x))) volume :=
    integrable_schwartz_smul3 S _ hΨ_cont_grow.1 hΨ_cont_grow.2
  have hInt_base : Integrable (fun x : X3 => S x • U x (Φ M)) volume := by
    refine integrable_schwartz_smul3 S (fun x => U x (Φ M)) (hU_cont (Φ M))
      ⟨‖Φ M‖, 0, fun x => by rw [hU_iso, pow_zero, mul_one]⟩
  have hEqS : (∫ x : X3, (∫ k : X3, F k * ph3 (-(mink3 k x)) ∂volume) •
        Φ (L ++ M.map (T x)) ∂volume) =
      ∫ x : X3, S x • Φ (L ++ M.map (T x)) ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hS_eq x]
  rw [hEqS]
  let v : H := ∫ x : X3, S x • Φ (L ++ M.map (T x)) ∂volume
  have horth_range : ∀ P : List (SchwartzMap X3 ℂ), @inner ℂ H _ (Φ P) v = 0 := by
    intro P
    change @inner ℂ H _ (Φ P) (∫ x : X3, S x • Φ (L ++ M.map (T x)) ∂volume) = 0
    rw [← integral_inner hInt_pref]
    have hshift_each : ∀ x : X3,
        @inner ℂ H _ (Φ P) (S x • Φ (L ++ M.map (T x))) =
          @inner ℂ H _ (Φ ((L.map conjS).reverse ++ P)) (S x • U x (Φ M)) := by
      intro x
      rw [inner_smul_right, inner_smul_right, inner_append_shift Φ conjS hshift L P (M.map (T x)),
        hU_Φ x M]
    simp_rw [hshift_each]
    rw [integral_inner hInt_base, hBase_zero, inner_zero_right]
  have horth_span : ∀ w ∈ Submodule.span ℂ (Set.range Φ), @inner ℂ H _ w v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨P, rfl⟩
      exact horth_range P
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hv_mem : v ∈ closure (Submodule.span ℂ (Set.range Φ) : Set H) := by
    rw [hdense]; trivial
  have hvv : @inner ℂ H _ v v = 0 := by
    have hclosed : IsClosed {w : H | @inner ℂ H _ w v = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    exact (closure_minimal (fun w hw => horth_span w hw) hclosed) hv_mem
  exact inner_self_eq_zero.mp hvv

/-! ### Part 3: Smooth 3D Box Bumps, Telescopic Partition of Unity, and Lemma 14.1 (Cutting) -/

private lemma exists_box_bump3 (k₀ : X3) {r : ℝ} (hr : 0 < r) :
    ∃ ψ : X3 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ k, 0 ≤ ψ k ∧ ψ k ≤ 1) ∧
      (∀ k ∈ openBox3 (k₀.1 - r / 2, k₀.2.1 - r / 2, k₀.2.2 - r / 2)
          (k₀.1 + r / 2, k₀.2.1 + r / 2, k₀.2.2 + r / 2), ψ k = 1) ∧
      tsupport ψ ⊆ openBox3 (k₀.1 - r, k₀.2.1 - r, k₀.2.2 - r)
        (k₀.1 + r, k₀.2.1 + r, k₀.2.2 + r) := by
  let b1 : ContDiffBump k₀.1 := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  let b2 : ContDiffBump k₀.2.1 := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  let b3 : ContDiffBump k₀.2.2 := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  let ψ : X3 → ℝ := fun k => b1 k.1 * (b2 k.2.1 * b3 k.2.2)
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · exact (b1.contDiff.comp contDiff_fst).mul
      ((b2.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
        (b3.contDiff.comp (contDiff_snd.comp contDiff_snd)))
  · intro k
    refine ⟨mul_nonneg b1.nonneg (mul_nonneg b2.nonneg b3.nonneg), ?_⟩
    have h23 : b2 k.2.1 * b3 k.2.2 ≤ 1 := by
      calc b2 k.2.1 * b3 k.2.2 ≤ 1 * 1 := mul_le_mul b2.le_one b3.le_one b3.nonneg zero_le_one
        _ = 1 := one_mul 1
    calc b1 k.1 * (b2 k.2.1 * b3 k.2.2) ≤ 1 * 1 :=
          mul_le_mul b1.le_one h23 (mul_nonneg b2.nonneg b3.nonneg) zero_le_one
      _ = 1 := one_mul 1
  · intro k hk
    have h1 : b1 k.1 = 1 := b1.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp only [b1]
      exact ⟨by linarith [hk.1], by linarith [hk.2.1]⟩)
    have h2 : b2 k.2.1 = 1 := b2.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp only [b2]
      exact ⟨by linarith [hk.2.2.1], by linarith [hk.2.2.2.1]⟩)
    have h3 : b3 k.2.2 = 1 := b3.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp only [b3]
      exact ⟨by linarith [hk.2.2.2.2.1], by linarith [hk.2.2.2.2.2]⟩)
    simp [ψ, h1, h2, h3]
  · let Kbox : Set X3 :=
      Set.Icc (k₀.1 - 3 * r / 4, k₀.2.1 - 3 * r / 4, k₀.2.2 - 3 * r / 4)
        (k₀.1 + 3 * r / 4, k₀.2.1 + 3 * r / 4, k₀.2.2 + 3 * r / 4)
    have hsub1 : tsupport ψ ⊆ Kbox := by
      refine closure_minimal ?_ isClosed_Icc
      intro k hk
      simp only [Function.mem_support, ψ] at hk
      have h1 : k.1 ∈ tsupport b1 := subset_tsupport _ (fun h => hk (by simp [h]))
      have h2 : k.2.1 ∈ tsupport b2 := subset_tsupport _ (fun h => hk (by simp [h]))
      have h3 : k.2.2 ∈ tsupport b3 := subset_tsupport _ (fun h => hk (by simp [h]))
      rw [b1.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at h1
      rw [b2.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at h2
      rw [b3.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at h3
      dsimp only [b1, b2, b3] at h1 h2 h3
      exact ⟨⟨by linarith [h1.1], by linarith [h2.1], by linarith [h3.1]⟩,
        ⟨by linarith [h1.2], by linarith [h2.2], by linarith [h3.2]⟩⟩
    refine hsub1.trans fun k hk => ?_
    exact ⟨by linarith [hk.1.1], by linarith [hk.2.1],
      by linarith [hk.1.2.1], by linarith [hk.2.2.1],
      by linarith [hk.1.2.2], by linarith [hk.2.2.2]⟩

private lemma telescopic_pou_sum {n : ℕ} (ψ : Fin n → X3 → ℝ) (k : X3) :
    (∑ p : Fin n, (∏ q ∈ Finset.univ.filter (fun q : Fin n => q.val < p.val), (1 - ψ q k)) *
        ψ p k) =
      1 - ∏ p : Fin n, (1 - ψ p k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hprev :
        (∑ i : Fin m,
          (∏ q ∈ Finset.univ.filter (fun q : Fin (m + 1) => q.val < i.castSucc.val),
            (1 - ψ q k)) * ψ i.castSucc k) =
          1 - ∏ i : Fin m, (1 - ψ i.castSucc k) := by
      have hcongr : ∀ i : Fin m,
          (∏ q ∈ Finset.univ.filter (fun q : Fin (m + 1) => q.val < i.castSucc.val),
            (1 - ψ q k)) =
            ∏ q ∈ Finset.univ.filter (fun q : Fin m => q.val < i.val), (1 - ψ q.castSucc k) := by
        intro i
        refine Finset.prod_bij (fun q _ => ⟨q.val, by
            have := (Finset.mem_filter.mp (by assumption)).2
            omega⟩) ?_ ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact hq
        · intro q₁ _ q₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact ⟨q.castSucc, by simp [hq], Fin.ext rfl⟩
        · intro q _
          rfl
      simp_rw [hcongr]
      exact ih (fun i => ψ i.castSucc)
    have hlast :
        (∏ q ∈ Finset.univ.filter (fun q : Fin (m + 1) => q.val < (Fin.last m).val),
          (1 - ψ q k)) =
          ∏ i : Fin m, (1 - ψ i.castSucc k) := by
      refine Finset.prod_bij (fun q hq => ⟨q.val, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro q₁ _ q₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i _; exact ⟨i.castSucc, by simp [i.isLt], Fin.ext rfl⟩
      · intro q _; rfl
    rw [hprev, hlast]
    ring

private lemma compact_disjoint_vel_sep {r : ℕ} (V : Fin r → Set (ℝ × ℝ))
    (hcomp : ∀ j, IsCompact (V j))
    (hdisj : ∀ i j, i ≠ j → Disjoint (V i) (V j)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, i ≠ j → ∀ u ∈ V i, ∀ v ∈ V j, 4 * ε ≤ ‖u - v‖ := by
  have hpair : ∀ i j : Fin r, i ≠ j → ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ V i, ∀ v ∈ V j, 4 * ε ≤ ‖u - v‖ := by
    intro i j hij
    by_cases hne : (V i ×ˢ V j).Nonempty
    · have hcont : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ‖p.1 - p.2‖) (V i ×ˢ V j) :=
        (continuous_fst.sub continuous_snd).norm.continuousOn
      obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := ((hcomp i).prod (hcomp j)).exists_isMinOn hne hcont
      have hpos : 0 < ‖p₀.1 - p₀.2‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro heq
        exact Set.disjoint_left.mp (hdisj i j hij) hp₀_mem.1 (heq ▸ hp₀_mem.2)
      refine ⟨‖p₀.1 - p₀.2‖ / 4, by linarith, fun u hu v hv => ?_⟩
      have hle : ‖p₀.1 - p₀.2‖ ≤ ‖u - v‖ := hp₀_min (show (u, v) ∈ V i ×ˢ V j from ⟨hu, hv⟩)
      linarith
    · refine ⟨1, one_pos, fun u hu v hv => ?_⟩
      exact absurd ⟨(u, v), hu, hv⟩ hne
  let ε_pair : Fin r × Fin r → ℝ := fun p =>
    if h : p.1 ≠ p.2 then (hpair p.1 p.2 h).choose else 1
  have hε_pos : ∀ p : Fin r × Fin r, 0 < ε_pair p := fun p => by
    dsimp only [ε_pair]; split_ifs with h
    · exact (hpair p.1 p.2 h).choose_spec.1
    · exact one_pos
  have hFin_ne : (Finset.univ : Finset (Fin r × Fin r)).Nonempty ∨ r = 0 := by
    cases r with
    | zero => exact Or.inr rfl
    | succ m => exact Or.inl ⟨(0, 0), Finset.mem_univ _⟩
  rcases hFin_ne with hne | rfl
  · obtain ⟨p₀, _, hp₀_min⟩ := Finset.exists_min_image Finset.univ ε_pair hne
    refine ⟨ε_pair p₀, hε_pos p₀, fun i j hij u hu v hv => ?_⟩
    have hle : ε_pair p₀ ≤ ε_pair (i, j) := hp₀_min (i, j) (Finset.mem_univ _)
    have hspec : 4 * ε_pair (i, j) ≤ ‖u - v‖ := by
      have := (hpair i j hij).choose_spec.2 u hu v hv
      simpa [ε_pair, hij] using this
    linarith
  · exact ⟨1, one_pos, fun i => i.elim0⟩

/-- **Lemma 14.1 (Cutting around the shell):** Given smooth compactly supported `g : Fin r → X3 → ℂ`
whose supports lie in open single-mass sets `O j ⊆ {k | 0 < k.2.2 ∧ α² < mink k k < β²}` and whose
shell velocity sets `velOf (lam j) '' (tsupport (g j) ∩ {mass k = lam j})` are pairwise disjoint,
produces finitely many admissible letters `(fh_{j, p}, c_{j, p}, d_{j, p}, lo_{j, p}, hi_{j, p})`
summing to `g j` on the mass-`lam j` shell and pairwise velocity-separated across distinct `i ≠ j`. -/
private lemma cut_around_shell
    (m : ℝ) (r : ℕ) (lam : Fin r → ℝ) (hlam : ∀ j, m ≤ lam j ∧ lam j < 2 * m)
    (hm : 0 < m)
    (g : Fin r → X3 → ℂ) (O : Fin r → Set X3)
    (hg_diff : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (g j))
    (hg_cs : ∀ j, HasCompactSupport (g j))
    (hO_open : ∀ j, IsOpen (O j))
    (hO_sub : ∀ j, tsupport (g j) ⊆ O j)
    (hsep_shell : ∀ i j : Fin r, i ≠ j →
      ∀ k ∈ tsupport (g i), ∀ l ∈ tsupport (g j),
        mass3 k = lam i → mass3 l = lam j → vel3 (lam i) k ≠ vel3 (lam j) l) :
    ∃ (M : Fin r → ℕ)
      (fh : ∀ j : Fin r, Fin (M j) → X3 → ℂ)
      (c d lo hi : ∀ j : Fin r, Fin (M j) → X3),
      (∀ j p, ContDiff ℝ (⊤ : ℕ∞) (fh j p)) ∧
      (∀ j p, tsupport (fh j p) ⊆ openBox3 (c j p) (d j p)) ∧
      (∀ j p, Set.Icc (c j p) (d j p) ⊆ O j) ∧
      (∀ j p, ∀ k ∈ Set.Icc (c j p) (d j p),
        ((vel3 (lam j) k).1, (vel3 (lam j) k).2, (1 : ℝ)) ∈ Set.Icc (lo j p) (hi j p)) ∧
      (∀ j, ∀ k ∈ tsupport (g j), mass3 k = lam j →
        (∑ p : Fin (M j), fh j p k) = g j k) ∧
      (∀ j p, tsupport (fh j p) ⊆ tsupport (g j)) ∧
      (∀ i j : Fin r, i ≠ j → ∀ (p : Fin (M i)) (q : Fin (M j)),
        ∀ w ∈ Set.Icc (lo i p) (hi i p), ∀ w' ∈ Set.Icc (lo j q) (hi j q),
          (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) := by
  have hlam_pos : ∀ j, 0 < lam j := fun j => lt_of_lt_of_le hm (hlam j).1
  let K : Fin r → Set X3 := fun j => tsupport (g j) ∩ {k : X3 | mass3 k = lam j}
  have hK_comp : ∀ j, IsCompact (K j) := fun j => by
    refine (hg_cs j).inter_right ?_
    have hcm : Continuous mass3 := by unfold mass3; fun_prop
    exact isClosed_eq hcm continuous_const
  have hvel_cont : ∀ j, Continuous (vel3 (lam j)) := fun j => by
    unfold vel3
    have hne : ∀ k : X3, Real.sqrt ((lam j) ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) ≠ 0 := fun k => by
      have := hlam_pos j
      positivity
    exact (continuous_fst.div (by fun_prop) hne).prodMk
      ((continuous_fst.comp continuous_snd).div (by fun_prop) hne)
  let V : Fin r → Set (ℝ × ℝ) := fun j => (vel3 (lam j)) '' (K j)
  have hV_comp : ∀ j, IsCompact (V j) := fun j => (hK_comp j).image (hvel_cont j)
  have hV_disj : ∀ i j, i ≠ j → Disjoint (V i) (V j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨k, ⟨hk1, hk2⟩, rfl⟩ ⟨l, ⟨hl1, hl2⟩, hkl⟩
    exact hsep_shell i j hij k hk1 l hl1 hk2 hl2 hkl.symm
  obtain ⟨ε, hε_pos, hε_sep⟩ := compact_disjoint_vel_sep V hV_comp hV_disj
  -- For each j, cover K j by finitely many small boxes inside O j with velocity oscillation ≤ ε
  have hCover : ∀ j : Fin r,
      ∃ (Mj : ℕ) (fhj : Fin Mj → X3 → ℂ) (cj dj loj hij : Fin Mj → X3),
        (∀ p, ContDiff ℝ (⊤ : ℕ∞) (fhj p)) ∧
        (∀ p, tsupport (fhj p) ⊆ openBox3 (cj p) (dj p)) ∧
        (∀ p, Set.Icc (cj p) (dj p) ⊆ O j) ∧
        (∀ p, ∀ k ∈ Set.Icc (cj p) (dj p),
          ((vel3 (lam j) k).1, (vel3 (lam j) k).2, (1 : ℝ)) ∈ Set.Icc (loj p) (hij p)) ∧
        (∀ p, ∃ v₀ ∈ V j, ∀ w ∈ Set.Icc (loj p) (hij p),
          ‖(w.1, w.2.1) - v₀‖ ≤ ε ∧ w.2.2 = 1) ∧
        (∀ k ∈ K j, (∑ p : Fin Mj, fhj p k) = g j k) ∧
        (∀ p, tsupport (fhj p) ⊆ tsupport (g j)) := by
    intro j
    have hpt : ∀ k₀ ∈ K j, ∃ r₀ : ℝ, 0 < r₀ ∧
        Set.Icc (k₀.1 - r₀, k₀.2.1 - r₀, k₀.2.2 - r₀)
          (k₀.1 + r₀, k₀.2.1 + r₀, k₀.2.2 + r₀) ⊆ O j ∧
        ∀ k ∈ Set.Icc (k₀.1 - r₀, k₀.2.1 - r₀, k₀.2.2 - r₀)
          (k₀.1 + r₀, k₀.2.1 + r₀, k₀.2.2 + r₀),
          ‖vel3 (lam j) k - vel3 (lam j) k₀‖ ≤ ε := by
      intro k₀ hk₀
      have hk₀_O : k₀ ∈ O j := hO_sub j hk₀.1
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp (hO_open j) k₀ hk₀_O
      have hcont_at := (hvel_cont j).continuousAt (x := k₀)
      obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.continuousAt_iff.mp hcont_at ε hε_pos
      let r₀ : ℝ := min (r₁ / 2) (r₂ / 2)
      refine ⟨r₀, lt_min (by linarith) (by linarith), ?_, ?_⟩
      · intro k hk
        refine hr₁_sub ?_
        rw [Metric.mem_ball, dist_eq_norm]
        have h1 : |k.1 - k₀.1| ≤ r₀ := abs_le.mpr ⟨by linarith [hk.1.1], by linarith [hk.2.1]⟩
        have h2 : |k.2.1 - k₀.2.1| ≤ r₀ :=
          abs_le.mpr ⟨by linarith [hk.1.2.1], by linarith [hk.2.2.1]⟩
        have h3 : |k.2.2 - k₀.2.2| ≤ r₀ :=
          abs_le.mpr ⟨by linarith [hk.1.2.2], by linarith [hk.2.2.2]⟩
        have hnorm : ‖k - k₀‖ ≤ r₀ := by
          rw [Prod.norm_def, Prod.norm_def]
          exact max_le (by simpa [Real.norm_eq_abs] using h1)
            (max_le (by simpa [Real.norm_eq_abs] using h2)
              (by simpa [Real.norm_eq_abs] using h3))
        have : r₀ < r₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        linarith
      · intro k hk
        have h1 : |k.1 - k₀.1| ≤ r₀ := abs_le.mpr ⟨by linarith [hk.1.1], by linarith [hk.2.1]⟩
        have h2 : |k.2.1 - k₀.2.1| ≤ r₀ :=
          abs_le.mpr ⟨by linarith [hk.1.2.1], by linarith [hk.2.2.1]⟩
        have h3 : |k.2.2 - k₀.2.2| ≤ r₀ :=
          abs_le.mpr ⟨by linarith [hk.1.2.2], by linarith [hk.2.2.2]⟩
        have hnorm : ‖k - k₀‖ ≤ r₀ := by
          rw [Prod.norm_def, Prod.norm_def]
          exact max_le (by simpa [Real.norm_eq_abs] using h1)
            (max_le (by simpa [Real.norm_eq_abs] using h2)
              (by simpa [Real.norm_eq_abs] using h3))
        have hlt : dist k k₀ < r₂ := by
          rw [dist_eq_norm]
          exact lt_of_le_of_lt hnorm (lt_of_le_of_lt (min_le_right _ _) (by linarith))
        have hdist := hr₂_sub hlt
        rw [dist_eq_norm] at hdist
        exact hdist.le
    -- Cover compact K j by finitely many half-radius open boxes
    let radOf : K j → ℝ := fun x => (hpt x.1 x.2).choose
    have hrad_pos : ∀ x : K j, 0 < radOf x := fun x => (hpt x.1 x.2).choose_spec.1
    let halfBox : K j → Set X3 := fun x =>
      openBox3 (x.1.1 - radOf x / 2, x.1.2.1 - radOf x / 2, x.1.2.2 - radOf x / 2)
        (x.1.1 + radOf x / 2, x.1.2.1 + radOf x / 2, x.1.2.2 + radOf x / 2)
    have hcov : K j ⊆ ⋃ x : K j, halfBox x := by
      intro k hk
      refine Set.mem_iUnion.mpr ⟨⟨k, hk⟩, ?_⟩
      have hr := hrad_pos ⟨k, hk⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    obtain ⟨tFin, htFin⟩ := (hK_comp j).elim_finite_subcover halfBox
      (fun x => isOpen_openBox3 _ _) hcov
    let eFin : Fin tFin.card ≃ {x : K j // x ∈ tFin} := (Finset.equivFin tFin).symm
    let pts : Fin tFin.card → K j := fun p => (eFin p).1
    let rads : Fin tFin.card → ℝ := fun p => radOf (pts p)
    have hbumps : ∀ p : Fin tFin.card, ∃ ψ : X3 → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ ∧
        (∀ k, 0 ≤ ψ k ∧ ψ k ≤ 1) ∧
        (∀ k ∈ halfBox (pts p), ψ k = 1) ∧
        tsupport ψ ⊆ openBox3
          ((pts p).1.1 - rads p, (pts p).1.2.1 - rads p, (pts p).1.2.2 - rads p)
          ((pts p).1.1 + rads p, (pts p).1.2.1 + rads p, (pts p).1.2.2 + rads p) :=
      fun p => exists_box_bump3 (pts p).1 (hrad_pos (pts p))
    choose ψ hψ_diff hψ_01 hψ_one hψ_supp using hbumps
    let χ : Fin tFin.card → X3 → ℝ := fun p k =>
      (∏ q ∈ Finset.univ.filter (fun q : Fin tFin.card => q.val < p.val), (1 - ψ q k)) * ψ p k
    let fhj : Fin tFin.card → X3 → ℂ := fun p k => ((χ p k : ℝ) : ℂ) * g j k
    let cj : Fin tFin.card → X3 := fun p =>
      ((pts p).1.1 - rads p, (pts p).1.2.1 - rads p, (pts p).1.2.2 - rads p)
    let dj : Fin tFin.card → X3 := fun p =>
      ((pts p).1.1 + rads p, (pts p).1.2.1 + rads p, (pts p).1.2.2 + rads p)
    let loj : Fin tFin.card → X3 := fun p =>
      ((vel3 (lam j) (pts p).1).1 - ε, (vel3 (lam j) (pts p).1).2 - ε, 1)
    let hij : Fin tFin.card → X3 := fun p =>
      ((vel3 (lam j) (pts p).1).1 + ε, (vel3 (lam j) (pts p).1).2 + ε, 1)
    refine ⟨tFin.card, fhj, cj, dj, loj, hij, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      have hprod_diff : ∀ s : Finset (Fin tFin.card),
          ContDiff ℝ (⊤ : ℕ∞) (fun k : X3 => ∏ q ∈ s, (1 - ψ q k)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using contDiff_const
        | @insert q s hqs ih =>
          have heq : (fun k : X3 => ∏ q' ∈ insert q s, (1 - ψ q' k)) =
              fun k : X3 => (1 - ψ q k) * ∏ q' ∈ s, (1 - ψ q' k) := by
            ext k; exact Finset.prod_insert hqs
          rw [heq]
          exact (contDiff_const.sub (hψ_diff q)).mul ih
      have hχ_diff : ContDiff ℝ (⊤ : ℕ∞) (χ p) := (hprod_diff _).mul (hψ_diff p)
      exact (Complex.ofRealCLM.contDiff.comp hχ_diff).mul (hg_diff j)
    · intro p
      have hsub1 : tsupport (fhj p) ⊆ tsupport (χ p) := by
        refine closure_mono fun k hk => ?_
        simp only [Function.mem_support, fhj] at hk ⊢
        intro h0
        exact hk (by simp [h0])
      have hsub2 : tsupport (χ p) ⊆ tsupport (ψ p) :=
        closure_mono (Function.support_mul_subset_right _ _)
      exact (hsub1.trans hsub2).trans (hψ_supp p)
    · intro p
      exact (hpt (pts p).1 (pts p).2).choose_spec.2.1
    · intro p k hk
      have hvel := (hpt (pts p).1 (pts p).2).choose_spec.2.2 k hk
      have h1 : |(vel3 (lam j) k).1 - (vel3 (lam j) (pts p).1).1| ≤ ε :=
        (show |(vel3 (lam j) k).1 - (vel3 (lam j) (pts p).1).1| ≤
          ‖vel3 (lam j) k - vel3 (lam j) (pts p).1‖ by
          simpa [Real.norm_eq_abs] using norm_fst_le (vel3 (lam j) k - vel3 (lam j) (pts p).1)).trans hvel
      have h2 : |(vel3 (lam j) k).2 - (vel3 (lam j) (pts p).1).2| ≤ ε :=
        (show |(vel3 (lam j) k).2 - (vel3 (lam j) (pts p).1).2| ≤
          ‖vel3 (lam j) k - vel3 (lam j) (pts p).1‖ by
          simpa [Real.norm_eq_abs] using norm_snd_le (vel3 (lam j) k - vel3 (lam j) (pts p).1)).trans hvel
      exact ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).1], le_rfl⟩,
        ⟨by linarith [(abs_le.mp h1).2], by linarith [(abs_le.mp h2).2], le_rfl⟩⟩
    · intro p
      refine ⟨vel3 (lam j) (pts p).1, ⟨(pts p).1, (pts p).2, rfl⟩, fun w hw => ?_⟩
      refine ⟨?_, le_antisymm hw.2.2.2 hw.1.2.2⟩
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · simpa [Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [hw.1.1], by linarith [hw.2.1]⟩
      · simpa [Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [hw.1.2.1], by linarith [hw.2.2.1]⟩
    · intro k hk
      have hmem : ∃ x ∈ tFin, k ∈ halfBox x := by
        have := htFin hk
        simpa only [Set.mem_iUnion, exists_prop] using this
      obtain ⟨x₀, hx₀_t, hk_hb⟩ := hmem
      let p₀ : Fin tFin.card := eFin.symm ⟨x₀, hx₀_t⟩
      have hpts_p₀ : pts p₀ = x₀ := by simp [pts, p₀]
      have hψ_p₀ : ψ p₀ k = 1 := hψ_one p₀ k (hpts_p₀.symm ▸ hk_hb)
      have hprod_zero : (∏ p : Fin tFin.card, (1 - ψ p k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ p₀) (by linarith)
      have hsum_one : (∑ p : Fin tFin.card, χ p k) = 1 := by
        dsimp only [χ]
        rw [telescopic_pou_sum ψ k, hprod_zero, sub_zero]
      dsimp only [fhj]
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum_one, Complex.ofReal_one, one_mul]
    · intro p
      exact closure_mono (Function.support_mul_subset_right _ _)
  choose M fh c d lo hi hfh_diff hfh_supp hcd_O hvel_box hvel_ball hsum_K hfh_sub_g using hCover
  refine ⟨M, fh, c, d, lo, hi, hfh_diff, hfh_supp, hcd_O, hvel_box,
    fun j k hk hm_eq => hsum_K j k ⟨hk, hm_eq⟩, hfh_sub_g, ?_⟩
  intro i j hij p q w hw w' hw'
  obtain ⟨v₁, hv₁, hw_ball⟩ := hvel_ball i p
  obtain ⟨v₂, hv₂, hw'_ball⟩ := hvel_ball j q
  obtain ⟨hd1, hw3⟩ := hw_ball w hw
  obtain ⟨hd2, hw'3⟩ := hw'_ball w' hw'
  have hsep_v := hε_sep i j hij v₁ hv₁ v₂ hv₂
  have htri : ‖v₁ - v₂‖ ≤ ‖(w.1, w.2.1) - v₁‖ + ‖(w.1, w.2.1) - (w'.1, w'.2.1)‖ +
      ‖(w'.1, w'.2.1) - v₂‖ := by
    have heq : v₁ - v₂ = -((w.1, w.2.1) - v₁) + ((w.1, w.2.1) - (w'.1, w'.2.1)) +
        ((w'.1, w'.2.1) - v₂) := by abel
    calc ‖v₁ - v₂‖
        ≤ ‖-((w.1, w.2.1) - v₁) + ((w.1, w.2.1) - (w'.1, w'.2.1))‖ + ‖(w'.1, w'.2.1) - v₂‖ := by
          rw [heq]; exact norm_add_le _ _
      _ ≤ ‖-((w.1, w.2.1) - v₁)‖ + ‖(w.1, w.2.1) - (w'.1, w'.2.1)‖ + ‖(w'.1, w'.2.1) - v₂‖ := by
          linarith [norm_add_le (-((w.1, w.2.1) - v₁)) ((w.1, w.2.1) - (w'.1, w'.2.1))]
      _ = ‖(w.1, w.2.1) - v₁‖ + ‖(w.1, w.2.1) - (w'.1, w'.2.1)‖ + ‖(w'.1, w'.2.1) - v₂‖ := by
          rw [norm_neg]
  have hnorm_pos : 0 < ‖(w.1, w.2.1) - (w'.1, w'.2.1)‖ := by linarith
  have hzero3 : (w - w').2.2 = 0 := by simp [hw3, hw'3]
  rw [hzero3, zero_pow two_ne_zero]
  have hsq_pos : 0 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : (w - w').1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w - w').2.1]) (sq_nonneg _))
    have h2 : (w - w').2.1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (w - w').1]) (sq_nonneg _))
    have h0 : (w.1, w.2.1) - (w'.1, w'.2.1) = 0 := by
      ext <;> dsimp only [Prod.fst_sub, Prod.snd_sub]
      · exact h1
      · exact h2
    rw [h0, norm_zero] at hnorm_pos
    exact lt_irrefl 0 hnorm_pos
  exact hsq_pos

/-! ### Part 4: Small Boosts (`s`-Interpolated Phases, Step 11A + Step 11D + MVT + Lemma S) -/

private lemma isCompact_Icc_X3 (c d : X3) : IsCompact (Set.Icc c d) := by
  have hEq : Set.Icc c d = Set.Icc c.1 d.1 ×ˢ (Set.Icc c.2.1 d.2.1 ×ˢ Set.Icc c.2.2 d.2.2) := by
    ext k; simp only [Set.mem_Icc, Set.mem_prod, Prod.le_def]; tauto
  rw [hEq]
  exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private lemma contDiff_hRel3 (lam : ℝ) (hlam : 0 < lam) :
    ContDiff ℝ (⊤ : ℕ∞) (hRel3 lam) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun k : X3 => lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) :=
    (contDiff_const.add (contDiff_fst.pow 2)).add ((contDiff_fst.comp contDiff_snd).pow 2)
  exact (contDiff_snd.comp contDiff_snd).sub (hg.sqrt fun k => by positivity)

private lemma fderiv_hRel3_apply (lam : ℝ) (hlam : 0 < lam) (k v : X3) :
    fderiv ℝ (hRel3 lam) k v =
      v.2.2 - (k.1 / Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)) * v.1 -
        (k.2.1 / Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)) * v.2.1 := by
  let p1 : X3 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let p2 : X3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let p3 : X3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hp1 : HasFDerivAt (fun p : X3 => p.1) p1 k := hasFDerivAt_fst
  have hp2 : HasFDerivAt (fun p : X3 => p.2.1) p2 k := hasFDerivAt_fst.comp k hasFDerivAt_snd
  have hp3 : HasFDerivAt (fun p : X3 => p.2.2) p3 k := hasFDerivAt_snd.comp k hasFDerivAt_snd
  have hsq1 : HasFDerivAt (fun p : X3 => p.1 ^ 2) ((2 * k.1) • p1) k := by
    simpa [pow_one, mul_assoc] using hp1.pow 2
  have hsq2 : HasFDerivAt (fun p : X3 => p.2.1 ^ 2) ((2 * k.2.1) • p2) k := by
    simpa [pow_one, mul_assoc] using hp2.pow 2
  have hg : HasFDerivAt (fun p : X3 => lam ^ 2 + p.1 ^ 2 + p.2.1 ^ 2)
      ((2 * k.1) • p1 + (2 * k.2.1) • p2) k := by
    have h1 := (hasFDerivAt_const (lam ^ 2) k).fun_add hsq1
    simpa using h1.fun_add hsq2
  have hgk_ne : lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2 ≠ 0 := by positivity
  have hω_pos : 0 < Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : HasFDerivAt
      (fun p : X3 => Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2.1 ^ 2))
      ((1 / (2 * Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2))) •
        ((2 * k.1) • p1 + (2 * k.2.1) • p2)) k :=
    (Real.hasDerivAt_sqrt hgk_ne).comp_hasFDerivAt k hg
  have hh : HasFDerivAt (hRel3 lam)
      (p3 - (1 / (2 * Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2))) •
        ((2 * k.1) • p1 + (2 * k.2.1) • p2)) k := hp3.fun_sub hsqrt
  rw [hh.fderiv]
  simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add,
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    p1, p2, p3, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  field_simp [hω_pos.ne']
  ring

private lemma fderiv_hRel3_comp_boost (isAxis2 : Bool) (lam : ℝ) (hlam : 0 < lam)
    (η : ℝ) (k v : X3) :
    fderiv ℝ (fun p : X3 => hRel3 lam (boostFn isAxis2 (-η) p)) k v =
      fderiv ℝ (hRel3 lam) (boostFn isAxis2 (-η) k) (boostFn isAxis2 (-η) v) := by
  have hd1 : DifferentiableAt ℝ (hRel3 lam) (boostFn isAxis2 (-η) k) :=
    ((contDiff_hRel3 lam hlam).differentiable (by simp)).differentiableAt
  have hd2 : HasFDerivAt (boostFn isAxis2 (-η)) (boostCLE isAxis2 (-η)).toContinuousLinearMap k :=
    (boostCLE isAxis2 (-η)).hasFDerivAt
  have hcomp := hd1.hasFDerivAt.comp k hd2
  exact congrArg (fun L => L v) hcomp.fderiv

private lemma boost_support_stays_in_openBox (isAxis2 : Bool) (K : Set X3) (c d : X3)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ openBox3 c d) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η : ℝ, |η| ≤ η₁ → ∀ k ∈ K, boostFn isAxis2 η k ∈ openBox3 c d := by
  have hcont : Continuous (fun p : ℝ × X3 => boostFn isAxis2 p.1 p.2) :=
    continuous_boostFn_uncurry isAxis2
  have hopen : IsOpen ((fun p : ℝ × X3 => boostFn isAxis2 p.1 p.2) ⁻¹' openBox3 c d) :=
    (isOpen_openBox3 c d).preimage hcont
  have hsub : ({(0 : ℝ)} ×ˢ K) ⊆ (fun p : ℝ × X3 => boostFn isAxis2 p.1 p.2) ⁻¹' openBox3 c d := by
    rintro ⟨η, k⟩ ⟨hη, hk⟩
    rw [Set.mem_singleton_iff] at hη
    subst hη
    simpa [boostFn_zero] using hK_sub hk
  obtain ⟨U, V, hU_open, hV_open, h0U, hKV, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hK_comp hopen hsub
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open 0 (h0U (Set.mem_singleton 0))
  refine ⟨r / 2, by linarith, fun η hη k hk => ?_⟩
  have hηU : η ∈ U := hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith)
  exact hUV_sub (Set.mk_mem_prod hηU (hKV hk))

private lemma boost_vel_diff_small (isAxis2 : Bool) (lam : ℝ) (hlam : 0 < lam)
    (c d : X3) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₂ : ℝ, 0 < η₂ ∧ ∀ η : ℝ, |η| ≤ η₂ → ∀ k ∈ Set.Icc c d,
      let v0 : X3 :=
        (-(fderiv ℝ (hRel3 lam) k (1, 0, 0)),
         -(fderiv ℝ (hRel3 lam) k (0, 1, 0)),
         fderiv ℝ (hRel3 lam) k (0, 0, 1))
      let vη : X3 :=
        (-(fderiv ℝ (fun p => hRel3 lam (boostFn isAxis2 (-η) p)) k (1, 0, 0)),
         -(fderiv ℝ (fun p => hRel3 lam (boostFn isAxis2 (-η) p)) k (0, 1, 0)),
         fderiv ℝ (fun p => hRel3 lam (boostFn isAxis2 (-η) p)) k (0, 0, 1))
      ‖vη - v0‖ ≤ δ := by
  let g_eval : X3 → ℝ × X3 → ℝ := fun e p =>
    let q := boostFn isAxis2 (-p.1) p.2
    let w := boostFn isAxis2 (-p.1) e
    w.2.2 - (q.1 / Real.sqrt (lam ^ 2 + q.1 ^ 2 + q.2.1 ^ 2)) * w.1 -
      (q.2.1 / Real.sqrt (lam ^ 2 + q.1 ^ 2 + q.2.1 ^ 2)) * w.2.1
  have hg_cont : ∀ e : X3, Continuous (g_eval e) := by
    intro e
    have hq : Continuous (fun p : ℝ × X3 => boostFn isAxis2 (-p.1) p.2) :=
      (continuous_boostFn_uncurry isAxis2).comp (continuous_fst.neg.prodMk continuous_snd)
    have hw : Continuous (fun p : ℝ × X3 => boostFn isAxis2 (-p.1) e) :=
      (continuous_boostFn_uncurry isAxis2).comp (continuous_fst.neg.prodMk continuous_const)
    have hω_ne : ∀ p : ℝ × X3,
        Real.sqrt (lam ^ 2 + (boostFn isAxis2 (-p.1) p.2).1 ^ 2 +
          (boostFn isAxis2 (-p.1) p.2).2.1 ^ 2) ≠ 0 := fun _ => by positivity
    have hω_cont : Continuous (fun p : ℝ × X3 =>
        Real.sqrt (lam ^ 2 + (boostFn isAxis2 (-p.1) p.2).1 ^ 2 +
          (boostFn isAxis2 (-p.1) p.2).2.1 ^ 2)) := by
      refine Real.continuous_sqrt.comp ?_
      exact (continuous_const.add ((continuous_fst.comp hq).pow 2)).add
        (((continuous_fst.comp continuous_snd).comp hq).pow 2)
    unfold g_eval
    exact (((continuous_snd.comp continuous_snd).comp hw).sub
      (((continuous_fst.comp hq).div hω_cont hω_ne).mul (continuous_fst.comp hw))).sub
      ((((continuous_fst.comp continuous_snd).comp hq).div hω_cont hω_ne).mul
        ((continuous_fst.comp continuous_snd).comp hw))
  let F : ℝ × X3 → X3 := fun p =>
    (-g_eval (1, 0, 0) p, -g_eval (0, 1, 0) p, g_eval (0, 0, 1) p)
  have hF_cont : Continuous F :=
    (hg_cont (1, 0, 0)).neg.prodMk ((hg_cont (0, 1, 0)).neg.prodMk (hg_cont (0, 0, 1)))
  have hdiff_cont : Continuous (fun p : ℝ × X3 => ‖F p - F (0, p.2)‖) :=
    (hF_cont.sub (hF_cont.comp (continuous_const.prodMk continuous_snd))).norm
  have hopen : IsOpen {p : ℝ × X3 | ‖F p - F (0, p.2)‖ < δ} :=
    isOpen_lt hdiff_cont continuous_const
  have hsub : ({(0 : ℝ)} ×ˢ Set.Icc c d) ⊆ {p : ℝ × X3 | ‖F p - F (0, p.2)‖ < δ} := by
    rintro ⟨η, k⟩ ⟨hη, _⟩
    rw [Set.mem_singleton_iff] at hη
    subst hη
    simp [hδ]
  obtain ⟨U, V, hU_open, _, h0U, hKV, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_Icc_X3 c d) hopen hsub
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open 0 (h0U (Set.mem_singleton 0))
  refine ⟨r / 2, by linarith, fun η hη k hk => ?_⟩
  have hηU : η ∈ U := hr_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)
  have hlt : ‖F (η, k) - F (0, k)‖ < δ := hUV_sub ⟨hηU, hKV hk⟩
  have hEqη : F (η, k) =
      (-(fderiv ℝ (fun p => hRel3 lam (boostFn isAxis2 (-η) p)) k (1, 0, 0)),
       -(fderiv ℝ (fun p => hRel3 lam (boostFn isAxis2 (-η) p)) k (0, 1, 0)),
       fderiv ℝ (fun p => hRel3 lam (boostFn isAxis2 (-η) p)) k (0, 0, 1)) := by
    simp only [F, g_eval, fderiv_hRel3_comp_boost isAxis2 lam hlam, fderiv_hRel3_apply lam hlam]
  have hEq0 : F (0, k) =
      (-(fderiv ℝ (hRel3 lam) k (1, 0, 0)),
       -(fderiv ℝ (hRel3 lam) k (0, 1, 0)),
       fderiv ℝ (hRel3 lam) k (0, 0, 1)) := by
    simp only [F, g_eval, neg_zero, boostFn_zero, fderiv_hRel3_apply lam hlam]
  dsimp only
  rw [← hEqη, ← hEq0]
  exact hlt.le

private lemma spacelike_enlargement_all_pairs {r : ℕ} (lo hi : Fin r → X3)
    (hsep : ∀ i j : Fin r, i ≠ j →
      ∀ w ∈ Set.Icc (lo i) (hi i), ∀ w' ∈ Set.Icc (lo j) (hi j),
        (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j : Fin r, i ≠ j →
      ∀ w ∈ Set.Icc ((lo i).1 - δ, (lo i).2.1 - δ, (lo i).2.2 - δ)
          ((hi i).1 + δ, (hi i).2.1 + δ, (hi i).2.2 + δ),
      ∀ w' ∈ Set.Icc ((lo j).1 - δ, (lo j).2.1 - δ, (lo j).2.2 - δ)
          ((hi j).1 + δ, (hi j).2.1 + δ, (hi j).2.2 + δ),
        (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2 := by
  have hpair : ∀ i j : Fin r, i ≠ j →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ w ∈ Set.Icc ((lo i).1 - δ, (lo i).2.1 - δ, (lo i).2.2 - δ)
            ((hi i).1 + δ, (hi i).2.1 + δ, (hi i).2.2 + δ),
        ∀ w' ∈ Set.Icc ((lo j).1 - δ, (lo j).2.1 - δ, (lo j).2.2 - δ)
            ((hi j).1 + δ, (hi j).2.1 + δ, (hi j).2.2 + δ),
          (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2 := by
    intro i j hij
    obtain ⟨δ, hδ_pos, hspec⟩ :=
      sec5_step11C_velocity_boxes_spacelike_for_large_times_proof (lo i) (hi i) (lo j) (hi j)
        (hsep i j hij)
    obtain ⟨T0, hT0⟩ := hspec 0
    let t : ℝ := max T0 1
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_max_right _ _)
    have ht_ge : T0 ≤ |t| := by rw [abs_of_pos ht_pos]; exact le_max_left _ _
    refine ⟨δ, hδ_pos, fun w hw w' hw' => ?_⟩
    have hSl := hT0 t ht_ge w hw w' hw' 0 (by simp)
    dsimp only at hSl
    rw [add_zero, ← smul_sub] at hSl
    have ht2 : 0 < t ^ 2 := by positivity
    have hrew : (t • (w - w')).2.2 ^ 2 = t ^ 2 * (w - w').2.2 ^ 2 := mul_pow _ _ _
    have hrew1 : (t • (w - w')).1 ^ 2 = t ^ 2 * (w - w').1 ^ 2 := mul_pow _ _ _
    have hrew2 : (t • (w - w')).2.1 ^ 2 = t ^ 2 * (w - w').2.1 ^ 2 := mul_pow _ _ _
    rw [hrew, hrew1, hrew2, ← mul_add] at hSl
    exact (mul_lt_mul_iff_right₀ ht2).mp hSl
  let δ_of : Fin r × Fin r → ℝ := fun p => if h : p.1 ≠ p.2 then (hpair p.1 p.2 h).choose else 1
  have hδ_pos : ∀ p, 0 < δ_of p := fun p => by
    dsimp only [δ_of]; split_ifs with h
    · exact (hpair p.1 p.2 h).choose_spec.1
    · exact one_pos
  cases r with
  | zero => exact ⟨1, one_pos, fun i => i.elim0⟩
  | succ m =>
    obtain ⟨p₀, _, hp₀⟩ :=
      Finset.exists_min_image Finset.univ δ_of ⟨(0, 0), Finset.mem_univ _⟩
    refine ⟨δ_of p₀, hδ_pos p₀, fun i j hij w hw w' hw' => ?_⟩
    have hle : δ_of p₀ ≤ δ_of (i, j) := hp₀ (i, j) (Finset.mem_univ _)
    have hle' : δ_of p₀ ≤ (hpair i j hij).choose := by simpa [δ_of, hij] using hle
    have hw1 : w ∈ Set.Icc
        ((lo i).1 - (hpair i j hij).choose, (lo i).2.1 - (hpair i j hij).choose,
          (lo i).2.2 - (hpair i j hij).choose)
        ((hi i).1 + (hpair i j hij).choose, (hi i).2.1 + (hpair i j hij).choose,
          (hi i).2.2 + (hpair i j hij).choose) :=
      ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2.1], by linarith [hw.1.2.2]⟩,
       ⟨by linarith [hw.2.1], by linarith [hw.2.2.1], by linarith [hw.2.2.2]⟩⟩
    have hw'1 : w' ∈ Set.Icc
        ((lo j).1 - (hpair i j hij).choose, (lo j).2.1 - (hpair i j hij).choose,
          (lo j).2.2 - (hpair i j hij).choose)
        ((hi j).1 + (hpair i j hij).choose, (hi j).2.1 + (hpair i j hij).choose,
          (hi j).2.2 + (hpair i j hij).choose) :=
      ⟨⟨by linarith [hw'.1.1], by linarith [hw'.1.2.1], by linarith [hw'.1.2.2]⟩,
       ⟨by linarith [hw'.2.1], by linarith [hw'.2.2.1], by linarith [hw'.2.2.2]⟩⟩
    exact (hpair i j hij).choose_spec.2 w hw1 w' hw'1

private lemma boost_intertwine_T_L
    (isAxis2 : Bool)
    (T : X3 → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (L_b : ℝ → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hL_b : ∀ η f x, L_b η f x = f (boostFn isAxis2 (-η) x))
    (η : ℝ) (a : X3) (f : SchwartzMap X3 ℂ) :
    L_b η (T a f) = T (boostFn isAxis2 η a) (L_b η f) := by
  ext z
  rw [hL_b, hT, hT, hL_b]
  congr 1
  have hlin := (boostLinearEquiv isAxis2 (-η)).map_sub z (boostFn isAxis2 η a)
  change boostFn isAxis2 (-η) (z - boostFn isAxis2 η a) =
    boostFn isAxis2 (-η) z - boostFn isAxis2 (-η) (boostFn isAxis2 η a) at hlin
  rw [boostFn_cancel_neg] at hlin
  exact hlin.symm

private lemma single_letter_boost_cov
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (isAxis2 : Bool)
    (Φ : List (SchwartzMap X3 ℂ) → H)
    (T : X3 → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (hlin : ∀ (P Q : List (SchwartzMap X3 ℂ)) (a b : ℂ) (f g : SchwartzMap X3 ℂ),
      Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap X3 ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (B : ℝ → (H →L[ℂ] H))
    (L_b : ℝ → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hL_b : ∀ η f x, L_b η f x = f (boostFn isAxis2 (-η) x))
    (hB_Φ : ∀ η L, B η (Φ L) = Φ (L.map (L_b η)))
    (U0 : List (SchwartzMap X3 ℂ)) (fh0 : X3 → ℂ)
    (hfh0 : ContDiff ℝ (⊤ : ℕ∞) fh0) (hfh0_cs : HasCompactSupport fh0) (η : ℝ) :
    B η (∫ x : X3,
      (∫ k : X3, fh0 k * ph3 (-(mink3 k x)) ∂volume) • Φ (U0.map (T x)) ∂volume) =
    ∫ y : X3,
      (∫ k : X3, fh0 (boostFn isAxis2 (-η) k) * ph3 (-(mink3 k y)) ∂volume) •
        Φ ((U0.map (L_b η)).map (T y)) ∂volume := by
  obtain ⟨S, _, _, hS_eq, _⟩ := exists_schwartz_packet3 fh0 hfh0 hfh0_cs
  have h11B := sec5_step11B_translated_strings_continuous_polynomial_growth_proof
    Φ T hT hlin hbound 1 (fun _ : Fin 1 => U0)
  have hΨ_cont : Continuous (fun x : X3 => Φ (U0.map (T x))) := by
    have hEq : (fun x : X3 => Φ (U0.map (T x))) =
        (fun y : Fin 1 → X3 => Φ (List.ofFn (fun j : Fin 1 => U0.map (T (y j)))).flatten) ∘
        (fun x : X3 => fun _ : Fin 1 => x) := by
      ext x; simp [List.ofFn_succ]
    rw [hEq]
    exact h11B.1.comp (continuous_pi fun _ => continuous_id)
  have hΨ_grow : ∃ (C : ℝ) (M : ℕ), ∀ x : X3, ‖Φ (U0.map (T x))‖ ≤ C * (1 + ‖x‖) ^ M := by
    obtain ⟨C, M, hCM⟩ := h11B.2
    refine ⟨C, M, fun x => ?_⟩
    have hn : ‖(fun _ : Fin 1 => x)‖ = ‖x‖ := by
      apply le_antisymm
      · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun _ => le_rfl
      · simp
    simpa [List.ofFn_succ, hn] using hCM (fun _ : Fin 1 => x)
  have hInt : Integrable
      (fun x : X3 => (∫ k : X3, fh0 k * ph3 (-(mink3 k x)) ∂volume) • Φ (U0.map (T x)))
      volume := by
    refine (integrable_schwartz_smul3 S _ hΨ_cont hΨ_grow).congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [hS_eq x]
  rw [← (B η).integral_comp_comm hInt]
  have hmp_x := measurePreserving_boost isAxis2 η
  conv_rhs => rw [← hmp_x.integral_comp (boostCLE isAxis2 η).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change B η ((∫ k : X3, fh0 k * ph3 (-(mink3 k x)) ∂volume) • Φ (U0.map (T x))) =
    (∫ k : X3, fh0 (boostFn isAxis2 (-η) k) * ph3 (-(mink3 k (boostFn isAxis2 η x))) ∂volume) •
      Φ ((U0.map (L_b η)).map (T (boostFn isAxis2 η x)))
  rw [map_smul, hB_Φ η (U0.map (T x)), List.map_map, List.map_map]
  have hmap_eq : L_b η ∘ T x = T (boostFn isAxis2 η x) ∘ L_b η :=
    funext fun f => boost_intertwine_T_L isAxis2 T hT L_b hL_b η x f
  rw [hmap_eq]
  congr 1
  have hmp_k := measurePreserving_boost isAxis2 η
  conv_rhs => rw [← hmp_k.integral_comp (boostCLE isAxis2 η).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change fh0 k * ph3 (-(mink3 k x)) =
    fh0 (boostFn isAxis2 (-η) (boostFn isAxis2 η k)) *
      ph3 (-(mink3 (boostFn isAxis2 η k) (boostFn isAxis2 η x)))
  rw [boostFn_cancel_neg, mink3_boost_both]

private lemma string_boost_change_var
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (isAxis2 : Bool)
    (Φ : List (SchwartzMap X3 ℂ) → H)
    (T : X3 → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (B : ℝ → (H →L[ℂ] H))
    (L_b : ℝ → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hL_b : ∀ η f x, L_b η f x = f (boostFn isAxis2 (-η) x))
    (hB_Φ : ∀ η L, B η (Φ L) = Φ (L.map (L_b η)))
    (r : ℕ) (U_l : Fin r → List (SchwartzMap X3 ℂ)) (lam_l : Fin r → ℝ)
    (fh_l : Fin r → X3 → ℂ) (t η : ℝ)
    (hInt : Integrable
      (fun x : Fin r → X3 =>
        (∏ j : Fin r, ∫ k : X3,
          fh_l j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
          Φ (List.ofFn (fun j : Fin r => (U_l j).map (T (x j)))).flatten) volume) :
    B η (∫ x : Fin r → X3,
      (∏ j : Fin r, ∫ k : X3,
        fh_l j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
        Φ (List.ofFn (fun j : Fin r => (U_l j).map (T (x j)))).flatten ∂volume) =
    ∫ y : Fin r → X3,
      (∏ j : Fin r, ∫ k : X3,
        fh_l j (boostFn isAxis2 (-η) k) *
          ph3 (t * hRel3 (lam_l j) (boostFn isAxis2 (-η) k) - mink3 k (y j)) ∂volume) •
        Φ (List.ofFn (fun j : Fin r => ((U_l j).map (L_b η)).map (T (y j)))).flatten ∂volume := by
  rw [← (B η).integral_comp_comm hInt]
  let ePi : (Fin r → X3) ≃ᵐ (Fin r → X3) :=
    MeasurableEquiv.piCongrRight (fun _ : Fin r => (boostCLE isAxis2 η).toHomeomorph.toMeasurableEquiv)
  have hmp_pi : MeasurePreserving ePi (volume : Measure (Fin r → X3)) volume :=
    measurePreserving_boost_pi isAxis2 η r
  conv_rhs => rw [← hmp_pi.integral_comp ePi.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply, ePi]
  rw [map_smul, hB_Φ η _]
  have hflat :
      (List.ofFn (fun j : Fin r => (U_l j).map (T (x j)))).flatten.map (L_b η) =
        (List.ofFn (fun j : Fin r => ((U_l j).map (L_b η)).map (T (boostFn isAxis2 η (x j))))).flatten := by
    rw [List.map_flatten, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun j => ?_)
    simp only [Function.comp_apply, List.map_map]
    refine List.map_congr_left fun f _ => ?_
    exact boost_intertwine_T_L isAxis2 T hT L_b hL_b η (x j) f
  change (∏ j : Fin r, ∫ k : X3, fh_l j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
      Φ ((List.ofFn (fun j : Fin r => (U_l j).map (T (x j)))).flatten.map (L_b η)) =
    (∏ j : Fin r, ∫ k : X3, fh_l j (boostFn isAxis2 (-η) k) *
        ph3 (t * hRel3 (lam_l j) (boostFn isAxis2 (-η) k) - mink3 k (boostFn isAxis2 η (x j))) ∂volume) •
      Φ (List.ofFn (fun j : Fin r => ((U_l j).map (L_b η)).map (T (boostFn isAxis2 η (x j))))).flatten
  rw [hflat]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hmp_k := measurePreserving_boost isAxis2 η
  conv_rhs => rw [← hmp_k.integral_comp (boostCLE isAxis2 η).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change fh_l j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) =
    fh_l j (boostFn isAxis2 (-η) (boostFn isAxis2 η k)) *
      ph3 (t * hRel3 (lam_l j) (boostFn isAxis2 (-η) (boostFn isAxis2 η k)) -
        mink3 (boostFn isAxis2 η k) (boostFn isAxis2 η (x j)))
  rw [boostFn_cancel_neg, mink3_boost_both]

private lemma prod_hasDerivAt {ι : Type*} [DecidableEq ι] (s : Finset ι) (f f' : ι → ℝ → ℂ) (x₀ : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i x₀) x₀) :
    HasDerivAt (fun x => ∏ i ∈ s, f i x)
      (∑ m ∈ s, f' m x₀ * ∏ i ∈ s.erase m, f i x₀) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x₀ (1 : ℂ)
  | @insert a s has ih =>
    have ha : HasDerivAt (f a) (f' a x₀) x₀ := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, HasDerivAt (f i) (f' i x₀) x₀ := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    have hprod_eq : (fun x => ∏ i ∈ insert a s, f i x) =
        fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert has
    rw [hprod_eq]
    have hder := ha.mul (ih hs)
    convert hder using 1
    rw [Finset.sum_insert has, Finset.erase_insert has]
    have hrest :
        (∑ m ∈ s, f' m x₀ * ∏ i ∈ (insert a s).erase m, f i x₀) =
          f a x₀ * ∑ m ∈ s, f' m x₀ * ∏ i ∈ s.erase m, f i x₀ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hne : a ≠ m := fun h => has (h ▸ hm)
      have her : (insert a s).erase m = insert a (s.erase m) := Finset.erase_insert_of_ne hne
      rw [her, Finset.prod_insert (fun h => has (Finset.mem_of_mem_erase h))]
      ring
    rw [hrest]

/-- **Swap chain for `s`-uniform amplitude families:** if slot `m` carries a shell-vanishing
amplitude `amp s m t y` (so the inner integral with any prefix list vanishes), and the `n + 1`
velocity boxes are pairwise spacelike separated, then the full `(n + 1)`-fold string integral
is `O((1 + |t|)^{-2})` uniformly in `s`. -/
private lemma swap_chain_shell_kill
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : List (SchwartzMap X3 ℂ) → H)
    (T : X3 → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (hlin : ∀ (P Q : List (SchwartzMap X3 ℂ)) (a b : ℂ) (f g : SchwartzMap X3 ℂ),
      Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap X3 ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hloc : ∀ (P Q : List (SchwartzMap X3 ℂ)) (f g : SchwartzMap X3 ℂ),
      (∀ x ∈ tsupport (f : X3 → ℂ), ∀ y ∈ tsupport (g : X3 → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
      Φ (P ++ f :: g :: Q) = Φ (P ++ g :: f :: Q))
    {S : Type} {n : ℕ}
    (U_blk : Fin (n + 1) → List (SchwartzMap X3 ℂ))
    (hU_blk : ∀ j, ∀ f ∈ U_blk j, HasCompactSupport (f : X3 → ℂ))
    (amp : S → Fin (n + 1) → ℝ → X3 → ℂ)
    (lo hi : Fin (n + 1) → X3)
    (hcont : ∀ s j t, Continuous (amp s j t))
    (hgrow : ∃ (C : ℝ) (a : ℕ), ∀ s j t x, ‖amp s j t x‖ ≤ C * (1 + |t|) ^ a)
    (hdecay : ∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ s j t x,
      (¬ ∃ w ∈ Set.Icc ((lo j).1 - δ, (lo j).2.1 - δ, (lo j).2.2 - δ)
          ((hi j).1 + δ, (hi j).2.1 + δ, (hi j).2.2 + δ), x = t • w) →
      ‖amp s j t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N)
    (hsep : ∀ i j : Fin (n + 1), i ≠ j →
      ∀ w ∈ Set.Icc (lo i) (hi i), ∀ w' ∈ Set.Icc (lo j) (hi j),
        (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2)
    (m_idx : Fin (n + 1))
    (hkill : ∀ (s : S) (t : ℝ) (L : List (SchwartzMap X3 ℂ)),
      (∫ y : X3, amp s m_idx t y • Φ (L ++ (U_blk m_idx).map (T y)) ∂volume) = 0) :
    ∃ C : ℝ, ∀ (s : S) (t : ℝ),
      ‖∫ x : Fin (n + 1) → X3,
        (∏ j : Fin (n + 1), amp s j t (x j)) •
          Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk j).map (T (x j)))).flatten ∂volume‖ ≤
        C / (1 + |t|) ^ 2 := by
  -- Induction on the distance d = n - (π.symm m_idx).val to the rightmost slot
  have hInd : ∀ (d : ℕ) (π : Equiv.Perm (Fin (n + 1))),
      (π.symm m_idx).val + d = n →
      ∃ C : ℝ, ∀ (s : S) (t : ℝ),
        ‖∫ x : Fin (n + 1) → X3,
          (∏ j : Fin (n + 1), amp s (π j) t (x j)) •
            Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π j)).map (T (x j)))).flatten ∂volume‖ ≤
          C / (1 + |t|) ^ 2 := by
    intro d
    induction d with
    | zero =>
      intro π hπ
      have hlast : π (Fin.last n) = m_idx := by
        have hpos : π.symm m_idx = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        calc π (Fin.last n) = π (π.symm m_idx) := by rw [hpos]
          _ = m_idx := π.apply_symm_apply m_idx
      refine ⟨0, fun s t => ?_⟩
      -- Show the integral vanishes via Fubini splitting off the last coordinate Fin.last n
      have hInt_all : Integrable
          (fun x : Fin (n + 1) → X3 =>
            (∏ j : Fin (n + 1), amp s (π j) t (x j)) •
              Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π j)).map (T (x j)))).flatten) volume := by
        by_cases hn : n = 0
        · subst hn
          have h11B := sec5_step11B_translated_strings_continuous_polynomial_growth_proof
            Φ T hT hlin hbound 1 (fun j => U_blk (π j))
          have hcont_f : Continuous (fun x : Fin 1 → X3 =>
              (∏ j : Fin 1, amp s (π j) t (x j)) •
                Φ (List.ofFn (fun j : Fin 1 => (U_blk (π j)).map (T (x j)))).flatten) :=
            (continuous_finsetProd _ fun j _ => (hcont s (π j) t).comp (continuous_apply j)).smul
              h11B.1
          -- Use 1D integrability via hdecay on Fin 1 → X3
          obtain ⟨C_B0, M_B, hCB⟩ := h11B.2
          obtain ⟨Cg0, a, hCg0⟩ := hgrow
          obtain ⟨Cd0, hCd0⟩ := hdecay 1 (M_B + 6) one_pos
          let C_B := max C_B0 0
          let Cg := max Cg0 0
          let Cd := max Cd0 0
          let lo0 := lo (π 0)
          let hi0 := hi (π 0)
          let R0 : ℝ := max 1 (max ‖(lo0.1 - 1, lo0.2.1 - 1, lo0.2.2 - 1)‖
            ‖(hi0.1 + 1, hi0.2.1 + 1, hi0.2.2 + 1)‖)
          let B0 : ℝ := R0 * (1 + |t|)
          let Q0 : Set X3 := Set.Icc (-B0) B0 ×ˢ (Set.Icc (-B0) B0 ×ˢ Set.Icc (-B0) B0)
          let env0 : X3 → ℝ := fun z =>
            Q0.indicator (fun _ => Cg * (1 + |t|) ^ a * (1 + B0) ^ M_B) z +
              Cd * ((1 + z.1 ^ 2)⁻¹ * ((1 + z.2.1 ^ 2)⁻¹ * (1 + z.2.2 ^ 2)⁻¹))
          have henv0_int : Integrable env0 volume := by
            have hQ_meas : MeasurableSet Q0 :=
              measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
            have hQ_vol : volume Q0 ≠ ⊤ := by
              rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
                Measure.prod_prod, Real.volume_Icc]
              exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
            exact ((integrableOn_const hQ_vol).integrable_indicator hQ_meas).add
              ((integrable_inv_one_add_sq.mul_prod
                (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq)).const_mul Cd)
          have hdom : Integrable (fun x : Fin 1 → X3 => C_B * ∏ j : Fin 1, env0 (x j)) volume :=
            (Integrable.fintype_prod (fun _ : Fin 1 => henv0_int)).const_mul C_B
          refine hdom.mono' hcont_f.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
          rw [norm_smul, Fin.prod_univ_one, Fin.prod_univ_one]
          have hnx : ‖x‖ = ‖x 0‖ := by
            apply le_antisymm
            · exact (pi_norm_le_iff_of_nonneg (norm_nonneg (x 0))).2 fun j => by
                fin_cases j; exact le_rfl
            · exact norm_le_pi_norm x 0
          have hvec : ‖Φ (List.ofFn (fun j : Fin 1 => (U_blk (π j)).map (T (x j)))).flatten‖ ≤
              C_B * (1 + ‖x 0‖) ^ M_B := by
            rw [← hnx]
            exact (hCB x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          have hamp_env : ‖amp s (π 0) t (x 0)‖ * (1 + ‖x 0‖) ^ M_B ≤ env0 (x 0) := by
            by_cases hx : ∃ w ∈ Set.Icc (lo0.1 - 1, lo0.2.1 - 1, lo0.2.2 - 1)
                (hi0.1 + 1, hi0.2.1 + 1, hi0.2.2 + 1), x 0 = t • w
            · obtain ⟨w, hw, hxw⟩ := hx
              have hwR : ‖w‖ ≤ R0 := by
                let lb : X3 := (lo0.1 - 1, lo0.2.1 - 1, lo0.2.2 - 1)
                let hb : X3 := (hi0.1 + 1, hi0.2.1 + 1, hi0.2.2 + 1)
                have h1 : |w.1| ≤ max ‖lb‖ ‖hb‖ := by
                  have hlo := abs_le.mp (show |lb.1| ≤ ‖lb‖ by simpa [Real.norm_eq_abs] using norm_fst_le lb)
                  have hhi := abs_le.mp (show |hb.1| ≤ ‖hb‖ by simpa [Real.norm_eq_abs] using norm_fst_le hb)
                  exact abs_le.mpr ⟨by linarith [hw.1.1, le_max_left ‖lb‖ ‖hb‖],
                    by linarith [hw.2.1, le_max_right ‖lb‖ ‖hb‖]⟩
                have h2 : |w.2.1| ≤ max ‖lb‖ ‖hb‖ := by
                  have hlo := abs_le.mp (show |lb.2.1| ≤ ‖lb‖ by
                    simpa [Real.norm_eq_abs] using (norm_fst_le lb.2).trans (norm_snd_le lb))
                  have hhi := abs_le.mp (show |hb.2.1| ≤ ‖hb‖ by
                    simpa [Real.norm_eq_abs] using (norm_fst_le hb.2).trans (norm_snd_le hb))
                  exact abs_le.mpr ⟨by linarith [hw.1.2.1, le_max_left ‖lb‖ ‖hb‖],
                    by linarith [hw.2.2.1, le_max_right ‖lb‖ ‖hb‖]⟩
                have h3 : |w.2.2| ≤ max ‖lb‖ ‖hb‖ := by
                  have hlo := abs_le.mp (show |lb.2.2| ≤ ‖lb‖ by
                    simpa [Real.norm_eq_abs] using (norm_snd_le lb.2).trans (norm_snd_le lb))
                  have hhi := abs_le.mp (show |hb.2.2| ≤ ‖hb‖ by
                    simpa [Real.norm_eq_abs] using (norm_snd_le hb.2).trans (norm_snd_le hb))
                  exact abs_le.mpr ⟨by linarith [hw.1.2.2, le_max_left ‖lb‖ ‖hb‖],
                    by linarith [hw.2.2.2, le_max_right ‖lb‖ ‖hb‖]⟩
                have hwn : ‖w‖ ≤ max ‖lb‖ ‖hb‖ := by
                  rw [Prod.norm_def, Prod.norm_def]
                  exact max_le (by simpa [Real.norm_eq_abs] using h1)
                    (max_le (by simpa [Real.norm_eq_abs] using h2)
                      (by simpa [Real.norm_eq_abs] using h3))
                exact hwn.trans (le_max_right _ _)
              have hnx0 : ‖x 0‖ ≤ B0 := by
                rw [hxw, norm_smul, Real.norm_eq_abs]
                have hR1 : 0 ≤ R0 := le_trans zero_le_one (le_max_left _ _)
                calc |t| * ‖w‖ ≤ |t| * R0 := mul_le_mul_of_nonneg_left hwR (abs_nonneg t)
                  _ ≤ (1 + |t|) * R0 := mul_le_mul_of_nonneg_right (by linarith) hR1
                  _ = B0 := by ring
              have hmemQ : x 0 ∈ Q0 := by
                have h1 : |(x 0).1| ≤ B0 := (show |(x 0).1| ≤ ‖x 0‖ by simpa [Real.norm_eq_abs] using norm_fst_le (x 0)).trans hnx0
                have h2 : |(x 0).2.1| ≤ B0 := (show |(x 0).2.1| ≤ ‖x 0‖ by simpa [Real.norm_eq_abs] using (norm_fst_le (x 0).2).trans (norm_snd_le (x 0))).trans hnx0
                have h3 : |(x 0).2.2| ≤ B0 := (show |(x 0).2.2| ≤ ‖x 0‖ by simpa [Real.norm_eq_abs] using (norm_snd_le (x 0).2).trans (norm_snd_le (x 0))).trans hnx0
                exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩
              dsimp only [env0]
              rw [Set.indicator_of_mem hmemQ]
              have hamp : ‖amp s (π 0) t (x 0)‖ ≤ Cg * (1 + |t|) ^ a :=
                (hCg0 s (π 0) t (x 0)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
              have hpow : (1 + ‖x 0‖) ^ M_B ≤ (1 + B0) ^ M_B :=
                pow_le_pow_left₀ (by positivity) (by linarith) M_B
              have h1 := mul_le_mul hamp hpow (by positivity) (by positivity)
              have h2 : 0 ≤ Cd * ((1 + (x 0).1 ^ 2)⁻¹ * ((1 + (x 0).2.1 ^ 2)⁻¹ * (1 + (x 0).2.2 ^ 2)⁻¹)) := by
                positivity
              linarith
            · have hdec : ‖amp s (π 0) t (x 0)‖ ≤ Cd / (1 + |t| + ‖x 0‖) ^ (M_B + 6) :=
                (hCd0 s (π 0) t (x 0) hx).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
              have hz1 : 1 + (x 0).1 ^ 2 ≤ (1 + ‖x 0‖) ^ 2 := by
                have h : |(x 0).1| ≤ ‖x 0‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (x 0)
                have hsq : (x 0).1 ^ 2 ≤ ‖x 0‖ ^ 2 := by rw [← sq_abs (x 0).1]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
                nlinarith [norm_nonneg (x 0)]
              have hz2 : 1 + (x 0).2.1 ^ 2 ≤ (1 + ‖x 0‖) ^ 2 := by
                have h : |(x 0).2.1| ≤ ‖x 0‖ := by simpa [Real.norm_eq_abs] using (norm_fst_le (x 0).2).trans (norm_snd_le (x 0))
                have hsq : (x 0).2.1 ^ 2 ≤ ‖x 0‖ ^ 2 := by rw [← sq_abs (x 0).2.1]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
                nlinarith [norm_nonneg (x 0)]
              have hz3 : 1 + (x 0).2.2 ^ 2 ≤ (1 + ‖x 0‖) ^ 2 := by
                have h : |(x 0).2.2| ≤ ‖x 0‖ := by simpa [Real.norm_eq_abs] using (norm_snd_le (x 0).2).trans (norm_snd_le (x 0))
                have hsq : (x 0).2.2 ^ 2 ≤ ‖x 0‖ ^ 2 := by rw [← sq_abs (x 0).2.2]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
                nlinarith [norm_nonneg (x 0)]
              have h6 : (1 + (x 0).1 ^ 2) * ((1 + (x 0).2.1 ^ 2) * (1 + (x 0).2.2 ^ 2)) ≤ (1 + |t| + ‖x 0‖) ^ 6 := by
                have h23 := mul_le_mul hz2 hz3 (by positivity) (by positivity)
                have h123 := mul_le_mul hz1 h23 (by positivity) (by positivity)
                have h6' : (1 + (x 0).1 ^ 2) * ((1 + (x 0).2.1 ^ 2) * (1 + (x 0).2.2 ^ 2)) ≤ (1 + ‖x 0‖) ^ 6 := by
                  linarith [show (1 + ‖x 0‖) ^ 2 * ((1 + ‖x 0‖) ^ 2 * (1 + ‖x 0‖) ^ 2) = (1 + ‖x 0‖) ^ 6 by ring]
                exact h6'.trans (pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg t]) 6)
              have hinv : (1 + ‖x 0‖) ^ M_B / (1 + |t| + ‖x 0‖) ^ (M_B + 6) ≤
                  (1 + (x 0).1 ^ 2)⁻¹ * ((1 + (x 0).2.1 ^ 2)⁻¹ * (1 + (x 0).2.2 ^ 2)⁻¹) := by
                have hrew : (1 + (x 0).1 ^ 2)⁻¹ * ((1 + (x 0).2.1 ^ 2)⁻¹ * (1 + (x 0).2.2 ^ 2)⁻¹) =
                    1 / ((1 + (x 0).1 ^ 2) * ((1 + (x 0).2.1 ^ 2) * (1 + (x 0).2.2 ^ 2))) := by field_simp
                rw [hrew, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
                exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg t]) M_B)
                  h6 (by positivity) (by positivity)
              have hind_nn : 0 ≤ Q0.indicator (fun _ => Cg * (1 + |t|) ^ a * (1 + B0) ^ M_B) (x 0) :=
                Set.indicator_nonneg (fun _ _ => by positivity) _
              have hmul : ‖amp s (π 0) t (x 0)‖ * (1 + ‖x 0‖) ^ M_B ≤
                  Cd * ((1 + (x 0).1 ^ 2)⁻¹ * ((1 + (x 0).2.1 ^ 2)⁻¹ * (1 + (x 0).2.2 ^ 2)⁻¹)) := by
                calc ‖amp s (π 0) t (x 0)‖ * (1 + ‖x 0‖) ^ M_B
                    ≤ (Cd / (1 + |t| + ‖x 0‖) ^ (M_B + 6)) * (1 + ‖x 0‖) ^ M_B :=
                      mul_le_mul_of_nonneg_right hdec (by positivity)
                  _ = Cd * ((1 + ‖x 0‖) ^ M_B / (1 + |t| + ‖x 0‖) ^ (M_B + 6)) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left hinv (le_max_right _ _)
              dsimp only [env0]
              linarith
          calc ‖amp s (π 0) t (x 0)‖ *
                ‖Φ (List.ofFn (fun j : Fin 1 => (U_blk (π j)).map (T (x j)))).flatten‖
              ≤ ‖amp s (π 0) t (x 0)‖ * (C_B * (1 + ‖x 0‖) ^ M_B) :=
                mul_le_mul_of_nonneg_left hvec (norm_nonneg _)
            _ = C_B * (‖amp s (π 0) t (x 0)‖ * (1 + ‖x 0‖) ^ M_B) := by ring
            _ ≤ C_B * env0 (x 0) := mul_le_mul_of_nonneg_left hamp_env (le_max_right _ _)
        · have hpos : 0 < n := Nat.pos_of_ne_zero hn
          let i0 : Fin (n + 1) := ⟨0, by omega⟩
          let i1 : Fin (n + 1) := ⟨1, by omega⟩
          have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
          have h11D_inst := (sec5_step11D_commutator_decay_in_any_string_and_real_packets_proof
            Φ T hT hlin hbound hloc).1 (S := S) (n + 1) (fun j => U_blk (π j))
            (fun j => hU_blk (π j)) (fun s j => amp s (π j))
            (fun j => lo (π j)) (fun j => hi (π j))
            (fun s j t => hcont s (π j) t)
            (let ⟨C, a, hCa⟩ := hgrow; ⟨C, a, fun s j t x => hCa s (π j) t x⟩)
            (fun δ N hδ => let ⟨C, hC⟩ := hdecay δ N hδ; ⟨C, fun s j t x hx => hC s (π j) t x hx⟩)
            i0 i1 (by simp [i0, i1]) (hsep (π i0) (π i1) (fun h => hne (π.injective h)))
          simpa using h11D_inst.1 (Equiv.refl _) s t
      -- Apply Fubini splitting off Fin.last n
      have hmp_split := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure X3))
        (Fin.last n)).symm
      have hzero : (∫ x : Fin (n + 1) → X3,
          (∏ j : Fin (n + 1), amp s (π j) t (x j)) •
            Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π j)).map (T (x j)))).flatten ∂volume) = 0 := by
        change (∫ x : Fin (n + 1) → X3,
          (∏ j : Fin (n + 1), amp s (π j) t (x j)) •
            Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π j)).map (T (x j)))).flatten
          ∂Measure.pi (fun _ : Fin (n + 1) => (volume : Measure X3))) = 0
        rw [← hmp_split.integral_comp (MeasurableEquiv.measurableEmbedding _)]
        have hInt_prod : Integrable
            (fun p : X3 × (Fin n → X3) =>
              (fun x : Fin (n + 1) → X3 =>
                (∏ j : Fin (n + 1), amp s (π j) t (x j)) •
                  Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π j)).map (T (x j)))).flatten)
                ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X3) (Fin.last n)).symm p))
            (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure X3)))) :=
          (hmp_split.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hInt_all
        rw [integral_prod_symm _ hInt_prod]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y_pre => ?_)
        -- Rewrite the inner integral in y_last using hlast and hkill
        have hrew_inner : ∀ y_last : X3,
            let x := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X3) (Fin.last n)).symm
              (y_last, y_pre)
            (∏ j : Fin (n + 1), amp s (π j) t (x j)) •
              Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π j)).map (T (x j)))).flatten =
            (∏ i : Fin n, amp s (π i.castSucc) t (y_pre i)) •
              (amp s m_idx t y_last •
                Φ ((List.ofFn (fun i : Fin n => (U_blk (π i.castSucc)).map (T (y_pre i)))).flatten ++
                  (U_blk m_idx).map (T y_last))) := by
          intro y_last
          dsimp only
          have hx_last : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X3) (Fin.last n)).symm
              (y_last, y_pre)) (Fin.last n) = y_last := by
            simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
          have hx_cast : ∀ i : Fin n,
              ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X3) (Fin.last n)).symm
                (y_last, y_pre)) i.castSucc = y_pre i := by
            intro i
            simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
          rw [Fin.prod_univ_castSucc, hx_last, hlast]
          have hprod_pre :
              (∏ i : Fin n, amp s (π i.castSucc) t
                (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X3) (Fin.last n)).symm
                  (y_last, y_pre)) i.castSucc)) =
                ∏ i : Fin n, amp s (π i.castSucc) t (y_pre i) :=
            Finset.prod_congr rfl fun i _ => by rw [hx_cast i]
          rw [hprod_pre, mul_smul]
          congr 2
          rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_cons,
            List.flatten_nil, List.append_nil, hx_last, hlast]
          have hL_eq :
              (List.ofFn fun i : Fin n =>
                (U_blk (π i.castSucc)).map
                  (T (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X3) (Fin.last n)).symm
                    (y_last, y_pre)) i.castSucc))) =
              List.ofFn (fun i : Fin n => (U_blk (π i.castSucc)).map (T (y_pre i))) :=
            congrArg List.ofFn (funext fun i : Fin n => by rw [hx_cast i])
          rw [hL_eq]
        simp_rw [hrew_inner]
        rw [integral_smul, hkill s t _, smul_zero]
        rfl
      rw [hzero, norm_zero, zero_div]
    | succ d' ih =>
      intro π hπ
      let j0 : Fin (n + 1) := π.symm m_idx
      have hj0_lt : j0.val + 1 < n + 1 := by omega
      let j1 : Fin (n + 1) := ⟨j0.val + 1, hj0_lt⟩
      have hj01 : j1.val = j0.val + 1 := rfl
      have hne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; omega
      have h11D_inst := (sec5_step11D_commutator_decay_in_any_string_and_real_packets_proof
            Φ T hT hlin hbound hloc).1 (S := S) (n + 1) (fun j => U_blk (π j))
        (fun j => hU_blk (π j)) (fun s j => amp s (π j))
        (fun j => lo (π j)) (fun j => hi (π j))
        (fun s j t => hcont s (π j) t)
        (let ⟨C, a, hCa⟩ := hgrow; ⟨C, a, fun s j t x => hCa s (π j) t x⟩)
        (fun δ N hδ => let ⟨C, hC⟩ := hdecay δ N hδ; ⟨C, fun s j t x hx => hC s (π j) t x hx⟩)
        j0 j1 hj01 (hsep (π j0) (π j1) (fun h => hne (π.injective h)))
      obtain ⟨C1, hC1⟩ := h11D_inst.2 2
      let π' : Equiv.Perm (Fin (n + 1)) := (Equiv.swap j0 j1).trans π
      have hπ'_symm : π'.symm m_idx = j1 := by
        simp only [π', Equiv.symm_trans_apply, Equiv.symm_swap]
        change Equiv.swap j0 j1 j0 = j1
        exact Equiv.swap_apply_left j0 j1
      obtain ⟨C2, hC2⟩ := ih π' (by rw [hπ'_symm]; dsimp only [j1]; omega)
      refine ⟨max C1 0 + max C2 0, fun s t => ?_⟩
      have hstep := hC1 s t
      have hnext := hC2 s t
      have htri :
          ‖∫ x : Fin (n + 1) → X3,
            (∏ j : Fin (n + 1), amp s (π j) t (x j)) •
              Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π j)).map (T (x j)))).flatten ∂volume‖ ≤
          ‖(∫ x : Fin (n + 1) → X3,
              (∏ j : Fin (n + 1), amp s (π j) t (x j)) •
                Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π j)).map (T (x j)))).flatten ∂volume) -
            (∫ x : Fin (n + 1) → X3,
              (∏ j : Fin (n + 1), amp s (π' j) t (x j)) •
                Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π' j)).map (T (x j)))).flatten ∂volume)‖ +
          ‖∫ x : Fin (n + 1) → X3,
            (∏ j : Fin (n + 1), amp s (π' j) t (x j)) •
              Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π' j)).map (T (x j)))).flatten ∂volume‖ :=
        norm_le_norm_sub_add _ _
      have h1 : ‖(∫ x : Fin (n + 1) → X3,
            (∏ j : Fin (n + 1), amp s (π j) t (x j)) •
              Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π j)).map (T (x j)))).flatten ∂volume) -
          (∫ x : Fin (n + 1) → X3,
            (∏ j : Fin (n + 1), amp s (π' j) t (x j)) •
              Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π' j)).map (T (x j)))).flatten ∂volume)‖ ≤
          max C1 0 / (1 + |t|) ^ 2 := by
        have hstep' : ‖(∫ x : Fin (n + 1) → X3,
              (∏ j : Fin (n + 1), amp s (π j) t (x j)) •
                Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π j)).map (T (x j)))).flatten ∂volume) -
            (∫ x : Fin (n + 1) → X3,
              (∏ j : Fin (n + 1), amp s (π' j) t (x j)) •
                Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π' j)).map (T (x j)))).flatten ∂volume)‖ ≤
            C1 / (1 + |t|) ^ 2 := by simpa [π', Equiv.trans_apply] using hstep
        exact hstep'.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      have h2 : ‖∫ x : Fin (n + 1) → X3,
          (∏ j : Fin (n + 1), amp s (π' j) t (x j)) •
            Φ (List.ofFn (fun j : Fin (n + 1) => (U_blk (π' j)).map (T (x j)))).flatten ∂volume‖ ≤
          max C2 0 / (1 + |t|) ^ 2 :=
        hnext.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      linarith [add_div (max C1 0) (max C2 0) ((1 + |t|) ^ 2)]
  obtain ⟨C, hC⟩ := hInd (n - m_idx.val) (Equiv.refl _) (by simp; omega)
  exact ⟨C, fun s t => by simpa using hC s t⟩

set_option maxHeartbeats 800000 in
/-- **Statement 14 (Small boosts):** for any `r` pairwise separated admissible letters, there is
`η₀ > 0` such that for all `|η| ≤ η₀`, the boosted string and the string of boosted letters differ
by `O((1 + |t|)^{-2})`, and the boosted letters remain admissible on the same boxes. -/
private lemma small_boost_string_diff_decay
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (isAxis2 : Bool)
    (m : ℝ) (hm : 0 < m)
    (Φ : List (SchwartzMap X3 ℂ) → H)
    (T : X3 → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (conjS : SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hconj : ∀ f x, conjS f x = star (f x))
    (hlin : ∀ (P Q : List (SchwartzMap X3 ℂ)) (a b : ℂ) (f g : SchwartzMap X3 ℂ),
      Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap X3 ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hvac_norm : ‖Φ []‖ = 1)
    (hshift : ∀ (f : SchwartzMap X3 ℂ) (P Q : List (SchwartzMap X3 ℂ)),
      @inner ℂ H _ (Φ P) (Φ (f :: Q)) = @inner ℂ H _ (Φ (conjS f :: P)) (Φ Q))
    (hdense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ)
    (hloc : ∀ (P Q : List (SchwartzMap X3 ℂ)) (f g : SchwartzMap X3 ℂ),
      (∀ x ∈ tsupport (f : X3 → ℂ), ∀ y ∈ tsupport (g : X3 → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
      Φ (P ++ f :: g :: Q) = Φ (P ++ g :: f :: Q))
    (U : X3 → (H →L[ℂ] H))
    (hU_iso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖)
    (hU_zero : U (0, 0, 0) = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ a b ψ, U (a + b) ψ = U a (U b ψ))
    (hU_cont : ∀ ψ, Continuous (fun a => U a ψ))
    (hU_Φ : ∀ a L, U a (Φ L) = Φ (L.map (T a)))
    (B : ℝ → (H →L[ℂ] H))
    (L_b : ℝ → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hL_b : ∀ η f x, L_b η f x = f (boostFn isAxis2 (-η) x))
    (hB_Φ : ∀ η L, B η (Φ L) = Φ (L.map (L_b η)))
    (μ : H → Measure X3) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (hμ_spec : ∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : X3, Complex.exp (Complex.I * ((mink3 k a : ℝ) : ℂ)) ∂(μ ψ))
    (hμ_cone : ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink3 k k))} = 0)
    (hμ_vac : ∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ [])
    (r : ℕ) (α β : ℝ)
    (U_l : Fin r → List (SchwartzMap X3 ℂ))
    (lam_l : Fin r → ℝ) (fh_l : Fin r → X3 → ℂ)
    (c_l d_l lo_l hi_l : Fin r → X3)
    (hU_cs : ∀ j, ∀ f ∈ U_l j, HasCompactSupport (f : X3 → ℂ))
    (hlam_ge : ∀ j, m ≤ lam_l j)
    (hfh_diff : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fh_l j))
    (hfh_supp : ∀ j, tsupport (fh_l j) ⊆ openBox3 (c_l j) (d_l j))
    (hbox_cone : ∀ j, ∀ k ∈ Set.Icc (c_l j) (d_l j), 0 < k.2.2 ∧ α ^ 2 < mink3 k k ∧ mink3 k k < β ^ 2)
    (hbox_mass : ∀ j, ∀ ψ, μ ψ {k | k ∈ Set.Icc (c_l j) (d_l j) ∧ mass3 k ≠ lam_l j} = 0)
    (hvel : ∀ j, ∀ k ∈ Set.Icc (c_l j) (d_l j),
      ((vel3 (lam_l j) k).1, (vel3 (lam_l j) k).2, (1 : ℝ)) ∈ Set.Icc (lo_l j) (hi_l j))
    (hsep : ∀ i j : Fin r, i ≠ j →
      ∀ w ∈ Set.Icc (lo_l i) (hi_l i), ∀ w' ∈ Set.Icc (lo_l j) (hi_l j),
        (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, |η| ≤ η₀ →
      let U_η : Fin r → List (SchwartzMap X3 ℂ) := fun j => (U_l j).map (L_b η)
      let fh_η : Fin r → X3 → ℂ := fun j k => fh_l j (boostFn isAxis2 (-η) k)
      (∀ j, tsupport (fh_η j) ⊆ openBox3 (c_l j) (d_l j)) ∧
      (∀ j, ∀ f ∈ U_η j, HasCompactSupport (f : X3 → ℂ)) ∧
      ∃ C : ℝ, ∀ t : ℝ,
        ‖B η (∫ x : Fin r → X3,
            (∏ j : Fin r, ∫ k : X3,
              fh_l j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
              Φ (List.ofFn (fun j : Fin r => (U_l j).map (T (x j)))).flatten ∂volume) -
          (∫ x : Fin r → X3,
            (∏ j : Fin r, ∫ k : X3,
              fh_η j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
              Φ (List.ofFn (fun j : Fin r => (U_η j).map (T (x j)))).flatten ∂volume)‖ ≤
          C / (1 + |t|) ^ 2 := by
  have hlam_pos : ∀ j, 0 < lam_l j := fun j => lt_of_lt_of_le hm (hlam_ge j)
  -- Case r = 0 is trivial
  cases r with
  | zero =>
    refine ⟨1, one_pos, fun η _ => ⟨fun j => j.elim0, fun j => j.elim0, 0, fun t => ?_⟩⟩
    have hvol_unit : (volume : Measure (Fin 0 → X3)) Set.univ = 1 := by
      rw [show (volume : Measure (Fin 0 → X3)) = Measure.pi (fun _ : Fin 0 => (volume : Measure X3)) from rfl]
      have hu : (Set.univ : Set (Fin 0 → X3)) = Set.univ.pi (fun _ => Set.univ) := by simp
      rw [hu, Measure.pi_pi]
      simp
    have hconst : ∀ (v : H), (∫ _ : Fin 0 → X3, v ∂volume) = v := fun v => by
      rw [integral_const, Measure.real_def, hvol_unit, ENNReal.toReal_one, one_smul]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul, List.ofFn_zero, List.flatten_nil,
      hconst, hB_Φ η [], List.map_nil, sub_self, norm_zero, zero_div, le_refl]
  | succ n =>
    -- Obtain uniform δ_sep > 0 so enlarged velocity boxes remain pairwise spacelike
    obtain ⟨δ_sep, hδ_pos, hδ_sep⟩ := spacelike_enlargement_all_pairs lo_l hi_l hsep
    -- Choose η₀ > 0 small enough for support preservation and velocity perturbation ≤ δ_sep / 2
    have hη_each : ∀ j : Fin (n + 1), ∃ ηj : ℝ, 0 < ηj ∧
        (∀ η : ℝ, |η| ≤ ηj → ∀ k ∈ tsupport (fh_l j), boostFn isAxis2 η k ∈ openBox3 (c_l j) (d_l j)) ∧
        (∀ η : ℝ, |η| ≤ ηj → ∀ k ∈ Set.Icc (c_l j) (d_l j),
          ‖(-(fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (1, 0, 0)),
            -(fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (0, 1, 0)),
            fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (0, 0, 1)) -
           (-(fderiv ℝ (hRel3 (lam_l j)) k (1, 0, 0)),
            -(fderiv ℝ (hRel3 (lam_l j)) k (0, 1, 0)),
            fderiv ℝ (hRel3 (lam_l j)) k (0, 0, 1))‖ ≤ δ_sep / 2) := by
      intro j
      have hK_comp : IsCompact (tsupport (fh_l j)) :=
        (isCompact_Icc_X3 (c_l j) (d_l j)).of_isClosed_subset (isClosed_tsupport _)
          ((hfh_supp j).trans (openBox3_subset_Icc _ _))
      obtain ⟨η1, hη1_pos, hη1⟩ :=
        boost_support_stays_in_openBox isAxis2 (tsupport (fh_l j)) (c_l j) (d_l j) hK_comp (hfh_supp j)
      obtain ⟨η2, hη2_pos, hη2⟩ :=
        boost_vel_diff_small isAxis2 (lam_l j) (hlam_pos j) (c_l j) (d_l j) (by linarith : 0 < δ_sep / 2)
      exact ⟨min η1 η2, lt_min hη1_pos hη2_pos,
        fun η hη => hη1 η (hη.trans (min_le_left _ _)),
        fun η hη => hη2 η (hη.trans (min_le_right _ _))⟩
    choose η_each hη_pos hη_supp hη_vel using hη_each
    obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ η_each ⟨0, Finset.mem_univ _⟩
    refine ⟨η_each j₀, hη_pos j₀, fun η hη => ?_⟩
    dsimp only
    let U_η : Fin (n + 1) → List (SchwartzMap X3 ℂ) := fun j => (U_l j).map (L_b η)
    let fh_η : Fin (n + 1) → X3 → ℂ := fun j k => fh_l j (boostFn isAxis2 (-η) k)
    have hη_le : ∀ j, |η| ≤ η_each j := fun j => hη.trans (hj₀_min j (Finset.mem_univ _))
    have hfh_η_supp : ∀ j, tsupport (fh_η j) ⊆ openBox3 (c_l j) (d_l j) := by
      intro j
      have hsub : tsupport (fh_η j) ⊆ (boostCLE isAxis2 (-η)) ⁻¹' tsupport (fh_l j) :=
        closure_minimal (fun k hk => subset_tsupport _ (show fh_l j (boostCLE isAxis2 (-η) k) ≠ 0 from hk))
          ((isClosed_tsupport _).preimage (boostCLE isAxis2 (-η)).continuous)
      intro k hk
      have hk' : boostFn isAxis2 (-η) k ∈ tsupport (fh_l j) := hsub hk
      have := hη_supp j η (hη_le j) (boostFn isAxis2 (-η) k) hk'
      rwa [boostFn_neg_cancel] at this
    have hU_η_cs : ∀ j, ∀ f ∈ U_η j, HasCompactSupport (f : X3 → ℂ) := by
      intro j f hf
      rcases List.mem_map.mp hf with ⟨f₀, hf₀, rfl⟩
      have hfun : (L_b η f₀ : X3 → ℂ) = (f₀ : X3 → ℂ) ∘ (boostCLE isAxis2 (-η)).toHomeomorph :=
        funext (hL_b η f₀)
      rw [hfun]
      exact (hU_cs j f₀ hf₀).comp_homeomorph (boostCLE isAxis2 (-η)).toHomeomorph
    refine ⟨hfh_η_supp, hU_η_cs, ?_⟩
    -- Define the s-interpolated phase family on S = Set.Icc (-1/2) (3/2)
    let S : Type := Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)
    let lo_big : Fin (n + 1) → X3 := fun j =>
      ((lo_l j).1 - δ_sep, (lo_l j).2.1 - δ_sep, (lo_l j).2.2 - δ_sep)
    let hi_big : Fin (n + 1) → X3 := fun j =>
      ((hi_l j).1 + δ_sep, (hi_l j).2.1 + δ_sep, (hi_l j).2.2 + δ_sep)
    let h_interp : Fin (n + 1) → ℝ → X3 → ℝ := fun j s k =>
      (1 - s) * hRel3 (lam_l j) (boostFn isAxis2 (-η) k) + s * hRel3 (lam_l j) k
    let dq : Fin (n + 1) → X3 → ℂ := fun j k =>
      Complex.I * ((hRel3 (lam_l j) k - hRel3 (lam_l j) (boostFn isAxis2 (-η) k) : ℝ) : ℂ) * fh_η j k
    let pkt_s : Fin (n + 1) → ℝ → ℝ → X3 → ℂ := fun j s t x =>
      ∫ k : X3, fh_η j k * ph3 (t * h_interp j s k - mink3 k x) ∂volume
    let pkt_ds : Fin (n + 1) → ℝ → ℝ → X3 → ℂ := fun j s t x =>
      ∫ k : X3, dq j k * ph3 (t * h_interp j s k - mink3 k x) ∂volume
    -- Verify Step 11A premises for h_interp j on S = Set.Icc (-1/2) (3/2)
    have hfh_η_diff : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fh_η j) := fun j =>
      (hfh_diff j).comp (boostCLE isAxis2 (-η)).contDiff
    have hdq_diff : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (dq j) := fun j => by
      have hh0 := contDiff_hRel3 (lam_l j) (hlam_pos j)
      have hh1 := hh0.comp (boostCLE isAxis2 (-η)).contDiff
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hh0.sub hh1))).mul (hfh_η_diff j)
    have hdq_supp : ∀ j, tsupport (dq j) ⊆ openBox3 (c_l j) (d_l j) := fun j =>
      (closure_mono (Function.support_mul_subset_right _ _)).trans (hfh_η_supp j)
    have hh_interp_diff : ∀ j (s : ℝ), ContDiff ℝ (⊤ : ℕ∞) (h_interp j s) := fun j s => by
      have hh0 := contDiff_hRel3 (lam_l j) (hlam_pos j)
      have hh1 := hh0.comp (boostCLE isAxis2 (-η)).contDiff
      exact (contDiff_const.mul hh1).add (contDiff_const.mul hh0)
    have hh_interp_bd : ∀ j (N_ord : ℕ), 1 ≤ N_ord → ∃ P : ℝ, ∀ s : S, ∀ k ∈ Set.Icc (c_l j) (d_l j),
        ‖iteratedFDeriv ℝ N_ord (h_interp j s.1) k‖ ≤ P := by
      intro j N_ord _
      have hh0 := contDiff_hRel3 (lam_l j) (hlam_pos j)
      have hh1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : X3 => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) :=
        hh0.comp (boostCLE isAxis2 (-η)).contDiff
      obtain ⟨P0, hP0⟩ := (isCompact_Icc_X3 (c_l j) (d_l j)).exists_bound_of_continuousOn
        (hh0.continuous_iteratedFDeriv (m := N_ord) (by simp)).continuousOn
      obtain ⟨P1, hP1⟩ := (isCompact_Icc_X3 (c_l j) (d_l j)).exists_bound_of_continuousOn
        (hh1.continuous_iteratedFDeriv (m := N_ord) (by simp)).continuousOn
      refine ⟨2 * max P1 0 + 2 * max P0 0, fun s k hk => ?_⟩
      let f1 : X3 → ℝ := fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)
      let f0 : X3 → ℝ := hRel3 (lam_l j)
      have hfun_eq : h_interp j s.1 = (1 - s.1) • f1 + s.1 • f0 := rfl
      have h1_cd : ContDiffAt ℝ N_ord ((1 - s.1) • f1) k :=
        (hh1.const_smul (1 - s.1)).contDiffAt.of_le (by simp)
      have h0_cd : ContDiffAt ℝ N_ord (s.1 • f0) k :=
        (hh0.const_smul s.1).contDiffAt.of_le (by simp)
      rw [hfun_eq, iteratedFDeriv_add_apply h1_cd h0_cd,
        iteratedFDeriv_const_smul_apply (hh1.contDiffAt.of_le (by simp)),
        iteratedFDeriv_const_smul_apply (hh0.contDiffAt.of_le (by simp))]
      have hs1 : |1 - s.1| ≤ 2 := abs_le.mpr ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
      have hs2 : |s.1| ≤ 2 := abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
      calc ‖(1 - s.1) • iteratedFDeriv ℝ N_ord (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k +
              s.1 • iteratedFDeriv ℝ N_ord (hRel3 (lam_l j)) k‖
          ≤ ‖(1 - s.1) • iteratedFDeriv ℝ N_ord (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k‖ +
            ‖s.1 • iteratedFDeriv ℝ N_ord (hRel3 (lam_l j)) k‖ := norm_add_le _ _
        _ = |1 - s.1| * ‖iteratedFDeriv ℝ N_ord (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k‖ +
            |s.1| * ‖iteratedFDeriv ℝ N_ord (hRel3 (lam_l j)) k‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 * max P1 0 + 2 * max P0 0 := add_le_add
            (mul_le_mul hs1 ((hP1 k hk).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
            (mul_le_mul hs2 ((hP0 k hk).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
    have hh_interp_vel : ∀ j (s : S), ∀ k ∈ Set.Icc (c_l j) (d_l j),
        (-(fderiv ℝ (h_interp j s.1) k (1, 0, 0)),
         -(fderiv ℝ (h_interp j s.1) k (0, 1, 0)),
         fderiv ℝ (h_interp j s.1) k (0, 0, 1)) ∈ Set.Icc (lo_big j) (hi_big j) := by
      intro j s k hk
      have hh0 := contDiff_hRel3 (lam_l j) (hlam_pos j)
      have hh1 := hh0.comp (boostCLE isAxis2 (-η)).contDiff
      have hd0 : DifferentiableAt ℝ (hRel3 (lam_l j)) k :=
        (hh0.differentiable (by simp)).differentiableAt
      have hd1 : DifferentiableAt ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k :=
        (hh1.differentiable (by simp)).differentiableAt
      have hf_eq : fderiv ℝ (h_interp j s.1) k =
          (1 - s.1) • fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k +
          s.1 • fderiv ℝ (hRel3 (lam_l j)) k := by
        have hder := (hd1.hasFDerivAt.const_smul (1 - s.1)).fun_add (hd0.hasFDerivAt.const_smul s.1)
        exact hder.fderiv
      have hv0_eq :
          (-(fderiv ℝ (hRel3 (lam_l j)) k (1, 0, 0)),
           -(fderiv ℝ (hRel3 (lam_l j)) k (0, 1, 0)),
           fderiv ℝ (hRel3 (lam_l j)) k (0, 0, 1)) =
          ((vel3 (lam_l j) k).1, (vel3 (lam_l j) k).2, (1 : ℝ)) := by
        simp only [fderiv_hRel3_apply (lam_l j) (hlam_pos j), vel3]
        ext <;> dsimp only <;> ring
      have hv0_mem := hv0_eq ▸ hvel j k hk
      have hdiff := hη_vel j η (hη_le j) k hk
      have hs1 : |1 - s.1| ≤ 2 := abs_le.mpr ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
      have h1 : |-(fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (1, 0, 0)) -
          -(fderiv ℝ (hRel3 (lam_l j)) k (1, 0, 0))| ≤ δ_sep / 2 :=
        (show _ ≤ ‖(-(fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (1, 0, 0)),
          -(fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (0, 1, 0)),
          fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (0, 0, 1)) -
         (-(fderiv ℝ (hRel3 (lam_l j)) k (1, 0, 0)),
          -(fderiv ℝ (hRel3 (lam_l j)) k (0, 1, 0)),
          fderiv ℝ (hRel3 (lam_l j)) k (0, 0, 1))‖ by
          simpa [Real.norm_eq_abs] using norm_fst_le _).trans hdiff
      have h2 : |-(fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (0, 1, 0)) -
          -(fderiv ℝ (hRel3 (lam_l j)) k (0, 1, 0))| ≤ δ_sep / 2 :=
        (show _ ≤ ‖(-(fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (1, 0, 0)),
          -(fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (0, 1, 0)),
          fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (0, 0, 1)) -
         (-(fderiv ℝ (hRel3 (lam_l j)) k (1, 0, 0)),
          -(fderiv ℝ (hRel3 (lam_l j)) k (0, 1, 0)),
          fderiv ℝ (hRel3 (lam_l j)) k (0, 0, 1))‖ by
          simpa [Real.norm_eq_abs] using (norm_fst_le _).trans (norm_snd_le _)).trans hdiff
      have h3 : |fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (0, 0, 1) -
          fderiv ℝ (hRel3 (lam_l j)) k (0, 0, 1)| ≤ δ_sep / 2 :=
        (show _ ≤ ‖(-(fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (1, 0, 0)),
          -(fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (0, 1, 0)),
          fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (0, 0, 1)) -
         (-(fderiv ℝ (hRel3 (lam_l j)) k (1, 0, 0)),
          -(fderiv ℝ (hRel3 (lam_l j)) k (0, 1, 0)),
          fderiv ℝ (hRel3 (lam_l j)) k (0, 0, 1))‖ by
          simpa [Real.norm_eq_abs] using (norm_snd_le _).trans (norm_snd_le _)).trans hdiff
      have hmul1 : |(1 - s.1) * (-(fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (1, 0, 0)) -
          -(fderiv ℝ (hRel3 (lam_l j)) k (1, 0, 0)))| ≤ δ_sep := by
        rw [abs_mul]; nlinarith [mul_le_mul hs1 h1 (abs_nonneg _) (by positivity)]
      have hmul2 : |(1 - s.1) * (-(fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (0, 1, 0)) -
          -(fderiv ℝ (hRel3 (lam_l j)) k (0, 1, 0)))| ≤ δ_sep := by
        rw [abs_mul]; nlinarith [mul_le_mul hs1 h2 (abs_nonneg _) (by positivity)]
      have hmul3 : |(1 - s.1) * (fderiv ℝ (fun p => hRel3 (lam_l j) (boostFn isAxis2 (-η) p)) k (0, 0, 1) -
          fderiv ℝ (hRel3 (lam_l j)) k (0, 0, 1))| ≤ δ_sep := by
        rw [abs_mul]; nlinarith [mul_le_mul hs1 h3 (abs_nonneg _) (by positivity)]
      rw [hf_eq]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact ⟨⟨by linarith [(abs_le.mp hmul1).1, hv0_mem.1.1],
              by linarith [(abs_le.mp hmul2).1, hv0_mem.1.2.1],
              by linarith [(abs_le.mp hmul3).1, hv0_mem.1.2.2]⟩,
             ⟨by linarith [(abs_le.mp hmul1).2, hv0_mem.2.1],
              by linarith [(abs_le.mp hmul2).2, hv0_mem.2.2.1],
              by linarith [(abs_le.mp hmul3).2, hv0_mem.2.2.2]⟩⟩
    -- Apply Step 11A to both pkt_s j and pkt_ds j on S
    have h11A_s : ∀ j : Fin (n + 1),
        (∀ (s : S) (t : ℝ), Continuous (pkt_s j s.1 t)) ∧
        (∃ C : ℝ, ∀ (s : S) (t : ℝ) (x : X3), ‖pkt_s j s.1 t x‖ ≤ C) ∧
        (∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ (s : S) (t : ℝ) (x : X3),
          (¬ ∃ w ∈ Set.Icc ((lo_big j).1 - δ, (lo_big j).2.1 - δ, (lo_big j).2.2 - δ)
              ((hi_big j).1 + δ, (hi_big j).2.1 + δ, (hi_big j).2.2 + δ), x = t • w) →
          ‖pkt_s j s.1 t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N) := fun j =>
      sec5_step11A_packet_localized_on_velocity_box_proof
        (S := S) (fun s => h_interp j s.1) (fh_η j) (c_l j) (d_l j) (lo_big j) (hi_big j)
        (hfh_η_diff j) (hfh_η_supp j) (fun s => hh_interp_diff j s.1)
        (hh_interp_bd j) (hh_interp_vel j)
    have h11A_ds : ∀ j : Fin (n + 1),
        (∀ (s : S) (t : ℝ), Continuous (pkt_ds j s.1 t)) ∧
        (∃ C : ℝ, ∀ (s : S) (t : ℝ) (x : X3), ‖pkt_ds j s.1 t x‖ ≤ C) ∧
        (∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ (s : S) (t : ℝ) (x : X3),
          (¬ ∃ w ∈ Set.Icc ((lo_big j).1 - δ, (lo_big j).2.1 - δ, (lo_big j).2.2 - δ)
              ((hi_big j).1 + δ, (hi_big j).2.1 + δ, (hi_big j).2.2 + δ), x = t • w) →
          ‖pkt_ds j s.1 t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N) := fun j =>
      sec5_step11A_packet_localized_on_velocity_box_proof
        (S := S) (fun s => h_interp j s.1) (dq j) (c_l j) (d_l j) (lo_big j) (hi_big j)
        (hdq_diff j) (hdq_supp j) (fun s => hh_interp_diff j s.1)
        (hh_interp_bd j) (hh_interp_vel j)
    -- Apply swap_chain_shell_kill to each differentiated term m : Fin (n + 1)
    have hTerm_bound : ∀ m_idx : Fin (n + 1), ∃ Cm : ℝ, ∀ (s : S) (t : ℝ),
        ‖∫ y : Fin (n + 1) → X3,
          (∏ j : Fin (n + 1), if j = m_idx then (t : ℂ) * pkt_ds j s.1 t (y j) else pkt_s j s.1 t (y j)) •
            Φ (List.ofFn (fun j : Fin (n + 1) => (U_η j).map (T (y j)))).flatten ∂volume‖ ≤
          Cm / (1 + |t|) ^ 2 := by
      intro m_idx
      let amp_m : S → Fin (n + 1) → ℝ → X3 → ℂ := fun s j t x =>
        if j = m_idx then (t : ℂ) * pkt_ds j s.1 t x else pkt_s j s.1 t x
      have hamp_cont : ∀ s j t, Continuous (amp_m s j t) := fun s j t => by
        dsimp only [amp_m]; split_ifs
        · exact continuous_const.mul ((h11A_ds j).1 s t)
        · exact (h11A_s j).1 s t
      have hamp_grow : ∃ (C : ℝ) (a : ℕ), ∀ s j t x, ‖amp_m s j t x‖ ≤ C * (1 + |t|) ^ a := by
        choose Cs hCs using fun j => (h11A_s j).2.1
        choose Cds hCds using fun j => (h11A_ds j).2.1
        refine ⟨∑ j : Fin (n + 1), (max (Cs j) 0 + max (Cds j) 0), 1, fun s j t x => ?_⟩
        rw [pow_one]
        have hj_le : max (Cs j) 0 + max (Cds j) 0 ≤
            ∑ k : Fin (n + 1), (max (Cs k) 0 + max (Cds k) 0) :=
          Finset.single_le_sum (f := fun k => max (Cs k) 0 + max (Cds k) 0)
            (fun k _ => by positivity) (Finset.mem_univ j)
        dsimp only [amp_m]; split_ifs
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |t| * ‖pkt_ds j s.1 t x‖
              ≤ (1 + |t|) * max (Cds j) 0 :=
                mul_le_mul (by linarith) ((hCds j s t x).trans (le_max_left _ _))
                  (norm_nonneg _) (by positivity)
            _ ≤ (max (Cs j) 0 + max (Cds j) 0) * (1 + |t|) := by
                nlinarith [le_max_right (Cs j) 0, abs_nonneg t]
            _ ≤ _ := mul_le_mul_of_nonneg_right hj_le (by positivity)
        · calc ‖pkt_s j s.1 t x‖
              ≤ max (Cs j) 0 := (hCs j s t x).trans (le_max_left _ _)
            _ ≤ (max (Cs j) 0 + max (Cds j) 0) * (1 + |t|) := by
                nlinarith [le_max_right (Cs j) 0, le_max_right (Cds j) 0, abs_nonneg t]
            _ ≤ _ := mul_le_mul_of_nonneg_right hj_le (by positivity)
      have hamp_decay : ∀ (δ : ℝ) (N : ℕ), 0 < δ → ∃ C : ℝ, ∀ s j t x,
          (¬ ∃ w ∈ Set.Icc ((lo_big j).1 - δ, (lo_big j).2.1 - δ, (lo_big j).2.2 - δ)
              ((hi_big j).1 + δ, (hi_big j).2.1 + δ, (hi_big j).2.2 + δ), x = t • w) →
          ‖amp_m s j t x‖ ≤ C / (1 + |t| + ‖x‖) ^ N := by
        intro δ N hδ
        choose Cs hCs using fun j => (h11A_s j).2.2 δ N hδ
        choose Cds hCds using fun j => (h11A_ds j).2.2 δ (N + 1) hδ
        refine ⟨∑ j : Fin (n + 1), (max (Cs j) 0 + max (Cds j) 0), fun s j t x hx => ?_⟩
        have hj_le : max (Cs j) 0 + max (Cds j) 0 ≤
            ∑ k : Fin (n + 1), (max (Cs k) 0 + max (Cds k) 0) :=
          Finset.single_le_sum (f := fun k => max (Cs k) 0 + max (Cds k) 0)
            (fun k _ => by positivity) (Finset.mem_univ j)
        dsimp only [amp_m]; split_ifs
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hds : ‖pkt_ds j s.1 t x‖ ≤ max (Cds j) 0 / (1 + |t| + ‖x‖) ^ (N + 1) :=
            (hCds j s t x hx).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
          have h1 : |t| * (max (Cds j) 0 / (1 + |t| + ‖x‖) ^ (N + 1)) ≤
              max (Cds j) 0 / (1 + |t| + ‖x‖) ^ N := by
            rw [pow_succ, ← div_div, mul_div_assoc', div_le_iff₀ (by positivity)]
            have hle_t : |t| ≤ 1 + |t| + ‖x‖ := by linarith [norm_nonneg x]
            calc |t| * (max (Cds j) 0 / (1 + |t| + ‖x‖) ^ N)
                = |t| * max (Cds j) 0 / (1 + |t| + ‖x‖) ^ N := by ring
              _ ≤ ((1 + |t| + ‖x‖) * max (Cds j) 0) / (1 + |t| + ‖x‖) ^ N :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle_t (le_max_right _ _)) (by positivity)
              _ = max (Cds j) 0 / (1 + |t| + ‖x‖) ^ N * (1 + |t| + ‖x‖) := by ring
          exact ((mul_le_mul_of_nonneg_left hds (abs_nonneg t)).trans h1).trans
            (div_le_div_of_nonneg_right (by linarith [le_max_right (Cs j) 0]) (by positivity))
        · have hs0 : ‖pkt_s j s.1 t x‖ ≤ max (Cs j) 0 / (1 + |t| + ‖x‖) ^ N :=
            (hCs j s t x hx).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
          exact hs0.trans
            (div_le_div_of_nonneg_right (by linarith [le_max_right (Cds j) 0]) (by positivity))
      have hkill_m : ∀ (s : S) (t : ℝ) (L : List (SchwartzMap X3 ℂ)),
          (∫ y : X3, amp_m s m_idx t y • Φ (L ++ (U_η m_idx).map (T y)) ∂volume) = 0 := by
        intro s t L
        dsimp only [amp_m]; simp only [↓reduceIte, mul_smul]
        rw [integral_smul]
        let F_k : X3 → ℂ := fun k => dq m_idx k * ph3 (t * h_interp m_idx s.1 k)
        have hF_diff : ContDiff ℝ (⊤ : ℕ∞) F_k :=
          (hdq_diff m_idx).mul
            (Complex.contDiff_exp.comp
              (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
                (contDiff_const.mul (hh_interp_diff m_idx s.1)))))
        have hF_cs : HasCompactSupport F_k := by
          have hsub : tsupport F_k ⊆ Set.Icc (c_l m_idx) (d_l m_idx) :=
            (closure_mono (Function.support_mul_subset_left _ _)).trans
              ((hdq_supp m_idx).trans (openBox3_subset_Icc _ _))
          exact (isCompact_Icc_X3 _ _).of_isClosed_subset (isClosed_tsupport _) hsub
        have hF_ae : ∀ᵐ k ∂(μ (Φ (U_η m_idx))), F_k k = 0 := by
          rw [MeasureTheory.ae_iff]
          refine MeasureTheory.measure_mono_null (fun k hk => ?_) (hbox_mass m_idx (Φ (U_η m_idx)))
          have hk_box : k ∈ Set.Icc (c_l m_idx) (d_l m_idx) := by
            by_contra hnot
            apply hk
            have hnot_supp : k ∉ tsupport (fh_η m_idx) :=
              fun hmem => hnot ((openBox3_subset_Icc _ _) (hfh_η_supp m_idx hmem))
            simp [F_k, dq, image_eq_zero_of_notMem_tsupport hnot_supp]
          refine ⟨hk_box, fun hmass => hk ?_⟩
          have hk0 : 0 < k.2.2 := (hbox_cone m_idx k hk_box).1
          have hmk : 0 < mink3 k k := by
            have hα := (hbox_cone m_idx k hk_box).2.1
            nlinarith [sq_nonneg α]
          have h1 : hRel3 (lam_l m_idx) k = 0 :=
            hRel3_eq_zero_on_shell (hlam_pos m_idx) hk0 hmass
          have h2 : hRel3 (lam_l m_idx) (boostFn isAxis2 (-η) k) = 0 :=
            hRel3_eq_zero_on_shell (hlam_pos m_idx)
              (boost_forward_timelike isAxis2 (-η) k hk0 hmk)
              (by rw [mass3_boost, hmass])
          simp [F_k, dq, h1, h2]
        have hrew : ∀ y : X3, pkt_ds m_idx s.1 t y = ∫ k : X3, F_k k * ph3 (-(mink3 k y)) ∂volume := by
          intro y
          refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
          have hph_sub : ph3 (t * h_interp m_idx s.1 k - mink3 k y) =
              ph3 (t * h_interp m_idx s.1 k) * ph3 (-(mink3 k y)) := by
            simp only [ph3, ← Complex.exp_add]
            congr 1; push_cast; ring
          change dq m_idx k * ph3 (t * h_interp m_idx s.1 k - mink3 k y) =
            dq m_idx k * ph3 (t * h_interp m_idx s.1 k) * ph3 (-(mink3 k y))
          rw [hph_sub, ← mul_assoc]
        simp_rw [hrew]
        rw [prefix_shell_annihilation m hm Φ T hT conjS hconj hlin hbound hvac_norm hshift hdense
          U hU_iso hU_zero hU_add hU_cont hU_Φ μ hμ_spec hμ_cone hμ_vac F_k hF_diff hF_cs L
          (U_η m_idx) hF_ae, smul_zero]
      exact swap_chain_shell_kill Φ T hT hlin hbound hloc U_η hU_η_cs amp_m lo_big hi_big
        hamp_cont hamp_grow hamp_decay hδ_sep m_idx hkill_m
    choose Cm hCm using hTerm_bound
    refine ⟨∑ m_idx : Fin (n + 1), max (Cm m_idx) 0, fun t => ?_⟩
    -- Rewrite B η (stringOf ...) via string_boost_change_var as F 0, and target string as F 1
    have hInt_orig : Integrable
        (fun x : Fin (n + 1) → X3 =>
          (∏ j : Fin (n + 1), ∫ k : X3,
            fh_l j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
            Φ (List.ofFn (fun j : Fin (n + 1) => (U_l j).map (T (x j)))).flatten) volume := by
      have h11D2 := (sec5_step11D_commutator_decay_in_any_string_and_real_packets_proof
        Φ T hT hlin hbound hloc).2
      by_cases hn : n = 0
      · subst hn
        have h11B := sec5_step11B_translated_strings_continuous_polynomial_growth_proof
          Φ T hT hlin hbound 1 U_l
        have h11A_0 := sec5_step11A_packet_localized_on_velocity_box_proof
          (S := Unit) (fun _ => hRel3 (lam_l 0)) (fh_l 0) (c_l 0) (d_l 0) (lo_l 0) (hi_l 0)
          (hfh_diff 0) (hfh_supp 0) (fun _ => contDiff_hRel3 (lam_l 0) (hlam_pos 0))
          (fun N_ord _ => by
            obtain ⟨P, hP⟩ := (isCompact_Icc_X3 (c_l 0) (d_l 0)).exists_bound_of_continuousOn
              ((contDiff_hRel3 (lam_l 0) (hlam_pos 0)).continuous_iteratedFDeriv (m := N_ord)
                (by simp)).continuousOn
            exact ⟨P, fun _ k hk => hP k hk⟩)
          (fun _ k hk => by
            have hv := hvel 0 k hk
            have heq : (-(fderiv ℝ (hRel3 (lam_l 0)) k (1, 0, 0)),
              -(fderiv ℝ (hRel3 (lam_l 0)) k (0, 1, 0)),
              fderiv ℝ (hRel3 (lam_l 0)) k (0, 0, 1)) =
              ((vel3 (lam_l 0) k).1, (vel3 (lam_l 0) k).2, (1 : ℝ)) := by
              simp only [fderiv_hRel3_apply (lam_l 0) (hlam_pos 0), vel3]
              ext <;> dsimp only <;> ring
            rwa [heq])
        have hS_pack : ∃ S0 : SchwartzMap X3 ℂ, ∀ x : X3,
            S0 x = ∫ k : X3, fh_l 0 k * ph3 (t * hRel3 (lam_l 0) k - mink3 k x) ∂volume := by
          let G0 : X3 → ℂ := fun k => fh_l 0 k * ph3 (t * hRel3 (lam_l 0) k)
          have hG0_diff : ContDiff ℝ (⊤ : ℕ∞) G0 :=
            (hfh_diff 0).mul (Complex.contDiff_exp.comp
              (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
                (contDiff_const.mul (contDiff_hRel3 (lam_l 0) (hlam_pos 0))))))
          have hG0_cs : HasCompactSupport G0 :=
            (isCompact_Icc_X3 _ _).of_isClosed_subset (isClosed_tsupport _)
              ((closure_mono (Function.support_mul_subset_left _ _)).trans
                ((hfh_supp 0).trans (openBox3_subset_Icc _ _)))
          obtain ⟨S0, _, _, hS0, _⟩ := exists_schwartz_packet3 G0 hG0_diff hG0_cs
          refine ⟨S0, fun x => ?_⟩
          rw [hS0 x]
          refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
          simp only [G0, ph3]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        obtain ⟨S0, hS0⟩ := hS_pack
        have heq_f :
            (fun x : Fin 1 → X3 =>
              (∏ j : Fin 1, ∫ k : X3, fh_l j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
                Φ (List.ofFn (fun j : Fin 1 => (U_l j).map (T (x j)))).flatten) =
            (fun z : X3 => S0 z • Φ ((U_l 0).map (T z))) ∘ (fun x : Fin 1 → X3 => x 0) := by
          ext x; simp [List.ofFn_succ, hS0]
        rw [heq_f]
        have hmp1 : MeasurePreserving (fun x : Fin 1 → X3 => x 0) volume volume :=
          volume_preserving_funUnique (Fin 1) X3
        refine (hmp1.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) X3).measurableEmbedding).2 ?_
        have hΨ0_cont : Continuous (fun z : X3 => Φ ((U_l 0).map (T z))) := by
          have hE : (fun z : X3 => Φ ((U_l 0).map (T z))) =
              (fun y : Fin 1 → X3 => Φ (List.ofFn (fun j : Fin 1 => (U_l j).map (T (y j)))).flatten) ∘
                (fun z : X3 => fun _ : Fin 1 => z) := by
            ext z; simp [List.ofFn_succ]
          rw [hE]; exact h11B.1.comp (continuous_pi fun _ => continuous_id)
        have hΨ0_grow : ∃ (C : ℝ) (M : ℕ), ∀ z : X3, ‖Φ ((U_l 0).map (T z))‖ ≤ C * (1 + ‖z‖) ^ M := by
          obtain ⟨C, M, hCM⟩ := h11B.2
          refine ⟨C, M, fun z => ?_⟩
          have hn0 : ‖(fun _ : Fin 1 => z)‖ = ‖z‖ := by
            apply le_antisymm
            · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun _ => le_rfl
            · simpa using norm_le_pi_norm (fun _ : Fin 1 => z) 0
          simpa [List.ofFn_succ, hn0] using hCM (fun _ : Fin 1 => z)
        exact integrable_schwartz_smul3 S0 _ hΨ0_cont hΨ0_grow
      · have hpos : 0 < n := Nat.pos_of_ne_zero hn
        let i0 : Fin (n + 1) := ⟨0, by omega⟩
        let i1 : Fin (n + 1) := ⟨1, by omega⟩
        have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
        have hinst := h11D2 (n + 1) U_l hU_cs lam_l hlam_pos fh_l c_l d_l
          (fun _ => false) (fun _ => false) hfh_diff hfh_supp lo_l hi_l hvel i0 i1
          (by simp [i0, i1]) (hsep i0 i1 hne)
        simpa [ph3, hRel3, mink3] using hinst.1 (Equiv.refl _) t
    rw [string_boost_change_var isAxis2 Φ T hT B L_b hL_b hB_Φ (n + 1) U_l lam_l fh_l t η hInt_orig]
    -- Define F : ℝ → H for s ∈ [0, 1] and apply MVT!
    let Ψ_η : (Fin (n + 1) → X3) → H := fun y =>
      Φ (List.ofFn (fun j : Fin (n + 1) => (U_η j).map (T (y j)))).flatten
    let F : ℝ → H := fun s =>
      ∫ y : Fin (n + 1) → X3, (∏ j : Fin (n + 1), pkt_s j s t (y j)) • Ψ_η y ∂volume
    have hF0 : F 0 =
        ∫ y : Fin (n + 1) → X3,
          (∏ j : Fin (n + 1), ∫ k : X3,
            fh_η j k * ph3 (t * hRel3 (lam_l j) (boostFn isAxis2 (-η) k) - mink3 k (y j)) ∂volume) •
            Ψ_η y ∂volume := by
      simp [F, pkt_s, h_interp]
    have hF1 : F 1 =
        ∫ y : Fin (n + 1) → X3,
          (∏ j : Fin (n + 1), ∫ k : X3,
            fh_η j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (y j)) ∂volume) •
            Ψ_η y ∂volume := by
      simp [F, pkt_s, h_interp]
    rw [← hF0, ← hF1, norm_sub_rev]
    -- Prove HasDerivAt F (F' s₀) s₀ for every s₀ ∈ Set.Icc (0 : ℝ) 1
    let F' : ℝ → H := fun s =>
      ∑ m_idx : Fin (n + 1),
        ∫ y : Fin (n + 1) → X3,
          (∏ j : Fin (n + 1), if j = m_idx then (t : ℂ) * pkt_ds j s t (y j) else pkt_s j s t (y j)) •
            Ψ_η y ∂volume
    have h11B_η := sec5_step11B_translated_strings_continuous_polynomial_growth_proof
      Φ T hT hlin hbound (n + 1) U_η
    obtain ⟨C_B0, M_B, hC_B0⟩ := h11B_η.2
    let C_B : ℝ := max C_B0 0
    -- Build s-uniform dominating envelope env_j : X3 → ℝ on S = Set.Icc (-1/2) (3/2) for fixed t
    have hEnv_each : ∀ j : Fin (n + 1), ∃ env_j : X3 → ℝ,
        (∀ x, 0 ≤ env_j x) ∧ Integrable env_j volume ∧
        ∀ (s : S) (x : X3),
          ‖pkt_s j s.1 t x‖ * (1 + ‖x‖) ^ M_B ≤ env_j x ∧
          ‖(t : ℂ) * pkt_ds j s.1 t x‖ * (1 + ‖x‖) ^ M_B ≤ env_j x := by
      intro j
      obtain ⟨Cs0, hCs0⟩ := (h11A_s j).2.1
      obtain ⟨Cds0, hCds0⟩ := (h11A_ds j).2.1
      obtain ⟨Ds0, hDs0⟩ := (h11A_s j).2.2 1 (M_B + 6) one_pos
      obtain ⟨Dds0, hDds0⟩ := (h11A_ds j).2.2 1 (M_B + 6) one_pos
      let Cg : ℝ := max Cs0 0 + |t| * max Cds0 0
      let Cd : ℝ := max Ds0 0 + |t| * max Dds0 0
      let R0 : ℝ := max 1 (max ‖((lo_big j).1 - 1, (lo_big j).2.1 - 1, (lo_big j).2.2 - 1)‖
        ‖((hi_big j).1 + 1, (hi_big j).2.1 + 1, (hi_big j).2.2 + 1)‖)
      let B0 : ℝ := R0 * (1 + |t|)
      let Q0 : Set X3 := Set.Icc (-B0) B0 ×ˢ (Set.Icc (-B0) B0 ×ˢ Set.Icc (-B0) B0)
      let env_j : X3 → ℝ := fun x =>
        Q0.indicator (fun _ => Cg * (1 + B0) ^ M_B) x +
          Cd * ((1 + x.1 ^ 2)⁻¹ * ((1 + x.2.1 ^ 2)⁻¹ * (1 + x.2.2 ^ 2)⁻¹))
      have hQ_meas : MeasurableSet Q0 :=
        measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
      have hQ_vol : volume Q0 ≠ ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
          Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      refine ⟨env_j, fun x => by
          have h1 : 0 ≤ Q0.indicator (fun _ => Cg * (1 + B0) ^ M_B) x :=
            Set.indicator_nonneg (fun _ _ => by positivity) x
          have h2 : 0 ≤ Cd * ((1 + x.1 ^ 2)⁻¹ * ((1 + x.2.1 ^ 2)⁻¹ * (1 + x.2.2 ^ 2)⁻¹)) := by
            positivity
          linarith,
        ((integrableOn_const hQ_vol).integrable_indicator hQ_meas).add
          ((integrable_inv_one_add_sq.mul_prod
            (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq)).const_mul Cd),
        fun s x => ?_⟩
      have hboth : ∀ (v : ℝ),
          (v ≤ Cg) →
          ((¬ ∃ w ∈ Set.Icc ((lo_big j).1 - 1, (lo_big j).2.1 - 1, (lo_big j).2.2 - 1)
              ((hi_big j).1 + 1, (hi_big j).2.1 + 1, (hi_big j).2.2 + 1), x = t • w) →
            v ≤ Cd / (1 + |t| + ‖x‖) ^ (M_B + 6)) →
          v * (1 + ‖x‖) ^ M_B ≤ env_j x := by
        intro v hv_g hv_d
        by_cases hx : ∃ w ∈ Set.Icc ((lo_big j).1 - 1, (lo_big j).2.1 - 1, (lo_big j).2.2 - 1)
            ((hi_big j).1 + 1, (hi_big j).2.1 + 1, (hi_big j).2.2 + 1), x = t • w
        · obtain ⟨w, hw, rfl⟩ := hx
          have hwR : ‖w‖ ≤ R0 := by
            let lb : X3 := ((lo_big j).1 - 1, (lo_big j).2.1 - 1, (lo_big j).2.2 - 1)
            let hb : X3 := ((hi_big j).1 + 1, (hi_big j).2.1 + 1, (hi_big j).2.2 + 1)
            have h1 : |w.1| ≤ max ‖lb‖ ‖hb‖ := by
              have hlo := abs_le.mp (by simpa [Real.norm_eq_abs] using norm_fst_le lb)
              have hhi := abs_le.mp (by simpa [Real.norm_eq_abs] using norm_fst_le hb)
              exact abs_le.mpr ⟨by linarith [hw.1.1, le_max_left ‖lb‖ ‖hb‖],
                by linarith [hw.2.1, le_max_right ‖lb‖ ‖hb‖]⟩
            have h2 : |w.2.1| ≤ max ‖lb‖ ‖hb‖ := by
              have hlo := abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_fst_le lb.2).trans (norm_snd_le lb))
              have hhi := abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_fst_le hb.2).trans (norm_snd_le hb))
              exact abs_le.mpr ⟨by linarith [hw.1.2.1, le_max_left ‖lb‖ ‖hb‖],
                by linarith [hw.2.2.1, le_max_right ‖lb‖ ‖hb‖]⟩
            have h3 : |w.2.2| ≤ max ‖lb‖ ‖hb‖ := by
              have hlo := abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_snd_le lb.2).trans (norm_snd_le lb))
              have hhi := abs_le.mp (by simpa [Real.norm_eq_abs] using (norm_snd_le hb.2).trans (norm_snd_le hb))
              exact abs_le.mpr ⟨by linarith [hw.1.2.2, le_max_left ‖lb‖ ‖hb‖],
                by linarith [hw.2.2.2, le_max_right ‖lb‖ ‖hb‖]⟩
            have hwn : ‖w‖ ≤ max ‖lb‖ ‖hb‖ := by
              rw [Prod.norm_def, Prod.norm_def]
              exact max_le (by simpa [Real.norm_eq_abs] using h1)
                (max_le (by simpa [Real.norm_eq_abs] using h2) (by simpa [Real.norm_eq_abs] using h3))
            exact hwn.trans (le_max_right _ _)
          have hntw : ‖t • w‖ ≤ B0 := by
            rw [norm_smul, Real.norm_eq_abs]
            have hR1 : 0 ≤ R0 := le_trans zero_le_one (le_max_left _ _)
            calc |t| * ‖w‖ ≤ |t| * R0 := mul_le_mul_of_nonneg_left hwR (abs_nonneg t)
              _ ≤ (1 + |t|) * R0 := mul_le_mul_of_nonneg_right (by linarith) hR1
              _ = B0 := by ring
          have hmemQ : t • w ∈ Q0 := by
            have h1 : |(t • w).1| ≤ B0 := (show |(t • w).1| ≤ ‖t • w‖ by simpa [Real.norm_eq_abs] using norm_fst_le (t • w)).trans hntw
            have h2 : |(t • w).2.1| ≤ B0 := (show |(t • w).2.1| ≤ ‖t • w‖ by simpa [Real.norm_eq_abs] using (norm_fst_le (t • w).2).trans (norm_snd_le (t • w))).trans hntw
            have h3 : |(t • w).2.2| ≤ B0 := (show |(t • w).2.2| ≤ ‖t • w‖ by simpa [Real.norm_eq_abs] using (norm_snd_le (t • w).2).trans (norm_snd_le (t • w))).trans hntw
            exact ⟨abs_le.mp h1, abs_le.mp h2, abs_le.mp h3⟩
          dsimp only [env_j]; rw [Set.indicator_of_mem hmemQ]
          have hpow : (1 + ‖t • w‖) ^ M_B ≤ (1 + B0) ^ M_B :=
            pow_le_pow_left₀ (by positivity) (by linarith) M_B
          have h1 : v * (1 + ‖t • w‖) ^ M_B ≤ Cg * (1 + B0) ^ M_B :=
            calc v * (1 + ‖t • w‖) ^ M_B ≤ Cg * (1 + ‖t • w‖) ^ M_B :=
                  mul_le_mul_of_nonneg_right hv_g (by positivity)
              _ ≤ Cg * (1 + B0) ^ M_B := mul_le_mul_of_nonneg_left hpow (by positivity)
          have h2 : 0 ≤ Cd * ((1 + (t • w).1 ^ 2)⁻¹ * ((1 + (t • w).2.1 ^ 2)⁻¹ * (1 + (t • w).2.2 ^ 2)⁻¹)) := by
            positivity
          linarith
        · have hdec := hv_d hx
          have hz1 : 1 + x.1 ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
            have h : |x.1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_fst_le x
            have hsq : x.1 ^ 2 ≤ ‖x‖ ^ 2 := by rw [← sq_abs x.1]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
            nlinarith [norm_nonneg x]
          have hz2 : 1 + x.2.1 ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
            have h : |x.2.1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using (norm_fst_le x.2).trans (norm_snd_le x)
            have hsq : x.2.1 ^ 2 ≤ ‖x‖ ^ 2 := by rw [← sq_abs x.2.1]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
            nlinarith [norm_nonneg x]
          have hz3 : 1 + x.2.2 ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
            have h : |x.2.2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using (norm_snd_le x.2).trans (norm_snd_le x)
            have hsq : x.2.2 ^ 2 ≤ ‖x‖ ^ 2 := by rw [← sq_abs x.2.2]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
            nlinarith [norm_nonneg x]
          have h6 : (1 + x.1 ^ 2) * ((1 + x.2.1 ^ 2) * (1 + x.2.2 ^ 2)) ≤ (1 + |t| + ‖x‖) ^ 6 := by
            have h23 := mul_le_mul hz2 hz3 (by positivity) (by positivity)
            have h123 := mul_le_mul hz1 h23 (by positivity) (by positivity)
            have h6' : (1 + x.1 ^ 2) * ((1 + x.2.1 ^ 2) * (1 + x.2.2 ^ 2)) ≤ (1 + ‖x‖) ^ 6 := by
              linarith [show (1 + ‖x‖) ^ 2 * ((1 + ‖x‖) ^ 2 * (1 + ‖x‖) ^ 2) = (1 + ‖x‖) ^ 6 by ring]
            exact h6'.trans (pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg t]) 6)
          have hinv : (1 + ‖x‖) ^ M_B / (1 + |t| + ‖x‖) ^ (M_B + 6) ≤
              (1 + x.1 ^ 2)⁻¹ * ((1 + x.2.1 ^ 2)⁻¹ * (1 + x.2.2 ^ 2)⁻¹) := by
            have hrew : (1 + x.1 ^ 2)⁻¹ * ((1 + x.2.1 ^ 2)⁻¹ * (1 + x.2.2 ^ 2)⁻¹) =
                1 / ((1 + x.1 ^ 2) * ((1 + x.2.1 ^ 2) * (1 + x.2.2 ^ 2))) := by field_simp
            rw [hrew, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg t]) M_B)
              h6 (by positivity) (by positivity)
          have hind_nn : 0 ≤ Q0.indicator (fun _ => Cg * (1 + B0) ^ M_B) x :=
            Set.indicator_nonneg (fun _ _ => by positivity) x
          have hmul : v * (1 + ‖x‖) ^ M_B ≤
              Cd * ((1 + x.1 ^ 2)⁻¹ * ((1 + x.2.1 ^ 2)⁻¹ * (1 + x.2.2 ^ 2)⁻¹)) := by
            calc v * (1 + ‖x‖) ^ M_B
                ≤ (Cd / (1 + |t| + ‖x‖) ^ (M_B + 6)) * (1 + ‖x‖) ^ M_B :=
                  mul_le_mul_of_nonneg_right hdec (by positivity)
              _ = Cd * ((1 + ‖x‖) ^ M_B / (1 + |t| + ‖x‖) ^ (M_B + 6)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by positivity)
          dsimp only [env_j]; linarith
      refine ⟨hboth ‖pkt_s j s.1 t x‖ ?_ ?_, hboth ‖(t : ℂ) * pkt_ds j s.1 t x‖ ?_ ?_⟩
      · have h1 : ‖pkt_s j s.1 t x‖ ≤ max Cs0 0 := (hCs0 s t x).trans (le_max_left Cs0 0)
        dsimp only [Cg]; linarith [show 0 ≤ |t| * max Cds0 0 by positivity]
      · intro hx
        have h1 : ‖pkt_s j s.1 t x‖ ≤ max Ds0 0 / (1 + |t| + ‖x‖) ^ (M_B + 6) :=
          (hDs0 s t x hx).trans (div_le_div_of_nonneg_right (le_max_left Ds0 0) (by positivity))
        exact h1.trans
          (div_le_div_of_nonneg_right (by dsimp only [Cd]; linarith [show 0 ≤ |t| * max Dds0 0 by positivity]) (by positivity))
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |t| * ‖pkt_ds j s.1 t x‖ ≤ |t| * max Cds0 0 :=
          mul_le_mul_of_nonneg_left ((hCds0 s t x).trans (le_max_left Cds0 0)) (abs_nonneg t)
        dsimp only [Cg]; linarith [le_max_right Cs0 0]
      · intro hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |t| * ‖pkt_ds j s.1 t x‖ ≤ |t| * (max Dds0 0 / (1 + |t| + ‖x‖) ^ (M_B + 6)) :=
          mul_le_mul_of_nonneg_left
            ((hDds0 s t x hx).trans (div_le_div_of_nonneg_right (le_max_left Dds0 0) (by positivity)))
            (abs_nonneg t)
        rw [mul_div_assoc'] at h1
        exact h1.trans
          (div_le_div_of_nonneg_right (by dsimp only [Cd]; linarith [le_max_right Ds0 0]) (by positivity))
    choose env henv_nn henv_int henv_bd using hEnv_each
    -- HasDerivAt of pkt_s j (·) t x for every s₀ ∈ ℝ
    have hpkt_hasDerivAt : ∀ j (x : X3) (s₀ : ℝ),
        HasDerivAt (fun s => pkt_s j s t x) ((t : ℂ) * pkt_ds j s₀ t x) s₀ := by
      intro j x s₀
      let G : ℝ → X3 → ℂ := fun s k => fh_η j k * ph3 (t * h_interp j s k - mink3 k x)
      let G' : ℝ → X3 → ℂ := fun s k => (t : ℂ) * (dq j k * ph3 (t * h_interp j s k - mink3 k x))
      let bound_k : X3 → ℝ := fun k => |t| * ‖dq j k‖
      have hbd_int : Integrable bound_k volume := by
        have hcs : HasCompactSupport (dq j) :=
          (isCompact_Icc_X3 _ _).of_isClosed_subset (isClosed_tsupport _)
            ((hdq_supp j).trans (openBox3_subset_Icc _ _))
        exact ((hdq_diff j).continuous.norm.integrable_of_hasCompactSupport hcs.norm).const_mul |t|
      have hG_int : Integrable (G s₀) volume := by
        have hcs : HasCompactSupport (G s₀) :=
          (isCompact_Icc_X3 _ _).of_isClosed_subset (isClosed_tsupport _)
            ((closure_mono (Function.support_mul_subset_left _ _)).trans
              ((hfh_η_supp j).trans (openBox3_subset_Icc _ _)))
        have hcontG : Continuous (G s₀) := by
          refine (hfh_η_diff j).continuous.mul (Complex.continuous_exp.comp ?_)
          exact continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.mul (hh_interp_diff j s₀).continuous).sub
              (by unfold mink3; fun_prop)))
        exact hcontG.integrable_of_hasCompactSupport hcs
      have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Metric.ball s₀ 1) (F := G) (F' := G') (bound := bound_k) (μ := volume) (x₀ := s₀)
        (Metric.ball_mem_nhds s₀ one_pos)
        (Filter.Eventually.of_forall fun s => by
          refine Continuous.aestronglyMeasurable ?_
          exact (hfh_η_diff j).continuous.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_const.mul (hh_interp_diff j s).continuous).sub
                (by unfold mink3; fun_prop))))))
        hG_int
        (by
          refine Continuous.aestronglyMeasurable ?_
          exact continuous_const.mul ((hdq_diff j).continuous.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_const.mul (hh_interp_diff j s₀).continuous).sub
                (by unfold mink3; fun_prop)))))))
        (Filter.Eventually.of_forall fun k s _ => by
          dsimp only [G', bound_k, ph3]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one])
        hbd_int
        (Filter.Eventually.of_forall fun k s _ => by
          dsimp only [G, G', dq, ph3, h_interp]
          have hlin_s : HasDerivAt
              (fun u : ℝ => t * ((1 - u) * hRel3 (lam_l j) (boostFn isAxis2 (-η) k) +
                u * hRel3 (lam_l j) k) - mink3 k x)
              (t * (hRel3 (lam_l j) k - hRel3 (lam_l j) (boostFn isAxis2 (-η) k))) s := by
            have h1 : HasDerivAt (fun u : ℝ => (1 - u) * hRel3 (lam_l j) (boostFn isAxis2 (-η) k))
                ((-1) * hRel3 (lam_l j) (boostFn isAxis2 (-η) k)) s := by
              have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
                have h := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
                simpa using h
              exact hsub.mul_const (hRel3 (lam_l j) (boostFn isAxis2 (-η) k))
            have h2 : HasDerivAt (fun u : ℝ => u * hRel3 (lam_l j) k) (1 * hRel3 (lam_l j) k) s :=
              (hasDerivAt_id s).mul_const _
            have h3 := (h1.fun_add h2).const_mul t |>.sub_const (mink3 k x)
            convert h3 using 1; ring
          have hC : HasDerivAt
              (fun u : ℝ => Complex.I * ((t * ((1 - u) * hRel3 (lam_l j) (boostFn isAxis2 (-η) k) +
                u * hRel3 (lam_l j) k) - mink3 k x : ℝ) : ℂ))
              (Complex.I * ((t * (hRel3 (lam_l j) k - hRel3 (lam_l j) (boostFn isAxis2 (-η) k)) : ℝ) : ℂ)) s :=
            (hlin_s.ofReal_comp).const_mul Complex.I
          have hexp := hC.cexp.const_mul (fh_η j k)
          convert hexp using 1
          push_cast; ring)
      have hres := hder.2
      rw [show (∫ k : X3, G' s₀ k ∂volume) = (t : ℂ) * pkt_ds j s₀ t x from
        integral_const_mul _ _] at hres
      exact hres
    -- HasDerivAt of F at every s₀ ∈ Set.Icc (0 : ℝ) 1
    have hF_hasDerivAt : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' s₀) s₀ := by
      intro s₀ hs₀
      let G : ℝ → (Fin (n + 1) → X3) → H := fun s y =>
        (∏ j : Fin (n + 1), pkt_s j s t (y j)) • Ψ_η y
      let G' : ℝ → (Fin (n + 1) → X3) → H := fun s y =>
        ∑ m_idx : Fin (n + 1),
          (∏ j : Fin (n + 1), if j = m_idx then (t : ℂ) * pkt_ds j s t (y j) else pkt_s j s t (y j)) •
            Ψ_η y
      let bound_y : (Fin (n + 1) → X3) → ℝ := fun y =>
        ((n + 1 : ℕ) : ℝ) * C_B * ∏ j : Fin (n + 1), env j (y j)
      have hbd_int : Integrable bound_y volume :=
        (Integrable.fintype_prod (fun j : Fin (n + 1) => henv_int j)).const_mul _
      have hs_mem : ∀ s ∈ Metric.ball s₀ (1 / 4), s ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ) := by
        intro s hs
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        exact ⟨by linarith [hs₀.1, hs.1], by linarith [hs₀.2, hs.2]⟩
      have hnorm_G_le : ∀ (s : S) (y : Fin (n + 1) → X3),
          ‖G s.1 y‖ ≤ C_B * ∏ j : Fin (n + 1), env j (y j) := by
        intro s y
        dsimp only [G]
        rw [norm_smul, norm_prod]
        have hvec : ‖Ψ_η y‖ ≤ C_B * (1 + ‖y‖) ^ M_B :=
          (hC_B0 y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        have hpi : (1 + ‖y‖) ^ M_B ≤ ∏ j : Fin (n + 1), (1 + ‖y j‖) ^ M_B := by
          have hn : ‖y‖ ≤ ∑ j : Fin (n + 1), ‖y j‖ :=
            (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)).2 fun j =>
              Finset.single_le_sum (fun k _ => norm_nonneg (y k)) (Finset.mem_univ j)
          have hsum_le : 1 + ∑ j : Fin (n + 1), ‖y j‖ ≤ ∏ j : Fin (n + 1), (1 + ‖y j‖) := by
            have hgen : ∀ fs : Finset (Fin (n + 1)), 1 + ∑ j ∈ fs, ‖y j‖ ≤ ∏ j ∈ fs, (1 + ‖y j‖) := by
              intro fs
              induction fs using Finset.induction_on with
              | empty => simp
              | @insert j fs hfs ih =>
                rw [Finset.sum_insert hfs, Finset.prod_insert hfs]
                have hsn : 0 ≤ ∑ k ∈ fs, ‖y k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
                nlinarith [norm_nonneg (y j)]
            exact hgen Finset.univ
          calc (1 + ‖y‖) ^ M_B ≤ (∏ j : Fin (n + 1), (1 + ‖y j‖)) ^ M_B :=
                pow_le_pow_left₀ (by positivity) (by linarith) M_B
            _ = ∏ j : Fin (n + 1), (1 + ‖y j‖) ^ M_B := (Finset.prod_pow _ _ _).symm
        have hprod : (∏ j : Fin (n + 1), ‖pkt_s j s.1 t (y j)‖) * (∏ j, (1 + ‖y j‖) ^ M_B) ≤
            ∏ j : Fin (n + 1), env j (y j) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => (henv_bd j s (y j)).1)
        calc (∏ j, ‖pkt_s j s.1 t (y j)‖) * ‖Ψ_η y‖
            ≤ (∏ j, ‖pkt_s j s.1 t (y j)‖) * (C_B * (1 + ‖y‖) ^ M_B) :=
              mul_le_mul_of_nonneg_left hvec (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          _ = C_B * ((∏ j, ‖pkt_s j s.1 t (y j)‖) * (1 + ‖y‖) ^ M_B) := by ring
          _ ≤ C_B * ((∏ j, ‖pkt_s j s.1 t (y j)‖) * (∏ j, (1 + ‖y j‖) ^ M_B)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpi (Finset.prod_nonneg fun _ _ => norm_nonneg _))
                (le_max_right _ _)
          _ ≤ C_B * ∏ j, env j (y j) := mul_le_mul_of_nonneg_left hprod (le_max_right _ _)
      have hnorm_term_le : ∀ (s : S) (m_idx : Fin (n + 1)) (y : Fin (n + 1) → X3),
          ‖(∏ j : Fin (n + 1), if j = m_idx then (t : ℂ) * pkt_ds j s.1 t (y j) else pkt_s j s.1 t (y j)) •
              Ψ_η y‖ ≤ C_B * ∏ j : Fin (n + 1), env j (y j) := by
        intro s m_idx y
        rw [norm_smul, norm_prod]
        have hvec : ‖Ψ_η y‖ ≤ C_B * (1 + ‖y‖) ^ M_B :=
          (hC_B0 y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        have hpi : (1 + ‖y‖) ^ M_B ≤ ∏ j : Fin (n + 1), (1 + ‖y j‖) ^ M_B := by
          have hn : ‖y‖ ≤ ∑ j : Fin (n + 1), ‖y j‖ :=
            (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)).2 fun j =>
              Finset.single_le_sum (fun k _ => norm_nonneg (y k)) (Finset.mem_univ j)
          have hsum_le : 1 + ∑ j : Fin (n + 1), ‖y j‖ ≤ ∏ j : Fin (n + 1), (1 + ‖y j‖) := by
            have hgen : ∀ fs : Finset (Fin (n + 1)), 1 + ∑ j ∈ fs, ‖y j‖ ≤ ∏ j ∈ fs, (1 + ‖y j‖) := by
              intro fs
              induction fs using Finset.induction_on with
              | empty => simp
              | @insert j fs hfs ih =>
                rw [Finset.sum_insert hfs, Finset.prod_insert hfs]
                have hsn : 0 ≤ ∑ k ∈ fs, ‖y k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
                nlinarith [norm_nonneg (y j)]
            exact hgen Finset.univ
          calc (1 + ‖y‖) ^ M_B ≤ (∏ j : Fin (n + 1), (1 + ‖y j‖)) ^ M_B :=
                pow_le_pow_left₀ (by positivity) (by linarith) M_B
            _ = ∏ j : Fin (n + 1), (1 + ‖y j‖) ^ M_B := (Finset.prod_pow _ _ _).symm
        have hprod :
            (∏ j : Fin (n + 1), ‖if j = m_idx then (t : ℂ) * pkt_ds j s.1 t (y j) else pkt_s j s.1 t (y j)‖) *
              (∏ j, (1 + ‖y j‖) ^ M_B) ≤ ∏ j : Fin (n + 1), env j (y j) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
          split_ifs
          · exact (henv_bd j s (y j)).2
          · exact (henv_bd j s (y j)).1
        calc _ ≤ (∏ j, ‖if j = m_idx then (t : ℂ) * pkt_ds j s.1 t (y j) else pkt_s j s.1 t (y j)‖) *
              (C_B * (1 + ‖y‖) ^ M_B) :=
              mul_le_mul_of_nonneg_left hvec (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          _ = C_B * ((∏ j, ‖if j = m_idx then (t : ℂ) * pkt_ds j s.1 t (y j) else pkt_s j s.1 t (y j)‖) *
              (1 + ‖y‖) ^ M_B) := by ring
          _ ≤ C_B * ((∏ j, ‖if j = m_idx then (t : ℂ) * pkt_ds j s.1 t (y j) else pkt_s j s.1 t (y j)‖) *
              (∏ j, (1 + ‖y j‖) ^ M_B)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpi (Finset.prod_nonneg fun _ _ => norm_nonneg _))
                (le_max_right _ _)
          _ ≤ C_B * ∏ j, env j (y j) := mul_le_mul_of_nonneg_left hprod (le_max_right _ _)
      have hs₀_S : s₀ ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ) :=
        ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
      have hG_meas : ∀ s ∈ Metric.ball s₀ (1 / 4), AEStronglyMeasurable (G s) volume := by
        intro s hs
        have hsS := hs_mem s hs
        refine Continuous.aestronglyMeasurable ?_
        exact (continuous_finsetProd _ fun j _ =>
          ((h11A_s j).1 ⟨s, hsS⟩ t).comp (continuous_apply j)).smul h11B_η.1
      have hG_int : Integrable (G s₀) volume :=
        ((Integrable.fintype_prod (fun j => henv_int j)).const_mul C_B).mono'
          (hG_meas s₀ (Metric.mem_ball_self (by norm_num)))
          (Filter.Eventually.of_forall fun y => hnorm_G_le ⟨s₀, hs₀_S⟩ y)
      have hterm_int : ∀ m_idx : Fin (n + 1), Integrable
          (fun y : Fin (n + 1) → X3 =>
            (∏ j : Fin (n + 1), if j = m_idx then (t : ℂ) * pkt_ds j s₀ t (y j) else pkt_s j s₀ t (y j)) •
              Ψ_η y) volume := by
        intro m_idx
        refine ((Integrable.fintype_prod (fun j => henv_int j)).const_mul C_B).mono' ?_
          (Filter.Eventually.of_forall fun y => hnorm_term_le ⟨s₀, hs₀_S⟩ m_idx y)
        refine Continuous.aestronglyMeasurable ?_
        refine (continuous_finsetProd _ fun j _ => ?_).smul h11B_η.1
        split_ifs
        · exact (continuous_const.mul ((h11A_ds j).1 ⟨s₀, hs₀_S⟩ t)).comp (continuous_apply j)
        · exact ((h11A_s j).1 ⟨s₀, hs₀_S⟩ t).comp (continuous_apply j)
      have hG'_meas : AEStronglyMeasurable (G' s₀) volume :=
        (integrable_finsetSum _ fun m_idx _ => hterm_int m_idx).aestronglyMeasurable
      have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Metric.ball s₀ (1 / 4)) (F := G) (F' := G') (bound := bound_y) (μ := volume) (x₀ := s₀)
        (Metric.ball_mem_nhds s₀ (by norm_num))
        (Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ (by norm_num)) hG_meas)
        hG_int hG'_meas
        (Filter.Eventually.of_forall fun y s hs => by
          have hsS := hs_mem s hs
          dsimp only [G', bound_y]
          calc ‖∑ m_idx : Fin (n + 1),
                (∏ j : Fin (n + 1), if j = m_idx then (t : ℂ) * pkt_ds j s t (y j) else pkt_s j s t (y j)) •
                  Ψ_η y‖
              ≤ ∑ m_idx : Fin (n + 1),
                ‖(∏ j : Fin (n + 1), if j = m_idx then (t : ℂ) * pkt_ds j s t (y j) else pkt_s j s t (y j)) •
                  Ψ_η y‖ := norm_sum_le _ _
            _ ≤ ∑ _m_idx : Fin (n + 1), (C_B * ∏ j : Fin (n + 1), env j (y j)) :=
                Finset.sum_le_sum fun m_idx _ => hnorm_term_le ⟨s, hsS⟩ m_idx y
            _ = ((n + 1 : ℕ) : ℝ) * C_B * ∏ j : Fin (n + 1), env j (y j) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
        hbd_int
        (Filter.Eventually.of_forall fun y s _ => by
          have hprod_d := prod_hasDerivAt Finset.univ
            (fun j u => pkt_s j u t (y j)) (fun j u => (t : ℂ) * pkt_ds j u t (y j)) s
            (fun j _ => hpkt_hasDerivAt j (y j) s)
          have hsmul_d := hprod_d.smul_const (Ψ_η y)
          convert hsmul_d using 1
          dsimp only [G']
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun m_idx _ => ?_
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m_idx)]
          simp only [↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ m_idx := (Finset.mem_erase.mp hj).1
          simp [hne])
      have hres := hder.2
      have hsum_int : (∫ y : Fin (n + 1) → X3, G' s₀ y ∂volume) = F' s₀ :=
        integral_finsetSum _ fun m_idx _ => hterm_int m_idx
      rw [hsum_int] at hres
      exact hres
    -- Apply Mean Value Theorem on Set.Icc (0 : ℝ) 1
    have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F) (f' := F') (s := Set.Icc (0 : ℝ) 1)
      (C := (∑ m_idx : Fin (n + 1), max (Cm m_idx) 0) / (1 + |t|) ^ 2)
      (fun s hs => (hF_hasDerivAt s hs).hasDerivWithinAt)
      (fun s hs => by
        have hsS : s ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        dsimp only [F']
        calc ‖∑ m_idx : Fin (n + 1),
              ∫ y : Fin (n + 1) → X3,
                (∏ j : Fin (n + 1), if j = m_idx then (t : ℂ) * pkt_ds j s t (y j) else pkt_s j s t (y j)) •
                  Ψ_η y ∂volume‖
            ≤ ∑ m_idx : Fin (n + 1),
              ‖∫ y : Fin (n + 1) → X3,
                (∏ j : Fin (n + 1), if j = m_idx then (t : ℂ) * pkt_ds j s t (y j) else pkt_s j s t (y j)) •
                  Ψ_η y ∂volume‖ := norm_sum_le _ _
          _ ≤ ∑ m_idx : Fin (n + 1), max (Cm m_idx) 0 / (1 + |t|) ^ 2 :=
              Finset.sum_le_sum fun m_idx _ =>
                (hCm m_idx ⟨s, hsS⟩ t).trans
                  (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
          _ = (∑ m_idx : Fin (n + 1), max (Cm m_idx) 0) / (1 + |t|) ^ 2 := by
              rw [Finset.sum_div])
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simpa using hMVT

/-! ### Part 5: Statement 14.2 (Closed-and-Open Lifting from Small Boosts to All Boosts) -/

private lemma W_norm_le_sqrt_factorial
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K₁ : Set H) (W : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H)
    (hW_inner : ∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H),
      (∀ i, ψ i ∈ K₁) → (∀ j, φ j ∈ K₁) →
      @inner ℂ H _ (W r ψ) (W s φ) =
        if h : r = s then
          ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ σ i))
        else 0)
    (r : ℕ) (ψ : Fin r → H) (hψ : ∀ i, ψ i ∈ K₁) :
    ‖W r ψ‖ ≤ Real.sqrt (Nat.factorial r : ℝ) * ∏ i : Fin r, ‖ψ i‖ := by
  have hsq : ‖W r ψ‖ ^ 2 ≤ (Nat.factorial r : ℝ) * (∏ i : Fin r, ‖ψ i‖) ^ 2 := by
    have hin := hW_inner r r ψ ψ hψ hψ
    simp only [↓reduceDIte] at hin
    have hre : ‖W r ψ‖ ^ 2 = (@inner ℂ H _ (W r ψ) (W r ψ)).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖W r ψ‖ ^ 2 = ((‖W r ψ‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre, hin]
    have hle : (∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (ψ (σ i))).re ≤
        ‖∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (ψ (σ i))‖ :=
      Complex.re_le_norm _
    refine hle.trans ?_
    calc ‖∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (ψ (σ i))‖
        ≤ ∑ σ : Equiv.Perm (Fin r), ‖∏ i : Fin r, @inner ℂ H _ (ψ i) (ψ (σ i))‖ :=
          norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, ‖@inner ℂ H _ (ψ i) (ψ (σ i))‖ := by
          refine Finset.sum_congr rfl fun σ _ => norm_prod _ _
      _ ≤ ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, (‖ψ i‖ * ‖ψ (σ i)‖) :=
          Finset.sum_le_sum fun σ _ =>
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => norm_inner_le_norm _ _)
      _ = ∑ _σ : Equiv.Perm (Fin r), (∏ i : Fin r, ‖ψ i‖) ^ 2 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.prod_mul_distrib, Equiv.prod_comp σ (fun i => ‖ψ i‖), sq]
      _ = (Nat.factorial r : ℝ) * (∏ i : Fin r, ‖ψ i‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hprod_nn : 0 ≤ ∏ i : Fin r, ‖ψ i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hrhs_sq : (Real.sqrt (Nat.factorial r : ℝ) * ∏ i : Fin r, ‖ψ i‖) ^ 2 =
      (Nat.factorial r : ℝ) * (∏ i : Fin r, ‖ψ i‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← hrhs_sq] at hsq
  nlinarith [norm_nonneg (W r ψ), Real.sqrt_nonneg (Nat.factorial r : ℝ),
    mul_nonneg (Real.sqrt_nonneg (Nat.factorial r : ℝ)) hprod_nn]

private lemma continuous_W_comp_boost
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K₁ : Set H) (hK₁_sub : ∀ u v, u ∈ K₁ → v ∈ K₁ → u - v ∈ K₁)
    (B : ℝ → (H →L[ℂ] H)) (hB_iso : ∀ η ψ, ‖B η ψ‖ = ‖ψ‖)
    (hB_cont : ∀ ψ, Continuous (fun η => B η ψ))
    (hB_K₁ : ∀ η ψ, ψ ∈ K₁ → B η ψ ∈ K₁)
    (W : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H)
    (hW_inner : ∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H),
      (∀ i, ψ i ∈ K₁) → (∀ j, φ j ∈ K₁) →
      @inner ℂ H _ (W r ψ) (W s φ) =
        if h : r = s then
          ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ σ i))
        else 0)
    (r : ℕ) (ψ : Fin r → H) (hψ : ∀ i, ψ i ∈ K₁) :
    Continuous (fun η : ℝ => W r (fun i => B η (ψ i))) := by
  rw [continuous_iff_continuousAt]
  intro η₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M_norm : ℝ := ∏ i : Fin r, (1 + ‖ψ i‖)
  have hM_pos : 0 < M_norm := Finset.prod_pos fun i _ => by linarith [norm_nonneg (ψ i)]
  let C_fac : ℝ := Real.sqrt (Nat.factorial r : ℝ) + 1
  have hC_pos : 0 < C_fac := by linarith [Real.sqrt_nonneg (Nat.factorial r : ℝ)]
  let target : ℝ := ε / (((r : ℝ) + 1) * C_fac * M_norm)
  have htarget_pos : 0 < target := by positivity
  have hδ_each : ∀ i : Fin r, ∃ δi : ℝ, 0 < δi ∧ ∀ η, dist η η₀ < δi →
      ‖B η (ψ i) - B η₀ (ψ i)‖ < target := fun i => by
    have h := Metric.continuousAt_iff.mp ((hB_cont (ψ i)).continuousAt (x := η₀)) target htarget_pos
    simpa [dist_eq_norm] using h
  choose δi hδi_pos hδi using hδ_each
  cases r with
  | zero =>
    refine ⟨1, one_pos, fun η _ => ?_⟩
    have heq : (fun i : Fin 0 => B η (ψ i)) = (fun i : Fin 0 => B η₀ (ψ i)) := funext fun i => i.elim0
    rw [heq, dist_self]; exact hε
  | succ m =>
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ δi ⟨0, Finset.mem_univ _⟩
    refine ⟨δi i₀, hδi_pos i₀, fun η hη => ?_⟩
    rw [dist_eq_norm]
    -- Telescope W (m+1) (B η ∘ ψ) - W (m+1) (B η₀ ∘ ψ) one coordinate at a time
    let mix : Fin (m + 2) → Fin (m + 1) → H := fun k i =>
      if i.val < k.val then B η (ψ i) else B η₀ (ψ i)
    have hmix_K₁ : ∀ k i, mix k i ∈ K₁ := fun k i => by
      dsimp only [mix]; split_ifs
      · exact hB_K₁ η (ψ i) (hψ i)
      · exact hB_K₁ η₀ (ψ i) (hψ i)
    have hmix0 : mix 0 = fun i => B η₀ (ψ i) := by ext i; simp [mix]
    have hmixL : mix (Fin.last (m + 1)) = fun i => B η (ψ i) := by
      ext i; simp [mix, i.isLt]
    have htele : W (m + 1) (fun i => B η (ψ i)) - W (m + 1) (fun i => B η₀ (ψ i)) =
        ∑ k : Fin (m + 1), (W (m + 1) (mix k.succ) - W (m + 1) (mix k.castSucc)) := by
      rw [← hmixL, ← hmix0]
      have hsum : ∀ (p : ℕ) (g : Fin (p + 1) → H),
          (∑ k : Fin p, (g k.succ - g k.castSucc)) = g (Fin.last p) - g 0 := by
        intro p
        induction p with
        | zero => intro g; simp
        | succ q ih =>
          intro g
          rw [Fin.sum_univ_castSucc]
          have hrew : ∀ i : Fin q, i.castSucc.succ = i.succ.castSucc :=
            fun i => (Fin.castSucc_succ i).symm
          simp_rw [hrew]
          rw [ih (fun k => g k.castSucc)]
          simp [Fin.succ_last]
      exact (hsum (m + 1) (fun k => W (m + 1) (mix k))).symm
    rw [htele]
    have hstep_le : ∀ k : Fin (m + 1),
        ‖W (m + 1) (mix k.succ) - W (m + 1) (mix k.castSucc)‖ ≤ C_fac * M_norm * target := by
      intro k
      have hupd1 : mix k.succ = Function.update (mix k.castSucc) k (B η (ψ k)) := by
        ext i
        by_cases hik : i = k
        · subst hik; simp [mix]
        · rw [Function.update_of_ne hik]
          dsimp only [mix]
          have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
          have hiff : i.val < k.val + 1 ↔ i.val < k.val := by omega
          simp [hiff]
      have hupd0 : mix k.castSucc = Function.update (mix k.castSucc) k (B η₀ (ψ k)) := by
        ext i
        by_cases hik : i = k
        · subst hik; simp [mix]
        · rw [Function.update_of_ne hik]
      have hsub_eq : W (m + 1) (mix k.succ) - W (m + 1) (mix k.castSucc) =
          W (m + 1) (Function.update (mix k.castSucc) k (B η (ψ k) - B η₀ (ψ k))) := by
        calc W (m + 1) (mix k.succ) - W (m + 1) (mix k.castSucc)
            = W (m + 1) (Function.update (mix k.castSucc) k (B η (ψ k))) -
              W (m + 1) (Function.update (mix k.castSucc) k (B η₀ (ψ k))) := by
                rw [← hupd1, ← hupd0]
          _ = W (m + 1) (Function.update (mix k.castSucc) k (B η (ψ k) - B η₀ (ψ k))) :=
                ((W (m + 1)).map_update_sub (mix k.castSucc) k (B η (ψ k)) (B η₀ (ψ k))).symm
      rw [hsub_eq]
      have hupd_K₁ : ∀ i, Function.update (mix k.castSucc) k (B η (ψ k) - B η₀ (ψ k)) i ∈ K₁ := by
        intro i
        by_cases hik : i = k
        · subst hik; rw [Function.update_self]
          exact hK₁_sub _ _ (hB_K₁ η (ψ i) (hψ i)) (hB_K₁ η₀ (ψ i) (hψ i))
        · rw [Function.update_of_ne hik]; exact hmix_K₁ k.castSucc i
      have hbd := W_norm_le_sqrt_factorial K₁ W hW_inner (m + 1) _ hupd_K₁
      have hprod_le :
          (∏ i : Fin (m + 1), ‖Function.update (mix k.castSucc) k (B η (ψ k) - B η₀ (ψ k)) i‖) ≤
            target * M_norm := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
        have hk_lt : ‖B η (ψ k) - B η₀ (ψ k)‖ < target :=
          hδi k η (lt_of_lt_of_le hη (hi₀ k (Finset.mem_univ _)))
        have hrest :
            (∏ i ∈ Finset.univ.erase k,
              ‖Function.update (mix k.castSucc) k (B η (ψ k) - B η₀ (ψ k)) i‖) ≤ M_norm := by
          have h1 : ∀ i ∈ Finset.univ.erase k,
              ‖Function.update (mix k.castSucc) k (B η (ψ k) - B η₀ (ψ k)) i‖ ≤ 1 + ‖ψ i‖ := by
            intro i hi
            rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
            dsimp only [mix]; split_ifs <;> rw [hB_iso] <;> linarith
          calc (∏ i ∈ Finset.univ.erase k,
                ‖Function.update (mix k.castSucc) k (B η (ψ k) - B η₀ (ψ k)) i‖)
              ≤ ∏ i ∈ Finset.univ.erase k, (1 + ‖ψ i‖) :=
                Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h1
            _ ≤ ∏ i : Fin (m + 1), (1 + ‖ψ i‖) := by
                rw [← Finset.mul_prod_erase Finset.univ (fun i => 1 + ‖ψ i‖) (Finset.mem_univ k)]
                have hpos_r : 0 ≤ ∏ i ∈ Finset.univ.erase k, (1 + ‖ψ i‖) :=
                  Finset.prod_nonneg fun i _ => by linarith [norm_nonneg (ψ i)]
                nlinarith [norm_nonneg (ψ k)]
        exact mul_le_mul hk_lt.le hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          htarget_pos.le
      calc ‖W (m + 1) (Function.update (mix k.castSucc) k (B η (ψ k) - B η₀ (ψ k)))‖
          ≤ Real.sqrt (Nat.factorial (m + 1) : ℝ) *
              ∏ i : Fin (m + 1), ‖Function.update (mix k.castSucc) k (B η (ψ k) - B η₀ (ψ k)) i‖ := hbd
        _ ≤ C_fac * (target * M_norm) :=
            mul_le_mul (by dsimp only [C_fac]; linarith) hprod_le
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC_pos.le
        _ = C_fac * M_norm * target := by ring
    calc ‖∑ k : Fin (m + 1), (W (m + 1) (mix k.succ) - W (m + 1) (mix k.castSucc))‖
        ≤ ∑ k : Fin (m + 1), ‖W (m + 1) (mix k.succ) - W (m + 1) (mix k.castSucc)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin (m + 1), (C_fac * M_norm * target) := Finset.sum_le_sum fun k _ => hstep_le k
      _ = ((m + 1 : ℕ) : ℝ) * (C_fac * M_norm * target) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < (((m + 1 : ℕ) : ℝ) + 1) * (C_fac * M_norm * target) := by
          have hpos : 0 < C_fac * M_norm * target := by positivity
          linarith
      _ = ε := by
          dsimp only [target]
          field_simp [hC_pos.ne', hM_pos.ne']

/-- Helper: `bvec` for an admissible letter lies in `K₁` (its spectral measure lives on the
closed box `[c, d]` where `0 < k.2.2` and `mass k = lam ∈ [m, 2m)`). -/
private lemma bvec_mem_K1
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℝ) (hm : 0 < m)
    (Φ : List (SchwartzMap X3 ℂ) → H)
    (T : X3 → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (conjS : SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hconj : ∀ f x, conjS f x = star (f x))
    (hlin : ∀ (P Q : List (SchwartzMap X3 ℂ)) (a b : ℂ) (f g : SchwartzMap X3 ℂ),
      Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap X3 ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hvac_norm : ‖Φ []‖ = 1)
    (hshift : ∀ (f : SchwartzMap X3 ℂ) (P Q : List (SchwartzMap X3 ℂ)),
      @inner ℂ H _ (Φ P) (Φ (f :: Q)) = @inner ℂ H _ (Φ (conjS f :: P)) (Φ Q))
    (hdense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ)
    (U : X3 → (H →L[ℂ] H))
    (hU_iso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖)
    (hU_zero : U (0, 0, 0) = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ a b ψ, U (a + b) ψ = U a (U b ψ))
    (hU_cont : ∀ ψ, Continuous (fun a => U a ψ))
    (hU_Φ : ∀ a L, U a (Φ L) = Φ (L.map (T a)))
    (E : Set X3 → (H →L[ℂ] H))
    (μ : H → Measure X3) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (hE_inner : ∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ))
    (hE_norm : ∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal)
    (hE_inter : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ))
    (hE_U : ∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ))
    (hμ_spec : ∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : X3, Complex.exp (Complex.I * ((mink3 k a : ℝ) : ℂ)) ∂(μ ψ))
    (hμ_cone : ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink3 k k))} = 0)
    (hμ_vac : ∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ [])
    (U0 : List (SchwartzMap X3 ℂ)) (lam : ℝ) (hlam : m ≤ lam ∧ lam < 2 * m)
    (fh : X3 → ℂ) (c d : X3) (hfh_diff : ContDiff ℝ (⊤ : ℕ∞) fh)
    (hfh_supp : tsupport fh ⊆ openBox3 c d)
    (hbox_e : ∀ k ∈ Set.Icc c d, 0 < k.2.2)
    (hbox_mass : ∀ ψ, μ ψ {k | k ∈ Set.Icc c d ∧ mass3 k ≠ lam} = 0) :
    μ (∫ x : X3, (∫ k : X3, fh k * ph3 (-(mink3 k x)) ∂volume) • Φ (U0.map (T x)) ∂volume)
      {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} = 0 := by
  let _ := hE_inner
  let A : Set X3 := {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)}
  have hA_meas : MeasurableSet A := by
    have hm1 : MeasurableSet {k : X3 | 0 < k.2.2} :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_snd) |>.measurableSet
    have hcm : Continuous mass3 := by unfold mass3; fun_prop
    have hm2 : MeasurableSet {k : X3 | m ≤ mass3 k} :=
      isClosed_le continuous_const hcm |>.measurableSet
    have hm3 : MeasurableSet {k : X3 | mass3 k < 2 * m} :=
      isOpen_lt hcm continuous_const |>.measurableSet
    exact (hm1.inter (hm2.inter hm3)).compl
  have hfh_cs : HasCompactSupport fh :=
    (isCompact_Icc_X3 c d).of_isClosed_subset (isClosed_tsupport _)
      (hfh_supp.trans (openBox3_subset_Icc c d))
  obtain ⟨S, c0, _, hS_eq, hS_inv⟩ := exists_schwartz_packet3 fh hfh_diff hfh_cs
  have hS_rd := schwartz_rapid_decay3 S
  have hInt : Integrable (fun x : X3 => S x • U x (Φ U0)) volume :=
    integrable_schwartz_smul3 S (fun x => U x (Φ U0)) (hU_cont (Φ U0))
      ⟨‖Φ U0‖, 0, fun x => by rw [hU_iso, pow_zero, mul_one]⟩
  let v : H := ∫ x : X3, (∫ k : X3, fh k * ph3 (-(mink3 k x)) ∂volume) • Φ (U0.map (T x)) ∂volume
  have hv_eq : v = ∫ x : X3, S x • U x (Φ U0) ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [hS_eq x, hU_Φ x U0]
  have hEv_eq : E A v = ∫ x : X3, S x • U x (E A (Φ U0)) ∂volume := by
    rw [hv_eq, ← (E A).integral_comp_comm hInt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [map_smul, hE_U A hA_meas x (Φ U0)]
  have hLemmaS := (sec5_step12_exact_pair_and_vacuum_annihilation_for_lists_proof
    m hm Φ T hT conjS hconj hlin hbound hvac_norm hshift hdense U hU_iso hU_zero hU_add hU_cont
    hU_Φ μ hμ_spec hμ_cone hμ_vac).1
  have hnorm_Ev := hLemmaS S (E A (Φ U0)) hS_rd.1 hS_rd.2
  rw [← hEv_eq] at hnorm_Ev
  have hμ_EA_box : μ (E A (Φ U0)) (Set.Icc c d) = 0 := by
    have htoReal : (μ (E A (Φ U0)) (Set.Icc c d)).toReal = 0 := by
      have h1 : (μ (E A (Φ U0)) (Set.Icc c d)).toReal =
          (μ (Φ U0) (Set.Icc c d ∩ A)).toReal := by
        rw [← hE_norm (Set.Icc c d) measurableSet_Icc (E A (Φ U0)),
          ← hE_inter (Set.Icc c d) A measurableSet_Icc hA_meas (Φ U0),
          hE_norm (Set.Icc c d ∩ A) (measurableSet_Icc.inter hA_meas) (Φ U0)]
      have hsub : Set.Icc c d ∩ A ⊆ {k | k ∈ Set.Icc c d ∧ mass3 k ≠ lam} := by
        intro k ⟨hk_box, hk_A⟩
        refine ⟨hk_box, fun hm_eq => hk_A ⟨hbox_e k hk_box, ?_, ?_⟩⟩
        · rw [hm_eq]; exact hlam.1
        · rw [hm_eq]; exact hlam.2
      have hnull : μ (Φ U0) (Set.Icc c d ∩ A) = 0 :=
        MeasureTheory.measure_mono_null hsub (hbox_mass (Φ U0))
      rw [h1, hnull, ENNReal.toReal_zero]
    exact (ENNReal.toReal_eq_zero_iff (μ (E A (Φ U0)) (Set.Icc c d))).mp htoReal |>.resolve_right
      (MeasureTheory.measure_ne_top _ _)
  have hzero_int : (∫ k : X3,
      ‖∫ x : X3, S x * Complex.exp (Complex.I * ((mink3 k x : ℝ) : ℂ)) ∂volume‖ ^ 2
        ∂(μ (E A (Φ U0)))) = 0 := by
    refine integral_eq_zero_of_ae (MeasureTheory.ae_iff.mpr ?_)
    refine MeasureTheory.measure_mono_null (fun k hk => ?_) hμ_EA_box
    by_contra hnot
    apply hk
    have hnot_supp : k ∉ tsupport fh :=
      fun hmem => hnot ((openBox3_subset_Icc c d) (hfh_supp hmem))
    have hinv := hS_inv k
    change ‖∫ x : X3, S x * ph3 (mink3 k x) ∂volume‖ ^ 2 = 0
    rw [hinv, image_eq_zero_of_notMem_tsupport hnot_supp, mul_zero, norm_zero, zero_pow two_ne_zero]
  change ‖E A v‖ ^ 2 =
    ∫ k : X3, ‖∫ x : X3, S x * Complex.exp (Complex.I * ((mink3 k x : ℝ) : ℂ)) ∂volume‖ ^ 2
      ∂(μ (E A (Φ U0))) at hnorm_Ev
  rw [hzero_int, hE_norm A hA_meas v] at hnorm_Ev
  exact (ENNReal.toReal_eq_zero_iff (μ v A)).mp hnorm_Ev |>.resolve_right
    (MeasureTheory.measure_ne_top _ _)

/-- **Statement 14.2 (All boosts on pairwise separated admissible letters):**
closed-and-open lifting on `[0, ∞)` and `(-∞, 0]` from small boosts (`small_boost_string_diff_decay`)
and shell cutting (`cut_around_shell`). -/
private lemma all_boost_cov_for_separated_letters
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (isAxis2 : Bool)
    (m : ℝ) (hm : 0 < m)
    (Φ : List (SchwartzMap X3 ℂ) → H)
    (T : X3 → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (conjS : SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hconj : ∀ f x, conjS f x = star (f x))
    (hlin : ∀ (P Q : List (SchwartzMap X3 ℂ)) (a b : ℂ) (f g : SchwartzMap X3 ℂ),
      Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap X3 ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hvac_norm : ‖Φ []‖ = 1)
    (hshift : ∀ (f : SchwartzMap X3 ℂ) (P Q : List (SchwartzMap X3 ℂ)),
      @inner ℂ H _ (Φ P) (Φ (f :: Q)) = @inner ℂ H _ (Φ (conjS f :: P)) (Φ Q))
    (hdense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ)
    (hloc : ∀ (P Q : List (SchwartzMap X3 ℂ)) (f g : SchwartzMap X3 ℂ),
      (∀ x ∈ tsupport (f : X3 → ℂ), ∀ y ∈ tsupport (g : X3 → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
      Φ (P ++ f :: g :: Q) = Φ (P ++ g :: f :: Q))
    (U : X3 → (H →L[ℂ] H))
    (hU_iso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖)
    (hU_zero : U (0, 0, 0) = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ a b ψ, U (a + b) ψ = U a (U b ψ))
    (hU_cont : ∀ ψ, Continuous (fun a => U a ψ))
    (hU_Φ : ∀ a L, U a (Φ L) = Φ (L.map (T a)))
    (B : ℝ → (H →L[ℂ] H))
    (L_b : ℝ → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hL_b : ∀ η f x, L_b η f x = f (boostFn isAxis2 (-η) x))
    (hB_iso : ∀ η ψ, ‖B η ψ‖ = ‖ψ‖)
    (hB_cont : ∀ ψ, Continuous (fun η => B η ψ))
    (hB_zero : B 0 = ContinuousLinearMap.id ℂ H)
    (hB_add : ∀ η₁ η₂ ψ, B (η₁ + η₂) ψ = B η₁ (B η₂ ψ))
    (hB_Φ : ∀ η L, B η (Φ L) = Φ (L.map (L_b η)))
    (E : Set X3 → (H →L[ℂ] H))
    (μ : H → Measure X3) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (hB_μ : ∀ η ψ, μ (B η ψ) = Measure.map (boostFn isAxis2 η) (μ ψ))
    (hE_inner : ∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ))
    (hE_norm : ∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal)
    (hE_inter : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ))
    (hE_U : ∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ))
    (hμ_spec : ∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : X3, Complex.exp (Complex.I * ((mink3 k a : ℝ) : ℂ)) ∂(μ ψ))
    (hμ_cone : ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink3 k k))} = 0)
    (hμ_vac : ∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ [])
    (W : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H)
    (hW_inner : ∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H),
      (∀ i, μ (ψ i) {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} = 0) →
      (∀ j, μ (φ j) {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} = 0) →
      @inner ℂ H _ (W r ψ) (W s φ) =
        if h : r = s then
          ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ σ i))
        else 0)
    (l : Filter ℝ) (hl : l = Filter.atTop ∨ l = Filter.atBot)
    (hW_lim : ∀ (r : ℕ) (α β : ℝ), 0 < α → α < m → α < β → β - α < m →
      ∀ (U_l : Fin r → List (SchwartzMap X3 ℂ))
        (lam_l : Fin r → ℝ) (fh_l : Fin r → X3 → ℂ)
        (c_l d_l lo_l hi_l : Fin r → X3),
        (∀ j, (∀ f ∈ U_l j, HasCompactSupport (f : X3 → ℂ)) ∧
          m ≤ lam_l j ∧ lam_l j < 2 * m ∧
          ContDiff ℝ (⊤ : ℕ∞) (fh_l j) ∧
          tsupport (fh_l j) ⊆ openBox3 (c_l j) (d_l j) ∧
          (∀ k ∈ Set.Icc (c_l j) (d_l j), 0 < k.2.2 ∧ α ^ 2 < mink3 k k ∧ mink3 k k < β ^ 2) ∧
          (∀ ψ, μ ψ {k | k ∈ Set.Icc (c_l j) (d_l j) ∧ mass3 k ≠ lam_l j} = 0) ∧
          (∀ k ∈ Set.Icc (c_l j) (d_l j),
            ((vel3 (lam_l j) k).1, (vel3 (lam_l j) k).2, (1 : ℝ)) ∈ Set.Icc (lo_l j) (hi_l j))) →
        (∀ i j, i ≠ j →
          ∀ w ∈ Set.Icc (lo_l i) (hi_l i), ∀ w' ∈ Set.Icc (lo_l j) (hi_l j),
            (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) →
        Filter.Tendsto
          (fun t : ℝ => ∫ x : Fin r → X3,
            (∏ j : Fin r, ∫ k : X3,
              fh_l j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
              Φ (List.ofFn (fun j : Fin r => (U_l j).map (T (x j)))).flatten ∂volume)
          l
          (nhds (W r fun j =>
            ∫ x : X3, (∫ k : X3, fh_l j k * ph3 (-(mink3 k x)) ∂volume) •
              Φ ((U_l j).map (T x)) ∂volume)))
    (r : ℕ) (α β : ℝ) (hα : 0 < α) (hαm : α < m) (hαβ : α < β) (hβα : β - α < m)
    (U_l : Fin r → List (SchwartzMap X3 ℂ))
    (lam_l : Fin r → ℝ) (fh_l : Fin r → X3 → ℂ)
    (c_l d_l lo_l hi_l : Fin r → X3)
    (hLet : ∀ j, (∀ f ∈ U_l j, HasCompactSupport (f : X3 → ℂ)) ∧
      m ≤ lam_l j ∧ lam_l j < 2 * m ∧
      ContDiff ℝ (⊤ : ℕ∞) (fh_l j) ∧
      tsupport (fh_l j) ⊆ openBox3 (c_l j) (d_l j) ∧
      (∀ k ∈ Set.Icc (c_l j) (d_l j), 0 < k.2.2 ∧ α ^ 2 < mink3 k k ∧ mink3 k k < β ^ 2) ∧
      (∀ ψ, μ ψ {k | k ∈ Set.Icc (c_l j) (d_l j) ∧ mass3 k ≠ lam_l j} = 0) ∧
      (∀ k ∈ Set.Icc (c_l j) (d_l j),
        ((vel3 (lam_l j) k).1, (vel3 (lam_l j) k).2, (1 : ℝ)) ∈ Set.Icc (lo_l j) (hi_l j)))
    (hsep : ∀ i j, i ≠ j →
      ∀ w ∈ Set.Icc (lo_l i) (hi_l i), ∀ w' ∈ Set.Icc (lo_l j) (hi_l j),
        (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2)
    (η : ℝ) :
    let bvec : Fin r → H := fun j =>
      ∫ x : X3, (∫ k : X3, fh_l j k * ph3 (-(mink3 k x)) ∂volume) •
        Φ ((U_l j).map (T x)) ∂volume
    B η (W r bvec) = W r (fun j => B η (bvec j)) := by
  intro bvec
  let K₁ : Set H := {ψ | μ ψ {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} = 0}
  have hK₁_meas : MeasurableSet {k : X3 | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} := by
    have hm1 : MeasurableSet {k : X3 | 0 < k.2.2} :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_snd) |>.measurableSet
    have hcm : Continuous mass3 := by unfold mass3; fun_prop
    exact (hm1.inter ((isClosed_le continuous_const hcm).measurableSet.inter
      (isOpen_lt hcm continuous_const).measurableSet)).compl
  have hK₁_sub : ∀ u v, u ∈ K₁ → v ∈ K₁ → u - v ∈ K₁ := by
    intro u v hu hv
    have hu0 : E {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} u = 0 := by
      have h := hE_norm _ hK₁_meas u; rw [hu, ENNReal.toReal_zero] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have hv0 : E {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} v = 0 := by
      have h := hE_norm _ hK₁_meas v; rw [hv, ENNReal.toReal_zero] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have huv0 : E {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} (u - v) = 0 := by
      rw [map_sub, hu0, hv0, sub_self]
    have hn := hE_norm _ hK₁_meas (u - v)
    rw [huv0, norm_zero, zero_pow two_ne_zero] at hn
    exact (ENNReal.toReal_eq_zero_iff _).mp hn.symm |>.resolve_right
      (MeasureTheory.measure_ne_top _ _)
  have hB_K₁ : ∀ (η' : ℝ) (ψ : H), ψ ∈ K₁ → B η' ψ ∈ K₁ := by
    intro η' ψ hψ
    show μ (B η' ψ) {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} = 0
    have hmeas_b : Measurable (boostFn isAxis2 η') := (boostCLE isAxis2 η').continuous.measurable
    rw [hB_μ η' ψ, Measure.map_apply hmeas_b hK₁_meas]
    have hpre_eq :
        (boostFn isAxis2 η') ⁻¹' {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} =
          {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_iff_not, mass3_boost]
      constructor
      · rintro ⟨hk'0, hm1, hm2⟩
        have hmk : 0 < mink3 (boostFn isAxis2 η' k) (boostFn isAxis2 η' k) := by
          have hmk_pos_mass : 0 < mass3 k := lt_of_lt_of_le hm hm1
          have hsq : 0 < mass3 k ^ 2 := by positivity
          have hnn : 0 ≤ k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by
            by_contra hlt; push Not at hlt
            have h0 : mass3 k = 0 := Real.sqrt_eq_zero_of_nonpos hlt.le
            linarith
          have : k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) = mass3 k ^ 2 := (Real.sq_sqrt hnn).symm
          rw [mink3_boost_both]; unfold mink3; linarith
        have hk0 : 0 < k.2.2 := by
          have := boost_forward_timelike isAxis2 (-η') (boostFn isAxis2 η' k) hk'0 hmk
          rwa [boostFn_cancel_neg] at this
        exact ⟨hk0, hm1, hm2⟩
      · rintro ⟨hk0, hm1, hm2⟩
        have hmk : 0 < mink3 k k := by
          have hmk_pos_mass : 0 < mass3 k := lt_of_lt_of_le hm hm1
          have hsq : 0 < mass3 k ^ 2 := by positivity
          have hnn : 0 ≤ k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by
            by_contra hlt; push Not at hlt
            have h0 : mass3 k = 0 := Real.sqrt_eq_zero_of_nonpos hlt.le
            linarith
          have : k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) = mass3 k ^ 2 := (Real.sq_sqrt hnn).symm
          unfold mink3; linarith
        exact ⟨boost_forward_timelike isAxis2 η' k hk0 hmk, hm1, hm2⟩
    rw [hpre_eq]
    exact hψ
  have hbvec_K₁ : ∀ j : Fin r, bvec j ∈ K₁ := fun j =>
    bvec_mem_K1 m hm Φ T hT conjS hconj hlin hbound hvac_norm hshift hdense
      U hU_iso hU_zero hU_add hU_cont hU_Φ E μ hE_inner hE_norm hE_inter hE_U
      hμ_spec hμ_cone hμ_vac (U_l j) (lam_l j) ⟨(hLet j).2.1, (hLet j).2.2.1⟩
      (fh_l j) (c_l j) (d_l j) (hLet j).2.2.2.1 (hLet j).2.2.2.2.1
      (fun k hk => ((hLet j).2.2.2.2.2.1 k hk).1) (hLet j).2.2.2.2.2.2.1
  -- Key local step: for ANY η₀ : ℝ, there exists ε₀ > 0 such that for ALL |ε| ≤ ε₀,
  -- B ε (W r (fun j => B η₀ (bvec j))) = W r (fun j => B ε (B η₀ (bvec j)))!
  have hLocal : ∀ η₀ : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| ≤ ε₀ →
      B ε (W r (fun j => B η₀ (bvec j))) = W r (fun j => B ε (B η₀ (bvec j))) := by
    intro η₀
    let U_0 : Fin r → List (SchwartzMap X3 ℂ) := fun j => (U_l j).map (L_b η₀)
    let g_0 : Fin r → X3 → ℂ := fun j k => fh_l j (boostFn isAxis2 (-η₀) k)
    let O_0 : Fin r → Set X3 := fun j => (boostCLE isAxis2 (-η₀)) ⁻¹' openBox3 (c_l j) (d_l j)
    have hU0_cs : ∀ j, ∀ f ∈ U_0 j, HasCompactSupport (f : X3 → ℂ) := by
      intro j f hf
      rcases List.mem_map.mp hf with ⟨f₀, hf₀, rfl⟩
      have hfun : (L_b η₀ f₀ : X3 → ℂ) = (f₀ : X3 → ℂ) ∘ (boostCLE isAxis2 (-η₀)).toHomeomorph :=
        funext (hL_b η₀ f₀)
      rw [hfun]
      exact ((hLet j).1 f₀ hf₀).comp_homeomorph (boostCLE isAxis2 (-η₀)).toHomeomorph
    have hg0_diff : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (g_0 j) := fun j =>
      (hLet j).2.2.2.1.comp (boostCLE isAxis2 (-η₀)).contDiff
    have hfh_cs : ∀ j, HasCompactSupport (fh_l j) := fun j =>
      (isCompact_Icc_X3 (c_l j) (d_l j)).of_isClosed_subset (isClosed_tsupport _)
        ((hLet j).2.2.2.2.1.trans (openBox3_subset_Icc _ _))
    have hg0_cs : ∀ j, HasCompactSupport (g_0 j) := fun j =>
      (hfh_cs j).comp_homeomorph (boostCLE isAxis2 (-η₀)).toHomeomorph
    have hO0_open : ∀ j, IsOpen (O_0 j) := fun j =>
      (isOpen_openBox3 _ _).preimage (boostCLE isAxis2 (-η₀)).continuous
    have hO0_sub : ∀ j, tsupport (g_0 j) ⊆ O_0 j := fun j => by
      have hsub : tsupport (g_0 j) ⊆ (boostCLE isAxis2 (-η₀)) ⁻¹' tsupport (fh_l j) :=
        closure_minimal (fun k hk => subset_tsupport _ (show fh_l j (boostCLE isAxis2 (-η₀) k) ≠ 0 from hk))
          ((isClosed_tsupport _).preimage (boostCLE isAxis2 (-η₀)).continuous)
      exact hsub.trans (Set.preimage_mono (hLet j).2.2.2.2.1)
    have hO0_cone : ∀ j, ∀ k ∈ O_0 j, 0 < k.2.2 ∧ α ^ 2 < mink3 k k ∧ mink3 k k < β ^ 2 := by
      intro j k hk
      have hk' : boostFn isAxis2 (-η₀) k ∈ Set.Icc (c_l j) (d_l j) :=
        openBox3_subset_Icc _ _ hk
      have hc' := (hLet j).2.2.2.2.2.1 _ hk'
      have hmk : mink3 k k = mink3 (boostFn isAxis2 (-η₀) k) (boostFn isAxis2 (-η₀) k) :=
        (mink3_boost_both isAxis2 (-η₀) k k).symm
      have hmk_pos : 0 < mink3 (boostFn isAxis2 (-η₀) k) (boostFn isAxis2 (-η₀) k) := by
        nlinarith [hc'.2.1]
      have hk0 : 0 < k.2.2 := by
        have := boost_forward_timelike isAxis2 η₀ (boostFn isAxis2 (-η₀) k) hc'.1 hmk_pos
        rwa [boostFn_neg_cancel] at this
      exact ⟨hk0, by rw [hmk]; exact hc'.2.1, by rw [hmk]; exact hc'.2.2⟩
    have hO0_mass : ∀ j, ∀ ψ : H, μ ψ {k | k ∈ O_0 j ∧ mass3 k ≠ lam_l j} = 0 := by
      intro j ψ
      have hψ_eq : ψ = B η₀ (B (-η₀) ψ) := by
        rw [← hB_add, add_neg_cancel, hB_zero]; rfl
      have hmeas_set : MeasurableSet {k : X3 | k ∈ O_0 j ∧ mass3 k ≠ lam_l j} := by
        have hcm : Continuous mass3 := by unfold mass3; fun_prop
        exact (hO0_open j).measurableSet.inter (isOpen_ne.preimage hcm).measurableSet
      have hmeas_b : Measurable (boostFn isAxis2 η₀) := (boostCLE isAxis2 η₀).continuous.measurable
      conv_lhs => rw [hψ_eq]
      rw [hB_μ η₀ (B (-η₀) ψ), Measure.map_apply hmeas_b hmeas_set]
      refine MeasureTheory.measure_mono_null (fun k hk => ?_)
        ((hLet j).2.2.2.2.2.2.1 (B (-η₀) ψ))
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, O_0, boostCLE_apply, boostFn_cancel_neg,
        mass3_boost] at hk
      exact ⟨openBox3_subset_Icc _ _ hk.1, hk.2⟩
    -- Pairwise disjoint shell velocities for g_0
    have hsep_shell : ∀ i j : Fin r, i ≠ j →
        ∀ k ∈ tsupport (g_0 i), ∀ l_k ∈ tsupport (g_0 j),
          mass3 k = lam_l i → mass3 l_k = lam_l j → vel3 (lam_l i) k ≠ vel3 (lam_l j) l_k := by
      intro i j hij k hk l_k hl hmk hml
      have hk_O : k ∈ O_0 i := hO0_sub i hk
      have hl_O : l_k ∈ O_0 j := hO0_sub j hl
      have hk_box : boostFn isAxis2 (-η₀) k ∈ Set.Icc (c_l i) (d_l i) :=
        openBox3_subset_Icc _ _ hk_O
      have hl_box : boostFn isAxis2 (-η₀) l_k ∈ Set.Icc (c_l j) (d_l j) :=
        openBox3_subset_Icc _ _ hl_O
      have hki_pos : 0 < lam_l i := lt_of_lt_of_le hm (hLet i).2.1
      have hlj_pos : 0 < lam_l j := lt_of_lt_of_le hm (hLet j).2.1
      have hvel_k' := (hLet i).2.2.2.2.2.2.2 _ hk_box
      have hvel_l' := (hLet j).2.2.2.2.2.2.2 _ hl_box
      have hSl := hsep i j hij _ hvel_k' _ hvel_l'
      have hvel_ne' : vel3 (lam_l i) (boostFn isAxis2 (-η₀) k) ≠
          vel3 (lam_l j) (boostFn isAxis2 (-η₀) l_k) := by
        intro heq
        have h1 : (vel3 (lam_l i) (boostFn isAxis2 (-η₀) k)).1 =
            (vel3 (lam_l j) (boostFn isAxis2 (-η₀) l_k)).1 := congrArg Prod.fst heq
        have h2 : (vel3 (lam_l i) (boostFn isAxis2 (-η₀) k)).2 =
            (vel3 (lam_l j) (boostFn isAxis2 (-η₀) l_k)).2 := congrArg Prod.snd heq
        simp [h1, h2] at hSl
      have hk'_0 := ((hLet i).2.2.2.2.2.1 _ hk_box).1
      have hl'_0 := ((hLet j).2.2.2.2.2.1 _ hl_box).1
      have hk'_mk : 0 < mink3 (boostFn isAxis2 (-η₀) k) (boostFn isAxis2 (-η₀) k) := by
        nlinarith [((hLet i).2.2.2.2.2.1 _ hk_box).2.1]
      have hl'_mk : 0 < mink3 (boostFn isAxis2 (-η₀) l_k) (boostFn isAxis2 (-η₀) l_k) := by
        nlinarith [((hLet j).2.2.2.2.2.1 _ hl_box).2.1]
      rw [vel3_eq_div_e_on_shell hki_pos hk'_0 (by rw [mass3_boost, hmk]),
        vel3_eq_div_e_on_shell hlj_pos hl'_0 (by rw [mass3_boost, hml])] at hvel_ne'
      have hboost_ne := boost_distinct_shell_vel isAxis2 η₀
        (boostFn isAxis2 (-η₀) k) (boostFn isAxis2 (-η₀) l_k)
        hk'_0 hk'_mk hl'_0 hl'_mk hvel_ne'
      rw [boostFn_neg_cancel, boostFn_neg_cancel] at hboost_ne
      rw [vel3_eq_div_e_on_shell hki_pos (hO0_cone i k hk_O).1 hmk,
        vel3_eq_div_e_on_shell hlj_pos (hO0_cone j l_k hl_O).1 hml]
      exact hboost_ne
    -- Apply Lemma 14.1 (cut_around_shell) to decompose each g_0 j
    obtain ⟨M_cut, fh_cut, c_cut, d_cut, lo_cut, hi_cut, hfh_c_diff, hfh_c_supp, hcd_c_O,
      hvel_c_box, hsum_c_shell, hfh_c_sub_g, hsep_cut⟩ :=
      cut_around_shell m r lam_l (fun j => ⟨(hLet j).2.1, (hLet j).2.2.1⟩) hm g_0 O_0
        hg0_diff hg0_cs hO0_open hO0_sub hsep_shell
    let b_cut : ∀ j : Fin r, Fin (M_cut j) → H := fun j p =>
      ∫ x : X3, (∫ k : X3, fh_cut j p k * ph3 (-(mink3 k x)) ∂volume) •
        Φ ((U_0 j).map (T x)) ∂volume
    -- By Lemma 14.0 (prefix_shell_annihilation with L = []), ∑ p, b_cut j p = B η₀ (bvec j)!
    have hsum_bcut : ∀ j : Fin r, (∑ p : Fin (M_cut j), b_cut j p) = B η₀ (bvec j) := by
      intro j
      rw [single_letter_boost_cov isAxis2 Φ T hT hlin hbound B L_b hL_b hB_Φ
        (U_l j) (fh_l j) (hLet j).2.2.2.1 (hfh_cs j) η₀]
      have hInt_cut : ∀ p : Fin (M_cut j), Integrable
          (fun x : X3 => (∫ k : X3, fh_cut j p k * ph3 (-(mink3 k x)) ∂volume) •
            Φ ((U_0 j).map (T x))) volume := by
        intro p
        have hcs_p : HasCompactSupport (fh_cut j p) :=
          (isCompact_Icc_X3 _ _).of_isClosed_subset (isClosed_tsupport _)
            ((hfh_c_supp j p).trans (openBox3_subset_Icc _ _))
        obtain ⟨Sp, _, _, hSp, _⟩ := exists_schwartz_packet3 (fh_cut j p) (hfh_c_diff j p) hcs_p
        have h11B := sec5_step11B_translated_strings_continuous_polynomial_growth_proof
          Φ T hT hlin hbound 1 (fun _ : Fin 1 => U_0 j)
        have hcont_p : Continuous (fun x : X3 => Φ ((U_0 j).map (T x))) := by
          have hE : (fun x : X3 => Φ ((U_0 j).map (T x))) =
              (fun y : Fin 1 → X3 => Φ (List.ofFn (fun _ : Fin 1 => (U_0 j).map (T (y 0)))).flatten) ∘
              (fun x : X3 => fun _ : Fin 1 => x) := by ext x; simp [List.ofFn_succ]
          rw [hE]; exact h11B.1.comp (continuous_pi fun _ => continuous_id)
        have hgrow_p : ∃ (C : ℝ) (N : ℕ), ∀ x : X3, ‖Φ ((U_0 j).map (T x))‖ ≤ C * (1 + ‖x‖) ^ N := by
          obtain ⟨C, N, hCN⟩ := h11B.2
          refine ⟨C, N, fun x => ?_⟩
          have hn : ‖(fun _ : Fin 1 => x)‖ = ‖x‖ := by
            apply le_antisymm
            · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun _ => le_rfl
            · exact norm_le_pi_norm (fun _ : Fin 1 => x) 0
          simpa [List.ofFn_succ, hn] using hCN (fun _ : Fin 1 => x)
        refine (integrable_schwartz_smul3 Sp _ hcont_p hgrow_p).congr
          (Filter.Eventually.of_forall fun x => ?_)
        dsimp only; rw [hSp x]
      have hInt_g0 : Integrable
          (fun x : X3 => (∫ k : X3, g_0 j k * ph3 (-(mink3 k x)) ∂volume) •
            Φ ((U_0 j).map (T x))) volume := by
        obtain ⟨Sg, _, _, hSg, _⟩ := exists_schwartz_packet3 (g_0 j) (hg0_diff j) (hg0_cs j)
        have h11B := sec5_step11B_translated_strings_continuous_polynomial_growth_proof
          Φ T hT hlin hbound 1 (fun _ : Fin 1 => U_0 j)
        have hcont_g : Continuous (fun x : X3 => Φ ((U_0 j).map (T x))) := by
          have hE : (fun x : X3 => Φ ((U_0 j).map (T x))) =
              (fun y : Fin 1 → X3 => Φ (List.ofFn (fun _ : Fin 1 => (U_0 j).map (T (y 0)))).flatten) ∘
              (fun x : X3 => fun _ : Fin 1 => x) := by ext x; simp [List.ofFn_succ]
          rw [hE]; exact h11B.1.comp (continuous_pi fun _ => continuous_id)
        have hgrow_g : ∃ (C : ℝ) (N : ℕ), ∀ x : X3, ‖Φ ((U_0 j).map (T x))‖ ≤ C * (1 + ‖x‖) ^ N := by
          obtain ⟨C, N, hCN⟩ := h11B.2
          refine ⟨C, N, fun x => ?_⟩
          have hn : ‖(fun _ : Fin 1 => x)‖ = ‖x‖ := by
            apply le_antisymm
            · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun _ => le_rfl
            · exact norm_le_pi_norm (fun _ : Fin 1 => x) 0
          simpa [List.ofFn_succ, hn] using hCN (fun _ : Fin 1 => x)
        refine (integrable_schwartz_smul3 Sg _ hcont_g hgrow_g).congr
          (Filter.Eventually.of_forall fun x => ?_)
        dsimp only; rw [hSg x]
      refine sub_eq_zero.mp ?_
      rw [← integral_finsetSum _ fun p _ => hInt_cut p,
        ← integral_sub (integrable_finsetSum _ fun p _ => hInt_cut p) hInt_g0]
      let F_diff : X3 → ℂ := fun k => (∑ p : Fin (M_cut j), fh_cut j p k) - g_0 j k
      have hFd_diff : ContDiff ℝ (⊤ : ℕ∞) F_diff := by
        have hsum_diff : ∀ s : Finset (Fin (M_cut j)),
            ContDiff ℝ (⊤ : ℕ∞) (fun k => ∑ p ∈ s, fh_cut j p k) := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using contDiff_const
          | @insert p s hps ih =>
            have heq : (fun k => ∑ q ∈ insert p s, fh_cut j q k) =
                fun k => fh_cut j p k + ∑ q ∈ s, fh_cut j q k := by
              ext k; exact Finset.sum_insert hps
            rw [heq]; exact (hfh_c_diff j p).add ih
        exact (hsum_diff Finset.univ).sub (hg0_diff j)
      have hFd_sub_g : tsupport F_diff ⊆ tsupport (g_0 j) := by
        refine closure_minimal (fun k hk => ?_) (isClosed_tsupport _)
        by_contra hnot
        apply hk
        simp only [F_diff, image_eq_zero_of_notMem_tsupport hnot, sub_zero]
        refine Finset.sum_eq_zero fun p _ => ?_
        exact image_eq_zero_of_notMem_tsupport (fun hmem => hnot (hfh_c_sub_g j p hmem))
      have hFd_cs : HasCompactSupport F_diff :=
        (hg0_cs j).of_isClosed_subset (isClosed_tsupport _) hFd_sub_g
      have hFd_ae : ∀ᵐ k ∂(μ (Φ (U_0 j))), F_diff k = 0 := by
        rw [MeasureTheory.ae_iff]
        refine MeasureTheory.measure_mono_null (fun k hk => ?_) (hO0_mass j (Φ (U_0 j)))
        have hk_g : k ∈ tsupport (g_0 j) := by
          by_contra hnot
          exact hk (image_eq_zero_of_notMem_tsupport (fun hmem => hnot (hFd_sub_g hmem)))
        refine ⟨hO0_sub j hk_g, fun hm_eq => hk ?_⟩
        dsimp only [F_diff]
        rw [hsum_c_shell j k hk_g hm_eq, sub_self]
      have hrew_diff : ∀ x : X3,
          (∑ p : Fin (M_cut j), (∫ k : X3, fh_cut j p k * ph3 (-(mink3 k x)) ∂volume) •
              Φ ((U_0 j).map (T x))) -
            (∫ k : X3, g_0 j k * ph3 (-(mink3 k x)) ∂volume) • Φ ((U_0 j).map (T x)) =
          (∫ k : X3, F_diff k * ph3 (-(mink3 k x)) ∂volume) • Φ ([] ++ (U_0 j).map (T x)) := by
        intro x
        rw [← Finset.sum_smul, ← sub_smul, List.nil_append]
        congr 1
        have hInt_k_cut : ∀ p : Fin (M_cut j), Integrable (fun k : X3 => fh_cut j p k * ph3 (-(mink3 k x))) volume := by
          intro p
          have hcs_p : HasCompactSupport (fun k : X3 => fh_cut j p k * ph3 (-(mink3 k x))) :=
            (isCompact_Icc_X3 _ _).of_isClosed_subset (isClosed_tsupport _)
              ((closure_mono (Function.support_mul_subset_left _ _)).trans
                ((hfh_c_supp j p).trans (openBox3_subset_Icc _ _)))
          exact ((hfh_c_diff j p).continuous.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (by unfold mink3; fun_prop))))).integrable_of_hasCompactSupport hcs_p
        have hInt_k_g : Integrable (fun k : X3 => g_0 j k * ph3 (-(mink3 k x))) volume := by
          have hcs_g : HasCompactSupport (fun k : X3 => g_0 j k * ph3 (-(mink3 k x))) :=
            (hg0_cs j).of_isClosed_subset (isClosed_tsupport _)
              (closure_mono (Function.support_mul_subset_left _ _))
          exact ((hg0_diff j).continuous.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (by unfold mink3; fun_prop))))).integrable_of_hasCompactSupport hcs_g
        rw [← integral_finsetSum _ fun p _ => hInt_k_cut p,
          ← integral_sub (integrable_finsetSum _ fun p _ => hInt_k_cut p) hInt_k_g]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        dsimp only [F_diff]; rw [← Finset.sum_mul, sub_mul]
      simp_rw [hrew_diff]
      exact prefix_shell_annihilation m hm Φ T hT conjS hconj hlin hbound hvac_norm hshift hdense
        U hU_iso hU_zero hU_add hU_cont hU_Φ μ hμ_spec hμ_cone hμ_vac F_diff hFd_diff hFd_cs
        [] (U_0 j) hFd_ae
    -- For every multi-index p : ∀ j : Fin r, Fin (M_cut j), apply small_boost_string_diff_decay
    let PIdx : Type := ∀ j : Fin r, Fin (M_cut j)
    have hSmall_each : ∀ p : PIdx, ∃ εp : ℝ, 0 < εp ∧ ∀ ε : ℝ, |ε| ≤ εp →
        B ε (W r (fun j => b_cut j (p j))) = W r (fun j => B ε (b_cut j (p j))) := by
      intro p
      have hLet_p : ∀ j : Fin r,
          (∀ f ∈ U_0 j, HasCompactSupport (f : X3 → ℂ)) ∧
          m ≤ lam_l j ∧ lam_l j < 2 * m ∧
          ContDiff ℝ (⊤ : ℕ∞) (fh_cut j (p j)) ∧
          tsupport (fh_cut j (p j)) ⊆ openBox3 (c_cut j (p j)) (d_cut j (p j)) ∧
          (∀ k ∈ Set.Icc (c_cut j (p j)) (d_cut j (p j)),
            0 < k.2.2 ∧ α ^ 2 < mink3 k k ∧ mink3 k k < β ^ 2) ∧
          (∀ ψ, μ ψ {k | k ∈ Set.Icc (c_cut j (p j)) (d_cut j (p j)) ∧ mass3 k ≠ lam_l j} = 0) ∧
          (∀ k ∈ Set.Icc (c_cut j (p j)) (d_cut j (p j)),
            ((vel3 (lam_l j) k).1, (vel3 (lam_l j) k).2, (1 : ℝ)) ∈
              Set.Icc (lo_cut j (p j)) (hi_cut j (p j))) := fun j =>
        ⟨hU0_cs j, (hLet j).2.1, (hLet j).2.2.1, hfh_c_diff j (p j), hfh_c_supp j (p j),
          fun k hk => hO0_cone j k (hcd_c_O j (p j) hk),
          fun ψ => MeasureTheory.measure_mono_null
            (show {k : X3 | k ∈ Set.Icc (c_cut j (p j)) (d_cut j (p j)) ∧ mass3 k ≠ lam_l j} ⊆
                {k : X3 | k ∈ O_0 j ∧ mass3 k ≠ lam_l j} from
              fun k hk => ⟨hcd_c_O j (p j) hk.1, hk.2⟩) (hO0_mass j ψ),
          hvel_c_box j (p j)⟩
      obtain ⟨εp, hεp_pos, hεp_spec⟩ := small_boost_string_diff_decay isAxis2 m hm Φ T hT conjS hconj
        hlin hbound hvac_norm hshift hdense hloc U hU_iso hU_zero hU_add hU_cont hU_Φ
        B L_b hL_b hB_Φ μ hμ_spec hμ_cone hμ_vac r α β U_0 lam_l
        (fun j => fh_cut j (p j)) (fun j => c_cut j (p j)) (fun j => d_cut j (p j))
        (fun j => lo_cut j (p j)) (fun j => hi_cut j (p j))
        hU0_cs (fun j => (hLet j).2.1) (fun j => hfh_c_diff j (p j))
        (fun j => hfh_c_supp j (p j)) (fun j => (hLet_p j).2.2.2.2.2.1)
        (fun j => (hLet_p j).2.2.2.2.2.2.1) (fun j => hvel_c_box j (p j))
        (fun i j hij => hsep_cut i j hij (p i) (p j))
      refine ⟨εp, hεp_pos, fun ε hε => ?_⟩
      obtain ⟨hsupp_ε, hU_ε_cs, C_ε, hC_ε⟩ := hεp_spec ε hε
      let U_ε : Fin r → List (SchwartzMap X3 ℂ) := fun j => (U_0 j).map (L_b ε)
      let fh_ε : Fin r → X3 → ℂ := fun j k => fh_cut j (p j) (boostFn isAxis2 (-ε) k)
      have hLet_ε : ∀ j : Fin r,
          (∀ f ∈ U_ε j, HasCompactSupport (f : X3 → ℂ)) ∧
          m ≤ lam_l j ∧ lam_l j < 2 * m ∧
          ContDiff ℝ (⊤ : ℕ∞) (fh_ε j) ∧
          tsupport (fh_ε j) ⊆ openBox3 (c_cut j (p j)) (d_cut j (p j)) ∧
          (∀ k ∈ Set.Icc (c_cut j (p j)) (d_cut j (p j)),
            0 < k.2.2 ∧ α ^ 2 < mink3 k k ∧ mink3 k k < β ^ 2) ∧
          (∀ ψ, μ ψ {k | k ∈ Set.Icc (c_cut j (p j)) (d_cut j (p j)) ∧ mass3 k ≠ lam_l j} = 0) ∧
          (∀ k ∈ Set.Icc (c_cut j (p j)) (d_cut j (p j)),
            ((vel3 (lam_l j) k).1, (vel3 (lam_l j) k).2, (1 : ℝ)) ∈
              Set.Icc (lo_cut j (p j)) (hi_cut j (p j))) := fun j =>
        ⟨hU_ε_cs j, (hLet j).2.1, (hLet j).2.2.1,
          (hfh_c_diff j (p j)).comp (boostCLE isAxis2 (-ε)).contDiff,
          hsupp_ε j, (hLet_p j).2.2.2.2.2.1, (hLet_p j).2.2.2.2.2.2.1, hvel_c_box j (p j)⟩
      have hlim1 := hW_lim r α β hα hαm hαβ hβα U_0 lam_l (fun j => fh_cut j (p j))
        (fun j => c_cut j (p j)) (fun j => d_cut j (p j))
        (fun j => lo_cut j (p j)) (fun j => hi_cut j (p j)) hLet_p
        (fun i j hij => hsep_cut i j hij (p i) (p j))
      have hlim2 := hW_lim r α β hα hαm hαβ hβα U_ε lam_l fh_ε
        (fun j => c_cut j (p j)) (fun j => d_cut j (p j))
        (fun j => lo_cut j (p j)) (fun j => hi_cut j (p j)) hLet_ε
        (fun i j hij => hsep_cut i j hij (p i) (p j))
      have hlim1_B := ((B ε).continuous.tendsto _).comp hlim1
      have hdiff_zero : Filter.Tendsto
          (fun t : ℝ =>
            B ε (∫ x : Fin r → X3,
              (∏ j : Fin r, ∫ k : X3,
                fh_cut j (p j) k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
                Φ (List.ofFn (fun j : Fin r => (U_0 j).map (T (x j)))).flatten ∂volume) -
            (∫ x : Fin r → X3,
              (∏ j : Fin r, ∫ k : X3,
                fh_ε j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
                Φ (List.ofFn (fun j : Fin r => (U_ε j).map (T (x j)))).flatten ∂volume))
          l (nhds 0) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        have hC_nn : 0 ≤ max C_ε 0 := le_max_right _ _
        let R_t : ℝ := max C_ε 0 / δ + 1
        have hev : ∀ᶠ t : ℝ in l, R_t ≤ |t| := by
          rcases hl with rfl | rfl
          · filter_upwards [Filter.eventually_ge_atTop R_t] with t ht
            exact ht.trans (le_abs_self t)
          · filter_upwards [Filter.eventually_le_atBot (-R_t)] with t ht
            have : R_t ≤ -t := by linarith
            exact this.trans (neg_le_abs t)
        filter_upwards [hev] with t ht
        rw [dist_zero_right]
        have h1 :
            ‖B ε (∫ x : Fin r → X3,
                (∏ j : Fin r, ∫ k : X3,
                  fh_cut j (p j) k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
                  Φ (List.ofFn (fun j : Fin r => (U_0 j).map (T (x j)))).flatten ∂volume) -
              (∫ x : Fin r → X3,
                (∏ j : Fin r, ∫ k : X3,
                  fh_ε j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
                  Φ (List.ofFn (fun j : Fin r => (U_ε j).map (T (x j)))).flatten ∂volume)‖ ≤
              max C_ε 0 / (1 + |t|) ^ 2 :=
          (hC_ε t).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
        have hden : 1 + |t| ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
        have h2 : max C_ε 0 / (1 + |t|) ^ 2 ≤ max C_ε 0 / (1 + |t|) :=
          div_le_div_of_nonneg_left hC_nn (by positivity) hden
        have h3 : max C_ε 0 / (1 + |t|) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have h1t : R_t < 1 + |t| := by linarith
          have hmul : (max C_ε 0 / δ) * δ = max C_ε 0 := div_mul_cancel₀ _ hδ.ne'
          nlinarith [show (max C_ε 0 / δ + 1) * δ = max C_ε 0 + δ by rw [add_mul, hmul, one_mul]]
        linarith
      have hsub_lim := hlim1_B.sub hlim2
      have heq_lim : B ε (W r (fun j => b_cut j (p j))) -
          W r (fun j => ∫ x : X3, (∫ k : X3, fh_ε j k * ph3 (-(mink3 k x)) ∂volume) •
            Φ ((U_ε j).map (T x)) ∂volume) = 0 := by
        have : l.NeBot := by rcases hl with rfl | rfl <;> infer_instance
        exact tendsto_nhds_unique hsub_lim hdiff_zero
      rw [sub_eq_zero] at heq_lim
      rw [heq_lim]
      congr 1
      ext j
      have hcs_p : HasCompactSupport (fh_cut j (p j)) :=
        (isCompact_Icc_X3 _ _).of_isClosed_subset (isClosed_tsupport _)
          ((hfh_c_supp j (p j)).trans (openBox3_subset_Icc _ _))
      exact (single_letter_boost_cov isAxis2 Φ T hT hlin hbound B L_b hL_b hB_Φ
        (U_0 j) (fh_cut j (p j)) (hfh_c_diff j (p j)) hcs_p ε).symm
    choose εp hεp_pos hεp_eq using hSmall_each
    by_cases hP_ne : Nonempty PIdx
    · have : Nonempty PIdx := hP_ne
      obtain ⟨p₀, _, hp₀⟩ := Finset.exists_min_image Finset.univ εp Finset.univ_nonempty
      refine ⟨εp p₀, hεp_pos p₀, fun ε hε => ?_⟩
      -- Expand W r (fun j => B η₀ (bvec j)) = ∑ p : PIdx, W r (fun j => b_cut j (p j)) by multilinearity
      have hexp1 : W r (fun j => B η₀ (bvec j)) = ∑ p : PIdx, W r (fun j => b_cut j (p j)) := by
        have hrew : (fun j => B η₀ (bvec j)) = fun j => ∑ q : Fin (M_cut j), b_cut j q :=
          funext fun j => (hsum_bcut j).symm
        rw [hrew, MultilinearMap.map_sum_finset]
        rfl
      have hexp2 : W r (fun j => B ε (B η₀ (bvec j))) =
          ∑ p : PIdx, W r (fun j => B ε (b_cut j (p j))) := by
        have hrew : (fun j => B ε (B η₀ (bvec j))) =
            fun j => ∑ q : Fin (M_cut j), B ε (b_cut j q) :=
          funext fun j => by rw [← hsum_bcut j, map_sum]
        rw [hrew, MultilinearMap.map_sum_finset]
        rfl
      rw [hexp1, map_sum, hexp2]
      refine Finset.sum_congr rfl fun p _ => hεp_eq p ε (hε.trans (hp₀ p (Finset.mem_univ _)))
    · -- Some M_cut j = 0, so ∑ p : Fin 0, b_cut j p = 0 ⇒ B η₀ (bvec j) = 0 ⇒ both sides = 0!
      have hexists_zero : ∃ j : Fin r, IsEmpty (Fin (M_cut j)) := by
        by_contra hall
        push Not at hall
        have : ∀ j, Nonempty (Fin (M_cut j)) := hall
        exact hP_ne ⟨fun j => Classical.arbitrary _⟩
      obtain ⟨j₀, hj₀_empty⟩ := hexists_zero
      have hzero_j : B η₀ (bvec j₀) = 0 := by
        rw [← hsum_bcut j₀]
        have : (Finset.univ : Finset (Fin (M_cut j₀))) = ∅ := Finset.univ_eq_empty
        rw [this, Finset.sum_empty]
      refine ⟨1, one_pos, fun ε _ => ?_⟩
      have h1 : W r (fun j => B η₀ (bvec j)) = 0 :=
        (W r).map_coord_zero j₀ hzero_j
      have h2 : W r (fun j => B ε (B η₀ (bvec j))) = 0 :=
        (W r).map_coord_zero j₀ (by rw [hzero_j, map_zero])
      rw [h1, map_zero, h2]
  -- Closed-and-open connectedness argument on ℝ!
  let Good : Set ℝ := {η' : ℝ | B η' (W r bvec) = W r (fun j => B η' (bvec j))}
  have hGood_closed : IsClosed Good :=
    isClosed_eq (hB_cont (W r bvec))
      (continuous_W_comp_boost K₁ hK₁_sub B hB_iso hB_cont hB_K₁ W hW_inner r bvec hbvec_K₁)
  have hGood_open : IsOpen Good := by
    rw [Metric.isOpen_iff]
    intro η₀ hη₀
    obtain ⟨ε₀, hε₀_pos, hε₀⟩ := hLocal η₀
    refine ⟨ε₀, hε₀_pos, fun η' hη' => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hη'
    change B η' (W r bvec) = W r (fun j => B η' (bvec j))
    have hsplit : η' = (η' - η₀) + η₀ := by ring
    rw [hsplit, hB_add, hη₀, hε₀ (η' - η₀) hη'.le]
    congr 1
    ext j
    rw [← hB_add]
  have h0_mem : (0 : ℝ) ∈ Good := by
    change B 0 (W r bvec) = W r (fun j => B 0 (bvec j))
    simp [hB_zero]
  have hGood_univ : Good = Set.univ :=
    isClopen_iff.mp ⟨hGood_closed, hGood_open⟩ |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0_mem⟩)
  have hmem : η ∈ Good := by rw [hGood_univ]; trivial
  exact hmem

/-! ### Part 6: Tensor Norm Bound, Density Extension to `K₁^r`, and Final Theorem 14 -/

private lemma W_tensor_approx_bound
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K₁ : Set H) (W : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H)
    (hW_inner : ∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H),
      (∀ i, ψ i ∈ K₁) → (∀ j, φ j ∈ K₁) →
      @inner ℂ H _ (W r ψ) (W s φ) =
        if h : r = s then
          ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ σ i))
        else 0)
    (r M : ℕ) (ψ : Fin r → H) (hψ : ∀ i, ψ i ∈ K₁)
    (coef : Fin M → ℂ) (bvec : Fin M → Fin r → H) (hbvec : ∀ γ i, bvec γ i ∈ K₁) :
    let normSq : ℝ :=
      ((∏ i : Fin r, @inner ℂ H _ (ψ i) (ψ i)) -
       (∑ γ : Fin M, coef γ * ∏ i : Fin r, @inner ℂ H _ (ψ i) (bvec γ i)) -
       (∑ γ : Fin M, star (coef γ) * ∏ i : Fin r, @inner ℂ H _ (bvec γ i) (ψ i)) +
       (∑ γ₁ : Fin M, ∑ γ₂ : Fin M,
         star (coef γ₁) * coef γ₂ * ∏ i : Fin r, @inner ℂ H _ (bvec γ₁ i) (bvec γ₂ i))).re
    ‖W r ψ - ∑ γ : Fin M, coef γ • W r (bvec γ)‖ ^ 2 ≤ (Nat.factorial r : ℝ) * normSq := by
  intro normSq
  classical
  -- Pack index type Option (Fin M): none ↦ (1, ψ), some γ ↦ (-coef γ, bvec γ)
  let c_all : Option (Fin M) → ℂ := fun o => match o with | none => 1 | some γ => -coef γ
  let v_all : Option (Fin M) → Fin r → H := fun o => match o with | none => ψ | some γ => bvec γ
  have hv_K₁ : ∀ o i, v_all o i ∈ K₁ := fun o i => by cases o <;> simp [v_all, hψ, hbvec]
  -- Finite-dimensional span V of all vectors v_all o i
  let finSet : Finset H :=
    Finset.univ.image (fun p : Option (Fin M) × Fin r => v_all p.1 p.2)
  let V : Submodule ℂ H := Submodule.span ℂ (finSet : Set H)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ finSet.finite_toSet
  let e := stdOrthonormalBasis ℂ V
  have hsum_comm3 : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℂ),
      (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
    intro α β γ _ _ _ F
    calc (∑ a, ∑ b, ∑ c, F a b c)
        = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm
  let d : ℕ := Module.finrank ℂ V
  have hv_memV : ∀ o i, v_all o i ∈ V := fun o i =>
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(o, i), Finset.mem_univ _, rfl⟩))
  let vV : Option (Fin M) → Fin r → V := fun o i => ⟨v_all o i, hv_memV o i⟩
  let A : Option (Fin M) → Fin r → Fin d → ℂ := fun o i a => @inner ℂ V _ (e a) (vV o i)
  have hinner_expand : ∀ (o₁ o₂ : Option (Fin M)) (i j : Fin r),
      @inner ℂ H _ (v_all o₁ i) (v_all o₂ j) = ∑ a : Fin d, star (A o₁ i a) * A o₂ j a := by
    intro o₁ o₂ i j
    have h1 : @inner ℂ H _ (v_all o₁ i) (v_all o₂ j) = @inner ℂ V _ (vV o₁ i) (vV o₂ j) := rfl
    rw [h1, ← e.sum_inner_mul_inner (vV o₁ i) (vV o₂ j)]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [A]
    rw [Complex.star_def, inner_conj_symm]
  -- Tensor coordinate vector X : (Fin r → Fin d) → ℂ
  let X : (Fin r → Fin d) → ℂ := fun f => ∑ o : Option (Fin M), c_all o * ∏ i : Fin r, A o i (f i)
  have hprod_expand : ∀ (o₁ o₂ : Option (Fin M)) (σ : Equiv.Perm (Fin r)),
      (∏ i : Fin r, @inner ℂ H _ (v_all o₁ i) (v_all o₂ (σ i))) =
        ∑ f : Fin r → Fin d,
          (∏ i : Fin r, star (A o₁ i (f i))) * (∏ i : Fin r, A o₂ (σ i) (f i)) := by
    intro o₁ o₂ σ
    simp_rw [hinner_expand]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib]
  have hσ_term : ∀ σ : Equiv.Perm (Fin r),
      (∑ o₁ : Option (Fin M), ∑ o₂ : Option (Fin M),
        star (c_all o₁) * c_all o₂ * ∏ i : Fin r, @inner ℂ H _ (v_all o₁ i) (v_all o₂ (σ i))) =
      ∑ f : Fin r → Fin d, star (X f) * X (f ∘ σ.symm) := by
    intro σ
    have h1 : (∑ o₁ : Option (Fin M), ∑ o₂ : Option (Fin M),
          star (c_all o₁) * c_all o₂ * ∏ i : Fin r, @inner ℂ H _ (v_all o₁ i) (v_all o₂ (σ i))) =
        ∑ o₁ : Option (Fin M), ∑ o₂ : Option (Fin M), ∑ f : Fin r → Fin d,
          (star (c_all o₁) * ∏ i : Fin r, star (A o₁ i (f i))) *
          (c_all o₂ * ∏ i : Fin r, A o₂ (σ i) (f i)) := by
      refine Finset.sum_congr rfl fun o₁ _ => Finset.sum_congr rfl fun o₂ _ => ?_
      rw [hprod_expand o₁ o₂ σ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => by ring
    have h2 : (∑ o₁ : Option (Fin M), ∑ o₂ : Option (Fin M), ∑ f : Fin r → Fin d,
          (star (c_all o₁) * ∏ i : Fin r, star (A o₁ i (f i))) *
          (c_all o₂ * ∏ i : Fin r, A o₂ (σ i) (f i))) =
        ∑ f : Fin r → Fin d, ∑ o₁ : Option (Fin M), ∑ o₂ : Option (Fin M),
          (star (c_all o₁) * ∏ i : Fin r, star (A o₁ i (f i))) *
          (c_all o₂ * ∏ i : Fin r, A o₂ (σ i) (f i)) :=
      hsum_comm3 (fun (o₁ o₂ : Option (Fin M)) (f : Fin r → Fin d) =>
        (star (c_all o₁) * ∏ i : Fin r, star (A o₁ i (f i))) *
        (c_all o₂ * ∏ i : Fin r, A o₂ (σ i) (f i)))
    rw [h1, h2]
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [X]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun o₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o₂ _ => ?_
    rw [star_mul, star_prod, mul_comm (∏ i, star (A o₁ i (f i))) (star (c_all o₁))]
    congr 2
    have hcomp := Equiv.prod_comp σ (fun i => A o₂ i (f (σ.symm i)))
    simpa using hcomp
  have hσ_le : ∀ σ : Equiv.Perm (Fin r),
      (∑ f : Fin r → Fin d, star (X f) * X (f ∘ σ.symm)).re ≤ ∑ f : Fin r → Fin d, ‖X f‖ ^ 2 := by
    intro σ
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have h1 : (∑ f : Fin r → Fin d, ‖star (X f) * X (f ∘ σ.symm)‖) =
        ∑ f : Fin r → Fin d, ‖X f‖ * ‖X (f ∘ σ.symm)‖ :=
      Finset.sum_congr rfl fun f _ => by rw [norm_mul, norm_star]
    rw [h1]
    have h2 : ∀ f : Fin r → Fin d, ‖X f‖ * ‖X (f ∘ σ.symm)‖ ≤ (‖X f‖ ^ 2 + ‖X (f ∘ σ.symm)‖ ^ 2) / 2 :=
      fun f => by nlinarith [sq_nonneg (‖X f‖ - ‖X (f ∘ σ.symm)‖)]
    have hperm : (∑ f : Fin r → Fin d, ‖X (f ∘ σ.symm)‖ ^ 2) = ∑ f : Fin r → Fin d, ‖X f‖ ^ 2 := by
      let eF : (Fin r → Fin d) ≃ (Fin r → Fin d) := Equiv.arrowCongr σ (Equiv.refl (Fin d))
      have heF : ∀ f : Fin r → Fin d, eF f = f ∘ σ.symm := fun _ => rfl
      simpa [heF] using Equiv.sum_comp eF (fun f => ‖X f‖ ^ 2)
    calc (∑ f : Fin r → Fin d, ‖X f‖ * ‖X (f ∘ σ.symm)‖)
        ≤ ∑ f : Fin r → Fin d, (‖X f‖ ^ 2 + ‖X (f ∘ σ.symm)‖ ^ 2) / 2 := Finset.sum_le_sum fun f _ => h2 f
      _ = ((∑ f, ‖X f‖ ^ 2) + (∑ f, ‖X (f ∘ σ.symm)‖ ^ 2)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ∑ f, ‖X f‖ ^ 2 := by rw [hperm]; ring
  -- Relate normSq to ∑ f, ‖X f‖ ^ 2 (the σ = 1 term!)
  have hnormSq_eq : normSq = ∑ f : Fin r → Fin d, ‖X f‖ ^ 2 := by
    have h1 := hσ_term (Equiv.refl (Fin r))
    have hLHS :
        (∑ o₁ : Option (Fin M), ∑ o₂ : Option (Fin M),
          star (c_all o₁) * c_all o₂ * ∏ i : Fin r, @inner ℂ H _ (v_all o₁ i) (v_all o₂ i)) =
        (∏ i : Fin r, @inner ℂ H _ (ψ i) (ψ i)) -
        (∑ γ : Fin M, coef γ * ∏ i : Fin r, @inner ℂ H _ (ψ i) (bvec γ i)) -
        (∑ γ : Fin M, star (coef γ) * ∏ i : Fin r, @inner ℂ H _ (bvec γ i) (ψ i)) +
        (∑ γ₁ : Fin M, ∑ γ₂ : Fin M,
          star (coef γ₁) * coef γ₂ * ∏ i : Fin r, @inner ℂ H _ (bvec γ₁ i) (bvec γ₂ i)) := by
      simp only [Fintype.sum_option, c_all, v_all, star_one, one_mul, mul_one, star_neg, neg_mul,
        mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      abel
    have hRHS : (∑ f : Fin r → Fin d, star (X f) * X f).re = ∑ f : Fin r → Fin d, ‖X f‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    dsimp only [normSq]
    rw [← hLHS, show (∑ o₁, ∑ o₂, star (c_all o₁) * c_all o₂ *
        ∏ i, @inner ℂ H _ (v_all o₁ i) (v_all o₂ i)) =
        ∑ f, star (X f) * X f by simpa using h1, hRHS]
  -- Expand ‖W r ψ - ∑ γ, coef γ • W r (bvec γ)‖ ^ 2 as ∑ σ, (σ-term).re
  have hdiff_eq : W r ψ - ∑ γ : Fin M, coef γ • W r (bvec γ) =
      ∑ o : Option (Fin M), c_all o • W r (v_all o) := by
    simp [Fintype.sum_option, c_all, v_all, sub_eq_add_neg, Finset.sum_neg_distrib]
  have hLHS_sq : ‖W r ψ - ∑ γ : Fin M, coef γ • W r (bvec γ)‖ ^ 2 =
      ∑ σ : Equiv.Perm (Fin r), (∑ f : Fin r → Fin d, star (X f) * X (f ∘ σ.symm)).re := by
    rw [hdiff_eq]
    have hre : ‖∑ o : Option (Fin M), c_all o • W r (v_all o)‖ ^ 2 =
        (@inner ℂ H _ (∑ o : Option (Fin M), c_all o • W r (v_all o))
          (∑ o : Option (Fin M), c_all o • W r (v_all o))).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change _ = ((‖∑ o : Option (Fin M), c_all o • W r (v_all o)‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre, sum_inner]
    have hexp :
        (∑ o₁ : Option (Fin M), @inner ℂ H _ (c_all o₁ • W r (v_all o₁))
          (∑ o₂ : Option (Fin M), c_all o₂ • W r (v_all o₂))) =
        ∑ σ : Equiv.Perm (Fin r), ∑ o₁ : Option (Fin M), ∑ o₂ : Option (Fin M),
          star (c_all o₁) * c_all o₂ * ∏ i : Fin r, @inner ℂ H _ (v_all o₁ i) (v_all o₂ (σ i)) := by
      have hstep1 :
          (∑ o₁ : Option (Fin M), @inner ℂ H _ (c_all o₁ • W r (v_all o₁))
            (∑ o₂ : Option (Fin M), c_all o₂ • W r (v_all o₂))) =
          ∑ o₁ : Option (Fin M), ∑ o₂ : Option (Fin M), ∑ σ : Equiv.Perm (Fin r),
            star (c_all o₁) * c_all o₂ * ∏ i : Fin r, @inner ℂ H _ (v_all o₁ i) (v_all o₂ (σ i)) := by
        refine Finset.sum_congr rfl fun o₁ _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun o₂ _ => ?_
        rw [inner_smul_left, inner_smul_right]
        have hW_eq : @inner ℂ H _ (W r (v_all o₁)) (W r (v_all o₂)) =
            ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (v_all o₁ i) (v_all o₂ (σ i)) := by
          simpa using hW_inner r r (v_all o₁) (v_all o₂) (hv_K₁ o₁) (hv_K₁ o₂)
        rw [hW_eq, ← mul_assoc, Finset.mul_sum]
        rfl
      rw [hstep1]
      exact hsum_comm3 (fun (o₁ o₂ : Option (Fin M)) (σ : Equiv.Perm (Fin r)) =>
        star (c_all o₁) * c_all o₂ * ∏ i : Fin r, @inner ℂ H _ (v_all o₁ i) (v_all o₂ (σ i)))
    rw [hexp, Complex.re_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hσ_term σ]
  rw [hLHS_sq, hnormSq_eq]
  calc (∑ σ : Equiv.Perm (Fin r), (∑ f : Fin r → Fin d, star (X f) * X (f ∘ σ.symm)).re)
      ≤ ∑ _σ : Equiv.Perm (Fin r), ∑ f : Fin r → Fin d, ‖X f‖ ^ 2 :=
        Finset.sum_le_sum fun σ _ => hσ_le σ
    _ = (Nat.factorial r : ℝ) * ∑ f : Fin r → Fin d, ‖X f‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Unified single-axis, single-sign boost covariance for ALL `η`, `r`, and `ψ : Fin r → K₁`.** -/
private lemma boost_cov_single
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (isAxis2 : Bool)
    (m : ℝ) (hm : 0 < m)
    (Φ : List (SchwartzMap X3 ℂ) → H)
    (T : X3 → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hT : ∀ a f x, T a f x = f (x - a))
    (conjS : SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hconj : ∀ f x, conjS f x = star (f x))
    (hlin : ∀ (P Q : List (SchwartzMap X3 ℂ)) (a b : ℂ) (f g : SchwartzMap X3 ℂ),
      Φ (P ++ (a • f + b • g) :: Q) = a • Φ (P ++ f :: Q) + b • Φ (P ++ g :: Q))
    (hbound : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L : List (SchwartzMap X3 ℂ),
      L.length = n →
      ‖Φ L‖ ≤ C * (L.map (fun f =>
        ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
          SchwartzMap.seminorm ℂ i j f)).prod)
    (hvac_norm : ‖Φ []‖ = 1)
    (hshift : ∀ (f : SchwartzMap X3 ℂ) (P Q : List (SchwartzMap X3 ℂ)),
      @inner ℂ H _ (Φ P) (Φ (f :: Q)) = @inner ℂ H _ (Φ (conjS f :: P)) (Φ Q))
    (hdense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ)
    (hloc : ∀ (P Q : List (SchwartzMap X3 ℂ)) (f g : SchwartzMap X3 ℂ),
      (∀ x ∈ tsupport (f : X3 → ℂ), ∀ y ∈ tsupport (g : X3 → ℂ),
        (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
      Φ (P ++ f :: g :: Q) = Φ (P ++ g :: f :: Q))
    (U : X3 → (H →L[ℂ] H))
    (hU_iso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖)
    (hU_zero : U (0, 0, 0) = ContinuousLinearMap.id ℂ H)
    (hU_add : ∀ a b ψ, U (a + b) ψ = U a (U b ψ))
    (hU_cont : ∀ ψ, Continuous (fun a => U a ψ))
    (hU_Φ : ∀ a L, U a (Φ L) = Φ (L.map (T a)))
    (B : ℝ → (H →L[ℂ] H))
    (L_b : ℝ → SchwartzMap X3 ℂ → SchwartzMap X3 ℂ)
    (hL_b : ∀ η f x, L_b η f x = f (boostFn isAxis2 (-η) x))
    (hB_iso : ∀ η ψ, ‖B η ψ‖ = ‖ψ‖)
    (hB_cont : ∀ ψ, Continuous (fun η => B η ψ))
    (hB_zero : B 0 = ContinuousLinearMap.id ℂ H)
    (hB_add : ∀ η₁ η₂ ψ, B (η₁ + η₂) ψ = B η₁ (B η₂ ψ))
    (hB_Φ : ∀ η L, B η (Φ L) = Φ (L.map (L_b η)))
    (E : Set X3 → (H →L[ℂ] H))
    (μ : H → Measure X3) [∀ ψ, IsFiniteMeasure (μ ψ)]
    (hB_μ : ∀ η ψ, μ (B η ψ) = Measure.map (boostFn isAxis2 η) (μ ψ))
    (hE_inner : ∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ))
    (hE_norm : ∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal)
    (hE_inter : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ))
    (hE_disj : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ∀ ψ₁ ψ₂, @inner ℂ H _ (E A ψ₁) (E B ψ₂) = 0)
    (hE_U : ∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ))
    (hμ_spec : ∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : X3, Complex.exp (Complex.I * ((mink3 k a : ℝ) : ℂ)) ∂(μ ψ))
    (hμ_cone : ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink3 k k))} = 0)
    (hμ_vac : ∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ [])
    (h8a : ∀ ψ, μ ψ {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} = 0 →
      ∀ N : Set (ℝ × ℝ), MeasurableSet N →
        (volume : Measure (ℝ × ℝ)) N = 0 →
        E {k : X3 | (k.1, k.2.1) ∈ N} ψ = 0)
    (hProp53 : ∀ b : ℝ, m ≤ b → b < 2 * m →
      ∃ F_b : Finset ℝ, (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
        ∀ ψ : H, @inner ℂ H _ (Φ []) ψ = 0 →
          μ ψ {k | m ≤ mass3 k ∧ mass3 k ≤ b ∧ mass3 k ∉ (F_b : Set ℝ)} = 0)
    (W : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H)
    (hW_inner : ∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H),
      (∀ i, μ (ψ i) {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} = 0) →
      (∀ j, μ (φ j) {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} = 0) →
      @inner ℂ H _ (W r ψ) (W s φ) =
        if h : r = s then
          ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ σ i))
        else 0)
    (l : Filter ℝ) (hl : l = Filter.atTop ∨ l = Filter.atBot)
    (hW_lim : ∀ (r : ℕ) (α β : ℝ), 0 < α → α < m → α < β → β - α < m →
      ∀ (U_l : Fin r → List (SchwartzMap X3 ℂ))
        (lam_l : Fin r → ℝ) (fh_l : Fin r → X3 → ℂ)
        (c_l d_l lo_l hi_l : Fin r → X3),
        (∀ j, (∀ f ∈ U_l j, HasCompactSupport (f : X3 → ℂ)) ∧
          m ≤ lam_l j ∧ lam_l j < 2 * m ∧
          ContDiff ℝ (⊤ : ℕ∞) (fh_l j) ∧
          tsupport (fh_l j) ⊆ openBox3 (c_l j) (d_l j) ∧
          (∀ k ∈ Set.Icc (c_l j) (d_l j), 0 < k.2.2 ∧ α ^ 2 < mink3 k k ∧ mink3 k k < β ^ 2) ∧
          (∀ ψ, μ ψ {k | k ∈ Set.Icc (c_l j) (d_l j) ∧ mass3 k ≠ lam_l j} = 0) ∧
          (∀ k ∈ Set.Icc (c_l j) (d_l j),
            ((vel3 (lam_l j) k).1, (vel3 (lam_l j) k).2, (1 : ℝ)) ∈ Set.Icc (lo_l j) (hi_l j))) →
        (∀ i j, i ≠ j →
          ∀ w ∈ Set.Icc (lo_l i) (hi_l i), ∀ w' ∈ Set.Icc (lo_l j) (hi_l j),
            (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) →
        Filter.Tendsto
          (fun t : ℝ => ∫ x : Fin r → X3,
            (∏ j : Fin r, ∫ k : X3,
              fh_l j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
              Φ (List.ofFn (fun j : Fin r => (U_l j).map (T (x j)))).flatten ∂volume)
          l
          (nhds (W r fun j =>
            ∫ x : X3, (∫ k : X3, fh_l j k * ph3 (-(mink3 k x)) ∂volume) •
              Φ ((U_l j).map (T x)) ∂volume)))
    (η : ℝ) (r : ℕ) (ψ : Fin r → H)
    (hψ : ∀ i, μ (ψ i) {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} = 0) :
    B η (W r ψ) = W r (fun i => B η (ψ i)) := by
  let K₁ : Set H := {v | μ v {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} = 0}
  have hK₁_meas : MeasurableSet {k : X3 | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} := by
    have hm1 : MeasurableSet {k : X3 | 0 < k.2.2} :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_snd) |>.measurableSet
    have hcm : Continuous mass3 := by unfold mass3; fun_prop
    exact (hm1.inter ((isClosed_le continuous_const hcm).measurableSet.inter
      (isOpen_lt hcm continuous_const).measurableSet)).compl
  have hK₁_sub : ∀ u v, u ∈ K₁ → v ∈ K₁ → u - v ∈ K₁ := by
    intro u v hu hv
    have hu0 : E {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} u = 0 := by
      have h := hE_norm _ hK₁_meas u; rw [hu, ENNReal.toReal_zero] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have hv0 : E {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} v = 0 := by
      have h := hE_norm _ hK₁_meas v; rw [hv, ENNReal.toReal_zero] at h
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have hn := hE_norm _ hK₁_meas (u - v)
    rw [map_sub, hu0, hv0, sub_self, norm_zero, zero_pow two_ne_zero] at hn
    exact (ENNReal.toReal_eq_zero_iff _).mp hn.symm |>.resolve_right
      (MeasureTheory.measure_ne_top _ _)
  have hB_K₁ : ∀ (η' : ℝ) (v : H), v ∈ K₁ → B η' v ∈ K₁ := by
    intro η' v hv
    show μ (B η' v) {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} = 0
    have hmeas_b : Measurable (boostFn isAxis2 η') := (boostCLE isAxis2 η').continuous.measurable
    rw [hB_μ η' v, Measure.map_apply hmeas_b hK₁_meas]
    have hpre_eq :
        (boostFn isAxis2 η') ⁻¹' {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} =
          {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_iff_not, mass3_boost]
      constructor
      · rintro ⟨hk'0, hm1, hm2⟩
        have hmk : 0 < mink3 (boostFn isAxis2 η' k) (boostFn isAxis2 η' k) := by
          have hmk_pos_mass : 0 < mass3 k := lt_of_lt_of_le hm hm1
          have hsq : 0 < mass3 k ^ 2 := by positivity
          have hnn : 0 ≤ k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by
            by_contra hlt; push Not at hlt
            have h0 : mass3 k = 0 := Real.sqrt_eq_zero_of_nonpos hlt.le
            linarith
          have : k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) = mass3 k ^ 2 := (Real.sq_sqrt hnn).symm
          rw [mink3_boost_both]; unfold mink3; linarith
        have hk0 : 0 < k.2.2 := by
          have := boost_forward_timelike isAxis2 (-η') (boostFn isAxis2 η' k) hk'0 hmk
          rwa [boostFn_cancel_neg] at this
        exact ⟨hk0, hm1, hm2⟩
      · rintro ⟨hk0, hm1, hm2⟩
        have hmk : 0 < mink3 k k := by
          have hmk_pos_mass : 0 < mass3 k := lt_of_lt_of_le hm hm1
          have hsq : 0 < mass3 k ^ 2 := by positivity
          have hnn : 0 ≤ k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by
            by_contra hlt; push Not at hlt
            have h0 : mass3 k = 0 := Real.sqrt_eq_zero_of_nonpos hlt.le
            linarith
          have : k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) = mass3 k ^ 2 := (Real.sq_sqrt hnn).symm
          unfold mink3; linarith
        exact ⟨boost_forward_timelike isAxis2 η' k hk0 hmk, hm1, hm2⟩
    rw [hpre_eq]; exact hv
  have hB_inner : ∀ u v : H, @inner ℂ H _ (B η u) (B η v) = @inner ℂ H _ u v := by
    intro u v
    exact (LinearIsometry.mk (B η).toLinearMap (hB_iso η)).inner_map_map u v
  -- Helper: total mass of μ v equals ‖v‖ ^ 2, and ‖v - E A v‖ ^ 2 = (μ v Aᶜ).toReal
  have hμ_univ : ∀ v : H, (μ v Set.univ).toReal = ‖v‖ ^ 2 := by
    intro v
    have h0 := hμ_spec v (0, 0, 0)
    rw [hU_zero] at h0
    simp only [ContinuousLinearMap.id_apply, mink3, mul_zero, sub_zero, Complex.ofReal_zero,
      Complex.exp_zero, integral_const, Measure.real_def] at h0
    have hre := congrArg Complex.re h0
    rw [inner_self_eq_norm_sq_to_K] at hre
    change ((‖v‖ : ℂ) ^ 2).re = ((μ v Set.univ).toReal • (1 : ℂ)).re at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.real_smul, mul_one, Complex.ofReal_re] at hre
    exact hre.symm
  have hnorm_sub_E : ∀ (A : Set X3), MeasurableSet A → ∀ v : H,
      ‖v - E A v‖ ^ 2 = (μ v Aᶜ).toReal := by
    intro A hA v
    have h1 : ‖v - E A v‖ ^ 2 = ‖v‖ ^ 2 - 2 * (@inner ℂ H _ v (E A v)).re + ‖E A v‖ ^ 2 := by
      have := @norm_sub_sq ℂ H _ _ _ v (E A v)
      simpa [RCLike.re_to_complex] using this
    rw [h1, ← hE_inner A hA v, Complex.ofReal_re, hE_norm A hA v, ← hμ_univ v]
    have hadd : μ v A + μ v Aᶜ = μ v Set.univ := by
      rw [← MeasureTheory.measure_union disjoint_compl_right hA.compl, Set.union_compl_self]
    have haddR : (μ v A).toReal + (μ v Aᶜ).toReal = (μ v Set.univ).toReal := by
      rw [← ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _), hadd]
    linarith
  -- Helper: μ (Φ []) {k | k ≠ 0} = 0 (since U a (Φ []) = Φ [])
  have hμ_vac_zero : μ (Φ []) {k : X3 | k ≠ (0, 0, 0)} = 0 := by
    have hU_vac : ∀ a : X3, U a (Φ []) = Φ [] := fun a => by rw [hU_Φ a [], List.map_nil]
    have hcos_zero : ∀ a : X3,
        (∫ k : X3, (1 - Real.cos (mink3 k a)) ∂(μ (Φ []))) = 0 := by
      intro a
      have hspec := hμ_spec (Φ []) a
      rw [hU_vac a, inner_self_eq_norm_sq_to_K, hvac_norm] at hspec
      have hre := congrArg Complex.re hspec
      change (((1 : ℝ) : ℂ) ^ 2).re = _ at hre
      rw [Complex.ofReal_one, one_pow, Complex.one_re] at hre
      have hInt_exp : Integrable (fun k : X3 => Complex.exp (Complex.I * ((mink3 k a : ℝ) : ℂ))) (μ (Φ [])) := by
        refine Integrable.of_bound (Continuous.aestronglyMeasurable (by unfold mink3; fun_prop)) 1
          (Filter.Eventually.of_forall fun k => ?_)
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hre_int : (∫ k : X3, Complex.exp (Complex.I * ((mink3 k a : ℝ) : ℂ)) ∂(μ (Φ []))).re =
          ∫ k : X3, Real.cos (mink3 k a) ∂(μ (Φ [])) := by
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hInt_exp]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        change (Complex.exp (Complex.I * ((mink3 k a : ℝ) : ℂ))).re = Real.cos (mink3 k a)
        rw [mul_comm, Complex.exp_ofReal_mul_I_re]
      rw [hre_int] at hre
      have hInt_cos : Integrable (fun k : X3 => Real.cos (mink3 k a)) (μ (Φ [])) :=
        Integrable.of_bound (Continuous.aestronglyMeasurable (by unfold mink3; fun_prop)) 1
          (Filter.Eventually.of_forall fun k => Real.abs_cos_le_one _)
      rw [integral_sub (integrable_const 1) hInt_cos, integral_const, Measure.real_def,
        hμ_univ (Φ []), hvac_norm, one_pow, smul_eq_mul, mul_one, ← hre, sub_self]
    have hcoord_zero : ∀ a : X3, ∀ᵐ k ∂(μ (Φ [])), Real.cos (mink3 k a) = 1 := by
      intro a
      have hnn : ∀ k : X3, 0 ≤ 1 - Real.cos (mink3 k a) := fun k => by linarith [Real.cos_le_one (mink3 k a)]
      have hInt_sub : Integrable (fun k : X3 => 1 - Real.cos (mink3 k a)) (μ (Φ [])) :=
        (integrable_const 1).sub (Integrable.of_bound
          (Continuous.aestronglyMeasurable (by unfold mink3; fun_prop)) 1
          (Filter.Eventually.of_forall fun k => Real.abs_cos_le_one _))
      have hae := (integral_eq_zero_iff_of_nonneg (fun k => hnn k) hInt_sub).mp (hcos_zero a)
      exact hae.mono fun k hk => by dsimp only [Pi.zero_apply] at hk; linarith
    -- Check on rational vectors (q, 0, 0), (0, q, 0), (0, 0, q) for all q : ℚ
    have hq1 : ∀ᵐ k ∂(μ (Φ [])), ∀ q : ℚ, Real.cos (-(k.1 * (q : ℝ))) = 1 := by
      rw [MeasureTheory.ae_all_iff]
      intro q
      simpa [mink3] using hcoord_zero ((q : ℝ), 0, 0)
    have hq2 : ∀ᵐ k ∂(μ (Φ [])), ∀ q : ℚ, Real.cos (-(k.2.1 * (q : ℝ))) = 1 := by
      rw [MeasureTheory.ae_all_iff]
      intro q
      simpa [mink3] using hcoord_zero (0, (q : ℝ), 0)
    have hq3 : ∀ᵐ k ∂(μ (Φ [])), ∀ q : ℚ, Real.cos (k.2.2 * (q : ℝ)) = 1 := by
      rw [MeasureTheory.ae_all_iff]
      intro q
      simpa [mink3] using hcoord_zero (0, 0, (q : ℝ))
    have hreal_zero : ∀ x : ℝ, (∀ q : ℚ, Real.cos (x * (q : ℝ)) = 1) → x = 0 := by
      have hpos_case : ∀ x : ℝ, 0 < x → (∀ q : ℚ, Real.cos (x * (q : ℝ)) = 1) → False := by
        intro x hpos hx
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        obtain ⟨q, hq_lo, hq_hi⟩ :=
          exists_rat_btwn (div_lt_div_of_pos_right (show Real.pi / 2 < Real.pi by linarith) hpos)
        have hlo : Real.pi / 2 < x * (q : ℝ) := by
          have := (div_lt_iff₀ hpos).mp hq_lo; linarith
        have hhi : x * (q : ℝ) < Real.pi := by
          have := (lt_div_iff₀ hpos).mp hq_hi; linarith
        have hcos_lt : Real.cos (x * (q : ℝ)) < Real.cos 0 :=
          Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
            ⟨by linarith, by linarith⟩ (by linarith)
        rw [Real.cos_zero] at hcos_lt
        linarith [hx q]
      intro x hx
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact hpos_case (-x) (by linarith) fun q => by
          have : (-x) * (q : ℝ) = -(x * (q : ℝ)) := by ring
          rw [this, Real.cos_neg]; exact hx q
      · exact hpos_case x hpos hx
    rw [← MeasureTheory.ae_iff]
    filter_upwards [hq1, hq2, hq3] with k hk1 hk2 hk3
    ext
    · exact hreal_zero k.1 fun q => by simpa [Real.cos_neg] using hk1 q
    · exact hreal_zero k.2.1 fun q => by simpa [Real.cos_neg] using hk2 q
    · exact hreal_zero k.2.2 hk3
  -- Helper: any vector with μ v {k | 0 < k.2.2}ᶜ = 0 is orthogonal to Φ []
  have horth_vac : ∀ v : H, μ v {k : X3 | ¬ (0 < k.2.2)} = 0 → @inner ℂ H _ (Φ []) v = 0 := by
    intro v hv
    have hm0 : MeasurableSet ({(0, 0, 0)} : Set X3) := measurableSet_singleton _
    have hm1 : MeasurableSet {k : X3 | 0 < k.2.2} :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_snd) |>.measurableSet
    have hE0 : E {(0, 0, 0)} (Φ []) = Φ [] := by
      have h := hnorm_sub_E {(0, 0, 0)} hm0 (Φ [])
      have hc : ({(0, 0, 0)} : Set X3)ᶜ = {k : X3 | k ≠ (0, 0, 0)} := rfl
      rw [hc, hμ_vac_zero, ENNReal.toReal_zero] at h
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))).symm
    have hEv : E {k : X3 | 0 < k.2.2} v = v := by
      have h := hnorm_sub_E _ hm1 v
      rw [show ({k : X3 | 0 < k.2.2} : Set X3)ᶜ = {k : X3 | ¬ (0 < k.2.2)} from rfl,
        hv, ENNReal.toReal_zero] at h
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))).symm
    rw [← hE0, ← hEv]
    refine hE_disj _ _ hm0 hm1 ?_ (Φ []) v
    rw [Set.disjoint_left]
    intro k hk1 hk2
    rw [Set.mem_singleton_iff] at hk1
    subst hk1
    exact lt_irrefl 0 (by simp at hk2)
  -- Step 1: Prove B η (W r φ) = W r (B η ∘ φ) whenever every φ i is supported on [m, b] (b < 2m)
  have hStep_b : ∀ (b : ℝ), m ≤ b → b < 2 * m →
      ∀ (φ : Fin r → H),
        (∀ i, μ (φ i) {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k ≤ b)} = 0) →
        B η (W r φ) = W r (fun i => B η (φ i)) := by
    intro b hmb hb2m φ hφ_b
    let b_hi : ℝ := (b + 2 * m) / 2
    have hb_hi_gt : b < b_hi := by dsimp only [b_hi]; linarith
    have hb_hi_lt : b_hi < 2 * m := by dsimp only [b_hi]; linarith
    obtain ⟨F_hi, hF_hi_bd, hF_hi_supp⟩ := hProp53 b_hi (by linarith) hb_hi_lt
    let F_b : Finset ℝ := F_hi.filter (fun x => x ≤ b)
    have hFb_bd : ∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b := fun lam hlam => by
      have := Finset.mem_filter.mp hlam
      exact ⟨(hF_hi_bd lam this.1).1, this.2⟩
    let Above : Finset ℝ := F_hi.filter (fun x => b < x)
    let β : ℝ := if h : Above.Nonempty then (b + Above.min' h) / 2 else b_hi
    have hbβ : b < β := by
      dsimp only [β]; split_ifs with h
      · have hgt : b < Above.min' h := (Finset.mem_filter.mp (Finset.min'_mem Above h)).2
        linarith
      · exact hb_hi_gt
    have hβ_le : β ≤ b_hi := by
      dsimp only [β]; split_ifs with h
      · have hle : Above.min' h ≤ b_hi :=
          (hF_hi_bd _ (Finset.mem_filter.mp (Finset.min'_mem Above h)).1).2
        linarith
      · exact le_rfl
    have hβ_lt : β < 2 * m := lt_of_le_of_lt hβ_le hb_hi_lt
    have hno_between : ∀ x ∈ F_hi, x < β → x ∈ F_b := by
      intro x hx hlt
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      by_contra hgt
      push Not at hgt
      have hxA : x ∈ Above := Finset.mem_filter.mpr ⟨hx, hgt⟩
      have hne : Above.Nonempty := ⟨x, hxA⟩
      have hmin_le : Above.min' hne ≤ x := Finset.min'_le Above x hxA
      have hβ_eq : β = (b + Above.min' hne) / 2 := by simp [β, hne]
      linarith
    let α : ℝ := (max (β - m) 0 + m) / 2
    have hα_pos : 0 < α := by dsimp only [α]; linarith [le_max_right (β - m) 0]
    have hα_lt_m : α < m := by dsimp only [α]; linarith [max_lt (show β - m < m by linarith) hm]
    have hβα : β - α < m := by dsimp only [α]; linarith [le_max_left (β - m) 0]
    -- Show μ v {k | α < mass3 k ∧ mass3 k < β ∧ mass3 k ∉ F_b} = 0 for ALL v : H!
    have hgap_αβ : ∀ v : H,
        μ v {k | α < mass3 k ∧ mass3 k < β ∧ mass3 k ∉ (F_b : Set ℝ)} = 0 := by
      intro v
      let S_bad : Set X3 := {k | α < mass3 k ∧ mass3 k < β ∧ mass3 k ∉ (F_b : Set ℝ)}
      have hS_meas : MeasurableSet S_bad := by
        have hcm : Continuous mass3 := by unfold mass3; fun_prop
        have hm1 : MeasurableSet {k : X3 | α < mass3 k} := (isOpen_lt continuous_const hcm).measurableSet
        have hm2 : MeasurableSet {k : X3 | mass3 k < β} := (isOpen_lt hcm continuous_const).measurableSet
        have hm3 : MeasurableSet {k : X3 | mass3 k ∉ (F_b : Set ℝ)} :=
          (F_b.finite_toSet.isClosed.preimage hcm).measurableSet.compl
        exact hm1.inter (hm2.inter hm3)
      -- Split v = c • Φ [] + v' with v' ⊥ Φ []
      let c_vac : ℂ := @inner ℂ H _ (Φ []) v
      let v' : H := v - c_vac • Φ []
      have hv'_orth : @inner ℂ H _ (Φ []) v' = 0 := by
        dsimp only [v', c_vac]
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hvac_norm]
        simp
      have hEv'_zero : E S_bad v' = 0 := by
        have hnull : μ v' S_bad = 0 := by
          have hsub : S_bad ⊆ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink3 k k))} ∪
              {k | m ≤ mass3 k ∧ mass3 k ≤ b_hi ∧ mass3 k ∉ (F_hi : Set ℝ)} := by
            intro k ⟨hkα, hkβ, hkFb⟩
            by_cases hcone : k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink3 k k)
            · right
              rcases hcone with rfl | ⟨hk0, hmk⟩
              · exfalso
                have : mass3 (0, 0, 0) = 0 := by simp [mass3]
                linarith
              · have hmass_ge : m ≤ mass3 k := by
                  unfold mass3; unfold mink3 at hmk
                  have : m ^ 2 ≤ k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by linarith
                  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
                    _ ≤ Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2)) := Real.sqrt_le_sqrt this
                refine ⟨hmass_ge, le_trans hkβ.le hβ_le, fun hmem => hkFb (hno_between _ hmem hkβ)⟩
            · exact Or.inl hcone
          exact MeasureTheory.measure_mono_null hsub
            (MeasureTheory.measure_union_null (hμ_cone v') (hF_hi_supp v' hv'_orth))
        have h := hE_norm S_bad hS_meas v'
        rw [hnull, ENNReal.toReal_zero] at h
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
      have hEΩ_zero : E S_bad (Φ []) = 0 := by
        have hnull : μ (Φ []) S_bad = 0 := by
          refine MeasureTheory.measure_mono_null (fun k hk => ?_) hμ_vac_zero
          intro hk0
          subst hk0
          have : mass3 (0, 0, 0) = 0 := by simp [mass3]
          linarith [hk.1]
        have h := hE_norm S_bad hS_meas (Φ [])
        rw [hnull, ENNReal.toReal_zero] at h
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
      have hEv_zero : E S_bad v = 0 := by
        have hv_eq : v = v' + c_vac • Φ [] := by dsimp only [v']; abel
        rw [hv_eq, map_add, map_smul, hEv'_zero, hEΩ_zero, smul_zero, add_zero]
      have h := hE_norm S_bad hS_meas v
      rw [hEv_zero, norm_zero, zero_pow two_ne_zero] at h
      exact (ENNReal.toReal_eq_zero_iff _).mp h.symm |>.resolve_right
        (MeasureTheory.measure_ne_top _ _)
    -- Every φ i has μ (φ i) {mass ∉ F_b} = 0 and φ i ∈ K₁
    have hφ_K₁ : ∀ i, φ i ∈ K₁ := fun i =>
      MeasureTheory.measure_mono_null
        (fun k hk => fun (h : 0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k ≤ b) =>
          hk ⟨h.1, h.2.1, lt_of_le_of_lt h.2.2 hb2m⟩) (hφ_b i)
    have hφ_Fb : ∀ i, μ (φ i) {k | mass3 k ∉ (F_b : Set ℝ)} = 0 := by
      intro i
      have hsub : {k : X3 | mass3 k ∉ (F_b : Set ℝ)} ⊆
          {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k ≤ b)} ∪
          {k | α < mass3 k ∧ mass3 k < β ∧ mass3 k ∉ (F_b : Set ℝ)} := by
        intro k hk
        by_cases h1 : 0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k ≤ b
        · exact Or.inr ⟨lt_of_lt_of_le hα_lt_m h1.2.1, lt_of_le_of_lt h1.2.2 hbβ, hk⟩
        · exact Or.inl h1
      exact MeasureTheory.measure_mono_null hsub
        (MeasureTheory.measure_union_null (hφ_b i) (hgap_αβ (φ i)))
    -- Verify 8'a premise for sec5_step13ab
    have h8a_Fb : ∀ v : H, μ v {k | mass3 k ∉ (F_b : Set ℝ)} = 0 →
        ∀ N : Set (ℝ × ℝ), MeasurableSet N → (volume : Measure (ℝ × ℝ)) N = 0 →
        E {k : X3 | (k.1, k.2.1) ∈ N} v = 0 := by
      intro v hv N hN hN0
      refine h8a v ?_ N hN hN0
      have hsub : {k : X3 | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k < 2 * m)} ⊆
          {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink3 k k))} ∪
          {k | mass3 k ∉ (F_b : Set ℝ)} := by
        intro k hk
        by_cases h1 : k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink3 k k)
        · right
          rcases h1 with rfl | ⟨hk0, _⟩
          · intro hmem
            have : mass3 (0, 0, 0) = 0 := by simp [mass3]
            linarith [(hFb_bd _ hmem).1]
          · intro hmem
            have hbd := hFb_bd _ hmem
            exact hk ⟨hk0, hbd.1, lt_of_le_of_lt hbd.2 hb2m⟩
        · exact Or.inl h1
      exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_union_null (hμ_cone v) hv)
    -- Apply sec5_step13ab_local_cyclicity_and_separated_letter_density_proof (Clause 2)!
    have h13b := (sec5_step13ab_local_cyclicity_and_separated_letter_density_proof
      m b hm hmb hb2m Φ T hT hlin hbound hdense U hU_iso hU_zero hU_add hU_cont hU_Φ
      E μ F_b hFb_bd hE_inner hE_norm hE_inter hE_disj hE_U hμ_spec hμ_cone h8a_Fb
      α β hα_pos hα_lt_m hbβ hβα hgap_αβ).2
    -- Prove ‖B η (W r φ) - W r (B η ∘ φ)‖ < δ for every δ > 0
    refine eq_of_forall_dist_le fun δ hδ => ?_
    rw [dist_eq_norm]
    let C_f : ℝ := Real.sqrt (Nat.factorial r : ℝ) + 1
    have hCf_pos : 0 < C_f := by linarith [Real.sqrt_nonneg (Nat.factorial r : ℝ)]
    let ε : ℝ := δ / (2 * C_f)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨M_ap, coef, U_ap, lam_ap, fh_ap, c_ap, d_ap, lo_ap, hi_ap, hLet_ap, hsep_ap, hnorm_lt⟩ :=
      h13b r φ hφ_Fb ε hε_pos
    let bvec_ap : Fin M_ap → Fin r → H := fun γ i =>
      ∫ x : X3, (∫ k : X3, fh_ap γ i k * ph3 (-(mink3 k x)) ∂volume) •
        Φ ((U_ap γ i).map (T x)) ∂volume
    have hLet_ap' : ∀ γ i, (∀ f ∈ U_ap γ i, HasCompactSupport (f : X3 → ℂ)) ∧
        m ≤ lam_ap γ i ∧ lam_ap γ i < 2 * m ∧
        ContDiff ℝ (⊤ : ℕ∞) (fh_ap γ i) ∧
        tsupport (fh_ap γ i) ⊆ openBox3 (c_ap γ i) (d_ap γ i) ∧
        (∀ k ∈ Set.Icc (c_ap γ i) (d_ap γ i), 0 < k.2.2 ∧ α ^ 2 < mink3 k k ∧ mink3 k k < β ^ 2) ∧
        (∀ v, μ v {k | k ∈ Set.Icc (c_ap γ i) (d_ap γ i) ∧ mass3 k ≠ lam_ap γ i} = 0) ∧
        (∀ k ∈ Set.Icc (c_ap γ i) (d_ap γ i),
          ((vel3 (lam_ap γ i) k).1, (vel3 (lam_ap γ i) k).2, (1 : ℝ)) ∈
            Set.Icc (lo_ap γ i) (hi_ap γ i)) := fun γ i => by
      have h := hLet_ap γ i
      have hbd := hFb_bd _ h.2.1
      exact ⟨h.1, hbd.1, lt_of_le_of_lt hbd.2 hb2m, h.2.2.1, h.2.2.2.1,
        h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
    have hbvec_ap_K₁ : ∀ γ i, bvec_ap γ i ∈ K₁ := fun γ i =>
      bvec_mem_K1 m hm Φ T hT conjS hconj hlin hbound hvac_norm hshift hdense
        U hU_iso hU_zero hU_add hU_cont hU_Φ E μ hE_inner hE_norm hE_inter hE_U
        hμ_spec hμ_cone hμ_vac (U_ap γ i) (lam_ap γ i)
        ⟨(hLet_ap' γ i).2.1, (hLet_ap' γ i).2.2.1⟩ (fh_ap γ i) (c_ap γ i) (d_ap γ i)
        (hLet_ap' γ i).2.2.2.1 (hLet_ap' γ i).2.2.2.2.1
        (fun k hk => ((hLet_ap' γ i).2.2.2.2.2.1 k hk).1) (hLet_ap' γ i).2.2.2.2.2.2.1
    -- All boosts hold on each separated letter tuple bvec_ap γ!
    have hcov_ap : ∀ γ : Fin M_ap,
        B η (W r (bvec_ap γ)) = W r (fun i => B η (bvec_ap γ i)) := fun γ =>
      all_boost_cov_for_separated_letters isAxis2 m hm Φ T hT conjS hconj hlin hbound
        hvac_norm hshift hdense hloc U hU_iso hU_zero hU_add hU_cont hU_Φ
        B L_b hL_b hB_iso hB_cont hB_zero hB_add hB_Φ E μ hB_μ hE_inner hE_norm hE_inter hE_U
        hμ_spec hμ_cone hμ_vac W hW_inner l hl hW_lim r α β hα_pos hα_lt_m
        (lt_trans hα_lt_m (lt_of_le_of_lt hmb hbβ)) hβα
        (U_ap γ) (lam_ap γ) (fh_ap γ) (c_ap γ) (d_ap γ) (lo_ap γ) (hi_ap γ)
        (hLet_ap' γ) (hsep_ap γ) η
    -- Apply W_tensor_approx_bound to both φ and B η ∘ φ
    have hrew_bvec : ∀ γ i,
        (∫ x : X3, (∫ k : X3, fh_ap γ i k *
            Complex.exp (Complex.I * (((0 : ℝ) * (k.2.2 - Real.sqrt ((lam_ap γ i) ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)) -
              (k.2.2 * x.2.2 - k.1 * x.1 - k.2.1 * x.2.1) : ℝ) : ℂ)) ∂volume) •
          Φ ((U_ap γ i).map (T x)) ∂volume) = bvec_ap γ i := by
      intro γ i; simp [bvec_ap, ph3, mink3]
    simp_rw [hrew_bvec] at hnorm_lt
    have hbd1_sq := W_tensor_approx_bound K₁ W hW_inner r M_ap φ hφ_K₁ coef bvec_ap hbvec_ap_K₁
    have hbd2_sq := W_tensor_approx_bound K₁ W hW_inner r M_ap (fun i => B η (φ i))
      (fun i => hB_K₁ η (φ i) (hφ_K₁ i)) coef (fun γ i => B η (bvec_ap γ i))
      (fun γ i => hB_K₁ η (bvec_ap γ i) (hbvec_ap_K₁ γ i))
    simp_rw [hB_inner] at hbd2_sq
    have hbd1 : ‖W r φ - ∑ γ : Fin M_ap, coef γ • W r (bvec_ap γ)‖ ≤ C_f * ε := by
      have hsq : ‖W r φ - ∑ γ : Fin M_ap, coef γ • W r (bvec_ap γ)‖ ^ 2 ≤ (C_f * ε) ^ 2 := by
        calc _ ≤ (Nat.factorial r : ℝ) * _ := hbd1_sq
          _ ≤ (Nat.factorial r : ℝ) * ε ^ 2 :=
              mul_le_mul_of_nonneg_left hnorm_lt.le (Nat.cast_nonneg _)
          _ ≤ C_f ^ 2 * ε ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have : (Nat.factorial r : ℝ) = Real.sqrt (Nat.factorial r : ℝ) ^ 2 :=
                (Real.sq_sqrt (Nat.cast_nonneg _)).symm
              dsimp only [C_f]; nlinarith [Real.sqrt_nonneg (Nat.factorial r : ℝ)]
          _ = (C_f * ε) ^ 2 := (mul_pow _ _ _).symm
      nlinarith [norm_nonneg (W r φ - ∑ γ : Fin M_ap, coef γ • W r (bvec_ap γ)),
        mul_nonneg hCf_pos.le hε_pos.le]
    have hbd2 : ‖W r (fun i => B η (φ i)) -
        ∑ γ : Fin M_ap, coef γ • W r (fun i => B η (bvec_ap γ i))‖ ≤ C_f * ε := by
      have hsq : ‖W r (fun i => B η (φ i)) -
          ∑ γ : Fin M_ap, coef γ • W r (fun i => B η (bvec_ap γ i))‖ ^ 2 ≤ (C_f * ε) ^ 2 := by
        calc _ ≤ (Nat.factorial r : ℝ) * _ := hbd2_sq
          _ ≤ (Nat.factorial r : ℝ) * ε ^ 2 :=
              mul_le_mul_of_nonneg_left hnorm_lt.le (Nat.cast_nonneg _)
          _ ≤ C_f ^ 2 * ε ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have : (Nat.factorial r : ℝ) = Real.sqrt (Nat.factorial r : ℝ) ^ 2 :=
                (Real.sq_sqrt (Nat.cast_nonneg _)).symm
              dsimp only [C_f]; nlinarith [Real.sqrt_nonneg (Nat.factorial r : ℝ)]
          _ = (C_f * ε) ^ 2 := (mul_pow _ _ _).symm
      nlinarith [norm_nonneg (W r (fun i => B η (φ i)) -
          ∑ γ : Fin M_ap, coef γ • W r (fun i => B η (bvec_ap γ i))),
        mul_nonneg hCf_pos.le hε_pos.le]
    have hsum_eq :
        B η (∑ γ : Fin M_ap, coef γ • W r (bvec_ap γ)) =
          ∑ γ : Fin M_ap, coef γ • W r (fun i => B η (bvec_ap γ i)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun γ _ => by rw [map_smul, hcov_ap γ]
    have htri : ‖B η (W r φ) - W r (fun i => B η (φ i))‖ ≤
        ‖B η (W r φ - ∑ γ : Fin M_ap, coef γ • W r (bvec_ap γ))‖ +
        ‖W r (fun i => B η (φ i)) - ∑ γ : Fin M_ap, coef γ • W r (fun i => B η (bvec_ap γ i))‖ := by
      have heq : B η (W r φ) - W r (fun i => B η (φ i)) =
          B η (W r φ - ∑ γ : Fin M_ap, coef γ • W r (bvec_ap γ)) -
          (W r (fun i => B η (φ i)) - ∑ γ : Fin M_ap, coef γ • W r (fun i => B η (bvec_ap γ i))) := by
        rw [map_sub, hsum_eq]; abel
      rw [heq]; exact norm_sub_le _ _
    rw [hB_iso η] at htri
    have h2Cf : 2 * (C_f * ε) = δ := by dsimp only [ε]; field_simp [hCf_pos.ne']
    linarith
  -- Step 2: Exhaust K₁ by b_n = 2m - m / (n + 2) → 2m⁻
  let b_seq : ℕ → ℝ := fun n => 2 * m - m / ((n : ℝ) + 2)
  have hb_ge : ∀ n : ℕ, m ≤ b_seq n := fun n => by
    dsimp only [b_seq]
    have h1 : m / ((n : ℝ) + 2) ≤ m := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hb_lt : ∀ n : ℕ, b_seq n < 2 * m := fun n => by
    dsimp only [b_seq]
    have hpos : 0 < m / ((n : ℝ) + 2) := by positivity
    linarith
  let A_seq : ℕ → Set X3 := fun n => {k : X3 | 0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k ≤ b_seq n}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A_seq n) := fun n => by
    have hm1 : MeasurableSet {k : X3 | 0 < k.2.2} :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_snd) |>.measurableSet
    have hcm : Continuous mass3 := by unfold mass3; fun_prop
    exact hm1.inter ((isClosed_le continuous_const hcm).measurableSet.inter
      (isClosed_le hcm continuous_const).measurableSet)
  let ψ_seq : ℕ → Fin r → H := fun n i => E (A_seq n) (ψ i)
  have hψ_seq_b : ∀ n i, μ (ψ_seq n i) {k | ¬ (0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k ≤ b_seq n)} = 0 := by
    intro n i
    have htoReal : (μ (ψ_seq n i) (A_seq n)ᶜ).toReal = 0 := by
      rw [← hE_norm (A_seq n)ᶜ (hA_meas n).compl (ψ_seq n i),
        ← hE_inter (A_seq n)ᶜ (A_seq n) (hA_meas n).compl (hA_meas n) (ψ i),
        Set.compl_inter_self, hE_norm ∅ MeasurableSet.empty (ψ i), measure_empty, ENNReal.toReal_zero]
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right
      (MeasureTheory.measure_ne_top _ _)
  have hψ_seq_K₁ : ∀ n i, ψ_seq n i ∈ K₁ := fun n i =>
    MeasureTheory.measure_mono_null
      (fun k hk => fun (h : 0 < k.2.2 ∧ m ≤ mass3 k ∧ mass3 k ≤ b_seq n) =>
        hk ⟨h.1, h.2.1, lt_of_le_of_lt h.2.2 (hb_lt n)⟩)
      (hψ_seq_b n i)
  have hψ_seq_norm_le : ∀ n i, ‖ψ_seq n i‖ ≤ ‖ψ i‖ := fun n i => by
    have hsq : ‖ψ_seq n i‖ ^ 2 ≤ ‖ψ i‖ ^ 2 := by
      rw [hE_norm (A_seq n) (hA_meas n) (ψ i), ← hμ_univ (ψ i)]
      exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    nlinarith [norm_nonneg (ψ_seq n i), norm_nonneg (ψ i)]
  -- Show ψ_seq n i → ψ i as n → ∞
  have hψ_tendsto : ∀ i : Fin r, Filter.Tendsto (fun n => ψ_seq n i) Filter.atTop (nhds (ψ i)) := by
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tendsto : Filter.Tendsto (fun n => ‖ψ_seq n i - ψ i‖ ^ 2) Filter.atTop (nhds 0) := by
      have hrew : ∀ n : ℕ, ‖ψ_seq n i - ψ i‖ ^ 2 = (μ (ψ i) (A_seq n)ᶜ).toReal := fun n => by
        rw [norm_sub_rev]; exact hnorm_sub_E (A_seq n) (hA_meas n) (ψ i)
      simp_rw [hrew]
      have hanti : Antitone (fun n : ℕ => (A_seq n)ᶜ) := fun n₁ n₂ hle k hk hmem => by
        apply hk
        refine ⟨hmem.1, hmem.2.1, hmem.2.2.trans ?_⟩
        dsimp only [b_seq]
        have hle' : (n₁ : ℝ) + 2 ≤ (n₂ : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hle 2
        have hdiv : m / ((n₂ : ℝ) + 2) ≤ m / ((n₁ : ℝ) + 2) :=
          div_le_div_of_nonneg_left hm.le (by positivity) hle'
        linarith
      have hmeas_tendsto := MeasureTheory.tendsto_measure_iInter_atTop
        (μ := μ (ψ i)) (s := fun n => (A_seq n)ᶜ) (fun n => (hA_meas n).compl.nullMeasurableSet)
        hanti ⟨0, MeasureTheory.measure_ne_top _ _⟩
      have hinter_zero : μ (ψ i) (⋂ n : ℕ, (A_seq n)ᶜ) = 0 := by
        refine MeasureTheory.measure_mono_null (fun k hk => ?_) (hψ i)
        intro ⟨hk0, hmk1, hmk2⟩
        have hgap : 0 < 2 * m - mass3 k := by linarith
        obtain ⟨N, hN⟩ := exists_nat_gt (m / (2 * m - mass3 k))
        have hmem : k ∈ A_seq N := by
          refine ⟨hk0, hmk1, ?_⟩
          dsimp only [b_seq]
          have h1 : m / ((N : ℝ) + 2) < 2 * m - mass3 k := by
            rw [div_lt_iff₀ (by positivity)]
            have h2 := (div_lt_iff₀ hgap).mp hN
            nlinarith
          linarith
        exact (Set.mem_iInter.mp hk N) hmem
      rw [hinter_zero] at hmeas_tendsto
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas_tendsto
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  -- Telescope W r (ψ_seq n) → W r ψ and W r (B η ∘ ψ_seq n) → W r (B η ∘ ψ)
  have hW_seq_tendsto : ∀ (f_seq : ℕ → Fin r → H) (f_lim : Fin r → H),
      (∀ n i, f_seq n i ∈ K₁) → (∀ i, f_lim i ∈ K₁) →
      (∀ n i, ‖f_seq n i‖ ≤ ‖f_lim i‖) →
      (∀ i, Filter.Tendsto (fun n => f_seq n i) Filter.atTop (nhds (f_lim i))) →
      Filter.Tendsto (fun n => W r (f_seq n)) Filter.atTop (nhds (W r f_lim)) := by
    intro f_seq f_lim hf_K₁ hlim_K₁ hf_le hf_tend
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M_n : ℝ := ∏ i : Fin r, (1 + ‖f_lim i‖)
    have hM_pos : 0 < M_n := Finset.prod_pos fun i _ => by linarith [norm_nonneg (f_lim i)]
    let C_f : ℝ := Real.sqrt (Nat.factorial r : ℝ) + 1
    have hCf_pos : 0 < C_f := by linarith [Real.sqrt_nonneg (Nat.factorial r : ℝ)]
    let target : ℝ := ε / (((r : ℝ) + 1) * C_f * M_n)
    have ht_pos : 0 < target := by positivity
    have hev_each : ∀ i : Fin r, ∀ᶠ n : ℕ in Filter.atTop, ‖f_seq n i - f_lim i‖ < target := fun i => by
      have := Metric.tendsto_nhds.mp (hf_tend i) target ht_pos
      simpa [dist_eq_norm] using this
    have hev_all : ∀ᶠ n : ℕ in Filter.atTop, ∀ i : Fin r, ‖f_seq n i - f_lim i‖ < target :=
      Filter.eventually_all.mpr hev_each
    filter_upwards [hev_all] with n hn
    rw [dist_eq_norm]
    cases r with
    | zero =>
      have heq : f_seq n = f_lim := funext fun i => i.elim0
      rw [heq, sub_self, norm_zero]; exact hε
    | succ r' =>
      let mix : Fin (r' + 2) → Fin (r' + 1) → H := fun k i =>
        if i.val < k.val then f_seq n i else f_lim i
      have hmix_K₁ : ∀ k i, mix k i ∈ K₁ := fun k i => by
        dsimp only [mix]; split_ifs; exact hf_K₁ n i; exact hlim_K₁ i
      have hmix0 : mix 0 = f_lim := by ext i; simp [mix]
      have hmixL : mix (Fin.last (r' + 1)) = f_seq n := by ext i; simp [mix, i.isLt]
      have htele : W (r' + 1) (f_seq n) - W (r' + 1) f_lim =
          ∑ k : Fin (r' + 1), (W (r' + 1) (mix k.succ) - W (r' + 1) (mix k.castSucc)) := by
        rw [← hmixL, ← hmix0]
        have hsum : ∀ (p : ℕ) (g : Fin (p + 1) → H),
            (∑ k : Fin p, (g k.succ - g k.castSucc)) = g (Fin.last p) - g 0 := by
          intro p; induction p with
          | zero => intro g; simp
          | succ q ih =>
            intro g
            rw [Fin.sum_univ_castSucc]
            have hrew : ∀ i : Fin q, i.castSucc.succ = i.succ.castSucc :=
              fun i => (Fin.castSucc_succ i).symm
            simp_rw [hrew]
            rw [ih (fun k => g k.castSucc)]
            simp [Fin.succ_last]
        exact (hsum (r' + 1) (fun k => W (r' + 1) (mix k))).symm
      rw [htele]
      have hstep_le : ∀ k : Fin (r' + 1),
          ‖W (r' + 1) (mix k.succ) - W (r' + 1) (mix k.castSucc)‖ ≤ C_f * M_n * target := by
        intro k
        have hupd1 : mix k.succ = Function.update (mix k.castSucc) k (f_seq n k) := by
          ext i
          by_cases hik : i = k
          · subst hik; simp [mix]
          · rw [Function.update_of_ne hik]; dsimp only [mix]
            have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
            have hiff : i.val < k.val + 1 ↔ i.val < k.val := by omega
            simp [hiff]
        have hupd0 : mix k.castSucc = Function.update (mix k.castSucc) k (f_lim k) := by
          ext i
          by_cases hik : i = k
          · subst hik; simp [mix]
          · rw [Function.update_of_ne hik]
        have hsub_eq : W (r' + 1) (mix k.succ) - W (r' + 1) (mix k.castSucc) =
            W (r' + 1) (Function.update (mix k.castSucc) k (f_seq n k - f_lim k)) := by
          calc W (r' + 1) (mix k.succ) - W (r' + 1) (mix k.castSucc)
              = W (r' + 1) (Function.update (mix k.castSucc) k (f_seq n k)) -
                W (r' + 1) (Function.update (mix k.castSucc) k (f_lim k)) := by rw [← hupd1, ← hupd0]
            _ = W (r' + 1) (Function.update (mix k.castSucc) k (f_seq n k - f_lim k)) :=
                  ((W (r' + 1)).map_update_sub (mix k.castSucc) k (f_seq n k) (f_lim k)).symm
        rw [hsub_eq]
        have hupd_K₁ : ∀ i, Function.update (mix k.castSucc) k (f_seq n k - f_lim k) i ∈ K₁ := fun i => by
          by_cases hik : i = k
          · subst hik; rw [Function.update_self]; exact hK₁_sub _ _ (hf_K₁ n i) (hlim_K₁ i)
          · rw [Function.update_of_ne hik]; exact hmix_K₁ k.castSucc i
        have hbd := W_norm_le_sqrt_factorial K₁ W hW_inner (r' + 1) _ hupd_K₁
        have hprod_le :
            (∏ i : Fin (r' + 1), ‖Function.update (mix k.castSucc) k (f_seq n k - f_lim k) i‖) ≤
              target * M_n := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
          have hrest :
              (∏ i ∈ Finset.univ.erase k,
                ‖Function.update (mix k.castSucc) k (f_seq n k - f_lim k) i‖) ≤ M_n := by
            have h1 : ∀ i ∈ Finset.univ.erase k,
                ‖Function.update (mix k.castSucc) k (f_seq n k - f_lim k) i‖ ≤ 1 + ‖f_lim i‖ := by
              intro i hi
              rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
              dsimp only [mix]; split_ifs
              · linarith [hf_le n i]
              · linarith
            calc _ ≤ ∏ i ∈ Finset.univ.erase k, (1 + ‖f_lim i‖) :=
                  Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h1
              _ ≤ ∏ i : Fin (r' + 1), (1 + ‖f_lim i‖) := by
                  rw [← Finset.mul_prod_erase Finset.univ (fun i => 1 + ‖f_lim i‖) (Finset.mem_univ k)]
                  have hpos_r : 0 ≤ ∏ i ∈ Finset.univ.erase k, (1 + ‖f_lim i‖) :=
                    Finset.prod_nonneg fun i _ => by linarith [norm_nonneg (f_lim i)]
                  nlinarith [norm_nonneg (f_lim k)]
          exact mul_le_mul (hn k).le hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) ht_pos.le
        calc ‖W (r' + 1) (Function.update (mix k.castSucc) k (f_seq n k - f_lim k))‖
            ≤ Real.sqrt (Nat.factorial (r' + 1) : ℝ) *
                ∏ i : Fin (r' + 1), ‖Function.update (mix k.castSucc) k (f_seq n k - f_lim k) i‖ := hbd
          _ ≤ C_f * (target * M_n) :=
              mul_le_mul (by dsimp only [C_f]; linarith) hprod_le
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) hCf_pos.le
          _ = C_f * M_n * target := by ring
      calc ‖∑ k : Fin (r' + 1), (W (r' + 1) (mix k.succ) - W (r' + 1) (mix k.castSucc))‖
          ≤ ∑ k : Fin (r' + 1), ‖W (r' + 1) (mix k.succ) - W (r' + 1) (mix k.castSucc)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin (r' + 1), (C_f * M_n * target) := Finset.sum_le_sum fun k _ => hstep_le k
        _ = ((r' + 1 : ℕ) : ℝ) * (C_f * M_n * target) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ < (((r' + 1 : ℕ) : ℝ) + 1) * (C_f * M_n * target) := by
            have hpos : 0 < C_f * M_n * target := by positivity
            linarith
        _ = ε := by dsimp only [target]; field_simp [hCf_pos.ne', hM_pos.ne']
  have hL1 : Filter.Tendsto (fun n => B η (W r (ψ_seq n))) Filter.atTop (nhds (B η (W r ψ))) :=
    ((B η).continuous.tendsto _).comp
      (hW_seq_tendsto ψ_seq ψ hψ_seq_K₁ hψ hψ_seq_norm_le hψ_tendsto)
  have hL2 : Filter.Tendsto (fun n => W r (fun i => B η (ψ_seq n i))) Filter.atTop
      (nhds (W r (fun i => B η (ψ i)))) :=
    hW_seq_tendsto (fun n i => B η (ψ_seq n i)) (fun i => B η (ψ i))
      (fun n i => hB_K₁ η _ (hψ_seq_K₁ n i)) (fun i => hB_K₁ η _ (hψ i))
      (fun n i => by rw [hB_iso, hB_iso]; exact hψ_seq_norm_le n i)
      (fun i => ((B η).continuous.tendsto _).comp (hψ_tendsto i))
  have hEq_n : (fun n => B η (W r (ψ_seq n))) = fun n => W r (fun i => B η (ψ_seq n i)) :=
    funext fun n => hStep_b (b_seq n) (hb_ge n) (hb_lt n) (ψ_seq n) (hψ_seq_b n)
  rw [hEq_n] at hL1
  exact tendsto_nhds_unique hL1 hL2

/-- **Section 5.4, Statement 14 (Small boosts → all boosts Lorentz covariance of `W_in, W_out`).**
Given the multilinear scattering maps `W_in, W_out` from Statement S3 (characterized by their
Cook limits on pairwise velocity-separated admissible letters) and the strongly continuous unitary
boost groups `B₁, B₂ : ℝ → (H →L[ℂ] H)` covariant with `Φ` (`B_j η (Φ L) = Φ (L.map (f ↦ f ∘ Λ_j(-η)))`),
proves full boost covariance:
`B₁ η (W_± r ψ) = W_± r (fun i => B₁ η (ψ i))` and `B₂ η (W_± r ψ) = W_± r (fun i => B₂ η (ψ i))`
for ALL `η : ℝ`, ALL `r : ℕ`, and ALL `ψ : Fin r → H` with `ψ i ∈ K₁`!
(Uses small-boost linear phase interpolation `h_s = (1 - s) h ∘ Λ⁻¹ + s h` + Step 11 A & D +
Step 12 Lemma S, then finitely many small steps along `[0, H]` via partition of unity and group law,
replacing `P1324–1355`.) -/
theorem sec5_step14_boost_covariance_of_W_in_out_proof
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
    (B₁ B₂ : ℝ → (H →L[ℂ] H))
    (L₁ L₂ : ℝ → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ)
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
    (W_in W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H) :
    let Λ₁ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)
    let Λ₂ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)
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
    -- Boost group properties & covariance with Φ (W7)
    (∀ η f x, L₁ η f x = f (Λ₁ (-η) x)) →
    (∀ η f x, L₂ η f x = f (Λ₂ (-η) x)) →
    (∀ η ψ, ‖B₁ η ψ‖ = ‖ψ‖) →
    (∀ η ψ, ‖B₂ η ψ‖ = ‖ψ‖) →
    (∀ ψ, Continuous (fun η => B₁ η ψ)) →
    (∀ ψ, Continuous (fun η => B₂ η ψ)) →
    (B₁ 0 = ContinuousLinearMap.id ℂ H) →
    (B₂ 0 = ContinuousLinearMap.id ℂ H) →
    (∀ η₁ η₂ ψ, B₁ (η₁ + η₂) ψ = B₁ η₁ (B₁ η₂ ψ)) →
    (∀ η₁ η₂ ψ, B₂ (η₁ + η₂) ψ = B₂ η₁ (B₂ η₂ ψ)) →
    (∀ η L, B₁ η (Φ L) = Φ (L.map (L₁ η))) →
    (∀ η L, B₂ η (Φ L) = Φ (L.map (L₂ η))) →
    (∀ η ψ, μ (B₁ η ψ) = MeasureTheory.Measure.map (Λ₁ η) (μ ψ)) →
    (∀ η ψ, μ (B₂ η ψ) = MeasureTheory.Measure.map (Λ₂ η) (μ ψ)) →
    -- Spectral measure, Proposition 5.3, Step 8'a, and Statement S3 conclusions for W_in, W_out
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
    (∀ ψ ∈ K₁, ∀ N : Set (ℝ × ℝ), MeasurableSet N →
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 →
      E {k : ℝ × ℝ × ℝ | (k.1, k.2.1) ∈ N} ψ = 0) →
    (∀ b : ℝ, m ≤ b → b < 2 * m →
      ∃ F_b : Finset ℝ, (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
        ∀ ψ : H, @inner ℂ H _ (Φ []) ψ = 0 →
          μ ψ {k | m ≤ mass k ∧ mass k ≤ b ∧ mass k ∉ (F_b : Set ℝ)} = 0) →
    (∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H),
      (∀ i, ψ i ∈ K₁) → (∀ j, φ j ∈ K₁) →
      @inner ℂ H _ (W_out r ψ) (W_out s φ) =
        (if h : r = s then ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ σ i)) else 0) ∧
      @inner ℂ H _ (W_in r ψ) (W_in s φ) =
        (if h : r = s then ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ σ i)) else 0)) →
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
        Filter.Tendsto (stringOf r U_l lam_l fh_l) Filter.atBot (nhds (W_in r bvec))) →
    -- Conclusion (Statement 14: full boost covariance of W_in and W_out)
    ∀ (η : ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ K₁) →
      B₁ η (W_out r ψ) = W_out r (fun i => B₁ η (ψ i)) ∧
      B₁ η (W_in r ψ) = W_in r (fun i => B₁ η (ψ i)) ∧
      B₂ η (W_out r ψ) = W_out r (fun i => B₂ η (ψ i)) ∧
      B₂ η (W_in r ψ) = W_in r (fun i => B₂ η (ψ i)) := by
  intro Λ₁ Λ₂ mink mass velOf h_rel pkt K₁ IsLetter stringOf
    hL₁ hL₂ hB₁_iso hB₂_iso hB₁_cont hB₂_cont hB₁_zero hB₂_zero hB₁_add hB₂_add
    hB₁_Φ hB₂_Φ hB₁_μ hB₂_μ
    hE_inner hE_norm hE_inter hE_disj hE_U hμ_spec hμ_cone hμ_vac h8a hProp53
    hW_inner hW_lim η r ψ hψ
  have hW_out_lim : ∀ (r' : ℕ) (α β : ℝ), 0 < α → α < m → α < β → β - α < m →
      ∀ (U_l : Fin r' → List (SchwartzMap X3 ℂ))
        (lam_l : Fin r' → ℝ) (fh_l : Fin r' → X3 → ℂ)
        (c_l d_l lo_l hi_l : Fin r' → X3),
        (∀ j, (∀ f ∈ U_l j, HasCompactSupport (f : X3 → ℂ)) ∧
          m ≤ lam_l j ∧ lam_l j < 2 * m ∧
          ContDiff ℝ (⊤ : ℕ∞) (fh_l j) ∧
          tsupport (fh_l j) ⊆ openBox3 (c_l j) (d_l j) ∧
          (∀ k ∈ Set.Icc (c_l j) (d_l j), 0 < k.2.2 ∧ α ^ 2 < mink3 k k ∧ mink3 k k < β ^ 2) ∧
          (∀ v, μ v {k | k ∈ Set.Icc (c_l j) (d_l j) ∧ mass3 k ≠ lam_l j} = 0) ∧
          (∀ k ∈ Set.Icc (c_l j) (d_l j),
            ((vel3 (lam_l j) k).1, (vel3 (lam_l j) k).2, (1 : ℝ)) ∈ Set.Icc (lo_l j) (hi_l j))) →
        (∀ i j, i ≠ j →
          ∀ w ∈ Set.Icc (lo_l i) (hi_l i), ∀ w' ∈ Set.Icc (lo_l j) (hi_l j),
            (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) →
        Filter.Tendsto
          (fun t : ℝ => ∫ x : Fin r' → X3,
            (∏ j : Fin r', ∫ k : X3,
              fh_l j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
              Φ (List.ofFn (fun j : Fin r' => (U_l j).map (T (x j)))).flatten ∂volume)
          Filter.atTop
          (nhds (W_out r' fun j =>
            ∫ x : X3, (∫ k : X3, fh_l j k * ph3 (-(mink3 k x)) ∂volume) •
              Φ ((U_l j).map (T x)) ∂volume)) := by
    intro r' α β hα hαm hαβ hβα U_l lam_l fh_l c_l d_l lo_l hi_l hL hs
    have h := (hW_lim r' α β hα hαm hαβ hβα U_l lam_l fh_l c_l d_l lo_l hi_l hL hs).1
    simpa [stringOf, pkt, h_rel, mink, ph3, hRel3, mink3] using h
  have hW_in_lim : ∀ (r' : ℕ) (α β : ℝ), 0 < α → α < m → α < β → β - α < m →
      ∀ (U_l : Fin r' → List (SchwartzMap X3 ℂ))
        (lam_l : Fin r' → ℝ) (fh_l : Fin r' → X3 → ℂ)
        (c_l d_l lo_l hi_l : Fin r' → X3),
        (∀ j, (∀ f ∈ U_l j, HasCompactSupport (f : X3 → ℂ)) ∧
          m ≤ lam_l j ∧ lam_l j < 2 * m ∧
          ContDiff ℝ (⊤ : ℕ∞) (fh_l j) ∧
          tsupport (fh_l j) ⊆ openBox3 (c_l j) (d_l j) ∧
          (∀ k ∈ Set.Icc (c_l j) (d_l j), 0 < k.2.2 ∧ α ^ 2 < mink3 k k ∧ mink3 k k < β ^ 2) ∧
          (∀ v, μ v {k | k ∈ Set.Icc (c_l j) (d_l j) ∧ mass3 k ≠ lam_l j} = 0) ∧
          (∀ k ∈ Set.Icc (c_l j) (d_l j),
            ((vel3 (lam_l j) k).1, (vel3 (lam_l j) k).2, (1 : ℝ)) ∈ Set.Icc (lo_l j) (hi_l j))) →
        (∀ i j, i ≠ j →
          ∀ w ∈ Set.Icc (lo_l i) (hi_l i), ∀ w' ∈ Set.Icc (lo_l j) (hi_l j),
            (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) →
        Filter.Tendsto
          (fun t : ℝ => ∫ x : Fin r' → X3,
            (∏ j : Fin r', ∫ k : X3,
              fh_l j k * ph3 (t * hRel3 (lam_l j) k - mink3 k (x j)) ∂volume) •
              Φ (List.ofFn (fun j : Fin r' => (U_l j).map (T (x j)))).flatten ∂volume)
          Filter.atBot
          (nhds (W_in r' fun j =>
            ∫ x : X3, (∫ k : X3, fh_l j k * ph3 (-(mink3 k x)) ∂volume) •
              Φ ((U_l j).map (T x)) ∂volume)) := by
    intro r' α β hα hαm hαβ hβα U_l lam_l fh_l c_l d_l lo_l hi_l hL hs
    have h := (hW_lim r' α β hα hαm hαβ hβα U_l lam_l fh_l c_l d_l lo_l hi_l hL hs).2
    simpa [stringOf, pkt, h_rel, mink, ph3, hRel3, mink3] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact boost_cov_single false m hm Φ T hT conjS hconj hlin hbound hvac_norm hshift hdense hloc
      U hU_iso hU_zero hU_add hU_cont hU_Φ B₁ L₁ hL₁ hB₁_iso hB₁_cont hB₁_zero hB₁_add hB₁_Φ
      E μ hB₁_μ hE_inner hE_norm hE_inter hE_disj hE_U hμ_spec hμ_cone hμ_vac h8a hProp53
      W_out (fun r' s' u v hu hv => (hW_inner r' s' u v hu hv).1) Filter.atTop (Or.inl rfl)
      hW_out_lim η r ψ hψ
  · exact boost_cov_single false m hm Φ T hT conjS hconj hlin hbound hvac_norm hshift hdense hloc
      U hU_iso hU_zero hU_add hU_cont hU_Φ B₁ L₁ hL₁ hB₁_iso hB₁_cont hB₁_zero hB₁_add hB₁_Φ
      E μ hB₁_μ hE_inner hE_norm hE_inter hE_disj hE_U hμ_spec hμ_cone hμ_vac h8a hProp53
      W_in (fun r' s' u v hu hv => (hW_inner r' s' u v hu hv).2) Filter.atBot (Or.inr rfl)
      hW_in_lim η r ψ hψ
  · exact boost_cov_single true m hm Φ T hT conjS hconj hlin hbound hvac_norm hshift hdense hloc
      U hU_iso hU_zero hU_add hU_cont hU_Φ B₂ L₂ hL₂ hB₂_iso hB₂_cont hB₂_zero hB₂_add hB₂_Φ
      E μ hB₂_μ hE_inner hE_norm hE_inter hE_disj hE_U hμ_spec hμ_cone hμ_vac h8a hProp53
      W_out (fun r' s' u v hu hv => (hW_inner r' s' u v hu hv).1) Filter.atTop (Or.inl rfl)
      hW_out_lim η r ψ hψ
  · exact boost_cov_single true m hm Φ T hT conjS hconj hlin hbound hvac_norm hshift hdense hloc
      U hU_iso hU_zero hU_add hU_cont hU_Φ B₂ L₂ hL₂ hB₂_iso hB₂_cont hB₂_zero hB₂_add hB₂_Φ
      E μ hB₂_μ hE_inner hE_norm hE_inter hE_disj hE_U hμ_spec hμ_cone hμ_vac h8a hProp53
      W_in (fun r' s' u v hu hv => (hW_inner r' s' u v hu hv).2) Filter.atBot (Or.inr rfl)
      hW_in_lim η r ψ hψ

end IsingStableParticles.Proofs

end
