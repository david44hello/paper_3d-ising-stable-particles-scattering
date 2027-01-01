-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5: glue lemmas `g1`--`g5` from the reconstruction clauses `W1`--`W8`

The input is a family of projections `E A`, scalar spectral measures `μ ψ` with
`μ ψ A = ⟪ψ, E A ψ⟫`, translations `U`, boosts `B₁`, `B₂` and the semigroup `R_t`.

1. **Uniqueness.** A finite measure on `ℝ × ℝ × ℝ` is determined by the integrals of
 `exp (i mink k a)`; this is the uniqueness theorem for characteristic functions. It gives
 the boost covariance `g1` and shows that the spectral measure of the vacuum is a point mass.
2. **Commutation.** `V = 2 E A - 1` is a self-adjoint involution and `μ (V ψ) = μ ψ`. Hence
 every operator whose quadratic form `⟪ψ, T ψ⟫` depends on `μ ψ` only commutes with `V`, and
 so with `E A`. This covers `U a` and `R_t t` at once.
3. **Functional calculus.** The map `∑ c_A 1_A ↦ ∑ c_A E A ψ` preserves inner products, and the
 indicators span a dense subspace of `L²(μ ψ)`; extend by density.
4. **Vacuum and support.** Split `ψ = c Φ + ψ'` with `ψ'` orthogonal to the vacuum `Φ`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-- A finite measure on `ℝ × ℝ × ℝ` is determined by its Minkowski Fourier transform. -/
theorem w11Glue_measure_ext (ν₁ ν₂ : MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [MeasureTheory.IsFiniteMeasure ν₁] [MeasureTheory.IsFiniteMeasure ν₂]
    (h : ∀ a : ℝ × ℝ × ℝ,
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I *
        ((k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1 : ℝ) : ℂ)) ∂ν₁ =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I *
        ((k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1 : ℝ) : ℂ)) ∂ν₂) :
    ν₁ = ν₂ := by
  refine MeasureTheory.Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [MeasureTheory.charFunDual_apply, MeasureTheory.charFunDual_apply]
  have hexp : ∀ k : ℝ × ℝ × ℝ, Complex.exp ((L k : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((k.2.2 * L (0, 0, 1) - k.1 * (-L (1, 0, 0)) -
        k.2.1 * (-L (0, 1, 0)) : ℝ) : ℂ)) := by
    intro k
    have hk : k = k.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + k.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        k.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hLk : L k = k.2.2 * L (0, 0, 1) - k.1 * (-L (1, 0, 0)) - k.2.1 * (-L (0, 1, 0)) := by
      conv_lhs => rw [hk]
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    rw [hLk, mul_comm]
  simp_rw [hexp]
  exact h (-L (1, 0, 0), -L (0, 1, 0), L (0, 0, 1))

section Operators

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `⟪ψ, ψ⟫ = ‖ψ‖²`, with the complex coercion of a real number. -/
theorem w11Glue_inner_self (ψ : H) : @inner ℂ H _ ψ ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- If `V` has adjoint `V'` with `V V' = 1` and the quadratic form of `T` is `V`-invariant, then
`T` commutes with `V`. -/
theorem w11Glue_comm (T V V' : H →L[ℂ] H)
    (hadj : ∀ ψ φ, @inner ℂ H _ (V ψ) φ = @inner ℂ H _ ψ (V' φ))
    (hinv : ∀ ψ, V (V' ψ) = ψ)
    (hq : ∀ ψ, @inner ℂ H _ (V ψ) (T (V ψ)) = @inner ℂ H _ ψ (T ψ)) (ψ : H) :
    T (V ψ) = V (T ψ) := by
  have hmap : (V'.comp (T.comp V)).toLinearMap = T.toLinearMap := by
    refine (ext_inner_map _ _).1 fun x => ?_
    change @inner ℂ H _ (V' (T (V x))) x = @inner ℂ H _ (T x) x
    rw [← inner_conj_symm, ← hadj, hq, inner_conj_symm]
  have happ : V' (T (V ψ)) = T ψ := LinearMap.congr_fun hmap ψ
  rw [← happ, hinv]

/-- An operator that preserves norms preserves inner products. -/
theorem w11Glue_inner_of_norm (V : H →L[ℂ] H) (hV : ∀ ψ, ‖V ψ‖ = ‖ψ‖) (ψ φ : H) :
    @inner ℂ H _ (V ψ) (V φ) = @inner ℂ H _ ψ φ :=
  LinearIsometry.inner_map_map ⟨V.toLinearMap, hV⟩ ψ φ

/-- Linear combinations of two families with the same Gram matrix have the same inner
products. -/
theorem w11Glue_lc_inner {ι H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (v : ι → H₁) (w : ι → H₂)
    (hvw : ∀ i j, @inner ℂ H₁ _ (v i) (v j) = @inner ℂ H₂ _ (w i) (w j)) (x y : ι →₀ ℂ) :
    @inner ℂ H₁ _ (Finsupp.linearCombination ℂ v x) (Finsupp.linearCombination ℂ v y) =
      @inner ℂ H₂ _ (Finsupp.linearCombination ℂ w x) (Finsupp.linearCombination ℂ w y) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, hvw]

end Operators

section Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
  (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))

/-- Products of spectral projections. -/
theorem w11Glue_inner_proj
    (hEadj : ∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ))
    (hEinter : ∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ))
    {A B : Set (ℝ × ℝ × ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) (ψ φ : H) :
    @inner ℂ H _ (E A ψ) (E B φ) = @inner ℂ H _ ψ (E (A ∩ B) φ) := by
  rw [hEadj A hA, hEinter A B hA hB]

/-- `‖E A ψ‖² = μ ψ A`. -/
theorem w11Glue_norm_sq
    (hμE : ∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ))
    (hEadj : ∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ))
    (hEinter : ∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ))
    {A : Set (ℝ × ℝ × ℝ)} (hA : MeasurableSet A) (ψ : H) :
    ‖E A ψ‖ ^ 2 = (μ ψ A).toReal := by
  have hself := w11Glue_inner_proj E hEadj hEinter hA hA ψ ψ
  rw [Set.inter_self, ← hμE A hA ψ, w11Glue_inner_self] at hself
  exact Complex.ofReal_injective hself

/-- A null set of `μ ψ` is annihilated by its projection, and conversely. -/
theorem w11Glue_proj_eq_zero_iff [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
    (hμE : ∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ))
    (hEadj : ∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ))
    (hEinter : ∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ))
    {A : Set (ℝ × ℝ × ℝ)} (hA : MeasurableSet A) (ψ : H) :
    E A ψ = 0 ↔ μ ψ A = 0 := by
  have hsq := w11Glue_norm_sq E μ hμE hEadj hEinter hA ψ
  constructor
  · intro hzero
    rw [hzero, norm_zero, zero_pow two_ne_zero] at hsq
    exact ((ENNReal.toReal_eq_zero_iff _).1 hsq.symm).resolve_right (MeasureTheory.measure_ne_top _ _)
  · intro hzero
    rw [hzero, ENNReal.toReal_zero] at hsq
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)

/-- An operator whose quadratic form depends only on the spectral measure commutes with all
spectral projections. -/
theorem w11Glue_proj_comm [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
    (hμE : ∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ))
    (hEadj : ∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ))
    (hEinter : ∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ))
    (T : H →L[ℂ] H) (F : MeasureTheory.Measure (ℝ × ℝ × ℝ) → ℂ)
    (hT : ∀ ψ, @inner ℂ H _ ψ (T ψ) = F (μ ψ))
    {A : Set (ℝ × ℝ × ℝ)} (hA : MeasurableSet A) (ψ : H) :
    T (E A ψ) = E A (T ψ) := by
  let V : H →L[ℂ] H := (2 : ℂ) • E A - ContinuousLinearMap.id ℂ H
  have hVapp : ∀ φ, V φ = (2 : ℂ) • E A φ - φ := fun φ => rfl
  have hidem : ∀ φ, E A (E A φ) = E A φ := fun φ => by
    rw [← hEinter A A hA hA, Set.inter_self]
  have hVadj : ∀ φ χ, @inner ℂ H _ (V φ) χ = @inner ℂ H _ φ (V χ) := by
    intro φ χ
    rw [hVapp, hVapp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      hEadj A hA, Complex.conj_ofNat]
  have hVinv : ∀ φ, V (V φ) = φ := by
    intro φ
    rw [hVapp (V φ), hVapp φ, map_sub, map_smul, hidem]
    module
  have hVnorm : ∀ φ, ‖V φ‖ = ‖φ‖ := by
    intro φ
    have hself : @inner ℂ H _ (V φ) (V φ) = @inner ℂ H _ φ φ := by rw [hVadj, hVinv]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hself
    have hsq : ‖V φ‖ ^ 2 = ‖φ‖ ^ 2 := by exact_mod_cast hself
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hVμ : ∀ φ, μ (V φ) = μ φ := by
    intro φ
    refine MeasureTheory.Measure.ext fun B hB => ?_
    have hcomm : E B (V φ) = V (E B φ) := by
      rw [hVapp, hVapp, map_sub, map_smul, ← hEinter B A hB hA, ← hEinter A B hA hB,
        Set.inter_comm]
    have hsq : (μ (V φ) B).toReal = (μ φ B).toReal := by
      rw [← w11Glue_norm_sq E μ hμE hEadj hEinter hB, ← w11Glue_norm_sq E μ hμE hEadj hEinter hB,
        hcomm, hVnorm]
    exact (ENNReal.toReal_eq_toReal_iff' (MeasureTheory.measure_ne_top _ _)
      (MeasureTheory.measure_ne_top _ _)).1 hsq
  have hcommV := w11Glue_comm T V V hVadj hVinv (fun φ => by rw [hT, hT, hVμ]) ψ
  rw [hVapp, hVapp, map_sub, map_smul] at hcommV
  exact smul_right_injective H (two_ne_zero (α := ℂ)) (sub_left_injective hcommV)

end Spectral

section FunctionalCalculus

/-- Indicators span a dense subspace of `L²` of a finite measure. -/
theorem w11Glue_dense_indicators {X : Type} [MeasurableSpace X] (ν : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure ν] :
    DenseRange (Finsupp.linearCombination ℂ (fun A : {A : Set X // MeasurableSet A} =>
      MeasureTheory.indicatorConstLp 2 A.2 (MeasureTheory.measure_ne_top ν A.1) (1 : ℂ))) := by
  let T := Finsupp.linearCombination ℂ (fun A : {A : Set X // MeasurableSet A} =>
      MeasureTheory.indicatorConstLp 2 A.2 (MeasureTheory.measure_ne_top ν A.1) (1 : ℂ))
  change DenseRange T
  have hmem : ∀ f : MeasureTheory.Lp ℂ 2 ν, f ∈ (LinearMap.range T).topologicalClosure := by
    intro f
    refine MeasureTheory.Lp.induction ENNReal.ofNat_ne_top
      (fun g => g ∈ (LinearMap.range T).topologicalClosure) ?_ ?_ ?_ f
    · intro c s hs hμs
      refine Submodule.le_topologicalClosure _ ⟨Finsupp.single ⟨s, hs⟩ c, ?_⟩
      change Finsupp.linearCombination ℂ _ _ = _
      rw [Finsupp.linearCombination_single, MeasureTheory.Lp.simpleFunc.coe_indicatorConst,
        MeasureTheory.indicatorConstLp, MeasureTheory.indicatorConstLp,
        ← MeasureTheory.MemLp.toLp_const_smul]
      congr 1
      ext k
      by_cases hk : k ∈ s <;> simp [hk]
    · intro g₁ g₂ hg₁ hg₂ _ h₁ h₂
      exact Submodule.add_mem _ h₁ h₂
    · exact Submodule.isClosed_topologicalClosure _
  intro f
  exact hmem f

/-- Restriction of an indicator class to a measurable set. -/
theorem w11Glue_restrict_indicator {X : Type} [MeasurableSpace X] (ν : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure ν] (A : Set X) {B : Set X} (hB : MeasurableSet B) :
    MeasureTheory.LpToLpRestrictCLM X ℂ ℂ ν 2 A
      (MeasureTheory.indicatorConstLp 2 hB (MeasureTheory.measure_ne_top ν B) (1 : ℂ)) =
    MeasureTheory.indicatorConstLp 2 hB
      (MeasureTheory.measure_ne_top (ν.restrict A) B) (1 : ℂ) := by
  refine MeasureTheory.Lp.ext ?_
  refine (MeasureTheory.LpToLpRestrictCLM_coeFn ℂ A _).trans ?_
  have hleft := MeasureTheory.ae_restrict_of_ae (s := A)
    (MeasureTheory.indicatorConstLp_coeFn (p := 2) (hs := hB)
      (hμs := MeasureTheory.measure_ne_top ν B) (c := (1 : ℂ)))
  have hright := MeasureTheory.indicatorConstLp_coeFn (p := 2) (hs := hB)
    (hμs := MeasureTheory.measure_ne_top (ν.restrict A) B) (c := (1 : ℂ))
  filter_upwards [hleft, hright] with k hk₁ hk₂
  rw [hk₁, hk₂]

/-- The square norm of a restriction, as a lower integral. -/
theorem w11Glue_restrict_norm_sq {X : Type} [MeasurableSpace X] (ν : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure ν] (A : Set X) (f : MeasureTheory.Lp ℂ 2 ν) :
    ENNReal.ofReal (‖MeasureTheory.LpToLpRestrictCLM X ℂ ℂ ν 2 A f‖ ^ 2) =
      ∫⁻ k in A, ENNReal.ofReal (‖(f : X → ℂ) k‖ ^ 2) ∂ν := by
  have hae := MeasureTheory.LpToLpRestrictCLM_coeFn (μ := ν) (p := 2) ℂ A f
  have hint : MeasureTheory.Integrable (fun k => ‖(f : X → ℂ) k‖ ^ 2) (ν.restrict A) :=
    ((MeasureTheory.Lp.memLp f).restrict A).integrable_norm_pow two_ne_zero
  have hnorm : ‖MeasureTheory.LpToLpRestrictCLM X ℂ ℂ ν 2 A f‖ ^ 2 =
      ∫ k in A, ‖(f : X → ℂ) k‖ ^ 2 ∂ν := by
    have hself := MeasureTheory.L2.inner_def (𝕜 := ℂ)
      (MeasureTheory.LpToLpRestrictCLM X ℂ ℂ ν 2 A f)
      (MeasureTheory.LpToLpRestrictCLM X ℂ ℂ ν 2 A f)
    rw [w11Glue_inner_self] at hself
    have hcongr : ∫ k in A, @inner ℂ ℂ _
          ((MeasureTheory.LpToLpRestrictCLM X ℂ ℂ ν 2 A f : X → ℂ) k)
          ((MeasureTheory.LpToLpRestrictCLM X ℂ ℂ ν 2 A f : X → ℂ) k) ∂ν =
        ∫ k in A, ((‖(f : X → ℂ) k‖ ^ 2 : ℝ) : ℂ) ∂ν := by
      refine MeasureTheory.integral_congr_ae (hae.mono fun k hk => ?_)
      change @inner ℂ ℂ _ _ _ = _
      rw [hk, w11Glue_inner_self]
    rw [hcongr, integral_complex_ofReal] at hself
    exact Complex.ofReal_injective hself
  rw [hnorm, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun k => sq_nonneg _)]

/-- **Functional calculus.** The map `1_A ↦ E A ψ` extends to an isometry `L²(μ ψ) → H`. -/
theorem w11Glue_functional_calculus
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
    (hμE : ∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ))
    (hEadj : ∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ))
    (hEinter : ∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ))
    (Ω ψ : H)
    (hΩ : ∀ A, MeasurableSet A → @inner ℂ H _ Ω ψ = 0 → @inner ℂ H _ Ω (E A ψ) = 0) :
    ∃ Φ_fc : MeasureTheory.Lp ℂ 2 (μ ψ) →L[ℂ] H,
      (∀ f g, @inner ℂ H _ (Φ_fc f) (Φ_fc g) = @inner ℂ _ _ f g) ∧
      (∀ f (A : Set (ℝ × ℝ × ℝ)), MeasurableSet A →
        μ (Φ_fc f) A = ∫⁻ k in A, ENNReal.ofReal (‖(f : (ℝ × ℝ × ℝ) → ℂ) k‖ ^ 2) ∂(μ ψ)) ∧
      (∀ f, @inner ℂ H _ Ω ψ = 0 → @inner ℂ H _ Ω (Φ_fc f) = 0) := by
  let ind : {A : Set (ℝ × ℝ × ℝ) // MeasurableSet A} → MeasureTheory.Lp ℂ 2 (μ ψ) := fun A =>
    MeasureTheory.indicatorConstLp 2 A.2 (MeasureTheory.measure_ne_top (μ ψ) A.1) (1 : ℂ)
  let vec : {A : Set (ℝ × ℝ × ℝ) // MeasurableSet A} → H := fun A => E A.1 ψ
  let T := Finsupp.linearCombination ℂ ind
  let S := Finsupp.linearCombination ℂ vec
  have hdense : DenseRange T := w11Glue_dense_indicators (μ ψ)
  have hgram : ∀ A B, @inner ℂ H _ (vec A) (vec B) = @inner ℂ _ _ (ind A) (ind B) := by
    intro A B
    change @inner ℂ H _ (E A.1 ψ) (E B.1 ψ) = @inner ℂ _ _
      (MeasureTheory.indicatorConstLp 2 A.2 _ (1 : ℂ))
      (MeasureTheory.indicatorConstLp 2 B.2 _ (1 : ℂ))
    rw [w11Glue_inner_proj E hEadj hEinter A.2 B.2, ← hμE _ (A.2.inter B.2),
      MeasureTheory.L2.inner_indicatorConstLp_one_indicatorConstLp_one]
    rfl
  have hST : ∀ x y, @inner ℂ H _ (S x) (S y) = @inner ℂ _ _ (T x) (T y) :=
    w11Glue_lc_inner vec ind hgram
  have hSTnorm : ∀ x, ‖S x‖ ≤ 1 * ‖T x‖ := by
    intro x
    have hself := hST x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hself
    have hsq : ‖S x‖ ^ 2 = ‖T x‖ ^ 2 := by exact_mod_cast hself
    rw [one_mul]
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq).le
  let Φ_fc : MeasureTheory.Lp ℂ 2 (μ ψ) →L[ℂ] H := S.extendOfNorm T
  have hΦ : ∀ x, Φ_fc (T x) = S x := LinearMap.extendOfNorm_eq hdense ⟨1, hSTnorm⟩
  refine ⟨Φ_fc, ?_, ?_, ?_⟩
  · intro f g
    refine hdense.induction_on₂ (p := fun f g =>
      @inner ℂ H _ (Φ_fc f) (Φ_fc g) = @inner ℂ _ _ f g) ?_ ?_ f g
    · exact isClosed_eq
        ((Φ_fc.continuous.comp continuous_fst).inner (Φ_fc.continuous.comp continuous_snd))
        (continuous_fst.inner continuous_snd)
    · intro x y
      rw [hΦ, hΦ, hST]
  · intro f A hA
    let R := MeasureTheory.LpToLpRestrictCLM (ℝ × ℝ × ℝ) ℂ ℂ (μ ψ) 2 A
    have hgramA : ∀ B C, @inner ℂ H _ (E A (vec B)) (E A (vec C)) =
        @inner ℂ _ _ (R (ind B)) (R (ind C)) := by
      intro B C
      have hRB : ∀ D, R (ind D) = MeasureTheory.indicatorConstLp 2 D.2
          (MeasureTheory.measure_ne_top ((μ ψ).restrict A) D.1) (1 : ℂ) := fun D =>
        w11Glue_restrict_indicator (μ ψ) A D.2
      change @inner ℂ H _ (E A (E B.1 ψ)) (E A (E C.1 ψ)) = _
      rw [hRB, hRB, MeasureTheory.L2.inner_indicatorConstLp_one_indicatorConstLp_one,
        ← hEinter A _ hA B.2, ← hEinter A _ hA C.2,
        w11Glue_inner_proj E hEadj hEinter (hA.inter B.2) (hA.inter C.2),
        ← hμE _ ((hA.inter B.2).inter (hA.inter C.2)), MeasureTheory.measureReal_def,
        MeasureTheory.Measure.restrict_apply (B.2.inter C.2)]
      have hset : A ∩ B.1 ∩ (A ∩ C.1) = B.1 ∩ C.1 ∩ A := by
        ext k
        simp only [Set.mem_inter_iff]
        tauto
      rw [hset]
      rfl
    have hall : ∀ g, ‖E A (Φ_fc g)‖ ^ 2 = ‖R g‖ ^ 2 := by
      intro g
      refine hdense.induction_on (p := fun g => ‖E A (Φ_fc g)‖ ^ 2 = ‖R g‖ ^ 2) g ?_ ?_
      · exact isClosed_eq (((E A).continuous.comp Φ_fc.continuous).norm.pow 2)
          (R.continuous.norm.pow 2)
      · intro x
        have hEx : E A (Φ_fc (T x)) =
            Finsupp.linearCombination ℂ (fun B => E A (vec B)) x := by
          rw [hΦ]
          change E A (Finsupp.linearCombination ℂ vec x) = _
          simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
        have hRx : R (T x) = Finsupp.linearCombination ℂ (fun B => R (ind B)) x := by
          change R (Finsupp.linearCombination ℂ ind x) = _
          simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
        have hself := w11Glue_lc_inner (fun B => E A (vec B)) (fun B => R (ind B)) hgramA x x
        rw [← hEx, ← hRx, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hself
        exact_mod_cast hself
    rw [← w11Glue_restrict_norm_sq (μ ψ) A f, ← hall f,
      w11Glue_norm_sq E μ hμE hEadj hEinter hA,
      ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)]
  · intro f hortho
    refine hdense.induction_on (p := fun g => @inner ℂ H _ Ω (Φ_fc g) = 0) f ?_ ?_
    · exact isClosed_eq (continuous_const.inner Φ_fc.continuous) continuous_const
    · intro x
      rw [hΦ]
      change @inner ℂ H _ Ω (Finsupp.linearCombination ℂ vec x) = 0
      rw [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum]
      refine Finset.sum_eq_zero fun B _ => ?_
      rw [inner_smul_right, hΩ B.1 B.2 hortho, mul_zero]

end FunctionalCalculus

section Covariance

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Boost covariance.** If `B` is isometric and intertwines `U a` with `U (Λ a)`, and `Λ'` is
the inverse and the Minkowski transpose of `Λ`, then `μ (B ψ) = Λ_* μ ψ`. -/
theorem w11Glue_boost
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)) (B : H →L[ℂ] H)
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
    (Λ Λ' : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) (hΛ : Measurable Λ)
    (hinv : ∀ a, Λ (Λ' a) = a)
    (htrans : ∀ k a : ℝ × ℝ × ℝ,
      (Λ k).2.2 * a.2.2 - (Λ k).1 * a.1 - (Λ k).2.1 * a.2.1 =
        k.2.2 * (Λ' a).2.2 - k.1 * (Λ' a).1 - k.2.1 * (Λ' a).2.1)
    (hBiso : ∀ ψ, ‖B ψ‖ = ‖ψ‖)
    (hBU : ∀ a ψ, B (U a ψ) = U (Λ a) (B ψ))
    (hUμ : ∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I *
        ((k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1 : ℝ) : ℂ)) ∂(μ ψ)) (ψ : H) :
    μ (B ψ) = MeasureTheory.Measure.map Λ (μ ψ) := by
  refine w11Glue_measure_ext _ _ fun a => ?_
  have hBUa : U a (B ψ) = B (U (Λ' a) ψ) := by rw [hBU, hinv]
  rw [← hUμ, hBUa, w11Glue_inner_of_norm B hBiso, hUμ, MeasureTheory.integral_map hΛ.aemeasurable]
  · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change Complex.exp _ = Complex.exp _
    rw [htrans]
  · exact Continuous.aestronglyMeasurable (by fun_prop)

end Covariance

/-- **Section 5, Glue Lemmas `g1`–`g5` (and Lean statement of Cited Reconstruction Premise `(R)`).**
Takes a model `(H, Φ, U, B₁, B₂, R_t, p_ord, E, μ)` satisfying clauses `W1`–`W9` of the cited
reconstruction premise `(R)` (`[OSII, E'' -> R']`, `[OSI]`, `[Jaffe, Cor. VII.2]`, joint spectral
theorem for `U`), and proves all five glue lemmas `g1`–`g5` needed to feed Steps `7'/8'`, `12`,
`13`, `S1–S3`, `14`, and `2P` with zero additional assumptions:
- **`g1`:** Boost covariance of the spectral measures `μ (B_j η ψ) = Measure.map (Λ_j η) (μ ψ)`
 (via uniqueness of Fourier transforms of finite Borel measures on `ℝ³`);
- **`g2`:** Spectral projection properties from self-adjoint idempotent `E`:
 `‖E A ψ‖² = (μ ψ A).toReal`, `Disjoint A B → ⟪E A ψ₁, E B ψ₂⟫ = 0`, `U a (E A ψ) = E A (U a ψ)`,
 `R_t t (E A ψ) = E A (R_t t ψ)`, `⟪Φ [], ψ⟫ = 0 → ⟪Φ [], E A ψ⟫ = 0`, and `B_j η (Φ []) = Φ []`;
- **`g3`:** Functional calculus `Φ_fc : Lp ℂ 2 (μ ψ) →L[ℂ] H` isometric with
 `μ (Φ_fc f) A = ∫⁻ k in A, ENNReal.ofReal (‖f k‖²) ∂(μ ψ)` and preserving `⊥ Φ []`;
- **`g4`:** Unique vacuum `hvac`: `μ ψ {k | k ≠ 0} = 0 → ∃ c : ℂ, ψ = c • Φ []`;
- **`g5`:** Full spectral support `hspec` (assuming Step 7' `mass ≥ m` off the vacuum):
 `∀ ψ, μ ψ {k | ¬ (k = 0 ∨ (0 < k.2.2 ∧ m² ≤ mink k k))} = 0`. -/
theorem sec5_glue_g1_to_g5_from_reconstruction_W1_to_W8_proof
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (m : ℝ) (hm : 0 < m)
    (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (B₁ B₂ : ℝ → (H →L[ℂ] H))
    (R_t : ℝ → (H →L[ℂ] H))
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)] :
    let Λ₁ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)
    let Λ₂ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k a =>
      k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
    -- W3 + W7 + W8 clauses of (R)
    ‖Φ []‖ = 1 →
    U (0, 0, 0) = ContinuousLinearMap.id ℂ H →
    (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) →
    (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) →
    (∀ ψ, Continuous (fun a => U a ψ)) →
    (∀ a, U a (Φ []) = Φ []) →
    (B₁ 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B₁ (η + η') ψ = B₁ η (B₁ η' ψ)) ∧
     (∀ η ψ, ‖B₁ η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B₁ η ψ)) ∧
     (∀ η a ψ, B₁ η (U a ψ) = U (Λ₁ η a) (B₁ η ψ)) ∧ (∀ η, B₁ η (Φ []) = Φ [])) →
    (B₂ 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B₂ (η + η') ψ = B₂ η (B₂ η' ψ)) ∧
     (∀ η ψ, ‖B₂ η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B₂ η ψ)) ∧
     (∀ η a ψ, B₂ η (U a ψ) = U (Λ₂ η a) (B₂ η ψ)) ∧ (∀ η, B₂ η (Φ []) = Φ [])) →
    (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)) →
    (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)) →
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ ψ)) →
    (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
      ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ ψ) : ℝ) : ℂ)) →
    (∀ ψ, μ ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) →
    (∀ ψ, @inner ℂ H _ (Φ []) ψ = 0 → μ ψ {k | k.2.2 < m} = 0) →
    -- Conclusions: g1, g2, g3, g4, and g5 (g5 takes Step 7' off-vacuum mass gap)
    -- (g1) Boost covariance of spectral measures
    ((∀ η ψ, μ (B₁ η ψ) = MeasureTheory.Measure.map (Λ₁ η) (μ ψ)) ∧
     (∀ η ψ, μ (B₂ η ψ) = MeasureTheory.Measure.map (Λ₂ η) (μ ψ))) ∧
    -- (g2) Spectral projection identities
    ((∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal) ∧
     (∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
       ∀ ψ₁ ψ₂, @inner ℂ H _ (E A ψ₁) (E B ψ₂) = 0) ∧
     (∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)) ∧
     (∀ A, MeasurableSet A → ∀ t, 0 ≤ t → ∀ ψ, R_t t (E A ψ) = E A (R_t t ψ)) ∧
     (∀ A, MeasurableSet A → ∀ ψ, @inner ℂ H _ (Φ []) ψ = 0 → @inner ℂ H _ (Φ []) (E A ψ) = 0)) ∧
    -- (g3) Functional calculus L²(μ ψ) →L[ℂ] H
    (∀ ψ, ∃ Φ_fc : MeasureTheory.Lp ℂ 2 (μ ψ) →L[ℂ] H,
      (∀ f g, @inner ℂ H _ (Φ_fc f) (Φ_fc g) = @inner ℂ _ _ f g) ∧
      (∀ f (A : Set (ℝ × ℝ × ℝ)), MeasurableSet A →
        μ (Φ_fc f) A = ∫⁻ k in A, ENNReal.ofReal (‖(f : (ℝ × ℝ × ℝ) → ℂ) k‖ ^ 2) ∂(μ ψ)) ∧
      (∀ f, @inner ℂ H _ (Φ []) ψ = 0 → @inner ℂ H _ (Φ []) (Φ_fc f) = 0)) ∧
    -- (g4) Unique vacuum `hvac`
    (∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Φ []) ∧
    -- (g5) Full spectral support `hspec` from Step 7'
    ((∀ ψ, @inner ℂ H _ (Φ []) ψ = 0 → μ ψ {k | k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) < m ^ 2} = 0) →
      ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink k k))} = 0) := by
  intro Λ₁ Λ₂ mink hΦ hU0 _ _ _ hUΦ hB₁ hB₂ hμE hEadj hEinter hUμ hRμ hcone hgap
  have hsq : ∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal := fun A hA ψ =>
    w11Glue_norm_sq E μ hμE hEadj hEinter hA ψ
  have hzero : ∀ A, MeasurableSet A → ∀ ψ, E A ψ = 0 ↔ μ ψ A = 0 := fun A hA ψ =>
    w11Glue_proj_eq_zero_iff E μ hμE hEadj hEinter hA ψ
  -- total mass
  have hmass : ∀ ψ, ‖ψ‖ ^ 2 = (μ ψ Set.univ).toReal := by
    intro ψ
    have hψ := hUμ ψ (0, 0, 0)
    rw [hU0, ContinuousLinearMap.id_apply, w11Glue_inner_self] at hψ
    have hone : ∀ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k (0, 0, 0) : ℝ) : ℂ)) = 1 := by
      intro k
      simp [mink]
    simp_rw [hone] at hψ
    rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def, Complex.real_smul,
      mul_one] at hψ
    exact Complex.ofReal_injective hψ
  -- the spectral measure of the vacuum is a point mass
  have hself : @inner ℂ H _ (Φ []) (Φ []) = 1 := by
    rw [w11Glue_inner_self, hΦ]
    simp
  have hvac : μ (Φ []) = MeasureTheory.Measure.dirac ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    refine w11Glue_measure_ext _ _ fun a => ?_
    refine (hUμ (Φ []) a).symm.trans ?_
    rw [hUΦ, hself, MeasureTheory.integral_dirac]
    simp
  have hEvac_mem : ∀ A, MeasurableSet A → ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ A →
      E A (Φ []) = Φ [] := by
    intro A hA h0
    have hone : μ (Φ []) A = 1 := by
      rw [hvac, MeasureTheory.Measure.dirac_apply' _ hA, Set.indicator_of_mem h0, Pi.one_apply]
    have hnorm : ‖E A (Φ [])‖ = 1 := by
      have hA2 := hsq A hA (Φ [])
      rw [hone, ENNReal.toReal_one] at hA2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hA2
    have hinner : @inner ℂ H _ (Φ []) (E A (Φ [])) = 1 := by
      rw [← hμE A hA, hone]
      simp
    exact ((inner_eq_one_iff_of_norm_eq_one hΦ hnorm).1 hinner).symm
  have hEvac_notMem : ∀ A, MeasurableSet A → ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ A →
      E A (Φ []) = 0 := by
    intro A hA h0
    rw [hzero A hA, hvac, MeasureTheory.Measure.dirac_apply' _ hA, Set.indicator_of_notMem h0]
  have hperp : ∀ A, MeasurableSet A → ∀ ψ, @inner ℂ H _ (Φ []) ψ = 0 →
      @inner ℂ H _ (Φ []) (E A ψ) = 0 := by
    intro A hA ψ hψ
    rw [← hEadj A hA]
    by_cases h0 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ A
    · rw [hEvac_mem A hA h0, hψ]
    · rw [hEvac_notMem A hA h0, inner_zero_left]
  -- subtracting the vacuum component
  have hsub : ∀ ψ, @inner ℂ H _ (Φ []) (ψ - @inner ℂ H _ (Φ []) ψ • Φ []) = 0 := by
    intro ψ
    rw [inner_sub_right, inner_smul_right, hself, mul_one, sub_self]
  have hEsub : ∀ A, MeasurableSet A → ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ A → ∀ ψ,
      E A (ψ - @inner ℂ H _ (Φ []) ψ • Φ []) = E A ψ := by
    intro A hA h0 ψ
    rw [map_sub, map_smul, hEvac_notMem A hA h0, smul_zero, sub_zero]
  have hm1 : Measurable fun k : ℝ × ℝ × ℝ => k.1 := measurable_fst
  have hm2 : Measurable fun k : ℝ × ℝ × ℝ => k.2.1 := measurable_snd.fst
  have hm3 : Measurable fun k : ℝ × ℝ × ℝ => k.2.2 := measurable_snd.snd
  refine ⟨⟨?_, ?_⟩, ⟨hsq, ?_, ?_, ?_, hperp⟩, ?_, ?_, ?_⟩
  -- g1, first boost
  · intro η ψ
    refine w11Glue_boost U (B₁ η) μ (Λ₁ η) (Λ₁ (-η)) ?_ ?_ ?_ (hB₁.2.2.1 η) (hB₁.2.2.2.2.1 η)
      hUμ ψ
    · exact ((hm1.const_mul _).add (hm3.const_mul _)).prodMk
        (hm2.prodMk ((hm1.const_mul _).add (hm3.const_mul _)))
    · intro a
      have hch := Real.cosh_sq η
      simp only [Λ₁, Real.cosh_neg, Real.sinh_neg]
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · linear_combination a.1 * hch
      · linear_combination a.2.2 * hch
    · intro k a
      simp only [Λ₁, Real.cosh_neg, Real.sinh_neg]
      ring
  -- g1, second boost
  · intro η ψ
    refine w11Glue_boost U (B₂ η) μ (Λ₂ η) (Λ₂ (-η)) ?_ ?_ ?_ (hB₂.2.2.1 η) (hB₂.2.2.2.2.1 η)
      hUμ ψ
    · exact hm1.prodMk (((hm2.const_mul _).add (hm3.const_mul _)).prodMk
        ((hm2.const_mul _).add (hm3.const_mul _)))
    · intro a
      have hch := Real.cosh_sq η
      simp only [Λ₂, Real.cosh_neg, Real.sinh_neg]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · linear_combination a.2.1 * hch
      · linear_combination a.2.2 * hch
    · intro k a
      simp only [Λ₂, Real.cosh_neg, Real.sinh_neg]
      ring
  -- g2, orthogonality
  · intro A B hA hB hAB ψ₁ ψ₂
    have hempty : E ∅ ψ₂ = 0 := by
      rw [hzero ∅ MeasurableSet.empty, MeasureTheory.measure_empty]
    rw [w11Glue_inner_proj E hEadj hEinter hA hB, hAB.inter_eq, hempty, inner_zero_right]
  -- g2, translations
  · intro A hA a ψ
    exact w11Glue_proj_comm E μ hμE hEadj hEinter (U a)
      (fun ν => ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂ν)
      (fun φ => hUμ φ a) hA ψ
  -- g2, semigroup
  · intro A hA t ht ψ
    exact w11Glue_proj_comm E μ hμE hEadj hEinter (R_t t)
      (fun ν => ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂ν : ℝ) : ℂ))
      (fun φ => hRμ φ t ht) hA ψ
  -- g3
  · intro ψ
    exact w11Glue_functional_calculus E μ hμE hEadj hEinter (Φ []) ψ
      (fun A hA hψ => hperp A hA ψ hψ)
  -- g4
  · intro ψ hψ
    refine ⟨@inner ℂ H _ (Φ []) ψ, ?_⟩
    have hne : MeasurableSet {k : ℝ × ℝ × ℝ | k ≠ (0, 0, 0)} :=
      (measurableSet_singleton ((0 : ℝ), (0 : ℝ), (0 : ℝ))).compl
    have hnull : μ (ψ - @inner ℂ H _ (Φ []) ψ • Φ []) {k | k ≠ (0, 0, 0)} = 0 := by
      rw [← hzero _ hne, hEsub _ hne (fun h0 => h0 rfl), hzero _ hne]
      exact hψ
    have hlow := hgap _ (hsub ψ)
    have huniv : μ (ψ - @inner ℂ H _ (Φ []) ψ • Φ []) Set.univ = 0 := by
      refine MeasureTheory.measure_mono_null (fun k _ => ?_)
        (MeasureTheory.measure_union_null hnull hlow)
      by_cases hk : k = (0, 0, 0)
      · right
        rw [hk]
        exact hm
      · exact Or.inl hk
    have hnorm := hmass (ψ - @inner ℂ H _ (Φ []) ψ • Φ [])
    rw [huniv, ENNReal.toReal_zero] at hnorm
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hnorm))
  -- g5
  · intro hstep ψ
    have hS : MeasurableSet
        {k : ℝ × ℝ × ℝ | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ mink k k))} := by
      have hminkm : Measurable fun k : ℝ × ℝ × ℝ => mink k k :=
        ((hm3.mul hm3).sub (hm1.mul hm1)).sub (hm2.mul hm2)
      have hpos : MeasurableSet {k : ℝ × ℝ × ℝ | 0 < k.2.2} :=
        measurableSet_lt measurable_const hm3
      have hshell : MeasurableSet {k : ℝ × ℝ × ℝ | m ^ 2 ≤ mink k k} :=
        measurableSet_le measurable_const hminkm
      exact ((measurableSet_singleton _).union (hpos.inter hshell)).compl
    rw [← hzero _ hS, ← hEsub _ hS (fun h0 => h0 (Or.inl rfl)), hzero _ hS]
    refine MeasureTheory.measure_mono_null (fun k hk => ?_)
      (MeasureTheory.measure_union_null (hgap _ (hsub ψ)) (hstep _ (hsub ψ)))
    by_cases hlow : k.2.2 < m
    · exact Or.inl hlow
    · right
      have hpos : 0 < k.2.2 := lt_of_lt_of_le hm (not_lt.1 hlow)
      have hlt : mink k k < m ^ 2 := not_le.1 fun hle => hk (Or.inr ⟨hpos, hle⟩)
      change k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) < m ^ 2
      have hmink : mink k k = k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by
        simp only [mink]
        ring
      rwa [← hmink]

end IsingStableParticles.Proofs
