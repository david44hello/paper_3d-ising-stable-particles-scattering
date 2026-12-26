-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: glue lemmas `g6`--`g14` and the `G4` / `G8.1` helpers

The two theorems at the end connect the Section 5 steps. The ingredients are the following.

1. **`g14`, `g6`, `g11`.** A test function with compact support is a Schwartz function, and on
 those `X_bar f` is a.e. the coordinate `ω f`; so `W9` holds for the coordinates. The centred
 linear vector `p_lin f` is then orthogonal to the vacuum, is moved by `U`, and the law of the
 energy under `μ_spec (p_lin f)` is the measure `τ_f`.
2. **`g7`.** If `φ` has no mass in `[m, m + ε]` then its energy is above `m + ε`, so
 `‖S t (j φ)‖ ≤ exp (-(m + ε) t) ‖j φ‖`. As `m` is the supremum of such rates, some
 `p_lin f` has mass in `[m, m + ε]`.
3. **`g8`.** `⟪j u, j v⟫ + i ⟪J (j u), j v⟫ = ⟪u, v⟫`, so orthonormal families are transported.
4. **`g9`.** A point of a finite set has a positive distance to the other points.
5. **`g13`.** `μ_spec (U a ψ) = μ_spec ψ`, and boosts preserve the mass and the sign of the
 energy. The range of `E A` is the set of `ψ` with `μ_spec ψ Aᶜ = 0`.
6. **`G4`.** The exponentials `exp (-i (π / a) n p)` are orthogonal on `[-a, a]`.
7. **`G8.1`.** The Fock space is the closed span of the outgoing vectors in `H`.
-/

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Compact tests as Schwartz functions -/

/-- A list of smooth compactly supported functions `f ∘ T` lifts to a list of Schwartz functions,
and the product of the values of `X_bar` is a.e. the product of the coordinates. -/
theorem w11G6_schwartz_list
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (hX : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f))
    (T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) (L : List ((ℝ × ℝ × ℝ) → ℝ))
    (hL : ∀ f ∈ L, ContDiff ℝ (⊤ : ℕ∞) (fun x => f (T x)) ∧
      HasCompactSupport (fun x => f (T x))) :
    ∃ (s : List (SchwartzMap (ℝ × ℝ × ℝ) ℝ)) (hs : s.length = L.length),
      (∀ (i : Fin L.length) (x : ℝ × ℝ × ℝ),
        (s.get ⟨i.1, hs.symm ▸ i.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L.get i (T x)) ∧
      ∀ᵐ ω ∂P, (s.map (fun f => X_bar f ω)).prod =
        (L.map (fun f => ω (fun x => f (T x)))).prod := by
  have hmem : ∀ i : Fin L.length, L.get i ∈ L := fun i => List.get_mem L i
  refine ⟨List.ofFn fun i : Fin L.length =>
    (hL _ (hmem i)).2.toSchwartzMap (hL _ (hmem i)).1, List.length_ofFn, fun i x => ?_, ?_⟩
  · simp
  · have hall : ∀ᵐ ω ∂P, ∀ i : Fin L.length,
        X_bar ((hL _ (hmem i)).2.toSchwartzMap (hL _ (hmem i)).1) ω =
          ω (fun x => L.get i (T x)) :=
      MeasureTheory.ae_all_iff.2 fun i => hX _ (hL _ (hmem i)).2
    filter_upwards [hall] with ω hω
    rw [List.map_ofFn, List.prod_ofFn, ← Fin.prod_univ_fun_getElem]
    exact Finset.prod_congr rfl fun i _ => hω i

/-- Time reflection preserves smooth compactly supported functions. -/
theorem w11G6_refl_test (f : (ℝ × ℝ × ℝ) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ × ℝ => f (x.1, x.2.1, -x.2.2)) ∧
      HasCompactSupport (fun x : ℝ × ℝ × ℝ => f (x.1, x.2.1, -x.2.2)) := by
  let refl : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
    { toFun := fun x => (x.1, x.2.1, -x.2.2)
      invFun := fun x => (x.1, x.2.1, -x.2.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨hf.comp (by fun_prop), hc.comp_homeomorph refl⟩

/-! ### Spectral measures: mass, projections and gap -/

/-- The mass is a measurable function of the momentum. -/
theorem w11G6_measurable_mass :
    Measurable fun k : ℝ × ℝ × ℝ => Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2)) :=
  Continuous.measurable (by fun_prop)

/-- Off the vacuum the mass is at least `m`. -/
theorem w11G6_mass_lt_null (ν : MeasureTheory.Measure (ℝ × ℝ × ℝ)) (m : ℝ) (hm : 0 < m)
    (h : ν {k | k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) < m ^ 2} = 0) :
    ν {k | Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2)) < m} = 0 :=
  MeasureTheory.measure_mono_null (fun _ hk => (Real.sqrt_lt' hm).1 hk) h

/-- A finite measure of a set vanishes when its real value does. -/
theorem w11G6_null_of_toReal {α : Type} [MeasurableSpace α] (ν : MeasureTheory.Measure α)
    [MeasureTheory.IsFiniteMeasure ν] (A : Set α) (h : (ν A).toReal = 0) : ν A = 0 :=
  ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (MeasureTheory.measure_ne_top ν A)

/-- The factor `exp (-t E)` is integrable when the energy is a.e. nonnegative. -/
theorem w11G6_integrable_exp (ν : MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [MeasureTheory.IsFiniteMeasure ν] (hν : ∀ᵐ k ∂ν, 0 ≤ k.2.2) (t : ℝ) (ht : 0 ≤ t) :
    MeasureTheory.Integrable (fun k : ℝ × ℝ × ℝ => Real.exp (-t * k.2.2)) ν := by
  refine MeasureTheory.Integrable.of_bound (C := 1)
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [hν] with k hk
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
  nlinarith [mul_nonneg ht hk]

section Projections

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
  (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))

/-- The vector `E A ψ` has no spectral mass off `A`. -/
theorem w11G6_proj_compl_null [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
    (hEn : ∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal)
    (hEi : ∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ))
    (A : Set (ℝ × ℝ × ℝ)) (hA : MeasurableSet A) (ψ : H) : μ (E A ψ) Aᶜ = 0 := by
  refine w11G6_null_of_toReal _ _ ?_
  rw [← hEn _ hA.compl, ← hEi _ _ hA.compl hA, Set.compl_inter_self, hEn _ MeasurableSet.empty,
    MeasureTheory.measure_empty, ENNReal.toReal_zero]

/-- A vector without spectral mass off `A` is fixed by `E A`. -/
theorem w11G6_proj_eq_self
    (hE : ∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ))
    (hEn : ∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal)
    (huniv : ∀ ψ, (μ ψ Set.univ).toReal = ‖ψ‖ ^ 2)
    (A : Set (ℝ × ℝ × ℝ)) (hA : MeasurableSet A) (ψ : H) (h : μ ψ Aᶜ = 0) : E A ψ = ψ := by
  have hall : μ ψ A = μ ψ Set.univ := by
    have hadd := MeasureTheory.measure_add_measure_compl (μ := μ ψ) hA
    rwa [h, add_zero] at hadd
  have hre : (@inner ℂ H _ ψ (E A ψ)).re = (μ ψ A).toReal := by
    rw [← hE A hA ψ, Complex.ofReal_re]
  have hsq : ‖ψ - E A ψ‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, hEn A hA]
    change ‖ψ‖ ^ 2 - 2 * (@inner ℂ H _ ψ (E A ψ)).re + _ = 0
    rw [hre, hall, huniv]
    ring
  exact (sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq))).symm

/-- An isometry commuting with the projections preserves spectral null sets. -/
theorem w11G6_translate_null [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
    (V : H →L[ℂ] H) (hV : ∀ ψ, ‖V ψ‖ = ‖ψ‖)
    (hEn : ∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal)
    (A : Set (ℝ × ℝ × ℝ)) (hA : MeasurableSet A) (hVE : ∀ ψ, V (E A ψ) = E A (V ψ))
    (ψ : H) (h : μ ψ A = 0) : μ (V ψ) A = 0 := by
  refine w11G6_null_of_toReal _ _ ?_
  rw [← hEn A hA, ← hVE, hV, hEn A hA, h, ENNReal.toReal_zero]

/-- The total spectral mass is the square of the norm. -/
theorem w11G6_measure_univ (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (hU0 : U (0, 0, 0) = ContinuousLinearMap.id ℂ H)
    (hUμ : ∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I *
        ((k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1 : ℝ) : ℂ)) ∂(μ ψ))
    (ψ : H) : (μ ψ Set.univ).toReal = ‖ψ‖ ^ 2 := by
  have h := hUμ ψ (0, 0, 0)
  rw [hU0, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h
  simp only [mul_zero, sub_zero, Complex.ofReal_zero, Complex.exp_zero,
    MeasureTheory.integral_const, MeasureTheory.measureReal_def] at h
  have h2 := congrArg Complex.re h
  simp only [Complex.real_smul, mul_one, Complex.ofReal_re] at h2
  rw [← h2]
  norm_cast

end Projections

/-! ### `g7`: masses close to `m` -/

/-- A vector without mass in `[m, m + ε]` decays at rate `m + ε`. -/
theorem w11G6_decay_of_no_mass {H H_OS : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS]
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) (R_t : ℝ → (H →L[ℂ] H)) (j : H →L[ℝ] H_OS)
    (hSsym : ∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS,
      @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v))
    (hSadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t))
    (hj : ∀ u v : H, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H _ u v).re)
    (hjR : ∀ t : ℝ, 0 ≤ t → ∀ u : H, j (R_t t u) = S_semi t (j u))
    (φ : H) (ν : MeasureTheory.Measure (ℝ × ℝ × ℝ)) [MeasureTheory.IsFiniteMeasure ν]
    (hR : ∀ t, 0 ≤ t → @inner ℂ H _ φ (R_t t φ) =
      ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂ν : ℝ) : ℂ))
    (huniv : (ν Set.univ).toReal = ‖φ‖ ^ 2) (hcone : ∀ᵐ k ∂ν, 0 ≤ k.2.2)
    (r : ℝ) (hr : ∀ᵐ k ∂ν, r ≤ k.2.2) (t : ℝ) (ht : 0 ≤ t) :
    ‖S_semi t (j φ)‖ ≤ Real.exp (-r * t) * ‖j φ‖ := by
  have hnorm : ‖j φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hj, ← @inner_self_eq_norm_sq ℂ]
    rfl
  have hsq : ‖S_semi t (j φ)‖ ^ 2 = ∫ k : ℝ × ℝ × ℝ, Real.exp (-(t + t) * k.2.2) ∂ν := by
    rw [← real_inner_self_eq_norm_sq, hSsym t ht, ← ContinuousLinearMap.comp_apply,
      ← hSadd t t ht ht, ← hjR _ (add_nonneg ht ht), hj, hR _ (add_nonneg ht ht),
      Complex.ofReal_re]
  have hle : ∫ k : ℝ × ℝ × ℝ, Real.exp (-(t + t) * k.2.2) ∂ν ≤
      ∫ _k : ℝ × ℝ × ℝ, Real.exp (-(t + t) * r) ∂ν := by
    refine MeasureTheory.integral_mono_ae
      (w11G6_integrable_exp ν hcone _ (add_nonneg ht ht)) (MeasureTheory.integrable_const _) ?_
    filter_upwards [hr] with k hk
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg ht (sub_nonneg.2 hk)]
  rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def, huniv, smul_eq_mul] at hle
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  rw [hsq, mul_pow, hnorm, ← Real.exp_nat_mul]
  refine hle.trans (le_of_eq ?_)
  rw [mul_comm]
  congr 2
  push_cast
  ring

/-! ### `g9`: isolated points of a finite set -/

/-- A point has a positive distance to the other points of a finite set. -/
theorem w11G6_finset_gap (F : Finset ℝ) (lam c : ℝ) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ c ∧ ∀ x ∈ F, x ≠ lam → δ ≤ |x - lam| := by
  induction F using Finset.induction_on with
  | empty => exact ⟨c, hc, le_rfl, by simp⟩
  | insert y F _ ih =>
    obtain ⟨δ, hδ, hδc, hF⟩ := ih
    by_cases hyl : y = lam
    · refine ⟨δ, hδ, hδc, fun x hx hne => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact absurd hyl hne
      · exact hF x hx hne
    · refine ⟨min δ |y - lam|, lt_min hδ (abs_pos.2 (sub_ne_zero.2 hyl)),
        (min_le_left _ _).trans hδc, fun x hx hne => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hF x hx hne)

/-- If the masses in `[m, b']` lie in a finite set, then each `lam < b'` is isolated. -/
theorem w11G6_isolated {ι : Type} (ν : ι → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    (M : (ℝ × ℝ × ℝ) → ℝ) (m b' lam : ℝ) (hlam : lam < b') (F : Finset ℝ)
    (hlow : ∀ i, ν i {k | M k < m} = 0)
    (hF : ∀ i, ν i {k | m ≤ M k ∧ M k ≤ b' ∧ M k ∉ (F : Set ℝ)} = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, ν i {k | 0 < |M k - lam| ∧ |M k - lam| < δ} = 0 := by
  obtain ⟨δ, hδ, hδc, hgap⟩ := w11G6_finset_gap F lam (b' - lam) (sub_pos.2 hlam)
  refine ⟨δ, hδ, fun i => MeasureTheory.measure_mono_null (fun k hk => ?_)
    (MeasureTheory.measure_union_null (hlow i) (hF i))⟩
  by_cases hkm : M k < m
  · exact Or.inl hkm
  · refine Or.inr ⟨not_lt.1 hkm, ?_, fun hkF => ?_⟩
    · linarith [(abs_lt.1 hk.2).2]
    · exact absurd (hgap _ hkF (sub_ne_zero.1 (abs_pos.1 hk.1))) (not_le.2 hk.2)

/-! ### `g13`: boosts -/

/-- A boost keeps the energy of a timelike future vector positive. -/
theorem w11G6_boost_pos (η p r : ℝ) (hr : 0 < r) (hpr : p ^ 2 < r ^ 2) :
    0 < Real.sinh η * p + Real.cosh η * r := by
  have hp := abs_lt.1 (abs_lt_of_sq_lt_sq hpr hr.le)
  have h1 : Real.sinh η < Real.cosh η := Real.sinh_lt_cosh η
  have h2 : -Real.sinh η < Real.cosh η := by
    have h := Real.sinh_lt_cosh (-η)
    rwa [Real.sinh_neg, Real.cosh_neg] at h
  nlinarith [mul_pos (show 0 < Real.cosh η + Real.sinh η by linarith)
      (show 0 < r + p by linarith [hp.1]),
    mul_pos (show 0 < Real.cosh η - Real.sinh η by linarith)
      (show 0 < r - p by linarith [hp.2])]

/-- A boost preserves the form `r² - (p² + q²)`. -/
theorem w11G6_boost_form (η p q r : ℝ) :
    (Real.sinh η * p + Real.cosh η * r) ^ 2 -
      ((Real.cosh η * p + Real.sinh η * r) ^ 2 + q ^ 2) = r ^ 2 - (p ^ 2 + q ^ 2) := by
  linear_combination (r ^ 2 - p ^ 2) * Real.cosh_sq η

/-- A mass at least `m > 0` makes the momentum timelike. -/
theorem w11G6_timelike (m p q r : ℝ) (hm : 0 < m)
    (h : m ≤ Real.sqrt (r ^ 2 - (p ^ 2 + q ^ 2))) : p ^ 2 + q ^ 2 < r ^ 2 :=
  sub_pos.1 (Real.sqrt_pos.1 (hm.trans_le h))

/-! ### `G4`: orthogonality of the exponentials on the square -/

/-- The one-dimensional orthogonality relation on `[-a, a]`. -/
theorem w11G6_integral_exp_one (a : ℝ) (ha : 0 < a) (n : ℤ) :
    ∫ p in Set.Icc (-a) a, Complex.exp (-Complex.I * (((n : ℝ) * (Real.pi / a) * p : ℝ) : ℂ)) =
      if n = 0 then ((2 * a : ℝ) : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  split_ifs with hn
  · subst hn
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul, mul_one]
    norm_num [two_mul]
  · have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hc : -Complex.I * ((n : ℂ) * ((Real.pi : ℂ) / (a : ℂ))) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (mul_ne_zero hnC (div_ne_zero hpi haC))
    have hfun : ∀ p : ℝ, Complex.exp (-Complex.I * (((n : ℝ) * (Real.pi / a) * p : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((n : ℂ) * ((Real.pi : ℂ) / (a : ℂ))) * (p : ℂ)) := by
      intro p
      congr 1
      push_cast
      ring
    simp only [hfun]
    rw [integral_exp_mul_complex hc]
    have hend : Complex.exp (-Complex.I * ((n : ℂ) * ((Real.pi : ℂ) / (a : ℂ))) * (a : ℂ)) =
        Complex.exp (-Complex.I * ((n : ℂ) * ((Real.pi : ℂ) / (a : ℂ))) * ((-a : ℝ) : ℂ)) := by
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
      push_cast
      field_simp
      ring
    rw [hend, sub_self, zero_div]

/-- The two-dimensional orthogonality relation on `[-a, a]²`, normalised. -/
theorem w11G6_integral_exp_two (a : ℝ) (ha : 0 < a) (n₁ n₂ : ℤ) :
    ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
      ∫ p in (Set.Icc (-a) a ×ˢ Set.Icc (-a) a),
        Complex.exp (-Complex.I *
          (((n₁ : ℝ) * (Real.pi / a) * p.1 + (n₂ : ℝ) * (Real.pi / a) * p.2 : ℝ) : ℂ))
            ∂MeasureTheory.volume =
      if n₁ = 0 ∧ n₂ = 0 then 1 else 0 := by
  have hprod : ∀ p : ℝ × ℝ, Complex.exp (-Complex.I *
      (((n₁ : ℝ) * (Real.pi / a) * p.1 + (n₂ : ℝ) * (Real.pi / a) * p.2 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (((n₁ : ℝ) * (Real.pi / a) * p.1 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (((n₂ : ℝ) * (Real.pi / a) * p.2 : ℝ) : ℂ)) := by
    intro p
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [hprod]
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul
      (fun x : ℝ => Complex.exp (-Complex.I * (((n₁ : ℝ) * (Real.pi / a) * x : ℝ) : ℂ)))
      (fun y : ℝ => Complex.exp (-Complex.I * (((n₂ : ℝ) * (Real.pi / a) * y : ℝ) : ℂ))),
    w11G6_integral_exp_one a ha, w11G6_integral_exp_one a ha]
  by_cases h1 : n₁ = 0
  · by_cases h2 : n₂ = 0
    · have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
      push_cast
      field_simp
      norm_num
    · rw [ite_eq_right h2, mul_zero, mul_zero, ite_eq_right fun h => h2 h.2]
  · rw [ite_eq_right h1, zero_mul, mul_zero, ite_eq_right fun h => h1 h.1]

/-- Matrix elements between translates depend on the difference of the translations only. -/
theorem w11G6_inner_translate {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)) (hUadd : ∀ a b ψ, U (a + b) ψ = U a (U b ψ))
    (hUn : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖) (x₁ x₂ y₁ y₂ : ℝ) (u v : H) :
    @inner ℂ H _ (U (x₁, x₂, 0) u) (U (y₁, y₂, 0) v) =
      @inner ℂ H _ u (U (y₁ - x₁, y₂ - x₂, 0) v) := by
  have hsum : ((y₁, y₂, 0) : ℝ × ℝ × ℝ) = (x₁, x₂, 0) + (y₁ - x₁, y₂ - x₂, 0) := by
    simp
  rw [hsum, hUadd]
  exact LinearIsometry.inner_map_map ⟨(U (x₁, x₂, 0)).toLinearMap, hUn _⟩ _ _

/-- On the forward cone, a mass at most `b` and spatial momenta at most `a` bound the energy. -/
theorem w11G6_energy_le (a b y₀ p q r : ℝ) (hy : 0 < y₀)
    (hab : b ^ 2 + 2 * a ^ 2 ≤ y₀ ^ 2) (hcone : p ^ 2 + q ^ 2 ≤ r ^ 2)
    (hp : |p| ≤ a) (hq : |q| ≤ a) (hb : Real.sqrt (r ^ 2 - (p ^ 2 + q ^ 2)) ≤ b) : r ≤ y₀ := by
  have hsq := Real.sq_sqrt (sub_nonneg.2 hcone)
  have hb2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  have hp2 : p ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2
  have hq2 : q ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.1 hq).1 (abs_le.1 hq).2
  exact le_of_sq_le_sq (by linarith) hy.le

/-! ### `G8.1`: the Fock space as a closed span -/

/-- The closed span of a family of vectors is a complete space in which the family is total. -/
theorem w11G6_closed_span {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {κ : ℕ → Type} (w : ∀ r : ℕ, κ r → H) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
      (e : ∀ r : ℕ, κ r → F),
      closure (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : κ r), v = e r ψ} : Set F) = Set.univ ∧
      ∀ (r s : ℕ) (ψ : κ r) (φ : κ s),
        @inner ℂ F _ (e r ψ) (e s φ) = @inner ℂ H _ (w r ψ) (w s φ) := by
  let S₀ : Submodule ℂ H := Submodule.span ℂ {v : H | ∃ (r : ℕ) (ψ : κ r), v = w r ψ}
  let e : ∀ r : ℕ, κ r → S₀.topologicalClosure := fun r ψ =>
    ⟨w r ψ, S₀.le_topologicalClosure (Submodule.subset_span ⟨r, ψ, rfl⟩)⟩
  refine ⟨S₀.topologicalClosure, inferInstance, inferInstance,
    S₀.isClosed_topologicalClosure.completeSpace_coe, e, ?_, fun r s ψ φ => rfl⟩
  refine Set.eq_univ_of_forall fun x => closure_subtype.2 ?_
  have hle : S₀ ≤ (Submodule.span ℂ {v : S₀.topologicalClosure |
      ∃ (r : ℕ) (ψ : κ r), v = e r ψ}).map S₀.topologicalClosure.subtype := by
    refine Submodule.span_le.2 ?_
    rintro v ⟨r, ψ, rfl⟩
    exact ⟨e r ψ, Submodule.subset_span ⟨r, ψ, rfl⟩, rfl⟩
  exact closure_mono hle x.2

/-! ### The two glue theorems -/

public section

/-- **Glue `g6` + `g11` + `g14` (Compact-test `X_bar = ω`, `p_lin`, and Step 10a spectral measure `τ_f`).**
From `X_bar f =ᵐ[P] ω f` on compact Schwartz tests, `W9` for `X_bar`, `W8`, and the Step `6'`
embedding `j : H →L[ℝ] H_OS`:
1. **`g14`:** `W9`'s reflected inner product holds directly for `ω` (feeding Step `6'`);
2. **`g6`:** `p_lin f := p_ord [f] - (∫ ω f ∂P : ℂ) • Ω` satisfies `⟪Ω, p_lin f⟫ = 0`,
 `j (p_lin f) = ι (linCentered f)`, and `U (x.1, x.2, 0) (p_lin f) = p_lin (f ∘ trans3 (x.1, x.2, 0))`;
3. **`g11`:** For every `IsPosTest f`, `τ_f := Measure.map (fun k => k.2.2) (μ_spec (p_lin f))`
 is a finite Borel measure on `ℝ` with `τ_f (Set.Iio m) = 0` and
 `∀ t ≥ 0, ⟪ι (linCentered f), S_semi t (ι (linCentered f))⟫ = ∫ E, Real.exp (-t * E) ∂τ_f`. -/
public theorem sec5_glue_g6_g11_g14_plin_and_tau_proof
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : H) (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)) (R_t : ℝ → (H →L[ℂ] H))
    (p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H)
    (μ_spec : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ_spec ψ)]
    (m : ℝ) :
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let IsOrderedList : List ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun L =>
      (∀ f ∈ L, IsPosTest f) ∧
      ∀ (i j : Fin L.length), i < j →
        ∀ x ∈ tsupport (L.get i), ∀ y ∈ tsupport (L.get j), x.2.2 < y.2.2
    let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
    -- Premises: compact test agreement + translation invariance + W9 (for X_bar) + W8
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
    (∀ a : ℝ × ℝ × ℝ,
      @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
        MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) →
    p_ord [] = Ω →
    ‖Ω‖ = 1 →
    (∀ (L₁ L₂ : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L₁ → IsOrderedList L₂ →
      ∀ (s₁ s₂ : List (SchwartzMap (ℝ × ℝ × ℝ) ℝ))
        (hs₁ : s₁.length = L₁.length) (hs₂ : s₂.length = L₂.length),
        (∀ (i : Fin L₁.length) (x : ℝ × ℝ × ℝ),
          (s₁.get ⟨i.1, hs₁.symm ▸ i.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₁.get i (refl3 x)) →
        (∀ (j : Fin L₂.length) (x : ℝ × ℝ × ℝ),
          (s₂.get ⟨j.1, hs₂.symm ▸ j.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₂.get j x) →
        @inner ℂ H _ (p_ord L₁) (p_ord L₂) =
          ((∫ ω, (s₁.map (fun f => X_bar f ω)).prod * (s₂.map (fun g => X_bar g ω)).prod ∂P : ℝ) : ℂ)) →
    (∀ (a : ℝ × ℝ) (L' : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L' →
      U (a.1, a.2, 0) (p_ord L') = p_ord (L'.map (fun f x => f (trans3 (a.1, a.2, 0) x)))) →
    (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
      ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ_spec ψ) : ℝ) : ℂ)) →
    (∀ ψ, @inner ℂ H _ Ω ψ = 0 → μ_spec ψ {k | k.2.2 < m} = 0) →
    -- Conclusion 1 (g14): W9 inner product for ω
    (∀ L₁ L₂, IsOrderedList L₁ → IsOrderedList L₂ →
      @inner ℂ H _ (p_ord L₁) (p_ord L₂) =
        ((∫ ω, (L₁.map (fun f => ω (fun x => f (refl3 x)))).prod *
               (L₂.map (fun g => ω g)).prod ∂P : ℝ) : ℂ)) ∧
    -- Conclusion 2 (g6 + g11): given any embedding j from Step 6'
    (∀ (j : H →L[ℝ] H_OS),
      (∀ u v : H, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H _ u v).re) →
      (∀ t : ℝ, 0 ≤ t → ∀ u : H, j (R_t t u) = S_semi t (j u)) →
      (∀ f, IsPosTest f →
        j (p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • Ω) = ι (linCentered f)) →
      let p_lin : ((ℝ × ℝ × ℝ) → ℝ) → H := fun f =>
        p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • Ω
      (∀ f, IsPosTest f → @inner ℂ H _ Ω (p_lin f) = 0 ∧ j (p_lin f) = ι (linCentered f)) ∧
      (∀ f, IsPosTest f → ∀ x : ℝ × ℝ,
        U (x.1, x.2, 0) (p_lin f) = p_lin (fun y => f (trans3 (x.1, x.2, 0) y))) ∧
      (∀ f, IsPosTest f → ∃ τ_f : MeasureTheory.Measure ℝ,
        MeasureTheory.IsFiniteMeasure τ_f ∧
        τ_f (Set.Iio m) = 0 ∧
        ∀ t : ℝ, 0 ≤ t →
          @inner ℝ H_OS _ (ι (linCentered f)) (S_semi t (ι (linCentered f))) =
            ∫ E : ℝ, Real.exp (-t * E) ∂τ_f)) := by
  intro refl3 trans3 transΩ IsTest IsPosTest IsOrderedList linCentered hX htrans hnil hΩ hW9
    hW8 hR hgap
  have hg14 : ∀ L₁ L₂, IsOrderedList L₁ → IsOrderedList L₂ →
      @inner ℂ H _ (p_ord L₁) (p_ord L₂) =
        ((∫ ω, (L₁.map (fun f => ω (fun x => f (refl3 x)))).prod *
               (L₂.map (fun g => ω g)).prod ∂P : ℝ) : ℂ) := by
    intro L₁ L₂ h₁ h₂
    obtain ⟨s₁, hs₁, hget₁, hprod₁⟩ := w11G6_schwartz_list P X_bar hX refl3 L₁
      fun f hf => w11G6_refl_test f (h₁.1 f hf).1.1 (h₁.1 f hf).1.2
    obtain ⟨s₂, hs₂, hget₂, hprod₂⟩ := w11G6_schwartz_list P X_bar hX (fun x => x) L₂
      fun f hf => (h₂.1 f hf).1
    rw [hW9 L₁ L₂ h₁ h₂ s₁ s₂ hs₁ hs₂ hget₁ hget₂]
    congr 1
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hprod₁, hprod₂] with ω hω₁ hω₂
    rw [hω₁, hω₂]
  refine ⟨hg14, ?_⟩
  intro j hj hjR hjlin p_lin
  have hord_nil : IsOrderedList [] := ⟨fun f hf => by simp at hf, fun i => i.elim0⟩
  have hord_one : ∀ f, IsPosTest f → IsOrderedList [f] := by
    intro f hf
    refine ⟨fun g hg => ?_, fun i k hik => ?_⟩
    · rw [List.mem_singleton.1 hg]
      exact hf
    · have hi : i.1 < 1 := i.2
      have hk : k.1 < 1 := k.2
      have hlt : i.1 < k.1 := hik
      omega
  have horth : ∀ f, IsPosTest f → @inner ℂ H _ Ω (p_lin f) = 0 := by
    intro f hf
    have h := hg14 [] [f] hord_nil (hord_one f hf)
    simp only [hnil, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, one_mul,
      mul_one] at h
    change @inner ℂ H _ Ω (p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • Ω) = 0
    rw [inner_sub_right, inner_smul_right, h, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  refine ⟨fun f hf => ⟨horth f hf, hjlin f hf⟩, fun f hf x => ?_, fun f hf => ?_⟩
  · have hvec : U (x.1, x.2, 0) (p_ord [f]) =
        p_ord [fun y => f (trans3 (x.1, x.2, 0) y)] := hW8 x [f] (hord_one f hf)
    have hvac : U (x.1, x.2, 0) Ω = Ω := by
      have h := hW8 x [] hord_nil
      rwa [List.map_nil, hnil] at h
    have hmean : ∫ ω, ω (fun y => f (trans3 (x.1, x.2, 0) y)) ∂P = ∫ ω, ω f ∂P := by
      have hmp := htrans (x.1, x.2, 0)
      have h := MeasureTheory.integral_map (μ := P) hmp.measurable.aemeasurable
        (f := fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f)
        (measurable_pi_apply f).aestronglyMeasurable
      rw [hmp.map_eq] at h
      exact h.symm
    change U (x.1, x.2, 0) (p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • Ω) =
      p_ord [fun y => f (trans3 (x.1, x.2, 0) y)] -
        (((∫ ω, ω (fun y => f (trans3 (x.1, x.2, 0) y)) ∂P : ℝ) : ℂ)) • Ω
    rw [map_sub, map_smul, hvec, hvac, hmean]
  · have hen : Measurable fun k : ℝ × ℝ × ℝ => k.2.2 := measurable_snd.comp measurable_snd
    refine ⟨(μ_spec (p_lin f)).map (fun k => k.2.2), inferInstance, ?_, fun t ht => ?_⟩
    · rw [MeasureTheory.Measure.map_apply hen measurableSet_Iio]
      exact hgap _ (horth f hf)
    · have hjf : j (p_lin f) = ι (linCentered f) := hjlin f hf
      rw [← hjf, ← hjR t ht, hj, hR _ t ht, Complex.ofReal_re,
        MeasureTheory.integral_map hen.aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]

/-- **Glue `g7` + `g8` + `g9` + `g13` + `G4`/`G8.1` helpers (masses close to `m`, cap transfer,
isolation, `K₁` invariance, flat-vector energy box, and Fock model existence).**
Collects the short bridging facts needed to assemble the unified main theorem directly. -/
public theorem sec5_glue_g7_to_g13_and_G4_G8_helpers_proof
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (J : H_OS →L[ℝ] H_OS)
    (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : H) (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (B₁ B₂ : ℝ → (H →L[ℂ] H))
    (R_t : ℝ → (H →L[ℂ] H))
    (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
    (μ_spec : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ_spec ψ)]
    (j : H →L[ℝ] H_OS)
    (p_lin : ((ℝ × ℝ × ℝ) → ℝ) → H)
    (m : ℝ) (hm : 0 < m) :
    let Λ₁ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)
    let Λ₂ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k a =>
      k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
    let R_linear : Set ℝ :=
      {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
        ‖S_semi t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
    let innerC : H_OS → H_OS → ℂ := fun u v =>
      ((@inner ℝ H_OS _ u v : ℝ) : ℂ) + Complex.I * ((@inner ℝ H_OS _ (J u) v : ℝ) : ℂ)
    let K₁ : Set H := {ψ | μ_spec ψ {k | ¬ (0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m)} = 0}
    let K₁_sub : Submodule ℂ H :=
      LinearMap.range (E {k : ℝ × ℝ × ℝ | 0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m}).toLinearMap
    -- Premises from F + Step 1 + Step 6' + W7-W8 + g1-g2 + Step 7'
    BddAbove R_linear →
    sSup R_linear = m →
    (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)) →
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)) →
    (∀ u v : H, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H _ u v).re) →
    (∀ u : H, j (Complex.I • u) = J (j u)) →
    (∀ t : ℝ, 0 ≤ t → ∀ u : H, j (R_t t u) = S_semi t (j u)) →
    (∀ (a : ℝ × ℝ) (u : H), j (U (a.1, a.2, 0) u) = V a (j u)) →
    (∀ f, IsPosTest f → @inner ℂ H _ Ω (p_lin f) = 0 ∧ j (p_lin f) = ι (linCentered f)) →
    (∀ A, MeasurableSet A → ∀ ψ, ((μ_spec ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ_spec ψ A).toReal) →
    (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)) →
    (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)) →
    (∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)) →
    (∀ A, MeasurableSet A → ∀ ψ, @inner ℂ H _ Ω ψ = 0 → @inner ℂ H _ Ω (E A ψ) = 0) →
    (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
      ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ_spec ψ) : ℝ) : ℂ)) →
    (∀ ψ, μ_spec ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) →
    (∀ ψ, @inner ℂ H _ Ω ψ = 0 →
      μ_spec ψ {k | k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) < m ^ 2} = 0) →
    (∀ η ψ, μ_spec (B₁ η ψ) = MeasureTheory.Measure.map (Λ₁ η) (μ_spec ψ)) →
    (∀ η ψ, μ_spec (B₂ η ψ) = MeasureTheory.Measure.map (Λ₂ η) (μ_spec ψ)) →
    U (0, 0, 0) = ContinuousLinearMap.id ℂ H →
    (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) →
    (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ_spec ψ)) →
    (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) →
    -- Conclusions:
    -- (g7) Masses arbitrarily close to m
    (∀ ε : ℝ, 0 < ε → ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧
      μ_spec ψ {k | mass k ∉ Set.Icc m (m + ε)} = 0) ∧
    -- (g8) Transfer Step 9' cap from H_OS to H
    (∀ (y₀ a : ℝ) (N_cap : ℕ),
      (∀ (n : ℕ) (ξ' : Fin n → H_OS),
        (∀ (i k : Fin n) (x y : ℤ × ℤ),
          innerC (V ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a)) (ξ' i))
                 (V ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a)) (ξ' k)) =
            if i = k ∧ x = y then 1 else 0) →
        (∀ (t : ℝ), 0 ≤ t → ∀ i, Real.exp (-t * y₀) ≤ @inner ℝ H_OS _ (ξ' i) (S_semi t (ξ' i))) →
        n ≤ N_cap) →
      ∀ (n : ℕ) (ξ : Fin n → H),
        (∀ (i k : Fin n) (x y : ℤ × ℤ),
          @inner ℂ H _
            (U ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a), 0) (ξ i))
            (U ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a), 0) (ξ k)) =
          if i = k ∧ x = y then 1 else 0) →
        (∀ (t : ℝ), 0 ≤ t → ∀ i, Real.exp (-t * y₀) ≤ (@inner ℂ H _ (ξ i) (R_t t (ξ i))).re) →
        n ≤ N_cap) ∧
    -- (g9) Isolation G5.4 and free interval (m, m + 2ε) for Step 10b
    ((∀ b : ℝ, m ≤ b → b < 2 * m →
        ∃ F_b : Finset ℝ, m ∈ F_b ∧ (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
          ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
            μ_spec ψ {k | m ≤ mass k ∧ mass k ≤ b ∧ mass k ∉ (F_b : Set ℝ)} = 0) →
      (∀ (b : ℝ) (F_b : Finset ℝ), m ≤ b → b < 2 * m →
        (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) →
        (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
          μ_spec ψ {k | m ≤ mass k ∧ mass k ≤ b ∧ mass k ∉ (F_b : Set ℝ)} = 0) →
        ∀ lam ∈ F_b, ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
          μ_spec ψ {k | 0 < |mass k - lam| ∧ |mass k - lam| < δ} = 0) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
        μ_spec ψ {k | m < mass k ∧ mass k < m + 2 * ε} = 0)) ∧
    -- (g13 + G8.0) K₁ invariance under U, B₁, B₂ and K₁_sub membership equivalence
    ((∀ ψ ∈ K₁, (∀ a : ℝ × ℝ × ℝ, U a ψ ∈ K₁) ∧ (∀ η : ℝ, B₁ η ψ ∈ K₁) ∧ (∀ η : ℝ, B₂ η ψ ∈ K₁)) ∧
     (∀ ψ : H, ψ ∈ K₁_sub ↔ ψ ∈ K₁)) ∧
    -- (G4 energy box + G10 helper): flat vector on [-a, a]^2 with mass in [m, b] has
    -- norm 1, energy <= y₀ (whenever b^2 + 2 a^2 <= y₀^2), exp(-t y₀) <= <ξ, R_t ξ>, and orthonormal (π/a)Z^2 translates
    (∀ (b y₀ a : ℝ), m ≤ b → 0 < y₀ → 0 < a → b ^ 2 + 2 * a ^ 2 ≤ y₀ ^ 2 →
      ∀ (n : ℕ) (ξ : Fin n → H),
        (∀ i, @inner ℂ H _ Ω (ξ i) = 0 ∧
          μ_spec (ξ i) {k | mass k ∉ Set.Icc m b} = 0 ∧
          μ_spec (ξ i) {k | a < |k.1| ∨ a < |k.2.1|} = 0) →
        (∀ (i k : Fin n) (x : ℝ × ℝ),
          @inner ℂ H _ (ξ i) (U (x.1, x.2, 0) (ξ k)) =
            if i = k then
              ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
                ∫ p in (Set.Icc (-a) a ×ˢ Set.Icc (-a) a),
                  Complex.exp (-Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ))
                    ∂MeasureTheory.volume
            else 0) →
        (∀ i, ‖ξ i‖ = 1 ∧ μ_spec (ξ i) {k | y₀ < k.2.2} = 0 ∧
          ∀ t : ℝ, 0 ≤ t → Real.exp (-t * y₀) ≤ (@inner ℂ H _ (ξ i) (R_t t (ξ i))).re) ∧
        (∀ (i k : Fin n) (x y : ℤ × ℤ),
          @inner ℂ H _
            (U ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a), 0) (ξ i))
            (U ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a), 0) (ξ k)) =
          if i = k ∧ x = y then 1 else 0)) ∧
    -- (G8.1) Existence of a symmetric Fock space model (F, e) over K₁_sub from W_out
    (∀ (W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H),
      (∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H),
        (∀ i, ψ i ∈ K₁) → (∀ i_s, φ i_s ∈ K₁) →
        @inner ℂ H _ (W_out r ψ) (W_out s φ) =
          if h : r = s then ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ perm i)) else 0) →
      ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
        (e : ∀ r : ℕ, (Fin r → ↥K₁_sub) → F),
        closure (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : Fin r → ↥K₁_sub), v = e r ψ} : Set F) = Set.univ ∧
        ∀ (r s : ℕ) (ψ : Fin r → ↥K₁_sub) (φ : Fin s → ↥K₁_sub),
          @inner ℂ F _ (e r ψ) (e s φ) =
            if h : r = s then
              ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ (↥K₁_sub) _ (ψ i) (φ (h ▸ perm i))
            else 0) := by
  intro Λ₁ Λ₂ mink mass IsTest IsPosTest linCentered R_linear innerC K₁ K₁_sub hbdd hsup hSsym
    hSadd hj hjJ hjR hjU hplin hE hEn _hEadj hEi hUE hEΩ hR hcone hstep hB₁ hB₂ hU0 hUadd hUμ
    hUn
  have hmass : Measurable mass := w11G6_measurable_mass
  have huniv : ∀ ψ, (μ_spec ψ Set.univ).toReal = ‖ψ‖ ^ 2 :=
    w11G6_measure_univ μ_spec U hU0 hUμ
  have hlow : ∀ ψ, @inner ℂ H _ Ω ψ = 0 → μ_spec ψ {k | mass k < m} = 0 := fun ψ hψ =>
    w11G6_mass_lt_null _ m hm (hstep ψ hψ)
  have hconeAe : ∀ ψ, ∀ᵐ k ∂(μ_spec ψ), 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 :=
    fun ψ => MeasureTheory.ae_iff.2 (hcone ψ)
  have hmassle : ∀ k : ℝ × ℝ × ℝ, 0 ≤ k.2.2 → mass k ≤ k.2.2 := by
    intro k hk
    refine Real.sqrt_le_iff.2 ⟨hk, ?_⟩
    linarith [sq_nonneg k.1, sq_nonneg k.2.1]
  -- the set of one-particle momenta
  have hAm : MeasurableSet {k : ℝ × ℝ × ℝ | 0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m} :=
    (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)).inter
      ((measurableSet_le measurable_const hmass).inter (measurableSet_lt hmass measurable_const))
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  -- g7
  · intro ε hε
    have hnot : m + ε ∉ R_linear := fun hmem => by
      have h := le_csSup hbdd hmem
      rw [hsup] at h
      linarith
    have hex : ∃ f, IsPosTest f ∧ ∃ t : ℝ, 0 ≤ t ∧
        Real.exp (-(m + ε) * t) * ‖ι (linCentered f)‖ < ‖S_semi t (ι (linCentered f))‖ := by
      by_contra hcon
      refine hnot fun f hf t ht => ?_
      by_contra hlt
      exact hcon ⟨f, hf, t, ht, not_le.1 hlt⟩
    obtain ⟨f, hf, t, ht, hlt⟩ := hex
    obtain ⟨hφ, hjφ⟩ := hplin f hf
    have hIcc : MeasurableSet {k : ℝ × ℝ × ℝ | mass k ∈ Set.Icc m (m + ε)} :=
      hmass measurableSet_Icc
    refine ⟨E {k | mass k ∈ Set.Icc m (m + ε)} (p_lin f), hEΩ _ hIcc _ hφ, fun hzero => ?_,
      w11G6_proj_compl_null E μ_spec hEn hEi _ hIcc _⟩
    have hnull : μ_spec (p_lin f) {k | mass k ∈ Set.Icc m (m + ε)} = 0 := by
      refine w11G6_null_of_toReal _ _ ?_
      rw [← hEn _ hIcc, hzero, norm_zero, zero_pow two_ne_zero]
    have hr : ∀ᵐ k ∂(μ_spec (p_lin f)), m + ε ≤ k.2.2 := by
      filter_upwards [hconeAe (p_lin f), MeasureTheory.measure_eq_zero_iff_ae_notMem.1 hnull,
        MeasureTheory.measure_eq_zero_iff_ae_notMem.1 (hlow _ hφ)] with k hk1 hk2 hk3
      refine le_trans ?_ (hmassle k hk1.1)
      by_contra hcon
      exact hk2 ⟨not_lt.1 hk3, (not_le.1 hcon).le⟩
    have hdecay := w11G6_decay_of_no_mass S_semi R_t j hSsym hSadd hj hjR (p_lin f)
      (μ_spec (p_lin f)) (hR _) (huniv _) ((hconeAe _).mono fun k hk => hk.1) (m + ε) hr t ht
    rw [hjφ] at hdecay
    exact absurd hdecay (not_le.2 hlt)
  -- g8
  · intro y₀ a N_cap hcap n ξ hON hen
    have hV : ∀ (c d : ℝ) (u : H), V (c, d) (j u) = j (U (c, d, 0) u) :=
      fun c d u => (hjU (c, d) u).symm
    have hinner : ∀ u v : H, innerC (j u) (j v) = @inner ℂ H _ u v := by
      intro u v
      change ((@inner ℝ H_OS _ (j u) (j v) : ℝ) : ℂ) +
        Complex.I * ((@inner ℝ H_OS _ (J (j u)) (j v) : ℝ) : ℂ) = _
      rw [← hjJ, hj, hj, inner_smul_left]
      apply Complex.ext <;> simp
    refine hcap n (fun i => j (ξ i)) (fun i k x y => ?_) fun t ht i => ?_
    · rw [hV, hV, hinner]
      exact hON i k x y
    · rw [← hjR t ht, hj]
      exact hen t ht i
  -- g9
  · intro hfin
    have hiso : ∀ b' : ℝ, m ≤ b' → b' < 2 * m → ∀ lam : ℝ, lam < b' →
        ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
          μ_spec ψ {k | 0 < |mass k - lam| ∧ |mass k - lam| < δ} = 0 := by
      intro b' hb1 hb2 lam hlam
      obtain ⟨F, _, _, hF⟩ := hfin b' hb1 hb2
      obtain ⟨δ, hδ, hnull⟩ := w11G6_isolated
        (fun ψ : {ψ : H // @inner ℂ H _ Ω ψ = 0} => μ_spec ψ.1) mass m b' lam hlam F
        (fun ψ => hlow ψ.1 ψ.2) fun ψ => hF ψ.1 ψ.2
      exact ⟨δ, hδ, fun ψ hψ => hnull ⟨ψ, hψ⟩⟩
    refine ⟨fun b F_b hb1 hb2 hFb _ lam hlam => ?_, ?_⟩
    · exact hiso ((b + 2 * m) / 2) (by linarith) (by linarith) lam (by linarith [(hFb lam hlam).2])
    · obtain ⟨δ, hδ, hnull⟩ := hiso (3 / 2 * m) (by linarith) (by linarith) m (by linarith)
      refine ⟨δ / 2, half_pos hδ, fun ψ hψ =>
        MeasureTheory.measure_mono_null (fun k hk => ?_) (hnull ψ hψ)⟩
      have hpos : 0 < mass k - m := sub_pos.2 hk.1
      refine ⟨abs_pos.2 hpos.ne', ?_⟩
      rw [abs_of_pos hpos]
      linarith [hk.2]
  -- g13: invariance
  · intro ψ hψ
    have hnull : μ_spec ψ {k | 0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m}ᶜ = 0 := hψ
    refine ⟨fun a => ?_, fun η => ?_, fun η => ?_⟩
    · exact w11G6_translate_null E μ_spec (U a) (hUn a) hEn _ hAm.compl (hUE _ hAm.compl a) ψ hnull
    · change μ_spec (B₁ η ψ) {k | 0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m}ᶜ = 0
      have hΛ : Measurable (Λ₁ η) := Continuous.measurable (by fun_prop)
      rw [hB₁, MeasureTheory.Measure.map_apply hΛ hAm.compl]
      refine MeasureTheory.measure_mono_null ?_ hnull
      intro k hk hkA
      refine hk ?_
      have hform : mass (Λ₁ η k) = mass k :=
        congrArg Real.sqrt (w11G6_boost_form η k.1 k.2.1 k.2.2)
      have htl := w11G6_timelike m k.1 k.2.1 k.2.2 hm hkA.2.1
      refine ⟨w11G6_boost_pos η k.1 k.2.2 hkA.1 (by linarith [sq_nonneg k.2.1]), ?_⟩
      rw [hform]
      exact hkA.2
    · change μ_spec (B₂ η ψ) {k | 0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m}ᶜ = 0
      have hΛ : Measurable (Λ₂ η) := Continuous.measurable (by fun_prop)
      rw [hB₂, MeasureTheory.Measure.map_apply hΛ hAm.compl]
      refine MeasureTheory.measure_mono_null ?_ hnull
      intro k hk hkA
      refine hk ?_
      have hform : mass (Λ₂ η k) = mass k := by
        refine congrArg Real.sqrt ?_
        have h := w11G6_boost_form η k.2.1 k.1 k.2.2
        change (Real.sinh η * k.2.1 + Real.cosh η * k.2.2) ^ 2 -
          (k.1 ^ 2 + (Real.cosh η * k.2.1 + Real.sinh η * k.2.2) ^ 2) = _
        linarith
      have htl := w11G6_timelike m k.1 k.2.1 k.2.2 hm hkA.2.1
      refine ⟨w11G6_boost_pos η k.2.1 k.2.2 hkA.1 (by linarith [sq_nonneg k.1]), ?_⟩
      rw [hform]
      exact hkA.2
  -- g13: the range of the projection
  · intro ψ
    constructor
    · rintro ⟨φ, rfl⟩
      exact w11G6_proj_compl_null E μ_spec hEn hEi _ hAm φ
    · intro hψ
      exact ⟨ψ, w11G6_proj_eq_self E μ_spec hE hEn huniv _ hAm ψ hψ⟩
  -- G4
  · intro b y₀ a _ hy ha hab n ξ hξ hgram
    have hON : ∀ (i k : Fin n) (x y : ℤ × ℤ),
        @inner ℂ H _
          (U ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a), 0) (ξ i))
          (U ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a), 0) (ξ k)) =
        if i = k ∧ x = y then 1 else 0 := by
      intro i k x y
      have h := hgram i k (((y.1 - x.1 : ℤ) : ℝ) * (Real.pi / a),
        ((y.2 - x.2 : ℤ) : ℝ) * (Real.pi / a))
      rw [w11G6_integral_exp_two a ha] at h
      have hx1 : (y.1 : ℝ) * (Real.pi / a) - (x.1 : ℝ) * (Real.pi / a) =
          ((y.1 - x.1 : ℤ) : ℝ) * (Real.pi / a) := by
        push_cast
        ring
      have hx2 : (y.2 : ℝ) * (Real.pi / a) - (x.2 : ℝ) * (Real.pi / a) =
          ((y.2 - x.2 : ℤ) : ℝ) * (Real.pi / a) := by
        push_cast
        ring
      rw [w11G6_inner_translate U hUadd hUn, hx1, hx2, h]
      by_cases hik : i = k
      · rw [ite_eq_left hik]
        refine if_congr ?_ rfl rfl
        rw [sub_eq_zero, sub_eq_zero, Prod.ext_iff]
        exact ⟨fun hxy => ⟨hik, hxy.1.symm, hxy.2.symm⟩, fun hxy => ⟨hxy.2.1.symm, hxy.2.2.symm⟩⟩
      · rw [ite_eq_right hik, ite_eq_right fun hxy => hik hxy.1]
    refine ⟨fun i => ?_, hON⟩
    have hnorm : ‖ξ i‖ = 1 := by
      have h := hON i i (0, 0) (0, 0)
      rw [w11G6_inner_translate U hUadd hUn, sub_self, hU0,
        ContinuousLinearMap.id_apply, ite_eq_left ⟨rfl, rfl⟩] at h
      have h2 : ‖ξ i‖ ^ 2 = 1 := by
        rw [← @inner_self_eq_norm_sq ℂ, h]
        exact Complex.one_re
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
    have henergy : μ_spec (ξ i) {k | y₀ < k.2.2} = 0 := by
      refine MeasureTheory.measure_mono_null (fun k hk => ?_)
        (MeasureTheory.measure_union_null (hcone (ξ i))
          (MeasureTheory.measure_union_null (hξ i).2.1 (hξ i).2.2))
      by_contra hcon
      have h1 : 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 :=
        by_contra fun h => hcon (Or.inl h)
      have h2 : mass k ∈ Set.Icc m b := by_contra fun h => hcon (Or.inr (Or.inl h))
      have h3 : ¬ (a < |k.1| ∨ a < |k.2.1|) := fun h => hcon (Or.inr (Or.inr h))
      rw [not_or, not_lt, not_lt] at h3
      exact absurd (w11G6_energy_le a b y₀ k.1 k.2.1 k.2.2 hy hab h1.2 h3.1 h3.2 h2.2)
        (not_le.2 hk)
    refine ⟨hnorm, henergy, fun t ht => ?_⟩
    rw [hR _ t ht, Complex.ofReal_re]
    have hconst : ∫ _k : ℝ × ℝ × ℝ, Real.exp (-t * y₀) ∂(μ_spec (ξ i)) = Real.exp (-t * y₀) := by
      rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def, huniv, hnorm, one_pow,
        one_smul]
    rw [← hconst]
    refine MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const _)
      (w11G6_integrable_exp _ ((hconeAe _).mono fun k hk => hk.1) t ht) ?_
    filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 henergy] with k hk
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_nonneg ht (sub_nonneg.2 (not_lt.1 hk))]
  -- G8.1
  · intro W_out hW
    have hmem : ∀ ψ : ↥K₁_sub, (ψ : H) ∈ K₁ := by
      rintro ⟨_, φ, rfl⟩
      exact w11G6_proj_compl_null E μ_spec hEn hEi _ hAm φ
    obtain ⟨F, i₁, i₂, i₃, e, hdense, hinner⟩ := w11G6_closed_span
      (κ := fun r => Fin r → ↥K₁_sub) fun r ψ => W_out r fun i => (ψ i : H)
    refine ⟨F, i₁, i₂, i₃, e, hdense, fun r s ψ φ => ?_⟩
    rw [hinner, hW r s _ _ (fun i => hmem _) fun i => hmem _]
    rfl

end

end IsingStableParticles.Proofs
