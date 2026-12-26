-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.Wave2Defs
public import Mathlib.Analysis.Real.Sqrt

import IsingStableParticles.Proofs.FiniteIsing
import IsingStableParticles.Proofs.Wave9Group2FieldInterpLocalTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: from an increasing `F` to `f = E[F | σ_LB]` in the local test (`P406–430`)

One standalone four-clause theorem on an arbitrary finite ferromagnetic model, with no new `Defs`.
Write `f_M σ = E_M[F | σ_LB]`, a function of the spins in `LB` only.
1. **The field on `LB` does not change `f`.** With `σ_LB` fixed, the extra weight is a constant and
 cancels between the numerator and the denominator of the conditional mean.
2. **`f` is increasing with range at most `D(F, LB)`.** The conditional mean of an increasing `F` is
 increasing in the pinned spins (Holley), so `f` lies between its all-minus and all-plus values.
3. **Averaging over `σ_LB`.** For `B ⊆ LB` and `Z` depending only on `LB`, replacing `F` by `f`
 changes neither `D(·, B)` nor `Cov(·, Z)`.
4. **`(3.2)` for `F` itself.** The field-interpolation theorem applied to `f` gives `(3.2)` with the
 interior field restored if this field is small enough,
 and clauses 1–3 turn it back into a statement about `F`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Pinned configurations -/

private lemma mem_pin_iff {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (τ : SpinConfig S) (σ : SpinConfig V) : σ ∈ pinConfigs S τ ↔ ∀ v : S, σ v.1 = τ v := by
  unfold pinConfigs
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

private lemma exists_mem_pin {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (τ : SpinConfig S) : ∃ σ : SpinConfig V, σ ∈ pinConfigs S τ :=
  ⟨fun v => if hv : v ∈ S then τ ⟨v, hv⟩ else false,
    (mem_pin_iff S τ _).mpr fun v => by simp [v.2]⟩

private lemma pin_mass_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) :
    (∑ σ ∈ pinConfigs S τ, M.weight σ) ≠ 0 :=
  (Finset.sum_pos (fun _ _ => Real.exp_pos _) (exists_mem_pin S τ)).ne'

/-- An observable of the spins in `LB` is constant once those spins are pinned. -/
private lemma local_const_on_pin {V : Type*} [Fintype V] [DecidableEq V] (LB : Finset V)
    (G : SpinConfig V → ℝ)
    (hG : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ LB, σ₁ v = σ₂ v) → G σ₁ = G σ₂)
    (ρ : SpinConfig LB) {σ σ₀ : SpinConfig V} (hσ : σ ∈ pinConfigs LB ρ)
    (hσ₀ : σ₀ ∈ pinConfigs LB ρ) : G σ = G σ₀ :=
  hG σ σ₀ fun v hv =>
    ((mem_pin_iff LB ρ σ).mp hσ ⟨v, hv⟩).trans ((mem_pin_iff LB ρ σ₀).mp hσ₀ ⟨v, hv⟩).symm

/-! ### Averaging over the spins in `LB` -/

/-- On one block of fixed `σ_LB`, `F` and its conditional mean have the same weighted sum against
any observable of the spins in `LB`. -/
private lemma block_sum_condExpect {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (LB : Finset V) (F G : SpinConfig V → ℝ)
    (hG : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ LB, σ₁ v = σ₂ v) → G σ₁ = G σ₂) (ρ : SpinConfig LB) :
    (∑ σ ∈ pinConfigs LB ρ, M.weight σ * (F σ * G σ)) =
      ∑ σ ∈ pinConfigs LB ρ,
        M.weight σ * (M.condExpect LB (fun v => σ v.1) F * G σ) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_mem_pin LB ρ
  have hleft : (∑ σ ∈ pinConfigs LB ρ, M.weight σ * (F σ * G σ)) =
      (∑ σ ∈ pinConfigs LB ρ, M.weight σ * F σ) * G σ₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [local_const_on_pin LB G hG ρ hσ hσ₀, mul_assoc]
  have hright : (∑ σ ∈ pinConfigs LB ρ,
        M.weight σ * (M.condExpect LB (fun v => σ v.1) F * G σ)) =
      (∑ σ ∈ pinConfigs LB ρ, M.weight σ) * (M.condExpect LB ρ F * G σ₀) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hρ : (fun v : LB => σ v.1) = ρ := funext ((mem_pin_iff LB ρ σ).mp hσ)
    rw [local_const_on_pin LB G hG ρ hσ hσ₀, hρ]
  rw [hleft, hright, ← mul_assoc]
  congr 1
  exact (mul_div_cancel₀ _ (pin_mass_ne_zero M LB ρ)).symm

/-- The same identity summed over all configurations. -/
private lemma sum_condExpect {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (LB : Finset V) (F G : SpinConfig V → ℝ)
    (hG : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ LB, σ₁ v = σ₂ v) → G σ₁ = G σ₂) :
    (∑ σ : SpinConfig V, M.weight σ * (F σ * G σ)) =
      ∑ σ : SpinConfig V, M.weight σ * (M.condExpect LB (fun v => σ v.1) F * G σ) := by
  have hblocks : ∀ A : SpinConfig V → ℝ, (∑ σ : SpinConfig V, A σ) =
      ∑ ρ : SpinConfig LB, ∑ σ ∈ pinConfigs LB ρ, A σ := by
    intro A
    rw [← Finset.sum_fiberwise Finset.univ (fun (σ : SpinConfig V) (v : LB) => σ v.1) A]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext σ
    rw [mem_pin_iff, Finset.mem_filter, funext_iff]
    exact and_iff_right (Finset.mem_univ _)
  rw [hblocks, hblocks]
  exact Finset.sum_congr rfl fun ρ _ => block_sum_condExpect M LB F G hG ρ

/-- `E[F G] = E[E[F | σ_LB] G]` for `G` depending only on the spins in `LB`. -/
private lemma expect_mul_tower {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (LB : Finset V) (F G : SpinConfig V → ℝ)
    (hG : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ LB, σ₁ v = σ₂ v) → G σ₁ = G σ₂) :
    M.expect (fun σ => F σ * G σ) =
      M.expect (fun σ => M.condExpect LB (fun v => σ v.1) F * G σ) := by
  unfold FiniteIsingModel.expect FiniteIsingModel.prob
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [sum_condExpect M LB F G hG]

/-- `E[F] = E[E[F | σ_LB]]`. -/
private lemma expect_tower {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (LB : Finset V) (F : SpinConfig V → ℝ) :
    M.expect F = M.expect (fun σ => M.condExpect LB (fun v => σ v.1) F) := by
  simpa only [mul_one] using expect_mul_tower M LB F (fun _ => 1) fun _ _ _ => rfl

/-- `E[F | σ_B] = E[E[F | σ_LB] | σ_B]` for `B ⊆ LB`. -/
private lemma condExpect_tower {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B LB : Finset V) (hB : B ⊆ LB) (F : SpinConfig V → ℝ)
    (τ : SpinConfig B) :
    M.condExpect B τ F = M.condExpect B τ (fun σ => M.condExpect LB (fun v => σ v.1) F) := by
  have hind : ∀ A : SpinConfig V → ℝ, (∑ σ ∈ pinConfigs B τ, M.weight σ * A σ) =
      ∑ σ : SpinConfig V, M.weight σ * (A σ * if σ ∈ pinConfigs B τ then 1 else 0) := by
    intro A
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  have hloc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ LB, σ₁ v = σ₂ v) →
      (if σ₁ ∈ pinConfigs B τ then (1 : ℝ) else 0) =
        if σ₂ ∈ pinConfigs B τ then (1 : ℝ) else 0 := by
    intro σ₁ σ₂ hσ
    have hiff : σ₁ ∈ pinConfigs B τ ↔ σ₂ ∈ pinConfigs B τ := by
      rw [mem_pin_iff, mem_pin_iff]
      exact forall_congr' fun v => by rw [hσ v.1 (hB v.2)]
    simp only [hiff]
  unfold FiniteIsingModel.condExpect
  congr 1
  rw [hind, hind]
  exact sum_condExpect M LB F _ hloc

/-! ### The field on `LB` -/

/-- A field tilt multiplies each Gibbs weight by the exponential of the tilt. -/
private lemma tilt_weight {V : Type*} [Fintype V] [DecidableEq V]
    (M₀ : FiniteIsingModel V) (c : V → ℝ) (t : ℝ) (σ : SpinConfig V) :
    (tiltedFiniteIsing M₀ c t).weight σ =
      M₀.weight σ * Real.exp (t * ∑ v : V, c v * spinVal (σ v)) := by
  unfold FiniteIsingModel.weight FiniteIsingModel.hamiltonian tiltedFiniteIsing
  rw [← Real.exp_add]
  congr 1
  have hsum : (∑ v : V, (M₀.h v + t * c v) * spinVal (σ v)) =
      (∑ v : V, M₀.h v * spinVal (σ v)) + t * ∑ v : V, c v * spinVal (σ v) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  ring

/-- Conditional means given `σ_LB` do not see a change of field supported on `LB`. -/
private lemma condExpect_tilt_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M₀ : FiniteIsingModel V) (LB : Finset V) (c : V → ℝ) (hc : ∀ v, v ∉ LB → c v = 0) (t : ℝ)
    (F : SpinConfig V → ℝ) (ρ : SpinConfig LB) :
    (tiltedFiniteIsing M₀ c t).condExpect LB ρ F = M₀.condExpect LB ρ F := by
  obtain ⟨σ₀, hσ₀⟩ := exists_mem_pin LB ρ
  have hloc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ LB, σ₁ v = σ₂ v) →
      Real.exp (t * ∑ v : V, c v * spinVal (σ₁ v)) =
        Real.exp (t * ∑ v : V, c v * spinVal (σ₂ v)) := by
    intro σ₁ σ₂ hσ
    have hterm : ∀ v : V, c v * spinVal (σ₁ v) = c v * spinVal (σ₂ v) := by
      intro v
      by_cases hv : v ∈ LB
      · rw [hσ v hv]
      · rw [hc v hv, zero_mul, zero_mul]
    simp only [hterm]
  have hfactor : ∀ A : SpinConfig V → ℝ,
      (∑ σ ∈ pinConfigs LB ρ, (tiltedFiniteIsing M₀ c t).weight σ * A σ) =
        (∑ σ ∈ pinConfigs LB ρ, M₀.weight σ * A σ) *
          Real.exp (t * ∑ v : V, c v * spinVal (σ₀ v)) := by
    intro A
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [tilt_weight, local_const_on_pin LB _ hloc ρ hσ hσ₀]
    ring
  have hmass := hfactor fun _ => 1
  simp only [mul_one] at hmass
  unfold FiniteIsingModel.condExpect
  rw [hfactor F, hmass]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

/-! ### Monotonicity and range of `f` -/

/-- The conditional mean of an increasing `F` given `σ_LB` has range at most `D(F, LB)`. -/
private lemma abs_condExpect_sub_le_pinOsc {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (LB : Finset V) (F : SpinConfig V → ℝ) (hF : Monotone F)
    (ρ₁ ρ₂ : SpinConfig LB) :
    |M.condExpect LB ρ₁ F - M.condExpect LB ρ₂ F| ≤ M.pinOsc F LB := by
  have hlow : ∀ ρ : SpinConfig LB, M.condExpect LB (fun _ => false) F ≤ M.condExpect LB ρ F :=
    fun ρ => condExpect_monotone_in_pin M F hF LB _ ρ fun v => Bool.false_le (ρ v)
  have hhigh : ∀ ρ : SpinConfig LB, M.condExpect LB ρ F ≤ M.condExpect LB (fun _ => true) F :=
    fun ρ => condExpect_monotone_in_pin M F hF LB ρ _ fun v => Bool.le_true (ρ v)
  unfold FiniteIsingModel.pinOsc
  rw [abs_le]
  constructor <;> linarith [hlow ρ₁, hlow ρ₂, hhigh ρ₁, hhigh ρ₂]

/-- **Section 3.1, `P406–430`: the local test `(3.2)` for an increasing `F` itself.**
`f M σ = E_M[F | σ_LB]`, with `B ⊆ LB`, and `Z` depends only on the spins in `LB`.
1. `f` does not change under a change of field `t * c` supported on `LB`.
2. If `F` is increasing then `f` is increasing and `|f σ₁ - f σ₂| ≤ D(F, LB)`. The oscillation
 `D(F, LB)` does not change under a change of field supported on `LB`.
3. Under every model, `F` and `f` have the same means given the spins on `B`, the same `D(·, B)`,
 the same mean, and the same covariance with `Z`.
4. If `F` is increasing, `(3.2)` holds for `F` under `M₀` with `η / 2` and `K`, and the variances
 of the raw spin sum on `LB` (pinned on `B` and unpinned) and of `Z` are bounded along the field
 interpolation, and `(2 + K √C_Z) √C_Y |h_int| s_La ≤ η / 2`,
 then `(3.2)` holds for `F` with `η` and the same `K` once the field `h_int` is
 added on `LB`. When `M₀` has no field on `LB`, the final model has field `h_int` on `LB` and the
 field of `M₀` elsewhere. -/
theorem sec3_local_test_cond_expect_reduction_and_field_restoration_proof
    {V : Type} [Fintype V] [DecidableEq V] (M₀ : FiniteIsingModel V) (B LB : Finset V)
    (hB : B ⊆ LB) (F Z : SpinConfig V → ℝ)
    (hZ : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ LB, σ₁ v = σ₂ v) → Z σ₁ = Z σ₂) :
    let f : FiniteIsingModel V → SpinConfig V → ℝ :=
      fun M σ => M.condExpect LB (fun v => σ v.1) F
    -- Clause 1: the field on `LB` does not change `f`
    (∀ c : V → ℝ, (∀ v, v ∉ LB → c v = 0) →
       ∀ (t : ℝ) (σ : SpinConfig V), f (tiltedFiniteIsing M₀ c t) σ = f M₀ σ) ∧
    -- Clause 2: `f` is increasing with range at most `D(F, LB)`, which the field does not change
    ((Monotone F →
        Monotone (f M₀) ∧
        ∀ σ₁ σ₂ : SpinConfig V, |f M₀ σ₁ - f M₀ σ₂| ≤ M₀.pinOsc F LB) ∧
     (∀ c : V → ℝ, (∀ v, v ∉ LB → c v = 0) →
        ∀ t : ℝ, (tiltedFiniteIsing M₀ c t).pinOsc F LB = M₀.pinOsc F LB)) ∧
    -- Clause 3: averaging over the spins in `LB`, under every model
    (∀ M : FiniteIsingModel V,
       (∀ τ : SpinConfig B, M.condExpect B τ F = M.condExpect B τ (f M)) ∧
       M.pinOsc F B = M.pinOsc (f M) B ∧
       M.expect F = M.expect (f M) ∧
       M.cov F Z = M.cov (f M) Z) ∧
    -- Clause 4: `(3.2)` for `F` itself with the interior field restored, same `K`
    (Monotone F → ∀ h_int η K C_Y C_Z s_La : ℝ,
       0 ≤ K → 0 ≤ C_Y → 0 ≤ C_Z → 0 ≤ s_La →
       let M : ℝ → FiniteIsingModel V :=
         fun t => tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) t
       let Y_raw : SpinConfig V → ℝ := fun σ => ∑ i ∈ LB, spinVal (σ i)
       let condVar : FiniteIsingModel V → SpinConfig B → (SpinConfig V → ℝ) → ℝ :=
         fun M' τ g =>
           M'.condExpect B τ (fun σ => (g σ - M'.condExpect B τ g) * (g σ - M'.condExpect B τ g))
       M₀.pinOsc F B ≤ (η / 2) * M₀.pinOsc F LB + K * M₀.cov F Z →
       (∀ t ∈ Set.Icc (0 : ℝ) 1,
         (∀ e : Bool, condVar (M t) (fun _ => e) Y_raw ≤ C_Y * s_La ^ 2) ∧
         (M t).cov Y_raw Y_raw ≤ C_Y * s_La ^ 2 ∧
         (M t).cov Z Z ≤ C_Z) →
       (2 + K * Real.sqrt C_Z) * Real.sqrt C_Y * |h_int| * s_La ≤ η / 2 →
       ((∀ i ∈ LB, M₀.h i = 0) →
          ∀ i : V, (M 1).h i = if i ∈ LB then h_int else M₀.h i) ∧
       (M 1).pinOsc F B ≤ η * (M 1).pinOsc F LB + K * (M 1).cov F Z) := by
  intro f
  have hfield : ∀ c : V → ℝ, (∀ v, v ∉ LB → c v = 0) →
      ∀ (t : ℝ) (σ : SpinConfig V), f (tiltedFiniteIsing M₀ c t) σ = f M₀ σ :=
    fun c hc t σ => condExpect_tilt_eq M₀ LB c hc t F fun v => σ v.1
  have hosc : ∀ c : V → ℝ, (∀ v, v ∉ LB → c v = 0) →
      ∀ t : ℝ, (tiltedFiniteIsing M₀ c t).pinOsc F LB = M₀.pinOsc F LB := by
    intro c hc t
    unfold FiniteIsingModel.pinOsc
    rw [condExpect_tilt_eq M₀ LB c hc t F, condExpect_tilt_eq M₀ LB c hc t F]
  have hrange : Monotone F → ∀ σ₁ σ₂ : SpinConfig V, |f M₀ σ₁ - f M₀ σ₂| ≤ M₀.pinOsc F LB :=
    fun hF σ₁ σ₂ => abs_condExpect_sub_le_pinOsc M₀ LB F hF _ _
  have htower : ∀ M : FiniteIsingModel V,
      (∀ τ : SpinConfig B, M.condExpect B τ F = M.condExpect B τ (f M)) ∧
      M.pinOsc F B = M.pinOsc (f M) B ∧
      M.expect F = M.expect (f M) ∧
      M.cov F Z = M.cov (f M) Z := by
    intro M
    have hpin : ∀ τ : SpinConfig B, M.condExpect B τ F = M.condExpect B τ (f M) :=
      condExpect_tower M B LB hB F
    have hmean : M.expect F = M.expect (f M) := expect_tower M LB F
    refine ⟨hpin, ?_, hmean, ?_⟩
    · unfold FiniteIsingModel.pinOsc
      rw [hpin, hpin]
    · unfold FiniteIsingModel.cov
      rw [hmean, expect_mul_tower M LB F Z hZ]
  refine ⟨hfield, ⟨fun hF => ⟨fun σ₁ σ₂ hσ => ?_, hrange hF⟩, hosc⟩, htower, ?_⟩
  · exact condExpect_monotone_in_pin M₀ F hF LB _ _ fun v => hσ v.1
  · intro hF h_int η K C_Y C_Z s_La hK hC_Y hC_Z hs M Y_raw condVar h0 hvar hsmall
    have hsupp : ∀ v, v ∉ LB → (if v ∈ LB then h_int else 0) = 0 := fun v hv => ite_eq_right hv
    have hf1 : f (M 1) = f M₀ := funext (hfield _ hsupp 1)
    have hosc1 : (M 1).pinOsc F LB = M₀.pinOsc F LB := hosc _ hsupp 1
    rw [(htower M₀).2.1, (htower M₀).2.2.2] at h0
    have hrestored := sec3_local_test_interior_field_interpolation_proof.2.2 M₀ B LB (f M₀) Z
      h_int (M₀.pinOsc F LB) η K C_Y C_Z s_La hK hC_Y hC_Z hs (hrange hF) h0 hvar hsmall
    refine ⟨hrestored.1, ?_⟩
    rw [(htower (M 1)).2.1, (htower (M 1)).2.2.2, hosc1, hf1]
    exact hrestored.2

end IsingStableParticles.Proofs
