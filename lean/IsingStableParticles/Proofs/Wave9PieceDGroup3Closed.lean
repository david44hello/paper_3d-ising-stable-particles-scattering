-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.TorusCounting
public import IsingStableParticles.Proofs.Wave3PrefixAndUnification
public import IsingStableParticles.Proofs.Wave6LocalDiagSamplingAndMainV2
public import IsingStableParticles.Proofs.Wave7TorusSymmetryAndTwoShellChain
public import IsingStableParticles.Proofs.Wave9FreeCubeTorusIso
public import IsingStableParticles.Proofs.Wave9PieceABulkMatch
public import IsingStableParticles.Proofs.Wave9PieceBExtFromThm31

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 closure (Part 1 — Section 4 (torus spectrum) Complete Closure): Theorem 4.1, Lemma 4.3, and Lemma 4.4
from `(I1)` Gibbs law + `(I2)` finite-volume Ising marginals + `(I3)` Huang Cor. 14.10 +
`(I4)` printed Theorem 3.1 (`b = 1`) ONLY

Closes Section 4 (torus spectrum) completely, without an abstract `ExteriorComparisonSystem`, abstract matches
or abstract torus spectra in the hypotheses. Combines:
- `torus_transfer_posDef_and_perron_frobenius_proof` (concrete torus spectra for all `(k, w₁, w₂)`),
- `PieceB.extSystem` (concrete `ExteriorComparisonSystem` on `(ℤ³ → Bool)` from `(I2)` + `(I4)`),
- `PieceA` (`sec4_z3_bulk_match_and_gibbs_cylinder_average_proof` + `cubeEquiv`),
- `pinnedPrefixModel` ↔ `(C ∪ S)` conditioning equivalence (discharging Huang Cor. 14.10 `(I3)`),
- `sec4_group3_discharge_from_concrete_free_cube_proof` → `sec4_local_patch_dlr_to_finite_box_4_2_diagonal_proof`
 → `thm31_dlr_to_torus_state_count_and_shells_unified_proof` → `cylinder_trace_bound_proof`,
 `cylinder_sharp_gap_proof`, and `torus_state_count_proof`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

namespace PieceD

/-- Global finite-Ising bijection preserves `hamiltonian`, `weight`, and `condExpect`. -/
lemma condExpect_equiv_global {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (M₁ : FiniteIsingModel V₁) (M₂ : FiniteIsingModel V₂) (e : V₁ ≃ V₂)
    (hJ : ∀ u v : V₁, M₂.J (e u) (e v) = M₁.J u v)
    (hH : ∀ u : V₁, M₂.h (e u) = M₁.h u)
    (S₁ : Finset V₁) (S₂ : Finset V₂) (hS : ∀ v : V₂, v ∈ S₂ ↔ e.symm v ∈ S₁)
    (b₂ : SpinConfig S₂) (f₂ : SpinConfig V₂ → ℝ) :
    M₁.condExpect S₁ (fun v => b₂ ⟨e v.1, (hS (e v.1)).mpr (by simp [v.2])⟩)
        (fun σ => f₂ (fun w => σ (e.symm w))) =
      M₂.condExpect S₂ b₂ f₂ := by
  let σEquiv : SpinConfig V₁ ≃ SpinConfig V₂ :=
    { toFun := fun σ w => σ (e.symm w)
      invFun := fun τ v => τ (e v)
      left_inv := fun σ => funext fun v => by simp
      right_inv := fun τ => funext fun w => by simp }
  have hHam : ∀ σ : SpinConfig V₁, M₂.hamiltonian (σEquiv σ) = M₁.hamiltonian σ := by
    intro σ
    unfold FiniteIsingModel.hamiltonian
    have hq : (∑ x : V₂, ∑ y : V₂, M₂.J x y * spinVal (σEquiv σ x) * spinVal (σEquiv σ y)) =
        ∑ x : V₁, ∑ y : V₁, M₁.J x y * spinVal (σ x) * spinVal (σ y) := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [σEquiv, hJ]
    have hl : (∑ x : V₂, M₂.h x * spinVal (σEquiv σ x)) = ∑ x : V₁, M₁.h x * spinVal (σ x) := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [σEquiv, hH]
    rw [hq, hl]
  have hWt : ∀ σ : SpinConfig V₁, M₂.weight (σEquiv σ) = M₁.weight σ := fun σ => by
    unfold FiniteIsingModel.weight; rw [hHam σ]
  let b₁ : SpinConfig S₁ := fun v => b₂ ⟨e v.1, (hS (e v.1)).mpr (by simp [v.2])⟩
  have hmem : ∀ σ : SpinConfig V₁, σ ∈ pinConfigs S₁ b₁ ↔ σEquiv σ ∈ pinConfigs S₂ b₂ := by
    intro σ
    simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and, σEquiv, b₁]
    constructor
    · intro h w
      have hw : e.symm w.1 ∈ S₁ := (hS w.1).mp w.2
      have h1 := h ⟨e.symm w.1, hw⟩
      have heq : (⟨e (e.symm w.1), (hS (e (e.symm w.1))).mpr (by simp [hw])⟩ : ↥S₂) = w :=
        Subtype.ext (e.apply_symm_apply w.1)
      rwa [heq] at h1
    · intro h v
      simpa [σEquiv] using h ⟨e v.1, (hS (e v.1)).mpr (by simp [v.2])⟩
  unfold FiniteIsingModel.condExpect
  have hnum : (∑ σ ∈ pinConfigs S₁ b₁, M₁.weight σ * f₂ (σEquiv σ)) =
      ∑ τ ∈ pinConfigs S₂ b₂, M₂.weight τ * f₂ τ := by
    refine Finset.sum_bij (fun σ _ => σEquiv σ)
      (fun σ hσ => (hmem σ).mp hσ)
      (fun _ _ _ _ h => σEquiv.injective h)
      (fun τ hτ => ⟨σEquiv.symm τ, (hmem _).mpr (by simpa using hτ), σEquiv.apply_symm_apply τ⟩)
      (fun σ _ => by rw [hWt σ])
  have hden : (∑ σ ∈ pinConfigs S₁ b₁, M₁.weight σ) = ∑ τ ∈ pinConfigs S₂ b₂, M₂.weight τ := by
    refine Finset.sum_bij (fun σ _ => σEquiv σ)
      (fun σ hσ => (hmem σ).mp hσ)
      (fun _ _ _ _ h => σEquiv.injective h)
      (fun τ hτ => ⟨σEquiv.symm τ, (hmem _).mpr (by simpa using hτ), σEquiv.apply_symm_apply τ⟩)
      (fun σ _ => by rw [hWt σ])
  exact congrArg₂ (· / ·) hnum hden

/-- Exact conditional-expectation identity for `pinnedPrefixModel M C τ` conditioned on `S`
(even when `S` and `C` overlap!): for any observable `f` depending only on `V \ C`,
`(pinnedPrefixModel M C τ).condExpect S b f = M.condExpect (C ∪ S) η f`, where `η` equals `τ` on
`C` and `b` on `S \ C`. -/
lemma pinnedPrefixModel_condExpect_eq_union {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (C S : Finset V) (τ : SpinConfig C) (b : SpinConfig S)
    (f : SpinConfig V → ℝ)
    (hf_free : ∀ σ₁ σ₂ : SpinConfig V, (∀ v, v ∉ C → σ₁ v = σ₂ v) → f σ₁ = f σ₂) :
    let η : SpinConfig ↥(C ∪ S) := fun v =>
      if hv : v.1 ∈ C then τ ⟨v.1, hv⟩
      else b ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
    (pinnedPrefixModel M C τ).condExpect S b f = M.condExpect (C ∪ S) η f := by
  intro η
  let HC : ℝ :=
    (1 / 2 : ℝ) * (∑ x ∈ C.attach, ∑ y ∈ C.attach, M.J x.1 y.1 * spinVal (τ x) * spinVal (τ y)) +
    ∑ x ∈ C.attach, M.h x.1 * spinVal (τ x)
  have hweight_rel : ∀ σ : SpinConfig V,
      M.weight (overwriteOn C τ σ) = (pinnedPrefixModel M C τ).weight σ * Real.exp HC := by
    intro σ
    unfold FiniteIsingModel.weight
    rw [← Real.exp_add]
    congr 1
    exact pinnedPrefixModel_hamiltonian_eq M C τ σ
  -- Bijection `{σ // σ ∈ pinConfigs S b} ≃ SpinConfig ↥(C \ S) × {σ' // σ' ∈ pinConfigs (C ∪ S) η}`
  let eqv : {σ : SpinConfig V // σ ∈ pinConfigs S b} ≃
      SpinConfig ↥(C \ S) × {σ' : SpinConfig V // σ' ∈ pinConfigs (C ∪ S) η} :=
    { toFun := fun ⟨σ, hσ⟩ =>
        (fun v => σ v.1,
         ⟨overwriteOn C τ σ, by
           rw [pinConfigs, Finset.mem_filter]
           refine ⟨Finset.mem_univ _, fun v => ?_⟩
           by_cases hvC : v.1 ∈ C
           · simp [overwriteOn, η, hvC]
           · have hvS : v.1 ∈ S := (Finset.mem_union.mp v.2).resolve_left hvC
             have hσS := (Finset.mem_filter.mp hσ).2 ⟨v.1, hvS⟩
             simp [overwriteOn, η, hvC, hσS]⟩)
      invFun := fun ⟨α, ⟨σ', hσ'⟩⟩ =>
        ⟨fun v => if hvS : v ∈ S then b ⟨v, hvS⟩
                  else if hvC : v ∈ C then α ⟨v, Finset.mem_sdiff.mpr ⟨hvC, hvS⟩⟩
                  else σ' v, by
          rw [pinConfigs, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun v => ?_⟩
          simp [v.2]⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        funext v
        by_cases hvS : v ∈ S
        · have hσS := (Finset.mem_filter.mp hσ).2 ⟨v, hvS⟩
          simp [hvS, hσS]
        · by_cases hvC : v ∈ C
          · simp [hvS, hvC]
          · simp [hvS, hvC, overwriteOn]
      right_inv := fun ⟨α, ⟨σ', hσ'⟩⟩ => by
        refine Prod.ext (funext fun v => ?_) (Subtype.ext (funext fun v => ?_))
        · have hvC : v.1 ∈ C := (Finset.mem_sdiff.mp v.2).1
          have hvS : v.1 ∉ S := (Finset.mem_sdiff.mp v.2).2
          simp [hvS, hvC]
        · by_cases hvC : v ∈ C
          · have hη := (Finset.mem_filter.mp hσ').2 ⟨v, Finset.mem_union_left S hvC⟩
            simp only [overwriteOn, hvC, ↓reduceDIte]
            simpa [η, hvC] using hη.symm
          · by_cases hvS : v ∈ S
            · have hη := (Finset.mem_filter.mp hσ').2 ⟨v, Finset.mem_union_right C hvS⟩
              simp only [overwriteOn, hvC, ↓reduceDIte, hvS]
              simpa [η, hvC] using hη.symm
            · simp [overwriteOn, hvC, hvS] }
  have hsum_rel : ∀ g : SpinConfig V → ℝ,
      (∀ σ₁ σ₂, (∀ v, v ∉ C → σ₁ v = σ₂ v) → g σ₁ = g σ₂) →
      (∑ σ ∈ pinConfigs S b, (pinnedPrefixModel M C τ).weight σ * g σ) * Real.exp HC =
        (Fintype.card (SpinConfig ↥(C \ S)) : ℝ) *
          ∑ σ' ∈ pinConfigs (C ∪ S) η, M.weight σ' * g σ' := by
    intro g hg_free
    rw [Finset.sum_mul]
    have hstep : (∑ σ ∈ pinConfigs S b, (pinnedPrefixModel M C τ).weight σ * g σ * Real.exp HC) =
        ∑ σ ∈ pinConfigs S b, M.weight (overwriteOn C τ σ) * g (overwriteOn C τ σ) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hg_eq : g σ = g (overwriteOn C τ σ) := hg_free σ _ fun v hv => by simp [overwriteOn, hv]
      rw [hg_eq, hweight_rel σ]; ring
    rw [hstep, ← Finset.sum_coe_sort (pinConfigs S b)]
    rw [Fintype.sum_equiv eqv
      (fun x => M.weight (overwriteOn C τ x.1) * g (overwriteOn C τ x.1))
      (fun p => M.weight p.2.1 * g p.2.1) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    exact Finset.sum_coe_sort (pinConfigs (C ∪ S) η) (fun σ' => M.weight σ' * g σ')
  have hnum := hsum_rel f hf_free
  have hden := hsum_rel (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at hden
  have hexp_pos : 0 < Real.exp HC := Real.exp_pos HC
  have hcard_pos : (0 : ℝ) < (Fintype.card (SpinConfig ↥(C \ S)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (SpinConfig ↥(C \ S)))
  unfold FiniteIsingModel.condExpect
  have hdiv_eq :
      ((∑ σ ∈ pinConfigs S b, (pinnedPrefixModel M C τ).weight σ * f σ) * Real.exp HC) /
        ((∑ σ ∈ pinConfigs S b, (pinnedPrefixModel M C τ).weight σ) * Real.exp HC) =
      ((Fintype.card (SpinConfig ↥(C \ S)) : ℝ) *
        ∑ σ' ∈ pinConfigs (C ∪ S) η, M.weight σ' * f σ') /
      ((Fintype.card (SpinConfig ↥(C \ S)) : ℝ) *
        ∑ σ' ∈ pinConfigs (C ∪ S) η, M.weight σ') := by
    exact congrArg₂ (· / ·) hnum hden
  rw [mul_div_mul_right _ _ hexp_pos.ne', mul_div_mul_left _ _ hcard_pos.ne'] at hdiv_eq
  exact hdiv_eq

/-- From `(I3)` distant-boundary Huang bounds on `M`, derive the exact `jointMarginalProb` ratio
bounds in `pinnedPrefixModel M C τ` for any `D` disjoint from `C`. -/
lemma pinnedPrefixModel_huang_jointMarginal {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (D C S : Finset V) (hDC : Disjoint D C)
    (i : SpinConfig D) (τ : SpinConfig C) (b : SpinConfig S)
    (c_lo c_hi : ℝ)
    (hI3 :
      let indD : SpinConfig V → ℝ := fun σ => if ∀ v : D, σ v.1 = i v then 1 else 0
      let η : SpinConfig ↥(C ∪ S) := fun v =>
        if hv : v.1 ∈ C then τ ⟨v.1, hv⟩
        else b ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
      let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
      c_lo * M.condExpect C ηC indD ≤ M.condExpect (C ∪ S) η indD ∧
      M.condExpect (C ∪ S) η indD ≤ c_hi * M.condExpect C ηC indD) :
    let M_pin := pinnedPrefixModel M C τ
    c_lo * (∑ σ ∈ pinConfigs D i, M_pin.prob σ) * (∑ σ ∈ pinConfigs S b, M_pin.prob σ) ≤
      M_pin.jointMarginalProb D S i b ∧
    M_pin.jointMarginalProb D S i b ≤
      c_hi * (∑ σ ∈ pinConfigs D i, M_pin.prob σ) * (∑ σ ∈ pinConfigs S b, M_pin.prob σ) := by
  intro M_pin
  let indD : SpinConfig V → ℝ := fun σ => if ∀ v : D, σ v.1 = i v then 1 else 0
  have hindD_free : ∀ σ₁ σ₂ : SpinConfig V, (∀ v, v ∉ C → σ₁ v = σ₂ v) → indD σ₁ = indD σ₂ := by
    intro σ₁ σ₂ heq
    dsimp only [indD]
    have hiff : (∀ v : D, σ₁ v.1 = i v) ↔ (∀ v : D, σ₂ v.1 = i v) := by
      constructor <;> intro h v
      · rw [← heq v.1 (Finset.disjoint_left.mp hDC v.2)]; exact h v
      · rw [heq v.1 (Finset.disjoint_left.mp hDC v.2)]; exact h v
    rw [if_congr hiff rfl rfl]
  let η : SpinConfig ↥(C ∪ S) := fun v =>
    if hv : v.1 ∈ C then τ ⟨v.1, hv⟩
    else b ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
  have hηC_eq : (fun v : C => η ⟨v.1, Finset.mem_union_left S v.2⟩) = τ := by
    funext v; simp [η, v.2]
  have hI3' : c_lo * M.condExpect C τ indD ≤ M.condExpect (C ∪ S) η indD ∧
      M.condExpect (C ∪ S) η indD ≤ c_hi * M.condExpect C τ indD := by
    simpa [indD, η, hηC_eq] using hI3
  have hexp_eq : (∑ σ ∈ pinConfigs D i, M_pin.prob σ) = M.condExpect C τ indD := by
    have h1 := pinnedPrefixModel_expect_eq M C τ indD hindD_free
    have h2 : M_pin.expect indD = ∑ σ ∈ pinConfigs D i, M_pin.prob σ := by
      unfold FiniteIsingModel.expect pinConfigs
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => by dsimp only [indD]; split_ifs <;> ring
    exact h2.symm.trans h1
  have hcond_eq : M_pin.condExpect S b indD = M.condExpect (C ∪ S) η indD :=
    pinnedPrefixModel_condExpect_eq_union M C S τ b indD hindD_free
  have hZ_pos : 0 < M_pin.partFn :=
    Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  have hSb_wt_pos : 0 < ∑ σ ∈ pinConfigs S b, M_pin.weight σ := by
    refine Finset.sum_pos (fun σ _ => Real.exp_pos _) ?_
    refine ⟨fun v => if hv : v ∈ S then b ⟨v, hv⟩ else false, ?_⟩
    simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v; simp [v.2]
  have hSb_prob_pos : 0 < ∑ σ ∈ pinConfigs S b, M_pin.prob σ := by
    unfold FiniteIsingModel.prob
    rw [← Finset.sum_div]
    exact div_pos hSb_wt_pos hZ_pos
  have hjoint_eq : M_pin.jointMarginalProb D S i b =
      M_pin.condExpect S b indD * (∑ σ ∈ pinConfigs S b, M_pin.prob σ) := by
    unfold FiniteIsingModel.jointMarginalProb FiniteIsingModel.condExpect FiniteIsingModel.prob
    rw [← Finset.sum_div, ← Finset.sum_div, div_mul_div_comm]
    have hnum_eq : (∑ σ ∈ pinConfigs S b, M_pin.weight σ * indD σ) =
        ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V =>
          (∀ v : D, σ v.1 = i v) ∧ (∀ v : S, σ v.1 = b v)), M_pin.weight σ := by
      unfold pinConfigs
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp only [indD]
      split_ifs <;> simp_all
    rw [hnum_eq]
    field_simp [hSb_wt_pos.ne', hZ_pos.ne']
  rw [hjoint_eq, hcond_eq, hexp_eq]
  exact ⟨mul_le_mul_of_nonneg_right hI3'.1 hSb_prob_pos.le,
         mul_le_mul_of_nonneg_right hI3'.2 hSb_prob_pos.le⟩

/-- Transfer a `Fin (2*r+1)³` free-cube conditional expectation of a central patch inside
`Q_R(0) ∩ Q_r^∘(0)` directly to the concrete `ℤ³` Gibbs bulk ratio via `PieceA`. -/
lemma freeCube_fin_to_bulk_ratio
    (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi μ]
    (β h : ℝ) (hβ : 0 ≤ β) (R r : ℕ) (d : ℝ)
    (hd0 : 0 ≤ d) (hr1 : 1 ≤ r) (hdr : d * (R : ℝ) ≤ (r : ℝ))
    (hGibbs : PieceA.GibbsOnCube μ β h hβ (0, 0, 0) r)
    (M_free : FiniteIsingModel (Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1)))
    (hJ_free : ∀ u v : Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1),
      let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
      M_free.J u v =
        if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
        then β else 0)
    (hH_free : ∀ u, M_free.h u = h)
    (Patch : Finset (Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1)))
    (hPatch_sub : ∀ u ∈ Patch,
      ((PieceA.cubeEquiv (0, 0, 0) r).symm u).1 ∈ PieceA.cubePts (0, 0, 0) R ∧
      ((PieceA.cubeEquiv (0, 0, 0) r).symm u).1 ∈ PieceA.cubeInt (0, 0, 0) r) :
    let FreeBd : Finset (Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1)) :=
      Finset.univ.filter (fun u =>
        u.1.1 = 0 ∨ u.1.1 = 2 * r ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * r ∨ u.2.2.1 = 0 ∨ u.2.2.1 = 2 * r)
    ∃ (A_ev : Bool → Set ((ℤ × ℤ × ℤ) → Bool))
      (D_ev : SpinConfig FreeBd → Set ((ℤ × ℤ × ℤ) → Bool)),
      (∀ u : Bool, A_ev u ∈ PieceB.EventB_Z3 R (0, 0, 0) ∧ 0 < (μ (A_ev u)).toReal) ∧
      (∀ b_ref : SpinConfig FreeBd,
        @MeasurableSet ((ℤ × ℤ × ℤ) → Bool)
          (MeasurableSpace.generateFrom (PieceB.FinCylU_Z3 R d (0, 0, 0))) (D_ev b_ref) ∧
        0 < (μ (D_ev b_ref)).toReal ∧
        0 < (μ (A_ev true ∩ D_ev b_ref)).toReal ∧
        0 < (μ (A_ev false ∩ D_ev b_ref)).toReal) ∧
      (∀ (u : Bool) (b_ref : SpinConfig FreeBd),
        M_free.condExpect FreeBd b_ref
          (fun σ => if ∀ v : Patch, σ v.1 = u then (1 : ℝ) else 0) =
        (μ (A_ev u ∩ D_ev b_ref)).toReal / (μ (D_ev b_ref)).toReal) := by
  intro FreeBd
  let e := PieceA.cubeEquiv (0, 0, 0) r
  let U_z3 : Finset (ℤ × ℤ × ℤ) := Patch.image (fun u => (e.symm u).1)
  have hU_subR : U_z3 ⊆ PieceA.cubePts (0, 0, 0) R := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    exact (hPatch_sub u hu).1
  have hU_subInt : U_z3 ⊆ PieceA.cubeInt (0, 0, 0) r := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    exact (hPatch_sub u hu).2
  have hS_iff : ∀ w : Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1),
      w ∈ FreeBd ↔ e.symm w ∈ PieceA.cubeFaces_sub (0, 0, 0) r := by
    intro w
    simp only [FreeBd, PieceA.cubeFaces_sub, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [PieceA.mem_cubeFaces_iff]
    simp [e]
  let b_to_z3 : SpinConfig FreeBd → SpinConfig ↥(PieceA.cubeFaces (0, 0, 0) r) := fun b_ref v =>
    let y : ↥(PieceA.cubePts (0, 0, 0) r) := ⟨v.1, Finset.mem_of_mem_filter v.1 v.2⟩
    b_ref ⟨e y, (hS_iff (e y)).mpr (by
      simp only [PieceA.cubeFaces_sub, Finset.mem_filter, Finset.mem_univ, true_and, e.symm_apply_apply]
      exact v.2)⟩
  let A_ev : Bool → Set ((ℤ × ℤ × ℤ) → Bool) := fun u => {σ | ∀ v : ↥U_z3, σ v.1 = u}
  let D_ev : SpinConfig FreeBd → Set ((ℤ × ℤ × ℤ) → Bool) := fun b_ref =>
    {σ | ∀ v : ↥(PieceA.cubeFaces (0, 0, 0) r), σ v.1 = b_to_z3 b_ref v}
  have hPieceA := fun (u : Bool) (b_ref : SpinConfig FreeBd) =>
    (sec4_z3_bulk_match_and_gibbs_cylinder_average_proof μ).2.1
      β h hβ (0, 0, 0) r hr1 hGibbs R d hd0 hdr U_z3 hU_subR hU_subInt
      (fun _ => u) (b_to_z3 b_ref)
  refine ⟨A_ev, D_ev, ?_, ?_, ?_⟩
  · intro u
    have h0 := hPieceA u (fun _ => false)
    exact ⟨h0.1, h0.2.2.1⟩
  · intro b_ref
    have ht := hPieceA true b_ref
    have hf := hPieceA false b_ref
    exact ⟨MeasurableSpace.measurableSet_generateFrom ht.2.1, ht.2.2.2.1, ht.2.2.2.2.1, hf.2.2.2.2.1⟩
  · intro u b_ref
    have hA := hPieceA u b_ref
    have hcond_bulk : (μ (A_ev u ∩ D_ev b_ref)).toReal / (μ (D_ev b_ref)).toReal =
        (PieceA.freeCubeModel (0, 0, 0) r β h hβ).condExpect (PieceA.cubeFaces_sub (0, 0, 0) r)
          (PieceA.facePin (0, 0, 0) r (b_to_z3 b_ref))
          (fun τ => if ∀ v : ↥U_z3, τ ⟨v.1, Finset.mem_of_mem_filter v.1 (hU_subInt v.2)⟩ = u
            then (1 : ℝ) else 0) := hA.2.2.2.2.2
    have hJ_eq : ∀ x y : ↥(PieceA.cubePts (0, 0, 0) r),
        M_free.J (e x) (e y) = (PieceA.freeCubeModel (0, 0, 0) r β h hβ).J x y := fun x y => by
      rw [hJ_free (e x) (e y), PieceA.freeCubeModel_J_eq]
    have hH_eq : ∀ x : ↥(PieceA.cubePts (0, 0, 0) r),
        M_free.h (e x) = (PieceA.freeCubeModel (0, 0, 0) r β h hβ).h x := fun x => hH_free (e x)
    have hglob := condExpect_equiv_global
      (PieceA.freeCubeModel (0, 0, 0) r β h hβ) M_free e hJ_eq hH_eq
      (PieceA.cubeFaces_sub (0, 0, 0) r) FreeBd hS_iff b_ref
      (fun σ => if ∀ v : Patch, σ v.1 = u then (1 : ℝ) else 0)
    rw [← hglob, hcond_bulk]
    refine congrArg (FiniteIsingModel.condExpect _ _ _) (funext fun τ => ?_)
    have hiff : (∀ v : Patch, τ (e.symm v.1) = u) ↔
        (∀ v : ↥U_z3, τ ⟨v.1, Finset.mem_of_mem_filter v.1 (hU_subInt v.2)⟩ = u) := by
      constructor
      · intro h v
        rcases Finset.mem_image.mp v.2 with ⟨w, hw, hwEq⟩
        have hsub : (⟨v.1, Finset.mem_of_mem_filter v.1 (hU_subInt v.2)⟩ :
            ↥(PieceA.cubePts (0, 0, 0) r)) = e.symm w := Subtype.ext hwEq.symm
        rw [hsub]
        exact h ⟨w, hw⟩
      · intro h v
        have hmem : (e.symm v.1).1 ∈ U_z3 := Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩
        have hsub : e.symm v.1 =
            ⟨(e.symm v.1).1, Finset.mem_of_mem_filter _ (hU_subInt hmem)⟩ := Subtype.ext rfl
        rw [hsub]
        exact h ⟨(e.symm v.1).1, hmem⟩
    exact if_congr hiff rfl rfl

/-- **Section 4 (torus spectrum) Complete Closure (`Theorem 4.1`, `Lemma 4.3`, `Lemma 4.4`)** from ONLY `(I1)` Gibbs
law on `ℤ³`, `(I2)` finite-volume Ising marginals, `(I3)` distant-boundary Huang Cor. 14.10 on the
free cube of radius `4 R`, and `(I4)` printed Theorem 3.1 (`b = 1`) for every `0 < ν < m`. -/
theorem sec4_group3_closed_from_gibbs_huang_and_thm31_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (hm : 0 < m)
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [hprob : ∀ k : ℕ, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    (hI1_gibbs :
      ∀ (k : ℕ) (x : ℤ × ℤ × ℤ) (r : ℕ), 1 ≤ r →
        PieceA.GibbsOnCube (μ k) (seq.β k) (seq.h k) (seq.β_pos k).le x r)
    (hI2_fin_marginals :
      ∀ (k : ℕ) (B_fin U_fin : Finset (ℤ × ℤ × ℤ)), Disjoint B_fin U_fin →
        (∀ (i : SpinConfig ↥B_fin) (j : SpinConfig ↥U_fin),
          0 < (μ k {σ | (∀ v : ↥B_fin, σ v.1 = i v) ∧ (∀ v : ↥U_fin, σ v.1 = j v)}).toReal) ∧
        ∃ (Ext : ℕ → Type) (_ : ∀ n, Fintype (Ext n)) (_ : ∀ n, DecidableEq (Ext n))
          (M_n : ∀ n, FiniteIsingModel (↥B_fin ⊕ ↥U_fin ⊕ Ext n)),
          ∀ (i : SpinConfig ↥B_fin) (j : SpinConfig ↥U_fin),
            Filter.Tendsto (fun n =>
              let B_s : Finset (↥B_fin ⊕ ↥U_fin ⊕ Ext n) :=
                Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
              let U_s : Finset (↥B_fin ⊕ ↥U_fin ⊕ Ext n) :=
                Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                  Sum.inr_injective.comp Sum.inl_injective⟩
              let i_s : SpinConfig B_s := fun v => Sum.elim i (fun _ => false) v.1
              let j_s : SpinConfig U_s := fun v =>
                Sum.elim (fun _ => false) (Sum.elim j (fun _ => false)) v.1
              (M_n n).jointMarginalProb B_s U_s i_s j_s)
              Filter.atTop
              (nhds ((μ k {σ | (∀ v : ↥B_fin, σ v.1 = i v) ∧
                (∀ v : ↥U_fin, σ v.1 = j v)}).toReal)))
    (hI3_huang :
      ∃ (c_lo c_hi : ℝ) (k_H : ℕ), 0 < c_lo ∧ 0 < c_hi ∧
        ∀ k : ℕ, k_H ≤ k →
          let M4 := PieceA.freeCubeModel (0, 0, 0) (4 * seq.R k) (seq.β k) (seq.h k) (seq.β_pos k).le
          let S := PieceA.cubeFaces_sub (0, 0, 0) (4 * seq.R k)
          ∀ (D C : Finset ↥(PieceA.cubePts (0, 0, 0) (4 * seq.R k))),
            D.Nonempty → (∀ u ∈ D, u.1 ∈ PieceA.cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
            ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
              let indD : SpinConfig ↥(PieceA.cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
                fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
              let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
              c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧
              M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD)
    (hI4_thm31 :
      ∀ ν : ℝ, 0 < ν → ν < m →
        ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
          ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
            ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
              A ∈ PieceB.EventB_Z3 (seq.R k) x → D ∈ PieceB.FinCylU_Z3 (seq.R k) d x →
              0 < (μ k A).toReal → 0 < (μ k D).toReal →
              0 < (μ k (A ∩ D)).toReal ∧
              |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
                C * Real.exp (-ν * d)) :
    ∃ (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        letI := prod_neZero_of_pos seq k w1 hw1
        letI := prod_neZero_of_pos seq k w2 hw2
        TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
          (torusConfig_card_pos seq k w1 w2 hw1 hw2))
      (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
      (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        letI := prod_neZero_of_pos seq k w1 hw1
        letI := prod_neZero_of_pos seq k w2 hw2
        SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ),
      (∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        letI := prod_neZero_of_pos seq k w1 hw1
        letI := prod_neZero_of_pos seq k w2 hw2
        IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
          (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2)) ∧
      (∃ K : ℕ, ∃ c : ℝ, ∃ w0 k0 : ℕ, 1 ≤ K ∧ 0 < c ∧
        ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2), w0 ≤ w → k0 ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          ∀ t : ℝ, (lw : ℝ) ≤ t →
            0 ≤ (spec k w1 w2 hw1 hw2).traceAt t - 1 ∧
            (spec k w1 w2 hw1 hw2).traceAt t - 1 ≤ Real.exp (-c * t)) ∧
      (∀ γ : ℝ, 0 < γ → γ < m →
        ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
          (spec k w w hw hw).HasGapAtLeast γ) ∧
      (∀ y : ℝ, 0 < y → y < 2 * m →
        ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
          ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
            ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
              C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) := by
  -- 1. Construct concrete Perron–Frobenius spectra for every `(k, w1, w2)` via `torus_transfer_posDef_and_perron_frobenius_proof`
  have hspec_ex : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      ∃ (S : TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
          (torusConfig_card_pos seq k w1 w2 hw1 hw2))
        (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ),
        IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k) S lam ξ := by
    intro k w1 w2 hw1 hw2
    exact (torus_transfer_posDef_and_perron_frobenius_proof w1 w2 1 (seq.R k)
      hw1 hw2 le_rfl (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k)).2.1
  let spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
        (torusConfig_card_pos seq k w1 w2 hw1 hw2) :=
    fun k w1 w2 hw1 hw2 => Classical.choose (hspec_ex k w1 w2 hw1 hw2)
  let perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ :=
    fun k w1 w2 hw1 hw2 => Classical.choose (Classical.choose_spec (hspec_ex k w1 w2 hw1 hw2))
  let perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ :=
    fun k w1 w2 hw1 hw2 =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hspec_ex k w1 w2 hw1 hw2)))
  have isConcrete : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
        (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2) :=
    fun k w1 w2 hw1 hw2 =>
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hspec_ex k w1 w2 hw1 hw2)))
  -- 2. Construct `ExteriorComparisonSystem` family `E ν` from `(I2)` + `(I4)` via `PieceB.extSystem`
  have hI4_nu' : ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < m),
      ∃ (C' : ℝ) (k0' : ℕ) (d0' : ℝ), 0 < C' ∧ 1 ≤ d0' ∧
        ∀ (k : ℕ) (d : ℝ), k0' ≤ k → d0' ≤ d →
          ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
            A ∈ PieceB.EventB_Z3 (seq.R k) x → D ∈ PieceB.FinCylU_Z3 (seq.R k) d x →
            0 < (μ k A).toReal → 0 < (μ k D).toReal →
            0 < (μ k (A ∩ D)).toReal ∧
            |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
              C' * Real.exp (-(m / (1 + 2 * PieceB.rhoOf m ν)) * d) := by
    intro ν hν0 hνm
    have hρ0 : 0 < PieceB.rhoOf m ν := PieceB.rhoOf_pos hν0 hνm
    have hν'0 : 0 < m / (1 + 2 * PieceB.rhoOf m ν) := div_pos hm (by linarith)
    have hν'm : m / (1 + 2 * PieceB.rhoOf m ν) < m :=
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    exact hI4_thm31 (m / (1 + 2 * PieceB.rhoOf m ν)) hν'0 hν'm
  let E : ∀ (ν : ℝ), 0 < ν → ν < m → ExteriorComparisonSystem reg seq := fun ν hν0 hνm =>
    let h := hI4_nu' ν hν0 hνm
    let C' := Classical.choose h
    let k0' := Classical.choose (Classical.choose_spec h)
    let d0' := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
    PieceB.extSystem m ν hm hν0 hνm μ hprob hI2_fin_marginals C' k0' d0' hspec.1 hspec.2.2
  have hE_ν : ∀ ν (h1 : 0 < ν) (h2 : ν < m), (E ν h1 h2).ν = ν := fun _ _ _ => rfl
  -- 3. Unpack `(I3)` Huang Cor. 14.10 constants and bump `c_hi' := max c_hi c_lo` so `c_lo ≤ c_hi'`
  obtain ⟨c_lo, c_hi_raw, k_H, hc_lo, hc_hi_raw, hHuang⟩ := hI3_huang
  let c_hi : ℝ := max c_hi_raw c_lo
  have hcle : c_lo ≤ c_hi := le_max_right _ _
  -- 4. Discharge `sec4_group3_discharge_from_concrete_free_cube_proof`
  have hg3 := sec4_group3_discharge_from_concrete_free_cube_proof
    m hm E hE_ν c_lo c_hi hc_lo hcle k_H 1
    (by
      intro h1 h2 _E_half K w k w1 w2 hw1 hw2 hK _ hk lw hlw1 _ hlw2 _ hlw16
        R _d r_L r_s _VL _Vs _dn _FBL _PL FreeBd_s Patch_s
      have hR3 : 3 ≤ R := seq.R_ge_three k
      have hR1 : 1 ≤ R := by omega
      refine ⟨2 * lw, fun t ht _ _ => ⟨?_, ?_⟩⟩
      · -- Unpinned large-cube bulk match at `r_L = (lw * R + 7) / 8`, `d = lw / 8`
        intro M_free_L hJL hHL _b
        have hrad := (sec4_z3_bulk_match_and_gibbs_cylinder_average_proof (μ k)).2.2.1.1 lw R
          (by omega) hR1
        have hpatch_sub : ∀ u ∈ (Finset.univ.filter (fun u : Fin (2 * r_L + 1) × Fin (2 * r_L + 1) × Fin (2 * r_L + 1) =>
            r_L ≤ u.1.1 ∧ u.1.1 < r_L + R ∧ r_L ≤ u.2.1.1 ∧ u.2.1.1 < r_L + R ∧ u.2.2.1 = r_L)),
            ((PieceA.cubeEquiv (0, 0, 0) r_L).symm u).1 ∈ PieceA.cubePts (0, 0, 0) R ∧
            ((PieceA.cubeEquiv (0, 0, 0) r_L).symm u).1 ∈ PieceA.cubeInt (0, 0, 0) r_L := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have h16 : 16 * R ≤ lw * R := Nat.mul_le_mul_right R hlw16
          have hr_gt : R < r_L := by dsimp only [r_L]; omega
          rw [PieceA.mem_cubePts, PieceA.mem_cubeInt_iff, Equiv.apply_symm_apply]
          simp only [PieceA.cubeEquiv, Equiv.coe_fn_symm_mk]
          refine ⟨⟨by simp only [abs_le]; omega, by simp only [abs_le]; omega,
            by simp only [abs_le]; omega⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩
        obtain ⟨A_ev, D_ev, hAev, hDev, hEq⟩ :=
          freeCube_fin_to_bulk_ratio (μ k) (seq.β k) (seq.h k) (seq.β_pos k).le R r_L
            ((lw : ℝ) / 8) hrad.1 hrad.2.2 hrad.2.1 (hI1_gibbs k (0, 0, 0) r_L hrad.2.2)
            M_free_L hJL hHL _ hpatch_sub
        refine ⟨(0, 0, 0), A_ev, _, inferInstance, inferInstance, D_ev, hAev,
          fun idx => ⟨(hDev idx).1, (hDev idx).2.1⟩, fun u b_ref => ⟨b_ref, hEq u b_ref⟩⟩
      · -- Pinned small-cube Huang Cor. 14.10 bound at `r_s = 4 * R`
        intro M_free_s hJs hHs i a A_pat hA_union ij c1 c2 emb_s C_a τ_a C_free τ_free _M_s_pin
          τD_free _hτD b_ref
        let e := PieceA.cubeEquiv (0, 0, 0) r_s
        let M4 := PieceA.freeCubeModel (0, 0, 0) r_s (seq.β k) (seq.h k) (seq.β_pos k).le
        -- Prove `Disjoint Patch_s C_free` (sites in `Patch_s` map into `A_pat a`, which is disjoint from `C_a`!)
        have hDC_free : Disjoint Patch_s C_free := by
          rw [Finset.disjoint_left]
          intro u huP huC
          simp only [Patch_s, Finset.mem_filter, Finset.mem_univ, true_and] at huP
          simp only [C_free, Finset.mem_filter, Finset.mem_univ, true_and] at huC
          -- `emb_s u ∈ A_pat a`
          have hemb_in_a : emb_s u ∈ A_pat a := by
            simp only [A_pat, Finset.mem_filter, Finset.mem_univ, true_and]
            have h1_val : (emb_s u).1.val = ij.1.1 * R + (u.1.1 - r_s) := by
              have hmul : (ij.1.1 + 1) * R ≤ w1 * R :=
                Nat.mul_le_mul_right R (Nat.succ_le_of_lt ij.1.2)
              have hlt : ij.1.1 * R + (u.1.1 - r_s) < w1 * R := by
                have h1 : (ij.1.1 + 1) * R = ij.1.1 * R + R := Nat.succ_mul ij.1.1 R
                omega
              have hcast : (emb_s u).1 = ((ij.1.1 * R + (u.1.1 - r_s) : ℕ) : ZMod (w1 * R)) := by
                dsimp only [emb_s, c1]
                have hnat : ij.1.1 * R + (u.1.1 - r_s) + r_s = ij.1.1 * R + u.1.1 := by omega
                have hzc : ((ij.1.1 * R + (u.1.1 - r_s) : ℕ) : ZMod (w1 * R)) + (r_s : ZMod (w1 * R)) =
                    ((ij.1.1 * R : ℕ) : ZMod (w1 * R)) + (u.1.1 : ZMod (w1 * R)) := by
                  norm_cast; rw [hnat]
                exact (eq_sub_of_add_eq hzc).symm
              rw [hcast, ZMod.val_natCast_of_lt hlt]
            have h2_val : (emb_s u).2.1.val = ij.2.1 * R + (u.2.1.1 - r_s) := by
              have hmul : (ij.2.1 + 1) * R ≤ w2 * R :=
                Nat.mul_le_mul_right R (Nat.succ_le_of_lt ij.2.2)
              have hlt : ij.2.1 * R + (u.2.1.1 - r_s) < w2 * R := by
                have h1 : (ij.2.1 + 1) * R = ij.2.1 * R + R := Nat.succ_mul ij.2.1 R
                omega
              have hcast : (emb_s u).2.1 = ((ij.2.1 * R + (u.2.1.1 - r_s) : ℕ) : ZMod (w2 * R)) := by
                dsimp only [emb_s, c2]
                have hnat : ij.2.1 * R + (u.2.1.1 - r_s) + r_s = ij.2.1 * R + u.2.1.1 := by omega
                have hzc : ((ij.2.1 * R + (u.2.1.1 - r_s) : ℕ) : ZMod (w2 * R)) + (r_s : ZMod (w2 * R)) =
                    ((ij.2.1 * R : ℕ) : ZMod (w2 * R)) + (u.2.1.1 : ZMod (w2 * R)) := by
                  norm_cast; rw [hnat]
                exact (eq_sub_of_add_eq hzc).symm
              rw [hcast, ZMod.val_natCast_of_lt hlt]
            have h3_val : (emb_s u).2.2 = 0 := by
              dsimp only [emb_s]; rw [huP.2.2.2.2]; ring
            refine ⟨h3_val, ?_, ?_⟩
            · rw [h1_val, mul_comm ij.1.1 R, Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt (by omega), add_zero]
            · rw [h2_val, mul_comm ij.2.1 R, Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt (by omega), add_zero]
          -- `emb_s u ∈ C_a = prefixSubset A_pat a.1` gives some `k < a.1` with `emb_s u ∈ A_pat k`
          simp only [C_a, prefixSubset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and] at huC
          obtain ⟨k', hk'_lt, hk'_mem⟩ := huC
          simp only [A_pat, Finset.mem_filter, Finset.mem_univ, true_and] at hemb_in_a hk'_mem
          have hpair : finProdFinEquiv.symm k' = finProdFinEquiv.symm a := by
            refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
            · exact hk'_mem.2.1.symm.trans hemb_in_a.2.1
            · exact hk'_mem.2.2.symm.trans hemb_in_a.2.2
          have hka : k' = a := finProdFinEquiv.symm.injective hpair
          omega
        -- Transport `(I3)` from `M4` on `cubePts (0,0,0) r_s` to `M_free_s` via `e`
        have hI3_free :
            let indD : SpinConfig (Fin (2 * r_s + 1) × Fin (2 * r_s + 1) × Fin (2 * r_s + 1)) → ℝ :=
              fun σ => if ∀ v : Patch_s, σ v.1 = τD_free v then 1 else 0
            let η : SpinConfig ↥(C_free ∪ FreeBd_s) := fun v =>
              if hv : v.1 ∈ C_free then τ_free ⟨v.1, hv⟩
              else b_ref ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
            let ηC : SpinConfig C_free := fun v => η ⟨v.1, Finset.mem_union_left FreeBd_s v.2⟩
            c_lo * M_free_s.condExpect C_free ηC indD ≤ M_free_s.condExpect (C_free ∪ FreeBd_s) η indD ∧
            M_free_s.condExpect (C_free ∪ FreeBd_s) η indD ≤ c_hi * M_free_s.condExpect C_free ηC indD := by
          intro indD η ηC
          let D_z3 : Finset ↥(PieceA.cubePts (0, 0, 0) r_s) := Patch_s.map e.symm.toEmbedding
          let C_z3 : Finset ↥(PieceA.cubePts (0, 0, 0) r_s) := C_free.map e.symm.toEmbedding
          let S_z3 := PieceA.cubeFaces_sub (0, 0, 0) r_s
          have hD_ne : D_z3.Nonempty := by
            have hrs : r_s = 4 * R := rfl
            refine ⟨e.symm (⟨r_s, by omega⟩, ⟨r_s, by omega⟩, ⟨r_s, by omega⟩),
              Finset.mem_map.mpr ⟨_, ?_, rfl⟩⟩
            simp only [Patch_s, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨le_rfl, by omega, le_rfl, by omega, trivial⟩
          have hD_subR : ∀ u ∈ D_z3, u.1 ∈ PieceA.cubePts (0, 0, 0) R := by
            have hrs : r_s = 4 * R := rfl
            intro u hu
            rcases Finset.mem_map.mp hu with ⟨w, hw, rfl⟩
            simp only [Patch_s, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            rw [PieceA.mem_cubePts]
            dsimp only [Equiv.coe_toEmbedding, e, PieceA.cubeEquiv]
            simp only [Equiv.coe_fn_symm_mk, abs_le]
            omega
          have hDC_z3 : Disjoint D_z3 C_z3 := by
            rw [Finset.disjoint_left]
            intro u huD huC
            rcases Finset.mem_map.mp huD with ⟨w1, hw1, rfl⟩
            rcases Finset.mem_map.mp huC with ⟨w2, hw2, heq⟩
            have h12 : w1 = w2 := e.symm.injective heq.symm
            subst h12
            exact Finset.disjoint_left.mp hDC_free hw1 hw2
          have hS_iff : ∀ w : Fin (2 * r_s + 1) × Fin (2 * r_s + 1) × Fin (2 * r_s + 1),
              w ∈ FreeBd_s ↔ e.symm w ∈ S_z3 := by
            intro w
            simp only [FreeBd_s, S_z3, PieceA.cubeFaces_sub, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [PieceA.mem_cubeFaces_iff]
            simp [e]
          have hC_iff : ∀ w, w ∈ C_free ↔ e.symm w ∈ C_z3 := by
            intro w
            simp only [C_z3, Finset.mem_map, Equiv.coe_toEmbedding]
            exact ⟨fun h => ⟨w, h, rfl⟩, fun ⟨w', hw', heq⟩ => by rwa [← e.symm.injective heq]⟩
          have hCS_iff : ∀ w, w ∈ C_free ∪ FreeBd_s ↔ e.symm w ∈ C_z3 ∪ S_z3 := fun w => by
            simp only [Finset.mem_union, hC_iff, hS_iff]
          let i_z3 : SpinConfig D_z3 := fun u =>
            τD_free ⟨e u.1, by
              rcases Finset.mem_map.mp u.2 with ⟨w, hw, hwEq⟩
              dsimp only [Equiv.coe_toEmbedding] at hwEq
              rw [← hwEq, e.apply_symm_apply]
              exact hw⟩
          let η_z3 : SpinConfig ↥(C_z3 ∪ S_z3) := fun u =>
            η ⟨e u.1, (hCS_iff (e u.1)).mpr (by rw [e.symm_apply_apply]; exact u.2)⟩
          have hH_raw := hHuang k hk D_z3 C_z3 hD_ne hD_subR hDC_z3 i_z3 η_z3
          have hJ_eq : ∀ x y, M_free_s.J (e x) (e y) = M4.J x y := fun x y => by
            rw [hJs (e x) (e y), PieceA.freeCubeModel_J_eq]
          have hH_eq : ∀ x, M_free_s.h (e x) = M4.h x := fun x => hHs (e x)
          have hC_eq := condExpect_equiv_global M4 M_free_s e hJ_eq hH_eq C_z3 C_free hC_iff ηC indD
          have hCS_eq := condExpect_equiv_global M4 M_free_s e hJ_eq hH_eq
            (C_z3 ∪ S_z3) (C_free ∪ FreeBd_s) hCS_iff η indD
          have hind_eq : (fun σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) r_s) =>
              indD (fun w => σ (e.symm w))) =
              (fun σ => if ∀ v : D_z3, σ v.1 = i_z3 v then (1 : ℝ) else 0) := by
            funext σ
            dsimp only [indD]
            have hiff : (∀ v : Patch_s, σ (e.symm v.1) = τD_free v) ↔
                (∀ v : D_z3, σ v.1 = i_z3 v) := by
              constructor
              · intro h v
                rcases Finset.mem_map.mp v.2 with ⟨w, hw, hwEq⟩
                dsimp only [Equiv.coe_toEmbedding] at hwEq
                have h1 := h ⟨w, hw⟩
                dsimp only [i_z3]
                have harg : (⟨e v.1, by
                    rcases Finset.mem_map.mp v.2 with ⟨w', hw', hw'Eq⟩
                    dsimp only [Equiv.coe_toEmbedding] at hw'Eq
                    rw [← hw'Eq, e.apply_symm_apply]
                    exact hw'⟩ : ↥Patch_s) = ⟨w, hw⟩ :=
                  Subtype.ext (by dsimp only; rw [← hwEq, e.apply_symm_apply])
                rw [harg]
                simpa only [hwEq] using h1
              · intro h v
                have hv_mem : e.symm v.1 ∈ D_z3 := Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩
                have h1 := h ⟨e.symm v.1, hv_mem⟩
                dsimp only [i_z3] at h1
                have harg : (⟨e (e.symm v.1), by
                    rw [e.apply_symm_apply]; exact v.2⟩ : ↥Patch_s) = v :=
                  Subtype.ext (e.apply_symm_apply v.1)
                exact h1.trans (congrArg τD_free harg)
            rw [if_congr hiff rfl rfl]
          have hC_pin_eq : (fun v : C_z3 => ηC ⟨e v.1, (hC_iff (e v.1)).mpr (by simp [v.2])⟩) =
              (fun v : C_z3 => η_z3 ⟨v.1, Finset.mem_union_left S_z3 v.2⟩) := by
            funext v; rfl
          have hCS_pin_eq : (fun v : ↥(C_z3 ∪ S_z3) => η ⟨e v.1, (hCS_iff (e v.1)).mpr (by simp [v.2])⟩) =
              η_z3 := by
            funext v; rfl
          rw [← hC_eq, ← hCS_eq, hind_eq, hC_pin_eq, hCS_pin_eq]
          refine ⟨hH_raw.1, le_trans hH_raw.2 ?_⟩
          have hcond_nn : 0 ≤ M4.condExpect C_z3 (fun v => η_z3 ⟨v.1, Finset.mem_union_left S_z3 v.2⟩)
              (fun σ => if ∀ v : D_z3, σ v.1 = i_z3 v then (1 : ℝ) else 0) := by
            unfold FiniteIsingModel.condExpect
            refine div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (Real.exp_pos _).le ?_)
              (Finset.sum_nonneg fun σ _ => (Real.exp_pos _).le)
            dsimp only
            split_ifs <;> linarith
          exact mul_le_mul_of_nonneg_right (le_max_left c_hi_raw c_lo) hcond_nn
        exact pinnedPrefixModel_huang_jointMarginal M_free_s Patch_s C_free FreeBd_s
          hDC_free τD_free τ_free b_ref c_lo c_hi hI3_free)
    (by
      intro ν hν0 hνm
      refine ⟨0, 8, fun k w _hw _ hk_w => ?_⟩
      dsimp only
      let R := seq.R k
      have hR3 : 3 ≤ R := seq.R_ge_three k
      have hR1 : 1 ≤ R := by omega
      let l : ℕ := w / 4
      have hl2 : 2 ≤ l := by dsimp only [l]; omega
      let rad : ℕ := (l - 1) * R
      intro M_free hJ_f hH_f
      have hrad := (sec4_z3_bulk_match_and_gibbs_cylinder_average_proof (μ k)).2.2.1.2.1 l R hl2 hR1
      have hd_eq : ((l : ℝ) - 1) = ((l - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
      have hpatch_sub : ∀ u ∈ (Finset.univ.filter (fun u : Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1) =>
          rad ≤ u.1.1 ∧ u.1.1 < rad + R ∧ rad ≤ u.2.1.1 ∧ u.2.1.1 < rad + R ∧ u.2.2.1 = rad)),
          ((PieceA.cubeEquiv (0, 0, 0) rad).symm u).1 ∈ PieceA.cubePts (0, 0, 0) R ∧
          ((PieceA.cubeEquiv (0, 0, 0) rad).symm u).1 ∈ PieceA.cubeInt (0, 0, 0) rad := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hrad_ge : R ≤ rad := by
          dsimp only [rad]
          calc R = 1 * R := (one_mul R).symm
            _ ≤ (l - 1) * R := Nat.mul_le_mul_right R (by omega)
        rw [PieceA.mem_cubePts, PieceA.mem_cubeInt_iff, Equiv.apply_symm_apply]
        simp only [PieceA.cubeEquiv, Equiv.coe_fn_symm_mk]
        refine ⟨⟨by simp only [abs_le]; omega, by simp only [abs_le]; omega,
          by simp only [abs_le]; omega⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩
      -- Wait: when `l = 2`, `rad = R`, so `u.1.1 = rad + R - 1` has `u.1.1 < 2 * rad`! Check: `rad + R = 2 * R = 2 * rad`, so `u.1.1 < 2 * rad` STILL holds strictly!
      obtain ⟨A_ev, D_ev, hAev, hDev, hEq⟩ :=
        freeCube_fin_to_bulk_ratio (μ k) (seq.β k) (seq.h k) (seq.β_pos k).le R rad
          ((l : ℝ) - 1) (hd_eq ▸ hrad.1) hrad.2.2 (hd_eq ▸ hrad.2.1)
          (hI1_gibbs k (0, 0, 0) rad hrad.2.2) M_free hJ_f hH_f _ hpatch_sub
      exact ⟨fun _ => (0, 0, 0), fun _ => A_ev, fun _ => D_ev,
        fun _ => hAev, fun _ => hDev, fun _ => hEq⟩)
  -- 5. Chain into `sec4_local_patch_dlr_to_finite_box_4_2_diagonal_proof` → `thm31_dlr_to_torus_state_count_and_shells_unified_proof`
  have hm_half_pos : 0 < m / 2 := half_pos hm
  have hm_half_lt : m / 2 < m := half_lt_self hm
  obtain ⟨C_box, w_thresh, k_thresh, hCbox, hfinite_box_4_2⟩ :=
    (sec4_local_patch_dlr_to_finite_box_4_2_diagonal_proof
      m hm (E (m / 2) hm_half_pos hm_half_lt) rfl (c_hi / c_lo) hg3.1.1 k_H 1
      (hg3.1.2 hm_half_pos hm_half_lt)).2
  obtain ⟨T, hTm, hTspec, hThm41, _⟩ :=
    thm31_dlr_to_torus_state_count_and_shells_unified_proof
      m hm E hE_ν spec perron perronVec isConcrete hg3.2 C_box hCbox w_thresh k_thresh hfinite_box_4_2
  -- 6. Export concrete spectra + Lemma 4.3 + Lemma 4.4 + Theorem 4.1!
  have hLem43 := cylinder_trace_bound_proof T
  refine ⟨spec, perron, perronVec, isConcrete, ?_, ?_, hThm41⟩
  · rcases hLem43 with ⟨K, c, w0, k0, hK, hc, hbd⟩
    refine ⟨K, c, w0, k0, hK, hc, ?_⟩
    intro w k w1 w2 hw1 hw2 hw hk
    dsimp only
    intro h1 h2 h3 h4 t ht
    simpa only [hTspec k w1 w2 hw1 hw2] using hbd w k w1 w2 hw1 hw2 hw hk h1 h2 h3 h4 t ht
  · intro γ hγ0 hγm
    obtain ⟨k0, w0, hgap⟩ := cylinder_sharp_gap_proof T γ hγ0 (hTm.symm ▸ hγm)
    exact ⟨k0, w0, fun k w hw hk hw0 => hTspec k w w hw hw ▸ hgap k w hw hk hw0⟩

end PieceD

end IsingStableParticles.Proofs
