-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.FiniteIsing
public import IsingStableParticles.Proofs.TorusTransfer
public import IsingStableParticles.Proofs.Wave2FiniteIsingBridge
public import IsingStableParticles.Proofs.Wave3RowTransfer
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators Matrix

/-! ### Part 4: Pinned-Prefix Ising Model Equivalence on the Same Vertex Type (P641–710) -/

/-- Exact Hamiltonian decomposition under `overwriteOn C τ`:
`M.hamiltonian (overwriteOn C τ σ) = (pinnedPrefixModel M C τ).hamiltonian σ + H_C(τ)`,
where `H_C(τ)` depends only on `(M, C, τ)` and is independent of `σ`. -/
lemma pinnedPrefixModel_hamiltonian_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (C : Finset V) (τ : SpinConfig C) (σ : SpinConfig V) :
    M.hamiltonian (overwriteOn C τ σ) =
      (pinnedPrefixModel M C τ).hamiltonian σ +
      ((1 / 2 : ℝ) * (∑ x ∈ C.attach, ∑ y ∈ C.attach, M.J x.1 y.1 * spinVal (τ x) * spinVal (τ y)) +
        ∑ x ∈ C.attach, M.h x.1 * spinVal (τ x)) := by
  let F : Finset V := Finset.univ \ C
  have hdisj : Disjoint C F := Finset.disjoint_sdiff
  have hunion : C ∪ F = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ C)
  let σ' := overwriteOn C τ σ
  have hσ'_C : ∀ x (hx : x ∈ C), σ' x = τ ⟨x, hx⟩ := fun x hx => by simp [σ', overwriteOn, hx]
  have hσ'_F : ∀ x, x ∈ F → σ' x = σ x := fun x hx => by
    have hxC : x ∉ C := (Finset.mem_sdiff.mp hx).2
    simp [σ', overwriteOn, hxC]
  unfold FiniteIsingModel.hamiltonian
  have hfield1 : (∑ x : V, M.h x * spinVal (σ' x)) =
      (∑ x ∈ C, M.h x * spinVal (σ' x)) + ∑ x ∈ F, M.h x * spinVal (σ x) := by
    rw [← hunion, Finset.sum_union hdisj]
    congr 1; exact Finset.sum_congr rfl fun x hx => by rw [hσ'_F x hx]
  have hbond1 : (∑ x : V, ∑ y : V, M.J x y * spinVal (σ' x) * spinVal (σ' y)) =
      (∑ x ∈ C, ∑ y ∈ C, M.J x y * spinVal (σ' x) * spinVal (σ' y)) +
      2 * (∑ x ∈ F, ∑ y ∈ C, M.J x y * spinVal (σ x) * spinVal (σ' y)) +
      (∑ x ∈ F, ∑ y ∈ F, M.J x y * spinVal (σ x) * spinVal (σ y)) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hinner : ∀ x : V, (∑ y ∈ C ∪ F, M.J x y * spinVal (σ' x) * spinVal (σ' y)) =
        (∑ y ∈ C, M.J x y * spinVal (σ' x) * spinVal (σ' y)) +
        (∑ y ∈ F, M.J x y * spinVal (σ' x) * spinVal (σ' y)) := fun x => Finset.sum_union hdisj
    simp_rw [hinner, Finset.sum_add_distrib]
    have hCF : (∑ x ∈ C, ∑ y ∈ F, M.J x y * spinVal (σ' x) * spinVal (σ' y)) =
        ∑ x ∈ F, ∑ y ∈ C, M.J x y * spinVal (σ x) * spinVal (σ' y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => by
        rw [hσ'_F x hx, M.J_symm y x]; ring
    have hFC : (∑ x ∈ F, ∑ y ∈ C, M.J x y * spinVal (σ' x) * spinVal (σ' y)) =
        ∑ x ∈ F, ∑ y ∈ C, M.J x y * spinVal (σ x) * spinVal (σ' y) :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y _ => by rw [hσ'_F x hx]
    have hFF : (∑ x ∈ F, ∑ y ∈ F, M.J x y * spinVal (σ' x) * spinVal (σ' y)) =
        ∑ x ∈ F, ∑ y ∈ F, M.J x y * spinVal (σ x) * spinVal (σ y) :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [hσ'_F x hx, hσ'_F y hy]
    rw [hCF, hFC, hFF]; ring
  have hfield2 : (∑ x : V, (pinnedPrefixModel M C τ).h x * spinVal (σ x)) =
      (∑ x ∈ F, M.h x * spinVal (σ x)) +
      ∑ x ∈ F, ∑ y ∈ C, M.J x y * spinVal (σ x) * spinVal (σ' y) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hC0 : (∑ x ∈ C, (pinnedPrefixModel M C τ).h x * spinVal (σ x)) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [pinnedPrefixModel, hx]
    have hF : (∑ x ∈ F, (pinnedPrefixModel M C τ).h x * spinVal (σ x)) =
        (∑ x ∈ F, M.h x * spinVal (σ x)) +
        ∑ x ∈ F, ∑ y ∈ C, M.J x y * spinVal (σ x) * spinVal (σ' y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxC : x ∉ C := (Finset.mem_sdiff.mp hx).2
      simp only [pinnedPrefixModel, hxC, ↓reduceIte, add_mul, Finset.sum_mul]
      congr 1
      rw [← Finset.sum_attach C (fun y => M.J x y * spinVal (σ x) * spinVal (σ' y))]
      refine Finset.sum_congr rfl fun y _ => by rw [hσ'_C y.1 y.2]; ring
    rw [hC0, zero_add, hF]
  have hbond2 : (∑ x : V, ∑ y : V, (pinnedPrefixModel M C τ).J x y * spinVal (σ x) * spinVal (σ y)) =
      ∑ x ∈ F, ∑ y ∈ F, M.J x y * spinVal (σ x) * spinVal (σ y) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hC0 : (∑ x ∈ C, ∑ y ∈ C ∪ F, (pinnedPrefixModel M C τ).J x y * spinVal (σ x) * spinVal (σ y)) = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by simp [pinnedPrefixModel, hx]
    rw [hC0, zero_add]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxC : x ∉ C := (Finset.mem_sdiff.mp hx).2
    rw [Finset.sum_union hdisj]
    have hyC0 : (∑ y ∈ C, (pinnedPrefixModel M C τ).J x y * spinVal (σ x) * spinVal (σ y)) = 0 :=
      Finset.sum_eq_zero fun y hy => by simp [pinnedPrefixModel, hy]
    rw [hyC0, zero_add]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyC : y ∉ C := (Finset.mem_sdiff.mp hy).2
    simp [pinnedPrefixModel, hxC, hyC]
  have hCC_eq : (∑ x ∈ C, ∑ y ∈ C, M.J x y * spinVal (σ' x) * spinVal (σ' y)) =
      ∑ x ∈ C.attach, ∑ y ∈ C.attach, M.J x.1 y.1 * spinVal (τ x) * spinVal (τ y) := by
    rw [← Finset.sum_attach C]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_attach C]
    refine Finset.sum_congr rfl fun y _ => by rw [hσ'_C x.1 x.2, hσ'_C y.1 y.2]
  have hC_h_eq : (∑ x ∈ C, M.h x * spinVal (σ' x)) =
      ∑ x ∈ C.attach, M.h x.1 * spinVal (τ x) := by
    rw [← Finset.sum_attach C]
    refine Finset.sum_congr rfl fun x _ => by rw [hσ'_C x.1 x.2]
  rw [hfield1, hbond1, hfield2, hbond2, hCC_eq, hC_h_eq]
  ring

/-- Exact expectation equivalence for `pinnedPrefixModel M C τ`:
for ANY observable `f : SpinConfig V → ℝ` depending only on free sites `V \ C`,
`(pinnedPrefixModel M C τ).expect f = M.condExpect C τ f`! -/
theorem pinnedPrefixModel_expect_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (C : Finset V) (τ : SpinConfig C)
    (f : SpinConfig V → ℝ)
    (hf_free : ∀ σ₁ σ₂ : SpinConfig V, (∀ v, v ∉ C → σ₁ v = σ₂ v) → f σ₁ = f σ₂) :
    (pinnedPrefixModel M C τ).expect f = M.condExpect C τ f := by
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
  -- Bijection `SpinConfig V ≃ SpinConfig C × {σ' : SpinConfig V // σ' ∈ pinConfigs C τ}`
  let eqv : SpinConfig V ≃ SpinConfig C × {σ' : SpinConfig V // σ' ∈ pinConfigs C τ} :=
    { toFun := fun σ =>
        (fun v => σ v.1,
         ⟨overwriteOn C τ σ, by
           rw [pinConfigs, Finset.mem_filter]
           exact ⟨Finset.mem_univ _, fun v => by simp [overwriteOn, v.2]⟩⟩)
      invFun := fun ⟨τC, ⟨σ', _⟩⟩ v => if hv : v ∈ C then τC ⟨v, hv⟩ else σ' v
      left_inv := fun σ => by
        funext v; by_cases hv : v ∈ C <;> simp [overwriteOn, hv]
      right_inv := fun ⟨τC, ⟨σ', hσ'⟩⟩ => by
        ext v
        · simp [v.2]
        · by_cases hv : v ∈ C
          · have := (Finset.mem_filter.mp hσ').2 ⟨v, hv⟩
            simp [overwriteOn, hv, this]
          · simp [overwriteOn, hv] }
  have hsum_rel : ∀ g : SpinConfig V → ℝ,
      (∀ σ₁ σ₂, (∀ v, v ∉ C → σ₁ v = σ₂ v) → g σ₁ = g σ₂) →
      (∑ σ : SpinConfig V, (pinnedPrefixModel M C τ).weight σ * g σ) * Real.exp HC =
        (Fintype.card (SpinConfig C) : ℝ) * ∑ σ' ∈ pinConfigs C τ, M.weight σ' * g σ' := by
    intro g hg_free
    rw [Finset.sum_mul]
    have hstep : (∑ σ : SpinConfig V, (pinnedPrefixModel M C τ).weight σ * g σ * Real.exp HC) =
        ∑ σ : SpinConfig V, M.weight (overwriteOn C τ σ) * g (overwriteOn C τ σ) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hg_eq : g σ = g (overwriteOn C τ σ) := hg_free σ _ fun v hv => by simp [overwriteOn, hv]
      rw [hg_eq, hweight_rel σ]; ring
    rw [hstep]
    rw [Fintype.sum_equiv eqv
      (fun σ => M.weight (overwriteOn C τ σ) * g (overwriteOn C τ σ))
      (fun p => M.weight p.2.1 * g p.2.1) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    exact Finset.sum_coe_sort (pinConfigs C τ) (fun σ' => M.weight σ' * g σ')
  have hnum := hsum_rel f hf_free
  have hden := hsum_rel (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at hden
  have hexp_pos : 0 < Real.exp HC := Real.exp_pos HC
  have hcard_pos : (0 : ℝ) < (Fintype.card (SpinConfig C) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (SpinConfig C))
  have hZ1_pos : 0 < (pinnedPrefixModel M C τ).partFn :=
    Finset.sum_pos (fun σ _ => finiteIsing_weight_pos _ σ) Finset.univ_nonempty
  have hZ2_pos : 0 < ∑ σ' ∈ pinConfigs C τ, M.weight σ' := by
    refine Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) ?_
    refine ⟨overwriteOn C τ (fun _ => false), ?_⟩
    rw [pinConfigs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun v => by simp [overwriteOn, v.2]⟩
  unfold FiniteIsingModel.expect FiniteIsingModel.prob FiniteIsingModel.condExpect
  have hL : (∑ σ : SpinConfig V, (pinnedPrefixModel M C τ).weight σ / (pinnedPrefixModel M C τ).partFn * f σ) =
      (∑ σ : SpinConfig V, (pinnedPrefixModel M C τ).weight σ * f σ) / (pinnedPrefixModel M C τ).partFn := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hL]
  have hdiv_eq :
      ((∑ σ : SpinConfig V, (pinnedPrefixModel M C τ).weight σ * f σ) * Real.exp HC) /
        ((pinnedPrefixModel M C τ).partFn * Real.exp HC) =
      ((Fintype.card (SpinConfig C) : ℝ) * ∑ σ' ∈ pinConfigs C τ, M.weight σ' * f σ') /
        ((Fintype.card (SpinConfig C) : ℝ) * ∑ σ' ∈ pinConfigs C τ, M.weight σ') := by
    rw [hnum]
    unfold FiniteIsingModel.partFn
    rw [hden]
  rw [mul_div_mul_right _ _ hexp_pos.ne', mul_div_mul_left _ _ hcard_pos.ne'] at hdiv_eq
  exact hdiv_eq

/-- Exact event-probability equivalence for `pinnedPrefixModel M C τ` on any subset `S` disjoint
from `C`: `∑_{σ ∈ pinConfigs S τS} P_{M*}(σ) = P_M(σ_S = τS | σ_C = τ)`. -/
lemma pinnedPrefixModel_event_prob_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (C S : Finset V) (hCS : Disjoint C S)
    (τ : SpinConfig C) (τS : SpinConfig S) :
    (∑ σ ∈ pinConfigs S τS, (pinnedPrefixModel M C τ).prob σ) =
      (∑ σ ∈ pinConfigs (S ∪ C) (combineSpinConfig τS τ), M.prob σ) /
        (∑ σ ∈ pinConfigs C τ, M.prob σ) := by
  let indS : SpinConfig V → ℝ := fun σ => if ∀ v : S, σ v.1 = τS v then 1 else 0
  have hindS_free : ∀ σ₁ σ₂, (∀ v, v ∉ C → σ₁ v = σ₂ v) → indS σ₁ = indS σ₂ := by
    intro σ₁ σ₂ h
    dsimp [indS]
    have hiff : (∀ v : S, σ₁ v.1 = τS v) ↔ (∀ v : S, σ₂ v.1 = τS v) :=
      ⟨fun h1 v => by rw [← h v.1 (Finset.disjoint_right.mp hCS v.2)]; exact h1 v,
       fun h2 v => by rw [h v.1 (Finset.disjoint_right.mp hCS v.2)]; exact h2 v⟩
    by_cases h1 : ∀ v : S, σ₁ v.1 = τS v
    · have h2 : ∀ v : S, σ₂ v.1 = τS v := hiff.mp h1
      simp only [h1, h2]
    · have h2 : ¬ ∀ v : S, σ₂ v.1 = τS v := mt hiff.mpr h1
      simp only [h1, h2]
  have h1 := pinnedPrefixModel_expect_eq M C τ indS hindS_free
  have hL : (pinnedPrefixModel M C τ).expect indS =
      ∑ σ ∈ pinConfigs S τS, (pinnedPrefixModel M C τ).prob σ := by
    unfold FiniteIsingModel.expect pinConfigs
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => by dsimp [indS]; split_ifs <;> ring
  have hMpos : 0 < M.partFn := Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) Finset.univ_nonempty
  have hR : M.condExpect C τ indS =
      (∑ σ ∈ pinConfigs (S ∪ C) (combineSpinConfig τS τ), M.prob σ) /
        (∑ σ ∈ pinConfigs C τ, M.prob σ) := by
    unfold FiniteIsingModel.condExpect FiniteIsingModel.prob
    rw [← Finset.sum_div, ← Finset.sum_div, div_div_div_cancel_right₀ hMpos.ne']
    congr 1
    have hfilt : (∑ σ ∈ pinConfigs C τ, M.weight σ * indS σ) =
        ∑ σ ∈ (pinConfigs C τ).filter (fun σ => ∀ v : S, σ v.1 = τS v), M.weight σ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => by dsimp [indS]; split_ifs <;> ring
    rw [hfilt]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext σ
    simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hC, hS⟩ ⟨v, hv⟩
      dsimp [combineSpinConfig]
      by_cases hvS : v ∈ S
      · simp only [hvS, ↓reduceDIte]; exact hS ⟨v, hvS⟩
      · simp only [hvS, ↓reduceDIte]
        exact hC ⟨v, (Finset.mem_union.mp hv).resolve_left hvS⟩
    · intro hSC
      refine ⟨fun ⟨v, hvC⟩ => ?_, fun ⟨v, hvS⟩ => ?_⟩
      · have hvS : v ∉ S := Finset.disjoint_left.mp hCS hvC
        have := hSC ⟨v, Finset.mem_union_right S hvC⟩
        dsimp [combineSpinConfig] at this; simpa [hvS] using this
      · have := hSC ⟨v, Finset.mem_union_left C hvS⟩
        dsimp [combineSpinConfig] at this; simpa [hvS] using this
  rw [← hL, ← hR]; exact h1

/-! ### Part 5: Concrete Finite-Ising Prefix Factorization Discharging `#52 hfactor` (P641–710) -/

/-- Exact DLR conditional independence + tower covariance identity on any `FiniteIsingModel V`:
if `Int, L, B` are pairwise disjoint with `L` separating `Int` from `V \ (Int ∪ L)` in `M.J`,
`W` depends only on `Int`, `F` depends only on `B`, and `H σ = M.condExpect L (σ|_L) W`, then
`M.cov W F = M.cov H F`! -/
lemma finite_ising_dlr_cov_eq_layer_cov {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (Int L B : Finset V)
    (hIL : Disjoint Int L) (hIB : Disjoint Int B) (hLB : Disjoint L B)
    (hsep : ∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ L → M.J x y = 0)
    (W F : SpinConfig V → ℝ)
    (hW_loc : ∀ σ₁ σ₂, (∀ v ∈ Int, σ₁ v = σ₂ v) → W σ₁ = W σ₂)
    (hF_loc : ∀ σ₁ σ₂, (∀ v ∈ B, σ₁ v = σ₂ v) → F σ₁ = F σ₂) :
    let H : SpinConfig V → ℝ := fun σ => M.condExpect L (fun v => σ v.1) W
    M.cov W F = M.cov H F := by
  intro H
  have hMpos : 0 < M.partFn := Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) Finset.univ_nonempty
  have hEH : M.expect H = M.expect W := by
    unfold FiniteIsingModel.expect FiniteIsingModel.prob
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : SpinConfig V => (fun v : L => σ v.1)) (fun _ _ => Finset.mem_univ _)]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : SpinConfig V => (fun v : L => σ v.1)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hfilt : Finset.univ.filter (fun σ : SpinConfig V => (fun v : L => σ v.1) = τ) = pinConfigs L τ := by
      ext σ; simp only [Finset.mem_filter, pinConfigs, Finset.mem_univ, true_and]
      exact ⟨fun h v => congrFun h v, fun h => funext h⟩
    rw [hfilt]
    have hZpos : 0 < ∑ σ ∈ pinConfigs L τ, M.weight σ := by
      refine Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) ?_
      exact ⟨overwriteOn L τ (fun _ => false), by
        rw [pinConfigs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [overwriteOn, v.2]⟩⟩
    have hL1 : (∑ σ ∈ pinConfigs L τ, M.weight σ / M.partFn * H σ) =
        ((∑ σ ∈ pinConfigs L τ, M.weight σ) / M.partFn) * M.condExpect L τ W := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hτ : (fun v : L => σ v.1) = τ := funext fun v => (Finset.mem_filter.mp hσ).2 v
      dsimp [H]; rw [hτ]
    have hR1 : (∑ σ ∈ pinConfigs L τ, M.weight σ / M.partFn * W σ) =
        (∑ σ ∈ pinConfigs L τ, M.weight σ * W σ) / M.partFn := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hL1, hR1]
    unfold FiniteIsingModel.condExpect
    field_simp [hZpos.ne', hMpos.ne']
  have hEWF : M.expect (fun σ => W σ * F σ) = M.expect (fun σ => H σ * F σ) := by
    unfold FiniteIsingModel.expect FiniteIsingModel.prob
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : SpinConfig V => (fun v : (L ∪ B : Finset V) => σ v.1)) (fun _ _ => Finset.mem_univ _)]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : SpinConfig V => (fun v : (L ∪ B : Finset V) => σ v.1)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hfilt : Finset.univ.filter (fun σ : SpinConfig V => (fun v : (L ∪ B : Finset V) => σ v.1) = τ) =
        pinConfigs (L ∪ B) τ := by
      ext σ; simp only [Finset.mem_filter, pinConfigs, Finset.mem_univ, true_and]
      exact ⟨fun h v => congrFun h v, fun h => funext h⟩
    rw [hfilt]
    let σ0 := overwriteOn (L ∪ B) τ (fun _ => false)
    have hF_const : ∀ σ ∈ pinConfigs (L ∪ B) τ, F σ = F σ0 := fun σ hσ =>
      hF_loc σ σ0 fun v hv => by
        have hvLB : v ∈ L ∪ B := Finset.mem_union_right L hv
        have := (Finset.mem_filter.mp hσ).2 ⟨v, hvLB⟩
        simpa [σ0, overwriteOn, hvLB] using this
    let τL : SpinConfig L := fun v => τ ⟨v.1, Finset.mem_union_left B v.2⟩
    have hH_const : ∀ σ ∈ pinConfigs (L ∪ B) τ, H σ = M.condExpect L τL W := fun σ hσ => by
      dsimp [H]; congr 1; funext ⟨v, hvL⟩
      exact (Finset.mem_filter.mp hσ).2 ⟨v, Finset.mem_union_left B hvL⟩
    have hdlr := finite_ising_dlr_markov_property_proof M Int L B hIL hIB hLB hsep W hW_loc τ
    have hZpos : 0 < ∑ σ ∈ pinConfigs (L ∪ B) τ, M.weight σ := by
      refine Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) ?_
      exact ⟨σ0, by rw [pinConfigs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [σ0, overwriteOn, v.2]⟩⟩
    have hL1 : (∑ σ ∈ pinConfigs (L ∪ B) τ, M.weight σ / M.partFn * (W σ * F σ)) =
        (F σ0 / M.partFn) * ∑ σ ∈ pinConfigs (L ∪ B) τ, M.weight σ * W σ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ hσ => by rw [hF_const σ hσ]; ring
    have hR1 : (∑ σ ∈ pinConfigs (L ∪ B) τ, M.weight σ / M.partFn * (H σ * F σ)) =
        (F σ0 / M.partFn) * ((∑ σ ∈ pinConfigs (L ∪ B) τ, M.weight σ) * M.condExpect (L ∪ B) τ W) := by
      rw [hdlr, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ => by rw [hF_const σ hσ, hH_const σ hσ]; ring
    rw [hL1, hR1]
    unfold FiniteIsingModel.condExpect
    rw [mul_div_cancel₀ _ hZpos.ne']
  unfold FiniteIsingModel.cov
  rw [hEH, hEWF]

/-- Concrete finite-Ising DLR prefix factorization discharging `#52 hfactor` (Section 4.2, P641–710):
for ANY ferromagnetic `M : FiniteIsingModel V`, disjoint nonempty regions `A, B : Finset V` with
`A` partitioned into `p ≥ 1` pairwise-disjoint patches `A_pat : Fin p → Finset V`, letting `μ` be
the concrete joint marginal `FiniteJointDist (SpinConfig A) (SpinConfig B)` of `M` (whose
`OddsMonotone` is proved unconditionally from `finite_ising_fkg_and_odds_monotone_proof`):
if for each interior assignment `i : SpinConfig A` and each prefix `a : Fin p` (working in
`M_a = pinnedPrefixModel M C_a (i|_{C_a})`), there is a separating layer `L_a = ⨆_{b : Fin q} L_pat b`
disjoint from `C_a, A_pat a, B` separating an interior `Int_a ⊇ A_pat a` from `B` in `M_a.J` with:
1. bounded conditional ratio `M_a.condExpect L_a τ (1_{A_pat a = i_a} / P_{M_a}(A_pat a = i_a)) ≤ M_bd`, and
2. uniform layer-patch ratio control `|P_{M_a}(L_pat b ≡ u | B ≡ e) / P_{M_a}(L_pat b ≡ u) - 1| ≤ η`
 for both signs `u, e ∈ {true, false}`,
with `q * (2 * M_bd * η) ≤ 1 / 2`, then constructing the actual telescoping prefix factors
`u_0 = z_0, r_0 = z_1`, `u_a = 1, r_a = z_{a+1} / z_a` (`a ≥ 1`) and concrete additive increments
`Δ(a, b)` directly discharges `#52` (`sec4_additive_patch_revelation_4_2_proof`) and proves:
`∀ Af Df, Af.Nonempty → Df.Nonempty → |log(μ.jointProb Af Df / (μ.margA Af * μ.margB Df))| ≤ 16 p q (2 M_bd η)`! -/
theorem finite_ising_dlr_prefix_factorization_4_2_proof {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (A B : Finset V) (hAB : Disjoint A B)
    {p q : ℕ} (hp : 1 ≤ p)
    (A_pat : Fin p → Finset V)
    (hA_disj : ∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂))
    (hA_union : Finset.univ.biUnion A_pat = A)
    (M_bd η : ℝ) (hM_pos : 0 < M_bd) (hη0 : 0 ≤ η)
    (hqδ : (q : ℝ) * (2 * M_bd * η) ≤ 1 / 2)
    (hstep_dlr : ∀ (i : SpinConfig A) (a : Fin p),
      let C_a : Finset V := (Finset.univ.filter (fun k : Fin p => k.1 < a.1)).biUnion A_pat
      let τ_a : SpinConfig C_a := fun v => i ⟨v.1, by
        rw [← hA_union]
        have hv := v.2; simp only [C_a, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        obtain ⟨k, _, hvk⟩ := hv; exact ⟨k, hvk⟩⟩
      let M_a := pinnedPrefixModel M C_a τ_a
      let D_a := A_pat a
      let τD : SpinConfig D_a := fun v => i ⟨v.1, by
        rw [← hA_union]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, v.2⟩⟩
      ∃ (Int_a : Finset V) (L_pat : Fin q → Finset V),
        D_a ⊆ Int_a ∧
        (∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
        let L_a := Finset.univ.biUnion L_pat
        Disjoint Int_a L_a ∧ Disjoint Int_a B ∧ Disjoint L_a B ∧
        Disjoint C_a L_a ∧
        (∀ x ∈ Int_a, ∀ y : V, y ∉ Int_a ∪ L_a → M_a.J x y = 0) ∧
        (∀ τL : SpinConfig L_a,
          M_a.condExpect L_a τL
            (fun σ => (if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) /
              (∑ σ' ∈ pinConfigs D_a τD, M_a.prob σ')) ≤ M_bd) ∧
        (∀ (b : Fin q) (u e : Bool),
          |(M_a.jointMarginalProb (L_pat b) B (fun _ => u) (fun _ => e) /
            ((∑ σ ∈ pinConfigs B (fun _ => e), M_a.prob σ) *
             (∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.prob σ))) - 1| ≤ η)) :
    let μ : FiniteJointDist (SpinConfig A) (SpinConfig B) :=
      { p := fun i j => M.jointMarginalProb A B i j
        pos := (finite_ising_fkg_and_odds_monotone_proof M).2 A B hAB |>.1
        sum_eq_one := by
          have hMpos : 0 < M.partFn := Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) Finset.univ_nonempty
          have hcongr : ∀ ij : SpinConfig A × SpinConfig B,
              (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V =>
                (∀ v : A, σ v.1 = ij.1 v) ∧ (∀ v : B, σ v.1 = ij.2 v)), M.prob σ) =
              ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V =>
                ((fun v : A => σ v.1), (fun v : B => σ v.1)) = ij), M.prob σ := by
            intro ⟨i, j⟩
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
            exact ⟨fun ⟨h1, h2⟩ => ⟨funext h1, funext h2⟩,
                   fun ⟨h1, h2⟩ => ⟨fun v => congrFun h1 v, fun v => congrFun h2 v⟩⟩
          unfold FiniteIsingModel.jointMarginalProb
          rw [← Fintype.sum_prod_type']
          rw [Finset.sum_congr rfl fun ij _ => hcongr ij]
          rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun σ : SpinConfig V => ((fun v : A => σ v.1), (fun v : B => σ v.1)))
            (fun _ _ => Finset.mem_univ _)]
          unfold FiniteIsingModel.prob
          rw [← Finset.sum_div]
          exact div_self hMpos.ne' }
    ∀ (Af : Finset (SpinConfig A)) (Df : Finset (SpinConfig B)),
      Af.Nonempty → Df.Nonempty →
      |Real.log (μ.jointProb Af Df / (μ.margA Af * μ.margB Df))| ≤
        16 * (p : ℝ) * (q : ℝ) * (2 * M_bd * η) := by
  intro μ Af Df hAf hDf
  -- Unconditional `OddsMonotone` from `finite_ising_fkg_and_odds_monotone_proof`
  have hmono : μ.OddsMonotone := by
    intro i0 i1 hi j0 j1 hj
    have hcross := (finite_ising_fkg_and_odds_monotone_proof M).2 A B hAB |>.2 i0 i1 hi j0 j1 hj
    rw [div_le_div_iff₀ (μ.pos i0 j0) (μ.pos i0 j1)]
    exact hcross
  -- Invoke `#52` (`sec4_additive_patch_revelation_4_2_proof`) with `δ = 2 * M_bd * η`!
  refine sec4_additive_patch_revelation_4_2_proof μ
    (fun _ => false) (fun _ => false) (fun _ => true)
    (fun i v => Bool.false_le (i v)) (fun j v => Bool.false_le (j v)) (fun j v => Bool.le_true (j v))
    hmono p q (2 * M_bd * η) (by positivity) hqδ ?_ Af Df hAf hDf
  intro i
  -- Prove the exact prefix factorization for ANY extreme sign `e : Bool`
  have hsign_factor : ∀ e : Bool,
      ∃ (r u : Fin p → ℝ) (Δ : Fin p → Fin q → ℝ),
        (∀ a, 0 < r a) ∧ (∀ a, 0 < u a) ∧
        (∏ a : Fin p, r a) = μ.p i (fun _ => e) / μ.margA {i} ∧
        (∏ a : Fin p, u a) = μ.margB {fun _ => e} ∧
        (∀ a, r a / u a - 1 = ∑ b : Fin q, Δ a b) ∧
        (∀ a b, |Δ a b| ≤ 2 * M_bd * η) := by
    intro e
    -- Prefix sets `Pref k = ⋃_{m < k} A_pat m` and restrictions `τPref k : SpinConfig (Pref k)`
    let Pref : ℕ → Finset V := fun k => (Finset.univ.filter (fun m : Fin p => m.1 < k)).biUnion A_pat
    have hPref_subA : ∀ k, Pref k ⊆ A := fun k v hv => by
      rw [← hA_union]
      simp only [Pref, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨m, _, hvm⟩ := hv; exact ⟨m, hvm⟩
    have hPref0 : Pref 0 = ∅ := by ext v; simp [Pref]
    have hPrefp : Pref p = A := by
      rw [← hA_union]; ext v; simp [Pref]
    let τPref : ∀ k : ℕ, SpinConfig (Pref k) := fun k v => i ⟨v.1, hPref_subA k v.2⟩
    have hPref_disjB : ∀ k, Disjoint (Pref k) B := fun k => Disjoint.mono_left (hPref_subA k) hAB
    have hMpos : 0 < M.partFn := Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) Finset.univ_nonempty
    -- Positive conditional probabilities `z k = P_M(B ≡ e | Pref k = i|_{Pref k})`
    let z : ℕ → ℝ := fun k =>
      (∑ σ ∈ pinConfigs (B ∪ Pref k) (combineSpinConfig (fun _ => e) (τPref k)), M.prob σ) /
        (∑ σ ∈ pinConfigs (Pref k) (τPref k), M.prob σ)
    have hz_pos : ∀ k : ℕ, 0 < z k := fun k => by
      dsimp [z]; unfold FiniteIsingModel.prob
      rw [← Finset.sum_div, ← Finset.sum_div, div_div_div_cancel_right₀ hMpos.ne']
      refine div_pos ?_ ?_
      · refine Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) ?_
        exact ⟨overwriteOn (B ∪ Pref k) (combineSpinConfig (fun _ => e) (τPref k)) (fun _ => false), by
          rw [pinConfigs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [overwriteOn, v.2]⟩⟩
      · refine Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) ?_
        exact ⟨overwriteOn (Pref k) (τPref k) (fun _ => false), by
          rw [pinConfigs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [overwriteOn, v.2]⟩⟩
    -- Identify `z 0 = μ.margB {fun _ => e}` and `z p = μ.p i (fun _ => e) / μ.margA {i}`
    have hmargA_eq : μ.margA {i} = ∑ σ ∈ pinConfigs A i, M.prob σ := by
      unfold FiniteJointDist.margA FiniteJointDist.jointProb
      simp only [Finset.sum_singleton]
      change (∑ j : SpinConfig B, M.jointMarginalProb A B i j) = _
      unfold FiniteIsingModel.jointMarginalProb
      rw [← Finset.sum_fiberwise_of_maps_to (s := pinConfigs A i) (t := Finset.univ)
        (g := fun σ => (fun v : B => σ v.1)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hA', hB'⟩ => ⟨hA', funext hB'⟩,
             fun ⟨hA', hB'⟩ => ⟨hA', fun v => congrFun hB' v⟩⟩
    have hmargB_eq : μ.margB {fun _ => e} = ∑ σ ∈ pinConfigs B (fun _ => e), M.prob σ := by
      unfold FiniteJointDist.margB FiniteJointDist.jointProb
      simp only [Finset.sum_singleton]
      change (∑ i' : SpinConfig A, M.jointMarginalProb A B i' (fun _ => e)) = _
      unfold FiniteIsingModel.jointMarginalProb
      rw [← Finset.sum_fiberwise_of_maps_to (s := pinConfigs B (fun _ => e)) (t := Finset.univ)
        (g := fun σ => (fun v : A => σ v.1)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i' _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hA', hB'⟩ => ⟨hB', funext hA'⟩,
             fun ⟨hB', hA'⟩ => ⟨fun v => congrFun hA' v, hB'⟩⟩
    have hz0 : z 0 = μ.margB {fun _ => e} := by
      rw [hmargB_eq]; dsimp [z]
      have hden0 : (∑ σ ∈ pinConfigs (Pref 0) (τPref 0), M.prob σ) = 1 := by
        have huniv : pinConfigs (Pref 0) (τPref 0) = Finset.univ := by
          ext σ; simp [pinConfigs, hPref0]
        rw [huniv]; unfold FiniteIsingModel.prob
        rw [← Finset.sum_div]
        exact div_self hMpos.ne'
      have hnum0 : pinConfigs (B ∪ Pref 0) (combineSpinConfig (fun _ => e) (τPref 0)) =
          pinConfigs B (fun _ => e) := by
        ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h ⟨v, hvB⟩
          have := h ⟨v, Finset.mem_union_left (Pref 0) hvB⟩
          dsimp [combineSpinConfig] at this; simpa [hvB] using this
        · intro h ⟨v, hv⟩
          have hvB : v ∈ B := by rw [hPref0, Finset.union_empty] at hv; exact hv
          dsimp [combineSpinConfig]; simp only [hvB, ↓reduceDIte]; exact h ⟨v, hvB⟩
      rw [hden0, hnum0, div_one]
    have hzp : z p = μ.p i (fun _ => e) / μ.margA {i} := by
      rw [hmargA_eq]; dsimp [z]
      have hdenp : pinConfigs (Pref p) (τPref p) = pinConfigs A i := by
        ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h ⟨v, hvA⟩
          have hvP : v ∈ Pref p := hPrefp.symm ▸ hvA
          exact h ⟨v, hvP⟩
        · intro h ⟨v, hvP⟩
          exact h ⟨v, hPref_subA p hvP⟩
      have hnump : (∑ σ ∈ pinConfigs (B ∪ Pref p) (combineSpinConfig (fun _ => e) (τPref p)), M.prob σ) =
          μ.p i (fun _ => e) := by
        change _ = M.jointMarginalProb A B i (fun _ => e)
        unfold FiniteIsingModel.jointMarginalProb
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          refine ⟨fun ⟨v, hvA⟩ => ?_, fun ⟨v, hvB⟩ => ?_⟩
          · have hvB : v ∉ B := Finset.disjoint_left.mp hAB hvA
            have hvP : v ∈ Pref p := hPrefp.symm ▸ hvA
            have := h ⟨v, Finset.mem_union_right B hvP⟩
            dsimp [combineSpinConfig] at this; simpa [hvB] using this
          · have := h ⟨v, Finset.mem_union_left (Pref p) hvB⟩
            dsimp [combineSpinConfig] at this; simpa [hvB] using this
        · rintro ⟨hA', hB'⟩ ⟨v, hv⟩
          dsimp [combineSpinConfig]
          by_cases hvB : v ∈ B
          · simp only [hvB, ↓reduceDIte]; exact hB' ⟨v, hvB⟩
          · simp only [hvB, ↓reduceDIte]
            exact hA' ⟨v, hPref_subA p ((Finset.mem_union.mp hv).resolve_left hvB)⟩
      rw [hdenp, hnump]
    -- Stepwise additive decomposition of `z (a+1) / z a - 1 = ∑ b : Fin q, Δ a b` with `|Δ a b| ≤ 2 M_bd η`
    have hstep_delta : ∀ a : Fin p, ∃ Δa : Fin q → ℝ,
        z (a.1 + 1) / z a.1 - 1 = (∑ b : Fin q, Δa b) ∧ ∀ b : Fin q, |Δa b| ≤ 2 * M_bd * η := by
      intro a
      let C_a := Pref a.1
      let τ_a := τPref a.1
      let M_a := pinnedPrefixModel M C_a τ_a
      let D_a := A_pat a
      let τD : SpinConfig D_a := fun v => i ⟨v.1, by
        rw [← hA_union]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, v.2⟩⟩
      obtain ⟨Int_a, L_pat, hD_sub, hL_disj, hIntL, hIntB, hLB, hCL, hsep, hH_bd, hL_rat⟩ :=
        hstep_dlr i a
      let L_a := Finset.univ.biUnion L_pat
      have hCD : Disjoint C_a D_a := by
        rw [Finset.disjoint_biUnion_left]
        intro k hk
        have hlt : k.1 < a.1 := (Finset.mem_filter.mp hk).2
        exact hA_disj k a (fun h => by subst h; omega)
      have hDB : Disjoint D_a B := Disjoint.mono_left hD_sub hIntB
      have hCB : Disjoint C_a B := hPref_disjB a.1
      have hPref_succ : Pref (a.1 + 1) = D_a ∪ C_a := by
        ext v
        simp only [Pref, D_a, C_a, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_union]
        constructor
        · rintro ⟨m, hm, hvm⟩
          by_cases hma : m = a
          · left; exact hma ▸ hvm
          · right; refine ⟨m, ?_, hvm⟩
            have hne : m.1 ≠ a.1 := fun h => hma (Fin.ext h)
            omega
        · rintro (hv | ⟨m, hm, hvm⟩)
          · exact ⟨a, by omega, hv⟩
          · exact ⟨m, by omega, hvm⟩
      -- Express `z (a+1) / z a - 1` via `M_a.cov W F`
      let pD : ℝ := ∑ σ ∈ pinConfigs D_a τD, M_a.prob σ
      let pB : ℝ := ∑ σ ∈ pinConfigs B (fun _ => e), M_a.prob σ
      have hpD_pos : 0 < pD := by
        dsimp [pD]; unfold FiniteIsingModel.prob
        have hZa : 0 < M_a.partFn := Finset.sum_pos (fun σ _ => finiteIsing_weight_pos _ σ) Finset.univ_nonempty
        rw [← Finset.sum_div]
        exact div_pos (Finset.sum_pos (fun σ _ => finiteIsing_weight_pos _ σ)
          ⟨overwriteOn D_a τD (fun _ => false), by
            rw [pinConfigs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [overwriteOn, v.2]⟩⟩) hZa
      have hpB_pos : 0 < pB := by
        dsimp [pB]; unfold FiniteIsingModel.prob
        have hZa : 0 < M_a.partFn := Finset.sum_pos (fun σ _ => finiteIsing_weight_pos _ σ) Finset.univ_nonempty
        rw [← Finset.sum_div]
        exact div_pos (Finset.sum_pos (fun σ _ => finiteIsing_weight_pos _ σ)
          ⟨overwriteOn B (fun _ => e) (fun _ => false), by
            rw [pinConfigs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [overwriteOn, v.2]⟩⟩) hZa
      let sgn : ℝ := if e then 1 else -1
      have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; cases e <;> norm_num
      let W : SpinConfig V → ℝ := fun σ => (if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) / pD
      let F : SpinConfig V → ℝ := fun σ => sgn * ((if ∀ v : B, σ v.1 = e then (1 : ℝ) else 0) / pB)
      have hEW : M_a.expect W = 1 := by
        unfold FiniteIsingModel.expect
        have h1 : (∑ σ : SpinConfig V, M_a.prob σ * W σ) = (∑ σ ∈ pinConfigs D_a τD, M_a.prob σ) / pD := by
          rw [pinConfigs, Finset.sum_filter, Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => by dsimp [W]; split_ifs <;> ring
        rw [h1, div_self hpD_pos.ne']
      have hEF : M_a.expect F = sgn := by
        unfold FiniteIsingModel.expect
        have h1 : (∑ σ : SpinConfig V, M_a.prob σ * F σ) = sgn * ((∑ σ ∈ pinConfigs B (fun _ => e), M_a.prob σ) / pB) := by
          rw [pinConfigs, Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => by dsimp [F]; split_ifs <;> ring
        rw [h1, div_self hpB_pos.ne', mul_one]
      have hEabsF : M_a.expect (fun σ => |F σ|) = 1 := by
        unfold FiniteIsingModel.expect
        have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; cases e <;> norm_num
        have h1 : (∑ σ : SpinConfig V, M_a.prob σ * |F σ|) = (∑ σ ∈ pinConfigs B (fun _ => e), M_a.prob σ) / pB := by
          rw [pinConfigs, Finset.sum_filter, Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => ?_
          dsimp [F]
          rw [abs_mul, hsgn_abs, one_mul, abs_div, abs_of_pos hpB_pos]
          by_cases hB' : ∀ v : B, σ v.1 = e
          · have hL : (if ∀ v : B, σ v.1 = e then (1 : ℝ) else 0) = 1 :=
              ite_eq_left_iff.mpr fun h => absurd hB' h
            have hR : (if ∀ v : B, σ v.1 = e then M_a.prob σ else 0) = M_a.prob σ :=
              ite_eq_left_iff.mpr fun h => absurd hB' h
            rw [hL, hR, abs_one]; ring
          · have hL : (if ∀ v : B, σ v.1 = e then (1 : ℝ) else 0) = 0 :=
              ite_eq_right_iff.mpr fun h => absurd h hB'
            have hR : (if ∀ v : B, σ v.1 = e then M_a.prob σ else 0) = 0 :=
              ite_eq_right_iff.mpr fun h => absurd h hB'
            rw [hL, hR, abs_zero, zero_div, mul_zero]
        rw [h1, div_self hpB_pos.ne']
      have hF_mono : Monotone F := by
        intro σ₁ σ₂ hle
        dsimp [F, sgn]
        cases e
        · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_le_neg_iff]
          by_cases h2 : ∀ v : B, σ₂ v.1 = false
          · have h1 : ∀ v : B, σ₁ v.1 = false := fun v => by
              have hv := hle v.1
              rw [h2 v] at hv
              cases h : σ₁ v.1
              · rfl
              · rw [h] at hv; exact absurd hv (by decide : ¬ (true ≤ false))
            rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
          · rw [ite_eq_right_iff.mpr fun h => absurd h h2, zero_div]
            by_cases h1 : ∀ v : B, σ₁ v.1 = false
            · rw [ite_eq_left_iff.mpr fun h => absurd h1 h]; exact div_nonneg (by norm_num) hpB_pos.le
            · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_div]
        · simp only [↓reduceIte, one_mul]
          by_cases h1 : ∀ v : B, σ₁ v.1 = true
          · have h2 : ∀ v : B, σ₂ v.1 = true := fun v => by
              have hv := hle v.1; rw [h1 v] at hv; exact Bool.eq_true_of_true_le hv
            rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
          · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_div]
            by_cases h2 : ∀ v : B, σ₂ v.1 = true
            · rw [ite_eq_left_iff.mpr fun h => absurd h2 h]; exact div_nonneg (by norm_num) hpB_pos.le
            · rw [ite_eq_right_iff.mpr fun h => absurd h h2, zero_div]
      have hF_loc : ∀ σ₁ σ₂, (∀ v ∈ B, σ₁ v = σ₂ v) → F σ₁ = F σ₂ := by
        intro σ₁ σ₂ h
        dsimp [F]
        have hiff : (∀ v : B, σ₁ v.1 = e) ↔ (∀ v : B, σ₂ v.1 = e) :=
          ⟨fun h1 v => by rw [← h v.1 v.2]; exact h1 v, fun h2 v => by rw [h v.1 v.2]; exact h2 v⟩
        by_cases h1 : ∀ v : B, σ₁ v.1 = e
        · have h2 := hiff.mp h1; simp only [h1, h2]
        · have h2 := mt hiff.mpr h1; simp only [h1, h2]
      have hW_loc : ∀ σ₁ σ₂, (∀ v ∈ Int_a, σ₁ v = σ₂ v) → W σ₁ = W σ₂ := by
        intro σ₁ σ₂ h
        dsimp [W]
        have hiff : (∀ v : D_a, σ₁ v.1 = τD v) ↔ (∀ v : D_a, σ₂ v.1 = τD v) :=
          ⟨fun h1 v => by rw [← h v.1 (hD_sub v.2)]; exact h1 v,
           fun h2 v => by rw [h v.1 (hD_sub v.2)]; exact h2 v⟩
        by_cases h1 : ∀ v : D_a, σ₁ v.1 = τD v
        · have h2 := hiff.mp h1; simp only [h1, h2]
        · have h2 := mt hiff.mpr h1; simp only [h1, h2]
      -- Identify `z (a+1) / z a = sgn * M_a.expect (fun σ => W σ * F σ)`
      have hza_eq : z a.1 = pB := by
        dsimp [z, pB]
        exact (pinnedPrefixModel_event_prob_eq M C_a B hCB τ_a (fun _ => e)).symm
      have hz_succ_div : z (a.1 + 1) / z a.1 = sgn * M_a.expect (fun σ => W σ * F σ) := by
        have hEWF_eq : sgn * M_a.expect (fun σ => W σ * F σ) =
            (∑ σ ∈ pinConfigs (B ∪ D_a) (combineSpinConfig (fun _ => e) τD), M_a.prob σ) / (pD * pB) := by
          unfold FiniteIsingModel.expect
          rw [Finset.mul_sum, Finset.sum_div]
          have hrew : (∑ σ : SpinConfig V, sgn * (M_a.prob σ * (W σ * F σ))) =
              ∑ σ : SpinConfig V,
                if (∀ v : B, σ v.1 = e) ∧ (∀ v : D_a, σ v.1 = τD v) then M_a.prob σ / (pD * pB) else 0 := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            by_cases hB' : ∀ v : B, σ v.1 = e
            · by_cases hD' : ∀ v : D_a, σ v.1 = τD v
              · have hW1 : W σ = 1 / pD := by
                  dsimp [W]; rw [ite_eq_left_iff.mpr fun h => absurd hD' h]
                have hF1 : F σ = sgn * (1 / pB) := by
                  dsimp [F]; rw [ite_eq_left_iff.mpr fun h => absurd hB' h]
                have hBD' : (∀ v : B, σ v.1 = e) ∧ (∀ v : D_a, σ v.1 = τD v) := ⟨hB', hD'⟩
                rw [hW1, hF1, ite_eq_left_iff.mpr fun h => absurd hBD' h]
                calc sgn * (M_a.prob σ * (1 / pD * (sgn * (1 / pB))))
                    = (sgn * sgn) * (M_a.prob σ / (pD * pB)) := by ring
                  _ = M_a.prob σ / (pD * pB) := by rw [hsgn_sq, one_mul]
              · have hW0 : W σ = 0 := by
                  dsimp [W]; rw [ite_eq_right_iff.mpr fun h => absurd h hD', zero_div]
                have hBD' : ¬ ((∀ v : B, σ v.1 = e) ∧ (∀ v : D_a, σ v.1 = τD v)) := fun h => hD' h.2
                rw [hW0, zero_mul, mul_zero, mul_zero, ite_eq_right_iff.mpr fun h => absurd h hBD']
            · have hF0 : F σ = 0 := by
                dsimp [F]; rw [ite_eq_right_iff.mpr fun h => absurd h hB', zero_div, mul_zero]
              have hBD' : ¬ ((∀ v : B, σ v.1 = e) ∧ (∀ v : D_a, σ v.1 = τD v)) := fun h => hB' h.1
              rw [hF0, mul_zero, mul_zero, mul_zero, ite_eq_right_iff.mpr fun h => absurd h hBD']
          rw [hrew, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hB', hD'⟩ ⟨v, hv⟩
            dsimp [combineSpinConfig]
            by_cases hvB : v ∈ B
            · simp only [hvB, ↓reduceDIte]; exact hB' ⟨v, hvB⟩
            · simp only [hvB, ↓reduceDIte]; exact hD' ⟨v, (Finset.mem_union.mp hv).resolve_left hvB⟩
          · intro hBD
            refine ⟨fun ⟨v, hvB⟩ => ?_, fun ⟨v, hvD⟩ => ?_⟩
            · have := hBD ⟨v, Finset.mem_union_left D_a hvB⟩
              dsimp [combineSpinConfig] at this; simpa [hvB] using this
            · have hvB : v ∉ B := Finset.disjoint_left.mp hDB hvD
              have := hBD ⟨v, Finset.mem_union_right B hvD⟩
              dsimp [combineSpinConfig] at this; simpa [hvB] using this
        rw [hEWF_eq, hza_eq]
        -- Use `pinnedPrefixModel_event_prob_eq` for `D_a` and `B ∪ D_a`
        have hC_BD : Disjoint C_a (B ∪ D_a) := Finset.disjoint_union_right.mpr ⟨hCB, hCD⟩
        have hpBD_eq := pinnedPrefixModel_event_prob_eq M C_a (B ∪ D_a) hC_BD τ_a (combineSpinConfig (fun _ => e) τD)
        have hpD_eq := pinnedPrefixModel_event_prob_eq M C_a D_a hCD τ_a τD
        rw [hpBD_eq, show pD = _ from hpD_eq]
        have hPC_pos : 0 < ∑ σ ∈ pinConfigs C_a τ_a, M.prob σ := by
          unfold FiniteIsingModel.prob; rw [← Finset.sum_div]
          exact div_pos (Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ)
            ⟨overwriteOn C_a τ_a (fun _ => false), by
              rw [pinConfigs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [overwriteOn, v.2]⟩⟩) hMpos
        have hset_DC : pinConfigs (D_a ∪ C_a) (combineSpinConfig τD τ_a) = pinConfigs (Pref (a.1 + 1)) (τPref (a.1 + 1)) := by
          ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h ⟨v, hv⟩
            have hvDC : v ∈ D_a ∪ C_a := hPref_succ ▸ hv
            have := h ⟨v, hvDC⟩
            dsimp [combineSpinConfig, τD, τ_a, τPref] at this ⊢
            by_cases hvD : v ∈ D_a
            · simp only [hvD, ↓reduceDIte] at this; exact this
            · simp only [hvD, ↓reduceDIte] at this; exact this
          · intro h ⟨v, hv⟩
            have hvP : v ∈ Pref (a.1 + 1) := hPref_succ.symm ▸ hv
            have := h ⟨v, hvP⟩
            dsimp [combineSpinConfig, τD, τ_a, τPref] at this ⊢
            by_cases hvD : v ∈ D_a
            · simp only [hvD, ↓reduceDIte]; exact this
            · simp only [hvD, ↓reduceDIte]; exact this
        have hset_BDC : pinConfigs ((B ∪ D_a) ∪ C_a) (combineSpinConfig (combineSpinConfig (fun _ => e) τD) τ_a) =
            pinConfigs (B ∪ Pref (a.1 + 1)) (combineSpinConfig (fun _ => e) (τPref (a.1 + 1))) := by
          ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h ⟨v, hv⟩
            have hv' : v ∈ (B ∪ D_a) ∪ C_a := by
              rw [hPref_succ, ← Finset.union_assoc] at hv; exact hv
            have := h ⟨v, hv'⟩
            dsimp [combineSpinConfig, τD, τ_a, τPref] at this ⊢
            by_cases hvB : v ∈ B
            · have hvBD : v ∈ B ∪ D_a := Finset.mem_union_left D_a hvB
              simp only [hvB, hvBD, ↓reduceDIte] at this ⊢; exact this
            · by_cases hvD : v ∈ D_a
              · have hvBD : v ∈ B ∪ D_a := Finset.mem_union_right B hvD
                simp only [hvB, hvBD, ↓reduceDIte] at this ⊢; exact this
              · have hvBD : v ∉ B ∪ D_a := by simp [hvB, hvD]
                simp only [hvB, hvBD, ↓reduceDIte] at this ⊢; exact this
          · intro h ⟨v, hv⟩
            have hv' : v ∈ B ∪ Pref (a.1 + 1) := by
              rw [hPref_succ, ← Finset.union_assoc]; exact hv
            have := h ⟨v, hv'⟩
            dsimp [combineSpinConfig, τD, τ_a, τPref] at this ⊢
            by_cases hvB : v ∈ B
            · have hvBD : v ∈ B ∪ D_a := Finset.mem_union_left D_a hvB
              simp only [hvB, hvBD, ↓reduceDIte] at this ⊢; exact this
            · by_cases hvD : v ∈ D_a
              · have hvBD : v ∈ B ∪ D_a := Finset.mem_union_right B hvD
                simp only [hvB, hvBD, ↓reduceDIte] at this ⊢; exact this
              · have hvBD : v ∉ B ∪ D_a := by simp [hvB, hvD]
                simp only [hvB, hvBD, ↓reduceDIte] at this ⊢; exact this
        rw [hset_DC, hset_BDC]
        dsimp [z]
        have hPD_M : (∑ σ ∈ pinConfigs (Pref (a.1 + 1)) (τPref (a.1 + 1)), M.prob σ) ≠ 0 := by
          refine ne_of_gt ?_
          unfold FiniteIsingModel.prob; rw [← Finset.sum_div]
          exact div_pos (Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ)
            ⟨overwriteOn (Pref (a.1 + 1)) (τPref (a.1 + 1)) (fun _ => false), by
              rw [pinConfigs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [overwriteOn, v.2]⟩⟩) hMpos
        field_simp [hPC_pos.ne', hPD_M, hpB_pos.ne']
      -- Hence `z (a+1) / z a - 1 = sgn * M_a.cov W F = sgn * M_a.cov H F`!
      let H : SpinConfig V → ℝ := fun σ => M_a.condExpect L_a (fun v => σ v.1) W
      have hcov_id : z (a.1 + 1) / z a.1 - 1 = sgn * M_a.cov H F := by
        rw [← finite_ising_dlr_cov_eq_layer_cov M_a Int_a L_a B hIntL hIntB hLB hsep W F hW_loc hF_loc]
        unfold FiniteIsingModel.cov
        rw [hEW, hEF, one_mul, mul_sub, hsgn_sq, hz_succ_div]
      -- Now telescope `M_a.cov H F` over the `q` layer patches `L_pat b`!
      have hH_loc : ∀ σ₁ σ₂, (∀ v ∈ L_a, σ₁ v = σ₂ v) → H σ₁ = H σ₂ := fun σ₁ σ₂ h => by
        dsimp [H]; congr 1; funext ⟨v, hv⟩; exact h v hv
      have hH_nn : ∀ σ, 0 ≤ H σ := fun σ => by
        dsimp [H]; unfold FiniteIsingModel.condExpect
        refine div_nonneg (Finset.sum_nonneg fun σ' _ => mul_nonneg (finiteIsing_weight_pos _ _).le ?_)
          (Finset.sum_nonneg fun σ' _ => (finiteIsing_weight_pos _ _).le)
        dsimp [W]; split_ifs
        · exact div_nonneg (by norm_num) hpD_pos.le
        · exact div_nonneg le_rfl hpD_pos.le
      have hH_le : ∀ σ, |H σ| ≤ M_bd := fun σ => by
        rw [abs_of_nonneg (hH_nn σ)]
        exact hH_bd (fun v => σ v.1)
      let LPref : ℕ → Finset V := fun m => (Finset.univ.filter (fun b : Fin q => b.1 < m)).biUnion L_pat
      have hLPref0 : LPref 0 = ∅ := by ext v; simp [LPref]
      have hLPrefq : LPref q = L_a := by ext v; simp [LPref, L_a]
      have hLPref_succ : ∀ b : Fin q, LPref (b.1 + 1) = L_pat b ∪ LPref b.1 := by
        intro b; ext v
        simp only [LPref, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨m, hm, hvm⟩
          by_cases hmb : m = b
          · left; exact hmb ▸ hvm
          · right; exact ⟨m, by have : m.1 ≠ b.1 := fun h => hmb (Fin.ext h); omega, hvm⟩
        · rintro (hv | ⟨m, hm, hvm⟩)
          · exact ⟨b, by omega, hv⟩
          · exact ⟨m, by omega, hvm⟩
      have hLPref_disj : ∀ b : Fin q, Disjoint (L_pat b) (LPref b.1) := by
        intro b; rw [Finset.disjoint_biUnion_right]
        intro m hm; have hlt : m.1 < b.1 := (Finset.mem_filter.mp hm).2
        exact hL_disj b m (fun h => by subst h; omega)
      let Fm : ℕ → SpinConfig V → ℝ := fun m σ => M_a.condExpect (LPref m) (fun v => σ v.1) F
      let Δa : Fin q → ℝ := fun b => sgn * M_a.expect (fun σ => H σ * (Fm (b.1 + 1) σ - Fm b.1 σ))
      refine ⟨Δa, ?_, ?_⟩
      · -- Exact telescoping sum: `z (a+1) / z a - 1 = ∑ b : Fin q, Δa b`
        rw [hcov_id]
        have htel_sum : (∑ b : Fin q, Δa b) = sgn * M_a.expect (fun σ => H σ * (Fm q σ - Fm 0 σ)) := by
          dsimp [Δa]; rw [← Finset.mul_sum]; congr 1
          unfold FiniteIsingModel.expect
          rw [← Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          congr 1; congr 1
          rw [Fin.sum_univ_eq_sum_range (fun m => Fm (m + 1) σ - Fm m σ) q]
          exact Finset.sum_range_sub (fun m => Fm m σ) q
        rw [htel_sum]; congr 1
        have hFm0 : ∀ σ, Fm 0 σ = M_a.expect F := fun σ => by
          dsimp [Fm]
          have hcast : ∀ (S : Finset V) (hS : S = ∅) (τ : SpinConfig S),
              M_a.condExpect S τ F = M_a.expect F := fun S hS τ => by
            subst hS
            have huniv : pinConfigs (∅ : Finset V) τ = Finset.univ := by ext s; simp [pinConfigs]
            unfold FiniteIsingModel.condExpect FiniteIsingModel.expect FiniteIsingModel.prob
              FiniteIsingModel.partFn
            rw [huniv, Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => by ring
          exact hcast (LPref 0) hLPref0 _
        -- Tower property on `L_a = LPref q`: `M_a.expect (H * F) = M_a.expect (H * Fm q)`
        have hEHF_eq : M_a.expect (fun σ => H σ * F σ) = M_a.expect (fun σ => H σ * Fm q σ) := by
          have hZa : 0 < M_a.partFn := Finset.sum_pos (fun σ _ => finiteIsing_weight_pos _ σ) Finset.univ_nonempty
          unfold FiniteIsingModel.expect FiniteIsingModel.prob
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun σ : SpinConfig V => (fun v : LPref q => σ v.1)) (fun _ _ => Finset.mem_univ _)]
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun σ : SpinConfig V => (fun v : LPref q => σ v.1)) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun τ _ => ?_
          have hfilt : Finset.univ.filter (fun σ : SpinConfig V => (fun v : LPref q => σ v.1) = τ) =
              pinConfigs (LPref q) τ := by
            ext σ; simp only [Finset.mem_filter, pinConfigs, Finset.mem_univ, true_and]
            exact ⟨fun h v => congrFun h v, fun h => funext h⟩
          rw [hfilt]
          let σ0 := overwriteOn (LPref q) τ (fun _ => false)
          have hH_const : ∀ σ ∈ pinConfigs (LPref q) τ, H σ = H σ0 := fun σ hσ =>
            hH_loc σ σ0 fun v hv => by
              have hv' : v ∈ LPref q := hLPrefq.symm ▸ hv
              have := (Finset.mem_filter.mp hσ).2 ⟨v, hv'⟩
              simpa [σ0, overwriteOn, hv'] using this
          have hZpos : 0 < ∑ σ ∈ pinConfigs (LPref q) τ, M_a.weight σ :=
            Finset.sum_pos (fun σ _ => finiteIsing_weight_pos _ σ)
              ⟨σ0, by rw [pinConfigs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [σ0, overwriteOn, v.2]⟩⟩
          have hL1 : (∑ σ ∈ pinConfigs (LPref q) τ, M_a.weight σ / M_a.partFn * (H σ * F σ)) =
              (H σ0 / M_a.partFn) * ∑ σ ∈ pinConfigs (LPref q) τ, M_a.weight σ * F σ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ hσ => by rw [hH_const σ hσ]; ring
          have hR1 : (∑ σ ∈ pinConfigs (LPref q) τ, M_a.weight σ / M_a.partFn * (H σ * Fm q σ)) =
              (H σ0 / M_a.partFn) * ((∑ σ ∈ pinConfigs (LPref q) τ, M_a.weight σ) * M_a.condExpect (LPref q) τ F) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ hσ => ?_
            have hτ : (fun v : LPref q => σ v.1) = τ := funext fun v => (Finset.mem_filter.mp hσ).2 v
            dsimp [Fm]; rw [hH_const σ hσ, hτ]; ring
          rw [hL1, hR1]; unfold FiniteIsingModel.condExpect; rw [mul_div_cancel₀ _ hZpos.ne']
        unfold FiniteIsingModel.cov
        rw [hEHF_eq]
        change (∑ σ, M_a.prob σ * (H σ * Fm q σ)) - (∑ σ, M_a.prob σ * H σ) * M_a.expect F =
          ∑ σ, M_a.prob σ * (H σ * (Fm q σ - Fm 0 σ))
        simp_rw [hFm0, mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun σ _ => by ring
      · -- Stepwise bound `|Δa b| ≤ 2 * M_bd * η` using our proved `finite_ising_patch_martingale_cov_le_sum_pinOsc` helper + Bayes!
        intro b
        have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; cases e <;> norm_num
        dsimp [Δa]
        rw [abs_mul, hsgn_abs, one_mul]
        -- Bound `|M_a.expect (H * (Fm (b+1) - Fm b))| ≤ M_bd * M_a.pinOsc F (L_pat b)`
        have hstep_pin : |M_a.expect (fun σ => H σ * (Fm (b.1 + 1) σ - Fm b.1 σ))| ≤
            M_bd * M_a.pinOsc F (L_pat b) := by
          -- Directly use the 1-patch case of `finite_ising_patch_martingale_cov_le_sum_pinOsc`? Even cleaner:
          -- bound `|H σ * (Fm (b+1) σ - Fm b σ)| ≤ M_bd * M_a.condPinOsc F (L_pat b) (LPref b) (σ|_{LPref b})`
          -- and average with `finite_ising_pin_inequality_proof`!
          have hpt : ∀ σ : SpinConfig V,
              |Fm (b.1 + 1) σ - Fm b.1 σ| ≤ M_a.condPinOsc F (L_pat b) (LPref b.1) (fun v => σ v.1) := by
            intro σ
            have hFsucc : Fm (b.1 + 1) σ = M_a.condExpect (L_pat b ∪ LPref b.1) (fun v => σ v.1) F := by
              dsimp [Fm]
              have hrew : ∀ (S₁ S₂ : Finset V) (hEq : S₁ = S₂),
                  M_a.condExpect S₁ (fun v => σ v.1) F = M_a.condExpect S₂ (fun v => σ v.1) F := by
                intro S₁ S₂ hEq; subst hEq; rfl
              exact hrew _ _ (hLPref_succ b)
            rw [hFsucc]
            -- Reuse the exact convexity/monotonicity step on `(L_pat b, LPref b.1)`
            let τS : SpinConfig (LPref b.1) := fun v => σ v.1
            let extPin : Bool → SpinConfig (L_pat b ∪ LPref b.1 : Finset V) := fun e' v =>
              if hv : v.1 ∈ LPref b.1 then τS ⟨v.1, hv⟩ else e'
            let lo := M_a.condExpect (L_pat b ∪ LPref b.1) (extPin false) F
            let hi := M_a.condExpect (L_pat b ∪ LPref b.1) (extPin true) F
            have hbound_tau : ∀ τB : SpinConfig (L_pat b),
                lo ≤ M_a.condExpect (L_pat b ∪ LPref b.1) (combineSpinConfig τB τS) F ∧
                M_a.condExpect (L_pat b ∪ LPref b.1) (combineSpinConfig τB τS) F ≤ hi := by
              intro τB
              constructor
              · refine condExpect_monotone_in_pin M_a F hF_mono _ _ _ fun v => ?_
                dsimp [extPin, combineSpinConfig]
                by_cases hvS : v.1 ∈ LPref b.1
                · have hvB : v.1 ∉ L_pat b := Finset.disjoint_right.mp (hLPref_disj b) hvS
                  simp [hvS, hvB]
                · have hvB : v.1 ∈ L_pat b := (Finset.mem_union.mp v.2).resolve_right hvS
                  simp [hvS, hvB]
              · refine condExpect_monotone_in_pin M_a F hF_mono _ _ _ fun v => ?_
                dsimp [extPin, combineSpinConfig]
                by_cases hvS : v.1 ∈ LPref b.1
                · have hvB : v.1 ∉ L_pat b := Finset.disjoint_right.mp (hLPref_disj b) hvS
                  simp [hvS, hvB]
                · have hvB : v.1 ∈ L_pat b := (Finset.mem_union.mp v.2).resolve_right hvS
                  simp [hvS, hvB]
            have hcur_eq : (fun v : (L_pat b ∪ LPref b.1 : Finset V) => σ v.1) =
                combineSpinConfig (fun v : L_pat b => σ v.1) τS := by
              funext ⟨v, hv⟩; dsimp [combineSpinConfig, τS]; by_cases hvB : v ∈ L_pat b <;> simp [hvB]
            have hcur := hbound_tau (fun v => σ v.1)
            rw [← hcur_eq] at hcur
            have hsplit : ∀ g : SpinConfig V → ℝ,
                (∑ σ' ∈ pinConfigs (LPref b.1) τS, g σ') =
                  ∑ τB : SpinConfig (L_pat b),
                    ∑ σ' ∈ pinConfigs (L_pat b ∪ LPref b.1) (combineSpinConfig τB τS), g σ' := by
              intro g
              rw [← Finset.sum_fiberwise_of_maps_to (s := pinConfigs (LPref b.1) τS) (t := Finset.univ)
                (g := fun σ' => (fun v : L_pat b => σ' v.1)) (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun τB _ => Finset.sum_congr ?_ fun _ _ => rfl
              ext σ'; simp only [Finset.mem_filter, pinConfigs, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hS, hB⟩ ⟨v, hv⟩
                dsimp [combineSpinConfig]
                by_cases hvB : v ∈ L_pat b
                · simp only [hvB, ↓reduceDIte]; exact congrFun hB ⟨v, hvB⟩
                · simp only [hvB, ↓reduceDIte]; exact hS ⟨v, (Finset.mem_union.mp hv).resolve_left hvB⟩
              · intro hBS_eq
                refine ⟨fun ⟨v, hvS⟩ => ?_, funext fun ⟨v, hvB⟩ => ?_⟩
                · have hvB : v ∉ L_pat b := Finset.disjoint_right.mp (hLPref_disj b) hvS
                  have := hBS_eq ⟨v, Finset.mem_union_right (L_pat b) hvS⟩
                  dsimp [combineSpinConfig] at this; simpa [hvB] using this
                · have := hBS_eq ⟨v, Finset.mem_union_left (LPref b.1) hvB⟩
                  dsimp [combineSpinConfig] at this; simpa [hvB] using this
            have hZpos : 0 < ∑ σ' ∈ pinConfigs (LPref b.1) τS, M_a.weight σ' :=
              Finset.sum_pos (fun σ' _ => finiteIsing_weight_pos _ σ')
                ⟨overwriteOn (LPref b.1) τS (fun _ => false), by
                  rw [pinConfigs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [overwriteOn, v.2]⟩⟩
            have havg_lo : lo ≤ M_a.condExpect (LPref b.1) τS F := by
              unfold FiniteIsingModel.condExpect
              rw [le_div_iff₀ hZpos, hsplit (fun σ' => M_a.weight σ' * F σ'), hsplit M_a.weight, Finset.mul_sum]
              refine Finset.sum_le_sum fun τB _ => ?_
              have hZsub : 0 < ∑ σ' ∈ pinConfigs (L_pat b ∪ LPref b.1) (combineSpinConfig τB τS), M_a.weight σ' :=
                Finset.sum_pos (fun σ' _ => finiteIsing_weight_pos _ σ')
                  ⟨overwriteOn _ (combineSpinConfig τB τS) (fun _ => false), by
                    rw [pinConfigs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [overwriteOn, v.2]⟩⟩
              have h1 := (hbound_tau τB).1; unfold FiniteIsingModel.condExpect at h1
              exact (le_div_iff₀ hZsub).mp h1
            have havg_hi : M_a.condExpect (LPref b.1) τS F ≤ hi := by
              unfold FiniteIsingModel.condExpect
              rw [div_le_iff₀ hZpos, hsplit (fun σ' => M_a.weight σ' * F σ'), hsplit M_a.weight, Finset.mul_sum]
              refine Finset.sum_le_sum fun τB _ => ?_
              have hZsub : 0 < ∑ σ' ∈ pinConfigs (L_pat b ∪ LPref b.1) (combineSpinConfig τB τS), M_a.weight σ' :=
                Finset.sum_pos (fun σ' _ => finiteIsing_weight_pos _ σ')
                  ⟨overwriteOn _ (combineSpinConfig τB τS) (fun _ => false), by
                    rw [pinConfigs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [overwriteOn, v.2]⟩⟩
              have h1 := (hbound_tau τB).2; unfold FiniteIsingModel.condExpect at h1
              exact (div_le_iff₀ hZsub).mp h1
            change |M_a.condExpect (L_pat b ∪ LPref b.1) (fun v => σ v.1) F - M_a.condExpect (LPref b.1) τS F| ≤ hi - lo
            rw [abs_le]; constructor <;> linarith [hcur.1, hcur.2, havg_lo, havg_hi]
          have havg : M_a.expect (fun σ => M_a.condPinOsc F (L_pat b) (LPref b.1) (fun v => σ v.1)) =
              ∑ τ : SpinConfig (LPref b.1),
                (∑ σ ∈ pinConfigs (LPref b.1) τ, M_a.prob σ) * M_a.condPinOsc F (L_pat b) (LPref b.1) τ := by
            unfold FiniteIsingModel.expect
            rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := fun σ : SpinConfig V => (fun v : LPref b.1 => σ v.1)) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun τ _ => ?_
            have hfilt : Finset.univ.filter (fun σ : SpinConfig V => (fun v : LPref b.1 => σ v.1) = τ) =
                pinConfigs (LPref b.1) τ := by
              ext σ; simp only [Finset.mem_filter, pinConfigs, Finset.mem_univ, true_and]
              exact ⟨fun h v => congrFun h v, fun h => funext h⟩
            rw [hfilt, Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ hσ => ?_
            have hτ : (fun v : LPref b.1 => σ v.1) = τ := funext fun v => (Finset.mem_filter.mp hσ).2 v
            dsimp only; rw [hτ]
          calc |M_a.expect (fun σ => H σ * (Fm (b.1 + 1) σ - Fm b.1 σ))|
              ≤ ∑ σ : SpinConfig V, |M_a.prob σ * (H σ * (Fm (b.1 + 1) σ - Fm b.1 σ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ σ : SpinConfig V, M_a.prob σ * (M_bd * M_a.condPinOsc F (L_pat b) (LPref b.1) (fun v => σ v.1)) := by
                refine Finset.sum_le_sum fun σ _ => ?_
                rw [abs_mul, abs_mul, abs_of_pos (finiteIsing_prob_pos M_a σ)]
                refine mul_le_mul_of_nonneg_left ?_ (finiteIsing_prob_pos M_a σ).le
                exact mul_le_mul (hH_le σ) (hpt σ) (abs_nonneg _) hM_pos.le
            _ = M_bd * M_a.expect (fun σ => M_a.condPinOsc F (L_pat b) (LPref b.1) (fun v => σ v.1)) := by
                unfold FiniteIsingModel.expect; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun σ _ => by ring
            _ ≤ M_bd * M_a.pinOsc F (L_pat b) := by
                rw [havg]
                exact mul_le_mul_of_nonneg_left
                  (finite_ising_pin_inequality_proof M_a F hF_mono (L_pat b) (LPref b.1) (hLPref_disj b))
                  hM_pos.le
        -- Bound `M_a.pinOsc F (L_pat b) ≤ 2 * η` using exact Bayes on the single extreme event `B ≡ e`!
        have hpin_le : M_a.pinOsc F (L_pat b) ≤ 2 * η := by
          have hLbB : Disjoint (L_pat b) B :=
            Disjoint.mono_left (Finset.subset_biUnion_of_mem L_pat (Finset.mem_univ b)) hLB
          have hZa : 0 < M_a.partFn := Finset.sum_pos (fun σ _ => finiteIsing_weight_pos _ σ) Finset.univ_nonempty
          have hsign_u : ∀ u : Bool, |M_a.condExpect (L_pat b) (fun _ => u) F - M_a.expect F| ≤ η := by
            intro u
            have hpU_pos : 0 < ∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.prob σ := by
              unfold FiniteIsingModel.prob; rw [← Finset.sum_div]
              exact div_pos (Finset.sum_pos (fun σ _ => finiteIsing_weight_pos _ σ)
                ⟨overwriteOn (L_pat b) (fun _ => u) (fun _ => false), by
                  rw [pinConfigs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [overwriteOn, v.2]⟩⟩) hZa
            have hcond_eq : M_a.condExpect (L_pat b) (fun _ => u) F =
                sgn * (M_a.jointMarginalProb (L_pat b) B (fun _ => u) (fun _ => e) /
                  (pB * ∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.prob σ)) := by
              unfold FiniteIsingModel.condExpect FiniteIsingModel.jointMarginalProb
              have hdiv_prob :
                  (∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.weight σ * F σ) /
                    (∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.weight σ) =
                  (∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.prob σ * F σ) /
                    (∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.prob σ) := by
                unfold FiniteIsingModel.prob
                have h1 : (∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.weight σ / M_a.partFn * F σ) =
                    (∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.weight σ * F σ) / M_a.partFn := by
                  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => by ring
                have h2 : (∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.weight σ / M_a.partFn) =
                    (∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.weight σ) / M_a.partFn :=
                  (Finset.sum_div _ _ _).symm
                rw [h1, h2, div_div_div_cancel_right₀ hZa.ne']
              rw [hdiv_prob]
              have hnum_eq : (∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.prob σ * F σ) =
                  (sgn / pB) * ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V =>
                    (∀ v : L_pat b, σ v.1 = u) ∧ (∀ v : B, σ v.1 = e)), M_a.prob σ := by
                have h1 : (∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.prob σ * F σ) =
                    ∑ σ ∈ (pinConfigs (L_pat b) (fun _ => u)).filter (fun σ => ∀ v : B, σ v.1 = e),
                      (sgn / pB) * M_a.prob σ := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun σ _ => by dsimp [F]; split_ifs <;> ring
                rw [h1, ← Finset.mul_sum]
                congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
                ext σ; simp [pinConfigs]
              rw [hnum_eq]
              field_simp [hpB_pos.ne', hpU_pos.ne']
            rw [hcond_eq, hEF]
            have hrew : sgn * (M_a.jointMarginalProb (L_pat b) B (fun _ => u) (fun _ => e) /
                  (pB * ∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.prob σ)) - sgn =
                sgn * ((M_a.jointMarginalProb (L_pat b) B (fun _ => u) (fun _ => e) /
                  (pB * ∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.prob σ)) - 1) := by ring
            rw [hrew, abs_mul, hsgn_abs, one_mul]
            exact hL_rat b u e
          unfold FiniteIsingModel.pinOsc
          have htri : M_a.condExpect (L_pat b) (fun _ => true) F - M_a.condExpect (L_pat b) (fun _ => false) F =
              (M_a.condExpect (L_pat b) (fun _ => true) F - M_a.expect F) -
              (M_a.condExpect (L_pat b) (fun _ => false) F - M_a.expect F) := by ring
          rw [htri]
          have h1 := hsign_u true
          have h2 := hsign_u false
          have habs := le_trans (le_abs_self _)
            (abs_sub (M_a.condExpect (L_pat b) (fun _ => true) F - M_a.expect F)
                     (M_a.condExpect (L_pat b) (fun _ => false) F - M_a.expect F))
          linarith
        calc |M_a.expect (fun σ => H σ * (Fm (b.1 + 1) σ - Fm b.1 σ))|
            ≤ M_bd * M_a.pinOsc F (L_pat b) := hstep_pin
          _ ≤ M_bd * (2 * η) := mul_le_mul_of_nonneg_left hpin_le hM_pos.le
          _ = 2 * M_bd * η := by ring
    choose Δ hΔ_sum hΔ_bd using hstep_delta
    -- Assemble literal endpoint products `u_0 = z_0, r_0 = z_1` and `u_a = 1, r_a = z_{a+1}/z_a` (`a ≥ 1`)
    let r : Fin p → ℝ := fun a => if a.1 = 0 then z 1 else z (a.1 + 1) / z a.1
    let u : Fin p → ℝ := fun a => if a.1 = 0 then z 0 else 1
    refine ⟨r, u, Δ, ?_, ?_, ?_, ?_, ?_, hΔ_bd⟩
    · intro a; dsimp [r]; split_ifs
      · exact hz_pos 1
      · exact div_pos (hz_pos _) (hz_pos _)
    · intro a; dsimp [u]; split_ifs
      · exact hz_pos 0
      · norm_num
    · -- `∏ a : Fin p, r a = z p = μ.p i (fun _ => e) / μ.margA {i}`
      rw [← hzp]
      have hprod_r : ∀ m : ℕ, 1 ≤ m →
          (∏ k ∈ Finset.range m, if k = 0 then z 1 else z (k + 1) / z k) = z m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m' ih =>
          rw [Finset.prod_range_succ]
          cases m' with
          | zero => simp
          | succ m'' =>
            rw [ih (by omega)]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            exact mul_div_cancel₀ _ (hz_pos (m'' + 1)).ne'
      rw [Fin.prod_univ_eq_prod_range (fun k => if k = 0 then z 1 else z (k + 1) / z k) p]
      exact hprod_r p hp
    · -- `∏ a : Fin p, u a = z 0 = μ.margB {fun _ => e}`
      rw [← hz0]
      have hprod_u : ∀ m : ℕ, 1 ≤ m →
          (∏ k ∈ Finset.range m, if k = 0 then z 0 else (1 : ℝ)) = z 0 := by
        intro m hm
        induction m with
        | zero => omega
        | succ m' ih =>
          rw [Finset.prod_range_succ]
          cases m' with
          | zero => simp
          | succ m'' =>
            rw [ih (by omega)]
            simp
      rw [Fin.prod_univ_eq_prod_range (fun k => if k = 0 then z 0 else (1 : ℝ)) p]
      exact hprod_u p hp
    · intro a
      dsimp [r, u]
      by_cases ha0 : a.1 = 0
      · simp only [ha0, ↓reduceIte]
        have h := hΔ_sum a
        rw [ha0, zero_add] at h
        exact h
      · simp only [ha0, ↓reduceIte, div_one]
        exact hΔ_sum a
  exact ⟨hsign_factor true, hsign_factor false⟩

/-! ### Part 6: Concrete Two-Midpoint Separation & Long-Period Limit for Lemma 4.3 (`markov_ratio_at_lw`) -/

/-- Exact `t → ∞` Perron limit converting a uniform finite-box Eq. `(4.2)` two-row log-ratio bound
(on `Row0` and `Row_{R l}`) into the exact Lemma 4.3 diagonal Markov transition ratio bound
`(P ^ (R l)) s s ≤ exp(ε) * π s` (and `≤ (1 + 2 ε) * π s` for `0 ≤ ε ≤ 1/2`), directly supplying
`TorusCountSystem.markov_ratio_at_lw`! -/
theorem torusBox_log_ratio_to_markov_ratio_4_3_proof (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2)
    (hR : 3 ≤ R) (β h : ℝ)
    [NeZero (w1 * R)] [NeZero (w2 * R)]
    {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ)
    (hC : IsConcreteTorusSpectrum w1 w2 R β h S lam ξ)
    (Mbox : ∀ (t : ℕ) (ht : 1 ≤ t),
      letI : NeZero (t * R) := neZero_mul_of_ge ht hR
      FiniteIsingModel (TorusBox w1 w2 t R))
    (hMbox : ∀ (t : ℕ) (ht : 1 ≤ t),
      letI : NeZero (t * R) := neZero_mul_of_ge ht hR
      ∀ σ, (Mbox t ht).hamiltonian σ = torusBoxHamiltonian w1 w2 t R β h σ)
    (n : ℕ) (hn0 : 0 < n) (ε : ℝ) (hε0 : 0 ≤ ε) (t0 : ℕ)
    (hlog_box : ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → n < t * R →
      letI : NeZero (t * R) := neZero_mul_of_ge ht hR
      ∀ s : SpinConfig (TorusRow w1 w2 R),
        let pJ := ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
            (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s ∧
            (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = s), (Mbox t ht).prob σ
        let p0 := ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
            (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s), (Mbox t ht).prob σ
        let pn := ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
            (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = s), (Mbox t ht).prob σ
        pJ ≤ Real.exp ε * (p0 * pn)) :
    let P := markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ
    let π := stationaryLawOfPerron ξ
    ∀ s : SpinConfig (TorusRow w1 w2 R),
      (P ^ n) s s ≤ Real.exp ε * π s ∧
      (ε ≤ 1 / 2 → (P ^ n) s s ≤ (1 + 2 * ε) * π s) := by
  intro P π s
  have hpLim := torusBox_two_row_joint_tendsto_markov w1 w2 R hw1 hw2 hR β h S lam ξ hC Mbox hMbox n hn0
  obtain ⟨hPn_row, hPn_stat⟩ := concrete_markov_pow_row_and_stationary w1 w2 R β h S lam ξ hC n
  -- Limits of `p0` and `pn` as `t → ∞` (both equal `π s`!)
  have hp0_lim : Filter.Tendsto
      (fun t : ℕ =>
        if ht : 1 ≤ t then
          letI : NeZero (t * R) := neZero_mul_of_ge ht hR
          ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
              (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s), (Mbox t ht).prob σ
        else 0)
      Filter.atTop (nhds (π s)) := by
    have hsum : Filter.Tendsto
        (fun t : ℕ => ∑ sn : SpinConfig (TorusRow w1 w2 R),
          if ht : 1 ≤ t then
            letI : NeZero (t * R) := neZero_mul_of_ge ht hR
            ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
                (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s ∧
                (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = sn),
              (Mbox t ht).prob σ
          else 0)
        Filter.atTop (nhds (∑ sn, π s * (P ^ n) s sn)) :=
      tendsto_finsetSum _ fun sn _ => hpLim s sn
    rw [← Finset.mul_sum, hPn_row s, mul_one] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    let _ : NeZero (t * R) := neZero_mul_of_ge ht hR
    simp only [ht, ↓reduceDIte]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
        (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s))
      (t := Finset.univ)
      (g := fun σ => (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun sn _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext σ; simp
  have hpn_lim : Filter.Tendsto
      (fun t : ℕ =>
        if ht : 1 ≤ t then
          letI : NeZero (t * R) := neZero_mul_of_ge ht hR
          ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
              (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = s), (Mbox t ht).prob σ
        else 0)
      Filter.atTop (nhds (π s)) := by
    have hsum : Filter.Tendsto
        (fun t : ℕ => ∑ s0 : SpinConfig (TorusRow w1 w2 R),
          if ht : 1 ≤ t then
            letI : NeZero (t * R) := neZero_mul_of_ge ht hR
            ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
                (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s0 ∧
                (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = s),
              (Mbox t ht).prob σ
          else 0)
        Filter.atTop (nhds (∑ s0, π s0 * (P ^ n) s0 s)) :=
      tendsto_finsetSum _ fun s0 _ => hpLim s0 s
    rw [hPn_stat s] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    let _ : NeZero (t * R) := neZero_mul_of_ge ht hR
    simp only [ht, ↓reduceDIte]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
        (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = s))
      (t := Finset.univ)
      (g := fun σ => (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s0 _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext σ; simp [and_comm]
  have hlim_le : π s * (P ^ n) s s ≤ Real.exp ε * (π s * π s) := by
    refine le_of_tendsto_of_tendsto (hpLim s s) (tendsto_const_nhds.mul (hp0_lim.mul hpn_lim)) ?_
    filter_upwards [Filter.eventually_ge_atTop (max t0 (n + 1))] with t ht_ge
    have ht1 : 1 ≤ t := by have := le_trans (le_max_right _ _) ht_ge; omega
    have ht0' : t0 ≤ t := le_trans (le_max_left _ _) ht_ge
    have hnN : n < t * R := by have := le_trans (le_max_right _ _) ht_ge; nlinarith
    simp only [ht1, ↓reduceDIte]
    exact hlog_box t ht1 ht0' hnN s
  have hπ_pos : 0 < π s := sq_pos_of_pos (hC.ξ_pos s)
  have hmain : (P ^ n) s s ≤ Real.exp ε * π s := by
    have hrew : Real.exp ε * (π s * π s) = π s * (Real.exp ε * π s) := by ring
    rw [hrew] at hlim_le
    exact le_of_mul_le_mul_left hlim_le hπ_pos
  refine ⟨hmain, fun hhalf => ?_⟩
  have hexp_le : Real.exp ε ≤ 1 + 2 * ε := by
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (show (0 : ℝ) ≤ 1 - ε by linarith) hε0 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  exact le_trans hmain (mul_le_mul_of_nonneg_right hexp_le hπ_pos.le)

/-- Concrete geometric two-midpoint separation on `TorusBox w1 w2 t R` (P750–762):
for `n ≥ 2` and `t * R ≥ n + 2`, the union of the two midpoint time slices `m₁ = n / 2` and
`m₂ = n + (t * R - n) / 2` separates the interior arc `Int = {x | x.2.2.val < m₁ ∨ m₂ < x.2.2.val}`
(which contains `Row0`) from `RowN` in the nearest-neighbor 3D Ising coupling graph `M.J`! -/
theorem torusBox_two_midpoint_layers_separate (w1 w2 t R : ℕ)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R)
    [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)]
    (β h : ℝ) (hβ : 0 < β) (n : ℕ) (hn2 : 2 ≤ n) (hN_ge : n + 2 ≤ t * R) :
    let N := t * R
    let m1 : ℕ := n / 2
    let m2 : ℕ := n + (N - n) / 2
    let Row0 : Finset (TorusBox w1 w2 t R) := Finset.univ.filter (fun x => x.2.2 = 0)
    let RowN : Finset (TorusBox w1 w2 t R) := Finset.univ.filter (fun x => x.2.2 = (n : ZMod N))
    let IntArc : Finset (TorusBox w1 w2 t R) :=
      Finset.univ.filter (fun x => x.2.2.val < m1 ∨ m2 < x.2.2.val)
    let MidLayers : Finset (TorusBox w1 w2 t R) :=
      Finset.univ.filter (fun x => x.2.2.val = m1 ∨ x.2.2.val = m2)
    ∃ M : FiniteIsingModel (TorusBox w1 w2 t R),
      (∀ σ, M.hamiltonian σ = torusBoxHamiltonian w1 w2 t R β h σ) ∧
      Row0 ⊆ IntArc ∧
      Disjoint IntArc MidLayers ∧
      Disjoint IntArc RowN ∧
      Disjoint MidLayers RowN ∧
      ∀ x ∈ IntArc, ∀ y : TorusBox w1 w2 t R, y ∉ IntArc ∪ MidLayers → M.J x y = 0 := by
  intro N m1 m2 Row0 RowN IntArc MidLayers
  have hm1_pos : 1 ≤ m1 := by dsimp [m1]; omega
  have hm1_lt : m1 < n := by dsimp [m1]; omega
  have hm2_gt : n < m2 := by dsimp [m2]; omega
  have hm2_lt : m2 < N := by dsimp [m2, N]; omega
  have h1_ne0 : ∀ {k : ℕ} [NeZero k], 1 < k → (1 : ZMod k) ≠ 0 := by
    intro k _ hlt heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hval; omega
  have hw1R : 1 < w1 * R := by nlinarith
  have hw2R : 1 < w2 * R := by nlinarith
  have htR : 1 < t * R := by nlinarith
  -- Construct the exact nearest-neighbor `TorusBox` Ising model directly
  let B := TorusBox w1 w2 t R
  let M : FiniteIsingModel B :=
    { J := fun x y =>
        (if y = (x.1 + 1, x.2.1, x.2.2) then β else 0) +
        (if x = (y.1 + 1, y.2.1, y.2.2) then β else 0) +
        (if y = (x.1, x.2.1 + 1, x.2.2) then β else 0) +
        (if x = (y.1, y.2.1 + 1, y.2.2) then β else 0) +
        (if y = (x.1, x.2.1, x.2.2 + 1) then β else 0) +
        (if x = (y.1, y.2.1, y.2.2 + 1) then β else 0)
      J_symm := fun x y => by ring
      J_nonneg := fun x y => by positivity
      J_diag := fun x => by
        have hne1 : x ≠ (x.1 + 1, x.2.1, x.2.2) := fun heq =>
          h1_ne0 hw1R (by have := congrArg Prod.fst heq; have := sub_eq_zero.mpr this.symm; simpa using this)
        have hne2 : x ≠ (x.1, x.2.1 + 1, x.2.2) := fun heq =>
          h1_ne0 hw2R (by have := congrArg (fun p : B => p.2.1) heq; have := sub_eq_zero.mpr this.symm; simpa using this)
        have hne3 : x ≠ (x.1, x.2.1, x.2.2 + 1) := fun heq =>
          h1_ne0 htR (by have := congrArg (fun p : B => p.2.2) heq; have := sub_eq_zero.mpr this.symm; simpa using this)
        simp [hne1, hne2, hne3]
      h := fun _ => h }
  have hham : ∀ σ : SpinConfig B, M.hamiltonian σ = torusBoxHamiltonian w1 w2 t R β h σ := by
    intro σ
    obtain ⟨M0, hM0, _⟩ := torusBox_is_finiteIsingModel_proof w1 w2 t R hw1 hw2 ht hR β h hβ
    -- Direct algebraic equality (same Hamiltonian proof as `torusBox_is_finiteIsingModel_proof`)
    unfold FiniteIsingModel.hamiltonian torusBoxHamiltonian
    have hfield : (∑ x : B, M.h x * spinVal (σ x)) = h * ∑ x : B, spinVal (σ x) := by
      dsimp [M]; rw [Finset.mul_sum]
    have hbond : (∑ x : B, ∑ y : B, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        2 * β * ∑ x : B,
          (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2)) +
           spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2)) +
           spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1))) := by
      have ha1 : ∀ x : B, (∑ y : B, (if y = (x.1 + 1, x.2.1, x.2.2) then β else 0) *
          spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2))) := by
        intro x; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have hb1 : ∀ x : B, (∑ y : B, (if x = (y.1 + 1, y.2.1, y.2.2) then β else 0) *
          spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ (x.1 - 1, x.2.1, x.2.2)) * spinVal (σ x)) := by
        intro x
        have hiff : ∀ y : B, (x = (y.1 + 1, y.2.1, y.2.2)) ↔ y = (x.1 - 1, x.2.1, x.2.2) := by
          intro ⟨a, b, c⟩; constructor <;> intro heq <;> cases heq <;> ext <;> simp
        simp_rw [hiff]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have ha2 : ∀ x : B, (∑ y : B, (if y = (x.1, x.2.1 + 1, x.2.2) then β else 0) *
          spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2))) := by
        intro x; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have hb2 : ∀ x : B, (∑ y : B, (if x = (y.1, y.2.1 + 1, y.2.2) then β else 0) *
          spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ (x.1, x.2.1 - 1, x.2.2)) * spinVal (σ x)) := by
        intro x
        have hiff : ∀ y : B, (x = (y.1, y.2.1 + 1, y.2.2)) ↔ y = (x.1, x.2.1 - 1, x.2.2) := by
          intro ⟨a, b, c⟩; constructor <;> intro heq <;> cases heq <;> ext <;> simp
        simp_rw [hiff]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have ha3 : ∀ x : B, (∑ y : B, (if y = (x.1, x.2.1, x.2.2 + 1) then β else 0) *
          spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1))) := by
        intro x; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have hb3 : ∀ x : B, (∑ y : B, (if x = (y.1, y.2.1, y.2.2 + 1) then β else 0) *
          spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ (x.1, x.2.1, x.2.2 - 1)) * spinVal (σ x)) := by
        intro x
        have hiff : ∀ y : B, (x = (y.1, y.2.1, y.2.2 + 1)) ↔ y = (x.1, x.2.1, x.2.2 - 1) := by
          intro ⟨a, b, c⟩; constructor <;> intro heq <;> cases heq <;> ext <;> simp
        simp_rw [hiff]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have hs1 : (∑ x : B, β * (spinVal (σ (x.1 - 1, x.2.1, x.2.2)) * spinVal (σ x))) =
          ∑ x : B, β * (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2))) :=
        Fintype.sum_equiv ⟨fun ⟨a, b, c⟩ => (a - 1, b, c), fun ⟨a, b, c⟩ => (a + 1, b, c),
          fun ⟨a, b, c⟩ => by ext <;> simp, fun ⟨a, b, c⟩ => by ext <;> simp⟩ _ _ fun ⟨_, _, _⟩ => by simp
      have hs2 : (∑ x : B, β * (spinVal (σ (x.1, x.2.1 - 1, x.2.2)) * spinVal (σ x))) =
          ∑ x : B, β * (spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2))) :=
        Fintype.sum_equiv ⟨fun ⟨a, b, c⟩ => (a, b - 1, c), fun ⟨a, b, c⟩ => (a, b + 1, c),
          fun ⟨a, b, c⟩ => by ext <;> simp, fun ⟨a, b, c⟩ => by ext <;> simp⟩ _ _ fun ⟨_, _, _⟩ => by simp
      have hs3 : (∑ x : B, β * (spinVal (σ (x.1, x.2.1, x.2.2 - 1)) * spinVal (σ x))) =
          ∑ x : B, β * (spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1))) :=
        Fintype.sum_equiv ⟨fun ⟨a, b, c⟩ => (a, b, c - 1), fun ⟨a, b, c⟩ => (a, b, c + 1),
          fun ⟨a, b, c⟩ => by ext <;> simp, fun ⟨a, b, c⟩ => by ext <;> simp⟩ _ _ fun ⟨_, _, _⟩ => by simp
      dsimp [M]; simp_rw [add_mul, Finset.sum_add_distrib, ha1, hb1, ha2, hb2, ha3, hb3]
      rw [hs1, hs2, hs3]; simp only [← Finset.mul_sum]; ring
    rw [hbond, hfield]; ring
  have hval_n : ((n : ZMod N)).val = n := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨M, hham, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Row0 ⊆ IntArc`
    intro x hx
    have hx0 : x.2.2 = 0 := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Or.inl ?_⟩
    rw [hx0, ZMod.val_zero]; omega
  · -- `Disjoint IntArc MidLayers`
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  · -- `Disjoint IntArc RowN`
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    rw [h2, hval_n] at h1; omega
  · -- `Disjoint MidLayers RowN`
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    rw [h2, hval_n] at h1; omega
  · -- Nearest-neighbor separation: `x ∈ IntArc` and `y ∉ IntArc ∪ MidLayers` implies `M.J x y = 0`!
    intro x hx y hy
    have hx_val := (Finset.mem_filter.mp hx).2
    have hy_not : ¬ (y.2.2.val ≤ m1 ∨ m2 ≤ y.2.2.val) := by
      intro hor
      apply hy
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hor with hle | hge
      · rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨Finset.mem_univ _, Or.inl hlt⟩
        · exact Or.inr ⟨Finset.mem_univ _, Or.inl heq⟩
      · rcases lt_or_eq_of_le hge with hlt | heq
        · exact Or.inl ⟨Finset.mem_univ _, Or.inr hlt⟩
        · exact Or.inr ⟨Finset.mem_univ _, Or.inr heq.symm⟩
    have hy_mid : m1 < y.2.2.val ∧ y.2.2.val < m2 := by omega
    have hval_add1 : ∀ c : ZMod N, (c + 1).val = if c.val + 1 < N then c.val + 1 else 0 := by
      intro c
      have h1 : (c + 1).val = (c.val + 1) % N := by
        rw [ZMod.val_add, ZMod.val_one'' (by omega)]
      rw [h1]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hceq : c.val + 1 = N := by have := c.val_lt; omega
        rw [hceq, Nat.mod_self]
    have hne_same : y.2.2 ≠ x.2.2 := fun heq => by rw [heq] at hy_mid; omega
    have hne_plus : y.2.2 ≠ x.2.2 + 1 := fun heq => by
      have hv : y.2.2.val = (x.2.2 + 1).val := congrArg ZMod.val heq
      rw [hval_add1 x.2.2] at hv
      split_ifs at hv <;> omega
    have hne_minus : x.2.2 ≠ y.2.2 + 1 := fun heq => by
      have hv : x.2.2.val = (y.2.2 + 1).val := congrArg ZMod.val heq
      rw [hval_add1 y.2.2] at hv
      split_ifs at hv <;> omega
    dsimp [M]
    have c1 : y ≠ (x.1 + 1, x.2.1, x.2.2) := fun h => hne_same (by rw [h])
    have c2 : x ≠ (y.1 + 1, y.2.1, y.2.2) := fun h => hne_same (by rw [h])
    have c3 : y ≠ (x.1, x.2.1 + 1, x.2.2) := fun h => hne_same (by rw [h])
    have c4 : x ≠ (y.1, y.2.1 + 1, y.2.2) := fun h => hne_same (by rw [h])
    have c5 : y ≠ (x.1, x.2.1, x.2.2 + 1) := fun h => hne_plus (by rw [h])
    have c6 : x ≠ (y.1, y.2.1, y.2.2 + 1) := fun h => hne_minus (by rw [h])
    simp [c1, c2, c3, c4, c5, c6]

end IsingStableParticles.Proofs
