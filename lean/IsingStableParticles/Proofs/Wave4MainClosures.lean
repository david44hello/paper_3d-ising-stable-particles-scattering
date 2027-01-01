-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.FiniteIsing
public import IsingStableParticles.Proofs.SpectralScatteringCore
public import IsingStableParticles.Proofs.Wave2FiniteIsingBridge
public import IsingStableParticles.Proofs.Wave3Unification
public import IsingStableParticles.Proofs.Wave3SpectralAndIsing

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators Matrix

/-! ### Candidate #83: Section 3.2–3.3 Physical Two-Shell Patch Contraction & Enlargement -/

private lemma pinConfigs_prob_sum_pos {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (A : Finset V) (τ : SpinConfig A) :
    0 < ∑ σ ∈ pinConfigs A τ, M.prob σ := by
  let σ0 : SpinConfig V := fun v => if hv : v ∈ A then τ ⟨v, hv⟩ else false
  have hmem : σ0 ∈ pinConfigs A τ := by
    unfold pinConfigs; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun v => by simp [σ0, v.2]⟩
  exact Finset.sum_pos (fun σ _ => finiteIsing_prob_pos M σ) ⟨σ0, hmem⟩

private lemma condExpect_eq_prob_div {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) (f : SpinConfig V → ℝ) :
    M.condExpect S τ f =
      (∑ σ ∈ pinConfigs S τ, M.prob σ * f σ) / (∑ σ ∈ pinConfigs S τ, M.prob σ) := by
  unfold FiniteIsingModel.condExpect FiniteIsingModel.prob
  have hZ : M.partFn ≠ 0 := (finiteIsing_partFn_pos M).ne'
  have h1 : (∑ σ ∈ pinConfigs S τ, M.weight σ / M.partFn * f σ) =
      (∑ σ ∈ pinConfigs S τ, M.weight σ * f σ) / M.partFn := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => by ring
  have h2 : (∑ σ ∈ pinConfigs S τ, M.weight σ / M.partFn) =
      (∑ σ ∈ pinConfigs S τ, M.weight σ) / M.partFn := (Finset.sum_div _ _ _).symm
  rw [h1, h2, div_div_div_cancel_right₀ hZ]

private lemma sum_over_pinConfigs_partition {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (g : SpinConfig V → ℝ) :
    (∑ τ : SpinConfig S, ∑ σ ∈ pinConfigs S τ, g σ) = ∑ σ : SpinConfig V, g σ := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (SpinConfig S)) : Set (SpinConfig S))
      (fun τ => pinConfigs S τ) := by
    intro τ1 _ τ2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ h1 h2
    apply hne; funext v
    exact ((Finset.mem_filter.mp h1).2 v).symm.trans ((Finset.mem_filter.mp h2).2 v)
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext σ; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact ⟨fun v => σ v.1, by unfold pinConfigs; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun _ => rfl⟩⟩

private lemma pinOsc_mono_subset {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f : SpinConfig V → ℝ) (hf : Monotone f)
    (U B : Finset V) (hUB : U ⊆ B) :
    M.pinOsc f U ≤ M.pinOsc f B := by
  have hpart_e : ∀ (e : Bool) (g : SpinConfig V → ℝ),
      (∑ σ ∈ pinConfigs U (fun _ => e), g σ) =
        ∑ τ ∈ Finset.univ.filter (fun τ : SpinConfig B => ∀ v : U, τ ⟨v.1, hUB v.2⟩ = e),
          ∑ σ ∈ pinConfigs B τ, g σ := by
    intro e g
    let S_e := Finset.univ.filter (fun τ : SpinConfig B => ∀ v : U, τ ⟨v.1, hUB v.2⟩ = e)
    have hdisj : Set.PairwiseDisjoint (↑S_e : Set (SpinConfig B)) (fun τ => pinConfigs B τ) := by
      intro τ1 _ τ2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro σ h1 h2; apply hne; funext v
      exact ((Finset.mem_filter.mp h1).2 v).symm.trans ((Finset.mem_filter.mp h2).2 v)
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext σ
    simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S_e]
    constructor
    · intro hU
      refine ⟨fun v => σ v.1, fun v => hU v, fun _ => rfl⟩
    · rintro ⟨τ, hτU, hσB⟩ v
      rw [hσB ⟨v.1, hUB v.2⟩, hτU v]
  have hpos_le : M.condExpect U (fun _ => true) f ≤ M.condExpect B (fun _ => true) f := by
    rw [condExpect_eq_prob_div M U (fun _ => true) f]
    have hden_pos := pinConfigs_prob_sum_pos M U (fun _ => true)
    rw [div_le_iff₀ hden_pos, hpart_e true (fun σ => M.prob σ * f σ), hpart_e true M.prob,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    have hτ_le : τ ≤ fun _ => true := fun v => Bool.le_true (τ v)
    have hce := condExpect_monotone_in_pin M f hf B τ (fun _ => true) hτ_le
    rw [condExpect_eq_prob_div M B τ f] at hce
    have hZ_pos := pinConfigs_prob_sum_pos M B τ
    exact (div_le_iff₀ hZ_pos).mp hce
  have hneg_ge : M.condExpect B (fun _ => false) f ≤ M.condExpect U (fun _ => false) f := by
    rw [condExpect_eq_prob_div M U (fun _ => false) f]
    have hden_pos := pinConfigs_prob_sum_pos M U (fun _ => false)
    rw [le_div_iff₀ hden_pos, hpart_e false (fun σ => M.prob σ * f σ), hpart_e false M.prob,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    have hτ_ge : (fun _ => false) ≤ τ := fun v => Bool.false_le (τ v)
    have hce := condExpect_monotone_in_pin M f hf B (fun _ => false) τ hτ_ge
    rw [condExpect_eq_prob_div M B τ f] at hce
    have hZ_pos := pinConfigs_prob_sum_pos M B τ
    exact (le_div_iff₀ hZ_pos).mp hce
  unfold FiniteIsingModel.pinOsc
  linarith

private lemma cov_eq_cov_condExpect_of_sep {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (Int L B : Finset V)
    (hIL : Disjoint Int L) (hIB : Disjoint Int B) (hLB : Disjoint L B)
    (hsep : ∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ L → M.J x y = 0)
    (X Y : SpinConfig V → ℝ)
    (hX_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ Int, σ₁ v = σ₂ v) → X σ₁ = X σ₂)
    (hY_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ B, σ₁ v = σ₂ v) → Y σ₁ = Y σ₂) :
    let h : SpinConfig V → ℝ := fun σ => M.condExpect L (fun v => σ v.1) Y
    M.expect h = M.expect Y ∧ M.cov X Y = M.cov h X := by
  intro h
  have htower : M.expect h = M.expect Y := by
    unfold FiniteIsingModel.expect
    rw [← sum_over_pinConfigs_partition L (fun σ => M.prob σ * h σ),
        ← sum_over_pinConfigs_partition L (fun σ => M.prob σ * Y σ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hconst : ∀ σ ∈ pinConfigs L τ, h σ = M.condExpect L τ Y := by
      intro σ hσ; dsimp [h]; congr 1; funext v; exact (Finset.mem_filter.mp hσ).2 v
    rw [Finset.sum_congr rfl (fun σ hσ => by rw [hconst σ hσ]), ← Finset.sum_mul,
      condExpect_eq_prob_div]
    exact mul_div_cancel₀ _ (pinConfigs_prob_sum_pos M L τ).ne'
  have hprod : M.expect (fun σ => X σ * Y σ) = M.expect (fun σ => h σ * X σ) := by
    unfold FiniteIsingModel.expect
    rw [← sum_over_pinConfigs_partition L (fun σ => M.prob σ * (X σ * Y σ)),
        ← sum_over_pinConfigs_partition L (fun σ => M.prob σ * (h σ * X σ))]
    refine Finset.sum_congr rfl fun τL _ => ?_
    -- Split `pinConfigs L τL` further by `τB : SpinConfig B`
    have hsplit : ∀ g : SpinConfig V → ℝ,
        (∑ σ ∈ pinConfigs L τL, g σ) =
          ∑ τB : SpinConfig B, ∑ σ ∈ pinConfigs (L ∪ B) (combineSpinConfig τL τB), g σ := by
      intro g
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (SpinConfig B)) : Set (SpinConfig B))
          (fun τB => pinConfigs (L ∪ B) (combineSpinConfig τL τB)) := by
        intro τ1 _ τ2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro σ h1 h2; apply hne; funext v
        have hv : v.1 ∉ L := Finset.disjoint_right.mp hLB v.2
        have e1 := (Finset.mem_filter.mp h1).2 ⟨v.1, Finset.mem_union_right L v.2⟩
        have e2 := (Finset.mem_filter.mp h2).2 ⟨v.1, Finset.mem_union_right L v.2⟩
        simp only [combineSpinConfig, hv, ↓reduceDIte] at e1 e2
        exact e1.symm.trans e2
      rw [← Finset.sum_biUnion hdisj]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext σ
      simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hL
        refine ⟨fun v => σ v.1, fun v => ?_⟩
        dsimp [combineSpinConfig]; split_ifs with hv
        · exact hL ⟨v.1, hv⟩
        · rfl
      · rintro ⟨τB, hLB'⟩ v
        have e := hLB' ⟨v.1, Finset.mem_union_left B v.2⟩
        simpa only [combineSpinConfig, v.2, ↓reduceDIte] using e
    -- LHS: use DLR Markov property to factor out `M.condExpect L τL X`
    have hY_val : ∀ (τB : SpinConfig B), ∃ yB : ℝ,
        ∀ σ ∈ pinConfigs (L ∪ B) (combineSpinConfig τL τB), Y σ = yB := by
      intro τB
      let σ0 : SpinConfig V := fun v => if hv : v ∈ B then τB ⟨v, hv⟩ else false
      refine ⟨Y σ0, fun σ hσ => hY_loc σ σ0 fun v hv => ?_⟩
      have hvL : v ∉ L := Finset.disjoint_right.mp hLB hv
      have e := (Finset.mem_filter.mp hσ).2 ⟨v, Finset.mem_union_right L hv⟩
      simp only [combineSpinConfig, hvL, ↓reduceDIte] at e
      simp [σ0, hv, e]
    have hLHS : (∑ σ ∈ pinConfigs L τL, M.prob σ * (X σ * Y σ)) =
        M.condExpect L τL X * (∑ σ ∈ pinConfigs L τL, M.prob σ * Y σ) := by
      rw [hsplit (fun σ => M.prob σ * (X σ * Y σ)), hsplit (fun σ => M.prob σ * Y σ),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun τB _ => ?_
      obtain ⟨yB, hyB⟩ := hY_val τB
      have h1 : (∑ σ ∈ pinConfigs (L ∪ B) (combineSpinConfig τL τB), M.prob σ * (X σ * Y σ)) =
          yB * (∑ σ ∈ pinConfigs (L ∪ B) (combineSpinConfig τL τB), M.prob σ * X σ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ hσ => by rw [hyB σ hσ]; ring
      have h2 : (∑ σ ∈ pinConfigs (L ∪ B) (combineSpinConfig τL τB), M.prob σ * Y σ) =
          yB * (∑ σ ∈ pinConfigs (L ∪ B) (combineSpinConfig τL τB), M.prob σ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ hσ => by rw [hyB σ hσ]; ring
      have hdlr := finite_ising_dlr_markov_property_proof M Int L B hIL hIB hLB hsep X hX_loc
        (combineSpinConfig τL τB)
      have hrest_eq : (fun v : L => combineSpinConfig τL τB ⟨v.1, Finset.mem_union_left B v.2⟩) = τL := by
        funext v; simp [combineSpinConfig, v.2]
      rw [hrest_eq, condExpect_eq_prob_div M (L ∪ B)] at hdlr
      have hXsum : (∑ σ ∈ pinConfigs (L ∪ B) (combineSpinConfig τL τB), M.prob σ * X σ) =
          M.condExpect L τL X * (∑ σ ∈ pinConfigs (L ∪ B) (combineSpinConfig τL τB), M.prob σ) := by
        have hp := pinConfigs_prob_sum_pos M (L ∪ B) (combineSpinConfig τL τB)
        exact (div_eq_iff hp.ne').mp hdlr
      rw [h1, h2, hXsum]; ring
    have hRHS : (∑ σ ∈ pinConfigs L τL, M.prob σ * (h σ * X σ)) =
        M.condExpect L τL Y * (∑ σ ∈ pinConfigs L τL, M.prob σ * X σ) := by
      have hconst : ∀ σ ∈ pinConfigs L τL, h σ = M.condExpect L τL Y := by
        intro σ hσ; dsimp [h]; congr 1; funext v; exact (Finset.mem_filter.mp hσ).2 v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ => by rw [hconst σ hσ]; ring
    rw [hLHS, hRHS, condExpect_eq_prob_div M L τL X, condExpect_eq_prob_div M L τL Y]
    have hp := (pinConfigs_prob_sum_pos M L τL).ne'
    field_simp [hp]
  refine ⟨htower, ?_⟩
  unfold FiniteIsingModel.cov
  rw [hprod, htower]; ring

private lemma finite_separator_patch_cov_bound {V : Type} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) {p : ℕ} (U : Fin p → Finset V)
    (hU_disj : ∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j))
    (Int B : Finset V)
    (hIL : Disjoint Int (Finset.univ.biUnion U))
    (hIB : Disjoint Int B)
    (hLB : Disjoint (Finset.univ.biUnion U) B)
    (hsep : ∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Finset.univ.biUnion U → M.J x y = 0)
    (X Y : SpinConfig V → ℝ)
    (hX_mono : Monotone X)
    (hX_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ Int, σ₁ v = σ₂ v) → X σ₁ = X σ₂)
    (hY_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ B, σ₁ v = σ₂ v) → Y σ₁ = Y σ₂)
    (a B_rng : ℝ) (hB_nn : 0 ≤ B_rng)
    (hrng : ∀ τ : SpinConfig (Finset.univ.biUnion U),
      a ≤ M.condExpect (Finset.univ.biUnion U) τ Y ∧
      M.condExpect (Finset.univ.biUnion U) τ Y ≤ a + B_rng) :
    |M.cov X Y| ≤ (B_rng / 2) * ∑ i : Fin p, M.pinOsc X (U i) := by
  let L := Finset.univ.biUnion U
  let h : SpinConfig V → ℝ := fun σ => M.condExpect L (fun v => σ v.1) Y
  have hcov := (cov_eq_cov_condExpect_of_sep M Int L B hIL hIB hLB hsep X Y hX_loc hY_loc).2
  rw [hcov]
  rcases eq_or_lt_of_le hB_nn with rfl | hB_pos
  · have hconst : ∀ σ : SpinConfig V, h σ = a := fun σ => by
      have h1 := hrng (fun v => σ v.1)
      dsimp [h]; linarith
    have hcov0 : M.cov h X = 0 := by
      unfold FiniteIsingModel.cov FiniteIsingModel.expect
      simp_rw [hconst]
      have h1 : (∑ σ : SpinConfig V, M.prob σ * a) = a := by
        rw [← Finset.sum_mul, finiteIsing_sum_prob M, one_mul]
      have h2 : (∑ σ : SpinConfig V, M.prob σ * (a * X σ)) =
          a * ∑ σ : SpinConfig V, M.prob σ * X σ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
      rw [h1, h2, sub_self]
    rw [hcov0, abs_zero, zero_div, zero_mul]
  · let c : ℝ := a + B_rng / 2
    let G : SpinConfig V → ℝ := fun σ => (h σ - c) / (B_rng / 2)
    have hG_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ L, σ₁ v = σ₂ v) → G σ₁ = G σ₂ := by
      intro σ₁ σ₂ heq
      have hfn : (fun v : L => σ₁ v.1) = (fun v : L => σ₂ v.1) := funext fun v => heq v.1 v.2
      dsimp [G, h]
      rw [hfn]
    have hG_bd : ∀ σ : SpinConfig V, |G σ| ≤ 1 := by
      intro σ
      have h1 := hrng (fun v => σ v.1)
      dsimp [G, h, c]
      rw [abs_div, abs_of_pos (half_pos hB_pos), div_le_one (half_pos hB_pos), abs_le]
      constructor <;> linarith
    have hscale : M.cov h X = (B_rng / 2) * M.cov G X := by
      have hrew : ∀ σ : SpinConfig V, h σ = (B_rng / 2) * G σ + c := fun σ => by
        dsimp [G]; field_simp [(half_pos hB_pos).ne']; ring
      unfold FiniteIsingModel.cov FiniteIsingModel.expect
      simp_rw [hrew]
      have hsumP := finiteIsing_sum_prob M
      have h1 : (∑ σ : SpinConfig V, M.prob σ * (((B_rng / 2) * G σ + c) * X σ)) =
          (B_rng / 2) * (∑ σ : SpinConfig V, M.prob σ * (G σ * X σ)) +
          c * (∑ σ : SpinConfig V, M.prob σ * X σ) := by
        have hpt : ∀ σ : SpinConfig V,
            M.prob σ * (((B_rng / 2) * G σ + c) * X σ) =
              (B_rng / 2) * (M.prob σ * (G σ * X σ)) + c * (M.prob σ * X σ) := fun σ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h2 : (∑ σ : SpinConfig V, M.prob σ * ((B_rng / 2) * G σ + c)) =
          (B_rng / 2) * (∑ σ : SpinConfig V, M.prob σ * G σ) + c := by
        have hpt : ∀ σ : SpinConfig V,
            M.prob σ * ((B_rng / 2) * G σ + c) =
              (B_rng / 2) * (M.prob σ * G σ) + c * M.prob σ := fun σ => by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsumP, mul_one]
      rw [h1, h2]; ring
    have hmart := finite_ising_martingale_and_perron_two_row_limit_proof.1 M U hU_disj G X
      hG_loc hG_bd hX_mono
    rw [hscale, abs_mul, abs_of_pos (half_pos hB_pos)]
    exact mul_le_mul_of_nonneg_left hmart (half_pos hB_pos).le

private noncomputable def pinWeight {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (A : Finset V) (e : Bool) (σ : SpinConfig V) : ℝ :=
  if ∀ v : A, σ v.1 = e then
    spinVal e / (∑ τ ∈ pinConfigs A (fun _ => e), M.prob τ)
  else 0

private lemma pinWeight_monotone {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (A : Finset V) (e : Bool) :
    Monotone (pinWeight M A e) := by
  intro σ τ hle
  have hp := pinConfigs_prob_sum_pos M A (fun _ => e)
  dsimp [pinWeight]
  cases e
  · -- e = false: spinVal false = -1 < 0; if τ ≡ false on A then σ ≡ false on A
    simp only [spinVal, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : ∀ v : A, σ v.1 = false <;> by_cases h2 : ∀ v : A, τ v.1 = false
    · simp only [h1, h2]; exact le_rfl
    · simp only [h1, h2, implies_true, ↓reduceIte]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hp.le
    · exfalso; apply h1; intro v
      have := hle v.1; rw [h2 v] at this
      cases hσ : σ v.1
      · rfl
      · rw [hσ] at this; exact absurd this (by decide : ¬ ((true : Bool) ≤ false))
    · simp only [h1, h2]; exact le_rfl
  · -- e = true: spinVal true = 1 > 0; if σ ≡ true on A then τ ≡ true on A
    simp only [spinVal, ↓reduceIte]
    by_cases h1 : ∀ v : A, σ v.1 = true <;> by_cases h2 : ∀ v : A, τ v.1 = true
    · simp only [h1, h2]; exact le_rfl
    · exfalso; apply h2; intro v
      have := hle v.1; rw [h1 v] at this
      cases hτ : τ v.1
      · rw [hτ] at this; exact absurd this (by decide : ¬ ((true : Bool) ≤ false))
      · rfl
    · simp only [h1, h2, implies_true, ↓reduceIte]
      exact div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hp.le
    · simp only [h1, h2]; exact le_rfl

private lemma pinWeight_cov_sum_eq_pinOsc {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (A : Finset V) (F : SpinConfig V → ℝ) :
    M.cov (pinWeight M A true) F + M.cov (pinWeight M A false) F = M.pinOsc F A := by
  have h1 : ∀ e : Bool, M.expect (pinWeight M A e) = spinVal e := by
    intro e
    unfold FiniteIsingModel.expect pinWeight
    have hpt : ∀ σ : SpinConfig V,
        M.prob σ * (if ∀ v : A, σ v.1 = e then
            spinVal e / (∑ τ ∈ pinConfigs A (fun _ => e), M.prob τ) else 0) =
          if σ ∈ pinConfigs A (fun _ => e) then
            M.prob σ * (spinVal e / (∑ τ ∈ pinConfigs A (fun _ => e), M.prob τ)) else 0 := by
      intro σ; simp [pinConfigs]
    simp_rw [hpt, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun σ => σ ∈ pinConfigs A (fun _ => e)) =
        pinConfigs A (fun _ => e) := by ext σ; simp
    rw [hfilt, ← Finset.sum_mul]
    exact mul_div_cancel₀ _ (pinConfigs_prob_sum_pos M A (fun _ => e)).ne'
  have h2 : ∀ e : Bool, M.expect (fun σ => pinWeight M A e σ * F σ) =
      spinVal e * M.condExpect A (fun _ => e) F := by
    intro e
    unfold FiniteIsingModel.expect pinWeight
    have hpt : ∀ σ : SpinConfig V,
        M.prob σ * ((if ∀ v : A, σ v.1 = e then
            spinVal e / (∑ τ ∈ pinConfigs A (fun _ => e), M.prob τ) else 0) * F σ) =
          if σ ∈ pinConfigs A (fun _ => e) then
            (spinVal e / (∑ τ ∈ pinConfigs A (fun _ => e), M.prob τ)) * (M.prob σ * F σ) else 0 := by
      intro σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> ring
    simp_rw [hpt, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun σ => σ ∈ pinConfigs A (fun _ => e)) =
        pinConfigs A (fun _ => e) := by ext σ; simp
    rw [hfilt, ← Finset.mul_sum, condExpect_eq_prob_div]; ring
  unfold FiniteIsingModel.cov FiniteIsingModel.pinOsc
  rw [h1 true, h1 false, h2 true, h2 false]
  simp only [spinVal, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Section 3.2–3.3 (`P444–456, P515–560`) physical two-shell patch contraction, enlargement Eq. (3.3),
preservation of recurrences for real scales ≥ 1 and a separate integer-scale implication on `FiniteIsingModel V`:
1. **General finite-separator patch-covariance bound:** if `L = ⋃_i U_i` separates increasing
 `Int`-local `X` from `B`-local `Y` and `a ≤ E[Y | σ_L] ≤ a + B_rng`, then
 `|Cov(X, Y)| ≤ (B_rng / 2) ∑_i D(X, U_i)`.
2. **First shell (`X = W_{B₀}^±`, `Y = F`, printed far-shell geometry `B₀ ⊆ Int ⊆ E`):** if
 `L₁ = ⋃_i U_i ⊆ E` separates an interior region `Int` containing `B₀` (e.g. `Int = E \ L₁`)
 from `Ext` (with `U_i ⊆ B_i` and `W_{B₀}^±` pinned on `B₀`, hence `Int`-local), then
 `D(F, B₀) ≤ (∑ i, max (D(W_{B₀}^+, B_i)) (D(W_{B₀}^-, B_i))) * D(F, E)`.
3. **Second shell & enlargement Eq. (3.3) (`X = F`, `Y = W_E^±`, `Ext` = outside of shell):**
 if `L₂ = ⋃_j V_j` separates `Ext` from `E`, with `V_j ⊆ C_j` and bounded conditional ratio
 `0 ≤ ± E[W_E^± | σ_{L₂}] ≤ H`, then `D(F, E) ≤ H * ∑ j, D(F, C_j)`.
4. **Small-scale upper envelope (`1 ≤ s < s₀`):** `J'(s) = J(s) + e^{-ms}`, `U'(s) = U(s) + K e^{-ms}`,
 `V'(s) = V(s)` preserve both Section 3.2 recurrences (with `C_J' = C_J + 1`, `U_init' = U_init + K`)
 and ensure `1 < α` whenever `1 ≤ s < s₀`, `C_shell ≥ exp(m s₀) / (4 K²)`, and
 `C_shell s^6 max(V' s, 4 K U' s) < α`. -/
theorem finite_ising_two_shell_patch_contraction_and_enlargement_proof :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) {p : ℕ}
       (U : Fin p → Finset V),
       (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) →
       ∀ (Int B : Finset V),
       Disjoint Int (Finset.univ.biUnion U) → Disjoint Int B →
       Disjoint (Finset.univ.biUnion U) B →
       (∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Finset.univ.biUnion U → M.J x y = 0) →
       ∀ (X Y : SpinConfig V → ℝ), Monotone X →
       (∀ σ₁ σ₂, (∀ v ∈ Int, σ₁ v = σ₂ v) → X σ₁ = X σ₂) →
       (∀ σ₁ σ₂, (∀ v ∈ B, σ₁ v = σ₂ v) → Y σ₁ = Y σ₂) →
       ∀ (a B_rng : ℝ), 0 ≤ B_rng →
       (∀ τ : SpinConfig (Finset.univ.biUnion U),
         a ≤ M.condExpect (Finset.univ.biUnion U) τ Y ∧
         M.condExpect (Finset.univ.biUnion U) τ Y ≤ a + B_rng) →
       |M.cov X Y| ≤ (B_rng / 2) * ∑ i : Fin p, M.pinOsc X (U i)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) {p₁ : ℕ}
       (B0 Int E Ext : Finset V) (U B_cube : Fin p₁ → Finset V),
       B0 ⊆ Int → Int ⊆ E → (∀ i, U i ⊆ E) → (∀ i, U i ⊆ B_cube i) →
       (∀ i j : Fin p₁, i ≠ j → Disjoint (U i) (U j)) →
       Disjoint Int (Finset.univ.biUnion U) → Disjoint E Ext →
       (∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Finset.univ.biUnion U → M.J x y = 0) →
       ∀ (F : SpinConfig V → ℝ), Monotone F →
       (∀ σ₁ σ₂, (∀ v ∈ Ext, σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
       M.pinOsc F B0 ≤
         (∑ i : Fin p₁,
           max (M.pinOsc (fun σ => if ∀ v : B0, σ v.1 = true then
                  (∑ τ ∈ pinConfigs B0 (fun _ => true), M.prob τ)⁻¹ else 0) (B_cube i))
               (M.pinOsc (fun σ => if ∀ v : B0, σ v.1 = false then
                  -(∑ τ ∈ pinConfigs B0 (fun _ => false), M.prob τ)⁻¹ else 0) (B_cube i))) *
           M.pinOsc F E) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) {p₂ : ℕ}
       (E Ext : Finset V) (V_pat C_cube : Fin p₂ → Finset V),
       (∀ j, V_pat j ⊆ C_cube j) →
       (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) →
       Disjoint Ext (Finset.univ.biUnion V_pat) → Disjoint Ext E →
       Disjoint (Finset.univ.biUnion V_pat) E →
       (∀ x ∈ Ext, ∀ y : V, y ∉ Ext ∪ Finset.univ.biUnion V_pat → M.J x y = 0) →
       ∀ (F : SpinConfig V → ℝ), Monotone F →
       (∀ σ₁ σ₂, (∀ v ∈ Ext, σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
       ∀ (H : ℝ), 0 ≤ H →
       (∀ (e : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat)),
         M.condExpect (Finset.univ.biUnion V_pat) τ
           (fun σ => if ∀ v : E, σ v.1 = e then
             (∑ ρ ∈ pinConfigs E (fun _ => e), M.prob ρ)⁻¹ else 0) ≤ H) →
       M.pinOsc F E ≤ H * ∑ j : Fin p₂, M.pinOsc F (C_cube j)) ∧
    (∀ (U V J : ℝ → ℝ) (m q K U_init C_J C_shell : ℝ) (s0 : ℕ),
       0 < m → 0 < K → 0 ≤ C_J → 0 ≤ U_init →
       (∀ s, 0 ≤ U s) → (∀ s, 0 ≤ V s) →
       (∀ s, 1 / 2 ≤ s → s < 1 → U s ≤ U_init) →
       (∀ s, 1 ≤ s → J s ≤ C_J * Real.exp (-m * s)) →
       (∀ s, 1 ≤ s → U s ≤ (1 / 4) * U (s - q) + K * J s) →
       (∀ s, 1 ≤ s → V s ≤ (1 / 4) * V (s - q) + K * U s) →
       Real.exp (m * (s0 : ℝ)) / (4 * K ^ 2) ≤ C_shell →
       let J' : ℝ → ℝ := fun s => J s + Real.exp (-m * s)
       let U' : ℝ → ℝ := fun s => U s + K * Real.exp (-m * s)
       (∀ s, 0 ≤ U' s) ∧
       (∀ s, 1 / 2 ≤ s → s < 1 → U' s ≤ U_init + K) ∧
       (∀ s, 1 ≤ s → J' s ≤ (C_J + 1) * Real.exp (-m * s)) ∧
       (∀ s, 1 ≤ s → U' s ≤ (1 / 4) * U' (s - q) + K * J' s) ∧
       (∀ s, 1 ≤ s → V s ≤ (1 / 4) * V (s - q) + K * U' s) ∧
       (∀ (s : ℕ) (α : ℝ), 1 ≤ s → s < s0 →
         C_shell * (s : ℝ) ^ 6 * max (V (s : ℝ)) (4 * K * U' (s : ℝ)) < α → 1 < α)) := by
  refine ⟨fun {V} _ _ M {p} U hU Int B hIL hIB hLB hsep X Y hXm hXl hYl a Br hB hrng =>
    finite_separator_patch_cov_bound M U hU Int B hIL hIB hLB hsep X Y hXm hXl hYl a Br hB hrng,
    ?_, ?_, ?_⟩
  · -- Part 2: First shell contraction (printed far-shell geometry B0 ⊆ Int ⊆ E)
    intro V _ _ M p₁ B0 Int E Ext U B_cube hB0Int hIntE hUE hUB hU_disj hIntL hEExt hsep F hF_mono hF_loc
    let L := Finset.univ.biUnion U
    have hLE : L ⊆ E := Finset.biUnion_subset.mpr fun i _ => hUE i
    have hIntExt : Disjoint Int Ext := Disjoint.mono_left hIntE hEExt
    have hLExt : Disjoint L Ext := Disjoint.mono_left hLE hEExt
    -- Conditional mean of F given L lies between E[F | E-] and E[F | E+]
    have hF_rng : ∀ τ : SpinConfig L,
        M.condExpect E (fun _ => false) F ≤ M.condExpect L τ F ∧
        M.condExpect L τ F ≤ M.condExpect E (fun _ => true) F := by
      intro τ
      have hpart : ∀ g : SpinConfig V → ℝ,
          (∑ σ ∈ pinConfigs L τ, g σ) =
            ∑ ρ ∈ Finset.univ.filter (fun ρ : SpinConfig E => ∀ v : L, ρ ⟨v.1, hLE v.2⟩ = τ v),
              ∑ σ ∈ pinConfigs E ρ, g σ := by
        intro g
        let S_τ := Finset.univ.filter (fun ρ : SpinConfig E => ∀ v : L, ρ ⟨v.1, hLE v.2⟩ = τ v)
        have hdisj : Set.PairwiseDisjoint (↑S_τ : Set (SpinConfig E)) (fun ρ => pinConfigs E ρ) := by
          intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro σ h1 h2; apply hne; funext v
          exact ((Finset.mem_filter.mp h1).2 v).symm.trans ((Finset.mem_filter.mp h2).2 v)
        rw [← Finset.sum_biUnion hdisj]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S_τ]
        constructor
        · intro hL; exact ⟨fun v => σ v.1, fun v => hL v, fun _ => rfl⟩
        · rintro ⟨ρ, hρL, hσE⟩ v; rw [hσE ⟨v.1, hLE v.2⟩, hρL v]
      have hden_pos := pinConfigs_prob_sum_pos M L τ
      rw [condExpect_eq_prob_div M L τ F]
      constructor
      · rw [le_div_iff₀ hden_pos, hpart (fun σ => M.prob σ * F σ), hpart M.prob, Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ _ => ?_
        have hce := condExpect_monotone_in_pin M F hF_mono E (fun _ => false) ρ (fun v => Bool.false_le _)
        rw [condExpect_eq_prob_div M E ρ F] at hce
        exact (le_div_iff₀ (pinConfigs_prob_sum_pos M E ρ)).mp hce
      · rw [div_le_iff₀ hden_pos, hpart (fun σ => M.prob σ * F σ), hpart M.prob, Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ _ => ?_
        have hce := condExpect_monotone_in_pin M F hF_mono E ρ (fun _ => true) (fun v => Bool.le_true _)
        rw [condExpect_eq_prob_div M E ρ F] at hce
        exact (div_le_iff₀ (pinConfigs_prob_sum_pos M E ρ)).mp hce
    have hD_nn : 0 ≤ M.pinOsc F E :=
      sub_nonneg.mpr (condExpect_monotone_in_pin M F hF_mono E (fun _ => false) (fun _ => true)
        (fun _ => Bool.false_le _))
    have hcov_e : ∀ e : Bool,
        |M.cov (pinWeight M B0 e) F| ≤
          (M.pinOsc F E / 2) * ∑ i : Fin p₁, M.pinOsc (pinWeight M B0 e) (B_cube i) := by
      intro e
      have hW_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ Int, σ₁ v = σ₂ v) →
          pinWeight M B0 e σ₁ = pinWeight M B0 e σ₂ := by
        intro σ₁ σ₂ heq
        dsimp [pinWeight]
        have hiff : (∀ v : B0, σ₁ v.1 = e) ↔ (∀ v : B0, σ₂ v.1 = e) :=
          forall_congr' fun v => by rw [heq v.1 (hB0Int v.2)]
        simp only [hiff]
      have h1 := finite_separator_patch_cov_bound M U hU_disj Int Ext hIntL hIntExt hLExt hsep
        (pinWeight M B0 e) F (pinWeight_monotone M B0 e) hW_loc hF_loc
        (M.condExpect E (fun _ => false) F) (M.pinOsc F E) hD_nn (fun τ => by
          have h := hF_rng τ
          exact ⟨h.1, by unfold FiniteIsingModel.pinOsc; linarith⟩)
      have h2 : (∑ i : Fin p₁, M.pinOsc (pinWeight M B0 e) (U i)) ≤
          ∑ i : Fin p₁, M.pinOsc (pinWeight M B0 e) (B_cube i) :=
        Finset.sum_le_sum fun i _ =>
          pinOsc_mono_subset M (pinWeight M B0 e) (pinWeight_monotone M B0 e) (U i) (B_cube i) (hUB i)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (div_nonneg hD_nn (by norm_num)))
    have hWp_eq : pinWeight M B0 true = fun σ => if ∀ v : B0, σ v.1 = true then
        (∑ τ ∈ pinConfigs B0 (fun _ => true), M.prob τ)⁻¹ else 0 := by
      funext σ; simp [pinWeight, spinVal, one_div]
    have hWm_eq : pinWeight M B0 false = fun σ => if ∀ v : B0, σ v.1 = false then
        -(∑ τ ∈ pinConfigs B0 (fun _ => false), M.prob τ)⁻¹ else 0 := by
      funext σ; simp [pinWeight, spinVal, neg_div, one_div]
    have hsum_id := pinWeight_cov_sum_eq_pinOsc M B0 F
    have hmax_le : ∀ e : Bool,
        (∑ i : Fin p₁, M.pinOsc (pinWeight M B0 e) (B_cube i)) ≤
          ∑ i : Fin p₁, max (M.pinOsc (pinWeight M B0 true) (B_cube i))
            (M.pinOsc (pinWeight M B0 false) (B_cube i)) := by
      intro e
      refine Finset.sum_le_sum fun i _ => ?_
      cases e
      · exact le_max_right _ _
      · exact le_max_left _ _
    have h1 := le_trans (le_abs_self _) (hcov_e true)
    have h2 := le_trans (le_abs_self _) (hcov_e false)
    have h3 := mul_le_mul_of_nonneg_left (hmax_le true) (div_nonneg hD_nn (by norm_num : (0 : ℝ) ≤ 2))
    have h4 := mul_le_mul_of_nonneg_left (hmax_le false) (div_nonneg hD_nn (by norm_num : (0 : ℝ) ≤ 2))
    rw [← hWp_eq, ← hWm_eq]
    linarith
  · -- Part 3: Second shell & enlargement Eq. (3.3)
    intro V _ _ M p₂ E Ext V_pat C_cube hVC hV_disj hExtL hExtE hLE hsep F hF_mono hF_loc H hH hcondH
    let L := Finset.univ.biUnion V_pat
    have hcov_e : ∀ e : Bool, |M.cov F (pinWeight M E e)| ≤
        (H / 2) * ∑ j : Fin p₂, M.pinOsc F (C_cube j) := by
      intro e
      have hW_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ E, σ₁ v = σ₂ v) →
          pinWeight M E e σ₁ = pinWeight M E e σ₂ := by
        intro σ₁ σ₂ heq
        dsimp [pinWeight]
        have hiff : (∀ v : E, σ₁ v.1 = e) ↔ (∀ v : E, σ₂ v.1 = e) :=
          forall_congr' fun v => by rw [heq v.1 v.2]
        simp only [hiff]
      have hcond_nn : ∀ τ : SpinConfig L,
          0 ≤ M.condExpect L τ (fun σ => if ∀ v : E, σ v.1 = e then
            (∑ ρ ∈ pinConfigs E (fun _ => e), M.prob ρ)⁻¹ else 0) := by
        intro τ
        rw [condExpect_eq_prob_div]
        refine div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (finiteIsing_prob_pos M σ).le ?_)
          (pinConfigs_prob_sum_pos M L τ).le
        split_ifs
        · exact inv_nonneg.mpr (pinConfigs_prob_sum_pos M E (fun _ => e)).le
        · exact le_rfl
      have hrng : ∀ τ : SpinConfig L,
          (if e then (0 : ℝ) else -H) ≤ M.condExpect L τ (pinWeight M E e) ∧
          M.condExpect L τ (pinWeight M E e) ≤ (if e then (0 : ℝ) else -H) + H := by
        intro τ
        cases e
        · -- e = false: pinWeight = - (indicator / P(E-)) ∈ [-H, 0]
          have hneg_eq : M.condExpect L τ (pinWeight M E false) =
              - M.condExpect L τ (fun σ => if ∀ v : E, σ v.1 = false then
                (∑ ρ ∈ pinConfigs E (fun _ => false), M.prob ρ)⁻¹ else 0) := by
            unfold FiniteIsingModel.condExpect pinWeight
            rw [← neg_div, ← Finset.sum_neg_distrib]
            congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
            simp only [spinVal, Bool.false_eq_true, ↓reduceIte, neg_div, one_div]
            split_ifs <;> ring
          rw [hneg_eq]
          have hlo := hcond_nn τ
          have hhi := hcondH false τ
          simp only [Bool.false_eq_true, ↓reduceIte]
          constructor <;> linarith
        · -- e = true: pinWeight = indicator / P(E+) ∈ [0, H]
          have hpos_eq : M.condExpect L τ (pinWeight M E true) =
              M.condExpect L τ (fun σ => if ∀ v : E, σ v.1 = true then
                (∑ ρ ∈ pinConfigs E (fun _ => true), M.prob ρ)⁻¹ else 0) := by
            unfold FiniteIsingModel.condExpect pinWeight
            congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
            simp only [spinVal, ↓reduceIte, one_div]
          rw [hpos_eq]
          have hlo := hcond_nn τ
          have hhi := hcondH true τ
          simp only [↓reduceIte]
          constructor <;> linarith
      have h1 := finite_separator_patch_cov_bound M V_pat hV_disj Ext E hExtL hExtE hLE hsep
        F (pinWeight M E e) hF_mono hF_loc hW_loc (if e then 0 else -H) H hH hrng
      have h2 : (∑ j : Fin p₂, M.pinOsc F (V_pat j)) ≤ ∑ j : Fin p₂, M.pinOsc F (C_cube j) :=
        Finset.sum_le_sum fun j _ => pinOsc_mono_subset M F hF_mono (V_pat j) (C_cube j) (hVC j)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (div_nonneg hH (by norm_num)))
    have hcomm : ∀ e : Bool, M.cov F (pinWeight M E e) = M.cov (pinWeight M E e) F := fun e => by
      unfold FiniteIsingModel.cov FiniteIsingModel.expect
      have h1 : (∑ σ : SpinConfig V, M.prob σ * (F σ * pinWeight M E e σ)) =
          ∑ σ : SpinConfig V, M.prob σ * (pinWeight M E e σ * F σ) :=
        Finset.sum_congr rfl fun σ _ => by ring
      rw [h1]; ring
    have hsum := pinWeight_cov_sum_eq_pinOsc M E F
    rw [← hcomm true, ← hcomm false] at hsum
    have h1 := le_trans (le_abs_self _) (hcov_e true)
    have h2 := le_trans (le_abs_self _) (hcov_e false)
    linarith
  · -- Part 4: Preserve real-scale recurrences and check small integer scales
    intro U V J m q K U_init C_J C_shell s0 hm hK hCJ hUinit hU_nn hV_nn hU_base hJ_tail
      hU_step hV_step hC_shell J' U'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s; dsimp [U']; exact add_nonneg (hU_nn s) (by positivity)
    · intro s hs1 hs2
      dsimp [U']
      have hexp : Real.exp (-m * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h1 := hU_base s hs1 hs2
      nlinarith
    · intro s hs
      dsimp [J']
      have h1 := hJ_tail s hs
      linarith
    · intro s hs
      dsimp [U', J']
      have h1 := hU_step s hs
      have hnn : 0 ≤ K * Real.exp (-m * (s - q)) := by positivity
      linarith
    · intro s hs
      dsimp [U']
      have h1 := hV_step s hs
      have hnn : 0 ≤ K * K * Real.exp (-m * s) := by positivity
      nlinarith
    · intro s α hs1 hss0 hlt
      have hs1' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      have hs6 : (1 : ℝ) ≤ (s : ℝ) ^ 6 := one_le_pow₀ hs1'
      have hU'_ge : K * Real.exp (-m * (s : ℝ)) ≤ U' (s : ℝ) := by
        dsimp [U']; linarith [hU_nn (s : ℝ)]
      have hmax_ge : 4 * K ^ 2 * Real.exp (-m * (s : ℝ)) ≤ max (V (s : ℝ)) (4 * K * U' (s : ℝ)) := by
        calc 4 * K ^ 2 * Real.exp (-m * (s : ℝ))
            = 4 * K * (K * Real.exp (-m * (s : ℝ))) := by ring
          _ ≤ 4 * K * U' (s : ℝ) := mul_le_mul_of_nonneg_left hU'_ge (by positivity)
          _ ≤ max (V (s : ℝ)) (4 * K * U' (s : ℝ)) := le_max_right _ _
      have hexp_ge : Real.exp (-m * (s0 : ℝ)) ≤ Real.exp (-m * (s : ℝ)) :=
        Real.exp_le_exp.mpr (by
          have : (s : ℝ) < (s0 : ℝ) := by exact_mod_cast hss0
          nlinarith)
      have hprod1 : (1 : ℝ) ≤ C_shell * (4 * K ^ 2 * Real.exp (-m * (s : ℝ))) := by
        have h1 : Real.exp (m * (s0 : ℝ)) * Real.exp (-m * (s : ℝ)) ≥ 1 := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by
            have : (s : ℝ) < (s0 : ℝ) := by exact_mod_cast hss0
            nlinarith)
        have h2 : (Real.exp (m * (s0 : ℝ)) / (4 * K ^ 2)) * (4 * K ^ 2 * Real.exp (-m * (s : ℝ))) =
            Real.exp (m * (s0 : ℝ)) * Real.exp (-m * (s : ℝ)) := by
          field_simp [hK.ne']
        have h3 := mul_le_mul_of_nonneg_right hC_shell (by positivity : 0 ≤ 4 * K ^ 2 * Real.exp (-m * (s : ℝ)))
        linarith
      have hC_nn : 0 ≤ C_shell := le_trans (by positivity) hC_shell
      have hprod2 : C_shell * (4 * K ^ 2 * Real.exp (-m * (s : ℝ))) ≤
          C_shell * (s : ℝ) ^ 6 * max (V (s : ℝ)) (4 * K * U' (s : ℝ)) := by
        calc C_shell * (4 * K ^ 2 * Real.exp (-m * (s : ℝ)))
            = C_shell * 1 * (4 * K ^ 2 * Real.exp (-m * (s : ℝ))) := by ring
          _ ≤ C_shell * (s : ℝ) ^ 6 * (4 * K ^ 2 * Real.exp (-m * (s : ℝ))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs6 hC_nn) (by positivity)
          _ ≤ C_shell * (s : ℝ) ^ 6 * max (V (s : ℝ)) (4 * K * U' (s : ℝ)) :=
              mul_le_mul_of_nonneg_left hmax_ge (by positivity)
      linarith

/-! ### Candidate #84: Section 5.4 Bipartite Matching, Perm Reordering, & Dense Cook Norm -/

private lemma word_move_right_err_w4 {α : Type*} (W : List α → ℂ) (a : α) (L1 L2 R : List α)
    (η : ℝ)
    (hswap : ∀ P Q : List α, P.length + Q.length + 2 = L1.length + 1 + L2.length + R.length →
      ∀ x ∈ L2, ‖W (P ++ a :: x :: Q) - W (P ++ x :: a :: Q)‖ ≤ η) :
    ‖W (L1 ++ a :: (L2 ++ R)) - W ((L1 ++ L2) ++ a :: R)‖ ≤ (L2.length : ℝ) * η := by
  induction L2 generalizing L1 with
  | nil => simp
  | cons x rest ih =>
    simp only [List.length_cons, List.cons_append]
    have h1 : ‖W (L1 ++ a :: x :: (rest ++ R)) - W (L1 ++ x :: a :: (rest ++ R))‖ ≤ η :=
      hswap L1 (rest ++ R) (by simp; omega) x (by simp)
    have h2 : ‖W ((L1 ++ [x]) ++ a :: (rest ++ R)) - W (((L1 ++ [x]) ++ rest) ++ a :: R)‖ ≤
        (rest.length : ℝ) * η :=
      ih (L1 ++ [x]) (fun P Q hlen y hy =>
        hswap P Q (by simp at hlen ⊢; omega) y (by simp [hy]))
    have heq1 : (L1 ++ [x]) ++ a :: (rest ++ R) = L1 ++ x :: a :: (rest ++ R) := by
      simp [List.append_assoc]
    have heq2 : ((L1 ++ [x]) ++ rest) ++ a :: R = (L1 ++ x :: rest) ++ a :: R := by
      simp [List.append_assoc]
    rw [heq1, heq2] at h2
    have htri := norm_sub_le_norm_sub_add_norm_sub (W (L1 ++ a :: x :: (rest ++ R)))
      (W (L1 ++ x :: a :: (rest ++ R))) (W ((L1 ++ x :: rest) ++ a :: R))
    push_cast; linarith

private lemma word_move_left_err_w4 {α : Type*} (W : List α → ℂ) (a : α) (L1 L2 R : List α)
    (η : ℝ)
    (hswap : ∀ P Q : List α, P.length + Q.length + 2 = L1.length + L2.length + 1 + R.length →
      ∀ x ∈ L2, ‖W (P ++ x :: a :: Q) - W (P ++ a :: x :: Q)‖ ≤ η) :
    ‖W ((L1 ++ L2) ++ a :: R) - W (L1 ++ a :: (L2 ++ R))‖ ≤ (L2.length : ℝ) * η := by
  rw [norm_sub_rev]
  exact word_move_right_err_w4 W a L1 L2 R η (fun P Q hlen x hx => by
    rw [norm_sub_rev]; exact hswap P Q (by omega) x hx)

private lemma list_ofFn_split_at {α : Type*} {r : ℕ} (C : Fin (r + 1) → α) (k : Fin (r + 1)) :
    ∃ (L_pre L_post : List α),
      L_pre = List.ofFn (fun i : Fin k.1 => C ⟨i.1, lt_trans i.2 k.2⟩) ∧
      L_pre.length = k.1 ∧
      List.ofFn C = L_pre ++ C k :: L_post ∧
      L_pre ++ L_post = List.ofFn (fun i : Fin r => C (k.succAbove i)) := by
  let L_pre : List α := List.ofFn (fun i : Fin k.1 => C ⟨i.1, lt_trans i.2 k.2⟩)
  let L_post : List α := List.ofFn (fun i : Fin (r - k.1) => C ⟨k.1 + 1 + i.1, by omega⟩)
  refine ⟨L_pre, L_post, rfl, by simp [L_pre], ?_, ?_⟩
  · refine List.ext_getElem (by simp [L_pre, L_post]; omega) fun n hn1 hn2 => ?_
    have hn_lt : n < r + 1 := by simpa using hn1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, L_pre, L_post]
    split_ifs with hlt
    · simp
    · by_cases heq : n = k.1
      · subst heq; simp
      · have hgt : k.1 < n := by omega
        obtain ⟨d, hd⟩ : ∃ d, n - k.1 = d + 1 := ⟨n - k.1 - 1, by omega⟩
        simp only [hd, List.getElem_cons_succ, List.getElem_ofFn]
        congr 1; apply Fin.ext; simp; omega
  · refine List.ext_getElem (by simp [L_pre, L_post]; omega) fun n hn1 hn2 => ?_
    have hn_r : n < r := by simp [L_pre, L_post] at hn1; omega
    simp only [List.getElem_append, List.getElem_ofFn, List.length_ofFn, L_pre, L_post]
    split_ifs with hlt
    · congr 1
      have hcast : (⟨n, hn_r⟩ : Fin r).castSucc < k := by
        simp [Fin.lt_def]; exact hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hcast]; rfl
    · congr 1
      have hle : k ≤ (⟨n, hn_r⟩ : Fin r).castSucc := by
        simp [Fin.le_def]; omega
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      apply Fin.ext; simp; omega

private lemma word_perm_reorder_err {α : Type*} (W : List α → ℂ) (r : ℕ)
    (B_pre : List α) (C : Fin r → α) (σ : Equiv.Perm (Fin r)) (η : ℝ) (hη : 0 ≤ η)
    (hswap : ∀ i j : Fin r, i ≠ j → ∀ P Q : List α,
      P.length + Q.length + 2 = B_pre.length + r →
      ‖W (P ++ C i :: C j :: Q) - W (P ++ C j :: C i :: Q)‖ ≤ η) :
    ‖W (B_pre ++ List.ofFn C) - W (B_pre ++ List.ofFn (C ∘ σ))‖ ≤
      ((r * (r - 1) / 2 : ℕ) : ℝ) * η := by
  induction r generalizing B_pre with
  | zero => simp
  | succ m ih =>
    set k : Fin (m + 1) := σ 0
    obtain ⟨L_pre, L_post, hLpre_eq, hLpre_len, hC_split, hC_del⟩ := list_ofFn_split_at C k
    -- Move `C k` left across `L_pre` (length `k.1 ≤ m`)
    have hsw_k : ∀ P Q : List α,
        P.length + Q.length + 2 = B_pre.length + L_pre.length + 1 + L_post.length →
        ∀ x ∈ L_pre, ‖W (P ++ x :: C k :: Q) - W (P ++ C k :: x :: Q)‖ ≤ η := by
      intro P Q hlen x hx
      rw [hLpre_eq, List.mem_ofFn] at hx
      obtain ⟨idx, rfl⟩ := hx
      have hik : (⟨idx.1, lt_trans idx.2 k.2⟩ : Fin (m + 1)) ≠ k := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      have htot : P.length + Q.length + 2 = B_pre.length + (m + 1) := by
        have hlen_tot := congrArg List.length hC_split
        simp at hlen_tot; omega
      exact hswap ⟨idx.1, lt_trans idx.2 k.2⟩ k hik P Q htot
    have hmove : ‖W (B_pre ++ List.ofFn C) - W ((B_pre ++ [C k]) ++ (L_pre ++ L_post))‖ ≤
        (k.1 : ℝ) * η := by
      have h1 := word_move_left_err_w4 W (C k) B_pre L_pre L_post η hsw_k
      have heq1 : (B_pre ++ L_pre) ++ C k :: L_post = B_pre ++ List.ofFn C := by
        rw [hC_split, List.append_assoc]
      have heq2 : B_pre ++ C k :: (L_pre ++ L_post) = (B_pre ++ [C k]) ++ (L_pre ++ L_post) := by
        simp [List.append_assoc]
      rw [heq1, heq2, hLpre_len] at h1
      exact h1
    -- Construct the induced permutation `σ' : Equiv.Perm (Fin m)` on the remaining `m` elements
    have hne_k : ∀ i : Fin m, σ i.succ ≠ k := fun i h => by
      have := σ.injective h; exact Fin.succ_ne_zero i this
    let f : Fin m → Fin m := fun i =>
      if h : (σ i.succ).1 < k.1 then ⟨(σ i.succ).1, lt_of_lt_of_le h (Nat.lt_succ_iff.mp k.2)⟩
      else ⟨(σ i.succ).1 - 1, by have := (σ i.succ).2; have hne : (σ i.succ).1 ≠ k.1 := fun he => hne_k i (Fin.ext he); omega⟩
    have hf_succ : ∀ i : Fin m, k.succAbove (f i) = σ i.succ := fun i => by
      have hne_val : (σ i.succ).1 ≠ k.1 := fun h => hne_k i (Fin.ext h)
      dsimp [f]
      split_ifs with hlt
      · have hcast : (⟨(σ i.succ).1, lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp k.2)⟩ : Fin m).castSucc < k :=
          Fin.lt_def.mpr hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hcast]
        exact Fin.ext rfl
      · have hle : k ≤ (⟨(σ i.succ).1 - 1, by have := (σ i.succ).2; omega⟩ : Fin m).castSucc :=
          Fin.le_def.mpr (by dsimp; omega)
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
        apply Fin.ext; simp; omega
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h1 := congrArg k.succAbove hij
      rw [hf_succ i, hf_succ j] at h1
      exact Fin.succ_injective _ (σ.injective h1)
    let σ' : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hih := ih (B_pre ++ [C k]) (fun i : Fin m => C (k.succAbove i)) σ'
      (fun i j hij P Q hlen => by
        have hne : k.succAbove i ≠ k.succAbove j := fun h => hij (k.succAbove_right_injective h)
        exact hswap (k.succAbove i) (k.succAbove j) hne P Q (by simp at hlen ⊢; omega))
    have hCσ_eq : B_pre ++ List.ofFn (C ∘ σ) =
        (B_pre ++ [C k]) ++ List.ofFn ((fun i : Fin m => C (k.succAbove i)) ∘ σ') := by
      have hlist : List.ofFn (C ∘ σ) = C k :: List.ofFn ((fun i : Fin m => C (k.succAbove i)) ∘ σ') := by
        rw [List.ofFn_succ]
        congr 1; congr 1; funext i
        change C (σ i.succ) = C (k.succAbove (f i))
        rw [hf_succ i]
      rw [hlist]; simp [List.append_assoc]
    rw [hC_del] at hmove
    rw [hCσ_eq]
    have htri := norm_sub_le_norm_sub_add_norm_sub (W (B_pre ++ List.ofFn C))
      (W ((B_pre ++ [C k]) ++ List.ofFn (fun i : Fin m => C (k.succAbove i))))
      (W ((B_pre ++ [C k]) ++ List.ofFn ((fun i : Fin m => C (k.succAbove i)) ∘ σ')))
    have hnat_ineq : k.1 + m * (m - 1) / 2 ≤ (m + 1) * m / 2 := by
      have hk_le : k.1 ≤ m := by omega
      have h2 : 2 * (m + m * (m - 1) / 2) ≤ (m + 1) * m := by
        cases m with
        | zero => omega
        | succ m' =>
          simp only [Nat.add_sub_cancel]
          have heven : 2 ∣ (m' + 1) * m' := Nat.even_mul_pred_self (m' + 1) |>.two_dvd
          have hdiv := Nat.mul_div_cancel' heven
          rw [mul_add, hdiv]
          have hgoal : 2 * (m' + 1) + (m' + 1) * m' = (m' + 2) * (m' + 1) := by ring
          exact le_of_eq hgoal
      omega
    have hcast_le : (k.1 : ℝ) + ((m * (m - 1) / 2 : ℕ) : ℝ) ≤ (((m + 1) * m / 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat_ineq
    have hmul := mul_le_mul_of_nonneg_right hcast_le hη
    simp only [Nat.add_sub_cancel]
    linarith

/-- Section 5.4 (`P1262–1309`) bipartite degree-`≤ 1` matching dichotomy, arbitrary-position
unmatched bra & ket annihilation (`≤ (r + s - 1) η`), non-identity permutation `σ ∈ S_r`
ket-reordering Wick bound (`≤ (r(r-1)/2 + 2 r² K^r) η`), and dense-domain finite linear
combination norm limit (including unequal particle-number sectors):
1. **Bipartite degree-`≤ 1` matching dichotomy:** yields either a unique matching permutation `σ`
 (with a missing edge for every `τ ≠ σ`; zero one-particle inner product on a missing edge
 remains a spectral input) or an unmatched vertex with a missing edge for every permutation.
2. **Arbitrary-position unmatched bra annihilation:** moving `b` from `L1 ++ b :: L2 ++ L_C`
 past `L2 ++ L_C` to the right vacuum costs at most `(|L2| + |L_C|) η` (bounded word length).
3. **Arbitrary-position unmatched ket annihilation:** moving `c` from `L_B ++ L1 ++ c :: L2`
 past `L_B ++ L1` to the left bra-vacuum costs at most `(|L_B| + |L1|) η` (bounded word length).
4. **Non-identity permutation `σ ∈ S_r` ket-reordering Wick contraction:** reorders `List.ofFn C`
 to `List.ofFn (C ∘ σ)` in `≤ r(r-1)/2` swaps and applies `#75`'s finite-word matched bound,
 giving total error `≤ (r(r-1)/2 + 2 r² K^r) η`.
5. **Dense-domain finite linear combination norm limit:** given every pairwise Gram limit
 `⟨u_a(t), u_b(t)⟩ → ⟨v_a, v_b⟩` along `l` (including unequal particle-number sectors),
 `‖∑ c_a u_a(t)‖ → ‖∑ c_a v_a‖`. -/
theorem sec5_bipartite_matching_perm_reorder_and_dense_cook_norm_proof :
    (∀ {r s : ℕ} (R : Fin r → Fin s → Prop),
       (∀ i j₁ j₂, R i j₁ → R i j₂ → j₁ = j₂) →
       (∀ i₁ i₂ j, R i₁ j → R i₂ j → i₁ = i₂) →
       (∃ (h : r = s) (σ : Equiv.Perm (Fin r)),
         (∀ i : Fin r, R i (Fin.cast h (σ i))) ∧
         (∀ τ : Equiv.Perm (Fin r), τ ≠ σ → ∃ i : Fin r, ¬ R i (Fin.cast h (τ i)))) ∨
       (((∃ i : Fin r, ∀ j : Fin s, ¬ R i j) ∨ (∃ j : Fin s, ∀ i : Fin r, ¬ R i j)) ∧
        (∀ (h : r = s) (τ : Equiv.Perm (Fin r)), ∃ i : Fin r, ¬ R i (Fin.cast h (τ i))))) ∧
    (∀ {α : Type*} (W : List α → ℂ) (b : α) (L1 L2 L_C : List α) (η : ℝ),
       W ((L1 ++ (L2 ++ L_C)) ++ [b]) = 0 →
       (∀ P Q : List α, P.length + Q.length + 2 = L1.length + 1 + L2.length + L_C.length →
         ∀ x ∈ L2 ++ L_C, ‖W (P ++ b :: x :: Q) - W (P ++ x :: b :: Q)‖ ≤ η) →
       ‖W (L1 ++ b :: (L2 ++ L_C))‖ ≤ ((L2.length + L_C.length : ℕ) : ℝ) * η) ∧
    (∀ {α : Type*} (W : List α → ℂ) (c : α) (L_B L1 L2 : List α) (η : ℝ),
       W (c :: ((L_B ++ L1) ++ L2)) = 0 →
       (∀ P Q : List α, P.length + Q.length + 2 = L_B.length + L1.length + 1 + L2.length →
         ∀ x ∈ L_B ++ L1, ‖W (P ++ x :: c :: Q) - W (P ++ c :: x :: Q)‖ ≤ η) →
       ‖W ((L_B ++ L1) ++ c :: L2)‖ ≤ ((L_B.length + L1.length : ℕ) : ℝ) * η) ∧
    (∀ {α : Type*} (W : List α → ℂ) {r : ℕ} (B C : Fin r → α) (val : Fin r → ℂ)
       (σ : Equiv.Perm (Fin r)) (K η : ℝ), 1 ≤ K → 0 ≤ η → W [] = 1 →
       (∀ i : Fin r, ‖val i‖ ≤ K) →
       (∀ i : Fin r, ∀ L : List α, L.length + 2 ≤ 2 * r →
         W (L ++ [B i, C (σ i)]) = val i * W L) →
       (∀ i j : Fin r, i ≠ j → ∀ P Q : List α, P.length + Q.length + 2 ≤ 2 * r →
         ‖W (P ++ B i :: C (σ j) :: Q) - W (P ++ C (σ j) :: B i :: Q)‖ ≤ η) →
       (∀ i j : Fin r, i ≠ j → ∀ P Q : List α, P.length + Q.length + 2 ≤ 2 * r →
         ‖W (P ++ C i :: C j :: Q) - W (P ++ C j :: C i :: Q)‖ ≤ η) →
       ‖W ((List.ofFn B).reverse ++ List.ofFn C) - ∏ i : Fin r, val i‖ ≤
         (((r * (r - 1) / 2 : ℕ) : ℝ) + 2 * (r : ℝ) ^ 2 * K ^ r) * η) ∧
    (∀ {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       [NormedAddCommGroup F] [InnerProductSpace ℂ F]
       {m : ℕ} (c : Fin m → ℂ) (u : Fin m → ℝ → H) (v : Fin m → F) (l : Filter ℝ),
       (∀ a b : Fin m, Filter.Tendsto (fun t => @inner ℂ H _ (u a t) (u b t)) l
         (nhds (@inner ℂ F _ (v a) (v b)))) →
       Filter.Tendsto (fun t => ‖∑ a : Fin m, c a • u a t‖) l (nhds ‖∑ a : Fin m, c a • v a‖)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Bipartite degree ≤ 1 matching dichotomy
    intro r s R hdegL hdegR
    by_cases hall : ∀ i : Fin r, ∃ j : Fin s, R i j
    · choose f hf using hall
      have hf_inj : Function.Injective f := fun i₁ i₂ heq =>
        hdegR i₁ i₂ (f i₁) (hf i₁) (heq ▸ hf i₂)
      by_cases hsurj : Function.Surjective f
      · left
        have hrs : r = s := by
          have hcard := Fintype.card_of_bijective ⟨hf_inj, hsurj⟩
          simpa [Fintype.card_fin] using hcard
        let g : Fin r → Fin r := fun i => Fin.cast hrs.symm (f i)
        have hg_inj : Function.Injective g := fun i₁ i₂ heq =>
          hf_inj (by simpa [g] using congrArg (Fin.cast hrs) heq)
        let σ : Equiv.Perm (Fin r) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
        refine ⟨hrs, σ, fun i => ?_, fun τ hne => ?_⟩
        · have h1 : Fin.cast hrs (σ i) = f i := by simp [σ, g]
          rw [h1]; exact hf i
        · have hex : ∃ i : Fin r, τ i ≠ σ i := by
            by_contra h; push Not at h; exact hne (Equiv.ext h)
          obtain ⟨i, hi⟩ := hex
          refine ⟨i, fun hR => hi ?_⟩
          have h1 : Fin.cast hrs (τ i) = f i := hdegL i _ _ hR (hf i)
          have h2 : Fin.cast hrs (σ i) = f i := by simp [σ, g]
          exact Fin.cast_injective hrs (h1.trans h2.symm)
      · right
        have hex : ∃ j : Fin s, ∀ i : Fin r, f i ≠ j := by
          by_contra h; push Not at h; exact hsurj h
        obtain ⟨j0, hj0⟩ := hex
        have hno : ∀ i : Fin r, ¬ R i j0 := fun i hR => hj0 i (hdegL i _ _ (hf i) hR)
        refine ⟨Or.inr ⟨j0, hno⟩, fun hrs τ => ?_⟩
        let i0 : Fin r := τ.symm (Fin.cast hrs.symm j0)
        refine ⟨i0, ?_⟩
        have h1 : Fin.cast hrs (τ i0) = j0 := by simp [i0]
        rw [h1]; exact hno i0
    · right
      push Not at hall
      obtain ⟨i0, hi0⟩ := hall
      exact ⟨Or.inl ⟨i0, hi0⟩, fun hrs τ => ⟨i0, hi0 (Fin.cast hrs (τ i0))⟩⟩
  · -- Part 2: Arbitrary-position unmatched bra annihilation
    intro α W b L1 L2 L_C η hkill hswap
    have h := word_move_right_err_w4 W b L1 (L2 ++ L_C) [] η
      (fun P Q hlen x hx => hswap P Q (by simp at hlen; omega) x hx)
    rw [List.append_nil, hkill, sub_zero, List.length_append] at h
    exact h
  · -- Part 3: Arbitrary-position unmatched ket annihilation
    intro α W c L_B L1 L2 η hkill hswap
    have h := word_move_left_err_w4 W c [] (L_B ++ L1) L2 η
      (fun P Q hlen x hx => hswap P Q (by simp at hlen; omega) x hx)
    rw [List.nil_append, List.nil_append, hkill, sub_zero, List.length_append] at h
    exact h
  · -- Part 3: Non-identity permutation σ ket-reordering + #75 matched contraction
    intro α W r B C val σ K η hK hη hW0 hval hpair hsw_bc hsw_cc
    let B_rev := (List.ofFn B).reverse
    have hreord := word_perm_reorder_err W r B_rev C σ η hη (fun i j hij P Q hlen =>
      hsw_cc i j hij P Q (by simp [B_rev] at hlen; omega))
    let pairs : List (α × α × ℂ) := List.ofFn fun i : Fin r => (B i, C (σ i), val i)
    have hlen_p : pairs.length = r := by simp [pairs]
    have hmatch := sec5_exact_pair_and_velocity_partition_cook_limit_proof.{0, _}.2.2.1.2 W K η hK hη hW0 pairs
      (fun p hp => by
        rw [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp; exact hval i)
      (fun p hp L hL => by
        rw [List.mem_ofFn] at hp; obtain ⟨i, rfl⟩ := hp
        exact hpair i L (by rw [hlen_p] at hL; exact hL))
      (fun i j hij P Q hlen => by
        have hi' : (⟨i.1, by omega⟩ : Fin r) ≠ ⟨j.1, by omega⟩ := fun h =>
          hij (Fin.ext (by simpa using congrArg Fin.val h))
        simpa [pairs] using hsw_bc ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hi' P Q (by omega))
      (fun i j hij P Q hlen => by
        have hi' : σ ⟨i.1, by omega⟩ ≠ σ ⟨j.1, by omega⟩ := fun h =>
          hij (Fin.ext (by simpa using congrArg Fin.val (σ.injective h)))
        simpa [pairs] using hsw_cc (σ ⟨i.1, by omega⟩) (σ ⟨j.1, by omega⟩) hi' P Q (by omega))
    have hmapB : pairs.map Prod.fst = List.ofFn B := by
      simp [pairs, List.map_ofFn, Function.comp_def]
    have hmapC : pairs.map (fun p => p.2.1) = List.ofFn (C ∘ σ) := by
      simp [pairs, List.map_ofFn, Function.comp_def]
    have hprod : (pairs.map (fun p => p.2.2)).prod = ∏ i : Fin r, val i := by
      simp [pairs, List.map_ofFn, Function.comp_def, List.prod_ofFn]
    rw [hmapB, hmapC, hprod, hlen_p] at hmatch
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (W (B_rev ++ List.ofFn C))
      (W (B_rev ++ List.ofFn (C ∘ σ)))
      (∏ i : Fin r, val i)
    dsimp [B_rev] at hreord htri
    linarith
  · -- Part 4: Dense-domain finite linear combination norm limit
    intro H F _ _ _ _ m c u v l hgram
    have hsq_u : ∀ t : ℝ, ‖∑ a : Fin m, c a • u a t‖ ^ 2 =
        (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ H _ (u a t) (u b t)).re := by
      intro t
      have h1 : ((‖∑ a : Fin m, c a • u a t‖ ^ 2 : ℝ) : ℂ) =
          @inner ℂ H _ (∑ a : Fin m, c a • u a t) (∑ b : Fin m, c b • u b t) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [sum_inner] at h1
      have h2 : (∑ a : Fin m, @inner ℂ H _ (c a • u a t) (∑ b : Fin m, c b • u b t)) =
          ∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ H _ (u a t) (u b t) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [inner_smul_left, inner_smul_right]; simp only [Complex.star_def]; ring
      rw [h2] at h1
      simpa only [Complex.ofReal_re] using congrArg Complex.re h1
    have hsq_v : ‖∑ a : Fin m, c a • v a‖ ^ 2 =
        (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ F _ (v a) (v b)).re := by
      have h1 : ((‖∑ a : Fin m, c a • v a‖ ^ 2 : ℝ) : ℂ) =
          @inner ℂ F _ (∑ a : Fin m, c a • v a) (∑ b : Fin m, c b • v b) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [sum_inner] at h1
      have h2 : (∑ a : Fin m, @inner ℂ F _ (c a • v a) (∑ b : Fin m, c b • v b)) =
          ∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ F _ (v a) (v b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [inner_smul_left, inner_smul_right]; simp only [Complex.star_def]; ring
      rw [h2] at h1
      simpa only [Complex.ofReal_re] using congrArg Complex.re h1
    have hsum_lim : Filter.Tendsto
        (fun t => ∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ H _ (u a t) (u b t)) l
        (nhds (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ F _ (v a) (v b))) :=
      tendsto_finsetSum Finset.univ fun a _ =>
        tendsto_finsetSum Finset.univ fun b _ =>
          (hgram a b).const_mul (star (c a) * c b)
    have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
    have hrt_lim := Real.continuous_sqrt.continuousAt.tendsto.comp hre_lim
    rw [← hsq_v, Real.sqrt_sq (norm_nonneg _)] at hrt_lim
    refine hrt_lim.congr fun t => ?_
    change Real.sqrt ((∑ a : Fin m, ∑ b : Fin m,
      star (c a) * c b * @inner ℂ H _ (u a t) (u b t)).re) = ‖∑ a : Fin m, c a • u a t‖
    rw [← hsq_u t, Real.sqrt_sq (norm_nonneg _)]

/-! ### Candidate #85: Section 5.1 2D AM-GM Spatial Kernel Integrability & Slab `L^{2j}` Bound -/

private lemma integrableOn_abs_rpow_Icc (Δ L : ℝ) (_hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hL : 0 < L) :
    MeasureTheory.IntegrableOn (fun u : ℝ => |u| ^ (-Δ)) (Set.Icc (-L) L) MeasureTheory.volume ∧
    (∫ u in Set.Icc (-L) L, |u| ^ (-Δ)) = 2 * L ^ (1 - Δ) / (1 - Δ) := by
  have hm1 : (-1 : ℝ) < -Δ := by linarith
  have h1mΔ : (0 : ℝ) < 1 - Δ := by linarith
  -- Right half `(0, L]`
  have hint_pos_ii : IntervalIntegrable (fun u : ℝ => u ^ (-Δ)) MeasureTheory.volume 0 L :=
    intervalIntegral.intervalIntegrable_rpow' hm1
  have hint_pos : MeasureTheory.IntegrableOn (fun u : ℝ => |u| ^ (-Δ)) (Set.Ioc 0 L)
      MeasureTheory.volume := by
    have hraw := (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hint_pos_ii
    refine hraw.congr_fun (fun u hu => ?_) measurableSet_Ioc
    rw [abs_of_pos hu.1]
  have hval_pos : (∫ u in Set.Ioc 0 L, |u| ^ (-Δ)) = L ^ (1 - Δ) / (1 - Δ) := by
    have hcongr : (∫ u in Set.Ioc 0 L, |u| ^ (-Δ)) = ∫ u in Set.Ioc 0 L, u ^ (-Δ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [abs_of_pos hu.1]
    rw [hcongr, ← intervalIntegral.integral_of_le hL.le, integral_rpow (Or.inl hm1)]
    have hexp : -Δ + 1 = 1 - Δ := by ring
    rw [hexp, Real.zero_rpow h1mΔ.ne', sub_zero]
  -- Left half `(-L, 0]` via `IntervalIntegrable.iff_comp_neg`
  have hint_neg : MeasureTheory.IntegrableOn (fun u : ℝ => |u| ^ (-Δ)) (Set.Ioc (-L) 0)
      MeasureTheory.volume := by
    have h1 : IntervalIntegrable (fun u : ℝ => (-u) ^ (-Δ)) MeasureTheory.volume (-L) 0 := by
      rw [IntervalIntegrable.iff_comp_neg]
      simpa [neg_zero, neg_neg] using
        (intervalIntegral.intervalIntegrable_rpow' (a := L) (b := 0) hm1 :
          IntervalIntegrable (fun u : ℝ => u ^ (-Δ)) MeasureTheory.volume L 0)
    have hcomp := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -L ≤ 0)).mp h1
    refine hcomp.congr_fun (fun u hu => ?_) measurableSet_Ioc
    rw [abs_of_nonpos hu.2]
  have hval_neg : (∫ u in Set.Ioc (-L) 0, |u| ^ (-Δ)) = L ^ (1 - Δ) / (1 - Δ) := by
    have hcongr : (∫ u in Set.Ioc (-L) 0, |u| ^ (-Δ)) = ∫ u in Set.Ioc (-L) 0, (-u) ^ (-Δ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [abs_of_nonpos hu.2]
    rw [hcongr, ← intervalIntegral.integral_of_le (by linarith : -L ≤ 0),
      intervalIntegral.integral_comp_neg (fun u : ℝ => u ^ (-Δ)), neg_zero, neg_neg,
      integral_rpow (Or.inl hm1)]
    have hexp : -Δ + 1 = 1 - Δ := by ring
    rw [hexp, Real.zero_rpow h1mΔ.ne', sub_zero]
  have hunion : Set.Ioc (-L) L = Set.Ioc (-L) 0 ∪ Set.Ioc 0 L :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith) hL.le).symm
  have hdisj : Disjoint (Set.Ioc (-L) 0) (Set.Ioc 0 L) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hint_ioc : MeasureTheory.IntegrableOn (fun u : ℝ => |u| ^ (-Δ)) (Set.Ioc (-L) L)
      MeasureTheory.volume := by
    rw [hunion]; exact hint_neg.union hint_pos
  have hval_ioc : (∫ u in Set.Ioc (-L) L, |u| ^ (-Δ)) = 2 * L ^ (1 - Δ) / (1 - Δ) := by
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint_neg hint_pos,
      hval_neg, hval_pos]
    ring
  refine ⟨(MeasureTheory.integrableOn_congr_set_ae MeasureTheory.Ioc_ae_eq_Icc).mp hint_ioc, ?_⟩
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, hval_ioc]

private lemma integrableOn_abs_sub_rpow_Icc (Δ R y : ℝ) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hR : 0 < R) (hy : y ∈ Set.Icc (-R) R) :
    MeasureTheory.IntegrableOn (fun x : ℝ => |x - y| ^ (-Δ)) (Set.Icc (-R) R) MeasureTheory.volume ∧
    (∫ x in Set.Icc (-R) R, |x - y| ^ (-Δ)) ≤ 2 * (2 * R) ^ (1 - Δ) / (1 - Δ) := by
  obtain ⟨hint_2R, hval_2R⟩ := integrableOn_abs_rpow_Icc Δ (2 * R) hΔ0 hΔ1 (by linarith)
  have hsub : (fun x : ℝ => x - y) '' Set.Icc (-R) R ⊆ Set.Icc (-(2 * R)) (2 * R) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hpre : Set.Icc (-R) R ⊆ (fun x : ℝ => x - y) ⁻¹' Set.Icc (-(2 * R)) (2 * R) :=
    fun x hx => ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hmp : MeasureTheory.MeasurePreserving (fun x : ℝ => x - y)
      MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_sub_right MeasureTheory.volume y
  have hint_pre : MeasureTheory.IntegrableOn (fun x : ℝ => |x - y| ^ (-Δ))
      ((fun x : ℝ => x - y) ⁻¹' Set.Icc (-(2 * R)) (2 * R)) MeasureTheory.volume := by
    have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.subRight y).measurableEmbedding).mpr hint_2R
    exact hcomp
  have hint_R : MeasureTheory.IntegrableOn (fun x : ℝ => |x - y| ^ (-Δ)) (Set.Icc (-R) R)
      MeasureTheory.volume := hint_pre.mono_set hpre
  refine ⟨hint_R, ?_⟩
  have hmono : (∫ x in Set.Icc (-R) R, |x - y| ^ (-Δ)) ≤
      ∫ x in ((fun x : ℝ => x - y) ⁻¹' Set.Icc (-(2 * R)) (2 * R)), |x - y| ^ (-Δ) :=
    MeasureTheory.setIntegral_mono_set hint_pre
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
      (Filter.Eventually.of_forall hpre)
  have hchg : (∫ x in ((fun x : ℝ => x - y) ⁻¹' Set.Icc (-(2 * R)) (2 * R)), |x - y| ^ (-Δ)) =
      ∫ u in Set.Icc (-(2 * R)) (2 * R), |u| ^ (-Δ) :=
    hmp.setIntegral_preimage_emb (MeasurableEquiv.subRight y).measurableEmbedding
      (fun u : ℝ => |u| ^ (-Δ)) (Set.Icc (-(2 * R)) (2 * R))
  rw [hchg, hval_2R] at hmono
  exact hmono

private lemma am_gm_rpow_le (Δ a b : ℝ) (hΔ0 : 0 < Δ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a ^ 2 + b ^ 2) ^ (-Δ) ≤ |a| ^ (-Δ) * |b| ^ (-Δ) := by
  have hab_pos : 0 < |a| * |b| := mul_pos (abs_pos.mpr ha) (abs_pos.mpr hb)
  have hsq : |a| * |b| ≤ a ^ 2 + b ^ 2 := by
    have h0 : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
    have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith
  calc (a ^ 2 + b ^ 2) ^ (-Δ)
      ≤ (|a| * |b|) ^ (-Δ) := Real.rpow_le_rpow_of_nonpos hab_pos hsq (by linarith)
    _ = |a| ^ (-Δ) * |b| ^ (-Δ) := Real.mul_rpow (abs_nonneg a) (abs_nonneg b)

private lemma null_coord_lines_ae (y : ℝ × ℝ) :
    ∀ᵐ x : ℝ × ℝ ∂MeasureTheory.volume, x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
  rw [MeasureTheory.ae_iff]
  have hsub : {x : ℝ × ℝ | ¬ (x.1 ≠ y.1 ∧ x.2 ≠ y.2)} ⊆
      ({y.1} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {y.2}) := by
    rintro ⟨x1, x2⟩ hx
    simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hx
    rcases hx with rfl | rfl
    · exact Or.inl ⟨rfl, trivial⟩
    · exact Or.inr ⟨trivial, rfl⟩
  refine MeasureTheory.measure_mono_null hsub ?_
  rw [MeasureTheory.measure_union_null_iff]
  constructor
  · rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_singleton, zero_mul]
  · rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_singleton, mul_zero]

/-- Section 5.1 (`P914–921, P998–1013`) 2D AM-GM spatial kernel integrability (zero angular
integral), 3D Euclidean slab `L²` double-integral bound, and conditional `L^{2j}` moment
estimate (supporting both centered `mean_sq = 0` and noncentered Eq. `(5.1)` mean term):
1. **1D singular power integral & shift bound (`0 < Δ < 1`):** for `y ∈ [-R, R]`,
 `x ↦ |x - y|^{-Δ}` is integrable on `[-R, R]` with integral `≤ 2 (2R)^{1 - Δ} / (1 - Δ)`.
2. **2D spatial kernel integrability on `Q_R = [-R, R]²` via AM-GM factorization:**
 off the two Lebesgue-null coordinate lines `x₁ = y₁`, `x₂ = y₂`,
 `((x₁ - y₁)² + (x₂ - y₂)²)^{-Δ} ≤ |x₁ - y₁|^{-Δ} |x₂ - y₂|^{-Δ}`, so any nonnegative
 measurable kernel `K` dominated by `C ((x₁ - y₁)² + (x₂ - y₂)²)^{-Δ}` on `Q_R` is
 integrable on `Q_R` with `∫_{Q_R} K ≤ C (2 (2R)^{1 - Δ} / (1 - Δ))²`.
3. **3D Euclidean slab `L²` double-integral & conditional `L^{2j}` moment estimate:**
 unconditionally on `S = [a, b] × [-R, R]²` (`a ≤ b`, `R > 0`), for `|f| ≤ M_f` and
 `0 ≤ G(p, q) ≤ C ‖p - q‖^{-2Δ}` off `p.2.1 = q.2.1 ∨ p.2.2 = q.2.2`, every inner integral is
 bounded by `M_f² C (b - a) (2 (2R)^{1 - Δ} / (1 - Δ))²`, and the double integral `I₂` is
 bounded by `M_f² C (b - a)² (4 R²) (2 (2R)^{1 - Δ} / (1 - Δ))²`. Conditionally, any
 `2j`-moment obeying `μ_{2j} ≤ C_j (I₂ + mean_sq)^j` (`mean_sq ≥ 0` carrying the noncentered
 Eq. `(5.1)` mean term, or `mean_sq = 0` when centered) inherits the explicit uniform bound. -/
theorem sec5_2d_spatial_kernel_integrable_and_slab_L2j :
    (∀ (Δ R y : ℝ), 0 < Δ → Δ < 1 → 0 < R → y ∈ Set.Icc (-R) R →
       MeasureTheory.IntegrableOn (fun x : ℝ => |x - y| ^ (-Δ)) (Set.Icc (-R) R)
         MeasureTheory.volume ∧
       (∫ x in Set.Icc (-R) R, |x - y| ^ (-Δ)) ≤ 2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ∧
    (∀ (Δ R C : ℝ) (y : ℝ × ℝ) (K : ℝ × ℝ → ℝ),
       0 < Δ → Δ < 1 → 0 < R → 0 ≤ C →
       y ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R →
       MeasureTheory.AEStronglyMeasurable K
         (MeasureTheory.volume.restrict (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) →
       (∀ x ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R, 0 ≤ K x) →
       (∀ x ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R, x.1 ≠ y.1 → x.2 ≠ y.2 →
         K x ≤ C * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) ^ (-Δ)) →
       MeasureTheory.IntegrableOn K (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) MeasureTheory.volume ∧
       (∫ x in Set.Icc (-R) R ×ˢ Set.Icc (-R) R, K x) ≤
         C * (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2) ∧
    (∀ (Δ R a b C M_f : ℝ) (f : ℝ × (ℝ × ℝ) → ℝ)
       (G : (ℝ × (ℝ × ℝ)) → (ℝ × (ℝ × ℝ)) → ℝ),
       0 < Δ → Δ < 1 → 0 < R → a ≤ b → 0 ≤ C → 0 ≤ M_f →
       let Q_R : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
       let S : Set (ℝ × (ℝ × ℝ)) := Set.Icc a b ×ˢ Q_R
       (∀ p ∈ S, |f p| ≤ M_f) →
       (∀ q ∈ S, MeasureTheory.AEStronglyMeasurable (fun p => |f p| * |f q| * G p q)
         (MeasureTheory.volume.restrict S)) →
       (∀ q ∈ S, ∀ p ∈ S, 0 ≤ G p q) →
       (∀ q ∈ S, ∀ p ∈ S, p.2.1 ≠ q.2.1 → p.2.2 ≠ q.2.2 →
         G p q ≤ C * ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2) ^ (-Δ)) →
       (∀ q ∈ S,
         MeasureTheory.IntegrableOn (fun p => |f p| * |f q| * G p q) S MeasureTheory.volume ∧
         (∫ p in S, |f p| * |f q| * G p q) ≤
           M_f ^ 2 * C * (b - a) * (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2) ∧
       (MeasureTheory.AEStronglyMeasurable
         (fun q => ∫ p in S, |f p| * |f q| * G p q) (MeasureTheory.volume.restrict S) →
         (∫ q in S, ∫ p in S, |f p| * |f q| * G p q) ≤
           M_f ^ 2 * C * (b - a) ^ 2 * (4 * R ^ 2) * (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2 ∧
         ∀ (j : ℕ) (C_j mean_sq μ2j : ℝ), 0 ≤ C_j → 0 ≤ mean_sq →
           μ2j ≤ C_j * ((∫ q in S, ∫ p in S, |f p| * |f q| * G p q) + mean_sq) ^ j →
           μ2j ≤ C_j * (M_f ^ 2 * C * (b - a) ^ 2 * (4 * R ^ 2) *
             (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2 + mean_sq) ^ j)) := by
  refine ⟨fun Δ R y hΔ0 hΔ1 hR hy => integrableOn_abs_sub_rpow_Icc Δ R y hΔ0 hΔ1 hR hy, ?_, ?_⟩
  · -- Part 2: 2D spatial kernel integrability via AM-GM factorization
    intro Δ R C y K hΔ0 hΔ1 hR hC hy hK_meas hK_nn hK_dom
    let I := Set.Icc (-R) R
    let Q := I ×ˢ I
    obtain ⟨h1_int, h1_le⟩ := integrableOn_abs_sub_rpow_Icc Δ R y.1 hΔ0 hΔ1 hR hy.1
    obtain ⟨h2_int, h2_le⟩ := integrableOn_abs_sub_rpow_Icc Δ R y.2 hΔ0 hΔ1 hR hy.2
    let Maj : ℝ × ℝ → ℝ := fun x => C * (|x.1 - y.1| ^ (-Δ) * |x.2 - y.2| ^ (-Δ))
    have hMaj_int : MeasureTheory.IntegrableOn Maj Q MeasureTheory.volume := by
      unfold MeasureTheory.IntegrableOn
      rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict I I]
      have hprod : MeasureTheory.Integrable (fun x : ℝ × ℝ => |x.1 - y.1| ^ (-Δ) * |x.2 - y.2| ^ (-Δ))
          ((MeasureTheory.volume.restrict I).prod (MeasureTheory.volume.restrict I)) :=
        h1_int.smul_prod h2_int
      exact hprod.const_mul C
    have hae_le : ∀ᵐ x ∂MeasureTheory.volume.restrict Q, K x ≤ Maj x := by
      have hae_Q : ∀ᵐ x ∂MeasureTheory.volume.restrict Q, x ∈ Q :=
        MeasureTheory.ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
      have hae_ne : ∀ᵐ x ∂MeasureTheory.volume.restrict Q, x.1 ≠ y.1 ∧ x.2 ≠ y.2 :=
        MeasureTheory.ae_restrict_of_ae (null_coord_lines_ae y)
      filter_upwards [hae_Q, hae_ne] with x hx ⟨hx1, hx2⟩
      have h1 := hK_dom x hx hx1 hx2
      have h2 := am_gm_rpow_le Δ (x.1 - y.1) (x.2 - y.2) hΔ0 (sub_ne_zero.mpr hx1) (sub_ne_zero.mpr hx2)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC)
    have hae_norm : ∀ᵐ x ∂MeasureTheory.volume.restrict Q, ‖K x‖ ≤ Maj x := by
      have hae_Q : ∀ᵐ x ∂MeasureTheory.volume.restrict Q, x ∈ Q :=
        MeasureTheory.ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
      filter_upwards [hae_Q, hae_le] with x hx hle
      rw [Real.norm_of_nonneg (hK_nn x hx)]
      exact hle
    have hK_int : MeasureTheory.IntegrableOn K Q MeasureTheory.volume :=
      hMaj_int.mono' hK_meas hae_norm
    refine ⟨hK_int, ?_⟩
    have hMaj_val : (∫ x in Q, Maj x) =
        C * ((∫ x₁ in I, |x₁ - y.1| ^ (-Δ)) * (∫ x₂ in I, |x₂ - y.2| ^ (-Δ))) := by
      dsimp [Maj, Q]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.setIntegral_prod_mul (fun x₁ : ℝ => |x₁ - y.1| ^ (-Δ))
          (fun x₂ : ℝ => |x₂ - y.2| ^ (-Δ)) I I]
    have h1_nn : 0 ≤ ∫ x₁ in I, |x₁ - y.1| ^ (-Δ) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ =>
        Real.rpow_nonneg (abs_nonneg _) _
    have h2_nn : 0 ≤ ∫ x₂ in I, |x₂ - y.2| ^ (-Δ) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ =>
        Real.rpow_nonneg (abs_nonneg _) _
    have hprod_le : (∫ x₁ in I, |x₁ - y.1| ^ (-Δ)) * (∫ x₂ in I, |x₂ - y.2| ^ (-Δ)) ≤
        (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2 := by
      rw [sq]
      exact mul_le_mul h1_le h2_le h2_nn (le_trans h1_nn h1_le)
    calc (∫ x in Q, K x)
        ≤ ∫ x in Q, Maj x := MeasureTheory.integral_mono_ae hK_int hMaj_int hae_le
      _ = C * ((∫ x₁ in I, |x₁ - y.1| ^ (-Δ)) * (∫ x₂ in I, |x₂ - y.2| ^ (-Δ))) := hMaj_val
      _ ≤ C * (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2 := mul_le_mul_of_nonneg_left hprod_le hC
  · -- Part 3: 3D Euclidean slab L² double-integral & L^{2j} moment dominance
    intro Δ R a b C M_f f G hΔ0 hΔ1 hR hab hC hMf Q_R S hf_bd hmeas hG_nn hG_dom
    have hinner : ∀ q ∈ S,
        MeasureTheory.IntegrableOn (fun p => |f p| * |f q| * G p q) S MeasureTheory.volume ∧
        (∫ p in S, |f p| * |f q| * G p q) ≤
          M_f ^ 2 * C * (b - a) * (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2 := by
      intro q hq
      let I_t := Set.Icc a b
      let I_x := Set.Icc (-R) R
      obtain ⟨h1_int, h1_le⟩ := integrableOn_abs_sub_rpow_Icc Δ R q.2.1 hΔ0 hΔ1 hR hq.2.1
      obtain ⟨h2_int, h2_le⟩ := integrableOn_abs_sub_rpow_Icc Δ R q.2.2 hΔ0 hΔ1 hR hq.2.2
      let Maj_x : ℝ × ℝ → ℝ := fun x => |x.1 - q.2.1| ^ (-Δ) * |x.2 - q.2.2| ^ (-Δ)
      have hMaj_x_int : MeasureTheory.IntegrableOn Maj_x Q_R MeasureTheory.volume := by
        unfold MeasureTheory.IntegrableOn
        rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict I_x I_x]
        exact h1_int.smul_prod h2_int
      let Maj_S : ℝ × (ℝ × ℝ) → ℝ := fun p => (M_f ^ 2 * C) * ((1 : ℝ) * Maj_x p.2)
      have h1_t_int : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) I_t MeasureTheory.volume :=
        MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      have hMaj_S_int : MeasureTheory.IntegrableOn Maj_S S MeasureTheory.volume := by
        unfold MeasureTheory.IntegrableOn
        rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict I_t Q_R]
        exact (h1_t_int.smul_prod hMaj_x_int).const_mul (M_f ^ 2 * C)
      have hae_ne_S : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂MeasureTheory.volume, p.2.1 ≠ q.2.1 ∧ p.2.2 ≠ q.2.2 := by
        rw [MeasureTheory.ae_iff]
        have hsub : {p : ℝ × (ℝ × ℝ) | ¬ (p.2.1 ≠ q.2.1 ∧ p.2.2 ≠ q.2.2)} =
            Set.univ ×ˢ {x : ℝ × ℝ | ¬ (x.1 ≠ q.2.1 ∧ x.2 ≠ q.2.2)} := by
          ext ⟨t, x⟩; simp
        rw [hsub, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
        have hnull : MeasureTheory.volume {x : ℝ × ℝ | ¬ (x.1 ≠ q.2.1 ∧ x.2 ≠ q.2.2)} = 0 :=
          MeasureTheory.ae_iff.mp (null_coord_lines_ae q.2)
        rw [hnull, mul_zero]
      have hae_le : ∀ᵐ p ∂MeasureTheory.volume.restrict S, |f p| * |f q| * G p q ≤ Maj_S p := by
        have hae_S : ∀ᵐ p ∂MeasureTheory.volume.restrict S, p ∈ S :=
          MeasureTheory.ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
        filter_upwards [hae_S, MeasureTheory.ae_restrict_of_ae hae_ne_S] with p hp ⟨hp1, hp2⟩
        have hG1 := hG_dom q hq p hp hp1 hp2
        have hxy_pos : 0 < (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2 :=
          add_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hp1)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hp2))
        have hdrop_t : ((p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2) ^ (-Δ) ≤
            ((p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2) ^ (-Δ) :=
          Real.rpow_le_rpow_of_nonpos hxy_pos (by linarith [sq_nonneg (p.1 - q.1)]) (by linarith)
        have hamgm := am_gm_rpow_le Δ (p.2.1 - q.2.1) (p.2.2 - q.2.2) hΔ0
          (sub_ne_zero.mpr hp1) (sub_ne_zero.mpr hp2)
        have hG_bd : G p q ≤ C * Maj_x p.2 :=
          le_trans hG1 (mul_le_mul_of_nonneg_left (le_trans hdrop_t hamgm) hC)
        have hff : |f p| * |f q| ≤ M_f ^ 2 := by
          rw [sq]
          exact mul_le_mul (hf_bd p hp) (hf_bd q hq) (abs_nonneg _) hMf
        have hMaj_nn : 0 ≤ C * Maj_x p.2 :=
          mul_nonneg hC (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
        dsimp [Maj_S]
        calc |f p| * |f q| * G p q
            ≤ M_f ^ 2 * (C * Maj_x p.2) := mul_le_mul hff hG_bd (hG_nn q hq p hp) (sq_nonneg M_f)
          _ = M_f ^ 2 * C * (1 * Maj_x p.2) := by ring
      have hae_norm : ∀ᵐ p ∂MeasureTheory.volume.restrict S, ‖|f p| * |f q| * G p q‖ ≤ Maj_S p := by
        have hae_S : ∀ᵐ p ∂MeasureTheory.volume.restrict S, p ∈ S :=
          MeasureTheory.ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
        filter_upwards [hae_S, hae_le] with p hp hle
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hG_nn q hq p hp))]
        exact hle
      have hint_q : MeasureTheory.IntegrableOn (fun p => |f p| * |f q| * G p q) S MeasureTheory.volume :=
        hMaj_S_int.mono' (hmeas q hq) hae_norm
      refine ⟨hint_q, ?_⟩
      have hMaj_S_val : (∫ p in S, Maj_S p) =
          (M_f ^ 2 * C) * ((b - a) * ((∫ x₁ in I_x, |x₁ - q.2.1| ^ (-Δ)) * (∫ x₂ in I_x, |x₂ - q.2.2| ^ (-Δ)))) := by
        dsimp [Maj_S]
        rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.volume_eq_prod,
          MeasureTheory.setIntegral_prod_mul (fun _ : ℝ => (1 : ℝ)) Maj_x I_t Q_R]
        have hI_t : (∫ _ in I_t, (1 : ℝ)) = b - a := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
            MeasureTheory.Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
        have hQ_R : (∫ x in Q_R, Maj_x x) =
            (∫ x₁ in I_x, |x₁ - q.2.1| ^ (-Δ)) * (∫ x₂ in I_x, |x₂ - q.2.2| ^ (-Δ)) := by
          dsimp [Maj_x, Q_R, I_x]
          rw [MeasureTheory.Measure.volume_eq_prod,
            MeasureTheory.setIntegral_prod_mul (fun x₁ : ℝ => |x₁ - q.2.1| ^ (-Δ))
              (fun x₂ : ℝ => |x₂ - q.2.2| ^ (-Δ)) (Set.Icc (-R) R) (Set.Icc (-R) R)]
        rw [hI_t, hQ_R]
      have h1_nn : 0 ≤ ∫ x₁ in I_x, |x₁ - q.2.1| ^ (-Δ) :=
        MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
      have h2_nn : 0 ≤ ∫ x₂ in I_x, |x₂ - q.2.2| ^ (-Δ) :=
        MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
      have hprod_le : (∫ x₁ in I_x, |x₁ - q.2.1| ^ (-Δ)) * (∫ x₂ in I_x, |x₂ - q.2.2| ^ (-Δ)) ≤
          (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2 := by
        rw [sq]; exact mul_le_mul h1_le h2_le h2_nn (le_trans h1_nn h1_le)
      calc (∫ p in S, |f p| * |f q| * G p q)
          ≤ ∫ p in S, Maj_S p := MeasureTheory.integral_mono_ae hint_q hMaj_S_int hae_le
        _ = M_f ^ 2 * C * ((b - a) * ((∫ x₁ in I_x, |x₁ - q.2.1| ^ (-Δ)) * (∫ x₂ in I_x, |x₂ - q.2.2| ^ (-Δ)))) := hMaj_S_val
        _ ≤ M_f ^ 2 * C * ((b - a) * (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le (sub_nonneg.mpr hab)) (by positivity)
        _ = M_f ^ 2 * C * (b - a) * (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2 := by ring
    refine ⟨hinner, fun houter_meas => ?_⟩
    set B_in : ℝ := M_f ^ 2 * C * (b - a) * (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2
    have hvol_S : MeasureTheory.volume S = ENNReal.ofReal ((b - a) * (4 * R ^ 2)) := by
      dsimp [S, Q_R]
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
        MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
        Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]
      congr 1; ring
    have hS_fin : MeasureTheory.volume S ≠ ⊤ := by rw [hvol_S]; exact ENNReal.ofReal_ne_top
    have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ × (ℝ × ℝ) => B_in) S MeasureTheory.volume :=
      MeasureTheory.integrableOn_const hS_fin
    have houter_nn : ∀ q ∈ S, 0 ≤ ∫ p in S, |f p| * |f q| * G p q := fun q hq =>
      MeasureTheory.setIntegral_nonneg (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
        fun p hp => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hG_nn q hq p hp)
    have houter_int : MeasureTheory.IntegrableOn (fun q => ∫ p in S, |f p| * |f q| * G p q) S
        MeasureTheory.volume := by
      refine hconst_int.mono' houter_meas ?_
      filter_upwards [MeasureTheory.ae_restrict_mem
        (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))] with q hq
      rw [Real.norm_of_nonneg (houter_nn q hq)]
      exact (hinner q hq).2
    have hdouble_nn : 0 ≤ ∫ q in S, ∫ p in S, |f p| * |f q| * G p q :=
      MeasureTheory.setIntegral_nonneg
        (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)) houter_nn
    have hdouble_le : (∫ q in S, ∫ p in S, |f p| * |f q| * G p q) ≤
        M_f ^ 2 * C * (b - a) ^ 2 * (4 * R ^ 2) * (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2 := by
      have h1 : (∫ q in S, ∫ p in S, |f p| * |f q| * G p q) ≤ ∫ _ in S, B_in :=
        MeasureTheory.setIntegral_mono_on houter_int hconst_int
          (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
          fun q hq => (hinner q hq).2
      have h2 : (∫ _ in S, B_in) = (MeasureTheory.volume S).toReal * B_in := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real]
      rw [h2, hvol_S, ENNReal.toReal_ofReal (by positivity)] at h1
      calc (∫ q in S, ∫ p in S, |f p| * |f q| * G p q)
          ≤ (b - a) * (4 * R ^ 2) * B_in := h1
        _ = M_f ^ 2 * C * (b - a) ^ 2 * (4 * R ^ 2) * (2 * (2 * R) ^ (1 - Δ) / (1 - Δ)) ^ 2 := by
            dsimp [B_in]; ring
    refine ⟨hdouble_le, fun j C_j mean_sq μ2j hCj hmsq hμ => ?_⟩
    exact le_trans hμ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg hdouble_nn hmsq) (add_le_add hdouble_le le_rfl) j) hCj)

end IsingStableParticles.Proofs
