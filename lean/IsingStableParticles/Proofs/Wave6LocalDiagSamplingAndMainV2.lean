-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.BulkExterior
public import IsingStableParticles.Proofs.FiniteIsing
public import IsingStableParticles.Proofs.TorusTransfer
public import IsingStableParticles.Proofs.TorusCounting
public import IsingStableParticles.Proofs.SpectralApplication
public import IsingStableParticles.Proofs.SpectralScattering
public import IsingStableParticles.Proofs.Wave2FiniteIsingBridge
public import IsingStableParticles.Proofs.Wave3RowTransfer
public import IsingStableParticles.Proofs.Wave3PrefixAndUnification
public import IsingStableParticles.Proofs.Wave3Unification
public import IsingStableParticles.Proofs.Wave4BulkAndKL
public import IsingStableParticles.Proofs.Wave4ScatteringAndOS
public import IsingStableParticles.Proofs.Wave5TorusRPAndMainBridge

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators Matrix
open Filter Topology

/-! ### #91: Local Unpinned Midpoint + Small-Cube DLR → `hfinite_box_4_2` -/

/-- Prefix cancellation for conditional expectations on `pinnedPrefixModel M C τC`:
if `U ⊆ Int`, `Int, S, C` are pairwise disjoint, `S` separates `Int` from `V \ (Int ∪ S)` in `M.J`,
and `f` depends only on `U`, then for every boundary configuration `b : SpinConfig S`,
`(pinnedPrefixModel M C τC).condExpect S b f = M.condExpect S b f`. -/
private lemma pinnedPrefixModel_condExpect_cancel {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (C U Int S : Finset V) (τC : SpinConfig C)
    (hU_sub : U ⊆ Int) (hIS : Disjoint Int S) (hIC : Disjoint Int C) (hSC : Disjoint S C)
    (hsep : ∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ S → M.J x y = 0)
    (f : SpinConfig V → ℝ)
    (hf_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ U, σ₁ v = σ₂ v) → f σ₁ = f σ₂)
    (b : SpinConfig S) :
    (pinnedPrefixModel M C τC).condExpect S b f = M.condExpect S b f := by
  let Mstar := pinnedPrefixModel M C τC
  let indS : SpinConfig V → ℝ := fun σ => if ∀ v : S, σ v.1 = b v then 1 else 0
  have hindS_free : ∀ σ₁ σ₂ : SpinConfig V, (∀ v, v ∉ C → σ₁ v = σ₂ v) → indS σ₁ = indS σ₂ := by
    intro σ₁ σ₂ h
    dsimp [indS]
    have hiff : (∀ v : S, σ₁ v.1 = b v) ↔ (∀ v : S, σ₂ v.1 = b v) :=
      ⟨fun h1 v => by rw [← h v.1 (Finset.disjoint_left.mp hSC v.2)]; exact h1 v,
       fun h2 v => by rw [h v.1 (Finset.disjoint_left.mp hSC v.2)]; exact h2 v⟩
    by_cases h1 : ∀ v : S, σ₁ v.1 = b v
    · simp only [h1, hiff.mp h1]
    · simp only [h1, mt hiff.mpr h1]
  have hf_free : ∀ σ₁ σ₂ : SpinConfig V, (∀ v, v ∉ C → σ₁ v = σ₂ v) →
      indS σ₁ * f σ₁ = indS σ₂ * f σ₂ := by
    intro σ₁ σ₂ h
    have h1 := hindS_free σ₁ σ₂ h
    have h2 : f σ₁ = f σ₂ := hf_loc σ₁ σ₂ fun v hv =>
      h v (Finset.disjoint_left.mp hIC (hU_sub hv))
    rw [h1, h2]
  have hnum_eq := pinnedPrefixModel_expect_eq M C τC (fun σ => indS σ * f σ) hf_free
  have hden_eq := pinnedPrefixModel_expect_eq M C τC indS hindS_free
  -- Express `Mstar.condExpect S b f` as `Mstar.expect (indS * f) / Mstar.expect indS`
  have hMstar_part_pos : 0 < Mstar.partFn :=
    Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  have hMstar_S_pos : 0 < ∑ σ ∈ pinConfigs S b, Mstar.weight σ := by
    have hne : (pinConfigs S b).Nonempty := by
      refine ⟨fun v => if hv : v ∈ S then b ⟨v, hv⟩ else false, ?_⟩
      simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v; simp [v.2]
    exact Finset.sum_pos (fun σ _ => Real.exp_pos _) hne
  have hLHS : Mstar.condExpect S b f = Mstar.expect (fun σ => indS σ * f σ) / Mstar.expect indS := by
    unfold FiniteIsingModel.condExpect FiniteIsingModel.expect FiniteIsingModel.prob
    have hn : (∑ σ : SpinConfig V, Mstar.weight σ / Mstar.partFn * (indS σ * f σ)) =
        (∑ σ ∈ pinConfigs S b, Mstar.weight σ * f σ) / Mstar.partFn := by
      rw [Finset.sum_div, pinConfigs, Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp [indS]; split_ifs <;> ring
    have hd : (∑ σ : SpinConfig V, Mstar.weight σ / Mstar.partFn * indS σ) =
        (∑ σ ∈ pinConfigs S b, Mstar.weight σ) / Mstar.partFn := by
      rw [Finset.sum_div, pinConfigs, Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp [indS]; split_ifs <;> ring
    rw [hn, hd, div_div_div_cancel_right₀ hMstar_part_pos.ne']
  -- Express `M.condExpect C τC (indS * f) / M.condExpect C τC indS` as `M.condExpect (S ∪ C) τSC f`
  let τSC : SpinConfig (S ∪ C : Finset V) := fun v =>
    if hv : v.1 ∈ S then b ⟨v.1, hv⟩ else τC ⟨v.1, by
      have hm := Finset.mem_union.mp v.2; exact hm.resolve_left hv⟩
  have hpin_union : pinConfigs (S ∪ C) τSC =
      (pinConfigs C τC).filter (fun σ => ∀ v : S, σ v.1 = b v) := by
    ext σ
    simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have hnotS : v.1 ∉ S := Finset.disjoint_right.mp hSC v.2
        have hv := h ⟨v.1, Finset.mem_union_right S v.2⟩
        simpa [τSC, hnotS] using hv
      · have hv := h ⟨v.1, Finset.mem_union_left C v.2⟩
        simpa [τSC, v.2] using hv
    · rintro ⟨hC, hS⟩ v
      dsimp [τSC]
      split_ifs with hvS
      · exact hS ⟨v.1, hvS⟩
      · exact hC ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hvS⟩
  have hZC_pos : 0 < ∑ σ ∈ pinConfigs C τC, M.weight σ := by
    have hne : (pinConfigs C τC).Nonempty := by
      refine ⟨fun v => if hv : v ∈ C then τC ⟨v, hv⟩ else false, ?_⟩
      simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v; simp [v.2]
    exact Finset.sum_pos (fun σ _ => Real.exp_pos _) hne
  have hRHS : M.condExpect C τC (fun σ => indS σ * f σ) / M.condExpect C τC indS =
      M.condExpect (S ∪ C) τSC f := by
    unfold FiniteIsingModel.condExpect
    rw [div_div_div_cancel_right₀ hZC_pos.ne', hpin_union, Finset.sum_filter, Finset.sum_filter]
    congr 1
    · refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp [indS]; split_ifs <;> ring
    · refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp [indS]; split_ifs <;> ring
  rw [hLHS, hnum_eq, hden_eq, hRHS]
  have hdlr := finite_ising_dlr_markov_property_proof M Int S C hIS hIC hSC hsep f
    (fun σ₁ σ₂ h => hf_loc σ₁ σ₂ fun v hv => h v (hU_sub hv)) τSC
  have hτ_eq : (fun v : S => τSC ⟨v.1, Finset.mem_union_left C v.2⟩) = b := by
    funext v; simp [τSC, v.2]
  rwa [hτ_eq] at hdlr

/-- Small-cube bounded conditional ratio helper on any `FiniteIsingModel V`:
if `D ⊆ Int_s`, `Int_s, S_s, L` are pairwise disjoint, `S_s` separates `Int_s` from
`V \ (Int_s ∪ S_s)` in `M.J`, and every boundary assignment `b : SpinConfig S_s` satisfies
`m_s ≤ M.condExpect S_s b (1_{D = τD}) ≤ M_bd * m_s` with `0 < m_s`, then for every `τL : SpinConfig L`,
`M.condExpect L τL (1_{D = τD} / P_M(D = τD)) ≤ M_bd`. -/
private lemma finite_ising_small_cube_bounded_ratio {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (D Int_s S_s L : Finset V) (τD : SpinConfig D)
    (hD_sub : D ⊆ Int_s) (hIS : Disjoint Int_s S_s) (hIL : Disjoint Int_s L)
    (hSL : Disjoint S_s L) (hsep : ∀ x ∈ Int_s, ∀ y : V, y ∉ Int_s ∪ S_s → M.J x y = 0)
    (m_s M_bd : ℝ) (hm_pos : 0 < m_s)
    (hbd : ∀ b : SpinConfig S_s,
      m_s ≤ M.condExpect S_s b (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) ∧
      M.condExpect S_s b (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) ≤ M_bd * m_s)
    (τL : SpinConfig L) :
    M.condExpect L τL
      (fun σ => (if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) /
        (∑ σ' ∈ pinConfigs D τD, M.prob σ')) ≤ M_bd := by
  let indD : SpinConfig V → ℝ := fun σ => if ∀ v : D, σ v.1 = τD v then 1 else 0
  have hindD_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ Int_s, σ₁ v = σ₂ v) → indD σ₁ = indD σ₂ := by
    intro σ₁ σ₂ h
    dsimp [indD]
    have hiff : (∀ v : D, σ₁ v.1 = τD v) ↔ (∀ v : D, σ₂ v.1 = τD v) :=
      ⟨fun h1 v => by rw [← h v.1 (hD_sub v.2)]; exact h1 v,
       fun h2 v => by rw [h v.1 (hD_sub v.2)]; exact h2 v⟩
    by_cases h1 : ∀ v : D, σ₁ v.1 = τD v
    · simp only [h1, hiff.mp h1]
    · simp only [h1, mt hiff.mpr h1]
  have hMpos : 0 < M.partFn :=
    Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZL_pos : 0 < ∑ σ ∈ pinConfigs L τL, M.weight σ := by
    have hne : (pinConfigs L τL).Nonempty := by
      refine ⟨fun v => if hv : v ∈ L then τL ⟨v, hv⟩ else false, ?_⟩
      simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v; simp [v.2]
    exact Finset.sum_pos (fun σ _ => Real.exp_pos _) hne
  have hZD_pos : 0 < ∑ σ ∈ pinConfigs D τD, M.weight σ := by
    have hne : (pinConfigs D τD).Nonempty := by
      refine ⟨fun v => if hv : v ∈ D then τD ⟨v, hv⟩ else false, ?_⟩
      simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v; simp [v.2]
    exact Finset.sum_pos (fun σ _ => Real.exp_pos _) hne
  let pD : ℝ := ∑ σ' ∈ pinConfigs D τD, M.prob σ'
  have hpD_pos : 0 < pD := by
    dsimp [pD]; unfold FiniteIsingModel.prob; rw [← Finset.sum_div]; exact div_pos hZD_pos hMpos
  -- Bound `M.condExpect L τL indD ≤ M_bd * m_s` by partitioning `pinConfigs L τL` over `b : SpinConfig S_s`
  have hcond_le : M.condExpect L τL indD ≤ M_bd * m_s := by
    unfold FiniteIsingModel.condExpect
    rw [div_le_iff₀ hZL_pos]
    let comb : SpinConfig S_s → SpinConfig (S_s ∪ L : Finset V) := fun b v =>
      if hv : v.1 ∈ S_s then b ⟨v.1, hv⟩
      else τL ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
    have hpart_fib : ∀ g : SpinConfig V → ℝ,
        (∑ σ ∈ pinConfigs L τL, g σ) =
          ∑ b : SpinConfig S_s, ∑ σ ∈ pinConfigs (S_s ∪ L) (comb b), g σ := by
      intro g
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : SpinConfig V => fun v : S_s => σ v.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext σ
      simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hL, hS⟩ v
        dsimp [comb]
        split_ifs with hvS
        · exact congrFun hS ⟨v.1, hvS⟩
        · exact hL ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hvS⟩
      · intro hSL'
        refine ⟨fun v => ?_, funext fun v => ?_⟩
        · have hnotS : v.1 ∉ S_s := Finset.disjoint_right.mp hSL v.2
          have hv := hSL' ⟨v.1, Finset.mem_union_right S_s v.2⟩
          simpa [comb, hnotS] using hv
        · have hv := hSL' ⟨v.1, Finset.mem_union_left L v.2⟩
          simpa [comb, v.2] using hv
    rw [hpart_fib (fun σ => M.weight σ * indD σ), hpart_fib (fun σ => M.weight σ),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hZb_pos : 0 < ∑ σ ∈ pinConfigs (S_s ∪ L) (comb b), M.weight σ := by
      have hne : (pinConfigs (S_s ∪ L) (comb b)).Nonempty := by
        refine ⟨fun v => if hv : v ∈ S_s ∪ L then comb b ⟨v, hv⟩ else false, ?_⟩
        simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
        intro v; simp [v.2]
      exact Finset.sum_pos (fun σ _ => Real.exp_pos _) hne
    have hdlr := finite_ising_dlr_markov_property_proof M Int_s S_s L hIS hIL hSL hsep indD
      hindD_loc (comb b)
    have hcombS : (fun v : S_s => comb b ⟨v.1, Finset.mem_union_left L v.2⟩) = b := by
      funext v; simp [comb, v.2]
    rw [hcombS] at hdlr
    have hle_b : M.condExpect (S_s ∪ L) (comb b) indD ≤ M_bd * m_s := by
      rw [hdlr]; exact (hbd b).2
    unfold FiniteIsingModel.condExpect at hle_b
    have hmul := (div_le_iff₀ hZb_pos).mp hle_b
    linarith
  -- Bound `m_s ≤ pD` by partitioning `Finset.univ` over `b : SpinConfig S_s`
  have hm_le_pD : m_s ≤ pD := by
    have hpD_eq : pD = (∑ σ : SpinConfig V, M.weight σ * indD σ) / M.partFn := by
      dsimp [pD, indD]; unfold FiniteIsingModel.prob
      rw [← Finset.sum_div, pinConfigs, Finset.sum_filter]
      congr 1; refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
    rw [hpD_eq, le_div_iff₀ hMpos]
    have hpart_univ : ∀ g : SpinConfig V → ℝ,
        (∑ σ : SpinConfig V, g σ) = ∑ b : SpinConfig S_s, ∑ σ ∈ pinConfigs S_s b, g σ := by
      intro g
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : SpinConfig V => fun v : S_s => σ v.1)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext σ; simp [pinConfigs, funext_iff]
    rw [hpart_univ (fun σ => M.weight σ * indD σ),
      show M.partFn = ∑ b : SpinConfig S_s, ∑ σ ∈ pinConfigs S_s b, M.weight σ from
        hpart_univ M.weight,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hZb_pos : 0 < ∑ σ ∈ pinConfigs S_s b, M.weight σ := by
      have hne : (pinConfigs S_s b).Nonempty := by
        refine ⟨fun v => if hv : v ∈ S_s then b ⟨v, hv⟩ else false, ?_⟩
        simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
        intro v; simp [v.2]
      exact Finset.sum_pos (fun σ _ => Real.exp_pos _) hne
    have hge_b : m_s ≤ M.condExpect S_s b indD := (hbd b).1
    unfold FiniteIsingModel.condExpect at hge_b
    have hmul := (le_div_iff₀ hZb_pos).mp hge_b
    linarith
  -- Conclude `M.condExpect L τL (indD / pD) = M.condExpect L τL indD / pD ≤ M_bd`
  have hquot : M.condExpect L τL (fun σ => indD σ / pD) = M.condExpect L τL indD / pD := by
    unfold FiniteIsingModel.condExpect
    rw [div_right_comm]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => by ring
  change M.condExpect L τL (fun σ => indD σ / pD) ≤ M_bd
  rw [hquot, div_le_iff₀ hpD_pos]
  have hMbd_nn : 0 ≤ M_bd := by
    have h0 := (hbd (fun _ => false)).1
    have h1 := (hbd (fun _ => false)).2
    nlinarith
  nlinarith

/-- Helper: `pinnedPrefixModel M C τ` inherits zero couplings from `M`. -/
private lemma pinnedPrefixModel_J_zero_of_J_zero {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (C : Finset V) (τ : SpinConfig C) (x y : V)
    (hxy : M.J x y = 0) : (pinnedPrefixModel M C τ).J x y = 0 := by
  dsimp [pinnedPrefixModel]
  split_ifs <;> first | rfl | exact hxy

/-- Helper: rewriting `Mbox.jointEventProb A B {s_A} {s_B}` and its marginals as exact row-filter
sums on `torusBoxModel`. -/
private lemma torusBox_row_singleton_jointEventProb
    (w1 w2 t R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R)
    (β h : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn0 : 0 < n) (hnt : n < t * R)
    (s : SpinConfig (TorusRow w1 w2 R)) :
    letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    letI : NeZero (t * R) := neZero_mul_of_ge ht hR
    let Mbox := torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ
    let A := torusBoxRow0 w1 w2 t R
    let B := torusBoxRowAt w1 w2 t R n
    let sA : SpinConfig A := fun v => s (v.1.1, v.1.2.1)
    let sB : SpinConfig B := fun v => s (v.1.1, v.1.2.1)
    Disjoint A B ∧
    Mbox.jointEventProb A B {sA} {sB} =
      (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
          (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s ∧
          (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = s), Mbox.prob σ) ∧
    Mbox.jointEventProb A B {sA} Finset.univ =
      (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
          (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s), Mbox.prob σ) ∧
    Mbox.jointEventProb A B Finset.univ {sB} =
      (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
          (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = s), Mbox.prob σ) := by
  let _ : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
  let _ : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
  let _ : NeZero (t * R) := neZero_mul_of_ge ht hR
  let Mbox := torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ
  let A := torusBoxRow0 w1 w2 t R
  let B := torusBoxRowAt w1 w2 t R n
  let sA : SpinConfig A := fun v => s (v.1.1, v.1.2.1)
  let sB : SpinConfig B := fun v => s (v.1.1, v.1.2.1)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, torusBoxRow0, B, torusBoxRowAt, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    have h0n : (0 : ZMod (t * R)) = (n : ZMod (t * R)) := hxA.symm.trans hxB
    have hval := congrArg ZMod.val h0n
    rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hnt] at hval
    omega
  have hiffA : ∀ σ : SpinConfig (TorusBox w1 w2 t R),
      (∀ v : A, σ v.1 = sA v) ↔ (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s := by
    intro σ
    constructor
    · intro h; funext i
      exact h ⟨(i.1, i.2, 0), by simp [A, torusBoxRow0]⟩
    · intro h v
      have hv0 : v.1.2.2 = 0 := (Finset.mem_filter.mp v.2).2
      have hcoord : v.1 = (v.1.1, v.1.2.1, 0) := Prod.ext rfl (Prod.ext rfl hv0)
      rw [hcoord]
      exact congrFun h (v.1.1, v.1.2.1)
  have hiffB : ∀ σ : SpinConfig (TorusBox w1 w2 t R),
      (∀ v : B, σ v.1 = sB v) ↔ (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = s := by
    intro σ
    constructor
    · intro h; funext i
      exact h ⟨(i.1, i.2, (n : ZMod (t * R))), by simp [B, torusBoxRowAt]⟩
    · intro h v
      have hvn : v.1.2.2 = (n : ZMod (t * R)) := (Finset.mem_filter.mp v.2).2
      have hcoord : v.1 = (v.1.1, v.1.2.1, (n : ZMod (t * R))) := Prod.ext rfl (Prod.ext rfl hvn)
      rw [hcoord]
      exact congrFun h (v.1.1, v.1.2.1)
  refine ⟨hAB, ?_, ?_, ?_⟩
  · unfold FiniteIsingModel.jointEventProb FiniteIsingModel.jointMarginalProb
    simp only [Finset.sum_singleton]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr (hiffA σ) (hiffB σ)
  · unfold FiniteIsingModel.jointEventProb FiniteIsingModel.jointMarginalProb
    simp only [Finset.sum_singleton]
    have hpart : (∑ j : SpinConfig B,
        ∑ σ ∈ Finset.univ.filter (fun σ => (∀ v : A, σ v.1 = sA v) ∧ (∀ v : B, σ v.1 = j v)),
          Mbox.prob σ) =
        ∑ σ ∈ Finset.univ.filter (fun σ => ∀ v : A, σ v.1 = sA v), Mbox.prob σ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : SpinConfig (TorusBox w1 w2 t R) =>
          fun v : B => σ v.1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
    rw [hpart]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiffA]
  · unfold FiniteIsingModel.jointEventProb FiniteIsingModel.jointMarginalProb
    simp only [Finset.sum_singleton]
    have hpart : (∑ i : SpinConfig A,
        ∑ σ ∈ Finset.univ.filter (fun σ => (∀ v : A, σ v.1 = i v) ∧ (∀ v : B, σ v.1 = sB v)),
          Mbox.prob σ) =
        ∑ σ ∈ Finset.univ.filter (fun σ => ∀ v : B, σ v.1 = sB v), Mbox.prob σ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : SpinConfig (TorusBox w1 w2 t R) =>
          fun v : A => σ v.1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, and_comm]
    rw [hpart]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiffB]

/-- Section 4.2–4.3 (`#91`, `PROVED GIVEN ExteriorComparisonSystem` at `ν = m / 2` plus local
unpinned midpoint & small-cube DLR inputs):
1. Algebraically independent finite-Ising prefix-cancellation identity inside this conditional
 theorem (`pinnedPrefixModel_condExpect_cancel`: prefix pins outside both the large cube interior and its boundary cancel
 from the boundary-conditioned expectation via `#63(1)` + finite DLR spatial Markov).
2. Derives the global two-row diagonal hypothesis (`hfinite_box_4_2`) of `#64` and `#90`
 directly from `E_half : ExteriorComparisonSystem reg seq` (`E_half.ν = m / 2`), two-midpoint
 grid partitions (`p ≤ 4 w²`, `q ≤ 8 w²`), unpinned midpoint bulk matching, and small-cube
 bounded ratio `M_bd ≥ 1` via `#63`, with some constant `C_box > 0` (the proof takes
 `C_box = 4096 * M_bd * C_ext`). -/
theorem sec4_local_patch_dlr_to_finite_box_4_2_diagonal_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (_hm : 0 < m)
    (E_half : ExteriorComparisonSystem reg seq) (hE_half : E_half.ν = m / 2)
    (M_bd : ℝ) (hMbd : 1 ≤ M_bd)
    (k_loc w_loc : ℕ)
    (h_local_mid_small :
      ∀ (K w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        1 ≤ K → w_loc ≤ w → k_loc ≤ k →
        let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
        lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
        16 ≤ lw →
        let d : ℝ := (lw : ℝ) / 8
        ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → 2 * lw ≤ t →
          letI : NeZero (w1 * seq.R k) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
          letI : NeZero (w2 * seq.R k) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
          letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
          let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          let A := torusBoxRow0 w1 w2 t (seq.R k)
          let L := torusBoxMidLayers w1 w2 t (seq.R k) (seq.R k * lw)
          let B := torusBoxRowAt w1 w2 t (seq.R k) (seq.R k * lw)
          ∃ (p q : ℕ) (_ : 1 ≤ p) (A_pat : Fin p → Finset (TorusBox w1 w2 t (seq.R k)))
            (L_pat : Fin q → Finset (TorusBox w1 w2 t (seq.R k))),
            (p : ℝ) ≤ 4 * (w : ℝ) ^ 2 ∧ (q : ℝ) ≤ 8 * (w : ℝ) ^ 2 ∧
            (∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) ∧
            (∃ hA_union : Finset.univ.biUnion A_pat = A,
              (∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
              Finset.univ.biUnion L_pat = L ∧
              -- (i) Unpinned large-cube midpoint bulk matching (no prefix pins!)
              (∀ b : Fin q,
                ∃ (Int_L S_L : Finset (TorusBox w1 w2 t (seq.R k)))
                  (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
                  (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
                  (D_L : BIdx → Set (E_half.Ω k)),
                  L_pat b ⊆ Int_L ∧ Disjoint Int_L S_L ∧
                  Disjoint Int_L A ∧ Disjoint S_L A ∧
                  Disjoint Int_L B ∧ Disjoint S_L B ∧
                  (∀ x ∈ Int_L, ∀ y : TorusBox w1 w2 t (seq.R k),
                    y ∉ Int_L ∪ S_L → Mbox.J x y = 0) ∧
                  (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                    0 < (E_half.prob k (A_L u)).toReal) ∧
                  (∀ idx : BIdx,
                    @MeasurableSet (E_half.Ω k)
                      (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                    0 < (E_half.prob k (D_L idx)).toReal) ∧
                  (∀ (u : Bool) (b_cfg : SpinConfig S_L),
                    ∃ idx : BIdx,
                      Mbox.condExpect S_L b_cfg
                        (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0) =
                      (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                        (E_half.prob k (D_L idx)).toReal)) ∧
              -- (ii) Small-cube bounded ratio in `pinnedPrefixModel Mbox C_a τ_a`
              (∀ (i : SpinConfig A) (a : Fin p),
                let C_a := prefixSubset A_pat a.1
                let τ_a := restrictToPrefix A_pat hA_union i a.1
                let M_a := pinnedPrefixModel Mbox C_a τ_a
                let D_a := A_pat a
                let τD := restrictToPatch A_pat hA_union i a
                ∃ (Int_s S_s : Finset (TorusBox w1 w2 t (seq.R k))) (m_s : ℝ),
                  0 < m_s ∧ D_a ⊆ Int_s ∧ Disjoint Int_s S_s ∧
                  Disjoint Int_s L ∧ Disjoint S_s L ∧
                  (∀ x ∈ Int_s, ∀ y : TorusBox w1 w2 t (seq.R k),
                    y ∉ Int_s ∪ S_s → M_a.J x y = 0) ∧
                  (∀ b_cfg : SpinConfig S_s,
                    m_s ≤ M_a.condExpect S_s b_cfg
                      (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ∧
                    M_a.condExpect S_s b_cfg
                      (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ≤ M_bd * m_s)))) :
    -- (1) Standalone prefix cancellation + small-cube ratio
    (∀ {V : Type} [Fintype V] [DecidableEq V]
       (M : FiniteIsingModel V) (C U Int S : Finset V) (τC : SpinConfig C),
       U ⊆ Int → Disjoint Int S → Disjoint Int C → Disjoint S C →
       (∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ S → M.J x y = 0) →
       ∀ (f : SpinConfig V → ℝ),
         (∀ σ₁ σ₂, (∀ v ∈ U, σ₁ v = σ₂ v) → f σ₁ = f σ₂) →
         ∀ b : SpinConfig S, (pinnedPrefixModel M C τC).condExpect S b f = M.condExpect S b f) ∧
    -- (2) Direct derivation of `hfinite_box_4_2` with `C_box > 0` and uniform thresholds
    (∃ (C_box : ℝ) (w_thresh k_thresh : ℕ → ℕ), 0 < C_box ∧
      ∀ K : ℕ, 1 ≤ K →
        ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          w_thresh K ≤ w → k_thresh K ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          let ε := C_box * (w : ℝ) ^ 4 * Real.exp (-(m / 2) * (lw : ℝ) / 8)
          2 * ε ≤ 1 / 2 →
          0 < lw →
          ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → seq.R k * lw < t * seq.R k →
            letI := prod_neZero_of_pos seq k w1 hw1
            letI := prod_neZero_of_pos seq k w2 hw2
            letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
            let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            ∀ s : SpinConfig (TorusRow w1 w2 (seq.R k)),
              (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                  (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s ∧
                  (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
                Mbox.prob σ) ≤
              Real.exp ε *
                ((∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                    (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s), Mbox.prob σ) *
                 (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                    (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
                  Mbox.prob σ))) := by
  refine ⟨fun M C U Int S τC hU hIS hIC hSC hsep f hf b =>
    pinnedPrefixModel_condExpect_cancel M C U Int S τC hU hIS hIC hSC hsep f hf b, ?_⟩
  obtain ⟨C_ext, k_ext, d_ext, hCext_pos, hmix⟩ := thm31_two_mixture_ratio_bound_proof E_half
  let C_box : ℝ := 4096 * M_bd * C_ext
  have hCbox_pos : 0 < C_box := by positivity
  -- Choose uniform `w0` large enough that `log w ≥ max 16 (8 * max d_ext 0)` (so `lw ≥ 16` and `lw/8 ≥ d_ext` for ALL `K ≥ 1`!)
  let B_log : ℝ := max 16 (8 * max d_ext 0)
  let w0 : ℕ := max (max w_loc 1) (Nat.ceil (Real.exp B_log))
  let k0 : ℕ := max k_loc k_ext
  refine ⟨C_box, fun _ => w0, fun _ => k0, hCbox_pos, ?_⟩
  intro K hK w k w1 w2 hw1 hw2 hw_ge hk_ge lw hlw_w1 hw1_2w hlw_w2 hw2_2w ε h2ε hlw_pos
  have hw_loc : w_loc ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw_ge
  have hw_one : 1 ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw_ge
  have hw_exp : Real.exp B_log ≤ (w : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hw_ge)
  have hk_loc : k_loc ≤ k := le_trans (le_max_left _ _) hk_ge
  have hk_ext : k_ext ≤ k := le_trans (le_max_right _ _) hk_ge
  have hlog_ge : B_log ≤ Real.log (w : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos B_log) hw_exp
    rwa [Real.log_exp] at h1
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hB_nonneg : 0 ≤ B_log := le_trans (by norm_num : (0 : ℝ) ≤ 16) (le_max_left _ _)
  have hKlog_ge : B_log ≤ (K : ℝ) * Real.log (w : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (w : ℝ) := le_trans hB_nonneg hlog_ge
    nlinarith
  have hlw_ge_B : B_log ≤ (lw : ℝ) := le_trans hKlog_ge (Nat.le_ceil _)
  have hlw16 : 16 ≤ lw := by
    have h16 : (16 : ℝ) ≤ (lw : ℝ) := le_trans (le_max_left _ _) hlw_ge_B
    exact_mod_cast h16
  have hd_ge_dext : d_ext ≤ (lw : ℝ) / 8 := by
    have h8 : 8 * max d_ext 0 ≤ (lw : ℝ) := le_trans (le_max_right _ _) hlw_ge_B
    have hdle : d_ext ≤ max d_ext 0 := le_max_left _ _
    linarith
  let d : ℝ := (lw : ℝ) / 8
  obtain ⟨t0_loc, hloc⟩ := h_local_mid_small K w k w1 w2 hw1 hw2 hK hw_loc hk_loc hlw_w1 hw1_2w
    hlw_w2 hw2_2w hlw16
  refine ⟨max t0_loc (2 * lw), ?_⟩
  intro t ht ht_ge hlt_n
  have ht0_le : t0_loc ≤ t := le_trans (le_max_left _ _) ht_ge
  have h2lw_le : 2 * lw ≤ t := le_trans (le_max_right _ _) ht_ge
  let _ : NeZero (w1 * seq.R k) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
  let _ : NeZero (w2 * seq.R k) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
  let _ : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
  let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
    (seq.β k) (seq.h k) (seq.β_pos k).le
  let A := torusBoxRow0 w1 w2 t (seq.R k)
  let L := torusBoxMidLayers w1 w2 t (seq.R k) (seq.R k * lw)
  let B := torusBoxRowAt w1 w2 t (seq.R k) (seq.R k * lw)
  obtain ⟨p, q, hp, A_pat, L_pat, hp_le, hq_le, hA_disj, hA_union, hL_disj, hL_union, hmid, hsmall⟩ :=
    hloc t ht ht0_le h2lw_le
  -- Check numerical parameters for `#63(2)`: `δ = C_ext * exp(-(m/2)*d)`, `η = 4 * δ`
  let δ : ℝ := C_ext * Real.exp (-E_half.ν * d)
  have hδ_eq : δ = C_ext * Real.exp (-(m / 2) * (lw : ℝ) / 8) := by
    dsimp [δ, d]; rw [hE_half]; congr 2; ring
  have hδ_pos : 0 < δ := mul_pos hCext_pos (Real.exp_pos _)
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_one
  have hw4_ge1 : (1 : ℝ) ≤ (w : ℝ) ^ 4 := by
    have : (1 : ℝ) ^ 4 ≤ (w : ℝ) ^ 4 := pow_le_pow_left₀ zero_le_one hw_ge1 4
    simpa using this
  have hε_eq : ε = 4096 * M_bd * (w : ℝ) ^ 4 * δ := by
    dsimp [ε, C_box]; rw [hδ_eq]; ring
  have hMbd_w4_ge1 : (1 : ℝ) ≤ M_bd * (w : ℝ) ^ 4 := by
    have : (1 : ℝ) * 1 ≤ M_bd * (w : ℝ) ^ 4 :=
      mul_le_mul hMbd hw4_ge1 zero_le_one (by linarith)
    linarith
  have h2δ : 2 * δ ≤ 1 := by
    have hle : δ ≤ ε := by
      rw [hε_eq]
      have h4096 : (1 : ℝ) ≤ 4096 * (M_bd * (w : ℝ) ^ 4) := by linarith
      have : 1 * δ ≤ (4096 * (M_bd * (w : ℝ) ^ 4)) * δ :=
        mul_le_mul_of_nonneg_right h4096 hδ_pos.le
      linarith
    linarith
  let η : ℝ := 4 * δ
  have hη_nn : 0 ≤ η := by positivity
  have hq_trig : (q : ℝ) * (2 * M_bd * η) ≤ 1 / 2 := by
    have hw2_le_w4 : (w : ℝ) ^ 2 ≤ (w : ℝ) ^ 4 := by nlinarith
    have h1 : (q : ℝ) * (2 * M_bd * η) ≤ (8 * (w : ℝ) ^ 2) * (2 * M_bd * (4 * δ)) := by
      exact mul_le_mul_of_nonneg_right hq_le (by positivity)
    have h2 : (8 * (w : ℝ) ^ 2) * (2 * M_bd * (4 * δ)) = 64 * M_bd * (w : ℝ) ^ 2 * δ := by ring
    have h3 : 64 * M_bd * (w : ℝ) ^ 2 * δ ≤ ε := by
      rw [hε_eq]
      have hfac : 0 ≤ M_bd * δ := mul_nonneg (by linarith) hδ_pos.le
      have : 64 * (w : ℝ) ^ 2 * (M_bd * δ) ≤ 4096 * (w : ℝ) ^ 4 * (M_bd * δ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hfac
      linarith
    linarith
  -- Two-midpoint separation from `#63(3)`
  have hn_ge2 : 2 ≤ seq.R k * lw := by
    have hR3 := seq.R_ge_three k
    nlinarith
  have hn_plus2 : seq.R k * lw + 2 ≤ t * seq.R k := by
    have hR3 := seq.R_ge_three k
    nlinarith
  have hsep_box := finite_ising_dlr_prefix_factorization_and_two_midpoint_markov_proof.2.2.1
    w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le
    (seq.R k * lw) hn_ge2 hn_plus2
  have hAB : Disjoint A B := Disjoint.mono_left hsep_box.1 hsep_box.2.2.1
  -- Invoke `#63(2)` (`finite_ising_dlr_prefix_factorization_and_two_midpoint_markov_proof.2.1`)
  have h63_2 := @finite_ising_dlr_prefix_factorization_and_two_midpoint_markov_proof.2.1
    (TorusBox w1 w2 t (seq.R k)) _ _ Mbox A B hAB p q hp A_pat hA_disj hA_union M_bd η
    (by linarith) hη_nn hq_trig
  have hprefix_cond :
      ∀ (i : SpinConfig A) (a : Fin p),
        let C_a := prefixSubset A_pat a.1
        let τ_a := restrictToPrefix A_pat hA_union i a.1
        let M_a := pinnedPrefixModel Mbox C_a τ_a
        let D_a := A_pat a
        let τD := restrictToPatch A_pat hA_union i a
        ∃ (Int_a : Finset (TorusBox w1 w2 t (seq.R k)))
          (L_pat' : Fin q → Finset (TorusBox w1 w2 t (seq.R k))),
          D_a ⊆ Int_a ∧
          (∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (L_pat' b₁) (L_pat' b₂)) ∧
          let L_a := Finset.univ.biUnion L_pat'
          Disjoint Int_a L_a ∧ Disjoint Int_a B ∧ Disjoint L_a B ∧ Disjoint C_a L_a ∧
          (∀ x ∈ Int_a, ∀ y : TorusBox w1 w2 t (seq.R k), y ∉ Int_a ∪ L_a → M_a.J x y = 0) ∧
          (∀ τL : SpinConfig L_a,
            M_a.condExpect L_a τL
              (fun σ => (if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) /
                (∑ σ' ∈ pinConfigs D_a τD, M_a.prob σ')) ≤ M_bd) ∧
          (∀ (b : Fin q) (u e : Bool),
            |(M_a.jointMarginalProb (L_pat' b) B (fun _ => u) (fun _ => e) /
              ((∑ σ ∈ pinConfigs B (fun _ => e), M_a.prob σ) *
               (∑ σ ∈ pinConfigs (L_pat' b) (fun _ => u), M_a.prob σ))) - 1| ≤ η) := by
    intro i a C_a τ_a M_a D_a τD
    refine ⟨torusBoxIntArc w1 w2 t (seq.R k) (seq.R k * lw), L_pat, ?_, hL_disj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.Subset.trans (by
        intro x hx; rw [← hA_union]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩)
        hsep_box.1
    · rw [hL_union]; exact hsep_box.2.1
    · exact hsep_box.2.2.1
    · rw [hL_union]; exact hsep_box.2.2.2.1
    · rw [hL_union]
      have hCa_sub_A : C_a ⊆ A := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
        dsimp only [A]; rw [← hA_union]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩
      exact Disjoint.mono_left (Finset.Subset.trans hCa_sub_A hsep_box.1) hsep_box.2.1
    · intro x hx y hy
      rw [hL_union] at hy
      exact pinnedPrefixModel_J_zero_of_J_zero Mbox C_a τ_a x y (hsep_box.2.2.2.2 x hx y hy)
    · -- Small-cube bounded ratio via `finite_ising_small_cube_bounded_ratio`
      obtain ⟨Int_s, S_s, m_s, hms_pos, hDs, hIS_s, hIL_s, hSL_s, hsep_s, hbd_s⟩ := hsmall i a
      intro τL
      exact finite_ising_small_cube_bounded_ratio M_a D_a Int_s S_s (Finset.univ.biUnion L_pat) τD
        hDs hIS_s (by rwa [hL_union]) (by rwa [hL_union]) hsep_s m_s M_bd hms_pos hbd_s τL
    · -- Large-cube midpoint ratio via prefix cancellation + `thm31_two_mixture_ratio_bound_proof` + DLR extrema!
      intro b u e
      obtain ⟨Int_L, S_L, g_L, A_L, BIdx, _, hBIdx_ne, D_L,
        hLb_sub, hIL_SL, hIL_A, hSL_A, hIL_B, hSL_B, hsep_L, hAL_ev, hDL_m, hmatch_L⟩ := hmid b
      have hCa_sub_A : C_a ⊆ A := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
        dsimp only [A]; rw [← hA_union]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩
      have hIL_Ca : Disjoint Int_L C_a := Disjoint.mono_right hCa_sub_A hIL_A
      have hSL_Ca : Disjoint S_L C_a := Disjoint.mono_right hCa_sub_A hSL_A
      -- Define min and max over the nonempty finite set `SpinConfig S_L`
      let val : SpinConfig S_L → ℝ := fun b_cfg =>
        M_a.condExpect S_L b_cfg (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0)
      have hne_SL : (Finset.univ : Finset (SpinConfig S_L)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
      obtain ⟨b_min, _, hb_min⟩ := Finset.exists_min_image Finset.univ val hne_SL
      obtain ⟨b_max, _, hb_max⟩ := Finset.exists_max_image Finset.univ val hne_SL
      -- By prefix cancellation, `val b_cfg = Mbox.condExpect S_L b_cfg (1_{L_pat b ≡ u})`
      have hval_cancel : ∀ b_cfg : SpinConfig S_L,
          val b_cfg = Mbox.condExpect S_L b_cfg
            (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0) := fun b_cfg =>
        pinnedPrefixModel_condExpect_cancel Mbox C_a (L_pat b) Int_L S_L τ_a hLb_sub hIL_SL
          hIL_Ca hSL_Ca hsep_L (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0)
          (fun σ₁ σ₂ h => by
            have hiff : (∀ v : L_pat b, σ₁ v.1 = u) ↔ (∀ v : L_pat b, σ₂ v.1 = u) :=
              ⟨fun h1 v => by rw [← h v.1 v.2]; exact h1 v,
               fun h2 v => by rw [h v.1 v.2]; exact h2 v⟩
            by_cases h1 : ∀ v : L_pat b, σ₁ v.1 = u
            · simp only [h1, hiff.mp h1]
            · simp only [h1, mt hiff.mpr h1]) b_cfg
      -- Match `val b_max` and `val b_min` with singleton mixtures in `E_half`!
      obtain ⟨idx_max, hidx_max⟩ := hmatch_L u b_max
      obtain ⟨idx_min, hidx_min⟩ := hmatch_L u b_min
      have hmix_call := hmix k d hk_ext hd_ge_dext h2δ g_L (A_L u) (hAL_ev u).1 (hAL_ev u).2
        (ι₁ := Unit) (ι₂ := Unit)
        (fun _ => 1) (fun _ => D_L idx_max)
        (fun _ => 1) (fun _ => D_L idx_min)
        (fun _ => zero_le_one) (by simp)
        (fun _ => (hDL_m idx_max).1) (fun _ => (hDL_m idx_max).2)
        (fun _ => zero_le_one) (by simp)
        (fun _ => (hDL_m idx_min).1) (fun _ => (hDL_m idx_min).2)
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at hmix_call
      have hmax_eq : val b_max =
          (E_half.prob k (A_L u ∩ D_L idx_max)).toReal / (E_half.prob k (D_L idx_max)).toReal := by
        rw [hval_cancel b_max, hidx_max]
      have hmin_eq : val b_min =
          (E_half.prob k (A_L u ∩ D_L idx_min)).toReal / (E_half.prob k (D_L idx_min)).toReal := by
        rw [hval_cancel b_min, hidx_min]
      have hmin_pos : 0 < val b_min := by rw [hmin_eq]; exact hmix_call.2.1
      have hratio_le : val b_max / val b_min - 1 ≤ η := by
        rw [hmax_eq, hmin_eq]
        exact le_trans (le_abs_self _) hmix_call.2.2.2.2
      have hsep_Ma : ∀ x ∈ Int_L, ∀ y : TorusBox w1 w2 t (seq.R k), y ∉ Int_L ∪ S_L → M_a.J x y = 0 :=
        fun x hx y hy => pinnedPrefixModel_J_zero_of_J_zero Mbox C_a τ_a x y (hsep_L x hx y hy)
      have hdlr_ratio := finite_ising_dlr_extremal_boundary_ratio M_a (L_pat b) Int_L S_L B
        hLb_sub hIL_SL hIL_B hSL_B hsep_Ma u (val b_min) (val b_max) hmin_pos
        (fun b_cfg => ⟨hb_min b_cfg (Finset.mem_univ _), hb_max b_cfg (Finset.mem_univ _)⟩)
        (fun _ => e)
      exact le_trans hdlr_ratio hratio_le
  -- Now evaluate `#63(2)` on singletons `{sA}` and `{sB}` for every `s`!
  dsimp only
  intro s
  let sA : SpinConfig A := fun v => s (v.1.1, v.1.2.1)
  let sB : SpinConfig B := fun v => s (v.1.1, v.1.2.1)
  have hlog := h63_2 hprefix_cond {sA} {sB} (Finset.singleton_nonempty sA) (Finset.singleton_nonempty sB)
  have hbound_le_ε : 16 * (p : ℝ) * (q : ℝ) * (2 * M_bd * η) ≤ ε := by
    have hstep1 : 16 * (p : ℝ) ≤ 16 * (4 * (w : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hp_le (by norm_num : (0 : ℝ) ≤ 16)
    have hstep2 : 16 * (p : ℝ) * (q : ℝ) ≤ 16 * (4 * (w : ℝ) ^ 2) * (8 * (w : ℝ) ^ 2) :=
      mul_le_mul hstep1 hq_le (Nat.cast_nonneg q) (by positivity)
    have hfac_nn : 0 ≤ 2 * M_bd * η := by positivity
    have h1 : 16 * (p : ℝ) * (q : ℝ) * (2 * M_bd * η) ≤
        16 * (4 * (w : ℝ) ^ 2) * (8 * (w : ℝ) ^ 2) * (2 * M_bd * (4 * δ)) :=
      mul_le_mul_of_nonneg_right hstep2 hfac_nn
    have h2 : 16 * (4 * (w : ℝ) ^ 2) * (8 * (w : ℝ) ^ 2) * (2 * M_bd * (4 * δ)) = ε := by
      rw [hε_eq]; ring
    exact h2 ▸ h1
  have hlog_le_ε : Real.log (Mbox.jointEventProb A B {sA} {sB} /
      (Mbox.jointEventProb A B {sA} Finset.univ * Mbox.jointEventProb A B Finset.univ {sB})) ≤ ε :=
    le_trans (le_trans (le_abs_self _) hlog) hbound_le_ε
  have hrow_eq := torusBox_row_singleton_jointEventProb w1 w2 t (seq.R k) hw1 hw2 ht
    (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le (seq.R k * lw)
    (Nat.mul_pos (seq.R_pos k) hlw_pos) hlt_n s
  rw [hrow_eq.2.1, hrow_eq.2.2.1, hrow_eq.2.2.2] at hlog_le_ε
  -- Positivity of numerator and denominator to exponentiate cleanly
  have hMbox_part_pos : 0 < Mbox.partFn :=
    Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  let σ_wit : SpinConfig (TorusBox w1 w2 t (seq.R k)) := fun x => s (x.1, x.2.1)
  have hnum_pos : 0 < ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
      (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s ∧
      (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
      Mbox.prob σ := by
    refine Finset.sum_pos (fun σ _ => div_pos (Real.exp_pos _) hMbox_part_pos) ⟨σ_wit, ?_⟩
    simp [σ_wit]
  have hden1_pos : 0 < ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
      (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s), Mbox.prob σ := by
    refine Finset.sum_pos (fun σ _ => div_pos (Real.exp_pos _) hMbox_part_pos) ⟨σ_wit, ?_⟩
    simp [σ_wit]
  have hden2_pos : 0 < ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
      (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
      Mbox.prob σ := by
    refine Finset.sum_pos (fun σ _ => div_pos (Real.exp_pos _) hMbox_part_pos) ⟨σ_wit, ?_⟩
    simp [σ_wit]
  have hden_pos : 0 < (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
        (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s), Mbox.prob σ) *
      (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
        (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
        Mbox.prob σ) := mul_pos hden1_pos hden2_pos
  have hexp := Real.exp_le_exp.mpr hlog_le_ε
  rw [Real.exp_log (div_pos hnum_pos hden_pos), div_le_iff₀ hden_pos] at hexp
  linarith

/-! ### #92: Concrete Stationary-Chain Sampling Columns & Centered Grid -/

/-- Completeness helper for orthonormal real columns `v : Fin M → α → ℝ` (`U * Uᵀ = 1`). -/
private lemma ortho_cols_mul_transpose_w6 {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (hcard : Fintype.card α = M) (v : Fin M → α → ℝ)
    (hv_orth : ∀ i j : Fin M, (∑ s : α, v i s * v j s) = if i = j then 1 else 0) :
    (Matrix.of (fun s i => v i s) : Matrix α (Fin M) ℝ) *
      (Matrix.of (fun s i => v i s) : Matrix α (Fin M) ℝ)ᵀ = 1 := by
  let eqM : α ≃ Fin M := (Fintype.equivFin α).trans (finCongr hcard)
  let U' : Matrix (Fin M) (Fin M) ℝ := Matrix.of (fun a b => v b (eqM.symm a))
  have h1 : U'ᵀ * U' = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, U', Matrix.of_apply]
    rw [Fintype.sum_equiv eqM.symm _ (fun s => v i s * v j s) (fun _ => rfl)]
    exact hv_orth i j
  have h2 : U' * U'ᵀ = 1 := by
    let f : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) := Matrix.mulVecLin U'
    let g : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) := Matrix.mulVecLin U'ᵀ
    have hgf : ∀ x : Fin M → ℝ, g (f x) = x := fun x => by
      change U'ᵀ *ᵥ (U' *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    have hinj : Function.Injective f := fun x y hxy => by
      have := congrArg g hxy; rwa [hgf x, hgf y] at this
    have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
    have hfg : ∀ y : Fin M → ℝ, (U' * U'ᵀ) *ᵥ y = y := fun y => by
      obtain ⟨x, rfl⟩ := hsurj y
      change (U' * U'ᵀ) *ᵥ (U' *ᵥ x) = U' *ᵥ x
      rw [← Matrix.mulVec_mulVec, show U'ᵀ *ᵥ (U' *ᵥ x) = x from hgf x]
    ext a b
    have hcol := congrFun (hfg (Pi.single b 1)) a
    rw [Matrix.mulVec, dotProduct] at hcol
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hcol
    rw [Matrix.one_apply]
    simpa [eq_comm] using hcol
  ext s s'
  have h2' := congrFun (congrFun h2 (eqM s)) (eqM s')
  rw [Matrix.mul_apply, Matrix.one_apply] at h2' ⊢
  simp only [Matrix.transpose_apply, U', Matrix.of_apply, Equiv.symm_apply_apply,
    eqM.injective.eq_iff] at h2' ⊢
  exact h2'

/-- Reversed-path detailed-balance identity: if `π s * P s s' = π s' * P s' s` for all `s, s'`,
then `π (path 0) * ∏ j : Fin L, P (path j.castSucc) (path j.succ) =
 π (path (Fin.last L)) * ∏ j : Fin L, P (path j.castSucc.rev) (path j.succ.rev)`. -/
private lemma markovPathProd_rev_balance {α : Type*} (P : Matrix α α ℝ) (π : α → ℝ)
    (hDB : ∀ s s', π s * P s s' = π s' * P s' s) :
    ∀ (L : ℕ) (path : Fin (L + 1) → α),
      π (path 0) * (∏ j : Fin L, P (path j.castSucc) (path j.succ)) =
        π (path (Fin.last L)) * (∏ j : Fin L, P (path j.castSucc.rev) (path j.succ.rev)) := by
  intro L
  induction L with
  | zero =>
    intro path
    simp
  | succ k ih =>
    intro path
    rw [Fin.prod_univ_succ, ← mul_assoc]
    have h0 : path (0 : Fin (k + 1)).castSucc = path 0 := rfl
    have h1 : path (0 : Fin (k + 1)).succ = path 1 := rfl
    rw [h0, h1, hDB (path 0) (path 1)]
    have hLHS : π (path 1) * P (path 1) (path 0) *
        (∏ j : Fin k, P (path j.succ.castSucc) (path j.succ.succ)) =
        P (path 1) (path 0) * (π (path 1) *
          (∏ j : Fin k, P (path j.castSucc.succ) (path j.succ.succ))) := by
      have hcast : ∀ j : Fin k, j.succ.castSucc = j.castSucc.succ := fun j => rfl
      simp_rw [hcast]; ring
    rw [hLHS]
    have hih := ih (fun j => path j.succ)
    have h0s : path (0 : Fin (k + 1)).succ = path 1 := rfl
    rw [h0s] at hih
    rw [hih, Fin.prod_univ_castSucc]
    have hlast : path (Fin.last k).succ = path (Fin.last (k + 1)) := rfl
    have hrev_cast : ∀ j : Fin k, path j.castSucc.castSucc.rev = path j.castSucc.rev.succ := by
      intro j; congr 1; ext; simp [Fin.rev]; omega
    have hrev_succ : ∀ j : Fin k, path j.castSucc.succ.rev = path j.succ.rev.succ := by
      intro j; congr 1; ext; simp [Fin.rev]; omega
    have hrev_pen : path (Fin.last k).castSucc.rev = path 1 := by
      congr 1; ext; simp [Fin.rev]
    have hrev_end : path (Fin.last k).succ.rev = path 0 := by
      congr 1; ext; simp [Fin.rev]
    rw [hlast, hrev_pen, hrev_end]
    simp_rw [hrev_cast, hrev_succ]
    ring

/-- Section 5.2 (`#92`, `P1080–1123`):
1. **Concrete complex spectral columns `a_R(p, i)` for BOTH ordinary (`h = 0`) and time-transferred
 (`h = floor(R t)`) Gram matrices:** given any concrete 3D Ising torus spectrum
 `IsConcreteTorusSpectrum w1 w2 R β h_field S lam ξ` and any family of `N` complex row functions
 `f : Fin N → SpinConfig Λ → ℂ`, constructs ONE complex column family `a_R : Fin N → Fin M → ℂ`
 yielding `∑_i star(a_R p i) exp(-h E_i / R) a_R q i = ∑_{s,u} π(s) (P^h)(s, u) star(f p s) f q u`
 for EVERY `h : ℕ` (including `h = 0` and `h = floor(R t)` with `t_R = floor(R t) / R`).
2. **Finite-window reflected-chain expectation reduction:** for any `L`-step future-window complex
 observables `F : Fin N → (Fin (L + 1) → SpinConfig Λ) → ℂ`, defining conditional row functions
 `f_p(s₀) = ∑_{path, path 0 = s₀} (∏_j P(path j, path(j+1))) * F_p(path)`, the reflected-conjugate
 + `h`-shifted finite-chain expectation starting at time `-L` in law `π` equals
 `∑_{s,u} π(s) (P^h)(s, u) star(f_p s) f_q u` (and thus `∑_i star(a_R p i) exp(-h E_i / R) a_R q i`).
3. **Centered `(π/a) ℤ²` sampling grid & complex comparison error assembly:** for any `a > 0`, `w : ℕ`,
 `d := floor(a w / (4π))`, shifted indices `i - floor(d/2)` (`0 ≤ i < d`) lie in `[-d/2, d/2]`,
 scaled coordinates lie in `[-w/8, w/8]²` with exact count `n * d²`, and real/imaginary cylinder
 error `≤ C B² exp(-c w)` + bulk convergence error `≤ exp(-c w)` yield complex error
 `≤ (2 C B² + 1) exp(-c w)` (`C_n = 2 C B² + 1` independent of `w`). -/
theorem sec5_stationary_chain_sampling_columns_and_centered_grid_proof :
    (∀ (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β h_field : ℝ),
       0 < β →
       letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
       letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
       ∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ)
         (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
         IsConcreteTorusSpectrum w1 w2 R β h_field S lam ξ →
         let P := markovKernelOfPerron (torusTransferMatrix w1 w2 R β h_field) lam ξ
         let π := stationaryLawOfPerron ξ
         ∀ {N : ℕ} (f : Fin N → SpinConfig (TorusRow w1 w2 R) → ℂ),
           ∃ a_R : Fin N → Fin M → ℂ,
             (∀ (h : ℕ) (p q : Fin N),
               (∑ s : SpinConfig (TorusRow w1 w2 R), ∑ u : SpinConfig (TorusRow w1 w2 R),
                 ((π s * (P ^ h) s u : ℝ) : ℂ) * star (f p s) * f q u) =
               ∑ i : Fin M, star (a_R p i) *
                 ((Real.exp (-(h : ℝ) * S.E i / (R : ℝ)) : ℝ) : ℂ) * a_R q i) ∧
             (∀ p q : Fin N,
               (∑ s : SpinConfig (TorusRow w1 w2 R), ((π s : ℝ) : ℂ) * star (f p s) * f q s) =
               ∑ i : Fin M, star (a_R p i) * a_R q i) ∧
             (∀ (t : ℝ) (p q : Fin N),
               let h := Nat.floor ((R : ℝ) * t)
               let t_R : ℝ := (h : ℝ) / (R : ℝ)
               (∑ s : SpinConfig (TorusRow w1 w2 R), ∑ u : SpinConfig (TorusRow w1 w2 R),
                 ((π s * (P ^ h) s u : ℝ) : ℂ) * star (f p s) * f q u) =
               ∑ i : Fin M, star (a_R p i) *
                 ((Real.exp (-t_R * S.E i) : ℝ) : ℂ) * a_R q i)) ∧
    (∀ (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β h_field : ℝ),
       0 < β →
       letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
       letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
       ∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ)
         (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
         IsConcreteTorusSpectrum w1 w2 R β h_field S lam ξ →
         let P := markovKernelOfPerron (torusTransferMatrix w1 w2 R β h_field) lam ξ
         let π := stationaryLawOfPerron ξ
         ∀ {N L : ℕ} (F : Fin N → (Fin (L + 1) → SpinConfig (TorusRow w1 w2 R)) → ℂ),
           let f : Fin N → SpinConfig (TorusRow w1 w2 R) → ℂ := fun p s0 =>
             ∑ path : Fin (L + 1) → SpinConfig (TorusRow w1 w2 R),
               if path 0 = s0 then
                 ((∏ j : Fin L, P (path j.castSucc) (path j.succ) : ℝ) : ℂ) * F p path
               else 0
           ∀ (h : ℕ) (p q : Fin N),
             (∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w1 w2 R),
              ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w1 w2 R),
                ((π (pathL 0) * (∏ j : Fin L, P (pathL j.castSucc) (pathL j.succ)) *
                  (P ^ h) (pathL (Fin.last L)) (pathR 0) *
                  (∏ j : Fin L, P (pathR j.castSucc) (pathR j.succ)) : ℝ) : ℂ) *
                star (F p (fun j => pathL j.rev)) * F q pathR) =
             ∑ s : SpinConfig (TorusRow w1 w2 R), ∑ u : SpinConfig (TorusRow w1 w2 R),
               ((π s * (P ^ h) s u : ℝ) : ℂ) * star (f p s) * f q u) ∧
    (∀ (a : ℝ), 0 < a → ∀ (n w : ℕ),
       let d := Nat.floor (a * (w : ℝ) / (4 * Real.pi))
       Fintype.card (Fin n × Fin d × Fin d) = n * d ^ 2 ∧
       ∀ i : Fin d,
         let k : ℤ := (i : ℤ) - ((d / 2 : ℕ) : ℤ)
         |(k : ℝ)| ≤ (d : ℝ) / 2 ∧
         |(k : ℝ) * (Real.pi / a)| ≤ (w : ℝ) / 8) ∧
    (∀ (C B c w : ℝ) (z_cyl z_bulk z_lim : ℂ),
       0 ≤ C → 0 ≤ B →
       |z_cyl.re - z_bulk.re| ≤ C * B ^ 2 * Real.exp (-c * w) →
       |z_cyl.im - z_bulk.im| ≤ C * B ^ 2 * Real.exp (-c * w) →
       ‖z_bulk - z_lim‖ ≤ Real.exp (-c * w) →
       ‖z_cyl - z_lim‖ ≤ (2 * C * B ^ 2 + 1) * Real.exp (-c * w)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: concrete complex spectral columns `a_R(p, i)`
    intro w1 w2 R hw1 hw2 hR β h_field hβ
    let _ : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    let _ : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    intro M hM S lam ξ hC P π N f
    let Λ := TorusRow w1 w2 R
    let T := torusTransferMatrix w1 w2 R β h_field
    obtain ⟨v, _, hv_orth, hv_eig⟩ := hC.exists_eigenbasis
    -- Spectral expansion of `π s * (P ^ h) s u` (identical derivation to `#89`)
    let U : Matrix (SpinConfig Λ) (Fin M) ℝ := Matrix.of (fun s i => v i s)
    have hUtU : Uᵀ * U = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply, U, Matrix.of_apply]; exact hv_orth i j
    have hUUt : U * Uᵀ = 1 := ortho_cols_mul_transpose_w6 hC.dim_eq.symm v hv_orth
    let D : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal (fun i => lam * Real.exp (-S.E i / (R : ℝ)))
    have hTU : T * U = U * D := by
      ext s i; rw [Matrix.mul_apply, Matrix.mul_diagonal]; simp only [U, Matrix.of_apply]
      have hi := congrFun (hv_eig i) s
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, mul_comm] using hi
    have hT_eq : T = U * D * Uᵀ := by
      calc T = T * (U * Uᵀ) := by rw [hUUt, Matrix.mul_one]
        _ = (T * U) * Uᵀ := (Matrix.mul_assoc T U Uᵀ).symm
        _ = U * D * Uᵀ := by rw [hTU]
    have hTN_eq : ∀ n : ℕ, T ^ n = U * (D ^ n) * Uᵀ := by
      intro n; induction n with
      | zero => simp [hUUt]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih, hT_eq]
        calc (U * D ^ k * Uᵀ) * (U * D * Uᵀ)
            = U * D ^ k * (Uᵀ * U) * (D * Uᵀ) := by simp only [Matrix.mul_assoc]
          _ = U * D ^ k * (1 : Matrix (Fin M) (Fin M) ℝ) * (D * Uᵀ) := by rw [hUtU]
          _ = U * (D ^ k * D) * Uᵀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    let Dξ : Matrix (SpinConfig Λ) (SpinConfig Λ) ℝ := Matrix.diagonal ξ
    let Dξinv : Matrix (SpinConfig Λ) (SpinConfig Λ) ℝ := Matrix.diagonal (fun s => (ξ s)⁻¹)
    have hDinv_mul : Dξinv * Dξ = 1 := by
      ext s s'; simp only [Dξinv, Dξ, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs with hs
      · exact inv_mul_cancel₀ (hC.ξ_pos s).ne'
      · rfl
    have hD_mul_inv : Dξ * Dξinv = 1 := by
      ext s s'; simp only [Dξinv, Dξ, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs with hs
      · exact mul_inv_cancel₀ (hC.ξ_pos s).ne'
      · rfl
    have hP_eq : P = (lam⁻¹) • (Dξinv * T * Dξ) := by
      ext s s'; simp only [P, markovKernelOfPerron, Dξinv, Dξ, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
      field_simp [hC.lam_pos.ne', (hC.ξ_pos s).ne']
      rfl
    have hPN_eq : ∀ n : ℕ, P ^ n = (lam⁻¹ ^ n) • (Dξinv * (T ^ n) * Dξ) := by
      intro n; induction n with
      | zero => simp [hDinv_mul]
      | succ k ih =>
        rw [pow_succ, pow_succ, pow_succ, ih, hP_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        calc Dξinv * T ^ k * Dξ * (Dξinv * T * Dξ)
            = Dξinv * T ^ k * (Dξ * Dξinv) * T * Dξ := by simp only [Matrix.mul_assoc]
          _ = Dξinv * T ^ k * 1 * T * Dξ := by rw [hD_mul_inv]
          _ = Dξinv * (T ^ k * T) * Dξ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    have hπ_PN_entry : ∀ (n : ℕ) (s u : SpinConfig Λ),
        π s * (P ^ n) s u =
          ∑ i : Fin M, Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * (ξ s * v i s) * (ξ u * v i u) := by
      intro n s u
      have hDN : D ^ n = Matrix.diagonal (fun i => (lam * Real.exp (-S.E i / (R : ℝ))) ^ n) := by
        dsimp [D]; exact Matrix.diagonal_pow _ n
      have hTN_entry : (T ^ n) s u =
          ∑ i : Fin M, v i s * (lam * Real.exp (-S.E i / (R : ℝ))) ^ n * v i u := by
        rw [hTN_eq n, hDN, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_diagonal]; simp only [Matrix.transpose_apply, U, Matrix.of_apply]
      have hPN_entry : (P ^ n) s u = lam⁻¹ ^ n * ((ξ s)⁻¹ * (T ^ n) s u * ξ u) := by
        rw [hPN_eq n]
        simp only [Matrix.smul_apply, smul_eq_mul, Dξinv, Dξ, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [hPN_entry, hTN_entry]
      dsimp [π, stationaryLawOfPerron]
      have hξs : ξ s ≠ 0 := (hC.ξ_pos s).ne'
      have hpref : (ξ s) ^ 2 * (lam⁻¹ ^ n * ((ξ s)⁻¹ *
          (∑ i : Fin M, v i s * (lam * Real.exp (-S.E i / (R : ℝ))) ^ n * v i u) * ξ u)) =
          ∑ i : Fin M, lam⁻¹ ^ n * (lam * Real.exp (-S.E i / (R : ℝ))) ^ n *
            (ξ s * v i s) * (ξ u * v i u) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by field_simp [hξs]
      rw [hpref]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hexp : lam⁻¹ ^ n * (lam * Real.exp (-S.E i / (R : ℝ))) ^ n =
          Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) := by
        rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hC.lam_pos.ne', one_pow, one_mul,
          ← Real.exp_nat_mul]
        congr 1; ring
      rw [hexp]
    let a_R : Fin N → Fin M → ℂ := fun p i => ∑ s : SpinConfig Λ, ((ξ s * v i s : ℝ) : ℂ) * f p s
    have hmain : ∀ (h : ℕ) (p q : Fin N),
        (∑ s : SpinConfig Λ, ∑ u : SpinConfig Λ,
          ((π s * (P ^ h) s u : ℝ) : ℂ) * star (f p s) * f q u) =
        ∑ i : Fin M, star (a_R p i) *
          ((Real.exp (-(h : ℝ) * S.E i / (R : ℝ)) : ℝ) : ℂ) * a_R q i := by
      intro h p q
      calc (∑ s : SpinConfig Λ, ∑ u : SpinConfig Λ,
              ((π s * (P ^ h) s u : ℝ) : ℂ) * star (f p s) * f q u)
          = ∑ s : SpinConfig Λ, ∑ u : SpinConfig Λ, ∑ i : Fin M,
              ((Real.exp (-(h : ℝ) * S.E i / (R : ℝ)) : ℝ) : ℂ) *
                (((ξ s * v i s : ℝ) : ℂ) * star (f p s)) *
                (((ξ u * v i u : ℝ) : ℂ) * f q u) := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
            rw [hπ_PN_entry h s u]
            push_cast
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin M, ∑ s : SpinConfig Λ, ∑ u : SpinConfig Λ,
              ((Real.exp (-(h : ℝ) * S.E i / (R : ℝ)) : ℝ) : ℂ) *
                (((ξ s * v i s : ℝ) : ℂ) * star (f p s)) *
                (((ξ u * v i u : ℝ) : ℂ) * f q u) := by
            trans (∑ s : SpinConfig Λ, ∑ i : Fin M, ∑ u : SpinConfig Λ,
              ((Real.exp (-(h : ℝ) * S.E i / (R : ℝ)) : ℝ) : ℂ) *
                (((ξ s * v i s : ℝ) : ℂ) * star (f p s)) *
                (((ξ u * v i u : ℝ) : ℂ) * f q u))
            · exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ i : Fin M, star (a_R p i) *
              ((Real.exp (-(h : ℝ) * S.E i / (R : ℝ)) : ℝ) : ℂ) * a_R q i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hstar_a : star (a_R p i) =
                ∑ s : SpinConfig Λ, ((ξ s * v i s : ℝ) : ℂ) * star (f p s) := by
              dsimp [a_R]
              simp only [map_sum, map_mul, Complex.conj_ofReal]
            rw [hstar_a]
            dsimp [a_R]
            calc ∑ s : SpinConfig Λ, ∑ u : SpinConfig Λ,
                    ((Real.exp (-(h : ℝ) * S.E i / (R : ℝ)) : ℝ) : ℂ) *
                      (((ξ s * v i s : ℝ) : ℂ) * star (f p s)) *
                      (((ξ u * v i u : ℝ) : ℂ) * f q u)
                = ∑ s : SpinConfig Λ,
                    ((((ξ s * v i s : ℝ) : ℂ) * star (f p s)) *
                      ((Real.exp (-(h : ℝ) * S.E i / (R : ℝ)) : ℝ) : ℂ)) *
                    (∑ u : SpinConfig Λ, ((ξ u * v i u : ℝ) : ℂ) * f q u) := by
                  refine Finset.sum_congr rfl fun s _ => ?_
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun u _ => by ring
              _ = (∑ s : SpinConfig Λ,
                    (((ξ s * v i s : ℝ) : ℂ) * star (f p s)) *
                      ((Real.exp (-(h : ℝ) * S.E i / (R : ℝ)) : ℝ) : ℂ)) *
                    (∑ u : SpinConfig Λ, ((ξ u * v i u : ℝ) : ℂ) * f q u) :=
                  (Finset.sum_mul _ _ _).symm
              _ = (∑ s : SpinConfig Λ, ((ξ s * v i s : ℝ) : ℂ) * star (f p s)) *
                    ((Real.exp (-(h : ℝ) * S.E i / (R : ℝ)) : ℝ) : ℂ) *
                    (∑ u : SpinConfig Λ, ((ξ u * v i u : ℝ) : ℂ) * f q u) := by
                  rw [← Finset.sum_mul]
    refine ⟨a_R, hmain, ?_, ?_⟩
    · intro p q
      have h0 := hmain 0 p q
      simp only [pow_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Nat.cast_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, Complex.ofReal_one,
        mul_one] at h0
      have hLHS : (∑ s : SpinConfig Λ, ∑ u : SpinConfig Λ,
          ((if s = u then π s else 0 : ℝ) : ℂ) * star (f p s) * f q u) =
          ∑ s : SpinConfig Λ, ((π s : ℝ) : ℂ) * star (f p s) * f q s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have : (∑ u : SpinConfig Λ, ((if s = u then π s else 0 : ℝ) : ℂ) * star (f p s) * f q u) =
            ∑ u : SpinConfig Λ, if s = u then ((π s : ℝ) : ℂ) * star (f p s) * f q u else 0 :=
          Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
        rw [this, Finset.sum_ite_eq Finset.univ s]
        simp
      rw [hLHS] at h0
      exact h0
    · intro t p q
      dsimp only
      let h := Nat.floor ((R : ℝ) * t)
      let t_R : ℝ := (h : ℝ) / (R : ℝ)
      have hh := hmain h p q
      rw [hh]
      refine Finset.sum_congr rfl fun i _ => ?_
      have harg : -((h : ℕ) : ℝ) * S.E i / (R : ℝ) = -t_R * S.E i := by dsimp [t_R]; ring
      rw [harg]
  · -- Part 2: finite-window reflected-chain expectation reduction
    intro w1 w2 R hw1 hw2 hR β h_field hβ
    let _ : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    let _ : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    intro M hM S lam ξ hC P π N L F f h p q
    let Λ := TorusRow w1 w2 R
    have hDB1 : ∀ s s' : SpinConfig Λ, π s * P s s' = π s' * P s' s := by
      have h89 := (torus_transfer_concrete_reflection_positivity_and_semigroup_proof w1 w2 R
        hw1 hw2 hR β h_field hβ).2 S lam ξ hC
      simpa only [pow_one] using h89.2.1.1 1
    -- Reindex `pathL ↦ pathL ∘ Fin.rev` using `markovPathProd_rev_balance`!
    have hrev_eq :
        (∑ pathL : Fin (L + 1) → SpinConfig Λ,
         ∑ pathR : Fin (L + 1) → SpinConfig Λ,
           ((π (pathL 0) * (∏ j : Fin L, P (pathL j.castSucc) (pathL j.succ)) *
             (P ^ h) (pathL (Fin.last L)) (pathR 0) *
             (∏ j : Fin L, P (pathR j.castSucc) (pathR j.succ)) : ℝ) : ℂ) *
           star (F p (fun j => pathL j.rev)) * F q pathR) =
        (∑ pathL : Fin (L + 1) → SpinConfig Λ,
         ∑ pathR : Fin (L + 1) → SpinConfig Λ,
           ((π (pathL 0) * (P ^ h) (pathL 0) (pathR 0) : ℝ) : ℂ) *
           (((∏ j : Fin L, P (pathL j.castSucc) (pathL j.succ) : ℝ) : ℂ) * star (F p pathL)) *
           (((∏ j : Fin L, P (pathR j.castSucc) (pathR j.succ) : ℝ) : ℂ) * F q pathR)) := by
      let revPath : (Fin (L + 1) → SpinConfig Λ) ≃ (Fin (L + 1) → SpinConfig Λ) :=
        { toFun := fun g j => g j.rev
          invFun := fun g j => g j.rev
          left_inv := fun g => by funext j; simp
          right_inv := fun g => by funext j; simp }
      rw [← Equiv.sum_comp revPath]
      refine Finset.sum_congr rfl fun pathL _ => Finset.sum_congr rfl fun pathR _ => ?_
      have hbal := markovPathProd_rev_balance P π hDB1 L (revPath pathL)
      have hrev_rev : (fun j : Fin (L + 1) => revPath pathL j.rev) = pathL := by
        funext j; simp [revPath]
      have hlast_rev : revPath pathL (Fin.last L) = pathL 0 := by
        simp [revPath]
      have hbal' : π (revPath pathL 0) *
          (∏ j : Fin L, P (revPath pathL j.castSucc) (revPath pathL j.succ)) =
          π (pathL 0) * (∏ j : Fin L, P (pathL j.castSucc) (pathL j.succ)) := by
        rw [hbal, hlast_rev]
        congr 1; refine Finset.prod_congr rfl fun j _ => by simp [revPath]
      rw [hbal', hlast_rev, hrev_rev]
      push_cast; ring
    rw [hrev_eq]
    -- Partition `pathL` by `s = pathL 0` and `pathR` by `u = pathR 0`
    have hstar_f : ∀ s : SpinConfig Λ,
        star (f p s) = ∑ pathL : Fin (L + 1) → SpinConfig Λ,
          if pathL 0 = s then
            ((∏ j : Fin L, P (pathL j.castSucc) (pathL j.succ) : ℝ) : ℂ) * star (F p pathL)
          else 0 := by
      intro s; dsimp [f]
      simp only [map_sum, apply_ite (starRingEnd ℂ), map_mul,
        Complex.conj_ofReal, map_zero]
      rfl
    calc (∑ pathL : Fin (L + 1) → SpinConfig Λ, ∑ pathR : Fin (L + 1) → SpinConfig Λ,
            ((π (pathL 0) * (P ^ h) (pathL 0) (pathR 0) : ℝ) : ℂ) *
            (((∏ j : Fin L, P (pathL j.castSucc) (pathL j.succ) : ℝ) : ℂ) * star (F p pathL)) *
            (((∏ j : Fin L, P (pathR j.castSucc) (pathR j.succ) : ℝ) : ℂ) * F q pathR))
        = ∑ s : SpinConfig Λ, ∑ pathL : Fin (L + 1) → SpinConfig Λ,
            if pathL 0 = s then
              ∑ u : SpinConfig Λ, ∑ pathR : Fin (L + 1) → SpinConfig Λ,
                if pathR 0 = u then
                  ((π s * (P ^ h) s u : ℝ) : ℂ) *
                    (((∏ j : Fin L, P (pathL j.castSucc) (pathL j.succ) : ℝ) : ℂ) * star (F p pathL)) *
                    (((∏ j : Fin L, P (pathR j.castSucc) (pathR j.succ) : ℝ) : ℂ) * F q pathR)
                else 0
            else 0 := by
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun pathL _ => ?_
          rw [Finset.sum_ite_eq Finset.univ (pathL 0)]
          simp only [Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun pathR _ => ?_
          rw [Finset.sum_ite_eq Finset.univ (pathR 0)]
          simp
      _ = ∑ s : SpinConfig Λ, ∑ u : SpinConfig Λ,
            ((π s * (P ^ h) s u : ℝ) : ℂ) * star (f p s) * f q u := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hswap : (∑ pathL : Fin (L + 1) → SpinConfig Λ,
              if pathL 0 = s then
                ∑ u : SpinConfig Λ, ∑ pathR : Fin (L + 1) → SpinConfig Λ,
                  if pathR 0 = u then
                    ((π s * (P ^ h) s u : ℝ) : ℂ) *
                      (((∏ j : Fin L, P (pathL j.castSucc) (pathL j.succ) : ℝ) : ℂ) * star (F p pathL)) *
                      (((∏ j : Fin L, P (pathR j.castSucc) (pathR j.succ) : ℝ) : ℂ) * F q pathR)
                  else 0
              else 0) =
              ∑ u : SpinConfig Λ, ∑ pathL : Fin (L + 1) → SpinConfig Λ,
                if pathL 0 = s then
                  ∑ pathR : Fin (L + 1) → SpinConfig Λ,
                    if pathR 0 = u then
                      ((π s * (P ^ h) s u : ℝ) : ℂ) *
                        (((∏ j : Fin L, P (pathL j.castSucc) (pathL j.succ) : ℝ) : ℂ) * star (F p pathL)) *
                        (((∏ j : Fin L, P (pathR j.castSucc) (pathR j.succ) : ℝ) : ℂ) * F q pathR)
                    else 0
                else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun pathL _ => ?_
            split_ifs
            · rfl
            · simp
          rw [hswap]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hstar_f s]
          dsimp [f]
          calc (∑ pathL : Fin (L + 1) → SpinConfig Λ,
                if pathL 0 = s then
                  ∑ pathR : Fin (L + 1) → SpinConfig Λ,
                    if pathR 0 = u then
                      ((π s * (P ^ h) s u : ℝ) : ℂ) *
                        (((∏ j : Fin L, P (pathL j.castSucc) (pathL j.succ) : ℝ) : ℂ) * star (F p pathL)) *
                        (((∏ j : Fin L, P (pathR j.castSucc) (pathR j.succ) : ℝ) : ℂ) * F q pathR)
                    else 0
                else 0)
              = ∑ pathL : Fin (L + 1) → SpinConfig Λ,
                  (((π s * (P ^ h) s u : ℝ) : ℂ) *
                    (if pathL 0 = s then
                      ((∏ j : Fin L, P (pathL j.castSucc) (pathL j.succ) : ℝ) : ℂ) * star (F p pathL)
                    else 0)) *
                  (∑ pathR : Fin (L + 1) → SpinConfig Λ,
                    if pathR 0 = u then
                      ((∏ j : Fin L, P (pathR j.castSucc) (pathR j.succ) : ℝ) : ℂ) * F q pathR
                    else 0) := by
                refine Finset.sum_congr rfl fun pathL _ => ?_
                split_ifs with hL0
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun pathR _ => ?_
                  split_ifs <;> ring
                · simp
            _ = (∑ pathL : Fin (L + 1) → SpinConfig Λ,
                  ((π s * (P ^ h) s u : ℝ) : ℂ) *
                    (if pathL 0 = s then
                      ((∏ j : Fin L, P (pathL j.castSucc) (pathL j.succ) : ℝ) : ℂ) * star (F p pathL)
                    else 0)) *
                (∑ pathR : Fin (L + 1) → SpinConfig Λ,
                  if pathR 0 = u then
                    ((∏ j : Fin L, P (pathR j.castSucc) (pathR j.succ) : ℝ) : ℂ) * F q pathR
                  else 0) := (Finset.sum_mul _ _ _).symm
            _ = ((π s * (P ^ h) s u : ℝ) : ℂ) *
                (∑ pathL : Fin (L + 1) → SpinConfig Λ,
                  if pathL 0 = s then
                    ((∏ j : Fin L, P (pathL j.castSucc) (pathL j.succ) : ℝ) : ℂ) * star (F p pathL)
                  else 0) *
                (∑ pathR : Fin (L + 1) → SpinConfig Λ,
                  if pathR 0 = u then
                    ((∏ j : Fin L, P (pathR j.castSucc) (pathR j.succ) : ℝ) : ℂ) * F q pathR
                  else 0) := by rw [← Finset.mul_sum]
  · -- Part 3: centered `(π/a) ℤ²` grid of exact cardinality `n * d²` in `[-w/8, w/8]²`
    intro a ha n w
    let d := Nat.floor (a * (w : ℝ) / (4 * Real.pi))
    refine ⟨by simp [Fintype.card_prod, sq], fun i => ?_⟩
    let k : ℤ := (i : ℤ) - ((d / 2 : ℕ) : ℤ)
    have hdiv_z : ((d : ℤ) / 2 : ℤ) = ((d / 2 : ℕ) : ℤ) := by omega
    have hk_eq : (k : ℝ) = (i.1 : ℝ) - ((d / 2 : ℕ) : ℝ) := by
      dsimp [k]; rw [Int.cast_sub, Int.cast_natCast, hdiv_z, Int.cast_natCast]
    have hk_abs : |(k : ℝ)| ≤ (d : ℝ) / 2 := by
      rw [hk_eq]
      have hi_lt : i.1 < d := i.2
      have h1 : -((d : ℝ) / 2) ≤ (i.1 : ℝ) - ((d / 2 : ℕ) : ℝ) := by
        have hlo : (d / 2 : ℕ) * 2 ≤ d := by omega
        have hloR : ((d / 2 : ℕ) : ℝ) * 2 ≤ (d : ℝ) := by exact_mod_cast hlo
        have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
        linarith
      have h2 : (i.1 : ℝ) - ((d / 2 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
        have hhi : 2 * i.1 ≤ d + 2 * (d / 2) := by omega
        have hhiR : 2 * (i.1 : ℝ) ≤ (d : ℝ) + 2 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast hhi
        linarith
      exact abs_le.mpr ⟨h1, h2⟩
    refine ⟨hk_abs, ?_⟩
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hd_le : (d : ℝ) ≤ a * (w : ℝ) / (4 * Real.pi) :=
      Nat.floor_le (by positivity)
    rw [abs_mul, abs_of_pos (div_pos hpi_pos ha)]
    calc |(k : ℝ)| * (Real.pi / a)
        ≤ ((d : ℝ) / 2) * (Real.pi / a) :=
          mul_le_mul_of_nonneg_right hk_abs (div_pos hpi_pos ha).le
      _ ≤ ((a * (w : ℝ) / (4 * Real.pi)) / 2) * (Real.pi / a) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_pos hpi_pos ha).le
      _ = (w : ℝ) / 8 := by field_simp [ha.ne', hpi_pos.ne']; ring
  · -- Part 4: complex comparison error assembly `C_n = 2 C B² + 1`
    intro C B c w z_cyl z_bulk z_lim hC hB hre him hbulk
    have hdiff_le : ‖z_cyl - z_bulk‖ ≤ |z_cyl.re - z_bulk.re| + |z_cyl.im - z_bulk.im| := by
      have h1 : ‖z_cyl - z_bulk‖ ≤ |(z_cyl - z_bulk).re| + |(z_cyl - z_bulk).im| :=
        Complex.norm_le_abs_re_add_abs_im (z_cyl - z_bulk)
      simpa only [Complex.sub_re, Complex.sub_im] using h1
    have htri : ‖z_cyl - z_lim‖ ≤ ‖z_cyl - z_bulk‖ + ‖z_bulk - z_lim‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub z_cyl z_bulk z_lim
    linarith

/-! ### #93: Unified Sections 1–5 Bridge (Eliminating `m_is_lower_edge` & `hfinite_box_4_2`) -/

/-- Sections 1–5 conditional bridge (`#93`, `PROVED GIVEN BulkScalingSystem`
and `ExteriorComparisonSystem` family plus local unpinned midpoint & small-cube DLR, spectral,
scattering, and KL premises):
derives the conclusions of `#90` after replacing the global finite-box diagonal assumption
(`hfinite_box_4_2`) by local unpinned midpoint and small-cube hypotheses and deriving the
lower-edge witness `AllShellsSystem.m_is_lower_edge` without new assumptions:
1. Proves `AllShellsSystem.m_is_lower_edge` without new assumptions via `#48`
 (`sec5_no_atom_faster_decay`) + `bulk_decayRateSet_eq_linear` + `bulk_decayRateSet_bddAbove`
 + `spinMeasure_supported`;
2. Replaces **`hfinite_box_4_2`** via `#91` (`sec4_local_patch_dlr_to_finite_box_4_2_diagonal_proof`),
 deriving it from `E (m / 2)`, unpinned midpoint bulk matching, and small-cube bounded ratio
 `M_bd ≥ 1`, with some constant `C_box > 0` (the proof of `#91` takes `C_box = 4096 * M_bd * C_ext`);
3. Discharges 10 interface record fields simultaneously (all 9 record fields of `#90`:
 `markov_ratio_at_lw`, `cylinder_patch_revelation_bayes`, `schwinger_holder_bound`,
 `schwinger_perm_symm`, `spinMeasure_atom_ne_top`, `cook_norm_neg`, `cook_norm_pos`,
 `twoParticleMom_ac`, `twoParticleMom_pos_open`, plus `m_is_lower_edge`), together with `0 < m`
 and both gap equalities, and proves all 5 parts of Theorem 1.1(a)–(e) (including two-particle
 pushforward AC), Theorem 4.1, and `#77` exact residue & logarithmic mass-gap recovery.
Remaining physical realizations and explicit inputs (OS reconstruction, Gaussian transfer,
exterior family, local square/midpoint DLR & small-cube controls, spectral & sampling data, spin
representation, actions, derivatives, generators, and Gram limits) remain hypotheses of this theorem. -/
theorem sec2_to_sec5_unified_main_theorem_v2_no_lower_edge_or_diag_proof
    {reg : Regime} {seq : RegimeSequence reg}
    {DenseSub FockSpace PhysSpace Poincare ι : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    -- Section 2: bulk scaling system + Schwinger linear-growth probability realization (`#81`)
    (bulk : BulkScalingSystem reg seq PhysSpace)
    (smulTest : ℝ → bulk.Test → bulk.Test)
    (schwartzSemi : bulk.Test → ℝ) (C_semi C_mean : ℝ)
    (hC_semi : 0 < C_semi) (hC_mean : 0 ≤ C_mean)
    (hsemi_nn : ∀ f, 0 ≤ schwartzSemi f)
    (hproxy_nn : ∀ f, 0 ≤ bulk.proxyKernelInt f)
    (hproxy_homog : ∀ (t : ℝ) (f : bulk.Test),
      bulk.proxyKernelInt (smulTest t f) = t ^ 2 * bulk.proxyKernelInt f)
    (hproxy_le : ∀ f, bulk.proxyKernelInt f ≤ C_semi ^ 2 * (schwartzSemi f) ^ 2)
    (hprob_real : ∀ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (_ : MeasureTheory.IsProbabilityMeasure μ) (field : bulk.Test → Ω → ℝ),
        (∀ f, |bulk.meanLaw X f| ≤ C_mean * schwartzSemi f) ∧
        (∀ f, MeasureTheory.AEStronglyMeasurable (fun ω => field f ω - bulk.meanLaw X f) μ) ∧
        (∀ (f : bulk.Test) (t : ℝ),
          MeasureTheory.Integrable (fun ω => Real.exp (t * (field f ω - bulk.meanLaw X f))) μ ∧
          (∫ ω, Real.exp (t * (field f ω - bulk.meanLaw X f)) ∂μ) ≤
            Real.exp (bulk.logLaplace_lim (smulTest t f))) ∧
        (∀ (j : ℕ) (fs : Fin j → bulk.Test),
          bulk.lawMom X j fs = ∫ ω, (∏ i : Fin j, field (fs i) ω) ∂μ))
    (IsOSReconstructionOf : ReconstructedWightmanData bulk.Test PhysSpace → bulk.LimitLaw → Prop)
    (IsGaussianWightman : ReconstructedWightmanData bulk.Test PhysSpace → Prop)
    (os_reconstruction : ∀ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
      (∃ C1 : ℝ, 0 < C1 ∧ ∀ (j : ℕ) (fs : Fin j → bulk.Test),
        |bulk.lawMom X j fs| ≤
          C1 ^ j * Real.sqrt (Nat.factorial j : ℝ) * ∏ i : Fin j, schwartzSemi (fs i)) →
      (∀ (j : ℕ) (σ : Equiv.Perm (Fin j)) (fs : Fin j → bulk.Test),
        bulk.lawMom X j (fs ∘ σ) = bulk.lawMom X j fs) →
      (∀ (g : bulk.Eucl) (j : ℕ) (fs : Fin j → bulk.Test),
        bulk.lawMom X j (fun i => bulk.act g (fs i)) = bulk.lawMom X j fs) →
      (∀ v : PhysSpace, bulk.isPosTime v → 0 ≤ bulk.pair 0 v v) →
      (∀ v : PhysSpace, bulk.centered v →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → bulk.pair t v v ≤ C * Real.exp (-bulk.decayRate * t)) →
      ∃ W : ReconstructedWightmanData bulk.Test PhysSpace, IsOSReconstructionOf W X)
    (gaussian_transfer : ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
      IsOSReconstructionOf W X → IsGaussianWightman W → ∀ f : bulk.Test, bulk.fourthCumulantLaw X f = 0)
    -- Section 3 & 4: `ExteriorComparisonSystem` family + concrete torus spectrum + local square & midpoint/small-cube DLR (NO `hfinite_box_4_2`!)
    (E : ∀ ν : ℝ, 0 < ν → ν < bulk.spectralLowerEdge bulk.centered → ExteriorComparisonSystem reg seq)
    (hE_ν : ∀ ν (h1 : 0 < ν) (h2 : ν < bulk.spectralLowerEdge bulk.centered), (E ν h1 h2).ν = ν)
    (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
        (torusConfig_card_pos seq k w1 w2 hw1 hw2))
    (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
    (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ)
    (isConcrete : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
        (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2))
    (hlocal_dlr : ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < bulk.spectralLowerEdge bulk.centered),
      ∃ C_pat : ℝ, ∃ k_pat w_pat : ℕ, 0 < C_pat ∧
        ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → w_pat ≤ w →
          letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
          let l : ℕ := w / 4
          let d : ℝ := (l : ℝ) - 1
          ∃ (p : ℕ) (g_p : Fin p → (E ν hν0 hνm).Geom k d)
            (A_p : Fin p → Bool → Set ((E ν hν0 hνm).Ω k))
            (BIdx : Fin p → Type) (_ : ∀ j, Fintype (BIdx j)) (_ : ∀ j, Nonempty (BIdx j))
            (D_p : ∀ j, BIdx j → Set ((E ν hν0 hνm).Ω k)) (t0 : ℕ),
            (p : ℝ) ≤ C_pat * (w : ℝ) ^ 2 ∧
            (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
            (∀ j b, @MeasurableSet ((E ν hν0 hνm).Ω k)
                (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j))) (D_p j b) ∧
                0 < ((E ν hν0 hνm).prob k (D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b)).toReal) ∧
            ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t →
              letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
              let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k)
                (seq.β k) (seq.h k) (seq.β_pos k).le
              ∃ (U Int Bd : Fin p → Finset (TorusBox w w t (seq.R k))),
                (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
                Finset.univ.biUnion U = torusBoxRow0 w w t (seq.R k) ∧
                ∀ j : Fin p,
                  U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
                  Disjoint (Int j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  Disjoint (Bd j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  (∀ x ∈ Int j, ∀ y : TorusBox w w t (seq.R k), y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
                  ∀ (e : Bool) (b : SpinConfig (Bd j)),
                    ∃ idx : BIdx j,
                      Mbox.condExpect (Bd j) b
                        (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) =
                      ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j idx)).toReal /
                        ((E ν hν0 hνm).prob k (D_p j idx)).toReal)
    (M_bd : ℝ) (hMbd : 1 ≤ M_bd) (k_loc w_loc : ℕ)
    (h_local_mid_small :
      ∀ (h1 : 0 < bulk.spectralLowerEdge bulk.centered / 2)
        (h2 : bulk.spectralLowerEdge bulk.centered / 2 < bulk.spectralLowerEdge bulk.centered),
        let E_half := E (bulk.spectralLowerEdge bulk.centered / 2) h1 h2
        ∀ (K w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          1 ≤ K → w_loc ≤ w → k_loc ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          16 ≤ lw →
          let d : ℝ := (lw : ℝ) / 8
          ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → 2 * lw ≤ t →
            letI : NeZero (w1 * seq.R k) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
            letI : NeZero (w2 * seq.R k) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
            letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
            let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            let A := torusBoxRow0 w1 w2 t (seq.R k)
            let L := torusBoxMidLayers w1 w2 t (seq.R k) (seq.R k * lw)
            let B := torusBoxRowAt w1 w2 t (seq.R k) (seq.R k * lw)
            ∃ (p q : ℕ) (_ : 1 ≤ p) (A_pat : Fin p → Finset (TorusBox w1 w2 t (seq.R k)))
              (L_pat : Fin q → Finset (TorusBox w1 w2 t (seq.R k))),
              (p : ℝ) ≤ 4 * (w : ℝ) ^ 2 ∧ (q : ℝ) ≤ 8 * (w : ℝ) ^ 2 ∧
              (∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) ∧
              (∃ hA_union : Finset.univ.biUnion A_pat = A,
                (∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
                Finset.univ.biUnion L_pat = L ∧
                (∀ b : Fin q,
                  ∃ (Int_L S_L : Finset (TorusBox w1 w2 t (seq.R k)))
                    (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
                    (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
                    (D_L : BIdx → Set (E_half.Ω k)),
                    L_pat b ⊆ Int_L ∧ Disjoint Int_L S_L ∧
                    Disjoint Int_L A ∧ Disjoint S_L A ∧
                    Disjoint Int_L B ∧ Disjoint S_L B ∧
                    (∀ x ∈ Int_L, ∀ y : TorusBox w1 w2 t (seq.R k),
                      y ∉ Int_L ∪ S_L → Mbox.J x y = 0) ∧
                    (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                      0 < (E_half.prob k (A_L u)).toReal) ∧
                    (∀ idx : BIdx,
                      @MeasurableSet (E_half.Ω k)
                        (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                      0 < (E_half.prob k (D_L idx)).toReal) ∧
                    (∀ (u : Bool) (b_cfg : SpinConfig S_L),
                      ∃ idx : BIdx,
                        Mbox.condExpect S_L b_cfg
                          (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0) =
                        (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                          (E_half.prob k (D_L idx)).toReal)) ∧
                (∀ (i : SpinConfig A) (a : Fin p),
                  let C_a := prefixSubset A_pat a.1
                  let τ_a := restrictToPrefix A_pat hA_union i a.1
                  let M_a := pinnedPrefixModel Mbox C_a τ_a
                  let D_a := A_pat a
                  let τD := restrictToPatch A_pat hA_union i a
                  ∃ (Int_s S_s : Finset (TorusBox w1 w2 t (seq.R k))) (m_s : ℝ),
                    0 < m_s ∧ D_a ⊆ Int_s ∧ Disjoint Int_s S_s ∧
                    Disjoint Int_s L ∧ Disjoint S_s L ∧
                    (∀ x ∈ Int_s, ∀ y : TorusBox w1 w2 t (seq.R k),
                      y ∉ Int_s ∪ S_s → M_a.J x y = 0) ∧
                    (∀ b_cfg : SpinConfig S_s,
                      m_s ≤ M_a.condExpect S_s b_cfg
                        (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ∧
                      M_a.condExpect S_s b_cfg
                        (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ≤ M_bd * m_s))))
    -- Section 5.2: spectral fiber & cylinder-sampling approximation (NO `m_is_lower_edge`!)
    (massSpec : Set ℝ) (multiplicity : ℝ → ℕ∞)
    (massSpec_ge_m : ∀ lam ∈ massSpec, bulk.spectralLowerEdge bulk.centered ≤ lam)
    (multiplicity_pos : ∀ lam ∈ massSpec, 0 < multiplicity lam)
    (fiber : ∀ (b : ℝ), bulk.spectralLowerEdge bulk.centered ≤ b →
      b < 2 * bulk.spectralLowerEdge bulk.centered → SpectralFiberSystem)
    (fiber_m : ∀ b h1 h2, (fiber b h1 h2).m = bulk.spectralLowerEdge bulk.centered)
    (fiber_b : ∀ b h1 h2, (fiber b h1 h2).b = b)
    (fiber_spec : ∀ b h1 h2, (fiber b h1 h2).massSpec = massSpec)
    (fiber_mult : ∀ b h1 h2, (fiber b h1 h2).multiplicity = multiplicity)
    (cylinder_sampling_approx : ∀ (b : ℝ) (h1 : bulk.spectralLowerEdge bulk.centered ≤ b)
      (h2 : b < 2 * bulk.spectralLowerEdge bulk.centered),
      ∀ (y0 y a t ε : ℝ), b < y0 → y0 < y → y < 2 * bulk.spectralLowerEdge bulk.centered → 0 < a →
        b ^ 2 + 2 * a ^ 2 < y0 ^ 2 → 0 < t → 0 < ε →
        ∀ (n : ℕ), 1 ≤ n →
        ∀ (e : Fin n → (fiber b h1 h2).Fiber),
          (∀ lam p1 p2 : ℝ, bulk.spectralLowerEdge bulk.centered ≤ lam → lam ≤ b →
            |p1| ≤ a → |p2| ≤ a → Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0) →
          (∀ i j : Fin n, ∀ k1 k2 l1 l2 : ℤ,
            ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
              (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
                star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
                  spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) *
              (fiber b h1 h2).innerK (e i) (e j) =
            if (i = j ∧ k1 = l1 ∧ k2 = l2) then 1 else 0) →
          ∃ (C_n c_cmp : ℝ) (w_s : ℕ), 0 < C_n ∧ 0 < c_cmp ∧
            ∀ (j : ℕ), w_s ≤ 2 ^ j →
              let w := 2 ^ j
              have hw : 1 ≤ w := Nat.one_le_two_pow
              let Nw : ℕ := n * (Nat.floor (a * (w : ℝ) / (4 * Real.pi))) ^ 2
              ∃ (v aVec : Fin Nw → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace),
                (∀ p q : Fin Nw, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0) ∧
                (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) ∧
                (∀ p : Fin Nw, Real.exp (-t * y0) ≤ (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re) ∧
                (∀ p : Fin Nw, ‖aVec p - v p‖ ≤ ε) ∧
                ∃ k_s : ℕ, ∀ k : ℕ, k_s ≤ k →
                  letI := prod_neZero_of_pos seq k w hw
                  let M := Fintype.card (SpinConfig (TorusRow w w (seq.R k)))
                  let S := spec k w w hw hw
                  let t_R : ℝ := ((Nat.floor ((seq.R k : ℝ) * t) : ℕ) : ℝ) / (seq.R k : ℝ)
                  ∃ a_R : Fin Nw → Fin M → ℂ,
                    ∀ p q : Fin Nw,
                      ‖(∑ r : Fin M, star (a_R p r) * a_R q r) - @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤
                        C_n * Real.exp (-c_cmp * (w : ℝ)) ∧
                      ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
                        @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤
                        C_n * Real.exp (-c_cmp * (w : ℝ)))
    -- Section 5.3: Källén–Lehmann spin covariance & joint energy–mass spectral measure
    (spinCov : ℝ → ℝ) (spinMeasure : MeasureTheory.Measure ℝ)
    (spinCov_eq_kl : ∀ r : ℝ, 0 < r →
      spinCov r = kallenLehmannCov spinMeasure (bulk.spectralLowerEdge bulk.centered) r)
    (spinMeasure_supported : ∀ U : Set ℝ, MeasurableSet U → Disjoint U massSpec →
      spinMeasure U = 0)
    (spinMeasure_integrable_one :
      MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici (bulk.spectralLowerEdge bulk.centered))
        spinMeasure)
    (linSpecMeasure : PhysSpace → MeasureTheory.Measure (ℝ × ℝ))
    (linSpecMeasure_finite : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      MeasureTheory.IsFiniteMeasure (linSpecMeasure w))
    (linSpecMeasure_pair_eq : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      ∀ t : ℝ, 0 ≤ t → bulk.pair t w w = ∫ p : ℝ × ℝ, Real.exp (-t * p.1) ∂(linSpecMeasure w))
    (linSpecMeasure_energy_ge_mass : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      ∀ᵐ p : ℝ × ℝ ∂(linSpecMeasure w), p.2 ≤ p.1)
    (linSpecMeasure_mass_ac : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map Prod.snd (linSpecMeasure w)) spinMeasure)
    -- Section 5.4: Cook + boost interpolation + generator Gram + weighted mass-shell measure
    (embed : DenseSub →ₗ[ℂ] FockSpace) (embed_dense : DenseRange embed)
    (embed_norm : ∀ ψ : DenseSub, ‖embed ψ‖ = ‖ψ‖)
    (VacOneSpace : Set FockSpace) (vacOne_nonempty : ∃ x ∈ VacOneSpace, x ≠ 0)
    (natFull : FockSpace →L[ℂ] PhysSpace)
    (poincare_nonempty : Nonempty Poincare)
    (U_dense : Poincare → DenseSub → DenseSub)
    (U_fock_act : Poincare → (FockSpace →L[ℂ] FockSpace))
    (U_phys_act : Poincare → (PhysSpace →L[ℂ] PhysSpace))
    (embed_U : ∀ g ψ, embed (U_dense g ψ) = U_fock_act g (embed ψ))
    (cook : ℝ → (DenseSub →ₗ[ℂ] PhysSpace))
    (cookDeriv : ℝ → DenseSub → PhysSpace)
    (cook_hasDerivAt : ∀ (ψ : DenseSub) (t : ℝ),
      HasDerivAt (fun s : ℝ => cook s ψ) (cookDeriv t ψ) t)
    (cook_deriv_bound : ∀ ψ : DenseSub, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ‖cookDeriv t ψ‖ ≤ C / (1 + t ^ 2))
    (gen : ι → DenseSub)
    (hgen_span : ∀ ψ : DenseSub, ∃ (k : ℕ) (c : Fin k → ℂ) (idx : Fin k → ι),
      ψ = ∑ a : Fin k, c a • gen (idx a))
    (hgen_gram : ∀ i j : ι,
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atBot
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))) ∧
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atTop
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))))
    (IsVacOrOneDense : DenseSub → Prop)
    (cook_nat_vac_one : ∀ t : ℝ, ∀ ψ : DenseSub, IsVacOrOneDense ψ → cook t ψ = natFull (embed ψ))
    (vacOne_in_closure : VacOneSpace ⊆ closure (embed '' {ψ : DenseSub | IsVacOrOneDense ψ}))
    (boostInterp : Poincare → ℝ → ℝ → DenseSub → PhysSpace)
    (boostInterpDeriv : Poincare → ℝ → ℝ → DenseSub → PhysSpace)
    (boostInterp_zero : ∀ g t ψ, boostInterp g t 0 ψ = U_phys_act g (cook t ψ))
    (boostInterp_one : ∀ g t ψ, boostInterp g t 1 ψ = cook t (U_dense g ψ))
    (boostInterp_hasDerivAt : ∀ g t ψ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => boostInterp g t u ψ) (boostInterpDeriv g t s ψ) s)
    (boostInterp_deriv_bound : ∀ g ψ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖boostInterpDeriv g t s ψ‖ ≤ C / (1 + t ^ 2))
    (w_scat : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
    (hw_cont : Continuous w_scat) (hw_nn : ∀ q, 0 ≤ w_scat q)
    (hw_pos : ∀ q, q.1 ≠ q.2 → 0 < w_scat q) :
    let m : ℝ := bulk.spectralLowerEdge bulk.centered
    let μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
      MeasureTheory.volume.withDensity (fun q => ENNReal.ofReal
        (w_scat q / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
          Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))))
    -- Proved `m_is_lower_edge` directly exposed!
    (∀ h : ℝ, 0 < h → ∃ lam ∈ massSpec, lam < m + h) ∧
    -- Theorem 1.1(a)
    ((∃ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        (∀ f : bulk.Test,
          Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) ∧
        IsOSReconstructionOf W X ∧ ¬ IsGaussianWightman W) ∧
      (∀ v : PhysSpace,
        (∀ t : ℝ, 0 ≤ t → bulk.pair t v v = bulk.pair 0 v v) →
        bulk.pair 0 (bulk.centeredPart v) (bulk.centeredPart v) = 0) ∧
      0 < m ∧ (∃ Λ : ℝ, 0 < Λ ∧ m ≤ Λ)) ∧
    -- Theorem 4.1
    (∀ y : ℝ, 0 < y → y < 2 * m →
      ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
        ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
          ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
            C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
    -- Theorem 1.1(b)
    ((∀ b : ℝ, b < 2 * m →
        FiniteShellsUpTo massSpec multiplicity m b ∧
        (∀ lam ∈ massSpec ∩ Set.Icc m b,
          IsolatedInMassSpec massSpec lam ∧ 0 < multiplicity lam ∧ multiplicity lam < ⊤)) ∧
      IsolatedInMassSpec massSpec m ∧ 0 < multiplicity m ∧ multiplicity m < ⊤) ∧
    -- Theorem 1.1(c) + `#77`
    (0 < (spinMeasure {m}).toReal ∧
      (∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
        ∀ r : ℝ, 1 ≤ r →
          |spinCov r - (spinMeasure {m}).toReal * yukawaKernel r m| ≤
            C * (Real.exp (-(m + ε) * r) / r)) ∧
      (∀ r : ℝ, 1 ≤ r → 0 < spinCov r) ∧
      Filter.Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * spinCov r)
        Filter.atTop (nhds (spinMeasure {m}).toReal) ∧
      Filter.Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * spinCov r))
        Filter.atTop (nhds m)) ∧
    -- Theorem 1.1(d)
    (∃ W_in W_out : FockSpace →ₗᵢ[ℂ] PhysSpace,
      (∀ ψ : DenseSub,
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atBot (nhds (W_in (embed ψ))) ∧
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atTop (nhds (W_out (embed ψ)))) ∧
      (∀ x ∈ VacOneSpace, W_in x = natFull x ∧ W_out x = natFull x) ∧
      (∀ g : Poincare, ∀ x : FockSpace,
        U_phys_act g (W_in x) = W_in (U_fock_act g x) ∧
        U_phys_act g (W_out x) = W_out (U_fock_act g x))) ∧
    -- Theorem 1.1(e) + AC
    (MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) MeasureTheory.volume ∧
      measureSupport (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) = Set.Ici (2 * m) ∧
      (∀ M : ℝ, (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) {M} = 0)) := by
  let m : ℝ := bulk.spectralLowerEdge bulk.centered
  have hbulk := bulk_scaling_limit_proof bulk
  have hm : 0 < m := hbulk.2.2.2.2.2.2.2.1
  -- Step 1: `m_is_lower_edge` without new assumptions via `#48` + `BulkExterior`
  have hm_is_lower_edge : ∀ h : ℝ, 0 < h → ∃ lam ∈ massSpec, lam < m + h := by
    intro h hh
    by_contra hnone
    push Not at hnone
    have hdisj : Disjoint (Set.Iio (m + h)) massSpec := by
      rw [Set.disjoint_left]
      intro x hx hx_spec
      exact not_lt.mpr (hnone x hx_spec) hx
    have hzero : spinMeasure (Set.Iio (m + h)) = 0 :=
      spinMeasure_supported (Set.Iio (m + h)) measurableSet_Iio hdisj
    let ε : ℝ := h / 2
    have hε : 0 < ε := by positivity
    have hzero_lt : spinMeasure (Set.Iio m) = 0 :=
      MeasureTheory.measure_mono_null (fun x hx => lt_trans hx (by linarith)) hzero
    have hzero_atom : spinMeasure {m} = 0 :=
      MeasureTheory.measure_mono_null (Set.singleton_subset_iff.mpr (show m < m + h by linarith)) hzero
    have hzero_gap : spinMeasure (Set.Ioo m (m + 2 * ε)) = 0 :=
      MeasureTheory.measure_mono_null (fun x hx => show x < m + h by dsimp [ε] at hx; linarith [hx.2]) hzero
    -- Every centered linear vector `w` decays at rate `m + ε` by `#48` (`sec5_no_atom_faster_decay`)!
    have hrate_lin : m + ε ∈ bulk.decayRateSet (fun v => bulk.centered v ∧ bulk.isLinear v) := by
      intro w ⟨hwc, hwl⟩
      have := linSpecMeasure_finite w hwc hwl
      have hdec := sec5_no_atom_faster_decay (linSpecMeasure w) spinMeasure m ε hε
        hzero_lt hzero_atom hzero_gap
        (linSpecMeasure_mass_ac w hwc hwl) (linSpecMeasure_energy_ge_mass w hwc hwl)
      refine ⟨(linSpecMeasure w Set.univ).toReal, ENNReal.toReal_nonneg, fun t ht => ?_⟩
      rw [linSpecMeasure_pair_eq w hwc hwl t ht]
      exact hdec t ht
    have hrate_cent : m + ε ∈ bulk.decayRateSet bulk.centered := by
      rwa [bulk_decayRateSet_eq_linear bulk]
    obtain ⟨Λ, _, hbdd⟩ := bulk_decayRateSet_bddAbove bulk
    have hle : m + ε ≤ m := le_csSup ⟨Λ, hbdd⟩ hrate_cent
    linarith
  -- Step 2: Discharge `hfinite_box_4_2` via `#91` (`sec4_local_patch_dlr_to_finite_box_4_2_diagonal_proof`)!
  have h1 : 0 < bulk.spectralLowerEdge bulk.centered / 2 := by change 0 < m / 2; linarith
  have h2 : bulk.spectralLowerEdge bulk.centered / 2 < bulk.spectralLowerEdge bulk.centered := by
    change m / 2 < m; linarith
  have h91 := (sec4_local_patch_dlr_to_finite_box_4_2_diagonal_proof m hm
    (E (bulk.spectralLowerEdge bulk.centered / 2) h1 h2)
    (hE_ν (bulk.spectralLowerEdge bulk.centered / 2) h1 h2)
    M_bd hMbd k_loc w_loc (h_local_mid_small h1 h2)).2
  obtain ⟨C_box, w_thresh, k_thresh, hCbox, hfinite_box_4_2⟩ := h91
  -- Step 3: Invoke `#90` (`sec2_to_sec5_unified_main_theorem_from_exterior_and_bulk_proof`)!
  have h90 := sec2_to_sec5_unified_main_theorem_from_exterior_and_bulk_proof
    bulk smulTest schwartzSemi C_semi C_mean hC_semi hC_mean hsemi_nn hproxy_nn hproxy_homog
    hproxy_le hprob_real IsOSReconstructionOf IsGaussianWightman os_reconstruction gaussian_transfer
    E hE_ν spec perron perronVec isConcrete hlocal_dlr C_box hCbox w_thresh k_thresh
    hfinite_box_4_2 massSpec multiplicity massSpec_ge_m multiplicity_pos hm_is_lower_edge
    fiber fiber_m fiber_b fiber_spec fiber_mult cylinder_sampling_approx
    spinCov spinMeasure spinCov_eq_kl spinMeasure_supported spinMeasure_integrable_one
    linSpecMeasure linSpecMeasure_finite linSpecMeasure_pair_eq linSpecMeasure_energy_ge_mass
    linSpecMeasure_mass_ac embed embed_dense embed_norm VacOneSpace vacOne_nonempty natFull
    poincare_nonempty U_dense U_fock_act U_phys_act embed_U cook cookDeriv cook_hasDerivAt
    cook_deriv_bound gen hgen_span hgen_gram IsVacOrOneDense cook_nat_vac_one vacOne_in_closure
    boostInterp boostInterpDeriv boostInterp_zero boostInterp_one boostInterp_hasDerivAt
    boostInterp_deriv_bound w_scat hw_cont hw_nn hw_pos
  exact ⟨hm_is_lower_edge, h90⟩

end IsingStableParticles.Proofs
