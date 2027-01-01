-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Proofs.FiniteIsing
public import IsingStableParticles.Proofs.TorusTransfer
public import IsingStableParticles.Proofs.Wave3SpectralAndIsing
public import IsingStableParticles.Proofs.Wave4BulkAndKL
public import IsingStableParticles.Proofs.Wave4MainClosures
public import IsingStableParticles.Proofs.Wave5TorusRPAndMainBridge

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# (`#99`–`#100`): Finite-Ising `k`-Step Far-Shell Decay & Concrete Torus Symmetries

This file proves two standalone theorems:

1. **`#99` `finite_ising_k_step_far_shell_extremal_decay`** (Section 3.3):
 - Chains `#82` (`finite_ising_lipschitz_pin_osc_and_config_bayes_proof`, rare-event-free
 extremal-assignment bound via monotone `W_e = sign(e) 1_{Ext = e} / P(Ext = e)`),
 `#83` (`finite_ising_two_shell_patch_contraction_and_enlargement_proof`, far-shell
 `B₀ ⊆ Int ⊆ E` patch contraction + Eq. (3.3) enlargement under uniform cap `H`), and
 `#70` (`sec3_k_step_two_shell_induction_proof`, `k`-step two-shell induction) directly on a
 finite ferromagnetic `FiniteIsingModel V`, deriving, from the terminal bound `hD_term` and the shell
 bounds `h_shells`, concrete `M_term * α^n`, floor-iteration,
 and exponential `exp(-ν d)` extremal-assignment independence decay directly on
 `FiniteIsingModel V` without any abstract `ExteriorComparisonSystem`.

2. **`#100` `torus_transfer_spatial_symmetry_and_z2_parity_sector`** (Section 4.1):
 - For the concrete 3D Ising spatial-torus transfer matrix `torusTransferMatrix w1 w2 R β h`
 (`w₁, w₂ ≥ 1`, `R ≥ 3`, `β > 0`):
 - Proves exact 2D spatial translation invariance `(i₁, i₂) ↦ (i₁ + a₁, i₂ + a₂)` and both
 axis reflections `(i₁, i₂) ↦ (-i₁, i₂)` & `(i₁, i₂) ↦ (i₁, -i₂)` preserving
 `torusRowPotential`, preserving & commuting with `torusTransferMatrix`, and (for any
 concrete spectrum `IsConcreteTorusSpectrum` via Perron uniqueness!) preserving `ξ` and `π`
 and commuting with `P^n` for every `n : ℕ`.
 - At zero external field `h = 0`, proves exact global `ℤ₂` spin-flip invariance (`s ↦ !s`)
 preserving `torusRowPotential` and `torusTransferMatrix`, forcing the strictly positive
 Perron ground state `ξ` to be strictly even (`ξ (!s) = ξ s`), decomposing `SpinConfig Λ → ℝ`
 into `B_π`-orthogonal `P^n`-invariant even and odd subspaces (`f = f_even + f_odd`), with
 every odd observable automatically centered (`E_π f = 0`) and decaying at rate `≥ γ`
 (and `L²(π)` norm squared decaying at rate `≥ 2 γ`) whenever `S.HasGapAtLeast γ`.
-/

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators Matrix

/-! ### Part 1: Finite-Ising `k`-step far-shell extremal-assignment decay (`#99`) -/

private lemma extremal_weight_monotone_and_local {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (Ext : Finset V) (e : Bool) :
    let pUe : ℝ := ∑ ρ ∈ pinConfigs Ext (fun _ => e), M.prob ρ
    let W : SpinConfig V → ℝ :=
      fun σ => spinVal e * (if ∀ u : Ext, σ u.1 = e then 1 else 0) / pUe
    0 < pUe ∧ Monotone W ∧ (∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ Ext, σ₁ v = σ₂ v) → W σ₁ = W σ₂) := by
  have hpart_pos : 0 < M.partFn := by
    unfold FiniteIsingModel.partFn
    exact Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  have hpUe_pos : 0 < ∑ ρ ∈ pinConfigs Ext (fun _ => e), M.prob ρ := by
    have hne : (pinConfigs Ext (fun _ => e)).Nonempty := by
      refine ⟨fun _ => e, ?_⟩
      simp [pinConfigs]
    exact Finset.sum_pos (fun ρ _ => div_pos (Real.exp_pos _) hpart_pos) hne
  refine ⟨hpUe_pos, ?_, ?_⟩
  · intro σ₁ σ₂ hle
    dsimp only
    apply div_le_div_of_nonneg_right _ hpUe_pos.le
    cases e
    · -- e = false, spinVal false = -1
      simp only [spinVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
      by_cases h2 : ∀ u : Ext, σ₂ u.1 = false
      · have h1 : ∀ u : Ext, σ₁ u.1 = false := fun u => by
          have hle_u : σ₁ u.1 ≤ σ₂ u.1 := hle u.1
          rw [h2 u] at hle_u
          cases h : σ₁ u.1
          · rfl
          · rw [h] at hle_u; exact (hle_u rfl).symm
        simp [h1, h2]
      · simp only [h2, ↓reduceIte, neg_zero]
        split_ifs <;> norm_num
    · -- e = true, spinVal true = 1
      simp only [spinVal, ↓reduceIte, one_mul]
      by_cases h1 : ∀ u : Ext, σ₁ u.1 = true
      · have h2 : ∀ u : Ext, σ₂ u.1 = true := fun u => by
          have hle_u : σ₁ u.1 ≤ σ₂ u.1 := hle u.1
          rw [h1 u] at hle_u
          cases h : σ₂ u.1
          · rw [h] at hle_u; exact hle_u rfl
          · rfl
        simp [h1, h2]
      · simp only [h1, ↓reduceIte]
        split_ifs <;> norm_num
  · intro σ₁ σ₂ hEq
    dsimp only
    have hiff : (∀ u : Ext, σ₁ u.1 = e) ↔ (∀ u : Ext, σ₂ u.1 = e) :=
      ⟨fun h u => by rw [← hEq u.1 u.2]; exact h u,
       fun h u => by rw [hEq u.1 u.2]; exact h u⟩
    simp only [hiff]

/-- `#99` (`finite_ising_k_step_far_shell_extremal_decay`, Section 3.3):
Chains `#82` (rare-event-free extremal-assignment bound), `#83` (far-shell `B₀ ⊆ Int ⊆ E` patch
contraction + Eq. `(3.3)` enlargement under uniform conditional density cap `H`), and `#70`
(`k`-step two-shell induction) directly on a finite ferromagnetic `FiniteIsingModel V` equipped
with a family of candidate interior boxes `B : ι → Finset V` and a two-shell chain separating each
far box (`2 s ≤ dist z`) from `Ext`, proving, given the terminal bound `hD_term` and the shell bounds
`h_shells`, concrete `M_term * α^n`, floor-iteration, and
exponential `exp(-ν d)` decay of BOTH `M.pinOsc W_e (B z)` and the relative extremal-assignment
error `|P(B z = i, Ext = e) / (P(B z = i) P(Ext = e)) - 1|` for every `i : SpinConfig (B z)`
(without any abstract `ExteriorComparisonSystem`). -/
theorem finite_ising_k_step_far_shell_extremal_decay_proof
    {V ι : Type} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (Ext : Finset V) (e : Bool)
    (B : ι → Finset V) (dist : ι → ℝ)
    (ρ c1 c2 α M_term : ℝ) (s d_shift : ℕ)
    (hρ0 : 0 < ρ) (hρq : ρ < 1 / 4) (hs : 1 ≤ s)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hα0 : 0 < α) (hc12 : c1 * c2 ≤ α)
    (hM_nn : 0 ≤ M_term)
    (hD_term : ∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
      let pUe : ℝ := ∑ ρ ∈ pinConfigs Ext (fun _ => e), M.prob ρ
      let W : SpinConfig V → ℝ :=
        fun σ => spinVal e * (if ∀ u : Ext, σ u.1 = e then 1 else 0) / pUe
      M.pinOsc W (B z) ≤ M_term)
    (h_shells : ∀ z : ι, 2 * (s : ℝ) ≤ dist z →
      ∃ (Int E Outer : Finset V)
        (p₁ : ℕ) (U B_cube : Fin p₁ → Finset V)
        (p₂ : ℕ) (V_pat : Fin p₂ → Finset V) (C_idx : Fin p₂ → ι) (H : ℝ),
        B z ⊆ Int ∧ Int ⊆ E ∧ Ext ⊆ Outer ∧
        (∀ i, U i ⊆ E) ∧ (∀ i, U i ⊆ B_cube i) ∧
        (∀ i j : Fin p₁, i ≠ j → Disjoint (U i) (U j)) ∧
        Disjoint Int (Finset.univ.biUnion U) ∧ Disjoint E Outer ∧
        (∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Finset.univ.biUnion U → M.J x y = 0) ∧
        (∑ i : Fin p₁,
          max (M.pinOsc (fun σ => if ∀ v : B z, σ v.1 = true then
                 (∑ τ ∈ pinConfigs (B z) (fun _ => true), M.prob τ)⁻¹ else 0) (B_cube i))
              (M.pinOsc (fun σ => if ∀ v : B z, σ v.1 = false then
                 -(∑ τ ∈ pinConfigs (B z) (fun _ => false), M.prob τ)⁻¹ else 0) (B_cube i))) ≤
          c1 ∧
        0 ≤ H ∧ H * (p₂ : ℝ) ≤ c2 ∧
        (∀ j, V_pat j ⊆ B (C_idx j)) ∧
        (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
        Disjoint Outer (Finset.univ.biUnion V_pat) ∧
        Disjoint (Finset.univ.biUnion V_pat) E ∧
        (∀ x ∈ Outer, ∀ y : V, y ∉ Outer ∪ Finset.univ.biUnion V_pat → M.J x y = 0) ∧
        (∀ (eE : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat)),
          M.condExpect (Finset.univ.biUnion V_pat) τ
            (fun σ => if ∀ v : E, σ v.1 = eE then
              (∑ ρ ∈ pinConfigs E (fun _ => eE), M.prob ρ)⁻¹ else 0) ≤ H) ∧
        (∀ j : Fin p₂, dist z - (1 + 2 * ρ) * (s : ℝ) ≤ dist (C_idx j))) :
    let pUe : ℝ := ∑ ρ ∈ pinConfigs Ext (fun _ => e), M.prob ρ
    let W : SpinConfig V → ℝ :=
      fun σ => spinVal e * (if ∀ u : Ext, σ u.1 = e then 1 else 0) / pUe
    (∀ (n : ℕ) (z : ι), (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
      2 * (s : ℝ) + (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) ≤ dist z ∨ n = 0 →
      M.pinOsc W (B z) ≤ M_term * α ^ n ∧
      ∀ i : SpinConfig (B z),
        let pB : ℝ := ∑ ρ ∈ pinConfigs (B z) i, M.prob ρ
        |M.jointMarginalProb (B z) Ext i (fun _ => e) / (pB * pUe) - 1| ≤ M_term * α ^ n) ∧
    (∀ (z : ι) (d : ℝ), ((d_shift + 2 * s + 1 : ℕ) : ℝ) ≤ d → d ≤ dist z →
      let n := Nat.floor (((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ)))
      M.pinOsc W (B z) ≤ M_term * α ^ n ∧
      (∀ i : SpinConfig (B z),
        let pB : ℝ := ∑ ρ ∈ pinConfigs (B z) i, M.prob ρ
        |M.jointMarginalProb (B z) Ext i (fun _ => e) / (pB * pUe) - 1| ≤ M_term * α ^ n) ∧
      (∀ ν : ℝ, 0 < ν → α ≤ Real.exp (-ν * (1 + 2 * ρ) * (s : ℝ)) →
        M.pinOsc W (B z) ≤
          (M_term * Real.exp (ν * (1 + (d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ)))) *
            Real.exp (-ν * d) ∧
        ∀ i : SpinConfig (B z),
          let pB : ℝ := ∑ ρ ∈ pinConfigs (B z) i, M.prob ρ
          |M.jointMarginalProb (B z) Ext i (fun _ => e) / (pB * pUe) - 1| ≤
            (M_term * Real.exp (ν * (1 + (d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ)))) *
              Real.exp (-ν * d))) := by
  let pUe : ℝ := ∑ ρ ∈ pinConfigs Ext (fun _ => e), M.prob ρ
  let W : SpinConfig V → ℝ :=
    fun σ => spinVal e * (if ∀ u : Ext, σ u.1 = e then 1 else 0) / pUe
  obtain ⟨_, hW_mono, hW_loc⟩ := extremal_weight_monotone_and_local M Ext e
  have hpinOsc_nn : ∀ S : Finset V, 0 ≤ M.pinOsc W S := fun S =>
    sub_nonneg.mpr (condExpect_monotone_in_pin M W hW_mono S (fun _ => false) (fun _ => true)
      (fun _ => Bool.false_le _))
  let D : ι → ℝ := fun z => M.pinOsc W (B z)
  have h83 := finite_ising_two_shell_patch_contraction_and_enlargement_proof
  have htwo_shell : ∀ z : ι, 2 * (s : ℝ) ≤ dist z →
      ∃ E_val : ℝ, 0 ≤ E_val ∧ D z ≤ c1 * E_val ∧
        ∃ w : ι, dist z - (1 + 2 * ρ) * (s : ℝ) ≤ dist w ∧ E_val ≤ c2 * D w := by
    intro z hz
    obtain ⟨Int, E, Outer, p₁, U, B_cube, p₂, V_pat, C_idx, H,
      hBInt, hIntE, hExtOuter, hUE, hUB, hU_disj, hIntU, hEOuter, hsep1, hc1_sum,
      hH_nn, hHp2, hVC, hV_disj, hOuterV, hVE, hsep2, hH_cap, hdist_C⟩ := h_shells z hz
    have hEExt : Disjoint E Ext := Disjoint.mono_right hExtOuter hEOuter
    have hW_loc_outer : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ Outer, σ₁ v = σ₂ v) → W σ₁ = W σ₂ :=
      fun σ₁ σ₂ hEq => hW_loc σ₁ σ₂ (fun v hv => hEq v (hExtOuter hv))
    have hstep1_raw := h83.2.1 M (B z) Int E Ext U B_cube hBInt hIntE hUE hUB hU_disj hIntU hEExt
      hsep1 W hW_mono hW_loc
    have hE_nn : 0 ≤ M.pinOsc W E := hpinOsc_nn E
    have hstep1 : D z ≤ c1 * M.pinOsc W E :=
      le_trans hstep1_raw (mul_le_mul_of_nonneg_right hc1_sum hE_nn)
    have hstep2_raw := h83.2.2.1 M E Outer V_pat (fun j => B (C_idx j)) hVC hV_disj hOuterV
      hEOuter.symm hVE hsep2 W hW_mono hW_loc_outer H hH_nn hH_cap
    refine ⟨M.pinOsc W E, hE_nn, hstep1, ?_⟩
    by_cases hp2 : p₂ = 0
    · subst hp2
      have hE_le0 : M.pinOsc W E ≤ 0 := by simpa using hstep2_raw
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep_pos : 0 < (1 + 2 * ρ) * (s : ℝ) := mul_pos (by linarith) hs_pos
      refine ⟨z, by linarith, le_trans hE_le0 (mul_nonneg hc2 (hpinOsc_nn (B z)))⟩
    · have hne : (Finset.univ : Finset (Fin p₂)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hp2⟩, Finset.mem_univ _⟩
      obtain ⟨j0, _, hj0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin p₂))
        (fun j => D (C_idx j)) hne
      have hsum_le : (∑ j : Fin p₂, D (C_idx j)) ≤ (p₂ : ℝ) * D (C_idx j0) := by
        calc (∑ j : Fin p₂, D (C_idx j))
            ≤ ∑ _j : Fin p₂, D (C_idx j0) := Finset.sum_le_sum fun j _ => hj0_max j (Finset.mem_univ j)
          _ = (p₂ : ℝ) * D (C_idx j0) := by simp
      have hE_le : M.pinOsc W E ≤ c2 * D (C_idx j0) := by
        calc M.pinOsc W E
            ≤ H * ∑ j : Fin p₂, D (C_idx j) := hstep2_raw
          _ ≤ H * ((p₂ : ℝ) * D (C_idx j0)) := mul_le_mul_of_nonneg_left hsum_le hH_nn
          _ = (H * (p₂ : ℝ)) * D (C_idx j0) := by ring
          _ ≤ c2 * D (C_idx j0) := mul_le_mul_of_nonneg_right hHp2 (hpinOsc_nn (B (C_idx j0)))
      exact ⟨C_idx j0, hdist_C j0, hE_le⟩
  have h70 := sec3_k_step_two_shell_induction_proof D dist ρ c1 c2 α M_term s d_shift
    hρ0 hρq hs hc1 hc2 hα0 hc12 hM_nn (fun z => hpinOsc_nn (B z)) hD_term htwo_shell
  have h82_rel : ∀ (z : ι) (i : SpinConfig (B z)),
      let pB : ℝ := ∑ ρ ∈ pinConfigs (B z) i, M.prob ρ
      |M.jointMarginalProb (B z) Ext i (fun _ => e) / (pB * pUe) - 1| ≤ D z := by
    intro z i
    have h82 := finite_ising_lipschitz_pin_osc_and_config_bayes_proof M (B z) Ext
      (fun _ => 0) (fun _ => 0) (fun _ _ => le_rfl)
      (fun σ₁ σ₂ _ => by simp)
    exact h82.2.2.2.1 i e
  refine ⟨?_, ?_⟩
  · intro n z hsep hcond
    have hDz := h70.1 n z hsep hcond
    exact ⟨hDz, fun i => le_trans (h82_rel z i) hDz⟩
  · intro z d hd hdz
    obtain ⟨hDz_fl, hDz_exp⟩ := h70.2 z d hd hdz
    refine ⟨hDz_fl, fun i => le_trans (h82_rel z i) hDz_fl, ?_⟩
    intro ν hν hα_exp
    have hDz_e := hDz_exp ν hν hα_exp
    exact ⟨hDz_e, fun i => le_trans (h82_rel z i) hDz_e⟩

/-! ### Part 2: Concrete 3D Ising torus spatial symmetries & `ℤ₂` parity sector (`#100`) -/

private lemma ortho_basis_expand_vec {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (hdim : M = Fintype.card α) (v : Fin M → α → ℝ)
    (hv_orth : ∀ i j : Fin M, (∑ s, v i s * v j s) = if i = j then 1 else 0)
    (w : α → ℝ) :
    ∀ s : α, w s = ∑ i : Fin M, (∑ u : α, v i u * w u) * v i s := by
  let U : Matrix α (Fin M) ℝ := Matrix.of (fun s i => v i s)
  have hUtU : Uᵀ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, U, Matrix.of_apply]
    exact hv_orth i j
  have hU_sq : Fintype.card α = Fintype.card (Fin M) := by simp [hdim]
  let e : α ≃ Fin M := Fintype.equivOfCardEq hU_sq
  let A : Matrix (Fin M) (Fin M) ℝ := Matrix.of (fun i j => U (e.symm i) j)
  have hAtA : Aᵀ * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ k : Fin M, A k i * A k j) = ∑ s : α, U s i * U s j :=
      Fintype.sum_equiv e.symm _ (fun s => U s i * U s j) (fun _ => rfl)
    simpa [Matrix.transpose_apply, A, Matrix.of_apply, U, hv_orth] using
      hsum.trans (hv_orth i j)
  have hAAt : A * Aᵀ = 1 := by
    let f : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) := Matrix.mulVecLin A
    let g : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) := Matrix.mulVecLin Aᵀ
    have hgf : ∀ x : Fin M → ℝ, g (f x) = x := fun x => by
      change Aᵀ *ᵥ (A *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, hAtA, Matrix.one_mulVec]
    have hinj : Function.Injective f := fun x y hxy => by
      have := congrArg g hxy; rwa [hgf x, hgf y] at this
    have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
    have hfg : ∀ y : Fin M → ℝ, (A * Aᵀ) *ᵥ y = y := fun y => by
      obtain ⟨x, rfl⟩ := hsurj y
      change (A * Aᵀ) *ᵥ (A *ᵥ x) = A *ᵥ x
      rw [← Matrix.mulVec_mulVec, show Aᵀ *ᵥ (A *ᵥ x) = x from hgf x]
    ext a b
    have hcol := congrFun (hfg (Pi.single b 1)) a
    rw [Matrix.mulVec, dotProduct] at hcol
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hcol
    rw [Matrix.one_apply]
    simpa [eq_comm] using hcol
  have hUUt : U * Uᵀ = 1 := by
    ext s t
    have h := congrFun (congrFun hAAt (e s)) (e t)
    rw [Matrix.mul_apply, Matrix.one_apply] at h ⊢
    simp only [Matrix.transpose_apply, A, Matrix.of_apply, Equiv.symm_apply_apply] at h ⊢
    have heq : (e s = e t) ↔ (s = t) := e.injective.eq_iff
    simpa [heq] using h
  intro s
  have h1 : ((U * Uᵀ) *ᵥ w) s = w s := by simp [hUUt]
  rw [← h1]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, U,
    Matrix.of_apply]
  calc (∑ u : α, (∑ i : Fin M, v i s * v i u) * w u)
      = ∑ u : α, ∑ i : Fin M, (v i s * v i u) * w u := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
    _ = ∑ i : Fin M, ∑ u : α, (v i s * v i u) * w u := Finset.sum_comm
    _ = ∑ i : Fin M, (∑ u : α, v i u * w u) * v i s := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by ring

/-- General Perron uniqueness & Markov commutation for any configuration bijection `g` preserving
`torusTransferMatrix w1 w2 R β h`. -/
private lemma perron_and_markov_invariant_of_equiv
    (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β h : ℝ)
    {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ)
    (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ)
    (letI_w1 : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR)
    (letI_w2 : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR)
    (hC : IsConcreteTorusSpectrum w1 w2 R β h S lam ξ)
    (g : SpinConfig (TorusRow w1 w2 R) ≃ SpinConfig (TorusRow w1 w2 R))
    (hT_inv : ∀ s s', torusTransferMatrix w1 w2 R β h (g s) (g s') =
      torusTransferMatrix w1 w2 R β h s s') :
    let T := torusTransferMatrix w1 w2 R β h
    let P := markovKernelOfPerron T lam ξ
    let π := stationaryLawOfPerron ξ
    (∀ f s, Matrix.mulVec T (fun u => f (g u)) s = Matrix.mulVec T f (g s)) ∧
    (∀ s, ξ (g s) = ξ s) ∧
    (∀ s, π (g s) = π s) ∧
    (∀ n s s', (P ^ n) (g s) (g s') = (P ^ n) s s') ∧
    (∀ n f s, Matrix.mulVec (P ^ n) (fun u => f (g u)) s = Matrix.mulVec (P ^ n) f (g s)) := by
  let T := torusTransferMatrix w1 w2 R β h
  let P := markovKernelOfPerron T lam ξ
  let π := stationaryLawOfPerron ξ
  have hT_symm : ∀ s s', T s s' = T s' s := by
    intro s s'
    dsimp only [T, torusTransferMatrix]
    congr 1
    have hmul : (∑ i : TorusRow w1 w2 R, spinVal (s i) * spinVal (s' i)) =
        ∑ i : TorusRow w1 w2 R, spinVal (s' i) * spinVal (s i) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hmul]; ring
  have hT_comm : ∀ f s, Matrix.mulVec T (fun u => f (g u)) s = Matrix.mulVec T f (g s) := by
    intro f s
    simp only [Matrix.mulVec, dotProduct]
    calc (∑ u, T s u * f (g u))
        = ∑ u, T (g s) (g u) * f (g u) :=
          Finset.sum_congr rfl fun u _ => by dsimp only [T]; rw [hT_inv s u]
      _ = ∑ u, T (g s) u * f u := Fintype.sum_equiv g _ (fun u => T (g s) u * f u) (fun _ => rfl)
  obtain ⟨v, hv0, hv_orth, hv_eig⟩ := hC.exists_eigenbasis
  let ξ' : SpinConfig (TorusRow w1 w2 R) → ℝ := fun s => ξ (g s)
  have hT_ξ : Matrix.mulVec T ξ = lam • ξ := by
    have h0 := hv_eig ⟨0, hM⟩
    rw [hv0, S.vacuum] at h0
    simpa using h0
  have hT_ξ' : Matrix.mulVec T ξ' = lam • ξ' := by
    funext s
    have hc := hT_comm ξ s
    have h0 := congrFun hT_ξ (g s)
    simpa [ξ', Pi.smul_apply] using hc.trans h0
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hcoeff_zero : ∀ i : Fin M, i ≠ ⟨0, hM⟩ → (∑ u, v i u * ξ' u) = 0 := by
    intro i hi
    have hlhs : lam * (∑ u, v i u * ξ' u) = ∑ u, v i u * Matrix.mulVec T ξ' u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu := congrFun hT_ξ' u
      simp only [Pi.smul_apply, smul_eq_mul] at hu
      rw [hu]; ring
    have hrhs : (∑ u, v i u * Matrix.mulVec T ξ' u) =
        (lam * Real.exp (-S.E i / (R : ℝ))) * (∑ u, v i u * ξ' u) := by
      calc (∑ u, v i u * Matrix.mulVec T ξ' u)
          = ∑ u, v i u * (∑ s, T u s * ξ' s) := rfl
        _ = ∑ u, ∑ s, v i u * (T u s * ξ' s) := Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
        _ = ∑ s, ∑ u, v i u * (T u s * ξ' s) := Finset.sum_comm
        _ = ∑ s, (∑ u, T s u * v i u) * ξ' s := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by rw [hT_symm u s]; ring
        _ = ∑ s, Matrix.mulVec T (v i) s * ξ' s := rfl
        _ = ∑ s, ((lam * Real.exp (-S.E i / (R : ℝ))) * v i s) * ξ' s := by
            refine Finset.sum_congr rfl fun s _ => ?_
            have hi_s := congrFun (hv_eig i) s
            simp only [Pi.smul_apply, smul_eq_mul] at hi_s
            rw [hi_s]
        _ = (lam * Real.exp (-S.E i / (R : ℝ))) * (∑ s, v i s * ξ' s) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
    have heq : (lam * (1 - Real.exp (-S.E i / (R : ℝ)))) * (∑ u, v i u * ξ' u) = 0 := by
      linarith
    have hEi_pos : 0 < S.E i := S.pos_excited i hi
    have hexp_lt : Real.exp (-S.E i / (R : ℝ)) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hEi_pos) hRpos
    have hfac_ne : lam * (1 - Real.exp (-S.E i / (R : ℝ))) ≠ 0 :=
      mul_ne_zero (ne_of_gt hC.lam_pos) (sub_ne_zero.mpr (ne_of_gt hexp_lt))
    exact (mul_eq_zero.mp heq).resolve_left hfac_ne
  let c0 : ℝ := ∑ u, ξ u * ξ' u
  have hξ'_eq : ∀ s, ξ' s = c0 * ξ s := by
    intro s
    have hexp := ortho_basis_expand_vec hC.dim_eq v hv_orth ξ' s
    rw [hexp, Finset.sum_eq_single ⟨0, hM⟩]
    · simp [c0, hv0]
    · intro i _ hi; rw [hcoeff_zero i hi, zero_mul]
    · simp
  have hξ_norm : (∑ s, ξ s * ξ s) = 1 := by simpa [hv0] using hv_orth ⟨0, hM⟩ ⟨0, hM⟩
  have hξ'_norm : (∑ s, ξ' s * ξ' s) = 1 := by
    have hsum := Fintype.sum_equiv g (fun s => ξ' s * ξ' s) (fun u => ξ u * ξ u) (fun _ => rfl)
    exact hsum.trans hξ_norm
  have hc0_sq : c0 ^ 2 = 1 := by
    have h1 : (∑ s, ξ' s * ξ' s) = c0 ^ 2 * (∑ s, ξ s * ξ s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by rw [hξ'_eq s]; ring
    rw [hξ'_norm, hξ_norm, mul_one] at h1
    exact h1.symm
  have hc0_pos : 0 < c0 := by
    let s0 : SpinConfig (TorusRow w1 w2 R) := fun _ => false
    have hpos1 : 0 < ξ' s0 := hC.ξ_pos (g s0)
    have hpos2 : 0 < ξ s0 := hC.ξ_pos s0
    rw [hξ'_eq s0] at hpos1
    exact pos_of_mul_pos_left hpos1 hpos2.le
  have hc0_eq : c0 = 1 := by
    have hsub : (c0 - 1) * (c0 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hsub with h1 | h2
    · linarith
    · linarith
  have hξ_inv : ∀ s, ξ (g s) = ξ s := fun s => by
    have := hξ'_eq s
    rw [hc0_eq, one_mul] at this
    exact this
  have hπ_inv : ∀ s, π (g s) = π s := fun s => by
    simp only [π, stationaryLawOfPerron, hξ_inv]
  have hP_inv : ∀ s s', P (g s) (g s') = P s s' := fun s s' => by
    simp only [P, markovKernelOfPerron, hξ_inv, T, hT_inv]
  have hPn_inv : ∀ n s s', (P ^ n) (g s) (g s') = (P ^ n) s s' := by
    intro n
    induction n with
    | zero =>
      intro s s'
      simp only [pow_zero, Matrix.one_apply, g.injective.eq_iff]
    | succ k ih =>
      intro s s'
      rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      calc (∑ u, (P ^ k) (g s) u * P u (g s'))
          = ∑ u, (P ^ k) (g s) (g u) * P (g u) (g s') :=
            (Fintype.sum_equiv g _ (fun u => (P ^ k) (g s) u * P u (g s')) (fun _ => rfl)).symm
        _ = ∑ u, (P ^ k) s u * P u s' :=
            Finset.sum_congr rfl fun u _ => by rw [ih s u, hP_inv u s']
  have hPn_comm : ∀ n f s, Matrix.mulVec (P ^ n) (fun u => f (g u)) s =
      Matrix.mulVec (P ^ n) f (g s) := by
    intro n f s
    simp only [Matrix.mulVec, dotProduct]
    calc (∑ u, (P ^ n) s u * f (g u))
        = ∑ u, (P ^ n) (g s) (g u) * f (g u) :=
          Finset.sum_congr rfl fun u _ => by rw [hPn_inv n s u]
      _ = ∑ u, (P ^ n) (g s) u * f u :=
          Fintype.sum_equiv g _ (fun u => (P ^ n) (g s) u * f u) (fun _ => rfl)
  exact ⟨hT_comm, hξ_inv, hπ_inv, hPn_inv, hPn_comm⟩

private lemma spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := by
  cases b <;> simp [spinVal]

/-- `#100` (`torus_transfer_spatial_symmetry_and_z2_parity_sector`, Section 4.1):
For the concrete 3D Ising spatial-torus transfer matrix `torusTransferMatrix w1 w2 R β h`
(`w₁, w₂ ≥ 1`, `R ≥ 3`, `β > 0`):
1. Exact 2D spatial translation `(i₁, i₂) ↦ (i₁ + a₁, i₂ + a₂)` and both axis reflections
 `(i₁, i₂) ↦ (-i₁, i₂)` and `(i₁, i₂) ↦ (i₁, -i₂)` preserve `torusRowPotential` and
 `torusTransferMatrix`, commute with `T`, and for every concrete spectrum
 `IsConcreteTorusSpectrum w1 w2 R β h S lam ξ`, preserve `ξ` and `π` and commute with `P^n`.
2. At zero external field `h = 0`, global `ℤ₂` spin-flip (`s ↦ !s`) preserves `torusRowPotential`
 and `torusTransferMatrix`, forces `ξ (!s) = ξ s` and `π (!s) = π s`, commutes with `P^n`,
 splits every observable into `B_π`-orthogonal `P^n`-invariant even and odd parts
 (`f = f_even + f_odd`), automatically centers every odd observable (`E_π f = 0`), and gives
 spectral-gap decay `B_π f (P^{R n} f) ≤ exp(-γ n) B_π f f` and
 `B_π (P^{R n} f) (P^{R n} f) ≤ exp(-2 γ n) B_π f f` whenever `S.HasGapAtLeast γ`. -/
theorem torus_transfer_spatial_symmetry_and_z2_parity_sector_proof
    (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β : ℝ) (hβ : 0 < β) :
    letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    let Λ := TorusRow w1 w2 R
    let shiftCfg : Λ → SpinConfig Λ → SpinConfig Λ := fun a s i => s (i.1 + a.1, i.2 + a.2)
    let refl1Cfg : SpinConfig Λ → SpinConfig Λ := fun s i => s (-i.1, i.2)
    let refl2Cfg : SpinConfig Λ → SpinConfig Λ := fun s i => s (i.1, -i.2)
    let flipCfg : SpinConfig Λ → SpinConfig Λ := fun s i => !(s i)
    -- Part 1: 2D spatial translations & axis reflections (arbitrary field h)
    (∀ (h : ℝ),
      let V := torusRowPotential w1 w2 R β h
      let T := torusTransferMatrix w1 w2 R β h
      (∀ (a : Λ) (s s' : SpinConfig Λ),
        V (shiftCfg a s) = V s ∧ T (shiftCfg a s) (shiftCfg a s') = T s s') ∧
      (∀ (s s' : SpinConfig Λ),
        V (refl1Cfg s) = V s ∧ T (refl1Cfg s) (refl1Cfg s') = T s s') ∧
      (∀ (s s' : SpinConfig Λ),
        V (refl2Cfg s) = V s ∧ T (refl2Cfg s) (refl2Cfg s') = T s s') ∧
      (∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig Λ → ℝ),
        IsConcreteTorusSpectrum w1 w2 R β h S lam ξ →
        let P := markovKernelOfPerron T lam ξ
        let π := stationaryLawOfPerron ξ
        (∀ a : Λ,
          (∀ s, ξ (shiftCfg a s) = ξ s) ∧
          (∀ s, π (shiftCfg a s) = π s) ∧
          (∀ n s s', (P ^ n) (shiftCfg a s) (shiftCfg a s') = (P ^ n) s s') ∧
          (∀ n f s, Matrix.mulVec (P ^ n) (fun u => f (shiftCfg a u)) s =
            Matrix.mulVec (P ^ n) f (shiftCfg a s))) ∧
        ((∀ s, ξ (refl1Cfg s) = ξ s) ∧
         (∀ s, π (refl1Cfg s) = π s) ∧
         (∀ n s s', (P ^ n) (refl1Cfg s) (refl1Cfg s') = (P ^ n) s s') ∧
         (∀ n f s, Matrix.mulVec (P ^ n) (fun u => f (refl1Cfg u)) s =
           Matrix.mulVec (P ^ n) f (refl1Cfg s))) ∧
        ((∀ s, ξ (refl2Cfg s) = ξ s) ∧
         (∀ s, π (refl2Cfg s) = π s) ∧
         (∀ n s s', (P ^ n) (refl2Cfg s) (refl2Cfg s') = (P ^ n) s s') ∧
         (∀ n f s, Matrix.mulVec (P ^ n) (fun u => f (refl2Cfg u)) s =
           Matrix.mulVec (P ^ n) f (refl2Cfg s))))) ∧
    -- Part 2: Zero-field Z2 spin-flip invariance, even/odd sector decomposition, and odd gap decay
    (let V0 := torusRowPotential w1 w2 R β 0
     let T0 := torusTransferMatrix w1 w2 R β 0
     (∀ s s' : SpinConfig Λ,
       V0 (flipCfg s) = V0 s ∧ T0 (flipCfg s) (flipCfg s') = T0 s s') ∧
     (∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig Λ → ℝ),
       IsConcreteTorusSpectrum w1 w2 R β 0 S lam ξ →
       let P := markovKernelOfPerron T0 lam ξ
       let π := stationaryLawOfPerron ξ
       let B_π : (SpinConfig Λ → ℝ) → (SpinConfig Λ → ℝ) → ℝ := fun f g => ∑ s, π s * f s * g s
       let E_π : (SpinConfig Λ → ℝ) → ℝ := fun f => ∑ s, π s * f s
       (∀ s, ξ (flipCfg s) = ξ s) ∧
       (∀ s, π (flipCfg s) = π s) ∧
       (∀ n s s', (P ^ n) (flipCfg s) (flipCfg s') = (P ^ n) s s') ∧
       (∀ n f s, Matrix.mulVec (P ^ n) (fun u => f (flipCfg u)) s =
         Matrix.mulVec (P ^ n) f (flipCfg s)) ∧
       (∀ f : SpinConfig Λ → ℝ,
         let f_even : SpinConfig Λ → ℝ := fun s => (f s + f (flipCfg s)) / 2
         let f_odd : SpinConfig Λ → ℝ := fun s => (f s - f (flipCfg s)) / 2
         (∀ s, f s = f_even s + f_odd s) ∧
         (∀ s, f_even (flipCfg s) = f_even s) ∧
         (∀ s, f_odd (flipCfg s) = -f_odd s) ∧
         B_π f_even f_odd = 0 ∧
         B_π f f = B_π f_even f_even + B_π f_odd f_odd ∧
         (∀ n s, Matrix.mulVec (P ^ n) f_even (flipCfg s) = Matrix.mulVec (P ^ n) f_even s) ∧
         (∀ n s, Matrix.mulVec (P ^ n) f_odd (flipCfg s) = -Matrix.mulVec (P ^ n) f_odd s) ∧
         (∀ n, B_π f_even (Matrix.mulVec (P ^ n) f_odd) = 0)) ∧
       (∀ f : SpinConfig Λ → ℝ, (∀ s, f (flipCfg s) = -f s) →
         E_π f = 0 ∧
         ∀ γ : ℝ, S.HasGapAtLeast γ → ∀ n : ℕ,
           B_π f (Matrix.mulVec (P ^ (R * n)) f) ≤ Real.exp (-γ * (n : ℝ)) * B_π f f ∧
           B_π (Matrix.mulVec (P ^ (R * n)) f) (Matrix.mulVec (P ^ (R * n)) f) ≤
             Real.exp (-2 * γ * (n : ℝ)) * B_π f f) ∧
       (∃ g : ℝ,
         (∀ i : Fin M, i ≠ ⟨0, hM⟩ → g ≤ S.E i) ∧
         (∃ i : Fin M, i ≠ ⟨0, hM⟩ ∧ S.E i = g) ∧
         ∃ ψ_odd : SpinConfig Λ → ℝ,
           Monotone ψ_odd ∧ ψ_odd ≠ 0 ∧
           (∀ s, ψ_odd (flipCfg s) = -ψ_odd s) ∧
           (∀ a s, ψ_odd (shiftCfg a s) = ψ_odd s) ∧
           ∀ s, Matrix.mulVec P ψ_odd s = Real.exp (-g / (R : ℝ)) * ψ_odd s) ∧
       (∀ γ : ℝ, S.HasGapAtLeast γ ↔
         ∀ f : SpinConfig Λ → ℝ, (∀ s, f (flipCfg s) = -f s) →
           B_π f (Matrix.mulVec (P ^ R) f) ≤ Real.exp (-γ) * B_π f f))) := by
  let _ : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
  let _ : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
  let Λ := TorusRow w1 w2 R
  let shiftCfg : Λ → SpinConfig Λ → SpinConfig Λ := fun a s i => s (i.1 + a.1, i.2 + a.2)
  let refl1Cfg : SpinConfig Λ → SpinConfig Λ := fun s i => s (-i.1, i.2)
  let refl2Cfg : SpinConfig Λ → SpinConfig Λ := fun s i => s (i.1, -i.2)
  let flipCfg : SpinConfig Λ → SpinConfig Λ := fun s i => !(s i)
  -- Coordinate equivalences on Λ
  let shiftSite : Λ → Λ ≃ Λ := fun a =>
    { toFun := fun i => (i.1 + a.1, i.2 + a.2)
      invFun := fun i => (i.1 - a.1, i.2 - a.2)
      left_inv := fun i => by ext <;> simp
      right_inv := fun i => by ext <;> simp }
  let refl1Site : Λ ≃ Λ :=
    { toFun := fun i => (-i.1, i.2)
      invFun := fun i => (-i.1, i.2)
      left_inv := fun i => by ext <;> simp
      right_inv := fun i => by ext <;> simp }
  let refl1BondSite : Λ ≃ Λ :=
    { toFun := fun i => (-i.1 - 1, i.2)
      invFun := fun i => (-i.1 - 1, i.2)
      left_inv := fun i => by ext <;> simp [sub_eq_add_neg]
      right_inv := fun i => by ext <;> simp [sub_eq_add_neg] }
  let refl2Site : Λ ≃ Λ :=
    { toFun := fun i => (i.1, -i.2)
      invFun := fun i => (i.1, -i.2)
      left_inv := fun i => by ext <;> simp
      right_inv := fun i => by ext <;> simp }
  let refl2BondSite : Λ ≃ Λ :=
    { toFun := fun i => (i.1, -i.2 - 1)
      invFun := fun i => (i.1, -i.2 - 1)
      left_inv := fun i => by ext <;> simp [sub_eq_add_neg]
      right_inv := fun i => by ext <;> simp [sub_eq_add_neg] }
  -- Configuration equivalences on SpinConfig Λ
  let shiftEquiv : Λ → SpinConfig Λ ≃ SpinConfig Λ := fun a =>
    { toFun := shiftCfg a
      invFun := fun s i => s (i.1 - a.1, i.2 - a.2)
      left_inv := fun s => by funext i; simp [shiftCfg]
      right_inv := fun s => by funext i; simp [shiftCfg] }
  let refl1Equiv : SpinConfig Λ ≃ SpinConfig Λ :=
    { toFun := refl1Cfg
      invFun := refl1Cfg
      left_inv := fun s => by funext i; simp [refl1Cfg]
      right_inv := fun s => by funext i; simp [refl1Cfg] }
  let refl2Equiv : SpinConfig Λ ≃ SpinConfig Λ :=
    { toFun := refl2Cfg
      invFun := refl2Cfg
      left_inv := fun s => by funext i; simp [refl2Cfg]
      right_inv := fun s => by funext i; simp [refl2Cfg] }
  let flipEquiv : SpinConfig Λ ≃ SpinConfig Λ :=
    { toFun := flipCfg
      invFun := flipCfg
      left_inv := fun s => by funext i; simp [flipCfg]
      right_inv := fun s => by funext i; simp [flipCfg] }
  refine ⟨?_, ?_⟩
  · -- Part 1: spatial translations & reflections for arbitrary h
    intro h
    have hV_shift : ∀ (a : Λ) (s : SpinConfig Λ),
        torusRowPotential w1 w2 R β h (shiftCfg a s) = torusRowPotential w1 w2 R β h s := by
      intro a s
      unfold torusRowPotential
      have hb : (∑ i : Λ,
          (spinVal (shiftCfg a s i) * spinVal (shiftCfg a s (i.1 + 1, i.2)) +
           spinVal (shiftCfg a s i) * spinVal (shiftCfg a s (i.1, i.2 + 1)))) =
          ∑ j : Λ,
            (spinVal (s j) * spinVal (s (j.1 + 1, j.2)) +
             spinVal (s j) * spinVal (s (j.1, j.2 + 1))) := by
        refine Fintype.sum_equiv (shiftSite a) _ _ fun i => ?_
        dsimp only [shiftCfg, shiftSite, Equiv.coe_fn_mk]
        have h1 : i.1 + 1 + a.1 = i.1 + a.1 + 1 := by ring
        have h2 : i.2 + 1 + a.2 = i.2 + a.2 + 1 := by ring
        rw [h1, h2]
      have hf : (∑ i : Λ, spinVal (shiftCfg a s i)) = ∑ j : Λ, spinVal (s j) :=
        Fintype.sum_equiv (shiftSite a) _ _ fun _ => rfl
      rw [hb, hf]
    have hT_shift : ∀ (a : Λ) (s s' : SpinConfig Λ),
        torusTransferMatrix w1 w2 R β h (shiftCfg a s) (shiftCfg a s') =
        torusTransferMatrix w1 w2 R β h s s' := by
      intro a s s'
      unfold torusTransferMatrix
      rw [hV_shift a s, hV_shift a s']
      have hinter : (∑ i : Λ, spinVal (shiftCfg a s i) * spinVal (shiftCfg a s' i)) =
          ∑ j : Λ, spinVal (s j) * spinVal (s' j) :=
        Fintype.sum_equiv (shiftSite a) _ _ fun _ => rfl
      rw [hinter]
    have hV_refl1 : ∀ (s : SpinConfig Λ),
        torusRowPotential w1 w2 R β h (refl1Cfg s) = torusRowPotential w1 w2 R β h s := by
      intro s
      unfold torusRowPotential
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hb1 : (∑ i : Λ, spinVal (refl1Cfg s i) * spinVal (refl1Cfg s (i.1 + 1, i.2))) =
          ∑ j : Λ, spinVal (s j) * spinVal (s (j.1 + 1, j.2)) := by
        refine Fintype.sum_equiv refl1BondSite _ _ fun i => ?_
        dsimp only [refl1Cfg, refl1BondSite, Equiv.coe_fn_mk]
        have h1 : -(i.1 + 1) = -i.1 - 1 := by ring
        have h2 : -i.1 - 1 + 1 = -i.1 := by ring
        rw [h1, h2, mul_comm]
      have hb2 : (∑ i : Λ, spinVal (refl1Cfg s i) * spinVal (refl1Cfg s (i.1, i.2 + 1))) =
          ∑ j : Λ, spinVal (s j) * spinVal (s (j.1, j.2 + 1)) :=
        Fintype.sum_equiv refl1Site _ _ fun _ => rfl
      have hf : (∑ i : Λ, spinVal (refl1Cfg s i)) = ∑ j : Λ, spinVal (s j) :=
        Fintype.sum_equiv refl1Site _ _ fun _ => rfl
      rw [hb1, hb2, hf]
    have hT_refl1 : ∀ (s s' : SpinConfig Λ),
        torusTransferMatrix w1 w2 R β h (refl1Cfg s) (refl1Cfg s') =
        torusTransferMatrix w1 w2 R β h s s' := by
      intro s s'
      unfold torusTransferMatrix
      rw [hV_refl1 s, hV_refl1 s']
      have hinter : (∑ i : Λ, spinVal (refl1Cfg s i) * spinVal (refl1Cfg s' i)) =
          ∑ j : Λ, spinVal (s j) * spinVal (s' j) :=
        Fintype.sum_equiv refl1Site _ _ fun _ => rfl
      rw [hinter]
    have hV_refl2 : ∀ (s : SpinConfig Λ),
        torusRowPotential w1 w2 R β h (refl2Cfg s) = torusRowPotential w1 w2 R β h s := by
      intro s
      unfold torusRowPotential
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hb1 : (∑ i : Λ, spinVal (refl2Cfg s i) * spinVal (refl2Cfg s (i.1 + 1, i.2))) =
          ∑ j : Λ, spinVal (s j) * spinVal (s (j.1 + 1, j.2)) :=
        Fintype.sum_equiv refl2Site _ _ fun _ => rfl
      have hb2 : (∑ i : Λ, spinVal (refl2Cfg s i) * spinVal (refl2Cfg s (i.1, i.2 + 1))) =
          ∑ j : Λ, spinVal (s j) * spinVal (s (j.1, j.2 + 1)) := by
        refine Fintype.sum_equiv refl2BondSite _ _ fun i => ?_
        dsimp only [refl2Cfg, refl2BondSite, Equiv.coe_fn_mk]
        have h1 : -(i.2 + 1) = -i.2 - 1 := by ring
        have h2 : -i.2 - 1 + 1 = -i.2 := by ring
        rw [h1, h2, mul_comm]
      have hf : (∑ i : Λ, spinVal (refl2Cfg s i)) = ∑ j : Λ, spinVal (s j) :=
        Fintype.sum_equiv refl2Site _ _ fun _ => rfl
      rw [hb1, hb2, hf]
    have hT_refl2 : ∀ (s s' : SpinConfig Λ),
        torusTransferMatrix w1 w2 R β h (refl2Cfg s) (refl2Cfg s') =
        torusTransferMatrix w1 w2 R β h s s' := by
      intro s s'
      unfold torusTransferMatrix
      rw [hV_refl2 s, hV_refl2 s']
      have hinter : (∑ i : Λ, spinVal (refl2Cfg s i) * spinVal (refl2Cfg s' i)) =
          ∑ j : Λ, spinVal (s j) * spinVal (s' j) :=
        Fintype.sum_equiv refl2Site _ _ fun _ => rfl
      rw [hinter]
    refine ⟨fun a s s' => ⟨hV_shift a s, hT_shift a s s'⟩,
      fun s s' => ⟨hV_refl1 s, hT_refl1 s s'⟩,
      fun s s' => ⟨hV_refl2 s, hT_refl2 s s'⟩, ?_⟩
    intro M hM S lam ξ hC
    refine ⟨fun a => ?_, ?_, ?_⟩
    · have hinv := perron_and_markov_invariant_of_equiv w1 w2 R hw1 hw2 hR β h S lam ξ
        (neZero_mul_of_ge hw1 hR) (neZero_mul_of_ge hw2 hR) hC (shiftEquiv a) (hT_shift a)
      exact ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩
    · have hinv := perron_and_markov_invariant_of_equiv w1 w2 R hw1 hw2 hR β h S lam ξ
        (neZero_mul_of_ge hw1 hR) (neZero_mul_of_ge hw2 hR) hC refl1Equiv hT_refl1
      exact ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩
    · have hinv := perron_and_markov_invariant_of_equiv w1 w2 R hw1 hw2 hR β h S lam ξ
        (neZero_mul_of_ge hw1 hR) (neZero_mul_of_ge hw2 hR) hC refl2Equiv hT_refl2
      exact ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩
  · -- Part 2: Zero-field Z2 spin-flip invariance, even/odd sector decomposition, and odd gap decay
    have hV_flip : ∀ s : SpinConfig Λ,
        torusRowPotential w1 w2 R β 0 (flipCfg s) = torusRowPotential w1 w2 R β 0 s := by
      intro s
      unfold torusRowPotential
      simp only [zero_mul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [flipCfg, spinVal_not, neg_mul_neg]
    have hT_flip : ∀ s s' : SpinConfig Λ,
        torusTransferMatrix w1 w2 R β 0 (flipCfg s) (flipCfg s') =
        torusTransferMatrix w1 w2 R β 0 s s' := by
      intro s s'
      unfold torusTransferMatrix
      rw [hV_flip s, hV_flip s']
      have hinter : (∑ i : Λ, spinVal (flipCfg s i) * spinVal (flipCfg s' i)) =
          ∑ i : Λ, spinVal (s i) * spinVal (s' i) :=
        Finset.sum_congr rfl fun i _ => by simp only [flipCfg, spinVal_not, neg_mul_neg]
      rw [hinter]
    refine ⟨fun s s' => ⟨hV_flip s, hT_flip s s'⟩, ?_⟩
    intro M hM S lam ξ hC
    have hinv := perron_and_markov_invariant_of_equiv w1 w2 R hw1 hw2 hR β 0 S lam ξ
      (neZero_mul_of_ge hw1 hR) (neZero_mul_of_ge hw2 hR) hC flipEquiv hT_flip
    let T0 := torusTransferMatrix w1 w2 R β 0
    let P := markovKernelOfPerron T0 lam ξ
    let π := stationaryLawOfPerron ξ
    let B_π : (SpinConfig Λ → ℝ) → (SpinConfig Λ → ℝ) → ℝ := fun f g => ∑ s, π s * f s * g s
    let E_π : (SpinConfig Λ → ℝ) → ℝ := fun f => ∑ s, π s * f s
    have hξ_flip : ∀ s, ξ (flipCfg s) = ξ s := hinv.2.1
    have hπ_flip : ∀ s, π (flipCfg s) = π s := hinv.2.2.1
    have hPn_flip : ∀ n s s', (P ^ n) (flipCfg s) (flipCfg s') = (P ^ n) s s' := hinv.2.2.2.1
    have hPn_comm : ∀ n f s, Matrix.mulVec (P ^ n) (fun u => f (flipCfg u)) s =
        Matrix.mulVec (P ^ n) f (flipCfg s) := hinv.2.2.2.2
    have hflip_invol : ∀ s, flipCfg (flipCfg s) = s := fun s => by funext i; simp [flipCfg]
    have hodd_sum_zero : ∀ g : SpinConfig Λ → ℝ, (∀ s, g (flipCfg s) = -g s) →
        (∑ s, π s * g s) = 0 := by
      intro g hg
      have hneg : (∑ s, π s * g s) = -(∑ s, π s * g s) := by
        calc (∑ s, π s * g s)
            = ∑ s, π (flipCfg s) * g (flipCfg s) :=
              (Fintype.sum_equiv flipEquiv _ (fun s => π s * g s) (fun _ => rfl)).symm
          _ = ∑ s, π s * (-g s) := Finset.sum_congr rfl fun s _ => by rw [hπ_flip s, hg s]
          _ = ∑ s, -(π s * g s) := Finset.sum_congr rfl fun s _ => by ring
          _ = -(∑ s, π s * g s) := by rw [Finset.sum_neg_distrib]
      linarith
    have h89 := (torus_transfer_concrete_reflection_positivity_and_semigroup_proof
      w1 w2 R hw1 hw2 hR β 0 hβ).2 S lam ξ hC
    have hV_shift0 : ∀ (a : Λ) (s : SpinConfig Λ),
        torusRowPotential w1 w2 R β 0 (shiftCfg a s) = torusRowPotential w1 w2 R β 0 s := by
      intro a s
      unfold torusRowPotential
      simp only [zero_mul, add_zero]
      congr 1
      refine Fintype.sum_equiv (shiftSite a) _ _ fun i => ?_
      dsimp only [shiftCfg, shiftSite, Equiv.coe_fn_mk]
      have h1 : i.1 + 1 + a.1 = i.1 + a.1 + 1 := by ring
      have h2 : i.2 + 1 + a.2 = i.2 + a.2 + 1 := by ring
      rw [h1, h2]
    have hT_shift0 : ∀ (a : Λ) (s s' : SpinConfig Λ),
        torusTransferMatrix w1 w2 R β 0 (shiftCfg a s) (shiftCfg a s') =
        torusTransferMatrix w1 w2 R β 0 s s' := by
      intro a s s'
      unfold torusTransferMatrix
      rw [hV_shift0 a s, hV_shift0 a s']
      have hinter : (∑ i : Λ, spinVal (shiftCfg a s i) * spinVal (shiftCfg a s' i)) =
          ∑ j : Λ, spinVal (s j) * spinVal (s' j) :=
        Fintype.sum_equiv (shiftSite a) _ _ fun _ => rfl
      rw [hinter]
    have hP_shift0 : ∀ (a : Λ) (f : SpinConfig Λ → ℝ) (s : SpinConfig Λ),
        Matrix.mulVec P (fun u => f (shiftCfg a u)) s = Matrix.mulVec P f (shiftCfg a s) := by
      intro a f s
      have hs := perron_and_markov_invariant_of_equiv w1 w2 R hw1 hw2 hR β 0 S lam ξ
        (neZero_mul_of_ge hw1 hR) (neZero_mul_of_ge hw2 hR) hC (shiftEquiv a) (hT_shift0 a)
      simpa [P, T0, pow_one, shiftEquiv] using hs.2.2.2.2 1 f s
    have hodd_decay : ∀ f : SpinConfig Λ → ℝ, (∀ s, f (flipCfg s) = -f s) →
        E_π f = 0 ∧
        ∀ γ : ℝ, S.HasGapAtLeast γ → ∀ n : ℕ,
          B_π f (Matrix.mulVec (P ^ (R * n)) f) ≤ Real.exp (-γ * (n : ℝ)) * B_π f f ∧
          B_π (Matrix.mulVec (P ^ (R * n)) f) (Matrix.mulVec (P ^ (R * n)) f) ≤
            Real.exp (-2 * γ * (n : ℝ)) * B_π f f := by
      intro f hf_odd
      have hE0 : E_π f = 0 := hodd_sum_zero f hf_odd
      refine ⟨hE0, ?_⟩
      intro γ hgap n
      have hdec1 := (h89.2.2.2.2.2.1 γ).mp hgap f hE0 n
      have hdec2 := h89.2.2.2.2.2.2 γ hgap f n
      have hE0' : (∑ s, stationaryLawOfPerron ξ s * f s) = 0 := hE0
      have hdec2' :
          B_π (Matrix.mulVec (P ^ (R * n)) f) (Matrix.mulVec (P ^ (R * n)) f) ≤
            Real.exp (-2 * γ * (n : ℝ)) * B_π f f := by
        simpa [B_π, P, T0, π, hE0'] using hdec2
      exact ⟨hdec1, hdec2'⟩
    have hodd_exc :
        ∃ g : ℝ,
          (∀ i : Fin M, i ≠ ⟨0, hM⟩ → g ≤ S.E i) ∧
          (∃ i : Fin M, i ≠ ⟨0, hM⟩ ∧ S.E i = g) ∧
          ∃ ψ_odd : SpinConfig Λ → ℝ,
            Monotone ψ_odd ∧ ψ_odd ≠ 0 ∧
            (∀ s, ψ_odd (flipCfg s) = -ψ_odd s) ∧
            (∀ a s, ψ_odd (shiftCfg a s) = ψ_odd s) ∧
            ∀ s, Matrix.mulVec P ψ_odd s = Real.exp (-g / (R : ℝ)) * ψ_odd s := by
      have hM_eq : M = Fintype.card (SpinConfig Λ) := hC.dim_eq
      subst hM_eq
      have hM2 : 2 ≤ Fintype.card (SpinConfig Λ) := by
        have hlt : 1 < Fintype.card (SpinConfig Λ) :=
          Fintype.one_lt_card_iff.mpr ⟨fun _ => false, fun _ => true, fun heq => by
            have h0 := congrFun heq ((0 : ZMod (w1 * R)), (0 : ZMod (w2 * R)))
            exact Bool.false_ne_true h0⟩
        omega
      let g : ℝ := S.firstPositiveEig hM2
      have hne_exc : (Finset.univ.erase (⟨0, hM⟩ : Fin (Fintype.card (SpinConfig Λ)))).Nonempty := by
        refine ⟨⟨1, lt_of_lt_of_le (by decide : 1 < 2) hM2⟩, ?_⟩
        simp [Fin.ext_iff]
      have hg_le : ∀ i : Fin (Fintype.card (SpinConfig Λ)), i ≠ ⟨0, hM⟩ → g ≤ S.E i := fun i hi =>
        Finset.inf'_le S.E (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      have hg_att : ∃ i : Fin (Fintype.card (SpinConfig Λ)), i ≠ ⟨0, hM⟩ ∧ S.E i = g := by
        obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_inf' hne_exc S.E
        exact ⟨i, (Finset.mem_erase.mp hi_mem).1, hi_eq.symm⟩
      obtain ⟨ψ, hψ_mono, hψ_ne, hψ_cent, hψ_eig, _, _⟩ :=
        torus_increasing_first_excited_eigenfunction_proof w1 w2 R hw1 hw2 hR β 0 hβ hM2 S lam ξ hC
      let ψ1 : SpinConfig Λ → ℝ := fun s => ψ s - ψ (flipCfg s)
      have hψ1_mono : Monotone ψ1 := by
        intro s1 s2 hle
        have hflip_anti : flipCfg s2 ≤ flipCfg s1 := fun i => by
          have hi : s1 i ≤ s2 i := hle i
          cases h1 : s1 i <;> cases h2 : s2 i
          · simp [flipCfg, h1, h2]
          · simp [flipCfg, h1, h2]
          · rw [h1, h2] at hi; exact absurd (hi rfl) Bool.false_ne_true
          · simp [flipCfg, h1, h2]
        have h1 := hψ_mono hle
        have h2 := hψ_mono hflip_anti
        dsimp only [ψ1]; linarith
      have hψ1_odd : ∀ s, ψ1 (flipCfg s) = -ψ1 s := fun s => by
        dsimp only [ψ1]; rw [hflip_invol]; ring
      have hψ1_pos_top : 0 < ψ1 (fun _ => true) := by
        have hbot_le_top : ψ (fun _ => false) ≤ ψ (fun _ => true) :=
          hψ_mono (fun _ => Bool.false_le _)
        have hlt : ψ (fun _ => false) < ψ (fun _ => true) := by
          by_contra hge
          have heq : ψ (fun _ => false) = ψ (fun _ => true) := le_antisymm hbot_le_top (le_of_not_gt hge)
          have hconst : ∀ s : SpinConfig Λ, ψ s = ψ (fun _ => false) := fun s =>
            le_antisymm (le_trans (hψ_mono (fun _ => Bool.le_true _)) heq.ge)
              (hψ_mono (fun _ => Bool.false_le _))
          have hsum : (∑ s, π s * ψ s) = ψ (fun _ => false) := by
            calc (∑ s, π s * ψ s)
                = ∑ s, π s * ψ (fun _ => false) := Finset.sum_congr rfl fun s _ => by rw [hconst s]
              _ = (∑ s, π s) * ψ (fun _ => false) := (Finset.sum_mul _ _ _).symm
              _ = 1 * ψ (fun _ => false) := by rw [h89.1.2.1]
              _ = ψ (fun _ => false) := one_mul _
          have hc0 : ψ (fun _ => false) = 0 := by
            have hc' : (∑ s, π s * ψ s) = 0 := hψ_cent
            linarith
          apply hψ_ne
          funext s
          rw [hconst s, hc0]
          rfl
        dsimp only [ψ1]
        have hfl : flipCfg (fun _ => true) = (fun _ => false) := by funext i; simp [flipCfg]
        rw [hfl]
        linarith
      have hψ1_eig : ∀ s, Matrix.mulVec P ψ1 s = Real.exp (-g / (R : ℝ)) * ψ1 s := by
        intro s
        have hP1 : Matrix.mulVec P ψ s = Real.exp (-g / (R : ℝ)) * ψ s := hψ_eig s
        have hP2 : Matrix.mulVec P (fun u => ψ (flipCfg u)) s =
            Real.exp (-g / (R : ℝ)) * ψ (flipCfg s) := by
          have hc := hPn_comm 1 ψ s
          simp only [pow_one] at hc
          rw [hc]
          exact hψ_eig (flipCfg s)
        have hsub : Matrix.mulVec P ψ1 s =
            Matrix.mulVec P ψ s - Matrix.mulVec P (fun u => ψ (flipCfg u)) s := by
          simp only [Matrix.mulVec, dotProduct, ψ1, mul_sub, Finset.sum_sub_distrib]
        rw [hsub, hP1, hP2]
        dsimp only [ψ1]; ring
      let ψ_odd : SpinConfig Λ → ℝ := fun s => ∑ a : Λ, ψ1 (shiftCfg a s)
      have hψo_mono : Monotone ψ_odd := fun s1 s2 hle =>
        Finset.sum_le_sum fun a _ => hψ1_mono (fun i => hle (i.1 + a.1, i.2 + a.2))
      have hψo_ne : ψ_odd ≠ 0 := by
        intro h0
        have htop : ψ_odd (fun _ => true) = (Fintype.card Λ : ℝ) * ψ1 (fun _ => true) := by
          dsimp only [ψ_odd]
          have hconst : ∀ a : Λ, shiftCfg a (fun _ => true) = (fun _ => true) := fun _ => rfl
          simp_rw [hconst]
          simp
        have hcard_pos : (0 : ℝ) < (Fintype.card Λ : ℝ) := by
          exact_mod_cast (Fintype.card_pos_iff.mpr ⟨((0 : ZMod (w1 * R)), (0 : ZMod (w2 * R)))⟩)
        have hpos : 0 < ψ_odd (fun _ => true) := by rw [htop]; exact mul_pos hcard_pos hψ1_pos_top
        have hzero : ψ_odd (fun _ => true) = 0 := congrFun h0 (fun _ => true)
        linarith
      have hψo_odd : ∀ s, ψ_odd (flipCfg s) = -ψ_odd s := by
        intro s
        dsimp only [ψ_odd]
        have hcomm : ∀ a : Λ, shiftCfg a (flipCfg s) = flipCfg (shiftCfg a s) := fun _ => rfl
        simp_rw [hcomm, hψ1_odd, Finset.sum_neg_distrib]
      have hψo_shift : ∀ a s, ψ_odd (shiftCfg a s) = ψ_odd s := by
        intro a s
        dsimp only [ψ_odd]
        refine Fintype.sum_equiv (shiftSite a) _ _ fun b => ?_
        dsimp only [shiftCfg, shiftSite, Equiv.coe_fn_mk]
        congr 1; funext i
        have h1 : i.1 + b.1 + a.1 = i.1 + (b.1 + a.1) := by ring
        have h2 : i.2 + b.2 + a.2 = i.2 + (b.2 + a.2) := by ring
        rw [h1, h2]
      have hψo_eig : ∀ s, Matrix.mulVec P ψ_odd s = Real.exp (-g / (R : ℝ)) * ψ_odd s := by
        intro s
        calc Matrix.mulVec P ψ_odd s
            = ∑ u, P s u * ∑ a : Λ, ψ1 (shiftCfg a u) := rfl
          _ = ∑ u, ∑ a : Λ, P s u * ψ1 (shiftCfg a u) :=
              Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
          _ = ∑ a : Λ, ∑ u, P s u * ψ1 (shiftCfg a u) := Finset.sum_comm
          _ = ∑ a : Λ, Matrix.mulVec P (fun u => ψ1 (shiftCfg a u)) s := rfl
          _ = ∑ a : Λ, Matrix.mulVec P ψ1 (shiftCfg a s) :=
              Finset.sum_congr rfl fun a _ => hP_shift0 a ψ1 s
          _ = ∑ a : Λ, Real.exp (-g / (R : ℝ)) * ψ1 (shiftCfg a s) :=
              Finset.sum_congr rfl fun a _ => hψ1_eig (shiftCfg a s)
          _ = Real.exp (-g / (R : ℝ)) * ψ_odd s := (Finset.mul_sum _ _ _).symm
      exact ⟨g, hg_le, hg_att, ψ_odd, hψo_mono, hψo_ne, hψo_odd, hψo_shift, hψo_eig⟩
    refine ⟨hξ_flip, hπ_flip, hPn_flip, hPn_comm, ?_, hodd_decay, hodd_exc, ?_⟩
    · intro f
      let f_even : SpinConfig Λ → ℝ := fun s => (f s + f (flipCfg s)) / 2
      let f_odd : SpinConfig Λ → ℝ := fun s => (f s - f (flipCfg s)) / 2
      have hdecomp : ∀ s, f s = f_even s + f_odd s := fun s => by dsimp only [f_even, f_odd]; ring
      have heven : ∀ s, f_even (flipCfg s) = f_even s := fun s => by
        dsimp only [f_even]; rw [hflip_invol]; ring
      have hodd : ∀ s, f_odd (flipCfg s) = -f_odd s := fun s => by
        dsimp only [f_odd]; rw [hflip_invol]; ring
      have horth : B_π f_even f_odd = 0 := by
        have hprod_odd : ∀ s, (f_even s * f_odd s) = -(f_even (flipCfg s) * f_odd (flipCfg s)) :=
          fun s => by rw [heven s, hodd s]; ring
        have hzero := hodd_sum_zero (fun s => f_even s * f_odd s)
          (fun s => by rw [heven s, hodd s]; ring)
        simpa [B_π, mul_assoc] using hzero
      have hpyth : B_π f f = B_π f_even f_even + B_π f_odd f_odd := by
        have hsum : B_π f f = B_π f_even f_even + 2 * B_π f_even f_odd + B_π f_odd f_odd := by
          dsimp only [B_π]
          have hterm : ∀ s, π s * f s * f s =
              (π s * f_even s * f_even s) + 2 * (π s * f_even s * f_odd s) +
                (π s * f_odd s * f_odd s) := fun s => by
            rw [hdecomp s]; ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsum, horth]; ring
      have hPn_even : ∀ n s, Matrix.mulVec (P ^ n) f_even (flipCfg s) =
          Matrix.mulVec (P ^ n) f_even s := by
        intro n s
        rw [← hPn_comm n f_even s]
        congr 1; funext u; exact heven u
      have hPn_odd : ∀ n s, Matrix.mulVec (P ^ n) f_odd (flipCfg s) =
          -Matrix.mulVec (P ^ n) f_odd s := by
        intro n s
        rw [← hPn_comm n f_odd s]
        have hfun : (fun u => f_odd (flipCfg u)) = -f_odd := by funext u; exact hodd u
        rw [hfun, Matrix.mulVec_neg, Pi.neg_apply]
      have horth_n : ∀ n, B_π f_even (Matrix.mulVec (P ^ n) f_odd) = 0 := by
        intro n
        have hzero := hodd_sum_zero (fun s => f_even s * Matrix.mulVec (P ^ n) f_odd s)
          (fun s => by rw [heven s, hPn_odd n s]; ring)
        simpa [B_π, mul_assoc] using hzero
      exact ⟨hdecomp, heven, hodd, horth, hpyth, hPn_even, hPn_odd, horth_n⟩
    · -- Exact odd-sector spectral-gap equivalence at h = 0
      intro γ
      constructor
      · intro hgap f hf_odd
        have h1 := ((hodd_decay f hf_odd).2 γ hgap 1).1
        simpa using h1
      · intro hodd_bd
        obtain ⟨g, hg_le, _, ψ_odd, _, hψo_ne, hψo_odd, _, hψo_eig⟩ := hodd_exc
        have hpow_eig : ∀ k : ℕ, Matrix.mulVec (P ^ k) ψ_odd =
            (Real.exp (-g / (R : ℝ))) ^ k • ψ_odd := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
            funext s
            have hsmul : Matrix.mulVec P ((Real.exp (-g / (R : ℝ))) ^ k • ψ_odd) s =
                (Real.exp (-g / (R : ℝ))) ^ k * Matrix.mulVec P ψ_odd s := by
              simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by ring
            rw [hsmul, hψo_eig s]
            simp only [Pi.smul_apply, smul_eq_mul, pow_succ']
            ring
        have hR_eig : Matrix.mulVec (P ^ R) ψ_odd = Real.exp (-g) • ψ_odd := by
          have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
          have hexp : (Real.exp (-g / (R : ℝ))) ^ R = Real.exp (-g) := by
            rw [← Real.exp_nat_mul]
            congr 1
            field_simp [hRpos.ne']
          rw [hpow_eig R, hexp]
        have hB_pos : 0 < B_π ψ_odd ψ_odd := by
          have hne_s : ∃ s0 : SpinConfig Λ, ψ_odd s0 ≠ 0 := by
            by_contra hall
            apply hψo_ne; funext s
            by_contra hs; exact hall ⟨s, hs⟩
          obtain ⟨s0, hs0⟩ := hne_s
          refine Finset.sum_pos' (fun s _ => ?_) ⟨s0, Finset.mem_univ s0, ?_⟩
          · have : π s * ψ_odd s * ψ_odd s = π s * (ψ_odd s) ^ 2 := by ring
            rw [this]; exact mul_nonneg (h89.1.1 s).le (sq_nonneg _)
          · have : π s0 * ψ_odd s0 * ψ_odd s0 = π s0 * (ψ_odd s0) ^ 2 := by ring
            rw [this]; exact mul_pos (h89.1.1 s0) (sq_pos_of_ne_zero hs0)
        have hB_eval : B_π ψ_odd (Matrix.mulVec (P ^ R) ψ_odd) = Real.exp (-g) * B_π ψ_odd ψ_odd := by
          rw [hR_eig]
          dsimp only [B_π]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
        have hle : B_π ψ_odd (Matrix.mulVec (P ^ R) ψ_odd) ≤ Real.exp (-γ) * B_π ψ_odd ψ_odd :=
          hodd_bd ψ_odd hψo_odd
        rw [hB_eval] at hle
        have hexp_le : Real.exp (-g) ≤ Real.exp (-γ) := le_of_mul_le_mul_right hle hB_pos
        have hγ_le_g : γ ≤ g := by
          have := Real.exp_le_exp.mp hexp_le
          linarith
        intro i hi
        exact le_trans hγ_le_g (hg_le i hi)

end IsingStableParticles.Proofs
