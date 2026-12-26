-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.Wave8Group3ReindexAndHuangRatio
public import IsingStableParticles.Proofs.Wave8Lemma42ConcentricCubes
public import IsingStableParticles.Proofs.Wave9FreeCubeTorusIso

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-!
# concentric-cube bridge: Concentric-Cube Arbitrary-Patch Free-Cube Transfer & Huang (I3) Discharge

Closes the concentric-cube local-specification gap between the concrete `ℤ³` free-cube inputs
(bulk Gibbs matching at radius `rad_L = (w * R + 39) / 40` and Huang Cor. 14.10 `(I3)` on the
free cube `Q_{4R}(0)`) and the exact `h_local_concentric_dlr` premise of Lemma 4.2
(`Wave8Lemma42ConcentricCubes` / `Wave9SingleCutCylinderBoundary`), plus the exact algebraic
bridge from `(I3)` into Section 4 (torus spectrum) (`Wave9FreeCubeTorusIso`):

1. **`torus_box_free_cube_arbitrary_patch_condExpect_transfer_proof`** (standalone):
 Generalizes the fixed `R × R` patch correspondence to ANY 3D, possibly clipped or empty subset
 `D ⊆ Int_c` around any center `c` in `torusBoxModel W₁ W₂ W₃ R` (`1 ≤ rad`, `2 * rad < Wᵢ * R`),
 proving exact `condExpect` transfer to the concrete non-periodic free `ℤ³` cube `M_free`
 (both unpinned and with arbitrary prefix pins `C`).

2. **`pinnedPrefixModel_condExpect_and_marginal_eq_condExpect_proof`** &
 **`huang_I3_cubePts_to_free_cube_pinned_ratio_proof`** (standalone):
 Exact identity `(pinnedPrefixModel M C ηC).condExpect S b indD = M.condExpect (C ∪ S) η indD`
 and `∑ σ ∈ pinConfigs D τD, (pinnedPrefixModel M C ηC).prob σ = M.condExpect C ηC indD` for
 disjoint `D, C`, together with the canonical bijection `Fin (2 * r + 1)³ ≃ Q_r(0)` transferring
 the `Q_{4R}(0)` Huang Cor. 14.10 conditional-expectation ratio `(I3)` directly to BOTH the
 `pinnedPrefixModel` joint-marginal ratio (Section 4 (torus spectrum)) and uniform boundary bounds (Section 4.2),
 automatically proving `c_lo ≤ c_hi` and `1 ≤ c_hi / c_lo`.

3. **`sec4_concentric_cubes_pinned_small_cube_ratio_from_huang_proof`** (standalone):
 Discharges Part (ii) of `h_local_concentric_dlr` (`A_pat0` and `S_s0` at `rad_s = 4 * R`,
 covering 3D possibly clipped patches) directly from Huang Cor. 14.10 `(I3)`.

4. **`sec4_concentric_cubes_local_dlr_from_free_cube_and_huang_proof`** (conditional Section 4.2 bridge):
 Discharges BOTH halves of `h_local_concentric_dlr` — unpinned `(L_pat0 b, S_L0 b)` at
 `rad_L = (w * R + 39) / 40` (including clipped and empty face patches) AND pinned
 `(A_pat0 a, S_s0 a)` at `rad_s = 4 * R` — directly from the free-cube bulk match on arbitrary
 `U ⊆ V_L` inside `Q_R(0) ∩ FreeInt` and Huang Cor. 14.10 `(I3)`.
-/

/-! ### Part 1: Local-Specification `condExpect` Reindexing & 1D `ZMod` Distance Helpers -/

private def distNat_pc (x y : ℕ) : ℕ :=
  if y ≤ x then x - y else y - x

private lemma finiteIsing_hamiltonian_split_pc {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (Int Bd : Finset V) (hdisj : Disjoint Int Bd)
    (hsep : ∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Bd → M.J x y = 0)
    (b : SpinConfig Bd) (σ : SpinConfig V) (hσ : ∀ v : Bd, σ v.1 = b v) :
    M.hamiltonian σ =
      ((1 / 2 : ℝ) * (∑ x : Int, ∑ y : Int, M.J x.1 y.1 * spinVal (σ x.1) * spinVal (σ y.1)) +
        (∑ x : Int, ∑ y : Bd, M.J x.1 y.1 * spinVal (σ x.1) * spinVal (b y)) +
        (∑ x : Int, M.h x.1 * spinVal (σ x.1))) +
      ((1 / 2 : ℝ) * (∑ x ∈ Finset.univ \ Int, ∑ y ∈ Finset.univ \ Int,
          M.J x y * spinVal (σ x) * spinVal (σ y)) +
        ∑ x ∈ Finset.univ \ Int, M.h x * spinVal (σ x)) := by
  unfold FiniteIsingModel.hamiltonian
  have hcompl_union : Int ∪ (Finset.univ \ Int) = Finset.univ := by ext x; simp
  have hcompl_disj : Disjoint Int (Finset.univ \ Int) := disjoint_sdiff_self_right
  have hbd_sub : Bd ⊆ Finset.univ \ Int := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdisj hx⟩
  have hrest_union : Bd ∪ ((Finset.univ \ Int) \ Bd) = Finset.univ \ Int :=
    Finset.union_sdiff_of_subset hbd_sub
  have hrest_disj : Disjoint Bd ((Finset.univ \ Int) \ Bd) := disjoint_sdiff_self_right
  have hlin : (∑ x : V, M.h x * spinVal (σ x)) =
      (∑ x : Int, M.h x.1 * spinVal (σ x.1)) +
      ∑ x ∈ Finset.univ \ Int, M.h x * spinVal (σ x) := by
    conv_lhs => rw [← hcompl_union]
    rw [Finset.sum_union hcompl_disj, ← Finset.sum_coe_sort Int]
  have hquad_x :
      (∑ x : V, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) =
      (∑ x ∈ Int, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) +
      (∑ x ∈ Finset.univ \ Int, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) := by
    rw [← Finset.sum_union hcompl_disj, hcompl_union]
  have hquad_in :
      (∑ x ∈ Int, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) =
      (∑ x : Int, ∑ y : Int, M.J x.1 y.1 * spinVal (σ x.1) * spinVal (σ y.1)) +
      (∑ x : Int, ∑ y : Bd, M.J x.1 y.1 * spinVal (σ x.1) * spinVal (b y)) := by
    have h1 : ∀ x ∈ Int,
        (∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        (∑ y ∈ Int, M.J x y * spinVal (σ x) * spinVal (σ y)) +
        (∑ y ∈ Bd, M.J x y * spinVal (σ x) * spinVal (σ y)) := by
      intro x hx
      conv_lhs => rw [← hcompl_union]
      rw [Finset.sum_union hcompl_disj, ← hrest_union, Finset.sum_union hrest_disj]
      have hzero : ∑ y ∈ (Finset.univ \ Int) \ Bd, M.J x y * spinVal (σ x) * spinVal (σ y) = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        have hy_not : y ∉ Int ∪ Bd := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hy ⊢
          exact ⟨hy.1, hy.2⟩
        simp [hsep x hx y hy_not]
      rw [hzero, add_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_coe_sort Int]
      exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort Int _).symm
    · rw [← Finset.sum_coe_sort Int]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_coe_sort Bd]
      exact Finset.sum_congr rfl fun y _ => by rw [hσ y]
  have hquad_out :
      (∑ x ∈ Finset.univ \ Int, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) =
      (∑ x : Int, ∑ y : Bd, M.J x.1 y.1 * spinVal (σ x.1) * spinVal (b y)) +
      (∑ x ∈ Finset.univ \ Int, ∑ y ∈ Finset.univ \ Int,
        M.J x y * spinVal (σ x) * spinVal (σ y)) := by
    have hsplit : ∀ x ∈ Finset.univ \ Int,
        (∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        (∑ y ∈ Int, M.J x y * spinVal (σ x) * spinVal (σ y)) +
        (∑ y ∈ Finset.univ \ Int, M.J x y * spinVal (σ x) * spinVal (σ y)) := by
      intro x _
      conv_lhs => rw [← hcompl_union]
      exact Finset.sum_union hcompl_disj
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    rw [← hrest_union, Finset.sum_union hrest_disj]
    have hzero :
        ∑ x ∈ (Finset.univ \ Int) \ Bd, ∑ y ∈ Int, M.J x y * spinVal (σ x) * spinVal (σ y) = 0 := by
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      have hx_not : x ∉ Int ∪ Bd := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hx ⊢
        exact ⟨hx.1, hx.2⟩
      rw [M.J_symm x y, hsep y hy x hx_not]
      simp
    rw [hzero, add_zero, Finset.sum_comm, ← Finset.sum_coe_sort Int]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_coe_sort Bd]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [M.J_symm x.1 y.1, hσ x]
    ring
  rw [hlin, hquad_x, hquad_in, hquad_out]
  ring

private lemma finiteIsing_condExpect_eq_local_spec_pc {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (Int Bd : Finset V) (hdisj : Disjoint Int Bd)
    (hsep : ∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Bd → M.J x y = 0)
    (b : SpinConfig Bd) (f : SpinConfig V → ℝ) (f_loc : SpinConfig Int → ℝ)
    (hf : ∀ σ : SpinConfig V, f σ = f_loc (fun v => σ v.1)) :
    let H_in : SpinConfig Int → ℝ := fun τ =>
      (1 / 2 : ℝ) * (∑ x : Int, ∑ y : Int, M.J x.1 y.1 * spinVal (τ x) * spinVal (τ y)) +
      (∑ x : Int, ∑ y : Bd, M.J x.1 y.1 * spinVal (τ x) * spinVal (b y)) +
      (∑ x : Int, M.h x.1 * spinVal (τ x))
    M.condExpect Bd b f =
      (∑ τ : SpinConfig Int, Real.exp (H_in τ) * f_loc τ) /
      (∑ τ : SpinConfig Int, Real.exp (H_in τ)) := by
  intro H_in
  let Ext : Finset V := Finset.univ \ (Int ∪ Bd)
  let combine : SpinConfig Int × SpinConfig Ext → SpinConfig V := fun p x =>
    if hxInt : x ∈ Int then p.1 ⟨x, hxInt⟩
    else if hxBd : x ∈ Bd then b ⟨x, hxBd⟩
    else p.2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxInt, hxBd]⟩⟩
  have hcomb_mem : ∀ p : SpinConfig Int × SpinConfig Ext, combine p ∈ pinConfigs Bd b := by
    intro p
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩
    have hv_notInt : v.1 ∉ Int := Finset.disjoint_right.mp hdisj v.2
    simp [combine, hv_notInt, v.2]
  let splitEquiv : (SpinConfig Int × SpinConfig Ext) ≃ ↥(pinConfigs Bd b) :=
    { toFun := fun p => ⟨combine p, hcomb_mem p⟩
      invFun := fun σ => (fun v => σ.1 v.1, fun v => σ.1 v.1)
      left_inv := fun p => by
        ext v
        · simp [combine, v.2]
        · have hv := Finset.mem_sdiff.mp v.2
          have hnot : v.1 ∉ Int ∧ v.1 ∉ Bd := by simpa [Finset.mem_union] using hv.2
          simp [combine, hnot.1, hnot.2]
      right_inv := fun σ => by
        ext x
        have hσ := (Finset.mem_filter.mp σ.2).2
        by_cases hxInt : x ∈ Int
        · simp [combine, hxInt]
        · by_cases hxBd : x ∈ Bd
          · simp [combine, hxInt, hxBd, hσ ⟨x, hxBd⟩]
          · simp [combine, hxInt, hxBd] }
  let H_out : SpinConfig Ext → ℝ := fun η =>
    let σ0 : SpinConfig V := combine (fun _ => false, η)
    (1 / 2 : ℝ) * (∑ x ∈ Finset.univ \ Int, ∑ y ∈ Finset.univ \ Int,
        M.J x y * spinVal (σ0 x) * spinVal (σ0 y)) +
      ∑ x ∈ Finset.univ \ Int, M.h x * spinVal (σ0 x)
  have hweight_factor : ∀ p : SpinConfig Int × SpinConfig Ext,
      M.weight (combine p) = Real.exp (H_in p.1) * Real.exp (H_out p.2) := by
    intro p
    have hσ := (Finset.mem_filter.mp (hcomb_mem p)).2
    unfold FiniteIsingModel.weight
    rw [finiteIsing_hamiltonian_split_pc M Int Bd hdisj hsep b (combine p) hσ, Real.exp_add]
    congr 1
    · congr 1
      dsimp only [H_in]
      have hcomb_int : ∀ x : Int, combine p x.1 = p.1 x := fun x => by simp [combine, x.2]
      simp_rw [hcomb_int]
    · congr 1
      dsimp only [H_out]
      have hcomb_notInt : ∀ x ∈ Finset.univ \ Int,
          combine p x = combine (fun _ => false, p.2) x := by
        intro x hx
        have hx_notInt : x ∉ Int := (Finset.mem_sdiff.mp hx).2
        by_cases hxBd : x ∈ Bd <;> simp [combine, hx_notInt, hxBd]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
          rw [hcomb_notInt x hx, hcomb_notInt y hy]
      · exact Finset.sum_congr rfl fun x hx => by rw [hcomb_notInt x hx]
  have hnum : (∑ σ ∈ pinConfigs Bd b, M.weight σ * f σ) =
      (∑ τ : SpinConfig Int, Real.exp (H_in τ) * f_loc τ) *
      (∑ η : SpinConfig Ext, Real.exp (H_out η)) := by
    rw [← Finset.sum_coe_sort (pinConfigs Bd b), ← Equiv.sum_comp splitEquiv]
    simp only [splitEquiv, Equiv.coe_fn_mk]
    have hsimp : ∀ p : SpinConfig Int × SpinConfig Ext,
        M.weight (combine p) * f (combine p) =
        (Real.exp (H_in p.1) * f_loc p.1) * Real.exp (H_out p.2) := by
      intro p
      rw [hweight_factor p, hf (combine p)]
      have hloc : (fun v : Int => combine p v.1) = p.1 := funext fun v => by simp [combine, v.2]
      rw [hloc]; ring
    simp_rw [hsimp]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have hden : (∑ σ ∈ pinConfigs Bd b, M.weight σ) =
      (∑ τ : SpinConfig Int, Real.exp (H_in τ)) *
      (∑ η : SpinConfig Ext, Real.exp (H_out η)) := by
    rw [← Finset.sum_coe_sort (pinConfigs Bd b), ← Equiv.sum_comp splitEquiv]
    simp only [splitEquiv, Equiv.coe_fn_mk]
    simp_rw [hweight_factor]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have hZ_pos : 0 < ∑ η : SpinConfig Ext, Real.exp (H_out η) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩
  unfold FiniteIsingModel.condExpect
  rw [hnum, hden, mul_div_mul_right _ _ hZ_pos.ne']

private lemma finiteIsing_condExpect_reindex_pc
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (M₁ : FiniteIsingModel V₁) (M₂ : FiniteIsingModel V₂)
    (Int₁ Bd₁ : Finset V₁) (Int₂ Bd₂ : Finset V₂)
    (hdisj₁ : Disjoint Int₁ Bd₁) (hdisj₂ : Disjoint Int₂ Bd₂)
    (hsep₁ : ∀ x ∈ Int₁, ∀ y : V₁, y ∉ Int₁ ∪ Bd₁ → M₁.J x y = 0)
    (hsep₂ : ∀ x ∈ Int₂, ∀ y : V₂, y ∉ Int₂ ∪ Bd₂ → M₂.J x y = 0)
    (eInt : Int₁ ≃ Int₂) (eBd : Bd₁ ≃ Bd₂)
    (hJ_in : ∀ x y : Int₁, M₁.J x.1 y.1 = M₂.J (eInt x).1 (eInt y).1)
    (hJ_bd : ∀ (x : Int₁) (y : Bd₁), M₁.J x.1 y.1 = M₂.J (eInt x).1 (eBd y).1)
    (hh_in : ∀ x : Int₁, M₁.h x.1 = M₂.h (eInt x).1)
    (b₂ : SpinConfig Bd₂) (f₁ : SpinConfig V₁ → ℝ) (f₂ : SpinConfig V₂ → ℝ)
    (f_loc₁ : SpinConfig Int₁ → ℝ) (f_loc₂ : SpinConfig Int₂ → ℝ)
    (hf₁ : ∀ σ, f₁ σ = f_loc₁ (fun v => σ v.1))
    (hf₂ : ∀ σ, f₂ σ = f_loc₂ (fun v => σ v.1))
    (hf_eq : ∀ τ₂ : SpinConfig Int₂, f_loc₁ (fun v => τ₂ (eInt v)) = f_loc₂ τ₂) :
    M₁.condExpect Bd₁ (fun v => b₂ (eBd v)) f₁ = M₂.condExpect Bd₂ b₂ f₂ := by
  rw [finiteIsing_condExpect_eq_local_spec_pc M₁ Int₁ Bd₁ hdisj₁ hsep₁ _ f₁ f_loc₁ hf₁,
      finiteIsing_condExpect_eq_local_spec_pc M₂ Int₂ Bd₂ hdisj₂ hsep₂ _ f₂ f_loc₂ hf₂]
  let eCfg : SpinConfig Int₂ ≃ SpinConfig Int₁ :=
    { toFun := fun τ₂ v => τ₂ (eInt v)
      invFun := fun τ₁ w => τ₁ (eInt.symm w)
      left_inv := fun τ₂ => funext fun w => by simp
      right_inv := fun τ₁ => funext fun v => by simp }
  have hH_eq : ∀ τ₂ : SpinConfig Int₂,
      ((1 / 2 : ℝ) * (∑ x : Int₁, ∑ y : Int₁,
          M₁.J x.1 y.1 * spinVal (τ₂ (eInt x)) * spinVal (τ₂ (eInt y))) +
        (∑ x : Int₁, ∑ y : Bd₁, M₁.J x.1 y.1 * spinVal (τ₂ (eInt x)) * spinVal (b₂ (eBd y))) +
        (∑ x : Int₁, M₁.h x.1 * spinVal (τ₂ (eInt x)))) =
      ((1 / 2 : ℝ) * (∑ x : Int₂, ∑ y : Int₂, M₂.J x.1 y.1 * spinVal (τ₂ x) * spinVal (τ₂ y)) +
        (∑ x : Int₂, ∑ y : Bd₂, M₂.J x.1 y.1 * spinVal (τ₂ x) * spinVal (b₂ y)) +
        (∑ x : Int₂, M₂.h x.1 * spinVal (τ₂ x))) := by
    intro τ₂
    have h1 : (∑ x : Int₁, ∑ y : Int₁,
          M₁.J x.1 y.1 * spinVal (τ₂ (eInt x)) * spinVal (τ₂ (eInt y))) =
        ∑ x : Int₂, ∑ y : Int₂, M₂.J x.1 y.1 * spinVal (τ₂ x) * spinVal (τ₂ y) := by
      rw [← Equiv.sum_comp eInt]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp eInt]
      exact Finset.sum_congr rfl fun y _ => by rw [hJ_in x y]
    have h2 : (∑ x : Int₁, ∑ y : Bd₁,
          M₁.J x.1 y.1 * spinVal (τ₂ (eInt x)) * spinVal (b₂ (eBd y))) =
        ∑ x : Int₂, ∑ y : Bd₂, M₂.J x.1 y.1 * spinVal (τ₂ x) * spinVal (b₂ y) := by
      rw [← Equiv.sum_comp eInt]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp eBd]
      exact Finset.sum_congr rfl fun y _ => by rw [hJ_bd x y]
    have h3 : (∑ x : Int₁, M₁.h x.1 * spinVal (τ₂ (eInt x))) =
        ∑ x : Int₂, M₂.h x.1 * spinVal (τ₂ x) := by
      rw [← Equiv.sum_comp eInt]
      exact Finset.sum_congr rfl fun x _ => by rw [hh_in x]
    rw [h1, h2, h3]
  congr 1
  · rw [← Equiv.sum_comp eCfg]
    exact Finset.sum_congr rfl fun τ₂ _ => by
      dsimp only [eCfg, Equiv.coe_fn_mk]
      rw [hH_eq τ₂, hf_eq τ₂]
  · rw [← Equiv.sum_comp eCfg]
    exact Finset.sum_congr rfl fun τ₂ _ => by
      dsimp only [eCfg, Equiv.coe_fn_mk]
      rw [hH_eq τ₂]

private lemma finiteIsing_condExpect_indicator_reindex_pc
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (M₁ : FiniteIsingModel V₁) (M₂ : FiniteIsingModel V₂)
    (Int₁ Bd₁ U₁ : Finset V₁) (Int₂ Bd₂ U₂ : Finset V₂)
    (hU₁ : U₁ ⊆ Int₁) (hU₂ : U₂ ⊆ Int₂)
    (hdisj₁ : Disjoint Int₁ Bd₁) (hdisj₂ : Disjoint Int₂ Bd₂)
    (hsep₁ : ∀ x ∈ Int₁, ∀ y : V₁, y ∉ Int₁ ∪ Bd₁ → M₁.J x y = 0)
    (hsep₂ : ∀ x ∈ Int₂, ∀ y : V₂, y ∉ Int₂ ∪ Bd₂ → M₂.J x y = 0)
    (eInt : Int₁ ≃ Int₂) (eBd : Bd₁ ≃ Bd₂)
    (hJin : ∀ x y : Int₁, M₁.J x.1 y.1 = M₂.J (eInt x).1 (eInt y).1)
    (hJbd : ∀ (x : Int₁) (y : Bd₁), M₁.J x.1 y.1 = M₂.J (eInt x).1 (eBd y).1)
    (hhin : ∀ x : Int₁, M₁.h x.1 = M₂.h (eInt x).1)
    (hU_iff : ∀ x : Int₁, x.1 ∈ U₁ ↔ (eInt x).1 ∈ U₂)
    (u : Bool) (b₁ : SpinConfig Bd₁) :
    M₁.condExpect Bd₁ b₁ (fun σ => if ∀ v : U₁, σ v.1 = u then (1 : ℝ) else 0) =
    M₂.condExpect Bd₂ (fun v => b₁ (eBd.symm v))
      (fun σ => if ∀ v : U₂, σ v.1 = u then (1 : ℝ) else 0) := by
  have hb₁_eq : b₁ = fun v : Bd₁ => (fun w : Bd₂ => b₁ (eBd.symm w)) (eBd v) := funext fun v => by simp
  conv_lhs => rw [hb₁_eq]
  exact finiteIsing_condExpect_reindex_pc M₁ M₂ Int₁ Bd₁ Int₂ Bd₂ hdisj₁ hdisj₂ hsep₁ hsep₂
    eInt eBd hJin hJbd hhin (fun w : Bd₂ => b₁ (eBd.symm w)) _ _
    (fun τ => if ∀ v : Int₁, v.1 ∈ U₁ → τ v = u then (1 : ℝ) else 0)
    (fun τ => if ∀ v : Int₂, v.1 ∈ U₂ → τ v = u then (1 : ℝ) else 0)
    (fun σ => by
      congr 1; exact propext ⟨fun h v hv => h ⟨v.1, hv⟩, fun h v => h ⟨v.1, hU₁ v.2⟩ v.2⟩)
    (fun σ => by
      congr 1; exact propext ⟨fun h v hv => h ⟨v.1, hv⟩, fun h v => h ⟨v.1, hU₂ v.2⟩ v.2⟩)
    (fun τ₂ => by
      congr 1
      refine propext ⟨fun h v hv => ?_, fun h v hv => ?_⟩
      · have hv' : (eInt.symm v).1 ∈ U₁ := (hU_iff (eInt.symm v)).mpr (by simpa using hv)
        simpa using h (eInt.symm v) hv'
      · exact h (eInt v) ((hU_iff v).mp hv))

private lemma finiteIsing_condExpect_assign_reindex_pc
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (M₁ : FiniteIsingModel V₁) (M₂ : FiniteIsingModel V₂)
    (Int₁ Bd₁ U₁ : Finset V₁) (Int₂ Bd₂ U₂ : Finset V₂)
    (hU₁ : U₁ ⊆ Int₁) (hU₂ : U₂ ⊆ Int₂)
    (hdisj₁ : Disjoint Int₁ Bd₁) (hdisj₂ : Disjoint Int₂ Bd₂)
    (hsep₁ : ∀ x ∈ Int₁, ∀ y : V₁, y ∉ Int₁ ∪ Bd₁ → M₁.J x y = 0)
    (hsep₂ : ∀ x ∈ Int₂, ∀ y : V₂, y ∉ Int₂ ∪ Bd₂ → M₂.J x y = 0)
    (eInt : Int₁ ≃ Int₂) (eBd : Bd₁ ≃ Bd₂)
    (hJin : ∀ x y : Int₁, M₁.J x.1 y.1 = M₂.J (eInt x).1 (eInt y).1)
    (hJbd : ∀ (x : Int₁) (y : Bd₁), M₁.J x.1 y.1 = M₂.J (eInt x).1 (eBd y).1)
    (hhin : ∀ x : Int₁, M₁.h x.1 = M₂.h (eInt x).1)
    (hU_iff : ∀ x : Int₁, x.1 ∈ U₁ ↔ (eInt x).1 ∈ U₂)
    (τ₁ : SpinConfig U₁) (τ₂ : SpinConfig U₂)
    (hτ_match : ∀ (x : Int₁) (hx₁ : x.1 ∈ U₁) (hx₂ : (eInt x).1 ∈ U₂),
      τ₁ ⟨x.1, hx₁⟩ = τ₂ ⟨(eInt x).1, hx₂⟩)
    (b₁ : SpinConfig Bd₁) :
    M₁.condExpect Bd₁ b₁ (fun σ => if ∀ v : U₁, σ v.1 = τ₁ v then (1 : ℝ) else 0) =
    M₂.condExpect Bd₂ (fun v => b₁ (eBd.symm v))
      (fun σ => if ∀ v : U₂, σ v.1 = τ₂ v then (1 : ℝ) else 0) := by
  have hb₁_eq : b₁ = fun v : Bd₁ => (fun w : Bd₂ => b₁ (eBd.symm w)) (eBd v) := funext fun v => by simp
  conv_lhs => rw [hb₁_eq]
  exact finiteIsing_condExpect_reindex_pc M₁ M₂ Int₁ Bd₁ Int₂ Bd₂ hdisj₁ hdisj₂ hsep₁ hsep₂
    eInt eBd hJin hJbd hhin (fun w : Bd₂ => b₁ (eBd.symm w)) _ _
    (fun cfg => if ∀ (v : Int₁) (hv : v.1 ∈ U₁), cfg v = τ₁ ⟨v.1, hv⟩ then (1 : ℝ) else 0)
    (fun cfg => if ∀ (v : Int₂) (hv : v.1 ∈ U₂), cfg v = τ₂ ⟨v.1, hv⟩ then (1 : ℝ) else 0)
    (fun σ => by
      congr 1; exact propext ⟨fun h v hv => h ⟨v.1, hv⟩, fun h v => h ⟨v.1, hU₁ v.2⟩ v.2⟩)
    (fun σ => by
      congr 1; exact propext ⟨fun h v hv => h ⟨v.1, hv⟩, fun h v => h ⟨v.1, hU₂ v.2⟩ v.2⟩)
    (fun cfg₂ => by
      congr 1
      refine propext ⟨fun h v hv => ?_, fun h v hv => ?_⟩
      · have hv₁ : (eInt.symm v).1 ∈ U₁ := (hU_iff (eInt.symm v)).mpr (by simpa using hv)
        have hstep := h (eInt.symm v) hv₁
        have heq_τ := hτ_match (eInt.symm v) hv₁ (by simpa using hv)
        simp only [Equiv.apply_symm_apply] at hstep heq_τ
        exact hstep.trans heq_τ
      · have hv₂ : (eInt v).1 ∈ U₂ := (hU_iff v).mp hv
        exact (h (eInt v) hv₂).trans (hτ_match v hv hv₂).symm)

private lemma zmod_cube_dist_eq_pc {N rad : ℕ} [NeZero N] (hN : 2 * rad < N)
    (c : ZMod N) (u : Fin (2 * rad + 1)) :
    let x : ZMod N := c + (u.1 : ZMod N) - (rad : ZMod N)
    min (x - c).val (c - x).val = distNat_pc u.1 rad := by
  intro x
  have hx1 : x - c = (u.1 : ZMod N) - (rad : ZMod N) := by dsimp only [x]; ring
  have hx2 : c - x = (rad : ZMod N) - (u.1 : ZMod N) := by dsimp only [x]; ring
  have hu := u.2
  rw [hx1, hx2]
  unfold distNat_pc
  by_cases hge : rad ≤ u.1
  · simp only [hge, ↓reduceIte]
    have hsub1 : ((u.1 : ZMod N) - (rad : ZMod N)) = ((u.1 - rad : ℕ) : ZMod N) := by
      rw [Nat.cast_sub hge]
    have hv1 : ((u.1 : ZMod N) - (rad : ZMod N)).val = u.1 - rad := by
      rw [hsub1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hv1]
    by_cases heq : u.1 = rad
    · rw [heq]; simp
    · have hsub2 : ((rad : ZMod N) - (u.1 : ZMod N)) = ((N - (u.1 - rad) : ℕ) : ZMod N) := by
        have h1 : (N - (u.1 - rad)) + (u.1 - rad) = N := by omega
        have hz : (((N - (u.1 - rad) : ℕ) : ZMod N) + ((u.1 - rad : ℕ) : ZMod N)) = 0 := by
          norm_cast; rw [h1, ZMod.natCast_self]
        rw [Nat.cast_sub hge] at hz
        linear_combination -hz
      have hv2 : ((rad : ZMod N) - (u.1 : ZMod N)).val = N - (u.1 - rad) := by
        rw [hsub2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [hv2]; omega
  · simp only [hge, ↓reduceIte]
    have hle : u.1 ≤ rad := by omega
    have hsub2 : ((rad : ZMod N) - (u.1 : ZMod N)) = ((rad - u.1 : ℕ) : ZMod N) := by
      rw [Nat.cast_sub hle]
    have hv2 : ((rad : ZMod N) - (u.1 : ZMod N)).val = rad - u.1 := by
      rw [hsub2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hsub1 : ((u.1 : ZMod N) - (rad : ZMod N)) = ((N - (rad - u.1) : ℕ) : ZMod N) := by
      have h1 : (N - (rad - u.1)) + (rad - u.1) = N := by omega
      have hz : (((N - (rad - u.1) : ℕ) : ZMod N) + ((rad - u.1 : ℕ) : ZMod N)) = 0 := by
        norm_cast; rw [h1, ZMod.natCast_self]
      rw [Nat.cast_sub hle] at hz
      linear_combination -hz
    have hv1 : ((u.1 : ZMod N) - (rad : ZMod N)).val = N - (rad - u.1) := by
      rw [hsub1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hv1, hv2]; omega

/-! ### Part 2: Arbitrary-Subset Free-Cube Conditional-Expectation Transfer (Theorem 1) -/

/-- Concentric-cube theorem (standalone): General arbitrary-subset (`D ⊆ Int_c`, 3D, possibly clipped
or empty) conditional-expectation transfer between `torusBoxModel W1 W2 W3 R` (unpinned AND
arbitrary pinned-prefix `pinnedPrefixModel Mbox C τ`) and the concrete non-periodic free `ℤ³` cube
`M_free` of radius `rad` (`1 ≤ rad`, `2 * rad < W_i * R`), for any center `c`. -/
theorem torus_box_free_cube_arbitrary_patch_condExpect_transfer_proof
    (W1 W2 W3 R : ℕ) (hW1 : 1 ≤ W1) (hW2 : 1 ≤ W2) (hW3 : 1 ≤ W3) (hR : 3 ≤ R)
    [NeZero (W1 * R)] [NeZero (W2 * R)] [NeZero (W3 * R)]
    (β h : ℝ) (hβ : 0 ≤ β)
    (rad : ℕ) (hrad : 1 ≤ rad)
    (hfit1 : 2 * rad < W1 * R) (hfit2 : 2 * rad < W2 * R) (hfit3 : 2 * rad < W3 * R)
    (c : TorusBox W1 W2 W3 R)
    (M_free : FiniteIsingModel (Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)))
    (hJ_free : ∀ u v : Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1),
      M_free.J u v =
        if (if v.1.1 ≤ u.1.1 then u.1.1 - v.1.1 else v.1.1 - u.1.1) +
           (if v.2.1.1 ≤ u.2.1.1 then u.2.1.1 - v.2.1.1 else v.2.1.1 - u.2.1.1) +
           (if v.2.2.1 ≤ u.2.2.1 then u.2.2.1 - v.2.2.1 else v.2.2.1 - u.2.2.1) = 1
        then β else 0)
    (hh_free : ∀ u, M_free.h u = h)
    (D : Finset (TorusBox W1 W2 W3 R))
    (hD : D ⊆ Finset.univ.filter (fun x =>
      min (x.1 - c.1).val (c.1 - x.1).val < rad ∧
      min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val < rad ∧
      min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val < rad)) :
    let Mbox := torusBoxModel W1 W2 W3 R hW1 hW2 hW3 hR β h hβ
    let Vfree := Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    let emb : Vfree → TorusBox W1 W2 W3 R := fun u =>
      (c.1 + (u.1.1 : ZMod (W1 * R)) - (rad : ZMod (W1 * R)),
       c.2.1 + (u.2.1.1 : ZMod (W2 * R)) - (rad : ZMod (W2 * R)),
       c.2.2 + (u.2.2.1 : ZMod (W3 * R)) - (rad : ZMod (W3 * R)))
    let Bd_c : Finset (TorusBox W1 W2 W3 R) :=
      Finset.univ.filter (fun x =>
        min (x.1 - c.1).val (c.1 - x.1).val ≤ rad ∧
        min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val ≤ rad ∧
        min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val ≤ rad ∧
        ¬(min (x.1 - c.1).val (c.1 - x.1).val < rad ∧
          min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val < rad ∧
          min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val < rad))
    let FreeInt : Finset Vfree := Finset.univ.filter (fun u =>
      0 < u.1.1 ∧ u.1.1 < 2 * rad ∧ 0 < u.2.1.1 ∧ u.2.1.1 < 2 * rad ∧
      0 < u.2.2.1 ∧ u.2.2.1 < 2 * rad)
    let FreeBd : Finset Vfree := Finset.univ.filter (fun u =>
      u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
      u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
    let D_free : Finset Vfree := Finset.univ.filter (fun u => emb u ∈ D)
    D_free ⊆ FreeInt ∧
    Disjoint D_free FreeBd ∧
    (D.Nonempty ↔ D_free.Nonempty) ∧
    (∀ s : ℕ,
      (∀ x ∈ D,
        min (x.1 - c.1).val (c.1 - x.1).val ≤ s ∧
        min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val ≤ s ∧
        min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val ≤ s) ↔
      (∀ u ∈ D_free,
        distNat u.1.1 rad ≤ s ∧ distNat u.2.1.1 rad ≤ s ∧ distNat u.2.2.1 rad ≤ s)) ∧
    ∃ eBd : Bd_c ≃ FreeBd,
      (∀ u : FreeBd, (eBd.symm u).1 = emb u.1) ∧
      (∀ (u : Bool) (b_cfg : SpinConfig Bd_c),
        Mbox.condExpect Bd_c b_cfg
          (fun σ => if ∀ v : D, σ v.1 = u then (1 : ℝ) else 0) =
        M_free.condExpect FreeBd (fun w => b_cfg (eBd.symm w))
          (fun σ => if ∀ v : D_free, σ v.1 = u then (1 : ℝ) else 0)) ∧
      (∀ (C : Finset (TorusBox W1 W2 W3 R)) (τ : SpinConfig C) (τD : SpinConfig D)
          (b_cfg : SpinConfig Bd_c),
        let C_free : Finset Vfree := Finset.univ.filter (fun u => emb u ∈ C)
        let τ_free : SpinConfig C_free := fun u => τ ⟨emb u.1, (Finset.mem_filter.mp u.2).2⟩
        let τD_free : SpinConfig D_free := fun u => τD ⟨emb u.1, (Finset.mem_filter.mp u.2).2⟩
        (Disjoint C D → Disjoint C_free D_free) ∧
        (pinnedPrefixModel Mbox C τ).condExpect Bd_c b_cfg
          (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) =
        (pinnedPrefixModel M_free C_free τ_free).condExpect FreeBd (fun w => b_cfg (eBd.symm w))
          (fun σ => if ∀ v : D_free, σ v.1 = τD_free v then (1 : ℝ) else 0)) := by
  intro Mbox Vfree distNat emb Bd_c FreeInt FreeBd D_free
  obtain ⟨hdisj_c, hsep_c, eInt, eBd, heInt_symm, heBd_symm, hJ_in, hJ_bd, hh_in, hpin_iso, _⟩ :=
    torus_box_cube_to_free_cube_local_spec_iso_proof
      W1 W2 W3 R hW1 hW2 hW3 hR β h hβ rad hrad hfit1 hfit2 hfit3 c M_free hJ_free hh_free
  obtain ⟨_, ⟨hFree_disj, hFree_union, hFree_props⟩, _⟩ :=
    free_cube_ising_model_exists_and_unique_proof rad β h hβ
  have hFree_sep : ∀ u ∈ FreeInt, ∀ v : Vfree, v ∉ FreeInt ∪ FreeBd → M_free.J u v = 0 :=
    (hFree_props M_free hJ_free hh_free).1
  have hD_free_sub : D_free ⊆ FreeInt := by
    intro u hu
    have hembD : emb u ∈ D := (Finset.mem_filter.mp hu).2
    have hembI := (Finset.mem_filter.mp (hD hembD)).2
    have hd1 := zmod_cube_dist_eq_pc hfit1 c.1 u.1
    have hd2 := zmod_cube_dist_eq_pc hfit2 c.2.1 u.2.1
    have hd3 := zmod_cube_dist_eq_pc hfit3 c.2.2 u.2.2
    simp only [emb] at hembI
    rw [hd1, hd2, hd3] at hembI
    unfold distNat_pc at hembI
    have h1 := u.1.2; have h2 := u.2.1.2; have h3 := u.2.2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    split_ifs at hembI <;> omega
  have hD_free_disj : Disjoint D_free FreeBd :=
    Finset.disjoint_of_subset_left hD_free_sub hFree_disj
  have hD_iff : ∀ x : {x // x ∈ Finset.univ.filter (fun x : TorusBox W1 W2 W3 R =>
      min (x.1 - c.1).val (c.1 - x.1).val < rad ∧
      min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val < rad ∧
      min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val < rad)},
      x.1 ∈ D ↔ (eInt x).1 ∈ D_free := by
    intro x
    have hx_eq : emb (eInt x).1 = x.1 := by
      have h1 := heInt_symm (eInt x)
      rw [Equiv.symm_apply_apply] at h1
      exact h1.symm
    simp only [D_free, Finset.mem_filter, Finset.mem_univ, true_and, hx_eq]
  have hNonempty_iff : D.Nonempty ↔ D_free.Nonempty := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(eInt ⟨x, hD hx⟩).1, (hD_iff ⟨x, hD hx⟩).mp hx⟩
    · rintro ⟨u, hu⟩
      exact ⟨emb u, (Finset.mem_filter.mp hu).2⟩
  have hBall_iff : ∀ s : ℕ,
      (∀ x ∈ D,
        min (x.1 - c.1).val (c.1 - x.1).val ≤ s ∧
        min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val ≤ s ∧
        min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val ≤ s) ↔
      (∀ u ∈ D_free,
        distNat u.1.1 rad ≤ s ∧ distNat u.2.1.1 rad ≤ s ∧ distNat u.2.2.1 rad ≤ s) := by
    intro s
    constructor
    · intro hle u hu
      have hx := hle (emb u) (Finset.mem_filter.mp hu).2
      have hd1 := zmod_cube_dist_eq_pc hfit1 c.1 u.1
      have hd2 := zmod_cube_dist_eq_pc hfit2 c.2.1 u.2.1
      have hd3 := zmod_cube_dist_eq_pc hfit3 c.2.2 u.2.2
      simp only [emb] at hx
      rw [hd1, hd2, hd3] at hx
      exact hx
    · intro hle x hx
      have hu_mem : (eInt ⟨x, hD hx⟩).1 ∈ D_free := (hD_iff ⟨x, hD hx⟩).mp hx
      have hu_le := hle (eInt ⟨x, hD hx⟩).1 hu_mem
      have hx_eq : emb (eInt ⟨x, hD hx⟩).1 = x := by
        have h1 := heInt_symm (eInt ⟨x, hD hx⟩)
        rw [Equiv.symm_apply_apply] at h1
        exact h1.symm
      rw [← hx_eq]
      have hd1 := zmod_cube_dist_eq_pc hfit1 c.1 (eInt ⟨x, hD hx⟩).1.1
      have hd2 := zmod_cube_dist_eq_pc hfit2 c.2.1 (eInt ⟨x, hD hx⟩).1.2.1
      have hd3 := zmod_cube_dist_eq_pc hfit3 c.2.2 (eInt ⟨x, hD hx⟩).1.2.2
      simp only [emb]
      rw [hd1, hd2, hd3]
      exact hu_le
  refine ⟨hD_free_sub, hD_free_disj, hNonempty_iff, hBall_iff, eBd, heBd_symm, ?_, ?_⟩
  · intro u b_cfg
    exact finiteIsing_condExpect_indicator_reindex_pc Mbox M_free _ Bd_c D FreeInt FreeBd D_free
      hD hD_free_sub hdisj_c hFree_disj hsep_c hFree_sep eInt eBd hJ_in hJ_bd hh_in hD_iff u b_cfg
  · intro C τ τD b_cfg C_free τ_free τD_free
    refine ⟨?_, ?_⟩
    · intro hCD
      rw [Finset.disjoint_left]
      intro u huC huD
      exact Finset.disjoint_left.mp hCD (Finset.mem_filter.mp huC).2 (Finset.mem_filter.mp huD).2
    · obtain ⟨hJp_in, hJp_bd, hhp_in⟩ := hpin_iso C τ
      have hsep_pin : ∀ x ∈ Finset.univ.filter (fun x : TorusBox W1 W2 W3 R =>
            min (x.1 - c.1).val (c.1 - x.1).val < rad ∧
            min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val < rad ∧
            min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val < rad),
          ∀ y : TorusBox W1 W2 W3 R,
            y ∉ (Finset.univ.filter (fun x : TorusBox W1 W2 W3 R =>
              min (x.1 - c.1).val (c.1 - x.1).val < rad ∧
              min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val < rad ∧
              min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val < rad)) ∪ Bd_c →
            (pinnedPrefixModel Mbox C τ).J x y = 0 := by
        intro x hx y hy
        dsimp only [pinnedPrefixModel]
        split_ifs
        · rfl
        · exact hsep_c x hx y hy
      have hsep_fpin : ∀ u ∈ FreeInt, ∀ v : Vfree, v ∉ FreeInt ∪ FreeBd →
          (pinnedPrefixModel M_free C_free τ_free).J u v = 0 := by
        intro u _ v hv
        exact absurd (hFree_union.symm ▸ Finset.mem_univ v) hv
      have hτ_match : ∀ (x : {x // x ∈ Finset.univ.filter (fun x : TorusBox W1 W2 W3 R =>
            min (x.1 - c.1).val (c.1 - x.1).val < rad ∧
            min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val < rad ∧
            min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val < rad)})
          (hx₁ : x.1 ∈ D) (hx₂ : (eInt x).1 ∈ D_free),
          τD ⟨x.1, hx₁⟩ = τD_free ⟨(eInt x).1, hx₂⟩ := by
        intro x hx₁ hx₂
        dsimp only [τD_free]
        have hx_eq : emb (eInt x).1 = x.1 := by
          have h1 := heInt_symm (eInt x)
          rw [Equiv.symm_apply_apply] at h1
          exact h1.symm
        congr 1
        exact Subtype.ext hx_eq.symm
      exact finiteIsing_condExpect_assign_reindex_pc
        (pinnedPrefixModel Mbox C τ) (pinnedPrefixModel M_free C_free τ_free)
        _ Bd_c D FreeInt FreeBd D_free
        hD hD_free_sub hdisj_c hFree_disj hsep_pin hsep_fpin eInt eBd hJp_in hJp_bd hhp_in
        hD_iff τD τD_free hτ_match b_cfg

/-! ### Part 3: Exact `pinnedPrefixModel` ↔ `M.condExpect` & `Q_{4R}(0)` Huang `(I3)` Bridge -/

private lemma pinnedPrefixModel_hamiltonian_diff_pc {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (C : Finset V) (ηC : SpinConfig C) (σ : SpinConfig V)
    (hσ : ∀ v : C, σ v.1 = ηC v) :
    M.hamiltonian σ =
      (pinnedPrefixModel M C ηC).hamiltonian σ +
      ((1 / 2 : ℝ) * (∑ x : C, ∑ y : C, M.J x.1 y.1 * spinVal (ηC x) * spinVal (ηC y)) +
        ∑ x : C, M.h x.1 * spinVal (ηC x)) := by
  unfold FiniteIsingModel.hamiltonian pinnedPrefixModel
  dsimp only
  have hunion : C ∪ (Finset.univ \ C) = Finset.univ := by ext x; simp
  have hdisj : Disjoint C (Finset.univ \ C) := disjoint_sdiff_self_right
  -- Split linear term of `M`
  have hlin_M : (∑ x : V, M.h x * spinVal (σ x)) =
      (∑ x : C, M.h x.1 * spinVal (ηC x)) +
      ∑ x ∈ Finset.univ \ C, M.h x * spinVal (σ x) := by
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj, ← Finset.sum_coe_sort C]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hσ x]
  -- Split linear term of `pinnedPrefixModel`
  have hlin_P : (∑ x : V,
        (if x ∈ C then (0 : ℝ) else M.h x + ∑ z ∈ C.attach, M.J x z.1 * spinVal (ηC z)) *
          spinVal (σ x)) =
      (∑ x ∈ Finset.univ \ C, M.h x * spinVal (σ x)) +
      (∑ x ∈ Finset.univ \ C, ∑ z : C, M.J x z.1 * spinVal (σ x) * spinVal (ηC z)) := by
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
    have hzero : ∑ x ∈ C,
        (if x ∈ C then (0 : ℝ) else M.h x + ∑ z ∈ C.attach, M.J x z.1 * spinVal (ηC z)) *
          spinVal (σ x) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [hx]
    rw [hzero, zero_add]
    have hout : ∀ x ∈ Finset.univ \ C,
        (if x ∈ C then (0 : ℝ) else M.h x + ∑ z ∈ C.attach, M.J x z.1 * spinVal (ηC z)) *
          spinVal (σ x) =
        M.h x * spinVal (σ x) + ∑ z : C, M.J x z.1 * spinVal (σ x) * spinVal (ηC z) := by
      intro x hx
      have hx_not : x ∉ C := (Finset.mem_sdiff.mp hx).2
      simp only [hx_not, ↓reduceIte, add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [Finset.sum_congr rfl hout, Finset.sum_add_distrib]
  -- Quadratic term of `pinnedPrefixModel`
  have hquad_P : (∑ x : V, ∑ y : V,
        (if x ∈ C ∨ y ∈ C then (0 : ℝ) else M.J x y) * spinVal (σ x) * spinVal (σ y)) =
      ∑ x ∈ Finset.univ \ C, ∑ y ∈ Finset.univ \ C, M.J x y * spinVal (σ x) * spinVal (σ y) := by
    have houter : (∑ x : V, ∑ y : V,
          (if x ∈ C ∨ y ∈ C then (0 : ℝ) else M.J x y) * spinVal (σ x) * spinVal (σ y)) =
        (∑ x ∈ C, ∑ y : V,
          (if x ∈ C ∨ y ∈ C then (0 : ℝ) else M.J x y) * spinVal (σ x) * spinVal (σ y)) +
        (∑ x ∈ Finset.univ \ C, ∑ y : V,
          (if x ∈ C ∨ y ∈ C then (0 : ℝ) else M.J x y) * spinVal (σ x) * spinVal (σ y)) := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [houter]
    have h1 : ∑ x ∈ C, ∑ y : V,
        (if x ∈ C ∨ y ∈ C then (0 : ℝ) else M.J x y) * spinVal (σ x) * spinVal (σ y) = 0 :=
      Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by simp [hx]
    rw [h1, zero_add]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_not : x ∉ C := (Finset.mem_sdiff.mp hx).2
    have hinner : (∑ y : V,
          (if x ∈ C ∨ y ∈ C then (0 : ℝ) else M.J x y) * spinVal (σ x) * spinVal (σ y)) =
        (∑ y ∈ C,
          (if x ∈ C ∨ y ∈ C then (0 : ℝ) else M.J x y) * spinVal (σ x) * spinVal (σ y)) +
        (∑ y ∈ Finset.univ \ C,
          (if x ∈ C ∨ y ∈ C then (0 : ℝ) else M.J x y) * spinVal (σ x) * spinVal (σ y)) := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [hinner]
    have h2 : ∑ y ∈ C,
        (if x ∈ C ∨ y ∈ C then (0 : ℝ) else M.J x y) * spinVal (σ x) * spinVal (σ y) = 0 :=
      Finset.sum_eq_zero fun y hy => by simp [hy]
    rw [h2, zero_add]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy_not : y ∉ C := (Finset.mem_sdiff.mp hy).2
    simp [hx_not, hy_not]
  -- Split quadratic term of `M` into 4 blocks
  have hquad_M : (∑ x : V, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) =
      (∑ x : C, ∑ y : C, M.J x.1 y.1 * spinVal (ηC x) * spinVal (ηC y)) +
      2 * (∑ x ∈ Finset.univ \ C, ∑ z : C, M.J x z.1 * spinVal (σ x) * spinVal (ηC z)) +
      (∑ x ∈ Finset.univ \ C, ∑ y ∈ Finset.univ \ C, M.J x y * spinVal (σ x) * spinVal (σ y)) := by
    have houter : (∑ x : V, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        (∑ x ∈ C, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) +
        (∑ x ∈ Finset.univ \ C, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) := by
      rw [← Finset.sum_union hdisj, hunion]
    rw [houter]
    have hinner : ∀ x : V, (∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        (∑ y ∈ C, M.J x y * spinVal (σ x) * spinVal (σ y)) +
        (∑ y ∈ Finset.univ \ C, M.J x y * spinVal (σ x) * spinVal (σ y)) := fun x => by
      rw [← Finset.sum_union hdisj, hunion]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hCC : (∑ x ∈ C, ∑ y ∈ C, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        ∑ x : C, ∑ y : C, M.J x.1 y.1 * spinVal (ηC x) * spinVal (ηC y) := by
      rw [← Finset.sum_coe_sort C]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_coe_sort C]
      exact Finset.sum_congr rfl fun y _ => by rw [hσ x, hσ y]
    have hOC : (∑ x ∈ Finset.univ \ C, ∑ y ∈ C, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        ∑ x ∈ Finset.univ \ C, ∑ z : C, M.J x z.1 * spinVal (σ x) * spinVal (ηC z) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_coe_sort C]
      exact Finset.sum_congr rfl fun z _ => by rw [hσ z]
    have hCO : (∑ x ∈ C, ∑ y ∈ Finset.univ \ C, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        ∑ x ∈ Finset.univ \ C, ∑ z : C, M.J x z.1 * spinVal (σ x) * spinVal (ηC z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_coe_sort C]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [M.J_symm z.1 y, hσ z]; ring
    rw [hCC, hOC, hCO]; ring
  rw [hlin_M, hlin_P, hquad_M, hquad_P]
  ring

private lemma pinnedPrefixModel_weight_overwrite_pc {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (C : Finset V) (ηC τ : SpinConfig C) (σ : SpinConfig V) :
    (pinnedPrefixModel M C ηC).weight (overwriteOn C τ σ) = (pinnedPrefixModel M C ηC).weight σ := by
  unfold FiniteIsingModel.weight FiniteIsingModel.hamiltonian pinnedPrefixModel overwriteOn
  congr 1
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [hx, hy]
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ C <;> simp [hx]

/-- Concentric-cube theorem (standalone): Exact identity linking `pinnedPrefixModel M C ηC` to
`M.condExpect (C ∪ S)` and `M.condExpect C` for any disjoint `D, C`, arbitrary `S` (including pins
lying on `S ∩ C`), and any indicator on `D`. -/
theorem pinnedPrefixModel_condExpect_and_marginal_eq_condExpect_proof
    {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (D C S : Finset V) (hDC : Disjoint D C)
    (ηC : SpinConfig C) (τD : SpinConfig D) (b : SpinConfig S) :
    let M_pin := pinnedPrefixModel M C ηC
    let indD : SpinConfig V → ℝ := fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0
    let η : SpinConfig ↥(C ∪ S) := fun v =>
      if hv : v.1 ∈ C then ηC ⟨v.1, hv⟩
      else b ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
    0 < M.condExpect C ηC indD ∧
    M_pin.condExpect S b indD = M.condExpect (C ∪ S) η indD ∧
    (∑ σ ∈ pinConfigs D τD, M_pin.prob σ) = M.condExpect C ηC indD := by
  intro M_pin indD η
  -- Helper: for any `T : Finset V` and `bT : SpinConfig T`, `M_pin.condExpect T bT indD` equals
  -- `M.condExpect (C ∪ T) ηT indD` where `ηT` equals `ηC` on `C` and `bT` on `T \ C`.
  have hgen : ∀ (T : Finset V) (bT : SpinConfig T),
      let ηT : SpinConfig ↥(C ∪ T) := fun v =>
        if hv : v.1 ∈ C then ηC ⟨v.1, hv⟩
        else bT ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
      M_pin.condExpect T bT indD = M.condExpect (C ∪ T) ηT indD := by
    intro T bT ηT
    let FreeC := {τ : SpinConfig C // ∀ (v : C) (hv : v.1 ∈ T), τ v = bT ⟨v.1, hv⟩}
    let ePin : FreeC × ↥(pinConfigs (C ∪ T) ηT) ≃ ↥(pinConfigs T bT) :=
      { toFun := fun p =>
          ⟨overwriteOn C p.1.1 p.2.1, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩
            unfold overwriteOn
            by_cases hvC : v.1 ∈ C
            · simp only [hvC, ↓reduceDIte]
              exact p.1.2 ⟨v.1, hvC⟩ v.2
            · simp only [hvC, ↓reduceDIte]
              have hmem := (Finset.mem_filter.mp p.2.2).2 ⟨v.1, Finset.mem_union_right C v.2⟩
              dsimp only [ηT] at hmem
              simpa [hvC] using hmem⟩
        invFun := fun σ =>
          (⟨fun v => σ.1 v.1, fun v hv => (Finset.mem_filter.mp σ.2).2 ⟨v.1, hv⟩⟩,
           ⟨overwriteOn C ηC σ.1, by
             refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩
             unfold overwriteOn
             dsimp only [ηT]
             by_cases hvC : v.1 ∈ C
             · simp [hvC]
             · simp only [hvC, ↓reduceDIte]
               exact (Finset.mem_filter.mp σ.2).2 ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hvC⟩⟩)
        left_inv := fun p => by
          apply Prod.ext
          · apply Subtype.ext; funext v; simp [overwriteOn, v.2]
          · apply Subtype.ext; funext x
            by_cases hxC : x ∈ C
            · have h2 := (Finset.mem_filter.mp p.2.2).2 ⟨x, Finset.mem_union_left T hxC⟩
              dsimp only [ηT] at h2
              simp only [hxC, ↓reduceDIte] at h2
              simp [overwriteOn, hxC, h2]
            · simp [overwriteOn, hxC]
        right_inv := fun σ => by
          apply Subtype.ext; funext x
          by_cases hxC : x ∈ C <;> simp [overwriteOn, hxC] }
    have hind_ow : ∀ (τ : SpinConfig C) (σ : SpinConfig V), indD (overwriteOn C τ σ) = indD σ := by
      intro τ σ
      dsimp only [indD]
      congr 1
      refine propext ⟨fun h v => ?_, fun h v => ?_⟩
      · have hv_notC : v.1 ∉ C := Finset.disjoint_left.mp hDC v.2
        simpa [overwriteOn, hv_notC] using h v
      · have hv_notC : v.1 ∉ C := Finset.disjoint_left.mp hDC v.2
        simpa [overwriteOn, hv_notC] using h v
    let K : ℝ :=
      (1 / 2 : ℝ) * (∑ x : C, ∑ y : C, M.J x.1 y.1 * spinVal (ηC x) * spinVal (ηC y)) +
      ∑ x : C, M.h x.1 * spinVal (ηC x)
    have hwt_rel : ∀ σ ∈ pinConfigs (C ∪ T) ηT, M.weight σ = Real.exp K * M_pin.weight σ := by
      intro σ hσ
      have hσC : ∀ v : C, σ v.1 = ηC v := by
        intro v
        have h1 := (Finset.mem_filter.mp hσ).2 ⟨v.1, Finset.mem_union_left T v.2⟩
        dsimp only [ηT] at h1
        simpa [v.2] using h1
      unfold FiniteIsingModel.weight
      rw [pinnedPrefixModel_hamiltonian_diff_pc M C ηC σ hσC, Real.exp_add, mul_comm]
    have hFreeC_pos : 0 < (Fintype.card FreeC : ℝ) := by
      have : Nonempty FreeC :=
        ⟨⟨fun v => if hv : v.1 ∈ T then bT ⟨v.1, hv⟩ else false, fun v hv => by simp [hv]⟩⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hnum : (∑ σ ∈ pinConfigs T bT, M_pin.weight σ * indD σ) =
        (Fintype.card FreeC : ℝ) * (∑ σ ∈ pinConfigs (C ∪ T) ηT, M_pin.weight σ * indD σ) := by
      rw [← Finset.sum_coe_sort (pinConfigs T bT), ← Equiv.sum_comp ePin, Fintype.sum_prod_type]
      have hterm : ∀ (p1 : FreeC) (p2 : ↥(pinConfigs (C ∪ T) ηT)),
          M_pin.weight (ePin (p1, p2)).1 * indD (ePin (p1, p2)).1 =
          M_pin.weight p2.1 * indD p2.1 := fun p1 p2 => by
        dsimp only [ePin, Equiv.coe_fn_mk]
        rw [pinnedPrefixModel_weight_overwrite_pc M C ηC p1.1 p2.1, hind_ow]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      exact Finset.sum_coe_sort (pinConfigs (C ∪ T) ηT) (fun σ => M_pin.weight σ * indD σ)
    have hden : (∑ σ ∈ pinConfigs T bT, M_pin.weight σ) =
        (Fintype.card FreeC : ℝ) * (∑ σ ∈ pinConfigs (C ∪ T) ηT, M_pin.weight σ) := by
      rw [← Finset.sum_coe_sort (pinConfigs T bT), ← Equiv.sum_comp ePin, Fintype.sum_prod_type]
      have hterm : ∀ (p1 : FreeC) (p2 : ↥(pinConfigs (C ∪ T) ηT)),
          M_pin.weight (ePin (p1, p2)).1 = M_pin.weight p2.1 := fun p1 p2 => by
        dsimp only [ePin, Equiv.coe_fn_mk]
        exact pinnedPrefixModel_weight_overwrite_pc M C ηC p1.1 p2.1
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      exact Finset.sum_coe_sort (pinConfigs (C ∪ T) ηT) (fun σ => M_pin.weight σ)
    have hnum_M : (∑ σ ∈ pinConfigs (C ∪ T) ηT, M.weight σ * indD σ) =
        Real.exp K * (∑ σ ∈ pinConfigs (C ∪ T) ηT, M_pin.weight σ * indD σ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ => by rw [hwt_rel σ hσ]; ring
    have hden_M : (∑ σ ∈ pinConfigs (C ∪ T) ηT, M.weight σ) =
        Real.exp K * (∑ σ ∈ pinConfigs (C ∪ T) ηT, M_pin.weight σ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ hσ => hwt_rel σ hσ
    unfold FiniteIsingModel.condExpect
    rw [hnum, hden, mul_div_mul_left _ _ hFreeC_pos.ne', hnum_M, hden_M,
        mul_div_mul_left _ _ (Real.exp_pos K).ne']
  -- Strict positivity of `M.condExpect C ηC indD`
  have hpos : 0 < M.condExpect C ηC indD := by
    unfold FiniteIsingModel.condExpect
    have hden_pos : 0 < ∑ σ ∈ pinConfigs C ηC, M.weight σ := by
      refine Finset.sum_pos (fun _ _ => Real.exp_pos _) ?_
      refine ⟨fun x => if hx : x ∈ C then ηC ⟨x, hx⟩ else false, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by simp [v.2]⟩
    have hnum_pos : 0 < ∑ σ ∈ pinConfigs C ηC, M.weight σ * indD σ := by
      let σ0 : SpinConfig V := fun x =>
        if hxC : x ∈ C then ηC ⟨x, hxC⟩
        else if hxD : x ∈ D then τD ⟨x, hxD⟩
        else false
      have hσ0_mem : σ0 ∈ pinConfigs C ηC :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by simp [σ0, v.2]⟩
      have hσ0_ind : indD σ0 = 1 := by
        have hall : ∀ v : D, σ0 v.1 = τD v := fun v => by
          have hv_notC : v.1 ∉ C := Finset.disjoint_left.mp hDC v.2
          simp [σ0, hv_notC, v.2]
        dsimp only [indD]
        exact ite_eq_left_iff.mpr fun h => absurd hall h
      have hterm_pos : 0 < M.weight σ0 * indD σ0 := by
        rw [hσ0_ind, mul_one]; exact Real.exp_pos _
      exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
        (f := fun σ => M.weight σ * indD σ)
        (fun σ _ => mul_nonneg (Real.exp_pos _).le (by
          dsimp only [indD]; split_ifs <;> norm_num)) hσ0_mem)
    exact div_pos hnum_pos hden_pos
  -- Specialize `hgen` at `T = S` and `T = ∅`
  have hS_eq : M_pin.condExpect S b indD = M.condExpect (C ∪ S) η indD := hgen S b
  have hMarg_eq : (∑ σ ∈ pinConfigs D τD, M_pin.prob σ) = M.condExpect C ηC indD := by
    let b0 : SpinConfig (∅ : Finset V) := fun v => absurd v.2 (Finset.notMem_empty v.1)
    have h0 := hgen ∅ b0
    have hLHS : M_pin.condExpect ∅ b0 indD = ∑ σ ∈ pinConfigs D τD, M_pin.prob σ := by
      unfold FiniteIsingModel.condExpect FiniteIsingModel.prob FiniteIsingModel.partFn
      have hpin_empty : pinConfigs (∅ : Finset V) b0 = Finset.univ := by
        ext σ; simp [pinConfigs]
      rw [hpin_empty]
      have hfilt : (∑ σ : SpinConfig V, M_pin.weight σ * indD σ) /
            (∑ σ : SpinConfig V, M_pin.weight σ) =
          (∑ σ ∈ pinConfigs D τD, M_pin.weight σ) / (∑ σ : SpinConfig V, M_pin.weight σ) := by
        congr 1
        dsimp only [indD, pinConfigs]
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
      rw [hfilt, Finset.sum_div]
    have hRHS : M.condExpect (C ∪ ∅)
          (fun v => if hv : v.1 ∈ C then ηC ⟨v.1, hv⟩
            else b0 ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩) indD =
        M.condExpect C ηC indD := by
      unfold FiniteIsingModel.condExpect
      have hpin_eq : pinConfigs (C ∪ ∅)
            (fun v => if hv : v.1 ∈ C then ηC ⟨v.1, hv⟩
              else b0 ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩) =
          pinConfigs C ηC := by
        ext σ
        simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h v; simpa [v.2] using h ⟨v.1, Finset.mem_union_left ∅ v.2⟩
        · intro h v
          have hvC : v.1 ∈ C := by simpa using v.2
          simpa [hvC] using h ⟨v.1, hvC⟩
      rw [hpin_eq]
    rw [← hLHS, h0, hRHS]
  exact ⟨hpos, hS_eq, hMarg_eq⟩

private lemma finiteIsing_condExpect_global_iso_pc
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (M₁ : FiniteIsingModel V₁) (M₂ : FiniteIsingModel V₂) (e : V₁ ≃ V₂)
    (hJ : ∀ u v : V₁, M₁.J u v = M₂.J (e u) (e v))
    (hh : ∀ u : V₁, M₁.h u = M₂.h (e u))
    (S₁ : Finset V₁) (b₁ : SpinConfig S₁) (f₁ : SpinConfig V₁ → ℝ) (f₂ : SpinConfig V₂ → ℝ)
    (hf : ∀ σ₂ : SpinConfig V₂, f₁ (fun v => σ₂ (e v)) = f₂ σ₂) :
    let S₂ : Finset V₂ := S₁.map e.toEmbedding
    let b₂ : SpinConfig S₂ := fun w => b₁ ⟨e.symm w.1, by
      rcases Finset.mem_map.mp w.2 with ⟨u, hu, hwu⟩
      have hsymm : e.symm w.1 = u := by rw [← hwu]; exact e.symm_apply_apply u
      rw [hsymm]; exact hu⟩
    M₁.condExpect S₁ b₁ f₁ = M₂.condExpect S₂ b₂ f₂ := by
  intro S₂ b₂
  let eCfg : SpinConfig V₂ ≃ SpinConfig V₁ :=
    { toFun := fun σ₂ v => σ₂ (e v)
      invFun := fun σ₁ w => σ₁ (e.symm w)
      left_inv := fun σ₂ => funext fun w => by simp
      right_inv := fun σ₁ => funext fun v => by simp }
  have hwt : ∀ σ₂ : SpinConfig V₂, M₁.weight (eCfg σ₂) = M₂.weight σ₂ := by
    intro σ₂
    unfold FiniteIsingModel.weight FiniteIsingModel.hamiltonian
    congr 1; congr 1
    · congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun v _ => by simp [eCfg, hJ u v]
    · rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun u _ => by simp [eCfg, hh u]
  have hmem_iff : ∀ σ₂ : SpinConfig V₂, eCfg σ₂ ∈ pinConfigs S₁ b₁ ↔ σ₂ ∈ pinConfigs S₂ b₂ := by
    intro σ₂
    simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h w
      rcases Finset.mem_map.mp w.2 with ⟨u, hu, hwu⟩
      have h1 := h ⟨u, hu⟩
      dsimp only [b₂, eCfg, Equiv.coe_fn_mk] at h1 ⊢
      have hsymm : e.symm w.1 = u := by
        rw [← hwu]; exact Equiv.symm_apply_apply e u
      have hw_eq : w.1 = e u := hwu.symm
      calc σ₂ w.1 = σ₂ (e u) := congrArg σ₂ hw_eq
        _ = b₁ ⟨u, hu⟩ := h1
        _ = b₁ ⟨e.symm w.1, _⟩ := congrArg b₁ (Subtype.ext hsymm.symm)
    · intro h u
      have hu2 : e u.1 ∈ S₂ := Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩
      have h1 := h ⟨e u.1, hu2⟩
      dsimp only [b₂, eCfg, Equiv.coe_fn_mk] at h1 ⊢
      rw [h1]
      congr 1
      exact Subtype.ext (Equiv.symm_apply_apply e u.1)
  have hnum : (∑ σ₁ ∈ pinConfigs S₁ b₁, M₁.weight σ₁ * f₁ σ₁) =
      ∑ σ₂ ∈ pinConfigs S₂ b₂, M₂.weight σ₂ * f₂ σ₂ := by
    unfold pinConfigs
    rw [Finset.sum_filter, ← Equiv.sum_comp eCfg, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    have hiff := hmem_iff σ₂
    simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
    by_cases h : ∀ v : S₂, σ₂ v.1 = b₂ v
    · have h1 : ∀ v : S₁, eCfg σ₂ v.1 = b₁ v := hiff.mpr h
      rw [ite_eq_left_iff.mpr (fun hc => absurd h1 hc),
          ite_eq_left_iff.mpr (fun hc => absurd h hc)]
      exact congrArg₂ (· * ·) (hwt σ₂) (hf σ₂)
    · have h1 : ¬∀ v : S₁, eCfg σ₂ v.1 = b₁ v := mt hiff.mp h
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc h1),
          ite_eq_right_iff.mpr (fun hc => absurd hc h)]
  have hden : (∑ σ₁ ∈ pinConfigs S₁ b₁, M₁.weight σ₁) =
      ∑ σ₂ ∈ pinConfigs S₂ b₂, M₂.weight σ₂ := by
    unfold pinConfigs
    rw [Finset.sum_filter, ← Equiv.sum_comp eCfg, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    have hiff := hmem_iff σ₂
    simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
    by_cases h : ∀ v : S₂, σ₂ v.1 = b₂ v
    · have h1 : ∀ v : S₁, eCfg σ₂ v.1 = b₁ v := hiff.mpr h
      rw [ite_eq_left_iff.mpr (fun hc => absurd h1 hc),
          ite_eq_left_iff.mpr (fun hc => absurd h hc)]
      exact hwt σ₂
    · have h1 : ¬∀ v : S₁, eCfg σ₂ v.1 = b₁ v := mt hiff.mp h
      rw [ite_eq_right_iff.mpr (fun hc => absurd hc h1),
          ite_eq_right_iff.mpr (fun hc => absurd hc h)]
  unfold FiniteIsingModel.condExpect
  rw [hnum, hden]

private lemma finiteIsing_condExpect_indicator_eq_ratio_pc {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (D S : Finset V) (τD : SpinConfig D) (b : SpinConfig S) :
    M.condExpect S b (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) =
      M.jointMarginalProb D S τD b / (∑ σ ∈ pinConfigs S b, M.prob σ) := by
  have hZ : 0 < M.partFn := by
    unfold FiniteIsingModel.partFn FiniteIsingModel.weight
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩
  have hnum :
      (∑ σ ∈ pinConfigs S b,
          M.weight σ * (if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0)) / M.partFn =
      M.jointMarginalProb D S τD b := by
    unfold FiniteIsingModel.jointMarginalProb FiniteIsingModel.prob
    rw [Finset.sum_div]
    have hfilter :
        Finset.univ.filter (fun σ : SpinConfig V =>
          (∀ v : D, σ v.1 = τD v) ∧ (∀ v : S, σ v.1 = b v)) =
        (pinConfigs S b).filter (fun σ => ∀ v : D, σ v.1 = τD v) := by
      ext σ; simp [pinConfigs, and_comm]
    rw [hfilter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
  have hden :
      (∑ σ ∈ pinConfigs S b, M.weight σ) / M.partFn =
      ∑ σ ∈ pinConfigs S b, M.prob σ := by
    unfold FiniteIsingModel.prob; rw [Finset.sum_div]
  unfold FiniteIsingModel.condExpect
  rw [← hnum, ← hden, div_div_div_cancel_right₀ hZ.ne']

/-- Concentric-cube theorem (standalone): Transfers the `Q_{4R}(0)` Huang Cor. 14.10 `(I3)`
premise (comparing `M4.condExpect C ηC indD` against `M4.condExpect (C ∪ S) η indD`) directly to
the concrete `Fin (2 * (4 * R) + 1)³` free cube, automatically proving `c_lo ≤ c_hi`,
`1 ≤ c_hi / c_lo`, BOTH the `pinnedPrefixModel` joint-marginal ratio bound (feeding Section 4 (torus spectrum))
AND the uniform boundary-independent `m_s` lower/upper `condExpect` bound (feeding Section 4.2). -/
theorem huang_I3_cubePts_to_free_cube_pinned_ratio_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (c_lo c_hi : ℝ) (k_H : ℕ) (hc_lo : 0 < c_lo) (_hc_hi : 0 < c_hi)
    (hI3_huang :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
          Finset.Icc (x.2.2 - r) (x.2.2 + r)
      let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        (cubePts x r).filter (fun y =>
          |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
      let freeCubeModel : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ),
          FiniteIsingModel ↥(cubePts x r) := fun k _ _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
      ∀ k : ℕ, k_H ≤ k →
        let M4 := freeCubeModel k (0, 0, 0) (4 * seq.R k)
        let S : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k)) :=
          (Finset.univ : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))).filter
            (fun u => u.1 ∈ cubeFaces (0, 0, 0) (4 * seq.R k))
        ∀ (D C : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))),
          D.Nonempty → (∀ u ∈ D, u.1 ∈ cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
          ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
            let indD : SpinConfig ↥(cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
              fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
            let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
            c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧
            M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD) :
    c_lo ≤ c_hi ∧ 1 ≤ c_hi / c_lo ∧
    ∀ (k : ℕ), k_H ≤ k →
      let R := seq.R k
      let r_s : ℕ := 4 * R
      let Vs := Fin (2 * r_s + 1) × Fin (2 * r_s + 1) × Fin (2 * r_s + 1)
      let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
      let FreeBd_s : Finset Vs := Finset.univ.filter (fun u =>
        u.1.1 = 0 ∨ u.1.1 = 2 * r_s ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * r_s ∨
        u.2.2.1 = 0 ∨ u.2.2.1 = 2 * r_s)
      ∀ (M_free_s : FiniteIsingModel Vs),
        (∀ u v : Vs, M_free_s.J u v =
          if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
          then seq.β k else 0) →
        (∀ u : Vs, M_free_s.h u = seq.h k) →
        ∀ (D C_free : Finset Vs),
          D.Nonempty →
          (∀ v ∈ D, distNat v.1.1 r_s ≤ R ∧ distNat v.2.1.1 r_s ≤ R ∧ distNat v.2.2.1 r_s ≤ R) →
          Disjoint C_free D →
          ∀ (τ_free : SpinConfig C_free) (τD : SpinConfig D),
            let M_s_pin := pinnedPrefixModel M_free_s C_free τ_free
            (∀ b_ref : SpinConfig FreeBd_s,
              c_lo * (∑ σ ∈ pinConfigs D τD, M_s_pin.prob σ) *
                  (∑ σ ∈ pinConfigs FreeBd_s b_ref, M_s_pin.prob σ) ≤
                M_s_pin.jointMarginalProb D FreeBd_s τD b_ref ∧
              M_s_pin.jointMarginalProb D FreeBd_s τD b_ref ≤
                c_hi * (∑ σ ∈ pinConfigs D τD, M_s_pin.prob σ) *
                  (∑ σ ∈ pinConfigs FreeBd_s b_ref, M_s_pin.prob σ)) ∧
            (∃ m_s : ℝ, 0 < m_s ∧
              ∀ b_ref : SpinConfig FreeBd_s,
                m_s ≤ M_s_pin.condExpect FreeBd_s b_ref
                  (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) ∧
                M_s_pin.condExpect FreeBd_s b_ref
                  (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) ≤
                  (c_hi / c_lo) * m_s) := by
  let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
    Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
      Finset.Icc (x.2.2 - r) (x.2.2 + r)
  let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
    (cubePts x r).filter (fun y =>
      |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
  let freeCubeModel : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ), FiniteIsingModel ↥(cubePts x r) :=
    fun k x r =>
      { J := fun u v =>
          if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
          then seq.β k else 0
        h := fun _ => seq.h k
        J_symm := fun u v => by
          have h1 : |u.1.1 - v.1.1| = |v.1.1 - u.1.1| := abs_sub_comm _ _
          have h2 : |u.1.2.1 - v.1.2.1| = |v.1.2.1 - u.1.2.1| := abs_sub_comm _ _
          have h3 : |u.1.2.2 - v.1.2.2| = |v.1.2.2 - u.1.2.2| := abs_sub_comm _ _
          simp only [h1, h2, h3]
        J_nonneg := fun u v => by split_ifs <;> [exact (seq.β_pos k).le; exact le_rfl]
        J_diag := fun u => by simp }
  -- Step 1: Derive `c_lo ≤ c_hi` automatically by evaluating `hI3_huang` at `k = k_H`, `D = {(0,0,0)}`, `C = ∅`
  have hcle : c_lo ≤ c_hi := by
    let R0 := seq.R k_H
    let r0 := 4 * R0
    let M4 := freeCubeModel k_H (0, 0, 0) r0
    let S : Finset ↥(cubePts (0, 0, 0) r0) :=
      Finset.univ.filter (fun u => u.1 ∈ cubeFaces (0, 0, 0) r0)
    have h0_mem : ((0 : ℤ), (0 : ℤ), (0 : ℤ)) ∈ cubePts (0, 0, 0) r0 := by
      simp only [cubePts, Finset.mem_product, Finset.mem_Icc]
      omega
    let v0 : ↥(cubePts (0, 0, 0) r0) := ⟨(0, 0, 0), h0_mem⟩
    let D0 : Finset ↥(cubePts (0, 0, 0) r0) := {v0}
    have hD0_sub : ∀ u ∈ D0, u.1 ∈ cubePts (0, 0, 0) R0 := by
      intro u hu
      rw [Finset.mem_singleton.mp hu]
      simp only [v0, cubePts, Finset.mem_product, Finset.mem_Icc]
      omega
    have hH0 := hI3_huang k_H le_rfl D0 ∅ (Finset.singleton_nonempty v0) hD0_sub
      (Finset.disjoint_empty_right D0) (fun _ => true) (fun _ => true)
    have hpos0 := (pinnedPrefixModel_condExpect_and_marginal_eq_condExpect_proof M4 D0 ∅ S
      (Finset.disjoint_empty_right D0)
      (fun v => absurd v.2 (Finset.notMem_empty v.1)) (fun _ => true) (fun _ => true)).1
    have hη_eq : (fun v : ↥(∅ : Finset ↥(cubePts (0, 0, 0) r0)) => true) =
        (fun v : ↥(∅ : Finset ↥(cubePts (0, 0, 0) r0)) => absurd v.2 (Finset.notMem_empty v.1)) :=
      funext fun v => absurd v.2 (Finset.notMem_empty v.1)
    rw [← hη_eq] at hpos0
    nlinarith [hH0.1, hH0.2, hpos0]
  have hMbd_ge : 1 ≤ c_hi / c_lo := (one_le_div hc_lo).mpr hcle
  refine ⟨hcle, hMbd_ge, ?_⟩
  intro k hk R r_s Vs distNat FreeBd_s M_free_s hJ_s hh_s D C_free hD_ne hD_QR hCD τ_free τD M_s_pin
  let M4 := freeCubeModel k (0, 0, 0) r_s
  let S4 : Finset ↥(cubePts (0, 0, 0) r_s) :=
    Finset.univ.filter (fun u => u.1 ∈ cubeFaces (0, 0, 0) r_s)
  -- Canonical bijection `e : Vs ≃ ↥(cubePts (0, 0, 0) r_s)`
  let e : Vs ≃ ↥(cubePts (0, 0, 0) r_s) :=
    { toFun := fun u =>
        ⟨((u.1.1 : ℤ) - (r_s : ℤ), (u.2.1.1 : ℤ) - (r_s : ℤ), (u.2.2.1 : ℤ) - (r_s : ℤ)), by
          have h1 := u.1.2; have h2 := u.2.1.2; have h3 := u.2.2.2
          simp only [cubePts, Finset.mem_product, Finset.mem_Icc]
          omega⟩
      invFun := fun y =>
        (⟨(y.1.1 + (r_s : ℤ)).toNat, by
            have hy := y.2; simp only [cubePts, Finset.mem_product, Finset.mem_Icc] at hy; omega⟩,
         ⟨(y.1.2.1 + (r_s : ℤ)).toNat, by
            have hy := y.2; simp only [cubePts, Finset.mem_product, Finset.mem_Icc] at hy; omega⟩,
         ⟨(y.1.2.2 + (r_s : ℤ)).toNat, by
            have hy := y.2; simp only [cubePts, Finset.mem_product, Finset.mem_Icc] at hy; omega⟩)
      left_inv := fun u => by
        refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        all_goals dsimp only; omega
      right_inv := fun y => by
        have hy := y.2; simp only [cubePts, Finset.mem_product, Finset.mem_Icc] at hy
        apply Subtype.ext
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        all_goals dsimp only; omega }
  have hJ_iso : ∀ u v : Vs, M_free_s.J u v = M4.J (e u) (e v) := by
    intro u v
    rw [hJ_s u v]
    dsimp only [M4, freeCubeModel, e, Equiv.coe_fn_mk, distNat]
    have habs : ∀ a b : ℕ, |((a : ℤ) - (r_s : ℤ)) - ((b : ℤ) - (r_s : ℤ))| =
        ((if b ≤ a then a - b else b - a : ℕ) : ℤ) := fun a b => by
      split_ifs <;> [rw [abs_of_nonneg (by omega)]; rw [abs_of_neg (by omega)]] <;> omega
    rw [habs u.1.1 v.1.1, habs u.2.1.1 v.2.1.1, habs u.2.2.1 v.2.2.1]
    have hiff : ((if v.1.1 ≤ u.1.1 then u.1.1 - v.1.1 else v.1.1 - u.1.1 : ℕ) : ℤ) +
        ((if v.2.1.1 ≤ u.2.1.1 then u.2.1.1 - v.2.1.1 else v.2.1.1 - u.2.1.1 : ℕ) : ℤ) +
        ((if v.2.2.1 ≤ u.2.2.1 then u.2.2.1 - v.2.2.1 else v.2.2.1 - u.2.2.1 : ℕ) : ℤ) = 1 ↔
        (if v.1.1 ≤ u.1.1 then u.1.1 - v.1.1 else v.1.1 - u.1.1) +
        (if v.2.1.1 ≤ u.2.1.1 then u.2.1.1 - v.2.1.1 else v.2.1.1 - u.2.1.1) +
        (if v.2.2.1 ≤ u.2.2.1 then u.2.2.1 - v.2.2.1 else v.2.2.1 - u.2.2.1) = 1 := by omega
    exact if_congr hiff.symm rfl rfl
  have hh_iso : ∀ u : Vs, M_free_s.h u = M4.h (e u) := fun u => hh_s u
  have hS_map : FreeBd_s.map e.toEmbedding = S4 := by
    ext y
    simp only [FreeBd_s, S4, cubeFaces, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 := u.1.2; have h2 := u.2.1.2; have h3 := u.2.2.2
      refine ⟨(e u).2, ?_⟩
      dsimp only [e, Equiv.coe_fn_mk]
      rcases hu with h | h | h | h | h | h
      · left; rw [h]; simp
      · left; rw [h]; push_cast; rw [show (2 : ℤ) * r_s - r_s - 0 = r_s by ring, abs_of_nonneg (by omega)]
      · right; left; rw [h]; simp
      · right; left; rw [h]; push_cast; rw [show (2 : ℤ) * r_s - r_s - 0 = r_s by ring, abs_of_nonneg (by omega)]
      · right; right; rw [h]; simp
      · right; right; rw [h]; push_cast; rw [show (2 : ℤ) * r_s - r_s - 0 = r_s by ring, abs_of_nonneg (by omega)]
    · rintro ⟨_, hyf⟩
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      have hy := y.2; simp only [cubePts, Finset.mem_product, Finset.mem_Icc] at hy
      dsimp only [e, Equiv.coe_fn_symm_mk]
      rcases hyf with h | h | h <;> rw [sub_zero, abs_eq (by omega : (0 : ℤ) ≤ r_s)] at h <;>
        rcases h with h | h <;> omega
  let D4 : Finset ↥(cubePts (0, 0, 0) r_s) := D.map e.toEmbedding
  let C4 : Finset ↥(cubePts (0, 0, 0) r_s) := C_free.map e.toEmbedding
  have hD4_ne : D4.Nonempty := hD_ne.map
  have hD4_QR : ∀ y ∈ D4, y.1 ∈ cubePts (0, 0, 0) R := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨u, hu, rfl⟩
    have hQR := hD_QR u hu
    dsimp only [distNat] at hQR
    simp only [Equiv.toEmbedding_apply, e, Equiv.coe_fn_mk, cubePts, Finset.mem_product, Finset.mem_Icc]
    split_ifs at hQR <;> omega
  have hD4C4 : Disjoint D4 C4 := by
    rw [Finset.disjoint_left]
    intro y hyD hyC
    rcases Finset.mem_map.mp hyD with ⟨u, hu, rfl⟩
    rcases Finset.mem_map.mp hyC with ⟨v, hv, hev⟩
    have huv : v = u := e.injective hev
    exact Finset.disjoint_left.mp hCD (huv ▸ hv) hu
  let i4 : SpinConfig D4 := fun y => τD ⟨e.symm y.1, by
    rcases Finset.mem_map.mp y.2 with ⟨u, hu, hyu⟩
    have hsymm : e.symm y.1 = u := by rw [← hyu]; exact e.symm_apply_apply u
    rw [hsymm]; exact hu⟩
  let indD : SpinConfig Vs → ℝ := fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0
  let indD4 : SpinConfig ↥(cubePts (0, 0, 0) r_s) → ℝ :=
    fun σ => if ∀ v : D4, σ v.1 = i4 v then (1 : ℝ) else 0
  have hind_iso : ∀ σ₂ : SpinConfig ↥(cubePts (0, 0, 0) r_s), indD (fun v => σ₂ (e v)) = indD4 σ₂ := by
    intro σ₂
    dsimp only [indD, indD4]
    congr 1
    refine propext ⟨fun h y => ?_, fun h u => ?_⟩
    · rcases Finset.mem_map.mp y.2 with ⟨u, hu, hyu⟩
      have h1 := h ⟨u, hu⟩
      have hsymm : e.symm y.1 = u := by rw [← hyu]; exact e.symm_apply_apply u
      have hy_eq : y.1 = e u := hyu.symm
      rw [hy_eq, h1]
      dsimp only [i4]
      congr 1; exact Subtype.ext hsymm.symm
    · have hu4 : e u.1 ∈ D4 := Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩
      have h1 := h ⟨e u.1, hu4⟩
      dsimp only [i4] at h1
      rw [h1]
      congr 1; exact Subtype.ext (e.symm_apply_apply u.1)
  -- Core per-boundary bound on `M_s_pin.condExpect FreeBd_s b_ref indD`
  have hcond_bound : ∀ b_ref : SpinConfig FreeBd_s,
      c_lo * (∑ σ ∈ pinConfigs D τD, M_s_pin.prob σ) ≤
        M_s_pin.condExpect FreeBd_s b_ref indD ∧
      M_s_pin.condExpect FreeBd_s b_ref indD ≤
        c_hi * (∑ σ ∈ pinConfigs D τD, M_s_pin.prob σ) := by
    intro b_ref
    obtain ⟨_, hS_eq, hMarg_eq⟩ :=
      pinnedPrefixModel_condExpect_and_marginal_eq_condExpect_proof M_free_s D C_free FreeBd_s
        hCD.symm τ_free τD b_ref
    let ηs : SpinConfig ↥(C_free ∪ FreeBd_s) := fun v =>
      if hv : v.1 ∈ C_free then τ_free ⟨v.1, hv⟩
      else b_ref ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
    have hCS_map : (C_free ∪ FreeBd_s).map e.toEmbedding = C4 ∪ S4 := by
      rw [Finset.map_union, hS_map]
    have hC_eq : M_free_s.condExpect C_free τ_free indD =
        M4.condExpect C4 (fun w => τ_free ⟨e.symm w.1, by
          rcases Finset.mem_map.mp w.2 with ⟨u, hu, hwu⟩
          have hsymm : e.symm w.1 = u := by rw [← hwu]; exact e.symm_apply_apply u
          rw [hsymm]; exact hu⟩) indD4 :=
      finiteIsing_condExpect_global_iso_pc M_free_s M4 e hJ_iso hh_iso C_free τ_free indD indD4 hind_iso
    have hCS_eq_raw := finiteIsing_condExpect_global_iso_pc M_free_s M4 e hJ_iso hh_iso
      (C_free ∪ FreeBd_s) ηs indD indD4 hind_iso
    let η4 : SpinConfig ↥(C4 ∪ S4) := fun w => ηs ⟨e.symm w.1, by
      have hw' : w.1 ∈ (C_free ∪ FreeBd_s).map e.toEmbedding := hCS_map.symm ▸ w.2
      rcases Finset.mem_map.mp hw' with ⟨u, hu, hwu⟩
      have hsymm : e.symm w.1 = u := by rw [← hwu]; exact e.symm_apply_apply u
      rw [hsymm]; exact hu⟩
    have hCS_eq : M_free_s.condExpect (C_free ∪ FreeBd_s) ηs indD = M4.condExpect (C4 ∪ S4) η4 indD4 := by
      rw [hCS_eq_raw]
      unfold FiniteIsingModel.condExpect
      have hpin_eq : pinConfigs ((C_free ∪ FreeBd_s).map e.toEmbedding)
            (fun w => ηs ⟨e.symm w.1, by
              rcases Finset.mem_map.mp w.2 with ⟨u, hu, hwu⟩
              have hsymm : e.symm w.1 = u := by rw [← hwu]; exact e.symm_apply_apply u
              rw [hsymm]; exact hu⟩) =
          pinConfigs (C4 ∪ S4) η4 := by
        ext σ
        simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h w; exact h ⟨w.1, hCS_map.symm ▸ w.2⟩
        · intro h w; exact h ⟨w.1, hCS_map ▸ w.2⟩
      rw [hpin_eq]
    have hη4_C : (fun v : C4 => η4 ⟨v.1, Finset.mem_union_left S4 v.2⟩) =
        (fun w : C4 => τ_free ⟨e.symm w.1, by
          rcases Finset.mem_map.mp w.2 with ⟨u, hu, hwu⟩
          have hsymm : e.symm w.1 = u := by rw [← hwu]; exact e.symm_apply_apply u
          rw [hsymm]; exact hu⟩) := by
      funext w
      rcases Finset.mem_map.mp w.2 with ⟨u, hu, hwu⟩
      dsimp only [η4, ηs]
      have hmem : e.symm w.1 ∈ C_free := by rw [← hwu]; simpa using hu
      simp only [hmem, ↓reduceDIte]
    have hH := hI3_huang k hk D4 C4 hD4_ne hD4_QR hD4C4 i4 η4
    rw [hS_eq, hMarg_eq, hC_eq, hCS_eq, ← hη4_C]
    exact hH
  have hpD_pos : 0 < ∑ σ ∈ pinConfigs D τD, M_s_pin.prob σ := by
    have hZ : 0 < M_s_pin.partFn := by
      unfold FiniteIsingModel.partFn FiniteIsingModel.weight
      exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩
    refine Finset.sum_pos (fun _ _ => div_pos (Real.exp_pos _) hZ) ?_
    exact ⟨fun v => if hv : v ∈ D then τD ⟨v, hv⟩ else false,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by simp [v.2]⟩⟩
  refine ⟨fun b_ref => ?_, ⟨c_lo * (∑ σ ∈ pinConfigs D τD, M_s_pin.prob σ), mul_pos hc_lo hpD_pos, fun b_ref => ?_⟩⟩
  · have hpS_pos : 0 < ∑ σ ∈ pinConfigs FreeBd_s b_ref, M_s_pin.prob σ := by
      have hZ : 0 < M_s_pin.partFn := by
        unfold FiniteIsingModel.partFn FiniteIsingModel.weight
        exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩
      refine Finset.sum_pos (fun _ _ => div_pos (Real.exp_pos _) hZ) ?_
      exact ⟨fun v => if hv : v ∈ FreeBd_s then b_ref ⟨v, hv⟩ else false,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by simp [v.2]⟩⟩
    have hb := hcond_bound b_ref
    rw [finiteIsing_condExpect_indicator_eq_ratio_pc M_s_pin D FreeBd_s τD b_ref] at hb
    exact ⟨(le_div_iff₀ hpS_pos).mp hb.1, (div_le_iff₀ hpS_pos).mp hb.2⟩
  · have hb := hcond_bound b_ref
    have hmul : (c_hi / c_lo) * (c_lo * ∑ σ ∈ pinConfigs D τD, M_s_pin.prob σ) =
        c_hi * ∑ σ ∈ pinConfigs D τD, M_s_pin.prob σ := by field_simp [hc_lo.ne']
    rw [hmul]
    exact hb

/-! ### Part 4: Concentric-Cube Patch & Boundary Correspondence (`A_pat0`/`S_s0` and `L_pat0`/`S_L0`) -/

/-- 1D exact torus-cube distance equality for centers inside `[r_B - r_max, r_B + r_max]` when
`r_B + r_max + rad < N` and `2 * r_B + 1 < N`. -/
private lemma zmod_ref_ball_1d_pc {N r_B rad c : ℕ} [NeZero N]
    (_hc_lo : rad ≤ c) (hc_hi : c + rad ≤ 2 * r_B)
    (hwrap : c + rad < N) (hwrap2 : 2 * r_B - c + rad < N)
    (hN2 : 2 * rad < N)
    (u : Fin (2 * r_B + 1)) :
    let x : ZMod N := (u.1 : ZMod N) - (r_B : ZMod N)
    let cx : ZMod N := (c : ZMod N) - (r_B : ZMod N)
    (distNat_pc u.1 c < rad ↔ min (x - cx).val (cx - x).val < rad) ∧
    (distNat_pc u.1 c ≤ rad ↔ min (x - cx).val (cx - x).val ≤ rad) ∧
    (distNat_pc u.1 c = rad ↔ min (x - cx).val (cx - x).val = rad) := by
  intro x cx
  have hu := u.2
  have hdiff1 : x - cx = (u.1 : ZMod N) - (c : ZMod N) := by dsimp only [x, cx]; ring
  have hdiff2 : cx - x = (c : ZMod N) - (u.1 : ZMod N) := by dsimp only [x, cx]; ring
  have hcase : ∀ d : ℕ, d = distNat_pc u.1 c →
      min (x - cx).val (cx - x).val = min d (N - d) := by
    intro d hd
    rw [hdiff1, hdiff2]
    unfold distNat_pc at hd
    by_cases hge : c ≤ u.1
    · simp only [hge, ↓reduceIte] at hd
      have hd_lt : d < N := by omega
      have hv1 : ((u.1 : ZMod N) - (c : ZMod N)).val = d := by
        rw [← Nat.cast_sub hge, ← hd, ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt]
      by_cases hd0 : d = 0
      · have hcu : u.1 = c := by omega
        rw [hcu, sub_self, ZMod.val_zero, hd0]; simp
      · have hsub2 : ((c : ZMod N) - (u.1 : ZMod N)) = ((N - d : ℕ) : ZMod N) := by
          have h1 : (N - d) + d = N := by omega
          have hz : (((N - d : ℕ) : ZMod N) + ((u.1 : ZMod N) - (c : ZMod N))) = 0 := by
            rw [← Nat.cast_sub hge, ← hd]; norm_cast; rw [h1, ZMod.natCast_self]
          linear_combination -hz
        have hv2 : ((c : ZMod N) - (u.1 : ZMod N)).val = N - d := by
          rw [hsub2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [hv1, hv2]
    · simp only [hge, ↓reduceIte] at hd
      have hle : u.1 ≤ c := by omega
      have hd_lt : d < N := by omega
      have hv2 : ((c : ZMod N) - (u.1 : ZMod N)).val = d := by
        rw [← Nat.cast_sub hle, ← hd, ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt]
      have hd_pos : 0 < d := by omega
      have hsub1 : ((u.1 : ZMod N) - (c : ZMod N)) = ((N - d : ℕ) : ZMod N) := by
        have h1 : (N - d) + d = N := by omega
        have hz : (((N - d : ℕ) : ZMod N) + ((c : ZMod N) - (u.1 : ZMod N))) = 0 := by
          rw [← Nat.cast_sub hle, ← hd]; norm_cast; rw [h1, ZMod.natCast_self]
        linear_combination -hz
      have hv1 : ((u.1 : ZMod N) - (c : ZMod N)).val = N - d := by
        rw [hsub1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [hv1, hv2, min_comm]
  have hmin := hcase (distNat_pc u.1 c) rfl
  have hd_ub : distNat_pc u.1 c ≤ max c (2 * r_B - c) := by
    unfold distNat_pc; split_ifs <;> omega
  have hN_sub : rad < N - distNat_pc u.1 c := by omega
  rw [hmin]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Exact equality between embedded reference balls (`refBallIntNat` / `refBallBdNat`) in
`RefCube r_B` and canonical torus-cube interior / boundary (`Int_c` / `Bd_c`) in `TorusBox w w w R`. -/
private lemma ref_ball_image_eq_torus_cube_pc {w R r_B rad : ℕ} [NeZero (w * R)]
    (hfit : 2 * rad < w * R)
    (c1 c2 c3 : ℕ)
    (hc1_lo : rad ≤ c1) (hc1_hi : c1 + rad ≤ 2 * r_B)
    (hc2_lo : rad ≤ c2) (hc2_hi : c2 + rad ≤ 2 * r_B)
    (hc3_lo : rad ≤ c3) (hc3_hi : c3 + rad ≤ 2 * r_B)
    (hw1a : c1 + rad < w * R) (hw1b : 2 * r_B - c1 + rad < w * R)
    (hw2a : c2 + rad < w * R) (hw2b : 2 * r_B - c2 + rad < w * R)
    (hw3a : c3 + rad < w * R) (hw3b : 2 * r_B - c3 + rad < w * R) :
    let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
      fun u =>
        (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
         ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
         ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
    let c_tor : TorusBox w w w R :=
      (((c1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
       ((c2 : ZMod (w * R)) - (r_B : ZMod (w * R))),
       ((c3 : ZMod (w * R)) - (r_B : ZMod (w * R))))
    (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
      max (distNat_pc u.1.1 c1) (max (distNat_pc u.2.1.1 c2) (distNat_pc u.2.2.1 c3)) < rad)).image emb0 =
      Finset.univ.filter (fun x : TorusBox w w w R =>
        min (x.1 - c_tor.1).val (c_tor.1 - x.1).val < rad ∧
        min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val < rad ∧
        min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val < rad) ∧
    (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
      max (distNat_pc u.1.1 c1) (max (distNat_pc u.2.1.1 c2) (distNat_pc u.2.2.1 c3)) = rad)).image emb0 =
      Finset.univ.filter (fun x : TorusBox w w w R =>
        min (x.1 - c_tor.1).val (c_tor.1 - x.1).val ≤ rad ∧
        min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val ≤ rad ∧
        min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val ≤ rad ∧
        ¬(min (x.1 - c_tor.1).val (c_tor.1 - x.1).val < rad ∧
          min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val < rad ∧
          min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val < rad)) := by
  intro emb0 c_tor
  -- Helper: any `x : ZMod (w * R)` within torus distance `≤ rad` of `c_i - r_B` lifts to `Fin (2*r_B+1)`
  have hlift1D : ∀ (ci : ℕ), rad ≤ ci → ci + rad ≤ 2 * r_B →
      ∀ (xi : ZMod (w * R)),
        let cxi : ZMod (w * R) := (ci : ZMod (w * R)) - (r_B : ZMod (w * R))
        min (xi - cxi).val (cxi - xi).val ≤ rad →
        ∃ ui : Fin (2 * r_B + 1), (ui.1 : ZMod (w * R)) - (r_B : ZMod (w * R)) = xi := by
    intro ci hlo hhi xi cxi hle
    by_cases h1 : (xi - cxi).val ≤ rad
    · refine ⟨⟨ci + (xi - cxi).val, by omega⟩, ?_⟩
      dsimp only [cxi] at h1 ⊢
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    · have h2 : (cxi - xi).val ≤ rad := by omega
      refine ⟨⟨ci - (cxi - xi).val, by omega⟩, ?_⟩
      rw [Nat.cast_sub (by omega : (cxi - xi).val ≤ ci), ZMod.natCast_zmod_val]
      dsimp only [cxi]; ring
  constructor
  · ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 := (zmod_ref_ball_1d_pc hc1_lo hc1_hi hw1a hw1b hfit u.1).1
      have h2 := (zmod_ref_ball_1d_pc hc2_lo hc2_hi hw2a hw2b hfit u.2.1).1
      have h3 := (zmod_ref_ball_1d_pc hc3_lo hc3_hi hw3a hw3b hfit u.2.2).1
      exact ⟨h1.mp (lt_of_le_of_lt (le_max_left _ _) hu),
             h2.mp (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hu),
             h3.mp (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hu)⟩
    · rintro ⟨hx1, hx2, hx3⟩
      obtain ⟨u1, hu1⟩ := hlift1D c1 hc1_lo hc1_hi x.1 hx1.le
      obtain ⟨u2, hu2⟩ := hlift1D c2 hc2_lo hc2_hi x.2.1 hx2.le
      obtain ⟨u3, hu3⟩ := hlift1D c3 hc3_lo hc3_hi x.2.2 hx3.le
      refine ⟨(u1, u2, u3), ?_, Prod.ext hu1 (Prod.ext hu2 hu3)⟩
      rw [← hu1] at hx1; rw [← hu2] at hx2; rw [← hu3] at hx3
      have h1 := (zmod_ref_ball_1d_pc hc1_lo hc1_hi hw1a hw1b hfit u1).1.mpr hx1
      have h2 := (zmod_ref_ball_1d_pc hc2_lo hc2_hi hw2a hw2b hfit u2).1.mpr hx2
      have h3 := (zmod_ref_ball_1d_pc hc3_lo hc3_hi hw3a hw3b hfit u3).1.mpr hx3
      exact max_lt h1 (max_lt h2 h3)
  · ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 := zmod_ref_ball_1d_pc hc1_lo hc1_hi hw1a hw1b hfit u.1
      have h2 := zmod_ref_ball_1d_pc hc2_lo hc2_hi hw2a hw2b hfit u.2.1
      have h3 := zmod_ref_ball_1d_pc hc3_lo hc3_hi hw3a hw3b hfit u.2.2
      refine ⟨h1.2.1.mp ((le_max_left _ _).trans hu.le),
              h2.2.1.mp (((le_max_left _ _).trans (le_max_right _ _)).trans hu.le),
              h3.2.1.mp (((le_max_right _ _).trans (le_max_right _ _)).trans hu.le), ?_⟩
      rintro ⟨hlt1, hlt2, hlt3⟩
      have d1 := h1.1.mpr hlt1; have d2 := h2.1.mpr hlt2; have d3 := h3.1.mpr hlt3
      exact absurd (max_lt d1 (max_lt d2 d3)) (by rw [hu]; exact lt_irrefl _)
    · rintro ⟨hx1, hx2, hx3, hnot⟩
      obtain ⟨u1, hu1⟩ := hlift1D c1 hc1_lo hc1_hi x.1 hx1
      obtain ⟨u2, hu2⟩ := hlift1D c2 hc2_lo hc2_hi x.2.1 hx2
      obtain ⟨u3, hu3⟩ := hlift1D c3 hc3_lo hc3_hi x.2.2 hx3
      refine ⟨(u1, u2, u3), ?_, Prod.ext hu1 (Prod.ext hu2 hu3)⟩
      rw [← hu1] at hx1 hnot; rw [← hu2] at hx2 hnot; rw [← hu3] at hx3 hnot
      have h1 := zmod_ref_ball_1d_pc hc1_lo hc1_hi hw1a hw1b hfit u1
      have h2 := zmod_ref_ball_1d_pc hc2_lo hc2_hi hw2a hw2b hfit u2
      have h3 := zmod_ref_ball_1d_pc hc3_lo hc3_hi hw3a hw3b hfit u3
      have hle1 := h1.2.1.mpr hx1
      have hle2 := h2.2.1.mpr hx2
      have hle3 := h3.2.1.mpr hx3
      have hnot' : ¬(distNat_pc u1.1 c1 < rad ∧ distNat_pc u2.1 c2 < rad ∧ distNat_pc u3.1 c3 < rad) :=
        fun ⟨a, b, c⟩ => hnot ⟨h1.1.mp a, h2.1.mp b, h3.1.mp c⟩
      refine le_antisymm (max_le hle1 (max_le hle2 hle3)) ?_
      by_cases ha : distNat_pc u1.1 c1 < rad
      · by_cases hb : distNat_pc u2.1 c2 < rad
        · have hc : rad ≤ distNat_pc u3.1 c3 := not_lt.mp fun hc => hnot' ⟨ha, hb, hc⟩
          exact hc.trans ((le_max_right _ _).trans (le_max_right _ _))
        · exact (not_lt.mp hb).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (not_lt.mp ha).trans (le_max_left _ _)

private lemma natDist_div_lt_pc {R base m q : ℕ} (hR : 0 < R) (hmq : m / R = q) :
    distNat_pc (base + m) (base + q * R) < R := by
  have hlo : q * R ≤ m := by rw [← hmq]; exact Nat.div_mul_le_self m R
  have hhi : m < q * R + R := by
    have := Nat.lt_div_mul_add (a := m) (b := R) hR
    rw [hmq] at this; linarith
  unfold distNat_pc; split_ifs <;> omega

private lemma emb0_inj_pc {w R r_B : ℕ} [NeZero (w * R)] (hfit : 2 * r_B + 1 < w * R)
    (u v : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1))
    (heq : (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
            ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
            ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R)))) =
           (((v.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
            ((v.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
            ((v.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))) :
    u = v := by
  have h1D : ∀ a b : Fin (2 * r_B + 1),
      (a.1 : ZMod (w * R)) - (r_B : ZMod (w * R)) =
        (b.1 : ZMod (w * R)) - (r_B : ZMod (w * R)) → a = b := by
    intro a b hab
    have hcast : (a.1 : ZMod (w * R)) = (b.1 : ZMod (w * R)) := by linear_combination hab
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by have := a.2; omega), Nat.mod_eq_of_lt (by have := b.2; omega)] at hval
    exact Fin.ext hval
  exact Prod.ext (h1D u.1 v.1 (congrArg Prod.fst heq))
    (Prod.ext (h1D u.2.1 v.2.1 (congrArg (fun p => p.2.1) heq))
              (h1D u.2.2 v.2.2 (congrArg (fun p => p.2.2) heq)))

/-- Concentric-cube theorem (standalone): Concentric-cube pinned small-cube ratio bounds for `A_pat0`
and `S_s0` (`rad_s = 4 * R`, covering 3D possibly clipped cells) directly from the
`Q_{4R}(0)` Huang Cor. 14.10 `(I3)` premise. -/
theorem sec4_concentric_cubes_pinned_small_cube_ratio_from_huang_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (c_lo c_hi : ℝ) (k_H : ℕ) (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hI3_huang :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
          Finset.Icc (x.2.2 - r) (x.2.2 + r)
      let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        (cubePts x r).filter (fun y =>
          |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
      let freeCubeModel : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ),
          FiniteIsingModel ↥(cubePts x r) := fun k _ _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
      ∀ k : ℕ, k_H ≤ k →
        let M4 := freeCubeModel k (0, 0, 0) (4 * seq.R k)
        let S : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k)) :=
          (Finset.univ : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))).filter
            (fun u => u.1 ∈ cubeFaces (0, 0, 0) (4 * seq.R k))
        ∀ (D C : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))),
          D.Nonempty → (∀ u ∈ D, u.1 ∈ cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
          ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
            let indD : SpinConfig ↥(cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
              fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
            let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
            c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧
            M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD) :
    1 ≤ c_hi / c_lo ∧
    ∀ (k w : ℕ), k_H ≤ k → ∀ (hw : 100 ≤ w),
      let R := seq.R k
      let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
      letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
      let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
        (seq.β k) (seq.h k) (seq.β_pos k).le
      let r_A : ℕ := (7 * w * R) / 20
      let r_B : ℕ := (9 * w * R) / 20
      let rad_s : ℕ := 4 * R
      let s_A : ℕ := (2 * r_A) / R + 1
      let p : ℕ := s_A * s_A * s_A
      let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
      let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
        fun u =>
          (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
           ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
           ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
      let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
        max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
      let A0 := (Finset.univ.filter (fun u => centerDist u ≤ r_A)).image emb0
      let A_pat0 : Fin p → Finset (TorusBox w w w R) := fun a =>
        let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
        let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
        (Finset.univ.filter (fun u =>
          centerDist u ≤ r_A ∧
          (u.1.1 - (r_B - r_A)) / R = p1.1.1 ∧
          (u.2.1.1 - (r_B - r_A)) / R = p1.2.1 ∧
          (u.2.2.1 - (r_B - r_A)) / R = p12.2.1)).image emb0
      let S_s0 : Fin p → Finset (TorusBox w w w R) := fun a =>
        let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
        let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
        let c1 : ℕ := r_B - r_A + p1.1.1 * R
        let c2 : ℕ := r_B - r_A + p1.2.1 * R
        let c3 : ℕ := r_B - r_A + p12.2.1 * R
        (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
          max (distNat u.1.1 c1) (max (distNat u.2.1.1 c2) (distNat u.2.2.1 c3)) = rad_s)).image emb0
      ∀ (hA0_u : Finset.univ.biUnion A_pat0 = A0) (i0 : SpinConfig A0) (a : Fin p),
        let C_a0 := prefixSubset A_pat0 a.1
        let τ_a0 := restrictToPrefix A_pat0 hA0_u i0 a.1
        let M0_a := pinnedPrefixModel M0 C_a0 τ_a0
        let D_a0 := A_pat0 a
        let τD0 := restrictToPatch A_pat0 hA0_u i0 a
        ∃ m_s : ℝ, 0 < m_s ∧
          ∀ b_cfg : SpinConfig (S_s0 a),
            m_s ≤ M0_a.condExpect (S_s0 a) b_cfg
              (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ∧
            M0_a.condExpect (S_s0 a) b_cfg
              (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ≤
              (c_hi / c_lo) * m_s := by
  obtain ⟨_, hMbd_ge, hHuang_free⟩ :=
    huang_I3_cubePts_to_free_cube_pinned_ratio_proof c_lo c_hi k_H hc_lo hc_hi hI3_huang
  refine ⟨hMbd_ge, ?_⟩
  intro k w hk hw R hw1 M0 r_A r_B rad_s s_A p distNat emb0 centerDist A0 A_pat0 S_s0
    hA0_u i0 a C_a0 τ_a0 M0_a D_a0 τD0
  have hR3 : 3 ≤ R := seq.R_ge_three k
  have hRpos : 0 < R := by omega
  have h100R : 100 * R ≤ w * R := Nat.mul_le_mul_right R hw
  have hwR : 300 ≤ w * R := by omega
  have h7 : 7 * w * R = 7 * (w * R) := by ring
  have h9 : 9 * w * R = 9 * (w * R) := by ring
  have hfit_B : 2 * r_B + 1 < w * R := by dsimp only [r_B]; omega
  have hrad_ge : 1 ≤ rad_s := by dsimp only [rad_s]; omega
  have hfit_s : 2 * rad_s < w * R := by dsimp only [rad_s]; omega
  have hrAB : r_A + rad_s < r_B := by dsimp only [r_A, r_B, rad_s]; omega
  let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
  let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
  let c1 : ℕ := r_B - r_A + p1.1.1 * R
  let c2 : ℕ := r_B - r_A + p1.2.1 * R
  let c3 : ℕ := r_B - r_A + p12.2.1 * R
  have hp1 : p1.1.1 * R ≤ 2 * r_A := by
    have hlt : p1.1.1 < (2 * r_A) / R + 1 := p1.1.2
    exact le_trans (Nat.mul_le_mul_right R (Nat.lt_succ_iff.mp hlt)) (Nat.div_mul_le_self (2 * r_A) R)
  have hp2 : p1.2.1 * R ≤ 2 * r_A := by
    have hlt : p1.2.1 < (2 * r_A) / R + 1 := p1.2.2
    exact le_trans (Nat.mul_le_mul_right R (Nat.lt_succ_iff.mp hlt)) (Nat.div_mul_le_self (2 * r_A) R)
  have hp3 : p12.2.1 * R ≤ 2 * r_A := by
    have hlt : p12.2.1 < (2 * r_A) / R + 1 := p12.2.2
    exact le_trans (Nat.mul_le_mul_right R (Nat.lt_succ_iff.mp hlt)) (Nat.div_mul_le_self (2 * r_A) R)
  have hc1_lo : rad_s ≤ c1 := by dsimp only [c1]; omega
  have hc1_hi : c1 + rad_s ≤ 2 * r_B := by dsimp only [c1]; omega
  have hc2_lo : rad_s ≤ c2 := by dsimp only [c2]; omega
  have hc2_hi : c2 + rad_s ≤ 2 * r_B := by dsimp only [c2]; omega
  have hc3_lo : rad_s ≤ c3 := by dsimp only [c3]; omega
  have hc3_hi : c3 + rad_s ≤ 2 * r_B := by dsimp only [c3]; omega
  have hw1a : c1 + rad_s < w * R := by omega
  have hw1b : 2 * r_B - c1 + rad_s < w * R := by dsimp only [c1, r_A, r_B, rad_s]; omega
  have hw2a : c2 + rad_s < w * R := by omega
  have hw2b : 2 * r_B - c2 + rad_s < w * R := by dsimp only [c2, r_A, r_B, rad_s]; omega
  have hw3a : c3 + rad_s < w * R := by omega
  have hw3b : 2 * r_B - c3 + rad_s < w * R := by dsimp only [c3, r_A, r_B, rad_s]; omega
  have : NeZero (w * R) := neZero_mul_of_ge hw1 hR3
  let c_tor : TorusBox w w w R :=
    (((c1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
     ((c2 : ZMod (w * R)) - (r_B : ZMod (w * R))),
     ((c3 : ZMod (w * R)) - (r_B : ZMod (w * R))))
  obtain ⟨hInt_eq, hBd_eq⟩ := ref_ball_image_eq_torus_cube_pc (w := w) (R := R) (r_B := r_B)
    (rad := rad_s) hfit_s c1 c2 c3 hc1_lo hc1_hi hc2_lo hc2_hi hc3_lo hc3_hi
    hw1a hw1b hw2a hw2b hw3a hw3b
  have hSs0_eq : S_s0 a = Finset.univ.filter (fun x : TorusBox w w w R =>
      min (x.1 - c_tor.1).val (c_tor.1 - x.1).val ≤ rad_s ∧
      min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val ≤ rad_s ∧
      min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val ≤ rad_s ∧
      ¬(min (x.1 - c_tor.1).val (c_tor.1 - x.1).val < rad_s ∧
        min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val < rad_s ∧
        min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val < rad_s)) := hBd_eq
  -- Every `x ∈ D_a0 = A_pat0 a` lies within `dist < R < rad_s` of `c_tor`
  have hD_ball_R : ∀ x ∈ D_a0,
      min (x.1 - c_tor.1).val (c_tor.1 - x.1).val < R ∧
      min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val < R ∧
      min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val < R := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    have huf := (Finset.mem_filter.mp hu).2
    have hcd : distNat_pc u.1.1 r_B ≤ r_A ∧ distNat_pc u.2.1.1 r_B ≤ r_A ∧ distNat_pc u.2.2.1 r_B ≤ r_A := by
      have hc := huf.1; dsimp only [centerDist] at hc
      exact ⟨by unfold distNat_pc; dsimp only [distNat] at hc; omega,
             by unfold distNat_pc; dsimp only [distNat] at hc; omega,
             by unfold distNat_pc; dsimp only [distNat] at hc; omega⟩
    have hu1_ge : r_B - r_A ≤ u.1.1 := by unfold distNat_pc at hcd; split_ifs at hcd <;> omega
    have hu2_ge : r_B - r_A ≤ u.2.1.1 := by unfold distNat_pc at hcd; split_ifs at hcd <;> omega
    have hu3_ge : r_B - r_A ≤ u.2.2.1 := by unfold distNat_pc at hcd; split_ifs at hcd <;> omega
    have hd1 : distNat_pc u.1.1 c1 < R := by
      have := natDist_div_lt_pc (base := r_B - r_A) hRpos huf.2.1
      rwa [Nat.add_sub_cancel' hu1_ge] at this
    have hd2 : distNat_pc u.2.1.1 c2 < R := by
      have := natDist_div_lt_pc (base := r_B - r_A) hRpos huf.2.2.1
      rwa [Nat.add_sub_cancel' hu2_ge] at this
    have hd3 : distNat_pc u.2.2.1 c3 < R := by
      have := natDist_div_lt_pc (base := r_B - r_A) hRpos huf.2.2.2
      rwa [Nat.add_sub_cancel' hu3_ge] at this
    have hz1 := (zmod_ref_ball_1d_pc (N := w * R) (r_B := r_B) (rad := R) (c := c1)
      (by omega) (by omega) (by omega) (by omega) (by omega) u.1).1.mp hd1
    have hz2 := (zmod_ref_ball_1d_pc (N := w * R) (r_B := r_B) (rad := R) (c := c2)
      (by omega) (by omega) (by omega) (by omega) (by omega) u.2.1).1.mp hd2
    have hz3 := (zmod_ref_ball_1d_pc (N := w * R) (r_B := r_B) (rad := R) (c := c3)
      (by omega) (by omega) (by omega) (by omega) (by omega) u.2.2).1.mp hd3
    exact ⟨hz1, hz2, hz3⟩
  have hD_sub : D_a0 ⊆ Finset.univ.filter (fun x : TorusBox w w w R =>
      min (x.1 - c_tor.1).val (c_tor.1 - x.1).val < rad_s ∧
      min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val < rad_s ∧
      min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val < rad_s) := by
    intro x hx
    have hRlt := hD_ball_R x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩ <;> dsimp only [rad_s] <;> omega
  -- `D_a0` is nonempty (contains `emb0 (c1, c2, c3)`)
  have hD_ne : D_a0.Nonempty := by
    let u0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) :=
      (⟨c1, by omega⟩, ⟨c2, by omega⟩, ⟨c3, by omega⟩)
    refine ⟨emb0 u0, Finset.mem_image.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, rfl⟩⟩
    · dsimp only [centerDist, distNat, u0, c1, c2, c3]
      split_ifs <;> omega
    · dsimp only [u0, c1]; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hRpos]
    · dsimp only [u0, c2]; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hRpos]
    · dsimp only [u0, c3]; rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hRpos]
  -- `C_a0 = prefixSubset A_pat0 a.1` is disjoint from `D_a0 = A_pat0 a`
  have hC_disj_D : Disjoint C_a0 D_a0 := by
    rw [Finset.disjoint_left]
    intro x hxC hxD
    rcases Finset.mem_biUnion.mp hxC with ⟨a', ha', hxa'⟩
    have ha'_lt : a'.1 < a.1 := (Finset.mem_filter.mp ha').2
    rcases Finset.mem_image.mp hxa' with ⟨u', hu', hxu'⟩
    rcases Finset.mem_image.mp hxD with ⟨u, hu, hxu⟩
    have hu_eq : u' = u := emb0_inj_pc hfit_B u' u (hxu'.trans hxu.symm)
    subst hu_eq
    have hf1 := (Finset.mem_filter.mp hu').2
    have hf2 := (Finset.mem_filter.mp hu).2
    have hq1 : ((finProdFinEquiv (m := s_A) (n := s_A)).symm
          ((finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a').1).1 = p1.1 :=
      Fin.ext (hf1.2.1.symm.trans hf2.2.1)
    have hq2 : ((finProdFinEquiv (m := s_A) (n := s_A)).symm
          ((finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a').1).2 = p1.2 :=
      Fin.ext (hf1.2.2.1.symm.trans hf2.2.2.1)
    have hq3 : ((finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a').2 = p12.2 :=
      Fin.ext (hf1.2.2.2.symm.trans hf2.2.2.2)
    have hp1_eq : (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a' = p12 := by
      apply Prod.ext
      · exact (finProdFinEquiv (m := s_A) (n := s_A)).symm.injective (Prod.ext hq1 hq2)
      · exact hq3
    have ha_eq : a' = a := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm.injective hp1_eq
    omega
  -- Construct `M_free_s` and invoke Theorem 1 + Theorem 2b
  obtain ⟨⟨M_free_s, hJ_free, hh_free⟩, _, _⟩ :=
    free_cube_ising_model_exists_and_unique_proof rad_s (seq.β k) (seq.h k) (seq.β_pos k).le
  obtain ⟨_, _, hNe_iff, hBall_iff, eBd, _, _, hPin_tr⟩ :=
    torus_box_free_cube_arbitrary_patch_condExpect_transfer_proof
      w w w R hw1 hw1 hw1 hR3 (seq.β k) (seq.h k) (seq.β_pos k).le
      rad_s hrad_ge hfit_s hfit_s hfit_s c_tor M_free_s hJ_free hh_free D_a0 hD_sub
  let Vs := Fin (2 * rad_s + 1) × Fin (2 * rad_s + 1) × Fin (2 * rad_s + 1)
  let emb_s : Vs → TorusBox w w w R := fun u =>
    (c_tor.1 + (u.1.1 : ZMod (w * R)) - (rad_s : ZMod (w * R)),
     c_tor.2.1 + (u.2.1.1 : ZMod (w * R)) - (rad_s : ZMod (w * R)),
     c_tor.2.2 + (u.2.2.1 : ZMod (w * R)) - (rad_s : ZMod (w * R)))
  let D_free : Finset Vs := Finset.univ.filter (fun u => emb_s u ∈ D_a0)
  let C_free : Finset Vs := Finset.univ.filter (fun u => emb_s u ∈ C_a0)
  let τ_free : SpinConfig C_free := fun u => τ_a0 ⟨emb_s u.1, (Finset.mem_filter.mp u.2).2⟩
  let τD_free : SpinConfig D_free := fun u => τD0 ⟨emb_s u.1, (Finset.mem_filter.mp u.2).2⟩
  have hD_free_ne : D_free.Nonempty := hNe_iff.mp hD_ne
  have hD_free_QR : ∀ u ∈ D_free,
      distNat u.1.1 rad_s ≤ R ∧ distNat u.2.1.1 rad_s ≤ R ∧ distNat u.2.2.1 rad_s ≤ R :=
    (hBall_iff R).mp fun x hx =>
      ⟨(hD_ball_R x hx).1.le, (hD_ball_R x hx).2.1.le, (hD_ball_R x hx).2.2.le⟩
  have hCD_free : Disjoint C_free D_free := by
    rw [Finset.disjoint_left]
    intro u huC huD
    exact Finset.disjoint_left.mp hC_disj_D (Finset.mem_filter.mp huC).2 (Finset.mem_filter.mp huD).2
  obtain ⟨_, ⟨m_s, hms_pos, hms_bd⟩⟩ :=
    hHuang_free k hk M_free_s hJ_free hh_free D_free C_free hD_free_ne hD_free_QR hCD_free τ_free τD_free
  refine ⟨m_s, hms_pos, fun b_cfg => ?_⟩
  let b_cfg' : SpinConfig (Finset.univ.filter (fun x : TorusBox w w w R =>
      min (x.1 - c_tor.1).val (c_tor.1 - x.1).val ≤ rad_s ∧
      min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val ≤ rad_s ∧
      min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val ≤ rad_s ∧
      ¬(min (x.1 - c_tor.1).val (c_tor.1 - x.1).val < rad_s ∧
        min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val < rad_s ∧
        min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val < rad_s))) :=
    fun v => b_cfg ⟨v.1, hSs0_eq.symm ▸ v.2⟩
  have hcond_eq : M0_a.condExpect (S_s0 a) b_cfg
        (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) =
      M0_a.condExpect _ b_cfg'
        (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) := by
    unfold FiniteIsingModel.condExpect
    have hpin : pinConfigs (S_s0 a) b_cfg = pinConfigs _ b_cfg' := by
      ext σ
      simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h v; exact h ⟨v.1, hSs0_eq.symm ▸ v.2⟩
      · intro h v; exact h ⟨v.1, hSs0_eq ▸ v.2⟩
    rw [hpin]
  rw [hcond_eq, (hPin_tr C_a0 τ_a0 τD0 b_cfg').2]
  exact hms_bd (fun u => b_cfg' (eBd.symm u))

/-- Concentric-cube theorem (conditional Section 4.2 concentric-cube discharge): Discharges BOTH halves of
`h_local_concentric_dlr` (byte-for-byte identical to the input of `Wave8Lemma42ConcentricCubes`
and `Wave9SingleCutCylinderBoundary`) — unpinned `(L_pat0 b, S_L0 b)` at `rad_L = (w * R + 39) / 40`
(handling clipped and empty face patches) AND pinned `(A_pat0 a, S_s0 a)` at `rad_s = 4 * R` —
directly from the free-cube bulk match on arbitrary `U ⊆ V_L` inside `Q_R(0)` and the
`Q_{4R}(0)` Huang Cor. 14.10 `(I3)` premise. -/
theorem sec4_concentric_cubes_local_dlr_from_free_cube_and_huang_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq)
    (c_lo c_hi : ℝ) (k_H : ℕ) (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (k_loc w_loc : ℕ) (hk_H : k_H ≤ k_loc)
    -- (i) Free-cube bulk match at radius `rad_L = (w * R + 39) / 40`, `d = w / 40`, for arbitrary
    -- (possibly clipped or empty) `U ⊆ V_L` with `distNat v.i rad_L < R` (hence `U ⊆ Q_R(0) ∩ FreeInt`).
    (h_large_free_cube_match :
      ∀ (k w : ℕ), k_loc ≤ k → max w_loc 100 ≤ w →
        let R := seq.R k
        let rad_L : ℕ := (w * R + 39) / 40
        let d : ℝ := (w : ℝ) / 40
        let VL := Fin (2 * rad_L + 1) × Fin (2 * rad_L + 1) × Fin (2 * rad_L + 1)
        let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
        let FreeBd_L : Finset VL := Finset.univ.filter (fun u =>
          u.1.1 = 0 ∨ u.1.1 = 2 * rad_L ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad_L ∨
          u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad_L)
        ∀ (M_free_L : FiniteIsingModel VL),
          (∀ u v : VL, M_free_L.J u v =
            if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
            then seq.β k else 0) →
          (∀ u : VL, M_free_L.h u = seq.h k) →
          ∀ (U : Finset VL),
            (∀ v ∈ U, distNat v.1.1 rad_L < R ∧ distNat v.2.1.1 rad_L < R ∧
              distNat v.2.2.1 rad_L < R) →
            ∃ (g_L : E.Geom k d) (A_L : Bool → Set (E.Ω k))
              (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
              (D_L : BIdx → Set (E.Ω k)),
              (∀ u : Bool, A_L u ∈ E.EventB k d g_L ∧ 0 < (E.prob k (A_L u)).toReal) ∧
              (∀ idx : BIdx,
                @MeasurableSet (E.Ω k)
                  (MeasurableSpace.generateFrom (E.FinCylU k d g_L)) (D_L idx) ∧
                0 < (E.prob k (D_L idx)).toReal) ∧
              (∀ (u : Bool) (b_ref : SpinConfig FreeBd_L),
                ∃ idx : BIdx,
                  M_free_L.condExpect FreeBd_L b_ref
                    (fun σ => if ∀ v : U, σ v.1 = u then (1 : ℝ) else 0) =
                  (E.prob k (A_L u ∩ D_L idx)).toReal / (E.prob k (D_L idx)).toReal))
    -- (ii) `Q_{4R}(0)` Huang Cor. 14.10 `(I3)` premise.
    (hI3_huang :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
          Finset.Icc (x.2.2 - r) (x.2.2 + r)
      let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        (cubePts x r).filter (fun y =>
          |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
      let freeCubeModel : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ),
          FiniteIsingModel ↥(cubePts x r) := fun k _ _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
              (congrArg₂ (fun a b : ℤ => a + b)
                (congrArg₂ (fun a b : ℤ => a + b)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
      ∀ k : ℕ, k_H ≤ k →
        let M4 := freeCubeModel k (0, 0, 0) (4 * seq.R k)
        let S : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k)) :=
          (Finset.univ : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))).filter
            (fun u => u.1 ∈ cubeFaces (0, 0, 0) (4 * seq.R k))
        ∀ (D C : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))),
          D.Nonempty → (∀ u ∈ D, u.1 ∈ cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
          ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
            let indD : SpinConfig ↥(cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
              fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
            let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
            c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧
            M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD) :
    1 ≤ c_hi / c_lo ∧
    ∀ (k w : ℕ), k_loc ≤ k → ∀ (hw : max w_loc 100 ≤ w),
      let R := seq.R k
      let hw1 : 1 ≤ w :=
        Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w_loc 100) hw))
      letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
      let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
        (seq.β k) (seq.h k) (seq.β_pos k).le
      let r_A : ℕ := (7 * w * R) / 20
      let r_L : ℕ := (8 * w * R) / 20
      let r_B : ℕ := (9 * w * R) / 20
      let rad_L : ℕ := (w * R + 39) / 40
      let rad_s : ℕ := 4 * R
      let s_A : ℕ := (2 * r_A) / R + 1
      let s_L : ℕ := (2 * r_L) / R + 1
      let p : ℕ := s_A * s_A * s_A
      let q : ℕ := 6 * (s_L * s_L)
      let d : ℝ := (w : ℝ) / 40
      let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
      let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
        fun u =>
          (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
           ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
           ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
      let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
        max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
      let A0 := (Finset.univ.filter (fun u => centerDist u ≤ r_A)).image emb0
      let A_pat0 : Fin p → Finset (TorusBox w w w R) := fun a =>
        let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
        let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
        (Finset.univ.filter (fun u =>
          centerDist u ≤ r_A ∧
          (u.1.1 - (r_B - r_A)) / R = p1.1.1 ∧
          (u.2.1.1 - (r_B - r_A)) / R = p1.2.1 ∧
          (u.2.2.1 - (r_B - r_A)) / R = p12.2.1)).image emb0
      let L_pat0 : Fin q → Finset (TorusBox w w w R) := fun b =>
        let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
        let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
        let faceP : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → Prop := fun u =>
          if fb.1.1 = 0 then u.1.1 = r_B - r_L ∧ distNat u.2.1.1 r_B ≤ r_L ∧ distNat u.2.2.1 r_B ≤ r_L
          else if fb.1.1 = 1 then u.1.1 = r_B + r_L ∧ distNat u.2.1.1 r_B ≤ r_L ∧ distNat u.2.2.1 r_B ≤ r_L
          else if fb.1.1 = 2 then distNat u.1.1 r_B < r_L ∧ u.2.1.1 = r_B - r_L ∧ distNat u.2.2.1 r_B ≤ r_L
          else if fb.1.1 = 3 then distNat u.1.1 r_B < r_L ∧ u.2.1.1 = r_B + r_L ∧ distNat u.2.2.1 r_B ≤ r_L
          else if fb.1.1 = 4 then distNat u.1.1 r_B < r_L ∧ distNat u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B - r_L
          else distNat u.1.1 r_B < r_L ∧ distNat u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B + r_L
        let t1 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
          if fb.1.1 < 2 then u.2.1.1 else u.1.1
        let t2 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
          if fb.1.1 < 4 then u.2.2.1 else u.2.1.1
        (Finset.univ.filter (fun u =>
          faceP u ∧
          (t1 u - (r_B - r_L)) / R = ij.1.1 ∧
          (t2 u - (r_B - r_L)) / R = ij.2.1)).image emb0
      let S_L0 : Fin q → Finset (TorusBox w w w R) := fun b =>
        let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
        let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
        let c1 : ℕ := r_B - r_L + ij.1.1 * R
        let c2 : ℕ := r_B - r_L + ij.2.1 * R
        let cb : ℕ × ℕ × ℕ :=
          if fb.1.1 = 0 then (r_B - r_L, c1, c2)
          else if fb.1.1 = 1 then (r_B + r_L, c1, c2)
          else if fb.1.1 = 2 then (c1, r_B - r_L, c2)
          else if fb.1.1 = 3 then (c1, r_B + r_L, c2)
          else if fb.1.1 = 4 then (c1, c2, r_B - r_L)
          else (c1, c2, r_B + r_L)
        (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
          max (distNat u.1.1 cb.1) (max (distNat u.2.1.1 cb.2.1) (distNat u.2.2.1 cb.2.2)) = rad_L)).image emb0
      let S_s0 : Fin p → Finset (TorusBox w w w R) := fun a =>
        let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
        let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
        let c1 : ℕ := r_B - r_A + p1.1.1 * R
        let c2 : ℕ := r_B - r_A + p1.2.1 * R
        let c3 : ℕ := r_B - r_A + p12.2.1 * R
        (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
          max (distNat u.1.1 c1) (max (distNat u.2.1.1 c2) (distNat u.2.2.1 c3)) = rad_s)).image emb0
      (∀ b : Fin q,
        ∃ (g_L : E.Geom k d) (A_L : Bool → Set (E.Ω k))
          (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
          (D_L : BIdx → Set (E.Ω k)),
          (∀ u : Bool, A_L u ∈ E.EventB k d g_L ∧ 0 < (E.prob k (A_L u)).toReal) ∧
          (∀ idx : BIdx,
            @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d g_L)) (D_L idx) ∧
            0 < (E.prob k (D_L idx)).toReal) ∧
          (∀ (u : Bool) (b_cfg : SpinConfig (S_L0 b)),
            ∃ idx : BIdx,
              M0.condExpect (S_L0 b) b_cfg
                (fun σ => if ∀ v : L_pat0 b, σ v.1 = u then (1 : ℝ) else 0) =
              (E.prob k (A_L u ∩ D_L idx)).toReal / (E.prob k (D_L idx)).toReal)) ∧
      (∀ (hA0_u : Finset.univ.biUnion A_pat0 = A0) (i0 : SpinConfig A0) (a : Fin p),
        let C_a0 := prefixSubset A_pat0 a.1
        let τ_a0 := restrictToPrefix A_pat0 hA0_u i0 a.1
        let M0_a := pinnedPrefixModel M0 C_a0 τ_a0
        let D_a0 := A_pat0 a
        let τD0 := restrictToPatch A_pat0 hA0_u i0 a
        ∃ m_s : ℝ, 0 < m_s ∧
          ∀ b_cfg : SpinConfig (S_s0 a),
            m_s ≤ M0_a.condExpect (S_s0 a) b_cfg
              (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ∧
            M0_a.condExpect (S_s0 a) b_cfg
              (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ≤
              (c_hi / c_lo) * m_s) := by
  obtain ⟨hMbd_ge, hSmall⟩ :=
    sec4_concentric_cubes_pinned_small_cube_ratio_from_huang_proof
      c_lo c_hi k_H hc_lo hc_hi hI3_huang
  refine ⟨hMbd_ge, ?_⟩
  intro k w hk hw R hw1 M0 r_A r_L r_B rad_L rad_s s_A s_L p q d distNat emb0 centerDist
    A0 A_pat0 L_pat0 S_L0 S_s0
  have hw100 : 100 ≤ w := le_trans (le_max_right w_loc 100) hw
  refine ⟨?_, hSmall k w (le_trans hk_H hk) hw100⟩
  intro b
  have hR3 : 3 ≤ R := seq.R_ge_three k
  have hRpos : 0 < R := by omega
  have h100R : 100 * R ≤ w * R := Nat.mul_le_mul_right R hw100
  have hwR : 300 ≤ w * R := by omega
  have h8 : 8 * w * R = 8 * (w * R) := by ring
  have h9 : 9 * w * R = 9 * (w * R) := by ring
  have hrad_L_ge : 1 ≤ rad_L := by dsimp only [rad_L]; omega
  have hR_lt_radL : R < rad_L := by dsimp only [rad_L]; omega
  have hfit_L : 2 * rad_L < w * R := by dsimp only [rad_L]; omega
  have hrLB : r_L + rad_L < r_B := by dsimp only [r_L, r_B, rad_L]; omega
  have : NeZero (w * R) := neZero_mul_of_ge hw1 hR3
  let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
  let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
  let c1 : ℕ := r_B - r_L + ij.1.1 * R
  let c2 : ℕ := r_B - r_L + ij.2.1 * R
  let cb : ℕ × ℕ × ℕ :=
    if fb.1.1 = 0 then (r_B - r_L, c1, c2)
    else if fb.1.1 = 1 then (r_B + r_L, c1, c2)
    else if fb.1.1 = 2 then (c1, r_B - r_L, c2)
    else if fb.1.1 = 3 then (c1, r_B + r_L, c2)
    else if fb.1.1 = 4 then (c1, c2, r_B - r_L)
    else (c1, c2, r_B + r_L)
  have hij1 : ij.1.1 * R ≤ 2 * r_L := by
    have hlt : ij.1.1 < (2 * r_L) / R + 1 := ij.1.2
    exact le_trans (Nat.mul_le_mul_right R (Nat.lt_succ_iff.mp hlt)) (Nat.div_mul_le_self (2 * r_L) R)
  have hij2 : ij.2.1 * R ≤ 2 * r_L := by
    have hlt : ij.2.1 < (2 * r_L) / R + 1 := ij.2.2
    exact le_trans (Nat.mul_le_mul_right R (Nat.lt_succ_iff.mp hlt)) (Nat.div_mul_le_self (2 * r_L) R)
  have hcb_bounds :
      (r_B - r_L ≤ cb.1 ∧ cb.1 ≤ r_B + r_L) ∧
      (r_B - r_L ≤ cb.2.1 ∧ cb.2.1 ≤ r_B + r_L) ∧
      (r_B - r_L ≤ cb.2.2 ∧ cb.2.2 ≤ r_B + r_L) := by
    dsimp only [cb, c1, c2]
    rcases fb.1 with ⟨fn, hfn⟩
    interval_cases fn <;> norm_num <;> omega
  have hcb1_lo : rad_L ≤ cb.1 := by omega
  have hcb1_hi : cb.1 + rad_L ≤ 2 * r_B := by omega
  have hcb2_lo : rad_L ≤ cb.2.1 := by omega
  have hcb2_hi : cb.2.1 + rad_L ≤ 2 * r_B := by omega
  have hcb3_lo : rad_L ≤ cb.2.2 := by omega
  have hcb3_hi : cb.2.2 + rad_L ≤ 2 * r_B := by omega
  have hw1a : cb.1 + rad_L < w * R := by dsimp only [r_L, r_B, rad_L] at *; omega
  have hw1b : 2 * r_B - cb.1 + rad_L < w * R := by dsimp only [r_L, r_B, rad_L] at *; omega
  have hw2a : cb.2.1 + rad_L < w * R := by dsimp only [r_L, r_B, rad_L] at *; omega
  have hw2b : 2 * r_B - cb.2.1 + rad_L < w * R := by dsimp only [r_L, r_B, rad_L] at *; omega
  have hw3a : cb.2.2 + rad_L < w * R := by dsimp only [r_L, r_B, rad_L] at *; omega
  have hw3b : 2 * r_B - cb.2.2 + rad_L < w * R := by dsimp only [r_L, r_B, rad_L] at *; omega
  let c_tor : TorusBox w w w R :=
    (((cb.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
     ((cb.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
     ((cb.2.2 : ZMod (w * R)) - (r_B : ZMod (w * R))))
  obtain ⟨_, hBd_eq⟩ := ref_ball_image_eq_torus_cube_pc (w := w) (R := R) (r_B := r_B)
    (rad := rad_L) hfit_L cb.1 cb.2.1 cb.2.2 hcb1_lo hcb1_hi hcb2_lo hcb2_hi hcb3_lo hcb3_hi
    hw1a hw1b hw2a hw2b hw3a hw3b
  have hSL0_eq : S_L0 b = Finset.univ.filter (fun x : TorusBox w w w R =>
      min (x.1 - c_tor.1).val (c_tor.1 - x.1).val ≤ rad_L ∧
      min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val ≤ rad_L ∧
      min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val ≤ rad_L ∧
      ¬(min (x.1 - c_tor.1).val (c_tor.1 - x.1).val < rad_L ∧
        min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val < rad_L ∧
        min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val < rad_L)) := hBd_eq
  -- Every `x ∈ L_pat0 b` has torus distance `< R` (hence `≤ R - 1 < rad_L`) from `c_tor`
  have hL_ball_R : ∀ x ∈ L_pat0 b,
      min (x.1 - c_tor.1).val (c_tor.1 - x.1).val < R ∧
      min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val < R ∧
      min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val < R := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    have huf := (Finset.mem_filter.mp hu).2
    have hnat_lt : distNat_pc u.1.1 cb.1 < R ∧ distNat_pc u.2.1.1 cb.2.1 < R ∧
        distNat_pc u.2.2.1 cb.2.2 < R := by
      have hdiv1 := huf.2.1
      have hdiv2 := huf.2.2
      have hfp := huf.1
      have hfb_lt : ((finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b).1.1 < 6 :=
        ((finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b).1.2
      generalize hfn_eq : ((finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b).1.1 = fn at hfb_lt
      interval_cases fn
      · simp only [hfn_eq, ↓reduceIte, show (0 : ℕ) < 2 by omega, show (0 : ℕ) < 4 by omega] at hfp hdiv1 hdiv2
        have h1 : u.1.1 = r_B - r_L := hfp.1
        have hu2_ge : r_B - r_L ≤ u.2.1.1 := by dsimp only [distNat] at hfp; split_ifs at hfp <;> omega
        have hu3_ge : r_B - r_L ≤ u.2.2.1 := by dsimp only [distNat] at hfp; split_ifs at hfp <;> omega
        have hd2 := natDist_div_lt_pc (base := r_B - r_L) hRpos hdiv1
        rw [Nat.add_sub_cancel' hu2_ge] at hd2
        have hd3 := natDist_div_lt_pc (base := r_B - r_L) hRpos hdiv2
        rw [Nat.add_sub_cancel' hu3_ge] at hd3
        dsimp only [cb, c1, c2, fb, ij]; simp only [hfn_eq, ↓reduceIte]
        exact ⟨by unfold distNat_pc; rw [h1]; simp; omega, hd2, hd3⟩
      · simp only [hfn_eq, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show (1 : ℕ) < 2 by omega,
          show (1 : ℕ) < 4 by omega] at hfp hdiv1 hdiv2
        have h1 : u.1.1 = r_B + r_L := hfp.1
        have hu2_ge : r_B - r_L ≤ u.2.1.1 := by dsimp only [distNat] at hfp; split_ifs at hfp <;> omega
        have hu3_ge : r_B - r_L ≤ u.2.2.1 := by dsimp only [distNat] at hfp; split_ifs at hfp <;> omega
        have hd2 := natDist_div_lt_pc (base := r_B - r_L) hRpos hdiv1
        rw [Nat.add_sub_cancel' hu2_ge] at hd2
        have hd3 := natDist_div_lt_pc (base := r_B - r_L) hRpos hdiv2
        rw [Nat.add_sub_cancel' hu3_ge] at hd3
        dsimp only [cb, c1, c2, fb, ij]; simp only [hfn_eq, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        exact ⟨by unfold distNat_pc; rw [h1]; simp; omega, hd2, hd3⟩
      · simp only [hfn_eq, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
          show ¬((2 : ℕ) < 2) by omega, show (2 : ℕ) < 4 by omega] at hfp hdiv1 hdiv2
        have hu1_ge : r_B - r_L ≤ u.1.1 := by dsimp only [distNat] at hfp; split_ifs at hfp <;> omega
        have h2 : u.2.1.1 = r_B - r_L := hfp.2.1
        have hu3_ge : r_B - r_L ≤ u.2.2.1 := by dsimp only [distNat] at hfp; split_ifs at hfp <;> omega
        have hd1 := natDist_div_lt_pc (base := r_B - r_L) hRpos hdiv1
        rw [Nat.add_sub_cancel' hu1_ge] at hd1
        have hd3 := natDist_div_lt_pc (base := r_B - r_L) hRpos hdiv2
        rw [Nat.add_sub_cancel' hu3_ge] at hd3
        dsimp only [cb, c1, c2, fb, ij]; simp only [hfn_eq, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
        exact ⟨hd1, by unfold distNat_pc; rw [h2]; simp; omega, hd3⟩
      · simp only [hfn_eq, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
          ↓reduceIte, show ¬((3 : ℕ) < 2) by omega, show (3 : ℕ) < 4 by omega] at hfp hdiv1 hdiv2
        have hu1_ge : r_B - r_L ≤ u.1.1 := by dsimp only [distNat] at hfp; split_ifs at hfp <;> omega
        have h2 : u.2.1.1 = r_B + r_L := hfp.2.1
        have hu3_ge : r_B - r_L ≤ u.2.2.1 := by dsimp only [distNat] at hfp; split_ifs at hfp <;> omega
        have hd1 := natDist_div_lt_pc (base := r_B - r_L) hRpos hdiv1
        rw [Nat.add_sub_cancel' hu1_ge] at hd1
        have hd3 := natDist_div_lt_pc (base := r_B - r_L) hRpos hdiv2
        rw [Nat.add_sub_cancel' hu3_ge] at hd3
        dsimp only [cb, c1, c2, fb, ij]
        simp only [hfn_eq, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
        exact ⟨hd1, by unfold distNat_pc; rw [h2]; simp; omega, hd3⟩
      · simp only [hfn_eq, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
          show (4 : ℕ) ≠ 3 by omega, ↓reduceIte, show ¬((4 : ℕ) < 2) by omega,
          show ¬((4 : ℕ) < 4) by omega] at hfp hdiv1 hdiv2
        have hu1_ge : r_B - r_L ≤ u.1.1 := by dsimp only [distNat] at hfp; split_ifs at hfp <;> omega
        have hu2_ge : r_B - r_L ≤ u.2.1.1 := by dsimp only [distNat] at hfp; split_ifs at hfp <;> omega
        have h3 : u.2.2.1 = r_B - r_L := hfp.2.2
        have hd1 := natDist_div_lt_pc (base := r_B - r_L) hRpos hdiv1
        rw [Nat.add_sub_cancel' hu1_ge] at hd1
        have hd2 := natDist_div_lt_pc (base := r_B - r_L) hRpos hdiv2
        rw [Nat.add_sub_cancel' hu2_ge] at hd2
        dsimp only [cb, c1, c2, fb, ij]
        simp only [hfn_eq, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega, show (4 : ℕ) ≠ 2 by omega,
          show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
        exact ⟨hd1, hd2, by unfold distNat_pc; rw [h3]; simp; omega⟩
      · simp only [hfn_eq, show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega, show (5 : ℕ) ≠ 2 by omega,
          show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte,
          show ¬((5 : ℕ) < 2) by omega, show ¬((5 : ℕ) < 4) by omega] at hfp hdiv1 hdiv2
        have hu1_ge : r_B - r_L ≤ u.1.1 := by dsimp only [distNat] at hfp; split_ifs at hfp <;> omega
        have hu2_ge : r_B - r_L ≤ u.2.1.1 := by dsimp only [distNat] at hfp; split_ifs at hfp <;> omega
        have h3 : u.2.2.1 = r_B + r_L := hfp.2.2
        have hd1 := natDist_div_lt_pc (base := r_B - r_L) hRpos hdiv1
        rw [Nat.add_sub_cancel' hu1_ge] at hd1
        have hd2 := natDist_div_lt_pc (base := r_B - r_L) hRpos hdiv2
        rw [Nat.add_sub_cancel' hu2_ge] at hd2
        dsimp only [cb, c1, c2, fb, ij]
        simp only [hfn_eq, show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega, show (5 : ℕ) ≠ 2 by omega,
          show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte]
        exact ⟨hd1, hd2, by unfold distNat_pc; rw [h3]; simp; omega⟩
    have hz1 := (zmod_ref_ball_1d_pc (N := w * R) (r_B := r_B) (rad := R) (c := cb.1)
      (by omega) (by omega) (by omega) (by omega) (by omega) u.1).1.mp hnat_lt.1
    have hz2 := (zmod_ref_ball_1d_pc (N := w * R) (r_B := r_B) (rad := R) (c := cb.2.1)
      (by omega) (by omega) (by omega) (by omega) (by omega) u.2.1).1.mp hnat_lt.2.1
    have hz3 := (zmod_ref_ball_1d_pc (N := w * R) (r_B := r_B) (rad := R) (c := cb.2.2)
      (by omega) (by omega) (by omega) (by omega) (by omega) u.2.2).1.mp hnat_lt.2.2
    exact ⟨hz1, hz2, hz3⟩
  have hL_sub : L_pat0 b ⊆ Finset.univ.filter (fun x : TorusBox w w w R =>
      min (x.1 - c_tor.1).val (c_tor.1 - x.1).val < rad_L ∧
      min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val < rad_L ∧
      min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val < rad_L) := by
    intro x hx
    have hRlt := hL_ball_R x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩ <;> omega
  -- Construct `M_free_L` and invoke Theorem 1 + `h_large_free_cube_match`
  obtain ⟨⟨M_free_L, hJ_free_L, hh_free_L⟩, _, _⟩ :=
    free_cube_ising_model_exists_and_unique_proof rad_L (seq.β k) (seq.h k) (seq.β_pos k).le
  obtain ⟨_, _, _, hBall_iff, eBd_L, _, hUnpin_tr, _⟩ :=
    torus_box_free_cube_arbitrary_patch_condExpect_transfer_proof
      w w w R hw1 hw1 hw1 hR3 (seq.β k) (seq.h k) (seq.β_pos k).le
      rad_L hrad_L_ge hfit_L hfit_L hfit_L c_tor M_free_L hJ_free_L hh_free_L (L_pat0 b) hL_sub
  let VL := Fin (2 * rad_L + 1) × Fin (2 * rad_L + 1) × Fin (2 * rad_L + 1)
  let emb_L : VL → TorusBox w w w R := fun u =>
    (c_tor.1 + (u.1.1 : ZMod (w * R)) - (rad_L : ZMod (w * R)),
     c_tor.2.1 + (u.2.1.1 : ZMod (w * R)) - (rad_L : ZMod (w * R)),
     c_tor.2.2 + (u.2.2.1 : ZMod (w * R)) - (rad_L : ZMod (w * R)))
  let U_b : Finset VL := Finset.univ.filter (fun u => emb_L u ∈ L_pat0 b)
  have hUb_lt : ∀ v ∈ U_b, distNat v.1.1 rad_L < R ∧ distNat v.2.1.1 rad_L < R ∧
      distNat v.2.2.1 rad_L < R := by
    have hle := (hBall_iff (R - 1)).mp fun x hx =>
      ⟨Nat.le_sub_one_of_lt (hL_ball_R x hx).1,
       Nat.le_sub_one_of_lt (hL_ball_R x hx).2.1,
       Nat.le_sub_one_of_lt (hL_ball_R x hx).2.2⟩
    intro v hv
    have hv' := hle v hv
    exact ⟨Nat.lt_of_le_pred hRpos hv'.1, Nat.lt_of_le_pred hRpos hv'.2.1,
           Nat.lt_of_le_pred hRpos hv'.2.2⟩
  obtain ⟨g_L, A_L, BIdx, hFin, hNE, D_L, hAL, hDL, hmatch⟩ :=
    h_large_free_cube_match k w hk hw M_free_L hJ_free_L hh_free_L U_b hUb_lt
  refine ⟨g_L, A_L, BIdx, hFin, hNE, D_L, hAL, hDL, fun u b_cfg => ?_⟩
  let b_cfg' : SpinConfig (Finset.univ.filter (fun x : TorusBox w w w R =>
      min (x.1 - c_tor.1).val (c_tor.1 - x.1).val ≤ rad_L ∧
      min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val ≤ rad_L ∧
      min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val ≤ rad_L ∧
      ¬(min (x.1 - c_tor.1).val (c_tor.1 - x.1).val < rad_L ∧
        min (x.2.1 - c_tor.2.1).val (c_tor.2.1 - x.2.1).val < rad_L ∧
        min (x.2.2 - c_tor.2.2).val (c_tor.2.2 - x.2.2).val < rad_L))) :=
    fun v => b_cfg ⟨v.1, hSL0_eq.symm ▸ v.2⟩
  have hcond_eq : M0.condExpect (S_L0 b) b_cfg
        (fun σ => if ∀ v : L_pat0 b, σ v.1 = u then (1 : ℝ) else 0) =
      M0.condExpect _ b_cfg'
        (fun σ => if ∀ v : L_pat0 b, σ v.1 = u then (1 : ℝ) else 0) := by
    unfold FiniteIsingModel.condExpect
    have hpin : pinConfigs (S_L0 b) b_cfg = pinConfigs _ b_cfg' := by
      ext σ
      simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h v; exact h ⟨v.1, hSL0_eq.symm ▸ v.2⟩
      · intro h v; exact h ⟨v.1, hSL0_eq ▸ v.2⟩
    rw [hpin]
  obtain ⟨idx, hidx⟩ := hmatch u (fun w => b_cfg' (eBd_L.symm w))
  exact ⟨idx, by rw [hcond_eq, hUnpin_tr u b_cfg', hidx]⟩

/-- Free-cube connector (`Fin (2*r+1)³` ↔ `cubePts x r` unpinned `condExpect` transfer):
Transfers unpinned `M_free.condExpect FreeBd b_ref (ind_U = u)` on `Fin (2 * r + 1)³` directly
to the `cubePts x r` free-cube model used by bulk-match bridge and Section 4 closure (for any center `x ∈ ℤ³`, any
radius `r`, and any subset `U ⊆ FreeInt`, including clipped or empty patches). -/
theorem free_cube_fin_to_cubePts_condExpect_transfer_proof
    (r : ℕ) (β h : ℝ) (hβ : 0 ≤ β) (x : ℤ × ℤ × ℤ)
    (M_free : FiniteIsingModel (Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1)))
    (hJ_free : ∀ u v : Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1),
      M_free.J u v =
        if (if v.1.1 ≤ u.1.1 then u.1.1 - v.1.1 else v.1.1 - u.1.1) +
           (if v.2.1.1 ≤ u.2.1.1 then u.2.1.1 - v.2.1.1 else v.2.1.1 - u.2.1.1) +
           (if v.2.2.1 ≤ u.2.2.1 then u.2.2.1 - v.2.2.1 else v.2.2.1 - u.2.2.1) = 1
        then β else 0)
    (hh_free : ∀ u, M_free.h u = h)
    (U : Finset (Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1)))
    (hU_int : U ⊆ Finset.univ.filter (fun u =>
      0 < u.1.1 ∧ u.1.1 < 2 * r ∧ 0 < u.2.1.1 ∧ u.2.1.1 < 2 * r ∧
      0 < u.2.2.1 ∧ u.2.2.1 < 2 * r)) :
    let Vfree := Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1)
    let distNat : ℕ → ℕ → ℕ := fun a b => if b ≤ a then a - b else b - a
    let FreeBd : Finset Vfree := Finset.univ.filter (fun u =>
      u.1.1 = 0 ∨ u.1.1 = 2 * r ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * r ∨
      u.2.2.1 = 0 ∨ u.2.2.1 = 2 * r)
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c rad =>
      Finset.Icc (c.1 - rad) (c.1 + rad) ×ˢ Finset.Icc (c.2.1 - rad) (c.2.1 + rad) ×ˢ
        Finset.Icc (c.2.2 - rad) (c.2.2 + rad)
    let cubeFaces : Finset (ℤ × ℤ × ℤ) := (cubePts x r).filter (fun y =>
      |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
    let cubeInt : Finset (ℤ × ℤ × ℤ) := (cubePts x r).filter (fun y =>
      |y.1 - x.1| < (r : ℤ) ∧ |y.2.1 - x.2.1| < (r : ℤ) ∧ |y.2.2 - x.2.2| < (r : ℤ))
    let M_Z3 : FiniteIsingModel ↥(cubePts x r) :=
      { J := fun u v =>
          if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1 then β else 0
        h := fun _ => h
        J_symm := fun u v =>
          congrArg (fun n : ℤ => if n = 1 then β else 0)
            (congrArg₂ (fun a b : ℤ => a + b)
              (congrArg₂ (fun a b : ℤ => a + b)
                (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
              (abs_sub_comm u.1.2.2 v.1.2.2))
        J_nonneg := fun _ _ => ite_nonneg hβ le_rfl
        J_diag := fun u =>
          (congrArg (fun n : ℤ => if n = 1 then β else 0)
            (congrArg₂ (fun a b : ℤ => a + b)
              (congrArg₂ (fun a b : ℤ => a + b)
                ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
              ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
            (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
    let embZ3 : Vfree → ℤ × ℤ × ℤ := fun u =>
      (x.1 + (u.1.1 : ℤ) - (r : ℤ), x.2.1 + (u.2.1.1 : ℤ) - (r : ℤ), x.2.2 + (u.2.2.1 : ℤ) - (r : ℤ))
    let U_Z3 : Finset (ℤ × ℤ × ℤ) := U.image embZ3
    ∃ (hUZ3 : U_Z3 ⊆ cubeInt),
      (∀ s : ℕ,
        (∀ v ∈ U, distNat v.1.1 r ≤ s ∧ distNat v.2.1.1 r ≤ s ∧ distNat v.2.2.1 r ≤ s) →
        U_Z3 ⊆ cubePts x s) ∧
      ∀ (b_ref : SpinConfig FreeBd),
        ∃ b_Z3 : SpinConfig ↥cubeFaces,
          ∀ (u : Bool),
            M_free.condExpect FreeBd b_ref
              (fun σ => if ∀ v : U, σ v.1 = u then (1 : ℝ) else 0) =
            M_Z3.condExpect
              ((Finset.univ : Finset ↥(cubePts x r)).filter (fun w => w.1 ∈ cubeFaces))
              (fun w => b_Z3 ⟨w.1.1, (Finset.mem_filter.mp w.2).2⟩)
              (fun τ => if ∀ v : ↥U_Z3, τ ⟨v.1, Finset.mem_of_mem_filter v.1 (hUZ3 v.2)⟩ = u
                then (1 : ℝ) else 0) := by
  intro Vfree distNat FreeBd cubePts cubeFaces cubeInt M_Z3 embZ3 U_Z3
  let e : Vfree ≃ ↥(cubePts x r) :=
    { toFun := fun u =>
        ⟨embZ3 u, by
          have h1 := u.1.2; have h2 := u.2.1.2; have h3 := u.2.2.2
          simp only [embZ3, cubePts, Finset.mem_product, Finset.mem_Icc]
          omega⟩
      invFun := fun y =>
        (⟨(y.1.1 - x.1 + (r : ℤ)).toNat, by
            have hy := y.2; simp only [cubePts, Finset.mem_product, Finset.mem_Icc] at hy; omega⟩,
         ⟨(y.1.2.1 - x.2.1 + (r : ℤ)).toNat, by
            have hy := y.2; simp only [cubePts, Finset.mem_product, Finset.mem_Icc] at hy; omega⟩,
         ⟨(y.1.2.2 - x.2.2 + (r : ℤ)).toNat, by
            have hy := y.2; simp only [cubePts, Finset.mem_product, Finset.mem_Icc] at hy; omega⟩)
      left_inv := fun u => by
        refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        all_goals dsimp only [embZ3]; omega
      right_inv := fun y => by
        have hy := y.2; simp only [cubePts, Finset.mem_product, Finset.mem_Icc] at hy
        apply Subtype.ext
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        all_goals dsimp only [embZ3]; omega }
  have hUZ3 : U_Z3 ⊆ cubeInt := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have hvI := (Finset.mem_filter.mp (hU_int hv)).2
    refine Finset.mem_filter.mpr ⟨(e v).2, ?_⟩
    dsimp only [embZ3]
    rw [show x.1 + (v.1.1 : ℤ) - r - x.1 = (v.1.1 : ℤ) - r by ring,
        show x.2.1 + (v.2.1.1 : ℤ) - r - x.2.1 = (v.2.1.1 : ℤ) - r by ring,
        show x.2.2 + (v.2.2.1 : ℤ) - r - x.2.2 = (v.2.2.1 : ℤ) - r by ring]
    simp only [abs_lt]; omega
  refine ⟨hUZ3, ?_, ?_⟩
  · intro s hs y hy
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have hvs := hs v hv
    dsimp only [distNat] at hvs
    simp only [embZ3, cubePts, Finset.mem_product, Finset.mem_Icc]
    split_ifs at hvs <;> omega
  · have hJ_iso : ∀ u v : Vfree, M_free.J u v = M_Z3.J (e u) (e v) := by
      intro u v
      rw [hJ_free u v]
      dsimp only [M_Z3, e, Equiv.coe_fn_mk, embZ3]
      have habs : ∀ (xi : ℤ) (a b : ℕ),
          |(xi + (a : ℤ) - (r : ℤ)) - (xi + (b : ℤ) - (r : ℤ))| =
          ((if b ≤ a then a - b else b - a : ℕ) : ℤ) := fun xi a b => by
        rw [show (xi + (a : ℤ) - (r : ℤ)) - (xi + (b : ℤ) - (r : ℤ)) = (a : ℤ) - (b : ℤ) by ring]
        split_ifs <;> [rw [abs_of_nonneg (by omega)]; rw [abs_of_neg (by omega)]] <;> omega
      rw [habs x.1 u.1.1 v.1.1, habs x.2.1 u.2.1.1 v.2.1.1, habs x.2.2 u.2.2.1 v.2.2.1]
      have hiff : ((if v.1.1 ≤ u.1.1 then u.1.1 - v.1.1 else v.1.1 - u.1.1 : ℕ) : ℤ) +
          ((if v.2.1.1 ≤ u.2.1.1 then u.2.1.1 - v.2.1.1 else v.2.1.1 - u.2.1.1 : ℕ) : ℤ) +
          ((if v.2.2.1 ≤ u.2.2.1 then u.2.2.1 - v.2.2.1 else v.2.2.1 - u.2.2.1 : ℕ) : ℤ) = 1 ↔
          (if v.1.1 ≤ u.1.1 then u.1.1 - v.1.1 else v.1.1 - u.1.1) +
          (if v.2.1.1 ≤ u.2.1.1 then u.2.1.1 - v.2.1.1 else v.2.1.1 - u.2.1.1) +
          (if v.2.2.1 ≤ u.2.2.1 then u.2.2.1 - v.2.2.1 else v.2.2.1 - u.2.2.1) = 1 := by omega
      exact if_congr hiff.symm rfl rfl
    have hh_iso : ∀ u : Vfree, M_free.h u = M_Z3.h (e u) := fun u => hh_free u
    have hBd_map : FreeBd.map e.toEmbedding =
        (Finset.univ : Finset ↥(cubePts x r)).filter (fun w => w.1 ∈ cubeFaces) := by
      ext y
      simp only [FreeBd, cubeFaces, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨(e v).2, ?_⟩
        dsimp only [e, Equiv.coe_fn_mk, embZ3]
        rw [show x.1 + (v.1.1 : ℤ) - r - x.1 = (v.1.1 : ℤ) - r by ring,
            show x.2.1 + (v.2.1.1 : ℤ) - r - x.2.1 = (v.2.1.1 : ℤ) - r by ring,
            show x.2.2 + (v.2.2.1 : ℤ) - r - x.2.2 = (v.2.2.1 : ℤ) - r by ring]
        rcases hv with h | h | h | h | h | h
        · left; rw [h]; simp
        · left; rw [h]; push_cast; rw [show (2 : ℤ) * r - r = r by ring, abs_of_nonneg (by omega)]
        · right; left; rw [h]; simp
        · right; left; rw [h]; push_cast; rw [show (2 : ℤ) * r - r = r by ring, abs_of_nonneg (by omega)]
        · right; right; rw [h]; simp
        · right; right; rw [h]; push_cast; rw [show (2 : ℤ) * r - r = r by ring, abs_of_nonneg (by omega)]
      · rintro ⟨_, hyf⟩
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        have hy := y.2; simp only [cubePts, Finset.mem_product, Finset.mem_Icc] at hy
        dsimp only [e, Equiv.coe_fn_symm_mk]
        rcases hyf with h | h | h <;> rw [abs_eq (by omega : (0 : ℤ) ≤ r)] at h <;>
          rcases h with h | h <;> omega
    intro b_ref
    let b_Z3 : SpinConfig ↥cubeFaces := fun y =>
      let ySub : ↥(cubePts x r) := ⟨y.1, Finset.mem_of_mem_filter y.1 y.2⟩
      b_ref ⟨e.symm ySub, by
        have hmem : ySub ∈ FreeBd.map e.toEmbedding := by
          rw [hBd_map]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
        rcases Finset.mem_map.mp hmem with ⟨v, hv, hvy⟩
        have hsymm : e.symm ySub = v := by rw [← hvy]; exact e.symm_apply_apply v
        rw [hsymm]; exact hv⟩
    refine ⟨b_Z3, fun u => ?_⟩
    have hraw := finiteIsing_condExpect_global_iso_pc M_free M_Z3 e hJ_iso hh_iso FreeBd b_ref
      (fun σ => if ∀ v : U, σ v.1 = u then (1 : ℝ) else 0)
      (fun τ => if ∀ v : ↥U_Z3, τ ⟨v.1, Finset.mem_of_mem_filter v.1 (hUZ3 v.2)⟩ = u then (1 : ℝ) else 0)
      (fun τ => by
        congr 1
        refine propext ⟨fun h v => ?_, fun h v => ?_⟩
        · rcases Finset.mem_image.mp v.2 with ⟨w, hw, hvw⟩
          have h1 := h ⟨w, hw⟩
          have hsub : (⟨v.1, Finset.mem_of_mem_filter v.1 (hUZ3 v.2)⟩ : ↥(cubePts x r)) = e w :=
            Subtype.ext hvw.symm
          rw [hsub]; exact h1
        · have hvZ : embZ3 v.1 ∈ U_Z3 := Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩
          exact h ⟨embZ3 v.1, hvZ⟩)
    rw [hraw]
    unfold FiniteIsingModel.condExpect
    have hpin_eq : pinConfigs (FreeBd.map e.toEmbedding)
          (fun w => b_ref ⟨e.symm w.1, by
            rcases Finset.mem_map.mp w.2 with ⟨v, hv, hvw⟩
            have hsymm : e.symm w.1 = v := by rw [← hvw]; exact e.symm_apply_apply v
            rw [hsymm]; exact hv⟩) =
        pinConfigs ((Finset.univ : Finset ↥(cubePts x r)).filter (fun w => w.1 ∈ cubeFaces))
          (fun w => b_Z3 ⟨w.1.1, (Finset.mem_filter.mp w.2).2⟩) := by
      ext τ
      simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h w
        have hw' : w.1 ∈ FreeBd.map e.toEmbedding := by rw [hBd_map]; exact w.2
        exact h ⟨w.1, hw'⟩
      · intro h w
        have hw' : w.1 ∈ (Finset.univ : Finset ↥(cubePts x r)).filter (fun w => w.1 ∈ cubeFaces) := by
          rw [← hBd_map]; exact w.2
        exact h ⟨w.1, hw'⟩
    rw [hpin_eq]

end IsingStableParticles.Proofs
