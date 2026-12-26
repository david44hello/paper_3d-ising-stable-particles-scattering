-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.Wave8TorusBoxGridGeometry

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-!
# Section 4 (torus spectrum) Closure: Finite-Ising Local-Specification Reindexing & Huang Cor. 14.10 Ratio

Proves two deductions of Section 4 (torus spectrum) beyond `#104–#105` (Section 4.2–4.3):

1. **Finite-volume local-specification & reindexing invariance (`Clause 1`, standalone):**
 For any two finite ferromagnetic Ising models `M₁ : FiniteIsingModel V₁` and
 `M₂ : FiniteIsingModel V₂`, separated interior/boundary pairs `(Int₁, Bd₁)` and `(Int₂, Bd₂)`
 (`Disjoint Int_i Bd_i`, `M_i.J x y = 0` for `x ∈ Int_i, y ∉ Int_i ∪ Bd_i`), and site bijections
 `eInt : Int₁ ≃ Int₂`, `eBd : Bd₁ ≃ Bd₂` preserving couplings `J` on `Int₁ × Int₁` and
 `Int₁ × Bd₁` and external fields `h` on `Int₁`:
 for every boundary configuration `b₂ : SpinConfig Bd₂` and observables `f₁, f₂` depending only
 on `Int₁, Int₂` that match under `eInt`,
 `M₁.condExpect Bd₁ (fun v => b₂ (eBd v)) f₁ = M₂.condExpect Bd₂ b₂ f₂`.

2. **Huang Cor. 14.10 same-prefix-pin uniform boundary-ratio deduction (`Clause 2`, standalone):**
 - For any `M : FiniteIsingModel V`, subsets `D, S ⊆ V`, target spins `τD : SpinConfig D`, and
 positive Huang Cor. 14.10 ratio constants `0 < c_lo ≤ c_hi` bounding
 `M.jointMarginalProb D S τD b / (P_M(D = τD) · P_M(S = b)) ∈ [c_lo, c_hi]` for every
 `b : SpinConfig S`, proves `0 < m_s := c_lo * P_M(D = τD)`, `1 ≤ M_bd := c_hi / c_lo`, and
 `m_s ≤ M.condExpect S b (1_{D = τD}) ≤ M_bd * m_s` uniformly over all `b : SpinConfig S`.
 - Moreover, for `M_a = pinnedPrefixModel M C τ`, any site in `S ∩ C` is decoupled from `V \ C`,
 so `M_a.condExpect S b f` depends only on the restriction of `b` to `S \ C` whenever `f`
 depends only on `V \ C` ("boundary spins already pinned are kept fixed").

3. **Direct Section 4 (torus spectrum) discharge into `#104` and `#105` (`Clause 3`):**
 Chains Clauses 1–2 into `#104` (`sec4_torus_box_concrete_grid_partition_and_diag_bridge_proof`)
 and `#105` (`sec4_torus_box_square_dlr_concrete_grid_bridge_proof`), discharging BOTH
 `h_local_mid_small` (and `hfinite_box_4_2`) and `hlocal_dlr` from finite-cube specification
 reindexing to a bulk-matched reference cube and Huang Cor. 14.10 ratio bounds on the concrete
 `4 R`-cubes with the same prefix pins.
-/

/-! ### Part 1: Finite-Ising DLR Markov factorization & reindexing invariance -/

private lemma finiteIsing_hamiltonian_split {V : Type*} [Fintype V] [DecidableEq V]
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
  have hcompl_union : Int ∪ (Finset.univ \ Int) = Finset.univ := by
    ext x; simp
  have hcompl_disj : Disjoint Int (Finset.univ \ Int) := disjoint_sdiff_self_right
  have hbd_sub : Bd ⊆ Finset.univ \ Int := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdisj hx⟩
  have hrest_union : Bd ∪ ((Finset.univ \ Int) \ Bd) = Finset.univ \ Int :=
    Finset.union_sdiff_of_subset hbd_sub
  have hrest_disj : Disjoint Bd ((Finset.univ \ Int) \ Bd) := disjoint_sdiff_self_right
  -- Split linear term
  have hlin : (∑ x : V, M.h x * spinVal (σ x)) =
      (∑ x : Int, M.h x.1 * spinVal (σ x.1)) +
      ∑ x ∈ Finset.univ \ Int, M.h x * spinVal (σ x) := by
    conv_lhs => rw [← hcompl_union]
    rw [Finset.sum_union hcompl_disj, ← Finset.sum_coe_sort Int]
  -- Split double sum over `x ∈ Int` vs `x ∈ univ \ Int`
  have hquad_x :
      (∑ x : V, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) =
      (∑ x ∈ Int, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) +
      (∑ x ∈ Finset.univ \ Int, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) := by
    rw [← Finset.sum_union hcompl_disj, hcompl_union]
  -- Split inner sum for `x ∈ Int`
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
      refine Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort Int _).symm
    · rw [← Finset.sum_coe_sort Int]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_coe_sort Bd]
      refine Finset.sum_congr rfl fun y _ => by rw [hσ y]
  -- Split inner sum for `x ∈ univ \ Int`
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

/-- Local interior-only expression for `M.condExpect Bd b f` on a separated `(Int, Bd)` cube. -/
private lemma finiteIsing_condExpect_eq_local_spec {V : Type*} [Fintype V] [DecidableEq V]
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
    rw [finiteIsing_hamiltonian_split M Int Bd hdisj hsep b (combine p) hσ, Real.exp_add]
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
        by_cases hxBd : x ∈ Bd
        · simp [combine, hx_notInt, hxBd]
        · simp [combine, hx_notInt, hxBd]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        rw [hcomb_notInt x hx, hcomb_notInt y hy]
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [hcomb_notInt x hx]
  have hnum : (∑ σ ∈ pinConfigs Bd b, M.weight σ * f σ) =
      (∑ τ : SpinConfig Int, Real.exp (H_in τ) * f_loc τ) *
      (∑ η : SpinConfig Ext, Real.exp (H_out η)) := by
    rw [← Finset.sum_coe_sort (pinConfigs Bd b)]
    rw [← Equiv.sum_comp splitEquiv]
    simp only [splitEquiv, Equiv.coe_fn_mk]
    have hsimp : ∀ p : SpinConfig Int × SpinConfig Ext,
        M.weight (combine p) * f (combine p) =
        (Real.exp (H_in p.1) * f_loc p.1) * Real.exp (H_out p.2) := by
      intro p
      rw [hweight_factor p, hf (combine p)]
      have hloc : (fun v : Int => combine p v.1) = p.1 := by
        funext v; simp [combine, v.2]
      rw [hloc]
      ring
    simp_rw [hsimp]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have hden : (∑ σ ∈ pinConfigs Bd b, M.weight σ) =
      (∑ τ : SpinConfig Int, Real.exp (H_in τ)) *
      (∑ η : SpinConfig Ext, Real.exp (H_out η)) := by
    rw [← Finset.sum_coe_sort (pinConfigs Bd b)]
    rw [← Equiv.sum_comp splitEquiv]
    simp only [splitEquiv, Equiv.coe_fn_mk]
    simp_rw [hweight_factor]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  have hZ_pos : 0 < ∑ η : SpinConfig Ext, Real.exp (H_out η) := by
    refine Finset.sum_pos (fun η _ => Real.exp_pos _) ?_
    exact ⟨fun _ => false, Finset.mem_univ _⟩
  unfold FiniteIsingModel.condExpect
  rw [hnum, hden, mul_div_mul_right _ _ hZ_pos.ne']

/-- Reindexing invariance of `FiniteIsingModel.condExpect` across any two separated cubes. -/
private lemma finiteIsing_condExpect_reindex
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
    (b₂ : SpinConfig Bd₂)
    (f₁ : SpinConfig V₁ → ℝ) (f₂ : SpinConfig V₂ → ℝ)
    (f₁_loc : SpinConfig Int₁ → ℝ) (f₂_loc : SpinConfig Int₂ → ℝ)
    (hf₁ : ∀ σ : SpinConfig V₁, f₁ σ = f₁_loc (fun v => σ v.1))
    (hf₂ : ∀ σ : SpinConfig V₂, f₂ σ = f₂_loc (fun v => σ v.1))
    (hf_match : ∀ τ₂ : SpinConfig Int₂, f₁_loc (fun v => τ₂ (eInt v)) = f₂_loc τ₂) :
    M₁.condExpect Bd₁ (fun v => b₂ (eBd v)) f₁ = M₂.condExpect Bd₂ b₂ f₂ := by
  rw [finiteIsing_condExpect_eq_local_spec M₁ Int₁ Bd₁ hdisj₁ hsep₁
        (fun v => b₂ (eBd v)) f₁ f₁_loc hf₁,
      finiteIsing_condExpect_eq_local_spec M₂ Int₂ Bd₂ hdisj₂ hsep₂
        b₂ f₂ f₂_loc hf₂]
  let cfgEquiv : SpinConfig Int₂ ≃ SpinConfig Int₁ :=
    { toFun := fun τ₂ v => τ₂ (eInt v)
      invFun := fun τ₁ v => τ₁ (eInt.symm v)
      left_inv := fun τ₂ => by funext v; simp
      right_inv := fun τ₁ => by funext v; simp }
  have hH_match : ∀ τ₂ : SpinConfig Int₂,
      ((1 / 2 : ℝ) * (∑ x : Int₁, ∑ y : Int₁,
          M₁.J x.1 y.1 * spinVal (cfgEquiv τ₂ x) * spinVal (cfgEquiv τ₂ y)) +
        (∑ x : Int₁, ∑ y : Bd₁, M₁.J x.1 y.1 * spinVal (cfgEquiv τ₂ x) * spinVal (b₂ (eBd y))) +
        (∑ x : Int₁, M₁.h x.1 * spinVal (cfgEquiv τ₂ x))) =
      ((1 / 2 : ℝ) * (∑ x : Int₂, ∑ y : Int₂,
          M₂.J x.1 y.1 * spinVal (τ₂ x) * spinVal (τ₂ y)) +
        (∑ x : Int₂, ∑ y : Bd₂, M₂.J x.1 y.1 * spinVal (τ₂ x) * spinVal (b₂ y)) +
        (∑ x : Int₂, M₂.h x.1 * spinVal (τ₂ x))) := by
    intro τ₂
    have h1 : (∑ x : Int₁, ∑ y : Int₁,
          M₁.J x.1 y.1 * spinVal (cfgEquiv τ₂ x) * spinVal (cfgEquiv τ₂ y)) =
        ∑ x : Int₂, ∑ y : Int₂, M₂.J x.1 y.1 * spinVal (τ₂ x) * spinVal (τ₂ y) := by
      rw [← Equiv.sum_comp eInt]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp eInt]
      refine Finset.sum_congr rfl fun y _ => by
        simp [cfgEquiv, hJ_in x y]
    have h2 : (∑ x : Int₁, ∑ y : Bd₁,
          M₁.J x.1 y.1 * spinVal (cfgEquiv τ₂ x) * spinVal (b₂ (eBd y))) =
        ∑ x : Int₂, ∑ y : Bd₂, M₂.J x.1 y.1 * spinVal (τ₂ x) * spinVal (b₂ y) := by
      rw [← Equiv.sum_comp eInt]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp eBd]
      refine Finset.sum_congr rfl fun y _ => by
        simp [cfgEquiv, hJ_bd x y]
    have h3 : (∑ x : Int₁, M₁.h x.1 * spinVal (cfgEquiv τ₂ x)) =
        ∑ x : Int₂, M₂.h x.1 * spinVal (τ₂ x) := by
      rw [← Equiv.sum_comp eInt]
      refine Finset.sum_congr rfl fun x _ => by
        simp [cfgEquiv, hh_in x]
    rw [h1, h2, h3]
  congr 1
  · rw [← Equiv.sum_comp cfgEquiv]
    refine Finset.sum_congr rfl fun τ₂ _ => by
      dsimp only
      rw [hH_match τ₂]
      exact congrArg _ (hf_match τ₂)
  · rw [← Equiv.sum_comp cfgEquiv]
    refine Finset.sum_congr rfl fun τ₂ _ => by
      dsimp only
      rw [hH_match τ₂]

private lemma finiteIsing_condExpect_indicator_reindex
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
  have hb₁_eq : b₁ = fun v : Bd₁ => (fun w : Bd₂ => b₁ (eBd.symm w)) (eBd v) := by
    funext v; simp
  conv_lhs => rw [hb₁_eq]
  exact finiteIsing_condExpect_reindex M₁ M₂ Int₁ Bd₁ Int₂ Bd₂ hdisj₁ hdisj₂ hsep₁ hsep₂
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

private lemma finiteIsing_condExpect_assign_reindex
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
  have hb₁_eq : b₁ = fun v : Bd₁ => (fun w : Bd₂ => b₁ (eBd.symm w)) (eBd v) := by
    funext v; simp
  conv_lhs => rw [hb₁_eq]
  exact finiteIsing_condExpect_reindex M₁ M₂ Int₁ Bd₁ Int₂ Bd₂ hdisj₁ hdisj₂ hsep₁ hsep₂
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

/-! ### Part 2: Huang Cor. 14.10 same-prefix-pin uniform boundary-ratio bound & pinned-boundary invariance -/

private lemma finiteIsing_partFn_pos_g3 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) : 0 < M.partFn := by
  unfold FiniteIsingModel.partFn FiniteIsingModel.weight
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩

private lemma finiteIsing_pinConfigs_prob_pos {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) :
    0 < ∑ σ ∈ pinConfigs S τ, M.prob σ := by
  have hZ : 0 < M.partFn := finiteIsing_partFn_pos_g3 M
  refine Finset.sum_pos (fun σ _ => div_pos (Real.exp_pos _) hZ) ?_
  refine ⟨fun v => if hv : v ∈ S then τ ⟨v, hv⟩ else false, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by simp [v.2]⟩

private lemma finiteIsing_condExpect_indicator_eq_ratio {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (D S : Finset V) (τD : SpinConfig D) (b : SpinConfig S) :
    M.condExpect S b (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) =
      M.jointMarginalProb D S τD b / (∑ σ ∈ pinConfigs S b, M.prob σ) := by
  have hZ : 0 < M.partFn := finiteIsing_partFn_pos_g3 M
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
    refine Finset.sum_congr rfl fun σ _ => by
      split_ifs <;> simp
  have hden :
      (∑ σ ∈ pinConfigs S b, M.weight σ) / M.partFn =
      ∑ σ ∈ pinConfigs S b, M.prob σ := by
    unfold FiniteIsingModel.prob
    rw [Finset.sum_div]
  unfold FiniteIsingModel.condExpect
  rw [← hnum, ← hden, div_div_div_cancel_right₀ hZ.ne']

private lemma huang_ratio_to_uniform_condExpect_bound {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (D S : Finset V) (τD : SpinConfig D)
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi)
    (hhuang : ∀ b : SpinConfig S,
      c_lo * (∑ σ ∈ pinConfigs D τD, M.prob σ) * (∑ σ ∈ pinConfigs S b, M.prob σ) ≤
        M.jointMarginalProb D S τD b ∧
      M.jointMarginalProb D S τD b ≤
        c_hi * (∑ σ ∈ pinConfigs D τD, M.prob σ) * (∑ σ ∈ pinConfigs S b, M.prob σ)) :
    let m_s := c_lo * (∑ σ ∈ pinConfigs D τD, M.prob σ)
    let M_bd := c_hi / c_lo
    0 < m_s ∧ 1 ≤ M_bd ∧
    ∀ b : SpinConfig S,
      m_s ≤ M.condExpect S b (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) ∧
      M.condExpect S b (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) ≤ M_bd * m_s := by
  intro m_s M_bd
  have hpD_pos : 0 < ∑ σ ∈ pinConfigs D τD, M.prob σ := finiteIsing_pinConfigs_prob_pos M D τD
  have hms_pos : 0 < m_s := mul_pos hc_lo hpD_pos
  have hMbd_ge : 1 ≤ M_bd := (one_le_div hc_lo).mpr hcle
  refine ⟨hms_pos, hMbd_ge, fun b => ?_⟩
  have hpS_pos : 0 < ∑ σ ∈ pinConfigs S b, M.prob σ := finiteIsing_pinConfigs_prob_pos M S b
  rw [finiteIsing_condExpect_indicator_eq_ratio M D S τD b]
  have hb := hhuang b
  constructor
  · exact (le_div_iff₀ hpS_pos).mpr hb.1
  · have hMbd_mul : M_bd * m_s = c_hi * (∑ σ ∈ pinConfigs D τD, M.prob σ) := by
      dsimp only [M_bd, m_s]; field_simp [hc_lo.ne']
    rw [hMbd_mul]
    exact (div_le_iff₀ hpS_pos).mpr hb.2

/-- In `M_a = pinnedPrefixModel M C τ`, all couplings and fields on `C` vanish, so conditioning on
`S` ignores boundary spins on `S ∩ C` whenever `f` depends only on `V \ C`. -/
private lemma pinnedPrefixModel_condExpect_ignore_pinned_boundary
    {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (C S : Finset V) (τ : SpinConfig C)
    (b₁ b₂ : SpinConfig S)
    (hb_free : ∀ v : S, v.1 ∉ C → b₁ v = b₂ v)
    (f : SpinConfig V → ℝ)
    (hf_free : ∀ σ₁ σ₂ : SpinConfig V, (∀ x : V, x ∉ C → σ₁ x = σ₂ x) → f σ₁ = f σ₂) :
    (pinnedPrefixModel M C τ).condExpect S b₁ f =
    (pinnedPrefixModel M C τ).condExpect S b₂ f := by
  let M_a := pinnedPrefixModel M C τ
  let pinEquiv : ↥(pinConfigs S b₁) ≃ ↥(pinConfigs S b₂) :=
    { toFun := fun σ =>
        ⟨fun x => if hxS : x ∈ S then b₂ ⟨x, hxS⟩ else σ.1 x,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by simp [v.2]⟩⟩
      invFun := fun σ =>
        ⟨fun x => if hxS : x ∈ S then b₁ ⟨x, hxS⟩ else σ.1 x,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by simp [v.2]⟩⟩
      left_inv := fun σ => by
        ext x
        have hσ := (Finset.mem_filter.mp σ.2).2
        by_cases hxS : x ∈ S
        · simp [hxS, hσ ⟨x, hxS⟩]
        · simp [hxS]
      right_inv := fun σ => by
        ext x
        have hσ := (Finset.mem_filter.mp σ.2).2
        by_cases hxS : x ∈ S
        · simp [hxS, hσ ⟨x, hxS⟩]
        · simp [hxS] }
  have hagree_free : ∀ σ : ↥(pinConfigs S b₁), ∀ x : V, x ∉ C →
      (pinEquiv σ).1 x = σ.1 x := by
    intro σ x hxC
    have hσ := (Finset.mem_filter.mp σ.2).2
    by_cases hxS : x ∈ S
    · simp only [pinEquiv, Equiv.coe_fn_mk, hxS, ↓reduceDIte]
      rw [← hb_free ⟨x, hxS⟩ hxC, hσ ⟨x, hxS⟩]
    · simp [pinEquiv, hxS]
  have hH_eq : ∀ σ : ↥(pinConfigs S b₁),
      M_a.hamiltonian (pinEquiv σ).1 = M_a.hamiltonian σ.1 := by
    intro σ
    unfold FiniteIsingModel.hamiltonian
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hxC : x ∈ C
      · simp [M_a, pinnedPrefixModel, hxC]
      · by_cases hyC : y ∈ C
        · simp [M_a, pinnedPrefixModel, hyC]
        · rw [hagree_free σ x hxC, hagree_free σ y hyC]
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxC : x ∈ C
      · simp [M_a, pinnedPrefixModel, hxC]
      · rw [hagree_free σ x hxC]
  have hw_eq : ∀ σ : ↥(pinConfigs S b₁), M_a.weight (pinEquiv σ).1 = M_a.weight σ.1 := fun σ => by
    unfold FiniteIsingModel.weight; rw [hH_eq σ]
  have hf_eq : ∀ σ : ↥(pinConfigs S b₁), f (pinEquiv σ).1 = f σ.1 := fun σ =>
    hf_free (pinEquiv σ).1 σ.1 (hagree_free σ)
  unfold FiniteIsingModel.condExpect
  rw [← Finset.sum_coe_sort (pinConfigs S b₁), ← Finset.sum_coe_sort (pinConfigs S b₂),
      ← Finset.sum_coe_sort (pinConfigs S b₁), ← Finset.sum_coe_sort (pinConfigs S b₂)]
  congr 1
  · rw [← Equiv.sum_comp pinEquiv]
    refine Finset.sum_congr rfl fun σ _ => by rw [hw_eq σ, hf_eq σ]
  · rw [← Equiv.sum_comp pinEquiv]
    refine Finset.sum_congr rfl fun σ _ => by rw [hw_eq σ]

/-! ### Part 2b: Self-contained 3D `TorusBox` cube separation helper -/

private lemma zmod_add_one_val_le_g3 {N : ℕ} [NeZero N] (x : ZMod N) :
    (x + 1).val ≤ x.val + 1 := by
  have h1 : (x + 1).val = (x.val + (1 : ZMod N).val) % N := ZMod.val_add x 1
  have h1val : (1 : ZMod N).val ≤ 1 := by
    by_cases hN1 : N = 1
    · subst hN1; have := ZMod.val_lt (1 : ZMod 1); omega
    · rw [ZMod.val_one'' hN1]
  rw [h1]
  exact le_trans (Nat.mod_le _ _) (Nat.add_le_add_left h1val x.val)

private lemma zmodDist_add_one_le_g3 {N : ℕ} [NeZero N] (a b : ZMod N) :
    min ((a + 1) - b).val (b - (a + 1)).val ≤ min (a - b).val (b - a).val + 1 := by
  let x : ZMod N := a - b
  have hx1 : (a + 1) - b = x + 1 := by dsimp only [x]; ring
  have hx2 : b - (a + 1) = -(x + 1) := by dsimp only [x]; ring
  have hx3 : b - a = -x := by dsimp only [x]; ring
  rw [hx1, hx2, hx3]
  by_cases hcmp : x.val ≤ (-x).val
  · rw [min_eq_left hcmp]
    exact le_trans (min_le_left _ _) (zmod_add_one_val_le_g3 x)
  · have hle : (-x).val ≤ x.val := le_of_not_ge hcmp
    rw [min_eq_right hle]
    by_cases hx0 : (-x).val = 0
    · have hnx : -x = 0 := (ZMod.val_eq_zero (-x)).mp hx0
      have hxzero : x = 0 := neg_eq_zero.mp hnx
      rw [hxzero, zero_add, neg_zero, ZMod.val_zero, zero_add]
      have h1le : (1 : ZMod N).val ≤ 1 := by
        by_cases hN1 : N = 1
        · subst hN1; have := ZMod.val_lt (1 : ZMod 1); omega
        · rw [ZMod.val_one'' hN1]
      exact le_trans (min_le_left _ _) h1le
    · have hpos : 1 ≤ (-x).val := Nat.pos_of_ne_zero hx0
      have hlt : (-x).val < N := ZMod.val_lt (-x)
      have heq : -(x + 1) = (((-x).val - 1 : ℕ) : ZMod N) := by
        rw [Nat.cast_sub hpos, ZMod.natCast_zmod_val, Nat.cast_one]; ring
      have hval : (-(x + 1)).val ≤ (-x).val := by
        rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
      exact le_trans (min_le_right _ _) (le_trans hval (Nat.le_succ _))

private lemma zmodDist_le_add_one_g3 {N : ℕ} [NeZero N] (a b : ZMod N) :
    min (a - b).val (b - a).val ≤ min ((a + 1) - b).val (b - (a + 1)).val + 1 := by
  have h := zmodDist_add_one_le_g3 b (a + 1)
  have h1 : (b + 1) - (a + 1) = b - a := by ring
  have h2 : (a + 1) - (b + 1) = a - b := by ring
  rw [h1, h2, min_comm (b - a).val (a - b).val, min_comm (b - (a + 1)).val ((a + 1) - b).val] at h
  exact h

private lemma zmodDist_nat_le_sub_g3 {N : ℕ} [NeZero N] {u v : ℕ} (huv : u ≤ v) (hv : v < N) :
    min ((v : ZMod N) - (u : ZMod N)).val ((u : ZMod N) - (v : ZMod N)).val ≤ v - u := by
  have hlt : v - u < N := lt_of_le_of_lt (Nat.sub_le v u) hv
  have hsub : ((v : ZMod N) - (u : ZMod N)).val = v - u := by
    rw [← Nat.cast_sub huv, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact le_trans (min_le_left _ _) hsub.le

private lemma torusBox_cube_sep_g3
    (w1 w2 t R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R)
    [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)]
    (β h : ℝ) (hβ : 0 ≤ β) (c : TorusBox w1 w2 t R) (rad : ℕ) :
    let Mbox := torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ
    let IntC : Finset (TorusBox w1 w2 t R) :=
      Finset.univ.filter (fun x =>
        min (x.1 - c.1).val (c.1 - x.1).val < rad ∧
        min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val < rad ∧
        min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val < rad)
    let BdC : Finset (TorusBox w1 w2 t R) :=
      Finset.univ.filter (fun x =>
        min (x.1 - c.1).val (c.1 - x.1).val ≤ rad ∧
        min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val ≤ rad ∧
        min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val ≤ rad ∧
        ¬(min (x.1 - c.1).val (c.1 - x.1).val < rad ∧
          min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val < rad ∧
          min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val < rad))
    Disjoint IntC BdC ∧
    (∀ x ∈ IntC, ∀ y : TorusBox w1 w2 t R, y ∉ IntC ∪ BdC → Mbox.J x y = 0) := by
  dsimp only
  constructor
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hx2.2.2.2 hx1
  · intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hnotle : ¬(min (y.1 - c.1).val (c.1 - y.1).val ≤ rad ∧
        min (y.2.1 - c.2.1).val (c.2.1 - y.2.1).val ≤ rad ∧
        min (y.2.2 - c.2.2).val (c.2.2 - y.2.2).val ≤ rad) := by
      intro hle; apply hy
      by_cases hlt : min (y.1 - c.1).val (c.1 - y.1).val < rad ∧
          min (y.2.1 - c.2.1).val (c.2.1 - y.2.1).val < rad ∧
          min (y.2.2 - c.2.2).val (c.2.2 - y.2.2).val < rad
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hle.1, hle.2.1, hle.2.2, hlt⟩)
    have hne1 : y ≠ (x.1 + 1, x.2.1, x.2.2) := fun heq => hnotle (by
      rw [heq]; exact ⟨le_trans (zmodDist_add_one_le_g3 x.1 c.1) hx.1, hx.2.1.le, hx.2.2.le⟩)
    have hne2 : x ≠ (y.1 + 1, y.2.1, y.2.2) := fun heq => hnotle (by
      rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨le_trans (zmodDist_le_add_one_g3 y1 c.1) hx.1, hx.2.1.le, hx.2.2.le⟩)
    have hne3 : y ≠ (x.1, x.2.1 + 1, x.2.2) := fun heq => hnotle (by
      rw [heq]; exact ⟨hx.1.le, le_trans (zmodDist_add_one_le_g3 x.2.1 c.2.1) hx.2.1, hx.2.2.le⟩)
    have hne4 : x ≠ (y.1, y.2.1 + 1, y.2.2) := fun heq => hnotle (by
      rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨hx.1.le, le_trans (zmodDist_le_add_one_g3 y2 c.2.1) hx.2.1, hx.2.2.le⟩)
    have hne5 : y ≠ (x.1, x.2.1, x.2.2 + 1) := fun heq => hnotle (by
      rw [heq]; exact ⟨hx.1.le, hx.2.1.le, le_trans (zmodDist_add_one_le_g3 x.2.2 c.2.2) hx.2.2⟩)
    have hne6 : x ≠ (y.1, y.2.1, y.2.2 + 1) := fun heq => hnotle (by
      rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨hx.1.le, hx.2.1.le, le_trans (zmodDist_le_add_one_g3 y3 c.2.2) hx.2.2⟩)
    simp [torusBoxModel, hne1, hne2, hne3, hne4, hne5, hne6]

/-! ### Part 3: Main Section 4 (torus spectrum) closure theorem (`Reindexing + Huang Cor. 14.10 -> #104 & #105`) -/

/-- **Section 4 (torus spectrum) Closure (`sec4_finite_cube_reindexing_and_huang_ratio_discharge`, Sections 4.2–4.3):**
1. **Standalone finite-Ising local-specification reindexing invariance:** any site bijection
 `(eInt, eBd)` between separated cubes `(Int₁, Bd₁)` and `(Int₂, Bd₂)` of two finite Ising models
 preserving interior couplings `J` and fields `h` preserves `condExpect` identically.
2. **Standalone conversion from a supplied ratio to conditional bounds & pinned-boundary invariance:**
 from a supplied bounded joint/product ratio `[c_lo, c_hi]` (`0 < c_lo ≤ c_hi`, intended for
 Huang Cor. 14.10 on a finite free cube, which remain inputs),
 derives `0 < m_s`, `1 ≤ M_bd = c_hi / c_lo`, and uniform conditional probability bounds
 `m_s ≤ M.condExpect S b (1_{D = τD}) ≤ M_bd * m_s` over all `b : SpinConfig S`; AND proves that
 in `pinnedPrefixModel M C τ`, `condExpect S b f` ignores spins of `b` on `S ∩ C` whenever `f`
 depends only on `V \ C`.
3. **Direct Section 4 (torus spectrum) closure into `#104` (two-midpoint diagonal) and `#105` (square-torus `hlocal_dlr`):**
 discharges BOTH `#104`'s `h_local_mid_small` (and global `hfinite_box_4_2`) AND `#105`'s
 `hlocal_dlr` from finite-cube specification reindexing to bulk-matched reference cubes (`LIBRARY`:
 bulk Gibbs conditional law) and Huang Cor. 14.10 same-prefix-pin ratio bounds on the concrete
 `4 R`-cubes (`LIBRARY`: Huang Cor. 14.10). -/
theorem sec4_finite_cube_reindexing_and_huang_ratio_discharge_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (hm : 0 < m)
    (E : ∀ ν : ℝ, 0 < ν → ν < m → ExteriorComparisonSystem reg seq)
    (hE_ν : ∀ ν (h1 : 0 < ν) (h2 : ν < m), (E ν h1 h2).ν = ν)
    -- Huang Cor. 14.10 uniform ratio constants on the concrete `4 R`-cubes with same prefix pins
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi)
    -- Section 4 (torus spectrum) Part A (`#104`): reindexing match to bulk-matched reference cubes + Huang Cor. 14.10
    (k_loc w_loc : ℕ)
    (h_mid_reindex_and_huang :
      ∀ (h1 : 0 < m / 2) (h2 : m / 2 < m),
        let E_half := E (m / 2) h1 h2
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
            let R := seq.R k
            let m1 : ℕ := (R * lw) / 2
            let m2 : ℕ := R * lw + (t * R - R * lw) / 2
            let r_s : ℕ := 4 * R
            let r_L : ℕ := (lw * R + 7) / 8
            let A_pat : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a =>
              let ij := finProdFinEquiv.symm a
              Finset.univ.filter (fun x => x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
            let L_pat : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R) := fun b =>
              let sb := finProdFinEquiv.symm b
              let ij := finProdFinEquiv.symm sb.2
              let mz := if sb.1.1 = 0 then m1 else m2
              Finset.univ.filter (fun x => x.2.2.val = mz ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
            let Int_L : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R) := fun b =>
              let sb := finProdFinEquiv.symm b
              let ij := finProdFinEquiv.symm sb.2
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              let cz : ZMod (t * R) := (((if sb.1.1 = 0 then m1 else m2) : ℕ) : ZMod (t * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val < r_L ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val < r_L ∧
                min (x.2.2 - cz).val (cz - x.2.2).val < r_L)
            let S_L : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R) := fun b =>
              let sb := finProdFinEquiv.symm b
              let ij := finProdFinEquiv.symm sb.2
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              let cz : ZMod (t * R) := (((if sb.1.1 = 0 then m1 else m2) : ℕ) : ZMod (t * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val ≤ r_L ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val ≤ r_L ∧
                min (x.2.2 - cz).val (cz - x.2.2).val ≤ r_L ∧
                ¬(min (x.1 - c1).val (c1 - x.1).val < r_L ∧
                  min (x.2.1 - c2).val (c2 - x.2.1).val < r_L ∧
                  min (x.2.2 - cz).val (cz - x.2.2).val < r_L))
            let Int_s : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a =>
              let ij := finProdFinEquiv.symm a
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val < r_s ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
                min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s)
            let S_s : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a =>
              let ij := finProdFinEquiv.symm a
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val ≤ r_s ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val ≤ r_s ∧
                min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ r_s ∧
                ¬(min (x.1 - c1).val (c1 - x.1).val < r_s ∧
                  min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
                  min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s))
            -- (A) Bulk Gibbs local specification matched to a reference cube `(V_ref, M_ref)` reindexed to `(Int_L b, S_L b)`
            (∀ b : Fin (2 * (w1 * w2)),
              ∃ (V_ref : Type) (_ : Fintype V_ref) (_ : DecidableEq V_ref)
                (M_ref : FiniteIsingModel V_ref)
                (Int_ref Bd_ref U_ref : Finset V_ref)
                (eInt : Int_L b ≃ Int_ref) (eBd : S_L b ≃ Bd_ref)
                (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
                (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
                (D_L : BIdx → Set (E_half.Ω k)),
                U_ref ⊆ Int_ref ∧ Disjoint Int_ref Bd_ref ∧
                (∀ x ∈ Int_ref, ∀ y : V_ref, y ∉ Int_ref ∪ Bd_ref → M_ref.J x y = 0) ∧
                (∀ x y : Int_L b, Mbox.J x.1 y.1 = M_ref.J (eInt x).1 (eInt y).1) ∧
                (∀ (x : Int_L b) (y : S_L b), Mbox.J x.1 y.1 = M_ref.J (eInt x).1 (eBd y).1) ∧
                (∀ x : Int_L b, Mbox.h x.1 = M_ref.h (eInt x).1) ∧
                (∀ x : Int_L b, x.1 ∈ L_pat b ↔ (eInt x).1 ∈ U_ref) ∧
                (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                  0 < (E_half.prob k (A_L u)).toReal) ∧
                (∀ idx : BIdx,
                  @MeasurableSet (E_half.Ω k)
                    (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                  0 < (E_half.prob k (D_L idx)).toReal) ∧
                (∀ (u : Bool) (b_ref : SpinConfig Bd_ref),
                  ∃ idx : BIdx,
                    M_ref.condExpect Bd_ref b_ref
                      (fun σ => if ∀ v : U_ref, σ v.1 = u then (1 : ℝ) else 0) =
                    (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                      (E_half.prob k (D_L idx)).toReal)) ∧
            -- (B) Huang Cor. 14.10 ratio bound strictly on a finite reference `4 R`-cube `M_s`
            -- (free subgraph of `ℤ³` with the same interior prefix pins `C_a`, NOT the periodic torus),
            -- transported to `M_a` via Clause 1 (`finiteIsing_condExpect_assign_reindex`)
            (∀ (i : SpinConfig (torusBoxRow0 w1 w2 t R)) (a : Fin (w1 * w2))
               (hA_union : Finset.univ.biUnion A_pat = torusBoxRow0 w1 w2 t R),
              let C_a := prefixSubset A_pat a.1
              let τ_a := restrictToPrefix A_pat hA_union i a.1
              let M_a := pinnedPrefixModel Mbox C_a τ_a
              let D_a := A_pat a
              let τD := restrictToPatch A_pat hA_union i a
              ∃ (V_s : Type) (_ : Fintype V_s) (_ : DecidableEq V_s)
                (M_s : FiniteIsingModel V_s)
                (Int_s_ref Bd_s_ref D_s_ref : Finset V_s)
                (eInt_s : Int_s a ≃ Int_s_ref) (eBd_s : S_s a ≃ Bd_s_ref)
                (τD_ref : SpinConfig D_s_ref),
                D_s_ref ⊆ Int_s_ref ∧ Disjoint Int_s_ref Bd_s_ref ∧
                (∀ x ∈ Int_s_ref, ∀ y : V_s, y ∉ Int_s_ref ∪ Bd_s_ref → M_s.J x y = 0) ∧
                (∀ x y : Int_s a, M_a.J x.1 y.1 = M_s.J (eInt_s x).1 (eInt_s y).1) ∧
                (∀ (x : Int_s a) (y : S_s a), M_a.J x.1 y.1 = M_s.J (eInt_s x).1 (eBd_s y).1) ∧
                (∀ x : Int_s a, M_a.h x.1 = M_s.h (eInt_s x).1) ∧
                (∀ x : Int_s a, x.1 ∈ D_a ↔ (eInt_s x).1 ∈ D_s_ref) ∧
                (∀ (x : Int_s a) (hx₁ : x.1 ∈ D_a) (hx₂ : (eInt_s x).1 ∈ D_s_ref),
                  τD ⟨x.1, hx₁⟩ = τD_ref ⟨(eInt_s x).1, hx₂⟩) ∧
                ∀ b_ref : SpinConfig Bd_s_ref,
                  c_lo * (∑ σ ∈ pinConfigs D_s_ref τD_ref, M_s.prob σ) *
                      (∑ σ ∈ pinConfigs Bd_s_ref b_ref, M_s.prob σ) ≤
                    M_s.jointMarginalProb D_s_ref Bd_s_ref τD_ref b_ref ∧
                  M_s.jointMarginalProb D_s_ref Bd_s_ref τD_ref b_ref ≤
                    c_hi * (∑ σ ∈ pinConfigs D_s_ref τD_ref, M_s.prob σ) *
                      (∑ σ ∈ pinConfigs Bd_s_ref b_ref, M_s.prob σ)))
    -- Section 4 (torus spectrum) Part B (`#105`): finite-cube reindexing match to bulk Gibbs on square-torus cubes
    (h_square_reindex :
      ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < m),
        ∃ k_pat w_pat : ℕ,
          ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → max w_pat 8 ≤ w →
            letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
            let R : ℕ := seq.R k
            let l : ℕ := w / 4
            let d : ℝ := (l : ℝ) - 1
            let rad : ℕ := (l - 1) * R
            let RefBd : Finset (Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)) :=
              Finset.univ.filter (fun u =>
                u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨
                u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
                u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
            ∃ (V_ref : Type) (_ : Fintype V_ref) (_ : DecidableEq V_ref)
              (M_ref : FiniteIsingModel V_ref)
              (Int_ref Bd_ref U_ref : Finset V_ref)
              (eBd_ref : RefBd ≃ Bd_ref)
              (g_p : Fin (w * w) → (E ν hν0 hνm).Geom k d)
              (A_p : Fin (w * w) → Bool → Set ((E ν hν0 hνm).Ω k))
              (D_p : Fin (w * w) → SpinConfig RefBd → Set ((E ν hν0 hνm).Ω k))
              (t0 : ℕ),
              U_ref ⊆ Int_ref ∧ Disjoint Int_ref Bd_ref ∧
              (∀ x ∈ Int_ref, ∀ y : V_ref, y ∉ Int_ref ∪ Bd_ref → M_ref.J x y = 0) ∧
              (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                      0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
              (∀ j b_ref, @MeasurableSet ((E ν hν0 hνm).Ω k)
                  (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j)))
                  (D_p j b_ref) ∧
                  0 < ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal ∧
                  0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b_ref)).toReal ∧
                  0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b_ref)).toReal) ∧
              (∀ j e (b_ref : SpinConfig RefBd),
                M_ref.condExpect Bd_ref (fun v => b_ref (eBd_ref.symm v))
                  (fun σ => if ∀ v : U_ref, σ v.1 = e then (1 : ℝ) else 0) =
                ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j b_ref)).toReal /
                  ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal) ∧
              ∀ (t : ℕ) (ht : 1 ≤ t), max t0 (2 * l) ≤ t →
                letI : NeZero (t * R) := neZero_mul_of_ge ht (seq.R_ge_three k)
                let Mbox := torusBoxModel w w t R hw hw ht (seq.R_ge_three k)
                  (seq.β k) (seq.h k) (seq.β_pos k).le
                ∀ (j : Fin (w * w)),
                  let ij := finProdFinEquiv.symm j
                  let U_j : Finset (TorusBox w w t R) :=
                    Finset.univ.filter (fun x =>
                      x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
                  let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
                  let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
                  let Int_j : Finset (TorusBox w w t R) :=
                    Finset.univ.filter (fun x =>
                      min (x.1 - c1).val (c1 - x.1).val < rad ∧
                      min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
                      min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad)
                  let Bd_j : Finset (TorusBox w w t R) :=
                    Finset.univ.filter (fun x =>
                      min (x.1 - c1).val (c1 - x.1).val ≤ rad ∧
                      min (x.2.1 - c2).val (c2 - x.2.1).val ≤ rad ∧
                      min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ rad ∧
                      ¬(min (x.1 - c1).val (c1 - x.1).val < rad ∧
                        min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
                        min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad))
                  ∀ (hembed : ∀ u : RefBd,
                      (c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                       c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                       (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))) ∈ Bd_j),
                    ∃ (eInt : Int_j ≃ Int_ref) (eBd : Bd_j ≃ Bd_ref),
                      (∀ u : RefBd,
                        eBd ⟨(c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                              c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                              (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))), hembed u⟩ =
                          eBd_ref u) ∧
                      (∀ x y : Int_j, Mbox.J x.1 y.1 = M_ref.J (eInt x).1 (eInt y).1) ∧
                      (∀ (x : Int_j) (y : Bd_j), Mbox.J x.1 y.1 = M_ref.J (eInt x).1 (eBd y).1) ∧
                      (∀ x : Int_j, Mbox.h x.1 = M_ref.h (eInt x).1) ∧
                      (∀ x : Int_j, x.1 ∈ U_j ↔ (eInt x).1 ∈ U_ref)) :
    -- Clause 1: Standalone finite-Ising local-specification reindexing invariance
    (∀ {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
      (M₁ : FiniteIsingModel V₁) (M₂ : FiniteIsingModel V₂)
      (Int₁ Bd₁ : Finset V₁) (Int₂ Bd₂ : Finset V₂),
      Disjoint Int₁ Bd₁ → Disjoint Int₂ Bd₂ →
      (∀ x ∈ Int₁, ∀ y : V₁, y ∉ Int₁ ∪ Bd₁ → M₁.J x y = 0) →
      (∀ x ∈ Int₂, ∀ y : V₂, y ∉ Int₂ ∪ Bd₂ → M₂.J x y = 0) →
      ∀ (eInt : Int₁ ≃ Int₂) (eBd : Bd₁ ≃ Bd₂),
        (∀ x y : Int₁, M₁.J x.1 y.1 = M₂.J (eInt x).1 (eInt y).1) →
        (∀ (x : Int₁) (y : Bd₁), M₁.J x.1 y.1 = M₂.J (eInt x).1 (eBd y).1) →
        (∀ x : Int₁, M₁.h x.1 = M₂.h (eInt x).1) →
        ∀ (b₂ : SpinConfig Bd₂) (f₁ : SpinConfig V₁ → ℝ) (f₂ : SpinConfig V₂ → ℝ)
          (f₁_loc : SpinConfig Int₁ → ℝ) (f₂_loc : SpinConfig Int₂ → ℝ),
          (∀ σ : SpinConfig V₁, f₁ σ = f₁_loc (fun v => σ v.1)) →
          (∀ σ : SpinConfig V₂, f₂ σ = f₂_loc (fun v => σ v.1)) →
          (∀ τ₂ : SpinConfig Int₂, f₁_loc (fun v => τ₂ (eInt v)) = f₂_loc τ₂) →
          M₁.condExpect Bd₁ (fun v => b₂ (eBd v)) f₁ = M₂.condExpect Bd₂ b₂ f₂) ∧
    -- Clause 2: Standalone conversion from supplied ratio + pinnedPrefixModel pinned-boundary invariance
    ((∀ {V : Type} [Fintype V] [DecidableEq V]
        (M : FiniteIsingModel V) (D S : Finset V) (τD : SpinConfig D)
        (a_lo a_hi : ℝ), 0 < a_lo → a_lo ≤ a_hi →
        (∀ b : SpinConfig S,
          a_lo * (∑ σ ∈ pinConfigs D τD, M.prob σ) * (∑ σ ∈ pinConfigs S b, M.prob σ) ≤
            M.jointMarginalProb D S τD b ∧
          M.jointMarginalProb D S τD b ≤
            a_hi * (∑ σ ∈ pinConfigs D τD, M.prob σ) * (∑ σ ∈ pinConfigs S b, M.prob σ)) →
        ∃ m_s : ℝ, 0 < m_s ∧ 1 ≤ a_hi / a_lo ∧
          ∀ b : SpinConfig S,
            m_s ≤ M.condExpect S b (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) ∧
            M.condExpect S b (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) ≤
              (a_hi / a_lo) * m_s) ∧
      (∀ {V : Type} [Fintype V] [DecidableEq V]
        (M : FiniteIsingModel V) (C S : Finset V) (τ : SpinConfig C)
        (b₁ b₂ : SpinConfig S),
        (∀ v : S, v.1 ∉ C → b₁ v = b₂ v) →
        ∀ f : SpinConfig V → ℝ,
          (∀ σ₁ σ₂ : SpinConfig V, (∀ x : V, x ∉ C → σ₁ x = σ₂ x) → f σ₁ = f σ₂) →
          (pinnedPrefixModel M C τ).condExpect S b₁ f =
          (pinnedPrefixModel M C τ).condExpect S b₂ f)) ∧
    -- Clause 3A: Direct discharge of `#103`'s `h_local_mid_small` (with `M_bd = c_hi / c_lo ≥ 1`)
    (1 ≤ c_hi / c_lo ∧
      ∀ (h1 : 0 < m / 2) (h2 : m / 2 < m),
        let E_half := E (m / 2) h1 h2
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
                        (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ≤
                        (c_hi / c_lo) * m_s)))) ∧
    -- Clause 3B: Direct discharge of `#103`'s `hlocal_dlr`
    (∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < m),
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
                        ((E ν hν0 hνm).prob k (D_p j idx)).toReal) := by
  have hMbd_ge : 1 ≤ c_hi / c_lo := (one_le_div hc_lo).mpr hcle
  refine ⟨?_, ⟨?_, ?_⟩, ⟨hMbd_ge, ?_⟩, ?_⟩
  · -- Clause 1
    intro V₁ V₂ _ _ _ _ M₁ M₂ Int₁ Bd₁ Int₂ Bd₂ hdisj₁ hdisj₂ hsep₁ hsep₂
      eInt eBd hJin hJbd hhin b₂ f₁ f₂ f₁_loc f₂_loc hf₁ hf₂ hf_match
    exact finiteIsing_condExpect_reindex M₁ M₂ Int₁ Bd₁ Int₂ Bd₂ hdisj₁ hdisj₂ hsep₁ hsep₂
      eInt eBd hJin hJbd hhin b₂ f₁ f₂ f₁_loc f₂_loc hf₁ hf₂ hf_match
  · -- Clause 2a: Huang Cor. 14.10 ratio bound
    intro V _ _ M D S τD a_lo a_hi ha_lo hale hhuang
    have h := huang_ratio_to_uniform_condExpect_bound M D S τD a_lo a_hi ha_lo hale hhuang
    exact ⟨a_lo * (∑ σ ∈ pinConfigs D τD, M.prob σ), h.1, h.2.1, h.2.2⟩
  · -- Clause 2b: pinnedPrefixModel boundary-pin invariance
    intro V _ _ M C S τ b₁ b₂ hb_free f hf_free
    exact pinnedPrefixModel_condExpect_ignore_pinned_boundary M C S τ b₁ b₂ hb_free f hf_free
  · -- Clause 3A: Discharge `#103`'s `h_local_mid_small` via `#104` Clause 2
    intro h1 h2
    have h_concrete :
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
            let R := seq.R k
            let m1 : ℕ := (R * lw) / 2
            let m2 : ℕ := R * lw + (t * R - R * lw) / 2
            let r_s : ℕ := 4 * R
            let r_L : ℕ := (lw * R + 7) / 8
            let A_pat : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a =>
              let ij := finProdFinEquiv.symm a
              Finset.univ.filter (fun x => x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
            let L_pat : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R) := fun b =>
              let sb := finProdFinEquiv.symm b
              let ij := finProdFinEquiv.symm sb.2
              let mz := if sb.1.1 = 0 then m1 else m2
              Finset.univ.filter (fun x => x.2.2.val = mz ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
            let Int_s : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a =>
              let ij := finProdFinEquiv.symm a
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val < r_s ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
                min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s)
            let S_s : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a =>
              let ij := finProdFinEquiv.symm a
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val ≤ r_s ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val ≤ r_s ∧
                min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ r_s ∧
                ¬(min (x.1 - c1).val (c1 - x.1).val < r_s ∧
                  min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
                  min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s))
            let S_L : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R) := fun b =>
              let sb := finProdFinEquiv.symm b
              let ij := finProdFinEquiv.symm sb.2
              let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
              let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
              let cz : ZMod (t * R) := (((if sb.1.1 = 0 then m1 else m2) : ℕ) : ZMod (t * R))
              Finset.univ.filter (fun x =>
                min (x.1 - c1).val (c1 - x.1).val ≤ r_L ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val ≤ r_L ∧
                min (x.2.2 - cz).val (cz - x.2.2).val ≤ r_L ∧
                ¬(min (x.1 - c1).val (c1 - x.1).val < r_L ∧
                  min (x.2.1 - c2).val (c2 - x.2.1).val < r_L ∧
                  min (x.2.2 - cz).val (cz - x.2.2).val < r_L))
            (∀ b : Fin (2 * (w1 * w2)),
              ∃ (g_L : (E (m / 2) h1 h2).Geom k d) (A_L : Bool → Set ((E (m / 2) h1 h2).Ω k))
                (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
                (D_L : BIdx → Set ((E (m / 2) h1 h2).Ω k)),
                (∀ u : Bool, A_L u ∈ (E (m / 2) h1 h2).EventB k d g_L ∧
                  0 < ((E (m / 2) h1 h2).prob k (A_L u)).toReal) ∧
                (∀ idx : BIdx,
                  @MeasurableSet ((E (m / 2) h1 h2).Ω k)
                    (MeasurableSpace.generateFrom ((E (m / 2) h1 h2).FinCylU k d g_L)) (D_L idx) ∧
                  0 < ((E (m / 2) h1 h2).prob k (D_L idx)).toReal) ∧
                (∀ (u : Bool) (b_cfg : SpinConfig (S_L b)),
                  ∃ idx : BIdx,
                    Mbox.condExpect (S_L b) b_cfg
                      (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0) =
                    ((E (m / 2) h1 h2).prob k (A_L u ∩ D_L idx)).toReal /
                      ((E (m / 2) h1 h2).prob k (D_L idx)).toReal)) ∧
            (∀ (i : SpinConfig (torusBoxRow0 w1 w2 t R)) (a : Fin (w1 * w2))
               (hA_union : Finset.univ.biUnion A_pat = torusBoxRow0 w1 w2 t R),
              let C_a := prefixSubset A_pat a.1
              let τ_a := restrictToPrefix A_pat hA_union i a.1
              let M_a := pinnedPrefixModel Mbox C_a τ_a
              let D_a := A_pat a
              let τD := restrictToPatch A_pat hA_union i a
              ∃ m_s : ℝ, 0 < m_s ∧
                ∀ b_cfg : SpinConfig (S_s a),
                  m_s ≤ M_a.condExpect (S_s a) b_cfg
                    (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ∧
                  M_a.condExpect (S_s a) b_cfg
                    (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ≤
                    (c_hi / c_lo) * m_s) := by
      intro K w k w1 w2 hw1 hw2 hK hw_loc hk_loc lw hw1_ge hw1_le hw2_ge hw2_le hlw d
      obtain ⟨t0, ht_data⟩ :=
        h_mid_reindex_and_huang h1 h2 K w k w1 w2 hw1 hw2 hK hw_loc hk_loc
          hw1_ge hw1_le hw2_ge hw2_le hlw
      refine ⟨t0, fun t ht ht0 ht2lw => ?_⟩
      let _ : NeZero (w1 * seq.R k) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
      let _ : NeZero (w2 * seq.R k) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
      let _ : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
      obtain ⟨hmid_re, hhuang_sm⟩ := ht_data t ht ht0 ht2lw
      have hR_pos : 0 < seq.R k := by have := seq.R_ge_three k; omega
      have hR_lt_rL : seq.R k < (lw * seq.R k + 7) / 8 := by
        have : 16 * seq.R k ≤ lw * seq.R k := Nat.mul_le_mul_right (seq.R k) hlw
        omega
      refine ⟨fun b => ?_, fun i a hA_union => ?_⟩
      · obtain ⟨V_ref, hF_ref, hD_ref, M_ref, Int_ref, Bd_ref, U_ref, eInt, eBd,
          g_L, A_L, BIdx, hFinB, hNeB, D_L, hUref, hdisj_ref, hsep_ref,
          hJin, hJbd, hhin, hUiff, hAL, hDL, hmatch_ref⟩ := hmid_re b
        let sb := finProdFinEquiv.symm b
        let ij := finProdFinEquiv.symm sb.2
        let R := seq.R k
        let m1 : ℕ := (R * lw) / 2
        let m2 : ℕ := R * lw + (t * R - R * lw) / 2
        let r_L : ℕ := (lw * R + 7) / 8
        let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
        let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
        let mz : ℕ := if sb.1.1 = 0 then m1 else m2
        let cz : ZMod (t * R) := (mz : ZMod (t * R))
        have hsep_b := torusBox_cube_sep_g3 w1 w2 t R hw1 hw2 ht (seq.R_ge_three k)
          (seq.β k) (seq.h k) (seq.β_pos k).le (c1, c2, cz) r_L
        have hL_sub :
            Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
              x.2.2.val = mz ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1) ⊆
            Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
              min (x.1 - c1).val (c1 - x.1).val < r_L ∧
              min (x.2.1 - c2).val (c2 - x.2.1).val < r_L ∧
              min (x.2.2 - cz).val (cz - x.2.2).val < r_L) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hd1 : min (x.1 - c1).val (c1 - x.1).val < r_L := by
            have hle : ij.1.1 * R ≤ x.1.val := by rw [← hx.2.1]; exact Nat.div_mul_le_self x.1.val R
            have hlt : x.1.val - ij.1.1 * R < R := by
              have hdiv := Nat.div_add_mod x.1.val R
              have hmod := Nat.mod_lt x.1.val hR_pos
              rw [hx.2.1, Nat.mul_comm] at hdiv
              dsimp only [R] at hdiv hmod ⊢
              omega
            have hbd := zmodDist_nat_le_sub_g3 (N := w1 * R) hle (ZMod.val_lt x.1)
            rw [ZMod.natCast_zmod_val x.1] at hbd
            exact lt_of_le_of_lt hbd (lt_trans hlt (by dsimp only [R, r_L]; exact hR_lt_rL))
          have hd2 : min (x.2.1 - c2).val (c2 - x.2.1).val < r_L := by
            have hle : ij.2.1 * R ≤ x.2.1.val := by rw [← hx.2.2]; exact Nat.div_mul_le_self x.2.1.val R
            have hlt : x.2.1.val - ij.2.1 * R < R := by
              have hdiv := Nat.div_add_mod x.2.1.val R
              have hmod := Nat.mod_lt x.2.1.val hR_pos
              rw [hx.2.2, Nat.mul_comm] at hdiv
              dsimp only [R] at hdiv hmod ⊢
              omega
            have hbd := zmodDist_nat_le_sub_g3 (N := w2 * R) hle (ZMod.val_lt x.2.1)
            rw [ZMod.natCast_zmod_val x.2.1] at hbd
            exact lt_of_le_of_lt hbd (lt_trans hlt (by dsimp only [R, r_L]; exact hR_lt_rL))
          have hd3 : min (x.2.2 - cz).val (cz - x.2.2).val < r_L := by
            have hxe : x.2.2 = cz := by rw [← ZMod.natCast_zmod_val x.2.2, hx.1]
            rw [hxe, sub_self, ZMod.val_zero, min_self]; omega
          exact ⟨hd1, hd2, hd3⟩
        refine ⟨g_L, A_L, BIdx, hFinB, hNeB, D_L, hAL, hDL, fun u b_cfg => ?_⟩
        obtain ⟨idx, hidx⟩ := hmatch_ref u (fun v => b_cfg (eBd.symm v))
        refine ⟨idx, ?_⟩
        rw [← hidx]
        exact finiteIsing_condExpect_indicator_reindex
          (torusBoxModel w1 w2 t R hw1 hw2 ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le)
          M_ref _ _ _ Int_ref Bd_ref U_ref hL_sub hUref hsep_b.1 hdisj_ref hsep_b.2 hsep_ref
          eInt eBd hJin hJbd hhin hUiff u b_cfg
      · obtain ⟨V_s, hFs, hDs, M_s, Int_s_ref, Bd_s_ref, D_s_ref, eInt_s, eBd_s, τD_ref,
          hDref, hdisj_sref, hsep_sref, hJsin, hJsbd, hhs_in, hD_iff, hτ_match, hhuang_ref⟩ :=
          hhuang_sm i a hA_union
        let R := seq.R k
        let r_s : ℕ := 4 * R
        let ij := finProdFinEquiv.symm a
        let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
        let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
        have hsep_s := torusBox_cube_sep_g3 w1 w2 t R hw1 hw2 ht (seq.R_ge_three k)
          (seq.β k) (seq.h k) (seq.β_pos k).le (c1, c2, 0) r_s
        have hsep_Ma : ∀ x ∈ Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
              min (x.1 - c1).val (c1 - x.1).val < r_s ∧
              min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
              min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s),
            ∀ y : TorusBox w1 w2 t R,
              y ∉ Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
                    min (x.1 - c1).val (c1 - x.1).val < r_s ∧
                    min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
                    min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s) ∪
                  Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
                    min (x.1 - c1).val (c1 - x.1).val ≤ r_s ∧
                    min (x.2.1 - c2).val (c2 - x.2.1).val ≤ r_s ∧
                    min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ r_s ∧
                    ¬(min (x.1 - c1).val (c1 - x.1).val < r_s ∧
                      min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
                      min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s)) →
              (pinnedPrefixModel
                (torusBoxModel w1 w2 t R hw1 hw2 ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le)
                (prefixSubset (fun a => let ij := finProdFinEquiv.symm a;
                  Finset.univ.filter (fun x => x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)) a.1)
                (restrictToPrefix _ hA_union i a.1)).J x y = 0 := by
          intro x hx y hy
          simp [pinnedPrefixModel, hsep_s.2 x hx y hy]
        have hD_sub :
            Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
              x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1) ⊆
            Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
              min (x.1 - c1).val (c1 - x.1).val < r_s ∧
              min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
              min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hR_lt_rs : R < r_s := by dsimp only [r_s, R]; omega
          have hd1 : min (x.1 - c1).val (c1 - x.1).val < r_s := by
            have hle : ij.1.1 * R ≤ x.1.val := by rw [← hx.2.1]; exact Nat.div_mul_le_self x.1.val R
            have hlt : x.1.val - ij.1.1 * R < R := by
              have hdiv := Nat.div_add_mod x.1.val R
              have hmod := Nat.mod_lt x.1.val hR_pos
              rw [hx.2.1, Nat.mul_comm] at hdiv
              dsimp only [R] at hdiv hmod ⊢
              omega
            have hbd := zmodDist_nat_le_sub_g3 (N := w1 * R) hle (ZMod.val_lt x.1)
            rw [ZMod.natCast_zmod_val x.1] at hbd
            exact lt_of_le_of_lt hbd (lt_trans hlt hR_lt_rs)
          have hd2 : min (x.2.1 - c2).val (c2 - x.2.1).val < r_s := by
            have hle : ij.2.1 * R ≤ x.2.1.val := by rw [← hx.2.2]; exact Nat.div_mul_le_self x.2.1.val R
            have hlt : x.2.1.val - ij.2.1 * R < R := by
              have hdiv := Nat.div_add_mod x.2.1.val R
              have hmod := Nat.mod_lt x.2.1.val hR_pos
              rw [hx.2.2, Nat.mul_comm] at hdiv
              dsimp only [R] at hdiv hmod ⊢
              omega
            have hbd := zmodDist_nat_le_sub_g3 (N := w2 * R) hle (ZMod.val_lt x.2.1)
            rw [ZMod.natCast_zmod_val x.2.1] at hbd
            exact lt_of_le_of_lt hbd (lt_trans hlt hR_lt_rs)
          have hd3 : min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s := by
            rw [hx.1, sub_self, ZMod.val_zero, min_self]; dsimp only [r_s, R]; omega
          exact ⟨hd1, hd2, hd3⟩
        have h := huang_ratio_to_uniform_condExpect_bound M_s D_s_ref Bd_s_ref τD_ref
          c_lo c_hi hc_lo hcle hhuang_ref
        refine ⟨c_lo * (∑ σ ∈ pinConfigs D_s_ref τD_ref, M_s.prob σ), h.1, fun b_cfg => ?_⟩
        have hre := finiteIsing_condExpect_assign_reindex
          (pinnedPrefixModel
            (torusBoxModel w1 w2 t R hw1 hw2 ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le)
            (prefixSubset (fun a => let ij := finProdFinEquiv.symm a;
              Finset.univ.filter (fun x => x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)) a.1)
            (restrictToPrefix _ hA_union i a.1))
          M_s _ _ _ Int_s_ref Bd_s_ref D_s_ref hD_sub hDref hsep_s.1 hdisj_sref hsep_Ma hsep_sref
          eInt_s eBd_s hJsin hJsbd hhs_in hD_iff (restrictToPatch _ hA_union i a) τD_ref hτ_match b_cfg
        rw [hre]
        exact h.2.2 (fun v => b_cfg (eBd_s.symm v))
    exact (sec4_torus_box_concrete_grid_partition_and_diag_bridge_proof
      m hm (E (m / 2) h1 h2) (hE_ν (m / 2) h1 h2) (c_hi / c_lo) hMbd_ge k_loc w_loc
      h_concrete).2.1
  · -- Clause 3B: Discharge `#103`'s `hlocal_dlr` via `#105` Clause 2
    have h_sq_concrete :
        ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < m),
          ∃ k_pat w_pat : ℕ,
            ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → max w_pat 8 ≤ w →
              letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
              let R : ℕ := seq.R k
              let l : ℕ := w / 4
              let d : ℝ := (l : ℝ) - 1
              let rad : ℕ := (l - 1) * R
              let RefBd : Finset (Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)) :=
                Finset.univ.filter (fun u =>
                  u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨
                  u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
                  u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
              ∃ (g_p : Fin (w * w) → (E ν hν0 hνm).Geom k d)
                (A_p : Fin (w * w) → Bool → Set ((E ν hν0 hνm).Ω k))
                (D_p : Fin (w * w) → SpinConfig RefBd → Set ((E ν hν0 hνm).Ω k))
                (t0 : ℕ),
                (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                        0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
                (∀ j b_ref, @MeasurableSet ((E ν hν0 hνm).Ω k)
                    (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j)))
                    (D_p j b_ref) ∧
                    0 < ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b_ref)).toReal ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b_ref)).toReal) ∧
                ∀ (t : ℕ) (ht : 1 ≤ t), max t0 (2 * l) ≤ t →
                  letI : NeZero (t * R) := neZero_mul_of_ge ht (seq.R_ge_three k)
                  let Mbox := torusBoxModel w w t R hw hw ht (seq.R_ge_three k)
                    (seq.β k) (seq.h k) (seq.β_pos k).le
                  ∀ (j : Fin (w * w)),
                    let ij := finProdFinEquiv.symm j
                    let U_j : Finset (TorusBox w w t R) :=
                      Finset.univ.filter (fun x =>
                        x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
                    let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
                    let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
                    let Bd_j : Finset (TorusBox w w t R) :=
                      Finset.univ.filter (fun x =>
                        min (x.1 - c1).val (c1 - x.1).val ≤ rad ∧
                        min (x.2.1 - c2).val (c2 - x.2.1).val ≤ rad ∧
                        min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ rad ∧
                        ¬(min (x.1 - c1).val (c1 - x.1).val < rad ∧
                          min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
                          min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad))
                    ∀ (e : Bool) (b : SpinConfig Bd_j)
                      (hembed : ∀ u : RefBd,
                        (c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                         c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                         (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))) ∈ Bd_j),
                      let b_ref : SpinConfig RefBd := fun u =>
                        b ⟨(c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                            c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                            (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))), hembed u⟩
                      Mbox.condExpect Bd_j b
                        (fun σ => if ∀ v : U_j, σ v.1 = e then (1 : ℝ) else 0) =
                      ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j b_ref)).toReal /
                        ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal := by
      intro ν hν0 hνm
      obtain ⟨k_pat, w_pat, hdata⟩ := h_square_reindex ν hν0 hνm
      refine ⟨k_pat, w_pat, fun k w hw hk hw_ge => ?_⟩
      let _ : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      obtain ⟨V_ref, hF_ref, hD_ref, M_ref, Int_ref, Bd_ref, U_ref, eBd_ref,
        g_p, A_p, D_p, t0, hUref, hdisj_ref, hsep_ref, hAp, hDp, hmatch_ref, hreindex_t⟩ :=
        hdata k w hw hk hw_ge
      refine ⟨g_p, A_p, D_p, t0, hAp, hDp, fun t ht ht_ge j e b hembed => ?_⟩
      let _ : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
      obtain ⟨eInt, eBd, heBd_compat, hJin, hJbd, hhin, hUiff⟩ := hreindex_t t ht ht_ge j hembed
      let R := seq.R k
      let l : ℕ := w / 4
      let rad : ℕ := (l - 1) * R
      let ij := finProdFinEquiv.symm j
      let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
      let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
      have hR_pos : 0 < R := by have := seq.R_ge_three k; omega
      have hw8 : 8 ≤ w := le_trans (le_max_right w_pat 8) hw_ge
      have hrad_ge_R : R ≤ rad := by
        dsimp only [rad, l]
        have h1 : 1 ≤ w / 4 - 1 := by omega
        calc R = 1 * R := (one_mul R).symm
          _ ≤ (w / 4 - 1) * R := Nat.mul_le_mul_right R h1
      have hsep_j := torusBox_cube_sep_g3 w w t R hw hw ht (seq.R_ge_three k)
        (seq.β k) (seq.h k) (seq.β_pos k).le (c1, c2, 0) rad
      have hU_sub :
          Finset.univ.filter (fun x : TorusBox w w t R =>
            x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1) ⊆
          Finset.univ.filter (fun x : TorusBox w w t R =>
            min (x.1 - c1).val (c1 - x.1).val < rad ∧
            min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
            min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hd1 : min (x.1 - c1).val (c1 - x.1).val < rad := by
          have hle : ij.1.1 * R ≤ x.1.val := by rw [← hx.2.1]; exact Nat.div_mul_le_self x.1.val R
          have hlt : x.1.val - ij.1.1 * R < R := by
            have hdiv := Nat.div_add_mod x.1.val R
            have hmod := Nat.mod_lt x.1.val hR_pos
            rw [hx.2.1, Nat.mul_comm] at hdiv; omega
          have hbd := zmodDist_nat_le_sub_g3 (N := w * R) hle (ZMod.val_lt x.1)
          rw [ZMod.natCast_zmod_val x.1] at hbd
          exact lt_of_le_of_lt hbd (lt_of_lt_of_le hlt hrad_ge_R)
        have hd2 : min (x.2.1 - c2).val (c2 - x.2.1).val < rad := by
          have hle : ij.2.1 * R ≤ x.2.1.val := by rw [← hx.2.2]; exact Nat.div_mul_le_self x.2.1.val R
          have hlt : x.2.1.val - ij.2.1 * R < R := by
            have hdiv := Nat.div_add_mod x.2.1.val R
            have hmod := Nat.mod_lt x.2.1.val hR_pos
            rw [hx.2.2, Nat.mul_comm] at hdiv; omega
          have hbd := zmodDist_nat_le_sub_g3 (N := w * R) hle (ZMod.val_lt x.2.1)
          rw [ZMod.natCast_zmod_val x.2.1] at hbd
          exact lt_of_le_of_lt hbd (lt_of_lt_of_le hlt hrad_ge_R)
        have hd3 : min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad := by
          rw [hx.1, sub_self, ZMod.val_zero, min_self]; omega
        exact ⟨hd1, hd2, hd3⟩
      have hb_pull : (fun v : Bd_ref => b (eBd.symm v)) =
          fun v : Bd_ref =>
            let u := eBd_ref.symm v
            b ⟨(c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))), hembed u⟩ := by
        funext v
        have hsymm : eBd.symm v =
            ⟨(c1 + ((eBd_ref.symm v).1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
              c2 + ((eBd_ref.symm v).1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
              ((eBd_ref.symm v).1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))),
              hembed (eBd_ref.symm v)⟩ := by
          apply eBd.injective
          rw [eBd.apply_symm_apply, heBd_compat (eBd_ref.symm v), eBd_ref.apply_symm_apply]
        rw [hsymm]
      intro b_ref
      rw [← hmatch_ref j e b_ref]
      rw [← hb_pull]
      exact finiteIsing_condExpect_indicator_reindex
        (torusBoxModel w w t R hw hw ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le)
        M_ref _ _ _ Int_ref Bd_ref U_ref hU_sub hUref hsep_j.1 hdisj_ref hsep_j.2 hsep_ref
        eInt eBd hJin hJbd hhin hUiff e b
    exact (sec4_torus_box_square_dlr_concrete_grid_bridge_proof m E h_sq_concrete).2

end IsingStableParticles.Proofs
