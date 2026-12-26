-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.Wave8Lemma42ConcentricCubes
public import IsingStableParticles.Proofs.Wave9FreeCubeTorusIso
public import IsingStableParticles.Proofs.Wave9PieceABulkMatch
public import IsingStableParticles.Proofs.Wave9PieceDGroup3Closed
public import IsingStableParticles.Proofs.Wave9SingleCutCylinderBoundary

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 closure (Part 2 — Lemma 4.2 Boundary-Average Plumbing `h_obs_dlr`)

Discharges `h_obs_dlr` for `sec4_concentric_cubes_to_cylinder_bulk_compare_system_proof` at every
center `x ∈ ℤ³` and every bounded observable `f` on `cubePts x r_A` using:
- `torus_single_cut_cylinder_and_cube_boundary_average_proof` (`lam_cyl`, `lam_cube`),
- `sec4_z3_bulk_match_and_gibbs_cylinder_average_proof` Clause 3 (`lam_bulk` directly from `(I1)`
 with NO periodic-box limit),
- `torus_box_cube_to_free_cube_local_spec_iso_proof` + `PieceA.cubeEquiv` +
 local-specification reindexing (`M0` on `B0` ↔ `M_free` on `FreeBd` ↔ `freeCubeModel x r_B`).
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

namespace PieceD

/-- Hamiltonian interior/exterior split for a separated `(Int, Bd)` region. -/
private lemma hamiltonian_split_local {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (Int Bd : Finset V) (hdisj : Disjoint Int Bd)
    (hsep : ∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Bd → M.J x y = 0)
    (b : SpinConfig Bd) (σ : SpinConfig V) (hσ : ∀ v : Bd, σ v.1 = b v) :
    M.hamiltonian σ =
      ((1 / 2 : ℝ) * (∑ x : Int, ∑ y : Int, M.J x.1 y.1 * spinVal (σ x.1) * spinVal (σ y.1)) +
       (∑ x : Int, ∑ y : Bd, M.J x.1 y.1 * spinVal (σ x.1) * spinVal (b y)) +
       (∑ x : Int, M.h x.1 * spinVal (σ x.1))) +
      ((1 / 2 : ℝ) * (∑ x ∈ Finset.univ \ Int, ∑ y ∈ Finset.univ \ Int,
          M.J x y * spinVal (σ x) * spinVal (σ y)) +
       (∑ x ∈ Finset.univ \ Int, M.h x * spinVal (σ x))) := by
  let Out : Finset V := Finset.univ \ Int
  have hdisj_IO : Disjoint Int Out := Finset.disjoint_sdiff
  have hunion_IO : Int ∪ Out = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ Int)
  have hBd_sub_Out : Bd ⊆ Out := by
    intro y hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, Finset.disjoint_right.mp hdisj hy⟩
  have hcross1 : (∑ x ∈ Int, ∑ y ∈ Out, M.J x y * spinVal (σ x) * spinVal (σ y)) =
      ∑ x : Int, ∑ y : Bd, M.J x.1 y.1 * spinVal (σ x.1) * spinVal (b y) := by
    rw [← Finset.sum_coe_sort Int]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_subset hBd_sub_Out]
    · rw [← Finset.sum_coe_sort Bd]
      refine Finset.sum_congr rfl fun y _ => by rw [hσ y]
    · intro y _ hy_notBd
      have hy_notInt : y ∉ Int := (Finset.mem_sdiff.mp ‹y ∈ Out›).2
      have hJ0 : M.J x.1 y = 0 := hsep x.1 x.2 y (by simp [hy_notInt, hy_notBd])
      simp [hJ0]
  have hcross2 : (∑ x ∈ Out, ∑ y ∈ Int, M.J x y * spinVal (σ x) * spinVal (σ y)) =
      ∑ x ∈ Int, ∑ y ∈ Out, M.J x y * spinVal (σ x) * spinVal (σ y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [M.J_symm y x]; ring
  unfold FiniteIsingModel.hamiltonian
  have hlin : (∑ x : V, M.h x * spinVal (σ x)) =
      (∑ x : Int, M.h x.1 * spinVal (σ x.1)) + ∑ x ∈ Out, M.h x * spinVal (σ x) := by
    rw [← hunion_IO, Finset.sum_union hdisj_IO, ← Finset.sum_coe_sort Int]
  have hquad : (∑ x : V, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) =
      (∑ x : Int, ∑ y : Int, M.J x.1 y.1 * spinVal (σ x.1) * spinVal (σ y.1)) +
      2 * (∑ x : Int, ∑ y : Bd, M.J x.1 y.1 * spinVal (σ x.1) * spinVal (b y)) +
      (∑ x ∈ Out, ∑ y ∈ Out, M.J x y * spinVal (σ x) * spinVal (σ y)) := by
    have hsplit : (∑ x : V, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        (∑ x ∈ Int, ∑ y ∈ Int, M.J x y * spinVal (σ x) * spinVal (σ y)) +
        (∑ x ∈ Int, ∑ y ∈ Out, M.J x y * spinVal (σ x) * spinVal (σ y)) +
        (∑ x ∈ Out, ∑ y ∈ Int, M.J x y * spinVal (σ x) * spinVal (σ y)) +
        (∑ x ∈ Out, ∑ y ∈ Out, M.J x y * spinVal (σ x) * spinVal (σ y)) := by
      have h1 : ∀ x : V, (∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) =
          (∑ y ∈ Int, M.J x y * spinVal (σ x) * spinVal (σ y)) +
          (∑ y ∈ Out, M.J x y * spinVal (σ x) * spinVal (σ y)) := fun x => by
        rw [← hunion_IO, Finset.sum_union hdisj_IO]
      simp_rw [h1]
      rw [← hunion_IO, Finset.sum_union hdisj_IO, Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    rw [hsplit, hcross2, hcross1]
    have hII : (∑ x ∈ Int, ∑ y ∈ Int, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        ∑ x : Int, ∑ y : Int, M.J x.1 y.1 * spinVal (σ x.1) * spinVal (σ y.1) := by
      rw [← Finset.sum_coe_sort Int]
      refine Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort Int _).symm
    rw [hII]
    ring
  rw [hquad, hlin]
  ring

/-- Interior-only expression for `M.condExpect Bd b f` on a separated `(Int, Bd)` region. -/
private lemma condExpect_local_spec_formula {V : Type*} [Fintype V] [DecidableEq V]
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
    rw [hamiltonian_split_local M Int Bd hdisj hsep b (combine p) hσ, Real.exp_add]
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

/-- Reindexing invariance of `FiniteIsingModel.condExpect` across any two separated regions. -/
lemma condExpect_local_spec_reindex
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
    (b₁ : SpinConfig Bd₁) (b₂ : SpinConfig Bd₂) (hb : ∀ y : Bd₁, b₁ y = b₂ (eBd y))
    (f₁ : SpinConfig V₁ → ℝ) (f₂ : SpinConfig V₂ → ℝ)
    (f₁_loc : SpinConfig Int₁ → ℝ) (f₂_loc : SpinConfig Int₂ → ℝ)
    (hf₁ : ∀ σ : SpinConfig V₁, f₁ σ = f₁_loc (fun v => σ v.1))
    (hf₂ : ∀ σ : SpinConfig V₂, f₂ σ = f₂_loc (fun v => σ v.1))
    (hf_eq : ∀ τ : SpinConfig Int₂, f₁_loc (fun x => τ (eInt x)) = f₂_loc τ) :
    M₁.condExpect Bd₁ b₁ f₁ = M₂.condExpect Bd₂ b₂ f₂ := by
  rw [condExpect_local_spec_formula M₁ Int₁ Bd₁ hdisj₁ hsep₁ b₁ f₁ f₁_loc hf₁]
  rw [condExpect_local_spec_formula M₂ Int₂ Bd₂ hdisj₂ hsep₂ b₂ f₂ f₂_loc hf₂]
  dsimp only
  let σEquiv : SpinConfig Int₂ ≃ SpinConfig Int₁ :=
    { toFun := fun τ x => τ (eInt x)
      invFun := fun τ y => τ (eInt.symm y)
      left_inv := fun τ => funext fun y => by simp
      right_inv := fun τ => funext fun x => by simp }
  have hH_eq : ∀ τ : SpinConfig Int₂,
      ((1 / 2 : ℝ) * (∑ x : Int₁, ∑ y : Int₁,
          M₁.J x.1 y.1 * spinVal (σEquiv τ x) * spinVal (σEquiv τ y)) +
       (∑ x : Int₁, ∑ y : Bd₁, M₁.J x.1 y.1 * spinVal (σEquiv τ x) * spinVal (b₁ y)) +
       (∑ x : Int₁, M₁.h x.1 * spinVal (σEquiv τ x))) =
      ((1 / 2 : ℝ) * (∑ x : Int₂, ∑ y : Int₂, M₂.J x.1 y.1 * spinVal (τ x) * spinVal (τ y)) +
       (∑ x : Int₂, ∑ y : Bd₂, M₂.J x.1 y.1 * spinVal (τ x) * spinVal (b₂ y)) +
       (∑ x : Int₂, M₂.h x.1 * spinVal (τ x))) := by
    intro τ
    have hq : (∑ x : Int₁, ∑ y : Int₁,
          M₁.J x.1 y.1 * spinVal (τ (eInt x)) * spinVal (τ (eInt y))) =
        ∑ x : Int₂, ∑ y : Int₂, M₂.J x.1 y.1 * spinVal (τ x) * spinVal (τ y) := by
      rw [← Equiv.sum_comp eInt]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp eInt]
      refine Finset.sum_congr rfl fun y _ => by rw [hJ_in x y]
    have hbd : (∑ x : Int₁, ∑ y : Bd₁, M₁.J x.1 y.1 * spinVal (τ (eInt x)) * spinVal (b₁ y)) =
        ∑ x : Int₂, ∑ y : Bd₂, M₂.J x.1 y.1 * spinVal (τ x) * spinVal (b₂ y) := by
      rw [← Equiv.sum_comp eInt]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp eBd]
      refine Finset.sum_congr rfl fun y _ => by rw [hJ_bd x y, hb y]
    have hlin : (∑ x : Int₁, M₁.h x.1 * spinVal (τ (eInt x))) =
        ∑ x : Int₂, M₂.h x.1 * spinVal (τ x) := by
      rw [← Equiv.sum_comp eInt]
      refine Finset.sum_congr rfl fun x _ => by rw [hh_in x]
    dsimp only [σEquiv, Equiv.coe_fn_mk]
    rw [hq, hbd, hlin]
  have hnum : (∑ τ : SpinConfig Int₁, Real.exp ((1 / 2 : ℝ) *
        (∑ x : Int₁, ∑ y : Int₁, M₁.J x.1 y.1 * spinVal (τ x) * spinVal (τ y)) +
        (∑ x : Int₁, ∑ y : Bd₁, M₁.J x.1 y.1 * spinVal (τ x) * spinVal (b₁ y)) +
        (∑ x : Int₁, M₁.h x.1 * spinVal (τ x))) * f₁_loc τ) =
      ∑ τ : SpinConfig Int₂, Real.exp ((1 / 2 : ℝ) *
        (∑ x : Int₂, ∑ y : Int₂, M₂.J x.1 y.1 * spinVal (τ x) * spinVal (τ y)) +
        (∑ x : Int₂, ∑ y : Bd₂, M₂.J x.1 y.1 * spinVal (τ x) * spinVal (b₂ y)) +
        (∑ x : Int₂, M₂.h x.1 * spinVal (τ x))) * f₂_loc τ := by
    rw [← Equiv.sum_comp σEquiv]
    refine Finset.sum_congr rfl fun τ _ => by
      rw [hH_eq τ]
      dsimp only [σEquiv, Equiv.coe_fn_mk]
      rw [hf_eq τ]
  have hden : (∑ τ : SpinConfig Int₁, Real.exp ((1 / 2 : ℝ) *
        (∑ x : Int₁, ∑ y : Int₁, M₁.J x.1 y.1 * spinVal (τ x) * spinVal (τ y)) +
        (∑ x : Int₁, ∑ y : Bd₁, M₁.J x.1 y.1 * spinVal (τ x) * spinVal (b₁ y)) +
        (∑ x : Int₁, M₁.h x.1 * spinVal (τ x)))) =
      ∑ τ : SpinConfig Int₂, Real.exp ((1 / 2 : ℝ) *
        (∑ x : Int₂, ∑ y : Int₂, M₂.J x.1 y.1 * spinVal (τ x) * spinVal (τ y)) +
        (∑ x : Int₂, ∑ y : Bd₂, M₂.J x.1 y.1 * spinVal (τ x) * spinVal (b₂ y)) +
        (∑ x : Int₂, M₂.h x.1 * spinVal (τ x))) := by
    rw [← Equiv.sum_comp σEquiv]
    refine Finset.sum_congr rfl fun τ _ => by rw [hH_eq τ]
  exact congrArg₂ (· / ·) hnum hden

/-- Probability measure marginal sum over a finite set `S ⊆ ℤ³` equals `1`. -/
private lemma sum_marginal_toReal_eq_one
    (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [MeasureTheory.IsProbabilityMeasure μ] (S : Finset (ℤ × ℤ × ℤ)) :
    (∑ b : SpinConfig ↥S, (μ {σ | ∀ v : ↥S, σ v.1 = b v}).toReal) = 1 := by
  let E : SpinConfig ↥S → Set ((ℤ × ℤ × ℤ) → Bool) := fun b => {σ | ∀ v : ↥S, σ v.1 = b v}
  have hmeas : ∀ b : SpinConfig ↥S, MeasurableSet (E b) := fun b => by
    have hE : E b = ⋂ v : ↥S, (fun σ : (ℤ × ℤ × ℤ) → Bool => σ v.1) ⁻¹' {b v} := by
      ext σ; simp [E]
    rw [hE]
    exact MeasurableSet.iInter fun v =>
      (measurable_pi_apply v.1) (MeasurableSet.singleton (b v))
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (SpinConfig ↥S)) E := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro σ h1 h2
    apply hne
    funext v
    exact (h1 v).symm.trans (h2 v)
  have hunion : (⋃ b ∈ (Finset.univ : Finset (SpinConfig ↥S)), E b) = Set.univ := by
    ext σ
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨fun v => σ v.1, fun _ => rfl⟩
  have hsum : (∑ b : SpinConfig ↥S, μ (E b)) = 1 := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun b _ => hmeas b), hunion,
      MeasureTheory.measure_univ]
  have hfin : ∀ b ∈ (Finset.univ : Finset (SpinConfig ↥S)), μ (E b) ≠ ⊤ := fun b _ =>
    MeasureTheory.measure_ne_top μ (E b)
  rw [← ENNReal.toReal_sum hfin, hsum, ENNReal.toReal_one]

/-- Marginalization consistency for `S₁ ⊆ S₂ ⊆ ℤ³` under a probability measure `μ`. -/
private lemma sum_marginal_restrict_eq
    (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [MeasureTheory.IsProbabilityMeasure μ]
    (S₁ S₂ : Finset (ℤ × ℤ × ℤ)) (hsub : S₁ ⊆ S₂) (f : SpinConfig ↥S₁ → ℝ) :
    (∑ τ : SpinConfig ↥S₁, (μ {σ | ∀ u : ↥S₁, σ u.1 = τ u}).toReal * f τ) =
      ∑ τ₂ : SpinConfig ↥S₂,
        (μ {σ | ∀ v : ↥S₂, σ v.1 = τ₂ v}).toReal *
          f (fun u => τ₂ ⟨u.1, hsub u.2⟩) := by
  let rest : SpinConfig ↥S₂ → SpinConfig ↥S₁ := fun τ₂ u => τ₂ ⟨u.1, hsub u.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := rest)
    (t := (Finset.univ : Finset (SpinConfig ↥S₁))) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hpull : (∑ τ₂ ∈ Finset.univ.filter (fun τ₂ => rest τ₂ = τ),
      (μ {σ | ∀ v : ↥S₂, σ v.1 = τ₂ v}).toReal * f (rest τ₂)) =
      (∑ τ₂ ∈ Finset.univ.filter (fun τ₂ => rest τ₂ = τ),
        (μ {σ | ∀ v : ↥S₂, σ v.1 = τ₂ v}).toReal) * f τ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ₂ hτ₂ => ?_
    rw [(Finset.mem_filter.mp hτ₂).2]
  rw [hpull]
  congr 1
  let F : Finset (SpinConfig ↥S₂) := Finset.univ.filter (fun τ₂ => rest τ₂ = τ)
  let E : SpinConfig ↥S₂ → Set ((ℤ × ℤ × ℤ) → Bool) := fun τ₂ => {σ | ∀ v : ↥S₂, σ v.1 = τ₂ v}
  have hmeas : ∀ τ₂ ∈ F, MeasurableSet (E τ₂) := fun τ₂ _ => by
    have hE : E τ₂ = ⋂ v : ↥S₂, (fun σ : (ℤ × ℤ × ℤ) → Bool => σ v.1) ⁻¹' {τ₂ v} := by
      ext σ; simp [E]
    rw [hE]
    exact MeasurableSet.iInter fun v =>
      (measurable_pi_apply v.1) (MeasurableSet.singleton (τ₂ v))
  have hdisj : Set.PairwiseDisjoint (F : Set (SpinConfig ↥S₂)) E := by
    intro a _ b _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro σ h1 h2
    apply hne
    funext v
    exact (h1 v).symm.trans (h2 v)
  have hunion : (⋃ τ₂ ∈ F, E τ₂) = {σ | ∀ u : ↥S₁, σ u.1 = τ u} := by
    ext σ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E, F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨τ₂, hrest, hσ⟩ u
      have := congrFun hrest u
      simpa [rest, this] using hσ ⟨u.1, hsub u.2⟩
    · intro hσ
      refine ⟨fun v => σ v.1, ?_, fun _ => rfl⟩
      funext u
      exact hσ u
  have hsum : (∑ τ₂ ∈ F, μ (E τ₂)) = μ {σ | ∀ u : ↥S₁, σ u.1 = τ u} := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj hmeas, hunion]
  have hfin : ∀ τ₂ ∈ F, μ (E τ₂) ≠ ⊤ := fun τ₂ _ => MeasureTheory.measure_ne_top μ (E τ₂)
  rw [← ENNReal.toReal_sum hfin, hsum]

/-- Discharges `h_obs_dlr` at any center `x ∈ ℤ³` and bounded observable `f` on `cubePts x r_A`:
constructs `f_G` and probability distributions `lam_cyl`, `lam_cube`, `lam_bulk` on `SpinConfig B0`
representing the exact `N`-row stationary cylinder expectation `E_cyl`, the periodic cube
expectation `E_cube`, and the infinite-volume bulk expectation `E_bulk` (via `(I1)` directly, with
no periodic-box exhaustion limit). -/
theorem lemma42_obs_dlr_single_cut_and_gibbs
    (w R : ℕ) (hw : 100 ≤ w) (hR : 3 ≤ R) (β h : ℝ) (hβ : 0 < β)
    {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ)
    (ξ : let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
         letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
         SpinConfig (TorusRow w w R) → ℝ)
    (hC : let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
          letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
          IsConcreteTorusSpectrum w w R β h S lam ξ)
    (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [MeasureTheory.IsProbabilityMeasure μ]
    (x : ℤ × ℤ × ℤ)
    (hGibbs : PieceA.GibbsOnCube μ β h hβ.le x ((9 * w * R) / 20))
    (f : SpinConfig ↥(PieceA.cubePts x ((7 * w * R) / 20)) → ℝ) (B_f : ℝ)
    (hf : ∀ τ, |f τ| ≤ B_f) :
    let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
    letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
    let N : ℕ := w * R
    let M0 := torusBoxModel w w w R hw1 hw1 hw1 hR β h hβ.le
    let P := markovKernelOfPerron (torusTransferMatrix w w R β h) lam ξ
    let π := stationaryLawOfPerron ξ
    let r_A : ℕ := (7 * w * R) / 20
    let r_B : ℕ := (9 * w * R) / 20
    let k_off : ℕ := N - 2 * r_B - 2
    let distNat : ℕ → ℕ → ℕ := fun a b => if b ≤ a then a - b else b - a
    let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
      fun u =>
        (((u.1.1 : ZMod N) - (r_B : ZMod N)),
         ((u.2.1.1 : ZMod N) - (r_B : ZMod N)),
         ((u.2.2.1 : ZMod N) - (r_B : ZMod N)))
    let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
      max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
    let B0 := (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
    let emb_A : ↥(PieceA.cubePts x r_A) → TorusBox w w w R := fun u =>
      (((u.1.1 - x.1 : ℤ) : ZMod N),
       ((u.1.2.1 - x.2.1 : ℤ) : ZMod N),
       ((u.1.2.2 - x.2.2 : ℤ) : ZMod N))
    let emb_A_cyl : ↥(PieceA.cubePts x r_A) → Fin N × TorusRow w w R := fun u =>
      (Fin.ofNat N (k_off + Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ))),
       (((u.1.1 - x.1 : ℤ) : ZMod N), ((u.1.2.1 - x.2.1 : ℤ) : ZMod N)))
    let E_cyl : ℝ :=
      ∑ s : Fin N → SpinConfig (TorusRow w w R),
        (π (s (Fin.ofNat N 0)) *
          ∏ j : Fin (N - 1), P (s (Fin.ofNat N j.1)) (s (Fin.ofNat N (j.1 + 1)))) *
        f (fun u => s (emb_A_cyl u).1 (emb_A_cyl u).2)
    let E_cube : ℝ := M0.expect (fun σ => f (fun u => σ (emb_A u)))
    let E_bulk : ℝ :=
      ∑ τ : SpinConfig ↥(PieceA.cubePts x r_A),
        (μ {σ | ∀ u : ↥(PieceA.cubePts x r_A), σ u.1 = τ u}).toReal * f τ
    ∃ (f_G : SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) → ℝ)
      (lam_cyl lam_cube lam_bulk : SpinConfig B0 → ℝ),
      (∀ τ, |f_G τ| ≤ B_f) ∧
      (∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) → f_G τ₁ = f_G τ₂) ∧
      (∀ j, 0 ≤ lam_cyl j) ∧ (∑ j : SpinConfig B0, lam_cyl j) = 1 ∧
      (∀ j, 0 ≤ lam_cube j) ∧ (∑ j : SpinConfig B0, lam_cube j) = 1 ∧
      (∀ j, 0 ≤ lam_bulk j) ∧ (∑ j : SpinConfig B0, lam_bulk j) = 1 ∧
      E_cyl = ∑ j : SpinConfig B0, lam_cyl j *
        M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) ∧
      E_cube = ∑ j : SpinConfig B0, lam_cube j *
        M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) ∧
      E_bulk = ∑ j : SpinConfig B0, lam_bulk j *
        M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) := by
  let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
  have : NeZero (w * R) := neZero_mul_of_ge hw1 hR
  dsimp only
  let N : ℕ := w * R
  let M0 := torusBoxModel w w w R hw1 hw1 hw1 hR β h hβ.le
  let P := markovKernelOfPerron (torusTransferMatrix w w R β h) lam ξ
  let π := stationaryLawOfPerron ξ
  let r_A : ℕ := (7 * w * R) / 20
  let r_B : ℕ := (9 * w * R) / 20
  let k_off : ℕ := N - 2 * r_B - 2
  let distNat : ℕ → ℕ → ℕ := fun a b => if b ≤ a then a - b else b - a
  let Vfree := Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)
  let emb0 : Vfree → TorusBox w w w R := fun u =>
    (((u.1.1 : ZMod N) - (r_B : ZMod N)),
     ((u.2.1.1 : ZMod N) - (r_B : ZMod N)),
     ((u.2.2.1 : ZMod N) - (r_B : ZMod N)))
  let centerDist : Vfree → ℕ := fun u =>
    max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
  let B0 := (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
  have hN_ge : 300 ≤ N := Nat.mul_le_mul hw hR
  have hrA_lt_rB : r_A < r_B := by
    have : 7 * w * R = 7 * N := by dsimp only [N]; ring
    have : 9 * w * R = 9 * N := by dsimp only [N]; ring
    dsimp only [r_A, r_B]; omega
  have hrB_pos : 1 ≤ r_B := by
    have : 9 * w * R = 9 * N := by dsimp only [N]; ring
    dsimp only [r_B]; omega
  have h2rB_lt : 2 * r_B < N := by
    have : 9 * w * R = 9 * N := by dsimp only [N]; ring
    dsimp only [r_B]; omega
  -- Inclusion `cubePts x r_A ⊆ cubeInt x r_B` and `cubePts x r_A ⊆ cubePts x r_B`
  have hsub_int : PieceA.cubePts x r_A ⊆ PieceA.cubeInt x r_B := by
    intro y hy
    simp only [PieceA.cubePts, PieceA.cubeInt, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hy ⊢
    rcases hy with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      ⟨abs_lt.mpr ⟨by omega, by omega⟩, abs_lt.mpr ⟨by omega, by omega⟩,
       abs_lt.mpr ⟨by omega, by omega⟩⟩⟩
  have hsub_pts : PieceA.cubePts x r_A ⊆ PieceA.cubePts x r_B :=
    hsub_int.trans (Finset.filter_subset _ _)
  -- Map `cubePts x r_A → Vfree` via `PieceA.cubeEquiv x r_B`
  let eqA : ↥(PieceA.cubePts x r_B) ≃ Vfree := PieceA.cubeEquiv x r_B
  let toBox : ↥(PieceA.cubePts x r_A) → Vfree := fun u => eqA ⟨u.1, hsub_pts u.2⟩
  have htoBox_coords : ∀ u : ↥(PieceA.cubePts x r_A),
      (toBox u).1.1 = Int.toNat (u.1.1 - x.1 + (r_B : ℤ)) ∧
      (toBox u).2.1.1 = Int.toNat (u.1.2.1 - x.2.1 + (r_B : ℤ)) ∧
      (toBox u).2.2.1 = Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ)) := fun _ => ⟨rfl, rfl, rfl⟩
  have htoBox_dist : ∀ u : ↥(PieceA.cubePts x r_A), centerDist (toBox u) ≤ r_A := by
    intro u
    have hu := u.2
    simp only [PieceA.cubePts, Finset.mem_product, Finset.mem_Icc] at hu
    rcases hu with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
    dsimp only [centerDist, distNat]
    have h1 := (htoBox_coords u).1
    have h2 := (htoBox_coords u).2.1
    have h3 := (htoBox_coords u).2.2
    rw [h1, h2, h3]
    have ht1 : ((Int.toNat (u.1.1 - x.1 + (r_B : ℤ)) : ℕ) : ℤ) = u.1.1 - x.1 + (r_B : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    have ht2 : ((Int.toNat (u.1.2.1 - x.2.1 + (r_B : ℤ)) : ℕ) : ℤ) = u.1.2.1 - x.2.1 + (r_B : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    have ht3 : ((Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ)) : ℕ) : ℤ) = u.1.2.2 - x.2.2 + (r_B : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    rw [max_le_iff, max_le_iff]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega
  have htoBox_emb0 : ∀ u : ↥(PieceA.cubePts x r_A),
      emb0 (toBox u) =
        (((u.1.1 - x.1 : ℤ) : ZMod N),
         ((u.1.2.1 - x.2.1 : ℤ) : ZMod N),
         ((u.1.2.2 - x.2.2 : ℤ) : ZMod N)) := by
    intro u
    have hu := u.2
    simp only [PieceA.cubePts, Finset.mem_product, Finset.mem_Icc] at hu
    rcases hu with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
    have hcast : ∀ a : ℤ, 0 ≤ a + (r_B : ℤ) →
        (((Int.toNat (a + (r_B : ℤ)) : ℕ) : ZMod N) - (r_B : ZMod N)) = (a : ZMod N) := by
      intro a ha
      have hnat : ((Int.toNat (a + (r_B : ℤ)) : ℕ) : ℤ) = a + (r_B : ℤ) := Int.toNat_of_nonneg ha
      have hzm : (((Int.toNat (a + (r_B : ℤ)) : ℕ) : ZMod N)) =
          ((a + (r_B : ℤ) : ℤ) : ZMod N) := by
        rw [← hnat]; push_cast; rfl
      rw [hzm]; push_cast; ring
    dsimp only [emb0]
    rw [(htoBox_coords u).1, (htoBox_coords u).2.1, (htoBox_coords u).2.2]
    exact Prod.ext (hcast _ (by omega)) (Prod.ext (hcast _ (by omega)) (hcast _ (by omega)))
  -- Define `f_G` on `Vfree`
  let f_G : SpinConfig Vfree → ℝ := fun τ => f (fun u => τ (toBox u))
  have hfG_bd : ∀ τ, |f_G τ| ≤ B_f := fun τ => hf (fun u => τ (toBox u))
  have hfG_loc_rA : ∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) → f_G τ₁ = f_G τ₂ := by
    intro τ₁ τ₂ hτ
    refine congrArg f (funext fun u => hτ (toBox u) (htoBox_dist u))
  have hfG_loc_rB : ∀ τ₁ τ₂, (∀ u, centerDist u < r_B → τ₁ u = τ₂ u) → f_G τ₁ = f_G τ₂ := by
    intro τ₁ τ₂ hτ
    exact hfG_loc_rA τ₁ τ₂ fun u hu => hτ u (lt_of_le_of_lt hu hrA_lt_rB)
  -- Step 1: `lam_cyl` and `lam_cube` from `torus_single_cut_cylinder_and_cube_boundary_average_proof`
  rcases torus_single_cut_cylinder_and_cube_boundary_average_proof w R hw hR β h hβ S lam ξ hC with
    ⟨lam_cyl, lam_cube, hcyl_nn, hcyl_sum, hcube_nn, hcube_sum, havg⟩
  rcases havg f_G hfG_loc_rB with ⟨hEcyl_raw, hEcube_raw⟩
  have hEcyl :
      (∑ s : Fin N → SpinConfig (TorusRow w w R),
        (π (s (Fin.ofNat N 0)) *
          ∏ j : Fin (N - 1), P (s (Fin.ofNat N j.1)) (s (Fin.ofNat N (j.1 + 1)))) *
        f (fun u => s (Fin.ofNat N (k_off + Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ))))
          (((u.1.1 - x.1 : ℤ) : ZMod N), ((u.1.2.1 - x.2.1 : ℤ) : ZMod N)))) =
      ∑ j : SpinConfig B0, lam_cyl j *
        M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) := by
    refine Eq.trans ?_ hEcyl_raw
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    refine congrArg f (funext fun u => ?_)
    have he := htoBox_emb0 u
    have h1 : ((toBox u).1.1 : ZMod N) - (r_B : ZMod N) = ((u.1.1 - x.1 : ℤ) : ZMod N) :=
      congrArg Prod.fst he
    have h2 : ((toBox u).2.1.1 : ZMod N) - (r_B : ZMod N) = ((u.1.2.1 - x.2.1 : ℤ) : ZMod N) :=
      congrArg (fun p => p.2.1) he
    have h3 : (toBox u).2.2.1 = Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ)) := (htoBox_coords u).2.2
    dsimp only
    rw [← h1, ← h2, ← h3]
  have hEcube :
      M0.expect (fun σ => f (fun u => σ
        (((u.1.1 - x.1 : ℤ) : ZMod N),
         ((u.1.2.1 - x.2.1 : ℤ) : ZMod N),
         ((u.1.2.2 - x.2.2 : ℤ) : ZMod N)))) =
      ∑ j : SpinConfig B0, lam_cube j *
        M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) := by
    refine Eq.trans ?_ hEcube_raw
    refine congrArg M0.expect (funext fun σ => ?_)
    refine congrArg f (funext fun u => ?_)
    dsimp only
    rw [← htoBox_emb0 u]
  -- Step 2: `lam_bulk` directly from bulk-match bridge Clause 3 + `torus_box_cube_to_free_cube_local_spec_iso_proof`
  let f_int : SpinConfig ↥(PieceA.cubeInt x r_B) → ℝ :=
    fun τ_int => f (fun u => τ_int ⟨u.1, hsub_int u.2⟩)
  have hEbulk_int :
      (∑ τ : SpinConfig ↥(PieceA.cubePts x r_A),
        (μ {σ | ∀ u : ↥(PieceA.cubePts x r_A), σ u.1 = τ u}).toReal * f τ) =
      ∑ τ_int : SpinConfig ↥(PieceA.cubeInt x r_B),
        (μ {σ | ∀ v : ↥(PieceA.cubeInt x r_B), σ v.1 = τ_int v}).toReal * f_int τ_int :=
    sum_marginal_restrict_eq μ (PieceA.cubePts x r_A) (PieceA.cubeInt x r_B) hsub_int f
  have hPieceA3 := (sec4_z3_bulk_match_and_gibbs_cylinder_average_proof μ).2.2.2
    β h hβ.le x r_B hrB_pos hGibbs f_int
  -- Build free cube `M_free` on `Vfree` and its local-spec isomorphism to `M0` at `c = (0, 0, 0)`
  rcases (free_cube_ising_model_exists_and_unique_proof r_B β h hβ.le).1 with
    ⟨M_free, hMfree_J, hMfree_h⟩
  rcases (free_cube_ising_model_exists_and_unique_proof r_B β h hβ.le).2.1 with
    ⟨hFree_disj, hFree_union, hFree_sep_fn⟩
  have hFree_sep := (hFree_sep_fn M_free hMfree_J hMfree_h).1
  let c0 : TorusBox w w w R := (0, 0, 0)
  have hIso := torus_box_cube_to_free_cube_local_spec_iso_proof
    w w w R hw1 hw1 hw1 hR β h hβ.le r_B hrB_pos h2rB_lt h2rB_lt h2rB_lt c0 M_free hMfree_J hMfree_h
  rcases hIso with ⟨hIso_disj, hIso_sep, eInt, eBd, heInt_symm, heBd_symm, hJ_in, hJ_bd, hh_in, _, _⟩
  let FreeInt : Finset Vfree := Finset.univ.filter (fun u =>
    0 < u.1.1 ∧ u.1.1 < 2 * r_B ∧ 0 < u.2.1.1 ∧ u.2.1.1 < 2 * r_B ∧
    0 < u.2.2.1 ∧ u.2.2.1 < 2 * r_B)
  let FreeBd : Finset Vfree := Finset.univ.filter (fun u =>
    u.1.1 = 0 ∨ u.1.1 = 2 * r_B ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * r_B ∨
    u.2.2.1 = 0 ∨ u.2.2.1 = 2 * r_B)
  have hFreeBd_eq : FreeBd = Finset.univ.filter (fun u : Vfree => centerDist u = r_B) := by
    ext u
    simp only [FreeBd, Finset.mem_filter, Finset.mem_univ, true_and, centerDist, distNat]
    have h1 : u.1.1 < 2 * r_B + 1 := u.1.2
    have h2 : u.2.1.1 < 2 * r_B + 1 := u.2.1.2
    have h3 : u.2.2.1 < 2 * r_B + 1 := u.2.2.2
    split_ifs <;> omega
  have hFreeInt_eq : FreeInt = Finset.univ.filter (fun u : Vfree => centerDist u < r_B) := by
    ext u
    simp only [FreeInt, Finset.mem_filter, Finset.mem_univ, true_and, centerDist, distNat]
    have h1 : u.1.1 < 2 * r_B + 1 := u.1.2
    have h2 : u.2.1.1 < 2 * r_B + 1 := u.2.1.2
    have h3 : u.2.2.1 < 2 * r_B + 1 := u.2.2.2
    split_ifs <;> omega
  have hemb_c0 : ∀ u : Vfree,
      (c0.1 + (u.1.1 : ZMod N) - (r_B : ZMod N),
       c0.2.1 + (u.2.1.1 : ZMod N) - (r_B : ZMod N),
       c0.2.2 + (u.2.2.1 : ZMod N) - (r_B : ZMod N)) = emb0 u := fun u => by
    simp [c0, emb0]
  -- Show `Bd_c = B0`
  let Int_c : Finset (TorusBox w w w R) :=
    Finset.univ.filter (fun y =>
      min (y.1 - c0.1).val (c0.1 - y.1).val < r_B ∧
      min (y.2.1 - c0.2.1).val (c0.2.1 - y.2.1).val < r_B ∧
      min (y.2.2 - c0.2.2).val (c0.2.2 - y.2.2).val < r_B)
  let Bd_c : Finset (TorusBox w w w R) :=
    Finset.univ.filter (fun y =>
      min (y.1 - c0.1).val (c0.1 - y.1).val ≤ r_B ∧
      min (y.2.1 - c0.2.1).val (c0.2.1 - y.2.1).val ≤ r_B ∧
      min (y.2.2 - c0.2.2).val (c0.2.2 - y.2.2).val ≤ r_B ∧
      ¬(min (y.1 - c0.1).val (c0.1 - y.1).val < r_B ∧
        min (y.2.1 - c0.2.1).val (c0.2.1 - y.2.1).val < r_B ∧
        min (y.2.2 - c0.2.2).val (c0.2.2 - y.2.2).val < r_B))
  have hBdc_eq_B0 : Bd_c = B0 := by
    ext y
    constructor
    · intro hy
      let u := eBd ⟨y, hy⟩
      have hu_emb : emb0 u.1 = y := by
        have h1 := heBd_symm u
        dsimp only at h1
        rw [hemb_c0 u.1] at h1
        have h2 : eBd.symm u = ⟨y, hy⟩ := eBd.symm_apply_apply ⟨y, hy⟩
        rw [h2] at h1
        exact h1.symm
      refine Finset.mem_image.mpr ⟨u.1, ?_, hu_emb⟩
      rw [← hFreeBd_eq]
      exact u.2
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      have hu_fb : u ∈ FreeBd := by rw [hFreeBd_eq]; exact hu
      have h1 := heBd_symm ⟨u, hu_fb⟩
      dsimp only at h1
      rw [hemb_c0 u] at h1
      rw [← h1]
      exact (eBd.symm ⟨u, hu_fb⟩).2
  -- Bijection `↥(PieceA.cubeFaces x r_B) ≃ ↥B0` via `PieceA.cubeEquiv x r_B` and `eBd.symm`
  have hFace_iff : ∀ v : ↥(PieceA.cubePts x r_B),
      v.1 ∈ PieceA.cubeFaces x r_B ↔ eqA v ∈ FreeBd := by
    intro v
    have h1 := PieceA.mem_cubeFaces_iff x r_B v
    simp only [FreeBd, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h1
  let eFaceFree : ↥(PieceA.cubeFaces x r_B) ≃ ↥FreeBd :=
    { toFun := fun v =>
        ⟨eqA ⟨v.1, Finset.mem_of_mem_filter v.1 v.2⟩,
          (hFace_iff ⟨v.1, Finset.mem_of_mem_filter v.1 v.2⟩).mp v.2⟩
      invFun := fun u =>
        ⟨(eqA.symm u.1).1, (hFace_iff (eqA.symm u.1)).mpr (by simp [u.2])⟩
      left_inv := fun v => Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val (eqA.symm_apply_apply ⟨v.1, Finset.mem_of_mem_filter v.1 v.2⟩))
      right_inv := fun u => Subtype.ext (eqA.apply_symm_apply u.1) }
  let eBdcB0 : ↥Bd_c ≃ ↥B0 := Equiv.subtypeEquivRight (fun y => by rw [hBdc_eq_B0])
  let eFaceB0 : ↥(PieceA.cubeFaces x r_B) ≃ ↥B0 := (eFaceFree.trans eBd.symm).trans eBdcB0
  let bOfJ : SpinConfig B0 → SpinConfig ↥(PieceA.cubeFaces x r_B) := fun j v => j (eFaceB0 v)
  let bEquiv : SpinConfig B0 ≃ SpinConfig ↥(PieceA.cubeFaces x r_B) :=
    { toFun := bOfJ
      invFun := fun b v => b (eFaceB0.symm v)
      left_inv := fun j => funext fun v => by simp [bOfJ]
      right_inv := fun b => funext fun v => by simp [bOfJ] }
  let lam_bulk : SpinConfig B0 → ℝ := fun j =>
    (μ {σ | ∀ v : ↥(PieceA.cubeFaces x r_B), σ v.1 = bOfJ j v}).toReal
  have hbulk_nn : ∀ j, 0 ≤ lam_bulk j := fun _ => ENNReal.toReal_nonneg
  have hbulk_sum : (∑ j : SpinConfig B0, lam_bulk j) = 1 := by
    have hcomp : (∑ j : SpinConfig B0, lam_bulk j) =
        ∑ b : SpinConfig ↥(PieceA.cubeFaces x r_B),
          (μ {σ | ∀ v : ↥(PieceA.cubeFaces x r_B), σ v.1 = b v}).toReal := by
      exact Equiv.sum_comp bEquiv (fun b =>
        (μ {σ | ∀ v : ↥(PieceA.cubeFaces x r_B), σ v.1 = b v}).toReal)
    rw [hcomp]
    exact sum_marginal_toReal_eq_one μ (PieceA.cubeFaces x r_B)
  -- Pointwise equality of conditional expectations: `freeCubeModel x r_B` = `M_free` = `M0`
  have hcond_eq : ∀ j : SpinConfig B0,
      (PieceA.freeCubeModel x r_B β h hβ.le).condExpect
        (PieceA.cubeFaces_sub x r_B) (PieceA.facePin x r_B (bOfJ j))
        (fun τ => f_int (PieceA.intRestrict x r_B τ)) =
      M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) := by
    intro j
    -- (a) `freeCubeModel x r_B` ↔ `M_free` via `PieceD.condExpect_equiv_global`
    have hJ_free_eq : ∀ u v : ↥(PieceA.cubePts x r_B),
        M_free.J (eqA u) (eqA v) = (PieceA.freeCubeModel x r_B β h hβ.le).J u v := by
      intro u v
      rw [hMfree_J (eqA u) (eqA v)]
      exact (PieceA.freeCubeModel_J_eq x r_B β h hβ.le u v).symm
    have hH_free_eq : ∀ u : ↥(PieceA.cubePts x r_B),
        M_free.h (eqA u) = (PieceA.freeCubeModel x r_B β h hβ.le).h u := fun u => hMfree_h (eqA u)
    have hS_free : ∀ w : Vfree, w ∈ FreeBd ↔ eqA.symm w ∈ PieceA.cubeFaces_sub x r_B := by
      intro w
      simp only [PieceA.cubeFaces_sub, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hFace_iff (eqA.symm w), eqA.apply_symm_apply w]
    let b_free : SpinConfig FreeBd := fun u => j (eBdcB0 (eBd.symm u))
    have hglob := condExpect_equiv_global
      (PieceA.freeCubeModel x r_B β h hβ.le) M_free eqA hJ_free_eq hH_free_eq
      (PieceA.cubeFaces_sub x r_B) FreeBd hS_free b_free f_G
    have hpin_eq : (fun v : ↥(PieceA.cubeFaces_sub x r_B) =>
        b_free ⟨eqA v.1, (hS_free (eqA v.1)).mpr (by simp [v.2])⟩) =
        PieceA.facePin x r_B (bOfJ j) := by
      funext v
      dsimp only [b_free, PieceA.facePin, bOfJ, eFaceB0, Equiv.trans_apply, eFaceFree,
        Equiv.coe_fn_mk]
    have hf_glob_eq : (fun τ : SpinConfig ↥(PieceA.cubePts x r_B) =>
        f_G (fun w => τ (eqA.symm w))) =
        (fun τ => f_int (PieceA.intRestrict x r_B τ)) := by
      funext τ
      dsimp only [f_G, f_int, PieceA.intRestrict, toBox]
      refine congrArg f (funext fun u => ?_)
      have hsym : eqA.symm (eqA ⟨u.1, hsub_pts u.2⟩) = ⟨u.1, hsub_pts u.2⟩ :=
        eqA.symm_apply_apply _
      rw [hsym]
    rw [← hf_glob_eq, ← hpin_eq, hglob]
    -- (b) `M_free` on `(FreeInt, FreeBd)` ↔ `M0` on `(Int_c, Bd_c)` via `condExpect_local_spec_reindex`
    let f_loc_free : SpinConfig FreeInt → ℝ := fun τ =>
      f (fun u => τ ⟨toBox u, by
        rw [hFreeInt_eq, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, lt_of_le_of_lt (htoBox_dist u) hrA_lt_rB⟩⟩)
    let f_loc_M0 : SpinConfig Int_c → ℝ := fun τ =>
      f_loc_free (fun u => τ (eInt.symm u))
    have hf_Mfree : ∀ τ : SpinConfig Vfree, f_G τ = f_loc_free (fun v => τ v.1) := fun _ => rfl
    have hf_M0 : ∀ σ : SpinConfig (TorusBox w w w R),
        f_G (fun u => σ (emb0 u)) = f_loc_M0 (fun v => σ v.1) := by
      intro σ
      dsimp only [f_G, f_loc_M0, f_loc_free]
      refine congrArg f (funext fun u => ?_)
      have h1 := heInt_symm ⟨toBox u, by
        show toBox u ∈ FreeInt
        rw [hFreeInt_eq, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, lt_of_le_of_lt (htoBox_dist u) hrA_lt_rB⟩⟩
      dsimp only at h1
      rw [hemb_c0 (toBox u)] at h1
      exact congrArg σ h1.symm
    let b_Bdc : SpinConfig Bd_c := fun y => j (eBdcB0 y)
    have hreidx := condExpect_local_spec_reindex
      M0 M_free Int_c Bd_c FreeInt FreeBd hIso_disj hFree_disj hIso_sep hFree_sep
      eInt eBd hJ_in hJ_bd hh_in b_Bdc b_free
      (fun y => by dsimp only [b_Bdc, b_free]; simp)
      (fun σ => f_G (fun u => σ (emb0 u))) f_G f_loc_M0 f_loc_free
      hf_M0 hf_Mfree (fun τ => by
        dsimp only [f_loc_M0, f_loc_free]
        refine congrArg f (funext fun u => by simp))
    rw [← hreidx]
    -- (c) Transport `Bd_c` to `B0` along `hBdc_eq_B0 : Bd_c = B0`
    have hcast_cond : M0.condExpect Bd_c b_Bdc (fun σ => f_G (fun u => σ (emb0 u))) =
        M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) := by
      unfold FiniteIsingModel.condExpect
      have hpins : pinConfigs Bd_c b_Bdc = pinConfigs B0 j := by
        ext σ
        simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hσ v
          have hv : v.1 ∈ Bd_c := by rw [hBdc_eq_B0]; exact v.2
          exact hσ ⟨v.1, hv⟩
        · intro hσ v
          have hv : v.1 ∈ B0 := by rw [← hBdc_eq_B0]; exact v.2
          exact hσ ⟨v.1, hv⟩
      rw [hpins]
    exact hcast_cond
  have hEbulk :
      (∑ τ : SpinConfig ↥(PieceA.cubePts x r_A),
        (μ {σ | ∀ u : ↥(PieceA.cubePts x r_A), σ u.1 = τ u}).toReal * f τ) =
      ∑ j : SpinConfig B0, lam_bulk j *
        M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) := by
    rw [hEbulk_int]
    refine Eq.trans hPieceA3 ?_
    change (∑ b : SpinConfig ↥(PieceA.cubeFaces x r_B),
      (μ {σ | ∀ v : ↥(PieceA.cubeFaces x r_B), σ v.1 = b v}).toReal *
        (PieceA.freeCubeModel x r_B β h hβ.le).condExpect
          (PieceA.cubeFaces_sub x r_B) (PieceA.facePin x r_B b)
          (fun τ => f_int (PieceA.intRestrict x r_B τ))) = _
    rw [← Equiv.sum_comp bEquiv]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [bEquiv, Equiv.coe_fn_mk, lam_bulk]
    rw [hcond_eq j]
  exact ⟨f_G, lam_cyl, lam_cube, lam_bulk, hfG_bd, hfG_loc_rA,
    hcyl_nn, hcyl_sum, hcube_nn, hcube_sum, hbulk_nn, hbulk_sum,
    hEcyl, hEcube, hEbulk⟩

end PieceD

end IsingStableParticles.Proofs
