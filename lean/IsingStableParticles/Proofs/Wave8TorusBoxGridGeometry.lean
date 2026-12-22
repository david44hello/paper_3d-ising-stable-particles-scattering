-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.Wave6LocalDiagSamplingAndMainV2

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-!
# (`#106`): Concrete 3D `TorusBox` Two-Midpoint Grid Partition & `#91` Geometry Discharge

This file proves `#106` (`sec4_torus_box_concrete_grid_partition_and_diag_bridge`, Section 4.2):

1. **Concrete 3D `TorusBox` grid partitions & embedded cubes (`Clause 1`, standalone):**
 For any `w1, w2, t, R, lw` with `1 ≤ w1, 1 ≤ w2, 1 ≤ t, 3 ≤ R, 16 ≤ lw, lw ≤ w1, lw ≤ w2,
 2 * lw ≤ t`, constructs:
 - The concrete `R × R` unit-square partition `A_pat : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R)`
 of `A = torusBoxRow0 w1 w2 t R` via `(x.1.val / R, x.2.1.val / R)` (`p = w1 * w2 ≤ 4 w²` when
 `w1, w2 ≤ 2 w`);
 - The concrete two-layer `R × R` unit-square partition
 `L_pat : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R)` of
 `L = torusBoxMidLayers w1 w2 t R (R * lw)` (`q = 2 w1 w2 ≤ 8 w²` when `w1, w2 ≤ 2 w`);
 - Concrete embedded `ℓ∞` torus cubes `(Int_L b, S_L b)` of lattice radius `r_L = (lw * R) / 8`
 around each `L_pat b` corner (disjoint from both `A` and `B = torusBoxRowAt ... (R * lw)` with
 exact `torusBoxModel.J x y = 0` separation across `S_L b`);
 - Concrete embedded `ℓ∞` torus cubes `(Int_s a, S_s a)` of lattice radius `r_s = 4 * R` around
 each `A_pat a` corner (disjoint from `L`, separating `Int_s a` in both `torusBoxModel` and
 every `pinnedPrefixModel Mbox C τ` since prefix pinning only zeroes incident edges).

2. **Direct geometry-free discharge of `#91`'s global two-row diagonal bound (`Clause 2`):**
 Feeds these concrete `(A_pat, L_pat, Int_L, S_L, Int_s, S_s)` directly into `#91`
 (`sec4_local_patch_dlr_to_finite_box_4_2_diagonal_proof`), deriving the exact `hfinite_box_4_2`
 global diagonal hypothesis of `#64`/`#90`/`#93`/`#103` from ONLY the unpinned bulk boundary
 match on the explicit `r_L`-cubes and the fixed-pin small-cube probability ratio `M_bd ≥ 1` on
 the explicit `4R`-cubes (eliminating all existential `TorusBox` partition and separator Finset
 hypotheses).
-/

private lemma zmod_add_one_val_le {N : ℕ} [NeZero N] (x : ZMod N) :
    (x + 1).val ≤ x.val + 1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : (x + 1).val = (x.val + (1 : ZMod N).val) % N := ZMod.val_add x 1
  have h1val : (1 : ZMod N).val ≤ 1 := by
    by_cases hN1 : N = 1
    · subst hN1; have := ZMod.val_lt (1 : ZMod 1); omega
    · rw [ZMod.val_one'' hN1]
  rw [h1]
  exact le_trans (Nat.mod_le _ _) (Nat.add_le_add_left h1val x.val)

private lemma zmod_neg_sub_one_val_le {N : ℕ} [NeZero N] (x : ZMod N) (hx : (-x).val ≠ 0) :
    (-(x + 1)).val ≤ (-x).val := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hpos : 1 ≤ (-x).val := Nat.pos_of_ne_zero hx
  have hlt : (-x).val < N := ZMod.val_lt (-x)
  have heq : -(x + 1) = (((-x).val - 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub hpos, ZMod.natCast_zmod_val, Nat.cast_one]
    ring
  rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma zmodDist_add_one_le {N : ℕ} [NeZero N] (a b : ZMod N) :
    min ((a + 1) - b).val (b - (a + 1)).val ≤ min (a - b).val (b - a).val + 1 := by
  let x : ZMod N := a - b
  have hx1 : (a + 1) - b = x + 1 := by dsimp only [x]; ring
  have hx2 : b - (a + 1) = -(x + 1) := by dsimp only [x]; ring
  have hx3 : b - a = -x := by dsimp only [x]; ring
  rw [hx1, hx2, hx3]
  by_cases hcmp : x.val ≤ (-x).val
  · rw [min_eq_left hcmp]
    exact le_trans (min_le_left _ _) (zmod_add_one_val_le x)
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
    · exact le_trans (min_le_right _ _) (le_trans (zmod_neg_sub_one_val_le x hx0) (Nat.le_succ _))

private lemma zmodDist_le_add_one {N : ℕ} [NeZero N] (a b : ZMod N) :
    min (a - b).val (b - a).val ≤ min ((a + 1) - b).val (b - (a + 1)).val + 1 := by
  have h := zmodDist_add_one_le (b) (a + 1)
  have h1 : (b + 1) - (a + 1) = b - a := by ring
  have h2 : (a + 1) - (b + 1) = a - b := by ring
  rw [h1, h2, min_comm (b - a).val (a - b).val, min_comm (b - (a + 1)).val ((a + 1) - b).val] at h
  exact h

private lemma zmodDist_nat_le_sub {N : ℕ} [NeZero N] {u v : ℕ} (huv : u ≤ v) (hv : v < N) :
    min ((v : ZMod N) - (u : ZMod N)).val ((u : ZMod N) - (v : ZMod N)).val ≤ v - u := by
  have hlt : v - u < N := lt_of_le_of_lt (Nat.sub_le v u) hv
  have hsub : ((v : ZMod N) - (u : ZMod N)).val = v - u := by
    rw [← Nat.cast_sub huv, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact le_trans (min_le_left _ _) hsub.le

private lemma zmodDist_nat_ge_of_lt {N : ℕ} [NeZero N] {u v d : ℕ}
    (huv : u < v) (hv : v < N) (h1 : d < v - u) (h2 : d < N - (v - u)) :
    d < min ((v : ZMod N) - (u : ZMod N)).val ((u : ZMod N) - (v : ZMod N)).val := by
  have hlt1 : v - u < N := lt_of_le_of_lt (Nat.sub_le v u) hv
  have hvu : ((v : ZMod N) - (u : ZMod N)).val = v - u := by
    rw [← Nat.cast_sub huv.le, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
  have huv_eq : ((u : ZMod N) - (v : ZMod N)) = ((N - (v - u) : ℕ) : ZMod N) := by
    have hle : v - u ≤ N := hlt1.le
    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, Nat.cast_sub huv.le]
    ring
  have huv_val : ((u : ZMod N) - (v : ZMod N)).val = N - (v - u) := by
    have hlt2 : N - (v - u) < N := Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N)) (Nat.sub_pos_of_lt huv)
    rw [huv_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]
  rw [hvu, huv_val]
  exact lt_min h1 h2

private lemma torusBox_cube_boundary_separates
    (w1 w2 t R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R)
    [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)]
    (β h : ℝ) (hβ : 0 ≤ β)
    (c : TorusBox w1 w2 t R) (rad : ℕ) :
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
      intro hle
      apply hy
      by_cases hlt : min (y.1 - c.1).val (c.1 - y.1).val < rad ∧
          min (y.2.1 - c.2.1).val (c.2.1 - y.2.1).val < rad ∧
          min (y.2.2 - c.2.2).val (c.2.2 - y.2.2).val < rad
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hle.1, hle.2.1, hle.2.2, hlt⟩)
    have hne1 : y ≠ (x.1 + 1, x.2.1, x.2.2) := by
      intro heq; apply hnotle; rw [heq]
      exact ⟨le_trans (zmodDist_add_one_le x.1 c.1) hx.1, hx.2.1.le, hx.2.2.le⟩
    have hne2 : x ≠ (y.1 + 1, y.2.1, y.2.2) := by
      intro heq; apply hnotle
      rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨le_trans (zmodDist_le_add_one y1 c.1) hx.1, hx.2.1.le, hx.2.2.le⟩
    have hne3 : y ≠ (x.1, x.2.1 + 1, x.2.2) := by
      intro heq; apply hnotle; rw [heq]
      exact ⟨hx.1.le, le_trans (zmodDist_add_one_le x.2.1 c.2.1) hx.2.1, hx.2.2.le⟩
    have hne4 : x ≠ (y.1, y.2.1 + 1, y.2.2) := by
      intro heq; apply hnotle
      rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨hx.1.le, le_trans (zmodDist_le_add_one y2 c.2.1) hx.2.1, hx.2.2.le⟩
    have hne5 : y ≠ (x.1, x.2.1, x.2.2 + 1) := by
      intro heq; apply hnotle; rw [heq]
      exact ⟨hx.1.le, hx.2.1.le, le_trans (zmodDist_add_one_le x.2.2 c.2.2) hx.2.2⟩
    have hne6 : x ≠ (y.1, y.2.1, y.2.2 + 1) := by
      intro heq; apply hnotle
      rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨hx.1.le, hx.2.1.le, le_trans (zmodDist_le_add_one y3 c.2.2) hx.2.2⟩
    simp [torusBoxModel, hne1, hne2, hne3, hne4, hne5, hne6]

private lemma pinnedPrefixModel_J_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (C : Finset V) (τ : SpinConfig C) {x y : V}
    (hJ : M.J x y = 0) : (pinnedPrefixModel M C τ).J x y = 0 := by
  simp [pinnedPrefixModel, hJ]

private lemma concrete_torus_box_grid_geometry
    (w1 w2 t R lw : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R)
    (hlw : 16 ≤ lw) (_hw1_ge : lw ≤ w1) (_hw2_ge : lw ≤ w2) (ht_ge : 2 * lw ≤ t)
    [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)]
    (β h : ℝ) (hβ : 0 ≤ β) :
    let Mbox := torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ
    let A := torusBoxRow0 w1 w2 t R
    let L := torusBoxMidLayers w1 w2 t R (R * lw)
    let B := torusBoxRowAt w1 w2 t R (R * lw)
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
    1 ≤ w1 * w2 ∧
    (∀ a₁ a₂ : Fin (w1 * w2), a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) ∧
    Finset.univ.biUnion A_pat = A ∧
    (∀ b₁ b₂ : Fin (2 * (w1 * w2)), b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
    Finset.univ.biUnion L_pat = L ∧
    (∀ b : Fin (2 * (w1 * w2)),
      L_pat b ⊆ Int_L b ∧ Disjoint (Int_L b) (S_L b) ∧
      Disjoint (Int_L b) A ∧ Disjoint (S_L b) A ∧
      Disjoint (Int_L b) B ∧ Disjoint (S_L b) B ∧
      ∀ x ∈ Int_L b, ∀ y : TorusBox w1 w2 t R, y ∉ Int_L b ∪ S_L b → Mbox.J x y = 0) ∧
    (∀ a : Fin (w1 * w2),
      A_pat a ⊆ Int_s a ∧ Disjoint (Int_s a) (S_s a) ∧
      Disjoint (Int_s a) L ∧ Disjoint (S_s a) L ∧
      (∀ x ∈ Int_s a, ∀ y : TorusBox w1 w2 t R, y ∉ Int_s a ∪ S_s a → Mbox.J x y = 0) ∧
      ∀ (C : Finset (TorusBox w1 w2 t R)) (τ : SpinConfig C),
        ∀ x ∈ Int_s a, ∀ y : TorusBox w1 w2 t R, y ∉ Int_s a ∪ S_s a →
          (pinnedPrefixModel Mbox C τ).J x y = 0) := by
  have hR_pos : 0 < R := by omega
  have hRlw_eq : R * lw = lw * R := Nat.mul_comm R lw
  have hlwR_ge : 16 * R ≤ R * lw := by nlinarith
  have htR_ge : 2 * (R * lw) ≤ t * R := by
    calc 2 * (R * lw) = (2 * lw) * R := by ring
      _ ≤ t * R := Nat.mul_le_mul_right R ht_ge
  let m1 : ℕ := (R * lw) / 2
  let m2 : ℕ := R * lw + (t * R - R * lw) / 2
  let r_s : ℕ := 4 * R
  let r_L : ℕ := (lw * R + 7) / 8
  have hrL_ge : 2 * R ≤ r_L := by
    dsimp only [r_L]
    have : 8 * (2 * R) ≤ lw * R + 7 := by nlinarith
    omega
  have hrL_lt_m1 : r_L < m1 := by
    dsimp only [r_L, m1]; omega
  have hrL_lt_Rlw_sub_m1 : r_L < R * lw - m1 := by
    dsimp only [r_L, m1]; omega
  have hm1_lt_Rlw : m1 < R * lw := by
    dsimp only [m1]; omega
  have hm2_sub_Rlw : 8 * R ≤ m2 - R * lw := by
    dsimp only [m2]; omega
  have htR_sub_m2 : 8 * R ≤ t * R - m2 := by
    dsimp only [m2]; omega
  have hrL_lt_m2_sub_Rlw : r_L < m2 - R * lw := by
    dsimp only [r_L, m2]; omega
  have hrL_lt_tR_sub_m2 : r_L < t * R - m2 := by
    dsimp only [r_L, m2]; omega
  have hm1_ge_8R : 8 * R ≤ m1 := by dsimp only [m1]; omega
  have hm2_lt_tR : m2 < t * R := by dsimp only [m2]; omega
  have hRlw_lt_tR : R * lw < t * R := by omega
  have hm1_ne_m2 : m1 ≠ m2 := by omega
  have hR_lt_rL : R < r_L := by omega
  have hR_lt_rs : R < r_s := by dsimp only [r_s]; omega
  have hrs_lt_m1 : r_s < m1 := by dsimp only [r_s]; omega
  have hrs_lt_tR_sub_m1 : r_s < t * R - m1 := by dsimp only [r_s]; omega
  have hrs_lt_m2 : r_s < m2 := by dsimp only [r_s]; omega
  have hrs_lt_tR_sub_m2 : r_s < t * R - m2 := by dsimp only [r_s]; omega
  refine ⟨Nat.mul_pos hw1 hw2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Disjoint A_pat
    intro a1 a2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    apply hne
    apply finProdFinEquiv.symm.injective
    ext
    · exact hx1.2.1.symm.trans hx2.2.1
    · exact hx1.2.2.symm.trans hx2.2.2
  · -- biUnion A_pat = A
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, torusBoxRow0]
    constructor
    · rintro ⟨a, ha⟩; exact ha.1
    · intro hx0
      have h1 : x.1.val / R < w1 :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt x.1) (Nat.mul_comm w1 R))
      have h2 : x.2.1.val / R < w2 :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt x.2.1) (Nat.mul_comm w2 R))
      refine ⟨finProdFinEquiv (⟨x.1.val / R, h1⟩, ⟨x.2.1.val / R, h2⟩), ?_⟩
      simp [hx0]
  · -- Disjoint L_pat
    intro b1 b2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    apply hne
    apply finProdFinEquiv.symm.injective
    have hs_eq : (finProdFinEquiv.symm b1).1 = (finProdFinEquiv.symm b2).1 := by
      have hm_eq := hx1.1.symm.trans hx2.1
      have h1lt := (finProdFinEquiv.symm b1).1.2
      have h2lt := (finProdFinEquiv.symm b2).1.2
      ext
      by_cases hb1 : (finProdFinEquiv.symm b1).1.1 = 0 <;>
        by_cases hb2 : (finProdFinEquiv.symm b2).1.1 = 0
      · omega
      · simp only [hb1, hb2, ↓reduceIte] at hm_eq; exact absurd hm_eq hm1_ne_m2
      · simp only [hb1, hb2, ↓reduceIte] at hm_eq; exact absurd hm_eq.symm hm1_ne_m2
      · omega
    have hij_eq : (finProdFinEquiv.symm b1).2 = (finProdFinEquiv.symm b2).2 := by
      apply finProdFinEquiv.symm.injective
      ext
      · exact hx1.2.1.symm.trans hx2.2.1
      · exact hx1.2.2.symm.trans hx2.2.2
    exact Prod.ext hs_eq hij_eq
  · -- biUnion L_pat = L
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, torusBoxMidLayers]
    constructor
    · rintro ⟨b, hb⟩
      by_cases hs : (finProdFinEquiv.symm b).1.1 = 0
      · simp only [hs, ↓reduceIte] at hb; exact Or.inl hb.1
      · simp only [hs, ↓reduceIte] at hb; exact Or.inr hb.1
    · intro hxL
      have h1 : x.1.val / R < w1 :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt x.1) (Nat.mul_comm w1 R))
      have h2 : x.2.1.val / R < w2 :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt x.2.1) (Nat.mul_comm w2 R))
      let idx : Fin (w1 * w2) := finProdFinEquiv (⟨x.1.val / R, h1⟩, ⟨x.2.1.val / R, h2⟩)
      rcases hxL with hm | hm
      · refine ⟨finProdFinEquiv (⟨0, by decide⟩, idx), ?_⟩
        simp [idx, hm]
      · refine ⟨finProdFinEquiv (⟨1, by decide⟩, idx), ?_⟩
        simp [idx, hm]
  · -- Properties of (Int_L b, S_L b)
    intro b
    let sb := finProdFinEquiv.symm b
    let ij := finProdFinEquiv.symm sb.2
    let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
    let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
    let mz : ℕ := if sb.1.1 = 0 then m1 else m2
    let cz : ZMod (t * R) := (mz : ZMod (t * R))
    have hsep := torusBox_cube_boundary_separates w1 w2 t R hw1 hw2 ht hR β h hβ (c1, c2, cz) r_L
    have hsub :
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
          omega
        have hcast : (x.1.val : ZMod (w1 * R)) = x.1 := ZMod.natCast_zmod_val x.1
        have hbd := zmodDist_nat_le_sub (N := w1 * R) hle (ZMod.val_lt x.1)
        rw [hcast] at hbd
        exact lt_of_le_of_lt hbd (lt_trans hlt hR_lt_rL)
      have hd2 : min (x.2.1 - c2).val (c2 - x.2.1).val < r_L := by
        have hle : ij.2.1 * R ≤ x.2.1.val := by rw [← hx.2.2]; exact Nat.div_mul_le_self x.2.1.val R
        have hlt : x.2.1.val - ij.2.1 * R < R := by
          have hdiv := Nat.div_add_mod x.2.1.val R
          have hmod := Nat.mod_lt x.2.1.val hR_pos
          rw [hx.2.2, Nat.mul_comm] at hdiv
          omega
        have hcast : (x.2.1.val : ZMod (w2 * R)) = x.2.1 := ZMod.natCast_zmod_val x.2.1
        have hbd := zmodDist_nat_le_sub (N := w2 * R) hle (ZMod.val_lt x.2.1)
        rw [hcast] at hbd
        exact lt_of_le_of_lt hbd (lt_trans hlt hR_lt_rL)
      have hd3 : min (x.2.2 - cz).val (cz - x.2.2).val < r_L := by
        have hxe : x.2.2 = cz := by rw [← ZMod.natCast_zmod_val x.2.2, hx.1]
        rw [hxe, sub_self, ZMod.val_zero, min_self]
        omega
      exact ⟨hd1, hd2, hd3⟩
    have hdz_A : r_L < min ((0 : ZMod (t * R)) - cz).val (cz - (0 : ZMod (t * R))).val := by
      rw [min_comm]
      by_cases hs : sb.1.1 = 0
      · have hcz : cz = (m1 : ZMod (t * R)) := by simp [cz, mz, hs]
        rw [hcz]
        simpa using zmodDist_nat_ge_of_lt (N := t * R) (u := 0) (v := m1) (by omega) (by omega)
          (by omega) (by omega)
      · have hcz : cz = (m2 : ZMod (t * R)) := by simp [cz, mz, hs]
        rw [hcz]
        simpa using zmodDist_nat_ge_of_lt (N := t * R) (u := 0) (v := m2) (by omega) hm2_lt_tR
          (by omega) (by omega)
    have hdz_B : r_L < min (((R * lw : ℕ) : ZMod (t * R)) - cz).val
        (cz - ((R * lw : ℕ) : ZMod (t * R))).val := by
      by_cases hs : sb.1.1 = 0
      · have hcz : cz = (m1 : ZMod (t * R)) := by simp [cz, mz, hs]
        rw [hcz]
        exact zmodDist_nat_ge_of_lt (N := t * R) (u := m1) (v := R * lw) hm1_lt_Rlw hRlw_lt_tR
          hrL_lt_Rlw_sub_m1 (by omega)
      · have hcz : cz = (m2 : ZMod (t * R)) := by simp [cz, mz, hs]
        rw [hcz, min_comm]
        exact zmodDist_nat_ge_of_lt (N := t * R) (u := R * lw) (v := m2) (by omega) hm2_lt_tR
          hrL_lt_m2_sub_Rlw (by omega)
    have hdisj_IA : Disjoint (Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
        min (x.1 - c1).val (c1 - x.1).val < r_L ∧
        min (x.2.1 - c2).val (c2 - x.2.1).val < r_L ∧
        min (x.2.2 - cz).val (cz - x.2.2).val < r_L)) (torusBoxRow0 w1 w2 t R) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusBoxRow0] at hx1 hx2
      rw [hx2] at hx1
      omega
    have hdisj_SA : Disjoint (Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
        min (x.1 - c1).val (c1 - x.1).val ≤ r_L ∧
        min (x.2.1 - c2).val (c2 - x.2.1).val ≤ r_L ∧
        min (x.2.2 - cz).val (cz - x.2.2).val ≤ r_L ∧
        ¬(min (x.1 - c1).val (c1 - x.1).val < r_L ∧
          min (x.2.1 - c2).val (c2 - x.2.1).val < r_L ∧
          min (x.2.2 - cz).val (cz - x.2.2).val < r_L))) (torusBoxRow0 w1 w2 t R) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusBoxRow0] at hx1 hx2
      rw [hx2] at hx1
      omega
    have hdisj_IB : Disjoint (Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
        min (x.1 - c1).val (c1 - x.1).val < r_L ∧
        min (x.2.1 - c2).val (c2 - x.2.1).val < r_L ∧
        min (x.2.2 - cz).val (cz - x.2.2).val < r_L)) (torusBoxRowAt w1 w2 t R (R * lw)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusBoxRowAt] at hx1 hx2
      rw [hx2] at hx1
      omega
    have hdisj_SB : Disjoint (Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
        min (x.1 - c1).val (c1 - x.1).val ≤ r_L ∧
        min (x.2.1 - c2).val (c2 - x.2.1).val ≤ r_L ∧
        min (x.2.2 - cz).val (cz - x.2.2).val ≤ r_L ∧
        ¬(min (x.1 - c1).val (c1 - x.1).val < r_L ∧
          min (x.2.1 - c2).val (c2 - x.2.1).val < r_L ∧
          min (x.2.2 - cz).val (cz - x.2.2).val < r_L))) (torusBoxRowAt w1 w2 t R (R * lw)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusBoxRowAt] at hx1 hx2
      rw [hx2] at hx1
      omega
    exact ⟨hsub, hsep.1, hdisj_IA, hdisj_SA, hdisj_IB, hdisj_SB, hsep.2⟩
  · -- Properties of (Int_s a, S_s a)
    intro a
    let ij := finProdFinEquiv.symm a
    let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
    let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
    have hsep := torusBox_cube_boundary_separates w1 w2 t R hw1 hw2 ht hR β h hβ (c1, c2, 0) r_s
    have hsub :
        Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
          x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1) ⊆
        Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
          min (x.1 - c1).val (c1 - x.1).val < r_s ∧
          min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
          min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hd1 : min (x.1 - c1).val (c1 - x.1).val < r_s := by
        have hle : ij.1.1 * R ≤ x.1.val := by rw [← hx.2.1]; exact Nat.div_mul_le_self x.1.val R
        have hlt : x.1.val - ij.1.1 * R < R := by
          have hdiv := Nat.div_add_mod x.1.val R
          have hmod := Nat.mod_lt x.1.val hR_pos
          rw [hx.2.1, Nat.mul_comm] at hdiv
          omega
        have hcast : (x.1.val : ZMod (w1 * R)) = x.1 := ZMod.natCast_zmod_val x.1
        have hbd := zmodDist_nat_le_sub (N := w1 * R) hle (ZMod.val_lt x.1)
        rw [hcast] at hbd
        exact lt_of_le_of_lt hbd (lt_trans hlt hR_lt_rs)
      have hd2 : min (x.2.1 - c2).val (c2 - x.2.1).val < r_s := by
        have hle : ij.2.1 * R ≤ x.2.1.val := by rw [← hx.2.2]; exact Nat.div_mul_le_self x.2.1.val R
        have hlt : x.2.1.val - ij.2.1 * R < R := by
          have hdiv := Nat.div_add_mod x.2.1.val R
          have hmod := Nat.mod_lt x.2.1.val hR_pos
          rw [hx.2.2, Nat.mul_comm] at hdiv
          omega
        have hcast : (x.2.1.val : ZMod (w2 * R)) = x.2.1 := ZMod.natCast_zmod_val x.2.1
        have hbd := zmodDist_nat_le_sub (N := w2 * R) hle (ZMod.val_lt x.2.1)
        rw [hcast] at hbd
        exact lt_of_le_of_lt hbd (lt_trans hlt hR_lt_rs)
      have hd3 : min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s := by
        rw [hx.1, sub_self, ZMod.val_zero, min_self]
        dsimp only [r_s]; omega
      exact ⟨hd1, hd2, hd3⟩
    have hdz_L : ∀ z : ZMod (t * R), (z.val = m1 ∨ z.val = m2) →
        r_s < min (z - 0).val ((0 : ZMod (t * R)) - z).val := by
      intro z hz
      rw [← ZMod.natCast_zmod_val z]
      rcases hz with hm | hm
      · rw [hm]
        simpa using zmodDist_nat_ge_of_lt (N := t * R) (u := 0) (v := m1) (by omega) (by omega)
          (by omega) (by omega)
      · rw [hm]
        simpa using zmodDist_nat_ge_of_lt (N := t * R) (u := 0) (v := m2) (by omega) hm2_lt_tR
          (by omega) (by omega)
    have hdisj_IL : Disjoint (Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
        min (x.1 - c1).val (c1 - x.1).val < r_s ∧
        min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
        min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s))
        (torusBoxMidLayers w1 w2 t R (R * lw)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusBoxMidLayers] at hx1 hx2
      have hgt := hdz_L x.2.2 hx2
      omega
    have hdisj_SL : Disjoint (Finset.univ.filter (fun x : TorusBox w1 w2 t R =>
        min (x.1 - c1).val (c1 - x.1).val ≤ r_s ∧
        min (x.2.1 - c2).val (c2 - x.2.1).val ≤ r_s ∧
        min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ r_s ∧
        ¬(min (x.1 - c1).val (c1 - x.1).val < r_s ∧
          min (x.2.1 - c2).val (c2 - x.2.1).val < r_s ∧
          min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < r_s)))
        (torusBoxMidLayers w1 w2 t R (R * lw)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusBoxMidLayers] at hx1 hx2
      have hgt := hdz_L x.2.2 hx2
      omega
    exact ⟨hsub, hsep.1, hdisj_IL, hdisj_SL, hsep.2,
      fun C τ x hx y hy => pinnedPrefixModel_J_eq_zero _ C τ (hsep.2 x hx y hy)⟩

/-- `#106` (`sec4_torus_box_concrete_grid_partition_and_diag_bridge`, Section 4.2):
1. Standalone: there are partitions `A_pat` (`p = w₁ w₂`) of `torusBoxRow0` and `L_pat` (`q = 2 w₁ w₂`)
 of `torusBoxMidLayers`, and sets `(Int_L b, S_L b)` and `(Int_s a, S_s a)`, with all inclusion,
 disjointness, and `torusBoxModel.J` / `pinnedPrefixModel.J` separation properties. This clause does
 not state their shape. The proof takes unit squares, `ℓ∞` torus cubes of radius `(lw * R + 7) / 8`,
 and `ℓ∞` torus cubes of radius `4 R`.
2. Direct geometry-free discharge of `#91`'s global two-row diagonal hypothesis (`hfinite_box_4_2`
 of `#64`/`#90`/`#93`/`#103`) from ONLY unpinned midpoint bulk matching on the concrete
 `⌊lw · R / 8⌋`-cubes and fixed-pin probability ratio `M_bd ≥ 1` on the concrete `4 R`-cubes
 (eliminating all existential `TorusBox` partition and separator Finsets from `#91`/`#103`). -/
theorem sec4_torus_box_concrete_grid_partition_and_diag_bridge_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (hm : 0 < m)
    (E_half : ExteriorComparisonSystem reg seq) (hE_half : E_half.ν = m / 2)
    (M_bd : ℝ) (hMbd : 1 ≤ M_bd)
    (k_loc w_loc : ℕ)
    (h_concrete_mid_small :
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
            ∃ (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
              (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
              (D_L : BIdx → Set (E_half.Ω k)),
              (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                0 < (E_half.prob k (A_L u)).toReal) ∧
              (∀ idx : BIdx,
                @MeasurableSet (E_half.Ω k)
                  (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                0 < (E_half.prob k (D_L idx)).toReal) ∧
              (∀ (u : Bool) (b_cfg : SpinConfig (S_L b)),
                ∃ idx : BIdx,
                  Mbox.condExpect (S_L b) b_cfg
                    (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0) =
                  (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                    (E_half.prob k (D_L idx)).toReal)) ∧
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
                  (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ≤ M_bd * m_s)) :
    (∀ (w1 w2 t R lw : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R),
      16 ≤ lw → lw ≤ w1 → lw ≤ w2 → 2 * lw ≤ t →
      letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
      letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
      letI : NeZero (t * R) := neZero_mul_of_ge ht hR
      ∀ (β h : ℝ) (hβ : 0 ≤ β),
        let Mbox := torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ
        let A := torusBoxRow0 w1 w2 t R
        let L := torusBoxMidLayers w1 w2 t R (R * lw)
        let B := torusBoxRowAt w1 w2 t R (R * lw)
        ((lw : ℝ) / 8) * (R : ℝ) ≤ (((lw * R + 7) / 8 : ℕ) : ℝ) ∧
        ∃ (A_pat : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R))
          (L_pat : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R))
          (Int_L S_L : Fin (2 * (w1 * w2)) → Finset (TorusBox w1 w2 t R))
          (Int_s S_s : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R)),
          1 ≤ w1 * w2 ∧
          (∀ a₁ a₂ : Fin (w1 * w2), a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) ∧
          Finset.univ.biUnion A_pat = A ∧
          (∀ b₁ b₂ : Fin (2 * (w1 * w2)), b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
          Finset.univ.biUnion L_pat = L ∧
          (∀ b : Fin (2 * (w1 * w2)),
            L_pat b ⊆ Int_L b ∧ Disjoint (Int_L b) (S_L b) ∧
            Disjoint (Int_L b) A ∧ Disjoint (S_L b) A ∧
            Disjoint (Int_L b) B ∧ Disjoint (S_L b) B ∧
            ∀ x ∈ Int_L b, ∀ y : TorusBox w1 w2 t R, y ∉ Int_L b ∪ S_L b → Mbox.J x y = 0) ∧
          (∀ a : Fin (w1 * w2),
            A_pat a ⊆ Int_s a ∧ Disjoint (Int_s a) (S_s a) ∧
            Disjoint (Int_s a) L ∧ Disjoint (S_s a) L ∧
            ∀ (C : Finset (TorusBox w1 w2 t R)) (τ : SpinConfig C),
              ∀ x ∈ Int_s a, ∀ y : TorusBox w1 w2 t R, y ∉ Int_s a ∪ S_s a →
                (pinnedPrefixModel Mbox C τ).J x y = 0)) ∧
    (∀ (K w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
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
                    (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ≤ M_bd * m_s)))) ∧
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
  have hlocal_witness :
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
                      (fun σ => if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) ≤ M_bd * m_s))) := by
    intro K w k w1 w2 hw1 hw2 hK hw_loc hk_loc lw hw1_ge hw1_le hw2_ge hw2_le hlw d
    obtain ⟨t0, ht_data⟩ :=
      h_concrete_mid_small K w k w1 w2 hw1 hw2 hK hw_loc hk_loc hw1_ge hw1_le hw2_ge hw2_le hlw
    refine ⟨t0, fun t ht ht0 ht_ge => ?_⟩
    let _ : NeZero (w1 * seq.R k) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
    let _ : NeZero (w2 * seq.R k) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
    let _ : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
    have hg := concrete_torus_box_grid_geometry w1 w2 t (seq.R k) lw hw1 hw2 ht (seq.R_ge_three k)
      hlw hw1_ge hw2_ge ht_ge (seq.β k) (seq.h k) (seq.β_pos k).le
    obtain ⟨hmid_bulk, hsmall_bd⟩ := ht_data t ht ht0 ht_ge
    have hp_le : ((w1 * w2 : ℕ) : ℝ) ≤ 4 * (w : ℝ) ^ 2 := by
      have h1 : (w1 : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hw1_le
      have h2 : (w2 : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hw2_le
      have h1_nn : (0 : ℝ) ≤ (w1 : ℝ) := Nat.cast_nonneg w1
      have h2_nn : (0 : ℝ) ≤ (w2 : ℝ) := Nat.cast_nonneg w2
      push_cast
      nlinarith
    have hq_le : ((2 * (w1 * w2) : ℕ) : ℝ) ≤ 8 * (w : ℝ) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    refine ⟨w1 * w2, 2 * (w1 * w2), hg.1, _, _, hp_le, hq_le, hg.2.1, hg.2.2.1, hg.2.2.2.1,
      hg.2.2.2.2.1, ?_, ?_⟩
    · intro b
      obtain ⟨g_L, A_L, BIdx, hFin, hNe, D_L, hA_L, hD_L, hmatch⟩ := hmid_bulk b
      have hb := hg.2.2.2.2.2.1 b
      exact ⟨_, _, g_L, A_L, BIdx, hFin, hNe, D_L, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1,
        hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2, hA_L, hD_L, hmatch⟩
    · intro i a
      obtain ⟨m_s, hms_pos, hms_bd⟩ := hsmall_bd i a hg.2.2.1
      have ha := hg.2.2.2.2.2.2 a
      exact ⟨_, _, m_s, hms_pos, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1,
        ha.2.2.2.2.2 _ _, hms_bd⟩
  refine ⟨?_, hlocal_witness, ?_⟩
  · -- Clause 1: Standalone concrete TorusBox grid partition & embedded cube separation (ceiling radius)
    intro w1 w2 t R lw hw1 hw2 ht hR hlw hw1_ge hw2_ge ht_ge β h hβ
    let _ : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    let _ : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    let _ : NeZero (t * R) := neZero_mul_of_ge ht hR
    have hg := concrete_torus_box_grid_geometry w1 w2 t R lw hw1 hw2 ht hR hlw hw1_ge hw2_ge ht_ge
      β h hβ
    have hceil_ge : ((lw : ℝ) / 8) * (R : ℝ) ≤ (((lw * R + 7) / 8 : ℕ) : ℝ) := by
      have hnat : lw * R ≤ 8 * ((lw * R + 7) / 8) := by omega
      have hreal : ((lw * R : ℕ) : ℝ) ≤ ((8 * ((lw * R + 7) / 8) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal
      linarith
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
    exact ⟨hceil_ge, A_pat, L_pat, Int_L, S_L, Int_s, S_s, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1,
      hg.2.2.2.2.1, hg.2.2.2.2.2.1, fun a =>
        let ha := hg.2.2.2.2.2.2 a
        ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.2⟩⟩
  · -- Clause 3: Global two-row diagonal via `#91`
    exact (sec4_local_patch_dlr_to_finite_box_4_2_diagonal_proof
      m hm E_half hE_half M_bd hMbd k_loc w_loc hlocal_witness).2

/-! ### Part 2: Concrete square-torus `Fin (w * w)` DLR cube geometry (`hlocal_dlr` discharge) -/

private lemma zmodDist_offset_le_and_eq {N : ℕ} [NeZero N] {rad u : ℕ}
    (hu : u ≤ 2 * rad) (hrad : 2 * rad < N) (c : ZMod N) :
    let x : ZMod N := c + (u : ZMod N) - (rad : ZMod N)
    min (x - c).val (c - x).val ≤ rad ∧
    ((u = 0 ∨ u = 2 * rad) → min (x - c).val (c - x).val = rad) := by
  intro x
  have hxc : x - c = (u : ZMod N) - (rad : ZMod N) := by dsimp only [x]; ring
  have hcx : c - x = (rad : ZMod N) - (u : ZMod N) := by dsimp only [x]; ring
  rw [hxc, hcx]
  have hrad_lt : rad < N := by omega
  have hu_lt : u < N := by omega
  constructor
  · by_cases hcmp : rad ≤ u
    · have hsub := zmodDist_nat_le_sub (N := N) hcmp hu_lt
      exact le_trans hsub (by omega)
    · have hlt : u ≤ rad := le_of_not_ge hcmp
      have hsub := zmodDist_nat_le_sub (N := N) hlt hrad_lt
      rw [min_comm]
      exact le_trans hsub (by omega)
  · intro hbd
    rcases hbd with rfl | rfl
    · by_cases hrad0 : rad = 0
      · subst hrad0; simp
      · have hpos : 0 < rad := Nat.pos_of_ne_zero hrad0
        have h1 : ((rad : ZMod N) - ((0 : ℕ) : ZMod N)).val = rad := by
          rw [Nat.cast_zero, sub_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hrad_lt]
        have h2 : (((0 : ℕ) : ZMod N) - (rad : ZMod N)).val = N - rad := by
          have heq : ((0 : ℕ) : ZMod N) - (rad : ZMod N) = ((N - rad : ℕ) : ZMod N) := by
            rw [Nat.cast_sub hrad_lt.le, ZMod.natCast_self, Nat.cast_zero]
          rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2]
        exact min_eq_right (by omega)
    · by_cases hrad0 : rad = 0
      · subst hrad0; simp
      · have hpos : 0 < rad := Nat.pos_of_ne_zero hrad0
        have h1 : (((2 * rad : ℕ) : ZMod N) - (rad : ZMod N)).val = rad := by
          have hsub : 2 * rad - rad = rad := by omega
          rw [← Nat.cast_sub (by omega : rad ≤ 2 * rad), hsub, ZMod.val_natCast,
              Nat.mod_eq_of_lt hrad_lt]
        have h2 : ((rad : ZMod N) - ((2 * rad : ℕ) : ZMod N)).val = N - rad := by
          have heq : (rad : ZMod N) - ((2 * rad : ℕ) : ZMod N) = ((N - rad : ℕ) : ZMod N) := by
            rw [Nat.cast_sub hrad_lt.le, ZMod.natCast_self, Nat.cast_mul, Nat.cast_ofNat]
            ring
          rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2]
        exact min_eq_left (by omega)

/-- Concrete square-torus `Fin (w * w)` unit-square partition and `t`-independent reference-cube
boundary transport directly discharging the `hlocal_dlr` hypothesis of `#64`/`#90`/`#93`/`#103`
(Section 4.3, Lemma 4.4):
1. Standalone: for `w ≥ 8` and `t ≥ 2 * ⌊w / 4⌋` there are a partition
 `U : Fin (w * w) → Finset (TorusBox w w t R)` of `torusBoxRow0 w w t R` (`p = w² ≤ 1 · w²`) and sets
 `(Int j, Bd j)` disjoint from `torusBoxRowAt ... (R * ⌊w / 4⌋)` with exact `torusBoxModel.J`
 separation, AND the explicit `t`-independent reference-cube boundary transport maps `RefBd rad`,
 `rad = (⌊w / 4⌋ - 1) * R`, into `Bd j`. This clause does not state their shape. The proof takes unit
 squares and `ℓ∞` cubes of radius `rad`.
2. Directly discharges the exact `hlocal_dlr` hypothesis of `#64`/`#90`/`#93`/`#103` from ONLY the
 uniform `t`-independent bulk-event match indexed by `SpinConfig (RefBd rad)` (removing all
 existential `U, Int, Bd` Finset geometry and `Mbox.J = 0` separation hypotheses). -/
theorem sec4_torus_box_square_dlr_concrete_grid_bridge_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ)
    (E : ∀ ν : ℝ, 0 < ν → ν < m → ExteriorComparisonSystem reg seq)
    (h_concrete_square_dlr :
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
                      ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal) :
    (∀ (w t R : ℕ) (hw : 1 ≤ w) (ht : 1 ≤ t) (hR : 3 ≤ R),
      8 ≤ w → 2 * (w / 4) ≤ t →
      letI : NeZero (w * R) := neZero_mul_of_ge hw hR
      letI : NeZero (t * R) := neZero_mul_of_ge ht hR
      let l : ℕ := w / 4
      let rad : ℕ := (l - 1) * R
      let RefBd : Finset (Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)) :=
        Finset.univ.filter (fun u =>
          u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨
          u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
          u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
      ∀ (β h : ℝ) (hβ : 0 ≤ β),
        let Mbox := torusBoxModel w w t R hw hw ht hR β h hβ
        ∃ (U Int Bd : Fin (w * w) → Finset (TorusBox w w t R)),
          (∀ i j : Fin (w * w), i ≠ j → Disjoint (U i) (U j)) ∧
          Finset.univ.biUnion U = torusBoxRow0 w w t R ∧
          ∀ j : Fin (w * w),
            let ij := finProdFinEquiv.symm j
            let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
            let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
            U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
            Disjoint (Int j) (torusBoxRowAt w w t R (R * l)) ∧
            Disjoint (Bd j) (torusBoxRowAt w w t R (R * l)) ∧
            (∀ x ∈ Int j, ∀ y : TorusBox w w t R, y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
            (∀ u : RefBd,
              (c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
               c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
               (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))) ∈ Bd j)) ∧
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
  have hgeom :
      ∀ (w t R : ℕ) (hw : 1 ≤ w) (ht : 1 ≤ t) (hR : 3 ≤ R),
        8 ≤ w → 2 * (w / 4) ≤ t →
        letI : NeZero (w * R) := neZero_mul_of_ge hw hR
        letI : NeZero (t * R) := neZero_mul_of_ge ht hR
        let l : ℕ := w / 4
        let rad : ℕ := (l - 1) * R
        let RefBd : Finset (Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)) :=
          Finset.univ.filter (fun u =>
            u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨
            u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
            u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
        ∀ (β h : ℝ) (hβ : 0 ≤ β),
          let Mbox := torusBoxModel w w t R hw hw ht hR β h hβ
          let U : Fin (w * w) → Finset (TorusBox w w t R) := fun j =>
            let ij := finProdFinEquiv.symm j
            Finset.univ.filter (fun x =>
              x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
          let Int : Fin (w * w) → Finset (TorusBox w w t R) := fun j =>
            let ij := finProdFinEquiv.symm j
            let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
            let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
            Finset.univ.filter (fun x =>
              min (x.1 - c1).val (c1 - x.1).val < rad ∧
              min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
              min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad)
          let Bd : Fin (w * w) → Finset (TorusBox w w t R) := fun j =>
            let ij := finProdFinEquiv.symm j
            let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
            let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
            Finset.univ.filter (fun x =>
              min (x.1 - c1).val (c1 - x.1).val ≤ rad ∧
              min (x.2.1 - c2).val (c2 - x.2.1).val ≤ rad ∧
              min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ rad ∧
              ¬(min (x.1 - c1).val (c1 - x.1).val < rad ∧
                min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
                min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad))
          (∀ i j : Fin (w * w), i ≠ j → Disjoint (U i) (U j)) ∧
          Finset.univ.biUnion U = torusBoxRow0 w w t R ∧
          ∀ j : Fin (w * w),
            let ij := finProdFinEquiv.symm j
            let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
            let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
            U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
            Disjoint (Int j) (torusBoxRowAt w w t R (R * l)) ∧
            Disjoint (Bd j) (torusBoxRowAt w w t R (R * l)) ∧
            (∀ x ∈ Int j, ∀ y : TorusBox w w t R, y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
            (∀ u : RefBd,
              (c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
               c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
               (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))) ∈ Bd j) := by
    intro w t R hw ht hR hw8 ht2l l rad RefBd β h hβ
    let _ : NeZero (w * R) := neZero_mul_of_ge hw hR
    let _ : NeZero (t * R) := neZero_mul_of_ge ht hR
    have hR_pos : 0 < R := by omega
    have hl_ge : 2 ≤ l := by dsimp only [l]; omega
    have hrad_ge_R : R ≤ rad := by
      dsimp only [rad]
      have h1 : 1 ≤ l - 1 := by omega
      calc R = 1 * R := (one_mul R).symm
        _ ≤ (l - 1) * R := Nat.mul_le_mul_right R h1
    have hrad_lt_Rl : rad < R * l := by
      dsimp only [rad]
      have hsub : (l - 1) * R + R = l * R := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_comm R l]
      omega
    have h2rad_lt_wR : 2 * rad < w * R := by
      dsimp only [rad, l]
      have h1 : 2 * (w / 4 - 1) < w := by omega
      calc 2 * ((w / 4 - 1) * R) = (2 * (w / 4 - 1)) * R := by ring
        _ < w * R := Nat.mul_lt_mul_of_pos_right h1 hR_pos
    have h2rad_lt_tR : 2 * rad < t * R := by
      have h2lR : 2 * (R * l) ≤ t * R := by
        calc 2 * (R * l) = (2 * l) * R := by ring
          _ ≤ t * R := Nat.mul_le_mul_right R ht2l
      omega
    have hRl_lt_tR : R * l < t * R := by
      have h2lR : 2 * (R * l) ≤ t * R := by
        calc 2 * (R * l) = (2 * l) * R := by ring
          _ ≤ t * R := Nat.mul_le_mul_right R ht2l
      have hRl_pos : 0 < R * l := Nat.mul_pos hR_pos (by omega)
      omega
    have hrad_lt_tR_sub_Rl : rad < t * R - R * l := by
      have h2lR : 2 * (R * l) ≤ t * R := by
        calc 2 * (R * l) = (2 * l) * R := by ring
          _ ≤ t * R := Nat.mul_le_mul_right R ht2l
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro i j hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      apply hne
      apply finProdFinEquiv.symm.injective
      ext
      · exact hx1.2.1.symm.trans hx2.2.1
      · exact hx1.2.2.symm.trans hx2.2.2
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, torusBoxRow0]
      constructor
      · rintro ⟨j, hj⟩; exact hj.1
      · intro hx0
        have h1 : x.1.val / R < w :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt x.1) (Nat.mul_comm w R))
        have h2 : x.2.1.val / R < w :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt x.2.1) (Nat.mul_comm w R))
        refine ⟨finProdFinEquiv (⟨x.1.val / R, h1⟩, ⟨x.2.1.val / R, h2⟩), ?_⟩
        simp [hx0]
    · intro j
      let ij := finProdFinEquiv.symm j
      let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
      let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
      have hsep := torusBox_cube_boundary_separates w w t R hw hw ht hR β h hβ (c1, c2, 0) rad
      have hsub :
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
            rw [hx.2.1, Nat.mul_comm] at hdiv
            omega
          have hcast : (x.1.val : ZMod (w * R)) = x.1 := ZMod.natCast_zmod_val x.1
          have hbd := zmodDist_nat_le_sub (N := w * R) hle (ZMod.val_lt x.1)
          rw [hcast] at hbd
          exact lt_of_le_of_lt hbd (lt_of_lt_of_le hlt hrad_ge_R)
        have hd2 : min (x.2.1 - c2).val (c2 - x.2.1).val < rad := by
          have hle : ij.2.1 * R ≤ x.2.1.val := by rw [← hx.2.2]; exact Nat.div_mul_le_self x.2.1.val R
          have hlt : x.2.1.val - ij.2.1 * R < R := by
            have hdiv := Nat.div_add_mod x.2.1.val R
            have hmod := Nat.mod_lt x.2.1.val hR_pos
            rw [hx.2.2, Nat.mul_comm] at hdiv
            omega
          have hcast : (x.2.1.val : ZMod (w * R)) = x.2.1 := ZMod.natCast_zmod_val x.2.1
          have hbd := zmodDist_nat_le_sub (N := w * R) hle (ZMod.val_lt x.2.1)
          rw [hcast] at hbd
          exact lt_of_le_of_lt hbd (lt_of_lt_of_le hlt hrad_ge_R)
        have hd3 : min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad := by
          rw [hx.1, sub_self, ZMod.val_zero, min_self]
          omega
        exact ⟨hd1, hd2, hd3⟩
      have hdz_Rl : rad < min (((R * l : ℕ) : ZMod (t * R)) - 0).val
          ((0 : ZMod (t * R)) - ((R * l : ℕ) : ZMod (t * R))).val := by
        simpa using zmodDist_nat_ge_of_lt (N := t * R) (u := 0) (v := R * l)
          (Nat.mul_pos hR_pos (by omega)) hRl_lt_tR (by omega) (by omega)
      have hdisj_I : Disjoint (Finset.univ.filter (fun x : TorusBox w w t R =>
          min (x.1 - c1).val (c1 - x.1).val < rad ∧
          min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
          min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad))
          (torusBoxRowAt w w t R (R * l)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusBoxRowAt] at hx1 hx2
        rw [hx2] at hx1
        omega
      have hdisj_B : Disjoint (Finset.univ.filter (fun x : TorusBox w w t R =>
          min (x.1 - c1).val (c1 - x.1).val ≤ rad ∧
          min (x.2.1 - c2).val (c2 - x.2.1).val ≤ rad ∧
          min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ rad ∧
          ¬(min (x.1 - c1).val (c1 - x.1).val < rad ∧
            min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
            min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad)))
          (torusBoxRowAt w w t R (R * l)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusBoxRowAt] at hx1 hx2
        rw [hx2] at hx1
        omega
      have hembed : ∀ u : Finset.univ.filter (fun u : Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1) =>
          u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨ u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad),
          (c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
           c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
           (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))) ∈
          Finset.univ.filter (fun x : TorusBox w w t R =>
            min (x.1 - c1).val (c1 - x.1).val ≤ rad ∧
            min (x.2.1 - c2).val (c2 - x.2.1).val ≤ rad ∧
            min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ rad ∧
            ¬(min (x.1 - c1).val (c1 - x.1).val < rad ∧
              min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
              min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad)) := by
        intro u
        have hu_mem := (Finset.mem_filter.mp u.2).2
        have h1 := zmodDist_offset_le_and_eq (N := w * R) (Nat.lt_succ_iff.mp u.1.1.2) h2rad_lt_wR c1
        have h2 := zmodDist_offset_le_and_eq (N := w * R) (Nat.lt_succ_iff.mp u.1.2.1.2) h2rad_lt_wR c2
        have h3 := zmodDist_offset_le_and_eq (N := t * R) (Nat.lt_succ_iff.mp u.1.2.2.2) h2rad_lt_tR (0 : ZMod (t * R))
        simp only [zero_add] at h3
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h2.1, h3.1, ?_⟩
        intro hlt
        dsimp only at hlt
        rcases hu_mem with h | h | h | h | h | h
        · have heq := h1.2 (Or.inl h); omega
        · have heq := h1.2 (Or.inr h); omega
        · have heq := h2.2 (Or.inl h); omega
        · have heq := h2.2 (Or.inr h); omega
        · have heq := h3.2 (Or.inl h); omega
        · have heq := h3.2 (Or.inr h); omega
      exact ⟨hsub, hsep.1, hdisj_I, hdisj_B, hsep.2, hembed⟩
  refine ⟨?_, ?_⟩
  · intro w t R hw ht hR hw8 ht2l l rad RefBd β h hβ
    let _ : NeZero (w * R) := neZero_mul_of_ge hw hR
    let _ : NeZero (t * R) := neZero_mul_of_ge ht hR
    have hg := hgeom w t R hw ht hR hw8 ht2l β h hβ
    exact ⟨_, _, _, hg.1, hg.2.1, hg.2.2⟩
  · intro ν hν0 hνm
    obtain ⟨k_pat, w_pat, hdata⟩ := h_concrete_square_dlr ν hν0 hνm
    refine ⟨1, k_pat, max w_pat 8, zero_lt_one, ?_⟩
    intro k w hw hk hw_ge
    let _ : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
    let R : ℕ := seq.R k
    let l : ℕ := w / 4
    let rad : ℕ := (l - 1) * R
    let RefBd : Finset (Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)) :=
      Finset.univ.filter (fun u =>
        u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨
        u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
        u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
    obtain ⟨g_p, A_p, D_p, t0, hA_p, hD_p, hmatch⟩ := hdata k w hw hk hw_ge
    refine ⟨w * w, g_p, A_p, fun _ => SpinConfig RefBd, fun _ => inferInstance,
      fun _ => ⟨fun _ => false⟩, D_p, max t0 (2 * l), ?_, hA_p, hD_p, ?_⟩
    · rw [one_mul, Nat.cast_mul, sq]
    · intro t ht ht_ge
      let _ : NeZero (t * R) := neZero_mul_of_ge ht (seq.R_ge_three k)
      have hw8 : 8 ≤ w := le_trans (le_max_right w_pat 8) hw_ge
      have ht2l : 2 * l ≤ t := le_trans (le_max_right t0 (2 * l)) ht_ge
      have hg := hgeom w t R hw ht (seq.R_ge_three k) hw8 ht2l
        (seq.β k) (seq.h k) (seq.β_pos k).le
      let U : Fin (w * w) → Finset (TorusBox w w t R) := fun j =>
        let ij := finProdFinEquiv.symm j
        Finset.univ.filter (fun x =>
          x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
      let Int : Fin (w * w) → Finset (TorusBox w w t R) := fun j =>
        let ij := finProdFinEquiv.symm j
        let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
        let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
        Finset.univ.filter (fun x =>
          min (x.1 - c1).val (c1 - x.1).val < rad ∧
          min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
          min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad)
      let Bd : Fin (w * w) → Finset (TorusBox w w t R) := fun j =>
        let ij := finProdFinEquiv.symm j
        let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
        let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
        Finset.univ.filter (fun x =>
          min (x.1 - c1).val (c1 - x.1).val ≤ rad ∧
          min (x.2.1 - c2).val (c2 - x.2.1).val ≤ rad ∧
          min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val ≤ rad ∧
          ¬(min (x.1 - c1).val (c1 - x.1).val < rad ∧
            min (x.2.1 - c2).val (c2 - x.2.1).val < rad ∧
            min (x.2.2 - 0).val ((0 : ZMod (t * R)) - x.2.2).val < rad))
      refine ⟨U, Int, Bd, hg.1, hg.2.1, fun j => ?_⟩
      have hj := hg.2.2 j
      refine ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, ?_⟩
      intro e b
      let ij := finProdFinEquiv.symm j
      let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
      let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
      let b_ref : SpinConfig RefBd := fun u =>
        b ⟨(c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
            c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
            (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))), hj.2.2.2.2.2 u⟩
      exact ⟨b_ref, hmatch t ht ht_ge j e b hj.2.2.2.2.2⟩

end IsingStableParticles.Proofs
