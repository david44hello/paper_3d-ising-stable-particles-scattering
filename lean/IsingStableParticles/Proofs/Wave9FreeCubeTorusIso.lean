-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.Wave8Group3ReindexAndHuangRatio

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-!
# Concrete Non-Periodic Free `ℤ³` Cube `FiniteIsingModel` & Torus-Box Local-Specification Isomorphisms

Directly resolves the Section 4 (torus spectrum) (`#110`) qualification regarding the intended non-periodic free `ℤ³`
cubic subgraph and Huang Cor. 14.10:

1. **`free_cube_ising_model_exists_and_unique_proof`** (standalone):
 For any `rad : ℕ`, `β ≥ 0`, `h : ℝ`, constructs the concrete non-periodic free `ℤ³` cubic
 subgraph `M_free : FiniteIsingModel (Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1))`
 with couplings `M_free.J u v = β` iff `|u₁ - v₁| + |u₂ - v₂| + |u₃ - v₃| = 1` (zero wraparound
 across opposite faces when `1 ≤ rad`) and uniform external field `h`, proves `FreeInt rad` and
 `FreeBd rad` partition the cube (giving exact separation), and proves uniqueness of
 `hamiltonian`, `prob`, `expect`, and `condExpect` across any two models with this specification.

2. **`torus_box_cube_to_free_cube_local_spec_iso_proof`** (standalone):
 For any `torusBoxModel W₁ W₂ W₃ R` (`W₁, W₂, W₃ ≥ 1`, `R ≥ 3`, `β ≥ 0`, `h : ℝ`), any `rad ≥ 1`
 satisfying `2 * rad < W₁ * R ∧ 2 * rad < W₂ * R ∧ 2 * rad < W₃ * R`, any center
 `c : TorusBox W₁ W₂ W₃ R`, and any `M_free` with the non-periodic free-cube specification:
 - Constructs the explicit canonical site bijections `eInt : Int_c ≃ FreeInt rad` and
 `eBd : Bd_c ≃ FreeBd rad` (`eInt.symm u = emb u`, `eBd.symm u = emb u`),
 - Proves exact unpinned coupling & field preservation on `Int_c × (Int_c ∪ Bd_c)`,
 - Proves exact **pinned-prefix** coupling & field preservation between `pinnedPrefixModel Mbox C τ`
 and `pinnedPrefixModel M_free C_free τ_free` for arbitrary pinned subsets `C`, and
 - When `c = (i₁ R, i₂ R, c₃)` (`i₁ < W₁, i₂ < W₂`) and `R ≤ rad`, proves exact correspondence
 between the torus `R × R` grid patch and the central `R × R × 1` free-cube patch
 `CenterPatch2D rad R ⊆ FreeInt rad` (independent of `(i₁, i₂, c₃, W₁, W₂, W₃)`!).

3. **`sec4_group3_discharge_from_concrete_free_cube_proof`** (conditional Section 4 (torus spectrum) bridge):
 Eliminates all existential `(V_ref, M_ref, Int_ref, Bd_ref, U_ref, eInt, eBd)` and
 `(V_s, M_s, Int_s_ref, Bd_s_ref, D_s_ref, eInt_s, eBd_s)` (and the `∀ t, ∃ eInt eBd` loop) from
 Section 4 (torus spectrum) (`#110`), stating bulk Gibbs local matching and Huang Cor. 14.10 directly on the
 concrete non-periodic free `ℤ³` cubes `M_free` and `pinnedPrefixModel M_free C_free τ_free`,
 and feeding Theorem 2's explicit bijections directly into `#110` to discharge BOTH `#103`'s
 `h_local_mid_small` (with `M_bd = c_hi / c_lo ≥ 1`) AND `#103`'s `hlocal_dlr`.
-/

/-! ### Part 1: Concrete Non-Periodic Free `ℤ³` Cube `FiniteIsingModel` -/

private def distNat_fc (x y : ℕ) : ℕ :=
  if y ≤ x then x - y else y - x

private lemma distNat_fc_symm (x y : ℕ) : distNat_fc x y = distNat_fc y x := by
  unfold distNat_fc; split_ifs <;> omega

private lemma distNat_fc_self (x : ℕ) : distNat_fc x x = 0 := by
  unfold distNat_fc; simp

private def freeCubeModel_fc (rad : ℕ) (β h : ℝ) (hβ : 0 ≤ β) :
    FiniteIsingModel (Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)) where
  J := fun u v =>
    if distNat_fc u.1.1 v.1.1 + distNat_fc u.2.1.1 v.2.1.1 + distNat_fc u.2.2.1 v.2.2.1 = 1
    then β else 0
  J_symm := fun u v => by
    rw [distNat_fc_symm u.1.1 v.1.1, distNat_fc_symm u.2.1.1 v.2.1.1, distNat_fc_symm u.2.2.1 v.2.2.1]
  J_nonneg := fun u v => by split_ifs <;> linarith
  J_diag := fun u => by
    simp [distNat_fc_self]
  h := fun _ => h

/-- Theorem 1 (standalone): Existence, zero-wraparound, interior/boundary partition & separation,
and uniqueness of the concrete non-periodic free `ℤ³` cube `FiniteIsingModel` on
`Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)`. -/
theorem free_cube_ising_model_exists_and_unique_proof (rad : ℕ) (β h : ℝ) (hβ : 0 ≤ β) :
    let V := Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    let J_free : V → V → ℝ := fun u v =>
      if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
      then β else 0
    let FreeInt : Finset V := Finset.univ.filter (fun u =>
      0 < u.1.1 ∧ u.1.1 < 2 * rad ∧ 0 < u.2.1.1 ∧ u.2.1.1 < 2 * rad ∧
      0 < u.2.2.1 ∧ u.2.2.1 < 2 * rad)
    let FreeBd : Finset V := Finset.univ.filter (fun u =>
      u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
      u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
    (∃ M_free : FiniteIsingModel V, (∀ u v, M_free.J u v = J_free u v) ∧ (∀ u, M_free.h u = h)) ∧
    (Disjoint FreeInt FreeBd ∧ FreeInt ∪ FreeBd = Finset.univ ∧
      (∀ M_free : FiniteIsingModel V,
        (∀ u v, M_free.J u v = J_free u v) → (∀ u, M_free.h u = h) →
        (∀ u ∈ FreeInt, ∀ v : V, v ∉ FreeInt ∪ FreeBd → M_free.J u v = 0) ∧
        (1 ≤ rad →
          ∀ u v : V,
            ((u.1.1 = 0 ∧ v.1.1 = 2 * rad) ∨ (u.2.1.1 = 0 ∧ v.2.1.1 = 2 * rad) ∨
             (u.2.2.1 = 0 ∧ v.2.2.1 = 2 * rad)) → M_free.J u v = 0))) ∧
    (∀ M₁ M₂ : FiniteIsingModel V,
      (∀ u v, M₁.J u v = J_free u v) → (∀ u, M₁.h u = h) →
      (∀ u v, M₂.J u v = J_free u v) → (∀ u, M₂.h u = h) →
      (∀ σ, M₁.hamiltonian σ = M₂.hamiltonian σ) ∧
      (∀ σ, M₁.prob σ = M₂.prob σ) ∧
      (∀ f, M₁.expect f = M₂.expect f) ∧
      (∀ S τ f, M₁.condExpect S τ f = M₂.condExpect S τ f)) := by
  intro V distNat J_free FreeInt FreeBd
  refine ⟨⟨freeCubeModel_fc rad β h hβ, fun _ _ => rfl, fun _ => rfl⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.disjoint_left]
    intro u huI huB
    have hI := (Finset.mem_filter.mp huI).2
    have hB := (Finset.mem_filter.mp huB).2
    omega
  · ext u
    simp only [FreeInt, FreeBd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have h1 := u.1.2
    have h2 := u.2.1.2
    have h3 := u.2.2.2
    omega
  · intro M_free hJ _
    constructor
    · intro u _ v hv
      have hmem : v ∈ FreeInt ∪ FreeBd := by
        have h1 := v.1.2; have h2 := v.2.1.2; have h3 := v.2.2.2
        simp only [FreeInt, FreeBd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      exact absurd hmem hv
    · intro hrad u v hface
      rw [hJ u v]
      dsimp only [J_free, distNat]
      have hne : (if v.1.1 ≤ u.1.1 then u.1.1 - v.1.1 else v.1.1 - u.1.1) +
          (if v.2.1.1 ≤ u.2.1.1 then u.2.1.1 - v.2.1.1 else v.2.1.1 - u.2.1.1) +
          (if v.2.2.1 ≤ u.2.2.1 then u.2.2.1 - v.2.2.1 else v.2.2.1 - u.2.2.1) ≠ 1 := by
        rcases hface with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> omega
      exact ite_eq_right_iff.mpr fun h => absurd h hne
  · intro M₁ M₂ hJ1 hh1 hJ2 hh2
    have hham : ∀ σ, M₁.hamiltonian σ = M₂.hamiltonian σ := by
      intro σ
      unfold FiniteIsingModel.hamiltonian
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hJ1 i j, hJ2 i j]
      · refine Finset.sum_congr rfl fun i _ => by rw [hh1 i, hh2 i]
    have hwt : ∀ σ, M₁.weight σ = M₂.weight σ := fun σ => by
      unfold FiniteIsingModel.weight; rw [hham σ]
    have hpart : M₁.partFn = M₂.partFn := by
      unfold FiniteIsingModel.partFn
      exact Finset.sum_congr rfl fun σ _ => hwt σ
    have hprob : ∀ σ, M₁.prob σ = M₂.prob σ := fun σ => by
      unfold FiniteIsingModel.prob; rw [hwt σ, hpart]
    refine ⟨hham, hprob, fun f => ?_, fun S τ f => ?_⟩
    · unfold FiniteIsingModel.expect
      exact Finset.sum_congr rfl fun σ _ => by rw [hprob σ]
    · unfold FiniteIsingModel.condExpect
      congr 1
      · exact Finset.sum_congr rfl fun σ _ => by rw [hwt σ]
      · exact Finset.sum_congr rfl fun σ _ => hwt σ

/-! ### Part 2: Exact Torus-Cube → Free-Cube Local-Specification Isomorphisms (Unpinned & Pinned) -/

/-- Exact 1D torus distance of `c + u - rad` from `c` in `ZMod N` when `2 * rad < N`. -/
private lemma zmod_cube_dist_eq_fc {N rad : ℕ} [NeZero N] (hN : 2 * rad < N)
    (c : ZMod N) (u : Fin (2 * rad + 1)) :
    let x : ZMod N := c + (u.1 : ZMod N) - (rad : ZMod N)
    min (x - c).val (c - x).val = distNat_fc u.1 rad := by
  intro x
  have hx1 : x - c = (u.1 : ZMod N) - (rad : ZMod N) := by dsimp only [x]; ring
  have hx2 : c - x = (rad : ZMod N) - (u.1 : ZMod N) := by dsimp only [x]; ring
  have hu := u.2
  rw [hx1, hx2]
  unfold distNat_fc
  by_cases hge : rad ≤ u.1
  · simp only [hge, ↓reduceIte]
    have hd_lt : u.1 - rad < N := by omega
    have hsub1 : ((u.1 : ZMod N) - (rad : ZMod N)) = ((u.1 - rad : ℕ) : ZMod N) := by
      rw [Nat.cast_sub hge]
    have hv1 : ((u.1 : ZMod N) - (rad : ZMod N)).val = u.1 - rad := by
      rw [hsub1, ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt]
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
      rw [hv2]
      omega
  · simp only [hge, ↓reduceIte]
    have hle : u.1 ≤ rad := by omega
    have hd_lt : rad - u.1 < N := by omega
    have hsub2 : ((rad : ZMod N) - (u.1 : ZMod N)) = ((rad - u.1 : ℕ) : ZMod N) := by
      rw [Nat.cast_sub hle]
    have hv2 : ((rad : ZMod N) - (u.1 : ZMod N)).val = rad - u.1 := by
      rw [hsub2, ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt]
    have hsub1 : ((u.1 : ZMod N) - (rad : ZMod N)) = ((N - (rad - u.1) : ℕ) : ZMod N) := by
      have h1 : (N - (rad - u.1)) + (rad - u.1) = N := by omega
      have hz : (((N - (rad - u.1) : ℕ) : ZMod N) + ((rad - u.1 : ℕ) : ZMod N)) = 0 := by
        norm_cast; rw [h1, ZMod.natCast_self]
      rw [Nat.cast_sub hle] at hz
      linear_combination -hz
    have hv1 : ((u.1 : ZMod N) - (rad : ZMod N)).val = N - (rad - u.1) := by
      rw [hsub1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hv1, hv2]
    omega

/-- 1D torus-cube coordinate inverse: if `min (x - c).val (c - x).val ≤ rad` with `2 * rad < N`,
there exists a unique `u : Fin (2 * rad + 1)` with `c + u - rad = x`. -/
private lemma zmod_cube_coord_surj_fc {N rad : ℕ} [NeZero N] (_hN : 2 * rad < N)
    (c x : ZMod N) (hx : min (x - c).val (c - x).val ≤ rad) :
    ∃ u : Fin (2 * rad + 1), c + (u.1 : ZMod N) - (rad : ZMod N) = x := by
  by_cases h1 : (x - c).val ≤ rad
  · refine ⟨⟨rad + (x - c).val, by omega⟩, ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  · have h2 : (c - x).val ≤ rad := by omega
    refine ⟨⟨rad - (c - x).val, by omega⟩, ?_⟩
    rw [Nat.cast_sub h2, ZMod.natCast_zmod_val]
    ring

/-- 1D torus-cube coordinate injectivity when `2 * rad < N`. -/
private lemma zmod_cube_coord_inj_fc {N rad : ℕ} [NeZero N] (hN : 2 * rad < N)
    (c : ZMod N) (u v : Fin (2 * rad + 1))
    (heq : c + (u.1 : ZMod N) - (rad : ZMod N) = c + (v.1 : ZMod N) - (rad : ZMod N)) :
    u = v := by
  have h1 : (u.1 : ZMod N) = (v.1 : ZMod N) := by linear_combination heq
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by have := u.2; omega), Nat.mod_eq_of_lt (by have := v.2; omega)] at hv
  exact Fin.ext hv

/-- 1D torus-step iff free-cube step for an interior coordinate `0 < u < 2 * rad`. -/
private lemma zmod_cube_step_iff_fc {N rad : ℕ} [NeZero N] (hN : 2 * rad < N)
    (c : ZMod N) (u v : Fin (2 * rad + 1)) (hu_lo : 0 < u.1) (hu_hi : u.1 < 2 * rad) :
    ((c + (v.1 : ZMod N) - (rad : ZMod N) = (c + (u.1 : ZMod N) - (rad : ZMod N)) + 1 ↔
        v.1 = u.1 + 1) ∧
     (c + (u.1 : ZMod N) - (rad : ZMod N) = (c + (v.1 : ZMod N) - (rad : ZMod N)) + 1 ↔
        u.1 = v.1 + 1)) := by
  have hv := v.2
  constructor
  · constructor
    · intro h
      have h1 : (v.1 : ZMod N) = ((u.1 + 1 : ℕ) : ZMod N) := by
        push_cast; linear_combination h
      have hval := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      exact hval
    · intro h; rw [h]; push_cast; ring
  · constructor
    · intro h
      have h1 : (u.1 : ZMod N) = ((v.1 + 1 : ℕ) : ZMod N) := by
        push_cast; linear_combination h
      by_cases htop : v.1 = 2 * rad
      · exfalso
        have hlt : v.1 + 1 ≤ N := by omega
        by_cases hEqN : v.1 + 1 = N
        · rw [hEqN, ZMod.natCast_self] at h1
          have hval := congrArg ZMod.val h1
          rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
          omega
        · have hval := congrArg ZMod.val h1
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
          omega
      · have hval := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        exact hval
    · intro h; rw [h]; push_cast; ring

/-- Exact 1D separation: if `min (x - c).val (c - x).val < rad`, then `x ± 1` has distance `≤ rad`. -/
private lemma zmod_cube_neighbor_le_fc {N rad : ℕ} [NeZero N] (hN : 2 * rad < N)
    (c x : ZMod N) (hx : min (x - c).val (c - x).val < rad) :
    min ((x + 1) - c).val (c - (x + 1)).val ≤ rad ∧
    min ((x - 1) - c).val (c - (x - 1)).val ≤ rad := by
  obtain ⟨u, hu⟩ := zmod_cube_coord_surj_fc hN c x hx.le
  have hdist := zmod_cube_dist_eq_fc hN c u
  rw [hu] at hdist
  have hu_in : 0 < u.1 ∧ u.1 < 2 * rad := by
    unfold distNat_fc at hdist
    have := u.2
    split_ifs at hdist <;> omega
  constructor
  · have hstep : x + 1 = c + ((⟨u.1 + 1, by omega⟩ : Fin (2 * rad + 1)).1 : ZMod N) - (rad : ZMod N) := by
      rw [← hu]; push_cast; ring
    rw [hstep, zmod_cube_dist_eq_fc hN c ⟨u.1 + 1, by omega⟩]
    unfold distNat_fc; split_ifs <;> omega
  · have hstep : x - 1 = c + ((⟨u.1 - 1, by omega⟩ : Fin (2 * rad + 1)).1 : ZMod N) - (rad : ZMod N) := by
      rw [← hu, Nat.cast_sub (by omega : 1 ≤ u.1)]; push_cast; ring
    rw [hstep, zmod_cube_dist_eq_fc hN c ⟨u.1 - 1, by omega⟩]
    unfold distNat_fc; split_ifs <;> omega

private lemma six_ite_sum_eq_fc {p1 p2 p3 p4 p5 p6 q : Prop}
    [Decidable p1] [Decidable p2] [Decidable p3] [Decidable p4] [Decidable p5] [Decidable p6]
    [Decidable q] (β : ℝ)
    (hiff : q ↔ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6)
    (h12 : ¬(p1 ∧ p2)) (h13 : ¬(p1 ∧ p3)) (h14 : ¬(p1 ∧ p4)) (h15 : ¬(p1 ∧ p5)) (h16 : ¬(p1 ∧ p6))
    (h23 : ¬(p2 ∧ p3)) (h24 : ¬(p2 ∧ p4)) (h25 : ¬(p2 ∧ p5)) (h26 : ¬(p2 ∧ p6))
    (h34 : ¬(p3 ∧ p4)) (h35 : ¬(p3 ∧ p5)) (h36 : ¬(p3 ∧ p6))
    (h45 : ¬(p4 ∧ p5)) (h46 : ¬(p4 ∧ p6)) (h56 : ¬(p5 ∧ p6)) :
    (if p1 then β else 0) + (if p2 then β else 0) + (if p3 then β else 0) +
    (if p4 then β else 0) + (if p5 then β else 0) + (if p6 then β else 0) =
    if q then β else 0 := by
  by_cases hp1 : p1
  · have hp2 : ¬p2 := fun h => h12 ⟨hp1, h⟩
    have hp3 : ¬p3 := fun h => h13 ⟨hp1, h⟩
    have hp4 : ¬p4 := fun h => h14 ⟨hp1, h⟩
    have hp5 : ¬p5 := fun h => h15 ⟨hp1, h⟩
    have hp6 : ¬p6 := fun h => h16 ⟨hp1, h⟩
    have hq : q := hiff.mpr (Or.inl hp1)
    simp [hp1, hp2, hp3, hp4, hp5, hp6, hq]
  · by_cases hp2 : p2
    · have hp3 : ¬p3 := fun h => h23 ⟨hp2, h⟩
      have hp4 : ¬p4 := fun h => h24 ⟨hp2, h⟩
      have hp5 : ¬p5 := fun h => h25 ⟨hp2, h⟩
      have hp6 : ¬p6 := fun h => h26 ⟨hp2, h⟩
      have hq : q := hiff.mpr (Or.inr (Or.inl hp2))
      simp [hp1, hp2, hp3, hp4, hp5, hp6, hq]
    · by_cases hp3 : p3
      · have hp4 : ¬p4 := fun h => h34 ⟨hp3, h⟩
        have hp5 : ¬p5 := fun h => h35 ⟨hp3, h⟩
        have hp6 : ¬p6 := fun h => h36 ⟨hp3, h⟩
        have hq : q := hiff.mpr (Or.inr (Or.inr (Or.inl hp3)))
        simp [hp1, hp2, hp3, hp4, hp5, hp6, hq]
      · by_cases hp4 : p4
        · have hp5 : ¬p5 := fun h => h45 ⟨hp4, h⟩
          have hp6 : ¬p6 := fun h => h46 ⟨hp4, h⟩
          have hq : q := hiff.mpr (Or.inr (Or.inr (Or.inr (Or.inl hp4))))
          simp [hp1, hp2, hp3, hp4, hp5, hp6, hq]
        · by_cases hp5 : p5
          · have hp6 : ¬p6 := fun h => h56 ⟨hp5, h⟩
            have hq : q := hiff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp5)))))
            simp [hp1, hp2, hp3, hp4, hp5, hp6, hq]
          · by_cases hp6 : p6
            · have hq : q := hiff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp6)))))
              simp [hp1, hp2, hp3, hp4, hp5, hp6, hq]
            · have hq : ¬q := fun h => by
                rcases hiff.mp h with h | h | h | h | h | h <;> contradiction
              simp [hp1, hp2, hp3, hp4, hp5, hp6, hq]

private lemma nat_dist_sum_eq_one_iff_fc (a1 b1 a2 b2 a3 b3 : ℕ) :
    ((if b1 ≤ a1 then a1 - b1 else b1 - a1) +
     (if b2 ≤ a2 then a2 - b2 else b2 - a2) +
     (if b3 ≤ a3 then a3 - b3 else b3 - a3) = 1) ↔
    (b1 = a1 + 1 ∧ b2 = a2 ∧ b3 = a3) ∨
    (a1 = b1 + 1 ∧ b2 = a2 ∧ b3 = a3) ∨
    (b1 = a1 ∧ b2 = a2 + 1 ∧ b3 = a3) ∨
    (b1 = a1 ∧ a2 = b2 + 1 ∧ b3 = a3) ∨
    (b1 = a1 ∧ b2 = a2 ∧ b3 = a3 + 1) ∨
    (b1 = a1 ∧ b2 = a2 ∧ a3 = b3 + 1) := by
  have hd : ∀ x y : ℕ, (if y ≤ x then x - y else y - x) = 0 ↔ x = y := fun x y => by
    split_ifs <;> omega
  have hd1 : ∀ x y : ℕ, (if y ≤ x then x - y else y - x) = 1 ↔ y = x + 1 ∨ x = y + 1 := fun x y => by
    split_ifs <;> omega
  set d1 := if b1 ≤ a1 then a1 - b1 else b1 - a1
  set d2 := if b2 ≤ a2 then a2 - b2 else b2 - a2
  set d3 := if b3 ≤ a3 then a3 - b3 else b3 - a3
  have hsum1 : d1 + d2 + d3 = 1 ↔ (d1 = 1 ∧ d2 = 0 ∧ d3 = 0) ∨ (d1 = 0 ∧ d2 = 1 ∧ d3 = 0) ∨ (d1 = 0 ∧ d2 = 0 ∧ d3 = 1) := by
    omega
  rw [hsum1, hd1 a1 b1, hd1 a2 b2, hd1 a3 b3, hd a1 b1, hd a2 b2, hd a3 b3]
  constructor
  · rintro (⟨h1 | h1, h2, h3⟩ | ⟨h1, h2 | h2, h3⟩ | ⟨h1, h2, h3 | h3⟩)
    · exact Or.inl ⟨h1, h2.symm, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h1, h2.symm, h3.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2, h3.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, h2, h3.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, h2.symm, h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1.symm, h2.symm, h3⟩))))
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨Or.inl h1, h2.symm, h3.symm⟩
    · exact Or.inl ⟨Or.inr h1, h2.symm, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, Or.inl h2, h3.symm⟩)
    · exact Or.inr (Or.inl ⟨h1.symm, Or.inr h2, h3.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, Or.inl h3⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, Or.inr h3⟩)

/-- Theorem 2 (standalone): Exact torus-cube → non-periodic free-cube local-specification
isomorphism (both unpinned and pinned-prefix, plus exact central `R × R` patch correspondence). -/
theorem torus_box_cube_to_free_cube_local_spec_iso_proof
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
    (hh_free : ∀ u, M_free.h u = h) :
    let Mbox := torusBoxModel W1 W2 W3 R hW1 hW2 hW3 hR β h hβ
    let Vfree := Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)
    let emb : Vfree → TorusBox W1 W2 W3 R := fun u =>
      (c.1 + (u.1.1 : ZMod (W1 * R)) - (rad : ZMod (W1 * R)),
       c.2.1 + (u.2.1.1 : ZMod (W2 * R)) - (rad : ZMod (W2 * R)),
       c.2.2 + (u.2.2.1 : ZMod (W3 * R)) - (rad : ZMod (W3 * R)))
    let Int_c : Finset (TorusBox W1 W2 W3 R) :=
      Finset.univ.filter (fun x =>
        min (x.1 - c.1).val (c.1 - x.1).val < rad ∧
        min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val < rad ∧
        min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val < rad)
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
    Disjoint Int_c Bd_c ∧
    (∀ x ∈ Int_c, ∀ y : TorusBox W1 W2 W3 R, y ∉ Int_c ∪ Bd_c → Mbox.J x y = 0) ∧
    ∃ (eInt : Int_c ≃ FreeInt) (eBd : Bd_c ≃ FreeBd),
      (∀ u : FreeInt, (eInt.symm u).1 = emb u.1) ∧
      (∀ u : FreeBd, (eBd.symm u).1 = emb u.1) ∧
      (∀ x y : Int_c, Mbox.J x.1 y.1 = M_free.J (eInt x).1 (eInt y).1) ∧
      (∀ (x : Int_c) (y : Bd_c), Mbox.J x.1 y.1 = M_free.J (eInt x).1 (eBd y).1) ∧
      (∀ x : Int_c, Mbox.h x.1 = M_free.h (eInt x).1) ∧
      (∀ (C : Finset (TorusBox W1 W2 W3 R)) (τ : SpinConfig C),
        let C_free : Finset Vfree := Finset.univ.filter (fun u => emb u ∈ C)
        let τ_free : SpinConfig C_free := fun u => τ ⟨emb u.1, (Finset.mem_filter.mp u.2).2⟩
        let M_pin := pinnedPrefixModel Mbox C τ
        let M_free_pin := pinnedPrefixModel M_free C_free τ_free
        (∀ x y : Int_c, M_pin.J x.1 y.1 = M_free_pin.J (eInt x).1 (eInt y).1) ∧
        (∀ (x : Int_c) (y : Bd_c), M_pin.J x.1 y.1 = M_free_pin.J (eInt x).1 (eBd y).1) ∧
        (∀ x : Int_c, M_pin.h x.1 = M_free_pin.h (eInt x).1)) ∧
      (∀ (i1 i2 : ℕ), i1 < W1 → i2 < W2 → R ≤ rad →
        c.1 = ((i1 * R : ℕ) : ZMod (W1 * R)) → c.2.1 = ((i2 * R : ℕ) : ZMod (W2 * R)) →
        let PatchFree : Finset Vfree := Finset.univ.filter (fun u =>
          rad ≤ u.1.1 ∧ u.1.1 < rad + R ∧ rad ≤ u.2.1.1 ∧ u.2.1.1 < rad + R ∧ u.2.2.1 = rad)
        PatchFree ⊆ FreeInt ∧
        ∀ x : Int_c,
          (x.1.2.2 = c.2.2 ∧ x.1.1.val / R = i1 ∧ x.1.2.1.val / R = i2) ↔
            (eInt x).1 ∈ PatchFree) := by
  intro Mbox Vfree emb Int_c Bd_c FreeInt FreeBd
  have hemb_inj : Function.Injective emb := by
    intro ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg (fun p : TorusBox W1 W2 W3 R => p.2.1) hEq
    have h3 := congrArg (fun p : TorusBox W1 W2 W3 R => p.2.2) hEq
    exact Prod.ext (zmod_cube_coord_inj_fc hfit1 c.1 u1 v1 h1)
      (Prod.ext (zmod_cube_coord_inj_fc hfit2 c.2.1 u2 v2 h2)
        (zmod_cube_coord_inj_fc hfit3 c.2.2 u3 v3 h3))
  -- Exact image characterizations for `Int_c`, `Bd_c`, and `Int_c ∪ Bd_c`
  have hemb_mem_Int : ∀ u : Vfree, emb u ∈ Int_c ↔ u ∈ FreeInt := by
    intro u
    have d1 := zmod_cube_dist_eq_fc hfit1 c.1 u.1
    have d2 := zmod_cube_dist_eq_fc hfit2 c.2.1 u.2.1
    have d3 := zmod_cube_dist_eq_fc hfit3 c.2.2 u.2.2
    simp only [Int_c, FreeInt, Finset.mem_filter, Finset.mem_univ, true_and, emb]
    rw [d1, d2, d3]
    unfold distNat_fc
    have h1 := u.1.2; have h2 := u.2.1.2; have h3 := u.2.2.2
    split_ifs <;> omega
  have hemb_mem_Bd : ∀ u : Vfree, emb u ∈ Bd_c ↔ u ∈ FreeBd := by
    intro u
    have d1 := zmod_cube_dist_eq_fc hfit1 c.1 u.1
    have d2 := zmod_cube_dist_eq_fc hfit2 c.2.1 u.2.1
    have d3 := zmod_cube_dist_eq_fc hfit3 c.2.2 u.2.2
    simp only [Bd_c, FreeBd, Finset.mem_filter, Finset.mem_univ, true_and, emb]
    rw [d1, d2, d3]
    unfold distNat_fc
    have h1 := u.1.2; have h2 := u.2.1.2; have h3 := u.2.2.2
    split_ifs <;> omega
  have hemb_surj_closed : ∀ x : TorusBox W1 W2 W3 R,
      x ∈ Int_c ∪ Bd_c ↔ ∃ u : Vfree, emb u = x := by
    intro x
    constructor
    · intro hx
      have hle : min (x.1 - c.1).val (c.1 - x.1).val ≤ rad ∧
          min (x.2.1 - c.2.1).val (c.2.1 - x.2.1).val ≤ rad ∧
          min (x.2.2 - c.2.2).val (c.2.2 - x.2.2).val ≤ rad := by
        rcases Finset.mem_union.mp hx with hI | hB
        · have h := (Finset.mem_filter.mp hI).2
          exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
        · have h := (Finset.mem_filter.mp hB).2
          exact ⟨h.1, h.2.1, h.2.2.1⟩
      obtain ⟨u1, hu1⟩ := zmod_cube_coord_surj_fc hfit1 c.1 x.1 hle.1
      obtain ⟨u2, hu2⟩ := zmod_cube_coord_surj_fc hfit2 c.2.1 x.2.1 hle.2.1
      obtain ⟨u3, hu3⟩ := zmod_cube_coord_surj_fc hfit3 c.2.2 x.2.2 hle.2.2
      exact ⟨(u1, u2, u3), Prod.ext hu1 (Prod.ext hu2 hu3)⟩
    · rintro ⟨u, rfl⟩
      rw [Finset.mem_union, hemb_mem_Int, hemb_mem_Bd]
      have h1 := u.1.2; have h2 := u.2.1.2; have h3 := u.2.2.2
      simp only [FreeInt, FreeBd, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  -- Disjointness & separation in `Mbox`
  have hdisj : Disjoint Int_c Bd_c := by
    rw [Finset.disjoint_left]
    intro x hI hB
    exact (Finset.mem_filter.mp hB).2.2.2.2 (Finset.mem_filter.mp hI).2
  have hsep : ∀ x ∈ Int_c, ∀ y : TorusBox W1 W2 W3 R, y ∉ Int_c ∪ Bd_c → Mbox.J x y = 0 := by
    intro x hx y hy
    have hI := (Finset.mem_filter.mp hx).2
    have hmem_of_le : ∀ z : TorusBox W1 W2 W3 R,
        min (z.1 - c.1).val (c.1 - z.1).val ≤ rad →
        min (z.2.1 - c.2.1).val (c.2.1 - z.2.1).val ≤ rad →
        min (z.2.2 - c.2.2).val (c.2.2 - z.2.2).val ≤ rad → z ∈ Int_c ∪ Bd_c := by
      intro z hz1 hz2 hz3
      rw [Finset.mem_union]
      by_cases hlt : min (z.1 - c.1).val (c.1 - z.1).val < rad ∧
          min (z.2.1 - c.2.1).val (c.2.1 - z.2.1).val < rad ∧
          min (z.2.2 - c.2.2).val (c.2.2 - z.2.2).val < rad
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, hz2, hz3, hlt⟩)
    have h1 := zmod_cube_neighbor_le_fc hfit1 c.1 x.1 hI.1
    have h2 := zmod_cube_neighbor_le_fc hfit2 c.2.1 x.2.1 hI.2.1
    have h3 := zmod_cube_neighbor_le_fc hfit3 c.2.2 x.2.2 hI.2.2
    have hne1 : y ≠ (x.1 + 1, x.2.1, x.2.2) := fun heq =>
      hy (heq ▸ hmem_of_le _ h1.1 hI.2.1.le hI.2.2.le)
    have hne2 : x ≠ (y.1 + 1, y.2.1, y.2.2) := fun heq => by
      have hy_eq : y = (x.1 - 1, x.2.1, x.2.2) := by
        rcases x with ⟨a, b, d⟩; rcases y with ⟨a', b', d'⟩
        simp only [Prod.mk.injEq] at heq ⊢
        exact ⟨by linear_combination -heq.1, heq.2.1.symm, heq.2.2.symm⟩
      exact hy (hy_eq ▸ hmem_of_le _ h1.2 hI.2.1.le hI.2.2.le)
    have hne3 : y ≠ (x.1, x.2.1 + 1, x.2.2) := fun heq =>
      hy (heq ▸ hmem_of_le _ hI.1.le h2.1 hI.2.2.le)
    have hne4 : x ≠ (y.1, y.2.1 + 1, y.2.2) := fun heq => by
      have hy_eq : y = (x.1, x.2.1 - 1, x.2.2) := by
        rcases x with ⟨a, b, d⟩; rcases y with ⟨a', b', d'⟩
        simp only [Prod.mk.injEq] at heq ⊢
        exact ⟨heq.1.symm, by linear_combination -heq.2.1, heq.2.2.symm⟩
      exact hy (hy_eq ▸ hmem_of_le _ hI.1.le h2.2 hI.2.2.le)
    have hne5 : y ≠ (x.1, x.2.1, x.2.2 + 1) := fun heq =>
      hy (heq ▸ hmem_of_le _ hI.1.le hI.2.1.le h3.1)
    have hne6 : x ≠ (y.1, y.2.1, y.2.2 + 1) := fun heq => by
      have hy_eq : y = (x.1, x.2.1, x.2.2 - 1) := by
        rcases x with ⟨a, b, d⟩; rcases y with ⟨a', b', d'⟩
        simp only [Prod.mk.injEq] at heq ⊢
        exact ⟨heq.1.symm, heq.2.1.symm, by linear_combination -heq.2.2⟩
      exact hy (hy_eq ▸ hmem_of_le _ hI.1.le hI.2.1.le h3.2)
    simp [Mbox, torusBoxModel, hne1, hne2, hne3, hne4, hne5, hne6]
  -- Exact coupling match for `u ∈ FreeInt` and any `v : Vfree`
  have hJ_emb : ∀ u : Vfree, u ∈ FreeInt → ∀ v : Vfree, Mbox.J (emb u) (emb v) = M_free.J u v := by
    intro u hu v
    have huI := (Finset.mem_filter.mp hu).2
    have s1 := zmod_cube_step_iff_fc hfit1 c.1 u.1 v.1 huI.1 huI.2.1
    have s2 := zmod_cube_step_iff_fc hfit2 c.2.1 u.2.1 v.2.1 huI.2.2.1 huI.2.2.2.1
    have s3 := zmod_cube_step_iff_fc hfit3 c.2.2 u.2.2 v.2.2 huI.2.2.2.2.1 huI.2.2.2.2.2
    have eq1 : (emb v).1 = (emb u).1 ↔ v.1.1 = u.1.1 :=
      ⟨fun h => congrArg Fin.val (zmod_cube_coord_inj_fc hfit1 c.1 v.1 u.1 h),
       fun h => by dsimp only [emb]; rw [h]⟩
    have eq2 : (emb v).2.1 = (emb u).2.1 ↔ v.2.1.1 = u.2.1.1 :=
      ⟨fun h => congrArg Fin.val (zmod_cube_coord_inj_fc hfit2 c.2.1 v.2.1 u.2.1 h),
       fun h => by dsimp only [emb]; rw [h]⟩
    have eq3 : (emb v).2.2 = (emb u).2.2 ↔ v.2.2.1 = u.2.2.1 :=
      ⟨fun h => congrArg Fin.val (zmod_cube_coord_inj_fc hfit3 c.2.2 v.2.2 u.2.2 h),
       fun h => by dsimp only [emb]; rw [h]⟩
    have c1 : (emb v = ((emb u).1 + 1, (emb u).2.1, (emb u).2.2)) ↔
        (v.1.1 = u.1.1 + 1 ∧ v.2.1.1 = u.2.1.1 ∧ v.2.2.1 = u.2.2.1) := by
      rw [Prod.ext_iff, Prod.ext_iff]; exact and_congr s1.1 (and_congr eq2 eq3)
    have c2 : (emb u = ((emb v).1 + 1, (emb v).2.1, (emb v).2.2)) ↔
        (u.1.1 = v.1.1 + 1 ∧ v.2.1.1 = u.2.1.1 ∧ v.2.2.1 = u.2.2.1) := by
      rw [Prod.ext_iff, Prod.ext_iff]
      exact and_congr s1.2 (and_congr (by rw [eq_comm]; exact eq2) (by rw [eq_comm]; exact eq3))
    have c3 : (emb v = ((emb u).1, (emb u).2.1 + 1, (emb u).2.2)) ↔
        (v.1.1 = u.1.1 ∧ v.2.1.1 = u.2.1.1 + 1 ∧ v.2.2.1 = u.2.2.1) := by
      rw [Prod.ext_iff, Prod.ext_iff]; exact and_congr eq1 (and_congr s2.1 eq3)
    have c4 : (emb u = ((emb v).1, (emb v).2.1 + 1, (emb v).2.2)) ↔
        (v.1.1 = u.1.1 ∧ u.2.1.1 = v.2.1.1 + 1 ∧ v.2.2.1 = u.2.2.1) := by
      rw [Prod.ext_iff, Prod.ext_iff]
      exact and_congr (by rw [eq_comm]; exact eq1) (and_congr s2.2 (by rw [eq_comm]; exact eq3))
    have c5 : (emb v = ((emb u).1, (emb u).2.1, (emb u).2.2 + 1)) ↔
        (v.1.1 = u.1.1 ∧ v.2.1.1 = u.2.1.1 ∧ v.2.2.1 = u.2.2.1 + 1) := by
      rw [Prod.ext_iff, Prod.ext_iff]; exact and_congr eq1 (and_congr eq2 s3.1)
    have c6 : (emb u = ((emb v).1, (emb v).2.1, (emb v).2.2 + 1)) ↔
        (v.1.1 = u.1.1 ∧ v.2.1.1 = u.2.1.1 ∧ u.2.2.1 = v.2.2.1 + 1) := by
      rw [Prod.ext_iff, Prod.ext_iff]
      exact and_congr (by rw [eq_comm]; exact eq1) (and_congr (by rw [eq_comm]; exact eq2) s3.2)
    rw [hJ_free u v]
    change (if emb v = ((emb u).1 + 1, (emb u).2.1, (emb u).2.2) then β else 0) +
      (if emb u = ((emb v).1 + 1, (emb v).2.1, (emb v).2.2) then β else 0) +
      (if emb v = ((emb u).1, (emb u).2.1 + 1, (emb u).2.2) then β else 0) +
      (if emb u = ((emb v).1, (emb v).2.1 + 1, (emb v).2.2) then β else 0) +
      (if emb v = ((emb u).1, (emb u).2.1, (emb u).2.2 + 1) then β else 0) +
      (if emb u = ((emb v).1, (emb v).2.1, (emb v).2.2 + 1) then β else 0) = _
    simp only [c1, c2, c3, c4, c5, c6]
    refine six_ite_sum_eq_fc β (nat_dist_sum_eq_one_iff_fc u.1.1 v.1.1 u.2.1.1 v.2.1.1 u.2.2.1 v.2.2.1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  -- Construct `eInt : Int_c ≃ FreeInt` and `eBd : Bd_c ≃ FreeBd`
  have hex_Int : ∀ x : Int_c, ∃! u : FreeInt, emb u.1 = x.1 := by
    intro x
    obtain ⟨u, hu⟩ := (hemb_surj_closed x.1).mp (Finset.mem_union_left Bd_c x.2)
    have huI : u ∈ FreeInt := (hemb_mem_Int u).mp (hu.symm ▸ x.2)
    refine ⟨⟨u, huI⟩, hu, fun v hv => Subtype.ext (hemb_inj (hv.trans hu.symm))⟩
  have hex_Bd : ∀ x : Bd_c, ∃! u : FreeBd, emb u.1 = x.1 := by
    intro x
    obtain ⟨u, hu⟩ := (hemb_surj_closed x.1).mp (Finset.mem_union_right Int_c x.2)
    have huB : u ∈ FreeBd := (hemb_mem_Bd u).mp (hu.symm ▸ x.2)
    refine ⟨⟨u, huB⟩, hu, fun v hv => Subtype.ext (hemb_inj (hv.trans hu.symm))⟩
  let eInt : Int_c ≃ FreeInt :=
    { toFun := fun x => (hex_Int x).choose
      invFun := fun u => ⟨emb u.1, (hemb_mem_Int u.1).mpr u.2⟩
      left_inv := fun x => Subtype.ext (hex_Int x).choose_spec.1
      right_inv := fun u => ((hex_Int ⟨emb u.1, (hemb_mem_Int u.1).mpr u.2⟩).choose_spec.2 u rfl).symm }
  let eBd : Bd_c ≃ FreeBd :=
    { toFun := fun x => (hex_Bd x).choose
      invFun := fun u => ⟨emb u.1, (hemb_mem_Bd u.1).mpr u.2⟩
      left_inv := fun x => Subtype.ext (hex_Bd x).choose_spec.1
      right_inv := fun u => ((hex_Bd ⟨emb u.1, (hemb_mem_Bd u.1).mpr u.2⟩).choose_spec.2 u rfl).symm }
  have heInt_emb : ∀ x : Int_c, emb (eInt x).1 = x.1 := fun x => (hex_Int x).choose_spec.1
  have heBd_emb : ∀ y : Bd_c, emb (eBd y).1 = y.1 := fun y => (hex_Bd y).choose_spec.1
  have hJin : ∀ x y : Int_c, Mbox.J x.1 y.1 = M_free.J (eInt x).1 (eInt y).1 := fun x y => by
    rw [← heInt_emb x, ← heInt_emb y]
    exact hJ_emb (eInt x).1 (eInt x).2 (eInt y).1
  have hJbd : ∀ (x : Int_c) (y : Bd_c), Mbox.J x.1 y.1 = M_free.J (eInt x).1 (eBd y).1 := fun x y => by
    rw [← heInt_emb x, ← heBd_emb y]
    exact hJ_emb (eInt x).1 (eInt x).2 (eBd y).1
  have hhin : ∀ x : Int_c, Mbox.h x.1 = M_free.h (eInt x).1 := fun x => by
    rw [hh_free]; rfl
  refine ⟨hdisj, hsep, eInt, eBd, fun _ => rfl, fun _ => rfl, hJin, hJbd, hhin, ?_, ?_⟩
  · -- Pinned-prefix local-specification preservation
    intro C τ
    dsimp only
    let C_free : Finset Vfree := Finset.univ.filter (fun u => emb u ∈ C)
    let τ_free : SpinConfig C_free := fun u => τ ⟨emb u.1, (Finset.mem_filter.mp u.2).2⟩
    have hC_iff : ∀ u : Vfree, emb u ∈ C ↔ u ∈ C_free := fun u => by simp [C_free]
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [pinnedPrefixModel, Finset.mem_filter, Finset.mem_univ, true_and,
        heInt_emb, hJin]
    · intro x y
      simp only [pinnedPrefixModel, Finset.mem_filter, Finset.mem_univ, true_and,
        heInt_emb, heBd_emb, hJbd]
    · intro x
      change (if x.1 ∈ C then 0 else Mbox.h x.1 + ∑ z ∈ C.attach, Mbox.J x.1 z.1 * spinVal (τ z)) =
        (if (eInt x).1 ∈ C_free then 0 else M_free.h (eInt x).1 + ∑ z ∈ C_free.attach, M_free.J (eInt x).1 z.1 * spinVal (τ_free z))
      have hxC : x.1 ∈ C ↔ (eInt x).1 ∈ C_free := by rw [← heInt_emb x, hC_iff]
      by_cases hmem : x.1 ∈ C
      · simp only [hmem, hxC.mp hmem, ↓reduceIte]
      · simp only [hmem, hxC.not.mp hmem, ↓reduceIte]
        rw [hhin x]
        congr 1
        -- Restrict `∑ z ∈ C.attach` to `z.1 ∈ Int_c ∪ Bd_c`, then reindex by `emb` onto `C_free.attach`
        let C_in := C.attach.filter (fun z : C => z.1 ∈ Int_c ∪ Bd_c)
        have hsum_restrict :
            (∑ z ∈ C.attach, Mbox.J x.1 z.1 * spinVal (τ z)) =
            ∑ z ∈ C_in, Mbox.J x.1 z.1 * spinVal (τ z) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz_not => ?_
          have hz_out : z.1 ∉ Int_c ∪ Bd_c := by
            intro h; exact hz_not (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩)
          rw [hsep x.1 x.2 z.1 hz_out, zero_mul]
        rw [hsum_restrict]
        symm
        refine Finset.sum_nbij (fun u : C_free => (⟨emb u.1, (Finset.mem_filter.mp u.2).2⟩ : C))
          ?_ ?_ ?_ ?_
        · intro u _
          exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (hemb_surj_closed (emb u.1)).mpr ⟨u.1, rfl⟩⟩
        · intro u₁ _ u₂ _ hEq
          exact Subtype.ext (hemb_inj (congrArg Subtype.val hEq))
        · intro z hz
          have hz_mem := (Finset.mem_filter.mp hz).2
          obtain ⟨u, hu⟩ := (hemb_surj_closed z.1).mp hz_mem
          have huC : u ∈ C_free := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.symm ▸ z.2⟩
          exact ⟨⟨u, huC⟩, Finset.mem_attach _ _, Subtype.ext hu⟩
        · intro u _
          rw [← heInt_emb x, hJ_emb (eInt x).1 (eInt x).2 u.1]
  · -- Central `R × R × 1` grid patch correspondence
    intro i1 i2 hi1 hi2 hR_rad hc1 hc2
    dsimp only
    let PatchFree : Finset Vfree := Finset.univ.filter (fun u =>
      rad ≤ u.1.1 ∧ u.1.1 < rad + R ∧ rad ≤ u.2.1.1 ∧ u.2.1.1 < rad + R ∧ u.2.2.1 = rad)
    have hsub : PatchFree ⊆ FreeInt := by
      intro u hu
      have hp := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      omega
    refine ⟨hsub, fun x => ?_⟩
    have hx_emb : x.1 = emb (eInt x).1 := (heInt_emb x).symm
    have h1_iff : x.1.1.val / R = i1 ↔ (rad ≤ (eInt x).1.1.1 ∧ (eInt x).1.1.1 < rad + R) := by
      rw [hx_emb]
      dsimp only [emb]
      rw [hc1]
      have hu := (eInt x).1.1.2
      have hRpos : 0 < R := by omega
      constructor
      · intro hq
        have hlt_N : i1 * R + ((i1 * R : ℕ) + ((eInt x).1.1.1 : ZMod (W1 * R)) - (rad : ZMod (W1 * R))).val % R < W1 * R := by
          have hmod := Nat.mod_lt (((i1 * R : ℕ) + ((eInt x).1.1.1 : ZMod (W1 * R)) - (rad : ZMod (W1 * R))).val) hRpos
          have : (i1 + 1) * R ≤ W1 * R := Nat.mul_le_mul_right R (by omega)
          nlinarith
        have hdiv_mod := Nat.div_add_mod (((i1 * R : ℕ) + ((eInt x).1.1.1 : ZMod (W1 * R)) - (rad : ZMod (W1 * R))).val) R
        rw [hq] at hdiv_mod
        set r := (((i1 * R : ℕ) + ((eInt x).1.1.1 : ZMod (W1 * R)) - (rad : ZMod (W1 * R))).val) % R
        have hr_lt : r < R := Nat.mod_lt _ hRpos
        have hz_eq : ((i1 * R : ℕ) : ZMod (W1 * R)) + ((eInt x).1.1.1 : ZMod (W1 * R)) - (rad : ZMod (W1 * R)) =
            ((i1 * R + r : ℕ) : ZMod (W1 * R)) := by
          have := congrArg (Nat.cast (R := ZMod (W1 * R))) hdiv_mod
          rw [ZMod.natCast_zmod_val] at this
          simpa only [mul_comm R i1] using this.symm
        have hu_eq : ((eInt x).1.1.1 : ZMod (W1 * R)) = ((rad + r : ℕ) : ZMod (W1 * R)) := by
          push_cast at hz_eq ⊢; linear_combination hz_eq
        have hval := congrArg ZMod.val hu_eq
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · rintro ⟨hlo, hhi⟩
        have hcast : ((i1 * R : ℕ) : ZMod (W1 * R)) + ((eInt x).1.1.1 : ZMod (W1 * R)) - (rad : ZMod (W1 * R)) =
            ((i1 * R + ((eInt x).1.1.1 - rad) : ℕ) : ZMod (W1 * R)) := by
          rw [Nat.cast_add, Nat.cast_sub hlo]; ring
        have hlt : i1 * R + ((eInt x).1.1.1 - rad) < W1 * R := by
          have h1 : (i1 + 1) * R ≤ W1 * R := Nat.mul_le_mul_right R (by omega)
          have h2 : (i1 + 1) * R = i1 * R + R := by ring
          omega
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
          mul_comm _ R, Nat.mul_add_div hRpos, Nat.div_eq_of_lt (by omega), add_zero]
    have h2_iff : x.1.2.1.val / R = i2 ↔ (rad ≤ (eInt x).1.2.1.1 ∧ (eInt x).1.2.1.1 < rad + R) := by
      rw [hx_emb]
      dsimp only [emb]
      rw [hc2]
      have hu := (eInt x).1.2.1.2
      have hRpos : 0 < R := by omega
      constructor
      · intro hq
        have hdiv_mod := Nat.div_add_mod (((i2 * R : ℕ) + ((eInt x).1.2.1.1 : ZMod (W2 * R)) - (rad : ZMod (W2 * R))).val) R
        rw [hq] at hdiv_mod
        set r := (((i2 * R : ℕ) + ((eInt x).1.2.1.1 : ZMod (W2 * R)) - (rad : ZMod (W2 * R))).val) % R
        have hr_lt : r < R := Nat.mod_lt _ hRpos
        have hz_eq : ((i2 * R : ℕ) : ZMod (W2 * R)) + ((eInt x).1.2.1.1 : ZMod (W2 * R)) - (rad : ZMod (W2 * R)) =
            ((i2 * R + r : ℕ) : ZMod (W2 * R)) := by
          have := congrArg (Nat.cast (R := ZMod (W2 * R))) hdiv_mod
          rw [ZMod.natCast_zmod_val] at this
          simpa only [mul_comm R i2] using this.symm
        have hu_eq : ((eInt x).1.2.1.1 : ZMod (W2 * R)) = ((rad + r : ℕ) : ZMod (W2 * R)) := by
          push_cast at hz_eq ⊢; linear_combination hz_eq
        have hval := congrArg ZMod.val hu_eq
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · rintro ⟨hlo, hhi⟩
        have hcast : ((i2 * R : ℕ) : ZMod (W2 * R)) + ((eInt x).1.2.1.1 : ZMod (W2 * R)) - (rad : ZMod (W2 * R)) =
            ((i2 * R + ((eInt x).1.2.1.1 - rad) : ℕ) : ZMod (W2 * R)) := by
          rw [Nat.cast_add, Nat.cast_sub hlo]; ring
        have hlt : i2 * R + ((eInt x).1.2.1.1 - rad) < W2 * R := by
          have h1 : (i2 + 1) * R ≤ W2 * R := Nat.mul_le_mul_right R (by omega)
          have h2 : (i2 + 1) * R = i2 * R + R := by ring
          omega
        rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
          mul_comm _ R, Nat.mul_add_div hRpos, Nat.div_eq_of_lt (by omega), add_zero]
    have h3_iff : x.1.2.2 = c.2.2 ↔ (eInt x).1.2.2.1 = rad := by
      rw [hx_emb]
      dsimp only [emb]
      have hu := (eInt x).1.2.2.2
      constructor
      · intro hEq
        have hz : ((eInt x).1.2.2.1 : ZMod (W3 * R)) = (rad : ZMod (W3 * R)) := by
          linear_combination hEq
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        exact hval
      · intro hEq; rw [hEq]; ring
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1_iff, h2_iff, h3_iff]
    exact ⟨fun ⟨a, b, c⟩ => ⟨b.1, b.2, c.1, c.2, a⟩,
           fun ⟨b1, b2, c1, c2, a⟩ => ⟨a, ⟨b1, b2⟩, ⟨c1, c2⟩⟩⟩

/-! ### Part 3: Section 4 (torus spectrum) (`#110`) Discharge Directly from Concrete Non-Periodic Free `ℤ³` Cubes -/

/-- Theorem 3 (Section 4 (torus spectrum) `#110` without existential `(V_ref, M_ref, eInt, eBd)` and without the
hypothesis `∀ t, ∃ eInt eBd`):
States bulk Gibbs local matching and Huang Cor. 14.10 directly on the concrete non-periodic free
`ℤ³` cube `M_free` (with central `R × R × 1` patch `CenterPatch2D`) and `pinnedPrefixModel M_free C_free τ_free`,
feeds Theorem 2's explicit torus-to-free-cube bijections directly into `#110`, and discharges BOTH
`#103`'s `h_local_mid_small` (with `M_bd = c_hi / c_lo ≥ 1`) AND `#103`'s `hlocal_dlr`. -/
theorem sec4_group3_discharge_from_concrete_free_cube_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (hm : 0 < m)
    (E : ∀ ν : ℝ, 0 < ν → ν < m → ExteriorComparisonSystem reg seq)
    (hE_ν : ∀ ν (h1 : 0 < ν) (h2 : ν < m), (E ν h1 h2).ν = ν)
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi)
    (k_loc w_loc : ℕ)
    -- Part A: Bulk Gibbs match & Huang Cor. 14.10 directly on concrete non-periodic free `ℤ³` cubes
    (h_mid_free_cube_and_huang :
      ∀ (h1 : 0 < m / 2) (h2 : m / 2 < m),
        let E_half := E (m / 2) h1 h2
        ∀ (K w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          1 ≤ K → w_loc ≤ w → k_loc ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          16 ≤ lw →
          let R := seq.R k
          let d : ℝ := (lw : ℝ) / 8
          let r_L : ℕ := (lw * R + 7) / 8
          let r_s : ℕ := 4 * R
          let VL := Fin (2 * r_L + 1) × Fin (2 * r_L + 1) × Fin (2 * r_L + 1)
          let Vs := Fin (2 * r_s + 1) × Fin (2 * r_s + 1) × Fin (2 * r_s + 1)
          let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
          let FreeBd_L : Finset VL := Finset.univ.filter (fun u =>
            u.1.1 = 0 ∨ u.1.1 = 2 * r_L ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * r_L ∨
            u.2.2.1 = 0 ∨ u.2.2.1 = 2 * r_L)
          let Patch_L : Finset VL := Finset.univ.filter (fun u =>
            r_L ≤ u.1.1 ∧ u.1.1 < r_L + R ∧ r_L ≤ u.2.1.1 ∧ u.2.1.1 < r_L + R ∧ u.2.2.1 = r_L)
          let FreeBd_s : Finset Vs := Finset.univ.filter (fun u =>
            u.1.1 = 0 ∨ u.1.1 = 2 * r_s ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * r_s ∨
            u.2.2.1 = 0 ∨ u.2.2.1 = 2 * r_s)
          let Patch_s : Finset Vs := Finset.univ.filter (fun u =>
            r_s ≤ u.1.1 ∧ u.1.1 < r_s + R ∧ r_s ≤ u.2.1.1 ∧ u.2.1.1 < r_s + R ∧ u.2.2.1 = r_s)
          ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → 2 * lw ≤ t →
            letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
            letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 (seq.R_ge_three k)
            letI : NeZero (t * R) := neZero_mul_of_ge ht (seq.R_ge_three k)
            -- (A1) Unpinned midpoint cubes: bulk Gibbs match on concrete non-periodic free `r_L`-cube
            (∀ (M_free_L : FiniteIsingModel VL),
              (∀ u v : VL, M_free_L.J u v =
                if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
                then seq.β k else 0) →
              (∀ u : VL, M_free_L.h u = seq.h k) →
              ∀ _b : Fin (2 * (w1 * w2)),
                ∃ (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
                  (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
                  (D_L : BIdx → Set (E_half.Ω k)),
                  (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧
                    0 < (E_half.prob k (A_L u)).toReal) ∧
                  (∀ idx : BIdx,
                    @MeasurableSet (E_half.Ω k)
                      (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                    0 < (E_half.prob k (D_L idx)).toReal) ∧
                  (∀ (u : Bool) (b_ref : SpinConfig FreeBd_L),
                    ∃ idx : BIdx,
                      M_free_L.condExpect FreeBd_L b_ref
                        (fun σ => if ∀ v : Patch_L, σ v.1 = u then (1 : ℝ) else 0) =
                      (E_half.prob k (A_L u ∩ D_L idx)).toReal /
                        (E_half.prob k (D_L idx)).toReal)) ∧
            -- (A2) Pinned small `4 R`-cubes: Huang Cor. 14.10 directly on `pinnedPrefixModel M_free_s C_free τ_free`
            (∀ (M_free_s : FiniteIsingModel Vs),
              (∀ u v : Vs, M_free_s.J u v =
                if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
                then seq.β k else 0) →
              (∀ u : Vs, M_free_s.h u = seq.h k) →
              ∀ (i : SpinConfig (torusBoxRow0 w1 w2 t R)) (a : Fin (w1 * w2)),
                let A_pat : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a' =>
                  let ij := finProdFinEquiv.symm a'
                  Finset.univ.filter (fun x => x.2.2 = 0 ∧ x.1.val / R = ij.1.1 ∧ x.2.1.val / R = ij.2.1)
                ∀ (hA_union : Finset.univ.biUnion A_pat = torusBoxRow0 w1 w2 t R),
                  let ij := finProdFinEquiv.symm a
                  let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
                  let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
                  let emb_s : Vs → TorusBox w1 w2 t R := fun u =>
                    (c1 + (u.1.1 : ZMod (w1 * R)) - (r_s : ZMod (w1 * R)),
                     c2 + (u.2.1.1 : ZMod (w2 * R)) - (r_s : ZMod (w2 * R)),
                     (0 : ZMod (t * R)) + (u.2.2.1 : ZMod (t * R)) - (r_s : ZMod (t * R)))
                  let C_a := prefixSubset A_pat a.1
                  let τ_a := restrictToPrefix A_pat hA_union i a.1
                  let C_free : Finset Vs := Finset.univ.filter (fun u => emb_s u ∈ C_a)
                  let τ_free : SpinConfig C_free := fun u => τ_a ⟨emb_s u.1, (Finset.mem_filter.mp u.2).2⟩
                  let M_s_pin := pinnedPrefixModel M_free_s C_free τ_free
                  ∀ (τD_free : SpinConfig Patch_s),
                    (∀ u : Patch_s, ∀ (hmem : emb_s u.1 ∈ torusBoxRow0 w1 w2 t R),
                      τD_free u = i ⟨emb_s u.1, hmem⟩) →
                    ∀ b_ref : SpinConfig FreeBd_s,
                      c_lo * (∑ σ ∈ pinConfigs Patch_s τD_free, M_s_pin.prob σ) *
                          (∑ σ ∈ pinConfigs FreeBd_s b_ref, M_s_pin.prob σ) ≤
                        M_s_pin.jointMarginalProb Patch_s FreeBd_s τD_free b_ref ∧
                      M_s_pin.jointMarginalProb Patch_s FreeBd_s τD_free b_ref ≤
                        c_hi * (∑ σ ∈ pinConfigs Patch_s τD_free, M_s_pin.prob σ) *
                          (∑ σ ∈ pinConfigs FreeBd_s b_ref, M_s_pin.prob σ)))
    -- Part B: Square-torus cubes — bulk Gibbs match directly on the SINGLE concrete non-periodic free `rad`-cube
    -- (no hypothesis `∀ t, ∃ eInt eBd`)
    (h_square_free_cube :
      ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < m),
        ∃ k_pat w_pat : ℕ,
          ∀ (k w : ℕ) (_hw : 1 ≤ w), k_pat ≤ k → max w_pat 8 ≤ w →
            let R : ℕ := seq.R k
            let l : ℕ := w / 4
            let d : ℝ := (l : ℝ) - 1
            let rad : ℕ := (l - 1) * R
            let Vfree := Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1)
            let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
            let RefBd : Finset Vfree :=
              Finset.univ.filter (fun u =>
                u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨
                u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
                u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
            let PatchFree : Finset Vfree := Finset.univ.filter (fun u =>
              rad ≤ u.1.1 ∧ u.1.1 < rad + R ∧ rad ≤ u.2.1.1 ∧ u.2.1.1 < rad + R ∧ u.2.2.1 = rad)
            ∀ (M_free : FiniteIsingModel Vfree),
              (∀ u v : Vfree, M_free.J u v =
                if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
                then seq.β k else 0) →
              (∀ u : Vfree, M_free.h u = seq.h k) →
              ∃ (g_p : Fin (w * w) → (E ν hν0 hνm).Geom k d)
                (A_p : Fin (w * w) → Bool → Set ((E ν hν0 hνm).Ω k))
                (D_p : Fin (w * w) → SpinConfig RefBd → Set ((E ν hν0 hνm).Ω k)),
                (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                        0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
                (∀ j b_ref, @MeasurableSet ((E ν hν0 hνm).Ω k)
                    (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j)))
                    (D_p j b_ref) ∧
                    0 < ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b_ref)).toReal ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b_ref)).toReal) ∧
                (∀ j e (b_ref : SpinConfig RefBd),
                  M_free.condExpect RefBd b_ref
                    (fun σ => if ∀ v : PatchFree, σ v.1 = e then (1 : ℝ) else 0) =
                  ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j b_ref)).toReal /
                    ((E ν hν0 hνm).prob k (D_p j b_ref)).toReal)) :
    -- Discharges `#103`'s `h_local_mid_small` (with `M_bd = c_hi / c_lo ≥ 1`) AND `hlocal_dlr`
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
  have h110 := sec4_finite_cube_reindexing_and_huang_ratio_discharge_proof
    m hm E hE_ν c_lo c_hi hc_lo hcle k_loc w_loc ?_ ?_
  · exact ⟨h110.2.2.1, h110.2.2.2⟩
  · -- Feed concrete free-cube bijections into `#110` Part A
    intro h1 h2
    dsimp only
    intro K w k w1 w2 hw1 hw2 hK hw_loc hk_loc hlw1 hw1_le hlw2 hw2_le hlw16
    let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
    let R := seq.R k
    have hR : 3 ≤ R := seq.R_ge_three k
    let r_L : ℕ := (lw * R + 7) / 8
    let r_s : ℕ := 4 * R
    have hR_le_rL : R ≤ r_L := by
      have : 16 * R ≤ lw * R := Nat.mul_le_mul_right R hlw16
      dsimp only [r_L]; omega
    have hrL1 : 1 ≤ r_L := by omega
    have hrs1 : 1 ≤ r_s := by dsimp only [r_s]; omega
    have hR_le_rs : R ≤ r_s := by dsimp only [r_s]; omega
    have hfitL1 : 2 * r_L < w1 * R := by
      have h1' : lw * R ≤ w1 * R := Nat.mul_le_mul_right R hlw1
      have : 48 ≤ lw * R := by have := Nat.mul_le_mul hlw16 hR; omega
      dsimp only [r_L]; omega
    have hfitL2 : 2 * r_L < w2 * R := by
      have h2' : lw * R ≤ w2 * R := Nat.mul_le_mul_right R hlw2
      have : 48 ≤ lw * R := by have := Nat.mul_le_mul hlw16 hR; omega
      dsimp only [r_L]; omega
    have hfits1 : 2 * r_s < w1 * R := by
      have : 16 * R ≤ w1 * R := Nat.mul_le_mul_right R (le_trans hlw16 hlw1)
      dsimp only [r_s]; omega
    have hfits2 : 2 * r_s < w2 * R := by
      have : 16 * R ≤ w2 * R := Nat.mul_le_mul_right R (le_trans hlw16 hlw2)
      dsimp only [r_s]; omega
    obtain ⟨t0, ht0⟩ := h_mid_free_cube_and_huang h1 h2 K w k w1 w2 hw1 hw2 hK hw_loc hk_loc
      hlw1 hw1_le hlw2 hw2_le hlw16
    refine ⟨t0, fun t ht ht0_le h2lw_t => ?_⟩
    have : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    have : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    have : NeZero (t * R) := neZero_mul_of_ge ht hR
    have hfitL3 : 2 * r_L < t * R := by
      have : lw * R ≤ t * R := Nat.mul_le_mul_right R (by omega)
      have : 48 ≤ lw * R := by have := Nat.mul_le_mul hlw16 hR; omega
      dsimp only [r_L]; omega
    have hfits3 : 2 * r_s < t * R := by
      have : 16 * R ≤ t * R := Nat.mul_le_mul_right R (by omega)
      dsimp only [r_s]; omega
    obtain ⟨hA1, hA2⟩ := ht0 t ht ht0_le h2lw_t
    let M_free_L := freeCubeModel_fc r_L (seq.β k) (seq.h k) (seq.β_pos k).le
    let M_free_s := freeCubeModel_fc r_s (seq.β k) (seq.h k) (seq.β_pos k).le
    have hMfreeL_props := free_cube_ising_model_exists_and_unique_proof r_L (seq.β k) (seq.h k) (seq.β_pos k).le
    have hMfrees_props := free_cube_ising_model_exists_and_unique_proof r_s (seq.β k) (seq.h k) (seq.β_pos k).le
    constructor
    · -- Midpoint cubes `b : Fin (2 * (w1 * w2))`
      intro b
      let sb := finProdFinEquiv.symm b
      let ij := finProdFinEquiv.symm sb.2
      let m1 : ℕ := (R * lw) / 2
      let m2 : ℕ := R * lw + (t * R - R * lw) / 2
      let mz : ℕ := if sb.1.1 = 0 then m1 else m2
      let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
      let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
      let cz : ZMod (t * R) := ((mz : ℕ) : ZMod (t * R))
      have hmz_lt : mz < t * R := by
        have hlt_tr : R * lw < t * R := by
          have : 2 * (R * lw) ≤ t * R := by
            have := Nat.mul_le_mul_right R h2lw_t
            linarith
          have : 0 < R * lw := by nlinarith
          omega
        dsimp only [mz, m1, m2]
        split_ifs <;> omega
      have hiso := torus_box_cube_to_free_cube_local_spec_iso_proof
        w1 w2 t R hw1 hw2 ht hR (seq.β k) (seq.h k) (seq.β_pos k).le
        r_L hrL1 hfitL1 hfitL2 hfitL3 (c1, c2, cz) M_free_L (fun _ _ => rfl) (fun _ => rfl)
      rcases hiso with ⟨_, _, eInt, eBd, _, _, hJin, hJbd, hhin, _, hpatch⟩
      obtain ⟨hP_sub, hP_iff⟩ := hpatch ij.1.1 ij.2.1 ij.1.2 ij.2.2 hR_le_rL rfl rfl
      obtain ⟨g_L, A_L, BIdx, hF, hNE, D_L, hAL, hDL, hmatch⟩ :=
        hA1 M_free_L (fun _ _ => rfl) (fun _ => rfl) b
      refine ⟨Fin (2 * r_L + 1) × Fin (2 * r_L + 1) × Fin (2 * r_L + 1),
        inferInstance, inferInstance, M_free_L,
        Finset.univ.filter (fun u => 0 < u.1.1 ∧ u.1.1 < 2 * r_L ∧ 0 < u.2.1.1 ∧ u.2.1.1 < 2 * r_L ∧
          0 < u.2.2.1 ∧ u.2.2.1 < 2 * r_L),
        Finset.univ.filter (fun u => u.1.1 = 0 ∨ u.1.1 = 2 * r_L ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * r_L ∨
          u.2.2.1 = 0 ∨ u.2.2.1 = 2 * r_L),
        Finset.univ.filter (fun u => r_L ≤ u.1.1 ∧ u.1.1 < r_L + R ∧
          r_L ≤ u.2.1.1 ∧ u.2.1.1 < r_L + R ∧ u.2.2.1 = r_L),
        eInt, eBd, g_L, A_L, BIdx, hF, hNE, D_L,
        hP_sub, hMfreeL_props.2.1.1,
        (hMfreeL_props.2.1.2.2 M_free_L (fun _ _ => rfl) (fun _ => rfl)).1,
        hJin, hJbd, hhin, ?_, hAL, hDL, hmatch⟩
      intro x
      have hiff_z : x.1.2.2.val = mz ↔ x.1.2.2 = cz := by
        constructor
        · intro hv; apply ZMod.val_injective (t * R)
          rw [hv, ZMod.val_natCast, Nat.mod_eq_of_lt hmz_lt]
        · intro heq; rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hmz_lt]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hiff_z]
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hP_iff x
    · -- Small pinned `4 R`-cubes `a : Fin (w1 * w2)`
      intro i a hA_union
      let ij := finProdFinEquiv.symm a
      let c1 : ZMod (w1 * R) := ((ij.1.1 * R : ℕ) : ZMod (w1 * R))
      let c2 : ZMod (w2 * R) := ((ij.2.1 * R : ℕ) : ZMod (w2 * R))
      have hiso := torus_box_cube_to_free_cube_local_spec_iso_proof
        w1 w2 t R hw1 hw2 ht hR (seq.β k) (seq.h k) (seq.β_pos k).le
        r_s hrs1 hfits1 hfits2 hfits3 (c1, c2, (0 : ZMod (t * R))) M_free_s (fun _ _ => rfl) (fun _ => rfl)
      rcases hiso with ⟨_, _, eInt_s, eBd_s, heInt_symm, _, _, _, _, hpin, hpatch⟩
      obtain ⟨hP_sub, hP_iff⟩ := hpatch ij.1.1 ij.2.1 ij.1.2 ij.2.2 hR_le_rs rfl rfl
      let A_pat : Fin (w1 * w2) → Finset (TorusBox w1 w2 t R) := fun a' =>
        let ij' := finProdFinEquiv.symm a'
        Finset.univ.filter (fun x => x.2.2 = 0 ∧ x.1.val / R = ij'.1.1 ∧ x.2.1.val / R = ij'.2.1)
      let C_a := prefixSubset A_pat a.1
      let τ_a := restrictToPrefix A_pat hA_union i a.1
      let emb_s : Fin (2 * r_s + 1) × Fin (2 * r_s + 1) × Fin (2 * r_s + 1) → TorusBox w1 w2 t R :=
        fun u =>
          (c1 + (u.1.1 : ZMod (w1 * R)) - (r_s : ZMod (w1 * R)),
           c2 + (u.2.1.1 : ZMod (w2 * R)) - (r_s : ZMod (w2 * R)),
           (0 : ZMod (t * R)) + (u.2.2.1 : ZMod (t * R)) - (r_s : ZMod (t * R)))
      let C_free := Finset.univ.filter (fun u => emb_s u ∈ C_a)
      let τ_free : SpinConfig C_free := fun u => τ_a ⟨emb_s u.1, (Finset.mem_filter.mp u.2).2⟩
      let M_s_pin := pinnedPrefixModel M_free_s C_free τ_free
      obtain ⟨hpin_Jin, hpin_Jbd, hpin_hin⟩ := hpin C_a τ_a
      let Patch_s : Finset (Fin (2 * r_s + 1) × Fin (2 * r_s + 1) × Fin (2 * r_s + 1)) :=
        Finset.univ.filter (fun u =>
          r_s ≤ u.1.1 ∧ u.1.1 < r_s + R ∧ r_s ≤ u.2.1.1 ∧ u.2.1.1 < r_s + R ∧ u.2.2.1 = r_s)
      have hPatch_row0 : ∀ u : Patch_s, emb_s u.1 ∈ torusBoxRow0 w1 w2 t R := by
        intro u
        have hu := (Finset.mem_filter.mp u.2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [emb_s]; rw [hu.2.2.2.2]; ring
      let τD_free : SpinConfig Patch_s := fun u => i ⟨emb_s u.1, hPatch_row0 u⟩
      have hhuang := hA2 M_free_s (fun _ _ => rfl) (fun _ => rfl) i a hA_union τD_free
        (fun u _ => rfl)
      have hsep_pin : ∀ x ∈ Finset.univ.filter (fun u : Fin (2 * r_s + 1) × Fin (2 * r_s + 1) × Fin (2 * r_s + 1) =>
          0 < u.1.1 ∧ u.1.1 < 2 * r_s ∧ 0 < u.2.1.1 ∧ u.2.1.1 < 2 * r_s ∧
          0 < u.2.2.1 ∧ u.2.2.1 < 2 * r_s),
          ∀ y, y ∉ (Finset.univ.filter (fun u : Fin (2 * r_s + 1) × Fin (2 * r_s + 1) × Fin (2 * r_s + 1) =>
            0 < u.1.1 ∧ u.1.1 < 2 * r_s ∧ 0 < u.2.1.1 ∧ u.2.1.1 < 2 * r_s ∧
            0 < u.2.2.1 ∧ u.2.2.1 < 2 * r_s)) ∪
            (Finset.univ.filter (fun u : Fin (2 * r_s + 1) × Fin (2 * r_s + 1) × Fin (2 * r_s + 1) =>
              u.1.1 = 0 ∨ u.1.1 = 2 * r_s ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * r_s ∨
              u.2.2.1 = 0 ∨ u.2.2.1 = 2 * r_s)) →
          M_s_pin.J x y = 0 := by
        intro x hx y hy
        have h0 := (hMfrees_props.2.1.2.2 M_free_s (fun _ _ => rfl) (fun _ => rfl)).1 x hx y hy
        dsimp only [M_s_pin, pinnedPrefixModel]
        split_ifs <;> [rfl; exact h0]
      refine ⟨Fin (2 * r_s + 1) × Fin (2 * r_s + 1) × Fin (2 * r_s + 1),
        inferInstance, inferInstance, M_s_pin,
        Finset.univ.filter (fun u => 0 < u.1.1 ∧ u.1.1 < 2 * r_s ∧ 0 < u.2.1.1 ∧ u.2.1.1 < 2 * r_s ∧
          0 < u.2.2.1 ∧ u.2.2.1 < 2 * r_s),
        Finset.univ.filter (fun u => u.1.1 = 0 ∨ u.1.1 = 2 * r_s ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * r_s ∨
          u.2.2.1 = 0 ∨ u.2.2.1 = 2 * r_s),
        Patch_s, eInt_s, eBd_s, τD_free,
        hP_sub, hMfrees_props.2.1.1, hsep_pin,
        hpin_Jin, hpin_Jbd, hpin_hin, ?_, ?_, hhuang⟩
      · intro x
        simpa only [Patch_s, Finset.mem_filter, Finset.mem_univ, true_and] using hP_iff x
      · intro x hx₁ hx₂
        have hx_eq : emb_s (eInt_s x).1 = x.1 := by
          have := heInt_symm (eInt_s x)
          simpa only [Equiv.symm_apply_apply] using this.symm
        dsimp only [τD_free, restrictToPatch]
        congr 1
        exact Subtype.ext hx_eq.symm
  · -- Feed concrete free-cube bijections into `#110` Part B (no hypothesis `∀ t, ∃ eInt eBd`)
    intro ν hν0 hνm
    obtain ⟨k_pat, w_pat, hsq⟩ := h_square_free_cube ν hν0 hνm
    refine ⟨k_pat, w_pat, fun k w hw hk hw8 => ?_⟩
    have : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
    let R : ℕ := seq.R k
    have hR : 3 ≤ R := seq.R_ge_three k
    let l : ℕ := w / 4
    let rad : ℕ := (l - 1) * R
    have hw8' : 8 ≤ w := le_trans (le_max_right w_pat 8) hw8
    have hl2 : 2 ≤ l := by dsimp only [l]; omega
    have hR_le_rad : R ≤ rad := by
      have : 1 ≤ l - 1 := by omega
      dsimp only [rad]
      exact le_trans (by simp) (Nat.mul_le_mul_right R this)
    have hrad1 : 1 ≤ rad := by omega
    have hfit_w : 2 * rad < w * R := by
      have h1 : 2 * (l - 1) < w := by dsimp only [l]; omega
      have h2 : 2 * rad = 2 * (l - 1) * R := by dsimp only [rad]; ring
      rw [h2]
      exact Nat.mul_lt_mul_of_pos_right h1 (by omega)
    let M_free := freeCubeModel_fc rad (seq.β k) (seq.h k) (seq.β_pos k).le
    have hMfree_props := free_cube_ising_model_exists_and_unique_proof rad (seq.β k) (seq.h k) (seq.β_pos k).le
    obtain ⟨g_p, A_p, D_p, hAp, hDp, hmatch⟩ := hsq k w hw hk hw8 M_free (fun _ _ => rfl) (fun _ => rfl)
    let FreeInt := Finset.univ.filter (fun u : Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1) =>
      0 < u.1.1 ∧ u.1.1 < 2 * rad ∧ 0 < u.2.1.1 ∧ u.2.1.1 < 2 * rad ∧
      0 < u.2.2.1 ∧ u.2.2.1 < 2 * rad)
    let RefBd := Finset.univ.filter (fun u : Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1) =>
      u.1.1 = 0 ∨ u.1.1 = 2 * rad ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad ∨
      u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad)
    let PatchFree := Finset.univ.filter (fun u : Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1) =>
      rad ≤ u.1.1 ∧ u.1.1 < rad + R ∧ rad ≤ u.2.1.1 ∧ u.2.1.1 < rad + R ∧ u.2.2.1 = rad)
    have hP_sub : PatchFree ⊆ FreeInt := by
      intro u hu
      have hp := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      omega
    refine ⟨Fin (2 * rad + 1) × Fin (2 * rad + 1) × Fin (2 * rad + 1),
      inferInstance, inferInstance, M_free, FreeInt, RefBd, PatchFree,
      Equiv.refl RefBd, g_p, A_p, D_p, 1,
      hP_sub, hMfree_props.2.1.1,
      (hMfree_props.2.1.2.2 M_free (fun _ _ => rfl) (fun _ => rfl)).1,
      hAp, hDp, hmatch, ?_⟩
    intro t ht h2l
    dsimp only
    intro j hembed
    have : NeZero (t * R) := neZero_mul_of_ge ht hR
    have h2l_t : 2 * l ≤ t := le_trans (le_max_right 1 (2 * l)) h2l
    have hfit_t : 2 * rad < t * R := by
      have h1 : 2 * (l - 1) < t := by omega
      have h2 : 2 * rad = 2 * (l - 1) * R := by dsimp only [rad]; ring
      rw [h2]
      exact Nat.mul_lt_mul_of_pos_right h1 (by omega)
    let ij := finProdFinEquiv.symm j
    let c1 : ZMod (w * R) := ((ij.1.1 * R : ℕ) : ZMod (w * R))
    let c2 : ZMod (w * R) := ((ij.2.1 * R : ℕ) : ZMod (w * R))
    have hiso := torus_box_cube_to_free_cube_local_spec_iso_proof
      w w t R hw hw ht hR (seq.β k) (seq.h k) (seq.β_pos k).le
      rad hrad1 hfit_w hfit_w hfit_t (c1, c2, (0 : ZMod (t * R))) M_free (fun _ _ => rfl) (fun _ => rfl)
    rcases hiso with ⟨_, _, eInt, eBd, _, heBd_symm, hJin, hJbd, hhin, _, hpatch⟩
    obtain ⟨_, hP_iff⟩ := hpatch ij.1.1 ij.2.1 ij.1.2 ij.2.2 hR_le_rad rfl rfl
    refine ⟨eInt, eBd, ?_, hJin, hJbd, hhin, ?_⟩
    · intro u
      have hsymm : (eBd.symm u).1 =
          (c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
           c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
           (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))) := by
        simpa only [zero_add] using heBd_symm u
      have hsub : (⟨(c1 + (u.1.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                    c2 + (u.1.2.1.1 : ZMod (w * R)) - (rad : ZMod (w * R)),
                    (u.1.2.2.1 : ZMod (t * R)) - (rad : ZMod (t * R))), hembed u⟩ : _) = eBd.symm u :=
        Subtype.ext hsymm.symm
      rw [hsub, Equiv.apply_symm_apply]
      rfl
    · intro x
      simpa only [PatchFree, Finset.mem_filter, Finset.mem_univ, true_and] using hP_iff x

end IsingStableParticles.Proofs
