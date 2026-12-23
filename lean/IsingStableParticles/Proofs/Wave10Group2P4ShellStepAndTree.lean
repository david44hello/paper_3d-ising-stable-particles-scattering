-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath

import IsingStableParticles.Proofs.Wave9Group2SmoothTailAndShells
import IsingStableParticles.Proofs.Wave9PieceABulkMatch
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-!
# Section 3: shell patch counts, general-`b` first step, finite patch tree

Standalone lattice geometry on `ℤ³` for Section 3.3 (`P517–554`), with no new `Defs`:

1. **Two-shell step (`P517–538`).** With the mesh lower bound `(λ / 2) R ≤ a`, the shell partitions
 of `sec3_smooth_bump_tail_and_euclidean_two_shell_partition_proof` have at most `C s³` patches,
 and `diam E_ball / dist (E_ball, Shell₂)` is bounded by a constant depending only on `ρ`.
2. **First separating cube for a general box (`P551–554`).** The faces of the cube of radius
 `⌈3 (b + 1) R⌉` separate the box and split into boundedly many patches of side `a`.
3. **Finite patch tree.** Nodes are the paths of bounded depth through the second-shell centers.
 The label of a node is `d_0` minus its depth times `(1 + 2 ρ) s`, a lower bound for the scaled
 distance from its center to the far set. A node has children only while its label is at least
 `2 s`, so the tree is finite and every label stays at least `(1 - 2 ρ) s`.
-/

/-! ### Part 1: the Euclidean distance on `ℤ³` -/

/-- The Euclidean distance on `ℤ³`, written out as in the theorem statement. -/
local notation "eucl(" u ", " v ")" =>
  Real.sqrt (((Prod.fst u - Prod.fst v : ℤ) : ℝ) ^ 2 +
    ((Prod.fst (Prod.snd u) - Prod.fst (Prod.snd v) : ℤ) : ℝ) ^ 2 +
    ((Prod.snd (Prod.snd u) - Prod.snd (Prod.snd v) : ℤ) : ℝ) ^ 2)

/-- `eucl(u, v)` is the distance of the images of `u` and `v` in `EuclideanSpace ℝ (Fin 3)`. -/
private lemma eucl_eq_dist (u v : ℤ × ℤ × ℤ) :
    eucl(u, v) = dist (!₂[(u.1 : ℝ), (u.2.1 : ℝ), (u.2.2 : ℝ)] : EuclideanSpace ℝ (Fin 3))
      !₂[(v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ)] := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]

private lemma eucl_triangle (u v w : ℤ × ℤ × ℤ) : eucl(u, w) ≤ eucl(u, v) + eucl(v, w) := by
  rw [eucl_eq_dist, eucl_eq_dist, eucl_eq_dist]
  exact dist_triangle _ _ _

private lemma eucl_comm (u v : ℤ × ℤ × ℤ) : eucl(u, v) = eucl(v, u) := by
  rw [eucl_eq_dist, eucl_eq_dist, dist_comm]

/-- Two sites within distance `r` of a common site are within distance `2 r`. -/
private lemma eucl_le_two_mul {u v c : ℤ × ℤ × ℤ} {r : ℝ} (hu : eucl(u, c) ≤ r)
    (hv : eucl(v, c) ≤ r) : eucl(u, v) ≤ 2 * r := by
  have h1 := eucl_triangle u c v
  rw [eucl_comm c v] at h1
  linarith

/-- A site of the cube of radius `r` about `c` is at Euclidean distance at most `√3 r` from `c`. -/
private lemma eucl_le_of_mem_cube {c x : ℤ × ℤ × ℤ} {r : ℕ} (hx : x ∈ PieceA.cubePts c r) :
    eucl(x, c) ≤ Real.sqrt 3 * (r : ℝ) := by
  have hsq : ∀ t : ℤ, |t| ≤ (r : ℤ) → (t : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := fun t ht => by
    exact_mod_cast sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  obtain ⟨h1, h2, h3⟩ := PieceA.mem_cubePts.mp hx
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith [hsq _ h1, hsq _ h2, hsq _ h3]

/-- Each coordinate difference is at most the Euclidean distance. -/
private lemma abs_coord_le_eucl (u v : ℤ × ℤ × ℤ) :
    ((|u.1 - v.1| : ℤ) : ℝ) ≤ eucl(u, v) ∧ ((|u.2.1 - v.2.1| : ℤ) : ℝ) ≤ eucl(u, v) ∧
      ((|u.2.2 - v.2.2| : ℤ) : ℝ) ≤ eucl(u, v) := by
  have h1 := sq_nonneg ((u.1 - v.1 : ℤ) : ℝ)
  have h2 := sq_nonneg ((u.2.1 - v.2.1 : ℤ) : ℝ)
  have h3 := sq_nonneg ((u.2.2 - v.2.2 : ℤ) : ℝ)
  refine ⟨?_, ?_, ?_⟩ <;> rw [Int.cast_abs] <;> refine Real.abs_le_sqrt ?_ <;> linarith

/-- A site of the cube of radius `r` and a face site of the concentric cube of radius `r'` are at
Euclidean distance at least `r' - r`. -/
private lemma sub_le_eucl_of_face {x u v : ℤ × ℤ × ℤ} {r r' : ℕ} (hu : u ∈ PieceA.cubePts x r)
    (hv : v ∈ PieceA.cubeFaces x r') : (r' : ℝ) - (r : ℝ) ≤ eucl(u, v) := by
  have hcoord : ∀ {t t' c : ℤ} {D : ℝ}, |t - c| ≤ (r : ℤ) → |t' - c| = (r' : ℤ) →
      ((|t - t'| : ℤ) : ℝ) ≤ D → (r' : ℝ) - (r : ℝ) ≤ D := by
    intro t t' c D ht ht' hD
    have hint : (r' : ℤ) - (r : ℤ) ≤ |t - t'| := by
      have htri := abs_sub_le t' t c
      rw [abs_sub_comm t' t] at htri
      linarith
    exact le_trans (by exact_mod_cast hint) hD
  obtain ⟨h1, h2, h3⟩ := PieceA.mem_cubePts.mp hu
  obtain ⟨d1, d2, d3⟩ := abs_coord_le_eucl u v
  rcases (Finset.mem_filter.mp hv).2 with hh | hh | hh
  exacts [hcoord h1 hh d1, hcoord h2 hh d2, hcoord h3 hh d3]

/-! ### Part 2: patches -/

/-- The fibers of `idx` split `S` into at most `|T|` nonempty patches if `idx` maps `S` to `T`. -/
private lemma fiber_partition {κ : Type*} [DecidableEq κ] (S : Finset (ℤ × ℤ × ℤ))
    (idx : ℤ × ℤ × ℤ → κ) (T : Finset κ) (hT : ∀ x ∈ S, idx x ∈ T) :
    ∃ (p : ℕ) (U : Fin p → Finset (ℤ × ℤ × ℤ)) (w : Fin p → ℤ × ℤ × ℤ),
      p ≤ T.card ∧ (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
      Finset.univ.biUnion U = S ∧ (∀ i, w i ∈ U i) ∧ ∀ i, ∀ x ∈ U i, idx x = idx (w i) := by
  let e : Fin (S.image idx).card ≃ S.image idx := (S.image idx).equivFin.symm
  have hrep : ∀ i, ∃ x ∈ S, idx x = (e i).1 := fun i => Finset.mem_image.mp (e i).2
  choose w hwS hw using hrep
  refine ⟨_, fun i => S.filter (fun x => idx x = (e i).1), w,
    Finset.card_le_card (Finset.image_subset_iff.mpr hT), fun i j hij => ?_, ?_,
    fun i => Finset.mem_filter.mpr ⟨hwS i, hw i⟩,
    fun i x hx => (Finset.mem_filter.mp hx).2.trans (hw i).symm⟩
  · refine Finset.disjoint_left.mpr fun x hxi hxj => hij (e.injective (Subtype.ext ?_))
    exact (Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ?_⟩
    exact ⟨e.symm ⟨idx x, Finset.mem_image_of_mem idx hx⟩, hx, by rw [Equiv.apply_symm_apply]⟩

/-- The empty patches of a finite family can be dropped. -/
private lemma drop_empty_patches {p : ℕ} (U : Fin p → Finset (ℤ × ℤ × ℤ)) :
    ∃ (p' : ℕ) (e : Fin p' → Fin p), p' ≤ p ∧ Function.Injective e ∧
      (∀ i, (U (e i)).Nonempty) ∧
      Finset.univ.biUnion (fun i => U (e i)) = Finset.univ.biUnion U := by
  let N : Finset (Fin p) := Finset.univ.filter (fun j => (U j).Nonempty)
  have hN : N.card ≤ p := (Finset.card_le_univ N).trans_eq (Fintype.card_fin p)
  refine ⟨N.card, fun i => (N.equivFin.symm i).1, hN,
    Subtype.val_injective.comp N.equivFin.symm.injective,
    fun i => (Finset.mem_filter.mp (N.equivFin.symm i).2).2, ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hx⟩ => ⟨_, hx⟩, fun ⟨j, hx⟩ => ?_⟩
  have hj : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ j, x, hx⟩
  exact ⟨N.equivFin ⟨j, hj⟩, by rwa [Equiv.symm_apply_apply]⟩

/-- Two integers in the same grid interval of length `a` differ by at most `a`. -/
private lemma abs_sub_le_of_same_cell {t u c a : ℤ} (ha : 0 < a) (h : (t - c) / a = (u - c) / a) :
    |t - u| ≤ a := by
  have ht := Int.mul_ediv_add_emod (t - c) a
  have hu := Int.mul_ediv_add_emod (u - c) a
  have ht0 := Int.emod_nonneg (t - c) ha.ne'
  have hu0 := Int.emod_nonneg (u - c) ha.ne'
  have ht1 := Int.emod_lt_of_pos (t - c) ha
  have hu1 := Int.emod_lt_of_pos (u - c) ha
  rw [h] at ht
  rw [abs_le]
  constructor <;> linarith

/-- The faces of the cube of radius `r` split into at most `6 (⌊2 r / a⌋ + 1)²` nonempty patches,
each inside the cube of radius `a` about one of its sites. A grid cell that meets a face has its
index in that direction equal to `0` or `⌊2 r / a⌋`. -/
private lemma face_partition (x : ℤ × ℤ × ℤ) (r a : ℕ) (ha : 1 ≤ a) :
    ∃ (p : ℕ) (U : Fin p → Finset (ℤ × ℤ × ℤ)) (w : Fin p → ℤ × ℤ × ℤ),
      p ≤ 6 * (2 * r / a + 1) ^ 2 ∧ (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
      Finset.univ.biUnion U = PieceA.cubeFaces x r ∧
      ∀ i, w i ∈ U i ∧ U i ⊆ PieceA.cubePts (w i) a := by
  have ha' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  let q : ℤ := ((2 * r / a : ℕ) : ℤ)
  let cell : ℤ → ℤ → ℤ := fun c t => (t - (c - (r : ℤ))) / (a : ℤ)
  let I : Finset ℤ := Finset.Icc 0 q
  let E : Finset ℤ := {0, q}
  have hI : ∀ {c t : ℤ}, |t - c| ≤ (r : ℤ) → cell c t ∈ I := by
    intro c t ht
    obtain ⟨h1, h2⟩ := abs_le.mp ht
    refine Finset.mem_Icc.mpr ⟨Int.ediv_nonneg (by linarith) ha'.le, ?_⟩
    dsimp only [cell, q]
    push_cast
    exact Int.ediv_le_ediv ha' (by linarith)
  have hE : ∀ {c t : ℤ}, |t - c| = (r : ℤ) → cell c t ∈ E := by
    intro c t ht
    rcases (abs_eq (Int.natCast_nonneg r)).mp ht with h | h
    · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
      dsimp only [cell, q]
      push_cast
      congr 1
      linarith
    · refine Finset.mem_insert.mpr (Or.inl ?_)
      dsimp only [cell]
      rw [show t - (c - (r : ℤ)) = 0 by linarith, Int.zero_ediv]
  let T : Finset (ℤ × ℤ × ℤ) := E ×ˢ I ×ˢ I ∪ I ×ˢ E ×ˢ I ∪ I ×ˢ I ×ˢ E
  have hTcard : T.card ≤ 6 * (2 * r / a + 1) ^ 2 := by
    have hIc : I.card = 2 * r / a + 1 := by
      dsimp only [I, q]
      rw [Int.card_Icc]
      generalize 2 * r / a = n
      omega
    have hEc : E.card ≤ 2 := Finset.card_le_two
    have h1 : T.card ≤ E.card * (I.card * I.card) + I.card * (E.card * I.card) +
        I.card * (I.card * E.card) := by
      refine (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans ?_) ?_)
      · simp only [Finset.card_product, le_refl]
      · simp only [Finset.card_product, le_refl]
    rw [hIc] at h1
    calc T.card ≤ _ := h1
      _ = E.card * (3 * (2 * r / a + 1) ^ 2) := by ring
      _ ≤ 2 * (3 * (2 * r / a + 1) ^ 2) := Nat.mul_le_mul_right _ hEc
      _ = 6 * (2 * r / a + 1) ^ 2 := by ring
  obtain ⟨p, U, w, hp, hdisj, hunion, hwU, hidx⟩ := fiber_partition (PieceA.cubeFaces x r)
    (fun y => (cell x.1 y.1, cell x.2.1 y.2.1, cell x.2.2 y.2.2)) T (fun y hy => by
      obtain ⟨hyc, hyf⟩ := Finset.mem_filter.mp hy
      obtain ⟨h1, h2, h3⟩ := PieceA.mem_cubePts.mp hyc
      simp only [T, Finset.mem_union, Finset.mem_product]
      rcases hyf with hh | hh | hh
      · exact Or.inl (Or.inl ⟨hE hh, hI h2, hI h3⟩)
      · exact Or.inl (Or.inr ⟨hI h1, hE hh, hI h3⟩)
      · exact Or.inr ⟨hI h1, hI h2, hE hh⟩)
  refine ⟨p, U, w, hp.trans hTcard, hdisj, hunion, fun i => ⟨hwU i, fun y hy => ?_⟩⟩
  have hc := hidx i y hy
  exact PieceA.mem_cubePts.mpr ⟨abs_sub_le_of_same_cell ha' (congrArg Prod.fst hc),
    abs_sub_le_of_same_cell ha' (congrArg (fun t => t.2.1) hc),
    abs_sub_le_of_same_cell ha' (congrArg (fun t => t.2.2) hc)⟩

/-- With mesh `a ≥ (λ / 2) R`, a cube of radius `N ≤ (Y / 4) R` has `⌊2 N / a⌋ ≤ Y / λ`. -/
private lemma cast_grid_count_le {N a R : ℕ} {lam Y : ℝ} (hlam : 0 < lam) (hY : 0 ≤ Y)
    (ha : 1 ≤ a) (hmesh : lam / 2 * (R : ℝ) ≤ (a : ℝ)) (hN : 4 * (N : ℝ) ≤ Y * (R : ℝ)) :
    ((2 * N / a : ℕ) : ℝ) ≤ Y / lam := by
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  refine Nat.cast_div_le.trans ((div_le_div_iff₀ ha' hlam).mpr ?_)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hN hlam.le, mul_le_mul_of_nonneg_left hmesh hY]

/-- A patch count `(⌊2 N / a⌋ + 1)³` with `4 N ≤ C s R` is at most `(C / λ + 1)³ s³`. -/
private lemma shell_count_le {p N a R s : ℕ} {lam C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C)
    (ha : 1 ≤ a) (hs : 1 ≤ s) (hmesh : lam / 2 * (R : ℝ) ≤ (a : ℝ))
    (hN : 4 * (N : ℝ) ≤ C * (s : ℝ) * (R : ℝ)) (hp : p ≤ (2 * N / a + 1) ^ 3) :
    (p : ℝ) ≤ (C / lam + 1) ^ 3 * (s : ℝ) ^ 3 := by
  have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hgrid := cast_grid_count_le hlam (by positivity) ha hmesh hN
  calc (p : ℝ) ≤ (((2 * N / a : ℕ) : ℝ) + 1) ^ 3 := by exact_mod_cast hp
    _ ≤ (C * (s : ℝ) / lam + (s : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = (C / lam + 1) ^ 3 * (s : ℝ) ^ 3 := by ring

/-! ### Part 3: the three-clause theorem -/

/-- Section 3.3 geometry for the closing step of Theorem 3.1 (standalone, no Ising input).
`eucDist` is the Euclidean distance on `ℤ³`, `cubePts c r` the closed cube of radius `r` about `c`.

1. **Two-shell step at scale `s` (`P517–538`).** Take the shells of thickness one about `z₀` at
 radii `s R` and `(1 + ρ) s R`, and a mesh `a` with `(λ / 2) R ≤ a` and `√3 a ≤ ρ s R`. Then
 `Shell₁` and `Shell₂` split into at most `(6 / λ + 1)³ s³`, respectively `(8 / λ + 1)³ s³`,
 disjoint nonempty patches, each in the cube of radius `a` about one of its sites. Moreover
 `diam E_ball ≤ 2 (s R + 1) ≤ 4 s R` and `dist (E_ball, Shell₂) ≥ (1 - 1 / √3) ρ s R`, so
 `diam E_ball ≤ κ(ρ) dist (E_ball, Shell₂)` with `κ(ρ) = 4 / ((1 - 1 / √3) ρ)`. None of the
 constants depends on `s` or `R`.
2. **First separating boundary for a general box (`P551–554`).** For a box `B` in the cube of
 radius `r_b = ⌈b R⌉`, the faces of the cube of radius `r_sep = ⌈3 (b + 1) R⌉` separate `B` from
 the outside. They split into at most `6 (12 (b + 2) / λ + 1)²` disjoint nonempty patches, each in
 the cube of radius `a` about one of its sites. The faces are at distance at least
 `r_sep - r_b ≥ (2 b + 2) R` from the cube of radius `r_b`, whose diameter is at most `√3` times
 that distance. Passing from `x` to a patch center lowers a distance by at most `d_shift R`.
3. **Finite patch tree.** Let `U_fin` be at distance at least `d_0 R` from every starting center,
 and let `child z` list the finitely many next centers, all within `(1 + 2 ρ) s R` of `z`. There
 is a finite type of nodes of depth at most `D_max` with labels `d_0 - depth * (1 + 2 ρ) s`. Each
 starting center is a node of depth `0`, and each node with label at least `2 s` has all its next
 centers as nodes, one level deeper. The label times `R` is at most the distance from the center
 to `U_fin`. Hence `U_fin` misses the outer ball about each node with label at least `2 s`. At each
 node with label at least `(1 - 2 ρ) s`, the center cube has distance at least `s R / 4` from
 `U_fin` and diameter at most twice that distance. If `d_0 ≥ (1 - 2 ρ) s`, this covers every
 node. -/
theorem sec3_group2_p4_two_shell_tree_and_general_b_step_proof :
    -- Clause 1: `C s³` patches and the diameter-to-distance ratio for the two shells
    (∀ (R a s : ℕ) (ρ lam : ℝ) (z₀ : ℤ × ℤ × ℤ),
      3 ≤ R → 1 ≤ a → 1 ≤ s → 0 < ρ → ρ < 1 / 4 → 0 < lam →
      lam / 2 * (R : ℝ) ≤ (a : ℝ) →
      Real.sqrt 3 * (a : ℝ) ≤ ρ * (s : ℝ) * (R : ℝ) →
      let sqDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        ((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v => Real.sqrt (sqDist u v)
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let r_out : ℕ := Nat.floor ((1 + ρ) * (s : ℝ) * (R : ℝ))
      -- `|x - z₀| < s R + 1`
      let E_ball : Finset (ℤ × ℤ × ℤ) :=
        (cubePts z₀ (s * R + 1)).filter (fun x => eucDist x z₀ < (s : ℝ) * (R : ℝ) + 1)
      -- `s R ≤ |x - z₀| < s R + 1`
      let Shell₁ : Finset (ℤ × ℤ × ℤ) :=
        E_ball.filter (fun x => (s : ℝ) * (R : ℝ) ≤ eucDist x z₀)
      -- `|x - z₀| < (1 + ρ) s R + 1`
      let OuterBall : Finset (ℤ × ℤ × ℤ) :=
        (cubePts z₀ (r_out + 1)).filter
          (fun x => eucDist x z₀ < (1 + ρ) * (s : ℝ) * (R : ℝ) + 1)
      -- `(1 + ρ) s R ≤ |x - z₀| < (1 + ρ) s R + 1`
      let Shell₂ : Finset (ℤ × ℤ × ℤ) :=
        OuterBall.filter (fun x => (1 + ρ) * (s : ℝ) * (R : ℝ) ≤ eucDist x z₀)
      -- (i) patches of both shells, with counts independent of `R`
      (∃ (p₁ p₂ : ℕ) (U_pat : Fin p₁ → Finset (ℤ × ℤ × ℤ))
        (V_pat : Fin p₂ → Finset (ℤ × ℤ × ℤ))
        (w₁ : Fin p₁ → ℤ × ℤ × ℤ) (w₂ : Fin p₂ → ℤ × ℤ × ℤ),
        (∀ i j : Fin p₁, i ≠ j → Disjoint (U_pat i) (U_pat j)) ∧
        (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
        Finset.univ.biUnion U_pat = Shell₁ ∧
        Finset.univ.biUnion V_pat = Shell₂ ∧
        (p₁ ≤ (2 * (s * R + 1) / a + 1) ^ 3 ∧
          (p₁ : ℝ) ≤ (6 / lam + 1) ^ 3 * (s : ℝ) ^ 3) ∧
        (p₂ ≤ (2 * (r_out + 1) / a + 1) ^ 3 ∧
          (p₂ : ℝ) ≤ (8 / lam + 1) ^ 3 * (s : ℝ) ^ 3) ∧
        (∀ i, (U_pat i).Nonempty ∧ w₁ i ∈ Shell₁ ∧ U_pat i ⊆ cubePts (w₁ i) a ∧
          (s : ℝ) * (R : ℝ) ≤ eucDist (w₁ i) z₀) ∧
        (∀ j, (V_pat j).Nonempty ∧ w₂ j ∈ Shell₂ ∧ V_pat j ⊆ cubePts (w₂ j) a ∧
          eucDist (w₂ j) z₀ < (1 + 2 * ρ) * (s : ℝ) * (R : ℝ))) ∧
      -- (ii) diameter of `E_ball`, separation from `Shell₂`, and their ratio
      (∀ x ∈ E_ball, ∀ y ∈ E_ball, eucDist x y ≤ 2 * ((s : ℝ) * (R : ℝ) + 1)) ∧
      2 * ((s : ℝ) * (R : ℝ) + 1) ≤ 4 * (s : ℝ) * (R : ℝ) ∧
      (∀ x ∈ E_ball, ∀ y ∈ Shell₂,
        (1 - 1 / Real.sqrt 3) * ρ * (s : ℝ) * (R : ℝ) ≤ eucDist x y) ∧
      (∀ x ∈ E_ball, ∀ x' ∈ E_ball, ∀ u ∈ E_ball, ∀ v ∈ Shell₂,
        eucDist x x' ≤ 4 / ((1 - 1 / Real.sqrt 3) * ρ) * eucDist u v)) ∧
    -- Clause 2: first separating cube boundary for a box in the cube of radius `⌈b R⌉`
    (∀ (b lam : ℝ) (R a : ℕ) (x : ℤ × ℤ × ℤ) (B : Finset (ℤ × ℤ × ℤ)),
      0 < b → 0 < lam → 3 ≤ R → 1 ≤ a → lam / 2 * (R : ℝ) ≤ (a : ℝ) →
      let sqDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        ((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v => Real.sqrt (sqDist u v)
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        (cubePts c r).filter (fun y =>
          |y.1 - c.1| = (r : ℤ) ∨ |y.2.1 - c.2.1| = (r : ℤ) ∨ |y.2.2 - c.2.2| = (r : ℤ))
      let cubeInt : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        (cubePts c r).filter (fun y =>
          |y.1 - c.1| < (r : ℤ) ∧ |y.2.1 - c.2.1| < (r : ℤ) ∧ |y.2.2 - c.2.2| < (r : ℤ))
      let r_b : ℕ := Nat.ceil (b * (R : ℝ))
      let r_sep : ℕ := Nat.ceil (3 * (b + 1) * (R : ℝ))
      let d_shift : ℕ := Nat.ceil (3 * Real.sqrt 3 * (b + 1)) + 1
      let InitInt : Finset (ℤ × ℤ × ℤ) := cubeInt x r_sep
      let InitBd : Finset (ℤ × ℤ × ℤ) := cubeFaces x r_sep
      B ⊆ cubePts x r_b →
      -- (i) the faces separate `B` from the outside
      (B ⊆ InitInt ∧ Disjoint InitInt InitBd ∧
        ∀ u ∈ InitInt, ∀ v : ℤ × ℤ × ℤ,
          |u.1 - v.1| + |u.2.1 - v.2.1| + |u.2.2 - v.2.2| = 1 → v ∈ InitInt ∪ InitBd) ∧
      -- (ii) patches of the faces, with a count independent of `R`, and the distance shift
      (∃ (m_init : ℕ) (InitPat : Fin m_init → Finset (ℤ × ℤ × ℤ))
        (w_init : Fin m_init → ℤ × ℤ × ℤ),
        (∀ i j : Fin m_init, i ≠ j → Disjoint (InitPat i) (InitPat j)) ∧
        Finset.univ.biUnion InitPat = InitBd ∧
        m_init ≤ 6 * (2 * r_sep / a + 1) ^ 2 ∧
        (m_init : ℝ) ≤ 6 * (12 * (b + 2) / lam + 1) ^ 2 ∧
        (∀ r, (InitPat r).Nonempty ∧ w_init r ∈ InitBd ∧ InitPat r ⊆ cubePts (w_init r) a) ∧
        ∀ (d : ℝ) (y : ℤ × ℤ × ℤ), d * (R : ℝ) ≤ eucDist y x →
          ∀ r, (d - (d_shift : ℝ)) * (R : ℝ) ≤ eucDist y (w_init r)) ∧
      -- (iii) diameter of the inner cube, separation from the faces, and their ratio
      (∀ u ∈ cubePts x r_b, ∀ u' ∈ cubePts x r_b,
        eucDist u u' ≤ 2 * Real.sqrt 3 * (r_b : ℝ)) ∧
      (2 * b + 2) * (R : ℝ) ≤ (r_sep : ℝ) - (r_b : ℝ) ∧
      (∀ u ∈ cubePts x r_b, ∀ v ∈ InitBd, (r_sep : ℝ) - (r_b : ℝ) ≤ eucDist u v) ∧
      (∀ u ∈ cubePts x r_b, ∀ u' ∈ cubePts x r_b, ∀ w ∈ cubePts x r_b, ∀ v ∈ InitBd,
        eucDist u u' ≤ Real.sqrt 3 * eucDist w v)) ∧
    -- Clause 3: finite patch tree with tree-depth distance labels
    (∀ (R a s m_init : ℕ) (ρ d_0 : ℝ) (U_fin : Finset (ℤ × ℤ × ℤ))
      (w_init : Fin m_init → ℤ × ℤ × ℤ) (p₂ : (ℤ × ℤ × ℤ) → ℕ)
      (child : ∀ z : ℤ × ℤ × ℤ, Fin (p₂ z) → ℤ × ℤ × ℤ),
      3 ≤ R → 1 ≤ s → 0 < ρ → ρ < 1 / 4 →
      Real.sqrt 3 * (a : ℝ) ≤ ρ * (s : ℝ) * (R : ℝ) →
      let sqDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        ((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v => Real.sqrt (sqDist u v)
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let OuterBall : (ℤ × ℤ × ℤ) → Finset (ℤ × ℤ × ℤ) := fun z =>
        (cubePts z (Nat.floor ((1 + ρ) * (s : ℝ) * (R : ℝ)) + 1)).filter
          (fun x => eucDist x z < (1 + ρ) * (s : ℝ) * (R : ℝ) + 1)
      let D_max : ℕ := Nat.floor (max d_0 0 / ((1 + 2 * ρ) * (s : ℝ))) + 1
      (∀ r, ∀ y ∈ U_fin, d_0 * (R : ℝ) ≤ eucDist y (w_init r)) →
      (∀ z j, eucDist (child z j) z < (1 + 2 * ρ) * (s : ℝ) * (R : ℝ)) →
      ∃ (ι : Type) (_ : Fintype ι) (depth : ι → Fin (D_max + 1)) (dist : ι → ℝ)
        (center : ι → ℤ × ℤ × ℤ) (root : Fin m_init → ι),
        -- labels, roots and children
        (∀ z : ι, dist z = d_0 - ((depth z : ℕ) : ℝ) * ((1 + 2 * ρ) * (s : ℝ))) ∧
        (∀ r, (depth (root r) : ℕ) = 0 ∧ center (root r) = w_init r ∧ dist (root r) = d_0) ∧
        (∀ z : ι, 2 * (s : ℝ) ≤ dist z →
          ∃ C_idx : Fin (p₂ (center z)) → ι, ∀ j,
            center (C_idx j) = child (center z) j ∧
            dist (C_idx j) = dist z - (1 + 2 * ρ) * (s : ℝ)) ∧
        -- the label times `R` is a lower bound for the distance to `U_fin`
        (∀ z : ι, ∀ y ∈ U_fin, dist z * (R : ℝ) ≤ eucDist y (center z)) ∧
        (∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z → ∀ y ∈ U_fin,
          (1 - 2 * ρ) * (s : ℝ) * (R : ℝ) ≤ eucDist y (center z)) ∧
        -- nodes with a further step: `U_fin` is outside the outer ball
        (∀ z : ι, 2 * (s : ℝ) ≤ dist z → Disjoint U_fin (OuterBall (center z))) ∧
        -- all remaining nodes: separation of the center cube from `U_fin`, and the ratio
        (∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
          ∀ y ∈ U_fin, ∀ v ∈ cubePts (center z) a,
            1 / 4 * (s : ℝ) * (R : ℝ) ≤ eucDist y v ∧
            ∀ u ∈ cubePts (center z) a, ∀ u' ∈ cubePts (center z) a,
              eucDist u u' ≤ 2 * eucDist y v) ∧
        ((1 - 2 * ρ) * (s : ℝ) ≤ d_0 → ∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z)) := by
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_one : 1 < Real.sqrt 3 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hsqrt3_two : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · intro R a s ρ lam z₀ hR ha hs hρ hρ4 hlam hmesh hsep sqDist eucDist cubePts r_out E_ball
      Shell₁ OuterBall Shell₂
    have hR' : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have ha' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hsR : 3 ≤ (s : ℝ) * (R : ℝ) := by nlinarith
    obtain ⟨-, -, ⟨-, -, hgap⟩, p₁, p₂, U, V, w₁, w₂, hUd, hVd, hUu, hVu, hp₁, hp₂, hw₁, hw₂, -⟩ :=
      sec3_smooth_bump_tail_and_euclidean_two_shell_partition_proof.2.1 R a s ρ z₀ hR ha hs hρ hρ4
        hsep
    obtain ⟨n₁, e₁, hn₁, he₁, hne₁, hu₁⟩ := drop_empty_patches U
    obtain ⟨n₂, e₂, hn₂, he₂, hne₂, hu₂⟩ := drop_empty_patches V
    have hr_out : (r_out : ℝ) ≤ (1 + ρ) * (s : ℝ) * (R : ℝ) := Nat.floor_le (by positivity)
    -- The mesh condition gives `√3 ≤ ρ s R`, hence `ρ s R - 1 ≥ (1 - 1 / √3) ρ s R`.
    have hdist : ∀ x ∈ E_ball, ∀ y ∈ Shell₂,
        (1 - 1 / Real.sqrt 3) * ρ * (s : ℝ) * (R : ℝ) ≤ eucDist x y := by
      intro x hx y hy
      have hone : 1 ≤ ρ * (s : ℝ) * (R : ℝ) / Real.sqrt 3 :=
        (one_le_div hsqrt3).mpr (by nlinarith)
      have hxy : ρ * (s : ℝ) * (R : ℝ) - 1 ≤ eucDist x y := hgap x hx y hy
      calc (1 - 1 / Real.sqrt 3) * ρ * (s : ℝ) * (R : ℝ)
          = ρ * (s : ℝ) * (R : ℝ) - ρ * (s : ℝ) * (R : ℝ) / Real.sqrt 3 := by ring
        _ ≤ eucDist x y := by linarith
    have hdiam : ∀ x ∈ E_ball, ∀ y ∈ E_ball, eucDist x y ≤ 2 * ((s : ℝ) * (R : ℝ) + 1) :=
      fun x hx y hy => eucl_le_two_mul (Finset.mem_filter.mp hx).2.le (Finset.mem_filter.mp hy).2.le
    have hfour : 2 * ((s : ℝ) * (R : ℝ) + 1) ≤ 4 * (s : ℝ) * (R : ℝ) := by linarith
    refine ⟨⟨n₁, n₂, fun i => U (e₁ i), fun j => V (e₂ j), fun i => w₁ (e₁ i), fun j => w₂ (e₂ j),
      fun i j hij => hUd _ _ (he₁.ne hij), fun i j hij => hVd _ _ (he₂.ne hij),
      hu₁.trans hUu, hu₂.trans hVu, ⟨hn₁.trans hp₁, ?_⟩, ⟨hn₂.trans hp₂, ?_⟩,
      fun i => ⟨hne₁ i, hw₁ _ (hne₁ i)⟩, fun j => ⟨hne₂ j, hw₂ _ (hne₂ j)⟩⟩,
      hdiam, hfour, hdist, ?_⟩
    · refine shell_count_le hlam (by norm_num) ha hs hmesh ?_ (hn₁.trans hp₁)
      push_cast
      linarith
    · refine shell_count_le hlam (by norm_num) ha hs hmesh ?_ (hn₂.trans hp₂)
      have hρsR : ρ * ((s : ℝ) * (R : ℝ)) ≤ 1 / 4 * ((s : ℝ) * (R : ℝ)) :=
        mul_le_mul_of_nonneg_right hρ4.le (by positivity)
      push_cast
      linarith
    · intro x hx x' hx' u hu v hv
      have hc : 0 < (1 - 1 / Real.sqrt 3) * ρ :=
        mul_pos (sub_pos.mpr ((div_lt_one hsqrt3).mpr hsqrt3_one)) hρ
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith [hdist u hu v hv, mul_le_mul_of_nonneg_right ((hdiam x hx x' hx').trans hfour) hc.le]
  · intro b lam R a x B hb hlam hR ha hmesh sqDist eucDist cubePts cubeFaces cubeInt r_b r_sep
      d_shift InitInt InitBd hB
    have hR' : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hbR : 0 < b * (R : ℝ) := by positivity
    have hrb : (r_b : ℝ) < b * (R : ℝ) + 1 := Nat.ceil_lt_add_one hbR.le
    have hrs_ge : 3 * (b + 1) * (R : ℝ) ≤ (r_sep : ℝ) := Nat.le_ceil _
    have hrs_lt : (r_sep : ℝ) < 3 * (b + 1) * (R : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hthree : 3 * (r_b : ℝ) ≤ (r_sep : ℝ) := by linarith
    have hlt : (r_b : ℤ) < (r_sep : ℤ) := by
      have h : (r_b : ℝ) < (r_sep : ℝ) := by linarith
      exact_mod_cast h
    have hdiam : ∀ u ∈ cubePts x r_b, ∀ u' ∈ cubePts x r_b,
        eucDist u u' ≤ 2 * Real.sqrt 3 * (r_b : ℝ) := fun u hu u' hu' =>
      (eucl_le_two_mul (eucl_le_of_mem_cube hu) (eucl_le_of_mem_cube hu')).trans_eq (by ring)
    have hface : ∀ u ∈ cubePts x r_b, ∀ v ∈ InitBd, (r_sep : ℝ) - (r_b : ℝ) ≤ eucDist u v :=
      fun u hu v hv => sub_le_eucl_of_face hu hv
    refine ⟨⟨fun y hy => ?_, ?_, fun u hu v huv => ?_⟩, ?_, hdiam, by linarith, hface, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := PieceA.mem_cubePts.mp (hB hy)
      exact Finset.mem_filter.mpr ⟨PieceA.mem_cubePts.mpr
        ⟨h1.trans hlt.le, h2.trans hlt.le, h3.trans hlt.le⟩,
        h1.trans_lt hlt, h2.trans_lt hlt, h3.trans_lt hlt⟩
    · exact Finset.disjoint_left.mpr fun y hy => PieceA.cubeInt_disjoint_faces hy
    · -- A step of `ℓ¹`-length one changes each coordinate by at most one.
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hu).2
      have hstep : ∀ {t t' c : ℤ}, |t - c| < (r_sep : ℤ) → |t - t'| ≤ 1 →
          |t' - c| ≤ (r_sep : ℤ) := by
        intro t t' c ht htt
        have htri := abs_sub_le t' t c
        rw [abs_sub_comm t' t] at htri
        linarith
      have n1 := abs_nonneg (u.1 - v.1)
      have n2 := abs_nonneg (u.2.1 - v.2.1)
      have n3 := abs_nonneg (u.2.2 - v.2.2)
      exact Finset.mem_union.mpr (PieceA.mem_cubePts_iff_int_or_faces.mp (PieceA.mem_cubePts.mpr
        ⟨hstep h1 (by linarith), hstep h2 (by linarith), hstep h3 (by linarith)⟩))
    · obtain ⟨m, U, w, hm, hdisj, hunion, hw⟩ := face_partition x r_sep a ha
      have hwBd : ∀ r, w r ∈ InitBd := fun r =>
        hunion.subset (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, (hw r).1⟩)
      refine ⟨m, U, w, hdisj, hunion, hm, ?_, fun r => ⟨⟨w r, (hw r).1⟩, hwBd r, (hw r).2⟩, ?_⟩
      · have hgrid := cast_grid_count_le (N := r_sep) (Y := 12 * (b + 2)) hlam (by positivity) ha
          hmesh (by linarith)
        calc (m : ℝ) ≤ 6 * (((2 * r_sep / a : ℕ) : ℝ) + 1) ^ 2 := by exact_mod_cast hm
          _ ≤ 6 * (12 * (b + 2) / lam + 1) ^ 2 := by gcongr
      · intro d y hy r
        -- `|w - x| ≤ √3 r_sep ≤ (3 √3 (b + 1) + 1) R ≤ d_shift R`
        have hwx : eucDist (w r) x ≤ Real.sqrt 3 * (r_sep : ℝ) :=
          eucl_le_of_mem_cube (Finset.mem_of_mem_filter _ (hwBd r))
        have htri : eucDist y x ≤ eucDist y (w r) + eucDist (w r) x := eucl_triangle _ _ _
        have hceil : 3 * Real.sqrt 3 * (b + 1) + 1 ≤ (d_shift : ℝ) := by
          have h := Nat.le_ceil (3 * Real.sqrt 3 * (b + 1))
          dsimp only [d_shift]
          push_cast
          linarith
        have h1 := mul_le_mul_of_nonneg_left hrs_lt.le hsqrt3.le
        have h2 := mul_le_mul_of_nonneg_right hceil (by linarith : (0 : ℝ) ≤ (R : ℝ))
        linarith
    · intro u hu u' hu' w hw v hv
      calc eucDist u u' ≤ 2 * Real.sqrt 3 * (r_b : ℝ) := hdiam u hu u' hu'
        _ = Real.sqrt 3 * (2 * (r_b : ℝ)) := by ring
        _ ≤ Real.sqrt 3 * eucDist w v :=
            mul_le_mul_of_nonneg_left (by linarith [hface w hw v hv]) hsqrt3.le
  · intro R a s m_init ρ d_0 U_fin w_init p₂ child hR hs hρ hρ4 hsep sqDist eucDist cubePts
      OuterBall D_max hroot hchild
    have hR' : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hsR : 3 ≤ (s : ℝ) * (R : ℝ) := by nlinarith
    have hρsR : ρ * ((s : ℝ) * (R : ℝ)) ≤ 1 / 4 * ((s : ℝ) * (R : ℝ)) :=
      mul_le_mul_of_nonneg_right hρ4.le (by positivity)
    have hstep : 0 < (1 + 2 * ρ) * (s : ℝ) := by positivity
    -- Paths of length `n` with their end centers. A path is extended only while its label is
    -- at least `2 s`.
    let level : ℕ → (T : Type) × (T → ℤ × ℤ × ℤ) := fun n =>
      Nat.rec ⟨Fin m_init, w_init⟩ (fun k L =>
        ⟨(t : L.1) × {_i : Fin (p₂ (L.2 t)) //
            2 * (s : ℝ) ≤ d_0 - (k : ℝ) * ((1 + 2 * ρ) * (s : ℝ))},
          fun u => child (L.2 u.1) u.2.1⟩) n
    have hfin : ∀ n, Finite (level n).1 := by
      intro n
      induction n with
      | zero => exact inferInstanceAs (Finite (Fin m_init))
      | succ k ih =>
        exact inferInstanceAs (Finite ((t : (level k).1) × {_i : Fin (p₂ ((level k).2 t)) //
          2 * (s : ℝ) ≤ d_0 - (k : ℝ) * ((1 + 2 * ρ) * (s : ℝ))}))
    have hlabel : ∀ n, ∀ t : (level n).1, ∀ y ∈ U_fin,
        (d_0 - (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ))) * (R : ℝ) ≤ eucDist y ((level n).2 t) := by
      intro n
      induction n with
      | zero =>
        intro t y hy
        rw [Nat.cast_zero, zero_mul, sub_zero]
        exact hroot t y hy
      | succ k ih =>
        rintro ⟨t, i, -⟩ y hy
        have h1 := ih t y hy
        have h2 : eucDist (child ((level k).2 t) i) ((level k).2 t) <
          (1 + 2 * ρ) * (s : ℝ) * (R : ℝ) := hchild _ i
        have h3 : eucDist y ((level k).2 t) ≤ eucDist y (child ((level k).2 t) i) +
          eucDist (child ((level k).2 t) i) ((level k).2 t) := eucl_triangle _ _ _
        change _ ≤ eucDist y (child ((level k).2 t) i)
        push_cast
        linarith
    have hlow : (1 - 2 * ρ) * (s : ℝ) ≤ d_0 → ∀ n, (level n).1 →
        (1 - 2 * ρ) * (s : ℝ) ≤ d_0 - (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) := by
      intro hd n t
      cases n with
      | zero => rwa [Nat.cast_zero, zero_mul, sub_zero]
      | succ k =>
        have hk := t.2.2
        push_cast
        linarith
    have hdepth : ∀ n : ℕ, 2 * (s : ℝ) ≤ d_0 - (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) →
        n + 1 < D_max + 1 := by
      intro n hn
      refine Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hstep).mpr ?_)))
      linarith [le_max_left d_0 0]
    have hcenter : ∀ z : (j : Fin (D_max + 1)) × (level j).1,
        (1 - 2 * ρ) * (s : ℝ) ≤ d_0 - ((z.1 : ℕ) : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) →
        ∀ y ∈ U_fin, (1 - 2 * ρ) * (s : ℝ) * (R : ℝ) ≤ eucDist y ((level z.1).2 z.2) :=
      fun z hz y hy =>
        (mul_le_mul_of_nonneg_right hz (by linarith)).trans (hlabel z.1 z.2 y hy)
    refine ⟨(j : Fin (D_max + 1)) × (level j).1, Fintype.ofFinite _, Sigma.fst,
      fun z => d_0 - ((z.1 : ℕ) : ℝ) * ((1 + 2 * ρ) * (s : ℝ)), fun z => (level z.1).2 z.2,
      fun r => ⟨⟨0, Nat.succ_pos _⟩, r⟩, fun _ => rfl, fun r => ⟨rfl, rfl, ?_⟩, fun z hz => ?_,
      fun z => hlabel z.1 z.2, hcenter, fun z hz => ?_, fun z hz y hy v hv => ?_,
      fun hd z => hlow hd z.1 z.2⟩
    · dsimp only
      rw [Nat.cast_zero, zero_mul, sub_zero]
    · refine ⟨fun j => ⟨⟨z.1 + 1, hdepth z.1 hz⟩, ⟨z.2, j, hz⟩⟩, fun j => ⟨rfl, ?_⟩⟩
      dsimp only
      push_cast
      ring
    · refine Finset.disjoint_left.mpr fun y hyU hyO => ?_
      have h1 : eucDist y ((level z.1).2 z.2) < (1 + ρ) * (s : ℝ) * (R : ℝ) + 1 :=
        (Finset.mem_filter.mp hyO).2
      have h2 := mul_le_mul_of_nonneg_right hz (by linarith : (0 : ℝ) ≤ (R : ℝ))
      linarith [hlabel z.1 z.2 y hyU]
    · have hcube : ∀ u ∈ cubePts ((level z.1).2 z.2) a,
          eucDist u ((level z.1).2 z.2) ≤ Real.sqrt 3 * (a : ℝ) := fun u hu =>
        eucl_le_of_mem_cube hu
      have htri : eucDist y ((level z.1).2 z.2) ≤ eucDist y v + eucDist v ((level z.1).2 z.2) :=
        eucl_triangle _ _ _
      have hquarter : 1 / 4 * (s : ℝ) * (R : ℝ) ≤ eucDist y v := by
        linarith [hcenter z hz y hy, hcube v hv]
      refine ⟨hquarter, fun u hu u' hu' => ?_⟩
      have hdiam : eucDist u u' ≤ 2 * (Real.sqrt 3 * (a : ℝ)) :=
        eucl_le_two_mul (hcube u hu) (hcube u' hu')
      linarith

end IsingStableParticles.Proofs
