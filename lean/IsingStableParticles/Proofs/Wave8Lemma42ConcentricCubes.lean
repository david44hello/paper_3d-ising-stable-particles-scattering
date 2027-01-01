-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.TorusCounting
public import IsingStableParticles.Proofs.Wave2FiniteIsingBridge
public import IsingStableParticles.Proofs.Wave3RowTransfer
public import IsingStableParticles.Proofs.Wave3PrefixAndUnification

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators
open Filter Topology

/-!
# Section 4.2: Concrete Three-Concentric-Cube Geometry (`0.35 w / 0.40 w / 0.45 w`) & Lemma 4.2 Discharge

This file proves two theorems for Section 4.2 (Lemma 4.2):

1. **`sec4_concentric_cubes_torus_box_geometry_and_dlr_iso_proof`** (standalone, zero external
 premises):
 For any `w ≥ 100`, `R ≥ 3`, `W₁, W₂, W₃ ≥ w`, `β ≥ 0`, `h : ℝ`, sets the exact integer radii
 `r_A = (7 * w * R) / 20`, `r_L = (8 * w * R) / 20`, `r_B = (9 * w * R) / 20`, ceiling large-cube
 radius `rad_L = (w * R + 39) / 40 ≥ (w / 40) * R`, and small-cube radius `rad_s = 4 * R`,
 satisfying `(2/3) w R ≤ 2 r_A`, `p = s_A³ ≤ w³`, and `q = 6 s_L² ≤ 6 w²`, and constructs:
 - Concrete concentric cubes `A` (`0.35 w`), `Int_L_cube / L` (`0.40 w`), `Int_B_cube / B`
 (`0.45 w`) embedded into `TorusBox W₁ W₂ W₃ R` via the canonical signed-coordinate map;
 - Concrete partitions `A_pat : Fin p → Finset (TorusBox W₁ W₂ W₃ R)` of `A` and
 `L_pat : Fin q → Finset (TorusBox W₁ W₂ W₃ R)` of `L` (assigning corners and edges to the
 first saturated face in priority order to prevent double counting);
 - Concrete embedded cubes `(Int_L b, S_L b)` of ceiling radius `rad_L` around `L_pat b`
 (disjoint from `A` and `B`, separated in `torusBoxModel.J`) and `(Int_s a, S_s a)` of radius
 `rad_s` around `A_pat a` (disjoint from `L` and `B`, separated in `pinnedPrefixModel.J`);
 - Exact finite-volume DLR conditional-law isomorphisms proving that `torusBoxModel W₁ W₂ W₃ R`
 has the **identical** conditional expectations on `A` given `B`, on `L_pat b` given `S_L b`,
 and on `A_pat a` given `S_s a` inside `pinnedPrefixModel`, as the canonical reference periodic
 cube `M₀ = torusBoxModel w w w R`, and hence every expectation of an `A`-supported observable
 in `torusBoxModel W₁ W₂ W₃ R` is a boundary-law average of `M₀.condExpect B₀ · f`.

2. **`sec4_concentric_cubes_to_cylinder_bulk_compare_system_proof`** (conditional Section 4.2 bridge):
 Given `E : ExteriorComparisonSystem reg seq` (Theorem 3.1), `M_bd ≥ 1`, unpinned bulk matching
 on the concrete ceiling-radius `rad_L`-cubes and fixed-pin bounded ratio on the concrete
 `4 R`-cubes inside the single finite reference periodic cube `M₀ = torusBoxModel w w w (seq.R k)`,
 plus common-DLR boundary averages for `expCyl`, `expCube`, and `expBulk` over `B₀` (requiring NO
 equality between `M₀`'s unconditional marginal and the infinite-volume bulk marginal):
 invokes `#63(2)` (`finite_ising_dlr_prefix_factorization_4_2_proof`) and `#53`
 (`sec4_log_ratio_to_lem42_43_44_proof`) on `M₀`, cancels the common reference marginal `M₀.expect`
 by the triangle inequality (`≤ 2 (e^ε - 1) ‖G‖_∞ ≤ 4 ε ‖G‖_∞`), constructs
 `CylinderBulkCompareSystem reg seq` at rate `E.ν`, and invokes `cylinder_bulk_comparison_proof`
 (`Lemma 4.2`).
-/

/-! ### Part 1: Elementary `ℕ` distance, `Finset` helpers, `ZMod` embedding, and `exp x - 1 ≤ 2 x` -/

private lemma exp_sub_one_le_two_mul_w8g4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have h := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, div_one, zero_add, Nat.cast_ofNat] at h
  have habs := le_of_abs_le h
  rw [abs_of_nonneg hx0] at habs
  have hsq : x ^ 2 ≤ x := by nlinarith
  nlinarith

private lemma disjoint_image_of_inj {α β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {s t : Finset α} (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rcases Finset.mem_image.mp hy1 with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hy2 with ⟨b, hb, hab⟩
  have heq := hf hab
  subst heq
  exact Finset.disjoint_left.mp h ha hb

private lemma biUnion_image_eq {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset ι) (t : ι → Finset α) (f : α → β) :
    s.biUnion (fun i => (t i).image f) = (s.biUnion t).image f := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, a, ha, rfl⟩; exact ⟨a, ⟨i, hi, ha⟩, rfl⟩
  · rintro ⟨a, ⟨i, hi, ha⟩, rfl⟩; exact ⟨i, hi, a, ha, rfl⟩

private def natDist (a b : ℕ) : ℕ :=
  if b ≤ a then a - b else b - a

private lemma natDist_comm (a b : ℕ) : natDist a b = natDist b a := by
  unfold natDist; split_ifs <;> omega

private lemma natDist_self (a : ℕ) : natDist a a = 0 := by
  unfold natDist; simp

private lemma natDist_triangle (a b c : ℕ) : natDist a c ≤ natDist a b + natDist b c := by
  unfold natDist; split_ifs <;> omega

private lemma natDist_step (a b c : ℕ) (h : natDist a b ≤ 1) :
    natDist a c ≤ natDist b c + 1 :=
  le_trans (natDist_triangle a b c) (by omega)

private lemma natDist_eq_iff (x r_B r_L : ℕ) (hLB : r_L ≤ r_B) :
    natDist x r_B = r_L ↔ x = r_B - r_L ∨ x = r_B + r_L := by
  unfold natDist; split_ifs <;> omega

private lemma natDist_lt_iff (x r_B r_L : ℕ) (hLB : r_L ≤ r_B) :
    natDist x r_B < r_L ↔ r_B - r_L < x ∧ x < r_B + r_L := by
  unfold natDist; split_ifs <;> omega

private lemma embedCoord_injective {N r : ℕ} [NeZero N] (hr : 2 * r < N) :
    Function.Injective (fun u : Fin (2 * r + 1) => ((u.1 : ZMod N) - (r : ZMod N))) := by
  intro u v huv
  have heq : (u.1 : ZMod N) = (v.1 : ZMod N) := sub_left_inj.mp huv
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    at hval
  exact Fin.ext hval

private lemma embedCoord_add_one_iff {N r : ℕ} [NeZero N] (hr : 2 * r + 1 < N)
    (u v : Fin (2 * r + 1)) :
    ((v.1 : ZMod N) - (r : ZMod N)) = ((u.1 : ZMod N) - (r : ZMod N)) + 1 ↔
      v.1 = u.1 + 1 := by
  constructor
  · intro h
    have h1 : (v.1 : ZMod N) = ((u.1 + 1 : ℕ) : ZMod N) := by
      rw [Nat.cast_add, Nat.cast_one]
      have h2 : (v.1 : ZMod N) - (r : ZMod N) = (u.1 : ZMod N) + 1 - (r : ZMod N) := by
        rw [h]; ring
      exact sub_left_inj.mp h2
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      at hval
    exact hval
  · intro h
    rw [h, Nat.cast_add, Nat.cast_one]
    ring

private abbrev RefCube (r : ℕ) := Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1)

private def embedRefCube (W1 W2 W3 R r : ℕ)
    [NeZero (W1 * R)] [NeZero (W2 * R)] [NeZero (W3 * R)]
    (u : RefCube r) : TorusBox W1 W2 W3 R :=
  (((u.1.1 : ZMod (W1 * R)) - (r : ZMod (W1 * R))),
   ((u.2.1.1 : ZMod (W2 * R)) - (r : ZMod (W2 * R))),
   ((u.2.2.1 : ZMod (W3 * R)) - (r : ZMod (W3 * R))))

private lemma embedRefCube_injective (W1 W2 W3 R r : ℕ)
    [NeZero (W1 * R)] [NeZero (W2 * R)] [NeZero (W3 * R)]
    (h1 : 2 * r < W1 * R) (h2 : 2 * r < W2 * R) (h3 : 2 * r < W3 * R) :
    Function.Injective (embedRefCube W1 W2 W3 R r) := by
  intro u v huv
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  simp only [embedRefCube, Prod.mk.injEq] at huv
  exact Prod.ext (embedCoord_injective h1 huv.1)
    (Prod.ext (embedCoord_injective h2 huv.2.1) (embedCoord_injective h3 huv.2.2))

private def refCubeInfDist {r : ℕ} (u v : RefCube r) : ℕ :=
  max (natDist u.1.1 v.1.1) (max (natDist u.2.1.1 v.2.1.1) (natDist u.2.2.1 v.2.2.1))

private lemma torusBox_embed_J_eq_and_interior_neighbors
    (W1 W2 W3 R r : ℕ) (hW1 : 1 ≤ W1) (hW2 : 1 ≤ W2) (hW3 : 1 ≤ W3) (hR : 3 ≤ R)
    [NeZero (W1 * R)] [NeZero (W2 * R)] [NeZero (W3 * R)]
    (h1 : 2 * r + 1 < W1 * R) (h2 : 2 * r + 1 < W2 * R) (h3 : 2 * r + 1 < W3 * R)
    (β h : ℝ) (hβ : 0 ≤ β) :
    let M := torusBoxModel W1 W2 W3 R hW1 hW2 hW3 hR β h hβ
    let emb := embedRefCube W1 W2 W3 R r
    (∀ u v : RefCube r,
      M.J (emb u) (emb v) =
        (if v.1.1 = u.1.1 + 1 ∧ v.2.1 = u.2.1 ∧ v.2.2 = u.2.2 then β else 0) +
        (if u.1.1 = v.1.1 + 1 ∧ u.2.1 = v.2.1 ∧ u.2.2 = v.2.2 then β else 0) +
        (if v.1 = u.1 ∧ v.2.1.1 = u.2.1.1 + 1 ∧ v.2.2 = u.2.2 then β else 0) +
        (if u.1 = v.1 ∧ u.2.1.1 = v.2.1.1 + 1 ∧ u.2.2 = v.2.2 then β else 0) +
        (if v.1 = u.1 ∧ v.2.1 = u.2.1 ∧ v.2.2.1 = u.2.2.1 + 1 then β else 0) +
        (if u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1 + 1 then β else 0)) ∧
    (∀ u : RefCube r,
      0 < u.1.1 → u.1.1 < 2 * r →
      0 < u.2.1.1 → u.2.1.1 < 2 * r →
      0 < u.2.2.1 → u.2.2.1 < 2 * r →
      ∀ y : TorusBox W1 W2 W3 R, M.J (emb u) y ≠ 0 →
        ∃ v : RefCube r, y = emb v ∧ refCubeInfDist u v ≤ 1) := by
  dsimp only
  have hinj1 := embedCoord_injective (N := W1 * R) (r := r) (by omega)
  have hinj2 := embedCoord_injective (N := W2 * R) (r := r) (by omega)
  have hinj3 := embedCoord_injective (N := W3 * R) (r := r) (by omega)
  constructor
  · intro u v
    have hc1 : embedRefCube W1 W2 W3 R r v =
        ((embedRefCube W1 W2 W3 R r u).1 + 1, (embedRefCube W1 W2 W3 R r u).2.1,
         (embedRefCube W1 W2 W3 R r u).2.2) ↔
        v.1.1 = u.1.1 + 1 ∧ v.2.1 = u.2.1 ∧ v.2.2 = u.2.2 := by
      simp only [embedRefCube, Prod.mk.injEq, embedCoord_add_one_iff h1,
        hinj2.eq_iff, hinj3.eq_iff]
    have hc2 : embedRefCube W1 W2 W3 R r u =
        ((embedRefCube W1 W2 W3 R r v).1 + 1, (embedRefCube W1 W2 W3 R r v).2.1,
         (embedRefCube W1 W2 W3 R r v).2.2) ↔
        u.1.1 = v.1.1 + 1 ∧ u.2.1 = v.2.1 ∧ u.2.2 = v.2.2 := by
      simp only [embedRefCube, Prod.mk.injEq, embedCoord_add_one_iff h1,
        hinj2.eq_iff, hinj3.eq_iff]
    have hc3 : embedRefCube W1 W2 W3 R r v =
        ((embedRefCube W1 W2 W3 R r u).1, (embedRefCube W1 W2 W3 R r u).2.1 + 1,
         (embedRefCube W1 W2 W3 R r u).2.2) ↔
        v.1 = u.1 ∧ v.2.1.1 = u.2.1.1 + 1 ∧ v.2.2 = u.2.2 := by
      simp only [embedRefCube, Prod.mk.injEq, hinj1.eq_iff, embedCoord_add_one_iff h2,
        hinj3.eq_iff]
    have hc4 : embedRefCube W1 W2 W3 R r u =
        ((embedRefCube W1 W2 W3 R r v).1, (embedRefCube W1 W2 W3 R r v).2.1 + 1,
         (embedRefCube W1 W2 W3 R r v).2.2) ↔
        u.1 = v.1 ∧ u.2.1.1 = v.2.1.1 + 1 ∧ u.2.2 = v.2.2 := by
      simp only [embedRefCube, Prod.mk.injEq, hinj1.eq_iff, embedCoord_add_one_iff h2,
        hinj3.eq_iff]
    have hc5 : embedRefCube W1 W2 W3 R r v =
        ((embedRefCube W1 W2 W3 R r u).1, (embedRefCube W1 W2 W3 R r u).2.1,
         (embedRefCube W1 W2 W3 R r u).2.2 + 1) ↔
        v.1 = u.1 ∧ v.2.1 = u.2.1 ∧ v.2.2.1 = u.2.2.1 + 1 := by
      simp only [embedRefCube, Prod.mk.injEq, hinj1.eq_iff, hinj2.eq_iff,
        embedCoord_add_one_iff h3]
    have hc6 : embedRefCube W1 W2 W3 R r u =
        ((embedRefCube W1 W2 W3 R r v).1, (embedRefCube W1 W2 W3 R r v).2.1,
         (embedRefCube W1 W2 W3 R r v).2.2 + 1) ↔
        u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.1 = v.2.2.1 + 1 := by
      simp only [embedRefCube, Prod.mk.injEq, hinj1.eq_iff, hinj2.eq_iff,
        embedCoord_add_one_iff h3]
    simp only [torusBoxModel, hc1, hc2, hc3, hc4, hc5, hc6]
  · intro u hu1l hu1u hu2l hu2u hu3l hu3u y hJ
    by_cases hA : y = ((embedRefCube W1 W2 W3 R r u).1 + 1, (embedRefCube W1 W2 W3 R r u).2.1,
        (embedRefCube W1 W2 W3 R r u).2.2)
    · refine ⟨(⟨u.1.1 + 1, by omega⟩, u.2.1, u.2.2), ?_, ?_⟩
      · rw [hA]; simp only [embedRefCube, Prod.mk.injEq, Nat.cast_add, Nat.cast_one, and_true]; ring
      · simp [refCubeInfDist, natDist]
    by_cases hB : embedRefCube W1 W2 W3 R r u = (y.1 + 1, y.2.1, y.2.2)
    · refine ⟨(⟨u.1.1 - 1, by omega⟩, u.2.1, u.2.2), ?_, ?_⟩
      · rcases y with ⟨y1, y2, y3⟩
        simp only [embedRefCube, Prod.mk.injEq] at hB ⊢
        refine ⟨?_, hB.2.1.symm, hB.2.2.symm⟩
        rw [Nat.cast_sub (by omega : 1 ≤ u.1.1), Nat.cast_one]
        linear_combination -hB.1
      · simp only [refCubeInfDist, natDist]
        split_ifs <;> omega
    by_cases hC : y = ((embedRefCube W1 W2 W3 R r u).1, (embedRefCube W1 W2 W3 R r u).2.1 + 1,
        (embedRefCube W1 W2 W3 R r u).2.2)
    · refine ⟨(u.1, ⟨u.2.1.1 + 1, by omega⟩, u.2.2), ?_, ?_⟩
      · rw [hC]; simp only [embedRefCube, Prod.mk.injEq, Nat.cast_add, Nat.cast_one, true_and, and_true]; ring
      · simp [refCubeInfDist, natDist]
    by_cases hD : embedRefCube W1 W2 W3 R r u = (y.1, y.2.1 + 1, y.2.2)
    · refine ⟨(u.1, ⟨u.2.1.1 - 1, by omega⟩, u.2.2), ?_, ?_⟩
      · rcases y with ⟨y1, y2, y3⟩
        simp only [embedRefCube, Prod.mk.injEq] at hD ⊢
        refine ⟨hD.1.symm, ?_, hD.2.2.symm⟩
        rw [Nat.cast_sub (by omega : 1 ≤ u.2.1.1), Nat.cast_one]
        linear_combination -hD.2.1
      · simp only [refCubeInfDist, natDist]
        split_ifs <;> omega
    by_cases hE : y = ((embedRefCube W1 W2 W3 R r u).1, (embedRefCube W1 W2 W3 R r u).2.1,
        (embedRefCube W1 W2 W3 R r u).2.2 + 1)
    · refine ⟨(u.1, u.2.1, ⟨u.2.2.1 + 1, by omega⟩), ?_, ?_⟩
      · rw [hE]; simp only [embedRefCube, Prod.mk.injEq, Nat.cast_add, Nat.cast_one, true_and]; ring
      · simp [refCubeInfDist, natDist]
    by_cases hF : embedRefCube W1 W2 W3 R r u = (y.1, y.2.1, y.2.2 + 1)
    · refine ⟨(u.1, u.2.1, ⟨u.2.2.1 - 1, by omega⟩), ?_, ?_⟩
      · rcases y with ⟨y1, y2, y3⟩
        simp only [embedRefCube, Prod.mk.injEq] at hF ⊢
        refine ⟨hF.1.symm, hF.2.1.symm, ?_⟩
        rw [Nat.cast_sub (by omega : 1 ≤ u.2.2.1), Nat.cast_one]
        linear_combination -hF.2.2
      · simp only [refCubeInfDist, natDist]
        split_ifs <;> omega
    exfalso
    apply hJ
    simp [torusBoxModel, hA, hB, hC, hD, hE, hF]

/-! ### Part 2: General Finite-Volume DLR Conditional-Expectation Isomorphism & Small-Cube Helpers -/

private lemma finite_ising_embedded_condExpect_formula
    {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (IntA BdA : Finset α) (hIS : Disjoint IntA BdA)
    (emb : α → V) (hemb : Function.Injective emb)
    (hsep : ∀ u ∈ IntA, ∀ y : V, y ∉ (IntA ∪ BdA).image emb → M.J (emb u) y = 0)
    (b_A : SpinConfig BdA) (b_M : SpinConfig (BdA.image emb))
    (hb_match : ∀ v : BdA, b_M ⟨emb v.1, Finset.mem_image_of_mem emb v.2⟩ = b_A v)
    (f_M : SpinConfig V → ℝ) (g_A : SpinConfig IntA → ℝ)
    (hf_match : ∀ σ : SpinConfig V, f_M σ = g_A (fun u => σ (emb u.1))) :
    M.condExpect (BdA.image emb) b_M f_M =
      (∑ τI : SpinConfig IntA,
        Real.exp (
          (1 / 2 : ℝ) * (∑ u : IntA, ∑ v : IntA,
            M.J (emb u.1) (emb v.1) * spinVal (τI u) * spinVal (τI v)) +
          (∑ u : IntA, ∑ v : BdA,
            M.J (emb u.1) (emb v.1) * spinVal (τI u) * spinVal (b_A v)) +
          (∑ u : IntA, M.h (emb u.1) * spinVal (τI u))) * g_A τI) /
      (∑ τI : SpinConfig IntA,
        Real.exp (
          (1 / 2 : ℝ) * (∑ u : IntA, ∑ v : IntA,
            M.J (emb u.1) (emb v.1) * spinVal (τI u) * spinVal (τI v)) +
          (∑ u : IntA, ∑ v : BdA,
            M.J (emb u.1) (emb v.1) * spinVal (τI u) * spinVal (b_A v)) +
          (∑ u : IntA, M.h (emb u.1) * spinVal (τI u)))) := by
  classical
  let IntV : Finset V := IntA.image emb
  let BdV : Finset V := BdA.image emb
  let ExtV : Finset V := Finset.univ \ IntV
  have hIntExt_disj : Disjoint IntV ExtV := Finset.disjoint_sdiff
  have hIntExt_union : IntV ∪ ExtV = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ IntV)
  have hIntBd_disj : Disjoint IntV BdV := disjoint_image_of_inj hemb hIS
  have hBd_sub_Ext : BdV ⊆ ExtV := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hIntBd_disj hx⟩
  let H_int : SpinConfig IntA → ℝ := fun τI =>
    (1 / 2 : ℝ) * (∑ u : IntA, ∑ v : IntA,
      M.J (emb u.1) (emb v.1) * spinVal (τI u) * spinVal (τI v)) +
    (∑ u : IntA, ∑ v : BdA,
      M.J (emb u.1) (emb v.1) * spinVal (τI u) * spinVal (b_A v)) +
    (∑ u : IntA, M.h (emb u.1) * spinVal (τI u))
  let H_ext : SpinConfig ExtV → ℝ := fun τE =>
    (1 / 2 : ℝ) * (∑ x : ExtV, ∑ y : ExtV,
      M.J x.1 y.1 * spinVal (τE x) * spinVal (τE y)) +
    (∑ x : ExtV, M.h x.1 * spinVal (τE x))
  let ExtPin : Finset (SpinConfig ExtV) :=
    Finset.univ.filter (fun τE =>
      ∀ v : BdA, τE ⟨emb v.1, hBd_sub_Ext (Finset.mem_image_of_mem emb v.2)⟩ = b_A v)
  have hham_split : ∀ σ ∈ pinConfigs BdV b_M,
      M.hamiltonian σ = H_int (fun u => σ (emb u.1)) + H_ext (fun x => σ x.1) := by
    intro σ hσ
    have hσ_bd : ∀ v : BdA, σ (emb v.1) = b_A v := fun v =>
      ((Finset.mem_filter.mp hσ).2 ⟨emb v.1, Finset.mem_image_of_mem emb v.2⟩).trans (hb_match v)
    unfold FiniteIsingModel.hamiltonian
    have hfield : (∑ x : V, M.h x * spinVal (σ x)) =
        (∑ u : IntA, M.h (emb u.1) * spinVal (σ (emb u.1))) +
        (∑ x : ExtV, M.h x.1 * spinVal (σ x.1)) := by
      rw [← hIntExt_union, Finset.sum_union hIntExt_disj]
      congr 1
      · rw [Finset.sum_image (fun a _ b _ h => hemb h), ← Finset.sum_coe_sort IntA]
      · exact (Finset.sum_coe_sort ExtV (fun x => M.h x * spinVal (σ x))).symm
    have hbond : (∑ x : V, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        (∑ u : IntA, ∑ v : IntA, M.J (emb u.1) (emb v.1) * spinVal (σ (emb u.1)) * spinVal (σ (emb v.1))) +
        2 * (∑ u : IntA, ∑ v : BdA, M.J (emb u.1) (emb v.1) * spinVal (σ (emb u.1)) * spinVal (b_A v)) +
        (∑ x : ExtV, ∑ y : ExtV, M.J x.1 y.1 * spinVal (σ x.1) * spinVal (σ y.1)) := by
      rw [← hIntExt_union, Finset.sum_union hIntExt_disj]
      have hinner : ∀ x : V, (∑ y ∈ IntV ∪ ExtV, M.J x y * spinVal (σ x) * spinVal (σ y)) =
          (∑ y ∈ IntV, M.J x y * spinVal (σ x) * spinVal (σ y)) +
          (∑ y ∈ ExtV, M.J x y * spinVal (σ x) * spinVal (σ y)) := fun x =>
        Finset.sum_union hIntExt_disj
      simp_rw [hinner, Finset.sum_add_distrib]
      have hIE : (∑ x ∈ IntV, ∑ y ∈ ExtV, M.J x y * spinVal (σ x) * spinVal (σ y)) =
          ∑ u : IntA, ∑ v : BdA, M.J (emb u.1) (emb v.1) * spinVal (σ (emb u.1)) * spinVal (b_A v) := by
        rw [Finset.sum_image (fun a _ b _ h => hemb h), ← Finset.sum_coe_sort IntA]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hsub : (∑ y ∈ ExtV, M.J (emb u.1) y * spinVal (σ (emb u.1)) * spinVal (σ y)) =
            ∑ y ∈ BdV, M.J (emb u.1) y * spinVal (σ (emb u.1)) * spinVal (σ y) := by
          symm
          refine Finset.sum_subset hBd_sub_Ext fun y hyE hyB => ?_
          have hyI : y ∉ IntV := (Finset.mem_sdiff.mp hyE).2
          have hyU : y ∉ (IntA ∪ BdA).image emb := by
            rw [Finset.image_union, Finset.mem_union]
            exact not_or.mpr ⟨hyI, hyB⟩
          rw [hsep u.1 u.2 y hyU, zero_mul, zero_mul]
        rw [hsub, Finset.sum_image (fun a _ b _ h => hemb h), ← Finset.sum_coe_sort BdA]
        refine Finset.sum_congr rfl fun v _ => by rw [hσ_bd v]
      have hEI : (∑ x ∈ ExtV, ∑ y ∈ IntV, M.J x y * spinVal (σ x) * spinVal (σ y)) =
          ∑ x ∈ IntV, ∑ y ∈ ExtV, M.J x y * spinVal (σ x) * spinVal (σ y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          rw [M.J_symm y x]; ring
      have hII : (∑ x ∈ IntV, ∑ y ∈ IntV, M.J x y * spinVal (σ x) * spinVal (σ y)) =
          ∑ u : IntA, ∑ v : IntA, M.J (emb u.1) (emb v.1) * spinVal (σ (emb u.1)) * spinVal (σ (emb v.1)) := by
        rw [Finset.sum_image (fun a _ b _ h => hemb h), ← Finset.sum_coe_sort IntA]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => hemb h), ← Finset.sum_coe_sort IntA]
      have hEE : (∑ x ∈ ExtV, ∑ y ∈ ExtV, M.J x y * spinVal (σ x) * spinVal (σ y)) =
          ∑ x : ExtV, ∑ y : ExtV, M.J x.1 y.1 * spinVal (σ x.1) * spinVal (σ y.1) := by
        rw [← Finset.sum_coe_sort ExtV]
        refine Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort ExtV _).symm
      rw [hEI, hIE, hII, hEE]; ring
    rw [hfield, hbond]; dsimp [H_int, H_ext]; ring
  let merge : SpinConfig IntA × {τE : SpinConfig ExtV // τE ∈ ExtPin} →
      {σ : SpinConfig V // σ ∈ pinConfigs BdV b_M} := fun ⟨τI, ⟨τE, hτE⟩⟩ =>
    ⟨fun x =>
      if hx : x ∈ IntV then
        τI ⟨(Finset.mem_image.mp hx).choose, (Finset.mem_image.mp hx).choose_spec.1⟩
      else
        τE ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩,
     by
      rw [pinConfigs, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun v => ?_⟩
      rcases v with ⟨vx, hvx⟩
      rcases Finset.mem_image.mp hvx with ⟨w, hw, rfl⟩
      have hnotI : emb w ∉ IntV := Finset.disjoint_right.mp hIntBd_disj hvx
      simp only [hnotI, ↓reduceDIte]
      have h1 := (Finset.mem_filter.mp hτE).2 ⟨w, hw⟩
      have h2 := hb_match ⟨w, hw⟩
      exact h1.trans h2.symm⟩
  have hmerge_int : ∀ (τI : SpinConfig IntA) (pE : {τE : SpinConfig ExtV // τE ∈ ExtPin}) (u : IntA),
      (merge (τI, pE)).1 (emb u.1) = τI u := by
    intro τI pE u
    have hx : emb u.1 ∈ IntV := Finset.mem_image_of_mem emb u.2
    dsimp [merge]
    simp only [hx, ↓reduceDIte]
    congr 1
    exact Subtype.ext (hemb (Finset.mem_image.mp hx).choose_spec.2)
  have hmerge_ext : ∀ (τI : SpinConfig IntA) (pE : {τE : SpinConfig ExtV // τE ∈ ExtPin}) (x : ExtV),
      (merge (τI, pE)).1 x.1 = pE.1 x := by
    intro τI pE x
    have hx : x.1 ∉ IntV := (Finset.mem_sdiff.mp x.2).2
    dsimp [merge]
    simp only [hx, ↓reduceDIte]
  let splitFn : {σ : SpinConfig V // σ ∈ pinConfigs BdV b_M} →
      SpinConfig IntA × {τE : SpinConfig ExtV // τE ∈ ExtPin} := fun ⟨σ, hσ⟩ =>
    (fun u => σ (emb u.1),
     ⟨fun x => σ x.1, by
       rw [Finset.mem_filter]
       refine ⟨Finset.mem_univ _, fun v => ?_⟩
       exact ((Finset.mem_filter.mp hσ).2 ⟨emb v.1, Finset.mem_image_of_mem emb v.2⟩).trans (hb_match v)⟩)
  let eqv : SpinConfig IntA × {τE : SpinConfig ExtV // τE ∈ ExtPin} ≃
      {σ : SpinConfig V // σ ∈ pinConfigs BdV b_M} :=
    { toFun := merge
      invFun := splitFn
      left_inv := fun ⟨τI, pE⟩ => by
        ext u
        · exact hmerge_int τI pE u
        · exact hmerge_ext τI pE u
      right_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        funext x
        change (merge (splitFn ⟨σ, hσ⟩)).1 x = σ x
        by_cases hx : x ∈ IntV
        · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
          exact hmerge_int (splitFn ⟨σ, hσ⟩).1 (splitFn ⟨σ, hσ⟩).2 ⟨u, hu⟩
        · exact hmerge_ext (splitFn ⟨σ, hσ⟩).1 (splitFn ⟨σ, hσ⟩).2
            ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩ }
  have hsum_fac : ∀ (h_int : SpinConfig IntA → ℝ),
      (∑ σ ∈ pinConfigs BdV b_M, M.weight σ * h_int (fun u => σ (emb u.1))) =
        (∑ τI : SpinConfig IntA, Real.exp (H_int τI) * h_int τI) *
        (∑ τE ∈ ExtPin, Real.exp (H_ext τE)) := by
    intro h_int
    rw [← Finset.sum_coe_sort (pinConfigs BdV b_M)]
    rw [← Fintype.sum_equiv eqv
      (fun p => M.weight (eqv p).1 * h_int (fun u => (eqv p).1 (emb u.1)))
      (fun s => M.weight s.1 * h_int (fun u => s.1 (emb u.1))) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (τI : SpinConfig IntA) (pE : {τE : SpinConfig ExtV // τE ∈ ExtPin}),
        M.weight (eqv (τI, pE)).1 * h_int (fun u => (eqv (τI, pE)).1 (emb u.1)) =
          (Real.exp (H_int τI) * h_int τI) * Real.exp (H_ext pE.1) := by
      intro τI pE
      unfold FiniteIsingModel.weight
      rw [hham_split _ (eqv (τI, pE)).2, Real.exp_add]
      have h1 : (fun u : IntA => (eqv (τI, pE)).1 (emb u.1)) = τI := funext (hmerge_int τI pE)
      have h2 : (fun x : ExtV => (eqv (τI, pE)).1 x.1) = pE.1 := funext (hmerge_ext τI pE)
      rw [h1, h2]; ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    exact Finset.sum_coe_sort ExtPin (fun τE => Real.exp (H_ext τE))
  have hZext_pos : 0 < ∑ τE ∈ ExtPin, Real.exp (H_ext τE) := by
    refine Finset.sum_pos (fun _ _ => Real.exp_pos _) ?_
    refine ⟨fun x => if hx : x.1 ∈ BdV then b_M ⟨x.1, hx⟩ else false, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun v => ?_⟩
    have hv : emb v.1 ∈ BdV := Finset.mem_image_of_mem emb v.2
    simp only [hv, ↓reduceDIte]
    exact hb_match v
  unfold FiniteIsingModel.condExpect
  have hnum_rew : (∑ σ ∈ pinConfigs BdV b_M, M.weight σ * f_M σ) =
      ∑ σ ∈ pinConfigs BdV b_M, M.weight σ * g_A (fun u => σ (emb u.1)) :=
    Finset.sum_congr rfl fun σ _ => by rw [hf_match σ]
  have hden_rew : (∑ σ ∈ pinConfigs BdV b_M, M.weight σ) =
      ∑ σ ∈ pinConfigs BdV b_M, M.weight σ * (fun _ : SpinConfig IntA => (1 : ℝ)) (fun u => σ (emb u.1)) :=
    Finset.sum_congr rfl fun σ _ => by ring
  rw [hnum_rew, hsum_fac g_A, hden_rew, hsum_fac (fun _ => 1)]
  simp only [mul_one]
  exact mul_div_mul_right _ _ hZext_pos.ne'

private lemma finite_ising_embedded_condExpect_eq
    {α V₁ V₂ : Type*} [Fintype α] [DecidableEq α] [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (M₁ : FiniteIsingModel V₁) (M₂ : FiniteIsingModel V₂)
    (IntA BdA : Finset α) (hIS : Disjoint IntA BdA)
    (emb₁ : α → V₁) (emb₂ : α → V₂)
    (he₁ : Function.Injective emb₁) (he₂ : Function.Injective emb₂)
    (hsep₁ : ∀ u ∈ IntA, ∀ y : V₁, y ∉ (IntA ∪ BdA).image emb₁ → M₁.J (emb₁ u) y = 0)
    (hsep₂ : ∀ u ∈ IntA, ∀ y : V₂, y ∉ (IntA ∪ BdA).image emb₂ → M₂.J (emb₂ u) y = 0)
    (hJ_eq : ∀ u ∈ IntA, ∀ v ∈ IntA ∪ BdA, M₁.J (emb₁ u) (emb₁ v) = M₂.J (emb₂ u) (emb₂ v))
    (hh_eq : ∀ u ∈ IntA, M₁.h (emb₁ u) = M₂.h (emb₂ u))
    (b₁ : SpinConfig (BdA.image emb₁)) (b₂ : SpinConfig (BdA.image emb₂))
    (hb_eq : ∀ v : BdA,
      b₁ ⟨emb₁ v.1, Finset.mem_image_of_mem emb₁ v.2⟩ =
      b₂ ⟨emb₂ v.1, Finset.mem_image_of_mem emb₂ v.2⟩)
    (f₁ : SpinConfig V₁ → ℝ) (f₂ : SpinConfig V₂ → ℝ) (g_A : SpinConfig IntA → ℝ)
    (hf₁ : ∀ σ, f₁ σ = g_A (fun u => σ (emb₁ u.1)))
    (hf₂ : ∀ σ, f₂ σ = g_A (fun u => σ (emb₂ u.1))) :
    M₁.condExpect (BdA.image emb₁) b₁ f₁ = M₂.condExpect (BdA.image emb₂) b₂ f₂ := by
  let b_A : SpinConfig BdA := fun v => b₁ ⟨emb₁ v.1, Finset.mem_image_of_mem emb₁ v.2⟩
  rw [finite_ising_embedded_condExpect_formula M₁ IntA BdA hIS emb₁ he₁ hsep₁ b_A b₁
        (fun _ => rfl) f₁ g_A hf₁,
      finite_ising_embedded_condExpect_formula M₂ IntA BdA hIS emb₂ he₂ hsep₂ b_A b₂
        (fun v => (hb_eq v).symm) f₂ g_A hf₂]
  have hH_eq : ∀ τI : SpinConfig IntA,
      ((1 / 2 : ℝ) * (∑ u : IntA, ∑ v : IntA,
          M₁.J (emb₁ u.1) (emb₁ v.1) * spinVal (τI u) * spinVal (τI v)) +
        (∑ u : IntA, ∑ v : BdA,
          M₁.J (emb₁ u.1) (emb₁ v.1) * spinVal (τI u) * spinVal (b_A v)) +
        (∑ u : IntA, M₁.h (emb₁ u.1) * spinVal (τI u))) =
      ((1 / 2 : ℝ) * (∑ u : IntA, ∑ v : IntA,
          M₂.J (emb₂ u.1) (emb₂ v.1) * spinVal (τI u) * spinVal (τI v)) +
        (∑ u : IntA, ∑ v : BdA,
          M₂.J (emb₂ u.1) (emb₂ v.1) * spinVal (τI u) * spinVal (b_A v)) +
        (∑ u : IntA, M₂.h (emb₂ u.1) * spinVal (τI u))) := by
    intro τI
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [hJ_eq u.1 u.2 v.1 (Finset.mem_union_left BdA v.2)]
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [hJ_eq u.1 u.2 v.1 (Finset.mem_union_right IntA v.2)]
    · refine Finset.sum_congr rfl fun u _ => by rw [hh_eq u.1 u.2]
  congr 1
  · refine Finset.sum_congr rfl fun τI _ => by rw [hH_eq τI]
  · refine Finset.sum_congr rfl fun τI _ => by rw [hH_eq τI]

private lemma pinnedPrefixModel_condExpect_cancel_w8g4 {V : Type*} [Fintype V] [DecidableEq V]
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
    rw [hindS_free σ₁ σ₂ h, hf_loc σ₁ σ₂ fun v hv => h v (Finset.disjoint_left.mp hIC (hU_sub hv))]
  have hnum_eq := pinnedPrefixModel_expect_eq M C τC (fun σ => indS σ * f σ) hf_free
  have hden_eq := pinnedPrefixModel_expect_eq M C τC indS hindS_free
  have hMstar_part_pos : 0 < Mstar.partFn :=
    Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  have hLHS : Mstar.condExpect S b f = Mstar.expect (fun σ => indS σ * f σ) / Mstar.expect indS := by
    unfold FiniteIsingModel.condExpect FiniteIsingModel.expect FiniteIsingModel.prob
    have hn : (∑ σ : SpinConfig V, Mstar.weight σ / Mstar.partFn * (indS σ * f σ)) =
        (∑ σ ∈ pinConfigs S b, Mstar.weight σ * f σ) / Mstar.partFn := by
      rw [Finset.sum_div, pinConfigs, Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => by dsimp [indS]; split_ifs <;> ring
    have hd : (∑ σ : SpinConfig V, Mstar.weight σ / Mstar.partFn * indS σ) =
        (∑ σ ∈ pinConfigs S b, Mstar.weight σ) / Mstar.partFn := by
      rw [Finset.sum_div, pinConfigs, Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => by dsimp [indS]; split_ifs <;> ring
    rw [hn, hd, div_div_div_cancel_right₀ hMstar_part_pos.ne']
  let τSC : SpinConfig (S ∪ C : Finset V) := fun v =>
    if hv : v.1 ∈ S then b ⟨v.1, hv⟩ else τC ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
  have hpin_union : pinConfigs (S ∪ C) τSC =
      (pinConfigs C τC).filter (fun σ => ∀ v : S, σ v.1 = b v) := by
    ext σ
    simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have hnotS : v.1 ∉ S := Finset.disjoint_right.mp hSC v.2
        simpa [τSC, hnotS] using h ⟨v.1, Finset.mem_union_right S v.2⟩
      · simpa [τSC, v.2] using h ⟨v.1, Finset.mem_union_left C v.2⟩
    · rintro ⟨hC, hS⟩ v
      dsimp [τSC]
      split_ifs with hvS
      · exact hS ⟨v.1, hvS⟩
      · exact hC ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hvS⟩
  have hZC_pos : 0 < ∑ σ ∈ pinConfigs C τC, M.weight σ := by
    refine Finset.sum_pos (fun σ _ => Real.exp_pos _) ?_
    refine ⟨fun v => if hv : v ∈ C then τC ⟨v, hv⟩ else false, ?_⟩
    simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v; simp [v.2]
  have hRHS : M.condExpect C τC (fun σ => indS σ * f σ) / M.condExpect C τC indS =
      M.condExpect (S ∪ C) τSC f := by
    unfold FiniteIsingModel.condExpect
    rw [div_div_div_cancel_right₀ hZC_pos.ne', hpin_union, Finset.sum_filter, Finset.sum_filter]
    congr 1
    · refine Finset.sum_congr rfl fun σ _ => by dsimp [indS]; split_ifs <;> ring
    · refine Finset.sum_congr rfl fun σ _ => by dsimp [indS]; split_ifs <;> ring
  rw [hLHS, hnum_eq, hden_eq, hRHS]
  have hdlr := finite_ising_dlr_markov_property_proof M Int S C hIS hIC hSC hsep f
    (fun σ₁ σ₂ h => hf_loc σ₁ σ₂ fun v hv => h v (hU_sub hv)) τSC
  have hτ_eq : (fun v : S => τSC ⟨v.1, Finset.mem_union_left C v.2⟩) = b := by
    funext v; simp [τSC, v.2]
  rwa [hτ_eq] at hdlr

private lemma finite_ising_small_cube_bounded_ratio_w8g4 {V : Type*} [Fintype V] [DecidableEq V]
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
    refine Finset.sum_pos (fun σ _ => Real.exp_pos _) ?_
    refine ⟨fun v => if hv : v ∈ L then τL ⟨v, hv⟩ else false, ?_⟩
    simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v; simp [v.2]
  have hZD_pos : 0 < ∑ σ ∈ pinConfigs D τD, M.weight σ := by
    refine Finset.sum_pos (fun σ _ => Real.exp_pos _) ?_
    refine ⟨fun v => if hv : v ∈ D then τD ⟨v, hv⟩ else false, ?_⟩
    simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v; simp [v.2]
  let pD : ℝ := ∑ σ' ∈ pinConfigs D τD, M.prob σ'
  have hpD_pos : 0 < pD := by
    dsimp [pD]; unfold FiniteIsingModel.prob; rw [← Finset.sum_div]; exact div_pos hZD_pos hMpos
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
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr ?_ fun _ _ => rfl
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
          simpa [comb, hnotS] using hSL' ⟨v.1, Finset.mem_union_right S_s v.2⟩
        · simpa [comb, v.2] using hSL' ⟨v.1, Finset.mem_union_left L v.2⟩
    rw [hpart_fib (fun σ => M.weight σ * indD σ), hpart_fib (fun σ => M.weight σ), Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hZb_pos : 0 < ∑ σ ∈ pinConfigs (S_s ∪ L) (comb b), M.weight σ := by
      refine Finset.sum_pos (fun σ _ => Real.exp_pos _) ?_
      refine ⟨fun v => if hv : v ∈ S_s ∪ L then comb b ⟨v, hv⟩ else false, ?_⟩
      simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v; simp [v.2]
    have hdlr := finite_ising_dlr_markov_property_proof M Int_s S_s L hIS hIL hSL hsep indD
      hindD_loc (comb b)
    have hcombS : (fun v : S_s => comb b ⟨v.1, Finset.mem_union_left L v.2⟩) = b := by
      funext v; simp [comb, v.2]
    rw [hcombS] at hdlr
    have hle_b : M.condExpect (S_s ∪ L) (comb b) indD ≤ M_bd * m_s := by
      rw [hdlr]; exact (hbd b).2
    unfold FiniteIsingModel.condExpect at hle_b
    linarith [(div_le_iff₀ hZb_pos).mp hle_b]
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
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext σ; simp [pinConfigs, funext_iff]
    rw [hpart_univ (fun σ => M.weight σ * indD σ),
      show M.partFn = ∑ b : SpinConfig S_s, ∑ σ ∈ pinConfigs S_s b, M.weight σ from
        hpart_univ M.weight,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hZb_pos : 0 < ∑ σ ∈ pinConfigs S_s b, M.weight σ := by
      refine Finset.sum_pos (fun σ _ => Real.exp_pos _) ?_
      refine ⟨fun v => if hv : v ∈ S_s then b ⟨v, hv⟩ else false, ?_⟩
      simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v; simp [v.2]
    have hge_b : m_s ≤ M.condExpect S_s b indD := (hbd b).1
    unfold FiniteIsingModel.condExpect at hge_b
    linarith [(le_div_iff₀ hZb_pos).mp hge_b]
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

private lemma finite_ising_expect_eq_sum_condExpect {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B : Finset V) (f : SpinConfig V → ℝ) :
    M.expect f = ∑ j : SpinConfig B, (∑ σ ∈ pinConfigs B j, M.prob σ) * M.condExpect B j f := by
  have hMpos : 0 < M.partFn := Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  unfold FiniteIsingModel.expect
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun σ : SpinConfig V => fun v : B => σ v.1) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfilt : Finset.univ.filter (fun σ : SpinConfig V => (fun v : B => σ v.1) = j) =
      pinConfigs B j := by
    ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
  rw [hfilt]
  have hZj_pos : 0 < ∑ σ ∈ pinConfigs B j, M.weight σ := by
    refine Finset.sum_pos (fun σ _ => Real.exp_pos _) ?_
    refine ⟨fun v => if hv : v ∈ B then j ⟨v, hv⟩ else false, ?_⟩
    simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
    intro v; simp [v.2]
  unfold FiniteIsingModel.prob FiniteIsingModel.condExpect
  rw [← Finset.sum_div]
  have hnum : (∑ σ ∈ pinConfigs B j, M.weight σ / M.partFn * f σ) =
      (∑ σ ∈ pinConfigs B j, M.weight σ * f σ) / M.partFn := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hnum]
  field_simp [hMpos.ne', hZj_pos.ne']

private lemma finite_ising_condExpect_eq_jointDist {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (A B : Finset V)
    (μ : FiniteJointDist (SpinConfig A) (SpinConfig B))
    (hμ : ∀ i j, μ.p i j = M.jointMarginalProb A B i j)
    (fA : SpinConfig A → ℝ) :
    (M.expect (fun σ => fA (fun v => σ v.1)) = ∑ i : SpinConfig A, μ.margA {i} * fA i) ∧
    (∀ j : SpinConfig B,
      M.condExpect B j (fun σ => fA (fun v => σ v.1)) =
        ∑ i : SpinConfig A, (μ.p i j / μ.margB {j}) * fA i) := by
  have hMpos : 0 < M.partFn := Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  have hmargA_eq : ∀ i : SpinConfig A, μ.margA {i} = ∑ σ ∈ pinConfigs A i, M.prob σ := by
    intro i
    unfold FiniteJointDist.margA FiniteJointDist.jointProb
    simp only [Finset.sum_singleton, hμ]
    unfold FiniteIsingModel.jointMarginalProb
    rw [← Finset.sum_fiberwise_of_maps_to (s := pinConfigs A i) (t := Finset.univ)
      (g := fun σ => fun v : B => σ v.1) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
  have hmargB_eq : ∀ j : SpinConfig B, μ.margB {j} = ∑ σ ∈ pinConfigs B j, M.prob σ := by
    intro j
    unfold FiniteJointDist.margB FiniteJointDist.jointProb
    simp only [Finset.sum_singleton, hμ]
    unfold FiniteIsingModel.jointMarginalProb
    rw [← Finset.sum_fiberwise_of_maps_to (s := pinConfigs B j) (t := Finset.univ)
      (g := fun σ => fun v : A => σ v.1) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, and_comm]
  constructor
  · unfold FiniteIsingModel.expect
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : SpinConfig V => fun v : A => σ v.1) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmargA_eq i, Finset.sum_mul]
    have hfilt : Finset.univ.filter (fun σ : SpinConfig V => (fun v : A => σ v.1) = i) =
        pinConfigs A i := by
      ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
    rw [hfilt]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hi : (fun v : A => σ v.1) = i := funext fun v => (Finset.mem_filter.mp hσ).2 v
    dsimp only
    rw [hi]
  · intro j
    have hmB_eq : μ.margB {j} = (∑ σ ∈ pinConfigs B j, M.weight σ) / M.partFn := by
      rw [hmargB_eq j]; unfold FiniteIsingModel.prob; rw [← Finset.sum_div]
    have hcond_prob : M.condExpect B j (fun σ => fA (fun v => σ v.1)) =
        (∑ σ ∈ pinConfigs B j, M.prob σ * fA (fun v => σ v.1)) / μ.margB {j} := by
      unfold FiniteIsingModel.condExpect FiniteIsingModel.prob
      rw [hmB_eq]
      have hnum : (∑ σ ∈ pinConfigs B j, M.weight σ / M.partFn * fA (fun v => σ v.1)) =
          (∑ σ ∈ pinConfigs B j, M.weight σ * fA (fun v => σ v.1)) / M.partFn := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => by ring
      rw [hnum, div_div_div_cancel_right₀ hMpos.ne']
    rw [hcond_prob, ← Finset.sum_fiberwise_of_maps_to (s := pinConfigs B j) (t := Finset.univ)
      (g := fun σ : SpinConfig V => fun v : A => σ v.1) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hμ i j, div_mul_eq_mul_div]
    congr 1
    have hsum_i : (∑ σ ∈ (pinConfigs B j).filter (fun σ => (fun v : A => σ v.1) = i),
        M.prob σ * fA (fun v => σ v.1)) =
        (∑ σ ∈ (pinConfigs B j).filter (fun σ => (fun v : A => σ v.1) = i), M.prob σ) * fA i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [(Finset.mem_filter.mp hσ).2]
    rw [hsum_i]
    congr 1
    unfold FiniteIsingModel.jointMarginalProb
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, and_comm]

/-! ### Part 3: Concrete Three-Concentric-Cube Definitions on `RefCube r_B` (Pure `ℕ`) -/

private def refCenterDist {r : ℕ} (u : RefCube r) : ℕ :=
  max (natDist u.1.1 r) (max (natDist u.2.1.1 r) (natDist u.2.2.1 r))

private def refA (r_A r_B : ℕ) : Finset (RefCube r_B) :=
  Finset.univ.filter (fun u => refCenterDist u ≤ r_A)

private def refIntL (r_L r_B : ℕ) : Finset (RefCube r_B) :=
  Finset.univ.filter (fun u => refCenterDist u < r_L)

private def refL (r_L r_B : ℕ) : Finset (RefCube r_B) :=
  Finset.univ.filter (fun u => refCenterDist u = r_L)

private def refIntB (r_B : ℕ) : Finset (RefCube r_B) :=
  Finset.univ.filter (fun u => refCenterDist u < r_B)

private def refB (r_B : ℕ) : Finset (RefCube r_B) :=
  Finset.univ.filter (fun u => refCenterDist u = r_B)

private def refApat (r_A r_B R : ℕ)
    (a : Fin (((2 * r_A) / R + 1) * ((2 * r_A) / R + 1) * ((2 * r_A) / R + 1))) :
    Finset (RefCube r_B) :=
  let sA := (2 * r_A) / R + 1
  let p12 := (finProdFinEquiv (m := sA * sA) (n := sA)).symm a
  let p1 := (finProdFinEquiv (m := sA) (n := sA)).symm p12.1
  Finset.univ.filter (fun u =>
    refCenterDist u ≤ r_A ∧
    (u.1.1 - (r_B - r_A)) / R = p1.1.1 ∧
    (u.2.1.1 - (r_B - r_A)) / R = p1.2.1 ∧
    (u.2.2.1 - (r_B - r_A)) / R = p12.2.1)

private def refAcornerNat (r_A r_B R : ℕ)
    (a : Fin (((2 * r_A) / R + 1) * ((2 * r_A) / R + 1) * ((2 * r_A) / R + 1))) : ℕ × ℕ × ℕ :=
  let sA := (2 * r_A) / R + 1
  let p12 := (finProdFinEquiv (m := sA * sA) (n := sA)).symm a
  let p1 := (finProdFinEquiv (m := sA) (n := sA)).symm p12.1
  (r_B - r_A + p1.1.1 * R, r_B - r_A + p1.2.1 * R, r_B - r_A + p12.2.1 * R)

private def refFacePred (r_L r_B : ℕ) (f : Fin 6) (u : RefCube r_B) : Prop :=
  if f.1 = 0 then u.1.1 = r_B - r_L ∧ natDist u.2.1.1 r_B ≤ r_L ∧ natDist u.2.2.1 r_B ≤ r_L
  else if f.1 = 1 then u.1.1 = r_B + r_L ∧ natDist u.2.1.1 r_B ≤ r_L ∧ natDist u.2.2.1 r_B ≤ r_L
  else if f.1 = 2 then natDist u.1.1 r_B < r_L ∧ u.2.1.1 = r_B - r_L ∧ natDist u.2.2.1 r_B ≤ r_L
  else if f.1 = 3 then natDist u.1.1 r_B < r_L ∧ u.2.1.1 = r_B + r_L ∧ natDist u.2.2.1 r_B ≤ r_L
  else if f.1 = 4 then natDist u.1.1 r_B < r_L ∧ natDist u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B - r_L
  else natDist u.1.1 r_B < r_L ∧ natDist u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B + r_L

private instance (r_L r_B : ℕ) (f : Fin 6) (u : RefCube r_B) :
    Decidable (refFacePred r_L r_B f u) := by
  unfold refFacePred
  infer_instance

private def refLpat (r_L r_B R : ℕ) (b : Fin (6 * (((2 * r_L) / R + 1) * ((2 * r_L) / R + 1)))) :
    Finset (RefCube r_B) :=
  let sL := (2 * r_L) / R + 1
  let fb := (finProdFinEquiv (m := 6) (n := sL * sL)).symm b
  let ij := (finProdFinEquiv (m := sL) (n := sL)).symm fb.2
  let t1 : RefCube r_B → ℕ := fun u =>
    if fb.1.1 < 2 then u.2.1.1 else u.1.1
  let t2 : RefCube r_B → ℕ := fun u =>
    if fb.1.1 < 4 then u.2.2.1 else u.2.1.1
  Finset.univ.filter (fun u =>
    refFacePred r_L r_B fb.1 u ∧
    (t1 u - (r_B - r_L)) / R = ij.1.1 ∧
    (t2 u - (r_B - r_L)) / R = ij.2.1)

private def refLcornerNat (r_L r_B R : ℕ)
    (b : Fin (6 * (((2 * r_L) / R + 1) * ((2 * r_L) / R + 1)))) : ℕ × ℕ × ℕ :=
  let sL := (2 * r_L) / R + 1
  let fb := (finProdFinEquiv (m := 6) (n := sL * sL)).symm b
  let ij := (finProdFinEquiv (m := sL) (n := sL)).symm fb.2
  let c1 : ℕ := r_B - r_L + ij.1.1 * R
  let c2 : ℕ := r_B - r_L + ij.2.1 * R
  if fb.1.1 = 0 then (r_B - r_L, c1, c2)
  else if fb.1.1 = 1 then (r_B + r_L, c1, c2)
  else if fb.1.1 = 2 then (c1, r_B - r_L, c2)
  else if fb.1.1 = 3 then (c1, r_B + r_L, c2)
  else if fb.1.1 = 4 then (c1, c2, r_B - r_L)
  else (c1, c2, r_B + r_L)

private def refBallIntNat {r_B : ℕ} (c : ℕ × ℕ × ℕ) (rad : ℕ) : Finset (RefCube r_B) :=
  Finset.univ.filter (fun u =>
    max (natDist u.1.1 c.1) (max (natDist u.2.1.1 c.2.1) (natDist u.2.2.1 c.2.2)) < rad)

private def refBallBdNat {r_B : ℕ} (c : ℕ × ℕ × ℕ) (rad : ℕ) : Finset (RefCube r_B) :=
  Finset.univ.filter (fun u =>
    max (natDist u.1.1 c.1) (max (natDist u.2.1.1 c.2.1) (natDist u.2.2.1 c.2.2)) = rad)

private lemma natDist_div_lt {R base m k : ℕ} (hR : 0 < R) (hmk : m / R = k) :
    natDist (base + m) (base + k * R) < R := by
  have hlo : k * R ≤ m := by rw [← hmk]; exact Nat.div_mul_le_self m R
  have hhi : m < k * R + R := by
    have := Nat.lt_div_mul_add (a := m) (b := R) hR
    rw [hmk] at this; linarith
  unfold natDist; split_ifs <;> omega

private lemma refFacePred_disj_and_iff {r_L r_B : ℕ} (hpos_rL : 0 < r_L) (hLB : r_L ≤ r_B) :
    (∀ (f₁ f₂ : Fin 6) (u : RefCube r_B),
      refFacePred r_L r_B f₁ u → refFacePred r_L r_B f₂ u → f₁ = f₂) ∧
    (∀ u : RefCube r_B, (∃ f : Fin 6, refFacePred r_L r_B f u) ↔ refCenterDist u = r_L) := by
  constructor
  · have hchar : ∀ (f : Fin 6) (u : RefCube r_B), refFacePred r_L r_B f u →
        f.1 = (if u.1.1 = r_B - r_L then 0
          else if u.1.1 = r_B + r_L then 1
          else if u.2.1.1 = r_B - r_L then 2
          else if u.2.1.1 = r_B + r_L then 3
          else if u.2.2.1 = r_B - r_L then 4
          else 5) := by
      intro f u hf
      rcases f with ⟨fn, hfn⟩
      interval_cases fn
      · dsimp only [refFacePred] at hf; norm_num at hf
        simp only [hf.1, ↓reduceIte]
      · dsimp only [refFacePred] at hf; norm_num at hf
        have hne : u.1.1 ≠ r_B - r_L := by omega
        simp only [hne, ↓reduceIte]; simp only [hf.1, ↓reduceIte]
      · dsimp only [refFacePred] at hf; norm_num at hf
        have hlt := (natDist_lt_iff u.1.1 r_B r_L hLB).mp hf.1
        have hne0 : u.1.1 ≠ r_B - r_L := by omega
        have hne1 : u.1.1 ≠ r_B + r_L := by omega
        simp only [hne0, hne1, ↓reduceIte]; simp only [hf.2.1, ↓reduceIte]
      · dsimp only [refFacePred] at hf; norm_num at hf
        have hlt := (natDist_lt_iff u.1.1 r_B r_L hLB).mp hf.1
        have hne0 : u.1.1 ≠ r_B - r_L := by omega
        have hne1 : u.1.1 ≠ r_B + r_L := by omega
        have hne2 : u.2.1.1 ≠ r_B - r_L := by omega
        simp only [hne0, hne1, hne2, ↓reduceIte]; simp only [hf.2.1, ↓reduceIte]
      · dsimp only [refFacePred] at hf; norm_num at hf
        have hlt1 := (natDist_lt_iff u.1.1 r_B r_L hLB).mp hf.1
        have hlt2 := (natDist_lt_iff u.2.1.1 r_B r_L hLB).mp hf.2.1
        have hne0 : u.1.1 ≠ r_B - r_L := by omega
        have hne1 : u.1.1 ≠ r_B + r_L := by omega
        have hne2 : u.2.1.1 ≠ r_B - r_L := by omega
        have hne3 : u.2.1.1 ≠ r_B + r_L := by omega
        simp only [hne0, hne1, hne2, hne3, ↓reduceIte]; simp only [hf.2.2, ↓reduceIte]
      · dsimp only [refFacePred] at hf; norm_num at hf
        have hlt1 := (natDist_lt_iff u.1.1 r_B r_L hLB).mp hf.1
        have hlt2 := (natDist_lt_iff u.2.1.1 r_B r_L hLB).mp hf.2.1
        have hne0 : u.1.1 ≠ r_B - r_L := by omega
        have hne1 : u.1.1 ≠ r_B + r_L := by omega
        have hne2 : u.2.1.1 ≠ r_B - r_L := by omega
        have hne3 : u.2.1.1 ≠ r_B + r_L := by omega
        have hne4 : u.2.2.1 ≠ r_B - r_L := by omega
        simp only [hne0, hne1, hne2, hne3, hne4, ↓reduceIte]
    intro f₁ f₂ u h1 h2
    exact Fin.ext ((hchar f₁ u h1).trans (hchar f₂ u h2).symm)
  · intro u
    constructor
    · rintro ⟨⟨fn, hfn⟩, hf⟩
      interval_cases fn
      · dsimp only [refFacePred] at hf; norm_num at hf
        have hd1 : natDist u.1.1 r_B = r_L := (natDist_eq_iff _ _ _ hLB).mpr (Or.inl hf.1)
        unfold refCenterDist; omega
      · dsimp only [refFacePred] at hf; norm_num at hf
        have hd1 : natDist u.1.1 r_B = r_L := (natDist_eq_iff _ _ _ hLB).mpr (Or.inr hf.1)
        unfold refCenterDist; omega
      · dsimp only [refFacePred] at hf; norm_num at hf
        have hd2 : natDist u.2.1.1 r_B = r_L := (natDist_eq_iff _ _ _ hLB).mpr (Or.inl hf.2.1)
        unfold refCenterDist; omega
      · dsimp only [refFacePred] at hf; norm_num at hf
        have hd2 : natDist u.2.1.1 r_B = r_L := (natDist_eq_iff _ _ _ hLB).mpr (Or.inr hf.2.1)
        unfold refCenterDist; omega
      · dsimp only [refFacePred] at hf; norm_num at hf
        have hd3 : natDist u.2.2.1 r_B = r_L := (natDist_eq_iff _ _ _ hLB).mpr (Or.inl hf.2.2)
        unfold refCenterDist; omega
      · dsimp only [refFacePred] at hf; norm_num at hf
        have hd3 : natDist u.2.2.1 r_B = r_L := (natDist_eq_iff _ _ _ hLB).mpr (Or.inr hf.2.2)
        unfold refCenterDist; omega
    · intro hdist
      unfold refCenterDist at hdist
      have hd1_le : natDist u.1.1 r_B ≤ r_L := by omega
      have hd2_le : natDist u.2.1.1 r_B ≤ r_L := by omega
      have hd3_le : natDist u.2.2.1 r_B ≤ r_L := by omega
      by_cases hx0 : u.1.1 = r_B - r_L
      · refine ⟨0, ?_⟩; dsimp only [refFacePred]; norm_num; exact ⟨hx0, hd2_le, hd3_le⟩
      by_cases hx1 : u.1.1 = r_B + r_L
      · refine ⟨1, ?_⟩; dsimp only [refFacePred]; norm_num; exact ⟨hx1, hd2_le, hd3_le⟩
      have hd1_lt : natDist u.1.1 r_B < r_L := by
        have hne : natDist u.1.1 r_B ≠ r_L := fun h => by
          rcases (natDist_eq_iff _ _ _ hLB).mp h with h | h <;> contradiction
        omega
      by_cases hy0 : u.2.1.1 = r_B - r_L
      · refine ⟨2, ?_⟩; dsimp only [refFacePred]; norm_num; exact ⟨hd1_lt, hy0, hd3_le⟩
      by_cases hy1 : u.2.1.1 = r_B + r_L
      · refine ⟨3, ?_⟩; dsimp only [refFacePred]; norm_num; exact ⟨hd1_lt, hy1, hd3_le⟩
      have hd2_lt : natDist u.2.1.1 r_B < r_L := by
        have hne : natDist u.2.1.1 r_B ≠ r_L := fun h => by
          rcases (natDist_eq_iff _ _ _ hLB).mp h with h | h <;> contradiction
        omega
      have hd3_eq : natDist u.2.2.1 r_B = r_L := by omega
      rcases (natDist_eq_iff _ _ _ hLB).mp hd3_eq with hz0 | hz1
      · refine ⟨4, ?_⟩; dsimp only [refFacePred]; norm_num; exact ⟨hd1_lt, hd2_lt, hz0⟩
      · refine ⟨5, ?_⟩; dsimp only [refFacePred]; norm_num; exact ⟨hd1_lt, hd2_lt, hz1⟩

private lemma ref_concentric_geometry_nat (w R : ℕ) (hw : 100 ≤ w) (hR : 3 ≤ R) :
    let r_A : ℕ := (7 * w * R) / 20
    let r_L : ℕ := (8 * w * R) / 20
    let r_B : ℕ := (9 * w * R) / 20
    let rad_L : ℕ := (w * R + 39) / 40
    let rad_s : ℕ := 4 * R
    let s_A : ℕ := (2 * r_A) / R + 1
    let s_L : ℕ := (2 * r_L) / R + 1
    let p : ℕ := s_A * s_A * s_A
    let q : ℕ := 6 * (s_L * s_L)
    -- Arithmetic clearances
    (r_A < r_L ∧ r_L < r_B ∧ 2 * r_B + 1 < w * R ∧
     R < rad_L ∧ R < rad_s ∧
     r_A + rad_s < r_L ∧ r_A + rad_L < r_L ∧ r_L + rad_L < r_B ∧
     2 * w * R ≤ 3 * (2 * r_A) ∧ w * R ≤ 40 * rad_L ∧
     1 ≤ p ∧ p ≤ w * w * w ∧ 1 ≤ q ∧ q ≤ 6 * (w * w)) ∧
    -- Concentric cube inclusions and disjointness
    (refA r_A r_B ⊆ refIntL r_L r_B ∧
     Disjoint (refIntL r_L r_B) (refL r_L r_B) ∧
     refIntL r_L r_B ∪ refL r_L r_B ⊆ refIntB r_B ∧
     Disjoint (refIntB r_B) (refB r_B) ∧
     refIntB r_B ∪ refB r_B = Finset.univ) ∧
    -- `A_pat` partition of `refA`
    ((∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → Disjoint (refApat r_A r_B R a₁) (refApat r_A r_B R a₂)) ∧
     Finset.univ.biUnion (refApat r_A r_B R) = refA r_A r_B) ∧
    -- `L_pat` partition of `refL`
    ((∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (refLpat r_L r_B R b₁) (refLpat r_L r_B R b₂)) ∧
     Finset.univ.biUnion (refLpat r_L r_B R) = refL r_L r_B) ∧
    -- Small cubes `(refBallIntNat (c_a) rad_s, refBallBdNat (c_a) rad_s)`
    (∀ a : Fin p,
      let c_a := refAcornerNat r_A r_B R a
      refApat r_A r_B R a ⊆ refBallIntNat (r_B := r_B) c_a rad_s ∧
      Disjoint (refBallIntNat (r_B := r_B) c_a rad_s) (refBallBdNat (r_B := r_B) c_a rad_s) ∧
      refBallIntNat (r_B := r_B) c_a rad_s ∪ refBallBdNat (r_B := r_B) c_a rad_s ⊆ refIntL r_L r_B) ∧
    -- Large cubes `(refBallIntNat (c_b) rad_L, refBallBdNat (c_b) rad_L)`
    (∀ b : Fin q,
      let c_b := refLcornerNat r_L r_B R b
      refLpat r_L r_B R b ⊆ refBallIntNat (r_B := r_B) c_b rad_L ∧
      Disjoint (refBallIntNat (r_B := r_B) c_b rad_L) (refBallBdNat (r_B := r_B) c_b rad_L) ∧
      Disjoint (refBallIntNat (r_B := r_B) c_b rad_L ∪ refBallBdNat (r_B := r_B) c_b rad_L) (refA r_A r_B) ∧
      refBallIntNat (r_B := r_B) c_b rad_L ∪ refBallBdNat (r_B := r_B) c_b rad_L ⊆ refIntB r_B) := by
  intro r_A r_L r_B rad_L rad_s s_A s_L p q
  set N : ℕ := w * R with hN
  have hN300 : 300 ≤ N := by rw [hN]; nlinarith
  have hrA_eq : r_A = (7 * N) / 20 := by dsimp only [r_A]; rw [mul_assoc, ← hN]
  have hrL_eq : r_L = (8 * N) / 20 := by dsimp only [r_L]; rw [mul_assoc, ← hN]
  have hrB_eq : r_B = (9 * N) / 20 := by dsimp only [r_B]; rw [mul_assoc, ← hN]
  have hradL_eq : rad_L = (N + 39) / 40 := rfl
  have hrA_lt_rL : r_A < r_L := by omega
  have hrL_lt_rB : r_L < r_B := by omega
  have h2rB_lt : 2 * r_B + 1 < w * R := by rw [← hN]; omega
  have hR_lt_radL : R < rad_L := by
    have : 40 * R + 40 ≤ N + 39 := by rw [hN]; nlinarith
    omega
  have hR_lt_rads : R < rad_s := by omega
  have hrA_rads : r_A + rad_s < r_L := by
    have h3 : 80 * R + 20 ≤ N := by rw [hN]; nlinarith
    omega
  have hrA_radL : r_A + rad_L < r_L := by omega
  have hrL_radL : r_L + rad_L < r_B := by omega
  have hspan : 2 * w * R ≤ 3 * (2 * r_A) := by
    have : 2 * w * R = 2 * N := by rw [hN]; ring
    omega
  have hceil : w * R ≤ 40 * rad_L := by rw [← hN]; omega
  have hsA_le_w : s_A ≤ w := by
    have h1 : 2 * r_A ≤ R * (w - 1) := by
      have ha : 20 * (2 * r_A) ≤ 14 * N := by omega
      have hb : 14 * N ≤ 20 * (R * (w - 1)) := by
        have h14 : 14 * w ≤ 20 * (w - 1) := by omega
        calc 14 * N = (14 * w) * R := by rw [hN]; ring
          _ ≤ (20 * (w - 1)) * R := Nat.mul_le_mul_right R h14
          _ = 20 * (R * (w - 1)) := by ring
      omega
    have h2 : (2 * r_A) / R ≤ w - 1 := Nat.div_le_of_le_mul h1
    omega
  have hsL_le_w : s_L ≤ w := by
    have h1 : 2 * r_L ≤ R * (w - 1) := by
      have ha : 20 * (2 * r_L) ≤ 16 * N := by omega
      have hb : 16 * N ≤ 20 * (R * (w - 1)) := by
        have h16 : 16 * w ≤ 20 * (w - 1) := by omega
        calc 16 * N = (16 * w) * R := by rw [hN]; ring
          _ ≤ (20 * (w - 1)) * R := Nat.mul_le_mul_right R h16
          _ = 20 * (R * (w - 1)) := by ring
      omega
    have h2 : (2 * r_L) / R ≤ w - 1 := Nat.div_le_of_le_mul h1
    omega
  have hp_ge1 : 1 ≤ p := by
    have hs1 : 1 ≤ s_A := Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.mul_pos (Nat.mul_pos hs1 hs1) hs1
  have hp_le : p ≤ w * w * w :=
    Nat.mul_le_mul (Nat.mul_le_mul hsA_le_w hsA_le_w) hsA_le_w
  have hq_ge1 : 1 ≤ q := by
    have hs1 : 1 ≤ s_L := Nat.succ_le_succ (Nat.zero_le _)
    have : 1 ≤ s_L * s_L := Nat.mul_pos hs1 hs1
    omega
  have hq_le : q ≤ 6 * (w * w) :=
    Nat.mul_le_mul_left 6 (Nat.mul_le_mul hsL_le_w hsL_le_w)
  refine ⟨⟨hrA_lt_rL, hrL_lt_rB, h2rB_lt, hR_lt_radL, hR_lt_rads, hrA_rads, hrA_radL, hrL_radL,
      hspan, hceil, hp_ge1, hp_le, hq_ge1, hq_le⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- Concentric cube inclusions and disjointness
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      simp only [refA, refIntL, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      omega
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [refIntL, refL, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      omega
    · intro u hu
      simp only [refIntL, refL, refIntB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hu ⊢
      omega
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [refIntB, refB, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      omega
    · ext u
      simp only [refIntB, refB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have hle : refCenterDist u ≤ r_B := by
        unfold refCenterDist natDist
        have h1 := u.1.2; have h2 := u.2.1.2; have h3 := u.2.2.2
        split_ifs <;> omega
      omega
  · -- `A_pat` partition of `refA`
    constructor
    · intro a₁ a₂ hne
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [refApat, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      apply hne
      apply (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm.injective
      apply Prod.ext
      · apply (finProdFinEquiv (m := s_A) (n := s_A)).symm.injective
        exact Prod.ext (Fin.ext (hu1.2.1.symm.trans hu2.2.1))
          (Fin.ext (hu1.2.2.1.symm.trans hu2.2.2.1))
      · exact Fin.ext (hu1.2.2.2.symm.trans hu2.2.2.2)
    · ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, refApat, refA, Finset.mem_filter]
      constructor
      · rintro ⟨_, hu, _⟩; exact hu
      · intro hu
        have hbounds : r_B - r_A ≤ u.1.1 ∧ u.1.1 ≤ r_B + r_A ∧
            r_B - r_A ≤ u.2.1.1 ∧ u.2.1.1 ≤ r_B + r_A ∧
            r_B - r_A ≤ u.2.2.1 ∧ u.2.2.1 ≤ r_B + r_A := by
          unfold refCenterDist natDist at hu
          have h1 := max_le_iff.mp hu
          have h2 := max_le_iff.mp h1.2
          split_ifs at h1 h2 <;> omega
        have hd1 : (u.1.1 - (r_B - r_A)) / R < s_A := by
          have : (u.1.1 - (r_B - r_A)) / R ≤ (2 * r_A) / R := Nat.div_le_div_right (by omega)
          omega
        have hd2 : (u.2.1.1 - (r_B - r_A)) / R < s_A := by
          have : (u.2.1.1 - (r_B - r_A)) / R ≤ (2 * r_A) / R := Nat.div_le_div_right (by omega)
          omega
        have hd3 : (u.2.2.1 - (r_B - r_A)) / R < s_A := by
          have : (u.2.2.1 - (r_B - r_A)) / R ≤ (2 * r_A) / R := Nat.div_le_div_right (by omega)
          omega
        let a : Fin p := finProdFinEquiv (m := s_A * s_A) (n := s_A)
          (finProdFinEquiv (m := s_A) (n := s_A) (⟨_, hd1⟩, ⟨_, hd2⟩), ⟨_, hd3⟩)
        refine ⟨a, hu, ?_, ?_, ?_⟩ <;> simp [a]
  · -- `L_pat` partition of `refL`
    obtain ⟨hface_disj, hface_iff⟩ := refFacePred_disj_and_iff (r_L := r_L) (r_B := r_B) (by omega) (by omega)
    constructor
    · intro b₁ b₂ hne
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [refLpat, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      have hf_eq := hface_disj _ _ u hu1.1 hu2.1
      apply hne
      apply (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm.injective
      refine Prod.ext hf_eq ?_
      apply (finProdFinEquiv (m := s_L) (n := s_L)).symm.injective
      have h1 : (if ((finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b₁).1.1 < 2 then u.2.1.1 else u.1.1) =
          (if ((finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b₂).1.1 < 2 then u.2.1.1 else u.1.1) := by
        rw [hf_eq]
      have h2 : (if ((finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b₁).1.1 < 4 then u.2.2.1 else u.2.1.1) =
          (if ((finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b₂).1.1 < 4 then u.2.2.1 else u.2.1.1) := by
        rw [hf_eq]
      rw [h1, h2] at hu1
      exact Prod.ext (Fin.ext (hu1.2.1.symm.trans hu2.2.1))
        (Fin.ext (hu1.2.2.symm.trans hu2.2.2))
    · ext u
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, refLpat, refL, Finset.mem_filter]
      constructor
      · rintro ⟨b, hb, _⟩
        exact (hface_iff u).mp ⟨_, hb⟩
      · intro hdist
        obtain ⟨f, hf⟩ := (hface_iff u).mpr hdist
        have hbounds : r_B - r_L ≤ u.1.1 ∧ u.1.1 ≤ r_B + r_L ∧
            r_B - r_L ≤ u.2.1.1 ∧ u.2.1.1 ≤ r_B + r_L ∧
            r_B - r_L ≤ u.2.2.1 ∧ u.2.2.1 ≤ r_B + r_L := by
          unfold refCenterDist natDist at hdist
          have h1 := max_le_iff.mp hdist.le
          have h2 := max_le_iff.mp h1.2
          split_ifs at h1 h2 <;> omega
        let t1u : ℕ := if f.1 < 2 then u.2.1.1 else u.1.1
        let t2u : ℕ := if f.1 < 4 then u.2.2.1 else u.2.1.1
        have hd1 : (t1u - (r_B - r_L)) / R < s_L := by
          have : t1u - (r_B - r_L) ≤ 2 * r_L := by dsimp [t1u]; split_ifs <;> omega
          have : (t1u - (r_B - r_L)) / R ≤ (2 * r_L) / R := Nat.div_le_div_right this
          omega
        have hd2 : (t2u - (r_B - r_L)) / R < s_L := by
          have : t2u - (r_B - r_L) ≤ 2 * r_L := by dsimp [t2u]; split_ifs <;> omega
          have : (t2u - (r_B - r_L)) / R ≤ (2 * r_L) / R := Nat.div_le_div_right this
          omega
        let b : Fin q := finProdFinEquiv (m := 6) (n := s_L * s_L)
          (f, finProdFinEquiv (m := s_L) (n := s_L) (⟨_, hd1⟩, ⟨_, hd2⟩))
        refine ⟨b, ?_, ?_, ?_⟩ <;> simp [b, t1u, t2u, hf]
  · -- Small cubes around `A_pat a`
    intro a c_a
    have hca_center : max (natDist c_a.1 r_B) (max (natDist c_a.2.1 r_B) (natDist c_a.2.2 r_B)) ≤ r_A := by
      let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
      let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
      have h1 : p1.1.1 * R ≤ 2 * r_A :=
        le_trans (Nat.mul_le_mul_right R (Nat.lt_succ_iff.mp p1.1.2)) (Nat.div_mul_le_self _ _)
      have h2 : p1.2.1 * R ≤ 2 * r_A :=
        le_trans (Nat.mul_le_mul_right R (Nat.lt_succ_iff.mp p1.2.2)) (Nat.div_mul_le_self _ _)
      have h3 : p12.2.1 * R ≤ 2 * r_A :=
        le_trans (Nat.mul_le_mul_right R (Nat.lt_succ_iff.mp p12.2.2)) (Nat.div_mul_le_self _ _)
      have hstep : ∀ k : ℕ, k ≤ 2 * r_A → natDist (r_B - r_A + k) r_B ≤ r_A := fun k hk => by
        unfold natDist; split_ifs <;> omega
      exact max_le (hstep _ h1) (max_le (hstep _ h2) (hstep _ h3))
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      simp only [refApat, refBallIntNat, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hlo_of : ∀ x : ℕ, natDist x r_B ≤ r_A → r_B - r_A ≤ x := fun x hx => by
        unfold natDist at hx; split_ifs at hx <;> omega
      have hu1 := max_le_iff.mp hu.1
      have hu2 := max_le_iff.mp hu1.2
      have hbounds1 : r_B - r_A ≤ u.1.1 := hlo_of _ hu1.1
      have hbounds2 : r_B - r_A ≤ u.2.1.1 := hlo_of _ hu2.1
      have hbounds3 : r_B - r_A ≤ u.2.2.1 := hlo_of _ hu2.2
      have hd1 := natDist_div_lt (base := r_B - r_A) (by omega : 0 < R) hu.2.1
      have hd2 := natDist_div_lt (base := r_B - r_A) (by omega : 0 < R) hu.2.2.1
      have hd3 := natDist_div_lt (base := r_B - r_A) (by omega : 0 < R) hu.2.2.2
      rw [Nat.add_sub_of_le hbounds1] at hd1
      rw [Nat.add_sub_of_le hbounds2] at hd2
      rw [Nat.add_sub_of_le hbounds3] at hd3
      exact max_lt (lt_trans hd1 hR_lt_rads) (max_lt (lt_trans hd2 hR_lt_rads) (lt_trans hd3 hR_lt_rads))
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [refBallIntNat, refBallBdNat, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      omega
    · intro u hu
      simp only [refBallIntNat, refBallBdNat, refIntL, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hu ⊢
      have hle : max (natDist u.1.1 c_a.1) (max (natDist u.2.1.1 c_a.2.1) (natDist u.2.2.1 c_a.2.2)) ≤ rad_s := by
        omega
      have h1 := max_le_iff.mp hle
      have h2 := max_le_iff.mp h1.2
      have hc1 := max_le_iff.mp hca_center
      have hc2 := max_le_iff.mp hc1.2
      have ht1 := natDist_triangle u.1.1 c_a.1 r_B
      have ht2 := natDist_triangle u.2.1.1 c_a.2.1 r_B
      have ht3 := natDist_triangle u.2.2.1 c_a.2.2 r_B
      unfold refCenterDist
      exact max_lt (by omega) (max_lt (by omega) (by omega))
  · -- Large cubes around `L_pat b`
    intro b c_b
    let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
    let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
    have hcb_bounds : max (natDist c_b.1 r_B) (max (natDist c_b.2.1 r_B) (natDist c_b.2.2 r_B)) = r_L := by
      have h1 : ij.1.1 * R ≤ 2 * r_L :=
        le_trans (Nat.mul_le_mul_right R (Nat.lt_succ_iff.mp ij.1.2)) (Nat.div_mul_le_self _ _)
      have h2 : ij.2.1 * R ≤ 2 * r_L :=
        le_trans (Nat.mul_le_mul_right R (Nat.lt_succ_iff.mp ij.2.2)) (Nat.div_mul_le_self _ _)
      have hstep : ∀ k : ℕ, k ≤ 2 * r_L → natDist (r_B - r_L + k) r_B ≤ r_L := fun k hk => by
        unfold natDist; split_ifs <;> omega
      have hm : natDist (r_B - r_L) r_B = r_L := by unfold natDist; split_ifs <;> omega
      have hp : natDist (r_B + r_L) r_B = r_L := by unfold natDist; split_ifs <;> omega
      have hc1_le := hstep _ h1
      have hc2_le := hstep _ h2
      dsimp only [c_b, refLcornerNat]
      have hfb_lt : fb.1.1 < 6 := fb.1.2
      interval_cases hfb_eq : fb.1.1
      · change max (natDist (r_B - r_L) r_B) (max (natDist (r_B - r_L + ij.1.1 * R) r_B) (natDist (r_B - r_L + ij.2.1 * R) r_B)) = r_L
        omega
      · change max (natDist (r_B + r_L) r_B) (max (natDist (r_B - r_L + ij.1.1 * R) r_B) (natDist (r_B - r_L + ij.2.1 * R) r_B)) = r_L
        omega
      · change max (natDist (r_B - r_L + ij.1.1 * R) r_B) (max (natDist (r_B - r_L) r_B) (natDist (r_B - r_L + ij.2.1 * R) r_B)) = r_L
        omega
      · change max (natDist (r_B - r_L + ij.1.1 * R) r_B) (max (natDist (r_B + r_L) r_B) (natDist (r_B - r_L + ij.2.1 * R) r_B)) = r_L
        omega
      · change max (natDist (r_B - r_L + ij.1.1 * R) r_B) (max (natDist (r_B - r_L + ij.2.1 * R) r_B) (natDist (r_B - r_L) r_B)) = r_L
        omega
      · change max (natDist (r_B - r_L + ij.1.1 * R) r_B) (max (natDist (r_B - r_L + ij.2.1 * R) r_B) (natDist (r_B + r_L) r_B)) = r_L
        omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu
      simp only [refLpat, refBallIntNat, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hdiv_lt : ∀ m k : ℕ, m / R = k → natDist (r_B - r_L + m) (r_B - r_L + k * R) < R :=
        fun _ _ hmk => natDist_div_lt (by omega : 0 < R) hmk
      have hlo_le : ∀ x : ℕ, natDist x r_B ≤ r_L → r_B - r_L ≤ x := fun x hx => by
        unfold natDist at hx; split_ifs at hx <;> omega
      rcases hu with ⟨hface, ht1, ht2⟩
      dsimp only [c_b, refLcornerNat]
      have hfb_lt : fb.1.1 < 6 := fb.1.2
      interval_cases hf : fb.1.1
      all_goals
        dsimp only [fb] at hf
        dsimp only [refFacePred] at hface ht1 ht2 ⊢
        simp only [hf, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte] at hface ht1 ht2 ⊢
      · have hb2 := hlo_le _ hface.2.1; have hb3 := hlo_le _ hface.2.2
        have hd2 := hdiv_lt (u.2.1.1 - (r_B - r_L)) _ ht1
        have hd3 := hdiv_lt (u.2.2.1 - (r_B - r_L)) _ ht2
        rw [Nat.add_sub_of_le hb2] at hd2; rw [Nat.add_sub_of_le hb3] at hd3
        rw [hface.1, natDist_self]
        exact max_lt (by omega) (max_lt (lt_trans hd2 hR_lt_radL) (lt_trans hd3 hR_lt_radL))
      · have hb2 := hlo_le _ hface.2.1; have hb3 := hlo_le _ hface.2.2
        have hd2 := hdiv_lt (u.2.1.1 - (r_B - r_L)) _ ht1
        have hd3 := hdiv_lt (u.2.2.1 - (r_B - r_L)) _ ht2
        rw [Nat.add_sub_of_le hb2] at hd2; rw [Nat.add_sub_of_le hb3] at hd3
        rw [hface.1, natDist_self]
        exact max_lt (by omega) (max_lt (lt_trans hd2 hR_lt_radL) (lt_trans hd3 hR_lt_radL))
      · have hb1 := hlo_le _ hface.1.le; have hb3 := hlo_le _ hface.2.2
        have hd1 := hdiv_lt (u.1.1 - (r_B - r_L)) _ ht1
        have hd3 := hdiv_lt (u.2.2.1 - (r_B - r_L)) _ ht2
        rw [Nat.add_sub_of_le hb1] at hd1; rw [Nat.add_sub_of_le hb3] at hd3
        rw [hface.2.1, natDist_self]
        exact max_lt (lt_trans hd1 hR_lt_radL) (max_lt (by omega) (lt_trans hd3 hR_lt_radL))
      · have hb1 := hlo_le _ hface.1.le; have hb3 := hlo_le _ hface.2.2
        have hd1 := hdiv_lt (u.1.1 - (r_B - r_L)) _ ht1
        have hd3 := hdiv_lt (u.2.2.1 - (r_B - r_L)) _ ht2
        rw [Nat.add_sub_of_le hb1] at hd1; rw [Nat.add_sub_of_le hb3] at hd3
        rw [hface.2.1, natDist_self]
        exact max_lt (lt_trans hd1 hR_lt_radL) (max_lt (by omega) (lt_trans hd3 hR_lt_radL))
      · have hb1 := hlo_le _ hface.1.le; have hb2 := hlo_le _ hface.2.1.le
        have hd1 := hdiv_lt (u.1.1 - (r_B - r_L)) _ ht1
        have hd2 := hdiv_lt (u.2.1.1 - (r_B - r_L)) _ ht2
        rw [Nat.add_sub_of_le hb1] at hd1; rw [Nat.add_sub_of_le hb2] at hd2
        rw [hface.2.2, natDist_self]
        exact max_lt (lt_trans hd1 hR_lt_radL) (max_lt (lt_trans hd2 hR_lt_radL) (by omega))
      · have hb1 := hlo_le _ hface.1.le; have hb2 := hlo_le _ hface.2.1.le
        have hd1 := hdiv_lt (u.1.1 - (r_B - r_L)) _ ht1
        have hd2 := hdiv_lt (u.2.1.1 - (r_B - r_L)) _ ht2
        rw [Nat.add_sub_of_le hb1] at hd1; rw [Nat.add_sub_of_le hb2] at hd2
        rw [hface.2.2, natDist_self]
        exact max_lt (lt_trans hd1 hR_lt_radL) (max_lt (lt_trans hd2 hR_lt_radL) (by omega))
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [refBallIntNat, refBallBdNat, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      omega
    · rw [Finset.disjoint_left]
      intro u hu huA
      simp only [refBallIntNat, refBallBdNat, refA, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hu huA
      have hle : max (natDist u.1.1 c_b.1) (max (natDist u.2.1.1 c_b.2.1) (natDist u.2.2.1 c_b.2.2)) ≤ rad_L := by
        omega
      have h1 := max_le_iff.mp hle
      have h2 := max_le_iff.mp h1.2
      have ha1 := max_le_iff.mp huA
      have ha2 := max_le_iff.mp ha1.2
      have ht1 := natDist_triangle c_b.1 u.1.1 r_B
      have ht2 := natDist_triangle c_b.2.1 u.2.1.1 r_B
      have ht3 := natDist_triangle c_b.2.2 u.2.2.1 r_B
      rw [natDist_comm c_b.1 u.1.1] at ht1
      rw [natDist_comm c_b.2.1 u.2.1.1] at ht2
      rw [natDist_comm c_b.2.2 u.2.2.1] at ht3
      have hcb_le : max (natDist c_b.1 r_B) (max (natDist c_b.2.1 r_B) (natDist c_b.2.2 r_B)) ≤ r_A + rad_L :=
        max_le (by omega) (max_le (by omega) (by omega))
      omega
    · intro u hu
      simp only [refBallIntNat, refBallBdNat, refIntB, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at hu ⊢
      have hle : max (natDist u.1.1 c_b.1) (max (natDist u.2.1.1 c_b.2.1) (natDist u.2.2.1 c_b.2.2)) ≤ rad_L := by
        omega
      have h1 := max_le_iff.mp hle
      have h2 := max_le_iff.mp h1.2
      have hc1 := max_le_iff.mp hcb_bounds.le
      have hc2 := max_le_iff.mp hc1.2
      have ht1 := natDist_triangle u.1.1 c_b.1 r_B
      have ht2 := natDist_triangle u.2.1.1 c_b.2.1 r_B
      have ht3 := natDist_triangle u.2.2.1 c_b.2.2 r_B
      unfold refCenterDist
      exact max_lt (by omega) (max_lt (by omega) (by omega))

private lemma torusBox_transfer_separation
    (W1 W2 W3 R r_B : ℕ) (hW1 : 1 ≤ W1) (hW2 : 1 ≤ W2) (hW3 : 1 ≤ W3) (hR : 3 ≤ R)
    [NeZero (W1 * R)] [NeZero (W2 * R)] [NeZero (W3 * R)]
    (h1 : 2 * r_B + 1 < W1 * R) (h2 : 2 * r_B + 1 < W2 * R) (h3 : 2 * r_B + 1 < W3 * R)
    (β h : ℝ) (hβ : 0 ≤ β)
    (IntS BdS : Finset (RefCube r_B))
    (hInt_sub : IntS ⊆ refIntB r_B)
    (hstep : ∀ u ∈ IntS, ∀ v : RefCube r_B, refCubeInfDist u v ≤ 1 → v ∈ IntS ∪ BdS) :
    let M := torusBoxModel W1 W2 W3 R hW1 hW2 hW3 hR β h hβ
    let emb := embedRefCube W1 W2 W3 R r_B
    ∀ x ∈ IntS.image emb, ∀ y : TorusBox W1 W2 W3 R,
      y ∉ IntS.image emb ∪ BdS.image emb → M.J x y = 0 := by
  intro M emb x hx y hy
  rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
  have huB : refCenterDist u < r_B := (Finset.mem_filter.mp (hInt_sub hu)).2
  unfold refCenterDist at huB
  have hb1 := max_lt_iff.mp huB
  have hb2 := max_lt_iff.mp hb1.2
  have hu1l : 0 < u.1.1 := by unfold natDist at hb1; split_ifs at hb1 <;> omega
  have hu1u : u.1.1 < 2 * r_B := by unfold natDist at hb1; split_ifs at hb1 <;> omega
  have hu2l : 0 < u.2.1.1 := by unfold natDist at hb2; split_ifs at hb2 <;> omega
  have hu2u : u.2.1.1 < 2 * r_B := by unfold natDist at hb2; split_ifs at hb2 <;> omega
  have hu3l : 0 < u.2.2.1 := by unfold natDist at hb2; split_ifs at hb2 <;> omega
  have hu3u : u.2.2.1 < 2 * r_B := by unfold natDist at hb2; split_ifs at hb2 <;> omega
  by_contra hne
  obtain ⟨v, rfl, hdv⟩ :=
    (torusBox_embed_J_eq_and_interior_neighbors W1 W2 W3 R r_B hW1 hW2 hW3 hR h1 h2 h3 β h hβ).2
      u hu1l hu1u hu2l hu2u hu3l hu3u y hne
  have hv := hstep u hu v hdv
  apply hy
  rw [← Finset.image_union]
  exact Finset.mem_image_of_mem emb hv

private lemma refBallNat_one_step {r_B : ℕ} (c : ℕ × ℕ × ℕ) (rad : ℕ) :
    ∀ u ∈ refBallIntNat (r_B := r_B) c rad, ∀ v : RefCube r_B, refCubeInfDist u v ≤ 1 →
      v ∈ refBallIntNat (r_B := r_B) c rad ∪ refBallBdNat (r_B := r_B) c rad := by
  intro u hu v hdv
  simp only [refBallIntNat, refBallBdNat, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and] at hu ⊢
  have h1 := max_lt_iff.mp hu
  have h2 := max_lt_iff.mp h1.2
  have d1 := max_le_iff.mp hdv
  have d2 := max_le_iff.mp d1.2
  have t1 := natDist_step v.1.1 u.1.1 c.1 (by rw [natDist_comm]; exact d1.1)
  have t2 := natDist_step v.2.1.1 u.2.1.1 c.2.1 (by rw [natDist_comm]; exact d2.1)
  have t3 := natDist_step v.2.2.1 u.2.2.1 c.2.2 (by rw [natDist_comm]; exact d2.2)
  have hle : max (natDist v.1.1 c.1) (max (natDist v.2.1.1 c.2.1) (natDist v.2.2.1 c.2.2)) ≤ rad :=
    max_le (by omega) (max_le (by omega) (by omega))
  omega

private lemma refIntCube_one_step {r_B : ℕ} (r : ℕ) :
    ∀ u ∈ Finset.univ.filter (fun u : RefCube r_B => refCenterDist u < r),
      ∀ v : RefCube r_B, refCubeInfDist u v ≤ 1 →
        v ∈ Finset.univ.filter (fun u : RefCube r_B => refCenterDist u < r) ∪
            Finset.univ.filter (fun u : RefCube r_B => refCenterDist u = r) := by
  intro u hu v hdv
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  have h1 := max_lt_iff.mp hu
  have h2 := max_lt_iff.mp h1.2
  have d1 := max_le_iff.mp hdv
  have d2 := max_le_iff.mp d1.2
  have t1 := natDist_step v.1.1 u.1.1 r_B (by rw [natDist_comm]; exact d1.1)
  have t2 := natDist_step v.2.1.1 u.2.1.1 r_B (by rw [natDist_comm]; exact d2.1)
  have t3 := natDist_step v.2.2.1 u.2.2.1 r_B (by rw [natDist_comm]; exact d2.2)
  have hle : refCenterDist v ≤ r := max_le (by omega) (max_le (by omega) (by omega))
  omega

private lemma torusBox_pinnedPrefix_small_cube_condExpect_eq
    (w W1 W2 W3 R : ℕ) (hw : 100 ≤ w) (hW1 : w ≤ W1) (hW2 : w ≤ W2) (hW3 : w ≤ W3) (hR : 3 ≤ R)
    (β h : ℝ) (hβ : 0 ≤ β) :
    let hw1 : 1 ≤ w := by omega
    let hW1' : 1 ≤ W1 := by omega
    let hW2' : 1 ≤ W2 := by omega
    let hW3' : 1 ≤ W3 := by omega
    letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
    letI : NeZero (W1 * R) := neZero_mul_of_ge hW1' hR
    letI : NeZero (W2 * R) := neZero_mul_of_ge hW2' hR
    letI : NeZero (W3 * R) := neZero_mul_of_ge hW3' hR
    let M0 := torusBoxModel w w w R hw1 hw1 hw1 hR β h hβ
    let M := torusBoxModel W1 W2 W3 R hW1' hW2' hW3' hR β h hβ
    let r_A : ℕ := (7 * w * R) / 20
    let r_B : ℕ := (9 * w * R) / 20
    let rad_s : ℕ := 4 * R
    let s_A : ℕ := (2 * r_A) / R + 1
    let p : ℕ := s_A * s_A * s_A
    let emb0 := embedRefCube w w w R r_B
    let emb := embedRefCube W1 W2 W3 R r_B
    let A0 := (refA r_A r_B).image emb0
    let A := (refA r_A r_B).image emb
    let A_pat0 : Fin p → Finset (TorusBox w w w R) := fun a => (refApat r_A r_B R a).image emb0
    let A_pat : Fin p → Finset (TorusBox W1 W2 W3 R) := fun a => (refApat r_A r_B R a).image emb
    ∀ (hA0_u : Finset.univ.biUnion A_pat0 = A0) (hA_u : Finset.univ.biUnion A_pat = A)
      (i0 : SpinConfig A0) (i : SpinConfig A),
      (∀ u : refA r_A r_B,
        i0 ⟨emb0 u.1, Finset.mem_image_of_mem emb0 u.2⟩ =
        i ⟨emb u.1, Finset.mem_image_of_mem emb u.2⟩) →
      ∀ (a : Fin p),
        let c_a := refAcornerNat r_A r_B R a
        let S0 := (refBallBdNat (r_B := r_B) c_a rad_s).image emb0
        let S := (refBallBdNat (r_B := r_B) c_a rad_s).image emb
        let M0_a := pinnedPrefixModel M0 (prefixSubset A_pat0 a.1) (restrictToPrefix A_pat0 hA0_u i0 a.1)
        let M_a := pinnedPrefixModel M (prefixSubset A_pat a.1) (restrictToPrefix A_pat hA_u i a.1)
        let D0 := A_pat0 a
        let D := A_pat a
        let τD0 := restrictToPatch A_pat0 hA0_u i0 a
        let τD := restrictToPatch A_pat hA_u i a
        ∀ (b0 : SpinConfig S0) (b : SpinConfig S),
          (∀ v : refBallBdNat (r_B := r_B) c_a rad_s,
            b0 ⟨emb0 v.1, Finset.mem_image_of_mem emb0 v.2⟩ =
            b ⟨emb v.1, Finset.mem_image_of_mem emb v.2⟩) →
          M0_a.condExpect S0 b0 (fun σ => if ∀ v : D0, σ v.1 = τD0 v then (1 : ℝ) else 0) =
          M_a.condExpect S b (fun σ => if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) := by
  intro hw1 hW1' hW2' hW3' M0 M r_A r_B rad_s s_A p emb0 emb A0 A A_pat0 A_pat
    hA0_u hA_u i0 i hi_eq a c_a S0 S M0_a M_a D0 D τD0 τD b0 b hb_eq
  let _ : NeZero (w * R) := neZero_mul_of_ge hw1 hR
  let _ : NeZero (W1 * R) := neZero_mul_of_ge hW1' hR
  let _ : NeZero (W2 * R) := neZero_mul_of_ge hW2' hR
  let _ : NeZero (W3 * R) := neZero_mul_of_ge hW3' hR
  have hgeo := ref_concentric_geometry_nat w R hw hR
  have h2rB_w : 2 * r_B + 1 < w * R := hgeo.1.2.2.1
  have h2rB_1 : 2 * r_B + 1 < W1 * R := lt_of_lt_of_le h2rB_w (Nat.mul_le_mul_right R hW1)
  have h2rB_2 : 2 * r_B + 1 < W2 * R := lt_of_lt_of_le h2rB_w (Nat.mul_le_mul_right R hW2)
  have h2rB_3 : 2 * r_B + 1 < W3 * R := lt_of_lt_of_le h2rB_w (Nat.mul_le_mul_right R hW3)
  have hemb0 := embedRefCube_injective w w w R r_B (by omega) (by omega) (by omega)
  have hemb := embedRefCube_injective W1 W2 W3 R r_B (by omega) (by omega) (by omega)
  have hJ0 := (torusBox_embed_J_eq_and_interior_neighbors w w w R r_B hw1 hw1 hw1 hR
    h2rB_w h2rB_w h2rB_w β h hβ).1
  have hJ := (torusBox_embed_J_eq_and_interior_neighbors W1 W2 W3 R r_B hW1' hW2' hW3' hR
    h2rB_1 h2rB_2 h2rB_3 β h hβ).1
  have hJ_eq_raw : ∀ u v : RefCube r_B, M0.J (emb0 u) (emb0 v) = M.J (emb u) (emb v) := by
    intro u v; rw [hJ0 u v, hJ u v]
  let IntA := refBallIntNat (r_B := r_B) c_a rad_s
  let BdA := refBallBdNat (r_B := r_B) c_a rad_s
  have hIS : Disjoint IntA BdA := (hgeo.2.2.2.2.1 a).2.1
  have hInt_sub : IntA ⊆ refIntB r_B :=
    Finset.Subset.trans
      (Finset.Subset.trans Finset.subset_union_left (hgeo.2.2.2.2.1 a).2.2)
      (Finset.Subset.trans Finset.subset_union_left hgeo.2.1.2.2.1)
  have hsep0 : ∀ u ∈ IntA, ∀ y : TorusBox w w w R,
      y ∉ (IntA ∪ BdA).image emb0 → M0_a.J (emb0 u) y = 0 := by
    intro u hu y hy
    have h0 := torusBox_transfer_separation w w w R r_B hw1 hw1 hw1 hR h2rB_w h2rB_w h2rB_w β h hβ
      IntA BdA hInt_sub (refBallNat_one_step c_a rad_s) (emb0 u) (Finset.mem_image_of_mem emb0 hu) y
      (by rwa [← Finset.image_union])
    dsimp only [M0_a, pinnedPrefixModel]; split_ifs; rfl; exact h0
  have hsep : ∀ u ∈ IntA, ∀ y : TorusBox W1 W2 W3 R,
      y ∉ (IntA ∪ BdA).image emb → M_a.J (emb u) y = 0 := by
    intro u hu y hy
    have h0 := torusBox_transfer_separation W1 W2 W3 R r_B hW1' hW2' hW3' hR h2rB_1 h2rB_2 h2rB_3 β h hβ
      IntA BdA hInt_sub (refBallNat_one_step c_a rad_s) (emb u) (Finset.mem_image_of_mem emb hu) y
      (by rwa [← Finset.image_union])
    dsimp only [M_a, pinnedPrefixModel]; split_ifs; rfl; exact h0
  let refC : Finset (RefCube r_B) :=
    (Finset.univ.filter (fun k : Fin p => k.1 < a.1)).biUnion (refApat r_A r_B R)
  have hC0_eq : prefixSubset A_pat0 a.1 = refC.image emb0 := by
    dsimp only [prefixSubset, refC, A_pat0]; exact biUnion_image_eq _ _ emb0
  have hC_eq : prefixSubset A_pat a.1 = refC.image emb := by
    dsimp only [prefixSubset, refC, A_pat]; exact biUnion_image_eq _ _ emb
  have hmemC_iff : ∀ u : RefCube r_B,
      emb0 u ∈ prefixSubset A_pat0 a.1 ↔ emb u ∈ prefixSubset A_pat a.1 := by
    intro u
    rw [hC0_eq, hC_eq, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, heq⟩; exact ⟨v, hv, by rw [hemb0 heq]⟩
    · rintro ⟨v, hv, heq⟩; exact ⟨v, hv, by rw [hemb heq]⟩
  have hrefC_sub_A : refC ⊆ refA r_A r_B := by
    intro u hu
    rw [← hgeo.2.2.1.2]
    simp only [refC, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨k, _, huk⟩ := hu
    exact ⟨k, huk⟩
  have hJ_ma : ∀ u ∈ IntA, ∀ v ∈ IntA ∪ BdA, M0_a.J (emb0 u) (emb0 v) = M_a.J (emb u) (emb v) := by
    intro u _ v _
    dsimp only [M0_a, M_a, pinnedPrefixModel]
    have hiff : (emb0 u ∈ prefixSubset A_pat0 a.1 ∨ emb0 v ∈ prefixSubset A_pat0 a.1) ↔
        (emb u ∈ prefixSubset A_pat a.1 ∨ emb v ∈ prefixSubset A_pat a.1) :=
      or_congr (hmemC_iff u) (hmemC_iff v)
    by_cases h1 : emb0 u ∈ prefixSubset A_pat0 a.1 ∨ emb0 v ∈ prefixSubset A_pat0 a.1
    · simp only [h1, hiff.mp h1, ↓reduceIte]
    · simp only [h1, mt hiff.mpr h1, ↓reduceIte, hJ_eq_raw u v]
  have hh_ma : ∀ u ∈ IntA, M0_a.h (emb0 u) = M_a.h (emb u) := by
    intro u _
    dsimp only [M0_a, M_a, pinnedPrefixModel]
    by_cases huC : emb0 u ∈ prefixSubset A_pat0 a.1
    · simp only [huC, (hmemC_iff u).mp huC, ↓reduceIte]
    · simp only [huC, mt (hmemC_iff u).mpr huC, ↓reduceIte]
      have hh0 : M0.h (emb0 u) = h := rfl
      have hh1 : M.h (emb u) = h := rfl
      rw [hh0, hh1]
      congr 1
      have hsum0 : (∑ z ∈ (prefixSubset A_pat0 a.1).attach,
            M0.J (emb0 u) z.1 * spinVal (restrictToPrefix A_pat0 hA0_u i0 a.1 z)) =
          ∑ w : refC, M0.J (emb0 u) (emb0 w.1) *
            spinVal (i0 ⟨emb0 w.1, Finset.mem_image_of_mem emb0 (hrefC_sub_A w.2)⟩) := by
        have hmem0 : ∀ z : {z // z ∈ prefixSubset A_pat0 a.1}, z.1 ∈ refC.image emb0 := fun z => by
          rw [← hC0_eq]; exact z.2
        have hinv0 : ∀ w : refC, emb0 w.1 ∈ prefixSubset A_pat0 a.1 := fun w => by
          rw [hC0_eq]; exact Finset.mem_image_of_mem emb0 w.2
        let eq0 : {z // z ∈ prefixSubset A_pat0 a.1} ≃ {w // w ∈ refC} :=
          { toFun := fun z => ⟨(Finset.mem_image.mp (hmem0 z)).choose,
              (Finset.mem_image.mp (hmem0 z)).choose_spec.1⟩
            invFun := fun w => ⟨emb0 w.1, hinv0 w⟩
            left_inv := fun z => Subtype.ext (Finset.mem_image.mp (hmem0 z)).choose_spec.2
            right_inv := fun w => Subtype.ext (hemb0 (Finset.mem_image.mp (hmem0 ⟨emb0 w.1, hinv0 w⟩)).choose_spec.2) }
        change (∑ z : {z // z ∈ prefixSubset A_pat0 a.1},
            M0.J (emb0 u) z.1 * spinVal (restrictToPrefix A_pat0 hA0_u i0 a.1 z)) = _
        refine Fintype.sum_equiv eq0 _ _ fun z => ?_
        have hzeq : emb0 (eq0 z).1 = z.1 := (Finset.mem_image.mp (hmem0 z)).choose_spec.2
        dsimp [restrictToPrefix]
        congr 1
        · rw [hzeq]
        · congr 2; exact Subtype.ext hzeq.symm
      have hsum1 : (∑ z ∈ (prefixSubset A_pat a.1).attach,
            M.J (emb u) z.1 * spinVal (restrictToPrefix A_pat hA_u i a.1 z)) =
          ∑ w : refC, M.J (emb u) (emb w.1) *
            spinVal (i ⟨emb w.1, Finset.mem_image_of_mem emb (hrefC_sub_A w.2)⟩) := by
        have hmem1 : ∀ z : {z // z ∈ prefixSubset A_pat a.1}, z.1 ∈ refC.image emb := fun z => by
          rw [← hC_eq]; exact z.2
        have hinv1 : ∀ w : refC, emb w.1 ∈ prefixSubset A_pat a.1 := fun w => by
          rw [hC_eq]; exact Finset.mem_image_of_mem emb w.2
        let eq1 : {z // z ∈ prefixSubset A_pat a.1} ≃ {w // w ∈ refC} :=
          { toFun := fun z => ⟨(Finset.mem_image.mp (hmem1 z)).choose,
              (Finset.mem_image.mp (hmem1 z)).choose_spec.1⟩
            invFun := fun w => ⟨emb w.1, hinv1 w⟩
            left_inv := fun z => Subtype.ext (Finset.mem_image.mp (hmem1 z)).choose_spec.2
            right_inv := fun w => Subtype.ext (hemb (Finset.mem_image.mp (hmem1 ⟨emb w.1, hinv1 w⟩)).choose_spec.2) }
        change (∑ z : {z // z ∈ prefixSubset A_pat a.1},
            M.J (emb u) z.1 * spinVal (restrictToPrefix A_pat hA_u i a.1 z)) = _
        refine Fintype.sum_equiv eq1 _ _ fun z => ?_
        have hzeq : emb (eq1 z).1 = z.1 := (Finset.mem_image.mp (hmem1 z)).choose_spec.2
        dsimp [restrictToPrefix]
        congr 1
        · rw [hzeq]
        · congr 2; exact Subtype.ext hzeq.symm
      rw [hsum0, hsum1]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hJ_eq_raw u w.1, hi_eq ⟨w.1, hrefC_sub_A w.2⟩]
  have hDa_sub : refApat r_A r_B R a ⊆ IntA := (hgeo.2.2.2.2.1 a).1
  have hDa_sub_A : refApat r_A r_B R a ⊆ refA r_A r_B := by
    intro u hu; rw [← hgeo.2.2.1.2]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hu⟩
  let g_A : SpinConfig IntA → ℝ := fun τI =>
    if ∀ u : refApat r_A r_B R a,
        τI ⟨u.1, hDa_sub u.2⟩ = i0 ⟨emb0 u.1, Finset.mem_image_of_mem emb0 (hDa_sub_A u.2)⟩
    then 1 else 0
  have hf0 : ∀ σ : SpinConfig (TorusBox w w w R),
      (if ∀ v : D0, σ v.1 = τD0 v then (1 : ℝ) else 0) = g_A (fun u => σ (emb0 u.1)) := by
    intro σ
    dsimp only [g_A]
    have hiff : (∀ v : D0, σ v.1 = τD0 v) ↔
        (∀ u : refApat r_A r_B R a,
          σ (emb0 u.1) = i0 ⟨emb0 u.1, Finset.mem_image_of_mem emb0 (hDa_sub_A u.2)⟩) := by
      constructor
      · intro h u; exact h ⟨emb0 u.1, Finset.mem_image_of_mem emb0 u.2⟩
      · intro h v
        rcases Finset.mem_image.mp v.2 with ⟨u, hu, hueq⟩
        have h1 := h ⟨u, hu⟩
        dsimp [τD0, restrictToPatch]
        have hveq : v.1 = emb0 u := hueq.symm
        convert h1 using 1
        · rw [hveq]
        · congr 1; exact Subtype.ext hveq
    by_cases h1 : ∀ v : D0, σ v.1 = τD0 v
    · simp only [h1, hiff.mp h1, implies_true, ↓reduceIte]
    · simp only [h1, mt hiff.mpr h1, ↓reduceIte]
  have hf : ∀ σ : SpinConfig (TorusBox W1 W2 W3 R),
      (if ∀ v : D, σ v.1 = τD v then (1 : ℝ) else 0) = g_A (fun u => σ (emb u.1)) := by
    intro σ
    dsimp only [g_A]
    have hiff : (∀ v : D, σ v.1 = τD v) ↔
        (∀ u : refApat r_A r_B R a,
          σ (emb u.1) = i0 ⟨emb0 u.1, Finset.mem_image_of_mem emb0 (hDa_sub_A u.2)⟩) := by
      constructor
      · intro h u
        have h1 := h ⟨emb u.1, Finset.mem_image_of_mem emb u.2⟩
        dsimp [τD, restrictToPatch] at h1
        exact h1.trans (hi_eq ⟨u.1, hDa_sub_A u.2⟩).symm
      · intro h v
        rcases Finset.mem_image.mp v.2 with ⟨u, hu, hueq⟩
        have h1 := (h ⟨u, hu⟩).trans (hi_eq ⟨u, hDa_sub_A hu⟩)
        dsimp [τD, restrictToPatch]
        have hveq : v.1 = emb u := hueq.symm
        convert h1 using 1
        · rw [hveq]
        · congr 1; exact Subtype.ext hveq
    by_cases h1 : ∀ v : D, σ v.1 = τD v
    · simp only [h1, hiff.mp h1, implies_true, ↓reduceIte]
    · simp only [h1, mt hiff.mpr h1, ↓reduceIte]
  exact finite_ising_embedded_condExpect_eq M0_a M_a IntA BdA hIS emb0 emb hemb0 hemb
    hsep0 hsep hJ_ma hh_ma b0 b hb_eq _ _ g_A hf0 hf

/-! ### Part 4: Public Theorem 1 (Standalone Concrete Concentric-Cube Geometry & Finite-Volume DLR Isomorphism) -/

/-- Section 4.2 (`STANDALONE`, zero external premises): Concrete three-concentric-cube
(`0.35 w / 0.40 w / 0.45 w`) geometry, unit-scale inner/middle cube partitions (`p ≤ w³`,
`q ≤ 6 w²`), ceiling-radius large cubes (`rad_L = (w * R + 39) / 40 ≥ (w / 40) * R`), small
`4 R`-cubes, exact finite-volume DLR conditional-law isomorphisms between
`torusBoxModel W₁ W₂ W₃ R` and `torusBoxModel w w w R`, and exact boundary-mixture expectation
decomposition over `B₀` for all `w ≥ 100`, `R ≥ 3`, `W₁, W₂, W₃ ≥ w`. -/
theorem sec4_concentric_cubes_torus_box_geometry_and_dlr_iso_proof
    (w W1 W2 W3 R : ℕ) (hw : 100 ≤ w) (hW1 : w ≤ W1) (hW2 : w ≤ W2) (hW3 : w ≤ W3) (hR : 3 ≤ R)
    (β h : ℝ) (hβ : 0 ≤ β) :
    let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
    let hW1' : 1 ≤ W1 := le_trans hw1 hW1
    let hW2' : 1 ≤ W2 := le_trans hw1 hW2
    let hW3' : 1 ≤ W3 := le_trans hw1 hW3
    letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
    letI : NeZero (W1 * R) := neZero_mul_of_ge hW1' hR
    letI : NeZero (W2 * R) := neZero_mul_of_ge hW2' hR
    letI : NeZero (W3 * R) := neZero_mul_of_ge hW3' hR
    let M0 := torusBoxModel w w w R hw1 hw1 hw1 hR β h hβ
    let M := torusBoxModel W1 W2 W3 R hW1' hW2' hW3' hR β h hβ
    let r_A : ℕ := (7 * w * R) / 20
    let r_L : ℕ := (8 * w * R) / 20
    let r_B : ℕ := (9 * w * R) / 20
    let rad_L : ℕ := (w * R + 39) / 40
    let rad_s : ℕ := 4 * R
    let s_A : ℕ := (2 * r_A) / R + 1
    let s_L : ℕ := (2 * r_L) / R + 1
    let p : ℕ := s_A * s_A * s_A
    let q : ℕ := 6 * (s_L * s_L)
    let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
      fun u =>
        (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
         ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
         ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
    let emb : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox W1 W2 W3 R :=
      fun u =>
        (((u.1.1 : ZMod (W1 * R)) - (r_B : ZMod (W1 * R))),
         ((u.2.1.1 : ZMod (W2 * R)) - (r_B : ZMod (W2 * R))),
         ((u.2.2.1 : ZMod (W3 * R)) - (r_B : ZMod (W3 * R))))
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
      max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
    let A : Finset (TorusBox W1 W2 W3 R) :=
      (Finset.univ.filter (fun u => centerDist u ≤ r_A)).image emb
    let Int_L_cube : Finset (TorusBox W1 W2 W3 R) :=
      (Finset.univ.filter (fun u => centerDist u < r_L)).image emb
    let L : Finset (TorusBox W1 W2 W3 R) :=
      (Finset.univ.filter (fun u => centerDist u = r_L)).image emb
    let Int_B_cube : Finset (TorusBox W1 W2 W3 R) :=
      (Finset.univ.filter (fun u => centerDist u < r_B)).image emb
    let B : Finset (TorusBox W1 W2 W3 R) :=
      (Finset.univ.filter (fun u => centerDist u = r_B)).image emb
    let A0 : Finset (TorusBox w w w R) :=
      (Finset.univ.filter (fun u => centerDist u ≤ r_A)).image emb0
    let B0 : Finset (TorusBox w w w R) :=
      (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
    let A_pat : Fin p → Finset (TorusBox W1 W2 W3 R) := fun a =>
      let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
      let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
      (Finset.univ.filter (fun u =>
        centerDist u ≤ r_A ∧
        (u.1.1 - (r_B - r_A)) / R = p1.1.1 ∧
        (u.2.1.1 - (r_B - r_A)) / R = p1.2.1 ∧
        (u.2.2.1 - (r_B - r_A)) / R = p12.2.1)).image emb
    let A_pat0 : Fin p → Finset (TorusBox w w w R) := fun a =>
      let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
      let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
      (Finset.univ.filter (fun u =>
        centerDist u ≤ r_A ∧
        (u.1.1 - (r_B - r_A)) / R = p1.1.1 ∧
        (u.2.1.1 - (r_B - r_A)) / R = p1.2.1 ∧
        (u.2.2.1 - (r_B - r_A)) / R = p12.2.1)).image emb0
    let L_pat : Fin q → Finset (TorusBox W1 W2 W3 R) := fun b =>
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
        (t2 u - (r_B - r_L)) / R = ij.2.1)).image emb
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
    let Int_L : Fin q → Finset (TorusBox W1 W2 W3 R) := fun b =>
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
        max (distNat u.1.1 cb.1) (max (distNat u.2.1.1 cb.2.1) (distNat u.2.2.1 cb.2.2)) < rad_L)).image emb
    let S_L : Fin q → Finset (TorusBox W1 W2 W3 R) := fun b =>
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
        max (distNat u.1.1 cb.1) (max (distNat u.2.1.1 cb.2.1) (distNat u.2.2.1 cb.2.2)) = rad_L)).image emb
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
    let Int_s : Fin p → Finset (TorusBox W1 W2 W3 R) := fun a =>
      let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
      let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
      let c1 : ℕ := r_B - r_A + p1.1.1 * R
      let c2 : ℕ := r_B - r_A + p1.2.1 * R
      let c3 : ℕ := r_B - r_A + p12.2.1 * R
      (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
        max (distNat u.1.1 c1) (max (distNat u.2.1.1 c2) (distNat u.2.2.1 c3)) < rad_s)).image emb
    let S_s : Fin p → Finset (TorusBox W1 W2 W3 R) := fun a =>
      let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
      let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
      let c1 : ℕ := r_B - r_A + p1.1.1 * R
      let c2 : ℕ := r_B - r_A + p1.2.1 * R
      let c3 : ℕ := r_B - r_A + p12.2.1 * R
      (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
        max (distNat u.1.1 c1) (max (distNat u.2.1.1 c2) (distNat u.2.2.1 c3)) = rad_s)).image emb
    let S_s0 : Fin p → Finset (TorusBox w w w R) := fun a =>
      let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
      let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
      let c1 : ℕ := r_B - r_A + p1.1.1 * R
      let c2 : ℕ := r_B - r_A + p1.2.1 * R
      let c3 : ℕ := r_B - r_A + p12.2.1 * R
      (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
        max (distNat u.1.1 c1) (max (distNat u.2.1.1 c2) (distNat u.2.2.1 c3)) = rad_s)).image emb0
    -- (1) Exact span, ceiling-radius, and patch-count bounds
    ((2 : ℝ) / 3 * (w : ℝ) * (R : ℝ) ≤ ((2 * r_A : ℕ) : ℝ) ∧
     ((w : ℝ) / 40) * (R : ℝ) ≤ (rad_L : ℝ) ∧
     1 ≤ p ∧ (p : ℝ) ≤ (w : ℝ) ^ 3 ∧ 1 ≤ q ∧ (q : ℝ) ≤ 6 * (w : ℝ) ^ 2) ∧
    -- (2) Concrete concentric cubes, partitions, embedded large/small cubes, DLR isomorphisms & boundary mixture
    (A ⊆ Int_L_cube ∧ Disjoint Int_L_cube L ∧ Int_L_cube ∪ L ⊆ Int_B_cube ∧
      Disjoint Int_B_cube B ∧ Disjoint A B ∧
      (∀ x ∈ Int_L_cube, ∀ y : TorusBox W1 W2 W3 R, y ∉ Int_L_cube ∪ L → M.J x y = 0) ∧
      (∀ x ∈ Int_B_cube, ∀ y : TorusBox W1 W2 W3 R, y ∉ Int_B_cube ∪ B → M.J x y = 0) ∧
      (∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) ∧
      (∃ hA_u : Finset.univ.biUnion A_pat = A,
        ∃ hA0_u : Finset.univ.biUnion A_pat0 = A0,
        (∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
        Finset.univ.biUnion L_pat = L ∧
        (∀ b : Fin q,
          L_pat b ⊆ Int_L b ∧ Disjoint (Int_L b) (S_L b) ∧
          Disjoint (Int_L b) A ∧ Disjoint (S_L b) A ∧
          Disjoint (Int_L b) B ∧ Disjoint (S_L b) B ∧
          (∀ x ∈ Int_L b, ∀ y : TorusBox W1 W2 W3 R, y ∉ Int_L b ∪ S_L b → M.J x y = 0)) ∧
        (∀ a : Fin p,
          A_pat a ⊆ Int_s a ∧ Disjoint (Int_s a) (S_s a) ∧
          Disjoint (Int_s a) L ∧ Disjoint (S_s a) L ∧
          Disjoint (Int_s a) B ∧ Disjoint (S_s a) B ∧
          (∀ (C : Finset (TorusBox W1 W2 W3 R)) (τ : SpinConfig C),
            ∀ x ∈ Int_s a, ∀ y : TorusBox W1 W2 W3 R, y ∉ Int_s a ∪ S_s a →
              (pinnedPrefixModel M C τ).J x y = 0)) ∧
        (∃ eB : SpinConfig B ≃ SpinConfig B0,
          ∀ (fA : SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) → ℝ),
            (∀ σ₁ σ₂,
              (∀ u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1),
                emb u ∈ A → σ₁ u = σ₂ u) → fA σ₁ = fA σ₂) →
            (∀ b : SpinConfig B,
              M.condExpect B b (fun σ => fA (fun u => σ (emb u))) =
              M0.condExpect B0 (eB b) (fun σ => fA (fun u => σ (emb0 u)))) ∧
            (∃ lam : SpinConfig B0 → ℝ, (∀ j, 0 ≤ lam j) ∧ (∑ j : SpinConfig B0, lam j) = 1 ∧
              M.expect (fun σ => fA (fun u => σ (emb u))) =
                ∑ j : SpinConfig B0, lam j * M0.condExpect B0 j (fun σ => fA (fun u => σ (emb0 u))))) ∧
        (∀ b : Fin q, ∃ eSL : SpinConfig (S_L b) ≃ SpinConfig (S_L0 b),
          ∀ (u : Bool) (b_cfg : SpinConfig (S_L b)),
            M.condExpect (S_L b) b_cfg
              (fun σ => if ∀ v : L_pat b, σ v.1 = u then (1 : ℝ) else 0) =
            M0.condExpect (S_L0 b) (eSL b_cfg)
              (fun σ => if ∀ v : L_pat0 b, σ v.1 = u then (1 : ℝ) else 0)) ∧
        (∃ eA : SpinConfig A ≃ SpinConfig A0,
          ∀ (i : SpinConfig A) (a : Fin p), ∃ eSs : SpinConfig (S_s a) ≃ SpinConfig (S_s0 a),
            ∀ b_cfg : SpinConfig (S_s a),
              (pinnedPrefixModel M (prefixSubset A_pat a.1) (restrictToPrefix A_pat hA_u i a.1)).condExpect
                (S_s a) b_cfg
                (fun σ => if ∀ v : A_pat a, σ v.1 = restrictToPatch A_pat hA_u i a v then (1 : ℝ) else 0) =
              (pinnedPrefixModel M0 (prefixSubset A_pat0 a.1) (restrictToPrefix A_pat0 hA0_u (eA i) a.1)).condExpect
                (S_s0 a) (eSs b_cfg)
                (fun σ => if ∀ v : A_pat0 a, σ v.1 = restrictToPatch A_pat0 hA0_u (eA i) a v then (1 : ℝ) else 0)))) := by
  intro hw1 hW1' hW2' hW3' M0 M r_A r_L r_B rad_L rad_s s_A s_L p q emb0 emb
    distNat centerDist A Int_L_cube L Int_B_cube B A0 B0 A_pat A_pat0 L_pat L_pat0
    Int_L S_L S_L0 Int_s S_s S_s0
  let _ : NeZero (w * R) := neZero_mul_of_ge hw1 hR
  let _ : NeZero (W1 * R) := neZero_mul_of_ge hW1' hR
  let _ : NeZero (W2 * R) := neZero_mul_of_ge hW2' hR
  let _ : NeZero (W3 * R) := neZero_mul_of_ge hW3' hR
  have hgeo := ref_concentric_geometry_nat w R hw hR
  have h2rB_w : 2 * r_B + 1 < w * R := hgeo.1.2.2.1
  have h2rB_1 : 2 * r_B + 1 < W1 * R := lt_of_lt_of_le h2rB_w (Nat.mul_le_mul_right R hW1)
  have h2rB_2 : 2 * r_B + 1 < W2 * R := lt_of_lt_of_le h2rB_w (Nat.mul_le_mul_right R hW2)
  have h2rB_3 : 2 * r_B + 1 < W3 * R := lt_of_lt_of_le h2rB_w (Nat.mul_le_mul_right R hW3)
  have hemb0 : Function.Injective emb0 :=
    embedRefCube_injective w w w R r_B (by omega) (by omega) (by omega)
  have hemb : Function.Injective emb :=
    embedRefCube_injective W1 W2 W3 R r_B (by omega) (by omega) (by omega)
  have hJ0 := (torusBox_embed_J_eq_and_interior_neighbors w w w R r_B hw1 hw1 hw1 hR
    h2rB_w h2rB_w h2rB_w β h hβ).1
  have hJ := (torusBox_embed_J_eq_and_interior_neighbors W1 W2 W3 R r_B hW1' hW2' hW3' hR
    h2rB_1 h2rB_2 h2rB_3 β h hβ).1
  have hJ_eq : ∀ u v : RefCube r_B, M.J (emb u) (emb v) = M0.J (emb0 u) (emb0 v) := fun u v =>
    (hJ u v).trans (hJ0 u v).symm
  constructor
  · have hspan_r : (2 : ℝ) / 3 * (w : ℝ) * (R : ℝ) ≤ ((2 * r_A : ℕ) : ℝ) := by
      have hnat : ((2 * w * R : ℕ) : ℝ) ≤ ((3 * (2 * r_A) : ℕ) : ℝ) := by
        exact_mod_cast hgeo.1.2.2.2.2.2.2.2.2.1
      push_cast at hnat ⊢
      linarith
    have hceil_r : ((w : ℝ) / 40) * (R : ℝ) ≤ (rad_L : ℝ) := by
      have hnat : ((w * R : ℕ) : ℝ) ≤ ((40 * rad_L : ℕ) : ℝ) := by
        exact_mod_cast hgeo.1.2.2.2.2.2.2.2.2.2.1
      push_cast at hnat
      linarith
    have hp_r : (p : ℝ) ≤ (w : ℝ) ^ 3 := by
      have hnat : (p : ℝ) ≤ ((w * w * w : ℕ) : ℝ) := by
        exact_mod_cast hgeo.1.2.2.2.2.2.2.2.2.2.2.2.1
      push_cast at hnat
      nlinarith
    have hq_r : (q : ℝ) ≤ 6 * (w : ℝ) ^ 2 := by
      have hnat : (q : ℝ) ≤ ((6 * (w * w) : ℕ) : ℝ) := by
        exact_mod_cast hgeo.1.2.2.2.2.2.2.2.2.2.2.2.2.2
      push_cast at hnat
      nlinarith
    exact ⟨hspan_r, hceil_r, hgeo.1.2.2.2.2.2.2.2.2.2.2.1, hp_r,
      hgeo.1.2.2.2.2.2.2.2.2.2.2.2.2.1, hq_r⟩
  · have mkEquiv : ∀ S : Finset (RefCube r_B),
        ∃ e : SpinConfig (S.image emb) ≃ SpinConfig (S.image emb0),
          ∀ (b : SpinConfig (S.image emb)) (u : S),
            e b ⟨emb0 u.1, Finset.mem_image_of_mem emb0 u.2⟩ =
            b ⟨emb u.1, Finset.mem_image_of_mem emb u.2⟩ := by
      intro S
      classical
      let eSub : {x // x ∈ S.image emb0} ≃ {x // x ∈ S.image emb} :=
        { toFun := fun x =>
            let hx := Finset.mem_image.mp x.2
            ⟨emb hx.choose, Finset.mem_image_of_mem emb hx.choose_spec.1⟩
          invFun := fun y =>
            let hy := Finset.mem_image.mp y.2
            ⟨emb0 hy.choose, Finset.mem_image_of_mem emb0 hy.choose_spec.1⟩
          left_inv := fun x => by
            apply Subtype.ext
            dsimp only
            let hx := Finset.mem_image.mp x.2
            have h1 := (Finset.mem_image.mp (Finset.mem_image_of_mem emb hx.choose_spec.1)).choose_spec.2
            have heq := hemb h1
            rw [heq]
            exact hx.choose_spec.2
          right_inv := fun y => by
            apply Subtype.ext
            dsimp only
            let hy := Finset.mem_image.mp y.2
            have h1 := (Finset.mem_image.mp (Finset.mem_image_of_mem emb0 hy.choose_spec.1)).choose_spec.2
            have heq := hemb0 h1
            rw [heq]
            exact hy.choose_spec.2 }
      refine ⟨Equiv.arrowCongr eSub.symm (Equiv.refl Bool), fun b u => ?_⟩
      change b (eSub ⟨emb0 u.1, Finset.mem_image_of_mem emb0 u.2⟩) = _
      congr 1
      apply Subtype.ext
      dsimp [eSub]
      have h1 := (Finset.mem_image.mp (Finset.mem_image_of_mem emb0 u.2)).choose_spec.2
      rw [hemb0 h1]
    have hA_sub_IntL : A ⊆ Int_L_cube := Finset.image_subset_image hgeo.2.1.1
    have hIntL_disj_L : Disjoint Int_L_cube L := disjoint_image_of_inj hemb hgeo.2.1.2.1
    have hIntLL_sub_IntB : Int_L_cube ∪ L ⊆ Int_B_cube := by
      rw [← Finset.image_union]; exact Finset.image_subset_image hgeo.2.1.2.2.1
    have hIntB_disj_B : Disjoint Int_B_cube B := disjoint_image_of_inj hemb hgeo.2.1.2.2.2.1
    have hA_disj_B : Disjoint A B :=
      Disjoint.mono_left (Finset.Subset.trans hA_sub_IntL
        (Finset.Subset.trans Finset.subset_union_left hIntLL_sub_IntB)) hIntB_disj_B
    have hA_u : Finset.univ.biUnion A_pat = A := by
      dsimp only [A_pat, A]; rw [biUnion_image_eq]; exact congrArg (Finset.image emb) hgeo.2.2.1.2
    have hA0_u : Finset.univ.biUnion A_pat0 = A0 := by
      dsimp only [A_pat0, A0]; rw [biUnion_image_eq]; exact congrArg (Finset.image emb0) hgeo.2.2.1.2
    have hL_u : Finset.univ.biUnion L_pat = L := by
      dsimp only [L_pat, L]; rw [biUnion_image_eq]; exact congrArg (Finset.image emb) hgeo.2.2.2.1.2
    refine ⟨hA_sub_IntL, hIntL_disj_L, hIntLL_sub_IntB, hIntB_disj_B, hA_disj_B, ?_, ?_, ?_,
      hA_u, hA0_u, ?_, hL_u, ?_, ?_, ?_, ?_, ?_⟩
    · exact torusBox_transfer_separation W1 W2 W3 R r_B hW1' hW2' hW3' hR h2rB_1 h2rB_2 h2rB_3
        β h hβ (refIntL r_L r_B) (refL r_L r_B)
        (Finset.Subset.trans Finset.subset_union_left hgeo.2.1.2.2.1)
        (refIntCube_one_step r_L)
    · exact torusBox_transfer_separation W1 W2 W3 R r_B hW1' hW2' hW3' hR h2rB_1 h2rB_2 h2rB_3
        β h hβ (refIntB r_B) (refB r_B) (Finset.Subset.refl _) (refIntCube_one_step r_B)
    · intro a₁ a₂ hne; exact disjoint_image_of_inj hemb (hgeo.2.2.1.1 a₁ a₂ hne)
    · intro b₁ b₂ hne; exact disjoint_image_of_inj hemb (hgeo.2.2.2.1.1 b₁ b₂ hne)
    · intro b
      have hb := hgeo.2.2.2.2.2 b
      have hInt_sub : refBallIntNat (r_B := r_B) (refLcornerNat r_L r_B R b) rad_L ⊆ refIntB r_B :=
        Finset.Subset.trans Finset.subset_union_left hb.2.2.2
      refine ⟨Finset.image_subset_image hb.1,
        disjoint_image_of_inj hemb hb.2.1,
        disjoint_image_of_inj hemb (Disjoint.mono_left Finset.subset_union_left hb.2.2.1),
        disjoint_image_of_inj hemb (Disjoint.mono_left Finset.subset_union_right hb.2.2.1),
        disjoint_image_of_inj hemb
          (Disjoint.mono_left (Finset.Subset.trans Finset.subset_union_left hb.2.2.2) hgeo.2.1.2.2.2.1),
        disjoint_image_of_inj hemb
          (Disjoint.mono_left (Finset.Subset.trans Finset.subset_union_right hb.2.2.2) hgeo.2.1.2.2.2.1),
        torusBox_transfer_separation W1 W2 W3 R r_B hW1' hW2' hW3' hR h2rB_1 h2rB_2 h2rB_3 β h hβ
          _ _ hInt_sub (refBallNat_one_step _ rad_L)⟩
    · intro a
      have ha := hgeo.2.2.2.2.1 a
      have hInt_sub_L : refBallIntNat (r_B := r_B) (refAcornerNat r_A r_B R a) rad_s ⊆ refIntL r_L r_B :=
        Finset.Subset.trans Finset.subset_union_left ha.2.2
      have hBd_sub_L : refBallBdNat (r_B := r_B) (refAcornerNat r_A r_B R a) rad_s ⊆ refIntL r_L r_B :=
        Finset.Subset.trans Finset.subset_union_right ha.2.2
      have hInt_sub_B : refBallIntNat (r_B := r_B) (refAcornerNat r_A r_B R a) rad_s ⊆ refIntB r_B :=
        Finset.Subset.trans hInt_sub_L (Finset.Subset.trans Finset.subset_union_left hgeo.2.1.2.2.1)
      have hBd_sub_B : refBallBdNat (r_B := r_B) (refAcornerNat r_A r_B R a) rad_s ⊆ refIntB r_B :=
        Finset.Subset.trans hBd_sub_L (Finset.Subset.trans Finset.subset_union_left hgeo.2.1.2.2.1)
      refine ⟨Finset.image_subset_image ha.1,
        disjoint_image_of_inj hemb ha.2.1,
        disjoint_image_of_inj hemb (Disjoint.mono_left hInt_sub_L hgeo.2.1.2.1),
        disjoint_image_of_inj hemb (Disjoint.mono_left hBd_sub_L hgeo.2.1.2.1),
        disjoint_image_of_inj hemb (Disjoint.mono_left hInt_sub_B hgeo.2.1.2.2.2.1),
        disjoint_image_of_inj hemb (Disjoint.mono_left hBd_sub_B hgeo.2.1.2.2.2.1),
        fun C τ x hx y hy => ?_⟩
      have h0 := torusBox_transfer_separation W1 W2 W3 R r_B hW1' hW2' hW3' hR h2rB_1 h2rB_2 h2rB_3
        β h hβ _ _ hInt_sub_B (refBallNat_one_step _ rad_s) x hx y hy
      dsimp only [pinnedPrefixModel]; split_ifs; rfl; exact h0
    · obtain ⟨eB, heB⟩ := mkEquiv (refB r_B)
      refine ⟨eB, fun fA hfA => ?_⟩
      have hcond_iso : ∀ b : SpinConfig B,
          M.condExpect B b (fun σ => fA (fun u => σ (emb u))) =
          M0.condExpect B0 (eB b) (fun σ => fA (fun u => σ (emb0 u))) := by
        intro b
        let g_A : SpinConfig (refIntB r_B) → ℝ := fun τI =>
          fA (fun u => if hu : u ∈ refIntB r_B then τI ⟨u, hu⟩ else false)
        have hA_sub_IntB : refA r_A r_B ⊆ refIntB r_B :=
          Finset.Subset.trans hgeo.2.1.1 (Finset.Subset.trans Finset.subset_union_left hgeo.2.1.2.2.1)
        have hsep1 : ∀ u ∈ refIntB r_B, ∀ y : TorusBox W1 W2 W3 R,
            y ∉ (refIntB r_B ∪ refB r_B).image emb → M.J (emb u) y = 0 := fun u hu y hy =>
          torusBox_transfer_separation W1 W2 W3 R r_B hW1' hW2' hW3' hR h2rB_1 h2rB_2 h2rB_3
            β h hβ (refIntB r_B) (refB r_B) (Finset.Subset.refl _) (refIntCube_one_step r_B)
            (emb u) (Finset.mem_image_of_mem emb hu) y (by rwa [← Finset.image_union])
        have hsep0 : ∀ u ∈ refIntB r_B, ∀ y : TorusBox w w w R,
            y ∉ (refIntB r_B ∪ refB r_B).image emb0 → M0.J (emb0 u) y = 0 := fun u hu y hy =>
          torusBox_transfer_separation w w w R r_B hw1 hw1 hw1 hR h2rB_w h2rB_w h2rB_w
            β h hβ (refIntB r_B) (refB r_B) (Finset.Subset.refl _) (refIntCube_one_step r_B)
            (emb0 u) (Finset.mem_image_of_mem emb0 hu) y (by rwa [← Finset.image_union])
        exact finite_ising_embedded_condExpect_eq M M0 (refIntB r_B) (refB r_B) hgeo.2.1.2.2.2.1
          emb emb0 hemb hemb0 hsep1 hsep0 (fun u _ v _ => hJ_eq u v) (fun _ _ => rfl)
          b (eB b) (fun v => (heB b v).symm) _ _ g_A
          (fun σ => hfA _ _ fun u hu => by
            rcases Finset.mem_image.mp hu with ⟨u', hu', heq⟩
            have hu_eq := hemb heq; subst hu_eq
            simp [hA_sub_IntB hu'])
          (fun σ => hfA _ _ fun u hu => by
            rcases Finset.mem_image.mp hu with ⟨u', hu', heq⟩
            have hu_eq := hemb heq; subst hu_eq
            simp [hA_sub_IntB hu'])
      refine ⟨hcond_iso, ?_⟩
      -- Exact boundary-mixture decomposition of `M.expect` over `B0`!
      let eB' : SpinConfig B ≃ SpinConfig B0 := eB
      let lam : SpinConfig B0 → ℝ := fun j => ∑ σ ∈ pinConfigs B (eB'.symm j), M.prob σ
      have hMpos : 0 < M.partFn := Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
      refine ⟨lam, fun j => Finset.sum_nonneg fun σ _ => div_nonneg (Real.exp_pos _).le hMpos.le, ?_, ?_⟩
      · dsimp only [lam]
        rw [Equiv.sum_comp eB'.symm (fun b => ∑ σ ∈ pinConfigs B b, M.prob σ)]
        have hcongr : ∀ b : SpinConfig B,
            (∑ σ ∈ pinConfigs B b, M.prob σ) =
            ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox W1 W2 W3 R) =>
              (fun v : B => σ v.1) = b), M.prob σ := fun b => by
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext σ; simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
        simp_rw [hcongr]
        rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun σ : SpinConfig (TorusBox W1 W2 W3 R) => fun v : B => σ v.1)
          (fun _ _ => Finset.mem_univ _)]
        unfold FiniteIsingModel.prob; rw [← Finset.sum_div]; exact div_self hMpos.ne'
      · rw [finite_ising_expect_eq_sum_condExpect M B]
        rw [← Equiv.sum_comp eB' (fun j => lam j * M0.condExpect B0 j (fun σ => fA (fun u => σ (emb0 u))))]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [lam]
        rw [eB'.symm_apply_apply, hcond_iso b]; rfl
    · intro b
      let c_b := refLcornerNat r_L r_B R b
      obtain ⟨eSL, heSL⟩ := mkEquiv (refBallBdNat (r_B := r_B) c_b rad_L)
      refine ⟨eSL, fun u b_cfg => ?_⟩
      have hb := hgeo.2.2.2.2.2 b
      have hInt_sub : refBallIntNat (r_B := r_B) c_b rad_L ⊆ refIntB r_B :=
        Finset.Subset.trans Finset.subset_union_left hb.2.2.2
      have hsep1 : ∀ x ∈ refBallIntNat (r_B := r_B) c_b rad_L, ∀ y : TorusBox W1 W2 W3 R,
          y ∉ (refBallIntNat (r_B := r_B) c_b rad_L ∪ refBallBdNat (r_B := r_B) c_b rad_L).image emb →
          M.J (emb x) y = 0 :=
        fun x hx y hy =>
          torusBox_transfer_separation W1 W2 W3 R r_B hW1' hW2' hW3' hR h2rB_1 h2rB_2 h2rB_3
            β h hβ _ _ hInt_sub (refBallNat_one_step c_b rad_L)
            (emb x) (Finset.mem_image_of_mem emb hx) y (by rwa [← Finset.image_union])
      have hsep0 : ∀ x ∈ refBallIntNat (r_B := r_B) c_b rad_L, ∀ y : TorusBox w w w R,
          y ∉ (refBallIntNat (r_B := r_B) c_b rad_L ∪ refBallBdNat (r_B := r_B) c_b rad_L).image emb0 →
          M0.J (emb0 x) y = 0 :=
        fun x hx y hy =>
          torusBox_transfer_separation w w w R r_B hw1 hw1 hw1 hR h2rB_w h2rB_w h2rB_w
            β h hβ _ _ hInt_sub (refBallNat_one_step c_b rad_L)
            (emb0 x) (Finset.mem_image_of_mem emb0 hx) y (by rwa [← Finset.image_union])
      let g_A : SpinConfig (refBallIntNat (r_B := r_B) c_b rad_L) → ℝ := fun τI =>
        if ∀ x : refLpat r_L r_B R b, τI ⟨x.1, hb.1 x.2⟩ = u then 1 else 0
      exact finite_ising_embedded_condExpect_eq M M0 (refBallIntNat (r_B := r_B) c_b rad_L)
        (refBallBdNat (r_B := r_B) c_b rad_L)
        hb.2.1 emb emb0 hemb hemb0 hsep1 hsep0 (fun x _ y _ => hJ_eq x y) (fun _ _ => rfl)
        b_cfg (eSL b_cfg) (fun v => (heSL b_cfg v).symm) _ _ g_A
        (fun σ => by
          dsimp only [g_A]
          have hiff : (∀ v : L_pat b, σ v.1 = u) ↔ (∀ x : refLpat r_L r_B R b, σ (emb x.1) = u) :=
            ⟨fun h1 x => h1 ⟨emb x.1, Finset.mem_image_of_mem emb x.2⟩,
             fun h2 v => by rcases Finset.mem_image.mp v.2 with ⟨x, hx, hxeq⟩; rw [← hxeq]; exact h2 ⟨x, hx⟩⟩
          by_cases h1 : ∀ v : L_pat b, σ v.1 = u
          · simp only [h1, hiff.mp h1, implies_true, ↓reduceIte]
          · simp only [h1, mt hiff.mpr h1, ↓reduceIte])
        (fun σ => by
          dsimp only [g_A]
          have hiff : (∀ v : L_pat0 b, σ v.1 = u) ↔ (∀ x : refLpat r_L r_B R b, σ (emb0 x.1) = u) :=
            ⟨fun h1 x => h1 ⟨emb0 x.1, Finset.mem_image_of_mem emb0 x.2⟩,
             fun h2 v => by rcases Finset.mem_image.mp v.2 with ⟨x, hx, hxeq⟩; rw [← hxeq]; exact h2 ⟨x, hx⟩⟩
          by_cases h1 : ∀ v : L_pat0 b, σ v.1 = u
          · simp only [h1, hiff.mp h1, implies_true, ↓reduceIte]
          · simp only [h1, mt hiff.mpr h1, ↓reduceIte])
    · obtain ⟨eA, heA⟩ := mkEquiv (refA r_A r_B)
      refine ⟨eA, fun i a => ?_⟩
      let c_a := refAcornerNat r_A r_B R a
      obtain ⟨eSs, heSs⟩ := mkEquiv (refBallBdNat (r_B := r_B) c_a rad_s)
      refine ⟨eSs, fun b_cfg => ?_⟩
      exact (torusBox_pinnedPrefix_small_cube_condExpect_eq w W1 W2 W3 R hw hW1 hW2 hW3 hR β h hβ
        hA0_u hA_u (eA i) i (heA i) a (eSs b_cfg) b_cfg (heSs b_cfg)).symm

/-! ### Part 5: Public Theorem 2 (Conditional Section 4.2 Bridge: Single Reference Cube → `CylinderBulkCompareSystem` & Lemma 4.2) -/

private lemma avg_sub_ref_le_w8g4 {κ : Type*} [Fintype κ]
    (g : κ → ℝ) (g_ref B : ℝ) (hB : ∀ j, |g j - g_ref| ≤ B)
    (lam : κ → ℝ) (hnn : ∀ j, 0 ≤ lam j) (hsum : (∑ j, lam j) = 1) :
    |(∑ j, lam j * g j) - g_ref| ≤ B := by
  have hdiff : (∑ j, lam j * g j) - g_ref = ∑ j, lam j * (g j - g_ref) := by
    calc (∑ j, lam j * g j) - g_ref
        = (∑ j, lam j * g j) - (∑ j, lam j * g_ref) := by rw [← Finset.sum_mul, hsum, one_mul]
      _ = ∑ j, lam j * (g j - g_ref) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ j, lam j * (g j - g_ref)|
      ≤ ∑ j, |lam j * (g j - g_ref)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, lam j * |g j - g_ref| :=
        Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hnn j)]
    _ ≤ ∑ j, lam j * B := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hB j) (hnn j)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

private lemma three_avg_diffs_le_w8g4 {κ : Type*} [Fintype κ]
    (g : κ → ℝ) (g_ref B v_cyl v_cube v_bulk : ℝ) (hB : ∀ j, |g j - g_ref| ≤ B)
    (l_cyl l_cube l_bulk : κ → ℝ)
    (hc1 : ∀ j, 0 ≤ l_cyl j) (hc2 : (∑ j, l_cyl j) = 1) (hc3 : v_cyl = ∑ j, l_cyl j * g j)
    (hq1 : ∀ j, 0 ≤ l_cube j) (hq2 : (∑ j, l_cube j) = 1) (hq3 : v_cube = ∑ j, l_cube j * g j)
    (hb1 : ∀ j, 0 ≤ l_bulk j) (hb2 : (∑ j, l_bulk j) = 1) (hb3 : v_bulk = ∑ j, l_bulk j * g j) :
    |v_cyl - v_bulk| ≤ 2 * B ∧ |v_cube - v_bulk| ≤ 2 * B := by
  have h1 : |v_cyl - g_ref| ≤ B := hc3 ▸ avg_sub_ref_le_w8g4 g g_ref B hB l_cyl hc1 hc2
  have h2 : |v_cube - g_ref| ≤ B := hq3 ▸ avg_sub_ref_le_w8g4 g g_ref B hB l_cube hq1 hq2
  have h3 : |v_bulk - g_ref| ≤ B := hb3 ▸ avg_sub_ref_le_w8g4 g g_ref B hB l_bulk hb1 hb2
  constructor
  · have htri : |v_cyl - v_bulk| ≤ |v_cyl - g_ref| + |v_bulk - g_ref| := by
      have : v_cyl - v_bulk = (v_cyl - g_ref) + (g_ref - v_bulk) := by ring
      rw [this, abs_sub_comm v_bulk g_ref]
      exact abs_add_le _ _
    linarith
  · have htri : |v_cube - v_bulk| ≤ |v_cube - g_ref| + |v_bulk - g_ref| := by
      have : v_cube - v_bulk = (v_cube - g_ref) + (g_ref - v_bulk) := by ring
      rw [this, abs_sub_comm v_bulk g_ref]
      exact abs_add_le _ _
    linarith

private lemma finite_ising_condExpect_log_bound_w8g4 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (A B : Finset V) (hAB : Disjoint A B)
    (ε M_norm : ℝ) (hε_nn : 0 ≤ ε) (hM_nn : 0 ≤ M_norm)
    (hlog : ∀ (i : SpinConfig A) (j : SpinConfig B),
      let μ_p := M.jointMarginalProb A B i j
      let mA := ∑ j' : SpinConfig B, M.jointMarginalProb A B i j'
      let mB := ∑ i' : SpinConfig A, M.jointMarginalProb A B i' j
      |Real.log (μ_p / (mA * mB))| ≤ ε)
    (fA : SpinConfig A → ℝ) (hfA_bd : ∀ i, |fA i| ≤ M_norm) :
    ∀ j : SpinConfig B,
      |M.condExpect B j (fun σ => fA (fun v => σ v.1)) - M.expect (fun σ => fA (fun v => σ v.1))| ≤
        (Real.exp ε - 1) * M_norm := by
  let μ0 : FiniteJointDist (SpinConfig A) (SpinConfig B) :=
    { p := fun i j => M.jointMarginalProb A B i j
      pos := (finite_ising_fkg_and_odds_monotone_proof M).2 A B hAB |>.1
      sum_eq_one := by
        have hMpos : 0 < M.partFn := Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
        have hcongr : ∀ ij : SpinConfig A × SpinConfig B,
            (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V =>
              (∀ v : A, σ v.1 = ij.1 v) ∧ (∀ v : B, σ v.1 = ij.2 v)), M.prob σ) =
            ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V =>
              ((fun v : A => σ v.1), (fun v : B => σ v.1)) = ij), M.prob σ := by
          intro ⟨i, j⟩
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, funext_iff]
        unfold FiniteIsingModel.jointMarginalProb
        rw [← Fintype.sum_prod_type', Finset.sum_congr rfl fun ij _ => hcongr ij,
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun σ : SpinConfig V => ((fun v : A => σ v.1), (fun v : B => σ v.1)))
            (fun _ _ => Finset.mem_univ _)]
        unfold FiniteIsingModel.prob; rw [← Finset.sum_div]; exact div_self hMpos.ne' }
  have hlog' : ∀ i j, |Real.log (μ0.p i j / (μ0.margA {i} * μ0.margB {j}))| ≤ ε := fun i j => by
    simpa only [FiniteJointDist.margA, FiniteJointDist.margB, FiniteJointDist.jointProb,
      Finset.sum_singleton] using hlog i j
  have hjoint := finite_ising_condExpect_eq_jointDist M A B μ0 (fun _ _ => rfl) fA
  intro j
  rw [hjoint.1, hjoint.2 j]
  exact (sec4_log_ratio_to_lem42_43_44_proof μ0 ε hε_nn hlog').1 fA M_norm hM_nn hfA_bd j

private lemma ref_cube_concentric_log_bound_w8g4
    {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq)
    (M_bd : ℝ) (hMbd : 1 ≤ M_bd)
    (k w : ℕ) (hw100 : 100 ≤ w)
    (C_ext : ℝ) (hCext_pos : 0 < C_ext)
    (d : ℝ) (_hd_eq : d = (w : ℝ) / 40)
    (_h2δ : 2 * (C_ext * Real.exp (-E.ν * d)) ≤ 1)
    (hmix_k :
      ∀ (g : E.Geom k d) (A : Set (E.Ω k)),
        A ∈ E.EventB k d g → 0 < (E.prob k A).toReal →
        ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
          (α : ι₁ → ℝ) (D₁ : ι₁ → Set (E.Ω k))
          (β : ι₂ → ℝ) (D₂ : ι₂ → Set (E.Ω k)),
          (∀ i, 0 ≤ α i) → (∑ i, α i) = 1 →
          (∀ i, @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d g)) (D₁ i)) →
          (∀ i, 0 < (E.prob k (D₁ i)).toReal) →
          (∀ j, 0 ≤ β j) → (∑ j, β j) = 1 →
          (∀ j, @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d g)) (D₂ j)) →
          (∀ j, 0 < (E.prob k (D₂ j)).toReal) →
          let p_cond := ∑ i, α i * ((E.prob k (A ∩ D₁ i)).toReal / (E.prob k (D₁ i)).toReal)
          let p_uncond := ∑ j, β j * ((E.prob k (A ∩ D₂ j)).toReal / (E.prob k (D₂ j)).toReal)
          0 < p_cond ∧ 0 < p_uncond ∧
          Real.exp (-2 * (C_ext * Real.exp (-E.ν * d))) ≤ p_cond / p_uncond ∧
          p_cond / p_uncond ≤ Real.exp (2 * (C_ext * Real.exp (-E.ν * d))) ∧
          |p_cond / p_uncond - 1| ≤ 4 * (C_ext * Real.exp (-E.ν * d)))
    (hw1_nat : 1 ≤ w)
    (hqδ : let R := seq.R k
      let r_L : ℕ := (8 * w * R) / 20
      let s_L : ℕ := (2 * r_L) / R + 1
      let q : ℕ := 6 * (s_L * s_L)
      (q : ℝ) * (2 * M_bd * (4 * (C_ext * Real.exp (-E.ν * d)))) ≤ 1 / 2)
    (hmid0 :
      let R := seq.R k
      letI : NeZero (w * R) := neZero_mul_of_ge hw1_nat (seq.R_ge_three k)
      let M0 := torusBoxModel w w w R hw1_nat hw1_nat hw1_nat (seq.R_ge_three k)
        (seq.β k) (seq.h k) (seq.β_pos k).le
      let r_L : ℕ := (8 * w * R) / 20
      let r_B : ℕ := (9 * w * R) / 20
      let rad_L : ℕ := (w * R + 39) / 40
      let s_L : ℕ := (2 * r_L) / R + 1
      let q : ℕ := 6 * (s_L * s_L)
      let emb0 := embedRefCube w w w R r_B
      let L_pat0 : Fin q → Finset (TorusBox w w w R) := fun b => (refLpat r_L r_B R b).image emb0
      let S_L0 : Fin q → Finset (TorusBox w w w R) := fun b =>
        (refBallBdNat (r_B := r_B) (refLcornerNat r_L r_B R b) rad_L).image emb0
      ∀ b : Fin q,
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
              (E.prob k (A_L u ∩ D_L idx)).toReal / (E.prob k (D_L idx)).toReal))
    (hsmall0 :
      let R := seq.R k
      letI : NeZero (w * R) := neZero_mul_of_ge hw1_nat (seq.R_ge_three k)
      let M0 := torusBoxModel w w w R hw1_nat hw1_nat hw1_nat (seq.R_ge_three k)
        (seq.β k) (seq.h k) (seq.β_pos k).le
      let r_A : ℕ := (7 * w * R) / 20
      let r_B : ℕ := (9 * w * R) / 20
      let rad_s : ℕ := 4 * R
      let s_A : ℕ := (2 * r_A) / R + 1
      let p : ℕ := s_A * s_A * s_A
      let emb0 := embedRefCube w w w R r_B
      let A0 := (refA r_A r_B).image emb0
      let A_pat0 : Fin p → Finset (TorusBox w w w R) := fun a => (refApat r_A r_B R a).image emb0
      let S_s0 : Fin p → Finset (TorusBox w w w R) := fun a =>
        (refBallBdNat (r_B := r_B) (refAcornerNat r_A r_B R a) rad_s).image emb0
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
              (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ≤ M_bd * m_s) :
    let R := seq.R k
    letI : NeZero (w * R) := neZero_mul_of_ge hw1_nat (seq.R_ge_three k)
    let M0 := torusBoxModel w w w R hw1_nat hw1_nat hw1_nat (seq.R_ge_three k)
      (seq.β k) (seq.h k) (seq.β_pos k).le
    let r_A : ℕ := (7 * w * R) / 20
    let r_L : ℕ := (8 * w * R) / 20
    let r_B : ℕ := (9 * w * R) / 20
    let s_A : ℕ := (2 * r_A) / R + 1
    let s_L : ℕ := (2 * r_L) / R + 1
    let p : ℕ := s_A * s_A * s_A
    let q : ℕ := 6 * (s_L * s_L)
    let emb0 := embedRefCube w w w R r_B
    let A0 := (refA r_A r_B).image emb0
    let B0 := (refB r_B).image emb0
    let ε : ℝ := 16 * (p : ℝ) * (q : ℝ) * (2 * M_bd * (4 * (C_ext * Real.exp (-E.ν * d))))
    ∀ (i : SpinConfig A0) (j : SpinConfig B0),
      |Real.log (M0.jointMarginalProb A0 B0 i j /
        ((∑ j' : SpinConfig B0, M0.jointMarginalProb A0 B0 i j') *
         (∑ i' : SpinConfig A0, M0.jointMarginalProb A0 B0 i' j)))| ≤ ε := by
  intro R M0 r_A r_L r_B s_A s_L p q emb0 A0 B0 ε
  let hR := seq.R_ge_three k
  let _ : NeZero (w * R) := neZero_mul_of_ge hw1_nat hR
  let rad_L : ℕ := (w * R + 39) / 40
  let rad_s : ℕ := 4 * R
  let δ : ℝ := C_ext * Real.exp (-E.ν * d)
  let η : ℝ := 4 * δ
  have hη_nn : 0 ≤ η := by dsimp [η, δ]; positivity
  have hgeo := ref_concentric_geometry_nat w R hw100 hR
  have h2rB_w : 2 * r_B + 1 < w * R := hgeo.1.2.2.1
  have hemb0 := embedRefCube_injective w w w R r_B (by omega) (by omega) (by omega)
  let IntL0 := (refIntL r_L r_B).image emb0
  let L0 := (refL r_L r_B).image emb0
  let A_pat0 : Fin p → Finset (TorusBox w w w R) := fun a => (refApat r_A r_B R a).image emb0
  let L_pat0 : Fin q → Finset (TorusBox w w w R) := fun b => (refLpat r_L r_B R b).image emb0
  have hA0_u : Finset.univ.biUnion A_pat0 = A0 := by
    dsimp only [A_pat0, A0]; rw [biUnion_image_eq, hgeo.2.2.1.2]
  have hL0_u : Finset.univ.biUnion L_pat0 = L0 := by
    dsimp only [L_pat0, L0]; rw [biUnion_image_eq, hgeo.2.2.2.1.2]
  have hA0_disj_B0 : Disjoint A0 B0 :=
    disjoint_image_of_inj hemb0
      (Disjoint.mono_left
        (Finset.Subset.trans hgeo.2.1.1 (Finset.Subset.trans Finset.subset_union_left hgeo.2.1.2.2.1))
        hgeo.2.1.2.2.2.1)
  have h63 := finite_ising_dlr_prefix_factorization_4_2_proof M0 A0 B0 hA0_disj_B0
    hgeo.1.2.2.2.2.2.2.2.2.2.2.1 A_pat0
    (fun a₁ a₂ hne => disjoint_image_of_inj hemb0 (hgeo.2.2.1.1 a₁ a₂ hne))
    hA0_u M_bd η (by linarith) hη_nn hqδ ?_
  · intro i j
    have h := h63 {i} {j} (Finset.singleton_nonempty i) (Finset.singleton_nonempty j)
    simpa only [FiniteJointDist.margA, FiniteJointDist.margB, FiniteJointDist.jointProb,
      Finset.sum_singleton] using h
  · intro i a C_a τ_a M_a D_a τD
    refine ⟨IntL0, L_pat0, ?_,
      fun b₁ b₂ hne => disjoint_image_of_inj hemb0 (hgeo.2.2.2.1.1 b₁ b₂ hne),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : D_a ⊆ A0 := by
        intro x hx; rw [← hA0_u]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hx⟩
      exact Finset.Subset.trans h1 (Finset.image_subset_image hgeo.2.1.1)
    · rw [hL0_u]; exact disjoint_image_of_inj hemb0 hgeo.2.1.2.1
    · exact disjoint_image_of_inj hemb0
        (Disjoint.mono_left (Finset.Subset.trans Finset.subset_union_left hgeo.2.1.2.2.1) hgeo.2.1.2.2.2.1)
    · rw [hL0_u]
      exact disjoint_image_of_inj hemb0
        (Disjoint.mono_left (Finset.Subset.trans Finset.subset_union_right hgeo.2.1.2.2.1) hgeo.2.1.2.2.2.1)
    · rw [hL0_u]
      have hCa_sub_A0 : C_a ⊆ A0 := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
        rw [← hA0_u]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩
      exact Disjoint.mono_left (Finset.Subset.trans hCa_sub_A0 (Finset.image_subset_image hgeo.2.1.1))
        (disjoint_image_of_inj hemb0 hgeo.2.1.2.1)
    · intro x hx y hy
      rw [hL0_u] at hy
      have h0 := torusBox_transfer_separation w w w R r_B hw1_nat hw1_nat hw1_nat hR h2rB_w h2rB_w h2rB_w
        (seq.β k) (seq.h k) (seq.β_pos k).le (refIntL r_L r_B) (refL r_L r_B)
        (Finset.Subset.trans Finset.subset_union_left hgeo.2.1.2.2.1)
        (refIntCube_one_step r_L) x hx y hy
      dsimp only [M_a, pinnedPrefixModel]; split_ifs; rfl; exact h0
    · obtain ⟨m_s, hms_pos, hms_bd0⟩ := hsmall0 hA0_u i a
      let c_a := refAcornerNat r_A r_B R a
      let Int_s0 := (refBallIntNat (r_B := r_B) c_a rad_s).image emb0
      let S_s0 := (refBallBdNat (r_B := r_B) c_a rad_s).image emb0
      have ha := hgeo.2.2.2.2.1 a
      have hInt_sub_L : refBallIntNat (r_B := r_B) c_a rad_s ⊆ refIntL r_L r_B :=
        Finset.Subset.trans Finset.subset_union_left ha.2.2
      have hBd_sub_L : refBallBdNat (r_B := r_B) c_a rad_s ⊆ refIntL r_L r_B :=
        Finset.Subset.trans Finset.subset_union_right ha.2.2
      have hInt_sub_B : refBallIntNat (r_B := r_B) c_a rad_s ⊆ refIntB r_B :=
        Finset.Subset.trans hInt_sub_L (Finset.Subset.trans Finset.subset_union_left hgeo.2.1.2.2.1)
      intro τL
      exact finite_ising_small_cube_bounded_ratio_w8g4 M_a D_a Int_s0 S_s0 (Finset.univ.biUnion L_pat0) τD
        (Finset.image_subset_image ha.1)
        (disjoint_image_of_inj hemb0 ha.2.1)
        (by rw [hL0_u]; exact disjoint_image_of_inj hemb0 (Disjoint.mono_left hInt_sub_L hgeo.2.1.2.1))
        (by rw [hL0_u]; exact disjoint_image_of_inj hemb0 (Disjoint.mono_left hBd_sub_L hgeo.2.1.2.1))
        (fun x hx y hy => by
          have h0 := torusBox_transfer_separation w w w R r_B hw1_nat hw1_nat hw1_nat hR h2rB_w h2rB_w h2rB_w
            (seq.β k) (seq.h k) (seq.β_pos k).le _ _ hInt_sub_B (refBallNat_one_step c_a rad_s) x hx y hy
          dsimp only [M_a, pinnedPrefixModel]; split_ifs; rfl; exact h0)
        m_s M_bd hms_pos hms_bd0 τL
    · intro b u e
      obtain ⟨g_L, A_L, BIdx, _, hBIdx_ne, D_L, hAL_ev, hDL_m, hmatch0⟩ := hmid0 b
      let c_b := refLcornerNat r_L r_B R b
      let Int_L0 := (refBallIntNat (r_B := r_B) c_b rad_L).image emb0
      let S_L0 := (refBallBdNat (r_B := r_B) c_b rad_L).image emb0
      have hb := hgeo.2.2.2.2.2 b
      have hInt_sub : refBallIntNat (r_B := r_B) c_b rad_L ⊆ refIntB r_B :=
        Finset.Subset.trans Finset.subset_union_left hb.2.2.2
      have hCa_sub_A0 : C_a ⊆ A0 := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
        rw [← hA0_u]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩
      have hIL_A0 : Disjoint Int_L0 A0 :=
        disjoint_image_of_inj hemb0 (Disjoint.mono_left Finset.subset_union_left hb.2.2.1)
      have hSL_A0 : Disjoint S_L0 A0 :=
        disjoint_image_of_inj hemb0 (Disjoint.mono_left Finset.subset_union_right hb.2.2.1)
      have hIL_B0 : Disjoint Int_L0 B0 :=
        disjoint_image_of_inj hemb0
          (Disjoint.mono_left (Finset.Subset.trans Finset.subset_union_left hb.2.2.2) hgeo.2.1.2.2.2.1)
      have hSL_B0 : Disjoint S_L0 B0 :=
        disjoint_image_of_inj hemb0
          (Disjoint.mono_left (Finset.Subset.trans Finset.subset_union_right hb.2.2.2) hgeo.2.1.2.2.2.1)
      have hIL_SL : Disjoint Int_L0 S_L0 := disjoint_image_of_inj hemb0 hb.2.1
      have hsep_L0 : ∀ x ∈ Int_L0, ∀ y : TorusBox w w w R, y ∉ Int_L0 ∪ S_L0 → M0.J x y = 0 :=
        torusBox_transfer_separation w w w R r_B hw1_nat hw1_nat hw1_nat hR h2rB_w h2rB_w h2rB_w
          (seq.β k) (seq.h k) (seq.β_pos k).le _ _ hInt_sub (refBallNat_one_step c_b rad_L)
      let val : SpinConfig S_L0 → ℝ := fun b_cfg =>
        M_a.condExpect S_L0 b_cfg (fun σ => if ∀ v : L_pat0 b, σ v.1 = u then (1 : ℝ) else 0)
      have hne_SL : (Finset.univ : Finset (SpinConfig S_L0)).Nonempty :=
        ⟨fun _ => false, Finset.mem_univ _⟩
      obtain ⟨b_min, _, hb_min⟩ := Finset.exists_min_image Finset.univ val hne_SL
      obtain ⟨b_max, _, hb_max⟩ := Finset.exists_max_image Finset.univ val hne_SL
      have hval_cancel : ∀ b_cfg : SpinConfig S_L0,
          val b_cfg = M0.condExpect S_L0 b_cfg
            (fun σ => if ∀ v : L_pat0 b, σ v.1 = u then (1 : ℝ) else 0) := fun b_cfg =>
        pinnedPrefixModel_condExpect_cancel_w8g4 M0 C_a (L_pat0 b) Int_L0 S_L0 τ_a
          (Finset.image_subset_image hb.1) hIL_SL
          (Disjoint.mono_right hCa_sub_A0 hIL_A0)
          (Disjoint.mono_right hCa_sub_A0 hSL_A0)
          hsep_L0
          (fun σ => if ∀ v : L_pat0 b, σ v.1 = u then (1 : ℝ) else 0)
          (fun σ₁ σ₂ h => by
            have hiff : (∀ v : L_pat0 b, σ₁ v.1 = u) ↔ (∀ v : L_pat0 b, σ₂ v.1 = u) :=
              ⟨fun h1 v => by rw [← h v.1 v.2]; exact h1 v,
               fun h2 v => by rw [h v.1 v.2]; exact h2 v⟩
            by_cases h1 : ∀ v : L_pat0 b, σ₁ v.1 = u
            · simp only [h1, hiff.mp h1, implies_true, ↓reduceIte]
            · simp only [h1, mt hiff.mpr h1, ↓reduceIte]) b_cfg
      obtain ⟨idx_max, hidx_max⟩ := hmatch0 u b_max
      obtain ⟨idx_min, hidx_min⟩ := hmatch0 u b_min
      have hmix_call := hmix_k g_L (A_L u) (hAL_ev u).1 (hAL_ev u).2
        (ι₁ := Unit) (ι₂ := Unit)
        (fun _ => 1) (fun _ => D_L idx_max)
        (fun _ => 1) (fun _ => D_L idx_min)
        (fun _ => zero_le_one) (by simp)
        (fun _ => (hDL_m idx_max).1) (fun _ => (hDL_m idx_max).2)
        (fun _ => zero_le_one) (by simp)
        (fun _ => (hDL_m idx_min).1) (fun _ => (hDL_m idx_min).2)
      simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at hmix_call
      have hmax_eq : val b_max =
          (E.prob k (A_L u ∩ D_L idx_max)).toReal / (E.prob k (D_L idx_max)).toReal := by
        rw [hval_cancel b_max, hidx_max]
      have hmin_eq : val b_min =
          (E.prob k (A_L u ∩ D_L idx_min)).toReal / (E.prob k (D_L idx_min)).toReal := by
        rw [hval_cancel b_min, hidx_min]
      have hmin_pos : 0 < val b_min := by rw [hmin_eq]; exact hmix_call.2.1
      have hratio_le : val b_max / val b_min - 1 ≤ η := by
        rw [hmax_eq, hmin_eq]
        exact le_trans (le_abs_self _) hmix_call.2.2.2.2
      have hsep_Ma : ∀ x ∈ Int_L0, ∀ y : TorusBox w w w R, y ∉ Int_L0 ∪ S_L0 → M_a.J x y = 0 :=
        fun x hx y hy => by dsimp only [M_a, pinnedPrefixModel]; split_ifs; rfl; exact hsep_L0 x hx y hy
      have hdlr_ratio := finite_ising_dlr_extremal_boundary_ratio M_a (L_pat0 b) Int_L0 S_L0 B0
        (Finset.image_subset_image hb.1) hIL_SL hIL_B0 hSL_B0 hsep_Ma u
        (val b_min) (val b_max) hmin_pos
        (fun b_cfg => ⟨hb_min b_cfg (Finset.mem_univ _), hb_max b_cfg (Finset.mem_univ _)⟩)
        (fun _ => e)
      exact le_trans hdlr_ratio hratio_le

/-- Section 4.2 (`PROVED GIVEN ExteriorComparisonSystem` + unpinned bulk matching on the
concrete ceiling-radius `⌈w R_k / 40⌉`-cubes and fixed-pin bounded ratio `M_bd ≥ 1` on the
concrete `4 R_k`-cubes inside the single finite reference periodic cube `M₀ = torusBoxModel w w w (seq.R k)`
+ common-DLR boundary averages for `expCyl`, `expCube`, and `expBulk` over `B₀`):
Applies `#63(2)` (`finite_ising_dlr_prefix_factorization_4_2_proof`) and `#53`
(`sec4_log_ratio_to_lem42_43_44_proof`) ONCE on `M₀`, bounding every boundary average within
`(exp ε - 1) ‖G‖_∞` of the common reference marginal `M₀.expect f_G` (without requiring `M₀`'s
unconditional marginal to equal the infinite-volume bulk marginal!), cancels `M₀.expect f_G` by the
triangle inequality (`≤ 2 (exp ε - 1) ‖G‖_∞ ≤ 4 ε ‖G‖_∞`), constructs `CylinderBulkCompareSystem reg seq`
at rate `E.ν` (snapping directly into Section 5.2's `sec5_lemma42_to_cylinder_sampling_approx_discharge_proof`),
and invokes `cylinder_bulk_comparison_proof` (`Lemma 4.2`). -/
theorem sec4_concentric_cubes_to_cylinder_bulk_compare_system_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq)
    (M_bd : ℝ) (hMbd : 1 ≤ M_bd)
    (Obs : Type) (normInf : Obs → ℝ) (normInf_nonneg : ∀ G, 0 ≤ normInf G)
    (AdmissibleSpan : ℕ → Obs → Prop)
    (expCyl expCube : ℕ → ℕ → Obs → ℝ) (expBulk : ℕ → Obs → ℝ)
    (k_loc w_loc : ℕ)
    -- (A) Local unpinned bulk match on ceiling-radius `rad_L`-cubes & fixed-pin small-cube ratio on `M₀ = torusBoxModel w w w (seq.R k)`
    (h_local_concentric_dlr :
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
        -- (i) Unpinned large-cube bulk match on `S_L0 b` (`rad_L = ⌈(w/40) R⌉`)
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
        -- (ii) Small-cube fixed-pin bounded ratio on `S_s0 a` (`rad_s = 4 R`)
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
                (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ≤ M_bd * m_s))
    -- (B) Common-DLR boundary averages over `B₀` for `expCyl`, `expCube`, and `expBulk`
    (h_obs_dlr :
      ∀ (k w : ℕ), k_loc ≤ k → ∀ (hw : max w_loc 100 ≤ w),
        ∀ G : Obs, AdmissibleSpan w G →
          let R := seq.R k
          let hw1 : 1 ≤ w :=
            Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w_loc 100) hw))
          letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
          let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          let r_A : ℕ := (7 * w * R) / 20
          let r_B : ℕ := (9 * w * R) / 20
          let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
          let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
            fun u =>
              (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
               ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
               ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
          let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
            max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
          let B0 := (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
          ∃ (f_G : SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) → ℝ)
            (lam_cyl lam_cube lam_bulk : SpinConfig B0 → ℝ),
            (∀ τ, |f_G τ| ≤ normInf G) ∧
            (∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) → f_G τ₁ = f_G τ₂) ∧
            (∀ j, 0 ≤ lam_cyl j) ∧ (∑ j : SpinConfig B0, lam_cyl j) = 1 ∧
            (∀ j, 0 ≤ lam_cube j) ∧ (∑ j : SpinConfig B0, lam_cube j) = 1 ∧
            (∀ j, 0 ≤ lam_bulk j) ∧ (∑ j : SpinConfig B0, lam_bulk j) = 1 ∧
            expCyl k w G = ∑ j : SpinConfig B0, lam_cyl j *
              M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) ∧
            expCube k w G = ∑ j : SpinConfig B0, lam_cube j *
              M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) ∧
            expBulk k G = ∑ j : SpinConfig B0, lam_bulk j *
              M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u)))) :
    -- (1) Direct `CylinderBulkCompareSystem reg seq` patch-averaged bounds at rate `E.ν`
    (∃ (C_patch : ℝ) (k0 w0 : ℕ), 0 < C_patch ∧
      (∀ k w : ℕ, k0 ≤ k → w0 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
        |expCyl k w G - expBulk k G| ≤
          C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40) * normInf G) ∧
      (∀ k w : ℕ, k0 ≤ k → w0 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
        |expCube k w G - expBulk k G| ≤
          C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40) * normInf G)) ∧
    -- (2) Direct `Lemma 4.2` conclusion via `cylinder_bulk_comparison_proof`
    (∃ C c : ℝ, ∃ k1 w1 : ℕ, 0 < C ∧ 0 < c ∧
      ∀ k w : ℕ, k1 ≤ k → w1 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
        |expCyl k w G - expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * normInf G ∧
        |expCube k w G - expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * normInf G) := by
  obtain ⟨C_ext, k_ext, d_ext, hCext_pos, hmix⟩ := thm31_two_mixture_ratio_bound_proof E
  have hν_pos : 0 < E.ν := E.hν0
  let K_tot : ℝ := 768 * M_bd * C_ext + 96 * M_bd * C_ext + 2 * C_ext
  have hKtot_pos : 0 < K_tot := by positivity
  have hlim_poly5 : Tendsto (fun w : ℕ =>
      K_tot * ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ)))) atTop (nhds 0) := by
    have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5
    have hcomp : Tendsto (fun w : ℕ => ((E.ν / 40) * (w : ℝ)) ^ 5 *
        Real.exp (-((E.ν / 40) * (w : ℝ)))) atTop (nhds 0) :=
      hpow.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity))
    have hscale : Tendsto (fun w : ℕ =>
        (K_tot / (E.ν / 40) ^ 5) *
          (((E.ν / 40) * (w : ℝ)) ^ 5 * Real.exp (-((E.ν / 40) * (w : ℝ)))))
        atTop (nhds ((K_tot / (E.ν / 40) ^ 5) * 0)) :=
      hcomp.const_mul _
    rw [mul_zero] at hscale
    refine hscale.congr (fun w => ?_)
    have hne : (E.ν / 40) ^ 5 ≠ 0 := pow_ne_zero 5 (by positivity)
    rw [mul_pow]; field_simp [hne]
  have hev : ∀ᶠ w : ℕ in atTop,
      K_tot * ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) < 1 :=
    (tendsto_order.mp hlim_poly5).2 1 zero_lt_one
  rw [Filter.eventually_atTop] at hev
  obtain ⟨w_small, hw_small⟩ := hev
  let k0 : ℕ := max k_ext k_loc
  let w0 : ℕ := max (max (Nat.ceil (40 * max d_ext 0)) (max w_loc 100)) (max w_small 1)
  let C_patch : ℝ := 3072 * M_bd * C_ext
  have hCpatch_pos : 0 < C_patch := by positivity
  -- Core comparison on the single reference periodic cube `M₀ = torusBoxModel w w w (seq.R k)`!
  have hboth : ∀ k w : ℕ, k0 ≤ k → w0 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
      |expCyl k w G - expBulk k G| ≤
        C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40) * normInf G ∧
      |expCube k w G - expBulk k G| ≤
        C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40) * normInf G := by
    intro k w hk hw G hG
    have hk_ext : k_ext ≤ k := le_trans (le_max_left _ _) hk
    have hk_loc : k_loc ≤ k := le_trans (le_max_right _ _) hk
    have hw_ceil : Nat.ceil (40 * max d_ext 0) ≤ w :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw
    have hw_loc100 : max w_loc 100 ≤ w :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw
    have hw100 : 100 ≤ w := le_trans (le_max_right _ _) hw_loc100
    have hw_sm : w_small ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw
    have hw1_nat : 1 ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw
    have hd_ge : d_ext ≤ (w : ℝ) / 40 := by
      have h1 : 40 * max d_ext 0 ≤ (w : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hw_ceil)
      have h2 : d_ext ≤ max d_ext 0 := le_max_left _ _
      linarith
    let R := seq.R k
    let hR := seq.R_ge_three k
    let r_A : ℕ := (7 * w * R) / 20
    let r_L : ℕ := (8 * w * R) / 20
    let r_B : ℕ := (9 * w * R) / 20
    let s_A : ℕ := (2 * r_A) / R + 1
    let s_L : ℕ := (2 * r_L) / R + 1
    let p : ℕ := s_A * s_A * s_A
    let q : ℕ := 6 * (s_L * s_L)
    let d : ℝ := (w : ℝ) / 40
    let _ : NeZero (w * R) := neZero_mul_of_ge hw1_nat hR
    let M0 := torusBoxModel w w w R hw1_nat hw1_nat hw1_nat hR (seq.β k) (seq.h k) (seq.β_pos k).le
    let emb0 := embedRefCube w w w R r_B
    have hgeo := ref_concentric_geometry_nat w R hw100 hR
    have h2rB_w : 2 * r_B + 1 < w * R := hgeo.1.2.2.1
    have hemb0 := embedRefCube_injective w w w R r_B (by omega) (by omega) (by omega)
    let A0 := (refA r_A r_B).image emb0
    let B0 := (refB r_B).image emb0
    have hA0_disj_B0 : Disjoint A0 B0 :=
      disjoint_image_of_inj hemb0
        (Disjoint.mono_left
          (Finset.Subset.trans hgeo.2.1.1 (Finset.Subset.trans Finset.subset_union_left hgeo.2.1.2.2.1))
          hgeo.2.1.2.2.2.1)
    obtain ⟨hmid0, hsmall0⟩ := h_local_concentric_dlr k w hk_loc hw_loc100
    obtain ⟨f_G, lam_cyl, lam_cube, lam_bulk, hfG_bd, hfG_loc,
      hlcyl_nn, hlcyl_sum, hlcube_nn, hlcube_sum, hlbulk_nn, hlbulk_sum,
      hcyl_eq, hcube_eq, hbulk_eq⟩ := h_obs_dlr k w hk_loc hw_loc100 G hG
    -- Numerical bounds from `hw_small`
    let δ : ℝ := C_ext * Real.exp (-E.ν * d)
    have hδ_pos : 0 < δ := mul_pos hCext_pos (Real.exp_pos _)
    have hexp_eq : Real.exp (-E.ν * d) = Real.exp (-(E.ν / 40) * (w : ℝ)) := by
      dsimp [d]; congr 1; ring
    have hexp_eq2 : Real.exp (-E.ν * (w : ℝ) / 40) = Real.exp (-(E.ν / 40) * (w : ℝ)) := by
      congr 1; ring
    have hsm_lt : K_tot * ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) < 1 := hw_small w hw_sm
    have hw_ge1_r : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1_nat
    have hw5_ge1 : (1 : ℝ) ≤ (w : ℝ) ^ 5 := by
      have : (1 : ℝ) ^ 5 ≤ (w : ℝ) ^ 5 := pow_le_pow_left₀ zero_le_one hw_ge1_r 5
      simpa using this
    have hw2_le_w5 : (w : ℝ) ^ 2 ≤ (w : ℝ) ^ 5 := by
      have hcube : (1 : ℝ) ≤ (w : ℝ) ^ 3 := one_le_pow₀ hw_ge1_r
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (w : ℝ)) 2]
    have h2δ : 2 * δ ≤ 1 := by
      have h1 : 2 * δ ≤ 2 * C_ext * ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) := by
        dsimp only [δ]; rw [hexp_eq]
        have he : 0 < Real.exp (-(E.ν / 40) * (w : ℝ)) := Real.exp_pos _
        nlinarith [mul_le_mul_of_nonneg_left hw5_ge1 (show 0 ≤ 2 * C_ext by positivity)]
      have h2 : 0 ≤ (768 * M_bd * C_ext + 96 * M_bd * C_ext) *
          ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) := by positivity
      dsimp only [K_tot] at hsm_lt
      linarith
    let η : ℝ := 4 * δ
    have hη_nn : 0 ≤ η := by positivity
    have hp_le : (p : ℝ) ≤ (w : ℝ) ^ 3 := by
      have hnat : (p : ℝ) ≤ ((w * w * w : ℕ) : ℝ) := by
        exact_mod_cast hgeo.1.2.2.2.2.2.2.2.2.2.2.2.1
      push_cast at hnat
      linarith [show (w : ℝ) ^ 3 = (w : ℝ) * (w : ℝ) * (w : ℝ) by ring]
    have hq_le : (q : ℝ) ≤ 6 * (w : ℝ) ^ 2 := by
      have hnat : (q : ℝ) ≤ ((6 * (w * w) : ℕ) : ℝ) := by
        exact_mod_cast hgeo.1.2.2.2.2.2.2.2.2.2.2.2.2.2
      push_cast at hnat
      linarith [show (w : ℝ) ^ 2 = (w : ℝ) * (w : ℝ) by ring]
    have hqδ : (q : ℝ) * (2 * M_bd * η) ≤ 1 / 2 := by
      have h1 : (q : ℝ) * (2 * M_bd * η) ≤ (6 * (w : ℝ) ^ 2) * (8 * M_bd * δ) := by
        have hfac : 2 * M_bd * η = 8 * M_bd * δ := by dsimp [η]; ring
        rw [hfac]; exact mul_le_mul_of_nonneg_right hq_le (by positivity)
      have h2 : 2 * ((6 * (w : ℝ) ^ 2) * (8 * M_bd * δ)) ≤
          96 * M_bd * C_ext * ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) := by
        dsimp only [δ]; rw [hexp_eq]
        have he : 0 < Real.exp (-(E.ν / 40) * (w : ℝ)) := Real.exp_pos _
        have hm := mul_le_mul_of_nonneg_left hw2_le_w5 (show 0 ≤ 96 * M_bd * C_ext by positivity)
        nlinarith
      have h3 : 0 ≤ (768 * M_bd * C_ext + 2 * C_ext) *
          ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) := by positivity
      dsimp only [K_tot] at hsm_lt
      linarith
    -- Invoke `ref_cube_concentric_log_bound_w8g4` directly on `M0`!
    have hlog := ref_cube_concentric_log_bound_w8g4 E M_bd hMbd k w hw100 C_ext hCext_pos d rfl h2δ
      (hmix k d hk_ext hd_ge h2δ) hw1_nat hqδ hmid0 hsmall0
    let ε : ℝ := 16 * (p : ℝ) * (q : ℝ) * (2 * M_bd * η)
    have hε_nn : 0 ≤ ε := by positivity
    have hε_le_poly : ε ≤ 768 * M_bd * C_ext * ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) := by
      dsimp only [ε, η, δ]; rw [hexp_eq]
      have hpq : (p : ℝ) * (q : ℝ) ≤ (w : ℝ) ^ 3 * (6 * (w : ℝ) ^ 2) :=
        mul_le_mul hp_le hq_le (Nat.cast_nonneg q) (by positivity)
      have hfac : 0 ≤ 128 * M_bd * C_ext * Real.exp (-(E.ν / 40) * (w : ℝ)) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hpq hfac
      linarith
    have hε1 : ε ≤ 1 := by
      have hrest : 0 ≤ (96 * M_bd * C_ext + 2 * C_ext) *
          ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) := by positivity
      dsimp only [K_tot] at hsm_lt
      linarith
    let fA0 : SpinConfig A0 → ℝ := fun i =>
      f_G (fun u => if hu : u ∈ refA r_A r_B then i ⟨emb0 u, Finset.mem_image_of_mem emb0 hu⟩ else false)
    have hfA0_bd : ∀ i, |fA0 i| ≤ normInf G := fun i => hfG_bd _
    have hfA0_eq : ∀ σ : SpinConfig (TorusBox w w w R),
        f_G (fun u => σ (emb0 u)) = fA0 (fun v => σ v.1) := fun σ =>
      hfG_loc _ _ fun u hu => by
        have hmem : u ∈ refA r_A r_B := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
        simp only [hmem, ↓reduceDIte]
    have hfun : (fun σ : SpinConfig (TorusBox w w w R) => f_G (fun u => σ (emb0 u))) =
        (fun σ => fA0 (fun v => σ v.1)) := funext hfA0_eq
    let g_ref : ℝ := M0.expect (fun σ => f_G (fun u => σ (emb0 u)))
    have h53 : ∀ j : SpinConfig B0,
        |M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) - g_ref| ≤
          (Real.exp ε - 1) * normInf G := fun j => by
      dsimp only [g_ref]
      rw [hfun]
      exact finite_ising_condExpect_log_bound_w8g4 M0 A0 B0 hA0_disj_B0 ε (normInf G)
        hε_nn (normInf_nonneg G) hlog fA0 hfA0_bd j
    have hpair := three_avg_diffs_le_w8g4
      (fun j => M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))))
      g_ref ((Real.exp ε - 1) * normInf G) (expCyl k w G) (expCube k w G) (expBulk k G) h53
      lam_cyl lam_cube lam_bulk hlcyl_nn hlcyl_sum hcyl_eq hlcube_nn hlcube_sum hcube_eq
      hlbulk_nn hlbulk_sum hbulk_eq
    have hexp_sub := exp_sub_one_le_two_mul_w8g4 hε_nn hε1
    have h2exp_le : 2 * ((Real.exp ε - 1) * normInf G) ≤
        C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40) * normInf G := by
      have hstep1 : 2 * (Real.exp ε - 1) ≤ 4 * ε := by linarith only [hexp_sub]
      have hstep2 : 4 * ε ≤ C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40) := by
        dsimp only [C_patch]; rw [hexp_eq2]; linarith only [hε_le_poly]
      calc 2 * ((Real.exp ε - 1) * normInf G)
          = (2 * (Real.exp ε - 1)) * normInf G := by ring
        _ ≤ (4 * ε) * normInf G := mul_le_mul_of_nonneg_right hstep1 (normInf_nonneg G)
        _ ≤ (C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40)) * normInf G :=
            mul_le_mul_of_nonneg_right hstep2 (normInf_nonneg G)
    exact ⟨le_trans hpair.1 h2exp_le, le_trans hpair.2 h2exp_le⟩
  let S : CylinderBulkCompareSystem reg seq :=
    { Obs := Obs
      normInf := normInf
      normInf_nonneg := normInf_nonneg
      AdmissibleSpan := AdmissibleSpan
      expCyl := expCyl
      expCube := expCube
      expBulk := expBulk
      ν := E.ν
      hν := hν_pos
      C_patch := C_patch
      C_patch_pos := hCpatch_pos
      k0 := k0
      w0 := w0
      patch_avg_bound_cyl := fun k w hk hw G hG => (hboth k w hk hw G hG).1
      patch_avg_bound_cube := fun k w hk hw G hG => (hboth k w hk hw G hG).2 }
  exact ⟨⟨C_patch, k0, w0, hCpatch_pos,
      fun k w hk hw G hG => (hboth k w hk hw G hG).1,
      fun k w hk hw G hG => (hboth k w hk hw G hG).2⟩,
    cylinder_bulk_comparison_proof S⟩

end IsingStableParticles.Proofs
