-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.Wave2Defs

@[expose] public section

namespace IsingStableParticles

open scoped BigOperators

/-! ### Shared definitions: Pinned-prefix Ising models, prefix restrictions, and canonical `TorusBox` model -/

/-- Conditioning a finite ferromagnetic Ising model `M` on a pinned prefix `σ_C = τ` represented
as a ferromagnetic `FiniteIsingModel V` on the same vertex type `V`: zeroes all couplings incident
to `C` and fields on `C`, and adds `∑_{z ∈ C} M.J x z * spinVal (τ z)` to every free site `x ∉ C`.
Its law on the sites outside `C` is the conditional one. The spins in `C` are free in it. -/
def pinnedPrefixModel {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (C : Finset V) (τ : SpinConfig C) : FiniteIsingModel V where
  J := fun x y => if x ∈ C ∨ y ∈ C then 0 else M.J x y
  J_symm := fun x y => by
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [hx, hy, M.J_symm x y]
  J_nonneg := fun x y => by
    split_ifs
    · exact le_rfl
    · exact M.J_nonneg x y
  J_diag := fun x => by
    split_ifs
    · rfl
    · exact M.J_diag x
  h := fun x => if x ∈ C then 0 else M.h x + ∑ z ∈ C.attach, M.J x z.1 * spinVal (τ z)

/-- Overwrite a configuration `σ : SpinConfig V` on `C` with `τ : SpinConfig C`. -/
def overwriteOn {V : Type*} [DecidableEq V] (C : Finset V) (τ : SpinConfig C)
    (σ : SpinConfig V) : SpinConfig V :=
  fun v => if hv : v ∈ C then τ ⟨v, hv⟩ else σ v

/-- Prefix union `⋃_{k < m} A_pat k` of the first `m` patches in a finite partition `A_pat : Fin p → Finset V`. -/
def prefixSubset {V : Type*} [DecidableEq V] {p : ℕ}
    (A_pat : Fin p → Finset V) (m : ℕ) : Finset V :=
  (Finset.univ.filter (fun k : Fin p => k.1 < m)).biUnion A_pat

/-- Membership of any site in `prefixSubset A_pat m` inside `A = Finset.univ.biUnion A_pat`. -/
lemma mem_of_mem_prefixSubset {V : Type*} [DecidableEq V] {p : ℕ}
    {A : Finset V} {A_pat : Fin p → Finset V} (hA_union : Finset.univ.biUnion A_pat = A)
    {m : ℕ} {v : V} (hv : v ∈ prefixSubset A_pat m) : v ∈ A := by
  rw [← hA_union]
  simp only [prefixSubset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  obtain ⟨k, _, hvk⟩ := hv
  exact ⟨k, hvk⟩

/-- Restriction of `i : SpinConfig A` to `prefixSubset A_pat m` (named def avoiding generated proof constants). -/
def restrictToPrefix {V : Type*} [DecidableEq V] {p : ℕ}
    {A : Finset V} (A_pat : Fin p → Finset V) (hA_union : Finset.univ.biUnion A_pat = A)
    (i : SpinConfig A) (m : ℕ) : SpinConfig (prefixSubset A_pat m) :=
  fun v => i ⟨v.1, mem_of_mem_prefixSubset hA_union v.2⟩

/-- Restriction of `i : SpinConfig A` to a single patch `A_pat a` (named def avoiding generated proof constants). -/
def restrictToPatch {V : Type*} [DecidableEq V] {p : ℕ}
    {A : Finset V} (A_pat : Fin p → Finset V) (hA_union : Finset.univ.biUnion A_pat = A)
    (i : SpinConfig A) (a : Fin p) : SpinConfig (A_pat a) :=
  fun v => i ⟨v.1, by rw [← hA_union]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, v.2⟩⟩

/-- Event probability `P_M(σ_A ∈ Af, σ_B ∈ Df)` summed directly from `M.jointMarginalProb`. -/
noncomputable def FiniteIsingModel.jointEventProb {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (A B : Finset V)
    (Af : Finset (SpinConfig A)) (Df : Finset (SpinConfig B)) : ℝ :=
  ∑ i ∈ Af, ∑ j ∈ Df, M.jointMarginalProb A B i j

/-- Named lemma certifying `1 ≠ 0` in `ZMod (w * R)` when `1 ≤ w` and `3 ≤ R`. -/
lemma zmod_one_ne_zero_of_ge {w R : ℕ} (hw : 1 ≤ w) (hR : 3 ≤ R)
    [NeZero (w * R)] : (1 : ZMod (w * R)) ≠ 0 := by
  intro heq
  have hne : w * R ≠ 1 := by nlinarith
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_one'' hne, ZMod.val_zero] at hval
  omega

/-- Canonical nearest-neighbor ferromagnetic `FiniteIsingModel` on `TorusBox w1 w2 t R`
(`w₁, w₂, t ≥ 1`, `R ≥ 3`, `β ≥ 0`). -/
def torusBoxModel (w1 w2 t R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R)
    [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)] (β h : ℝ) (hβ : 0 ≤ β) :
    FiniteIsingModel (TorusBox w1 w2 t R) where
  J := fun x y =>
    (if y = (x.1 + 1, x.2.1, x.2.2) then β else 0) +
    (if x = (y.1 + 1, y.2.1, y.2.2) then β else 0) +
    (if y = (x.1, x.2.1 + 1, x.2.2) then β else 0) +
    (if x = (y.1, y.2.1 + 1, y.2.2) then β else 0) +
    (if y = (x.1, x.2.1, x.2.2 + 1) then β else 0) +
    (if x = (y.1, y.2.1, y.2.2 + 1) then β else 0)
  J_symm := fun _ _ => by ring
  J_nonneg := fun _ _ => by positivity
  J_diag := fun x => by
    have h1 := zmod_one_ne_zero_of_ge hw1 hR
    have h2 := zmod_one_ne_zero_of_ge hw2 hR
    have h3 := zmod_one_ne_zero_of_ge ht hR
    have hne1 : x ≠ (x.1 + 1, x.2.1, x.2.2) := fun heq =>
      h1 (by have := congrArg Prod.fst heq; have := sub_eq_zero.mpr this.symm; simpa using this)
    have hne2 : x ≠ (x.1, x.2.1 + 1, x.2.2) := fun heq =>
      h2 (by have := congrArg (fun p : TorusBox w1 w2 t R => p.2.1) heq; have := sub_eq_zero.mpr this.symm; simpa using this)
    have hne3 : x ≠ (x.1, x.2.1, x.2.2 + 1) := fun heq =>
      h3 (by have := congrArg (fun p : TorusBox w1 w2 t R => p.2.2) heq; have := sub_eq_zero.mpr this.symm; simpa using this)
    simp [hne1, hne2, hne3]
  h := fun _ => h

/-- Spatial row `0` inside `TorusBox w1 w2 t R`. -/
def torusBoxRow0 (w1 w2 t R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)] :
    Finset (TorusBox w1 w2 t R) :=
  Finset.univ.filter (fun x => x.2.2 = 0)

/-- Spatial row `n` inside `TorusBox w1 w2 t R`. -/
def torusBoxRowAt (w1 w2 t R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)] (n : ℕ) :
    Finset (TorusBox w1 w2 t R) :=
  Finset.univ.filter (fun x => x.2.2 = (n : ZMod (t * R)))

/-- Open interior time-arc `{x | x.2.2.val < m₁ ∨ m₂ < x.2.2.val}` around `torusBoxRow0`
between the two midpoint time slices `m₁ = n / 2` and `m₂ = n + (t * R - n) / 2`. -/
def torusBoxIntArc (w1 w2 t R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)] (n : ℕ) :
    Finset (TorusBox w1 w2 t R) :=
  let m1 : ℕ := n / 2
  let m2 : ℕ := n + (t * R - n) / 2
  Finset.univ.filter (fun x => x.2.2.val < m1 ∨ m2 < x.2.2.val)

/-- Union of the two midpoint separating time layers `{x | x.2.2.val = m₁ ∨ x.2.2.val = m₂}`
for rows `0` and `n` on `TorusBox w1 w2 t R`. -/
def torusBoxMidLayers (w1 w2 t R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)] (n : ℕ) :
    Finset (TorusBox w1 w2 t R) :=
  let m1 : ℕ := n / 2
  let m2 : ℕ := n + (t * R - n) / 2
  Finset.univ.filter (fun x => x.2.2.val = m1 ∨ x.2.2.val = m2)

end IsingStableParticles
