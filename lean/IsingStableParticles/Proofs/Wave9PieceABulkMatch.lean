-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-!
# bulk-match bridge: concrete `ℤ³` bulk match to the free-cube conditional expectation

This module works directly on the spin space `(ℤ × ℤ × ℤ) → Bool` with its product measurable
space. The only law input is the Gibbs law (I1) of a probability measure `μ`: on one cube
`Q_r(x)`, every boundary assignment on the faces has positive probability, and given it, events in
the open cube have the conditional probabilities of the free cube model with coupling `β` at
lattice distance one and uniform field `h`.

* `PieceA.cubePts`, `PieceA.cubeFaces`, `PieceA.cubeInt`: closed cube, its faces, its open interior.
* `PieceA.freeCubeModel`: the non-periodic nearest-neighbor model on the closed cube.
* `PieceA.cubeEquiv`: the canonical bijection with
 `Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1)`, with `PieceA.cubeEquiv_dist`, `PieceA.freeCubeModel_J_eq`, `PieceA.mem_cubeFaces_iff` and
 `PieceA.mem_cubeInt_iff` carrying lattice distance, coupling, faces and interior.
* `PieceA.EventB_Z3`, `PieceA.FinCylU_Z3`: the near and far event classes.
* `sec4_z3_bulk_match_and_gibbs_cylinder_average_proof`: the three-clause theorem.
-/

namespace PieceA

/-! ### Cubes, faces, interiors -/

/-- Closed `ℓ∞`-cube `Q_r(x)` in `ℤ³`. -/
def cubePts (x : ℤ × ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ)) ×ˢ
    Finset.Icc (x.2.1 - (r : ℤ)) (x.2.1 + (r : ℤ)) ×ˢ
      Finset.Icc (x.2.2 - (r : ℤ)) (x.2.2 + (r : ℤ))

/-- The faces of `Q_r(x)`: points of the closed cube at `ℓ∞`-distance exactly `r` from `x`. -/
def cubeFaces (x : ℤ × ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (cubePts x r).filter (fun y =>
    |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))

/-- The open cube: points of `Q_r(x)` at `ℓ∞`-distance strictly less than `r` from `x`. -/
def cubeInt (x : ℤ × ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (cubePts x r).filter (fun y =>
    |y.1 - x.1| < (r : ℤ) ∧ |y.2.1 - x.2.1| < (r : ℤ) ∧ |y.2.2 - x.2.2| < (r : ℤ))

/-- The faces of `Q_r(x)` as a set of vertices of the closed cube. -/
def cubeFaces_sub (x : ℤ × ℤ × ℤ) (r : ℕ) : Finset ↥(cubePts x r) :=
  Finset.univ.filter (fun v => v.1 ∈ cubeFaces x r)

/-- A boundary assignment on the faces, read on the faces as vertices of the closed cube. -/
def facePin (x : ℤ × ℤ × ℤ) (r : ℕ) (b : SpinConfig ↥(cubeFaces x r)) :
    SpinConfig ↥(cubeFaces_sub x r) :=
  fun v => b ⟨v.1.1, (Finset.mem_filter.mp v.2).2⟩

/-- Restriction of a configuration of the closed cube to the open cube. -/
def intRestrict (x : ℤ × ℤ × ℤ) (r : ℕ) (τ : SpinConfig ↥(cubePts x r)) :
    SpinConfig ↥(cubeInt x r) :=
  fun v => τ ⟨v.1, Finset.mem_of_mem_filter v.1 v.2⟩

/-- Free (non-periodic) nearest-neighbor Ising model on `Q_r(x)`: coupling `β` exactly at lattice
distance one, and uniform field `h`. -/
def freeCubeModel (x : ℤ × ℤ × ℤ) (r : ℕ) (β h : ℝ) (hβ : 0 ≤ β) :
    FiniteIsingModel ↥(cubePts x r) where
  J := fun u v =>
    if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1 then β else 0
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
        ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans (ite_eq_right zero_ne_one)
  h := fun _ => h

/-- Events determined by the spins in the closed cube `Q_R(x)`. -/
def EventB_Z3 (R : ℕ) (x : ℤ × ℤ × ℤ) : Set (Set ((ℤ × ℤ × ℤ) → Bool)) :=
  {A | ∃ Af : Finset (SpinConfig ↥(cubePts x R)),
    A = {σ | (fun v : ↥(cubePts x R) => σ v.1) ∈ Af}}

/-- Events determined by finitely many spins at Euclidean distance at least `d * R` from `x`. -/
def FinCylU_Z3 (R : ℕ) (d : ℝ) (x : ℤ × ℤ × ℤ) : Set (Set ((ℤ × ℤ × ℤ) → Bool)) :=
  {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
    (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤
      ((y.1 - x.1 : ℤ) : ℝ) ^ 2 + ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
    D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}

/-- The Gibbs law (I1) for `μ` on the single cube `Q_r(x)` at parameters `(β, h)`. -/
def GibbsOnCube (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    (β h : ℝ) (hβ : 0 ≤ β) (x : ℤ × ℤ × ℤ) (r : ℕ) : Prop :=
  ∀ (b : SpinConfig ↥(cubeFaces x r)) (E_set : Finset (SpinConfig ↥(cubeInt x r))),
    0 < (μ {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal ∧
    (μ ({σ | (fun v : ↥(cubeInt x r) => σ v.1) ∈ E_set} ∩
        {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v})).toReal /
      (μ {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal =
    (freeCubeModel x r β h hβ).condExpect (cubeFaces_sub x r) (facePin x r b)
      (fun τ => if intRestrict x r τ ∈ E_set then 1 else 0)

lemma mem_cubePts {x y : ℤ × ℤ × ℤ} {r : ℕ} :
    y ∈ cubePts x r ↔ |y.1 - x.1| ≤ (r : ℤ) ∧ |y.2.1 - x.2.1| ≤ (r : ℤ) ∧
      |y.2.2 - x.2.2| ≤ (r : ℤ) := by
  simp only [cubePts, Finset.mem_product, Finset.mem_Icc, abs_le]
  constructor <;> intro hh <;> omega

lemma cubeInt_disjoint_faces {x y : ℤ × ℤ × ℤ} {r : ℕ} (hy : y ∈ cubeInt x r) :
    y ∉ cubeFaces x r := by
  intro hf
  have hi := (Finset.mem_filter.mp hy).2
  rcases (Finset.mem_filter.mp hf).2 with hh | hh | hh
  · exact absurd hh hi.1.ne
  · exact absurd hh hi.2.1.ne
  · exact absurd hh hi.2.2.ne

/-- The closed cube is the disjoint union of the open cube and the faces. -/
lemma mem_cubePts_iff_int_or_faces {x y : ℤ × ℤ × ℤ} {r : ℕ} :
    y ∈ cubePts x r ↔ y ∈ cubeInt x r ∨ y ∈ cubeFaces x r := by
  constructor
  · intro hy
    have hh := mem_cubePts.mp hy
    by_cases hf : y ∈ cubeFaces x r
    · exact Or.inr hf
    · refine Or.inl (Finset.mem_filter.mpr ⟨hy, ?_⟩)
      have hn : ¬ (|y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ)) :=
        fun hc => hf (Finset.mem_filter.mpr ⟨hy, hc⟩)
      rw [not_or, not_or] at hn
      exact ⟨lt_of_le_of_ne hh.1 hn.1, lt_of_le_of_ne hh.2.1 hn.2.1, lt_of_le_of_ne hh.2.2 hn.2.2⟩
  · rintro (hy | hy) <;> exact Finset.mem_of_mem_filter y hy

/-! ### The canonical bijection with the `Fin (2 * r + 1)` cube -/

/-- A coordinate within distance `r` of `a`, shifted by `r - a`, is less than `2 * r + 1`. -/
lemma coord_lt {a y : ℤ} {r : ℕ} (hy : |y - a| ≤ (r : ℤ)) : (y - a + r).toNat < 2 * r + 1 := by
  have hh := abs_le.mp hy
  omega

/-- Canonical bijection `Q_r(x) ≃ Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1)`,
`y ↦ y - x + (r, r, r)`. -/
def cubeEquiv (x : ℤ × ℤ × ℤ) (r : ℕ) :
    ↥(cubePts x r) ≃ Fin (2 * r + 1) × Fin (2 * r + 1) × Fin (2 * r + 1) where
  toFun := fun y =>
    (⟨(y.1.1 - x.1 + r).toNat, coord_lt (mem_cubePts.mp y.2).1⟩,
     ⟨(y.1.2.1 - x.2.1 + r).toNat, coord_lt (mem_cubePts.mp y.2).2.1⟩,
     ⟨(y.1.2.2 - x.2.2 + r).toNat, coord_lt (mem_cubePts.mp y.2).2.2⟩)
  invFun := fun u =>
    ⟨(x.1 + (u.1.1 : ℤ) - r, x.2.1 + (u.2.1.1 : ℤ) - r, x.2.2 + (u.2.2.1 : ℤ) - r), by
      have h1 := u.1.2
      have h2 := u.2.1.2
      have h3 := u.2.2.2
      rw [mem_cubePts]
      simp only [abs_le]
      omega⟩
  left_inv := fun y => by
    have hy := mem_cubePts.mp y.2
    simp only [abs_le] at hy
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    all_goals
      dsimp only
      omega
  right_inv := fun u => by
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    all_goals
      dsimp only
      omega

lemma cubeEquiv_coord (x : ℤ × ℤ × ℤ) (r : ℕ) (y : ↥(cubePts x r)) :
    ((cubeEquiv x r y).1.1 : ℤ) = y.1.1 - x.1 + r ∧
    ((cubeEquiv x r y).2.1.1 : ℤ) = y.1.2.1 - x.2.1 + r ∧
    ((cubeEquiv x r y).2.2.1 : ℤ) = y.1.2.2 - x.2.2 + r := by
  have hy := mem_cubePts.mp y.2
  simp only [abs_le] at hy
  refine ⟨Int.toNat_of_nonneg ?_, Int.toNat_of_nonneg ?_, Int.toNat_of_nonneg ?_⟩ <;> omega

/-- `cubeEquiv` preserves the lattice distance, with the target distance in the form used for the
`Fin (2 * r + 1)` free cube. -/
lemma cubeEquiv_dist (x : ℤ × ℤ × ℤ) (r : ℕ) (u v : ↥(cubePts x r)) :
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    ((distNat (cubeEquiv x r u).1.1 (cubeEquiv x r v).1.1 +
      distNat (cubeEquiv x r u).2.1.1 (cubeEquiv x r v).2.1.1 +
      distNat (cubeEquiv x r u).2.2.1 (cubeEquiv x r v).2.2.1 : ℕ) : ℤ) =
    |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| := by
  intro distNat
  have hd : ∀ m n : ℕ, ((distNat m n : ℕ) : ℤ) = |(m : ℤ) - (n : ℤ)| := by
    intro m n
    dsimp only [distNat]
    split_ifs with hle
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_neg (by omega)]
      omega
  obtain ⟨hu1, hu2, hu3⟩ := cubeEquiv_coord x r u
  obtain ⟨hv1, hv2, hv3⟩ := cubeEquiv_coord x r v
  rw [Nat.cast_add, Nat.cast_add, hd, hd, hd, hu1, hu2, hu3, hv1, hv2, hv3]
  congr 1
  · congr 1 <;> congr 1 <;> ring
  · congr 1
    ring

/-- The coupling of `freeCubeModel`, read through `cubeEquiv`, is `β` exactly at distance one on the
`Fin (2 * r + 1)` cube. -/
lemma freeCubeModel_J_eq (x : ℤ × ℤ × ℤ) (r : ℕ) (β h : ℝ) (hβ : 0 ≤ β) (u v : ↥(cubePts x r)) :
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    (freeCubeModel x r β h hβ).J u v =
      if distNat (cubeEquiv x r u).1.1 (cubeEquiv x r v).1.1 +
        distNat (cubeEquiv x r u).2.1.1 (cubeEquiv x r v).2.1.1 +
        distNat (cubeEquiv x r u).2.2.1 (cubeEquiv x r v).2.2.1 = 1 then β else 0 := by
  intro distNat
  have hd := cubeEquiv_dist x r u v
  refine if_congr ?_ rfl rfl
  rw [← hd]
  exact Nat.cast_eq_one

/-- Faces correspond to the points with some coordinate `0` or `2 * r`. -/
lemma mem_cubeFaces_iff (x : ℤ × ℤ × ℤ) (r : ℕ) (y : ↥(cubePts x r)) :
    y.1 ∈ cubeFaces x r ↔
      ((cubeEquiv x r y).1.1 = 0 ∨ (cubeEquiv x r y).1.1 = 2 * r ∨
       (cubeEquiv x r y).2.1.1 = 0 ∨ (cubeEquiv x r y).2.1.1 = 2 * r ∨
       (cubeEquiv x r y).2.2.1 = 0 ∨ (cubeEquiv x r y).2.2.1 = 2 * r) := by
  obtain ⟨h1, h2, h3⟩ := cubeEquiv_coord x r y
  have hr : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
  rw [cubeFaces, Finset.mem_filter, and_iff_right y.2, abs_eq hr, abs_eq hr, abs_eq hr]
  omega

/-- The open cube corresponds to the points with all coordinates strictly between `0` and
`2 * r`. -/
lemma mem_cubeInt_iff (x : ℤ × ℤ × ℤ) (r : ℕ) (y : ↥(cubePts x r)) :
    y.1 ∈ cubeInt x r ↔
      (0 < (cubeEquiv x r y).1.1 ∧ (cubeEquiv x r y).1.1 < 2 * r ∧
       0 < (cubeEquiv x r y).2.1.1 ∧ (cubeEquiv x r y).2.1.1 < 2 * r ∧
       0 < (cubeEquiv x r y).2.2.1 ∧ (cubeEquiv x r y).2.2.1 < 2 * r) := by
  obtain ⟨h1, h2, h3⟩ := cubeEquiv_coord x r y
  rw [cubeInt, Finset.mem_filter, and_iff_right y.2, abs_lt, abs_lt, abs_lt]
  omega

/-! ### Measurability and the set algebra of far events -/

/-- An event determined by finitely many spins is measurable for the product measurable space. -/
lemma measurableSet_cyl (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)) :
    MeasurableSet {σ : (ℤ × ℤ × ℤ) → Bool | (fun v : ↥U => σ v.1) ∈ Df} := by
  have hm : Measurable (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥U) => σ v.1) :=
    Measurable.of_eval fun v => measurable_pi_apply v.1
  exact hm Df.measurableSet

lemma measurableSet_pin (U : Finset (ℤ × ℤ × ℤ)) (u : SpinConfig ↥U) :
    MeasurableSet {σ : (ℤ × ℤ × ℤ) → Bool | ∀ v : ↥U, σ v.1 = u v} := by
  have hs : {σ : (ℤ × ℤ × ℤ) → Bool | ∀ v : ↥U, σ v.1 = u v} =
      {σ | (fun v : ↥U => σ v.1) ∈ ({u} : Finset (SpinConfig ↥U))} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, funext_iff]
  rw [hs]
  exact measurableSet_cyl U {u}

lemma eventB_measurable {R : ℕ} {x : ℤ × ℤ × ℤ} {A : Set ((ℤ × ℤ × ℤ) → Bool)}
    (hA : A ∈ EventB_Z3 R x) : MeasurableSet A := by
  obtain ⟨Af, rfl⟩ := hA
  exact measurableSet_cyl _ Af

lemma finCylU_measurable {R : ℕ} {d : ℝ} {x : ℤ × ℤ × ℤ} {D : Set ((ℤ × ℤ × ℤ) → Bool)}
    (hD : D ∈ FinCylU_Z3 R d x) : MeasurableSet D := by
  obtain ⟨U, Df, _, rfl⟩ := hD
  exact measurableSet_cyl U Df

lemma finCylU_isSetAlgebra (R : ℕ) (d : ℝ) (x : ℤ × ℤ × ℤ) :
    IsSetAlgebra (FinCylU_Z3 R d x) where
  empty_mem := by
    refine ⟨∅, ∅, fun y hy => absurd hy (Finset.notMem_empty y), ?_⟩
    ext σ
    simp
  compl_mem := by
    rintro s ⟨U, Df, hU, rfl⟩
    refine ⟨U, Dfᶜ, hU, ?_⟩
    ext σ
    simp
  inter_mem := by
    rintro s ⟨U₁, Df₁, hU₁, rfl⟩ t ⟨U₂, Df₂, hU₂, rfl⟩
    refine ⟨U₁ ∪ U₂, Finset.univ.filter (fun s : SpinConfig ↥(U₁ ∪ U₂) =>
      (fun v : ↥U₁ => s ⟨v.1, Finset.mem_union_left U₂ v.2⟩) ∈ Df₁ ∧
      (fun v : ↥U₂ => s ⟨v.1, Finset.mem_union_right U₁ v.2⟩) ∈ Df₂), ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact hU₁ y hy
      · exact hU₂ y hy
    · ext σ
      simp

/-! ### Finite conditional expectations -/

section FiniteModel

variable {V : Type*} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)

lemma sum_weight_pin_pos (S : Finset V) (τ : SpinConfig S) :
    0 < ∑ σ ∈ pinConfigs S τ, M.weight σ := by
  refine Finset.sum_pos (fun σ _ => Real.exp_pos _)
    ⟨fun v => if hv : v ∈ S then τ ⟨v, hv⟩ else true, ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩
  simp

lemma condExpect_sum {ι : Type*} (S : Finset V) (τ : SpinConfig S) (s : Finset ι)
    (c : ι → ℝ) (g : ι → SpinConfig V → ℝ) :
    M.condExpect S τ (fun σ => ∑ i ∈ s, c i * g i σ) = ∑ i ∈ s, c i * M.condExpect S τ (g i) := by
  unfold FiniteIsingModel.condExpect
  simp only [Finset.mul_sum, mul_div_assoc', ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

lemma condExpect_indicator_pos (S : Finset V) (τ : SpinConfig S) (p : SpinConfig V → Prop)
    [DecidablePred p] (hp : ∃ σ : SpinConfig V, (∀ v : S, σ v.1 = τ v) ∧ p σ) :
    0 < M.condExpect S τ (fun σ => if p σ then 1 else 0) := by
  obtain ⟨σ₀, hσ₀, hpσ₀⟩ := hp
  refine div_pos ?_ (sum_weight_pin_pos M S τ)
  refine Finset.sum_pos' (fun σ _ => ?_) ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀⟩, ?_⟩
  · exact mul_nonneg (Real.exp_pos _).le (ite_nonneg zero_le_one le_rfl)
  · dsimp only
    rw [ite_eq_left hpσ₀, mul_one]
    exact Real.exp_pos _

end FiniteModel

/-! ### Bulk match -/

/-- Every face point is at Euclidean distance at least `r ≥ d * R` from the center. -/
lemma faces_far {x y : ℤ × ℤ × ℤ} {r R : ℕ} {d : ℝ} (hd0 : 0 ≤ d) (hdr : d * (R : ℝ) ≤ (r : ℝ))
    (hy : y ∈ cubeFaces x r) :
    (d * (R : ℝ)) ^ 2 ≤
      ((y.1 - x.1 : ℤ) : ℝ) ^ 2 + ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 +
        ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2 := by
  have h1 : (d * (R : ℝ)) ^ 2 ≤ (r : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hd0 (Nat.cast_nonneg R)) hdr 2
  have hsq : ∀ z : ℤ, |z| = (r : ℤ) → ((z : ℤ) : ℝ) ^ 2 = (r : ℝ) ^ 2 := by
    intro z hz
    have hz' : |(z : ℝ)| = (r : ℝ) := by exact_mod_cast hz
    rw [← sq_abs, hz']
  have p1 := sq_nonneg ((y.1 - x.1 : ℤ) : ℝ)
  have p2 := sq_nonneg ((y.2.1 - x.2.1 : ℤ) : ℝ)
  have p3 := sq_nonneg ((y.2.2 - x.2.2 : ℤ) : ℝ)
  rcases (Finset.mem_filter.mp hy).2 with hh | hh | hh
  · have := hsq _ hh
    linarith
  · have := hsq _ hh
    linarith
  · have := hsq _ hh
    linarith

/-- A pinned event on `U ⊆ Q_R(x)` is a near event. -/
lemma pin_mem_eventB {x : ℤ × ℤ × ℤ} {R : ℕ} {U : Finset (ℤ × ℤ × ℤ)} (hU : U ⊆ cubePts x R)
    (u : SpinConfig ↥U) :
    {σ : (ℤ × ℤ × ℤ) → Bool | ∀ v : ↥U, σ v.1 = u v} ∈ EventB_Z3 R x := by
  refine ⟨Finset.univ.filter (fun s : SpinConfig ↥(cubePts x R) =>
    ∀ v : ↥U, s ⟨v.1, hU v.2⟩ = u v), ?_⟩
  ext σ
  simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A boundary assignment on the faces of `Q_r(x)` is a far event when `d * R ≤ r`. -/
lemma faces_mem_finCylU {x : ℤ × ℤ × ℤ} {r R : ℕ} {d : ℝ} (hd0 : 0 ≤ d)
    (hdr : d * (R : ℝ) ≤ (r : ℝ)) (b : SpinConfig ↥(cubeFaces x r)) :
    {σ : (ℤ × ℤ × ℤ) → Bool | ∀ v : ↥(cubeFaces x r), σ v.1 = b v} ∈ FinCylU_Z3 R d x := by
  refine ⟨cubeFaces x r, {b}, fun y hy => faces_far hd0 hdr hy, ?_⟩
  ext σ
  simp only [Set.mem_ofPred_eq, Finset.mem_singleton, funext_iff]

/-- There is a configuration of the closed cube with the prescribed face spins and the prescribed
spins on a subset `U` of the open cube. -/
lemma exists_glue {x : ℤ × ℤ × ℤ} {r : ℕ} {U : Finset (ℤ × ℤ × ℤ)} (hU : U ⊆ cubeInt x r)
    (u : SpinConfig ↥U) (b : SpinConfig ↥(cubeFaces x r)) :
    ∃ τ : SpinConfig ↥(cubePts x r),
      (∀ v : ↥(cubeFaces_sub x r), τ v.1 = facePin x r b v) ∧
      ∀ v : ↥U, τ ⟨v.1, Finset.mem_of_mem_filter v.1 (hU v.2)⟩ = u v := by
  refine ⟨fun y => if hf : y.1 ∈ cubeFaces x r then b ⟨y.1, hf⟩
    else if hy : y.1 ∈ U then u ⟨y.1, hy⟩ else true, fun v => ?_, fun v => ?_⟩
  · exact dite_eq_left (Finset.mem_filter.mp v.2).2
  · exact (dite_eq_right (cubeInt_disjoint_faces (hU v.2))).trans (dite_eq_left v.2)

theorem bulk_match (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure μ] {β h : ℝ} {hβ : 0 ≤ β} {x : ℤ × ℤ × ℤ} {r : ℕ}
    (hG : GibbsOnCube μ β h hβ x r) {U : Finset (ℤ × ℤ × ℤ)} (hU : U ⊆ cubeInt x r)
    (u : SpinConfig ↥U) (b : SpinConfig ↥(cubeFaces x r)) :
    0 < (μ {σ | ∀ v : ↥U, σ v.1 = u v}).toReal ∧
    0 < (μ {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal ∧
    0 < (μ ({σ | ∀ v : ↥U, σ v.1 = u v} ∩
      {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v})).toReal ∧
    (μ ({σ | ∀ v : ↥U, σ v.1 = u v} ∩ {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v})).toReal /
      (μ {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal =
    (freeCubeModel x r β h hβ).condExpect (cubeFaces_sub x r) (facePin x r b)
      (fun τ => if ∀ v : ↥U, τ ⟨v.1, Finset.mem_of_mem_filter v.1 (hU v.2)⟩ = u v
        then 1 else 0) := by
  obtain ⟨hD, hratio⟩ := hG b (Finset.univ.filter (fun s : SpinConfig ↥(cubeInt x r) =>
    ∀ v : ↥U, s ⟨v.1, hU v.2⟩ = u v))
  simp only [intRestrict, Finset.mem_filter, Finset.mem_univ, true_and] at hratio
  have hc := condExpect_indicator_pos (freeCubeModel x r β h hβ) (cubeFaces_sub x r)
    (facePin x r b)
    (fun τ => ∀ v : ↥U, τ ⟨v.1, Finset.mem_of_mem_filter v.1 (hU v.2)⟩ = u v)
    (exists_glue hU u b)
  rw [← hratio] at hc
  have hAD := (div_pos_iff_of_pos_right hD).mp hc
  refine ⟨lt_of_lt_of_le hAD ?_, hD, hAD, hratio⟩
  exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ _)
    (MeasureTheory.measure_mono Set.inter_subset_left)

/-! ### Boundary-average identity -/

/-- Splitting an event by the finitely many boundary assignments. -/
lemma measure_eq_sum_faces (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure μ] (F : Finset (ℤ × ℤ × ℤ))
    {A : Set ((ℤ × ℤ × ℤ) → Bool)} (hA : MeasurableSet A) :
    (μ A).toReal = ∑ b : SpinConfig ↥F, (μ (A ∩ {σ | ∀ v : ↥F, σ v.1 = b v})).toReal := by
  have hun : A = ⋃ b ∈ (Finset.univ : Finset (SpinConfig ↥F)),
      (A ∩ {σ | ∀ v : ↥F, σ v.1 = b v}) := by
    ext σ
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun hσ => ⟨fun v => σ v.1, hσ, fun _ => rfl⟩, fun ⟨_, hσ, _⟩ => hσ⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (SpinConfig ↥F)))
      (fun b : SpinConfig ↥F => A ∩ {σ | ∀ v : ↥F, σ v.1 = b v}) := by
    intro b₁ _ b₂ _ hne
    refine Set.disjoint_left.mpr fun σ h1 h2 => hne (funext fun v => ?_)
    exact (h1.2 v).symm.trans (h2.2 v)
  conv_lhs => rw [hun]
  rw [MeasureTheory.measure_biUnion_finset hdisj
    (fun b _ => hA.inter (measurableSet_pin F b))]
  exact ENNReal.toReal_sum fun b _ => MeasureTheory.measure_ne_top μ _

theorem gibbs_boundary_average (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure μ] {β h : ℝ} {hβ : 0 ≤ β} {x : ℤ × ℤ × ℤ} {r : ℕ}
    (hG : GibbsOnCube μ β h hβ x r) (f : SpinConfig ↥(cubeInt x r) → ℝ) :
    (∑ τ_int : SpinConfig ↥(cubeInt x r),
      (μ {σ | ∀ v : ↥(cubeInt x r), σ v.1 = τ_int v}).toReal * f τ_int) =
    ∑ b : SpinConfig ↥(cubeFaces x r),
      (μ {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal *
        (freeCubeModel x r β h hβ).condExpect (cubeFaces_sub x r) (facePin x r b)
          (fun τ => f (intRestrict x r τ)) := by
  have hjoint : ∀ (τ_int : SpinConfig ↥(cubeInt x r)) (b : SpinConfig ↥(cubeFaces x r)),
      (μ ({σ | ∀ v : ↥(cubeInt x r), σ v.1 = τ_int v} ∩
        {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v})).toReal =
      (μ {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal *
        (freeCubeModel x r β h hβ).condExpect (cubeFaces_sub x r) (facePin x r b)
          (fun τ => if intRestrict x r τ = τ_int then 1 else 0) := by
    intro τ_int b
    obtain ⟨hD, hratio⟩ := hG b {τ_int}
    simp only [Finset.mem_singleton] at hratio
    rw [← hratio, mul_div_cancel₀ _ hD.ne']
    simp only [funext_iff]
  have hf : ∀ b : SpinConfig ↥(cubeFaces x r),
      (freeCubeModel x r β h hβ).condExpect (cubeFaces_sub x r) (facePin x r b)
        (fun τ => f (intRestrict x r τ)) =
      ∑ τ_int : SpinConfig ↥(cubeInt x r), f τ_int *
        (freeCubeModel x r β h hβ).condExpect (cubeFaces_sub x r) (facePin x r b)
          (fun τ => if intRestrict x r τ = τ_int then 1 else 0) := by
    intro b
    rw [← condExpect_sum]
    congr 1
    funext τ
    simp
  calc (∑ τ_int : SpinConfig ↥(cubeInt x r),
        (μ {σ | ∀ v : ↥(cubeInt x r), σ v.1 = τ_int v}).toReal * f τ_int)
      = ∑ τ_int : SpinConfig ↥(cubeInt x r), ∑ b : SpinConfig ↥(cubeFaces x r),
          (μ {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal * (f τ_int *
            (freeCubeModel x r β h hβ).condExpect (cubeFaces_sub x r) (facePin x r b)
              (fun τ => if intRestrict x r τ = τ_int then 1 else 0)) := by
        refine Finset.sum_congr rfl fun τ_int _ => ?_
        rw [measure_eq_sum_faces μ (cubeFaces x r) (measurableSet_pin _ τ_int), Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hjoint τ_int b]
        ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hf b, Finset.mul_sum]

/-! ### The three Section 4 radii -/

/-- Radius `⌈n / q⌉`, written `(n + (q - 1)) / q`, against `d = l / q` and `n = l * R`. -/
lemma ceil_radius (l R q : ℕ) (hq : 0 < q) (hl : 1 ≤ l) (hR : 1 ≤ R) :
    0 ≤ (l : ℝ) / (q : ℝ) ∧
    (l : ℝ) / (q : ℝ) * (R : ℝ) ≤ (((l * R + (q - 1)) / q : ℕ) : ℝ) ∧
    1 ≤ (l * R + (q - 1)) / q := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hn : 1 ≤ l * R := Nat.mul_pos hl hR
  refine ⟨by positivity, ?_, (Nat.one_le_div_iff hq).mpr (by omega)⟩
  have hle : l * R ≤ (l * R + (q - 1)) / q * q := by
    have h1 := Nat.div_add_mod (l * R + (q - 1)) q
    have h2 := Nat.mod_lt (l * R + (q - 1)) hq
    rw [Nat.mul_comm] at h1
    omega
  rw [div_mul_eq_mul_div, div_le_iff₀ hqR]
  exact_mod_cast hle

end PieceA

/-- Section 4 (standalone), on spin configurations of `ℤ³` with the product measurable space.
`GibbsOnCube β h hβ x r` is the Gibbs law (I1) of `μ` on one closed cube `Q_r(x)`: each boundary
assignment on the faces has positive probability, and given it, events in the open cube have the
conditional probabilities of the free cube model (coupling `β` at lattice distance one, field `h`).

1. Near events `EventB_Z3 R x` and far events `FinCylU_Z3 R d x` are measurable, and the far events
 form an algebra of sets.
2. Bulk match: if `0 ≤ d` and `d * R ≤ r`, then for any `U ⊆ Q_R(x)` inside the open cube, the event
 `σ = u` on `U` is near, the event `σ = b` on the faces is far, both and their intersection have
 positive probability, and the conditional probability is the free-cube conditional expectation.
3. The three radii used in Section 4 satisfy `0 ≤ d`, `d * R ≤ r` and `1 ≤ r`; and the mean under
 `μ` of any observable of the open cube is the average over boundary assignments of its free-cube
 conditional expectations, with no limit of periodic boxes. -/
theorem sec4_z3_bulk_match_and_gibbs_cylinder_average_proof
    (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)) [MeasureTheory.IsProbabilityMeasure μ] :
    let cubePts : ℤ × ℤ × ℤ → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
      Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ)) ×ˢ
        Finset.Icc (x.2.1 - (r : ℤ)) (x.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (x.2.2 - (r : ℤ)) (x.2.2 + (r : ℤ))
    let cubeFaces : ℤ × ℤ × ℤ → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
      (cubePts x r).filter (fun y =>
        |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
    let cubeInt : ℤ × ℤ × ℤ → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
      (cubePts x r).filter (fun y =>
        |y.1 - x.1| < (r : ℤ) ∧ |y.2.1 - x.2.1| < (r : ℤ) ∧ |y.2.2 - x.2.2| < (r : ℤ))
    let freeCubeModel : (x : ℤ × ℤ × ℤ) → (r : ℕ) → (β h : ℝ) → 0 ≤ β →
        FiniteIsingModel ↥(cubePts x r) := fun _ _ β h hβ =>
      { J := fun u v =>
          if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1 then β else 0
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
              ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans (ite_eq_right zero_ne_one)
        h := fun _ => h }
    let cubeFaces_sub : (x : ℤ × ℤ × ℤ) → (r : ℕ) → Finset ↥(cubePts x r) := fun x r =>
      Finset.univ.filter (fun v => v.1 ∈ cubeFaces x r)
    let facePin : (x : ℤ × ℤ × ℤ) → (r : ℕ) → SpinConfig ↥(cubeFaces x r) →
        SpinConfig ↥(cubeFaces_sub x r) := fun _ _ b v =>
      b ⟨v.1.1, (Finset.mem_filter.mp v.2).2⟩
    let intRestrict : (x : ℤ × ℤ × ℤ) → (r : ℕ) → SpinConfig ↥(cubePts x r) →
        SpinConfig ↥(cubeInt x r) := fun _ _ τ v =>
      τ ⟨v.1, Finset.mem_of_mem_filter v.1 v.2⟩
    let EventB_Z3 : ℕ → ℤ × ℤ × ℤ → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R x =>
      {A | ∃ Af : Finset (SpinConfig ↥(cubePts x R)),
        A = {σ | (fun v : ↥(cubePts x R) => σ v.1) ∈ Af}}
    let FinCylU_Z3 : ℕ → ℝ → ℤ × ℤ × ℤ → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
      {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
        (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤
          ((y.1 - x.1 : ℤ) : ℝ) ^ 2 + ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 +
            ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
        D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
    let GibbsOnCube : (β : ℝ) → ℝ → 0 ≤ β → ℤ × ℤ × ℤ → ℕ → Prop := fun β h hβ x r =>
      ∀ (b : SpinConfig ↥(cubeFaces x r)) (E_set : Finset (SpinConfig ↥(cubeInt x r))),
        0 < (μ {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal ∧
        (μ ({σ | (fun v : ↥(cubeInt x r) => σ v.1) ∈ E_set} ∩
            {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v})).toReal /
          (μ {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal =
        (freeCubeModel x r β h hβ).condExpect (cubeFaces_sub x r) (facePin x r b)
          (fun τ => if intRestrict x r τ ∈ E_set then 1 else 0)
    -- Clause 1: measurability and the set algebra of far events
    (∀ (R : ℕ) (d : ℝ) (x : ℤ × ℤ × ℤ),
      (∀ A ∈ EventB_Z3 R x, MeasurableSet A) ∧
      IsSetAlgebra (FinCylU_Z3 R d x) ∧
      (∀ D ∈ FinCylU_Z3 R d x, MeasurableSet D)) ∧
    -- Clause 2: the bulk match, for any subset `U` of `Q_R(x)` inside the open cube
    (∀ (β h : ℝ) (hβ : 0 ≤ β) (x : ℤ × ℤ × ℤ) (r : ℕ), 1 ≤ r → GibbsOnCube β h hβ x r →
      ∀ (R : ℕ) (d : ℝ), 0 ≤ d → d * (R : ℝ) ≤ (r : ℝ) →
      ∀ (U : Finset (ℤ × ℤ × ℤ)), U ⊆ cubePts x R → ∀ (hU : U ⊆ cubeInt x r)
        (u : SpinConfig ↥U) (b : SpinConfig ↥(cubeFaces x r)),
        let A : Set ((ℤ × ℤ × ℤ) → Bool) := {σ | ∀ v : ↥U, σ v.1 = u v}
        let D : Set ((ℤ × ℤ × ℤ) → Bool) := {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}
        A ∈ EventB_Z3 R x ∧ D ∈ FinCylU_Z3 R d x ∧
        0 < (μ A).toReal ∧ 0 < (μ D).toReal ∧ 0 < (μ (A ∩ D)).toReal ∧
        (μ (A ∩ D)).toReal / (μ D).toReal =
          (freeCubeModel x r β h hβ).condExpect (cubeFaces_sub x r) (facePin x r b)
            (fun τ => if ∀ v : ↥U, τ ⟨v.1, Finset.mem_of_mem_filter v.1 (hU v.2)⟩ = u v
              then 1 else 0)) ∧
    -- Clause 3: the three Section 4 radii
    ((∀ l_w R : ℕ, 1 ≤ l_w → 1 ≤ R →
        0 ≤ (l_w : ℝ) / 8 ∧
        (l_w : ℝ) / 8 * (R : ℝ) ≤ (((l_w * R + 7) / 8 : ℕ) : ℝ) ∧
        1 ≤ (l_w * R + 7) / 8) ∧
      (∀ l R : ℕ, 2 ≤ l → 1 ≤ R →
        0 ≤ ((l - 1 : ℕ) : ℝ) ∧
        ((l - 1 : ℕ) : ℝ) * (R : ℝ) ≤ (((l - 1) * R : ℕ) : ℝ) ∧
        1 ≤ (l - 1) * R) ∧
      (∀ w R : ℕ, 40 ≤ w → 1 ≤ R →
        0 ≤ (w : ℝ) / 40 ∧
        (w : ℝ) / 40 * (R : ℝ) ≤ (((w * R + 39) / 40 : ℕ) : ℝ) ∧
        1 ≤ (w * R + 39) / 40)) ∧
    -- Clause 3, continued: the bulk mean as an average over boundary assignments
    (∀ (β h : ℝ) (hβ : 0 ≤ β) (x : ℤ × ℤ × ℤ) (r : ℕ), 1 ≤ r → GibbsOnCube β h hβ x r →
      ∀ f : SpinConfig ↥(cubeInt x r) → ℝ,
        (∑ τ_int : SpinConfig ↥(cubeInt x r),
          (μ {σ | ∀ v : ↥(cubeInt x r), σ v.1 = τ_int v}).toReal * f τ_int) =
        ∑ b : SpinConfig ↥(cubeFaces x r),
          (μ {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal *
            (freeCubeModel x r β h hβ).condExpect (cubeFaces_sub x r) (facePin x r b)
              (fun τ => f (intRestrict x r τ))) := by
  intro cubePts cubeFaces cubeInt freeCubeModel cubeFaces_sub facePin intRestrict EventB_Z3
    FinCylU_Z3 GibbsOnCube
  refine ⟨fun R d x => ⟨fun A hA => PieceA.eventB_measurable (R := R) (x := x) hA,
      PieceA.finCylU_isSetAlgebra R d x,
      fun D hD => PieceA.finCylU_measurable (R := R) (d := d) (x := x) hD⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro β h hβ x r _ hG R d hd0 hdr U hUR hU u b
    exact ⟨PieceA.pin_mem_eventB hUR u, PieceA.faces_mem_finCylU hd0 hdr b,
      PieceA.bulk_match μ (hβ := hβ) hG hU u b⟩
  · intro l_w R hl hR
    exact PieceA.ceil_radius l_w R 8 (Nat.succ_pos 7) hl hR
  · intro l R hl hR
    exact ⟨Nat.cast_nonneg _, (Nat.cast_mul (l - 1) R).ge, Nat.mul_pos (Nat.sub_pos_of_lt hl) hR⟩
  · intro w R hw hR
    exact PieceA.ceil_radius w R 40 (Nat.succ_pos 39) (le_trans (Nat.succ_pos 39) hw) hR
  · intro β h hβ x r _ hG f
    exact PieceA.gibbs_boundary_average μ (hβ := hβ) hG f

end IsingStableParticles.Proofs
