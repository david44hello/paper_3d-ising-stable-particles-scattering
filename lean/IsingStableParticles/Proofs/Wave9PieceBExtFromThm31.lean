-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4, exterior-bound bridge: `ExteriorComparisonSystem` from the printed Theorem 3.1 on `ℤ³`

For probability measures `μ_k` on the concrete spin space `(ℤ × ℤ × ℤ) → Bool` (product
`σ`-algebra), this module builds an `ExteriorComparisonSystem reg seq` whose law, geometry and
events are literally:
- law `μ_k`, geometry = centers `x ∈ ℤ³`;
- `EventB` = events determined by the spins in the closed `ℓ∞`-cube `Q_{R_k}(x)`;
- `FinCylU` = events determined by finitely many spins at Euclidean distance `≥ d R_k` from `x`.

Only two inputs are used:
- **(I2)** the finite marginals of `μ_k` are strictly positive and are entrywise limits of joint
 marginals of finite ferromagnetic Ising models;
- **(I4)** the printed Theorem 3.1 at `b = 1`, for every rate `ν' < m`.

**Caution on names.** The functions `U(s) = V(s) = J(s) = e^{-m s}` placed in the interface here are
auxiliary transport functions: they only carry the printed estimate of Theorem 3.1 into the fields
of `ExteriorComparisonSystem`. They are NOT the paper's Section 3.2 observables `U, V, J`, and
nothing about the paper's `U, V, J` recurrences is proved or claimed in this module.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

namespace PieceB

/-! ### Part 1: Concrete events on `(ℤ × ℤ × ℤ) → Bool` -/

/-- Closed `ℓ∞`-cube `Q_r(x) = {y : |y_i - x_i| ≤ r for i = 1, 2, 3}` in `ℤ³`. -/
def cubePts (x : ℤ × ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
    Finset.Icc (x.2.2 - r) (x.2.2 + r)

/-- Events determined by the spins in the closed cube `Q_R(x)`. -/
def EventB_Z3 (R : ℕ) (x : ℤ × ℤ × ℤ) : Set (Set ((ℤ × ℤ × ℤ) → Bool)) :=
  {A | ∃ Af : Finset (SpinConfig ↥(cubePts x R)),
    A = {σ | (fun v : ↥(cubePts x R) => σ v.1) ∈ Af}}

/-- Events determined by finitely many spins, all at Euclidean distance at least `d R` from `x`
(stated with squares, which is the same condition for `d ≥ 0`). -/
def FinCylU_Z3 (R : ℕ) (d : ℝ) (x : ℤ × ℤ × ℤ) : Set (Set ((ℤ × ℤ × ℤ) → Bool)) :=
  {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
    (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
      ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
    D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}

/-- Every event determined by finitely many spins is measurable for the product `σ`-algebra. -/
lemma measurableSet_finite_support (S : Finset (ℤ × ℤ × ℤ)) (Sf : Finset (SpinConfig ↥S)) :
    MeasurableSet {σ : (ℤ × ℤ × ℤ) → Bool | (fun v : ↥S => σ v.1) ∈ Sf} := by
  have hmeas : Measurable
      (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥S) => σ v.1) :=
    Measurable.of_eval fun v => measurable_pi_apply v.1
  exact hmeas Sf.measurableSet

/-- Every event in `EventB_Z3 R x` is measurable for the product `σ`-algebra. -/
lemma eventB_Z3_measurable (R : ℕ) (x : ℤ × ℤ × ℤ) :
    ∀ A ∈ EventB_Z3 R x, MeasurableSet A := by
  rintro A ⟨Af, rfl⟩
  exact measurableSet_finite_support _ Af

/-- Every event in `FinCylU_Z3 R d x` is measurable for the product `σ`-algebra. -/
lemma finCylU_Z3_measurable (R : ℕ) (d : ℝ) (x : ℤ × ℤ × ℤ) :
    ∀ D ∈ FinCylU_Z3 R d x, MeasurableSet D := by
  rintro D ⟨U, Df, _, rfl⟩
  exact measurableSet_finite_support U Df

/-- The finite exterior cylinder events form an algebra of sets (intersections use the union of
the two supports). -/
lemma finCylU_Z3_algebra (R : ℕ) (d : ℝ) (x : ℤ × ℤ × ℤ) :
    IsSetAlgebra (FinCylU_Z3 R d x) where
  empty_mem := ⟨∅, ∅, by simp, by simp⟩
  compl_mem := by
    rintro D ⟨U, Df, hU, rfl⟩
    refine ⟨U, Dfᶜ, hU, ?_⟩
    ext σ
    simp
  inter_mem := by
    rintro D₁ ⟨U₁, Df₁, hU₁, rfl⟩ D₂ ⟨U₂, Df₂, hU₂, rfl⟩
    refine ⟨U₁ ∪ U₂, Finset.univ.filter (fun τ =>
      (fun v : ↥U₁ => τ ⟨v.1, Finset.mem_union_left U₂ v.2⟩) ∈ Df₁ ∧
      (fun v : ↥U₂ => τ ⟨v.1, Finset.mem_union_right U₁ v.2⟩) ∈ Df₂), ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_union.mp hy with h | h
      · exact hU₁ y h
      · exact hU₂ y h
    · ext σ
      simp

/-- For `R ≥ 1` and `d ≥ 2` the cube `Q_R(x)` is disjoint from every finite support at Euclidean
distance at least `d R` from `x`, since `|y - x|₂² ≤ 3 R² < 4 R² ≤ (d R)²` on the cube. -/
lemma cubePts_disjoint_exterior {R : ℕ} (hR : 0 < R) {d : ℝ} (hd : 2 ≤ d) (x : ℤ × ℤ × ℤ)
    (U : Finset (ℤ × ℤ × ℤ))
    (hU : ∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
      ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) :
    Disjoint (cubePts x R) U := by
  rw [Finset.disjoint_left]
  intro y hyB hyU
  have hfar := hU y hyU
  simp only [cubePts, Finset.mem_product, Finset.mem_Icc] at hyB
  obtain ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩, h3l, h3u⟩ := hyB
  have hsq : ∀ a c : ℤ, c - (R : ℤ) ≤ a → a ≤ c + (R : ℤ) →
      ((a - c : ℤ) : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
    intro a c hl hu
    have hl' : -(R : ℝ) ≤ ((a - c : ℤ) : ℝ) := by
      have h : -(R : ℤ) ≤ a - c := by linarith
      exact_mod_cast h
    have hu' : ((a - c : ℤ) : ℝ) ≤ (R : ℝ) := by
      have h : a - c ≤ (R : ℤ) := by linarith
      exact_mod_cast h
    exact sq_le_sq' hl' hu'
  have h1 := hsq y.1 x.1 h1l h1u
  have h2 := hsq y.2.1 x.2.1 h2l h2u
  have h3 := hsq y.2.2 x.2.2 h3l h3u
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hdR : 2 * (R : ℝ) ≤ d * (R : ℝ) := mul_le_mul_of_nonneg_right hd hRpos.le
  have hdR2 : (2 * (R : ℝ)) ^ 2 ≤ (d * (R : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdR 2
  have hR2 : 0 < (R : ℝ) ^ 2 := by positivity
  nlinarith

/-! ### Part 2: The finite joint table of a law on two disjoint finite supports -/

/-- Joint cylinder `{σ = i on B, σ = j on U}`. -/
def jointCyl (B U : Finset (ℤ × ℤ × ℤ)) (i : SpinConfig ↥B) (j : SpinConfig ↥U) :
    Set ((ℤ × ℤ × ℤ) → Bool) :=
  {σ | (∀ v : ↥B, σ v.1 = i v) ∧ (∀ v : ↥U, σ v.1 = j v)}

lemma jointCyl_measurable (B U : Finset (ℤ × ℤ × ℤ)) (i : SpinConfig ↥B) (j : SpinConfig ↥U) :
    MeasurableSet (jointCyl B U i j) := by
  have heq : jointCyl B U i j =
      {σ | (fun v : ↥B => σ v.1) ∈ ({i} : Finset (SpinConfig ↥B))} ∩
        {σ | (fun v : ↥U => σ v.1) ∈ ({j} : Finset (SpinConfig ↥U))} := by
    ext σ
    simp [jointCyl, funext_iff]
  rw [heq]
  exact (measurableSet_finite_support B {i}).inter (measurableSet_finite_support U {j})

/-- The probability of a pair of finite-support events is the sum of the joint table over the
corresponding pairs of assignments. -/
lemma prob_inter_eq_sum (P : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure P] (B U : Finset (ℤ × ℤ × ℤ))
    (Af : Finset (SpinConfig ↥B)) (Df : Finset (SpinConfig ↥U)) :
    (P ({σ | (fun v : ↥B => σ v.1) ∈ Af} ∩ {σ | (fun v : ↥U => σ v.1) ∈ Df})).toReal =
      ∑ i ∈ Af, ∑ j ∈ Df, (P (jointCyl B U i j)).toReal := by
  have hset : {σ : (ℤ × ℤ × ℤ) → Bool | (fun v : ↥B => σ v.1) ∈ Af} ∩
      {σ | (fun v : ↥U => σ v.1) ∈ Df} =
      ⋃ q ∈ Af ×ˢ Df, jointCyl B U q.1 q.2 := by
    ext σ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, jointCyl,
      Finset.mem_product]
    constructor
    · rintro ⟨hA, hD⟩
      exact ⟨(fun v => σ v.1, fun v => σ v.1), ⟨hA, hD⟩, fun _ => rfl, fun _ => rfl⟩
    · rintro ⟨q, ⟨hA, hD⟩, h1, h2⟩
      have e1 : (fun v : ↥B => σ v.1) = q.1 := funext h1
      have e2 : (fun v : ↥U => σ v.1) = q.2 := funext h2
      rw [e1, e2]
      exact ⟨hA, hD⟩
  have hdisj : Set.PairwiseDisjoint (↑(Af ×ˢ Df) : Set (SpinConfig ↥B × SpinConfig ↥U))
      (fun q => jointCyl B U q.1 q.2) := by
    intro q _ q' _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro σ ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine hne (Prod.ext ?_ ?_)
    · funext v
      rw [← h1 v, ← h1' v]
    · funext v
      rw [← h2 v, ← h2' v]
  rw [hset, MeasureTheory.measure_biUnion_finset hdisj
      (fun q _ => jointCyl_measurable B U q.1 q.2),
    ENNReal.toReal_sum (fun q _ => MeasureTheory.measure_ne_top P _), Finset.sum_product]

lemma prob_left_eq_sum (P : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure P] (B U : Finset (ℤ × ℤ × ℤ))
    (Af : Finset (SpinConfig ↥B)) :
    (P {σ | (fun v : ↥B => σ v.1) ∈ Af}).toReal =
      ∑ i ∈ Af, ∑ j : SpinConfig ↥U, (P (jointCyl B U i j)).toReal := by
  rw [← prob_inter_eq_sum P B U Af Finset.univ]
  simp

lemma prob_right_eq_sum (P : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure P] (B U : Finset (ℤ × ℤ × ℤ))
    (Df : Finset (SpinConfig ↥U)) :
    (P {σ | (fun v : ↥U => σ v.1) ∈ Df}).toReal =
      ∑ i : SpinConfig ↥B, ∑ j ∈ Df, (P (jointCyl B U i j)).toReal := by
  rw [← prob_inter_eq_sum P B U Finset.univ Df]
  simp

/-- The strictly positive finite joint table of `P` on the supports `B` and `U`. -/
noncomputable def jointTable (P : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure P] (B U : Finset (ℤ × ℤ × ℤ))
    (hpos : ∀ (i : SpinConfig ↥B) (j : SpinConfig ↥U), 0 < (P (jointCyl B U i j)).toReal) :
    FiniteJointDist (SpinConfig ↥B) (SpinConfig ↥U) where
  p i j := (P (jointCyl B U i j)).toReal
  pos := hpos
  sum_eq_one := by
    rw [← prob_inter_eq_sum P B U Finset.univ Finset.univ]
    simp

/-! ### Part 3: Scalar estimates -/

/-- `|e^y - 1| ≤ |y| e^{|y|}` for every real `y`. -/
lemma abs_exp_sub_one_le_mul_exp (y : ℝ) :
    |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
  rcases le_total 0 y with hy | hy
  · have h1 : 1 ≤ Real.exp y := Real.one_le_exp hy
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hy]
    have h2 : -y + 1 ≤ Real.exp (-y) := Real.add_one_le_exp (-y)
    have h3 : (-y + 1) * Real.exp y ≤ Real.exp (-y) * Real.exp y :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos y).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
    linarith
  · have h1 : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hy]
    have h2 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
    have h3 : 1 ≤ Real.exp (-y) := Real.one_le_exp (by linarith)
    have h4 : -y * 1 ≤ -y * Real.exp (-y) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith

/-- If `α` exceeds the interface threshold `4 s⁶ e^{-m s}`, then the interface depth
`n = ⌊(⌊d⌋ - d_shift - 2 s) / ((1 + 2 ρ) s)⌋` satisfies `e^{-(m / (1 + 2 ρ)) d} ≤ α ^ n`. -/
lemma exp_le_alpha_pow {m ρ d α : ℝ} {s d_shift : ℕ} (hm : 0 < m) (hρ0 : 0 < ρ) (hs : 1 ≤ s)
    (hd0 : 0 ≤ d)
    (hα : 1 * (s : ℝ) ^ 6 *
      max (Real.exp (-m * (s : ℝ))) (4 * 1 * Real.exp (-m * (s : ℝ))) < α) :
    Real.exp (-(m / (1 + 2 * ρ)) * d) ≤
      α ^ Nat.floor (((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ))) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hc : 0 < 1 + 2 * ρ := by linarith
  have hden : 0 < (1 + 2 * ρ) * (s : ℝ) := mul_pos hc (by linarith)
  set n : ℕ :=
    Nat.floor (((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ))) with hn
  have hexp_lt : Real.exp (-m * (s : ℝ)) ≤ α := by
    have hpos := Real.exp_pos (-m * (s : ℝ))
    have hs6 : (1 : ℝ) ≤ (s : ℝ) ^ 6 := one_le_pow₀ hs1
    have hmax : Real.exp (-m * (s : ℝ)) ≤
        max (Real.exp (-m * (s : ℝ))) (4 * 1 * Real.exp (-m * (s : ℝ))) := le_max_left _ _
    have hmul : 1 * Real.exp (-m * (s : ℝ)) ≤ (s : ℝ) ^ 6 *
        max (Real.exp (-m * (s : ℝ))) (4 * 1 * Real.exp (-m * (s : ℝ))) :=
      mul_le_mul hs6 hmax hpos.le (by positivity)
    linarith
  have hn_le : (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) ≤ d := by
    have h1 : (n : ℝ) ≤
        ((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ)) :=
      Nat.floor_le (by positivity)
    have h2 : (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) ≤
        ((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) := (le_div_iff₀ hden).mp h1
    have h3 : ((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) ≤ ((Nat.floor d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    exact h2.trans (h3.trans (Nat.floor_le hd0))
  have hexponent : -(m / (1 + 2 * ρ)) * d ≤ (n : ℝ) * (-m * (s : ℝ)) := by
    have h1 : m / (1 + 2 * ρ) * ((n : ℝ) * ((1 + 2 * ρ) * (s : ℝ))) ≤ m / (1 + 2 * ρ) * d :=
      mul_le_mul_of_nonneg_left hn_le (div_pos hm hc).le
    have h2 : m / (1 + 2 * ρ) * ((n : ℝ) * ((1 + 2 * ρ) * (s : ℝ))) = (n : ℝ) * (m * (s : ℝ)) := by
      field_simp
    linarith
  calc Real.exp (-(m / (1 + 2 * ρ)) * d) ≤ Real.exp ((n : ℝ) * (-m * (s : ℝ))) :=
        Real.exp_le_exp.mpr hexponent
    _ = Real.exp (-m * (s : ℝ)) ^ n := Real.exp_nat_mul _ n
    _ ≤ α ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hexp_lt n

/-- A log-ratio bound `|log r| ≤ C' ε` with `0 ≤ ε ≤ 1` gives `|r - 1| ≤ C' e^{C'} ε`. -/
lemma abs_sub_one_le_of_abs_log_le {r C' ε : ℝ} (hr : 0 < r) (hC' : 0 < C') (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hlog : |Real.log r| ≤ C' * ε) :
    |r - 1| ≤ C' * Real.exp C' * ε := by
  have h1 := abs_exp_sub_one_le_mul_exp (Real.log r)
  rw [Real.exp_log hr] at h1
  have h2 : |Real.log r| ≤ C' := hlog.trans (by nlinarith)
  have h3 : |Real.log r| * Real.exp |Real.log r| ≤ C' * ε * Real.exp C' :=
    mul_le_mul hlog (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
  linarith

/-! ### Part 4: The realization field and the constructed system -/

/-- Extremal-assignment bound for the joint table on two finite supports `B, U`, from the log-ratio
bound for the elementary cylinders `{σ_B = i}` and `{σ_U ≡ e}`. -/
lemma jointTable_extremal_bound (P : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure P] (B U : Finset (ℤ × ℤ × ℤ))
    (hpos : ∀ (i : SpinConfig ↥B) (j : SpinConfig ↥U), 0 < (P (jointCyl B U i j)).toReal)
    {C' ε : ℝ} (hC' : 0 < C') (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (i : SpinConfig ↥B) (e : Bool)
    (hlog : ∀ A D : Set ((ℤ × ℤ × ℤ) → Bool),
      A = {σ | (fun v : ↥B => σ v.1) ∈ ({i} : Finset (SpinConfig ↥B))} →
      D = {σ | (fun v : ↥U => σ v.1) ∈ ({fun _ => e} : Finset (SpinConfig ↥U))} →
      0 < (P A).toReal → 0 < (P D).toReal →
      |Real.log ((P (A ∩ D)).toReal / ((P A).toReal * (P D).toReal))| ≤ C' * ε) :
    |((jointTable P B U hpos).p i (fun _ => e) / (jointTable P B U hpos).margA {i}) /
      (jointTable P B U hpos).margB {fun _ => e} - 1| ≤ C' * Real.exp C' * ε := by
  have hp : 0 < (jointTable P B U hpos).p i (fun _ => e) := hpos i (fun _ => e)
  have hmA : (P {σ | (fun v : ↥B => σ v.1) ∈ ({i} : Finset (SpinConfig ↥B))}).toReal =
      (jointTable P B U hpos).margA {i} := prob_left_eq_sum P B U {i}
  have hmB : (P {σ | (fun v : ↥U => σ v.1) ∈
      ({fun _ => e} : Finset (SpinConfig ↥U))}).toReal =
      (jointTable P B U hpos).margB {fun _ => e} := prob_right_eq_sum P B U {fun _ => e}
  have hmAB : (P ({σ | (fun v : ↥B => σ v.1) ∈ ({i} : Finset (SpinConfig ↥B))} ∩
      {σ | (fun v : ↥U => σ v.1) ∈ ({fun _ => e} : Finset (SpinConfig ↥U))})).toReal =
      (jointTable P B U hpos).p i (fun _ => e) := by
    rw [prob_inter_eq_sum P B U {i} {fun _ => e}, Finset.sum_singleton, Finset.sum_singleton]
    rfl
  have hA_pos : 0 < (jointTable P B U hpos).margA {i} := by
    unfold FiniteJointDist.margA FiniteJointDist.jointProb
    rw [Finset.sum_singleton]
    exact Finset.sum_pos (fun j _ => hpos i j) Finset.univ_nonempty
  have hB_pos : 0 < (jointTable P B U hpos).margB {fun _ => e} := by
    unfold FiniteJointDist.margB FiniteJointDist.jointProb
    refine Finset.sum_pos (fun i' _ => ?_) Finset.univ_nonempty
    rw [Finset.sum_singleton]
    exact hpos i' _
  have hbd := hlog _ _ rfl rfl (by rw [hmA]; exact hA_pos) (by rw [hmB]; exact hB_pos)
  rw [hmAB, hmA, hmB] at hbd
  rw [div_div]
  exact abs_sub_one_le_of_abs_log_le (div_pos hp (mul_pos hA_pos hB_pos)) hC' hε0 hε1 hbd

/-- Packaging step on two arbitrary finite supports `B, U`: a positive joint table that is a limit
of finite ferromagnetic Ising marginals, with an extremal-assignment bound `δ`, realizes every pair
of events `(A, D)` supported on `(B, U)`. -/
lemma realization_of_table (P : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure P] (B U : Finset (ℤ × ℤ × ℤ))
    (hpos : ∀ (i : SpinConfig ↥B) (j : SpinConfig ↥U), 0 < (P (jointCyl B U i j)).toReal)
    (Ext : ℕ → Type) (hFE : ∀ n, Fintype (Ext n)) (hDE : ∀ n, DecidableEq (Ext n))
    (M_n : ∀ n, FiniteIsingModel (↥B ⊕ ↥U ⊕ Ext n))
    (hlim : ∀ (i : SpinConfig ↥B) (j : SpinConfig ↥U),
      Filter.Tendsto (fun n =>
        let B_fin : Finset (↥B ⊕ ↥U ⊕ Ext n) :=
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
        let U_fin : Finset (↥B ⊕ ↥U ⊕ Ext n) :=
          Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
            Sum.inr_injective.comp Sum.inl_injective⟩
        let i_fin : SpinConfig B_fin := fun v =>
          Sum.elim i (fun _ => false) v.1
        let j_fin : SpinConfig U_fin := fun v =>
          Sum.elim (fun _ => false) (Sum.elim j (fun _ => false)) v.1
        (M_n n).jointMarginalProb B_fin U_fin i_fin j_fin)
        Filter.atTop (nhds (P (jointCyl B U i j)).toReal))
    (δ : ℝ)
    (hδ : ∀ (i : SpinConfig ↥B) (e : Bool),
      |((jointTable P B U hpos).p i (fun _ => e) / (jointTable P B U hpos).margA {i}) /
        (jointTable P B U hpos).margB {fun _ => e} - 1| ≤ δ)
    (Af : Finset (SpinConfig ↥B)) (Df : Finset (SpinConfig ↥U))
    (A D : Set ((ℤ × ℤ × ℤ) → Bool))
    (hA : A = {σ | (fun v : ↥B => σ v.1) ∈ Af}) (hD : D = {σ | (fun v : ↥U => σ v.1) ∈ Df})
    (hpA : 0 < (P A).toReal) (hpD : 0 < (P D).toReal) :
    ∃ (B_set U_set : Type) (_ : Fintype B_set) (_ : Fintype U_set)
      (_ : DecidableEq B_set) (_ : DecidableEq U_set)
      (μ : FiniteJointDist (SpinConfig B_set) (SpinConfig U_set))
      (Af : Finset (SpinConfig B_set)) (Df : Finset (SpinConfig U_set)),
      Af.Nonempty ∧ Df.Nonempty ∧
      (P (A ∩ D)).toReal = μ.jointProb Af Df ∧
      (P A).toReal = μ.margA Af ∧
      (P D).toReal = μ.margB Df ∧
      (∃ (Ext : ℕ → Type) (_ : ∀ n, Fintype (Ext n)) (_ : ∀ n, DecidableEq (Ext n))
         (M_n : ∀ n, FiniteIsingModel (B_set ⊕ U_set ⊕ Ext n)),
         ∀ (i : SpinConfig B_set) (j : SpinConfig U_set),
           Filter.Tendsto (fun n =>
             let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
               Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
             let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
               Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                 Sum.inr_injective.comp Sum.inl_injective⟩
             let i_fin : SpinConfig B_fin := fun v =>
               match v.1 with
               | Sum.inl b => i b
               | Sum.inr _ => false
             let j_fin : SpinConfig U_fin := fun v =>
               match v.1 with
               | Sum.inr (Sum.inl u) => j u
               | _ => false
             (M_n n).jointMarginalProb B_fin U_fin i_fin j_fin)
             Filter.atTop (nhds (μ.p i j))) ∧
      ∀ (i : SpinConfig B_set) (e : Bool),
        |(μ.p i (fun _ => e) / μ.margA {i}) / μ.margB {fun _ => e} - 1| ≤ δ := by
  subst hA hD
  refine ⟨↥B, ↥U, inferInstance, inferInstance, inferInstance, inferInstance,
    jointTable P B U hpos, Af, Df, ?_, ?_, prob_inter_eq_sum P B U Af Df,
    prob_left_eq_sum P B U Af, prob_right_eq_sum P B U Df,
    ⟨Ext, hFE, hDE, M_n, fun i j => (hlim i j).congr fun n => ?_⟩, hδ⟩
  · rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hpA
  · rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hpD
  · refine congrArg₂ ((M_n n).jointMarginalProb _ _) (funext ?_) (funext ?_)
    · rintro ⟨b | u | z, hv⟩ <;> rfl
    · rintro ⟨b | u | z, hv⟩ <;> rfl

/-- The interface field `finite_cyl_ising_realization` for the concrete `ℤ³` law and events, from
(I2) and the printed estimate (I4) at the single rate `m / (1 + 2 ρ)`. -/
lemma realization_from_printed_estimate {m ρ C' d0' : ℝ} (hm : 0 < m) (hρ0 : 0 < ρ)
    (hC' : 0 < C') {R : ℕ} (hR : 0 < R)
    (P : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)) [MeasureTheory.IsProbabilityMeasure P]
    (hI2 : ∀ B U : Finset (ℤ × ℤ × ℤ), Disjoint B U →
      (∀ (i : SpinConfig ↥B) (j : SpinConfig ↥U),
        0 < (P {σ | (∀ v : ↥B, σ v.1 = i v) ∧ (∀ v : ↥U, σ v.1 = j v)}).toReal) ∧
      ∃ (Ext : ℕ → Type) (_ : ∀ n, Fintype (Ext n)) (_ : ∀ n, DecidableEq (Ext n))
        (M_n : ∀ n, FiniteIsingModel (↥B ⊕ ↥U ⊕ Ext n)),
        ∀ (i : SpinConfig ↥B) (j : SpinConfig ↥U),
          Filter.Tendsto (fun n =>
            let B_fin : Finset (↥B ⊕ ↥U ⊕ Ext n) :=
              Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
            let U_fin : Finset (↥B ⊕ ↥U ⊕ Ext n) :=
              Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                Sum.inr_injective.comp Sum.inl_injective⟩
            let i_fin : SpinConfig B_fin := fun v =>
              Sum.elim i (fun _ => false) v.1
            let j_fin : SpinConfig U_fin := fun v =>
              Sum.elim (fun _ => false) (Sum.elim j (fun _ => false)) v.1
            (M_n n).jointMarginalProb B_fin U_fin i_fin j_fin)
            Filter.atTop
            (nhds (P {σ | (∀ v : ↥B, σ v.1 = i v) ∧ (∀ v : ↥U, σ v.1 = j v)}).toReal))
    (s : ℕ) (hs : 1 ≤ s) (α : ℝ)
    (hα : 1 * (s : ℝ) ^ 6 *
      max (Real.exp (-m * (s : ℝ))) (4 * 1 * Real.exp (-m * (s : ℝ))) < α)
    (d : ℝ) (hd : ((max (Nat.ceil d0') 2 + 2 * s + 1 : ℕ) : ℝ) ≤ d) (x : ℤ × ℤ × ℤ)
    (hI4 : d0' ≤ d → ∀ A D : Set ((ℤ × ℤ × ℤ) → Bool),
      A ∈ EventB_Z3 R x → D ∈ FinCylU_Z3 R d x →
      0 < (P A).toReal → 0 < (P D).toReal →
      0 < (P (A ∩ D)).toReal ∧
      |Real.log ((P (A ∩ D)).toReal / ((P A).toReal * (P D).toReal))| ≤
        C' * Real.exp (-(m / (1 + 2 * ρ)) * d))
    (A D : Set ((ℤ × ℤ × ℤ) → Bool))
    (hA : A ∈ EventB_Z3 R x) (hD : D ∈ FinCylU_Z3 R d x)
    (hpA : 0 < (P A).toReal) (hpD : 0 < (P D).toReal) :
    ∃ (B_set U_set : Type) (_ : Fintype B_set) (_ : Fintype U_set)
      (_ : DecidableEq B_set) (_ : DecidableEq U_set)
      (μ : FiniteJointDist (SpinConfig B_set) (SpinConfig U_set))
      (Af : Finset (SpinConfig B_set)) (Df : Finset (SpinConfig U_set)),
      Af.Nonempty ∧ Df.Nonempty ∧
      (P (A ∩ D)).toReal = μ.jointProb Af Df ∧
      (P A).toReal = μ.margA Af ∧
      (P D).toReal = μ.margB Df ∧
      (∃ (Ext : ℕ → Type) (_ : ∀ n, Fintype (Ext n)) (_ : ∀ n, DecidableEq (Ext n))
         (M_n : ∀ n, FiniteIsingModel (B_set ⊕ U_set ⊕ Ext n)),
         ∀ (i : SpinConfig B_set) (j : SpinConfig U_set),
           Filter.Tendsto (fun n =>
             let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
               Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
             let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
               Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                 Sum.inr_injective.comp Sum.inl_injective⟩
             let i_fin : SpinConfig B_fin := fun v =>
               match v.1 with
               | Sum.inl b => i b
               | Sum.inr _ => false
             let j_fin : SpinConfig U_fin := fun v =>
               match v.1 with
               | Sum.inr (Sum.inl u) => j u
               | _ => false
             (M_n n).jointMarginalProb B_fin U_fin i_fin j_fin)
             Filter.atTop (nhds (μ.p i j))) ∧
      let δ_iter := C' * Real.exp C' * α ^ Nat.floor
        (((Nat.floor d - max (Nat.ceil d0') 2 - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ)))
      ∀ (i : SpinConfig B_set) (e : Bool),
        |(μ.p i (fun _ => e) / μ.margA {i}) / μ.margB {fun _ => e} - 1| ≤ δ_iter := by
  have hshift : ((max (Nat.ceil d0') 2 : ℕ) : ℝ) ≤ d := by
    refine le_trans ?_ hd
    exact_mod_cast (by omega :
      max (Nat.ceil d0') 2 ≤ max (Nat.ceil d0') 2 + 2 * s + 1)
  have hd2 : (2 : ℝ) ≤ d := by
    refine le_trans ?_ hshift
    exact_mod_cast le_max_right (Nat.ceil d0') 2
  have hdd0 : d0' ≤ d := by
    refine (Nat.le_ceil d0').trans (le_trans ?_ hshift)
    exact_mod_cast le_max_left (Nat.ceil d0') 2
  have hd0 : 0 ≤ d := by linarith
  obtain ⟨Af, rfl⟩ := hA
  obtain ⟨U, Df, hU, rfl⟩ := hD
  have hdisj : Disjoint (cubePts x R) U := cubePts_disjoint_exterior hR hd2 x U hU
  obtain ⟨hpos, Ext, hFE, hDE, M_n, hlim⟩ := hI2 (cubePts x R) U hdisj
  have hρc : 0 < 1 + 2 * ρ := by linarith
  have hε1 : Real.exp (-(m / (1 + 2 * ρ)) * d) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_nonneg (div_pos hm hρc).le hd0
    linarith
  refine realization_of_table P (cubePts x R) U hpos Ext hFE hDE M_n hlim _ ?_ Af Df _ _ rfl rfl
    hpA hpD
  intro i e
  refine (jointTable_extremal_bound P (cubePts x R) U hpos hC' (Real.exp_pos _).le hε1 i e
    ?_).trans (mul_le_mul_of_nonneg_left (exp_le_alpha_pow hm hρ0 hs hd0 hα) (by positivity))
  intro A' D' hA' hD' hpA' hpD'
  exact (hI4 hdd0 A' D' ⟨{i}, hA'⟩ ⟨U, {fun _ => e}, hU, hD'⟩ hpA' hpD').2

/-- Interface parameter `ρ = min(1/8, (m - ν) / (4 ν))`. -/
noncomputable def rhoOf (m ν : ℝ) : ℝ := min (1 / 8) ((m - ν) / (4 * ν))

lemma rhoOf_pos {m ν : ℝ} (hν0 : 0 < ν) (hνm : ν < m) : 0 < rhoOf m ν :=
  lt_min (by norm_num) (div_pos (by linarith) (by positivity))

lemma rhoOf_lt_quarter (m ν : ℝ) : rhoOf m ν < 1 / 4 :=
  lt_of_le_of_lt (min_le_left _ _) (by norm_num)

lemma nu_mul_rhoOf_lt {m ν : ℝ} (hν0 : 0 < ν) (hνm : ν < m) : ν * (1 + 2 * rhoOf m ν) < m := by
  have hle : rhoOf m ν ≤ (m - ν) / (4 * ν) := min_le_right _ _
  have hmul : 2 * ν * rhoOf m ν ≤ 2 * ν * ((m - ν) / (4 * ν)) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  have hsimp : 2 * ν * ((m - ν) / (4 * ν)) = (m - ν) / 2 := by
    field_simp
    ring
  linarith

/-- Interface parameter `q = min(1/4, log 2 / (2 m))`. -/
noncomputable def qOf (m : ℝ) : ℝ := min (1 / 4) (Real.log 2 / (2 * m))

lemma qOf_pos {m : ℝ} (hm : 0 < m) : 0 < qOf m :=
  lt_min (by norm_num) (div_pos (Real.log_pos one_lt_two) (by positivity))

lemma qOf_lt_half (m : ℝ) : qOf m < 1 / 2 :=
  lt_of_le_of_lt (min_le_left _ _) (by norm_num)

lemma exp_mul_qOf_lt_two {m : ℝ} (hm : 0 < m) : Real.exp (m * qOf m) < 2 := by
  have hle : m * qOf m ≤ m * (Real.log 2 / (2 * m)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le
  have hsimp : m * (Real.log 2 / (2 * m)) = Real.log 2 / 2 := by field_simp
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc Real.exp (m * qOf m) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

/-- The `ExteriorComparisonSystem` on the concrete law `μ_k`, centers `x ∈ ℤ³`, cube events and
finite exterior cylinder events, from (I2) and the printed Theorem 3.1 estimate (I4) at the single
rate `ν' = m / (1 + 2 ρ) ∈ (ν, m)`.

The fields `U = V = J = e^{-m s}` are auxiliary transport functions carrying the printed estimate
into the interface; they are NOT the paper's Section 3.2 `U, V, J`. -/
noncomputable def extSystem {reg : Regime} {seq : RegimeSequence reg}
    (m ν : ℝ) (hm : 0 < m) (hν0 : 0 < ν) (hνm : ν < m)
    (μ : ℕ → MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    (hprob : ∀ k, MeasureTheory.IsProbabilityMeasure (μ k))
    (hI2 : ∀ (k : ℕ) (B U : Finset (ℤ × ℤ × ℤ)), Disjoint B U →
        (∀ (i : SpinConfig ↥B) (j : SpinConfig ↥U),
          0 < (μ k {σ | (∀ v : ↥B, σ v.1 = i v) ∧ (∀ v : ↥U, σ v.1 = j v)}).toReal) ∧
        ∃ (Ext : ℕ → Type) (_ : ∀ n, Fintype (Ext n)) (_ : ∀ n, DecidableEq (Ext n))
          (M_n : ∀ n, FiniteIsingModel (↥B ⊕ ↥U ⊕ Ext n)),
          ∀ (i : SpinConfig ↥B) (j : SpinConfig ↥U),
            Filter.Tendsto (fun n =>
              let B_fin : Finset (↥B ⊕ ↥U ⊕ Ext n) :=
                Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
              let U_fin : Finset (↥B ⊕ ↥U ⊕ Ext n) :=
                Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                  Sum.inr_injective.comp Sum.inl_injective⟩
              let i_fin : SpinConfig B_fin := fun v =>
                Sum.elim i (fun _ => false) v.1
              let j_fin : SpinConfig U_fin := fun v =>
                Sum.elim (fun _ => false) (Sum.elim j (fun _ => false)) v.1
              (M_n n).jointMarginalProb B_fin U_fin i_fin j_fin)
              Filter.atTop
              (nhds (μ k {σ | (∀ v : ↥B, σ v.1 = i v) ∧ (∀ v : ↥U, σ v.1 = j v)}).toReal))
    (C' : ℝ) (k0' : ℕ) (d0' : ℝ) (hC' : 0 < C')
    (hI4 : ∀ (k : ℕ) (d : ℝ), k0' ≤ k → d0' ≤ d →
      ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
        A ∈ EventB_Z3 (seq.R k) x → D ∈ FinCylU_Z3 (seq.R k) d x →
        0 < (μ k A).toReal → 0 < (μ k D).toReal →
        0 < (μ k (A ∩ D)).toReal ∧
        |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
          C' * Real.exp (-(m / (1 + 2 * rhoOf m ν)) * d)) :
    ExteriorComparisonSystem reg seq where
  m := m
  hm := hm
  b := 1
  hb := one_pos
  ν := ν
  hν0 := hν0
  hνm := hνm
  q := qOf m
  hq0 := qOf_pos hm
  hq_half := qOf_lt_half m
  hq_exp := exp_mul_qOf_lt_two hm
  K_loc := 1
  hK_pos := one_pos
  U := fun s => Real.exp (-m * s)
  V := fun s => Real.exp (-m * s)
  J := fun s => Real.exp (-m * s)
  U_nonneg := fun _ => (Real.exp_pos _).le
  V_nonneg := fun _ => (Real.exp_pos _).le
  U_init := 1
  V_init := 1
  U_init_nonneg := zero_le_one
  V_init_nonneg := zero_le_one
  U_base := fun s hs _ => Real.exp_le_one_iff.mpr (by nlinarith)
  V_base := fun s hs _ => Real.exp_le_one_iff.mpr (by nlinarith)
  C_J := 1
  C_J_nonneg := zero_le_one
  J_tail := fun s _ => (one_mul _).ge
  U_step := fun s _ => by linarith [Real.exp_pos (-m * (s - qOf m))]
  V_step := fun s _ => by linarith [Real.exp_pos (-m * (s - qOf m))]
  ρ := rhoOf m ν
  hρ0 := rhoOf_pos hν0 hνm
  hρ_quarter := rhoOf_lt_quarter m ν
  hνρ := nu_mul_rhoOf_lt hν0 hνm
  Ω := fun _ => (ℤ × ℤ × ℤ) → Bool
  instMS := fun _ => MeasurableSpace.pi
  prob := μ
  isProb := hprob
  Geom := fun _ _ => ℤ × ℤ × ℤ
  EventB := fun k _ x => EventB_Z3 (seq.R k) x
  FinCylU := fun k d x => FinCylU_Z3 (seq.R k) d x
  eventB_measurable := fun k _ x => eventB_Z3_measurable (seq.R k) x
  finCylU_algebra := fun k d x => finCylU_Z3_algebra (seq.R k) d x
  finCylU_measurable := fun k d x => finCylU_Z3_measurable (seq.R k) d x
  C_shell := 1
  C_shell_pos := one_pos
  M_term := C' * Real.exp C'
  M_term_pos := mul_pos hC' (Real.exp_pos C')
  d_shift := max (Nat.ceil d0') 2
  k_step := fun _ _ => k0'
  finite_cyl_ising_realization := by
    intro s hs α _ hα k d hk hd x A D hA hD hpA hpD
    have := hprob k
    exact realization_from_printed_estimate (d0' := d0') hm (rhoOf_pos hν0 hνm) hC' (seq.R_pos k)
      (μ k) (hI2 k) s hs α hα d hd x (fun hd0 => hI4 k d hk hd0 x) A D hA hD hpA hpD

end PieceB

/-! ### Part 5: Main theorem -/

/-- **Section 4, exterior-bound bridge (Section 3, Theorem 3.1 → Section 4 interface).**
Let `μ_k` be probability measures on `(ℤ × ℤ × ℤ) → Bool` with the product `σ`-algebra. Assume only:
- **(I2)** for every pair of disjoint finite sets `B, U ⊆ ℤ³` the joint marginal table of `μ_k` on
 `(B, U)` is strictly positive and is the entrywise limit of joint marginals of finite
 ferromagnetic Ising models on `B ⊕ U ⊕ Ext_n`;
- **(I4)** the printed Theorem 3.1 at `b = 1`, for every rate `ν' ∈ (0, m)`.

Then for every `0 < ν < m` there is an `ExteriorComparisonSystem reg seq` with parameters
`m`, `b = 1`, `ν` whose spin space, `σ`-algebra, law, geometry (centers `x ∈ ℤ³`), cube events and
finite exterior cylinder events are exactly the concrete ones above. (Fields whose type depends on
`E.Ω` or `E.Geom` are identified by `HEq`; `PieceB.extSystem` gives them definitionally.)

Construction: `ρ = min(1/8, (m - ν) / (4 ν))`, `ν' = m / (1 + 2 ρ) ∈ (ν, m)`,
`q = min(1/4, log 2 / (2 m))`, `K_loc = C_J = C_shell = U_init = V_init = 1`,
`M_term = C' e^{C'}`, `k_step = k0'` and `d_shift = max(⌈d0'⌉, 2)`, where the `2` makes `Q_R(x)`
disjoint from every exterior support.

The interface functions `U(s) = V(s) = J(s) = e^{-m s}` used here are auxiliary transport functions
that carry the printed Theorem 3.1 estimate into `ExteriorComparisonSystem`. They are NOT the
paper's Section 3.2 `U, V, J`, and Theorem 3.1 itself is an input here, not a conclusion. -/
theorem sec4_exterior_system_from_printed_thm31_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (m ν : ℝ) (hm : 0 < m) (hν0 : 0 < ν) (hνm : ν < m)
    -- Laws `μ_k` on the concrete spin space `ℤ³ → {-1, +1}` with the product `σ`-algebra
    (μ : ℕ → MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    (hprob : ∀ k, MeasureTheory.IsProbabilityMeasure (μ k))
    -- (I2) Finite marginals are strictly positive and are limits of finite ferromagnetic Ising marginals
    (hI2 : ∀ (k : ℕ) (B U : Finset (ℤ × ℤ × ℤ)), Disjoint B U →
        (∀ (i : SpinConfig ↥B) (j : SpinConfig ↥U),
          0 < (μ k {σ | (∀ v : ↥B, σ v.1 = i v) ∧ (∀ v : ↥U, σ v.1 = j v)}).toReal) ∧
        ∃ (Ext : ℕ → Type) (_ : ∀ n, Fintype (Ext n)) (_ : ∀ n, DecidableEq (Ext n))
          (M_n : ∀ n, FiniteIsingModel (↥B ⊕ ↥U ⊕ Ext n)),
          ∀ (i : SpinConfig ↥B) (j : SpinConfig ↥U),
            Filter.Tendsto (fun n =>
              let B_fin : Finset (↥B ⊕ ↥U ⊕ Ext n) :=
                Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
              let U_fin : Finset (↥B ⊕ ↥U ⊕ Ext n) :=
                Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                  Sum.inr_injective.comp Sum.inl_injective⟩
              let i_fin : SpinConfig B_fin := fun v =>
                Sum.elim i (fun _ => false) v.1
              let j_fin : SpinConfig U_fin := fun v =>
                Sum.elim (fun _ => false) (Sum.elim j (fun _ => false)) v.1
              (M_n n).jointMarginalProb B_fin U_fin i_fin j_fin)
              Filter.atTop
              (nhds (μ k {σ | (∀ v : ↥B, σ v.1 = i v) ∧ (∀ v : ↥U, σ v.1 = j v)}).toReal)) :
    -- Closed `ℓ∞`-cube `Q_r(x)`
    let cubePts : ℤ × ℤ × ℤ → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
      Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
        Finset.Icc (x.2.2 - r) (x.2.2 + r)
    -- Events determined by the spins in `Q_R(x)`
    let EventB_Z3 : ℕ → ℤ × ℤ × ℤ → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R x =>
      {A | ∃ Af : Finset (SpinConfig ↥(cubePts x R)),
        A = {σ | (fun v : ↥(cubePts x R) => σ v.1) ∈ Af}}
    -- Events determined by finitely many spins at Euclidean distance `≥ d R` from `x`
    let FinCylU_Z3 : ℕ → ℝ → ℤ × ℤ × ℤ → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
      {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
        (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
          ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
        D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
    -- (I4) Printed Theorem 3.1 at `b = 1`, for every rate `ν' ∈ (0, m)`
    (∀ ν' : ℝ, 0 < ν' → ν' < m →
      ∃ C' : ℝ, ∃ k0' : ℕ, ∃ d0' : ℝ, 0 < C' ∧ 1 ≤ d0' ∧
        ∀ (k : ℕ) (d : ℝ), k0' ≤ k → d0' ≤ d →
        ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
          A ∈ EventB_Z3 (seq.R k) x → D ∈ FinCylU_Z3 (seq.R k) d x →
          0 < (μ k A).toReal → 0 < (μ k D).toReal →
          0 < (μ k (A ∩ D)).toReal ∧
          |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
            C' * Real.exp (-ν' * d)) →
    -- Conclusion: an `ExteriorComparisonSystem` on exactly this law, geometry and these events
    ∃ E : ExteriorComparisonSystem reg seq,
      E.m = m ∧ E.b = 1 ∧ E.ν = ν ∧
      E.Ω = (fun _ => (ℤ × ℤ × ℤ) → Bool) ∧
      HEq E.instMS
        (fun _ : ℕ => (MeasurableSpace.pi : MeasurableSpace ((ℤ × ℤ × ℤ) → Bool))) ∧
      HEq E.prob μ ∧
      E.Geom = (fun _ _ => ℤ × ℤ × ℤ) ∧
      HEq E.EventB (fun (k : ℕ) (_ : ℝ) (x : ℤ × ℤ × ℤ) => EventB_Z3 (seq.R k) x) ∧
      HEq E.FinCylU (fun (k : ℕ) (d : ℝ) (x : ℤ × ℤ × ℤ) => FinCylU_Z3 (seq.R k) d x) := by
  intro cubePts EventB_Z3 FinCylU_Z3 hI4
  have hρ0 : 0 < PieceB.rhoOf m ν := PieceB.rhoOf_pos hν0 hνm
  have hρc : 0 < 1 + 2 * PieceB.rhoOf m ν := by linarith
  have hrate_lt : m / (1 + 2 * PieceB.rhoOf m ν) < m := div_lt_self hm (by linarith)
  obtain ⟨C', k0', d0', hC', _, hbound⟩ :=
    hI4 (m / (1 + 2 * PieceB.rhoOf m ν)) (div_pos hm hρc) hrate_lt
  exact ⟨PieceB.extSystem m ν hm hν0 hνm μ hprob hI2 C' k0' d0' hC' hbound,
    rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl⟩

end IsingStableParticles.Proofs
