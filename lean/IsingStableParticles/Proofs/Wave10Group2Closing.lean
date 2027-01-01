-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs

import IsingStableParticles.Proofs.FiniteIsing
import IsingStableParticles.Proofs.Wave9PieceABulkMatch
import IsingStableParticles.Proofs.Wave10Group2P1Constants
import IsingStableParticles.Proofs.Wave10Group2P2MuRecurrences
import IsingStableParticles.Proofs.Wave10Group2P3JBounds
import IsingStableParticles.Proofs.Wave10Group2P5aLocalTest
import IsingStableParticles.Proofs.Wave10Group2P5bTreeToThm31
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3, closing theorem: printed Theorem 3.1 from the inputs `(J1)`–`(J7)`

Joins the six Section 3 pieces, with no new `Defs`:

1. **Geometry.** Euclidean distances between cubes, and the two pairs of sets on which Huang's
 comparison `(J5)` is used, both with ratio `√3`.
2. **The law `μ k`.** `(J1)` in the form used by `Wave10Group2P2MuRecurrences`, block-spin covariances as sums of pair
 covariances, and the bounds `0 ≤ Cov(σ_i, σ_j) ≤ G_c (i - j)` in the limit `n → ∞`.
3. **Free cubes.** The local test `(3.2)` for the model with its field, from `(J4b)` and Section 3.1 local test.
4. **One scale.** `Wave10Group2P2MuRecurrences` gives the bounds and recurrences for `U`, `V` at one scale `k`.
5. **All scales.** `Wave10Group2P3JBounds` turns them into `(3.5)`, and the patch tree of Section 3.3 gives Theorem 3.1.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-- The Euclidean distance on `ℤ³`, written out as in the theorem statement. -/
local notation "eucl(" u ", " v ")" =>
  Real.sqrt (((Prod.fst u - Prod.fst v : ℤ) : ℝ) ^ 2 +
    ((Prod.fst (Prod.snd u) - Prod.fst (Prod.snd v) : ℤ) : ℝ) ^ 2 +
    ((Prod.snd (Prod.snd u) - Prod.snd (Prod.snd v) : ℤ) : ℝ) ^ 2)

/-! ### Part 1: geometry of cubes -/

section Geometry

private lemma g2c_eucl_eq_dist (u v : ℤ × ℤ × ℤ) :
    eucl(u, v) = dist (!₂[(u.1 : ℝ), (u.2.1 : ℝ), (u.2.2 : ℝ)] : EuclideanSpace ℝ (Fin 3))
      !₂[(v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ)] := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]

private lemma g2c_eucl_triangle (u v w : ℤ × ℤ × ℤ) :
    eucl(u, w) ≤ eucl(u, v) + eucl(v, w) := by
  rw [g2c_eucl_eq_dist, g2c_eucl_eq_dist, g2c_eucl_eq_dist]
  exact dist_triangle _ _ _

private lemma g2c_eucl_comm (u v : ℤ × ℤ × ℤ) : eucl(u, v) = eucl(v, u) := by
  rw [g2c_eucl_eq_dist, g2c_eucl_eq_dist, dist_comm]

private lemma g2c_eucl_self (u : ℤ × ℤ × ℤ) : eucl(u, u) = 0 := by
  rw [g2c_eucl_eq_dist, dist_self]

/-- `|z - 0| = |z|` in coordinates. -/
private lemma g2c_eucl_zero (z : ℤ × ℤ × ℤ) :
    eucl(z, (0 : ℤ × ℤ × ℤ)) = Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) := by
  simp

/-- A site of the cube of radius `r` about `c` is at Euclidean distance at most `√3 r` from `c`. -/
private lemma g2c_eucl_le_of_mem {c x : ℤ × ℤ × ℤ} {r : ℕ} (hx : x ∈ PieceA.cubePts c r) :
    eucl(x, c) ≤ Real.sqrt 3 * (r : ℝ) := by
  have hsq : ∀ t : ℤ, |t| ≤ (r : ℤ) → (t : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := fun t ht => by
    exact_mod_cast sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  obtain ⟨h1, h2, h3⟩ := PieceA.mem_cubePts.mp hx
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith [hsq _ h1, hsq _ h2, hsq _ h3]

/-- Two sites of a cube of radius `r` are at Euclidean distance at most `2 √3 r`. -/
private lemma g2c_eucl_diam {c u v : ℤ × ℤ × ℤ} {r : ℕ} (hu : u ∈ PieceA.cubePts c r)
    (hv : v ∈ PieceA.cubePts c r) : eucl(u, v) ≤ 2 * (Real.sqrt 3 * (r : ℝ)) := by
  have h1 := g2c_eucl_triangle u c v
  have h2 := g2c_eucl_le_of_mem hv
  rw [g2c_eucl_comm] at h2
  linarith [g2c_eucl_le_of_mem hu]

/-- Each coordinate difference is at most the Euclidean distance. -/
private lemma g2c_abs_coord_le (u v : ℤ × ℤ × ℤ) :
    ((|u.1 - v.1| : ℤ) : ℝ) ≤ eucl(u, v) ∧ ((|u.2.1 - v.2.1| : ℤ) : ℝ) ≤ eucl(u, v) ∧
      ((|u.2.2 - v.2.2| : ℤ) : ℝ) ≤ eucl(u, v) := by
  have h1 := sq_nonneg ((u.1 - v.1 : ℤ) : ℝ)
  have h2 := sq_nonneg ((u.2.1 - v.2.1 : ℤ) : ℝ)
  have h3 := sq_nonneg ((u.2.2 - v.2.2 : ℤ) : ℝ)
  refine ⟨?_, ?_, ?_⟩ <;> rw [Int.cast_abs] <;> refine Real.abs_le_sqrt ?_ <;> linarith

/-- A site of the cube of radius `r` and a face site of the concentric cube of radius `r'` are at
Euclidean distance at least `r' - r`. -/
private lemma g2c_sub_le_of_face {x u v : ℤ × ℤ × ℤ} {r r' : ℕ} (hu : u ∈ PieceA.cubePts x r)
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
  obtain ⟨d1, d2, d3⟩ := g2c_abs_coord_le u v
  rcases (Finset.mem_filter.mp hv).2 with hh | hh | hh
  exacts [hcoord h1 hh d1, hcoord h2 hh d2, hcoord h3 hh d3]

/-- The distance of the centers `0`, `z` is at most the distance of two points of the cubes plus the
two half-diagonals. -/
private lemma g2c_center_dist_le {z x y : ℤ × ℤ × ℤ} {r r' : ℕ} (hx : x ∈ PieceA.cubePts z r)
    (hy : y ∈ PieceA.cubePts (0, 0, 0) r') :
    eucl(z, (0 : ℤ × ℤ × ℤ)) ≤
      eucl(x, y) + Real.sqrt 3 * (r : ℝ) + Real.sqrt 3 * (r' : ℝ) := by
  have h1 := g2c_eucl_triangle z x (0 : ℤ × ℤ × ℤ)
  have h2 := g2c_eucl_triangle x y (0 : ℤ × ℤ × ℤ)
  have h3 := g2c_eucl_le_of_mem hx
  have h4 : eucl(y, (0 : ℤ × ℤ × ℤ)) ≤ Real.sqrt 3 * (r' : ℝ) := g2c_eucl_le_of_mem hy
  rw [g2c_eucl_comm] at h3
  linarith

private lemma g2c_cubePts_mono (x : ℤ × ℤ × ℤ) {r r' : ℕ} (h : r ≤ r') :
    PieceA.cubePts x r ⊆ PieceA.cubePts x r' := by
  intro y hy
  rw [PieceA.mem_cubePts] at hy ⊢
  have h' : (r : ℤ) ≤ (r' : ℤ) := Int.ofNat_le.mpr h
  exact ⟨hy.1.trans h', hy.2.1.trans h', hy.2.2.trans h'⟩

private lemma g2c_eventually_subset (S : Finset (ℤ × ℤ × ℤ)) :
    ∀ᶠ n : ℕ in Filter.atTop, S ⊆ PieceA.cubePts (0, 0, 0) n := by
  filter_upwards [Filter.eventually_ge_atTop
    (S.sup fun i => i.1.natAbs + i.2.1.natAbs + i.2.2.natAbs)] with n hn i hi
  have h := (Finset.le_sup (f := fun i : ℤ × ℤ × ℤ => i.1.natAbs + i.2.1.natAbs + i.2.2.natAbs)
    hi).trans hn
  rw [PieceA.mem_cubePts]
  simp only [abs_le, sub_zero] at h ⊢
  omega

/-- `|Q_a(w)| = (2 a + 1) ^ 3`, so all cubes of radius `a` have the same number of sites. -/
private lemma g2c_card_cube (w : ℤ × ℤ × ℤ) (a : ℕ) :
    (PieceA.cubePts w a).card = (2 * a + 1) ^ 3 := by
  have hside : ∀ t : ℤ, (Finset.Icc (t - (a : ℤ)) (t + (a : ℤ))).card = 2 * a + 1 := by
    intro t
    rw [Int.card_Icc]
    omega
  simp only [PieceA.cubePts, Finset.card_product, hside]
  ring

private lemma g2c_one_le_sqrt_three : 1 ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)

/-- First use of `(J5)`: `Q_r(z)` against the faces of `Q_{3 r}(z)`. -/
private lemma g2c_ratio_faces {z u u' x y : ℤ × ℤ × ℤ} {r r' : ℕ} (hr : r' = 3 * r)
    (hu : u ∈ PieceA.cubePts z r) (hu' : u' ∈ PieceA.cubePts z r)
    (hx : x ∈ PieceA.cubePts z r) (hy : y ∈ PieceA.cubeFaces z r') :
    2 * (r : ℝ) ≤ eucl(x, y) ∧ eucl(u, u') ≤ Real.sqrt 3 * eucl(x, y) := by
  have h1 := g2c_sub_le_of_face hx hy
  have hr' : (r' : ℝ) = 3 * (r : ℝ) := by exact_mod_cast hr
  rw [hr'] at h1
  have h2 : 2 * (r : ℝ) ≤ eucl(x, y) := by linarith
  refine ⟨h2, (g2c_eucl_diam hu hu').trans ?_⟩
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 3)
  linarith

/-- Second use of `(J5)`: `B_z` against `B_0` when `|z| ≥ R / 2`. -/
private lemma g2c_ratio_blocks {z u u' x y : ℤ × ℤ × ℤ} {a : ℕ} {R lam : ℝ} (hR : 0 < R)
    (haR : (a : ℝ) ≤ lam * R) (hlam8 : Real.sqrt 3 * lam ≤ 1 / 8)
    (hz : (1 / 2 : ℝ) * R ≤ eucl(z, (0 : ℤ × ℤ × ℤ)))
    (hu : u ∈ PieceA.cubePts z a) (hu' : u' ∈ PieceA.cubePts z a)
    (hx : x ∈ PieceA.cubePts z a) (hy : y ∈ PieceA.cubePts (0, 0, 0) a) :
    R / 4 ≤ eucl(x, y) ∧ eucl(u, u') ≤ Real.sqrt 3 * eucl(x, y) := by
  have hside : Real.sqrt 3 * (a : ℝ) ≤ R / 8 := by
    have h1 := mul_le_mul_of_nonneg_left haR (Real.sqrt_nonneg 3)
    have h2 := mul_le_mul_of_nonneg_right hlam8 hR.le
    linarith
  have h1 := g2c_center_dist_le hx hy
  have h2 : R / 4 ≤ eucl(x, y) := by linarith
  refine ⟨h2, ?_⟩
  have h3 := g2c_eucl_diam hu hu'
  have h4 := le_mul_of_one_le_left (h2.trans' (by positivity)) g2c_one_le_sqrt_three
  linarith

/-- For `|z| ≥ R` the enlarged cube `Q_{L a}(z)` does not meet `B_0`. -/
private lemma g2c_disjoint_far {z x : ℤ × ℤ × ℤ} {L a : ℕ} {R lam : ℝ} (hR : 0 < R)
    (haR : (a : ℝ) ≤ lam * R) (hsep : (4 * (L : ℝ) + 1) * Real.sqrt 3 * lam < 1 / 2)
    (hz : R ≤ eucl(z, (0 : ℤ × ℤ × ℤ))) (hx : x ∈ PieceA.cubePts z (L * a)) :
    x ∉ PieceA.cubePts (0, 0, 0) a := by
  intro hx0
  have h1 := g2c_center_dist_le hx hx0
  rw [g2c_eucl_self, Nat.cast_mul] at h1
  have h2 : (4 * (L : ℝ) + 1) * Real.sqrt 3 * (a : ℝ) ≤
      (4 * (L : ℝ) + 1) * Real.sqrt 3 * (lam * R) := mul_le_mul_of_nonneg_left haR (by positivity)
  have h3 := mul_lt_mul_of_pos_right hsep hR
  have h4 : 0 ≤ Real.sqrt 3 * ((L : ℝ) * (a : ℝ)) := by positivity
  linarith

end Geometry

/-! ### Part 2: the law of the spins on `ℤ³` -/

section Law

/-- `4 (P(σ_i = σ_j = +) - P(σ_i = +) P(σ_j = +))`, the covariance of two spins under `μ`. -/
private noncomputable def g2cPair (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    (i j : ℤ × ℤ × ℤ) : ℝ :=
  4 * ((μ {σ | σ i = true ∧ σ j = true}).toReal -
    (μ {σ | σ i = true}).toReal * (μ {σ | σ j = true}).toReal)

/-- `Cov_μ(F, G)`. -/
private noncomputable def g2cCov (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    (F G : ((ℤ × ℤ × ℤ) → Bool) → ℝ) : ℝ :=
  (∫ σ, F σ * G σ ∂μ) - (∫ σ, F σ ∂μ) * (∫ σ, G σ ∂μ)

/-- `D_μ(F, B)`, the oscillation of the conditional mean of `F` across the constant pins of `B`. -/
private noncomputable def g2cOsc (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    (F : ((ℤ × ℤ × ℤ) → Bool) → ℝ) (B : Finset (ℤ × ℤ × ℤ)) : ℝ :=
  (∫ σ in {σ | ∀ i ∈ B, σ i = true}, F σ ∂μ) / (μ {σ | ∀ i ∈ B, σ i = true}).toReal -
    (∫ σ in {σ | ∀ i ∈ B, σ i = false}, F σ ∂μ) / (μ {σ | ∀ i ∈ B, σ i = false}).toReal

/-- The normalized block spin `(∑_{i ∈ B} σ_i) / (|B| √A_a)`. -/
private noncomputable def g2cZ (A_a : ℝ) (B : Finset (ℤ × ℤ × ℤ)) (σ : (ℤ × ℤ × ℤ) → Bool) : ℝ :=
  (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A_a)

/-- The normalized pin weight `± 1_{B = e} / μ(B = e)`. -/
private noncomputable def g2cW (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    (B : Finset (ℤ × ℤ × ℤ)) (e : Bool) (σ : (ℤ × ℤ × ℤ) → Bool) : ℝ :=
  spinVal e * (if ∀ i ∈ B, σ i = e then 1 else 0) / (μ {σ | ∀ i ∈ B, σ i = e}).toReal

/-- `U_μ(z) = D_μ(Z_0, B_z)` with blocks of radius `a`. -/
private noncomputable def g2cU (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)) (a : ℕ) (A_a : ℝ)
    (z : ℤ × ℤ × ℤ) : ℝ :=
  g2cOsc μ (g2cZ A_a (PieceA.cubePts (0, 0, 0) a)) (PieceA.cubePts z a)

/-- `V_μ(z) = max_e D_μ(W_e, B_z)` with blocks of radius `a`. -/
private noncomputable def g2cV (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)) (a : ℕ)
    (z : ℤ × ℤ × ℤ) : ℝ :=
  max (g2cOsc μ (g2cW μ (PieceA.cubePts (0, 0, 0) a) true) (PieceA.cubePts z a))
    (g2cOsc μ (g2cW μ (PieceA.cubePts (0, 0, 0) a) false) (PieceA.cubePts z a))

/-- `J_μ(z) = Cov_μ(Z_0, Z_z)` with blocks of radius `a`. -/
private noncomputable def g2cJ (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)) (a : ℕ) (A_a : ℝ)
    (z : ℤ × ℤ × ℤ) : ℝ :=
  g2cCov μ (g2cZ A_a (PieceA.cubePts (0, 0, 0) a)) (g2cZ A_a (PieceA.cubePts z a))

variable (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)) [MeasureTheory.IsProbabilityMeasure μ]

private lemma g2c_integrable_spin (i : ℤ × ℤ × ℤ) :
    MeasureTheory.Integrable (fun σ : (ℤ × ℤ × ℤ) → Bool => spinVal (σ i)) μ :=
  MeasureTheory.Integrable.comp_measurable (f := fun σ : (ℤ × ℤ × ℤ) → Bool => σ i)
    (g := spinVal) MeasureTheory.Integrable.of_finite (measurable_pi_apply i)

private lemma g2c_integrable_pair (i j : ℤ × ℤ × ℤ) :
    MeasureTheory.Integrable
      (fun σ : (ℤ × ℤ × ℤ) → Bool => spinVal (σ i) * spinVal (σ j)) μ :=
  MeasureTheory.Integrable.comp_measurable (f := fun σ : (ℤ × ℤ × ℤ) → Bool => (σ i, σ j))
    (g := fun p : Bool × Bool => spinVal p.1 * spinVal p.2) MeasureTheory.Integrable.of_finite
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

omit [MeasureTheory.IsProbabilityMeasure μ] in
private lemma g2c_integral_ind {E : Set ((ℤ × ℤ × ℤ) → Bool)} (hE : MeasurableSet E) :
    ∫ σ, E.indicator (fun _ => (1 : ℝ)) σ ∂μ = (μ E).toReal := by
  rw [MeasureTheory.integral_indicator hE, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  rfl

private lemma g2c_measurable_plus (i : ℤ × ℤ × ℤ) :
    MeasurableSet {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true} :=
  measurableSet_eq_fun (measurable_pi_apply i) measurable_const

/-- `E σ_i = 2 P(σ_i = +) - 1`. -/
private lemma g2c_integral_spin (i : ℤ × ℤ × ℤ) :
    ∫ σ, spinVal (σ i) ∂μ = 2 * (μ {σ | σ i = true}).toReal - 1 := by
  have hpt : ∀ σ : (ℤ × ℤ × ℤ) → Bool, spinVal (σ i) =
      2 * {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true}.indicator (fun _ => (1 : ℝ)) σ - 1 := by
    intro σ
    cases h : σ i <;> simp [spinVal, h]
    norm_num
  have hint : MeasureTheory.Integrable
      ({σ : (ℤ × ℤ × ℤ) → Bool | σ i = true}.indicator fun _ => (1 : ℝ)) μ :=
    (MeasureTheory.integrable_const 1).indicator (g2c_measurable_plus i)
  simp only [hpt]
  rw [MeasureTheory.integral_sub (hint.const_mul 2) (MeasureTheory.integrable_const 1),
    MeasureTheory.integral_const_mul, g2c_integral_ind μ (g2c_measurable_plus i)]
  simp

/-- `E σ_i σ_j - E σ_i E σ_j` is the pair covariance. -/
private lemma g2c_pair_eq (i j : ℤ × ℤ × ℤ) :
    (∫ σ, spinVal (σ i) * spinVal (σ j) ∂μ) - (∫ σ, spinVal (σ i) ∂μ) * (∫ σ, spinVal (σ j) ∂μ) =
      g2cPair μ i j := by
  have hij : MeasurableSet {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true ∧ σ j = true} :=
    (g2c_measurable_plus i).inter (g2c_measurable_plus j)
  have hpt : ∀ σ : (ℤ × ℤ × ℤ) → Bool, spinVal (σ i) * spinVal (σ j) =
      4 * {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true ∧ σ j = true}.indicator (fun _ => (1 : ℝ)) σ -
        spinVal (σ i) - spinVal (σ j) - 1 := by
    intro σ
    cases h : σ i <;> cases h' : σ j <;> simp [spinVal, h, h']
    norm_num
  have hint : MeasureTheory.Integrable
      ({σ : (ℤ × ℤ × ℤ) → Bool | σ i = true ∧ σ j = true}.indicator fun _ => (1 : ℝ)) μ :=
    (MeasureTheory.integrable_const 1).indicator hij
  have hpair : ∫ σ, spinVal (σ i) * spinVal (σ j) ∂μ =
      4 * (μ {σ | σ i = true ∧ σ j = true}).toReal - (∫ σ, spinVal (σ i) ∂μ) -
        (∫ σ, spinVal (σ j) ∂μ) - 1 := by
    have h1 := MeasureTheory.integral_sub (hint.const_mul 4) (g2c_integrable_spin μ i)
    have h2 := MeasureTheory.integral_sub ((hint.const_mul 4).sub (g2c_integrable_spin μ i))
      (g2c_integrable_spin μ j)
    have h3 := MeasureTheory.integral_sub (((hint.const_mul 4).sub (g2c_integrable_spin μ i)).sub
      (g2c_integrable_spin μ j)) (MeasureTheory.integrable_const 1)
    simp only [Pi.sub_apply] at h2 h3
    simp only [hpt]
    rw [h3, h2, h1, MeasureTheory.integral_const_mul, g2c_integral_ind μ hij]
    simp
  rw [hpair, g2c_integral_spin, g2c_integral_spin]
  unfold g2cPair
  ring

/-- The covariance of two block spins is the normalized double sum of the pair covariances. -/
private lemma g2c_cov_blocks (A_a : ℝ) (B B' : Finset (ℤ × ℤ × ℤ)) :
    g2cCov μ (g2cZ A_a B) (g2cZ A_a B') =
      (∑ i ∈ B, ∑ j ∈ B', g2cPair μ i j) /
        (((B.card : ℝ) * Real.sqrt A_a) * ((B'.card : ℝ) * Real.sqrt A_a)) := by
  unfold g2cCov g2cZ
  simp only [div_mul_div_comm, MeasureTheory.integral_div, Finset.sum_mul_sum]
  rw [MeasureTheory.integral_finsetSum _ fun i _ => MeasureTheory.integrable_finsetSum _
      fun j _ => g2c_integrable_pair μ i j,
    MeasureTheory.integral_finsetSum _ fun i _ => g2c_integrable_spin μ i,
    MeasureTheory.integral_finsetSum _ fun i _ => g2c_integrable_spin μ i,
    ← sub_div, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [MeasureTheory.integral_finsetSum _ fun j _ => g2c_integrable_pair μ i j,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => g2c_pair_eq μ i j

/-- `J_μ(z)` in the form used by `Wave10Group2P3JBounds`. -/
private lemma g2c_J_eq (a : ℕ) (A_a : ℝ) (z : ℤ × ℤ × ℤ) :
    g2cJ μ a A_a z =
      (∑ i ∈ PieceA.cubePts (0, 0, 0) a, ∑ j ∈ PieceA.cubePts z a, g2cPair μ i j) /
        ((((PieceA.cubePts (0, 0, 0) a).card : ℝ) * Real.sqrt A_a) ^ 2) := by
  unfold g2cJ
  rw [g2c_cov_blocks, g2c_card_cube z, g2c_card_cube (0, 0, 0), sq]

private lemma g2c_measurable_pin (B : Finset (ℤ × ℤ × ℤ)) (e : Bool) :
    MeasurableSet {σ : (ℤ × ℤ × ℤ) → Bool | ∀ i ∈ B, σ i = e} := by
  have h := PieceA.measurableSet_pin B fun _ => e
  simpa only [Subtype.forall] using h

omit [MeasureTheory.IsProbabilityMeasure μ] in
/-- `D_μ(W_e, B)` is, up to the sign of `e`, the difference of normalized joint probabilities. -/
private lemma g2c_osc_pinWeight (B₀ B : Finset (ℤ × ℤ × ℤ)) (e : Bool) :
    g2cOsc μ (g2cW μ B₀ e) B = spinVal e *
      ((μ ({σ | ∀ i ∈ B₀, σ i = e} ∩ {σ | ∀ i ∈ B, σ i = true})).toReal /
          ((μ {σ | ∀ i ∈ B₀, σ i = e}).toReal * (μ {σ | ∀ i ∈ B, σ i = true}).toReal) -
        (μ ({σ | ∀ i ∈ B₀, σ i = e} ∩ {σ | ∀ i ∈ B, σ i = false})).toReal /
          ((μ {σ | ∀ i ∈ B₀, σ i = e}).toReal * (μ {σ | ∀ i ∈ B, σ i = false}).toReal)) := by
  have hW : ∀ σ, g2cW μ B₀ e σ = (spinVal e / (μ {σ | ∀ i ∈ B₀, σ i = e}).toReal) *
      {σ : (ℤ × ℤ × ℤ) → Bool | ∀ i ∈ B₀, σ i = e}.indicator (fun _ => (1 : ℝ)) σ := by
    intro σ
    unfold g2cW
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    ring
  have hset : ∀ b : Bool, ∫ σ in {σ | ∀ i ∈ B, σ i = b}, g2cW μ B₀ e σ ∂μ =
      (spinVal e / (μ {σ | ∀ i ∈ B₀, σ i = e}).toReal) *
        (μ ({σ | ∀ i ∈ B₀, σ i = e} ∩ {σ | ∀ i ∈ B, σ i = b})).toReal := by
    intro b
    simp only [hW]
    rw [MeasureTheory.integral_const_mul, g2c_integral_ind _ (g2c_measurable_pin B₀ e),
      MeasureTheory.Measure.restrict_apply (g2c_measurable_pin B₀ e)]
  unfold g2cOsc
  rw [hset, hset]
  ring

end Law

/-! ### Part 3: free cubes -/

section FreeCube

/-- The free nearest-neighbor model on `Q_n(0)` with an arbitrary external field. -/
private def g2cField (β : ℝ) (hβ : 0 ≤ β) (n : ℕ)
    (h_ext : ↥(PieceA.cubePts (0, 0, 0) n) → ℝ) :
    FiniteIsingModel ↥(PieceA.cubePts (0, 0, 0) n) :=
  { PieceA.freeCubeModel (0, 0, 0) n β 0 hβ with h := h_ext }

/-- The vertices of `Q_n(0)` that lie in `B`. -/
private def g2cSites (n : ℕ) (B : Finset (ℤ × ℤ × ℤ)) :
    Finset ↥(PieceA.cubePts (0, 0, 0) n) :=
  Finset.univ.filter fun v => v.1 ∈ B

/-- The normalized block spin of `B_w` read inside `Q_n(0)`. -/
private noncomputable def g2cZn (n a : ℕ) (A_a : ℝ) (w : ℤ × ℤ × ℤ)
    (σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n)) : ℝ :=
  (∑ v ∈ g2cSites n (PieceA.cubePts w a), spinVal (σ v)) /
    (((g2cSites n (PieceA.cubePts w a)).card : ℝ) * Real.sqrt A_a)

/-- The normalized pin weight of `B_0` read inside `Q_n(0)`. -/
private noncomputable def g2cWn (n a : ℕ) (M : FiniteIsingModel ↥(PieceA.cubePts (0, 0, 0) n))
    (e : Bool) (σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n)) : ℝ :=
  spinVal e * (if ∀ v : ↥(g2cSites n (PieceA.cubePts (0, 0, 0) a)), σ v.1 = e then 1 else 0) /
    ∑ ρ ∈ pinConfigs (g2cSites n (PieceA.cubePts (0, 0, 0) a)) (fun _ => e), M.prob ρ

/-- `(J2)`: in every field, and after any pins, pair covariances lie between `0` and `G_c`. -/
private def G2cPairBounds (G_c : ℤ × ℤ × ℤ → ℝ) (β : ℝ) (hβ : 0 ≤ β) : Prop :=
  ∀ (n : ℕ) (h_ext : ↥(PieceA.cubePts (0, 0, 0) n) → ℝ),
    (∀ i j : ↥(PieceA.cubePts (0, 0, 0) n),
      0 ≤ (g2cField β hβ n h_ext).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
      (g2cField β hβ n h_ext).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤
        G_c (i.1 - j.1)) ∧
    (∀ (C : Finset ↥(PieceA.cubePts (0, 0, 0) n)) (τ : SpinConfig C)
      (i j : ↥(PieceA.cubePts (0, 0, 0) n)),
      0 ≤ (g2cField β hβ n h_ext).condExpect C τ (fun σ =>
        (spinVal (σ i) - (g2cField β hβ n h_ext).condExpect C τ fun σ' => spinVal (σ' i)) *
        (spinVal (σ j) - (g2cField β hβ n h_ext).condExpect C τ fun σ' => spinVal (σ' j))) ∧
      (g2cField β hβ n h_ext).condExpect C τ (fun σ =>
        (spinVal (σ i) - (g2cField β hβ n h_ext).condExpect C τ fun σ' => spinVal (σ' i)) *
        (spinVal (σ j) - (g2cField β hβ n h_ext).condExpect C τ fun σ' => spinVal (σ' j))) ≤
        G_c (i.1 - j.1))

/-- The cube sums of `G_c`: the output of Clause 1 of Section 3.1 local test at every radius. -/
private def G2cCubeSums (G_c : ℤ × ℤ × ℤ → ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ z : ℤ × ℤ × ℤ,
    (∑ i ∈ PieceA.cubePts z d, ∑ j ∈ PieceA.cubePts z d, G_c (i - j)) ≤ Real.exp 6 * s d ^ 2

/-- The property of `lam` in Clause 2 of Section 3.1 local test: the interior field can be restored. -/
private def G2cFieldRestore (C_s c_S C_A p_plus u lam η K : ℝ) (L : ℕ) : Prop :=
  ∀ (R a : ℕ) (A_a A_La A_R s_a s_La S h_int : ℝ),
    3 ≤ R → 1 ≤ a → (a : ℝ) ≤ lam * (R : ℝ) →
    0 < A_a → 0 < A_La → 0 < A_R → 0 < s_a → 0 < s_La → 0 < S →
    s_a ≤ C_s * (a : ℝ) ^ 3 * Real.sqrt A_a →
    s_La ≤ C_s * ((L * a : ℕ) : ℝ) ^ 3 * Real.sqrt A_La →
    c_S * (R : ℝ) ^ 3 * Real.sqrt A_R ≤ S →
    A_La / A_R ≤ C_A * ((R : ℝ) / ((L * a : ℕ) : ℝ)) ^ p_plus →
    |h_int| ≤ |u| / S →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (M₀ : FiniteIsingModel V)
      (B LB : Finset V), B ⊆ LB → (a : ℝ) ^ 3 ≤ (B.card : ℝ) →
      (∀ i ∈ LB, M₀.h i = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ K_pair : V → V → ℝ,
        (∑ i ∈ LB, ∑ j ∈ LB, K_pair i j) ≤ Real.exp 6 * s_La ^ 2 ∧
        (∑ i ∈ B, ∑ j ∈ B, K_pair i j) ≤ Real.exp 6 * s_a ^ 2 ∧
        (∀ i ∈ LB, ∀ j ∈ LB,
          (tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) t).cov
            (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ K_pair i j) ∧
        (∀ e : Bool, ∀ i ∈ LB, ∀ j ∈ LB,
          (tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) t).condExpect B
            (fun _ => e) (fun σ =>
              (spinVal (σ i) - (tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0)
                t).condExpect B (fun _ => e) fun σ' => spinVal (σ' i)) *
              (spinVal (σ j) - (tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0)
                t).condExpect B (fun _ => e) fun σ' => spinVal (σ' j))) ≤ K_pair i j)) →
      ∀ F : SpinConfig V → ℝ, Monotone F →
        M₀.pinOsc F B ≤ (η / 2) * M₀.pinOsc F LB +
          K * M₀.cov F (fun σ => (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A_a)) →
        (tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) 1).pinOsc F B ≤
          η * (tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) 1).pinOsc F LB +
          K * (tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) 1).cov F
            (fun σ => (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A_a))

/-- `(3.2)` with constants `η`, `K` at `B_z ⊆ Q_{r}(z)` under the model `M` on `Q_n(0)`. -/
private def G2cLocalTest (n a r : ℕ) (A_a η K : ℝ) (z : ℤ × ℤ × ℤ)
    (M : FiniteIsingModel ↥(PieceA.cubePts (0, 0, 0) n))
    (F : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) → ℝ) : Prop :=
  M.pinOsc F (g2cSites n (PieceA.cubePts z a)) ≤
    η * M.pinOsc F (g2cSites n (PieceA.cubePts z r)) + K * M.cov F (g2cZn n a A_a z)

private lemma g2c_mem_sites {n : ℕ} {B : Finset (ℤ × ℤ × ℤ)}
    {v : ↥(PieceA.cubePts (0, 0, 0) n)} : v ∈ g2cSites n B ↔ v.1 ∈ B := by
  simp only [g2cSites, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A sum over `B ⊆ Q_n(0)` is the sum over the corresponding vertices of `Q_n(0)`. -/
private lemma g2c_sum_sites {n : ℕ} {B : Finset (ℤ × ℤ × ℤ)}
    (hB : B ⊆ PieceA.cubePts (0, 0, 0) n) (g : ℤ × ℤ × ℤ → ℝ) :
    ∑ v ∈ g2cSites n B, g v.1 = ∑ i ∈ B, g i :=
  Finset.sum_bij (fun v _ => v.1) (fun _ hv => g2c_mem_sites.mp hv)
    (fun _ _ _ _ hvw => Subtype.ext hvw)
    (fun i hi => ⟨⟨i, hB hi⟩, g2c_mem_sites.mpr hi, rfl⟩) fun _ _ => rfl

private lemma g2c_card_sites {n : ℕ} {B : Finset (ℤ × ℤ × ℤ)}
    (hB : B ⊆ PieceA.cubePts (0, 0, 0) n) : ((g2cSites n B).card : ℝ) = (B.card : ℝ) := by
  simpa using g2c_sum_sites hB fun _ => 1

/-- A cube of radius `a` inside `Q_n(0)` has at least `a ^ 3` vertices. -/
private lemma g2c_cube_le_card {n a : ℕ} {z : ℤ × ℤ × ℤ}
    (hB : PieceA.cubePts z a ⊆ PieceA.cubePts (0, 0, 0) n) :
    (a : ℝ) ^ 3 ≤ ((g2cSites n (PieceA.cubePts z a)).card : ℝ) := by
  rw [g2c_card_sites hB, g2c_card_cube]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg a) (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]) 3

/-- `(J2)` and the cube sums give the kernel bounds needed for P1 and P5a in any field. -/
private lemma g2c_pair_kernel {G_c : ℤ × ℤ × ℤ → ℝ} {s : ℕ → ℝ} {β : ℝ} {hβ : 0 ≤ β}
    (hJ2 : G2cPairBounds G_c β hβ) (hsum : G2cCubeSums G_c s) {n r a : ℕ} {z : ℤ × ℤ × ℤ}
    (hr : 1 ≤ r) (ha : 1 ≤ a) (har : a ≤ r)
    (hn : PieceA.cubePts z r ⊆ PieceA.cubePts (0, 0, 0) n) :
    ∃ K_pair : ↥(PieceA.cubePts (0, 0, 0) n) → ↥(PieceA.cubePts (0, 0, 0) n) → ℝ,
      (∑ i ∈ g2cSites n (PieceA.cubePts z r), ∑ j ∈ g2cSites n (PieceA.cubePts z r),
        K_pair i j) ≤ Real.exp 6 * s r ^ 2 ∧
      (∑ i ∈ g2cSites n (PieceA.cubePts z a), ∑ j ∈ g2cSites n (PieceA.cubePts z a),
        K_pair i j) ≤ Real.exp 6 * s a ^ 2 ∧
      ∀ h_ext : ↥(PieceA.cubePts (0, 0, 0) n) → ℝ,
        (∀ i j, (g2cField β hβ n h_ext).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤
          K_pair i j) ∧
        ∀ (C : Finset ↥(PieceA.cubePts (0, 0, 0) n)) (τ : SpinConfig C) (i j),
          (g2cField β hβ n h_ext).condExpect C τ (fun σ =>
            (spinVal (σ i) - (g2cField β hβ n h_ext).condExpect C τ fun σ' => spinVal (σ' i)) *
            (spinVal (σ j) - (g2cField β hβ n h_ext).condExpect C τ fun σ' => spinVal (σ' j))) ≤
            K_pair i j := by
  have hcube : ∀ d : ℕ, 1 ≤ d → d ≤ r →
      (∑ i ∈ g2cSites n (PieceA.cubePts z d), ∑ j ∈ g2cSites n (PieceA.cubePts z d),
        G_c (i.1 - j.1)) ≤ Real.exp 6 * s d ^ 2 := by
    intro d hd hdr
    have hdn := (g2c_cubePts_mono z hdr).trans hn
    rw [g2c_sum_sites hdn fun i => ∑ j ∈ g2cSites n (PieceA.cubePts z d), G_c (i - j.1)]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) (hsum d hd z)
    exact g2c_sum_sites hdn fun j => G_c (i - j)
  exact ⟨fun i j => G_c (i.1 - j.1), hcube r hr le_rfl, hcube a ha har, fun h_ext =>
    ⟨fun i j => ((hJ2 n h_ext).1 i j).2, fun C τ i j => ((hJ2 n h_ext).2 C τ i j).2⟩⟩

/-- `(3.2)` in the free cube with its uniform field: `(J4b)` for the model without field on
`Q_{L a}(z)`, followed by the restoration of that field. -/
private lemma g2c_local_test {G_c : ℤ × ℤ × ℤ → ℝ} {A s : ℕ → ℝ}
    {β h S lam C_s c_S C_A p_plus u η K : ℝ} {hβ : 0 ≤ β} {R L a n : ℕ} {z : ℤ × ℤ × ℤ}
    (hrestore : G2cFieldRestore C_s c_S C_A p_plus u lam η K L)
    (hJ2 : G2cPairBounds G_c β hβ) (hsum : G2cCubeSums G_c s)
    (hR : 3 ≤ R) (hL : 1 ≤ L) (ha : 1 ≤ a) (haR : (a : ℝ) ≤ lam * (R : ℝ))
    (hpos : ∀ l : ℕ, 1 ≤ l → 0 < A l ∧ 0 < s l) (hS : 0 < S)
    (hs : ∀ l : ℕ, 1 ≤ l → s l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l))
    (hSR : c_S * (R : ℝ) ^ 3 * Real.sqrt (A R) ≤ S)
    (hAR : A (L * a) / A R ≤ C_A * ((R : ℝ) / ((L * a : ℕ) : ℝ)) ^ p_plus)
    (hh : |h| ≤ |u| / S)
    (hn : PieceA.cubePts z (L * a) ⊆ PieceA.cubePts (0, 0, 0) n)
    (h23 : ∀ h_ext : ↥(PieceA.cubePts (0, 0, 0) n) → ℝ,
      (∀ v : ↥(PieceA.cubePts (0, 0, 0) n), v.1 ∈ PieceA.cubePts z (L * a) → h_ext v = 0) →
      ∀ F : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) → ℝ, Monotone F →
        (∀ σ₁ σ₂, (∀ v, v ∉ g2cSites n (PieceA.cubePts z (L * a)) → σ₁ v = σ₂ v) →
          F σ₁ = F σ₂) →
        G2cLocalTest n a (L * a) (A a) (η / 2) K z (g2cField β hβ n h_ext) F)
    (F : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) → ℝ) (hF : Monotone F)
    (hFoff : ∀ σ₁ σ₂, (∀ v, v ∉ g2cSites n (PieceA.cubePts z (L * a)) → σ₁ v = σ₂ v) →
      F σ₁ = F σ₂) :
    G2cLocalTest n a (L * a) (A a) η K z (PieceA.freeCubeModel (0, 0, 0) n β h hβ) F := by
  have hLa : 1 ≤ L * a := Nat.mul_pos hL ha
  have haL : a ≤ L * a := Nat.le_mul_of_pos_left a hL
  let h₀ : ↥(PieceA.cubePts (0, 0, 0) n) → ℝ :=
    fun v => if v.1 ∈ PieceA.cubePts z (L * a) then 0 else h
  let f : ↥(PieceA.cubePts (0, 0, 0) n) → ℝ :=
    fun v => if v ∈ g2cSites n (PieceA.cubePts z (L * a)) then h else 0
  have hh₀ : ∀ v : ↥(PieceA.cubePts (0, 0, 0) n), v.1 ∈ PieceA.cubePts z (L * a) → h₀ v = 0 :=
    fun v hv => ite_eq_left hv
  have htilt : ∀ t : ℝ, tiltedFiniteIsing (g2cField β hβ n h₀) f t =
      g2cField β hβ n fun v => h₀ v + t * f v := fun _ => rfl
  have hfull : tiltedFiniteIsing (g2cField β hβ n h₀) f 1 =
      PieceA.freeCubeModel (0, 0, 0) n β h hβ := by
    rw [htilt]
    refine congrArg (g2cField β hβ n) (funext fun v => ?_)
    by_cases hv : v.1 ∈ PieceA.cubePts z (L * a) <;> simp [h₀, f, g2c_mem_sites, hv]
  obtain ⟨K_pair, hK1, hK2, hK3⟩ := g2c_pair_kernel hJ2 hsum hLa ha haL hn
  have hres := hrestore R a (A a) (A (L * a)) (A R) (s a) (s (L * a)) S h hR ha haR
    (hpos a ha).1 (hpos _ hLa).1 (hpos R (by omega)).1 (hpos a ha).2 (hpos _ hLa).2 hS
    (hs a ha) (hs _ hLa) hSR hAR hh (g2cField β hβ n h₀) (g2cSites n (PieceA.cubePts z a))
    (g2cSites n (PieceA.cubePts z (L * a)))
    (fun v hv => g2c_mem_sites.mpr (g2c_cubePts_mono z haL (g2c_mem_sites.mp hv)))
    (g2c_cube_le_card ((g2c_cubePts_mono z haL).trans hn))
    (fun v hv => hh₀ v (g2c_mem_sites.mp hv))
    (fun t _ => ⟨K_pair, hK1, hK2, fun i _ j _ => (hK3 fun v => h₀ v + t * f v).1 i j,
      fun e i _ j _ => (hK3 fun v => h₀ v + t * f v).2 _ (fun _ => e) i j⟩)
    F hF (h23 h₀ hh₀ F hF hFoff)
  have hres' : G2cLocalTest n a (L * a) (A a) η K z
    (tiltedFiniteIsing (g2cField β hβ n h₀) f 1) F := hres
  rwa [hfull] at hres'

/-- The normalized spin sum over a finite set is increasing. -/
private lemma g2c_spinSum_monotone {V : Type} (B : Finset V) {d : ℝ} (hd : 0 ≤ d) :
    Monotone fun σ : SpinConfig V => (∑ v ∈ B, spinVal (σ v)) / d := by
  intro σ₁ σ₂ hle
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) hd
  have hv := hle v
  revert hv
  unfold spinVal
  cases σ₁ v <;> cases σ₂ v <;> simp

/-- The signed indicator of a constant pin, divided by a nonnegative number, is increasing. -/
private lemma g2c_pinWeight_monotone {V : Type} (B : Finset V) (e : Bool)
    [DecidablePred fun σ : SpinConfig V => ∀ v : ↥B, σ v.1 = e] {d : ℝ} (hd : 0 ≤ d) :
    Monotone fun σ : SpinConfig V =>
      spinVal e * (if ∀ v : ↥B, σ v.1 = e then 1 else 0) / d := by
  intro σ₁ σ₂ hle
  refine div_le_div_of_nonneg_right ?_ hd
  cases e with
  | true =>
    have himp : (∀ v : ↥B, σ₁ v.1 = true) → ∀ v : ↥B, σ₂ v.1 = true := fun h1 v =>
      top_le_iff.mp ((h1 v).symm.le.trans (hle v.1))
    simp only [spinVal, ↓reduceIte, one_mul]
    by_cases h1 : ∀ v : ↥B, σ₁ v.1 = true
    · rw [ite_eq_left h1, ite_eq_left (himp h1)]
    · rw [ite_eq_right h1]
      exact ite_nonneg zero_le_one le_rfl
  | false =>
    have himp : (∀ v : ↥B, σ₂ v.1 = false) → ∀ v : ↥B, σ₁ v.1 = false := fun h2 v =>
      le_bot_iff.mp ((hle v.1).trans (h2 v).le)
    simp only [spinVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    by_cases h2 : ∀ v : ↥B, σ₂ v.1 = false
    · rw [ite_eq_left h2, ite_eq_left (himp h2)]
    · rw [ite_eq_right h2, neg_zero]
      exact neg_nonpos.mpr (ite_nonneg zero_le_one le_rfl)

private lemma g2c_Zn_monotone (n a : ℕ) (A_a : ℝ) (w : ℤ × ℤ × ℤ) :
    Monotone (g2cZn n a A_a w) :=
  g2c_spinSum_monotone _ (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg A_a))

private lemma g2c_Zn_local (n a : ℕ) (A_a : ℝ) (w : ℤ × ℤ × ℤ)
    (σ₁ σ₂ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n))
    (hσ : ∀ v ∈ g2cSites n (PieceA.cubePts w a), σ₁ v = σ₂ v) :
    g2cZn n a A_a w σ₁ = g2cZn n a A_a w σ₂ := by
  have hsum : ∑ v ∈ g2cSites n (PieceA.cubePts w a), spinVal (σ₁ v) =
      ∑ v ∈ g2cSites n (PieceA.cubePts w a), spinVal (σ₂ v) :=
    Finset.sum_congr rfl fun v hv => congrArg spinVal (hσ v hv)
  unfold g2cZn
  rw [hsum]

private lemma g2c_Wn_monotone (n a : ℕ) (M : FiniteIsingModel ↥(PieceA.cubePts (0, 0, 0) n))
    (e : Bool) : Monotone (g2cWn n a M e) :=
  g2c_pinWeight_monotone _ e (Finset.sum_nonneg fun ρ _ => (finiteIsing_prob_pos M ρ).le)

private lemma g2c_Wn_local (n a : ℕ) (M : FiniteIsingModel ↥(PieceA.cubePts (0, 0, 0) n))
    (e : Bool) (σ₁ σ₂ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n))
    (hσ : ∀ v ∈ g2cSites n (PieceA.cubePts (0, 0, 0) a), σ₁ v = σ₂ v) :
    g2cWn n a M e σ₁ = g2cWn n a M e σ₂ := by
  have hiff : (∀ v : ↥(g2cSites n (PieceA.cubePts (0, 0, 0) a)), σ₁ v.1 = e) ↔
      ∀ v : ↥(g2cSites n (PieceA.cubePts (0, 0, 0) a)), σ₂ v.1 = e :=
    forall_congr' fun v => by rw [hσ v.1 v.2]
  unfold g2cWn
  simp only [hiff]

end FreeCube

/-! ### Part 4: one scale -/

section OneScale

/-- `(J1)` at one scale, in the form used by `Wave10Group2P2MuRecurrences`: positive finite marginals, invariance under
translations and `x ↦ -x`, and exhaustion by the free cubes `Q_n(0)`. -/
private structure G2cLaw (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)) (β h : ℝ)
    (hβ : 0 ≤ β) : Prop where
  pos : ∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool),
    0 < (μ {σ | ∀ i ∈ U, σ i = u i}).toReal
  translate : ∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool) (t : ℤ × ℤ × ℤ),
    μ {σ | ∀ i ∈ U, σ (i + t) = u i} = μ {σ | ∀ i ∈ U, σ i = u i}
  invert : ∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool),
    μ {σ | ∀ i ∈ U, σ (-i) = u i} = μ {σ | ∀ i ∈ U, σ i = u i}
  exhaust : ∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool), Filter.Tendsto
    (fun n => ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) =>
      ∀ v, v.1 ∈ U → σ v = u v.1), (PieceA.freeCubeModel (0, 0, 0) n β h hβ).prob σ)
    Filter.atTop (nhds (μ {σ | ∀ i ∈ U, σ i = u i}).toReal)

variable (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)) [MeasureTheory.IsProbabilityMeasure μ]
  {β h : ℝ} {hβ : 0 ≤ β}

/-- The cylinder statements of `(J1)`, read on assignments of all of `ℤ³`. -/
private lemma g2c_law_of_J1
    (hpos : ∀ (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
      0 < (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal)
    (htrans : ∀ (shift : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
      (μ {σ | ∀ v : ↥S,
        σ (v.1.1 + shift.1, v.1.2.1 + shift.2.1, v.1.2.2 + shift.2.2) = τ v}).toReal =
        (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal)
    (hinv : ∀ (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
      (μ {σ | ∀ v : ↥S, σ (-v.1.1, -v.1.2.1, -v.1.2.2) = τ v}).toReal =
        (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal)
    (hconv : ∀ S : Finset (ℤ × ℤ × ℤ),
      ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ PieceA.cubePts (0, 0, 0) n) ∧
        ∀ τ : SpinConfig ↥S, Filter.Tendsto (fun n =>
          if hS : S ⊆ PieceA.cubePts (0, 0, 0) n then
            ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) =>
              ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v), (PieceA.freeCubeModel (0, 0, 0) n β h hβ).prob σ
          else 0) Filter.atTop (nhds (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal)) :
    G2cLaw μ β h hβ := by
  have hset : ∀ (site : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ) (U : Finset (ℤ × ℤ × ℤ))
      (u : ℤ × ℤ × ℤ → Bool), {σ : (ℤ × ℤ × ℤ) → Bool | ∀ v : ↥U, σ (site v.1) = u v.1} =
        {σ | ∀ i ∈ U, σ (site i) = u i} := fun site U u =>
    Set.ext fun σ => ⟨fun hσ i hi => hσ ⟨i, hi⟩, fun hσ v => hσ v.1 v.2⟩
  have heq : ∀ {E E' : Set ((ℤ × ℤ × ℤ) → Bool)}, (μ E).toReal = (μ E').toReal → μ E = μ E' :=
    fun hE => (ENNReal.toReal_eq_toReal_iff' (MeasureTheory.measure_ne_top μ _)
      (MeasureTheory.measure_ne_top μ _)).mp hE
  refine ⟨fun U u => ?_, fun U u t => heq ?_, fun U u => heq ?_, fun U u => ?_⟩
  · exact (hpos U fun v => u v.1).trans_eq
      (congrArg (fun E => (μ E).toReal) (hset (fun i => i) U u))
  · rw [← hset (fun i => i + t), ← hset fun i => i]
    exact htrans t U fun v => u v.1
  · rw [← hset (fun i => -i), ← hset fun i => i]
    exact hinv U fun v => u v.1
  · rw [← hset fun i => i]
    obtain ⟨n0, hsub, hlim⟩ := hconv U
    refine (hlim fun v => u v.1).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n0] with n hn
    rw [dite_eq_left (hsub n hn)]
    refine Finset.sum_congr (Finset.filter_congr fun σ _ => ?_) fun _ _ => rfl
    exact ⟨fun hσ v hv => hσ ⟨v.1, hv⟩, fun hσ v => hσ ⟨v.1, hsub n hn v.2⟩ v.2⟩

/-- `0 ≤ Cov_μ(σ_i, σ_j) ≤ G_c (i - j)`, the limit of `(J2)` along the free cubes. -/
private lemma g2c_pair_bounds {G_c : ℤ × ℤ × ℤ → ℝ} (hlaw : G2cLaw μ β h hβ)
    (hJ2 : G2cPairBounds G_c β hβ) (i j : ℤ × ℤ × ℤ) :
    0 ≤ g2cPair μ i j ∧ g2cPair μ i j ≤ G_c (i - j) := by
  have hlim := (group2P2_cube_limits μ (fun n => PieceA.freeCubeModel (0, 0, 0) n β h hβ)
    hlaw.exhaust hlaw.pos {i} {j} 1).2.2.1
  have heq : g2cCov μ (g2cZ 1 {i}) (g2cZ 1 {j}) = g2cPair μ i j := by
    rw [g2c_cov_blocks]
    simp
  have h0 : 0 ≤ g2cCov μ (g2cZ 1 {i}) (g2cZ 1 {j}) := hlim.2
  refine ⟨heq ▸ h0, heq ▸ ?_⟩
  refine le_of_tendsto hlim.1 ?_
  filter_upwards [g2c_eventually_subset {i, j}] with n hn
  have hi : i ∈ PieceA.cubePts (0, 0, 0) n := hn (by simp)
  have hj : j ∈ PieceA.cubePts (0, 0, 0) n := hn (by simp)
  have hs : ∀ (w : ℤ × ℤ × ℤ) (hw : w ∈ PieceA.cubePts (0, 0, 0) n),
      (Finset.univ.filter fun v : ↥(PieceA.cubePts (0, 0, 0) n) =>
        v.1 ∈ ({w} : Finset (ℤ × ℤ × ℤ))) = {⟨w, hw⟩} := by
    intro w hw
    ext v
    simp [Subtype.ext_iff]
  simp only [hs i hi, hs j hj, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one,
    Real.sqrt_one, mul_one, div_one]
  exact ((hJ2 n fun _ => h).1 ⟨i, hi⟩ ⟨j, hj⟩).2

/-- `Var_μ(Z_0) ≤ exp 6 * C_s ^ 2`, the limit of the variance cap of `Wave10Group2P1Constants`. -/
private lemma g2c_variance {G_c : ℤ × ℤ × ℤ → ℝ} {s : ℕ → ℝ} {A_a C_s : ℝ} {a : ℕ}
    (hlaw : G2cLaw μ β h hβ) (hJ2 : G2cPairBounds G_c β hβ) (hsum : G2cCubeSums G_c s)
    (ha : 1 ≤ a) (hA : 0 < A_a) (hs0 : 0 ≤ s a) (hC : 0 < C_s)
    (hs : s a ≤ C_s * (a : ℝ) ^ 3 * Real.sqrt A_a) :
    g2cCov μ (g2cZ A_a (PieceA.cubePts (0, 0, 0) a)) (g2cZ A_a (PieceA.cubePts (0, 0, 0) a)) ≤
      Real.exp 6 * C_s ^ 2 := by
  refine le_of_tendsto (group2P2_cube_limits μ
    (fun n => PieceA.freeCubeModel (0, 0, 0) n β h hβ) hlaw.exhaust hlaw.pos
    (PieceA.cubePts (0, 0, 0) a) (PieceA.cubePts (0, 0, 0) a) A_a).2.2.1.1 ?_
  filter_upwards [g2c_eventually_subset (PieceA.cubePts (0, 0, 0) a)] with n hn
  obtain ⟨K_pair, hK1, -, hK3⟩ := g2c_pair_kernel hJ2 hsum ha ha le_rfl hn
  exact ((sec3_group2_p1_variance_caps_and_lambda_choice_proof.1.2 _
    (PieceA.freeCubeModel (0, 0, 0) n β h hβ)).2.2 (g2cSites n (PieceA.cubePts (0, 0, 0) a))
    K_pair (s a) A_a C_s a hs0 hA hC ha hK1 hs (g2c_cube_le_card hn)).1
      fun i _ j _ => (hK3 fun _ => h).1 i j

/-- `(J5)` at the ratio `√3`, on every free cube. -/
private def G2cHuang (β h : ℝ) (hβ : 0 ≤ β) (c₁ : ℝ) : Prop :=
  ∀ (n : ℕ) (D S : Finset ↥(PieceA.cubePts (0, 0, 0) n)), Disjoint D S →
    (∀ u ∈ D, ∀ u' ∈ D, ∀ x ∈ D, ∀ y ∈ S, eucl(u.1, u'.1) ≤ Real.sqrt 3 * eucl(x.1, y.1)) →
    ∀ (e : Bool) (η : SpinConfig S),
      (PieceA.freeCubeModel (0, 0, 0) n β h hβ).condExpect S η
        (fun σ => if ∀ v : D, σ v.1 = e then
          (∑ ρ' ∈ pinConfigs D (fun _ => e),
            (PieceA.freeCubeModel (0, 0, 0) n β h hβ).prob ρ')⁻¹ else 0) ≤ c₁

/-- `(J5)` for two sets of sites at positive distance. -/
private lemma g2c_ratio_bound {c₁ t : ℝ} (hHuang : G2cHuang β h hβ c₁) (ht : 0 < t)
    {E D : Finset (ℤ × ℤ × ℤ)}
    (hED : ∀ u ∈ E, ∀ u' ∈ E, ∀ x ∈ E, ∀ y ∈ D,
      t ≤ eucl(x, y) ∧ eucl(u, u') ≤ Real.sqrt 3 * eucl(x, y))
    (n : ℕ) (e : Bool) (τ : SpinConfig ↥(g2cSites n D)) :
    (PieceA.freeCubeModel (0, 0, 0) n β h hβ).condExpect (g2cSites n D) τ
      (fun σ => if ∀ v : ↥(g2cSites n E), σ v.1 = e then
        (∑ ρ ∈ pinConfigs (g2cSites n E) (fun _ => e),
          (PieceA.freeCubeModel (0, 0, 0) n β h hβ).prob ρ)⁻¹ else 0) ≤ c₁ := by
  refine hHuang n (g2cSites n E) (g2cSites n D) (Finset.disjoint_left.mpr fun v hv hv' => ?_)
    (fun u hu u' hu' x hx y hy => (hED _ (g2c_mem_sites.mp hu) _ (g2c_mem_sites.mp hu') _
      (g2c_mem_sites.mp hx) _ (g2c_mem_sites.mp hy)).2) e τ
  have hvE := g2c_mem_sites.mp hv
  have h1 := (hED _ hvE _ hvE _ hvE _ (g2c_mem_sites.mp hv')).1
  rw [g2c_eucl_self] at h1
  exact absurd ht (not_lt.mpr h1)

/-- `Wave10Group2P2MuRecurrences` at one scale: signs, uniform bounds on `|z| ≥ R / 2`, and the recurrences for `U` and
`V` on `|z| ≥ R`. The local test is required for increasing functions of the spins in `B_0`. -/
private lemma g2c_one_scale {R L a : ℕ} {A_a lam c₁ S C_m C_Z C_Z1 K : ℝ}
    (hlaw : G2cLaw μ β h hβ) (hR : 3 ≤ R) (hL : 1 ≤ L) (ha : 1 ≤ a)
    (haR : (a : ℝ) ≤ lam * (R : ℝ)) (hsep : (4 * (L : ℝ) + 1) * Real.sqrt 3 * lam < 1 / 2)
    (hlam8 : Real.sqrt 3 * lam ≤ 1 / 8) (hK : 0 ≤ K) (hc₁ : 0 < c₁)
    (hHuang : G2cHuang β h hβ c₁)
    (htest : ∀ z : ℤ × ℤ × ℤ, (R : ℝ) ≤ eucl(z, (0 : ℤ × ℤ × ℤ)) → ∀ᶠ n in Filter.atTop,
      ∀ F : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) → ℝ, Monotone F →
        (∀ σ₁ σ₂, (∀ v ∈ g2cSites n (PieceA.cubePts (0, 0, 0) a), σ₁ v = σ₂ v) →
          F σ₁ = F σ₂) →
        G2cLocalTest n a (L * a) A_a (1 / (4 * (c₁ * 6 * (6 * (L : ℝ) + 1) ^ 2))) K z
          (PieceA.freeCubeModel (0, 0, 0) n β h hβ) F)
    (hmag : ∀ i : ℤ × ℤ × ℤ,
      |2 * (μ {σ | σ i = true}).toReal - 1| ≤ C_m * S / (R : ℝ) ^ 3)
    (hvar : g2cCov μ (g2cZ A_a (PieceA.cubePts (0, 0, 0) a))
      (g2cZ A_a (PieceA.cubePts (0, 0, 0) a)) ≤ C_Z)
    (hC_Z1 : C_m * S / ((R : ℝ) ^ 3 * Real.sqrt A_a) + Real.sqrt C_Z ≤ C_Z1) :
    (∀ z, 0 ≤ g2cU μ a A_a z ∧ 0 ≤ g2cV μ a z) ∧
    (∀ z : ℤ × ℤ × ℤ, (1 / 2 : ℝ) * (R : ℝ) ≤ eucl(z, (0 : ℤ × ℤ × ℤ)) →
      g2cU μ a A_a z ≤ 2 * c₁ * C_Z1 ∧ g2cV μ a z ≤ 2 * c₁) ∧
    (∀ z : ℤ × ℤ × ℤ, (R : ℝ) ≤ eucl(z, (0 : ℤ × ℤ × ℤ)) →
      g2cU μ a A_a z ≤ (1 / 4 : ℝ) * sSup (g2cU μ a A_a '' {w : ℤ × ℤ × ℤ |
        eucl(w, z) ≤ 3 * Real.sqrt 3 * (L : ℝ) * lam * (R : ℝ)}) + K * g2cJ μ a A_a z ∧
      g2cV μ a z ≤ (1 / 4 : ℝ) * sSup (g2cV μ a '' {w : ℤ × ℤ × ℤ |
        eucl(w, z) ≤ 3 * Real.sqrt 3 * (L : ℝ) * lam * (R : ℝ)}) + K * g2cU μ a A_a z) := by
  have hR0 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hLa : (0 : ℝ) < ((L * a : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hL ha
  have htest' : ∀ z : ℤ × ℤ × ℤ,
      (R : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
      ∀ᶠ n in Filter.atTop,
        G2cLocalTest n a (L * a) A_a (1 / (4 * (c₁ * 6 * (6 * (L : ℝ) + 1) ^ 2))) K z
          (PieceA.freeCubeModel (0, 0, 0) n β h hβ) (g2cZn n a A_a (0, 0, 0)) ∧
        ∀ e : Bool, G2cLocalTest n a (L * a) A_a (1 / (4 * (c₁ * 6 * (6 * (L : ℝ) + 1) ^ 2))) K z
          (PieceA.freeCubeModel (0, 0, 0) n β h hβ) (g2cWn n a
            (PieceA.freeCubeModel (0, 0, 0) n β h hβ) e) := by
    intro z hz
    filter_upwards [htest z (hz.trans_eq (g2c_eucl_zero z).symm)] with n hn
    exact ⟨hn _ (g2c_Zn_monotone n a A_a _) (g2c_Zn_local n a A_a _),
      fun e => hn _ (g2c_Wn_monotone n a _ e) (g2c_Wn_local n a _ e)⟩
  have hfaces := fun (z : ℤ × ℤ × ℤ)
      (_ : (R : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2)) =>
    Filter.Eventually.of_forall (f := Filter.atTop) fun n =>
      g2c_ratio_bound hHuang (by positivity : (0 : ℝ) < 2 * ((L * a : ℕ) : ℝ))
        (E := PieceA.cubePts z (L * a)) (D := PieceA.cubeFaces z (3 * L * a))
        (fun u hu u' hu' x hx y hy => g2c_ratio_faces (Nat.mul_assoc 3 L a) hu hu' hx hy) n
  have hblocks := fun (z : ℤ × ℤ × ℤ) (hz : (1 / 2 : ℝ) * (R : ℝ) ≤
      Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2)) =>
    Filter.Eventually.of_forall (f := Filter.atTop) fun n =>
      g2c_ratio_bound hHuang (by positivity : (0 : ℝ) < (R : ℝ) / 4)
        (E := PieceA.cubePts z a) (D := PieceA.cubePts (0, 0, 0) a)
        (fun u hu u' hu' x hx y hy => g2c_ratio_blocks hR0 haR hlam8
          (hz.trans_eq (g2c_eucl_zero z).symm) hu hu' hx hy) n
  have hP2 := (sec3_group2_p2_mu_uv_recurrences_and_mbdd_proof.2 μ a A_a hlaw.translate
    hlaw.invert).2 R L lam β h K c₁ c₁ S C_m C_Z C_Z1 hβ hL ha haR hsep hK hc₁ hc₁.le
    hlaw.pos hlaw.exhaust
    htest' hfaces hblocks
    (fun i => (congrArg abs (g2c_integral_spin μ i)).trans_le (hmag i)) hvar hC_Z1
  obtain ⟨-, -, hnn, hbd, hrec⟩ := hP2
  refine ⟨fun z => ⟨(hnn z).1, (hnn z).2.1⟩,
    fun z hz => hbd z (hz.trans_eq (g2c_eucl_zero z)), fun z hz => ?_⟩
  simp only [Int.cast_sub]
  exact hrec z (hz.trans_eq (g2c_eucl_zero z))

end OneScale

/-! ### Part 5: bounds for `J` at one scale, and the constants -/

section JBounds

/-- The bump covariance of `(J7)` at one scale. -/
private noncomputable def g2cBump (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)) (R : ℕ)
    (S r_0 : ℝ) (φ : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  (1 / S ^ 2) * ∑ i ∈ PieceA.cubePts (0, 0, 0) (Nat.ceil (r_0 * (R : ℝ)) + 1),
    ∑ j ∈ PieceA.cubePts (Int.floor (x.1 * (R : ℝ)), Int.floor (x.2.1 * (R : ℝ)),
        Int.floor (x.2.2 * (R : ℝ))) (Nat.ceil (r_0 * (R : ℝ)) + 1),
      φ ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ)) *
      φ ((j.1 : ℝ) / (R : ℝ) - x.1, (j.2.1 : ℝ) / (R : ℝ) - x.2.1,
        (j.2.2 : ℝ) / (R : ℝ) - x.2.2) * g2cPair μ i j

/-- A bump supported in the ball of radius `r_0` vanishes at `(x - w) / R` for `x` outside the cube
of radius `r ≥ r_0 R` about `w`. -/
private lemma g2c_bump_zero {φ : ℝ × ℝ × ℝ → ℝ} {r_0 : ℝ} {R r : ℕ} (hR : (0 : ℝ) < (R : ℝ))
    (hr : r_0 * (R : ℝ) ≤ (r : ℝ))
    (hφ : ∀ x : ℝ × ℝ × ℝ, r_0 < Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) → φ x = 0)
    {w x : ℤ × ℤ × ℤ} (hx : x ∉ PieceA.cubePts w r) :
    φ (((x.1 - w.1 : ℤ) : ℝ) / (R : ℝ), ((x.2.1 - w.2.1 : ℤ) : ℝ) / (R : ℝ),
      ((x.2.2 - w.2.2 : ℤ) : ℝ) / (R : ℝ)) = 0 := by
  have hcoord : ∀ {t : ℤ} {D : ℝ}, ¬|t| ≤ (r : ℤ) → |(t : ℝ) / (R : ℝ)| ≤ D → r_0 < D := by
    intro t D ht hD
    have h1 : (r : ℝ) < |(t : ℝ)| := by exact_mod_cast not_le.mp ht
    rw [abs_div, abs_of_pos hR] at hD
    exact ((lt_div_iff₀ hR).mpr (hr.trans_lt h1)).trans_le hD
  refine hφ _ ?_
  have h1 := sq_nonneg (((x.1 - w.1 : ℤ) : ℝ) / (R : ℝ))
  have h2 := sq_nonneg (((x.2.1 - w.2.1 : ℤ) : ℝ) / (R : ℝ))
  have h3 := sq_nonneg (((x.2.2 - w.2.2 : ℤ) : ℝ) / (R : ℝ))
  rw [PieceA.mem_cubePts, not_and_or, not_and_or] at hx
  rcases hx with hx | hx | hx <;> refine hcoord hx (Real.abs_le_sqrt ?_) <;> linarith

/-- The two-cube sum of `(J7)` at the lattice displacement `z / R` is the sum over the union of the
two cubes used in `Wave10Group2P3JBounds`, because the bump vanishes outside the cubes. -/
private lemma g2c_bump_at_lattice (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    {φ : ℝ × ℝ × ℝ → ℝ} {r_0 S : ℝ} {R r : ℕ} (hR : (0 : ℝ) < (R : ℝ))
    (hr : r = Nat.ceil (r_0 * (R : ℝ)) + 1)
    (hφ : ∀ x : ℝ × ℝ × ℝ, r_0 < Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) → φ x = 0)
    (z : ℤ × ℤ × ℤ) :
    g2cBump μ R S r_0 φ ((z.1 : ℝ) / (R : ℝ), (z.2.1 : ℝ) / (R : ℝ), (z.2.2 : ℝ) / (R : ℝ)) =
      (1 / S ^ 2) * ∑ i ∈ PieceA.cubePts (0, 0, 0) r ∪ PieceA.cubePts z r,
        ∑ j ∈ PieceA.cubePts (0, 0, 0) r ∪ PieceA.cubePts z r,
          φ ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ)) *
            φ (((j.1 - z.1 : ℤ) : ℝ) / (R : ℝ), ((j.2.1 - z.2.1 : ℤ) : ℝ) / (R : ℝ),
              ((j.2.2 - z.2.2 : ℤ) : ℝ) / (R : ℝ)) * g2cPair μ i j := by
  have hrR : r_0 * (R : ℝ) ≤ (r : ℝ) := by
    rw [hr, Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans (by linarith)
  have hfl : ∀ t : ℤ, Int.floor ((t : ℝ) / (R : ℝ) * (R : ℝ)) = t := fun t => by
    rw [div_mul_cancel₀ _ hR.ne', Int.floor_intCast]
  have harg : ∀ t t' : ℤ, (t : ℝ) / (R : ℝ) - (t' : ℝ) / (R : ℝ) =
      ((t - t' : ℤ) : ℝ) / (R : ℝ) := fun t t' => by rw [Int.cast_sub, sub_div]
  unfold g2cBump
  simp only [hfl, harg, ← hr]
  refine congrArg (1 / S ^ 2 * ·) ?_
  have hout0 : ∀ i ∉ PieceA.cubePts (0, 0, 0) r,
      φ ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ)) = 0 := by
    intro i hi
    simpa using g2c_bump_zero hR hrR hφ hi
  rw [← Finset.sum_subset Finset.subset_union_left fun i _ hi => Finset.sum_eq_zero fun j _ => by
    rw [hout0 i hi, zero_mul, zero_mul]]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_subset Finset.subset_union_right
    fun j _ hj => ?_
  rw [g2c_bump_zero hR hrR hφ hj, mul_zero, zero_mul]

/-- Bound (a) of `Wave10Group2P3JBounds` for `J_μ`, with the bump covariance of `(J7)` at `r_0 = 1 / 4`. -/
private lemma g2c_J_le_bump (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure μ] {φ : ℝ × ℝ × ℝ → ℝ} {R a : ℕ}
    {lam S A_a A_R C C_ratio : ℝ} (hR : 1 ≤ R) (ha : 1 ≤ a) (hlam : 0 < lam)
    (haR : (a : ℝ) ≤ lam * (R : ℝ)) (hahalf : lam / 2 * (R : ℝ) ≤ (a : ℝ))
    (hlam4 : lam ≤ 1 / 4) (hlam8 : Real.sqrt 3 * lam ≤ 1 / 8) (hS : 0 < S) (hA : 0 < A_a)
    (hSR : S ≤ C * (R : ℝ) ^ 3 * Real.sqrt A_R) (hratio : A_R / A_a ≤ C_ratio)
    (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ1 : ∀ x : ℝ × ℝ × ℝ,
      Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) ≤ 1 / 4 / 2 → 1 ≤ φ x)
    (hφ : ∀ x : ℝ × ℝ × ℝ, 1 / 4 < Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) → φ x = 0)
    (hpair : ∀ i j, 0 ≤ g2cPair μ i j) (z : ℤ × ℤ × ℤ) :
    g2cJ μ a A_a z ≤ C ^ 2 * (2 / lam) ^ 6 * C_ratio *
      g2cBump μ R S (1 / 4) φ
        ((z.1 : ℝ) / (R : ℝ), (z.2.1 : ℝ) / (R : ℝ), (z.2.2 : ℝ) / (R : ℝ)) := by
  have hR0 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  obtain ⟨hmaj, hpre⟩ := sec3_group2_p3_j_bounds_and_shifted_35_proof.1 R a lam S A_a hR ha hlam
    haR hS hA
  have har : a ≤ Nat.ceil (1 / 4 * (R : ℝ)) + 1 := by
    have h1 : (a : ℝ) ≤ 1 / 4 * (R : ℝ) := haR.trans (mul_le_mul_of_nonneg_right hlam4 hR0.le)
    have h2 : (a : ℝ) ≤ ((Nat.ceil (1 / 4 * (R : ℝ)) : ℕ) : ℝ) := h1.trans (Nat.le_ceil _)
    exact (Nat.cast_le.mp h2).trans (Nat.le_succ _)
  rw [g2c_J_eq, g2c_bump_at_lattice μ hR0 rfl hφ z]
  exact hmaj φ (g2cPair μ) hφ0 (fun x hx => hφ1 x (hx.trans (hlam8.trans_eq (by norm_num))))
    hpair z _ (Finset.union_subset_union (g2c_cubePts_mono _ har) (g2c_cubePts_mono _ har)) _
    (hpre C A_R C_ratio hSR hratio hahalf)

/-- `G_c (i - j)` is at most a constant times `A R` when `R / 2 ≤ |i - j| < R`. -/
private lemma g2c_short_pair {G_c : ℤ × ℤ × ℤ → ℝ} {A : ℕ → ℝ} {C_G C_A p_plus : ℝ} {R : ℕ}
    (hR : 1 ≤ R) (hC_G : 0 < C_G) (hC_A : 0 < C_A) (hp : 0 < p_plus) (hA : 0 < A R)
    (hG : ∀ v : ℤ × ℤ × ℤ,
      G_c v ≤ C_G * A (max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))))
    (hratio : ∀ l L : ℕ, 1 ≤ l → l ≤ L →
      A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus)
    {i j : ℤ × ℤ × ℤ} (h1 : eucl(i, j) < (R : ℝ)) (h2 : (1 / 2 : ℝ) * (R : ℝ) ≤ eucl(i, j)) :
    G_c (i - j) ≤ C_G * C_A * (2 * Real.sqrt 3) ^ p_plus * A R := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = max 1 (max (i - j).1.natAbs
    (max (i - j).2.1.natAbs (i - j).2.2.natAbs)) := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := hd ▸ le_max_left _ _
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hcoord : ∀ t : ℤ, ((|t| : ℤ) : ℝ) ≤ eucl(i, j) → t.natAbs ≤ R := by
    intro t ht
    have h3 : |t| < (R : ℤ) := by exact_mod_cast ht.trans_lt h1
    rw [Int.abs_eq_natAbs] at h3
    omega
  obtain ⟨c1, c2, c3⟩ := g2c_abs_coord_le i j
  have hdR : d ≤ R := by
    rw [hd]
    exact max_le hR (max_le (hcoord _ c1) (max_le (hcoord _ c2) (hcoord _ c3)))
  have hmem : i ∈ PieceA.cubePts j d := by
    have hnat : ∀ t : ℤ, t.natAbs ≤ d → |t| ≤ (d : ℤ) := fun t ht => by
      rw [Int.abs_eq_natAbs]
      omega
    refine PieceA.mem_cubePts.mpr ⟨hnat _ ?_, hnat _ ?_, hnat _ ?_⟩ <;> rw [hd]
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hscale : (R : ℝ) / (d : ℝ) ≤ 2 * Real.sqrt 3 := by
    rw [div_le_iff₀ hd0]
    linarith [g2c_eucl_le_of_mem hmem]
  have hAd : A d ≤ C_A * (2 * Real.sqrt 3) ^ p_plus * A R := by
    refine (div_le_iff₀ hA).mp ((hratio d R hd1 hdR).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hscale hp.le) hC_A.le
  calc G_c (i - j) ≤ C_G * A d := hd ▸ hG (i - j)
    _ ≤ C_G * (C_A * (2 * Real.sqrt 3) ^ p_plus * A R) := mul_le_mul_of_nonneg_left hAd hC_G.le
    _ = C_G * C_A * (2 * Real.sqrt 3) ^ p_plus * A R := by ring

/-- The mean of the normalized block spin is bounded independently of the scale. -/
private lemma g2c_mean_cap {C_m C c_A S A_a A_R r : ℝ} (hC_m : 0 ≤ C_m) (hC : 0 ≤ C)
    (hA : 0 < A_a) (hr : 0 < r) (hS : S ≤ C * r ^ 3 * Real.sqrt A_R)
    (hratio : A_R / A_a ≤ 1 / c_A) :
    C_m * S / (r ^ 3 * Real.sqrt A_a) ≤ C_m * C / Real.sqrt c_A := by
  have hroot : 0 < Real.sqrt A_a := Real.sqrt_pos.mpr hA
  have hAR : Real.sqrt A_R ≤ Real.sqrt A_a / Real.sqrt c_A := by
    rw [← Real.sqrt_div hA.le]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hA] at hratio
    exact hratio.trans_eq (by ring)
  rw [div_le_iff₀ (by positivity)]
  calc C_m * S ≤ C_m * (C * r ^ 3 * (Real.sqrt A_a / Real.sqrt c_A)) :=
        mul_le_mul_of_nonneg_left
          (hS.trans (mul_le_mul_of_nonneg_left hAR (by positivity))) hC_m
    _ = C_m * C / Real.sqrt c_A * (r ^ 3 * Real.sqrt A_a) := by ring

/-- The difference of normalized joint probabilities in `(3.5)` is at most `V_μ`. -/
private lemma g2c_abs_le_V (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure μ] {β h : ℝ} {hβ : 0 ≤ β} (hlaw : G2cLaw μ β h hβ)
    (a : ℕ) (z : ℤ × ℤ × ℤ) (e : Bool) :
    |(μ ({σ | ∀ v : ↥(PieceA.cubePts (0, 0, 0) a), σ v.1 = e} ∩
          {σ | ∀ v : ↥(PieceA.cubePts z a), σ v.1 = true})).toReal /
        ((μ {σ | ∀ v : ↥(PieceA.cubePts (0, 0, 0) a), σ v.1 = e}).toReal *
          (μ {σ | ∀ v : ↥(PieceA.cubePts z a), σ v.1 = true}).toReal) -
      (μ ({σ | ∀ v : ↥(PieceA.cubePts (0, 0, 0) a), σ v.1 = e} ∩
          {σ | ∀ v : ↥(PieceA.cubePts z a), σ v.1 = false})).toReal /
        ((μ {σ | ∀ v : ↥(PieceA.cubePts (0, 0, 0) a), σ v.1 = e}).toReal *
          (μ {σ | ∀ v : ↥(PieceA.cubePts z a), σ v.1 = false}).toReal)| ≤ g2cV μ a z := by
  have hset : ∀ (B : Finset (ℤ × ℤ × ℤ)) (b : Bool),
      {σ : (ℤ × ℤ × ℤ) → Bool | ∀ v : ↥B, σ v.1 = b} = {σ | ∀ i ∈ B, σ i = b} := fun B b =>
    Set.ext fun σ => Subtype.forall
  have h0 : 0 ≤ g2cOsc μ (g2cW μ (PieceA.cubePts (0, 0, 0) a) e) (PieceA.cubePts z a) :=
    ((group2P2_cube_limits μ (fun n => PieceA.freeCubeModel (0, 0, 0) n β h hβ) hlaw.exhaust
      hlaw.pos (PieceA.cubePts (0, 0, 0) a) (PieceA.cubePts z a) 1).1 e).2
  have hle : g2cOsc μ (g2cW μ (PieceA.cubePts (0, 0, 0) a) e) (PieceA.cubePts z a) ≤
      g2cV μ a z := by
    cases e
    exacts [le_max_right _ _, le_max_left _ _]
  have hsign : |spinVal e| = 1 := by cases e <;> simp [spinVal]
  simp only [hset]
  refine le_trans (le_of_eq ?_) hle
  rw [← abs_of_nonneg h0, g2c_osc_pinWeight, abs_mul, hsign, one_mul]

end JBounds

/-! ### Part 6: `(3.5)` at all large scales -/

section Sharp

/-- The mesh `a = ⌊λ R⌋` satisfies `1 ≤ a` and `λ R / 2 ≤ a ≤ λ R` as soon as `λ R ≥ 2`. -/
private lemma g2c_mesh {lam R : ℝ} (hlam : 0 < lam) (hR : 2 / lam ≤ R) :
    1 ≤ Nat.floor (lam * R) ∧ lam / 2 * R ≤ (Nat.floor (lam * R) : ℝ) ∧
      (Nat.floor (lam * R) : ℝ) ≤ lam * R := by
  have h2 : 2 ≤ lam * R := by
    rw [div_le_iff₀ hlam] at hR
    linarith
  have h1 := Nat.lt_floor_add_one (lam * R)
  exact ⟨Nat.le_floor (by push_cast; linarith), by linarith, Nat.floor_le (by linarith)⟩

/-- `A R / A a ≤ 1 / c_A` for `a ≤ R`, because `A` is decreasing up to the constant `c_A`. -/
private lemma g2c_scale_monotone {A : ℕ → ℝ} {c_A p : ℝ} {a R : ℕ} (hc : 0 < c_A) (hp : 0 < p)
    (ha : 1 ≤ a) (haR : a ≤ R) (hAa : 0 < A a) (hAR : 0 < A R)
    (h : c_A * ((R : ℝ) / (a : ℝ)) ^ p ≤ A a / A R) : A R / A a ≤ 1 / c_A := by
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have h1 : 1 ≤ ((R : ℝ) / (a : ℝ)) ^ p :=
    Real.one_le_rpow ((one_le_div ha0).mpr (by exact_mod_cast haR)) hp.le
  have h2 : c_A ≤ A a / A R := (le_mul_of_one_le_right hc.le h1).trans h
  rw [div_le_div_iff₀ hAa hc, one_mul]
  rw [le_div_iff₀ hAR] at h2
  linarith

variable {G_c : ℤ × ℤ × ℤ → ℝ} {G_β : ℕ → ℤ × ℤ × ℤ → ℝ} {A : ℕ → ℝ}

/-- `(3.5)` for the laws `μ k`, from `(J1)`–`(J7)` in terms of the shared definitions. The constants
are chosen in the order `L`, `c₁`, `η = 1 / (4 C_L)`, `(δ, K, M_win)`, `c_δ`, `λ`, `k₁`, `C_P`. -/
private lemma g2c_sharp35 {reg : Regime} {seq : RegimeSequence reg} {m : ℝ} (hm : 0 < m)
    (μ : ℕ → MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [∀ k : ℕ, MeasureTheory.IsProbabilityMeasure (μ k)]
    (hlaw : ∀ k, G2cLaw (μ k) (seq.β k) (seq.h k) (seq.β_pos k).le)
    (hJ2 : ∀ k, G2cPairBounds G_c (seq.β k) (seq.β_pos k).le)
    {C_G c_A C_A p_minus p_plus c_s C_s c_S C_S : ℝ} (hC_G : 0 < C_G) (hc_A : 0 < c_A)
    (hC_A : 0 < C_A) (hpm : 0 < p_minus) (hpp0 : 0 < p_plus) (hpp : p_plus < 3 / 2)
    (hc_s : 0 < c_s) (hC_s : 0 < C_s) (hc_S : 0 < c_S) (hC_S : 0 < C_S)
    (hpos : ∀ l : ℕ, 1 ≤ l → 0 < A l ∧ 0 < seq.s_scale l)
    (hG : ∀ v : ℤ × ℤ × ℤ,
      G_c v ≤ C_G * A (max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))))
    (hratio : ∀ l L : ℕ, 1 ≤ l → l ≤ L →
      c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
      A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus)
    (hsum : G2cCubeSums G_c seq.s_scale)
    (hs : ∀ l : ℕ, 1 ≤ l → c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
      seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l))
    (hS : ∀ k : ℕ, c_S * seq.s_scale (seq.R k) ≤ seq.S k ∧
      seq.S k ≤ C_S * seq.s_scale (seq.R k))
    (hJ4a : ∀ δ : ℝ, 0 < δ → ∃ (c_δ : ℝ) (k_δ : ℕ), 0 < c_δ ∧
      ∀ k ≥ k_δ, ∀ v : ℤ × ℤ × ℤ, 1 ≤ max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs) →
        ((max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs) : ℕ) : ℝ) ≤ c_δ * (seq.R k : ℝ) →
        0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤
          δ * A (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)))
    {L : ℕ} (hL : 1 ≤ L)
    (hJ4b : ∀ a₀ : ℝ, 0 < a₀ → ∃ δ K M_win : ℝ, 0 < δ ∧ 0 < K ∧ 1 ≤ M_win ∧
      ∀ (k n a : ℕ) (z : ℤ × ℤ × ℤ), 1 ≤ a →
        (∀ v : ℤ × ℤ × ℤ, 1 ≤ max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs) →
          ((max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs) : ℕ) : ℝ) ≤
            M_win * ((L * a : ℕ) : ℝ) →
          0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤
            δ * A (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))) →
        PieceA.cubePts z (4 * L * a) ⊆ PieceA.cubePts (0, 0, 0) n →
        ∀ h_ext : ↥(PieceA.cubePts (0, 0, 0) n) → ℝ,
          (∀ v : ↥(PieceA.cubePts (0, 0, 0) n), v.1 ∈ PieceA.cubePts z (L * a) → h_ext v = 0) →
          ∀ F : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) → ℝ, Monotone F →
            (∀ σ₁ σ₂, (∀ v, v ∉ g2cSites n (PieceA.cubePts z (L * a)) → σ₁ v = σ₂ v) →
              F σ₁ = F σ₂) →
            G2cLocalTest n a (L * a) (A a) a₀ K z
              (g2cField (seq.β k) (seq.β_pos k).le n h_ext) F)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hHuang : ∀ k, G2cHuang (seq.β k) (seq.h k) (seq.β_pos k).le c₁)
    {C_22 c_22 : ℝ} {k₂ : ℕ} (hC_22 : 0 < C_22) (hc_22 : 0 < c_22)
    (hmag : ∀ k ≥ k₂, ∀ i : ℤ × ℤ × ℤ,
      |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_22 * seq.S k / (seq.R k : ℝ) ^ 3)
    (hdecay : ∀ k ≥ k₂, ∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucl(i, j) →
      g2cPair (μ k) i j ≤
        C_22 * A (seq.R k) * Real.exp (-c_22 * (eucl(i, j) / (seq.R k : ℝ))))
    {φ : ℝ × ℝ × ℝ → ℝ} {C_lim : ℝ × ℝ × ℝ → ℝ} {C_bump : ℝ} (hC_bump : 0 ≤ C_bump)
    (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ1 : ∀ x : ℝ × ℝ × ℝ,
      Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) ≤ 1 / 4 / 2 → 1 ≤ φ x)
    (hφ : ∀ x : ℝ × ℝ × ℝ, 1 / 4 < Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) → φ x = 0)
    (hbulk : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (x : ℕ → ℝ × ℝ × ℝ) (x₀ : ℝ × ℝ × ℝ),
      Filter.Tendsto x Filter.atTop (nhds x₀) →
      Filter.Tendsto (fun n => g2cBump (μ (ψ n)) (seq.R (ψ n)) (seq.S (ψ n)) (1 / 4) φ (x n))
        Filter.atTop (nhds (C_lim x₀)))
    (htail : ∀ x : ℝ × ℝ × ℝ, 1 ≤ Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) →
      C_lim x ≤ C_bump *
        Real.exp (-m * (Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) - 2 * (1 / 4)))) :
    ∃ (lam C_P : ℝ) (k₁ : ℕ), 0 < lam ∧ lam ≤ 1 / 4 ∧ 0 < C_P ∧
      (∀ k ≥ k₁, 1 ≤ Nat.floor (lam * (seq.R k : ℝ)) ∧
        lam / 2 * (seq.R k : ℝ) ≤ (Nat.floor (lam * (seq.R k : ℝ)) : ℝ)) ∧
      ∀ s : ℝ, 1 ≤ s → ∃ k_s : ℕ, k₁ ≤ k_s ∧ ∀ k ≥ k_s, ∀ z : ℤ × ℤ × ℤ,
        s * (seq.R k : ℝ) ≤ eucl(z, (0 : ℤ × ℤ × ℤ)) →
        g2cV (μ k) (Nat.floor (lam * (seq.R k : ℝ))) z ≤ (C_P + 1) * Real.exp (-m * s) := by
  -- the constants, in the order of the docstring
  have hη : 0 < 1 / (4 * (c₁ * 6 * (6 * (L : ℝ) + 1) ^ 2)) := by positivity
  obtain ⟨δ, K, M_win, hδ, hK, hM_win, h23⟩ := hJ4b _ (half_pos hη)
  obtain ⟨c_δ, k_δ, hc_δ, hstab⟩ := hJ4a δ hδ
  obtain ⟨lam, ⟨hlam0, hlam4⟩, hwin, ⟨hq0, hq1, hq2⟩, hsep, hlam8, hrestore⟩ :=
    sec3_group2_p5a_local_test_on_free_cubes_proof.2 m C_s (c_S * c_s) C_A p_plus reg.fieldVal L
      M_win _ K c_δ hm hC_s (mul_pos hc_S hc_s) hC_A hpp0 hpp hL hM_win hη hK.le hc_δ
  have hrestore' : G2cFieldRestore C_s (c_S * c_s) C_A p_plus reg.fieldVal lam
    (1 / (4 * (c₁ * 6 * (6 * (L : ℝ) + 1) ^ 2))) K L := hrestore
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, ∀ k ≥ k₁, k_δ ≤ k ∧ k₂ ≤ k ∧ 2 / lam ≤ (seq.R k : ℝ) :=
    Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop k_δ).and
      ((Filter.eventually_ge_atTop k₂).and ((tendsto_natCast_atTop_atTop.comp
        seq.R_tendsto).eventually_ge_atTop (2 / lam))))
  -- the mesh `a k = ⌊λ R_k⌋`
  obtain ⟨a, ha_def⟩ : ∃ a : ℕ → ℕ, ∀ k, a k = Nat.floor (lam * (seq.R k : ℝ)) := ⟨_, fun _ => rfl⟩
  have hmesh : ∀ k ≥ k₁, 1 ≤ a k ∧ lam / 2 * (seq.R k : ℝ) ≤ (a k : ℝ) ∧
      (a k : ℝ) ≤ lam * (seq.R k : ℝ) := fun k hk => by
    rw [ha_def]
    exact g2c_mesh hlam0 (hk₁ k hk).2.2
  have hR0 : ∀ k, (0 : ℝ) < (seq.R k : ℝ) := fun k => by exact_mod_cast seq.R_pos k
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLlam : (L : ℝ) * lam ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left g2c_one_le_sqrt_three
      (by positivity : (0 : ℝ) ≤ (4 * (L : ℝ) + 1) * lam)
    have h2 : 0 ≤ (L : ℝ) * lam := by positivity
    linarith
  have hLaR : ∀ k ≥ k₁, L * a k ≤ seq.R k := fun k hk => by
    have h1 := mul_le_mul_of_nonneg_left (hmesh k hk).2.2 (Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ))
    have h2 := mul_le_mul_of_nonneg_right hLlam (hR0 k).le
    exact_mod_cast (by push_cast; linarith : ((L * a k : ℕ) : ℝ) ≤ (seq.R k : ℝ))
  have haR : ∀ k ≥ k₁, a k ≤ seq.R k := fun k hk =>
    (Nat.le_mul_of_pos_left _ hL).trans (hLaR k hk)
  -- scales at `a k` and `R k`
  have hAR : ∀ k, 0 < A (seq.R k) := fun k => (hpos _ (seq.R_pos k)).1
  have hAa : ∀ k ≥ k₁, 0 < A (a k) := fun k hk => (hpos _ (hmesh k hk).1).1
  have hAratio : ∀ k ≥ k₁, A (seq.R k) / A (a k) ≤ 1 / c_A := fun k hk =>
    g2c_scale_monotone hc_A hpm (hmesh k hk).1 (haR k hk) (hAa k hk) (hAR k)
      (hratio _ _ (hmesh k hk).1 (haR k hk)).1
  have hSlow : ∀ k, c_S * c_s * (seq.R k : ℝ) ^ 3 * Real.sqrt (A (seq.R k)) ≤ seq.S k := fun k => by
    have h1 := mul_le_mul_of_nonneg_left (hs _ (seq.R_pos k)).1 hc_S.le
    linarith [(hS k).1]
  have hSup : ∀ k, seq.S k ≤ C_S * C_s * (seq.R k : ℝ) ^ 3 * Real.sqrt (A (seq.R k)) := fun k => by
    have h1 := mul_le_mul_of_nonneg_left (hs _ (seq.R_pos k)).2 hC_S.le
    linarith [(hS k).2]
  have hpair : ∀ k i j, 0 ≤ g2cPair (μ k) i j ∧ g2cPair (μ k) i j ≤ G_c (i - j) := fun k =>
    g2c_pair_bounds (μ k) (hlaw k) (hJ2 k)
  -- the local test with the interior field restored
  have htest : ∀ k ≥ k₁, ∀ z : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucl(z, (0 : ℤ × ℤ × ℤ)) →
      ∀ᶠ n in Filter.atTop, ∀ F : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) → ℝ, Monotone F →
        (∀ σ₁ σ₂, (∀ v ∈ g2cSites n (PieceA.cubePts (0, 0, 0) (a k)), σ₁ v = σ₂ v) →
          F σ₁ = F σ₂) →
        G2cLocalTest n (a k) (L * a k) (A (a k)) (1 / (4 * (c₁ * 6 * (6 * (L : ℝ) + 1) ^ 2))) K z
          (PieceA.freeCubeModel (0, 0, 0) n (seq.β k) (seq.h k) (seq.β_pos k).le) F := by
    intro k hk z hz
    obtain ⟨ha1, -, ha2⟩ := hmesh k hk
    filter_upwards [g2c_eventually_subset (PieceA.cubePts z (4 * L * a k))] with n hn F hF hF0
    have hoff : ∀ σ₁ σ₂, (∀ v, v ∉ g2cSites n (PieceA.cubePts z (L * a k)) → σ₁ v = σ₂ v) →
        F σ₁ = F σ₂ := fun σ₁ σ₂ hσ => hF0 σ₁ σ₂ fun v hv => hσ v fun hv' =>
      g2c_disjoint_far (hR0 k) ha2 hsep hz (g2c_mem_sites.mp hv') (g2c_mem_sites.mp hv)
    have hsub : PieceA.cubePts z (L * a k) ⊆ PieceA.cubePts (0, 0, 0) n :=
      (g2c_cubePts_mono z (by rw [Nat.mul_assoc]; omega)).trans hn
    refine g2c_local_test hrestore' (hJ2 k) hsum (seq.R_ge_three k) hL ha1 ha2 hpos (seq.S_pos k)
      (fun l hl => (hs l hl).2) (hSlow k)
      (hratio _ _ (Nat.mul_pos hL ha1) (hLaR k hk)).2 ?_ hsub
      (h23 k n (a k) z ha1 (fun v hv hvd => hstab k (hk₁ k hk).1 v hv (hvd.trans ?_)) hn) F hF hoff
    · rw [seq.h_def, abs_div, abs_of_pos (seq.S_pos k)]
    · have h1 := mul_le_mul_of_nonneg_left ha2 (by positivity : (0 : ℝ) ≤ M_win * (L : ℝ))
      have h2 := mul_le_mul_of_nonneg_right hwin (hR0 k).le
      push_cast
      linarith
  -- `Wave10Group2P2MuRecurrences` at every scale `k ≥ k₁`, with constants that do not depend on `k`
  obtain ⟨C_Z1, hC_Z1⟩ : ∃ C : ℝ, C = C_22 * (C_S * C_s) / Real.sqrt c_A +
    Real.sqrt (Real.exp 6 * C_s ^ 2) := ⟨_, rfl⟩
  have hone := fun k (hk : k ≥ k₁) =>
    g2c_one_scale (μ k) (hlaw k) (seq.R_ge_three k) hL (hmesh k hk).1 (hmesh k hk).2.2 hsep hlam8
      hK.le hc₁ (hHuang k) (htest k hk) (hmag k (hk₁ k hk).2.1)
      (g2c_variance (μ k) (hlaw k) (hJ2 k) hsum (hmesh k hk).1 (hAa k hk)
        (hpos _ (hmesh k hk).1).2.le hC_s (hs _ (hmesh k hk).1).2)
      (C_Z1 := C_Z1) (by
        rw [hC_Z1]
        exact add_le_add_left (g2c_mean_cap hC_22.le (mul_pos hC_S hC_s).le (hAa k hk) (hR0 k)
          (hSup k) (hAratio k hk)) _)
  -- `Wave10Group2P3JBounds`: the sharp tail
  have hpow : 0 < (2 * Real.sqrt 3) ^ p_plus := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨C_P, hC_P, hsharp⟩ := sec3_group2_p3_j_bounds_and_shifted_35_proof.2.2 m
    (3 * Real.sqrt 3 * (L : ℝ) * lam) K (max (2 * c₁ * C_Z1) (2 * c₁)) c_22
    ((C_S * C_s) ^ 2 * (2 / lam) ^ 6 * (1 / c_A)) C_bump
    (max (C_22 * Real.exp (c_22 / 4))
      (C_G * C_A * (2 * Real.sqrt 3) ^ p_plus * Real.exp (5 * c_22 / 4)) * (1 / c_A)) (1 / 4) k₁
    seq.R
    (fun k => g2cU (μ k) (a k) (A (a k))) (fun k => g2cV (μ k) (a k))
    (fun k => g2cJ (μ k) (a k) (A (a k)))
    (fun k => g2cBump (μ k) (seq.R k) (seq.S k) (1 / 4) φ) C_lim
    hm hq0 hq1 hq2 hK hc_22 (by positivity) hC_bump (by positivity)
    (fun k _ => seq.R_pos k)
    (fun k hk z _ => (hone k hk).1 z)
    (fun k hk z hz => ⟨((hone k hk).2.1 z hz).1.trans (le_max_left _ _),
      ((hone k hk).2.1 z hz).2.trans (le_max_right _ _)⟩)
    ⟨k₁, fun k hk z hz => (hone k hk).2.2 z hz⟩
    (fun k hk z => g2c_J_le_bump (μ k) (seq.R_pos k) (hmesh k hk).1 hlam0 (hmesh k hk).2.2
      (hmesh k hk).2.1 hlam4 hlam8 (seq.S_pos k) (hAa k hk) (hSup k) (hAratio k hk) hφ0 hφ1 hφ
      (fun i j => (hpair k i j).1) z)
    (fun ψ hψ _ => hbulk ψ hψ) htail
    (fun k hk z hz => by
      rw [g2c_J_eq]
      exact (sec3_group2_p3_j_bounds_and_shifted_35_proof.2.1 (seq.R k) (a k) lam (A (a k))
        (A (seq.R k)) C_22 (C_G * C_A * (2 * Real.sqrt 3) ^ p_plus) c_22 (1 / c_A) (seq.R_pos k)
        (hmesh k hk).1 hlam0 (hmesh k hk).2.2 hlam8 (hAa k hk) (hAR k) hC_22 (by positivity) hc_22
        (hAratio k hk) (g2cPair (μ k)) (hdecay k (hk₁ k hk).2.1)
        (fun i j h1 h2 => (hpair k i j).2.trans (g2c_short_pair (seq.R_pos k) hC_G hC_A hpp0
          (hAR k) hG (fun l l' hl hll' => (hratio l l' hl hll').2) h1 h2)) z hz).2)
  refine ⟨lam, C_P, k₁, hlam0, hlam4, hC_P, fun k hk => ?_, fun s hs1 => ?_⟩
  · rw [← ha_def]
    exact ⟨(hmesh k hk).1, (hmesh k hk).2.1⟩
  · obtain ⟨k_s, hk_s, h35⟩ := hsharp s hs1
    refine ⟨k_s, hk_s, fun k hk z hz => ?_⟩
    rw [← ha_def]
    exact (h35 k hk z hz).1

end Sharp

/-! ### Main theorem -/

-- The statement binds `k` in the type of `freeCubeWithField`, where it does not occur.
set_option linter.unusedVariables false in
/-- **Section 3, printed Theorem 3.1 for the infinite-volume laws `μ k`, from the inputs
`(J1)`–`(J7)` (closing theorem of Section 3).** For a scaling sequence `seq` with scales `R k`, `S k`:
* `(J1)`: `μ k` has positive finite marginals, is invariant under translations and `x ↦ -x`, and is
 the limit of the free nearest-neighbor models on the cubes `Q_n(0)`;
* `(J2)`: in every free cube, in any external field and after any pins, pair covariances of spins
 lie between `0` and `G_c (i - j)`;
* `(J3)`: `G_c ≍ A`, power bounds for `A_l / A_L` with upper exponent less than `3 / 2`,
 `s_d ≍ d ^ 3 √A_d`, and `S ≍ s_R`;
* `(J4a)`, `(J4b)`: stability of the pair function up to `c_δ R k`, and the local test for
 increasing functions of the spins off `Q_{L a}(z)` when the field vanishes on `Q_{L a}(z)`;
* `(J5)`: Huang's comparison on every free cube, with a constant that depends only on the ratio;
* `(J6)`: display `(2.2)`, the magnetization bound and the decay of pair covariances beyond `R k`;
* `(J7)`: Theorem 2.1 for bump functions, convergence and exponential decay of the bump covariance.

Conclusion: for every `b > 0` and `0 < ν < m` there are `C > 0`, `k0` and `d0 ≥ 1` such that, for
`k ≥ k0` and `d ≥ d0`, every event `A` of the box of radius `⌈b R⌉` about any site `x` and every
event `D` measurable with respect to the spins at distance at least `d R` from `x`, both of positive
probability, satisfy `P(A ∩ D) > 0` and `|log (P(A ∩ D) / (P(A) P(D)))| ≤ C e^{-ν d}`.

**Scope.** Section 3 rests on Section 2 through `(J1)`, `(J6)`, `S ≍ s_R` and `(J7)`. `G_c`, `G_β` and
`A` are parameters representing the critical pair function, the zero-field pair function at `β_k`,
and `A_l = l⁻³ ∑_{Q_l} G_c`. -/
theorem sec3_group2_closed_theorem31_from_J1_to_J7_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (hm : 0 < m)
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [∀ k : ℕ, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (A : ℕ → ℝ)
    -- `(J1)` The law: positive marginals, translation & inversion (`z ↦ -z`) invariance, free-cube exhaustion `M_{k,n} → μ_k`
    (hJ1_law :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let freeCubeModel : ℕ → ∀ (n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun k _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
      -- Positive finite marginals
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        0 < (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      -- Translation invariance on finite cylinder events
      (∀ (k : ℕ) (shift : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        (μ k {σ | ∀ v : ↥S, σ (v.1.1 + shift.1, v.1.2.1 + shift.2.1, v.1.2.2 + shift.2.2) = τ v}).toReal =
          (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      -- Spatial inversion invariance (`z ↦ -z`) on finite cylinder events
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        (μ k {σ | ∀ v : ↥S, σ (-v.1.1, -v.1.2.1, -v.1.2.2) = τ v}).toReal =
          (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      -- Entrywise convergence of free-cube marginals `M_{k,n} → μ_k` on every finite `S`
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
        ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
          ∀ (τ : SpinConfig ↥S),
            Filter.Tendsto (fun n =>
              if hS : S ⊆ cubePts (0, 0, 0) n then
                ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                    ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                  (freeCubeModel k n).prob σ
              else 0)
              Filter.atTop
              (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))))
    -- `(J2)` [DSS, Cor. 1.3]: `0 ≤ Cov(σ_i, σ_j) ≤ G_c(i - j)` in every finite free cube with coupling `seq.β k`,
    -- in ANY external field `h_ext`, and after ANY pins on any `C`
    (hJ2_dss :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let freeCubeWithField : ∀ (k n : ℕ), (↥(cubePts (0, 0, 0) n) → ℝ) →
          FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun k _ h_ext =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := h_ext
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
      let condCov : ∀ {V : Type} [Fintype V] [DecidableEq V], FiniteIsingModel V →
          (C : Finset V) → SpinConfig C → (SpinConfig V → ℝ) → (SpinConfig V → ℝ) → ℝ :=
        fun M' C τ f g =>
          M'.condExpect C τ (fun σ => (f σ - M'.condExpect C τ f) * (g σ - M'.condExpect C τ g))
      (∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v) ∧
      (∀ (k n : ℕ) (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
        let M := freeCubeWithField k n h_ext
        (∀ i j : ↥(cubePts (0, 0, 0) n),
          0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1)) ∧
        (∀ (C : Finset ↥(cubePts (0, 0, 0) n)) (τ : SpinConfig C)
          (i j : ↥(cubePts (0, 0, 0) n)),
          0 ≤ condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1))))
    -- `(J3)` Scales (`P203–212` and `P222`): `G_c ≍ A`, `A_l/A_L` power bounds (`p_+ < 3/2`),
    -- Gaussian-weighted `s_d ≍ d³√A_d`, and `S ≍ s_R`
    (hJ3_scales :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let sqNorm : (ℤ × ℤ × ℤ) → ℝ := fun v =>
        (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2 : ℝ) ^ 2
      ∃ (c_G C_G c_A C_A p_minus p_plus c_s C_s c_S C_S : ℝ),
        0 < c_G ∧ 0 < C_G ∧ 0 < c_A ∧ 0 < C_A ∧
        0 < p_minus ∧ p_minus ≤ p_plus ∧ p_plus < 3 / 2 ∧
        0 < c_s ∧ 0 < C_s ∧ 0 < c_S ∧ 0 < C_S ∧
        (∀ l : ℕ, 1 ≤ l → 0 < A l ∧ 0 < seq.s_scale l) ∧
        (∀ v : ℤ × ℤ × ℤ,
          let d := max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))
          c_G * A d ≤ G_c v ∧ G_c v ≤ C_G * A d) ∧
        (∀ l L : ℕ, 1 ≤ l → l ≤ L →
          c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
          A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) ∧
        (∀ d : ℕ, 1 ≤ d →
          (∑ i ∈ cubePts (0, 0, 0) d, ∑ j ∈ cubePts (0, 0, 0) d,
            Real.exp (-((sqNorm i + sqNorm j) / (d : ℝ) ^ 2)) * G_c (i - j)) ≤
              (seq.s_scale d) ^ 2) ∧
        (∀ l : ℕ, 1 ≤ l →
          c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
          seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l)) ∧
        (∀ k : ℕ,
          c_S * seq.s_scale (seq.R k) ≤ seq.S k ∧ seq.S k ≤ C_S * seq.s_scale (seq.R k)))
    -- `(J4a)` Display `eq:stable` (`P217`): for each tolerance `δ > 0`, stability holds through `c_δ R_k`
    (hJ4a_eq_stable :
      ∀ δ : ℝ, 0 < δ → ∃ (c_δ : ℝ) (k_δ : ℕ), 0 < c_δ ∧
        ∀ k ≥ k_δ, ∀ v : ℤ × ℤ × ℤ,
          let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
          1 ≤ d → (d : ℝ) ≤ c_δ * (seq.R k : ℝ) →
          0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d)
    -- `(J4b)` [Therm, Lemma 2.3] AS PRINTED (separate from `eq:stable`; zero field on `LB`, arbitrary field off `LB`,
    -- window fitting inside the stability length, increasing `F` supported off `LB`)
    (hJ4b_lemma23 :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let freeCubeWithField : ∀ (k n : ℕ), (↥(cubePts (0, 0, 0) n) → ℝ) →
          FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun k _ h_ext =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := h_ext
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
      ∃ L : ℕ, 1 ≤ L ∧
        ∀ a₀ : ℝ, 0 < a₀ → ∃ (δ K M_win : ℝ), 0 < δ ∧ 0 < K ∧ 1 ≤ M_win ∧
          ∀ (k n a : ℕ) (z : ℤ × ℤ × ℤ), 1 ≤ a →
            -- Window of size `M_win * (L * a)` fits in the `δ`-stability length
            (∀ v : ℤ × ℤ × ℤ,
              let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
              1 ≤ d → (d : ℝ) ≤ M_win * ((L * a : ℕ) : ℝ) →
              0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d) →
            -- Free box contains the window `Q_{4La}(z)`
            cubePts z (4 * L * a) ⊆ cubePts (0, 0, 0) n →
            ∀ (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
              (∀ v : ↥(cubePts (0, 0, 0) n), v.1 ∈ cubePts z (L * a) → h_ext v = 0) →
              let M₀ := freeCubeWithField k n h_ext
              let B : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z a)
              let LB : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z (L * a))
              let Z_B : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ :=
                fun σ => (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt (A a))
              ∀ F : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ, Monotone F →
                (∀ σ₁ σ₂, (∀ v, v ∉ LB → σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
                M₀.pinOsc F B ≤ a₀ * M₀.pinOsc F LB + K * M₀.cov F Z_B)
    -- `(J5)` [Huang, Cor. 14.10] general ratio bound `κ ↦ c_H κ` on `M_{k,n}`
    (hJ5_huang :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
      let freeCubeModel : ℕ → ∀ (n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun k _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
      ∃ c_H : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → 1 ≤ c_H κ) ∧
        ∀ (k n : ℕ) (κ : ℝ), 0 < κ →
          let M := freeCubeModel k n
          ∀ (D S : Finset ↥(cubePts (0, 0, 0) n)), Disjoint D S →
            (∀ u ∈ D, ∀ u' ∈ D, ∀ x ∈ D, ∀ y ∈ S, eucDist u.1 u'.1 ≤ κ * eucDist x.1 y.1) →
            ∀ (e : Bool) (η : SpinConfig S),
              M.condExpect S η
                (fun σ => if ∀ v : D, σ v.1 = e then
                  (∑ ρ' ∈ pinConfigs D (fun _ => e), M.prob ρ')⁻¹ else 0) ≤ c_H κ)
    -- `(J6)` Display `(2.2)` (`P232–235`) for `μ_k` (for sufficiently large `k ≥ k₂`): magnetization bound & long-range pair decay (`|i - j| ≥ R_k`)
    (hJ6_display22 :
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
      ∃ (C_22 c_22 : ℝ) (k₂ : ℕ), 0 < C_22 ∧ 0 < c_22 ∧
        ∀ k ≥ k₂,
          (∀ i : ℤ × ℤ × ℤ,
            |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_22 * seq.S k / (seq.R k : ℝ) ^ 3) ∧
          (∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist i j →
            4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
              (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤
              C_22 * A (seq.R k) * Real.exp (-c_22 * (eucDist i j / (seq.R k : ℝ)))))
    -- `(J7)` Theorem 2.1 (Section 2) for smooth compactly supported radial bumps `φ ≥ 0`:
    -- for every `r_0 ∈ (0, 1/2)`, bump covariance converges along subsequences `x_n → x_0` to `C_lim x_0`
    -- with decay `C_lim x ≤ C_bump * exp(-m * (|x| - 2 r_0))` for `|x| ≥ 1`
    (hJ7_thm21_bump :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let norm3 : (ℝ × ℝ × ℝ) → ℝ := fun x => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
      let covSpin : ℕ → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun k i j =>
        4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
          (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal)
      ∀ r_0 : ℝ, 0 < r_0 → r_0 < 1 / 2 →
        ∃ (φ : (ℝ × ℝ × ℝ) → ℝ) (C_lim : (ℝ × ℝ × ℝ) → ℝ) (C_bump : ℝ),
          0 ≤ C_bump ∧
          (∀ x, 0 ≤ φ x) ∧
          (∀ x, norm3 x ≤ r_0 / 2 → 1 ≤ φ x) ∧
          (∀ x, r_0 < norm3 x → φ x = 0) ∧
          let cov_bump : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun k x =>
            let rN := Nat.ceil (r_0 * (seq.R k : ℝ)) + 1
            let cX : ℤ × ℤ × ℤ :=
              (Int.floor (x.1 * (seq.R k : ℝ)),
               Int.floor (x.2.1 * (seq.R k : ℝ)),
               Int.floor (x.2.2 * (seq.R k : ℝ)))
            (1 / (seq.S k) ^ 2) *
              ∑ i ∈ cubePts (0, 0, 0) rN, ∑ j ∈ cubePts cX rN,
                φ ((i.1 : ℝ) / (seq.R k : ℝ), (i.2.1 : ℝ) / (seq.R k : ℝ), (i.2.2 : ℝ) / (seq.R k : ℝ)) *
                φ ((j.1 : ℝ) / (seq.R k : ℝ) - x.1, (j.2.1 : ℝ) / (seq.R k : ℝ) - x.2.1,
                   (j.2.2 : ℝ) / (seq.R k : ℝ) - x.2.2) *
                covSpin k i j
          (∀ (ψ : ℕ → ℕ), StrictMono ψ →
            ∀ (x : ℕ → ℝ × ℝ × ℝ) (x₀ : ℝ × ℝ × ℝ), Filter.Tendsto x Filter.atTop (nhds x₀) →
              Filter.Tendsto (fun n => cov_bump (ψ n) (x n)) Filter.atTop (nhds (C_lim x₀))) ∧
          (∀ x : ℝ × ℝ × ℝ, 1 ≤ norm3 x →
            C_lim x ≤ C_bump * Real.exp (-m * (norm3 x - 2 * r_0)))) :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let EventB_b : ℝ → ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun b R x =>
      {A | ∃ Af : Finset (SpinConfig ↥(cubePts x (Nat.ceil (b * (R : ℝ))))),
        A = {σ | (fun v : ↥(cubePts x (Nat.ceil (b * (R : ℝ)))) => σ v.1) ∈ Af}}
    let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
      {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
        (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
          ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
        D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
    -- Printed Theorem 3.1 on `(ℤ³ → Bool, μ_k)` for EVERY `b > 0` and EVERY `0 < ν < m`!
    ∀ (b ν : ℝ), 0 < b → 0 < ν → ν < m →
      ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
        ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
          ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
            A ∈ EventB_b b (seq.R k) x →
            @MeasurableSet ((ℤ × ℤ × ℤ) → Bool)
              (MeasurableSpace.generateFrom (FinCylU_Z3 (seq.R k) d x)) D →
            0 < (μ k A).toReal → 0 < (μ k D).toReal →
            0 < (μ k (A ∩ D)).toReal ∧
            |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
              C * Real.exp (-ν * d) := by
  obtain ⟨c_G, C_G, c_A, C_A, p_minus, p_plus, c_s, C_s, c_S, C_S, -, hC_G, hc_A, hC_A, hpm, hmp,
    hpp, hc_s, hC_s, hc_S, hC_S, hpos, hG, hratio, hgauss, hs, hS⟩ := hJ3_scales
  obtain ⟨hG0, hcov⟩ := hJ2_dss
  obtain ⟨L, hL, h23⟩ := hJ4b_lemma23
  obtain ⟨c_H, hc_H, hHuang⟩ := id hJ5_huang
  obtain ⟨C_22, c_22, k₂, hC_22, hc_22, h22⟩ := hJ6_display22
  obtain ⟨φ, C_lim, C_bump, hC_bump, hφ0, hφ1, hφ, hbulk, htail⟩ :=
    hJ7_thm21_bump (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨hmpos, htrans, hinv, hconv⟩ := hJ1_law
  have hroot : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr three_pos
  have hlaw : ∀ k, G2cLaw (μ k) (seq.β k) (seq.h k) (seq.β_pos k).le := fun k =>
    g2c_law_of_J1 (μ k) (hmpos k) (htrans k) (hinv k) (hconv k)
  have hsum : G2cCubeSums G_c seq.s_scale := fun d hd z =>
    sec3_group2_p5a_local_test_on_free_cubes_proof.1 d z G_c (seq.s_scale d) hd hG0 (hgauss d hd)
  obtain ⟨lam, C_P, k₁, hlam0, hlam4, hC_P, hmesh, h35⟩ :=
    g2c_sharp35 hm μ hlaw (fun k n h_ext => hcov k n h_ext) hC_G hc_A hC_A hpm (hpm.trans_le hmp)
      hpp hc_s hC_s hc_S hC_S hpos (fun v => (hG v).2) hratio hsum hs hS hJ4a_eq_stable hL h23
      (zero_lt_one.trans_le (hc_H _ hroot)) (fun k n => hHuang k n (Real.sqrt 3) hroot) hC_22 hc_22
      (fun k hk => (h22 k hk).1) (fun k hk => (h22 k hk).2) hC_bump hφ0 hφ1 hφ hbulk htail
  intro cubePts EventB_b FinCylU_Z3 b ν hb hν0 hνm
  exact sec3_group2_p5b_free_cube_tree_to_printed_thm31_proof m b ν lam C_P hm hb hν0 hνm hlam0
    hlam4 hC_P μ k₁ hmesh ⟨hmpos, htrans, hconv⟩ hJ5_huang fun s hs1 => by
      obtain ⟨k_s, hk_s, hV⟩ := h35 (s : ℝ) (by exact_mod_cast hs1)
      exact ⟨k_s, hk_s, fun k hk z hz e =>
        (g2c_abs_le_V (μ k) (hlaw k) _ z e).trans (hV k hk z hz)⟩

end IsingStableParticles.Proofs
