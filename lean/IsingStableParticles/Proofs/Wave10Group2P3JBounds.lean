-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath

import IsingStableParticles.Proofs.Wave9PieceABulkMatch
import IsingStableParticles.Proofs.Wave9Group2SmoothTailAndShells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-!
# Section 3, piece P3: bounds (a) and (d) for `J`, and `(3.5)` from a threshold on

Standalone (no new `Defs`), Section 3.2 `P481–511`. The block covariance is
`J z = (∑ i ∈ B_0, ∑ j ∈ B_z, Cov (σ_i, σ_j)) / (|B_0| √A_a) ^ 2` with `B_w` the cube of radius `a`
about `w`.

1. **(a), smooth-bump majorization.** A bump that is at least one on the ball of radius `√3 λ`
 dominates the indicators of `B_0 / R` and, after translation, of `B_z / R`. Association makes
 every added term nonnegative. The prefactor `(S / (|B_0| √A_a)) ^ 2` is bounded independently of
 `R`, because `|B_0| ≥ a ^ 3 ≥ (λ R / 2) ^ 3`.
2. **(d), lattice exponential tail.** The two cubes shorten `|z|` by at most `2 √3 a ≤ R / 4`.
 Pairs at distance at least `R` use the bound `(2.2)`. For the remaining pairs `|z| < 5 R / 4`,
 so the short-range bound loses only the factor `exp (5 c_lat / 4)`.
3. **Shifted sequence.** Clause 3 of
 `sec3_smooth_bump_tail_and_euclidean_two_shell_partition_proof` is applied to `k ↦ k + k₁`. The
 families `U_R`, `V_R` are first set to zero on `|z| < R k / 2`. The recurrences at `|z| ≥ R k`
 do not see this change, since `q < 1 / 2`.
-/

/-! ### Part 1: Euclidean geometry of the cubes -/

/-- Three coordinates of absolute value at most `c` give Euclidean norm at most `√3 c`. -/
private lemma sqrt_sq_add_le_sqrt_three {x y w c : ℝ} (hx : |x| ≤ c) (hy : |y| ≤ c)
    (hw : |w| ≤ c) : Real.sqrt (x ^ 2 + y ^ 2 + w ^ 2) ≤ Real.sqrt 3 * c := by
  have hc : 0 ≤ c := (abs_nonneg x).trans hx
  have hsq : ∀ t : ℝ, |t| ≤ c → t ^ 2 ≤ c ^ 2 := fun t ht =>
    sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith [hsq x hx, hsq y hy, hsq w hw]

/-- Minkowski's inequality in `ℝ³`, in coordinates. -/
private lemma sqrt_sq_add_triangle (a1 a2 a3 b1 b2 b3 : ℝ) :
    Real.sqrt ((a1 + b1) ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2) ≤
      Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) + Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
  have hA : 0 ≤ a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by positivity
  have hB : 0 ≤ b1 ^ 2 + b2 ^ 2 + b3 ^ 2 := by positivity
  have hcs : a1 * b1 + a2 * b2 + a3 * b3 ≤
      Real.sqrt (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * Real.sqrt (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
    rw [← Real.sqrt_mul hA]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1),
      sq_nonneg (a2 * b3 - a3 * b2)]
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

/-- Every coordinate of a point of `Q_a(x)` is within `a` of that of `x`. -/
private lemma abs_coord_le {x y : ℤ × ℤ × ℤ} {a : ℕ} (hy : y ∈ PieceA.cubePts x a) :
    |((y.1 - x.1 : ℤ) : ℝ)| ≤ (a : ℝ) ∧ |((y.2.1 - x.2.1 : ℤ) : ℝ)| ≤ (a : ℝ) ∧
      |((y.2.2 - x.2.2 : ℤ) : ℝ)| ≤ (a : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := PieceA.mem_cubePts.mp hy
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- `|Q_a(w)| = (2 a + 1) ^ 3`. -/
private lemma card_cubePts (w : ℤ × ℤ × ℤ) (a : ℕ) :
    (PieceA.cubePts w a).card = (2 * a + 1) ^ 3 := by
  have hside : ∀ t : ℤ, (Finset.Icc (t - (a : ℤ)) (t + (a : ℤ))).card = 2 * a + 1 := by
    intro t
    rw [Int.card_Icc]
    omega
  simp only [PieceA.cubePts, Finset.card_product, hside]
  ring

/-- If `a ≤ λ R`, then in units of `R` the cube `Q_a(x)` lies in the ball of radius `√3 λ`. -/
private lemma scaled_cube_norm_le {x y : ℤ × ℤ × ℤ} {R a : ℕ} {lam : ℝ} (hR : 1 ≤ R)
    (ha : (a : ℝ) ≤ lam * (R : ℝ)) (hy : y ∈ PieceA.cubePts x a) :
    Real.sqrt ((((y.1 - x.1 : ℤ) : ℝ) / (R : ℝ)) ^ 2 + (((y.2.1 - x.2.1 : ℤ) : ℝ) / (R : ℝ)) ^ 2 +
      (((y.2.2 - x.2.2 : ℤ) : ℝ) / (R : ℝ)) ^ 2) ≤ Real.sqrt 3 * lam := by
  have hR0 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hdiv : ∀ t : ℝ, |t| ≤ (a : ℝ) → |t / (R : ℝ)| ≤ lam := fun t ht => by
    rw [abs_div, abs_of_pos hR0, div_le_iff₀ hR0]
    exact ht.trans ha
  obtain ⟨h1, h2, h3⟩ := abs_coord_le hy
  exact sqrt_sq_add_le_sqrt_three (hdiv _ h1) (hdiv _ h2) (hdiv _ h3)

/-- Moving from the centers `0`, `z` to points of the two cubes changes the distance by at most
`2 √3 a`. -/
private lemma center_dist_le {z i j : ℤ × ℤ × ℤ} {a : ℕ} (hi : i ∈ PieceA.cubePts 0 a)
    (hj : j ∈ PieceA.cubePts z a) :
    Real.sqrt (((z.1 - (0 : ℤ × ℤ × ℤ).1 : ℤ) : ℝ) ^ 2 +
        ((z.2.1 - (0 : ℤ × ℤ × ℤ).2.1 : ℤ) : ℝ) ^ 2 +
        ((z.2.2 - (0 : ℤ × ℤ × ℤ).2.2 : ℤ) : ℝ) ^ 2) ≤
      Real.sqrt (((i.1 - j.1 : ℤ) : ℝ) ^ 2 + ((i.2.1 - j.2.1 : ℤ) : ℝ) ^ 2 +
        ((i.2.2 - j.2.2 : ℤ) : ℝ) ^ 2) + 2 * (Real.sqrt 3 * (a : ℝ)) := by
  obtain ⟨hi1, hi2, hi3⟩ := abs_coord_le hi
  obtain ⟨hj1, hj2, hj3⟩ := abs_coord_le hj
  have hdiff : ∀ t u : ℝ, |t| ≤ (a : ℝ) → |u| ≤ (a : ℝ) → |t - u| ≤ 2 * (a : ℝ) :=
    fun t u ht hu => (abs_sub t u).trans (by linarith)
  have hshift := sqrt_sq_add_le_sqrt_three (hdiff _ _ hj1 hi1) (hdiff _ _ hj2 hi2)
    (hdiff _ _ hj3 hi3)
  have htri := sqrt_sq_add_triangle ((i.1 - j.1 : ℤ) : ℝ) ((i.2.1 - j.2.1 : ℤ) : ℝ)
    ((i.2.2 - j.2.2 : ℤ) : ℝ) (((j.1 - z.1 : ℤ) : ℝ) - ((i.1 - (0 : ℤ × ℤ × ℤ).1 : ℤ) : ℝ))
    (((j.2.1 - z.2.1 : ℤ) : ℝ) - ((i.2.1 - (0 : ℤ × ℤ × ℤ).2.1 : ℤ) : ℝ))
    (((j.2.2 - z.2.2 : ℤ) : ℝ) - ((i.2.2 - (0 : ℤ × ℤ × ℤ).2.2 : ℤ) : ℝ))
  have hcoord : ∀ zz oo ii jj : ℤ,
      ((zz - oo : ℤ) : ℝ) ^ 2 =
        (((ii - jj : ℤ) : ℝ) + (((jj - zz : ℤ) : ℝ) - ((ii - oo : ℤ) : ℝ))) ^ 2 := by
    intro zz oo ii jj
    push_cast
    ring
  rw [hcoord z.1 _ i.1 j.1, hcoord z.2.1 _ i.2.1 j.2.1, hcoord z.2.2 _ i.2.2 j.2.2]
  linarith

/-! ### Part 2: bound (a) -/

/-- The block covariance is at most `C_1` times the bump covariance when `(S / D) ^ 2 ≤ C_1`. -/
private lemma block_cov_le_bump_cov {R a : ℕ} {lam S D C_1 : ℝ} (hR : 1 ≤ R)
    (ha : (a : ℝ) ≤ lam * (R : ℝ)) (hS : 0 < S) (hD : 0 < D) (φ : (ℝ × ℝ × ℝ) → ℝ)
    (covSpin : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ1 : ∀ x : ℝ × ℝ × ℝ,
      Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) ≤ Real.sqrt 3 * lam → 1 ≤ φ x)
    (hcov : ∀ i j, 0 ≤ covSpin i j) (z : ℤ × ℤ × ℤ) (Λ : Finset (ℤ × ℤ × ℤ))
    (hΛ : PieceA.cubePts 0 a ∪ PieceA.cubePts z a ⊆ Λ) (hC : (S / D) ^ 2 ≤ C_1) :
    (∑ i ∈ PieceA.cubePts 0 a, ∑ j ∈ PieceA.cubePts z a, covSpin i j) / D ^ 2 ≤
      C_1 * ((1 / S ^ 2) * ∑ i ∈ Λ, ∑ j ∈ Λ,
        φ ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ)) *
          φ (((j.1 - z.1 : ℤ) : ℝ) / (R : ℝ), ((j.2.1 - z.2.1 : ℤ) : ℝ) / (R : ℝ),
            ((j.2.2 - z.2.2 : ℤ) : ℝ) / (R : ℝ)) * covSpin i j) := by
  obtain ⟨hΛ0, hΛz⟩ := Finset.union_subset_iff.mp hΛ
  set wt : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun i j =>
    φ ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ)) *
      φ (((j.1 - z.1 : ℤ) : ℝ) / (R : ℝ), ((j.2.1 - z.2.1 : ℤ) : ℝ) / (R : ℝ),
        ((j.2.2 - z.2.2 : ℤ) : ℝ) / (R : ℝ)) * covSpin i j with hwt
  have hwt0 : ∀ i j, 0 ≤ wt i j := fun i j =>
    mul_nonneg (mul_nonneg (hφ0 _) (hφ0 _)) (hcov i j)
  have hle : ∀ i ∈ PieceA.cubePts 0 a, ∀ j ∈ PieceA.cubePts z a, covSpin i j ≤ wt i j := by
    intro i hi j hj
    have hφi := hφ1 ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
      (by simpa using scaled_cube_norm_le hR ha hi)
    have hφj := hφ1 (((j.1 - z.1 : ℤ) : ℝ) / (R : ℝ), ((j.2.1 - z.2.1 : ℤ) : ℝ) / (R : ℝ),
      ((j.2.2 - z.2.2 : ℤ) : ℝ) / (R : ℝ)) (scaled_cube_norm_le hR ha hj)
    exact le_mul_of_one_le_left (hcov i j) (one_le_mul_of_one_le_of_one_le hφi hφj)
  have hsum : ∑ i ∈ PieceA.cubePts 0 a, ∑ j ∈ PieceA.cubePts z a, covSpin i j ≤
      ∑ i ∈ Λ, ∑ j ∈ Λ, wt i j :=
    calc ∑ i ∈ PieceA.cubePts 0 a, ∑ j ∈ PieceA.cubePts z a, covSpin i j
        ≤ ∑ i ∈ PieceA.cubePts 0 a, ∑ j ∈ Λ, wt i j :=
          Finset.sum_le_sum fun i hi => (Finset.sum_le_sum (hle i hi)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hΛz fun j _ _ => hwt0 i j)
      _ ≤ ∑ i ∈ Λ, ∑ j ∈ Λ, wt i j :=
          Finset.sum_le_sum_of_subset_of_nonneg hΛ0 fun i _ _ =>
            Finset.sum_nonneg fun j _ => hwt0 i j
  have htot : 0 ≤ (1 / S ^ 2) * ∑ i ∈ Λ, ∑ j ∈ Λ, wt i j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hwt0 i j)
  calc (∑ i ∈ PieceA.cubePts 0 a, ∑ j ∈ PieceA.cubePts z a, covSpin i j) / D ^ 2
      ≤ (∑ i ∈ Λ, ∑ j ∈ Λ, wt i j) / D ^ 2 := div_le_div_of_nonneg_right hsum (by positivity)
    _ = (S / D) ^ 2 * ((1 / S ^ 2) * ∑ i ∈ Λ, ∑ j ∈ Λ, wt i j) := by field_simp
    _ ≤ C_1 * ((1 / S ^ 2) * ∑ i ∈ Λ, ∑ j ∈ Λ, wt i j) := mul_le_mul_of_nonneg_right hC htot

/-- The prefactor of bound (a) is bounded independently of `R`. -/
private lemma scale_ratio_sq_le {R a n : ℕ} {lam S A_a A_R C_S C_ratio : ℝ} (hR : 1 ≤ R)
    (hlam : 0 < lam) (hS : 0 < S) (hAa : 0 < A_a)
    (hSle : S ≤ C_S * (R : ℝ) ^ 3 * Real.sqrt A_R) (hratio : A_R / A_a ≤ C_ratio)
    (haR : lam / 2 * (R : ℝ) ≤ (a : ℝ)) (hn : (a : ℝ) ^ 3 ≤ (n : ℝ)) :
    (S / ((n : ℝ) * Real.sqrt A_a)) ^ 2 ≤ C_S ^ 2 * (2 / lam) ^ 6 * C_ratio := by
  have hR0 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hAR : 0 < A_R := by
    refine not_le.mp fun hle => ?_
    rw [Real.sqrt_eq_zero_of_nonpos hle, mul_zero] at hSle
    linarith
  have hcube : (lam / 2 * (R : ℝ)) ^ 3 ≤ (n : ℝ) :=
    (pow_le_pow_left₀ (by positivity) haR 3).trans hn
  have hnum : S ^ 2 ≤ C_S ^ 2 * (R : ℝ) ^ 6 * A_R :=
    calc S ^ 2 ≤ (C_S * (R : ℝ) ^ 3 * Real.sqrt A_R) ^ 2 := pow_le_pow_left₀ hS.le hSle 2
      _ = C_S ^ 2 * (R : ℝ) ^ 6 * Real.sqrt A_R ^ 2 := by ring
      _ = C_S ^ 2 * (R : ℝ) ^ 6 * A_R := by rw [Real.sq_sqrt hAR.le]
  have hden : (lam / 2) ^ 6 * (R : ℝ) ^ 6 * A_a ≤ ((n : ℝ) * Real.sqrt A_a) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hAa.le]
    refine mul_le_mul_of_nonneg_right ?_ hAa.le
    calc (lam / 2) ^ 6 * (R : ℝ) ^ 6 = ((lam / 2 * (R : ℝ)) ^ 3) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hcube 2
  rw [div_pow]
  calc S ^ 2 / ((n : ℝ) * Real.sqrt A_a) ^ 2
      ≤ C_S ^ 2 * (R : ℝ) ^ 6 * A_R / ((lam / 2) ^ 6 * (R : ℝ) ^ 6 * A_a) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = C_S ^ 2 * (2 / lam) ^ 6 * (A_R / A_a) := by field_simp
    _ ≤ C_S ^ 2 * (2 / lam) ^ 6 * C_ratio := mul_le_mul_of_nonneg_left hratio (by positivity)

/-! ### Part 3: bound (d) -/

/-- One pair: at distance `d ≥ t - R / 4`, the long-range and short-range bounds combine to one
exponential in the distance `t` of the centers. -/
private lemma pair_cov_tail {R A_R C_cov C_short c_lat d t cov : ℝ} (hR : 0 < R) (hAR : 0 < A_R)
    (hCcov : 0 < C_cov) (hCshort : 0 < C_short) (hc : 0 < c_lat) (hdt : t - 1 / 4 * R ≤ d)
    (hlong : R ≤ d → cov ≤ C_cov * A_R * Real.exp (-c_lat * (d / R)))
    (hshort : d < R → cov ≤ C_short * A_R) :
    cov ≤ max (C_cov * Real.exp (c_lat / 4)) (C_short * Real.exp (5 * c_lat / 4)) * A_R *
      Real.exp (-c_lat * (t / R)) := by
  have hdiv : t / R - 1 / 4 ≤ d / R := by
    have h := div_le_div_of_nonneg_right hdt hR.le
    rwa [sub_div, mul_div_assoc, div_self hR.ne', mul_one] at h
  rcases le_or_gt R d with hd | hd
  · have hexp : Real.exp (-c_lat * (d / R)) ≤
        Real.exp (c_lat / 4) * Real.exp (-c_lat * (t / R)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc cov ≤ C_cov * A_R * Real.exp (-c_lat * (d / R)) := hlong hd
      _ ≤ C_cov * A_R * (Real.exp (c_lat / 4) * Real.exp (-c_lat * (t / R))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = C_cov * Real.exp (c_lat / 4) * A_R * Real.exp (-c_lat * (t / R)) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hd1 : d / R < 1 := (div_lt_one hR).mpr hd
    have hexp : 1 ≤ Real.exp (5 * c_lat / 4) * Real.exp (-c_lat * (t / R)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc cov ≤ C_short * A_R := hshort hd
      _ ≤ C_short * A_R * (Real.exp (5 * c_lat / 4) * Real.exp (-c_lat * (t / R))) :=
          le_mul_of_one_le_right (by positivity) hexp
      _ = C_short * Real.exp (5 * c_lat / 4) * A_R * Real.exp (-c_lat * (t / R)) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Averaging a uniform bound over two blocks of `n` sites removes the factor `n ^ 2`. -/
private lemma block_average_le {B₀ B_z : Finset (ℤ × ℤ × ℤ)}
    {covSpin : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ} {A_a A_R K E C_ratio : ℝ}
    (hcard : B_z.card = B₀.card) (hpos : 0 < B₀.card) (hAa : 0 < A_a) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hratio : A_R / A_a ≤ C_ratio)
    (hpair : ∀ i ∈ B₀, ∀ j ∈ B_z, covSpin i j ≤ K * A_R * E) :
    (∑ i ∈ B₀, ∑ j ∈ B_z, covSpin i j) / (((B₀.card : ℝ) * Real.sqrt A_a) ^ 2) ≤
      K * C_ratio * E := by
  have hn : (0 : ℝ) < (B₀.card : ℝ) := by exact_mod_cast hpos
  have hsum : ∑ i ∈ B₀, ∑ j ∈ B_z, covSpin i j ≤ (B₀.card : ℝ) ^ 2 * (K * A_R * E) := by
    have hrow : ∀ i ∈ B₀, ∑ j ∈ B_z, covSpin i j ≤ (B₀.card : ℝ) * (K * A_R * E) := by
      intro i hi
      have h := Finset.sum_le_card_nsmul B_z (covSpin i) _ (hpair i hi)
      rwa [nsmul_eq_mul, hcard] at h
    have h := Finset.sum_le_card_nsmul B₀ _ _ hrow
    rw [nsmul_eq_mul] at h
    linarith
  calc (∑ i ∈ B₀, ∑ j ∈ B_z, covSpin i j) / (((B₀.card : ℝ) * Real.sqrt A_a) ^ 2)
      ≤ (B₀.card : ℝ) ^ 2 * (K * A_R * E) / (((B₀.card : ℝ) * Real.sqrt A_a) ^ 2) :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = K * (A_R / A_a) * E := by
        rw [mul_pow, Real.sq_sqrt hAa.le]
        field_simp
    _ ≤ K * C_ratio * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hK) hE

/-! ### Part 4: the shifted sequence -/

/-- `|z - 0| = |z|` in the coordinates used by the `(3.5)` theorem. -/
private lemma dist_zero_eq (z : ℤ × ℤ × ℤ) :
    Real.sqrt (((z.1 - (0 : ℤ × ℤ × ℤ).1 : ℤ) : ℝ) ^ 2 +
        ((z.2.1 - (0 : ℤ × ℤ × ℤ).2.1 : ℤ) : ℝ) ^ 2 +
        ((z.2.2 - (0 : ℤ × ℤ × ℤ).2.2 : ℤ) : ℝ) ^ 2) =
      Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) := by
  simp

/-- The supremum in the recurrence at `|z| ≥ r` does not change when the family is set to zero on
`|w| < r / 2`, because `q < 1 / 2`. -/
private lemma image_truncate_eq {q r : ℝ} (hr : 0 ≤ r) (hq : q < 1 / 2) (F : (ℤ × ℤ × ℤ) → ℝ)
    (z : ℤ × ℤ × ℤ)
    (hz : r ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2)) :
    (fun w : ℤ × ℤ × ℤ =>
        if (1 / 2 : ℝ) * r ≤ Real.sqrt ((w.1 : ℝ) ^ 2 + (w.2.1 : ℝ) ^ 2 + (w.2.2 : ℝ) ^ 2)
          then F w else 0) '' {w : ℤ × ℤ × ℤ |
        Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
          ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * r} =
      F '' {w : ℤ × ℤ × ℤ |
        Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
          ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * r} := by
  refine Set.image_congr fun w hw => ite_eq_left ?_
  have hw' : Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
      ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * r := hw
  have htri := sqrt_sq_add_triangle (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2 : ℝ)
    ((z.1 : ℝ) - (w.1 : ℝ)) ((z.2.1 : ℝ) - (w.2.1 : ℝ)) ((z.2.2 : ℝ) - (w.2.2 : ℝ))
  simp only [add_sub_cancel] at htri
  rw [sub_sq_comm (z.1 : ℝ), sub_sq_comm (z.2.1 : ℝ), sub_sq_comm (z.2.2 : ℝ)] at htri
  nlinarith

/-! ### Part 5: the three-clause theorem -/

/-- Section 3.2, bounds (a) and (d) for the block covariance `J`, and `(3.5)` from a threshold on
(standalone). In all clauses `eucDist` is the Euclidean distance on `ℤ³`. In clauses 1 and 2, `B w`
is the closed cube of radius `a` about `w`, and
`J_z = (∑ i ∈ B 0, ∑ j ∈ B z, covSpin i j) / (|B 0| √A_a) ^ 2`.

1. **(a) Smooth-bump majorization (`P484–489`).** Let `a ≤ λ R`, let `φ ≥ 0` be at least one on the
 ball of radius `√3 λ`, and let all `covSpin i j` be nonnegative (association). For every finite
 `Λ` that contains `B 0` and `B z`, `J_z` is at most `C_1` times the covariance of the bump and
 its translate by `z`, as soon as `(S / (|B 0| √A_a)) ^ 2 ≤ C_1`. If moreover
 `S ≤ C_S R ^ 3 √A_R`, `A_R / A_a ≤ C_ratio` and `λ R / 2 ≤ a`, then
 `C_1 = C_S ^ 2 (2 / λ) ^ 6 C_ratio` is allowed, and it does not depend on `R`.
2. **(d) Lattice exponential tail (`P222–238`, `P495`).** Let `a ≤ λ R` and `√3 λ ≤ 1 / 8`. Assume
 the pair bound `(2.2)` at distances at least `R`, and the bound `C_short A_R` at distances in
 `[R / 2, R)`. If `|z| ≥ R`, then every `i ∈ B 0` and `j ∈ B z` satisfy
 `|i - j| ≥ |z| - R / 4 ≥ 3 |z| / 4 ≥ R / 2`, and
 `J_z ≤ max (C_cov exp (c_lat / 4)) (C_short exp (5 c_lat / 4)) C_ratio exp (-c_lat |z| / R)`.
3. **`(3.5)` from a threshold on (`P471–511`).** All premises on the families are required only for
 `k ≥ k₁`: `1 ≤ R k`, the bounds `0 ≤ U_R, V_R ≤ M_bdd` on `|z| ≥ R k / 2`, the recurrences on
 `|z| ≥ R k`, the bump majorization (a), the bulk limit (b) along subsequences with values at
 least `k₁`, and the lattice tail (d). The decay premise (c) concerns only the limit. The
 conclusion is `(3.5)` with one constant `C_P` that does not depend on `s`, and with thresholds
 `k_s ≥ k₁`. Premises (b) and (c) are assumptions here. In the paper they come from
 Theorem 2.1. -/
theorem sec3_group2_p3_j_bounds_and_shifted_35_proof :
    -- Clause 1: bound (a), smooth-bump majorization of `J`
    (∀ (R a : ℕ) (lam S A_a : ℝ),
      1 ≤ R → 1 ≤ a → 0 < lam → (a : ℝ) ≤ lam * (R : ℝ) → 0 < S → 0 < A_a →
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let B : (ℤ × ℤ × ℤ) → Finset (ℤ × ℤ × ℤ) := fun w => cubePts w a
      -- `J_z ≤ C_1 * cov_bump_z`
      (∀ (φ : (ℝ × ℝ × ℝ) → ℝ) (covSpin : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ),
        (∀ x, 0 ≤ φ x) →
        (∀ x : ℝ × ℝ × ℝ,
          Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) ≤ Real.sqrt 3 * lam → 1 ≤ φ x) →
        -- association
        (∀ i j, 0 ≤ covSpin i j) →
        ∀ (z : ℤ × ℤ × ℤ) (Λ : Finset (ℤ × ℤ × ℤ)), B 0 ∪ B z ⊆ Λ →
        let J_z : ℝ := (∑ i ∈ B 0, ∑ j ∈ B z, covSpin i j) /
          ((((B 0).card : ℝ) * Real.sqrt A_a) ^ 2)
        let cov_bump_z : ℝ := (1 / S ^ 2) * ∑ i ∈ Λ, ∑ j ∈ Λ,
          φ ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ)) *
            φ (((j.1 - z.1 : ℤ) : ℝ) / (R : ℝ), ((j.2.1 - z.2.1 : ℤ) : ℝ) / (R : ℝ),
              ((j.2.2 - z.2.2 : ℤ) : ℝ) / (R : ℝ)) * covSpin i j
        ∀ C_1 : ℝ, (S / (((B 0).card : ℝ) * Real.sqrt A_a)) ^ 2 ≤ C_1 →
          J_z ≤ C_1 * cov_bump_z) ∧
      -- the prefactor is bounded independently of `R`
      (∀ C_S A_R C_ratio : ℝ,
        S ≤ C_S * (R : ℝ) ^ 3 * Real.sqrt A_R → A_R / A_a ≤ C_ratio →
        lam / 2 * (R : ℝ) ≤ (a : ℝ) →
        (S / (((B 0).card : ℝ) * Real.sqrt A_a)) ^ 2 ≤ C_S ^ 2 * (2 / lam) ^ 6 * C_ratio)) ∧
    -- Clause 2: bound (d), lattice exponential tail of `J`
    (∀ (R a : ℕ) (lam A_a A_R C_cov C_short c_lat C_ratio : ℝ),
      1 ≤ R → 1 ≤ a → 0 < lam → (a : ℝ) ≤ lam * (R : ℝ) → Real.sqrt 3 * lam ≤ 1 / 8 →
      0 < A_a → 0 < A_R → 0 < C_cov → 0 < C_short → 0 < c_lat → A_R / A_a ≤ C_ratio →
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let B : (ℤ × ℤ × ℤ) → Finset (ℤ × ℤ × ℤ) := fun w => cubePts w a
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
      ∀ covSpin : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ,
      -- (i) pair bound `(2.2)`
      (∀ i j, (R : ℝ) ≤ eucDist i j →
        covSpin i j ≤ C_cov * A_R * Real.exp (-c_lat * (eucDist i j / (R : ℝ)))) →
      -- (ii) pair bound at distances in `[R / 2, R)`
      (∀ i j, eucDist i j < (R : ℝ) → (1 / 2 : ℝ) * (R : ℝ) ≤ eucDist i j →
        covSpin i j ≤ C_short * A_R) →
      ∀ z : ℤ × ℤ × ℤ, (R : ℝ) ≤ eucDist z 0 →
        (∀ i ∈ B 0, ∀ j ∈ B z,
          eucDist z 0 - (1 / 4 : ℝ) * (R : ℝ) ≤ eucDist i j ∧
          (3 / 4 : ℝ) * eucDist z 0 ≤ eucDist z 0 - (1 / 4 : ℝ) * (R : ℝ) ∧
          (1 / 2 : ℝ) * (R : ℝ) ≤ (3 / 4 : ℝ) * eucDist z 0) ∧
        (∑ i ∈ B 0, ∑ j ∈ B z, covSpin i j) / ((((B 0).card : ℝ) * Real.sqrt A_a) ^ 2) ≤
          max (C_cov * Real.exp (c_lat / 4)) (C_short * Real.exp (5 * c_lat / 4)) * C_ratio *
            Real.exp (-c_lat * (eucDist z 0 / (R : ℝ)))) ∧
    -- Clause 3: `(3.5)` when the premises hold only for `k ≥ k₁`
    (∀ (m q K_loc M_bdd c_lat C_1 C_bump C_lat r_0 : ℝ) (k₁ : ℕ) (R : ℕ → ℕ)
      (U_R V_R J_R : ℕ → (ℤ × ℤ × ℤ) → ℝ) (cov_bump : ℕ → (ℝ × ℝ × ℝ) → ℝ)
      (C_lim : (ℝ × ℝ × ℝ) → ℝ),
      0 < m → 0 < q → q < 1 / 2 → Real.exp (m * q) < 2 → 0 < K_loc →
      0 < c_lat → 0 ≤ C_1 → 0 ≤ C_bump → 0 ≤ C_lat →
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
      (∀ k ≥ k₁, 1 ≤ R k) →
      -- Nonnegativity and uniform boundedness for `|z| ≥ R_k / 2` (`P467`)
      (∀ k ≥ k₁, ∀ z : ℤ × ℤ × ℤ, (1 / 2 : ℝ) * (R k : ℝ) ≤ eucDist z 0 →
        0 ≤ U_R k z ∧ 0 ≤ V_R k z) →
      (∀ k ≥ k₁, ∀ z : ℤ × ℤ × ℤ, (1 / 2 : ℝ) * (R k : ℝ) ≤ eucDist z 0 →
        U_R k z ≤ M_bdd ∧ V_R k z ≤ M_bdd) →
      -- Finite-scale recurrences on `|z| ≥ R_k` (`P471–476`)
      (∃ k_rec : ℕ, ∀ k ≥ k_rec, ∀ z : ℤ × ℤ × ℤ, (R k : ℝ) ≤ eucDist z 0 →
        U_R k z ≤ (1 / 4 : ℝ) * sSup (U_R k '' {w : ℤ × ℤ × ℤ | eucDist w z ≤ q * (R k : ℝ)}) +
          K_loc * J_R k z ∧
        V_R k z ≤ (1 / 4 : ℝ) * sSup (V_R k '' {w : ℤ × ℤ × ℤ | eucDist w z ≤ q * (R k : ℝ)}) +
          K_loc * U_R k z) →
      -- (a) FKG / bump majorization
      (∀ k ≥ k₁, ∀ z : ℤ × ℤ × ℤ, J_R k z ≤ C_1 * cov_bump k
        ((z.1 : ℝ) / (R k : ℝ), (z.2.1 : ℝ) / (R k : ℝ), (z.2.2 : ℝ) / (R k : ℝ))) →
      -- (b) bulk limit along convergent displacements (from Theorem 2.1, Section 2)
      (∀ (φ : ℕ → ℕ), StrictMono φ → (∀ n, k₁ ≤ φ n) →
        ∀ (x : ℕ → ℝ × ℝ × ℝ) (x₀ : ℝ × ℝ × ℝ), Filter.Tendsto x Filter.atTop (nhds x₀) →
          Filter.Tendsto (fun n => cov_bump (φ n) (x n)) Filter.atTop (nhds (C_lim x₀))) →
      -- (c) reflection-semigroup decay of the rotated limiting bump covariance
      -- (from Theorem 2.1, Section 2)
      (∀ x : ℝ × ℝ × ℝ, 1 ≤ Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) →
        C_lim x ≤ C_bump *
          Real.exp (-m * (Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) - 2 * r_0))) →
      -- (d) lattice exponential tail `(2.2)`
      (∀ k ≥ k₁, ∀ z : ℤ × ℤ × ℤ, (R k : ℝ) ≤ eucDist z 0 →
        J_R k z ≤ C_lat * Real.exp (-c_lat * (eucDist z 0 / (R k : ℝ)))) →
      -- Sharp `(3.5)`, uniform in `z` for every `k ≥ k_s`
      ∃ C_P : ℝ, 0 < C_P ∧
        ∀ s : ℝ, 1 ≤ s → ∃ k_s : ℕ, k₁ ≤ k_s ∧ ∀ k ≥ k_s, ∀ z : ℤ × ℤ × ℤ,
          s * (R k : ℝ) ≤ eucDist z 0 →
          V_R k z ≤ (C_P + 1) * Real.exp (-m * s) ∧
          4 * K_loc * U_R k z ≤ (C_P + 1) * Real.exp (-m * s)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R a lam S A_a hR _ hlam ha hS hAa cubePts B
    have hcard : (B 0).card = (2 * a + 1) ^ 3 := card_cubePts 0 a
    have hD : 0 < ((B 0).card : ℝ) * Real.sqrt A_a := by
      rw [hcard]
      positivity
    refine ⟨?_, ?_⟩
    · intro φ covSpin hφ0 hφ1 hcov z Λ hΛ J_z cov_bump_z C_1 hC
      exact block_cov_le_bump_cov hR ha hS hD φ covSpin hφ0 hφ1 hcov z Λ hΛ hC
    · intro C_S A_R C_ratio hSle hratio haR
      refine scale_ratio_sq_le hR hlam hS hAa hSle hratio haR ?_
      rw [hcard]
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]) 3
  · intro R a lam A_a A_R C_cov C_short c_lat C_ratio hR _ _ ha hlam8 hAa hAR hCcov hCshort hc
      hratio cubePts B eucDist covSpin hlong hshort z hz
    have hR0 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    -- `2 √3 a ≤ 2 √3 λ R ≤ R / 4`
    have hside : 2 * (Real.sqrt 3 * (a : ℝ)) ≤ 1 / 4 * (R : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg 3)
      have h2 := mul_le_mul_of_nonneg_right hlam8 hR0.le
      linarith
    have hgeom : ∀ i ∈ B 0, ∀ j ∈ B z, eucDist z 0 - 1 / 4 * (R : ℝ) ≤ eucDist i j := by
      intro i hi j hj
      have h : eucDist z 0 ≤ eucDist i j + 2 * (Real.sqrt 3 * (a : ℝ)) := center_dist_le hi hj
      linarith
    refine ⟨fun i hi j hj => ⟨hgeom i hi j hj, by linarith, by linarith⟩, ?_⟩
    refine block_average_le ((card_cubePts z a).trans (card_cubePts 0 a).symm) ?_ hAa
      (by positivity) (Real.exp_pos _).le hratio fun i hi j hj => ?_
    · exact (card_cubePts 0 a).symm ▸ (by positivity)
    · have hd := hgeom i hi j hj
      exact pair_cov_tail hR0 hAR hCcov hCshort hc hd (hlong i j)
        fun hlt => hshort i j hlt (by linarith)
  · intro m q K_loc M_bdd c_lat C_1 C_bump C_lat r_0 k₁ R U_R V_R J_R cov_bump C_lim hm hq0 hq
      hqexp hK hc_lat hC1 hCbump hClat eucDist hR hnn hbdd hrec h_maj h_bulk h_decay h_lat
    have hnorm : ∀ z : ℤ × ℤ × ℤ, eucDist z 0 =
        Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) := dist_zero_eq
    have hball : ∀ w z : ℤ × ℤ × ℤ, eucDist w z =
        Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
          ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) := by
      intro w z
      simp only [eucDist, Int.cast_sub]
    simp only [hnorm, hball] at hnn hbdd hrec h_lat ⊢
    -- Set a family to zero on `|z| < R k / 2`.
    let trunc : (ℕ → (ℤ × ℤ × ℤ) → ℝ) → ℕ → (ℤ × ℤ × ℤ) → ℝ := fun F k z =>
      if (1 / 2 : ℝ) * (R k : ℝ) ≤
        Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) then F k z else 0
    have htrunc : ∀ (F : ℕ → (ℤ × ℤ × ℤ) → ℝ) (k : ℕ) (z : ℤ × ℤ × ℤ), (1 / 2 : ℝ) * (R k : ℝ) ≤
        Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) → trunc F k z = F k z :=
      fun F k z hz => ite_eq_left hz
    have hhalf : ∀ (k : ℕ) (z : ℤ × ℤ × ℤ), (R k : ℝ) ≤
        Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        (1 / 2 : ℝ) * (R k : ℝ) ≤
          Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) := fun k z hz => by
      linarith [(Nat.cast_nonneg (R k) : (0 : ℝ) ≤ (R k : ℝ))]
    have hge : ∀ k, k + k₁ ≥ k₁ := fun k => Nat.le_add_left k₁ k
    obtain ⟨k_rec, hk_rec⟩ := hrec
    obtain ⟨C_P, hCP, hpin⟩ :=
      sec3_smooth_bump_tail_and_euclidean_two_shell_partition_proof.2.2 m q K_loc M_bdd c_lat C_1
        C_bump C_lat r_0 (fun k => R (k + k₁)) (fun k => trunc U_R (k + k₁))
        (fun k => trunc V_R (k + k₁)) (fun k => J_R (k + k₁)) (fun k => cov_bump (k + k₁)) C_lim
        hm hq0 hq hqexp hK hc_lat hC1 hCbump hClat (fun k => hR _ (hge k))
        (fun k z => by
          by_cases hz : (1 / 2 : ℝ) * (R (k + k₁) : ℝ) ≤
              Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2)
          · exact (hnn _ (hge k) z hz).1.trans_eq (htrunc U_R _ z hz).symm
          · exact (ite_eq_right hz).ge)
        (fun k z => by
          by_cases hz : (1 / 2 : ℝ) * (R (k + k₁) : ℝ) ≤
              Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2)
          · exact (hnn _ (hge k) z hz).2.trans_eq (htrunc V_R _ z hz).symm
          · exact (ite_eq_right hz).ge)
        (fun k z hz => ⟨(htrunc U_R _ z hz).trans_le (hbdd _ (hge k) z hz).1,
          (htrunc V_R _ z hz).trans_le (hbdd _ (hge k) z hz).2⟩)
        ⟨k_rec, fun k hk z hz => by
          have hzz := hhalf _ z hz
          have hUV := hk_rec (k + k₁) (hk.trans (Nat.le_add_right k k₁)) z hz
          have hRnn : (0 : ℝ) ≤ (R (k + k₁) : ℝ) := Nat.cast_nonneg _
          have hU := image_truncate_eq hRnn hq (U_R (k + k₁)) z hz
          have hV := image_truncate_eq hRnn hq (V_R (k + k₁)) z hz
          rw [← hU, ← hV] at hUV
          have eU := htrunc U_R _ z hzz
          have eV := htrunc V_R _ z hzz
          exact ⟨eU.trans_le hUV.1, eV.trans_le (by rw [eU]; exact hUV.2)⟩⟩
        (fun k z => h_maj _ (hge k) z)
        (fun φ hφ x x₀ hx => h_bulk (fun n => φ n + k₁) (fun _ _ hlt =>
          Nat.add_lt_add_right (hφ hlt) k₁) (fun n => hge (φ n)) x x₀ hx)
        h_decay (fun k z hz => h_lat _ (hge k) z hz)
    refine ⟨C_P, hCP, fun s hs => ?_⟩
    obtain ⟨k_s, hk_s⟩ := hpin s hs
    refine ⟨k_s + k₁, Nat.le_add_left k₁ k_s, fun k hk z hz => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left k₁ k_s).trans hk)
    have hzR : (R (n + k₁) : ℝ) ≤
        Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) :=
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hs).trans hz
    have hzz := hhalf _ z hzR
    have h := hk_s n (Nat.le_of_add_le_add_right hk) z hz
    exact ⟨(htrunc V_R _ z hzz).symm.trans_le h.1,
      (congrArg (4 * K_loc * ·) (htrunc U_R _ z hzz).symm).trans_le h.2⟩

end IsingStableParticles.Proofs
