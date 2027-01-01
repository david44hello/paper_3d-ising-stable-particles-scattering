-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath

import IsingStableParticles.Proofs.Wave9Group2UVRecurrenceAndLimsup
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-!
# Section 3: smooth-bump tail `(3.4)`, the paper's Euclidean shells on `ℤ³`, and `(3.5)`

Standalone (no new `Defs`), Section 3.2 `P471–511` and Section 3.3 `P517–538`:

1. **Tail `(3.4)`.** The bump majorant converges along convergent displacements and its limit decays
 like `exp (-m (|x| - 2 r_0))`; the lattice bound `(2.2)` controls `|z| / R ≥ M_cut`, where
 `M_cut = max s ((m s + log (C_lat + 1)) / c_lat)`. Bolzano–Weierstrass on the closed annulus
 `s ≤ |x| ≤ M_cut` turns the pointwise limit into a bound that is uniform in `z`. The convergence
 premise (b) and the decay premise (c) come from Theorem 2.1, so this step depends on Section 2.
2. **Two-shell geometry.** The shells have thickness one, with the inner edge included and the outer
 edge excluded: `s R ≤ |x - z₀| < s R + 1` and `(1 + ρ) s R ≤ |x - z₀| < (1 + ρ) s R + 1`. The
 triangle inequality gives nearest-neighbor separation and the gap `ρ s R - 1` between the ball
 `E` and the second shell. Grid cubes of side `a` partition each shell.
3. **Linked `(3.5)`.** Clause 1 supplies the `(3.4)` premise of
 `sec3_cube_enlargement_partition_and_limsup_uv_recurrence_proof`, which gives the pin bound.
-/

/-! ### Part 1: the uniform tail bound `(3.4)` -/

/-- Beyond the cutoff `(m s + log (C_lat + 1)) / c_lat` the lattice exponential bound is at most
`exp (-m s)`. -/
private lemma lattice_tail_beyond_cutoff {m c_lat C_lat s t : ℝ}
    (hc_lat : 0 < c_lat) (hClat : 0 ≤ C_lat)
    (ht : (m * s + Real.log (C_lat + 1)) / c_lat ≤ t) :
    C_lat * Real.exp (-c_lat * t) ≤ Real.exp (-m * s) := by
  have hpos : 0 < C_lat + 1 := by linarith
  have hct : m * s + Real.log (C_lat + 1) ≤ c_lat * t := by
    have h := (div_le_iff₀ hc_lat).mp ht
    linarith
  have hexp : Real.exp (-c_lat * t) ≤ (C_lat + 1)⁻¹ * Real.exp (-m * s) := by
    have h := Real.exp_le_exp.mpr (show -c_lat * t ≤ -Real.log (C_lat + 1) + (-m * s) by linarith)
    rwa [Real.exp_add, Real.exp_neg, Real.exp_log hpos] at h
  have hfrac : C_lat * (C_lat + 1)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  calc C_lat * Real.exp (-c_lat * t)
      ≤ C_lat * ((C_lat + 1)⁻¹ * Real.exp (-m * s)) := mul_le_mul_of_nonneg_left hexp hClat
    _ = (C_lat * (C_lat + 1)⁻¹) * Real.exp (-m * s) := by ring
    _ ≤ 1 * Real.exp (-m * s) := mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le
    _ = Real.exp (-m * s) := one_mul _

/-- The closed Euclidean annulus `s ≤ |x| ≤ M` in `ℝ³` is compact. -/
private lemma isCompact_annulus (s M : ℝ) :
    IsCompact {x : ℝ × ℝ × ℝ |
      s ≤ Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) ∧
        Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) ≤ M} := by
  have hcont : Continuous fun x : ℝ × ℝ × ℝ =>
      Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) := by fun_prop
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := ((-M, -M, -M) : ℝ × ℝ × ℝ)) (b := (M, M, M)))
    ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)) ?_
  intro x hx
  have hxM : Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) ≤ M := hx.2
  have hM : 0 ≤ M := le_trans (Real.sqrt_nonneg _) hxM
  have hsq : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 ≤ M ^ 2 := (Real.sqrt_le_left hM).mp hxM
  have h1 := abs_le_of_sq_le_sq' (show x.1 ^ 2 ≤ M ^ 2 by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2]) hM
  have h2 := abs_le_of_sq_le_sq' (show x.2.1 ^ 2 ≤ M ^ 2 by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2]) hM
  have h3 := abs_le_of_sq_le_sq' (show x.2.2 ^ 2 ≤ M ^ 2 by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]) hM
  exact ⟨⟨h1.1, h2.1, h3.1⟩, ⟨h1.2, h2.2, h3.2⟩⟩

/-- Scaling identity `|z / R| = |z| / R`. -/
private lemma sqrt_scaled (z : ℤ × ℤ × ℤ) {r : ℝ} (hr : 0 < r) :
    Real.sqrt (((z.1 : ℝ) / r) ^ 2 + ((z.2.1 : ℝ) / r) ^ 2 + ((z.2.2 : ℝ) / r) ^ 2) =
      Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) / r := by
  have hsplit : ((z.1 : ℝ) / r) ^ 2 + ((z.2.1 : ℝ) / r) ^ 2 + ((z.2.2 : ℝ) / r) ^ 2 =
      ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) / r ^ 2 := by
    rw [div_pow, div_pow, div_pow]
    ring
  rw [hsplit, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]

/-- Tail `(3.4)`: contradiction argument by Bolzano–Weierstrass on the annulus
`s ≤ |x| ≤ M_cut`, with the lattice bound beyond `M_cut`. -/
private lemma smooth_bump_tail
    {m c_lat C_1 C_bump C_lat r_0 : ℝ}
    (hm : 0 < m) (hc_lat : 0 < c_lat) (hC1 : 0 ≤ C_1) (hCbump : 0 ≤ C_bump) (hClat : 0 ≤ C_lat)
    (R : ℕ → ℕ) (hR : ∀ k, 1 ≤ R k)
    (J_R : ℕ → (ℤ × ℤ × ℤ) → ℝ) (cov_bump : ℕ → (ℝ × ℝ × ℝ) → ℝ) (C_lim : (ℝ × ℝ × ℝ) → ℝ)
    (h_maj : ∀ k z, J_R k z ≤
      C_1 * cov_bump k ((z.1 : ℝ) / (R k : ℝ), (z.2.1 : ℝ) / (R k : ℝ), (z.2.2 : ℝ) / (R k : ℝ)))
    (h_bulk : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (x : ℕ → ℝ × ℝ × ℝ) (x₀ : ℝ × ℝ × ℝ),
      Filter.Tendsto x Filter.atTop (nhds x₀) →
        Filter.Tendsto (fun n => cov_bump (φ n) (x n)) Filter.atTop (nhds (C_lim x₀)))
    (h_decay : ∀ x : ℝ × ℝ × ℝ, 1 ≤ Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) →
      C_lim x ≤ C_bump *
        Real.exp (-m * (Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) - 2 * r_0)))
    (h_lat : ∀ k z, (R k : ℝ) ≤
        Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
      J_R k z ≤ C_lat * Real.exp (-c_lat *
        (Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) / (R k : ℝ))))
    (s : ℝ) (hs : 1 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    ∃ k0 : ℕ, ∀ k ≥ k0, ∀ z : ℤ × ℤ × ℤ,
      s * (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        J_R k z ≤ (C_1 * C_bump * Real.exp (2 * m * r_0) + 1) * Real.exp (-m * s) + ε := by
  have hRpos : ∀ k, (0 : ℝ) < (R k : ℝ) := fun k => by exact_mod_cast hR k
  have hexp_pos : 0 < Real.exp (-m * s) := Real.exp_pos _
  have hA_nn : 0 ≤ C_1 * C_bump * Real.exp (2 * m * r_0) := by positivity
  by_contra hcon
  -- Extract scales `φ n → ∞` and violating displacements `z n`.
  have hfreq : ∃ᶠ k in Filter.atTop, ∃ z : ℤ × ℤ × ℤ,
      s * (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) ∧
        (C_1 * C_bump * Real.exp (2 * m * r_0) + 1) * Real.exp (-m * s) + ε < J_R k z := by
    rw [Filter.frequently_atTop]
    intro k0
    by_contra hno
    refine hcon ⟨k0, fun k hk z hz => ?_⟩
    by_contra hlt
    exact hno ⟨k, hk, z, hz, not_le.mp hlt⟩
  obtain ⟨φ, hφ, hviol⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose z hz_far hz_big using hviol
  let M_cut : ℝ := max s ((m * s + Real.log (C_lat + 1)) / c_lat)
  let x : ℕ → ℝ × ℝ × ℝ := fun n =>
    (((z n).1 : ℝ) / (R (φ n) : ℝ), ((z n).2.1 : ℝ) / (R (φ n) : ℝ),
      ((z n).2.2 : ℝ) / (R (φ n) : ℝ))
  -- The rescaled displacements stay in the closed annulus `s ≤ |x| ≤ M_cut`.
  have hx_mem : ∀ n, x n ∈ {y : ℝ × ℝ × ℝ |
      s ≤ Real.sqrt (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) ∧
        Real.sqrt (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) ≤ M_cut} := by
    intro n
    have hnorm : Real.sqrt ((x n).1 ^ 2 + (x n).2.1 ^ 2 + (x n).2.2 ^ 2) =
        Real.sqrt (((z n).1 : ℝ) ^ 2 + ((z n).2.1 : ℝ) ^ 2 + ((z n).2.2 : ℝ) ^ 2) /
          (R (φ n) : ℝ) := sqrt_scaled (z n) (hRpos (φ n))
    have hlow : s ≤ Real.sqrt ((x n).1 ^ 2 + (x n).2.1 ^ 2 + (x n).2.2 ^ 2) := by
      rw [hnorm, le_div_iff₀ (hRpos (φ n))]
      exact hz_far n
    refine ⟨hlow, ?_⟩
    by_contra hgt
    have hgt' := (not_le.mp hgt).le
    have hR_le : (R (φ n) : ℝ) ≤
        Real.sqrt (((z n).1 : ℝ) ^ 2 + ((z n).2.1 : ℝ) ^ 2 + ((z n).2.2 : ℝ) ^ 2) :=
      le_trans (by nlinarith [hRpos (φ n)]) (hz_far n)
    have hJ := h_lat (φ n) (z n) hR_le
    rw [← hnorm] at hJ
    have htail := lattice_tail_beyond_cutoff (m := m) (s := s) hc_lat hClat
      (le_trans (le_max_right _ _) hgt')
    have hbig := hz_big n
    nlinarith [mul_nonneg hA_nn hexp_pos.le]
  obtain ⟨x₀, hx₀, ψ, hψ, hlim⟩ := (isCompact_annulus s M_cut).tendsto_subseq hx_mem
  -- Pass to the limit along the subsequence.
  have hcov := h_bulk (φ ∘ ψ) (hφ.comp hψ) (x ∘ ψ) x₀ hlim
  have hcov' := hcov.const_mul C_1
  have hge : (C_1 * C_bump * Real.exp (2 * m * r_0) + 1) * Real.exp (-m * s) + ε ≤
      C_1 * C_lim x₀ :=
    ge_of_tendsto' hcov' fun n =>
      le_trans (hz_big (ψ n)).le (h_maj (φ (ψ n)) (z (ψ n)))
  have hx₀_low : s ≤ Real.sqrt (x₀.1 ^ 2 + x₀.2.1 ^ 2 + x₀.2.2 ^ 2) := hx₀.1
  have hdec := h_decay x₀ (le_trans hs hx₀_low)
  have hexp : Real.exp (-m * (Real.sqrt (x₀.1 ^ 2 + x₀.2.1 ^ 2 + x₀.2.2 ^ 2) - 2 * r_0)) ≤
      Real.exp (2 * m * r_0) * Real.exp (-m * s) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hle : C_1 * C_lim x₀ ≤ C_1 * C_bump * Real.exp (2 * m * r_0) * Real.exp (-m * s) :=
    calc C_1 * C_lim x₀
        ≤ C_1 * (C_bump * (Real.exp (2 * m * r_0) * Real.exp (-m * s))) :=
          mul_le_mul_of_nonneg_left
            (le_trans hdec (mul_le_mul_of_nonneg_left hexp hCbump)) hC1
      _ = C_1 * C_bump * Real.exp (2 * m * r_0) * Real.exp (-m * s) := by ring
  linarith

/-! ### Part 2: Euclidean lattice geometry -/

/-- Minkowski's inequality in `ℝ³`, in coordinates. -/
private lemma sqrt_add_sq_le (a1 a2 a3 b1 b2 b3 : ℝ) :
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

/-- Triangle inequality for the Euclidean distance on `ℤ³`. -/
private lemma lattice_dist_triangle (u v w : ℤ × ℤ × ℤ) :
    Real.sqrt (((u.1 - w.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - w.2.1 : ℤ) : ℝ) ^ 2 +
        ((u.2.2 - w.2.2 : ℤ) : ℝ) ^ 2) ≤
      Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
        ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2) +
      Real.sqrt (((v.1 - w.1 : ℤ) : ℝ) ^ 2 + ((v.2.1 - w.2.1 : ℤ) : ℝ) ^ 2 +
        ((v.2.2 - w.2.2 : ℤ) : ℝ) ^ 2) := by
  have h := sqrt_add_sq_le ((u.1 - v.1 : ℤ) : ℝ) ((u.2.1 - v.2.1 : ℤ) : ℝ)
    ((u.2.2 - v.2.2 : ℤ) : ℝ) ((v.1 - w.1 : ℤ) : ℝ) ((v.2.1 - w.2.1 : ℤ) : ℝ)
    ((v.2.2 - w.2.2 : ℤ) : ℝ)
  have h1 : ((u.1 - v.1 : ℤ) : ℝ) + ((v.1 - w.1 : ℤ) : ℝ) = ((u.1 - w.1 : ℤ) : ℝ) := by
    push_cast; ring
  have h2 : ((u.2.1 - v.2.1 : ℤ) : ℝ) + ((v.2.1 - w.2.1 : ℤ) : ℝ) =
      ((u.2.1 - w.2.1 : ℤ) : ℝ) := by push_cast; ring
  have h3 : ((u.2.2 - v.2.2 : ℤ) : ℝ) + ((v.2.2 - w.2.2 : ℤ) : ℝ) =
      ((u.2.2 - w.2.2 : ℤ) : ℝ) := by push_cast; ring
  rwa [h1, h2, h3] at h

/-- Nearest neighbors are at Euclidean distance one. -/
private lemma lattice_dist_neighbor (x y : ℤ × ℤ × ℤ)
    (hxy : |x.1 - y.1| + |x.2.1 - y.2.1| + |x.2.2 - y.2.2| = 1) :
    Real.sqrt (((y.1 - x.1 : ℤ) : ℝ) ^ 2 + ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 +
      ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) = 1 := by
  have hsq : ∀ t : ℤ, |t| = 0 ∨ |t| = 1 → t ^ 2 = |t| := by
    intro t ht
    rw [← sq_abs]
    rcases ht with ht | ht <;> rw [ht] <;> norm_num
  have h1 := abs_nonneg (x.1 - y.1)
  have h2 := abs_nonneg (x.2.1 - y.2.1)
  have h3 := abs_nonneg (x.2.2 - y.2.2)
  have hsum : (y.1 - x.1) ^ 2 + (y.2.1 - x.2.1) ^ 2 + (y.2.2 - x.2.2) ^ 2 = 1 := by
    have e1 := hsq (x.1 - y.1) (by omega)
    have e2 := hsq (x.2.1 - y.2.1) (by omega)
    have e3 := hsq (x.2.2 - y.2.2) (by omega)
    calc (y.1 - x.1) ^ 2 + (y.2.1 - x.2.1) ^ 2 + (y.2.2 - x.2.2) ^ 2
        = (x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2 := by ring
      _ = 1 := by rw [e1, e2, e3]; exact hxy
  have hcast : ((y.1 - x.1 : ℤ) : ℝ) ^ 2 + ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 +
      ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast hsum
  rw [hcast, Real.sqrt_one]

/-- An integer of absolute value at most `B` lies within `⌊B⌋` of zero. -/
private lemma int_mem_floor_of_sq_le {t c : ℤ} {B : ℝ} (hB : 0 ≤ B)
    (h : ((t - c : ℤ) : ℝ) ^ 2 ≤ B ^ 2) :
    t ∈ Finset.Icc (c - (Nat.floor B : ℤ)) (c + (Nat.floor B : ℤ)) := by
  have habs : |((t - c : ℤ) : ℝ)| ≤ B := abs_le_of_sq_le_sq h hB
  have hnat : (t - c).natAbs ≤ Nat.floor B := by
    refine Nat.le_floor ?_
    rwa [Nat.cast_natAbs, Int.cast_abs]
  rw [Finset.mem_Icc]
  omega

/-- A lattice point of the closed Euclidean ball of radius `B` lies in the cube of radius `⌊B⌋`. -/
private lemma mem_cube_of_sqDist_le (c x : ℤ × ℤ × ℤ) {B : ℝ} (hB : 0 ≤ B)
    (h : ((x.1 - c.1 : ℤ) : ℝ) ^ 2 + ((x.2.1 - c.2.1 : ℤ) : ℝ) ^ 2 +
      ((x.2.2 - c.2.2 : ℤ) : ℝ) ^ 2 ≤ B ^ 2) :
    x ∈ Finset.Icc (c.1 - (Nat.floor B : ℤ)) (c.1 + (Nat.floor B : ℤ)) ×ˢ
      Finset.Icc (c.2.1 - (Nat.floor B : ℤ)) (c.2.1 + (Nat.floor B : ℤ)) ×ˢ
      Finset.Icc (c.2.2 - (Nat.floor B : ℤ)) (c.2.2 + (Nat.floor B : ℤ)) := by
  have h1 := sq_nonneg ((x.1 - c.1 : ℤ) : ℝ)
  have h2 := sq_nonneg ((x.2.1 - c.2.1 : ℤ) : ℝ)
  have h3 := sq_nonneg ((x.2.2 - c.2.2 : ℤ) : ℝ)
  exact Finset.mem_product.mpr ⟨int_mem_floor_of_sq_le hB (by linarith),
    Finset.mem_product.mpr ⟨int_mem_floor_of_sq_le hB (by linarith),
      int_mem_floor_of_sq_le hB (by linarith)⟩⟩

/-- A site of the cube of radius `a` about `c` is at Euclidean distance at most `√3 a` from `c`. -/
private lemma dist_le_of_mem_cube (c x : ℤ × ℤ × ℤ) (a : ℕ)
    (hx : x ∈ Finset.Icc (c.1 - (a : ℤ)) (c.1 + (a : ℤ)) ×ˢ
      Finset.Icc (c.2.1 - (a : ℤ)) (c.2.1 + (a : ℤ)) ×ˢ
      Finset.Icc (c.2.2 - (a : ℤ)) (c.2.2 + (a : ℤ))) :
    Real.sqrt (((x.1 - c.1 : ℤ) : ℝ) ^ 2 + ((x.2.1 - c.2.1 : ℤ) : ℝ) ^ 2 +
      ((x.2.2 - c.2.2 : ℤ) : ℝ) ^ 2) ≤ Real.sqrt 3 * (a : ℝ) := by
  have hcoord : ∀ t u : ℤ, t ∈ Finset.Icc (u - (a : ℤ)) (u + (a : ℤ)) →
      ((t - u : ℤ) : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by
    intro t u ht
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
    have hsq : (t - u) ^ 2 ≤ (a : ℤ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    exact_mod_cast hsq
  obtain ⟨hx1, hx23⟩ := Finset.mem_product.mp hx
  obtain ⟨hx2, hx3⟩ := Finset.mem_product.mp hx23
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  rw [mul_pow, h3]
  linarith [hcoord _ _ hx1, hcoord _ _ hx2, hcoord _ _ hx3]

/-- The cube of radius `⌊B + 1⌋` loses no lattice point of the open ball of radius `B + 1`. -/
private lemma mem_cube_of_dist_lt (c x : ℤ × ℤ × ℤ) {B : ℝ} {r : ℕ} (hB : 0 ≤ B)
    (hr : Nat.floor (B + 1) = r)
    (h : Real.sqrt (((x.1 - c.1 : ℤ) : ℝ) ^ 2 + ((x.2.1 - c.2.1 : ℤ) : ℝ) ^ 2 +
      ((x.2.2 - c.2.2 : ℤ) : ℝ) ^ 2) < B + 1) :
    x ∈ Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
      Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
      Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ)) := by
  have hB1 : 0 ≤ B + 1 := by linarith
  rw [← hr]
  exact mem_cube_of_sqDist_le c x hB1 ((Real.sqrt_le_left hB1).mp h.le)

/-! ### Part 3: partition by grid cubes of side `a` -/

/-- Two integers in the same grid interval of length `a` differ by at most `a`. -/
private lemma mem_Icc_of_same_cell {b t u a : ℤ} (ha : 0 < a)
    (h : (t - b) / a = (u - b) / a) : t ∈ Finset.Icc (u - a) (u + a) := by
  have ht := Int.mul_ediv_add_emod (t - b) a
  have hu := Int.mul_ediv_add_emod (u - b) a
  have ht0 := Int.emod_nonneg (t - b) ha.ne'
  have hu0 := Int.emod_nonneg (u - b) ha.ne'
  have ht1 := Int.emod_lt_of_pos (t - b) ha
  have hu1 := Int.emod_lt_of_pos (u - b) ha
  rw [h] at ht
  rw [Finset.mem_Icc]
  constructor <;> linarith

/-- The cell index of a point of `[c - r, c + r]` lies in `[0, ⌊2 r / a⌋]`. -/
private lemma cell_index_mem {c t : ℤ} {r a : ℕ} (ha : 1 ≤ a)
    (h : t ∈ Finset.Icc (c - (r : ℤ)) (c + (r : ℤ))) :
    (t - (c - (r : ℤ))) / (a : ℤ) ∈ Finset.Icc (0 : ℤ) ((2 * r / a : ℕ) : ℤ) := by
  have ha' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  rw [Finset.mem_Icc] at h ⊢
  refine ⟨Int.ediv_nonneg (by linarith [h.1]) ha'.le, ?_⟩
  push_cast
  exact Int.ediv_le_ediv ha' (by linarith [h.2])

/-- Partition of a finite set `S ⊆ c + [-r, r]³` by grid cubes of side `a` into at most
`(⌊2 r / a⌋ + 1)³` nonempty patches, each inside the cube of radius `a` about one of its sites. -/
private lemma grid_cube_partition (c : ℤ × ℤ × ℤ) (r a : ℕ) (ha : 1 ≤ a)
    (S : Finset (ℤ × ℤ × ℤ))
    (hS : S ⊆ Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
      Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
      Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))) :
    ∃ (p : ℕ) (U : Fin p → Finset (ℤ × ℤ × ℤ)) (w : Fin p → ℤ × ℤ × ℤ),
      p ≤ (2 * r / a + 1) ^ 3 ∧
      (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
      Finset.univ.biUnion U = S ∧
      ∀ i : Fin p, w i ∈ S ∧
        U i ⊆ Finset.Icc ((w i).1 - (a : ℤ)) ((w i).1 + (a : ℤ)) ×ˢ
          Finset.Icc ((w i).2.1 - (a : ℤ)) ((w i).2.1 + (a : ℤ)) ×ˢ
          Finset.Icc ((w i).2.2 - (a : ℤ)) ((w i).2.2 + (a : ℤ)) := by
  have ha' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  let idx : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun x =>
    ((x.1 - (c.1 - (r : ℤ))) / (a : ℤ), (x.2.1 - (c.2.1 - (r : ℤ))) / (a : ℤ),
      (x.2.2 - (c.2.2 - (r : ℤ))) / (a : ℤ))
  let T : Finset (ℤ × ℤ × ℤ) := S.image idx
  let I : Finset ℤ := Finset.Icc (0 : ℤ) ((2 * r / a : ℕ) : ℤ)
  have hT_sub : T ⊆ I ×ˢ I ×ˢ I := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    have hx' := hS hx
    rw [Finset.mem_product, Finset.mem_product] at hx'
    exact Finset.mem_product.mpr ⟨cell_index_mem ha hx'.1,
      Finset.mem_product.mpr ⟨cell_index_mem ha hx'.2.1, cell_index_mem ha hx'.2.2⟩⟩
  have hI_card : I.card = 2 * r / a + 1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    generalize 2 * r / a = q
    omega
  have hT_card : T.card ≤ (2 * r / a + 1) ^ 3 := by
    refine le_trans (Finset.card_le_card hT_sub) (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_product, hI_card]
    ring
  let e : Fin T.card ≃ T := T.equivFin.symm
  have hrep : ∀ i : Fin T.card, ∃ x ∈ S, idx x = (e i).1 := fun i =>
    Finset.mem_image.mp (e i).2
  choose w hwS hw_idx using hrep
  refine ⟨T.card, fun i => S.filter (fun x => idx x = (e i).1), w, hT_card, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have h1 := (Finset.mem_filter.mp hxi).2
    have h2 := (Finset.mem_filter.mp hxj).2
    exact hij (e.injective (Subtype.ext (h1.symm.trans h2)))
  · ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨i, _, hxi⟩
      exact (Finset.mem_filter.mp hxi).1
    · intro hx
      refine ⟨e.symm ⟨idx x, Finset.mem_image_of_mem idx hx⟩, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
      rw [Equiv.apply_symm_apply]
  · intro i
    refine ⟨hwS i, fun x hx => ?_⟩
    have hidx : idx x = idx (w i) := (Finset.mem_filter.mp hx).2.trans (hw_idx i).symm
    have h1 : (x.1 - (c.1 - (r : ℤ))) / (a : ℤ) = ((w i).1 - (c.1 - (r : ℤ))) / (a : ℤ) :=
      congrArg Prod.fst hidx
    have h2 : (x.2.1 - (c.2.1 - (r : ℤ))) / (a : ℤ) =
        ((w i).2.1 - (c.2.1 - (r : ℤ))) / (a : ℤ) := congrArg (fun t => t.2.1) hidx
    have h3 : (x.2.2 - (c.2.2 - (r : ℤ))) / (a : ℤ) =
        ((w i).2.2 - (c.2.2 - (r : ℤ))) / (a : ℤ) := congrArg (fun t => t.2.2) hidx
    exact Finset.mem_product.mpr ⟨mem_Icc_of_same_cell ha' h1,
      Finset.mem_product.mpr ⟨mem_Icc_of_same_cell ha' h2, mem_Icc_of_same_cell ha' h3⟩⟩

/-! ### Part 4: the three-clause theorem -/

/-- Section 3.2 `(3.4)`, `(3.5)` and Section 3.3 geometry (standalone).

1. **Smooth-bump tail `(3.4)` (`P481–494`).** Let `J_R k` be majorized by `C_1` times a bump
 covariance that converges along convergent displacements, let the limit decay like
 `C_bump * exp (-m (|x| - 2 r_0))` for `|x| ≥ 1`, and let `J_R k` satisfy the lattice bound
 `(2.2)` for `|z| ≥ R k`. Then for every `s ≥ 1` and `ε > 0`, for all large `k` and all `z` with
 `|z| ≥ s R k`, `J_R k z ≤ (C_1 * C_bump * exp (2 m r_0) + 1) * exp (-m s) + ε`.
 Premises (b) and (c) are assumptions here. In the paper they come from Theorem 2.1 (the bulk
 limit and its reflection semigroup), so this step still depends on Section 2.
2. **The paper's two shells on `ℤ³` (`P517–538`).** Let `E_ball` be the sites with
 `|x - z₀| < s R + 1`, `Shell₁` those with `s R ≤ |x - z₀| < s R + 1`, and `Shell₂` those with
 `(1 + ρ) s R ≤ |x - z₀| < (1 + ρ) s R + 1`. Assume `√3 a ≤ ρ s R`. Then: (i) every nearest
 neighbor of a site inside a shell stays in the ball bounded by that shell; (ii) the cube of
 radius `a` about `z₀` lies strictly inside `Shell₁`; (iii) `E_ball` misses `Shell₂`, and their
 distance is at least `ρ s R - 1`; (iv) grid cubes of side `a` split the shells into at most
 `(2 (s R + 1) / a + 1) ^ 3`, respectively `(2 (r_out + 1) / a + 1) ^ 3`, disjoint patches, each
 in the cube of radius `a` about one of its sites. Centers on `Shell₁` are at distance at least
 `s R` from `z₀`. Centers on `Shell₂` are at distance less than `(1 + 2 ρ) s R`, so passing from
 `z₀` to such a center lowers a distance by at most `(1 + 2 ρ) s R`.
3. **Linked pin bound `(3.5)` (`P471–511`).** The finite-scale recurrences for the nonnegative
 families `U_R`, `V_R`, their uniform bound `M_bdd` on `|z| ≥ R k / 2`, and premises (a)–(d) of
 clause 1 give one constant `C_P`, independent of `s`, such that for each `s ≥ 1`, all large `k`
 and all `z` with `|z| ≥ s R k`, both `V_R k z` and `4 K_loc U_R k z` are at most
 `(C_P + 1) * exp (-m s)`. As in clause 1, premises (b) and (c) come from Theorem 2.1. -/
theorem sec3_smooth_bump_tail_and_euclidean_two_shell_partition_proof :
    -- Clause 1: smooth-bump tail `(3.4)`
    (∀ (m c_lat C_1 C_bump C_lat r_0 : ℝ),
      0 < m → 0 < c_lat → 0 ≤ C_1 → 0 ≤ C_bump → 0 ≤ C_lat →
      ∀ (R : ℕ → ℕ), (∀ k, 1 ≤ R k) →
      ∀ (J_R : ℕ → (ℤ × ℤ × ℤ) → ℝ) (cov_bump : ℕ → (ℝ × ℝ × ℝ) → ℝ)
        (C_lim : (ℝ × ℝ × ℝ) → ℝ),
      -- (a) FKG / bump majorization
      (∀ k z, J_R k z ≤ C_1 * cov_bump k
        ((z.1 : ℝ) / (R k : ℝ), (z.2.1 : ℝ) / (R k : ℝ), (z.2.2 : ℝ) / (R k : ℝ))) →
      -- (b) bulk limit along convergent displacements (from Theorem 2.1, Section 2)
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (x : ℕ → ℝ × ℝ × ℝ) (x₀ : ℝ × ℝ × ℝ),
        Filter.Tendsto x Filter.atTop (nhds x₀) →
          Filter.Tendsto (fun n => cov_bump (φ n) (x n)) Filter.atTop (nhds (C_lim x₀))) →
      -- (c) reflection-semigroup decay of the rotated limiting bump covariance
      -- (from Theorem 2.1, Section 2)
      (∀ x : ℝ × ℝ × ℝ, 1 ≤ Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) →
        C_lim x ≤ C_bump *
          Real.exp (-m * (Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) - 2 * r_0))) →
      -- (d) lattice exponential tail `(2.2)`
      (∀ k z, (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        J_R k z ≤ C_lat * Real.exp (-c_lat *
          (Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) / (R k : ℝ)))) →
      ∀ s : ℝ, 1 ≤ s → ∀ ε : ℝ, 0 < ε →
        ∃ k0 : ℕ, ∀ k ≥ k0, ∀ z : ℤ × ℤ × ℤ,
          s * (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
            J_R k z ≤ (C_1 * C_bump * Real.exp (2 * m * r_0) + 1) * Real.exp (-m * s) + ε) ∧
    -- Clause 2: the paper's Euclidean shells of thickness one on `ℤ³`
    (∀ (R a s : ℕ) (ρ : ℝ) (z₀ : ℤ × ℤ × ℤ),
      3 ≤ R → 1 ≤ a → 1 ≤ s → 0 < ρ → ρ < 1 / 4 →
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
      -- (i) nearest-neighbor separation
      ((∀ x ∈ E_ball \ Shell₁, ∀ y : ℤ × ℤ × ℤ,
          |x.1 - y.1| + |x.2.1 - y.2.1| + |x.2.2 - y.2.2| = 1 → y ∈ E_ball) ∧
        (∀ x ∈ OuterBall \ Shell₂, ∀ y : ℤ × ℤ × ℤ,
          |x.1 - y.1| + |x.2.1 - y.2.1| + |x.2.2 - y.2.2| = 1 → y ∈ OuterBall)) ∧
      -- (ii) the center cube lies strictly inside the first shell
      cubePts z₀ a ⊆ E_ball \ Shell₁ ∧
      -- (iii) quantitative separation of `E_ball` from the second shell
      (E_ball ⊆ OuterBall ∧ Disjoint E_ball Shell₂ ∧
        ∀ x ∈ E_ball, ∀ y ∈ Shell₂, ρ * (s : ℝ) * (R : ℝ) - 1 ≤ eucDist x y) ∧
      -- (iv) grid-cube partitions of both shells and distance bounds for the centers
      ∃ (p₁ p₂ : ℕ) (U_pat : Fin p₁ → Finset (ℤ × ℤ × ℤ))
        (V_pat : Fin p₂ → Finset (ℤ × ℤ × ℤ))
        (w₁ : Fin p₁ → ℤ × ℤ × ℤ) (w₂ : Fin p₂ → ℤ × ℤ × ℤ),
        (∀ i j : Fin p₁, i ≠ j → Disjoint (U_pat i) (U_pat j)) ∧
        (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
        Finset.univ.biUnion U_pat = Shell₁ ∧
        Finset.univ.biUnion V_pat = Shell₂ ∧
        p₁ ≤ (2 * (s * R + 1) / a + 1) ^ 3 ∧
        p₂ ≤ (2 * (r_out + 1) / a + 1) ^ 3 ∧
        (∀ i, (U_pat i).Nonempty →
          w₁ i ∈ Shell₁ ∧ U_pat i ⊆ cubePts (w₁ i) a ∧
            (s : ℝ) * (R : ℝ) ≤ eucDist (w₁ i) z₀) ∧
        (∀ j, (V_pat j).Nonempty →
          w₂ j ∈ Shell₂ ∧ V_pat j ⊆ cubePts (w₂ j) a ∧
            eucDist (w₂ j) z₀ < (1 + 2 * ρ) * (s : ℝ) * (R : ℝ)) ∧
        (∀ y : ℤ × ℤ × ℤ, ∀ j, (V_pat j).Nonempty →
          eucDist y z₀ - (1 + 2 * ρ) * (s : ℝ) * (R : ℝ) ≤ eucDist y (w₂ j))) ∧
    -- Clause 3: clause 1 linked with the `U_R`, `V_R` recurrences gives `(3.5)`
    (∀ (m q K_loc M_bdd c_lat C_1 C_bump C_lat r_0 : ℝ) (R : ℕ → ℕ)
      (U_R V_R J_R : ℕ → (ℤ × ℤ × ℤ) → ℝ) (cov_bump : ℕ → (ℝ × ℝ × ℝ) → ℝ)
      (C_lim : (ℝ × ℝ × ℝ) → ℝ),
      0 < m → 0 < q → q < 1 / 2 → Real.exp (m * q) < 2 → 0 < K_loc →
      0 < c_lat → 0 ≤ C_1 → 0 ≤ C_bump → 0 ≤ C_lat →
      (∀ k, 1 ≤ R k) → (∀ k z, 0 ≤ U_R k z) → (∀ k z, 0 ≤ V_R k z) →
      -- Uniform boundedness for `|z| ≥ R_k / 2` (`P467`)
      (∀ (k : ℕ) (z : ℤ × ℤ × ℤ),
        (1 / 2 : ℝ) * (R k : ℝ) ≤
          Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        U_R k z ≤ M_bdd ∧ V_R k z ≤ M_bdd) →
      -- Finite-scale recurrences on `|z| ≥ R_k` (`P471–476`)
      (∃ k_rec : ℕ, ∀ k ≥ k_rec, ∀ z : ℤ × ℤ × ℤ,
        (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        U_R k z ≤ (1 / 4 : ℝ) * sSup (U_R k '' {w : ℤ × ℤ × ℤ |
            Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
              ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R k : ℝ)}) + K_loc * J_R k z ∧
        V_R k z ≤ (1 / 4 : ℝ) * sSup (V_R k '' {w : ℤ × ℤ × ℤ |
            Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
              ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R k : ℝ)}) + K_loc * U_R k z) →
      -- (a) FKG / bump majorization
      (∀ k z, J_R k z ≤ C_1 * cov_bump k
        ((z.1 : ℝ) / (R k : ℝ), (z.2.1 : ℝ) / (R k : ℝ), (z.2.2 : ℝ) / (R k : ℝ))) →
      -- (b) bulk limit along convergent displacements (from Theorem 2.1, Section 2)
      (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (x : ℕ → ℝ × ℝ × ℝ) (x₀ : ℝ × ℝ × ℝ),
        Filter.Tendsto x Filter.atTop (nhds x₀) →
          Filter.Tendsto (fun n => cov_bump (φ n) (x n)) Filter.atTop (nhds (C_lim x₀))) →
      -- (c) reflection-semigroup decay of the rotated limiting bump covariance
      -- (from Theorem 2.1, Section 2)
      (∀ x : ℝ × ℝ × ℝ, 1 ≤ Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) →
        C_lim x ≤ C_bump *
          Real.exp (-m * (Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) - 2 * r_0))) →
      -- (d) lattice exponential tail `(2.2)`
      (∀ k z, (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        J_R k z ≤ C_lat * Real.exp (-c_lat *
          (Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) / (R k : ℝ)))) →
      -- Sharp `(3.5)`, uniform in `z` for every `k ≥ k_s`
      ∃ C_P : ℝ, 0 < C_P ∧
        ∀ s : ℝ, 1 ≤ s → ∃ k_s : ℕ, ∀ k ≥ k_s, ∀ z : ℤ × ℤ × ℤ,
          s * (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
          V_R k z ≤ (C_P + 1) * Real.exp (-m * s) ∧
          4 * K_loc * U_R k z ≤ (C_P + 1) * Real.exp (-m * s)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m c_lat C_1 C_bump C_lat r_0 hm hc_lat hC1 hCbump hClat R hR J_R cov_bump C_lim
      h_maj h_bulk h_decay h_lat s hs ε hε
    exact smooth_bump_tail hm hc_lat hC1 hCbump hClat R hR J_R cov_bump C_lim
      h_maj h_bulk h_decay h_lat s hs ε hε
  · intro R a s ρ z₀ _ ha _ hρ hρ4 hsep sqDist eucDist cubePts r_out E_ball Shell₁ OuterBall
      Shell₂
    have hsR_nn : 0 ≤ (s : ℝ) * (R : ℝ) := by positivity
    have hB_nn : 0 ≤ (1 + ρ) * (s : ℝ) * (R : ℝ) := by positivity
    -- The mesh condition gives `1 < √3 ≤ √3 a ≤ ρ s R`.
    have hgap : 1 < ρ * (s : ℝ) * (R : ℝ) := by
      have hsqrt : 1 < Real.sqrt 3 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
      have ha' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      nlinarith
    have hsR_pos : ρ * (s : ℝ) * (R : ℝ) < (s : ℝ) * (R : ℝ) := by nlinarith
    have hout : (1 + ρ) * (s : ℝ) * (R : ℝ) = (s : ℝ) * (R : ℝ) + ρ * (s : ℝ) * (R : ℝ) := by ring
    have hout2 : (1 + 2 * ρ) * (s : ℝ) * (R : ℝ) =
        (s : ℝ) * (R : ℝ) + 2 * (ρ * (s : ℝ) * (R : ℝ)) := by ring
    have htri : ∀ u v w, eucDist u w ≤ eucDist u v + eucDist v w := lattice_dist_triangle
    have hnbr : ∀ x y : ℤ × ℤ × ℤ, |x.1 - y.1| + |x.2.1 - y.2.1| + |x.2.2 - y.2.2| = 1 →
        eucDist y x = 1 := lattice_dist_neighbor
    have hcube : ∀ c x, x ∈ cubePts c a → eucDist x c ≤ Real.sqrt 3 * (a : ℝ) :=
      fun c x hx => dist_le_of_mem_cube c x a hx
    -- The bounding cubes lose no site of the two Euclidean balls.
    have hE : ∀ x, x ∈ E_ball ↔ eucDist x z₀ < (s : ℝ) * (R : ℝ) + 1 := by
      have hfloor : Nat.floor ((s : ℝ) * (R : ℝ) + 1) = s * R + 1 := by
        have hcast : (s : ℝ) * (R : ℝ) + 1 = ((s * R + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, Nat.floor_natCast]
      exact fun x => ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx =>
        Finset.mem_filter.mpr ⟨mem_cube_of_dist_lt z₀ x hsR_nn hfloor hx, hx⟩⟩
    have hO : ∀ x, x ∈ OuterBall ↔ eucDist x z₀ < (1 + ρ) * (s : ℝ) * (R : ℝ) + 1 :=
      fun x => ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx => Finset.mem_filter.mpr
        ⟨mem_cube_of_dist_lt z₀ x hB_nn (Nat.floor_add_one hB_nn) hx, hx⟩⟩
    have hS₁ : ∀ x, x ∈ Shell₁ ↔ x ∈ E_ball ∧ (s : ℝ) * (R : ℝ) ≤ eucDist x z₀ :=
      fun x => Finset.mem_filter
    have hS₂ : ∀ x, x ∈ Shell₂ ↔
        x ∈ OuterBall ∧ (1 + ρ) * (s : ℝ) * (R : ℝ) ≤ eucDist x z₀ := fun x => Finset.mem_filter
    refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx y hxy
      obtain ⟨hxE, hxS⟩ := Finset.mem_sdiff.mp hx
      have hlt : eucDist x z₀ < (s : ℝ) * (R : ℝ) :=
        not_le.mp fun hle => hxS ((hS₁ x).mpr ⟨hxE, hle⟩)
      exact (hE y).mpr (by linarith [htri y x z₀, hnbr x y hxy])
    · intro x hx y hxy
      obtain ⟨hxO, hxS⟩ := Finset.mem_sdiff.mp hx
      have hlt : eucDist x z₀ < (1 + ρ) * (s : ℝ) * (R : ℝ) :=
        not_le.mp fun hle => hxS ((hS₂ x).mpr ⟨hxO, hle⟩)
      exact (hO y).mpr (by linarith [htri y x z₀, hnbr x y hxy])
    · intro x hx
      have hlt : eucDist x z₀ < (s : ℝ) * (R : ℝ) := by linarith [hcube z₀ x hx]
      exact Finset.mem_sdiff.mpr
        ⟨(hE x).mpr (by linarith), fun hxS => not_le.mpr hlt ((hS₁ x).mp hxS).2⟩
    · intro x hx
      exact (hO x).mpr (by linarith [(hE x).mp hx])
    · rw [Finset.disjoint_left]
      intro x hxE hxS
      linarith [(hE x).mp hxE, ((hS₂ x).mp hxS).2]
    · intro x hx y hy
      have hsymm : eucDist y x = eucDist x y := by
        simp only [eucDist, sqDist]
        congr 1
        push_cast
        ring
      linarith [(hE x).mp hx, ((hS₂ y).mp hy).2, htri y x z₀]
    · obtain ⟨p₁, U_pat, w₁, hp₁, hU_disj, hU_union, hU⟩ :=
        grid_cube_partition z₀ (s * R + 1) a ha Shell₁
          (fun x hx => (Finset.mem_filter.mp ((hS₁ x).mp hx).1).1)
      obtain ⟨p₂, V_pat, w₂, hp₂, hV_disj, hV_union, hV⟩ :=
        grid_cube_partition z₀ (r_out + 1) a ha Shell₂
          (fun x hx => (Finset.mem_filter.mp ((hS₂ x).mp hx).1).1)
      have hw₂ : ∀ j, eucDist (w₂ j) z₀ < (1 + 2 * ρ) * (s : ℝ) * (R : ℝ) := fun j => by
        linarith [(hO (w₂ j)).mp ((hS₂ (w₂ j)).mp (hV j).1).1]
      exact ⟨p₁, p₂, U_pat, V_pat, w₁, w₂, hU_disj, hV_disj, hU_union, hV_union, hp₁, hp₂,
        fun i _ => ⟨(hU i).1, (hU i).2, ((hS₁ (w₁ i)).mp (hU i).1).2⟩,
        fun j _ => ⟨(hV j).1, (hV j).2, hw₂ j⟩,
        fun y j _ => by linarith [htri y (w₂ j) z₀, hw₂ j]⟩
  · intro m q K_loc M_bdd c_lat C_1 C_bump C_lat r_0 R U_R V_R J_R cov_bump C_lim hm hq0 hq hqexp
      hK hc_lat hC1 hCbump hClat hR hU0 hV0 hbdd hrec h_maj h_bulk h_decay h_lat
    have hCJ : 0 ≤ C_1 * C_bump * Real.exp (2 * m * r_0) + 1 := by positivity
    obtain ⟨k_rec, hk_rec⟩ := hrec
    -- Apply the recurrence theorem to the positive part of `J_R`.
    obtain ⟨C_P, hCP, -, -, -, hpin⟩ :=
      sec3_cube_enlargement_partition_and_limsup_uv_recurrence_proof.2 m q K_loc
        (max M_bdd 0) (max M_bdd 0) (C_1 * C_bump * Real.exp (2 * m * r_0) + 1) M_bdd R U_R V_R
        (fun k z => max (J_R k z) 0) hm hq0 hq hqexp hK (le_max_right _ _) (le_max_right _ _)
        hCJ hR hU0 hV0 (fun _ _ => le_max_right _ _)
        (fun k z hz _ => ⟨(hbdd k z hz).1.trans (le_max_left _ _),
          (hbdd k z hz).2.trans (le_max_left _ _)⟩)
        hbdd
        ⟨k_rec, fun k hk z hz => ⟨(hk_rec k hk z hz).1.trans
          (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hK.le) _),
          (hk_rec k hk z hz).2⟩⟩
        (fun s hs ε hε => by
          obtain ⟨k0, hk0⟩ := smooth_bump_tail hm hc_lat hC1 hCbump hClat R hR J_R cov_bump C_lim
            h_maj h_bulk h_decay h_lat s hs ε hε
          exact ⟨k0, fun k hk z hz => max_le (hk0 k hk z hz) (by positivity)⟩)
    exact ⟨C_P, hCP, hpin⟩

end IsingStableParticles.Proofs
