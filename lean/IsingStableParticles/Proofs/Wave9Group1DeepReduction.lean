-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Proofs.BulkExterior
public import IsingStableParticles.Proofs.Wave2FiniteIsingBridge
public import IsingStableParticles.Proofs.Wave3SpectralAndIsing

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators

/-!
# Section 2 Deep Reduction (Finite-Volume Tilt, Thermal Cutoff `441/M²`, Fifth-Moment Truncation)

This module proves three reductions for Section 2 (Theorem 2.1):

1. **`sec2_finite_volume_tilt_and_uniform_scale_to_proxy_and_var_proof`** (standalone):
 Passes the concrete finite-volume cumulant-generating-function and Schur bounds (`S734–746`,
 `finite_ising_tilt_log_laplace_kernel_and_schur_proof`) to the infinite-volume limit along
 finite boxes `Λ_n`, dominating the kernel side by the uniform scale comparison `c_scale * s_R ≤ S`
 (`P246–251`) BEFORE taking the mesh limit `k → ∞` (requiring NO limit of `s_R / S` and NO
 abstract scalar tilt premise `ψ(s)`). Two separate kernels are used: `G_crit` (all tilts
 `t ∈ [0, 1]`, no row-sum bound, `P244`) gives the log-Laplace bound, and `G_pair` (`t = 0` only,
 row sums at most `C_row`, `P237`) gives the variance bound.

2. **`sec2_thermal_cutoff_441_to_uniform_charFn_err_proof`** (standalone):
 Connects the finite-volume local-tilt characteristic-function bound (`S1292–1320`,
 `finite_ising_local_tilt_cutoff_bound_proof`) and the uniform thermal cutoff kernel bound
 `441 |u| P_f / M²` (`S1325–1350`, `sec2_thermal_uniform_cutoff_441_bound_proof`) at every
 positive cutoff `M ≥ 1` (passing finite volumes `Λ_n ↑ ℤ³`), handling `M = 0` separately via
 `‖charFn‖ ≤ 1`, to derive the uniform characteristic-function cutoff error `e M → 0`.

3. **`sec2_fifth_moment_truncation_and_exp_bound_to_short_dist_cumulant_proof`** (standalone):
 Proves the elementary fifth-moment truncation inequality for `j ∈ {1, 2, 3, 4}` and `T ≥ 1`:
 `|E[X^j] - E[Y^j]| ≤ j * T^(j - 1) * E|X - Y| + E[(|X| + |Y|)^5] / T`,
 derives uniform fifth absolute moments (and uniform `1..4`-th moment bounds) from uniform
 two-sided centered exponential bounds and bounded means (`|u|^5 ≤ 120 (e^u + e^{-u})`), and
 passes `n → ∞` at fixed `T` then `T → ∞` to deduce all four short-distance moment error limits
 and fourth-cumulant transfer from the short-distance `L¹` coupling alone.

4. **`sec2_bulk_scaling_limit_from_deep_finite_volume_reductions_proof`** (conditional Section 2
 Theorem 2.1 bridge):
 Combines Theorems 1–3 to construct `BulkScalingSystem reg seq PhysSpace` and invoke
 `bulk_scaling_limit_proof` directly on the supplied `(Test, Eucl, LimitLaw, lawCharFn, lawMom,
 charFn_R, jointMom_R, var_lim, logLaplace_lim, pair, ...)`, exporting all Theorem 2.1
 conclusions (including `1 / 2 < delta ∧ delta < 3 / 4`).
-/

/-! ### Part 1: Finite-Volume Tilt (`S734–746`) + Uniform Scale Comparison (`P246–251`) -/

private lemma spinVal_mono_w9 (a b : Bool) (h : a ≤ b) : spinVal a ≤ spinVal b := by
  cases a <;> cases b <;> simp [spinVal] at h ⊢
  exact absurd h (by decide)

/-- Bilinear expansion of the variance of the centered linear statistic
`∑ i, c i * (σ_i - E σ_i)` into pair covariances. -/
private lemma finiteIsing_centered_var_expand_w9 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (c : V → ℝ) :
    let S_c : SpinConfig V → ℝ := fun σ =>
      ∑ i : V, c i * (spinVal (σ i) - M.expect (fun τ => spinVal (τ i)))
    M.cov S_c S_c =
      ∑ i : V, ∑ j : V, c i * c j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) := by
  intro S_c
  let m : V → ℝ := fun i => M.expect (fun τ => spinVal (τ i))
  have hsumP : ∑ σ : SpinConfig V, M.prob σ = 1 := finiteIsing_sum_prob M
  have hmean : ∀ i : V, ∑ σ : SpinConfig V, M.prob σ * (spinVal (σ i) - m i) = 0 := by
    intro i
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumP, one_mul]
    exact sub_self (m i)
  have hpair : ∀ i j : V,
      ∑ σ : SpinConfig V, M.prob σ * ((spinVal (σ i) - m i) * (spinVal (σ j) - m j)) =
        M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) := by
    intro i j
    have hpt : ∀ σ : SpinConfig V,
        M.prob σ * ((spinVal (σ i) - m i) * (spinVal (σ j) - m j)) =
          M.prob σ * (spinVal (σ i) * spinVal (σ j)) - m j * (M.prob σ * spinVal (σ i)) -
            m i * (M.prob σ * (spinVal (σ j) - m j)) := fun σ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean j, mul_zero, sub_zero]
    change _ - m j * m i = _ - m i * m j
    rw [mul_comm (m j) (m i)]
    rfl
  have hES : M.expect S_c = 0 := by
    change ∑ σ : SpinConfig V, M.prob σ * ∑ i : V, c i * (spinVal (σ i) - m i) = 0
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hfac : ∀ σ : SpinConfig V, M.prob σ * (c i * (spinVal (σ i) - m i)) =
        c i * (M.prob σ * (spinVal (σ i) - m i)) := fun σ => by ring
    simp_rw [hfac, ← Finset.mul_sum, hmean i, mul_zero]
  have hESS : M.expect (fun σ => S_c σ * S_c σ) =
      ∑ i : V, ∑ j : V, c i * c j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) := by
    change ∑ σ : SpinConfig V, M.prob σ *
      ((∑ i : V, c i * (spinVal (σ i) - m i)) * (∑ j : V, c j * (spinVal (σ j) - m j))) = _
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hpair i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  unfold FiniteIsingModel.cov at hESS ⊢
  rw [hESS, hES, mul_zero, sub_zero]

/-- Variance bound from a symmetric kernel that dominates the pair covariances of `M` itself (no
tilt) and has row sums at most `C_row`: expand the variance, use `Cov ≥ 0` (FKG) and
`2 |c_i c_j| ≤ c_i ^ 2 + c_j ^ 2`, and sum by symmetry of the kernel. -/
private lemma finiteIsing_centered_var_le_row_w9 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (c : V → ℝ) (K : V → V → ℝ) (C_row : ℝ)
    (hK_symm : ∀ i j, K i j = K j i)
    (hK_dom : ∀ i j : V, M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ K i j)
    (hK_row : ∀ i : V, (∑ j : V, K i j) ≤ C_row) :
    let S_c : SpinConfig V → ℝ := fun σ =>
      ∑ i : V, c i * (spinVal (σ i) - M.expect (fun τ => spinVal (τ i)))
    M.cov S_c S_c ≤ C_row * ∑ i : V, (c i) ^ 2 := by
  intro S_c
  have hcov_nn : ∀ i j : V, 0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) :=
    fun i j => (finite_ising_fkg_and_odds_monotone_proof M).1 _ _
      (fun _ _ hle => spinVal_mono_w9 _ _ (hle i)) (fun _ _ hle => spinVal_mono_w9 _ _ (hle j))
  have hterm : ∀ i j : V,
      c i * c j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤
        (1 / 2 : ℝ) * ((c i) ^ 2 * K i j) + (1 / 2 : ℝ) * ((c j) ^ 2 * K j i) := by
    intro i j
    have hamgm : c i * c j ≤ ((c i) ^ 2 + (c j) ^ 2) / 2 := by
      linarith [sq_nonneg (c i - c j), sub_sq (c i) (c j)]
    calc c i * c j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j))
        ≤ ((c i) ^ 2 + (c j) ^ 2) / 2 *
            M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) :=
          mul_le_mul_of_nonneg_right hamgm (hcov_nn i j)
      _ ≤ ((c i) ^ 2 + (c j) ^ 2) / 2 * K i j :=
          mul_le_mul_of_nonneg_left (hK_dom i j) (by positivity)
      _ = (1 / 2 : ℝ) * ((c i) ^ 2 * K i j) + (1 / 2 : ℝ) * ((c j) ^ 2 * K j i) := by
          rw [hK_symm j i]; ring
  have hrow : ∑ i : V, ∑ j : V, (c i) ^ 2 * K i j ≤ C_row * ∑ i : V, (c i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum, mul_comm C_row]
    exact mul_le_mul_of_nonneg_left (hK_row i) (sq_nonneg (c i))
  have hswap : ∑ i : V, ∑ j : V, (c j) ^ 2 * K j i = ∑ i : V, ∑ j : V, (c i) ^ 2 * K i j :=
    Finset.sum_comm
  calc M.cov S_c S_c
      = ∑ i : V, ∑ j : V, c i * c j *
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) :=
        finiteIsing_centered_var_expand_w9 M c
    _ ≤ ∑ i : V, ∑ j : V,
          ((1 / 2 : ℝ) * ((c i) ^ 2 * K i j) + (1 / 2 : ℝ) * ((c j) ^ 2 * K j i)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ∑ i : V, ∑ j : V, (c i) ^ 2 * K i j := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum _ _ (1 / 2 : ℝ)]
        rw [hswap]
        ring
    _ ≤ C_row * ∑ i : V, (c i) ^ 2 := hrow

/-- Theorem 1 (standalone): Passes `finite_ising_tilt_log_laplace_kernel_and_schur_proof`
(`S734–746`) to the infinite-volume limit along finite volumes `Λ_n` and dominates by the uniform
scale comparison `c_scale * s_R ≤ S` (`P246–251`) BEFORE taking the mesh limit `k → ∞` (avoiding
any assumption that `s_R / S` converges). Two separate kernels are used: `G_crit` dominates the
covariances for every tilt `t ∈ [0, 1]`, has no row-sum bound, and gives the log-Laplace bound
(`P244`); `G_pair` dominates the covariances of `M n` itself (`t = 0` only), has row sums at most
`C_row`, and gives the variance bound (`P237`). -/
theorem sec2_finite_volume_tilt_and_uniform_scale_to_proxy_and_var_proof :
    (∀ (R : ℕ) (_hR : 3 ≤ R) (S s_R c_scale C_row C_row_scale : ℝ)
      (_hS : 0 < S) (_hsR : 0 < s_R) (_hc : 0 < c_scale)
      (_hscale : c_scale * s_R ≤ S)
      (_hCrow_nn : 0 ≤ C_row) (_hCrs_nn : 0 ≤ C_row_scale)
      (_hCrow_le : C_row * (R : ℝ) ^ 3 ≤ C_row_scale * s_R ^ 2)
      (f : ℝ × ℝ × ℝ → ℝ)
      (G_crit G_pair : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ)
      (_hGcrit_symm : ∀ i j, G_crit i j = G_crit j i)
      (_hGpair_symm : ∀ i j, G_pair i j = G_pair j i)
      (Λ : ℕ → Finset (ℤ × ℤ × ℤ))
      (M : ∀ n : ℕ, FiniteIsingModel ↥(Λ n))
      (_hGcrit_dom : ∀ n : ℕ,
        let c_n : ↥(Λ n) → ℝ := fun i =>
          f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / S
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : ↥(Λ n),
          (tiltedFiniteIsing (M n) c_n t).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤
            G_crit i.1 j.1)
      (_hGpair_dom : ∀ n : ℕ, ∀ i j : ↥(Λ n),
        (M n).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_pair i.1 j.1)
      (_hGpair_row : ∀ n : ℕ, ∀ i : ↥(Λ n), (∑ j : ↥(Λ n), G_pair i.1 j.1) ≤ C_row)
      (logLaplace_k critKer_k var_k meshL2_k : ℝ),
      Filter.Tendsto
        (fun n : ℕ =>
          let c_n : ↥(Λ n) → ℝ := fun i =>
            f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / S
          let S_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
            ∑ i : ↥(Λ n), c_n i * (spinVal (σ i) - (M n).expect (fun τ => spinVal (τ i)))
          Real.log ((M n).expect (fun σ => Real.exp (S_n σ))))
        Filter.atTop (nhds logLaplace_k) →
      Filter.Tendsto
        (fun n : ℕ =>
          (1 / s_R ^ 2) *
            ∑ i : ↥(Λ n), ∑ j : ↥(Λ n),
              |f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ))| *
              |f ((j.1.1 : ℝ) / (R : ℝ), (j.1.2.1 : ℝ) / (R : ℝ), (j.1.2.2 : ℝ) / (R : ℝ))| *
              G_crit i.1 j.1)
        Filter.atTop (nhds critKer_k) →
      Filter.Tendsto
        (fun n : ℕ =>
          let c_n : ↥(Λ n) → ℝ := fun i =>
            f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / S
          let S_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
            ∑ i : ↥(Λ n), c_n i * (spinVal (σ i) - (M n).expect (fun τ => spinVal (τ i)))
          (M n).cov S_n S_n)
        Filter.atTop (nhds var_k) →
      Filter.Tendsto
        (fun n : ℕ =>
          (1 / (R : ℝ) ^ 3) *
            ∑ i : ↥(Λ n),
              (f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ))) ^ 2)
        Filter.atTop (nhds meshL2_k) →
      logLaplace_k ≤ (1 / (2 * c_scale ^ 2)) * critKer_k ∧
      var_k ≤ (C_row_scale / c_scale ^ 2) * meshL2_k) ∧
    (∀ (c_scale C_crit C_row_scale proxyKernelInt l2Norm logLaplace_lim var_lim : ℝ)
      (logLaplace_R critKer_R var_R meshL2_R : ℕ → ℝ),
      0 < c_scale →
      (∀ k, logLaplace_R k ≤ (1 / (2 * c_scale ^ 2)) * critKer_R k) →
      (∀ k, var_R k ≤ (C_row_scale / c_scale ^ 2) * meshL2_R k) →
      Filter.Tendsto logLaplace_R Filter.atTop (nhds logLaplace_lim) →
      Filter.Tendsto critKer_R Filter.atTop (nhds (C_crit * proxyKernelInt)) →
      Filter.Tendsto var_R Filter.atTop (nhds var_lim) →
      Filter.Tendsto meshL2_R Filter.atTop (nhds (l2Norm ^ 2)) →
      logLaplace_lim ≤ (C_crit / (2 * c_scale ^ 2)) * proxyKernelInt ∧
      var_lim ≤ (C_row_scale / c_scale ^ 2) * l2Norm ^ 2) := by
  constructor
  · intro R hR S s_R c_scale C_row C_row_scale hS hsR hc hscale hCrow_nn hCrs_nn hCrow_le
      f G_crit G_pair hGcrit_symm hGpair_symm Λ M hGcrit_dom hGpair_dom hGpair_row
      logLaplace_k critKer_k var_k meshL2_k
      hlog_lim hker_lim hvar_lim hl2_lim
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcs_pos : 0 < c_scale * s_R := mul_pos hc hsR
    have hinv_S2 : 1 / S ^ 2 ≤ (1 / c_scale ^ 2) * (1 / s_R ^ 2) := by
      have hsq : (c_scale * s_R) ^ 2 ≤ S ^ 2 :=
        pow_le_pow_left₀ hcs_pos.le hscale 2
      have h1 : 1 / S ^ 2 ≤ 1 / (c_scale * s_R) ^ 2 :=
        one_div_le_one_div_of_le (pow_pos hcs_pos 2) hsq
      have h2 : 1 / (c_scale * s_R) ^ 2 = (1 / c_scale ^ 2) * (1 / s_R ^ 2) := by
        field_simp [hc.ne', hsR.ne']
      linarith
    have hCrow_ratio : C_row / S ^ 2 ≤ (C_row_scale / c_scale ^ 2) * (1 / (R : ℝ) ^ 3) := by
      have h1 : C_row / S ^ 2 ≤ C_row * ((1 / c_scale ^ 2) * (1 / s_R ^ 2)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hinv_S2 hCrow_nn
      have h2 : C_row * ((1 / c_scale ^ 2) * (1 / s_R ^ 2)) ≤
          (C_row_scale / c_scale ^ 2) * (1 / (R : ℝ) ^ 3) := by
        have hR3 : 0 < (R : ℝ) ^ 3 := pow_pos hR_pos 3
        have hs2 : 0 < s_R ^ 2 := pow_pos hsR 2
        have hc2 : 0 < c_scale ^ 2 := pow_pos hc 2
        rw [show C_row * ((1 / c_scale ^ 2) * (1 / s_R ^ 2)) =
            (C_row * (R : ℝ) ^ 3) / (c_scale ^ 2 * s_R ^ 2 * (R : ℝ) ^ 3) by
              field_simp [hc2.ne', hs2.ne', hR3.ne']]
        rw [show (C_row_scale / c_scale ^ 2) * (1 / (R : ℝ) ^ 3) =
            (C_row_scale * s_R ^ 2) / (c_scale ^ 2 * s_R ^ 2 * (R : ℝ) ^ 3) by
              field_simp [hc2.ne', hs2.ne', hR3.ne']]
        exact div_le_div_of_nonneg_right hCrow_le (by positivity)
      exact le_trans h1 h2
    -- On every finite volume `Λ n`: `S734–746` with `G_crit` for the log-Laplace bound, and the
    -- untilted covariance expansion with `G_pair` for the variance bound
    have hfin_bounds : ∀ n : ℕ,
        let c_n : ↥(Λ n) → ℝ := fun i =>
          f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / S
        let S_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
          ∑ i : ↥(Λ n), c_n i * (spinVal (σ i) - (M n).expect (fun τ => spinVal (τ i)))
        Real.log ((M n).expect (fun σ => Real.exp (S_n σ))) ≤
          (1 / (2 * c_scale ^ 2)) *
            ((1 / s_R ^ 2) *
              ∑ i : ↥(Λ n), ∑ j : ↥(Λ n),
                |f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ))| *
                |f ((j.1.1 : ℝ) / (R : ℝ), (j.1.2.1 : ℝ) / (R : ℝ), (j.1.2.2 : ℝ) / (R : ℝ))| *
                G_crit i.1 j.1) ∧
        (M n).cov S_n S_n ≤
          (C_row_scale / c_scale ^ 2) *
            ((1 / (R : ℝ) ^ 3) *
              ∑ i : ↥(Λ n),
                (f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ))) ^ 2) := by
      intro n
      let c_n : ↥(Λ n) → ℝ := fun i =>
        f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / S
      -- The finite sum of absolute row sums bounds every row of `G_crit` on `Λ n`. It depends on
      -- `n` and does not enter the kernel bound `h734.1`.
      have hcrit_row_n : ∀ i : ↥(Λ n), (∑ j : ↥(Λ n), G_crit i.1 j.1) ≤
          ∑ i' : ↥(Λ n), |∑ j : ↥(Λ n), G_crit i'.1 j.1| := fun i =>
        le_trans (le_abs_self _)
          (Finset.single_le_sum (f := fun i' : ↥(Λ n) => |∑ j : ↥(Λ n), G_crit i'.1 j.1|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      have h734 := finite_ising_tilt_log_laplace_kernel_and_schur_proof (M n) c_n
        (fun i j => G_crit i.1 j.1) (∑ i' : ↥(Λ n), |∑ j : ↥(Λ n), G_crit i'.1 j.1|)
        (fun i j => hGcrit_symm i.1 j.1) (hGcrit_dom n) hcrit_row_n
      have hvar_n := finiteIsing_centered_var_le_row_w9 (M n) c_n
        (fun i j => G_pair i.1 j.1) C_row
        (fun i j => hGpair_symm i.1 j.1) (hGpair_dom n) (hGpair_row n)
      -- Nonnegativity of `G_crit i.1 j.1` on `Λ n` from FKG at `t = 0`
      have hG_nn_n : ∀ i j : ↥(Λ n), 0 ≤ G_crit i.1 j.1 := by
        intro i j
        have hfkg := (finite_ising_fkg_and_odds_monotone_proof (tiltedFiniteIsing (M n) c_n 0)).1
        have h0 : 0 ≤ (tiltedFiniteIsing (M n) c_n 0).cov
            (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) :=
          hfkg _ _ (fun _ _ hle => spinVal_mono_w9 _ _ (hle i))
            (fun _ _ hle => spinVal_mono_w9 _ _ (hle j))
        exact le_trans h0 (hGcrit_dom n 0 (Set.left_mem_Icc.mpr zero_le_one) i j)
      have hker_nn :
          0 ≤ ∑ i : ↥(Λ n), ∑ j : ↥(Λ n),
            |f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ))| *
            |f ((j.1.1 : ℝ) / (R : ℝ), (j.1.2.1 : ℝ) / (R : ℝ), (j.1.2.2 : ℝ) / (R : ℝ))| *
            G_crit i.1 j.1 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hG_nn_n i j)
      have hker_pull :
          (1 / 2 : ℝ) * (∑ i : ↥(Λ n), ∑ j : ↥(Λ n), |c_n i| * |c_n j| * G_crit i.1 j.1) =
          (1 / 2 : ℝ) * (1 / S ^ 2) *
            ∑ i : ↥(Λ n), ∑ j : ↥(Λ n),
              |f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ))| *
              |f ((j.1.1 : ℝ) / (R : ℝ), (j.1.2.1 : ℝ) / (R : ℝ), (j.1.2.2 : ℝ) / (R : ℝ))| *
              G_crit i.1 j.1 := by
        rw [mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [c_n]
        rw [abs_div, abs_div, abs_of_pos hS]
        field_simp [hS.ne']
      have hl2_pull :
          C_row * (∑ i : ↥(Λ n), (c_n i) ^ 2) =
          (C_row / S ^ 2) *
            ∑ i : ↥(Λ n),
              (f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ))) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [c_n]
        rw [div_pow]
        ring
      have hl2_nn : 0 ≤ ∑ i : ↥(Λ n),
          (f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ))) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      constructor
      · calc Real.log ((M n).expect (fun σ => Real.exp _))
            ≤ (1 / 2 : ℝ) * ∑ i : ↥(Λ n), ∑ j : ↥(Λ n), |c_n i| * |c_n j| * G_crit i.1 j.1 := h734.1
          _ = (1 / 2 : ℝ) * (1 / S ^ 2) * _ := hker_pull
          _ ≤ (1 / 2 : ℝ) * ((1 / c_scale ^ 2) * (1 / s_R ^ 2)) * _ := by
              refine mul_le_mul_of_nonneg_right ?_ hker_nn
              exact mul_le_mul_of_nonneg_left hinv_S2 (by norm_num)
          _ = (1 / (2 * c_scale ^ 2)) * ((1 / s_R ^ 2) * _) := by ring
      · calc (M n).cov _ _
            ≤ C_row * ∑ i : ↥(Λ n), (c_n i) ^ 2 := hvar_n
          _ = (C_row / S ^ 2) * _ := hl2_pull
          _ ≤ ((C_row_scale / c_scale ^ 2) * (1 / (R : ℝ) ^ 3)) * _ :=
              mul_le_mul_of_nonneg_right hCrow_ratio hl2_nn
          _ = (C_row_scale / c_scale ^ 2) * ((1 / (R : ℝ) ^ 3) * _) := by ring
    constructor
    · exact le_of_tendsto_of_tendsto hlog_lim (hker_lim.const_mul (1 / (2 * c_scale ^ 2)))
        (Filter.Eventually.of_forall fun n => (hfin_bounds n).1)
    · exact le_of_tendsto_of_tendsto hvar_lim (hl2_lim.const_mul (C_row_scale / c_scale ^ 2))
        (Filter.Eventually.of_forall fun n => (hfin_bounds n).2)
  · intro c_scale C_crit C_row_scale proxyKernelInt l2Norm logLaplace_lim var_lim
      logLaplace_R critKer_R var_R meshL2_R hc hlog_le hvar_le hlog_lim hker_lim hvar_lim hl2_lim
    constructor
    · have hrhs : Filter.Tendsto (fun k => (1 / (2 * c_scale ^ 2)) * critKer_R k)
          Filter.atTop (nhds ((C_crit / (2 * c_scale ^ 2)) * proxyKernelInt)) := by
        have h1 := hker_lim.const_mul (1 / (2 * c_scale ^ 2))
        have h2 : (1 / (2 * c_scale ^ 2)) * (C_crit * proxyKernelInt) =
            (C_crit / (2 * c_scale ^ 2)) * proxyKernelInt := by ring
        rwa [h2] at h1
      exact le_of_tendsto_of_tendsto hlog_lim hrhs (Filter.Eventually.of_forall hlog_le)
    · have hrhs : Filter.Tendsto (fun k => (C_row_scale / c_scale ^ 2) * meshL2_R k)
          Filter.atTop (nhds ((C_row_scale / c_scale ^ 2) * l2Norm ^ 2)) :=
        hl2_lim.const_mul (C_row_scale / c_scale ^ 2)
      exact le_of_tendsto_of_tendsto hvar_lim hrhs (Filter.Eventually.of_forall hvar_le)

/-! ### Part 2: Thermal Cutoff `441 |u| P_f / M²` (`S1292–1350`, `M = 0` Handled Separately) -/

/-- Theorem 2 (standalone): Connects `finite_ising_local_tilt_cutoff_bound_proof` (`S1292–1320`)
and `sec2_thermal_uniform_cutoff_441_bound_proof` (`S1325–1350`) along finite-volume exhaustions
at every positive cutoff `M ≥ 1`, and handles `M = 0` separately via `‖charFn‖ ≤ 1`, deriving
the uniform characteristic-function cutoff error `‖charFn_R k - charFn_M k M‖ ≤ e M → 0`. -/
theorem sec2_thermal_cutoff_441_to_uniform_charFn_err_proof
    (u P_f : ℝ) (hPf : 0 ≤ P_f)
    (f : ℝ × ℝ × ℝ → ℝ)
    (hf_sch : ∀ x : ℝ × ℝ × ℝ,
      (1 + (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * |f x| *
        ((1 + |x.1|) ^ 2 * (1 + |x.2.1|) ^ 2 * (1 + |x.2.2|) ^ 2) ≤ P_f)
    (charFn_R : ℕ → ℂ) (charFn_M : ℕ → ℕ → ℂ)
    (hchar_M0 : ∀ k : ℕ, ‖charFn_R k‖ ≤ 1 ∧ ‖charFn_M k 0‖ ≤ 1)
    (hfin_cutoff : ∀ k M : ℕ, 1 ≤ M →
      ∃ (R : ℕ) (_ : 3 ≤ R) (ξ χ S : ℝ),
        0 < χ ∧ S ^ 2 = (R : ℝ) ^ 3 * χ ∧ 0 ≤ ξ ∧ ξ / (R : ℝ) ≤ 7 / 6 ∧
        ∃ (Λ : ℕ → Finset (ℤ × ℤ × ℤ)) (L : ℕ → ℕ)
          (M_low : ∀ n : ℕ, FiniteIsingModel ↥(Λ n))
          (G : ℕ → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ)
          (c_M : ℕ → (ℤ × ℤ × ℤ) → ℝ),
          (∀ n, ∀ i ∈ Λ n, i.1 ∈ Finset.Icc (-(L n : ℤ)) (L n : ℤ) ∧
                           i.2.1 ∈ Finset.Icc (-(L n : ℤ)) (L n : ℤ) ∧
                           i.2.2 ∈ Finset.Icc (-(L n : ℤ)) (L n : ℤ)) ∧
          (∀ n, ∀ i ∈ Λ n, ∀ j ∈ Λ n, 0 ≤ G n i j) ∧
          (∀ n, ∀ i ∈ Λ n, (∑ j ∈ Λ n, G n i j) ≤ χ) ∧
          (∀ n, ∀ i ∈ Λ n, (∑ j ∈ Λ n,
            (((j.1 - i.1 : ℤ) : ℝ) ^ 2 + ((j.2.1 - i.2.1 : ℤ) : ℝ) ^ 2 +
              ((j.2.2 - i.2.2 : ℤ) : ℝ) ^ 2) * G n i j) ≤ 6 * χ * ξ ^ 2) ∧
          (∀ n, ∀ j ∈ Λ n, 0 ≤ c_M n j) ∧
          (∀ n, ∀ j ∈ Λ n, c_M n j ≤
            (((j.1 : ℝ) ^ 2 + (j.2.1 : ℝ) ^ 2 + (j.2.2 : ℝ) ^ 2) / ((M : ℝ) * (R : ℝ)) ^ 2)) ∧
          (∀ n,
            let δh_n : ↥(Λ n) → ℝ := fun j => |u| * c_M n j.1 / |S|
            ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : ↥(Λ n),
              (tiltedFiniteIsing (M_low n) δh_n t).cov
                (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G n i.1 j.1) ∧
          Filter.Tendsto
            (fun n : ℕ =>
              let X_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
                ∑ i : ↥(Λ n),
                  (f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / |S|) *
                    spinVal (σ i)
              ∑ σ : SpinConfig ↥(Λ n), ((M_low n).prob σ : ℂ) * Complex.exp (Complex.I * (X_n σ : ℂ)))
            Filter.atTop (nhds (charFn_M k M)) ∧
          Filter.Tendsto
            (fun n : ℕ =>
              let δh_n : ↥(Λ n) → ℝ := fun j => |u| * c_M n j.1 / |S|
              let M1_n := tiltedFiniteIsing (M_low n) δh_n 1
              let X_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
                ∑ i : ↥(Λ n),
                  (f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / |S|) *
                    spinVal (σ i)
              ∑ τ : SpinConfig ↥(Λ n), (M1_n.prob τ : ℂ) * Complex.exp (Complex.I * (X_n τ : ℂ)))
            Filter.atTop (nhds (charFn_R k))) :
    let e : ℕ → ℝ := fun M => if M = 0 then 2 else 441 * |u| * P_f / (M : ℝ) ^ 2
    Filter.Tendsto e Filter.atTop (nhds 0) ∧
    ∀ k M : ℕ, ‖charFn_R k - charFn_M k M‖ ≤ e M := by
  intro e
  constructor
  · -- `e M = 441 * |u| * P_f / M^2 → 0` as `M → ∞`
    have hpow : Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ 2) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have hdiv : Filter.Tendsto (fun M : ℕ => (441 * |u| * P_f) / (M : ℝ) ^ 2)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hpow
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hne : M ≠ 0 := by omega
    simp [e, hne]
  · intro k M
    by_cases hM0 : M = 0
    · subst hM0
      simp only [e, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hchar_M0 k
      calc ‖charFn_R k - charFn_M k 0‖
          ≤ ‖charFn_R k‖ + ‖charFn_M k 0‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
      simp only [e, hM0, ↓reduceIte]
      obtain ⟨R, hR, ξ, χ, S, hχ, hS2, hξ, hξR, Λ, L, M_low, G, c_M,
        hΛ, hG_nn, hG_mass, hG_mom, hcM_nn, hcM_bd, hG_dom, hlim_low, hlim_full⟩ :=
        hfin_cutoff k M hM1
      have hS_ne : |S| ≠ 0 := by
        intro h0
        have hsq : S ^ 2 = 0 := by rw [← sq_abs, h0]; norm_num
        have hpos : (0 : ℝ) < (R : ℝ) ^ 3 * χ := by
          have : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        linarith
      have hS_pos : 0 < |S| := lt_of_le_of_ne (abs_nonneg S) hS_ne.symm
      -- Bound every finite volume `n` by `441 * |u| * P_f / M^2`
      have hfin_le : ∀ n : ℕ,
          let δh_n : ↥(Λ n) → ℝ := fun j => |u| * c_M n j.1 / |S|
          let M1_n := tiltedFiniteIsing (M_low n) δh_n 1
          let X_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
            ∑ i : ↥(Λ n),
              (f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / |S|) *
                spinVal (σ i)
          ‖(∑ τ : SpinConfig ↥(Λ n), (M1_n.prob τ : ℂ) * Complex.exp (Complex.I * (X_n τ : ℂ))) -
            (∑ σ : SpinConfig ↥(Λ n), ((M_low n).prob σ : ℂ) * Complex.exp (Complex.I * (X_n σ : ℂ)))‖ ≤
            441 * |u| * P_f / (M : ℝ) ^ 2 := by
        intro n
        let δh_n : ↥(Λ n) → ℝ := fun j => |u| * c_M n j.1 / |S|
        let f_n : ↥(Λ n) → ℝ := fun i =>
          f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / |S|
        have hδh_nn : ∀ j : ↥(Λ n), 0 ≤ δh_n j := fun j =>
          div_nonneg (mul_nonneg (abs_nonneg u) (hcM_nn n j.1 j.2)) hS_pos.le
        have h1292 := (finite_ising_local_tilt_cutoff_bound_proof (M_low n) δh_n hδh_nn
          (fun i j => G n i.1 j.1) (hG_dom n) f_n).2.2.2.1
        have h441 := sec2_thermal_uniform_cutoff_441_bound_proof.2 R (L n) hR (Λ n) (hΛ n)
          ξ χ S u (M : ℝ) P_f hχ hS2 hξ hξR hM_pos hPf (G n) (c_M n) f
          (hG_nn n) (hG_mass n) (hG_mom n) (hcM_nn n) (hcM_bd n) hf_sch
        have hsum_eq :
            (∑ i : ↥(Λ n), |f_n i| * (∑ j : ↥(Λ n), δh_n j * G n i.1 j.1)) =
            ∑ i ∈ Λ n, (|f ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))| / |S|) *
              (∑ j ∈ Λ n, (|u| * c_M n j / |S|) * G n i j) := by
          rw [← Finset.sum_coe_sort (Λ n)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_coe_sort (Λ n)]
          dsimp only [f_n, δh_n]
          rw [abs_div, abs_of_pos hS_pos]
        exact le_trans h1292 (hsum_eq ▸ h441)
      have hnorm_lim : Filter.Tendsto
          (fun n : ℕ =>
            let δh_n : ↥(Λ n) → ℝ := fun j => |u| * c_M n j.1 / |S|
            let M1_n := tiltedFiniteIsing (M_low n) δh_n 1
            let X_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
              ∑ i : ↥(Λ n),
                (f ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / |S|) *
                  spinVal (σ i)
            ‖(∑ τ : SpinConfig ↥(Λ n), (M1_n.prob τ : ℂ) * Complex.exp (Complex.I * (X_n τ : ℂ))) -
              (∑ σ : SpinConfig ↥(Λ n), ((M_low n).prob σ : ℂ) * Complex.exp (Complex.I * (X_n σ : ℂ)))‖)
          Filter.atTop (nhds ‖charFn_R k - charFn_M k M‖) :=
        (hlim_full.sub hlim_low).norm
      exact le_of_tendsto' hnorm_lim hfin_le

/-! ### Part 3: Fifth-Moment Truncation & Uniform Two-Sided Exponential Bounds (`j = 1..4`) -/

private lemma abs_pow_sub_pow_le_trunc_w9 (x y T : ℝ) (hT : 1 ≤ T) (j : ℕ)
    (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    |x ^ j - y ^ j| ≤ (j : ℝ) * T ^ (j - 1) * |x - y| + (|x| + |y|) ^ 5 / T := by
  set z : ℝ := |x| + |y|
  have hz_nn : 0 ≤ z := add_nonneg (abs_nonneg x) (abs_nonneg y)
  have hT_pos : 0 < T := by linarith
  have hx_le : |x| ≤ z := le_add_of_nonneg_right (abs_nonneg y)
  have hy_le : |y| ≤ z := le_add_of_nonneg_left (abs_nonneg x)
  have hterm1_nn : 0 ≤ (j : ℝ) * T ^ (j - 1) * |x - y| := by positivity
  have hterm2_nn : 0 ≤ z ^ 5 / T := by positivity
  by_cases hzT : z ≤ T
  · have hxT : |x| ≤ T := le_trans hx_le hzT
    have hyT : |y| ≤ T := le_trans hy_le hzT
    have hcase : |x ^ j - y ^ j| ≤ (j : ℝ) * T ^ (j - 1) * |x - y| := by
      interval_cases j
      · simp
      · have hfac : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
        rw [hfac, abs_mul]
        have hsum : |x + y| ≤ 2 * T := by
          calc |x + y| ≤ |x| + |y| := abs_add_le x y
            _ ≤ T + T := add_le_add hxT hyT
            _ = 2 * T := by ring
        have h := mul_le_mul_of_nonneg_left hsum (abs_nonneg (x - y))
        norm_num
        linarith
      · have hfac : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
        rw [hfac, abs_mul]
        have hsum : |x ^ 2 + x * y + y ^ 2| ≤ 3 * T ^ 2 := by
          have h1 : |x ^ 2| ≤ T ^ 2 := by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hxT 2
          have h2 : |x * y| ≤ T ^ 2 := by
            rw [abs_mul, sq]; exact mul_le_mul hxT hyT (abs_nonneg y) hT_pos.le
          have h3 : |y ^ 2| ≤ T ^ 2 := by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg y) hyT 2
          calc |x ^ 2 + x * y + y ^ 2|
              ≤ |x ^ 2 + x * y| + |y ^ 2| := abs_add_le _ _
            _ ≤ |x ^ 2| + |x * y| + |y ^ 2| := by linarith [abs_add_le (x ^ 2) (x * y)]
            _ ≤ 3 * T ^ 2 := by linarith
        have h := mul_le_mul_of_nonneg_left hsum (abs_nonneg (x - y))
        norm_num
        linarith
      · have hfac : x ^ 4 - y ^ 4 = (x - y) * (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) := by ring
        rw [hfac, abs_mul]
        have hsum : |x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3| ≤ 4 * T ^ 3 := by
          have h1 : |x ^ 3| ≤ T ^ 3 := by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hxT 3
          have h2 : |x ^ 2 * y| ≤ T ^ 3 := by
            rw [abs_mul, abs_pow, show T ^ 3 = T ^ 2 * T by ring]
            exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hxT 2) hyT (abs_nonneg y) (by positivity)
          have h3 : |x * y ^ 2| ≤ T ^ 3 := by
            rw [abs_mul, abs_pow, show T ^ 3 = T * T ^ 2 by ring]
            exact mul_le_mul hxT (pow_le_pow_left₀ (abs_nonneg y) hyT 2) (by positivity) hT_pos.le
          have h4 : |y ^ 3| ≤ T ^ 3 := by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg y) hyT 3
          calc |x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3|
              ≤ |x ^ 3 + x ^ 2 * y + x * y ^ 2| + |y ^ 3| := abs_add_le _ _
            _ ≤ |x ^ 3 + x ^ 2 * y| + |x * y ^ 2| + |y ^ 3| := by
                linarith [abs_add_le (x ^ 3 + x ^ 2 * y) (x * y ^ 2)]
            _ ≤ |x ^ 3| + |x ^ 2 * y| + |x * y ^ 2| + |y ^ 3| := by
                linarith [abs_add_le (x ^ 3) (x ^ 2 * y)]
            _ ≤ 4 * T ^ 3 := by linarith
        have h := mul_le_mul_of_nonneg_left hsum (abs_nonneg (x - y))
        norm_num
        linarith
    linarith
  · -- Case `T < z`: `|x^j - y^j| ≤ z^j ≤ z^4 ≤ z^5 / T`
    push Not at hzT
    have hz1 : 1 ≤ z := le_trans hT hzT.le
    have hdiff_le_zj : |x ^ j - y ^ j| ≤ z ^ j := by
      have ha : |x| ^ j + |y| ^ j ≤ (|x| + |y|) ^ j := by
        interval_cases j
        · simp
        · have : 0 ≤ 2 * |x| * |y| := by positivity
          nlinarith
        · have : 0 ≤ 3 * |x| ^ 2 * |y| + 3 * |x| * |y| ^ 2 := by positivity
          nlinarith
        · have : 0 ≤ 4 * |x| ^ 3 * |y| + 6 * |x| ^ 2 * |y| ^ 2 + 4 * |x| * |y| ^ 3 := by positivity
          nlinarith
      calc |x ^ j - y ^ j|
          ≤ |x ^ j| + |y ^ j| := abs_sub _ _
        _ = |x| ^ j + |y| ^ j := by rw [abs_pow, abs_pow]
        _ ≤ z ^ j := ha
    have hzj_le_z4 : z ^ j ≤ z ^ 4 := pow_le_pow_right₀ hz1 hj4
    have hz4_le : z ^ 4 ≤ z ^ 5 / T := by
      rw [le_div_iff₀ hT_pos, show z ^ 5 = z ^ 4 * z by ring]
      exact mul_le_mul_of_nonneg_left hzT.le (by positivity)
    linarith

private lemma abs_pow5_le_120_exp_w9 (u : ℝ) :
    |u| ^ 5 ≤ 120 * (Real.exp u + Real.exp (-u)) := by
  have h1 : |u| ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp |u| :=
    Real.pow_div_factorial_le_exp |u| (abs_nonneg u) 5
  have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfac] at h1
  have hexp : Real.exp |u| ≤ Real.exp u + Real.exp (-u) := by
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
    · rw [abs_of_neg hu]; linarith [Real.exp_pos u]
  linarith

private lemma add_pow5_le_32_w9 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 5 ≤ 32 * (a ^ 5 + b ^ 5) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ 5 ≤ (b + b) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      _ = 32 * b ^ 5 := by ring
      _ ≤ 32 * (a ^ 5 + b ^ 5) := by nlinarith [pow_nonneg ha 5]
  · calc (a + b) ^ 5 ≤ (a + a) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      _ = 32 * a ^ 5 := by ring
      _ ≤ 32 * (a ^ 5 + b ^ 5) := by nlinarith [pow_nonneg hb 5]

private lemma abs_pow_le_one_add_pow5_w9 (u : ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    |u| ^ j ≤ 1 + |u| ^ 5 := by
  by_cases h1 : |u| ≤ 1
  · have hle : |u| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg u) h1
    linarith [pow_nonneg (abs_nonneg u) 5]
  · push Not at h1
    have hle : |u| ^ j ≤ |u| ^ 5 := pow_le_pow_right₀ h1.le (by omega)
    linarith

private lemma fourth_cumulant_transfer_w9
    (a1 a2 a3 a4 b1 b2 b3 b4 crit M_bd : ℝ)
    (a1s a2s a3s a4s b1s b2s b3s b4s : ℕ → ℝ)
    (hMbd : ∀ n, |a1s n| ≤ M_bd ∧ |a2s n| ≤ M_bd ∧ |a3s n| ≤ M_bd ∧ |a4s n| ≤ M_bd)
    (hd1 : Filter.Tendsto (fun n => b1s n - a1s n) Filter.atTop (nhds 0))
    (hd2 : Filter.Tendsto (fun n => b2s n - a2s n) Filter.atTop (nhds 0))
    (hd3 : Filter.Tendsto (fun n => b3s n - a3s n) Filter.atTop (nhds 0))
    (hd4 : Filter.Tendsto (fun n => b4s n - a4s n) Filter.atTop (nhds 0))
    (hκa : Filter.Tendsto
      (fun n => a4s n - 4 * a3s n * a1s n - 3 * (a2s n) ^ 2 +
        12 * a2s n * (a1s n) ^ 2 - 6 * (a1s n) ^ 4)
      Filter.atTop (nhds crit)) :
    Filter.Tendsto
      (fun n => b4s n - 4 * b3s n * b1s n - 3 * (b2s n) ^ 2 +
        12 * b2s n * (b1s n) ^ 2 - 6 * (b1s n) ^ 4)
      Filter.atTop (nhds crit) := by
  let _ := (a1, a2, a3, a4, b1, b2, b3, b4)
  -- Express `κ₄(b) - κ₄(a)` as a polynomial in `a_k` (bounded by `M_bd`) and `d_k = b_k - a_k → 0`
  let d1 : ℕ → ℝ := fun n => b1s n - a1s n
  let d2 : ℕ → ℝ := fun n => b2s n - a2s n
  let d3 : ℕ → ℝ := fun n => b3s n - a3s n
  let d4 : ℕ → ℝ := fun n => b4s n - a4s n
  have hmul_zero : ∀ (u v : ℕ → ℝ) (C : ℝ), (∀ n, |u n| ≤ C) →
      Filter.Tendsto v Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => u n * v n) Filter.atTop (nhds 0) := by
    intro u v C hu hv
    have hC0 : 0 ≤ C := le_trans (abs_nonneg (u 0)) (hu 0)
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hv.abs.const_mul C)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hu n) (abs_nonneg (v n))
  have hdiff_zero : Filter.Tendsto
      (fun n =>
        (b4s n - 4 * b3s n * b1s n - 3 * (b2s n) ^ 2 +
          12 * b2s n * (b1s n) ^ 2 - 6 * (b1s n) ^ 4) -
        (a4s n - 4 * a3s n * a1s n - 3 * (a2s n) ^ 2 +
          12 * a2s n * (a1s n) ^ 2 - 6 * (a1s n) ^ 4))
      Filter.atTop (nhds 0) := by
    have halg : ∀ n,
        (b4s n - 4 * b3s n * b1s n - 3 * (b2s n) ^ 2 +
          12 * b2s n * (b1s n) ^ 2 - 6 * (b1s n) ^ 4) -
        (a4s n - 4 * a3s n * a1s n - 3 * (a2s n) ^ 2 +
          12 * a2s n * (a1s n) ^ 2 - 6 * (a1s n) ^ 4) =
        d4 n +
        ((-4 * a3s n) * d1 n + (-4 * a1s n) * d3 n + (-4) * (d3 n * d1 n)) +
        ((-6 * a2s n) * d2 n + (-3) * (d2 n * d2 n)) +
        ((12 * (a1s n) ^ 2) * d2 n + (24 * a2s n * a1s n) * d1 n +
          (12 * a2s n) * (d1 n * d1 n) + (24 * a1s n) * (d2 n * d1 n) +
          12 * (d2 n * (d1 n * d1 n))) +
        ((-24 * (a1s n) ^ 3) * d1 n + (-36 * (a1s n) ^ 2) * (d1 n * d1 n) +
          (-24 * a1s n) * (d1 n * (d1 n * d1 n)) +
          (-6) * (d1 n * (d1 n * (d1 n * d1 n)))) := by
      intro n; dsimp only [d1, d2, d3, d4]; ring
    simp_rw [halg]
    have hM0 : 0 ≤ M_bd := le_trans (abs_nonneg _) (hMbd 0).1
    have hd1_sq : Filter.Tendsto (fun n => d1 n * d1 n) Filter.atTop (nhds 0) := by
      simpa using hd1.mul hd1
    have hd1_cu : Filter.Tendsto (fun n => d1 n * (d1 n * d1 n)) Filter.atTop (nhds 0) := by
      simpa using hd1.mul hd1_sq
    have hd1_qu : Filter.Tendsto (fun n => d1 n * (d1 n * (d1 n * d1 n))) Filter.atTop (nhds 0) := by
      simpa using hd1.mul hd1_cu
    have hd2_sq : Filter.Tendsto (fun n => d2 n * d2 n) Filter.atTop (nhds 0) := by
      simpa using hd2.mul hd2
    have hd31 : Filter.Tendsto (fun n => d3 n * d1 n) Filter.atTop (nhds 0) := by
      simpa using hd3.mul hd1
    have hd21 : Filter.Tendsto (fun n => d2 n * d1 n) Filter.atTop (nhds 0) := by
      simpa using hd2.mul hd1
    have hd211 : Filter.Tendsto (fun n => d2 n * (d1 n * d1 n)) Filter.atTop (nhds 0) := by
      simpa using hd2.mul hd1_sq
    have t1 : Filter.Tendsto (fun n => (-4 * a3s n) * d1 n) Filter.atTop (nhds 0) :=
      hmul_zero _ _ (4 * M_bd) (fun n => by rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]; linarith [(hMbd n).2.2.1]) hd1
    have t2 : Filter.Tendsto (fun n => (-4 * a1s n) * d3 n) Filter.atTop (nhds 0) :=
      hmul_zero _ _ (4 * M_bd) (fun n => by rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]; linarith [(hMbd n).1]) hd3
    have t3 : Filter.Tendsto (fun n => (-4) * (d3 n * d1 n)) Filter.atTop (nhds 0) := by
      simpa using hd31.const_mul (-4)
    have t4 : Filter.Tendsto (fun n => (-6 * a2s n) * d2 n) Filter.atTop (nhds 0) :=
      hmul_zero _ _ (6 * M_bd) (fun n => by rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]; linarith [(hMbd n).2.1]) hd2
    have t5 : Filter.Tendsto (fun n => (-3) * (d2 n * d2 n)) Filter.atTop (nhds 0) := by
      simpa using hd2_sq.const_mul (-3)
    have t6 : Filter.Tendsto (fun n => (12 * (a1s n) ^ 2) * d2 n) Filter.atTop (nhds 0) :=
      hmul_zero _ _ (12 * M_bd ^ 2) (fun n => by
        rw [abs_mul, abs_of_pos (by norm_num), abs_pow]
        have := pow_le_pow_left₀ (abs_nonneg (a1s n)) (hMbd n).1 2; linarith) hd2
    have t7 : Filter.Tendsto (fun n => (24 * a2s n * a1s n) * d1 n) Filter.atTop (nhds 0) :=
      hmul_zero _ _ (24 * M_bd ^ 2) (fun n => by
        rw [mul_assoc, abs_mul, abs_of_pos (by norm_num), abs_mul, sq]
        have := mul_le_mul (hMbd n).2.1 (hMbd n).1 (abs_nonneg _) hM0; linarith) hd1
    have t8 : Filter.Tendsto (fun n => (12 * a2s n) * (d1 n * d1 n)) Filter.atTop (nhds 0) :=
      hmul_zero _ _ (12 * M_bd) (fun n => by rw [abs_mul, abs_of_pos (by norm_num)]; linarith [(hMbd n).2.1]) hd1_sq
    have t9 : Filter.Tendsto (fun n => (24 * a1s n) * (d2 n * d1 n)) Filter.atTop (nhds 0) :=
      hmul_zero _ _ (24 * M_bd) (fun n => by rw [abs_mul, abs_of_pos (by norm_num)]; linarith [(hMbd n).1]) hd21
    have t10 : Filter.Tendsto (fun n => 12 * (d2 n * (d1 n * d1 n))) Filter.atTop (nhds 0) := by
      simpa using hd211.const_mul 12
    have t11 : Filter.Tendsto (fun n => (-24 * (a1s n) ^ 3) * d1 n) Filter.atTop (nhds 0) :=
      hmul_zero _ _ (24 * M_bd ^ 3) (fun n => by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_pow]
        have := pow_le_pow_left₀ (abs_nonneg (a1s n)) (hMbd n).1 3; linarith) hd1
    have t12 : Filter.Tendsto (fun n => (-36 * (a1s n) ^ 2) * (d1 n * d1 n)) Filter.atTop (nhds 0) :=
      hmul_zero _ _ (36 * M_bd ^ 2) (fun n => by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_pow]
        have := pow_le_pow_left₀ (abs_nonneg (a1s n)) (hMbd n).1 2; linarith) hd1_sq
    have t13 : Filter.Tendsto (fun n => (-24 * a1s n) * (d1 n * (d1 n * d1 n))) Filter.atTop (nhds 0) :=
      hmul_zero _ _ (24 * M_bd) (fun n => by rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]; linarith [(hMbd n).1]) hd1_cu
    have t14 : Filter.Tendsto (fun n => (-6) * (d1 n * (d1 n * (d1 n * d1 n)))) Filter.atTop (nhds 0) := by
      simpa using hd1_qu.const_mul (-6)
    have hsum := (((hd4.add ((t1.add t2).add t3)).add (t4.add t5)).add
      ((((t6.add t7).add t8).add t9).add t10)).add (((t11.add t12).add t13).add t14)
    simpa only [add_zero] using hsum
  have hadd := hκa.add hdiff_zero
  simpa only [add_zero, add_sub_cancel] using hadd

/-- Theorem 3 (standalone): Fifth-moment truncation inequality (`j ∈ {1, 2, 3, 4}`, `T ≥ 1`),
uniform fifth absolute moment from uniform two-sided centered exponential bounds and bounded means,
and short-distance `L¹`-coupling → all four moment differences → `0` + 4th-cumulant transfer. -/
theorem sec2_fifth_moment_truncation_and_exp_bound_to_short_dist_cumulant_proof :
    (∀ (x y T : ℝ), 1 ≤ T → ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      |x ^ j - y ^ j| ≤ (j : ℝ) * T ^ (j - 1) * |x - y| + (|x| + |y|) ^ 5 / T) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      (X Y : Ω → ℝ) (T : ℝ), 1 ≤ T → ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      MeasureTheory.Integrable (fun ω => (X ω) ^ j) μ →
      MeasureTheory.Integrable (fun ω => (Y ω) ^ j) μ →
      MeasureTheory.Integrable (fun ω => |X ω - Y ω|) μ →
      MeasureTheory.Integrable (fun ω => (|X ω| + |Y ω|) ^ 5) μ →
      |(∫ ω, (X ω) ^ j ∂μ) - (∫ ω, (Y ω) ^ j ∂μ)| ≤
        (j : ℝ) * T ^ (j - 1) * (∫ ω, |X ω - Y ω| ∂μ) +
        (∫ ω, (|X ω| + |Y ω|) ^ 5 ∂μ) / T) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ]
      (W : Ω → ℝ) (μ_W C_exp M_mean : ℝ),
      |μ_W| ≤ M_mean → 0 ≤ C_exp → 0 ≤ M_mean →
      MeasureTheory.Integrable (fun ω => |W ω| ^ 5) μ →
      MeasureTheory.Integrable (fun ω => Real.exp (W ω - μ_W)) μ →
      MeasureTheory.Integrable (fun ω => Real.exp (-(W ω - μ_W))) μ →
      (∫ ω, Real.exp (W ω - μ_W) ∂μ) ≤ C_exp →
      (∫ ω, Real.exp (-(W ω - μ_W)) ∂μ) ≤ C_exp →
      (∫ ω, |W ω| ^ 5 ∂μ) ≤ 7680 * C_exp + 32 * M_mean ^ 5 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        MeasureTheory.Integrable (fun ω => (W ω) ^ j) μ →
        |∫ ω, (W ω) ^ j ∂μ| ≤ 1 + 7680 * C_exp + 32 * M_mean ^ 5) ∧
    (∀ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (μ : ∀ n, MeasureTheory.Measure (Ω n))
      (_ : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n))
      (X Y : ∀ n, Ω n → ℝ) (μX μY : ℕ → ℝ) (C_exp M_mean crit : ℝ),
      0 ≤ C_exp → 0 ≤ M_mean →
      (∀ n, |μX n| ≤ M_mean ∧ |μY n| ≤ M_mean) →
      (∀ n, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        MeasureTheory.Integrable (fun ω => (X n ω) ^ j) (μ n) ∧
        MeasureTheory.Integrable (fun ω => (Y n ω) ^ j) (μ n)) →
      (∀ n,
        MeasureTheory.Integrable (fun ω => |X n ω - Y n ω|) (μ n) ∧
        MeasureTheory.Integrable (fun ω => |X n ω| ^ 5) (μ n) ∧
        MeasureTheory.Integrable (fun ω => |Y n ω| ^ 5) (μ n) ∧
        MeasureTheory.Integrable (fun ω => (|X n ω| + |Y n ω|) ^ 5) (μ n) ∧
        MeasureTheory.Integrable (fun ω => Real.exp (X n ω - μX n)) (μ n) ∧
        MeasureTheory.Integrable (fun ω => Real.exp (-(X n ω - μX n))) (μ n) ∧
        MeasureTheory.Integrable (fun ω => Real.exp (Y n ω - μY n)) (μ n) ∧
        MeasureTheory.Integrable (fun ω => Real.exp (-(Y n ω - μY n))) (μ n)) →
      (∀ n,
        (∫ ω, Real.exp (X n ω - μX n) ∂(μ n)) ≤ C_exp ∧
        (∫ ω, Real.exp (-(X n ω - μX n)) ∂(μ n)) ≤ C_exp ∧
        (∫ ω, Real.exp (Y n ω - μY n) ∂(μ n)) ≤ C_exp ∧
        (∫ ω, Real.exp (-(Y n ω - μY n)) ∂(μ n)) ≤ C_exp) →
      Filter.Tendsto (fun n => ∫ ω, |X n ω - Y n ω| ∂(μ n)) Filter.atTop (nhds 0) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        Filter.Tendsto
          (fun n => (∫ ω, (X n ω) ^ j ∂(μ n)) - (∫ ω, (Y n ω) ^ j ∂(μ n)))
          Filter.atTop (nhds 0) ∧
        ∀ n, |∫ ω, (Y n ω) ^ j ∂(μ n)| ≤ 1 + 7680 * C_exp + 32 * M_mean ^ 5) ∧
      (Filter.Tendsto
        (fun n =>
          (∫ ω, (Y n ω) ^ 4 ∂(μ n)) -
          4 * (∫ ω, (Y n ω) ^ 3 ∂(μ n)) * (∫ ω, (Y n ω) ^ 1 ∂(μ n)) -
          3 * (∫ ω, (Y n ω) ^ 2 ∂(μ n)) ^ 2 +
          12 * (∫ ω, (Y n ω) ^ 2 ∂(μ n)) * (∫ ω, (Y n ω) ^ 1 ∂(μ n)) ^ 2 -
          6 * (∫ ω, (Y n ω) ^ 1 ∂(μ n)) ^ 4)
        Filter.atTop (nhds crit) →
       Filter.Tendsto
        (fun n =>
          (∫ ω, (X n ω) ^ 4 ∂(μ n)) -
          4 * (∫ ω, (X n ω) ^ 3 ∂(μ n)) * (∫ ω, (X n ω) ^ 1 ∂(μ n)) -
          3 * (∫ ω, (X n ω) ^ 2 ∂(μ n)) ^ 2 +
          12 * (∫ ω, (X n ω) ^ 2 ∂(μ n)) * (∫ ω, (X n ω) ^ 1 ∂(μ n)) ^ 2 -
          6 * (∫ ω, (X n ω) ^ 1 ∂(μ n)) ^ 4)
        Filter.atTop (nhds crit))) := by
  -- Clause 2 helper
  have hcl2 : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      (X Y : Ω → ℝ) (T : ℝ), 1 ≤ T → ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      MeasureTheory.Integrable (fun ω => (X ω) ^ j) μ →
      MeasureTheory.Integrable (fun ω => (Y ω) ^ j) μ →
      MeasureTheory.Integrable (fun ω => |X ω - Y ω|) μ →
      MeasureTheory.Integrable (fun ω => (|X ω| + |Y ω|) ^ 5) μ →
      |(∫ ω, (X ω) ^ j ∂μ) - (∫ ω, (Y ω) ^ j ∂μ)| ≤
        (j : ℝ) * T ^ (j - 1) * (∫ ω, |X ω - Y ω| ∂μ) +
        (∫ ω, (|X ω| + |Y ω|) ^ 5 ∂μ) / T := by
    intro Ω _ μ X Y T hT j hj1 hj4 hXi hYi hdi hZi
    rw [← integral_sub hXi hYi]
    calc |∫ ω, ((X ω) ^ j - (Y ω) ^ j) ∂μ|
        ≤ ∫ ω, |(X ω) ^ j - (Y ω) ^ j| ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω => (X ω) ^ j - (Y ω) ^ j)
      _ ≤ ∫ ω, ((j : ℝ) * T ^ (j - 1) * |X ω - Y ω| + (|X ω| + |Y ω|) ^ 5 / T) ∂μ := by
          refine integral_mono ((hXi.sub hYi).norm)
            ((hdi.const_mul _).add (hZi.div_const T)) fun ω =>
              abs_pow_sub_pow_le_trunc_w9 (X ω) (Y ω) T hT j hj1 hj4
      _ = (j : ℝ) * T ^ (j - 1) * (∫ ω, |X ω - Y ω| ∂μ) +
          (∫ ω, (|X ω| + |Y ω|) ^ 5 ∂μ) / T := by
          rw [integral_add (hdi.const_mul _) (hZi.div_const T), integral_const_mul, integral_div]
  -- Clause 3 helper
  have hcl3 : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure μ]
      (W : Ω → ℝ) (μ_W C_exp M_mean : ℝ),
      |μ_W| ≤ M_mean → 0 ≤ C_exp → 0 ≤ M_mean →
      MeasureTheory.Integrable (fun ω => |W ω| ^ 5) μ →
      MeasureTheory.Integrable (fun ω => Real.exp (W ω - μ_W)) μ →
      MeasureTheory.Integrable (fun ω => Real.exp (-(W ω - μ_W))) μ →
      (∫ ω, Real.exp (W ω - μ_W) ∂μ) ≤ C_exp →
      (∫ ω, Real.exp (-(W ω - μ_W)) ∂μ) ≤ C_exp →
      (∫ ω, |W ω| ^ 5 ∂μ) ≤ 7680 * C_exp + 32 * M_mean ^ 5 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        MeasureTheory.Integrable (fun ω => (W ω) ^ j) μ →
        |∫ ω, (W ω) ^ j ∂μ| ≤ 1 + 7680 * C_exp + 32 * M_mean ^ 5 := by
    intro Ω _ μ hprob W μ_W C_exp M_mean hμM hCexp hM0 hW5 hexpP hexpM hEP hEM
    have hpt : ∀ ω : Ω,
        |W ω| ^ 5 ≤ 3840 * (Real.exp (W ω - μ_W) + Real.exp (-(W ω - μ_W))) + 32 * M_mean ^ 5 := by
      intro ω
      have htri : |W ω| ≤ |W ω - μ_W| + M_mean := by
        have h1 := abs_add_le (W ω - μ_W) μ_W
        simp only [sub_add_cancel] at h1
        linarith
      have h5 : |W ω| ^ 5 ≤ 32 * (|W ω - μ_W| ^ 5 + M_mean ^ 5) :=
        le_trans (pow_le_pow_left₀ (abs_nonneg _) htri 5)
          (add_pow5_le_32_w9 (abs_nonneg _) hM0)
      have hexp := abs_pow5_le_120_exp_w9 (W ω - μ_W)
      linarith
    have h5_bd : (∫ ω, |W ω| ^ 5 ∂μ) ≤ 7680 * C_exp + 32 * M_mean ^ 5 := by
      have h3840 : MeasureTheory.Integrable
          (fun ω => 3840 * (Real.exp (W ω - μ_W) + Real.exp (-(W ω - μ_W)))) μ :=
        (hexpP.add hexpM).const_mul 3840
      have hint_rhs : MeasureTheory.Integrable
          (fun ω => 3840 * (Real.exp (W ω - μ_W) + Real.exp (-(W ω - μ_W))) + 32 * M_mean ^ 5) μ :=
        h3840.add (integrable_const _)
      calc ∫ ω, |W ω| ^ 5 ∂μ
          ≤ ∫ ω, (3840 * (Real.exp (W ω - μ_W) + Real.exp (-(W ω - μ_W))) + 32 * M_mean ^ 5) ∂μ :=
            integral_mono hW5 hint_rhs hpt
        _ = 3840 * ((∫ ω, Real.exp (W ω - μ_W) ∂μ) + (∫ ω, Real.exp (-(W ω - μ_W)) ∂μ)) +
            32 * M_mean ^ 5 := by
            rw [integral_add h3840 (integrable_const _),
              integral_const_mul, integral_add hexpP hexpM, integral_const]
            simp [MeasureTheory.probReal_univ]
        _ ≤ 7680 * C_exp + 32 * M_mean ^ 5 := by linarith
    refine ⟨h5_bd, ?_⟩
    intro j hj1 hj4 hWj
    calc |∫ ω, (W ω) ^ j ∂μ|
        ≤ ∫ ω, |(W ω) ^ j| ∂μ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω => (W ω) ^ j)
      _ = ∫ ω, |W ω| ^ j ∂μ := by simp_rw [abs_pow]
      _ ≤ ∫ ω, (1 + |W ω| ^ 5) ∂μ :=
          integral_mono (by simpa only [Real.norm_eq_abs, abs_pow] using hWj.norm)
            ((integrable_const 1).add hW5) (fun ω => abs_pow_le_one_add_pow5_w9 (W ω) j hj1 hj4)
      _ = 1 + ∫ ω, |W ω| ^ 5 ∂μ := by
          rw [integral_add (integrable_const 1) hW5, integral_const]
          simp [MeasureTheory.probReal_univ]
      _ ≤ 1 + 7680 * C_exp + 32 * M_mean ^ 5 := by linarith
  refine ⟨abs_pow_sub_pow_le_trunc_w9, hcl2, hcl3, ?_⟩
  -- Clause 4: `T`-fixed then `T → ∞` limit extraction + 4th-cumulant transfer
  intro Ω hΩ μ hprob X Y μX μY C_exp M_mean crit hCexp hM0 hμbd hint_j hint_all hexp_bd hL1
  let K_marg : ℝ := 7680 * C_exp + 32 * M_mean ^ 5
  let K5 : ℝ := 64 * K_marg
  have hKmarg_nn : 0 ≤ K_marg := by positivity
  have hK5_nn : 0 ≤ K5 := by positivity
  have hZ5_bd : ∀ n, (∫ ω, (|X n ω| + |Y n ω|) ^ 5 ∂(μ n)) ≤ K5 := by
    intro n
    obtain ⟨hL1i, hX5i, hY5i, hZ5i, hXPi, hXMi, hYPi, hYMi⟩ := hint_all n
    obtain ⟨hXP, hXM, hYP, hYM⟩ := hexp_bd n
    have hX5 := (hcl3 (μ n) (X n) (μX n) C_exp M_mean (hμbd n).1 hCexp hM0 hX5i hXPi hXMi hXP hXM).1
    have hY5 := (hcl3 (μ n) (Y n) (μY n) C_exp M_mean (hμbd n).2 hCexp hM0 hY5i hYPi hYMi hYP hYM).1
    calc ∫ ω, (|X n ω| + |Y n ω|) ^ 5 ∂(μ n)
        ≤ ∫ ω, (32 * (|X n ω| ^ 5 + |Y n ω| ^ 5)) ∂(μ n) :=
          integral_mono hZ5i ((hX5i.add hY5i).const_mul 32)
            fun ω => add_pow5_le_32_w9 (abs_nonneg _) (abs_nonneg _)
      _ = 32 * ((∫ ω, |X n ω| ^ 5 ∂(μ n)) + (∫ ω, |Y n ω| ^ 5 ∂(μ n))) := by
          rw [integral_const_mul, integral_add hX5i hY5i]
      _ ≤ K5 := by dsimp only [K5, K_marg] at *; linarith
  have hmom_claims : ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      Filter.Tendsto
        (fun n => (∫ ω, (X n ω) ^ j ∂(μ n)) - (∫ ω, (Y n ω) ^ j ∂(μ n)))
        Filter.atTop (nhds 0) ∧
      ∀ n, |∫ ω, (Y n ω) ^ j ∂(μ n)| ≤ 1 + 7680 * C_exp + 32 * M_mean ^ 5 := by
    intro j hj1 hj4
    constructor
    · rw [Metric.tendsto_atTop]
      intro ε hε
      let T : ℝ := max 1 (2 * K5 / ε + 1)
      have hT1 : 1 ≤ T := le_max_left _ _
      have hT_pos : 0 < T := by linarith
      have hK5_div : K5 / T < ε / 2 := by
        have hT_gt : 2 * K5 / ε < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        rw [div_lt_iff₀ hT_pos]
        have h2 := (div_lt_iff₀ hε).mp hT_gt
        linarith
      have hC_pos : 0 < (j : ℝ) * T ^ (j - 1) := by
        have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hL1 (ε / (2 * ((j : ℝ) * T ^ (j - 1)))) (by positivity)
      refine ⟨N0, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero]
      obtain ⟨hXi, hYi⟩ := hint_j n j hj1 hj4
      obtain ⟨hL1i, _, _, hZ5i, _, _, _, _⟩ := hint_all n
      have htr := hcl2 (μ n) (X n) (Y n) T hT1 j hj1 hj4 hXi hYi hL1i hZ5i
      have hL1_nn : 0 ≤ ∫ ω, |X n ω - Y n ω| ∂(μ n) :=
        integral_nonneg fun _ => abs_nonneg _
      have hL1_lt : (∫ ω, |X n ω - Y n ω| ∂(μ n)) < ε / (2 * ((j : ℝ) * T ^ (j - 1))) := by
        have h := hN0 n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hL1_nn] at h
        exact h
      have h1 : (j : ℝ) * T ^ (j - 1) * (∫ ω, |X n ω - Y n ω| ∂(μ n)) < ε / 2 := by
        have h := mul_lt_mul_of_pos_left hL1_lt hC_pos
        have hsimp : (j : ℝ) * T ^ (j - 1) * (ε / (2 * ((j : ℝ) * T ^ (j - 1)))) = ε / 2 := by
          field_simp [hC_pos.ne']
        linarith
      have h2 : (∫ ω, (|X n ω| + |Y n ω|) ^ 5 ∂(μ n)) / T ≤ K5 / T :=
        div_le_div_of_nonneg_right (hZ5_bd n) hT_pos.le
      linarith
    · intro n
      obtain ⟨_, hYi⟩ := hint_j n j hj1 hj4
      obtain ⟨_, _, hY5i, _, _, _, hYPi, hYMi⟩ := hint_all n
      obtain ⟨_, _, hYP, hYM⟩ := hexp_bd n
      exact (hcl3 (μ n) (Y n) (μY n) C_exp M_mean (hμbd n).2 hCexp hM0 hY5i hYPi hYMi hYP hYM).2
        j hj1 hj4 hYi
  refine ⟨hmom_claims, ?_⟩
  intro hκY
  exact fourth_cumulant_transfer_w9 0 0 0 0 0 0 0 0 crit (1 + 7680 * C_exp + 32 * M_mean ^ 5)
    (fun n => ∫ ω, (Y n ω) ^ 1 ∂(μ n))
    (fun n => ∫ ω, (Y n ω) ^ 2 ∂(μ n))
    (fun n => ∫ ω, (Y n ω) ^ 3 ∂(μ n))
    (fun n => ∫ ω, (Y n ω) ^ 4 ∂(μ n))
    (fun n => ∫ ω, (X n ω) ^ 1 ∂(μ n))
    (fun n => ∫ ω, (X n ω) ^ 2 ∂(μ n))
    (fun n => ∫ ω, (X n ω) ^ 3 ∂(μ n))
    (fun n => ∫ ω, (X n ω) ^ 4 ∂(μ n))
    (fun n => ⟨(hmom_claims 1 le_rfl (by decide)).2 n, (hmom_claims 2 (by decide) (by decide)).2 n,
               (hmom_claims 3 (by decide) (by decide)).2 n, (hmom_claims 4 (by decide) le_rfl).2 n⟩)
    (hmom_claims 1 le_rfl (by decide)).1
    (hmom_claims 2 (by decide) (by decide)).1
    (hmom_claims 3 (by decide) (by decide)).1
    (hmom_claims 4 (by decide) le_rfl).1
    hκY

/-! ### Part 4: Direct Section 2 Deep Reduction → Theorem 2.1 (`BulkScalingSystem`) -/

/-- Theorem 4 (Section 2 Deep Reduction → Theorem 2.1 directly on the supplied inputs):
Replaces the abstract scalar tilt premise `hlogLaplace_tilt`, abstract `hcutoff_coupling`, and
assumed four short-distance moment error limits of Section 2 by:
1. Concrete finite-volume tilt (`S734–746`) + uniform scale comparison `c_scale * s_R ≤ S`
 (`P246–251`, NO limit of `s_R / S` needed),
2. Concrete finite-volume thermal cutoff `441 |u| P_f / M²` (`S1292–1350`, `M = 0` handled
 separately via `‖charFn‖ ≤ 1`), and
3. Concrete short-distance `L¹` coupling + uniform two-sided centered exponential bounds + bounded
 means (`|E X^j - E Y^j| ≤ j T^(j-1) E|X - Y| + E[Z^5]/T`),
constructs `BulkScalingSystem reg seq PhysSpace`, and invokes `bulk_scaling_limit_proof` directly
on the supplied data (including `1 / 2 < delta ∧ delta < 3 / 4`). -/
theorem sec2_bulk_scaling_limit_from_deep_finite_volume_reductions_proof
    {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    (delta : ℝ) (hdelta : 1 / 2 < delta ∧ delta < 3 / 4)
    (Test Eucl : Type) (act : Eucl → Test → Test) (translate : (ℝ × ℝ × ℝ) → Eucl)
    (l2Norm proxyKernelInt : Test → ℝ)
    (LimitLaw : Type)
    (lawCharFn : LimitLaw → Test → ℂ)
    (lawMom : LimitLaw → (j : ℕ) → (Fin j → Test) → ℝ)
    (charFn_R : ℕ → Test → ℂ)
    (charFn_M : ℕ → ℕ → Test → ℂ)
    (charFn_lim_M : ℕ → Test → ℂ)
    -- (1) Concrete finite-volume thermal cutoff `441 |u_eff| P_f / M²` (`S1292–1350`, `M = 0` separate)
    (hcutoff_441 : ∀ f : Test,
      ∃ (u_eff P_f : ℝ) (f_fn : ℝ × ℝ × ℝ → ℝ),
        0 ≤ P_f ∧
        (∀ x : ℝ × ℝ × ℝ,
          (1 + (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * |f_fn x| *
            ((1 + |x.1|) ^ 2 * (1 + |x.2.1|) ^ 2 * (1 + |x.2.2|) ^ 2) ≤ P_f) ∧
        (∀ k : ℕ, ‖charFn_R k f‖ ≤ 1 ∧ ‖charFn_M k 0 f‖ ≤ 1) ∧
        (∀ k M : ℕ, 1 ≤ M →
          ∃ (R : ℕ) (_ : 3 ≤ R) (ξ χ S : ℝ),
            0 < χ ∧ S ^ 2 = (R : ℝ) ^ 3 * χ ∧ 0 ≤ ξ ∧ ξ / (R : ℝ) ≤ 7 / 6 ∧
            ∃ (Λ : ℕ → Finset (ℤ × ℤ × ℤ)) (L : ℕ → ℕ)
              (M_low : ∀ n : ℕ, FiniteIsingModel ↥(Λ n))
              (G : ℕ → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ)
              (c_M : ℕ → (ℤ × ℤ × ℤ) → ℝ),
              (∀ n, ∀ i ∈ Λ n, i.1 ∈ Finset.Icc (-(L n : ℤ)) (L n : ℤ) ∧
                               i.2.1 ∈ Finset.Icc (-(L n : ℤ)) (L n : ℤ) ∧
                               i.2.2 ∈ Finset.Icc (-(L n : ℤ)) (L n : ℤ)) ∧
              (∀ n, ∀ i ∈ Λ n, ∀ j ∈ Λ n, 0 ≤ G n i j) ∧
              (∀ n, ∀ i ∈ Λ n, (∑ j ∈ Λ n, G n i j) ≤ χ) ∧
              (∀ n, ∀ i ∈ Λ n, (∑ j ∈ Λ n,
                (((j.1 - i.1 : ℤ) : ℝ) ^ 2 + ((j.2.1 - i.2.1 : ℤ) : ℝ) ^ 2 +
                  ((j.2.2 - i.2.2 : ℤ) : ℝ) ^ 2) * G n i j) ≤ 6 * χ * ξ ^ 2) ∧
              (∀ n, ∀ j ∈ Λ n, 0 ≤ c_M n j) ∧
              (∀ n, ∀ j ∈ Λ n, c_M n j ≤
                (((j.1 : ℝ) ^ 2 + (j.2.1 : ℝ) ^ 2 + (j.2.2 : ℝ) ^ 2) / ((M : ℝ) * (R : ℝ)) ^ 2)) ∧
              (∀ n,
                let δh_n : ↥(Λ n) → ℝ := fun j => |u_eff| * c_M n j.1 / |S|
                ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : ↥(Λ n),
                  (tiltedFiniteIsing (M_low n) δh_n t).cov
                    (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G n i.1 j.1) ∧
              Filter.Tendsto
                (fun n : ℕ =>
                  let X_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
                    ∑ i : ↥(Λ n),
                      (f_fn ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / |S|) *
                        spinVal (σ i)
                  ∑ σ : SpinConfig ↥(Λ n), ((M_low n).prob σ : ℂ) * Complex.exp (Complex.I * (X_n σ : ℂ)))
                Filter.atTop (nhds (charFn_M k M f)) ∧
              Filter.Tendsto
                (fun n : ℕ =>
                  let δh_n : ↥(Λ n) → ℝ := fun j => |u_eff| * c_M n j.1 / |S|
                  let M1_n := tiltedFiniteIsing (M_low n) δh_n 1
                  let X_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
                    ∑ i : ↥(Λ n),
                      (f_fn ((i.1.1 : ℝ) / (R : ℝ), (i.1.2.1 : ℝ) / (R : ℝ), (i.1.2.2 : ℝ) / (R : ℝ)) / |S|) *
                        spinVal (σ i)
                  ∑ τ : SpinConfig ↥(Λ n), (M1_n.prob τ : ℂ) * Complex.exp (Complex.I * (X_n τ : ℂ)))
                Filter.atTop (nhds (charFn_R k f))))
    (cutoff_R_tendsto : ∀ (M : ℕ) (f : Test),
      Filter.Tendsto (fun k => charFn_M k M f) Filter.atTop (nhds (charFn_lim_M M f)))
    (charFn_eucl_err : ∀ (g : Eucl) (f : Test),
      Filter.Tendsto (fun k => charFn_R k (act g f) - charFn_R k f) Filter.atTop (nhds 0))
    -- `LIBRARY`: Nuclear Schwartz Bochner–Minlos continuity
    (continuity_bridge :
      (∀ f : Test, ∃ z : ℂ, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds z)) →
      ∃ X : LimitLaw, ∀ f : Test,
        Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f)))
    (jointMom_R : ℕ → (j : ℕ) → (Fin j → Test) → ℝ)
    (jointMom_eucl_err : ∀ (g : Eucl) (j : ℕ) (fs : Fin j → Test),
      Filter.Tendsto (fun k => jointMom_R k j (fun i => act g (fs i)) - jointMom_R k j fs)
        Filter.atTop (nhds 0))
    -- (2) Concrete finite-volume tilt (`S734–746`) + uniform scale comparison `c_scale * s_R ≤ S` (`P246–251`)
    (var_R : ℕ → Test → ℝ) (var_lim : Test → ℝ)
    (logLaplace_R : ℕ → Test → ℝ) (logLaplace_lim : Test → ℝ)
    (critKer_R meshL2_R : ℕ → Test → ℝ)
    (c_scale C_crit C_row_scale : ℝ)
    (hc_scale : 0 < c_scale) (hC_crit : 0 ≤ C_crit) (hC_row_scale : 0 ≤ C_row_scale)
    (hfin_tilt_exhaust : ∀ (k : ℕ) (f : Test),
      ∃ (s_R C_row : ℝ) (f_fn : ℝ × ℝ × ℝ → ℝ)
        (G_crit G_pair : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ)
        (Λ : ℕ → Finset (ℤ × ℤ × ℤ))
        (M : ∀ n : ℕ, FiniteIsingModel ↥(Λ n)),
        0 < s_R ∧ c_scale * s_R ≤ seq.S k ∧ 0 ≤ C_row ∧
        C_row * (seq.R k : ℝ) ^ 3 ≤ C_row_scale * s_R ^ 2 ∧
        (∀ i j, G_crit i j = G_crit j i) ∧
        (∀ i j, G_pair i j = G_pair j i) ∧
        (∀ n : ℕ,
          let c_n : ↥(Λ n) → ℝ := fun i =>
            f_fn ((i.1.1 : ℝ) / (seq.R k : ℝ), (i.1.2.1 : ℝ) / (seq.R k : ℝ), (i.1.2.2 : ℝ) / (seq.R k : ℝ)) /
              seq.S k
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : ↥(Λ n),
            (tiltedFiniteIsing (M n) c_n t).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤
              G_crit i.1 j.1) ∧
        (∀ n : ℕ, ∀ i j : ↥(Λ n),
          (M n).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_pair i.1 j.1) ∧
        (∀ n : ℕ, ∀ i : ↥(Λ n), (∑ j : ↥(Λ n), G_pair i.1 j.1) ≤ C_row) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            let c_n : ↥(Λ n) → ℝ := fun i =>
              f_fn ((i.1.1 : ℝ) / (seq.R k : ℝ), (i.1.2.1 : ℝ) / (seq.R k : ℝ), (i.1.2.2 : ℝ) / (seq.R k : ℝ)) /
                seq.S k
            let S_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
              ∑ i : ↥(Λ n), c_n i * (spinVal (σ i) - (M n).expect (fun τ => spinVal (τ i)))
            Real.log ((M n).expect (fun σ => Real.exp (S_n σ))))
          Filter.atTop (nhds (logLaplace_R k f)) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            (1 / s_R ^ 2) *
              ∑ i : ↥(Λ n), ∑ j : ↥(Λ n),
                |f_fn ((i.1.1 : ℝ) / (seq.R k : ℝ), (i.1.2.1 : ℝ) / (seq.R k : ℝ), (i.1.2.2 : ℝ) / (seq.R k : ℝ))| *
                |f_fn ((j.1.1 : ℝ) / (seq.R k : ℝ), (j.1.2.1 : ℝ) / (seq.R k : ℝ), (j.1.2.2 : ℝ) / (seq.R k : ℝ))| *
                G_crit i.1 j.1)
          Filter.atTop (nhds (critKer_R k f)) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            let c_n : ↥(Λ n) → ℝ := fun i =>
              f_fn ((i.1.1 : ℝ) / (seq.R k : ℝ), (i.1.2.1 : ℝ) / (seq.R k : ℝ), (i.1.2.2 : ℝ) / (seq.R k : ℝ)) /
                seq.S k
            let S_n : SpinConfig ↥(Λ n) → ℝ := fun σ =>
              ∑ i : ↥(Λ n), c_n i * (spinVal (σ i) - (M n).expect (fun τ => spinVal (τ i)))
            (M n).cov S_n S_n)
          Filter.atTop (nhds (var_R k f)) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            (1 / (seq.R k : ℝ) ^ 3) *
              ∑ i : ↥(Λ n),
                (f_fn ((i.1.1 : ℝ) / (seq.R k : ℝ), (i.1.2.1 : ℝ) / (seq.R k : ℝ), (i.1.2.2 : ℝ) / (seq.R k : ℝ))) ^ 2)
          Filter.atTop (nhds (meshL2_R k f)))
    (critKer_tendsto : ∀ f : Test,
      Filter.Tendsto (fun k => critKer_R k f) Filter.atTop (nhds (C_crit * proxyKernelInt f)))
    (meshL2_tendsto : ∀ f : Test,
      Filter.Tendsto (fun k => meshL2_R k f) Filter.atTop (nhds ((l2Norm f) ^ 2)))
    (var_R_tendsto : ∀ f : Test,
      Filter.Tendsto (fun k => var_R k f) Filter.atTop (nhds (var_lim f)))
    (logLaplace_R_tendsto : ∀ f : Test,
      Filter.Tendsto (fun k => logLaplace_R k f) Filter.atTop (nhds (logLaplace_lim f)))
    -- `LIBRARY`: Uniform integrability from law convergence + proxy `(2.1)` to joint moments
    (uniform_integrability_moments : ∀ X : LimitLaw,
      (∀ f : Test, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f))) →
      (∀ f : Test, logLaplace_lim f ≤ (C_crit / (2 * c_scale ^ 2)) * proxyKernelInt f) →
      ∀ (j : ℕ) (fs : Fin j → Test),
        Filter.Tendsto (fun k => jointMom_R k j fs) Filter.atTop (nhds (lawMom X j fs)))
    -- (3) Short-distance `L¹` coupling + uniform two-sided centered exponential bounds → 4th-cumulant
    (shortDistTest : ℕ → Test) (shortDistScale : ℕ → ℝ)
    (critFourthCumulant : ℝ) (hcrit_ne : critFourthCumulant ≠ 0)
    (hshortDist_coupling : ∀ X : LimitLaw,
      (∀ f : Test, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f))) →
      ∃ (b_sc : ℕ → ℝ) (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
        (μ : ∀ n, MeasureTheory.Measure (Ω n))
        (_ : ∀ n, MeasureTheory.IsProbabilityMeasure (μ n))
        (X_sc Y_sc : ∀ n, Ω n → ℝ) (μX μY : ℕ → ℝ) (C_exp M_mean : ℝ),
        0 ≤ C_exp ∧ 0 ≤ M_mean ∧
        (∀ n, shortDistScale n = (b_sc n) ^ 4) ∧
        (∀ n, |μX n| ≤ M_mean ∧ |μY n| ≤ M_mean) ∧
        (∀ n, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
          (b_sc n) ^ j * lawMom X j (fun _ => shortDistTest n) = ∫ ω, (X_sc n ω) ^ j ∂(μ n)) ∧
        (∀ n, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
          MeasureTheory.Integrable (fun ω => (X_sc n ω) ^ j) (μ n) ∧
          MeasureTheory.Integrable (fun ω => (Y_sc n ω) ^ j) (μ n)) ∧
        (∀ n,
          MeasureTheory.Integrable (fun ω => |X_sc n ω - Y_sc n ω|) (μ n) ∧
          MeasureTheory.Integrable (fun ω => |X_sc n ω| ^ 5) (μ n) ∧
          MeasureTheory.Integrable (fun ω => |Y_sc n ω| ^ 5) (μ n) ∧
          MeasureTheory.Integrable (fun ω => (|X_sc n ω| + |Y_sc n ω|) ^ 5) (μ n) ∧
          MeasureTheory.Integrable (fun ω => Real.exp (X_sc n ω - μX n)) (μ n) ∧
          MeasureTheory.Integrable (fun ω => Real.exp (-(X_sc n ω - μX n))) (μ n) ∧
          MeasureTheory.Integrable (fun ω => Real.exp (Y_sc n ω - μY n)) (μ n) ∧
          MeasureTheory.Integrable (fun ω => Real.exp (-(Y_sc n ω - μY n))) (μ n)) ∧
        (∀ n,
          (∫ ω, Real.exp (X_sc n ω - μX n) ∂(μ n)) ≤ C_exp ∧
          (∫ ω, Real.exp (-(X_sc n ω - μX n)) ∂(μ n)) ≤ C_exp ∧
          (∫ ω, Real.exp (Y_sc n ω - μY n) ∂(μ n)) ≤ C_exp ∧
          (∫ ω, Real.exp (-(Y_sc n ω - μY n)) ∂(μ n)) ≤ C_exp) ∧
        Filter.Tendsto (fun n => ∫ ω, |X_sc n ω - Y_sc n ω| ∂(μ n)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun n =>
            (∫ ω, (Y_sc n ω) ^ 4 ∂(μ n)) -
            4 * (∫ ω, (Y_sc n ω) ^ 3 ∂(μ n)) * (∫ ω, (Y_sc n ω) ^ 1 ∂(μ n)) -
            3 * (∫ ω, (Y_sc n ω) ^ 2 ∂(μ n)) ^ 2 +
            12 * (∫ ω, (Y_sc n ω) ^ 2 ∂(μ n)) * (∫ ω, (Y_sc n ω) ^ 1 ∂(μ n)) ^ 2 -
            6 * (∫ ω, (Y_sc n ω) ^ 1 ∂(μ n)) ^ 4)
          Filter.atTop (nhds critFourthCumulant))
    -- Section 2.3 reflection space & semigroup inputs
    (isPosTime centered isCylinder isLinear : PhysSpace → Prop)
    (centeredPart : PhysSpace → PhysSpace)
    (centered_centeredPart : ∀ v : PhysSpace, centered (centeredPart v))
    (pair : ℝ → PhysSpace → PhysSpace → ℝ)
    (reflForm_R : ℕ → PhysSpace → ℝ)
    (reflForm_R_nonneg : ∀ k : ℕ, ∀ v : PhysSpace, isPosTime v → 0 ≤ reflForm_R k v)
    (reflForm_tendsto : ∀ v : PhysSpace, isPosTime v →
      Filter.Tendsto (fun k => reflForm_R k v) Filter.atTop (nhds (pair 0 v v)))
    (pair_nonneg_of_posTime : (∀ v : PhysSpace, isPosTime v → 0 ≤ pair 0 v v) →
      ∀ t : ℝ, 0 ≤ t → ∀ v : PhysSpace, 0 ≤ pair t v v)
    (invariant_centeredPart : ∀ v : PhysSpace,
      (∀ t : ℝ, 0 ≤ t → pair t v v = pair 0 v v) →
      ∀ t : ℝ, 0 ≤ t → pair t (centeredPart v) (centeredPart v) = pair 0 (centeredPart v) (centeredPart v))
    (semigroup_cs : ∀ t : ℝ, 0 ≤ t → ∀ v : PhysSpace, (pair t v v) ^ 2 ≤ pair 0 v v * pair (2 * t) v v)
    (semigroup_uniform_bound : ∀ v : PhysSpace, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ M)
    (decayRate : ℝ) (hdecayRate : 0 < decayRate)
    (linear_exp_decay : ∀ w : PhysSpace, centered w → isLinear w →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t w w ≤ C * Real.exp (-decayRate * t))
    (cyl_dominated_by_linear : ∀ v : PhysSpace, centered v → isCylinder v →
      ∃ w : PhysSpace, ∃ C : ℝ, centered w ∧ isLinear w ∧ 0 ≤ C ∧
        ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * pair t w w)
    (decay_on_cyl_to_centered : ∀ r : ℝ,
      (∀ v : PhysSpace, centered v → isCylinder v →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)) →
      ∀ v : PhysSpace, centered v →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t))
    (linear_lower_witness : ∃ w : PhysSpace, ∃ c : ℝ, ∃ Λ : ℝ,
      centered w ∧ isLinear w ∧ 0 < c ∧ 0 < Λ ∧
        ∀ t : ℝ, 0 ≤ t → c * Real.exp (-Λ * t) ≤ pair t w w) :
    (1 / 2 < delta ∧ delta < 3 / 4) ∧
    ((∃ X : LimitLaw,
        (∀ f : Test,
          Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f)) ∧
          ∀ g : Eucl, lawCharFn X (act g f) = lawCharFn X f) ∧
        (∀ (j : ℕ) (fs : Fin j → Test),
          Filter.Tendsto (fun k => jointMom_R k j fs) Filter.atTop (nhds (lawMom X j fs)) ∧
          ∀ g : Eucl, lawMom X j (fun i => act g (fs i)) = lawMom X j fs) ∧
        (∀ (a : ℝ × ℝ × ℝ) (f : Test),
          lawMom X 1 (fun _ => act (translate a) f) = lawMom X 1 (fun _ => f)) ∧
        (∀ f : Test, var_lim f ≤ (C_row_scale / c_scale ^ 2) * (l2Norm f) ^ 2) ∧
        (∀ f : Test, logLaplace_lim f ≤ (C_crit / (2 * c_scale ^ 2)) * proxyKernelInt f) ∧
        (∃ f : Test,
          let m1 := lawMom X 1 (fun _ => f)
          let m2 := lawMom X 2 (fun _ => f)
          let m3 := lawMom X 3 (fun _ => f)
          let m4 := lawMom X 4 (fun _ => f)
          m4 - 4 * m3 * m1 - 3 * m2 ^ 2 + 12 * m2 * m1 ^ 2 - 6 * m1 ^ 4 ≠ 0)) ∧
      ((∀ v : PhysSpace, isPosTime v → 0 ≤ pair 0 v v) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ v : PhysSpace, pair t v v ≤ pair 0 v v) ∧
       (∀ v : PhysSpace,
         (∀ t : ℝ, 0 ≤ t → pair t v v = pair 0 v v) →
         pair 0 (centeredPart v) (centeredPart v) = 0) ∧
       0 < sSup {r : ℝ | ∀ v : PhysSpace, centered v →
         ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)} ∧
       (∃ Λ : ℝ, 0 < Λ ∧ sSup {r : ℝ | ∀ v : PhysSpace, centered v →
         ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)} ≤ Λ) ∧
       sSup {r : ℝ | ∀ v : PhysSpace, centered v →
         ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)} =
         sSup {r : ℝ | ∀ w : PhysSpace, (centered w ∧ isLinear w) →
           ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t w w ≤ C * Real.exp (-r * t)})) := by
  -- 1. Derive `cutoff_err` from Theorem 2 (`S1292–1350`, `M = 0` separate)
  have hcutoff_err : ∀ f : Test, ∃ e : ℕ → ℝ,
      Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ k M : ℕ, ‖charFn_R k f - charFn_M k M f‖ ≤ e M := by
    intro f
    obtain ⟨u_eff, P_f, f_fn, hPf, hf_sch, hchar0, hfin_cut⟩ := hcutoff_441 f
    exact ⟨_, sec2_thermal_cutoff_441_to_uniform_charFn_err_proof
      u_eff P_f hPf f_fn hf_sch (fun k => charFn_R k f) (fun k M => charFn_M k M f)
      hchar0 hfin_cut⟩
  -- 2. Derive `logLaplace_R_le_maj` and `var_R_le_maj` from Theorem 1 (`S734–746` + `P246–251`)
  have hlog_var_le : ∀ k f,
      logLaplace_R k f ≤ (1 / (2 * c_scale ^ 2)) * critKer_R k f ∧
      var_R k f ≤ (C_row_scale / c_scale ^ 2) * meshL2_R k f := by
    intro k f
    obtain ⟨s_R, C_row, f_fn, G_crit, G_pair, Λ, M, hsR, hscale, hCrow_nn, hCrow_le,
      hGcrit_symm, hGpair_symm, hGcrit_dom, hGpair_dom, hGpair_row,
      hlog_lim, hker_lim, hvar_lim, hl2_lim⟩ := hfin_tilt_exhaust k f
    exact sec2_finite_volume_tilt_and_uniform_scale_to_proxy_and_var_proof.1
      (seq.R k) (seq.R_ge_three k) (seq.S k) s_R c_scale C_row C_row_scale
      (seq.S_pos k) hsR hc_scale hscale hCrow_nn hC_row_scale hCrow_le
      f_fn G_crit G_pair hGcrit_symm hGpair_symm Λ M hGcrit_dom hGpair_dom hGpair_row
      (logLaplace_R k f) (critKer_R k f) (var_R k f) (meshL2_R k f)
      hlog_lim hker_lim hvar_lim hl2_lim
  -- 3. Derive `shortDist_fourthCumulant_tendsto` from Theorem 3 (5th-moment truncation)
  have hshort_tendsto : ∀ X : LimitLaw,
      (∀ f : Test, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f))) →
      Filter.Tendsto (fun n : ℕ =>
        shortDistScale n *
          (lawMom X 4 (fun _ => shortDistTest n) -
           4 * lawMom X 3 (fun _ => shortDistTest n) * lawMom X 1 (fun _ => shortDistTest n) -
           3 * (lawMom X 2 (fun _ => shortDistTest n)) ^ 2 +
           12 * lawMom X 2 (fun _ => shortDistTest n) * (lawMom X 1 (fun _ => shortDistTest n)) ^ 2 -
           6 * (lawMom X 1 (fun _ => shortDistTest n)) ^ 4))
        Filter.atTop (nhds critFourthCumulant) := by
    intro X hX
    obtain ⟨b_sc, Ω, hΩ, μ, hprob, X_sc, Y_sc, μX, μY, C_exp, M_mean,
      hCexp, hM0, hsc, hμbd, hmom_eq, hint_j, hint_all, hexp_bd, hL1, hκY⟩ :=
      hshortDist_coupling X hX
    have hκX := (sec2_fifth_moment_truncation_and_exp_bound_to_short_dist_cumulant_proof.2.2.2
      Ω hΩ μ hprob X_sc Y_sc μX μY C_exp M_mean critFourthCumulant
      hCexp hM0 hμbd hint_j hint_all hexp_bd hL1).2 hκY
    have hfun : (fun n : ℕ =>
        shortDistScale n *
          (lawMom X 4 (fun _ => shortDistTest n) -
           4 * lawMom X 3 (fun _ => shortDistTest n) * lawMom X 1 (fun _ => shortDistTest n) -
           3 * (lawMom X 2 (fun _ => shortDistTest n)) ^ 2 +
           12 * lawMom X 2 (fun _ => shortDistTest n) * (lawMom X 1 (fun _ => shortDistTest n)) ^ 2 -
           6 * (lawMom X 1 (fun _ => shortDistTest n)) ^ 4)) =
        fun n : ℕ =>
          (∫ ω, (X_sc n ω) ^ 4 ∂(μ n)) -
          4 * (∫ ω, (X_sc n ω) ^ 3 ∂(μ n)) * (∫ ω, (X_sc n ω) ^ 1 ∂(μ n)) -
          3 * (∫ ω, (X_sc n ω) ^ 2 ∂(μ n)) ^ 2 +
          12 * (∫ ω, (X_sc n ω) ^ 2 ∂(μ n)) * (∫ ω, (X_sc n ω) ^ 1 ∂(μ n)) ^ 2 -
          6 * (∫ ω, (X_sc n ω) ^ 1 ∂(μ n)) ^ 4 := by
      funext n
      rw [← hmom_eq n 1 le_rfl (by decide), ← hmom_eq n 2 (by decide) (by decide),
          ← hmom_eq n 3 (by decide) (by decide), ← hmom_eq n 4 (by decide) le_rfl, hsc n]
      ring
    rwa [hfun]
  -- 4. Construct `BulkScalingSystem reg seq PhysSpace` and invoke `bulk_scaling_limit_proof`
  let B : BulkScalingSystem reg seq PhysSpace :=
    { delta := delta, delta_bounds := hdelta,
      Test := Test, Eucl := Eucl, act := act, translate := translate,
      l2Norm := l2Norm, proxyKernelInt := proxyKernelInt,
      LimitLaw := LimitLaw, lawCharFn := lawCharFn, lawMom := lawMom,
      charFn_R := charFn_R, charFn_M := charFn_M, charFn_lim_M := charFn_lim_M,
      cutoff_err := hcutoff_err, cutoff_R_tendsto := cutoff_R_tendsto,
      charFn_eucl_err := charFn_eucl_err, continuity_bridge := continuity_bridge,
      jointMom_R := jointMom_R, jointMom_eucl_err := jointMom_eucl_err,
      var_R := var_R, var_lim := var_lim,
      varMaj_R := fun k f => (C_row_scale / c_scale ^ 2) * meshL2_R k f,
      C_var := C_row_scale / c_scale ^ 2,
      C_var_nonneg := div_nonneg hC_row_scale (sq_nonneg c_scale),
      var_R_le_maj := fun k f => (hlog_var_le k f).2,
      varMaj_tendsto := fun f => (meshL2_tendsto f).const_mul (C_row_scale / c_scale ^ 2),
      var_R_tendsto := var_R_tendsto,
      logLaplace_R := logLaplace_R, logLaplace_lim := logLaplace_lim,
      proxyMaj_R := fun k f => (1 / (2 * c_scale ^ 2)) * critKer_R k f,
      C_proxy := C_crit / (2 * c_scale ^ 2),
      C_proxy_nonneg := div_nonneg hC_crit (by positivity),
      logLaplace_R_le_maj := fun k f => (hlog_var_le k f).1,
      proxyMaj_tendsto := fun f => by
        have h1 := (critKer_tendsto f).const_mul (1 / (2 * c_scale ^ 2))
        have h2 : (1 / (2 * c_scale ^ 2)) * (C_crit * proxyKernelInt f) =
            (C_crit / (2 * c_scale ^ 2)) * proxyKernelInt f := by ring
        rwa [h2] at h1,
      logLaplace_R_tendsto := logLaplace_R_tendsto,
      uniform_integrability_moments := uniform_integrability_moments,
      shortDistTest := shortDistTest, shortDistScale := shortDistScale,
      critFourthCumulant := critFourthCumulant, critFourthCumulant_ne_zero := hcrit_ne,
      shortDist_fourthCumulant_tendsto := hshort_tendsto,
      isPosTime := isPosTime, centered := centered, isCylinder := isCylinder, isLinear := isLinear,
      centeredPart := centeredPart, centered_centeredPart := centered_centeredPart,
      pair := pair, reflForm_R := reflForm_R, reflForm_R_nonneg := reflForm_R_nonneg,
      reflForm_tendsto := reflForm_tendsto, pair_nonneg_of_posTime := pair_nonneg_of_posTime,
      invariant_centeredPart := invariant_centeredPart, semigroup_cs := semigroup_cs,
      semigroup_uniform_bound := semigroup_uniform_bound,
      decayRate := decayRate, decayRate_pos := hdecayRate,
      linear_exp_decay := linear_exp_decay, cyl_dominated_by_linear := cyl_dominated_by_linear,
      decay_on_cyl_to_centered := decay_on_cyl_to_centered,
      linear_lower_witness := linear_lower_witness }
  have hthm21 := bulk_scaling_limit_proof B
  obtain ⟨X, hX1, hX2, hX3, hX4⟩ := hthm21.1
  have hlim_bounds : ∀ f : Test,
      logLaplace_lim f ≤ (C_crit / (2 * c_scale ^ 2)) * proxyKernelInt f ∧
      var_lim f ≤ (C_row_scale / c_scale ^ 2) * (l2Norm f) ^ 2 := fun f =>
    sec2_finite_volume_tilt_and_uniform_scale_to_proxy_and_var_proof.2
      c_scale C_crit C_row_scale (proxyKernelInt f) (l2Norm f) (logLaplace_lim f) (var_lim f)
      (fun k => logLaplace_R k f) (fun k => critKer_R k f)
      (fun k => var_R k f) (fun k => meshL2_R k f)
      hc_scale (fun k => (hlog_var_le k f).1) (fun k => (hlog_var_le k f).2)
      (logLaplace_R_tendsto f) (critKer_tendsto f) (var_R_tendsto f) (meshL2_tendsto f)
  exact ⟨hdelta,
         ⟨⟨X, hX1, hX2, hX3, fun f => (hlim_bounds f).2, fun f => (hlim_bounds f).1, hX4⟩,
          ⟨hthm21.2.1, hthm21.2.2.2.2.2⟩⟩⟩

end IsingStableParticles.Proofs
