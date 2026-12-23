-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Proofs.FiniteIsing
public import IsingStableParticles.Proofs.Wave4BulkAndKL
public import IsingStableParticles.Proofs.Wave4MainClosures
public import IsingStableParticles.Proofs.Wave7TorusSymmetryAndTwoShellChain

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic

/-!
# (Section 3 Deep Closure): General-`B` Initial Enlargement (`#83(3) → #99(1) → #82`),
Finite-Tree Strict-Slack Exhaustion & Concrete Finite-Ising Observable Enlargement

Three 100% standalone theorems directly closing the remaining finite-Ising and exhaustion
deductions of Section 3.2–3.3 (P444–565) with zero external interface records:
1. **General-`B` initial enlargement (`#83(3) → #99(1) → #82`):** For an arbitrary finite box
 `B_fin` (possibly much larger than a small cube) separated from `Outer₀ ⊇ Ext` by `p₀` small
 boundary cubes `B (C_idx₀ j)` at initial distances `≥ d - d_shift` with conditional density cap
 `H₀ ≥ 0`, applies `#83(3)` on `W_e`, `#99(1)` at each small-cube center for
 `n = ⌊(d - d_shift - 2s) / ((1 + 2ρ) s)⌋` steps, and `#82` at `B_fin` to prove the
 rare-event-free extremal-assignment bound `≤ (H₀ p₀ M_term) α^n` and exponential bound
 `≤ C_gen exp(-ν d)` without starting `#99` at `B_fin` itself.
2. **Finite-tree strict-slack exhaustion & depth-`n` stopping arithmetic:** Proves exact depth-`n`
 stopping arithmetic (`2s + n h ≤ d - d_shift`, final stopped distance in `[(1 - 2ρ)s, 2s)`,
 and exponential decay conversion `α^n ≤ exp(ν (d_shift + (3 + 2ρ)s)) exp(-ν d)`), together with
 the finite-tree strict-slack exhaustion lemma (`∀ t ∈ T, a_n t → a_lim t < α` yields a single
 tree-dependent tail index `N_tree` with `∀ n ≥ N_tree, ∀ t, a_n t ≤ α` while preserving all
 finite-marginal limits under shift `n ↦ n + N_tree`).
3. **Concrete finite-Ising observable enlargement & FKG covariance recurrence:** Directly combines
 `#83(3)` observable enlargement (`M.pinOsc Z E ≤ H ∑_j M.pinOsc Z (C_cube j)`) with local
 two-shell contraction `M.pinOsc Z B₀ ≤ (1 / (4 C_L)) M.pinOsc Z E + K_loc J` (`H p₂ ≤ C_L`) to
 derive the concrete observable recurrence `M.pinOsc Z B₀ ≤ (1 / 4) M_sup + K_loc J` and, via
 FKG, the corresponding covariance bound `0 ≤ M.cov W_e Z ≤ (1 / 4) M_sup + K_loc J`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

private lemma prob_pos_local {V : Type} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ : SpinConfig V) : 0 < M.prob σ := by
  unfold FiniteIsingModel.prob FiniteIsingModel.weight FiniteIsingModel.partFn
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨σ, Finset.mem_univ σ⟩)

private lemma condExpect_eq_prob_div_local {V : Type} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) (f : SpinConfig V → ℝ) :
    M.condExpect S τ f =
      (∑ σ ∈ pinConfigs S τ, M.prob σ * f σ) / ∑ σ ∈ pinConfigs S τ, M.prob σ := by
  have hZ : 0 < M.partFn := by
    unfold FiniteIsingModel.partFn FiniteIsingModel.weight
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩
  unfold FiniteIsingModel.condExpect FiniteIsingModel.prob
  have hnum : (∑ σ ∈ pinConfigs S τ, M.weight σ / M.partFn * f σ) =
      (∑ σ ∈ pinConfigs S τ, M.weight σ * f σ) / M.partFn := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => by ring
  have hden : (∑ σ ∈ pinConfigs S τ, M.weight σ / M.partFn) =
      (∑ σ ∈ pinConfigs S τ, M.weight σ) / M.partFn := by
    rw [Finset.sum_div]
  rw [hnum, hden, div_div_div_cancel_right₀ hZ.ne']

private lemma pin_prob_pos_local {V : Type} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) :
    0 < ∑ σ ∈ pinConfigs S τ, M.prob σ := by
  refine Finset.sum_pos (fun σ _ => prob_pos_local M σ) ?_
  refine ⟨fun v => if hv : v ∈ S then τ ⟨v, hv⟩ else false, ?_⟩
  simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
  intro v; simp [v.2]

private lemma monotone_extremal_W {V : Type} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (Ext : Finset V) (e : Bool) :
    let pUe : ℝ := ∑ ρ ∈ pinConfigs Ext (fun _ => e), M.prob ρ
    Monotone (fun σ : SpinConfig V =>
      spinVal e * (if ∀ u : Ext, σ u.1 = e then (1 : ℝ) else 0) / pUe) := by
  intro pUe σ₁ σ₂ hle
  have hp_pos : 0 < pUe := pin_prob_pos_local M Ext (fun _ => e)
  refine div_le_div_of_nonneg_right ?_ hp_pos.le
  cases e with
  | true =>
    simp only [spinVal, ↓reduceIte, one_mul]
    by_cases h1 : ∀ u : Ext, σ₁ u.1 = true
    · have h2 : ∀ u : Ext, σ₂ u.1 = true := fun u => by
        have hu := hle u.1
        rw [h1 u] at hu
        cases hσ2 : σ₂ u.1
        · rw [hσ2] at hu; exact absurd hu (by simp)
        · rfl
      simp only [h1, h2, le_refl]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> linarith
  | false =>
    simp only [spinVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    by_cases h2 : ∀ u : Ext, σ₂ u.1 = false
    · have h1 : ∀ u : Ext, σ₁ u.1 = false := fun u => by
        have hu := hle u.1
        rw [h2 u] at hu
        cases hσ1 : σ₁ u.1
        · rfl
        · rw [hσ1] at hu; exact absurd hu (by simp)
      simp only [h1, h2, le_refl]
    · simp only [h2, ↓reduceIte, neg_zero]
      split_ifs <;> linarith

private lemma depth_stop_arithmetic
    {ρ ν α d : ℝ} {s d_shift : ℕ}
    (hρ0 : 0 < ρ) (_hρq : ρ < 1 / 4) (hs : 1 ≤ s)
    (hν0 : 0 < ν) (hα0 : 0 < α)
    (hα_le : α ≤ Real.exp (-ν * ((1 + 2 * ρ) * (s : ℝ))))
    (hd : (d_shift : ℝ) + 2 * (s : ℝ) ≤ d) :
    let h : ℝ := (1 + 2 * ρ) * (s : ℝ)
    let n : ℕ := Nat.floor ((d - (d_shift : ℝ) - 2 * (s : ℝ)) / h)
    2 * (s : ℝ) + (n : ℝ) * h ≤ d - (d_shift : ℝ) ∧
    (1 - 2 * ρ) * (s : ℝ) ≤ d - (d_shift : ℝ) - ((n + 1 : ℕ) : ℝ) * h ∧
    d - (d_shift : ℝ) - ((n + 1 : ℕ) : ℝ) * h < 2 * (s : ℝ) ∧
    α ^ n ≤ Real.exp (ν * ((d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ))) * Real.exp (-ν * d) := by
  intro h n
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  have hnum_nn : 0 ≤ d - (d_shift : ℝ) - 2 * (s : ℝ) := by linarith
  have hquot_nn : 0 ≤ (d - (d_shift : ℝ) - 2 * (s : ℝ)) / h := div_nonneg hnum_nn hh_pos.le
  have hfl_le : (n : ℝ) ≤ (d - (d_shift : ℝ) - 2 * (s : ℝ)) / h := Nat.floor_le hquot_nn
  have hfl_gt : (d - (d_shift : ℝ) - 2 * (s : ℝ)) / h < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnh_le : (n : ℝ) * h ≤ d - (d_shift : ℝ) - 2 * (s : ℝ) := (le_div_iff₀ hh_pos).mp hfl_le
  have hnh_gt : d - (d_shift : ℝ) - 2 * (s : ℝ) < ((n : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp hfl_gt
  have h1 : 2 * (s : ℝ) + (n : ℝ) * h ≤ d - (d_shift : ℝ) := by linarith
  have h2 : (1 - 2 * ρ) * (s : ℝ) ≤ d - (d_shift : ℝ) - ((n + 1 : ℕ) : ℝ) * h := by
    push_cast
    have : 2 * (s : ℝ) - h = (1 - 2 * ρ) * (s : ℝ) := by dsimp only [h]; ring
    linarith
  have h3 : d - (d_shift : ℝ) - ((n + 1 : ℕ) : ℝ) * h < 2 * (s : ℝ) := by
    push_cast
    linarith
  have h4 : α ^ n ≤ Real.exp (ν * ((d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ))) * Real.exp (-ν * d) := by
    have hpow : α ^ n ≤ (Real.exp (-ν * h)) ^ n := pow_le_pow_left₀ hα0.le hα_le n
    rw [← Real.exp_nat_mul] at hpow
    rw [← Real.exp_add]
    refine le_trans hpow (Real.exp_le_exp.mpr ?_)
    have hnh_lower : d - (d_shift : ℝ) - (3 + 2 * ρ) * (s : ℝ) ≤ (n : ℝ) * h := by
      have : ((n : ℝ) + 1) * h = (n : ℝ) * h + (1 + 2 * ρ) * (s : ℝ) := by dsimp only [h]; ring
      linarith
    have hmul : ν * (d - (d_shift : ℝ) - (3 + 2 * ρ) * (s : ℝ)) ≤ ν * ((n : ℝ) * h) :=
      mul_le_mul_of_nonneg_left hnh_lower hν0.le
    linarith
  exact ⟨h1, h2, h3, h4⟩

private lemma fkg_cov_W_bounds_local {V : Type} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B₀ : Finset V) (e : Bool)
    (Z : SpinConfig V → ℝ) (hZ_mono : Monotone Z) :
    let pBe : ℝ := ∑ σ ∈ pinConfigs B₀ (fun _ => e), M.prob σ
    let W_e : SpinConfig V → ℝ :=
      fun σ => spinVal e * (if ∀ v : B₀, σ v.1 = e then 1 else 0) / pBe
    0 ≤ M.cov W_e Z ∧ M.cov W_e Z ≤ M.pinOsc Z B₀ := by
  intro pBe W_e
  have hp_pos : 0 < pBe := pin_prob_pos_local M B₀ (fun _ => e)
  have hW_mono : Monotone W_e := monotone_extremal_W M B₀ e
  have hcov_nn : 0 ≤ M.cov W_e Z :=
    (finite_ising_fkg_and_odds_monotone_proof M).1 W_e Z hW_mono hZ_mono
  have hexp_W : M.expect W_e = spinVal e := by
    unfold FiniteIsingModel.expect
    calc ∑ σ : SpinConfig V, M.prob σ * W_e σ
        = ∑ σ : SpinConfig V,
            if ∀ v : B₀, σ v.1 = e then M.prob σ * (spinVal e / pBe) else 0 := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            dsimp only [W_e]
            split_ifs <;> ring
      _ = ∑ σ ∈ pinConfigs B₀ (fun _ => e), M.prob σ * (spinVal e / pBe) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext σ; simp [pinConfigs]
      _ = pBe * (spinVal e / pBe) := by rw [← Finset.sum_mul]
      _ = spinVal e := mul_div_cancel₀ _ hp_pos.ne'
  have hexp_WZ : M.expect (fun σ => W_e σ * Z σ) =
      spinVal e * M.condExpect B₀ (fun _ => e) Z := by
    rw [condExpect_eq_prob_div_local]
    unfold FiniteIsingModel.expect
    calc ∑ σ : SpinConfig V, M.prob σ * (W_e σ * Z σ)
        = ∑ σ : SpinConfig V,
            if ∀ v : B₀, σ v.1 = e then (spinVal e / pBe) * (M.prob σ * Z σ) else 0 := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            dsimp only [W_e]
            split_ifs <;> ring
      _ = ∑ σ ∈ pinConfigs B₀ (fun _ => e), (spinVal e / pBe) * (M.prob σ * Z σ) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext σ; simp [pinConfigs]
      _ = (spinVal e / pBe) * ∑ σ ∈ pinConfigs B₀ (fun _ => e), M.prob σ * Z σ := by
            rw [← Finset.mul_sum]
      _ = spinVal e * ((∑ σ ∈ pinConfigs B₀ (fun _ => e), M.prob σ * Z σ) / pBe) := by ring
  have hcov_eq : M.cov W_e Z =
      spinVal e * (M.condExpect B₀ (fun _ => e) Z - M.expect Z) := by
    unfold FiniteIsingModel.cov
    rw [hexp_WZ, hexp_W]
    ring
  have hle_plus : M.expect Z ≤ M.condExpect B₀ (fun _ => true) Z := by
    let indP : SpinConfig V → ℝ := fun σ => if ∀ v : B₀, σ v.1 = true then 1 else 0
    have hindP_mono : Monotone indP := by
      intro σ₁ σ₂ hle
      dsimp only [indP]
      by_cases h1 : ∀ v : B₀, σ₁ v.1 = true
      · have h2 : ∀ v : B₀, σ₂ v.1 = true := fun v => by
          have hv := hle v.1; rw [h1 v] at hv
          cases hσ2 : σ₂ v.1
          · rw [hσ2] at hv; exact absurd hv (by simp)
          · rfl
        simp only [h1, h2, le_refl]
      · simp only [h1, ↓reduceIte]; split_ifs <;> linarith
    have hfkg := (finite_ising_fkg_and_odds_monotone_proof M).1 indP Z hindP_mono hZ_mono
    have hpT : 0 < ∑ σ ∈ pinConfigs B₀ (fun _ => true), M.prob σ :=
      pin_prob_pos_local M B₀ (fun _ => true)
    have hE_ind : M.expect indP = ∑ σ ∈ pinConfigs B₀ (fun _ => true), M.prob σ := by
      unfold FiniteIsingModel.expect
      calc ∑ σ : SpinConfig V, M.prob σ * indP σ
          = ∑ σ : SpinConfig V, if ∀ v : B₀, σ v.1 = true then M.prob σ else 0 := by
              refine Finset.sum_congr rfl fun σ _ => by dsimp only [indP]; split_ifs <;> ring
        _ = ∑ σ ∈ pinConfigs B₀ (fun _ => true), M.prob σ := by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
              ext σ; simp [pinConfigs]
    have hE_indZ : M.expect (fun σ => indP σ * Z σ) =
        ∑ σ ∈ pinConfigs B₀ (fun _ => true), M.prob σ * Z σ := by
      unfold FiniteIsingModel.expect
      calc ∑ σ : SpinConfig V, M.prob σ * (indP σ * Z σ)
          = ∑ σ : SpinConfig V, if ∀ v : B₀, σ v.1 = true then M.prob σ * Z σ else 0 := by
              refine Finset.sum_congr rfl fun σ _ => by dsimp only [indP]; split_ifs <;> ring
        _ = ∑ σ ∈ pinConfigs B₀ (fun _ => true), M.prob σ * Z σ := by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
              ext σ; simp [pinConfigs]
    unfold FiniteIsingModel.cov at hfkg
    rw [hE_ind, hE_indZ] at hfkg
    rw [condExpect_eq_prob_div_local, le_div_iff₀ hpT]
    linarith
  have hge_minus : M.condExpect B₀ (fun _ => false) Z ≤ M.expect Z := by
    let indM : SpinConfig V → ℝ := fun σ => -(if ∀ v : B₀, σ v.1 = false then (1 : ℝ) else 0)
    have hindM_mono : Monotone indM := by
      intro σ₁ σ₂ hle
      dsimp only [indM]
      by_cases h2 : ∀ v : B₀, σ₂ v.1 = false
      · have h1 : ∀ v : B₀, σ₁ v.1 = false := fun v => by
          have hv := hle v.1; rw [h2 v] at hv
          cases hσ1 : σ₁ v.1
          · rfl
          · rw [hσ1] at hv; exact absurd hv (by simp)
        simp only [h1, h2, le_refl]
      · simp only [h2, ↓reduceIte, neg_zero]; split_ifs <;> linarith
    have hfkg := (finite_ising_fkg_and_odds_monotone_proof M).1 indM Z hindM_mono hZ_mono
    have hpF : 0 < ∑ σ ∈ pinConfigs B₀ (fun _ => false), M.prob σ :=
      pin_prob_pos_local M B₀ (fun _ => false)
    have hE_ind : M.expect indM = -(∑ σ ∈ pinConfigs B₀ (fun _ => false), M.prob σ) := by
      unfold FiniteIsingModel.expect
      calc ∑ σ : SpinConfig V, M.prob σ * indM σ
          = -(∑ σ : SpinConfig V, if ∀ v : B₀, σ v.1 = false then M.prob σ else 0) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun σ _ => by dsimp only [indM]; split_ifs <;> ring
        _ = -(∑ σ ∈ pinConfigs B₀ (fun _ => false), M.prob σ) := by
              congr 1; rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
              ext σ; simp [pinConfigs]
    have hE_indZ : M.expect (fun σ => indM σ * Z σ) =
        -(∑ σ ∈ pinConfigs B₀ (fun _ => false), M.prob σ * Z σ) := by
      unfold FiniteIsingModel.expect
      calc ∑ σ : SpinConfig V, M.prob σ * (indM σ * Z σ)
          = -(∑ σ : SpinConfig V, if ∀ v : B₀, σ v.1 = false then M.prob σ * Z σ else 0) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun σ _ => by dsimp only [indM]; split_ifs <;> ring
        _ = -(∑ σ ∈ pinConfigs B₀ (fun _ => false), M.prob σ * Z σ) := by
              congr 1; rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
              ext σ; simp [pinConfigs]
    unfold FiniteIsingModel.cov at hfkg
    rw [hE_ind, hE_indZ] at hfkg
    rw [condExpect_eq_prob_div_local, div_le_iff₀ hpF]
    linarith
  refine ⟨hcov_nn, ?_⟩
  rw [hcov_eq]
  unfold FiniteIsingModel.pinOsc
  cases e with
  | true =>
    simp only [spinVal, ↓reduceIte, one_mul]
    linarith
  | false =>
    simp only [spinVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    linarith

/-- Section 3.2–3.3 Section 3 deep closure (`STANDALONE`, zero external interface records):
1. **General-`B` initial enlargement (`#83(3) → #99(1) → #82`):** For any general finite box
 `B_fin` separated from `Outer₀ ⊇ Ext` by `p₀` small boundary cubes `B (C_idx₀ j)` at initial
 distances `≥ d - d_shift` (`d ≥ d_shift + 2 s`) with conditional density cap `H₀ ≥ 0`, applies
 `#83(3)` on `W_e`, `#99(1)` at each small-cube center `C_idx₀ j` for
 `n = ⌊(d - d_shift - 2 s) / ((1 + 2 ρ) s)⌋` steps, and `#82` at `B_fin` to prove both
 `M.pinOsc W_e B_fin ≤ (H₀ * p₀ * M_term) * α ^ n` and the rare-event-free extremal-assignment
 bound `|P(B_fin = i, Ext = e) / (P(B_fin = i) P(Ext = e)) - 1| ≤ C_gen * exp(-ν d)`.
2. **Finite-tree strict-slack exhaustion & depth-`n` stopping arithmetic:** Proves exact depth-`n`
 stopping arithmetic (every depth `j ≤ n` has lower distance `≥ 2 s`, stopping below `2 s`
 leaves the final lower distance in `[(1 - 2 ρ) s, 2 s)`, and `α ^ n` converts to
 `exp(ν (d_shift + (3 + 2 ρ) s)) exp(-ν d)`), together with the finite-tree strict-slack
 exhaustion theorem (`∀ t : T, a_n t → a_lim t < α` gives one tail index `N_tree` with
 `∀ n ≥ N_tree, ∀ t : T, a_n t ≤ α` while preserving every finite-marginal limit under shift
 `n ↦ n + N_tree`).
3. **Concrete finite-Ising observable enlargement & FKG covariance recurrence:** Combines `#83(3)`
 enlargement (`H * p₂ ≤ C_L`) with local two-shell pin contraction and FKG (`0 ≤ M.cov W_e Z ≤
 M.pinOsc Z B₀`) to derive the concrete observable-level recurrence
 `0 ≤ M.cov W_e Z ≤ M.pinOsc Z B₀ ≤ (1 / 4) M_sup + K_loc J`. -/
theorem sec3_general_B_enlargement_finite_tree_and_obs_recurrence_proof :
    -- Clause 1: General-`B` initial enlargement `#83(3) → #99(1) → #82` on `FiniteIsingModel V`
    (∀ {V ι : Type} [Fintype V] [DecidableEq V]
       (M : FiniteIsingModel V) (B_fin Outer₀ Ext : Finset V) (e : Bool)
       (B : ι → Finset V) (dist : ι → ℝ)
       {p₀ : ℕ} (V_pat₀ : Fin p₀ → Finset V) (C_idx₀ : Fin p₀ → ι) (H₀ : ℝ)
       (ρ c1 c2 α ν M_term d : ℝ) (s d_shift : ℕ),
       0 < ρ → ρ < 1 / 4 → 1 ≤ s →
       0 ≤ c1 → 0 ≤ c2 → 0 < α → c1 * c2 ≤ α → 0 ≤ M_term →
       0 < ν → α ≤ Real.exp (-ν * ((1 + 2 * ρ) * (s : ℝ))) →
       (d_shift : ℝ) + 2 * (s : ℝ) ≤ d →
       Ext ⊆ Outer₀ →
       (∀ j : Fin p₀, V_pat₀ j ⊆ B (C_idx₀ j)) →
       (∀ i j : Fin p₀, i ≠ j → Disjoint (V_pat₀ i) (V_pat₀ j)) →
       Disjoint Outer₀ (Finset.univ.biUnion V_pat₀) →
       Disjoint Outer₀ B_fin →
       Disjoint (Finset.univ.biUnion V_pat₀) B_fin →
       (∀ x ∈ Outer₀, ∀ y : V, y ∉ Outer₀ ∪ Finset.univ.biUnion V_pat₀ → M.J x y = 0) →
       0 ≤ H₀ →
       (∀ (eB : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat₀)),
         M.condExpect (Finset.univ.biUnion V_pat₀) τ
           (fun σ => if ∀ v : B_fin, σ v.1 = eB then
             (∑ ρ ∈ pinConfigs B_fin (fun _ => eB), M.prob ρ)⁻¹ else 0) ≤ H₀) →
       (∀ j : Fin p₀, d - (d_shift : ℝ) ≤ dist (C_idx₀ j)) →
       (∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
         let pUe : ℝ := ∑ ρ ∈ pinConfigs Ext (fun _ => e), M.prob ρ
         let W : SpinConfig V → ℝ :=
           fun σ => spinVal e * (if ∀ u : Ext, σ u.1 = e then 1 else 0) / pUe
         M.pinOsc W (B z) ≤ M_term) →
       (∀ z : ι, 2 * (s : ℝ) ≤ dist z →
         ∃ (Int E Outer : Finset V)
           (p₁ : ℕ) (U B_cube : Fin p₁ → Finset V)
           (p₂ : ℕ) (V_pat : Fin p₂ → Finset V) (C_idx : Fin p₂ → ι) (H : ℝ),
           B z ⊆ Int ∧ Int ⊆ E ∧ Ext ⊆ Outer ∧
           (∀ i, U i ⊆ E) ∧ (∀ i, U i ⊆ B_cube i) ∧
           (∀ i j : Fin p₁, i ≠ j → Disjoint (U i) (U j)) ∧
           Disjoint Int (Finset.univ.biUnion U) ∧ Disjoint E Outer ∧
           (∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Finset.univ.biUnion U → M.J x y = 0) ∧
           (∑ i : Fin p₁,
             max (M.pinOsc (fun σ => if ∀ v : B z, σ v.1 = true then
                    (∑ τ ∈ pinConfigs (B z) (fun _ => true), M.prob τ)⁻¹ else 0) (B_cube i))
                 (M.pinOsc (fun σ => if ∀ v : B z, σ v.1 = false then
                    -(∑ τ ∈ pinConfigs (B z) (fun _ => false), M.prob τ)⁻¹ else 0) (B_cube i))) ≤
             c1 ∧
           0 ≤ H ∧ H * (p₂ : ℝ) ≤ c2 ∧
           (∀ j, V_pat j ⊆ B (C_idx j)) ∧
           (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
           Disjoint Outer (Finset.univ.biUnion V_pat) ∧
           Disjoint (Finset.univ.biUnion V_pat) E ∧
           (∀ x ∈ Outer, ∀ y : V, y ∉ Outer ∪ Finset.univ.biUnion V_pat → M.J x y = 0) ∧
           (∀ (eE : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat)),
             M.condExpect (Finset.univ.biUnion V_pat) τ
               (fun σ => if ∀ v : E, σ v.1 = eE then
                 (∑ ρ ∈ pinConfigs E (fun _ => eE), M.prob ρ)⁻¹ else 0) ≤ H) ∧
           (∀ j : Fin p₂, dist z - (1 + 2 * ρ) * (s : ℝ) ≤ dist (C_idx j))) →
       let h : ℝ := (1 + 2 * ρ) * (s : ℝ)
       let n : ℕ := Nat.floor ((d - (d_shift : ℝ) - 2 * (s : ℝ)) / h)
       let pUe : ℝ := ∑ ρ ∈ pinConfigs Ext (fun _ => e), M.prob ρ
       let W : SpinConfig V → ℝ :=
         fun σ => spinVal e * (if ∀ u : Ext, σ u.1 = e then 1 else 0) / pUe
       let C_gen : ℝ :=
         H₀ * (p₀ : ℝ) * M_term * Real.exp (ν * ((d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ)))
       M.pinOsc W B_fin ≤ (H₀ * (p₀ : ℝ) * M_term) * α ^ n ∧
       M.pinOsc W B_fin ≤ C_gen * Real.exp (-ν * d) ∧
       ∀ i : SpinConfig B_fin,
         let pB : ℝ := ∑ σ ∈ pinConfigs B_fin i, M.prob σ
         |M.jointMarginalProb B_fin Ext i (fun _ => e) / (pB * pUe) - 1| ≤
           (H₀ * (p₀ : ℝ) * M_term) * α ^ n ∧
         |M.jointMarginalProb B_fin Ext i (fun _ => e) / (pB * pUe) - 1| ≤
           C_gen * Real.exp (-ν * d)) ∧
    -- Clause 2: Depth-`n` stopping arithmetic + finite-tree strict-slack exhaustion
    ((∀ (ρ ν α d : ℝ) (s d_shift : ℕ),
        0 < ρ → ρ < 1 / 4 → 1 ≤ s → 0 < ν → 0 < α →
        α ≤ Real.exp (-ν * ((1 + 2 * ρ) * (s : ℝ))) →
        (d_shift : ℝ) + 2 * (s : ℝ) ≤ d →
        let h : ℝ := (1 + 2 * ρ) * (s : ℝ)
        let n : ℕ := Nat.floor ((d - (d_shift : ℝ) - 2 * (s : ℝ)) / h)
        2 * (s : ℝ) + (n : ℝ) * h ≤ d - (d_shift : ℝ) ∧
        (1 - 2 * ρ) * (s : ℝ) ≤ d - (d_shift : ℝ) - ((n + 1 : ℕ) : ℝ) * h ∧
        d - (d_shift : ℝ) - ((n + 1 : ℕ) : ℝ) * h < 2 * (s : ℝ) ∧
        α ^ n ≤ Real.exp (ν * ((d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ))) * Real.exp (-ν * d)) ∧
      (∀ {T ι_ev : Type} [Fintype T]
         (a_seq : ℕ → T → ℝ) (a_lim : T → ℝ) (α : ℝ),
         (∀ t : T, Filter.Tendsto (fun n => a_seq n t) Filter.atTop (nhds (a_lim t))) →
         (∀ t : T, a_lim t < α) →
         ∀ (P_seq : ℕ → ι_ev → ℝ) (P_lim : ι_ev → ℝ),
           (∀ e : ι_ev, Filter.Tendsto (fun n => P_seq n e) Filter.atTop (nhds (P_lim e))) →
           ∃ N_tree : ℕ,
             (∀ n : ℕ, N_tree ≤ n → ∀ t : T, a_seq n t ≤ α) ∧
             (∀ e : ι_ev,
               Filter.Tendsto (fun n => P_seq (n + N_tree) e) Filter.atTop (nhds (P_lim e))))) ∧
    -- Clause 3: Concrete finite-Ising observable enlargement & FKG covariance recurrence
    (∀ {V : Type} [Fintype V] [DecidableEq V]
       (M : FiniteIsingModel V) {p₂ : ℕ}
       (B₀ E Ext : Finset V) (V_pat C_cube : Fin p₂ → Finset V)
       (Z : SpinConfig V → ℝ) (e : Bool)
       (C_L H K_loc J M_sup : ℝ),
       0 < C_L → 0 ≤ H → H * (p₂ : ℝ) ≤ C_L → 0 ≤ M_sup →
       Monotone Z →
       (∀ σ₁ σ₂, (∀ v ∈ Ext, σ₁ v = σ₂ v) → Z σ₁ = Z σ₂) →
       (∀ j : Fin p₂, V_pat j ⊆ C_cube j) →
       (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) →
       Disjoint Ext (Finset.univ.biUnion V_pat) →
       Disjoint Ext E →
       Disjoint (Finset.univ.biUnion V_pat) E →
       (∀ x ∈ Ext, ∀ y : V, y ∉ Ext ∪ Finset.univ.biUnion V_pat → M.J x y = 0) →
       (∀ (eE : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat)),
         M.condExpect (Finset.univ.biUnion V_pat) τ
           (fun σ => if ∀ v : E, σ v.1 = eE then
             (∑ ρ ∈ pinConfigs E (fun _ => eE), M.prob ρ)⁻¹ else 0) ≤ H) →
       (∀ j : Fin p₂, M.pinOsc Z (C_cube j) ≤ M_sup) →
       M.pinOsc Z B₀ ≤ (1 / (4 * C_L)) * M.pinOsc Z E + K_loc * J →
       let pBe : ℝ := ∑ σ ∈ pinConfigs B₀ (fun _ => e), M.prob σ
       let W_e : SpinConfig V → ℝ :=
         fun σ => spinVal e * (if ∀ v : B₀, σ v.1 = e then 1 else 0) / pBe
       0 ≤ M.cov W_e Z ∧
       M.cov W_e Z ≤ M.pinOsc Z B₀ ∧
       M.pinOsc Z B₀ ≤ (1 / 4 : ℝ) * M_sup + K_loc * J ∧
       M.cov W_e Z ≤ (1 / 4 : ℝ) * M_sup + K_loc * J) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · -- Clause 1: General-`B` initial enlargement `#83(3) → #99(1) → #82`
    intro V ι _ _ M B_fin Outer₀ Ext e B dist p₀ V_pat₀ C_idx₀ H₀
      ρ c1 c2 α ν M_term d s d_shift hρ0 hρq hs hc1 hc2 hα0 hc12 hM_nn
      hν0 hα_le hd hExt_sub hVsub hVdisj hO_V hO_B hV_B hO_sep hH₀_nn hcap₀ hdist₀
      hD_term h_shells
    let h : ℝ := (1 + 2 * ρ) * (s : ℝ)
    let n : ℕ := Nat.floor ((d - (d_shift : ℝ) - 2 * (s : ℝ)) / h)
    let pUe : ℝ := ∑ ρ ∈ pinConfigs Ext (fun _ => e), M.prob ρ
    let W : SpinConfig V → ℝ :=
      fun σ => spinVal e * (if ∀ u : Ext, σ u.1 = e then 1 else 0) / pUe
    have harith := depth_stop_arithmetic hρ0 hρq hs hν0 hα0 hα_le hd
    have hW_mono : Monotone W := monotone_extremal_W M Ext e
    have hW_supp : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ Outer₀, σ₁ v = σ₂ v) → W σ₁ = W σ₂ := by
      intro σ₁ σ₂ heq
      dsimp only [W]
      have hiff : (∀ u : Ext, σ₁ u.1 = e) ↔ (∀ u : Ext, σ₂ u.1 = e) := by
        constructor <;> intro hu u
        · rw [← heq u.1 (hExt_sub u.2)]; exact hu u
        · rw [heq u.1 (hExt_sub u.2)]; exact hu u
      rw [if_congr hiff rfl rfl]
    -- Step 1A: `#83(3)` initial enlargement on `B_fin`
    have h83 := finite_ising_two_shell_patch_contraction_and_enlargement_proof.2.2.1
      M B_fin Outer₀ V_pat₀ (fun j => B (C_idx₀ j))
      hVsub hVdisj hO_V hO_B hV_B hO_sep W hW_mono hW_supp H₀ hH₀_nn hcap₀
    -- Step 1B: `#99(1)` at each small-cube center `C_idx₀ j`
    have h99 := (finite_ising_k_step_far_shell_extremal_decay_proof
      M Ext e B dist ρ c1 c2 α M_term s d_shift
      hρ0 hρq hs hc1 hc2 hα0 hc12 hM_nn hD_term h_shells).1
    have hcenter_bd : ∀ j : Fin p₀, M.pinOsc W (B (C_idx₀ j)) ≤ M_term * α ^ n := by
      intro j
      have hdj : d - (d_shift : ℝ) ≤ dist (C_idx₀ j) := hdist₀ j
      have hge_term : (1 - 2 * ρ) * (s : ℝ) ≤ dist (C_idx₀ j) := by
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
        nlinarith
      have hge_step : 2 * (s : ℝ) + (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) ≤ dist (C_idx₀ j) :=
        le_trans harith.1 hdj
      exact (h99 n (C_idx₀ j) hge_term (Or.inl hge_step)).1
    have hosc_pow : M.pinOsc W B_fin ≤ (H₀ * (p₀ : ℝ) * M_term) * α ^ n := by
      have hsum : (∑ j : Fin p₀, M.pinOsc W (B (C_idx₀ j))) ≤ (p₀ : ℝ) * (M_term * α ^ n) := by
        calc ∑ j : Fin p₀, M.pinOsc W (B (C_idx₀ j))
            ≤ ∑ _j : Fin p₀, M_term * α ^ n := Finset.sum_le_sum fun j _ => hcenter_bd j
          _ = (p₀ : ℝ) * (M_term * α ^ n) := by simp
      calc M.pinOsc W B_fin
          ≤ H₀ * ∑ j : Fin p₀, M.pinOsc W (B (C_idx₀ j)) := h83
        _ ≤ H₀ * ((p₀ : ℝ) * (M_term * α ^ n)) := mul_le_mul_of_nonneg_left hsum hH₀_nn
        _ = (H₀ * (p₀ : ℝ) * M_term) * α ^ n := by ring
    have hosc_exp : M.pinOsc W B_fin ≤
        (H₀ * (p₀ : ℝ) * M_term * Real.exp (ν * ((d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ)))) *
          Real.exp (-ν * d) := by
      calc M.pinOsc W B_fin
          ≤ (H₀ * (p₀ : ℝ) * M_term) * α ^ n := hosc_pow
        _ ≤ (H₀ * (p₀ : ℝ) * M_term) *
              (Real.exp (ν * ((d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ))) * Real.exp (-ν * d)) :=
            mul_le_mul_of_nonneg_left harith.2.2.2 (by positivity)
        _ = (H₀ * (p₀ : ℝ) * M_term * Real.exp (ν * ((d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ)))) *
              Real.exp (-ν * d) := by ring
    -- Step 1C: `#82` rare-event-free extremal-assignment bound at `B_fin`
    refine ⟨hosc_pow, hosc_exp, fun i => ?_⟩
    have h82 := (finite_ising_lipschitz_pin_osc_and_config_bayes_proof
      M B_fin Ext (fun _ => 0) (fun _ => 0) (fun _ _ => le_rfl)
      (fun _ _ _ => by simp)).2.2.2.1 i e
    exact ⟨le_trans h82 hosc_pow, le_trans h82 hosc_exp⟩
  · -- Clause 2A: Depth-`n` stopping arithmetic
    intro ρ ν α d s d_shift hρ0 hρq hs hν0 hα0 hα_le hd
    exact depth_stop_arithmetic hρ0 hρq hs hν0 hα0 hα_le hd
  · -- Clause 2B: Finite-tree strict-slack exhaustion
    intro T ι_ev _ a_seq a_lim α ha_conv hslack P_seq P_lim hP_conv
    have hnode : ∀ t : T, ∃ Nt : ℕ, ∀ n : ℕ, Nt ≤ n → a_seq n t ≤ α := by
      intro t
      have hε : 0 < α - a_lim t := sub_pos.mpr (hslack t)
      obtain ⟨Nt, hNt⟩ := Metric.tendsto_atTop.mp (ha_conv t) (α - a_lim t) hε
      refine ⟨Nt, fun n hn => ?_⟩
      have hd := hNt n hn
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).2]
    choose Nt hNt using hnode
    let N_tree : ℕ := Finset.univ.sup Nt
    refine ⟨N_tree, fun n hn t => hNt t n (le_trans (Finset.le_sup (Finset.mem_univ t)) hn),
      fun e => (hP_conv e).comp (Filter.tendsto_add_atTop_nat N_tree)⟩
  · -- Clause 3: Concrete finite-Ising observable enlargement & FKG covariance recurrence
    intro V _ _ M p₂ B₀ E Ext V_pat C_cube Z e C_L H K_loc J M_sup
      hCL hH_nn hHp2 hMsup_nn hZ_mono hZ_supp hVsub hVdisj hExt_V hExt_E hV_E hExt_sep
      hcap hC_bd hpin_step
    have h83 := finite_ising_two_shell_patch_contraction_and_enlargement_proof.2.2.1
      M E Ext V_pat C_cube hVsub hVdisj hExt_V hExt_E hV_E hExt_sep Z hZ_mono hZ_supp H hH_nn hcap
    have hE_le : M.pinOsc Z E ≤ C_L * M_sup := by
      have hsum : (∑ j : Fin p₂, M.pinOsc Z (C_cube j)) ≤ (p₂ : ℝ) * M_sup := by
        calc ∑ j : Fin p₂, M.pinOsc Z (C_cube j)
            ≤ ∑ _j : Fin p₂, M_sup := Finset.sum_le_sum fun j _ => hC_bd j
          _ = (p₂ : ℝ) * M_sup := by simp
      calc M.pinOsc Z E
          ≤ H * ∑ j : Fin p₂, M.pinOsc Z (C_cube j) := h83
        _ ≤ H * ((p₂ : ℝ) * M_sup) := mul_le_mul_of_nonneg_left hsum hH_nn
        _ = (H * (p₂ : ℝ)) * M_sup := by ring
        _ ≤ C_L * M_sup := mul_le_mul_of_nonneg_right hHp2 hMsup_nn
    have hpin_rec : M.pinOsc Z B₀ ≤ (1 / 4 : ℝ) * M_sup + K_loc * J := by
      have hmul : (1 / (4 * C_L)) * M.pinOsc Z E ≤ (1 / 4 : ℝ) * M_sup := by
        calc (1 / (4 * C_L)) * M.pinOsc Z E
            ≤ (1 / (4 * C_L)) * (C_L * M_sup) := mul_le_mul_of_nonneg_left hE_le (by positivity)
          _ = (1 / 4 : ℝ) * M_sup := by field_simp [hCL.ne']
      linarith
    have hfkg := fkg_cov_W_bounds_local M B₀ e Z hZ_mono
    exact ⟨hfkg.1, hfkg.2, hpin_rec, le_trans hfkg.2 hpin_rec⟩

end IsingStableParticles.Proofs
