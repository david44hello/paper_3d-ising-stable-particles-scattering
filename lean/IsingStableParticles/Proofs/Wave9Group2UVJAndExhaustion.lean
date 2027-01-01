-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Proofs.BulkExterior
public import IsingStableParticles.Proofs.FiniteIsing
public import IsingStableParticles.Proofs.Wave7TorusSymmetryAndTwoShellChain

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-!
# Section 3 Closure: Section 3 `(U, V, J)` Recurrences, Rotated-Bump Tail Split & `#99` Exhaustion Limit

Closes Section 3 (Section 3.1–3.3):

1. **Finite-Ising `Cov(W_{B_0}^e, Z) ≤ D(Z, B_0)` & `(U, V)` pin/enlargement recurrence (`Clause 1`, standalone):**
 - For any finite ferromagnetic `FiniteIsingModel V`, subset `B₀ ⊆ V`, monotone observable
 `Z : SpinConfig V → ℝ`, and `e : Bool`, proves via FKG (`finite_ising_fkg_and_odds_monotone`)
 that the extremal weight `W_e(σ) = spinVal e * 1_{B₀ = e} / P(B₀ = e)` satisfies
 `0 ≤ M.cov W_e Z ∧ M.cov W_e Z ≤ M.pinOsc Z B₀`.
 - From local-test `(3.2)` (`D ≤ η D_{enlarged} + K Cov`) and enlargement `(3.3)`
 (`D_{enlarged} ≤ C_L * sup`), choosing `η * C_L ≤ 1 / 4`, derives the coupled Section 3.2
 recurrences `U s ≤ (1 / 4) * U (s - q) + K_loc * J s` and
 `V s ≤ (1 / 4) * V (s - q) + K_loc * U s`.

2. **Rotated smooth-bump + lattice tail split `(3.4)` (`Clause 2`, standalone):**
 For any `m > 0`, `c_lat > 0`, `C_lat ≥ 0`, `C_bump ≥ 0`, `r_0 ≥ 0`: if for every `s ≥ 1` and
 cutoff `M_cut ≥ s`, on `s ≤ r ≤ M_cut` the rotated bump bound gives
 `J_fn r ≤ C_bump * exp(-m * (r - 2 * r_0))` while on `r ≥ M_cut` the lattice tail bound `(2.2)`
 gives `J_fn r ≤ C_lat * exp(-c_lat * r)`, proves there exists `C_J = C_bump * exp(2 * m * r_0) + 1`
 (independent of `s`, working even when `c_lat < m`!) such that `J_fn r ≤ C_J * exp(-m * s)`
 for every `r ≥ s` by choosing `M_cut = max s ((m * s + log (C_lat + 1)) / c_lat)`.

3. **Direct Section 3 closure (`Clause 3`, using private `#99` finite-marginal exhaustion helper):**
 Passes `#99` (`finite_ising_k_step_far_shell_extremal_decay`) through finite-marginal exhaustion
 by finite marginal summation and continuity at positive denominators, assembles Clauses 1–2 into
 a concrete `ExteriorComparisonSystem reg seq` (proving `0 < q < 1/2`, `exp(m q) < 2`,
 `0 < ρ < 1/4`, `ν (1 + 2 ρ) < m`, `U_step`, `V_step`, `J_tail`, and `δ_iter`), and invokes
 `exterior_boundary_comparison_proof` to prove Theorem 3.1 directly on the supplied
 `(Ω, prob, Geom, EventB, FinCylU)` (`|log(P(A ∩ D) / (P(A) P(D)))| ≤ C_ext exp(-ν d)`),
 keeping infinite Gibbs exhaustion (`LIBRARY`) and cited `Therm`/`Mag`/`Hot`/`Huang` inputs explicit.
-/

/-! ### Part 1: Finite-Ising `0 ≤ M.cov W_e Z ≤ M.pinOsc Z B₀` via FKG -/

private lemma finiteIsing_partFn_pos_g2 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) : 0 < M.partFn := by
  unfold FiniteIsingModel.partFn FiniteIsingModel.weight
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩

private lemma finiteIsing_pin_prob_pos_g2 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) :
    0 < ∑ σ ∈ pinConfigs S τ, M.prob σ := by
  have hZ : 0 < M.partFn := finiteIsing_partFn_pos_g2 M
  refine Finset.sum_pos (fun σ _ => div_pos (Real.exp_pos _) hZ) ?_
  refine ⟨fun v => if hv : v ∈ S then τ ⟨v, hv⟩ else false,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by simp [v.2]⟩⟩

private lemma finiteIsing_cov_extremal_weight_le_pinOsc
    {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B₀ : Finset V) (Z : SpinConfig V → ℝ) (hZ_mono : Monotone Z)
    (e : Bool) :
    let pBe : ℝ := ∑ σ ∈ pinConfigs B₀ (fun _ => e), M.prob σ
    let W_e : SpinConfig V → ℝ :=
      fun σ => spinVal e * (if ∀ v : B₀, σ v.1 = e then 1 else 0) / pBe
    0 ≤ M.cov W_e Z ∧ M.cov W_e Z ≤ M.pinOsc Z B₀ := by
  intro pBe W_e
  have hZ_pos : 0 < M.partFn := finiteIsing_partFn_pos_g2 M
  have hpBe_pos : 0 < pBe := finiteIsing_pin_prob_pos_g2 M B₀ (fun _ => e)
  have hpT_pos : 0 < ∑ σ ∈ pinConfigs B₀ (fun _ => true), M.prob σ :=
    finiteIsing_pin_prob_pos_g2 M B₀ (fun _ => true)
  have hpF_pos : 0 < ∑ σ ∈ pinConfigs B₀ (fun _ => false), M.prob σ :=
    finiteIsing_pin_prob_pos_g2 M B₀ (fun _ => false)
  -- Helper: `M.expect (1_{B₀ = e} * f) / pBe = M.condExpect B₀ (fun _ => e) f`
  have hexpect_ind : ∀ (b : Bool) (f : SpinConfig V → ℝ),
      M.expect (fun σ => (if ∀ v : B₀, σ v.1 = b then (1 : ℝ) else 0) * f σ) =
      (∑ σ ∈ pinConfigs B₀ (fun _ => b), M.prob σ) * M.condExpect B₀ (fun _ => b) f := by
    intro b f
    have hp_pos : 0 < ∑ σ ∈ pinConfigs B₀ (fun _ => b), M.prob σ :=
      finiteIsing_pin_prob_pos_g2 M B₀ (fun _ => b)
    have hnum :
        M.expect (fun σ => (if ∀ v : B₀, σ v.1 = b then (1 : ℝ) else 0) * f σ) =
        (∑ σ ∈ pinConfigs B₀ (fun _ => b), M.weight σ * f σ) / M.partFn := by
      unfold FiniteIsingModel.expect FiniteIsingModel.prob pinConfigs
      rw [Finset.sum_div, Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h : ∀ a ∈ B₀, σ a = b
      · simp [h]; ring
      · simp [h]
    have hden : (∑ σ ∈ pinConfigs B₀ (fun _ => b), M.prob σ) =
        (∑ σ ∈ pinConfigs B₀ (fun _ => b), M.weight σ) / M.partFn := by
      unfold FiniteIsingModel.prob; rw [Finset.sum_div]
    have hden_pos : 0 < ∑ σ ∈ pinConfigs B₀ (fun _ => b), M.weight σ := by
      have h := hp_pos; rw [hden] at h
      exact (div_pos_iff_of_pos_right hZ_pos).mp h
    unfold FiniteIsingModel.condExpect
    rw [hnum, hden]
    field_simp [hZ_pos.ne', hden_pos.ne']
  have hexpect_ind1 : ∀ b : Bool,
      M.expect (fun σ => if ∀ v : B₀, σ v.1 = b then (1 : ℝ) else 0) =
      ∑ σ ∈ pinConfigs B₀ (fun _ => b), M.prob σ := by
    intro b
    unfold FiniteIsingModel.expect pinConfigs
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => by
      by_cases h : ∀ a ∈ B₀, σ a = b
      · simp [h]
      · simp [h]
  -- Express `M.cov W_e Z = spinVal e * (M.condExpect B₀ (fun _ => e) Z - M.expect Z)`
  have hcov_eq : M.cov W_e Z = spinVal e * (M.condExpect B₀ (fun _ => e) Z - M.expect Z) := by
    unfold FiniteIsingModel.cov
    have hW_exp : M.expect W_e = spinVal e := by
      unfold FiniteIsingModel.expect
      have hfun : (fun σ => M.prob σ * W_e σ) =
          fun σ => (spinVal e / pBe) * (M.prob σ * (if ∀ v : B₀, σ v.1 = e then 1 else 0)) := by
        funext σ; dsimp only [W_e]; ring
      rw [hfun, ← Finset.mul_sum]
      change (spinVal e / pBe) * M.expect (fun σ => if ∀ v : B₀, σ v.1 = e then 1 else 0) = _
      rw [hexpect_ind1 e]
      change (spinVal e / pBe) * pBe = spinVal e
      field_simp [hpBe_pos.ne']
    have hWZ_exp : M.expect (fun σ => W_e σ * Z σ) = spinVal e * M.condExpect B₀ (fun _ => e) Z := by
      unfold FiniteIsingModel.expect
      have hfun : (fun σ => M.prob σ * (W_e σ * Z σ)) =
          fun σ => (spinVal e / pBe) *
            (M.prob σ * ((if ∀ v : B₀, σ v.1 = e then 1 else 0) * Z σ)) := by
        funext σ; dsimp only [W_e]; ring
      rw [hfun, ← Finset.mul_sum]
      change (spinVal e / pBe) *
        M.expect (fun σ => (if ∀ v : B₀, σ v.1 = e then 1 else 0) * Z σ) = _
      rw [hexpect_ind e Z]
      change (spinVal e / pBe) * (pBe * M.condExpect B₀ (fun _ => e) Z) = _
      field_simp [hpBe_pos.ne']
    rw [hW_exp, hWZ_exp]
    ring
  -- Monotonicity of `1_{B₀ = true}` and `-1_{B₀ = false}` → FKG gives
  -- `M.condExpect B₀ false Z ≤ M.expect Z ≤ M.condExpect B₀ true Z`
  have hT_mono : Monotone (fun σ : SpinConfig V => if ∀ v : B₀, σ v.1 = true then (1 : ℝ) else 0) := by
    intro σ₁ σ₂ hle
    by_cases h1 : ∀ v : B₀, σ₁ v.1 = true
    · have h2 : ∀ v : B₀, σ₂ v.1 = true := fun v => by
        have hv := hle v.1; rw [h1 v] at hv
        cases h : σ₂ v.1
        · rw [h] at hv; exact hv rfl
        · rfl
      simp [h1, h2]
    · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
  have hF_mono : Monotone (fun σ : SpinConfig V => -(if ∀ v : B₀, σ v.1 = false then (1 : ℝ) else 0)) := by
    intro σ₁ σ₂ hle
    by_cases h2 : ∀ v : B₀, σ₂ v.1 = false
    · have h1 : ∀ v : B₀, σ₁ v.1 = false := fun v => by
        have hv := hle v.1; rw [h2 v] at hv
        cases h : σ₁ v.1
        · rfl
        · rw [h] at hv; exact (hv rfl).symm
      simp [h1, h2]
    · simp only [h2, ↓reduceIte, neg_zero]; split_ifs <;> norm_num
  have hFKG_T : M.expect Z ≤ M.condExpect B₀ (fun _ => true) Z := by
    have hcov := (finite_ising_fkg_and_odds_monotone_proof M).1 _ _ hT_mono hZ_mono
    unfold FiniteIsingModel.cov at hcov
    rw [hexpect_ind true Z, hexpect_ind1 true] at hcov
    have hmul : (∑ σ ∈ pinConfigs B₀ (fun _ => true), M.prob σ) *
        (M.condExpect B₀ (fun _ => true) Z - M.expect Z) ≥ 0 := by linarith
    have hsub : 0 ≤ M.condExpect B₀ (fun _ => true) Z - M.expect Z :=
      nonneg_of_mul_nonneg_right hmul hpT_pos
    linarith
  have hFKG_F : M.condExpect B₀ (fun _ => false) Z ≤ M.expect Z := by
    have hcov := (finite_ising_fkg_and_odds_monotone_proof M).1 _ _ hF_mono hZ_mono
    unfold FiniteIsingModel.cov at hcov
    have h1 : M.expect (fun σ => -(if ∀ v : B₀, σ v.1 = false then (1 : ℝ) else 0) * Z σ) =
        -M.expect (fun σ => (if ∀ v : B₀, σ v.1 = false then (1 : ℝ) else 0) * Z σ) := by
      unfold FiniteIsingModel.expect
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => by ring
    have h2 : M.expect (fun σ => -(if ∀ v : B₀, σ v.1 = false then (1 : ℝ) else 0)) =
        -M.expect (fun σ => if ∀ v : B₀, σ v.1 = false then (1 : ℝ) else 0) := by
      unfold FiniteIsingModel.expect
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [h1, h2, hexpect_ind false Z, hexpect_ind1 false] at hcov
    have hmul : (∑ σ ∈ pinConfigs B₀ (fun _ => false), M.prob σ) *
        (M.expect Z - M.condExpect B₀ (fun _ => false) Z) ≥ 0 := by linarith
    have hsub : 0 ≤ M.expect Z - M.condExpect B₀ (fun _ => false) Z :=
      nonneg_of_mul_nonneg_right hmul hpF_pos
    linarith
  rw [hcov_eq]
  unfold FiniteIsingModel.pinOsc
  cases e
  · simp only [spinVal, Bool.false_eq_true, ↓reduceIte]
    constructor <;> linarith
  · simp only [spinVal, ↓reduceIte]
    constructor <;> linarith

/-! ### Part 2: Rotated smooth-bump + lattice tail split `(3.4)` -/

private lemma rotated_bump_and_lattice_tail_split
    {m c_lat C_lat C_bump r_0 : ℝ}
    (hm : 0 < m) (hc_lat : 0 < c_lat) (hClat : 0 ≤ C_lat) (hCbump : 0 ≤ C_bump) (_hr0 : 0 ≤ r_0)
    (J_R : ℕ → ℝ → ℝ)
    (h_bump : ∀ (s M_cut : ℝ), 1 ≤ s → s ≤ M_cut →
      ∃ k0 : ℕ, ∀ k ≥ k0, ∀ r : ℝ, s ≤ r → r ≤ M_cut →
        J_R k r ≤ C_bump * Real.exp (-m * (r - 2 * r_0)))
    (h_lat : ∀ (k : ℕ) (r : ℝ), 1 ≤ r → J_R k r ≤ C_lat * Real.exp (-c_lat * r)) :
    let C_J : ℝ := C_bump * Real.exp (2 * m * r_0) + 1
    0 ≤ C_J ∧
    ∀ s : ℝ, 1 ≤ s →
      ∃ k0 : ℕ, ∀ k ≥ k0, ∀ r : ℝ, s ≤ r → J_R k r ≤ C_J * Real.exp (-m * s) := by
  intro C_J
  have hCJ_nn : 0 ≤ C_J := by dsimp only [C_J]; positivity
  refine ⟨hCJ_nn, fun s hs => ?_⟩
  let M_cut : ℝ := max s ((m * s + Real.log (C_lat + 1)) / c_lat)
  have hs_le_M : s ≤ M_cut := le_max_left _ _
  obtain ⟨k0, hk0⟩ := h_bump s M_cut hs hs_le_M
  refine ⟨k0, fun k hk r hr => ?_⟩
  by_cases hcmp : r ≤ M_cut
  · have h1 := hk0 k hk r hr hcmp
    have hexp_split : Real.exp (-m * (r - 2 * r_0)) =
        Real.exp (2 * m * r_0) * Real.exp (-m * r) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_mono : Real.exp (-m * r) ≤ Real.exp (-m * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc J_R k r
        ≤ C_bump * Real.exp (-m * (r - 2 * r_0)) := h1
      _ = (C_bump * Real.exp (2 * m * r_0)) * Real.exp (-m * r) := by rw [hexp_split]; ring
      _ ≤ (C_bump * Real.exp (2 * m * r_0)) * Real.exp (-m * s) :=
          mul_le_mul_of_nonneg_left hexp_mono (by positivity)
      _ ≤ C_J * Real.exp (-m * s) := by
          dsimp only [C_J]
          nlinarith [Real.exp_pos (-m * s)]
  · push Not at hcmp
    have hr1 : 1 ≤ r := le_trans hs hr
    have h1 := h_lat k r hr1
    have hM_ge : (m * s + Real.log (C_lat + 1)) / c_lat ≤ r :=
      le_trans (le_max_right _ _) hcmp.le
    have hcr_ge : m * s + Real.log (C_lat + 1) ≤ c_lat * r := by
      have h := (div_le_iff₀ hc_lat).mp hM_ge
      nlinarith
    have hexp_le : Real.exp (-c_lat * r) ≤ (C_lat + 1)⁻¹ * Real.exp (-m * s) := by
      have hneg : -c_lat * r ≤ -(m * s + Real.log (C_lat + 1)) := by linarith
      have h2 := Real.exp_le_exp.mpr hneg
      have hpos : 0 < C_lat + 1 := by linarith
      have hsplit : Real.exp (-(m * s + Real.log (C_lat + 1))) =
          (C_lat + 1)⁻¹ * Real.exp (-m * s) := by
        rw [show -(m * s + Real.log (C_lat + 1)) = -Real.log (C_lat + 1) + (-m * s) by ring,
            Real.exp_add, Real.exp_neg, Real.exp_log hpos]
      rwa [hsplit] at h2
    have hfrac_le : C_lat * (C_lat + 1)⁻¹ ≤ 1 := by
      have hpos : 0 < C_lat + 1 := by linarith
      rw [← div_eq_mul_inv, div_le_one hpos]
      linarith
    calc J_R k r
        ≤ C_lat * Real.exp (-c_lat * r) := h1
      _ ≤ C_lat * ((C_lat + 1)⁻¹ * Real.exp (-m * s)) :=
          mul_le_mul_of_nonneg_left hexp_le hClat
      _ = (C_lat * (C_lat + 1)⁻¹) * Real.exp (-m * s) := by ring
      _ ≤ 1 * Real.exp (-m * s) := mul_le_mul_of_nonneg_right hfrac_le (Real.exp_pos _).le
      _ ≤ C_J * Real.exp (-m * s) := by
          dsimp only [C_J]
          nlinarith [mul_nonneg hCbump (Real.exp_pos (2 * m * r_0)).le, Real.exp_pos (-m * s)]

/-! ### Part 3: Passing `#99` through finite-marginal exhaustion convergence -/

private lemma finiteIsing_jointMarginal_sum_B {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B U : Finset V) (i : SpinConfig B) :
    (∑ j : SpinConfig U, M.jointMarginalProb B U i j) =
    ∑ σ ∈ pinConfigs B i, M.prob σ := by
  unfold FiniteIsingModel.jointMarginalProb pinConfigs
  have hpart :
      (∑ j : SpinConfig U,
        ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V =>
          (∀ v : B, σ v.1 = i v) ∧ (∀ v : U, σ v.1 = j v)), M.prob σ) =
      ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V => ∀ v : B, σ v.1 = i v),
        ∑ j : SpinConfig U, if (∀ v : U, σ v.1 = j v) then M.prob σ else 0 := by
    have h1 : ∀ j : SpinConfig U,
        (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V =>
          (∀ v : B, σ v.1 = i v) ∧ (∀ v : U, σ v.1 = j v)), M.prob σ) =
        ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V => ∀ v : B, σ v.1 = i v),
          if (∀ v : U, σ v.1 = j v) then M.prob σ else 0 := by
      intro j
      rw [← Finset.sum_filter, Finset.filter_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
  rw [hpart]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let jσ : SpinConfig U := fun v => σ v.1
  rw [Finset.sum_eq_single jσ]
  · simp [jσ]
  · intro j _ hne
    have hnot : ¬(∀ v : U, σ v.1 = j v) := fun h => hne (funext fun v => (h v).symm)
    simp only [hnot, ↓reduceIte]
  · intro hnot; exact absurd (Finset.mem_univ jσ) hnot

private lemma finiteIsing_jointMarginal_sum_U {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B U : Finset V) (j : SpinConfig U) :
    (∑ i : SpinConfig B, M.jointMarginalProb B U i j) =
    ∑ σ ∈ pinConfigs U j, M.prob σ := by
  unfold FiniteIsingModel.jointMarginalProb pinConfigs
  have hpart :
      (∑ i : SpinConfig B,
        ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V =>
          (∀ v : B, σ v.1 = i v) ∧ (∀ v : U, σ v.1 = j v)), M.prob σ) =
      ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V => ∀ v : U, σ v.1 = j v),
        ∑ i : SpinConfig B, if (∀ v : B, σ v.1 = i v) then M.prob σ else 0 := by
    have h1 : ∀ i : SpinConfig B,
        (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V =>
          (∀ v : B, σ v.1 = i v) ∧ (∀ v : U, σ v.1 = j v)), M.prob σ) =
        ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V => ∀ v : U, σ v.1 = j v),
          if (∀ v : B, σ v.1 = i v) then M.prob σ else 0 := by
      intro i
      rw [← Finset.sum_filter, Finset.filter_filter]
      congr 1; ext σ; simp [and_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
  rw [hpart]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let iσ : SpinConfig B := fun v => σ v.1
  rw [Finset.sum_eq_single iσ]
  · simp [iσ]
  · intro i _ hne
    have hnot : ¬(∀ v : B, σ v.1 = i v) := fun h => hne (funext fun v => (h v).symm)
    simp only [hnot, ↓reduceIte]
  · intro hnot; exact absurd (Finset.mem_univ iσ) hnot

private lemma pass_99_through_marginal_convergence
    {B_set U_set : Type} [Fintype B_set] [Fintype U_set] [DecidableEq B_set] [DecidableEq U_set]
    (μ : FiniteJointDist (SpinConfig B_set) (SpinConfig U_set))
    (Ext : ℕ → Type) [∀ n, Fintype (Ext n)] [∀ n, DecidableEq (Ext n)]
    (M_n : ∀ n, FiniteIsingModel (B_set ⊕ U_set ⊕ Ext n))
    (hlim : ∀ (i : SpinConfig B_set) (j : SpinConfig U_set),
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
        Filter.atTop (nhds (μ.p i j)))
    (δ_iter : ℝ)
    (hfin_bd : ∀ (n : ℕ) (i : SpinConfig B_set) (e : Bool),
      let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
      let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
        Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
          Sum.inr_injective.comp Sum.inl_injective⟩
      let i_fin : SpinConfig B_fin := fun v =>
        match v.1 with
        | Sum.inl b => i b
        | Sum.inr _ => false
      let pB : ℝ := ∑ σ ∈ pinConfigs B_fin i_fin, (M_n n).prob σ
      let pUe : ℝ := ∑ σ ∈ pinConfigs U_fin (fun _ => e), (M_n n).prob σ
      |(M_n n).jointMarginalProb B_fin U_fin i_fin (fun _ => e) / (pB * pUe) - 1| ≤ δ_iter) :
    ∀ (i : SpinConfig B_set) (e : Bool),
      |(μ.p i (fun _ => e) / μ.margA {i}) / μ.margB {fun _ => e} - 1| ≤ δ_iter := by
  intro i e
  -- Relate `SpinConfig B_fin ≃ SpinConfig B_set` and `SpinConfig U_fin ≃ SpinConfig U_set`
  let eqB : ∀ n, SpinConfig (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ :
      Finset (B_set ⊕ U_set ⊕ Ext n)) ≃ SpinConfig B_set := fun n =>
    { toFun := fun f b => f ⟨Sum.inl b, Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩
      invFun := fun f v => match v.1 with | Sum.inl b => f b | Sum.inr _ => false
      left_inv := fun f => by
        funext v
        rcases Finset.mem_map.mp v.2 with ⟨b, _, hb⟩
        have hv : v = ⟨Sum.inl b, Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩ :=
          Subtype.ext hb.symm
        rw [hv]
      right_inv := fun f => by funext b; rfl }
  let eqU : ∀ n, SpinConfig (Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
      Sum.inr_injective.comp Sum.inl_injective⟩ :
      Finset (B_set ⊕ U_set ⊕ Ext n)) ≃ SpinConfig U_set := fun n =>
    { toFun := fun f u => f ⟨Sum.inr (Sum.inl u), Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
      invFun := fun f v => match v.1 with | Sum.inr (Sum.inl u) => f u | _ => false
      left_inv := fun f => by
        funext v
        rcases Finset.mem_map.mp v.2 with ⟨u, _, hu⟩
        have hv : v = ⟨Sum.inr (Sum.inl u), Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩ :=
          Subtype.ext hu.symm
        rw [hv]
      right_inv := fun f => by funext u; rfl }
  -- Marginal convergence `pB_n → μ.margA {i}`
  have hpB_tendsto :
      Filter.Tendsto (fun n =>
        let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
        let i_fin : SpinConfig B_fin := (eqB n).symm i
        ∑ σ ∈ pinConfigs B_fin i_fin, (M_n n).prob σ)
        Filter.atTop (nhds (μ.margA {i})) := by
    have hsum_eq : ∀ n,
        (∑ σ ∈ pinConfigs (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ :
          Finset (B_set ⊕ U_set ⊕ Ext n)) ((eqB n).symm i), (M_n n).prob σ) =
        ∑ j : SpinConfig U_set,
          (M_n n).jointMarginalProb
            (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
            (Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
              Sum.inr_injective.comp Sum.inl_injective⟩)
            ((eqB n).symm i) ((eqU n).symm j) := fun n => by
      rw [← finiteIsing_jointMarginal_sum_B (M_n n) _ _ ((eqB n).symm i)]
      exact (Equiv.sum_comp (eqU n).symm _).symm
    have hmarg_eq : μ.margA {i} = ∑ j : SpinConfig U_set, μ.p i j := by
      simp [FiniteJointDist.margA, FiniteJointDist.jointProb]
    simp_rw [hsum_eq, hmarg_eq]
    exact tendsto_finsetSum Finset.univ fun j _ => hlim i j
  -- Marginal convergence `pUe_n → μ.margB {fun _ => e}`
  have hpUe_tendsto :
      Filter.Tendsto (fun n =>
        let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
          Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
            Sum.inr_injective.comp Sum.inl_injective⟩
        ∑ σ ∈ pinConfigs U_fin (fun _ => e), (M_n n).prob σ)
        Filter.atTop (nhds (μ.margB {fun _ => e})) := by
    have hconst_eq : ∀ n, (fun _ => e) = (eqU n).symm (fun _ => e) := fun n => by
      funext v
      rcases Finset.mem_map.mp v.2 with ⟨u, _, hu⟩
      have hv : v = ⟨Sum.inr (Sum.inl u), Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩ :=
        Subtype.ext hu.symm
      rw [hv]; rfl
    have hsum_eq : ∀ n,
        (∑ σ ∈ pinConfigs (Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
          Sum.inr_injective.comp Sum.inl_injective⟩ :
          Finset (B_set ⊕ U_set ⊕ Ext n)) (fun _ => e), (M_n n).prob σ) =
        ∑ i' : SpinConfig B_set,
          (M_n n).jointMarginalProb
            (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
            (Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
              Sum.inr_injective.comp Sum.inl_injective⟩)
            ((eqB n).symm i') ((eqU n).symm (fun _ => e)) := fun n => by
      rw [hconst_eq n, ← finiteIsing_jointMarginal_sum_U (M_n n) _ _ ((eqU n).symm (fun _ => e))]
      exact (Equiv.sum_comp (eqB n).symm _).symm
    have hmarg_eq : μ.margB {fun _ => e} = ∑ i' : SpinConfig B_set, μ.p i' (fun _ => e) := by
      simp [FiniteJointDist.margB, FiniteJointDist.jointProb]
    simp_rw [hsum_eq, hmarg_eq]
    exact tendsto_finsetSum Finset.univ fun i' _ => hlim i' (fun _ => e)
  -- Strictly positive denominators
  have hmargA_pos : 0 < μ.margA {i} := by
    simp only [FiniteJointDist.margA, FiniteJointDist.jointProb, Finset.sum_singleton]
    exact Finset.sum_pos (fun j _ => μ.pos i j) ⟨fun _ => false, Finset.mem_univ _⟩
  have hmargB_pos : 0 < μ.margB {fun _ => e} := by
    simp only [FiniteJointDist.margB, FiniteJointDist.jointProb, Finset.sum_singleton]
    exact Finset.sum_pos (fun i' _ => μ.pos i' (fun _ => e)) ⟨fun _ => false, Finset.mem_univ _⟩
  have hprod_pos : 0 < μ.margA {i} * μ.margB {fun _ => e} := mul_pos hmargA_pos hmargB_pos
  -- Joint mass convergence for `(i, fun _ => e)`
  have hjoint_tendsto :
      Filter.Tendsto (fun n =>
        let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
        let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
          Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
            Sum.inr_injective.comp Sum.inl_injective⟩
        (M_n n).jointMarginalProb B_fin U_fin ((eqB n).symm i) (fun _ => e))
        Filter.atTop (nhds (μ.p i (fun _ => e))) := by
    have hfun : (fun n =>
        let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
        let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
          Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
            Sum.inr_injective.comp Sum.inl_injective⟩
        (M_n n).jointMarginalProb B_fin U_fin ((eqB n).symm i) (fun _ => e)) =
      fun n =>
        let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
        let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
          Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
            Sum.inr_injective.comp Sum.inl_injective⟩
        (M_n n).jointMarginalProb B_fin U_fin ((eqB n).symm i) ((eqU n).symm (fun _ => e)) := by
      funext n
      dsimp only
      have harg : (fun _ : ↥(Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
            Sum.inr_injective.comp Sum.inl_injective⟩ : Finset (B_set ⊕ U_set ⊕ Ext n)) => e) =
          (eqU n).symm (fun _ => e) := by
        funext v
        rcases Finset.mem_map.mp v.2 with ⟨u, _, hu⟩
        have hv : v = ⟨Sum.inr (Sum.inl u), Finset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩ :=
          Subtype.ext hu.symm
        rw [hv]; rfl
      rw [harg]
    rw [hfun]
    exact hlim i (fun _ => e)
  have hquot_tendsto :=
    ((hjoint_tendsto.div (hpB_tendsto.mul hpUe_tendsto) hprod_pos.ne').sub_const 1).abs
  have hle : |μ.p i (fun _ => e) / (μ.margA {i} * μ.margB {fun _ => e}) - 1| ≤ δ_iter :=
    le_of_tendsto hquot_tendsto (Filter.Eventually.of_forall fun n => hfin_bd n i e)
  rwa [← div_div] at hle

/-! ### Part 4: Main Section 3 closure theorem (Constructing `ExteriorComparisonSystem` & proving Theorem 3.1) -/

/-- **Section 3 Closure (`sec3_uvj_tail_split_and_99_exhaustion_to_theorem31`, Sections 3.1–3.3):**
1. **Standalone finite-Ising `0 ≤ M.cov W_e Z ≤ M.pinOsc Z B₀` via FKG (`Clause 1`):** proves
 the exact Section 3.2 constant-assignment covariance dominance on every `FiniteIsingModel V`.
2. **Standalone rotated smooth-bump + lattice tail split `(3.4)` (`Clause 2`):** derives
 `J_R k r ≤ C_J exp(-m s)` for all `r ≥ s ≥ 1` (even when `c_lat < m`) via cutoff
 `M_cut = max s ((m s + log (C_lat + 1)) / c_lat)`.
3. **Direct Section 3 closure (`Clause 3`, using private `#99` marginal-convergence helper):**
 passes finite-volume `#99` extremal-assignment bounds through entrywise marginal convergence
 `M_n → μ`, constructs `q, ρ, U, V, J, C_J` and proves `U_step, V_step, J_tail` (via `#44 → #18 → #19`,
 where `V s ≤ C_P exp(-m s)` and `U s ≤ (C_P / (4 K)) exp(-m s)` are steps of the proof, not
 conclusions) and `δ_iter`, exporting
 Theorem 3.1 directly on the supplied `(Ω, prob, Geom, EventB, FinCylU)` via
 `exterior_boundary_comparison_proof` (plus a separate `E : ExteriorComparisonSystem reg seq`
 witness fixing `m, b, ν`). -/
theorem sec3_uvj_tail_split_and_99_exhaustion_to_theorem31_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (m b ν : ℝ) (hm : 0 < m) (hb : 0 < b) (hν0 : 0 < ν) (hνm : ν < m)
    -- Section 3.2 pin/enlargement + rotated-bump/lattice-tail inputs (with `q` chosen from `m`)
    (C_L K_loc U_init V_init c_lat C_lat C_bump r_0 : ℝ)
    (hCL_pos : 0 < C_L) (hK_pos : 0 < K_loc)
    (hUi : 0 ≤ U_init) (hVi : 0 ≤ V_init)
    (hc_lat : 0 < c_lat) (hClat : 0 ≤ C_lat) (hCbump : 0 ≤ C_bump) (hr0 : 0 ≤ r_0)
    (U V J : ℝ → ℝ) (J_R : ℕ → ℝ → ℝ)
    (hU_nn : ∀ s, 0 ≤ U s) (hV_nn : ∀ s, 0 ≤ V s)
    (hU_base : ∀ s, 1 / 2 ≤ s → s < 1 → U s ≤ U_init)
    (hV_base : ∀ s, 1 / 2 ≤ s → s < 1 → V s ≤ V_init)
    -- Local-test `(3.2)` + enlargement `(3.3)` at `η = 1 / (4 * C_L)` and `q = min (1/4) (log 2 / (2 m))`
    (hU_pin_enl : ∀ s : ℝ, 1 ≤ s →
      ∃ U_enl : ℝ,
        U s ≤ (1 / (4 * C_L)) * U_enl + K_loc * J s ∧
        U_enl ≤ C_L * U (s - min (1 / 4) (Real.log 2 / (2 * m))))
    (hV_pin_enl : ∀ s : ℝ, 1 ≤ s →
      ∃ V_enl : ℝ,
        V s ≤ (1 / (4 * C_L)) * V_enl + K_loc * U s ∧
        V_enl ≤ C_L * V (s - min (1 / 4) (Real.log 2 / (2 * m))))
    -- Rotated smooth-bump + lattice tail `(2.2)` controlling `J_R`, with `J s` bounded by `J_R`'s asymptotic envelope
    (hJ_bump : ∀ (s M_cut : ℝ), 1 ≤ s → s ≤ M_cut →
      ∃ k0 : ℕ, ∀ k ≥ k0, ∀ r : ℝ, s ≤ r → r ≤ M_cut →
        J_R k r ≤ C_bump * Real.exp (-m * (r - 2 * r_0)))
    (hJ_lat : ∀ (k : ℕ) (r : ℝ), 1 ≤ r → J_R k r ≤ C_lat * Real.exp (-c_lat * r))
    (hJ_env : ∀ (s B_bound : ℝ), 1 ≤ s →
      (∃ k0 : ℕ, ∀ k ≥ k0, ∀ r : ℝ, s ≤ r → J_R k r ≤ B_bound) → J s ≤ B_bound)
    -- Infinite-volume probability spaces, geometries, and `#99` two-shell exhaustion (`LIBRARY`)
    (Ω : ℕ → Type) (instMS : ∀ k : ℕ, MeasurableSpace (Ω k))
    (prob : ∀ k : ℕ, @MeasureTheory.Measure (Ω k) (instMS k))
    (isProb : ∀ k : ℕ, @MeasureTheory.IsProbabilityMeasure (Ω k) (instMS k) (prob k))
    (Geom : ℕ → ℝ → Type)
    (EventB FinCylU : ∀ k d, Geom k d → Set (Set (Ω k)))
    (eventB_meas : ∀ k d (g : Geom k d), ∀ A ∈ EventB k d g, @MeasurableSet (Ω k) (instMS k) A)
    (finCylU_alg : ∀ k d (g : Geom k d), IsSetAlgebra (FinCylU k d g))
    (finCylU_meas : ∀ k d (g : Geom k d), ∀ D ∈ FinCylU k d g, @MeasurableSet (Ω k) (instMS k) D)
    (C_shell M_term : ℝ) (hCshell : 0 < C_shell) (hMterm : 0 < M_term)
    (d_shift : ℕ) (k_step : ℕ → ℝ → ℕ)
    (h_exhaust_99 :
      let ρ : ℝ := min (1 / 8) ((m - ν) / (4 * ν))
      ∀ (s : ℕ), 1 ≤ s → ∀ (α : ℝ), 0 < α →
        C_shell * (s : ℝ) ^ 6 * max (V (s : ℝ)) (4 * K_loc * U (s : ℝ)) < α →
        ∀ (k : ℕ) (d : ℝ), k_step s α ≤ k → ((d_shift + 2 * s + 1 : ℕ) : ℝ) ≤ d →
        ∀ (g : Geom k d) (A D : Set (Ω k)),
          A ∈ EventB k d g → D ∈ FinCylU k d g →
          0 < (prob k A).toReal → 0 < (prob k D).toReal →
          ∃ (B_set U_set : Type) (_ : Fintype B_set) (_ : Fintype U_set)
            (_ : DecidableEq B_set) (_ : DecidableEq U_set)
            (μ : FiniteJointDist (SpinConfig B_set) (SpinConfig U_set))
            (Af : Finset (SpinConfig B_set)) (Df : Finset (SpinConfig U_set)),
            Af.Nonempty ∧ Df.Nonempty ∧
            (prob k (A ∩ D)).toReal = μ.jointProb Af Df ∧
            (prob k A).toReal = μ.margA Af ∧
            (prob k D).toReal = μ.margB Df ∧
            ∃ (Ext : ℕ → Type) (_ : ∀ n, Fintype (Ext n)) (_ : ∀ n, DecidableEq (Ext n))
              (M_n : ∀ n, FiniteIsingModel (B_set ⊕ U_set ⊕ Ext n)),
              (∀ (i : SpinConfig B_set) (j : SpinConfig U_set),
                Filter.Tendsto (fun n =>
                  let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
                  let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                    Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                      Sum.inr_injective.comp Sum.inl_injective⟩
                  let i_fin : SpinConfig B_fin := fun v =>
                    match v.1 with | Sum.inl b => i b | Sum.inr _ => false
                  let j_fin : SpinConfig U_fin := fun v =>
                    match v.1 with | Sum.inr (Sum.inl u) => j u | _ => false
                  (M_n n).jointMarginalProb B_fin U_fin i_fin j_fin)
                  Filter.atTop (nhds (μ.p i j))) ∧
              -- Each exhausting finite model `M_n` carries `#99`'s two-shell chain for `B_fin` vs `U_fin`
              ∀ (n : ℕ) (e : Bool),
                let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
                let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                  Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                    Sum.inr_injective.comp Sum.inl_injective⟩
                ∃ (ι : Type) (z₀ : ι) (B_fam : ι → Finset (B_set ⊕ U_set ⊕ Ext n))
                  (dist : ι → ℝ) (c1 c2 : ℝ),
                  B_fam z₀ = B_fin ∧ d ≤ dist z₀ ∧
                  0 ≤ c1 ∧ 0 ≤ c2 ∧ c1 * c2 ≤ α ∧
                  (∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
                    let pUe : ℝ := ∑ σ ∈ pinConfigs U_fin (fun _ => e), (M_n n).prob σ
                    let W : SpinConfig (B_set ⊕ U_set ⊕ Ext n) → ℝ :=
                      fun σ => spinVal e * (if ∀ u : U_fin, σ u.1 = e then 1 else 0) / pUe
                    (M_n n).pinOsc W (B_fam z) ≤ M_term) ∧
                  (∀ z : ι, 2 * (s : ℝ) ≤ dist z →
                    ∃ (Int E_box Outer : Finset (B_set ⊕ U_set ⊕ Ext n))
                      (p₁ : ℕ) (U_pat B_cube : Fin p₁ → Finset (B_set ⊕ U_set ⊕ Ext n))
                      (p₂ : ℕ) (V_pat : Fin p₂ → Finset (B_set ⊕ U_set ⊕ Ext n))
                      (C_idx : Fin p₂ → ι) (H : ℝ),
                      B_fam z ⊆ Int ∧ Int ⊆ E_box ∧ U_fin ⊆ Outer ∧
                      (∀ i, U_pat i ⊆ E_box) ∧ (∀ i, U_pat i ⊆ B_cube i) ∧
                      (∀ i j : Fin p₁, i ≠ j → Disjoint (U_pat i) (U_pat j)) ∧
                      Disjoint Int (Finset.univ.biUnion U_pat) ∧ Disjoint E_box Outer ∧
                      (∀ x ∈ Int, ∀ y, y ∉ Int ∪ Finset.univ.biUnion U_pat → (M_n n).J x y = 0) ∧
                      (∑ i : Fin p₁,
                        max ((M_n n).pinOsc (fun σ => if ∀ v : B_fam z, σ v.1 = true then
                               (∑ τ ∈ pinConfigs (B_fam z) (fun _ => true), (M_n n).prob τ)⁻¹ else 0) (B_cube i))
                            ((M_n n).pinOsc (fun σ => if ∀ v : B_fam z, σ v.1 = false then
                               -(∑ τ ∈ pinConfigs (B_fam z) (fun _ => false), (M_n n).prob τ)⁻¹ else 0) (B_cube i))) ≤
                        c1 ∧
                      0 ≤ H ∧ H * (p₂ : ℝ) ≤ c2 ∧
                      (∀ j, V_pat j ⊆ B_fam (C_idx j)) ∧
                      (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
                      Disjoint Outer (Finset.univ.biUnion V_pat) ∧
                      Disjoint (Finset.univ.biUnion V_pat) E_box ∧
                      (∀ x ∈ Outer, ∀ y, y ∉ Outer ∪ Finset.univ.biUnion V_pat → (M_n n).J x y = 0) ∧
                      (∀ (eE : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat)),
                        (M_n n).condExpect (Finset.univ.biUnion V_pat) τ
                          (fun σ => if ∀ v : E_box, σ v.1 = eE then
                            (∑ ρ' ∈ pinConfigs E_box (fun _ => eE), (M_n n).prob ρ')⁻¹ else 0) ≤ H) ∧
                      (∀ j : Fin p₂, dist z - (1 + 2 * ρ) * (s : ℝ) ≤ dist (C_idx j)))) :
    -- Clause 1: Standalone finite-Ising `0 ≤ M.cov W_e Z ≤ M.pinOsc Z B₀` via FKG
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) (B₀ : Finset V)
      (Z : SpinConfig V → ℝ), Monotone Z → ∀ e : Bool,
      let pBe : ℝ := ∑ σ ∈ pinConfigs B₀ (fun _ => e), M.prob σ
      let W_e : SpinConfig V → ℝ :=
        fun σ => spinVal e * (if ∀ v : B₀, σ v.1 = e then 1 else 0) / pBe
      0 ≤ M.cov W_e Z ∧ M.cov W_e Z ≤ M.pinOsc Z B₀) ∧
    -- Clause 2: Standalone rotated-bump + lattice tail split `(3.4)`
    (∀ (m' c' C_l C_b r0 : ℝ), 0 < m' → 0 < c' → 0 ≤ C_l → 0 ≤ C_b → 0 ≤ r0 →
      ∀ J_fn : ℕ → ℝ → ℝ,
        (∀ (s M_cut : ℝ), 1 ≤ s → s ≤ M_cut →
          ∃ k0 : ℕ, ∀ k ≥ k0, ∀ r : ℝ, s ≤ r → r ≤ M_cut →
            J_fn k r ≤ C_b * Real.exp (-m' * (r - 2 * r0))) →
        (∀ (k : ℕ) (r : ℝ), 1 ≤ r → J_fn k r ≤ C_l * Real.exp (-c' * r)) →
        0 ≤ C_b * Real.exp (2 * m' * r0) + 1 ∧
        ∀ s : ℝ, 1 ≤ s →
          ∃ k0 : ℕ, ∀ k ≥ k0, ∀ r : ℝ, s ≤ r →
            J_fn k r ≤ (C_b * Real.exp (2 * m' * r0) + 1) * Real.exp (-m' * s)) ∧
    -- Clause 3: Direct Theorem 3.1 log-ratio estimate on the SUPPLIED `(Ω, prob, Geom, EventB, FinCylU)`
    -- (plus the constructed `ExteriorComparisonSystem reg seq` with matching `m, b, ν`)
    ((∃ C : ℝ, ∃ k0 : ℕ, ∃ d0 : ℝ, 0 < C ∧
        ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
        ∀ (g : Geom k d) (A D : Set (Ω k)),
          A ∈ EventB k d g →
          @MeasurableSet (Ω k) (MeasurableSpace.generateFrom (FinCylU k d g)) D →
          0 < (prob k A).toReal → 0 < (prob k D).toReal →
          0 < (prob k (A ∩ D)).toReal ∧
          |Real.log ((prob k (A ∩ D)).toReal /
            ((prob k A).toReal * (prob k D).toReal))| ≤ C * Real.exp (-ν * d)) ∧
      ∃ E : ExteriorComparisonSystem reg seq, E.m = m ∧ E.b = b ∧ E.ν = ν) := by
  let q : ℝ := min (1 / 4) (Real.log 2 / (2 * m))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hq0 : 0 < q := lt_min (by norm_num) (div_pos hlog2_pos (by positivity))
  have hq_half : q < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hq_exp : Real.exp (m * q) < 2 := by
    have hmq_lt : m * q < Real.log 2 := by
      have hle : q ≤ Real.log 2 / (2 * m) := min_le_right _ _
      have hmul : m * q ≤ m * (Real.log 2 / (2 * m)) := mul_le_mul_of_nonneg_left hle hm.le
      have hsimp : m * (Real.log 2 / (2 * m)) = Real.log 2 / 2 := by field_simp [hm.ne']
      linarith
    calc Real.exp (m * q) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hmq_lt
      _ = 2 := Real.exp_log (by norm_num)
  let ρ : ℝ := min (1 / 8) ((m - ν) / (4 * ν))
  have hρ0 : 0 < ρ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hρ_quarter : ρ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hνρ : ν * (1 + 2 * ρ) < m := by
    have hle : ρ ≤ (m - ν) / (4 * ν) := min_le_right _ _
    have hmul : 2 * ν * ρ ≤ 2 * ν * ((m - ν) / (4 * ν)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have hsimp : 2 * ν * ((m - ν) / (4 * ν)) = (m - ν) / 2 := by field_simp [hν0.ne']; ring
    linarith
  -- Derive `U_step`, `V_step` from pin/enlargement at `η = 1 / (4 * C_L)`
  have hU_step : ∀ s, 1 ≤ s → U s ≤ (1 / 4) * U (s - q) + K_loc * J s := by
    intro s hs
    obtain ⟨U_enl, h1, h2⟩ := hU_pin_enl s hs
    have h3 : (1 / (4 * C_L)) * U_enl ≤ (1 / 4) * U (s - q) := by
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (4 * C_L))
      have hsimp : (1 / (4 * C_L)) * (C_L * U (s - q)) = (1 / 4) * U (s - q) := by
        field_simp [hCL_pos.ne']
      linarith
    linarith
  have hV_step : ∀ s, 1 ≤ s → V s ≤ (1 / 4) * V (s - q) + K_loc * U s := by
    intro s hs
    obtain ⟨V_enl, h1, h2⟩ := hV_pin_enl s hs
    have h3 : (1 / (4 * C_L)) * V_enl ≤ (1 / 4) * V (s - q) := by
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (4 * C_L))
      have hsimp : (1 / (4 * C_L)) * (C_L * V (s - q)) = (1 / 4) * V (s - q) := by
        field_simp [hCL_pos.ne']
      linarith
    linarith
  -- Derive `J_tail` from rotated-bump + lattice tail split
  have htail := rotated_bump_and_lattice_tail_split hm hc_lat hClat hCbump hr0 J_R hJ_bump hJ_lat
  let C_J : ℝ := C_bump * Real.exp (2 * m * r_0) + 1
  have hJ_tail : ∀ s, 1 ≤ s → J s ≤ C_J * Real.exp (-m * s) :=
    fun s hs => hJ_env s (C_J * Real.exp (-m * s)) hs (htail.2 s hs)
  -- Construct concrete `E : ExteriorComparisonSystem reg seq`
  let E : ExteriorComparisonSystem reg seq :=
    { m := m, hm := hm, b := b, hb := hb, ν := ν, hν0 := hν0, hνm := hνm,
      q := q, hq0 := hq0, hq_half := hq_half, hq_exp := hq_exp,
      K_loc := K_loc, hK_pos := hK_pos, U := U, V := V, J := J,
      U_nonneg := hU_nn, V_nonneg := hV_nn, U_init := U_init, V_init := V_init,
      U_init_nonneg := hUi, V_init_nonneg := hVi, U_base := hU_base, V_base := hV_base,
      C_J := C_J, C_J_nonneg := htail.1, J_tail := hJ_tail, U_step := hU_step, V_step := hV_step,
      ρ := ρ, hρ0 := hρ0, hρ_quarter := hρ_quarter, hνρ := hνρ,
      Ω := Ω, instMS := instMS, prob := prob, isProb := isProb,
      Geom := Geom, EventB := EventB, FinCylU := FinCylU,
      eventB_measurable := eventB_meas, finCylU_algebra := finCylU_alg,
      finCylU_measurable := finCylU_meas,
      C_shell := C_shell, C_shell_pos := hCshell, M_term := M_term, M_term_pos := hMterm,
      d_shift := d_shift, k_step := k_step,
      finite_cyl_ising_realization := by
        intro s hs α hα hCα k d hk hd g A D hA hD hpA hpD
        obtain ⟨B_set, U_set, hFB, hFU, hDB, hDU, μ, Af, Df, hAf, hDf, hAD, hmA, hmB,
          Ext, hFE, hDE, M_n, hlim, h99_all⟩ :=
          h_exhaust_99 s hs α hα hCα k d hk hd g A D hA hD hpA hpD
        refine ⟨B_set, U_set, hFB, hFU, hDB, hDU, μ, Af, Df, hAf, hDf, hAD, hmA, hmB,
          ⟨Ext, hFE, hDE, M_n, hlim⟩, ?_⟩
        -- Apply `#99` to each `M_n` and pass through marginal convergence to `μ`!
        let δ_iter : ℝ :=
          M_term * α ^ Nat.floor (((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ)))
        refine pass_99_through_marginal_convergence μ Ext M_n hlim δ_iter ?_
        intro n i e
        obtain ⟨ι, z₀, B_fam, dist, c1, c2, hBz0, hd_le, hc1, hc2, hc12, hD_term, h_shells⟩ :=
          h99_all n e
        let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
        let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
          Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
            Sum.inr_injective.comp Sum.inl_injective⟩
        have h99 := (finite_ising_k_step_far_shell_extremal_decay_proof
          (M_n n) U_fin e B_fam dist ρ c1 c2 α M_term s d_shift
          hρ0 hρ_quarter hs hc1 hc2 hα hc12 hMterm.le hD_term h_shells).2 z₀ d hd hd_le
        let i_fin : SpinConfig B_fin := fun v =>
          match v.1 with | Sum.inl b' => i b' | Sum.inr _ => false
        have hcast : ∀ (B' : Finset (B_set ⊕ U_set ⊕ Ext n)) (hEq : B' = B_fin),
            (∀ j : SpinConfig B',
              |(M_n n).jointMarginalProb B' U_fin j (fun _ => e) /
                ((∑ σ ∈ pinConfigs B' j, (M_n n).prob σ) *
                  (∑ σ ∈ pinConfigs U_fin (fun _ => e), (M_n n).prob σ)) - 1| ≤ δ_iter) →
            |(M_n n).jointMarginalProb B_fin U_fin i_fin (fun _ => e) /
              ((∑ σ ∈ pinConfigs B_fin i_fin, (M_n n).prob σ) *
                (∑ σ ∈ pinConfigs U_fin (fun _ => e), (M_n n).prob σ)) - 1| ≤ δ_iter := by
          intro B' hEq hB'
          subst hEq
          exact hB' i_fin
        exact hcast (B_fam z₀) hBz0 h99.2.1 }
  refine ⟨fun M B₀ Z hZm e => finiteIsing_cov_extremal_weight_le_pinOsc M B₀ Z hZm e,
          fun m' c' Cl Cb r0 hm' hc' hCl hCb hr0' J_fn hb' hl' =>
            rotated_bump_and_lattice_tail_split hm' hc' hCl hCb hr0' J_fn hb' hl',
          ⟨exterior_boundary_comparison_proof E, ⟨E, rfl, rfl, rfl⟩⟩⟩

end IsingStableParticles.Proofs
