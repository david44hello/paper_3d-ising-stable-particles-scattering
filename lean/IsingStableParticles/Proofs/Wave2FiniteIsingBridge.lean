-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs
public import IsingStableParticles.Proofs.BulkExterior
public import IsingStableParticles.Proofs.FiniteIsing
public import IsingStableParticles.Proofs.TorusTransfer
public import IsingStableParticles.Proofs.SpectralApplication

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Part 1: Concrete Finite-Ising Log-Laplace Kernel & Schur Proxy (Section 2.1, Eq. 2.1–2.2) -/

private lemma tiltedFiniteIsing_weight {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f : V → ℝ) (t : ℝ) (σ : SpinConfig V) :
    (tiltedFiniteIsing M f t).weight σ =
      M.weight σ * Real.exp (t * ∑ v : V, f v * spinVal (σ v)) := by
  unfold FiniteIsingModel.weight FiniteIsingModel.hamiltonian tiltedFiniteIsing
  rw [← Real.exp_add]
  congr 1
  have hsum : (∑ i : V, (M.h i + t * f i) * spinVal (σ i)) =
      (∑ i : V, M.h i * spinVal (σ i)) + t * ∑ i : V, f i * spinVal (σ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]; ring

/-- Exact finite-volume cumulant generating function derivatives and BOTH the uncollapsed kernel
proxy (`P242–245`: `(1/2) ∑_{i, j} |f_i| |f_j| K_{ij}` under entrywise covariance domination along
the entire tilted field path `t ∈ [0, 1]`) and the collapsed finite Schur `L²` bound on
`FiniteIsingModel V`. -/
theorem finite_ising_tilt_log_laplace_kernel_and_schur_proof {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f : V → ℝ) (K : V → V → ℝ) (C_cov : ℝ)
    (hK_symm : ∀ i j, K i j = K j i)
    (hK_dom : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : V,
      (tiltedFiniteIsing M f t).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ K i j)
    (hK_row : ∀ i : V, (∑ j : V, K i j) ≤ C_cov) :
    let S_f : SpinConfig V → ℝ := fun σ => ∑ i : V, f i * (spinVal (σ i) - M.expect (fun τ => spinVal (τ i)))
    Real.log (M.expect (fun σ => Real.exp (S_f σ))) ≤
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, |f i| * |f j| * K i j ∧
    Real.log (M.expect (fun σ => Real.exp (S_f σ))) ≤ (C_cov / 2) * ∑ i : V, (f i) ^ 2 ∧
    M.cov S_f S_f ≤ ∑ i : V, ∑ j : V, |f i| * |f j| * K i j ∧
    M.cov S_f S_f ≤ C_cov * ∑ i : V, (f i) ^ 2 := by
  intro S_f
  let X : SpinConfig V → ℝ := fun σ => ∑ i : V, f i * spinVal (σ i)
  let μ0 : ℝ := M.expect X
  have hSf_eq : ∀ σ : SpinConfig V, S_f σ = X σ - μ0 := by
    intro σ
    dsimp [S_f, X, μ0, FiniteIsingModel.expect]
    have hlin : (∑ i : V, f i * (spinVal (σ i) - ∑ τ : SpinConfig V, M.prob τ * spinVal (τ i))) =
        (∑ i : V, f i * spinVal (σ i)) - ∑ i : V, f i * (∑ τ : SpinConfig V, M.prob τ * spinVal (τ i)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hswap : (∑ i : V, f i * ∑ τ : SpinConfig V, M.prob τ * spinVal (τ i)) =
        ∑ τ : SpinConfig V, M.prob τ * ∑ i : V, f i * spinVal (τ i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hlin, hswap]
  have hK_nn : ∀ i j : V, 0 ≤ K i j := by
    intro i j
    have hfkg0 := (finite_ising_fkg_and_odds_monotone_proof (tiltedFiniteIsing M f 0)).1
    have h0 : 0 ≤ (tiltedFiniteIsing M f 0).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) := by
      refine hfkg0 (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ?_ ?_
      · intro σ τ hle; have := hle i
        cases h1 : σ i <;> cases h2 : τ i <;> simp_all [spinVal]
        exact absurd this (by decide : ¬ ((true : Bool) ≤ false))
      · intro σ τ hle; have := hle j
        cases h1 : σ j <;> cases h2 : τ j <;> simp_all [spinVal]
        exact absurd this (by decide : ¬ ((true : Bool) ≤ false))
    exact le_trans h0 (hK_dom 0 ⟨le_rfl, zero_le_one⟩ i j)
  let V_kern : ℝ := ∑ i : V, ∑ j : V, |f i| * |f j| * K i j
  have hVkern_le_schur : V_kern ≤ C_cov * ∑ i : V, (f i) ^ 2 :=
    sec2_schur_variance_bound K f C_cov hK_symm hK_nn hK_row
  -- Helper: variance of `X` in any tilted ferromagnetic model `M_t` is `≤ V_kern`
  have hvar_tilted : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (tiltedFiniteIsing M f t).cov X X ≤ V_kern := by
    intro t ht
    let Mt := tiltedFiniteIsing M f t
    have hC_nn : ∀ i j : V, 0 ≤ Mt.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) := by
      intro i j
      have hfkg := (finite_ising_fkg_and_odds_monotone_proof Mt).1
      refine hfkg (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ?_ ?_
      · intro σ τ hle; have := hle i
        cases h1 : σ i <;> cases h2 : τ i <;> simp_all [spinVal]
        exact absurd this (by decide : ¬ ((true : Bool) ≤ false))
      · intro σ τ hle; have := hle j
        cases h1 : σ j <;> cases h2 : τ j <;> simp_all [spinVal]
        exact absurd this (by decide : ¬ ((true : Bool) ≤ false))
    have hcov_bilin : Mt.cov X X =
        ∑ i : V, ∑ j : V, f i * f j * Mt.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) := by
      unfold FiniteIsingModel.cov FiniteIsingModel.expect
      dsimp [X]
      have h1 : (∑ σ : SpinConfig V, Mt.prob σ * ((∑ i : V, f i * spinVal (σ i)) * (∑ j : V, f j * spinVal (σ j)))) =
          ∑ i : V, ∑ j : V, f i * f j * ∑ σ : SpinConfig V, Mt.prob σ * (spinVal (σ i) * spinVal (σ j)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun σ _ => by ring
      have h2 : (∑ σ : SpinConfig V, Mt.prob σ * ∑ i : V, f i * spinVal (σ i)) =
          ∑ i : V, f i * ∑ σ : SpinConfig V, Mt.prob σ * spinVal (σ i) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
      rw [h1, h2]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hcov_bilin]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hnn := hC_nn i j
    have hle1 : f i * f j ≤ |f i| * |f j| := by rw [← abs_mul]; exact le_abs_self _
    calc f i * f j * Mt.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j))
        ≤ |f i| * |f j| * Mt.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) :=
          mul_le_mul_of_nonneg_right hle1 hnn
      _ ≤ |f i| * |f j| * K i j :=
          mul_le_mul_of_nonneg_left (hK_dom t ht i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  -- Also `M.cov S_f S_f = M.cov X X` (adding a constant leaves covariance invariant)
  have hcov_shift : M.cov S_f S_f = M.cov X X := by
    have hsumP := finiteIsing_sum_prob M
    unfold FiniteIsingModel.cov FiniteIsingModel.expect
    simp_rw [hSf_eq]
    have hE1 : (∑ σ : SpinConfig V, M.prob σ * (X σ - μ0)) = (∑ σ : SpinConfig V, M.prob σ * X σ) - μ0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumP, one_mul]
    have hE2 : (∑ σ : SpinConfig V, M.prob σ * ((X σ - μ0) * (X σ - μ0))) =
        (∑ σ : SpinConfig V, M.prob σ * (X σ * X σ)) - 2 * μ0 * (∑ σ : SpinConfig V, M.prob σ * X σ) + μ0 ^ 2 := by
      have hpt : ∀ σ : SpinConfig V, M.prob σ * ((X σ - μ0) * (X σ - μ0)) =
          M.prob σ * (X σ * X σ) - 2 * μ0 * (M.prob σ * X σ) + M.prob σ * μ0 ^ 2 := fun σ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hsumP, one_mul]
    rw [hE1, hE2]; ring
  have hM0_eq : tiltedFiniteIsing M f 0 = M := by
    cases M; simp [tiltedFiniteIsing]
  have hvar0 : M.cov S_f S_f ≤ V_kern := by
    rw [hcov_shift, ← hM0_eq]
    exact hvar_tilted 0 ⟨le_rfl, zero_le_one⟩
  -- Define `Z(t) = ∑ σ, M.weight σ * exp(t * X σ)` and `g(t) = log (M.expect (fun σ => exp (t * S_f σ)))`
  let Z : ℝ → ℝ := fun t => ∑ σ : SpinConfig V, M.weight σ * Real.exp (t * X σ)
  let Z1 : ℝ → ℝ := fun t => ∑ σ : SpinConfig V, M.weight σ * Real.exp (t * X σ) * X σ
  let Z2 : ℝ → ℝ := fun t => ∑ σ : SpinConfig V, M.weight σ * Real.exp (t * X σ) * (X σ) ^ 2
  have hZ_eq_partFn : ∀ t : ℝ, Z t = (tiltedFiniteIsing M f t).partFn := fun t => by
    dsimp [Z, FiniteIsingModel.partFn]
    refine Finset.sum_congr rfl fun σ _ => (tiltedFiniteIsing_weight M f t σ).symm
  have hZ_pos : ∀ t : ℝ, 0 < Z t := fun t => by
    rw [hZ_eq_partFn t]; exact finiteIsing_partFn_pos _
  have hZ1_eq : ∀ t : ℝ, Z1 t / Z t = (tiltedFiniteIsing M f t).expect X := fun t => by
    rw [hZ_eq_partFn t]
    dsimp [Z1, FiniteIsingModel.expect, FiniteIsingModel.prob]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← tiltedFiniteIsing_weight M f t σ]; ring
  have hZ2_eq : ∀ t : ℝ, Z2 t / Z t = (tiltedFiniteIsing M f t).expect (fun σ => X σ * X σ) := fun t => by
    rw [hZ_eq_partFn t]
    dsimp [Z2, FiniteIsingModel.expect, FiniteIsingModel.prob]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← tiltedFiniteIsing_weight M f t σ]; ring
  have hdZ : ∀ t : ℝ, HasDerivAt Z (Z1 t) t := fun t => by
    have hterm : ∀ σ ∈ (Finset.univ : Finset (SpinConfig V)),
        HasDerivAt (fun s : ℝ => M.weight σ * Real.exp (s * X σ))
          (M.weight σ * Real.exp (t * X σ) * X σ) t := by
      intro σ _
      have h1 : HasDerivAt (fun s : ℝ => s * X σ) (1 * X σ) t := (hasDerivAt_id t).mul_const (X σ)
      have h2 := h1.exp
      have h3 := h2.const_mul (M.weight σ)
      convert h3 using 1; ring
    simpa [Z, Z1] using HasDerivAt.fun_sum hterm
  have hdZ1 : ∀ t : ℝ, HasDerivAt Z1 (Z2 t) t := fun t => by
    have hterm : ∀ σ ∈ (Finset.univ : Finset (SpinConfig V)),
        HasDerivAt (fun s : ℝ => M.weight σ * Real.exp (s * X σ) * X σ)
          (M.weight σ * Real.exp (t * X σ) * (X σ) ^ 2) t := by
      intro σ _
      have h1 : HasDerivAt (fun s : ℝ => s * X σ) (1 * X σ) t := (hasDerivAt_id t).mul_const (X σ)
      have h2 := h1.exp
      have h3 := (h2.const_mul (M.weight σ)).mul_const (X σ)
      convert h3 using 1; ring
    simpa [Z1, Z2] using HasDerivAt.fun_sum hterm
  let g : ℝ → ℝ := fun t => Real.log (Z t / M.partFn) - t * μ0
  let g' : ℝ → ℝ := fun t => Z1 t / Z t - μ0
  let g'' : ℝ → ℝ := fun t => (tiltedFiniteIsing M f t).cov X X
  have hg_eq : ∀ t : ℝ, g t = Real.log (M.expect (fun σ => Real.exp (t * S_f σ))) := by
    intro t
    have hE : M.expect (fun σ => Real.exp (t * S_f σ)) = (Z t / M.partFn) * Real.exp (-t * μ0) := by
      unfold FiniteIsingModel.expect FiniteIsingModel.prob
      dsimp [Z]
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hSf_eq σ, mul_sub, Real.exp_sub]
      have hdiv : Real.exp (t * X σ) / Real.exp (t * μ0) = Real.exp (t * X σ) * Real.exp (-t * μ0) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
      rw [hdiv]; ring
    rw [hE, Real.log_mul (div_pos (hZ_pos t) (finiteIsing_partFn_pos M)).ne' (Real.exp_pos _).ne',
      Real.log_exp]
    dsimp [g]; ring
  have hg0 : g 0 = 0 := by
    rw [hg_eq 0]
    simp [FiniteIsingModel.expect, finiteIsing_sum_prob M]
  have hg'0 : g' 0 = 0 := by
    dsimp [g']
    rw [hZ1_eq 0, hM0_eq]; exact sub_self _
  have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t _
    have hq : HasDerivAt (fun s => Z s / M.partFn) (Z1 t / M.partFn) t := (hdZ t).div_const M.partFn
    have hlog := hq.log (div_pos (hZ_pos t) (finiteIsing_partFn_pos M)).ne'
    have hlin : HasDerivAt (fun s => s * μ0) (1 * μ0) t := (hasDerivAt_id t).mul_const μ0
    have hsub := hlog.sub hlin
    convert hsub using 1
    dsimp [g']
    have hMp : M.partFn ≠ 0 := (finiteIsing_partFn_pos M).ne'
    field_simp [hMp, (hZ_pos t).ne']
  have hd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := by
    intro t _
    have hq := (hdZ1 t).div (hdZ t) (hZ_pos t).ne'
    have hsub := hq.sub (hasDerivAt_const t μ0)
    convert hsub using 1
    dsimp [g'', FiniteIsingModel.cov]
    rw [← hZ1_eq t, ← hZ2_eq t]
    have hZt : Z t ≠ 0 := (hZ_pos t).ne'
    field_simp [hZt]; ring
  have hbound : g 1 ≤ V_kern / 2 :=
    sec2_tilt_log_laplace_bound g g' g'' V_kern hg0 hg'0 hd1 hd2 hvar_tilted
  have h1 := hg_eq 1
  simp only [one_mul] at h1
  refine ⟨by dsimp [V_kern] at hbound; linarith, by linarith, hvar0, le_trans hvar0 hVkern_le_schur⟩

/-! ### Part 2: Additive-Then-Log Patch Revelation (Section 4.2, Eq. 4.2) -/

/-- Section 4.2 Eq. (4.2) additive-then-log patch revelation:
combines `q` additive layer increments `|Δ(a, b)| ≤ δ` per `A`-prefix `a : Fin p` into a single
prefix relative error `|r_a / u_a - 1| ≤ q δ` (requiring `q δ ≤ 1/2`), takes ONE logarithm per
`A`-prefix (`|log(r_a / u_a)| ≤ 2 q δ`), sums the `p` logs to bound the factored extreme-assignment
ratio by `2 p q δ`, and applies `odds_mono_event_log_ratio` to deduce the `16 p q δ` event
log-ratio bound on any `OddsMonotone` `FiniteJointDist ι κ`. -/
theorem sec4_additive_patch_revelation_4_2_proof {ι κ : Type*} [Fintype ι] [Fintype κ]
    [LE ι] [LE κ]
    (μ : FiniteJointDist ι κ) (botI : ι) (botK topK : κ)
    (hbotI : ∀ i : ι, botI ≤ i) (hbotK : ∀ j : κ, botK ≤ j) (htopK : ∀ j : κ, j ≤ topK)
    (hmono : μ.OddsMonotone) (p q : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hqδ : (q : ℝ) * δ ≤ 1 / 2)
    (hfactor : ∀ i : ι,
      (∃ (r_top u_top : Fin p → ℝ) (Δ_top : Fin p → Fin q → ℝ),
        (∀ a, 0 < r_top a) ∧ (∀ a, 0 < u_top a) ∧
        (∏ a : Fin p, r_top a) = μ.p i topK / μ.margA {i} ∧
        (∏ a : Fin p, u_top a) = μ.margB {topK} ∧
        (∀ a, r_top a / u_top a - 1 = ∑ b : Fin q, Δ_top a b) ∧
        (∀ a b, |Δ_top a b| ≤ δ)) ∧
      (∃ (r_bot u_bot : Fin p → ℝ) (Δ_bot : Fin p → Fin q → ℝ),
        (∀ a, 0 < r_bot a) ∧ (∀ a, 0 < u_bot a) ∧
        (∏ a : Fin p, r_bot a) = μ.p i botK / μ.margA {i} ∧
        (∏ a : Fin p, u_bot a) = μ.margB {botK} ∧
        (∀ a, r_bot a / u_bot a - 1 = ∑ b : Fin q, Δ_bot a b) ∧
        (∀ a b, |Δ_bot a b| ≤ δ)))
    (A : Finset ι) (D : Finset κ) (hA : A.Nonempty) (hD : D.Nonempty) :
    |Real.log (μ.jointProb A D / (μ.margA A * μ.margB D))| ≤ 16 * (p : ℝ) * (q : ℝ) * δ := by
  have hlog_one_prefix : ∀ (r u : Fin p → ℝ) (Δ : Fin p → Fin q → ℝ),
      (∀ a, 0 < r a) → (∀ a, 0 < u a) →
      (∀ a, r a / u a - 1 = ∑ b : Fin q, Δ a b) → (∀ a b, |Δ a b| ≤ δ) →
      |Real.log (∏ a : Fin p, r a) - Real.log (∏ a : Fin p, u a)| ≤ 2 * (p : ℝ) * (q : ℝ) * δ := by
    intro r u Δ hr hu hΔ_eq hΔ_bd
    rw [Real.log_prod (fun a _ => (hr a).ne'), Real.log_prod (fun a _ => (hu a).ne'),
      ← Finset.sum_sub_distrib]
    calc |∑ a : Fin p, (Real.log (r a) - Real.log (u a))|
        ≤ ∑ a : Fin p, |Real.log (r a) - Real.log (u a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin p, (2 * (q : ℝ) * δ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← Real.log_div (hr a).ne' (hu a).ne']
          have hrel : |r a / u a - 1| ≤ (q : ℝ) * δ := by
            rw [hΔ_eq a]
            calc |∑ b : Fin q, Δ a b| ≤ ∑ b : Fin q, |Δ a b| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _b : Fin q, δ := Finset.sum_le_sum fun b _ => hΔ_bd a b
              _ = (q : ℝ) * δ := by simp
          have hpos : 0 < r a / u a := div_pos (hr a) (hu a)
          have hlo : 1 - (q : ℝ) * δ ≤ r a / u a := by linarith [(abs_le.mp hrel).1]
          have hhi : r a / u a ≤ 1 + (q : ℝ) * δ := by linarith [(abs_le.mp hrel).2]
          have hlog_hi : Real.log (r a / u a) ≤ 2 * (q : ℝ) * δ := by
            have h1 : Real.log (r a / u a) ≤ r a / u a - 1 := Real.log_le_sub_one_of_pos hpos
            have hq0 : 0 ≤ (q : ℝ) * δ := mul_nonneg (Nat.cast_nonneg q) hδ0
            linarith
          have hlog_lo : -(2 * (q : ℝ) * δ) ≤ Real.log (r a / u a) := by
            have hinv : Real.log ((r a / u a)⁻¹) ≤ (r a / u a)⁻¹ - 1 :=
              Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
            rw [Real.log_inv] at hinv
            have hinv_le : (r a / u a)⁻¹ - 1 ≤ 2 * (q : ℝ) * δ := by
              rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
              have hhalf : (1 / 2 : ℝ) ≤ r a / u a := by linarith
              have hq0 : 0 ≤ (q : ℝ) * δ := mul_nonneg (Nat.cast_nonneg q) hδ0
              nlinarith
            linarith
          rw [abs_le]; exact ⟨hlog_lo, hlog_hi⟩
      _ = 2 * (p : ℝ) * (q : ℝ) * δ := by simp; ring
  have hprefix : ∀ i : ι,
      |Real.log (μ.p i topK / μ.margA {i}) - Real.log (μ.margB {topK})| ≤ (p : ℝ) * (q : ℝ) * (2 * δ) ∧
      |Real.log (μ.p i botK / μ.margA {i}) - Real.log (μ.margB {botK})| ≤ (p : ℝ) * (q : ℝ) * (2 * δ) := by
    intro i
    obtain ⟨⟨rt, ut, Δt, hrt, hut, hrtP, hutP, hΔt_eq, hΔt_bd⟩,
            ⟨rb, ub, Δb, hrb, hub, hrbP, hubP, hΔb_eq, hΔb_bd⟩⟩ := hfactor i
    have ht := hlog_one_prefix rt ut Δt hrt hut hΔt_eq hΔt_bd
    have hb := hlog_one_prefix rb ub Δb hrb hub hΔb_eq hΔb_bd
    rw [hrtP, hutP] at ht
    rw [hrbP, hubP] at hb
    exact ⟨by linarith, by linarith⟩
  have hres := sec4_patch_separation_4_2_proof μ botI botK topK hbotI hbotK htopK hmono p q (2 * δ)
    (by linarith) hprefix A D hA hD
  linarith

/-! ### Part 3: Multiplicative Log-Ratio Bridge to Lemmas 4.2, 4.3, and 4.4 -/

private lemma abs_sub_one_le_exp_sub_one {x ε : ℝ} (hx : 0 < x) (hε : 0 ≤ ε)
    (hlog : |Real.log x| ≤ ε) : |x - 1| ≤ Real.exp ε - 1 := by
  have h1 : -ε ≤ Real.log x := (abs_le.mp hlog).1
  have h2 : Real.log x ≤ ε := (abs_le.mp hlog).2
  have hhi : x ≤ Real.exp ε := by rw [← Real.exp_log hx]; exact Real.exp_le_exp.mpr h2
  have hlo : Real.exp (-ε) ≤ x := by rw [← Real.exp_log hx]; exact Real.exp_le_exp.mpr h1
  have hsym : 1 - Real.exp (-ε) ≤ Real.exp ε - 1 := by
    have hprod : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
    have hge1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
    nlinarith [Real.exp_pos (-ε)]
  rw [abs_le]
  constructor <;> linarith

/-- Direct Section 3 / Eq. (4.2) -> Section 4 bridge: from a pointwise multiplicative log-ratio
bound `|log(P(i, j) / (P_A(i) P_B(j)))| ≤ ε` on any `FiniteJointDist ι κ`, deduce:
1. **Lemma 4.2 expectation comparison:** for any `G : ι → ℝ` with `|G i| ≤ M` and any `j : κ`,
 `|E[G | B = j] - E[G]| ≤ (e^ε - 1) M`.
2. **Lemma 4.3 conditional density / diagonal trace ratio:** for every `i, j`,
 `P(i, j) / P_A(i) ≤ e^ε P_B(j)` (summing to `≤ e^ε` on any diagonal when `ι = κ`).
3. **Lemma 4.4 covariance bound:** for any `f : ι → ℝ` with `|f i| ≤ 1` and centered `g : κ → ℝ`
 (`∑ j, P_B(j) g(j) = 0`), `|E[f g]| ≤ (e^ε - 1) E[|g|]`. -/
theorem sec4_log_ratio_to_lem42_43_44_proof {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : FiniteJointDist ι κ) (ε : ℝ) (hε : 0 ≤ ε)
    (hlog : ∀ i j, |Real.log (μ.p i j / (μ.margA {i} * μ.margB {j}))| ≤ ε) :
    (∀ (G : ι → ℝ) (M : ℝ), 0 ≤ M → (∀ i, |G i| ≤ M) → ∀ j : κ,
      |(∑ i : ι, (μ.p i j / μ.margB {j}) * G i) - (∑ i : ι, μ.margA {i} * G i)| ≤
        (Real.exp ε - 1) * M) ∧
    (∀ i j, μ.p i j / μ.margA {i} ≤ Real.exp ε * μ.margB {j}) ∧
    (∀ (f : ι → ℝ) (g : κ → ℝ), (∀ i, |f i| ≤ 1) → (∑ j : κ, μ.margB {j} * g j) = 0 →
      |∑ i : ι, ∑ j : κ, μ.p i j * f i * g j| ≤ (Real.exp ε - 1) * ∑ j : κ, μ.margB {j} * |g j|) := by
  have hne_ι : (Finset.univ : Finset ι).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have := μ.sum_eq_one; simp [h] at this
  have hne_κ : (Finset.univ : Finset κ).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have := μ.sum_eq_one; simp [h] at this
  have hmA_pos : ∀ i : ι, 0 < μ.margA {i} := fun i => by
    unfold FiniteJointDist.margA FiniteJointDist.jointProb
    simp only [Finset.sum_singleton]
    exact Finset.sum_pos (fun j _ => μ.pos i j) hne_κ
  have hmB_pos : ∀ j : κ, 0 < μ.margB {j} := fun j => by
    unfold FiniteJointDist.margB FiniteJointDist.jointProb
    simp only [Finset.sum_singleton]
    exact Finset.sum_pos (fun i _ => μ.pos i j) hne_ι
  have hsumA : (∑ i : ι, μ.margA {i}) = 1 := by
    have : (∑ i : ι, μ.margA {i}) = ∑ i : ι, ∑ j : κ, μ.p i j := by
      refine Finset.sum_congr rfl fun i _ => by simp [FiniteJointDist.margA, FiniteJointDist.jointProb]
    rw [this, μ.sum_eq_one]
  have hdiff_pt : ∀ i j, |μ.p i j - μ.margA {i} * μ.margB {j}| ≤
      (Real.exp ε - 1) * (μ.margA {i} * μ.margB {j}) := by
    intro i j
    have hprod_pos : 0 < μ.margA {i} * μ.margB {j} := mul_pos (hmA_pos i) (hmB_pos j)
    have hratio_pos : 0 < μ.p i j / (μ.margA {i} * μ.margB {j}) := div_pos (μ.pos i j) hprod_pos
    have h1 := abs_sub_one_le_exp_sub_one hratio_pos hε (hlog i j)
    have hrew : μ.p i j - μ.margA {i} * μ.margB {j} =
        (μ.p i j / (μ.margA {i} * μ.margB {j}) - 1) * (μ.margA {i} * μ.margB {j}) := by
      rw [sub_mul, div_mul_cancel₀ _ hprod_pos.ne', one_mul]
    rw [hrew, abs_mul, abs_of_pos hprod_pos]
    exact mul_le_mul_of_nonneg_right h1 hprod_pos.le
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Lemma 4.2 expectation comparison
    intro G M hM hG j
    have hrewrite : (∑ i : ι, (μ.p i j / μ.margB {j}) * G i) - (∑ i : ι, μ.margA {i} * G i) =
        ∑ i : ι, ((μ.p i j - μ.margA {i} * μ.margB {j}) / μ.margB {j}) * G i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hBj := (hmB_pos j).ne'
      field_simp [hBj]
    rw [hrewrite]
    calc |∑ i : ι, ((μ.p i j - μ.margA {i} * μ.margB {j}) / μ.margB {j}) * G i|
        ≤ ∑ i : ι, |((μ.p i j - μ.margA {i} * μ.margB {j}) / μ.margB {j}) * G i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ((Real.exp ε - 1) * μ.margA {i}) * M := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_div, abs_of_pos (hmB_pos j)]
          have hdiv : |μ.p i j - μ.margA {i} * μ.margB {j}| / μ.margB {j} ≤
              (Real.exp ε - 1) * μ.margA {i} := by
            rw [div_le_iff₀ (hmB_pos j)]
            linarith [hdiff_pt i j]
          exact mul_le_mul hdiv (hG i) (abs_nonneg _)
            (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) (hmA_pos i).le)
      _ = (Real.exp ε - 1) * M * ∑ i : ι, μ.margA {i} := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (Real.exp ε - 1) * M := by rw [hsumA, mul_one]
  · -- Part 2: Lemma 4.3 conditional density / diagonal ratio
    intro i j
    have hprod_pos : 0 < μ.margA {i} * μ.margB {j} := mul_pos (hmA_pos i) (hmB_pos j)
    have hratio_pos : 0 < μ.p i j / (μ.margA {i} * μ.margB {j}) := div_pos (μ.pos i j) hprod_pos
    have hle : μ.p i j / (μ.margA {i} * μ.margB {j}) ≤ Real.exp ε := by
      rw [← Real.exp_log hratio_pos]
      exact Real.exp_le_exp.mpr (abs_le.mp (hlog i j)).2
    rw [div_le_iff₀ (hmA_pos i)]
    have h1 := (div_le_iff₀ hprod_pos).mp hle
    linarith
  · -- Part 3: Lemma 4.4 covariance bound
    intro f g hf hg
    have hzero : (∑ i : ι, ∑ j : κ, (μ.margA {i} * μ.margB {j}) * f i * g j) = 0 := by
      have hfac : (∑ i : ι, ∑ j : κ, (μ.margA {i} * μ.margB {j}) * f i * g j) =
          (∑ i : ι, μ.margA {i} * f i) * (∑ j : κ, μ.margB {j} * g j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, hg, mul_zero]
    have hrew : (∑ i : ι, ∑ j : κ, μ.p i j * f i * g j) =
        ∑ i : ι, ∑ j : κ, (μ.p i j - μ.margA {i} * μ.margB {j}) * f i * g j := by
      have hsub : (∑ i : ι, ∑ j : κ, (μ.p i j - μ.margA {i} * μ.margB {j}) * f i * g j) =
          (∑ i : ι, ∑ j : κ, μ.p i j * f i * g j) -
          (∑ i : ι, ∑ j : κ, (μ.margA {i} * μ.margB {j}) * f i * g j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub, hzero, sub_zero]
    rw [hrew]
    calc |∑ i : ι, ∑ j : κ, (μ.p i j - μ.margA {i} * μ.margB {j}) * f i * g j|
        ≤ ∑ i : ι, |∑ j : κ, (μ.p i j - μ.margA {i} * μ.margB {j}) * f i * g j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : κ, |(μ.p i j - μ.margA {i} * μ.margB {j}) * f i * g j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : κ, (Real.exp ε - 1) * (μ.margA {i} * μ.margB {j}) * |g j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |μ.p i j - μ.margA {i} * μ.margB {j}| * |f i| ≤
              (Real.exp ε - 1) * (μ.margA {i} * μ.margB {j}) := by
            calc |μ.p i j - μ.margA {i} * μ.margB {j}| * |f i|
                ≤ |μ.p i j - μ.margA {i} * μ.margB {j}| * 1 :=
                  mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
              _ = |μ.p i j - μ.margA {i} * μ.margB {j}| := mul_one _
              _ ≤ (Real.exp ε - 1) * (μ.margA {i} * μ.margB {j}) := hdiff_pt i j
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (Real.exp ε - 1) * (∑ i : ι, μ.margA {i}) * (∑ j : κ, μ.margB {j} * |g j|) := by
          rw [Finset.sum_comm]
          trans ∑ j : κ, ((Real.exp ε - 1) * ∑ i : ι, μ.margA {i}) * (μ.margB {j} * |g j|)
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
          · rw [← Finset.mul_sum]
      _ = (Real.exp ε - 1) * ∑ j : κ, μ.margB {j} * |g j| := by rw [hsumA, mul_one]

/-! ### Part 4: Exact 3D Periodic Torus Box Realization as `FiniteIsingModel` -/

/-- Exact realization of the 3D periodic Ising torus box `TorusBox w1 w2 t R` (`w₁, w₂, t ≥ 1`,
`R ≥ 3`, `β > 0`) as a concrete ferromagnetic `FiniteIsingModel (TorusBox w1 w2 t R)` whose
Hamiltonian and partition function match `torusBoxHamiltonian` and `torusBoxPartFn` identically,
thereby inheriting FKG positive association, disjoint-marginal `OddsMonotone`, Eq. (3.1) pin
inequality, Lipschitz covariance majorant, and the finite-volume log-Laplace/Schur proxy. -/
theorem torusBox_is_finiteIsingModel_proof (w1 w2 t R : ℕ)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R) (β h : ℝ) (hβ : 0 < β) :
    letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    letI : NeZero (t * R) := neZero_mul_of_ge ht hR
    ∃ M : FiniteIsingModel (TorusBox w1 w2 t R),
      (∀ σ : SpinConfig (TorusBox w1 w2 t R),
        M.hamiltonian σ = torusBoxHamiltonian w1 w2 t R β h σ) ∧
      M.partFn = torusBoxPartFn w1 w2 t R β h := by
  let _ : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
  let _ : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
  let _ : NeZero (t * R) := neZero_mul_of_ge ht hR
  let B := TorusBox w1 w2 t R
  have h1_ne0 : ∀ {n : ℕ} [NeZero n], 1 < n → (1 : ZMod n) ≠ 0 := by
    intro n _ hlt heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hval
    omega
  have hw1R : 1 < w1 * R := by nlinarith
  have hw2R : 1 < w2 * R := by nlinarith
  have htR : 1 < t * R := by nlinarith
  let M : FiniteIsingModel B :=
    { J := fun x y =>
        (if y = (x.1 + 1, x.2.1, x.2.2) then β else 0) +
        (if x = (y.1 + 1, y.2.1, y.2.2) then β else 0) +
        (if y = (x.1, x.2.1 + 1, x.2.2) then β else 0) +
        (if x = (y.1, y.2.1 + 1, y.2.2) then β else 0) +
        (if y = (x.1, x.2.1, x.2.2 + 1) then β else 0) +
        (if x = (y.1, y.2.1, y.2.2 + 1) then β else 0)
      J_symm := fun x y => by ring
      J_nonneg := fun x y => by positivity
      J_diag := fun x => by
        have hne1 : x ≠ (x.1 + 1, x.2.1, x.2.2) := fun heq =>
          h1_ne0 hw1R (by have := congrArg Prod.fst heq; have := sub_eq_zero.mpr this.symm; simpa using this)
        have hne2 : x ≠ (x.1, x.2.1 + 1, x.2.2) := fun heq =>
          h1_ne0 hw2R (by have := congrArg (fun p : B => p.2.1) heq; have := sub_eq_zero.mpr this.symm; simpa using this)
        have hne3 : x ≠ (x.1, x.2.1, x.2.2 + 1) := fun heq =>
          h1_ne0 htR (by have := congrArg (fun p : B => p.2.2) heq; have := sub_eq_zero.mpr this.symm; simpa using this)
        simp [hne1, hne2, hne3]
      h := fun _ => h }
  have hham : ∀ σ : SpinConfig B, M.hamiltonian σ = torusBoxHamiltonian w1 w2 t R β h σ := by
    intro σ
    unfold FiniteIsingModel.hamiltonian torusBoxHamiltonian
    have hfield : (∑ x : B, M.h x * spinVal (σ x)) = h * ∑ x : B, spinVal (σ x) := by
      dsimp [M]; rw [Finset.mul_sum]
    have hbond : (∑ x : B, ∑ y : B, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        2 * β * ∑ x : B,
          (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2)) +
           spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2)) +
           spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1))) := by
      have ha1 : ∀ x : B, (∑ y : B, (if y = (x.1 + 1, x.2.1, x.2.2) then β else 0) *
          spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2))) := by
        intro x; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have hb1 : ∀ x : B, (∑ y : B, (if x = (y.1 + 1, y.2.1, y.2.2) then β else 0) *
          spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ (x.1 - 1, x.2.1, x.2.2)) * spinVal (σ x)) := by
        intro x
        have hiff : ∀ y : B, (x = (y.1 + 1, y.2.1, y.2.2)) ↔ y = (x.1 - 1, x.2.1, x.2.2) := by
          intro ⟨a, b, c⟩; constructor <;> intro heq <;> cases heq <;> ext <;> simp
        simp_rw [hiff]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have ha2 : ∀ x : B, (∑ y : B, (if y = (x.1, x.2.1 + 1, x.2.2) then β else 0) *
          spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2))) := by
        intro x; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have hb2 : ∀ x : B, (∑ y : B, (if x = (y.1, y.2.1 + 1, y.2.2) then β else 0) *
          spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ (x.1, x.2.1 - 1, x.2.2)) * spinVal (σ x)) := by
        intro x
        have hiff : ∀ y : B, (x = (y.1, y.2.1 + 1, y.2.2)) ↔ y = (x.1, x.2.1 - 1, x.2.2) := by
          intro ⟨a, b, c⟩; constructor <;> intro heq <;> cases heq <;> ext <;> simp
        simp_rw [hiff]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have ha3 : ∀ x : B, (∑ y : B, (if y = (x.1, x.2.1, x.2.2 + 1) then β else 0) *
          spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1))) := by
        intro x; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have hb3 : ∀ x : B, (∑ y : B, (if x = (y.1, y.2.1, y.2.2 + 1) then β else 0) *
          spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ (x.1, x.2.1, x.2.2 - 1)) * spinVal (σ x)) := by
        intro x
        have hiff : ∀ y : B, (x = (y.1, y.2.1, y.2.2 + 1)) ↔ y = (x.1, x.2.1, x.2.2 - 1) := by
          intro ⟨a, b, c⟩; constructor <;> intro heq <;> cases heq <;> ext <;> simp
        simp_rw [hiff]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have hs1 : (∑ x : B, β * (spinVal (σ (x.1 - 1, x.2.1, x.2.2)) * spinVal (σ x))) =
          ∑ x : B, β * (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2))) := by
        let e : B ≃ B :=
          { toFun := fun ⟨a, b, c⟩ => (a - 1, b, c)
            invFun := fun ⟨a, b, c⟩ => (a + 1, b, c)
            left_inv := fun ⟨a, b, c⟩ => by ext <;> simp
            right_inv := fun ⟨a, b, c⟩ => by ext <;> simp }
        exact Fintype.sum_equiv e _ _ fun ⟨a, b, c⟩ => by simp [e]
      have hs2 : (∑ x : B, β * (spinVal (σ (x.1, x.2.1 - 1, x.2.2)) * spinVal (σ x))) =
          ∑ x : B, β * (spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2))) := by
        let e : B ≃ B :=
          { toFun := fun ⟨a, b, c⟩ => (a, b - 1, c)
            invFun := fun ⟨a, b, c⟩ => (a, b + 1, c)
            left_inv := fun ⟨a, b, c⟩ => by ext <;> simp
            right_inv := fun ⟨a, b, c⟩ => by ext <;> simp }
        exact Fintype.sum_equiv e _ _ fun ⟨a, b, c⟩ => by simp [e]
      have hs3 : (∑ x : B, β * (spinVal (σ (x.1, x.2.1, x.2.2 - 1)) * spinVal (σ x))) =
          ∑ x : B, β * (spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1))) := by
        let e : B ≃ B :=
          { toFun := fun ⟨a, b, c⟩ => (a, b, c - 1)
            invFun := fun ⟨a, b, c⟩ => (a, b, c + 1)
            left_inv := fun ⟨a, b, c⟩ => by ext <;> simp
            right_inv := fun ⟨a, b, c⟩ => by ext <;> simp }
        exact Fintype.sum_equiv e _ _ fun ⟨a, b, c⟩ => by simp [e]
      dsimp [M]
      simp_rw [add_mul, Finset.sum_add_distrib, ha1, hb1, ha2, hb2, ha3, hb3]
      rw [hs1, hs2, hs3]
      simp only [← Finset.mul_sum]
      ring
    rw [hbond, hfield]; ring
  refine ⟨M, hham, ?_⟩
  unfold FiniteIsingModel.partFn FiniteIsingModel.weight torusBoxPartFn
  refine Finset.sum_congr rfl fun σ _ => by rw [hham σ]

/-! ### Part 5: Finite-Ising DLR Spatial Markov Property (Section 3.1–3.2) -/

/-- Dobrushin–Lanford–Ruelle (DLR) spatial Markov property on any `FiniteIsingModel V`:
if `B, S, U : Finset V` are pairwise disjoint with `S` separating `B` from `V \ (B ∪ S)` in the
coupling graph (`∀ x ∈ B, ∀ y ∉ B ∪ S, M.J x y = 0`), and `f : SpinConfig V → ℝ` depends only on
spins inside `B`, then conditioning on `S ∪ U` depends only on the boundary configuration on `S`:
`M.condExpect (S ∪ U) τ f = M.condExpect S (τ|_S) f`. -/
theorem finite_ising_dlr_markov_property_proof {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B S U : Finset V)
    (hBS : Disjoint B S) (hBU : Disjoint B U) (_hSU : Disjoint S U)
    (hsep : ∀ x ∈ B, ∀ y : V, y ∉ B ∪ S → M.J x y = 0)
    (f : SpinConfig V → ℝ)
    (hf_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ B, σ₁ v = σ₂ v) → f σ₁ = f σ₂)
    (τ : SpinConfig (S ∪ U : Finset V)) :
    M.condExpect (S ∪ U) τ f =
      M.condExpect S (fun v => τ ⟨v.1, Finset.mem_union_left U v.2⟩) f := by
  let τS : SpinConfig S := fun v => τ ⟨v.1, Finset.mem_union_left U v.2⟩
  -- Split `V` into interior `B` and exterior `Bᶜ = Finset.univ \ B`
  let Ext : Finset V := Finset.univ \ B
  have hdisj_BE : Disjoint B Ext := Finset.disjoint_sdiff
  have hunion_BE : B ∪ Ext = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ B)
  -- For any `σ`, decompose `M.hamiltonian σ = H_in (σ|_B, σ|_S) + H_out (σ|_Ext)`
  -- where `H_in` depends only on `σ` restricted to `B ∪ S`, and `H_out` depends only on `σ` on `Ext`!
  let Hin : SpinConfig V → ℝ := fun σ =>
    (1 / 2 : ℝ) * (∑ x ∈ B, ∑ y ∈ B, M.J x y * spinVal (σ x) * spinVal (σ y)) +
    (∑ x ∈ B, ∑ y ∈ S, M.J x y * spinVal (σ x) * spinVal (σ y)) +
    (∑ x ∈ B, M.h x * spinVal (σ x))
  let Hout : SpinConfig V → ℝ := fun σ =>
    (1 / 2 : ℝ) * (∑ x ∈ Ext, ∑ y ∈ Ext, M.J x y * spinVal (σ x) * spinVal (σ y)) +
    (∑ x ∈ Ext, M.h x * spinVal (σ x))
  have hH_split : ∀ σ : SpinConfig V, M.hamiltonian σ = Hin σ + Hout σ := by
    intro σ
    unfold FiniteIsingModel.hamiltonian
    have h1 : (∑ x : V, M.h x * spinVal (σ x)) =
        (∑ x ∈ B, M.h x * spinVal (σ x)) + ∑ x ∈ Ext, M.h x * spinVal (σ x) := by
      rw [← hunion_BE, Finset.sum_union hdisj_BE]
    have h2 : (∑ x : V, ∑ y : V, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        (∑ x ∈ B, ∑ y ∈ B, M.J x y * spinVal (σ x) * spinVal (σ y)) +
        (∑ x ∈ B, ∑ y ∈ Ext, M.J x y * spinVal (σ x) * spinVal (σ y)) +
        (∑ x ∈ Ext, ∑ y ∈ B, M.J x y * spinVal (σ x) * spinVal (σ y)) +
        (∑ x ∈ Ext, ∑ y ∈ Ext, M.J x y * spinVal (σ x) * spinVal (σ y)) := by
      rw [← hunion_BE, Finset.sum_union hdisj_BE]
      have hinner : ∀ x : V, (∑ y ∈ B ∪ Ext, M.J x y * spinVal (σ x) * spinVal (σ y)) =
          (∑ y ∈ B, M.J x y * spinVal (σ x) * spinVal (σ y)) +
          (∑ y ∈ Ext, M.J x y * spinVal (σ x) * spinVal (σ y)) := fun x =>
        Finset.sum_union hdisj_BE
      simp_rw [hinner, Finset.sum_add_distrib]
      ring
    have hBE_eq_S : (∑ x ∈ B, ∑ y ∈ Ext, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        ∑ x ∈ B, ∑ y ∈ S, M.J x y * spinVal (σ x) * spinVal (σ y) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hSsub : S ⊆ Ext := fun y hy => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hBS hy⟩
      symm
      refine Finset.sum_subset hSsub fun y hyE hyS => ?_
      have hyB : y ∉ B := (Finset.mem_sdiff.mp hyE).2
      have hnot : y ∉ B ∪ S := by simp [hyB, hyS]
      rw [hsep x hx y hnot, zero_mul, zero_mul]
    have hEB_eq_BE : (∑ x ∈ Ext, ∑ y ∈ B, M.J x y * spinVal (σ x) * spinVal (σ y)) =
        ∑ x ∈ B, ∑ y ∈ Ext, M.J x y * spinVal (σ x) * spinVal (σ y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [M.J_symm y x]; ring
    rw [h1, h2, hEB_eq_BE, hBE_eq_S]
    dsimp [Hin, Hout]; ring
  -- Factor sums over `pinConfigs T τ'` as `(∑_{σ_B} exp(Hin(σ_B, τS)) * f(σ_B)) * (∑_{σ_Ext agreeing with τ'} exp(Hout(σ_Ext)))`
  have hfactor : ∀ (T : Finset V) (hBT : Disjoint B T) (hST : S ⊆ T)
      (τT : SpinConfig T) (hagree : ∀ v : S, τT ⟨v.1, hST v.2⟩ = τS v)
      (g : SpinConfig V → ℝ) (hg_loc : ∀ σ₁ σ₂, (∀ v ∈ B, σ₁ v = σ₂ v) → g σ₁ = g σ₂),
      (∑ σ ∈ pinConfigs T τT, M.weight σ * g σ) =
        (∑ σB : SpinConfig B,
          Real.exp (Hin (fun v => if hv : v ∈ B then σB ⟨v, hv⟩ else if hs : v ∈ S then τS ⟨v, hs⟩ else false)) *
          g (fun v => if hv : v ∈ B then σB ⟨v, hv⟩ else false)) *
        (∑ σE ∈ Finset.univ.filter (fun σE : SpinConfig Ext =>
            ∀ v : T, σE ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hBT v.2⟩⟩ = τT v),
          Real.exp (Hout (fun v => if hv : v ∈ Ext then σE ⟨v, hv⟩ else false))) := by
    intro T hBT hST τT hagree g hg_loc
    let ExtPin := Finset.univ.filter (fun σE : SpinConfig Ext =>
      ∀ v : T, σE ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hBT v.2⟩⟩ = τT v)
    let eqv : {σ : SpinConfig V // σ ∈ pinConfigs T τT} ≃ (SpinConfig B × {σE : SpinConfig Ext // σE ∈ ExtPin}) :=
      { toFun := fun ⟨σ, hσ⟩ =>
          (fun v => σ v.1,
           ⟨fun v => σ v.1, by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, fun v => (Finset.mem_filter.mp hσ).2 v⟩⟩)
        invFun := fun ⟨σB, ⟨σE, hσE⟩⟩ =>
          ⟨fun v => if hv : v ∈ B then σB ⟨v, hv⟩ else σE ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩,
           by
             rw [pinConfigs, Finset.mem_filter]
             refine ⟨Finset.mem_univ _, fun v => ?_⟩
             have hvB : v.1 ∉ B := Finset.disjoint_right.mp hBT v.2
             simp only [hvB, ↓reduceDIte]
             exact (Finset.mem_filter.mp hσE).2 v⟩
        left_inv := fun ⟨σ, _⟩ => by
          ext v; by_cases hv : v ∈ B <;> simp [hv]
        right_inv := fun ⟨σB, ⟨σE, _⟩⟩ => by
          ext v
          · simp [v.2]
          · have hvB : v.1 ∉ B := (Finset.mem_sdiff.mp v.2).2
            simp [hvB] }
    rw [← Finset.sum_coe_sort (pinConfigs T τT), ← Finset.sum_coe_sort ExtPin]
    rw [Fintype.sum_equiv eqv _
      (fun p => (Real.exp (Hin (fun v => if hv : v ∈ B then p.1 ⟨v, hv⟩ else if hs : v ∈ S then τS ⟨v, hs⟩ else false)) *
          g (fun v => if hv : v ∈ B then p.1 ⟨v, hv⟩ else false)) *
        Real.exp (Hout (fun v => if hv : v ∈ Ext then p.2.1 ⟨v, hv⟩ else false)))
      (fun ⟨σ, hσ⟩ => ?_)]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    · unfold FiniteIsingModel.weight
      rw [hH_split σ, Real.exp_add]
      have hpin := (Finset.mem_filter.mp hσ).2
      have hHin_eq : Hin σ = Hin (fun v => if hv : v ∈ B then σ v else if hs : v ∈ S then τS ⟨v, hs⟩ else false) := by
        dsimp [Hin]
        congr 1
        · congr 1
          · congr 1
            refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by simp [hx, hy]
          · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
            have hyB : y ∉ B := Finset.disjoint_right.mp hBS hy
            have hσy : σ y = τS ⟨y, hy⟩ := by
              rw [← hagree ⟨y, hy⟩]; exact hpin ⟨y, hST hy⟩
            simp [hx, hyB, hy, hσy]
        · refine Finset.sum_congr rfl fun x hx => by simp [hx]
      have hHout_eq : Hout σ = Hout (fun v => if hv : v ∈ Ext then σ v else false) := by
        dsimp [Hout]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by simp [hx, hy]
        · refine Finset.sum_congr rfl fun x hx => by simp [hx]
      have hg_eq : g σ = g (fun v => if hv : v ∈ B then σ v else false) :=
        hg_loc _ _ fun v hv => by simp [hv]
      rw [hHin_eq, hHout_eq, hg_eq]
      dsimp [eqv]; ring
  have hB_SU : Disjoint B (S ∪ U) := Finset.disjoint_union_right.mpr ⟨hBS, hBU⟩
  have hnum_SU := hfactor (S ∪ U) hB_SU (Finset.subset_union_left) τ (fun _ => rfl) f hf_loc
  have hden_SU := hfactor (S ∪ U) hB_SU (Finset.subset_union_left) τ (fun _ => rfl) (fun _ => 1) (fun _ _ _ => rfl)
  have hnum_S := hfactor S hBS (Finset.Subset.refl S) τS (fun _ => rfl) f hf_loc
  have hden_S := hfactor S hBS (Finset.Subset.refl S) τS (fun _ => rfl) (fun _ => 1) (fun _ _ _ => rfl)
  -- Exterior partition factors are strictly positive (nonempty sum of `Real.exp`)
  have hex_pos : ∀ (T : Finset V) (hBT : Disjoint B T) (τT : SpinConfig T),
      0 < ∑ σE ∈ Finset.univ.filter (fun σE : SpinConfig Ext =>
            ∀ v : T, σE ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hBT v.2⟩⟩ = τT v),
          Real.exp (Hout (fun v => if hv : v ∈ Ext then σE ⟨v, hv⟩ else false)) := by
    intro T hBT τT
    refine Finset.sum_pos (fun _ _ => Real.exp_pos _) ?_
    refine ⟨fun v => if hv : v.1 ∈ T then τT ⟨v.1, hv⟩ else false, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun v => by simp [v.2]⟩
  have hE1_pos := hex_pos (S ∪ U) hB_SU τ
  have hE2_pos := hex_pos S hBS τS
  unfold FiniteIsingModel.condExpect
  have hden_SU' : (∑ σ ∈ pinConfigs (S ∪ U) τ, M.weight σ) =
      ∑ σ ∈ pinConfigs (S ∪ U) τ, M.weight σ * 1 := by simp
  have hden_S' : (∑ σ ∈ pinConfigs S τS, M.weight σ) =
      ∑ σ ∈ pinConfigs S τS, M.weight σ * 1 := by simp
  rw [hden_SU', hden_S', hnum_SU, hden_SU, hnum_S, hden_S]
  rw [mul_div_mul_right _ _ hE1_pos.ne', mul_div_mul_right _ _ hE2_pos.ne']

/-! ### Part 6: Concrete Finite-Ising Two-Shell DLR Disintegration & Pin Contraction (Section 3.1–3.2) -/

private lemma tv_expect_diff_bound {α : Type*} [Fintype α] (p q g : α → ℝ) (lo hi : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hsp : (∑ x, p x) = 1) (hsq : (∑ x, q x) = 1)
    (hlo : ∀ x, lo ≤ g x) (hhi : ∀ x, g x ≤ hi) (hlohi : lo ≤ hi) :
    (∑ x, p x * g x) - (∑ x, q x * g x) ≤ ((1 / 2 : ℝ) * ∑ x, |p x - q x|) * (hi - lo) ∧
    (∑ x, p x * g x) - (∑ x, q x * g x) ≤ hi - lo := by
  let mid : ℝ := (hi + lo) / 2
  have hmid : ∀ x, |g x - mid| ≤ (hi - lo) / 2 := fun x => by
    rw [abs_le]; dsimp [mid]; constructor <;> linarith [hlo x, hhi x]
  have hdiff : (∑ x, p x * g x) - (∑ x, q x * g x) = ∑ x, (p x - q x) * (g x - mid) := by
    have h0 : (∑ x, (p x - q x) * mid) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsp, hsq, sub_self, zero_mul]
    have h1 : (∑ x, (p x - q x) * (g x - mid)) =
        ((∑ x, p x * g x) - (∑ x, q x * g x)) - ∑ x, (p x - q x) * mid := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith
  have htv : (∑ x, p x * g x) - (∑ x, q x * g x) ≤
      ((1 / 2 : ℝ) * ∑ x, |p x - q x|) * (hi - lo) := by
    rw [hdiff]
    calc (∑ x, (p x - q x) * (g x - mid))
        ≤ |∑ x, (p x - q x) * (g x - mid)| := le_abs_self _
      _ ≤ ∑ x, |(p x - q x) * (g x - mid)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, |p x - q x| * ((hi - lo) / 2) :=
          Finset.sum_le_sum fun x _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hmid x) (abs_nonneg _)
      _ = ((1 / 2 : ℝ) * ∑ x, |p x - q x|) * (hi - lo) := by rw [← Finset.sum_mul]; ring
  have hle1 : (1 / 2 : ℝ) * ∑ x, |p x - q x| ≤ 1 := by
    have htri : (∑ x, |p x - q x|) ≤ ∑ x, (p x + q x) :=
      Finset.sum_le_sum fun x _ => by rw [abs_le]; constructor <;> linarith [hp x, hq x]
    rw [Finset.sum_add_distrib, hsp, hsq] at htri
    linarith
  exact ⟨htv, le_trans htv (by nlinarith)⟩

/-- Exact finite-Ising DLR two-shell disintegration and pin-oscillation contraction:
if `B, S, U : Finset V` are pairwise disjoint with `S` separating `B` from `V \ (B ∪ S)` in `M.J`,
and `f : SpinConfig V → ℝ` is monotone depending only on spins in `B`, then:
1. Exact disintegration `M.condExpect U τU f = ∑ τS, M.condShellProb S U τU τS * M.condExpect S τS f`.
2. Monotone pin-oscillation contraction `0 ≤ M.pinOsc f U ≤ M.pinOsc f S`.
3. Exact TV-pin contraction:
 `M.pinOsc f U ≤ ((1 / 2 : ℝ) * ∑ τS, |M.condShellProb S U (fun _ => true) τS - M.condShellProb S U (fun _ => false) τS|) * M.pinOsc f S`. -/
theorem finite_ising_two_shell_dlr_contraction_proof {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B S U : Finset V)
    (hBS : Disjoint B S) (hBU : Disjoint B U) (hSU : Disjoint S U)
    (hsep : ∀ x ∈ B, ∀ y : V, y ∉ B ∪ S → M.J x y = 0)
    (f : SpinConfig V → ℝ) (hf_mono : Monotone f)
    (hf_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ B, σ₁ v = σ₂ v) → f σ₁ = f σ₂) :
    (∀ τU : SpinConfig U, M.condExpect U τU f =
      ∑ τS : SpinConfig S, M.condShellProb S U τU τS * M.condExpect S τS f) ∧
    (0 ≤ M.pinOsc f U ∧ M.pinOsc f U ≤ M.pinOsc f S) ∧
    M.pinOsc f U ≤
      ((1 / 2 : ℝ) * ∑ τS : SpinConfig S,
        |M.condShellProb S U (fun _ => true) τS - M.condShellProb S U (fun _ => false) τS|) *
        M.pinOsc f S := by
  have hZU_pos : ∀ τU : SpinConfig U, 0 < ∑ σ ∈ pinConfigs U τU, M.weight σ := fun τU => by
    refine Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) ?_
    refine ⟨fun v => if hv : v ∈ U then τU ⟨v, hv⟩ else false, ?_⟩
    rw [pinConfigs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun v => by simp [v.2]⟩
  have hZSU_pos : ∀ τU τS, 0 < ∑ σ ∈ pinConfigs (S ∪ U) (combineSpinConfig τS τU), M.weight σ := fun τU τS => by
    refine Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) ?_
    refine ⟨fun v => if hv : v ∈ S ∪ U then combineSpinConfig τS τU ⟨v, hv⟩ else false, ?_⟩
    rw [pinConfigs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun v => by simp [v.2]⟩
  -- Partition `pinConfigs U τU` by the restriction `σ|_S : SpinConfig S`
  have hpart_sum : ∀ (τU : SpinConfig U) (g : SpinConfig V → ℝ),
      (∑ σ ∈ pinConfigs U τU, g σ) =
        ∑ τS : SpinConfig S, ∑ σ ∈ pinConfigs (S ∪ U) (combineSpinConfig τS τU), g σ := by
    intro τU g
    rw [← Finset.sum_fiberwise_of_maps_to (s := pinConfigs U τU) (t := Finset.univ)
      (g := fun σ => (fun v : S => σ v.1)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun τS _ => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext σ
    simp only [Finset.mem_filter, pinConfigs, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hU, hS⟩ ⟨v, hv⟩
      dsimp [combineSpinConfig]
      by_cases hvS : v ∈ S
      · simp only [hvS, ↓reduceDIte]
        exact congrFun hS ⟨v, hvS⟩
      · simp only [hvS, ↓reduceDIte]
        exact hU ⟨v, (Finset.mem_union.mp hv).resolve_left hvS⟩
    · intro hSU_eq
      refine ⟨fun ⟨v, hvU⟩ => ?_, funext fun ⟨v, hvS⟩ => ?_⟩
      · have hvS : v ∉ S := Finset.disjoint_right.mp hSU hvU
        have := hSU_eq ⟨v, Finset.mem_union_right S hvU⟩
        dsimp [combineSpinConfig] at this
        simpa [hvS] using this
      · have := hSU_eq ⟨v, Finset.mem_union_left U hvS⟩
        dsimp [combineSpinConfig] at this
        simpa [hvS] using this
  have hsum_pCond : ∀ τU : SpinConfig U, (∑ τS : SpinConfig S, M.condShellProb S U τU τS) = 1 := by
    intro τU
    unfold FiniteIsingModel.condShellProb
    rw [← Finset.sum_div, ← hpart_sum τU M.weight, div_self (hZU_pos τU).ne']
  have hdisint : ∀ τU : SpinConfig U,
      M.condExpect U τU f = ∑ τS : SpinConfig S, M.condShellProb S U τU τS * M.condExpect S τS f := by
    intro τU
    have hdlr_all : ∀ τS : SpinConfig S,
        M.condExpect (S ∪ U) (combineSpinConfig τS τU) f = M.condExpect S τS f := by
      intro τS
      have hdlr := finite_ising_dlr_markov_property_proof M B S U hBS hBU hSU hsep f hf_loc
        (combineSpinConfig τS τU)
      have hcombS : (fun v : S => combineSpinConfig τS τU ⟨v.1, Finset.mem_union_left U v.2⟩) = τS := by
        funext ⟨v, hv⟩; simp [combineSpinConfig, hv]
      rwa [hcombS] at hdlr
    simp_rw [← hdlr_all]
    unfold FiniteIsingModel.condExpect FiniteIsingModel.condShellProb
    rw [hpart_sum τU (fun σ => M.weight σ * f σ), Finset.sum_div]
    refine Finset.sum_congr rfl fun τS _ => ?_
    have hZ1 := (hZSU_pos τU τS).ne'
    have hZ2 := (hZU_pos τU).ne'
    field_simp [hZ1, hZ2]
  have hpin_nn : 0 ≤ M.pinOsc f U := by
    unfold FiniteIsingModel.pinOsc
    linarith [condExpect_monotone_in_pin M f hf_mono U (fun _ => false) (fun _ => true)
      (fun _ => Bool.false_le true)]
  have hlo_hi : M.condExpect S (fun _ => false) f ≤ M.condExpect S (fun _ => true) f :=
    condExpect_monotone_in_pin M f hf_mono S (fun _ => false) (fun _ => true)
      (fun _ => Bool.false_le true)
  have hp_nn : ∀ τU τS, 0 ≤ M.condShellProb S U τU τS := fun τU τS =>
    div_nonneg (hZSU_pos τU τS).le (hZU_pos τU).le
  have htv_all := tv_expect_diff_bound
    (M.condShellProb S U (fun _ => true)) (M.condShellProb S U (fun _ => false))
    (fun τS => M.condExpect S τS f)
    (M.condExpect S (fun _ => false) f) (M.condExpect S (fun _ => true) f)
    (hp_nn _) (hp_nn _)
    (hsum_pCond (fun _ => true)) (hsum_pCond (fun _ => false))
    (fun τS => condExpect_monotone_in_pin M f hf_mono S (fun _ => false) τS (fun _ => Bool.false_le _))
    (fun τS => condExpect_monotone_in_pin M f hf_mono S τS (fun _ => true) (fun _ => Bool.le_true _))
    hlo_hi
  have hpin_eq : M.pinOsc f U =
      (∑ τS : SpinConfig S, M.condShellProb S U (fun _ => true) τS * M.condExpect S τS f) -
      (∑ τS : SpinConfig S, M.condShellProb S U (fun _ => false) τS * M.condExpect S τS f) := by
    unfold FiniteIsingModel.pinOsc
    rw [hdisint (fun _ => true), hdisint (fun _ => false)]
  refine ⟨hdisint, ⟨hpin_nn, ?_⟩, ?_⟩
  · rw [hpin_eq]; exact htv_all.2
  · rw [hpin_eq]; exact htv_all.1

/-! ### Part 7: Direct Theorem 3.1 → Lemma 4.4 Patch-Mixture Ratio Derivation (P792–804) -/

/-- Exact normalized-mixture ratio bound from Theorem 3.1 (`exterior_boundary_comparison`):
given any `E : ExteriorComparisonSystem reg seq` (with parameters `m`, `0 < ν < m`), invoking
Theorem 3.1 (`exterior_boundary_comparison_proof E`) produces uniform `(C_ext, k₀, d₀)` such that
for every `k ≥ k₀`, every `d ≥ d₀` with `2 * C_ext * exp(-ν d) ≤ 1`, every admissible geometry
`g : E.Geom k d`, every patch event `A ∈ E.EventB k d g` with positive bulk mass `p_bulk = P_k(A) > 0`,
and ANY TWO finite normalized mixtures `(α_i, D_i)` (conditional on a far row) and `(β_j, D'_j)`
(unconditional) over actual measurable boundary events `D_i, D'_j` on `U` with positive
probabilities, letting `p_cond = ∑_i α_i P_k(A ∩ D_i) / P_k(D_i)` and
`p_uncond = ∑_j β_j P_k(A ∩ D'_j) / P_k(D'_j)`, we have:
1. `0 < p_cond` and `0 < p_uncond`,
2. `exp(-2 δ) ≤ p_cond / p_uncond ≤ exp(2 δ)` where `δ = C_ext exp(-ν d)`, and
3. `|p_cond / p_uncond - 1| ≤ 4 δ = 4 C_ext exp(-ν d)`. -/
theorem thm31_two_mixture_ratio_bound_proof {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq) :
    ∃ C_ext : ℝ, ∃ k0 : ℕ, ∃ d0 : ℝ, 0 < C_ext ∧
      ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
        let δ := C_ext * Real.exp (-E.ν * d)
        2 * δ ≤ 1 →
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
            Real.exp (-2 * δ) ≤ p_cond / p_uncond ∧ p_cond / p_uncond ≤ Real.exp (2 * δ) ∧
            |p_cond / p_uncond - 1| ≤ 4 * δ := by
  obtain ⟨C_ext, k0, d0, hC_pos, hthm31⟩ := exterior_boundary_comparison_proof E
  refine ⟨C_ext, k0, d0, hC_pos, ?_⟩
  intro k d hk hd δ h2δ g A hA hA_pos ι₁ ι₂ _ _ α D₁ β D₂ hα_nn hα_sum hD₁_m hD₁_pos hβ_nn hβ_sum hD₂_m hD₂_pos p_cond p_uncond
  have hδ_pos : 0 < δ := mul_pos hC_pos (Real.exp_pos _)
  let pB := (E.prob k A).toReal
  -- Helper: any normalized mixture over measurable positive boundary events lies in `[e^{-δ} pB, e^δ pB]`
  have hmix_bounds : ∀ {ι : Type} [Fintype ι] (w : ι → ℝ) (D : ι → Set (E.Ω k)),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ i, @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d g)) (D i)) →
      (∀ i, 0 < (E.prob k (D i)).toReal) →
      Real.exp (-δ) * pB ≤ (∑ i, w i * ((E.prob k (A ∩ D i)).toReal / (E.prob k (D i)).toReal)) ∧
      (∑ i, w i * ((E.prob k (A ∩ D i)).toReal / (E.prob k (D i)).toReal)) ≤ Real.exp δ * pB := by
    intro ι _ w D hw_nn hw_sum hD_m hD_pos
    have hpt : ∀ i : ι,
        Real.exp (-δ) * pB ≤ (E.prob k (A ∩ D i)).toReal / (E.prob k (D i)).toReal ∧
        (E.prob k (A ∩ D i)).toReal / (E.prob k (D i)).toReal ≤ Real.exp δ * pB := by
      intro i
      obtain ⟨hAD_pos, hlog⟩ := hthm31 k d hk hd g A (D i) hA (hD_m i) hA_pos (hD_pos i)
      have hratio_pos : 0 < (E.prob k (A ∩ D i)).toReal / (pB * (E.prob k (D i)).toReal) :=
        div_pos hAD_pos (mul_pos hA_pos (hD_pos i))
      have hlo : Real.exp (-δ) ≤ (E.prob k (A ∩ D i)).toReal / (pB * (E.prob k (D i)).toReal) := by
        rw [← Real.exp_log hratio_pos]; exact Real.exp_le_exp.mpr (abs_le.mp hlog).1
      have hhi : (E.prob k (A ∩ D i)).toReal / (pB * (E.prob k (D i)).toReal) ≤ Real.exp δ := by
        rw [← Real.exp_log hratio_pos]; exact Real.exp_le_exp.mpr (abs_le.mp hlog).2
      have hrew : (E.prob k (A ∩ D i)).toReal / (pB * (E.prob k (D i)).toReal) =
          ((E.prob k (A ∩ D i)).toReal / (E.prob k (D i)).toReal) / pB := by
        rw [div_div, mul_comm]
      rw [hrew] at hlo hhi
      exact ⟨(le_div_iff₀ hA_pos).mp hlo, (div_le_iff₀ hA_pos).mp hhi⟩
    constructor
    · calc Real.exp (-δ) * pB = (∑ i, w i) * (Real.exp (-δ) * pB) := by rw [hw_sum, one_mul]
        _ = ∑ i, w i * (Real.exp (-δ) * pB) := Finset.sum_mul _ _ _
        _ ≤ ∑ i, w i * ((E.prob k (A ∩ D i)).toReal / (E.prob k (D i)).toReal) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i).1 (hw_nn i)
    · calc (∑ i, w i * ((E.prob k (A ∩ D i)).toReal / (E.prob k (D i)).toReal))
          ≤ ∑ i, w i * (Real.exp δ * pB) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i).2 (hw_nn i)
        _ = (∑ i, w i) * (Real.exp δ * pB) := (Finset.sum_mul _ _ _).symm
        _ = Real.exp δ * pB := by rw [hw_sum, one_mul]
  obtain ⟨hc_lo, hc_hi⟩ := @hmix_bounds ι₁ _ α D₁ hα_nn hα_sum hD₁_m hD₁_pos
  obtain ⟨hu_lo, hu_hi⟩ := @hmix_bounds ι₂ _ β D₂ hβ_nn hβ_sum hD₂_m hD₂_pos
  have hc_pos : 0 < p_cond := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hA_pos) hc_lo
  have hu_pos : 0 < p_uncond := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hA_pos) hu_lo
  have hrat_lo : Real.exp (-2 * δ) ≤ p_cond / p_uncond := by
    rw [le_div_iff₀ hu_pos]
    calc Real.exp (-2 * δ) * p_uncond
        ≤ Real.exp (-2 * δ) * (Real.exp δ * pB) := mul_le_mul_of_nonneg_left hu_hi (Real.exp_pos _).le
      _ = Real.exp (-δ) * pB := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ p_cond := hc_lo
  have hrat_hi : p_cond / p_uncond ≤ Real.exp (2 * δ) := by
    rw [div_le_iff₀ hu_pos]
    calc p_cond ≤ Real.exp δ * pB := hc_hi
      _ = Real.exp (2 * δ) * (Real.exp (-δ) * pB) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (2 * δ) * p_uncond := mul_le_mul_of_nonneg_left hu_lo (Real.exp_pos _).le
  -- Elementary bound: for `0 < 2 δ ≤ 1`, convexity of `exp` on `[0, 1]` + `exp 1 < 3` gives `exp(2δ) - 1 ≤ 4δ`
  have hexp_hi : Real.exp (2 * δ) - 1 ≤ 4 * δ := by
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (show (0 : ℝ) ≤ 1 - 2 * δ by linarith) (show (0 : ℝ) ≤ 2 * δ by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  have hexp_lo : 1 - Real.exp (-2 * δ) ≤ 4 * δ := by
    have h1 : 1 - 2 * δ ≤ Real.exp (-2 * δ) := by linarith [Real.add_one_le_exp (-2 * δ)]
    linarith
  refine ⟨hc_pos, hu_pos, hrat_lo, hrat_hi, ?_⟩
  rw [abs_le]
  constructor <;> linarith

/-- Direct Theorem 3.1 → Lemma 4.4 (`P792–804`) sharp-gap derivation:
invoking Theorem 3.1 (`exterior_boundary_comparison_proof E`) on `E : ExteriorComparisonSystem reg seq`
(with `0 < γ < E.ν < E.m`) gives uniform `C_ext, k0, d0` such that at separation `d = l - 1`
(`l = ⌊w / 4⌋`), for every concrete 3D Ising square-torus spectrum `(S k w, lam k w, ξ k w)`, if
the martingale patch revelation of the concrete increasing first-excited eigenfunction `ψ`
expresses the `R_k l`-step covariance `Cov_π(sgn ψ(S_0), ψ(S_{R_k l}))` via `≤ C_pat w²` small
patches where each patch's conditional vs. unconditional probabilities are two normalized mixtures
over actual boundary events in `E` sharing one common positive bulk mass `p_bulk > 0`, then
Theorem 3.1 supplies the ratio bound `|p_cond / p_uncond - 1| ≤ 4 C_ext exp(-E.ν (l - 1))`
and implies `(S k w).HasGapAtLeast γ` for all sufficiently large `k, w`! -/
theorem thm31_to_cylinder_sharp_gap_proof {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq) (γ : ℝ) (hγ0 : 0 < γ) (hγν : γ < E.ν)
    (spec : ∀ (k w : ℕ) (hw : 1 ≤ w),
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      TransferSpectrum (Fintype.card (SpinConfig (TorusRow w w (seq.R k)))) Fintype.card_pos)
    (lam : ℕ → ∀ w : ℕ, 1 ≤ w → ℝ)
    (ξ : ∀ (k w : ℕ) (hw : 1 ≤ w),
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      SpinConfig (TorusRow w w (seq.R k)) → ℝ)
    (hConcrete : ∀ (k w : ℕ) (hw : 1 ≤ w),
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      IsConcreteTorusSpectrum w w (seq.R k) (seq.β k) (seq.h k)
        (spec k w hw) (lam k w hw) (ξ k w hw))
    (C_pat : ℝ) (hCpat : 0 < C_pat) (k_pat w_pat : ℕ)
    (hpatch_martingale : ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → w_pat ≤ w →
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      let P := markovKernelOfPerron (torusTransferMatrix w w (seq.R k) (seq.β k) (seq.h k))
        (lam k w hw) (ξ k w hw)
      let π := stationaryLawOfPerron (ξ k w hw)
      let l : ℕ := w / 4
      let d : ℝ := (l : ℝ) - 1
      ∀ ψ : SpinConfig (TorusRow w w (seq.R k)) → ℝ,
        Monotone ψ → (∑ s, π s * ψ s) = 0 →
        ∃ (P_idx : Type) (_ : Fintype P_idx) (w_p : P_idx → ℝ)
          (g_p : P_idx → E.Geom k d) (A_p : P_idx → Set (E.Ω k))
          (I₁ I₂ : P_idx → Type) (_ : ∀ a, Fintype (I₁ a)) (_ : ∀ a, Fintype (I₂ a))
          (α : ∀ a, I₁ a → ℝ) (D₁ : ∀ a, I₁ a → Set (E.Ω k))
          (β : ∀ a, I₂ a → ℝ) (D₂ : ∀ a, I₂ a → Set (E.Ω k)),
          (∀ a, 0 ≤ w_p a) ∧
          (∑ a : P_idx, w_p a) ≤ C_pat * (w : ℝ) ^ 2 * (∑ s, π s * |ψ s|) ∧
          (∀ a, A_p a ∈ E.EventB k d (g_p a) ∧ 0 < (E.prob k (A_p a)).toReal) ∧
          (∀ a, (∀ i, 0 ≤ α a i) ∧ (∑ i, α a i) = 1 ∧
            (∀ i, @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d (g_p a))) (D₁ a i)) ∧
            (∀ i, 0 < (E.prob k (D₁ a i)).toReal)) ∧
          (∀ a, (∀ j, 0 ≤ β a j) ∧ (∑ j, β a j) = 1 ∧
            (∀ j, @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d (g_p a))) (D₂ a j)) ∧
            (∀ j, 0 < (E.prob k (D₂ a j)).toReal)) ∧
          (∑ s, ∑ s', π s * (P ^ (seq.R k * l)) s s' * realSgn (ψ s) * ψ s') ≤
            ∑ a : P_idx, w_p a *
              |(∑ i, α a i * ((E.prob k (A_p a ∩ D₁ a i)).toReal / (E.prob k (D₁ a i)).toReal)) /
               (∑ j, β a j * ((E.prob k (A_p a ∩ D₂ a j)).toReal / (E.prob k (D₂ a j)).toReal)) - 1|) :
    ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
      (spec k w hw).HasGapAtLeast γ := by
  obtain ⟨C_ext, k_ext, d0, hCext, hmix⟩ := thm31_two_mixture_ratio_bound_proof E
  have hν_pos : 0 < E.ν := lt_trans hγ0 hγν
  let A_c : ℝ := 4 * C_pat * C_ext * Real.exp E.ν
  have hAc_pos : 0 < A_c := by dsimp [A_c]; positivity
  -- Choose `w0` large enough so `l - 1 ≥ d0`, `2 * C_ext * exp(-E.ν (l - 1)) ≤ 1`,
  -- and `A_c * w^2 * exp(-E.ν * l) < exp(-γ * l)` (i.e. `A_c * w^2 < exp((E.ν - γ) * l)`)
  let w_d0 : ℕ := 4 * (Nat.ceil (max 0 d0) + 2)
  let w_half : ℕ := 4 * (Nat.ceil (max 0 (Real.log (2 * C_ext) / E.ν)) + 2)
  let w_exp : ℕ := max 8 (Nat.ceil (6 * A_c / ((E.ν - γ) / 8) ^ 3) + 1)
  refine ⟨max k_pat k_ext, max w_pat (max w_d0 (max w_half w_exp)), ?_⟩
  intro k w hw hk hw_ge
  let _ : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
  have hk_pat : k_pat ≤ k := le_trans (le_max_left _ _) hk
  have hk_ext : k_ext ≤ k := le_trans (le_max_right _ _) hk
  have hw_pat : w_pat ≤ w := le_trans (le_max_left _ _) hw_ge
  have hw_d0 : w_d0 ≤ w := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hw_ge)
  have hw_half : w_half ≤ w := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hw_ge))
  have hw_exp : w_exp ≤ w := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hw_ge))
  have hw8 : 8 ≤ w := le_trans (le_max_left _ _) hw_exp
  have hM2 : 2 ≤ Fintype.card (SpinConfig (TorusRow w w (seq.R k))) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    have hpos : 1 ≤ Fintype.card (TorusRow w w (seq.R k)) := Fintype.card_pos
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Fintype.card (TorusRow w w (seq.R k)) := Nat.pow_le_pow_right (by norm_num) hpos
  obtain ⟨ψ, hψ_mono, _, hψ_cent, _, hEabs_pos, hcov_id⟩ :=
    torus_increasing_first_excited_eigenfunction_proof w w (seq.R k) hw hw (seq.R_ge_three k)
      (seq.β k) (seq.h k) (seq.β_pos k) hM2 (spec k w hw) (lam k w hw) (ξ k w hw) (hConcrete k w hw)
  set l : ℕ := w / 4
  set d : ℝ := (l : ℝ) - 1
  have hl_ge_d0 : d0 ≤ d := by
    have hl1 : Nat.ceil (max 0 d0) + 2 ≤ l := by dsimp [l, w_d0] at *; omega
    have h1 : d0 ≤ (Nat.ceil (max 0 d0) : ℝ) := le_trans (le_max_right 0 d0) (Nat.le_ceil _)
    have h2 : (Nat.ceil (max 0 d0) : ℝ) + 2 ≤ (l : ℝ) := by exact_mod_cast hl1
    dsimp [d]; linarith
  have h2δ : 2 * (C_ext * Real.exp (-E.ν * d)) ≤ 1 := by
    have hl2 : Nat.ceil (max 0 (Real.log (2 * C_ext) / E.ν)) + 2 ≤ l := by dsimp [l, w_half] at *; omega
    have h1 : Real.log (2 * C_ext) / E.ν ≤ (Nat.ceil (max 0 (Real.log (2 * C_ext) / E.ν)) : ℝ) :=
      le_trans (le_max_right _ _) (Nat.le_ceil _)
    have h2 : (Nat.ceil (max 0 (Real.log (2 * C_ext) / E.ν)) : ℝ) + 2 ≤ (l : ℝ) := by exact_mod_cast hl2
    have h3 : Real.log (2 * C_ext) / E.ν ≤ d := by dsimp [d]; linarith
    have h4 : Real.log (2 * C_ext) ≤ E.ν * d := by linarith [(div_le_iff₀ hν_pos).mp h3]
    have h5 : 2 * C_ext ≤ Real.exp (E.ν * d) := by
      rw [← Real.exp_log (by positivity : 0 < 2 * C_ext)]
      exact Real.exp_le_exp.mpr h4
    have h6 : Real.exp (E.ν * d) * Real.exp (-E.ν * d) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-E.ν * d)]
  obtain ⟨P_idx, _, w_p, g_p, A_p, I₁, I₂, _, _, α, D₁, β, D₂,
    hwp_nn, hwp_sum, hA_p, hα_p, hβ_p, hcov_le⟩ :=
    hpatch_martingale k w hw hk_pat hw_pat ψ hψ_mono hψ_cent
  set g := (spec k w hw).firstPositiveEig hM2
  have hcov_ub : Real.exp (-g * (l : ℝ)) * (∑ s, stationaryLawOfPerron (ξ k w hw) s * |ψ s|) ≤
      A_c * (w : ℝ) ^ 2 * Real.exp (-E.ν * (l : ℝ)) *
        (∑ s, stationaryLawOfPerron (ξ k w hw) s * |ψ s|) := by
    rw [← hcov_id l]
    have hterm_le : ∀ a : P_idx,
        |(∑ i, α a i * ((E.prob k (A_p a ∩ D₁ a i)).toReal / (E.prob k (D₁ a i)).toReal)) /
         (∑ j, β a j * ((E.prob k (A_p a ∩ D₂ a j)).toReal / (E.prob k (D₂ a j)).toReal)) - 1| ≤
        4 * (C_ext * Real.exp (-E.ν * d)) := fun a =>
      (hmix k d hk_ext hl_ge_d0 h2δ (g_p a) (A_p a) (hA_p a).1 (hA_p a).2
        (α a) (D₁ a) (β a) (D₂ a)
        (hα_p a).1 (hα_p a).2.1 (hα_p a).2.2.1 (hα_p a).2.2.2
        (hβ_p a).1 (hβ_p a).2.1 (hβ_p a).2.2.1 (hβ_p a).2.2.2).2.2.2.2
    have hsum_le : (∑ a : P_idx, w_p a *
          |(∑ i, α a i * ((E.prob k (A_p a ∩ D₁ a i)).toReal / (E.prob k (D₁ a i)).toReal)) /
           (∑ j, β a j * ((E.prob k (A_p a ∩ D₂ a j)).toReal / (E.prob k (D₂ a j)).toReal)) - 1|) ≤
        (∑ a : P_idx, w_p a) * (4 * (C_ext * Real.exp (-E.ν * d))) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hterm_le a) (hwp_nn a)
    have hexp_d : Real.exp (-E.ν * d) = Real.exp E.ν * Real.exp (-E.ν * (l : ℝ)) := by
      rw [← Real.exp_add]; congr 1; dsimp [d]; ring
    calc _ ≤ (∑ a : P_idx, w_p a) * (4 * (C_ext * Real.exp (-E.ν * d))) := le_trans hcov_le hsum_le
      _ ≤ (C_pat * (w : ℝ) ^ 2 * (∑ s, stationaryLawOfPerron (ξ k w hw) s * |ψ s|)) *
            (4 * (C_ext * Real.exp (-E.ν * d))) :=
          mul_le_mul_of_nonneg_right hwp_sum (by positivity)
      _ = A_c * (w : ℝ) ^ 2 * Real.exp (-E.ν * (l : ℝ)) *
            (∑ s, stationaryLawOfPerron (ξ k w hw) s * |ψ s|) := by
          rw [hexp_d]; dsimp [A_c]; ring
  have hexp_cmp : Real.exp (-g * (l : ℝ)) ≤ A_c * (w : ℝ) ^ 2 * Real.exp (-E.ν * (l : ℝ)) :=
    le_of_mul_le_mul_right hcov_ub hEabs_pos
  -- Show `A_c * w^2 < exp((E.ν - γ) * l)` via `x^3 / 6 ≤ exp x`, forcing `γ ≤ g`
  have hl_ge : (w : ℝ) / 8 ≤ (l : ℝ) := by
    have h1 : w ≤ 4 * l + 3 := by dsimp [l]; omega
    have h2 : (8 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw8
    have h3 : (w : ℝ) ≤ 4 * (l : ℝ) + 3 := by exact_mod_cast h1
    linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by
    have h2 : (8 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw8
    linarith
  have hAc_lt : A_c * (w : ℝ) ^ 2 < Real.exp ((E.ν - γ) * (l : ℝ)) := by
    let α_r : ℝ := (E.ν - γ) / 8
    have hα_pos : 0 < α_r := by dsimp [α_r]; linarith
    have hw_ceil : 6 * A_c / α_r ^ 3 < (w : ℝ) := by
      have h1 : Nat.ceil (6 * A_c / α_r ^ 3) + 1 ≤ w := le_trans (le_max_right _ _) hw_exp
      have h2 : 6 * A_c / α_r ^ 3 ≤ (Nat.ceil (6 * A_c / α_r ^ 3) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (6 * A_c / α_r ^ 3) : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast h1
      linarith
    have hx_le : α_r * (w : ℝ) ≤ (E.ν - γ) * (l : ℝ) := by
      dsimp [α_r]; nlinarith
    have hcube : (α_r * (w : ℝ)) ^ 3 / 6 ≤ Real.exp (α_r * (w : ℝ)) := by
      have hx0 : 0 ≤ α_r * (w : ℝ) := by positivity
      have hsum := Real.sum_le_exp_of_nonneg hx0 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have h1 : 0 ≤ (α_r * (w : ℝ)) ^ 2 / 2 := by positivity
      linarith
    have hstrict : A_c * (w : ℝ) ^ 2 < (α_r * (w : ℝ)) ^ 3 / 6 := by
      have h1 : 6 * A_c < α_r ^ 3 * (w : ℝ) := by
        have := (div_lt_iff₀ (pow_pos hα_pos 3)).mp hw_ceil; linarith
      have hw2_pos : 0 < (w : ℝ) ^ 2 := by
        have : (8 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw8
        positivity
      have h2 := mul_lt_mul_of_pos_right h1 hw2_pos
      nlinarith [show (α_r * (w : ℝ)) ^ 3 = α_r ^ 3 * (w : ℝ) * (w : ℝ) ^ 2 by ring]
    exact lt_of_lt_of_le hstrict (le_trans hcube (Real.exp_le_exp.mpr hx_le))
  have hg_ge_γ : γ ≤ g := by
    have hlt : Real.exp (-g * (l : ℝ)) < Real.exp (-γ * (l : ℝ)) := by
      calc Real.exp (-g * (l : ℝ))
          ≤ A_c * (w : ℝ) ^ 2 * Real.exp (-E.ν * (l : ℝ)) := hexp_cmp
        _ < Real.exp ((E.ν - γ) * (l : ℝ)) * Real.exp (-E.ν * (l : ℝ)) :=
            mul_lt_mul_of_pos_right hAc_lt (Real.exp_pos _)
        _ = Real.exp (-γ * (l : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have h1 := Real.exp_lt_exp.mp hlt
    nlinarith
  intro i hi
  have hle : g ≤ (spec k w hw).E i :=
    Finset.inf'_le (spec k w hw).E (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  linarith

end IsingStableParticles.Proofs
