-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Proofs.BulkExterior
public import IsingStableParticles.Proofs.FiniteIsing

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open MeasureTheory
open scoped BigOperators

/-!
# Section 2 Closure: Field Tilt `(2.1)`, Cutoff Coupling, Lipschitz Cylinder Dominance & Theorem 2.1

Closes Section 2 (Section 2.1–2.3):

1. **Field-tilt integration → centered log-Laplace proxy `(2.1)` (`Clause 1`, standalone):**
 - Twice-differentiable tilt lemma: if `ψ 0 = 0`, `ψ' 0 = 0`, `HasDerivAt ψ (ψ' s) s`, and
 `HasDerivAt ψ' (ψ'' s) s` with `ψ'' s ≤ V_maj` on `[0, 1]`, proves `ψ 1 ≤ (1 / 2) * V_maj`.
 - Concrete finite-Ising realization: on any `M : FiniteIsingModel V` tilted by
 `h_s(i) = M.h i + s * c i`, proves the centered log-Laplace function
 `ψ_M(s) = log E_M[exp(s (F - E_M F))]` (`F(σ) = ∑ i, c i * spinVal (σ i)`) has exact first
 derivative `E_{M_s}[F] - E_M[F]` and second derivative `Var_{M_s}(F)`, so
 `∀ s ∈ [0, 1], M_s.cov F F ≤ V_maj` implies `ψ_M 1 ≤ (1 / 2) * V_maj`.

2. **Coordinatewise Lipschitz cylinder covariance dominance via FKG (`Clause 2`, standalone):**
 For any `M : FiniteIsingModel V`, nonnegative weights `a b : V → ℝ`, and `F G : SpinConfig V → ℝ`
 obeying coordinatewise flip bounds `|F (Function.update σ i true) - F (Function.update σ i false)| ≤ 2 * a i`
 and `|G (Function.update σ j true) - G (Function.update σ j false)| ≤ 2 * b j`, proves
 `L_a ± F` and `L_b ± G` are `Monotone`, applies FKG (`finite_ising_fkg_and_odds_monotone_proof`)
 to all four sign combinations, and derives
 `|M.cov F G| ≤ M.cov L_a L_b = ∑ i, ∑ j, a i * b j * M.cov (σ_i) (σ_j)` (`P321–327`).

3. **Cutoff characteristic-function coupling error & short-distance 4th-cumulant comparison (`Clause 3`, standalone):**
 - Proves `‖Complex.exp (I * x) - Complex.exp (I * y)‖ ≤ |x - y|` and on any probability space
 `‖∫ exp(I X) ∂μ - ∫ exp(I Y) ∂μ‖ ≤ ∫ |X - Y| ∂μ`, deriving uniform `cutoff_err` from
 `∫ |X_R - X_{R, M}| ∂μ ≤ e M → 0`.
 - Proves short-distance 4th-cumulant invariance: if `b_n^{4 Δ} κ₄(A_n) → crit ≠ 0` and the
 `1..4`-th moments of `b_n^Δ B_n` match `b_n^Δ A_n` asymptotically (`|m_k(B_n) - m_k(A_n)| → 0`
 with `m_k(A_n)` bounded), then `b_n^{4 Δ} κ₄(B_n) → crit ≠ 0`.

4. **Direct Section 2 closure constructing `BulkScalingSystem reg seq PhysSpace` & proving Theorem 2.1 (`Clause 4`):**
 Assembles Clauses 1–3 into an actual `bulk : BulkScalingSystem reg seq PhysSpace` (deriving
 `cutoff_err`, `logLaplace_R_le_maj`, `shortDist_fourthCumulant_tendsto`, and invoking
 `bulk_scaling_limit_proof bulk`), keeping nuclear-space continuity (`LIBRARY`), uniform
 integrability (`LIBRARY`), and cited `Hot`/`Mag`/`Huang`/`DSS` lattice estimates explicit.
-/

/-! ### Part 1: Field-tilt second-derivative integration & concrete `FiniteIsingModel` tilt -/

private lemma tilt_integrate_twice {ψ ψ' : ℝ → ℝ} {V_maj : ℝ}
    (h0 : ψ 0 = 0) (hd0 : ψ' 0 = 0)
    (hderiv1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s)
    (hderiv2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ d2 : ℝ, HasDerivAt ψ' d2 s ∧ d2 ≤ V_maj) :
    ψ 1 ≤ (1 / 2 : ℝ) * V_maj := by
  -- Step 1: `g(s) = V_maj * s - ψ'(s)` is nondecreasing on `[0, 1]`, so `ψ'(s) ≤ V_maj * s`
  let g : ℝ → ℝ := fun s => V_maj * s - ψ' s
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := fun s hs => by
    obtain ⟨d2, hd2, _⟩ := hderiv2 s hs
    exact ((continuousAt_const.mul continuousAt_id).sub hd2.continuousAt).continuousWithinAt
  have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont ?_ ?_
    · intro s hs
      obtain ⟨d2, hd2, _⟩ := hderiv2 s (interior_subset hs)
      have hdg : HasDerivAt g (V_maj - d2) s := by
        simpa using ((hasDerivAt_id s).const_mul V_maj).fun_sub hd2
      exact hdg.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨d2, hd2, hle⟩ := hderiv2 s (interior_subset hs)
      have hdg : HasDerivAt g (V_maj - d2) s := by
        simpa using ((hasDerivAt_id s).const_mul V_maj).fun_sub hd2
      rw [hdg.deriv]
      linarith
  have hψ'_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ' s ≤ V_maj * s := by
    intro s hs
    have h := hg_mono (Set.left_mem_Icc.mpr zero_le_one) hs hs.1
    dsimp only [g] at h
    rw [mul_zero, hd0, sub_zero] at h
    linarith
  -- Step 2: `h(s) = (1/2) * V_maj * s^2 - ψ(s)` is nondecreasing on `[0, 1]`
  let h : ℝ → ℝ := fun s => (1 / 2 : ℝ) * V_maj * s ^ 2 - ψ s
  have hh_cont : ContinuousOn h (Set.Icc 0 1) := fun s hs =>
    (((continuousAt_const.mul (continuousAt_id.pow 2))).sub
      (hderiv1 s hs).continuousAt).continuousWithinAt
  have hh_mono : MonotoneOn h (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hh_cont ?_ ?_
    · intro s hs
      have hdh : HasDerivAt h (V_maj * s - ψ' s) s := by
        have hp : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * V_maj * x ^ 2) (V_maj * s) s := by
          have h1 := (hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * V_maj)
          convert h1 using 1; ring
        exact hp.fun_sub (hderiv1 s (interior_subset hs))
      exact hdh.differentiableAt.differentiableWithinAt
    · intro s hs
      have hdh : HasDerivAt h (V_maj * s - ψ' s) s := by
        have hp : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * V_maj * x ^ 2) (V_maj * s) s := by
          have h1 := (hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * V_maj)
          convert h1 using 1; ring
        exact hp.fun_sub (hderiv1 s (interior_subset hs))
      rw [hdh.deriv]
      linarith [hψ'_le s (interior_subset hs)]
  have h01 := hh_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp only [h] at h01
  rw [h0] at h01
  linarith

/-- Concrete finite-Ising field tilt: tilting `M` by `s * c` gives centered log-Laplace
`ψ_M(1) = log E_M[exp(F - E_M F)] ≤ (1 / 2) * V_maj` whenever `Var_{M_s}(F) ≤ V_maj` on `[0, 1]`. -/
private lemma finiteIsing_field_tilt_logLaplace_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (c : V → ℝ) (V_maj : ℝ)
    (hvar_tilt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let M_s : FiniteIsingModel V :=
        { J := M.J, J_symm := M.J_symm, J_nonneg := M.J_nonneg, J_diag := M.J_diag,
          h := fun i => M.h i + s * c i }
      let F : SpinConfig V → ℝ := fun σ => ∑ i : V, c i * spinVal (σ i)
      M_s.cov F F ≤ V_maj) :
    let F : SpinConfig V → ℝ := fun σ => ∑ i : V, c i * spinVal (σ i)
    Real.log (M.expect (fun σ => Real.exp (F σ - M.expect F))) ≤ (1 / 2 : ℝ) * V_maj := by
  intro F
  let μ0 : ℝ := M.expect F
  let M_tilt : ℝ → FiniteIsingModel V := fun s =>
    { J := M.J, J_symm := M.J_symm, J_nonneg := M.J_nonneg, J_diag := M.J_diag,
      h := fun i => M.h i + s * c i }
  have hZ0_pos : 0 < M.partFn := by
    unfold FiniteIsingModel.partFn FiniteIsingModel.weight
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩
  have hH_tilt : ∀ (s : ℝ) (σ : SpinConfig V),
      (M_tilt s).hamiltonian σ = M.hamiltonian σ + s * F σ := by
    intro s σ
    unfold FiniteIsingModel.hamiltonian
    dsimp only [M_tilt, F]
    have hsum : (∑ i : V, (M.h i + s * c i) * spinVal (σ i)) =
        (∑ i : V, M.h i * spinVal (σ i)) + s * (∑ i : V, c i * spinVal (σ i)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]; ring
  have hw_tilt : ∀ (s : ℝ) (σ : SpinConfig V),
      (M_tilt s).weight σ = M.weight σ * Real.exp (s * F σ) := by
    intro s σ
    unfold FiniteIsingModel.weight
    rw [hH_tilt s σ, Real.exp_add]
  let Zs : ℝ → ℝ := fun s => (M_tilt s).partFn
  have hZs_pos : ∀ s : ℝ, 0 < Zs s := fun s => by
    unfold Zs FiniteIsingModel.partFn FiniteIsingModel.weight
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩
  -- Derivative of `∑ σ, M.weight σ * exp (s * F σ) * g σ` is `∑ σ, M.weight σ * exp (s * F σ) * (F σ * g σ)`
  have hderiv_weighted : ∀ (g : SpinConfig V → ℝ) (s : ℝ),
      HasDerivAt (fun t : ℝ => ∑ σ : SpinConfig V, (M_tilt t).weight σ * g σ)
        (∑ σ : SpinConfig V, (M_tilt s).weight σ * (F σ * g σ)) s := by
    intro g s
    have hfun : (fun t : ℝ => ∑ σ : SpinConfig V, (M_tilt t).weight σ * g σ) =
        fun t : ℝ => ∑ σ : SpinConfig V, M.weight σ * Real.exp (t * F σ) * g σ := by
      funext t; refine Finset.sum_congr rfl fun σ _ => by rw [hw_tilt t σ]
    rw [hfun]
    have hterm : ∀ σ ∈ (Finset.univ : Finset (SpinConfig V)),
        HasDerivAt (fun t : ℝ => M.weight σ * Real.exp (t * F σ) * g σ)
          ((M_tilt s).weight σ * (F σ * g σ)) s := by
      intro σ _
      have he : HasDerivAt (fun t : ℝ => Real.exp (t * F σ)) (Real.exp (s * F σ) * F σ) s := by
        have h1 := ((hasDerivAt_id s).mul_const (F σ)).exp
        simpa using h1
      have hm := (he.const_mul (M.weight σ)).mul_const (g σ)
      convert hm using 1
      rw [hw_tilt s σ]; ring
    exact HasDerivAt.fun_sum hterm
  -- Define `ψ(s) = log (Zs s / M.partFn) - s * μ0`
  let ψ : ℝ → ℝ := fun s => Real.log (Zs s) - Real.log M.partFn - s * μ0
  let ψ' : ℝ → ℝ := fun s => (M_tilt s).expect F - μ0
  have hZs_0 : Zs 0 = M.partFn := by
    unfold Zs FiniteIsingModel.partFn
    refine Finset.sum_congr rfl fun σ _ => by rw [hw_tilt 0 σ]; simp
  have hMtilt_0 : (M_tilt 0).expect F = μ0 := by
    dsimp only [μ0]
    unfold FiniteIsingModel.expect FiniteIsingModel.prob
    refine Finset.sum_congr rfl fun σ _ => by
      have h1 : (M_tilt 0).weight σ = M.weight σ := by rw [hw_tilt 0 σ]; simp
      have h2 : (M_tilt 0).partFn = M.partFn := hZs_0
      rw [h1, h2]
  have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; rw [hZs_0]; ring
  have hψ'0 : ψ' 0 = 0 := by dsimp only [ψ']; rw [hMtilt_0]; ring
  have hderiv_Zs : ∀ s : ℝ, HasDerivAt Zs (∑ σ : SpinConfig V, (M_tilt s).weight σ * F σ) s := by
    intro s
    have h := hderiv_weighted (fun _ => (1 : ℝ)) s
    have hf1 : (fun t : ℝ => ∑ σ : SpinConfig V, (M_tilt t).weight σ * (1 : ℝ)) = Zs := by
      funext t; unfold Zs FiniteIsingModel.partFn; simp
    have hf2 : (∑ σ : SpinConfig V, (M_tilt s).weight σ * (F σ * 1)) =
        ∑ σ : SpinConfig V, (M_tilt s).weight σ * F σ := by simp
    rwa [hf1, hf2] at h
  have hderiv1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s := by
    intro s _
    have hlog : HasDerivAt (fun t : ℝ => Real.log (Zs t))
        ((∑ σ : SpinConfig V, (M_tilt s).weight σ * F σ) / Zs s) s :=
      (hderiv_Zs s).log (hZs_pos s).ne'
    have hlin : HasDerivAt (fun t : ℝ => t * μ0) μ0 s := by
      simpa using (hasDerivAt_id s).mul_const μ0
    have htot : HasDerivAt ψ ((∑ σ : SpinConfig V, (M_tilt s).weight σ * F σ) / Zs s - μ0) s := by
      exact (hlog.sub_const (Real.log M.partFn)).fun_sub hlin
    have heq : (∑ σ : SpinConfig V, (M_tilt s).weight σ * F σ) / Zs s = (M_tilt s).expect F := by
      unfold FiniteIsingModel.expect FiniteIsingModel.prob Zs
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rwa [heq] at htot
  have hderiv2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ' ((M_tilt s).cov F F) s := by
    intro s _
    have hnum : HasDerivAt (fun t : ℝ => ∑ σ : SpinConfig V, (M_tilt t).weight σ * F σ)
        (∑ σ : SpinConfig V, (M_tilt s).weight σ * (F σ * F σ)) s :=
      hderiv_weighted F s
    have hquot := hnum.fun_div (hderiv_Zs s) (hZs_pos s).ne'
    have hfun : (fun t : ℝ => (∑ σ : SpinConfig V, (M_tilt t).weight σ * F σ) / Zs t) =
        fun t => (M_tilt t).expect F := by
      funext t
      unfold FiniteIsingModel.expect FiniteIsingModel.prob Zs
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hfun] at hquot
    have hsub := hquot.sub_const μ0
    convert hsub using 1
    unfold FiniteIsingModel.cov FiniteIsingModel.expect FiniteIsingModel.prob Zs
    have hZ_ne : (M_tilt s).partFn ≠ 0 := (hZs_pos s).ne'
    have hS1 : (∑ σ : SpinConfig V, (M_tilt s).weight σ / (M_tilt s).partFn * F σ) =
        (∑ σ : SpinConfig V, (M_tilt s).weight σ * F σ) / (M_tilt s).partFn := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => by ring
    have hS2 : (∑ σ : SpinConfig V, (M_tilt s).weight σ / (M_tilt s).partFn * (F σ * F σ)) =
        (∑ σ : SpinConfig V, (M_tilt s).weight σ * (F σ * F σ)) / (M_tilt s).partFn := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hS1, hS2]
    field_simp [hZ_ne]
  have hψ1_le : ψ 1 ≤ (1 / 2 : ℝ) * V_maj :=
    tilt_integrate_twice hψ0 hψ'0 hderiv1 (fun s hs => ⟨(M_tilt s).cov F F, hderiv2 s hs, hvar_tilt s hs⟩)
  -- Identify `ψ 1 = Real.log (M.expect (fun σ => Real.exp (F σ - μ0)))`
  have hψ1_eq : ψ 1 = Real.log (M.expect (fun σ => Real.exp (F σ - μ0))) := by
    have hsum_eq : M.expect (fun σ => Real.exp (F σ - μ0)) =
        (Zs 1 / M.partFn) * Real.exp (-μ0) := by
      unfold FiniteIsingModel.expect FiniteIsingModel.prob Zs FiniteIsingModel.partFn
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp only
      rw [hw_tilt 1 σ, one_mul, sub_eq_add_neg, Real.exp_add]
      ring
    rw [hsum_eq, Real.log_mul (div_pos (hZs_pos 1) hZ0_pos).ne' (Real.exp_pos _).ne',
        Real.log_div (hZs_pos 1).ne' hZ0_pos.ne', Real.log_exp]
    dsimp only [ψ]
    ring
  rwa [← hψ1_eq]

/-! ### Part 2: Coordinatewise Lipschitz cylinder covariance dominance via FKG -/

private lemma monotone_of_coord_step {V : Type*} [Fintype V] [DecidableEq V]
    (h : SpinConfig V → ℝ)
    (hstep : ∀ (σ : SpinConfig V) (i : V), h (Function.update σ i false) ≤ h (Function.update σ i true)) :
    Monotone h := by
  intro σ₁ σ₂ hle
  -- Induct on the cardinality of `{i | σ₁ i ≠ σ₂ i}`
  suffices ∀ n : ℕ, ∀ σ₁ σ₂ : SpinConfig V, σ₁ ≤ σ₂ →
      (Finset.univ.filter (fun i : V => σ₁ i ≠ σ₂ i)).card = n → h σ₁ ≤ h σ₂ by
    exact this _ σ₁ σ₂ hle rfl
  intro n
  induction n with
  | zero =>
    intro σ₁ σ₂ _ hcard
    have hempty : Finset.univ.filter (fun i : V => σ₁ i ≠ σ₂ i) = ∅ :=
      Finset.card_eq_zero.mp hcard
    have heq : σ₁ = σ₂ := by
      funext i
      by_contra hne
      have : i ∈ Finset.univ.filter (fun i : V => σ₁ i ≠ σ₂ i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    rw [heq]
  | succ k ih =>
    intro σ₁ σ₂ hle hcard
    have hne : (Finset.univ.filter (fun i : V => σ₁ i ≠ σ₂ i)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    have hdiff_i : σ₁ i ≠ σ₂ i := (Finset.mem_filter.mp hi).2
    have hσ1_i : σ₁ i = false := by
      cases h1 : σ₁ i
      · rfl
      · have hle_i : σ₁ i ≤ σ₂ i := hle i
        rw [h1] at hle_i
        cases h2 : σ₂ i
        · rw [h2] at hle_i; exact absurd hle_i (by decide)
        · rw [h1, h2] at hdiff_i; exact absurd rfl hdiff_i
    have hσ2_i : σ₂ i = true := by
      cases h2 : σ₂ i
      · rw [hσ1_i, h2] at hdiff_i; exact absurd rfl hdiff_i
      · rfl
    let σmid : SpinConfig V := Function.update σ₁ i true
    have hσ1_eq : σ₁ = Function.update σ₁ i false := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [hσ1_i]
      · simp [hj]
    have hstep1 : h σ₁ ≤ h σmid := by
      conv_lhs => rw [hσ1_eq]
      exact hstep σ₁ i
    have hmid_le : σmid ≤ σ₂ := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [σmid, hσ2_i]
      · simp [σmid, hj, hle j]
    have hfilt_eq : Finset.univ.filter (fun j : V => σmid j ≠ σ₂ j) =
        (Finset.univ.filter (fun j : V => σ₁ j ≠ σ₂ j)).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hj : j = i
      · subst hj; simp [σmid, hσ2_i]
      · simp [σmid, hj]
    have hcard_mid : (Finset.univ.filter (fun j : V => σmid j ≠ σ₂ j)).card = k := by
      rw [hfilt_eq, Finset.card_erase_of_mem hi, hcard]; omega
    exact le_trans hstep1 (ih σmid σ₂ hmid_le hcard_mid)

private lemma finiteIsing_lipschitz_cov_le_linear_cov
    {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V)
    (a b : V → ℝ) (F G : SpinConfig V → ℝ)
    (hF_lip : ∀ (σ : SpinConfig V) (i : V),
      |F (Function.update σ i true) - F (Function.update σ i false)| ≤ 2 * a i)
    (hG_lip : ∀ (σ : SpinConfig V) (j : V),
      |G (Function.update σ j true) - G (Function.update σ j false)| ≤ 2 * b j) :
    let L_a : SpinConfig V → ℝ := fun σ => ∑ i : V, a i * spinVal (σ i)
    let L_b : SpinConfig V → ℝ := fun σ => ∑ j : V, b j * spinVal (σ j)
    |M.cov F G| ≤ M.cov L_a L_b ∧
    M.cov L_a L_b =
      ∑ i : V, ∑ j : V, a i * b j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) := by
  intro L_a L_b
  have hLa_step : ∀ (σ : SpinConfig V) (i : V),
      L_a (Function.update σ i true) - L_a (Function.update σ i false) = 2 * a i := by
    intro σ i
    dsimp only [L_a]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [spinVal]; ring
    · intro j _ hji; simp [hji]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hLb_step : ∀ (σ : SpinConfig V) (j : V),
      L_b (Function.update σ j true) - L_b (Function.update σ j false) = 2 * b j := by
    intro σ j
    dsimp only [L_b]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp [spinVal]; ring
    · intro i _ hij; simp [hij]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hm_a_add : Monotone (fun σ => L_a σ + F σ) := monotone_of_coord_step _ fun σ i => by
    have h1 := hLa_step σ i
    have h2 := (abs_le.mp (hF_lip σ i)).1
    linarith
  have hm_a_sub : Monotone (fun σ => L_a σ - F σ) := monotone_of_coord_step _ fun σ i => by
    have h1 := hLa_step σ i
    have h2 := (abs_le.mp (hF_lip σ i)).2
    linarith
  have hm_b_add : Monotone (fun σ => L_b σ + G σ) := monotone_of_coord_step _ fun σ j => by
    have h1 := hLb_step σ j
    have h2 := (abs_le.mp (hG_lip σ j)).1
    linarith
  have hm_b_sub : Monotone (fun σ => L_b σ - G σ) := monotone_of_coord_step _ fun σ j => by
    have h1 := hLb_step σ j
    have h2 := (abs_le.mp (hG_lip σ j)).2
    linarith
  -- Bilinearity of `M.cov`
  have hcov_add_left : ∀ f₁ f₂ g : SpinConfig V → ℝ,
      M.cov (fun σ => f₁ σ + f₂ σ) g = M.cov f₁ g + M.cov f₂ g := by
    intro f₁ f₂ g
    unfold FiniteIsingModel.cov FiniteIsingModel.expect
    have h1 : (∑ σ, M.prob σ * ((f₁ σ + f₂ σ) * g σ)) =
        (∑ σ, M.prob σ * (f₁ σ * g σ)) + (∑ σ, M.prob σ * (f₂ σ * g σ)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
    have h2 : (∑ σ, M.prob σ * (f₁ σ + f₂ σ)) =
        (∑ σ, M.prob σ * f₁ σ) + (∑ σ, M.prob σ * f₂ σ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [h1, h2]; ring
  have hcov_sub_left : ∀ f₁ f₂ g : SpinConfig V → ℝ,
      M.cov (fun σ => f₁ σ - f₂ σ) g = M.cov f₁ g - M.cov f₂ g := by
    intro f₁ f₂ g
    unfold FiniteIsingModel.cov FiniteIsingModel.expect
    have h1 : (∑ σ, M.prob σ * ((f₁ σ - f₂ σ) * g σ)) =
        (∑ σ, M.prob σ * (f₁ σ * g σ)) - (∑ σ, M.prob σ * (f₂ σ * g σ)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
    have h2 : (∑ σ, M.prob σ * (f₁ σ - f₂ σ)) =
        (∑ σ, M.prob σ * f₁ σ) - (∑ σ, M.prob σ * f₂ σ) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [h1, h2]; ring
  have hcov_add_right : ∀ f g₁ g₂ : SpinConfig V → ℝ,
      M.cov f (fun σ => g₁ σ + g₂ σ) = M.cov f g₁ + M.cov f g₂ := by
    intro f g₁ g₂
    unfold FiniteIsingModel.cov FiniteIsingModel.expect
    have h1 : (∑ σ, M.prob σ * (f σ * (g₁ σ + g₂ σ))) =
        (∑ σ, M.prob σ * (f σ * g₁ σ)) + (∑ σ, M.prob σ * (f σ * g₂ σ)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
    have h2 : (∑ σ, M.prob σ * (g₁ σ + g₂ σ)) =
        (∑ σ, M.prob σ * g₁ σ) + (∑ σ, M.prob σ * g₂ σ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [h1, h2]; ring
  have hcov_sub_right : ∀ f g₁ g₂ : SpinConfig V → ℝ,
      M.cov f (fun σ => g₁ σ - g₂ σ) = M.cov f g₁ - M.cov f g₂ := by
    intro f g₁ g₂
    unfold FiniteIsingModel.cov FiniteIsingModel.expect
    have h1 : (∑ σ, M.prob σ * (f σ * (g₁ σ - g₂ σ))) =
        (∑ σ, M.prob σ * (f σ * g₁ σ)) - (∑ σ, M.prob σ * (f σ * g₂ σ)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
    have h2 : (∑ σ, M.prob σ * (g₁ σ - g₂ σ)) =
        (∑ σ, M.prob σ * g₁ σ) - (∑ σ, M.prob σ * g₂ σ) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [h1, h2]; ring
  have hpp := (finite_ising_fkg_and_odds_monotone_proof M).1 _ _ hm_a_add hm_b_add
  have hmm := (finite_ising_fkg_and_odds_monotone_proof M).1 _ _ hm_a_sub hm_b_sub
  have hpm := (finite_ising_fkg_and_odds_monotone_proof M).1 _ _ hm_a_add hm_b_sub
  have hmp := (finite_ising_fkg_and_odds_monotone_proof M).1 _ _ hm_a_sub hm_b_add
  rw [hcov_add_left, hcov_add_right, hcov_add_right] at hpp
  rw [hcov_sub_left, hcov_sub_right, hcov_sub_right] at hmm
  rw [hcov_add_left, hcov_sub_right, hcov_sub_right] at hpm
  rw [hcov_sub_left, hcov_add_right, hcov_add_right] at hmp
  constructor
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · -- Expand `M.cov L_a L_b = ∑ i, ∑ j, a i * b j * M.cov (σ_i) (σ_j)`
    unfold FiniteIsingModel.cov FiniteIsingModel.expect
    dsimp only [L_a, L_b]
    have h1 : (∑ σ : SpinConfig V, M.prob σ *
          ((∑ i : V, a i * spinVal (σ i)) * (∑ j : V, b j * spinVal (σ j)))) =
        ∑ i : V, ∑ j : V, a i * b j *
          (∑ σ : SpinConfig V, M.prob σ * (spinVal (σ i) * spinVal (σ j))) := by
      have hinner : ∀ σ : SpinConfig V,
          M.prob σ * ((∑ i : V, a i * spinVal (σ i)) * (∑ j : V, b j * spinVal (σ j))) =
          ∑ i : V, ∑ j : V, a i * b j * (M.prob σ * (spinVal (σ i) * spinVal (σ j))) := by
        intro σ
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
    have h2 : (∑ σ : SpinConfig V, M.prob σ * (∑ i : V, a i * spinVal (σ i))) =
        ∑ i : V, a i * (∑ σ : SpinConfig V, M.prob σ * spinVal (σ i)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun σ _ => by ring
    have h3 : (∑ σ : SpinConfig V, M.prob σ * (∑ j : V, b j * spinVal (σ j))) =
        ∑ j : V, b j * (∑ σ : SpinConfig V, M.prob σ * spinVal (σ j)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun σ _ => by ring
    rw [h1, h2, h3, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring

/-! ### Part 3: Cutoff characteristic-function coupling bound & short-distance 4th-cumulant transfer -/

private lemma norm_cexp_I_mul_sub_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have h1 : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    rw [Complex.ofReal_sub, mul_sub]
    ring
  rw [h1, norm_mul, mul_comm Complex.I (y : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  let t : ℝ := x - y
  have hre : (Complex.exp (Complex.I * (t : ℂ)) - 1).re = Real.cos t - 1 := by
    rw [Complex.sub_re, Complex.one_re, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp (Complex.I * (t : ℂ)) - 1).im = Real.sin t := by
    rw [Complex.sub_im, Complex.one_im, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_im,
        sub_zero]
  have hsin_le_abs : ∀ u : ℝ, |Real.sin u| ≤ |u| := by
    intro u
    have hnn_case : ∀ v : ℝ, 0 ≤ v → Real.sin v ≤ v := by
      intro v hv
      have hmono : MonotoneOn (fun z : ℝ => z - Real.sin z) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (continuous_id.sub Real.continuous_sin).continuousOn
          (fun z _ => ((hasDerivAt_id' z).fun_sub (Real.hasDerivAt_sin z)).differentiableAt.differentiableWithinAt)
          (fun z _ => by
            rw [((hasDerivAt_id' z).fun_sub (Real.hasDerivAt_sin z)).deriv]
            linarith [Real.cos_le_one z])
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) hv hv
      simp only [Real.sin_zero, sub_zero] at h0
      linarith
    have hneg_case : ∀ v : ℝ, 0 ≤ v → -v ≤ Real.sin v := by
      intro v hv
      have hmono : MonotoneOn (fun z : ℝ => z + Real.sin z) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (continuous_id.add Real.continuous_sin).continuousOn
          (fun z _ => ((hasDerivAt_id' z).fun_add (Real.hasDerivAt_sin z)).differentiableAt.differentiableWithinAt)
          (fun z _ => by
            rw [((hasDerivAt_id' z).fun_add (Real.hasDerivAt_sin z)).deriv]
            linarith [Real.neg_one_le_cos z])
      have h0 := hmono (Set.mem_Ici.mpr le_rfl) hv hv
      simp only [Real.sin_zero, add_zero] at h0
      linarith
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]; exact abs_le.mpr ⟨hneg_case u hu, hnn_case u hu⟩
    · have hpos : 0 ≤ -u := by linarith
      rw [abs_of_neg hu]
      have h1 : |Real.sin (-u)| ≤ -u := abs_le.mpr ⟨hneg_case (-u) hpos, hnn_case (-u) hpos⟩
      rwa [Real.sin_neg, abs_neg] at h1
  have hsq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 ≤ t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have htrig : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        4 * (Real.sin (t / 2)) ^ 2 := by
      have h1 := Real.cos_two_mul (t / 2)
      have h2 := Real.sin_sq_add_cos_sq (t / 2)
      have h3 := Real.sin_sq_add_cos_sq t
      have h2t : 2 * (t / 2) = t := by ring
      rw [h2t] at h1
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (t / 2)| ≤ |t / 2| := hsin_le_abs (t / 2)
    have hsin_sq : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg _) hsin
      simpa [sq, sq_abs] using this
    linarith
  have habs_sq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rwa [sq_abs]
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (t : ℂ)) - 1), abs_nonneg t]

private lemma charFn_diff_le_expect_abs
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ)
    (hX_int : Integrable (fun ω => Complex.exp (Complex.I * (X ω : ℂ))) μ)
    (hY_int : Integrable (fun ω => Complex.exp (Complex.I * (Y ω : ℂ))) μ)
    (hdiff_int : Integrable (fun ω => |X ω - Y ω|) μ) :
    ‖(∫ ω, Complex.exp (Complex.I * (X ω : ℂ)) ∂μ) -
      (∫ ω, Complex.exp (Complex.I * (Y ω : ℂ)) ∂μ)‖ ≤
    ∫ ω, |X ω - Y ω| ∂μ := by
  rw [← integral_sub hX_int hY_int]
  calc ‖∫ ω, (Complex.exp (Complex.I * (X ω : ℂ)) - Complex.exp (Complex.I * (Y ω : ℂ))) ∂μ‖
      ≤ ∫ ω, ‖Complex.exp (Complex.I * (X ω : ℂ)) - Complex.exp (Complex.I * (Y ω : ℂ))‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, |X ω - Y ω| ∂μ :=
        integral_mono (hX_int.sub hY_int).norm hdiff_int fun ω => norm_cexp_I_mul_sub_le (X ω) (Y ω)

private lemma fourth_cumulant_transfer_of_moment_diff_tendsto
    (a1 a2 a3 a4 b1 b2 b3 b4 : ℕ → ℝ) (L : ℝ) (M : ℝ)
    (hM : ∀ n, |a1 n| ≤ M ∧ |a2 n| ≤ M ∧ |a3 n| ≤ M ∧ |a4 n| ≤ M)
    (hd1 : Filter.Tendsto (fun n => b1 n - a1 n) Filter.atTop (nhds 0))
    (hd2 : Filter.Tendsto (fun n => b2 n - a2 n) Filter.atTop (nhds 0))
    (hd3 : Filter.Tendsto (fun n => b3 n - a3 n) Filter.atTop (nhds 0))
    (hd4 : Filter.Tendsto (fun n => b4 n - a4 n) Filter.atTop (nhds 0))
    (hκ_a : Filter.Tendsto (fun n =>
      a4 n - 4 * a3 n * a1 n - 3 * (a2 n) ^ 2 + 12 * a2 n * (a1 n) ^ 2 - 6 * (a1 n) ^ 4)
      Filter.atTop (nhds L)) :
    Filter.Tendsto (fun n =>
      b4 n - 4 * b3 n * b1 n - 3 * (b2 n) ^ 2 + 12 * b2 n * (b1 n) ^ 2 - 6 * (b1 n) ^ 4)
      Filter.atTop (nhds L) := by
  -- Helper: bounded sequence times sequence tending to 0 tends to 0
  have hmul_zero : ∀ (u v : ℕ → ℝ) (B : ℝ), (∀ n, |u n| ≤ B) →
      Filter.Tendsto v Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => u n * v n) Filter.atTop (nhds 0) := by
    intro u v B hB hv
    have hB_nn : 0 ≤ B := le_trans (abs_nonneg (u 0)) (hB 0)
    refine squeeze_zero_norm (a := fun n => B * |v n|) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB n) (abs_nonneg _)
    · simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hv).const_mul B
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (a1 0)) (hM 0).1
  let d1 := fun n => b1 n - a1 n
  let d2 := fun n => b2 n - a2 n
  let d3 := fun n => b3 n - a3 n
  let d4 := fun n => b4 n - a4 n
  have hb1_eq : ∀ n, b1 n = a1 n + d1 n := fun n => by dsimp only [d1]; ring
  have hb2_eq : ∀ n, b2 n = a2 n + d2 n := fun n => by dsimp only [d2]; ring
  have hb3_eq : ∀ n, b3 n = a3 n + d3 n := fun n => by dsimp only [d3]; ring
  have hb4_eq : ∀ n, b4 n = a4 n + d4 n := fun n => by dsimp only [d4]; ring
  -- Boundedness of powers of `a_k`
  have ha1_sq : ∀ n, |(a1 n) ^ 2| ≤ M ^ 2 := fun n => by
    rw [abs_pow]
    have h1 := (hM n).1
    nlinarith [abs_nonneg (a1 n)]
  have ha1_cu : ∀ n, |(a1 n) ^ 3| ≤ M ^ 3 := fun n => by
    rw [abs_pow]
    have h1 := (hM n).1
    have h2 : |a1 n| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (a1 n)]
    calc |a1 n| ^ 3 = |a1 n| ^ 2 * |a1 n| := by ring
      _ ≤ M ^ 2 * M := mul_le_mul h2 h1 (abs_nonneg _) (sq_nonneg M)
      _ = M ^ 3 := by ring
  have ha2a1 : ∀ n, |a2 n * a1 n| ≤ M ^ 2 := fun n => by
    rw [abs_mul]
    nlinarith [(hM n).2.1, (hM n).1, abs_nonneg (a1 n), abs_nonneg (a2 n)]
  have hdiff_zero :
      Filter.Tendsto (fun n =>
        (b4 n - 4 * b3 n * b1 n - 3 * (b2 n) ^ 2 + 12 * b2 n * (b1 n) ^ 2 - 6 * (b1 n) ^ 4) -
        (a4 n - 4 * a3 n * a1 n - 3 * (a2 n) ^ 2 + 12 * a2 n * (a1 n) ^ 2 - 6 * (a1 n) ^ 4))
        Filter.atTop (nhds 0) := by
    have hpoly : ∀ n,
        (b4 n - 4 * b3 n * b1 n - 3 * (b2 n) ^ 2 + 12 * b2 n * (b1 n) ^ 2 - 6 * (b1 n) ^ 4) -
        (a4 n - 4 * a3 n * a1 n - 3 * (a2 n) ^ 2 + 12 * a2 n * (a1 n) ^ 2 - 6 * (a1 n) ^ 4) =
        d4 n - 4 * (a3 n * d1 n + a1 n * d3 n + d3 n * d1 n)
             - 3 * (2 * (a2 n * d2 n) + d2 n * d2 n)
             + 12 * ((a1 n) ^ 2 * d2 n + 2 * (a2 n * a1 n * d1 n) +
                     a2 n * (d1 n * d1 n) + 2 * (a1 n * (d2 n * d1 n)) + d2 n * (d1 n * d1 n))
             - 6 * (4 * ((a1 n) ^ 3 * d1 n) + 6 * ((a1 n) ^ 2 * (d1 n * d1 n)) +
                    4 * (a1 n * (d1 n * d1 n * d1 n)) + d1 n * d1 n * d1 n * d1 n) := by
      intro n; rw [hb1_eq n, hb2_eq n, hb3_eq n, hb4_eq n]; ring
    simp_rw [hpoly]
    have hd1_2 : Filter.Tendsto (fun n => d1 n * d1 n) Filter.atTop (nhds 0) := by
      simpa using hd1.mul hd1
    have hd1_3 : Filter.Tendsto (fun n => d1 n * d1 n * d1 n) Filter.atTop (nhds 0) := by
      simpa using hd1_2.mul hd1
    have hd1_4 : Filter.Tendsto (fun n => d1 n * d1 n * d1 n * d1 n) Filter.atTop (nhds 0) := by
      simpa using hd1_3.mul hd1
    have hd2_2 : Filter.Tendsto (fun n => d2 n * d2 n) Filter.atTop (nhds 0) := by
      simpa using hd2.mul hd2
    have hd3d1 : Filter.Tendsto (fun n => d3 n * d1 n) Filter.atTop (nhds 0) := by
      simpa using hd3.mul hd1
    have hd2d1 : Filter.Tendsto (fun n => d2 n * d1 n) Filter.atTop (nhds 0) := by
      simpa using hd2.mul hd1
    have hd2d1_2 : Filter.Tendsto (fun n => d2 n * (d1 n * d1 n)) Filter.atTop (nhds 0) := by
      simpa using hd2.mul hd1_2
    have t1 := hmul_zero a3 d1 M (fun n => (hM n).2.2.1) hd1
    have t2 := hmul_zero a1 d3 M (fun n => (hM n).1) hd3
    have t3 := hmul_zero a2 d2 M (fun n => (hM n).2.1) hd2
    have t4 := hmul_zero (fun n => (a1 n) ^ 2) d2 (M ^ 2) ha1_sq hd2
    have t5 := hmul_zero (fun n => a2 n * a1 n) d1 (M ^ 2) ha2a1 hd1
    have t6 := hmul_zero a2 (fun n => d1 n * d1 n) M (fun n => (hM n).2.1) hd1_2
    have t7 := hmul_zero a1 (fun n => d2 n * d1 n) M (fun n => (hM n).1) hd2d1
    have t8 := hmul_zero (fun n => (a1 n) ^ 3) d1 (M ^ 3) ha1_cu hd1
    have t9 := hmul_zero (fun n => (a1 n) ^ 2) (fun n => d1 n * d1 n) (M ^ 2) ha1_sq hd1_2
    have t10 := hmul_zero a1 (fun n => d1 n * d1 n * d1 n) M (fun n => (hM n).1) hd1_3
    have hsum := (((hd4.sub (((t1.add t2).add hd3d1).const_mul 4)).sub
      (((t3.const_mul 2).add hd2_2).const_mul 3)).add
      (((((t4.add (t5.const_mul 2)).add t6).add (t7.const_mul 2)).add hd2d1_2).const_mul 12)).sub
      ((((t8.const_mul 4).add (t9.const_mul 6)).add (t10.const_mul 4)).add hd1_4 |>.const_mul 6)
    simpa using hsum
  have hcomb := hκ_a.add hdiff_zero
  simpa using hcomb

/-! ### Part 4: Main Section 2 closure theorem (Constructing `BulkScalingSystem` & proving Theorem 2.1) -/

/-- **Section 2 Closure (`sec2_tilt_cutoff_lipschitz_and_shortdist_to_theorem21`, Sections 2.1–2.3):**
1. **Standalone field-tilt integration → centered log-Laplace proxy `(2.1)` (`Clause 1`):**
 proves BOTH the abstract twice-differentiable tilt bound `ψ 1 ≤ (1/2) V_maj` AND its concrete
 `FiniteIsingModel V` realization `log E_M[exp(F - E_M F)] ≤ (1/2) V_maj` from
 `Var_{M_s}(F) ≤ V_maj` on `[0, 1]`.
2. **Standalone coordinatewise Lipschitz cylinder covariance dominance via FKG (`Clause 2`):**
 proves `|M.cov F G| ≤ M.cov L_a L_b = ∑ i, ∑ j, a i * b j * M.cov (σ_i) (σ_j)` on every
 `FiniteIsingModel V` (`P321–327`).
3. **Standalone cutoff characteristic-function coupling error & short-distance 4th-cumulant
 comparison (`Clause 3`):** proves `‖∫ exp(I X) - ∫ exp(I Y)‖ ≤ ∫ |X - Y|` and short-distance
 4th-cumulant transfer from asymptotically matching bounded moments `1..4`.
4. **Direct Section 2 closure constructing `BulkScalingSystem reg seq PhysSpace` & proving Theorem 2.1
 (`Clause 4`):** constructs an actual `bulk : BulkScalingSystem reg seq PhysSpace` (deriving
 `cutoff_err` via Clause 3, `logLaplace_R_le_maj` via Clause 1, and
 `shortDist_fourthCumulant_tendsto` via Clause 3) and invokes `bulk_scaling_limit_proof bulk` to
 prove Theorem 2.1 (limiting law, Euclidean invariance, reflection positivity, simple vacuum,
 positive finite gap `m`, non-Gaussianity, `(2.1)` proxy, `(2.2)` variance), keeping nuclear-space
 continuity (`LIBRARY`), uniform integrability (`LIBRARY`), and cited `Hot`/`Mag`/`Huang`/`DSS`
 inputs explicit. -/
theorem sec2_tilt_cutoff_lipschitz_and_shortdist_to_theorem21_proof
    {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    (delta : ℝ) (hdelta : 1 / 2 < delta ∧ delta < 3 / 4)
    (Test Eucl : Type) (act : Eucl → Test → Test) (translate : ℝ × ℝ × ℝ → Eucl)
    (l2Norm proxyKernelInt : Test → ℝ)
    (LimitLaw : Type) (lawCharFn : LimitLaw → Test → ℂ)
    (lawMom : LimitLaw → (j : ℕ) → (Fin j → Test) → ℝ)
    (charFn_R : ℕ → Test → ℂ) (charFn_M : ℕ → ℕ → Test → ℂ) (charFn_lim_M : ℕ → Test → ℂ)
    -- Cutoff coupling realizing `charFn_R` vs `charFn_M` with `E[|X_R - X_{R, M}|] ≤ e M → 0`
    (hcutoff_coupling : ∀ f : Test, ∃ e : ℕ → ℝ,
      Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ k M : ℕ,
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
          (X Y : Ω → ℝ),
          MeasureTheory.Integrable (fun ω => Complex.exp (Complex.I * (X ω : ℂ))) μ ∧
          MeasureTheory.Integrable (fun ω => Complex.exp (Complex.I * (Y ω : ℂ))) μ ∧
          MeasureTheory.Integrable (fun ω => |X ω - Y ω|) μ ∧
          charFn_R k f = ∫ ω, Complex.exp (Complex.I * (X ω : ℂ)) ∂μ ∧
          charFn_M k M f = ∫ ω, Complex.exp (Complex.I * (Y ω : ℂ)) ∂μ ∧
          (∫ ω, |X ω - Y ω| ∂μ) ≤ e M)
    (cutoff_R_tendsto : ∀ M : ℕ, ∀ f : Test,
      Filter.Tendsto (fun k => charFn_M k M f) Filter.atTop (nhds (charFn_lim_M M f)))
    (charFn_eucl_err : ∀ g : Eucl, ∀ f : Test,
      Filter.Tendsto (fun k => charFn_R k (act g f) - charFn_R k f) Filter.atTop (nhds 0))
    -- `LIBRARY`: Nuclear Schwartz continuity theorem
    (continuity_bridge :
      (∀ f : Test, ∃ L : ℂ, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds L)) →
      ∃ X : LimitLaw, ∀ f : Test,
        Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f)))
    (jointMom_R : ℕ → (j : ℕ) → (Fin j → Test) → ℝ)
    (jointMom_eucl_err : ∀ (g : Eucl) (j : ℕ) (fs : Fin j → Test),
      Filter.Tendsto (fun k => jointMom_R k j (fun i => act g (fs i)) - jointMom_R k j fs)
        Filter.atTop (nhds 0))
    (var_R : ℕ → Test → ℝ) (var_lim : Test → ℝ) (varMaj_R : ℕ → Test → ℝ)
    (C_var : ℝ) (hC_var : 0 ≤ C_var)
    (var_R_le_maj : ∀ k f, var_R k f ≤ varMaj_R k f)
    (varMaj_tendsto : ∀ f, Filter.Tendsto (fun k => varMaj_R k f) Filter.atTop (nhds (C_var * (l2Norm f) ^ 2)))
    (var_R_tendsto : ∀ f, Filter.Tendsto (fun k => var_R k f) Filter.atTop (nhds (var_lim f)))
    -- Field-tilt twice-differentiable log-Laplace realization (deriving `logLaplace_R_le_maj`)
    (logLaplace_R : ℕ → Test → ℝ) (logLaplace_lim : Test → ℝ) (proxyMaj_R : ℕ → Test → ℝ)
    (C_proxy : ℝ) (hC_proxy : 0 ≤ C_proxy)
    (hlogLaplace_tilt : ∀ k f,
      ∃ ψ ψ' : ℝ → ℝ,
        ψ 0 = 0 ∧ ψ' 0 = 0 ∧ ψ 1 = logLaplace_R k f ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ d2 : ℝ, HasDerivAt ψ' d2 s ∧ d2 ≤ 2 * proxyMaj_R k f))
    (proxyMaj_tendsto : ∀ f,
      Filter.Tendsto (fun k => proxyMaj_R k f) Filter.atTop (nhds (C_proxy * proxyKernelInt f)))
    (logLaplace_R_tendsto : ∀ f,
      Filter.Tendsto (fun k => logLaplace_R k f) Filter.atTop (nhds (logLaplace_lim f)))
    -- `LIBRARY`: Uniform integrability from law convergence + proxy `(2.1)` to joint moments
    (uniform_integrability_moments : ∀ X : LimitLaw,
      (∀ f : Test, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f))) →
      (∀ f : Test, logLaplace_lim f ≤ C_proxy * proxyKernelInt f) →
      ∀ (j : ℕ) (fs : Fin j → Test),
        Filter.Tendsto (fun k => jointMom_R k j fs) Filter.atTop (nhds (lawMom X j fs)))
    -- Short-distance comparison against zero-field / critical 4th-cumulant limit
    (shortDistTest : ℕ → Test) (shortDistScale : ℕ → ℝ)
    (critFourthCumulant : ℝ) (hcrit_ne : critFourthCumulant ≠ 0)
    (hshortDist_compare : ∀ X : LimitLaw,
      (∀ f : Test, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f))) →
      ∃ (b_sc : ℕ → ℝ) (a1 a2 a3 a4 : ℕ → ℝ) (M_bd : ℝ),
        (∀ n, shortDistScale n = (b_sc n) ^ 4) ∧
        (∀ n, |a1 n| ≤ M_bd ∧ |a2 n| ≤ M_bd ∧ |a3 n| ≤ M_bd ∧ |a4 n| ≤ M_bd) ∧
        Filter.Tendsto (fun n => b_sc n * lawMom X 1 (fun _ => shortDistTest n) - a1 n)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n => (b_sc n) ^ 2 * lawMom X 2 (fun _ => shortDistTest n) - a2 n)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n => (b_sc n) ^ 3 * lawMom X 3 (fun _ => shortDistTest n) - a3 n)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n => (b_sc n) ^ 4 * lawMom X 4 (fun _ => shortDistTest n) - a4 n)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n =>
          a4 n - 4 * a3 n * a1 n - 3 * (a2 n) ^ 2 + 12 * a2 n * (a1 n) ^ 2 - 6 * (a1 n) ^ 4)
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
    -- Clause 1: Standalone concrete finite-Ising field-tilt log-Laplace bound `(2.1)`
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) (c : V → ℝ) (V_maj : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        let M_s : FiniteIsingModel V :=
          { J := M.J, J_symm := M.J_symm, J_nonneg := M.J_nonneg, J_diag := M.J_diag,
            h := fun i => M.h i + s * c i }
        let F : SpinConfig V → ℝ := fun σ => ∑ i : V, c i * spinVal (σ i)
        M_s.cov F F ≤ V_maj) →
      let F : SpinConfig V → ℝ := fun σ => ∑ i : V, c i * spinVal (σ i)
      Real.log (M.expect (fun σ => Real.exp (F σ - M.expect F))) ≤ (1 / 2 : ℝ) * V_maj) ∧
    -- Clause 2: Standalone coordinatewise Lipschitz cylinder covariance dominance via FKG
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
      (a b : V → ℝ) (F G : SpinConfig V → ℝ),
      (∀ (σ : SpinConfig V) (i : V),
        |F (Function.update σ i true) - F (Function.update σ i false)| ≤ 2 * a i) →
      (∀ (σ : SpinConfig V) (j : V),
        |G (Function.update σ j true) - G (Function.update σ j false)| ≤ 2 * b j) →
      let L_a : SpinConfig V → ℝ := fun σ => ∑ i : V, a i * spinVal (σ i)
      let L_b : SpinConfig V → ℝ := fun σ => ∑ j : V, b j * spinVal (σ j)
      |M.cov F G| ≤ M.cov L_a L_b ∧
      M.cov L_a L_b =
        ∑ i : V, ∑ j : V, a i * b j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j))) ∧
    -- Clause 3: Standalone cutoff characteristic-function bound
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (X Y : Ω → ℝ),
      MeasureTheory.Integrable (fun ω => Complex.exp (Complex.I * (X ω : ℂ))) μ →
      MeasureTheory.Integrable (fun ω => Complex.exp (Complex.I * (Y ω : ℂ))) μ →
      MeasureTheory.Integrable (fun ω => |X ω - Y ω|) μ →
      ‖(∫ ω, Complex.exp (Complex.I * (X ω : ℂ)) ∂μ) -
        (∫ ω, Complex.exp (Complex.I * (Y ω : ℂ)) ∂μ)‖ ≤
      ∫ ω, |X ω - Y ω| ∂μ) ∧
    -- Clause 4: Direct Theorem 2.1 conclusions on the SUPPLIED `(Test, Eucl, LimitLaw, lawCharFn, lawMom, charFn_R, jointMom_R, var_lim, logLaplace_lim, pair, ...)`
    ((∃ X : LimitLaw,
        (∀ f : Test,
          Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f)) ∧
          ∀ g : Eucl, lawCharFn X (act g f) = lawCharFn X f) ∧
        (∀ (j : ℕ) (fs : Fin j → Test),
          Filter.Tendsto (fun k => jointMom_R k j fs) Filter.atTop (nhds (lawMom X j fs)) ∧
          ∀ g : Eucl, lawMom X j (fun i => act g (fs i)) = lawMom X j fs) ∧
        (∀ (a : ℝ × ℝ × ℝ) (f : Test),
          lawMom X 1 (fun _ => act (translate a) f) = lawMom X 1 (fun _ => f)) ∧
        (∀ f : Test, var_lim f ≤ C_var * (l2Norm f) ^ 2) ∧
        (∀ f : Test, logLaplace_lim f ≤ C_proxy * proxyKernelInt f) ∧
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
  -- Derive `cutoff_err` from `hcutoff_coupling` via `charFn_diff_le_expect_abs`
  have hcutoff_err : ∀ f : Test, ∃ e : ℕ → ℝ,
      Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ k M : ℕ, ‖charFn_R k f - charFn_M k M f‖ ≤ e M := by
    intro f
    obtain ⟨e, he_lim, hcoup⟩ := hcutoff_coupling f
    refine ⟨e, he_lim, fun k M => ?_⟩
    obtain ⟨Ω, hΩ, μ, X, Y, hXi, hYi, hdi, hXeq, hYeq, hle⟩ := hcoup k M
    rw [hXeq, hYeq]
    exact le_trans (charFn_diff_le_expect_abs μ X Y hXi hYi hdi) hle
  -- Derive `logLaplace_R_le_maj` from `hlogLaplace_tilt` via `tilt_integrate_twice`
  have hlogLap_le : ∀ k f, logLaplace_R k f ≤ proxyMaj_R k f := by
    intro k f
    obtain ⟨ψ, ψ', h0, hd0, h1, hd1, hd2⟩ := hlogLaplace_tilt k f
    have hle := tilt_integrate_twice h0 hd0 hd1 hd2
    rw [h1] at hle
    linarith
  -- Derive `shortDist_fourthCumulant_tendsto` from `hshortDist_compare`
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
    obtain ⟨b_sc, a1, a2, a3, a4, M_bd, hsc, hMbd, hd1, hd2, hd3, hd4, hκa⟩ :=
      hshortDist_compare X hX
    have htr := fourth_cumulant_transfer_of_moment_diff_tendsto a1 a2 a3 a4
      (fun n => b_sc n * lawMom X 1 (fun _ => shortDistTest n))
      (fun n => (b_sc n) ^ 2 * lawMom X 2 (fun _ => shortDistTest n))
      (fun n => (b_sc n) ^ 3 * lawMom X 3 (fun _ => shortDistTest n))
      (fun n => (b_sc n) ^ 4 * lawMom X 4 (fun _ => shortDistTest n))
      critFourthCumulant M_bd hMbd hd1 hd2 hd3 hd4 hκa
    have hfun : (fun n : ℕ =>
        shortDistScale n *
          (lawMom X 4 (fun _ => shortDistTest n) -
           4 * lawMom X 3 (fun _ => shortDistTest n) * lawMom X 1 (fun _ => shortDistTest n) -
           3 * (lawMom X 2 (fun _ => shortDistTest n)) ^ 2 +
           12 * lawMom X 2 (fun _ => shortDistTest n) * (lawMom X 1 (fun _ => shortDistTest n)) ^ 2 -
           6 * (lawMom X 1 (fun _ => shortDistTest n)) ^ 4)) =
        fun n : ℕ =>
          (b_sc n) ^ 4 * lawMom X 4 (fun _ => shortDistTest n) -
          4 * ((b_sc n) ^ 3 * lawMom X 3 (fun _ => shortDistTest n)) *
            (b_sc n * lawMom X 1 (fun _ => shortDistTest n)) -
          3 * ((b_sc n) ^ 2 * lawMom X 2 (fun _ => shortDistTest n)) ^ 2 +
          12 * ((b_sc n) ^ 2 * lawMom X 2 (fun _ => shortDistTest n)) *
            (b_sc n * lawMom X 1 (fun _ => shortDistTest n)) ^ 2 -
          6 * (b_sc n * lawMom X 1 (fun _ => shortDistTest n)) ^ 4 := by
      funext n; rw [hsc n]; ring
    rwa [hfun]
  -- Construct concrete `B : BulkScalingSystem reg seq PhysSpace`
  let B : BulkScalingSystem reg seq PhysSpace :=
    { delta := delta, delta_bounds := hdelta,
      Test := Test, Eucl := Eucl, act := act, translate := translate,
      l2Norm := l2Norm, proxyKernelInt := proxyKernelInt,
      LimitLaw := LimitLaw, lawCharFn := lawCharFn, lawMom := lawMom,
      charFn_R := charFn_R, charFn_M := charFn_M, charFn_lim_M := charFn_lim_M,
      cutoff_err := hcutoff_err, cutoff_R_tendsto := cutoff_R_tendsto,
      charFn_eucl_err := charFn_eucl_err, continuity_bridge := continuity_bridge,
      jointMom_R := jointMom_R, jointMom_eucl_err := jointMom_eucl_err,
      var_R := var_R, var_lim := var_lim, varMaj_R := varMaj_R,
      C_var := C_var, C_var_nonneg := hC_var, var_R_le_maj := var_R_le_maj,
      varMaj_tendsto := varMaj_tendsto, var_R_tendsto := var_R_tendsto,
      logLaplace_R := logLaplace_R, logLaplace_lim := logLaplace_lim,
      proxyMaj_R := proxyMaj_R, C_proxy := C_proxy, C_proxy_nonneg := hC_proxy,
      logLaplace_R_le_maj := hlogLap_le, proxyMaj_tendsto := proxyMaj_tendsto,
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
  have hvar_lim_le : ∀ f : B.Test, B.var_lim f ≤ B.C_var * (B.l2Norm f) ^ 2 := fun f =>
    le_of_tendsto_of_tendsto (B.var_R_tendsto f) (B.varMaj_tendsto f)
      (Filter.Eventually.of_forall fun k => B.var_R_le_maj k f)
  have hlogLap_lim_le : ∀ f : B.Test, B.logLaplace_lim f ≤ B.C_proxy * B.proxyKernelInt f := fun f =>
    le_of_tendsto_of_tendsto (B.logLaplace_R_tendsto f) (B.proxyMaj_tendsto f)
      (Filter.Eventually.of_forall fun k => B.logLaplace_R_le_maj k f)
  exact ⟨fun M c V_maj h => finiteIsing_field_tilt_logLaplace_bound M c V_maj h,
         fun M a b F G hF hG => finiteIsing_lipschitz_cov_le_linear_cov M a b F G hF hG,
         fun μ X Y hX hY hd => charFn_diff_le_expect_abs μ X Y hX hY hd,
         ⟨⟨X, hX1, hX2, hX3, hvar_lim_le, hlogLap_lim_le, hX4⟩,
          ⟨hthm21.2.1, hthm21.2.2.2.2.2⟩⟩⟩

end IsingStableParticles.Proofs
