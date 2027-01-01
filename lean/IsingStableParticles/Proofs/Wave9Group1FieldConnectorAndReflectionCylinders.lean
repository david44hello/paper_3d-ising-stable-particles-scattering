-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Proofs.FiniteIsing
public import IsingStableParticles.Proofs.Wave9Group1CharFunExpMomTilt
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators
open Filter MeasureTheory

/-!
# Section 2 Step 1b + Step 2(a, b, c): Random-Field Linearity Connector & Reflection-Positive Cylinder Block

1. **`sec2_random_field_charFun_expMom_connector_proof` (Step 1b):**
 Connects `Wave9Group1CharFunExpMomTilt` to concrete a.s. `ℝ`-linear random fields `X_k, X_lim`
 on a real test vector space `Test`, deriving all finite-dimensional joint characteristic functions,
 all joint moments (`uniform_integrability_moments`), covariances/variances (`var_R_tendsto`),
 uncentered and centered log-Laplace transforms (`logLaplace_R_tendsto`), and varying-tilt
 characteristic functionals (`cutoff_R_tendsto`) from 1D characteristic functional convergence and
 1D uniform exponential moments.

2. **`finite_ising_lipschitz_cylinder_cov_le_linear_majorant_proof` (Step 2a, P317–324):**
 On any `FiniteIsingModel V`, proves `|M.cov F G| ≤ ∑_{i,j} a_i b_j M.cov(σ_i, σ_j)` via FKG
 on `L_a ± F` and `L_b ± G`, specializes to real Lipschitz cylinders, and majorizes by arbitrary
 nonnegative weights `w_a ≥ a, w_b ≥ b`.

3. **`reflection_positive_semigroup_block_and_sharp_decay_proof` (Step 2b, P307–316, P326–339):**
 On any probability space `(Ω, P)` with measure-preserving reflection `ϑ` and time-translation
 group `τ t` (`ϑ ∘ τ t = τ(-t) ∘ ϑ`) and reflection-positive `T_t`-invariant `ℂ`-subspace
 `𝒜 ⊆ L²(Ω, P; ℂ)` containing `1`, proves symmetry, `pair_nonneg_of_posTime`, `semigroup_cs`,
 `semigroup_uniform_bound` + contraction, `invariant_centeredPart`, and `decay_on_cyl_to_centered`
 with sharp constant `pair 0 v v` on the reflection-norm closure of `Cyl₀`.

4. **`sec2_reflection_cyl_domination_and_lattice_linear_exp_decay_proof` (Step 2c, P323–337):**
 - `(a)` If the covariances of the real part and of the imaginary part of `F` at all times `t ≥ 0` are
 bounded in absolute value by those of a real `W`, the reflection pairing of the centered `F` is at
 most twice the pairing of the centered `W` (`cyl_dominated_by_linear`);
 - `(b)` Separated-support lattice `(2.2)` exponential decay for real separation `D ≥ R` (no
 short-distance `C_0 * A_R` cap needed, works directly for real `t ≥ 1` with `D = t * R`).
-/

/-! ### Part 1: Step 1b — Concrete a.s. `ℝ`-Linear Random-Field Connector -/

private lemma ae_linear_sum_g1b
    {Test : Type*} [AddCommGroup Test] [Module ℝ Test]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (X : Test → Ω → ℝ)
    (hzero : X 0 =ᵐ[P] 0)
    (hadd : ∀ f g, X (f + g) =ᵐ[P] fun ω => X f ω + X g ω)
    (hsmul : ∀ (a : ℝ) f, X (a • f) =ᵐ[P] fun ω => a * X f ω)
    {d : ℕ} (fs : Fin d → Test) (t : Fin d → ℝ) :
    X (∑ i : Fin d, t i • fs i) =ᵐ[P] fun ω => ∑ i : Fin d, t i * X (fs i) ω := by
  have haux : ∀ s : Finset (Fin d),
      X (∑ i ∈ s, t i • fs i) =ᵐ[P] fun ω => ∑ i ∈ s, t i * X (fs i) ω := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [hzero] with ω hω
      simpa only [Finset.sum_empty, Pi.zero_apply] using hω
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have h1 := hadd (t a • fs a) (∑ i ∈ s, t i • fs i)
      have h2 := hsmul (t a) (fs a)
      filter_upwards [h1, h2, ih] with ω hω1 hω2 hω3
      rw [hω1, hω2, hω3]
  exact haux Finset.univ

/-- Section 2 Step 1b (concrete a.s. `ℝ`-linear random-field connector). -/
theorem sec2_random_field_charFun_expMom_connector_proof
    {Test : Type*} [AddCommGroup Test] [Module ℝ Test]
    {Ω : ℕ → Type*} {mΩ : ∀ k, MeasurableSpace (Ω k)}
    (P : ∀ k, MeasureTheory.Measure (Ω k)) [∀ k, MeasureTheory.IsProbabilityMeasure (P k)]
    {Ω_lim : Type*} {mΩ_lim : MeasurableSpace Ω_lim}
    (P_lim : MeasureTheory.Measure Ω_lim) [MeasureTheory.IsProbabilityMeasure P_lim]
    (X : ∀ k, Test → Ω k → ℝ) (X_lim : Test → Ω_lim → ℝ)
    (hX_meas : ∀ k f, AEMeasurable (X k f) (P k))
    (hX_lim_meas : ∀ f, AEMeasurable (X_lim f) P_lim)
    (hX_zero : ∀ k, X k 0 =ᵐ[P k] 0)
    (hX_add : ∀ k f g, X k (f + g) =ᵐ[P k] fun ω => X k f ω + X k g ω)
    (hX_smul : ∀ k (a : ℝ) f, X k (a • f) =ᵐ[P k] fun ω => a * X k f ω)
    (hX_lim_zero : X_lim 0 =ᵐ[P_lim] 0)
    (hX_lim_add : ∀ f g, X_lim (f + g) =ᵐ[P_lim] fun ω => X_lim f ω + X_lim g ω)
    (hX_lim_smul : ∀ (a : ℝ) f, X_lim (a • f) =ᵐ[P_lim] fun ω => a * X_lim f ω)
    (hchar1 : ∀ f : Test,
      Filter.Tendsto
        (fun k => ∫ ω, Complex.exp (Complex.I * (X k f ω : ℂ)) ∂(P k))
        Filter.atTop
        (nhds (∫ ω, Complex.exp (Complex.I * (X_lim f ω : ℂ)) ∂P_lim)))
    (hexp1 : ∀ f : Test, ∃ M : ℝ, ∀ k : ℕ,
      MeasureTheory.Integrable (fun ω => Real.exp (X k f ω)) (P k) ∧
      ∫ ω, Real.exp (X k f ω) ∂(P k) ≤ M) :
    (∀ (d : ℕ) (fs : Fin d → Test) (t : Fin d → ℝ),
      Filter.Tendsto
        (fun k => ∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X k (fs i) ω : ℝ) : ℂ)) ∂(P k))
        Filter.atTop
        (nhds (∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X_lim (fs i) ω : ℝ) : ℂ)) ∂P_lim))) ∧
    (∀ (j : ℕ) (fs : Fin j → Test),
      (∀ k : ℕ, MeasureTheory.Integrable (fun ω => ∏ i : Fin j, X k (fs i) ω) (P k)) ∧
      MeasureTheory.Integrable (fun ω => ∏ i : Fin j, X_lim (fs i) ω) P_lim ∧
      Filter.Tendsto
        (fun k => ∫ ω, (∏ i : Fin j, X k (fs i) ω) ∂(P k))
        Filter.atTop
        (nhds (∫ ω, (∏ i : Fin j, X_lim (fs i) ω) ∂P_lim))) ∧
    (∀ f g : Test,
      Filter.Tendsto
        (fun k =>
          (∫ ω, X k f ω * X k g ω ∂(P k)) -
            (∫ ω, X k f ω ∂(P k)) * (∫ ω, X k g ω ∂(P k)))
        Filter.atTop
        (nhds ((∫ ω, X_lim f ω * X_lim g ω ∂P_lim) -
          (∫ ω, X_lim f ω ∂P_lim) * (∫ ω, X_lim g ω ∂P_lim))) ∧
      Filter.Tendsto
        (fun k => ∫ ω, (X k f ω - ∫ ω', X k f ω' ∂(P k)) ^ 2 ∂(P k))
        Filter.atTop
        (nhds (∫ ω, (X_lim f ω - ∫ ω', X_lim f ω' ∂P_lim) ^ 2 ∂P_lim))) ∧
    (∀ f : Test,
      (∀ k : ℕ, 0 < ∫ ω, Real.exp (X k f ω) ∂(P k)) ∧
      0 < ∫ ω, Real.exp (X_lim f ω) ∂P_lim ∧
      Filter.Tendsto
        (fun k => Real.log (∫ ω, Real.exp (X k f ω) ∂(P k)))
        Filter.atTop
        (nhds (Real.log (∫ ω, Real.exp (X_lim f ω) ∂P_lim))) ∧
      Filter.Tendsto
        (fun k => Real.log (∫ ω, Real.exp (X k f ω - ∫ ω', X k f ω' ∂(P k)) ∂(P k)))
        Filter.atTop
        (nhds (Real.log (∫ ω, Real.exp (X_lim f ω - ∫ ω', X_lim f ω' ∂P_lim) ∂P_lim)))) ∧
    (∀ (f η : Test) (u : ℕ → ℝ) (u_lim : ℝ),
      Filter.Tendsto u Filter.atTop (nhds u_lim) →
      (∀ k : ℕ, 0 < ∫ ω, Real.exp (u k * X k η ω) ∂(P k)) ∧
      0 < ∫ ω, Real.exp (u_lim * X_lim η ω) ∂P_lim ∧
      Filter.Tendsto
        (fun k =>
          (∫ ω, (Real.exp (u k * X k η ω) : ℂ) * Complex.exp (Complex.I * (X k f ω : ℂ)) ∂(P k)) /
            ((∫ ω, Real.exp (u k * X k η ω) ∂(P k) : ℝ) : ℂ))
        Filter.atTop
        (nhds
          ((∫ ω, (Real.exp (u_lim * X_lim η ω) : ℂ) * Complex.exp (Complex.I * (X_lim f ω : ℂ)) ∂P_lim) /
            ((∫ ω, Real.exp (u_lim * X_lim η ω) ∂P_lim : ℝ) : ℂ)))) := by
  have hchar_fin : ∀ (d : ℕ) (fs : Fin d → Test) (t : Fin d → ℝ),
      Tendsto
        (fun k => ∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X k (fs i) ω : ℝ) : ℂ)) ∂(P k))
        atTop
        (nhds (∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X_lim (fs i) ω : ℝ) : ℂ)) ∂P_lim)) := by
    intro d fs t
    have heq_k : ∀ k, (∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X k (fs i) ω : ℝ) : ℂ)) ∂(P k)) =
        ∫ ω, Complex.exp (Complex.I * (X k (∑ i : Fin d, t i • fs i) ω : ℂ)) ∂(P k) := by
      intro k
      refine integral_congr_ae ?_
      filter_upwards [ae_linear_sum_g1b (P k) (X k) (hX_zero k) (hX_add k) (hX_smul k) fs t] with ω hω
      rw [hω]
    have heq_lim : (∫ ω, Complex.exp (Complex.I * ((∑ i : Fin d, t i * X_lim (fs i) ω : ℝ) : ℂ)) ∂P_lim) =
        ∫ ω, Complex.exp (Complex.I * (X_lim (∑ i : Fin d, t i • fs i) ω : ℂ)) ∂P_lim := by
      refine integral_congr_ae ?_
      filter_upwards [ae_linear_sum_g1b P_lim X_lim hX_lim_zero hX_lim_add hX_lim_smul fs t] with ω hω
      rw [hω]
    simp_rw [heq_k, heq_lim]
    exact hchar1 (∑ i : Fin d, t i • fs i)
  have hexp_any : ∀ (f : Test) (a : ℝ), ∃ M : ℝ, ∀ k : ℕ,
      Integrable (fun ω => Real.exp (a * X k f ω)) (P k) ∧
      ∫ ω, Real.exp (a * X k f ω) ∂(P k) ≤ M := by
    intro f a
    obtain ⟨M, hM⟩ := hexp1 (a • f)
    refine ⟨M, fun k => ?_⟩
    have hae : (fun ω => Real.exp (X k (a • f) ω)) =ᵐ[P k] fun ω => Real.exp (a * X k f ω) := by
      filter_upwards [hX_smul k a f] with ω hω
      rw [hω]
    exact ⟨(hM k).1.congr hae, by rw [← integral_congr_ae hae]; exact (hM k).2⟩
  refine ⟨hchar_fin, ?_, ?_, ?_, ?_⟩
  · -- (b) All joint moments converge
    intro j fs
    let Yk : ∀ k, Ω k → Fin j → ℝ := fun k ω i => X k (fs i) ω
    let Yl : Ω_lim → Fin j → ℝ := fun ω i => X_lim (fs i) ω
    have hYk : ∀ k, AEMeasurable (Yk k) (P k) := fun k => aemeasurable_pi_iff.mpr fun i => hX_meas k (fs i)
    have hYl : AEMeasurable Yl P_lim := aemeasurable_pi_iff.mpr fun i => hX_lim_meas (fs i)
    have hmom := (charFun_expMom_to_moments_var_logLaplace_proof P P_lim Yk Yl hYk hYl
      (hchar_fin j fs) (fun i a => hexp_any (fs i) a)).2.2.2.1 (fun _ => 1)
    simpa only [pow_one, Yk, Yl] using hmom
  · -- (c) Covariances and variances converge
    intro f g
    let fs : Fin 2 → Test := Fin.cases f (fun _ => g)
    let Yk : ∀ k, Ω k → Fin 2 → ℝ := fun k ω i => X k (fs i) ω
    let Yl : Ω_lim → Fin 2 → ℝ := fun ω i => X_lim (fs i) ω
    have hYk : ∀ k, AEMeasurable (Yk k) (P k) := fun k => aemeasurable_pi_iff.mpr fun i => hX_meas k (fs i)
    have hYl : AEMeasurable Yl P_lim := aemeasurable_pi_iff.mpr fun i => hX_lim_meas (fs i)
    have hcv := (charFun_expMom_to_moments_var_logLaplace_proof P P_lim Yk Yl hYk hYl
      (hchar_fin 2 fs) (fun i a => hexp_any (fs i) a)).2.2.2.2.1 0 1
    have hfs0 : fs 0 = f := rfl
    have hfs1 : fs 1 = g := rfl
    simpa only [Yk, Yl, hfs0, hfs1] using hcv
  · -- (d) Uncentered and centered log-Laplace transforms converge
    intro f
    let fs : Fin 1 → Test := fun _ => f
    let Yk : ∀ k, Ω k → Fin 1 → ℝ := fun k ω _ => X k f ω
    let Yl : Ω_lim → Fin 1 → ℝ := fun ω _ => X_lim f ω
    have hYk : ∀ k, AEMeasurable (Yk k) (P k) := fun k => aemeasurable_pi_iff.mpr fun _ => hX_meas k f
    have hYl : AEMeasurable Yl P_lim := aemeasurable_pi_iff.mpr fun _ => hX_lim_meas f
    have hlap := (charFun_expMom_to_moments_var_logLaplace_proof P P_lim Yk Yl hYk hYl
      (hchar_fin 1 fs) (fun _ a => hexp_any f a)).2.2.2.2.2 (fun _ => 1)
    simpa only [Fin.sum_univ_one, one_mul, Yk, Yl] using hlap
  · -- (e) Varying-tilt characteristic functionals converge
    intro f η u u_lim hu
    let Yk : ∀ k, Ω k → Fin 1 → ℝ := fun k ω _ => X k f ω
    let Yl : Ω_lim → Fin 1 → ℝ := fun ω _ => X_lim f ω
    have hYk : ∀ k, AEMeasurable (Yk k) (P k) := fun k => aemeasurable_pi_iff.mpr fun _ => hX_meas k f
    have hYl : AEMeasurable Yl P_lim := aemeasurable_pi_iff.mpr fun _ => hX_lim_meas f
    have hchar_pair : ∀ (t : Fin 1 → ℝ) (s : ℝ),
        Tendsto
          (fun k => ∫ ω, Complex.exp (Complex.I * ((s * X k η ω + ∑ i : Fin 1, t i * Yk k ω i : ℝ) : ℂ)) ∂(P k))
          atTop
          (nhds (∫ ω, Complex.exp (Complex.I * ((s * X_lim η ω + ∑ i : Fin 1, t i * Yl ω i : ℝ) : ℂ)) ∂P_lim)) := by
      intro t s
      let fs : Fin 2 → Test := Fin.cases η (fun _ => f)
      let ts : Fin 2 → ℝ := Fin.cases s (fun _ => t 0)
      have h2 := hchar_fin 2 fs ts
      have hfs0 : fs 0 = η := rfl
      have hfs1 : fs 1 = f := rfl
      have hts0 : ts 0 = s := rfl
      have hts1 : ts 1 = t 0 := rfl
      have harg_k : ∀ k ω, (∑ i : Fin 2, ts i * X k (fs i) ω) = s * X k η ω + ∑ i : Fin 1, t i * X k f ω :=
        fun k ω => by rw [Fin.sum_univ_two, Fin.sum_univ_one, hfs0, hfs1, hts0, hts1]
      have harg_lim : ∀ ω, (∑ i : Fin 2, ts i * X_lim (fs i) ω) = s * X_lim η ω + ∑ i : Fin 1, t i * X_lim f ω :=
        fun ω => by rw [Fin.sum_univ_two, Fin.sum_univ_one, hfs0, hfs1, hts0, hts1]
      simpa only [Yk, Yl, harg_k, harg_lim] using h2
    obtain ⟨⟨hposK, _, hposLim, _⟩, _, _, hcharT, _⟩ :=
      charFun_expMom_tilted_law_tendsto_proof P P_lim Yk (fun k => X k η) Yl (X_lim η)
        hYk (fun k => hX_meas k η) hYl (hX_lim_meas η) hchar_pair
        (fun _ a => hexp_any f a) (hexp_any η) u u_lim hu
    have h1 := hcharT (fun _ => 1)
    simp only [Fin.sum_univ_one, one_mul, Yk, Yl] at h1
    exact ⟨fun k => (hposK k).2, hposLim, h1⟩

/-! ### Part 2: Step 2a — Finite-Ising Lipschitz-Cylinder Covariance Inequality (P317–324) -/

private lemma spinConfig_monotone_of_single_flip_g1 {V : Type*} [Fintype V] [DecidableEq V]
    (f : SpinConfig V → ℝ)
    (hflip : ∀ (i : V) (σ : SpinConfig V), f (Function.update σ i false) ≤ f (Function.update σ i true)) :
    Monotone f := by
  intro σ τ hle
  -- Induct on the number of sites where `σ i = false ∧ τ i = true`
  have haux : ∀ (n : ℕ) (σ : SpinConfig V),
      σ ≤ τ → (Finset.univ.filter (fun i : V => σ i = false ∧ τ i = true)).card = n →
      f σ ≤ f τ := by
    intro n
    induction n with
    | zero =>
      intro σ hσ hcard
      have heq : σ = τ := by
        funext i
        have hnot : i ∉ Finset.univ.filter (fun j : V => σ j = false ∧ τ j = true) := by
          rw [Finset.card_eq_zero.mp hcard]; exact Finset.notMem_empty i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
        have hi := hσ i
        cases hsi : σ i <;> cases hti : τ i
        · rfl
        · exact absurd hti (hnot hsi)
        · rw [hsi, hti, Bool.le_iff_imp] at hi; exact Bool.noConfusion (hi rfl)
        · rfl
      rw [heq]
    | succ n ih =>
      intro σ hσ hcard
      have hne : (Finset.univ.filter (fun i : V => σ i = false ∧ τ i = true)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      have hi_ft := (Finset.mem_filter.mp hi).2
      let σ' : SpinConfig V := Function.update σ i true
      have hσ_eq : Function.update σ i false = σ := Function.update_eq_self_iff.mpr hi_ft.1.symm
      have hstep : f σ ≤ f σ' := by rw [← hσ_eq]; exact hflip i σ
      have hσ'_le : σ' ≤ τ := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [σ', hi_ft.2]
        · simpa [σ', hj] using hσ j
      have hfilt : Finset.univ.filter (fun j : V => σ' j = false ∧ τ j = true) =
          (Finset.univ.filter (fun j : V => σ j = false ∧ τ j = true)).erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, σ']
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      have hcard' : (Finset.univ.filter (fun j : V => σ' j = false ∧ τ j = true)).card = n := by
        rw [hfilt, Finset.card_erase_of_mem hi, hcard]; simp
      exact hstep.trans (ih σ' hσ'_le hcard')
  exact haux _ σ hle rfl

private lemma finiteIsing_cov_add_left_g1 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f₁ f₂ g : SpinConfig V → ℝ) :
    M.cov (fun σ => f₁ σ + f₂ σ) g = M.cov f₁ g + M.cov f₂ g := by
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
  ring

private lemma finiteIsing_cov_sub_left_g1 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f₁ f₂ g : SpinConfig V → ℝ) :
    M.cov (fun σ => f₁ σ - f₂ σ) g = M.cov f₁ g - M.cov f₂ g := by
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma finiteIsing_cov_add_right_g1 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f g₁ g₂ : SpinConfig V → ℝ) :
    M.cov f (fun σ => g₁ σ + g₂ σ) = M.cov f g₁ + M.cov f g₂ := by
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

private lemma finiteIsing_cov_sub_right_g1 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f g₁ g₂ : SpinConfig V → ℝ) :
    M.cov f (fun σ => g₁ σ - g₂ σ) = M.cov f g₁ - M.cov f g₂ := by
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

private lemma finiteIsing_cov_linear_expand_g1 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (a b : V → ℝ) :
    M.cov (fun σ => ∑ i : V, a i * spinVal (σ i)) (fun σ => ∑ j : V, b j * spinVal (σ j)) =
      ∑ i : V, ∑ j : V, a i * b j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) := by
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  have hprod : (∑ σ : SpinConfig V, M.prob σ *
        ((∑ i : V, a i * spinVal (σ i)) * (∑ j : V, b j * spinVal (σ j)))) =
      ∑ i : V, ∑ j : V, a i * b j * (∑ σ : SpinConfig V, M.prob σ * (spinVal (σ i) * spinVal (σ j))) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun σ _ => by ring
  have h1 : (∑ σ : SpinConfig V, M.prob σ * ∑ i : V, a i * spinVal (σ i)) =
      ∑ i : V, a i * (∑ σ : SpinConfig V, M.prob σ * spinVal (σ i)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
  have h2 : (∑ σ : SpinConfig V, M.prob σ * ∑ j : V, b j * spinVal (σ j)) =
      ∑ j : V, b j * (∑ σ : SpinConfig V, M.prob σ * spinVal (σ j)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => by ring
  have h12 : (∑ i : V, a i * ∑ σ : SpinConfig V, M.prob σ * spinVal (σ i)) *
        (∑ j : V, b j * ∑ σ : SpinConfig V, M.prob σ * spinVal (σ j)) =
      ∑ i : V, ∑ j : V, a i * b j *
        ((∑ σ : SpinConfig V, M.prob σ * spinVal (σ i)) *
         (∑ σ : SpinConfig V, M.prob σ * spinVal (σ j))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hprod, h1, h2, h12, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Section 2 Step 2a (P317–324, finite ferromagnetic Ising Lipschitz-cylinder covariance bound). -/
theorem finite_ising_lipschitz_cylinder_cov_le_linear_majorant_proof
    {V : Type*} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) :
    (∀ (F G : SpinConfig V → ℝ) (a b : V → ℝ),
      (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
      (∀ i σ, |F (Function.update σ i true) - F (Function.update σ i false)| ≤ 2 * a i) →
      (∀ j σ, |G (Function.update σ j true) - G (Function.update σ j false)| ≤ 2 * b j) →
      |M.cov F G| ≤
        ∑ i : V, ∑ j : V, a i * b j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j))) ∧
    (∀ {r s : ℕ} (φ : (Fin r → ℝ) → ℝ) (ψ : (Fin s → ℝ) → ℝ)
      (L : Fin r → ℝ) (K : Fin s → ℝ)
      (c : Fin r → V → ℝ) (d : Fin s → V → ℝ),
      (∀ m, 0 ≤ L m) → (∀ n, 0 ≤ K n) →
      (∀ x y : Fin r → ℝ, |φ x - φ y| ≤ ∑ m : Fin r, L m * |x m - y m|) →
      (∀ x y : Fin s → ℝ, |ψ x - ψ y| ≤ ∑ n : Fin s, K n * |x n - y n|) →
      let F : SpinConfig V → ℝ := fun σ => φ (fun m => ∑ i : V, c m i * spinVal (σ i))
      let G : SpinConfig V → ℝ := fun σ => ψ (fun n => ∑ j : V, d n j * spinVal (σ j))
      let a : V → ℝ := fun i => ∑ m : Fin r, L m * |c m i|
      let b : V → ℝ := fun j => ∑ n : Fin s, K n * |d n j|
      |M.cov F G| ≤
        ∑ i : V, ∑ j : V, a i * b j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j))) ∧
    (∀ (F G : SpinConfig V → ℝ) (a b w_a w_b : V → ℝ),
      (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
      (∀ i, a i ≤ w_a i) → (∀ j, b j ≤ w_b j) →
      (∀ i σ, |F (Function.update σ i true) - F (Function.update σ i false)| ≤ 2 * a i) →
      (∀ j σ, |G (Function.update σ j true) - G (Function.update σ j false)| ≤ 2 * b j) →
      |M.cov F G| ≤
        M.cov (fun σ => ∑ i : V, w_a i * spinVal (σ i))
              (fun σ => ∑ j : V, w_b j * spinVal (σ j))) := by
  have hfkg := (finite_ising_fkg_and_odds_monotone_proof M).1
  have hpart_a : ∀ (F G : SpinConfig V → ℝ) (a b : V → ℝ),
      (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
      (∀ i σ, |F (Function.update σ i true) - F (Function.update σ i false)| ≤ 2 * a i) →
      (∀ j σ, |G (Function.update σ j true) - G (Function.update σ j false)| ≤ 2 * b j) →
      |M.cov F G| ≤
        ∑ i : V, ∑ j : V, a i * b j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) := by
    intro F G a b _ _ hF hG
    let La : SpinConfig V → ℝ := fun σ => ∑ i : V, a i * spinVal (σ i)
    let Lb : SpinConfig V → ℝ := fun σ => ∑ j : V, b j * spinVal (σ j)
    have hL_flip : ∀ (w : V → ℝ) (i : V) (σ : SpinConfig V),
        (∑ k : V, w k * spinVal (Function.update σ i true k)) -
        (∑ k : V, w k * spinVal (Function.update σ i false k)) = 2 * w i := by
      intro w i σ
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [spinVal]; ring
      · intro j _ hji; simp [Function.update_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hLa_add : Monotone (fun σ => La σ + F σ) := spinConfig_monotone_of_single_flip_g1 _ fun i σ => by
      have h1 := hL_flip a i σ
      have h2 := (abs_le.mp (hF i σ)).1
      dsimp only [La]; linarith
    have hLa_sub : Monotone (fun σ => La σ - F σ) := spinConfig_monotone_of_single_flip_g1 _ fun i σ => by
      have h1 := hL_flip a i σ
      have h2 := (abs_le.mp (hF i σ)).2
      dsimp only [La]; linarith
    have hLb_add : Monotone (fun σ => Lb σ + G σ) := spinConfig_monotone_of_single_flip_g1 _ fun j σ => by
      have h1 := hL_flip b j σ
      have h2 := (abs_le.mp (hG j σ)).1
      dsimp only [Lb]; linarith
    have hLb_sub : Monotone (fun σ => Lb σ - G σ) := spinConfig_monotone_of_single_flip_g1 _ fun j σ => by
      have h1 := hL_flip b j σ
      have h2 := (abs_le.mp (hG j σ)).2
      dsimp only [Lb]; linarith
    have hpp := hfkg _ _ hLa_add hLb_add
    have hmm := hfkg _ _ hLa_sub hLb_sub
    have hpm := hfkg _ _ hLa_add hLb_sub
    have hmp := hfkg _ _ hLa_sub hLb_add
    rw [finiteIsing_cov_add_left_g1, finiteIsing_cov_add_right_g1, finiteIsing_cov_add_right_g1] at hpp
    rw [finiteIsing_cov_sub_left_g1, finiteIsing_cov_sub_right_g1, finiteIsing_cov_sub_right_g1] at hmm
    rw [finiteIsing_cov_add_left_g1, finiteIsing_cov_sub_right_g1, finiteIsing_cov_sub_right_g1] at hpm
    rw [finiteIsing_cov_sub_left_g1, finiteIsing_cov_add_right_g1, finiteIsing_cov_add_right_g1] at hmp
    rw [← finiteIsing_cov_linear_expand_g1 M a b]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hpart_a, ?_, ?_⟩
  · intro r s φ ψ L K c d hL hK hφ hψ F G a b
    have hflip_cyl : ∀ {q : ℕ} (η : (Fin q → ℝ) → ℝ) (M_lip : Fin q → ℝ) (w : Fin q → V → ℝ),
        (∀ x y, |η x - η y| ≤ ∑ m : Fin q, M_lip m * |x m - y m|) →
        ∀ i σ,
          |η (fun m => ∑ k : V, w m k * spinVal (Function.update σ i true k)) -
           η (fun m => ∑ k : V, w m k * spinVal (Function.update σ i false k))| ≤
          2 * ∑ m : Fin q, M_lip m * |w m i| := by
      intro q η M_lip w hη i σ
      refine (hη _ _).trans ?_
      rw [Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun m _ => ?_)
      have hdiff : (∑ k : V, w m k * spinVal (Function.update σ i true k)) -
          (∑ k : V, w m k * spinVal (Function.update σ i false k)) = 2 * w m i := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [spinVal]; ring
        · intro j _ hji; simp [Function.update_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    exact hpart_a F G a b
      (fun i => Finset.sum_nonneg fun m _ => mul_nonneg (hL m) (abs_nonneg _))
      (fun j => Finset.sum_nonneg fun n _ => mul_nonneg (hK n) (abs_nonneg _))
      (hflip_cyl φ L c hφ) (hflip_cyl ψ K d hψ)
  · intro F G a b w_a w_b ha hb hwa hwb hF hG
    have h1 := hpart_a F G a b ha hb hF hG
    rw [finiteIsing_cov_linear_expand_g1 M w_a w_b]
    refine h1.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    have hcov_nn : 0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) := by
      have hmono_spin : ∀ v : V, Monotone (fun σ : SpinConfig V => spinVal (σ v)) := fun v σ τ hle => by
        have hv := hle v
        unfold spinVal
        dsimp only
        cases h1 : σ v <;> cases h2 : τ v
        · exact le_rfl
        · norm_num
        · rw [h1, h2, Bool.le_iff_imp] at hv; exact Bool.noConfusion (hv rfl)
        · exact le_rfl
      exact hfkg _ _ (hmono_spin i) (hmono_spin j)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hwa i) (hwb j) (hb j) (le_trans (ha i) (hwa i))) hcov_nn

/-! ### Part 3: Step 2b — Reflection-Positive Semigroup Block & Sharp Decay (P307–316, P326–339) -/

private lemma semigroup_cs_iter_g1 {f : ℝ → ℝ}
    (hnn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hcs : ∀ t, 0 ≤ t → (f t) ^ 2 ≤ f 0 * f (2 * t))
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (f t) ^ (2 ^ n) ≤ (f 0) ^ (2 ^ n - 1) * f ((2 ^ n : ℝ) * t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow_eq : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
    have hstep1 : (f t) ^ (2 ^ (n + 1)) ≤ ((f 0) ^ (2 ^ n - 1) * f ((2 ^ n : ℝ) * t)) ^ 2 := by
      rw [hpow_eq, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (hnn t ht) _) ih 2
    have hcs_n := hcs ((2 ^ n : ℝ) * t) (mul_nonneg (by positivity) ht)
    have h2t : 2 * ((2 ^ n : ℝ) * t) = ((2 ^ (n + 1) : ℕ) : ℝ) * t := by
      push_cast; ring
    rw [h2t] at hcs_n
    calc (f t) ^ (2 ^ (n + 1))
        ≤ (f 0) ^ (2 * (2 ^ n - 1)) * (f ((2 ^ n : ℝ) * t)) ^ 2 := by
          refine hstep1.trans_eq ?_; rw [mul_pow, ← pow_mul]; ring_nf
      _ ≤ (f 0) ^ (2 * (2 ^ n - 1)) * (f 0 * f (((2 ^ (n + 1) : ℕ) : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left hcs_n (pow_nonneg (hnn 0 le_rfl) _)
      _ = (f 0) ^ (2 ^ (n + 1) - 1) * f (((2 ^ (n + 1) : ℕ) : ℝ) * t) := by
          have hexp : 2 * (2 ^ n - 1) + 1 = 2 ^ (n + 1) - 1 := by omega
          rw [← mul_assoc, ← pow_succ, hexp]
      _ = (f 0) ^ (2 ^ (n + 1) - 1) * f ((2 ^ (n + 1) : ℝ) * t) := by
          push_cast; rfl

private lemma semigroup_cs_exp_sharp_g1 {f : ℝ → ℝ} {r C : ℝ}
    (hnn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hcs : ∀ t, 0 ≤ t → (f t) ^ 2 ≤ f 0 * f (2 * t))
    (hC : 0 ≤ C)
    (hdec : ∀ t, 0 ≤ t → f t ≤ C * Real.exp (-r * t))
    (t : ℝ) (ht : 0 ≤ t) :
    f t ≤ f 0 * Real.exp (-r * t) := by
  by_cases hf0 : f 0 = 0
  · have h1 := hcs t ht
    rw [hf0, zero_mul] at h1
    have hft0 : f t = 0 := by nlinarith [hnn t ht]
    rw [hft0, hf0, zero_mul]
  · have hf0_pos : 0 < f 0 := lt_of_le_of_ne (hnn 0 le_rfl) (Ne.symm hf0)
    by_cases hC0 : C = 0
    · have h1 := hdec t ht
      rw [hC0, zero_mul] at h1
      exact h1.trans (mul_nonneg hf0_pos.le (Real.exp_pos _).le)
    · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      by_contra hlt
      push Not at hlt
      let q : ℝ := f t / (f 0 * Real.exp (-r * t))
      have hq_gt : 1 < q := (one_lt_div (mul_pos hf0_pos (Real.exp_pos _))).mpr hlt
      have hpow_bd : ∀ n : ℕ, q ^ (2 ^ n) ≤ C / f 0 := by
        intro n
        have hit := semigroup_cs_iter_g1 hnn hcs t ht n
        have hdn := hdec ((2 ^ n : ℝ) * t) (mul_nonneg (by positivity) ht)
        have hcomb : (f t) ^ (2 ^ n) ≤ (f 0) ^ (2 ^ n - 1) * (C * Real.exp (-r * ((2 ^ n : ℝ) * t))) :=
          hit.trans (mul_le_mul_of_nonneg_left hdn (pow_nonneg hf0_pos.le _))
        have hexp_pow : Real.exp (-r * ((2 ^ n : ℝ) * t)) = (Real.exp (-r * t)) ^ (2 ^ n) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [hexp_pow] at hcomb
        have hden_pos : 0 < (f 0 * Real.exp (-r * t)) ^ (2 ^ n) :=
          pow_pos (mul_pos hf0_pos (Real.exp_pos _)) _
        rw [div_pow]
        refine (div_le_iff₀ hden_pos).mpr ?_
        have h2n_ge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hrhs : C / f 0 * (f 0 * Real.exp (-r * t)) ^ (2 ^ n) =
            (f 0) ^ (2 ^ n - 1) * (C * (Real.exp (-r * t)) ^ (2 ^ n)) := by
          rw [mul_pow, show (f 0) ^ (2 ^ n) = f 0 * (f 0) ^ (2 ^ n - 1) by
            rw [← pow_succ', Nat.sub_add_cancel h2n_ge]]
          field_simp [hf0_pos.ne']
        rw [hrhs]
        exact hcomb
      have hdiv : Tendsto (fun n : ℕ => q ^ (2 ^ n)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hq_gt).comp
          (Filter.tendsto_atTop_mono (fun n : ℕ => Nat.lt_two_pow_self.le) tendsto_id)
      obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp hdiv (C / f 0 + 1)).exists
      linarith [hpow_bd n]

/-- Section 2 Step 2b (P307–316, P326–339, reflection-positive semigroup block on `(Ω, P)`). -/
theorem reflection_positive_semigroup_block_and_sharp_decay_proof
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (ϑ : Ω → Ω) (τ : ℝ → Ω → Ω)
    (hϑ_mp : MeasureTheory.MeasurePreserving ϑ P P)
    (hτ_mp : ∀ t : ℝ, MeasureTheory.MeasurePreserving (τ t) P P)
    (hϑ_inv : ∀ ω, ϑ (ϑ ω) = ω)
    (hτ_zero : ∀ ω, τ 0 ω = ω)
    (hτ_add : ∀ s t ω, τ (s + t) ω = τ s (τ t ω))
    (hϑτ : ∀ t ω, ϑ (τ t ω) = τ (-t) (ϑ ω))
    (𝒜 : Set (Ω → ℂ))
    (h𝒜_L2 : ∀ F ∈ 𝒜, MeasureTheory.MemLp F 2 P)
    (h𝒜_one : (fun _ : Ω => (1 : ℂ)) ∈ 𝒜)
    (h𝒜_add : ∀ F ∈ 𝒜, ∀ G ∈ 𝒜, (fun ω => F ω + G ω) ∈ 𝒜)
    (h𝒜_smul : ∀ (c : ℂ), ∀ F ∈ 𝒜, (fun ω => c * F ω) ∈ 𝒜)
    (h𝒜_shift : ∀ t : ℝ, 0 ≤ t → ∀ F ∈ 𝒜, (fun ω => F (τ t ω)) ∈ 𝒜)
    (hRP : ∀ F ∈ 𝒜,
      (∫ ω, star (F (ϑ ω)) * F ω ∂P).im = 0 ∧
      0 ≤ (∫ ω, star (F (ϑ ω)) * F ω ∂P).re) :
    let B : (Ω → ℂ) → (Ω → ℂ) → ℂ := fun F G => ∫ ω, star (F (ϑ ω)) * G ω ∂P
    let T : ℝ → (Ω → ℂ) → (Ω → ℂ) := fun t F ω => F (τ t ω)
    let pair : ℝ → (Ω → ℂ) → (Ω → ℂ) → ℝ := fun t F G => (B F (T t G)).re
    let centeredPart : (Ω → ℂ) → (Ω → ℂ) := fun F ω => F ω - ∫ ω', F ω' ∂P
    ((∀ t : ℝ, 0 ≤ t → ∀ F ∈ 𝒜, ∀ G ∈ 𝒜, B (T t F) G = B F (T t G)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ F ∈ 𝒜, 0 ≤ pair t F F)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ F ∈ 𝒜, (pair t F F) ^ 2 ≤ pair 0 F F * pair (2 * t) F F) ∧
    (∀ F ∈ 𝒜, ∀ t : ℝ, 0 ≤ t →
      pair t F F ≤ pair 0 F F ∧ pair t F F ≤ ∫ ω, ‖F ω‖ ^ 2 ∂P) ∧
    (∀ F ∈ 𝒜, centeredPart F ∈ 𝒜 ∧ (∫ ω, centeredPart F ω ∂P) = 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        pair t (centeredPart F) (centeredPart F) = pair t F F - ‖∫ ω, F ω ∂P‖ ^ 2) ∧
    (∀ (r : ℝ), 0 ≤ r → ∀ (Cyl₀ : Set (Ω → ℂ)), Cyl₀ ⊆ 𝒜 →
      (∀ w ∈ Cyl₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t w w ≤ C * Real.exp (-r * t)) →
      ∀ v ∈ 𝒜,
        (∀ ε : ℝ, 0 < ε → ∃ w ∈ Cyl₀, pair 0 (fun ω => v ω - w ω) (fun ω => v ω - w ω) < ε) →
        ∀ t : ℝ, 0 ≤ t → pair t v v ≤ pair 0 v v * Real.exp (-r * t)) := by
  intro B T pair centeredPart
  have hmem_ϑ : ∀ F ∈ 𝒜, MemLp (fun ω => F (ϑ ω)) 2 P := fun F hF =>
    (h𝒜_L2 F hF).comp_measurePreserving hϑ_mp
  have hmem_τ : ∀ (t : ℝ) (F : Ω → ℂ), F ∈ 𝒜 → MemLp (T t F) 2 P := fun t F hF =>
    (h𝒜_L2 F hF).comp_measurePreserving (hτ_mp t)
  have hB_int : ∀ F ∈ 𝒜, ∀ G ∈ 𝒜, Integrable (fun ω => star (F (ϑ ω)) * G ω) P := fun F hF G hG =>
    (hmem_ϑ F hF).star.integrable_mul (h𝒜_L2 G hG)
  have hF_int : ∀ F ∈ 𝒜, Integrable F P := fun F hF =>
    (h𝒜_L2 F hF).integrable one_le_two
  -- Measurable equivalences for `ϑ` and `τ t` so `integral_comp` applies cleanly to any function
  let eϑ : Ω ≃ᵐ Ω :=
    { toFun := ϑ, invFun := ϑ, left_inv := hϑ_inv, right_inv := hϑ_inv,
      measurable_toFun := hϑ_mp.measurable, measurable_invFun := hϑ_mp.measurable }
  let eτ : ℝ → (Ω ≃ᵐ Ω) := fun t =>
    { toFun := τ t, invFun := τ (-t),
      left_inv := fun ω => by rw [← hτ_add, neg_add_cancel, hτ_zero],
      right_inv := fun ω => by rw [← hτ_add, add_neg_cancel, hτ_zero],
      measurable_toFun := (hτ_mp t).measurable, measurable_invFun := (hτ_mp (-t)).measurable }
  -- Helper: Hermiticity `B G F = star (B F G)`
  have hB_herm : ∀ F ∈ 𝒜, ∀ G ∈ 𝒜, B G F = star (B F G) := by
    intro F _ G _
    dsimp only [B]
    have hcomp' : (∫ ω, star (G (ϑ (ϑ ω))) * F (ϑ ω) ∂P) = ∫ ω, star (G (ϑ ω)) * F ω ∂P :=
      hϑ_mp.integral_comp eϑ.measurableEmbedding (fun ω => star (G (ϑ ω)) * F ω)
    rw [← hcomp']
    simp_rw [hϑ_inv]
    rw [show (star (∫ ω, star (F (ϑ ω)) * G ω ∂P)) = ∫ ω, star (star (F (ϑ ω)) * G ω) ∂P from
      (integral_conj (f := fun ω => star (F (ϑ ω)) * G ω) (μ := P)).symm]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [mul_comm]
  -- Helper: Sesquilinearity of `B`
  have hB_add_left : ∀ F₁ ∈ 𝒜, ∀ F₂ ∈ 𝒜, ∀ G ∈ 𝒜,
      B (fun ω => F₁ ω + F₂ ω) G = B F₁ G + B F₂ G := by
    intro F₁ h1 F₂ h2 G hG
    dsimp only [B]
    have hfun : (fun ω => star (F₁ (ϑ ω) + F₂ (ϑ ω)) * G ω) =
        fun ω => star (F₁ (ϑ ω)) * G ω + star (F₂ (ϑ ω)) * G ω := funext fun ω => by
      rw [star_add, add_mul]
    rw [hfun, integral_add (hB_int F₁ h1 G hG) (hB_int F₂ h2 G hG)]
  have hB_add_right : ∀ F ∈ 𝒜, ∀ G₁ ∈ 𝒜, ∀ G₂ ∈ 𝒜,
      B F (fun ω => G₁ ω + G₂ ω) = B F G₁ + B F G₂ := by
    intro F hF G₁ h1 G₂ h2
    dsimp only [B]
    have hfun : (fun ω => star (F (ϑ ω)) * (G₁ ω + G₂ ω)) =
        fun ω => star (F (ϑ ω)) * G₁ ω + star (F (ϑ ω)) * G₂ ω := funext fun ω => mul_add _ _ _
    rw [hfun, integral_add (hB_int F hF G₁ h1) (hB_int F hF G₂ h2)]
  have hB_smul_left : ∀ (c : ℂ) (F : Ω → ℂ) (G : Ω → ℂ),
      B (fun ω => c * F ω) G = star c * B F G := by
    intro c F G
    dsimp only [B]
    have hfun : (fun ω => star (c * F (ϑ ω)) * G ω) = fun ω => star c * (star (F (ϑ ω)) * G ω) :=
      funext fun ω => by rw [star_mul', mul_assoc]
    rw [hfun, integral_const_mul]
  have hB_smul_right : ∀ (c : ℂ) (F : Ω → ℂ) (G : Ω → ℂ),
      B F (fun ω => c * G ω) = c * B F G := by
    intro c F G
    dsimp only [B]
    have hfun : (fun ω => star (F (ϑ ω)) * (c * G ω)) = fun ω => c * (star (F (ϑ ω)) * G ω) :=
      funext fun ω => by ring
    rw [hfun, integral_const_mul]
  -- Helper: Cauchy–Schwarz for reflection-positive Hermitian form `B` on `𝒜`
  have hB_cs : ∀ F ∈ 𝒜, ∀ G ∈ 𝒜, ‖B F G‖ ^ 2 ≤ (B F F).re * (B G G).re := by
    intro F hF G hG
    by_cases h0 : B F G = 0
    · rw [h0, norm_zero, sq, zero_mul]
      exact mul_nonneg (hRP F hF).2 (hRP G hG).2
    · let u : ℂ := B F G / (‖B F G‖ : ℂ)
      have hnorm_pos : 0 < ‖B F G‖ := norm_pos_iff.mpr h0
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
          div_self hnorm_pos.ne']
      have hu_mul : star u * B F G = (‖B F G‖ : ℂ) := by
        dsimp only [u]
        rw [star_div₀, RCLike.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
            Complex.conj_mul', div_eq_iff (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
        ring
      have hu_star_mul : star u * u = 1 := by
        rw [RCLike.star_def, Complex.conj_mul', hu_norm]; norm_num
      have hquad : ∀ r : ℝ, 0 ≤ (B F F).re * r ^ 2 + 2 * ‖B F G‖ * r + (B G G).re := by
        intro r
        have hmem : (fun ω => ((r : ℂ) * u) * F ω + G ω) ∈ 𝒜 :=
          h𝒜_add _ (h𝒜_smul ((r : ℂ) * u) F hF) G hG
        have hnn : 0 ≤ (B (fun ω => ((r : ℂ) * u) * F ω + G ω) (fun ω => ((r : ℂ) * u) * F ω + G ω)).re :=
          (hRP _ hmem).2
        have hsr : star (r : ℂ) = (r : ℂ) := by rw [RCLike.star_def, Complex.conj_ofReal]
        have hexp : B (fun ω => ((r : ℂ) * u) * F ω + G ω) (fun ω => ((r : ℂ) * u) * F ω + G ω) =
            ((r ^ 2 : ℝ) : ℂ) * B F F + (2 * (r : ℂ) * (‖B F G‖ : ℂ)) + B G G := by
          rw [hB_add_left _ (h𝒜_smul _ F hF) G hG _ hmem,
              hB_add_right _ (h𝒜_smul _ F hF) _ (h𝒜_smul _ F hF) G hG,
              hB_add_right G hG _ (h𝒜_smul _ F hF) G hG,
              hB_smul_left, hB_smul_right, hB_smul_left, hB_smul_right, hB_herm F hF G hG]
          have h1 : star ((r : ℂ) * u) * (((r : ℂ) * u) * B F F) = ((r ^ 2 : ℝ) : ℂ) * B F F := by
            rw [star_mul', hsr]
            calc (r : ℂ) * star u * ((r : ℂ) * u * B F F)
                = ((r : ℂ) * (r : ℂ)) * (star u * u) * B F F := by ring
              _ = ((r ^ 2 : ℝ) : ℂ) * B F F := by rw [hu_star_mul]; push_cast; ring
          have h2 : star ((r : ℂ) * u) * B F G = (r : ℂ) * (‖B F G‖ : ℂ) := by
            rw [star_mul', hsr, mul_assoc, hu_mul]
          have h3 : ((r : ℂ) * u) * star (B F G) = (r : ℂ) * (‖B F G‖ : ℂ) := by
            have hconj : star (B F G) * u = (‖B F G‖ : ℂ) := by
              have hc := congrArg star hu_mul
              rw [star_mul', star_star] at hc
              exact (mul_comm _ _).trans (hc.trans (by rw [RCLike.star_def, Complex.conj_ofReal]))
            calc (r : ℂ) * u * star (B F G) = (r : ℂ) * (star (B F G) * u) := by ring
              _ = (r : ℂ) * (‖B F G‖ : ℂ) := by rw [hconj]
          rw [h1, h2, h3]; ring
        rw [hexp] at hnn
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.re_ofNat, Complex.im_ofNat, mul_zero] at hnn
        linarith
      by_cases ha : (B F F).re = 0
      · exfalso
        have hlin := hquad (-(((B G G).re + 1) / (2 * ‖B F G‖)))
        rw [ha, zero_mul, zero_add] at hlin
        have hcancel : 2 * ‖B F G‖ * -(((B G G).re + 1) / (2 * ‖B F G‖)) = -((B G G).re + 1) := by
          field_simp [hnorm_pos.ne']
        rw [hcancel] at hlin
        linarith
      · have ha_pos : 0 < (B F F).re := lt_of_le_of_ne (hRP F hF).2 (Ne.symm ha)
        have hmin := hquad (-‖B F G‖ / (B F F).re)
        have hsimp : (B F F).re * (-‖B F G‖ / (B F F).re) ^ 2 +
            2 * ‖B F G‖ * (-‖B F G‖ / (B F F).re) + (B G G).re =
            ((B F F).re * (B G G).re - ‖B F G‖ ^ 2) / (B F F).re := by
          field_simp [ha_pos.ne']; ring
        rw [hsimp, div_nonneg_iff] at hmin
        rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
  -- (a) Symmetry `B (T t F) G = B F (T t G)` and nonnegativity `0 ≤ pair t F F`
  have hsymm : ∀ t : ℝ, 0 ≤ t → ∀ F ∈ 𝒜, ∀ G ∈ 𝒜, B (T t F) G = B F (T t G) := by
    intro t _ F _ G _
    dsimp only [B, T]
    have hrew : ∀ ω, τ t (ϑ ω) = ϑ (τ (-t) ω) := fun ω => by
      rw [hϑτ (-t) ω, neg_neg]
    simp_rw [hrew]
    have hcomp := (hτ_mp t).integral_comp (eτ t).measurableEmbedding
      (fun ω => star (F (ϑ (τ (-t) ω))) * G ω)
    rw [← hcomp]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only [eτ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [← hτ_add (-t) t ω, neg_add_cancel, hτ_zero]
  have hpair_nn : ∀ t : ℝ, 0 ≤ t → ∀ F ∈ 𝒜, 0 ≤ pair t F F := by
    intro t ht F hF
    dsimp only [pair]
    have hhalf : T t F = T (t / 2) (T (t / 2) F) := by
      funext ω; dsimp only [T]; rw [← hτ_add (t / 2) (t / 2) ω, add_halves]
    rw [hhalf, ← hsymm (t / 2) (by linarith) F hF (T (t / 2) F) (h𝒜_shift (t / 2) (by linarith) F hF)]
    exact (hRP (T (t / 2) F) (h𝒜_shift (t / 2) (by linarith) F hF)).2
  -- (b) `semigroup_cs`
  have hcs : ∀ t : ℝ, 0 ≤ t → ∀ F ∈ 𝒜, (pair t F F) ^ 2 ≤ pair 0 F F * pair (2 * t) F F := by
    intro t ht F hF
    have hTF : T t F ∈ 𝒜 := h𝒜_shift t ht F hF
    have h1 := hB_cs F hF (T t F) hTF
    have hre_le : (pair t F F) ^ 2 ≤ ‖B F (T t F)‖ ^ 2 := by
      dsimp only [pair]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2 |> fun h => by
        rwa [sq_abs] at h
    have hT0 : T 0 F = F := funext fun ω => by dsimp only [T]; rw [hτ_zero]
    have hT2t : T t (T t F) = T (2 * t) F := funext fun ω => by
      dsimp only [T]; rw [← hτ_add t t ω, two_mul]
    have hB_TT : B (T t F) (T t F) = B F (T (2 * t) F) := by
      rw [hsymm t ht F hF (T t F) hTF, hT2t]
    dsimp only [pair] at hre_le ⊢
    rw [hT0, ← hB_TT]
    exact hre_le.trans h1
  -- (c) Uniform L² bound + contraction
  have hL2_bound : ∀ F ∈ 𝒜, ∀ t : ℝ, 0 ≤ t → pair t F F ≤ ∫ ω, ‖F ω‖ ^ 2 ∂P := by
    intro F hF t _
    have hTF_L2 : MemLp (T t F) 2 P := hmem_τ t F hF
    have hϑF_L2 : MemLp (fun ω => F (ϑ ω)) 2 P := hmem_ϑ F hF
    have hsq_ϑ : Integrable (fun ω => ‖F (ϑ ω)‖ ^ 2) P := hϑF_L2.norm.integrable_sq
    have hsq_τ : Integrable (fun ω => ‖T t F ω‖ ^ 2) P := hTF_L2.norm.integrable_sq
    have hint_prod : Integrable (fun ω => star (F (ϑ ω)) * T t F ω) P :=
      hϑF_L2.star.integrable_mul hTF_L2
    have hpt : ∀ ω, ‖star (F (ϑ ω)) * T t F ω‖ ≤ (1 / 2 : ℝ) * (‖F (ϑ ω)‖ ^ 2 + ‖T t F ω‖ ^ 2) := by
      intro ω
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖F (ϑ ω)‖ - ‖T t F ω‖)]
    have hle1 : pair t F F ≤ ‖B F (T t F)‖ := Complex.re_le_norm _
    have hle2 : ‖B F (T t F)‖ ≤ ∫ ω, ‖star (F (ϑ ω)) * T t F ω‖ ∂P := norm_integral_le_integral_norm _
    have hle3 : (∫ ω, ‖star (F (ϑ ω)) * T t F ω‖ ∂P) ≤
        ∫ ω, (1 / 2 : ℝ) * (‖F (ϑ ω)‖ ^ 2 + ‖T t F ω‖ ^ 2) ∂P :=
      integral_mono hint_prod.norm ((hsq_ϑ.add hsq_τ).const_mul (1 / 2 : ℝ)) hpt
    have heq4 : (∫ ω, (1 / 2 : ℝ) * (‖F (ϑ ω)‖ ^ 2 + ‖T t F ω‖ ^ 2) ∂P) = ∫ ω, ‖F ω‖ ^ 2 ∂P := by
      rw [integral_const_mul, integral_add hsq_ϑ hsq_τ,
          hϑ_mp.integral_comp eϑ.measurableEmbedding (fun ω => ‖F ω‖ ^ 2),
          (hτ_mp t).integral_comp (eτ t).measurableEmbedding (fun ω => ‖F ω‖ ^ 2)]
      ring
    exact (hle1.trans hle2).trans (hle3.trans_eq heq4)
  have hcontract : ∀ F ∈ 𝒜, ∀ t : ℝ, 0 ≤ t → pair t F F ≤ pair 0 F F := by
    intro F hF t ht
    have h1 := semigroup_cs_exp_sharp_g1 (f := fun s => pair s F F) (r := 0) (C := ∫ ω, ‖F ω‖ ^ 2 ∂P)
      (fun s hs => hpair_nn s hs F hF) (fun s hs => hcs s hs F hF)
      (integral_nonneg fun ω => sq_nonneg _)
      (fun s hs => by simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hL2_bound F hF s hs)
      t ht
    simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using h1
  -- (d) `invariant_centeredPart`
  have hcent : ∀ F ∈ 𝒜, centeredPart F ∈ 𝒜 ∧ (∫ ω, centeredPart F ω ∂P) = 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        pair t (centeredPart F) (centeredPart F) = pair t F F - ‖∫ ω, F ω ∂P‖ ^ 2 := by
    intro F hF
    let c : ℂ := ∫ ω', F ω' ∂P
    have hcF_eq : centeredPart F = fun ω => F ω + (-c) * (fun _ : Ω => (1 : ℂ)) ω :=
      funext fun ω => by dsimp only [centeredPart, c]; ring
    have hcF_mem : centeredPart F ∈ 𝒜 := by
      rw [hcF_eq]; exact h𝒜_add F hF _ (h𝒜_smul (-c) _ h𝒜_one)
    have hcF_int0 : (∫ ω, centeredPart F ω ∂P) = 0 := by
      dsimp only [centeredPart]
      rw [integral_sub (hF_int F hF) (integrable_const _), integral_const]
      simp [Measure.real, measure_univ]
    refine ⟨hcF_mem, hcF_int0, fun t ht => ?_⟩
    have hTcF_eq : T t (centeredPart F) = fun ω => T t F ω + (-c) * (fun _ : Ω => (1 : ℂ)) ω :=
      funext fun ω => by dsimp only [T, centeredPart, c]; ring
    have hTF : T t F ∈ 𝒜 := h𝒜_shift t ht F hF
    have hB_one_one : B (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) = 1 := by
      dsimp only [B]; simp [integral_const, Measure.real, measure_univ]
    have hB_one_TF : B (fun _ => (1 : ℂ)) (T t F) = c := by
      dsimp only [B, T, c]
      simpa only [star_one, one_mul] using (hτ_mp t).integral_comp (eτ t).measurableEmbedding F
    have hB_F_one : B F (fun _ => (1 : ℂ)) = star c := by
      dsimp only [B, c]
      simp_rw [mul_one, RCLike.star_def]
      rw [hϑ_mp.integral_comp eϑ.measurableEmbedding (fun ω => starRingEnd ℂ (F ω)), integral_conj]
    have hB_exp : B (centeredPart F) (T t (centeredPart F)) = B F (T t F) - (‖c‖ ^ 2 : ℂ) := by
      rw [hTcF_eq, hcF_eq,
          hB_add_left F hF _ (h𝒜_smul (-c) _ h𝒜_one) _ (h𝒜_add _ hTF _ (h𝒜_smul (-c) _ h𝒜_one)),
          hB_add_right F hF (T t F) hTF _ (h𝒜_smul (-c) _ h𝒜_one),
          hB_add_right _ (h𝒜_smul (-c) _ h𝒜_one) (T t F) hTF _ (h𝒜_smul (-c) _ h𝒜_one),
          hB_smul_right (-c) F (fun _ => (1 : ℂ)),
          hB_smul_left (-c) (fun _ => (1 : ℂ)) (T t F),
          hB_smul_left (-c) (fun _ => (1 : ℂ)) (fun _ => (-c) * (1 : ℂ)),
          hB_smul_right (-c) (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)),
          hB_one_one, hB_one_TF, hB_F_one]
      have hcc : star c * c = (‖c‖ ^ 2 : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul']
      have hcc' : c * star c = (‖c‖ ^ 2 : ℂ) := by rw [mul_comm, hcc]
      rw [star_neg]
      calc B F (T t F) + -c * star c + (-star c * c + -star c * (-c * 1))
          = B F (T t F) - c * star c := by ring
        _ = B F (T t F) - (‖c‖ ^ 2 : ℂ) := by rw [hcc']
    dsimp only [pair]
    rw [hB_exp, Complex.sub_re]
    norm_cast
  -- (e) `decay_on_cyl_to_centered` with sharp constant `pair 0 v v`
  have hclosure : ∀ (r : ℝ), 0 ≤ r → ∀ (Cyl₀ : Set (Ω → ℂ)), Cyl₀ ⊆ 𝒜 →
      (∀ w ∈ Cyl₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t w w ≤ C * Real.exp (-r * t)) →
      ∀ v ∈ 𝒜,
        (∀ ε : ℝ, 0 < ε → ∃ w ∈ Cyl₀, pair 0 (fun ω => v ω - w ω) (fun ω => v ω - w ω) < ε) →
        ∀ t : ℝ, 0 ≤ t → pair t v v ≤ pair 0 v v * Real.exp (-r * t) := by
    intro r _ Cyl₀ hCyl_sub hCyl_dec v hv happrox t ht
    -- Triangle inequality for the positive semidefinite seminorm `√(pair s · ·)` (`s ≥ 0`)
    have htri : ∀ (s : ℝ), 0 ≤ s → ∀ u₁ ∈ 𝒜, ∀ u₂ ∈ 𝒜,
        Real.sqrt (pair s (fun ω => u₁ ω + u₂ ω) (fun ω => u₁ ω + u₂ ω)) ≤
          Real.sqrt (pair s u₁ u₁) + Real.sqrt (pair s u₂ u₂) := by
      intro s hs u₁ hu₁ u₂ hu₂
      have hTu₁ : T (s / 2) u₁ ∈ 𝒜 := h𝒜_shift (s / 2) (by linarith) u₁ hu₁
      have hTu₂ : T (s / 2) u₂ ∈ 𝒜 := h𝒜_shift (s / 2) (by linarith) u₂ hu₂
      have hT_half : ∀ a b : Ω → ℂ, a ∈ 𝒜 → b ∈ 𝒜 →
          B a (T s b) = B (T (s / 2) a) (T (s / 2) b) := fun a b ha hb => by
        have hh : T s b = T (s / 2) (T (s / 2) b) := funext fun ω => by
          dsimp only [T]; rw [← hτ_add (s / 2) (s / 2) ω, add_halves]
        rw [hh, ← hsymm (s / 2) (by linarith) a ha _ (h𝒜_shift (s / 2) (by linarith) b hb)]
      have hcs_s : pair s u₁ u₂ ≤ Real.sqrt (pair s u₁ u₁) * Real.sqrt (pair s u₂ u₂) := by
        have h1 := hB_cs (T (s / 2) u₁) hTu₁ (T (s / 2) u₂) hTu₂
        have hre : (pair s u₁ u₂) ^ 2 ≤ pair s u₁ u₁ * pair s u₂ u₂ := by
          dsimp only [pair]
          rw [hT_half u₁ u₂ hu₁ hu₂, hT_half u₁ u₁ hu₁ hu₁, hT_half u₂ u₂ hu₂ hu₂]
          have hre0 : ((B (T (s / 2) u₁) (T (s / 2) u₂)).re) ^ 2 ≤ ‖B (T (s / 2) u₁) (T (s / 2) u₂)‖ ^ 2 := by
            have h0 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (B (T (s / 2) u₁) (T (s / 2) u₂))) 2
            rwa [sq_abs] at h0
          exact hre0.trans h1
        have hsq := Real.sqrt_le_sqrt hre
        rw [Real.sqrt_mul (hpair_nn s hs u₁ hu₁)] at hsq
        exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at hsq)
      have hpair_add : pair s (fun ω => u₁ ω + u₂ ω) (fun ω => u₁ ω + u₂ ω) =
          pair s u₁ u₁ + 2 * pair s u₁ u₂ + pair s u₂ u₂ := by
        dsimp only [pair]
        have hTadd : T s (fun ω => u₁ ω + u₂ ω) = fun ω => T s u₁ ω + T s u₂ ω := rfl
        rw [hTadd, hB_add_left u₁ hu₁ u₂ hu₂ _ (h𝒜_add _ (h𝒜_shift s hs u₁ hu₁) _ (h𝒜_shift s hs u₂ hu₂)),
            hB_add_right u₁ hu₁ _ (h𝒜_shift s hs u₁ hu₁) _ (h𝒜_shift s hs u₂ hu₂),
            hB_add_right u₂ hu₂ _ (h𝒜_shift s hs u₁ hu₁) _ (h𝒜_shift s hs u₂ hu₂)]
        have hsym_u : (B u₂ (T s u₁)).re = (B u₁ (T s u₂)).re := by
          rw [hT_half u₂ u₁ hu₂ hu₁, hT_half u₁ u₂ hu₁ hu₂, hB_herm _ hTu₁ _ hTu₂,
              RCLike.star_def, Complex.conj_re]
        simp only [Complex.add_re]
        linarith
      have hsq_le : pair s (fun ω => u₁ ω + u₂ ω) (fun ω => u₁ ω + u₂ ω) ≤
          (Real.sqrt (pair s u₁ u₁) + Real.sqrt (pair s u₂ u₂)) ^ 2 := by
        rw [hpair_add]
        have h1 : (Real.sqrt (pair s u₁ u₁)) ^ 2 = pair s u₁ u₁ := Real.sq_sqrt (hpair_nn s hs u₁ hu₁)
        have h2 : (Real.sqrt (pair s u₂ u₂)) ^ 2 = pair s u₂ u₂ := Real.sq_sqrt (hpair_nn s hs u₂ hu₂)
        nlinarith [hcs_s]
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    -- Show `√(pair t v v) ≤ √(pair 0 v v) * exp(-(r/2) * t)` by arbitrary `ε > 0`
    have hsqrt_le : Real.sqrt (pair t v v) ≤ Real.sqrt (pair 0 v v) * Real.exp (-(r / 2) * t) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      let δ : ℝ := ε / (1 + Real.exp (-(r / 2) * t))
      have hδ_pos : 0 < δ := div_pos hε (by positivity)
      obtain ⟨w, hwCyl, hvw_lt⟩ := happrox (δ ^ 2) (sq_pos_of_pos hδ_pos)
      have hw : w ∈ 𝒜 := hCyl_sub hwCyl
      obtain ⟨C, hC, hw_dec⟩ := hCyl_dec w hwCyl
      have hw_sharp : pair t w w ≤ pair 0 w w * Real.exp (-r * t) :=
        semigroup_cs_exp_sharp_g1 (f := fun s => pair s w w)
          (fun s hs => hpair_nn s hs w hw) (fun s hs => hcs s hs w hw) hC hw_dec t ht
      have hsub_mem : (fun ω => v ω - w ω) ∈ 𝒜 := by
        have heq : (fun ω => v ω - w ω) = fun ω => v ω + (-1 : ℂ) * w ω := funext fun ω => by ring
        rw [heq]; exact h𝒜_add v hv _ (h𝒜_smul (-1) w hw)
      have hsub_symm : (fun ω => w ω - v ω) ∈ 𝒜 := by
        have heq : (fun ω => w ω - v ω) = fun ω => (-1 : ℂ) * (v ω - w ω) := funext fun ω => by ring
        rw [heq]; exact h𝒜_smul (-1) _ hsub_mem
      have hpair_neg : pair 0 (fun ω => w ω - v ω) (fun ω => w ω - v ω) =
          pair 0 (fun ω => v ω - w ω) (fun ω => v ω - w ω) := by
        have heq : (fun ω => w ω - v ω) = fun ω => (-1 : ℂ) * (v ω - w ω) := funext fun ω => by ring
        have hT0 : ∀ u : Ω → ℂ, T 0 u = u := fun u => funext fun ω => by dsimp only [T]; rw [hτ_zero]
        dsimp only [pair]
        rw [hT0 (fun ω => w ω - v ω), hT0 (fun ω => v ω - w ω), heq,
            hB_smul_left (-1) (fun ω => v ω - w ω),
            hB_smul_right (-1) (fun ω => v ω - w ω) (fun ω => v ω - w ω)]
        simp
      have hsqrt_vw : Real.sqrt (pair 0 (fun ω => v ω - w ω) (fun ω => v ω - w ω)) ≤ δ :=
        (Real.sqrt_le_sqrt hvw_lt.le).trans_eq (Real.sqrt_sq hδ_pos.le)
      have hv_split : v = fun ω => w ω + (v ω - w ω) := funext fun ω => by ring
      have hw_split : w = fun ω => v ω + (w ω - v ω) := funext fun ω => by ring
      have h1 : Real.sqrt (pair t v v) ≤
          Real.sqrt (pair t w w) + Real.sqrt (pair t (fun ω => v ω - w ω) (fun ω => v ω - w ω)) := by
        conv_lhs => rw [hv_split]
        exact htri t ht w hw _ hsub_mem
      have h2 : Real.sqrt (pair t w w) ≤ Real.sqrt (pair 0 w w) * Real.exp (-(r / 2) * t) := by
        have hsq := Real.sqrt_le_sqrt hw_sharp
        rw [Real.sqrt_mul (hpair_nn 0 le_rfl w hw),
            show Real.sqrt (Real.exp (-r * t)) = Real.exp (-(r / 2) * t) by
              rw [← Real.sqrt_sq (Real.exp_pos (-(r / 2) * t)).le, ← Real.exp_nat_mul]
              congr 1; push_cast; ring] at hsq
        exact hsq
      have h3 : Real.sqrt (pair t (fun ω => v ω - w ω) (fun ω => v ω - w ω)) ≤ δ :=
        (Real.sqrt_le_sqrt (hcontract _ hsub_mem t ht)).trans hsqrt_vw
      have h4 : Real.sqrt (pair 0 w w) ≤ Real.sqrt (pair 0 v v) + δ := by
        have h4a : Real.sqrt (pair 0 w w) ≤
            Real.sqrt (pair 0 v v) + Real.sqrt (pair 0 (fun ω => w ω - v ω) (fun ω => w ω - v ω)) := by
          conv_lhs => rw [hw_split]
          exact htri 0 le_rfl v hv _ hsub_symm
        rw [hpair_neg] at h4a
        linarith
      have h5 : δ * Real.exp (-(r / 2) * t) + δ = ε := by
        dsimp only [δ]
        have hpos : (0 : ℝ) < 1 + Real.exp (-(r / 2) * t) := by positivity
        field_simp [hpos.ne']; ring
      have h6 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(r / 2) * t)).le
      linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (hpair_nn t ht v hv), mul_pow, Real.sq_sqrt (hpair_nn 0 le_rfl v hv),
        ← Real.exp_nat_mul] at hsq
    simpa only [show (2 : ℕ) * (-(r / 2) * t) = -r * t by push_cast; ring] using hsq
  exact ⟨⟨hsymm, hpair_nn⟩, hcs, fun F hF t ht => ⟨hcontract F hF t ht, hL2_bound F hF t ht⟩,
         hcent, hclosure⟩

/-! ### Part 4: Step 2c — Complex Cylinder Domination (`× 2`) & Separated Lattice `(2.2)` Decay -/

/-- Section 2 Step 2c (P323–337):
- `(a)` If the covariances of the real part and of the imaginary part of `F` at all times `t ≥ 0` are
 bounded in absolute value by those of a real `W`, the reflection pairing of the centered `F` is at
 most twice the pairing of the centered `W` (`cyl_dominated_by_linear`);
- `(b)` Separated-support lattice `(2.2)` exponential decay for real separation `D ≥ R` (no
 short-distance `C_0 * A_R` cap needed; applies directly to real `t ≥ 1` with `D = t * R`). -/
theorem sec2_reflection_cyl_domination_and_lattice_linear_exp_decay_proof
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (ϑ : Ω → Ω) (τ : ℝ → Ω → Ω)
    (hϑ_mp : MeasureTheory.MeasurePreserving ϑ P P)
    (hτ_mp : ∀ t : ℝ, MeasureTheory.MeasurePreserving (τ t) P P) :
    (∀ (F : Ω → ℂ) (W : Ω → ℝ),
      MeasureTheory.MemLp F 2 P → MeasureTheory.MemLp W 2 P →
      let F0 : Ω → ℂ := fun ω => F ω - ∫ ω', F ω' ∂P
      let W0 : Ω → ℂ := fun ω => ((W ω - ∫ ω', W ω' ∂P : ℝ) : ℂ)
      let covR : (Ω → ℝ) → (Ω → ℝ) → ℝ := fun f g =>
        (∫ ω, f ω * g ω ∂P) - (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P)
      (∀ t : ℝ, 0 ≤ t →
        |covR (fun ω => (F (ϑ ω)).re) (fun ω => (F (τ t ω)).re)| ≤
          covR (fun ω => W (ϑ ω)) (fun ω => W (τ t ω)) ∧
        |covR (fun ω => (F (ϑ ω)).im) (fun ω => (F (τ t ω)).im)| ≤
          covR (fun ω => W (ϑ ω)) (fun ω => W (τ t ω))) →
      ∀ t : ℝ, 0 ≤ t →
        (∫ ω, star (F0 (ϑ ω)) * F0 (τ t ω) ∂P).re ≤
          2 * (∫ ω, star (W0 (ϑ ω)) * W0 (τ t ω) ∂P).re) ∧
    (∀ (R : ℕ), 1 ≤ R → ∀ (A_R C_cov c_lat D : ℝ),
      0 ≤ A_R → 0 ≤ C_cov → 0 ≤ c_lat → (R : ℝ) ≤ D →
      ∀ (covSpin : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ),
        (∀ x y, (R : ℝ) ≤ |((y.2.2 - x.2.2 : ℤ) : ℝ)| →
          covSpin x y ≤ C_cov * A_R * Real.exp (-c_lat * |((y.2.2 - x.2.2 : ℤ) : ℝ)| / (R : ℝ))) →
        ∀ (S_a S_b : Finset (ℤ × ℤ × ℤ)) (a b : (ℤ × ℤ × ℤ) → ℝ),
          (∀ i ∈ S_a, 0 ≤ a i) →
          (∀ j ∈ S_b, 0 ≤ b j) →
          (∀ i ∈ S_a, ∀ j ∈ S_b, D ≤ ((j.2.2 - i.2.2 : ℤ) : ℝ)) →
          ∑ i ∈ S_a, ∑ j ∈ S_b, a i * b j * covSpin i j ≤
            C_cov * A_R * Real.exp (-c_lat * D / (R : ℝ)) *
              (∑ i ∈ S_a, a i) * (∑ j ∈ S_b, b j)) := by
  constructor
  · intro F W hF_L2 hW_L2 F0 W0 covR hcov t ht
    -- Helper: for square-integrable real `f`, `∫ (f ∘ ϑ - ∫ f) * (f ∘ τ t - ∫ f) = covR (f ∘ ϑ) (f ∘ τ t)`
    have hcov_center : ∀ (f : Ω → ℝ), MemLp f 2 P →
        (∫ ω, (f (ϑ ω) - ∫ ω', f ω' ∂P) * (f (τ t ω) - ∫ ω', f ω' ∂P) ∂P) =
          covR (fun ω => f (ϑ ω)) (fun ω => f (τ t ω)) := by
      intro f hf
      let μf : ℝ := ∫ ω', f ω' ∂P
      have hf_ϑ : MemLp (fun ω => f (ϑ ω)) 2 P := hf.comp_measurePreserving hϑ_mp
      have hf_τ : MemLp (fun ω => f (τ t ω)) 2 P := hf.comp_measurePreserving (hτ_mp t)
      have hint_prod : Integrable (fun ω => f (ϑ ω) * f (τ t ω)) P := hf_ϑ.integrable_mul hf_τ
      have hint_ϑ : Integrable (fun ω => f (ϑ ω)) P := hf_ϑ.integrable one_le_two
      have hint_τ : Integrable (fun ω => f (τ t ω)) P := hf_τ.integrable one_le_two
      have hμ_ϑ : (∫ ω, f (ϑ ω) ∂P) = μf := by
        have hfm : AEStronglyMeasurable f (P.map ϑ) := by rw [hϑ_mp.map_eq]; exact hf.aestronglyMeasurable
        rw [← integral_map hϑ_mp.measurable.aemeasurable hfm, hϑ_mp.map_eq]
      have hμ_τ : (∫ ω, f (τ t ω) ∂P) = μf := by
        have hfm : AEStronglyMeasurable f (P.map (τ t)) := by
          rw [(hτ_mp t).map_eq]; exact hf.aestronglyMeasurable
        rw [← integral_map (hτ_mp t).measurable.aemeasurable hfm, (hτ_mp t).map_eq]
      have hexp : (fun ω => (f (ϑ ω) - μf) * (f (τ t ω) - μf)) =
          fun ω => (f (ϑ ω) * f (τ t ω) - μf * f (τ t ω)) - (μf * f (ϑ ω) - μf * μf) :=
        funext fun ω => by ring
      have h1_int : Integrable (fun ω => f (ϑ ω) * f (τ t ω) - μf * f (τ t ω)) P :=
        hint_prod.sub (hint_τ.const_mul μf)
      have h2_int : Integrable (fun ω => μf * f (ϑ ω) - μf * μf) P :=
        (hint_ϑ.const_mul μf).sub (integrable_const _)
      rw [hexp, integral_sub h1_int h2_int,
          integral_sub hint_prod (hint_τ.const_mul μf),
          integral_sub (hint_ϑ.const_mul μf) (integrable_const _),
          integral_const_mul, integral_const_mul, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      dsimp only [covR]
      rw [hμ_ϑ, hμ_τ]
      ring
    have hFre_L2 : MemLp (fun ω => (F ω).re) 2 P :=
      hF_L2.norm.mono' (Complex.continuous_re.comp_aestronglyMeasurable hF_L2.aestronglyMeasurable)
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm (F ω))
    have hFim_L2 : MemLp (fun ω => (F ω).im) 2 P :=
      hF_L2.norm.mono' (Complex.continuous_im.comp_aestronglyMeasurable hF_L2.aestronglyMeasurable)
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm (F ω))
    have hF0_L2 : MemLp F0 2 P := hF_L2.sub (memLp_const _)
    have hF0_int : Integrable (fun ω => star (F0 (ϑ ω)) * F0 (τ t ω)) P :=
      (hF0_L2.comp_measurePreserving hϑ_mp).star.integrable_mul (hF0_L2.comp_measurePreserving (hτ_mp t))
    have hF_re_int : (∫ ω', F ω' ∂P).re = ∫ ω', (F ω').re ∂P :=
      (Complex.reCLM.integral_comp_comm (hF_L2.integrable one_le_two)).symm
    have hF_im_int : (∫ ω', F ω' ∂P).im = ∫ ω', (F ω').im ∂P :=
      (Complex.imCLM.integral_comp_comm (hF_L2.integrable one_le_two)).symm
    have hLHS : (∫ ω, star (F0 (ϑ ω)) * F0 (τ t ω) ∂P).re =
        covR (fun ω => (F (ϑ ω)).re) (fun ω => (F (τ t ω)).re) +
        covR (fun ω => (F (ϑ ω)).im) (fun ω => (F (τ t ω)).im) := by
      have hre := (Complex.reCLM.integral_comp_comm hF0_int).symm
      change Complex.reCLM (∫ ω, star (F0 (ϑ ω)) * F0 (τ t ω) ∂P) = _
      rw [hre]
      have hpt : (fun ω => Complex.reCLM (star (F0 (ϑ ω)) * F0 (τ t ω))) =
          fun ω => ((F (ϑ ω)).re - ∫ ω', (F ω').re ∂P) * ((F (τ t ω)).re - ∫ ω', (F ω').re ∂P) +
                   ((F (ϑ ω)).im - ∫ ω', (F ω').im ∂P) * ((F (τ t ω)).im - ∫ ω', (F ω').im ∂P) := by
        funext ω
        change (star (F0 (ϑ ω)) * F0 (τ t ω)).re = _
        dsimp only [F0]
        rw [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
            Complex.sub_re, Complex.sub_re, Complex.sub_im, Complex.sub_im, hF_re_int, hF_im_int]
        ring
      rw [hpt]
      have hint_re : Integrable (fun ω =>
            ((F (ϑ ω)).re - ∫ ω', (F ω').re ∂P) * ((F (τ t ω)).re - ∫ ω', (F ω').re ∂P)) P :=
        ((hFre_L2.comp_measurePreserving hϑ_mp).sub (memLp_const _)).integrable_mul
          ((hFre_L2.comp_measurePreserving (hτ_mp t)).sub (memLp_const _))
      have hint_im : Integrable (fun ω =>
            ((F (ϑ ω)).im - ∫ ω', (F ω').im ∂P) * ((F (τ t ω)).im - ∫ ω', (F ω').im ∂P)) P :=
        ((hFim_L2.comp_measurePreserving hϑ_mp).sub (memLp_const _)).integrable_mul
          ((hFim_L2.comp_measurePreserving (hτ_mp t)).sub (memLp_const _))
      rw [integral_add hint_re hint_im, hcov_center (fun ω => (F ω).re) hFre_L2,
          hcov_center (fun ω => (F ω).im) hFim_L2]
    have hRHS : (∫ ω, star (W0 (ϑ ω)) * W0 (τ t ω) ∂P).re =
        covR (fun ω => W (ϑ ω)) (fun ω => W (τ t ω)) := by
      have hpt : (fun ω => star (W0 (ϑ ω)) * W0 (τ t ω)) =
          fun ω => (((W (ϑ ω) - ∫ ω', W ω' ∂P) * (W (τ t ω) - ∫ ω', W ω' ∂P) : ℝ) : ℂ) := by
        funext ω
        dsimp only [W0]
        rw [RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      rw [hpt, integral_complex_ofReal, Complex.ofReal_re, hcov_center W hW_L2]
    rw [hLHS, hRHS]
    have hct := hcov t ht
    linarith [(abs_le.mp hct.1).2, (abs_le.mp hct.2).2]
  · intro R hR A_R C_cov c_lat D hAR hCcov hclat hRD covSpin hcov S_a S_b a b ha hb hsep
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : ∀ i ∈ S_a, ∀ j ∈ S_b,
        a i * b j * covSpin i j ≤
          a i * b j * (C_cov * A_R * Real.exp (-c_lat * D / (R : ℝ))) := by
      intro i hi j hj
      have hD_le : D ≤ ((j.2.2 - i.2.2 : ℤ) : ℝ) := hsep i hi j hj
      have hD_nn : 0 ≤ D := le_trans hR_pos.le hRD
      have hji_nn : 0 ≤ ((j.2.2 - i.2.2 : ℤ) : ℝ) := le_trans hD_nn hD_le
      have habs_eq : |((j.2.2 - i.2.2 : ℤ) : ℝ)| = ((j.2.2 - i.2.2 : ℤ) : ℝ) := abs_of_nonneg hji_nn
      have hR_le : (R : ℝ) ≤ |((j.2.2 - i.2.2 : ℤ) : ℝ)| := by rw [habs_eq]; exact hRD.trans hD_le
      have hc := hcov i j hR_le
      have hexp_le : Real.exp (-c_lat * |((j.2.2 - i.2.2 : ℤ) : ℝ)| / (R : ℝ)) ≤
          Real.exp (-c_lat * D / (R : ℝ)) := by
        refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hR_pos.le)
        rw [habs_eq]
        nlinarith [hclat, hD_le]
      have hcov_le : covSpin i j ≤ C_cov * A_R * Real.exp (-c_lat * D / (R : ℝ)) :=
        hc.trans (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hCcov hAR))
      exact mul_le_mul_of_nonneg_left hcov_le (mul_nonneg (ha i hi) (hb j hj))
    calc ∑ i ∈ S_a, ∑ j ∈ S_b, a i * b j * covSpin i j
        ≤ ∑ i ∈ S_a, ∑ j ∈ S_b, a i * b j * (C_cov * A_R * Real.exp (-c_lat * D / (R : ℝ))) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hstep i hi j hj
      _ = C_cov * A_R * Real.exp (-c_lat * D / (R : ℝ)) * (∑ i ∈ S_a, a i) * (∑ j ∈ S_b, b j) := by
          rw [mul_assoc (C_cov * A_R * Real.exp (-c_lat * D / (R : ℝ))),
              Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

end IsingStableParticles.Proofs
