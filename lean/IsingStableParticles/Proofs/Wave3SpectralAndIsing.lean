-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs
public import IsingStableParticles.Proofs.FiniteIsing
public import IsingStableParticles.Proofs.SpectralApplication
public import IsingStableParticles.Proofs.Wave2FiniteIsingBridge
public import IsingStableParticles.Proofs.Wave2Spectral
public import IsingStableParticles.Proofs.Wave2Bridges

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators Matrix ComplexOrder

/-! ### Helper Calculus & Finite-Ising Expectation Derivatives -/

private lemma tiltedFiniteIsing_weight_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (δh : V → ℝ) (t : ℝ) (σ : SpinConfig V) :
    (tiltedFiniteIsing M δh t).weight σ =
      M.weight σ * Real.exp (t * ∑ v : V, δh v * spinVal (σ v)) := by
  unfold FiniteIsingModel.weight FiniteIsingModel.hamiltonian tiltedFiniteIsing
  rw [← Real.exp_add]
  congr 1
  have hsum : (∑ i : V, (M.h i + t * δh i) * spinVal (σ i)) =
      (∑ i : V, M.h i * spinVal (σ i)) + t * ∑ i : V, δh i * spinVal (σ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]; ring

private lemma tiltedFiniteIsing_zero {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (δh : V → ℝ) :
    tiltedFiniteIsing M δh 0 = M := by
  cases M; simp [tiltedFiniteIsing]

private lemma spinVal_monotone {V : Type*} (i : V) :
    Monotone (fun σ : SpinConfig V => spinVal (σ i)) := by
  intro σ τ hle
  have := hle i
  cases h1 : σ i <;> cases h2 : τ i <;> simp_all [spinVal]
  exact absurd this (by decide : ¬ ((true : Bool) ≤ false))

private lemma hasDerivAt_tilted_expect {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (δh : V → ℝ) (g : SpinConfig V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (tiltedFiniteIsing M δh s).expect g)
      ((tiltedFiniteIsing M δh t).cov g (fun σ => ∑ v : V, δh v * spinVal (σ v))) t := by
  let Y : SpinConfig V → ℝ := fun σ => ∑ v : V, δh v * spinVal (σ v)
  let Z : ℝ → ℝ := fun s => ∑ σ : SpinConfig V, M.weight σ * Real.exp (s * Y σ)
  let N : ℝ → ℝ := fun s => ∑ σ : SpinConfig V, M.weight σ * Real.exp (s * Y σ) * g σ
  have hZ_eq : ∀ s : ℝ, Z s = (tiltedFiniteIsing M δh s).partFn := fun s => by
    dsimp [Z, FiniteIsingModel.partFn]
    refine Finset.sum_congr rfl fun σ _ => (tiltedFiniteIsing_weight_eq M δh s σ).symm
  have hZ_pos : 0 < Z t := by rw [hZ_eq t]; exact finiteIsing_partFn_pos _
  have hF_eq : (fun s : ℝ => (tiltedFiniteIsing M δh s).expect g) = fun s => N s / Z s := by
    funext s
    rw [hZ_eq s]
    dsimp [N, FiniteIsingModel.expect, FiniteIsingModel.prob]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← tiltedFiniteIsing_weight_eq M δh s σ]; ring
  have hdZ : HasDerivAt Z (∑ σ : SpinConfig V, M.weight σ * Real.exp (t * Y σ) * Y σ) t := by
    have hterm : ∀ σ ∈ (Finset.univ : Finset (SpinConfig V)),
        HasDerivAt (fun s : ℝ => M.weight σ * Real.exp (s * Y σ))
          (M.weight σ * Real.exp (t * Y σ) * Y σ) t := fun σ _ => by
      have h1 : HasDerivAt (fun s : ℝ => s * Y σ) (1 * Y σ) t := (hasDerivAt_id t).mul_const (Y σ)
      convert (h1.exp.const_mul (M.weight σ)) using 1; ring
    simpa [Z] using HasDerivAt.fun_sum hterm
  have hdN : HasDerivAt N (∑ σ : SpinConfig V, M.weight σ * Real.exp (t * Y σ) * g σ * Y σ) t := by
    have hterm : ∀ σ ∈ (Finset.univ : Finset (SpinConfig V)),
        HasDerivAt (fun s : ℝ => M.weight σ * Real.exp (s * Y σ) * g σ)
          (M.weight σ * Real.exp (t * Y σ) * g σ * Y σ) t := fun σ _ => by
      have h1 : HasDerivAt (fun s : ℝ => s * Y σ) (1 * Y σ) t := (hasDerivAt_id t).mul_const (Y σ)
      convert ((h1.exp.const_mul (M.weight σ)).mul_const (g σ)) using 1; ring
    simpa [N] using HasDerivAt.fun_sum hterm
  rw [hF_eq]
  have hq := hdN.div hdZ hZ_pos.ne'
  convert hq using 1
  let Mt := tiltedFiniteIsing M δh t
  have hZt : Z t = Mt.partFn := hZ_eq t
  have hE_gY : (∑ σ : SpinConfig V, M.weight σ * Real.exp (t * Y σ) * g σ * Y σ) / Z t =
      Mt.expect (fun σ => g σ * Y σ) := by
    rw [hZt]; dsimp [FiniteIsingModel.expect, FiniteIsingModel.prob]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← tiltedFiniteIsing_weight_eq M δh t σ]; ring
  have hE_g : N t / Z t = Mt.expect g := by
    rw [hZt]; dsimp [N, FiniteIsingModel.expect, FiniteIsingModel.prob]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← tiltedFiniteIsing_weight_eq M δh t σ]; ring
  have hE_Y : (∑ σ : SpinConfig V, M.weight σ * Real.exp (t * Y σ) * Y σ) / Z t = Mt.expect Y := by
    rw [hZt]; dsimp [FiniteIsingModel.expect, FiniteIsingModel.prob]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← tiltedFiniteIsing_weight_eq M δh t σ]; ring
  unfold FiniteIsingModel.cov
  rw [← hE_gY, ← hE_g, ← hE_Y]
  have hne : Z t ≠ 0 := hZ_pos.ne'
  field_simp [hne]

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  let φ : ℝ → ℂ := fun s => Complex.exp (Complex.I * (s : ℂ))
  have hderiv : ∀ s : ℝ, HasDerivAt φ (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) (Complex.I * 1) s :=
      (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
    simpa [φ, mul_comm] using h1.cexp
  have hbd : ∀ s : ℝ, ‖Complex.I * Complex.exp (Complex.I * (s : ℂ))‖ ≤ 1 := by
    intro s
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := φ) (f' := fun s => Complex.I * Complex.exp (Complex.I * (s : ℂ)))
    (C := 1) (fun s _ => (hderiv s).hasDerivWithinAt) (fun s _ => hbd s)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [φ, Real.norm_eq_abs] using hmv

/-! ### Theorem 1: Section 2.2 Local-Tilt Cutoff Bound (`P265–275`) -/

/-- Section 2.2 (`P265–282`) finite-volume local-tilt cutoff comparison on `FiniteIsingModel V`:
adding a nonnegative field increment `δh ≥ 0` (e.g. `(u/S)(1 - η_M)`) on `V` whose spin-spin
covariances along the interpolation `t ∈ [0, 1]` are dominated by `G`:
1. Stochastically dominates `M` (`E_M[g] ≤ E_{M₁}[g]` for every monotone `g`);
2. Bounds every single-spin mean shift by `0 ≤ E_{M₁}[σ_i] - E_M[σ_i] ≤ ∑_j δh_j G_{ij}`;
3. Bounds every linear smear mean shift `|E_{M₁}[X_f] - E_M[X_f]| ≤ ∑_i |f_i| ∑_j δh_j G_{ij}`;
4. **Unconditionally (without any supplied coupling)** bounds the characteristic-function difference
 `‖E_{M₁}[e^{i X_f}] - E_M[e^{i X_f}]‖ ≤ ∑_i |f_i| ∑_j δh_j G_{ij}` via phase rotation + FKG;
5. Under any increasing coupling `γ` of `M` and `M₁`, bounds the paired expected absolute smear
 difference `E_γ[|X_f(τ) - X_f(σ)|] ≤ ∑_i |f_i| ∑_j δh_j G_{ij}`. -/
theorem finite_ising_local_tilt_cutoff_bound_proof {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (δh : V → ℝ) (hδh : ∀ j : V, 0 ≤ δh j)
    (G : V → V → ℝ)
    (hG_dom : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : V,
      (tiltedFiniteIsing M δh t).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G i j)
    (f : V → ℝ) :
    let M1 := tiltedFiniteIsing M δh 1
    let X_f : SpinConfig V → ℝ := fun σ => ∑ i : V, f i * spinVal (σ i)
    (∀ g : SpinConfig V → ℝ, Monotone g → M.expect g ≤ M1.expect g) ∧
    (∀ i : V,
      0 ≤ M1.expect (fun σ => spinVal (σ i)) - M.expect (fun σ => spinVal (σ i)) ∧
      M1.expect (fun σ => spinVal (σ i)) - M.expect (fun σ => spinVal (σ i)) ≤
        ∑ j : V, δh j * G i j) ∧
    |M1.expect X_f - M.expect X_f| ≤ ∑ i : V, |f i| * (∑ j : V, δh j * G i j) ∧
    ‖(∑ τ : SpinConfig V, (M1.prob τ : ℂ) * Complex.exp (Complex.I * (X_f τ : ℂ))) -
      (∑ σ : SpinConfig V, (M.prob σ : ℂ) * Complex.exp (Complex.I * (X_f σ : ℂ)))‖ ≤
      ∑ i : V, |f i| * (∑ j : V, δh j * G i j) ∧
    (∀ γ : SpinConfig V → SpinConfig V → ℝ,
      (∀ σ τ, 0 ≤ γ σ τ) →
      (∀ σ τ, ¬ (σ ≤ τ) → γ σ τ = 0) →
      (∀ σ, (∑ τ : SpinConfig V, γ σ τ) = M.prob σ) →
      (∀ τ, (∑ σ : SpinConfig V, γ σ τ) = M1.prob τ) →
      (∑ σ : SpinConfig V, ∑ τ : SpinConfig V, γ σ τ * |X_f τ - X_f σ|) ≤
        ∑ i : V, |f i| * (∑ j : V, δh j * G i j)) := by
  intro M1 X_f
  let Y : SpinConfig V → ℝ := fun σ => ∑ j : V, δh j * spinVal (σ j)
  have hY_mono : Monotone Y := by
    intro σ τ hle
    refine Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (spinVal_monotone j hle) (hδh j)
  have hmono_dom : ∀ g : SpinConfig V → ℝ, Monotone g → M.expect g ≤ M1.expect g := by
    intro g hg
    let F : ℝ → ℝ := fun s => (tiltedFiniteIsing M δh s).expect g
    have hd : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt F ((tiltedFiniteIsing M δh s).cov g Y) s :=
      fun s _ => hasDerivAt_tilted_expect M δh g s
    have hcont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
      fun s _ => (hasDerivAt_tilted_expect M δh g s).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
      (fun s => (tiltedFiniteIsing M δh s).cov g Y) zero_lt_one hcont hd
    have hcov_nn : 0 ≤ (tiltedFiniteIsing M δh c).cov g Y :=
      (finite_ising_fkg_and_odds_monotone_proof (tiltedFiniteIsing M δh c)).1 g Y hg hY_mono
    have hF0 : F 0 = M.expect g := by simp [F, tiltedFiniteIsing_zero]
    have hF1 : F 1 = M1.expect g := rfl
    rw [sub_zero, div_one, hF1, hF0] at hslope
    linarith
  have hspin_diff : ∀ i : V,
      0 ≤ M1.expect (fun σ => spinVal (σ i)) - M.expect (fun σ => spinVal (σ i)) ∧
      M1.expect (fun σ => spinVal (σ i)) - M.expect (fun σ => spinVal (σ i)) ≤
        ∑ j : V, δh j * G i j := by
    intro i
    refine ⟨sub_nonneg.mpr (hmono_dom _ (spinVal_monotone i)), ?_⟩
    let F : ℝ → ℝ := fun s => (tiltedFiniteIsing M δh s).expect (fun σ => spinVal (σ i))
    have hd : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt F ((tiltedFiniteIsing M δh s).cov (fun σ => spinVal (σ i)) Y) s :=
      fun s _ => hasDerivAt_tilted_expect M δh (fun σ => spinVal (σ i)) s
    have hcont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
      fun s _ => (hasDerivAt_tilted_expect M δh _ s).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
      (fun s => (tiltedFiniteIsing M δh s).cov (fun σ => spinVal (σ i)) Y) zero_lt_one hcont hd
    have hF0 : F 0 = M.expect (fun σ => spinVal (σ i)) := by simp [F, tiltedFiniteIsing_zero]
    have hF1 : F 1 = M1.expect (fun σ => spinVal (σ i)) := rfl
    rw [sub_zero, div_one, hF1, hF0] at hslope
    rw [← hslope]
    let Mc := tiltedFiniteIsing M δh c
    have hcov_lin : Mc.cov (fun σ => spinVal (σ i)) Y =
        ∑ j : V, δh j * Mc.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) := by
      unfold FiniteIsingModel.cov FiniteIsingModel.expect
      dsimp [Y]
      have h1 : (∑ σ : SpinConfig V, Mc.prob σ * (spinVal (σ i) * ∑ j : V, δh j * spinVal (σ j))) =
          ∑ j : V, δh j * ∑ σ : SpinConfig V, Mc.prob σ * (spinVal (σ i) * spinVal (σ j)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => by ring
      have h2 : (∑ σ : SpinConfig V, Mc.prob σ * ∑ j : V, δh j * spinVal (σ j)) =
          ∑ j : V, δh j * ∑ σ : SpinConfig V, Mc.prob σ * spinVal (σ j) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => by ring
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hcov_lin]
    refine Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hG_dom c ⟨hc.1.le, hc.2.le⟩ i j) (hδh j)
  have hmean_diff : |M1.expect X_f - M.expect X_f| ≤ ∑ i : V, |f i| * (∑ j : V, δh j * G i j) := by
    have hlin : ∀ (N : FiniteIsingModel V),
        N.expect X_f = ∑ i : V, f i * N.expect (fun σ => spinVal (σ i)) := fun N => by
      unfold FiniteIsingModel.expect
      dsimp [X_f]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
    rw [hlin M1, hlin M, ← Finset.sum_sub_distrib]
    calc
      |∑ i : V, (f i * M1.expect (fun σ => spinVal (σ i)) -
          f i * M.expect (fun σ => spinVal (σ i)))|
          ≤ ∑ i : V, |f i * (M1.expect (fun σ => spinVal (σ i)) -
              M.expect (fun σ => spinVal (σ i)))| := by
            have h := Finset.abs_sum_le_sum_abs
              (fun i : V => f i * M1.expect (fun σ => spinVal (σ i)) -
                f i * M.expect (fun σ => spinVal (σ i))) Finset.univ
            simpa only [mul_sub] using h
      _ ≤ ∑ i : V, |f i| * (∑ j : V, δh j * G i j) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (hspin_diff i).1]
            exact mul_le_mul_of_nonneg_left (hspin_diff i).2 (abs_nonneg _)
  have hchar_uncond :
      ‖(∑ τ : SpinConfig V, (M1.prob τ : ℂ) * Complex.exp (Complex.I * (X_f τ : ℂ))) -
        (∑ σ : SpinConfig V, (M.prob σ : ℂ) * Complex.exp (Complex.I * (X_f σ : ℂ)))‖ ≤
        ∑ i : V, |f i| * (∑ j : V, δh j * G i j) := by
    set z : ℂ :=
      (∑ τ : SpinConfig V, (M1.prob τ : ℂ) * Complex.exp (Complex.I * (X_f τ : ℂ))) -
      (∑ σ : SpinConfig V, (M.prob σ : ℂ) * Complex.exp (Complex.I * (X_f σ : ℂ)))
    by_cases hz : z = 0
    · rw [hz, norm_zero]
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (abs_nonneg _) (le_trans (hspin_diff i).1 (hspin_diff i).2)
    · have hzn : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
      let u : ℂ := (starRingEnd ℂ z) / (‖z‖ : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hzn.le,
          div_self hzn.ne']
      let L : SpinConfig V → ℝ := fun σ => ∑ i : V, |f i| * spinVal (σ i)
      let φ : SpinConfig V → ℝ := fun σ => (u * Complex.exp (Complex.I * (X_f σ : ℂ))).re
      have hmono_diff : Monotone (fun σ => L σ - φ σ) := by
        intro σ τ hle
        have hX_le : |X_f τ - X_f σ| ≤ L τ - L σ := by
          dsimp [X_f, L]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          calc |∑ i : V, (f i * spinVal (τ i) - f i * spinVal (σ i))|
              ≤ ∑ i : V, |f i * spinVal (τ i) - f i * spinVal (σ i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i : V, (|f i| * spinVal (τ i) - |f i| * spinVal (σ i)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← mul_sub, ← mul_sub, abs_mul,
                  abs_of_nonneg (sub_nonneg.mpr (spinVal_monotone i hle))]
        have hφ_le : φ τ - φ σ ≤ L τ - L σ := by
          have h1 : φ τ - φ σ = (u * (Complex.exp (Complex.I * (X_f τ : ℂ)) -
              Complex.exp (Complex.I * (X_f σ : ℂ)))).re := by
            dsimp [φ]; rw [mul_sub, Complex.sub_re]
          rw [h1]
          calc (u * (Complex.exp (Complex.I * (X_f τ : ℂ)) -
                  Complex.exp (Complex.I * (X_f σ : ℂ)))).re
              ≤ ‖u * (Complex.exp (Complex.I * (X_f τ : ℂ)) -
                  Complex.exp (Complex.I * (X_f σ : ℂ)))‖ := Complex.re_le_norm _
            _ = ‖Complex.exp (Complex.I * (X_f τ : ℂ)) -
                  Complex.exp (Complex.I * (X_f σ : ℂ))‖ := by rw [norm_mul, hu_norm, one_mul]
            _ ≤ |X_f τ - X_f σ| := norm_exp_I_sub_le (X_f τ) (X_f σ)
            _ ≤ L τ - L σ := hX_le
        linarith
      have hdom := hmono_diff |> hmono_dom (fun σ => L σ - φ σ)
      have hexp_sub : ∀ (N : FiniteIsingModel V),
          N.expect (fun σ => L σ - φ σ) = N.expect L - N.expect φ := fun N => by
        unfold FiniteIsingModel.expect
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hexp_sub M, hexp_sub M1] at hdom
      have huz : (u * z).re = ‖z‖ := by
        dsimp [u]
        have hmul : (starRingEnd ℂ z) / (‖z‖ : ℂ) * z = (‖z‖ : ℂ) := by
          rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hzn.ne')]
        rw [hmul, Complex.ofReal_re]
      have hφ_eq : M1.expect φ - M.expect φ = (u * z).re := by
        have hN : ∀ (N : FiniteIsingModel V),
            N.expect φ = (u * ∑ σ : SpinConfig V, (N.prob σ : ℂ) *
              Complex.exp (Complex.I * (X_f σ : ℂ))).re := fun N => by
          unfold FiniteIsingModel.expect
          rw [Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          dsimp [φ]
          have hrew : u * ((N.prob σ : ℂ) * Complex.exp (Complex.I * (X_f σ : ℂ))) =
              (N.prob σ : ℂ) * (u * Complex.exp (Complex.I * (X_f σ : ℂ))) := by ring
          rw [hrew, Complex.re_ofReal_mul]
        rw [hN M1, hN M, ← Complex.sub_re, ← mul_sub]
      have hL_eq : M1.expect L - M.expect L =
          ∑ i : V, |f i| * (M1.expect (fun σ => spinVal (σ i)) - M.expect (fun σ => spinVal (σ i))) := by
        have hlinL : ∀ (N : FiniteIsingModel V),
            N.expect L = ∑ i : V, |f i| * N.expect (fun σ => spinVal (σ i)) := fun N => by
          unfold FiniteIsingModel.expect; dsimp [L]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
        rw [hlinL M1, hlinL M, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hL_bd : M1.expect L - M.expect L ≤ ∑ i : V, |f i| * (∑ j : V, δh j * G i j) := by
        rw [hL_eq]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hspin_diff i).2 (abs_nonneg _)
      linarith
  refine ⟨hmono_dom, hspin_diff, hmean_diff, hchar_uncond, ?_⟩
  intro γ hγ_nn hγ_inc hγ_m1 hγ_m2
  have hL1 : (∑ σ : SpinConfig V, ∑ τ : SpinConfig V, γ σ τ * |X_f τ - X_f σ|) ≤
      ∑ i : V, |f i| * (∑ j : V, δh j * G i j) := by
    have hpt : ∀ σ τ : SpinConfig V,
        γ σ τ * |X_f τ - X_f σ| ≤
          ∑ i : V, |f i| * (γ σ τ * (spinVal (τ i) - spinVal (σ i))) := by
      intro σ τ
      by_cases hle : σ ≤ τ
      · have hdiff : |X_f τ - X_f σ| ≤ ∑ i : V, |f i| * (spinVal (τ i) - spinVal (σ i)) := by
          dsimp [X_f]
          rw [← Finset.sum_sub_distrib]
          calc
            |∑ i : V, (f i * spinVal (τ i) - f i * spinVal (σ i))|
                ≤ ∑ i : V, |f i * spinVal (τ i) - f i * spinVal (σ i)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i : V, |f i| * (spinVal (τ i) - spinVal (σ i)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [← mul_sub, abs_mul,
                    abs_of_nonneg (sub_nonneg.mpr (spinVal_monotone i hle))]
        calc
          γ σ τ * |X_f τ - X_f σ| ≤ γ σ τ * ∑ i : V, |f i| * (spinVal (τ i) - spinVal (σ i)) :=
            mul_le_mul_of_nonneg_left hdiff (hγ_nn σ τ)
          _ = ∑ i : V, |f i| * (γ σ τ * (spinVal (τ i) - spinVal (σ i))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      · simp [hγ_inc σ τ hle]
    calc
      (∑ σ : SpinConfig V, ∑ τ : SpinConfig V, γ σ τ * |X_f τ - X_f σ|)
          ≤ ∑ σ : SpinConfig V, ∑ τ : SpinConfig V,
              ∑ i : V, |f i| * (γ σ τ * (spinVal (τ i) - spinVal (σ i))) :=
            Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => hpt σ τ
      _ = ∑ i : V, |f i| *
            (M1.expect (fun τ => spinVal (τ i)) - M.expect (fun σ => spinVal (σ i))) := by
            rw [Finset.sum_comm]
            have hswap : (∑ τ : SpinConfig V, ∑ σ : SpinConfig V, ∑ i : V,
                  |f i| * (γ σ τ * (spinVal (τ i) - spinVal (σ i)))) =
                ∑ i : V, |f i| * (∑ σ : SpinConfig V, ∑ τ : SpinConfig V,
                  γ σ τ * (spinVal (τ i) - spinVal (σ i))) := by
              rw [Finset.sum_comm]
              trans ∑ σ : SpinConfig V, ∑ i : V, ∑ τ : SpinConfig V,
                |f i| * (γ σ τ * (spinVal (τ i) - spinVal (σ i)))
              · exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum]
            rw [hswap]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            have hsplit : (∑ σ : SpinConfig V, ∑ τ : SpinConfig V,
                  γ σ τ * (spinVal (τ i) - spinVal (σ i))) =
                (∑ σ : SpinConfig V, ∑ τ : SpinConfig V, γ σ τ * spinVal (τ i)) -
                (∑ σ : SpinConfig V, ∑ τ : SpinConfig V, γ σ τ * spinVal (σ i)) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
            rw [hsplit]
            have h1 : (∑ σ : SpinConfig V, ∑ τ : SpinConfig V, γ σ τ * spinVal (τ i)) =
                M1.expect (fun τ => spinVal (τ i)) := by
              rw [Finset.sum_comm]
              unfold FiniteIsingModel.expect
              refine Finset.sum_congr rfl fun τ _ => by rw [← Finset.sum_mul, hγ_m2 τ]
            have h2 : (∑ σ : SpinConfig V, ∑ τ : SpinConfig V, γ σ τ * spinVal (σ i)) =
                M.expect (fun σ => spinVal (σ i)) := by
              unfold FiniteIsingModel.expect
              refine Finset.sum_congr rfl fun σ _ => by rw [← Finset.sum_mul, hγ_m1 σ]
            rw [h1, h2]
      _ ≤ ∑ i : V, |f i| * (∑ j : V, δh j * G i j) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hspin_diff i).2 (abs_nonneg _)
  exact hL1

/-! ### Theorem 2: Remark 5.1 Griffiths I Spin-Product Nonnegativity (`P933–955`) -/

private def spinChar {V : Type*} (S : Finset V) (σ : SpinConfig V) : ℝ :=
  ∏ v ∈ S, spinVal (σ v)

private lemma spinVal_sq (b : Bool) : spinVal b * spinVal b = 1 := by
  cases b <;> norm_num [spinVal]

private lemma spinChar_mul {V : Type*} [DecidableEq V] (S T : Finset V) (σ : SpinConfig V) :
    spinChar S σ * spinChar T σ = spinChar (symmDiff S T) σ := by
  unfold spinChar
  have hS : S = (S \ T) ∪ (S ∩ T) := by ext x; simp; tauto
  have hT : T = (T \ S) ∪ (S ∩ T) := by ext x; simp; tauto
  have hST : symmDiff S T = (S \ T) ∪ (T \ S) := by ext x; simp [Finset.mem_symmDiff]
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have hd2 : Disjoint (T \ S) (S ∩ T) := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1
  have hd3 : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hsq : (∏ v ∈ S ∩ T, spinVal (σ v)) * (∏ v ∈ S ∩ T, spinVal (σ v)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ => spinVal_sq (σ v)
  have hrew : (∏ v ∈ S, spinVal (σ v)) * (∏ v ∈ T, spinVal (σ v)) =
      (∏ v ∈ S \ T ∪ S ∩ T, spinVal (σ v)) * (∏ v ∈ T \ S ∪ S ∩ T, spinVal (σ v)) := by
    rw [← hS, ← hT]
  rw [hrew, Finset.prod_union hd1, Finset.prod_union hd2, hST, Finset.prod_union hd3]
  calc
    (∏ v ∈ S \ T, spinVal (σ v)) * (∏ v ∈ S ∩ T, spinVal (σ v)) *
        ((∏ v ∈ T \ S, spinVal (σ v)) * (∏ v ∈ S ∩ T, spinVal (σ v)))
        = (∏ v ∈ S \ T, spinVal (σ v)) * (∏ v ∈ T \ S, spinVal (σ v)) *
            ((∏ v ∈ S ∩ T, spinVal (σ v)) * (∏ v ∈ S ∩ T, spinVal (σ v))) := by ring
    _ = (∏ v ∈ S \ T, spinVal (σ v)) * (∏ v ∈ T \ S, spinVal (σ v)) := by rw [hsq, mul_one]

private lemma sum_spinChar_nonneg {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    0 ≤ ∑ σ : SpinConfig V, spinChar S σ := by
  by_cases hS : S = ∅
  · subst hS
    simp [spinChar]
  · obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let flip : SpinConfig V ≃ SpinConfig V :=
      { toFun := fun σ => Function.update σ v0 !(σ v0)
        invFun := fun σ => Function.update σ v0 !(σ v0)
        left_inv := fun σ => by
          funext v
          by_cases hv : v = v0
          · subst hv; simp
          · simp [Function.update, hv]
        right_inv := fun σ => by
          funext v
          by_cases hv : v = v0
          · subst hv; simp
          · simp [Function.update, hv] }
    have hneg : ∀ σ : SpinConfig V, spinChar S (flip σ) = - spinChar S σ := by
      intro σ
      unfold spinChar
      rw [← Finset.mul_prod_erase S _ hv0, ← Finset.mul_prod_erase S _ hv0]
      have hrest : (∏ v ∈ S.erase v0, spinVal (flip σ v)) = ∏ v ∈ S.erase v0, spinVal (σ v) := by
        refine Finset.prod_congr rfl fun v hv => ?_
        have hne : v ≠ v0 := (Finset.mem_erase.mp hv).1
        simp [flip, Function.update, hne]
      have h0 : spinVal (flip σ v0) = - spinVal (σ v0) := by
        cases h : σ v0 <;> simp [flip, spinVal, h]
      rw [hrest, h0, neg_mul]
    have hsum_eq : (∑ σ : SpinConfig V, spinChar S σ) =
        ∑ σ : SpinConfig V, spinChar S (flip σ) :=
      (Equiv.sum_comp flip (spinChar S)).symm
    have hsum_neg : (∑ σ : SpinConfig V, spinChar S (flip σ)) =
        -(∑ σ : SpinConfig V, spinChar S σ) := by
      simp_rw [hneg, Finset.sum_neg_distrib]
    linarith

private def IsNonnegSpinCombo {V : Type*} [Fintype V] [DecidableEq V]
    (F : SpinConfig V → ℝ) : Prop :=
  ∃ c : Finset V → ℝ, (∀ S : Finset V, 0 ≤ c S) ∧
    ∀ σ : SpinConfig V, F σ = ∑ S : Finset V, c S * spinChar S σ

private lemma isNonnegSpinCombo_one {V : Type*} [Fintype V] [DecidableEq V] :
    IsNonnegSpinCombo (fun _ : SpinConfig V => (1 : ℝ)) := by
  refine ⟨fun S => if S = ∅ then 1 else 0, fun S => by dsimp only; split_ifs <;> norm_num, fun σ => ?_⟩
  simp [spinChar]

private lemma isNonnegSpinCombo_char {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) :
    IsNonnegSpinCombo (spinChar T) := by
  refine ⟨fun S => if S = T then 1 else 0, fun S => by dsimp only; split_ifs <;> norm_num, fun σ => ?_⟩
  simp

private lemma isNonnegSpinCombo_mul {V : Type*} [Fintype V] [DecidableEq V]
    {F G : SpinConfig V → ℝ} (hF : IsNonnegSpinCombo F) (hG : IsNonnegSpinCombo G) :
    IsNonnegSpinCombo (fun σ => F σ * G σ) := by
  obtain ⟨c, hc_nn, hc_eq⟩ := hF
  obtain ⟨d, hd_nn, hd_eq⟩ := hG
  let e : Finset V → ℝ := fun U =>
    ∑ S : Finset V, c S * d (symmDiff S U)
  refine ⟨e, fun U => Finset.sum_nonneg fun S _ => mul_nonneg (hc_nn S) (hd_nn _), fun σ => ?_⟩
  dsimp only
  rw [hc_eq σ, hd_eq σ, Finset.sum_mul]
  have h1 : (∑ S : Finset V, (c S * spinChar S σ) * ∑ T : Finset V, d T * spinChar T σ) =
      ∑ S : Finset V, ∑ T : Finset V, (c S * d T) * spinChar (symmDiff S T) σ := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← spinChar_mul S T σ]; ring
  rw [h1]
  have h2 : (∑ S : Finset V, ∑ T : Finset V, (c S * d T) * spinChar (symmDiff S T) σ) =
      ∑ S : Finset V, ∑ U : Finset V, (c S * d (symmDiff S U)) * spinChar U σ := by
    refine Finset.sum_congr rfl fun S _ => ?_
    let eqv : Finset V ≃ Finset V :=
      { toFun := fun T => symmDiff S T
        invFun := fun U => symmDiff S U
        left_inv := fun T => by simp [symmDiff_symmDiff_cancel_left]
        right_inv := fun U => by simp [symmDiff_symmDiff_cancel_left] }
    refine Fintype.sum_equiv eqv _ _ fun T => ?_
    simp [eqv, symmDiff_symmDiff_cancel_left]
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  dsimp [e]; rw [Finset.sum_mul]

private lemma isNonnegSpinCombo_prod {V ι : Type*} [Fintype V] [DecidableEq V]
    (I : Finset ι) (F : ι → SpinConfig V → ℝ) (hF : ∀ i ∈ I, IsNonnegSpinCombo (F i)) :
    IsNonnegSpinCombo (fun σ => ∏ i ∈ I, F i σ) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using isNonnegSpinCombo_one (V := V)
  | insert a s ha ih =>
    have hstep : (fun σ => ∏ i ∈ insert a s, F i σ) = fun σ => F a σ * ∏ i ∈ s, F i σ := by
      funext σ; exact Finset.prod_insert ha
    rw [hstep]
    exact isNonnegSpinCombo_mul (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma exp_mul_spinChar_eq_cosh_sinh {V : Type*} (a : ℝ) (S : Finset V) (σ : SpinConfig V) :
    Real.exp (a * spinChar S σ) = Real.cosh a + Real.sinh a * spinChar S σ := by
  have hpm : spinChar S σ = 1 ∨ spinChar S σ = -1 := by
    unfold spinChar
    induction S using Finset.cons_induction with
    | empty => left; simp
    | cons v s hv ih =>
      rw [Finset.prod_cons]
      rcases ih with h | h <;> rw [h] <;> cases hσ : σ v <;> simp [spinVal]
  rcases hpm with h | h
  · rw [h, mul_one, mul_one, Real.cosh_eq, Real.sinh_eq]; ring
  · rw [h, mul_neg_one, mul_neg_one, Real.cosh_eq, Real.sinh_eq]; ring

private lemma isNonnegSpinCombo_exp_char {V : Type*} [Fintype V] [DecidableEq V]
    (a : ℝ) (ha : 0 ≤ a) (S : Finset V) :
    IsNonnegSpinCombo (fun σ => Real.exp (a * spinChar S σ)) := by
  have hsinh_nn : 0 ≤ Real.sinh a := by
    rw [Real.sinh_eq]
    linarith [Real.exp_le_exp.mpr (by linarith : -a ≤ a)]
  let c : Finset V → ℝ := fun T =>
    (if T = ∅ then Real.cosh a else 0) + (if T = S then Real.sinh a else 0)
  refine ⟨c, fun T => add_nonneg
    (by split_ifs; exact (Real.cosh_pos a).le; exact le_rfl)
    (by split_ifs; exact hsinh_nn; exact le_rfl), fun σ => ?_⟩
  dsimp only
  rw [exp_mul_spinChar_eq_cosh_sinh]
  dsimp [c]
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp [spinChar]

/-- Remark 5.1 (`P933–955`) Griffiths' First Inequality (GKS-I) and direct joint-test domination
on any finite ferromagnetic Ising model `M` with nonnegative external field `h ≥ 0`:
1. Every spin product has nonnegative expectation: `0 ≤ E_M[∏_{k : Fin j} σ_{I k}]`.
2. For any joint test `g : (Fin j → V) → ℝ` dominated by `M_g * ∏_k q(x_k)` with `q ≥ 0`,
 `|∑_x g(x) E_M[∏_k σ_{x_k}]| ≤ M_g * E_M[(∑_v q(v) σ_v)^j]`. -/
theorem finite_ising_griffiths_first_inequality_proof {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (hh : ∀ i : V, 0 ≤ M.h i) :
    (∀ (j : ℕ) (I : Fin j → V), 0 ≤ M.expect (fun σ => ∏ k : Fin j, spinVal (σ (I k)))) ∧
    (∀ (j : ℕ) (g : (Fin j → V) → ℝ) (q : V → ℝ) (M_g : ℝ),
      (∀ v : V, 0 ≤ q v) → 0 ≤ M_g →
      (∀ x : Fin j → V, |g x| ≤ M_g * ∏ k : Fin j, q (x k)) →
      |∑ x : Fin j → V, g x * M.expect (fun σ => ∏ k : Fin j, spinVal (σ (x k)))| ≤
        M_g * M.expect (fun σ => (∑ v : V, q v * spinVal (σ v)) ^ j)) := by
  have hweight_combo : IsNonnegSpinCombo M.weight := by
    have hfactor : ∀ σ : SpinConfig V,
        M.weight σ =
          (∏ i : V, ∏ j : V,
            Real.exp (((1 / 2 : ℝ) * M.J i j) * (spinVal (σ i) * spinVal (σ j)))) *
          (∏ i : V, Real.exp (M.h i * spinChar {i} σ)) := by
      intro σ
      unfold FiniteIsingModel.weight FiniteIsingModel.hamiltonian
      rw [Real.exp_add]
      congr 1
      · rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => by congr 1; ring
      · rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => by simp [spinChar]
    have hbond : IsNonnegSpinCombo (fun σ =>
        ∏ i : V, ∏ j : V,
          Real.exp (((1 / 2 : ℝ) * M.J i j) * (spinVal (σ i) * spinVal (σ j)))) := by
      refine isNonnegSpinCombo_prod Finset.univ _ fun i _ =>
        isNonnegSpinCombo_prod Finset.univ _ fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        have heq : (fun σ : SpinConfig V =>
            Real.exp (((1 / 2 : ℝ) * M.J i i) * (spinVal (σ i) * spinVal (σ i)))) =
            fun _ => (1 : ℝ) := by
          funext σ; simp [M.J_diag i]
        rw [heq]; exact isNonnegSpinCombo_one
      · have hchar : ∀ σ : SpinConfig V, spinVal (σ i) * spinVal (σ j) = spinChar {i, j} σ :=
          fun σ => by simp [spinChar, Finset.prod_pair hij]
        simp_rw [hchar]
        exact isNonnegSpinCombo_exp_char ((1 / 2 : ℝ) * M.J i j)
          (mul_nonneg (by norm_num) (M.J_nonneg i j)) {i, j}
    have hfield : IsNonnegSpinCombo (fun σ => ∏ i : V, Real.exp (M.h i * spinChar {i} σ)) :=
      isNonnegSpinCombo_prod Finset.univ _ fun i _ =>
        isNonnegSpinCombo_exp_char (M.h i) (hh i) {i}
    have hmul := isNonnegSpinCombo_mul hbond hfield
    obtain ⟨c, hc_nn, hc_eq⟩ := hmul
    exact ⟨c, hc_nn, fun σ => by rw [hfactor σ]; exact hc_eq σ⟩
  have hGKS : ∀ (j : ℕ) (I : Fin j → V),
      0 ≤ M.expect (fun σ => ∏ k : Fin j, spinVal (σ (I k))) := by
    intro j I
    have hprod_combo : IsNonnegSpinCombo (fun σ => ∏ k : Fin j, spinVal (σ (I k))) := by
      refine isNonnegSpinCombo_prod Finset.univ (fun k σ => spinVal (σ (I k))) fun k _ => ?_
      have heq : (fun σ : SpinConfig V => spinVal (σ (I k))) = spinChar {I k} := by
        funext σ; simp [spinChar]
      rw [heq]; exact isNonnegSpinCombo_char {I k}
    obtain ⟨c, hc_nn, hc_eq⟩ := isNonnegSpinCombo_mul hweight_combo hprod_combo
    unfold FiniteIsingModel.expect FiniteIsingModel.prob
    have hsum_nn : 0 ≤ ∑ σ : SpinConfig V, M.weight σ * (∏ k : Fin j, spinVal (σ (I k))) := by
      simp_rw [hc_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun S _ => ?_
      rw [← Finset.mul_sum]
      exact mul_nonneg (hc_nn S) (sum_spinChar_nonneg S)
    have hrew : (∑ σ : SpinConfig V, M.weight σ / M.partFn * ∏ k : Fin j, spinVal (σ (I k))) =
        (∑ σ : SpinConfig V, M.weight σ * ∏ k : Fin j, spinVal (σ (I k))) / M.partFn := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hrew]
    exact div_nonneg hsum_nn (finiteIsing_partFn_pos M).le
  refine ⟨hGKS, ?_⟩
  intro j g q M_g hq hMg hg
  have hexpand : M.expect (fun σ => (∑ v : V, q v * spinVal (σ v)) ^ j) =
      ∑ x : Fin j → V, (∏ k : Fin j, q (x k)) * M.expect (fun σ => ∏ k : Fin j, spinVal (σ (x k))) := by
    have hpow : ∀ σ : SpinConfig V,
        (∑ v : V, q v * spinVal (σ v)) ^ j =
          ∑ x : Fin j → V, (∏ k : Fin j, q (x k)) * (∏ k : Fin j, spinVal (σ (x k))) := by
      intro σ
      calc
        (∑ v : V, q v * spinVal (σ v)) ^ j
            = ∏ _k : Fin j, ∑ v : V, q v * spinVal (σ v) := by simp
        _ = ∑ x : Fin j → V, ∏ k : Fin j, (q (x k) * spinVal (σ (x k))) := by
              simpa using (Fintype.prod_sum (fun (_ : Fin j) (v : V) => q v * spinVal (σ v)))
        _ = ∑ x : Fin j → V, (∏ k : Fin j, q (x k)) * (∏ k : Fin j, spinVal (σ (x k))) :=
              Finset.sum_congr rfl fun x _ => Finset.prod_mul_distrib
    unfold FiniteIsingModel.expect
    simp_rw [hpow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hexpand, Finset.mul_sum]
  calc
    |∑ x : Fin j → V, g x * M.expect (fun σ => ∏ k : Fin j, spinVal (σ (x k)))|
        ≤ ∑ x : Fin j → V, |g x * M.expect (fun σ => ∏ k : Fin j, spinVal (σ (x k)))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin j → V,
          M_g * ((∏ k : Fin j, q (x k)) * M.expect (fun σ => ∏ k : Fin j, spinVal (σ (x k)))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (hGKS j x), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hg x) (hGKS j x)

/-! ### Theorem 3: Section 3.1 Interior-Field Restoration (`P421–435`) -/

private lemma abs_sub_weighted_avg_le {α : Type*} (S : Finset α) (p f : α → ℝ) (D : ℝ)
    (hp_nn : ∀ a ∈ S, 0 ≤ p a) (hp_sum : (∑ a ∈ S, p a) = 1)
    (hf_osc : ∀ a ∈ S, ∀ b ∈ S, |f a - f b| ≤ D) :
    ∀ a ∈ S, |f a - ∑ b ∈ S, p b * f b| ≤ D := by
  intro a ha
  have hrew : f a - ∑ b ∈ S, p b * f b = ∑ b ∈ S, p b * (f a - f b) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
  rw [hrew]
  calc
    |∑ b ∈ S, p b * (f a - f b)| ≤ ∑ b ∈ S, |p b * (f a - f b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ S, p b * D := by
          refine Finset.sum_le_sum fun b hb => ?_
          rw [abs_mul, abs_of_nonneg (hp_nn b hb)]
          exact mul_le_mul_of_nonneg_left (hf_osc a ha b hb) (hp_nn b hb)
    _ = D := by rw [← Finset.sum_mul, hp_sum, one_mul]

private lemma weighted_cs_bound {α : Type*} (S : Finset α) (p u v : α → ℝ)
    (hp_nn : ∀ a ∈ S, 0 ≤ p a) :
    (∑ a ∈ S, p a * |u a| * |v a|) ≤
      Real.sqrt (∑ a ∈ S, p a * (u a) ^ 2) * Real.sqrt (∑ a ∈ S, p a * (v a) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun a => Real.sqrt (p a) * |u a|) (fun a => Real.sqrt (p a) * |v a|)
  have hlhs : (∑ a ∈ S, (Real.sqrt (p a) * |u a|) * (Real.sqrt (p a) * |v a|)) =
      ∑ a ∈ S, p a * |u a| * |v a| := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hsq : Real.sqrt (p a) * Real.sqrt (p a) = p a := Real.mul_self_sqrt (hp_nn a ha)
    calc (Real.sqrt (p a) * |u a|) * (Real.sqrt (p a) * |v a|)
        = (Real.sqrt (p a) * Real.sqrt (p a)) * |u a| * |v a| := by ring
      _ = p a * |u a| * |v a| := by rw [hsq]
  have hr1 : (∑ a ∈ S, (Real.sqrt (p a) * |u a|) ^ 2) = ∑ a ∈ S, p a * (u a) ^ 2 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [mul_pow, Real.sq_sqrt (hp_nn a ha), sq_abs]
  have hr2 : (∑ a ∈ S, (Real.sqrt (p a) * |v a|) ^ 2) = ∑ a ∈ S, p a * (v a) ^ 2 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [mul_pow, Real.sq_sqrt (hp_nn a ha), sq_abs]
  rw [hlhs, hr1, hr2] at hcs
  have hnn1 : 0 ≤ ∑ a ∈ S, p a * (u a) ^ 2 :=
    Finset.sum_nonneg fun a ha => mul_nonneg (hp_nn a ha) (sq_nonneg _)
  have hnn2 : 0 ≤ ∑ a ∈ S, p a * (v a) ^ 2 :=
    Finset.sum_nonneg fun a ha => mul_nonneg (hp_nn a ha) (sq_nonneg _)
  have hnnL : 0 ≤ ∑ a ∈ S, p a * |u a| * |v a| :=
    Finset.sum_nonneg fun a ha => mul_nonneg (mul_nonneg (hp_nn a ha) (abs_nonneg _)) (abs_nonneg _)
  have hsqR : (Real.sqrt (∑ a ∈ S, p a * (u a) ^ 2) * Real.sqrt (∑ a ∈ S, p a * (v a) ^ 2)) ^ 2 =
      (∑ a ∈ S, p a * (u a) ^ 2) * (∑ a ∈ S, p a * (v a) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
  have hprod_nn : 0 ≤ Real.sqrt (∑ a ∈ S, p a * (u a) ^ 2) * Real.sqrt (∑ a ∈ S, p a * (v a) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [hcs, hsqR, hnnL, hprod_nn]

private lemma hasDerivAt_tilted_condExpect {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (δh : V → ℝ) (B : Finset V) (τ : SpinConfig B)
    (g : SpinConfig V → ℝ) (t : ℝ) :
    let Y : SpinConfig V → ℝ := fun σ => ∑ v : V, δh v * spinVal (σ v)
    let Mt := tiltedFiniteIsing M δh t
    HasDerivAt (fun s : ℝ => (tiltedFiniteIsing M δh s).condExpect B τ g)
      (Mt.condExpect B τ (fun σ => (g σ - Mt.condExpect B τ g) * (Y σ - Mt.condExpect B τ Y))) t := by
  intro Y Mt
  let S := pinConfigs B τ
  let Z : ℝ → ℝ := fun s => ∑ σ ∈ S, M.weight σ * Real.exp (s * Y σ)
  let N : ℝ → ℝ := fun s => ∑ σ ∈ S, M.weight σ * Real.exp (s * Y σ) * g σ
  have hZ_eq : ∀ s : ℝ, Z s = ∑ σ ∈ S, (tiltedFiniteIsing M δh s).weight σ := fun s =>
    Finset.sum_congr rfl fun σ _ => (tiltedFiniteIsing_weight_eq M δh s σ).symm
  have hZ_pos : 0 < Z t := by
    rw [hZ_eq t]
    let σ0 : SpinConfig V := fun v => if hv : v ∈ B then τ ⟨v, hv⟩ else false
    have hmem : σ0 ∈ S := by
      dsimp [S, pinConfigs]
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [σ0, v.2]⟩
    exact Finset.sum_pos (fun σ _ => finiteIsing_weight_pos _ σ) ⟨σ0, hmem⟩
  have hF_eq : (fun s : ℝ => (tiltedFiniteIsing M δh s).condExpect B τ g) = fun s => N s / Z s := by
    funext s
    rw [hZ_eq s]; unfold FiniteIsingModel.condExpect
    congr 1
    refine Finset.sum_congr rfl fun σ _ => by rw [← tiltedFiniteIsing_weight_eq M δh s σ]
  have hdZ : HasDerivAt Z (∑ σ ∈ S, M.weight σ * Real.exp (t * Y σ) * Y σ) t := by
    have hterm : ∀ σ ∈ S,
        HasDerivAt (fun s : ℝ => M.weight σ * Real.exp (s * Y σ))
          (M.weight σ * Real.exp (t * Y σ) * Y σ) t := fun σ _ => by
      have h1 : HasDerivAt (fun s : ℝ => s * Y σ) (1 * Y σ) t := (hasDerivAt_id t).mul_const (Y σ)
      convert (h1.exp.const_mul (M.weight σ)) using 1; ring
    simpa [Z] using HasDerivAt.fun_sum hterm
  have hdN : HasDerivAt N (∑ σ ∈ S, M.weight σ * Real.exp (t * Y σ) * g σ * Y σ) t := by
    have hterm : ∀ σ ∈ S,
        HasDerivAt (fun s : ℝ => M.weight σ * Real.exp (s * Y σ) * g σ)
          (M.weight σ * Real.exp (t * Y σ) * g σ * Y σ) t := fun σ _ => by
      have h1 : HasDerivAt (fun s : ℝ => s * Y σ) (1 * Y σ) t := (hasDerivAt_id t).mul_const (Y σ)
      convert ((h1.exp.const_mul (M.weight σ)).mul_const (g σ)) using 1; ring
    simpa [N] using HasDerivAt.fun_sum hterm
  rw [hF_eq]
  have hq := hdN.div hdZ hZ_pos.ne'
  convert hq using 1
  have hsum_w : (∑ σ ∈ S, Mt.weight σ) = Z t := (hZ_eq t).symm
  have hEg : Mt.condExpect B τ g = N t / Z t := by
    unfold FiniteIsingModel.condExpect; rw [hsum_w]
    congr 1; refine Finset.sum_congr rfl fun σ _ => by rw [tiltedFiniteIsing_weight_eq M δh t σ]
  have hEY : Mt.condExpect B τ Y = (∑ σ ∈ S, M.weight σ * Real.exp (t * Y σ) * Y σ) / Z t := by
    unfold FiniteIsingModel.condExpect; rw [hsum_w]
    congr 1; refine Finset.sum_congr rfl fun σ _ => by rw [tiltedFiniteIsing_weight_eq M δh t σ]
  have hEgY : Mt.condExpect B τ (fun σ => g σ * Y σ) =
      (∑ σ ∈ S, M.weight σ * Real.exp (t * Y σ) * g σ * Y σ) / Z t := by
    unfold FiniteIsingModel.condExpect; rw [hsum_w]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => by rw [tiltedFiniteIsing_weight_eq M δh t σ]; ring
  have hcov_id : Mt.condExpect B τ (fun σ => (g σ - Mt.condExpect B τ g) * (Y σ - Mt.condExpect B τ Y)) =
      Mt.condExpect B τ (fun σ => g σ * Y σ) - Mt.condExpect B τ g * Mt.condExpect B τ Y := by
    set μg := Mt.condExpect B τ g
    set μY := Mt.condExpect B τ Y
    unfold FiniteIsingModel.condExpect
    rw [hsum_w]
    have hexp : (∑ σ ∈ S, Mt.weight σ * ((g σ - μg) * (Y σ - μY))) =
        (∑ σ ∈ S, Mt.weight σ * (g σ * Y σ)) - μY * (∑ σ ∈ S, Mt.weight σ * g σ) -
        μg * (∑ σ ∈ S, Mt.weight σ * Y σ) + μg * μY * Z t := by
      have hpt : ∀ σ ∈ S, Mt.weight σ * ((g σ - μg) * (Y σ - μY)) =
          Mt.weight σ * (g σ * Y σ) - μY * (Mt.weight σ * g σ) -
          μg * (Mt.weight σ * Y σ) + (μg * μY) * Mt.weight σ := fun σ _ => by ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum_w]
    have hNg : (∑ σ ∈ S, Mt.weight σ * g σ) = μg * Z t := by
      have h1 : μg = (∑ σ ∈ S, Mt.weight σ * g σ) / Z t := by
        dsimp [μg, FiniteIsingModel.condExpect]; rw [hsum_w]
      rw [h1, div_mul_cancel₀ _ hZ_pos.ne']
    have hNY : (∑ σ ∈ S, Mt.weight σ * Y σ) = μY * Z t := by
      have h1 : μY = (∑ σ ∈ S, Mt.weight σ * Y σ) / Z t := by
        dsimp [μY, FiniteIsingModel.condExpect]; rw [hsum_w]
      rw [h1, div_mul_cancel₀ _ hZ_pos.ne']
    rw [hexp, hNg, hNY]
    have hne : Z t ≠ 0 := hZ_pos.ne'
    field_simp [hne]; ring
  rw [hcov_id, hEgY, hEg, hEY]
  have hne : Z t ≠ 0 := hZ_pos.ne'
  field_simp [hne]

private lemma hasDerivAt_tilted_cov {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (δh : V → ℝ) (f Z_B : SpinConfig V → ℝ) (t : ℝ) :
    let Y : SpinConfig V → ℝ := fun σ => ∑ v : V, δh v * spinVal (σ v)
    let Mt := tiltedFiniteIsing M δh t
    HasDerivAt (fun s : ℝ => (tiltedFiniteIsing M δh s).cov f Z_B)
      (Mt.expect (fun σ => (f σ - Mt.expect f) * (Z_B σ - Mt.expect Z_B) * (Y σ - Mt.expect Y))) t := by
  intro Y Mt
  have hd_fZ := hasDerivAt_tilted_expect M δh (fun σ => f σ * Z_B σ) t
  have hd_f := hasDerivAt_tilted_expect M δh f t
  have hd_Z := hasDerivAt_tilted_expect M δh Z_B t
  have hsub := hd_fZ.sub (hd_f.mul hd_Z)
  have hfun_eq : (fun s : ℝ => (tiltedFiniteIsing M δh s).cov f Z_B) =
      (fun s => (tiltedFiniteIsing M δh s).expect (fun σ => f σ * Z_B σ)) -
        (fun s => (tiltedFiniteIsing M δh s).expect f) * (fun s => (tiltedFiniteIsing M δh s).expect Z_B) := by
    funext s; rfl
  rw [hfun_eq]
  convert hsub using 1
  set μf := Mt.expect f
  set μZ := Mt.expect Z_B
  set μY := Mt.expect Y
  have hsumP := finiteIsing_sum_prob Mt
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  have h3 : (∑ σ : SpinConfig V, Mt.prob σ * ((f σ - μf) * (Z_B σ - μZ) * (Y σ - μY))) =
      (∑ σ : SpinConfig V, Mt.prob σ * (f σ * Z_B σ * Y σ)) -
      μY * (∑ σ : SpinConfig V, Mt.prob σ * (f σ * Z_B σ)) -
      μZ * (∑ σ : SpinConfig V, Mt.prob σ * (f σ * Y σ)) -
      μf * (∑ σ : SpinConfig V, Mt.prob σ * (Z_B σ * Y σ)) +
      μf * μZ * (∑ σ : SpinConfig V, Mt.prob σ * Y σ) +
      μf * μY * (∑ σ : SpinConfig V, Mt.prob σ * Z_B σ) +
      μZ * μY * (∑ σ : SpinConfig V, Mt.prob σ * f σ) -
      μf * μZ * μY := by
    have hpt : ∀ σ : SpinConfig V,
        Mt.prob σ * ((f σ - μf) * (Z_B σ - μZ) * (Y σ - μY)) =
        Mt.prob σ * (f σ * Z_B σ * Y σ) -
        μY * (Mt.prob σ * (f σ * Z_B σ)) -
        μZ * (Mt.prob σ * (f σ * Y σ)) -
        μf * (Mt.prob σ * (Z_B σ * Y σ)) +
        (μf * μZ) * (Mt.prob σ * Y σ) +
        (μf * μY) * (Mt.prob σ * Z_B σ) +
        (μZ * μY) * (Mt.prob σ * f σ) -
        (μf * μZ * μY) * Mt.prob σ := fun σ => by ring
    simp_rw [hpt]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsumP, mul_one]
  rw [h3]
  have hEf : (∑ σ : SpinConfig V, Mt.prob σ * f σ) = μf := rfl
  have hEZ : (∑ σ : SpinConfig V, Mt.prob σ * Z_B σ) = μZ := rfl
  have hEY : (∑ σ : SpinConfig V, Mt.prob σ * Y σ) = μY := rfl
  rw [hEf, hEZ, hEY]
  ring

/-- Section 3.1 (`P401–429`) interior-field restoration on `FiniteIsingModel V`:
restoring an interior field `h_in` along `Mt = tiltedFiniteIsing M0 h_in t` (`t ∈ [0, 1]`):
1. Computes exact pinned-mean derivatives `d/dt E_t[f | B±] = Cov_{t, B±}(f, Y)` and bounds the
 pin-oscillation shift `|D_{M₁}(f, B) - D_{M₀}(f, B)| ≤ 2 D_f √V_Y`.
2. Computes the exact unpinned covariance derivative `d/dt Cov_t(f, Z_B) = E_t[(f-μ_f)(Z_B-μ_Z)(Y-μ_Y)]`
 and bounds `|Cov_{M₁}(f, Z_B) - Cov_{M₀}(f, Z_B)| ≤ D_f √V_Z √V_Y`.
3. Restores the local-test inequality `(3.2)` (`P406–408`): from `D_{M₀}(f, B) ≤ (η/2) D_f +
 K Cov_{M₀}(f, Z_B)` and `(2 + K √V_Z) √V_Y ≤ η / 2`, deduces `D_{M₁}(f, B) ≤ η D_f + K Cov_{M₁}(f, Z_B)`. -/
theorem sec3_interior_field_restoration_proof {V : Type*} [Fintype V] [DecidableEq V]
    (M0 : FiniteIsingModel V) (h_in : V → ℝ) (B : Finset V)
    (f Z_B : SpinConfig V → ℝ) (D_f V_Y V_Z η K : ℝ)
    (hDf : 0 ≤ D_f) (_hVY : 0 ≤ V_Y) (_hVZ : 0 ≤ V_Z) (hK : 0 ≤ K)
    (hf_osc : ∀ σ τ : SpinConfig V, |f σ - f τ| ≤ D_f)
    (hVarY : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (tiltedFiniteIsing M0 h_in t).cov
        (fun σ => ∑ i : V, h_in i * spinVal (σ i))
        (fun σ => ∑ i : V, h_in i * spinVal (σ i)) ≤ V_Y)
    (hCondVarY : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : Bool,
      let Mt := tiltedFiniteIsing M0 h_in t
      let Y : SpinConfig V → ℝ := fun σ => ∑ i : V, h_in i * spinVal (σ i)
      Mt.condExpect B (fun _ => e) (fun σ => (Y σ - Mt.condExpect B (fun _ => e) Y) ^ 2) ≤ V_Y)
    (hVarZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, (tiltedFiniteIsing M0 h_in t).cov Z_B Z_B ≤ V_Z)
    (h0 : M0.pinOsc f B ≤ (η / 2) * D_f + K * M0.cov f Z_B)
    (hsmall : (2 + K * Real.sqrt V_Z) * Real.sqrt V_Y ≤ η / 2) :
    let M1 := tiltedFiniteIsing M0 h_in 1
    |M1.pinOsc f B - M0.pinOsc f B| ≤ 2 * D_f * Real.sqrt V_Y ∧
    |M1.cov f Z_B - M0.cov f Z_B| ≤ D_f * Real.sqrt V_Z * Real.sqrt V_Y ∧
    M1.pinOsc f B ≤ η * D_f + K * M1.cov f Z_B := by
  intro M1
  let Y : SpinConfig V → ℝ := fun σ => ∑ i : V, h_in i * spinVal (σ i)
  -- Bound shift of each pinned mean `E_t[f | B=e]` by `D_f √V_Y`
  have hpin_shift : ∀ e : Bool,
      |M1.condExpect B (fun _ => e) f - M0.condExpect B (fun _ => e) f| ≤ D_f * Real.sqrt V_Y := by
    intro e
    let F : ℝ → ℝ := fun s => (tiltedFiniteIsing M0 h_in s).condExpect B (fun _ => e) f
    let F' : ℝ → ℝ := fun s =>
      let Ms := tiltedFiniteIsing M0 h_in s
      Ms.condExpect B (fun _ => e)
        (fun σ => (f σ - Ms.condExpect B (fun _ => e) f) * (Y σ - Ms.condExpect B (fun _ => e) Y))
    have hd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' s) s :=
      fun s _ => hasDerivAt_tilted_condExpect M0 h_in B (fun _ => e) f s
    have hcont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
      fun s _ => (hasDerivAt_tilted_condExpect M0 h_in B (fun _ => e) f s).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one hcont hd
    have hF0 : F 0 = M0.condExpect B (fun _ => e) f := by simp [F, tiltedFiniteIsing_zero]
    have hF1 : F 1 = M1.condExpect B (fun _ => e) f := rfl
    rw [sub_zero, div_one, hF1, hF0] at hslope
    rw [← hslope]
    let Mc := tiltedFiniteIsing M0 h_in c
    let S := pinConfigs B (fun _ => e)
    let Zc := ∑ σ ∈ S, Mc.weight σ
    have hZc_pos : 0 < Zc := by
      let σ0 : SpinConfig V := fun v => if v ∈ B then e else false
      have hmem : σ0 ∈ S := by
        dsimp [S, pinConfigs]
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun v => by simp [σ0, v.2]⟩
      exact Finset.sum_pos (fun σ _ => finiteIsing_weight_pos _ σ) ⟨σ0, hmem⟩
    let p : SpinConfig V → ℝ := fun σ => Mc.weight σ / Zc
    have hp_nn : ∀ σ ∈ S, 0 ≤ p σ := fun σ _ => div_nonneg (finiteIsing_weight_pos _ σ).le hZc_pos.le
    have hp_sum : (∑ σ ∈ S, p σ) = 1 := by
      dsimp [p]; rw [← Finset.sum_div]; exact div_self hZc_pos.ne'
    have hcond_eq : ∀ g : SpinConfig V → ℝ, Mc.condExpect B (fun _ => e) g = ∑ σ ∈ S, p σ * g σ :=
      fun g => by unfold FiniteIsingModel.condExpect; dsimp [p, S, Zc]; rw [Finset.sum_div];
                  refine Finset.sum_congr rfl fun σ _ => by ring
    dsimp [F']
    rw [hcond_eq]
    have hf_bd : ∀ σ ∈ S, |f σ - Mc.condExpect B (fun _ => e) f| ≤ D_f := by
      rw [hcond_eq f]
      exact abs_sub_weighted_avg_le S p f D_f hp_nn hp_sum (fun σ _ τ _ => hf_osc σ τ)
    calc
      |∑ σ ∈ S, p σ * ((f σ - Mc.condExpect B (fun _ => e) f) * (Y σ - Mc.condExpect B (fun _ => e) Y))|
          ≤ ∑ σ ∈ S, |p σ * ((f σ - Mc.condExpect B (fun _ => e) f) * (Y σ - Mc.condExpect B (fun _ => e) Y))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ ∈ S, D_f * (p σ * |1| * |Y σ - Mc.condExpect B (fun _ => e) Y|) := by
            refine Finset.sum_le_sum fun σ hσ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hp_nn σ hσ)]
            have := hf_bd σ hσ
            have h1 : p σ * (|f σ - Mc.condExpect B (fun _ => e) f| * |Y σ - Mc.condExpect B (fun _ => e) Y|) ≤
                p σ * (D_f * |Y σ - Mc.condExpect B (fun _ => e) Y|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right this (abs_nonneg _)) (hp_nn σ hσ)
            simpa only [abs_one, mul_one] using (by linarith : _ ≤ _)
      _ = D_f * ∑ σ ∈ S, p σ * |1| * |Y σ - Mc.condExpect B (fun _ => e) Y| := (Finset.mul_sum _ _ _).symm
      _ ≤ D_f * (Real.sqrt (∑ σ ∈ S, p σ * (1 : ℝ) ^ 2) *
            Real.sqrt (∑ σ ∈ S, p σ * (Y σ - Mc.condExpect B (fun _ => e) Y) ^ 2)) :=
            mul_le_mul_of_nonneg_left (weighted_cs_bound S p (fun _ => 1) _ hp_nn) hDf
      _ = D_f * Real.sqrt (Mc.condExpect B (fun _ => e) (fun σ => (Y σ - Mc.condExpect B (fun _ => e) Y) ^ 2)) := by
            have h1 : (∑ σ ∈ S, p σ * (1 : ℝ) ^ 2) = 1 := by simp [hp_sum]
            rw [h1, Real.sqrt_one, one_mul, ← hcond_eq]
      _ ≤ D_f * Real.sqrt V_Y :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hCondVarY c ⟨hc.1.le, hc.2.le⟩ e)) hDf
  -- Combine `B+` and `B-` shifts for `pinOsc`
  have hosc_shift : |M1.pinOsc f B - M0.pinOsc f B| ≤ 2 * D_f * Real.sqrt V_Y := by
    unfold FiniteIsingModel.pinOsc
    have hrew : (M1.condExpect B (fun _ => true) f - M1.condExpect B (fun _ => false) f) -
        (M0.condExpect B (fun _ => true) f - M0.condExpect B (fun _ => false) f) =
        (M1.condExpect B (fun _ => true) f - M0.condExpect B (fun _ => true) f) -
        (M1.condExpect B (fun _ => false) f - M0.condExpect B (fun _ => false) f) := by ring
    rw [hrew]
    calc
      |(M1.condExpect B (fun _ => true) f - M0.condExpect B (fun _ => true) f) -
          (M1.condExpect B (fun _ => false) f - M0.condExpect B (fun _ => false) f)|
          ≤ |M1.condExpect B (fun _ => true) f - M0.condExpect B (fun _ => true) f| +
            |M1.condExpect B (fun _ => false) f - M0.condExpect B (fun _ => false) f| := abs_sub _ _
      _ ≤ D_f * Real.sqrt V_Y + D_f * Real.sqrt V_Y := add_le_add (hpin_shift true) (hpin_shift false)
      _ = 2 * D_f * Real.sqrt V_Y := by ring
  -- Bound shift of unpinned covariance `Cov_t(f, Z_B)` by `D_f √V_Z √V_Y`
  have hcov_shift : |M1.cov f Z_B - M0.cov f Z_B| ≤ D_f * Real.sqrt V_Z * Real.sqrt V_Y := by
    let F : ℝ → ℝ := fun s => (tiltedFiniteIsing M0 h_in s).cov f Z_B
    let F' : ℝ → ℝ := fun s =>
      let Ms := tiltedFiniteIsing M0 h_in s
      Ms.expect (fun σ => (f σ - Ms.expect f) * (Z_B σ - Ms.expect Z_B) * (Y σ - Ms.expect Y))
    have hd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' s) s :=
      fun s _ => hasDerivAt_tilted_cov M0 h_in f Z_B s
    have hcont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
      fun s _ => (hasDerivAt_tilted_cov M0 h_in f Z_B s).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one hcont hd
    have hF0 : F 0 = M0.cov f Z_B := by simp [F, tiltedFiniteIsing_zero]
    have hF1 : F 1 = M1.cov f Z_B := rfl
    rw [sub_zero, div_one, hF1, hF0] at hslope
    rw [← hslope]
    let Mc := tiltedFiniteIsing M0 h_in c
    have hp_nn : ∀ σ ∈ (Finset.univ : Finset (SpinConfig V)), 0 ≤ Mc.prob σ :=
      fun σ _ => (finiteIsing_prob_pos Mc σ).le
    have hp_sum : (∑ σ ∈ (Finset.univ : Finset (SpinConfig V)), Mc.prob σ) = 1 :=
      finiteIsing_sum_prob Mc
    have hf_bd : ∀ σ : SpinConfig V, |f σ - Mc.expect f| ≤ D_f := fun σ =>
      abs_sub_weighted_avg_le Finset.univ Mc.prob f D_f hp_nn hp_sum
        (fun a _ b _ => hf_osc a b) σ (Finset.mem_univ σ)
    have hvar_eq : ∀ g : SpinConfig V → ℝ,
        (∑ σ : SpinConfig V, Mc.prob σ * (g σ - Mc.expect g) ^ 2) = Mc.cov g g := by
      intro g
      set μg := Mc.expect g
      unfold FiniteIsingModel.cov FiniteIsingModel.expect
      have hpt : ∀ σ : SpinConfig V, Mc.prob σ * (g σ - μg) ^ 2 =
          Mc.prob σ * (g σ * g σ) - 2 * μg * (Mc.prob σ * g σ) + μg ^ 2 * Mc.prob σ := fun σ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one]
      have hEg : (∑ σ : SpinConfig V, Mc.prob σ * g σ) = μg := rfl
      rw [hEg]; ring
    dsimp [F', FiniteIsingModel.expect]
    calc
      |∑ σ : SpinConfig V, Mc.prob σ * ((f σ - Mc.expect f) * (Z_B σ - Mc.expect Z_B) * (Y σ - Mc.expect Y))|
          ≤ ∑ σ : SpinConfig V,
              |Mc.prob σ * ((f σ - Mc.expect f) * (Z_B σ - Mc.expect Z_B) * (Y σ - Mc.expect Y))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ : SpinConfig V, D_f * (Mc.prob σ * |Z_B σ - Mc.expect Z_B| * |Y σ - Mc.expect Y|) := by
            refine Finset.sum_le_sum fun σ _ => ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (finiteIsing_prob_pos Mc σ).le]
            have h1 := hf_bd σ
            have hnn : 0 ≤ Mc.prob σ * (|Z_B σ - Mc.expect Z_B| * |Y σ - Mc.expect Y|) :=
              mul_nonneg (finiteIsing_prob_pos Mc σ).le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            nlinarith
      _ = D_f * ∑ σ : SpinConfig V, Mc.prob σ * |Z_B σ - Mc.expect Z_B| * |Y σ - Mc.expect Y| :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ D_f * (Real.sqrt (∑ σ : SpinConfig V, Mc.prob σ * (Z_B σ - Mc.expect Z_B) ^ 2) *
            Real.sqrt (∑ σ : SpinConfig V, Mc.prob σ * (Y σ - Mc.expect Y) ^ 2)) :=
            mul_le_mul_of_nonneg_left (weighted_cs_bound Finset.univ Mc.prob _ _ hp_nn) hDf
      _ = D_f * (Real.sqrt (Mc.cov Z_B Z_B) * Real.sqrt (Mc.cov Y Y)) := by
            rw [hvar_eq Z_B, hvar_eq Y]
      _ ≤ D_f * (Real.sqrt V_Z * Real.sqrt V_Y) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (Real.sqrt_le_sqrt (hVarZ c ⟨hc.1.le, hc.2.le⟩))
                (Real.sqrt_le_sqrt (hVarY c ⟨hc.1.le, hc.2.le⟩))
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hDf
      _ = D_f * Real.sqrt V_Z * Real.sqrt V_Y := by ring
  refine ⟨hosc_shift, hcov_shift, ?_⟩
  have h1 : M1.pinOsc f B ≤ M0.pinOsc f B + 2 * D_f * Real.sqrt V_Y := by
    linarith [(abs_le.mp hosc_shift).2]
  have h2 : M0.cov f Z_B ≤ M1.cov f Z_B + D_f * Real.sqrt V_Z * Real.sqrt V_Y := by
    linarith [(abs_le.mp hcov_shift).1]
  have h3 : K * M0.cov f Z_B ≤ K * M1.cov f Z_B + K * (D_f * Real.sqrt V_Z * Real.sqrt V_Y) := by
    nlinarith
  have h4 : (2 + K * Real.sqrt V_Z) * Real.sqrt V_Y * D_f ≤ (η / 2) * D_f :=
    mul_le_mul_of_nonneg_right hsmall hDf
  linarith

/-! ### Theorem 4: Section 3.3 `k`-Step Two-Shell Induction (`P530–560`) -/

/-- Section 3.3 (`P515–561`) `k`-step two-shell induction:
given nonneg center-indexed oscillations `D : X → ℝ` bounded by `M_term` on non-overlapping centers
`dist z ≥ (1 - 2 ρ) s`, distance-to-exterior `dist : X → ℝ`, shell scale `s ≥ 1`, `0 < ρ < 1/4`,
arbitrary positive step contraction `α > 0`, and two-shell contraction
`D z ≤ c₁ * E_val ≤ c₁ * c₂ * D w` (`c₁ c₂ ≤ α`, `dist w ≥ dist z - (1 + 2 ρ) s` for `dist z ≥ 2 s`):
1. Proves `D z ≤ M_term * α ^ n` for every `n : ℕ` with `2 s + n (1 + 2 ρ) s ≤ dist z` (valid for
 arbitrary `α > 0`, without requiring `α ≤ exp(-ν (1 + 2 ρ) s)` or terminal bounds at overlap);
2. Derives the exact `ExteriorComparisonSystem` (`PaperInterfaces.lean` L269–271) floor-iteration
 bound `D z ≤ M_term * α ^ ⌊(⌊d⌋ - d_shift - 2 s) / ((1 + 2 ρ) s)⌋` for any real `d` with
 `d_shift + 2 s + 1 ≤ d ≤ dist z`;
3. When additionally `α ≤ exp(-ν (1 + 2 ρ) s)` (`ν > 0`), converts this into the uniform
 exponential exterior decay `D z ≤ (M_term * exp(ν (1 + d_shift + (3 + 2 ρ) s))) * exp(-ν d)`. -/
theorem sec3_k_step_two_shell_induction_proof {X : Type*}
    (D dist : X → ℝ) (ρ c1 c2 α M_term : ℝ) (s d_shift : ℕ)
    (hρ0 : 0 < ρ) (hρq : ρ < 1 / 4) (hs : 1 ≤ s)
    (hc1 : 0 ≤ c1) (_hc2 : 0 ≤ c2) (hα0 : 0 < α) (hc12 : c1 * c2 ≤ α)
    (hM_nn : 0 ≤ M_term) (hD_nn : ∀ z : X, 0 ≤ D z)
    (hD_term : ∀ z : X, (1 - 2 * ρ) * (s : ℝ) ≤ dist z → D z ≤ M_term)
    (htwo_shell : ∀ z : X, 2 * (s : ℝ) ≤ dist z →
      ∃ E_val : ℝ, 0 ≤ E_val ∧ D z ≤ c1 * E_val ∧
        ∃ w : X, dist z - (1 + 2 * ρ) * (s : ℝ) ≤ dist w ∧ E_val ≤ c2 * D w) :
    (∀ (n : ℕ) (z : X), (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
      2 * (s : ℝ) + (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) ≤ dist z ∨ n = 0 →
      D z ≤ M_term * α ^ n) ∧
    (∀ (z : X) (d : ℝ), ((d_shift + 2 * s + 1 : ℕ) : ℝ) ≤ d → d ≤ dist z →
      let n := Nat.floor (((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ)))
      D z ≤ M_term * α ^ n ∧
      (∀ ν : ℝ, 0 < ν → α ≤ Real.exp (-ν * (1 + 2 * ρ) * (s : ℝ)) →
        D z ≤ (M_term * Real.exp (ν * (1 + (d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ)))) *
          Real.exp (-ν * d))) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (1 + 2 * ρ) * (s : ℝ) := mul_pos (by linarith) hs_pos
  have hind : ∀ (n : ℕ) (z : X), (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
      2 * (s : ℝ) + (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) ≤ dist z ∨ n = 0 →
      D z ≤ M_term * α ^ n := by
    intro n
    induction n with
    | zero =>
      intro z hz_sep _
      simpa using hD_term z hz_sep
    | succ k ih =>
      intro z _ hcond
      have hz : 2 * (s : ℝ) + ((k + 1 : ℕ) : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) ≤ dist z :=
        hcond.resolve_right (Nat.succ_ne_zero k)
      have hz2s : 2 * (s : ℝ) ≤ dist z := by
        have hk_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg _) hr_pos.le
        linarith
      obtain ⟨E_val, _, hDE, w, hw_dist, hEw⟩ := htwo_shell z hz2s
      have hw_sep : (1 - 2 * ρ) * (s : ℝ) ≤ dist w := by linarith
      have hw_cond : 2 * (s : ℝ) + (k : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) ≤ dist w := by
        push_cast at hz
        linarith
      have hDw : D w ≤ M_term * α ^ k := ih w hw_sep (Or.inl hw_cond)
      calc
        D z ≤ c1 * E_val := hDE
        _ ≤ c1 * (c2 * D w) := mul_le_mul_of_nonneg_left hEw hc1
        _ = (c1 * c2) * D w := by ring
        _ ≤ α * D w := mul_le_mul_of_nonneg_right hc12 (hD_nn w)
        _ ≤ α * (M_term * α ^ k) := mul_le_mul_of_nonneg_left hDw hα0.le
        _ = M_term * α ^ (k + 1) := by rw [pow_succ]; ring
  refine ⟨hind, ?_⟩
  intro z d hd hdz
  have hd_nn : 0 ≤ d := by
    have : (0 : ℝ) ≤ ((d_shift + 2 * s + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hd_fl_ge : d_shift + 2 * s + 1 ≤ Nat.floor d := Nat.le_floor hd
  have hsub_cast : ((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) =
      (Nat.floor d : ℝ) - (d_shift : ℝ) - 2 * (s : ℝ) := by
    have h1 : d_shift + 2 * s ≤ Nat.floor d := by omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  set x : ℝ := ((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ))
  have hx_nn : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hr_pos.le
  set n : ℕ := Nat.floor x
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx_nn
  have hlt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hfl_le_d : (Nat.floor d : ℝ) ≤ d := Nat.floor_le hd_nn
  have hd_lt_fl1 : d < (Nat.floor d : ℝ) + 1 := Nat.lt_floor_add_one d
  have hz_cond : 2 * (s : ℝ) + (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) ≤ dist z := by
    have hmul : (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) ≤
        ((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) := (le_div_iff₀ hr_pos).mp hn_le
    rw [hsub_cast] at hmul
    have hd_s_nn : (0 : ℝ) ≤ (d_shift : ℝ) := Nat.cast_nonneg d_shift
    linarith
  have hz_sep : (1 - 2 * ρ) * (s : ℝ) ≤ dist z := by
    have h1 : (1 - 2 * ρ) * (s : ℝ) ≤ 2 * (s : ℝ) := by nlinarith
    have h2 : 0 ≤ (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) := mul_nonneg (Nat.cast_nonneg n) hr_pos.le
    linarith
  have hfloor_bd : D z ≤ M_term * α ^ n := hind n z hz_sep (Or.inl hz_cond)
  refine ⟨hfloor_bd, ?_⟩
  intro ν hν hα_exp
  have hα_pow : α ^ n ≤ Real.exp (-(ν * ((n : ℝ) * ((1 + 2 * ρ) * (s : ℝ))))) := by
    calc
      α ^ n ≤ (Real.exp (-ν * (1 + 2 * ρ) * (s : ℝ))) ^ n :=
        pow_le_pow_left₀ hα0.le hα_exp n
      _ = Real.exp ((n : ℝ) * (-ν * (1 + 2 * ρ) * (s : ℝ))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (-(ν * ((n : ℝ) * ((1 + 2 * ρ) * (s : ℝ))))) := by congr 1; ring
  have hdist_le : d - (1 + (d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ)) ≤
      (n : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) := by
    have hmul : ((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) <
        ((n : ℝ) + 1) * ((1 + 2 * ρ) * (s : ℝ)) := (div_lt_iff₀ hr_pos).mp hlt_n1
    rw [hsub_cast] at hmul
    linarith
  have hexp_le : Real.exp (-(ν * ((n : ℝ) * ((1 + 2 * ρ) * (s : ℝ))))) ≤
      Real.exp (ν * (1 + (d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ))) * Real.exp (-ν * d) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc
    D z ≤ M_term * α ^ n := hfloor_bd
    _ ≤ M_term * Real.exp (-(ν * ((n : ℝ) * ((1 + 2 * ρ) * (s : ℝ))))) :=
      mul_le_mul_of_nonneg_left hα_pow hM_nn
    _ ≤ M_term * (Real.exp (ν * (1 + (d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ))) * Real.exp (-ν * d)) :=
      mul_le_mul_of_nonneg_left hexp_le hM_nn
    _ = (M_term * Real.exp (ν * (1 + (d_shift : ℝ) + (3 + 2 * ρ) * (s : ℝ)))) * Real.exp (-ν * d) := by
      ring

/-! ### Theorem 5: Section 5.1 Sub-Gaussian `L^q` Eq. (5.1) & `j`-Fold Hölder -/

private lemma lq_triangle_inequality {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (q : ℝ) (hq : 1 ≤ q)
    (u v : Ω → ℝ)
    (hu_meas : MeasureTheory.AEStronglyMeasurable u μ)
    (hv_meas : MeasureTheory.AEStronglyMeasurable v μ)
    (hu_int : MeasureTheory.Integrable (fun ω => |u ω| ^ q) μ)
    (hv_int : MeasureTheory.Integrable (fun ω => |v ω| ^ q) μ) :
    MeasureTheory.Integrable (fun ω => |u ω + v ω| ^ q) μ ∧
    (∫ ω, |u ω + v ω| ^ q ∂μ) ^ (1 / q) ≤
      (∫ ω, |u ω| ^ q ∂μ) ^ (1 / q) + (∫ ω, |v ω| ^ q ∂μ) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ q) := convexOn_rpow hq
  have hadd_le_dom : ∀ ω : Ω, |u ω + v ω| ^ q ≤
      (2 : ℝ) ^ (q - 1) * (|u ω| ^ q + |v ω| ^ q) := by
    intro ω
    have h1 : |u ω + v ω| ≤ |u ω| + |v ω| := abs_add_le (u ω) (v ω)
    have h2 : |u ω + v ω| ^ q ≤ (|u ω| + |v ω|) ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) h1 hq0.le
    have h3 : ((1 / 2 : ℝ) * |u ω| + (1 / 2 : ℝ) * |v ω|) ^ q ≤
        (1 / 2 : ℝ) * |u ω| ^ q + (1 / 2 : ℝ) * |v ω| ^ q :=
      hconv.2 (abs_nonneg _) (abs_nonneg _) (by norm_num) (by norm_num) (by norm_num)
    have h4 : |u ω| + |v ω| = 2 * ((1 / 2 : ℝ) * |u ω| + (1 / 2 : ℝ) * |v ω|) := by ring
    rw [h4, Real.mul_rpow (by norm_num) (by positivity)] at h2
    have h5 : (2 : ℝ) ^ q * ((1 / 2 : ℝ) * |u ω| ^ q + (1 / 2 : ℝ) * |v ω| ^ q) =
        (2 : ℝ) ^ (q - 1) * (|u ω| ^ q + |v ω| ^ q) := by
      have h2q : (2 : ℝ) ^ q = (2 : ℝ) ^ (q - 1) * 2 := by
        rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
      rw [h2q]; ring
    calc |u ω + v ω| ^ q
        ≤ (2 : ℝ) ^ q * ((1 / 2 : ℝ) * |u ω| + (1 / 2 : ℝ) * |v ω|) ^ q := h2
      _ ≤ (2 : ℝ) ^ q * ((1 / 2 : ℝ) * |u ω| ^ q + (1 / 2 : ℝ) * |v ω| ^ q) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (q - 1) * (|u ω| ^ q + |v ω| ^ q) := h5
  have hmeas_sum : MeasureTheory.AEStronglyMeasurable (fun ω => |u ω + v ω| ^ q) μ :=
    (Real.continuous_rpow_const hq0.le).comp_aestronglyMeasurable (hu_meas.add hv_meas).norm
  have hint_sum : MeasureTheory.Integrable (fun ω => |u ω + v ω| ^ q) μ :=
    ((hu_int.add hv_int).const_mul ((2 : ℝ) ^ (q - 1))).mono' hmeas_sum
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hadd_le_dom ω)
  refine ⟨hint_sum, ?_⟩
  set A : ℝ := (∫ ω, |u ω| ^ q ∂μ) ^ (1 / q)
  set B : ℝ := (∫ ω, |v ω| ^ q ∂μ) ^ (1 / q)
  have hIu_nn : 0 ≤ ∫ ω, |u ω| ^ q ∂μ :=
    MeasureTheory.integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hIv_nn : 0 ≤ ∫ ω, |v ω| ^ q ∂μ :=
    MeasureTheory.integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hIuv_nn : 0 ≤ ∫ ω, |u ω + v ω| ^ q ∂μ :=
    MeasureTheory.integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hIu_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hIv_nn _
  have hle_eps : ∀ ε : ℝ, 0 < ε → (∫ ω, |u ω + v ω| ^ q ∂μ) ^ (1 / q) ≤ (A + ε) + (B + ε) := by
    intro ε hε
    set A' := A + ε
    set B' := B + ε
    have hA'_pos : 0 < A' := by linarith
    have hB'_pos : 0 < B' := by linarith
    have hS_pos : 0 < A' + B' := by linarith
    have hpt : ∀ ω : Ω, |u ω + v ω| ^ q ≤
        (A' + B') ^ q * ((A' / (A' + B')) * (|u ω| / A') ^ q +
          (B' / (A' + B')) * (|v ω| / B') ^ q) := by
      intro ω
      have h1 : |u ω + v ω| / (A' + B') ≤
          (A' / (A' + B')) * (|u ω| / A') + (B' / (A' + B')) * (|v ω| / B') := by
        have hrew : (A' / (A' + B')) * (|u ω| / A') + (B' / (A' + B')) * (|v ω| / B') =
            (|u ω| + |v ω|) / (A' + B') := by
          field_simp [hA'_pos.ne', hB'_pos.ne', hS_pos.ne']
        rw [hrew]
        exact div_le_div_of_nonneg_right (abs_add_le (u ω) (v ω)) hS_pos.le
      have h2 : (|u ω + v ω| / (A' + B')) ^ q ≤
          (A' / (A' + B')) * (|u ω| / A') ^ q + (B' / (A' + B')) * (|v ω| / B') ^ q := by
        calc (|u ω + v ω| / (A' + B')) ^ q
            ≤ ((A' / (A' + B')) * (|u ω| / A') + (B' / (A' + B')) * (|v ω| / B')) ^ q :=
              Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hS_pos.le) h1 hq0.le
          _ ≤ (A' / (A' + B')) * (|u ω| / A') ^ q + (B' / (A' + B')) * (|v ω| / B') ^ q :=
              hconv.2 (div_nonneg (abs_nonneg _) hA'_pos.le) (div_nonneg (abs_nonneg _) hB'_pos.le)
                (div_nonneg hA'_pos.le hS_pos.le) (div_nonneg hB'_pos.le hS_pos.le)
                (by field_simp [hS_pos.ne'])
      rw [Real.div_rpow (abs_nonneg _) hS_pos.le] at h2
      simpa only [mul_comm] using (div_le_iff₀ (Real.rpow_pos_of_pos hS_pos q)).mp h2
    have hpt' : ∀ ω : Ω, |u ω + v ω| ^ q ≤
        (A' + B') ^ q * ((A' / (A' + B')) / A' ^ q * |u ω| ^ q +
          (B' / (A' + B')) / B' ^ q * |v ω| ^ q) := by
      intro ω
      have h := hpt ω
      rw [Real.div_rpow (abs_nonneg _) hA'_pos.le, Real.div_rpow (abs_nonneg _) hB'_pos.le] at h
      convert h using 2; ring
    have hrhs_int : MeasureTheory.Integrable (fun ω =>
        (A' + B') ^ q * ((A' / (A' + B')) / A' ^ q * |u ω| ^ q +
          (B' / (A' + B')) / B' ^ q * |v ω| ^ q)) μ :=
      ((hu_int.const_mul _).add (hv_int.const_mul _)).const_mul _
    have hint_le := MeasureTheory.integral_mono hint_sum hrhs_int hpt'
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add (hu_int.const_mul _) (hv_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hint_le
    have hIu_le : (∫ ω, |u ω| ^ q ∂μ) ≤ A' ^ q := by
      have h1 : A ^ q = ∫ ω, |u ω| ^ q ∂μ := by
        dsimp [A]; rw [← Real.rpow_mul hIu_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]
      rw [← h1]; exact Real.rpow_le_rpow hA_nn (by linarith) hq0.le
    have hIv_le : (∫ ω, |v ω| ^ q ∂μ) ≤ B' ^ q := by
      have h1 : B ^ q = ∫ ω, |v ω| ^ q ∂μ := by
        dsimp [B]; rw [← Real.rpow_mul hIv_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]
      rw [← h1]; exact Real.rpow_le_rpow hB_nn (by linarith) hq0.le
    have hterm1 : (A' / (A' + B')) / A' ^ q * (∫ ω, |u ω| ^ q ∂μ) ≤ A' / (A' + B') := by
      have hpos : 0 < A' ^ q := Real.rpow_pos_of_pos hA'_pos q
      calc (A' / (A' + B')) / A' ^ q * (∫ ω, |u ω| ^ q ∂μ)
          ≤ (A' / (A' + B')) / A' ^ q * A' ^ q :=
            mul_le_mul_of_nonneg_left hIu_le (div_nonneg (div_nonneg hA'_pos.le hS_pos.le) hpos.le)
        _ = A' / (A' + B') := div_mul_cancel₀ _ hpos.ne'
    have hterm2 : (B' / (A' + B')) / B' ^ q * (∫ ω, |v ω| ^ q ∂μ) ≤ B' / (A' + B') := by
      have hpos : 0 < B' ^ q := Real.rpow_pos_of_pos hB'_pos q
      calc (B' / (A' + B')) / B' ^ q * (∫ ω, |v ω| ^ q ∂μ)
          ≤ (B' / (A' + B')) / B' ^ q * B' ^ q :=
            mul_le_mul_of_nonneg_left hIv_le (div_nonneg (div_nonneg hB'_pos.le hS_pos.le) hpos.le)
        _ = B' / (A' + B') := div_mul_cancel₀ _ hpos.ne'
    have hsum1 : A' / (A' + B') + B' / (A' + B') = 1 := by field_simp [hS_pos.ne']
    have hI_le : (∫ ω, |u ω + v ω| ^ q ∂μ) ≤ (A' + B') ^ q := by
      calc (∫ ω, |u ω + v ω| ^ q ∂μ)
          ≤ (A' + B') ^ q * (A' / (A' + B') + B' / (A' + B')) :=
            le_trans hint_le (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
              (Real.rpow_nonneg hS_pos.le q))
        _ = (A' + B') ^ q := by rw [hsum1, mul_one]
    calc (∫ ω, |u ω + v ω| ^ q ∂μ) ^ (1 / q)
        ≤ ((A' + B') ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow hIuv_nn hI_le (div_nonneg zero_le_one hq0.le)
      _ = A' + B' := by rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
  by_contra hlt
  push Not at hlt
  set δ := ((∫ ω, |u ω + v ω| ^ q ∂μ) ^ (1 / q) - (A + B)) / 3 with hδ_def
  have hδ : 0 < δ := by linarith
  have h1 := hle_eps δ hδ
  linarith

private lemma lq_finset_sum_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (q : ℝ) (hq : 1 ≤ q)
    (I : Finset ι) (f : ι → Ω → ℝ)
    (hf_meas : ∀ i ∈ I, MeasureTheory.AEStronglyMeasurable (f i) μ)
    (hf_int : ∀ i ∈ I, MeasureTheory.Integrable (fun ω => |f i ω| ^ q) μ) :
    MeasureTheory.Integrable (fun ω => |∑ i ∈ I, f i ω| ^ q) μ ∧
    (∫ ω, |∑ i ∈ I, f i ω| ^ q ∂μ) ^ (1 / q) ≤
      ∑ i ∈ I, (∫ ω, |f i ω| ^ q ∂μ) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := by linarith
  induction I using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow hq0.ne', Real.zero_rpow (inv_ne_zero hq0.ne')]
  | insert a s ha ih =>
    have hih := ih (fun i hi => hf_meas i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf_int i (Finset.mem_insert_of_mem hi))
    have hsum_meas : MeasureTheory.AEStronglyMeasurable (fun ω => ∑ i ∈ s, f i ω) μ :=
      Finset.aestronglyMeasurable_fun_sum s fun i hi => hf_meas i (Finset.mem_insert_of_mem hi)
    have htri := lq_triangle_inequality μ q hq (f a) (fun ω => ∑ i ∈ s, f i ω)
      (hf_meas a (Finset.mem_insert_self a s)) hsum_meas
      (hf_int a (Finset.mem_insert_self a s)) hih.1
    have hrew : (fun ω => |∑ i ∈ insert a s, f i ω| ^ q) =
        fun ω => |f a ω + ∑ i ∈ s, f i ω| ^ q := by
      funext ω; rw [Finset.sum_insert ha]
    rw [hrew, Finset.sum_insert ha]
    exact ⟨htri.1, le_trans htri.2 (add_le_add le_rfl hih.2)⟩

private lemma holder_j_fold {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {j : ℕ} (hj : 1 ≤ j)
    (X : Fin j → Ω → ℝ) (B : Fin j → ℝ)
    (hB_nn : ∀ i : Fin j, 0 ≤ B i)
    (hX_meas : ∀ i : Fin j, MeasureTheory.AEStronglyMeasurable (X i) μ)
    (hX_int : ∀ i : Fin j, MeasureTheory.Integrable (fun ω => |X i ω| ^ j) μ)
    (hX_bd : ∀ i : Fin j, (∫ ω, |X i ω| ^ j ∂μ) ^ (1 / (j : ℝ)) ≤ B i) :
    MeasureTheory.Integrable (fun ω => ∏ i : Fin j, X i ω) μ ∧
    |∫ ω, (∏ i : Fin j, X i ω) ∂μ| ≤ ∏ i : Fin j, B i := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_meas : MeasureTheory.AEStronglyMeasurable (fun ω => ∏ i : Fin j, X i ω) μ :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ => hX_meas i
  have hamgm : ∀ (b : Fin j → ℝ), (∀ i, 0 < b i) → ∀ ω : Ω,
      (∏ i : Fin j, |X i ω|) ≤
        (∏ i : Fin j, b i) * ∑ i : Fin j, (1 / (j : ℝ)) * (|X i ω| ^ j / b i ^ j) := by
    intro b hb ω
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin j)), (0 : ℝ) ≤ 1 / (j : ℝ) :=
      fun _ _ => div_nonneg zero_le_one hj_pos.le
    have hw_sum : (∑ _i ∈ (Finset.univ : Finset (Fin j)), (1 / (j : ℝ))) = 1 := by
      simp [hj_pos.ne']
    have hz_nn : ∀ i ∈ (Finset.univ : Finset (Fin j)), 0 ≤ (|X i ω| / b i) ^ j :=
      fun i _ => pow_nonneg (div_nonneg (abs_nonneg _) (hb i).le) j
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ => 1 / (j : ℝ)) (fun i => (|X i ω| / b i) ^ j) hw_nn hw_sum hz_nn
    have hlhs : (∏ i : Fin j, ((|X i ω| / b i) ^ j) ^ (1 / (j : ℝ))) =
        (∏ i : Fin j, |X i ω|) / (∏ i : Fin j, b i) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (abs_nonneg _) (hb i).le),
        mul_one_div_cancel hj_pos.ne', Real.rpow_one]
    have hrhs : (∑ i : Fin j, (1 / (j : ℝ)) * (|X i ω| / b i) ^ j) =
        ∑ i : Fin j, (1 / (j : ℝ)) * (|X i ω| ^ j / b i ^ j) :=
      Finset.sum_congr rfl fun i _ => by rw [div_pow]
    rw [hlhs, hrhs] at hgm
    have hpb_pos : 0 < ∏ i : Fin j, b i := Finset.prod_pos fun i _ => hb i
    simpa only [mul_comm] using (div_le_iff₀ hpb_pos).mp hgm
  have hint_prod : MeasureTheory.Integrable (fun ω => ∏ i : Fin j, X i ω) μ := by
    have h1 := hamgm (fun _ => 1) (fun _ => zero_lt_one)
    have hdom_int : MeasureTheory.Integrable
        (fun ω => ∑ i : Fin j, (1 / (j : ℝ)) * |X i ω| ^ j) μ :=
      MeasureTheory.integrable_finsetSum Finset.univ fun i _ => (hX_int i).const_mul _
    refine hdom_int.mono' hprod_meas (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    simpa using h1 ω
  refine ⟨hint_prod, ?_⟩
  have hbound_eps : ∀ ε : ℝ, 0 < ε → |∫ ω, (∏ i : Fin j, X i ω) ∂μ| ≤ ∏ i : Fin j, (B i + ε) := by
    intro ε hε
    let b : Fin j → ℝ := fun i => B i + ε
    have hb_pos : ∀ i, 0 < b i := fun i => by linarith [hB_nn i]
    have hdom_int : MeasureTheory.Integrable
        (fun ω => (∏ i : Fin j, b i) * ∑ i : Fin j, (1 / (j : ℝ)) * (|X i ω| ^ j / b i ^ j)) μ :=
      (MeasureTheory.integrable_finsetSum Finset.univ fun i _ =>
        ((hX_int i).div_const (b i ^ j)).const_mul _).const_mul _
    have hle1 : |∫ ω, (∏ i : Fin j, X i ω) ∂μ| ≤ ∫ ω, (∏ i : Fin j, |X i ω|) ∂μ := by
      calc |∫ ω, (∏ i : Fin j, X i ω) ∂μ|
          = ‖∫ ω, (∏ i : Fin j, X i ω) ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ ω, ‖∏ i : Fin j, X i ω‖ ∂μ := MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ ω, (∏ i : Fin j, |X i ω|) ∂μ := by
              refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
              dsimp only; rw [Real.norm_eq_abs, Finset.abs_prod]
    have hint_abs : MeasureTheory.Integrable (fun ω => ∏ i : Fin j, |X i ω|) μ := by
      have h := hint_prod.norm
      refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only; rw [Real.norm_eq_abs, Finset.abs_prod]
    have hle2 := MeasureTheory.integral_mono hint_abs hdom_int (hamgm b hb_pos)
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
        ((hX_int i).div_const (b i ^ j)).const_mul _] at hle2
    have hterm_le : ∀ i : Fin j,
        (∫ ω, (1 / (j : ℝ)) * (|X i ω| ^ j / b i ^ j) ∂μ) ≤ 1 / (j : ℝ) := by
      intro i
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_div]
      have hI_nn : 0 ≤ ∫ ω, |X i ω| ^ j ∂μ :=
        MeasureTheory.integral_nonneg fun ω => pow_nonneg (abs_nonneg _) j
      have hI_le : (∫ ω, |X i ω| ^ j ∂μ) ≤ b i ^ j := by
        have h1 : ((∫ ω, |X i ω| ^ j ∂μ) ^ (1 / (j : ℝ))) ^ (j : ℝ) = ∫ ω, |X i ω| ^ j ∂μ := by
          rw [← Real.rpow_mul hI_nn, one_div_mul_cancel hj_pos.ne', Real.rpow_one]
        rw [← h1, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _)
          (le_trans (hX_bd i) (by linarith)) hj_pos.le
      have hdiv_le : (∫ ω, |X i ω| ^ j ∂μ) / b i ^ j ≤ 1 :=
        (div_le_one (pow_pos (hb_pos i) j)).mpr hI_le
      calc (1 / (j : ℝ)) * ((∫ ω, |X i ω| ^ j ∂μ) / b i ^ j)
          ≤ (1 / (j : ℝ)) * 1 := mul_le_mul_of_nonneg_left hdiv_le (div_nonneg zero_le_one hj_pos.le)
        _ = 1 / (j : ℝ) := mul_one _
    have hsum_le : (∑ i : Fin j, ∫ ω, (1 / (j : ℝ)) * (|X i ω| ^ j / b i ^ j) ∂μ) ≤ 1 := by
      calc (∑ i : Fin j, ∫ ω, (1 / (j : ℝ)) * (|X i ω| ^ j / b i ^ j) ∂μ)
          ≤ ∑ _i : Fin j, (1 / (j : ℝ)) := Finset.sum_le_sum fun i _ => hterm_le i
        _ = 1 := by simp [hj_pos.ne']
    have hpb_nn : 0 ≤ ∏ i : Fin j, b i := Finset.prod_nonneg fun i _ => (hb_pos i).le
    calc |∫ ω, (∏ i : Fin j, X i ω) ∂μ|
        ≤ (∏ i : Fin j, b i) * ∑ i : Fin j, ∫ ω, (1 / (j : ℝ)) * (|X i ω| ^ j / b i ^ j) ∂μ :=
          le_trans hle1 hle2
      _ ≤ (∏ i : Fin j, b i) * 1 := mul_le_mul_of_nonneg_left hsum_le hpb_nn
      _ = ∏ i : Fin j, (B i + ε) := mul_one _
  have hcont : Continuous (fun ε : ℝ => ∏ i : Fin j, (B i + ε)) :=
    continuous_finsetProd Finset.univ fun i _ => continuous_const.add continuous_id
  have htend : Filter.Tendsto (fun n : ℕ => ∏ i : Fin j, (B i + (1 : ℝ) / ((n : ℝ) + 1)))
      Filter.atTop (nhds (∏ i : Fin j, (B i + 0))) :=
    hcont.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [add_zero] at htend
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n =>
    hbound_eps (1 / ((n : ℝ) + 1)) (by positivity))

private lemma subgaussian_lq_aux {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (σ m : ℝ) (hσ : 0 < σ)
    (hY_meas : MeasureTheory.AEStronglyMeasurable Y μ)
    (hmgf : ∀ t : ℝ, MeasureTheory.Integrable (fun ω => Real.exp (t * Y ω)) μ ∧
      (∫ ω, Real.exp (t * Y ω) ∂μ) ≤ Real.exp ((1 / 2 : ℝ) * σ ^ 2 * t ^ 2))
    (q : ℝ) (hq : 1 ≤ q) :
    MeasureTheory.Integrable (fun ω => |Y ω| ^ q) μ ∧
    (∫ ω, |Y ω| ^ q ∂μ) ^ (1 / q) ≤ 2 * σ * Real.sqrt q ∧
    MeasureTheory.Integrable (fun ω => |Y ω + m| ^ q) μ ∧
    (∫ ω, |Y ω + m| ^ q ∂μ) ^ (1 / q) ≤ |m| + 2 * σ * Real.sqrt q := by
  have hq0 : 0 < q := by linarith
  set t : ℝ := Real.sqrt q / σ
  have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hq0) hσ
  have hqt : q / t = σ * Real.sqrt q := by
    dsimp [t]
    have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
    have hrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
    field_simp [hσ.ne', hrt_ne]; linarith
  have hpt : ∀ y : ℝ, |y| ^ q ≤
      (q / t) ^ q * Real.exp (-q) * (Real.exp (t * y) + Real.exp (-t * y)) := by
    intro y
    set u : ℝ := t * |y| / q
    have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg ht_pos.le (abs_nonneg y)) hq0.le
    have hu_le : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    have hpow : u ^ q ≤ Real.exp (t * |y| - q) := by
      calc u ^ q ≤ (Real.exp (u - 1)) ^ q := Real.rpow_le_rpow hu_nn hu_le hq0.le
        _ = Real.exp ((u - 1) * q) := (Real.exp_mul (u - 1) q).symm
        _ = Real.exp (t * |y| - q) := by
              congr 1; dsimp [u]; field_simp [hq0.ne']
    have habs_exp : Real.exp (t * |y|) ≤ Real.exp (t * y) + Real.exp (-t * y) := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-t * y)]
      · rw [abs_of_nonpos hy, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * y)]
    have hu_fac : u ^ q = (t / q) ^ q * |y| ^ q := by
      have hrew : u = (t / q) * |y| := by dsimp [u]; ring
      rw [hrew, Real.mul_rpow (div_nonneg ht_pos.le hq0.le) (abs_nonneg y)]
    have hinv : (q / t) ^ q * (t / q) ^ q = 1 := by
      rw [← Real.mul_rpow (div_nonneg hq0.le ht_pos.le) (div_nonneg ht_pos.le hq0.le)]
      have h1 : (q / t) * (t / q) = 1 := by field_simp [hq0.ne', ht_pos.ne']
      rw [h1, Real.one_rpow]
    have h1 : (t / q) ^ q * |y| ^ q ≤ Real.exp (-q) * (Real.exp (t * y) + Real.exp (-t * y)) := by
      calc (t / q) ^ q * |y| ^ q
          = u ^ q := hu_fac.symm
        _ ≤ Real.exp (t * |y| - q) := hpow
        _ = Real.exp (-q) * Real.exp (t * |y|) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-q) * (Real.exp (t * y) + Real.exp (-t * y)) :=
            mul_le_mul_of_nonneg_left habs_exp (Real.exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (div_nonneg hq0.le ht_pos.le) q)
    calc |y| ^ q = ((q / t) ^ q * (t / q) ^ q) * |y| ^ q := by rw [hinv, one_mul]
      _ = (q / t) ^ q * ((t / q) ^ q * |y| ^ q) := by ring
      _ ≤ (q / t) ^ q * (Real.exp (-q) * (Real.exp (t * y) + Real.exp (-t * y))) := h2
      _ = (q / t) ^ q * Real.exp (-q) * (Real.exp (t * y) + Real.exp (-t * y)) := by ring
  have hmeas_Yq : MeasureTheory.AEStronglyMeasurable (fun ω => |Y ω| ^ q) μ :=
    (Real.continuous_rpow_const hq0.le).comp_aestronglyMeasurable hY_meas.norm
  have hdom_int : MeasureTheory.Integrable
      (fun ω => (q / t) ^ q * Real.exp (-q) * (Real.exp (t * Y ω) + Real.exp (-t * Y ω))) μ :=
    ((hmgf t).1.add (by simpa only [neg_mul] using (hmgf (-t)).1)).const_mul _
  have hint_Yq : MeasureTheory.Integrable (fun ω => |Y ω| ^ q) μ :=
    hdom_int.mono' hmeas_Yq (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hpt (Y ω))
  have hI_le := MeasureTheory.integral_mono hint_Yq hdom_int (fun ω => hpt (Y ω))
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (hmgf t).1 (by simpa only [neg_mul] using (hmgf (-t)).1)] at hI_le
  have hmgf_neg : (∫ ω, Real.exp (-t * Y ω) ∂μ) ≤ Real.exp ((1 / 2 : ℝ) * σ ^ 2 * t ^ 2) := by
    have h := (hmgf (-t)).2
    simpa only [neg_mul, neg_sq] using h
  have hhalf_eq : (1 / 2 : ℝ) * σ ^ 2 * t ^ 2 = q / 2 := by
    dsimp [t]
    rw [div_pow, Real.sq_sqrt hq0.le]
    field_simp [hσ.ne']
  have hexp_le1 : Real.exp (-q) * Real.exp (q / 2) ≤ 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq
  have hI_bd : (∫ ω, |Y ω| ^ q ∂μ) ≤ (2 * σ * Real.sqrt q) ^ q := by
    calc (∫ ω, |Y ω| ^ q ∂μ)
        ≤ (q / t) ^ q * Real.exp (-q) *
            (Real.exp ((1 / 2 : ℝ) * σ ^ 2 * t ^ 2) + Real.exp ((1 / 2 : ℝ) * σ ^ 2 * t ^ 2)) :=
          le_trans hI_le (mul_le_mul_of_nonneg_left (add_le_add (hmgf t).2 hmgf_neg)
            (mul_nonneg (Real.rpow_nonneg (div_nonneg hq0.le ht_pos.le) q) (Real.exp_pos _).le))
      _ = 2 * (σ * Real.sqrt q) ^ q * (Real.exp (-q) * Real.exp (q / 2)) := by
          rw [hqt, hhalf_eq]; ring
      _ ≤ 2 * (σ * Real.sqrt q) ^ q * 1 :=
          mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      _ = 2 * (σ * Real.sqrt q) ^ q := mul_one _
      _ ≤ (2 : ℝ) ^ q * (σ * Real.sqrt q) ^ q :=
          mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg (by positivity) q)
      _ = (2 * σ * Real.sqrt q) ^ q := by
          rw [← Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
  have hI_nn : 0 ≤ ∫ ω, |Y ω| ^ q ∂μ :=
    MeasureTheory.integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hLq_Y : (∫ ω, |Y ω| ^ q ∂μ) ^ (1 / q) ≤ 2 * σ * Real.sqrt q := by
    calc (∫ ω, |Y ω| ^ q ∂μ) ^ (1 / q)
        ≤ ((2 * σ * Real.sqrt q) ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow hI_nn hI_bd (div_nonneg zero_le_one hq0.le)
      _ = 2 * σ * Real.sqrt q := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hconst_int : MeasureTheory.Integrable (fun _ : Ω => |m| ^ q) μ :=
    MeasureTheory.integrable_const (|m| ^ q)
  have htri := lq_triangle_inequality μ q hq Y (fun _ => m) hY_meas
    MeasureTheory.aestronglyMeasurable_const hint_Yq hconst_int
  have hconst_norm : (∫ _ : Ω, |m| ^ q ∂μ) ^ (1 / q) = |m| := by
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
      ← Real.rpow_mul (abs_nonneg m), mul_one_div_cancel hq0.ne', Real.rpow_one]
  refine ⟨hint_Yq, hLq_Y, htri.1, ?_⟩
  rw [hconst_norm] at htri
  linarith [htri.2]

private lemma subgaussian_lq_nonneg_aux {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (σ m : ℝ) (hσ : 0 ≤ σ)
    (hY_meas : MeasureTheory.AEStronglyMeasurable Y μ)
    (hmgf : ∀ t : ℝ, MeasureTheory.Integrable (fun ω => Real.exp (t * Y ω)) μ ∧
      (∫ ω, Real.exp (t * Y ω) ∂μ) ≤ Real.exp ((1 / 2 : ℝ) * σ ^ 2 * t ^ 2))
    (q : ℝ) (hq : 1 ≤ q) :
    MeasureTheory.Integrable (fun ω => |Y ω| ^ q) μ ∧
    (∫ ω, |Y ω| ^ q ∂μ) ^ (1 / q) ≤ 2 * σ * Real.sqrt q ∧
    MeasureTheory.Integrable (fun ω => |Y ω + m| ^ q) μ ∧
    (∫ ω, |Y ω + m| ^ q ∂μ) ^ (1 / q) ≤ |m| + 2 * σ * Real.sqrt q := by
  rcases lt_or_eq_of_le hσ with hσ_pos | rfl
  · exact subgaussian_lq_aux μ Y σ m hσ_pos hY_meas hmgf q hq
  · have hmgf_eps : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ,
        MeasureTheory.Integrable (fun ω => Real.exp (t * Y ω)) μ ∧
        (∫ ω, Real.exp (t * Y ω) ∂μ) ≤ Real.exp ((1 / 2 : ℝ) * ε ^ 2 * t ^ 2) := by
      intro ε _ t
      refine ⟨(hmgf t).1, le_trans (hmgf t).2 (Real.exp_le_exp.mpr (by simp; positivity))⟩
    have h1 := subgaussian_lq_aux μ Y 1 m zero_lt_one hY_meas (hmgf_eps 1 zero_lt_one) q hq
    have hY_le0 : (∫ ω, |Y ω| ^ q ∂μ) ^ (1 / q) ≤ 0 := by
      by_contra hpos; push Not at hpos
      set ε := ((∫ ω, |Y ω| ^ q ∂μ) ^ (1 / q)) / (4 * Real.sqrt q) with hε_def
      have hq0 : 0 < q := by linarith
      have hε_pos : 0 < ε := div_pos hpos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hq0))
      have hbd := (subgaussian_lq_aux μ Y ε m hε_pos hY_meas (hmgf_eps ε hε_pos) q hq).2.1
      have hrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
      have hcalc : 2 * ε * Real.sqrt q = (∫ ω, |Y ω| ^ q ∂μ) ^ (1 / q) / 2 := by
        rw [hε_def]; field_simp [hrt_ne]; ring
      linarith
    have hYm_le : (∫ ω, |Y ω + m| ^ q ∂μ) ^ (1 / q) ≤ |m| := by
      by_contra hgt; push Not at hgt
      set ε := ((∫ ω, |Y ω + m| ^ q ∂μ) ^ (1 / q) - |m|) / (4 * Real.sqrt q) with hε_def
      have hq0 : 0 < q := by linarith
      have hε_pos : 0 < ε := div_pos (by linarith) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hq0))
      have hbd := (subgaussian_lq_aux μ Y ε m hε_pos hY_meas (hmgf_eps ε hε_pos) q hq).2.2.2
      have hrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
      have hcalc : 2 * ε * Real.sqrt q = ((∫ ω, |Y ω + m| ^ q ∂μ) ^ (1 / q) - |m|) / 2 := by
        rw [hε_def]; field_simp [hrt_ne]; ring
      linarith
    exact ⟨h1.1, by simpa using hY_le0, h1.2.2.1, by simpa using hYm_le⟩

/-- Section 5.1 Eq. (5.1) (`P908–931`) sub-Gaussian MGF-to-`L^q` bound & `j`-fold Hölder
derivation of `schwinger_holder_bound` (for all `j : ℕ`, including `j = 0`, and all `σ ≥ 0`,
including `σ = 0` / `p_i = 0`):
1. On any probability space `(Ω, μ)`, if centered `Y` satisfies `E[exp(t Y)] ≤ exp((1/2) σ² t²)`
 for all `t : ℝ` (`0 ≤ σ`), then for every real `q ≥ 1` and any shift `m ∈ ℝ`,
 `(E[|Y|^q])^{1/q} ≤ 2 σ √q` and `(E[|Y + m|^q])^{1/q} ≤ |m| + 2 σ √q`.
2. Combining Eq. (5.1) with exact `j`-fold Hölder derives `schwinger_holder_bound` for every
 `j : ℕ` (including `j = 0`): if each `X_i = Y_i + m_i` has `|m_i| ≤ C p_i` and sub-Gaussian
 scale `0 ≤ σ_i ≤ C p_i`, then `|E[∏_{i : Fin j} X_i]| ≤ (3 C √(j + 1))^j ∏_i p_i`. -/
theorem sec5_subgaussian_lq_and_holder_schwinger_proof :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
       [MeasureTheory.IsProbabilityMeasure μ]
       (Y : Ω → ℝ) (σ m : ℝ), 0 ≤ σ →
       MeasureTheory.AEStronglyMeasurable Y μ →
       (∀ t : ℝ, MeasureTheory.Integrable (fun ω => Real.exp (t * Y ω)) μ ∧
         (∫ ω, Real.exp (t * Y ω) ∂μ) ≤ Real.exp ((1 / 2 : ℝ) * σ ^ 2 * t ^ 2)) →
       ∀ q : ℝ, 1 ≤ q →
         MeasureTheory.Integrable (fun ω => |Y ω| ^ q) μ ∧
         (∫ ω, |Y ω| ^ q ∂μ) ^ (1 / q) ≤ 2 * σ * Real.sqrt q ∧
         MeasureTheory.Integrable (fun ω => |Y ω + m| ^ q) μ ∧
         (∫ ω, |Y ω + m| ^ q ∂μ) ^ (1 / q) ≤ |m| + 2 * σ * Real.sqrt q) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
       [MeasureTheory.IsProbabilityMeasure μ]
       (j : ℕ) (Y : Fin j → Ω → ℝ) (m σ p : Fin j → ℝ) (C : ℝ),
       0 ≤ C → (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ σ i) →
       (∀ i, |m i| ≤ C * p i) → (∀ i, σ i ≤ C * p i) →
       (∀ i, MeasureTheory.AEStronglyMeasurable (Y i) μ) →
       (∀ i t, MeasureTheory.Integrable (fun ω => Real.exp (t * Y i ω)) μ ∧
         (∫ ω, Real.exp (t * Y i ω) ∂μ) ≤ Real.exp ((1 / 2 : ℝ) * (σ i) ^ 2 * t ^ 2)) →
       MeasureTheory.Integrable (fun ω => ∏ i : Fin j, (Y i ω + m i)) μ ∧
       |∫ ω, (∏ i : Fin j, (Y i ω + m i)) ∂μ| ≤
         (3 * C * Real.sqrt ((j : ℝ) + 1)) ^ j * ∏ i : Fin j, p i) := by
  refine ⟨fun μ _ Y σ m hσ hY hmgf q hq => subgaussian_lq_nonneg_aux μ Y σ m hσ hY hmgf q hq, ?_⟩
  intro Ω _ μ _ j Y m σ p C hC hp hσ hm_bd hσ_bd hY_meas hmgf
  by_cases hj0 : j = 0
  · subst hj0
    simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  · have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hindiv : ∀ i : Fin j,
        MeasureTheory.Integrable (fun ω => |Y i ω + m i| ^ j) μ ∧
        (∫ ω, |Y i ω + m i| ^ j ∂μ) ^ (1 / (j : ℝ)) ≤ 3 * C * Real.sqrt ((j : ℝ) + 1) * p i := by
      intro i
      have h1 := subgaussian_lq_nonneg_aux μ (Y i) (σ i) (m i) (hσ i) (hY_meas i) (hmgf i) (j : ℝ) hj1
      have hpow_eq : (fun ω => |Y i ω + m i| ^ (j : ℝ)) = fun ω => |Y i ω + m i| ^ j := by
        funext ω; exact Real.rpow_natCast _ j
      rw [hpow_eq] at h1
      refine ⟨h1.2.2.1, ?_⟩
      have hrt_le : Real.sqrt (j : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      have h1_le : (1 : ℝ) ≤ Real.sqrt ((j : ℝ) + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((j : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      calc (∫ ω, |Y i ω + m i| ^ j ∂μ) ^ (1 / (j : ℝ))
          ≤ |m i| + 2 * σ i * Real.sqrt (j : ℝ) := h1.2.2.2
        _ ≤ C * p i + 2 * (C * p i) * Real.sqrt ((j : ℝ) + 1) := by
            have h2 : σ i * Real.sqrt (j : ℝ) ≤ (C * p i) * Real.sqrt ((j : ℝ) + 1) :=
              mul_le_mul (hσ_bd i) hrt_le (Real.sqrt_nonneg _) (mul_nonneg hC (hp i))
            linarith [hm_bd i]
        _ ≤ C * p i * Real.sqrt ((j : ℝ) + 1) + 2 * (C * p i) * Real.sqrt ((j : ℝ) + 1) := by
            have hnn : 0 ≤ C * p i := mul_nonneg hC (hp i)
            nlinarith
        _ = 3 * C * Real.sqrt ((j : ℝ) + 1) * p i := by ring
    have hhold := holder_j_fold μ hj (fun i ω => Y i ω + m i)
      (fun i => 3 * C * Real.sqrt ((j : ℝ) + 1) * p i)
      (fun i => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (Real.sqrt_nonneg _)) (hp i))
      (fun i => (hY_meas i).add MeasureTheory.aestronglyMeasurable_const)
      (fun i => (hindiv i).1) (fun i => (hindiv i).2)
    refine ⟨hhold.1, ?_⟩
    calc |∫ ω, (∏ i : Fin j, (Y i ω + m i)) ∂μ|
        ≤ ∏ i : Fin j, (3 * C * Real.sqrt ((j : ℝ) + 1) * p i) := hhold.2
      _ = (3 * C * Real.sqrt ((j : ℝ) + 1)) ^ j * ∏ i : Fin j, p i := by
          rw [Finset.prod_mul_distrib]; simp

/-! ### Theorem 6: Section 5.1 Coincident-Slab Removal (`P997–1013`) -/

private lemma card_lt_pairs_fin (j : ℕ) :
    (Finset.univ.filter (fun p : Fin j × Fin j => p.1 < p.2)).card = Nat.choose j 2 := by
  let e : {p : Fin j × Fin j // p.1 < p.2} → Finset.powersetCard 2 (Finset.univ : Finset (Fin j)) :=
    fun p => ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.2)⟩⟩
  have he_inj : Function.Injective e := by
    intro ⟨⟨a1, b1⟩, h1⟩ ⟨⟨a2, b2⟩, h2⟩ heq
    have hset : ({a1, b1} : Finset (Fin j)) = {a2, b2} := congrArg Subtype.val heq
    have ha1 : a1 ∈ ({a2, b2} : Finset (Fin j)) := hset ▸ Finset.mem_insert_self a1 {b1}
    have hb1 : b1 ∈ ({a2, b2} : Finset (Fin j)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 hb1
    rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
    · exact absurd rfl (ne_of_lt h1)
    · rfl
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd rfl (ne_of_lt h1)
  have he_surj : Function.Surjective e := by
    rintro ⟨s, hs⟩
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨⟨(a, b), h⟩, Subtype.ext rfl⟩
    · exact ⟨⟨(b, a), h⟩, Subtype.ext (by ext x; simp [e]; tauto)⟩
  have hcard : Fintype.card {p : Fin j × Fin j // p.1 < p.2} =
      Fintype.card (Finset.powersetCard 2 (Finset.univ : Finset (Fin j))) :=
    Fintype.card_of_bijective ⟨he_inj, he_surj⟩
  rw [Fintype.card_subtype, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at hcard
  exact hcard

private lemma card_pair_close_tuples (j M r : ℕ) (u v : Fin j) (huv : u ≠ v) :
    (Finset.univ.filter (fun α : Fin j → Fin M =>
      |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)| ≤ (r : ℤ))).card ≤
      (2 * r + 1) * M ^ (j - 1) := by
  by_cases hM : M = 0
  · subst hM
    have h0 : (Finset.univ.filter (fun α : Fin j → Fin 0 =>
        |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)| ≤ (r : ℤ))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro α _; exact Fin.elim0 (α u)
    omega
  · -- Partition tuples by `(α|_{Fin j \ {v}})` and offset `α v - α u ∈ [-r, r]`
    let S := Finset.univ.filter (fun α : Fin j → Fin M =>
      |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)| ≤ (r : ℤ))
    let T := Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ
      (Finset.univ : Finset ({k : Fin j // k ≠ v} → Fin M))
    let f : (Fin j → Fin M) → ℤ × ({k : Fin j // k ≠ v} → Fin M) :=
      fun α => (((α v : ℕ) : ℤ) - ((α u : ℕ) : ℤ), fun k => α k.1)
    have hmaps : ∀ α ∈ S, f α ∈ T := by
      intro α hα
      have hbd := (Finset.mem_filter.mp hα).2
      rw [Finset.mem_product]
      refine ⟨Finset.mem_Icc.mpr ?_, Finset.mem_univ _⟩
      dsimp [f]
      rw [abs_le] at hbd
      omega
    have hinj : Set.InjOn f S := by
      intro α₁ _ α₂ _ heq
      have h1 : ((α₁ v : ℕ) : ℤ) - ((α₁ u : ℕ) : ℤ) = ((α₂ v : ℕ) : ℤ) - ((α₂ u : ℕ) : ℤ) :=
        congrArg Prod.fst heq
      have h2 : (fun k : {k : Fin j // k ≠ v} => α₁ k.1) = fun k => α₂ k.1 :=
        congrArg Prod.snd heq
      funext k
      by_cases hk : k = v
      · rw [hk]
        have hu_eq : α₁ u = α₂ u := congrFun h2 ⟨u, huv⟩
        have hv_val : (α₁ v : ℕ) = (α₂ v : ℕ) := by
          have hu_val : (α₁ u : ℕ) = (α₂ u : ℕ) := congrArg Fin.val hu_eq
          omega
        exact Fin.ext hv_val
      · exact congrFun h2 ⟨k, hk⟩
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    have hcardT : T.card = (2 * r + 1) * M ^ (j - 1) := by
      dsimp [T]
      rw [Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      have hsub : Fintype.card {k : Fin j // k ≠ v} = j - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have h1 : Fintype.card {k : Fin j // k = v} = 1 := Fintype.card_unique
        omega
      rw [hsub]
      congr 1
      omega
    exact le_trans hle (le_of_eq hcardT)

/-- Section 5.1 (`P997–1013`) coincident-time slab removal:
1. **Combinatorial coincident-tuple count (`O_j(δ^{1-j})`):** among all `M^j` slab tuples
 `α : Fin j → Fin M` (`j ≥ 2`), at most `Nat.choose j 2 * (2 r + 1) * M^{j - 1}` have a pair
 `u ≠ v` within slab distance `≤ r`.
2. **Pointwise 2D spatial-kernel dominance:** for `Δ > 0` and `xs ≠ ys`,
 `|x - y|^{-2Δ} ≤ |x_⊥ - y_⊥|^{-2Δ}` (2D spatial integrability for `0 < Δ < 1` and null-diagonal
 removal are not part of this theorem).
3. **`L²` norm of coincident-slab sum (`O_j(δ)`) & strict ordering of remaining terms:** taking the
 per-slab `L^{2j}` bound `‖X u a‖_{L^{2j}(μ)} ≤ C_j * δ` and `M * δ ≤ T_0` as hypotheses, the sum
 over all coincident tuples has `L²` norm `≤ C(j, 2) * (2 r + 1) * T_0^{j - 1} * C_j^j * δ`,
 while every non-coincident tuple admits a unique permutation `σ ∈ S_j` making `α ∘ σ` strictly
 increasing. -/
theorem sec5_coincident_slab_removal_proof :
    (∀ (j M r : ℕ), 2 ≤ j →
      (Finset.univ.filter (fun α : Fin j → Fin M =>
        ∃ u v : Fin j, u ≠ v ∧ |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)| ≤ (r : ℤ))).card ≤
        Nat.choose j 2 * (2 * r + 1) * M ^ (j - 1)) ∧
    (∀ (xt yt : ℝ) (xs ys : ℝ × ℝ) (Δ : ℝ), 0 < Δ → xs ≠ ys →
      ((xt - yt) ^ 2 + (xs.1 - ys.1) ^ 2 + (xs.2 - ys.2) ^ 2) ^ (-Δ) ≤
        ((xs.1 - ys.1) ^ 2 + (xs.2 - ys.2) ^ 2) ^ (-Δ)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
       (j M r : ℕ), 2 ≤ j →
       ∀ (X : Fin j → Fin M → Ω → ℝ) (C_j δ T_0 : ℝ),
       0 ≤ C_j → 0 ≤ δ → (M : ℝ) * δ ≤ T_0 →
       (∀ u a, MeasureTheory.AEStronglyMeasurable (X u a) μ) →
       (∀ u a, MeasureTheory.Integrable (fun ω => |X u a ω| ^ (2 * j)) μ) →
       (∀ u a, (∫ ω, |X u a ω| ^ (2 * j) ∂μ) ^ (1 / ((2 * j : ℕ) : ℝ)) ≤ C_j * δ) →
       let Coinc := Finset.univ.filter (fun α : Fin j → Fin M =>
         ∃ u v : Fin j, u ≠ v ∧ |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)| ≤ (r : ℤ))
       (MeasureTheory.Integrable (fun ω => |∑ α ∈ Coinc, ∏ u : Fin j, X u (α u) ω| ^ (2 : ℝ)) μ ∧
         (∫ ω, |∑ α ∈ Coinc, ∏ u : Fin j, X u (α u) ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤
           (Nat.choose j 2 : ℝ) * (2 * (r : ℝ) + 1) * T_0 ^ (j - 1) * C_j ^ j * δ) ∧
       (∀ α : Fin j → Fin M, α ∉ Coinc →
         ∃! σ : Equiv.Perm (Fin j), StrictMono (α ∘ σ))) := by
  have hcount : ∀ (j M r : ℕ), 2 ≤ j →
      (Finset.univ.filter (fun α : Fin j → Fin M =>
        ∃ u v : Fin j, u ≠ v ∧ |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)| ≤ (r : ℤ))).card ≤
        Nat.choose j 2 * (2 * r + 1) * M ^ (j - 1) := by
    intro j M r _
    let pairs := Finset.univ.filter (fun p : Fin j × Fin j => p.1 < p.2)
    let fiber : Fin j × Fin j → Finset (Fin j → Fin M) := fun p =>
      Finset.univ.filter (fun α : Fin j → Fin M =>
        |((α p.1 : ℕ) : ℤ) - ((α p.2 : ℕ) : ℤ)| ≤ (r : ℤ))
    have hsub : Finset.univ.filter (fun α : Fin j → Fin M =>
        ∃ u v : Fin j, u ≠ v ∧ |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)| ≤ (r : ℤ)) ⊆
        pairs.biUnion fiber := by
      intro α hα
      obtain ⟨u, v, huv, hbd⟩ := (Finset.mem_filter.mp hα).2
      rw [Finset.mem_biUnion]
      rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbd⟩⟩
      · refine ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rwa [abs_sub_comm]
    calc (Finset.univ.filter (fun α : Fin j → Fin M =>
            ∃ u v : Fin j, u ≠ v ∧ |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)| ≤ (r : ℤ))).card
        ≤ (pairs.biUnion fiber).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ pairs, (fiber p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, (2 * r + 1) * M ^ (j - 1) :=
          Finset.sum_le_sum fun p hp =>
            card_pair_close_tuples j M r p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
      _ = pairs.card * ((2 * r + 1) * M ^ (j - 1)) := by simp
      _ = Nat.choose j 2 * (2 * r + 1) * M ^ (j - 1) := by rw [card_lt_pairs_fin j]; ring
  have hkernel : ∀ (xt yt : ℝ) (xs ys : ℝ × ℝ) (Δ : ℝ), 0 < Δ → xs ≠ ys →
      ((xt - yt) ^ 2 + (xs.1 - ys.1) ^ 2 + (xs.2 - ys.2) ^ 2) ^ (-Δ) ≤
        ((xs.1 - ys.1) ^ 2 + (xs.2 - ys.2) ^ 2) ^ (-Δ) := by
    intro xt yt xs ys Δ hΔ hne
    have h2d_pos : 0 < (xs.1 - ys.1) ^ 2 + (xs.2 - ys.2) ^ 2 := by
      by_contra hle; push Not at hle
      have h1 : xs.1 - ys.1 = 0 := by nlinarith [sq_nonneg (xs.1 - ys.1), sq_nonneg (xs.2 - ys.2)]
      have h2 : xs.2 - ys.2 = 0 := by nlinarith [sq_nonneg (xs.1 - ys.1), sq_nonneg (xs.2 - ys.2)]
      exact hne (Prod.ext (by linarith) (by linarith))
    have hle : (xs.1 - ys.1) ^ 2 + (xs.2 - ys.2) ^ 2 ≤
        (xt - yt) ^ 2 + (xs.1 - ys.1) ^ 2 + (xs.2 - ys.2) ^ 2 := by
      nlinarith [sq_nonneg (xt - yt)]
    exact Real.rpow_le_rpow_of_nonpos h2d_pos hle (by linarith)
  refine ⟨hcount, hkernel, ?_⟩
  intro Ω _ μ j M r hj X C_j δ T_0 hCj hδ hMT hX_meas hX_int hX_bd Coinc
  have hj1 : 1 ≤ j := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT0_nn : 0 ≤ T_0 := le_trans (mul_nonneg (Nat.cast_nonneg M) hδ) hMT
  -- For each tuple α, bound the L² norm of `P α ω = ∏ u, X u (α u) ω` by `(C_j * δ) ^ j`
  have hterm_L2 : ∀ α : Fin j → Fin M,
      MeasureTheory.Integrable (fun ω => |∏ u : Fin j, X u (α u) ω| ^ (2 : ℝ)) μ ∧
      (∫ ω, |∏ u : Fin j, X u (α u) ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ (C_j * δ) ^ j := by
    intro α
    let Y : Fin j → Ω → ℝ := fun u ω => (X u (α u) ω) ^ 2
    have hY_pow : ∀ u : Fin j, ∀ ω : Ω, |Y u ω| ^ j = |X u (α u) ω| ^ (2 * j) := fun u ω => by
      dsimp [Y]; rw [abs_pow, pow_mul]
    have hY_bd : ∀ u : Fin j, (∫ ω, |Y u ω| ^ j ∂μ) ^ (1 / (j : ℝ)) ≤ (C_j * δ) ^ 2 := by
      intro u
      simp_rw [hY_pow u]
      have hI_nn : 0 ≤ ∫ ω, |X u (α u) ω| ^ (2 * j) ∂μ :=
        MeasureTheory.integral_nonneg fun ω => pow_nonneg (abs_nonneg _) _
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hI_nn _) (hX_bd u (α u)) 2
      have hrew : ((∫ ω, |X u (α u) ω| ^ (2 * j) ∂μ) ^ (1 / ((2 * j : ℕ) : ℝ))) ^ 2 =
          (∫ ω, |X u (α u) ω| ^ (2 * j) ∂μ) ^ (1 / (j : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hI_nn]
        congr 1; push_cast; field_simp [hj_pos.ne']
      rwa [hrew] at hsq
    have hhold := holder_j_fold μ hj1 Y (fun _ => (C_j * δ) ^ 2)
      (fun _ => sq_nonneg _)
      (fun u => (hX_meas u (α u)).pow 2)
      (fun u => by simpa only [hY_pow u] using hX_int u (α u))
      hY_bd
    have hprod_eq : (fun ω => ∏ u : Fin j, Y u ω) =
        fun ω => |∏ u : Fin j, X u (α u) ω| ^ (2 : ℝ) := by
      funext ω
      dsimp [Y]
      rw [Real.rpow_two, sq_abs, Finset.prod_pow]
    rw [hprod_eq] at hhold
    refine ⟨hhold.1, ?_⟩
    have hI_nn : 0 ≤ ∫ ω, |∏ u : Fin j, X u (α u) ω| ^ (2 : ℝ) ∂μ :=
      MeasureTheory.integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
    have hI_le : (∫ ω, |∏ u : Fin j, X u (α u) ω| ^ (2 : ℝ) ∂μ) ≤ ((C_j * δ) ^ j) ^ 2 := by
      have h1 := hhold.2
      rw [abs_of_nonneg hI_nn] at h1
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2 j] using h1
    calc (∫ ω, |∏ u : Fin j, X u (α u) ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
        ≤ (((C_j * δ) ^ j) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          simpa only [Real.rpow_two] using
            Real.rpow_le_rpow hI_nn hI_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      _ = (C_j * δ) ^ j := by
          rw [← Real.rpow_mul (pow_nonneg (mul_nonneg hCj hδ) j)]; norm_num
  have hsum := lq_finset_sum_le μ (2 : ℝ) (by norm_num) Coinc
    (fun α ω => ∏ u : Fin j, X u (α u) ω)
    (fun α _ => Finset.aestronglyMeasurable_fun_prod Finset.univ fun u _ => hX_meas u (α u))
    (fun α _ => (hterm_L2 α).1)
  refine ⟨⟨hsum.1, ?_⟩, ?_⟩
  · calc (∫ ω, |∑ α ∈ Coinc, ∏ u : Fin j, X u (α u) ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
        ≤ ∑ α ∈ Coinc, (∫ ω, |∏ u : Fin j, X u (α u) ω| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hsum.2
      _ ≤ ∑ _α ∈ Coinc, (C_j * δ) ^ j := Finset.sum_le_sum fun α _ => (hterm_L2 α).2
      _ = (Coinc.card : ℝ) * (C_j * δ) ^ j := by simp
      _ ≤ ((Nat.choose j 2 * (2 * r + 1) * M ^ (j - 1) : ℕ) : ℝ) * (C_j * δ) ^ j :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcount j M r hj))
            (pow_nonneg (mul_nonneg hCj hδ) j)
      _ = (Nat.choose j 2 : ℝ) * (2 * (r : ℝ) + 1) * ((M : ℝ) * δ) ^ (j - 1) * C_j ^ j * δ := by
          push_cast
          rw [mul_pow, mul_pow]
          have hδ_pow : δ ^ j = δ ^ (j - 1) * δ := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
          rw [hδ_pow]; ring
      _ ≤ (Nat.choose j 2 : ℝ) * (2 * (r : ℝ) + 1) * T_0 ^ (j - 1) * C_j ^ j * δ := by
          have hpow : ((M : ℝ) * δ) ^ (j - 1) ≤ T_0 ^ (j - 1) :=
            pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg M) hδ) hMT (j - 1)
          have hcoeff : 0 ≤ (Nat.choose j 2 : ℝ) * (2 * (r : ℝ) + 1) := by positivity
          have htail : 0 ≤ C_j ^ j * δ := by positivity
          have h1 := mul_le_mul_of_nonneg_left hpow hcoeff
          have h2 := mul_le_mul_of_nonneg_right h1 htail
          linarith
  · -- Strict time-ordering of every non-coincident tuple α ∉ Coinc
    intro α hα
    have hinj : Function.Injective α := by
      intro u v huv
      by_contra hne
      apply hα
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, u, v, hne, ?_⟩
      rw [huv, sub_self, abs_zero]
      exact Int.natCast_nonneg r
    let S : Finset (Fin M) := Finset.univ.image α
    have hcardS : S.card = j := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let eS : Fin j ≃o S := (S.orderIsoOfFin hcardS)
    have hmem : ∀ u : Fin j, α u ∈ S := fun u => Finset.mem_image_of_mem α (Finset.mem_univ u)
    let f : Fin j → Fin j := fun u => eS.symm ⟨α u, hmem u⟩
    have hf_inj : Function.Injective f := by
      intro u v huv
      have h1 : (⟨α u, hmem u⟩ : S) = ⟨α v, hmem v⟩ := eS.symm.injective huv
      exact hinj (congrArg Subtype.val h1)
    let τ : Equiv.Perm (Fin j) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let σ : Equiv.Perm (Fin j) := τ.symm
    have hασ : ∀ k : Fin j, α (σ k) = (eS k).1 := by
      intro k
      have h1 : τ (σ k) = k := τ.apply_symm_apply k
      have h2 : eS.symm ⟨α (σ k), hmem (σ k)⟩ = k := h1
      have h3 := congrArg (fun x => (eS x).1) h2
      simpa using h3
    have hmono : StrictMono (α ∘ σ) := by
      intro a b hab
      change α (σ a) < α (σ b)
      rw [hασ a, hασ b]
      exact eS.strictMono hab
    refine ⟨σ, hmono, fun σ' hmono' => ?_⟩
    ext k
    -- Two strictly monotone functions Fin j → Fin M with the same image Finset S must coincide
    have himg : ∀ k : Fin j, (α ∘ σ') k = (α ∘ σ) k := by
      have heq_fn : (α ∘ σ') = (α ∘ σ) := by
        have hS1 : Finset.univ.image (α ∘ σ') = S := by
          ext y; simp [S]; constructor
          · rintro ⟨a, rfl⟩; exact ⟨σ' a, rfl⟩
          · rintro ⟨a, rfl⟩; exact ⟨σ'.symm a, by simp⟩
        have hS2 : Finset.univ.image (α ∘ σ) = S := by
          ext y; simp [S]; constructor
          · rintro ⟨a, rfl⟩; exact ⟨σ a, rfl⟩
          · rintro ⟨a, rfl⟩; exact ⟨σ.symm a, by simp⟩
        have hcard_lt : ∀ a : Fin j, (Finset.univ.filter (fun b : Fin j => b < a)).card = a.1 := by
          intro a
          let g : Fin a.1 → Fin j := fun x => ⟨x.1, lt_trans x.2 a.2⟩
          have hg_inj : Function.Injective g := fun x y h => Fin.ext (congrArg (Fin.val (n := j)) h)
          have hbi : Finset.univ.filter (fun b : Fin j => b < a) = Finset.univ.image g := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hlt; exact ⟨⟨b.1, hlt⟩, Fin.ext rfl⟩
            · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
          rw [hbi, Finset.card_image_of_injective Finset.univ hg_inj, Finset.card_univ, Fintype.card_fin]
        have h1 : ∀ a : Fin j, (Finset.univ.filter (fun b : Fin j => (α ∘ σ') b < (α ∘ σ') a)).card = a.1 := by
          intro a
          have hfilt : Finset.univ.filter (fun b : Fin j => (α ∘ σ') b < (α ∘ σ') a) =
              Finset.univ.filter (fun b : Fin j => b < a) := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hmono'.lt_iff_lt
          rw [hfilt]; exact hcard_lt a
        have h2 : ∀ a : Fin j, (Finset.univ.filter (fun b : Fin j => (α ∘ σ) b < (α ∘ σ) a)).card = a.1 := by
          intro a
          have hfilt : Finset.univ.filter (fun b : Fin j => (α ∘ σ) b < (α ∘ σ) a) =
              Finset.univ.filter (fun b : Fin j => b < a) := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hmono.lt_iff_lt
          rw [hfilt]; exact hcard_lt a
        funext a
        have hrank1 : (S.filter (fun y => y < (α ∘ σ') a)).card = a.1 := by
          rw [← hS1, Finset.filter_image,
            Finset.card_image_of_injective _ (hinj.comp σ'.injective)]
          exact h1 a
        have hrank2 : (S.filter (fun y => y < (α ∘ σ) a)).card = a.1 := by
          rw [← hS2, Finset.filter_image,
            Finset.card_image_of_injective _ (hinj.comp σ.injective)]
          exact h2 a
        rcases lt_trichotomy ((α ∘ σ') a) ((α ∘ σ) a) with hlt | heq | hgt
        · exfalso
          have hss : S.filter (fun y => y < (α ∘ σ') a) ⊂ S.filter (fun y => y < (α ∘ σ) a) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨(α ∘ σ') a, Finset.mem_filter.mpr ⟨hmem (σ' a), hlt⟩,
                by simp⟩
            · intro y hy; rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hy.2 hlt⟩
          have := Finset.card_lt_card hss; omega
        · exact heq
        · exfalso
          have hss : S.filter (fun y => y < (α ∘ σ) a) ⊂ S.filter (fun y => y < (α ∘ σ') a) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨(α ∘ σ) a, Finset.mem_filter.mpr ⟨hmem (σ a), hgt⟩,
                by simp⟩
            · intro y hy; rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hy.2 hgt⟩
          have := Finset.card_lt_card hss; omega
      exact congrFun heq_fn
    exact congrArg Fin.val (hinj (himg k))

/-! ### Theorem 7: Section 5.2 True Trace-Norm Triangle Inequality & End-to-End Rank Contradiction -/

private lemma matrixTraceNorm_add_le_aux {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    matrixTraceNorm (X + Y) ≤ matrixTraceNorm X + matrixTraceNorm Y := by
  let Z := X + Y
  let hH := Matrix.isHermitian_conjTranspose_mul_self Z
  let u : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) := hH.eigenvectorBasis
  let σ : Fin N → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
  have hlam_nn : ∀ i : Fin N, 0 ≤ hH.eigenvalues i :=
    fun i => Matrix.PosSemidef.eigenvalues_nonneg (Matrix.posSemidef_conjTranspose_mul_self Z) i
  have hσ_nn : ∀ i : Fin N, 0 ≤ σ i := fun i => Real.sqrt_nonneg _
  have hinner_ZHZ : ∀ x y : EuclideanSpace ℂ (Fin N),
      @inner ℂ _ _ (WithLp.toLp 2 (Z *ᵥ x.ofLp)) (WithLp.toLp 2 (Z *ᵥ y.ofLp)) =
        @inner ℂ _ _ x (WithLp.toLp 2 ((Zᴴ * Z) *ᵥ y.ofLp)) := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ r : Fin N, (Z *ᵥ y.ofLp) r * (starRingEnd ℂ) ((Z *ᵥ x.ofLp) r) =
      ∑ p : Fin N, ((Zᴴ * Z) *ᵥ y.ofLp) p * (starRingEnd ℂ) (x.ofLp p)
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ r : Fin N, ∑ p : Fin N, ∑ q : Fin N, Z r q * y.ofLp q * ((starRingEnd ℂ) (Z r p) * (starRingEnd ℂ) (x.ofLp p)))
          = ∑ p : Fin N, ∑ r : Fin N, ∑ q : Fin N, Z r q * y.ofLp q * ((starRingEnd ℂ) (Z r p) * (starRingEnd ℂ) (x.ofLp p)) :=
            Finset.sum_comm
      _ = ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, Z r q * y.ofLp q * ((starRingEnd ℂ) (Z r p) * (starRingEnd ℂ) (x.ofLp p)) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
            (starRingEnd ℂ) (Z r p) * Z r q * y.ofLp q * (starRingEnd ℂ) (x.ofLp p) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun r _ => by ring
  have hZu_inner : ∀ i j : Fin N,
      @inner ℂ _ _ (WithLp.toLp 2 (Z *ᵥ (u i).ofLp)) (WithLp.toLp 2 (Z *ᵥ (u j).ofLp)) =
        if i = j then ((hH.eigenvalues i : ℝ) : ℂ) else 0 := by
    intro i j
    rw [hinner_ZHZ (u i) (u j)]
    have heig : WithLp.toLp 2 ((Zᴴ * Z) *ᵥ (u j).ofLp) =
        ((hH.eigenvalues j : ℝ) : ℂ) • (u j) := by
      ext k; exact congrFun (hH.mulVec_eigenvectorBasis j) k
    rw [heig, inner_smul_right, orthonormal_iff_ite.mp u.orthonormal i j]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  let w : Fin N → EuclideanSpace ℂ (Fin N) := fun i =>
    if σ i = 0 then 0 else ((σ i : ℂ)⁻¹) • WithLp.toLp 2 (Z *ᵥ (u i).ofLp)
  have hw_inner : ∀ i j : Fin N,
      @inner ℂ _ _ (w i) (w j) = if i = j ∧ σ i ≠ 0 then 1 else 0 := by
    intro i j
    dsimp [w]
    by_cases hij : i = j
    · subst hij
      by_cases h0 : σ i = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, not_false_eq_true, and_self, inner_smul_left, inner_smul_right,
          hZu_inner i i, map_inv₀, Complex.conj_ofReal]
        have hsq : (σ i) ^ 2 = hH.eigenvalues i := Real.sq_sqrt (hlam_nn i)
        have hne : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
        rw [← hsq, Complex.ofReal_pow]; field_simp [hne]
    · simp only [hij, false_and, ↓reduceIte]
      split_ifs <;> simp [inner_smul_left, inner_smul_right, hZu_inner i j, hij]
  let Q : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p q => ∑ i : Fin N, (u i) p * star ((w i) q)
  have hQ_contr : ∀ x : EuclideanSpace ℂ (Fin N), ‖WithLp.toLp 2 (Qᴴ *ᵥ x.ofLp)‖ ≤ ‖x‖ := by
    intro x
    have hvec : WithLp.toLp 2 (Qᴴ *ᵥ x.ofLp) = ∑ i : Fin N, (@inner ℂ _ _ (u i) x) • w i := by
      ext q
      change (Qᴴ *ᵥ x.ofLp) q = (∑ i : Fin N, (@inner ℂ _ _ (u i) x) • w i).ofLp q
      have hrhs : (∑ i : Fin N, (@inner ℂ _ _ (u i) x) • w i).ofLp q =
          ∑ i : Fin N, (@inner ℂ _ _ (u i) x) * (w i).ofLp q := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => rfl
      rw [hrhs]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Q, Matrix.of_apply,
        Complex.star_def, map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      change (starRingEnd ℂ) ((u i).ofLp p) * (w i).ofLp q * x.ofLp p =
        x.ofLp p * (starRingEnd ℂ) ((u i).ofLp p) * (w i).ofLp q
      ring
    rw [hvec]
    have hsq_lhs : ((‖∑ i : Fin N, (@inner ℂ _ _ (u i) x) • w i‖ ^ 2 : ℝ) : ℂ) =
        ∑ i : Fin N, (if σ i ≠ 0 then ((‖@inner ℂ _ _ (u i) x‖ ^ 2 : ℝ) : ℂ) else 0) := by
      have h1 : ((‖∑ i : Fin N, (@inner ℂ _ _ (u i) x) • w i‖ ^ 2 : ℝ) : ℂ) =
          @inner ℂ _ _ (∑ i : Fin N, (@inner ℂ _ _ (u i) x) • w i)
            (∑ j : Fin N, (@inner ℂ _ _ (u j) x) • w j) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [h1, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      have hterm : ∀ j : Fin N,
          @inner ℂ _ _ ((@inner ℂ _ _ (u i) x) • w i) ((@inner ℂ _ _ (u j) x) • w j) =
            if i = j then (if σ i ≠ 0 then ((‖@inner ℂ _ _ (u i) x‖ ^ 2 : ℝ) : ℂ) else 0) else 0 := by
        intro j
        rw [inner_smul_left, inner_smul_right, hw_inner i j]
        by_cases hij : i = j
        · subst hij
          by_cases h0 : σ i = 0
          · simp [h0]
          · have h1 : (if i = i ∧ σ i ≠ 0 then (1 : ℂ) else 0) = 1 := by simp [h0]
            have h2 : (if i = i then (if σ i ≠ 0 then ((‖@inner ℂ _ _ (u i) x‖ ^ 2 : ℝ) : ℂ) else 0) else 0) =
                ((‖@inner ℂ _ _ (u i) x‖ ^ 2 : ℝ) : ℂ) := by simp [h0]
            rw [h1, h2, mul_one, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · simp [hij]
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hre_lhs : ‖∑ i : Fin N, (@inner ℂ _ _ (u i) x) • w i‖ ^ 2 =
        ∑ i : Fin N, if σ i ≠ 0 then ‖@inner ℂ _ _ (u i) x‖ ^ 2 else 0 := by
      have h := congrArg Complex.re hsq_lhs
      rw [Complex.ofReal_re, Complex.re_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · exact Complex.ofReal_re _
      · simp
    have hparseval : (∑ i : Fin N, ‖@inner ℂ _ _ (u i) x‖ ^ 2) = ‖x‖ ^ 2 := by
      have h := u.sum_sq_norm_inner_right x
      simpa [Real.sq_sqrt (sq_nonneg ‖x‖)] using h
    have hle_sq : ‖∑ i : Fin N, (@inner ℂ _ _ (u i) x) • w i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hre_lhs, ← hparseval]
      refine Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact sq_nonneg _
    nlinarith [norm_nonneg (∑ i : Fin N, (@inner ℂ _ _ (u i) x) • w i), norm_nonneg x]
  have htr_eq : (Matrix.trace (Q * Z)).re = matrixTraceNorm Z := by
    have htr : Matrix.trace (Q * Z) = ∑ i : Fin N, ((σ i : ℝ) : ℂ) := by
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Q, Matrix.of_apply, Finset.sum_mul]
      calc (∑ p : Fin N, ∑ q : Fin N, ∑ i : Fin N, (u i) p * star ((w i) q) * Z q p)
          = ∑ p : Fin N, ∑ i : Fin N, ∑ q : Fin N, (u i) p * star ((w i) q) * Z q p :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ i : Fin N, ∑ p : Fin N, ∑ q : Fin N, (u i) p * star ((w i) q) * Z q p :=
            Finset.sum_comm
        _ = ∑ i : Fin N, @inner ℂ _ _ (w i) (WithLp.toLp 2 (Z *ᵥ (u i).ofLp)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            refine Finset.sum_congr rfl fun q _ => ?_
            change (∑ p : Fin N, (u i) p * star ((w i) q) * Z q p) =
              (Z *ᵥ (u i).ofLp) q * (starRingEnd ℂ) ((w i) q)
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by simp; ring
        _ = ∑ i : Fin N, ((σ i : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [w]
            by_cases h0 : σ i = 0
            · simp [h0]
            · simp only [h0, ↓reduceIte, inner_smul_left, hZu_inner i i, map_inv₀, Complex.conj_ofReal]
              have hsq : (σ i) ^ 2 = hH.eigenvalues i := Real.sq_sqrt (hlam_nn i)
              have hne : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
              rw [← hsq, Complex.ofReal_pow]; field_simp [hne]
    rw [htr, Complex.re_sum]
    simp [matrixTraceNorm, σ]
  have hadd : Q * Z = Q * X + Q * Y := Matrix.mul_add Q X Y
  have h1 := sec5_trace_norm_comparison_5_2.2 Q X hQ_contr
  have h2 := sec5_trace_norm_comparison_5_2.2 Q Y hQ_contr
  have h3 : (Matrix.trace (Q * Z)).re = (Matrix.trace (Q * X)).re + (Matrix.trace (Q * Y)).re := by
    rw [hadd, Matrix.trace_add, Complex.add_re]
  rw [← htr_eq, h3]
  linarith [le_abs_self (Matrix.trace (Q * X)).re, le_abs_self (Matrix.trace (Q * Y)).re]

private lemma matrixTraceNorm_le_frob_aux {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hE : ∀ p q : Fin N, ‖E p q‖ ≤ δ) :
    matrixTraceNorm E ≤ (N : ℝ) * Real.sqrt (N : ℝ) * δ := by
  let hH := Matrix.isHermitian_conjTranspose_mul_self E
  have hlam_nn : ∀ i : Fin N, 0 ≤ hH.eigenvalues i :=
    fun i => Matrix.PosSemidef.eigenvalues_nonneg (Matrix.posSemidef_conjTranspose_mul_self E) i
  have htr_eig : (∑ i : Fin N, hH.eigenvalues i) = ∑ p : Fin N, ∑ q : Fin N, ‖E p q‖ ^ 2 := by
    have h1 := hH.trace_eq_sum_eigenvalues
    have h2 : Matrix.trace (Eᴴ * E) = ∑ p : Fin N, ∑ q : Fin N, ((‖E q p‖ ^ 2 : ℝ) : ℂ) := by
      unfold Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re (h1.symm.trans h2)
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    have hlhs : (∑ i : Fin N, ((hH.eigenvalues i : ℝ) : ℂ).re) = ∑ i : Fin N, hH.eigenvalues i :=
      Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    have hre' : (∑ i : Fin N, hH.eigenvalues i) = ∑ p : Fin N, ∑ q : Fin N, ‖E q p‖ ^ 2 := by
      simpa [hlhs] using hre
    rw [hre']
    exact Finset.sum_comm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ => (1 : ℝ)) (fun i => Real.sqrt (hH.eigenvalues i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hcs
  have hsq_sum : (∑ i : Fin N, (Real.sqrt (hH.eigenvalues i)) ^ 2) =
      ∑ p : Fin N, ∑ q : Fin N, ‖E p q‖ ^ 2 := by
    rw [← htr_eig]
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hlam_nn i)
  rw [hsq_sum] at hcs
  have hfrob_le : (∑ p : Fin N, ∑ q : Fin N, ‖E p q‖ ^ 2) ≤ (N : ℝ) ^ 2 * δ ^ 2 := by
    calc (∑ p : Fin N, ∑ q : Fin N, ‖E p q‖ ^ 2)
        ≤ ∑ _p : Fin N, ∑ _q : Fin N, δ ^ 2 :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hE p q) 2
      _ = (N : ℝ) ^ 2 * δ ^ 2 := by simp; ring
  have hsq_bd : (matrixTraceNorm E) ^ 2 ≤ ((N : ℝ) * Real.sqrt (N : ℝ) * δ) ^ 2 := by
    calc (matrixTraceNorm E) ^ 2
        ≤ (N : ℝ) * (∑ p : Fin N, ∑ q : Fin N, ‖E p q‖ ^ 2) := hcs
      _ ≤ (N : ℝ) * ((N : ℝ) ^ 2 * δ ^ 2) :=
          mul_le_mul_of_nonneg_left hfrob_le (Nat.cast_nonneg N)
      _ = ((N : ℝ) * Real.sqrt (N : ℝ) * δ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring
  have htn_nn : 0 ≤ matrixTraceNorm E := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (Real.sqrt_nonneg (N : ℝ))) hδ]

/-- Section 5.2 (`P1120–1155`) true singular-value trace-norm properties, end-to-end Eq. (5.2)
Ky Fan rank lower bound via `#57` (`sec5_trace_norm_comparison_5_2`) + `#58`
(`sec5_low_mode_trace_norm_rank_bound`), and direct dyadic rank contradiction:
1. Schatten-1 triangle inequality: `matrixTraceNorm (X + Y) ≤ matrixTraceNorm X + matrixTraceNorm Y`.
2. Entrywise Frobenius-to-trace-norm bound: `matrixTraceNorm E ≤ N √N δ` when `‖E p q‖ ≤ δ`.
3. End-to-end Eq. (5.2) Ky Fan rank lower bound deriving `N (α - β_R - (2 + β_R) η) - N δ_D -
 (β_R N + N √N) δ_G ≤ S.eigCount y` directly from `#57` + `#58` + (1)–(2).
4. Dyadic sampling rank contradiction: feeding (3) with an upper count `S.eigCount y ≤ C_y (2^j)²`
 and exponentially small entrywise errors on `Nw = n ⌊a 2^j / (4π)⌋²` directly derives `False`
 via `sampling_rank_contradiction`. -/
theorem sec5_trace_norm_rank_contradiction_from_5_2_proof :
    (∀ {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ),
       matrixTraceNorm (X + Y) ≤ matrixTraceNorm X + matrixTraceNorm Y) ∧
    (∀ {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ) (δ : ℝ), 0 ≤ δ →
       (∀ p q : Fin N, ‖E p q‖ ≤ δ) →
       matrixTraceNorm E ≤ (N : ℝ) * Real.sqrt (N : ℝ) * δ) ∧
    (∀ {PhysSpace : Type} [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
       {N M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM)
       (y t_R α ε δ_G δ_D : ℝ), 0 ≤ ε → 0 ≤ δ_G → 0 ≤ δ_D → 0 ≤ t_R →
       ∀ (v aVec : Fin N → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace),
       (∀ p q : Fin N, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0) →
       (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) →
       (∀ p : Fin N, α ≤ (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re) →
       (∀ p : Fin N, ‖aVec p - v p‖ ≤ ε) →
       ∀ (a_R : Fin N → Fin M → ℂ),
       (∀ p q : Fin N,
         ‖(∑ r : Fin M, star (a_R p r) * a_R q r) - @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤ δ_G) →
       (∀ p q : Fin N,
         ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
           @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤ δ_D) →
       let β_R := Real.exp (-t_R * y)
       let η := (2 + ε) * ε
       (N : ℝ) * (α - β_R - (2 + β_R) * η) - (N : ℝ) * δ_D -
         (β_R * (N : ℝ) + (N : ℝ) * Real.sqrt (N : ℝ)) * δ_G ≤ (S.eigCount y : ℝ)) ∧
    (∀ {PhysSpace : Type} [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
       (C_y a y α ε δ : ℝ), 0 < C_y → 0 < a → 0 ≤ ε → 0 < δ →
       (∀ n : ℕ, 1 ≤ n → ∃ w_s : ℕ, ∀ j : ℕ, w_s ≤ 2 ^ j →
         let w := 2 ^ j
         let Nw := n * (Nat.floor (a * (w : ℝ) / (4 * Real.pi))) ^ 2
         ∃ (M : ℕ) (hM : 0 < M) (S : TransferSpectrum M hM) (t_R δ_G δ_D : ℝ),
           0 ≤ t_R ∧ 0 ≤ δ_G ∧ 0 ≤ δ_D ∧
           (S.eigCount y : ℝ) ≤ C_y * (w : ℝ) ^ 2 ∧
           (Nw : ℝ) * δ ≤ (Nw : ℝ) * (α - Real.exp (-t_R * y) - (2 + Real.exp (-t_R * y)) * ((2 + ε) * ε)) -
             (Nw : ℝ) * δ_D - (Real.exp (-t_R * y) * (Nw : ℝ) + (Nw : ℝ) * Real.sqrt (Nw : ℝ)) * δ_G ∧
           ∃ (v aVec : Fin Nw → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace) (a_R : Fin Nw → Fin M → ℂ),
             (∀ p q : Fin Nw, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0) ∧
             (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) ∧
             (∀ p : Fin Nw, α ≤ (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re) ∧
             (∀ p : Fin Nw, ‖aVec p - v p‖ ≤ ε) ∧
             (∀ p q : Fin Nw,
               ‖(∑ r : Fin M, star (a_R p r) * a_R q r) - @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤ δ_G) ∧
             (∀ p q : Fin Nw,
               ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
                 @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤ δ_D)) →
       False) := by
  have hrank : ∀ {PhysSpace : Type} [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
      {N M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM)
      (y t_R α ε δ_G δ_D : ℝ), 0 ≤ ε → 0 ≤ δ_G → 0 ≤ δ_D → 0 ≤ t_R →
      ∀ (v aVec : Fin N → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace),
      (∀ p q : Fin N, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0) →
      (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) →
      (∀ p : Fin N, α ≤ (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re) →
      (∀ p : Fin N, ‖aVec p - v p‖ ≤ ε) →
      ∀ (a_R : Fin N → Fin M → ℂ),
      (∀ p q : Fin N,
        ‖(∑ r : Fin M, star (a_R p r) * a_R q r) - @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤ δ_G) →
      (∀ p q : Fin N,
        ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
          @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤ δ_D) →
      let β_R := Real.exp (-t_R * y)
      let η := (2 + ε) * ε
      (N : ℝ) * (α - β_R - (2 + β_R) * η) - (N : ℝ) * δ_D -
        (β_R * (N : ℝ) + (N : ℝ) * Real.sqrt (N : ℝ)) * δ_G ≤ (S.eigCount y : ℝ) := by
    intro PhysSpace _ _ N M hM S y t_R α ε δ_G δ_D hε hδG hδD htR v aVec T_H
      hv_orth hT_contr hT_low ha_approx a_R hG_err hD_err β_R η
    let G_R : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p q => ∑ r : Fin M, star (a_R p r) * a_R q r
    let D_R : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p q =>
      ∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r
    let G_A : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p q => @inner ℂ PhysSpace _ (aVec p) (aVec q)
    let D_A : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p q => @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))
    let D_V : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p q => @inner ℂ PhysSpace _ (v p) (T_H (v q))
    have hkyfan := (sec5_low_mode_trace_norm_rank_bound S y t_R htR a_R).2
    have hG_A_diff : G_A - (1 : Matrix (Fin N) (Fin N) ℂ) =
        Matrix.of fun p q =>
          @inner ℂ PhysSpace _ (aVec p) (ContinuousLinearMap.id ℂ PhysSpace (aVec q)) -
          @inner ℂ PhysSpace _ (v p) (ContinuousLinearMap.id ℂ PhysSpace (v q)) := by
      ext p q
      simp [G_A, Matrix.one_apply, hv_orth p q]
    have htn_GA : matrixTraceNorm (G_A - 1) ≤ η * (N : ℝ) := by
      rw [hG_A_diff]
      exact sec5_trace_norm_comparison_5_2.1 ε hε v aVec (ContinuousLinearMap.id ℂ PhysSpace)
        hv_orth (fun _ => le_rfl) ha_approx
    have htn_GR_GA : matrixTraceNorm (G_R - G_A) ≤ (N : ℝ) * Real.sqrt (N : ℝ) * δ_G :=
      matrixTraceNorm_le_frob_aux (G_R - G_A) δ_G hδG (fun p q => by simpa [G_R, G_A] using hG_err p q)
    have htn_GR_1 : matrixTraceNorm (G_R - 1) ≤ (N : ℝ) * Real.sqrt (N : ℝ) * δ_G + η * (N : ℝ) := by
      have hsplit : G_R - (1 : Matrix (Fin N) (Fin N) ℂ) = (G_R - G_A) + (G_A - 1) := by abel
      rw [hsplit]
      exact le_trans (matrixTraceNorm_add_le_aux _ _) (add_le_add htn_GR_GA htn_GA)
    have htr_GA_diff : |(Matrix.trace (G_A - 1)).re| ≤ η * (N : ℝ) := by
      have h1 := sec5_trace_norm_comparison_5_2.2 (1 : Matrix (Fin N) (Fin N) ℂ) (G_A - 1) (by
        intro u; simp)
      rw [Matrix.one_mul] at h1
      exact le_trans h1 htn_GA
    have htr_GR_GA : |(Matrix.trace (G_R - G_A)).re| ≤ (N : ℝ) * δ_G := by
      have h1 : (Matrix.trace (G_R - G_A)).re =
          ∑ p : Fin N, ((G_R - G_A) p p).re := by
        unfold Matrix.trace Matrix.diag; rw [Complex.re_sum]
      rw [h1]
      calc |∑ p : Fin N, ((G_R - G_A) p p).re|
          ≤ ∑ p : Fin N, |((G_R - G_A) p p).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin N, δ_G := Finset.sum_le_sum fun p _ =>
            le_trans (Complex.abs_re_le_norm _) (by simpa [G_R, G_A] using hG_err p p)
        _ = (N : ℝ) * δ_G := by simp
    have htr_1 : (Matrix.trace (1 : Matrix (Fin N) (Fin N) ℂ)).re = (N : ℝ) := by
      simp [Matrix.trace, Matrix.diag]
    have htr_GR_le : (Matrix.trace G_R).re ≤ (N : ℝ) + η * (N : ℝ) + (N : ℝ) * δ_G := by
      have hrew : (Matrix.trace G_R).re =
          (Matrix.trace (1 : Matrix (Fin N) (Fin N) ℂ)).re +
          (Matrix.trace (G_A - 1)).re + (Matrix.trace (G_R - G_A)).re := by
        have h : G_R = 1 + (G_A - 1) + (G_R - G_A) := by abel
        conv_lhs => rw [h]
        simp
      rw [hrew, htr_1]
      linarith [(abs_le.mp htr_GA_diff).2, (abs_le.mp htr_GR_GA).2]
    have htn_DA_DV : matrixTraceNorm (D_A - D_V) ≤ η * (N : ℝ) := by
      have hrew : D_A - D_V = Matrix.of fun p q =>
          @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q)) - @inner ℂ PhysSpace _ (v p) (T_H (v q)) := by
        ext p q; simp [D_A, D_V]
      rw [hrew]
      exact sec5_trace_norm_comparison_5_2.1 ε hε v aVec T_H hv_orth hT_contr ha_approx
    have htr_DA_DV : |(Matrix.trace (D_A - D_V)).re| ≤ η * (N : ℝ) := by
      have h1 := sec5_trace_norm_comparison_5_2.2 (1 : Matrix (Fin N) (Fin N) ℂ) (D_A - D_V) (by
        intro u; simp)
      rw [Matrix.one_mul] at h1
      exact le_trans h1 htn_DA_DV
    have htr_DR_DA : |(Matrix.trace (D_R - D_A)).re| ≤ (N : ℝ) * δ_D := by
      have h1 : (Matrix.trace (D_R - D_A)).re = ∑ p : Fin N, ((D_R - D_A) p p).re := by
        unfold Matrix.trace Matrix.diag; rw [Complex.re_sum]
      rw [h1]
      calc |∑ p : Fin N, ((D_R - D_A) p p).re|
          ≤ ∑ p : Fin N, |((D_R - D_A) p p).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin N, δ_D := Finset.sum_le_sum fun p _ =>
            le_trans (Complex.abs_re_le_norm _) (by simpa [D_R, D_A] using hD_err p p)
        _ = (N : ℝ) * δ_D := by simp
    have htr_DV_ge : (N : ℝ) * α ≤ (Matrix.trace D_V).re := by
      have h1 : (Matrix.trace D_V).re = ∑ p : Fin N, (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re := by
        unfold Matrix.trace Matrix.diag; rw [Complex.re_sum]; simp [D_V]
      rw [h1]
      calc (N : ℝ) * α = ∑ _p : Fin N, α := by simp
        _ ≤ ∑ p : Fin N, (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re :=
            Finset.sum_le_sum fun p _ => hT_low p
    have htr_DR_ge : (N : ℝ) * α - η * (N : ℝ) - (N : ℝ) * δ_D ≤ (Matrix.trace D_R).re := by
      have hrew : (Matrix.trace D_R).re =
          (Matrix.trace D_V).re + (Matrix.trace (D_A - D_V)).re + (Matrix.trace (D_R - D_A)).re := by
        have h : D_R = D_V + (D_A - D_V) + (D_R - D_A) := by abel
        conv_lhs => rw [h]
        simp
      rw [hrew]
      linarith [(abs_le.mp htr_DA_DV).1, (abs_le.mp htr_DR_DA).1]
    have hβ_nn : 0 ≤ β_R := (Real.exp_pos _).le
    have hβ_mul : β_R * (Matrix.trace G_R).re ≤ β_R * ((N : ℝ) + η * (N : ℝ) + (N : ℝ) * δ_G) :=
      mul_le_mul_of_nonneg_left htr_GR_le hβ_nn
    dsimp [G_R, D_R] at hkyfan htn_GR_1 htr_DR_ge hβ_mul
    linarith
  refine ⟨fun X Y => matrixTraceNorm_add_le_aux X Y,
    fun E δ hδ hE => matrixTraceNorm_le_frob_aux E δ hδ hE, hrank, ?_⟩
  intro PhysSpace _ _ C_y a y α ε δ hCy ha hε hδ hall
  refine sampling_rank_contradiction C_y a δ hCy ha hδ fun n hn => ?_
  obtain ⟨w_s, hw_s⟩ := hall n hn
  refine ⟨w_s, fun j hj => ?_⟩
  obtain ⟨M, hM, S, t_R, δ_G, δ_D, htR, hδG, hδD, hcnt, hmargin, v, aVec, T_H, a_R,
    hv_orth, hT_contr, hT_low, ha_approx, hG_err, hD_err⟩ := hw_s j hj
  have hlow := hrank S y t_R α ε δ_G δ_D hε hδG hδD htR v aVec T_H
    hv_orth hT_contr hT_low ha_approx a_R hG_err hD_err
  have h1 := le_trans hmargin (le_trans hlow hcnt)
  push_cast at h1 ⊢
  exact h1

/-! ### Theorem 8: Section 5.4 Asymptotic Commutator-Error Wick Pairing & Non-Stationary-Phase IBP -/

private lemma opProdApply_norm_le {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (L : List (H →L[ℂ] H)) (M : ℝ) (hM : 0 ≤ M)
    (hL : ∀ T ∈ L, ‖T‖ ≤ M) (x : H) :
    ‖opProdApply L x‖ ≤ M ^ L.length * ‖x‖ := by
  induction L with
  | nil => simp [opProdApply]
  | cons T rest ih =>
    simp only [opProdApply, List.length_cons, pow_succ']
    calc ‖T (opProdApply rest x)‖
        ≤ ‖T‖ * ‖opProdApply rest x‖ := T.le_opNorm _
      _ ≤ M * (M ^ rest.length * ‖x‖) :=
          mul_le_mul (hL T (by simp)) (ih (fun S hS => hL S (by simp [hS])))
            (norm_nonneg _) hM
      _ = M * M ^ rest.length * ‖x‖ := by ring

private lemma opProdApply_comm_error {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →L[ℂ] H) (L : List (H →L[ℂ] H)) (M η : ℝ) (hM : 1 ≤ M) (hη : 0 ≤ η)
    (hL : ∀ T ∈ L, ‖T‖ ≤ M)
    (hcomm : ∀ T ∈ L, ∀ v : H, ‖A (T v) - T (A v)‖ ≤ η * ‖v‖) (x : H) :
    ‖A (opProdApply L x) - opProdApply L (A x)‖ ≤ (L.length : ℝ) * M ^ L.length * η * ‖x‖ := by
  have hM0 : 0 ≤ M := by linarith
  induction L with
  | nil => simp [opProdApply]
  | cons T rest ih =>
    simp only [opProdApply, List.length_cons]
    have hsplit : A (T (opProdApply rest x)) - T (opProdApply rest (A x)) =
        (A (T (opProdApply rest x)) - T (A (opProdApply rest x))) +
        T (A (opProdApply rest x) - opProdApply rest (A x)) := by
      rw [map_sub]; abel
    rw [hsplit]
    have h1 : ‖A (T (opProdApply rest x)) - T (A (opProdApply rest x))‖ ≤
        η * (M ^ rest.length * ‖x‖) :=
      le_trans (hcomm T (by simp) _)
        (mul_le_mul_of_nonneg_left (opProdApply_norm_le rest M hM0
          (fun S hS => hL S (by simp [hS])) x) hη)
    have h2 : ‖T (A (opProdApply rest x) - opProdApply rest (A x))‖ ≤
        M * ((rest.length : ℝ) * M ^ rest.length * η * ‖x‖) :=
      le_trans (T.le_opNorm _)
        (mul_le_mul (hL T (by simp))
          (ih (fun S hS => hL S (by simp [hS])) (fun S hS => hcomm S (by simp [hS])))
          (norm_nonneg _) hM0)
    have h3 : M ^ rest.length ≤ M ^ (rest.length + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg hM0 rest.length]
    have h4 : η * (M ^ rest.length * ‖x‖) ≤ M ^ (rest.length + 1) * η * ‖x‖ := by
      have hnn : 0 ≤ η * ‖x‖ := mul_nonneg hη (norm_nonneg x)
      nlinarith
    calc ‖(A (T (opProdApply rest x)) - T (A (opProdApply rest x))) +
            T (A (opProdApply rest x) - opProdApply rest (A x))‖
        ≤ ‖A (T (opProdApply rest x)) - T (A (opProdApply rest x))‖ +
          ‖T (A (opProdApply rest x) - opProdApply rest (A x))‖ := norm_add_le _ _
      _ ≤ M ^ (rest.length + 1) * η * ‖x‖ +
          M * ((rest.length : ℝ) * M ^ rest.length * η * ‖x‖) := add_le_add (le_trans h1 h4) h2
      _ = ((rest.length : ℝ) + 1) * M ^ (rest.length + 1) * η * ‖x‖ := by rw [pow_succ]; ring
      _ = ((rest.length + 1 : ℕ) : ℝ) * M ^ (rest.length + 1) * η * ‖x‖ := by push_cast; ring

private lemma opProdApply_smul_aux {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (L : List (H →L[ℂ] H)) (c : ℂ) (x : H) :
    opProdApply L (c • x) = c • opProdApply L x := by
  induction L with
  | nil => rfl
  | cons T rest ih => simp only [opProdApply, ih, map_smul]

private lemma opProdApply_zero_aux {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (L : List (H →L[ℂ] H)) : opProdApply L (0 : H) = 0 := by
  induction L with
  | nil => rfl
  | cons T rest ih => simp only [opProdApply, ih, map_zero]

private lemma nonstationary_ibp_step (a b t : ℝ) (ht : t ≠ 0)
    (φ φ' : ℝ → ℝ) (g g1 : ℝ → ℂ)
    (hφ : ∀ k ∈ Set.uIcc a b, HasDerivAt φ (φ' k) k)
    (hφ'_ne : ∀ k ∈ Set.uIcc a b, φ' k ≠ 0)
    (hg : ∀ k ∈ Set.uIcc a b, HasDerivAt (fun x => g x / (Complex.I * (φ' x : ℂ))) (g1 k) k)
    (hg_cont : ContinuousOn g (Set.uIcc a b))
    (hg1_cont : ContinuousOn g1 (Set.uIcc a b))
    (hφ_cont : ContinuousOn φ (Set.uIcc a b))
    (hga : g a = 0) (hgb : g b = 0) :
    (∫ k in a..b, g k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) =
      -((1 : ℂ) / (t : ℂ)) *
        (∫ k in a..b, g1 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) := by
  let F : ℝ → ℂ := fun k =>
    ((1 : ℂ) / (t : ℂ)) * (g k / (Complex.I * (φ' k : ℂ))) *
      Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hdF : ∀ k ∈ Set.uIcc a b,
      HasDerivAt F
        (((1 : ℂ) / (t : ℂ)) * g1 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)) +
          g k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) k := by
    intro k hk
    have hd1 : HasDerivAt (fun x => ((1 : ℂ) / (t : ℂ)) * (g x / (Complex.I * (φ' x : ℂ))))
        (((1 : ℂ) / (t : ℂ)) * g1 k) k := (hg k hk).const_mul ((1 : ℂ) / (t : ℂ))
    have hdφ : HasDerivAt (fun x : ℝ => Complex.I * (t : ℂ) * (φ x : ℂ))
        (Complex.I * (t : ℂ) * (φ' k : ℂ)) k := by
      have h1 : HasDerivAt (fun x : ℝ => (φ x : ℂ)) (φ' k : ℂ) k := (hφ k hk).ofReal_comp
      exact h1.const_mul (Complex.I * (t : ℂ))
    have hd2 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (φ x : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)) * (Complex.I * (t : ℂ) * (φ' k : ℂ))) k :=
      hdφ.cexp
    have hprod := hd1.mul hd2
    convert hprod using 1
    have hφ'_c : (φ' k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ'_ne k hk)
    have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp [ht_ne, hφ'_c, hI_ne]
  have hexp_cont : ContinuousOn (fun k : ℝ => Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)))
      (Set.uIcc a b) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont))
  have hint1 : IntervalIntegrable
      (fun k => ((1 : ℂ) / (t : ℂ)) * g1 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)))
      MeasureTheory.volume a b :=
    ((continuousOn_const.mul hg1_cont).mul hexp_cont).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun k => g k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)))
      MeasureTheory.volume a b :=
    (hg_cont.mul hexp_cont).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdF (hint1.add hint2)
  have hFa : F a = 0 := by simp [F, hga]
  have hFb : F b = 0 := by simp [F, hgb]
  rw [hFa, hFb, sub_zero, intervalIntegral.integral_add hint1 hint2] at hftc
  have hpull : (∫ k in a..b, ((1 : ℂ) / (t : ℂ)) * g1 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) =
      ((1 : ℂ) / (t : ℂ)) * ∫ k in a..b, g1 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun k _ => by ring
  rw [hpull] at hftc
  have hsolve : (∫ k in a..b, g k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) =
      -(((1 : ℂ) / (t : ℂ)) * ∫ k in a..b, g1 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))) :=
    eq_neg_of_add_eq_zero_right hftc
  simpa [neg_mul] using hsolve

/-- Section 5.4 (`P1262–1291`) bounded-operator asymptotic commutator-error Wick contraction &
non-stationary-phase `O(|t|^{-N})` IBP decay (for unbounded-domain vacuum strings without operator
norms, see Theorem 10's scalar-word swap Wick contraction):
1. **Unmatched asymptotic annihilation (bounded operators):** if `B_adj Ω = 0` and
 `‖[B_adj, T] v‖ ≤ η ‖v‖` for `T ∈ L_C` (`‖T‖ ≤ M`, `1 ≤ M`), then
 `‖⟨B (opProdApply L_B Ω), opProdApply L_C Ω⟩‖ ≤ ‖opProdApply L_B Ω‖ * (|L_C| * M^{|L_C|} * η)`.
2. **Matched asymptotic Wick contraction (bounded operators, `pairs.get`-clean):** for a bijective
 matched list `pairs` with uniform operator norms `≤ M` (`1 ≤ M`), exact pair contraction
 `p.2.1 (p.2.2 Ω) = ⟨p.1 Ω, p.2.2 Ω⟩ • Ω`, and off-diagonal pairwise commutator error `≤ η`,
 `‖⟨opProdApply (pairs.map Prod.fst) Ω, opProdApply (pairs.map (·.2.2)) Ω⟩ -
 ∏_i ⟨p_i.1 Ω, p_i.2.2 Ω⟩‖ ≤ 2 * |pairs|² * M^{3 |pairs|} * η`.
3. **Off-velocity-cone phase-gradient identity & `P1277` lower bound (`P1262–1291`):** exact
 partial derivatives of `Φ(k) = (x₀ - t) k₀ - x₁ k₁ - x₂ k₂ + t √(λ² + k₁² + k₂²)`, AND for
 `g = x - t (1, v)` with `‖v‖ ≤ 1` and `‖g‖ ≥ δ |t|`, `(1 + √2 + δ) ‖g‖ ≥ δ (‖x‖ + |t|)`.
4. **`N`-fold non-stationary-phase IBP decay (`P1277–1291`):** given an `N`-step IBP derivative
 chain `h_0, ..., h_N` on `[a, b]` (`a ≤ b`) with `φ' ≠ 0` and vanishing boundary values
 `h_m(a) = h_m(b) = 0` (`m < N`), `‖∫_a^b h_0(k) e^{i t φ(k)} dk‖ ≤ (∫_a^b ‖h_N(k)‖ dk) / |t|^N`
 for all `t ≠ 0`. -/
theorem sec5_asymptotic_wick_and_nonstationary_ibp_proof :
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       (Ω : H), ‖Ω‖ = 1 →
       ∀ (B B_adj : H →L[ℂ] H) (L_B L_C : List (H →L[ℂ] H)) (M η : ℝ),
       1 ≤ M → 0 ≤ η →
       (∀ x y : H, @inner ℂ H _ (B x) y = @inner ℂ H _ x (B_adj y)) →
       B_adj Ω = 0 →
       (∀ T ∈ L_C, ‖T‖ ≤ M) →
       (∀ T ∈ L_C, ∀ v : H, ‖B_adj (T v) - T (B_adj v)‖ ≤ η * ‖v‖) →
       ‖@inner ℂ H _ (B (opProdApply L_B Ω)) (opProdApply L_C Ω)‖ ≤
         ‖opProdApply L_B Ω‖ * ((L_C.length : ℝ) * M ^ L_C.length * η)) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       (Ω : H), ‖Ω‖ = 1 →
       ∀ (M η : ℝ), 1 ≤ M → 0 ≤ η →
       ∀ (pairs : List ((H →L[ℂ] H) × (H →L[ℂ] H) × (H →L[ℂ] H))),
       (∀ p ∈ pairs, ‖p.1‖ ≤ M ∧ ‖p.2.1‖ ≤ M ∧ ‖p.2.2‖ ≤ M) →
       (∀ p ∈ pairs, ∀ x y : H, @inner ℂ H _ (p.1 x) y = @inner ℂ H _ x (p.2.1 y)) →
       (∀ p ∈ pairs, p.2.1 (p.2.2 Ω) = @inner ℂ H _ (p.1 Ω) (p.2.2 Ω) • Ω) →
       (∀ i j : Fin pairs.length, i ≠ j → ∀ v : H,
         ‖(pairs.get i).2.1 ((pairs.get j).2.2 v) - (pairs.get j).2.2 ((pairs.get i).2.1 v)‖ ≤ η * ‖v‖) →
       (∀ i j : Fin pairs.length, i ≠ j → ∀ v : H,
         ‖(pairs.get i).2.2 ((pairs.get j).2.2 v) - (pairs.get j).2.2 ((pairs.get i).2.2 v)‖ ≤ η * ‖v‖) →
       ‖@inner ℂ H _ (opProdApply (pairs.map Prod.fst) Ω)
           (opProdApply (pairs.map (fun p => p.2.2)) Ω) -
         (pairs.map (fun p => @inner ℂ H _ (p.1 Ω) (p.2.2 Ω))).prod‖ ≤
         (2 * (pairs.length : ℝ) ^ 2 * M ^ (3 * pairs.length)) * η) ∧
    ((∀ (lam k0 k1 k2 t x0 x1 x2 : ℝ), 0 < lam →
       let ω := Real.sqrt (lam ^ 2 + k1 ^ 2 + k2 ^ 2)
       HasDerivAt (fun u : ℝ => (x0 - t) * u - x1 * k1 - x2 * k2 + t * ω) (x0 - t) k0 ∧
       HasDerivAt (fun u : ℝ => (x0 - t) * k0 - x1 * u - x2 * k2 +
         t * Real.sqrt (lam ^ 2 + u ^ 2 + k2 ^ 2)) (-x1 + t * k1 / ω) k1 ∧
       HasDerivAt (fun u : ℝ => (x0 - t) * k0 - x1 * k1 - x2 * u +
         t * Real.sqrt (lam ^ 2 + k1 ^ 2 + u ^ 2)) (-x2 + t * k2 / ω) k2 ∧
       (x0 - t) ^ 2 + (-x1 + t * k1 / ω) ^ 2 + (-x2 + t * k2 / ω) ^ 2 =
         (x0 - t) ^ 2 + (x1 - t * k1 / ω) ^ 2 + (x2 - t * k2 / ω) ^ 2) ∧
     (∀ (x0 x1 x2 v1 v2 t δ : ℝ), 0 < δ → v1 ^ 2 + v2 ^ 2 ≤ 1 →
       let gnorm := Real.sqrt ((x0 - t) ^ 2 + (x1 - t * v1) ^ 2 + (x2 - t * v2) ^ 2)
       let xnorm := Real.sqrt (x0 ^ 2 + x1 ^ 2 + x2 ^ 2)
       δ * |t| ≤ gnorm →
       δ * (xnorm + |t|) ≤ (1 + Real.sqrt 2 + δ) * gnorm)) ∧
    (∀ (a b : ℝ), a ≤ b → ∀ (N : ℕ) (φ φ' : ℝ → ℝ) (h : Fin (N + 1) → ℝ → ℂ),
       (∀ k ∈ Set.Icc a b, HasDerivAt φ (φ' k) k) →
       (∀ k ∈ Set.Icc a b, φ' k ≠ 0) →
       ContinuousOn φ (Set.Icc a b) →
       (∀ m : Fin (N + 1), ContinuousOn (h m) (Set.Icc a b)) →
       (∀ m : Fin N, ∀ k ∈ Set.Icc a b,
         HasDerivAt (fun x => h m.castSucc x / (Complex.I * (φ' x : ℂ))) (h m.succ k) k) →
       (∀ m : Fin N, h m.castSucc a = 0 ∧ h m.castSucc b = 0) →
       ∀ t : ℝ, t ≠ 0 →
         ‖∫ k in a..b, h 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
           (∫ k in a..b, ‖h ⟨N, Nat.lt_succ_self N⟩ k‖) / |t| ^ N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Unmatched asymptotic annihilation
    intro H _ _ Ω hΩ B B_adj L_B L_C M η hM hη hadj hkill hLC hcomm
    rw [hadj]
    have herr := opProdApply_comm_error B_adj L_C M η hM hη hLC hcomm Ω
    rw [hkill, opProdApply_zero_aux, sub_zero, hΩ, mul_one] at herr
    calc ‖@inner ℂ H _ (opProdApply L_B Ω) (B_adj (opProdApply L_C Ω))‖
        ≤ ‖opProdApply L_B Ω‖ * ‖B_adj (opProdApply L_C Ω)‖ := norm_inner_le_norm _ _
      _ ≤ ‖opProdApply L_B Ω‖ * ((L_C.length : ℝ) * M ^ L_C.length * η) :=
          mul_le_mul_of_nonneg_left herr (norm_nonneg _)
  · -- Part 2: Matched asymptotic Wick contraction
    intro H _ _ Ω hΩ M η hM hη pairs
    have hM0 : 0 ≤ M := by linarith
    induction pairs with
    | nil =>
      intro _ _ _ _ _
      simp only [List.map_nil, List.prod_nil, opProdApply, List.length_nil]
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ]
      simp
    | cons p rest ih =>
      intro hnorm hadj hpair hcomm_bc hcomm_cc
      simp only [List.map_cons, List.prod_cons, opProdApply]
      rw [hadj p (by simp)]
      let u : H := opProdApply (rest.map Prod.fst) Ω
      let w : H := opProdApply (rest.map (fun q => q.2.2)) Ω
      let c_p : ℂ := @inner ℂ H _ (p.1 Ω) (p.2.2 Ω)
      have hrest_B : ∀ T ∈ rest.map Prod.fst, ‖T‖ ≤ M := by
        intro T hT; rw [List.mem_map] at hT; obtain ⟨q, hq, rfl⟩ := hT
        exact (hnorm q (by simp [hq])).1
      have hrest_C : ∀ T ∈ rest.map (fun q => q.2.2), ‖T‖ ≤ M := by
        intro T hT; rw [List.mem_map] at hT; obtain ⟨q, hq, rfl⟩ := hT
        exact (hnorm q (by simp [hq])).2.2
      have hu_norm : ‖u‖ ≤ M ^ rest.length := by
        simpa [u, hΩ] using opProdApply_norm_le (rest.map Prod.fst) M hM0 hrest_B Ω
      have hp_norm := hnorm p (by simp)
      have hcp_norm : ‖c_p‖ ≤ M ^ 2 := by
        calc ‖@inner ℂ H _ (p.1 Ω) (p.2.2 Ω)‖
            ≤ ‖p.1 Ω‖ * ‖p.2.2 Ω‖ := norm_inner_le_norm _ _
          _ ≤ (M * ‖Ω‖) * (M * ‖Ω‖) :=
              mul_le_mul (le_trans (p.1.le_opNorm Ω) (mul_le_mul_of_nonneg_right hp_norm.1 (norm_nonneg Ω)))
                (le_trans (p.2.2.le_opNorm Ω) (mul_le_mul_of_nonneg_right hp_norm.2.2 (norm_nonneg Ω)))
                (norm_nonneg _) (by positivity)
          _ = M ^ 2 := by rw [hΩ]; ring
      have hcomm_pC : ∀ T ∈ rest.map (fun q => q.2.2), ∀ v : H,
          ‖p.2.2 (T v) - T (p.2.2 v)‖ ≤ η * ‖v‖ := by
        intro T hT v
        rw [List.mem_map] at hT; obtain ⟨q, hq, rfl⟩ := hT
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        have hj_lt : j + 1 < (p :: rest).length := by simp; omega
        have hne : (⟨0, by simp⟩ : Fin (p :: rest).length) ≠ ⟨j + 1, hj_lt⟩ := by
          intro h; simp at h
        simpa using hcomm_cc ⟨0, by simp⟩ ⟨j + 1, hj_lt⟩ hne v
      have hcomm_pB : ∀ T ∈ rest.map (fun q => q.2.2), ∀ v : H,
          ‖p.2.1 (T v) - T (p.2.1 v)‖ ≤ η * ‖v‖ := by
        intro T hT v
        rw [List.mem_map] at hT; obtain ⟨q, hq, rfl⟩ := hT
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        have hj_lt : j + 1 < (p :: rest).length := by simp; omega
        have hne : (⟨0, by simp⟩ : Fin (p :: rest).length) ≠ ⟨j + 1, hj_lt⟩ := by
          intro h; simp at h
        simpa using hcomm_bc ⟨0, by simp⟩ ⟨j + 1, hj_lt⟩ hne v
      -- Commute `p.2.2` past `rest_C`, then `p.2.1` past `rest_C`
      have herr1 : ‖p.2.1 (p.2.2 w) - p.2.1 (opProdApply (rest.map (fun q => q.2.2)) (p.2.2 Ω))‖ ≤
          M * ((rest.length : ℝ) * M ^ rest.length * η) := by
        rw [← map_sub]
        have h1 := opProdApply_comm_error p.2.2 (rest.map (fun q => q.2.2)) M η hM hη hrest_C hcomm_pC Ω
        simp only [List.length_map, hΩ, mul_one] at h1
        exact le_trans (p.2.1.le_opNorm _) (mul_le_mul hp_norm.2.1 h1 (norm_nonneg _) hM0)
      have herr2 : ‖p.2.1 (opProdApply (rest.map (fun q => q.2.2)) (p.2.2 Ω)) - c_p • w‖ ≤
          (rest.length : ℝ) * M ^ rest.length * η * M := by
        have hrew : c_p • w = opProdApply (rest.map (fun q => q.2.2)) (p.2.1 (p.2.2 Ω)) := by
          rw [hpair p (by simp), opProdApply_smul_aux]
        rw [hrew]
        have h1 := opProdApply_comm_error p.2.1 (rest.map (fun q => q.2.2)) M η hM hη hrest_C hcomm_pB (p.2.2 Ω)
        simp only [List.length_map] at h1
        have hp2_norm : ‖p.2.2 Ω‖ ≤ M := by
          have := p.2.2.le_opNorm Ω; rw [hΩ, mul_one] at this; exact le_trans this hp_norm.2.2
        exact le_trans h1 (mul_le_mul_of_nonneg_left hp2_norm (by positivity))
      have herr_vec : ‖p.2.1 (p.2.2 w) - c_p • w‖ ≤ 2 * (rest.length : ℝ) * M ^ (rest.length + 1) * η := by
        have htri := norm_sub_le_norm_sub_add_norm_sub (p.2.1 (p.2.2 w))
          (p.2.1 (opProdApply (rest.map (fun q => q.2.2)) (p.2.2 Ω))) (c_p • w)
        have hsum : M * ((rest.length : ℝ) * M ^ rest.length * η) +
            (rest.length : ℝ) * M ^ rest.length * η * M =
            2 * (rest.length : ℝ) * M ^ (rest.length + 1) * η := by rw [pow_succ]; ring
        linarith
      have hih := ih
        (fun q hq => hnorm q (by simp [hq]))
        (fun q hq => hadj q (by simp [hq]))
        (fun q hq => hpair q (by simp [hq]))
        (fun i j hij v => by
          have hi : i.1 + 1 < (p :: rest).length := by simp
          have hj : j.1 + 1 < (p :: rest).length := by simp
          have hne : (⟨i.1 + 1, hi⟩ : Fin (p :: rest).length) ≠ ⟨j.1 + 1, hj⟩ := by
            intro h; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h)
          simpa using hcomm_bc ⟨i.1 + 1, hi⟩ ⟨j.1 + 1, hj⟩ hne v)
        (fun i j hij v => by
          have hi : i.1 + 1 < (p :: rest).length := by simp
          have hj : j.1 + 1 < (p :: rest).length := by simp
          have hne : (⟨i.1 + 1, hi⟩ : Fin (p :: rest).length) ≠ ⟨j.1 + 1, hj⟩ := by
            intro h; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h)
          simpa using hcomm_cc ⟨i.1 + 1, hi⟩ ⟨j.1 + 1, hj⟩ hne v)
      set P_rest : ℂ := (rest.map (fun q => @inner ℂ H _ (q.1 Ω) (q.2.2 Ω))).prod
      change ‖@inner ℂ H _ u (p.2.1 (p.2.2 w)) - c_p * P_rest‖ ≤ _
      have hdecomp : @inner ℂ H _ u (p.2.1 (p.2.2 w)) - c_p * P_rest =
          @inner ℂ H _ u (p.2.1 (p.2.2 w) - c_p • w) + c_p * (@inner ℂ H _ u w - P_rest) := by
        rw [inner_sub_right, inner_smul_right]; ring
      rw [hdecomp]
      have hpartA : ‖@inner ℂ H _ u (p.2.1 (p.2.2 w) - c_p • w)‖ ≤
          2 * (rest.length : ℝ) * M ^ (2 * rest.length + 1) * η := by
        calc ‖@inner ℂ H _ u (p.2.1 (p.2.2 w) - c_p • w)‖
            ≤ ‖u‖ * ‖p.2.1 (p.2.2 w) - c_p • w‖ := norm_inner_le_norm _ _
          _ ≤ M ^ rest.length * (2 * (rest.length : ℝ) * M ^ (rest.length + 1) * η) :=
              mul_le_mul hu_norm herr_vec (norm_nonneg _) (pow_nonneg hM0 _)
          _ = 2 * (rest.length : ℝ) * M ^ (2 * rest.length + 1) * η := by
              rw [show 2 * rest.length + 1 = rest.length + (rest.length + 1) by omega, pow_add]; ring
      have hpartB : ‖c_p * (@inner ℂ H _ u w - P_rest)‖ ≤
          2 * (rest.length : ℝ) ^ 2 * M ^ (3 * rest.length + 2) * η := by
        rw [norm_mul]
        calc ‖c_p‖ * ‖@inner ℂ H _ u w - P_rest‖
            ≤ M ^ 2 * ((2 * (rest.length : ℝ) ^ 2 * M ^ (3 * rest.length)) * η) :=
              mul_le_mul hcp_norm hih (norm_nonneg _) (by positivity)
          _ = 2 * (rest.length : ℝ) ^ 2 * M ^ (3 * rest.length + 2) * η := by
              rw [show 3 * rest.length + 2 = 3 * rest.length + 2 by rfl, pow_add]; ring
      have hpow1 : M ^ (2 * rest.length + 1) ≤ M ^ (3 * (rest.length + 1)) :=
        pow_le_pow_right₀ hM (by omega)
      have hpow2 : M ^ (3 * rest.length + 2) ≤ M ^ (3 * (rest.length + 1)) :=
        pow_le_pow_right₀ hM (by omega)
      simp only [List.length_cons]
      have hlen_sq : ((rest.length : ℝ) + (rest.length : ℝ) ^ 2) ≤ ((rest.length + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) rest.length]
      calc ‖@inner ℂ H _ u (p.2.1 (p.2.2 w) - c_p • w) + c_p * (@inner ℂ H _ u w - P_rest)‖
          ≤ ‖@inner ℂ H _ u (p.2.1 (p.2.2 w) - c_p • w)‖ + ‖c_p * (@inner ℂ H _ u w - P_rest)‖ :=
            norm_add_le _ _
        _ ≤ 2 * (rest.length : ℝ) * M ^ (2 * rest.length + 1) * η +
            2 * (rest.length : ℝ) ^ 2 * M ^ (3 * rest.length + 2) * η := add_le_add hpartA hpartB
        _ ≤ 2 * (rest.length : ℝ) * M ^ (3 * (rest.length + 1)) * η +
            2 * (rest.length : ℝ) ^ 2 * M ^ (3 * (rest.length + 1)) * η := by
              have hnn1 : 0 ≤ 2 * (rest.length : ℝ) * η := by positivity
              have hnn2 : 0 ≤ 2 * (rest.length : ℝ) ^ 2 * η := by positivity
              nlinarith
        _ = 2 * ((rest.length : ℝ) + (rest.length : ℝ) ^ 2) * M ^ (3 * (rest.length + 1)) * η := by ring
        _ ≤ (2 * ((rest.length + 1 : ℕ) : ℝ) ^ 2 * M ^ (3 * (rest.length + 1))) * η := by
              have hnn : 0 ≤ 2 * M ^ (3 * (rest.length + 1)) * η := by positivity
              nlinarith
  · -- Part 3: Off-velocity-cone phase-gradient identity & P1277 lower bound
    refine ⟨?_, ?_⟩
    · intro lam k0 k1 k2 t x0 x1 x2 hlam ω
      have hpos : 0 < lam ^ 2 + k1 ^ 2 + k2 ^ 2 := by positivity
      refine ⟨?_, ?_, ?_, by ring⟩
      · have h1 : HasDerivAt (fun u : ℝ => (x0 - t) * u) ((x0 - t) * 1) k0 :=
          (hasDerivAt_id k0).const_mul (x0 - t)
        have h2 := ((h1.sub_const (x1 * k1)).sub_const (x2 * k2)).add_const (t * ω)
        convert h2 using 1; ring
      · have hq : HasDerivAt (fun u : ℝ => lam ^ 2 + u ^ 2 + k2 ^ 2) (2 * k1) k1 := by
          have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * k1 ^ (2 - 1)) k1 := hasDerivAt_pow 2 k1
          convert ((h1.const_add (lam ^ 2)).add_const (k2 ^ 2)) using 1; ring
        have hrt : HasDerivAt (fun u : ℝ => Real.sqrt (lam ^ 2 + u ^ 2 + k2 ^ 2))
            (2 * k1 / (2 * ω)) k1 := hq.sqrt hpos.ne'
        have hlin : HasDerivAt (fun u : ℝ => (x0 - t) * k0 - x1 * u - x2 * k2) (-x1) k1 := by
          have h1 : HasDerivAt (fun u : ℝ => x1 * u) (x1 * 1) k1 := (hasDerivAt_id k1).const_mul x1
          convert (((hasDerivAt_const k1 ((x0 - t) * k0)).sub h1).sub_const (x2 * k2)) using 1; ring
        have hsum := hlin.add (hrt.const_mul t)
        convert hsum using 1
        have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hω_ne]
      · have hq : HasDerivAt (fun u : ℝ => lam ^ 2 + k1 ^ 2 + u ^ 2) (2 * k2) k2 := by
          have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * k2 ^ (2 - 1)) k2 := hasDerivAt_pow 2 k2
          convert (h1.const_add (lam ^ 2 + k1 ^ 2)) using 1; ring
        have hrt : HasDerivAt (fun u : ℝ => Real.sqrt (lam ^ 2 + k1 ^ 2 + u ^ 2))
            (2 * k2 / (2 * ω)) k2 := hq.sqrt hpos.ne'
        have hlin : HasDerivAt (fun u : ℝ => (x0 - t) * k0 - x1 * k1 - x2 * u) (-x2) k2 := by
          have h1 : HasDerivAt (fun u : ℝ => x2 * u) (x2 * 1) k2 := (hasDerivAt_id k2).const_mul x2
          convert ((hasDerivAt_const k2 ((x0 - t) * k0 - x1 * k1)).sub h1) using 1; ring
        have hsum := hlin.add (hrt.const_mul t)
        convert hsum using 1
        have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hω_ne]
    · intro x0 x1 x2 v1 v2 t δ hδ hv gnorm xnorm hsep
      set g0 := x0 - t
      set g1 := x1 - t * v1
      set g2 := x2 - t * v2
      have htv_sq : t ^ 2 + (t * v1) ^ 2 + (t * v2) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
      have hcs : g0 * t + g1 * (t * v1) + g2 * (t * v2) ≤ gnorm * (Real.sqrt 2 * |t|) := by
        have h1 : (g0 * t + g1 * (t * v1) + g2 * (t * v2)) ^ 2 ≤
            (g0 ^ 2 + g1 ^ 2 + g2 ^ 2) * (t ^ 2 + (t * v1) ^ 2 + (t * v2) ^ 2) := by
          nlinarith [sq_nonneg (g0 * (t * v1) - g1 * t), sq_nonneg (g0 * (t * v2) - g2 * t),
            sq_nonneg (g1 * (t * v2) - g2 * (t * v1))]
        have h2 : (g0 ^ 2 + g1 ^ 2 + g2 ^ 2) * (t ^ 2 + (t * v1) ^ 2 + (t * v2) ^ 2) ≤
            (gnorm * (Real.sqrt 2 * |t|)) ^ 2 := by
          have hg2 : gnorm ^ 2 = g0 ^ 2 + g1 ^ 2 + g2 ^ 2 := Real.sq_sqrt (by positivity)
          have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          calc (g0 ^ 2 + g1 ^ 2 + g2 ^ 2) * (t ^ 2 + (t * v1) ^ 2 + (t * v2) ^ 2)
              ≤ (g0 ^ 2 + g1 ^ 2 + g2 ^ 2) * (2 * t ^ 2) :=
                mul_le_mul_of_nonneg_left htv_sq (by positivity)
            _ = (gnorm * (Real.sqrt 2 * |t|)) ^ 2 := by
                rw [mul_pow, mul_pow, hg2, hrt2, sq_abs]
        have hnn : 0 ≤ gnorm * (Real.sqrt 2 * |t|) := by positivity
        nlinarith
      have hx_le : xnorm ≤ gnorm + Real.sqrt 2 * |t| := by
        have hx2 : xnorm ^ 2 = x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := Real.sq_sqrt (by positivity)
        have hg2 : gnorm ^ 2 = g0 ^ 2 + g1 ^ 2 + g2 ^ 2 := Real.sq_sqrt (by positivity)
        have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hdecomp : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 =
            (g0 ^ 2 + g1 ^ 2 + g2 ^ 2) + 2 * (g0 * t + g1 * (t * v1) + g2 * (t * v2)) +
            (t ^ 2 + (t * v1) ^ 2 + (t * v2) ^ 2) := by dsimp [g0, g1, g2]; ring
        have hsq_le : xnorm ^ 2 ≤ (gnorm + Real.sqrt 2 * |t|) ^ 2 := by
          have hrhs : (gnorm + Real.sqrt 2 * |t|) ^ 2 =
              (g0 ^ 2 + g1 ^ 2 + g2 ^ 2) + 2 * (gnorm * (Real.sqrt 2 * |t|)) + 2 * t ^ 2 := by
            rw [add_sq, hg2, mul_pow, hrt2, sq_abs]; ring
          linarith
        nlinarith [Real.sqrt_nonneg (x0 ^ 2 + x1 ^ 2 + x2 ^ 2),
          show (0 : ℝ) ≤ gnorm + Real.sqrt 2 * |t| by positivity]
      have hrt2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith
  · -- Part 4: N-fold non-stationary-phase IBP decay
    intro a b hab N φ φ'
    have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
    induction N with
    | zero =>
      intro h _ _ _ hh_cont _ _ t _
      simp only [pow_zero, div_one]
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) hab
        (f := fun k => h 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ)))
      have hnorm_eq : ∀ k : ℝ,
          ‖h 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ = ‖h 0 k‖ := by
        intro k
        rw [norm_mul]
        have he : ‖Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ = 1 := by
          have hrew : Complex.I * (t : ℂ) * (φ k : ℂ) = (((t * φ k : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        rw [he, mul_one]
      have h0eq : (⟨0, Nat.lt_succ_self 0⟩ : Fin (0 + 1)) = 0 := rfl
      rw [h0eq]
      simpa only [hnorm_eq] using h1
    | succ n ih =>
      intro h hφ hφ'_ne hφ_cont hh_cont hh_step hh_bd t ht
      have hstep0 := nonstationary_ibp_step a b t ht φ φ' (h 0) (h ⟨1, by omega⟩)
        (by rw [huIcc]; exact hφ) (by rw [huIcc]; exact hφ'_ne)
        (by rw [huIcc]; exact hh_step ⟨0, by omega⟩)
        (by rw [huIcc]; exact hh_cont 0) (by rw [huIcc]; exact hh_cont ⟨1, by omega⟩)
        (by rw [huIcc]; exact hφ_cont)
        (hh_bd ⟨0, by omega⟩).1 (hh_bd ⟨0, by omega⟩).2
      have htail := ih (fun m => h m.succ) hφ hφ'_ne hφ_cont
        (fun m => hh_cont m.succ)
        (fun m k hk => hh_step m.succ k hk)
        (fun m => hh_bd m.succ) t ht
      rw [hstep0, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs]
      have h1 : 1 / |t| * ‖∫ k in a..b, h ⟨1, by omega⟩ k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖ ≤
          1 / |t| * ((∫ k in a..b, ‖h ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ k‖) / |t| ^ n) :=
        mul_le_mul_of_nonneg_left (by simpa using htail) (div_nonneg zero_le_one (abs_nonneg t))
      calc 1 / |t| * ‖∫ k in a..b, h ⟨1, by omega⟩ k * Complex.exp (Complex.I * (t : ℂ) * (φ k : ℂ))‖
          ≤ 1 / |t| * ((∫ k in a..b, ‖h ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ k‖) / |t| ^ n) := h1
        _ = (∫ k in a..b, ‖h ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ k‖) / |t| ^ (n + 1) := by
            rw [pow_succ']; ring

/-! ### Theorem 9: Section 2.2 Thermal Uniform Cutoff Bound `441 |u| P_f / M²` -/

private lemma sum_inv_sq_1d_le (R L : ℕ) (hR : 1 ≤ R) :
    (∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 + |(k : ℝ)| / (R : ℝ))⁻¹ ^ 2) ≤ 1 + 2 * (R : ℝ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos_sum : ∀ n : ℕ,
      (∑ m ∈ Finset.Icc (1 : ℕ) n, (1 + (m : ℝ) / (R : ℝ))⁻¹ ^ 2) ≤
        (R : ℝ) * (1 - (1 + (n : ℝ) / (R : ℝ))⁻¹) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc (1 : ℕ) (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (k + 1) ∉ Finset.Icc (1 : ℕ) k := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hstep : (1 + ((k + 1 : ℕ) : ℝ) / (R : ℝ))⁻¹ ^ 2 ≤
          (R : ℝ) * ((1 + (k : ℝ) / (R : ℝ))⁻¹ - (1 + ((k + 1 : ℕ) : ℝ) / (R : ℝ))⁻¹) := by
        have ha : 0 < 1 + (k : ℝ) / (R : ℝ) := by positivity
        have hb : 0 < 1 + ((k + 1 : ℕ) : ℝ) / (R : ℝ) := by positivity
        have hdiff : (R : ℝ) * ((1 + (k : ℝ) / (R : ℝ))⁻¹ - (1 + ((k + 1 : ℕ) : ℝ) / (R : ℝ))⁻¹) =
            ((1 + (k : ℝ) / (R : ℝ)) * (1 + ((k + 1 : ℕ) : ℝ) / (R : ℝ)))⁻¹ := by
          push_cast
          field_simp [hR_pos.ne', ha.ne', hb.ne']
          ring
        rw [hdiff, sq, ← mul_inv]
        have hab : (1 + (k : ℝ) / (R : ℝ)) * (1 + ((k + 1 : ℕ) : ℝ) / (R : ℝ)) ≤
            (1 + ((k + 1 : ℕ) : ℝ) / (R : ℝ)) * (1 + ((k + 1 : ℕ) : ℝ) / (R : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hb.le
          have h1 : (k : ℝ) / (R : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (R : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hR_pos.le
          linarith
        exact inv_anti₀ (mul_pos ha hb) hab
      linarith
  have h1d_split :
      (∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 + |(k : ℝ)| / (R : ℝ))⁻¹ ^ 2) =
        1 + 2 * (∑ m ∈ Finset.Icc (1 : ℕ) L, (1 + (m : ℝ) / (R : ℝ))⁻¹ ^ 2) := by
    induction L with
    | zero => simp
    | succ k ih =>
      have hset : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
          insert ((k + 1 : ℕ) : ℤ) (insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : ((k + 1 : ℕ) : ℤ) ∉ insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : -((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      have hnat : Finset.Icc (1 : ℕ) (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot3 : (k + 1) ∉ Finset.Icc (1 : ℕ) k := by simp
      rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, hnat, Finset.sum_insert hnot3]
      have habs_pos : |(((k + 1 : ℕ) : ℤ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      have habs_neg : |(((-((k + 1 : ℕ) : ℤ)) : ℤ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [habs_pos, habs_neg]; ring
  rw [h1d_split]
  have htail := hpos_sum L
  have hinv_nn : 0 ≤ (1 + (L : ℝ) / (R : ℝ))⁻¹ := by positivity
  nlinarith

/-- Section 2.2 (`P158–164, P265–282`) thermal-regime uniform cutoff kernel-sum bound
`441 |u| P_f / M²` for arbitrary Schwartz tests (uniform in lattice scale `R ≥ 3` and finite box
`Λ ⊆ [-L, L]³`, directly discharging the kernel sum feeding `finite_ising_local_tilt_cutoff_bound`
and `BulkScalingSystem.cutoff_err` on all Schwartz tests):
1. Elementary 1D integer sum bound: `∑_{|k| ≤ L} (1 + |k|/R)^{-2} ≤ 1 + 2R ≤ 3R` (`R ≥ 1`);
2. For `R ≥ 3`, `ξ / R ≤ 7/6`, `S² = R³ χ`, zero-field kernel `G ≥ 0` with row mass `≤ χ` and
 centered second moment `≤ 6 χ ξ²`, cutoff complement `0 ≤ c_M(j) ≤ |j|² / (M R)²`, and Schwartz
 seminorm `P_f = sup_x (1 + |x|²) |f(x)| ∏_{a=1}³ (1 + |x_a|)²`:
 `∑_{i ∈ Λ} (|f(i/R)| / S) * ∑_{j ∈ Λ} (|u| c_M(j) / S) * G(i, j) ≤ 441 * |u| * P_f / M²`. -/
theorem sec2_thermal_uniform_cutoff_441_bound_proof :
    (∀ (R L : ℕ), 1 ≤ R →
      (∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 + |(k : ℝ)| / (R : ℝ))⁻¹ ^ 2) ≤ 1 + 2 * (R : ℝ) ∧
      (∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 + |(k : ℝ)| / (R : ℝ))⁻¹ ^ 2) ≤ 3 * (R : ℝ)) ∧
    (∀ (R L : ℕ), 3 ≤ R →
      ∀ (Λ : Finset (ℤ × ℤ × ℤ)),
      (∀ i ∈ Λ, i.1 ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ∧
                i.2.1 ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) ∧
                i.2.2 ∈ Finset.Icc (-(L : ℤ)) (L : ℤ)) →
      ∀ (ξ χ S u M P_f : ℝ),
      0 < χ → S ^ 2 = (R : ℝ) ^ 3 * χ → 0 ≤ ξ → ξ / (R : ℝ) ≤ 7 / 6 → 0 < M → 0 ≤ P_f →
      ∀ (G : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ) (c_M : (ℤ × ℤ × ℤ) → ℝ)
        (f : (ℝ × ℝ × ℝ) → ℝ),
      (∀ i ∈ Λ, ∀ j ∈ Λ, 0 ≤ G i j) →
      (∀ i ∈ Λ, (∑ j ∈ Λ, G i j) ≤ χ) →
      (∀ i ∈ Λ, (∑ j ∈ Λ,
        (((j.1 - i.1 : ℤ) : ℝ) ^ 2 + ((j.2.1 - i.2.1 : ℤ) : ℝ) ^ 2 +
          ((j.2.2 - i.2.2 : ℤ) : ℝ) ^ 2) * G i j) ≤ 6 * χ * ξ ^ 2) →
      (∀ j ∈ Λ, 0 ≤ c_M j) →
      (∀ j ∈ Λ, c_M j ≤
        (((j.1 : ℝ) ^ 2 + (j.2.1 : ℝ) ^ 2 + (j.2.2 : ℝ) ^ 2) / (M * (R : ℝ)) ^ 2)) →
      (∀ x : ℝ × ℝ × ℝ,
        (1 + (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * |f x| *
          ((1 + |x.1|) ^ 2 * (1 + |x.2.1|) ^ 2 * (1 + |x.2.2|) ^ 2) ≤ P_f) →
      (∑ i ∈ Λ, (|f ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))| / |S|) *
        (∑ j ∈ Λ, (|u| * c_M j / |S|) * G i j)) ≤ 441 * |u| * P_f / M ^ 2) := by
  refine ⟨fun R L hR => ⟨sum_inv_sq_1d_le R L hR, by
    have h1 := sum_inv_sq_1d_le R L hR
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith⟩, ?_⟩
  intro R L hR Λ hΛ ξ χ S u M P_f hχ hS2 hξ hξR hM hPf G c_M f hG_nn hG_mass hG_mom
    hcM_nn hcM_bd hf_sch
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_sq_pos : 0 < S ^ 2 := by rw [hS2]; positivity
  have hS_abs_sq : |S| * |S| = (R : ℝ) ^ 3 * χ := by rw [← sq, sq_abs, hS2]
  have hS_ne : |S| ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hS_abs_sq; linarith [show (0 : ℝ) < (R : ℝ) ^ 3 * χ by positivity]
  have h6ξ : 6 * (ξ / (R : ℝ)) ^ 2 ≤ 49 / 6 := by
    have hsq : (ξ / (R : ℝ)) ^ 2 ≤ (7 / 6 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hξ hR_pos.le) hξR 2
    nlinarith
  -- Step 1: Bound inner sum over j ∈ Λ for each i ∈ Λ
  have hinner : ∀ i ∈ Λ,
      (∑ j ∈ Λ, c_M j * G i j) ≤
        (2 * χ / M ^ 2) *
          ((((i.1 : ℝ) / (R : ℝ)) ^ 2 + ((i.2.1 : ℝ) / (R : ℝ)) ^ 2 +
            ((i.2.2 : ℝ) / (R : ℝ)) ^ 2) + 6 * (ξ / (R : ℝ)) ^ 2) := by
    intro i hi
    have hpt : ∀ j ∈ Λ, c_M j * G i j ≤
        (2 / (M * (R : ℝ)) ^ 2) *
          (((i.1 : ℝ) ^ 2 + (i.2.1 : ℝ) ^ 2 + (i.2.2 : ℝ) ^ 2) * G i j +
           (((j.1 - i.1 : ℤ) : ℝ) ^ 2 + ((j.2.1 - i.2.1 : ℤ) : ℝ) ^ 2 +
            ((j.2.2 - i.2.2 : ℤ) : ℝ) ^ 2) * G i j) := by
      intro j hj
      have htri : (j.1 : ℝ) ^ 2 + (j.2.1 : ℝ) ^ 2 + (j.2.2 : ℝ) ^ 2 ≤
          2 * ((i.1 : ℝ) ^ 2 + (i.2.1 : ℝ) ^ 2 + (i.2.2 : ℝ) ^ 2) +
          2 * (((j.1 - i.1 : ℤ) : ℝ) ^ 2 + ((j.2.1 - i.2.1 : ℤ) : ℝ) ^ 2 +
               ((j.2.2 - i.2.2 : ℤ) : ℝ) ^ 2) := by
        push_cast
        nlinarith [sq_nonneg ((j.1 : ℝ) - 2 * (i.1 : ℝ)),
          sq_nonneg ((j.2.1 : ℝ) - 2 * (i.2.1 : ℝ)),
          sq_nonneg ((j.2.2 : ℝ) - 2 * (i.2.2 : ℝ))]
      have h1 := mul_le_mul_of_nonneg_right (hcM_bd j hj) (hG_nn i hi j hj)
      have h2 : (((j.1 : ℝ) ^ 2 + (j.2.1 : ℝ) ^ 2 + (j.2.2 : ℝ) ^ 2) / (M * (R : ℝ)) ^ 2) * G i j ≤
          ((2 * ((i.1 : ℝ) ^ 2 + (i.2.1 : ℝ) ^ 2 + (i.2.2 : ℝ) ^ 2) +
            2 * (((j.1 - i.1 : ℤ) : ℝ) ^ 2 + ((j.2.1 - i.2.1 : ℤ) : ℝ) ^ 2 +
                 ((j.2.2 - i.2.2 : ℤ) : ℝ) ^ 2)) / (M * (R : ℝ)) ^ 2) * G i j :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htri (sq_nonneg _)) (hG_nn i hi j hj)
      have h3 : ((2 * ((i.1 : ℝ) ^ 2 + (i.2.1 : ℝ) ^ 2 + (i.2.2 : ℝ) ^ 2) +
            2 * (((j.1 - i.1 : ℤ) : ℝ) ^ 2 + ((j.2.1 - i.2.1 : ℤ) : ℝ) ^ 2 +
                 ((j.2.2 - i.2.2 : ℤ) : ℝ) ^ 2)) / (M * (R : ℝ)) ^ 2) * G i j =
          (2 / (M * (R : ℝ)) ^ 2) *
            (((i.1 : ℝ) ^ 2 + (i.2.1 : ℝ) ^ 2 + (i.2.2 : ℝ) ^ 2) * G i j +
             (((j.1 - i.1 : ℤ) : ℝ) ^ 2 + ((j.2.1 - i.2.1 : ℤ) : ℝ) ^ 2 +
              ((j.2.2 - i.2.2 : ℤ) : ℝ) ^ 2) * G i j) := by ring
      linarith
    calc (∑ j ∈ Λ, c_M j * G i j)
        ≤ ∑ j ∈ Λ, (2 / (M * (R : ℝ)) ^ 2) *
            (((i.1 : ℝ) ^ 2 + (i.2.1 : ℝ) ^ 2 + (i.2.2 : ℝ) ^ 2) * G i j +
             (((j.1 - i.1 : ℤ) : ℝ) ^ 2 + ((j.2.1 - i.2.1 : ℤ) : ℝ) ^ 2 +
              ((j.2.2 - i.2.2 : ℤ) : ℝ) ^ 2) * G i j) := Finset.sum_le_sum hpt
      _ = (2 / (M * (R : ℝ)) ^ 2) *
            (((i.1 : ℝ) ^ 2 + (i.2.1 : ℝ) ^ 2 + (i.2.2 : ℝ) ^ 2) * (∑ j ∈ Λ, G i j) +
             (∑ j ∈ Λ, (((j.1 - i.1 : ℤ) : ℝ) ^ 2 + ((j.2.1 - i.2.1 : ℤ) : ℝ) ^ 2 +
               ((j.2.2 - i.2.2 : ℤ) : ℝ) ^ 2) * G i j)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (2 / (M * (R : ℝ)) ^ 2) *
            (((i.1 : ℝ) ^ 2 + (i.2.1 : ℝ) ^ 2 + (i.2.2 : ℝ) ^ 2) * χ + 6 * χ * ξ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ (hG_mom i hi)) (by positivity)
            exact mul_le_mul_of_nonneg_left (hG_mass i hi) (by positivity)
      _ = (2 * χ / M ^ 2) *
            ((((i.1 : ℝ) / (R : ℝ)) ^ 2 + ((i.2.1 : ℝ) / (R : ℝ)) ^ 2 +
              ((i.2.2 : ℝ) / (R : ℝ)) ^ 2) + 6 * (ξ / (R : ℝ)) ^ 2) := by
            field_simp [hM.ne', hR_pos.ne']
  -- Step 2: Bound each i-term by `(49 / 3) * |u| * P_f / (M^2 * R^3) * ∏_a (1 + |i_a|/R)^{-2}`
  let w1d : ℤ → ℝ := fun k => (1 + |(k : ℝ)| / (R : ℝ))⁻¹ ^ 2
  have hterm : ∀ i ∈ Λ,
      (|f ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))| / |S|) *
        (∑ j ∈ Λ, (|u| * c_M j / |S|) * G i j) ≤
      (49 / 3 * |u| * P_f / (M ^ 2 * (R : ℝ) ^ 3)) * (w1d i.1 * w1d i.2.1 * w1d i.2.2) := by
    intro i hi
    set x : ℝ × ℝ × ℝ := ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    have hpull : (∑ j ∈ Λ, (|u| * c_M j / |S|) * G i j) =
        (|u| / |S|) * (∑ j ∈ Λ, c_M j * G i j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull]
    have h1 : (|f x| / |S|) * ((|u| / |S|) * ∑ j ∈ Λ, c_M j * G i j) =
        (|u| / ((R : ℝ) ^ 3 * χ)) * |f x| * ∑ j ∈ Λ, c_M j * G i j := by
      have hss : |S| * |S| = (R : ℝ) ^ 3 * χ := hS_abs_sq
      calc (|f x| / |S|) * ((|u| / |S|) * ∑ j ∈ Λ, c_M j * G i j)
          = (|u| / (|S| * |S|)) * |f x| * ∑ j ∈ Λ, c_M j * G i j := by ring
        _ = (|u| / ((R : ℝ) ^ 3 * χ)) * |f x| * ∑ j ∈ Λ, c_M j * G i j := by rw [hss]
    rw [h1]
    have h2 : (|u| / ((R : ℝ) ^ 3 * χ)) * |f x| * (∑ j ∈ Λ, c_M j * G i j) ≤
        (|u| / ((R : ℝ) ^ 3 * χ)) * |f x| *
          ((2 * χ / M ^ 2) * ((x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) + 6 * (ξ / (R : ℝ)) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hinner i hi) (by positivity)
    have h3 : (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) + 6 * (ξ / (R : ℝ)) ^ 2 ≤
        (49 / 6 : ℝ) * (1 + (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) := by
      have hsq_nn : 0 ≤ x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 := by positivity
      linarith
    have h4 : (1 + (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * |f x| ≤
        P_f * (w1d i.1 * w1d i.2.1 * w1d i.2.2) := by
      have hden_pos : 0 < (1 + |x.1|) ^ 2 * (1 + |x.2.1|) ^ 2 * (1 + |x.2.2|) ^ 2 := by positivity
      have hsch := hf_sch x
      have hw_eq : w1d i.1 * w1d i.2.1 * w1d i.2.2 =
          ((1 + |x.1|) ^ 2 * (1 + |x.2.1|) ^ 2 * (1 + |x.2.2|) ^ 2)⁻¹ := by
        dsimp [w1d, x]
        rw [abs_div, abs_div, abs_div, abs_of_pos hR_pos]
        simp only [inv_pow, mul_inv]
      rw [hw_eq, ← div_eq_mul_inv]
      exact (le_div_iff₀ hden_pos).mpr hsch
    have hrew : (|u| / ((R : ℝ) ^ 3 * χ)) * |f x| *
          ((2 * χ / M ^ 2) * ((49 / 6 : ℝ) * (1 + (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)))) =
        (49 / 3 * |u| / (M ^ 2 * (R : ℝ) ^ 3)) * ((1 + (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * |f x|) := by
      field_simp [hχ.ne', hM.ne', hR_pos.ne']; ring
    calc (|u| / ((R : ℝ) ^ 3 * χ)) * |f x| * ∑ j ∈ Λ, c_M j * G i j
        ≤ (|u| / ((R : ℝ) ^ 3 * χ)) * |f x| *
            ((2 * χ / M ^ 2) * ((x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) + 6 * (ξ / (R : ℝ)) ^ 2)) := h2
      _ ≤ (|u| / ((R : ℝ) ^ 3 * χ)) * |f x| *
            ((2 * χ / M ^ 2) * ((49 / 6 : ℝ) * (1 + (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
      _ = (49 / 3 * |u| / (M ^ 2 * (R : ℝ) ^ 3)) *
            ((1 + (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * |f x|) := hrew
      _ ≤ (49 / 3 * |u| / (M ^ 2 * (R : ℝ) ^ 3)) * (P_f * (w1d i.1 * w1d i.2.1 * w1d i.2.2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (49 / 3 * |u| * P_f / (M ^ 2 * (R : ℝ) ^ 3)) * (w1d i.1 * w1d i.2.1 * w1d i.2.2) := by
          ring
  -- Step 3: Sum over Λ ⊆ [-L, L]³ and apply the 1D sum bound cubed (`(3 R)^3 = 27 R^3`)
  let I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hsub : Λ ⊆ I ×ˢ (I ×ˢ I) := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hΛ i hi
    exact Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr ⟨h2, h3⟩⟩
  have hsum_box : (∑ i ∈ I ×ˢ (I ×ˢ I), w1d i.1 * w1d i.2.1 * w1d i.2.2) =
      (∑ k ∈ I, w1d k) ^ 3 := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have h1d_le : (∑ k ∈ I, w1d k) ≤ 3 * (R : ℝ) := by
    have h1 := sum_inv_sq_1d_le R L (by omega)
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
    dsimp [I, w1d]; linarith
  have h3d_le : (∑ i ∈ Λ, w1d i.1 * w1d i.2.1 * w1d i.2.2) ≤ 27 * (R : ℝ) ^ 3 := by
    have hle1 : (∑ i ∈ Λ, w1d i.1 * w1d i.2.1 * w1d i.2.2) ≤
        ∑ i ∈ I ×ˢ (I ×ˢ I), w1d i.1 * w1d i.2.1 * w1d i.2.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by dsimp [w1d]; positivity
    rw [hsum_box] at hle1
    have hpow : (∑ k ∈ I, w1d k) ^ 3 ≤ (3 * (R : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => by dsimp [w1d]; positivity) h1d_le 3
    nlinarith
  calc (∑ i ∈ Λ, (|f ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))| / |S|) *
          (∑ j ∈ Λ, (|u| * c_M j / |S|) * G i j))
      ≤ ∑ i ∈ Λ, (49 / 3 * |u| * P_f / (M ^ 2 * (R : ℝ) ^ 3)) *
          (w1d i.1 * w1d i.2.1 * w1d i.2.2) := Finset.sum_le_sum hterm
    _ = (49 / 3 * |u| * P_f / (M ^ 2 * (R : ℝ) ^ 3)) *
          (∑ i ∈ Λ, w1d i.1 * w1d i.2.1 * w1d i.2.2) := (Finset.mul_sum _ _ _).symm
    _ ≤ (49 / 3 * |u| * P_f / (M ^ 2 * (R : ℝ) ^ 3)) * (27 * (R : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left h3d_le (by positivity)
    _ = 441 * |u| * P_f / M ^ 2 := by field_simp [hM.ne', hR_pos.ne']; ring

/-! ### Theorem 10: Section 5.4 Exact Pair Eq. (5.4) & Velocity-Partition Cook Limit -/

private lemma word_move_right_err {α : Type*} (W : List α → ℂ) (a : α) (L1 L2 R : List α)
    (η : ℝ)
    (hswap : ∀ P Q : List α, P.length + Q.length + 2 = L1.length + 1 + L2.length + R.length →
      ∀ x ∈ L2, ‖W (P ++ a :: x :: Q) - W (P ++ x :: a :: Q)‖ ≤ η) :
    ‖W (L1 ++ a :: (L2 ++ R)) - W ((L1 ++ L2) ++ a :: R)‖ ≤ (L2.length : ℝ) * η := by
  induction L2 generalizing L1 with
  | nil => simp
  | cons x rest ih =>
    simp only [List.length_cons, List.cons_append]
    have h1 : ‖W (L1 ++ a :: x :: (rest ++ R)) - W (L1 ++ x :: a :: (rest ++ R))‖ ≤ η :=
      hswap L1 (rest ++ R) (by simp; omega) x (by simp)
    have h2 : ‖W ((L1 ++ [x]) ++ a :: (rest ++ R)) - W (((L1 ++ [x]) ++ rest) ++ a :: R)‖ ≤
        (rest.length : ℝ) * η :=
      ih (L1 ++ [x]) (fun P Q hlen y hy =>
        hswap P Q (by simp at hlen ⊢; omega) y (by simp [hy]))
    have heq1 : (L1 ++ [x]) ++ a :: (rest ++ R) = L1 ++ x :: a :: (rest ++ R) := by
      simp [List.append_assoc]
    have heq2 : ((L1 ++ [x]) ++ rest) ++ a :: R = (L1 ++ x :: rest) ++ a :: R := by
      simp [List.append_assoc]
    rw [heq1, heq2] at h2
    have htri := norm_sub_le_norm_sub_add_norm_sub (W (L1 ++ a :: x :: (rest ++ R)))
      (W (L1 ++ x :: a :: (rest ++ R))) (W ((L1 ++ x :: rest) ++ a :: R))
    push_cast; linarith

/-- Section 5.4 (`P1241–1260, P1297–1309`) kinematic pair exclusion Eq. (5.4), vacuum-line scalar
extraction, finite-word-length unbounded-domain scalar-swap Wick contraction (no operator-norm
bound `M`), and finite velocity-patch multilinear Cook inner-product/norm convergence:
1. **Eq. (5.4) kinematic mass-interval exclusion (`P1241–1260`):** for any open mass interval
 `(a, b)` with `0 < a` and `b - a < m`, any two future-timelike momenta `k, l` with
 `a² < k², l² < b²` satisfy `(k - l)² < m²` (spectral-support localization to the vacuum line
 is not part of this theorem).
2. **Vacuum-line scalar extraction:** given `‖Ω‖ = 1` and `B_adj (C Ω) = c • Ω`, proves
 `B_adj (C Ω) = ⟨B Ω, C Ω⟩ • Ω`.
3. **Finite-word-length unbounded-domain scalar-swap Wick contraction (`P1297–1309`):** for ANY
 complex functional `W : List α → ℂ` on finite words (no bounded-operator norm required) with
 adjacent swap errors `≤ η` bounded ONLY over finite word lengths (`P.length + Q.length + 2 =
 L_B.length + 1 + L_C.length` for unmatched annihilation, and `P.length + Q.length + 2 ≤
 2 * pairs.length` for `r`-pair contraction):
 - Unmatched bra annihilation (including unequal particle counts): `‖W (L_B ++ b :: L_C)‖ ≤ |L_C| η`;
 - Matched `r`-pair contraction with `W [] = 1` and `‖val_i‖ ≤ K` (`1 ≤ K`):
 `‖W (bra_list ++ ket_list) - ∏_i val_i‖ ≤ 2 r² K^r η`.
4. **Velocity-partition multilinear Cook inner-product & equal-sum norm convergence (`P1297–1309`):**
 under the stated matching alternatives and error rate `η(t)`, proves
 `‖⟨cook_B t, cook_C t⟩ - r! * bosonicSymInner ψ φ‖ ≤ P^{2r} C_pair η(t)`, and passing
 `η(t) → 0` along any filter `l` (both `Filter.atTop` and `Filter.atBot`) derives
 `⟨cook_B t, cook_C t⟩ → r! * bosonicSymInner ψ φ` and (when `cook_B = cook_C`)
 `‖cook_B t‖ → √((r! * bosonicSymInner ψ φ).re)` (identification on all of
 `HaagRuelleSystem.DenseSub` is not part of this theorem). -/
theorem sec5_exact_pair_and_velocity_partition_cook_limit_proof :
    (∀ (m a b : ℝ) (k l : MinkowskiVec),
       0 < m → 0 < a → a < b → b - a < m →
       k.IsFutureTimelike → l.IsFutureTimelike →
       a ^ 2 < k.normSq → k.normSq < b ^ 2 →
       a ^ 2 < l.normSq → l.normSq < b ^ 2 →
       (k.sub l).normSq < m ^ 2) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       (Ω : H), ‖Ω‖ = 1 →
       ∀ (B B_adj C : H →L[ℂ] H),
       (∀ x y : H, @inner ℂ H _ (B x) y = @inner ℂ H _ x (B_adj y)) →
       (∃ c : ℂ, B_adj (C Ω) = c • Ω) →
       B_adj (C Ω) = @inner ℂ H _ (B Ω) (C Ω) • Ω) ∧
    ((∀ {α : Type*} (W : List α → ℂ) (b : α) (L_B L_C : List α) (η : ℝ),
       W ((L_B ++ L_C) ++ [b]) = 0 →
       (∀ P Q : List α, P.length + Q.length + 2 = L_B.length + 1 + L_C.length →
         ∀ x ∈ L_C, ‖W (P ++ b :: x :: Q) - W (P ++ x :: b :: Q)‖ ≤ η) →
       ‖W (L_B ++ b :: L_C)‖ ≤ (L_C.length : ℝ) * η) ∧
     (∀ {α : Type*} (W : List α → ℂ) (K η : ℝ), 1 ≤ K → 0 ≤ η → W [] = 1 →
       ∀ (pairs : List (α × α × ℂ)),
       (∀ p ∈ pairs, ‖p.2.2‖ ≤ K) →
       (∀ p ∈ pairs, ∀ L : List α, L.length + 2 ≤ 2 * pairs.length →
         W (L ++ [p.1, p.2.1]) = p.2.2 * W L) →
       (∀ i j : Fin pairs.length, i ≠ j → ∀ P Q : List α,
         P.length + Q.length + 2 ≤ 2 * pairs.length →
         ‖W (P ++ (pairs.get i).1 :: (pairs.get j).2.1 :: Q) -
           W (P ++ (pairs.get j).2.1 :: (pairs.get i).1 :: Q)‖ ≤ η) →
       (∀ i j : Fin pairs.length, i ≠ j → ∀ P Q : List α,
         P.length + Q.length + 2 ≤ 2 * pairs.length →
         ‖W (P ++ (pairs.get i).2.1 :: (pairs.get j).2.1 :: Q) -
           W (P ++ (pairs.get j).2.1 :: (pairs.get i).2.1 :: Q)‖ ≤ η) →
       ‖W ((pairs.map Prod.fst).reverse ++ pairs.map (fun p => p.2.1)) -
         (pairs.map (fun p => p.2.2)).prod‖ ≤
         (2 * (pairs.length : ℝ) ^ 2 * K ^ pairs.length) * η)) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       {r P : ℕ} (ψ φ : Fin r → H) (ψ_p φ_p : Fin r → Fin P → H),
       (∀ i : Fin r, ψ i = ∑ a : Fin P, ψ_p i a) →
       (∀ i : Fin r, φ i = ∑ b : Fin P, φ_p i b) →
       ∀ (B_term C_term : ℝ → (Fin r → Fin P) → H) (C_pair : ℝ) (η : ℝ → ℝ),
       0 ≤ C_pair → (∀ t, 0 ≤ η t) →
       (∀ (t : ℝ) (α β : Fin r → Fin P),
         (∃ σ : Equiv.Perm (Fin r),
           ‖@inner ℂ H _ (B_term t α) (C_term t β) -
             ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (σ i) (β (σ i)))‖ ≤ C_pair * η t ∧
           ∀ τ : Equiv.Perm (Fin r), τ ≠ σ →
             (∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (τ i) (β (τ i)))) = 0) ∨
         (‖@inner ℂ H _ (B_term t α) (C_term t β)‖ ≤ C_pair * η t ∧
           ∀ τ : Equiv.Perm (Fin r),
             (∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (τ i) (β (τ i)))) = 0)) →
       let cook_B : ℝ → H := fun t => ∑ α : Fin r → Fin P, B_term t α
       let cook_C : ℝ → H := fun t => ∑ β : Fin r → Fin P, C_term t β
       (∀ t : ℝ,
         ‖@inner ℂ H _ (cook_B t) (cook_C t) -
           ((Nat.factorial r : ℝ) : ℂ) * bosonicSymInner ψ φ‖ ≤
           ((P : ℝ) ^ (2 * r) * C_pair) * η t) ∧
       (∀ (l : Filter ℝ), Filter.Tendsto η l (nhds 0) →
         Filter.Tendsto (fun t => @inner ℂ H _ (cook_B t) (cook_C t)) l
           (nhds (((Nat.factorial r : ℝ) : ℂ) * bosonicSymInner ψ φ)) ∧
         (cook_B = cook_C →
           Filter.Tendsto (fun t => ‖cook_B t‖) l
             (nhds (Real.sqrt ((((Nat.factorial r : ℝ) : ℂ) * bosonicSymInner ψ φ).re)))))) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- Part 1: Eq. (5.4) mass-interval exclusion via minkowski_reverse_cauchy_schwarz
    intro m a b k l hm ha hab hlen hk hl hka hkb hla hlb
    have hrev := minkowski_reverse_cauchy_schwarz k l hk hl
    have hk_lo : a < Real.sqrt k.normSq := by
      have h1 : Real.sqrt (a ^ 2) < Real.sqrt k.normSq :=
        Real.sqrt_lt_sqrt (sq_nonneg a) hka
      rwa [Real.sqrt_sq ha.le] at h1
    have hk_hi : Real.sqrt k.normSq < b := by
      have h1 : Real.sqrt k.normSq < Real.sqrt (b ^ 2) :=
        Real.sqrt_lt_sqrt (le_of_lt (lt_trans (sq_pos_of_pos ha) hka)) hkb
      rwa [Real.sqrt_sq (by linarith)] at h1
    have hl_lo : a < Real.sqrt l.normSq := by
      have h1 : Real.sqrt (a ^ 2) < Real.sqrt l.normSq :=
        Real.sqrt_lt_sqrt (sq_nonneg a) hla
      rwa [Real.sqrt_sq ha.le] at h1
    have hl_hi : Real.sqrt l.normSq < b := by
      have h1 : Real.sqrt l.normSq < Real.sqrt (b ^ 2) :=
        Real.sqrt_lt_sqrt (le_of_lt (lt_trans (sq_pos_of_pos ha) hla)) hlb
      rwa [Real.sqrt_sq (by linarith)] at h1
    have hdiff_abs : |Real.sqrt k.normSq - Real.sqrt l.normSq| < m := by
      rw [abs_lt]; constructor <;> linarith
    have hsq_lt : (Real.sqrt k.normSq - Real.sqrt l.normSq) ^ 2 < m ^ 2 := by
      rw [← sq_abs]
      exact sq_lt_sq' (by linarith [abs_nonneg (Real.sqrt k.normSq - Real.sqrt l.normSq)]) hdiff_abs
    linarith
  · -- Part 2: Vacuum-projection scalar extraction for Eq. (5.4)
    intro H _ _ Ω hΩ B B_adj C hadj ⟨c, hc⟩
    have hc_eq : c = @inner ℂ H _ (B Ω) (C Ω) := by
      rw [hadj Ω (C Ω), hc, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ]
      simp
    rw [hc, hc_eq]
  · -- Part 3a: Unbounded-domain unmatched bra annihilation via bounded-length scalar word swaps
    intro α W b L_B L_C η hkill hswap
    have h := word_move_right_err W b L_B L_C [] η
      (fun P Q hlen x hx => hswap P Q (by simp at hlen; omega) x hx)
    rw [List.append_nil, hkill, sub_zero] at h
    exact h
  · -- Part 3b: Unbounded-domain matched r-pair vacuum-string Wick contraction (bounded word length)
    intro α W K η hK hη hW0 pairs
    have hK0 : 0 ≤ K := by linarith
    induction pairs with
    | nil =>
      intro _ _ _ _
      simp [hW0]
    | cons p rest ih =>
      intro hval hpair hswap_bc hswap_cc
      simp only [List.map_cons, List.reverse_cons, List.prod_cons, List.length_cons]
      let B_rest := (rest.map Prod.fst).reverse
      let C_rest := rest.map (fun q => q.2.1)
      have hsw_c : ∀ P Q : List α,
          P.length + Q.length + 2 = (B_rest ++ [p.1]).length + 1 + C_rest.length + ([] : List α).length →
          ∀ x ∈ C_rest, ‖W (P ++ p.2.1 :: x :: Q) - W (P ++ x :: p.2.1 :: Q)‖ ≤ η := by
        intro P Q hlen x hx
        rw [List.mem_map] at hx; obtain ⟨q, hq, rfl⟩ := hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        have hj_lt : j + 1 < (p :: rest).length := by simp; omega
        have hne : (⟨0, by simp⟩ : Fin (p :: rest).length) ≠ ⟨j + 1, hj_lt⟩ := by
          intro h; simp at h
        have hlen' : P.length + Q.length + 2 ≤ 2 * (p :: rest).length := by
          simp [B_rest, C_rest] at hlen ⊢; omega
        simpa using hswap_cc ⟨0, by simp⟩ ⟨j + 1, hj_lt⟩ hne P Q hlen'
      have hsw_b : ∀ P Q : List α,
          P.length + Q.length + 2 = B_rest.length + 1 + C_rest.length + ([p.2.1] : List α).length →
          ∀ x ∈ C_rest, ‖W (P ++ p.1 :: x :: Q) - W (P ++ x :: p.1 :: Q)‖ ≤ η := by
        intro P Q hlen x hx
        rw [List.mem_map] at hx; obtain ⟨q, hq, rfl⟩ := hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        have hj_lt : j + 1 < (p :: rest).length := by simp; omega
        have hne : (⟨0, by simp⟩ : Fin (p :: rest).length) ≠ ⟨j + 1, hj_lt⟩ := by
          intro h; simp at h
        have hlen' : P.length + Q.length + 2 ≤ 2 * (p :: rest).length := by
          simp [B_rest, C_rest] at hlen ⊢; omega
        simpa using hswap_bc ⟨0, by simp⟩ ⟨j + 1, hj_lt⟩ hne P Q hlen'
      have herr_c : ‖W ((B_rest ++ [p.1]) ++ p.2.1 :: C_rest) -
          W (B_rest ++ p.1 :: (C_rest ++ [p.2.1]))‖ ≤ (rest.length : ℝ) * η := by
        have h1 := word_move_right_err W p.2.1 (B_rest ++ [p.1]) C_rest [] η hsw_c
        have heq1 : ((B_rest ++ [p.1]) ++ C_rest) ++ [p.2.1] =
            B_rest ++ p.1 :: (C_rest ++ [p.2.1]) := by simp [List.append_assoc]
        simpa [heq1, C_rest] using h1
      have herr_b : ‖W (B_rest ++ p.1 :: (C_rest ++ [p.2.1])) -
          p.2.2 * W (B_rest ++ C_rest)‖ ≤ (rest.length : ℝ) * η := by
        have h1 := word_move_right_err W p.1 B_rest C_rest [p.2.1] η hsw_b
        have hlen_p : (B_rest ++ C_rest).length + 2 ≤ 2 * (p :: rest).length := by
          simp [B_rest, C_rest]; omega
        have h2 : W ((B_rest ++ C_rest) ++ [p.1, p.2.1]) = p.2.2 * W (B_rest ++ C_rest) :=
          hpair p (by simp) (B_rest ++ C_rest) hlen_p
        rw [h2] at h1
        simpa only [C_rest, List.length_map] using h1
      have hih := ih
        (fun q hq => hval q (by simp [hq]))
        (fun q hq L hL => hpair q (by simp [hq]) L (by simp at hL ⊢; omega))
        (fun i j hij P Q hlen => by
          have hi : i.1 + 1 < (p :: rest).length := by simp
          have hj : j.1 + 1 < (p :: rest).length := by simp
          have hne : (⟨i.1 + 1, hi⟩ : Fin (p :: rest).length) ≠ ⟨j.1 + 1, hj⟩ := by
            intro h; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h)
          have hlen' : P.length + Q.length + 2 ≤ 2 * (p :: rest).length := by simp; omega
          simpa using hswap_bc ⟨i.1 + 1, hi⟩ ⟨j.1 + 1, hj⟩ hne P Q hlen')
        (fun i j hij P Q hlen => by
          have hi : i.1 + 1 < (p :: rest).length := by simp
          have hj : j.1 + 1 < (p :: rest).length := by simp
          have hne : (⟨i.1 + 1, hi⟩ : Fin (p :: rest).length) ≠ ⟨j.1 + 1, hj⟩ := by
            intro h; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h)
          have hlen' : P.length + Q.length + 2 ≤ 2 * (p :: rest).length := by simp; omega
          simpa using hswap_cc ⟨i.1 + 1, hi⟩ ⟨j.1 + 1, hj⟩ hne P Q hlen')
      set P_rest : ℂ := (rest.map (fun q => q.2.2)).prod
      have hdecomp : W ((B_rest ++ [p.1]) ++ p.2.1 :: C_rest) - p.2.2 * P_rest =
          (W ((B_rest ++ [p.1]) ++ p.2.1 :: C_rest) - W (B_rest ++ p.1 :: (C_rest ++ [p.2.1]))) +
          (W (B_rest ++ p.1 :: (C_rest ++ [p.2.1])) - p.2.2 * W (B_rest ++ C_rest)) +
          p.2.2 * (W (B_rest ++ C_rest) - P_rest) := by ring
      have hpart3 : ‖p.2.2 * (W (B_rest ++ C_rest) - P_rest)‖ ≤
          2 * (rest.length : ℝ) ^ 2 * K ^ (rest.length + 1) * η := by
        rw [norm_mul]
        calc ‖p.2.2‖ * ‖W (B_rest ++ C_rest) - P_rest‖
            ≤ K * ((2 * (rest.length : ℝ) ^ 2 * K ^ rest.length) * η) :=
              mul_le_mul (hval p (by simp)) hih (norm_nonneg _) hK0
          _ = 2 * (rest.length : ℝ) ^ 2 * K ^ (rest.length + 1) * η := by rw [pow_succ]; ring
      have hK_pow : (1 : ℝ) ≤ K ^ (rest.length + 1) := one_le_pow₀ hK
      have hstep_sum : 2 * (rest.length : ℝ) * η + 2 * (rest.length : ℝ) ^ 2 * K ^ (rest.length + 1) * η ≤
          (2 * ((rest.length + 1 : ℕ) : ℝ) ^ 2 * K ^ (rest.length + 1)) * η := by
        have h1 : 2 * (rest.length : ℝ) * η ≤ 2 * (rest.length : ℝ) * K ^ (rest.length + 1) * η := by
          have hnn : 0 ≤ 2 * (rest.length : ℝ) * η := by positivity
          nlinarith
        have h2 : (rest.length : ℝ) + (rest.length : ℝ) ^ 2 ≤ ((rest.length + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) rest.length]
        have hnn : 0 ≤ 2 * K ^ (rest.length + 1) * η := by positivity
        nlinarith
      change ‖W ((B_rest ++ [p.1]) ++ p.2.1 :: C_rest) - p.2.2 * P_rest‖ ≤ _
      rw [hdecomp]
      have htri1 := norm_add_le
        ((W ((B_rest ++ [p.1]) ++ p.2.1 :: C_rest) - W (B_rest ++ p.1 :: (C_rest ++ [p.2.1]))) +
         (W (B_rest ++ p.1 :: (C_rest ++ [p.2.1])) - p.2.2 * W (B_rest ++ C_rest)))
        (p.2.2 * (W (B_rest ++ C_rest) - P_rest))
      have htri2 := norm_add_le
        (W ((B_rest ++ [p.1]) ++ p.2.1 :: C_rest) - W (B_rest ++ p.1 :: (C_rest ++ [p.2.1])))
        (W (B_rest ++ p.1 :: (C_rest ++ [p.2.1])) - p.2.2 * W (B_rest ++ C_rest))
      linarith
  · -- Part 4: Velocity-partition multilinear expansion + #59 permanent → Cook inner/norm limit
    intro H _ _ r P ψ φ ψ_p φ_p hψ_sum hφ_sum B_term C_term C_pair η hC_nn hη_nn hcase cook_B cook_C
    -- Express `r! * bosonicSymInner ψ φ` as `∑_α ∑_β ∑_σ ∏_i ⟨ψ_p i (α i), φ_p (σ i) (β (σ i))⟩`
    have hperm_expand :
        ((Nat.factorial r : ℝ) : ℂ) * bosonicSymInner ψ φ =
          ∑ α : Fin r → Fin P, ∑ β : Fin r → Fin P, ∑ σ : Equiv.Perm (Fin r),
            ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (σ i) (β (σ i))) := by
      rw [(sec5_bosonic_fock_permanent_pairing.1 ψ φ).2]
      have hper_σ : ∀ σ : Equiv.Perm (Fin r),
          (∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (σ i))) =
            ∑ α : Fin r → Fin P, ∑ β : Fin r → Fin P,
              ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (σ i) (β (σ i))) := by
        intro σ
        have hstep1 : ∀ i : Fin r,
            @inner ℂ H _ (ψ i) (φ (σ i)) =
              ∑ a : Fin P, ∑ b : Fin P, @inner ℂ H _ (ψ_p i a) (φ_p (σ i) b) := by
          intro i
          rw [hψ_sum i, hφ_sum (σ i), sum_inner]
          exact Finset.sum_congr rfl fun a _ => inner_sum _ _ _
        simp_rw [hstep1]
        have hprod1 := Fintype.prod_sum (fun (i : Fin r) (a : Fin P) =>
          ∑ b : Fin P, @inner ℂ H _ (ψ_p i a) (φ_p (σ i) b))
        rw [hprod1]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hprod2 := Fintype.prod_sum (fun (i : Fin r) (b : Fin P) =>
          @inner ℂ H _ (ψ_p i (α i)) (φ_p (σ i) b))
        rw [hprod2]
        let eqv : (Fin r → Fin P) ≃ (Fin r → Fin P) :=
          { toFun := fun β' => β' ∘ σ.symm
            invFun := fun β => β ∘ σ
            left_inv := fun β' => by funext i; simp
            right_inv := fun β => by funext i; simp }
        refine Fintype.sum_equiv eqv _ _ fun β' => ?_
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [eqv]
      simp_rw [hper_σ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
    have hfin_err : ∀ t : ℝ,
        ‖@inner ℂ H _ (cook_B t) (cook_C t) -
          ((Nat.factorial r : ℝ) : ℂ) * bosonicSymInner ψ φ‖ ≤
          ((P : ℝ) ^ (2 * r) * C_pair) * η t := by
      intro t
      have hinner_exp : @inner ℂ H _ (cook_B t) (cook_C t) =
          ∑ α : Fin r → Fin P, ∑ β : Fin r → Fin P, @inner ℂ H _ (B_term t α) (C_term t β) := by
        dsimp [cook_B, cook_C]
        rw [sum_inner]
        exact Finset.sum_congr rfl fun α _ => inner_sum _ _ _
      rw [hinner_exp, hperm_expand, ← Finset.sum_sub_distrib]
      have hsub_in : (∑ α : Fin r → Fin P,
            ((∑ β : Fin r → Fin P, @inner ℂ H _ (B_term t α) (C_term t β)) -
             (∑ β : Fin r → Fin P, ∑ σ : Equiv.Perm (Fin r),
               ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (σ i) (β (σ i)))))) =
          ∑ α : Fin r → Fin P, ∑ β : Fin r → Fin P,
            (@inner ℂ H _ (B_term t α) (C_term t β) -
             ∑ σ : Equiv.Perm (Fin r),
               ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (σ i) (β (σ i)))) :=
        Finset.sum_congr rfl fun α _ => (Finset.sum_sub_distrib _ _).symm
      rw [hsub_in]
      have hpt : ∀ α β : Fin r → Fin P,
          ‖@inner ℂ H _ (B_term t α) (C_term t β) -
            ∑ σ : Equiv.Perm (Fin r),
              ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (σ i) (β (σ i)))‖ ≤ C_pair * η t := by
        intro α β
        rcases hcase t α β with ⟨σ, hbd, hother⟩ | ⟨hbd, hall0⟩
        · have hsum_eq : (∑ τ : Equiv.Perm (Fin r),
              ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (τ i) (β (τ i)))) =
              ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (σ i) (β (σ i))) := by
            rw [Finset.sum_eq_single σ]
            · intro τ _ hne; exact hother τ hne
            · intro h; exact absurd (Finset.mem_univ σ) h
          rw [hsum_eq]; exact hbd
        · have hsum0 : (∑ τ : Equiv.Perm (Fin r),
              ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (τ i) (β (τ i)))) = 0 :=
            Finset.sum_eq_zero fun τ _ => hall0 τ
          rw [hsum0, sub_zero]; exact hbd
      calc ‖∑ α : Fin r → Fin P, ∑ β : Fin r → Fin P,
              (@inner ℂ H _ (B_term t α) (C_term t β) -
               ∑ σ : Equiv.Perm (Fin r),
                 ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (σ i) (β (σ i))))‖
          ≤ ∑ α : Fin r → Fin P, ‖∑ β : Fin r → Fin P,
              (@inner ℂ H _ (B_term t α) (C_term t β) -
               ∑ σ : Equiv.Perm (Fin r),
                 ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (σ i) (β (σ i))))‖ := norm_sum_le _ _
        _ ≤ ∑ α : Fin r → Fin P, ∑ β : Fin r → Fin P,
              ‖@inner ℂ H _ (B_term t α) (C_term t β) -
               ∑ σ : Equiv.Perm (Fin r),
                 ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (σ i) (β (σ i)))‖ :=
            Finset.sum_le_sum fun α _ => norm_sum_le _ _
        _ ≤ ∑ _α : Fin r → Fin P, ∑ _β : Fin r → Fin P, (C_pair * η t) :=
            Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hpt α β
        _ = ((P : ℝ) ^ (2 * r) * C_pair) * η t := by
            simp [Fintype.card_fin, two_mul]; ring
    refine ⟨hfin_err, ?_⟩
    intro l hη_lim
    set L : ℂ := ((Nat.factorial r : ℝ) : ℂ) * bosonicSymInner ψ φ
    have htend_inner : Filter.Tendsto (fun t => @inner ℂ H _ (cook_B t) (cook_C t)) l (nhds L) := by
      have h0 : Filter.Tendsto (fun t => ((P : ℝ) ^ (2 * r) * C_pair) * η t) l (nhds 0) := by
        simpa using hη_lim.const_mul ((P : ℝ) ^ (2 * r) * C_pair)
      have hnorm0 : Filter.Tendsto (fun t => ‖@inner ℂ H _ (cook_B t) (cook_C t) - L‖) l (nhds 0) :=
        squeeze_zero (fun t => norm_nonneg _) hfin_err h0
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0
    refine ⟨htend_inner, ?_⟩
    intro heq
    rw [heq] at htend_inner
    have hre : Filter.Tendsto (fun t => (@inner ℂ H _ (cook_C t) (cook_C t)).re) l (nhds L.re) :=
      Complex.continuous_re.continuousAt.tendsto.comp htend_inner
    have hsq_eq : (fun t => (@inner ℂ H _ (cook_C t) (cook_C t)).re) = fun t => ‖cook_C t‖ ^ 2 := by
      funext t
      have h1 : @inner ℂ H _ (cook_C t) (cook_C t) = ((‖cook_C t‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [h1, Complex.ofReal_re]
    rw [hsq_eq] at hre
    have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hre
    rw [heq]
    refine hrt.congr fun t => ?_
    exact Real.sqrt_sq (norm_nonneg (cook_C t))

end IsingStableParticles.Proofs
