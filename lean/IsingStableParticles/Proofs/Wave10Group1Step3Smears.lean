-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.Wave2Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import IsingStableParticles.Proofs.FiniteIsing
import IsingStableParticles.Proofs.Wave2FiniteIsingBridge
import IsingStableParticles.Proofs.Wave3SpectralAndIsing
import IsingStableParticles.Proofs.Wave9PieceABulkMatch

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.HeineCantor

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators

/-!
# Section 2, Step 3: actual lattice smears on free cubes and their limits (`P232–280`)

One standalone theorem, `sec2_group1_actual_lattice_smears_bounds_and_cutoff_proof`, for the smears
`X_{R,S}(f)(σ) = S⁻¹ ∑_i f(i / R) σ_i` of the free nearest-neighbor Ising model on `Q_n(0) ⊆ ℤ³`:

1. log-Laplace, variance and second-moment bounds on every finite cube;
2. passage of these bounds, and of the characteristic function, to a law on `ℤ³ → Bool`;
3. convergence of Riemann sums on the mesh `ℤ³ / R`, with the mesh `L²` and `L¹` limits;
4. the cutoff coupling for `u ≥ 0`, with an exponentially small error uniform in the volume and the scale.

The premises are the correlation inequality `[DSS, Cor. 1.3]` (as a kernel bound along a field
tilt), the row-sum and decay bounds of the kernels, and convergence of the finite-cube marginals.
The supporting lemmas of Parts 1, 2 and 4 hold for an arbitrary `FiniteIsingModel` on the cube.
-/

/-! ### Part 1: linear statistics of a finite Ising model -/

section FiniteModel

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma spin_mono_w10 (i : V) : Monotone (fun σ : SpinConfig V => spinVal (σ i)) := by
  intro σ τ hle
  have hi := hle i
  cases h1 : σ i <;> cases h2 : τ i <;> simp_all [spinVal]
  exact absurd hi (by decide : ¬ ((true : Bool) ≤ false))

private lemma expect_smear_w10 (M : FiniteIsingModel V) (a : V → ℝ) (s : ℝ) :
    M.expect (fun σ => s * ∑ i, a i * spinVal (σ i)) =
      ∑ i, s * a i * M.expect (fun σ => spinVal (σ i)) := by
  unfold FiniteIsingModel.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

private lemma cov_smear_expand_w10 (M : FiniteIsingModel V) (a : V → ℝ) (s : ℝ) :
    M.cov (fun σ => s * ∑ i, a i * spinVal (σ i)) (fun σ => s * ∑ i, a i * spinVal (σ i)) =
      ∑ i, ∑ j, (s * a i) * (s * a j) *
        M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) := by
  have hprod : M.expect (fun σ => (s * ∑ i, a i * spinVal (σ i)) *
      (s * ∑ i, a i * spinVal (σ i))) =
      ∑ i, ∑ j, (s * a i) * (s * a j) *
        M.expect (fun σ => spinVal (σ i) * spinVal (σ j)) := by
    have hpt : ∀ σ : SpinConfig V, (s * ∑ i, a i * spinVal (σ i)) * (s * ∑ i, a i * spinVal (σ i)) =
        ∑ i, ∑ j, (s * a i) * (s * a j) * (spinVal (σ i) * spinVal (σ j)) := by
      intro σ
      rw [Finset.mul_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    unfold FiniteIsingModel.expect
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => by ring
  unfold FiniteIsingModel.cov
  rw [hprod, expect_smear_w10, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma cov_spin_nonneg_w10 (M : FiniteIsingModel V) (i j : V) :
    0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) :=
  (finite_ising_fkg_and_odds_monotone_proof M).1 _ _ (spin_mono_w10 i) (spin_mono_w10 j)

/-- A kernel that dominates the pair covariances along a tilt path is nonnegative. -/
private lemma kernel_nonneg_w10 (M : FiniteIsingModel V) (c : V → ℝ) (K : V → V → ℝ)
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : V,
      (tiltedFiniteIsing M c t).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ K i j)
    (i j : V) : 0 ≤ K i j :=
  (cov_spin_nonneg_w10 _ i j).trans (hK 0 (Set.left_mem_Icc.mpr zero_le_one) i j)

/-- Log-Laplace bound `(2.1)` for the smear `s * ∑ a_i σ_i` of an arbitrary finite Ising model. -/
private lemma smear_logLaplace_le_w10 (M : FiniteIsingModel V) (a : V → ℝ) (S : ℝ)
    (K : V → V → ℝ) (hK_symm : ∀ i j, K i j = K j i)
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : V,
      (tiltedFiniteIsing M (fun i => S⁻¹ * a i) t).cov
        (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ K i j) :
    Real.log (M.expect (fun σ => Real.exp (S⁻¹ * ∑ i, a i * spinVal (σ i) -
        M.expect (fun τ => S⁻¹ * ∑ i, a i * spinVal (τ i))))) ≤
      (1 / (2 * S ^ 2)) * ∑ i, ∑ j, |a i| * |a j| * K i j := by
  have hrow : ∀ i : V, (∑ j, K i j) ≤ ∑ i', |∑ j, K i' j| := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i' : V => |∑ j, K i' j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hmain := (finite_ising_tilt_log_laplace_kernel_and_schur_proof M (fun i => S⁻¹ * a i) K
    (∑ i', |∑ j, K i' j|) hK_symm hK hrow).1
  have hcenter : ∀ σ : SpinConfig V,
      ∑ i, S⁻¹ * a i * (spinVal (σ i) - M.expect (fun τ => spinVal (τ i))) =
        S⁻¹ * ∑ i, a i * spinVal (σ i) -
          M.expect (fun τ => S⁻¹ * ∑ i, a i * spinVal (τ i)) := by
    intro σ
    rw [expect_smear_w10, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hcenter] at hmain
  refine hmain.trans (le_of_eq ?_)
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hS : |S⁻¹| * |S⁻¹| = (S ^ 2)⁻¹ := by rw [abs_mul_abs_self, ← mul_inv, sq]
  calc 1 / 2 * (|S⁻¹ * a i| * |S⁻¹ * a j| * K i j)
      = 1 / 2 * (|S⁻¹| * |S⁻¹|) * (|a i| * |a j| * K i j) := by rw [abs_mul, abs_mul]; ring
    _ = 1 / (2 * S ^ 2) * (|a i| * |a j| * K i j) := by
        rw [hS, one_div, one_div, mul_inv]

/-- Variance bound `(2.2)` for the smear, from a symmetric kernel that dominates the untilted
pair covariances and has row sums at most `ρ`. -/
private lemma smear_cov_le_w10 (M : FiniteIsingModel V) (a : V → ℝ) (s : ℝ)
    (K : V → V → ℝ) (ρ : ℝ) (hK_symm : ∀ i j, K i j = K j i)
    (hK : ∀ i j : V, M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ K i j)
    (hrow : ∀ i : V, (∑ j, K i j) ≤ ρ) :
    M.cov (fun σ => s * ∑ i, a i * spinVal (σ i)) (fun σ => s * ∑ i, a i * spinVal (σ i)) ≤
      s ^ 2 * ρ * ∑ i, (a i) ^ 2 := by
  have hterm : ∀ i j : V,
      (s * a i) * (s * a j) * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤
        s ^ 2 / 2 * ((a i) ^ 2 * K i j) + s ^ 2 / 2 * ((a j) ^ 2 * K j i) := by
    intro i j
    have hamgm : (s * a i) * (s * a j) ≤ s ^ 2 * (((a i) ^ 2 + (a j) ^ 2) / 2) := by
      nlinarith [sq_nonneg (s * (a i - a j))]
    calc (s * a i) * (s * a j) * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j))
        ≤ s ^ 2 * (((a i) ^ 2 + (a j) ^ 2) / 2) *
            M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) :=
          mul_le_mul_of_nonneg_right hamgm (cov_spin_nonneg_w10 M i j)
      _ ≤ s ^ 2 * (((a i) ^ 2 + (a j) ^ 2) / 2) * K i j :=
          mul_le_mul_of_nonneg_left (hK i j) (by positivity)
      _ = s ^ 2 / 2 * ((a i) ^ 2 * K i j) + s ^ 2 / 2 * ((a j) ^ 2 * K j i) := by
          rw [hK_symm j i]; ring
  have hswap : ∑ i, ∑ j, (a j) ^ 2 * K j i = ∑ i, ∑ j, (a i) ^ 2 * K i j := Finset.sum_comm
  have hschur : ∑ i, ∑ j, (a i) ^ 2 * K i j ≤ ρ * ∑ i, (a i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum, mul_comm ρ]
    exact mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg (a i))
  calc M.cov (fun σ => s * ∑ i, a i * spinVal (σ i)) (fun σ => s * ∑ i, a i * spinVal (σ i))
      = _ := cov_smear_expand_w10 M a s
    _ ≤ ∑ i, ∑ j, (s ^ 2 / 2 * ((a i) ^ 2 * K i j) + s ^ 2 / 2 * ((a j) ^ 2 * K j i)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = s ^ 2 * ∑ i, ∑ j, (a i) ^ 2 * K i j := by
        have hsplit : ∑ i, ∑ j,
            (s ^ 2 / 2 * ((a i) ^ 2 * K i j) + s ^ 2 / 2 * ((a j) ^ 2 * K j i)) =
            s ^ 2 / 2 * ∑ i, ∑ j, (a i) ^ 2 * K i j + s ^ 2 / 2 * ∑ i, ∑ j, (a j) ^ 2 * K j i := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
        rw [hsplit, hswap]; ring
    _ ≤ s ^ 2 * (ρ * ∑ i, (a i) ^ 2) := mul_le_mul_of_nonneg_left hschur (sq_nonneg s)
    _ = s ^ 2 * ρ * ∑ i, (a i) ^ 2 := by ring

/-- Second moment of the smear from a variance bound and a uniform bound on the spin means. -/
private lemma smear_second_moment_le_w10 (M : FiniteIsingModel V) (a : V → ℝ) (s v m : ℝ)
    (hs : 0 ≤ s)
    (hvar : M.cov (fun σ => s * ∑ i, a i * spinVal (σ i))
      (fun σ => s * ∑ i, a i * spinVal (σ i)) ≤ v)
    (hmean : ∀ i : V, |M.expect (fun σ => spinVal (σ i))| ≤ m) :
    M.expect (fun σ => (s * ∑ i, a i * spinVal (σ i)) ^ 2) ≤ v + (s * m * ∑ i, |a i|) ^ 2 := by
  have habs : |M.expect (fun σ => s * ∑ i, a i * spinVal (σ i))| ≤ s * m * ∑ i, |a i| := by
    rw [expect_smear_w10, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg hs]
    calc s * |a i| * |M.expect (fun σ => spinVal (σ i))| ≤ s * |a i| * m :=
          mul_le_mul_of_nonneg_left (hmean i) (mul_nonneg hs (abs_nonneg _))
      _ = s * m * |a i| := by ring
  have hsq := sq_le_sq' (neg_le_of_abs_le habs) (le_of_abs_le habs)
  have hsplit : M.expect (fun σ => (s * ∑ i, a i * spinVal (σ i)) ^ 2) =
      M.cov (fun σ => s * ∑ i, a i * spinVal (σ i)) (fun σ => s * ∑ i, a i * spinVal (σ i)) +
        (M.expect (fun σ => s * ∑ i, a i * spinVal (σ i))) ^ 2 := by
    unfold FiniteIsingModel.cov
    simp only [sq]
    ring
  rw [hsplit]
  exact add_le_add hvar hsq

private lemma norm_charFn_le_one_w10 (M : FiniteIsingModel V) (X : SpinConfig V → ℝ) :
    ‖∑ σ, (M.prob σ : ℂ) * Complex.exp (Complex.I * (X σ : ℂ))‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [← finiteIsing_sum_prob M]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (finiteIsing_prob_pos M σ).le]

end FiniteModel

/-! ### Part 2: convergence of cylinder means from convergence of the marginals -/

section Marginals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The mean of a cylinder function is a finite sum over the assignments of its base. -/
private lemma integral_cylinder_w10 (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) [IsProbabilityMeasure μ]
    (Λ : Finset (ℤ × ℤ × ℤ)) (Φ : SpinConfig ↥Λ → E) :
    Integrable (fun σ : (ℤ × ℤ × ℤ) → Bool => Φ (fun v => σ v.1)) μ ∧
    ∫ σ, Φ (fun v => σ v.1) ∂μ =
      ∑ α : SpinConfig ↥Λ, (μ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal • Φ α := by
  have hmeas : Measurable (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥Λ) => σ v.1) :=
    measurable_pi_iff.mpr fun v => measurable_pi_apply v.1
  have : IsProbabilityMeasure (μ.map (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥Λ) => σ v.1)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hint : Integrable Φ (μ.map (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥Λ) => σ v.1)) :=
    Integrable.of_finite
  refine ⟨hint.comp_measurable hmeas, ?_⟩
  rw [← integral_map hmeas.aemeasurable hint.aestronglyMeasurable, integral_fintype hint]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Measure.real, Measure.map_apply hmeas (measurableSet_singleton α)]
  congr 3
  ext σ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]

/-- Cylinder means converge when the marginals on the (finite) base converge. -/
private lemma tendsto_cylinder_mean_w10 (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) [IsProbabilityMeasure μ]
    (Λ : Finset (ℤ × ℤ × ℤ)) (Q : ℕ → Finset (ℤ × ℤ × ℤ)) (M : ∀ n, FiniteIsingModel ↥(Q n))
    (n0 : ℕ) (hsub : ∀ n, n0 ≤ n → Λ ⊆ Q n)
    (hmarg : ∀ α : SpinConfig ↥Λ, Tendsto
      (fun n => (M n).expect (fun σ =>
        if ∀ (v : ↥Λ) (hv : v.1 ∈ Q n), σ ⟨v.1, hv⟩ = α v then 1 else 0))
      atTop (𝓝 (μ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal))
    (Φ : SpinConfig ↥Λ → E) (Y : ∀ n, SpinConfig ↥(Q n) → E)
    (hY : ∀ n (hn : n0 ≤ n) (σ : SpinConfig ↥(Q n)),
      Y n σ = Φ (fun v => σ ⟨v.1, hsub n hn v.2⟩)) :
    Tendsto (fun n => ∑ σ, (M n).prob σ • Y n σ) atTop
      (𝓝 (∫ σ, Φ (fun v => σ v.1) ∂μ)) := by
  rw [(integral_cylinder_w10 μ Λ Φ).2]
  refine Tendsto.congr' ?_ (tendsto_finsetSum Finset.univ fun α _ => (hmarg α).smul_const (Φ α))
  filter_upwards [eventually_ge_atTop n0] with n hn
  unfold FiniteIsingModel.expect
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (fun v : ↥Λ => σ ⟨v.1, hsub n hn v.2⟩)]
  · rw [ite_eq_left fun _ _ => rfl, mul_one, hY n hn σ]
  · intro α _ hne
    rw [ite_eq_right, mul_zero, zero_smul]
    exact fun hall => hne (funext fun v => (hall v (hsub n hn v.2)).symm)
  · exact fun hnot => absurd (Finset.mem_univ _) hnot

end Marginals

/-- The four limits of Clause 2 for a general sequence of finite Ising models on sets `Q n ⊇ Λ`
and smears `X n` that only read the spins on `Λ`. -/
private lemma tendsto_smear_functionals_w10 (μ : Measure ((ℤ × ℤ × ℤ) → Bool))
    [IsProbabilityMeasure μ] (Λ : Finset (ℤ × ℤ × ℤ)) (Q : ℕ → Finset (ℤ × ℤ × ℤ))
    (M : ∀ n, FiniteIsingModel ↥(Q n)) (n0 : ℕ) (hsub : ∀ n, n0 ≤ n → Λ ⊆ Q n)
    (hmarg : ∀ α : SpinConfig ↥Λ, Tendsto
      (fun n => (M n).expect (fun σ =>
        if ∀ (v : ↥Λ) (hv : v.1 ∈ Q n), σ ⟨v.1, hv⟩ = α v then 1 else 0))
      atTop (𝓝 (μ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal))
    (Φ : SpinConfig ↥Λ → ℝ) (X : ∀ n, SpinConfig ↥(Q n) → ℝ)
    (hX : ∀ n (hn : n0 ≤ n) (σ : SpinConfig ↥(Q n)),
      X n σ = Φ (fun v => σ ⟨v.1, hsub n hn v.2⟩)) :
    let Xμ : ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun σ => Φ (fun v => σ v.1)
    Tendsto (fun n => ∑ σ, ((M n).prob σ : ℂ) * Complex.exp (Complex.I * (X n σ : ℂ))) atTop
      (𝓝 (∫ σ, Complex.exp (Complex.I * (Xμ σ : ℂ)) ∂μ)) ∧
    Tendsto (fun n => (M n).expect (X n)) atTop (𝓝 (∫ σ, Xμ σ ∂μ)) ∧
    Tendsto (fun n => (M n).cov (X n) (X n)) atTop
      (𝓝 (∫ σ, (Xμ σ - ∫ τ, Xμ τ ∂μ) ^ 2 ∂μ)) ∧
    Tendsto (fun n => (M n).expect (fun σ => X n σ ^ 2)) atTop (𝓝 (∫ σ, Xμ σ ^ 2 ∂μ)) ∧
    Tendsto (fun n => Real.log ((M n).expect (fun σ => Real.exp (X n σ - (M n).expect (X n)))))
      atTop (𝓝 (Real.log (∫ σ, Real.exp (Xμ σ - ∫ τ, Xμ τ ∂μ) ∂μ))) := by
  intro Xμ
  have hreal : ∀ ψ : ℝ → ℝ, Tendsto (fun n => (M n).expect (fun σ => ψ (X n σ))) atTop
      (𝓝 (∫ σ, ψ (Xμ σ) ∂μ)) := fun ψ =>
    tendsto_cylinder_mean_w10 μ Λ Q M n0 hsub hmarg (fun α => ψ (Φ α)) (fun n σ => ψ (X n σ))
      fun n hn σ => by rw [hX n hn σ]
  have hint : ∀ ψ : ℝ → ℝ, Integrable (fun σ => ψ (Xμ σ)) μ := fun ψ =>
    (integral_cylinder_w10 μ Λ (fun α => ψ (Φ α))).1
  have hmean : Tendsto (fun n => (M n).expect (X n)) atTop (𝓝 (∫ σ, Xμ σ ∂μ)) :=
    hreal (fun x => x)
  have hsq : Tendsto (fun n => (M n).expect (fun σ => X n σ ^ 2)) atTop
      (𝓝 (∫ σ, Xμ σ ^ 2 ∂μ)) := hreal (fun x => x ^ 2)
  refine ⟨?_, hmean, ?_, hsq, ?_⟩
  · have hc := tendsto_cylinder_mean_w10 μ Λ Q M n0 hsub hmarg
      (fun α => Complex.exp (Complex.I * (Φ α : ℂ)))
      (fun n σ => Complex.exp (Complex.I * (X n σ : ℂ))) fun n hn σ => by rw [hX n hn σ]
    simpa only [Complex.real_smul] using hc
  · set m : ℝ := ∫ τ, Xμ τ ∂μ with hm
    have hvar : ∫ σ, (Xμ σ - m) ^ 2 ∂μ = ∫ σ, Xμ σ ^ 2 ∂μ - m * m := by
      have hexp : ∀ σ, (Xμ σ - m) ^ 2 = Xμ σ ^ 2 - (2 * m * Xμ σ - m ^ 2) := fun σ => by ring
      simp_rw [hexp]
      rw [integral_sub (hint fun x => x ^ 2) (hint fun x => 2 * m * x - m ^ 2),
        integral_sub ((hint fun x => x).const_mul (2 * m)) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul, ← hm]
      ring
    rw [hvar]
    have hcov : ∀ n, (M n).cov (X n) (X n) =
        (M n).expect (fun σ => X n σ ^ 2) - (M n).expect (X n) * (M n).expect (X n) := fun n => by
      unfold FiniteIsingModel.cov
      simp only [sq]
    simp_rw [hcov]
    exact hsq.sub (hmean.mul hmean)
  · have hfac : ∀ n, (M n).expect (fun σ => Real.exp (X n σ - (M n).expect (X n))) =
        Real.exp (-(M n).expect (X n)) * (M n).expect (fun σ => Real.exp (X n σ)) := fun n => by
      generalize (M n).expect (X n) = m
      unfold FiniteIsingModel.expect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change (M n).prob σ * Real.exp (X n σ - m) =
        Real.exp (-m) * ((M n).prob σ * Real.exp (X n σ))
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    have hlim : ∫ σ, Real.exp (Xμ σ - ∫ τ, Xμ τ ∂μ) ∂μ =
        Real.exp (-∫ τ, Xμ τ ∂μ) * ∫ σ, Real.exp (Xμ σ) ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      dsimp only
      rw [sub_eq_add_neg, Real.exp_add, mul_comm]
    have hpos : 0 < ∫ σ, Real.exp (Xμ σ) ∂μ := integral_exp_pos (hint Real.exp)
    simp_rw [hfac]
    rw [hlim]
    exact (((Real.continuous_exp.tendsto _).comp hmean.neg).mul (hreal Real.exp)).log
      (mul_pos (Real.exp_pos _) hpos).ne'

/-! ### Part 3: Riemann sums on the mesh `ℤ³ / R` -/

/-- One-dimensional Riemann sum with an oscillation bound on mesh `1 / R`. -/
private lemma riemann_one_dim_w10 (L R : ℕ) (hR : 1 ≤ R) (F : ℝ → ℝ) (hF : Continuous F)
    (hFL : F L = 0) (ε : ℝ) (hosc : ∀ x y : ℝ, |x - y| ≤ 1 / (R : ℝ) → |F x - F y| ≤ ε) :
    |(1 / (R : ℝ)) * ∑ i ∈ Finset.Icc (-((L * R : ℕ) : ℤ)) ((L * R : ℕ) : ℤ), F ((i : ℝ) / R) -
      ∫ x in (-(L : ℝ))..L, F x| ≤ 2 * L * ε := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  let node : ℕ → ℝ := fun j => -(L : ℝ) + (j : ℝ) / R
  have hstep : ∀ j, node (j + 1) - node j = 1 / R := fun j => by
    simp only [node]; push_cast; ring
  have hsum : ∑ i ∈ Finset.Icc (-((L * R : ℕ) : ℤ)) ((L * R : ℕ) : ℤ), F ((i : ℝ) / R) =
      ∑ j ∈ Finset.range (2 * (L * R)), F (node j) := by
    have hlast : F (node (2 * (L * R))) = 0 := by
      have : node (2 * (L * R)) = L := by
        simp only [node]; push_cast; field_simp; ring
      rw [this, hFL]
    rw [← add_zero (∑ j ∈ Finset.range (2 * (L * R)), F (node j)), ← hlast,
      ← Finset.sum_range_succ]
    symm
    refine Finset.sum_nbij (fun j => (j : ℤ) - ((L * R : ℕ) : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j _ j' _ hjj
      have : (j : ℤ) - ((L * R : ℕ) : ℤ) = (j' : ℤ) - ((L * R : ℕ) : ℤ) := hjj
      omega
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_Icc] at hi
      refine ⟨(i + ((L * R : ℕ) : ℤ)).toNat, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_range]; omega
      · change (((i + ((L * R : ℕ) : ℤ)).toNat : ℕ) : ℤ) - ((L * R : ℕ) : ℤ) = i
        omega
    · intro j _
      congr 1
      simp only [node]
      push_cast
      field_simp
      ring
  have hint : ∫ x in (-(L : ℝ))..L, F x =
      ∑ j ∈ Finset.range (2 * (L * R)), ∫ x in (node j)..(node (j + 1)), F x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      fun j _ => hF.intervalIntegrable _ _]
    congr 1
    · simp [node]
    · simp only [node]; push_cast; field_simp; ring
  rw [hsum, hint, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hcell : ∀ j ∈ Finset.range (2 * (L * R)),
      |1 / (R : ℝ) * F (node j) - ∫ x in (node j)..(node (j + 1)), F x| ≤ ε * (1 / R) := by
    intro j _
    have hle : node j ≤ node (j + 1) := by
      have := hstep j
      have h1 : 0 < 1 / (R : ℝ) := by positivity
      linarith
    have hconst : 1 / (R : ℝ) * F (node j) = ∫ _ in (node j)..(node (j + 1)), F (node j) := by
      rw [intervalIntegral.integral_const, hstep j, smul_eq_mul]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hF.intervalIntegrable _ _)]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := node j) (b := node (j + 1)) (C := ε) (f := fun x => F (node j) - F x) ?_
    · rwa [hstep j, abs_of_pos (by positivity : (0 : ℝ) < 1 / R), Real.norm_eq_abs] at hbound
    · intro x hx
      rw [Set.uIoc_of_le hle] at hx
      rw [Real.norm_eq_abs]
      refine hosc _ _ ?_
      rw [abs_sub_comm, abs_of_pos (by linarith [hx.1])]
      linarith [hx.2, hstep j]
  calc |∑ j ∈ Finset.range (2 * (L * R)),
        (1 / (R : ℝ) * F (node j) - ∫ x in (node j)..(node (j + 1)), F x)|
      ≤ ∑ _j ∈ Finset.range (2 * (L * R)), ε * (1 / R) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hcell)
    _ = 2 * L * ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp

/-- Averages over the mesh `[-L, L] ∩ ℤ / R` are bounded by `(2 L + 1) *` the sup of the data. -/
private lemma mesh_avg_sub_le_w10 (L R : ℕ) (hR : 1 ≤ R) (F G : ℝ → ℝ) (δ : ℝ)
    (hFG : ∀ x, |F x - G x| ≤ δ) :
    |(1 / (R : ℝ)) * ∑ i ∈ Finset.Icc (-((L * R : ℕ) : ℤ)) ((L * R : ℕ) : ℤ), F ((i : ℝ) / R) -
      (1 / (R : ℝ)) * ∑ i ∈ Finset.Icc (-((L * R : ℕ) : ℤ)) ((L * R : ℕ) : ℤ), G ((i : ℝ) / R)| ≤
      (2 * L + 1) * δ := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hFG 0)
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / R)]
  have hcard : (Finset.Icc (-((L * R : ℕ) : ℤ)) ((L * R : ℕ) : ℤ)).card = 2 * (L * R) + 1 := by
    rw [Int.card_Icc]; omega
  calc 1 / (R : ℝ) * |∑ i ∈ Finset.Icc (-((L * R : ℕ) : ℤ)) ((L * R : ℕ) : ℤ),
        (F ((i : ℝ) / R) - G ((i : ℝ) / R))|
      ≤ 1 / (R : ℝ) * ∑ _i ∈ Finset.Icc (-((L * R : ℕ) : ℤ)) ((L * R : ℕ) : ℤ), δ :=
        mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hFG _))
          (by positivity)
    _ = (2 * L + 1 / R) * δ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        field_simp
    _ ≤ (2 * L + 1) * δ := by
        refine mul_le_mul_of_nonneg_right ?_ hδ
        have : 1 / (R : ℝ) ≤ 1 := by rw [div_le_one hR0]; exact hR1
        linarith

private lemma integral_sub_le_w10 (L : ℕ) (F G : ℝ → ℝ) (hF : Continuous F) (hG : Continuous G)
    (δ : ℝ) (hFG : ∀ x, |F x - G x| ≤ δ) :
    |(∫ x in (-(L : ℝ))..L, F x) - ∫ x in (-(L : ℝ))..L, G x| ≤ 2 * L * δ := by
  rw [← intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -(L : ℝ)) (b := L) (C := δ) (f := fun x => F x - G x) fun x _ => hFG x
  have hlen : |(L : ℝ) - -(L : ℝ)| = 2 * L := by
    rw [abs_of_nonneg (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])]; ring
  rw [Real.norm_eq_abs, hlen] at hbound
  linarith

/-- A continuous function that vanishes for `‖x‖ > L` also vanishes on the faces of the box. -/
private lemma zero_on_faces_w10 (L : ℕ) (g : ℝ × ℝ × ℝ → ℝ) (hg : Continuous g)
    (hsupp : ∀ x, (L : ℝ) < ‖x‖ → g x = 0) :
    (∀ y z, g (L, y, z) = 0) ∧ (∀ x z, g (x, L, z) = 0) ∧ (∀ x y, g (x, y, L) = 0) := by
  have hedge : ∀ φ : ℝ → ℝ × ℝ × ℝ, Continuous φ → (∀ s, |s| ≤ ‖φ s‖) → g (φ L) = 0 := by
    intro φ hφ hnorm
    have heq : Set.EqOn (fun s => g (φ s)) (fun _ => 0) (Set.Ioi (L : ℝ)) := fun s hs =>
      hsupp _ (lt_of_lt_of_le hs ((le_abs_self s).trans (hnorm s)))
    have hcl := heq.closure (hg.comp hφ) continuous_const
    rw [closure_Ioi] at hcl
    exact hcl Set.self_mem_Ici
  refine ⟨fun y z => hedge (fun s => (s, y, z)) (by fun_prop) fun s => ?_,
    fun x z => hedge (fun s => (x, s, z)) (by fun_prop) fun s => ?_,
    fun x y => hedge (fun s => (x, y, s)) (by fun_prop) fun s => ?_⟩
  · exact norm_fst_le (s, y, z)
  · exact (norm_fst_le (s, z)).trans (norm_snd_le (x, s, z))
  · exact (norm_snd_le (y, s)).trans (norm_snd_le (x, y, s))

/-- Adding the errors of the three coordinates. -/
private lemma riemann_combine_w10 (L : ℕ) (ε a b c d : ℝ) (hε : 0 ≤ ε)
    (hab : |a - b| ≤ (2 * L + 1) * ((2 * L + 1) * (2 * L * ε)))
    (hbc : |b - c| ≤ (2 * L + 1) * (2 * L * (2 * L * ε)))
    (hcd : |c - d| ≤ 2 * L * (2 * L * (2 * L * ε))) :
    |a - d| ≤ 3 * (2 * L + 1) ^ 3 * ε := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have htri := (abs_sub_le a b d).trans (add_le_add hab ((abs_sub_le b c d).trans
    (add_le_add hbc hcd)))
  have hpoly : 3 * (2 * (L : ℝ) + 1) ^ 3 * ε - ((2 * L + 1) * ((2 * L + 1) * (2 * L * ε)) +
      ((2 * L + 1) * (2 * L * (2 * L * ε)) + 2 * L * (2 * L * (2 * L * ε)))) =
        (24 * (L : ℝ) ^ 2 + 16 * L + 3) * ε := by ring
  have hnn : 0 ≤ (24 * (L : ℝ) ^ 2 + 16 * L + 3) * ε := by positivity
  linarith

/-- Three-dimensional Riemann sum with an oscillation bound on mesh `1 / R`. -/
private lemma riemann_three_dim_w10 (L R : ℕ) (hR : 1 ≤ R) (g : ℝ × ℝ × ℝ → ℝ) (hg : Continuous g)
    (hsupp : ∀ x, (L : ℝ) < ‖x‖ → g x = 0) (ε : ℝ)
    (hosc : ∀ p q : ℝ × ℝ × ℝ, ‖p - q‖ ≤ 1 / (R : ℝ) → |g p - g q| ≤ ε) :
    |(1 / (R : ℝ) ^ 3) * ∑ i ∈ Finset.Icc (-((L * R : ℕ) : ℤ)) ((L * R : ℕ) : ℤ),
        ∑ j ∈ Finset.Icc (-((L * R : ℕ) : ℤ)) ((L * R : ℕ) : ℤ),
          ∑ k ∈ Finset.Icc (-((L * R : ℕ) : ℤ)) ((L * R : ℕ) : ℤ),
            g ((i : ℝ) / R, (j : ℝ) / R, (k : ℝ) / R) -
      ∫ x in (-(L : ℝ))..L, ∫ y in (-(L : ℝ))..L, ∫ z in (-(L : ℝ))..L, g (x, y, z)| ≤
      3 * (2 * L + 1) ^ 3 * ε := by
  obtain ⟨hz1, hz2, hz3⟩ := zero_on_faces_w10 L g hg hsupp
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hosc 0 0 (by rw [sub_self, norm_zero]; positivity))
  -- oscillation in one coordinate
  have hosc1 : ∀ y z x x' : ℝ, |x - x'| ≤ 1 / (R : ℝ) → |g (x, y, z) - g (x', y, z)| ≤ ε :=
    fun y z x x' hx => hosc _ _ (by
      simpa [Prod.norm_def, Real.norm_eq_abs] using hx)
  have hosc2 : ∀ x z y y' : ℝ, |y - y'| ≤ 1 / (R : ℝ) → |g (x, y, z) - g (x, y', z)| ≤ ε :=
    fun x z y y' hy => hosc _ _ (by
      simpa [Prod.norm_def, Real.norm_eq_abs] using hy)
  have hosc3 : ∀ x y z z' : ℝ, |z - z'| ≤ 1 / (R : ℝ) → |g (x, y, z) - g (x, y, z')| ≤ ε :=
    fun x y z z' hz => hosc _ _ (by
      simpa [Prod.norm_def, Real.norm_eq_abs] using hz)
  -- the partial integrals and their continuity
  let inner : ℝ → ℝ → ℝ := fun x y => ∫ z in (-(L : ℝ))..L, g (x, y, z)
  let outer : ℝ → ℝ := fun x => ∫ y in (-(L : ℝ))..L, inner x y
  have hinner2 : Continuous (Function.uncurry inner) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) z => g (p.1, p.2, z)) (by fun_prop) _ _
  have hinner : ∀ x, Continuous (inner x) := fun x =>
    hinner2.comp (continuous_const.prodMk continuous_id)
  have houter : Continuous outer :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinner2 _ _
  obtain ⟨avg, havg⟩ : ∃ avg : (ℝ → ℝ) → ℝ, ∀ F, avg F = (1 / (R : ℝ)) *
      ∑ i ∈ Finset.Icc (-((L * R : ℕ) : ℤ)) ((L * R : ℕ) : ℤ), F ((i : ℝ) / R) :=
    ⟨_, fun _ => rfl⟩
  have havg_sub : ∀ (F G : ℝ → ℝ) (δ : ℝ), (∀ x, |F x - G x| ≤ δ) →
      |avg F - avg G| ≤ (2 * L + 1) * δ := fun F G δ hFG => by
    rw [havg F, havg G]; exact mesh_avg_sub_le_w10 L R hR F G δ hFG
  have havg_int : ∀ F : ℝ → ℝ, Continuous F → F L = 0 → ∀ δ : ℝ,
      (∀ x y : ℝ, |x - y| ≤ 1 / (R : ℝ) → |F x - F y| ≤ δ) →
      |avg F - ∫ x in (-(L : ℝ))..L, F x| ≤ 2 * L * δ := fun F hF hFL δ hosc => by
    rw [havg F]; exact riemann_one_dim_w10 L R hR F hF hFL δ hosc
  -- error in the third, second and first coordinate
  have herr3 : ∀ x y, |avg (fun z => g (x, y, z)) - inner x y| ≤ 2 * L * ε := fun x y =>
    havg_int (fun z => g (x, y, z)) (by fun_prop) (hz3 x y) ε (hosc3 x y)
  have herr2 : ∀ x, |avg (inner x) - outer x| ≤ 2 * L * (2 * L * ε) := fun x =>
    havg_int (inner x) (hinner x)
      (by simp only [inner, hz2, intervalIntegral.integral_zero]) (2 * L * ε) fun y y' hy =>
        integral_sub_le_w10 L _ _ (by fun_prop) (by fun_prop) ε fun z => hosc2 x z y y' hy
  have herr1 : |avg outer - ∫ x in (-(L : ℝ))..L, outer x| ≤ 2 * L * (2 * L * (2 * L * ε)) :=
    havg_int outer houter
      (by simp only [outer, inner, hz1, intervalIntegral.integral_zero]) _ fun x x' hx =>
        integral_sub_le_w10 L _ _ (hinner x) (hinner x') _ fun y =>
          integral_sub_le_w10 L _ _ (by fun_prop) (by fun_prop) ε fun z => hosc1 y z x x' hx
  -- averaging the first two errors over the mesh
  have havg3 : |avg (fun x => avg (fun y => avg (fun z => g (x, y, z)))) -
      avg (fun x => avg (inner x))| ≤ (2 * L + 1) * ((2 * L + 1) * (2 * L * ε)) :=
    havg_sub _ _ _ fun x => havg_sub _ _ _ fun y => herr3 x y
  have havg2 : |avg (fun x => avg (inner x)) - avg outer| ≤
      (2 * L + 1) * (2 * L * (2 * L * ε)) :=
    havg_sub _ _ _ herr2
  have hsum : (1 / (R : ℝ) ^ 3) * ∑ i ∈ Finset.Icc (-((L * R : ℕ) : ℤ)) ((L * R : ℕ) : ℤ),
        ∑ j ∈ Finset.Icc (-((L * R : ℕ) : ℤ)) ((L * R : ℕ) : ℤ),
          ∑ k ∈ Finset.Icc (-((L * R : ℕ) : ℤ)) ((L * R : ℕ) : ℤ),
            g ((i : ℝ) / R, (j : ℝ) / R, (k : ℝ) / R) =
      avg (fun x => avg (fun y => avg (fun z => g (x, y, z)))) := by
    simp only [havg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  exact riemann_combine_w10 L ε _ _ _ _ hε havg3 havg2 herr1

/-- Riemann-sum convergence for continuous functions supported in the box `[-L, L]³`. -/
private lemma tendsto_riemann_w10 (L : ℕ) (g : ℝ × ℝ × ℝ → ℝ) (hg : Continuous g)
    (hsupp : ∀ x, (L : ℝ) < ‖x‖ → g x = 0) (R : ℕ → ℕ) (hR : Tendsto R atTop atTop) :
    Tendsto (fun k => (1 / (R k : ℝ) ^ 3) *
        ∑ a ∈ Finset.Icc (-((L * R k : ℕ) : ℤ)) ((L * R k : ℕ) : ℤ),
          ∑ b ∈ Finset.Icc (-((L * R k : ℕ) : ℤ)) ((L * R k : ℕ) : ℤ),
            ∑ c ∈ Finset.Icc (-((L * R k : ℕ) : ℤ)) ((L * R k : ℕ) : ℤ),
              g ((a : ℝ) / R k, (b : ℝ) / R k, (c : ℝ) / R k)) atTop
      (𝓝 (∫ x in Set.Icc (-(L : ℝ)) L, ∫ y in Set.Icc (-(L : ℝ)) L,
        ∫ z in Set.Icc (-(L : ℝ)) L, g (x, y, z))) := by
  have hle : -(L : ℝ) ≤ L := by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hcompact : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ × ℝ) (L : ℝ)) fun x hx =>
      hsupp x (by rwa [mem_closedBall_zero_iff, not_le] at hx)
  have huc : UniformContinuous g := hcompact.uniformContinuous_of_continuous hg
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hA : (0 : ℝ) < 3 * (2 * L + 1) ^ 3 := by positivity
  obtain ⟨r, hr, hgr⟩ := Metric.uniformContinuous_iff.mp huc (δ / (2 * (3 * (2 * L + 1) ^ 3)))
    (by positivity)
  obtain ⟨r0, hr0⟩ := exists_nat_gt (1 / r)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hR.eventually_ge_atTop (max 1 r0))
  refine ⟨K, fun k hk => ?_⟩
  have hRk1 : 1 ≤ R k := (le_max_left _ _).trans (hK k hk)
  have hRk0 : (0 : ℝ) < R k := Nat.cast_pos.mpr hRk1
  have hmesh : 1 / (R k : ℝ) < r := by
    have h1 : 1 / r < R k :=
      lt_of_lt_of_le hr0 (Nat.cast_le.mpr ((le_max_right _ _).trans (hK k hk)))
    rw [div_lt_iff₀ hr] at h1
    rw [div_lt_iff₀ hRk0]
    linarith
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (riemann_three_dim_w10 L (R k) hRk1 g hg hsupp
    (δ / (2 * (3 * (2 * L + 1) ^ 3))) fun p q hpq => ?_) ?_
  · have := hgr (a := p) (b := q) (by rw [dist_eq_norm]; exact lt_of_le_of_lt hpq hmesh)
    rw [Real.dist_eq] at this
    exact this.le
  · have : 3 * (2 * (L : ℝ) + 1) ^ 3 * (δ / (2 * (3 * (2 * L + 1) ^ 3))) = δ / 2 := by
      field_simp
    rw [this]
    linarith

/-! ### Part 4: exponential kernel sums and the cutoff coupling -/

/-- Exponential sums over a finite set of integers. -/
private lemma sum_exp_abs_int_le_w10 (T : Finset ℤ) (b : ℝ) (hb : 0 < b) :
    ∑ m ∈ T, Real.exp (-b * |(m : ℝ)|) ≤ 2 * (1 + 1 / b) := by
  have hq0 : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hq1 : Real.exp (-b) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hterm : ∀ m : ℤ, Real.exp (-b * |(m : ℝ)|) = Real.exp (-b) ^ m.natAbs := fun m => by
    rw [← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs]
    ring_nf
  have hgeom : (1 - Real.exp (-b))⁻¹ ≤ 1 + 1 / b := by
    have h1 : Real.exp (-b) ≤ (1 + b)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp b])
    have h2 : b / (1 + b) ≤ 1 - Real.exp (-b) := by
      have : b / (1 + b) = 1 - (1 + b)⁻¹ := by field_simp; ring
      linarith
    calc (1 - Real.exp (-b))⁻¹ ≤ (b / (1 + b))⁻¹ := inv_anti₀ (by positivity) h2
      _ = 1 + 1 / b := by rw [inv_div]; field_simp; ring
  -- each half of `T` injects into `ℕ` by `natAbs`
  have hhalf : ∀ T' : Finset ℤ, Set.InjOn Int.natAbs (T' : Set ℤ) →
      ∑ m ∈ T', Real.exp (-b * |(m : ℝ)|) ≤ 1 + 1 / b := by
    intro T' hinj
    simp_rw [hterm]
    rw [← Finset.sum_image (f := fun k : ℕ => Real.exp (-b) ^ k) hinj]
    refine le_trans ?_ hgeom
    rw [← tsum_geometric_of_lt_one hq0 hq1]
    exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun k _ => pow_nonneg hq0 k
  rw [← Finset.sum_filter_add_sum_filter_not T (fun m => 0 ≤ m)]
  have hpos := hhalf (T.filter fun m => 0 ≤ m) (by
    intro x hx y hy hxy
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    omega)
  have hneg := hhalf (T.filter fun m => ¬ 0 ≤ m) (by
    intro x hx y hy hxy
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    omega)
  linarith

/-- Exponential sums over a finite set of sites of `ℤ³`, in the sup norm. -/
private lemma sum_exp_norm_le_w10 (T : Finset (ℤ × ℤ × ℤ)) (a : ℝ) (ha : 0 < a) :
    ∑ v ∈ T, Real.exp (-a * ‖v‖) ≤ (2 * (1 + 3 / a)) ^ 3 := by
  let w : ℤ → ℝ := fun m => Real.exp (-(a / 3) * |(m : ℝ)|)
  have hw : ∀ m, 0 ≤ w m := fun m => (Real.exp_pos _).le
  have hone : ∀ T' : Finset ℤ, ∑ m ∈ T', w m ≤ 2 * (1 + 3 / a) := fun T' => by
    have := sum_exp_abs_int_le_w10 T' (a / 3) (by positivity)
    rwa [one_div_div] at this
  have hterm : ∀ v : ℤ × ℤ × ℤ, Real.exp (-a * ‖v‖) ≤ w v.1 * (w v.2.1 * w v.2.2) := by
    intro v
    simp only [w, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : |(v.1 : ℝ)| ≤ ‖v‖ := by rw [← Int.norm_eq_abs]; exact norm_fst_le v
    have h2 : |(v.2.1 : ℝ)| ≤ ‖v‖ := by
      rw [← Int.norm_eq_abs]; exact (norm_fst_le v.2).trans (norm_snd_le v)
    have h3 : |(v.2.2 : ℝ)| ≤ ‖v‖ := by
      rw [← Int.norm_eq_abs]; exact (norm_snd_le v.2).trans (norm_snd_le v)
    nlinarith
  let box : Finset (ℤ × ℤ × ℤ) := T.image (fun v => v.1) ×ˢ
    T.image (fun v => v.2.1) ×ˢ T.image (fun v => v.2.2)
  have hbox : T ⊆ box := fun v hv => by
    simp only [box, Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hv, Finset.mem_image_of_mem (fun v => v.2.1) hv,
      Finset.mem_image_of_mem (fun v => v.2.2) hv⟩
  have hB : 0 ≤ 2 * (1 + 3 / a) := by positivity
  calc ∑ v ∈ T, Real.exp (-a * ‖v‖)
      ≤ ∑ v ∈ box, w v.1 * (w v.2.1 * w v.2.2) :=
        (Finset.sum_le_sum fun v _ => hterm v).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hbox fun v _ _ =>
            mul_nonneg (hw _) (mul_nonneg (hw _) (hw _)))
    _ = (∑ x ∈ T.image (fun v => v.1), w x) *
          ((∑ y ∈ T.image (fun v => v.2.1), w y) * ∑ z ∈ T.image (fun v => v.2.2), w z) := by
        simp only [box, Finset.sum_product]
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (2 * (1 + 3 / a)) * ((2 * (1 + 3 / a)) * (2 * (1 + 3 / a))) := by
        have hnn : ∀ T' : Finset ℤ, 0 ≤ ∑ m ∈ T', w m := fun T' =>
          Finset.sum_nonneg fun m _ => hw m
        exact mul_le_mul (hone _) (mul_le_mul (hone _) (hone _) (hnn _) hB)
          (mul_nonneg (hnn _) (hnn _)) hB
    _ = (2 * (1 + 3 / a)) ^ 3 := by ring

/-- Kernel mass outside the cutoff cube, seen from a site at distance at least `(M - L) R`. -/
private lemma kernel_tail_le_w10 (R : ℕ) (hR : 1 ≤ R) (G : ℤ × ℤ × ℤ → ℝ) (B c d : ℝ)
    (hB : 0 ≤ B) (hc : 0 < c) (hd : 1 ≤ d)
    (hG : ∀ v : ℤ × ℤ × ℤ, (R : ℝ) ≤ ‖v‖ → G v ≤ B * Real.exp (-c * ‖v‖ / R))
    (i : ℤ × ℤ × ℤ) (T : Finset (ℤ × ℤ × ℤ)) (hT : ∀ j ∈ T, d * R ≤ ‖j - i‖) :
    ∑ j ∈ T, G (j - i) ≤
      B * ((2 * (1 + 6 / c)) ^ 3 * (R : ℝ) ^ 3) * Real.exp (-(c / 2) * d) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hterm : ∀ j ∈ T, G (j - i) ≤
      B * Real.exp (-(c / 2) * d) * Real.exp (-(c / (2 * R)) * ‖j - i‖) := by
    intro j hj
    have hfar : (R : ℝ) ≤ ‖j - i‖ := le_trans (by nlinarith) (hT j hj)
    refine (hG _ hfar).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
    have hdist : d ≤ ‖j - i‖ / R := by rw [le_div_iff₀ hR0]; exact hT j hj
    have h1 : -c * ‖j - i‖ / R = -(c / 2) * (‖j - i‖ / R) + -(c / (2 * R)) * ‖j - i‖ := by
      field_simp; ring
    rw [h1]
    nlinarith
  have hsum : ∑ j ∈ T, Real.exp (-(c / (2 * R)) * ‖j - i‖) ≤
      (2 * (1 + 6 / c)) ^ 3 * (R : ℝ) ^ 3 := by
    have himg : ∑ j ∈ T, Real.exp (-(c / (2 * R)) * ‖j - i‖) =
        ∑ v ∈ T.image (fun j => j - i), Real.exp (-(c / (2 * R)) * ‖v‖) :=
      (Finset.sum_image (g := fun j : ℤ × ℤ × ℤ => j - i)
        (f := fun v : ℤ × ℤ × ℤ => Real.exp (-(c / (2 * R)) * ‖v‖))
        fun x _ y _ hxy => sub_left_injective hxy).symm
    rw [himg]
    refine (sum_exp_norm_le_w10 _ (c / (2 * R)) (by positivity)).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have h3 : 3 / (c / (2 * (R : ℝ))) = 6 / c * R := by field_simp; ring
    rw [h3]
    nlinarith
  calc ∑ j ∈ T, G (j - i)
      ≤ ∑ j ∈ T, B * Real.exp (-(c / 2) * d) * Real.exp (-(c / (2 * R)) * ‖j - i‖) :=
        Finset.sum_le_sum hterm
    _ = B * Real.exp (-(c / 2) * d) * ∑ j ∈ T, Real.exp (-(c / (2 * R)) * ‖j - i‖) := by
        rw [Finset.mul_sum]
    _ ≤ B * Real.exp (-(c / 2) * d) * ((2 * (1 + 6 / c)) ^ 3 * (R : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hB (Real.exp_pos _).le)
    _ = B * ((2 * (1 + 6 / c)) ^ 3 * (R : ℝ) ^ 3) * Real.exp (-(c / 2) * d) := by ring

private lemma mem_cube_iff_norm_w10 (i : ℤ × ℤ × ℤ) (r : ℕ) :
    i ∈ PieceA.cubePts (0, 0, 0) r ↔ ‖i‖ ≤ r := by
  rw [PieceA.mem_cubePts, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  simp only [sub_zero, Int.norm_eq_abs]
  norm_cast

private lemma card_cube_w10 (r : ℕ) :
    (PieceA.cubePts (0, 0, 0) r).card = (2 * r + 1) ^ 3 := by
  unfold PieceA.cubePts
  rw [Finset.card_product, Finset.card_product, Int.card_Icc]
  have : ((0 : ℤ) + r + 1 - (0 - r)).toNat = 2 * r + 1 := by omega
  rw [this]; ring

private lemma norm_mesh_w10 (R : ℕ) (hR : 1 ≤ R) (i : ℤ × ℤ × ℤ) :
    ‖((i.1 : ℝ) / R, (i.2.1 : ℝ) / R, (i.2.2 : ℝ) / R)‖ = ‖i‖ / R := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  simp only [Prod.norm_def, Real.norm_eq_abs, Int.norm_eq_abs, abs_div, abs_of_pos hR0]
  rw [max_div_div_right hR0.le, max_div_div_right hR0.le]

/-- A test function supported in `‖x‖ ≤ L` is not sampled outside the cube of radius `L R`. -/
private lemma sample_zero_w10 (L R : ℕ) (hR : 1 ≤ R) (f : ℝ × ℝ × ℝ → ℝ)
    (hsupp : ∀ x, (L : ℝ) < ‖x‖ → f x = 0) (i : ℤ × ℤ × ℤ)
    (hi : i ∉ PieceA.cubePts (0, 0, 0) (L * R)) :
    f ((i.1 : ℝ) / R, (i.2.1 : ℝ) / R, (i.2.2 : ℝ) / R) = 0 := by
  refine hsupp _ ?_
  rw [mem_cube_iff_norm_w10, not_le] at hi
  rw [norm_mesh_w10 R hR, lt_div_iff₀ (Nat.cast_pos.mpr hR)]
  exact_mod_cast hi

private lemma cube_mono_w10 {r r' : ℕ} (h : r ≤ r') :
    PieceA.cubePts (0, 0, 0) r ⊆ PieceA.cubePts (0, 0, 0) r' := fun i hi => by
  rw [mem_cube_iff_norm_w10] at hi ⊢
  exact hi.trans (Nat.cast_le.mpr h)

/-- Cutoff coupling for one finite Ising model on the cube of radius `n`: adding back the field
`(u / S) (1 - η)` changes the characteristic function of the smear by at most the kernel mass
between the support of `f` and the complement of the cutoff cube. -/
private lemma cutoff_kernel_bound_w10 (n L R m : ℕ) (hR : 1 ≤ R) (hn : L * R ≤ n) (S u : ℝ)
    (hS : 0 < S) (hu : 0 ≤ u) (f : ℝ × ℝ × ℝ → ℝ) (hsupp : ∀ x, (L : ℝ) < ‖x‖ → f x = 0)
    (η : ℝ × ℝ × ℝ → ℝ) (hη1 : ∀ x, ‖x‖ ≤ m → η x = 1) (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (G : ℤ × ℤ × ℤ → ℝ) (hG_symm : ∀ v, G (-v) = G v)
    (M : FiniteIsingModel ↥(PieceA.cubePts (0, 0, 0) n))
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : ↥(PieceA.cubePts (0, 0, 0) n),
      (tiltedFiniteIsing M (fun k => u / S * (1 - η ((k.1.1 : ℝ) / R, (k.1.2.1 : ℝ) / R,
        (k.1.2.2 : ℝ) / R))) t).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤
        G (i.1 - j.1)) :
    ‖(∑ σ, ((tiltedFiniteIsing M (fun k => u / S * (1 - η ((k.1.1 : ℝ) / R, (k.1.2.1 : ℝ) / R,
          (k.1.2.2 : ℝ) / R))) 1).prob σ : ℂ) * Complex.exp (Complex.I * ((S⁻¹ *
            ∑ i : ↥(PieceA.cubePts (0, 0, 0) n), f ((i.1.1 : ℝ) / R, (i.1.2.1 : ℝ) / R,
              (i.1.2.2 : ℝ) / R) * spinVal (σ i) : ℝ) : ℂ))) -
      ∑ σ, (M.prob σ : ℂ) * Complex.exp (Complex.I * ((S⁻¹ *
            ∑ i : ↥(PieceA.cubePts (0, 0, 0) n), f ((i.1.1 : ℝ) / R, (i.1.2.1 : ℝ) / R,
              (i.1.2.2 : ℝ) / R) * spinVal (σ i) : ℝ) : ℂ))‖ ≤
      (|u| / S ^ 2) * ∑ i ∈ PieceA.cubePts (0, 0, 0) (L * R),
        |f ((i.1 : ℝ) / R, (i.2.1 : ℝ) / R, (i.2.2 : ℝ) / R)| *
          ∑ j ∈ PieceA.cubePts (0, 0, 0) n \ PieceA.cubePts (0, 0, 0) (m * R), G (j - i) := by
  set δ : ↥(PieceA.cubePts (0, 0, 0) n) → ℝ := fun k =>
    u / S * (1 - η ((k.1.1 : ℝ) / R, (k.1.2.1 : ℝ) / R, (k.1.2.2 : ℝ) / R)) with hδ
  have huS : 0 ≤ u / S := div_nonneg hu hS.le
  have hδ0 : ∀ k, 0 ≤ δ k := fun k => mul_nonneg huS (sub_nonneg.mpr (hη _).2)
  have hGnn : ∀ i j : ↥(PieceA.cubePts (0, 0, 0) n), 0 ≤ G (i.1 - j.1) := fun i j =>
    kernel_nonneg_w10 M δ (fun i j => G (i.1 - j.1)) hG i j
  have hmain := (finite_ising_local_tilt_cutoff_bound_proof M δ hδ0 (fun i j => G (i.1 - j.1)) hG
    (fun i => S⁻¹ * f ((i.1.1 : ℝ) / R, (i.1.2.1 : ℝ) / R, (i.1.2.2 : ℝ) / R))).2.2.2.1
  simp only [mul_assoc, ← Finset.mul_sum] at hmain
  refine hmain.trans ?_
  -- the field increment vanishes on the cutoff cube and is at most `u / S` elsewhere
  have hinner : ∀ i : ↥(PieceA.cubePts (0, 0, 0) n), ∑ j, δ j * G (i.1 - j.1) ≤
      u / S * ∑ j ∈ PieceA.cubePts (0, 0, 0) n \ PieceA.cubePts (0, 0, 0) (m * R),
        G (j - i.1) := by
    intro i
    have hpt : ∀ j : ↥(PieceA.cubePts (0, 0, 0) n), δ j * G (i.1 - j.1) ≤
        if j.1 ∈ PieceA.cubePts (0, 0, 0) (m * R) then 0 else u / S * G (j.1 - i.1) := by
      intro j
      split_ifs with hj
      · have hone : η ((j.1.1 : ℝ) / R, (j.1.2.1 : ℝ) / R, (j.1.2.2 : ℝ) / R) = 1 := by
          refine hη1 _ ?_
          rw [norm_mesh_w10 R hR, div_le_iff₀ (Nat.cast_pos.mpr hR)]
          exact_mod_cast (mem_cube_iff_norm_w10 _ _).mp hj
        simp only [hδ, hone, sub_self, mul_zero, zero_mul, le_refl]
      · rw [← hG_symm (j.1 - i.1), neg_sub]
        refine mul_le_mul_of_nonneg_right ?_ (hGnn i j)
        calc δ j ≤ u / S * 1 :=
              mul_le_mul_of_nonneg_left (by linarith [(hη ((j.1.1 : ℝ) / R, (j.1.2.1 : ℝ) / R,
                (j.1.2.2 : ℝ) / R)).1]) huS
          _ = u / S := mul_one _
    refine (Finset.sum_le_sum fun j _ => hpt j).trans (le_of_eq ?_)
    rw [Finset.sum_coe_sort (PieceA.cubePts (0, 0, 0) n) (fun j =>
      if j ∈ PieceA.cubePts (0, 0, 0) (m * R) then 0 else u / S * G (j - i.1)),
      Finset.mul_sum, Finset.sdiff_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  calc ∑ i : ↥(PieceA.cubePts (0, 0, 0) n),
        |S⁻¹ * f ((i.1.1 : ℝ) / R, (i.1.2.1 : ℝ) / R, (i.1.2.2 : ℝ) / R)| *
          ∑ j, δ j * G (i.1 - j.1)
      ≤ ∑ i : ↥(PieceA.cubePts (0, 0, 0) n), (|u| / S ^ 2) *
          (|f ((i.1.1 : ℝ) / R, (i.1.2.1 : ℝ) / R, (i.1.2.2 : ℝ) / R)| *
            ∑ j ∈ PieceA.cubePts (0, 0, 0) n \ PieceA.cubePts (0, 0, 0) (m * R), G (j - i.1)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (mul_le_mul_of_nonneg_left (hinner i) (abs_nonneg _)).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_pos (inv_pos.mpr hS), abs_of_nonneg hu]
        field_simp
    _ = (|u| / S ^ 2) * ∑ i ∈ PieceA.cubePts (0, 0, 0) n,
          |f ((i.1 : ℝ) / R, (i.2.1 : ℝ) / R, (i.2.2 : ℝ) / R)| *
            ∑ j ∈ PieceA.cubePts (0, 0, 0) n \ PieceA.cubePts (0, 0, 0) (m * R), G (j - i) := by
        rw [← Finset.mul_sum, Finset.sum_coe_sort (PieceA.cubePts (0, 0, 0) n) (fun i =>
          |f ((i.1 : ℝ) / R, (i.2.1 : ℝ) / R, (i.2.2 : ℝ) / R)| *
            ∑ j ∈ PieceA.cubePts (0, 0, 0) n \ PieceA.cubePts (0, 0, 0) (m * R), G (j - i))]
    _ = _ := by
        congr 1
        symm
        refine Finset.sum_subset (cube_mono_w10 hn) fun i _ hi => ?_
        rw [sample_zero_w10 L R hR f hsupp i hi, abs_zero, zero_mul]

/-- The kernel bound of `cutoff_kernel_bound_w10` is exponentially small in `m - L`, uniformly in
the volume and in the lattice scale. -/
private lemma cutoff_exponential_bound_w10 (n L R m : ℕ) (hR : 1 ≤ R) (S u A C_cov C_chi c F : ℝ)
    (hS : 0 < S) (hA : 0 ≤ A) (hCcov : 0 ≤ C_cov) (hc : 0 < c) (f : ℝ × ℝ × ℝ → ℝ)
    (hF : ∀ x, |f x| ≤ F) (G : ℤ × ℤ × ℤ → ℝ)
    (hG : ∀ v : ℤ × ℤ × ℤ, (R : ℝ) ≤ ‖v‖ → G v ≤ C_cov * A * Real.exp (-c * ‖v‖ / R))
    (hχ : A * (R : ℝ) ^ 3 ≤ C_chi * S ^ 2 / (R : ℝ) ^ 3) (hm : (L : ℝ) + 1 ≤ m) :
    (|u| / S ^ 2) * ∑ i ∈ PieceA.cubePts (0, 0, 0) (L * R),
        |f ((i.1 : ℝ) / R, (i.2.1 : ℝ) / R, (i.2.2 : ℝ) / R)| *
          ∑ j ∈ PieceA.cubePts (0, 0, 0) n \ PieceA.cubePts (0, 0, 0) (m * R), G (j - i) ≤
      |u| * C_cov * C_chi * F * (2 * L + 1) ^ 3 * (2 * (1 + 6 / c)) ^ 3 *
        Real.exp (-(c / 2) * (m - L)) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.mpr hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set K : ℝ := (2 * (1 + 6 / c)) ^ 3 with hK
  have hK0 : 0 ≤ K := by positivity
  set e : ℝ := Real.exp (-(c / 2) * (m - L)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have htail : ∀ i ∈ PieceA.cubePts (0, 0, 0) (L * R),
      ∑ j ∈ PieceA.cubePts (0, 0, 0) n \ PieceA.cubePts (0, 0, 0) (m * R), G (j - i) ≤
        C_cov * A * (K * (R : ℝ) ^ 3) * e := by
    intro i hi
    refine kernel_tail_le_w10 R hR G (C_cov * A) c (m - L) (mul_nonneg hCcov hA) hc
      (by linarith) hG i _ fun j hj => ?_
    have hj' := (Finset.mem_sdiff.mp hj).2
    rw [mem_cube_iff_norm_w10, not_le] at hj'
    rw [mem_cube_iff_norm_w10] at hi
    push_cast at hi hj'
    have := norm_sub_norm_le j i
    linarith
  have hB0 : 0 ≤ C_cov * A * (K * (R : ℝ) ^ 3) * e := by positivity
  have hsum : ∑ i ∈ PieceA.cubePts (0, 0, 0) (L * R),
        |f ((i.1 : ℝ) / R, (i.2.1 : ℝ) / R, (i.2.2 : ℝ) / R)| *
          ∑ j ∈ PieceA.cubePts (0, 0, 0) n \ PieceA.cubePts (0, 0, 0) (m * R), G (j - i) ≤
      ((2 * L + 1) ^ 3 * (R : ℝ) ^ 3) * (F * (C_cov * A * (K * (R : ℝ) ^ 3) * e)) := by
    calc _ ≤ ∑ _i ∈ PieceA.cubePts (0, 0, 0) (L * R), F * (C_cov * A * (K * (R : ℝ) ^ 3) * e) :=
          Finset.sum_le_sum fun i hi =>
            (mul_le_mul_of_nonneg_left (htail i hi) (abs_nonneg _)).trans
              (mul_le_mul_of_nonneg_right (hF _) hB0)
      _ = (2 * (L * R) + 1 : ℝ) ^ 3 * (F * (C_cov * A * (K * (R : ℝ) ^ 3) * e)) := by
          rw [Finset.sum_const, card_cube_w10, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hF0 hB0)
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (by nlinarith) 3
  have hχ' : A * (R : ℝ) ^ 6 / S ^ 2 ≤ C_chi := by
    rw [div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hχ
    calc A * (R : ℝ) ^ 6 = A * (R : ℝ) ^ 3 * (R : ℝ) ^ 3 := by ring
      _ ≤ C_chi * S ^ 2 := hχ
  calc _ ≤ (|u| / S ^ 2) *
        (((2 * L + 1) ^ 3 * (R : ℝ) ^ 3) * (F * (C_cov * A * (K * (R : ℝ) ^ 3) * e))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (|u| * C_cov * F * (2 * L + 1) ^ 3 * K * e) * (A * (R : ℝ) ^ 6 / S ^ 2) := by
        field_simp
    _ ≤ (|u| * C_cov * F * (2 * L + 1) ^ 3 * K * e) * C_chi :=
        mul_le_mul_of_nonneg_left hχ' (by positivity)
    _ = _ := by ring

/-! ### The four-clause theorem -/

/-- Section 2 (standalone), `P232–280`: actual lattice smears
`X_{R,S}(f)(σ) = S⁻¹ ∑_i f(i / R) σ_i` of the free nearest-neighbor Ising model on the closed cube
`Q_n(0)` of `ℤ³` (coupling `β` at lattice distance one, field `h`). `‖·‖` is the sup norm on
`ℝ × ℝ × ℝ` and on `ℤ × ℤ × ℤ`. `TiltDominated Λ M c G` says that `G (i - j)` bounds the pair
covariances of `M` with added field `t c`, for every `t ∈ [0, 1]` (the premise `[DSS, Cor. 1.3]`).

1. Log-Laplace bound `(2.1)`, variance bound `(2.2)` and second-moment bound for the smear, for
 every real `f`, `n` and `h`. The kernel `G_crit` is used along the tilt, `G_pair` only at zero
 tilt.
2. If `f` vanishes for `‖x‖ > L`, the smear reads only the spins in `Q_{L R}(0)`. If the marginals
 of the finite cubes on `Q_{L R}(0)` converge to those of `μ` as `n → ∞`, then the characteristic
 function, mean, variance, second moment and log-Laplace function converge to those of `μ`, and
 the three bounds of Clause 1 hold for `μ`.
3. Riemann sums on the mesh `ℤ³ / R` of a continuous `g` that vanishes for `‖x‖ > L` converge to the
 integral of `g` over `[-L, L]³`; so do the mesh `L²` and `L¹` sums. Sites outside `Q_{L R}(0)` do
 not contribute.
4. Cutoff coupling for `u ≥ 0`: the field `(u / S) η(i / R)`, with `η = 1` for `‖x‖ ≤ m`, against the
 constant field `u / S`. The characteristic functions of the smear differ by at most the kernel mass
 between `Q_{L R}(0)` and the complement of `Q_{m R}(0)`. If the kernel decays exponentially on
 scale `R` with amplitude `C_cov * A_R`, `A_R * R ^ 3 ≤ C_chi * S ^ 2 / R ^ 3` and `L + 1 ≤ m`, this is at
 most `C_fu * exp (-(c_lat / 2) * (m - L))`, with `C_fu` and the rate
 independent of `n`, `R`, `S`, `β`, `A_R`, `η` and the kernel. The same comparison holds for the
 limits `n → ∞`, in a form valid for every `m`, and the bound tends to `0` as `m → ∞`. -/
theorem sec2_group1_actual_lattice_smears_bounds_and_cutoff_proof :
    let cubePts : ℤ × ℤ × ℤ → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
      Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ)) ×ˢ
        Finset.Icc (x.2.1 - (r : ℤ)) (x.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (x.2.2 - (r : ℤ)) (x.2.2 + (r : ℤ))
    let freeCubeModel : (x : ℤ × ℤ × ℤ) → (r : ℕ) → (β h : ℝ) → 0 ≤ β →
        FiniteIsingModel ↥(cubePts x r) := fun _ _ β h hβ =>
      { J := fun u v =>
          if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1 then β else 0
        J_symm := fun u v =>
          congrArg (fun n : ℤ => if n = 1 then β else 0)
            (congrArg₂ (fun a b : ℤ => a + b)
              (congrArg₂ (fun a b : ℤ => a + b)
                (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
              (abs_sub_comm u.1.2.2 v.1.2.2))
        J_nonneg := fun _ _ => ite_nonneg hβ le_rfl
        J_diag := fun u =>
          (congrArg (fun n : ℤ => if n = 1 then β else 0)
            (congrArg₂ (fun a b : ℤ => a + b)
              (congrArg₂ (fun a b : ℤ => a + b)
                ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
              ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans (ite_eq_right zero_ne_one)
        h := fun _ => h }
    -- the cube `Q_n(0)`, the mesh point `i / R`, and the smear over a finite set of sites
    let Q : ℕ → Finset (ℤ × ℤ × ℤ) := fun n => cubePts (0, 0, 0) n
    let pt : ℕ → ℤ × ℤ × ℤ → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let smear : (Λ : Finset (ℤ × ℤ × ℤ)) → ℕ → ℝ → (ℝ × ℝ × ℝ → ℝ) → SpinConfig ↥Λ → ℝ :=
      fun Λ R S f σ => S⁻¹ * ∑ i : ↥Λ, f (pt R i.1) * spinVal (σ i)
    let meshL2 : ℕ → ℕ → (ℝ × ℝ × ℝ → ℝ) → ℝ := fun n R f =>
      (1 / (R : ℝ) ^ 3) * ∑ i ∈ Q n, (f (pt R i)) ^ 2
    let meshL1 : ℕ → ℕ → (ℝ × ℝ × ℝ → ℝ) → ℝ := fun n R f =>
      (1 / (R : ℝ) ^ 3) * ∑ i ∈ Q n, |f (pt R i)|
    let kernelForm : ℕ → ℕ → (ℝ × ℝ × ℝ → ℝ) → (ℤ × ℤ × ℤ → ℝ) → ℝ := fun n R f G =>
      ∑ i ∈ Q n, ∑ j ∈ Q n, |f (pt R i)| * |f (pt R j)| * G (i - j)
    -- `[DSS, Cor. 1.3]` along the tilt `t c`, `t ∈ [0, 1]`
    let TiltDominated : (Λ : Finset (ℤ × ℤ × ℤ)) → FiniteIsingModel ↥Λ → (↥Λ → ℝ) →
        (ℤ × ℤ × ℤ → ℝ) → Prop := fun _ M c G =>
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
        (tiltedFiniteIsing M c t).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤
          G (i.1 - j.1)
    -- zero-tilt kernel bound with row sums at most `C_row * R ^ 3 * A_R`
    let PairDominated : (n R : ℕ) → FiniteIsingModel ↥(Q n) → (ℤ × ℤ × ℤ → ℝ) → ℝ → ℝ → Prop :=
      fun n R M G C_row A_R =>
        (∀ i j, M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G (i.1 - j.1)) ∧
        (∀ i ∈ Q n, ∑ j ∈ Q n, G (i - j) ≤ C_row * (R : ℝ) ^ 3 * A_R)
    let charFn : (Λ : Finset (ℤ × ℤ × ℤ)) → FiniteIsingModel ↥Λ → (SpinConfig ↥Λ → ℝ) → ℂ :=
      fun _ M X => ∑ σ, (M.prob σ : ℂ) * Complex.exp (Complex.I * (X σ : ℂ))
    -- Clause 1: finite-cube bounds for the actual smear
    (∀ (n R : ℕ) (S β h : ℝ) (hβ : 0 ≤ β) (f : ℝ × ℝ × ℝ → ℝ) (G_crit G_pair : ℤ × ℤ × ℤ → ℝ)
      (C_row c_S A_R : ℝ),
      1 ≤ R → 0 < S → 0 ≤ C_row → 0 < c_S → c_S * (R : ℝ) ^ 6 * A_R ≤ S ^ 2 →
      (∀ v, G_crit (-v) = G_crit v) → (∀ v, G_pair (-v) = G_pair v) →
      let M := freeCubeModel (0, 0, 0) n β h hβ
      let X := smear (Q n) R S f
      TiltDominated (Q n) M (fun i => S⁻¹ * f (pt R i.1)) G_crit →
      PairDominated n R M G_pair C_row A_R →
      Real.log (M.expect (fun σ => Real.exp (X σ - M.expect X))) ≤
        (1 / (2 * S ^ 2)) * kernelForm n R f G_crit ∧
      M.cov X X ≤ (C_row / c_S) * meshL2 n R f ∧
      (∀ C_mean : ℝ,
        (∀ i, |M.expect (fun σ => spinVal (σ i))| ≤ C_mean * S / (R : ℝ) ^ 3) →
        M.expect (fun σ => (X σ) ^ 2) ≤
          (C_row / c_S) * meshL2 n R f + (C_mean * meshL1 n R f) ^ 2)) ∧
    -- Clause 2: passage to a law `μ` on `ℤ³ → Bool` along the cubes `Q_n(0)`, `n → ∞`
    (∀ (L R : ℕ) (S β h : ℝ) (hβ : 0 ≤ β) (f : ℝ × ℝ × ℝ → ℝ)
      (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)),
      MeasureTheory.IsProbabilityMeasure μ → 1 ≤ R → 0 < S →
      (∀ x, (L : ℝ) < ‖x‖ → f x = 0) →
      let M := fun n => freeCubeModel (0, 0, 0) n β h hβ
      let X := fun n => smear (Q n) R S f
      let Xμ : ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun σ => smear (Q (L * R)) R S f (fun v => σ v.1)
      -- convergence of the marginals on `Q_{L R}(0)`
      (∀ α : SpinConfig ↥(Q (L * R)), Filter.Tendsto
        (fun n => (M n).expect (fun σ =>
          if ∀ (v : ↥(Q (L * R))) (hv : v.1 ∈ Q n), σ ⟨v.1, hv⟩ = α v then 1 else 0))
        Filter.atTop (nhds (μ {σ | ∀ v : ↥(Q (L * R)), σ v.1 = α v}).toReal)) →
      (∀ n, L * R ≤ n → ∀ σ : (ℤ × ℤ × ℤ) → Bool, X n (fun v => σ v.1) = Xμ σ) ∧
      Filter.Tendsto (fun n => charFn (Q n) (M n) (X n)) Filter.atTop
        (nhds (∫ σ, Complex.exp (Complex.I * (Xμ σ : ℂ)) ∂μ)) ∧
      Filter.Tendsto (fun n => (M n).expect (X n)) Filter.atTop (nhds (∫ σ, Xμ σ ∂μ)) ∧
      Filter.Tendsto (fun n => (M n).cov (X n) (X n)) Filter.atTop
        (nhds (∫ σ, (Xμ σ - ∫ τ, Xμ τ ∂μ) ^ 2 ∂μ)) ∧
      Filter.Tendsto (fun n => (M n).expect (fun σ => (X n σ) ^ 2)) Filter.atTop
        (nhds (∫ σ, (Xμ σ) ^ 2 ∂μ)) ∧
      Filter.Tendsto
        (fun n => Real.log ((M n).expect (fun σ => Real.exp (X n σ - (M n).expect (X n)))))
        Filter.atTop (nhds (Real.log (∫ σ, Real.exp (Xμ σ - ∫ τ, Xμ τ ∂μ) ∂μ))) ∧
      (∀ (G_crit G_pair : ℤ × ℤ × ℤ → ℝ) (C_row c_S A_R : ℝ),
        0 ≤ C_row → 0 < c_S → c_S * (R : ℝ) ^ 6 * A_R ≤ S ^ 2 →
        (∀ v, G_crit (-v) = G_crit v) → (∀ v, G_pair (-v) = G_pair v) →
        (∀ᶠ n in Filter.atTop,
          TiltDominated (Q n) (M n) (fun i => S⁻¹ * f (pt R i.1)) G_crit ∧
          PairDominated n R (M n) G_pair C_row A_R) →
        Real.log (∫ σ, Real.exp (Xμ σ - ∫ τ, Xμ τ ∂μ) ∂μ) ≤
          (1 / (2 * S ^ 2)) * kernelForm (L * R) R f G_crit ∧
        ∫ σ, (Xμ σ - ∫ τ, Xμ τ ∂μ) ^ 2 ∂μ ≤ (C_row / c_S) * meshL2 (L * R) R f ∧
        (∀ C_mean : ℝ,
          (∀ᶠ n in Filter.atTop, ∀ i,
            |(M n).expect (fun σ => spinVal (σ i))| ≤ C_mean * S / (R : ℝ) ^ 3) →
          ∫ σ, (Xμ σ) ^ 2 ∂μ ≤
            (C_row / c_S) * meshL2 (L * R) R f + (C_mean * meshL1 (L * R) R f) ^ 2))) ∧
    -- Clause 3: Riemann sums, and the mesh `L²` and `L¹` limits
    (∀ (L : ℕ) (g : ℝ × ℝ × ℝ → ℝ), Continuous g → (∀ x, (L : ℝ) < ‖x‖ → g x = 0) →
      let boxIntegral : (ℝ × ℝ × ℝ → ℝ) → ℝ := fun F =>
        ∫ x in Set.Icc (-L : ℝ) L, ∫ y in Set.Icc (-L : ℝ) L, ∫ z in Set.Icc (-L : ℝ) L,
          F (x, y, z)
      (∀ R : ℕ → ℕ, Filter.Tendsto R Filter.atTop Filter.atTop →
        Filter.Tendsto
          (fun k => (1 / (R k : ℝ) ^ 3) * ∑ i ∈ cubePts (0, 0, 0) (L * R k), g (pt (R k) i))
          Filter.atTop (nhds (boxIntegral g)) ∧
        Filter.Tendsto (fun k => meshL2 (L * R k) (R k) g) Filter.atTop
          (nhds (boxIntegral (fun x => (g x) ^ 2))) ∧
        Filter.Tendsto (fun k => meshL1 (L * R k) (R k) g) Filter.atTop
          (nhds (boxIntegral (fun x => |g x|)))) ∧
      (∀ n R : ℕ, 1 ≤ R → L * R ≤ n →
        meshL2 n R g = meshL2 (L * R) R g ∧ meshL1 n R g = meshL1 (L * R) R g)) ∧
    -- Clause 4: cutoff field `(u / S) η(i / R)` against the constant field `u / S`
    (∀ (L : ℕ) (u C_cov C_chi c_lat F_sup : ℝ) (f : ℝ × ℝ × ℝ → ℝ),
      0 ≤ u → 0 ≤ C_cov → 0 < c_lat →
      (∀ x, (L : ℝ) < ‖x‖ → f x = 0) → (∀ x, |f x| ≤ F_sup) →
      let C_fu : ℝ := |u| * C_cov * C_chi * F_sup * (2 * (L : ℝ) + 1) ^ 3 *
        (2 * (1 + 6 / c_lat)) ^ 3
      (∀ (m R : ℕ) (S β : ℝ) (hβ : 0 ≤ β) (η : ℝ × ℝ × ℝ → ℝ) (G : ℤ × ℤ × ℤ → ℝ),
        1 ≤ R → 0 < S →
        (∀ x, ‖x‖ ≤ (m : ℝ) → η x = 1) → (∀ x, 0 ≤ η x ∧ η x ≤ 1) → (∀ v, G (-v) = G v) →
        let M_hom : (n : ℕ) → FiniteIsingModel ↥(Q n) := fun n =>
          freeCubeModel (0, 0, 0) n β (u / S) hβ
        let M_cut : (n : ℕ) → FiniteIsingModel ↥(Q n) := fun n =>
          { freeCubeModel (0, 0, 0) n β 0 hβ with h := fun i => u / S * η (pt R i.1) }
        let restored : (n : ℕ) → ↥(Q n) → ℝ := fun _ i => u / S * (1 - η (pt R i.1))
        let X := fun n => smear (Q n) R S f
        -- the tilt by `(u / S) (1 - η)` joins the cutoff model to the homogeneous one
        (∀ n, tiltedFiniteIsing (M_cut n) (restored n) 0 = M_cut n ∧
          tiltedFiniteIsing (M_cut n) (restored n) 1 = M_hom n) ∧
        (∀ n, L * R ≤ n → TiltDominated (Q n) (M_cut n) (restored n) G →
          ‖charFn (Q n) (M_hom n) (X n) - charFn (Q n) (M_cut n) (X n)‖ ≤
            (|u| / S ^ 2) * ∑ i ∈ Q (L * R), |f (pt R i)| *
              ∑ j ∈ Q n \ Q (m * R), G (j - i)) ∧
        (∀ A_R : ℝ, 0 ≤ A_R →
          (∀ v : ℤ × ℤ × ℤ, (R : ℝ) ≤ ‖v‖ →
            G v ≤ C_cov * A_R * Real.exp (-c_lat * ‖v‖ / (R : ℝ))) →
          A_R * (R : ℝ) ^ 3 ≤ C_chi * S ^ 2 / (R : ℝ) ^ 3 →
          ((L : ℝ) + 1 ≤ m → ∀ n, L * R ≤ n → TiltDominated (Q n) (M_cut n) (restored n) G →
            ‖charFn (Q n) (M_hom n) (X n) - charFn (Q n) (M_cut n) (X n)‖ ≤
              C_fu * Real.exp (-(c_lat / 2) * ((m : ℝ) - L))) ∧
          -- the limits `n → ∞`, for every cutoff `m`
          ((∀ᶠ n in Filter.atTop, TiltDominated (Q n) (M_cut n) (restored n) G) →
            ∀ φ_hom φ_cut : ℂ,
            Filter.Tendsto (fun n => charFn (Q n) (M_hom n) (X n)) Filter.atTop (nhds φ_hom) →
            Filter.Tendsto (fun n => charFn (Q n) (M_cut n) (X n)) Filter.atTop (nhds φ_cut) →
            ‖φ_hom - φ_cut‖ ≤
              (2 + C_fu) * Real.exp (-(c_lat / 2) * ((m : ℝ) - L - 1))))) ∧
      Filter.Tendsto
        (fun m : ℕ => (2 + C_fu) * Real.exp (-(c_lat / 2) * ((m : ℝ) - L - 1)))
        Filter.atTop (nhds 0)) := by
  intro cubePts freeCubeModel Q pt smear meshL2 meshL1 kernelForm TiltDominated PairDominated charFn
  have hzero : ∀ (L R : ℕ), 1 ≤ R → ∀ f : ℝ × ℝ × ℝ → ℝ, (∀ x, (L : ℝ) < ‖x‖ → f x = 0) →
      ∀ i, i ∉ Q (L * R) → f (pt R i) = 0 := fun L R hR f hsupp i hi =>
    sample_zero_w10 L R hR f hsupp i hi
  have hmono : ∀ {r r' : ℕ}, r ≤ r' → Q r ⊆ Q r' := fun h => cube_mono_w10 h
  -- sums over `Q_n` of terms that vanish with `f` reduce to `Q_{L R}`
  have hL2 : ∀ (L R n : ℕ), 1 ≤ R → L * R ≤ n → ∀ f : ℝ × ℝ × ℝ → ℝ,
      (∀ x, (L : ℝ) < ‖x‖ → f x = 0) → meshL2 n R f = meshL2 (L * R) R f :=
    fun L R n hR hn f hsupp => congrArg (fun t => (1 / (R : ℝ) ^ 3) * t)
      (Finset.sum_subset (hmono hn) fun i _ hi => by
        rw [hzero L R hR f hsupp i hi, zero_pow two_ne_zero]).symm
  have hL1 : ∀ (L R n : ℕ), 1 ≤ R → L * R ≤ n → ∀ f : ℝ × ℝ × ℝ → ℝ,
      (∀ x, (L : ℝ) < ‖x‖ → f x = 0) → meshL1 n R f = meshL1 (L * R) R f :=
    fun L R n hR hn f hsupp => congrArg (fun t => (1 / (R : ℝ) ^ 3) * t)
      (Finset.sum_subset (hmono hn) fun i _ hi => by
        rw [hzero L R hR f hsupp i hi, abs_zero]).symm
  have hker : ∀ (L R n : ℕ), 1 ≤ R → L * R ≤ n → ∀ (f : ℝ × ℝ × ℝ → ℝ) (G : ℤ × ℤ × ℤ → ℝ),
      (∀ x, (L : ℝ) < ‖x‖ → f x = 0) → kernelForm n R f G = kernelForm (L * R) R f G := by
    intro L R n hR hn f G hsupp
    symm
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      (Finset.sum_subset (hmono hn) fun i _ hi => ?_)
    · refine Finset.sum_subset (hmono hn) fun j _ hj => ?_
      rw [hzero L R hR f hsupp j hj, abs_zero, mul_zero, zero_mul]
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [hzero L R hR f hsupp i hi, abs_zero, zero_mul, zero_mul]
  -- the finite-cube bounds, for an arbitrary Ising model on `Q_n`
  have hlog : ∀ (n R : ℕ) (S : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (G : ℤ × ℤ × ℤ → ℝ)
      (M : FiniteIsingModel ↥(Q n)), (∀ v, G (-v) = G v) →
      TiltDominated (Q n) M (fun i => S⁻¹ * f (pt R i.1)) G →
      Real.log (M.expect (fun σ => Real.exp (smear (Q n) R S f σ -
        M.expect (smear (Q n) R S f)))) ≤ (1 / (2 * S ^ 2)) * kernelForm n R f G := by
    intro n R S f G M hsymm hdom
    refine (smear_logLaplace_le_w10 M (fun i => f (pt R i.1)) S (fun i j => G (i.1 - j.1))
      (fun i j => by rw [← hsymm, neg_sub]) hdom).trans (le_of_eq ?_)
    congr 1
    rw [Finset.sum_coe_sort (Q n) (fun i => ∑ j : ↥(Q n), |f (pt R i)| * |f (pt R j.1)| *
      G (i - j.1))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort (Q n) (fun j =>
      |f (pt R i)| * |f (pt R j)| * G (i - j))
  have hvar : ∀ (n R : ℕ) (S : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (G : ℤ × ℤ × ℤ → ℝ) (C_row c_S A_R : ℝ)
      (M : FiniteIsingModel ↥(Q n)), 1 ≤ R → 0 < S → 0 ≤ C_row → 0 < c_S →
      c_S * (R : ℝ) ^ 6 * A_R ≤ S ^ 2 → (∀ v, G (-v) = G v) →
      PairDominated n R M G C_row A_R →
      M.cov (smear (Q n) R S f) (smear (Q n) R S f) ≤ (C_row / c_S) * meshL2 n R f := by
    intro n R S f G C_row c_S A_R M hR hS hCrow hcS hscale hsymm hdom
    have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr hR
    have hrow : ∀ i : ↥(Q n), ∑ j : ↥(Q n), G (i.1 - j.1) ≤ C_row * (R : ℝ) ^ 3 * A_R := fun i => by
      rw [Finset.sum_coe_sort (Q n) (fun j => G (i.1 - j))]
      exact hdom.2 i.1 i.2
    refine (smear_cov_le_w10 M (fun i => f (pt R i.1)) S⁻¹ (fun i j => G (i.1 - j.1))
      (C_row * (R : ℝ) ^ 3 * A_R) (fun i j => by rw [← hsymm, neg_sub]) hdom.1 hrow).trans ?_
    rw [Finset.sum_coe_sort (Q n) (fun i => (f (pt R i)) ^ 2)]
    change _ ≤ (C_row / c_S) * ((1 / (R : ℝ) ^ 3) * ∑ i ∈ Q n, (f (pt R i)) ^ 2)
    rw [← mul_assoc (C_row / c_S)]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg (f (pt R i)))
    have hratio : (R : ℝ) ^ 6 * A_R / S ^ 2 ≤ 1 / c_S := by
      rw [div_le_div_iff₀ (by positivity) hcS]
      linarith
    calc S⁻¹ ^ 2 * (C_row * (R : ℝ) ^ 3 * A_R)
        = C_row / (R : ℝ) ^ 3 * ((R : ℝ) ^ 6 * A_R / S ^ 2) := by field_simp
      _ ≤ C_row / (R : ℝ) ^ 3 * (1 / c_S) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = C_row / c_S * (1 / (R : ℝ) ^ 3) := by ring
  have hmom : ∀ (n R : ℕ) (S v C_mean : ℝ) (f : ℝ × ℝ × ℝ → ℝ) (M : FiniteIsingModel ↥(Q n)),
      0 < S → M.cov (smear (Q n) R S f) (smear (Q n) R S f) ≤ v →
      (∀ i, |M.expect (fun σ => spinVal (σ i))| ≤ C_mean * S / (R : ℝ) ^ 3) →
      M.expect (fun σ => (smear (Q n) R S f σ) ^ 2) ≤ v + (C_mean * meshL1 n R f) ^ 2 := by
    intro n R S v C_mean f M hS hcov hmean
    refine (smear_second_moment_le_w10 M (fun i => f (pt R i.1)) S⁻¹ v _ (inv_pos.mpr hS).le
      hcov hmean).trans (le_of_eq ?_)
    rw [Finset.sum_coe_sort (Q n) (fun i => |f (pt R i)|)]
    change _ = v + (C_mean * ((1 / (R : ℝ) ^ 3) * ∑ i ∈ Q n, |f (pt R i)|)) ^ 2
    have hcoef : S⁻¹ * (C_mean * S / (R : ℝ) ^ 3) = C_mean * (1 / (R : ℝ) ^ 3) := by
      field_simp
    rw [hcoef, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Clause 1
    intro n R S β h hβ f G_crit G_pair C_row c_S A_R hR hS hCrow hcS hscale hsc hsp M X htilt hpair
    have hv := hvar n R S f G_pair C_row c_S A_R M hR hS hCrow hcS hscale hsp hpair
    exact ⟨hlog n R S f G_crit M hsc htilt, hv, fun C_mean hmean =>
      hmom n R S _ C_mean f M hS hv hmean⟩
  · -- Clause 2
    intro L R S β h hβ f μ hμ hR hS hsupp M X Xμ hmarg
    have hread : ∀ n (hn : L * R ≤ n) (σ : SpinConfig ↥(Q n)),
        X n σ = smear (Q (L * R)) R S f (fun v => σ ⟨v.1, hmono hn v.2⟩) := by
      intro n hn σ
      change S⁻¹ * ∑ i : ↥(Q n), f (pt R i.1) * spinVal (σ i) =
        S⁻¹ * ∑ i : ↥(Q (L * R)), f (pt R i.1) * spinVal (σ ⟨i.1, hmono hn i.2⟩)
      congr 1
      let F : ℤ × ℤ × ℤ → ℝ := fun i =>
        if hi : i ∈ Q n then f (pt R i) * spinVal (σ ⟨i, hi⟩) else 0
      have h1 : ∀ i : ↥(Q n), f (pt R i.1) * spinVal (σ i) = F i.1 := fun i => by
        simp only [F, dite_eq_left i.2]
      have h2 : ∀ i : ↥(Q (L * R)), f (pt R i.1) * spinVal (σ ⟨i.1, hmono hn i.2⟩) = F i.1 :=
        fun i => by simp only [F, dite_eq_left (hmono hn i.2)]
      simp_rw [h1, h2]
      rw [Finset.sum_coe_sort (Q n) F, Finset.sum_coe_sort (Q (L * R)) F]
      symm
      refine Finset.sum_subset (hmono hn) fun i hi hi' => ?_
      simp only [F, dite_eq_left hi, hzero L R hR f hsupp i hi', zero_mul]
    obtain ⟨hchar, hmean, hcov, hsq, hlogl⟩ := tendsto_smear_functionals_w10 μ (Q (L * R)) Q M
      (L * R) (fun n hn => hmono hn) hmarg (smear (Q (L * R)) R S f) X hread
    refine ⟨fun n hn σ => hread n hn _, hchar, hmean, hcov, hsq, hlogl, ?_⟩
    intro G_crit G_pair C_row c_S A_R hCrow hcS hscale hsc hsp hdom
    have hlarge : ∀ᶠ n in atTop, L * R ≤ n := eventually_ge_atTop (L * R)
    have hvarn : ∀ᶠ n in atTop, (M n).cov (X n) (X n) ≤ (C_row / c_S) * meshL2 (L * R) R f := by
      filter_upwards [hdom, hlarge] with n hn hLn
      rw [← hL2 L R n hR hLn f hsupp]
      exact hvar n R S f G_pair C_row c_S A_R (M n) hR hS hCrow hcS hscale hsp hn.2
    refine ⟨le_of_tendsto hlogl ?_, le_of_tendsto hcov hvarn, fun C_mean hmeans =>
      le_of_tendsto hsq ?_⟩
    · filter_upwards [hdom, hlarge] with n hn hLn
      rw [← hker L R n hR hLn f G_crit hsupp]
      exact hlog n R S f G_crit (M n) hsc hn.1
    · filter_upwards [hvarn, hmeans, hlarge] with n hvn hmn hLn
      rw [← hL1 L R n hR hLn f hsupp]
      exact hmom n R S _ C_mean f (M n) hS hvn hmn
  · -- Clause 3
    intro L g hg hsupp boxIntegral
    have hriem : ∀ G : ℝ × ℝ × ℝ → ℝ, Continuous G → (∀ x, (L : ℝ) < ‖x‖ → G x = 0) →
        ∀ R : ℕ → ℕ, Tendsto R atTop atTop →
        Tendsto (fun k => (1 / (R k : ℝ) ^ 3) * ∑ i ∈ cubePts (0, 0, 0) (L * R k), G (pt (R k) i))
          atTop (𝓝 (boxIntegral G)) := by
      intro G hG hGsupp R hR
      have hcongr : ∀ k, ∑ i ∈ cubePts (0, 0, 0) (L * R k), G (pt (R k) i) =
          ∑ a ∈ Finset.Icc (-((L * R k : ℕ) : ℤ)) ((L * R k : ℕ) : ℤ),
            ∑ b ∈ Finset.Icc (-((L * R k : ℕ) : ℤ)) ((L * R k : ℕ) : ℤ),
              ∑ c ∈ Finset.Icc (-((L * R k : ℕ) : ℤ)) ((L * R k : ℕ) : ℤ),
                G ((a : ℝ) / R k, (b : ℝ) / R k, (c : ℝ) / R k) := by
        intro k
        simp only [cubePts, pt, Finset.sum_product, zero_sub, zero_add]
      simp only [hcongr]
      exact tendsto_riemann_w10 L G hG hGsupp R hR
    refine ⟨fun R hR => ⟨hriem g hg hsupp R hR, ?_, ?_⟩, fun n R hR hn =>
      ⟨hL2 L R n hR hn g hsupp, hL1 L R n hR hn g hsupp⟩⟩
    · exact hriem (fun x => (g x) ^ 2) (hg.pow 2)
        (fun x hx => by rw [hsupp x hx, zero_pow two_ne_zero]) R hR
    · exact hriem (fun x => |g x|) hg.abs (fun x hx => by rw [hsupp x hx, abs_zero]) R hR
  · -- Clause 4
    intro L u C_cov C_chi c_lat F_sup f hu hCcov hc hsupp hF C_fu
    have hF0 : 0 ≤ F_sup := (abs_nonneg _).trans (hF 0)
    refine ⟨?_, ?_⟩
    · intro m R S β hβ η G hR hS hη1 hη hsymm M_hom M_cut restored X
      have hpath1 : ∀ n, tiltedFiniteIsing (M_cut n) (restored n) 1 = M_hom n := by
        intro n
        have hfield : (fun i : ↥(Q n) => u / S * η (pt R i.1) + 1 * (u / S * (1 - η (pt R i.1)))) =
            fun _ => u / S := funext fun i => by ring
        simp only [tiltedFiniteIsing, M_cut, M_hom, restored, hfield, freeCubeModel]
        rfl
      have hpath0 : ∀ n, tiltedFiniteIsing (M_cut n) (restored n) 0 = M_cut n := by
        intro n
        simp only [tiltedFiniteIsing, zero_mul, add_zero]
      have hkernel : ∀ n, L * R ≤ n → TiltDominated (Q n) (M_cut n) (restored n) G →
          ‖charFn (Q n) (M_hom n) (X n) - charFn (Q n) (M_cut n) (X n)‖ ≤
            (|u| / S ^ 2) * ∑ i ∈ Q (L * R), |f (pt R i)| *
              ∑ j ∈ Q n \ Q (m * R), G (j - i) := by
        intro n hn hdom
        rw [← hpath1 n]
        exact cutoff_kernel_bound_w10 n L R m hR hn S u hS hu f hsupp η hη1 hη G hsymm (M_cut n)
          hdom
      refine ⟨fun n => ⟨hpath0 n, hpath1 n⟩, hkernel, ?_⟩
      intro A_R hA hdecay hχ
      have hexp : (L : ℝ) + 1 ≤ m → ∀ n, L * R ≤ n →
          TiltDominated (Q n) (M_cut n) (restored n) G →
          ‖charFn (Q n) (M_hom n) (X n) - charFn (Q n) (M_cut n) (X n)‖ ≤
            C_fu * Real.exp (-(c_lat / 2) * ((m : ℝ) - L)) := fun hm n hn hdom =>
        (hkernel n hn hdom).trans (cutoff_exponential_bound_w10 n L R m hR S u A_R C_cov C_chi c_lat
          F_sup hS hA hCcov hc f hF G hdecay hχ hm)
      refine ⟨hexp, ?_⟩
      intro hdom φ_hom φ_cut hhom hcut
      have hChi : 0 ≤ C_chi := by
        have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr hR
        have h1 : 0 ≤ C_chi * S ^ 2 / (R : ℝ) ^ 3 := le_trans (by positivity) hχ
        have h2 : 0 ≤ C_chi * (S ^ 2 / (R : ℝ) ^ 3) := by rwa [← mul_div_assoc]
        exact nonneg_of_mul_nonneg_left h2 (by positivity)
      have hCfu : 0 ≤ C_fu := by
        simp only [C_fu]; positivity
      refine le_of_tendsto (hhom.sub hcut).norm ?_
      by_cases hm : (L : ℝ) + 1 ≤ m
      · filter_upwards [hdom, eventually_ge_atTop (L * R)] with n hn hLn
        refine (hexp hm n hLn hn).trans (mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_)
          (Real.exp_pos _).le (by linarith))
        nlinarith
      · refine Eventually.of_forall fun n => ?_
        have hmL : (m : ℝ) - L - 1 ≤ 0 := by linarith [not_le.mp hm]
        have hone : 1 ≤ Real.exp (-(c_lat / 2) * ((m : ℝ) - L - 1)) :=
          Real.one_le_exp (by nlinarith)
        have h1 : ‖charFn (Q n) (M_hom n) (X n)‖ ≤ 1 := norm_charFn_le_one_w10 (M_hom n) (X n)
        have h2 : ‖charFn (Q n) (M_cut n) (X n)‖ ≤ 1 := norm_charFn_le_one_w10 (M_cut n) (X n)
        calc ‖charFn (Q n) (M_hom n) (X n) - charFn (Q n) (M_cut n) (X n)‖ ≤ 1 + 1 :=
              (norm_sub_le _ _).trans (add_le_add h1 h2)
          _ ≤ (2 + C_fu) * 1 := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left hone (by linarith)
    · have hlin : Tendsto (fun m : ℕ => -(c_lat / 2) * ((m : ℝ) - L - 1)) atTop atBot := by
        refine Tendsto.const_mul_atTop_of_neg (by linarith) ?_
        have hshift : (fun m : ℕ => (m : ℝ) - L - 1) = fun m : ℕ => (m : ℝ) + (-(L : ℝ) - 1) :=
          funext fun m => by ring
        rw [hshift]
        exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (2 + C_fu)

end IsingStableParticles.Proofs
