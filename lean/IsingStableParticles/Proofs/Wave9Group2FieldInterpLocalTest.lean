-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.Wave2Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: restoring the interior field in the local test `(3.2)` (`P418–430`)

One standalone three-clause theorem on an arbitrary `FiniteIsingModel V`, with no new `Defs`. The
interpolation `M_t = tiltedFiniteIsing M₀ c t` adds `t * c i` to the field at each site `i`.
1. **Exact derivatives.** The derivative of a mean is the covariance with the field-tilt observable
 `Y`, the derivative of a pinned mean is the pinned covariance with the unpinned part of `Y`, and
 the derivative of a covariance is the mean of the product of the three centered observables.
2. **Cauchy–Schwarz bounds.** An observable `f` of range at most `D_LB` is within `D_LB` of each of
 its means, so both kinds of derivative are at most `D_LB` times square roots of variances.
3. **Transfer of `(3.2)`.** The mean value theorem on `[0, 1]` carries the local test from zero
 interior field with `η / 2` to the restored interior field with `η` and the same `K`, if the
 interior field is small enough.

All three clauses are read off from weighted averages over a finite set of configurations: the full
configuration space for unpinned means, and `pinConfigs B τ` for pinned means.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Weighted averages over a finite set -/

/-- A normalized weighted average is the ratio of the weighted sum and the total weight. -/
private lemma mean_eq_ratio {α : Type*} (Ω : Finset α) (w f : α → ℝ) :
    (∑ a ∈ Ω, w a / (∑ b ∈ Ω, w b) * f a) = (∑ a ∈ Ω, w a * f a) / (∑ b ∈ Ω, w b) := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => div_mul_eq_mul_div _ _ _

/-- The average of a product of two centered observables. -/
private lemma mean_centered_two {α : Type*} (Ω : Finset α) (p f g : α → ℝ)
    (hp : ∑ a ∈ Ω, p a = 1) :
    (∑ a ∈ Ω, p a * ((f a - ∑ b ∈ Ω, p b * f b) * (g a - ∑ b ∈ Ω, p b * g b))) =
      (∑ a ∈ Ω, p a * (f a * g a)) - (∑ b ∈ Ω, p b * f b) * (∑ b ∈ Ω, p b * g b) := by
  have key : ∀ mf mg : ℝ, (∑ a ∈ Ω, p a * ((f a - mf) * (g a - mg))) =
      (∑ a ∈ Ω, p a * (f a * g a)) - mg * (∑ a ∈ Ω, p a * f a) - mf * (∑ a ∈ Ω, p a * g a) +
        mf * mg * (∑ a ∈ Ω, p a) := by
    intro mf mg
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [key, hp]
  ring

/-- The average of a product of three centered observables. -/
private lemma mean_centered_three {α : Type*} (Ω : Finset α) (p f g k : α → ℝ)
    (hp : ∑ a ∈ Ω, p a = 1) :
    (∑ a ∈ Ω, p a * ((f a - ∑ b ∈ Ω, p b * f b) * (g a - ∑ b ∈ Ω, p b * g b) *
        (k a - ∑ b ∈ Ω, p b * k b))) =
      (∑ a ∈ Ω, p a * (f a * g a * k a)) -
        (∑ a ∈ Ω, p a * (f a * g a)) * (∑ b ∈ Ω, p b * k b) -
        (∑ a ∈ Ω, p a * (f a * k a)) * (∑ b ∈ Ω, p b * g b) -
        (∑ b ∈ Ω, p b * f b) * (∑ a ∈ Ω, p a * (g a * k a)) +
        2 * ((∑ b ∈ Ω, p b * f b) * (∑ b ∈ Ω, p b * g b) * (∑ b ∈ Ω, p b * k b)) := by
  have key : ∀ mf mg mk : ℝ, (∑ a ∈ Ω, p a * ((f a - mf) * (g a - mg) * (k a - mk))) =
      (∑ a ∈ Ω, p a * (f a * g a * k a)) - mk * (∑ a ∈ Ω, p a * (f a * g a)) -
        mg * (∑ a ∈ Ω, p a * (f a * k a)) - mf * (∑ a ∈ Ω, p a * (g a * k a)) +
        mg * mk * (∑ a ∈ Ω, p a * f a) + mf * mk * (∑ a ∈ Ω, p a * g a) +
        mf * mg * (∑ a ∈ Ω, p a * k a) - mf * mg * mk * (∑ a ∈ Ω, p a) := by
    intro mf mg mk
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [key, hp]
  ring

/-- An observable of range at most `D` is within `D` of its average. -/
private lemma abs_sub_mean_le {α : Type*} (Ω : Finset α) (p f : α → ℝ) (D : ℝ)
    (hp0 : ∀ a ∈ Ω, 0 ≤ p a) (hp : ∑ a ∈ Ω, p a = 1) (hf : ∀ a b, |f a - f b| ≤ D) (a : α) :
    |f a - ∑ b ∈ Ω, p b * f b| ≤ D := by
  have hconv : f a - ∑ b ∈ Ω, p b * f b = ∑ b ∈ Ω, p b * (f a - f b) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
  rw [hconv]
  calc |∑ b ∈ Ω, p b * (f a - f b)| ≤ ∑ b ∈ Ω, |p b * (f a - f b)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ Ω, p b * D := Finset.sum_le_sum fun b hb => by
        rw [abs_mul, abs_of_nonneg (hp0 b hb)]
        exact mul_le_mul_of_nonneg_left (hf a b) (hp0 b hb)
    _ = D := by rw [← Finset.sum_mul, hp, one_mul]

/-- Cauchy–Schwarz for a weighted average of three factors, the first of them bounded by `D`. -/
private lemma abs_mean_triple_le {α : Type*} (Ω : Finset α) (p u v z : α → ℝ) (D Vv Vz : ℝ)
    (hp0 : ∀ a ∈ Ω, 0 ≤ p a) (hD : 0 ≤ D) (hu : ∀ a ∈ Ω, |u a| ≤ D)
    (hv : (∑ a ∈ Ω, p a * (v a * v a)) ≤ Vv) (hz : (∑ a ∈ Ω, p a * (z a * z a)) ≤ Vz) :
    |∑ a ∈ Ω, p a * (u a * v a * z a)| ≤ D * Real.sqrt Vv * Real.sqrt Vz := by
  have hsq : ∀ (y : α → ℝ), ∀ a ∈ Ω, (Real.sqrt (p a) * |y a|) ^ 2 = p a * (y a * y a) := by
    intro y a ha
    rw [mul_pow, Real.sq_sqrt (hp0 a ha), sq_abs, sq]
  have hcs : (∑ a ∈ Ω, p a * (|v a| * |z a|)) ≤ Real.sqrt Vv * Real.sqrt Vz := by
    calc (∑ a ∈ Ω, p a * (|v a| * |z a|))
        = ∑ a ∈ Ω, (Real.sqrt (p a) * |v a|) * (Real.sqrt (p a) * |z a|) :=
          Finset.sum_congr rfl fun a ha => by
            rw [mul_mul_mul_comm, Real.mul_self_sqrt (hp0 a ha)]
      _ ≤ Real.sqrt (∑ a ∈ Ω, (Real.sqrt (p a) * |v a|) ^ 2) *
            Real.sqrt (∑ a ∈ Ω, (Real.sqrt (p a) * |z a|) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ Real.sqrt Vv * Real.sqrt Vz := by
          rw [Finset.sum_congr rfl (hsq v), Finset.sum_congr rfl (hsq z)]
          exact mul_le_mul (Real.sqrt_le_sqrt hv) (Real.sqrt_le_sqrt hz)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc |∑ a ∈ Ω, p a * (u a * v a * z a)| ≤ ∑ a ∈ Ω, |p a * (u a * v a * z a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Ω, D * (p a * (|v a| * |z a|)) := Finset.sum_le_sum fun a ha => by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hp0 a ha)]
        have hrest : 0 ≤ p a * (|v a| * |z a|) :=
          mul_nonneg (hp0 a ha) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        calc p a * (|u a| * |v a| * |z a|) = |u a| * (p a * (|v a| * |z a|)) := by ring
          _ ≤ D * (p a * (|v a| * |z a|)) := mul_le_mul_of_nonneg_right (hu a ha) hrest
    _ = D * (∑ a ∈ Ω, p a * (|v a| * |z a|)) := (Finset.mul_sum _ _ _).symm
    _ ≤ D * (Real.sqrt Vv * Real.sqrt Vz) := mul_le_mul_of_nonneg_left hcs hD
    _ = D * Real.sqrt Vv * Real.sqrt Vz := (mul_assoc _ _ _).symm

/-- Centering turns an affine relation `g = h * r + k` on `Ω` into a linear one. -/
private lemma centered_affine {α : Type*} (Ω : Finset α) (p g r : α → ℝ) (h k : ℝ)
    (hp : ∑ a ∈ Ω, p a = 1) (hg : ∀ a ∈ Ω, g a = h * r a + k) :
    ∀ a ∈ Ω, g a - ∑ b ∈ Ω, p b * g b = h * (r a - ∑ b ∈ Ω, p b * r b) := by
  have hmean : (∑ b ∈ Ω, p b * g b) = h * (∑ b ∈ Ω, p b * r b) + k := by
    calc (∑ b ∈ Ω, p b * g b) = ∑ b ∈ Ω, (h * (p b * r b) + p b * k) :=
          Finset.sum_congr rfl fun b hb => by rw [hg b hb]; ring
      _ = h * (∑ b ∈ Ω, p b * r b) + k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp, one_mul]
  intro a ha
  rw [hmean, hg a ha]
  ring

/-- Derivative of a weighted average under an exponential tilt of the weights by `s * X`. -/
private lemma hasDerivAt_tilted_mean {α : Type*} (Ω : Finset α) (w X f : α → ℝ)
    (W : ℝ → α → ℝ) (hW : ∀ s a, W s a = w a * Real.exp (s * X a)) (t : ℝ)
    (hZ0 : (∑ b ∈ Ω, W t b) ≠ 0) :
    HasDerivAt (fun s : ℝ => ∑ a ∈ Ω, W s a / (∑ b ∈ Ω, W s b) * f a)
      ((∑ a ∈ Ω, W t a / (∑ b ∈ Ω, W t b) * (f a * X a)) -
        (∑ a ∈ Ω, W t a / (∑ b ∈ Ω, W t b) * f a) *
          (∑ a ∈ Ω, W t a / (∑ b ∈ Ω, W t b) * X a)) t := by
  have hterm : ∀ a, HasDerivAt (fun s : ℝ => W s a) (W t a * X a) t := by
    intro a
    have hexp : HasDerivAt (fun s : ℝ => w a * Real.exp (s * X a))
        (w a * (Real.exp (t * X a) * X a)) t := (hasDerivAt_mul_const (X a)).exp.const_mul (w a)
    have hfun : (fun s : ℝ => W s a) = fun s : ℝ => w a * Real.exp (s * X a) :=
      funext fun s => hW s a
    rw [hfun, hW t a, mul_assoc]
    exact hexp
  have hnum : HasDerivAt (fun s : ℝ => ∑ a ∈ Ω, W s a * f a) (∑ a ∈ Ω, W t a * X a * f a) t :=
    HasDerivAt.fun_sum fun a _ => (hterm a).mul_const (f a)
  have hden : HasDerivAt (fun s : ℝ => ∑ a ∈ Ω, W s a) (∑ a ∈ Ω, W t a * X a) t :=
    HasDerivAt.fun_sum fun a _ => hterm a
  have hquot := hnum.fun_div hden hZ0
  have hswap : (∑ a ∈ Ω, W t a * X a * f a) = ∑ a ∈ Ω, W t a * (f a * X a) :=
    Finset.sum_congr rfl fun a _ => by ring
  simp only [mean_eq_ratio]
  rw [hswap] at hquot
  refine hquot.congr_deriv ?_
  field_simp

/-! ### Pinned and unpinned Gibbs averages along the field tilt -/

private lemma weight_pos' {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ : SpinConfig V) : 0 < M.weight σ :=
  Real.exp_pos _

private lemma partFn_pos' {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) : 0 < ∑ σ : SpinConfig V, M.weight σ :=
  Finset.sum_pos (fun σ _ => weight_pos' M σ) ⟨fun _ => false, Finset.mem_univ _⟩

private lemma pin_weight_pos {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B : Finset V) (τ : SpinConfig B) :
    0 < ∑ σ ∈ pinConfigs B τ, M.weight σ := by
  refine Finset.sum_pos (fun σ _ => weight_pos' M σ)
    ⟨fun v => if hv : v ∈ B then τ ⟨v, hv⟩ else false, ?_⟩
  unfold pinConfigs
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, fun v => by simp [v.2]⟩

/-- The field tilt multiplies each Gibbs weight by `exp (t * Y σ)`. -/
private lemma tilted_weight {V : Type*} [Fintype V] [DecidableEq V]
    (M₀ : FiniteIsingModel V) (c : V → ℝ) (t : ℝ) (σ : SpinConfig V) :
    (tiltedFiniteIsing M₀ c t).weight σ =
      M₀.weight σ * Real.exp (t * ∑ i : V, c i * spinVal (σ i)) := by
  unfold FiniteIsingModel.weight FiniteIsingModel.hamiltonian tiltedFiniteIsing
  rw [← Real.exp_add]
  congr 1
  have hsum : (∑ i : V, (M₀.h i + t * c i) * spinVal (σ i)) =
      (∑ i : V, M₀.h i * spinVal (σ i)) + t * ∑ i : V, c i * spinVal (σ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

private lemma tilted_zero {V : Type*} [Fintype V] [DecidableEq V]
    (M₀ : FiniteIsingModel V) (c : V → ℝ) : tiltedFiniteIsing M₀ c 0 = M₀ := by
  cases M₀
  simp [tiltedFiniteIsing]

/-- Normalized pinned Gibbs weights. -/
private lemma condExpect_eq_mean {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B : Finset V) (τ : SpinConfig B) (f : SpinConfig V → ℝ) :
    M.condExpect B τ f = ∑ σ ∈ pinConfigs B τ,
      M.weight σ / (∑ σ' ∈ pinConfigs B τ, M.weight σ') * f σ :=
  (mean_eq_ratio _ _ _).symm

private lemma pin_mean_one {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B : Finset V) (τ : SpinConfig B) :
    (∑ σ ∈ pinConfigs B τ, M.weight σ / (∑ σ' ∈ pinConfigs B τ, M.weight σ')) = 1 := by
  rw [← Finset.sum_div]
  exact div_self (pin_weight_pos M B τ).ne'

private lemma prob_sum_one {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) : (∑ σ : SpinConfig V, M.prob σ) = 1 := by
  unfold FiniteIsingModel.prob FiniteIsingModel.partFn
  rw [← Finset.sum_div]
  exact div_self (partFn_pos' M).ne'

private lemma prob_nonneg' {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ : SpinConfig V) : 0 ≤ M.prob σ :=
  div_nonneg (weight_pos' M σ).le (partFn_pos' M).le

/-- The covariance is the mean of the product of the centered observables. -/
private lemma cov_eq_centered {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f g : SpinConfig V → ℝ) :
    M.cov f g = M.expect (fun σ => (f σ - M.expect f) * (g σ - M.expect g)) :=
  (mean_centered_two Finset.univ M.prob f g (prob_sum_one M)).symm

/-- On `pinConfigs B τ` the pinned part of a linear spin observable is a constant. -/
private lemma pinned_split {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → ℝ) (B : Finset V) (τ : SpinConfig B) :
    ∀ σ ∈ pinConfigs B τ, (∑ i : V, c i * spinVal (σ i)) =
      (∑ i ∈ Finset.univ \ B, c i * spinVal (σ i)) + ∑ i : B, c i.1 * spinVal (τ i) := by
  intro σ hσ
  have hpin : ∀ v : B, σ v.1 = τ v := (Finset.mem_filter.mp hσ).2
  rw [← Finset.sum_sdiff (Finset.subset_univ B), ← Finset.sum_coe_sort B]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hpin i]

/-! ### Clause 1: exact derivatives -/

private lemma hasDerivAt_expect {V : Type*} [Fintype V] [DecidableEq V]
    (M₀ : FiniteIsingModel V) (c : V → ℝ) (f : SpinConfig V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (tiltedFiniteIsing M₀ c s).expect f)
      ((tiltedFiniteIsing M₀ c t).cov f (fun σ => ∑ i : V, c i * spinVal (σ i))) t :=
  hasDerivAt_tilted_mean Finset.univ M₀.weight (fun σ => ∑ i : V, c i * spinVal (σ i)) f
    (fun s σ => (tiltedFiniteIsing M₀ c s).weight σ) (fun s σ => tilted_weight M₀ c s σ) t
    (partFn_pos' _).ne'

private lemma hasDerivAt_condExpect {V : Type*} [Fintype V] [DecidableEq V]
    (M₀ : FiniteIsingModel V) (c : V → ℝ) (f : SpinConfig V → ℝ) (B : Finset V)
    (τ : SpinConfig B) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (tiltedFiniteIsing M₀ c s).condExpect B τ f)
      ((tiltedFiniteIsing M₀ c t).condExpect B τ (fun σ =>
        (f σ - (tiltedFiniteIsing M₀ c t).condExpect B τ f) *
          ((∑ i ∈ Finset.univ \ B, c i * spinVal (σ i)) -
            (tiltedFiniteIsing M₀ c t).condExpect B τ
              (fun σ' => ∑ i ∈ Finset.univ \ B, c i * spinVal (σ' i))))) t := by
  have hder := hasDerivAt_tilted_mean (pinConfigs B τ) M₀.weight
    (fun σ => ∑ i : V, c i * spinVal (σ i)) f
    (fun s σ => (tiltedFiniteIsing M₀ c s).weight σ) (fun s σ => tilted_weight M₀ c s σ) t
    (pin_weight_pos _ B τ).ne'
  have hone := pin_mean_one (tiltedFiniteIsing M₀ c t) B τ
  rw [← mean_centered_two _ _ f _ hone] at hder
  simp only [condExpect_eq_mean]
  refine hder.congr_deriv (Finset.sum_congr rfl fun σ hσ => ?_)
  have hcent := centered_affine (pinConfigs B τ) _
    (fun σ' => ∑ i : V, c i * spinVal (σ' i))
    (fun σ' => ∑ i ∈ Finset.univ \ B, c i * spinVal (σ' i)) 1
    (∑ i : B, c i.1 * spinVal (τ i)) hone
    (fun σ' hσ' => by rw [one_mul]; exact pinned_split c B τ σ' hσ') σ hσ
  rw [hcent, one_mul]

private lemma hasDerivAt_cov {V : Type*} [Fintype V] [DecidableEq V]
    (M₀ : FiniteIsingModel V) (c : V → ℝ) (f Z : SpinConfig V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (tiltedFiniteIsing M₀ c s).cov f Z)
      ((tiltedFiniteIsing M₀ c t).expect (fun σ =>
        (f σ - (tiltedFiniteIsing M₀ c t).expect f) *
          (Z σ - (tiltedFiniteIsing M₀ c t).expect Z) *
          ((∑ i : V, c i * spinVal (σ i)) -
            (tiltedFiniteIsing M₀ c t).expect (fun σ' => ∑ i : V, c i * spinVal (σ' i))))) t := by
  have hder := (hasDerivAt_expect M₀ c (fun σ => f σ * Z σ) t).fun_sub
    ((hasDerivAt_expect M₀ c f t).fun_mul (hasDerivAt_expect M₀ c Z t))
  refine hder.congr_deriv ?_
  have hthree := mean_centered_three Finset.univ (tiltedFiniteIsing M₀ c t).prob f Z
    (fun σ => ∑ i : V, c i * spinVal (σ i)) (prob_sum_one _)
  refine Eq.trans ?_ hthree.symm
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  ring

/-! ### Clause 2: Cauchy–Schwarz bounds -/

private lemma abs_condCov_le {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f Y : SpinConfig V → ℝ) (D V_Y : ℝ) (hD : 0 ≤ D)
    (hf : ∀ σ₁ σ₂ : SpinConfig V, |f σ₁ - f σ₂| ≤ D) (B : Finset V) (τ : SpinConfig B)
    (hY : M.condExpect B τ (fun σ => (Y σ - M.condExpect B τ Y) * (Y σ - M.condExpect B τ Y)) ≤
      V_Y) :
    |M.condExpect B τ (fun σ => (f σ - M.condExpect B τ f) * (Y σ - M.condExpect B τ Y))| ≤
      D * Real.sqrt V_Y := by
  have hone := pin_mean_one M B τ
  have hp0 : ∀ σ ∈ pinConfigs B τ,
      0 ≤ M.weight σ / (∑ σ' ∈ pinConfigs B τ, M.weight σ') :=
    fun σ _ => div_nonneg (weight_pos' M σ).le (pin_weight_pos M B τ).le
  simp only [condExpect_eq_mean] at hY ⊢
  have hbound := abs_mean_triple_le (pinConfigs B τ) _ _ (fun _ => 1) _ D 1 V_Y hp0 hD
    (fun σ _ => abs_sub_mean_le _ _ f D hp0 hone hf σ) (by simp [hone]) hY
  simpa only [mul_one, Real.sqrt_one] using hbound

private lemma abs_centered_three_le {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f Z Y : SpinConfig V → ℝ) (D V_Y V_Z : ℝ) (hD : 0 ≤ D)
    (hf : ∀ σ₁ σ₂ : SpinConfig V, |f σ₁ - f σ₂| ≤ D) (hY : M.cov Y Y ≤ V_Y)
    (hZ : M.cov Z Z ≤ V_Z) :
    |M.expect (fun σ => (f σ - M.expect f) * (Z σ - M.expect Z) * (Y σ - M.expect Y))| ≤
      D * Real.sqrt V_Z * Real.sqrt V_Y := by
  rw [cov_eq_centered] at hY hZ
  exact abs_mean_triple_le Finset.univ M.prob _ _ _ D V_Z V_Y (fun σ _ => prob_nonneg' M σ) hD
    (fun σ _ => abs_sub_mean_le _ _ f D (fun σ' _ => prob_nonneg' M σ') (prob_sum_one M) hf σ)
    hZ hY

/-! ### Clause 3: interpolation -/

/-- Mean value theorem on `[0, 1]`. -/
private lemma abs_sub_le_of_deriv_le (g g' : ℝ → ℝ) (C : ℝ)
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g' t| ≤ C) :
    |g 1 - g 0| ≤ C := by
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hg t).hasDerivWithinAt) hbound (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  simpa using hmvt

/-- The interior-field tilt observable is `h` times the raw spin sum on `LB`. -/
private lemma interior_tilt_eq {V : Type*} [Fintype V] [DecidableEq V] (LB : Finset V) (h : ℝ)
    (σ : SpinConfig V) :
    (∑ i : V, (if i ∈ LB then h else 0) * spinVal (σ i)) = h * ∑ i ∈ LB, spinVal (σ i) := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

/-- Pinned variance of the unpinned tilt observable, from that of the raw spin sum on `LB`. -/
private lemma pinned_variance_scale {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B LB : Finset V) (τ : SpinConfig B) (h C : ℝ)
    (hC : M.condExpect B τ (fun σ =>
        ((∑ i ∈ LB, spinVal (σ i)) - M.condExpect B τ (fun σ' => ∑ i ∈ LB, spinVal (σ' i))) *
          ((∑ i ∈ LB, spinVal (σ i)) -
            M.condExpect B τ (fun σ' => ∑ i ∈ LB, spinVal (σ' i)))) ≤ C) :
    M.condExpect B τ (fun σ =>
        ((∑ i ∈ Finset.univ \ B, (if i ∈ LB then h else 0) * spinVal (σ i)) -
            M.condExpect B τ
              (fun σ' => ∑ i ∈ Finset.univ \ B, (if i ∈ LB then h else 0) * spinVal (σ' i))) *
          ((∑ i ∈ Finset.univ \ B, (if i ∈ LB then h else 0) * spinVal (σ i)) -
            M.condExpect B τ
              (fun σ' => ∑ i ∈ Finset.univ \ B, (if i ∈ LB then h else 0) * spinVal (σ' i)))) ≤
      h ^ 2 * C := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hC (sq_nonneg h))
  have hcent := centered_affine (pinConfigs B τ) _
    (fun σ => ∑ i ∈ Finset.univ \ B, (if i ∈ LB then h else 0) * spinVal (σ i))
    (fun σ => ∑ i ∈ LB, spinVal (σ i)) h
    (-∑ i : B, (if i.1 ∈ LB then h else 0) * spinVal (τ i)) (pin_mean_one M B τ)
    (fun σ hσ => by
      have hsplit := pinned_split (fun i => if i ∈ LB then h else 0) B τ σ hσ
      rw [interior_tilt_eq] at hsplit
      linarith)
  simp only [condExpect_eq_mean]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [hcent σ hσ]
  ring

/-- Variance of the interior-field tilt observable, from that of the raw spin sum on `LB`. -/
private lemma variance_scale {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (LB : Finset V) (h C : ℝ)
    (hC : M.cov (fun σ => ∑ i ∈ LB, spinVal (σ i)) (fun σ => ∑ i ∈ LB, spinVal (σ i)) ≤ C) :
    M.cov (fun σ => ∑ i : V, (if i ∈ LB then h else 0) * spinVal (σ i))
        (fun σ => ∑ i : V, (if i ∈ LB then h else 0) * spinVal (σ i)) ≤ h ^ 2 * C := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hC (sq_nonneg h))
  have hcent := centered_affine Finset.univ M.prob
    (fun σ => ∑ i : V, (if i ∈ LB then h else 0) * spinVal (σ i))
    (fun σ => ∑ i ∈ LB, spinVal (σ i)) h 0 (prob_sum_one M)
    (fun σ _ => by rw [interior_tilt_eq, add_zero])
  rw [cov_eq_centered, cov_eq_centered]
  unfold FiniteIsingModel.expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  beta_reduce
  rw [hcent σ hσ]
  ring

private lemma sqrt_scale (h C s : ℝ) (hs : 0 ≤ s) :
    Real.sqrt (h ^ 2 * (C * s ^ 2)) = |h| * Real.sqrt C * s := by
  have hrw : h ^ 2 * (C * s ^ 2) = (|h| * s) ^ 2 * C := by
    rw [mul_pow, sq_abs]
    ring
  rw [hrw, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (abs_nonneg h) hs)]
  ring

/-- **Section 3.1, `P418–430`: restoring the interior field in the local test `(3.2)`.**
`M_t = tiltedFiniteIsing M₀ c t` adds `t * c i` to the field at each site, and `condCov M B τ f g`
is the covariance of `f` and `g` under `M` with the spins on `B` pinned to `τ`.
1. Exact derivatives in `t` of means, of pinned means, and of covariances.
2. Bounds on the last two derivatives for `f` of range at most `D_LB`, from variance bounds.
3. If `(3.2)` holds for `M₀` with `η / 2` and `K`, and the variances of the raw spin sum on `LB`
 (pinned and unpinned) and of `Z_B` are bounded along the interpolation, and
 `(2 + K √C_Z) √C_Y |h_int| s_La ≤ η / 2`, then `(3.2)` holds with
 `η` and the same `K` once the field `h_int` is added on `LB`. When `M₀` has no field on `LB`,
 the final model has field `h_int` on `LB` and the field of `M₀` elsewhere.

In the paper `B ⊆ LB` and `f = E[F | σ_LB]` depends only on the spins in `LB`; neither fact is
needed here, so neither is assumed. -/
theorem sec3_local_test_interior_field_interpolation_proof
    {V : Type*} [Fintype V] [DecidableEq V] :
    let condCov : FiniteIsingModel V → (B : Finset V) → SpinConfig B →
        (SpinConfig V → ℝ) → (SpinConfig V → ℝ) → ℝ :=
      fun M B τ f g =>
        M.condExpect B τ (fun σ => (f σ - M.condExpect B τ f) * (g σ - M.condExpect B τ g))
    -- Clause 1: exact derivatives under the field interpolation
    (∀ (M₀ : FiniteIsingModel V) (c : V → ℝ) (f Z : SpinConfig V → ℝ),
       let M : ℝ → FiniteIsingModel V := fun t => tiltedFiniteIsing M₀ c t
       let Y : SpinConfig V → ℝ := fun σ => ∑ i : V, c i * spinVal (σ i)
       (∀ t : ℝ, HasDerivAt (fun s : ℝ => (M s).expect f) ((M t).cov f Y) t) ∧
       (∀ (B : Finset V) (τ : SpinConfig B),
          let Y_rest : SpinConfig V → ℝ :=
            fun σ => ∑ i ∈ Finset.univ \ B, c i * spinVal (σ i)
          ∀ t : ℝ, HasDerivAt (fun s : ℝ => (M s).condExpect B τ f)
            (condCov (M t) B τ f Y_rest) t) ∧
       (∀ t : ℝ, HasDerivAt (fun s : ℝ => (M s).cov f Z)
          ((M t).expect (fun σ =>
            (f σ - (M t).expect f) * (Z σ - (M t).expect Z) * (Y σ - (M t).expect Y))) t)) ∧
    -- Clause 2: Cauchy–Schwarz bounds on the derivatives
    (∀ (M₀ : FiniteIsingModel V) (c : V → ℝ) (f Z : SpinConfig V → ℝ) (D_LB : ℝ), 0 ≤ D_LB →
       (∀ σ₁ σ₂ : SpinConfig V, |f σ₁ - f σ₂| ≤ D_LB) →
       let M : ℝ → FiniteIsingModel V := fun t => tiltedFiniteIsing M₀ c t
       let Y : SpinConfig V → ℝ := fun σ => ∑ i : V, c i * spinVal (σ i)
       ∀ t ∈ Set.Icc (0 : ℝ) 1,
         (∀ (B : Finset V) (τ : SpinConfig B) (V_Y : ℝ), 0 ≤ V_Y →
            let Y_rest : SpinConfig V → ℝ :=
              fun σ => ∑ i ∈ Finset.univ \ B, c i * spinVal (σ i)
            condCov (M t) B τ Y_rest Y_rest ≤ V_Y →
            |condCov (M t) B τ f Y_rest| ≤ D_LB * Real.sqrt V_Y) ∧
         (∀ V_Y V_Z : ℝ, 0 ≤ V_Y → 0 ≤ V_Z →
            (M t).cov Y Y ≤ V_Y → (M t).cov Z Z ≤ V_Z →
            |(M t).expect (fun σ =>
              (f σ - (M t).expect f) * (Z σ - (M t).expect Z) * (Y σ - (M t).expect Y))| ≤
              D_LB * Real.sqrt V_Z * Real.sqrt V_Y)) ∧
    -- Clause 3: transfer of the local test `(3.2)` to the restored interior field, same `K`
    (∀ (M₀ : FiniteIsingModel V) (B LB : Finset V) (f Z_B : SpinConfig V → ℝ)
       (h_int D_LB η K C_Y C_Z s_La : ℝ),
       0 ≤ K → 0 ≤ C_Y → 0 ≤ C_Z → 0 ≤ s_La →
       (∀ σ₁ σ₂ : SpinConfig V, |f σ₁ - f σ₂| ≤ D_LB) →
       let M : ℝ → FiniteIsingModel V :=
         fun t => tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) t
       let Y_raw : SpinConfig V → ℝ := fun σ => ∑ i ∈ LB, spinVal (σ i)
       M₀.pinOsc f B ≤ (η / 2) * D_LB + K * M₀.cov f Z_B →
       (∀ t ∈ Set.Icc (0 : ℝ) 1,
         (∀ e : Bool, condCov (M t) B (fun _ => e) Y_raw Y_raw ≤ C_Y * s_La ^ 2) ∧
         (M t).cov Y_raw Y_raw ≤ C_Y * s_La ^ 2 ∧
         (M t).cov Z_B Z_B ≤ C_Z) →
       (2 + K * Real.sqrt C_Z) * Real.sqrt C_Y * |h_int| * s_La ≤ η / 2 →
       ((∀ i ∈ LB, M₀.h i = 0) →
          ∀ i : V, (M 1).h i = if i ∈ LB then h_int else M₀.h i) ∧
       (M 1).pinOsc f B ≤ η * D_LB + K * (M 1).cov f Z_B) := by
  intro condCov
  refine ⟨?_, ?_, ?_⟩
  · intro M₀ c f Z M Y
    exact ⟨fun t => hasDerivAt_expect M₀ c f t,
      fun B τ => fun t => hasDerivAt_condExpect M₀ c f B τ t,
      fun t => hasDerivAt_cov M₀ c f Z t⟩
  · intro M₀ c f Z D_LB hD hf M Y t _
    exact ⟨fun B τ V_Y _ => fun hY => abs_condCov_le (M t) f _ D_LB V_Y hD hf B τ hY,
      fun V_Y V_Z _ _ hY hZ => abs_centered_three_le (M t) f Z Y D_LB V_Y V_Z hD hf hY hZ⟩
  · intro M₀ B LB f Z_B h_int D_LB η K C_Y C_Z s_La hK _ _ hs hf M Y_raw h0 hvar hsmall
    have hD : 0 ≤ D_LB := (abs_nonneg _).trans (hf (fun _ => false) (fun _ => false))
    have hM0 : tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) 0 = M₀ :=
      tilted_zero M₀ _
    have hpin : ∀ e : Bool,
        |(M 1).condExpect B (fun _ => e) f - M₀.condExpect B (fun _ => e) f| ≤
          D_LB * (|h_int| * Real.sqrt C_Y * s_La) := by
      intro e
      have hmove := abs_sub_le_of_deriv_le (fun s : ℝ => (M s).condExpect B (fun _ => e) f) _
        (D_LB * (|h_int| * Real.sqrt C_Y * s_La))
        (fun t => hasDerivAt_condExpect M₀ (fun i => if i ∈ LB then h_int else 0) f B
          (fun _ => e) t)
        (fun t ht => by
          rw [← sqrt_scale h_int C_Y s_La hs]
          exact abs_condCov_le (M t) f _ D_LB _ hD hf B (fun _ => e)
            (pinned_variance_scale (M t) B LB (fun _ => e) h_int _ ((hvar t ht).1 e)))
      simpa only [M, hM0] using hmove
    have hcov : |(M 1).cov f Z_B - M₀.cov f Z_B| ≤
        D_LB * Real.sqrt C_Z * (|h_int| * Real.sqrt C_Y * s_La) := by
      have hmove := abs_sub_le_of_deriv_le (fun s : ℝ => (M s).cov f Z_B) _
        (D_LB * Real.sqrt C_Z * (|h_int| * Real.sqrt C_Y * s_La))
        (fun t => hasDerivAt_cov M₀ (fun i => if i ∈ LB then h_int else 0) f Z_B t)
        (fun t ht => by
          rw [← sqrt_scale h_int C_Y s_La hs]
          exact abs_centered_three_le (M t) f Z_B _ D_LB _ C_Z hD hf
            (variance_scale (M t) LB h_int _ (hvar t ht).2.1) (hvar t ht).2.2)
      simpa only [M, hM0] using hmove
    refine ⟨fun hzero i => ?_, ?_⟩
    · change M₀.h i + 1 * (if i ∈ LB then h_int else 0) = if i ∈ LB then h_int else M₀.h i
      by_cases hi : i ∈ LB
      · simp [hi, hzero i hi]
      · simp [hi]
    · have hplus := (abs_le.mp (hpin true)).2
      have hminus := (abs_le.mp (hpin false)).1
      have hKcov := mul_le_mul_of_nonneg_left (abs_le.mp hcov).1 hK
      have hcost := mul_le_mul_of_nonneg_left hsmall hD
      unfold FiniteIsingModel.pinOsc at h0 ⊢
      linarith

end IsingStableParticles.Proofs
