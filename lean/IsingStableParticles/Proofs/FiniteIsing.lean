-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Proofs.BulkExteriorCore

import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Finite ferromagnetic Ising supermodularity, FKG, Holley, and `OddsMonotone` -/

private lemma spinVal_supermod (a b c d : Bool) :
    spinVal a * spinVal c + spinVal b * spinVal d ≤
      spinVal (a && b) * spinVal (c && d) + spinVal (a || b) * spinVal (c || d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [spinVal]

private lemma spinVal_modular (a b : Bool) :
    spinVal a + spinVal b = spinVal (a && b) + spinVal (a || b) := by
  cases a <;> cases b <;> norm_num [spinVal]

lemma finiteIsing_weight_pos {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ : SpinConfig V) : 0 < M.weight σ :=
  Real.exp_pos _

lemma finiteIsing_partFn_pos {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) : 0 < M.partFn := by
  unfold FiniteIsingModel.partFn
  exact Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) ⟨fun _ => false, Finset.mem_univ _⟩

lemma finiteIsing_prob_pos {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ : SpinConfig V) : 0 < M.prob σ :=
  div_pos (finiteIsing_weight_pos M σ) (finiteIsing_partFn_pos M)

lemma finiteIsing_sum_prob {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) : (∑ σ : SpinConfig V, M.prob σ) = 1 := by
  unfold FiniteIsingModel.prob
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (finiteIsing_partFn_pos M))

lemma finiteIsing_hamiltonian_supermod {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ τ : SpinConfig V) :
    M.hamiltonian σ + M.hamiltonian τ ≤ M.hamiltonian (σ ⊓ τ) + M.hamiltonian (σ ⊔ τ) := by
  unfold FiniteIsingModel.hamiltonian
  have hbond :
      (∑ i : V, ∑ j : V, M.J i j * spinVal (σ i) * spinVal (σ j)) +
      (∑ i : V, ∑ j : V, M.J i j * spinVal (τ i) * spinVal (τ j)) ≤
      (∑ i : V, ∑ j : V, M.J i j * spinVal ((σ ⊓ τ) i) * spinVal ((σ ⊓ τ) j)) +
      (∑ i : V, ∑ j : V, M.J i j * spinVal ((σ ⊔ τ) i) * spinVal ((σ ⊔ τ) j)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsup := spinVal_supermod (σ i) (τ i) (σ j) (τ j)
    have hJ := M.J_nonneg i j
    have hinf_i : (σ ⊓ τ) i = (σ i && τ i) := rfl
    have hinf_j : (σ ⊓ τ) j = (σ j && τ j) := rfl
    have hsup_i : (σ ⊔ τ) i = (σ i || τ i) := rfl
    have hsup_j : (σ ⊔ τ) j = (σ j || τ j) := rfl
    rw [hinf_i, hinf_j, hsup_i, hsup_j]
    nlinarith
  have hfield :
      (∑ i : V, M.h i * spinVal (σ i)) + (∑ i : V, M.h i * spinVal (τ i)) =
      (∑ i : V, M.h i * spinVal ((σ ⊓ τ) i)) + (∑ i : V, M.h i * spinVal ((σ ⊔ τ) i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmod := spinVal_modular (σ i) (τ i)
    have hinf_i : (σ ⊓ τ) i = (σ i && τ i) := rfl
    have hsup_i : (σ ⊔ τ) i = (σ i || τ i) := rfl
    rw [hinf_i, hsup_i]
    linarith [congrArg (fun x => M.h i * x) hmod]
  linarith

lemma finiteIsing_weight_supermod {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ τ : SpinConfig V) :
    M.weight σ * M.weight τ ≤ M.weight (σ ⊓ τ) * M.weight (σ ⊔ τ) := by
  unfold FiniteIsingModel.weight
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (finiteIsing_hamiltonian_supermod M σ τ)

lemma finiteIsing_prob_supermod {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ τ : SpinConfig V) :
    M.prob σ * M.prob τ ≤ M.prob (σ ⊓ τ) * M.prob (σ ⊔ τ) := by
  unfold FiniteIsingModel.prob
  have hZ : 0 < M.partFn ^ 2 := sq_pos_of_pos (finiteIsing_partFn_pos M)
  rw [div_mul_div_comm, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (finiteIsing_weight_supermod M σ τ) hZ.le

private lemma finiteIsing_cov_sub_const {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f g : SpinConfig V → ℝ) (cf cg : ℝ) :
    M.cov (fun σ => f σ - cf) (fun σ => g σ - cg) = M.cov f g := by
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  have h1 : (∑ σ : SpinConfig V, M.prob σ * (f σ - cf)) =
      (∑ σ : SpinConfig V, M.prob σ * f σ) - cf := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, finiteIsing_sum_prob, one_mul]
  have h2 : (∑ σ : SpinConfig V, M.prob σ * (g σ - cg)) =
      (∑ σ : SpinConfig V, M.prob σ * g σ) - cg := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, finiteIsing_sum_prob, one_mul]
  have h3 : (∑ σ : SpinConfig V, M.prob σ * ((f σ - cf) * (g σ - cg))) =
      (∑ σ : SpinConfig V, M.prob σ * (f σ * g σ)) -
      cg * (∑ σ : SpinConfig V, M.prob σ * f σ) -
      cf * (∑ σ : SpinConfig V, M.prob σ * g σ) + cf * cg := by
    have hpt : ∀ σ : SpinConfig V,
        M.prob σ * ((f σ - cf) * (g σ - cg)) =
        M.prob σ * (f σ * g σ) - cg * (M.prob σ * f σ) -
        cf * (M.prob σ * g σ) + M.prob σ * (cf * cg) := fun σ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, finiteIsing_sum_prob, one_mul]
  rw [h1, h2, h3]
  ring

private lemma finiteIsing_fkg {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f g : SpinConfig V → ℝ) (hf : Monotone f) (hg : Monotone g) :
    0 ≤ M.cov f g := by
  let cf := f (fun _ => false)
  let cg := g (fun _ => false)
  let f' : SpinConfig V → ℝ := fun σ => f σ - cf
  let g' : SpinConfig V → ℝ := fun σ => g σ - cg
  have hf'_nn : 0 ≤ f' := fun σ => sub_nonneg.mpr (hf (fun v => Bool.false_le (σ v)))
  have hg'_nn : 0 ≤ g' := fun σ => sub_nonneg.mpr (hg (fun v => Bool.false_le (σ v)))
  have hf'_mono : Monotone f' := fun σ τ h => sub_le_sub_right (hf h) cf
  have hg'_mono : Monotone g' := fun σ τ h => sub_le_sub_right (hg h) cg
  have hμ_nn : 0 ≤ M.prob := fun σ => (finiteIsing_prob_pos M σ).le
  have hfkg := fkg (μ := M.prob) (f := f') (g := g') hμ_nn hf'_nn hg'_nn hf'_mono hg'_mono
    (finiteIsing_prob_supermod M)
  rw [finiteIsing_sum_prob, one_mul] at hfkg
  rw [← finiteIsing_cov_sub_const M f g cf cg]
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  linarith

private lemma finiteIsing_jointMarginalProb_pos {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B U : Finset V) (hBU : Disjoint B U)
    (i : SpinConfig B) (j : SpinConfig U) :
    0 < M.jointMarginalProb B U i j := by
  unfold FiniteIsingModel.jointMarginalProb
  let σ0 : SpinConfig V := fun v =>
    if hv : v ∈ B then i ⟨v, hv⟩ else if hu : v ∈ U then j ⟨v, hu⟩ else false
  have hmem : σ0 ∈ Finset.univ.filter (fun σ => (∀ v : B, σ v.1 = i v) ∧ (∀ v : U, σ v.1 = j v)) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun v => ?_, fun v => ?_⟩
    · simp [σ0, v.2]
    · have hnotB : v.1 ∉ B := Finset.disjoint_right.mp hBU v.2
      simp [σ0, hnotB, v.2]
  exact Finset.sum_pos (fun σ _ => finiteIsing_prob_pos M σ) ⟨σ0, hmem⟩

private lemma finiteIsing_odds_monotone {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B U : Finset V)
    (i0 i1 : SpinConfig B) (hi : i0 ≤ i1) (j0 j1 : SpinConfig U) (hj : j0 ≤ j1) :
    M.jointMarginalProb B U i1 j0 * M.jointMarginalProb B U i0 j1 ≤
      M.jointMarginalProb B U i1 j1 * M.jointMarginalProb B U i0 j0 := by
  let f1 : SpinConfig V → ℝ := fun σ =>
    if (∀ v : B, σ v.1 = i1 v) ∧ (∀ v : U, σ v.1 = j0 v) then M.prob σ else 0
  let f2 : SpinConfig V → ℝ := fun σ =>
    if (∀ v : B, σ v.1 = i0 v) ∧ (∀ v : U, σ v.1 = j1 v) then M.prob σ else 0
  let f3 : SpinConfig V → ℝ := fun σ =>
    if (∀ v : B, σ v.1 = i0 v) ∧ (∀ v : U, σ v.1 = j0 v) then M.prob σ else 0
  let f4 : SpinConfig V → ℝ := fun σ =>
    if (∀ v : B, σ v.1 = i1 v) ∧ (∀ v : U, σ v.1 = j1 v) then M.prob σ else 0
  have hf_nn : ∀ (P : SpinConfig V → Prop) [DecidablePred P],
      0 ≤ (fun σ => if P σ then M.prob σ else 0) := fun P _ σ => by
    change 0 ≤ if P σ then M.prob σ else 0
    split_ifs
    · exact (finiteIsing_prob_pos M σ).le
    · exact le_rfl
  have h4 := four_functions_theorem_univ (f₁ := f1) (f₂ := f2) (f₃ := f3) (f₄ := f4)
    (hf_nn _) (hf_nn _) (hf_nn _) (hf_nn _) (fun σ τ => ?_)
  · have hsum : ∀ (i : SpinConfig B) (j : SpinConfig U),
        (∑ σ : SpinConfig V,
          if (∀ v : B, σ v.1 = i v) ∧ (∀ v : U, σ v.1 = j v) then M.prob σ else 0) =
        M.jointMarginalProb B U i j := fun i j => by
      unfold FiniteIsingModel.jointMarginalProb
      rw [← Finset.sum_filter]
    have h4' : M.jointMarginalProb B U i1 j0 * M.jointMarginalProb B U i0 j1 ≤
        M.jointMarginalProb B U i0 j0 * M.jointMarginalProb B U i1 j1 := by
      dsimp [f1, f2, f3, f4] at h4
      rw [hsum i1 j0, hsum i0 j1, hsum i0 j0, hsum i1 j1] at h4
      exact h4
    linarith
  · by_cases h1 : (∀ v : B, σ v.1 = i1 v) ∧ (∀ v : U, σ v.1 = j0 v)
    · by_cases h2 : (∀ v : B, τ v.1 = i0 v) ∧ (∀ v : U, τ v.1 = j1 v)
      · have h3 : (∀ v : B, (σ ⊓ τ) v.1 = i0 v) ∧ (∀ v : U, (σ ⊓ τ) v.1 = j0 v) := by
          refine ⟨fun v => ?_, fun v => ?_⟩
          · change (σ v.1 ⊓ τ v.1) = i0 v
            rw [h1.1 v, h2.1 v, inf_eq_right.mpr (hi v)]
          · change (σ v.1 ⊓ τ v.1) = j0 v
            rw [h1.2 v, h2.2 v, inf_eq_left.mpr (hj v)]
        have h4c : (∀ v : B, (σ ⊔ τ) v.1 = i1 v) ∧ (∀ v : U, (σ ⊔ τ) v.1 = j1 v) := by
          refine ⟨fun v => ?_, fun v => ?_⟩
          · change (σ v.1 ⊔ τ v.1) = i1 v
            rw [h1.1 v, h2.1 v, sup_eq_left.mpr (hi v)]
          · change (σ v.1 ⊔ τ v.1) = j1 v
            rw [h1.2 v, h2.2 v, sup_eq_right.mpr (hj v)]
        have e1 : f1 σ = M.prob σ := ite_eq_left_iff.mpr (fun h => absurd h1 h)
        have e2 : f2 τ = M.prob τ := ite_eq_left_iff.mpr (fun h => absurd h2 h)
        have e3 : f3 (σ ⊓ τ) = M.prob (σ ⊓ τ) := ite_eq_left_iff.mpr (fun h => absurd h3 h)
        have e4 : f4 (σ ⊔ τ) = M.prob (σ ⊔ τ) := ite_eq_left_iff.mpr (fun h => absurd h4c h)
        rw [e1, e2, e3, e4]
        exact finiteIsing_prob_supermod M σ τ
      · have e2 : f2 τ = 0 := ite_eq_right_iff.mpr (fun h => absurd h h2)
        rw [e2, mul_zero]
        exact mul_nonneg (by dsimp [f3]; split_ifs; exact (finiteIsing_prob_pos M _).le; exact le_rfl)
          (by dsimp [f4]; split_ifs; exact (finiteIsing_prob_pos M _).le; exact le_rfl)
    · have e1 : f1 σ = 0 := ite_eq_right_iff.mpr (fun h => absurd h h1)
      rw [e1, zero_mul]
      exact mul_nonneg (by dsimp [f3]; split_ifs; exact (finiteIsing_prob_pos M _).le; exact le_rfl)
        (by dsimp [f4]; split_ifs; exact (finiteIsing_prob_pos M _).le; exact le_rfl)

/-- Concrete finite ferromagnetic Ising FKG positive association and `OddsMonotone`. -/
theorem finite_ising_fkg_and_odds_monotone_proof {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) :
    (∀ f g : SpinConfig V → ℝ, Monotone f → Monotone g → 0 ≤ M.cov f g) ∧
    (∀ (B U : Finset V), Disjoint B U →
      (∀ i j, 0 < M.jointMarginalProb B U i j) ∧
      ∀ i0 i1 : SpinConfig B, i0 ≤ i1 → ∀ j0 j1 : SpinConfig U, j0 ≤ j1 →
        M.jointMarginalProb B U i1 j0 * M.jointMarginalProb B U i0 j1 ≤
        M.jointMarginalProb B U i1 j1 * M.jointMarginalProb B U i0 j0) :=
  ⟨fun f g hf hg => finiteIsing_fkg M f g hf hg,
   fun B U hBU => ⟨finiteIsing_jointMarginalProb_pos M B U hBU,
     finiteIsing_odds_monotone M B U⟩⟩

/-! ### Finite Ising pin inequality Eq. (3.1) -/

private lemma pinConfigs_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (τ : SpinConfig S) : (pinConfigs S τ).Nonempty := by
  let σ0 : SpinConfig V := fun v => if hv : v ∈ S then τ ⟨v, hv⟩ else false
  refine ⟨σ0, ?_⟩
  unfold pinConfigs
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, fun v => by simp [σ0, v.2]⟩

private lemma pinConfigs_weight_sum_pos {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) :
    0 < ∑ σ ∈ pinConfigs S τ, M.weight σ :=
  Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) (pinConfigs_nonempty S τ)

lemma condExpect_monotone_in_pin {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f : SpinConfig V → ℝ) (hf : Monotone f)
    (S : Finset V) (τ1 τ2 : SpinConfig S) (hτ : τ1 ≤ τ2) :
    M.condExpect S τ1 f ≤ M.condExpect S τ2 f := by
  let c := f (fun _ => false)
  let f' : SpinConfig V → ℝ := fun σ => f σ - c
  have hf'_nn : 0 ≤ f' := fun σ => sub_nonneg.mpr (hf (fun v => Bool.false_le (σ v)))
  have hf'_mono : Monotone f' := fun σ τ h => sub_le_sub_right (hf h) c
  let Z1 := ∑ σ ∈ pinConfigs S τ1, M.weight σ
  let Z2 := ∑ σ ∈ pinConfigs S τ2, M.weight σ
  have hZ1 : 0 < Z1 := pinConfigs_weight_sum_pos M S τ1
  have hZ2 : 0 < Z2 := pinConfigs_weight_sum_pos M S τ2
  let p1 : SpinConfig V → ℝ := fun σ => if σ ∈ pinConfigs S τ1 then M.weight σ / Z1 else 0
  let p2 : SpinConfig V → ℝ := fun σ => if σ ∈ pinConfigs S τ2 then M.weight σ / Z2 else 0
  have hp1_nn : 0 ≤ p1 := fun σ => by
    dsimp [p1]; split_ifs
    · exact div_nonneg (finiteIsing_weight_pos M σ).le hZ1.le
    · exact le_rfl
  have hp2_nn : 0 ≤ p2 := fun σ => by
    dsimp [p2]; split_ifs
    · exact div_nonneg (finiteIsing_weight_pos M σ).le hZ2.le
    · exact le_rfl
  have hsum1 : ∑ σ : SpinConfig V, p1 σ = 1 := by
    dsimp [p1]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun σ => σ ∈ pinConfigs S τ1) = pinConfigs S τ1 := by
      ext σ; simp
    rw [hfilt, ← Finset.sum_div]
    exact div_self hZ1.ne'
  have hsum2 : ∑ σ : SpinConfig V, p2 σ = 1 := by
    dsimp [p2]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun σ => σ ∈ pinConfigs S τ2) = pinConfigs S τ2 := by
      ext σ; simp
    rw [hfilt, ← Finset.sum_div]
    exact div_self hZ2.ne'
  have hholley : ∀ σ τ : SpinConfig V, p1 σ * p2 τ ≤ p1 (σ ⊓ τ) * p2 (σ ⊔ τ) := by
    intro σ τ
    dsimp [p1, p2]
    by_cases h1 : σ ∈ pinConfigs S τ1
    · by_cases h2 : τ ∈ pinConfigs S τ2
      · have h1' : ∀ v : S, σ v.1 = τ1 v := (Finset.mem_filter.mp h1).2
        have h2' : ∀ v : S, τ v.1 = τ2 v := (Finset.mem_filter.mp h2).2
        have hinf : σ ⊓ τ ∈ pinConfigs S τ1 := by
          rw [pinConfigs, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun v => ?_⟩
          change σ v.1 ⊓ τ v.1 = τ1 v
          rw [h1' v, h2' v, inf_eq_left.mpr (hτ v)]
        have hsup : σ ⊔ τ ∈ pinConfigs S τ2 := by
          rw [pinConfigs, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun v => ?_⟩
          change σ v.1 ⊔ τ v.1 = τ2 v
          rw [h1' v, h2' v, sup_eq_right.mpr (hτ v)]
        simp only [h1, h2, hinf, hsup, ite_true]
        rw [div_mul_div_comm, div_mul_div_comm]
        exact div_le_div_of_nonneg_right (finiteIsing_weight_supermod M σ τ) (mul_pos hZ1 hZ2).le
      · simp only [h2, ite_false, mul_zero]
        exact mul_nonneg (hp1_nn _) (hp2_nn _)
    · simp only [h1, ite_false, zero_mul]
      exact mul_nonneg (hp1_nn _) (hp2_nn _)
  have hle := holley (μ := f') (f := p1) (g := p2) hf'_nn hp1_nn hp2_nn hf'_mono
    (by rw [hsum1, hsum2]) hholley
  have hrewrite : ∀ (τ : SpinConfig S) (Z : ℝ) (hZ : Z = ∑ σ ∈ pinConfigs S τ, M.weight σ)
      (hZp : 0 < Z),
      (∑ σ : SpinConfig V, f' σ * (if σ ∈ pinConfigs S τ then M.weight σ / Z else 0)) =
      M.condExpect S τ f - c := by
    intro τ Z hZ hZp
    have hpt : ∀ σ : SpinConfig V,
        f' σ * (if σ ∈ pinConfigs S τ then M.weight σ / Z else 0) =
        if σ ∈ pinConfigs S τ then (M.weight σ * f σ - M.weight σ * c) / Z else 0 := by
      intro σ; dsimp [f']; split_ifs <;> ring
    simp_rw [hpt, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun σ => σ ∈ pinConfigs S τ) = pinConfigs S τ := by
      ext σ; simp
    rw [hfilt, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hZ,
      sub_div, mul_div_cancel_left₀ c hZp.ne']
    unfold FiniteIsingModel.condExpect
    rw [← hZ]
  rw [hrewrite τ1 Z1 rfl hZ1, hrewrite τ2 Z2 rfl hZ2] at hle
  linarith

/-- Section 3.1 Eq. (3.1): finite ferromagnetic Ising pin inequality `E[D(f, B | σ_S)] ≤ D(f, B)`. -/
theorem finite_ising_pin_inequality_proof {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f : SpinConfig V → ℝ) (hf : Monotone f)
    (B S : Finset V) (hBS : Disjoint B S) :
    (∑ τ : SpinConfig S, (∑ σ ∈ pinConfigs S τ, M.prob σ) * M.condPinOsc f B S τ) ≤
      M.pinOsc f B := by
  let extPin : Bool → SpinConfig S → SpinConfig ↥(B ∪ S) := fun e τ v =>
    if hv : v.1 ∈ S then τ ⟨v.1, hv⟩ else e
  let gPos : SpinConfig S → ℝ := fun τ => M.condExpect (B ∪ S) (extPin true τ) f
  let gNeg : SpinConfig S → ℝ := fun τ => M.condExpect (B ∪ S) (extPin false τ) f
  have hgPos_mono : Monotone gPos := by
    intro τ1 τ2 hτ
    refine condExpect_monotone_in_pin M f hf (B ∪ S) (extPin true τ1) (extPin true τ2) fun v => ?_
    dsimp [extPin]; split_ifs with hv
    · exact hτ ⟨v.1, hv⟩
    · exact le_rfl
  have hgNeg_mono : Monotone gNeg := by
    intro τ1 τ2 hτ
    refine condExpect_monotone_in_pin M f hf (B ∪ S) (extPin false τ1) (extPin false τ2) fun v => ?_
    dsimp [extPin]; split_ifs with hv
    · exact hτ ⟨v.1, hv⟩
    · exact le_rfl
  let pS : SpinConfig S → ℝ := fun τ => ∑ σ ∈ pinConfigs S τ, M.prob σ
  let Zpos := ∑ σ ∈ pinConfigs B (fun _ => true), M.weight σ
  let Zneg := ∑ σ ∈ pinConfigs B (fun _ => false), M.weight σ
  have hZpos : 0 < Zpos := pinConfigs_weight_sum_pos M B _
  have hZneg : 0 < Zneg := pinConfigs_weight_sum_pos M B _
  let pPos : SpinConfig S → ℝ := fun τ => (∑ σ ∈ pinConfigs (B ∪ S) (extPin true τ), M.weight σ) / Zpos
  let pNeg : SpinConfig S → ℝ := fun τ => (∑ σ ∈ pinConfigs (B ∪ S) (extPin false τ), M.weight σ) / Zneg
  have hpS_nn : 0 ≤ pS := fun τ => Finset.sum_nonneg fun σ _ => (finiteIsing_prob_pos M σ).le
  have hpPos_nn : 0 ≤ pPos := fun τ =>
    div_nonneg (Finset.sum_nonneg fun σ _ => (finiteIsing_weight_pos M σ).le) hZpos.le
  have hpNeg_nn : 0 ≤ pNeg := fun τ =>
    div_nonneg (Finset.sum_nonneg fun σ _ => (finiteIsing_weight_pos M σ).le) hZneg.le
  have hpart_pin : ∀ (e : Bool) (h : SpinConfig V → ℝ),
      (∑ τ : SpinConfig S, ∑ σ ∈ pinConfigs (B ∪ S) (extPin e τ), h σ) =
      ∑ σ ∈ pinConfigs B (fun _ => e), h σ := by
    intro e h
    have hfib : ∀ σ ∈ pinConfigs B (fun _ => e),
        ∃! τ : SpinConfig S, σ ∈ pinConfigs (B ∪ S) (extPin e τ) := by
      intro σ hσ
      have hB : ∀ v : B, σ v.1 = e := (Finset.mem_filter.mp hσ).2
      refine ⟨fun v => σ v.1, ?_, ?_⟩
      · dsimp only; unfold pinConfigs; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun v => ?_⟩
        dsimp [extPin]; split_ifs with hv
        · rfl
        · have hvB : v.1 ∈ B := (Finset.mem_union.mp v.2).resolve_right hv
          exact hB ⟨v.1, hvB⟩
      · intro τ hτ
        have hBS' := (Finset.mem_filter.mp hτ).2
        funext v
        have hvBS : v.1 ∈ B ∪ S := Finset.mem_union_right B v.2
        have hveq := hBS' ⟨v.1, hvBS⟩
        dsimp [extPin] at hveq
        simp only [v.2, ↓reduceIte] at hveq
        exact hveq.symm
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (SpinConfig S)) : Set (SpinConfig S))
        (fun τ => pinConfigs (B ∪ S) (extPin e τ)) := by
      intro τ1 _ τ2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      apply hne; funext v
      have hvBS : v.1 ∈ B ∪ S := Finset.mem_union_right B v.2
      have e1 := h1' ⟨v.1, hvBS⟩
      have e2 := h2' ⟨v.1, hvBS⟩
      dsimp [extPin] at e1 e2
      simp only [v.2, ↓reduceIte] at e1 e2
      exact e1.symm.trans e2
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨τ, hτ⟩
      have hτ' := (Finset.mem_filter.mp hτ).2
      unfold pinConfigs; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun v => ?_⟩
      have hvBS : v.1 ∈ B ∪ S := Finset.mem_union_left S v.2
      have hnotS : v.1 ∉ S := Finset.disjoint_left.mp hBS v.2
      have heq := hτ' ⟨v.1, hvBS⟩
      dsimp [extPin] at heq
      simp only [hnotS, ↓reduceDIte] at heq
      exact heq
    · intro hσ
      obtain ⟨τ, hτ, _⟩ := hfib σ hσ
      exact ⟨τ, hτ⟩
  have hsum_pS : ∑ τ : SpinConfig S, pS τ = 1 := by
    dsimp [pS]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (SpinConfig S)) : Set (SpinConfig S))
        (fun τ => pinConfigs S τ) := by
      intro τ1 _ τ2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      apply hne; funext v
      exact ((Finset.mem_filter.mp h1).2 v).symm.trans ((Finset.mem_filter.mp h2).2 v)
    rw [← Finset.sum_biUnion hdisj]
    have huniv : Finset.univ.biUnion (fun τ : SpinConfig S => pinConfigs S τ) = Finset.univ := by
      ext σ; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun v => σ v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
    rw [huniv, finiteIsing_sum_prob]
  have hsum_pPos : ∑ τ : SpinConfig S, pPos τ = 1 := by
    dsimp [pPos]
    rw [← Finset.sum_div, hpart_pin true M.weight]
    exact div_self hZpos.ne'
  have hsum_pNeg : ∑ τ : SpinConfig S, pNeg τ = 1 := by
    dsimp [pNeg]
    rw [← Finset.sum_div, hpart_pin false M.weight]
    exact div_self hZneg.ne'
  -- Holley domination `pS ≤ pPos`
  have hdom_pos : ∀ τ1 τ2 : SpinConfig S, pS τ1 * pPos τ2 ≤ pS (τ1 ⊓ τ2) * pPos (τ1 ⊔ τ2) := by
    intro τ1 τ2
    let f1 : SpinConfig V → ℝ := fun σ => if σ ∈ pinConfigs S τ1 then M.weight σ else 0
    let f2 : SpinConfig V → ℝ := fun σ => if σ ∈ pinConfigs (B ∪ S) (extPin true τ2) then M.weight σ else 0
    let f3 : SpinConfig V → ℝ := fun σ => if σ ∈ pinConfigs S (τ1 ⊓ τ2) then M.weight σ else 0
    let f4 : SpinConfig V → ℝ := fun σ => if σ ∈ pinConfigs (B ∪ S) (extPin true (τ1 ⊔ τ2)) then M.weight σ else 0
    have hnn : ∀ (P : SpinConfig V → Prop) [DecidablePred P] (σ : SpinConfig V),
        0 ≤ (if P σ then M.weight σ else 0) := fun P _ σ => by
      split_ifs; exact (finiteIsing_weight_pos M σ).le; exact le_rfl
    have h4 := four_functions_theorem_univ (f₁ := f1) (f₂ := f2) (f₃ := f3) (f₄ := f4)
      (fun σ => by change 0 ≤ f1 σ; exact hnn _ σ) (fun σ => by change 0 ≤ f2 σ; exact hnn _ σ)
      (fun σ => by change 0 ≤ f3 σ; exact hnn _ σ) (fun σ => by change 0 ≤ f4 σ; exact hnn _ σ) (fun σ σ' => ?_)
    · have hsum_f : ∀ (F : Finset (SpinConfig V)),
          (∑ σ : SpinConfig V, if σ ∈ F then M.weight σ else 0) = ∑ σ ∈ F, M.weight σ := fun F => by
        rw [← Finset.sum_filter]; congr 1; ext σ; simp
      dsimp [f1, f2, f3, f4] at h4
      rw [hsum_f, hsum_f, hsum_f, hsum_f] at h4
      dsimp [pS, pPos, FiniteIsingModel.prob]
      simp_rw [← Finset.sum_div, div_mul_div_comm]
      exact div_le_div_of_nonneg_right h4 (mul_pos (finiteIsing_partFn_pos M) hZpos).le
    · dsimp [f1, f2, f3, f4]
      by_cases h1 : σ ∈ pinConfigs S τ1
      · by_cases h2 : σ' ∈ pinConfigs (B ∪ S) (extPin true τ2)
        · have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          have h3 : σ ⊓ σ' ∈ pinConfigs S (τ1 ⊓ τ2) := by
            rw [pinConfigs, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun v => ?_⟩
            have hvBS : v.1 ∈ B ∪ S := Finset.mem_union_right B v.2
            have he2 := h2' ⟨v.1, hvBS⟩
            dsimp [extPin] at he2; simp only [v.2, ↓reduceIte] at he2
            change σ v.1 ⊓ σ' v.1 = τ1 v ⊓ τ2 v
            rw [h1' v, he2]
          have h4c : σ ⊔ σ' ∈ pinConfigs (B ∪ S) (extPin true (τ1 ⊔ τ2)) := by
            unfold pinConfigs; rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun v => ?_⟩
            have he2 := h2' v
            dsimp [extPin] at he2 ⊢
            by_cases hv : v.1 ∈ S
            · simp only [hv, ↓reduceDIte] at he2 ⊢
              change σ v.1 ⊔ σ' v.1 = τ1 ⟨v.1, hv⟩ ⊔ τ2 ⟨v.1, hv⟩
              rw [h1' ⟨v.1, hv⟩, he2]
            · simp only [hv, ↓reduceDIte] at he2 ⊢
              change (σ v.1 || σ' v.1) = true
              rw [he2]; exact Bool.or_true _
          simp only [h1, h2, h3, h4c, ite_true]
          exact finiteIsing_weight_supermod M σ σ'
        · simp only [h2, ite_false, mul_zero]; exact mul_nonneg (hnn _ _) (hnn _ _)
      · simp only [h1, ite_false, zero_mul]; exact mul_nonneg (hnn _ _) (hnn _ _)
  -- Holley domination `pNeg ≤ pS`
  have hdom_neg : ∀ τ1 τ2 : SpinConfig S, pNeg τ1 * pS τ2 ≤ pNeg (τ1 ⊓ τ2) * pS (τ1 ⊔ τ2) := by
    intro τ1 τ2
    let f1 : SpinConfig V → ℝ := fun σ => if σ ∈ pinConfigs (B ∪ S) (extPin false τ1) then M.weight σ else 0
    let f2 : SpinConfig V → ℝ := fun σ => if σ ∈ pinConfigs S τ2 then M.weight σ else 0
    let f3 : SpinConfig V → ℝ := fun σ => if σ ∈ pinConfigs (B ∪ S) (extPin false (τ1 ⊓ τ2)) then M.weight σ else 0
    let f4 : SpinConfig V → ℝ := fun σ => if σ ∈ pinConfigs S (τ1 ⊔ τ2) then M.weight σ else 0
    have hnn : ∀ (P : SpinConfig V → Prop) [DecidablePred P] (σ : SpinConfig V),
        0 ≤ (if P σ then M.weight σ else 0) := fun P _ σ => by
      split_ifs; exact (finiteIsing_weight_pos M σ).le; exact le_rfl
    have h4 := four_functions_theorem_univ (f₁ := f1) (f₂ := f2) (f₃ := f3) (f₄ := f4)
      (fun σ => by change 0 ≤ f1 σ; exact hnn _ σ) (fun σ => by change 0 ≤ f2 σ; exact hnn _ σ)
      (fun σ => by change 0 ≤ f3 σ; exact hnn _ σ) (fun σ => by change 0 ≤ f4 σ; exact hnn _ σ) (fun σ σ' => ?_)
    · have hsum_f : ∀ (F : Finset (SpinConfig V)),
          (∑ σ : SpinConfig V, if σ ∈ F then M.weight σ else 0) = ∑ σ ∈ F, M.weight σ := fun F => by
        rw [← Finset.sum_filter]; congr 1; ext σ; simp
      dsimp [f1, f2, f3, f4] at h4
      rw [hsum_f, hsum_f, hsum_f, hsum_f] at h4
      dsimp [pS, pNeg, FiniteIsingModel.prob]
      simp_rw [← Finset.sum_div, div_mul_div_comm]
      exact div_le_div_of_nonneg_right h4 (mul_pos hZneg (finiteIsing_partFn_pos M)).le
    · dsimp [f1, f2, f3, f4]
      by_cases h1 : σ ∈ pinConfigs (B ∪ S) (extPin false τ1)
      · by_cases h2 : σ' ∈ pinConfigs S τ2
        · have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          have h3 : σ ⊓ σ' ∈ pinConfigs (B ∪ S) (extPin false (τ1 ⊓ τ2)) := by
            unfold pinConfigs; rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun v => ?_⟩
            have he1 := h1' v
            dsimp [extPin] at he1 ⊢
            by_cases hv : v.1 ∈ S
            · simp only [hv, ↓reduceDIte] at he1 ⊢
              change σ v.1 ⊓ σ' v.1 = τ1 ⟨v.1, hv⟩ ⊓ τ2 ⟨v.1, hv⟩
              rw [he1, h2' ⟨v.1, hv⟩]
            · simp only [hv, ↓reduceDIte] at he1 ⊢
              change (σ v.1 && σ' v.1) = false
              rw [he1]; exact Bool.false_and _
          have h4c : σ ⊔ σ' ∈ pinConfigs S (τ1 ⊔ τ2) := by
            unfold pinConfigs; rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun v => ?_⟩
            have hvBS : v.1 ∈ B ∪ S := Finset.mem_union_right B v.2
            have he1 := h1' ⟨v.1, hvBS⟩
            dsimp [extPin] at he1; simp only [v.2, ↓reduceIte] at he1
            change σ v.1 ⊔ σ' v.1 = τ1 v ⊔ τ2 v
            rw [he1, h2' v]
          simp only [h1, h2, h3, h4c, ite_true]
          exact finiteIsing_weight_supermod M σ σ'
        · simp only [h2, ite_false, mul_zero]; exact mul_nonneg (hnn _ _) (hnn _ _)
      · simp only [h1, ite_false, zero_mul]; exact mul_nonneg (hnn _ _) (hnn _ _)
  -- Apply Holley to shifted `gPos` and `gNeg`
  have holley_shifted : ∀ (g : SpinConfig S → ℝ) (p1 p2 : SpinConfig S → ℝ),
      Monotone g → (∀ τ, 0 ≤ p1 τ) → (∀ τ, 0 ≤ p2 τ) →
      (∑ τ, p1 τ = 1) → (∑ τ, p2 τ = 1) →
      (∀ τ1 τ2, p1 τ1 * p2 τ2 ≤ p1 (τ1 ⊓ τ2) * p2 (τ1 ⊔ τ2)) →
      ∑ τ, p1 τ * g τ ≤ ∑ τ, p2 τ * g τ := by
    intro g p1 p2 hg hp1 hp2 hs1 hs2 hdom
    let c := g (fun _ => false)
    let g' : SpinConfig S → ℝ := fun τ => g τ - c
    have hg'_nn : 0 ≤ g' := fun τ => sub_nonneg.mpr (hg (fun v => Bool.false_le (τ v)))
    have hg'_mono : Monotone g' := fun _ _ h => sub_le_sub_right (hg h) c
    have hle := holley (μ := g') (f := p1) (g := p2) hg'_nn hp1 hp2 hg'_mono
      (by rw [hs1, hs2]) hdom
    have hL : (∑ τ : SpinConfig S, g' τ * p1 τ) = (∑ τ, p1 τ * g τ) - c := by
      have h1 : (∑ τ : SpinConfig S, g' τ * p1 τ) = ∑ τ, (p1 τ * g τ - c * p1 τ) :=
        Finset.sum_congr rfl fun τ _ => by dsimp [g']; ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, mul_one]
    have hR : (∑ τ : SpinConfig S, g' τ * p2 τ) = (∑ τ, p2 τ * g τ) - c := by
      have h1 : (∑ τ : SpinConfig S, g' τ * p2 τ) = ∑ τ, (p2 τ * g τ - c * p2 τ) :=
        Finset.sum_congr rfl fun τ _ => by dsimp [g']; ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hs2, mul_one]
    linarith
  have hpos_avg : ∑ τ : SpinConfig S, pS τ * gPos τ ≤ M.condExpect B (fun _ => true) f := by
    have hle := holley_shifted gPos pS pPos hgPos_mono hpS_nn hpPos_nn hsum_pS hsum_pPos hdom_pos
    have hR : (∑ τ : SpinConfig S, pPos τ * gPos τ) = M.condExpect B (fun _ => true) f := by
      have hterm : ∀ τ : SpinConfig S,
          pPos τ * gPos τ = (∑ σ ∈ pinConfigs (B ∪ S) (extPin true τ), M.weight σ * f σ) / Zpos := by
        intro τ
        dsimp [gPos, pPos, FiniteIsingModel.condExpect]
        have hpos := pinConfigs_weight_sum_pos M (B ∪ S) (extPin true τ)
        field_simp [hpos.ne', hZpos.ne']
      rw [Finset.sum_congr rfl (fun τ _ => hterm τ), ← Finset.sum_div,
        hpart_pin true (fun σ => M.weight σ * f σ)]
      rfl
    linarith
  have hneg_avg : M.condExpect B (fun _ => false) f ≤ ∑ τ : SpinConfig S, pS τ * gNeg τ := by
    have hle := holley_shifted gNeg pNeg pS hgNeg_mono hpNeg_nn hpS_nn hsum_pNeg hsum_pS hdom_neg
    have hL : (∑ τ : SpinConfig S, pNeg τ * gNeg τ) = M.condExpect B (fun _ => false) f := by
      have hterm : ∀ τ : SpinConfig S,
          pNeg τ * gNeg τ = (∑ σ ∈ pinConfigs (B ∪ S) (extPin false τ), M.weight σ * f σ) / Zneg := by
        intro τ
        dsimp [gNeg, pNeg, FiniteIsingModel.condExpect]
        have hpos := pinConfigs_weight_sum_pos M (B ∪ S) (extPin false τ)
        field_simp [hpos.ne', hZneg.ne']
      rw [Finset.sum_congr rfl (fun τ _ => hterm τ), ← Finset.sum_div,
        hpart_pin false (fun σ => M.weight σ * f σ)]
      rfl
    linarith
  have hdiff :
      (∑ τ : SpinConfig S, pS τ * M.condPinOsc f B S τ) =
      (∑ τ : SpinConfig S, pS τ * gPos τ) - (∑ τ : SpinConfig S, pS τ * gNeg τ) := by
    unfold FiniteIsingModel.condPinOsc
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rfl
  unfold FiniteIsingModel.pinOsc
  linarith

/-! ### Section 2.3: Concrete Lipschitz cylinder covariance majorant on finite Ising -/

private lemma finiteIsing_cov_add_left {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f1 f2 g : SpinConfig V → ℝ) :
    M.cov (fun σ => f1 σ + f2 σ) g = M.cov f1 g + M.cov f2 g := by
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  have h1 : (∑ σ : SpinConfig V, M.prob σ * ((f1 σ + f2 σ) * g σ)) =
      (∑ σ, M.prob σ * (f1 σ * g σ)) + (∑ σ, M.prob σ * (f2 σ * g σ)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
  have h2 : (∑ σ : SpinConfig V, M.prob σ * (f1 σ + f2 σ)) =
      (∑ σ, M.prob σ * f1 σ) + (∑ σ, M.prob σ * f2 σ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
  rw [h1, h2]; ring

private lemma finiteIsing_cov_add_right {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f g1 g2 : SpinConfig V → ℝ) :
    M.cov f (fun σ => g1 σ + g2 σ) = M.cov f g1 + M.cov f g2 := by
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  have h1 : (∑ σ : SpinConfig V, M.prob σ * (f σ * (g1 σ + g2 σ))) =
      (∑ σ, M.prob σ * (f σ * g1 σ)) + (∑ σ, M.prob σ * (f σ * g2 σ)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
  have h2 : (∑ σ : SpinConfig V, M.prob σ * (g1 σ + g2 σ)) =
      (∑ σ, M.prob σ * g1 σ) + (∑ σ, M.prob σ * g2 σ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
  rw [h1, h2]; ring

private lemma finiteIsing_cov_sub_left {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f1 f2 g : SpinConfig V → ℝ) :
    M.cov (fun σ => f1 σ - f2 σ) g = M.cov f1 g - M.cov f2 g := by
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  have h1 : (∑ σ : SpinConfig V, M.prob σ * ((f1 σ - f2 σ) * g σ)) =
      (∑ σ, M.prob σ * (f1 σ * g σ)) - (∑ σ, M.prob σ * (f2 σ * g σ)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
  have h2 : (∑ σ : SpinConfig V, M.prob σ * (f1 σ - f2 σ)) =
      (∑ σ, M.prob σ * f1 σ) - (∑ σ, M.prob σ * f2 σ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
  rw [h1, h2]; ring

private lemma finiteIsing_cov_sub_right {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f g1 g2 : SpinConfig V → ℝ) :
    M.cov f (fun σ => g1 σ - g2 σ) = M.cov f g1 - M.cov f g2 := by
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  have h1 : (∑ σ : SpinConfig V, M.prob σ * (f σ * (g1 σ - g2 σ))) =
      (∑ σ, M.prob σ * (f σ * g1 σ)) - (∑ σ, M.prob σ * (f σ * g2 σ)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
  have h2 : (∑ σ : SpinConfig V, M.prob σ * (g1 σ - g2 σ)) =
      (∑ σ, M.prob σ * g1 σ) - (∑ σ, M.prob σ * g2 σ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun σ _ => by ring
  rw [h1, h2]; ring

private lemma finiteIsing_cov_linear_sum {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (a b : V → ℝ) :
    M.cov (fun σ => ∑ i : V, a i * spinVal (σ i)) (fun σ => ∑ j : V, b j * spinVal (σ j)) =
      ∑ i : V, ∑ j : V, a i * b j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) := by
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  have hE1 : (∑ σ : SpinConfig V, M.prob σ * ∑ i : V, a i * spinVal (σ i)) =
      ∑ i : V, a i * (∑ σ : SpinConfig V, M.prob σ * spinVal (σ i)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun σ _ => by ring
  have hE2 : (∑ σ : SpinConfig V, M.prob σ * ∑ j : V, b j * spinVal (σ j)) =
      ∑ j : V, b j * (∑ σ : SpinConfig V, M.prob σ * spinVal (σ j)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun σ _ => by ring
  have hE12 : (∑ σ : SpinConfig V, M.prob σ *
      ((∑ i : V, a i * spinVal (σ i)) * (∑ j : V, b j * spinVal (σ j)))) =
      ∑ i : V, ∑ j : V, a i * b j * (∑ σ : SpinConfig V, M.prob σ * (spinVal (σ i) * spinVal (σ j))) := by
    have hpt : ∀ σ : SpinConfig V,
        M.prob σ * ((∑ i : V, a i * spinVal (σ i)) * (∑ j : V, b j * spinVal (σ j))) =
        ∑ i : V, ∑ j : V, a i * b j * (M.prob σ * (spinVal (σ i) * spinVal (σ j))) := by
      intro σ
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  rw [hE1, hE2, hE12, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Section 2.3: concrete Lipschitz cylinder covariance majorant on finite ferromagnetic Ising. -/
theorem finite_ising_lipschitz_cov_bound_proof {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f g : SpinConfig V → ℝ) (a b : V → ℝ)
    (_ha : ∀ i, 0 ≤ a i) (_hb : ∀ i, 0 ≤ b i)
    (hf : ∀ σ τ : SpinConfig V, |f σ - f τ| ≤ ∑ i : V, a i * |spinVal (σ i) - spinVal (τ i)|)
    (hg : ∀ σ τ : SpinConfig V, |g σ - g τ| ≤ ∑ i : V, b i * |spinVal (σ i) - spinVal (τ i)|) :
    |M.cov f g| ≤
      ∑ i : V, ∑ j : V, a i * b j * M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) := by
  let Lf : SpinConfig V → ℝ := fun σ => ∑ i : V, a i * spinVal (σ i)
  let Lg : SpinConfig V → ℝ := fun σ => ∑ j : V, b j * spinVal (σ j)
  have hspin_mono : ∀ (x y : Bool), x ≤ y → |spinVal y - spinVal x| = spinVal y - spinVal x := by
    intro x y hxy
    cases x <;> cases y
    · norm_num [spinVal]
    · norm_num [spinVal]
    · exact absurd hxy (by decide)
    · norm_num [spinVal]
  have hLf_pm : Monotone (fun σ => Lf σ + f σ) ∧ Monotone (fun σ => Lf σ - f σ) := by
    have hdiff : ∀ σ τ : SpinConfig V, σ ≤ τ → |f τ - f σ| ≤ Lf τ - Lf σ := by
      intro σ τ hle
      have h1 := hf τ σ
      have h2 : (∑ i : V, a i * |spinVal (τ i) - spinVal (σ i)|) = Lf τ - Lf σ := by
        dsimp [Lf]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hspin_mono (σ i) (τ i) (hle i)]; ring
      linarith
    refine ⟨fun σ τ hle => ?_, fun σ τ hle => ?_⟩
    · have := (abs_le.mp (hdiff σ τ hle)).1; linarith
    · have := (abs_le.mp (hdiff σ τ hle)).2; linarith
  have hLg_pm : Monotone (fun σ => Lg σ + g σ) ∧ Monotone (fun σ => Lg σ - g σ) := by
    have hdiff : ∀ σ τ : SpinConfig V, σ ≤ τ → |g τ - g σ| ≤ Lg τ - Lg σ := by
      intro σ τ hle
      have h1 := hg τ σ
      have h2 : (∑ i : V, b i * |spinVal (τ i) - spinVal (σ i)|) = Lg τ - Lg σ := by
        dsimp [Lg]; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hspin_mono (σ i) (τ i) (hle i)]; ring
      linarith
    refine ⟨fun σ τ hle => ?_, fun σ τ hle => ?_⟩
    · have := (abs_le.mp (hdiff σ τ hle)).1; linarith
    · have := (abs_le.mp (hdiff σ τ hle)).2; linarith
  have hc1 : 0 ≤ M.cov Lf Lg + M.cov Lf g + M.cov f Lg + M.cov f g := by
    have h := finiteIsing_fkg M _ _ hLf_pm.1 hLg_pm.1
    rw [finiteIsing_cov_add_left, finiteIsing_cov_add_right, finiteIsing_cov_add_right] at h
    linarith
  have hc2 : 0 ≤ M.cov Lf Lg - M.cov Lf g - M.cov f Lg + M.cov f g := by
    have h := finiteIsing_fkg M _ _ hLf_pm.2 hLg_pm.2
    rw [finiteIsing_cov_sub_left, finiteIsing_cov_sub_right, finiteIsing_cov_sub_right] at h
    linarith
  have hc3 : 0 ≤ M.cov Lf Lg + M.cov Lf g - M.cov f Lg - M.cov f g := by
    have h := finiteIsing_fkg M _ _ hLf_pm.2 hLg_pm.1
    rw [finiteIsing_cov_sub_left, finiteIsing_cov_add_right, finiteIsing_cov_add_right] at h
    linarith
  have hc4 : 0 ≤ M.cov Lf Lg - M.cov Lf g + M.cov f Lg - M.cov f g := by
    have h := finiteIsing_fkg M _ _ hLf_pm.1 hLg_pm.2
    rw [finiteIsing_cov_add_left, finiteIsing_cov_sub_right, finiteIsing_cov_sub_right] at h
    linarith
  have hmaj := lipschitz_cov_majorant_bound (M.cov f g) (M.cov f Lg) (M.cov Lf g) (M.cov Lf Lg)
    hc1 hc2 hc3 hc4
  rwa [finiteIsing_cov_linear_sum M a b] at hmaj

/-! ### Section 3.2, 3.3, and 4.2 core bridges -/

/-- Section 3.2: for `K > 0`, `U, V ≥ 0` and `J(s) ≤ C_J e^{-ms}`, the coupled `U, V, J` recursion for
`s ≥ 1` implies that `P(s) = max(V(s), 4 K U(s))` satisfies `P(s) ≤ (1/2) P(s - q) + 4 K² C_J e^{-ms}`
for `s ≥ 1`. -/
theorem sec3_coupled_UV_to_P_proof (U V J : ℝ → ℝ) (m q K C_J : ℝ)
    (hK : 0 < K) (hU_nn : ∀ s, 0 ≤ U s) (_hV_nn : ∀ s, 0 ≤ V s)
    (hU_step : ∀ s, 1 ≤ s → U s ≤ (1 / 4) * U (s - q) + K * J s)
    (hV_step : ∀ s, 1 ≤ s → V s ≤ (1 / 4) * V (s - q) + K * U s)
    (hJ_tail : ∀ s, 1 ≤ s → J s ≤ C_J * Real.exp (-m * s)) :
    ∀ s : ℝ, 1 ≤ s →
      max (V s) (4 * K * U s) ≤
        (1 / 2) * max (V (s - q)) (4 * K * U (s - q)) +
          (4 * K ^ 2 * C_J) * Real.exp (-m * s) := by
  intro s hs
  have hU := hU_step s hs
  have hV := hV_step s hs
  have hJ := hJ_tail s hs
  have h4KU : 4 * K * U s ≤
      (1 / 4) * (4 * K * U (s - q)) + (4 * K ^ 2 * C_J) * Real.exp (-m * s) := by
    have h1 := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 4 * K)
    have h2 := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 4 * K ^ 2)
    linarith
  have h4KU_le : 4 * K * U s ≤
      (1 / 2) * max (V (s - q)) (4 * K * U (s - q)) + (4 * K ^ 2 * C_J) * Real.exp (-m * s) := by
    have hmax := le_max_right (V (s - q)) (4 * K * U (s - q))
    have hnn : 0 ≤ 4 * K * U (s - q) := mul_nonneg (by positivity) (hU_nn (s - q))
    linarith
  have hV_le : V s ≤
      (1 / 2) * max (V (s - q)) (4 * K * U (s - q)) + (4 * K ^ 2 * C_J) * Real.exp (-m * s) := by
    have hmax1 := le_max_left (V (s - q)) (4 * K * U (s - q))
    have hmax2 := le_max_right (V (s - q)) (4 * K * U (s - q))
    have h4KU_nn : 0 ≤ 4 * K * U s := mul_nonneg (by positivity) (hU_nn s)
    linarith [h4KU, hV, hmax1, hmax2, h4KU_nn]
  exact max_le hV_le h4KU_le

/-- Section 3.3 & 4.2: Bayes' formula from relative probability error to extremal log-odds bound. -/
theorem sec3_bayes_pin_to_log_odds_proof (p_plus p_minus r_plus r_minus δ : ℝ)
    (hp1 : 0 < p_plus) (hp2 : 0 < p_minus) (hr1 : 0 < r_plus) (hr2 : 0 < r_minus)
    (_hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (h1 : |r_plus / p_plus - 1| ≤ δ) (h2 : |r_minus / p_minus - 1| ≤ δ) :
    |Real.log (r_plus / r_minus) - Real.log (p_plus / p_minus)| ≤ 4 * δ := by
  have hlog_near_one : ∀ x : ℝ, 0 < x → |x - 1| ≤ δ → |Real.log x| ≤ 2 * δ := by
    intro x hx hxd
    have hxb := abs_le.mp hxd
    have hge_half : 1 / 2 ≤ x := by linarith
    rw [abs_le]
    constructor
    · have h1m : 1 - x⁻¹ ≤ Real.log x := Real.one_sub_inv_le_log_of_pos hx
      have hdiv : 1 - x ≤ 2 * δ * x := by nlinarith
      have hinv : (1 - x) / x ≤ 2 * δ := (div_le_iff₀ hx).mpr hdiv
      have heq : 1 - x⁻¹ = -((1 - x) / x) := by field_simp [hx.ne']; ring
      linarith
    · have hle : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
      linarith
  have hL1 := hlog_near_one (r_plus / p_plus) (div_pos hr1 hp1) h1
  have hL2 := hlog_near_one (r_minus / p_minus) (div_pos hr2 hp2) h2
  have heq : Real.log (r_plus / r_minus) - Real.log (p_plus / p_minus) =
      Real.log (r_plus / p_plus) - Real.log (r_minus / p_minus) := by
    rw [Real.log_div hr1.ne' hr2.ne', Real.log_div hp1.ne' hp2.ne',
      Real.log_div hr1.ne' hp1.ne', Real.log_div hr2.ne' hp2.ne']
    ring
  rw [heq]
  calc
    |Real.log (r_plus / p_plus) - Real.log (r_minus / p_minus)|
        ≤ |Real.log (r_plus / p_plus)| + |Real.log (r_minus / p_minus)| := abs_sub _ _
    _ ≤ 2 * δ + 2 * δ := add_le_add hL1 hL2
    _ = 4 * δ := by ring

/-- Section 4.2 Eq. (4.2): patch-separation log-ratio bound from prefix-conditional bounds and
`odds_mono_event_log_ratio`. -/
theorem sec4_patch_separation_4_2_proof {ι κ : Type*} [Fintype ι] [Fintype κ] [LE ι] [LE κ]
    (μ : FiniteJointDist ι κ) (botI : ι) (botK topK : κ)
    (hbotI : ∀ i : ι, botI ≤ i) (hbotK : ∀ j : κ, botK ≤ j) (htopK : ∀ j : κ, j ≤ topK)
    (hmono : μ.OddsMonotone) (p q : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hprefix : ∀ i : ι,
      |Real.log (μ.p i topK / μ.margA {i}) - Real.log (μ.margB {topK})| ≤ (p : ℝ) * (q : ℝ) * δ ∧
      |Real.log (μ.p i botK / μ.margA {i}) - Real.log (μ.margB {botK})| ≤ (p : ℝ) * (q : ℝ) * δ)
    (A : Finset ι) (D : Finset κ) (hA : A.Nonempty) (hD : D.Nonempty) :
    |Real.log (μ.jointProb A D / (μ.margA A * μ.margB D))| ≤ 8 * (p : ℝ) * (q : ℝ) * δ := by
  have hext : ∀ i : ι,
      |Real.log (μ.p i topK / μ.p i botK) - Real.log (μ.p botI topK / μ.p botI botK)| ≤
        4 * (p : ℝ) * (q : ℝ) * δ := by
    intro i
    have hmA : ∀ x : ι, 0 < μ.margA {x} := fun x => by
      unfold FiniteJointDist.margA FiniteJointDist.jointProb
      simp only [Finset.sum_singleton]
      exact Finset.sum_pos (fun j _ => μ.pos x j) ⟨botK, Finset.mem_univ _⟩
    have hmB : ∀ y : κ, 0 < μ.margB {y} := fun y => by
      unfold FiniteJointDist.margB FiniteJointDist.jointProb
      simp only [Finset.sum_singleton]
      exact Finset.sum_pos (fun x _ => μ.pos x y) ⟨botI, Finset.mem_univ _⟩
    have hlog_eq : ∀ x : ι,
        Real.log (μ.p x topK / μ.p x botK) =
        (Real.log (μ.p x topK / μ.margA {x}) - Real.log (μ.margB {topK})) -
        (Real.log (μ.p x botK / μ.margA {x}) - Real.log (μ.margB {botK})) +
        (Real.log (μ.margB {topK}) - Real.log (μ.margB {botK})) := by
      intro x
      rw [Real.log_div (μ.pos x topK).ne' (μ.pos x botK).ne',
          Real.log_div (μ.pos x topK).ne' (hmA x).ne',
          Real.log_div (μ.pos x botK).ne' (hmA x).ne']
      ring
    rw [hlog_eq i, hlog_eq botI]
    set a1 := Real.log (μ.p i topK / μ.margA {i}) - Real.log (μ.margB {topK})
    set a2 := Real.log (μ.p i botK / μ.margA {i}) - Real.log (μ.margB {botK})
    set b1 := Real.log (μ.p botI topK / μ.margA {botI}) - Real.log (μ.margB {topK})
    set b2 := Real.log (μ.p botI botK / μ.margA {botI}) - Real.log (μ.margB {botK})
    have hrew : a1 - a2 + (Real.log (μ.margB {topK}) - Real.log (μ.margB {botK})) -
        (b1 - b2 + (Real.log (μ.margB {topK}) - Real.log (μ.margB {botK}))) =
        (a1 - a2) - (b1 - b2) := by ring
    rw [hrew]
    have ha := hprefix i
    have hb := hprefix botI
    calc
      |(a1 - a2) - (b1 - b2)| ≤ |a1 - a2| + |b1 - b2| := abs_sub _ _
      _ ≤ (|a1| + |a2|) + (|b1| + |b2|) := add_le_add (abs_sub _ _) (abs_sub _ _)
      _ ≤ ((p : ℝ) * (q : ℝ) * δ + (p : ℝ) * (q : ℝ) * δ) +
          ((p : ℝ) * (q : ℝ) * δ + (p : ℝ) * (q : ℝ) * δ) := by linarith [ha.1, ha.2, hb.1, hb.2]
      _ = 4 * (p : ℝ) * (q : ℝ) * δ := by ring
  have h4nn : 0 ≤ 4 * (p : ℝ) * (q : ℝ) * δ := by positivity
  have hmain := odds_mono_event_log_ratio μ botI botK topK hbotI hbotK htopK hmono
    (4 * (p : ℝ) * (q : ℝ) * δ) h4nn hext A D hA hD
  linarith

end IsingStableParticles.Proofs
