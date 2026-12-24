-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Proofs.BulkExterior
public import IsingStableParticles.Proofs.Wave4BulkAndKL
public import IsingStableParticles.Proofs.Wave4MainClosures
public import IsingStableParticles.Proofs.Wave7TorusSymmetryAndTwoShellChain
public import IsingStableParticles.Proofs.Wave9Group2GeneralBAndFiniteTree

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: General-`B` Initial Enlargement (`#83(3) → #99(1) → #82`)
+ Non-Vacuous Finite-Tree Strict-Slack Exhaustion → Theorem 3.1 on Supplied Events

Extends `#115` (`Wave9Group2UVJAndExhaustion.lean`) by two structural reductions of
Section 3.3 (`P515–565`):
1. **General-`B` initial enlargement (`#83(3) → #99(1) → #82`):** `B_fin` is NOT required to be a
 small cube or to start `#99` directly; instead, `#83(3)` splits `M.pinOsc W_e B_fin` across a
 boundary cover of `p₀` small cubes `B_fam (C_idx₀ j)` at initial distances `≥ d - d_shift` with
 uniform cap `H₀ * p₀ ≤ C_init`, `#99(1)` runs for `n_E = ⌊(⌊d⌋ - d_shift - 2 s) / ((1 + 2 ρ) s)⌋`
 steps at each small-cube center, and `#82` yields the rare-event-free extremal-assignment bound
 at `B_fin` with `M_term := C_init * M_small`.
2. **Non-vacuous finite-tree strict-slack exhaustion:** On the actual finite patch tree `[Fintype ι]`
 of small-cube centers for `(s, α, k, d, g, A, D)`, `dist : ι → ℝ` is a tree-depth distance lower
 bound assigned along the tree (e.g. `d - d_shift - j * (1 + 2 ρ) * s`, stopping once below
 `2 s`, so `ι` is finite while every label stays `≤` the true distance to `U` and the last label
 remains `≥ (1 - 2 ρ) * s`), and `c2` and the patches at each node are fixed before the
 exhaustion index `n`. The finite-volume inner-shell pin-oscillation bounds `c1_seq n e z`
 converge as `n → ∞` to limiting homogeneous-law values `a_lim z` with strict slack
 `a_lim z * c2 < α` (`c1 * c2 ≤ α` is not assumed). Clause 2B of
 `Wave9Group2GeneralBAndFiniteTree` extracts a single tree-dependent tail index `N_tree` (keeping
 `k_step s α` independent of `(d, g, A, D)`), derives `c1_n * c2 ≤ α` uniformly over `z : ι` on
 the shifted tail `n ↦ n + N_tree` while preserving entrywise marginal convergence, and passes
 the general-`B` bound to the limiting joint table `μ` to prove Theorem 3.1 directly on the
 supplied `(Ω, prob, Geom, EventB, FinCylU)`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

private lemma prob_pos_g2t31 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ : SpinConfig V) : 0 < M.prob σ := by
  unfold FiniteIsingModel.prob FiniteIsingModel.weight FiniteIsingModel.partFn
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨σ, Finset.mem_univ σ⟩)

private lemma pin_prob_pos_g2t31 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) :
    0 < ∑ σ ∈ pinConfigs S τ, M.prob σ := by
  refine Finset.sum_pos (fun σ _ => prob_pos_g2t31 M σ) ?_
  refine ⟨fun v => if hv : v ∈ S then τ ⟨v, hv⟩ else false, ?_⟩
  simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
  intro v; simp [v.2]

private lemma monotone_extremal_W_g2t31 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (Ext : Finset V) (e : Bool) :
    let pUe : ℝ := ∑ ρ ∈ pinConfigs Ext (fun _ => e), M.prob ρ
    Monotone (fun σ : SpinConfig V =>
      spinVal e * (if ∀ u : Ext, σ u.1 = e then (1 : ℝ) else 0) / pUe) := by
  intro pUe σ₁ σ₂ hle
  have hp_pos : 0 < pUe := pin_prob_pos_g2t31 M Ext (fun _ => e)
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
    · simp only [h1, ↓reduceIte]; split_ifs <;> linarith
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
    · simp only [h2, ↓reduceIte, neg_zero]; split_ifs <;> linarith

private lemma jointMarginal_sum_B_g2t31 {V : Type*} [Fintype V] [DecidableEq V]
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
      intro j; rw [← Finset.sum_filter, Finset.filter_filter]
    simp_rw [h1]; rw [Finset.sum_comm]
  rw [hpart]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let jσ : SpinConfig U := fun v => σ v.1
  rw [Finset.sum_eq_single jσ]
  · simp [jσ]
  · intro j _ hne
    have hnot : ¬(∀ v : U, σ v.1 = j v) := fun h => hne (funext fun v => (h v).symm)
    simp only [hnot, ↓reduceIte]
  · intro hnot; exact absurd (Finset.mem_univ jσ) hnot

private lemma jointMarginal_sum_U_g2t31 {V : Type*} [Fintype V] [DecidableEq V]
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
      intro i; rw [← Finset.sum_filter, Finset.filter_filter]
      congr 1; ext σ; simp [and_comm]
    simp_rw [h1]; rw [Finset.sum_comm]
  rw [hpart]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let iσ : SpinConfig B := fun v => σ v.1
  rw [Finset.sum_eq_single iσ]
  · simp [iσ]
  · intro i _ hne
    have hnot : ¬(∀ v : B, σ v.1 = i v) := fun h => hne (funext fun v => (h v).symm)
    simp only [hnot, ↓reduceIte]
  · intro hnot; exact absurd (Finset.mem_univ iσ) hnot

private lemma pass_tail_bound_through_marginal_limit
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
          match v.1 with | Sum.inl b => i b | Sum.inr _ => false
        let j_fin : SpinConfig U_fin := fun v =>
          match v.1 with | Sum.inr (Sum.inl u) => j u | _ => false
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
        match v.1 with | Sum.inl b => i b | Sum.inr _ => false
      |(M_n n).jointMarginalProb B_fin U_fin i_fin (fun _ => e) /
        ((∑ σ ∈ pinConfigs B_fin i_fin, (M_n n).prob σ) *
         (∑ σ ∈ pinConfigs U_fin (fun _ => e), (M_n n).prob σ)) - 1| ≤ δ_iter) :
    ∀ (i : SpinConfig B_set) (e : Bool),
      |(μ.p i (fun _ => e) / μ.margA {i}) / μ.margB {fun _ => e} - 1| ≤ δ_iter := by
  intro i e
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
      rw [← jointMarginal_sum_B_g2t31 (M_n n) _ _ ((eqB n).symm i)]
      exact (Equiv.sum_comp (eqU n).symm _).symm
    have hmarg_eq : μ.margA {i} = ∑ j : SpinConfig U_set, μ.p i j := by
      simp [FiniteJointDist.margA, FiniteJointDist.jointProb]
    simp_rw [hsum_eq, hmarg_eq]
    exact tendsto_finsetSum Finset.univ fun j _ => hlim i j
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
      rw [hconst_eq n, ← jointMarginal_sum_U_g2t31 (M_n n) _ _ ((eqU n).symm (fun _ => e))]
      exact (Equiv.sum_comp (eqB n).symm _).symm
    have hmarg_eq : μ.margB {fun _ => e} = ∑ i' : SpinConfig B_set, μ.p i' (fun _ => e) := by
      simp [FiniteJointDist.margB, FiniteJointDist.jointProb]
    simp_rw [hsum_eq, hmarg_eq]
    exact tendsto_finsetSum Finset.univ fun i' _ => hlim i' (fun _ => e)
  have hmargA_pos : 0 < μ.margA {i} := by
    simp only [FiniteJointDist.margA, FiniteJointDist.jointProb, Finset.sum_singleton]
    exact Finset.sum_pos (fun j _ => μ.pos i j) ⟨fun _ => false, Finset.mem_univ _⟩
  have hmargB_pos : 0 < μ.margB {fun _ => e} := by
    simp only [FiniteJointDist.margB, FiniteJointDist.jointProb, Finset.sum_singleton]
    exact Finset.sum_pos (fun i' _ => μ.pos i' (fun _ => e)) ⟨fun _ => false, Finset.mem_univ _⟩
  have hprod_pos : 0 < μ.margA {i} * μ.margB {fun _ => e} := mul_pos hmargA_pos hmargB_pos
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

private lemma general_B_step_bound_g2t31
    {V : Type} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B_fin U_fin : Finset V) (e : Bool)
    (ρ α C_init M_small d : ℝ) (s d_shift : ℕ)
    (hρ0 : 0 < ρ) (hρ_quarter : ρ < 1 / 4) (hs : 1 ≤ s) (hα : 0 < α)
    (hMsmall : 0 < M_small) (hd : ((d_shift + 2 * s + 1 : ℕ) : ℝ) ≤ d)
    {ι : Type} [Fintype ι] (Outer₀ : Finset V) (B_fam : ι → Finset V) (dist : ι → ℝ)
    (p₀ : ℕ) (V_pat₀ : Fin p₀ → Finset V) (C_idx₀ : Fin p₀ → ι) (H₀ : ℝ)
    (c1_z : ι → ℝ) (c2 : ℝ)
    (hUsub : U_fin ⊆ Outer₀)
    (hVsub : ∀ j : Fin p₀, V_pat₀ j ⊆ B_fam (C_idx₀ j))
    (hVdisj : ∀ i j : Fin p₀, i ≠ j → Disjoint (V_pat₀ i) (V_pat₀ j))
    (hO_V : Disjoint Outer₀ (Finset.univ.biUnion V_pat₀))
    (hO_B : Disjoint Outer₀ B_fin)
    (hV_B : Disjoint (Finset.univ.biUnion V_pat₀) B_fin)
    (hO_sep : ∀ x ∈ Outer₀, ∀ y : V, y ∉ Outer₀ ∪ Finset.univ.biUnion V_pat₀ → M.J x y = 0)
    (hH0_nn : 0 ≤ H₀) (hH0p0 : H₀ * (p₀ : ℝ) ≤ C_init)
    (hcap0 : ∀ (eB : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat₀)),
      M.condExpect (Finset.univ.biUnion V_pat₀) τ
        (fun σ => if ∀ v : B_fin, σ v.1 = eB then
          (∑ ρ' ∈ pinConfigs B_fin (fun _ => eB), M.prob ρ')⁻¹ else 0) ≤ H₀)
    (hdist0 : ∀ j : Fin p₀, d - (d_shift : ℝ) ≤ dist (C_idx₀ j))
    (hc1z_nn : ∀ z : ι, 0 ≤ c1_z z) (hc2 : 0 ≤ c2) (hc12_z : ∀ z : ι, c1_z z * c2 ≤ α)
    (hD_term : ∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
      let pUe : ℝ := ∑ ρ' ∈ pinConfigs U_fin (fun _ => e), M.prob ρ'
      let W : SpinConfig V → ℝ :=
        fun σ => spinVal e * (if ∀ u : U_fin, σ u.1 = e then 1 else 0) / pUe
      M.pinOsc W (B_fam z) ≤ M_small)
    (h_shells_z : ∀ z : ι, 2 * (s : ℝ) ≤ dist z →
      ∃ (Int E_set Outer : Finset V)
        (p₁ : ℕ) (U_p B_cube : Fin p₁ → Finset V)
        (p₂ : ℕ) (V_pat : Fin p₂ → Finset V) (C_idx : Fin p₂ → ι) (H : ℝ),
        B_fam z ⊆ Int ∧ Int ⊆ E_set ∧ U_fin ⊆ Outer ∧
        (∀ i, U_p i ⊆ E_set) ∧ (∀ i, U_p i ⊆ B_cube i) ∧
        (∀ i j : Fin p₁, i ≠ j → Disjoint (U_p i) (U_p j)) ∧
        Disjoint Int (Finset.univ.biUnion U_p) ∧ Disjoint E_set Outer ∧
        (∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Finset.univ.biUnion U_p → M.J x y = 0) ∧
        (∑ i : Fin p₁,
          max (M.pinOsc (fun σ => if ∀ v : B_fam z, σ v.1 = true then
                 (∑ τ ∈ pinConfigs (B_fam z) (fun _ => true), M.prob τ)⁻¹
                 else 0) (B_cube i))
              (M.pinOsc (fun σ => if ∀ v : B_fam z, σ v.1 = false then
                 -(∑ τ ∈ pinConfigs (B_fam z) (fun _ => false), M.prob τ)⁻¹
                 else 0) (B_cube i))) ≤ c1_z z ∧
        0 ≤ H ∧ H * (p₂ : ℝ) ≤ c2 ∧
        (∀ j, V_pat j ⊆ B_fam (C_idx j)) ∧
        (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
        Disjoint Outer (Finset.univ.biUnion V_pat) ∧
        Disjoint (Finset.univ.biUnion V_pat) E_set ∧
        (∀ x ∈ Outer, ∀ y : V, y ∉ Outer ∪ Finset.univ.biUnion V_pat → M.J x y = 0) ∧
        (∀ (eE : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat)),
          M.condExpect (Finset.univ.biUnion V_pat) τ
            (fun σ => if ∀ v : E_set, σ v.1 = eE then
              (∑ ρ' ∈ pinConfigs E_set (fun _ => eE), M.prob ρ')⁻¹
              else 0) ≤ H) ∧
        (∀ j : Fin p₂, dist z - (1 + 2 * ρ) * (s : ℝ) ≤ dist (C_idx j)))
    (i_fin : SpinConfig B_fin) :
    |M.jointMarginalProb B_fin U_fin i_fin (fun _ => e) /
      ((∑ σ ∈ pinConfigs B_fin i_fin, M.prob σ) *
       (∑ σ ∈ pinConfigs U_fin (fun _ => e), M.prob σ)) - 1| ≤
      (C_init * M_small) *
        α ^ (Nat.floor (((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ)))) := by
  let n_E : ℕ :=
    Nat.floor (((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ)))
  -- Uniform finite-tree upper bound `c1 := sup_{z ∈ ι} c1_z z`, DERIVING `c1 * c2 ≤ α`!
  let c1 : ℝ :=
    if hne : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' hne c1_z else 0
  have hc1_nn : 0 ≤ c1 := by
    dsimp only [c1]
    split_ifs with hne
    · rcases hne with ⟨z0, hz0⟩
      exact le_trans (hc1z_nn z0) (Finset.le_sup' c1_z hz0)
    · exact le_rfl
  have hc1_ge : ∀ z : ι, c1_z z ≤ c1 := by
    intro z
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨z, Finset.mem_univ z⟩
    dsimp only [c1]
    simp only [hne, ↓reduceDIte]
    exact Finset.le_sup' c1_z (Finset.mem_univ z)
  have hc12 : c1 * c2 ≤ α := by
    dsimp only [c1]
    split_ifs with hne
    · rcases Finset.exists_mem_eq_sup' hne c1_z with ⟨z0, _, hz0⟩
      rw [hz0]
      exact hc12_z z0
    · simp [hα.le]
  have h_shells : ∀ z : ι, 2 * (s : ℝ) ≤ dist z →
      ∃ (Int E_set Outer : Finset V)
        (p₁ : ℕ) (U_p B_cube : Fin p₁ → Finset V)
        (p₂ : ℕ) (V_pat : Fin p₂ → Finset V) (C_idx : Fin p₂ → ι) (H : ℝ),
        B_fam z ⊆ Int ∧ Int ⊆ E_set ∧ U_fin ⊆ Outer ∧
        (∀ i, U_p i ⊆ E_set) ∧ (∀ i, U_p i ⊆ B_cube i) ∧
        (∀ i j : Fin p₁, i ≠ j → Disjoint (U_p i) (U_p j)) ∧
        Disjoint Int (Finset.univ.biUnion U_p) ∧ Disjoint E_set Outer ∧
        (∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Finset.univ.biUnion U_p → M.J x y = 0) ∧
        (∑ i : Fin p₁,
          max (M.pinOsc (fun σ => if ∀ v : B_fam z, σ v.1 = true then
                 (∑ τ ∈ pinConfigs (B_fam z) (fun _ => true), M.prob τ)⁻¹
                 else 0) (B_cube i))
              (M.pinOsc (fun σ => if ∀ v : B_fam z, σ v.1 = false then
                 -(∑ τ ∈ pinConfigs (B_fam z) (fun _ => false), M.prob τ)⁻¹
                 else 0) (B_cube i))) ≤ c1 ∧
        0 ≤ H ∧ H * (p₂ : ℝ) ≤ c2 ∧
        (∀ j, V_pat j ⊆ B_fam (C_idx j)) ∧
        (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
        Disjoint Outer (Finset.univ.biUnion V_pat) ∧
        Disjoint (Finset.univ.biUnion V_pat) E_set ∧
        (∀ x ∈ Outer, ∀ y : V, y ∉ Outer ∪ Finset.univ.biUnion V_pat → M.J x y = 0) ∧
        (∀ (eE : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat)),
          M.condExpect (Finset.univ.biUnion V_pat) τ
            (fun σ => if ∀ v : E_set, σ v.1 = eE then
              (∑ ρ' ∈ pinConfigs E_set (fun _ => eE), M.prob ρ')⁻¹
              else 0) ≤ H) ∧
        (∀ j : Fin p₂, dist z - (1 + 2 * ρ) * (s : ℝ) ≤ dist (C_idx j)) := by
    intro z hdz
    obtain ⟨Int, E_set, Outer, p₁, U_p, B_cube, p₂, V_pat, C_idx, H,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ :=
      h_shells_z z hdz
    exact ⟨Int, E_set, Outer, p₁, U_p, B_cube, p₂, V_pat, C_idx, H,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, le_trans h10 (hc1_ge z),
      h11, h12, h13, h14, h15, h16, h17, h18, h19⟩
  let pUe : ℝ := ∑ ρ' ∈ pinConfigs U_fin (fun _ => e), M.prob ρ'
  let W : SpinConfig V → ℝ :=
    fun σ => spinVal e * (if ∀ u : U_fin, σ u.1 = e then 1 else 0) / pUe
  have hW_mono : Monotone W := monotone_extremal_W_g2t31 M U_fin e
  have hW_supp : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ Outer₀, σ₁ v = σ₂ v) → W σ₁ = W σ₂ := by
    intro σ₁ σ₂ heq
    dsimp only [W]
    have hiff : (∀ u : U_fin, σ₁ u.1 = e) ↔ (∀ u : U_fin, σ₂ u.1 = e) := by
      constructor <;> intro hu u
      · rw [← heq u.1 (hUsub u.2)]; exact hu u
      · rw [heq u.1 (hUsub u.2)]; exact hu u
    rw [if_congr hiff rfl rfl]
  have h83 := finite_ising_two_shell_patch_contraction_and_enlargement_proof.2.2.1
    M B_fin Outer₀ V_pat₀ (fun j => B_fam (C_idx₀ j))
    hVsub hVdisj hO_V hO_B hV_B hO_sep W hW_mono hW_supp H₀ hH0_nn hcap0
  have h99 := (finite_ising_k_step_far_shell_extremal_decay_proof
    M U_fin e B_fam dist ρ c1 c2 α M_small s d_shift
    hρ0 hρ_quarter hs hc1_nn hc2 hα hc12 hMsmall.le hD_term h_shells).1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
  have hh_pos : 0 < (1 + 2 * ρ) * (s : ℝ) := by positivity
  have hd_fl_ge : d_shift + 2 * s + 1 ≤ Nat.floor d :=
    Nat.le_floor (by exact_mod_cast hd)
  have hd_fl_le : (Nat.floor d : ℝ) ≤ d :=
    Nat.floor_le (by
      have h0 : (0 : ℝ) ≤ ((d_shift + 2 * s + 1 : ℕ) : ℝ) := by positivity
      linarith)
  have hsub_le : ((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) ≤ d - (d_shift : ℝ) - 2 * (s : ℝ) := by
    have hnat : Nat.floor d - d_shift - 2 * s + d_shift + 2 * s = Nat.floor d := by omega
    have hcast : ((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) + (d_shift : ℝ) + 2 * (s : ℝ) =
        (Nat.floor d : ℝ) := by exact_mod_cast hnat
    linarith
  have hnE_le : (n_E : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) ≤ d - (d_shift : ℝ) - 2 * (s : ℝ) := by
    have hfl : (n_E : ℝ) ≤ ((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ)) :=
      Nat.floor_le (by positivity)
    have h1 := (le_div_iff₀ hh_pos).mp hfl
    linarith
  have hcenter_bd : ∀ j : Fin p₀, M.pinOsc W (B_fam (C_idx₀ j)) ≤ M_small * α ^ n_E := by
    intro j
    have hdj := hdist0 j
    have hge_term : (1 - 2 * ρ) * (s : ℝ) ≤ dist (C_idx₀ j) := by
      have hd_ge : (d_shift : ℝ) + 2 * (s : ℝ) ≤ d := by
        have hcast : (d_shift : ℝ) + 2 * (s : ℝ) + 1 = ((d_shift + 2 * s + 1 : ℕ) : ℝ) := by
          push_cast; ring
        linarith
      nlinarith
    have hge_step : 2 * (s : ℝ) + (n_E : ℝ) * ((1 + 2 * ρ) * (s : ℝ)) ≤ dist (C_idx₀ j) := by
      linarith
    exact (h99 n_E (C_idx₀ j) hge_term (Or.inl hge_step)).1
  have hosc_bd : M.pinOsc W B_fin ≤ (C_init * M_small) * α ^ n_E := by
    have hsum : (∑ j : Fin p₀, M.pinOsc W (B_fam (C_idx₀ j))) ≤
        (p₀ : ℝ) * (M_small * α ^ n_E) := by
      calc ∑ j : Fin p₀, M.pinOsc W (B_fam (C_idx₀ j))
          ≤ ∑ _j : Fin p₀, M_small * α ^ n_E := Finset.sum_le_sum fun j _ => hcenter_bd j
        _ = (p₀ : ℝ) * (M_small * α ^ n_E) := by simp
    calc M.pinOsc W B_fin
        ≤ H₀ * ∑ j : Fin p₀, M.pinOsc W (B_fam (C_idx₀ j)) := h83
      _ ≤ H₀ * ((p₀ : ℝ) * (M_small * α ^ n_E)) := mul_le_mul_of_nonneg_left hsum hH0_nn
      _ = (H₀ * (p₀ : ℝ)) * (M_small * α ^ n_E) := by ring
      _ ≤ C_init * (M_small * α ^ n_E) := mul_le_mul_of_nonneg_right hH0p0 (by positivity)
      _ = (C_init * M_small) * α ^ n_E := by ring
  have h82 := (finite_ising_lipschitz_pin_osc_and_config_bayes_proof
    M B_fin U_fin (fun _ => 0) (fun _ => 0) (fun _ _ => le_rfl)
    (fun _ _ _ => by simp)).2.2.2.1 i_fin e
  exact le_trans h82 hosc_bd

private noncomputable def dummyRegimeSeq_g2t31 : RegimeSequence (Regime.thermal 0) where
  β_c := 2
  hβc := by norm_num
  β := fun k => 2 - 1 / ((k : ℝ) + 2)
  χ := fun _ => 1
  ξ := fun k => (k : ℝ) + 3
  s_scale := fun _ => 1
  R := fun k => k + 3
  S := fun k => Real.sqrt (((k + 3 : ℕ) : ℝ) ^ 3)
  h := fun _ => 0
  R_ge_three := fun k => by omega
  R_tendsto := Filter.tendsto_add_atTop_nat 3
  S_pos := fun k => Real.sqrt_pos.mpr (by positivity)
  h_def := fun k => by simp [Regime.fieldVal]
  β_regime := by
    refine ⟨fun k => ?_, ?_⟩
    · have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
      have hinv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hk2
      have hinv_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
      refine ⟨by linarith, by linarith, one_pos, by positivity, ?_, ?_⟩
      · have hcast : ((k : ℝ) + 3) + 1 / 2 = ((k + 3 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
        rw [hcast]
        symm
        exact Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith, by push_cast; linarith⟩
      · rw [Real.sq_sqrt (by positivity), mul_one]
    · have h0 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)
        refine hcomp.congr fun k => ?_
        simp only [Function.comp_apply]; push_cast; ring
      have h2 := tendsto_const_nhds (x := (2 : ℝ)) |>.sub h0
      simpa using h2

/-- Section 3 upgraded bridge (`PROVED GIVEN Section 3 general-B + non-vacuous finite-tree premises`):
Upgrades `#115` with BOTH Section 3.3 reductions (`P515–565`) and zero unused parameters:
1. **Non-vacuous finite-tree strict-slack exhaustion:** On the actual finite patch tree `[Fintype ι]`
 of small-cube centers for each `(s, α, k, d, g, A, D)`, finite-volume inner-shell pin-oscillation
 bounds `c1_seq n e z` converge to limiting homogeneous-law values `a_lim z` with strict slack
 `a_lim z * c2 < α` (`c1 * c2 ≤ α` is not assumed). Clause 2B of `Wave9Group2GeneralBAndFiniteTree`
 finds a single tree-dependent tail index `N_tree` (keeping `k_step s α` independent of `(d, g, A, D)`),
 derives `c1_n * c2 ≤ α` uniformly over `z : ι` on the shifted tail `n ↦ n + N_tree` while
 preserving entrywise marginal convergence.
2. **General-`B` initial enlargement (`#83(3) → #99(1) → #82`):** On every model in the shifted
 tail, splits `M.pinOsc W_e B_fin` across a boundary cover of `p₀` small cubes `B_fam (C_idx₀ j)`
 at initial distances `≥ d - d_shift` (`H₀ * p₀ ≤ C_init`), invokes `#99(1)` for
 `n_E = ⌊(⌊d⌋ - d_shift - 2 s) / ((1 + 2 ρ) s)⌋` steps at each small-cube center, and applies
 `#82` at `B_fin` to prove Theorem 3.1 directly on the supplied `(Ω, prob, Geom, EventB, FinCylU)`
 for arbitrary general boxes `B_fin` and arbitrary (including infinite) exteriors `U`. -/
theorem sec3_general_B_finite_tree_exhaustion_to_theorem31_proof
    (m ν : ℝ) (hm : 0 < m) (hν0 : 0 < ν) (hνm : ν < m)
    -- Section 3.2 pin/enlargement + rotated-bump/lattice-tail inputs
    (C_L K_loc U_init V_init c_lat C_lat C_bump r_0 : ℝ)
    (hCL_pos : 0 < C_L) (hK_pos : 0 < K_loc)
    (hUi : 0 ≤ U_init) (hVi : 0 ≤ V_init)
    (hc_lat : 0 < c_lat) (hClat : 0 ≤ C_lat) (hCbump : 0 ≤ C_bump) (_hr0 : 0 ≤ r_0)
    (U V J : ℝ → ℝ) (J_R : ℕ → ℝ → ℝ)
    (hU_nn : ∀ s, 0 ≤ U s) (hV_nn : ∀ s, 0 ≤ V s)
    (hU_base : ∀ s, 1 / 2 ≤ s → s < 1 → U s ≤ U_init)
    (hV_base : ∀ s, 1 / 2 ≤ s → s < 1 → V s ≤ V_init)
    (hU_pin_enl : ∀ s : ℝ, 1 ≤ s →
      ∃ U_enl : ℝ,
        U s ≤ (1 / (4 * C_L)) * U_enl + K_loc * J s ∧
        U_enl ≤ C_L * U (s - min (1 / 4) (Real.log 2 / (2 * m))))
    (hV_pin_enl : ∀ s : ℝ, 1 ≤ s →
      ∃ V_enl : ℝ,
        V s ≤ (1 / (4 * C_L)) * V_enl + K_loc * U s ∧
        V_enl ≤ C_L * V (s - min (1 / 4) (Real.log 2 / (2 * m))))
    (hJ_bump : ∀ (s M_cut : ℝ), 1 ≤ s → s ≤ M_cut →
      ∃ k0 : ℕ, ∀ k ≥ k0, ∀ r : ℝ, s ≤ r → r ≤ M_cut →
        J_R k r ≤ C_bump * Real.exp (-m * (r - 2 * r_0)))
    (hJ_lat : ∀ (k : ℕ) (r : ℝ), 1 ≤ r → J_R k r ≤ C_lat * Real.exp (-c_lat * r))
    (hJ_env : ∀ (s B_bound : ℝ), 1 ≤ s →
      (∃ k0 : ℕ, ∀ k ≥ k0, ∀ r : ℝ, s ≤ r → J_R k r ≤ B_bound) → J s ≤ B_bound)
    -- Infinite-volume spaces & general-`B` + non-vacuous strict-slack finite-tree exhaustion
    (Ω : ℕ → Type) (instMS : ∀ k : ℕ, MeasurableSpace (Ω k))
    (prob : ∀ k : ℕ, @MeasureTheory.Measure (Ω k) (instMS k))
    (isProb : ∀ k : ℕ, @MeasureTheory.IsProbabilityMeasure (Ω k) (instMS k) (prob k))
    (Geom : ℕ → ℝ → Type)
    (EventB : ∀ k d, Geom k d → Set (Set (Ω k)))
    (FinCylU : ∀ k d, Geom k d → Set (Set (Ω k)))
    (eventB_meas : ∀ k d (g : Geom k d), ∀ A ∈ EventB k d g, @MeasurableSet (Ω k) (instMS k) A)
    (finCylU_alg : ∀ k d (g : Geom k d), IsSetAlgebra (FinCylU k d g))
    (finCylU_meas : ∀ k d (g : Geom k d), ∀ D ∈ FinCylU k d g, @MeasurableSet (Ω k) (instMS k) D)
    (C_shell C_init M_small : ℝ) (hCshell : 0 < C_shell) (hCinit : 0 < C_init) (hMsmall : 0 < M_small)
    (d_shift : ℕ) (k_step : ℕ → ℝ → ℕ)
    (h_general_B_tree_exhaust :
      let ρ : ℝ := min (1 / 8) ((m - ν) / (4 * ν))
      ∀ (s : ℕ), 1 ≤ s → ∀ (α : ℝ), 0 < α →
        C_shell * (s : ℝ) ^ 6 * max (V (s : ℝ)) (4 * K_loc * U (s : ℝ)) < α →
        ∀ (k : ℕ) (d : ℝ), k_step s α ≤ k → ((d_shift + 2 * s + 1 : ℕ) : ℝ) ≤ d →
        ∀ (g : Geom k d) (A : Set (Ω k)) (D : Set (Ω k)),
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
              (M_n : ∀ n, FiniteIsingModel (B_set ⊕ U_set ⊕ Ext n))
              -- Actual finite patch tree `[Fintype ι]` of centers with strict slack on limiting law
              (ι : Type) (_ : Fintype ι) (dist : ι → ℝ)
              (c2 : ℝ) (a_lim : ι → ℝ) (c1_seq : ℕ → Bool → ι → ℝ),
              0 ≤ c2 ∧
              (∀ z : ι, a_lim z * c2 < α) ∧
              (∀ (n : ℕ) (e : Bool) (z : ι), 0 ≤ c1_seq n e z) ∧
              (∀ (e : Bool) (z : ι),
                Filter.Tendsto (fun n => c1_seq n e z) Filter.atTop (nhds (a_lim z))) ∧
              (∀ (i : SpinConfig B_set) (j : SpinConfig U_set),
                Filter.Tendsto (fun n =>
                  let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
                  let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                    Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                      Sum.inr_injective.comp Sum.inl_injective⟩
                  let i_fin : SpinConfig B_fin := fun v =>
                    Sum.elim i (fun _ => false) v.1
                  let j_fin : SpinConfig U_fin := fun v =>
                    Sum.elim (fun _ => false) (Sum.elim j (fun _ => false)) v.1
                  (M_n n).jointMarginalProb B_fin U_fin i_fin j_fin)
                  Filter.atTop (nhds (μ.p i j))) ∧
              -- On every finite model `M_n n`, general-`B` `#83(3)` + per-center shells bounded by `c1_seq n e z`
              ∀ (n : ℕ) (e : Bool),
                let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
                let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                  Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                    Sum.inr_injective.comp Sum.inl_injective⟩
                ∃ (Outer₀ : Finset (B_set ⊕ U_set ⊕ Ext n))
                  (B_fam : ι → Finset (B_set ⊕ U_set ⊕ Ext n))
                  (p₀ : ℕ) (V_pat₀ : Fin p₀ → Finset (B_set ⊕ U_set ⊕ Ext n))
                  (C_idx₀ : Fin p₀ → ι) (H₀ : ℝ),
                  U_fin ⊆ Outer₀ ∧
                  (∀ j : Fin p₀, V_pat₀ j ⊆ B_fam (C_idx₀ j)) ∧
                  (∀ i j : Fin p₀, i ≠ j → Disjoint (V_pat₀ i) (V_pat₀ j)) ∧
                  Disjoint Outer₀ (Finset.univ.biUnion V_pat₀) ∧
                  Disjoint Outer₀ B_fin ∧
                  Disjoint (Finset.univ.biUnion V_pat₀) B_fin ∧
                  (∀ x ∈ Outer₀, ∀ y : B_set ⊕ U_set ⊕ Ext n,
                    y ∉ Outer₀ ∪ Finset.univ.biUnion V_pat₀ → (M_n n).J x y = 0) ∧
                  0 ≤ H₀ ∧ H₀ * (p₀ : ℝ) ≤ C_init ∧
                  (∀ (eB : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat₀)),
                    (M_n n).condExpect (Finset.univ.biUnion V_pat₀) τ
                      (fun σ => if ∀ v : B_fin, σ v.1 = eB then
                        (∑ ρ' ∈ pinConfigs B_fin (fun _ => eB), (M_n n).prob ρ')⁻¹ else 0) ≤ H₀) ∧
                  (∀ j : Fin p₀, d - (d_shift : ℝ) ≤ dist (C_idx₀ j)) ∧
                  (∀ z : ι, (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
                    let pUe : ℝ := ∑ ρ' ∈ pinConfigs U_fin (fun _ => e), (M_n n).prob ρ'
                    let W : SpinConfig (B_set ⊕ U_set ⊕ Ext n) → ℝ :=
                      fun σ => spinVal e * (if ∀ u : U_fin, σ u.1 = e then 1 else 0) / pUe
                    (M_n n).pinOsc W (B_fam z) ≤ M_small) ∧
                  (∀ z : ι, 2 * (s : ℝ) ≤ dist z →
                    ∃ (Int E_set Outer : Finset (B_set ⊕ U_set ⊕ Ext n))
                      (p₁ : ℕ) (U_p B_cube : Fin p₁ → Finset (B_set ⊕ U_set ⊕ Ext n))
                      (p₂ : ℕ) (V_pat : Fin p₂ → Finset (B_set ⊕ U_set ⊕ Ext n))
                      (C_idx : Fin p₂ → ι) (H : ℝ),
                      B_fam z ⊆ Int ∧ Int ⊆ E_set ∧ U_fin ⊆ Outer ∧
                      (∀ i, U_p i ⊆ E_set) ∧ (∀ i, U_p i ⊆ B_cube i) ∧
                      (∀ i j : Fin p₁, i ≠ j → Disjoint (U_p i) (U_p j)) ∧
                      Disjoint Int (Finset.univ.biUnion U_p) ∧ Disjoint E_set Outer ∧
                      (∀ x ∈ Int, ∀ y : B_set ⊕ U_set ⊕ Ext n,
                        y ∉ Int ∪ Finset.univ.biUnion U_p → (M_n n).J x y = 0) ∧
                      (∑ i : Fin p₁,
                        max ((M_n n).pinOsc (fun σ => if ∀ v : B_fam z, σ v.1 = true then
                               (∑ τ ∈ pinConfigs (B_fam z) (fun _ => true), (M_n n).prob τ)⁻¹
                               else 0) (B_cube i))
                            ((M_n n).pinOsc (fun σ => if ∀ v : B_fam z, σ v.1 = false then
                               -(∑ τ ∈ pinConfigs (B_fam z) (fun _ => false), (M_n n).prob τ)⁻¹
                               else 0) (B_cube i))) ≤ c1_seq n e z ∧
                      0 ≤ H ∧ H * (p₂ : ℝ) ≤ c2 ∧
                      (∀ j, V_pat j ⊆ B_fam (C_idx j)) ∧
                      (∀ i j : Fin p₂, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
                      Disjoint Outer (Finset.univ.biUnion V_pat) ∧
                      Disjoint (Finset.univ.biUnion V_pat) E_set ∧
                      (∀ x ∈ Outer, ∀ y : B_set ⊕ U_set ⊕ Ext n,
                        y ∉ Outer ∪ Finset.univ.biUnion V_pat → (M_n n).J x y = 0) ∧
                      (∀ (eE : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat)),
                        (M_n n).condExpect (Finset.univ.biUnion V_pat) τ
                          (fun σ => if ∀ v : E_set, σ v.1 = eE then
                            (∑ ρ' ∈ pinConfigs E_set (fun _ => eE), (M_n n).prob ρ')⁻¹
                            else 0) ≤ H) ∧
                      (∀ j : Fin p₂, dist z - (1 + 2 * ρ) * (s : ℝ) ≤ dist (C_idx j)))) :
    ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
      ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
        ∀ (g : Geom k d) (A : Set (Ω k)) (D : Set (Ω k)),
          A ∈ EventB k d g →
          @MeasurableSet (Ω k) (MeasurableSpace.generateFrom (FinCylU k d g)) D →
          0 < (prob k A).toReal → 0 < (prob k D).toReal →
          0 < (prob k (A ∩ D)).toReal ∧
          |Real.log ((prob k (A ∩ D)).toReal / ((prob k A).toReal * (prob k D).toReal))| ≤
            C * Real.exp (-ν * d) := by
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
  let C_J : ℝ := C_bump * Real.exp (2 * m * r_0) + 1
  have hCJ_nn : 0 ≤ C_J := by positivity
  have hJ_tail : ∀ s, 1 ≤ s → J s ≤ C_J * Real.exp (-m * s) := by
    intro s hs
    refine hJ_env s (C_J * Real.exp (-m * s)) hs ?_
    let M_cut : ℝ := max s ((m * s + Real.log (C_lat + 1)) / c_lat)
    have hsM : s ≤ M_cut := le_max_left _ _
    obtain ⟨k0, hk0⟩ := hJ_bump s M_cut hs hsM
    refine ⟨k0, fun k hk r hr => ?_⟩
    by_cases hrM : r ≤ M_cut
    · have hb1 := hk0 k hk r hr hrM
      have hexp : Real.exp (-m * (r - 2 * r_0)) ≤ Real.exp (2 * m * r_0) * Real.exp (-m * s) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have h1 : J_R k r ≤ C_bump * Real.exp (2 * m * r_0) * Real.exp (-m * s) := by
        calc J_R k r ≤ C_bump * Real.exp (-m * (r - 2 * r_0)) := hb1
          _ ≤ C_bump * (Real.exp (2 * m * r_0) * Real.exp (-m * s)) :=
              mul_le_mul_of_nonneg_left hexp hCbump
          _ = C_bump * Real.exp (2 * m * r_0) * Real.exp (-m * s) := by ring
      have hpos : 0 ≤ Real.exp (-m * s) := (Real.exp_pos _).le
      dsimp only [C_J]; linarith
    · push Not at hrM
      have hr1 : 1 ≤ r := le_trans hs hr
      have hlat := hJ_lat k r hr1
      have hrm : (m * s + Real.log (C_lat + 1)) / c_lat ≤ r :=
        le_trans (le_max_right _ _) hrM.le
      have hcr : m * s + Real.log (C_lat + 1) ≤ c_lat * r := by
        have := (div_le_iff₀ hc_lat).mp hrm
        linarith
      have hCL1_pos : 0 < C_lat + 1 := by linarith
      have hexp_lat : Real.exp (-c_lat * r) ≤ (C_lat + 1)⁻¹ * Real.exp (-m * s) := by
        rw [← Real.exp_log hCL1_pos, ← Real.exp_neg, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have h1 : J_R k r ≤ Real.exp (-m * s) := by
        calc J_R k r ≤ C_lat * Real.exp (-c_lat * r) := hlat
          _ ≤ (C_lat + 1) * Real.exp (-c_lat * r) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ ≤ (C_lat + 1) * ((C_lat + 1)⁻¹ * Real.exp (-m * s)) :=
              mul_le_mul_of_nonneg_left hexp_lat hCL1_pos.le
          _ = ((C_lat + 1) * (C_lat + 1)⁻¹) * Real.exp (-m * s) := by ring
          _ = Real.exp (-m * s) := by rw [mul_inv_cancel₀ hCL1_pos.ne', one_mul]
      have hnn : 0 ≤ C_bump * Real.exp (2 * m * r_0) * Real.exp (-m * s) := by positivity
      dsimp only [C_J]; linarith
  let E : ExteriorComparisonSystem (Regime.thermal 0) dummyRegimeSeq_g2t31 :=
    { m := m, hm := hm, b := 1, hb := one_pos, ν := ν, hν0 := hν0, hνm := hνm,
      q := q, hq0 := hq0, hq_half := hq_half, hq_exp := hq_exp,
      K_loc := K_loc, hK_pos := hK_pos, U := U, V := V, J := J,
      U_nonneg := hU_nn, V_nonneg := hV_nn, U_init := U_init, V_init := V_init,
      U_init_nonneg := hUi, V_init_nonneg := hVi, U_base := hU_base, V_base := hV_base,
      C_J := C_J, C_J_nonneg := hCJ_nn, J_tail := hJ_tail, U_step := hU_step, V_step := hV_step,
      ρ := ρ, hρ0 := hρ0, hρ_quarter := hρ_quarter, hνρ := hνρ,
      Ω := Ω, instMS := instMS, prob := prob, isProb := isProb,
      Geom := Geom, EventB := EventB, FinCylU := FinCylU,
      eventB_measurable := eventB_meas, finCylU_algebra := finCylU_alg,
      finCylU_measurable := finCylU_meas,
      C_shell := C_shell, C_shell_pos := hCshell,
      M_term := C_init * M_small, M_term_pos := mul_pos hCinit hMsmall,
      d_shift := d_shift, k_step := k_step,
      finite_cyl_ising_realization := by
        intro s hs α hα hCα k d hk hd g A D hA hD hpA hpD
        obtain ⟨B_set, U_set, hFB, hFU, hDB, hDU, μ, Af, Df, hAf, hDf, hAD, hmA, hmB,
          Ext, hFE, hDE, M_n, ι, hFι, dist, c2, a_lim, c1_seq,
          hc2, ha_slack, hc1_nn, hc1_conv, hlim, htree_genB⟩ :=
          h_general_B_tree_exhaust s hs α hα hCα k d hk hd g A D hA hD hpA hpD
        -- Step 1: Non-vacuous finite-tree strict-slack exhaustion on `Bool × ι`
        let a_prod_seq : ℕ → (Bool × ι) → ℝ := fun n ez => c1_seq n ez.1 ez.2 * c2
        let a_prod_lim : (Bool × ι) → ℝ := fun ez => a_lim ez.2 * c2
        have ha_prod_conv : ∀ ez : Bool × ι,
            Filter.Tendsto (fun n => a_prod_seq n ez) Filter.atTop (nhds (a_prod_lim ez)) :=
          fun ez => (hc1_conv ez.1 ez.2).mul_const c2
        have ha_prod_slack : ∀ ez : Bool × ι, a_prod_lim ez < α := fun ez => ha_slack ez.2
        obtain ⟨N_tree, hN_tree, _⟩ :=
          sec3_general_B_enlargement_finite_tree_and_obs_recurrence_proof.2.1.2
            a_prod_seq a_prod_lim α ha_prod_conv ha_prod_slack
            (fun _ (_ : Unit) => (0 : ℝ)) (fun _ => (0 : ℝ)) (fun _ => tendsto_const_nhds)
        have hlim_shift_exh : ∀ (i : SpinConfig B_set) (j : SpinConfig U_set),
            Filter.Tendsto (fun n =>
              let B_fin : Finset (B_set ⊕ U_set ⊕ Ext (n + N_tree)) :=
                Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
              let U_fin : Finset (B_set ⊕ U_set ⊕ Ext (n + N_tree)) :=
                Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                  Sum.inr_injective.comp Sum.inl_injective⟩
              let i_fin : SpinConfig B_fin := fun v =>
                match v.1 with | Sum.inl b' => i b' | Sum.inr _ => false
              let j_fin : SpinConfig U_fin := fun v =>
                match v.1 with | Sum.inr (Sum.inl u) => j u | _ => false
              (M_n (n + N_tree)).jointMarginalProb B_fin U_fin i_fin j_fin)
              Filter.atTop (nhds (μ.p i j)) := by
          intro i j
          refine ((hlim i j).comp (Filter.tendsto_add_atTop_nat N_tree)).congr fun n => ?_
          dsimp only [Function.comp_apply]
          congr 1
          · funext v; cases v.1 <;> rfl
          · funext v; cases v.1 with
            | inl _ => rfl
            | inr u => cases u <;> rfl
        refine ⟨B_set, U_set, hFB, hFU, hDB, hDU, μ, Af, Df, hAf, hDf, hAD, hmA, hmB,
          ⟨fun n => Ext (n + N_tree), fun n => hFE (n + N_tree), fun n => hDE (n + N_tree),
            fun n => M_n (n + N_tree), ?_⟩, ?_⟩
        · intro i j
          refine (hlim_shift_exh i j).congr fun n => ?_
          dsimp only
          congr 1
          · funext v; cases v.1 <;> rfl
          · funext v; cases v.1 with
            | inl _ => rfl
            | inr u => cases u <;> rfl
        -- Step 2: General-`B` `#83(3) → #99(1) → #82` with DERIVED `c1 * c2 ≤ α` on shifted tail
        let n_E : ℕ :=
          Nat.floor (((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ)))
        let δ_iter : ℝ := (C_init * M_small) * α ^ n_E
        refine pass_tail_bound_through_marginal_limit μ (fun n => Ext (n + N_tree))
          (fun n => M_n (n + N_tree)) ?_ δ_iter ?_
        · intro i j
          refine (hlim_shift_exh i j).congr fun n => ?_
          dsimp only
          congr 1
          · funext v; cases v.1 <;> rfl
          · funext v; cases v.1 with
            | inl _ => rfl
            | inr u => cases u <;> rfl
        · intro n i e
          obtain ⟨Outer₀, B_fam, p₀, V_pat₀, C_idx₀, H₀,
            hUsub, hVsub, hVdisj, hO_V, hO_B, hV_B, hO_sep, hH0_nn, hH0p0, hcap0, hdist0,
            hD_term, h_shells_z⟩ := htree_genB (n + N_tree) e
          exact general_B_step_bound_g2t31 (M_n (n + N_tree))
            (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩)
            (Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
              Sum.inr_injective.comp Sum.inl_injective⟩)
            e ρ α C_init M_small d s d_shift hρ0 hρ_quarter hs hα hMsmall hd
            Outer₀ B_fam dist p₀ V_pat₀ C_idx₀ H₀ (c1_seq (n + N_tree) e) c2
            hUsub hVsub hVdisj hO_V hO_B hV_B hO_sep hH0_nn hH0p0 hcap0 hdist0
            (hc1_nn (n + N_tree) e) hc2
            (fun z => hN_tree (n + N_tree) (Nat.le_add_left N_tree n) (e, z))
            hD_term h_shells_z _ }
  have hE_out :
      ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧
        ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
          ∀ (g : Geom k d) (A : Set (Ω k)) (D : Set (Ω k)),
            A ∈ EventB k d g →
            @MeasurableSet (Ω k) (MeasurableSpace.generateFrom (FinCylU k d g)) D →
            0 < (prob k A).toReal → 0 < (prob k D).toReal →
            0 < (prob k (A ∩ D)).toReal ∧
            |Real.log ((prob k (A ∩ D)).toReal / ((prob k A).toReal * (prob k D).toReal))| ≤
              C * Real.exp (-ν * d) :=
    exterior_boundary_comparison_proof E
  rcases hE_out with ⟨C, k0, d0, hC, hbd⟩
  exact ⟨C, k0, max d0 1, hC, le_max_right _ _,
    fun k d hk hd => hbd k d hk (le_trans (le_max_left _ _) hd)⟩

end IsingStableParticles.Proofs
