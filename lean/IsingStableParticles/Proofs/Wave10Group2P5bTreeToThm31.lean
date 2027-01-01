-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs

import IsingStableParticles.Proofs.Wave9Group2GeneralBTheorem31
import IsingStableParticles.Proofs.Wave9PieceABulkMatch
import IsingStableParticles.Proofs.Wave10Group2P4ShellStepAndTree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3, Section 3.3 patch tree: patch tree on free cubes and the printed Theorem 3.1

Joins the lattice geometry of `Wave10Group2P4ShellStepAndTree` to the finite-tree bridge
`sec3_general_B_finite_tree_exhaustion_to_theorem31_proof`, with no new `Defs`:

1. **Finite models.** Pull-back of an Ising model along a bijection of the sites, conditional
 expectations of pin indicators, and the terminal bound from Huang's comparison.
2. **Limits.** Probabilities of local events on the free cubes converge to those of `μ`. Hence the
 first-shell pin oscillations converge, and `(3.5)` with translation invariance bounds the limits.
3. **Geometry.** `PatchTree` collects the output of the three clauses of P4 on `ℤ³`.
4. **One finite model.** The patch tree supplies every premise of the bridge on one free cube.
5. **Change of units.** With `s₀ ≥ √3 λ / ρ`, lengths are measured in `s₀ R`, so that P4 applies at
 every scale `s ≥ 1`. The rates become `s₀ m` and `s₀ ν`, which leaves `ρ` unchanged.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-- The Euclidean distance on `ℤ³`, written out as in the theorem statement. -/
local notation "eucl(" u ", " v ")" =>
  Real.sqrt (((Prod.fst u - Prod.fst v : ℤ) : ℝ) ^ 2 +
    ((Prod.fst (Prod.snd u) - Prod.fst (Prod.snd v) : ℤ) : ℝ) ^ 2 +
    ((Prod.snd (Prod.snd u) - Prod.snd (Prod.snd v) : ℤ) : ℝ) ^ 2)

/-- The lattice distance on `ℤ³`, written out as in the theorem statement. -/
local notation "latt(" u ", " v ")" =>
  |Prod.fst u - Prod.fst v| + |Prod.fst (Prod.snd u) - Prod.fst (Prod.snd v)| +
    |Prod.snd (Prod.snd u) - Prod.snd (Prod.snd v)|

/-! ### Part 1: finite models -/

section FiniteModels

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The pull-back of an Ising model along a bijection of the sites. -/
private def comapModel (φ : V ≃ W) (M : FiniteIsingModel W) : FiniteIsingModel V where
  J := fun u v => M.J (φ u) (φ v)
  J_symm := fun _ _ => M.J_symm _ _
  J_nonneg := fun _ _ => M.J_nonneg _ _
  J_diag := fun _ => M.J_diag _
  h := fun v => M.h (φ v)

/-- Spin configurations correspond under a bijection of the sites. -/
private def cfgEquiv (φ : V ≃ W) : SpinConfig W ≃ SpinConfig V where
  toFun := fun σ v => σ (φ v)
  invFun := fun σ w => σ (φ.symm w)
  left_inv := fun σ => by funext w; simp
  right_inv := fun σ => by funext v; simp

private lemma comap_weight (φ : V ≃ W) (M : FiniteIsingModel W) (σ : SpinConfig W) :
    (comapModel φ M).weight (cfgEquiv φ σ) = M.weight σ := by
  have h1 : (∑ u : V, ∑ v : V, M.J (φ u) (φ v) * spinVal (σ (φ u)) * spinVal (σ (φ v))) =
      ∑ u : W, ∑ v : W, M.J u v * spinVal (σ u) * spinVal (σ v) := by
    rw [← Equiv.sum_comp φ]
    exact Finset.sum_congr rfl fun u _ =>
      Equiv.sum_comp φ (fun v => M.J (φ u) v * spinVal (σ (φ u)) * spinVal (σ v))
  have h2 : (∑ v : V, M.h (φ v) * spinVal (σ (φ v))) = ∑ v : W, M.h v * spinVal (σ v) :=
    Equiv.sum_comp φ (fun v => M.h v * spinVal (σ v))
  exact congrArg Real.exp (congrArg₂ (fun s t : ℝ => (1 / 2 : ℝ) * s + t) h1 h2)

private lemma comap_prob (φ : V ≃ W) (M : FiniteIsingModel W) (σ : SpinConfig W) :
    (comapModel φ M).prob (cfgEquiv φ σ) = M.prob σ := by
  have hZ : (comapModel φ M).partFn = M.partFn := by
    unfold FiniteIsingModel.partFn
    rw [← Equiv.sum_comp (cfgEquiv φ)]
    exact Finset.sum_congr rfl fun σ' _ => comap_weight φ M σ'
  unfold FiniteIsingModel.prob
  rw [comap_weight, hZ]

/-- Probabilities of events in the pulled-back model. -/
private lemma comap_sum_filter (φ : V ≃ W) (M : FiniteIsingModel W) (P : SpinConfig V → Prop)
    [DecidablePred P] (P' : SpinConfig W → Prop) [DecidablePred P']
    (hP : ∀ σ, P (cfgEquiv φ σ) ↔ P' σ) :
    ∑ σ ∈ Finset.univ.filter P, (comapModel φ M).prob σ =
      ∑ σ ∈ Finset.univ.filter P', M.prob σ := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (cfgEquiv φ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [comap_prob]
  exact if_congr (hP σ) rfl rfl

private lemma pin_prob_pos (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) :
    0 < ∑ σ ∈ pinConfigs S τ, M.prob σ := by
  have hZ : 0 < M.partFn :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩
  have h := div_pos (PieceA.sum_weight_pin_pos M S τ) hZ
  rwa [Finset.sum_div] at h

private lemma joint_nonneg (M : FiniteIsingModel V) (D S : Finset V) (i : SpinConfig D)
    (j : SpinConfig S) : 0 ≤ M.jointMarginalProb D S i j :=
  Finset.sum_nonneg fun _ _ => div_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

private lemma joint_comm (M : FiniteIsingModel V) (D S : Finset V) (i : SpinConfig D)
    (j : SpinConfig S) : M.jointMarginalProb D S i j = M.jointMarginalProb S D j i := by
  unfold FiniteIsingModel.jointMarginalProb
  simp only [and_comm]

/-- The conditional expectation of a multiple of a constant-pin indicator. -/
private lemma condExpect_pin (M : FiniteIsingModel V) (D S : Finset V) (b : Bool)
    (η : SpinConfig S) (c : ℝ) :
    M.condExpect S η (fun σ => if ∀ v : D, σ v.1 = b then c else 0) =
      c * M.jointMarginalProb D S (fun _ => b) η / ∑ σ ∈ pinConfigs S η, M.prob σ := by
  have hZ : 0 < M.partFn :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩
  have hw : ∀ σ, M.weight σ = M.partFn * M.prob σ := fun σ => by
    unfold FiniteIsingModel.prob
    field_simp
  have hnum : (∑ σ ∈ pinConfigs S η, M.weight σ * (if ∀ v : D, σ v.1 = b then c else 0)) =
      M.partFn * (c * M.jointMarginalProb D S (fun _ => b) η) := by
    unfold FiniteIsingModel.jointMarginalProb pinConfigs
    rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h1 : ∀ v : S, σ v.1 = η v <;> by_cases h2 : ∀ v : D, σ v.1 = b
    · simp only [h1, h2, implies_true, and_self, ↓reduceIte, hw]; ring
    · simp only [h1, h2, implies_true, and_true, ↓reduceIte, mul_zero]
    · simp only [h1, h2, implies_true, and_false, ↓reduceIte, mul_zero]
    · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]
  have hden : (∑ σ ∈ pinConfigs S η, M.weight σ) =
      M.partFn * ∑ σ ∈ pinConfigs S η, M.prob σ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => hw σ
  unfold FiniteIsingModel.condExpect
  rw [hnum, hden, mul_div_mul_left _ _ hZ.ne']

/-- The normalized pin probability of Huang's comparison is unchanged by pull-back. -/
private lemma comap_condExpect_pin (φ : V ≃ W) (M : FiniteIsingModel W) (D S : Finset V) (b : Bool)
    (η : SpinConfig S) (η' : SpinConfig (S.map φ.toEmbedding))
    (hη : ∀ v : S, η' ⟨φ v.1, Finset.mem_map_of_mem φ.toEmbedding v.2⟩ = η v) :
    (comapModel φ M).condExpect S η (fun σ => if ∀ v : D, σ v.1 = b then
        (∑ ρ' ∈ pinConfigs D (fun _ => b), (comapModel φ M).prob ρ')⁻¹ else 0) =
      M.condExpect (S.map φ.toEmbedding) η' (fun σ => if ∀ v : D.map φ.toEmbedding, σ v.1 = b then
        (∑ ρ' ∈ pinConfigs (D.map φ.toEmbedding) (fun _ => b), M.prob ρ')⁻¹ else 0) := by
  have hD : ∀ σ : SpinConfig W, (∀ v : D, (cfgEquiv φ σ) v.1 = b) ↔
      ∀ v : D.map φ.toEmbedding, σ v.1 = b := by
    intro σ
    constructor
    · rintro h ⟨w, hw⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
      exact h ⟨v, hv⟩
    · exact fun h v => h ⟨φ v.1, Finset.mem_map_of_mem φ.toEmbedding v.2⟩
  have hS : ∀ σ : SpinConfig W, (∀ v : S, (cfgEquiv φ σ) v.1 = η v) ↔
      ∀ v : S.map φ.toEmbedding, σ v.1 = η' v := by
    intro σ
    constructor
    · rintro h ⟨w, hw⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
      exact (h ⟨v, hv⟩).trans (hη ⟨v, hv⟩).symm
    · exact fun h v => (h ⟨φ v.1, Finset.mem_map_of_mem φ.toEmbedding v.2⟩).trans (hη v)
  rw [condExpect_pin, condExpect_pin]
  unfold FiniteIsingModel.jointMarginalProb pinConfigs
  rw [comap_sum_filter φ M (fun σ => (∀ v : D, σ v.1 = b) ∧ ∀ v : S, σ v.1 = η v) _
      fun σ => and_congr (hD σ) (hS σ),
    comap_sum_filter φ M _ _ hD, comap_sum_filter φ M _ _ hS]

/-- Terminal bound: by Bayes, Huang's comparison for `B` given `U` bounds the oscillation of the
normalized extremal weight of `U` across `B`. -/
private lemma pinOsc_extremal_le (M : FiniteIsingModel V) (B U : Finset V) (e : Bool) (c : ℝ)
    (hc : ∀ (b : Bool) (η : SpinConfig U),
      M.condExpect U η (fun σ => if ∀ v : B, σ v.1 = b then
        (∑ ρ' ∈ pinConfigs B (fun _ => b), M.prob ρ')⁻¹ else 0) ≤ c) :
    M.pinOsc (fun σ => spinVal e * (if ∀ u : U, σ u.1 = e then 1 else 0) /
      ∑ ρ' ∈ pinConfigs U (fun _ => e), M.prob ρ') B ≤ c := by
  let pU : ℝ := ∑ ρ' ∈ pinConfigs U (fun _ => e), M.prob ρ'
  let ratio : Bool → ℝ := fun b => pU⁻¹ * M.jointMarginalProb U B (fun _ => e) (fun _ => b) /
    ∑ σ ∈ pinConfigs B (fun _ => b), M.prob σ
  have hratio : ∀ b, 0 ≤ ratio b ∧ ratio b ≤ c := by
    intro b
    refine ⟨div_nonneg (mul_nonneg (inv_nonneg.mpr (pin_prob_pos M U _).le)
      (joint_nonneg M U B _ _)) (pin_prob_pos M B _).le, ?_⟩
    have h := hc b (fun _ => e)
    rw [condExpect_pin, joint_comm] at h
    refine le_trans (le_of_eq ?_) h
    dsimp only [ratio, pU]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hfun : (fun σ : SpinConfig V => spinVal e * (if ∀ u : U, σ u.1 = e then 1 else 0) / pU) =
      fun σ => if ∀ u : U, σ u.1 = e then spinVal e * pU⁻¹ else 0 := by
    funext σ
    split_ifs
    · rw [mul_one, div_eq_mul_inv]
    · rw [mul_zero, zero_div]
  have hosc : M.pinOsc (fun σ => spinVal e * (if ∀ u : U, σ u.1 = e then 1 else 0) / pU) B =
      spinVal e * (ratio true - ratio false) := by
    unfold FiniteIsingModel.pinOsc
    rw [hfun, condExpect_pin, condExpect_pin]
    dsimp only [ratio]
    ring
  refine le_trans (le_of_eq hosc) ?_
  obtain ⟨h1, h2⟩ := hratio true
  obtain ⟨h3, h4⟩ := hratio false
  cases e
  · simp only [spinVal, Bool.false_eq_true, ↓reduceIte]; linarith
  · simp only [spinVal, ↓reduceIte]; linarith

end FiniteModels

/-! ### Part 2: limits along the free cubes -/

section Limits

variable {μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)} [MeasureTheory.IsProbabilityMeasure μ]

/-- The probability of an event read off a finite-valued observable is the sum over its values. -/
private lemma toReal_preimage_sum {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    (g : ((ℤ × ℤ × ℤ) → Bool) → α) (hg : Measurable g) (T : Finset α) :
    (μ (g ⁻¹' ↑T)).toReal = ∑ τ ∈ T, (μ (g ⁻¹' {τ})).toReal := by
  rw [← MeasureTheory.sum_measure_preimage_singleton T
      fun τ _ => hg (measurableSet_singleton τ),
    ENNReal.toReal_sum fun τ _ => MeasureTheory.measure_ne_top μ _]

private lemma measurable_restrict (S : Finset (ℤ × ℤ × ℤ)) :
    Measurable (fun (ω : (ℤ × ℤ × ℤ) → Bool) (v : ↥S) => ω v.1) :=
  Measurable.of_eval fun v => measurable_pi_apply v.1

/-- An event that depends only on the spins in `S` is read off the restriction to `S`. -/
private lemma local_event_eq_preimage (S : Finset (ℤ × ℤ × ℤ)) (E : Set ((ℤ × ℤ × ℤ) → Bool))
    (hE : ∀ ω ω', (∀ z ∈ S, ω z = ω' z) → ω ∈ E → ω' ∈ E) :
    ∃ T : Finset (SpinConfig ↥S), ∀ ω : (ℤ × ℤ × ℤ) → Bool,
      (fun v : ↥S => ω v.1) ∈ T ↔ ω ∈ E := by
  classical
  refine ⟨Finset.univ.filter fun τ => (fun z => if hz : z ∈ S then τ ⟨z, hz⟩ else false) ∈ E,
    fun ω => ?_⟩
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · exact hE _ _ fun z hz => by simp [hz]
  · exact hE _ _ fun z hz => by simp [hz]

/-- The entrywise convergence `(J1)` of the marginals of the models `mods n` on `Q_n(0)`. -/
private def MarginalsConverge (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    (mods : ∀ n : ℕ, FiniteIsingModel ↥(PieceA.cubePts (0, 0, 0) n)) : Prop :=
  ∀ S : Finset (ℤ × ℤ × ℤ), ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ PieceA.cubePts (0, 0, 0) n) ∧
    ∀ τ : SpinConfig ↥S, Filter.Tendsto (fun n =>
      if hS : S ⊆ PieceA.cubePts (0, 0, 0) n then
        ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) =>
          ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v), (mods n).prob σ
      else 0) Filter.atTop (nhds ((μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))

variable {n₀ : ℕ} {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]

/-- Probabilities of a local event converge along any relabelling of the cubes `Q_{n + n₀}(0)`. -/
private lemma local_event_tendsto
    {mods : ∀ n : ℕ, FiniteIsingModel ↥(PieceA.cubePts (0, 0, 0) n)}
    (hconv : MarginalsConverge μ mods)
    (φ : ∀ n, V n ≃ ↥(PieceA.cubePts (0, 0, 0) (n + n₀)))
    (S : Finset (ℤ × ℤ × ℤ)) (E : Set ((ℤ × ℤ × ℤ) → Bool))
    (hE : ∀ ω ω', (∀ z ∈ S, ω z = ω' z) → ω ∈ E → ω' ∈ E)
    (P : ∀ n, SpinConfig (V n) → Prop) [∀ n, DecidablePred (P n)]
    (hP : ∀ n, S ⊆ PieceA.cubePts (0, 0, 0) (n + n₀) → ∀ (σ : SpinConfig (V n))
      (ω : (ℤ × ℤ × ℤ) → Bool), (∀ v, ω (φ n v).1 = σ v) → (P n σ ↔ ω ∈ E)) :
    Filter.Tendsto (fun n => ∑ σ ∈ Finset.univ.filter (P n),
      (comapModel (φ n) (mods (n + n₀))).prob σ) Filter.atTop (nhds (μ E).toReal) := by
  classical
  obtain ⟨T, hT⟩ := local_event_eq_preimage S E hE
  have hET : E = (fun (ω : (ℤ × ℤ × ℤ) → Bool) (v : ↥S) => ω v.1) ⁻¹' ↑T :=
    Set.ext fun ω => (hT ω).symm
  have hsing : ∀ τ : SpinConfig ↥S, {σ : (ℤ × ℤ × ℤ) → Bool | ∀ v : ↥S, σ v.1 = τ v} =
      (fun (ω : (ℤ × ℤ × ℤ) → Bool) (v : ↥S) => ω v.1) ⁻¹' {τ} :=
    fun τ => Set.ext fun ω => funext_iff.symm
  obtain ⟨n1, hsub, hlim⟩ := hconv S
  rw [hET, toReal_preimage_sum _ (measurable_restrict S)]
  simp only [← hsing]
  refine (tendsto_finsetSum T fun τ _ =>
    (hlim τ).comp (Filter.tendsto_add_atTop_nat n₀)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop n1] with n hn
  have hS : S ⊆ PieceA.cubePts (0, 0, 0) (n + n₀) := hsub _ (le_trans hn (Nat.le_add_right _ _))
  simp only [Function.comp_apply, hS, ↓reduceDIte]
  let res : SpinConfig ↥(PieceA.cubePts (0, 0, 0) (n + n₀)) → SpinConfig ↥S :=
    fun σ v => σ ⟨v.1, hS v.2⟩
  have hPT : ∀ σ, P n (cfgEquiv (φ n) σ) ↔ res σ ∈ T := by
    intro σ
    let ω : (ℤ × ℤ × ℤ) → Bool :=
      fun z => if hz : z ∈ PieceA.cubePts (0, 0, 0) (n + n₀) then σ ⟨z, hz⟩ else false
    have hω : ∀ w : ↥(PieceA.cubePts (0, 0, 0) (n + n₀)), ω w.1 = σ w := fun w => by
      simp only [ω, w.2, ↓reduceDIte]
    rw [hP n hS (cfgEquiv (φ n) σ) ω fun v => hω (φ n v), ← hT ω]
    exact iff_of_eq (congrArg (· ∈ T) (funext fun v => hω ⟨v.1, hS v.2⟩))
  rw [comap_sum_filter (φ n) (mods (n + n₀)) (P n) (fun σ => res σ ∈ T) hPT,
    ← Finset.sum_fiberwise_of_maps_to (g := res) (t := T)
      fun σ hσ => (Finset.mem_filter.mp hσ).2]
  refine Finset.sum_congr rfl fun τ hτ => Finset.sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have h' : res σ = τ := funext h
    exact ⟨h' ▸ hτ, h'⟩
  · exact fun h v => congrFun h.2 v

/-- The event that all spins in `D` equal `b`. -/
private def pinEvent (D : Finset (ℤ × ℤ × ℤ)) (b : Bool) : Set ((ℤ × ℤ × ℤ) → Bool) :=
  {σ | ∀ v : ↥D, σ v.1 = b}

private lemma pinEvent_local {D S : Finset (ℤ × ℤ × ℤ)} (hD : D ⊆ S) (b : Bool)
    (ω ω' : (ℤ × ℤ × ℤ) → Bool) (h : ∀ z ∈ S, ω z = ω' z) (hω : ω ∈ pinEvent D b) :
    ω' ∈ pinEvent D b :=
  fun v => (h v.1 (hD v.2)).symm.trans (hω v)

/-- The sites of a finite model whose position lies in `D`. -/
private def sitesIn {V : Type} [Fintype V] (pos : V → ℤ × ℤ × ℤ) (D : Finset (ℤ × ℤ × ℤ)) :
    Finset V :=
  Finset.univ.filter fun v => pos v ∈ D

private lemma mem_sitesIn {V : Type} [Fintype V] {pos : V → ℤ × ℤ × ℤ}
    {D : Finset (ℤ × ℤ × ℤ)} {v : V} : v ∈ sitesIn pos D ↔ pos v ∈ D := by
  simp only [sitesIn, Finset.mem_filter, Finset.mem_univ, true_and]

omit [∀ n, DecidableEq (V n)] in
private lemma pin_iff_mem_pinEvent {n N : ℕ} (φ : V n ≃ ↥(PieceA.cubePts (0, 0, 0) N))
    {D : Finset (ℤ × ℤ × ℤ)} (hD : D ⊆ PieceA.cubePts (0, 0, 0) N) (b : Bool)
    (σ : SpinConfig (V n)) (ω : (ℤ × ℤ × ℤ) → Bool) (hω : ∀ v, ω (φ v).1 = σ v) :
    (∀ v : sitesIn (fun v => (φ v).1) D, σ v.1 = b) ↔ ω ∈ pinEvent D b := by
  constructor
  · rintro h ⟨z, hz⟩
    have hv : (φ (φ.symm ⟨z, hD hz⟩)).1 = z := by rw [Equiv.apply_symm_apply]
    have h1 := h ⟨φ.symm ⟨z, hD hz⟩, mem_sitesIn.mpr (hv.symm ▸ hz)⟩
    rw [← hω, hv] at h1
    exact h1
  · intro h v
    rw [← hω]
    exact h ⟨_, mem_sitesIn.mp v.2⟩

/-- The larger of the two oscillations across the pins of `D'` of the normalized increasing pin
weights of `D`. -/
private noncomputable def shellOsc {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
    (D D' : Finset V) : ℝ :=
  max (M.pinOsc (fun σ => if ∀ v : D, σ v.1 = true then
        (∑ τ ∈ pinConfigs D (fun _ => true), M.prob τ)⁻¹ else 0) D')
    (M.pinOsc (fun σ => if ∀ v : D, σ v.1 = false then
        -(∑ τ ∈ pinConfigs D (fun _ => false), M.prob τ)⁻¹ else 0) D')

/-- The difference of normalized joint probabilities appearing in `(3.5)`. -/
private noncomputable def limitOsc (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    (D D' : Finset (ℤ × ℤ × ℤ)) (b : Bool) : ℝ :=
  (μ (pinEvent D b ∩ pinEvent D' true)).toReal /
      ((μ (pinEvent D b)).toReal * (μ (pinEvent D' true)).toReal) -
    (μ (pinEvent D b ∩ pinEvent D' false)).toReal /
      ((μ (pinEvent D b)).toReal * (μ (pinEvent D' false)).toReal)

/-- The first-shell oscillations on the free cubes converge to those of `μ`. -/
private lemma shellOsc_tendsto
    {mods : ∀ n : ℕ, FiniteIsingModel ↥(PieceA.cubePts (0, 0, 0) n)}
    (hconv : MarginalsConverge μ mods)
    (φ : ∀ n, V n ≃ ↥(PieceA.cubePts (0, 0, 0) (n + n₀)))
    (hpos : ∀ D b, 0 < (μ (pinEvent D b)).toReal) (D D' : Finset (ℤ × ℤ × ℤ)) :
    Filter.Tendsto (fun n => shellOsc (comapModel (φ n) (mods (n + n₀)))
        (sitesIn (fun v => (φ n v).1) D) (sitesIn (fun v => (φ n v).1) D'))
      Filter.atTop (nhds (max (limitOsc μ D D' true) (-limitOsc μ D D' false))) := by
  have hpin : ∀ (D : Finset (ℤ × ℤ × ℤ)) (b : Bool), Filter.Tendsto (fun n =>
      ∑ σ ∈ pinConfigs (sitesIn (fun v => (φ n v).1) D) (fun _ => b),
        (comapModel (φ n) (mods (n + n₀))).prob σ) Filter.atTop
      (nhds (μ (pinEvent D b)).toReal) := fun D b =>
    local_event_tendsto hconv φ D (pinEvent D b) (pinEvent_local (Finset.Subset.refl D) b) _
      fun n hD σ ω hω => pin_iff_mem_pinEvent (φ n) hD b σ ω hω
  have hjoint : ∀ b b' : Bool, Filter.Tendsto (fun n =>
      (comapModel (φ n) (mods (n + n₀))).jointMarginalProb (sitesIn (fun v => (φ n v).1) D)
        (sitesIn (fun v => (φ n v).1) D') (fun _ => b) (fun _ => b')) Filter.atTop
      (nhds (μ (pinEvent D b ∩ pinEvent D' b')).toReal) := fun b b' =>
    local_event_tendsto hconv φ (D ∪ D') (pinEvent D b ∩ pinEvent D' b')
      (fun ω ω' h hω => ⟨pinEvent_local Finset.subset_union_left b ω ω' h hω.1,
        pinEvent_local Finset.subset_union_right b' ω ω' h hω.2⟩) _
      fun n hD σ ω hω => and_congr
        (pin_iff_mem_pinEvent (φ n) (Finset.union_subset_left hD) b σ ω hω)
        (pin_iff_mem_pinEvent (φ n) (Finset.union_subset_right hD) b' σ ω hω)
  have hquot : ∀ b b' : Bool, Filter.Tendsto (fun n =>
      (comapModel (φ n) (mods (n + n₀))).condExpect (sitesIn (fun v => (φ n v).1) D')
        (fun _ => b') (fun σ => if ∀ v : sitesIn (fun v => (φ n v).1) D, σ v.1 = b then
          (∑ τ ∈ pinConfigs (sitesIn (fun v => (φ n v).1) D) (fun _ => b),
            (comapModel (φ n) (mods (n + n₀))).prob τ)⁻¹ else 0)) Filter.atTop
      (nhds ((μ (pinEvent D b ∩ pinEvent D' b')).toReal /
        ((μ (pinEvent D b)).toReal * (μ (pinEvent D' b')).toReal))) := by
    intro b b'
    simp only [condExpect_pin]
    have h := (((hpin D b).inv₀ (hpos D b).ne').mul (hjoint b b')).div (hpin D' b')
      (hpos D' b').ne'
    refine h.trans_eq (congrArg nhds ?_)
    rw [inv_mul_eq_div, div_div]
  refine Filter.Tendsto.max ((hquot true true).sub (hquot true false)) ?_
  have hneg := ((hquot false true).sub (hquot false false)).neg
  refine hneg.congr fun n => ?_
  unfold FiniteIsingModel.pinOsc
  simp only [condExpect_pin]
  ring

/-- Translation invariance on finite cylinders gives translation invariance of two-pin events. -/
private lemma pinEvent_shift
    (htrans : ∀ (shift : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
      (μ {σ | ∀ v : ↥S, σ (v.1.1 + shift.1, v.1.2.1 + shift.2.1, v.1.2.2 + shift.2.2) =
        τ v}).toReal = (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal)
    (D D' Ds Ds' : Finset (ℤ × ℤ × ℤ)) (shift : ℤ × ℤ × ℤ)
    (hD : ∀ v, v ∈ D ↔ (v.1 + shift.1, v.2.1 + shift.2.1, v.2.2 + shift.2.2) ∈ Ds)
    (hD' : ∀ v, v ∈ D' ↔ (v.1 + shift.1, v.2.1 + shift.2.1, v.2.2 + shift.2.2) ∈ Ds')
    (b b' : Bool) :
    (μ (pinEvent Ds b ∩ pinEvent Ds' b')).toReal = (μ (pinEvent D b ∩ pinEvent D' b')).toReal := by
  obtain ⟨T, hT⟩ := local_event_eq_preimage (D ∪ D') (pinEvent D b ∩ pinEvent D' b')
    fun ω ω' h hω => ⟨pinEvent_local Finset.subset_union_left b ω ω' h hω.1,
      pinEvent_local Finset.subset_union_right b' ω ω' h hω.2⟩
  let mv : ((ℤ × ℤ × ℤ) → Bool) → (ℤ × ℤ × ℤ) → Bool :=
    fun ω v => ω (v.1 + shift.1, v.2.1 + shift.2.1, v.2.2 + shift.2.2)
  have hback : ∀ z : ℤ × ℤ × ℤ, ((z.1 - shift.1) + shift.1, (z.2.1 - shift.2.1) + shift.2.1,
      (z.2.2 - shift.2.2) + shift.2.2) = z := fun z => by simp only [sub_add_cancel, Prod.mk.eta]
  have hshift : ∀ (F Fs : Finset (ℤ × ℤ × ℤ)) (c : Bool),
      (∀ v, v ∈ F ↔ (v.1 + shift.1, v.2.1 + shift.2.1, v.2.2 + shift.2.2) ∈ Fs) →
      ∀ ω, ω ∈ pinEvent Fs c ↔ mv ω ∈ pinEvent F c := by
    intro F Fs c hF ω
    constructor
    · exact fun h v => h ⟨_, (hF v.1).mp v.2⟩
    · rintro h ⟨z, hz⟩
      have h1 := h ⟨(z.1 - shift.1, z.2.1 - shift.2.1, z.2.2 - shift.2.2),
        (hF _).mpr ((hback z).symm ▸ hz)⟩
      dsimp only [mv] at h1
      rwa [hback z] at h1
  have h1 : pinEvent D b ∩ pinEvent D' b' =
      (fun (ω : (ℤ × ℤ × ℤ) → Bool) (v : ↥(D ∪ D')) => ω v.1) ⁻¹' ↑T :=
    Set.ext fun ω => (hT ω).symm
  have h2 : pinEvent Ds b ∩ pinEvent Ds' b' =
      (fun (ω : (ℤ × ℤ × ℤ) → Bool) (v : ↥(D ∪ D')) => mv ω v.1) ⁻¹' ↑T :=
    Set.ext fun ω => (and_congr (hshift D Ds b hD ω) (hshift D' Ds' b' hD' ω)).trans
      (hT (mv ω)).symm
  have hmeas : Measurable (fun (ω : (ℤ × ℤ × ℤ) → Bool) (v : ↥(D ∪ D')) => mv ω v.1) :=
    Measurable.of_eval fun v => measurable_pi_apply _
  rw [h1, h2, toReal_preimage_sum _ hmeas, toReal_preimage_sum _ (measurable_restrict _)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine Eq.trans (congrArg (fun E => (μ E).toReal) (Set.ext fun ω => ?_))
    ((htrans shift (D ∪ D') τ).trans
      (congrArg (fun E => (μ E).toReal) (Set.ext fun ω => ?_)))
  · exact funext_iff
  · exact funext_iff.symm

end Limits

/-! ### Part 3: the patch tree on `ℤ³` -/

private lemma eucl_eq_dist' (u v : ℤ × ℤ × ℤ) :
    eucl(u, v) = dist (!₂[(u.1 : ℝ), (u.2.1 : ℝ), (u.2.2 : ℝ)] : EuclideanSpace ℝ (Fin 3))
      !₂[(v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ)] := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]

private lemma eucl_tri (u v w : ℤ × ℤ × ℤ) : eucl(u, w) ≤ eucl(u, v) + eucl(v, w) := by
  rw [eucl_eq_dist', eucl_eq_dist', eucl_eq_dist']
  exact dist_triangle _ _ _

private lemma eucl_symm (u v : ℤ × ℤ × ℤ) : eucl(u, v) = eucl(v, u) := by
  rw [eucl_eq_dist', eucl_eq_dist', dist_comm]

/-- Nearest neighbors are at Euclidean distance at most one. -/
private lemma eucl_le_one_of_latt {u v : ℤ × ℤ × ℤ} (h : latt(u, v) = 1) : eucl(u, v) ≤ 1 := by
  have h1 := abs_nonneg (u.1 - v.1)
  have h2 := abs_nonneg (u.2.1 - v.2.1)
  have h3 := abs_nonneg (u.2.2 - v.2.2)
  refine Real.sqrt_le_one.mpr ?_
  have hint : (u.1 - v.1) ^ 2 + (u.2.1 - v.2.1) ^ 2 + (u.2.2 - v.2.2) ^ 2 ≤ 1 := by
    rw [← sq_abs (u.1 - v.1), ← sq_abs (u.2.1 - v.2.1), ← sq_abs (u.2.2 - v.2.2)]
    nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h2 h3]
  exact_mod_cast hint

/-- A site of the cube of radius `r` about `c` is at Euclidean distance at most `√3 r` from `c`. -/
private lemma eucl_le_of_mem_cubePts {c y : ℤ × ℤ × ℤ} {r : ℕ} (hy : y ∈ PieceA.cubePts c r) :
    eucl(y, c) ≤ Real.sqrt 3 * (r : ℝ) := by
  have hsq : ∀ t : ℤ, |t| ≤ (r : ℤ) → (t : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := fun t ht => by
    exact_mod_cast sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  obtain ⟨h1, h2, h3⟩ := PieceA.mem_cubePts.mp hy
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith [hsq _ h1, hsq _ h2, hsq _ h3]

/-- A site at Euclidean distance less than `t + 1` from `c` lies in the cube of radius `⌊t⌋ + 1`. -/
private lemma mem_cubePts_of_eucl_lt {c y : ℤ × ℤ × ℤ} {t : ℝ}
    (hy : eucl(y, c) < t + 1) : y ∈ PieceA.cubePts c (Nat.floor t + 1) := by
  have h1 := sq_nonneg ((y.1 - c.1 : ℤ) : ℝ)
  have h2 := sq_nonneg ((y.2.1 - c.2.1 : ℤ) : ℝ)
  have h3 := sq_nonneg ((y.2.2 - c.2.2 : ℤ) : ℝ)
  have hcoord : ∀ s : ℤ, |(s : ℝ)| ≤ eucl(y, c) → |s| ≤ ((Nat.floor t + 1 : ℕ) : ℤ) := by
    intro s hs
    have hlt : ((|s| : ℤ) : ℝ) < ((Nat.floor t + 2 : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one t
      rw [Int.cast_abs]
      push_cast
      linarith
    have hlt' : |s| < ((Nat.floor t + 2 : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at hlt' ⊢
    linarith
  refine PieceA.mem_cubePts.mpr ⟨hcoord _ ?_, hcoord _ ?_, hcoord _ ?_⟩ <;>
    refine Real.abs_le_sqrt ?_ <;> linarith

/-- Clause 1 of P4 at one center `c`, with the shells described by their distance to `c`. -/
private lemma exists_shell_patches {R a σ : ℕ} {ρ lam : ℝ} (c : ℤ × ℤ × ℤ)
    (hR : 3 ≤ R) (ha : 1 ≤ a) (hσ : 1 ≤ σ) (hρ0 : 0 < ρ) (hρ4 : ρ < 1 / 4) (hlam : 0 < lam)
    (halo : lam / 2 * (R : ℝ) ≤ (a : ℝ)) (hahi : Real.sqrt 3 * (a : ℝ) ≤ ρ * (σ : ℝ) * (R : ℝ)) :
    ∃ (p₁ p₂ : ℕ) (inPat : Fin p₁ → Finset (ℤ × ℤ × ℤ)) (outPat : Fin p₂ → Finset (ℤ × ℤ × ℤ))
      (w₁ : Fin p₁ → ℤ × ℤ × ℤ) (w₂ : Fin p₂ → ℤ × ℤ × ℤ),
      (p₁ : ℝ) ≤ (6 / lam + 1) ^ 3 * (σ : ℝ) ^ 3 ∧
      (p₂ : ℝ) ≤ (8 / lam + 1) ^ 3 * (σ : ℝ) ^ 3 ∧
      (∀ i j, i ≠ j → Disjoint (inPat i) (inPat j)) ∧
      (∀ i j, i ≠ j → Disjoint (outPat i) (outPat j)) ∧
      (∀ y, (∃ i, y ∈ inPat i) ↔ (σ : ℝ) * (R : ℝ) ≤ eucl(y, c) ∧
        eucl(y, c) < (σ : ℝ) * (R : ℝ) + 1) ∧
      (∀ y, (∃ j, y ∈ outPat j) ↔ (1 + ρ) * (σ : ℝ) * (R : ℝ) ≤ eucl(y, c) ∧
        eucl(y, c) < (1 + ρ) * (σ : ℝ) * (R : ℝ) + 1) ∧
      (∀ i, inPat i ⊆ PieceA.cubePts (w₁ i) a) ∧
      (∀ i, (σ : ℝ) * (R : ℝ) ≤ eucl(w₁ i, c)) ∧
      (∀ j, outPat j ⊆ PieceA.cubePts (w₂ j) a) ∧
      (∀ j, eucl(w₂ j, c) < (1 + 2 * ρ) * (σ : ℝ) * (R : ℝ)) ∧
      (∀ u u' v, eucl(u, c) < (σ : ℝ) * (R : ℝ) + 1 → eucl(u', c) < (σ : ℝ) * (R : ℝ) + 1 →
        eucl(v, c) < (σ : ℝ) * (R : ℝ) + 1 → ∀ j, ∀ y ∈ outPat j,
        eucl(u, u') ≤ 4 / ((1 - 1 / Real.sqrt 3) * ρ) * eucl(v, y)) := by
  obtain ⟨⟨p₁, p₂, inPat, outPat, w₁, w₂, hd1, hd2, hu1, hu2, ⟨_, hp1⟩, ⟨_, hp2⟩, h1, h2⟩,
    _, _, _, hκ⟩ := sec3_group2_p4_two_shell_tree_and_general_b_step_proof.1 R a σ ρ lam c
      hR ha hσ hρ0 hρ4 hlam halo hahi
  have hball : ∀ y, eucl(y, c) < (σ : ℝ) * (R : ℝ) + 1 →
      y ∈ (PieceA.cubePts c (σ * R + 1)).filter
        (fun y => eucl(y, c) < (σ : ℝ) * (R : ℝ) + 1) := by
    intro y hy
    refine Finset.mem_filter.mpr ⟨?_, hy⟩
    have h := mem_cubePts_of_eucl_lt hy
    rwa [show Nat.floor ((σ : ℝ) * (R : ℝ)) = σ * R by
      rw [← Nat.cast_mul, Nat.floor_natCast]] at h
  have hmem1 : ∀ y, (∃ i, y ∈ inPat i) ↔ (σ : ℝ) * (R : ℝ) ≤ eucl(y, c) ∧
      eucl(y, c) < (σ : ℝ) * (R : ℝ) + 1 := by
    intro y
    have hiff : (∃ i, y ∈ inPat i) ↔ y ∈ Finset.univ.biUnion inPat := by simp
    rw [hiff, hu1]
    constructor
    · intro hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
      exact ⟨hy2, (Finset.mem_filter.mp hy1).2⟩
    · exact fun hy => Finset.mem_filter.mpr ⟨hball y hy.2, hy.1⟩
  have hmem2 : ∀ y, y ∈ Finset.univ.biUnion outPat ↔ (1 + ρ) * (σ : ℝ) * (R : ℝ) ≤ eucl(y, c) ∧
      eucl(y, c) < (1 + ρ) * (σ : ℝ) * (R : ℝ) + 1 := by
    intro y
    rw [hu2]
    constructor
    · intro hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
      exact ⟨hy2, (Finset.mem_filter.mp hy1).2⟩
    · exact fun hy => Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_cubePts_of_eucl_lt hy.2, hy.2⟩, hy.1⟩
  refine ⟨p₁, p₂, inPat, outPat, w₁, w₂, hp1, hp2, hd1, hd2, hmem1, fun y => ?_,
    fun i => (h1 i).2.2.1, fun i => (h1 i).2.2.2, fun j => (h2 j).2.2.1, fun j => (h2 j).2.2.2,
    fun u u' v hu hu' hv j y hy => ?_⟩
  · rw [← hmem2 y]
    simp
  · refine hκ u (hball u hu) u' (hball u' hu') v (hball v hv) y ?_
    exact hu2 ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hy⟩

/-- The patch tree of Section 3.3 on `ℤ³`, at scale `σ` with mesh `a`, for the box `Q_{⌈b R⌉}(x)`
and a finite far set `U`: the first separating cube with its patches, and a finite type of nodes
with their two shells, their children and their distance labels. -/
private structure PatchTree (R a σ : ℕ) (ρ lam b d₀ : ℝ) (x : ℤ × ℤ × ℤ)
    (U : Finset (ℤ × ℤ × ℤ)) where
  /-- Nodes of the tree. -/
  Node : Type
  fin : Fintype Node
  /-- Lower bound for the distance from the center of a node to `U`, in units of `R`. -/
  label : Node → ℝ
  center : Node → ℤ × ℤ × ℤ
  /-- Radius of the first separating cube. -/
  r₀ : ℕ
  m₀ : ℕ
  pat₀ : Fin m₀ → Finset (ℤ × ℤ × ℤ)
  root : Fin m₀ → Node
  m₀_le : (m₀ : ℝ) ≤ 6 * (12 * (b + 2) / lam + 1) ^ 2
  pat₀_disj : ∀ i j, i ≠ j → Disjoint (pat₀ i) (pat₀ j)
  mem_pat₀ : ∀ y, (∃ j, y ∈ pat₀ j) ↔ y ∈ PieceA.cubeFaces x r₀
  pat₀_sub : ∀ j, pat₀ j ⊆ PieceA.cubePts (center (root j)) a
  label_root : ∀ j, label (root j) = d₀
  box_sub : PieceA.cubePts x (Nat.ceil (b * (R : ℝ))) ⊆ PieceA.cubeInt x r₀
  sep₀ : ∀ u ∈ PieceA.cubeInt x r₀, ∀ v : ℤ × ℤ × ℤ, latt(u, v) = 1 → v ∈ PieceA.cubePts x r₀
  ratio₀ : ∀ u ∈ PieceA.cubePts x (Nat.ceil (b * (R : ℝ))),
    ∀ u' ∈ PieceA.cubePts x (Nat.ceil (b * (R : ℝ))),
    ∀ w ∈ PieceA.cubePts x (Nat.ceil (b * (R : ℝ))), ∀ v ∈ PieceA.cubeFaces x r₀,
      eucl(u, u') ≤ Real.sqrt 3 * eucl(w, v)
  far₀ : ∀ y ∈ U, y ∉ PieceA.cubePts x r₀
  p₁ : Node → ℕ
  p₂ : Node → ℕ
  inPat : ∀ z, Fin (p₁ z) → Finset (ℤ × ℤ × ℤ)
  outPat : ∀ z, Fin (p₂ z) → Finset (ℤ × ℤ × ℤ)
  w₁ : ∀ z, Fin (p₁ z) → ℤ × ℤ × ℤ
  p₁_le : ∀ z, (p₁ z : ℝ) ≤ (6 / lam + 1) ^ 3 * (σ : ℝ) ^ 3
  p₂_le : ∀ z, (p₂ z : ℝ) ≤ (8 / lam + 1) ^ 3 * (σ : ℝ) ^ 3
  inPat_disj : ∀ z i j, i ≠ j → Disjoint (inPat z i) (inPat z j)
  outPat_disj : ∀ z i j, i ≠ j → Disjoint (outPat z i) (outPat z j)
  mem_inPat : ∀ z y, (∃ i, y ∈ inPat z i) ↔ (σ : ℝ) * (R : ℝ) ≤ eucl(y, center z) ∧
    eucl(y, center z) < (σ : ℝ) * (R : ℝ) + 1
  mem_outPat : ∀ z y, (∃ j, y ∈ outPat z j) ↔ (1 + ρ) * (σ : ℝ) * (R : ℝ) ≤ eucl(y, center z) ∧
    eucl(y, center z) < (1 + ρ) * (σ : ℝ) * (R : ℝ) + 1
  inPat_sub : ∀ z i, inPat z i ⊆ PieceA.cubePts (w₁ z i) a
  w₁_far : ∀ z i, (σ : ℝ) * (R : ℝ) ≤ eucl(w₁ z i, center z)
  ratio : ∀ z u u' v, eucl(u, center z) < (σ : ℝ) * (R : ℝ) + 1 →
    eucl(u', center z) < (σ : ℝ) * (R : ℝ) + 1 → eucl(v, center z) < (σ : ℝ) * (R : ℝ) + 1 →
    ∀ j, ∀ y ∈ outPat z j, eucl(u, u') ≤ 4 / ((1 - 1 / Real.sqrt 3) * ρ) * eucl(v, y)
  far : ∀ z, 2 * (σ : ℝ) ≤ label z → ∀ y ∈ U,
    (1 + ρ) * (σ : ℝ) * (R : ℝ) + 1 ≤ eucl(y, center z)
  last : ∀ z, (1 - 2 * ρ) * (σ : ℝ) ≤ label z → ∀ y ∈ U, ∀ v ∈ PieceA.cubePts (center z) a,
    0 < eucl(v, y) ∧ ∀ u ∈ PieceA.cubePts (center z) a, ∀ u' ∈ PieceA.cubePts (center z) a,
      eucl(u, u') ≤ 2 * eucl(v, y)
  child : ∀ z, 2 * (σ : ℝ) ≤ label z → ∃ next : Fin (p₂ z) → Node, ∀ j,
    outPat z j ⊆ PieceA.cubePts (center (next j)) a ∧
      label (next j) = label z - (1 + 2 * ρ) * (σ : ℝ)

/-- The three clauses of P4 produce a patch tree when `U` is far enough from `x`. -/
private lemma exists_patchTree {R a σ : ℕ} {ρ lam b d : ℝ} {x : ℤ × ℤ × ℤ}
    {U : Finset (ℤ × ℤ × ℤ)} (hR : 3 ≤ R) (ha : 1 ≤ a) (hσ : 1 ≤ σ) (hρ0 : 0 < ρ)
    (hρ4 : ρ < 1 / 4) (hlam : 0 < lam) (hb : 0 < b)
    (halo : lam / 2 * (R : ℝ) ≤ (a : ℝ)) (hahi : Real.sqrt 3 * (a : ℝ) ≤ ρ * (σ : ℝ) * (R : ℝ))
    (hU : ∀ y ∈ U, d * (R : ℝ) ≤ eucl(y, x))
    (hd : ((Nat.ceil (3 * Real.sqrt 3 * (b + 1)) + 1 : ℕ) : ℝ) ≤ d) :
    Nonempty (PatchTree R a σ ρ lam b
      (d - ((Nat.ceil (3 * Real.sqrt 3 * (b + 1)) + 1 : ℕ) : ℝ)) x U) := by
  have hR3 : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hσ1 : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  have hs3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' two_pos).mpr (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  choose p₁ p₂ inPat outPat w₁ w₂ hp1 hp2 hd1 hd2 hm1 hm2 hs1 hf1 hs2 hf2 hκ using
    fun c : ℤ × ℤ × ℤ => exists_shell_patches (R := R) (a := a) (σ := σ) (ρ := ρ) (lam := lam) c
      hR ha hσ hρ0 hρ4 hlam halo hahi
  obtain ⟨⟨hbox, _, hsep⟩, ⟨m₀, pat₀, w₀, hpd, hpu, _, hm0, hp0, hshift⟩, _, _, _, hratio⟩ :=
    sec3_group2_p4_two_shell_tree_and_general_b_step_proof.2.1 b lam R a x
      (PieceA.cubePts x (Nat.ceil (b * (R : ℝ)))) hb hlam hR ha halo (Finset.Subset.refl _)
  obtain ⟨Node, hfin, depth, label, center, root, _, hroot, hchild, _, _, hfar, hlast, _⟩ :=
    sec3_group2_p4_two_shell_tree_and_general_b_step_proof.2.2 R a σ m₀ ρ
      (d - ((Nat.ceil (3 * Real.sqrt 3 * (b + 1)) + 1 : ℕ) : ℝ)) U w₀ p₂ w₂ hR hσ hρ0 hρ4 hahi
      (fun r y hy => hshift d y (hU y hy) r) hf2
  refine ⟨⟨Node, hfin, label, center, Nat.ceil (3 * (b + 1) * (R : ℝ)), m₀, pat₀, root, hm0, hpd,
    fun y => ?_, fun j => ?_, fun j => (hroot j).2.2, hbox, fun u hu v huv => ?_, hratio,
    fun y hy hyc => ?_, fun z => p₁ (center z), fun z => p₂ (center z), fun z => inPat (center z),
    fun z => outPat (center z), fun z => w₁ (center z), fun z => hp1 _, fun z => hp2 _,
    fun z => hd1 _, fun z => hd2 _, fun z => hm1 _, fun z => hm2 _, fun z => hs1 _,
    fun z => hf1 _, fun z => hκ _, fun z hz y hy => ?_, fun z hz y hy v hv => ?_,
    fun z hz => ?_⟩⟩
  · have hiff : (∃ j, y ∈ pat₀ j) ↔ y ∈ Finset.univ.biUnion pat₀ := by simp
    rw [hiff, hpu]
    exact Iff.rfl
  · rw [(hroot j).2.1]
    exact (hp0 j).2.2
  · rcases Finset.mem_union.mp (hsep u hu v huv) with h | h
    · exact Finset.mem_of_mem_filter v h
    · exact Finset.mem_of_mem_filter v h
  · have h1 := eucl_le_of_mem_cubePts hyc
    have h2 := hU y hy
    have h3 : ((Nat.ceil (3 * (b + 1) * (R : ℝ)) : ℕ) : ℝ) < 3 * (b + 1) * (R : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h4 := Nat.le_ceil (3 * Real.sqrt 3 * (b + 1))
    push_cast at hd
    have h5 : (3 * Real.sqrt 3 * (b + 1) + 1) * (R : ℝ) ≤ d * (R : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h6 : Real.sqrt 3 * ((Nat.ceil (3 * (b + 1) * (R : ℝ)) : ℕ) : ℝ) <
        Real.sqrt 3 * (3 * (b + 1) * (R : ℝ) + 1) := mul_lt_mul_of_pos_left h3 hs3_pos
    nlinarith
  · by_contra hlt
    refine Finset.disjoint_left.mp (hfar z hz) hy (Finset.mem_filter.mpr ⟨?_, not_le.mp hlt⟩)
    exact mem_cubePts_of_eucl_lt (not_le.mp hlt)
  · obtain ⟨h1, h2⟩ := hlast z hz y hy v hv
    have h1' : 1 / 4 * (σ : ℝ) * (R : ℝ) ≤ eucl(v, y) := h1.trans_eq (eucl_symm y v)
    exact ⟨lt_of_lt_of_le (by positivity) h1', fun u hu u' hu' =>
      (h2 u hu u' hu').trans_eq (congrArg (2 * ·) (eucl_symm y v))⟩
  · obtain ⟨next, hnext⟩ := hchild z hz
    refine ⟨next, fun j => ⟨?_, (hnext j).2⟩⟩
    rw [(hnext j).1]
    exact hs2 (center z) j

/-! ### Part 4: the patch tree inside one finite model -/

/-- The first-shell sum at a node of the patch tree, computed in a finite model. -/
private noncomputable def nodeOsc {R a σ : ℕ} {ρ lam b d₀ : ℝ} {x : ℤ × ℤ × ℤ}
    {U : Finset (ℤ × ℤ × ℤ)} (tree : PatchTree R a σ ρ lam b d₀ x U)
    {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) (pos : V → ℤ × ℤ × ℤ)
    (z : tree.Node) : ℝ :=
  ∑ i : Fin (tree.p₁ z), |shellOsc M (sitesIn pos (PieceA.cubePts (tree.center z) a))
    (sitesIn pos (PieceA.cubePts (tree.w₁ z i) a))|

/-- On one finite nearest-neighbor model satisfying Huang's comparison, the patch tree supplies all
the premises of the finite-tree bridge. Labels are divided by the unit `s₀`. -/
private lemma tree_premises_on_model {R a s s₀ : ℕ} {ρ lam b d₀ : ℝ} {x : ℤ × ℤ × ℤ}
    {U : Finset (ℤ × ℤ × ℤ)} (tree : PatchTree R a (s * s₀) ρ lam b d₀ x U)
    (hs : 1 ≤ s) (hs₀ : 1 ≤ s₀) (hR : 3 ≤ R) (ha : 1 ≤ a) (hρ0 : 0 < ρ) (hρ4 : ρ < 1 / 4)
    (hahi : Real.sqrt 3 * (a : ℝ) ≤ ρ * ((s * s₀ : ℕ) : ℝ) * (R : ℝ))
    {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) (pos : V → ℤ × ℤ × ℤ)
    (hJ : ∀ u v, latt(pos u, pos v) ≠ 1 → M.J u v = 0)
    (c_H : ℝ → ℝ) (hc1 : ∀ κ : ℝ, 0 < κ → 1 ≤ c_H κ)
    (hHuang : ∀ κ : ℝ, 0 < κ → ∀ D S : Finset V, Disjoint D S →
      (∀ u ∈ D, ∀ u' ∈ D, ∀ v ∈ D, ∀ y ∈ S, eucl(pos u, pos u') ≤ κ * eucl(pos v, pos y)) →
      ∀ (e : Bool) (η : SpinConfig S),
        M.condExpect S η (fun σ => if ∀ v : D, σ v.1 = e then
          (∑ ρ' ∈ pinConfigs D (fun _ => e), M.prob ρ')⁻¹ else 0) ≤ c_H κ)
    (B_fin U_fin : Finset V)
    (hB : ∀ v, v ∈ B_fin ↔ pos v ∈ PieceA.cubePts x (Nat.ceil (b * (R : ℝ))))
    (hU : ∀ v, v ∈ U_fin ↔ pos v ∈ U) (C_init c2 d : ℝ) (d_shift : ℕ)
    (hCinit : c_H (Real.sqrt 3) * (6 * (12 * (b + 2) / lam + 1) ^ 2) ≤ C_init)
    (hc2 : c_H (4 / ((1 - 1 / Real.sqrt 3) * ρ)) *
      ((8 / lam + 1) ^ 3 * ((s * s₀ : ℕ) : ℝ) ^ 3) ≤ c2)
    (hd : d - (d_shift : ℝ) ≤ d₀ / (s₀ : ℝ)) (e : Bool) :
    let dist : tree.Node → ℝ := fun z => tree.label z / (s₀ : ℝ)
    ∃ (Outer₀ : Finset V) (B_fam : tree.Node → Finset V)
      (p₀ : ℕ) (V_pat₀ : Fin p₀ → Finset V) (C_idx₀ : Fin p₀ → tree.Node) (H₀ : ℝ),
      U_fin ⊆ Outer₀ ∧
      (∀ j : Fin p₀, V_pat₀ j ⊆ B_fam (C_idx₀ j)) ∧
      (∀ i j : Fin p₀, i ≠ j → Disjoint (V_pat₀ i) (V_pat₀ j)) ∧
      Disjoint Outer₀ (Finset.univ.biUnion V_pat₀) ∧
      Disjoint Outer₀ B_fin ∧
      Disjoint (Finset.univ.biUnion V_pat₀) B_fin ∧
      (∀ x ∈ Outer₀, ∀ y : V, y ∉ Outer₀ ∪ Finset.univ.biUnion V_pat₀ → M.J x y = 0) ∧
      0 ≤ H₀ ∧ H₀ * (p₀ : ℝ) ≤ C_init ∧
      (∀ (eB : Bool) (τ : SpinConfig (Finset.univ.biUnion V_pat₀)),
        M.condExpect (Finset.univ.biUnion V_pat₀) τ
          (fun σ => if ∀ v : B_fin, σ v.1 = eB then
            (∑ ρ' ∈ pinConfigs B_fin (fun _ => eB), M.prob ρ')⁻¹ else 0) ≤ H₀) ∧
      (∀ j : Fin p₀, d - (d_shift : ℝ) ≤ dist (C_idx₀ j)) ∧
      (∀ z : tree.Node, (1 - 2 * ρ) * (s : ℝ) ≤ dist z →
        let pUe : ℝ := ∑ ρ' ∈ pinConfigs U_fin (fun _ => e), M.prob ρ'
        let W : SpinConfig V → ℝ :=
          fun σ => spinVal e * (if ∀ u : U_fin, σ u.1 = e then 1 else 0) / pUe
        M.pinOsc W (B_fam z) ≤ c_H 2) ∧
      (∀ z : tree.Node, 2 * (s : ℝ) ≤ dist z →
        ∃ (Int E_set Outer : Finset V)
          (p₁ : ℕ) (U_p B_cube : Fin p₁ → Finset V)
          (p₂ : ℕ) (V_pat : Fin p₂ → Finset V)
          (C_idx : Fin p₂ → tree.Node) (H : ℝ),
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
                   else 0) (B_cube i))) ≤ nodeOsc tree M pos z ∧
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
          (∀ j : Fin p₂, dist z - (1 + 2 * ρ) * (s : ℝ) ≤ dist (C_idx j))) := by
  classical
  intro dist
  have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast hs₀
  have hσ : 1 ≤ s * s₀ := Nat.mul_pos hs hs₀
  have hcast : ((s * s₀ : ℕ) : ℝ) = (s : ℝ) * (s₀ : ℝ) := Nat.cast_mul s s₀
  have hσR : (0 : ℝ) < ((s * s₀ : ℕ) : ℝ) * (R : ℝ) := by
    have h1 : (0 : ℝ) < ((s * s₀ : ℕ) : ℝ) := by exact_mod_cast hσ
    have h2 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) hR
    exact mul_pos h1 h2
  -- the mesh separates the two shells of a node
  have ha3 : 1 ≤ Real.sqrt 3 * (a : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    have h2 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hgap : ((s * s₀ : ℕ) : ℝ) * (R : ℝ) + 1 ≤ (1 + ρ) * ((s * s₀ : ℕ) : ℝ) * (R : ℝ) := by
    linarith
  have hκ : 0 < 4 / ((1 - 1 / Real.sqrt 3) * ρ) := by
    have h1 : 1 / Real.sqrt 3 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      exact (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    have h2 : 0 < 1 - 1 / Real.sqrt 3 := by linarith
    positivity
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hnear : ∀ {u v : V}, M.J u v ≠ 0 → latt(pos u, pos v) = 1 := fun {u v} h => by
    by_contra hne
    exact h (hJ u v hne)
  have hU3 : ∀ {n : ℕ} (F : Fin n → Finset (ℤ × ℤ × ℤ)) (v : V),
      v ∈ Finset.univ.biUnion (fun j => sitesIn pos (F j)) ↔ ∃ j, pos v ∈ F j := by
    intro n F v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_sitesIn]
  have hcubeInt : ∀ {y : ℤ × ℤ × ℤ}, y ∈ PieceA.cubeInt x tree.r₀ → y ∈ PieceA.cubePts x tree.r₀ :=
    fun h => PieceA.mem_cubePts_iff_int_or_faces.mpr (Or.inl h)
  have hfaces : ∀ {y : ℤ × ℤ × ℤ}, y ∈ PieceA.cubeFaces x tree.r₀ →
      y ∈ PieceA.cubePts x tree.r₀ :=
    fun h => PieceA.mem_cubePts_iff_int_or_faces.mpr (Or.inr h)
  have hlabel : ∀ (t : ℝ) (z : tree.Node), t * (s : ℝ) ≤ dist z →
      t * ((s * s₀ : ℕ) : ℝ) ≤ tree.label z := by
    intro t z hz
    have h := (le_div_iff₀ hs₀_pos).mp hz
    rw [hcast, ← mul_assoc]
    exact h
  refine ⟨Finset.univ.filter (fun v => pos v ∉ PieceA.cubePts x tree.r₀),
    fun z => sitesIn pos (PieceA.cubePts (tree.center z) a), tree.m₀,
    fun j => sitesIn pos (tree.pat₀ j), tree.root, c_H (Real.sqrt 3), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, tree.far₀ _ ((hU v).mp hv)⟩
  · exact fun j v hv => mem_sitesIn.mpr (tree.pat₀_sub j (mem_sitesIn.mp hv))
  · exact fun i j hij => Finset.disjoint_left.mpr fun v hv hv' =>
      Finset.disjoint_left.mp (tree.pat₀_disj i j hij) (mem_sitesIn.mp hv) (mem_sitesIn.mp hv')
  · refine Finset.disjoint_left.mpr fun v hv hv' => (Finset.mem_filter.mp hv).2 ?_
    exact hfaces ((tree.mem_pat₀ _).mp ((hU3 _ v).mp hv'))
  · refine Finset.disjoint_left.mpr fun v hv hv' => (Finset.mem_filter.mp hv).2 ?_
    exact hcubeInt (tree.box_sub ((hB v).mp hv'))
  · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    exact PieceA.cubeInt_disjoint_faces (tree.box_sub ((hB v).mp hv'))
      ((tree.mem_pat₀ _).mp ((hU3 _ v).mp hv))
  · intro u hu v hv
    by_contra hne
    rw [Finset.mem_union, not_or] at hv
    have hv1 : pos v ∈ PieceA.cubePts x tree.r₀ := by
      by_contra hn
      exact hv.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hn⟩)
    rcases PieceA.mem_cubePts_iff_int_or_faces.mp hv1 with hint | hf
    · have hvu : latt(pos v, pos u) = 1 := hnear (M.J_symm u v ▸ hne)
      exact (Finset.mem_filter.mp hu).2 (tree.sep₀ _ hint _ hvu)
    · exact hv.2 ((hU3 _ v).mpr ((tree.mem_pat₀ _).mpr hf))
  · exact zero_le_one.trans (hc1 _ h3)
  · exact (mul_le_mul_of_nonneg_left tree.m₀_le (zero_le_one.trans (hc1 _ h3))).trans hCinit
  · refine hHuang _ h3 B_fin _ ?_ fun u hu u' hu' v hv y hy => ?_
    · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      exact PieceA.cubeInt_disjoint_faces (tree.box_sub ((hB v).mp hv))
        ((tree.mem_pat₀ _).mp ((hU3 _ v).mp hv'))
    · exact tree.ratio₀ _ ((hB u).mp hu) _ ((hB u').mp hu') _ ((hB v).mp hv) _
        ((tree.mem_pat₀ _).mp ((hU3 _ y).mp hy))
  · intro j
    dsimp only [dist]
    rw [tree.label_root j]
    exact hd
  · intro z hz
    refine pinOsc_extremal_le M _ U_fin e (c_H 2) fun b' η => ?_
    have hlast := tree.last z (hlabel _ z hz)
    refine hHuang 2 two_pos _ U_fin ?_ (fun u hu u' hu' v hv y hy => ?_) b' η
    · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      have h := (hlast _ ((hU v).mp hv') _ (mem_sitesIn.mp hv)).1
      simp at h
    · exact (hlast _ ((hU y).mp hy) _ (mem_sitesIn.mp hv)).2 _ (mem_sitesIn.mp hu) _
        (mem_sitesIn.mp hu')
  · intro z hz
    have hz' := hlabel _ z hz
    obtain ⟨next, hnext⟩ := tree.child z hz'
    have hin : ∀ v, v ∈ Finset.univ.biUnion (fun i => sitesIn pos (tree.inPat z i)) ↔ _ :=
      fun v => (hU3 (tree.inPat z) v).trans (tree.mem_inPat z (pos v))
    have hout : ∀ v, v ∈ Finset.univ.biUnion (fun j => sitesIn pos (tree.outPat z j)) ↔ _ :=
      fun v => (hU3 (tree.outPat z) v).trans (tree.mem_outPat z (pos v))
    refine ⟨Finset.univ.filter fun v => eucl(pos v, tree.center z) < ((s * s₀ : ℕ) : ℝ) * (R : ℝ),
      Finset.univ.filter fun v => eucl(pos v, tree.center z) < ((s * s₀ : ℕ) : ℝ) * (R : ℝ) + 1,
      Finset.univ.filter fun v =>
        (1 + ρ) * ((s * s₀ : ℕ) : ℝ) * (R : ℝ) + 1 ≤ eucl(pos v, tree.center z),
      tree.p₁ z, fun i => sitesIn pos (tree.inPat z i),
      fun i => sitesIn pos (PieceA.cubePts (tree.w₁ z i) a), tree.p₂ z,
      fun j => sitesIn pos (tree.outPat z j), next, c_H (4 / ((1 - 1 / Real.sqrt 3) * ρ)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      have h1 := eucl_le_of_mem_cubePts (mem_sitesIn.mp hv)
      have h2 : ρ * (((s * s₀ : ℕ) : ℝ) * (R : ℝ)) < 1 * (((s * s₀ : ℕ) : ℝ) * (R : ℝ)) :=
        mul_lt_mul_of_pos_right (by linarith) hσR
      linarith
    · intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      linarith [(Finset.mem_filter.mp hv).2]
    · exact fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        tree.far z hz' _ ((hU v).mp hv)⟩
    · exact fun i v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        ((tree.mem_inPat z _).mp ⟨i, mem_sitesIn.mp hv⟩).2⟩
    · exact fun i v hv => mem_sitesIn.mpr (tree.inPat_sub z i (mem_sitesIn.mp hv))
    · exact fun i j hij => Finset.disjoint_left.mpr fun v hv hv' =>
        Finset.disjoint_left.mp (tree.inPat_disj z i j hij) (mem_sitesIn.mp hv)
          (mem_sitesIn.mp hv')
    · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      exact absurd (Finset.mem_filter.mp hv).2 (not_lt.mpr ((hin v).mp hv').1)
    · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      linarith [(Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hv').2]
    · intro u hu v hv
      by_contra hne
      rw [Finset.mem_union, not_or, hin v] at hv
      have h1 := (Finset.mem_filter.mp hu).2
      have h2 : ((s * s₀ : ℕ) : ℝ) * (R : ℝ) ≤ eucl(pos v, tree.center z) := by
        by_contra hn
        exact hv.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, not_le.mp hn⟩)
      have h3 := eucl_tri (pos v) (pos u) (tree.center z)
      have h4 := eucl_le_one_of_latt (hnear hne)
      rw [eucl_symm] at h4
      exact hv.2 ⟨h2, by linarith⟩
    · exact Finset.sum_le_sum fun i _ => le_abs_self _
    · exact zero_le_one.trans (hc1 _ hκ)
    · exact (mul_le_mul_of_nonneg_left (tree.p₂_le z) (zero_le_one.trans (hc1 _ hκ))).trans hc2
    · exact fun j v hv => mem_sitesIn.mpr ((hnext j).1 (mem_sitesIn.mp hv))
    · exact fun i j hij => Finset.disjoint_left.mpr fun v hv hv' =>
        Finset.disjoint_left.mp (tree.outPat_disj z i j hij) (mem_sitesIn.mp hv)
          (mem_sitesIn.mp hv')
    · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      exact absurd (Finset.mem_filter.mp hv).2 (not_le.mpr ((hout v).mp hv').2)
    · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      linarith [(Finset.mem_filter.mp hv').2, ((hout v).mp hv).1]
    · intro u hu v hv
      by_contra hne
      rw [Finset.mem_union, not_or, hout v] at hv
      have h1 := (Finset.mem_filter.mp hu).2
      have h2 : eucl(pos v, tree.center z) < (1 + ρ) * ((s * s₀ : ℕ) : ℝ) * (R : ℝ) + 1 := by
        by_contra hn
        exact hv.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, not_lt.mp hn⟩)
      have h3 := eucl_tri (pos u) (pos v) (tree.center z)
      have h4 := eucl_le_one_of_latt (hnear hne)
      exact hv.2 ⟨by linarith, h2⟩
    · refine hHuang _ hκ _ _ ?_ fun u hu u' hu' v hv y hy => ?_
      · refine Finset.disjoint_left.mpr fun v hv hv' => ?_
        linarith [(Finset.mem_filter.mp hv).2, ((hout v).mp hv').1]
      · obtain ⟨j, hj⟩ := (hU3 _ y).mp hy
        exact tree.ratio z _ _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hu').2
          (Finset.mem_filter.mp hv).2 j _ hj
    · intro j
      dsimp only [dist]
      rw [(hnext j).2, hcast, sub_div, ← mul_assoc, mul_div_cancel_right₀ _ hs₀_pos.ne']

/-! ### Part 5: relabelling, the joint law, and the limiting first-shell bound -/

/-- The cube `Q ⊇ B ∪ U` as the disjoint union of `B`, `U` and the remaining sites. -/
private lemma exists_relabel {B U Q : Finset (ℤ × ℤ × ℤ)} (hBU : Disjoint B U) (hQ : B ∪ U ⊆ Q) :
    ∃ φ : (↥B ⊕ ↥U ⊕ ↥(Q \ (B ∪ U))) ≃ ↥Q,
      (∀ v, (φ (Sum.inl v)).1 = v.1) ∧ (∀ v, (φ (Sum.inr (Sum.inl v))).1 = v.1) ∧
      ∀ v, (φ (Sum.inr (Sum.inr v))).1 = v.1 := by
  let f : (↥B ⊕ ↥U ⊕ ↥(Q \ (B ∪ U))) → ↥Q :=
    Sum.elim (fun v => ⟨v.1, hQ (Finset.mem_union_left U v.2)⟩)
      (Sum.elim (fun v => ⟨v.1, hQ (Finset.mem_union_right B v.2)⟩)
        fun v => ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩)
  have hinj : Function.Injective f := by
    have hBU' : ∀ (v : ↥B) (w : ↥U), v.1 ≠ w.1 := fun v w h =>
      Finset.disjoint_left.mp hBU v.2 (h ▸ w.2)
    have hBE : ∀ (v : ↥B) (w : ↥(Q \ (B ∪ U))), v.1 ≠ w.1 := fun v w h =>
      (Finset.mem_sdiff.mp w.2).2 (h ▸ Finset.mem_union_left U v.2)
    have hUE : ∀ (v : ↥U) (w : ↥(Q \ (B ∪ U))), v.1 ≠ w.1 := fun v w h =>
      (Finset.mem_sdiff.mp w.2).2 (h ▸ Finset.mem_union_right B v.2)
    rintro (v | v | v) (w | w | w) h <;> have h' := congrArg Subtype.val h <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr] at h'
    · exact congrArg Sum.inl (Subtype.ext h')
    · exact absurd h' (hBU' v w)
    · exact absurd h' (hBE v w)
    · exact absurd h'.symm (hBU' w v)
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h')
    · exact absurd h' (hUE v w)
    · exact absurd h'.symm (hBE w v)
    · exact absurd h'.symm (hUE w v)
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h')
  have hsurj : Function.Surjective f := by
    rintro ⟨z, hz⟩
    by_cases hB : z ∈ B
    · exact ⟨Sum.inl ⟨z, hB⟩, rfl⟩
    · by_cases hU : z ∈ U
      · exact ⟨Sum.inr (Sum.inl ⟨z, hU⟩), rfl⟩
      · exact ⟨Sum.inr (Sum.inr ⟨z, Finset.mem_sdiff.mpr
          ⟨hz, fun h => (Finset.mem_union.mp h).elim hB hU⟩⟩), rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The joint law of the spins in two disjoint finite sets. -/
private lemma exists_jointDist (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure μ]
    (hpos : ∀ (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
      0 < (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal)
    {B U : Finset (ℤ × ℤ × ℤ)} (hBU : Disjoint B U) :
    ∃ law : FiniteJointDist (SpinConfig ↥B) (SpinConfig ↥U),
      (∀ i j, law.p i j =
        (μ ({σ | ∀ v : ↥B, σ v.1 = i v} ∩ {σ | ∀ v : ↥U, σ v.1 = j v})).toReal) ∧
      (∀ Af Df, (μ ({σ | (fun v : ↥B => σ v.1) ∈ Af} ∩
        {σ | (fun v : ↥U => σ v.1) ∈ Df})).toReal = law.jointProb Af Df) ∧
      (∀ Af, (μ {σ | (fun v : ↥B => σ v.1) ∈ Af}).toReal = law.margA Af) ∧
      ∀ Df, (μ {σ | (fun v : ↥U => σ v.1) ∈ Df}).toReal = law.margB Df := by
  let read : ((ℤ × ℤ × ℤ) → Bool) → SpinConfig ↥B × SpinConfig ↥U :=
    fun σ => (fun v => σ v.1, fun v => σ v.1)
  have hread : Measurable read := (measurable_restrict B).prodMk (measurable_restrict U)
  let p : SpinConfig ↥B → SpinConfig ↥U → ℝ := fun i j =>
    (μ ({σ | ∀ v : ↥B, σ v.1 = i v} ∩ {σ | ∀ v : ↥U, σ v.1 = j v})).toReal
  have hsum : ∀ Af Df, (μ ({σ | (fun v : ↥B => σ v.1) ∈ Af} ∩
      {σ | (fun v : ↥U => σ v.1) ∈ Df})).toReal = ∑ i ∈ Af, ∑ j ∈ Df, p i j := by
    intro Af Df
    have hset : {σ : (ℤ × ℤ × ℤ) → Bool | (fun v : ↥B => σ v.1) ∈ Af} ∩
        {σ | (fun v : ↥U => σ v.1) ∈ Df} = read ⁻¹' ↑(Af ×ˢ Df) := by
      ext σ
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe,
        Finset.mem_product, read]
    rw [hset, toReal_preimage_sum read hread, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (fun E => (μ E).toReal) (Set.ext fun σ => ?_)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      Prod.mk.injEq, funext_iff, read]
  have huniv : ∀ S : Finset (ℤ × ℤ × ℤ), {σ : (ℤ × ℤ × ℤ) → Bool |
      (fun v : ↥S => σ v.1) ∈ (Finset.univ : Finset (SpinConfig ↥S))} = Set.univ := fun S =>
    Set.eq_univ_of_forall fun σ => Finset.mem_univ (fun v : ↥S => σ v.1)
  refine ⟨⟨p, fun i j => ?_, ?_⟩, fun _ _ => rfl, hsum, fun Af => ?_, fun Df => ?_⟩
  · refine lt_of_lt_of_eq (hpos (B ∪ U) (combineSpinConfig i j))
      (congrArg (fun E => (μ E).toReal) (Set.ext fun σ => ?_))
    constructor
    · intro h
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have h1 := h ⟨v.1, Finset.mem_union_left U v.2⟩
        simpa only [combineSpinConfig, v.2, ↓reduceDIte] using h1
      · have h1 := h ⟨v.1, Finset.mem_union_right B v.2⟩
        have h2 : v.1 ∉ B := fun hB => Finset.disjoint_left.mp hBU hB v.2
        simpa only [combineSpinConfig, h2, ↓reduceDIte] using h1
    · rintro ⟨h1, h2⟩ ⟨z, hz⟩
      by_cases hB : z ∈ B
      · simpa only [combineSpinConfig, hB, ↓reduceDIte] using h1 ⟨z, hB⟩
      · simpa only [combineSpinConfig, hB, ↓reduceDIte] using
          h2 ⟨z, (Finset.mem_union.mp hz).resolve_left hB⟩
  · rw [← hsum Finset.univ Finset.univ, huniv B, huniv U, Set.univ_inter,
      MeasureTheory.measure_univ, ENNReal.toReal_one]
  · refine Eq.trans ?_ (hsum Af Finset.univ)
    rw [huniv U, Set.inter_univ]
  · refine Eq.trans ?_ (hsum Finset.univ Df)
    rw [huniv B, Set.univ_inter]

/-- `(3.5)` at the origin and translation invariance bound the limiting oscillation between the
cubes about `z` and `w`. -/
private lemma abs_limitOsc_le {μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)}
    [MeasureTheory.IsProbabilityMeasure μ]
    (htrans : ∀ (shift : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
      (μ {σ | ∀ v : ↥S, σ (v.1.1 + shift.1, v.1.2.1 + shift.2.1, v.1.2.2 + shift.2.2) =
        τ v}).toReal = (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal)
    {a : ℕ} {t bd : ℝ}
    (h35 : ∀ z : ℤ × ℤ × ℤ, t ≤ eucl(z, (0 : ℤ × ℤ × ℤ)) → ∀ e : Bool,
      |limitOsc μ (PieceA.cubePts (0, 0, 0) a) (PieceA.cubePts z a) e| ≤ bd)
    (z w : ℤ × ℤ × ℤ) (hzw : t ≤ eucl(w, z)) (e : Bool) :
    |limitOsc μ (PieceA.cubePts z a) (PieceA.cubePts w a) e| ≤ bd := by
  have hz : ∀ v : ℤ × ℤ × ℤ, v ∈ PieceA.cubePts (0, 0, 0) a ↔
      (v.1 + z.1, v.2.1 + z.2.1, v.2.2 + z.2.2) ∈ PieceA.cubePts z a := fun v => by
    simp only [PieceA.mem_cubePts, sub_zero, add_sub_cancel_right]
  have hw : ∀ v : ℤ × ℤ × ℤ, v ∈ PieceA.cubePts (w - z) a ↔
      (v.1 + z.1, v.2.1 + z.2.1, v.2.2 + z.2.2) ∈ PieceA.cubePts w a := fun v => by
    simp only [PieceA.mem_cubePts, Prod.fst_sub, Prod.snd_sub, sub_sub_eq_add_sub]
  have h2 := fun b' => pinEvent_shift htrans _ _ _ _ z hz hw e b'
  have h1 : ∀ {D Ds : Finset (ℤ × ℤ × ℤ)},
      (∀ v : ℤ × ℤ × ℤ, v ∈ D ↔ (v.1 + z.1, v.2.1 + z.2.1, v.2.2 + z.2.2) ∈ Ds) →
      ∀ b, (μ (pinEvent Ds b)).toReal = (μ (pinEvent D b)).toReal := fun hD b => by
    have h := pinEvent_shift htrans _ _ _ _ z hD hD b b
    rwa [Set.inter_self, Set.inter_self] at h
  have heq : limitOsc μ (PieceA.cubePts z a) (PieceA.cubePts w a) e =
      limitOsc μ (PieceA.cubePts (0, 0, 0) a) (PieceA.cubePts (w - z) a) e := by
    unfold limitOsc
    rw [h2, h2, h1 hz, h1 hw, h1 hw]
  rw [heq]
  refine h35 (w - z) (hzw.trans_eq ?_) e
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, sub_zero]

/-! ### Main theorem -/

/-- **Section 3, Theorem 3.1 for the infinite-volume laws `μ k`, from the free-cube inputs.**
Hypotheses, for a scaling sequence `seq` with scales `R k` and mesh `a = ⌊λ R⌋`:
* `ha_good`: `1 ≤ a` and `(λ / 2) R ≤ a` for `k ≥ k₁`;
* `(J1)`: the marginals of the free nearest-neighbor models on the cubes `Q_n(0)` converge to those
 of `μ k`, whose finite marginals are positive and translation invariant;
* `(J5)`: Huang's comparison on every free cube. If `diam D ≤ κ dist (D, S)`, then conditioning on
 the spins in `S` multiplies the probability of a constant pin of `D` by at most `c_H κ`;
* `(3.5)`: for each `s ≥ 1` and all large `k`, the oscillation of the normalized pin probability
 between two mesh cubes at distance at least `s R` is at most `(C_P + 1) e^{-m s}`.

Conclusion: for every `0 < ν < m` there are `C > 0`, `k0` and `d0 ≥ 1` such that, for `k ≥ k0` and
`d ≥ d0`, every event `A` of the box of radius `⌈b R⌉` about any site `x` and every event `D`
measurable with respect to the spins at distance at least `d R` from `x`, both of positive
probability, satisfy `P(A ∩ D) > 0` and `|log (P(A ∩ D) / (P(A) P(D)))| ≤ C e^{-ν d}`. -/
theorem sec3_group2_p5b_free_cube_tree_to_printed_thm31_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (m b ν lam C_P : ℝ) (hm : 0 < m) (hb : 0 < b) (hν0 : 0 < ν) (hνm : ν < m)
    (hlam0 : 0 < lam) (hlam_le : lam ≤ 1 / 4) (hCP : 0 < C_P)
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [∀ k : ℕ, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    (k₁ : ℕ)
    -- `a k = Nat.floor (lam * R k)` satisfies `1 ≤ a k` and `(lam / 2) * R k ≤ a k` for `k ≥ k₁`
    (ha_good : ∀ k ≥ k₁,
      let a : ℕ := Nat.floor (lam * (seq.R k : ℝ))
      1 ≤ a ∧ (lam / 2) * (seq.R k : ℝ) ≤ (a : ℝ))
    -- `(J1)` Free-cube exhaustion `M_{k,n} → μ k` with positive finite marginals & translation invariance
    (hJ1_exhaust :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let freeCubeModel : ℕ → ∀ (n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun k _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
      -- Positive finite marginals
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        0 < (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      -- Translation invariance of `μ k` on finite cylinder events
      (∀ (k : ℕ) (shift : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        (μ k {σ | ∀ v : ↥S, σ (v.1.1 + shift.1, v.1.2.1 + shift.2.1, v.1.2.2 + shift.2.2) = τ v}).toReal =
          (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      -- Entrywise convergence of free-cube marginals on every finite `S`
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
        ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
          ∀ (τ : SpinConfig ↥S),
            Filter.Tendsto (fun n =>
              if hS : S ⊆ cubePts (0, 0, 0) n then
                ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                    ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                  (freeCubeModel k n).prob σ
              else 0)
              Filter.atTop
              (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))))
    -- `(J5)` General Huang Corollary 14.10 on `M_{k,n}`: `diam(D) ≤ κ * dist(D, S) → P(D=e, S=η) ≤ c_H κ * P(D=e) * P(S=η)`
    (hJ5_huang :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
      let freeCubeModel : ℕ → ∀ (n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun k _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
      ∃ c_H : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → 1 ≤ c_H κ) ∧
        ∀ (k n : ℕ) (κ : ℝ), 0 < κ →
          let M := freeCubeModel k n
          ∀ (D S : Finset ↥(cubePts (0, 0, 0) n)), Disjoint D S →
            (∀ u ∈ D, ∀ u' ∈ D, ∀ x ∈ D, ∀ y ∈ S, eucDist u.1 u'.1 ≤ κ * eucDist x.1 y.1) →
            ∀ (e : Bool) (η : SpinConfig S),
              M.condExpect S η
                (fun σ => if ∀ v : D, σ v.1 = e then
                  (∑ ρ' ∈ pinConfigs D (fun _ => e), M.prob ρ')⁻¹ else 0) ≤ c_H κ)
    -- Sharp `(3.5)` pin bound on `μ k` (output of `P2 + P3 + Auxiliary lemma Clause 3`)
    (h35 :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
        Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
          ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
      ∀ s : ℕ, 1 ≤ s → ∃ k_s : ℕ, k₁ ≤ k_s ∧ ∀ k ≥ k_s,
        let a : ℕ := Nat.floor (lam * (seq.R k : ℝ))
        ∀ z : ℤ × ℤ × ℤ, (s : ℝ) * (seq.R k : ℝ) ≤ eucDist z 0 →
          let B0 := cubePts (0, 0, 0) a
          let Bz := cubePts z a
          ∀ e : Bool,
            let p0 : ℝ := (μ k {σ | ∀ v : ↥B0, σ v.1 = e}).toReal
            let pzP : ℝ := (μ k {σ | ∀ v : ↥Bz, σ v.1 = true}).toReal
            let pzM : ℝ := (μ k {σ | ∀ v : ↥Bz, σ v.1 = false}).toReal
            let p0zP : ℝ := (μ k ({σ | ∀ v : ↥B0, σ v.1 = e} ∩ {σ | ∀ v : ↥Bz, σ v.1 = true})).toReal
            let p0zM : ℝ := (μ k ({σ | ∀ v : ↥B0, σ v.1 = e} ∩ {σ | ∀ v : ↥Bz, σ v.1 = false})).toReal
            |p0zP / (p0 * pzP) - p0zM / (p0 * pzM)| ≤ (C_P + 1) * Real.exp (-m * (s : ℝ))) :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let EventB_b : ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R x =>
      {A | ∃ Af : Finset (SpinConfig ↥(cubePts x (Nat.ceil (b * (R : ℝ))))),
        A = {σ | (fun v : ↥(cubePts x (Nat.ceil (b * (R : ℝ)))) => σ v.1) ∈ Af}}
    let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
      {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
        (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
          ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
        D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
    -- Printed Theorem 3.1 on `(ℤ³ → Bool, μ k)` for every `x`, `A` on `Q_{⌈bR⌉}(x)`, and finite OR infinite measurable exterior `D`!
    ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
      ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
        ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
          A ∈ EventB_b (seq.R k) x →
          @MeasurableSet ((ℤ × ℤ × ℤ) → Bool)
            (MeasurableSpace.generateFrom (FinCylU_Z3 (seq.R k) d x)) D →
          0 < (μ k A).toReal → 0 < (μ k D).toReal →
          0 < (μ k (A ∩ D)).toReal ∧
          |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
            C * Real.exp (-ν * d) := by
  -- `lam ≤ 1 / 4` is part of the interface; the argument below does not need it
  have _ := hlam_le
  -- the hypotheses in terms of the shared cube definitions
  have hJ1 : (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        0 < (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      (∀ (k : ℕ) (shift : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        (μ k {σ | ∀ v : ↥S,
          σ (v.1.1 + shift.1, v.1.2.1 + shift.2.1, v.1.2.2 + shift.2.2) = τ v}).toReal =
          (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      ∀ k : ℕ, MarginalsConverge (μ k) fun n =>
        PieceA.freeCubeModel (0, 0, 0) n (seq.β k) (seq.h k) (seq.β_pos k).le := hJ1_exhaust
  obtain ⟨hpos, htrans, hconv⟩ := hJ1
  have hJ5 : ∃ c_H : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → 1 ≤ c_H κ) ∧
      ∀ (k n : ℕ) (κ : ℝ), 0 < κ → ∀ (D S : Finset ↥(PieceA.cubePts (0, 0, 0) n)), Disjoint D S →
        (∀ u ∈ D, ∀ u' ∈ D, ∀ x ∈ D, ∀ y ∈ S, eucl(u.1, u'.1) ≤ κ * eucl(x.1, y.1)) →
        ∀ (e : Bool) (η : SpinConfig S),
          (PieceA.freeCubeModel (0, 0, 0) n (seq.β k) (seq.h k) (seq.β_pos k).le).condExpect S η
            (fun σ => if ∀ v : D, σ v.1 = e then
              (∑ ρ' ∈ pinConfigs D (fun _ => e),
                (PieceA.freeCubeModel (0, 0, 0) n (seq.β k) (seq.h k) (seq.β_pos k).le).prob ρ')⁻¹
              else 0) ≤ c_H κ := hJ5_huang
  obtain ⟨c_H, hc1, hHuang⟩ := hJ5
  have hosc : ∀ s : ℕ, 1 ≤ s → ∃ k_s : ℕ, k₁ ≤ k_s ∧ ∀ k ≥ k_s, ∀ z : ℤ × ℤ × ℤ,
      (s : ℝ) * (seq.R k : ℝ) ≤ eucl(z, (0 : ℤ × ℤ × ℤ)) → ∀ e : Bool,
        |limitOsc (μ k) (PieceA.cubePts (0, 0, 0) (Nat.floor (lam * (seq.R k : ℝ))))
          (PieceA.cubePts z (Nat.floor (lam * (seq.R k : ℝ)))) e| ≤
          (C_P + 1) * Real.exp (-m * (s : ℝ)) := h35
  choose! k_osc hk_osc hosc using hosc
  -- the slack `ρ`, the unit `s₀`, and the rates in the new unit
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (1 / 8) ((m - ν) / (4 * ν)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hρ4 : ρ < 1 / 4 := hρ ▸ lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, s₀ = max 1 (Nat.ceil (Real.sqrt 3 * lam / ρ)) := ⟨_, rfl⟩
  have hs₀1 : 1 ≤ s₀ := hs₀ ▸ le_max_left _ _
  have hs₀R : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀1
  have hs₀pos : (0 : ℝ) < (s₀ : ℝ) := by linarith
  have hmesh : Real.sqrt 3 * lam ≤ ρ * (s₀ : ℝ) := by
    have h1 : Real.sqrt 3 * lam / ρ ≤ (s₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hs₀ ▸ le_max_right _ _)
    rw [mul_comm ρ]
    exact (div_le_iff₀ hρ0).mp h1
  have hρ_unit : min (1 / 8) (((s₀ : ℝ) * m - (s₀ : ℝ) * ν) / (4 * ((s₀ : ℝ) * ν))) = ρ := by
    rw [hρ, ← mul_sub, mul_left_comm (4 : ℝ), mul_div_mul_left _ _ hs₀pos.ne']
  -- constants
  let κ₂ : ℝ := 4 / ((1 - 1 / Real.sqrt 3) * ρ)
  have hκ₂ : 0 < κ₂ := by
    have h1 : 1 / Real.sqrt 3 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      exact (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    have h2 : 0 < 1 - 1 / Real.sqrt 3 := by linarith
    positivity
  have hH0 : 0 < c_H (Real.sqrt 3) :=
    zero_lt_one.trans_le (hc1 _ (Real.sqrt_pos.mpr (by norm_num)))
  have hH : 0 < c_H κ₂ := zero_lt_one.trans_le (hc1 _ hκ₂)
  let amp : ℝ := C_P + 1
  have hamp : 0 < amp := by positivity
  let F : ℝ → ℝ := fun s => amp * Real.exp (-((s₀ : ℝ) * m) * s)
  have hF0 : ∀ s, 0 ≤ F s := fun s => by positivity
  have hm' : 0 < (s₀ : ℝ) * m := mul_pos hs₀pos hm
  have hFmono : ∀ s r, s ≤ r → F r ≤ F s := fun s r hsr =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hamp.le
  have hFle : ∀ s, 0 ≤ s → F s ≤ amp := fun s hs =>
    (hFmono 0 s hs).trans_eq (by simp only [F, mul_zero, Real.exp_zero, mul_one])
  let d_shift : ℕ := Nat.ceil (3 * Real.sqrt 3 * (b + 1)) + 1
  let C_shell : ℝ := (6 / lam + 1) ^ 3 * (8 / lam + 1) ^ 3 * (s₀ : ℝ) ^ 6 * c_H κ₂
  let C_init : ℝ := c_H (Real.sqrt 3) * (6 * (12 * (b + 2) / lam + 1) ^ 2)
  have hbridge := sec3_general_B_finite_tree_exhaustion_to_theorem31_proof
    ((s₀ : ℝ) * m) ((s₀ : ℝ) * ν) hm' (mul_pos hs₀pos hν0) (mul_lt_mul_of_pos_left hνm hs₀pos)
    1 1 amp amp ((s₀ : ℝ) * m) amp amp 0 one_pos one_pos hamp.le hamp.le hm' hamp.le hamp.le le_rfl
    F F F (fun _ => F) hF0 hF0
    (fun s hs _ => hFle s (by linarith)) (fun s hs _ => hFle s (by linarith))
    (fun s _ => ⟨0, by linarith, by linarith [hF0 (s - min (1 / 4)
      (Real.log 2 / (2 * ((s₀ : ℝ) * m))))]⟩)
    (fun s _ => ⟨0, by linarith, by linarith [hF0 (s - min (1 / 4)
      (Real.log 2 / (2 * ((s₀ : ℝ) * m))))]⟩)
    (fun _ _ _ _ => ⟨0, fun _ _ r _ _ => by simp only [F, mul_zero, sub_zero, le_refl]⟩)
    (fun _ _ _ => le_rfl)
    (fun s _ _ ⟨k0, hk0⟩ => hk0 k0 le_rfl s le_rfl)
    (fun _ => (ℤ × ℤ × ℤ) → Bool) (fun _ => MeasurableSpace.pi) μ inferInstance
    (fun _ _ => ℤ × ℤ × ℤ)
    (fun k _ x => PieceA.EventB_Z3 (Nat.ceil (b * (seq.R k : ℝ))) x)
    (fun k d x => PieceA.FinCylU_Z3 (seq.R k) ((s₀ : ℝ) * d) x)
    (fun _ _ _ _ hA => PieceA.eventB_measurable hA)
    (fun _ _ _ => PieceA.finCylU_isSetAlgebra _ _ _)
    (fun _ _ _ _ hD => PieceA.finCylU_measurable hD)
    C_shell C_init (c_H 2) (by positivity) (by positivity)
    (zero_lt_one.trans_le (hc1 2 two_pos)) d_shift (fun s _ => k_osc (s * s₀))
  obtain ⟨C, k0, d0, hC, hd0, hbound⟩ := hbridge (by
    rw [hρ_unit]
    intro ρ' s hs α _ hslack k d' hk hd' x A D hA hD hpA hpD
    obtain ⟨Af, rfl⟩ := hA
    obtain ⟨U, Df, hUfar, rfl⟩ := hD
    have hσ : 1 ≤ s * s₀ := Nat.mul_pos hs hs₀1
    have hcast : ((s * s₀ : ℕ) : ℝ) = (s : ℝ) * (s₀ : ℝ) := Nat.cast_mul s s₀
    have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hRnn : (0 : ℝ) ≤ (seq.R k : ℝ) := Nat.cast_nonneg _
    let a : ℕ := Nat.floor (lam * (seq.R k : ℝ))
    obtain ⟨ha1, halo⟩ := ha_good k ((hk_osc (s * s₀) hσ).trans hk)
    have hahi : Real.sqrt 3 * (a : ℝ) ≤ ρ * ((s * s₀ : ℕ) : ℝ) * (seq.R k : ℝ) := by
      have h1 : (a : ℝ) ≤ lam * (seq.R k : ℝ) := Nat.floor_le (by positivity)
      have h2 : ρ * (s₀ : ℝ) ≤ ρ * ((s * s₀ : ℕ) : ℝ) := by
        rw [hcast]
        nlinarith [mul_pos hρ0 hs₀pos]
      calc Real.sqrt 3 * (a : ℝ) ≤ Real.sqrt 3 * (lam * (seq.R k : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 3)
        _ = Real.sqrt 3 * lam * (seq.R k : ℝ) := by ring
        _ ≤ ρ * ((s * s₀ : ℕ) : ℝ) * (seq.R k : ℝ) :=
            mul_le_mul_of_nonneg_right (hmesh.trans h2) hRnn
    have hshift' : (d_shift : ℝ) ≤ d' := by
      refine le_trans ?_ hd'
      exact_mod_cast (by omega : d_shift ≤ d_shift + 2 * s + 1)
    have hshift : (d_shift : ℝ) ≤ (s₀ : ℝ) * d' := by
      have h0 : (0 : ℝ) ≤ (d_shift : ℝ) := Nat.cast_nonneg _
      nlinarith
    -- the patch tree on `ℤ³`
    obtain ⟨tree⟩ := exists_patchTree (R := seq.R k) (a := a) (σ := s * s₀) (ρ := ρ) (lam := lam)
      (b := b) (d := (s₀ : ℝ) * d') (x := x) (U := U) (seq.R_ge_three k) ha1 hσ hρ0 hρ4 hlam0 hb
      halo hahi (fun y hy => Real.le_sqrt_of_sq_le (hUfar y hy)) hshift
    let B : Finset (ℤ × ℤ × ℤ) := PieceA.cubePts x (Nat.ceil (b * (seq.R k : ℝ)))
    have hBU : Disjoint B U := Finset.disjoint_left.mpr fun y hyB hyU =>
      tree.far₀ y hyU (PieceA.mem_cubePts_iff_int_or_faces.mpr (Or.inl (tree.box_sub hyB)))
    -- free cubes containing the box and the far set, relabelled
    obtain ⟨n₀, hn₀, _⟩ := hconv k (B ∪ U)
    choose φ hφB hφU hφE using fun n : ℕ =>
      exists_relabel hBU (hn₀ (n + n₀) (Nat.le_add_left _ _))
    obtain ⟨law, hlaw, hlawAD, hlawA, hlawD⟩ := exists_jointDist (μ k) (hpos k) hBU
    let mods : ∀ n : ℕ, FiniteIsingModel ↥(PieceA.cubePts (0, 0, 0) n) := fun n =>
      PieceA.freeCubeModel (0, 0, 0) n (seq.β k) (seq.h k) (seq.β_pos k).le
    let cap : ℝ := (6 / lam + 1) ^ 3 * ((s * s₀ : ℕ) : ℝ) ^ 3
    let c2 : ℝ := c_H κ₂ * ((8 / lam + 1) ^ 3 * ((s * s₀ : ℕ) : ℝ) ^ 3)
    have hc2 : 0 ≤ c2 := by positivity
    let term : ∀ z : tree.Node, Fin (tree.p₁ z) → ℝ := fun z i =>
      max (limitOsc (μ k) (PieceA.cubePts (tree.center z) a) (PieceA.cubePts (tree.w₁ z i) a) true)
        (-limitOsc (μ k) (PieceA.cubePts (tree.center z) a)
          (PieceA.cubePts (tree.w₁ z i) a) false)
    have hterm : ∀ z i, |term z i| ≤ F (s : ℝ) := by
      intro z i
      have hrate : (C_P + 1) * Real.exp (-m * ((s * s₀ : ℕ) : ℝ)) = F (s : ℝ) := by
        simp only [F, amp, hcast]
        congr 2
        ring
      have h1 := fun e => abs_limitOsc_le (htrans k)
        (fun z' hz' e' => (hosc (s * s₀) hσ k hk z' hz' e').trans_eq hrate)
        (tree.center z) (tree.w₁ z i) (tree.w₁_far z i) e
      refine (abs_max_le_max_abs_abs).trans (max_le (h1 true) ?_)
      rw [abs_neg]
      exact h1 false
    have hlim_slack : ∀ z : tree.Node, (∑ i, |term z i|) * c2 < α := by
      intro z
      have h1 : ∑ i, |term z i| ≤ cap * F (s : ℝ) := by
        calc ∑ i, |term z i| ≤ ∑ _i : Fin (tree.p₁ z), F (s : ℝ) :=
              Finset.sum_le_sum fun i _ => hterm z i
          _ = (tree.p₁ z : ℝ) * F (s : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ cap * F (s : ℝ) := mul_le_mul_of_nonneg_right (tree.p₁_le z) (hF0 _)
      have h2 : cap * F (s : ℝ) * c2 = C_shell * (s : ℝ) ^ 6 * F (s : ℝ) := by
        simp only [cap, c2, C_shell, hcast]
        ring
      calc (∑ i, |term z i|) * c2 ≤ cap * F (s : ℝ) * c2 := mul_le_mul_of_nonneg_right h1 hc2
        _ = C_shell * (s : ℝ) ^ 6 * F (s : ℝ) := h2
        _ ≤ C_shell * (s : ℝ) ^ 6 * max (F (s : ℝ)) (4 * 1 * F (s : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ < α := hslack
    have hne : ∀ {S : Finset (ℤ × ℤ × ℤ)} {T : Finset (SpinConfig ↥S)},
        0 < (μ k {σ | (fun v : ↥S => σ v.1) ∈ T}).toReal → T.Nonempty := by
      intro S T hT
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      simp at hT
    refine ⟨↥B, ↥U, inferInstance, inferInstance, inferInstance, inferInstance, law, Af, Df,
      hne hpA, hne hpD, hlawAD Af Df, hlawA Af, hlawD Df,
      fun n => ↥(PieceA.cubePts (0, 0, 0) (n + n₀) \ (B ∪ U)), fun _ => inferInstance,
      fun _ => inferInstance, fun n => comapModel (φ n) (mods (n + n₀)), tree.Node, tree.fin,
      fun z => tree.label z / (s₀ : ℝ), c2, fun z => ∑ i, |term z i|,
      fun n _ z => nodeOsc tree (comapModel (φ n) (mods (n + n₀))) (fun v => (φ n v).1) z,
      hc2, hlim_slack, fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun _ z => ?_,
      fun i j => ?_, fun n e => ?_⟩
    · exact tendsto_finsetSum _ fun i _ =>
        (shellOsc_tendsto (hconv k) φ (fun S b' => hpos k S fun _ => b') _ _).abs
    · rw [hlaw i j]
      refine local_event_tendsto (hconv k) φ (B ∪ U)
        ({σ | ∀ v : ↥B, σ v.1 = i v} ∩ {σ | ∀ v : ↥U, σ v.1 = j v})
        (fun ω ω' h hω => ⟨fun v => ?_, fun v => ?_⟩) _
        fun n _ σ ω hω => and_congr ⟨fun h v => ?_, fun h v => ?_⟩ ⟨fun h v => ?_, fun h v => ?_⟩
      · exact (h v.1 (Finset.mem_union_left U v.2)).symm.trans (hω.1 v)
      · exact (h v.1 (Finset.mem_union_right B v.2)).symm.trans (hω.2 v)
      · have h1 := h ⟨Sum.inl v, Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
        rw [← hω, hφB] at h1
        exact h1
      · obtain ⟨z, hz⟩ := v
        obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
        have h1 := h w
        rw [← hφB n w, hω] at h1
        exact h1
      · have h1 := h ⟨Sum.inr (Sum.inl v), Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
        rw [← hω, hφU] at h1
        exact h1
      · obtain ⟨z, hz⟩ := v
        obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
        have h1 := h w
        rw [← hφU n w, hω] at h1
        exact h1
    · refine tree_premises_on_model tree hs hs₀1 (seq.R_ge_three k) ha1 hρ0 hρ4 hahi
        (comapModel (φ n) (mods (n + n₀))) (fun v => (φ n v).1) (fun u v huv => ?_) c_H hc1
        (fun κ hκ F' S hdisj hratio e' η => ?_) _ _ (fun v => ?_) (fun v => ?_) C_init c2 d' d_shift
        le_rfl le_rfl ?_ e
      · simp only [comapModel, mods, PieceA.freeCubeModel, huv, ↓reduceIte]
      · let η' : SpinConfig (S.map (φ n).toEmbedding) := fun w => η ⟨(φ n).symm w.1, by
          obtain ⟨u, hu, huw⟩ := Finset.mem_map.mp w.2
          rw [← huw]
          simpa using hu⟩
        have hη : ∀ v : S, η' ⟨φ n v.1, Finset.mem_map_of_mem (φ n).toEmbedding v.2⟩ = η v :=
          fun v => congrArg η (Subtype.ext ((φ n).symm_apply_apply v.1))
        rw [comap_condExpect_pin (φ n) (mods (n + n₀)) F' S e' η η' hη]
        refine hHuang k (n + n₀) κ hκ _ _ ((Finset.disjoint_map _).mpr hdisj) ?_ e' _
        intro u hu u' hu' v hv y hy
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_map.mp hu'
        obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_map.mp hv
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_map.mp hy
        exact hratio u₁ hu₁ u₂ hu₂ v₁ hv₁ y₁ hy₁
      · rw [Finset.mem_map]
        constructor
        · rintro ⟨w, _, rfl⟩
          exact (hφB n w).symm ▸ w.2
        · intro hv
          rcases v with w | w | w
          · exact ⟨w, Finset.mem_univ w, rfl⟩
          · exact absurd w.2 (Finset.disjoint_left.mp hBU (hφU n w ▸ hv))
          · exact absurd (Finset.mem_union_left U (hφE n w ▸ hv)) (Finset.mem_sdiff.mp w.2).2
      · rw [Finset.mem_map]
        constructor
        · rintro ⟨w, _, rfl⟩
          exact (hφU n w).symm ▸ w.2
        · intro hv
          rcases v with w | w | w
          · exact absurd (hφB n w ▸ hv) (Finset.disjoint_left.mp hBU w.2)
          · exact ⟨w, Finset.mem_univ w, rfl⟩
          · exact absurd (Finset.mem_union_right B (hφE n w ▸ hv)) (Finset.mem_sdiff.mp w.2).2
      · rw [sub_div, mul_div_cancel_left₀ _ hs₀pos.ne']
        have h1 : (d_shift : ℝ) / (s₀ : ℝ) ≤ (d_shift : ℝ) :=
          div_le_self (Nat.cast_nonneg _) hs₀R
        exact sub_le_sub_left h1 d')
  -- back to the original unit
  refine ⟨C, k0, (s₀ : ℝ) * d0, hC, one_le_mul_of_one_le_of_one_le hs₀R hd0,
    fun k d hk hd x A D hA hD hpA hpD => ?_⟩
  have hunit : (s₀ : ℝ) * (d / (s₀ : ℝ)) = d := mul_div_cancel₀ d hs₀pos.ne'
  obtain ⟨h1, h2⟩ := hbound k (d / (s₀ : ℝ)) hk ((le_div_iff₀' hs₀pos).mpr hd) x A D hA
    (by rw [hunit]; exact hD) hpA hpD
  have hexp : -((s₀ : ℝ) * ν) * (d / (s₀ : ℝ)) = -ν * d := by
    rw [neg_mul, mul_comm (s₀ : ℝ) ν, mul_assoc, hunit, neg_mul]
  exact ⟨h1, h2.trans_eq (by rw [hexp])⟩

end IsingStableParticles.Proofs
