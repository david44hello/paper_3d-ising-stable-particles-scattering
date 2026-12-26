-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Proofs.Wave9PieceABulkMatch
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import IsingStableParticles.Proofs.FiniteIsing
import IsingStableParticles.Proofs.Wave4MainClosures
import IsingStableParticles.Proofs.Wave9Group2LocalTestFToF
import IsingStableParticles.Proofs.Wave9Group2ShellBoundsAndMuRecurrence
import IsingStableParticles.Proofs.Wave9Group2UVRecurrenceAndLimsup
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: finite-scale `U`, `V` recurrences and the uniform bound for `μ`

One standalone three-clause theorem for Section 3.2, with no new `Defs`:
1. **Scaling, and limits of `D(W_e, B_z)`.** `D(c F, B) = c D(F, B)`, and along an exhaustion with
 convergent marginals the pin oscillation of `W_e = ± 1_{B₀ = e} / P_n(B₀ = e)` converges to that
 of the limiting table, although the normalization `1 / P_n(B₀ = e)` varies with `n`.
2. **Reflection.** A law on `{±1}^{ℤ³}` invariant under translations and under `x ↦ -x` satisfies
 `D_μ(Z_{B_z}, B_0) = D_μ(Z_{B_0}, B_z)`, and this bounds `Cov_μ(W_e, Z_{B_z})`.
3. **Recurrences.** The local test `(3.2)`, the enlargement from `Q_{L a}(z)` to patches on the
 faces of `Q_{3 L a}(z)`, and the limit over the cubes `Q_n(0)` give the recurrences for `U_μ`,
 `V_μ` on `|z| ≥ R`, together with the explicit uniform bound on `|z| ≥ R / 2`.

`group2P2_cube_limits` is the underlying limit statement along the cubes `Q_n(0)`, with the limits
written as integrals against `μ`. It is public so that finite-volume bounds, such as a variance
bound for `Z_{B_0}`, can be passed to `μ`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Finite models: scaling, monotonicity and the pinned weight -/

section FiniteModel

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `D(c F, B) = c D(F, B)` for every real `c`. -/
private lemma pinOsc_const_mul (M : FiniteIsingModel V) (F : SpinConfig V → ℝ) (B : Finset V)
    (c : ℝ) : M.pinOsc (fun σ => c * F σ) B = c * M.pinOsc F B := by
  have hcond : ∀ τ : SpinConfig B,
      M.condExpect B τ (fun σ => c * F σ) = c * M.condExpect B τ F := by
    intro τ
    unfold FiniteIsingModel.condExpect
    rw [← mul_div_assoc, Finset.mul_sum]
    exact congrArg (· / _) (Finset.sum_congr rfl fun σ _ => by ring)
  unfold FiniteIsingModel.pinOsc
  rw [hcond, hcond]
  ring

private lemma pinOsc_nonneg (M : FiniteIsingModel V) {F : SpinConfig V → ℝ} (hF : Monotone F)
    (B : Finset V) : 0 ≤ M.pinOsc F B :=
  sub_nonneg.mpr (condExpect_monotone_in_pin M F hF B _ _ fun _ => Bool.false_le _)

private lemma pin_prob_pos (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) :
    0 < ∑ σ ∈ pinConfigs S τ, M.prob σ :=
  Finset.sum_pos (fun σ _ => finiteIsing_prob_pos M σ)
    ⟨fun v => if hv : v ∈ S then τ ⟨v, hv⟩ else false,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by simp [v.2]⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- The normalized spin sum over a finite set is increasing. -/
private lemma spinSum_monotone (B : Finset V) {d : ℝ} (hd : 0 ≤ d) :
    Monotone fun σ : SpinConfig V => (∑ v ∈ B, spinVal (σ v)) / d := by
  intro σ₁ σ₂ hle
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) hd
  have hv := hle v
  revert hv
  unfold spinVal
  cases σ₁ v <;> cases σ₂ v <;> simp

omit [Fintype V] [DecidableEq V] in
/-- The signed indicator of a constant pin, divided by a nonnegative number, is increasing. -/
private lemma pinWeight_monotone' (p : SpinConfig V → Prop) [DecidablePred p] (B : Finset V)
    (e : Bool) (hp : ∀ σ, p σ ↔ ∀ v ∈ B, σ v = e) {d : ℝ} (hd : 0 ≤ d) :
    Monotone fun σ : SpinConfig V => spinVal e * (if p σ then 1 else 0) / d := by
  intro σ₁ σ₂ hle
  refine div_le_div_of_nonneg_right ?_ hd
  cases e with
  | true =>
    have himp : p σ₁ → p σ₂ := fun h1 => (hp σ₂).mpr fun v hv =>
      top_le_iff.mp (((hp σ₁).mp h1 v hv).symm.le.trans (hle v))
    simp only [spinVal, ↓reduceIte, one_mul]
    by_cases h1 : p σ₁
    · simp [h1, himp h1]
    · rw [ite_eq_right h1]
      exact ite_nonneg zero_le_one le_rfl
  | false =>
    have himp : p σ₂ → p σ₁ := fun h2 => (hp σ₁).mpr fun v hv =>
      le_bot_iff.mp ((hle v).trans ((hp σ₂).mp h2 v hv).le)
    simp only [spinVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    by_cases h2 : p σ₂
    · simp [h2, himp h2]
    · rw [ite_eq_right h2, neg_zero]
      exact neg_nonpos.mpr (ite_nonneg zero_le_one le_rfl)

/-- `E[W_e Z] = ± E[Z | B = e]` for the pinned weight `W_e = ± 1_{B = e} / P(B = e)`. -/
private lemma expect_pinWeight_mul (M : FiniteIsingModel V) (B : Finset V) (e : Bool)
    (Z : SpinConfig V → ℝ) :
    M.expect (fun σ => spinVal e * (if ∀ v : B, σ v.1 = e then 1 else 0) /
      (∑ ρ ∈ pinConfigs B (fun _ => e), M.prob ρ) * Z σ) =
      spinVal e * M.condExpect B (fun _ => e) Z := by
  have hZ : M.partFn ≠ 0 := (finiteIsing_partFn_pos M).ne'
  have hsum : ∀ G : SpinConfig V → ℝ, ∑ σ ∈ pinConfigs B (fun _ => e), M.prob σ * G σ =
      (∑ σ ∈ pinConfigs B (fun _ => e), M.weight σ * G σ) / M.partFn := by
    intro G
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by unfold FiniteIsingModel.prob; ring
  have hone := hsum fun _ => 1
  simp only [mul_one] at hone
  have hexp : M.expect (fun σ => spinVal e * (if ∀ v : B, σ v.1 = e then 1 else 0) /
      (∑ ρ ∈ pinConfigs B (fun _ => e), M.prob ρ) * Z σ) =
      spinVal e * ((∑ σ ∈ pinConfigs B (fun _ => e), M.prob σ * Z σ) /
        ∑ ρ ∈ pinConfigs B (fun _ => e), M.prob ρ) := by
    unfold FiniteIsingModel.expect
    generalize (∑ ρ ∈ pinConfigs B (fun _ => e), M.prob ρ) = d
    unfold pinConfigs
    rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only
    split_ifs <;> ring
  rw [hexp, hsum, hone, div_div_div_cancel_right₀ hZ]
  rfl

private lemma condExpect_const_one (M : FiniteIsingModel V) (B : Finset V) (τ : SpinConfig B) :
    M.condExpect B τ (fun _ => 1) = 1 := by
  unfold FiniteIsingModel.condExpect
  simp only [mul_one]
  exact div_self (PieceA.sum_weight_pin_pos M B τ).ne'

/-- `0 ≤ Cov(W_e, Z) ≤ D(Z, B)` for an increasing `Z`: both covariances are nonnegative by FKG and
they add up to `D(Z, B)`. -/
private lemma cov_pinWeight_bounds (M : FiniteIsingModel V) (B : Finset V) (e : Bool)
    {Z : SpinConfig V → ℝ} (hZ : Monotone Z) :
    0 ≤ M.cov (fun σ => spinVal e * (if ∀ v : B, σ v.1 = e then 1 else 0) /
        (∑ ρ ∈ pinConfigs B (fun _ => e), M.prob ρ)) Z ∧
      M.cov (fun σ => spinVal e * (if ∀ v : B, σ v.1 = e then 1 else 0) /
        (∑ ρ ∈ pinConfigs B (fun _ => e), M.prob ρ)) Z ≤ M.pinOsc Z B := by
  have hnn : ∀ b : Bool, 0 ≤ M.cov (fun σ => spinVal b * (if ∀ v : B, σ v.1 = b then 1 else 0) /
      (∑ ρ ∈ pinConfigs B (fun _ => b), M.prob ρ)) Z := fun b =>
    (finite_ising_fkg_and_odds_monotone_proof M).1 _ _
      (pinWeight_monotone' _ B b (fun σ => by simp) (pin_prob_pos M B _).le) hZ
  have hval : ∀ b : Bool, M.cov (fun σ => spinVal b * (if ∀ v : B, σ v.1 = b then 1 else 0) /
      (∑ ρ ∈ pinConfigs B (fun _ => b), M.prob ρ)) Z =
        spinVal b * (M.condExpect B (fun _ => b) Z - M.expect Z) := by
    intro b
    have hone := expect_pinWeight_mul M B b fun _ => 1
    simp only [mul_one, condExpect_const_one] at hone
    unfold FiniteIsingModel.cov
    rw [expect_pinWeight_mul, hone]
    ring
  have hadd : M.cov (fun σ => spinVal true * (if ∀ v : B, σ v.1 = true then 1 else 0) /
      (∑ ρ ∈ pinConfigs B (fun _ => true), M.prob ρ)) Z +
        M.cov (fun σ => spinVal false * (if ∀ v : B, σ v.1 = false then 1 else 0) /
      (∑ ρ ∈ pinConfigs B (fun _ => false), M.prob ρ)) Z = M.pinOsc Z B := by
    rw [hval, hval]
    unfold FiniteIsingModel.pinOsc
    simp only [spinVal, ↓reduceIte, Bool.false_eq_true]
    ring
  refine ⟨hnn e, ?_⟩
  cases e with
  | true => linarith [hnn false]
  | false => linarith [hnn true]

/-- If the density of the constant pin of `B'` given the spins on `B` is at most `c`, then an
observable `F` of the spins on `B` satisfies `|D(F, B')| ≤ 2 c E|F|`. -/
private lemma pinOsc_le_of_ratio (M : FiniteIsingModel V) (B B' : Finset V) {c : ℝ}
    (hratio : ∀ (e : Bool) (τ : SpinConfig B), M.condExpect B τ
      (fun σ => if ∀ v : B', σ v.1 = e then
        (∑ ρ ∈ pinConfigs B' (fun _ => e), M.prob ρ)⁻¹ else 0) ≤ c)
    (F : SpinConfig V → ℝ)
    (hF : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ B, σ₁ v = σ₂ v) → F σ₁ = F σ₂) :
    M.pinOsc F B' ≤ 2 * c * M.expect fun σ => |F σ| := by
  have hside : ∀ e : Bool, |M.condExpect B' (fun _ => e) F| ≤ c * M.expect fun σ => |F σ| := by
    intro e
    set g : SpinConfig V → ℝ := fun σ => if ∀ v : B', σ v.1 = e then
      (∑ ρ ∈ pinConfigs B' (fun _ => e), M.prob ρ)⁻¹ else 0 with hg
    have hsq : spinVal e * spinVal e = 1 := by cases e <;> simp [spinVal]
    have hcond : ∀ G : SpinConfig V → ℝ,
        M.condExpect B' (fun _ => e) G = M.expect fun σ => g σ * G σ := by
      intro G
      have h1 : spinVal e * _ = spinVal e * _ :=
        congrArg (spinVal e * ·) (expect_pinWeight_mul M B' e G)
      rw [← mul_assoc (spinVal e) (spinVal e), hsq, one_mul] at h1
      rw [← h1]
      unfold FiniteIsingModel.expect
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hgσ : g σ = spinVal e * (spinVal e * (if ∀ v : B', σ v.1 = e then 1 else 0) /
          (∑ ρ ∈ pinConfigs B' (fun _ => e), M.prob ρ)) := by
        rw [← mul_div_assoc, ← mul_assoc, hsq, one_mul, hg]
        dsimp only
        split_ifs <;> simp
      dsimp only
      rw [hgσ]
      ring
    have hg0 : ∀ σ, 0 ≤ g σ := fun σ =>
      ite_nonneg (inv_nonneg.mpr (pin_prob_pos M B' _).le) le_rfl
    have habs : |M.condExpect B' (fun _ => e) F| ≤ M.expect fun σ => g σ * |F σ| := by
      rw [hcond]
      unfold FiniteIsingModel.expect
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (finiteIsing_prob_pos M σ).le, abs_of_nonneg (hg0 σ)]
    have htower := (sec3_local_test_cond_expect_reduction_and_field_restoration_proof M B B
      subset_rfl g (fun σ => |F σ|) fun σ₁ σ₂ h => by rw [hF σ₁ σ₂ h]).2.2.1 M
    have hmul : (M.expect fun σ => g σ * |F σ|) =
        M.expect fun σ => M.condExpect B (fun v => σ v.1) g * |F σ| := by
      have h1 := htower.2.2.2
      have h2 := htower.2.2.1
      unfold FiniteIsingModel.cov at h1
      dsimp only at h1 h2
      rw [← h2] at h1
      linarith
    refine habs.trans (hmul.le.trans ?_)
    unfold FiniteIsingModel.expect
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    have h1 := mul_le_mul_of_nonneg_right (hratio e fun v => σ v.1) (abs_nonneg (F σ))
    calc M.prob σ * (M.condExpect B (fun v => σ v.1) g * |F σ|) ≤ M.prob σ * (c * |F σ|) :=
          mul_le_mul_of_nonneg_left h1 (finiteIsing_prob_pos M σ).le
      _ = c * (M.prob σ * |F σ|) := by ring
  have ht := abs_le.mp (hside true)
  have hf := abs_le.mp (hside false)
  unfold FiniteIsingModel.pinOsc
  linarith [ht.2, hf.1]

/-- `E|W_e| = 1`. -/
private lemma expect_abs_pinWeight (M : FiniteIsingModel V) (B : Finset V) (e : Bool) :
    (M.expect fun σ => |spinVal e * (if ∀ v : B, σ v.1 = e then 1 else 0) /
      (∑ ρ ∈ pinConfigs B (fun _ => e), M.prob ρ)|) = 1 := by
  have hp := pin_prob_pos M B fun _ => e
  have h1 := expect_pinWeight_mul M B e fun _ => spinVal e
  have hsq : spinVal e * spinVal e = 1 := by cases e <;> simp [spinVal]
  have hconst : M.condExpect B (fun _ => e) (fun _ => spinVal e) = spinVal e := by
    unfold FiniteIsingModel.condExpect
    rw [← Finset.sum_mul]
    exact mul_div_cancel_left₀ _ (PieceA.sum_weight_pin_pos M B _).ne'
  rw [hconst, hsq] at h1
  refine Eq.trans ?_ h1
  congr 1
  funext σ
  have habs : |spinVal e| = 1 := by cases e <;> simp [spinVal]
  rw [abs_div, abs_mul, habs, abs_of_pos hp]
  split_ifs
  · rw [abs_one, mul_one, mul_one, div_mul_eq_mul_div, hsq]
  · simp

end FiniteModel

/-! ### Exhaustion of a table on a finite support -/

section Tables

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The mass of a constant pin is the sum of the marginal table over the pinned assignments. -/
private lemma pin_mass_eq_table {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
    (emb : S ↪ V) (B : Finset S) (e : Bool) :
    ∑ σ ∈ pinConfigs (B.map emb) (fun _ => e), M.prob σ =
      ∑ τ ∈ pinConfigs B (fun _ => e), ∑ σ ∈ Finset.univ.filter
        (fun σ : SpinConfig V => ∀ x : S, σ (emb x) = τ x), M.prob σ := by
  have hmaps : ∀ σ ∈ pinConfigs (B.map emb) (fun _ => e),
      (fun x => σ (emb x)) ∈ pinConfigs B (fun _ => e) := by
    intro σ hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩
    exact (Finset.mem_filter.mp hσ).2 ⟨emb v.1, Finset.mem_map_of_mem emb v.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun τ hτ => Finset.sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
  refine ⟨fun h => h.2, fun h => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h⟩⟩
  rintro ⟨v, hv⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
  exact (h x).trans ((Finset.mem_filter.mp hτ).2 ⟨x, hx⟩)

/-- The mean of a local observable is its sum against the marginal table. -/
private lemma expect_eq_table {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
    (emb : S ↪ V) (F : SpinConfig S → ℝ) :
    M.expect (fun σ => F fun x => σ (emb x)) =
      ∑ τ : SpinConfig S, (∑ σ ∈ Finset.univ.filter
        (fun σ : SpinConfig V => ∀ x : S, σ (emb x) = τ x), M.prob σ) * F τ := by
  unfold FiniteIsingModel.expect
  rw [← Finset.sum_fiberwise Finset.univ fun (σ : SpinConfig V) (x : S) => σ (emb x)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr (by ext σ; simp [funext_iff]) fun σ hσ => ?_
  exact congrArg (fun τ' => M.prob σ * F τ') (funext (Finset.mem_filter.mp hσ).2)

variable {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]

/-- Limits of `D(W_e, B_z)`, `D(Z_{B₀}, B_z)`, `Cov(Z_{B₀}, Z_{B_z})`, `Cov(W_e, Z_{B_z})` and
`E|Z_{B₀}|` along an exhaustion, with the signs that survive the limit. -/
private lemma table_limits (M : ∀ n, FiniteIsingModel (V n)) (emb : ∀ n, S ↪ V n)
    (μ : SpinConfig S → ℝ)
    (hμ : ∀ τ : SpinConfig S, Filter.Tendsto (fun n => ∑ σ ∈ Finset.univ.filter
      (fun σ : SpinConfig (V n) => ∀ x : S, σ (emb n x) = τ x), (M n).prob σ)
      Filter.atTop (nhds (μ τ)))
    (B₀ B_z : Finset S) (d₀ d_z : ℝ) (hd₀ : 0 ≤ d₀) (hd_z : 0 ≤ d_z)
    (hpos₀ : ∀ e : Bool, 0 < ∑ τ ∈ pinConfigs B₀ (fun _ => e), μ τ)
    (hpos_z : ∀ e : Bool, 0 < ∑ τ ∈ pinConfigs B_z (fun _ => e), μ τ) :
    let covμ : (SpinConfig S → ℝ) → (SpinConfig S → ℝ) → ℝ :=
      fun f g => (∑ τ, μ τ * (f τ * g τ)) - (∑ τ, μ τ * f τ) * (∑ τ, μ τ * g τ)
    let pinOscμ : (SpinConfig S → ℝ) → Finset S → ℝ := fun f B =>
      (∑ τ ∈ pinConfigs B (fun _ => true), μ τ * f τ) /
          (∑ τ ∈ pinConfigs B (fun _ => true), μ τ) -
        (∑ τ ∈ pinConfigs B (fun _ => false), μ τ * f τ) /
          (∑ τ ∈ pinConfigs B (fun _ => false), μ τ)
    let W_n : Bool → (n : ℕ) → SpinConfig (V n) → ℝ := fun e n σ =>
      spinVal e * (if ∀ v : B₀, σ (emb n v.1) = e then 1 else 0) /
        ∑ ρ ∈ pinConfigs (B₀.map (emb n)) (fun _ => e), (M n).prob ρ
    let W_μ : Bool → SpinConfig S → ℝ := fun e τ =>
      spinVal e * (if ∀ v : B₀, τ v.1 = e then 1 else 0) /
        ∑ ρ ∈ pinConfigs B₀ (fun _ => e), μ ρ
    let Z₀ : SpinConfig S → ℝ := fun τ => (∑ v ∈ B₀, spinVal (τ v)) / d₀
    let Z_z : SpinConfig S → ℝ := fun τ => (∑ v ∈ B_z, spinVal (τ v)) / d_z
    (∀ e : Bool, Filter.Tendsto
      (fun n => ∑ ρ ∈ pinConfigs (B₀.map (emb n)) (fun _ => e), (M n).prob ρ) Filter.atTop
      (nhds (∑ ρ ∈ pinConfigs B₀ (fun _ => e), μ ρ))) ∧
    (∀ e : Bool, Filter.Tendsto (fun n => (M n).pinOsc (W_n e n) (B_z.map (emb n))) Filter.atTop
      (nhds (pinOscμ (W_μ e) B_z)) ∧ 0 ≤ pinOscμ (W_μ e) B_z) ∧
    (Filter.Tendsto (fun n => (M n).pinOsc (fun σ => Z₀ fun x => σ (emb n x)) (B_z.map (emb n)))
      Filter.atTop (nhds (pinOscμ Z₀ B_z)) ∧ 0 ≤ pinOscμ Z₀ B_z) ∧
    (Filter.Tendsto (fun n => (M n).cov (fun σ => Z₀ fun x => σ (emb n x))
      (fun σ => Z_z fun x => σ (emb n x))) Filter.atTop (nhds (covμ Z₀ Z_z)) ∧
      0 ≤ covμ Z₀ Z_z) ∧
    (∀ e : Bool, Filter.Tendsto (fun n => (M n).cov (W_n e n) (fun σ => Z_z fun x => σ (emb n x)))
      Filter.atTop (nhds (covμ (W_μ e) Z_z)) ∧ 0 ≤ covμ (W_μ e) Z_z ∧
      covμ (W_μ e) Z_z ≤ pinOscμ Z_z B₀) ∧
    Filter.Tendsto (fun n => (M n).expect (fun σ => |Z₀ fun x => σ (emb n x)|)) Filter.atTop
      (nhds (∑ τ, μ τ * |Z₀ τ|)) := by
  intro covμ pinOscμ W_n W_μ Z₀ Z_z
  have hmass : ∀ e : Bool, Filter.Tendsto
      (fun n => ∑ ρ ∈ pinConfigs (B₀.map (emb n)) (fun _ => e), (M n).prob ρ) Filter.atTop
      (nhds (∑ ρ ∈ pinConfigs B₀ (fun _ => e), μ ρ)) := by
    intro e
    simp only [pin_mass_eq_table]
    exact tendsto_finsetSum _ fun τ _ => hμ τ
  let w : Bool → ℕ → SpinConfig S → ℝ := fun e n τ =>
    spinVal e * (if ∀ v : B₀, τ v.1 = e then 1 else 0) /
      ∑ ρ ∈ pinConfigs (B₀.map (emb n)) (fun _ => e), (M n).prob ρ
  have hw : ∀ e τ, Filter.Tendsto (fun n => w e n τ) Filter.atTop (nhds (W_μ e τ)) :=
    fun e τ => tendsto_const_nhds.div (hmass e) (hpos₀ e).ne'
  have hWmono : ∀ e n, Monotone (W_n e n) := fun e n =>
    pinWeight_monotone' _ (B₀.map (emb n)) e (fun σ => by simp) (pin_prob_pos (M n) _ _).le
  have hZ₀mono : ∀ n, Monotone fun σ : SpinConfig (V n) => Z₀ fun x => σ (emb n x) :=
    fun n σ₁ σ₂ hσ => spinSum_monotone B₀ hd₀ fun x => hσ (emb n x)
  have hZzmono : ∀ n, Monotone fun σ : SpinConfig (V n) => Z_z fun x => σ (emb n x) :=
    fun n σ₁ σ₂ hσ => spinSum_monotone B_z hd_z fun x => hσ (emb n x)
  have hDW := fun e => finiteIsing_exhaustion_tendsto_pinOsc M emb μ hμ (w e) (W_μ e) (hw e)
    B_z hpos_z
  have hDZ := finiteIsing_exhaustion_tendsto_pinOsc M emb μ hμ (fun _ => Z₀) Z₀
    (fun _ => tendsto_const_nhds) B_z hpos_z
  have hDZ' := finiteIsing_exhaustion_tendsto_pinOsc M emb μ hμ (fun _ => Z_z) Z_z
    (fun _ => tendsto_const_nhds) B₀ hpos₀
  have hCZ := finiteIsing_exhaustion_tendsto_cov M emb μ hμ (fun _ => Z₀) (fun _ => Z_z) Z₀ Z_z
    (fun _ => tendsto_const_nhds) fun _ => tendsto_const_nhds
  have hCW := fun e => finiteIsing_exhaustion_tendsto_cov M emb μ hμ (w e) (fun _ => Z_z) (W_μ e)
    Z_z (hw e) fun _ => tendsto_const_nhds
  have hWform : ∀ e n, W_n e n = fun σ : SpinConfig (V n) =>
      spinVal e * (if ∀ v : (B₀.map (emb n) : Finset (V n)), σ v.1 = e then 1 else 0) /
        ∑ ρ ∈ pinConfigs (B₀.map (emb n)) (fun _ => e), (M n).prob ρ := by
    intro e n
    funext σ
    have hiff : (∀ v : (B₀.map (emb n) : Finset (V n)), σ v.1 = e) ↔
        ∀ v : B₀, σ (emb n v.1) = e := by simp
    simp only [hiff, W_n]
  have hbounds : ∀ e n, 0 ≤ (M n).cov (W_n e n) (fun σ => Z_z fun x => σ (emb n x)) ∧
      (M n).cov (W_n e n) (fun σ => Z_z fun x => σ (emb n x)) ≤
        (M n).pinOsc (fun σ => Z_z fun x => σ (emb n x)) (B₀.map (emb n)) := by
    intro e n
    rw [hWform]
    exact cov_pinWeight_bounds (M n) _ e (hZzmono n)
  refine ⟨hmass, fun e => ⟨hDW e, ge_of_tendsto' (hDW e) fun n => pinOsc_nonneg _ (hWmono e n) _⟩,
    ⟨hDZ, ge_of_tendsto' hDZ fun n => pinOsc_nonneg _ (hZ₀mono n) _⟩,
    ⟨hCZ, ge_of_tendsto' hCZ fun n =>
      (finite_ising_fkg_and_odds_monotone_proof (M n)).1 _ _ (hZ₀mono n) (hZzmono n)⟩,
    fun e => ⟨hCW e, ge_of_tendsto' (hCW e) fun n => (hbounds e n).1,
      le_of_tendsto_of_tendsto' (hCW e) hDZ' fun n => (hbounds e n).2⟩, ?_⟩
  simp only [fun n => expect_eq_table (M n) (emb n) fun τ => |Z₀ τ|]
  exact tendsto_finsetSum _ fun τ _ => (hμ τ).mul tendsto_const_nhds

end Tables

/-! ### Cylinder observables of a law on `ℤ³` -/

section Law

variable (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)) [MeasureTheory.IsProbabilityMeasure μ]

/-- The integral of an observable of finitely many spins is its sum against the marginal table. -/
private lemma integral_eq_table (S : Finset (ℤ × ℤ × ℤ)) (site : ↥S → ℤ × ℤ × ℤ)
    (f : SpinConfig ↥S → ℝ) :
    ∫ σ, f (fun v => σ (site v)) ∂μ =
      ∑ τ : SpinConfig ↥S, (μ {σ | ∀ v : ↥S, σ (site v) = τ v}).toReal * f τ := by
  have hm : Measurable fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥S) => σ (site v) :=
    Measurable.of_eval fun v => measurable_pi_apply (site v)
  have hmap := MeasureTheory.integral_map (μ := μ) hm.aemeasurable
    (measurable_of_finite f).aestronglyMeasurable
  rw [← hmap, MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [MeasureTheory.map_measureReal_apply hm (measurableSet_singleton τ), smul_eq_mul]
  have hset : (fun (σ : (ℤ × ℤ × ℤ) → Bool) (v : ↥S) => σ (site v)) ⁻¹' {τ} =
      {σ | ∀ v : ↥S, σ (site v) = τ v} := by
    ext σ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
  rw [hset]
  rfl

private lemma measurableSet_constPin (B : Finset (ℤ × ℤ × ℤ)) (e : Bool) :
    MeasurableSet {σ : (ℤ × ℤ × ℤ) → Bool | ∀ i ∈ B, σ i = e} := by
  have h := PieceA.measurableSet_pin B fun _ => e
  simpa only [Subtype.forall] using h

omit [MeasureTheory.IsProbabilityMeasure μ] in
/-- An integral over a constant pin is the integral of the observable cut off outside the pin. -/
private lemma setIntegral_constPin (B : Finset (ℤ × ℤ × ℤ)) (e : Bool)
    (F : ((ℤ × ℤ × ℤ) → Bool) → ℝ) :
    ∫ σ in {σ : (ℤ × ℤ × ℤ) → Bool | ∀ i ∈ B, σ i = e}, F σ ∂μ =
      ∫ σ, (if ∀ i ∈ B, σ i = e then F σ else 0) ∂μ := by
  rw [← MeasureTheory.integral_indicator (measurableSet_constPin B e)]
  refine congrArg (MeasureTheory.integral μ) (funext fun σ => ?_)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-- Pinned integrals of a cylinder observable are sums over the pinned part of the table. -/
private lemma setIntegral_constPin_eq_table {S B : Finset (ℤ × ℤ × ℤ)} (hB : B ⊆ S) (e : Bool)
    (f : SpinConfig ↥S → ℝ) :
    ∫ σ in {σ : (ℤ × ℤ × ℤ) → Bool | ∀ i ∈ B, σ i = e}, f (fun v => σ v.1) ∂μ =
      ∑ τ ∈ pinConfigs (Finset.univ.filter fun v : ↥S => v.1 ∈ B) (fun _ => e),
        (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal * f τ := by
  have hiff : ∀ τ : SpinConfig ↥S,
      (∀ v : ↥(Finset.univ.filter fun v : ↥S => v.1 ∈ B), τ v.1 = e) ↔
        ∀ v : ↥S, v.1 ∈ B → τ v = e := fun τ => by simp
  have hcut : ∀ σ : (ℤ × ℤ × ℤ) → Bool, (if ∀ i ∈ B, σ i = e then f (fun v => σ v.1) else 0) =
      (fun τ : SpinConfig ↥S => if ∀ v : ↥S, v.1 ∈ B → τ v = e then f τ else 0)
        fun v => σ v.1 := by
    intro σ
    exact if_congr ⟨fun h v hv => h v.1 hv, fun h i hi => h ⟨i, hB hi⟩ hi⟩ rfl rfl
  rw [setIntegral_constPin]
  rw [funext hcut, integral_eq_table μ S (fun v => v.1) fun τ : SpinConfig ↥S =>
    if ∀ v : ↥S, v.1 ∈ B → τ v = e then f τ else 0]
  unfold pinConfigs
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [hiff]
  split_ifs <;> simp

private lemma constPin_mass_eq_table {S B : Finset (ℤ × ℤ × ℤ)} (hB : B ⊆ S) (e : Bool) :
    (μ {σ : (ℤ × ℤ × ℤ) → Bool | ∀ i ∈ B, σ i = e}).toReal =
      ∑ τ ∈ pinConfigs (Finset.univ.filter fun v : ↥S => v.1 ∈ B) (fun _ => e),
        (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal := by
  have h := setIntegral_constPin_eq_table μ hB e fun _ => 1
  simp only [mul_one] at h
  rw [← h, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  rfl

/-- A sum over `B ⊆ S` is the sum over the corresponding vertices of `S`. -/
private lemma sum_vertices {S B : Finset (ℤ × ℤ × ℤ)} (hB : B ⊆ S) (h : ℤ × ℤ × ℤ → ℝ) :
    ∑ v ∈ Finset.univ.filter (fun v : ↥S => v.1 ∈ B), h v.1 = ∑ i ∈ B, h i := by
  refine Finset.sum_bij (fun v _ => v.1) (fun v hv => (Finset.mem_filter.mp hv).2)
    (fun v _ w _ hvw => Subtype.ext hvw) (fun i hi => ?_) fun _ _ => rfl
  exact ⟨⟨i, hB hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

/-- `table_limits` for a law on `ℤ³`: `S ⊇ B₀ ∪ B_z`, the marginals of `M n` on `S` converge to
those of `μ`, and the limits are written with integrals against `μ`. -/
private lemma law_limits {S B₀ B_z : Finset (ℤ × ℤ × ℤ)} (h₀S : B₀ ⊆ S) (h_zS : B_z ⊆ S)
    {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (M : ∀ n, FiniteIsingModel (V n)) (emb : ∀ n, ↥S ↪ V n)
    (hμ : ∀ τ : SpinConfig ↥S, Filter.Tendsto (fun n => ∑ σ ∈ Finset.univ.filter
      (fun σ : SpinConfig (V n) => ∀ x : ↥S, σ (emb n x) = τ x), (M n).prob σ)
      Filter.atTop (nhds (μ {σ | ∀ x : ↥S, σ x.1 = τ x}).toReal))
    (d₀ d_z : ℝ) (hd₀ : 0 ≤ d₀) (hd_z : 0 ≤ d_z)
    (hpos₀ : ∀ e : Bool, 0 < (μ {σ | ∀ i ∈ B₀, σ i = e}).toReal)
    (hpos_z : ∀ e : Bool, 0 < (μ {σ | ∀ i ∈ B_z, σ i = e}).toReal) :
    let covμ : (((ℤ × ℤ × ℤ) → Bool) → ℝ) → (((ℤ × ℤ × ℤ) → Bool) → ℝ) → ℝ :=
      fun F G => (∫ σ, F σ * G σ ∂μ) - (∫ σ, F σ ∂μ) * (∫ σ, G σ ∂μ)
    let pinOscμ : (((ℤ × ℤ × ℤ) → Bool) → ℝ) → Finset (ℤ × ℤ × ℤ) → ℝ := fun F B =>
      (∫ σ in {σ | ∀ i ∈ B, σ i = true}, F σ ∂μ) / (μ {σ | ∀ i ∈ B, σ i = true}).toReal -
        (∫ σ in {σ | ∀ i ∈ B, σ i = false}, F σ ∂μ) / (μ {σ | ∀ i ∈ B, σ i = false}).toReal
    let sub : Finset (ℤ × ℤ × ℤ) → Finset ↥S := fun B => Finset.univ.filter fun v => v.1 ∈ B
    let W_n : Bool → (n : ℕ) → SpinConfig (V n) → ℝ := fun e n σ =>
      spinVal e * (if ∀ v : ↥(sub B₀), σ (emb n v.1) = e then 1 else 0) /
        ∑ ρ ∈ pinConfigs ((sub B₀).map (emb n)) (fun _ => e), (M n).prob ρ
    let W : Bool → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun e σ =>
      spinVal e * (if ∀ i ∈ B₀, σ i = e then 1 else 0) / (μ {σ | ∀ i ∈ B₀, σ i = e}).toReal
    let Z₀ : ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun σ => (∑ i ∈ B₀, spinVal (σ i)) / d₀
    let Z_z : ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun σ => (∑ i ∈ B_z, spinVal (σ i)) / d_z
    let Z₀n : (n : ℕ) → SpinConfig (V n) → ℝ := fun n σ =>
      (∑ v ∈ sub B₀, spinVal (σ (emb n v))) / d₀
    let Z_zn : (n : ℕ) → SpinConfig (V n) → ℝ := fun n σ =>
      (∑ v ∈ sub B_z, spinVal (σ (emb n v))) / d_z
    (∀ e : Bool, Filter.Tendsto (fun n => (M n).pinOsc (W_n e n) ((sub B_z).map (emb n)))
      Filter.atTop (nhds (pinOscμ (W e) B_z)) ∧ 0 ≤ pinOscμ (W e) B_z) ∧
    (Filter.Tendsto (fun n => (M n).pinOsc (Z₀n n) ((sub B_z).map (emb n)))
      Filter.atTop (nhds (pinOscμ Z₀ B_z)) ∧ 0 ≤ pinOscμ Z₀ B_z) ∧
    (Filter.Tendsto (fun n => (M n).cov (Z₀n n) (Z_zn n)) Filter.atTop (nhds (covμ Z₀ Z_z)) ∧
      0 ≤ covμ Z₀ Z_z) ∧
    (∀ e : Bool, Filter.Tendsto (fun n => (M n).cov (W_n e n) (Z_zn n))
      Filter.atTop (nhds (covμ (W e) Z_z)) ∧ 0 ≤ covμ (W e) Z_z ∧
      covμ (W e) Z_z ≤ pinOscμ Z_z B₀) ∧
    Filter.Tendsto (fun n => (M n).expect (fun σ => |Z₀n n σ|)) Filter.atTop
      (nhds (∫ σ, |Z₀ σ| ∂μ)) := by
  intro covμ pinOscμ sub W_n W Z₀ Z_z Z₀n Z_zn
  have hp : ∀ {B : Finset (ℤ × ℤ × ℤ)}, B ⊆ S → ∀ e : Bool,
      (μ {σ : (ℤ × ℤ × ℤ) → Bool | ∀ i ∈ B, σ i = e}).toReal =
        ∑ τ ∈ pinConfigs (sub B) (fun _ => e), (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal :=
    fun hB e => constPin_mass_eq_table μ hB e
  have hlim := table_limits M emb (fun τ => (μ {σ | ∀ x : ↥S, σ x.1 = τ x}).toReal) hμ (sub B₀)
    (sub B_z) d₀ d_z hd₀ hd_z (fun e => by rw [← hp h₀S]; exact hpos₀ e)
    (fun e => by rw [← hp h_zS]; exact hpos_z e)
  dsimp only at hlim
  -- The observables on `ℤ³` are functions of the spins in `S`.
  let f₀ : SpinConfig ↥S → ℝ := fun τ => (∑ v ∈ sub B₀, spinVal (τ v)) / d₀
  let f_z : SpinConfig ↥S → ℝ := fun τ => (∑ v ∈ sub B_z, spinVal (τ v)) / d_z
  let f_W : Bool → SpinConfig ↥S → ℝ := fun e τ =>
    spinVal e * (if ∀ v : ↥(sub B₀), τ v.1 = e then 1 else 0) /
      ∑ ρ ∈ pinConfigs (sub B₀) (fun _ => e), (μ {σ | ∀ v : ↥S, σ v.1 = ρ v}).toReal
  have hZ₀ : Z₀ = fun σ => f₀ fun v => σ v.1 := funext fun σ => by
    simp only [Z₀, f₀, sub]
    rw [sum_vertices h₀S fun i => spinVal (σ i)]
  have hZz : Z_z = fun σ => f_z fun v => σ v.1 := funext fun σ => by
    simp only [Z_z, f_z, sub]
    rw [sum_vertices h_zS fun i => spinVal (σ i)]
  have hW : ∀ e, W e = fun σ => f_W e fun v => σ v.1 := fun e => funext fun σ => by
    have hiff : (∀ i ∈ B₀, σ i = e) ↔ ∀ v : ↥(sub B₀), σ v.1.1 = e := by
      refine ⟨fun h v => h _ (Finset.mem_filter.mp v.2).2, fun h i hi => ?_⟩
      exact h ⟨⟨i, h₀S hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    simp only [W, f_W, hp h₀S, hiff]
  have hosc : ∀ (f : SpinConfig ↥S → ℝ) {B : Finset (ℤ × ℤ × ℤ)}, B ⊆ S →
      pinOscμ (fun σ => f fun v => σ v.1) B =
        (∑ τ ∈ pinConfigs (sub B) (fun _ => true),
          (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal * f τ) /
          (∑ τ ∈ pinConfigs (sub B) (fun _ => true), (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) -
        (∑ τ ∈ pinConfigs (sub B) (fun _ => false),
          (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal * f τ) /
          (∑ τ ∈ pinConfigs (sub B) (fun _ => false),
            (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) := by
    intro f B hB
    simp only [pinOscμ]
    rw [setIntegral_constPin_eq_table μ hB, setIntegral_constPin_eq_table μ hB, hp hB, hp hB]
  have hint : ∀ f : SpinConfig ↥S → ℝ, ∫ σ, f (fun v => σ v.1) ∂μ =
      ∑ τ, (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal * f τ :=
    fun f => integral_eq_table μ S (fun v => v.1) f
  have hcov : ∀ f g : SpinConfig ↥S → ℝ,
      covμ (fun σ => f fun v => σ v.1) (fun σ => g fun v => σ v.1) =
        (∑ τ, (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal * (f τ * g τ)) -
          (∑ τ, (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal * f τ) *
            ∑ τ, (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal * g τ := by
    intro f g
    simp only [covμ]
    rw [hint f, hint g, hint fun τ => f τ * g τ]
  have habs : ∫ σ, |Z₀ σ| ∂μ = ∑ τ : SpinConfig ↥S, (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal *
      |f₀ τ| := by
    rw [hZ₀]
    exact hint fun τ => |f₀ τ|
  have hOW : ∀ e, pinOscμ (W e) B_z = _ := fun e => (congrArg (pinOscμ · B_z) (hW e)).trans
    (hosc (f_W e) h_zS)
  have hOZ₀ : pinOscμ Z₀ B_z = _ := (congrArg (pinOscμ · B_z) hZ₀).trans (hosc f₀ h_zS)
  have hOZz : pinOscμ Z_z B₀ = _ := (congrArg (pinOscμ · B₀) hZz).trans (hosc f_z h₀S)
  have hCZ : covμ Z₀ Z_z = _ := (congrArg₂ covμ hZ₀ hZz).trans (hcov f₀ f_z)
  have hCW : ∀ e, covμ (W e) Z_z = _ := fun e => (congrArg₂ covμ (hW e) hZz).trans
    (hcov (f_W e) f_z)
  rw [habs, hOZ₀, hCZ, hOZz]
  refine ⟨fun e => ?_, hlim.2.2.1, hlim.2.2.2.1, fun e => ?_, hlim.2.2.2.2.2⟩
  · rw [hOW e]
    exact hlim.2.1 e
  · rw [hCW e]
    exact hlim.2.2.2.2.1 e

end Law

/-! ### The reflection `i ↦ z - i` -/

section Reflection

variable (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))

/-- Translation and inversion invariance give invariance under the reflection `i ↦ z - i`. -/
private lemma cylinder_reflect
    (htrans : ∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool) (t : ℤ × ℤ × ℤ),
      μ {σ | ∀ i ∈ U, σ (i + t) = u i} = μ {σ | ∀ i ∈ U, σ i = u i})
    (hinv : ∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool),
      μ {σ | ∀ i ∈ U, σ (-i) = u i} = μ {σ | ∀ i ∈ U, σ i = u i})
    (z : ℤ × ℤ × ℤ) (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool) :
    μ {σ | ∀ i ∈ U, σ (z - i) = u i} = μ {σ | ∀ i ∈ U, σ i = u i} := by
  have h1 := hinv (U.image fun i => i + -z) fun j => u (j + z)
  have h2 := htrans U u (-z)
  simp only [Finset.forall_mem_image, neg_add_rev, neg_neg, neg_add_cancel_right] at h1
  simpa only [sub_eq_add_neg, h2] using h1

variable [MeasureTheory.IsProbabilityMeasure μ]

/-- The reflection preserves the integral of an observable of finitely many spins. -/
private lemma integral_reflect
    (hrefl : ∀ (z : ℤ × ℤ × ℤ) (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool),
      μ {σ | ∀ i ∈ U, σ (z - i) = u i} = μ {σ | ∀ i ∈ U, σ i = u i})
    (z : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (G : ((ℤ × ℤ × ℤ) → Bool) → ℝ)
    (hG : ∀ σ₁ σ₂ : (ℤ × ℤ × ℤ) → Bool, (∀ i ∈ S, σ₁ i = σ₂ i) → G σ₁ = G σ₂) :
    ∫ σ, G (fun i => σ (z - i)) ∂μ = ∫ σ, G σ ∂μ := by
  let ext : SpinConfig ↥S → (ℤ × ℤ × ℤ) → Bool := fun τ i => if hi : i ∈ S then τ ⟨i, hi⟩ else false
  have hext : ∀ (τ : SpinConfig ↥S) (v : ↥S), ext τ v.1 = τ v := fun τ v => dite_eq_left v.2
  have hloc : ∀ σ : (ℤ × ℤ × ℤ) → Bool, G σ = G (ext fun v => σ v.1) := fun σ =>
    hG _ _ fun i hi => (hext (fun v => σ v.1) ⟨i, hi⟩).symm
  have h1 := integral_eq_table μ S (fun v => z - v.1) fun τ => G (ext τ)
  have h2 := integral_eq_table μ S (fun v => v.1) fun τ => G (ext τ)
  have hset : ∀ τ : SpinConfig ↥S, μ {σ | ∀ v : ↥S, σ (z - v.1) = τ v} =
      μ {σ | ∀ v : ↥S, σ v.1 = τ v} := by
    intro τ
    have h := hrefl z S (ext τ)
    have hiff : ∀ site : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ,
        {σ : (ℤ × ℤ × ℤ) → Bool | ∀ i ∈ S, σ (site i) = ext τ i} =
          {σ | ∀ v : ↥S, σ (site v.1) = τ v} := by
      intro site
      ext σ
      exact ⟨fun hσ v => (hσ v.1 v.2).trans (hext τ v),
        fun hσ i hi => (hσ ⟨i, hi⟩).trans (hext τ ⟨i, hi⟩).symm⟩
    rwa [hiff fun i => z - i, hiff fun i => i] at h
  calc ∫ σ, G (fun i => σ (z - i)) ∂μ
      = ∫ σ, G (ext fun v => σ (z - v.1)) ∂μ :=
        congrArg (MeasureTheory.integral μ) (funext fun σ => hloc fun i => σ (z - i))
    _ = ∫ σ, G (ext fun v => σ v.1) ∂μ := by
        rw [h1, h2]
        simp only [hset]
    _ = ∫ σ, G σ ∂μ := congrArg (MeasureTheory.integral μ) (funext fun σ => (hloc σ).symm)

private lemma mem_cube_reflect (z i : ℤ × ℤ × ℤ) (a : ℕ) :
    z - i ∈ PieceA.cubePts (0, 0, 0) a ↔ i ∈ PieceA.cubePts z a := by
  simp only [PieceA.mem_cubePts, Prod.fst_sub, Prod.snd_sub, sub_zero, abs_sub_comm z.1,
    abs_sub_comm z.2.1, abs_sub_comm z.2.2]

private lemma mem_cube_reflect' (z i : ℤ × ℤ × ℤ) (a : ℕ) :
    z - i ∈ PieceA.cubePts z a ↔ i ∈ PieceA.cubePts (0, 0, 0) a := by
  rw [← mem_cube_reflect, sub_sub_cancel]

private lemma sum_cube_reflect (z : ℤ × ℤ × ℤ) (a : ℕ) (g : ℤ × ℤ × ℤ → ℝ) :
    ∑ i ∈ PieceA.cubePts z a, g (z - i) = ∑ j ∈ PieceA.cubePts (0, 0, 0) a, g j :=
  Finset.sum_nbij' (fun i => z - i) (fun j => z - j)
    (fun i hi => (mem_cube_reflect z i a).mpr hi) (fun j hj => (mem_cube_reflect' z j a).mpr hj)
    (fun i _ => sub_sub_cancel z i) (fun j _ => sub_sub_cancel z j) fun _ _ => rfl

/-- All cubes of radius `a` have the same number of sites. -/
private lemma card_cube (z : ℤ × ℤ × ℤ) (a : ℕ) :
    ((PieceA.cubePts z a).card : ℝ) = ((PieceA.cubePts (0, 0, 0) a).card : ℝ) := by
  simpa using sum_cube_reflect z a fun _ => 1

private lemma pin_reflect_iff (z : ℤ × ℤ × ℤ) (a : ℕ) (e : Bool) (σ : (ℤ × ℤ × ℤ) → Bool) :
    (∀ i ∈ PieceA.cubePts (0, 0, 0) a, σ (z - i) = e) ↔ ∀ j ∈ PieceA.cubePts z a, σ j = e := by
  refine ⟨fun h j hj => ?_, fun h i hi => h _ ((mem_cube_reflect' z i a).mpr hi)⟩
  have h1 := h (z - j) ((mem_cube_reflect z j a).mpr hj)
  rwa [sub_sub_cancel] at h1

omit [MeasureTheory.IsProbabilityMeasure μ] in
/-- `B_0` and `B_z` have the same constant-pin masses under a reflection-invariant law. -/
private lemma mass_swap
    (hrefl : ∀ (z : ℤ × ℤ × ℤ) (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool),
      μ {σ | ∀ i ∈ U, σ (z - i) = u i} = μ {σ | ∀ i ∈ U, σ i = u i})
    (z : ℤ × ℤ × ℤ) (a : ℕ) (e : Bool) :
    μ {σ | ∀ i ∈ PieceA.cubePts (0, 0, 0) a, σ i = e} =
      μ {σ | ∀ i ∈ PieceA.cubePts z a, σ i = e} := by
  rw [← hrefl z (PieceA.cubePts (0, 0, 0) a) fun _ => e]
  exact congrArg μ (Set.ext (pin_reflect_iff z a e))

/-- `D_μ(Z_{B_z}, B_0) = D_μ(Z_{B_0}, B_z)` for a reflection-invariant law. -/
private lemma pinOsc_swap
    (hrefl : ∀ (z : ℤ × ℤ × ℤ) (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool),
      μ {σ | ∀ i ∈ U, σ (z - i) = u i} = μ {σ | ∀ i ∈ U, σ i = u i})
    (z : ℤ × ℤ × ℤ) (a : ℕ) (A_a : ℝ) (e : Bool) :
    (∫ σ in {σ : (ℤ × ℤ × ℤ) → Bool | ∀ i ∈ PieceA.cubePts (0, 0, 0) a, σ i = e},
        (∑ i ∈ PieceA.cubePts z a, spinVal (σ i)) /
          (((PieceA.cubePts z a).card : ℝ) * Real.sqrt A_a) ∂μ) /
        (μ {σ | ∀ i ∈ PieceA.cubePts (0, 0, 0) a, σ i = e}).toReal =
      (∫ σ in {σ : (ℤ × ℤ × ℤ) → Bool | ∀ i ∈ PieceA.cubePts z a, σ i = e},
        (∑ i ∈ PieceA.cubePts (0, 0, 0) a, spinVal (σ i)) /
          (((PieceA.cubePts (0, 0, 0) a).card : ℝ) * Real.sqrt A_a) ∂μ) /
        (μ {σ | ∀ i ∈ PieceA.cubePts z a, σ i = e}).toReal := by
  rw [mass_swap μ hrefl z a e, setIntegral_constPin, setIntegral_constPin, card_cube z a]
  refine congrArg (· / _) ?_
  rw [← integral_reflect μ hrefl z (PieceA.cubePts (0, 0, 0) a ∪ PieceA.cubePts z a)]
  · refine congrArg (MeasureTheory.integral μ)
      (funext fun σ => if_congr (pin_reflect_iff z a e σ) ?_ rfl)
    rw [sum_cube_reflect z a fun j => spinVal (σ j)]
  · intro σ₁ σ₂ hσ
    refine if_congr ⟨fun h i hi => ?_, fun h i hi => ?_⟩ ?_ rfl
    · rw [← hσ i (Finset.mem_union_left _ hi)]
      exact h i hi
    · rw [hσ i (Finset.mem_union_left _ hi)]
      exact h i hi
    · rw [Finset.sum_congr rfl fun i hi => by rw [hσ i (Finset.mem_union_right _ hi)]]

end Reflection

/-! ### Cauchy–Schwarz for `E|Z|` -/

/-- `E|f| ≤ |E f| + √(Var f)` for a finite probability table. -/
private lemma table_abs_mean_le {ι : Type} [Fintype ι] (p f : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) :
    ∑ i, p i * |f i| ≤ |∑ i, p i * f i| +
      Real.sqrt ((∑ i, p i * (f i * f i)) - (∑ i, p i * f i) * ∑ i, p i * f i) := by
  set c : ℝ := ∑ i, p i * f i with hc
  set t : ℝ := ∑ i, p i * |f i - c| with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (abs_nonneg _)
  have hsq : 0 ≤ ∑ i, p i * (|f i - c| - t) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hexpand : ∑ i, p i * (|f i - c| - t) ^ 2 =
      (∑ i, p i * (f i * f i)) - 2 * c * (∑ i, p i * f i) + c ^ 2 * (∑ i, p i) -
        2 * t * (∑ i, p i * |f i - c|) + t ^ 2 * ∑ i, p i := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := sq_abs (f i - c)
    linear_combination p i * h
  rw [hexpand, ← hc, ← ht, hp1] at hsq
  have hvar : t ≤ Real.sqrt ((∑ i, p i * (f i * f i)) - c * c) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hsplit : ∑ i, p i * |f i| ≤ t + |c| := by
    calc ∑ i, p i * |f i| ≤ ∑ i, (p i * |f i - c| + p i * |c|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (hp i)
          simpa using abs_add_le (f i - c) c
      _ = t + |c| := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]
  linarith

/-- `E|Z_B| ≤ b / √A + √C_Z` when `|E σ_i| ≤ b` and `Var Z_B ≤ C_Z`, for
`Z_B = (∑_{i ∈ B} σ_i) / (|B| √A)`. -/
private lemma integral_abs_blockSpin_le (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure μ] (B : Finset (ℤ × ℤ × ℤ)) (hB : B.Nonempty)
    (A b C_Z : ℝ) (hmag : ∀ i, |∫ σ, spinVal (σ i) ∂μ| ≤ b)
    (hvar : (∫ σ, (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A) *
          ((∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A)) ∂μ) -
        (∫ σ, (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A) ∂μ) *
          (∫ σ, (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A) ∂μ) ≤ C_Z) :
    ∫ σ, |(∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A)| ∂μ ≤
      b / Real.sqrt A + Real.sqrt C_Z := by
  have hcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  have hint : ∀ i : ℤ × ℤ × ℤ, MeasureTheory.Integrable
      (fun σ : (ℤ × ℤ × ℤ) → Bool => spinVal (σ i)) μ := fun i =>
    MeasureTheory.Integrable.comp_measurable (f := fun σ : (ℤ × ℤ × ℤ) → Bool => σ i)
      (g := spinVal) MeasureTheory.Integrable.of_finite (measurable_pi_apply i)
  have hmean : |∫ σ, (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A) ∂μ| ≤
      b / Real.sqrt A := by
    rw [MeasureTheory.integral_div, MeasureTheory.integral_finsetSum _ fun i _ => hint i, abs_div,
      abs_of_nonneg (mul_nonneg hcard.le (Real.sqrt_nonneg A))]
    have hsum : |∑ i ∈ B, ∫ σ, spinVal (σ i) ∂μ| ≤ (B.card : ℝ) * b := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hmag i).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    refine (div_le_div_of_nonneg_right hsum (mul_nonneg hcard.le (Real.sqrt_nonneg A))).trans ?_
    rw [mul_div_mul_left _ _ hcard.ne']
  let f : SpinConfig ↥B → ℝ := fun τ => (∑ v : ↥B, spinVal (τ v)) / ((B.card : ℝ) * Real.sqrt A)
  have hf : ∀ σ : (ℤ × ℤ × ℤ) → Bool,
      (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A) = f fun v => σ v.1 := by
    intro σ
    simp only [f]
    rw [Finset.sum_coe_sort B fun i => spinVal (σ i)]
  have htab := fun g : SpinConfig ↥B → ℝ => integral_eq_table μ B (fun v => v.1) g
  have hone := htab fun _ => 1
  simp only [mul_one, MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul]
    at hone
  have hcs := table_abs_mean_le
    (fun τ : SpinConfig ↥B => (μ {σ | ∀ v : ↥B, σ v.1 = τ v}).toReal) f
    (fun τ => ENNReal.toReal_nonneg) hone.symm
  rw [← htab f, ← htab fun τ => |f τ|, ← htab fun τ => f τ * f τ] at hcs
  simp only [hf] at hmean hvar ⊢
  exact hcs.trans (add_le_add hmean (Real.sqrt_le_sqrt hvar))

/-! ### The cube exhaustion of `ℤ³` -/

section CubeExhaustion

private lemma cubePts_mono (x : ℤ × ℤ × ℤ) {r r' : ℕ} (h : r ≤ r') :
    PieceA.cubePts x r ⊆ PieceA.cubePts x r' := by
  intro y hy
  rw [PieceA.mem_cubePts] at hy ⊢
  have h' : (r : ℤ) ≤ (r' : ℤ) := Int.ofNat_le.mpr h
  exact ⟨hy.1.trans h', hy.2.1.trans h', hy.2.2.trans h'⟩

private lemma exists_cube_superset (S : Finset (ℤ × ℤ × ℤ)) :
    ∃ n₀ : ℕ, S ⊆ PieceA.cubePts (0, 0, 0) n₀ := by
  refine ⟨S.sup fun i => i.1.natAbs + i.2.1.natAbs + i.2.2.natAbs, fun i hi => ?_⟩
  have h := Finset.le_sup (f := fun i : ℤ × ℤ × ℤ => i.1.natAbs + i.2.1.natAbs + i.2.2.natAbs) hi
  rw [PieceA.mem_cubePts]
  simp only [abs_le, sub_zero] at h ⊢
  omega

/-- `law_limits` along the cubes `Q_n(0)`. A finite set `B ⊆ ℤ³` is read inside `Q_n(0)` as the set
of vertices of `Q_n(0)` that lie in `B`. -/
theorem group2P2_cube_limits (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure μ]
    (M : ∀ n : ℕ, FiniteIsingModel ↥(PieceA.cubePts (0, 0, 0) n))
    (hexh : ∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool), Filter.Tendsto
      (fun n => ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) =>
        ∀ v, v.1 ∈ U → σ v = u v.1), (M n).prob σ)
      Filter.atTop (nhds (μ {σ | ∀ i ∈ U, σ i = u i}).toReal))
    (hpos : ∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool),
      0 < (μ {σ | ∀ i ∈ U, σ i = u i}).toReal)
    (B₀ B_z : Finset (ℤ × ℤ × ℤ)) (A_a : ℝ) :
    let covμ : (((ℤ × ℤ × ℤ) → Bool) → ℝ) → (((ℤ × ℤ × ℤ) → Bool) → ℝ) → ℝ :=
      fun F G => (∫ σ, F σ * G σ ∂μ) - (∫ σ, F σ ∂μ) * (∫ σ, G σ ∂μ)
    let pinOscμ : (((ℤ × ℤ × ℤ) → Bool) → ℝ) → Finset (ℤ × ℤ × ℤ) → ℝ := fun F B =>
      (∫ σ in {σ | ∀ i ∈ B, σ i = true}, F σ ∂μ) / (μ {σ | ∀ i ∈ B, σ i = true}).toReal -
        (∫ σ in {σ | ∀ i ∈ B, σ i = false}, F σ ∂μ) / (μ {σ | ∀ i ∈ B, σ i = false}).toReal
    let Z : Finset (ℤ × ℤ × ℤ) → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun B σ =>
      (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A_a)
    let W : Bool → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun e σ =>
      spinVal e * (if ∀ i ∈ B₀, σ i = e then 1 else 0) / (μ {σ | ∀ i ∈ B₀, σ i = e}).toReal
    let lift : (n : ℕ) → Finset (ℤ × ℤ × ℤ) → Finset ↥(PieceA.cubePts (0, 0, 0) n) :=
      fun _ B => Finset.univ.filter fun v => v.1 ∈ B
    let Z_n : (n : ℕ) → Finset (ℤ × ℤ × ℤ) → SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) → ℝ :=
      fun n B σ => (∑ v ∈ lift n B, spinVal (σ v)) / (((lift n B).card : ℝ) * Real.sqrt A_a)
    let W_n : (n : ℕ) → Bool → SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) → ℝ := fun n e σ =>
      spinVal e * (if ∀ v : ↥(lift n B₀), σ v.1 = e then 1 else 0) /
        ∑ ρ ∈ pinConfigs (lift n B₀) (fun _ => e), (M n).prob ρ
    (∀ e : Bool, Filter.Tendsto (fun n => (M n).pinOsc (W_n n e) (lift n B_z))
      Filter.atTop (nhds (pinOscμ (W e) B_z)) ∧ 0 ≤ pinOscμ (W e) B_z) ∧
    (Filter.Tendsto (fun n => (M n).pinOsc (Z_n n B₀) (lift n B_z))
      Filter.atTop (nhds (pinOscμ (Z B₀) B_z)) ∧ 0 ≤ pinOscμ (Z B₀) B_z) ∧
    (Filter.Tendsto (fun n => (M n).cov (Z_n n B₀) (Z_n n B_z)) Filter.atTop
      (nhds (covμ (Z B₀) (Z B_z))) ∧ 0 ≤ covμ (Z B₀) (Z B_z)) ∧
    (∀ e : Bool, Filter.Tendsto (fun n => (M n).cov (W_n n e) (Z_n n B_z))
      Filter.atTop (nhds (covμ (W e) (Z B_z))) ∧ 0 ≤ covμ (W e) (Z B_z) ∧
      covμ (W e) (Z B_z) ≤ pinOscμ (Z B_z) B₀) ∧
    Filter.Tendsto (fun n => (M n).expect (fun σ => |Z_n n B₀ σ|)) Filter.atTop
      (nhds (∫ σ, |Z B₀ σ| ∂μ)) := by
  intro covμ pinOscμ Z W lift Z_n W_n
  obtain ⟨n₀, hn₀⟩ := exists_cube_superset (B₀ ∪ B_z)
  set S : Finset (ℤ × ℤ × ℤ) := B₀ ∪ B_z with hS
  have hSn : ∀ n, S ⊆ PieceA.cubePts (0, 0, 0) (n + n₀) := fun n =>
    hn₀.trans (cubePts_mono _ (Nat.le_add_left n₀ n))
  let emb : ∀ n, ↥S ↪ ↥(PieceA.cubePts (0, 0, 0) (n + n₀)) := fun n =>
    ⟨fun v => ⟨v.1, hSn n v.2⟩, fun _ _ hvw => Subtype.ext (Subtype.mk.inj hvw)⟩
  have hmarg : ∀ τ : SpinConfig ↥S, Filter.Tendsto (fun n => ∑ σ ∈ Finset.univ.filter
      (fun σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) (n + n₀)) => ∀ x : ↥S, σ (emb n x) = τ x),
        (M (n + n₀)).prob σ)
      Filter.atTop (nhds (μ {σ | ∀ x : ↥S, σ x.1 = τ x}).toReal) := by
    intro τ
    let u : ℤ × ℤ × ℤ → Bool := fun i => if hi : i ∈ S then τ ⟨i, hi⟩ else false
    have hu : ∀ x : ↥S, u x.1 = τ x := fun x => dite_eq_left x.2
    have h := (Filter.tendsto_add_atTop_iff_nat n₀).mpr (hexh S u)
    have hset : {σ : (ℤ × ℤ × ℤ) → Bool | ∀ i ∈ S, σ i = u i} = {σ | ∀ x : ↥S, σ x.1 = τ x} := by
      ext σ
      exact ⟨fun hσ x => (hσ x.1 x.2).trans (hu x),
        fun hσ i hi => (hσ ⟨i, hi⟩).trans (hu ⟨i, hi⟩).symm⟩
    rw [hset] at h
    refine h.congr fun n => Finset.sum_congr (Finset.filter_congr fun σ _ => ?_) fun _ _ => rfl
    exact ⟨fun hσ x => (hσ (emb n x) x.2).trans (hu x),
      fun hσ v hv => (hσ ⟨v.1, hv⟩).trans (hu ⟨v.1, hv⟩).symm⟩
  have hmap : ∀ {B : Finset (ℤ × ℤ × ℤ)}, B ⊆ S → ∀ n,
      (Finset.univ.filter fun v : ↥S => v.1 ∈ B).map (emb n) = lift (n + n₀) B := by
    intro B hB n
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, lift]
    exact ⟨fun ⟨x, hx, hxv⟩ => hxv ▸ hx, fun hv => ⟨⟨v.1, hB hv⟩, hv, rfl⟩⟩
  have hsum : ∀ {B : Finset (ℤ × ℤ × ℤ)}, B ⊆ S → ∀ n
      (g : ↥(PieceA.cubePts (0, 0, 0) (n + n₀)) → ℝ),
      ∑ v ∈ Finset.univ.filter (fun v : ↥S => v.1 ∈ B), g (emb n v) =
        ∑ v ∈ lift (n + n₀) B, g v := by
    intro B hB n g
    rw [← hmap hB n, Finset.sum_map]
  have hcard : ∀ {B : Finset (ℤ × ℤ × ℤ)}, B ⊆ S → ∀ n,
      ((lift (n + n₀) B).card : ℝ) = (B.card : ℝ) := by
    intro B hB n
    have h1 := hsum hB n fun _ => 1
    have h2 := sum_vertices hB fun _ => 1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1 h2
    rw [← h1, h2]
  have hB₀ : B₀ ⊆ S := Finset.subset_union_left
  have hB_z : B_z ⊆ S := Finset.subset_union_right
  have hd : ∀ B : Finset (ℤ × ℤ × ℤ), 0 ≤ (B.card : ℝ) * Real.sqrt A_a := fun B => by positivity
  have hlim := law_limits μ hB₀ hB_z (fun n => M (n + n₀)) emb hmarg _ _ (hd B₀) (hd B_z)
    (fun e => hpos B₀ fun _ => e) fun e => hpos B_z fun _ => e
  dsimp only at hlim
  have hZeq : ∀ {B : Finset (ℤ × ℤ × ℤ)}, B ⊆ S → ∀ n
      (σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) (n + n₀))),
      (∑ v ∈ Finset.univ.filter (fun v : ↥S => v.1 ∈ B), spinVal (σ (emb n v))) /
        ((B.card : ℝ) * Real.sqrt A_a) = Z_n (n + n₀) B σ := by
    intro B hB n σ
    simp only [Z_n, hcard hB n]
    rw [hsum hB n fun v => spinVal (σ v)]
  have hiff : ∀ n (e : Bool) (σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) (n + n₀))),
      (∀ v : ↥(Finset.univ.filter fun v : ↥S => v.1 ∈ B₀), σ (emb n v.1) = e) ↔
        ∀ v : ↥(lift (n + n₀) B₀), σ v.1 = e := by
    intro n e σ
    rw [← hmap hB₀ n]
    constructor
    · rintro h ⟨v, hv⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
      exact h ⟨x, hx⟩
    · exact fun h x => h ⟨emb n x.1, Finset.mem_map_of_mem _ x.2⟩
  have hZfun : ∀ {B : Finset (ℤ × ℤ × ℤ)}, B ⊆ S → ∀ n,
      (fun σ => (∑ v ∈ Finset.univ.filter (fun v : ↥S => v.1 ∈ B), spinVal (σ (emb n v))) /
        ((B.card : ℝ) * Real.sqrt A_a)) = Z_n (n + n₀) B := fun hB n => funext (hZeq hB n)
  have hWfun : ∀ n (e : Bool), (fun σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) (n + n₀)) =>
      spinVal e * (if ∀ v : ↥(Finset.univ.filter fun v : ↥S => v.1 ∈ B₀), σ (emb n v.1) = e
        then 1 else 0) /
        ∑ ρ ∈ pinConfigs ((Finset.univ.filter fun v : ↥S => v.1 ∈ B₀).map (emb n)) (fun _ => e),
          (M (n + n₀)).prob ρ) = W_n (n + n₀) e := by
    intro n e
    have hmass : ∀ {A A' : Finset ↥(PieceA.cubePts (0, 0, 0) (n + n₀))}, A = A' →
        ∑ ρ ∈ pinConfigs A (fun _ => e), (M (n + n₀)).prob ρ =
          ∑ ρ ∈ pinConfigs A' (fun _ => e), (M (n + n₀)).prob ρ := by
      rintro A _ rfl
      rfl
    funext σ
    simp only [hiff, hmass (hmap hB₀ n), W_n]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hlim
  refine ⟨fun e => ⟨?_, (h1 e).2⟩, ⟨?_, h2.2⟩, ⟨?_, h3.2⟩, fun e => ⟨?_, (h4 e).2⟩, ?_⟩
  · refine (Filter.tendsto_add_atTop_iff_nat n₀).mp ((h1 e).1.congr fun n => ?_)
    rw [hWfun, hmap hB_z]
  · refine (Filter.tendsto_add_atTop_iff_nat n₀).mp (h2.1.congr fun n => ?_)
    rw [hZfun hB₀, hmap hB_z]
  · refine (Filter.tendsto_add_atTop_iff_nat n₀).mp (h3.1.congr fun n => ?_)
    rw [hZfun hB₀, hZfun hB_z]
  · refine (Filter.tendsto_add_atTop_iff_nat n₀).mp ((h4 e).1.congr fun n => ?_)
    rw [hWfun, hZfun hB_z]
  · refine (Filter.tendsto_add_atTop_iff_nat n₀).mp (h5.congr fun n => ?_)
    simp only [hZeq hB₀]

end CubeExhaustion

/-! ### Euclidean and coordinate geometry on `ℤ³` -/

section Geometry

/-- If every coordinate is at most `c` in absolute value, the Euclidean length is at most `√3 c`. -/
private lemma sqrt_le_of_coords {x y w c : ℝ} (hx : |x| ≤ c) (hy : |y| ≤ c) (hw : |w| ≤ c) :
    Real.sqrt (x ^ 2 + y ^ 2 + w ^ 2) ≤ Real.sqrt 3 * c := by
  have hc : 0 ≤ c := (abs_nonneg x).trans hx
  have hsq : ∀ {t : ℝ}, |t| ≤ c → t ^ 2 ≤ c ^ 2 :=
    fun ht => sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith [hsq hx, hsq hy, hsq hw]

/-- Triangle inequality for the explicit Euclidean length on `ℤ³`. -/
private lemma eucNorm_triangle (z w : ℤ × ℤ × ℤ) :
    Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) ≤
      Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
        ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) +
      Real.sqrt ((w.1 : ℝ) ^ 2 + (w.2.1 : ℝ) ^ 2 + (w.2.2 : ℝ) ^ 2) := by
  generalize (z.1 : ℝ) = z₁
  generalize (z.2.1 : ℝ) = z₂
  generalize (z.2.2 : ℝ) = z₃
  generalize (w.1 : ℝ) = w₁
  generalize (w.2.1 : ℝ) = w₂
  generalize (w.2.2 : ℝ) = w₃
  have hD : 0 ≤ (w₁ - z₁) ^ 2 + (w₂ - z₂) ^ 2 + (w₃ - z₃) ^ 2 := by positivity
  have hW : 0 ≤ w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2 := by positivity
  have hcs : |(w₁ - z₁) * w₁ + (w₂ - z₂) * w₂ + (w₃ - z₃) * w₃| ≤
      Real.sqrt ((w₁ - z₁) ^ 2 + (w₂ - z₂) ^ 2 + (w₃ - z₃) ^ 2) *
        Real.sqrt (w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) := by
    rw [← Real.sqrt_mul hD]
    refine Real.abs_le_sqrt ?_
    nlinarith [sq_nonneg ((w₁ - z₁) * w₂ - (w₂ - z₂) * w₁),
      sq_nonneg ((w₁ - z₁) * w₃ - (w₃ - z₃) * w₁), sq_nonneg ((w₂ - z₂) * w₃ - (w₃ - z₃) * w₂)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hD, Real.sq_sqrt hW]
  linarith [neg_le_of_abs_le hcs]

/-- A site at Euclidean distance at least `ρ > √3 m` from the origin has a coordinate larger than
`m` in absolute value. -/
private lemma exists_large_coord {z : ℤ × ℤ × ℤ} {m : ℕ} {ρ : ℝ}
    (hz : ρ ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2))
    (hm : Real.sqrt 3 * (m : ℝ) < ρ) :
    (m : ℤ) < |z.1| ∨ (m : ℤ) < |z.2.1| ∨ (m : ℤ) < |z.2.2| := by
  by_contra hcon
  rw [not_or, not_or, not_lt, not_lt, not_lt] at hcon
  have hcast : ∀ {t : ℤ}, |t| ≤ (m : ℤ) → |(t : ℝ)| ≤ (m : ℝ) := fun ht => by exact_mod_cast ht
  have h := sqrt_le_of_coords (hcast hcon.1) (hcast hcon.2.1) (hcast hcon.2.2)
  linarith

/-- The scale condition `(4 L + 1) √3 λ < 1 / 2` with `a ≤ λ R` gives `√3 (4 L + 1) a < R / 2`. -/
private lemma scale_separation {R L a : ℕ} {lam : ℝ} (ha : 1 ≤ a) (haR : (a : ℝ) ≤ lam * (R : ℝ))
    (hlam : (4 * (L : ℝ) + 1) * Real.sqrt 3 * lam < 1 / 2) :
    0 < (R : ℝ) ∧ Real.sqrt 3 * (((4 * L + 1) * a : ℕ) : ℝ) < (1 / 2) * (R : ℝ) := by
  have ha' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hR : 0 < (R : ℝ) := by
    refine lt_of_le_of_ne (Nat.cast_nonneg R) fun h0 => ?_
    rw [← h0, mul_zero] at haR
    linarith
  refine ⟨hR, ?_⟩
  push_cast
  calc Real.sqrt 3 * ((4 * (L : ℝ) + 1) * (a : ℝ))
      ≤ Real.sqrt 3 * ((4 * (L : ℝ) + 1) * (lam * (R : ℝ))) := by gcongr
    _ = (4 * (L : ℝ) + 1) * Real.sqrt 3 * lam * (R : ℝ) := by ring
    _ < (1 / 2) * (R : ℝ) := mul_lt_mul_of_pos_right hlam hR

/-- `B_0 = Q_a(0)` misses `Q_{4 L a}(z)` when `|z| ≥ R / 2`. -/
private lemma disjoint_far_cube {R L a : ℕ} {z : ℤ × ℤ × ℤ}
    (hsep : Real.sqrt 3 * (((4 * L + 1) * a : ℕ) : ℝ) < (1 / 2) * (R : ℝ))
    (hz : (1 / 2) * (R : ℝ) ≤
      Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2)) :
    Disjoint (PieceA.cubePts (0, 0, 0) a) (PieceA.cubePts z (4 * L * a)) := by
  refine Finset.disjoint_left.mpr fun y hy0 hyz => ?_
  rw [PieceA.mem_cubePts] at hy0 hyz
  have hlarge := exists_large_coord hz hsep
  push_cast at hlarge hyz
  have hsum : ((4 * (L : ℤ) + 1) * (a : ℤ)) = 4 * (L : ℤ) * (a : ℤ) + (a : ℤ) := by ring
  rw [hsum] at hlarge
  generalize 4 * (L : ℤ) * (a : ℤ) = m at hlarge hyz
  have hstep : ∀ {s t : ℤ}, |s - 0| ≤ (a : ℤ) → |s - t| ≤ m → |t| ≤ m + (a : ℤ) := by
    intro s t h1 h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rcases hlarge with h | h | h
  · exact absurd (hstep hy0.1 hyz.1) (not_le.mpr h)
  · exact absurd (hstep hy0.2.1 hyz.2.1) (not_le.mpr h)
  · exact absurd (hstep hy0.2.2 hyz.2.2) (not_le.mpr h)

/-- Two points of a cube of radius `r` are closer, in the maximum norm, than any of them is to a
point with a coordinate at distance at least `3 r` from the center. -/
private lemma supDist_le_of_far {c x x' y : ℤ × ℤ × ℤ} {r : ℕ} (hx : x ∈ PieceA.cubePts c r)
    (hx' : x' ∈ PieceA.cubePts c r)
    (hy : 3 * (r : ℤ) ≤ |y.1 - c.1| ∨ 3 * (r : ℤ) ≤ |y.2.1 - c.2.1| ∨
      3 * (r : ℤ) ≤ |y.2.2 - c.2.2|) :
    max |x.1 - x'.1| (max |x.2.1 - x'.2.1| |x.2.2 - x'.2.2|) ≤
      max |x.1 - y.1| (max |x.2.1 - y.2.1| |x.2.2 - y.2.2|) := by
  rw [PieceA.mem_cubePts] at hx hx'
  have hdiam : ∀ {s t u : ℤ}, |s - u| ≤ (r : ℤ) → |t - u| ≤ (r : ℤ) → |s - t| ≤ 2 * (r : ℤ) := by
    intro s t u h1 h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hfar : ∀ {s t u : ℤ}, |s - u| ≤ (r : ℤ) → 3 * (r : ℤ) ≤ |t - u| → 2 * (r : ℤ) ≤ |s - t| := by
    intro s t u h1 h2
    have h3 := abs_sub_le t s u
    rw [abs_sub_comm t s] at h3
    linarith
  have hleft : max |x.1 - x'.1| (max |x.2.1 - x'.2.1| |x.2.2 - x'.2.2|) ≤ 2 * (r : ℤ) :=
    max_le (hdiam hx.1 hx'.1) (max_le (hdiam hx.2.1 hx'.2.1) (hdiam hx.2.2 hx'.2.2))
  refine hleft.trans ?_
  rcases hy with h | h | h
  · exact le_max_of_le_left (hfar hx.1 h)
  · exact le_max_of_le_right (le_max_of_le_left (hfar hx.2.1 h))
  · exact le_max_of_le_right (le_max_of_le_right (hfar hx.2.2 h))

end Geometry

/-! ### The enlargement `(3.3)` inside `Q_n(0)` -/

section Enlargement

/-- The faces of `Q_{3 L a}(z)` split into `p ≤ 6 (6 L + 1)²` disjoint patches, each inside a cube
of radius `a` whose center is within `3 L a` of `z` in every coordinate. -/
private lemma exists_face_patches {L a : ℕ} (hL : 1 ≤ L) (ha : 1 ≤ a) (z : ℤ × ℤ × ℤ) :
    ∃ (p : ℕ) (P : Fin p → Finset (ℤ × ℤ × ℤ)) (w : Fin p → ℤ × ℤ × ℤ),
      p ≤ 6 * (6 * L + 1) ^ 2 ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      Finset.univ.biUnion P = PieceA.cubeFaces z (3 * L * a) ∧
      (∀ j, P j ⊆ PieceA.cubePts (w j) a) ∧
      (∀ j, w j ∈ PieceA.cubePts z (3 * L * a)) ∧
      Disjoint (PieceA.cubePts z (L * a)) (PieceA.cubeFaces z (3 * L * a)) ∧
      ∀ x ∈ PieceA.cubePts z (3 * L * a), x ∉ PieceA.cubeFaces z (3 * L * a) →
        ∀ y ∉ PieceA.cubePts z (3 * L * a),
          |x.1 - y.1| + |x.2.1 - y.2.1| + |x.2.2 - y.2.2| ≠ 1 := by
  obtain ⟨p, P, w, hp, hdisj, hun, hsub, hw, hinner, hsep⟩ :=
    sec3_cube_enlargement_partition_and_limsup_uv_recurrence_proof.1 L a z hL ha
  have hcast : 3 * (L : ℤ) * (a : ℤ) = ((3 * L * a : ℕ) : ℤ) := by push_cast; ring
  have hcast' : (L : ℤ) * (a : ℤ) = ((L * a : ℕ) : ℤ) := by push_cast; ring
  simp only [hcast, hcast'] at hun hw hinner hsep
  refine ⟨p, P, w, hp, hdisj, hun, fun j => ?_, fun j => PieceA.mem_cubePts.mpr (hw j), hinner,
    hsep⟩
  by_cases hne : (P j).Nonempty
  · exact (hsub j hne).2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact Finset.empty_subset _

/-- `(3.3)` in `Q_n(0)`: an increasing `F` of the spins in `B₀`, with `B₀` outside `Q_{3 L a}(z)`,
satisfies `D(F, Q_{L a}(z)) ≤ c₁ ∑_j D(F, Q_a(w_j))`. -/
private lemma cube_enlargement {n : ℕ} {β h : ℝ} (hβ : 0 ≤ β) {L a : ℕ} {z : ℤ × ℤ × ℤ}
    {B₀ : Finset (ℤ × ℤ × ℤ)} (hB₀ : Disjoint B₀ (PieceA.cubePts z (3 * L * a)))
    {p : ℕ} {P : Fin p → Finset (ℤ × ℤ × ℤ)} {w : Fin p → ℤ × ℤ × ℤ}
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hun : Finset.univ.biUnion P = PieceA.cubeFaces z (3 * L * a))
    (hsub : ∀ j, P j ⊆ PieceA.cubePts (w j) a)
    (hinner : Disjoint (PieceA.cubePts z (L * a)) (PieceA.cubeFaces z (3 * L * a)))
    (hsep : ∀ x ∈ PieceA.cubePts z (3 * L * a), x ∉ PieceA.cubeFaces z (3 * L * a) →
      ∀ y ∉ PieceA.cubePts z (3 * L * a),
        |x.1 - y.1| + |x.2.1 - y.2.1| + |x.2.2 - y.2.2| ≠ 1)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) :
    let M := PieceA.freeCubeModel (0, 0, 0) n β h hβ
    let lift : Finset (ℤ × ℤ × ℤ) → Finset ↥(PieceA.cubePts (0, 0, 0) n) := fun B =>
      Finset.univ.filter fun v => v.1 ∈ B
    (∀ (e : Bool) (τ : SpinConfig ↥(lift (PieceA.cubeFaces z (3 * L * a)))),
      M.condExpect (lift (PieceA.cubeFaces z (3 * L * a))) τ
        (fun σ => if ∀ v : ↥(lift (PieceA.cubePts z (L * a))), σ v.1 = e then
          (∑ ρ ∈ pinConfigs (lift (PieceA.cubePts z (L * a))) (fun _ => e), M.prob ρ)⁻¹ else 0) ≤
        c₁) →
    ∀ F : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) → ℝ, Monotone F →
      (∀ σ₁ σ₂ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n),
        (∀ v ∈ lift B₀, σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
      M.pinOsc F (lift (PieceA.cubePts z (L * a))) ≤
        c₁ * ∑ j : Fin p, M.pinOsc F (lift (PieceA.cubePts (w j) a)) := by
  intro M lift hratio F hF hloc
  have hmem : ∀ (B : Finset (ℤ × ℤ × ℤ)) (v : ↥(PieceA.cubePts (0, 0, 0) n)),
      v ∈ lift B ↔ v.1 ∈ B := fun B v => by simp [lift]
  have hldisj : ∀ {A B : Finset (ℤ × ℤ × ℤ)}, Disjoint A B → Disjoint (lift A) (lift B) :=
    fun hAB => Finset.disjoint_left.mpr fun v hvA hvB =>
      Finset.disjoint_left.mp hAB ((hmem _ v).mp hvA) ((hmem _ v).mp hvB)
  have hlun : Finset.univ.biUnion (fun j => lift (P j)) =
      lift (PieceA.cubeFaces z (3 * L * a)) := by
    ext v
    rw [hmem, ← hun]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hmem]
  have hfaces : PieceA.cubeFaces z (3 * L * a) ⊆ PieceA.cubePts z (3 * L * a) :=
    Finset.filter_subset _ _
  have hinner_sub : PieceA.cubePts z (L * a) ⊆ PieceA.cubePts z (3 * L * a) :=
    cubePts_mono z (Nat.mul_le_mul_right a (Nat.le_mul_of_pos_left L (by norm_num)))
  let Ext : Finset ↥(PieceA.cubePts (0, 0, 0) n) :=
    Finset.univ.filter fun v => v.1 ∉ PieceA.cubePts z (3 * L * a)
  have hExt : ∀ v, v ∈ Ext ↔ v.1 ∉ PieceA.cubePts z (3 * L * a) := fun v => by simp [Ext]
  have hExt_disj : ∀ {A : Finset (ℤ × ℤ × ℤ)}, A ⊆ PieceA.cubePts z (3 * L * a) →
      Disjoint Ext (lift A) := fun hA => Finset.disjoint_left.mpr fun v hvE hvA =>
    (hExt v).mp hvE (hA ((hmem _ v).mp hvA))
  have hratio' : ∀ (D : Finset ↥(PieceA.cubePts (0, 0, 0) n)),
      D = lift (PieceA.cubeFaces z (3 * L * a)) → ∀ (e : Bool) (τ : SpinConfig ↥D),
        M.condExpect D τ (fun σ => if ∀ v : ↥(lift (PieceA.cubePts z (L * a))), σ v.1 = e then
          (∑ ρ ∈ pinConfigs (lift (PieceA.cubePts z (L * a))) (fun _ => e), M.prob ρ)⁻¹ else 0) ≤
          c₁ := by
    rintro _ rfl
    exact hratio
  refine finite_ising_two_shell_patch_contraction_and_enlargement_proof.2.2.1 M
    (lift (PieceA.cubePts z (L * a))) Ext (fun j => lift (P j))
    (fun j => lift (PieceA.cubePts (w j) a)) ?_ (fun i j hij => hldisj (hdisj i j hij)) ?_
    (hExt_disj hinner_sub) ?_ ?_ F hF ?_ c₁ hc₁ (hratio' _ hlun)
  · exact fun j v hv => (hmem _ v).mpr (hsub j ((hmem _ v).mp hv))
  · rw [hlun]
    exact hExt_disj hfaces
  · rw [hlun]
    exact (hldisj hinner).symm
  · intro x hx y hy
    rw [hlun, Finset.mem_union, not_or, hExt, not_not, hmem] at hy
    have hne := hsep y.1 hy.1 hy.2 x.1 ((hExt x).mp hx)
    refine ite_eq_right fun h1 => hne ?_
    rw [abs_sub_comm y.1.1, abs_sub_comm y.1.2.1, abs_sub_comm y.1.2.2]
    exact h1
  · intro σ₁ σ₂ hσ
    refine hloc σ₁ σ₂ fun v hv => hσ v ((hExt v).mpr ?_)
    exact Finset.disjoint_left.mp hB₀ ((hmem _ v).mp hv)

end Enlargement

/-! ### The recurrences and the uniform bound for the infinite-volume law -/

section Recurrence

/-- The finite-volume local test and enlargement pass to the limit; with at most `6 (6 L + 1)²`
patches the factor in front of the common patch bound `s` is `1 / 4`. -/
private lemma limit_recurrence {p L : ℕ} {c₁ K s d b : ℝ} {d_n e_n b_n : ℕ → ℝ}
    {x_n : ℕ → Fin p → ℝ} {x : Fin p → ℝ}
    (hd : Filter.Tendsto d_n Filter.atTop (nhds d))
    (hb : Filter.Tendsto b_n Filter.atTop (nhds b))
    (hx : ∀ j, Filter.Tendsto (fun n => x_n n j) Filter.atTop (nhds (x j)))
    (htest : ∀ᶠ n in Filter.atTop,
      d_n n ≤ 1 / (4 * (c₁ * 6 * (6 * (L : ℝ) + 1) ^ 2)) * e_n n + K * b_n n)
    (henl : ∀ᶠ n in Filter.atTop, e_n n ≤ c₁ * ∑ j, x_n n j)
    (hc₁ : 0 < c₁) (hp : p ≤ 6 * (6 * L + 1) ^ 2) (hs : 0 ≤ s) (hxs : ∀ j, x j ≤ s) :
    d ≤ (1 / 4 : ℝ) * s + K * b := by
  set D : ℝ := 6 * (6 * (L : ℝ) + 1) ^ 2 with hD
  have hDpos : 0 < D := by positivity
  have hη : 1 / (4 * (c₁ * 6 * (6 * (L : ℝ) + 1) ^ 2)) = 1 / (4 * (c₁ * D)) := by
    rw [hD]; ring
  have hlim : d ≤ 1 / (4 * (c₁ * D)) * (c₁ * ∑ j, x j) + K * b := by
    refine le_of_tendsto_of_tendsto hd
      (((tendsto_finsetSum _ fun j _ => hx j).const_mul c₁ |>.const_mul _).add (hb.const_mul K)) ?_
    filter_upwards [htest, henl] with n h1 h2
    rw [hη] at h1
    exact h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left h2 (by positivity)) _)
  have hpD : (p : ℝ) ≤ D := by rw [hD]; exact_mod_cast hp
  have hsum : ∑ j, x j ≤ D * s := by
    calc ∑ j, x j ≤ ∑ _j : Fin p, s := Finset.sum_le_sum fun j _ => hxs j
      _ = (p : ℝ) * s := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ D * s := mul_le_mul_of_nonneg_right hpD hs
  have hbound : 1 / (4 * (c₁ * D)) * (c₁ * ∑ j, x j) ≤ (1 / 4 : ℝ) * s := by
    calc 1 / (4 * (c₁ * D)) * (c₁ * ∑ j, x j)
        ≤ 1 / (4 * (c₁ * D)) * (c₁ * (D * s)) := by gcongr
      _ = (1 / 4 : ℝ) * s := by field_simp
  linarith

/-- Clause 3 of the main theorem, for a law invariant under every reflection `i ↦ z - i`. -/
private lemma uv_recurrences (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool))
    [MeasureTheory.IsProbabilityMeasure μ]
    (hrefl : ∀ (z : ℤ × ℤ × ℤ) (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool),
      μ {σ | ∀ i ∈ U, σ (z - i) = u i} = μ {σ | ∀ i ∈ U, σ i = u i})
    (R L a : ℕ) (A_a lam β h K_loc c₁ c_half S C_m C_Z C_Z1 : ℝ) (hβ : 0 ≤ β)
    (hL : 1 ≤ L) (ha : 1 ≤ a) (haR : (a : ℝ) ≤ lam * (R : ℝ))
    (hlam : (4 * (L : ℝ) + 1) * Real.sqrt 3 * lam < 1 / 2)
    (hK : 0 ≤ K_loc) (hc₁ : 0 < c₁) (hc_half : 0 ≤ c_half) :
    let covμ : (((ℤ × ℤ × ℤ) → Bool) → ℝ) → (((ℤ × ℤ × ℤ) → Bool) → ℝ) → ℝ :=
      fun F G => (∫ σ, F σ * G σ ∂μ) - (∫ σ, F σ ∂μ) * (∫ σ, G σ ∂μ)
    let pinOscμ : (((ℤ × ℤ × ℤ) → Bool) → ℝ) → Finset (ℤ × ℤ × ℤ) → ℝ := fun F B =>
      (∫ σ in {σ | ∀ i ∈ B, σ i = true}, F σ ∂μ) / (μ {σ | ∀ i ∈ B, σ i = true}).toReal -
        (∫ σ in {σ | ∀ i ∈ B, σ i = false}, F σ ∂μ) / (μ {σ | ∀ i ∈ B, σ i = false}).toReal
    let Z : ℤ × ℤ × ℤ → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun w σ =>
      (∑ i ∈ PieceA.cubePts w a, spinVal (σ i)) /
        (((PieceA.cubePts w a).card : ℝ) * Real.sqrt A_a)
    let W : Bool → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun e σ =>
      spinVal e * (if ∀ i ∈ PieceA.cubePts (0, 0, 0) a, σ i = e then 1 else 0) /
        (μ {σ | ∀ i ∈ PieceA.cubePts (0, 0, 0) a, σ i = e}).toReal
    let eucNorm : ℤ × ℤ × ℤ → ℝ := fun z =>
      Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2)
    let M : (n : ℕ) → FiniteIsingModel ↥(PieceA.cubePts (0, 0, 0) n) :=
      fun n => PieceA.freeCubeModel (0, 0, 0) n β h hβ
    let lift : (n : ℕ) → Finset (ℤ × ℤ × ℤ) → Finset ↥(PieceA.cubePts (0, 0, 0) n) :=
      fun _ B => Finset.univ.filter fun v => v.1 ∈ B
    let Z_n : (n : ℕ) → ℤ × ℤ × ℤ → SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) → ℝ :=
      fun n w σ => (∑ v ∈ lift n (PieceA.cubePts w a), spinVal (σ v)) /
        (((lift n (PieceA.cubePts w a)).card : ℝ) * Real.sqrt A_a)
    let W_n : (n : ℕ) → Bool → SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) → ℝ := fun n e σ =>
      spinVal e *
          (if ∀ v : ↥(lift n (PieceA.cubePts (0, 0, 0) a)), σ v.1 = e then 1 else 0) /
        ∑ ρ ∈ pinConfigs (lift n (PieceA.cubePts (0, 0, 0) a)) (fun _ => e), (M n).prob ρ
    let LocalTest : (n : ℕ) → ℤ × ℤ × ℤ →
        (SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) → ℝ) → Prop := fun n z F =>
      (M n).pinOsc F (lift n (PieceA.cubePts z a)) ≤
        1 / (4 * (c₁ * 6 * (6 * (L : ℝ) + 1) ^ 2)) *
          (M n).pinOsc F (lift n (PieceA.cubePts z (L * a))) + K_loc * (M n).cov F (Z_n n z)
    let RatioBound : ℕ → Finset (ℤ × ℤ × ℤ) → Finset (ℤ × ℤ × ℤ) → ℝ → Prop := fun n E D c =>
      ∀ (e : Bool) (τ : SpinConfig ↥(lift n D)), (M n).condExpect (lift n D) τ
        (fun σ => if ∀ v : ↥(lift n E), σ v.1 = e then
          (∑ ρ ∈ pinConfigs (lift n E) (fun _ => e), (M n).prob ρ)⁻¹ else 0) ≤ c
    (∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool),
      0 < (μ {σ | ∀ i ∈ U, σ i = u i}).toReal) →
    (∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool), Filter.Tendsto
      (fun n => ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) =>
        ∀ v, v.1 ∈ U → σ v = u v.1), (M n).prob σ)
      Filter.atTop (nhds (μ {σ | ∀ i ∈ U, σ i = u i}).toReal)) →
    (∀ z, (R : ℝ) ≤ eucNorm z → ∀ᶠ n in Filter.atTop,
      LocalTest n z (Z_n n (0, 0, 0)) ∧ ∀ e : Bool, LocalTest n z (W_n n e)) →
    (∀ z, (R : ℝ) ≤ eucNorm z → ∀ᶠ n in Filter.atTop,
      RatioBound n (PieceA.cubePts z (L * a)) (PieceA.cubeFaces z (3 * L * a)) c₁) →
    (∀ z, (1 / 2 : ℝ) * (R : ℝ) ≤ eucNorm z → ∀ᶠ n in Filter.atTop,
      RatioBound n (PieceA.cubePts z a) (PieceA.cubePts (0, 0, 0) a) c_half) →
    (∀ i, |∫ σ, spinVal (σ i) ∂μ| ≤ C_m * S / (R : ℝ) ^ 3) →
    covμ (Z (0, 0, 0)) (Z (0, 0, 0)) ≤ C_Z →
    C_m * S / ((R : ℝ) ^ 3 * Real.sqrt A_a) + Real.sqrt C_Z ≤ C_Z1 →
    let q : ℝ := 3 * Real.sqrt 3 * (L : ℝ) * lam
    let U : ℤ × ℤ × ℤ → ℝ := fun z => pinOscμ (Z (0, 0, 0)) (PieceA.cubePts z a)
    let V : ℤ × ℤ × ℤ → ℝ := fun z =>
      max (pinOscμ (W true) (PieceA.cubePts z a)) (pinOscμ (W false) (PieceA.cubePts z a))
    let J : ℤ × ℤ × ℤ → ℝ := fun z => covμ (Z (0, 0, 0)) (Z z)
    let ball : ℤ × ℤ × ℤ → Set (ℤ × ℤ × ℤ) := fun z =>
      {w | Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
        ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R : ℝ)}
    ∫ σ, |Z (0, 0, 0) σ| ∂μ ≤ C_Z1 ∧
    (∀ z, 0 ≤ U z ∧ 0 ≤ V z ∧ 0 ≤ J z) ∧
    (∀ z, (1 / 2 : ℝ) * (R : ℝ) ≤ eucNorm z →
      U z ≤ 2 * c_half * C_Z1 ∧ V z ≤ 2 * c_half) ∧
    (∀ z, (R : ℝ) ≤ eucNorm z →
      U z ≤ (1 / 4 : ℝ) * sSup (U '' ball z) + K_loc * J z ∧
      V z ≤ (1 / 4 : ℝ) * sSup (V '' ball z) + K_loc * U z) := by
  intro covμ pinOscμ Z W eucNorm M lift Z_n W_n LocalTest RatioBound hpos hexh htest hHuang hhalf
    hmag hvar hC_Z1 q U V J ball
  obtain ⟨hR, hsep⟩ := scale_separation ha haR hlam
  have hne : (PieceA.cubePts (0, 0, 0) a).Nonempty :=
    ⟨(0, 0, 0), PieceA.mem_cubePts.mpr (by simp)⟩
  -- Limits along the cubes for each center `z`.
  have hlim := fun z => group2P2_cube_limits μ M hexh hpos (PieceA.cubePts (0, 0, 0) a)
    (PieceA.cubePts z a) A_a
  dsimp only at hlim
  have hW_lim : ∀ z e, Filter.Tendsto
      (fun n => (M n).pinOsc (W_n n e) (lift n (PieceA.cubePts z a))) Filter.atTop
      (nhds (pinOscμ (W e) (PieceA.cubePts z a))) := fun z e => ((hlim z).1 e).1
  have hW_nn : ∀ z e, 0 ≤ pinOscμ (W e) (PieceA.cubePts z a) := fun z e => ((hlim z).1 e).2
  have hU_lim : ∀ z, Filter.Tendsto
      (fun n => (M n).pinOsc (Z_n n (0, 0, 0)) (lift n (PieceA.cubePts z a))) Filter.atTop
      (nhds (U z)) := fun z => (hlim z).2.1.1
  have hU_nn : ∀ z, 0 ≤ U z := fun z => (hlim z).2.1.2
  have hJ_lim : ∀ z, Filter.Tendsto (fun n => (M n).cov (Z_n n (0, 0, 0)) (Z_n n z)) Filter.atTop
      (nhds (J z)) := fun z => (hlim z).2.2.1.1
  have hJ_nn : ∀ z, 0 ≤ J z := fun z => (hlim z).2.2.1.2
  have hWZ_lim : ∀ z e, Filter.Tendsto (fun n => (M n).cov (W_n n e) (Z_n n z)) Filter.atTop
      (nhds (covμ (W e) (Z z))) := fun z e => ((hlim z).2.2.2.1 e).1
  have hswap : ∀ z, pinOscμ (Z z) (PieceA.cubePts (0, 0, 0) a) = U z := fun z =>
    congrArg₂ (· - ·) (pinOsc_swap μ hrefl z a A_a true) (pinOsc_swap μ hrefl z a A_a false)
  have hWZ_le : ∀ z e, covμ (W e) (Z z) ≤ U z := fun z e =>
    (((hlim z).2.2.2.1 e).2.2).trans_eq (hswap z)
  have hZabs_lim : Filter.Tendsto (fun n => (M n).expect fun σ => |Z_n n (0, 0, 0) σ|)
      Filter.atTop (nhds (∫ σ, |Z (0, 0, 0) σ| ∂μ)) := (hlim (0, 0, 0)).2.2.2.2
  have hV_nn : ∀ z, 0 ≤ V z := fun z => le_max_of_le_left (hW_nn z true)
  -- The finite-volume observables are increasing functions of the spins in `B_0`.
  have hZ_mono : ∀ n, Monotone (Z_n n (0, 0, 0)) := fun n => spinSum_monotone _ (by positivity)
  have hW_mono : ∀ n e, Monotone (W_n n e) := fun n e =>
    pinWeight_monotone' _ (lift n (PieceA.cubePts (0, 0, 0) a)) e (fun σ => by simp)
      (pin_prob_pos (M n) _ _).le
  have hZ_loc : ∀ n (σ₁ σ₂ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n)),
      (∀ v ∈ lift n (PieceA.cubePts (0, 0, 0) a), σ₁ v = σ₂ v) →
        Z_n n (0, 0, 0) σ₁ = Z_n n (0, 0, 0) σ₂ := fun n σ₁ σ₂ hσ =>
    congrArg (· / _) (Finset.sum_congr rfl fun v hv => by rw [hσ v hv])
  have hW_loc : ∀ n e (σ₁ σ₂ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n)),
      (∀ v ∈ lift n (PieceA.cubePts (0, 0, 0) a), σ₁ v = σ₂ v) → W_n n e σ₁ = W_n n e σ₂ := by
    intro n e σ₁ σ₂ hσ
    have hiff : (∀ v : ↥(lift n (PieceA.cubePts (0, 0, 0) a)), σ₁ v.1 = e) ↔
        ∀ v : ↥(lift n (PieceA.cubePts (0, 0, 0) a)), σ₂ v.1 = e :=
      forall_congr' fun v => by rw [hσ v.1 v.2]
    simp only [W_n, hiff]
  -- (iii) Cauchy–Schwarz.
  have hZ1 : ∫ σ, |Z (0, 0, 0) σ| ∂μ ≤ C_Z1 := by
    refine (integral_abs_blockSpin_le μ _ hne A_a _ C_Z hmag hvar).trans ?_
    rw [div_div]
    exact hC_Z1
  -- (a) The uniform bound on `|z| ≥ R / 2`.
  have hbdd : ∀ z, (1 / 2 : ℝ) * (R : ℝ) ≤ eucNorm z →
      U z ≤ 2 * c_half * C_Z1 ∧ ∀ e, pinOscμ (W e) (PieceA.cubePts z a) ≤ 2 * c_half := by
    intro z hz
    refine ⟨?_, fun e => le_of_tendsto (hW_lim z e) ?_⟩
    · refine (le_of_tendsto_of_tendsto (hU_lim z) (hZabs_lim.const_mul (2 * c_half)) ?_).trans
        (mul_le_mul_of_nonneg_left hZ1 (by positivity))
      filter_upwards [hhalf z hz] with n hn
      exact pinOsc_le_of_ratio (M n) _ _ hn _ (hZ_loc n)
    · filter_upwards [hhalf z hz] with n hn
      have h1 := pinOsc_le_of_ratio (M n) _ _ hn _ (hW_loc n e)
      have h2 : ((M n).expect fun σ => |W_n n e σ|) = 1 := expect_abs_pinWeight (M n) _ e
      rwa [h2, mul_one] at h1
  have hbddV : ∀ z, (1 / 2 : ℝ) * (R : ℝ) ≤ eucNorm z → V z ≤ 2 * c_half := fun z hz =>
    max_le ((hbdd z hz).2 true) ((hbdd z hz).2 false)
  refine ⟨hZ1, fun z => ⟨hU_nn z, hV_nn z, hJ_nn z⟩, fun z hz => ⟨(hbdd z hz).1, hbddV z hz⟩, ?_⟩
  -- (b) The recurrences on `|z| ≥ R`.
  intro z hz
  have hz_half : (1 / 2 : ℝ) * (R : ℝ) ≤ eucNorm z := le_trans (by linarith) hz
  obtain ⟨p, P, w, hp, hPdisj, hPun, hPsub, hwz, hinner, hnn⟩ := exists_face_patches hL ha z
  have hB₀ : Disjoint (PieceA.cubePts (0, 0, 0) a) (PieceA.cubePts z (3 * L * a)) :=
    (disjoint_far_cube hsep hz_half).mono_right (cubePts_mono z (by gcongr; norm_num))
  have hqR : Real.sqrt 3 * ((3 * L * a : ℕ) : ℝ) ≤ q * (R : ℝ) := by
    push_cast
    calc Real.sqrt 3 * (3 * (L : ℝ) * (a : ℝ)) ≤ Real.sqrt 3 * (3 * (L : ℝ) * (lam * (R : ℝ))) := by
          gcongr
      _ = q * (R : ℝ) := by ring
  have hq_half : q * (R : ℝ) ≤ (1 / 2) * (R : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hR.le
    have hlam0 : 0 < lam := by
      have ha' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      exact pos_of_mul_pos_left (lt_of_lt_of_le (by linarith) haR) hR.le
    have h1 : 0 ≤ ((L : ℝ) + 1) * (Real.sqrt 3 * lam) := by positivity
    have h2 : (4 * (L : ℝ) + 1) * Real.sqrt 3 * lam =
        q + ((L : ℝ) + 1) * (Real.sqrt 3 * lam) := by ring
    linarith
  have hball : ∀ y ∈ ball z, (1 / 2 : ℝ) * (R : ℝ) ≤ eucNorm y := by
    intro y hy
    have h1 : eucNorm z ≤ _ + eucNorm y := eucNorm_triangle z y
    have h2 : Real.sqrt (((y.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((y.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
        ((y.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R : ℝ) := hy
    linarith
  have hw_ball : ∀ j, w j ∈ ball z := by
    intro j
    have h1 := PieceA.mem_cubePts.mp (hwz j)
    have hcast : ∀ {s t : ℤ}, |s - t| ≤ ((3 * L * a : ℕ) : ℤ) →
        |(s : ℝ) - (t : ℝ)| ≤ ((3 * L * a : ℕ) : ℝ) := fun hst => by exact_mod_cast hst
    exact (sqrt_le_of_coords (hcast h1.1) (hcast h1.2.1) (hcast h1.2.2)).trans hqR
  have hU_bdd : BddAbove (U '' ball z) :=
    ⟨2 * c_half * C_Z1, by rintro _ ⟨y, hy, rfl⟩; exact (hbdd y (hball y hy)).1⟩
  have hV_bdd : BddAbove (V '' ball z) :=
    ⟨2 * c_half, by rintro _ ⟨y, hy, rfl⟩; exact hbddV y (hball y hy)⟩
  have hU_sup : 0 ≤ sSup (U '' ball z) :=
    Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact hU_nn y)
  have hV_sup : 0 ≤ sSup (V '' ball z) :=
    Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact hV_nn y)
  have henl : ∀ᶠ n in Filter.atTop, ∀ F : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) → ℝ,
      Monotone F → (∀ σ₁ σ₂ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n),
        (∀ v ∈ lift n (PieceA.cubePts (0, 0, 0) a), σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
      (M n).pinOsc F (lift n (PieceA.cubePts z (L * a))) ≤
        c₁ * ∑ j : Fin p, (M n).pinOsc F (lift n (PieceA.cubePts (w j) a)) := by
    filter_upwards [hHuang z hz] with n hn
    exact cube_enlargement hβ hB₀ hPdisj hPun hPsub hinner hnn hc₁.le hn
  refine ⟨limit_recurrence (hU_lim z) (hJ_lim z) (fun j => hU_lim (w j))
    ((htest z hz).mono fun n hn => hn.1) (henl.mono fun n hn => hn _ (hZ_mono n) (hZ_loc n)) hc₁ hp
    hU_sup fun j => le_csSup hU_bdd ⟨w j, hw_ball j, rfl⟩, ?_⟩
  have hWrec : ∀ e, pinOscμ (W e) (PieceA.cubePts z a) ≤
      (1 / 4 : ℝ) * sSup (V '' ball z) + K_loc * U z := by
    intro e
    have hle : ∀ y, pinOscμ (W e) (PieceA.cubePts y a) ≤ V y := fun y => by
      cases e
      · exact le_max_right _ _
      · exact le_max_left _ _
    have hrec := limit_recurrence (hW_lim z e) (hWZ_lim z e) (fun j => hW_lim (w j) e)
      ((htest z hz).mono fun n hn => hn.2 e)
      (henl.mono fun n hn => hn _ (hW_mono n e) (hW_loc n e)) hc₁ hp hV_sup
      fun j => (hle (w j)).trans (le_csSup hV_bdd ⟨w j, hw_ball j, rfl⟩)
    linarith [mul_le_mul_of_nonneg_left (hWZ_le z e) hK]
  exact max_le (hWrec true) (hWrec false)

end Recurrence

/-! ### Main theorem -/

/-- **Section 3.2: the `U`, `V` recurrences and the uniform bound for the infinite-volume law
`μ` (standalone).**

1. *Scaling, and limits when `W_e` depends on `n`.* `D(c F, B) = c D(F, B)` for every real `c`. Let
 the marginals of `M n` on a finite support `S` converge to a table `μ` that gives positive mass
 to both constant pins of `B₀` and of `B_z`. Then `P_n(B₀ = e) → P_μ(B₀ = e)`, and the weight
 `W_n = ± 1_{B₀ = e} / P_n(B₀ = e)`, whose normalization varies with `n`, satisfies
 `D_n(W_n, B_z) → D_μ(W_μ, B_z) ≥ 0`. Also `D_n(Z_{B₀}, B_z) → D_μ(Z_{B₀}, B_z) ≥ 0` and
 `Cov_n(Z_{B₀}, Z_{B_z}) → Cov_μ(Z_{B₀}, Z_{B_z})`.

Clauses 2 and 3 concern a probability law `μ` on `{±1}^{ℤ³}` whose cylinder probabilities are
invariant under translations and under `x ↦ -x`. Here `B_w = Q_a(w)`,
`Z_w = (∑_{i ∈ B_w} σ_i) / (|B_w| √A_a)` and `W_e = ± 1_{B_0 = e} / μ(B_0 = e)`.

2. *Reflection.* `D_μ(Z_z, B_0) = D_μ(Z_0, B_z)`. If finite ferromagnetic models exhaust `μ` on some
 finite `S ⊇ B_0 ∪ B_z` and `B_0` has positive constant-pin masses, then
 `0 ≤ Cov_μ(W_e, Z_z) ≤ D_μ(Z_z, B_0) = D_μ(Z_0, B_z)`.
3. *Recurrences.* Let `a ≤ λ R` and `(4 L + 1) √3 λ < 1 / 2`, let `μ` have positive finite
 marginals, and let the free cubes `Q_n(0)` exhaust `μ`. Assume, for all large `n` depending on
 `z`:
 (i) the local test `(3.2)` at `B_z ⊆ Q_{L a}(z)` with `η = 1 / (4 C_L)`, `C_L = 6 c₁ (6 L + 1)²`,
 for `F = Z_0` and for the finite-volume weights `F = W_e`, when `|z| ≥ R`;
 (ii) the ratio bound `c₁` for `Q_{L a}(z)` given the faces of `Q_{3 L a}(z)` when `|z| ≥ R`, and
 the ratio bound `c_half` for `B_z` given `B_0` when `|z| ≥ R / 2`.
 Assume also (iii) `|E σ_i| ≤ C_m S / R³`, `Var Z_0 ≤ C_Z` and
 `C_m S / (R³ √A_a) + √C_Z ≤ C_Z1`. Then:
 * `B_0` misses `Q_{4 L a}(z)` for `|z| ≥ R`; for the pairs of sets in (ii) the diameter is at
 most the distance in the maximum norm;
 * `E|Z_0| ≤ C_Z1` by Cauchy–Schwarz, and `U`, `V`, `J` are nonnegative everywhere;
 * (a) `U ≤ 2 c_half C_Z1` and `V ≤ 2 c_half` on `|z| ≥ R / 2`;
 * (b) with `q = 3 √3 L λ`, on `|z| ≥ R`, `U z ≤ (1/4) sup_{|w - z| ≤ q R} U w + K J z` and
 `V z ≤ (1/4) sup_{|w - z| ≤ q R} V w + K U z`. -/
theorem sec3_group2_p2_mu_uv_recurrences_and_mbdd_proof :
    -- Clause 1: scaling of `D`, and limits along an exhaustion with `W_n` depending on `n`
    ((∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) (F : SpinConfig V → ℝ)
        (B : Finset V) (c : ℝ), M.pinOsc (fun σ => c * F σ) B = c * M.pinOsc F B) ∧
      (∀ (S : Type) [Fintype S] [DecidableEq S] (V : ℕ → Type) [∀ n, Fintype (V n)]
        [∀ n, DecidableEq (V n)] (M : ∀ n, FiniteIsingModel (V n)) (emb : ∀ n, S ↪ V n)
        (μ : SpinConfig S → ℝ) (B₀ B_z : Finset S) (A_a : ℝ),
        (∀ τ : SpinConfig S, Filter.Tendsto
          (fun n => ∑ σ ∈ Finset.univ.filter
            (fun σ : SpinConfig (V n) => ∀ x : S, σ (emb n x) = τ x), (M n).prob σ)
          Filter.atTop (nhds (μ τ))) →
        (∀ e : Bool, 0 < ∑ τ ∈ pinConfigs B₀ (fun _ => e), μ τ) →
        (∀ e : Bool, 0 < ∑ τ ∈ pinConfigs B_z (fun _ => e), μ τ) →
        let localObs : (SpinConfig S → ℝ) → (n : ℕ) → SpinConfig (V n) → ℝ :=
          fun f n σ => f (fun x => σ (emb n x))
        let covμ : (SpinConfig S → ℝ) → (SpinConfig S → ℝ) → ℝ :=
          fun f g => (∑ τ, μ τ * (f τ * g τ)) - (∑ τ, μ τ * f τ) * (∑ τ, μ τ * g τ)
        let pinOscμ : (SpinConfig S → ℝ) → Finset S → ℝ := fun f B =>
          (∑ τ ∈ pinConfigs B (fun _ => true), μ τ * f τ) /
              (∑ τ ∈ pinConfigs B (fun _ => true), μ τ) -
            (∑ τ ∈ pinConfigs B (fun _ => false), μ τ * f τ) /
              (∑ τ ∈ pinConfigs B (fun _ => false), μ τ)
        let p_n : Bool → ℕ → ℝ := fun e n =>
          ∑ σ ∈ pinConfigs (B₀.map (emb n)) (fun _ => e), (M n).prob σ
        let p_μ : Bool → ℝ := fun e => ∑ τ ∈ pinConfigs B₀ (fun _ => e), μ τ
        let W_n : Bool → (n : ℕ) → SpinConfig (V n) → ℝ := fun e n σ =>
          spinVal e * (if ∀ v : B₀, σ (emb n v.1) = e then 1 else 0) / p_n e n
        let W_μ : Bool → SpinConfig S → ℝ := fun e τ =>
          spinVal e * (if ∀ v : B₀, τ v.1 = e then 1 else 0) / p_μ e
        let Z : Finset S → SpinConfig S → ℝ := fun B τ =>
          (∑ v ∈ B, spinVal (τ v)) / ((B.card : ℝ) * Real.sqrt A_a)
        (∀ e : Bool,
          Filter.Tendsto (p_n e) Filter.atTop (nhds (p_μ e)) ∧
          Filter.Tendsto (fun n => (M n).pinOsc (W_n e n) (B_z.map (emb n))) Filter.atTop
            (nhds (pinOscμ (W_μ e) B_z)) ∧
          0 ≤ pinOscμ (W_μ e) B_z) ∧
        Filter.Tendsto (fun n => (M n).pinOsc (localObs (Z B₀) n) (B_z.map (emb n))) Filter.atTop
          (nhds (pinOscμ (Z B₀) B_z)) ∧
        0 ≤ pinOscμ (Z B₀) B_z ∧
        Filter.Tendsto (fun n => (M n).cov (localObs (Z B₀) n) (localObs (Z B_z) n)) Filter.atTop
          (nhds (covμ (Z B₀) (Z B_z))))) ∧
    -- Clauses 2 and 3: a law on `{±1}^{ℤ³}` invariant under translations and `x ↦ -x`
    (∀ (μ : MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool)) [MeasureTheory.IsProbabilityMeasure μ]
      (a : ℕ) (A_a : ℝ),
      (∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool) (t : ℤ × ℤ × ℤ),
        μ {σ | ∀ i ∈ U, σ (i + t) = u i} = μ {σ | ∀ i ∈ U, σ i = u i}) →
      (∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool),
        μ {σ | ∀ i ∈ U, σ (-i) = u i} = μ {σ | ∀ i ∈ U, σ i = u i}) →
      let cubePts : ℤ × ℤ × ℤ → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        Finset.Icc (x.1 - (r : ℤ)) (x.1 + (r : ℤ)) ×ˢ
          Finset.Icc (x.2.1 - (r : ℤ)) (x.2.1 + (r : ℤ)) ×ˢ
            Finset.Icc (x.2.2 - (r : ℤ)) (x.2.2 + (r : ℤ))
      let covμ : (((ℤ × ℤ × ℤ) → Bool) → ℝ) → (((ℤ × ℤ × ℤ) → Bool) → ℝ) → ℝ :=
        fun F G => (∫ σ, F σ * G σ ∂μ) - (∫ σ, F σ ∂μ) * (∫ σ, G σ ∂μ)
      let pinOscμ : (((ℤ × ℤ × ℤ) → Bool) → ℝ) → Finset (ℤ × ℤ × ℤ) → ℝ := fun F B =>
        (∫ σ in {σ | ∀ i ∈ B, σ i = true}, F σ ∂μ) / (μ {σ | ∀ i ∈ B, σ i = true}).toReal -
          (∫ σ in {σ | ∀ i ∈ B, σ i = false}, F σ ∂μ) / (μ {σ | ∀ i ∈ B, σ i = false}).toReal
      let Z : ℤ × ℤ × ℤ → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun w σ =>
        (∑ i ∈ cubePts w a, spinVal (σ i)) / (((cubePts w a).card : ℝ) * Real.sqrt A_a)
      let W : Bool → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun e σ =>
        spinVal e * (if ∀ i ∈ cubePts (0, 0, 0) a, σ i = e then 1 else 0) /
          (μ {σ | ∀ i ∈ cubePts (0, 0, 0) a, σ i = e}).toReal
      -- Clause 2: `D_μ(Z_z, B_0) = D_μ(Z_0, B_z)`, and it bounds `Cov_μ(W_e, Z_z)`
      (∀ z : ℤ × ℤ × ℤ,
        pinOscμ (Z z) (cubePts (0, 0, 0) a) = pinOscμ (Z (0, 0, 0)) (cubePts z a) ∧
        ∀ S : Finset (ℤ × ℤ × ℤ), cubePts (0, 0, 0) a ⊆ S → cubePts z a ⊆ S →
          ∀ (V : ℕ → Type) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
            (M : ∀ n, FiniteIsingModel (V n)) (emb : ∀ n, ↥S ↪ V n),
          (∀ τ : SpinConfig ↥S, Filter.Tendsto
            (fun n => ∑ σ ∈ Finset.univ.filter
              (fun σ : SpinConfig (V n) => ∀ x : ↥S, σ (emb n x) = τ x), (M n).prob σ)
            Filter.atTop (nhds (μ {σ | ∀ x : ↥S, σ x.1 = τ x}).toReal)) →
          (∀ e : Bool, 0 < (μ {σ | ∀ i ∈ cubePts (0, 0, 0) a, σ i = e}).toReal) →
          ∀ e : Bool, 0 ≤ covμ (W e) (Z z) ∧
            covμ (W e) (Z z) ≤ pinOscμ (Z z) (cubePts (0, 0, 0) a) ∧
            covμ (W e) (Z z) ≤ pinOscμ (Z (0, 0, 0)) (cubePts z a)) ∧
      -- Clause 3: the recurrences on `|z| ≥ R` and the uniform bound on `|z| ≥ R / 2`
      (∀ (R L : ℕ) (lam β h K_loc c₁ c_half S C_m C_Z C_Z1 : ℝ) (hβ : 0 ≤ β),
        1 ≤ L → 1 ≤ a → (a : ℝ) ≤ lam * (R : ℝ) →
        (4 * (L : ℝ) + 1) * Real.sqrt 3 * lam < 1 / 2 →
        0 ≤ K_loc → 0 < c₁ → 0 ≤ c_half →
        let cubeFaces : ℤ × ℤ × ℤ → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
          (cubePts x r).filter (fun y =>
            |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
        let freeCubeModel : (x : ℤ × ℤ × ℤ) → (r : ℕ) → FiniteIsingModel ↥(cubePts x r) :=
          fun _ _ =>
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
                  ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
                (ite_eq_right zero_ne_one)
            h := fun _ => h }
        let M : (n : ℕ) → FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
          fun n => freeCubeModel (0, 0, 0) n
        -- The vertices of `Q_n(0)` that lie in `B`
        let lift : (n : ℕ) → Finset (ℤ × ℤ × ℤ) → Finset ↥(cubePts (0, 0, 0) n) :=
          fun _ B => Finset.univ.filter fun v => v.1 ∈ B
        let Z_n : (n : ℕ) → ℤ × ℤ × ℤ → SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ := fun n w σ =>
          (∑ v ∈ lift n (cubePts w a), spinVal (σ v)) /
            (((lift n (cubePts w a)).card : ℝ) * Real.sqrt A_a)
        let W_n : (n : ℕ) → Bool → SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ := fun n e σ =>
          spinVal e * (if ∀ v : ↥(lift n (cubePts (0, 0, 0) a)), σ v.1 = e then 1 else 0) /
            ∑ ρ ∈ pinConfigs (lift n (cubePts (0, 0, 0) a)) (fun _ => e), (M n).prob ρ
        let eucNorm : ℤ × ℤ × ℤ → ℝ := fun z =>
          Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2)
        -- `diam E ≤ dist (E, D)` in the maximum norm
        let DiamLeDist : Finset (ℤ × ℤ × ℤ) → Finset (ℤ × ℤ × ℤ) → Prop := fun E D =>
          ∀ x ∈ E, ∀ x' ∈ E, ∀ y ∈ D,
            max |x.1 - x'.1| (max |x.2.1 - x'.2.1| |x.2.2 - x'.2.2|) ≤
              max |x.1 - y.1| (max |x.2.1 - y.2.1| |x.2.2 - y.2.2|)
        -- `(3.2)` for `F` at `B_z ⊆ Q_{L a}(z)` with `η = 1 / (4 C_L)`, `C_L = 6 c₁ (6 L + 1)²`
        let LocalTest : (n : ℕ) → ℤ × ℤ × ℤ → (SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ) → Prop :=
          fun n z F => (M n).pinOsc F (lift n (cubePts z a)) ≤
            1 / (4 * (c₁ * 6 * (6 * (L : ℝ) + 1) ^ 2)) *
              (M n).pinOsc F (lift n (cubePts z (L * a))) + K_loc * (M n).cov F (Z_n n z)
        -- `P(E = e | σ_D) ≤ c P(E = e)` in `Q_n(0)` for both constant pins of `E`
        let RatioBound : ℕ → Finset (ℤ × ℤ × ℤ) → Finset (ℤ × ℤ × ℤ) → ℝ → Prop :=
          fun n E D c => ∀ (e : Bool) (τ : SpinConfig ↥(lift n D)),
            (M n).condExpect (lift n D) τ (fun σ => if ∀ v : ↥(lift n E), σ v.1 = e then
              (∑ ρ ∈ pinConfigs (lift n E) (fun _ => e), (M n).prob ρ)⁻¹ else 0) ≤ c
        -- positive finite marginals, and exhaustion by the free cubes `Q_n(0)`
        (∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool),
          0 < (μ {σ | ∀ i ∈ U, σ i = u i}).toReal) →
        (∀ (U : Finset (ℤ × ℤ × ℤ)) (u : ℤ × ℤ × ℤ → Bool), Filter.Tendsto
          (fun n => ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
            ∀ v, v.1 ∈ U → σ v = u v.1), (M n).prob σ)
          Filter.atTop (nhds (μ {σ | ∀ i ∈ U, σ i = u i}).toReal)) →
        -- (i) the local test with the interior field restored
        (∀ z, (R : ℝ) ≤ eucNorm z → ∀ᶠ n in Filter.atTop,
          LocalTest n z (Z_n n (0, 0, 0)) ∧ ∀ e : Bool, LocalTest n z (W_n n e)) →
        -- (ii) the two ratio bounds
        (∀ z, (R : ℝ) ≤ eucNorm z → ∀ᶠ n in Filter.atTop,
          RatioBound n (cubePts z (L * a)) (cubeFaces z (3 * L * a)) c₁) →
        (∀ z, (1 / 2 : ℝ) * (R : ℝ) ≤ eucNorm z → ∀ᶠ n in Filter.atTop,
          RatioBound n (cubePts z a) (cubePts (0, 0, 0) a) c_half) →
        -- (iii) one-point bound and variance of `Z_0`
        (∀ i, |∫ σ, spinVal (σ i) ∂μ| ≤ C_m * S / (R : ℝ) ^ 3) →
        covμ (Z (0, 0, 0)) (Z (0, 0, 0)) ≤ C_Z →
        C_m * S / ((R : ℝ) ^ 3 * Real.sqrt A_a) + Real.sqrt C_Z ≤ C_Z1 →
        let q : ℝ := 3 * Real.sqrt 3 * (L : ℝ) * lam
        let U : ℤ × ℤ × ℤ → ℝ := fun z => pinOscμ (Z (0, 0, 0)) (cubePts z a)
        let V : ℤ × ℤ × ℤ → ℝ := fun z =>
          max (pinOscμ (W true) (cubePts z a)) (pinOscμ (W false) (cubePts z a))
        let J : ℤ × ℤ × ℤ → ℝ := fun z => covμ (Z (0, 0, 0)) (Z z)
        -- Geometry: support separation, and `diam ≤ dist` for the pairs used in (ii)
        ((∀ z, (R : ℝ) ≤ eucNorm z →
            Disjoint (cubePts (0, 0, 0) a) (cubePts z (4 * L * a))) ∧
          (∀ z, DiamLeDist (cubePts z (L * a)) (cubeFaces z (3 * L * a))) ∧
          (∀ z, (1 / 2 : ℝ) * (R : ℝ) ≤ eucNorm z →
            DiamLeDist (cubePts z a) (cubePts (0, 0, 0) a) ∧
            DiamLeDist (cubePts (0, 0, 0) a) (cubePts z a))) ∧
        -- Cauchy–Schwarz, and signs
        ∫ σ, |Z (0, 0, 0) σ| ∂μ ≤ C_Z1 ∧
        (∀ z, 0 ≤ U z ∧ 0 ≤ V z ∧ 0 ≤ J z) ∧
        -- (a) uniform bound on `|z| ≥ R / 2`
        (∀ z, (1 / 2 : ℝ) * (R : ℝ) ≤ eucNorm z →
          U z ≤ 2 * c_half * C_Z1 ∧ V z ≤ 2 * c_half) ∧
        -- (b) recurrences on `|z| ≥ R`
        (∀ z, (R : ℝ) ≤ eucNorm z →
          U z ≤ (1 / 4 : ℝ) * sSup (U '' {w : ℤ × ℤ × ℤ |
              Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
                ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R : ℝ)}) + K_loc * J z ∧
          V z ≤ (1 / 4 : ℝ) * sSup (V '' {w : ℤ × ℤ × ℤ |
              Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
                ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R : ℝ)}) + K_loc * U z))) := by
  refine ⟨⟨pinOsc_const_mul, ?_⟩, ?_⟩
  · intro S _ _ V _ _ M emb μ B₀ B_z A_a hμ hpos₀ hpos_z localObs covμ pinOscμ p_n p_μ W_n W_μ Z
    obtain ⟨h1, h2, h3, h4, -, -⟩ := table_limits M emb μ hμ B₀ B_z
      ((B₀.card : ℝ) * Real.sqrt A_a) ((B_z.card : ℝ) * Real.sqrt A_a)
      (by positivity) (by positivity) hpos₀ hpos_z
    exact ⟨fun e => ⟨h1 e, h2 e⟩, h3.1, h3.2, h4.1⟩
  · intro μ _ a A_a htrans hinv cubePts covμ pinOscμ Z W
    have hrefl := cylinder_reflect μ htrans hinv
    have hswap : ∀ z, pinOscμ (Z z) (cubePts (0, 0, 0) a) =
        pinOscμ (Z (0, 0, 0)) (cubePts z a) := fun z =>
      congrArg₂ (· - ·) (pinOsc_swap μ hrefl z a A_a true) (pinOsc_swap μ hrefl z a A_a false)
    refine ⟨fun z => ⟨hswap z, ?_⟩, ?_⟩
    · intro S h₀S h_zS V _ _ M emb hμ hpos₀ e
      have hpos_z : ∀ b : Bool, 0 < (μ {σ | ∀ i ∈ PieceA.cubePts z a, σ i = b}).toReal := by
        intro b
        rw [← mass_swap μ hrefl z a b]
        exact hpos₀ b
      have h := (law_limits μ h₀S h_zS M emb hμ
        (((cubePts (0, 0, 0) a).card : ℝ) * Real.sqrt A_a)
        (((cubePts z a).card : ℝ) * Real.sqrt A_a) (by positivity) (by positivity)
        hpos₀ hpos_z).2.2.2.1 e
      exact ⟨h.2.1, h.2.2, h.2.2.trans_eq (hswap z)⟩
    · intro R L lam β h K_loc c₁ c_half S C_m C_Z C_Z1 hβ hL ha haR hlam hK hc₁ hc_half cubeFaces
        freeCubeModel M lift Z_n W_n eucNorm DiamLeDist LocalTest RatioBound hpos hexh htest hHuang
        hhalf hmag hvar hC_Z1 q U V J
      obtain ⟨hR, hsep⟩ := scale_separation ha haR hlam
      have hfar : ∀ {s t : ℤ}, |t - s| ≤ (a : ℤ) → (((4 * L + 1) * a : ℕ) : ℤ) < |s| →
          3 * (a : ℤ) ≤ |t| := by
        intro s t h1 h2
        have h3 := abs_sub_abs_le_abs_sub s t
        rw [abs_sub_comm s t] at h3
        have h4 : 3 * a + a ≤ (4 * L + 1) * a := by nlinarith
        have h5 : 3 * (a : ℤ) + (a : ℤ) ≤ (((4 * L + 1) * a : ℕ) : ℤ) := by exact_mod_cast h4
        linarith
      refine ⟨⟨fun z hz => ?_, fun z x hx x' hx' y hy => ?_, fun z hz =>
        ⟨fun x hx x' hx' y hy => ?_, fun x hx x' hx' y hy => ?_⟩⟩, ?_⟩
      · exact disjoint_far_cube hsep (le_trans (by linarith) hz)
      · have hcast : ((3 * L * a : ℕ) : ℤ) = 3 * ((L * a : ℕ) : ℤ) := by push_cast; ring
        have hface := (Finset.mem_filter.mp hy).2
        rw [hcast] at hface
        exact supDist_le_of_far hx hx' (hface.imp ge_of_eq (Or.imp ge_of_eq ge_of_eq))
      · refine supDist_le_of_far hx hx' ?_
        have hy' := PieceA.mem_cubePts.mp hy
        have hfar' : ∀ {s t : ℤ}, |t - 0| ≤ (a : ℤ) → (((4 * L + 1) * a : ℕ) : ℤ) < |s| →
            3 * (a : ℤ) ≤ |t - s| := by
          intro s t h1 h2
          have h3 := hfar (s := s) (t := s - t)
            (by rwa [sub_sub_cancel_left, abs_neg, ← sub_zero t]) h2
          rwa [abs_sub_comm] at h3
        exact (exists_large_coord hz hsep).imp (hfar' hy'.1)
          (Or.imp (hfar' hy'.2.1) (hfar' hy'.2.2))
      · refine supDist_le_of_far hx hx' ?_
        have hy' := PieceA.mem_cubePts.mp hy
        simp only [sub_zero]
        exact (exists_large_coord hz hsep).imp (hfar hy'.1) (Or.imp (hfar hy'.2.1) (hfar hy'.2.2))
      · exact uv_recurrences μ hrefl R L a A_a lam β h K_loc c₁ c_half S C_m C_Z C_Z1 hβ hL ha haR
          hlam hK hc₁ hc_half hpos hexh htest hHuang hhalf hmag hvar hC_Z1

end IsingStableParticles.Proofs
