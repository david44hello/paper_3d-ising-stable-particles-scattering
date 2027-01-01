-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.FiniteIsing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Lattice

/-!
# Section 3: limiting shell slack and the `U`, `V` recurrences for the infinite-volume law

One standalone two-clause theorem for Section 3, with no new `Defs`:
1. **Limiting shell sums.** `C_1 C_2 C_P s⁶ e^{-m s} < e^{-ν (1 + 2 ρ) s}` for all large `s`, because
 `ν (1 + 2 ρ) < m`. Whenever `C_1 C_2 C_P s⁶ e^{-m s} < α`, at most `C_1 s³` inner patches of
 limiting oscillation at most `C_P e^{-m s}` and an outer cap `c2 ≤ C_2 s³` give the strict slack
 `a_lim z * c2 < α` at every center `z`.
2. **Finite volume to infinite volume.** The finite-volume `U`, `V` recurrences pass to entrywise
 limits, first with the maximum over the patches and then with the supremum over the ball of
 radius `q R`. For a finite-Ising exhaustion with convergent marginals on a finite support, `cov`
 and `pinOsc` of local observables converge to the values computed from the limiting table.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Clause 1: exponential domination and the shell sum -/

/-- `C s⁶ e^{-m s}` is strictly below `e^{-κ s}` for all large `s` when `κ < m`. -/
private lemma exists_pow_six_mul_exp_lt (C m κ : ℝ) (hκ : κ < m) :
    ∃ s0 : ℕ, 1 ≤ s0 ∧ ∀ s : ℕ, s0 ≤ s →
      C * (s : ℝ) ^ 6 * Real.exp (-m * (s : ℝ)) < Real.exp (-κ * (s : ℝ)) := by
  have hlim : Filter.Tendsto
      (fun s : ℕ => C * ((s : ℝ) ^ 6 * Real.exp (-(m - κ) * (s : ℝ)))) Filter.atTop (nhds 0) := by
    have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 (m - κ) (sub_pos.mpr hκ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
    rw [mul_zero] at h1
    refine h1.congr fun s => ?_
    simp only [Function.comp_apply, Real.rpow_ofNat]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const one_pos)
  refine ⟨max N 1, le_max_right _ _, fun s hs => ?_⟩
  have hsplit : Real.exp (-m * (s : ℝ)) =
      Real.exp (-(m - κ) * (s : ℝ)) * Real.exp (-κ * (s : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc C * (s : ℝ) ^ 6 * Real.exp (-m * (s : ℝ))
      = C * ((s : ℝ) ^ 6 * Real.exp (-(m - κ) * (s : ℝ))) * Real.exp (-κ * (s : ℝ)) := by
        rw [hsplit]; ring
    _ < 1 * Real.exp (-κ * (s : ℝ)) :=
        mul_lt_mul_of_pos_right (hN s ((le_max_left _ _).trans hs)) (Real.exp_pos _)
    _ = Real.exp (-κ * (s : ℝ)) := one_mul _

/-- One shell: `p ≤ C_1 s³` patches of size at most `C_P e^{-m s}` and a cap `c2 ≤ C_2 s³`. -/
private lemma shell_sum_mul_cap_lt {C_1 C_2 C_P m α c2 : ℝ} {s p : ℕ} (hCP : 0 < C_P)
    (hα : (C_1 * C_2 * C_P) * (s : ℝ) ^ 6 * Real.exp (-m * (s : ℝ)) < α) (v : Fin p → ℝ)
    (hp : (p : ℝ) ≤ C_1 * (s : ℝ) ^ 3) (hc0 : 0 ≤ c2) (hc2 : c2 ≤ C_2 * (s : ℝ) ^ 3)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ C_P * Real.exp (-m * (s : ℝ))) :
    0 ≤ ∑ i, v i ∧ (∑ i, v i) * c2 < α := by
  have hterm : 0 ≤ C_P * Real.exp (-m * (s : ℝ)) := by positivity
  have hnn : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => (hv i).1
  have hsum : ∑ i, v i ≤ C_1 * (s : ℝ) ^ 3 * (C_P * Real.exp (-m * (s : ℝ))) := by
    calc ∑ i, v i ≤ ∑ _i : Fin p, C_P * Real.exp (-m * (s : ℝ)) :=
          Finset.sum_le_sum fun i _ => (hv i).2
      _ = (p : ℝ) * (C_P * Real.exp (-m * (s : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hp hterm
  refine ⟨hnn, lt_of_le_of_lt ?_ hα⟩
  calc (∑ i, v i) * c2
      ≤ C_1 * (s : ℝ) ^ 3 * (C_P * Real.exp (-m * (s : ℝ))) * (C_2 * (s : ℝ) ^ 3) :=
        mul_le_mul hsum hc2 hc0 (hnn.trans hsum)
    _ = _ := by ring

/-! ### Clause 2: passing the recurrences to the limit -/

/-- The patch maximum (zero when there is no patch) is continuous under entrywise convergence. -/
private lemma tendsto_patch_max {p : ℕ} {x : ℕ → Fin p → ℝ} {y : Fin p → ℝ}
    (hx : ∀ r, Filter.Tendsto (fun n => x n r) Filter.atTop (nhds (y r))) :
    Filter.Tendsto
      (fun n => if h : (Finset.univ : Finset (Fin p)).Nonempty then
        Finset.univ.sup' h (x n) else 0) Filter.atTop
      (nhds (if h : (Finset.univ : Finset (Fin p)).Nonempty then
        Finset.univ.sup' h y else 0)) := by
  by_cases hne : (Finset.univ : Finset (Fin p)).Nonempty
  · simp only [dite_eq_left hne]
    exact Filter.Tendsto.finset_sup'_nhds_apply hne fun r _ => hx r
  · simp only [dite_eq_right hne]
    exact tendsto_const_nhds

/-- A recurrence `a ≤ (1/4) max x + K b` valid along the sequence is valid for the limits. -/
private lemma recurrence_of_tendsto {p : ℕ} {K a b : ℝ} {a_seq b_seq : ℕ → ℝ}
    {x : ℕ → Fin p → ℝ} {y : Fin p → ℝ}
    (ha : Filter.Tendsto a_seq Filter.atTop (nhds a))
    (hb : Filter.Tendsto b_seq Filter.atTop (nhds b))
    (hx : ∀ r, Filter.Tendsto (fun n => x n r) Filter.atTop (nhds (y r)))
    (hrec : ∀ n, a_seq n ≤ (1 / 4 : ℝ) * (if h : (Finset.univ : Finset (Fin p)).Nonempty then
      Finset.univ.sup' h (x n) else 0) + K * b_seq n) :
    a ≤ (1 / 4 : ℝ) * (if h : (Finset.univ : Finset (Fin p)).Nonempty then
      Finset.univ.sup' h y else 0) + K * b :=
  le_of_tendsto_of_tendsto' ha (((tendsto_patch_max hx).const_mul _).add (hb.const_mul K)) hrec

/-- The patch maximum is at most the supremum over a set containing all patch centers. -/
private lemma patch_max_le_sSup {p : ℕ} {X : Type} {y : Fin p → ℝ} {F : X → ℝ} {ball : Set X}
    {w : Fin p → X} (hw : ∀ r, w r ∈ ball) (hbdd : BddAbove (F '' ball)) (hF : ∀ x, 0 ≤ F x)
    (hy : ∀ r, y r ≤ F (w r)) :
    (if h : (Finset.univ : Finset (Fin p)).Nonempty then Finset.univ.sup' h y else 0) ≤
      sSup (F '' ball) := by
  by_cases hne : (Finset.univ : Finset (Fin p)).Nonempty
  · rw [dite_eq_left hne]
    exact Finset.sup'_le _ _ fun r _ => (hy r).trans (le_csSup hbdd ⟨w r, hw r, rfl⟩)
  · rw [dite_eq_right hne]
    refine Real.sSup_nonneg ?_
    rintro _ ⟨x, _, rfl⟩
    exact hF x

/-- The ball of radius `q R` about `z`, written with integer differences, is the ball written with
real differences as in the recurrence premise of
`sec3_cube_enlargement_partition_and_limsup_uv_recurrence_proof`. -/
theorem uv_ball_intCast_sub_eq (q : ℝ) (R : ℕ) (z : ℤ × ℤ × ℤ) :
    {w' : ℤ × ℤ × ℤ | Real.sqrt (((w'.1 - z.1 : ℤ) : ℝ) ^ 2 + ((w'.2.1 - z.2.1 : ℤ) : ℝ) ^ 2 +
        ((w'.2.2 - z.2.2 : ℤ) : ℝ) ^ 2) ≤ q * (R : ℝ)} =
      {w : ℤ × ℤ × ℤ | Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 +
        ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 + ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R : ℝ)} := by
  simp only [Int.cast_sub]

/-! ### Clause 2: finite-Ising exhaustion on a finite support -/

section Exhaustion

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The expectation of a local observable is its sum against the marginal table on the support. -/
private lemma expect_local_eq_sum_marginal {V : Type} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (emb : S ↪ V) (F : SpinConfig S → ℝ) :
    M.expect (fun σ => F (fun x => σ (emb x))) =
      ∑ τ : SpinConfig S, (∑ σ ∈ Finset.univ.filter
        (fun σ : SpinConfig V => ∀ x : S, σ (emb x) = τ x), M.prob σ) * F τ := by
  unfold FiniteIsingModel.expect
  rw [← Finset.sum_fiberwise Finset.univ (fun (σ : SpinConfig V) (x : S) => σ (emb x))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr (by ext σ; simp [funext_iff]) fun σ hσ => ?_
  exact congrArg (fun τ' => M.prob σ * F τ') (funext (Finset.mem_filter.mp hσ).2)

/-- The conditional expectation of a local observable under a constant pin inside the support is
the corresponding quotient of sums against the marginal table. -/
private lemma condExpect_local_eq_marginal_quotient {V : Type} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (emb : S ↪ V) (B : Finset S) (b : Bool) (F : SpinConfig S → ℝ) :
    M.condExpect (B.map emb) (fun _ => b) (fun σ => F (fun x => σ (emb x))) =
      (∑ τ ∈ pinConfigs B (fun _ => b), (∑ σ ∈ Finset.univ.filter
        (fun σ : SpinConfig V => ∀ x : S, σ (emb x) = τ x), M.prob σ) * F τ) /
      (∑ τ ∈ pinConfigs B (fun _ => b), ∑ σ ∈ Finset.univ.filter
        (fun σ : SpinConfig V => ∀ x : S, σ (emb x) = τ x), M.prob σ) := by
  have hZ : 0 < M.partFn :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩
  have key : ∀ G : SpinConfig S → ℝ,
      ∑ σ ∈ pinConfigs (B.map emb) (fun _ => b), M.weight σ * G (fun x => σ (emb x)) =
        M.partFn * ∑ τ ∈ pinConfigs B (fun _ => b), (∑ σ ∈ Finset.univ.filter
          (fun σ : SpinConfig V => ∀ x : S, σ (emb x) = τ x), M.prob σ) * G τ := by
    intro G
    have hexp := expect_local_eq_sum_marginal M emb
      (fun τ => if ∀ v : B, τ v.1 = b then G τ else 0)
    have hpin : ∑ τ ∈ pinConfigs B (fun _ => b), (∑ σ ∈ Finset.univ.filter
          (fun σ : SpinConfig V => ∀ x : S, σ (emb x) = τ x), M.prob σ) * G τ =
        M.expect (fun σ => if ∀ v : B, σ (emb v.1) = b then G (fun x => σ (emb x)) else 0) := by
      rw [hexp]
      unfold pinConfigs
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs <;> simp
    rw [hpin]
    unfold pinConfigs FiniteIsingModel.expect
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hiff : (∀ v : (B.map emb : Finset V), σ v.1 = b) ↔ ∀ v : B, σ (emb v.1) = b := by simp
    have hw : M.weight σ = M.partFn * M.prob σ := by
      unfold FiniteIsingModel.prob
      field_simp
    simp only [hiff]
    split_ifs
    · rw [hw]; ring
    · ring
  have hone := key (fun _ => 1)
  simp only [mul_one] at hone
  unfold FiniteIsingModel.condExpect
  rw [key F, hone, mul_div_mul_left _ _ hZ.ne']

variable {V : ℕ → Type} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]

/-- Covariances of local observables converge along an exhaustion. The observables may depend on
`n`, as the normalized weight `W_e = ± 1_{B₀ = e} / P_n(B₀ = e)` does. -/
theorem finiteIsing_exhaustion_tendsto_cov (M : ∀ n, FiniteIsingModel (V n))
    (emb : ∀ n, S ↪ V n) (μ : SpinConfig S → ℝ)
    (hμ : ∀ τ : SpinConfig S, Filter.Tendsto (fun n => ∑ σ ∈ Finset.univ.filter
      (fun σ : SpinConfig (V n) => ∀ x : S, σ (emb n x) = τ x), (M n).prob σ)
      Filter.atTop (nhds (μ τ)))
    (f_seq g_seq : ℕ → SpinConfig S → ℝ) (f g : SpinConfig S → ℝ)
    (hf : ∀ τ, Filter.Tendsto (fun n => f_seq n τ) Filter.atTop (nhds (f τ)))
    (hg : ∀ τ, Filter.Tendsto (fun n => g_seq n τ) Filter.atTop (nhds (g τ))) :
    Filter.Tendsto
      (fun n => (M n).cov (fun σ => f_seq n (fun x => σ (emb n x)))
        (fun σ => g_seq n (fun x => σ (emb n x)))) Filter.atTop
      (nhds ((∑ τ, μ τ * (f τ * g τ)) - (∑ τ, μ τ * f τ) * (∑ τ, μ τ * g τ))) := by
  have hexp : ∀ (F_seq : ℕ → SpinConfig S → ℝ) (F : SpinConfig S → ℝ),
      (∀ τ, Filter.Tendsto (fun n => F_seq n τ) Filter.atTop (nhds (F τ))) →
      Filter.Tendsto (fun n => (M n).expect (fun σ => F_seq n (fun x => σ (emb n x))))
        Filter.atTop (nhds (∑ τ, μ τ * F τ)) := by
    intro F_seq F hF
    simp only [expect_local_eq_sum_marginal]
    exact tendsto_finsetSum _ fun τ _ => (hμ τ).mul (hF τ)
  unfold FiniteIsingModel.cov
  exact (hexp (fun n τ => f_seq n τ * g_seq n τ) (fun τ => f τ * g τ)
    fun τ => (hf τ).mul (hg τ)).sub ((hexp f_seq f hf).mul (hexp g_seq g hg))

/-- Pin oscillations of local observables converge along an exhaustion when the limiting table gives
positive mass to both constant pins. The observable may depend on `n`. -/
theorem finiteIsing_exhaustion_tendsto_pinOsc (M : ∀ n, FiniteIsingModel (V n))
    (emb : ∀ n, S ↪ V n) (μ : SpinConfig S → ℝ)
    (hμ : ∀ τ : SpinConfig S, Filter.Tendsto (fun n => ∑ σ ∈ Finset.univ.filter
      (fun σ : SpinConfig (V n) => ∀ x : S, σ (emb n x) = τ x), (M n).prob σ)
      Filter.atTop (nhds (μ τ)))
    (f_seq : ℕ → SpinConfig S → ℝ) (f : SpinConfig S → ℝ)
    (hf : ∀ τ, Filter.Tendsto (fun n => f_seq n τ) Filter.atTop (nhds (f τ)))
    (B : Finset S) (hpos : ∀ b : Bool, 0 < ∑ τ ∈ pinConfigs B (fun _ => b), μ τ) :
    Filter.Tendsto
      (fun n => (M n).pinOsc (fun σ => f_seq n (fun x => σ (emb n x))) (B.map (emb n)))
      Filter.atTop
      (nhds ((∑ τ ∈ pinConfigs B (fun _ => true), μ τ * f τ) /
          (∑ τ ∈ pinConfigs B (fun _ => true), μ τ) -
        (∑ τ ∈ pinConfigs B (fun _ => false), μ τ * f τ) /
          (∑ τ ∈ pinConfigs B (fun _ => false), μ τ))) := by
  have hcond : ∀ b : Bool, Filter.Tendsto
      (fun n => (M n).condExpect (B.map (emb n)) (fun _ => b)
        (fun σ => f_seq n (fun x => σ (emb n x)))) Filter.atTop
      (nhds ((∑ τ ∈ pinConfigs B (fun _ => b), μ τ * f τ) /
        (∑ τ ∈ pinConfigs B (fun _ => b), μ τ))) := by
    intro b
    simp only [condExpect_local_eq_marginal_quotient]
    exact (tendsto_finsetSum _ fun τ _ => (hμ τ).mul (hf τ)).div
      (tendsto_finsetSum _ fun τ _ => hμ τ) (hpos b).ne'
  unfold FiniteIsingModel.pinOsc
  exact (hcond true).sub (hcond false)

end Exhaustion

/-! ### Main theorem -/

/-- **Section 3, limiting shell slack and the `U`, `V` recurrences for the infinite-volume law
(standalone).**
1. *Limiting shell sums.* If `ν (1 + 2 ρ) < m`, then `C_1 C_2 C_P s⁶ e^{-m s} < e^{-ν (1 + 2 ρ) s}`
 for all large `s`. Whenever the left side is below `α`, shells with at most `C_1 s³` inner patches,
 limiting patch oscillations in `[0, C_P e^{-m s}]` and outer cap `c2 ≤ C_2 s³` satisfy
 `0 ≤ a_lim z` and `a_lim z * c2 < α` at every center `z`.
2. *Finite volume to infinite volume.* The finite-volume `U`, `V` recurrences pass to entrywise
 limits, with the maximum over the patches and with the supremum over the ball of radius `q R`
 about `z`. If the marginals of `M n` on a finite support `S` converge to a table `μ`, then `cov`
 of `S`-local observables converges to the covariance of the table, and `pinOsc` converges to the
 pin oscillation of the table for every pin set to which `μ` gives positive plus and minus mass. -/
theorem sec3_limiting_shell_slack_and_mu_uv_recurrence_proof :
    -- Clause 1: limiting shell sums give the strict slack `a_lim z * c2 < α`
    (∀ (m ν C_1 C_2 C_P ρ : ℝ), 0 < m → 0 < ν → ν < m → 0 < C_1 → 0 < C_2 → 0 < C_P →
      0 < ρ → ρ < 1 / 4 → ν * (1 + 2 * ρ) < m →
      -- (a) Exponential domination of `s ^ 6`
      (∃ s0 : ℕ, 1 ≤ s0 ∧ ∀ s : ℕ, s0 ≤ s →
        (C_1 * C_2 * C_P) * (s : ℝ) ^ 6 * Real.exp (-m * (s : ℝ)) <
          Real.exp (-ν * (1 + 2 * ρ) * (s : ℝ))) ∧
      -- (b) Strict slack at every center of a finite patch tree
      (∀ (s : ℕ) (α : ℝ), 1 ≤ s → 0 < α →
        (C_1 * C_2 * C_P) * (s : ℝ) ^ 6 * Real.exp (-m * (s : ℝ)) < α →
        ∀ {ι : Type} [Fintype ι] (p₁ : ι → ℕ) (c2 : ℝ) (v_lim : (z : ι) → Fin (p₁ z) → ℝ),
          (∀ z : ι, (p₁ z : ℝ) ≤ C_1 * (s : ℝ) ^ 3) →
          0 ≤ c2 → c2 ≤ C_2 * (s : ℝ) ^ 3 →
          (∀ (z : ι) (i : Fin (p₁ z)),
            0 ≤ v_lim z i ∧ v_lim z i ≤ C_P * Real.exp (-m * (s : ℝ))) →
          let a_lim : ι → ℝ := fun z => ∑ i : Fin (p₁ z), v_lim z i
          ∀ z : ι, 0 ≤ a_lim z ∧ a_lim z * c2 < α)) ∧
    -- Clause 2: finite-volume recurrences and local observables pass to the infinite-volume law
    ((∀ (p₂ : ℕ) (K_loc : ℝ) (u_seq j_seq v_seq : ℕ → ℝ) (u_pat_seq v_pat_seq : ℕ → Fin p₂ → ℝ)
        (u_lim j_lim v_lim : ℝ) (u_pat_lim v_pat_lim : Fin p₂ → ℝ),
        0 ≤ K_loc →
        Filter.Tendsto u_seq Filter.atTop (nhds u_lim) →
        Filter.Tendsto j_seq Filter.atTop (nhds j_lim) →
        Filter.Tendsto v_seq Filter.atTop (nhds v_lim) →
        (∀ r : Fin p₂, Filter.Tendsto (fun n => u_pat_seq n r) Filter.atTop
          (nhds (u_pat_lim r))) →
        (∀ r : Fin p₂, Filter.Tendsto (fun n => v_pat_seq n r) Filter.atTop
          (nhds (v_pat_lim r))) →
        (∀ n : ℕ,
          u_seq n ≤ (1 / 4 : ℝ) * (if h : (Finset.univ : Finset (Fin p₂)).Nonempty then
            Finset.univ.sup' h (u_pat_seq n) else 0) + K_loc * j_seq n ∧
          v_seq n ≤ (1 / 4 : ℝ) * (if h : (Finset.univ : Finset (Fin p₂)).Nonempty then
            Finset.univ.sup' h (v_pat_seq n) else 0) + K_loc * u_seq n) →
        -- The limits satisfy the same recurrences with the maximum over the patches
        u_lim ≤ (1 / 4 : ℝ) * (if h : (Finset.univ : Finset (Fin p₂)).Nonempty then
          Finset.univ.sup' h u_pat_lim else 0) + K_loc * j_lim ∧
        v_lim ≤ (1 / 4 : ℝ) * (if h : (Finset.univ : Finset (Fin p₂)).Nonempty then
          Finset.univ.sup' h v_pat_lim else 0) + K_loc * u_lim ∧
        -- and with the supremum over the ball of radius `q R` about `z`
        (∀ (q : ℝ) (R : ℕ) (z : ℤ × ℤ × ℤ) (w : Fin p₂ → ℤ × ℤ × ℤ)
          (U_μ V_μ : (ℤ × ℤ × ℤ) → ℝ),
          let ball : Set (ℤ × ℤ × ℤ) :=
            {w' | Real.sqrt (((w'.1 - z.1 : ℤ) : ℝ) ^ 2 + ((w'.2.1 - z.2.1 : ℤ) : ℝ) ^ 2 +
              ((w'.2.2 - z.2.2 : ℤ) : ℝ) ^ 2) ≤ q * (R : ℝ)}
          (∀ r : Fin p₂, w r ∈ ball) →
          BddAbove (U_μ '' ball) → BddAbove (V_μ '' ball) →
          (∀ w' : ℤ × ℤ × ℤ, 0 ≤ U_μ w') → (∀ w' : ℤ × ℤ × ℤ, 0 ≤ V_μ w') →
          (∀ r : Fin p₂, u_pat_lim r ≤ U_μ (w r)) → (∀ r : Fin p₂, v_pat_lim r ≤ V_μ (w r)) →
          u_lim ≤ (1 / 4 : ℝ) * sSup (U_μ '' ball) + K_loc * j_lim ∧
          v_lim ≤ (1 / 4 : ℝ) * sSup (V_μ '' ball) + K_loc * u_lim)) ∧
      -- `cov` and `pinOsc` of local observables converge along a finite-Ising exhaustion
      (∀ (S : Type) [Fintype S] [DecidableEq S] (V : ℕ → Type) [∀ n, Fintype (V n)]
        [∀ n, DecidableEq (V n)] (M : ∀ n, FiniteIsingModel (V n)) (emb : ∀ n, S ↪ V n)
        (μ : SpinConfig S → ℝ),
        (∀ τ : SpinConfig S, Filter.Tendsto
          (fun n => ∑ σ ∈ Finset.univ.filter
            (fun σ : SpinConfig (V n) => ∀ x : S, σ (emb n x) = τ x), (M n).prob σ)
          Filter.atTop (nhds (μ τ))) →
        let localObs : (SpinConfig S → ℝ) → (n : ℕ) → SpinConfig (V n) → ℝ :=
          fun f n σ => f (fun x => σ (emb n x))
        let covμ : (SpinConfig S → ℝ) → (SpinConfig S → ℝ) → ℝ :=
          fun f g => (∑ τ, μ τ * (f τ * g τ)) - (∑ τ, μ τ * f τ) * (∑ τ, μ τ * g τ)
        let pinOscμ : (SpinConfig S → ℝ) → Finset S → ℝ :=
          fun f B =>
            (∑ τ ∈ pinConfigs B (fun _ => true), μ τ * f τ) /
                (∑ τ ∈ pinConfigs B (fun _ => true), μ τ) -
              (∑ τ ∈ pinConfigs B (fun _ => false), μ τ * f τ) /
                (∑ τ ∈ pinConfigs B (fun _ => false), μ τ)
        (∀ f g : SpinConfig S → ℝ,
          Filter.Tendsto (fun n => (M n).cov (localObs f n) (localObs g n)) Filter.atTop
            (nhds (covμ f g))) ∧
        (∀ (f : SpinConfig S → ℝ) (B : Finset S),
          (∀ b : Bool, 0 < ∑ τ ∈ pinConfigs B (fun _ => b), μ τ) →
          Filter.Tendsto (fun n => (M n).pinOsc (localObs f n) (B.map (emb n))) Filter.atTop
            (nhds (pinOscμ f B))))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m ν C_1 C_2 C_P ρ _ _ _ _ _ hCP _ _ hrate
    refine ⟨?_, ?_⟩
    · simpa only [neg_mul] using
        exists_pow_six_mul_exp_lt (C_1 * C_2 * C_P) m (ν * (1 + 2 * ρ)) hrate
    · intro s α _ _ hα ι _ p₁ c2 v_lim hp hc0 hc2 hv a_lim z
      exact shell_sum_mul_cap_lt hCP hα (v_lim z) (hp z) hc0 hc2 (hv z)
  · intro p₂ K_loc u_seq j_seq v_seq u_pat_seq v_pat_seq u_lim j_lim v_lim u_pat_lim v_pat_lim
      _ hu hj hv hu_pat hv_pat hrec
    have hu_rec := recurrence_of_tendsto hu hj hu_pat fun n => (hrec n).1
    have hv_rec := recurrence_of_tendsto hv hu hv_pat fun n => (hrec n).2
    refine ⟨hu_rec, hv_rec, ?_⟩
    intro q R z w U_μ V_μ ball hw hU_bdd hV_bdd hU_nn hV_nn hU_pat hV_pat
    have hU_sup := patch_max_le_sSup hw hU_bdd hU_nn hU_pat
    have hV_sup := patch_max_le_sSup hw hV_bdd hV_nn hV_pat
    exact ⟨by linarith, by linarith⟩
  · intro S _ _ V _ _ M emb μ hμ localObs covμ pinOscμ
    exact ⟨fun f g => finiteIsing_exhaustion_tendsto_cov M emb μ hμ (fun _ => f) (fun _ => g) f g
        (fun _ => tendsto_const_nhds) fun _ => tendsto_const_nhds,
      fun f B hpos => finiteIsing_exhaustion_tendsto_pinOsc M emb μ hμ (fun _ => f) f
        (fun _ => tendsto_const_nhds) B hpos⟩

end IsingStableParticles.Proofs
