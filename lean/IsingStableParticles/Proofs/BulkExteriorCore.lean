-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Section 2 core deductions -/

/-- Section 2.2 (uniform cutoff convergence): if `‖a R - b R M‖ ≤ e M` uniformly in `R` with
`e M → 0` and `b R M → L M` as `R → ∞` for each `M`, then `a R` converges to a limit as `R → ∞`. -/
theorem cutoff_diagonal_limit (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ) (L : ℕ → ℂ) (e : ℕ → ℝ)
    (he : Filter.Tendsto e Filter.atTop (nhds 0))
    (hcut : ∀ R M : ℕ, ‖a R - b R M‖ ≤ e M)
    (hlim : ∀ M : ℕ, Filter.Tendsto (fun R => b R M) Filter.atTop (nhds (L M))) :
    ∃ z : ℂ, Filter.Tendsto a Filter.atTop (nhds z) := by
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp he (ε / 3) hε3
    have heM : e M < ε / 3 := by
      have h1 := hM M le_rfl
      rw [Real.dist_eq, sub_zero] at h1
      exact (le_abs_self (e M)).trans_lt h1
    have hcb : CauchySeq (fun R => b R M) := (hlim M).cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcb (ε / 3) hε3
    refine ⟨N, fun R1 hR1 R2 hR2 => ?_⟩
    have h12 : ‖b R1 M - b R2 M‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN R1 hR1 R2 hR2
    have h1 : ‖a R1 - b R1 M‖ ≤ e M := hcut R1 M
    have h2 : ‖b R2 M - a R2‖ ≤ e M := by
      rw [norm_sub_rev]
      exact hcut R2 M
    calc
      dist (a R1) (a R2) = ‖a R1 - a R2‖ := dist_eq_norm _ _
      _ = ‖(a R1 - b R1 M) + (b R1 M - b R2 M) + (b R2 M - a R2)‖ := by
        congr 1; ring
      _ ≤ ‖(a R1 - b R1 M) + (b R1 M - b R2 M)‖ + ‖b R2 M - a R2‖ := norm_add_le _ _
      _ ≤ ‖a R1 - b R1 M‖ + ‖b R1 M - b R2 M‖ + ‖b R2 M - a R2‖ := by
        linarith [norm_add_le (a R1 - b R1 M) (b R1 M - b R2 M)]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  exact cauchySeq_tendsto_of_complete hcauchy

/-- Section 2.3 (Lipschitz association majorant): if `L_F ± F` and `L_G ± G` have nonnegative
bilinear covariances, then `|Cov(F, G)| ≤ Cov(L_F, L_G)`. -/
theorem lipschitz_cov_majorant_bound (covFF covFL covLF covLL : ℝ)
    (h1 : 0 ≤ covLL + covLF + covFL + covFF)
    (h2 : 0 ≤ covLL - covLF - covFL + covFF)
    (h3 : 0 ≤ covLL + covLF - covFL - covFF)
    (h4 : 0 ≤ covLL - covLF + covFL - covFF) :
    |covFF| ≤ covLL :=
  abs_le.mpr ⟨by linarith, by linarith⟩

/-- Section 2.3 (reflection Cauchy–Schwarz contraction): any nonnegative function `f : ℝ → ℝ`
bounded above by `M` and satisfying `f(t)² ≤ f(0) f(2t)` for all `t ≥ 0` satisfies `f(t) ≤ f(0)`. -/
theorem reflection_cs_contraction (f : ℝ → ℝ) (M : ℝ)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t)
    (hbound : ∀ t : ℝ, 0 ≤ t → f t ≤ M)
    (hcs : ∀ t : ℝ, 0 ≤ t → (f t) ^ 2 ≤ f 0 * f (2 * t))
    (t : ℝ) (ht : 0 ≤ t) :
    f t ≤ f 0 := by
  by_contra hlt
  push Not at hlt
  have hf0_nonneg : 0 ≤ f 0 := hnonneg 0 le_rfl
  rcases eq_or_lt_of_le hf0_nonneg with hf0_zero | hf0_pos
  · have hsq : (f t) ^ 2 ≤ 0 := by
      have h1 := hcs t ht
      rw [← hf0_zero, zero_mul] at h1
      exact h1
    have hft0 : f t = 0 := by nlinarith
    linarith
  · set r : ℝ := f t / f 0 with hr_def
    have hr_gt_one : 1 < r := (one_lt_div hf0_pos).mpr hlt
    have hiter : ∀ k : ℕ, f 0 * r ^ (2 ^ k) ≤ f ((2 : ℝ) ^ k * t) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, pow_one, one_mul, hr_def]
        rw [mul_div_cancel₀ _ (ne_of_gt hf0_pos)]
      | succ k ih =>
        have htk : 0 ≤ (2 : ℝ) ^ k * t := by positivity
        have hstep := hcs ((2 : ℝ) ^ k * t) htk
        have hpow_eq : 2 * ((2 : ℝ) ^ k * t) = (2 : ℝ) ^ (k + 1) * t := by
          rw [pow_succ]; ring
        rw [hpow_eq] at hstep
        have hlhs_nonneg : 0 ≤ f 0 * r ^ (2 ^ k) := by
          have hr_pos : 0 ≤ r := by linarith
          positivity
        have hsq_le : (f 0 * r ^ (2 ^ k)) ^ 2 ≤ (f ((2 : ℝ) ^ k * t)) ^ 2 :=
          pow_le_pow_left₀ hlhs_nonneg ih 2
        have hsq_eq : (f 0 * r ^ (2 ^ k)) ^ 2 = f 0 * (f 0 * r ^ (2 ^ (k + 1))) := by
          rw [mul_pow, ← pow_mul, mul_comm (2 ^ k) 2, ← pow_succ']
          ring
        have hmul : f 0 * (f 0 * r ^ (2 ^ (k + 1))) ≤ f 0 * f ((2 : ℝ) ^ (k + 1) * t) := by
          linarith
        exact le_of_mul_le_mul_left hmul hf0_pos
    have hrm1_pos : 0 < r - 1 := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (M / (f 0 * (r - 1)))
    have hbern : 1 + ((2 ^ k : ℕ) : ℝ) * (r - 1) ≤ r ^ (2 ^ k) := by
      have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) (2 ^ k)
      simpa [add_sub_cancel] using h1
    have hk_le_pow : (k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := k))
    have hM_lt : M < f 0 * (1 + ((2 ^ k : ℕ) : ℝ) * (r - 1)) := by
      have h1 : M < f 0 * (r - 1) * (k : ℝ) := by
        have hden : 0 < f 0 * (r - 1) := mul_pos hf0_pos hrm1_pos
        exact (div_lt_iff₀' hden).mp hk
      have h2 : f 0 * (r - 1) * (k : ℝ) ≤ f 0 * (r - 1) * ((2 ^ k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hk_le_pow (by positivity)
      linarith
    have hle_M : f ((2 : ℝ) ^ k * t) ≤ M := hbound ((2 : ℝ) ^ k * t) (by positivity)
    have hge : f 0 * (1 + ((2 ^ k : ℕ) : ℝ) * (r - 1)) ≤ f 0 * r ^ (2 ^ k) :=
      mul_le_mul_of_nonneg_left hbern (le_of_lt hf0_pos)
    linarith [hiter k]

/-! ### Section 3 core deductions -/

/-- Section 3.2 (coupled two-scale decay iteration): if `0 ≤ P(s)` is bounded by `P₀` on `[1/2, 1)`
and satisfies `P(s) ≤ (1/2) P(s - q) + C e^{-ms}` for `s ≥ 1` with `0 < q < 1/2` and `e^{mq} < 2`,
then `P(s) ≤ (P₀ e^m + C / (1 - e^{mq} / 2)) e^{-ms}` for all `s ≥ 1/2`. -/
theorem two_scale_decay_iteration (P : ℝ → ℝ) (m q P0 C : ℝ)
    (hm : 0 < m) (hq0 : 0 < q) (hq_half : q < 1 / 2) (hq_exp : Real.exp (m * q) < 2)
    (hP0 : 0 ≤ P0) (hC : 0 ≤ C)
    (hnonneg : ∀ s : ℝ, 0 ≤ P s)
    (hbase : ∀ s : ℝ, 1 / 2 ≤ s → s < 1 → P s ≤ P0)
    (hstep : ∀ s : ℝ, 1 ≤ s → P s ≤ (1 / 2) * P (s - q) + C * Real.exp (-m * s)) :
    ∀ s : ℝ, 1 / 2 ≤ s →
      P s ≤ (P0 * Real.exp m + C / (1 - Real.exp (m * q) / 2)) * Real.exp (-m * s) := by
  set α : ℝ := Real.exp (m * q) / 2 with hα_def
  have hα_pos : 0 < α := by positivity
  have hα_lt_one : α < 1 := by linarith
  have h1mα_pos : 0 < 1 - α := by linarith
  set B : ℝ := P0 * Real.exp m + C / (1 - α) with hB_def
  have haux : ∀ n : ℕ, ∀ s : ℝ, 1 / 2 ≤ s → s < 1 + (n : ℝ) * q →
      Real.exp (m * s) * P s ≤ B := by
    intro n
    induction n with
    | zero =>
      intro s hs1 hs2
      simp only [Nat.cast_zero, zero_mul, add_zero] at hs2
      have hPs : P s ≤ P0 := hbase s hs1 hs2
      have hexp : Real.exp (m * s) ≤ Real.exp m := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have hCterm : 0 ≤ C / (1 - α) := div_nonneg hC (le_of_lt h1mα_pos)
      calc
        Real.exp (m * s) * P s ≤ Real.exp m * P0 :=
          mul_le_mul hexp hPs (hnonneg s) (by positivity)
        _ = P0 * Real.exp m := mul_comm _ _
        _ ≤ B := by linarith
    | succ n ih =>
      intro s hs1 hs2
      by_cases hs_lt1 : s < 1
      · have hPs : P s ≤ P0 := hbase s hs1 hs_lt1
        have hexp : Real.exp (m * s) ≤ Real.exp m := by
          apply Real.exp_le_exp.mpr
          nlinarith
        have hCterm : 0 ≤ C / (1 - α) := div_nonneg hC (le_of_lt h1mα_pos)
        calc
          Real.exp (m * s) * P s ≤ Real.exp m * P0 :=
            mul_le_mul hexp hPs (hnonneg s) (by positivity)
          _ = P0 * Real.exp m := mul_comm _ _
          _ ≤ B := by linarith
      · push Not at hs_lt1
        have hsq1 : 1 / 2 ≤ s - q := by linarith
        have hsq2 : s - q < 1 + (n : ℝ) * q := by
          rw [Nat.cast_succ] at hs2
          linarith
        have hih : Real.exp (m * (s - q)) * P (s - q) ≤ B := ih (s - q) hsq1 hsq2
        have hst : P s ≤ (1 / 2) * P (s - q) + C * Real.exp (-m * s) := hstep s hs_lt1
        have hexp_pos : 0 ≤ Real.exp (m * s) := le_of_lt (Real.exp_pos _)
        have hmul := mul_le_mul_of_nonneg_left hst hexp_pos
        have hexp_split : Real.exp (m * s) * ((1 / 2) * P (s - q) + C * Real.exp (-m * s)) =
            α * (Real.exp (m * (s - q)) * P (s - q)) + C := by
          have h1 : Real.exp (m * s) = Real.exp (m * q) * Real.exp (m * (s - q)) := by
            rw [← Real.exp_add]; congr 1; ring
          have h2 : Real.exp (m * s) * Real.exp (-m * s) = 1 := by
            rw [← Real.exp_add]; simp
          calc
            Real.exp (m * s) * ((1 / 2) * P (s - q) + C * Real.exp (-m * s))
                = Real.exp (m * s) * ((1 / 2) * P (s - q)) +
                  C * (Real.exp (m * s) * Real.exp (-m * s)) := by ring
            _ = (Real.exp (m * q) * Real.exp (m * (s - q))) * ((1 / 2) * P (s - q)) + C * 1 := by
                  rw [h2, h1]
            _ = α * (Real.exp (m * (s - q)) * P (s - q)) + C := by rw [hα_def]; ring
        have hcontract : α * B + C ≤ B := by
          have hP0exp : 0 ≤ P0 * Real.exp m := by positivity
          have hCeq : α * (C / (1 - α)) + C = C / (1 - α) := by
            field_simp [ne_of_gt h1mα_pos]
            ring
          have hP0le : α * (P0 * Real.exp m) ≤ P0 * Real.exp m := by nlinarith
          rw [hB_def]
          linarith
        calc
          Real.exp (m * s) * P s
              ≤ α * (Real.exp (m * (s - q)) * P (s - q)) + C := by linarith
          _ ≤ α * B + C := by nlinarith
          _ ≤ B := hcontract
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_gt ((s - 1) / q)
  have hs_lt : s < 1 + (n : ℝ) * q := by
    have h1 : s - 1 < (n : ℝ) * q := (div_lt_iff₀ hq0).mp hn
    linarith
  have hQ := haux n s hs hs_lt
  have hneg_pos : 0 ≤ Real.exp (-m * s) := le_of_lt (Real.exp_pos _)
  have hmul := mul_le_mul_of_nonneg_right hQ hneg_pos
  have hcancel : Real.exp (m * s) * P s * Real.exp (-m * s) = P s := by
    have h1 : Real.exp (m * s) * Real.exp (-m * s) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      Real.exp (m * s) * P s * Real.exp (-m * s)
          = P s * (Real.exp (m * s) * Real.exp (-m * s)) := by ring
      _ = P s := by rw [h1, mul_one]
  linarith

/-- Section 3.3 (two-shell exponential propagation): for `0 < ν < m`, `0 < ρ`, `ν(1 + 2ρ) < m`,
and any `C_shell > 0`, `C_P ≥ 0`, there exists an integer shell scale `s ≥ 1` such that
`C_shell * s^6 * (C_P * e^{-ms}) < e^{-ν (1 + 2ρ) s}`. -/
theorem two_shell_iter_decay (m ν ρ C_shell C_P : ℝ)
    (hν0 : 0 < ν) (hρ0 : 0 < ρ) (hνρ : ν * (1 + 2 * ρ) < m)
    (hCs : 0 < C_shell) (hCP : 0 ≤ C_P) :
    ∃ s : ℕ, 1 ≤ s ∧
      C_shell * (s : ℝ) ^ 6 * (C_P * Real.exp (-m * (s : ℝ))) <
        Real.exp (-ν * (1 + 2 * ρ) * (s : ℝ)) := by
  have _ := hν0
  have _ := hρ0
  have _ := hCs
  have _ := hCP
  set δ : ℝ := m - ν * (1 + 2 * ρ) with hδ_def
  have hδ : 0 < δ := by linarith
  have hδ7_pos : 0 < δ ^ 7 / (Nat.factorial 7 : ℝ) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C_shell * C_P / (δ ^ 7 / (Nat.factorial 7 : ℝ)))
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  set s : ℕ := max N 1
  have hs1 : 1 ≤ s := le_max_right N 1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs1)
  have hs_gt : C_shell * C_P / (δ ^ 7 / (Nat.factorial 7 : ℝ)) < (s : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
  have hpoly_lt : C_shell * C_P * (s : ℝ) ^ 6 < (δ * (s : ℝ)) ^ 7 / (Nat.factorial 7 : ℝ) := by
    have h1 : C_shell * C_P < (s : ℝ) * (δ ^ 7 / (Nat.factorial 7 : ℝ)) :=
      (div_lt_iff₀ hδ7_pos).mp hs_gt
    have hs6_pos : 0 < (s : ℝ) ^ 6 := by positivity
    have h2 : C_shell * C_P * (s : ℝ) ^ 6 <
        (s : ℝ) * (δ ^ 7 / (Nat.factorial 7 : ℝ)) * (s : ℝ) ^ 6 :=
      mul_lt_mul_of_pos_right h1 hs6_pos
    have h3 : (s : ℝ) * (δ ^ 7 / (Nat.factorial 7 : ℝ)) * (s : ℝ) ^ 6 =
        (δ * (s : ℝ)) ^ 7 / (Nat.factorial 7 : ℝ) := by ring
    linarith
  have htaylor : (δ * (s : ℝ)) ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp (δ * (s : ℝ)) :=
    Real.pow_div_factorial_le_exp (δ * (s : ℝ)) (by positivity) 7
  have hlt_exp : C_shell * (s : ℝ) ^ 6 * C_P < Real.exp (δ * (s : ℝ)) := by linarith
  have hexp_pos : 0 < Real.exp (-m * (s : ℝ)) := Real.exp_pos _
  have hmul := mul_lt_mul_of_pos_right hlt_exp hexp_pos
  have hrhs : Real.exp (δ * (s : ℝ)) * Real.exp (-m * (s : ℝ)) =
      Real.exp (-ν * (1 + 2 * ρ) * (s : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    rw [hδ_def]
    ring
  linarith

/-- Section 3.3 (odds monotonicity to event independence): for any strictly positive finite joint
law `μ` on `ι × κ` with `OddsMonotone`, if the extremal log-odds ratio variation across `i ∈ ι`
is at most `δ ≥ 0`, then for all nonempty events `A ⊆ ι` and `D ⊆ κ`,
`|log(P(A × D) / (P(A) P(D)))| ≤ 2 δ`. -/
theorem odds_mono_event_log_ratio {ι κ : Type*} [Fintype ι] [Fintype κ] [LE ι] [LE κ]
    (μ : FiniteJointDist ι κ) (botI : ι) (botK topK : κ)
    (hbotI : ∀ i : ι, botI ≤ i) (hbotK : ∀ j : κ, botK ≤ j) (htopK : ∀ j : κ, j ≤ topK)
    (hmono : μ.OddsMonotone) (δ : ℝ) (hδ : 0 ≤ δ)
    (hext : ∀ i : ι,
      |Real.log (μ.p i topK / μ.p i botK) - Real.log (μ.p botI topK / μ.p botI botK)| ≤ δ)
    (A : Finset ι) (D : Finset κ) (hA : A.Nonempty) (hD : D.Nonempty) :
    |Real.log (μ.jointProb A D / (μ.margA A * μ.margB D))| ≤ 2 * δ := by
  have _ := hδ
  let L : ι → κ → ℝ := fun i j => Real.log (μ.p i j / μ.p botI j)
  have hL_bounds : ∀ i : ι, ∀ j : κ, L i botK ≤ L i j ∧ L i j ≤ L i topK := by
    intro i j
    constructor
    · apply Real.log_le_log (div_pos (μ.pos i botK) (μ.pos botI botK))
      exact hmono botI i (hbotI i) botK j (hbotK j)
    · apply Real.log_le_log (div_pos (μ.pos i j) (μ.pos botI j))
      exact hmono botI i (hbotI i) j topK (htopK j)
  have hL_osc : ∀ i : ι, L i topK - L i botK ≤ δ := by
    intro i
    have heq : L i topK - L i botK =
        Real.log (μ.p i topK / μ.p i botK) - Real.log (μ.p botI topK / μ.p botI botK) := by
      simp only [L]
      rw [Real.log_div (ne_of_gt (μ.pos i topK)) (ne_of_gt (μ.pos botI topK)),
          Real.log_div (ne_of_gt (μ.pos i botK)) (ne_of_gt (μ.pos botI botK)),
          Real.log_div (ne_of_gt (μ.pos i topK)) (ne_of_gt (μ.pos i botK)),
          Real.log_div (ne_of_gt (μ.pos botI topK)) (ne_of_gt (μ.pos botI botK))]
      ring
    rw [heq]
    exact (le_abs_self _).trans (hext i)
  have hL_diff : ∀ i : ι, ∀ j1 j2 : κ, |L i j1 - L i j2| ≤ δ := by
    intro i j1 j2
    have h1 := hL_bounds i j1
    have h2 := hL_bounds i j2
    have h3 := hL_osc i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcross : ∀ i1 i2 : ι, ∀ j1 j2 : κ,
      Real.exp (-2 * δ) * (μ.p i1 j2 * μ.p i2 j1) ≤ μ.p i1 j1 * μ.p i2 j2 ∧
      μ.p i1 j1 * μ.p i2 j2 ≤ Real.exp (2 * δ) * (μ.p i1 j2 * μ.p i2 j1) := by
    intro i1 i2 j1 j2
    have h1 := abs_le.mp (hL_diff i1 j1 j2)
    have h2 := abs_le.mp (hL_diff i2 j1 j2)
    have hlog_eq :
        Real.log ((μ.p i1 j1 * μ.p i2 j2) / (μ.p i1 j2 * μ.p i2 j1)) =
        (L i1 j1 - L i1 j2) - (L i2 j1 - L i2 j2) := by
      simp only [L]
      rw [Real.log_div (ne_of_gt (mul_pos (μ.pos i1 j1) (μ.pos i2 j2)))
            (ne_of_gt (mul_pos (μ.pos i1 j2) (μ.pos i2 j1))),
          Real.log_mul (ne_of_gt (μ.pos i1 j1)) (ne_of_gt (μ.pos i2 j2)),
          Real.log_mul (ne_of_gt (μ.pos i1 j2)) (ne_of_gt (μ.pos i2 j1)),
          Real.log_div (ne_of_gt (μ.pos i1 j1)) (ne_of_gt (μ.pos botI j1)),
          Real.log_div (ne_of_gt (μ.pos i1 j2)) (ne_of_gt (μ.pos botI j2)),
          Real.log_div (ne_of_gt (μ.pos i2 j1)) (ne_of_gt (μ.pos botI j1)),
          Real.log_div (ne_of_gt (μ.pos i2 j2)) (ne_of_gt (μ.pos botI j2))]
      ring
    have hden_pos : 0 < μ.p i1 j2 * μ.p i2 j1 := mul_pos (μ.pos i1 j2) (μ.pos i2 j1)
    have hnum_pos : 0 < μ.p i1 j1 * μ.p i2 j2 := mul_pos (μ.pos i1 j1) (μ.pos i2 j2)
    have hratio_pos : 0 < (μ.p i1 j1 * μ.p i2 j2) / (μ.p i1 j2 * μ.p i2 j1) :=
      div_pos hnum_pos hden_pos
    constructor
    · have hlo : -2 * δ ≤ Real.log ((μ.p i1 j1 * μ.p i2 j2) / (μ.p i1 j2 * μ.p i2 j1)) := by
        linarith
      have hexp := Real.exp_le_exp.mpr hlo
      rw [Real.exp_log hratio_pos] at hexp
      exact (le_div_iff₀ hden_pos).mp hexp
    · have hhi : Real.log ((μ.p i1 j1 * μ.p i2 j2) / (μ.p i1 j2 * μ.p i2 j1)) ≤ 2 * δ := by
        linarith
      have hexp := Real.exp_le_exp.mpr hhi
      rw [Real.exp_log hratio_pos] at hexp
      exact (div_le_iff₀ hden_pos).mp hexp
  have hsum_mid :
      (∑ i1 ∈ A, ∑ j1 ∈ D, ∑ i2 : ι, ∑ j2 : κ, μ.p i1 j1 * μ.p i2 j2) = μ.jointProb A D := by
    have h1 : ∀ i1 j1, (∑ i2 : ι, ∑ j2 : κ, μ.p i1 j1 * μ.p i2 j2) = μ.p i1 j1 := by
      intro i1 j1
      calc
        (∑ i2 : ι, ∑ j2 : κ, μ.p i1 j1 * μ.p i2 j2)
            = ∑ i2 : ι, μ.p i1 j1 * (∑ j2 : κ, μ.p i2 j2) := by
              congr 1; ext i2; rw [← Finset.mul_sum]
        _ = μ.p i1 j1 * (∑ i2 : ι, ∑ j2 : κ, μ.p i2 j2) := by rw [← Finset.mul_sum]
        _ = μ.p i1 j1 := by rw [μ.sum_eq_one, mul_one]
    simp only [h1, FiniteJointDist.jointProb]
  have hsum_prod :
      (∑ i1 ∈ A, ∑ j1 ∈ D, ∑ i2 : ι, ∑ j2 : κ, μ.p i1 j2 * μ.p i2 j1) =
        μ.margA A * μ.margB D := by
    have hinner : ∀ i1 j1,
        (∑ i2 : ι, ∑ j2 : κ, μ.p i1 j2 * μ.p i2 j1) =
          (∑ j2 : κ, μ.p i1 j2) * (∑ i2 : ι, μ.p i2 j1) := by
      intro i1 j1
      calc
        (∑ i2 : ι, ∑ j2 : κ, μ.p i1 j2 * μ.p i2 j1)
            = ∑ i2 : ι, (∑ j2 : κ, μ.p i1 j2) * μ.p i2 j1 := by
              congr 1; ext i2; rw [← Finset.sum_mul]
        _ = (∑ j2 : κ, μ.p i1 j2) * (∑ i2 : ι, μ.p i2 j1) := by rw [← Finset.mul_sum]
    simp only [hinner]
    calc
      (∑ i1 ∈ A, ∑ j1 ∈ D, (∑ j2 : κ, μ.p i1 j2) * (∑ i2 : ι, μ.p i2 j1))
          = ∑ i1 ∈ A, (∑ j2 : κ, μ.p i1 j2) * (∑ j1 ∈ D, ∑ i2 : ι, μ.p i2 j1) := by
            congr 1; ext i1; rw [← Finset.mul_sum]
      _ = (∑ i1 ∈ A, ∑ j2 : κ, μ.p i1 j2) * (∑ j1 ∈ D, ∑ i2 : ι, μ.p i2 j1) := by
            rw [← Finset.sum_mul]
      _ = μ.margA A * μ.margB D := by
            unfold FiniteJointDist.margA FiniteJointDist.margB FiniteJointDist.jointProb
            rw [Finset.sum_comm (s := D) (t := Finset.univ)]
  have hlo_all : Real.exp (-2 * δ) * (μ.margA A * μ.margB D) ≤ μ.jointProb A D := by
    rw [← hsum_mid, ← hsum_prod]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i1 _ => Finset.sum_le_sum fun j1 _ =>
      Finset.sum_le_sum fun i2 _ => Finset.sum_le_sum fun j2 _ => (hcross i1 i2 j1 j2).1
  have hhi_all : μ.jointProb A D ≤ Real.exp (2 * δ) * (μ.margA A * μ.margB D) := by
    rw [← hsum_mid, ← hsum_prod]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i1 _ => Finset.sum_le_sum fun j1 _ =>
      Finset.sum_le_sum fun i2 _ => Finset.sum_le_sum fun j2 _ => (hcross i1 i2 j1 j2).2
  have hjp_pos : 0 < μ.jointProb A D := by
    obtain ⟨i0, hi0⟩ := hA
    obtain ⟨j0, hj0⟩ := hD
    unfold FiniteJointDist.jointProb
    exact Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => μ.pos i j) ⟨j0, hj0⟩) ⟨i0, hi0⟩
  have hmA_pos : 0 < μ.margA A := by
    obtain ⟨i0, hi0⟩ := hA
    obtain ⟨j0, hj0⟩ := hD
    unfold FiniteJointDist.margA FiniteJointDist.jointProb
    exact Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => μ.pos i j) ⟨j0, Finset.mem_univ j0⟩)
      ⟨i0, hi0⟩
  have hmB_pos : 0 < μ.margB D := by
    obtain ⟨i0, hi0⟩ := hA
    obtain ⟨j0, hj0⟩ := hD
    unfold FiniteJointDist.margB FiniteJointDist.jointProb
    exact Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => μ.pos i j) ⟨j0, hj0⟩)
      ⟨i0, Finset.mem_univ i0⟩
  have hden_pos : 0 < μ.margA A * μ.margB D := mul_pos hmA_pos hmB_pos
  have hratio_pos : 0 < μ.jointProb A D / (μ.margA A * μ.margB D) := div_pos hjp_pos hden_pos
  rw [abs_le]
  constructor
  · have h1 : Real.exp (-(2 * δ)) ≤ μ.jointProb A D / (μ.margA A * μ.margB D) := by
      rw [le_div_iff₀ hden_pos]
      simpa [neg_mul] using hlo_all
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  · have h1 : μ.jointProb A D / (μ.margA A * μ.margB D) ≤ Real.exp (2 * δ) :=
      (div_le_iff₀ hden_pos).mpr hhi_all
    have h2 := Real.log_le_log hratio_pos h1
    rwa [Real.log_exp] at h2

/-- Section 3.3 (Halmos monotone class theorem): every monotone class `ℳ` containing an algebra
of sets `𝒜` contains the entire generated `σ`-algebra `MeasurableSpace.generateFrom 𝒜`. -/
theorem monotone_class_theorem {α : Type*} (𝒜 ℳ : Set (Set α))
    (hAlg : IsSetAlgebra 𝒜) (hMono : IsMonotoneClass ℳ) (hsub : 𝒜 ⊆ ℳ) :
    ∀ s : Set α, @MeasurableSet α (MeasurableSpace.generateFrom 𝒜) s → s ∈ ℳ := by
  let ℳ0 : Set (Set α) := {s | ∀ N : Set (Set α), IsMonotoneClass N → 𝒜 ⊆ N → s ∈ N}
  have hsub0 : 𝒜 ⊆ ℳ0 := fun s hs N _ hAN => hAN hs
  have h0sub : ℳ0 ⊆ ℳ := fun s hs => hs ℳ hMono hsub
  have hMono0 : IsMonotoneClass ℳ0 := by
    refine ⟨?_, ?_⟩
    · intro f hmf hf N hMN hAN
      exact hMN.iUnion_mono f hmf (fun n => hf n N hMN hAN)
    · intro f haf hf N hMN hAN
      exact hMN.iInter_anti f haf (fun n => hf n N hMN hAN)
  have hEmpty0 : ∅ ∈ ℳ0 := hsub0 hAlg.empty_mem
  have hCompl0 : ∀ s ∈ ℳ0, sᶜ ∈ ℳ0 := by
    let N1 : Set (Set α) := {s | sᶜ ∈ ℳ0}
    have hMN1 : IsMonotoneClass N1 := by
      refine ⟨?_, ?_⟩
      · intro f hmf hf
        change (⋃ n, f n)ᶜ ∈ ℳ0
        rw [Set.compl_iUnion]
        exact hMono0.iInter_anti (fun n => (f n)ᶜ)
          (fun m n hmn => Set.compl_subset_compl.mpr (hmf hmn)) hf
      · intro f haf hf
        change (⋂ n, f n)ᶜ ∈ ℳ0
        rw [Set.compl_iInter]
        exact hMono0.iUnion_mono (fun n => (f n)ᶜ)
          (fun m n hmn => Set.compl_subset_compl.mpr (haf hmn)) hf
    have hAN1 : 𝒜 ⊆ N1 := fun s hs => hsub0 (hAlg.compl_mem s hs)
    intro s hs
    exact hs N1 hMN1 hAN1
  have hInter_left : ∀ a ∈ 𝒜, ∀ s ∈ ℳ0, a ∩ s ∈ ℳ0 := by
    intro a ha
    let Na : Set (Set α) := {s | a ∩ s ∈ ℳ0}
    have hMNa : IsMonotoneClass Na := by
      refine ⟨?_, ?_⟩
      · intro f hmf hf
        change a ∩ (⋃ n, f n) ∈ ℳ0
        rw [Set.inter_iUnion]
        exact hMono0.iUnion_mono (fun n => a ∩ f n)
          (fun m n hmn => Set.inter_subset_inter_right a (hmf hmn)) hf
      · intro f haf hf
        change a ∩ (⋂ n, f n) ∈ ℳ0
        rw [Set.inter_iInter]
        exact hMono0.iInter_anti (fun n => a ∩ f n)
          (fun m n hmn => Set.inter_subset_inter_right a (haf hmn)) hf
    have hANa : 𝒜 ⊆ Na := fun s hs => hsub0 (hAlg.inter_mem a ha s hs)
    intro s hs
    exact hs Na hMNa hANa
  have hInter0 : ∀ s ∈ ℳ0, ∀ t ∈ ℳ0, s ∩ t ∈ ℳ0 := by
    intro s hs t ht
    let Nt : Set (Set α) := {u | u ∩ t ∈ ℳ0}
    have hMNt : IsMonotoneClass Nt := by
      refine ⟨?_, ?_⟩
      · intro f hmf hf
        change (⋃ n, f n) ∩ t ∈ ℳ0
        rw [Set.iUnion_inter]
        exact hMono0.iUnion_mono (fun n => f n ∩ t)
          (fun m n hmn => Set.inter_subset_inter_left t (hmf hmn)) hf
      · intro f haf hf
        change (⋂ n, f n) ∩ t ∈ ℳ0
        rw [Set.iInter_inter]
        exact hMono0.iInter_anti (fun n => f n ∩ t)
          (fun m n hmn => Set.inter_subset_inter_left t (haf hmn)) hf
    have hANt : 𝒜 ⊆ Nt := fun a ha => hInter_left a ha t ht
    exact hs Nt hMNt hANt
  have hUnion0 : ∀ s ∈ ℳ0, ∀ t ∈ ℳ0, s ∪ t ∈ ℳ0 := by
    intro s hs t ht
    have h1 : (sᶜ ∩ tᶜ)ᶜ ∈ ℳ0 := hCompl0 _ (hInter0 _ (hCompl0 s hs) _ (hCompl0 t ht))
    simpa [Set.compl_inter, compl_compl] using h1
  have hCountUnion0 : ∀ f : ℕ → Set α, (∀ n, f n ∈ ℳ0) → (⋃ n, f n) ∈ ℳ0 := by
    intro f hf
    let g : ℕ → Set α := fun n => ⋃ k ≤ n, f k
    have hg_mem : ∀ n, g n ∈ ℳ0 := by
      intro n
      induction n with
      | zero =>
        have : g 0 = f 0 := by
          ext x; simp [g]
        rw [this]; exact hf 0
      | succ n ih =>
        have : g (n + 1) = g n ∪ f (n + 1) := by
          ext x
          simp only [g, Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨k, hk, hx⟩
            rcases Nat.le_succ_iff.mp hk with hle | rfl
            · exact Or.inl ⟨k, hle, hx⟩
            · exact Or.inr hx
          · rintro (⟨k, hk, hx⟩ | hx)
            · exact ⟨k, Nat.le_succ_of_le hk, hx⟩
            · exact ⟨n + 1, le_rfl, hx⟩
        rw [this]
        exact hUnion0 (g n) ih (f (n + 1)) (hf (n + 1))
    have hg_mono : Monotone g := by
      intro m n hmn x hx
      simp only [g, Set.mem_iUnion] at hx ⊢
      obtain ⟨k, hk, hkx⟩ := hx
      exact ⟨k, le_trans hk hmn, hkx⟩
    have heq : (⋃ n, f n) = (⋃ n, g n) := by
      ext x
      simp only [g, Set.mem_iUnion]
      constructor
      · rintro ⟨n, hnx⟩
        exact ⟨n, n, le_rfl, hnx⟩
      · rintro ⟨_, k, _, hkx⟩
        exact ⟨k, hkx⟩
    rw [heq]
    exact hMono0.iUnion_mono g hg_mono hg_mem
  let ms : MeasurableSpace α :=
    { MeasurableSet' := fun s => s ∈ ℳ0
      measurableSet_empty := hEmpty0
      measurableSet_compl := hCompl0
      measurableSet_iUnion := hCountUnion0 }
  have hle : MeasurableSpace.generateFrom 𝒜 ≤ ms :=
    MeasurableSpace.generateFrom_le (fun s hs => hsub0 hs)
  intro s hs
  exact h0sub (hle s hs)

end IsingStableParticles.Proofs
