-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

@[expose] public section

namespace IsingStableParticles

open scoped BigOperators

/-! ### Section 4.3: Transfer trace power tail -/

theorem transfer_trace_power_tail_proof {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM)
    (l t : ℝ) (hl : 0 < l) (hlt : l ≤ t) :
    0 ≤ S.traceAt t - 1 ∧
    S.traceAt t - 1 ≤ (S.traceAt l - 1) ^ (t / l) := by
  let z0 : Fin M := ⟨0, hM⟩
  have hsplit : ∀ s : ℝ, S.traceAt s - 1 = ∑ i ∈ Finset.univ.erase z0, Real.exp (-s * S.E i) := by
    intro s
    unfold TransferSpectrum.traceAt
    rw [← Finset.add_sum_erase Finset.univ (fun i => Real.exp (-s * S.E i)) (Finset.mem_univ z0)]
    simp [z0, S.vacuum]
  have hnonneg : ∀ s : ℝ, 0 ≤ S.traceAt s - 1 := by
    intro s
    rw [hsplit s]
    exact Finset.sum_nonneg (fun i _ => Real.exp_nonneg _)
  refine ⟨hnonneg t, ?_⟩
  set α : ℝ := t / l
  have hα : 1 ≤ α := (one_le_div hl).2 hlt
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  set A : ℝ := ∑ i ∈ Finset.univ.erase z0, Real.exp (-l * S.E i)
  have hA : S.traceAt l - 1 = A := hsplit l
  have hA_nn : 0 ≤ A := Finset.sum_nonneg (fun i _ => Real.exp_nonneg _)
  rw [hsplit t, hA]
  by_cases hA0 : A = 0
  · have hzero : ∀ i ∈ Finset.univ.erase z0, Real.exp (-l * S.E i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Real.exp_nonneg _)).1 hA0
    have hsum0 : (∑ i ∈ Finset.univ.erase z0, Real.exp (-t * S.E i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exfalso
      exact (Real.exp_pos (-l * S.E i)).ne' (hzero i hi)
    rw [hsum0, hA0, Real.zero_rpow hα0.ne']
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hterm : ∀ i ∈ Finset.univ.erase z0,
        Real.exp (-t * S.E i) ≤ A ^ (α - 1) * Real.exp (-l * S.E i) := by
      intro i hi
      set x : ℝ := Real.exp (-l * S.E i)
      have hx_pos : 0 < x := Real.exp_pos _
      have hx_le : x ≤ A :=
        Finset.single_le_sum (f := fun j => Real.exp (-l * S.E j)) (fun j _ => Real.exp_nonneg _) hi
      have hratio_nn : 0 ≤ x / A := div_nonneg hx_pos.le hA_pos.le
      have hratio_le : x / A ≤ 1 := (div_le_one hA_pos).2 hx_le
      have hrpow_le : (x / A) ^ α ≤ x / A := Real.rpow_le_self_of_le_one hratio_nn hratio_le hα
      have hexp : Real.exp (-t * S.E i) = x ^ α := by
        rw [← Real.exp_mul]
        congr 1
        dsimp [α]
        field_simp [hl.ne']
      rw [hexp]
      rw [Real.div_rpow hx_pos.le hA_pos.le] at hrpow_le
      have h1 : x ^ α ≤ (x / A) * A ^ α := by
        have := mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hA_pos.le α)
        rwa [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hA_pos α).ne'] at this
      have h2 : (x / A) * A ^ α = A ^ (α - 1) * x := by
        rw [Real.rpow_sub hA_pos, Real.rpow_one]
        ring
      linarith
    calc ∑ i ∈ Finset.univ.erase z0, Real.exp (-t * S.E i)
        ≤ ∑ i ∈ Finset.univ.erase z0, (A ^ (α - 1) * Real.exp (-l * S.E i)) :=
          Finset.sum_le_sum hterm
      _ = A ^ (α - 1) * A := by rw [← Finset.mul_sum]
      _ = A ^ α := by
          rw [Real.rpow_sub hA_pos, Real.rpow_one, div_mul_cancel₀ _ hA_pos.ne']

/-! ### Section 4.4: Exact 2D period-doubling identity & quartic trace comparison -/

theorem doubling_log_trace_identity_proof (R w _w2 t : ℕ)
    (hR : 0 < R) (hw : 0 < w) (ht : 0 < t)
    (lam2w lamw lam_t lam_w : ℝ) (hlam1 : 0 < lam2w) (hlam2 : 0 < lamw)
    (hlam3 : 0 < lam_t) (hlam4 : 0 < lam_w)
    (R2wt Rwt R2ww Rww B2wt Bwt B2ww Bww : ℝ)
    (hR1 : 0 < R2wt) (hR2 : 0 < Rwt) (hR3 : 0 < R2ww) (hR4 : 0 < Rww)
    (hB1 : 0 < B2wt) (hB2 : 0 < Bwt) (hB3 : 0 < B2ww) (hB4 : 0 < Bww)
    (hZ1 : lam2w ^ (R * t) * R2wt = lam_t ^ (R * (2 * w)) * B2wt)
    (hZ2 : lamw ^ (R * t) * Rwt = lam_t ^ (R * w) * Bwt)
    (hZ3 : lam2w ^ (R * w) * R2ww = lam_w ^ (R * (2 * w)) * B2ww)
    (hZ4 : lamw ^ (R * w) * Rww = lam_w ^ (R * w) * Bww) :
    (Real.log R2wt - 2 * Real.log Rwt) =
      (Real.log B2wt - 2 * Real.log Bwt) +
        ((t : ℝ) / (w : ℝ)) *
          ((Real.log R2ww - 2 * Real.log Rww) - (Real.log B2ww - 2 * Real.log Bww)) := by
  have hlog1 : ((R * t : ℕ) : ℝ) * Real.log lam2w + Real.log R2wt =
      ((R * (2 * w) : ℕ) : ℝ) * Real.log lam_t + Real.log B2wt := by
    have h := congrArg Real.log hZ1
    rw [Real.log_mul (pow_pos hlam1 _).ne' hR1.ne',
        Real.log_mul (pow_pos hlam3 _).ne' hB1.ne',
        Real.log_pow, Real.log_pow] at h
    exact h
  have hlog2 : ((R * t : ℕ) : ℝ) * Real.log lamw + Real.log Rwt =
      ((R * w : ℕ) : ℝ) * Real.log lam_t + Real.log Bwt := by
    have h := congrArg Real.log hZ2
    rw [Real.log_mul (pow_pos hlam2 _).ne' hR2.ne',
        Real.log_mul (pow_pos hlam3 _).ne' hB2.ne',
        Real.log_pow, Real.log_pow] at h
    exact h
  have hlog3 : ((R * w : ℕ) : ℝ) * Real.log lam2w + Real.log R2ww =
      ((R * (2 * w) : ℕ) : ℝ) * Real.log lam_w + Real.log B2ww := by
    have h := congrArg Real.log hZ3
    rw [Real.log_mul (pow_pos hlam1 _).ne' hR3.ne',
        Real.log_mul (pow_pos hlam4 _).ne' hB3.ne',
        Real.log_pow, Real.log_pow] at h
    exact h
  have hlog4 : ((R * w : ℕ) : ℝ) * Real.log lamw + Real.log Rww =
      ((R * w : ℕ) : ℝ) * Real.log lam_w + Real.log Bww := by
    have h := congrArg Real.log hZ4
    rw [Real.log_mul (pow_pos hlam2 _).ne' hR4.ne',
        Real.log_mul (pow_pos hlam4 _).ne' hB4.ne',
        Real.log_pow, Real.log_pow] at h
    exact h
  push_cast at hlog1 hlog2 hlog3 hlog4
  have hdiff_t : (R : ℝ) * (t : ℝ) * (Real.log lam2w - 2 * Real.log lamw) +
      (Real.log R2wt - 2 * Real.log Rwt) = Real.log B2wt - 2 * Real.log Bwt := by
    linarith
  have hdiff_w : (R : ℝ) * (w : ℝ) * (Real.log lam2w - 2 * Real.log lamw) +
      (Real.log R2ww - 2 * Real.log Rww) = Real.log B2ww - 2 * Real.log Bww := by
    linarith
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hwpos : (0 : ℝ) < w := Nat.cast_pos.2 hw
  have hRw_ne : (R : ℝ) * (w : ℝ) ≠ 0 := (mul_pos hRpos hwpos).ne'
  have hlam_diff : Real.log lam2w - 2 * Real.log lamw =
      ((Real.log B2ww - 2 * Real.log Bww) - (Real.log R2ww - 2 * Real.log Rww)) / ((R : ℝ) * (w : ℝ)) := by
    rw [eq_div_iff hRw_ne]
    linarith
  rw [hlam_diff] at hdiff_t
  have h1 : (R : ℝ) * (t : ℝ) *
      (((Real.log B2ww - 2 * Real.log Bww) - (Real.log R2ww - 2 * Real.log Rww)) / ((R : ℝ) * (w : ℝ))) =
      ((t : ℝ) / (w : ℝ)) * ((Real.log B2ww - 2 * Real.log Bww) - (Real.log R2ww - 2 * Real.log Rww)) := by
    field_simp [hRpos.ne', hwpos.ne']
  linarith

theorem quartic_trace_diff_bound_proof (R1 R2 η : ℝ)
    (h1 : 1 ≤ R1) (h1u : R1 ≤ 2) (h2 : 1 ≤ R2) (_h2u : R2 ≤ 2)
    (hη : 0 ≤ η) (hlog : |Real.log R2 - 4 * Real.log R1| ≤ η) :
    |R2 - R1 ^ 4| ≤ 16 * (Real.exp η - 1) := by
  have hR1_pos : 0 < R1 := by linarith
  have hR2_pos : 0 < R2 := by linarith
  have hR14_pos : 0 < R1 ^ 4 := pow_pos hR1_pos 4
  set u : ℝ := Real.log R2 - 4 * Real.log R1
  have hu_exp : R2 = R1 ^ 4 * Real.exp u := by
    dsimp [u]
    have h4mul : (4 : ℝ) * Real.log R1 = ((4 : ℕ) : ℝ) * Real.log R1 := by norm_num
    rw [Real.exp_sub, Real.exp_log hR2_pos, h4mul, Real.exp_nat_mul, Real.exp_log hR1_pos]
    field_simp [hR14_pos.ne']
  have hdiff : |R2 - R1 ^ 4| = R1 ^ 4 * |Real.exp u - 1| := by
    rw [hu_exp]
    have : R1 ^ 4 * Real.exp u - R1 ^ 4 = R1 ^ 4 * (Real.exp u - 1) := by ring
    rw [this, abs_mul, abs_of_pos hR14_pos]
  have hR14_le : R1 ^ 4 ≤ 16 := by
    have : R1 ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) h1u 4
    linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
  have hexp_bound : |Real.exp u - 1| ≤ Real.exp η - 1 := by
    rw [abs_le] at hlog ⊢
    constructor
    · have h1' : Real.exp (-η) ≤ Real.exp u := Real.exp_le_exp.2 hlog.1
      have h2' : Real.exp (-η) * (Real.exp η - 1) ≤ 1 * (Real.exp η - 1) := by
        apply mul_le_mul_of_nonneg_right
        · rw [Real.exp_neg]
          exact inv_le_one_of_one_le₀ (Real.one_le_exp hη)
        · linarith [Real.one_le_exp hη]
      have h3' : Real.exp (-η) * (Real.exp η - 1) = 1 - Real.exp (-η) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith
    · linarith [Real.exp_le_exp.2 hlog.2]
  rw [hdiff]
  calc R1 ^ 4 * |Real.exp u - 1|
      ≤ 16 * |Real.exp u - 1| := mul_le_mul_of_nonneg_right hR14_le (abs_nonneg _)
    _ ≤ 16 * (Real.exp η - 1) := mul_le_mul_of_nonneg_left hexp_bound (by norm_num)

/-! ### Section 4.4: Binomial filter basic bounds and Hoeffding tails -/

theorem binom_filter_basic_bounds_proof (D j0 : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binomFilter D j0 x ∧
    binomFilter D j0 x ≤ 1 ∧
    (∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * (2 : ℝ) ^ (D - j)) ≤ (3 : ℝ) ^ D := by
  have h1mx : 0 ≤ 1 - x := by linarith
  have hterm_nn : ∀ j : ℕ, 0 ≤ binomTerm D j x := fun j =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)) (pow_nonneg h1mx _)
  have hsub : Finset.Icc j0 D ⊆ Finset.range (D + 1) := by
    intro j hj
    simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun j _ => hterm_nn j)
  · calc binomFilter D j0 x
        ≤ ∑ j ∈ Finset.range (D + 1), binomTerm D j x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hterm_nn j)
      _ = ∑ j ∈ Finset.range (D + 1), x ^ j * (1 - x) ^ (D - j) * (Nat.choose D j : ℝ) := by
          apply Finset.sum_congr rfl; intro j _; unfold binomTerm; ring
      _ = (x + (1 - x)) ^ D := (add_pow x (1 - x) D).symm
      _ = 1 := by simp
  · calc ∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * (2 : ℝ) ^ (D - j)
        ≤ ∑ j ∈ Finset.range (D + 1), (Nat.choose D j : ℝ) * (2 : ℝ) ^ (D - j) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
      _ = ∑ j ∈ Finset.range (D + 1), (1 : ℝ) ^ j * (2 : ℝ) ^ (D - j) * (Nat.choose D j : ℝ) := by
          apply Finset.sum_congr rfl; intro j _; ring
      _ = (1 + (2 : ℝ)) ^ D := (add_pow (1 : ℝ) 2 D).symm
      _ = (3 : ℝ) ^ D := by norm_num

/-- Hoeffding's lemma for a Bernoulli(p) variable: `1 - p + p e^θ ≤ exp(θ p + θ² / 8)`. -/
private lemma bernoulli_hoeffding_mgf (p θ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - p + p * Real.exp θ ≤ Real.exp (θ * p + θ ^ 2 / 8) := by
  by_cases hpz : p = 0
  · subst hpz
    simp only [sub_zero, zero_mul, add_zero, mul_zero, zero_add]
    exact Real.one_le_exp (by positivity)
  by_cases hpo : p = 1
  · subst hpo
    simp only [sub_self, zero_add, one_mul, mul_one]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
  have h1mp_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 hpo]
  have hM_pos : ∀ t : ℝ, 0 < 1 - p + p * Real.exp t := fun t => by positivity
  let g : ℝ → ℝ := fun t => Real.log (1 - p + p * Real.exp t) - t * p - t ^ 2 / 8
  let g' : ℝ → ℝ := fun t => (p * Real.exp t) / (1 - p + p * Real.exp t) - p - t / 4
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s => 1 - p + p * Real.exp s) (p * Real.exp t) t := by
      have := (Real.hasDerivAt_exp t).const_mul p
      simpa using this.const_add (1 - p)
    have h2 : HasDerivAt (fun s => Real.log (1 - p + p * Real.exp s))
        ((p * Real.exp t) / (1 - p + p * Real.exp t)) t := h1.log (hM_pos t).ne'
    have h3 : HasDerivAt (fun s => s * p) p t := by simpa using (hasDerivAt_id t).mul_const p
    have h4 : HasDerivAt (fun s => s ^ 2 / 8) (t / 4) t := by
      have := (hasDerivAt_pow 2 t).div_const 8
      convert this using 1; ring
    exact (h2.sub h3).sub h4
  have hg'_deriv : ∀ t : ℝ,
      HasDerivAt g' ((p * Real.exp t / (1 - p + p * Real.exp t)) *
        (1 - p * Real.exp t / (1 - p + p * Real.exp t)) - 1 / 4) t := by
    intro t
    have hnum : HasDerivAt (fun s => p * Real.exp s) (p * Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_mul p
    have hden : HasDerivAt (fun s => 1 - p + p * Real.exp s) (p * Real.exp t) t := by
      simpa using hnum.const_add (1 - p)
    have hq : HasDerivAt (fun s => p * Real.exp s / (1 - p + p * Real.exp s))
        (((p * Real.exp t) * (1 - p + p * Real.exp t) - (p * Real.exp t) * (p * Real.exp t)) /
          (1 - p + p * Real.exp t) ^ 2) t := hnum.div hden (hM_pos t).ne'
    have hq' : HasDerivAt (fun s => p * Real.exp s / (1 - p + p * Real.exp s))
        ((p * Real.exp t / (1 - p + p * Real.exp t)) *
          (1 - p * Real.exp t / (1 - p + p * Real.exp t))) t := by
      convert hq using 1
      have hne := (hM_pos t).ne'
      field_simp [hne]
    have hlin : HasDerivAt (fun s : ℝ => p) 0 t := hasDerivAt_const t p
    have h4 : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) t := by
      simpa using (hasDerivAt_id t).div_const 4
    convert (hq'.sub hlin).sub h4 using 1; ring
  have hg'_anti : Antitone g' := by
    apply antitone_of_deriv_nonpos (fun t => (hg'_deriv t).differentiableAt)
    intro t
    rw [(hg'_deriv t).deriv]
    set q := p * Real.exp t / (1 - p + p * Real.exp t)
    nlinarith [sq_nonneg (q - 1 / 2)]
  have hg'0 : g' 0 = 0 := by dsimp [g']; simp
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  have hg_le : g θ ≤ 0 := by
    rcases le_total 0 θ with hθ | hθ
    · have hanti : AntitoneOn g (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
        · exact (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
        · intro t ht
          rw [(hg_deriv t).deriv]
          have h0t : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          calc g' t ≤ g' 0 := hg'_anti h0t
            _ = 0 := hg'0
      calc g θ ≤ g 0 := hanti (Set.mem_Ici.2 le_rfl) hθ hθ
        _ = 0 := hg0
    · have hmono : MonotoneOn g (Set.Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
        · exact (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
        · exact (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
        · intro t ht
          rw [(hg_deriv t).deriv]
          have ht0 : t ≤ 0 := le_of_lt (by simpa [interior_Iic] using ht)
          calc (0 : ℝ) = g' 0 := hg'0.symm
            _ ≤ g' t := hg'_anti ht0
      calc g θ ≤ g 0 := hmono hθ (Set.mem_Iic.2 le_rfl) hθ
        _ = 0 := hg0
  have hlog_le : Real.log (1 - p + p * Real.exp θ) ≤ θ * p + θ ^ 2 / 8 := by
    dsimp [g] at hg_le; linarith
  calc 1 - p + p * Real.exp θ
      = Real.exp (Real.log (1 - p + p * Real.exp θ)) := (Real.exp_log (hM_pos θ)).symm
    _ ≤ Real.exp (θ * p + θ ^ 2 / 8) := Real.exp_le_exp.2 hlog_le

/-- Hoeffding upper tail for `binomFilter n k x` when `0 < n` and `n * x ≤ k`. -/
private lemma binom_hoeffding_upper (n k : ℕ) (x : ℝ)
    (hn : 0 < n) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hk : (n : ℝ) * x ≤ (k : ℝ)) :
    binomFilter n k x ≤ Real.exp (-2 * ((k : ℝ) - (n : ℝ) * x) ^ 2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set θ : ℝ := 4 * ((k : ℝ) - (n : ℝ) * x) / (n : ℝ)
  have hθ_nn : 0 ≤ θ := div_nonneg (mul_nonneg (by norm_num) (by linarith)) hn_pos.le
  have hsub : Finset.Icc k n ⊆ Finset.range (n + 1) := by
    intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
  have h1mx : 0 ≤ 1 - x := by linarith
  have hmarkov : binomFilter n k x ≤
      Real.exp (-θ * (k : ℝ)) * (1 - x + x * Real.exp θ) ^ n := by
    have hstep1 : binomFilter n k x ≤
        ∑ j ∈ Finset.Icc k n, Real.exp (θ * ((j : ℝ) - (k : ℝ))) * binomTerm n j x := by
      apply Finset.sum_le_sum
      intro j hj
      have hkj : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 (Finset.mem_Icc.1 hj).1
      have hge1 : 1 ≤ Real.exp (θ * ((j : ℝ) - (k : ℝ))) :=
        Real.one_le_exp (mul_nonneg hθ_nn (by linarith))
      have htnn : 0 ≤ binomTerm n j x :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)) (pow_nonneg h1mx _)
      simpa using mul_le_mul_of_nonneg_right hge1 htnn
    have hstep2 : (∑ j ∈ Finset.Icc k n, Real.exp (θ * ((j : ℝ) - (k : ℝ))) * binomTerm n j x) ≤
        ∑ j ∈ Finset.range (n + 1), Real.exp (θ * ((j : ℝ) - (k : ℝ))) * binomTerm n j x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro j _ _
      have htnn : 0 ≤ binomTerm n j x :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)) (pow_nonneg h1mx _)
      exact mul_nonneg (Real.exp_nonneg _) htnn
    have hstep3 : (∑ j ∈ Finset.range (n + 1), Real.exp (θ * ((j : ℝ) - (k : ℝ))) * binomTerm n j x) =
        Real.exp (-θ * (k : ℝ)) * (1 - x + x * Real.exp θ) ^ n := by
      have hbinom : (1 - x + x * Real.exp θ) ^ n =
          ∑ j ∈ Finset.range (n + 1), (x * Real.exp θ) ^ j * (1 - x) ^ (n - j) * (Nat.choose n j : ℝ) := by
        rw [add_comm (1 - x) (x * Real.exp θ), add_pow]
      rw [hbinom, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold binomTerm
      rw [mul_pow, ← Real.exp_nat_mul]
      have hexp_eq : Real.exp (θ * ((j : ℝ) - (k : ℝ))) =
          Real.exp (-θ * (k : ℝ)) * Real.exp ((j : ℝ) * θ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq]; ring
    linarith
  have hmgf : (1 - x + x * Real.exp θ) ^ n ≤ Real.exp ((n : ℝ) * (θ * x + θ ^ 2 / 8)) := by
    have hbase : 0 ≤ 1 - x + x * Real.exp θ := by positivity
    calc (1 - x + x * Real.exp θ) ^ n
        ≤ (Real.exp (θ * x + θ ^ 2 / 8)) ^ n :=
          pow_le_pow_left₀ hbase (bernoulli_hoeffding_mgf x θ hx0 hx1) n
      _ = Real.exp ((n : ℝ) * (θ * x + θ ^ 2 / 8)) := (Real.exp_nat_mul _ n).symm
  calc binomFilter n k x
      ≤ Real.exp (-θ * (k : ℝ)) * Real.exp ((n : ℝ) * (θ * x + θ ^ 2 / 8)) :=
        le_trans hmarkov (mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _))
    _ = Real.exp (-θ * (k : ℝ) + (n : ℝ) * (θ * x + θ ^ 2 / 8)) := (Real.exp_add _ _).symm
    _ = Real.exp (-2 * ((k : ℝ) - (n : ℝ) * x) ^ 2 / (n : ℝ)) := by
        congr 1; dsimp [θ]; field_simp [hn_pos.ne']; ring

theorem binom_filter_hoeffding_tails_proof (D j0 l : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (0 < D → (j0 : ℝ) ≤ (D : ℝ) * x →
      1 - binomFilter D j0 x ≤ Real.exp (-2 * ((D : ℝ) * x - (j0 : ℝ)) ^ 2 / (D : ℝ))) ∧
    (l < D → l ≤ j0 → j0 ≤ D → ((D - l : ℕ) : ℝ) * x ≤ ((j0 - l : ℕ) : ℝ) →
      binomFilter D j0 x ≤
        (Nat.choose D l : ℝ) * x ^ l *
          Real.exp (-2 * (((j0 - l : ℕ) : ℝ) - ((D - l : ℕ) : ℝ) * x) ^ 2 / ((D - l : ℕ) : ℝ))) := by
  have h1mx : 0 ≤ 1 - x := by linarith
  constructor
  · intro hD hj0
    have hj0_le_D : j0 ≤ D := by
      have : (j0 : ℝ) ≤ (D : ℝ) := le_trans hj0 (mul_le_of_le_one_right (Nat.cast_nonneg D) hx1)
      exact_mod_cast this
    have htotal : (∑ j ∈ Finset.range (D + 1), binomTerm D j x) = 1 := by
      have h : (∑ j ∈ Finset.range (D + 1), x ^ j * (1 - x) ^ (D - j) * (Nat.choose D j : ℝ)) = 1 := by
        rw [← add_pow x (1 - x) D, add_sub_cancel, one_pow]
      rw [← h]
      apply Finset.sum_congr rfl; intro j _; unfold binomTerm; ring
    have hcompl : 1 - binomFilter D j0 x = ∑ j ∈ Finset.range j0, binomTerm D j x := by
      rw [← htotal]
      unfold binomFilter
      have hdisj : Disjoint (Finset.range j0) (Finset.Icc j0 D) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2; omega
      have hunion : Finset.range j0 ∪ Finset.Icc j0 D = Finset.range (D + 1) := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
      rw [← hunion, Finset.sum_union hdisj]; ring
    have hrev : (∑ j ∈ Finset.range j0, binomTerm D j x) ≤ binomFilter D (D - j0) (1 - x) := by
      unfold binomFilter
      have hinj : ∀ j ∈ Finset.range j0, D - j ∈ Finset.Icc (D - j0) D := by
        intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
      have hsum_eq : (∑ j ∈ Finset.range j0, binomTerm D j x) =
          ∑ j ∈ Finset.range j0, binomTerm D (D - j) (1 - x) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjD : j ≤ D := by
          simp only [Finset.mem_range] at hj; omega
        unfold binomTerm
        rw [Nat.choose_symm hjD, Nat.sub_sub_self hjD, sub_sub_cancel]
        ring
      rw [hsum_eq]
      have hbij : (∑ j ∈ Finset.range j0, binomTerm D (D - j) (1 - x)) =
          ∑ k ∈ (Finset.range j0).image (fun j => D - j), binomTerm D k (1 - x) := by
        symm
        apply Finset.sum_image
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab
        omega
      rw [hbij]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rcases Finset.mem_image.1 hk with ⟨j, hj, rfl⟩
        exact hinj j hj
      · intro k _ _
        unfold binomTerm
        have : 0 ≤ 1 - (1 - x) := by linarith
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h1mx _)) (pow_nonneg this _)
    have htail := binom_hoeffding_upper D (D - j0) (1 - x) hD h1mx (by linarith) (by
      rw [Nat.cast_sub hj0_le_D]; linarith)
    have hdiff_eq : ((D - j0 : ℕ) : ℝ) - (D : ℝ) * (1 - x) = (D : ℝ) * x - (j0 : ℝ) := by
      rw [Nat.cast_sub hj0_le_D]; ring
    rw [hdiff_eq] at htail
    linarith
  · intro hlD hlj0 hj0D hmean
    have hunion : binomFilter D j0 x ≤
        (Nat.choose D l : ℝ) * x ^ l * binomFilter (D - l) (j0 - l) x := by
      unfold binomFilter
      rw [Finset.mul_sum]
      have hbij : (∑ j ∈ Finset.Icc j0 D, binomTerm D j x) =
          ∑ k ∈ Finset.Icc (j0 - l) (D - l), binomTerm D (k + l) x := by
        apply Finset.sum_nbij (fun j => j - l)
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          refine ⟨k + l, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_Icc]; omega
          · dsimp only; omega
        · intro j hj
          simp only [Finset.mem_Icc] at hj
          have hadd : j - l + l = j := Nat.sub_add_cancel (le_trans hlj0 hj.1)
          rw [hadd]
      rw [hbij]
      apply Finset.sum_le_sum
      intro k hk
      simp only [Finset.mem_Icc] at hk
      unfold binomTerm
      have hkl : l ≤ k + l := Nat.le_add_left l k
      have hchoose_le : Nat.choose D (k + l) ≤ Nat.choose D l * Nat.choose (D - l) k := by
        have hmul := Nat.choose_mul (n := D) hkl
        have hpos : 1 ≤ Nat.choose (k + l) l := Nat.choose_pos hkl
        have hsub_eq : k + l - l = k := Nat.add_sub_cancel k l
        rw [hsub_eq] at hmul
        calc Nat.choose D (k + l)
            ≤ Nat.choose D (k + l) * Nat.choose (k + l) l := Nat.le_mul_of_pos_right _ hpos
          _ = Nat.choose D l * Nat.choose (D - l) k := by
              rw [hmul, mul_comm]
      have hsubD : D - (k + l) = D - l - k := by omega
      rw [hsubD, pow_add]
      have hch_r : (Nat.choose D (k + l) : ℝ) ≤ (Nat.choose D l : ℝ) * (Nat.choose (D - l) k : ℝ) := by
        exact_mod_cast hchoose_le
      have hfac_nn : 0 ≤ x ^ k * x ^ l * (1 - x) ^ (D - l - k) :=
        mul_nonneg (mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hx0 _)) (pow_nonneg h1mx _)
      calc (Nat.choose D (k + l) : ℝ) * (x ^ k * x ^ l) * (1 - x) ^ (D - l - k)
          = (Nat.choose D (k + l) : ℝ) * (x ^ k * x ^ l * (1 - x) ^ (D - l - k)) := by ring
        _ ≤ ((Nat.choose D l : ℝ) * (Nat.choose (D - l) k : ℝ)) *
              (x ^ k * x ^ l * (1 - x) ^ (D - l - k)) :=
            mul_le_mul_of_nonneg_right hch_r hfac_nn
        _ = (Nat.choose D l : ℝ) * x ^ l *
              ((Nat.choose (D - l) k : ℝ) * x ^ k * (1 - x) ^ (D - l - k)) := by ring
    have htail := binom_hoeffding_upper (D - l) (j0 - l) x (by omega) hx0 hx1 hmean
    calc binomFilter D j0 x
        ≤ (Nat.choose D l : ℝ) * x ^ l * binomFilter (D - l) (j0 - l) x := hunion
      _ ≤ (Nat.choose D l : ℝ) * x ^ l *
            Real.exp (-2 * (((j0 - l : ℕ) : ℝ) - ((D - l : ℕ) : ℝ) * x) ^ 2 / ((D - l : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))

/-! ### Section 4.4: Quadruple nonvacuum counting & dyadic count iteration -/

theorem quadruple_nonvacuum_count_proof {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM)
    (γ z : ℝ) (_hγ : 0 < γ) (hz : z < 2 * γ) (hgap : S.HasGapAtLeast γ) :
    letI := Classical.decPred (fun q : Fin M × Fin M × Fin M × Fin M =>
      S.E q.1 + S.E q.2.1 + S.E q.2.2.1 + S.E q.2.2.2 ≤ z)
    (Finset.univ.filter (fun q : Fin M × Fin M × Fin M × Fin M =>
      S.E q.1 + S.E q.2.1 + S.E q.2.2.1 + S.E q.2.2.2 ≤ z)).card ≤ 4 * S.eigCount z := by
  classical
  let z0 : Fin M := ⟨0, hM⟩
  have hE_nn : ∀ i : Fin M, 0 ≤ S.E i := fun i => by
    by_cases h : i = z0
    · rw [h]; exact le_of_eq S.vacuum.symm
    · exact (S.pos_excited i h).le
  let A : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => S.E i ≤ z)
  let s1 := A.image (fun i => (i, z0, z0, z0))
  let s2 := A.image (fun i => (z0, i, z0, z0))
  let s3 := A.image (fun i => (z0, z0, i, z0))
  let s4 := A.image (fun i => (z0, z0, z0, i))
  have hsub : Finset.univ.filter (fun q : Fin M × Fin M × Fin M × Fin M =>
      S.E q.1 + S.E q.2.1 + S.E q.2.2.1 + S.E q.2.2.2 ≤ z) ⊆ ((s1 ∪ s2) ∪ s3) ∪ s4 := by
    intro ⟨a, b, c, d⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hle : ∀ i : Fin M, i ≠ z0 → γ ≤ S.E i := hgap
    by_cases ha : a = z0
    · by_cases hb : b = z0
      · by_cases hc : c = z0
        · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨d, ?_, by simp [ha, hb, hc]⟩)
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ha, hb, hc, S.vacuum] at hq; linarith
        · have hd : d = z0 := by
            by_contra hd
            have := hle c hc; have := hle d hd
            have := hE_nn a; have := hE_nn b; linarith
          refine Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨c, ?_, by simp [ha, hb, hd]⟩))
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ha, hb, hd, S.vacuum] at hq; linarith
      · have hc : c = z0 := by
          by_contra hc
          have := hle b hb; have := hle c hc
          have := hE_nn a; have := hE_nn d; linarith
        have hd : d = z0 := by
          by_contra hd
          have := hle b hb; have := hle d hd
          have := hE_nn a; have := hE_nn c; linarith
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨b, ?_, by simp [ha, hc, hd]⟩)))
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ha, hc, hd, S.vacuum] at hq; linarith
    · have hb : b = z0 := by
        by_contra hb
        have := hle a ha; have := hle b hb
        have := hE_nn c; have := hE_nn d; linarith
      have hc : c = z0 := by
        by_contra hc
        have := hle a ha; have := hle c hc
        have := hE_nn b; have := hE_nn d; linarith
      have hd : d = z0 := by
        by_contra hd
        have := hle a ha; have := hle d hd
        have := hE_nn b; have := hE_nn c; linarith
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨a, ?_, by simp [hb, hc, hd]⟩)))
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hb, hc, hd, S.vacuum] at hq; linarith
  have hcardA : A.card = S.eigCount z := by
    unfold TransferSpectrum.eigCount
    rfl
  calc (Finset.univ.filter (fun q : Fin M × Fin M × Fin M × Fin M =>
          S.E q.1 + S.E q.2.1 + S.E q.2.2.1 + S.E q.2.2.2 ≤ z)).card
      ≤ (((s1 ∪ s2) ∪ s3) ∪ s4).card := Finset.card_le_card hsub
    _ ≤ ((s1 ∪ s2) ∪ s3).card + s4.card := Finset.card_union_le _ _
    _ ≤ (s1 ∪ s2).card + s3.card + s4.card := by linarith [Finset.card_union_le (s1 ∪ s2) s3]
    _ ≤ s1.card + s2.card + s3.card + s4.card := by linarith [Finset.card_union_le s1 s2]
    _ ≤ A.card + A.card + A.card + A.card := by
        linarith [Finset.card_image_le (f := fun i => (i, z0, z0, z0)) (s := A),
                  Finset.card_image_le (f := fun i => (z0, i, z0, z0)) (s := A),
                  Finset.card_image_le (f := fun i => (z0, z0, i, z0)) (s := A),
                  Finset.card_image_le (f := fun i => (z0, z0, z0, i)) (s := A)]
    _ = 4 * S.eigCount z := by omega

theorem dyadic_count_iteration_proof (N : ℕ → ℝ → ℝ) (b ε : ℕ → ℝ) (y y1 E_tot : ℝ)
    (hN_nonneg : ∀ k z, 0 ≤ N k z)
    (hN_mono : ∀ k z1 z2, z1 ≤ z2 → N k z1 ≤ N k z2)
    (hb_nonneg : ∀ k, 0 ≤ b k)
    (hε_nonneg : ∀ k, 0 ≤ ε k)
    (hb_sum : ∀ j : ℕ, (∑ k ∈ Finset.range j, b k) ≤ y1 - y)
    (hε_sum : ∀ j : ℕ, (∑ k ∈ Finset.range j, ε k) ≤ E_tot)
    (hstep : ∀ k : ℕ, ∀ z : ℝ, y ≤ z → z + b k ≤ y1 →
      N (k + 1) z ≤ 4 * (1 + ε k) * N k (z + b k)) :
    ∀ j : ℕ, N j y ≤ (4 : ℝ) ^ j * Real.exp E_tot * N 0 y1 := by
  have hind : ∀ k : ℕ, ∀ z : ℝ, y ≤ z → z + (∑ i ∈ Finset.range k, b i) ≤ y1 →
      N k z ≤ (4 : ℝ) ^ k * (∏ i ∈ Finset.range k, (1 + ε i)) *
        N 0 (z + ∑ i ∈ Finset.range k, b i) := by
    intro k
    induction k with
    | zero =>
      intro z _ _
      simp
    | succ k ih =>
      intro z hz hsum
      have hsum_split : ∑ i ∈ Finset.range (k + 1), b i = (∑ i ∈ Finset.range k, b i) + b k :=
        Finset.sum_range_succ b k
      have hb_sum_nn : 0 ≤ ∑ i ∈ Finset.range k, b i :=
        Finset.sum_nonneg (fun i _ => hb_nonneg i)
      have hz_bk : z + b k ≤ y1 := by linarith
      have h1 := hstep k z hz hz_bk
      have h2 := ih (z + b k) (by linarith [hb_nonneg k]) (by linarith)
      have hfac_nn : 0 ≤ 4 * (1 + ε k) := by linarith [hε_nonneg k]
      calc N (k + 1) z
          ≤ 4 * (1 + ε k) * N k (z + b k) := h1
        _ ≤ 4 * (1 + ε k) * ((4 : ℝ) ^ k * (∏ i ∈ Finset.range k, (1 + ε i)) *
              N 0 (z + b k + ∑ i ∈ Finset.range k, b i)) :=
            mul_le_mul_of_nonneg_left h2 hfac_nn
        _ = (4 : ℝ) ^ (k + 1) * (∏ i ∈ Finset.range (k + 1), (1 + ε i)) *
              N 0 (z + ∑ i ∈ Finset.range (k + 1), b i) := by
            rw [pow_succ, Finset.prod_range_succ, hsum_split]
            have harg : z + b k + ∑ i ∈ Finset.range k, b i =
                z + ((∑ i ∈ Finset.range k, b i) + b k) := by ring
            rw [harg]; ring
  intro j
  have h1 := hind j y le_rfl (by linarith [hb_sum j])
  have hprod_exp : ∀ k : ℕ, (∏ i ∈ Finset.range k, (1 + ε i)) ≤ Real.exp (∑ i ∈ Finset.range k, ε i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
      have h1_nn : 0 ≤ ∏ i ∈ Finset.range k, (1 + ε i) :=
        Finset.prod_nonneg (fun i _ => by linarith [hε_nonneg i])
      exact mul_le_mul ih (by linarith [Real.add_one_le_exp (ε k)]) (by linarith [hε_nonneg k]) (Real.exp_nonneg _)
  have hprod : (∏ i ∈ Finset.range j, (1 + ε i)) ≤ Real.exp E_tot :=
    le_trans (hprod_exp j) (Real.exp_le_exp.2 (hε_sum j))
  have hmono0 : N 0 (y + ∑ i ∈ Finset.range j, b i) ≤ N 0 y1 :=
    hN_mono 0 _ _ (by linarith [hb_sum j])
  calc N j y
      ≤ (4 : ℝ) ^ j * (∏ i ∈ Finset.range j, (1 + ε i)) * N 0 (y + ∑ i ∈ Finset.range j, b i) := h1
    _ ≤ (4 : ℝ) ^ j * Real.exp E_tot * N 0 (y + ∑ i ∈ Finset.range j, b i) := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hprod (by positivity)
        · exact hN_nonneg 0 _
    _ ≤ (4 : ℝ) ^ j * Real.exp E_tot * N 0 y1 :=
        mul_le_mul_of_nonneg_left hmono0 (mul_nonneg (pow_nonneg (by norm_num) j) (Real.exp_nonneg E_tot))

end IsingStableParticles
