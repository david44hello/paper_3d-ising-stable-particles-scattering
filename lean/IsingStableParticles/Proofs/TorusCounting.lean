-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Proofs.TorusCountingCore
public import IsingStableParticles.Proofs.TorusTransfer

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

@[expose] public section

namespace IsingStableParticles

open scoped BigOperators

/-! ### Elementary exponential-dominates-polynomial and Bernoulli helpers -/

private lemma pow_le_factorial_mul_exp (k : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    u ^ k ≤ (Nat.factorial k : ℝ) * Real.exp u := by
  have h := Real.pow_div_factorial_le_exp u hu k
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  exact (div_le_iff₀ hfac).1 h |>.trans_eq (mul_comm _ _)

private lemma exists_pow_gt' {r : ℝ} (hr : 1 < r) (a : ℝ) : ∃ N : ℕ, a < r ^ N := by
  set d : ℝ := r - 1
  have hd : 0 < d := by dsimp [d]; linarith
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * d ≤ r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have h1 : (1 + (n : ℝ) * d) * (1 + d) ≤ r ^ n * r := by
        have hr_eq : 1 + d = r := by dsimp [d]; ring
        rw [hr_eq]
        exact mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 1 + ((n + 1 : ℕ) : ℝ) * d ≤ (1 + (n : ℝ) * d) * (1 + d) := by
        push_cast
        have hnd2 : 0 ≤ (n : ℝ) * d ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg d)
        linarith [show (1 + (n : ℝ) * d) * (1 + d) = 1 + ((n : ℝ) + 1) * d + (n : ℝ) * d ^ 2 by ring]
      linarith
  let N : ℕ := Nat.ceil (max 0 a / d) + 1
  refine ⟨N, ?_⟩
  have hN1 : max 0 a / d < (N : ℝ) := by
    have h1 := Nat.le_ceil (max 0 a / d)
    have h2 : (Nat.ceil (max 0 a / d) : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_succ_self _)
    linarith
  have hN2 : max 0 a < (N : ℝ) * d := (div_lt_iff₀ hd).1 hN1
  have hN3 := hbern N
  linarith [le_max_right (0 : ℝ) a]

private lemma torusConfig_card_ge_two {reg : Regime} (seq : RegimeSequence reg) (k w1 w2 : ℕ)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) :
    letI := prod_neZero_of_pos seq k w1 hw1
    letI := prod_neZero_of_pos seq k w2 hw2
    2 ≤ Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))) := by
  let _ := prod_neZero_of_pos seq k w1 hw1
  let _ := prod_neZero_of_pos seq k w2 hw2
  rw [Fintype.card_fun, Fintype.card_bool]
  have hpos : 1 ≤ Fintype.card (TorusRow w1 w2 (seq.R k)) := Fintype.card_pos
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ Fintype.card (TorusRow w1 w2 (seq.R k)) := Nat.pow_le_pow_right (by norm_num) hpos

private lemma eigCount_pos_of_nonneg {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (z : ℝ) (hz : 0 ≤ z) :
    1 ≤ S.eigCount z := by
  classical
  unfold TransferSpectrum.eigCount
  refine Finset.card_pos.2 ⟨⟨0, hM⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, S.vacuum]
  exact hz

private lemma eigCount_le_traceAt_mul_exp {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (t y : ℝ) (ht : 0 ≤ t) :
    (S.eigCount y : ℝ) ≤ S.traceAt t * Real.exp (t * y) := by
  classical
  let F := Finset.univ.filter (fun i : Fin M => S.E i ≤ y)
  have hmarkov : (F.card : ℝ) * Real.exp (-t * y) ≤ S.traceAt t := by
    have h1 : (F.card : ℝ) * Real.exp (-t * y) = ∑ _i ∈ F, Real.exp (-t * y) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    calc ∑ _i ∈ F, Real.exp (-t * y)
        ≤ ∑ i ∈ F, Real.exp (-t * S.E i) := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Real.exp_le_exp.2 (by nlinarith)
      _ ≤ S.traceAt t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Real.exp_nonneg _)
  have hcard : (S.eigCount y : ℝ) = (F.card : ℝ) := rfl
  rw [hcard]
  have hmul := mul_le_mul_of_nonneg_right hmarkov (Real.exp_nonneg (t * y))
  have hsimp : (F.card : ℝ) * Real.exp (-t * y) * Real.exp (t * y) = (F.card : ℝ) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  linarith

/-! ### Lemma 4.2: Cylinder and periodic-cube comparison against bulk -/

theorem cylinder_bulk_comparison_proof {reg : Regime} {seq : RegimeSequence reg}
    (S : CylinderBulkCompareSystem reg seq) :
    ∃ C c : ℝ, ∃ k0 w0 : ℕ, 0 < C ∧ 0 < c ∧
      ∀ k w : ℕ, k0 ≤ k → w0 ≤ w → ∀ G : S.Obs, S.AdmissibleSpan w G →
        |S.expCyl k w G - S.expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * S.normInf G ∧
        |S.expCube k w G - S.expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * S.normInf G := by
  let c : ℝ := S.ν / 80
  have hc : 0 < c := by dsimp [c]; linarith [S.hν]
  let C : ℝ := S.C_patch * (120 / c ^ 5)
  have hC : 0 < C := mul_pos S.C_patch_pos (div_pos (by norm_num) (pow_pos hc 5))
  refine ⟨C, c, S.k0, S.w0, hC, hc, ?_⟩
  intro k w hk hw G hG
  have hkey : S.C_patch * (w : ℝ) ^ 5 * Real.exp (-S.ν * (w : ℝ) / 40) ≤
      C * Real.exp (-c * (w : ℝ)) := by
    have hcw : 0 ≤ c * (w : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg w)
    have hpow := pow_le_factorial_mul_exp 5 (c * (w : ℝ)) hcw
    have hfac5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hfac5, mul_pow] at hpow
    have hw5 : (w : ℝ) ^ 5 * Real.exp (-c * (w : ℝ)) ≤ 120 / c ^ 5 := by
      have hc5 : 0 < c ^ 5 := pow_pos hc 5
      rw [le_div_iff₀ hc5, mul_comm ((w : ℝ) ^ 5 * Real.exp (-c * (w : ℝ))) (c ^ 5)]
      have hmul : c ^ 5 * ((w : ℝ) ^ 5 * Real.exp (-c * (w : ℝ))) =
          (c ^ 5 * (w : ℝ) ^ 5) * Real.exp (-c * (w : ℝ)) := by ring
      rw [hmul]
      have hexp1 : Real.exp (c * (w : ℝ)) * Real.exp (-c * (w : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      calc (c ^ 5 * (w : ℝ) ^ 5) * Real.exp (-c * (w : ℝ))
          ≤ (120 * Real.exp (c * (w : ℝ))) * Real.exp (-c * (w : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
        _ = 120 * (Real.exp (c * (w : ℝ)) * Real.exp (-c * (w : ℝ))) := by ring
        _ = 120 := by rw [hexp1, mul_one]
    have hexp_split : Real.exp (-S.ν * (w : ℝ) / 40) =
        Real.exp (-c * (w : ℝ)) * Real.exp (-c * (w : ℝ)) := by
      rw [← Real.exp_add]; congr 1; dsimp [c]; ring
    rw [hexp_split]
    calc S.C_patch * (w : ℝ) ^ 5 * (Real.exp (-c * (w : ℝ)) * Real.exp (-c * (w : ℝ)))
        = S.C_patch * ((w : ℝ) ^ 5 * Real.exp (-c * (w : ℝ))) * Real.exp (-c * (w : ℝ)) := by ring
      _ ≤ S.C_patch * (120 / c ^ 5) * Real.exp (-c * (w : ℝ)) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hw5 S.C_patch_pos.le
          · exact Real.exp_nonneg _
  constructor
  · exact le_trans (S.patch_avg_bound_cyl k w hk hw G hG)
      (mul_le_mul_of_nonneg_right hkey (S.normInf_nonneg G))
  · exact le_trans (S.patch_avg_bound_cube k w hk hw G hG)
      (mul_le_mul_of_nonneg_right hkey (S.normInf_nonneg G))

/-! ### Lemma 4.3: Rectangular cylinder trace bound via unweighted diagonal sum of `P^{R_k l_w}` -/

theorem cylinder_trace_bound_proof {reg : Regime} {seq : RegimeSequence reg}
    (T : TorusCountSystem reg seq) :
    ∃ K : ℕ, ∃ c : ℝ, ∃ w0 k0 : ℕ, 1 ≤ K ∧ 0 < c ∧
      ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2), w0 ≤ w → k0 ≤ k →
        let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
        lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
        ∀ t : ℝ, (lw : ℝ) ≤ t →
          0 ≤ (T.spec k w1 w2 hw1 hw2).traceAt t - 1 ∧
          (T.spec k w1 w2 hw1 hw2).traceAt t - 1 ≤ Real.exp (-c * t) := by
  let K : ℕ := Nat.ceil (160 / T.m) + 1
  have hK1 : 1 ≤ K := by omega
  have hKm : 160 / T.m < (K : ℝ) := by
    have h1 := Nat.le_ceil (160 / T.m)
    have h2 : (Nat.ceil (160 / T.m) : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.lt_succ_self _)
    linarith
  have hKm' : 5 ≤ T.m * (K : ℝ) / 32 := by
    have := (div_lt_iff₀ T.hm).1 hKm
    linarith
  let c : ℝ := T.m / 32
  have hc : 0 < c := by dsimp [c]; linarith [T.hm]
  let w0 : ℕ := max (T.w_thresh K) (max 3 (Nat.ceil (2 * T.C_mix) + 1))
  let k0 : ℕ := T.k_thresh K
  refine ⟨K, c, w0, k0, hK1, hc, ?_⟩
  intro w k w1 w2 hw1 hw2 hw hk lw hw1l hw1u hw2l hw2u t ht
  let _ := prod_neZero_of_pos seq k w1 hw1
  let _ := prod_neZero_of_pos seq k w2 hw2
  have hw_th : T.w_thresh K ≤ w := le_trans (le_max_left _ _) hw
  have hw3 : 3 ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw
  have hw_cmix : 2 * T.C_mix ≤ (w : ℝ) := by
    have h1 : Nat.ceil (2 * T.C_mix) + 1 ≤ w :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw
    have h2 : 2 * T.C_mix ≤ (Nat.ceil (2 * T.C_mix) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (2 * T.C_mix) : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 * T.C_mix) ≤ w)
    linarith
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hlogw_pos : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
  have hlw_ge : (K : ℝ) * Real.log (w : ℝ) ≤ (lw : ℝ) := Nat.le_ceil _
  have hlw_pos : (0 : ℝ) < (lw : ℝ) :=
    lt_of_lt_of_le (mul_pos (by exact_mod_cast (by omega : 0 < K)) hlogw_pos) hlw_ge
  have hexp_half : Real.exp (-(c * (lw : ℝ))) ≤ (w : ℝ) ^ (-(5 : ℝ)) := by
    have harg : 5 * Real.log (w : ℝ) ≤ c * (lw : ℝ) := by
      calc 5 * Real.log (w : ℝ)
          ≤ (T.m * (K : ℝ) / 32) * Real.log (w : ℝ) :=
            mul_le_mul_of_nonneg_right hKm' hlogw_pos.le
        _ = c * ((K : ℝ) * Real.log (w : ℝ)) := by dsimp [c]; ring
        _ ≤ c * (lw : ℝ) := mul_le_mul_of_nonneg_left hlw_ge hc.le
    calc Real.exp (-(c * (lw : ℝ)))
        ≤ Real.exp (-(5 * Real.log (w : ℝ))) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (Real.log (w : ℝ) * (-(5 : ℝ))) := by congr 1; ring
      _ = (w : ℝ) ^ (-(5 : ℝ)) := (Real.rpow_def_of_pos hw_pos (-5)).symm
  have hw4_bound : T.C_mix * (w : ℝ) ^ 4 * Real.exp (-(c * (lw : ℝ))) ≤ 1 / 2 := by
    have h1 : (w : ℝ) ^ 4 * (w : ℝ) ^ (-(5 : ℝ)) = ((w : ℝ))⁻¹ := by
      have h4 : (w : ℝ) ^ 4 = (w : ℝ) ^ (4 : ℝ) := by norm_cast
      rw [h4, ← Real.rpow_add hw_pos]
      norm_num
      exact Real.rpow_neg_one (w : ℝ)
    calc T.C_mix * (w : ℝ) ^ 4 * Real.exp (-(c * (lw : ℝ)))
        ≤ T.C_mix * (w : ℝ) ^ 4 * (w : ℝ) ^ (-(5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_half (mul_nonneg T.C_mix_pos.le (pow_nonneg hw_pos.le 4))
      _ = T.C_mix * ((w : ℝ) ^ 4 * (w : ℝ) ^ (-(5 : ℝ))) := by ring
      _ = T.C_mix * ((w : ℝ))⁻¹ := by rw [h1]
      _ = T.C_mix / (w : ℝ) := div_eq_mul_inv _ _
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hw_pos (by norm_num)]; linarith
  have hexp_split : Real.exp (-(T.m / 2) * (lw : ℝ) / 8) =
      Real.exp (-(c * (lw : ℝ))) * Real.exp (-(c * (lw : ℝ))) := by
    rw [← Real.exp_add]; congr 1; dsimp [c]; ring
  have hsmall : T.C_mix * (w : ℝ) ^ 4 * Real.exp (-(T.m / 2) * (lw : ℝ) / 8) ≤ 1 / 2 := by
    rw [hexp_split]
    have hle1 : Real.exp (-(c * (lw : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc T.C_mix * (w : ℝ) ^ 4 * (Real.exp (-(c * (lw : ℝ))) * Real.exp (-(c * (lw : ℝ))))
        = (T.C_mix * (w : ℝ) ^ 4 * Real.exp (-(c * (lw : ℝ)))) * Real.exp (-(c * (lw : ℝ))) := by ring
      _ ≤ (1 / 2) * 1 := mul_le_mul hw4_bound hle1 (Real.exp_nonneg _) (by norm_num)
      _ = 1 / 2 := by ring
  -- Sum unweighted diagonal entries of `P^{R_k l_w}` using `concrete_markov_trace_eq` and `∑ π = 1`!
  have htr_at_lw : (T.spec k w1 w2 hw1 hw2).traceAt (lw : ℝ) - 1 ≤
      T.C_mix * (w : ℝ) ^ 4 * Real.exp (-(T.m / 2) * (lw : ℝ) / 8) := by
    have hC := T.isConcrete k w1 w2 hw1 hw2
    have hdiag := Proofs.concrete_markov_trace_eq w1 w2 (seq.R k) (seq.R_ge_three k)
      (seq.β k) (seq.h k) (T.spec k w1 w2 hw1 hw2) (T.perron k w1 w2 hw1 hw2)
      (T.perronVec k w1 w2 hw1 hw2) hC lw
    have hπ_sum : (∑ s : SpinConfig (TorusRow w1 w2 (seq.R k)),
        stationaryLawOfPerron (T.perronVec k w1 w2 hw1 hw2) s) = 1 := by
      obtain ⟨v, hv0, hv_orth, _⟩ := hC.exists_eigenbasis
      have h00 := hv_orth ⟨0, torusConfig_card_pos seq k w1 w2 hw1 hw2⟩
        ⟨0, torusConfig_card_pos seq k w1 w2 hw1 hw2⟩
      simp only [ite_true, hv0] at h00
      simpa [stationaryLawOfPerron, sq] using h00
    have hpt := T.markov_ratio_at_lw K hK1 w k w1 w2 hw1 hw2 hw_th hk hw1l hw1u hw2l hw2u hsmall
    have hsum_le : (T.spec k w1 w2 hw1 hw2).traceAt (lw : ℝ) ≤
        1 + T.C_mix * (w : ℝ) ^ 4 * Real.exp (-(T.m / 2) * (lw : ℝ) / 8) := by
      rw [← hdiag]
      calc (∑ s, (markovKernelOfPerron (torusTransferMatrix w1 w2 (seq.R k) (seq.β k) (seq.h k))
            (T.perron k w1 w2 hw1 hw2) (T.perronVec k w1 w2 hw1 hw2) ^ (seq.R k * lw)) s s)
          ≤ ∑ s, (1 + T.C_mix * (w : ℝ) ^ 4 * Real.exp (-(T.m / 2) * (lw : ℝ) / 8)) *
              stationaryLawOfPerron (T.perronVec k w1 w2 hw1 hw2) s :=
            Finset.sum_le_sum fun s _ => hpt s
        _ = (1 + T.C_mix * (w : ℝ) ^ 4 * Real.exp (-(T.m / 2) * (lw : ℝ) / 8)) *
              ∑ s, stationaryLawOfPerron (T.perronVec k w1 w2 hw1 hw2) s :=
            (Finset.mul_sum _ _ _).symm
        _ = 1 + T.C_mix * (w : ℝ) ^ 4 * Real.exp (-(T.m / 2) * (lw : ℝ) / 8) := by
            rw [hπ_sum, mul_one]
    linarith
  have htr_lw : (T.spec k w1 w2 hw1 hw2).traceAt (lw : ℝ) - 1 ≤ Real.exp (-(c * (lw : ℝ))) := by
    rw [hexp_split] at htr_at_lw
    calc (T.spec k w1 w2 hw1 hw2).traceAt (lw : ℝ) - 1
        ≤ (T.C_mix * (w : ℝ) ^ 4 * Real.exp (-(c * (lw : ℝ)))) * Real.exp (-(c * (lw : ℝ))) := by
          linarith
      _ ≤ (1 / 2) * Real.exp (-(c * (lw : ℝ))) :=
          mul_le_mul_of_nonneg_right hw4_bound (Real.exp_nonneg _)
      _ ≤ 1 * Real.exp (-(c * (lw : ℝ))) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
      _ = Real.exp (-(c * (lw : ℝ))) := one_mul _
  have hpow := transfer_trace_power_tail_proof (T.spec k w1 w2 hw1 hw2) (lw : ℝ) t hlw_pos ht
  refine ⟨hpow.1, ?_⟩
  have htr_nn : 0 ≤ (T.spec k w1 w2 hw1 hw2).traceAt (lw : ℝ) - 1 :=
    (transfer_trace_power_tail_proof (T.spec k w1 w2 hw1 hw2) (lw : ℝ) (lw : ℝ) hlw_pos le_rfl).1
  have hratio_nn : 0 ≤ t / (lw : ℝ) := div_nonneg (le_trans hlw_pos.le ht) hlw_pos.le
  calc (T.spec k w1 w2 hw1 hw2).traceAt t - 1
      ≤ ((T.spec k w1 w2 hw1 hw2).traceAt (lw : ℝ) - 1) ^ (t / (lw : ℝ)) := hpow.2
    _ ≤ (Real.exp (-(c * (lw : ℝ)))) ^ (t / (lw : ℝ)) :=
        Real.rpow_le_rpow htr_nn htr_lw hratio_nn
    _ = Real.exp (-(c * (lw : ℝ)) * (t / (lw : ℝ))) := (Real.exp_mul _ _).symm
    _ = Real.exp (-c * t) := by congr 1; field_simp [hlw_pos.ne']

/-! ### Lemma 4.4: Sharp cylinder spectral gap from concrete increasing `ψ` + Bayes patch revelation -/

theorem cylinder_sharp_gap_proof {reg : Regime} {seq : RegimeSequence reg}
    (T : TorusCountSystem reg seq) (γ : ℝ)
    (_hγ0 : 0 < γ) (hγm : γ < T.m) :
    ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
      (T.spec k w w hw hw).HasGapAtLeast γ := by
  let ν : ℝ := (γ + T.m) / 2
  have hν0 : 0 < ν := by dsimp [ν]; linarith
  have hνm : ν < T.m := by dsimp [ν]; linarith
  have hδ : 0 < ν - γ := by dsimp [ν]; linarith
  rcases T.cylinder_patch_revelation_bayes ν hν0 hνm with
    ⟨C_pat, C_ext, k_ν, w_ν, hCpat, hCext, hbayes⟩
  let C_ν : ℝ := 4 * C_pat * C_ext
  have hCν : 0 < C_ν := by dsimp [C_ν]; positivity
  let A : ℝ := C_ν * Real.exp ν
  have hA : 0 < A := mul_pos hCν (Real.exp_pos ν)
  let w_cut : ℕ := max 8 (Nat.ceil (6 * A / ((ν - γ) / 8) ^ 3) + 1)
  refine ⟨k_ν, max w_ν w_cut, ?_⟩
  intro k w hw hk hw_ge
  let _ := prod_neZero_of_pos seq k w hw
  have hw_ν : w_ν ≤ w := le_trans (le_max_left _ _) hw_ge
  have hw_c : w_cut ≤ w := le_trans (le_max_right _ _) hw_ge
  have hw8 : 8 ≤ w := le_trans (le_max_left _ _) hw_c
  have hM2 : 2 ≤ Fintype.card (SpinConfig (TorusRow w w (seq.R k))) :=
    torusConfig_card_ge_two seq k w w hw hw
  set S := T.spec k w w hw hw
  set g := S.firstPositiveEig hM2
  -- Construct concrete nonzero increasing first-excited eigenfunction `ψ` of `P`!
  obtain ⟨ψ, hψ_mono, _, hψ_centered, _, hEabs_pos, hcov_id⟩ :=
    Proofs.torus_increasing_first_excited_eigenfunction_proof w w (seq.R k) hw hw
      (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k) hM2
      S (T.perron k w w hw hw) (T.perronVec k w w hw hw) (T.isConcrete k w w hw hw)
  obtain ⟨N_pat, qPlus, qMinus, hNpat, hq_bd, hcov_le⟩ :=
    hbayes k w hw hk hw_ν ψ hψ_mono hψ_centered
  set π := stationaryLawOfPerron (T.perronVec k w w hw hw)
  set E_abs : ℝ := ∑ s, π s * |ψ s|
  have hterm_bd : ∀ j : Fin N_pat,
      2 * |∑ s', π s' * ψ s' * (qPlus j s' - qMinus j s')| ≤
        4 * C_ext * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) * E_abs := by
    intro j
    have hdiff_bd : ∀ s', |qPlus j s' - qMinus j s'| ≤
        2 * C_ext * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) := by
      intro s'
      have hrew : qPlus j s' - qMinus j s' = (qPlus j s' - 1) - (qMinus j s' - 1) := by ring
      rw [hrew]
      have h1 := (hq_bd j s').1
      have h2 := (hq_bd j s').2
      calc |(qPlus j s' - 1) - (qMinus j s' - 1)|
          ≤ |qPlus j s' - 1| + |qMinus j s' - 1| := abs_sub _ _
        _ ≤ C_ext * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) +
            C_ext * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) := add_le_add h1 h2
        _ = 2 * C_ext * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) := by ring
    have hsum_abs : |∑ s', π s' * ψ s' * (qPlus j s' - qMinus j s')| ≤
        2 * C_ext * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) * E_abs := by
      calc |∑ s', π s' * ψ s' * (qPlus j s' - qMinus j s')|
          ≤ ∑ s', |π s' * ψ s' * (qPlus j s' - qMinus j s')| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s', (2 * C_ext * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1))) * (π s' * |ψ s'|) := by
            refine Finset.sum_le_sum fun s' _ => ?_
            have hπnn : 0 ≤ π s' := sq_nonneg _
            rw [abs_mul, abs_mul, abs_of_nonneg hπnn]
            have hprod_nn : 0 ≤ π s' * |ψ s'| := mul_nonneg hπnn (abs_nonneg _)
            calc π s' * |ψ s'| * |qPlus j s' - qMinus j s'|
                ≤ π s' * |ψ s'| * (2 * C_ext * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1))) :=
                  mul_le_mul_of_nonneg_left (hdiff_bd s') hprod_nn
              _ = (2 * C_ext * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1))) * (π s' * |ψ s'|) :=
                  mul_comm _ _
        _ = 2 * C_ext * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) * E_abs :=
            (Finset.mul_sum _ _ _).symm
    linarith
  have hcov_bound : Real.exp (-g * ((w / 4 : ℕ) : ℝ)) * E_abs ≤
      C_ν * (w : ℝ) ^ 2 * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) * E_abs := by
    rw [← hcov_id (w / 4)]
    calc _ ≤ ∑ j : Fin N_pat, 2 * |∑ s', π s' * ψ s' * (qPlus j s' - qMinus j s')| := hcov_le
      _ ≤ ∑ _j : Fin N_pat, (4 * C_ext * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) * E_abs) :=
          Finset.sum_le_sum fun j _ => hterm_bd j
      _ = (N_pat : ℝ) * (4 * C_ext * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) * E_abs) := by
          simp
      _ ≤ (C_pat * (w : ℝ) ^ 2) * (4 * C_ext * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) * E_abs) :=
          mul_le_mul_of_nonneg_right hNpat (by have := hEabs_pos.le; positivity)
      _ = C_ν * (w : ℝ) ^ 2 * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) * E_abs := by
          dsimp [C_ν]; ring
  have hcancel : Real.exp (-g * ((w / 4 : ℕ) : ℝ)) ≤
      C_ν * (w : ℝ) ^ 2 * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) :=
    le_of_mul_le_mul_right hcov_bound hEabs_pos
  have hgap_ge : γ ≤ g := by
    by_contra hlt
    push Not at hlt
    set l : ℝ := ((w / 4 : ℕ) : ℝ)
    have hl_ge : (w : ℝ) / 8 ≤ l := by
      have hdiv : w ≤ 4 * (w / 4) + 3 := by omega
      have hdiv_r : (w : ℝ) ≤ 4 * ((w / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hdiv
      have hw8_r : (8 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw8
      dsimp [l]; linarith
    have hmul : Real.exp ((ν - g) * l) ≤ A * (w : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hcancel (Real.exp_nonneg (ν * l))
      have hlhs : Real.exp (-g * l) * Real.exp (ν * l) = Real.exp ((ν - g) * l) := by
        rw [← Real.exp_add]; congr 1; ring
      have hrhs : C_ν * (w : ℝ) ^ 2 * Real.exp (-ν * (l - 1)) * Real.exp (ν * l) = A * (w : ℝ) ^ 2 := by
        dsimp [A]
        have : Real.exp (-ν * (l - 1)) * Real.exp (ν * l) = Real.exp ν := by
          rw [← Real.exp_add]; congr 1; ring
        calc C_ν * (w : ℝ) ^ 2 * Real.exp (-ν * (l - 1)) * Real.exp (ν * l)
            = C_ν * (w : ℝ) ^ 2 * (Real.exp (-ν * (l - 1)) * Real.exp (ν * l)) := by ring
          _ = C_ν * (w : ℝ) ^ 2 * Real.exp ν := by rw [this]
          _ = C_ν * Real.exp ν * (w : ℝ) ^ 2 := by ring
      linarith
    have harg_ge : ((ν - γ) / 8) * (w : ℝ) ≤ (ν - g) * l := by
      have h1 : 0 ≤ (w : ℝ) / 8 := by positivity
      calc ((ν - γ) / 8) * (w : ℝ) = (ν - γ) * ((w : ℝ) / 8) := by ring
        _ ≤ (ν - g) * l := mul_le_mul (by linarith) hl_ge h1 (by linarith)
    have hu_nn : 0 ≤ ((ν - γ) / 8) * (w : ℝ) := by positivity
    have hpow := pow_le_factorial_mul_exp 3 (((ν - γ) / 8) * (w : ℝ)) hu_nn
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac3, mul_pow] at hpow
    have hchain : ((ν - γ) / 8) ^ 3 * (w : ℝ) ^ 3 ≤ 6 * A * (w : ℝ) ^ 2 := by
      calc ((ν - γ) / 8) ^ 3 * (w : ℝ) ^ 3
          ≤ 6 * Real.exp (((ν - γ) / 8) * (w : ℝ)) := hpow
        _ ≤ 6 * Real.exp ((ν - g) * l) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 harg_ge) (by norm_num)
        _ ≤ 6 * (A * (w : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = 6 * A * (w : ℝ) ^ 2 := by ring
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hw_gt : 6 * A / ((ν - γ) / 8) ^ 3 < (w : ℝ) := by
      have h1 : Nat.ceil (6 * A / ((ν - γ) / 8) ^ 3) + 1 ≤ w := le_trans (le_max_right _ _) hw_c
      have h2 := Nat.le_ceil (6 * A / ((ν - γ) / 8) ^ 3)
      have h3 : (Nat.ceil (6 * A / ((ν - γ) / 8) ^ 3) : ℝ) < (w : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (6 * A / ((ν - γ) / 8) ^ 3) < w)
      linarith
    have hcoef_pos : 0 < ((ν - γ) / 8) ^ 3 := by positivity
    have hmul_gt : 6 * A < ((ν - γ) / 8) ^ 3 * (w : ℝ) := by
      have := (div_lt_iff₀ hcoef_pos).1 hw_gt; linarith
    have hw2_pos : 0 < (w : ℝ) ^ 2 := sq_pos_of_pos hw_pos
    have : 6 * A * (w : ℝ) ^ 2 < ((ν - γ) / 8) ^ 3 * (w : ℝ) ^ 3 := by
      have := mul_lt_mul_of_pos_right hmul_gt hw2_pos
      linarith [show ((ν - γ) / 8) ^ 3 * (w : ℝ) * (w : ℝ) ^ 2 = ((ν - γ) / 8) ^ 3 * (w : ℝ) ^ 3 by ring]
    linarith
  intro i hi
  have hle : g ≤ S.E i := Finset.inf'_le S.E (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  exact le_trans hgap_ge hle

/-! ### Section 4.4: Polynomial expansion & quartic trace comparison (using PROVED 3D symmetry!) -/

private lemma binomFilter_poly_expand (D j0 : ℕ) (x : ℝ) :
    binomFilter D j0 x =
      ∑ j ∈ Finset.Icc j0 D, ∑ r ∈ Finset.range (D - j + 1),
        (Nat.choose D j : ℝ) * (Nat.choose (D - j) r : ℝ) * (-1 : ℝ) ^ r * x ^ (j + r) := by
  unfold binomFilter binomTerm
  apply Finset.sum_congr rfl
  intro j _
  have hpow : (1 - x) ^ (D - j) =
      ∑ r ∈ Finset.range (D - j + 1), (Nat.choose (D - j) r : ℝ) * (-1 : ℝ) ^ r * x ^ r := by
    have h := add_pow (-x) (1 : ℝ) (D - j)
    rw [show -x + (1 : ℝ) = 1 - x by ring] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro r _
    rw [one_pow, mul_one, show (-x : ℝ) = (-1 : ℝ) * x by ring, mul_pow]
    ring
  rw [hpow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [pow_add]; ring

private lemma binomFilter_spectral_diff
    {M1 M2 : ℕ} {hM1 : 0 < M1} {hM2 : 0 < M2}
    (S1 : TransferSpectrum M1 hM1) (S2 : TransferSpectrum M2 hM2)
    (D j0 : ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hdiff : ∀ k : ℕ, j0 ≤ k → k ≤ D → |S2.traceAt (k : ℝ) - (S1.traceAt (k : ℝ)) ^ 4| ≤ η) :
    |(∑ i : Fin M2, binomFilter D j0 (Real.exp (-(S2.E i)))) -
     (∑ q : Fin M1 × Fin M1 × Fin M1 × Fin M1,
        binomFilter D j0 (Real.exp (-(S1.E q.1 + S1.E q.2.1 + S1.E q.2.2.1 + S1.E q.2.2.2))))| ≤
      (3 : ℝ) ^ D * η := by
  have htr4 : ∀ k : ℕ,
      (∑ q : Fin M1 × Fin M1 × Fin M1 × Fin M1,
        (Real.exp (-(S1.E q.1 + S1.E q.2.1 + S1.E q.2.2.1 + S1.E q.2.2.2))) ^ k) =
      (S1.traceAt (k : ℝ)) ^ 4 := by
    intro k
    have hpow_exp : ∀ E : ℝ, (Real.exp (-E)) ^ k = Real.exp (-(k : ℝ) * E) := by
      intro E; rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_prod : ∀ a b c d : Fin M1,
        (Real.exp (-(S1.E a + S1.E b + S1.E c + S1.E d))) ^ k =
        Real.exp (-(k : ℝ) * S1.E a) * Real.exp (-(k : ℝ) * S1.E b) *
        Real.exp (-(k : ℝ) * S1.E c) * Real.exp (-(k : ℝ) * S1.E d) := by
      intro a b c d
      rw [hpow_exp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp_rw [hexp_prod]
    unfold TransferSpectrum.traceAt
    simp only [Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have htr2 : ∀ k : ℕ,
      (∑ i : Fin M2, (Real.exp (-(S2.E i))) ^ k) = S2.traceAt (k : ℝ) := by
    intro k
    unfold TransferSpectrum.traceAt
    apply Finset.sum_congr rfl
    intro i _; rw [← Real.exp_nat_mul]; congr 1; ring
  have hLHS : (∑ i : Fin M2, binomFilter D j0 (Real.exp (-(S2.E i)))) =
      ∑ j ∈ Finset.Icc j0 D, ∑ r ∈ Finset.range (D - j + 1),
        (Nat.choose D j : ℝ) * (Nat.choose (D - j) r : ℝ) * (-1 : ℝ) ^ r *
          S2.traceAt ((j + r : ℕ) : ℝ) := by
    simp_rw [binomFilter_poly_expand]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [← Finset.mul_sum, htr2 (j + r)]
  have hRHS : (∑ q : Fin M1 × Fin M1 × Fin M1 × Fin M1,
        binomFilter D j0 (Real.exp (-(S1.E q.1 + S1.E q.2.1 + S1.E q.2.2.1 + S1.E q.2.2.2)))) =
      ∑ j ∈ Finset.Icc j0 D, ∑ r ∈ Finset.range (D - j + 1),
        (Nat.choose D j : ℝ) * (Nat.choose (D - j) r : ℝ) * (-1 : ℝ) ^ r *
          (S1.traceAt ((j + r : ℕ) : ℝ)) ^ 4 := by
    simp_rw [binomFilter_poly_expand]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [← Finset.mul_sum, htr4 (j + r)]
  rw [hLHS, hRHS, ← Finset.sum_sub_distrib]
  have hbound1 :
      |∑ j ∈ Finset.Icc j0 D,
        ((∑ r ∈ Finset.range (D - j + 1),
            (Nat.choose D j : ℝ) * (Nat.choose (D - j) r : ℝ) * (-1 : ℝ) ^ r *
              S2.traceAt ((j + r : ℕ) : ℝ)) -
         (∑ r ∈ Finset.range (D - j + 1),
            (Nat.choose D j : ℝ) * (Nat.choose (D - j) r : ℝ) * (-1 : ℝ) ^ r *
              (S1.traceAt ((j + r : ℕ) : ℝ)) ^ 4))| ≤
      ∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * (2 : ℝ) ^ (D - j) * η := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
    intro j hj
    simp only [Finset.mem_Icc] at hj
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hinner :
        (∑ r ∈ Finset.range (D - j + 1),
          |(Nat.choose D j : ℝ) * (Nat.choose (D - j) r : ℝ) * (-1 : ℝ) ^ r *
              S2.traceAt ((j + r : ℕ) : ℝ) -
           (Nat.choose D j : ℝ) * (Nat.choose (D - j) r : ℝ) * (-1 : ℝ) ^ r *
              (S1.traceAt ((j + r : ℕ) : ℝ)) ^ 4|) ≤
        ∑ r ∈ Finset.range (D - j + 1),
          (Nat.choose D j : ℝ) * (Nat.choose (D - j) r : ℝ) * η := by
      apply Finset.sum_le_sum
      intro r hr
      simp only [Finset.mem_range] at hr
      have hfac :
          (Nat.choose D j : ℝ) * (Nat.choose (D - j) r : ℝ) * (-1 : ℝ) ^ r *
              S2.traceAt ((j + r : ℕ) : ℝ) -
           (Nat.choose D j : ℝ) * (Nat.choose (D - j) r : ℝ) * (-1 : ℝ) ^ r *
              (S1.traceAt ((j + r : ℕ) : ℝ)) ^ 4 =
          ((Nat.choose D j : ℝ) * (Nat.choose (D - j) r : ℝ) * (-1 : ℝ) ^ r) *
            (S2.traceAt ((j + r : ℕ) : ℝ) - (S1.traceAt ((j + r : ℕ) : ℝ)) ^ 4) := by ring
      rw [hfac, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left (hdiff (j + r) (by omega) (by omega)) (by positivity)
    have hsum2 : (∑ r ∈ Finset.range (D - j + 1), (Nat.choose (D - j) r : ℝ)) = (2 : ℝ) ^ (D - j) := by
      have h := add_pow (1 : ℝ) (1 : ℝ) (D - j)
      rw [one_add_one_eq_two] at h
      simpa using h.symm
    have heq_sum : (∑ r ∈ Finset.range (D - j + 1), (Nat.choose D j : ℝ) * (Nat.choose (D - j) r : ℝ) * η) =
        (Nat.choose D j : ℝ) * (2 : ℝ) ^ (D - j) * η := by
      rw [← hsum2, Finset.mul_sum, Finset.sum_mul]
    exact hinner.trans_eq heq_sum
  have h3D := (binom_filter_basic_bounds_proof D j0 0 le_rfl zero_le_one).2.2
  calc _ ≤ ∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * (2 : ℝ) ^ (D - j) * η := hbound1
    _ = (∑ j ∈ Finset.Icc j0 D, (Nat.choose D j : ℝ) * (2 : ℝ) ^ (D - j)) * η :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (3 : ℝ) ^ D * η := mul_le_mul_of_nonneg_right h3D hη

/-- PROVED 3D partition-function symmetries `Z_symm_12` and `Z_symm_13` from `T.isConcrete`! -/
private lemma concrete_Z_symm {reg : Regime} {seq : RegimeSequence reg}
    (T : TorusCountSystem reg seq) (k w1 w2 t : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) :
    (T.perron k w1 w2 hw1 hw2) ^ (seq.R k * t) * (T.spec k w1 w2 hw1 hw2).traceAt (t : ℝ) =
      (T.perron k w2 w1 hw2 hw1) ^ (seq.R k * t) * (T.spec k w2 w1 hw2 hw1).traceAt (t : ℝ) ∧
    (T.perron k w1 w2 hw1 hw2) ^ (seq.R k * t) * (T.spec k w1 w2 hw1 hw2).traceAt (t : ℝ) =
      (T.perron k t w2 ht hw2) ^ (seq.R k * w1) * (T.spec k t w2 ht hw2).traceAt (w1 : ℝ) := by
  have h1 := Proofs.torus_transfer_posDef_and_perron_frobenius_proof w1 w2 t (seq.R k)
    hw1 hw2 ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k)
  have h2 := Proofs.torus_transfer_posDef_and_perron_frobenius_proof w2 w1 t (seq.R k)
    hw2 hw1 ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k)
  have h3 := Proofs.torus_transfer_posDef_and_perron_frobenius_proof t w2 w1 (seq.R k)
    ht hw2 hw1 (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k)
  have e1 := h1.2.2.1 (T.spec k w1 w2 hw1 hw2) (T.perron k w1 w2 hw1 hw2)
    (T.perronVec k w1 w2 hw1 hw2) (T.isConcrete k w1 w2 hw1 hw2)
  have e2 := h2.2.2.1 (T.spec k w2 w1 hw2 hw1) (T.perron k w2 w1 hw2 hw1)
    (T.perronVec k w2 w1 hw2 hw1) (T.isConcrete k w2 w1 hw2 hw1)
  have e3 := h3.2.2.1 (T.spec k t w2 ht hw2) (T.perron k t w2 ht hw2)
    (T.perronVec k t w2 ht hw2) (T.isConcrete k t w2 ht hw2)
  rw [Nat.mul_comm (seq.R k) t, Nat.mul_comm (seq.R k) w1]
  exact ⟨e1.symm.trans (h1.2.2.2.1.trans e2), e1.symm.trans (h1.2.2.2.2.trans e3)⟩

private lemma perron_and_trace_symm {reg : Regime} {seq : RegimeSequence reg}
    (T : TorusCountSystem reg seq)
    {K k w1 w2 : ℕ} {c : ℝ} (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hc : 0 < c)
    (htr1 : ∀ t : ℕ, K ≤ t →
      0 ≤ (T.spec k w1 w2 hw1 hw2).traceAt (t : ℝ) - 1 ∧
      (T.spec k w1 w2 hw1 hw2).traceAt (t : ℝ) - 1 ≤ Real.exp (-c * (t : ℝ)))
    (htr2 : ∀ t : ℕ, K ≤ t →
      0 ≤ (T.spec k w2 w1 hw2 hw1).traceAt (t : ℝ) - 1 ∧
      (T.spec k w2 w1 hw2 hw1).traceAt (t : ℝ) - 1 ≤ Real.exp (-c * (t : ℝ))) :
    T.perron k w1 w2 hw1 hw2 = T.perron k w2 w1 hw2 hw1 ∧
    ∀ t : ℕ, 1 ≤ t →
      (T.spec k w1 w2 hw1 hw2).traceAt (t : ℝ) =
      (T.spec k w2 w1 hw2 hw1).traceAt (t : ℝ) := by
  let _ := prod_neZero_of_pos seq k w1 hw1
  let _ := prod_neZero_of_pos seq k w2 hw2
  have hp1 : 0 < T.perron k w1 w2 hw1 hw2 := (T.isConcrete k w1 w2 hw1 hw2).lam_pos
  have hp2 : 0 < T.perron k w2 w1 hw2 hw1 := (T.isConcrete k w2 w1 hw2 hw1).lam_pos
  have hR1 : 1 ≤ seq.R k := le_trans (by omega : 1 ≤ 3) (seq.R_ge_three k)
  have hlam : T.perron k w1 w2 hw1 hw2 = T.perron k w2 w1 hw2 hw1 := by
    by_contra hne
    have hbound : ∀ t : ℕ, max K 1 ≤ t →
        (T.perron k w1 w2 hw1 hw2 / T.perron k w2 w1 hw2 hw1) ^ (seq.R k * t) ≤ 2 ∧
        (T.perron k w2 w1 hw2 hw1 / T.perron k w1 w2 hw1 hw2) ^ (seq.R k * t) ≤ 2 := by
      intro t ht
      have htK : K ≤ t := le_trans (le_max_left _ _) ht
      have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
      have h1 := htr1 t htK
      have h2 := htr2 t htK
      have hR1_ge : 1 ≤ (T.spec k w1 w2 hw1 hw2).traceAt (t : ℝ) := by linarith [h1.1]
      have hR1_le : (T.spec k w1 w2 hw1 hw2).traceAt (t : ℝ) ≤ 2 := by
        have := Real.exp_le_one_iff.2 (show -c * (t : ℝ) ≤ 0 by nlinarith [hc])
        linarith [h1.2]
      have hR2_ge : 1 ≤ (T.spec k w2 w1 hw2 hw1).traceAt (t : ℝ) := by linarith [h2.1]
      have hR2_le : (T.spec k w2 w1 hw2 hw1).traceAt (t : ℝ) ≤ 2 := by
        have := Real.exp_le_one_iff.2 (show -c * (t : ℝ) ≤ 0 by nlinarith [hc])
        linarith [h2.2]
      have hZ := (concrete_Z_symm T k w1 w2 t hw1 hw2 ht1).1
      constructor
      · rw [div_pow, div_le_iff₀ (pow_pos hp2 _)]
        have := mul_le_mul_of_nonneg_left hR1_ge (pow_nonneg hp1.le (seq.R k * t))
        have h2' := mul_le_mul_of_nonneg_left hR2_le (pow_nonneg hp2.le (seq.R k * t))
        linarith
      · rw [div_pow, div_le_iff₀ (pow_pos hp1 _)]
        have := mul_le_mul_of_nonneg_left hR2_ge (pow_nonneg hp2.le (seq.R k * t))
        have h2' := mul_le_mul_of_nonneg_left hR1_le (pow_nonneg hp1.le (seq.R k * t))
        linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set r := T.perron k w2 w1 hw2 hw1 / T.perron k w1 w2 hw1 hw2
      have hr : 1 < r := (one_lt_div hp1).2 hlt
      obtain ⟨N, hN⟩ := exists_pow_gt' hr 2
      let t := max (max K 1) N
      have ht_ge : max K 1 ≤ t := le_max_left _ _
      have hRt : N ≤ seq.R k * t := by
        calc N ≤ t := le_max_right _ _
          _ = 1 * t := (one_mul t).symm
          _ ≤ seq.R k * t := Nat.mul_le_mul_right t hR1
      have hpow_ge : r ^ N ≤ r ^ (seq.R k * t) := pow_le_pow_right₀ hr.le hRt
      linarith [(hbound t ht_ge).2]
    · set r := T.perron k w1 w2 hw1 hw2 / T.perron k w2 w1 hw2 hw1
      have hr : 1 < r := (one_lt_div hp2).2 hgt
      obtain ⟨N, hN⟩ := exists_pow_gt' hr 2
      let t := max (max K 1) N
      have ht_ge : max K 1 ≤ t := le_max_left _ _
      have hRt : N ≤ seq.R k * t := by
        calc N ≤ t := le_max_right _ _
          _ = 1 * t := (one_mul t).symm
          _ ≤ seq.R k * t := Nat.mul_le_mul_right t hR1
      have hpow_ge : r ^ N ≤ r ^ (seq.R k * t) := pow_le_pow_right₀ hr.le hRt
      linarith [(hbound t ht_ge).1]
  refine ⟨hlam, ?_⟩
  intro t ht
  have hZ := (concrete_Z_symm T k w1 w2 t hw1 hw2 ht).1
  rw [hlam] at hZ
  exact mul_left_cancel₀ (pow_pos hp2 (seq.R k * t)).ne' hZ

/-! ### Theorem 4.1 helpers: quartic trace bound & one-step doubling -/

private lemma torus_quartic_trace_bound {reg : Regime} {seq : RegimeSequence reg}
    (T : TorusCountSystem reg seq)
    {K w_tr k_tr : ℕ} {c_tr : ℝ} (hK1 : 1 ≤ K) (hc_tr : 0 < c_tr)
    (h_tr : ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2), w_tr ≤ w → k_tr ≤ k →
      let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
      lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
      ∀ t : ℝ, (lw : ℝ) ≤ t →
        0 ≤ (T.spec k w1 w2 hw1 hw2).traceAt t - 1 ∧
        (T.spec k w1 w2 hw1 hw2).traceAt t - 1 ≤ Real.exp (-c_tr * t)) :
    ∃ w_q : ℕ, ∀ (k w t : ℕ) (hw : 1 ≤ w), k_tr ≤ k → w_q ≤ w →
      let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
      lw ≤ t → t ≤ w →
      |(T.spec k (2 * w) (2 * w) (by omega) (by omega)).traceAt (t : ℝ) -
        ((T.spec k w w hw hw).traceAt (t : ℝ)) ^ 4| ≤ 600 * Real.exp (-c_tr * (w : ℝ)) := by
    let w_log : ℕ := Nat.ceil ((4 * (K : ℝ)) ^ 2) + 4
    let w_exp : ℕ := Nat.ceil (Real.log 36 / c_tr) + 1
    refine ⟨max w_tr (max w_log (max w_exp 4)), ?_⟩
    intro k w t hw hk hw_ge lw htl htw
    have hw_tr' : w_tr ≤ w := le_trans (le_max_left _ _) hw_ge
    have hw_log : w_log ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw_ge
    have hw_exp : w_exp ≤ w := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hw_ge
    have hw4 : 4 ≤ w := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hw_ge
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hlw_ge1 : 1 ≤ lw := by
      have hlog : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
      have hpos : 0 < (K : ℝ) * Real.log (w : ℝ) := mul_pos (by exact_mod_cast (by omega : 0 < K)) hlog
      exact Nat.ceil_pos.2 hpos
    have hlw_le_w : lw ≤ w := by
      have hlog_le : Real.log (w : ℝ) ≤ 2 * Real.sqrt (w : ℝ) := by
        have hsqrt : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.2 hw_pos
        have h1 : Real.log (Real.sqrt (w : ℝ)) ≤ Real.sqrt (w : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos hsqrt]
        have h2 : Real.log (w : ℝ) = 2 * Real.log (Real.sqrt (w : ℝ)) := by
          rw [Real.log_sqrt hw_pos.le]; ring
        linarith
      have hsqrt_le : 4 * (K : ℝ) ≤ Real.sqrt (w : ℝ) := by
        have h1 : (4 * (K : ℝ)) ^ 2 ≤ (w : ℝ) := by
          have := Nat.le_ceil ((4 * (K : ℝ)) ^ 2)
          have h2 : (Nat.ceil ((4 * (K : ℝ)) ^ 2) : ℝ) ≤ (w : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil ((4 * (K : ℝ)) ^ 2) ≤ w)
          linarith
        exact (Real.le_sqrt (by positivity) hw_pos.le).2 h1
      have hKlog : (K : ℝ) * Real.log (w : ℝ) ≤ (w : ℝ) / 2 := by
        have hsq : Real.sqrt (w : ℝ) * Real.sqrt (w : ℝ) = (w : ℝ) := Real.mul_self_sqrt hw_pos.le
        nlinarith [Real.sqrt_nonneg (w : ℝ)]
      have hw_half : (w : ℝ) / 2 + 1 ≤ (w : ℝ) := by
        have : (4 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw4
        linarith
      have hceil_lt : (lw : ℝ) < (K : ℝ) * Real.log (w : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have : (lw : ℝ) ≤ (w : ℝ) := by linarith
      exact_mod_cast this
    have hlog_tr : ∀ (w1 w2 s : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w → w ≤ s →
        0 ≤ Real.log ((T.spec k w1 w2 hw1 hw2).traceAt (s : ℝ)) ∧
        Real.log ((T.spec k w1 w2 hw1 hw2).traceAt (s : ℝ)) ≤ Real.exp (-c_tr * (w : ℝ)) := by
      intro w1 w2 s hw1 hw2 hw1l hw1u hw2l hw2u hs
      have hslw : (lw : ℝ) ≤ (s : ℝ) := by exact_mod_cast (le_trans hlw_le_w hs)
      have hbd := h_tr w k w1 w2 hw1 hw2 hw_tr' hk hw1l hw1u hw2l hw2u (s : ℝ) hslw
      have hge1 : 1 ≤ (T.spec k w1 w2 hw1 hw2).traceAt (s : ℝ) := by linarith [hbd.1]
      have hpos : 0 < (T.spec k w1 w2 hw1 hw2).traceAt (s : ℝ) := by linarith
      refine ⟨Real.log_nonneg hge1, ?_⟩
      calc Real.log ((T.spec k w1 w2 hw1 hw2).traceAt (s : ℝ))
          ≤ (T.spec k w1 w2 hw1 hw2).traceAt (s : ℝ) - 1 := Real.log_le_sub_one_of_pos hpos
        _ ≤ Real.exp (-c_tr * (s : ℝ)) := hbd.2
        _ ≤ Real.exp (-c_tr * (w : ℝ)) := by
            apply Real.exp_le_exp.2
            have hsw : (w : ℝ) ≤ (s : ℝ) := Nat.cast_le.2 hs
            nlinarith [hc_tr]
    have hDv : ∀ (w2 : ℕ) (hw2 : 1 ≤ w2), lw ≤ w2 → w2 ≤ 2 * w →
        |Real.log ((T.spec k (2 * w) w2 (by omega) hw2).traceAt (t : ℝ)) -
         2 * Real.log ((T.spec k w w2 hw hw2).traceAt (t : ℝ))| ≤
        6 * Real.exp (-c_tr * (w : ℝ)) := by
      intro w2 hw2 hw2l hw2u
      have ht1 : 1 ≤ t := le_trans hlw_ge1 htl
      have h2w1 : 1 ≤ 2 * w := by omega
      let _ := prod_neZero_of_pos seq k (2 * w) h2w1
      let _ := prod_neZero_of_pos seq k w hw
      let _ := prod_neZero_of_pos seq k w2 hw2
      let _ := prod_neZero_of_pos seq k t ht1
      have hZ_perm : ∀ (a s : ℕ) (ha : 1 ≤ a) (hs : 1 ≤ s),
          (T.perron k a w2 ha hw2) ^ (seq.R k * s) * (T.spec k a w2 ha hw2).traceAt (s : ℝ) =
          (T.perron k w2 s hw2 hs) ^ (seq.R k * a) * (T.spec k w2 s hw2 hs).traceAt (a : ℝ) := by
        intro a s ha hs
        rw [(concrete_Z_symm T k a w2 s ha hw2 hs).2, (concrete_Z_symm T k s w2 a hs hw2 ha).1]
      have htr_pos : ∀ (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (s : ℝ),
          0 < (T.spec k a b ha hb).traceAt s := fun a b ha hb s => by
        unfold TransferSpectrum.traceAt
        exact Finset.sum_pos (fun i _ => Real.exp_pos _)
          ⟨⟨0, torusConfig_card_pos seq k a b ha hb⟩, Finset.mem_univ _⟩
      have hid := doubling_log_trace_identity_proof (seq.R k) w w2 t
        (seq.R_pos k) (by omega) (by omega)
        (T.perron k (2 * w) w2 h2w1 hw2) (T.perron k w w2 hw hw2)
        (T.perron k w2 t hw2 ht1) (T.perron k w2 w hw2 hw)
        (T.isConcrete k (2 * w) w2 h2w1 hw2).lam_pos (T.isConcrete k w w2 hw hw2).lam_pos
        (T.isConcrete k w2 t hw2 ht1).lam_pos (T.isConcrete k w2 w hw2 hw).lam_pos
        ((T.spec k (2 * w) w2 h2w1 hw2).traceAt (t : ℝ))
        ((T.spec k w w2 hw hw2).traceAt (t : ℝ))
        ((T.spec k (2 * w) w2 h2w1 hw2).traceAt (w : ℝ))
        ((T.spec k w w2 hw hw2).traceAt (w : ℝ))
        ((T.spec k w2 t hw2 ht1).traceAt ((2 * w : ℕ) : ℝ))
        ((T.spec k w2 t hw2 ht1).traceAt (w : ℝ))
        ((T.spec k w2 w hw2 hw).traceAt ((2 * w : ℕ) : ℝ))
        ((T.spec k w2 w hw2 hw).traceAt (w : ℝ))
        (htr_pos _ _ _ _ _) (htr_pos _ _ _ _ _) (htr_pos _ _ _ _ _) (htr_pos _ _ _ _ _)
        (htr_pos _ _ _ _ _) (htr_pos _ _ _ _ _) (htr_pos _ _ _ _ _) (htr_pos _ _ _ _ _)
        (hZ_perm (2 * w) t h2w1 ht1) (hZ_perm w t hw ht1)
        (hZ_perm (2 * w) w h2w1 hw) (hZ_perm w w hw hw)
      have hb1 := hlog_tr w2 t (2 * w) hw2 ht1 hw2l hw2u htl (by omega) (by omega)
      have hb2 := hlog_tr w2 t w hw2 ht1 hw2l hw2u htl (by omega) le_rfl
      have hb3 := hlog_tr (2 * w) w2 w h2w1 hw2 (by omega) le_rfl hw2l hw2u le_rfl
      have hb4 := hlog_tr w w2 w hw hw2 hlw_le_w (by omega) hw2l hw2u le_rfl
      have hb5 := hlog_tr w2 w (2 * w) hw2 hw hw2l hw2u hlw_le_w (by omega) (by omega)
      have hb6 := hlog_tr w2 w w hw2 hw hw2l hw2u hlw_le_w (by omega) le_rfl
      have htw_le : (t : ℝ) / (w : ℝ) ≤ 1 := (div_le_one hw_pos).2 (Nat.cast_le.2 htw)
      have htw_nn : 0 ≤ (t : ℝ) / (w : ℝ) := div_nonneg (Nat.cast_nonneg t) hw_pos.le
      rw [hid]
      set e := Real.exp (-c_tr * (w : ℝ))
      have he : 0 ≤ e := Real.exp_nonneg _
      have hA1 : |Real.log ((T.spec k w2 t hw2 ht1).traceAt ((2 * w : ℕ) : ℝ)) -
          2 * Real.log ((T.spec k w2 t hw2 ht1).traceAt (w : ℝ))| ≤ 2 * e := by
        rw [abs_le]; constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
      have hA2 : |(Real.log ((T.spec k (2 * w) w2 h2w1 hw2).traceAt (w : ℝ)) -
          2 * Real.log ((T.spec k w w2 hw hw2).traceAt (w : ℝ))) -
         (Real.log ((T.spec k w2 w hw2 hw).traceAt ((2 * w : ℕ) : ℝ)) -
          2 * Real.log ((T.spec k w2 w hw2 hw).traceAt (w : ℝ)))| ≤ 4 * e := by
        rw [abs_le]; constructor <;> linarith [hb3.1, hb3.2, hb4.1, hb4.2, hb5.1, hb5.2, hb6.1, hb6.2]
      calc _ ≤ |Real.log ((T.spec k w2 t hw2 ht1).traceAt ((2 * w : ℕ) : ℝ)) -
                  2 * Real.log ((T.spec k w2 t hw2 ht1).traceAt (w : ℝ))| +
                |(t : ℝ) / (w : ℝ)| *
                  |(Real.log ((T.spec k (2 * w) w2 h2w1 hw2).traceAt (w : ℝ)) -
                    2 * Real.log ((T.spec k w w2 hw hw2).traceAt (w : ℝ))) -
                    (Real.log ((T.spec k w2 w hw2 hw).traceAt ((2 * w : ℕ) : ℝ)) -
                      2 * Real.log ((T.spec k w2 w hw2 hw).traceAt (w : ℝ)))| := by
            refine le_trans (abs_add_le _ _) ?_; rw [abs_mul]
        _ ≤ 2 * e + 1 * (4 * e) := by
            rw [abs_of_nonneg htw_nn]
            exact add_le_add hA1 (mul_le_mul htw_le hA2 (abs_nonneg _) zero_le_one)
        _ = 6 * e := by ring
    have h2w1 : 1 ≤ 2 * w := by omega
    have hsymm := (perron_and_trace_symm T (K := lw) (k := k) (w1 := w) (w2 := 2 * w) hw h2w1 hc_tr
      (fun s hs => h_tr w k w (2 * w) hw h2w1 hw_tr' hk hlw_le_w (by omega) (by omega) le_rfl (s : ℝ) (Nat.cast_le.2 hs))
      (fun s hs => h_tr w k (2 * w) w h2w1 hw hw_tr' hk (by omega) le_rfl hlw_le_w (by omega) (s : ℝ) (Nat.cast_le.2 hs))).2
      t (le_trans hlw_ge1 htl)
    have hD2w := hDv (2 * w) h2w1 (by omega) le_rfl
    have hDw := hDv w hw hlw_le_w (by omega)
    have hlog_comb :
        |Real.log ((T.spec k (2 * w) (2 * w) h2w1 h2w1).traceAt (t : ℝ)) -
         4 * Real.log ((T.spec k w w hw hw).traceAt (t : ℝ))| ≤
        18 * Real.exp (-c_tr * (w : ℝ)) := by
      have heq : Real.log ((T.spec k (2 * w) (2 * w) h2w1 h2w1).traceAt (t : ℝ)) -
            4 * Real.log ((T.spec k w w hw hw).traceAt (t : ℝ)) =
          (Real.log ((T.spec k (2 * w) (2 * w) h2w1 h2w1).traceAt (t : ℝ)) -
            2 * Real.log ((T.spec k w (2 * w) hw h2w1).traceAt (t : ℝ))) +
          2 * (Real.log ((T.spec k (2 * w) w h2w1 hw).traceAt (t : ℝ)) -
            2 * Real.log ((T.spec k w w hw hw).traceAt (t : ℝ))) := by
        rw [hsymm]; ring
      rw [heq]
      calc _ ≤ |Real.log ((T.spec k (2 * w) (2 * w) h2w1 h2w1).traceAt (t : ℝ)) -
                  2 * Real.log ((T.spec k w (2 * w) hw h2w1).traceAt (t : ℝ))| +
                2 * |Real.log ((T.spec k (2 * w) w h2w1 hw).traceAt (t : ℝ)) -
                  2 * Real.log ((T.spec k w w hw hw).traceAt (t : ℝ))| := by
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 6 * Real.exp (-c_tr * (w : ℝ)) + 2 * (6 * Real.exp (-c_tr * (w : ℝ))) := by linarith
        _ = 18 * Real.exp (-c_tr * (w : ℝ)) := by ring
    have htr1_bd := h_tr w k w w hw hw hw_tr' hk hlw_le_w (by omega) hlw_le_w (by omega) (t : ℝ) (Nat.cast_le.2 htl)
    have htr2_bd := h_tr w k (2 * w) (2 * w) h2w1 h2w1 hw_tr' hk (by omega) le_rfl (by omega) le_rfl (t : ℝ) (Nat.cast_le.2 htl)
    have hexp_le1 : Real.exp (-c_tr * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hc_tr])
    set η : ℝ := 18 * Real.exp (-c_tr * (w : ℝ))
    have hη_nn : 0 ≤ η := by positivity
    have hη_half : η ≤ 1 / 2 := by
      have hw_ge' : Real.log 36 / c_tr ≤ (w : ℝ) := by
        have h1 := Nat.le_ceil (Real.log 36 / c_tr)
        have h2 : (Nat.ceil (Real.log 36 / c_tr) : ℝ) ≤ (w : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (Real.log 36 / c_tr) ≤ w)
        linarith
      have harg : Real.log 36 ≤ c_tr * (w : ℝ) := by linarith [(div_le_iff₀ hc_tr).1 hw_ge']
      have hexp36 : 36 ≤ Real.exp (c_tr * (w : ℝ)) := by
        calc (36 : ℝ) = Real.exp (Real.log 36) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp (c_tr * (w : ℝ)) := Real.exp_le_exp.2 harg
      have hmul : 36 * Real.exp (-c_tr * (w : ℝ)) ≤ 1 := by
        calc 36 * Real.exp (-c_tr * (w : ℝ))
            ≤ Real.exp (c_tr * (w : ℝ)) * Real.exp (-c_tr * (w : ℝ)) :=
              mul_le_mul_of_nonneg_right hexp36 (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add]; simp
      dsimp [η]; linarith
    have hq := quartic_trace_diff_bound_proof
      ((T.spec k w w hw hw).traceAt (t : ℝ))
      ((T.spec k (2 * w) (2 * w) h2w1 h2w1).traceAt (t : ℝ))
      η
      (by linarith [htr1_bd.1]) (by linarith [htr1_bd.2, hexp_le1])
      (by linarith [htr2_bd.1]) (by linarith [htr2_bd.2, hexp_le1])
      hη_nn hlog_comb
    have hexp_sub : Real.exp η - 1 ≤ 2 * η := by
      have h1m : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
      have h1 : (1 - η) * Real.exp η ≤ 1 := by
        calc (1 - η) * Real.exp η ≤ Real.exp (-η) * Real.exp η :=
              mul_le_mul_of_nonneg_right h1m (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    calc |(T.spec k (2 * w) (2 * w) h2w1 h2w1).traceAt (t : ℝ) -
            ((T.spec k w w hw hw).traceAt (t : ℝ)) ^ 4|
        ≤ 16 * (Real.exp η - 1) := hq
      _ ≤ 16 * (2 * η) := mul_le_mul_of_nonneg_left hexp_sub (by norm_num)
      _ ≤ 600 * Real.exp (-c_tr * (w : ℝ)) := by dsimp [η]; linarith [Real.exp_nonneg (-c_tr * (w : ℝ))]

private lemma doubling_filter_step_abstract {M1 M2 : ℕ} {hM1 : 0 < M1} {hM2 : 0 < M2}
    (S1 : TransferSpectrum M1 hM1) (S2 : TransferSpectrum M2 hM2)
    (D j0 lw : ℕ) (γ z b ε η : ℝ)
    (hγ0 : 0 < γ) (hz_nn : 0 ≤ z) (hb_nn : 0 ≤ b) (hzb : z + b < 2 * γ)
    (heps_pos : 0 < ε) (heps_half : ε ≤ 1 / 2)
    (hη_nn : 0 ≤ η) (hspec_err : (3 : ℝ) ^ D * η ≤ ε)
    (hgap : S1.HasGapAtLeast γ)
    (hQ_low : ∀ E : ℝ, 0 ≤ E → E ≤ z → 1 - ε ≤ binomFilter D j0 (Real.exp (-E)))
    (hQ_high : ∀ E : ℝ, z + b ≤ E → binomFilter D j0 (Real.exp (-E)) ≤ ε * Real.exp (-(lw : ℝ) * E))
    (hdiff_t : ∀ t : ℕ, j0 ≤ t → t ≤ D → |S2.traceAt (t : ℝ) - (S1.traceAt (t : ℝ)) ^ 4| ≤ η)
    (htr_lo : 0 ≤ S1.traceAt (lw : ℝ) - 1) (htr_hi : S1.traceAt (lw : ℝ) ≤ 2) :
    (S2.eigCount z : ℝ) ≤ 4 * (1 + 15 * ε) * (S1.eigCount (z + b) : ℝ) := by
  have hdiff_spec := binomFilter_spectral_diff S1 S2 D j0 η hη_nn hdiff_t
  have hE_nn : ∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (i : Fin M), 0 ≤ S.E i := by
    intro M hM S i
    by_cases h : i = ⟨0, hM⟩
    · rw [h, S.vacuum]
    · exact (S.pos_excited i h).le
  have hLHS_ge : (1 - ε) * (S2.eigCount z : ℝ) ≤
      ∑ i : Fin M2, binomFilter D j0 (Real.exp (-(S2.E i))) := by
    classical
    let F := Finset.univ.filter (fun i : Fin M2 => S2.E i ≤ z)
    have hcardF : F.card = S2.eigCount z := rfl
    have h1 : (1 - ε) * (F.card : ℝ) = ∑ _i ∈ F, (1 - ε) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← hcardF, h1]
    calc ∑ _i ∈ F, (1 - ε)
        ≤ ∑ i ∈ F, binomFilter D j0 (Real.exp (-(S2.E i))) := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hQ_low (S2.E i) (hE_nn S2 i) hi
      _ ≤ ∑ i : Fin M2, binomFilter D j0 (Real.exp (-(S2.E i))) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          intro i _ _
          exact (binom_filter_basic_bounds_proof D j0 (Real.exp (-(S2.E i)))
            (Real.exp_nonneg _) (Real.exp_le_one_iff.2 (by linarith [hE_nn S2 i]))).1
  have hRHS_le :
      (∑ q : Fin M1 × Fin M1 × Fin M1 × Fin M1,
        binomFilter D j0 (Real.exp (-(S1.E q.1 + S1.E q.2.1 + S1.E q.2.2.1 + S1.E q.2.2.2)))) ≤
      4 * (S1.eigCount (z + b) : ℝ) + 16 * ε := by
    classical
    let Eq : Fin M1 × Fin M1 × Fin M1 × Fin M1 → ℝ :=
      fun q => S1.E q.1 + S1.E q.2.1 + S1.E q.2.2.1 + S1.E q.2.2.2
    let Low := Finset.univ.filter (fun q => Eq q ≤ z + b)
    let High := Finset.univ.filter (fun q => ¬ Eq q ≤ z + b)
    have hsplit : (∑ q, binomFilter D j0 (Real.exp (-(Eq q)))) =
        (∑ q ∈ Low, binomFilter D j0 (Real.exp (-(Eq q)))) +
        (∑ q ∈ High, binomFilter D j0 (Real.exp (-(Eq q)))) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun q => Eq q ≤ z + b) _).symm
    rw [hsplit]
    have hLow_le : (∑ q ∈ Low, binomFilter D j0 (Real.exp (-(Eq q)))) ≤ 4 * (S1.eigCount (z + b) : ℝ) := by
      have h1 : (∑ q ∈ Low, binomFilter D j0 (Real.exp (-(Eq q)))) ≤ (Low.card : ℝ) := by
        calc ∑ q ∈ Low, binomFilter D j0 (Real.exp (-(Eq q)))
            ≤ ∑ _q ∈ Low, (1 : ℝ) := by
              apply Finset.sum_le_sum; intro q _
              have hEq_nn : 0 ≤ Eq q := by dsimp [Eq]; linarith [hE_nn S1 q.1, hE_nn S1 q.2.1, hE_nn S1 q.2.2.1, hE_nn S1 q.2.2.2]
              exact (binom_filter_basic_bounds_proof D j0 (Real.exp (-(Eq q)))
                (Real.exp_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).2.1
          _ = (Low.card : ℝ) := by simp
      have hquad := quadruple_nonvacuum_count_proof S1 γ (z + b) hγ0 hzb hgap
      have hquad_r : (Low.card : ℝ) ≤ 4 * (S1.eigCount (z + b) : ℝ) := by exact_mod_cast hquad
      linarith
    have hHigh_le : (∑ q ∈ High, binomFilter D j0 (Real.exp (-(Eq q)))) ≤ 16 * ε := by
      have h1 : (∑ q ∈ High, binomFilter D j0 (Real.exp (-(Eq q)))) ≤
          ∑ q ∈ High, ε * Real.exp (-(lw : ℝ) * Eq q) := by
        apply Finset.sum_le_sum
        intro q hq
        simp only [High, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq
        exact hQ_high (Eq q) hq.le
      have h2 : (∑ q ∈ High, ε * Real.exp (-(lw : ℝ) * Eq q)) ≤
          ∑ q, ε * Real.exp (-(lw : ℝ) * Eq q) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      have h3 : (∑ q, ε * Real.exp (-(lw : ℝ) * Eq q)) = ε * (S1.traceAt (lw : ℝ)) ^ 4 := by
        rw [← Finset.mul_sum]
        congr 1
        have hexp_prod : ∀ a b c d : Fin M1,
            Real.exp (-(lw : ℝ) * (S1.E a + S1.E b + S1.E c + S1.E d)) =
            Real.exp (-(lw : ℝ) * S1.E a) * Real.exp (-(lw : ℝ) * S1.E b) *
            Real.exp (-(lw : ℝ) * S1.E c) * Real.exp (-(lw : ℝ) * S1.E d) := by
          intro a b c d
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        simp_rw [Eq, hexp_prod]
        unfold TransferSpectrum.traceAt
        simp only [Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      have htr4_le16 : (S1.traceAt (lw : ℝ)) ^ 4 ≤ 16 := by
        have hnn : 0 ≤ S1.traceAt (lw : ℝ) := by linarith
        have := pow_le_pow_left₀ hnn htr_hi 4
        linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
      calc _ ≤ ε * (S1.traceAt (lw : ℝ)) ^ 4 := by linarith
        _ ≤ ε * 16 := mul_le_mul_of_nonneg_left htr4_le16 heps_pos.le
        _ = 16 * ε := mul_comm _ _
    linarith
  have hN1_ge1 : (1 : ℝ) ≤ (S1.eigCount (z + b) : ℝ) := by
    exact_mod_cast eigCount_pos_of_nonneg S1 (z + b) (by linarith)
  have hcomb : (1 - ε) * (S2.eigCount z : ℝ) ≤ (4 + 17 * ε) * (S1.eigCount (z + b) : ℝ) := by
    have hdiff_le : (∑ i : Fin M2, binomFilter D j0 (Real.exp (-(S2.E i)))) -
        (∑ q : Fin M1 × Fin M1 × Fin M1 × Fin M1,
          binomFilter D j0 (Real.exp (-(S1.E q.1 + S1.E q.2.1 + S1.E q.2.2.1 + S1.E q.2.2.2)))) ≤ ε :=
      le_trans (le_abs_self _) (le_trans hdiff_spec hspec_err)
    have heps_mul : 17 * ε ≤ 17 * ε * (S1.eigCount (z + b) : ℝ) :=
      le_mul_of_one_le_right (mul_nonneg (by norm_num) heps_pos.le) hN1_ge1
    linarith
  have hfinal_mul : (4 + 17 * ε) ≤ (1 - ε) * (4 * (1 + 15 * ε)) := by
    have hsq : 60 * ε ^ 2 ≤ 30 * ε := by
      rw [sq]
      have := mul_le_mul_of_nonneg_left heps_half heps_pos.le
      linarith
    linarith [show (1 - ε) * (4 * (1 + 15 * ε)) = 4 + 56 * ε - 60 * ε ^ 2 by ring]
  have h1 : (1 - ε) * (S2.eigCount z : ℝ) ≤
      (1 - ε) * (4 * (1 + 15 * ε) * (S1.eigCount (z + b) : ℝ)) := by
    calc (1 - ε) * (S2.eigCount z : ℝ)
        ≤ (4 + 17 * ε) * (S1.eigCount (z + b) : ℝ) := hcomb
      _ ≤ ((1 - ε) * (4 * (1 + 15 * ε))) * (S1.eigCount (z + b) : ℝ) :=
          mul_le_mul_of_nonneg_right hfinal_mul (by linarith)
      _ = (1 - ε) * (4 * (1 + 15 * ε) * (S1.eigCount (z + b) : ℝ)) := by ring
  exact le_of_mul_le_mul_left h1 (by linarith)

set_option maxHeartbeats 400000 in
private lemma torus_doubling_step {reg : Regime} {seq : RegimeSequence reg}
    (T : TorusCountSystem reg seq)
    {K w_tr k_tr w_q k_gap w_gap : ℕ} {c_tr y y1 γ : ℝ}
    (hc_tr : 0 < c_tr) (hy0 : 0 < y) (hy_lt_y1 : y < y1) (hγ0 : 0 < γ) (hy1_lt_2γ : y1 < 2 * γ)
    (h_tr : ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2), w_tr ≤ w → k_tr ≤ k →
      let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
      lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
      ∀ t : ℝ, (lw : ℝ) ≤ t →
        0 ≤ (T.spec k w1 w2 hw1 hw2).traceAt t - 1 ∧
        (T.spec k w1 w2 hw1 hw2).traceAt t - 1 ≤ Real.exp (-c_tr * t))
    (h_gap : ∀ (k w : ℕ) (hw : 1 ≤ w), k_gap ≤ k → w_gap ≤ w → (T.spec k w w hw hw).HasGapAtLeast γ)
    (h_quartic : ∀ (k w t : ℕ) (hw : 1 ≤ w), k_tr ≤ k → w_q ≤ w →
      let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
      lw ≤ t → t ≤ w →
      |(T.spec k (2 * w) (2 * w) (by omega) (by omega)).traceAt (t : ℝ) -
        ((T.spec k w w hw hw).traceAt (t : ℝ)) ^ 4| ≤ 600 * Real.exp (-c_tr * (w : ℝ))) :
    ∃ w_step : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), max k_tr k_gap ≤ k → w_step ≤ w →
      ∀ z : ℝ, y ≤ z → z + (w : ℝ) ^ (-(1 / 16 : ℝ)) ≤ y1 →
        ((T.spec k (2 * w) (2 * w) (by omega) (by omega)).eigCount z : ℝ) ≤
          4 * (1 + 15 * (w : ℝ) ^ (-(1 / 4 : ℝ))) *
            ((T.spec k w w hw hw).eigCount (z + (w : ℝ) ^ (-(1 / 16 : ℝ))) : ℝ) := by
    let bFn : ℕ → ℝ := fun w => (w : ℝ) ^ (-(1 / 16 : ℝ))
    let epsFn : ℕ → ℝ := fun w => (w : ℝ) ^ (-(1 / 4 : ℝ))
    let c0 : ℝ := Real.exp (-(y1 + 1)) / 8
    have hc0 : 0 < c0 := by positivity
    let A1 : ℝ := max (32 * ((K : ℝ) + 1) / c0) (max (1 / c0) (4 / c0 ^ 2))
    let A2 : ℝ := max (2 * Real.log 3 / c_tr) (max (1200 / c_tr) ((32 * (K : ℝ) + 4) * 16 / (c0 ^ 2 / 4)))
    let A3 : ℝ := max 2 (max (1 / (c0 ^ 2 / 8)) (max (1 / (c0 ^ 2 / 4)) (1 / (2 * γ - y1))))
    let A_big : ℝ := max 4 (max A1 (max A2 A3))
    let w_asymp : ℕ := Nat.ceil (A_big ^ 16) + 256
    refine ⟨max (max w_tr (max w_q w_gap)) w_asymp, ?_⟩
    intro k w hw hk hw_ge z hz_ge hz_ub
    have hk_tr' : k_tr ≤ k := le_trans (le_max_left _ _) hk
    have hk_gap' : k_gap ≤ k := le_trans (le_max_right _ _) hk
    have hw_tr' : w_tr ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw_ge
    have hw_q' : w_q ≤ w := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hw_ge
    have hw_gap' : w_gap ≤ w := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hw_ge
    have hw_as : w_asymp ≤ w := le_trans (le_max_right _ _) hw_ge
    have hw256 : 256 ≤ w := by omega
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hAbig_ge : 4 ≤ A_big := le_max_left _ _
    have hAbig_pos : 0 < A_big := by linarith
    have hw_ge_Abig16 : A_big ^ 16 ≤ (w : ℝ) := by
      have h1 : Nat.ceil (A_big ^ 16) ≤ w := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    set r : ℝ := (w : ℝ) ^ (1 / 16 : ℝ)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hw_pos _
    have hr_ge_Abig : A_big ≤ r := by
      have h1 : A_big = (A_big ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hAbig_pos.le]; norm_num
      rw [h1]
      exact Real.rpow_le_rpow (pow_nonneg hAbig_pos.le 16) hw_ge_Abig16 (by norm_num)
    have hr_ge4 : 4 ≤ r := le_trans hAbig_ge hr_ge_Abig
    have hr_ge_A1 : A1 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr_ge_Abig
    have hr_ge_A2 : A2 ≤ r := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hr_ge_Abig
    have hr_ge_A3 : A3 ≤ r := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hr_ge_Abig
    have hr16 : r ^ 16 = (w : ℝ) := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le]; norm_num
    have hr8 : r ^ 8 = Real.sqrt (w : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le]; norm_num
    have hb_eq : bFn w = r⁻¹ := by dsimp [bFn, r]; rw [Real.rpow_neg hw_pos.le]
    have heps_eq : epsFn w = (r ^ 4)⁻¹ := by
      dsimp [epsFn, r]; rw [Real.rpow_neg hw_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le]; norm_num
    have hb_pos : 0 < bFn w := by rw [hb_eq]; positivity
    have hb_le_half : bFn w ≤ 1 / 2 := by
      rw [hb_eq]; exact (inv_le_comm₀ hr_pos (by norm_num)).2 (by linarith)
    have heps_pos : 0 < epsFn w := by rw [heps_eq]; positivity
    have heps_le_half : epsFn w ≤ 1 / 2 := by
      rw [heps_eq]
      have hr4_ge2 : (2 : ℝ) ≤ r ^ 4 :=
        le_trans (by norm_num : (2 : ℝ) ≤ 4 ^ 4) (pow_le_pow_left₀ (by norm_num) hr_ge4 4)
      exact (inv_le_comm₀ (pow_pos hr_pos 4) (by norm_num)).2 (by linarith)
    have hlogw_le : Real.log (w : ℝ) ≤ 16 * r := by
      have h1 : Real.log r ≤ r := by linarith [Real.log_le_sub_one_of_pos hr_pos]
      have h2 : Real.log (w : ℝ) = 16 * Real.log r := by rw [← hr16, Real.log_pow]; norm_num
      linarith
    set D : ℕ := Nat.sqrt w
    have hD_le : (D : ℝ) ≤ r ^ 8 := by
      rw [hr8]
      have hsq_le : (D : ℝ) ^ 2 ≤ (w : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le w
      exact (Real.le_sqrt (Nat.cast_nonneg D) hw_pos.le).2 hsq_le
    have hD_ge : r ^ 8 / 2 ≤ (D : ℝ) := by
      have hlt : w < (D + 1) * (D + 1) := Nat.lt_succ_sqrt w
      have hlt_r : (w : ℝ) < ((D : ℝ) + 1) ^ 2 := by
        have : (w : ℝ) < ((D + 1 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        push_cast at this; linarith
      have hsq_lt : r ^ 8 < (D : ℝ) + 1 := by
        have hsq : (r ^ 8) ^ 2 < ((D : ℝ) + 1) ^ 2 := by
          rw [show (r ^ 8) ^ 2 = r ^ 16 by ring, hr16]; exact hlt_r
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have hr8_ge2 : (2 : ℝ) ≤ r ^ 8 :=
        le_trans (by norm_num : (2 : ℝ) ≤ 4 ^ 8) (pow_le_pow_left₀ (by norm_num) hr_ge4 8)
      linarith
    have hD_pos : 0 < D := by
      have hr8_pos : (0 : ℝ) < r ^ 8 := pow_pos hr_pos 8
      have : (0 : ℝ) < (D : ℝ) := by linarith
      exact_mod_cast this
    have hD_le_w : D ≤ w := Nat.sqrt_le_self w
    let lw : ℕ := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
    have hlw_le : (lw : ℝ) ≤ 16 * (K : ℝ) * r + 1 := by
      have hlog_nn : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w))
      have h1 : (lw : ℝ) < (K : ℝ) * Real.log (w : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (K : ℝ) * Real.log (w : ℝ) ≤ (K : ℝ) * (16 * r) :=
        mul_le_mul_of_nonneg_left hlogw_le (Nat.cast_nonneg K)
      linarith
    have hlw_le_w : lw ≤ w := by
      have hK_le : (K : ℝ) + 1 ≤ r := by
        have h1 : 32 * ((K : ℝ) + 1) / c0 ≤ A_big :=
          le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
        have hc0_le : c0 ≤ 1 := by
          dsimp [c0]; have : Real.exp (-(y1 + 1)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith); linarith
        have : 32 * ((K : ℝ) + 1) ≤ r := by
          have hmul := (div_le_iff₀ hc0).1 (le_trans h1 hr_ge_Abig)
          have hr_c0 : r * c0 ≤ r * 1 := mul_le_mul_of_nonneg_left hc0_le hr_pos.le
          linarith
        linarith
      have : (lw : ℝ) ≤ (w : ℝ) := by
        rw [← hr16]
        have hr14 : (17 : ℝ) ≤ r ^ 14 :=
          le_trans (by norm_num : (17 : ℝ) ≤ 4 ^ 14) (pow_le_pow_left₀ (by norm_num) hr_ge4 14)
        have hr2_16 : 17 * r ^ 2 ≤ r ^ 16 := by
          have := mul_le_mul_of_nonneg_right hr14 (pow_nonneg hr_pos.le 2)
          linarith [show r ^ 14 * r ^ 2 = r ^ 16 by ring]
        have hr2_ge1 : (1 : ℝ) ≤ r ^ 2 :=
          le_trans (by norm_num : (1 : ℝ) ≤ 4 ^ 2) (pow_le_pow_left₀ (by norm_num) hr_ge4 2)
        have hKr : (K : ℝ) * r ≤ r ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
        linarith
      exact_mod_cast this
    let j0 : ℕ := Nat.ceil ((D : ℝ) * Real.exp (-(z + bFn w / 2)))
    have hj0_ge : (D : ℝ) * Real.exp (-(z + bFn w / 2)) ≤ (j0 : ℝ) := Nat.le_ceil _
    have hj0_lt : (j0 : ℝ) < (D : ℝ) * Real.exp (-(z + bFn w / 2)) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hj0_le_D : j0 ≤ D := by
      apply Nat.ceil_le.2
      exact mul_le_of_le_one_right (Nat.cast_nonneg D) (Real.exp_le_one_iff.2 (by linarith))
    have hone_sub_exp : bFn w / 4 ≤ 1 - Real.exp (-(bFn w / 2)) := by
      set u := bFn w / 2
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 / 4 := by dsimp [u]; linarith
      have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have h2 : Real.exp (-u) * (1 + u) ≤ 1 := by
        calc Real.exp (-u) * (1 + u) ≤ Real.exp (-u) * Real.exp u :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h3 : (1 : ℝ) ≤ (1 - u / 2) * (1 + u) := by
        nlinarith [show (1 - u / 2) * (1 + u) = 1 + u / 2 - u ^ 2 / 2 by ring]
      have h4 : Real.exp (-u) ≤ 1 - u / 2 := le_of_mul_le_mul_right (le_trans h2 h3) (by linarith)
      dsimp [u] at h4; linarith
    have hexp_z_ge : Real.exp (-(y1 + 1)) ≤ Real.exp (-(z + bFn w / 2)) :=
      Real.exp_le_exp.2 (by linarith)
    have hgap_prod : c0 * r ^ 7 ≤ (D : ℝ) * Real.exp (-(z + bFn w / 2)) * (bFn w / 4) := by
      have h1 : r ^ 8 / 2 * Real.exp (-(y1 + 1)) * (bFn w / 4) = c0 * r ^ 7 := by
        rw [hb_eq]; dsimp [c0]; field_simp [hr_pos.ne']; ring
      rw [← h1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hD_ge hexp_z_ge (Real.exp_nonneg _) (by positivity)) (by positivity)
    have hlw_small : (lw : ℝ) + 1 ≤ (c0 / 2) * r ^ 7 := by
      have hA1 : 32 * ((K : ℝ) + 1) / c0 ≤ r :=
        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr_ge_Abig))
      have hK_bd : 32 * ((K : ℝ) + 1) ≤ c0 * r := by linarith [(div_le_iff₀ hc0).1 hA1]
      have h1 : (lw : ℝ) + 1 ≤ 16 * ((K : ℝ) + 1) * r := by
        have hr1 : (2 : ℝ) ≤ 16 * r := by linarith
        linarith [show 16 * ((K : ℝ) + 1) * r = 16 * (K : ℝ) * r + 16 * r by ring]
      have h2 : 16 * ((K : ℝ) + 1) * r ≤ (c0 / 2) * r ^ 2 := by
        have := mul_le_mul_of_nonneg_right hK_bd hr_pos.le
        linarith [show 16 * ((K : ℝ) + 1) * r = (32 * ((K : ℝ) + 1) * r) / 2 by ring,
                  show (c0 / 2) * r ^ 2 = (c0 * r * r) / 2 by ring]
      have hr2_le : r ^ 2 ≤ r ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : (c0 / 2) * r ^ 2 ≤ (c0 / 2) * r ^ 7 := mul_le_mul_of_nonneg_left hr2_le (by linarith)
      linarith
    have hlw_lt_j0 : lw < j0 := by
      have h1 : c0 * r ^ 7 ≤ (D : ℝ) * Real.exp (-(z + bFn w / 2)) := by
        have hle : bFn w / 4 ≤ 1 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hle
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (Real.exp_nonneg (-(z + bFn w / 2))))
        linarith
      have : (lw : ℝ) < (j0 : ℝ) := by linarith
      exact_mod_cast this
    have hlw_lt_D : lw < D := lt_of_lt_of_le hlw_lt_j0 hj0_le_D
    have hQ_low : ∀ E : ℝ, 0 ≤ E → E ≤ z →
        1 - epsFn w ≤ binomFilter D j0 (Real.exp (-E)) := by
      intro E hE0 hEz
      set x := Real.exp (-E)
      have hx0 : 0 ≤ x := Real.exp_nonneg _
      have hx1 : x ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hDx_sub : (c0 / 2) * r ^ 7 ≤ (D : ℝ) * x - (j0 : ℝ) := by
        have hx_ge : Real.exp (-z) ≤ x := Real.exp_le_exp.2 (by linarith)
        have hdiff_exp : Real.exp (-(z + bFn w / 2)) * (bFn w / 4) ≤ Real.exp (-z) - Real.exp (-(z + bFn w / 2)) := by
          have heq : Real.exp (-z) - Real.exp (-(z + bFn w / 2)) =
              Real.exp (-z) * (1 - Real.exp (-(bFn w / 2))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
          rw [heq]
          exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) hone_sub_exp (by positivity) (Real.exp_nonneg _)
        have h1 : c0 * r ^ 7 ≤ (D : ℝ) * (Real.exp (-z) - Real.exp (-(z + bFn w / 2))) := by
          calc c0 * r ^ 7 ≤ (D : ℝ) * Real.exp (-(z + bFn w / 2)) * (bFn w / 4) := hgap_prod
            _ = (D : ℝ) * (Real.exp (-(z + bFn w / 2)) * (bFn w / 4)) := by ring
            _ ≤ (D : ℝ) * (Real.exp (-z) - Real.exp (-(z + bFn w / 2))) :=
                mul_le_mul_of_nonneg_left hdiff_exp (Nat.cast_nonneg D)
        have h1_le : 1 ≤ (c0 / 2) * r ^ 7 := by linarith [Nat.cast_nonneg (α := ℝ) lw]
        have hDx_ge : (D : ℝ) * Real.exp (-z) ≤ (D : ℝ) * x :=
          mul_le_mul_of_nonneg_left hx_ge (Nat.cast_nonneg D)
        linarith
      have htail := (binom_filter_hoeffding_tails_proof D j0 lw x hx0 hx1).1 hD_pos
        (by linarith [mul_pos hc0 (pow_pos hr_pos 7)])
      have hexp_arg : (c0 ^ 2 / 2) * r ^ 6 ≤ 2 * ((D : ℝ) * x - (j0 : ℝ)) ^ 2 / (D : ℝ) := by
        have hD_rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD_pos
        rw [le_div_iff₀ hD_rpos]
        have hsq : ((c0 / 2) * r ^ 7) ^ 2 ≤ ((D : ℝ) * x - (j0 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hDx_sub 2
        calc (c0 ^ 2 / 2) * r ^ 6 * (D : ℝ)
            ≤ (c0 ^ 2 / 2) * r ^ 6 * r ^ 8 := mul_le_mul_of_nonneg_left hD_le (by positivity)
          _ = 2 * ((c0 / 2) * r ^ 7) ^ 2 := by ring
          _ ≤ 2 * ((D : ℝ) * x - (j0 : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      have hbound_eps : Real.exp (-(2 * ((D : ℝ) * x - (j0 : ℝ)) ^ 2 / (D : ℝ))) ≤ epsFn w := by
        rw [heps_eq]
        have hA3 : 1 / (c0 ^ 2 / 4) ≤ r :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr_ge_A3))
        have hr4_le : r ^ 4 ≤ (c0 ^ 2 / 2) * r ^ 6 := by
          have h1 : 1 ≤ r * (c0 ^ 2 / 4) := (div_le_iff₀ (by positivity)).1 hA3
          have h2 : r ^ 4 ≤ r ^ 5 * (c0 ^ 2 / 4) := by
            have := mul_le_mul_of_nonneg_left h1 (pow_nonneg hr_pos.le 4)
            linarith [show r ^ 4 * (r * (c0 ^ 2 / 4)) = r ^ 5 * (c0 ^ 2 / 4) by ring]
          have h3 : r ^ 5 ≤ r ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
          have h4 : r ^ 5 * (c0 ^ 2 / 4) ≤ r ^ 6 * (c0 ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
          linarith [show (c0 ^ 2 / 2) * r ^ 6 = 2 * (r ^ 6 * (c0 ^ 2 / 4)) by ring,
                    mul_nonneg (pow_nonneg hr_pos.le 6) (show 0 ≤ c0 ^ 2 / 4 by positivity)]
        have hpos_exp : r ^ 4 ≤ Real.exp (2 * ((D : ℝ) * x - (j0 : ℝ)) ^ 2 / (D : ℝ)) := by
          calc r ^ 4 ≤ (c0 ^ 2 / 2) * r ^ 6 := hr4_le
            _ ≤ 2 * ((D : ℝ) * x - (j0 : ℝ)) ^ 2 / (D : ℝ) := hexp_arg
            _ ≤ Real.exp (2 * ((D : ℝ) * x - (j0 : ℝ)) ^ 2 / (D : ℝ)) := by
                linarith [Real.add_one_le_exp (2 * ((D : ℝ) * x - (j0 : ℝ)) ^ 2 / (D : ℝ))]
        rw [Real.exp_neg]
        exact inv_anti₀ (pow_pos hr_pos 4) hpos_exp
      have hneg_eq : -2 * ((D : ℝ) * x - (j0 : ℝ)) ^ 2 / (D : ℝ) =
          -(2 * ((D : ℝ) * x - (j0 : ℝ)) ^ 2 / (D : ℝ)) := by ring
      rw [hneg_eq] at htail
      linarith
    have hQ_high : ∀ E : ℝ, z + bFn w ≤ E →
        binomFilter D j0 (Real.exp (-E)) ≤ epsFn w * Real.exp (-(lw : ℝ) * E) := by
      intro E hEz
      set x := Real.exp (-E)
      have hx0 : 0 ≤ x := Real.exp_nonneg _
      have hx1 : x ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have hmean_gap : (c0 / 2) * r ^ 7 ≤ ((j0 - lw : ℕ) : ℝ) - ((D - lw : ℕ) : ℝ) * x := by
        rw [Nat.cast_sub (le_of_lt hlw_lt_j0), Nat.cast_sub (le_of_lt hlw_lt_D)]
        have hx_le : x ≤ Real.exp (-(z + bFn w)) := Real.exp_le_exp.2 (by linarith)
        have hdiff_exp : Real.exp (-(z + bFn w / 2)) * (bFn w / 4) ≤
            Real.exp (-(z + bFn w / 2)) - Real.exp (-(z + bFn w)) := by
          have heq : Real.exp (-(z + bFn w / 2)) - Real.exp (-(z + bFn w)) =
              Real.exp (-(z + bFn w / 2)) * (1 - Real.exp (-(bFn w / 2))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left hone_sub_exp (Real.exp_nonneg _)
        have h1 : c0 * r ^ 7 ≤ (D : ℝ) * (Real.exp (-(z + bFn w / 2)) - Real.exp (-(z + bFn w))) := by
          calc c0 * r ^ 7 ≤ (D : ℝ) * Real.exp (-(z + bFn w / 2)) * (bFn w / 4) := hgap_prod
            _ = (D : ℝ) * (Real.exp (-(z + bFn w / 2)) * (bFn w / 4)) := by ring
            _ ≤ (D : ℝ) * (Real.exp (-(z + bFn w / 2)) - Real.exp (-(z + bFn w))) :=
                mul_le_mul_of_nonneg_left hdiff_exp (Nat.cast_nonneg D)
        have h2 : (D : ℝ) * x ≤ (D : ℝ) * Real.exp (-(z + bFn w)) :=
          mul_le_mul_of_nonneg_left hx_le (Nat.cast_nonneg D)
        have h3 : 0 ≤ (lw : ℝ) * x := mul_nonneg (Nat.cast_nonneg lw) hx0
        linarith
      have htail := (binom_filter_hoeffding_tails_proof D j0 lw x hx0 hx1).2
        hlw_lt_D (le_of_lt hlw_lt_j0) hj0_le_D (by linarith [mul_pos hc0 (pow_pos hr_pos 7)])
      have hch_le : (Nat.choose D lw : ℝ) ≤ Real.exp ((lw : ℝ) * Real.log (w : ℝ)) := by
        have hnat_D : (Nat.choose D lw : ℝ) ≤ (D : ℝ) ^ lw :=
          le_trans (Nat.choose_le_pow_div lw D)
            (div_le_self (pow_nonneg (Nat.cast_nonneg D) lw) (by exact_mod_cast Nat.factorial_pos lw))
        have hnat_r : (Nat.choose D lw : ℝ) ≤ (w : ℝ) ^ lw :=
          le_trans hnat_D (pow_le_pow_left₀ (Nat.cast_nonneg D) (Nat.cast_le.2 hD_le_w) lw)
        calc (Nat.choose D lw : ℝ) ≤ (w : ℝ) ^ lw := hnat_r
          _ = Real.exp ((lw : ℝ) * Real.log (w : ℝ)) := by rw [Real.exp_nat_mul, Real.exp_log hw_pos]
      have hquad_ge : (c0 ^ 2 / 2) * r ^ 6 ≤
          2 * (((j0 - lw : ℕ) : ℝ) - ((D - lw : ℕ) : ℝ) * x) ^ 2 / ((D - lw : ℕ) : ℝ) := by
        have hDml_pos : (0 : ℝ) < ((D - lw : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
        have hDml_le : ((D - lw : ℕ) : ℝ) ≤ r ^ 8 := le_trans (Nat.cast_le.2 (Nat.sub_le D lw)) hD_le
        rw [le_div_iff₀ hDml_pos]
        have hsq : ((c0 / 2) * r ^ 7) ^ 2 ≤ (((j0 - lw : ℕ) : ℝ) - ((D - lw : ℕ) : ℝ) * x) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmean_gap 2
        calc (c0 ^ 2 / 2) * r ^ 6 * ((D - lw : ℕ) : ℝ)
            ≤ (c0 ^ 2 / 2) * r ^ 6 * r ^ 8 := mul_le_mul_of_nonneg_left hDml_le (by positivity)
          _ = 2 * ((c0 / 2) * r ^ 7) ^ 2 := by ring
          _ ≤ 2 * (((j0 - lw : ℕ) : ℝ) - ((D - lw : ℕ) : ℝ) * x) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by norm_num)
      have hlwlog_le : (lw : ℝ) * Real.log (w : ℝ) ≤ (c0 ^ 2 / 4) * r ^ 6 := by
        have hA2 : (32 * (K : ℝ) + 4) * 16 / (c0 ^ 2 / 4) ≤ r :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr_ge_A2)
        have h1 : (32 * (K : ℝ) + 4) * 16 ≤ r * (c0 ^ 2 / 4) := (div_le_iff₀ (by positivity)).1 hA2
        have h2 : (lw : ℝ) ≤ (32 * (K : ℝ) + 4) * r := by
          have hKr : 0 ≤ (K : ℝ) * r := mul_nonneg (Nat.cast_nonneg K) hr_pos.le
          linarith
        have h3 : (lw : ℝ) * Real.log (w : ℝ) ≤ (32 * (K : ℝ) + 4) * r * (16 * r) :=
          mul_le_mul h2 hlogw_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w))) (by positivity)
        have h4 : (32 * (K : ℝ) + 4) * r * (16 * r) = ((32 * (K : ℝ) + 4) * 16) * r ^ 2 := by ring
        have h5 : ((32 * (K : ℝ) + 4) * 16) * r ^ 2 ≤ (c0 ^ 2 / 4) * r ^ 3 := by
          have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr_pos.le 2)
          linarith [show r * (c0 ^ 2 / 4) * r ^ 2 = (c0 ^ 2 / 4) * r ^ 3 by ring]
        have hr3_le : r ^ 3 ≤ r ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h6 : (c0 ^ 2 / 4) * r ^ 3 ≤ (c0 ^ 2 / 4) * r ^ 6 :=
          mul_le_mul_of_nonneg_left hr3_le (by positivity)
        linarith
      have hcomb_eps : (Nat.choose D lw : ℝ) *
          Real.exp (-2 * (((j0 - lw : ℕ) : ℝ) - ((D - lw : ℕ) : ℝ) * x) ^ 2 / ((D - lw : ℕ) : ℝ)) ≤
          epsFn w := by
        have hneg_eq : -2 * (((j0 - lw : ℕ) : ℝ) - ((D - lw : ℕ) : ℝ) * x) ^ 2 / ((D - lw : ℕ) : ℝ) =
            -(2 * (((j0 - lw : ℕ) : ℝ) - ((D - lw : ℕ) : ℝ) * x) ^ 2 / ((D - lw : ℕ) : ℝ)) := by ring
        rw [hneg_eq]
        have hprod1 : (Nat.choose D lw : ℝ) *
            Real.exp (-(2 * (((j0 - lw : ℕ) : ℝ) - ((D - lw : ℕ) : ℝ) * x) ^ 2 / ((D - lw : ℕ) : ℝ))) ≤
            Real.exp (-((c0 ^ 2 / 4) * r ^ 6)) := by
          calc _ ≤ Real.exp ((lw : ℝ) * Real.log (w : ℝ)) *
                Real.exp (-(2 * (((j0 - lw : ℕ) : ℝ) - ((D - lw : ℕ) : ℝ) * x) ^ 2 / ((D - lw : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right hch_le (Real.exp_nonneg _)
            _ = Real.exp ((lw : ℝ) * Real.log (w : ℝ) -
                  2 * (((j0 - lw : ℕ) : ℝ) - ((D - lw : ℕ) : ℝ) * x) ^ 2 / ((D - lw : ℕ) : ℝ)) :=
                (Real.exp_add _ _).symm
            _ ≤ Real.exp (-((c0 ^ 2 / 4) * r ^ 6)) := Real.exp_le_exp.2 (by linarith)
        refine le_trans hprod1 ?_
        rw [heps_eq, Real.exp_neg]
        have hA3 : 1 / (c0 ^ 2 / 4) ≤ r :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr_ge_A3))
        have h1 : 1 ≤ r * (c0 ^ 2 / 4) := (div_le_iff₀ (by positivity)).1 hA3
        have hr4_le : r ^ 4 ≤ (c0 ^ 2 / 4) * r ^ 6 := by
          have h2 : r ^ 4 ≤ (c0 ^ 2 / 4) * r ^ 5 := by
            have := mul_le_mul_of_nonneg_left h1 (pow_nonneg hr_pos.le 4)
            linarith [show r ^ 4 * (r * (c0 ^ 2 / 4)) = (c0 ^ 2 / 4) * r ^ 5 by ring]
          have h3 : r ^ 5 ≤ r ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
          exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity))
        exact inv_anti₀ (pow_pos hr_pos 4)
          (le_trans hr4_le (by linarith [Real.add_one_le_exp ((c0 ^ 2 / 4) * r ^ 6)]))
      have hxlw : x ^ lw = Real.exp (-(lw : ℝ) * E) := by
        dsimp [x]; rw [← Real.exp_nat_mul]; congr 1; ring
      calc binomFilter D j0 x
          ≤ (Nat.choose D lw : ℝ) * x ^ lw *
              Real.exp (-2 * (((j0 - lw : ℕ) : ℝ) - ((D - lw : ℕ) : ℝ) * x) ^ 2 / ((D - lw : ℕ) : ℝ)) := htail
        _ = ((Nat.choose D lw : ℝ) *
              Real.exp (-2 * (((j0 - lw : ℕ) : ℝ) - ((D - lw : ℕ) : ℝ) * x) ^ 2 / ((D - lw : ℕ) : ℝ))) *
              x ^ lw := by ring
        _ ≤ epsFn w * x ^ lw := mul_le_mul_of_nonneg_right hcomb_eps (pow_nonneg hx0 lw)
        _ = epsFn w * Real.exp (-(lw : ℝ) * E) := by rw [hxlw]
    have hspec_err : (3 : ℝ) ^ D * (600 * Real.exp (-c_tr * (w : ℝ))) ≤ epsFn w := by
      have hA2_log : 2 * Real.log 3 / c_tr ≤ r := le_trans (le_max_left _ _) hr_ge_A2
      have hA2_c : 1200 / c_tr ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr_ge_A2)
      have h3D_le : (3 : ℝ) ^ D ≤ Real.exp ((c_tr / 2) * (w : ℝ)) := by
        have h1 : (3 : ℝ) ^ D = Real.exp ((D : ℝ) * Real.log 3) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [h1]
        apply Real.exp_le_exp.2
        have h2 : 2 * Real.log 3 ≤ r * c_tr := (div_le_iff₀ hc_tr).1 hA2_log
        have h3 : (D : ℝ) * Real.log 3 ≤ r ^ 8 * Real.log 3 :=
          mul_le_mul_of_nonneg_right hD_le (Real.log_nonneg (by norm_num))
        have h3b : r ^ 8 * Real.log 3 ≤ (c_tr / 2) * r ^ 9 := by
          have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hr_pos.le 8)
          linarith [show r ^ 8 * (2 * Real.log 3) = 2 * (r ^ 8 * Real.log 3) by ring,
                    show r ^ 8 * (r * c_tr) = 2 * ((c_tr / 2) * r ^ 9) by ring]
        have h4 : r ^ 9 ≤ r ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
        rw [← hr16]
        exact le_trans h3 (le_trans h3b (mul_le_mul_of_nonneg_left h4 (by linarith)))
      have hprod : (3 : ℝ) ^ D * (600 * Real.exp (-c_tr * (w : ℝ))) ≤
          600 * Real.exp (-((c_tr / 2) * (w : ℝ))) := by
        calc (3 : ℝ) ^ D * (600 * Real.exp (-c_tr * (w : ℝ)))
            ≤ Real.exp ((c_tr / 2) * (w : ℝ)) * (600 * Real.exp (-c_tr * (w : ℝ))) :=
              mul_le_mul_of_nonneg_right h3D_le (by positivity)
          _ = 600 * (Real.exp ((c_tr / 2) * (w : ℝ)) * Real.exp (-c_tr * (w : ℝ))) := by ring
          _ = 600 * Real.exp (-((c_tr / 2) * (w : ℝ))) := by rw [← Real.exp_add]; congr 2; ring
      refine le_trans hprod ?_
      rw [heps_eq, Real.exp_neg]
      have h1 : 1200 ≤ r * c_tr := (div_le_iff₀ hc_tr).1 hA2_c
      have h2 : 600 * r ^ 4 ≤ (c_tr / 2) * (w : ℝ) := by
        rw [← hr16]
        have h2a : 600 * r ^ 4 ≤ (c_tr / 2) * r ^ 5 := by
          have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr_pos.le 4)
          linarith [show r * c_tr * r ^ 4 = 2 * ((c_tr / 2) * r ^ 5) by ring]
        have hr5 : r ^ 5 ≤ r ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
        exact le_trans h2a (mul_le_mul_of_nonneg_left hr5 (by linarith))
      have h3 : 600 * r ^ 4 ≤ Real.exp ((c_tr / 2) * (w : ℝ)) :=
        le_trans h2 (by linarith [Real.add_one_le_exp ((c_tr / 2) * (w : ℝ))])
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have := mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 (pow_nonneg hr_pos.le 4))
      have hsimp : 600 * r ^ 4 * (r ^ 4)⁻¹ = 600 := by field_simp [(pow_pos hr_pos 4).ne']
      linarith
    have h2w : 1 ≤ 2 * w := by omega
    have htr_lw := h_tr w k w w hw hw hw_tr' hk_tr' hlw_le_w (by omega) hlw_le_w (by omega) (lw : ℝ) le_rfl
    have htr_le2 : (T.spec k w w hw hw).traceAt (lw : ℝ) ≤ 2 := by
      have : Real.exp (-c_tr * (lw : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc_tr.le) (Nat.cast_nonneg lw))
      linarith [htr_lw.2]
    exact doubling_filter_step_abstract (T.spec k w w hw hw) (T.spec k (2 * w) (2 * w) h2w h2w)
      D j0 lw γ z (bFn w) (epsFn w) (600 * Real.exp (-c_tr * (w : ℝ)))
      hγ0 (by linarith) hb_pos.le (lt_of_le_of_lt hz_ub hy1_lt_2γ)
      heps_pos heps_le_half (by positivity) hspec_err
      (h_gap k w hw hk_gap' hw_gap') hQ_low hQ_high
      (fun t htl htu => h_quartic k w t hw hk_tr' hw_q'
        (le_trans (le_of_lt hlw_lt_j0) htl) (le_trans htu hD_le_w))
      htr_lw.1 htr_le2

/-! ### Theorem 4.1: Torus state count `N_{R_k, w}(y) ≤ C_y w²` -/

theorem torus_state_count_proof {reg : Regime} {seq : RegimeSequence reg}
    (T : TorusCountSystem reg seq) (y : ℝ)
    (hy0 : 0 < y) (hy2m : y < 2 * T.m) :
    ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
      ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
        ((T.spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
          C_y * ((2 ^ j : ℕ) : ℝ) ^ 2 := by
  rcases cylinder_trace_bound_proof T with ⟨K, c_tr, w_tr, k_tr, hK1, hc_tr, h_tr⟩
  let y1 : ℝ := (y + 2 * T.m) / 2
  have hy_lt_y1 : y < y1 := by dsimp [y1]; linarith
  have hy1_lt_2m : y1 < 2 * T.m := by dsimp [y1]; linarith
  let γ : ℝ := (y1 + 2 * T.m) / 4
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγm : γ < T.m := by dsimp [γ]; linarith
  have hy1_lt_2γ : y1 < 2 * γ := by dsimp [γ]; linarith
  rcases cylinder_sharp_gap_proof T γ hγ0 hγm with ⟨k_gap, w_gap, h_gap⟩
  rcases torus_quartic_trace_bound T hK1 hc_tr h_tr with ⟨w_q, h_quartic⟩
  rcases torus_doubling_step T hc_tr hy0 hy_lt_y1 hγ0 hy1_lt_2γ h_tr h_gap h_quartic with ⟨w_step, h_step⟩
  let bFn : ℕ → ℝ := fun w => (w : ℝ) ^ (-(1 / 16 : ℝ))
  let epsFn : ℕ → ℝ := fun w => (w : ℝ) ^ (-(1 / 4 : ℝ))
  let rb : ℝ := (2 : ℝ) ^ (-(1 / 16 : ℝ))
  let re : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hrb0 : 0 < rb := Real.rpow_pos_of_pos (by norm_num) _
  have hrb1 : rb < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hre0 : 0 < re := Real.rpow_pos_of_pos (by norm_num) _
  have hre1 : re < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hex_jb : ∃ j_base : ℕ,
      max (max w_tr (max w_step 4)) (Nat.ceil ((4 * (K : ℝ)) ^ 2) + 4) ≤ 2 ^ j_base ∧
      bFn (2 ^ j_base) / (1 - rb) ≤ y1 - y ∧
      15 * epsFn (2 ^ j_base) / (1 - re) ≤ 1 := by
    obtain ⟨j1, hj1⟩ := exists_pow_gt' (show (1 : ℝ) < 2 by norm_num)
      ((max (max w_tr (max w_step 4)) (Nat.ceil ((4 * (K : ℝ)) ^ 2) + 4) : ℕ) : ℝ)
    have hrb_inv : 1 < rb⁻¹ := (one_lt_inv₀ hrb0).2 hrb1
    obtain ⟨j2, hj2⟩ := exists_pow_gt' hrb_inv (1 / ((y1 - y) * (1 - rb)))
    have hre_inv : 1 < re⁻¹ := (one_lt_inv₀ hre0).2 hre1
    obtain ⟨j3, hj3⟩ := exists_pow_gt' hre_inv (15 / (1 - re))
    let jb := max j1 (max j2 j3)
    refine ⟨jb, ?_, ?_, ?_⟩
    · have h2j : (2 : ℝ) ^ j1 ≤ (2 : ℝ) ^ jb := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
      have : ((max (max w_tr (max w_step 4)) (Nat.ceil ((4 * (K : ℝ)) ^ 2) + 4) : ℕ) : ℝ) ≤ ((2 ^ jb : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; linarith
      exact_mod_cast this
    · have hb_pow : bFn (2 ^ jb) = rb ^ jb := by
        dsimp [bFn, rb]
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) jb,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (jb : ℝ),
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      rw [hb_pow, div_le_iff₀ (by linarith)]
      have hge : (rb⁻¹) ^ j2 ≤ (rb⁻¹) ^ jb := pow_le_pow_right₀ hrb_inv.le (le_trans (le_max_left _ _) (le_max_right _ _))
      have hgt : 1 / ((y1 - y) * (1 - rb)) < (rb ^ jb)⁻¹ := by rw [← inv_pow]; linarith
      have hpos_prod : 0 < (y1 - y) * (1 - rb) := mul_pos (by linarith) (by linarith)
      have h1 := (div_lt_iff₀ hpos_prod).1 hgt
      have h2 := mul_lt_mul_of_pos_left h1 (pow_pos hrb0 jb)
      have hsimp : rb ^ jb * ((rb ^ jb)⁻¹ * ((y1 - y) * (1 - rb))) = (y1 - y) * (1 - rb) := by
        field_simp [(pow_pos hrb0 jb).ne']
      linarith
    · have he_pow : epsFn (2 ^ jb) = re ^ jb := by
        dsimp [epsFn, re]
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) jb,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (jb : ℝ),
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      rw [he_pow, div_le_iff₀ (by linarith)]
      have hge : (re⁻¹) ^ j3 ≤ (re⁻¹) ^ jb := pow_le_pow_right₀ hre_inv.le (le_trans (le_max_right _ _) (le_max_right _ _))
      have hgt : 15 / (1 - re) < (re ^ jb)⁻¹ := by rw [← inv_pow]; linarith
      have h1 := (div_lt_iff₀ (by linarith : 0 < 1 - re)).1 hgt
      have h2 := mul_lt_mul_of_pos_left h1 (pow_pos hre0 jb)
      have hsimp : re ^ jb * ((re ^ jb)⁻¹ * (1 - re)) = 1 - re := by
        field_simp [(pow_pos hre0 jb).ne']
      linarith
  rcases hex_jb with ⟨j_base, hjb_w, hjb_b, hjb_e⟩
  let w0 : ℕ := 2 ^ j_base
  let lw0 : ℕ := Nat.ceil ((K : ℝ) * Real.log (w0 : ℝ))
  let C_y : ℝ := 2 * Real.exp (1 + (lw0 : ℝ) * y1) / ((w0 : ℝ) ^ 2)
  have hw0_pos : (0 : ℝ) < (w0 : ℝ) := by positivity
  have hCy_pos : 0 < C_y := by dsimp [C_y]; positivity
  refine ⟨C_y, max k_tr k_gap, w0, hCy_pos, ?_⟩
  intro k j hk hj_ge
  have hj_le : j_base ≤ j := by
    by_contra hlt
    push Not at hlt
    have hpow_lt : 2 ^ j < 2 ^ j_base := Nat.pow_lt_pow_right (by norm_num) hlt
    exact not_lt_of_ge hj_ge hpow_lt
  set d := j - j_base
  have hj_eq : j = j_base + d := by omega
  let Nseq : ℕ → ℝ → ℝ := fun n z =>
    ((T.spec k (2 ^ (j_base + n)) (2 ^ (j_base + n)) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount z : ℝ)
  let bseq : ℕ → ℝ := fun n => bFn (2 ^ (j_base + n))
  let eseq : ℕ → ℝ := fun n => 15 * epsFn (2 ^ (j_base + n))
  have hbseq_eq : ∀ n : ℕ, bseq n = bFn w0 * rb ^ n := by
    intro n
    dsimp [bseq, bFn, w0, rb]
    rw [pow_add, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    congr 1
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) n,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (n : ℝ),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have heseq_eq : ∀ n : ℕ, eseq n = 15 * epsFn w0 * re ^ n := by
    intro n
    dsimp [eseq, epsFn, w0, re]
    rw [pow_add, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hpow : ((2 ^ n : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) = ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) n,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (n : ℝ),
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hpow]; ring
  have hgeom_le : ∀ (q : ℝ) (n : ℕ), 0 ≤ q → q < 1 →
      (∑ i ∈ Finset.range n, q ^ i) ≤ 1 / (1 - q) := by
    intro q n hq0 hq1
    rw [geom_sum_eq hq1.ne]
    have h1 : (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) := by
      field_simp [sub_ne_zero.2 hq1.ne, sub_ne_zero.2 hq1.ne']; ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 n]) (by linarith)
  have hiter := dyadic_count_iteration_proof Nseq bseq eseq y y1 1
    (fun n z => Nat.cast_nonneg _)
    (fun n z1 z2 hz => by
      classical
      dsimp [Nseq, TransferSpectrum.eigCount]
      exact_mod_cast Finset.card_le_card (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        linarith))
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun n => mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun n => by
      simp_rw [hbseq_eq, ← Finset.mul_sum]
      calc bFn w0 * ∑ i ∈ Finset.range n, rb ^ i
          ≤ bFn w0 * (1 / (1 - rb)) := mul_le_mul_of_nonneg_left (hgeom_le rb n hrb0.le hrb1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = bFn w0 / (1 - rb) := by ring
        _ ≤ y1 - y := hjb_b)
    (fun n => by
      simp_rw [heseq_eq, ← Finset.mul_sum]
      calc 15 * epsFn w0 * ∑ i ∈ Finset.range n, re ^ i
          ≤ 15 * epsFn w0 * (1 / (1 - re)) :=
            mul_le_mul_of_nonneg_left (hgeom_le re n hre0.le hre1) (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ = 15 * epsFn w0 / (1 - re) := by ring
        _ ≤ 1 := hjb_e)
    (fun n z hz1 hz2 => by
      dsimp [Nseq, bseq, eseq]
      have hpow_ge : 1 ≤ 2 ^ (j_base + n) := Nat.one_le_two_pow
      have h2pow_ge : 1 ≤ 2 * 2 ^ (j_base + n) := by omega
      have hpow_succ : 2 ^ (j_base + (n + 1)) = 2 * 2 ^ (j_base + n) := by
        rw [← Nat.add_assoc, pow_succ, mul_comm]
      have hspec_eq_aux : ∀ {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b), a = b →
          (T.spec k a a ha ha).eigCount z = (T.spec k b b hb hb).eigCount z := by
        intro a b ha hb hab; subst hab; rfl
      have hspec_eq : ((T.spec k (2 ^ (j_base + (n + 1))) (2 ^ (j_base + (n + 1)))
          Nat.one_le_two_pow Nat.one_le_two_pow).eigCount z : ℝ) =
          ((T.spec k (2 * 2 ^ (j_base + n)) (2 * 2 ^ (j_base + n))
            h2pow_ge h2pow_ge).eigCount z : ℝ) := by
        exact_mod_cast hspec_eq_aux Nat.one_le_two_pow h2pow_ge hpow_succ
      rw [hspec_eq]
      have hw_ge_step : w_step ≤ 2 ^ (j_base + n) := by
        have h1 : w_step ≤ 2 ^ j_base := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hjb_w
        exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right j_base n))
      exact h_step k (2 ^ (j_base + n)) Nat.one_le_two_pow hk hw_ge_step z hz1 hz2)
    d
  have hbase_count : Nseq 0 y1 ≤ 2 * Real.exp ((lw0 : ℝ) * y1) := by
    dsimp [Nseq]
    have hw0_1 : 1 ≤ w0 := Nat.one_le_two_pow
    have hlw0_le : lw0 ≤ w0 := by
      have hw0_4 : 4 ≤ w0 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hjb_w
      have hw0_log : Nat.ceil ((4 * (K : ℝ)) ^ 2) + 4 ≤ w0 := le_trans (le_max_right _ _) hjb_w
      have hlog_le : Real.log (w0 : ℝ) ≤ 2 * Real.sqrt (w0 : ℝ) := by
        have hsqrt : 0 < Real.sqrt (w0 : ℝ) := Real.sqrt_pos.2 hw0_pos
        have h1 : Real.log (Real.sqrt (w0 : ℝ)) ≤ Real.sqrt (w0 : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos hsqrt]
        have h2 : Real.log (w0 : ℝ) = 2 * Real.log (Real.sqrt (w0 : ℝ)) := by
          rw [Real.log_sqrt hw0_pos.le]; ring
        linarith
      have hsqrt_le : 4 * (K : ℝ) ≤ Real.sqrt (w0 : ℝ) := by
        have h1 : (4 * (K : ℝ)) ^ 2 ≤ (w0 : ℝ) := by
          have := Nat.le_ceil ((4 * (K : ℝ)) ^ 2)
          have h2 : (Nat.ceil ((4 * (K : ℝ)) ^ 2) : ℝ) ≤ (w0 : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil ((4 * (K : ℝ)) ^ 2) ≤ w0)
          linarith
        exact (Real.le_sqrt (by positivity) hw0_pos.le).2 h1
      have hsq : Real.sqrt (w0 : ℝ) * Real.sqrt (w0 : ℝ) = (w0 : ℝ) := Real.mul_self_sqrt hw0_pos.le
      have hKlog : (K : ℝ) * Real.log (w0 : ℝ) ≤ (w0 : ℝ) / 2 := by
        nlinarith [Real.sqrt_nonneg (w0 : ℝ)]
      have hw4_r : (4 : ℝ) ≤ (w0 : ℝ) := by exact_mod_cast hw0_4
      have hceil_lt : (lw0 : ℝ) < (K : ℝ) * Real.log (w0 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      exact_mod_cast (show (lw0 : ℝ) ≤ (w0 : ℝ) by linarith)
    have htr0 := h_tr w0 k w0 w0 hw0_1 hw0_1
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hjb_w)
      (le_trans (le_max_left _ _) hk)
      hlw0_le (by omega) hlw0_le (by omega) (lw0 : ℝ) le_rfl
    have htr0_le2 : (T.spec k w0 w0 hw0_1 hw0_1).traceAt (lw0 : ℝ) ≤ 2 := by
      have : Real.exp (-c_tr * (lw0 : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hc_tr])
      linarith [htr0.2]
    have hmarkov := eigCount_le_traceAt_mul_exp (T.spec k w0 w0 hw0_1 hw0_1) (lw0 : ℝ) y1 (Nat.cast_nonneg lw0)
    have hmul := mul_le_mul_of_nonneg_right htr0_le2 (Real.exp_nonneg ((lw0 : ℝ) * y1))
    linarith
  rw [hj_eq]
  have h1 : Nseq d y ≤ (4 : ℝ) ^ d * Real.exp 1 * (2 * Real.exp ((lw0 : ℝ) * y1)) :=
    le_trans hiter (mul_le_mul_of_nonneg_left hbase_count
      (mul_nonneg (pow_nonneg (by norm_num) d) (Real.exp_nonneg 1)))
  have heq_rhs : (4 : ℝ) ^ d * Real.exp 1 * (2 * Real.exp ((lw0 : ℝ) * y1)) =
      C_y * ((2 ^ (j_base + d) : ℕ) : ℝ) ^ 2 := by
    dsimp [C_y, w0]
    rw [Real.exp_add, pow_add]
    push_cast
    have h4d : (4 : ℝ) ^ d = ((2 : ℝ) ^ d) ^ 2 := by
      rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
    rw [h4d]
    have hw0_ne : ((2 : ℝ) ^ j_base) ^ 2 ≠ 0 := by positivity
    field_simp [hw0_ne]
  linarith

end IsingStableParticles
