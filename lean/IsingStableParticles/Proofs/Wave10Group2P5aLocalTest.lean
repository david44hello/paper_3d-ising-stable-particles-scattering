-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.Wave2Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval

import IsingStableParticles.Proofs.Wave10Group2P1Constants
import IsingStableParticles.Proofs.Wave9Group2LocalTestFToF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3, Section 3.1 local test: the local test `(3.2)` with the interior field restored

One standalone two-clause theorem with no new `Defs`. The scale `λ` is written `lam`.
1. **Cube sums.** The sum of `G_c (i - j)` over a cube of radius `d` is at most `exp 6` times the
 Gaussian-weighted sum over the centered cube, because the weight is at least `exp (-6)` there.
2. **Local test.** Once `η, K, c_δ` are fixed, one `lam` works for every scale `R`. The variance
 caps and the field cost of `Wave10Group2P1Constants` are exactly the hypotheses of the field-restoration theorem,
 which turns `(3.2)` without interior field into `(3.2)` with it.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Cube sums -/

/-- A translation-invariant double sum does not change when the finite set is translated. -/
private lemma p5a_sum_translate (z : ℤ × ℤ × ℤ) (S T : Finset (ℤ × ℤ × ℤ))
    (hmem : ∀ v, v ∈ S ↔ v - z ∈ T) (G_c : (ℤ × ℤ × ℤ) → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, G_c (i - j)) = ∑ i ∈ T, ∑ j ∈ T, G_c (i - j) := by
  refine Finset.sum_equiv (Equiv.subRight z) hmem fun i _ => ?_
  refine Finset.sum_equiv (Equiv.subRight z) hmem fun j _ => ?_
  exact congrArg G_c (sub_sub_sub_cancel_right i j z).symm

/-- On the centered cube of radius `d`, the squared Euclidean norm is at most `3 d ^ 2`. -/
private lemma p5a_sqNorm_le (d : ℕ) (v : ℤ × ℤ × ℤ)
    (hv : v ∈ Finset.Icc ((0 : ℤ) - (d : ℤ)) (0 + (d : ℤ)) ×ˢ
      Finset.Icc ((0 : ℤ) - (d : ℤ)) (0 + (d : ℤ)) ×ˢ
        Finset.Icc ((0 : ℤ) - (d : ℤ)) (0 + (d : ℤ))) :
    (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2 : ℝ) ^ 2 ≤ 3 * (d : ℝ) ^ 2 := by
  have hcoord : ∀ w : ℤ, w ∈ Finset.Icc ((0 : ℤ) - (d : ℤ)) (0 + (d : ℤ)) →
      (w : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
    intro w hw
    rw [Finset.mem_Icc, zero_sub, zero_add] at hw
    exact sq_le_sq' (by exact_mod_cast hw.1) (by exact_mod_cast hw.2)
  rw [Finset.mem_product, Finset.mem_product] at hv
  linarith [hcoord _ hv.1, hcoord _ hv.2.1, hcoord _ hv.2.2]

/-- The Gaussian weight is at least `exp (-6)` when both squared norms are at most `3 D`. -/
private lemma p5a_one_le_weight (x y D : ℝ) (hD : 0 < D) (hx : x ≤ 3 * D) (hy : y ≤ 3 * D) :
    1 ≤ Real.exp 6 * Real.exp (-((x + y) / D)) := by
  rw [← Real.exp_add]
  refine Real.one_le_exp ?_
  have hratio : (x + y) / D ≤ 6 := (div_le_iff₀ hD).mpr (by linarith)
  linarith

/-! ### Constants of the local test -/

private lemma p5a_sqrt_exp_six : Real.sqrt (Real.exp 6) = Real.exp 3 := by
  rw [show (6 : ℝ) = 3 + 3 by norm_num, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos 3).le]

/-- The field cost of P1 Clause 2 and the choice of `lam` in P1 Clause 3 give the smallness
hypothesis of the field-restoration theorem with `C_Y = exp 6`. -/
private lemma p5a_field_cost (K C_Z C_field u w h_int s_La η : ℝ) (hK : 0 ≤ K)
    (hcost : |h_int| * s_La ≤ C_field * |u| * w)
    (hlam : (2 + K * Real.sqrt C_Z) * Real.exp 3 * C_field * |u| * w ≤ η / 2) :
    (2 + K * Real.sqrt C_Z) * Real.sqrt (Real.exp 6) * |h_int| * s_La ≤ η / 2 := by
  have hfactor : 0 ≤ (2 + K * Real.sqrt C_Z) * Real.exp 3 := by positivity
  calc (2 + K * Real.sqrt C_Z) * Real.sqrt (Real.exp 6) * |h_int| * s_La
      = (2 + K * Real.sqrt C_Z) * Real.exp 3 * (|h_int| * s_La) := by
        rw [p5a_sqrt_exp_six, mul_assoc]
    _ ≤ (2 + K * Real.sqrt C_Z) * Real.exp 3 * (C_field * |u| * w) :=
        mul_le_mul_of_nonneg_left hcost hfactor
    _ = (2 + K * Real.sqrt C_Z) * Real.exp 3 * C_field * |u| * w := by ring
    _ ≤ η / 2 := hlam

/-- **Section 3.1, `P406–430`: cube sums and the local test `(3.2)` (Section 3.1 local test).**
`cubePts c r` is the closed cube of radius `r` about `c` in `ℤ³`, and `condCov M' C τ f g` is the
covariance of `f` and `g` under `M'` with the spins on `C` pinned to `τ`.
1. If `G_c ≥ 0` and its Gaussian-weighted double sum over the centered cube of radius `d` is at most
 `s_d ^ 2`, then its double sum over any cube of radius `d` is at most `exp 6 * s_d ^ 2`.
2. Let `η, K, c_δ` and the scale constants be fixed. One `lam ∈ (0, 1/4]` satisfies the window and
 separation conditions, and has the following property for all `R ≥ 3` and `1 ≤ a ≤ lam * R`. Let
 `M₁` be `M₀` with the field `h_int` added on `LB`, where `|h_int| ≤ |u| / S`. Suppose that along
 the interpolation `t ∈ [0, 1]` the pair covariances on `LB`, unpinned or with `B` pinned to a
 constant, are at most a kernel `K_pair` with double sums at most `exp 6 * s_La ^ 2` on `LB` and
 `exp 6 * s_a ^ 2` on `B`. Then for every increasing `F`, `(3.2)` under `M₀` with `η / 2` and `K`
 gives `(3.2)` under `M₁` with `η` and the same `K`. -/
theorem sec3_group2_p5a_local_test_on_free_cubes_proof :
    -- Clause 1: cube-sum bound `∑_{i,j ∈ Q_d(z)} G_c(i - j) ≤ exp 6 * s_d^2`
    (∀ (d : ℕ) (z : ℤ × ℤ × ℤ) (G_c : (ℤ × ℤ × ℤ) → ℝ) (s_d : ℝ),
      1 ≤ d → (∀ v, 0 ≤ G_c v) →
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let sqNorm : (ℤ × ℤ × ℤ) → ℝ := fun v =>
        (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2 : ℝ) ^ 2
      (∑ i ∈ cubePts (0, 0, 0) d, ∑ j ∈ cubePts (0, 0, 0) d,
        Real.exp (-((sqNorm i + sqNorm j) / (d : ℝ) ^ 2)) * G_c (i - j)) ≤ s_d ^ 2 →
      (∑ i ∈ cubePts z d, ∑ j ∈ cubePts z d, G_c (i - j)) ≤ Real.exp 6 * s_d ^ 2) ∧
    -- Clause 2: choice of `lam` AFTER `(η, K, δ, c_δ)` are fixed, giving restored `(3.2)` via P1 + Auxiliary lemma
    (∀ (m C_s c_S C_A p_plus u : ℝ) (L : ℕ) (M_win η K c_δ : ℝ),
      0 < m → 0 < C_s → 0 < c_S → 0 < C_A → 0 < p_plus → p_plus < 3 / 2 →
      1 ≤ L → 1 ≤ M_win → 0 < η → 0 ≤ K → 0 < c_δ →
      ∃ lam : ℝ, (0 < lam ∧ lam ≤ 1 / 4) ∧
        M_win * (L : ℝ) * lam ≤ c_δ ∧
        (let q : ℝ := 3 * Real.sqrt 3 * (L : ℝ) * lam
         0 < q ∧ q < 1 / 2 ∧ Real.exp (m * q) < 2) ∧
        (4 * (L : ℝ) + 1) * Real.sqrt 3 * lam < 1 / 2 ∧
        Real.sqrt 3 * lam ≤ 1 / 8 ∧
        ∀ (R a : ℕ) (A_a A_La A_R s_a s_La S h_int : ℝ),
          3 ≤ R → 1 ≤ a → (a : ℝ) ≤ lam * (R : ℝ) →
          0 < A_a → 0 < A_La → 0 < A_R → 0 < s_a → 0 < s_La → 0 < S →
          s_a ≤ C_s * (a : ℝ) ^ 3 * Real.sqrt A_a →
          s_La ≤ C_s * ((L * a : ℕ) : ℝ) ^ 3 * Real.sqrt A_La →
          c_S * (R : ℝ) ^ 3 * Real.sqrt A_R ≤ S →
          A_La / A_R ≤ C_A * ((R : ℝ) / ((L * a : ℕ) : ℝ)) ^ p_plus →
          |h_int| ≤ |u| / S →
          ∀ {V : Type} [Fintype V] [DecidableEq V] (M₀ : FiniteIsingModel V)
            (B LB : Finset V), B ⊆ LB → (a : ℝ) ^ 3 ≤ (B.card : ℝ) →
            (∀ i ∈ LB, M₀.h i = 0) →
            let M₁ : FiniteIsingModel V :=
              tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) 1
            let Z_B : SpinConfig V → ℝ :=
              fun σ => (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A_a)
            let condCov : FiniteIsingModel V → (C : Finset V) → SpinConfig C →
                (SpinConfig V → ℝ) → (SpinConfig V → ℝ) → ℝ :=
              fun M' C τ f g =>
                M'.condExpect C τ (fun σ => (f σ - M'.condExpect C τ f) * (g σ - M'.condExpect C τ g))
            (∀ t ∈ Set.Icc (0 : ℝ) 1,
              let Mt := tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) t
              ∃ K_pair : V → V → ℝ,
                (∑ i ∈ LB, ∑ j ∈ LB, K_pair i j) ≤ Real.exp 6 * s_La ^ 2 ∧
                (∑ i ∈ B, ∑ j ∈ B, K_pair i j) ≤ Real.exp 6 * s_a ^ 2 ∧
                (∀ i ∈ LB, ∀ j ∈ LB, Mt.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ K_pair i j) ∧
                (∀ e : Bool, ∀ i ∈ LB, ∀ j ∈ LB,
                  condCov Mt B (fun _ => e) (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ K_pair i j)) →
            ∀ F : SpinConfig V → ℝ, Monotone F →
              M₀.pinOsc F B ≤ (η / 2) * M₀.pinOsc F LB + K * M₀.cov F Z_B →
              M₁.pinOsc F B ≤ η * M₁.pinOsc F LB + K * M₁.cov F Z_B) := by
  refine ⟨?_, ?_⟩
  · intro d z G_c s_d hd hG cubePts sqNorm hsum
    have hD : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hd) 2
    have hmem : ∀ v, v ∈ cubePts z d ↔ v - z ∈ cubePts (0, 0, 0) d := by
      intro v
      simp only [cubePts, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub]
      omega
    calc (∑ i ∈ cubePts z d, ∑ j ∈ cubePts z d, G_c (i - j))
        = ∑ i ∈ cubePts (0, 0, 0) d, ∑ j ∈ cubePts (0, 0, 0) d, G_c (i - j) :=
          p5a_sum_translate z _ _ hmem G_c
      _ ≤ ∑ i ∈ cubePts (0, 0, 0) d, ∑ j ∈ cubePts (0, 0, 0) d, Real.exp 6 *
            (Real.exp (-((sqNorm i + sqNorm j) / (d : ℝ) ^ 2)) * G_c (i - j)) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (hG _)
            (p5a_one_le_weight _ _ _ hD (p5a_sqNorm_le d i hi) (p5a_sqNorm_le d j hj))
      _ = Real.exp 6 * ∑ i ∈ cubePts (0, 0, 0) d, ∑ j ∈ cubePts (0, 0, 0) d,
            Real.exp (-((sqNorm i + sqNorm j) / (d : ℝ) ^ 2)) * G_c (i - j) := by
          simp only [Finset.mul_sum]
      _ ≤ Real.exp 6 * s_d ^ 2 := mul_le_mul_of_nonneg_left hsum (Real.exp_pos 6).le
  · intro m C_s c_S C_A p_plus u L M_win η K c_δ hm hC_s hc_S hC_A hp0 hp hL hM_win hη hK hc_δ
    obtain ⟨hcaps, hcost, hchoice⟩ := sec3_group2_p1_variance_caps_and_lambda_choice_proof
    have hC_Z : 0 ≤ Real.exp 6 * C_s ^ 2 := by positivity
    obtain ⟨lam, hlam, hwindow, hfield, hq, hsep, hdiam⟩ :=
      hchoice m η K (Real.exp 6 * C_s ^ 2) (C_s * Real.sqrt C_A / c_S) u p_plus c_δ M_win L
        hm hL hη hK hC_Z (by positivity) hp0 hp hc_δ hM_win
    refine ⟨lam, hlam, hwindow, hq, hsep, hdiam, ?_⟩
    intro R a A_a A_La A_R s_a s_La S h_int hR ha haR hA_a hA_La hA_R hs_a hs_La hS hs_a_scale
      hs_La_scale hS_scale hA_ratio hh_int V _ _ M₀ B LB hB hcard _ M₁ Z_B condCov hpair F hF h0
    have hZ_local : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ LB, σ₁ v = σ₂ v) → Z_B σ₁ = Z_B σ₂ :=
      fun σ₁ σ₂ hσ => congrArg (fun x : ℝ => x / ((B.card : ℝ) * Real.sqrt A_a))
        (Finset.sum_congr rfl fun i hi => congrArg spinVal (hσ i (hB hi)))
    have hsmall := p5a_field_cost K (Real.exp 6 * C_s ^ 2) _ u _ h_int s_La η hK
      ((hcost p_plus C_s c_S C_A lam A_La A_R s_La S L R a hp0 hp hC_s hc_S hC_A hlam.1 hL
        (by omega) ha haR hA_La hA_R hs_La hS hs_La_scale hS_scale hA_ratio).2 u h_int hh_int)
      hfield
    refine ((sec3_local_test_cond_expect_reduction_and_field_restoration_proof M₀ B LB hB F Z_B
      hZ_local).2.2.2 hF h_int η K (Real.exp 6) (Real.exp 6 * C_s ^ 2) s_La hK (Real.exp_pos 6).le
      hC_Z hs_La.le h0 (fun t ht => ?_) hsmall).2
    obtain ⟨K_pair, hsum_LB, hsum_B, hcov, hcondCov⟩ := hpair t ht
    obtain ⟨-, hraw, hblock⟩ :=
      hcaps.2 V (tiltedFiniteIsing M₀ (fun i => if i ∈ LB then h_int else 0) t)
    have hraw_t := hraw LB K_pair s_La hs_La.le hsum_LB
    exact ⟨fun e => hraw_t.2 B (fun _ => e) (hcondCov e), hraw_t.1 hcov,
      (hblock B K_pair s_a A_a C_s a hs_a.le hA_a hC_s ha hsum_B hs_a_scale hcard).1
        fun i hi j hj => hcov i (hB hi) j (hB hj)⟩

end IsingStableParticles.Proofs
