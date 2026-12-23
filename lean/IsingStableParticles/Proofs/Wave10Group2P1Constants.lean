-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.FiniteIsing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: variance caps and the choice of `λ` for the local test

One standalone three-clause theorem with no new `Defs`. The scale `λ` is written `lam`.
1. **Variance caps.** The variance of a sum of spins is the double sum of the pair covariances, with
 or without pins. A pair bound therefore caps the variance of the raw spin sum on `LB` by
 `exp 6 * s_La ^ 2`, and the variance of the normalized block spin `Z_B` by `exp 6 * C_s ^ 2`,
 whatever the scale `a` is.
2. **Cost of the interior field.** `|h_int| * s_La` is at most a constant times
 `|u| * (L * lam) ^ (3 - p_plus / 2)`, with a constant that does not depend on `R` or `lam`.
3. **Choice of `lam`.** Once all other constants are fixed, one `lam > 0` meets every smallness
 condition used in the local test and in the passage to `(3.5)`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Linearity of pinned and unpinned Gibbs means -/

private lemma p1_expect_sum {V ι : Type*} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
    (S : Finset ι) (g : ι → SpinConfig V → ℝ) :
    M.expect (fun σ => ∑ i ∈ S, g i σ) = ∑ i ∈ S, M.expect (g i) := by
  unfold FiniteIsingModel.expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private lemma p1_expect_div {V : Type*} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
    (g : SpinConfig V → ℝ) (D : ℝ) : M.expect (fun σ => g σ / D) = M.expect g / D := by
  unfold FiniteIsingModel.expect
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => (mul_div_assoc _ _ _).symm

private lemma p1_condExpect_sum {V ι : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (C : Finset V) (τ : SpinConfig C) (S : Finset ι)
    (g : ι → SpinConfig V → ℝ) :
    M.condExpect C τ (fun σ => ∑ i ∈ S, g i σ) = ∑ i ∈ S, M.condExpect C τ (g i) := by
  unfold FiniteIsingModel.condExpect
  simp only [Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]

private lemma p1_condExpect_div {V : Type*} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
    (C : Finset V) (τ : SpinConfig C) (g : SpinConfig V → ℝ) (D : ℝ) :
    M.condExpect C τ (fun σ => g σ / D) = M.condExpect C τ g / D := by
  unfold FiniteIsingModel.condExpect
  simp only [mul_div_assoc', ← Finset.sum_div]
  exact div_right_comm _ _ _

/-! ### Variances of spin sums -/

/-- The covariance of two sums is the double sum of the covariances. -/
private lemma p1_cov_sum {V ι : Type*} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
    (S : Finset ι) (g : ι → SpinConfig V → ℝ) :
    M.cov (fun σ => ∑ i ∈ S, g i σ) (fun σ => ∑ j ∈ S, g j σ) =
      ∑ i ∈ S, ∑ j ∈ S, M.cov (g i) (g j) := by
  unfold FiniteIsingModel.cov
  simp only [Finset.sum_mul_sum, p1_expect_sum, Finset.sum_sub_distrib]

private lemma p1_cov_div {V : Type*} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
    (g : SpinConfig V → ℝ) (D : ℝ) :
    M.cov (fun σ => g σ / D) (fun σ => g σ / D) = M.cov g g / D ^ 2 := by
  unfold FiniteIsingModel.cov
  simp only [div_mul_div_comm, p1_expect_div]
  ring

/-- The pinned covariance of two sums is the double sum of the pinned covariances. -/
private lemma p1_condCov_sum {V ι : Type*} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
    (C : Finset V) (τ : SpinConfig C) (S : Finset ι) (g : ι → SpinConfig V → ℝ) :
    M.condExpect C τ (fun σ =>
        ((∑ i ∈ S, g i σ) - M.condExpect C τ (fun σ' => ∑ i ∈ S, g i σ')) *
          ((∑ j ∈ S, g j σ) - M.condExpect C τ (fun σ' => ∑ j ∈ S, g j σ'))) =
      ∑ i ∈ S, ∑ j ∈ S, M.condExpect C τ (fun σ =>
        (g i σ - M.condExpect C τ (g i)) * (g j σ - M.condExpect C τ (g j))) := by
  simp only [p1_condExpect_sum, ← Finset.sum_sub_distrib, Finset.sum_mul_sum]

private lemma p1_condCov_div {V : Type*} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
    (C : Finset V) (τ : SpinConfig C) (g : SpinConfig V → ℝ) (D : ℝ) :
    M.condExpect C τ (fun σ => (g σ / D - M.condExpect C τ (fun σ' => g σ' / D)) *
        (g σ / D - M.condExpect C τ (fun σ' => g σ' / D))) =
      M.condExpect C τ (fun σ =>
        (g σ - M.condExpect C τ g) * (g σ - M.condExpect C τ g)) / D ^ 2 := by
  simp only [p1_condExpect_div, ← sub_div, ← sq, div_pow]

/-! ### Scale arithmetic -/

/-- A cube of radius `a` in `ℤ³` has `(2 a + 1) ^ 3 ≥ a ^ 3` points. -/
private lemma p1_cube_card (z : ℤ × ℤ × ℤ) (a : ℕ) :
    (a : ℝ) ^ 3 ≤ ((Finset.Icc (z.1 - (a : ℤ)) (z.1 + (a : ℤ)) ×ˢ
      Finset.Icc (z.2.1 - (a : ℤ)) (z.2.1 + (a : ℤ)) ×ˢ
        Finset.Icc (z.2.2 - (a : ℤ)) (z.2.2 + (a : ℤ))).card : ℝ) := by
  have hside : ∀ w : ℤ, (Finset.Icc (w - (a : ℤ)) (w + (a : ℤ))).card = 2 * a + 1 := by
    intro w
    rw [Int.card_Icc]
    omega
  rw [Finset.card_product, Finset.card_product, hside, hside, hside]
  push_cast
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  calc (a : ℝ) ^ 3 ≤ (2 * (a : ℝ) + 1) ^ 3 := pow_le_pow_left₀ ha (by linarith) 3
    _ = (2 * (a : ℝ) + 1) * ((2 * (a : ℝ) + 1) * (2 * (a : ℝ) + 1)) := by ring

/-- Dividing by the squared normalization removes the scale `a` from the variance bound. -/
private lemma p1_normalized_cap (v s_a A_a C_s n : ℝ) (a : ℕ) (ha : 1 ≤ a) (hA : 0 < A_a)
    (hs : 0 ≤ s_a) (hC : 0 < C_s) (hv : v ≤ Real.exp 6 * s_a ^ 2)
    (hscale : s_a ≤ C_s * (a : ℝ) ^ 3 * Real.sqrt A_a) (hn : (a : ℝ) ^ 3 ≤ n) :
    v / (n * Real.sqrt A_a) ^ 2 ≤ Real.exp 6 * C_s ^ 2 := by
  have ha0 : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hroot : 0 < Real.sqrt A_a := Real.sqrt_pos.mpr hA
  have hD : 0 < n * Real.sqrt A_a := mul_pos (lt_of_lt_of_le (pow_pos ha0 3) hn) hroot
  have hsD : s_a ≤ C_s * (n * Real.sqrt A_a) :=
    calc s_a ≤ C_s * (a : ℝ) ^ 3 * Real.sqrt A_a := hscale
      _ = C_s * ((a : ℝ) ^ 3 * Real.sqrt A_a) := mul_assoc _ _ _
      _ ≤ C_s * (n * Real.sqrt A_a) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hroot.le) hC.le
  rw [div_le_iff₀ (pow_pos hD 2)]
  calc v ≤ Real.exp 6 * s_a ^ 2 := hv
    _ ≤ Real.exp 6 * (C_s * (n * Real.sqrt A_a)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsD 2) (Real.exp_pos 6).le
    _ = Real.exp 6 * C_s ^ 2 * (n * Real.sqrt A_a) ^ 2 := by ring

/-- The ratio of the spin-sum scale at `y = L a` to the field scale at `r = R`. -/
private lemma p1_scale_ratio (C_s c_S C_A p_plus y r w A_La A_R s_La S : ℝ) (hC_s : 0 < C_s)
    (hc_S : 0 < c_S) (hC_A : 0 < C_A) (hp : p_plus < 3 / 2) (hy : 0 < y) (hr : 0 < r)
    (hyw : y / r ≤ w) (hA_R : 0 < A_R) (hs : s_La ≤ C_s * y ^ 3 * Real.sqrt A_La)
    (hS : c_S * r ^ 3 * Real.sqrt A_R ≤ S) (hA : A_La / A_R ≤ C_A * (r / y) ^ p_plus) :
    s_La / S ≤ C_s * Real.sqrt C_A / c_S * w ^ (3 - p_plus / 2) := by
  have hroot : 0 < Real.sqrt A_R := Real.sqrt_pos.mpr hA_R
  have hden : 0 < c_S * r ^ 3 * Real.sqrt A_R := mul_pos (mul_pos hc_S (pow_pos hr 3)) hroot
  have hyr : 0 < y / r := div_pos hy hr
  have hratio : Real.sqrt A_La / Real.sqrt A_R ≤ Real.sqrt C_A * ((y / r) ^ (p_plus / 2))⁻¹ := by
    have hsqrt : Real.sqrt ((r / y) ^ p_plus) = ((y / r) ^ (p_plus / 2))⁻¹ := by
      rw [← inv_div y r, Real.inv_rpow hyr.le, Real.sqrt_inv, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hyr.le]
      congr 2
      ring
    rw [← Real.sqrt_div' _ hA_R.le, ← hsqrt, ← Real.sqrt_mul hC_A.le]
    exact Real.sqrt_le_sqrt hA
  have hpow : (y / r) ^ 3 * ((y / r) ^ (p_plus / 2))⁻¹ = (y / r) ^ (3 - p_plus / 2) := by
    rw [Real.rpow_sub hyr, div_eq_mul_inv]
    congr 1
    exact_mod_cast (Real.rpow_natCast (y / r) 3).symm
  calc s_La / S ≤ C_s * y ^ 3 * Real.sqrt A_La / (c_S * r ^ 3 * Real.sqrt A_R) :=
        div_le_div₀ (by positivity) hs hden hS
    _ = C_s / c_S * (y / r) ^ 3 * (Real.sqrt A_La / Real.sqrt A_R) := by
        rw [div_pow]
        field_simp
    _ ≤ C_s / c_S * (y / r) ^ 3 * (Real.sqrt C_A * ((y / r) ^ (p_plus / 2))⁻¹) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = C_s * Real.sqrt C_A / c_S * ((y / r) ^ 3 * ((y / r) ^ (p_plus / 2))⁻¹) := by ring
    _ = C_s * Real.sqrt C_A / c_S * (y / r) ^ (3 - p_plus / 2) := by rw [hpow]
    _ ≤ C_s * Real.sqrt C_A / c_S * w ^ (3 - p_plus / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hyr.le hyw (by linarith)) (by positivity)

/-- A linear smallness condition with a positive right side holds for all small `lam > 0`. -/
private lemma p1_small (c d : ℝ) (hd : 0 < d) :
    ∀ᶠ lam in nhdsWithin (0 : ℝ) (Set.Ioi 0), c * lam < d := by
  have hlim : Filter.Tendsto (fun lam : ℝ => c * lam) (nhds 0) (nhds (c * 0)) :=
    (continuous_const_mul c).tendsto 0
  rw [mul_zero] at hlim
  exact (hlim.eventually_lt_const hd).filter_mono nhdsWithin_le_nhds

/-- **Section 3.1, `P406–430`: constants of the local test (Section 3).**
`condCov C τ f g` is the covariance of `f` and `g` under the model `M` with the spins on `C` pinned
to `τ`. The scale `λ` of the paper is written `lam`.
1. (i) A cube of radius `a` in `ℤ³` has at least `a ^ 3` points. (ii) With or without pins, the
 variance of a sum of spins is the double sum of the pair covariances. (iii) If the pair
 covariances on `LB` are at most `K_pair` with double sum at most `exp 6 * s_La ^ 2`, that is also
 a bound for the variance of the raw spin sum on `LB`. (iv) If the same holds on `B` with
 `s_a ≤ C_s * a ^ 3 * √A_a` and `a ^ 3 ≤ |B|`, the variance of the normalized block spin
 `(∑ i ∈ B, σ_i) / (|B| * √A_a)` is at most `exp 6 * C_s ^ 2`, which does not involve `a`.
2. For `a ≤ lam * R`, for example `a = ⌊lam * R⌋`, the scale bounds at `L * a` and `R` give
 `|h_int| * s_La ≤ C * |u| * (L * lam) ^ (3 - p_plus / 2)` with `C = C_s * √C_A / c_S`.
3. When `m, L, η, K, C_Z, C_field, u, p_plus, c_δ, M_win` are fixed, one `lam ∈ (0, 1/4]` satisfies
 the window condition, the field-cost condition, the two conditions on `q = 3 * √3 * L * lam` used
 for `(3.5)`, and the two separation conditions. -/
theorem sec3_group2_p1_variance_caps_and_lambda_choice_proof :
    -- Clause 1: variance caps from the pair bound, with or without pins
    ((∀ (z : ℤ × ℤ × ℤ) (a : ℕ),
        (a : ℝ) ^ 3 ≤ ((Finset.Icc (z.1 - (a : ℤ)) (z.1 + (a : ℤ)) ×ˢ
          Finset.Icc (z.2.1 - (a : ℤ)) (z.2.1 + (a : ℤ)) ×ˢ
            Finset.Icc (z.2.2 - (a : ℤ)) (z.2.2 + (a : ℤ))).card : ℝ)) ∧
     (∀ (V : Type) [Fintype V] [DecidableEq V] (M : FiniteIsingModel V),
        let condCov : (C : Finset V) → SpinConfig C →
            (SpinConfig V → ℝ) → (SpinConfig V → ℝ) → ℝ :=
          fun C τ f g =>
            M.condExpect C τ (fun σ => (f σ - M.condExpect C τ f) * (g σ - M.condExpect C τ g))
        let spin : V → SpinConfig V → ℝ := fun i σ => spinVal (σ i)
        let Y_raw : Finset V → SpinConfig V → ℝ := fun S σ => ∑ i ∈ S, spinVal (σ i)
        -- the variance of a spin sum is the double sum of the pair covariances
        (∀ S : Finset V,
           M.cov (Y_raw S) (Y_raw S) = ∑ i ∈ S, ∑ j ∈ S, M.cov (spin i) (spin j) ∧
           ∀ (C : Finset V) (τ : SpinConfig C),
             condCov C τ (Y_raw S) (Y_raw S) = ∑ i ∈ S, ∑ j ∈ S, condCov C τ (spin i) (spin j)) ∧
        -- the raw spin sum on `LB`
        (∀ (LB : Finset V) (K_pair : V → V → ℝ) (s_La : ℝ), 0 ≤ s_La →
           (∑ i ∈ LB, ∑ j ∈ LB, K_pair i j) ≤ Real.exp 6 * s_La ^ 2 →
           ((∀ i ∈ LB, ∀ j ∈ LB, M.cov (spin i) (spin j) ≤ K_pair i j) →
              M.cov (Y_raw LB) (Y_raw LB) ≤ Real.exp 6 * s_La ^ 2) ∧
           ∀ (C : Finset V) (τ : SpinConfig C),
             (∀ i ∈ LB, ∀ j ∈ LB, condCov C τ (spin i) (spin j) ≤ K_pair i j) →
             condCov C τ (Y_raw LB) (Y_raw LB) ≤ Real.exp 6 * s_La ^ 2) ∧
        -- the normalized block spin on `B`
        (∀ (B : Finset V) (K_pair : V → V → ℝ) (s_a A_a C_s : ℝ) (a : ℕ),
           0 ≤ s_a → 0 < A_a → 0 < C_s → 1 ≤ a →
           (∑ i ∈ B, ∑ j ∈ B, K_pair i j) ≤ Real.exp 6 * s_a ^ 2 →
           s_a ≤ C_s * (a : ℝ) ^ 3 * Real.sqrt A_a → (a : ℝ) ^ 3 ≤ (B.card : ℝ) →
           let Z_B : SpinConfig V → ℝ :=
             fun σ => (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt A_a)
           ((∀ i ∈ B, ∀ j ∈ B, M.cov (spin i) (spin j) ≤ K_pair i j) →
              M.cov Z_B Z_B ≤ Real.exp 6 * C_s ^ 2) ∧
           ∀ (C : Finset V) (τ : SpinConfig C),
             (∀ i ∈ B, ∀ j ∈ B, condCov C τ (spin i) (spin j) ≤ K_pair i j) →
             condCov C τ Z_B Z_B ≤ Real.exp 6 * C_s ^ 2))) ∧
    -- Clause 2: cost of the interior field
    (∀ (p_plus C_s c_S C_A lam A_La A_R s_La S : ℝ) (L R a : ℕ),
       0 < p_plus → p_plus < 3 / 2 → 0 < C_s → 0 < c_S → 0 < C_A → 0 < lam →
       1 ≤ L → 1 ≤ R → 1 ≤ a → (a : ℝ) ≤ lam * (R : ℝ) →
       0 < A_La → 0 < A_R → 0 < s_La → 0 < S →
       s_La ≤ C_s * ((L * a : ℕ) : ℝ) ^ 3 * Real.sqrt A_La →
       c_S * (R : ℝ) ^ 3 * Real.sqrt A_R ≤ S →
       A_La / A_R ≤ C_A * ((R : ℝ) / ((L * a : ℕ) : ℝ)) ^ p_plus →
       s_La / S ≤ (C_s * Real.sqrt C_A / c_S) * ((L : ℝ) * lam) ^ (3 - p_plus / 2) ∧
       ∀ u h_int : ℝ, |h_int| ≤ |u| / S →
         |h_int| * s_La ≤
           (C_s * Real.sqrt C_A / c_S) * |u| * ((L : ℝ) * lam) ^ (3 - p_plus / 2)) ∧
    -- Clause 3: one choice of `lam` after all other constants are fixed
    (∀ (m η K C_Z C_field u p_plus c_δ M_win : ℝ) (L : ℕ),
       0 < m → 1 ≤ L → 0 < η → 0 ≤ K → 0 ≤ C_Z → 0 ≤ C_field →
       0 < p_plus → p_plus < 3 / 2 → 0 < c_δ → 1 ≤ M_win →
       ∃ lam : ℝ, (0 < lam ∧ lam ≤ 1 / 4) ∧
         -- (i) the window fits in the stability length
         M_win * (L : ℝ) * lam ≤ c_δ ∧
         -- (ii) the cost of restoring the field is at most `η / 2`
         (2 + K * Real.sqrt C_Z) * Real.exp 3 * C_field * |u| *
           ((L : ℝ) * lam) ^ (3 - p_plus / 2) ≤ η / 2 ∧
         -- (iii) the averaging radius `q` in `(3.5)`
         (let q : ℝ := 3 * Real.sqrt 3 * (L : ℝ) * lam
          0 < q ∧ q < 1 / 2 ∧ Real.exp (m * q) < 2) ∧
         -- (iv) separation of the enlarged cube from `B_0` when `|z| ≥ R`
         (4 * (L : ℝ) + 1) * Real.sqrt 3 * lam < 1 / 2 ∧
         -- (v) block diameter in the lattice tail
         Real.sqrt 3 * lam ≤ 1 / 8) := by
  refine ⟨⟨p1_cube_card, ?_⟩, ?_, ?_⟩
  · intro V _ _ M condCov spin Y_raw
    have hcov : ∀ S : Finset V,
        M.cov (Y_raw S) (Y_raw S) = ∑ i ∈ S, ∑ j ∈ S, M.cov (spin i) (spin j) :=
      fun S => p1_cov_sum M S spin
    have hcond : ∀ (S C : Finset V) (τ : SpinConfig C),
        condCov C τ (Y_raw S) (Y_raw S) = ∑ i ∈ S, ∑ j ∈ S, condCov C τ (spin i) (spin j) :=
      fun S C τ => p1_condCov_sum M C τ S spin
    refine ⟨fun S => ⟨hcov S, hcond S⟩, ?_, ?_⟩
    · intro LB K_pair s_La _ hsum
      refine ⟨fun hpair => ?_, fun C τ hpair => ?_⟩
      · rw [hcov]
        exact (Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hpair i hi)).trans hsum
      · rw [hcond]
        exact (Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hpair i hi)).trans hsum
    · intro B K_pair s_a A_a C_s a hs hA hC ha hsum hscale hcard Z_B
      refine ⟨fun hpair => ?_, fun C τ hpair => ?_⟩
      · have hdiv : M.cov Z_B Z_B =
            M.cov (Y_raw B) (Y_raw B) / ((B.card : ℝ) * Real.sqrt A_a) ^ 2 :=
          p1_cov_div M (Y_raw B) _
        rw [hdiv, hcov]
        exact p1_normalized_cap _ s_a A_a C_s _ a ha hA hs hC
          ((Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hpair i hi)).trans hsum) hscale hcard
      · have hdiv : condCov C τ Z_B Z_B =
            condCov C τ (Y_raw B) (Y_raw B) / ((B.card : ℝ) * Real.sqrt A_a) ^ 2 :=
          p1_condCov_div M C τ (Y_raw B) _
        rw [hdiv, hcond]
        exact p1_normalized_cap _ s_a A_a C_s _ a ha hA hs hC
          ((Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hpair i hi)).trans hsum) hscale hcard
  · intro p_plus C_s c_S C_A lam A_La A_R s_La S L R a _ hp hC_s hc_S hC_A _ hL hR ha haR _ hA_R
      hs0 hS0 hs hS hA
    have hr : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
    have hy : (0 : ℝ) < ((L * a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hL ha)
    have hyw : ((L * a : ℕ) : ℝ) / (R : ℝ) ≤ (L : ℝ) * lam := by
      rw [div_le_iff₀ hr, Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left haR (Nat.cast_nonneg L)
    have hratio := p1_scale_ratio C_s c_S C_A p_plus _ _ _ A_La A_R s_La S hC_s hc_S hC_A hp hy hr
      hyw hA_R hs hS hA
    refine ⟨hratio, fun u h_int hh => ?_⟩
    calc |h_int| * s_La ≤ |u| / S * s_La := mul_le_mul_of_nonneg_right hh hs0.le
      _ = |u| * (s_La / S) := by ring
      _ ≤ |u| * (C_s * Real.sqrt C_A / c_S * ((L : ℝ) * lam) ^ (3 - p_plus / 2)) :=
          mul_le_mul_of_nonneg_left hratio (abs_nonneg u)
      _ = C_s * Real.sqrt C_A / c_S * |u| * ((L : ℝ) * lam) ^ (3 - p_plus / 2) := by ring
  · intro m η K C_Z C_field u p_plus c_δ M_win L _ hL hη hK _ hC_field _ hp hc_δ _
    have hroot : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr three_pos
    have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hcost : 0 ≤ (2 + K * Real.sqrt C_Z) * Real.exp 3 * C_field * |u| := by positivity
    obtain ⟨lam, ⟨hquarter, hwindow, hone, hfield, hq, hgap, hsep, hdiam⟩, hlam⟩ :=
      ((p1_small 1 (1 / 4) (by norm_num)).and <|
        (p1_small (M_win * (L : ℝ)) c_δ hc_δ).and <|
        (p1_small (L : ℝ) 1 one_pos).and <|
        (p1_small ((2 + K * Real.sqrt C_Z) * Real.exp 3 * C_field * |u| * (L : ℝ)) (η / 2)
          (half_pos hη)).and <|
        (p1_small (3 * Real.sqrt 3 * (L : ℝ)) (1 / 2) one_half_pos).and <|
        (p1_small (m * (3 * Real.sqrt 3 * (L : ℝ))) (Real.log 2) (Real.log_pos one_lt_two)).and <|
        (p1_small ((4 * (L : ℝ) + 1) * Real.sqrt 3) (1 / 2) one_half_pos).and
          (p1_small (Real.sqrt 3) (1 / 8) (by norm_num))).and self_mem_nhdsWithin |>.exists
    have hlam0 : 0 < lam := hlam
    have hpow : ((L : ℝ) * lam) ^ (3 - p_plus / 2) ≤ (L : ℝ) * lam := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge (mul_pos hL0 hlam0) hone.le
          (by linarith : (1 : ℝ) ≤ 3 - p_plus / 2)
    refine ⟨lam, ⟨hlam0, by linarith⟩, hwindow.le, ?_, ⟨by positivity, hq, ?_⟩, hsep, hdiam.le⟩
    · calc (2 + K * Real.sqrt C_Z) * Real.exp 3 * C_field * |u| *
            ((L : ℝ) * lam) ^ (3 - p_plus / 2)
          ≤ (2 + K * Real.sqrt C_Z) * Real.exp 3 * C_field * |u| * ((L : ℝ) * lam) :=
            mul_le_mul_of_nonneg_left hpow hcost
        _ = (2 + K * Real.sqrt C_Z) * Real.exp 3 * C_field * |u| * (L : ℝ) * lam :=
            (mul_assoc _ _ _).symm
        _ ≤ η / 2 := hfield.le
    · rw [← Real.lt_log_iff_exp_lt two_pos, ← mul_assoc]
      exact hgap

end IsingStableParticles.Proofs
