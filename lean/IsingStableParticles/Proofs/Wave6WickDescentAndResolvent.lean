-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs
public import IsingStableParticles.Proofs.Wave3SpectralAndIsing
public import IsingStableParticles.Proofs.Wave4MainClosures
public import IsingStableParticles.Proofs.Wave5HyperboloidAndGNS

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### #94: Ordered Wick Identities → Fourth Cumulant Vanishing -/

private lemma fin4_sum_eq_nested {M : ℕ} (f : Fin M → Fin M → Fin M → Fin M → ℝ) :
    (∑ α : Fin 4 → Fin M, f (α 0) (α 1) (α 2) (α 3)) =
      ∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M, f a b c d := by
  let e : (Fin 4 → Fin M) ≃ (Fin M × Fin M × Fin M × Fin M) :=
    { toFun := fun α => (α 0, α 1, α 2, α 3)
      invFun := fun p i => match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.2.2.1
        | ⟨3, _⟩ => p.2.2.2
      left_inv := fun α => by
        funext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c, d⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk]
  simp_rw [Fintype.sum_prod_type]

private lemma prod4_abs_le_fourth_avg (x y z w : ℝ) :
    |x * y * z * w| ≤ (x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4) / 4 := by
  have h1 : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by
    have h := sq_nonneg (|x| - |y|)
    rw [abs_mul]
    have hx : |x| ^ 2 = x ^ 2 := sq_abs x
    have hy : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith
  have h2 : 2 * |z * w| ≤ z ^ 2 + w ^ 2 := by
    have h := sq_nonneg (|z| - |w|)
    rw [abs_mul]
    have hz : |z| ^ 2 = z ^ 2 := sq_abs z
    have hw : |w| ^ 2 = w ^ 2 := sq_abs w
    nlinarith
  have h3 : 2 * |x * y| * |z * w| ≤ (|x * y|) ^ 2 + (|z * w|) ^ 2 := by
    have h := sq_nonneg (|x * y| - |z * w|)
    nlinarith
  have h4 : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by
    have h := sq_nonneg (x ^ 2 - y ^ 2); nlinarith
  have h5 : (z ^ 2 + w ^ 2) ^ 2 ≤ 2 * (z ^ 4 + w ^ 4) := by
    have h := sq_nonneg (z ^ 2 - w ^ 2); nlinarith
  have h6 : 4 * (|x * y|) ^ 2 ≤ (x ^ 2 + y ^ 2) ^ 2 := by
    nlinarith [abs_nonneg (x * y)]
  have h7 : 4 * (|z * w|) ^ 2 ≤ (z ^ 2 + w ^ 2) ^ 2 := by
    nlinarith [abs_nonneg (z * w)]
  have h8 : |x * y * z * w| = |x * y| * |z * w| := by
    rw [show x * y * z * w = (x * y) * (z * w) by ring, abs_mul]
  rw [h8]
  linarith

/-- Section 1.1(a) & 5.1 (`P998–1015`): From separated-slab ordered Wick identities to vanishing
of the fourth cumulant `κ₄` and the direct short-distance non-Gaussianity contradiction:
1. **Finite slab-partition Wick discrepancy bound (`j = 4`):** chaining `#72` (`≤ 6 (2r + 1) M³`
 coincident tuples) with `|Q(a,b)| ≤ C² δ²`, `|R(a,b,c,d)| ≤ C⁴ δ⁴`, and separated-only
 Wick `R = Q(a,b)Q(c,d) + Q(a,c)Q(b,d) + Q(a,d)Q(b,c)` (no Wick assumption on coincident
 tuples!), proves `|∑ R - 3 (∑ Q)²| ≤ 24 (2r + 1) C⁴ T³ δ`.
2. **Probability-space `L⁴` moment realization:** under a probability measure `μ Set.univ = 1`
 with `∫ (Y a)⁴ ≤ C⁴ δ⁴`, proves integrability and `|∫ Y a * Y b| ≤ C² δ²`,
 `|∫ Y a * Y b * Y c * Y d| ≤ C⁴ δ⁴` (supplying the scalar moment hypotheses of Part 1).
3. **`δ ↓ 0` vanishing, uncentered shift invariance, scalar fourth-cumulant continuity, and
 short-distance contradiction:** `|c₄ - 3 c₂²| ≤ 24 (2r + 1) C⁴ T³ δ` for all `δ > 0` forces
 `c₄ - 3 c₂² = 0` and uncentered `κ₄ = 0`; `κ₄` is continuous under 4-moment convergence
 along any nontrivial filter `l`; and any `κ₄ ≠ 0` excludes uniform separated-slab Wick approximations. -/
theorem sec5_ordered_wick_to_fourth_cumulant_vanishing_proof :
    (∀ (M r : ℕ) (C δ T : ℝ)
       (Q : Fin M → Fin M → ℝ) (R : Fin M → Fin M → Fin M → Fin M → ℝ),
       0 ≤ C → 0 ≤ δ → (M : ℝ) * δ ≤ T →
       (∀ a b : Fin M, |Q a b| ≤ C ^ 2 * δ ^ 2) →
       (∀ a b c d : Fin M, |R a b c d| ≤ C ^ 4 * δ ^ 4) →
       (∀ α : Fin 4 → Fin M,
         (∀ u v : Fin 4, u ≠ v → (r : ℤ) < |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)|) →
         R (α 0) (α 1) (α 2) (α 3) =
           Q (α 0) (α 1) * Q (α 2) (α 3) +
           Q (α 0) (α 2) * Q (α 1) (α 3) +
           Q (α 0) (α 3) * Q (α 1) (α 2)) →
       |(∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M, R a b c d) -
         3 * (∑ a : Fin M, ∑ b : Fin M, Q a b) ^ 2| ≤
         24 * (2 * (r : ℝ) + 1) * C ^ 4 * T ^ 3 * δ) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
       μ Set.univ = 1 →
       ∀ (M : ℕ) (Y : Fin M → Ω → ℝ) (C δ : ℝ),
       0 ≤ C → 0 ≤ δ →
       (∀ a : Fin M, MeasureTheory.AEStronglyMeasurable (Y a) μ) →
       (∀ a : Fin M, MeasureTheory.Integrable (fun ω => (Y a ω) ^ 4) μ) →
       (∀ a : Fin M, (∫ ω, (Y a ω) ^ 4 ∂μ) ≤ C ^ 4 * δ ^ 4) →
       (∀ a b : Fin M,
         MeasureTheory.Integrable (fun ω => Y a ω * Y b ω) μ ∧
         |∫ ω, Y a ω * Y b ω ∂μ| ≤ C ^ 2 * δ ^ 2) ∧
       (∀ a b c d : Fin M,
         MeasureTheory.Integrable (fun ω => Y a ω * Y b ω * Y c ω * Y d ω) μ ∧
         |∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂μ| ≤ C ^ 4 * δ ^ 4)) ∧
    (∀ (c₂ c₃ c₄ m₁ : ℝ) (r : ℕ) (C T : ℝ),
       0 ≤ C → 0 ≤ T →
       (∀ δ : ℝ, 0 < δ → |c₄ - 3 * c₂ ^ 2| ≤ 24 * (2 * (r : ℝ) + 1) * C ^ 4 * T ^ 3 * δ) →
       let m₂ := c₂ + m₁ ^ 2
       let m₃ := c₃ + 3 * m₁ * c₂ + m₁ ^ 3
       let m₄ := c₄ + 4 * m₁ * c₃ + 6 * m₁ ^ 2 * c₂ + m₁ ^ 4
       c₄ - 3 * c₂ ^ 2 = 0 ∧
       m₄ - 4 * m₁ * m₃ - 3 * m₂ ^ 2 + 12 * m₁ ^ 2 * m₂ - 6 * m₁ ^ 4 = 0) ∧
    (∀ {ι : Type} (l : Filter ι) [l.NeBot]
       (m₁s m₂s m₃s m₄s : ι → ℝ) (m₁ m₂ m₃ m₄ : ℝ),
       Filter.Tendsto m₁s l (nhds m₁) →
       Filter.Tendsto m₂s l (nhds m₂) →
       Filter.Tendsto m₃s l (nhds m₃) →
       Filter.Tendsto m₄s l (nhds m₄) →
       (∀ᶠ n in l,
         m₄s n - 4 * m₁s n * m₃s n - 3 * (m₂s n) ^ 2 + 12 * (m₁s n) ^ 2 * m₂s n -
           6 * (m₁s n) ^ 4 = 0) →
       m₄ - 4 * m₁ * m₃ - 3 * m₂ ^ 2 + 12 * m₁ ^ 2 * m₂ - 6 * m₁ ^ 4 = 0) ∧
    (∀ (c₂ c₄ : ℝ) (r : ℕ) (C T : ℝ),
       0 ≤ C → 0 ≤ T →
       c₄ - 3 * c₂ ^ 2 ≠ 0 →
       ¬ (∀ δ : ℝ, 0 < δ → |c₄ - 3 * c₂ ^ 2| ≤ 24 * (2 * (r : ℝ) + 1) * C ^ 4 * T ^ 3 * δ)) := by
  have hvanish : ∀ (x B : ℝ), 0 ≤ B → (∀ δ : ℝ, 0 < δ → |x| ≤ B * δ) → x = 0 := by
    intro x B hB hbd
    by_contra hne
    have hpos : 0 < |x| := abs_pos.mpr hne
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · have h1 := hbd 1 one_pos; simp at h1; exact hne h1
    · have h1 := hbd (|x| / (2 * B)) (div_pos hpos (by linarith))
      have h2 : B * (|x| / (2 * B)) = |x| / 2 := by field_simp [hBpos.ne']
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Finite slab-partition Wick discrepancy bound via #72 (j = 4)
    intro M r C δ T Q R hC hδ hMT hQ hR hwick
    let D : (Fin 4 → Fin M) → ℝ := fun α =>
      R (α 0) (α 1) (α 2) (α 3) -
        (Q (α 0) (α 1) * Q (α 2) (α 3) +
         Q (α 0) (α 2) * Q (α 1) (α 3) +
         Q (α 0) (α 3) * Q (α 1) (α 2))
    let Coinc : Finset (Fin 4 → Fin M) := Finset.univ.filter fun α =>
      ∃ u v : Fin 4, u ≠ v ∧ |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)| ≤ (r : ℤ)
    have hsum_Q1 : (∑ α : Fin 4 → Fin M, Q (α 0) (α 1) * Q (α 2) (α 3)) =
        (∑ a : Fin M, ∑ b : Fin M, Q a b) ^ 2 := by
      rw [fin4_sum_eq_nested (fun a b c d => Q a b * Q c d), sq]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hsum_Q2 : (∑ α : Fin 4 → Fin M, Q (α 0) (α 2) * Q (α 1) (α 3)) =
        (∑ a : Fin M, ∑ b : Fin M, Q a b) ^ 2 := by
      rw [fin4_sum_eq_nested (fun a b c d => Q a c * Q b d), sq]
      trans ∑ a : Fin M, ∑ c : Fin M, ∑ b : Fin M, ∑ d : Fin M, Q a c * Q b d
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hsum_Q3 : (∑ α : Fin 4 → Fin M, Q (α 0) (α 3) * Q (α 1) (α 2)) =
        (∑ a : Fin M, ∑ b : Fin M, Q a b) ^ 2 := by
      rw [fin4_sum_eq_nested (fun a b c d => Q a d * Q b c), sq]
      trans ∑ a : Fin M, ∑ d : Fin M, ∑ b : Fin M, ∑ c : Fin M, Q a d * Q b c
      · refine Finset.sum_congr rfl fun a _ => ?_
        calc (∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M, Q a d * Q b c)
            = ∑ b : Fin M, ∑ d : Fin M, ∑ c : Fin M, Q a d * Q b c :=
              Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = ∑ d : Fin M, ∑ b : Fin M, ∑ c : Fin M, Q a d * Q b c := Finset.sum_comm
      · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hsum_D : (∑ α : Fin 4 → Fin M, D α) =
        (∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M, R a b c d) -
          3 * (∑ a : Fin M, ∑ b : Fin M, Q a b) ^ 2 := by
      dsimp [D]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [fin4_sum_eq_nested R, hsum_Q1, hsum_Q2, hsum_Q3]
      ring
    have hD_zero : ∀ α : Fin 4 → Fin M, α ∉ Coinc → D α = 0 := by
      intro α hnot
      have hsep : ∀ u v : Fin 4, u ≠ v → (r : ℤ) < |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)| := by
        intro u v huv
        by_contra hle
        push Not at hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ α, u, v, huv, hle⟩)
      dsimp [D]
      rw [hwick α hsep, sub_self]
    have hD_bd : ∀ α : Fin 4 → Fin M, |D α| ≤ 4 * C ^ 4 * δ ^ 4 := by
      intro α
      dsimp [D]
      have hq : ∀ i j k l : Fin 4, |Q (α i) (α j) * Q (α k) (α l)| ≤ C ^ 4 * δ ^ 4 := by
        intro i j k l
        rw [abs_mul]
        calc |Q (α i) (α j)| * |Q (α k) (α l)|
            ≤ (C ^ 2 * δ ^ 2) * (C ^ 2 * δ ^ 2) :=
              mul_le_mul (hQ _ _) (hQ _ _) (abs_nonneg _) (by positivity)
          _ = C ^ 4 * δ ^ 4 := by ring
      have h1 := abs_sub (R (α 0) (α 1) (α 2) (α 3))
        (Q (α 0) (α 1) * Q (α 2) (α 3) + Q (α 0) (α 2) * Q (α 1) (α 3) +
          Q (α 0) (α 3) * Q (α 1) (α 2))
      have h2 := abs_add_le (Q (α 0) (α 1) * Q (α 2) (α 3) + Q (α 0) (α 2) * Q (α 1) (α 3))
        (Q (α 0) (α 3) * Q (α 1) (α 2))
      have h3 := abs_add_le (Q (α 0) (α 1) * Q (α 2) (α 3)) (Q (α 0) (α 2) * Q (α 1) (α 3))
      linarith [hR (α 0) (α 1) (α 2) (α 3), hq 0 1 2 3, hq 0 2 1 3, hq 0 3 1 2]
    have hcard : Coinc.card ≤ 6 * (2 * r + 1) * M ^ 3 := by
      have h72 := sec5_coincident_slab_removal_proof.{0}.1 4 M r (by decide)
      have hc42 : Nat.choose 4 2 = 6 := by decide
      simpa [Coinc, hc42] using h72
    have hsum_coinc : (∑ α : Fin 4 → Fin M, D α) = ∑ α ∈ Coinc, D α := by
      symm
      exact Finset.sum_subset (Finset.subset_univ Coinc) fun α _ hnot => hD_zero α hnot
    rw [← hsum_D, hsum_coinc]
    have hT_nn : 0 ≤ T := le_trans (by positivity) hMT
    have hMT3 : ((M : ℝ) * δ) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by positivity) hMT 3
    have hcard_r : (Coinc.card : ℝ) ≤ 6 * (2 * (r : ℝ) + 1) * (M : ℝ) ^ 3 := by
      exact_mod_cast hcard
    calc |∑ α ∈ Coinc, D α|
        ≤ ∑ α ∈ Coinc, |D α| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _α ∈ Coinc, (4 * C ^ 4 * δ ^ 4) := Finset.sum_le_sum fun α _ => hD_bd α
      _ = (Coinc.card : ℝ) * (4 * C ^ 4 * δ ^ 4) := by simp
      _ ≤ (6 * (2 * (r : ℝ) + 1) * (M : ℝ) ^ 3) * (4 * C ^ 4 * δ ^ 4) :=
          mul_le_mul_of_nonneg_right hcard_r (by positivity)
      _ = 24 * (2 * (r : ℝ) + 1) * C ^ 4 * ((M : ℝ) * δ) ^ 3 * δ := by ring
      _ ≤ 24 * (2 * (r : ℝ) + 1) * C ^ 4 * T ^ 3 * δ := by
          have hcoef : 0 ≤ 24 * (2 * (r : ℝ) + 1) * C ^ 4 := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMT3 hcoef) hδ
  · -- Part 2: Probability-space L⁴ moment realization
    intro Ω _ μ hμ1 M Y C δ hC hδ hmeas hint4 hbd4
    have _ : MeasureTheory.IsFiniteMeasure μ := ⟨by rw [hμ1]; exact ENNReal.one_lt_top⟩
    have h1_int : MeasureTheory.Integrable (fun _ : Ω => (1 : ℝ)) μ :=
      MeasureTheory.integrable_const (1 : ℝ)
    have h1_val : (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 := by
      rw [MeasureTheory.integral_const, smul_eq_mul, mul_one, MeasureTheory.Measure.real, hμ1,
        ENNReal.toReal_one]
    have hint2 : ∀ a : Fin M, MeasureTheory.Integrable (fun ω => (Y a ω) ^ 2) μ := by
      intro a
      have hmaj : MeasureTheory.Integrable (fun ω => ((Y a ω) ^ 4 + 1) / 2) μ :=
        ((hint4 a).add h1_int).div_const 2
      refine hmaj.mono' ((hmeas a).pow 2) (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h0 := sq_nonneg ((Y a ω) ^ 2 - 1)
      nlinarith
    have hbd2 : ∀ a : Fin M, (∫ ω, (Y a ω) ^ 2 ∂μ) ≤ C ^ 2 * δ ^ 2 := by
      intro a
      rcases eq_or_lt_of_le (mul_nonneg hC hδ) with h0 | hpos
      · have hCδ : C ^ 2 * δ ^ 2 = 0 := by nlinarith
        have hCδ4 : C ^ 4 * δ ^ 4 = 0 := by nlinarith
        have hle0 : (∫ ω, (Y a ω) ^ 4 ∂μ) ≤ 0 := by linarith [hbd4 a]
        have hge0 : 0 ≤ ∫ ω, (Y a ω) ^ 4 ∂μ :=
          MeasureTheory.integral_nonneg fun ω => by positivity
        have heq0 : (∫ ω, (Y a ω) ^ 4 ∂μ) = 0 := le_antisymm hle0 hge0
        have hae0 : (fun ω => (Y a ω) ^ 4) =ᵐ[μ] 0 :=
          (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun ω => by positivity) (hint4 a)).mp heq0
        have hae2 : (fun ω => (Y a ω) ^ 2) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
          filter_upwards [hae0] with ω hω
          change (Y a ω) ^ 4 = 0 at hω
          have hy0 : Y a ω = 0 := by
            rcases eq_or_ne (Y a ω) 0 with h | h
            · exact h
            · exact absurd hω (pow_ne_zero 4 h)
          simp [hy0]
        rw [MeasureTheory.integral_congr_ae hae2, MeasureTheory.integral_zero, hCδ]
      · set t : ℝ := C ^ 2 * δ ^ 2
        have ht : 0 < t := by
          dsimp [t]
          have h1 : C ^ 2 * δ ^ 2 = (C * δ) ^ 2 := by ring
          rw [h1]
          exact sq_pos_of_pos hpos
        have hpt : ∀ ω : Ω, (Y a ω) ^ 2 ≤ (Y a ω) ^ 4 / (2 * t) + t / 2 := by
          intro ω
          have h0 := sq_nonneg ((Y a ω) ^ 2 - t)
          have h1 : 2 * t * (Y a ω) ^ 2 ≤ (Y a ω) ^ 4 + t ^ 2 := by nlinarith
          have h2 := div_le_div_of_nonneg_right h1 (by linarith : 0 ≤ 2 * t)
          have hlhs : 2 * t * (Y a ω) ^ 2 / (2 * t) = (Y a ω) ^ 2 := by field_simp [ht.ne']
          have hrhs : ((Y a ω) ^ 4 + t ^ 2) / (2 * t) = (Y a ω) ^ 4 / (2 * t) + t / 2 := by
            field_simp [ht.ne']
          linarith
        have hmaj : MeasureTheory.Integrable (fun ω => (Y a ω) ^ 4 / (2 * t) + t / 2) μ :=
          ((hint4 a).div_const (2 * t)).add (MeasureTheory.integrable_const (t / 2))
        have hint_le := MeasureTheory.integral_mono (hint2 a) hmaj hpt
        rw [MeasureTheory.integral_add ((hint4 a).div_const (2 * t))
              (MeasureTheory.integrable_const (t / 2)),
            MeasureTheory.integral_div, MeasureTheory.integral_const, smul_eq_mul,
            MeasureTheory.Measure.real, hμ1, ENNReal.toReal_one, one_mul] at hint_le
        have hdiv : (∫ ω, (Y a ω) ^ 4 ∂μ) / (2 * t) ≤ t / 2 := by
          have h1 : (∫ ω, (Y a ω) ^ 4 ∂μ) ≤ t ^ 2 := by dsimp [t]; linarith [hbd4 a]
          have h2 := div_le_div_of_nonneg_right h1 (by linarith : 0 ≤ 2 * t)
          have h3 : t ^ 2 / (2 * t) = t / 2 := by field_simp [ht.ne']
          linarith
        linarith
    constructor
    · intro a b
      have hmaj : MeasureTheory.Integrable (fun ω => ((Y a ω) ^ 2 + (Y b ω) ^ 2) / 2) μ :=
        ((hint2 a).add (hint2 b)).div_const 2
      have hpt : ∀ ω : Ω, ‖Y a ω * Y b ω‖ ≤ ((Y a ω) ^ 2 + (Y b ω) ^ 2) / 2 := fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        have h0 := sq_nonneg (|Y a ω| - |Y b ω|)
        have ha : |Y a ω| ^ 2 = (Y a ω) ^ 2 := sq_abs _
        have hb : |Y b ω| ^ 2 = (Y b ω) ^ 2 := sq_abs _
        nlinarith
      have hint_ab : MeasureTheory.Integrable (fun ω => Y a ω * Y b ω) μ :=
        hmaj.mono' ((hmeas a).mul (hmeas b)) (Filter.Eventually.of_forall hpt)
      refine ⟨hint_ab, ?_⟩
      calc |∫ ω, Y a ω * Y b ω ∂μ|
          ≤ ∫ ω, ‖Y a ω * Y b ω‖ ∂μ := by
              simpa only [Real.norm_eq_abs] using
                MeasureTheory.norm_integral_le_integral_norm (fun ω => Y a ω * Y b ω)
        _ ≤ ∫ ω, ((Y a ω) ^ 2 + (Y b ω) ^ 2) / 2 ∂μ :=
            MeasureTheory.integral_mono hint_ab.norm hmaj hpt
        _ = ((∫ ω, (Y a ω) ^ 2 ∂μ) + (∫ ω, (Y b ω) ^ 2 ∂μ)) / 2 := by
            rw [MeasureTheory.integral_div, MeasureTheory.integral_add (hint2 a) (hint2 b)]
        _ ≤ (C ^ 2 * δ ^ 2 + C ^ 2 * δ ^ 2) / 2 := by linarith [hbd2 a, hbd2 b]
        _ = C ^ 2 * δ ^ 2 := by ring
    · intro a b c d
      have hmaj : MeasureTheory.Integrable
          (fun ω => ((Y a ω) ^ 4 + (Y b ω) ^ 4 + (Y c ω) ^ 4 + (Y d ω) ^ 4) / 4) μ :=
        ((((hint4 a).add (hint4 b)).add (hint4 c)).add (hint4 d)).div_const 4
      have hpt : ∀ ω : Ω, ‖Y a ω * Y b ω * Y c ω * Y d ω‖ ≤
          ((Y a ω) ^ 4 + (Y b ω) ^ 4 + (Y c ω) ^ 4 + (Y d ω) ^ 4) / 4 := fun ω => by
        rw [Real.norm_eq_abs]
        exact prod4_abs_le_fourth_avg _ _ _ _
      have hint_abcd : MeasureTheory.Integrable (fun ω => Y a ω * Y b ω * Y c ω * Y d ω) μ :=
        hmaj.mono' ((((hmeas a).mul (hmeas b)).mul (hmeas c)).mul (hmeas d))
          (Filter.Eventually.of_forall hpt)
      refine ⟨hint_abcd, ?_⟩
      have h4_eq : (∫ ω, ((Y a ω) ^ 4 + (Y b ω) ^ 4 + (Y c ω) ^ 4 + (Y d ω) ^ 4) / 4 ∂μ) =
          ((∫ ω, (Y a ω) ^ 4 ∂μ) + (∫ ω, (Y b ω) ^ 4 ∂μ) +
            (∫ ω, (Y c ω) ^ 4 ∂μ) + (∫ ω, (Y d ω) ^ 4 ∂μ)) / 4 := by
        rw [MeasureTheory.integral_div]
        congr 1
        have h1 : (∫ ω, ((Y a ω) ^ 4 + (Y b ω) ^ 4 + (Y c ω) ^ 4) + (Y d ω) ^ 4 ∂μ) =
            (∫ ω, (Y a ω) ^ 4 + (Y b ω) ^ 4 + (Y c ω) ^ 4 ∂μ) + ∫ ω, (Y d ω) ^ 4 ∂μ :=
          MeasureTheory.integral_add (((hint4 a).add (hint4 b)).add (hint4 c)) (hint4 d)
        have h2 : (∫ ω, ((Y a ω) ^ 4 + (Y b ω) ^ 4) + (Y c ω) ^ 4 ∂μ) =
            (∫ ω, (Y a ω) ^ 4 + (Y b ω) ^ 4 ∂μ) + ∫ ω, (Y c ω) ^ 4 ∂μ :=
          MeasureTheory.integral_add ((hint4 a).add (hint4 b)) (hint4 c)
        have h3 : (∫ ω, (Y a ω) ^ 4 + (Y b ω) ^ 4 ∂μ) =
            (∫ ω, (Y a ω) ^ 4 ∂μ) + ∫ ω, (Y b ω) ^ 4 ∂μ :=
          MeasureTheory.integral_add (hint4 a) (hint4 b)
        linarith
      calc |∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂μ|
          ≤ ∫ ω, ‖Y a ω * Y b ω * Y c ω * Y d ω‖ ∂μ := by
              simpa only [Real.norm_eq_abs] using
                MeasureTheory.norm_integral_le_integral_norm
                  (fun ω => Y a ω * Y b ω * Y c ω * Y d ω)
        _ ≤ ∫ ω, ((Y a ω) ^ 4 + (Y b ω) ^ 4 + (Y c ω) ^ 4 + (Y d ω) ^ 4) / 4 ∂μ :=
            MeasureTheory.integral_mono hint_abcd.norm hmaj hpt
        _ = ((∫ ω, (Y a ω) ^ 4 ∂μ) + (∫ ω, (Y b ω) ^ 4 ∂μ) +
              (∫ ω, (Y c ω) ^ 4 ∂μ) + (∫ ω, (Y d ω) ^ 4 ∂μ)) / 4 := h4_eq
        _ ≤ (C ^ 4 * δ ^ 4 + C ^ 4 * δ ^ 4 + C ^ 4 * δ ^ 4 + C ^ 4 * δ ^ 4) / 4 := by
            linarith [hbd4 a, hbd4 b, hbd4 c, hbd4 d]
        _ = C ^ 4 * δ ^ 4 := by ring
  · -- Part 3: δ ↓ 0 vanishing & uncentered cumulant shift invariance
    intro c₂ c₃ c₄ m₁ r C T hC hT hbd m₂ m₃ m₄
    have h0 : c₄ - 3 * c₂ ^ 2 = 0 := hvanish (c₄ - 3 * c₂ ^ 2)
      (24 * (2 * (r : ℝ) + 1) * C ^ 4 * T ^ 3) (by positivity) hbd
    refine ⟨h0, ?_⟩
    dsimp [m₂, m₃, m₄]
    linarith
  · -- Part 4: Compact-test 4-moment continuity of κ₄
    intro ι l _ m₁s m₂s m₃s m₄s m₁ m₂ m₃ m₄ h1 h2 h3 h4 hev0
    have hpoly : Filter.Tendsto
        (fun n => m₄s n - 4 * m₁s n * m₃s n - 3 * (m₂s n) ^ 2 +
          12 * (m₁s n) ^ 2 * m₂s n - 6 * (m₁s n) ^ 4) l
        (nhds (m₄ - 4 * m₁ * m₃ - 3 * m₂ ^ 2 + 12 * m₁ ^ 2 * m₂ - 6 * m₁ ^ 4)) :=
      ((((h4.sub ((tendsto_const_nhds.mul h1).mul h3)).sub
        (tendsto_const_nhds.mul (h2.pow 2))).add
        ((tendsto_const_nhds.mul (h1.pow 2)).mul h2)).sub
        (tendsto_const_nhds.mul (h1.pow 4)))
    have hzero : Filter.Tendsto
        (fun n => m₄s n - 4 * m₁s n * m₃s n - 3 * (m₂s n) ^ 2 +
          12 * (m₁s n) ^ 2 * m₂s n - 6 * (m₁s n) ^ 4) l (nhds 0) :=
      tendsto_const_nhds.congr' (hev0.mono fun n hn => hn.symm)
    exact tendsto_nhds_unique hpoly hzero
  · -- Part 5: Direct short-distance non-Gaussianity contradiction
    intro c₂ c₄ r C T hC hT hne hbd
    exact hne (hvanish (c₄ - 3 * c₂ ^ 2)
      (24 * (2 * (r : ℝ) + 1) * C ^ 4 * T ^ 3) (by positivity) hbd)

/-! ### #95: Two-Letter Swap Orthogonality & Non-Injective Quotient Descent -/

/-- Section 5.4 & 1.1(d) (`P1241–1355`):
1. **Empty-context two-letter swap → missing-edge orthogonality (`a = 0`):** from
 `W_t([b, c]) = a`, `W_t([c, b]) = 0`, and `‖W_t([b, c]) - W_t([c, b])‖ ≤ η(t) → 0`,
 proves `a = 0` with no separate orthogonality hypothesis.
2. **Equal-length (`r`) and unequal-length (`r ≠ s`) sector Gram limits:** combines `#84` and
 `#75` to bound equal-length errors by `P^{2r} (2r + r(r-1)/2 + 2r² K^r) η(t)` and
 unequal-length errors by `P^{r+s} (r + s) η(t) → 0`.
3. **Non-injective formal-sum quotient descent (`R → F → H`) + per-boost dense representative-pair
 covariance + nested shell-cutoff compatibility:** given any `ℂ`-vector space `R` (no norm on
 `R`!), dense possibly non-injective `J : R →ₗ[ℂ] F`, linear approximants `A_t : R →ₗ[ℂ] H`
 converging on a spanning family `gen` with matching generator Gram limits, descends uniquely
 to `W : F →ₗᵢ[ℂ] H` with `A_t r → W (J r)` for every representative `r : R`, proves
 `U_H ∘ W = W ∘ U_F` from any dense family of representative pairs `(r, s)` with
 `J s = U_F (J r)` and `U_H (A_t r) - A_t s → 0`, and proves nested shell compatibility
 `W₂ ∘ ι = W₁`. -/
theorem sec5_two_letter_swap_orthogonality_and_quotient_descent_proof :
    (∀ {α : Type} (W : ℝ → List α → ℂ) (b c : α) (a : ℂ) (η : ℝ → ℝ)
       (l : Filter ℝ) [l.NeBot],
       (∀ t, W t [b, c] = a) →
       (∀ t, W t [c, b] = 0) →
       (∀ t, ‖W t [b, c] - W t [c, b]‖ ≤ η t) →
       Filter.Tendsto η l (nhds 0) →
       a = 0) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       {r P : ℕ} (ψ φ : Fin r → H) (ψ_p φ_p : Fin r → Fin P → H),
       (∀ i : Fin r, ψ i = ∑ a : Fin P, ψ_p i a) →
       (∀ i : Fin r, φ i = ∑ b : Fin P, φ_p i b) →
       ∀ (B_term C_term : ℝ → (Fin r → Fin P) → H) (K : ℝ) (η : ℝ → ℝ),
       1 ≤ K → (∀ t, 0 ≤ η t) →
       (∀ (t : ℝ) (α β : Fin r → Fin P),
         (∃ σ : Equiv.Perm (Fin r),
           ‖@inner ℂ H _ (B_term t α) (C_term t β) -
             ∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (σ i) (β (σ i)))‖ ≤
             (((r * (r - 1) / 2 : ℕ) : ℝ) + 2 * (r : ℝ) ^ 2 * K ^ r) * η t ∧
           ∀ τ : Equiv.Perm (Fin r), τ ≠ σ →
             (∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (τ i) (β (τ i)))) = 0) ∨
         (‖@inner ℂ H _ (B_term t α) (C_term t β)‖ ≤ (2 * (r : ℝ)) * η t ∧
           ∀ τ : Equiv.Perm (Fin r),
             (∏ i : Fin r, @inner ℂ H _ (ψ_p i (α i)) (φ_p (τ i) (β (τ i)))) = 0)) →
       ∀ t : ℝ,
         ‖@inner ℂ H _ (∑ α : Fin r → Fin P, B_term t α) (∑ β : Fin r → Fin P, C_term t β) -
           ((Nat.factorial r : ℝ) : ℂ) * bosonicSymInner ψ φ‖ ≤
           ((P : ℝ) ^ (2 * r) *
             (2 * (r : ℝ) + ((r * (r - 1) / 2 : ℕ) : ℝ) + 2 * (r : ℝ) ^ 2 * K ^ r)) * η t) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       {r s P : ℕ} (B_term : ℝ → (Fin r → Fin P) → H) (C_term : ℝ → (Fin s → Fin P) → H)
       (η : ℝ → ℝ),
       (∀ t α β, ‖@inner ℂ H _ (B_term t α) (C_term t β)‖ ≤ ((r + s : ℕ) : ℝ) * η t) →
       (∀ t : ℝ,
         ‖@inner ℂ H _ (∑ α : Fin r → Fin P, B_term t α) (∑ β : Fin s → Fin P, C_term t β)‖ ≤
           ((P : ℝ) ^ (r + s) * ((r + s : ℕ) : ℝ)) * η t) ∧
       (∀ l : Filter ℝ, Filter.Tendsto η l (nhds 0) →
         Filter.Tendsto
           (fun t => @inner ℂ H _ (∑ α : Fin r → Fin P, B_term t α)
             (∑ β : Fin s → Fin P, C_term t β)) l (nhds 0))) ∧
    (∀ {R FockSpace PhysSpace ι : Type}
       [AddCommGroup R] [Module ℂ R]
       [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace]
       [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
       (J : R →ₗ[ℂ] FockSpace) (A : ℝ → (R →ₗ[ℂ] PhysSpace))
       (l : Filter ℝ) [l.NeBot] (gen : ι → R),
       DenseRange J →
       Submodule.span ℂ (Set.range gen) = ⊤ →
       (∀ a : ι, ∃ w : PhysSpace, Filter.Tendsto (fun t => A t (gen a)) l (nhds w)) →
       (∀ a b : ι, Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (A t (gen a)) (A t (gen b))) l
         (nhds (@inner ℂ FockSpace _ (J (gen a)) (J (gen b))))) →
       ∃! W : FockSpace →ₗᵢ[ℂ] PhysSpace,
         ∀ r : R, Filter.Tendsto (fun t => A t r) l (nhds (W (J r)))) ∧
    (∀ {R FockSpace PhysSpace : Type}
       [AddCommGroup R] [Module ℂ R]
       [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace]
       [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
       (J : R →ₗ[ℂ] FockSpace) (A : ℝ → (R →ₗ[ℂ] PhysSpace))
       (l : Filter ℝ) [l.NeBot] (W : FockSpace →ₗᵢ[ℂ] PhysSpace)
       (U_F : FockSpace →L[ℂ] FockSpace) (U_H : PhysSpace →L[ℂ] PhysSpace)
       (Pairs : Set (R × R)),
       (∀ r : R, Filter.Tendsto (fun t => A t r) l (nhds (W (J r)))) →
       closure ((fun p : R × R => J p.1) '' Pairs) = Set.univ →
       (∀ p ∈ Pairs, J p.2 = U_F (J p.1)) →
       (∀ p ∈ Pairs, Filter.Tendsto (fun t => U_H (A t p.1) - A t p.2) l (nhds 0)) →
       ∀ x : FockSpace, U_H (W x) = W (U_F x)) ∧
    (∀ {R₁ F₁ F₂ PhysSpace : Type}
       [AddCommGroup R₁] [Module ℂ R₁]
       [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
       [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
       [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
       (J₁ : R₁ →ₗ[ℂ] F₁) (ι : F₁ →ₗᵢ[ℂ] F₂)
       (A₁ : ℝ → (R₁ →ₗ[ℂ] PhysSpace)) (l : Filter ℝ) [l.NeBot]
       (W₁ : F₁ →ₗᵢ[ℂ] PhysSpace) (W₂ : F₂ →ₗᵢ[ℂ] PhysSpace),
       DenseRange J₁ →
       (∀ r : R₁, Filter.Tendsto (fun t => A₁ t r) l (nhds (W₁ (J₁ r)))) →
       (∀ r : R₁, Filter.Tendsto (fun t => A₁ t r) l (nhds (W₂ (ι (J₁ r))))) →
       W₂.comp ι = W₁) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Empty-context two-letter swap → missing-edge orthogonality a = 0
    intro α W b c a η l _ hbc hcb hsw hη
    have hbd : ∀ t, ‖a‖ ≤ η t := fun t => by
      have h := hsw t
      rw [hbc t, hcb t, sub_zero] at h
      exact h
    have h0 : Filter.Tendsto (fun _ : ℝ => ‖a‖) l (nhds 0) :=
      squeeze_zero (fun _ => norm_nonneg a) hbd hη
    have hnorm0 : ‖a‖ = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    exact norm_eq_zero.mp hnorm0
  · -- Part 2: Equal-length sector Gram bound via #75 Part 4
    intro H _ _ r P ψ φ ψ_p φ_p hψ hφ B_term C_term K η hK hη hcase t
    set C_pair : ℝ := 2 * (r : ℝ) + ((r * (r - 1) / 2 : ℕ) : ℝ) + 2 * (r : ℝ) ^ 2 * K ^ r
    have hC_nn : 0 ≤ C_pair := by
      have hK0 : 0 ≤ K := by linarith
      dsimp [C_pair]; positivity
    have h75 := sec5_exact_pair_and_velocity_partition_cook_limit_proof.{0, 0}.2.2.2
      ψ φ ψ_p φ_p hψ hφ B_term C_term C_pair η hC_nn hη
      (fun s α β => by
        rcases hcase s α β with ⟨σ, hbd, hother⟩ | ⟨hbd, hall0⟩
        · left
          refine ⟨σ, le_trans hbd (mul_le_mul_of_nonneg_right ?_ (hη s)), hother⟩
          dsimp [C_pair]; linarith
        · right
          refine ⟨le_trans hbd (mul_le_mul_of_nonneg_right ?_ (hη s)), hall0⟩
          have hK0 : 0 ≤ K := by linarith
          dsimp [C_pair]
          have hnn : 0 ≤ ((r * (r - 1) / 2 : ℕ) : ℝ) + 2 * (r : ℝ) ^ 2 * K ^ r := by positivity
          linarith)
    exact h75.1 t
  · -- Part 3: Unequal-length sector Gram bound & limit 0
    intro H _ _ r s P B_term C_term η hbd
    have hfin : ∀ t : ℝ,
        ‖@inner ℂ H _ (∑ α : Fin r → Fin P, B_term t α) (∑ β : Fin s → Fin P, C_term t β)‖ ≤
          ((P : ℝ) ^ (r + s) * ((r + s : ℕ) : ℝ)) * η t := by
      intro t
      rw [sum_inner]
      calc ‖∑ α : Fin r → Fin P, @inner ℂ H _ (B_term t α) (∑ β : Fin s → Fin P, C_term t β)‖
          ≤ ∑ α : Fin r → Fin P, ‖@inner ℂ H _ (B_term t α) (∑ β : Fin s → Fin P, C_term t β)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ α : Fin r → Fin P, ∑ β : Fin s → Fin P, ‖@inner ℂ H _ (B_term t α) (C_term t β)‖ := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [inner_sum]
            exact norm_sum_le _ _
        _ ≤ ∑ _α : Fin r → Fin P, ∑ _β : Fin s → Fin P, (((r + s : ℕ) : ℝ) * η t) :=
            Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hbd t α β
        _ = ((P : ℝ) ^ (r + s) * ((r + s : ℕ) : ℝ)) * η t := by
            simp [Fintype.card_fin, pow_add]; ring
    refine ⟨hfin, fun l hη => ?_⟩
    have h0 : Filter.Tendsto (fun t => ((P : ℝ) ^ (r + s) * ((r + s : ℕ) : ℝ)) * η t) l (nhds 0) := by
      simpa using hη.const_mul ((P : ℝ) ^ (r + s) * ((r + s : ℕ) : ℝ))
    have hnorm0 : Filter.Tendsto
        (fun t => ‖@inner ℂ H _ (∑ α : Fin r → Fin P, B_term t α)
          (∑ β : Fin s → Fin P, C_term t β)‖) l (nhds 0) :=
      squeeze_zero (fun _ => norm_nonneg _) hfin h0
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  · -- Part 4: Non-injective formal-sum quotient descent `R → F → H`
    intro R F H ι _ _ _ _ _ _ _ J A l _ gen hJ_dense hspan hgen_lim hgen_gram
    -- Every `r : R` is a finite linear combination of `gen`, so `A t r` converges and `‖lim‖ = ‖J r‖`
    have hconv_all : ∀ r : R, ∃ w : H,
        Filter.Tendsto (fun t => A t r) l (nhds w) ∧ ‖w‖ = ‖J r‖ := by
      intro r
      have hr_mem : r ∈ Submodule.span ℂ (Set.range gen) := by rw [hspan]; trivial
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hr_mem
      obtain ⟨coeff, rfl⟩ := hr_mem
      choose wgen hwgen using hgen_lim
      set w : H := coeff.sum fun a c => c • wgen a
      have hlim : Filter.Tendsto (fun t => A t (coeff.sum fun a c => c • gen a)) l (nhds w) := by
        have hrew : ∀ t : ℝ, A t (coeff.sum fun a c => c • gen a) =
            ∑ a ∈ coeff.support, coeff a • A t (gen a) := fun t => by
          rw [Finsupp.sum, map_sum]
          refine Finset.sum_congr rfl fun a _ => map_smul (A t) (coeff a) (gen a)
        simp_rw [hrew]
        dsimp [w, Finsupp.sum]
        exact tendsto_finsetSum coeff.support fun a _ => (hwgen a).const_smul (coeff a)
      have hnorm_lim : Filter.Tendsto (fun t => ‖A t (coeff.sum fun a c => c • gen a)‖) l
          (nhds ‖J (coeff.sum fun a c => c • gen a)‖) := by
        have hA_eq : ∀ t : ℝ, A t (coeff.sum fun a c => c • gen a) =
            ∑ a ∈ coeff.support, coeff a • A t (gen a) := fun t => by
          rw [Finsupp.sum, map_sum]
          refine Finset.sum_congr rfl fun a _ => map_smul (A t) (coeff a) (gen a)
        have hJ_eq : J (coeff.sum fun a c => c • gen a) =
            ∑ a ∈ coeff.support, coeff a • J (gen a) := by
          rw [Finsupp.sum, map_sum]
          refine Finset.sum_congr rfl fun a _ => map_smul J (coeff a) (gen a)
        simp_rw [hA_eq, hJ_eq]
        -- Use finite-support reindexing to `Fin (Fintype.card coeff.support)` and `#84` Part 5
        let e : Fin (Fintype.card coeff.support) ≃ coeff.support := (Fintype.equivFin coeff.support).symm
        have hsumA : ∀ t : ℝ, (∑ a ∈ coeff.support, coeff a • A t (gen a)) =
            ∑ k : Fin (Fintype.card coeff.support), coeff (e k).1 • A t (gen (e k).1) := fun t => by
          rw [← Finset.sum_coe_sort coeff.support, ← Equiv.sum_comp e]
        have hsumJ : (∑ a ∈ coeff.support, coeff a • J (gen a)) =
            ∑ k : Fin (Fintype.card coeff.support), coeff (e k).1 • J (gen (e k).1) := by
          rw [← Finset.sum_coe_sort coeff.support, ← Equiv.sum_comp e]
        simp_rw [hsumA, hsumJ]
        exact sec5_bipartite_matching_perm_reorder_and_dense_cook_norm_proof.{0, 0, 0}.2.2.2.2
          (fun k => coeff (e k).1) (fun k t => A t (gen (e k).1)) (fun k => J (gen (e k).1)) l
          (fun a b => hgen_gram (e a).1 (e b).1)
      have hnorm_eq : ‖w‖ = ‖J (coeff.sum fun a c => c • gen a)‖ :=
        tendsto_nhds_unique hlim.norm hnorm_lim
      exact ⟨w, hlim, hnorm_eq⟩
    choose Lfun hLlim hLnorm using hconv_all
    let L : R →ₗ[ℂ] H :=
      { toFun := Lfun
        map_add' := fun r₁ r₂ => by
          have h1 : Filter.Tendsto (fun t => A t (r₁ + r₂)) l (nhds (Lfun r₁ + Lfun r₂)) := by
            have hrew : (fun t => A t (r₁ + r₂)) = fun t => A t r₁ + A t r₂ :=
              funext fun t => map_add (A t) r₁ r₂
            rw [hrew]
            exact (hLlim r₁).add (hLlim r₂)
          exact tendsto_nhds_unique (hLlim (r₁ + r₂)) h1
        map_smul' := fun c r => by
          have h1 : Filter.Tendsto (fun t => A t (c • r)) l (nhds (c • Lfun r)) := by
            have hrew : (fun t => A t (c • r)) = fun t => c • A t r :=
              funext fun t => map_smul (A t) c r
            rw [hrew]
            exact (hLlim r).const_smul c
          exact tendsto_nhds_unique (hLlim (c • r)) h1 }
    let W : F →ₗᵢ[ℂ] H := L.extendOfIsometry hJ_dense hLnorm
    refine ⟨W, fun r => ?_, fun W' hW' => ?_⟩
    · have heq : W (J r) = Lfun r := LinearMap.extendOfIsometry_eq L hJ_dense hLnorm r
      rw [heq]
      exact hLlim r
    · ext x
      refine hJ_dense.induction_on x (isClosed_eq W'.continuous W.continuous) fun r => ?_
      have heq : W (J r) = Lfun r := LinearMap.extendOfIsometry_eq L hJ_dense hLnorm r
      rw [heq]
      exact tendsto_nhds_unique (hW' r) (hLlim r)
  · -- Part 5: Per-boost dense representative-pair covariance
    intro R F H _ _ _ _ _ _ J A l _ W U_F U_H Pairs hlim hdense hJ_pair hdiff x
    have hclosed : IsClosed {z : F | U_H (W z) = W (U_F z)} :=
      isClosed_eq (U_H.continuous.comp W.continuous) (W.continuous.comp U_F.continuous)
    have hsub : (fun p : R × R => J p.1) '' Pairs ⊆ {z : F | U_H (W z) = W (U_F z)} := by
      rintro _ ⟨p, hp, rfl⟩
      have h1 : Filter.Tendsto (fun t => U_H (A t p.1) - A t p.2) l
          (nhds (U_H (W (J p.1)) - W (J p.2))) :=
        (U_H.continuous.continuousAt.tendsto.comp (hlim p.1)).sub (hlim p.2)
      have h0 : U_H (W (J p.1)) - W (J p.2) = 0 := tendsto_nhds_unique h1 (hdiff p hp)
      have heq : U_H (W (J p.1)) = W (J p.2) := sub_eq_zero.mp h0
      change U_H (W (J p.1)) = W (U_F (J p.1))
      rw [heq, hJ_pair p hp]
    have hx_mem : x ∈ closure ((fun p : R × R => J p.1) '' Pairs) := by rw [hdense]; trivial
    exact closure_minimal hsub hclosed hx_mem
  · -- Part 6: Nested shell-cutoff compatibility
    intro R₁ F₁ F₂ H _ _ _ _ _ _ _ _ J₁ ι A₁ l _ W₁ W₂ hdense h1 h2
    ext x
    refine hdense.induction_on x (isClosed_eq (W₂.comp ι).continuous W₁.continuous) fun r => ?_
    exact tendsto_nhds_unique (h2 r) (h1 r)

/-! ### #96: OS Hille–Yosida Resolvent & `(1, 2)` Lorentz Measure Invariance -/

private lemma exp_interval_integral_scaled (a τ : ℝ) (ha : a ≠ 0) (hτ : 0 ≤ τ) :
    a * (∫ s in Set.Ioo (0 : ℝ) τ, Real.exp (a * s)) = Real.exp (a * τ) - 1 := by
  have h1 : (∫ s in Set.Ioo (0 : ℝ) τ, Real.exp (a * s)) =
      ∫ s in (0 : ℝ)..τ, Real.exp (a * s) := by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      intervalIntegral.integral_of_le hτ]
  rw [h1]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) τ,
      HasDerivAt (fun x : ℝ => Real.exp (a * x) / a) (Real.exp (a * s)) s := fun s _ => by
    have hd : HasDerivAt (fun x : ℝ => a * x) a s := by
      simpa using (hasDerivAt_id s).const_mul a
    have hde := hd.exp.div_const a
    convert hde using 1
    field_simp [ha]
  have hint : IntervalIntegrable (fun s : ℝ => Real.exp (a * s)) MeasureTheory.volume 0 τ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 τ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero]
  field_simp [ha]

private lemma boost1_energy_pos (m c s x y : ℝ) (hm : 0 < m) (hc : 0 < c) (hcs : c ^ 2 - s ^ 2 = 1) :
    0 < c * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2) + s * x := by
  have hω_pos : 0 < Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hω_sq : (Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)) ^ 2 = m ^ 2 + x ^ 2 + y ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hstrict : (s * x) ^ 2 < (c * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, hω_sq]
    have h1 : c ^ 2 = 1 + s ^ 2 := by linarith
    rw [h1]
    have hpos_m : 0 < m ^ 2 := sq_pos_of_pos hm
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg s]
  have habs : |s * x| < c * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2) := by
    have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) hstrict
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_pos hc hω_pos).le] at hrt
  linarith [(abs_lt.mp habs).1]

private lemma boost1_sqrt_eq (m c s x y : ℝ) (hm : 0 < m) (hc : 0 < c) (hcs : c ^ 2 - s ^ 2 = 1) :
    Real.sqrt (m ^ 2 + (c * x + s * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)) ^ 2 + y ^ 2) =
      c * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2) + s * x := by
  have hpos := boost1_energy_pos m c s x y hm hc hcs
  have hω_sq : (Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)) ^ 2 = m ^ 2 + x ^ 2 + y ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsq : m ^ 2 + (c * x + s * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)) ^ 2 + y ^ 2 =
      (c * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2) + s * x) ^ 2 := by
    have hc2 : c ^ 2 = 1 + s ^ 2 := by linarith
    calc m ^ 2 + (c * x + s * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)) ^ 2 + y ^ 2
        = m ^ 2 + c ^ 2 * x ^ 2 + 2 * c * s * x * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2) +
          s ^ 2 * (Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)) ^ 2 + y ^ 2 := by ring
      _ = m ^ 2 + (1 + s ^ 2) * x ^ 2 + 2 * c * s * x * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2) +
          s ^ 2 * (m ^ 2 + x ^ 2 + y ^ 2) + y ^ 2 := by rw [hc2, hω_sq]
      _ = (1 + s ^ 2) * (m ^ 2 + x ^ 2 + y ^ 2) +
          2 * c * s * x * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2) + s ^ 2 * x ^ 2 := by ring
      _ = c ^ 2 * (Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)) ^ 2 +
          2 * c * s * x * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2) + s ^ 2 * x ^ 2 := by rw [← hc2, hω_sq]
      _ = (c * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2) + s * x) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hpos.le]

private lemma boost1_inv_left (m c s x y : ℝ) (hm : 0 < m) (hc : 0 < c) (hcs : c ^ 2 - s ^ 2 = 1) :
    c * (c * x + s * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)) -
      s * Real.sqrt (m ^ 2 + (c * x + s * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)) ^ 2 + y ^ 2) = x := by
  rw [boost1_sqrt_eq m c s x y hm hc hcs]
  have hc2 : c ^ 2 - s ^ 2 = 1 := hcs
  linear_combination x * hc2

private lemma boost1_hasDerivAt (m c s y x : ℝ) (hm : 0 < m) (hc : 0 < c) (hcs : c ^ 2 - s ^ 2 = 1) :
    HasDerivAt (fun u : ℝ => c * u + s * Real.sqrt (m ^ 2 + u ^ 2 + y ^ 2))
      (Real.sqrt (m ^ 2 + (c * x + s * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)) ^ 2 + y ^ 2) /
        Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)) x := by
  have hω_pos : 0 < Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hinner_pos : 0 < m ^ 2 + x ^ 2 + y ^ 2 := by positivity
  have hd_in : HasDerivAt (fun u : ℝ => m ^ 2 + u ^ 2 + y ^ 2) (2 * x) x := by
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 := (h1.const_add (m ^ 2)).add_const (y ^ 2)
    simpa using h2
  have hd_sq : HasDerivAt (fun u : ℝ => Real.sqrt (m ^ 2 + u ^ 2 + y ^ 2))
      (x / Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)) x := by
    have hpow := hd_in.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hinner_pos.ne')
    have hfun : (fun u : ℝ => (m ^ 2 + u ^ 2 + y ^ 2) ^ ((1 / 2 : ℝ))) =
        fun u : ℝ => Real.sqrt (m ^ 2 + u ^ 2 + y ^ 2) := by
      funext u; exact (Real.sqrt_eq_rpow _).symm
    rw [hfun] at hpow
    convert hpow using 1
    have hneg : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hneg, Real.rpow_neg hinner_pos.le, ← Real.sqrt_eq_rpow]
    field_simp [hω_pos.ne']
  have hd_all : HasDerivAt (fun u : ℝ => c * u + s * Real.sqrt (m ^ 2 + u ^ 2 + y ^ 2))
      (c * 1 + s * (x / Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2))) x :=
    ((hasDerivAt_id x).const_mul c).fun_add (hd_sq.const_mul s)
  convert hd_all using 1
  rw [boost1_sqrt_eq m c s x y hm hc hcs]
  field_simp [hω_pos.ne']

private lemma boost1_measure_invariant (m c s : ℝ) (hm : 0 < m) (hc : 0 < c) (hcs : c ^ 2 - s ^ 2 = 1) :
    let μ_m : MeasureTheory.Measure (ℝ × ℝ) :=
      MeasureTheory.volume.withDensity (fun p : ℝ × ℝ =>
        ENNReal.ofReal (1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2))))
    let φ : ℝ × ℝ → ℝ × ℝ := fun p =>
      (c * p.1 + s * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2), p.2)
    MeasureTheory.Measure.map φ μ_m = μ_m := by
  intro μ_m φ
  let ρ : ℝ × ℝ → ENNReal := fun p =>
    ENNReal.ofReal (1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)))
  have hφ_cont : Continuous φ := by
    have hsq : Continuous (fun p : ℝ × ℝ => Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)) :=
      Real.continuous_sqrt.comp
        ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))
    exact ((continuous_const.mul continuous_fst).add (continuous_const.mul hsq)).prodMk
      continuous_snd
  have hρ_meas : Measurable ρ := by
    have hsq : Continuous (fun p : ℝ × ℝ => Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)) :=
      Real.continuous_sqrt.comp
        ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))
    have hreal : Continuous (fun p : ℝ × ℝ => 1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2))) :=
      continuous_const.div (continuous_const.mul hsq) fun p =>
        (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))).ne'
    exact ENNReal.continuous_ofReal.measurable.comp hreal.measurable
  ext E hE
  rw [MeasureTheory.Measure.map_apply hφ_cont.measurable hE,
    MeasureTheory.withDensity_apply _ (hφ_cont.measurable hE),
    MeasureTheory.withDensity_apply _ hE,
    ← MeasureTheory.lintegral_indicator (hφ_cont.measurable hE),
    ← MeasureTheory.lintegral_indicator hE]
  -- Write both 2D `lintegral`s via Tonelli (`lintegral_prod_symm`) as `∫⁻ y, ∫⁻ x, ...`
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.lintegral_prod_symm _ (hρ_meas.indicator (hφ_cont.measurable hE)).aemeasurable,
    MeasureTheory.lintegral_prod_symm _ (hρ_meas.indicator hE).aemeasurable]
  refine MeasureTheory.lintegral_congr fun y => ?_
  -- For fixed `y`, apply 1D Jacobian `lintegral_image_eq_lintegral_abs_deriv_mul` to `ψ_y`
  let ψ : ℝ → ℝ := fun x => c * x + s * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)
  have hψ_inj : Function.Injective ψ := fun x₁ x₂ h => by
    have h1 := boost1_inv_left m c s x₁ y hm hc hcs
    have h2 := boost1_inv_left m c s x₂ y hm hc hcs
    dsimp [ψ] at h
    rw [← h1, ← h2, h]
  have hψ_surj : Function.Surjective ψ := fun u => by
    refine ⟨c * u - s * Real.sqrt (m ^ 2 + u ^ 2 + y ^ 2), ?_⟩
    have hinv := boost1_inv_left m c (-s) u y hm hc (by linarith)
    dsimp [ψ]
    simpa [sub_eq_add_neg, neg_mul] using hinv
  have himg : ψ '' Set.univ = Set.univ := Set.image_univ.trans hψ_surj.range_eq
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    MeasurableSet.univ
    (fun x _ => (boost1_hasDerivAt m c s y x hm hc hcs).hasDerivWithinAt)
    hψ_inj.injOn
    (fun u => E.indicator ρ (u, y))
  rw [himg, MeasureTheory.Measure.restrict_univ] at hjac
  rw [hjac]
  refine MeasureTheory.lintegral_congr fun x => ?_
  have hω_pos : 0 < Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hω'_pos : 0 < Real.sqrt (m ^ 2 + (ψ x) ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs : |Real.sqrt (m ^ 2 + (ψ x) ^ 2 + y ^ 2) / Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)| =
      Real.sqrt (m ^ 2 + (ψ x) ^ 2 + y ^ 2) / Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2) :=
    abs_of_pos (div_pos hω'_pos hω_pos)
  by_cases hmem : (ψ x, y) ∈ E
  · have hmem' : (x, y) ∈ φ ⁻¹' E := hmem
    rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
    dsimp [ρ, ψ]
    rw [habs, ← ENNReal.ofReal_mul (div_pos hω'_pos hω_pos).le]
    congr 1
    field_simp [hω_pos.ne', hω'_pos.ne']
    dsimp [ψ]; congr 1; ring
  · have hmem' : (x, y) ∉ φ ⁻¹' E := hmem
    rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem, mul_zero]

private lemma rot2d_measure_invariant (m θ : ℝ) (hm : 0 < m) :
    let μ_m : MeasureTheory.Measure (ℝ × ℝ) :=
      MeasureTheory.volume.withDensity (fun p : ℝ × ℝ =>
        ENNReal.ofReal (1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2))))
    let R_θ : ℝ × ℝ → ℝ × ℝ := fun p =>
      (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)
    MeasureTheory.Measure.map R_θ μ_m = μ_m := by
  intro μ_m R_θ
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := R_θ
      map_add' := fun p q => by ext <;> dsimp [R_θ] <;> ring
      map_smul' := fun c p => by ext <;> dsimp [R_θ] <;> ring }
  have hdet : LinearMap.det L = 1 := by
    have hmat : LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) L =
        !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [L, R_θ, LinearMap.toMatrix_apply]
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), hmat, Matrix.det_fin_two_of]
    have hsc := Real.cos_sq_add_sin_sq θ
    linarith
  have hmp : MeasureTheory.MeasurePreserving R_θ MeasureTheory.volume MeasureTheory.volume := by
    have hcont : Continuous R_θ :=
      ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).prodMk
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
    refine ⟨hcont.measurable, ?_⟩
    ext s hs
    rw [MeasureTheory.Measure.map_apply hcont.measurable hs]
    have h1 := MeasureTheory.Measure.addHaar_preimage_linearMap (μ := MeasureTheory.volume)
      (f := L) (by rw [hdet]; exact one_ne_zero) s
    simpa [L, hdet] using h1
  let ρ : ℝ × ℝ → ENNReal := fun p =>
    ENNReal.ofReal (1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)))
  have hρ_inv : ∀ p : ℝ × ℝ, ρ (R_θ p) = ρ p := fun p => by
    dsimp [ρ, R_θ]
    congr 4
    have hsc := Real.cos_sq_add_sin_sq θ
    calc m ^ 2 + (Real.cos θ * p.1 - Real.sin θ * p.2) ^ 2 +
          (Real.sin θ * p.1 + Real.cos θ * p.2) ^ 2
        = m ^ 2 + (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
      _ = m ^ 2 + 1 * (p.1 ^ 2 + p.2 ^ 2) := by rw [hsc]
      _ = m ^ 2 + p.1 ^ 2 + p.2 ^ 2 := by ring
  have hρ_meas : Measurable ρ := by
    have hsq : Continuous (fun p : ℝ × ℝ => Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)) :=
      Real.continuous_sqrt.comp
        ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))
    have hreal : Continuous (fun p : ℝ × ℝ => 1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2))) :=
      continuous_const.div (continuous_const.mul hsq) fun p =>
        (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))).ne'
    exact ENNReal.continuous_ofReal.measurable.comp hreal.measurable
  have hR_inv : Function.LeftInverse
      (fun p : ℝ × ℝ => (Real.cos (-θ) * p.1 - Real.sin (-θ) * p.2,
        Real.sin (-θ) * p.1 + Real.cos (-θ) * p.2)) R_θ := fun p => by
    have hsc := Real.cos_sq_add_sin_sq θ
    ext <;> dsimp [R_θ] <;> simp only [Real.cos_neg, Real.sin_neg]
    · linear_combination p.1 * hsc
    · linear_combination p.2 * hsc
  have hR_rinv : Function.RightInverse
      (fun p : ℝ × ℝ => (Real.cos (-θ) * p.1 - Real.sin (-θ) * p.2,
        Real.sin (-θ) * p.1 + Real.cos (-θ) * p.2)) R_θ := fun p => by
    have hsc := Real.cos_sq_add_sin_sq θ
    ext <;> dsimp [R_θ] <;> simp only [Real.cos_neg, Real.sin_neg]
    · linear_combination p.1 * hsc
    · linear_combination p.2 * hsc
  let eqv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := R_θ
      invFun := fun p => (Real.cos (-θ) * p.1 - Real.sin (-θ) * p.2,
        Real.sin (-θ) * p.1 + Real.cos (-θ) * p.2)
      left_inv := hR_inv
      right_inv := hR_rinv
      measurable_toFun := hmp.measurable
      measurable_invFun :=
        (((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).prodMk
          ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))).measurable }
  ext E hE
  rw [MeasureTheory.Measure.map_apply hmp.measurable hE,
    MeasureTheory.withDensity_apply _ (hmp.measurable hE),
    MeasureTheory.withDensity_apply _ hE]
  have hchg := hmp.setLIntegral_comp_preimage_emb eqv.measurableEmbedding ρ E
  simpa only [eqv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hρ_inv] using hchg

/-- Section 2.3/5.1 & 5.4: Concrete OS Hille–Yosida resolvent on any complete real Hilbert space
`H` with strongly continuous self-adjoint contraction semigroup `S : ℝ → (H →L[ℝ] H)` (matching
`#87`'s `H_OS`!), AND exact `(1, 2)` Lorentz-boost invariance of `MinkowskiVec.dot`,
`OnMassShell m`, `twoParticleInvMass m`, and the bare 2D mass-shell measure `μ_m` in every
spatial boost direction `θ : ℝ`:
1. **OS Hille–Yosida resolvent properties (`R_λ u = ∫_{0}^∞ e^{-λ t} S_t u dt`, `λ > 0`):** proves
 Bochner integrability, `‖R_λ u‖ ≤ ‖u‖ / λ`, symmetry `⟪R_λ u, v⟫ = ⟪u, R_λ v⟫`, positivity
 `0 ≤ ⟪u, R_λ u⟫`, exact **first resolvent identity** `R_λ u - R_μ u = (μ - λ) • R_λ (R_μ u)`
 (including `λ = μ`), and **spectral-gap extension to `λ > -r`** with `‖R_λ u‖ ≤ ‖u‖ / (λ + r)`
 whenever `‖S t u‖ ≤ e^{-r t} ‖u‖` (full generator reconstruction and physical Hamiltonian
 identification are not part of this theorem).
2. **Concrete `(1, 2)` Lorentz-boost invariance (`0 < m`, `0 < c`, `c² - s² = 1`, `θ : ℝ`):**
 for the general-direction `(1, 2)` boost `boostVec c s θ` and induced spatial boost
 `boostSpatial m c s θ`, proves exact preservation of Minkowski dot product, `OnMassShell m`,
 on-shell intertwining, `twoParticleInvMass m`, AND exact invariance
 `Measure.map (boostSpatial m c s θ) μ_m = μ_m` of the bare 2D mass-shell measure `μ_m`
 (arbitrary weighted measures `w · μ_m` additionally require boost invariance of `w`, and
 unweighted `μ_m` does not identify the physical scattering measure). -/
theorem sec5_os_hille_yosida_resolvent_and_lorentz_measure_invariance_proof :
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
       (S : ℝ → (H →L[ℝ] H)),
       S 0 = ContinuousLinearMap.id ℝ H →
       (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t)) →
       (∀ t : ℝ, 0 ≤ t → ∀ u v : H, @inner ℝ H _ (S t u) v = @inner ℝ H _ u (S t v)) →
       (∀ t : ℝ, 0 ≤ t → ∀ u : H, ‖S t u‖ ≤ ‖u‖) →
       (∀ u : H, ContinuousOn (fun t : ℝ => S t u) (Set.Ici 0)) →
       let R : ℝ → H → H := fun lam u => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t u
       (∀ lam : ℝ, 0 < lam → ∀ u : H,
         MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-lam * t) • S t u)
           (Set.Ioi 0) MeasureTheory.volume ∧
         ‖R lam u‖ ≤ ‖u‖ / lam) ∧
       (∀ lam : ℝ, 0 < lam → ∀ u v : H,
         @inner ℝ H _ (R lam u) v = @inner ℝ H _ u (R lam v)) ∧
       (∀ lam : ℝ, 0 < lam → ∀ u : H, 0 ≤ @inner ℝ H _ u (R lam u)) ∧
       (∀ lam μ : ℝ, 0 < lam → 0 < μ → ∀ u : H,
         R lam u - R μ u = (μ - lam) • R lam (R μ u)) ∧
       (∀ (r lam : ℝ) (u : H), 0 < lam + r →
         (∀ t : ℝ, 0 ≤ t → ‖S t u‖ ≤ Real.exp (-r * t) * ‖u‖) →
         MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-lam * t) • S t u)
           (Set.Ioi 0) MeasureTheory.volume ∧
         ‖R lam u‖ ≤ ‖u‖ / (lam + r))) ∧
    (∀ (m c s θ : ℝ), 0 < m → 0 < c → c ^ 2 - s ^ 2 = 1 →
       let rotVec : ℝ → MinkowskiVec → MinkowskiVec := fun α k =>
         ⟨k.e, Real.cos α * k.p1 - Real.sin α * k.p2, Real.sin α * k.p1 + Real.cos α * k.p2⟩
       let boostVec1 : MinkowskiVec → MinkowskiVec := fun k =>
         ⟨c * k.e + s * k.p1, c * k.p1 + s * k.e, k.p2⟩
       let boostVec : MinkowskiVec → MinkowskiVec := fun k => rotVec θ (boostVec1 (rotVec (-θ) k))
       let rot2D : ℝ → ℝ × ℝ → ℝ × ℝ := fun α p =>
         (Real.cos α * p.1 - Real.sin α * p.2, Real.sin α * p.1 + Real.cos α * p.2)
       let boostSpatial1 : ℝ × ℝ → ℝ × ℝ := fun p =>
         (c * p.1 + s * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2), p.2)
       let boostSpatial : ℝ × ℝ → ℝ × ℝ := fun p => rot2D θ (boostSpatial1 (rot2D (-θ) p))
       let μ_m : MeasureTheory.Measure (ℝ × ℝ) :=
         MeasureTheory.volume.withDensity (fun p : ℝ × ℝ =>
           ENNReal.ofReal (1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2))))
       (∀ k l : MinkowskiVec, (boostVec k).dot (boostVec l) = k.dot l) ∧
       (∀ k : MinkowskiVec, k.OnMassShell m → (boostVec k).OnMassShell m) ∧
       (∀ p : ℝ × ℝ,
         boostVec (MinkowskiVec.onShell m p.1 p.2) =
           MinkowskiVec.onShell m (boostSpatial p).1 (boostSpatial p).2) ∧
       (∀ q : (ℝ × ℝ) × (ℝ × ℝ),
         twoParticleInvMass m (boostSpatial q.1, boostSpatial q.2) = twoParticleInvMass m q) ∧
       MeasureTheory.Measure.map boostSpatial μ_m = μ_m) := by
  refine ⟨?_, ?_⟩
  · -- Part 1: OS Hille–Yosida resolvent on complete real Hilbert space `H`
    intro H _ _ _ S hS0 hSadd hSsymm hScontr hScont R
    have hgap_int_bd : ∀ (r lam : ℝ) (u : H), 0 < lam + r →
        (∀ t : ℝ, 0 ≤ t → ‖S t u‖ ≤ Real.exp (-r * t) * ‖u‖) →
        MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-lam * t) • S t u)
          (Set.Ioi 0) MeasureTheory.volume ∧
        ‖R lam u‖ ≤ ‖u‖ / (lam + r) := by
      intro r lam u hpos hdecay
      have hmeas : MeasureTheory.AEStronglyMeasurable
          (fun t : ℝ => Real.exp (-lam * t) • S t u)
          (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
        have hcont_ioi : ContinuousOn (fun t : ℝ => Real.exp (-lam * t) • S t u) (Set.Ioi 0) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).smul
            ((hScont u).mono Set.Ioi_subset_Ici_self)
        exact hcont_ioi.aestronglyMeasurable measurableSet_Ioi
      have hmaj : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(lam + r) * t) * ‖u‖)
          (Set.Ioi 0) MeasureTheory.volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -(lam + r) < 0) 0).mul_const ‖u‖
      have hpt : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi 0),
          ‖Real.exp (-lam * t) • S t u‖ ≤ Real.exp (-(lam + r) * t) * ‖u‖ := by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-lam * t) * ‖S t u‖
            ≤ Real.exp (-lam * t) * (Real.exp (-r * t) * ‖u‖) :=
              mul_le_mul_of_nonneg_left (hdecay t ht.le) (Real.exp_pos _).le
          _ = (Real.exp (-lam * t) * Real.exp (-r * t)) * ‖u‖ := by ring
          _ = Real.exp (-(lam + r) * t) * ‖u‖ := by
              rw [← Real.exp_add]; congr 2; ring
      have hint : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-lam * t) • S t u)
          (Set.Ioi 0) MeasureTheory.volume := hmaj.mono' hmeas hpt
      refine ⟨hint, ?_⟩
      have hval : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam + r) * t) * ‖u‖) = ‖u‖ / (lam + r) := by
        rw [MeasureTheory.integral_mul_const, integral_exp_mul_Ioi (by linarith : -(lam + r) < 0) 0]
        simp only [mul_zero, Real.exp_zero]
        field_simp [hpos.ne']
      calc ‖R lam u‖
          ≤ ∫ t in Set.Ioi (0 : ℝ), ‖Real.exp (-lam * t) • S t u‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam + r) * t) * ‖u‖ :=
            MeasureTheory.integral_mono_ae hint.norm hmaj hpt
        _ = ‖u‖ / (lam + r) := hval
    have hbase : ∀ lam : ℝ, 0 < lam → ∀ u : H,
        MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-lam * t) • S t u)
          (Set.Ioi 0) MeasureTheory.volume ∧
        ‖R lam u‖ ≤ ‖u‖ / lam := fun lam hlam u => by
      simpa using hgap_int_bd 0 lam u (by linarith) (fun t ht => by simpa using hScontr t ht u)
    refine ⟨hbase, ?_, ?_, ?_, hgap_int_bd⟩
    · -- Symmetry: `⟪R lam u, v⟫ = ⟪u, R lam v⟫`
      intro lam hlam u v
      have h1 : @inner ℝ H _ (R lam u) v =
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * @inner ℝ H _ (S t u) v := by
        rw [real_inner_comm]
        have hcomm := (innerSL ℝ v).integral_comp_comm (hbase lam hlam u).1
        change (innerSL ℝ v) (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t u) = _
        rw [← hcomm]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        simp [innerSL_apply_apply, real_inner_comm]
      have h2 : @inner ℝ H _ u (R lam v) =
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * @inner ℝ H _ u (S t v) := by
        have hcomm := (innerSL ℝ u).integral_comp_comm (hbase lam hlam v).1
        change (innerSL ℝ u) (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t v) = _
        rw [← hcomm]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        simp [innerSL_apply_apply]
      rw [h1, h2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hSsymm t (le_of_lt ht) u v]
    · -- Positivity: `0 ≤ ⟪u, R lam u⟫`
      intro lam hlam u
      have h2 : @inner ℝ H _ u (R lam u) =
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * @inner ℝ H _ u (S t u) := by
        have hcomm := (innerSL ℝ u).integral_comp_comm (hbase lam hlam u).1
        change (innerSL ℝ u) (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t u) = _
        rw [← hcomm]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        simp [innerSL_apply_apply]
      rw [h2]
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => ?_
      refine mul_nonneg (Real.exp_pos _).le ?_
      have hh : 0 ≤ t / 2 := by linarith
      have hsplit : t = t / 2 + t / 2 := by ring
      rw [hsplit, hSadd (t / 2) (t / 2) hh hh, ContinuousLinearMap.comp_apply,
        ← hSsymm (t / 2) hh u (S (t / 2) u)]
      exact real_inner_self_nonneg
    · -- First resolvent identity: `R lam u - R μ u = (μ - lam) • R lam (R μ u)`
      intro lam μ hlam hμ u
      by_cases heq : lam = μ
      · subst heq; simp
      have hne : μ - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      -- Step 1: Pull `S s` inside `R μ u` and shift `t ↦ τ = s + t`
      have hRR : R lam (R μ u) =
          ∫ s in Set.Ioi (0 : ℝ), ∫ τ in Set.Ioi (0 : ℝ),
            if s < τ then (Real.exp (-lam * s) * Real.exp (-μ * (τ - s))) • S τ u else 0 := by
        dsimp [R]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
        have hcomm := (S s).integral_comp_comm (hbase μ hμ u).1
        rw [← hcomm, ← MeasureTheory.integral_smul]
        have hrew : (∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-lam * s) • (S s) (Real.exp (-μ * t) • S t u)) =
            ∫ t in Set.Ioi (0 : ℝ),
              (Real.exp (-lam * s) * Real.exp (-μ * t)) • S (s + t) u := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
          rw [map_smul, smul_smul, ← ContinuousLinearMap.comp_apply, ← hSadd s t hs.le ht.le]
        rw [hrew]
        -- Change of variable `τ = s + t` via `measurePreserving_add_left`
        have hmp : MeasureTheory.MeasurePreserving (fun t : ℝ => s + t)
            MeasureTheory.volume MeasureTheory.volume :=
          MeasureTheory.measurePreserving_add_left MeasureTheory.volume s
        have hpre : (fun t : ℝ => s + t) ⁻¹' Set.Ioi s = Set.Ioi (0 : ℝ) := by
          ext t; simp
        have hchg := hmp.setIntegral_preimage_emb (MeasurableEquiv.addLeft s).measurableEmbedding
          (fun τ : ℝ => (Real.exp (-lam * s) * Real.exp (-μ * (τ - s))) • S τ u) (Set.Ioi s)
        rw [hpre] at hchg
        have hchg' : (∫ t in Set.Ioi (0 : ℝ),
              (Real.exp (-lam * s) * Real.exp (-μ * t)) • S (s + t) u) =
            ∫ τ in Set.Ioi s, (Real.exp (-lam * s) * Real.exp (-μ * (τ - s))) • S τ u := by
          simpa [add_sub_cancel_left] using hchg
        rw [hchg', ← MeasureTheory.integral_indicator measurableSet_Ioi]
        have hind : (∫ τ : ℝ, (Set.Ioi s).indicator
              (fun τ => (Real.exp (-lam * s) * Real.exp (-μ * (τ - s))) • S τ u) τ) =
            ∫ τ in Set.Ioi (0 : ℝ),
              if s < τ then (Real.exp (-lam * s) * Real.exp (-μ * (τ - s))) • S τ u else 0 := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
          by_cases h1 : s < τ
          · have h2 : 0 < τ := lt_trans hs h1
            simp [Set.indicator_of_mem, h1, h2]
          · by_cases h2 : 0 < τ
            · simp [Set.indicator_of_notMem, Set.indicator_of_mem, h1, h2]
            · simp [Set.indicator_of_notMem, h1, h2]
        exact hind
      -- Step 2: Joint integrability of `K (s, τ)` on `Ioi 0 ×ˢ Ioi 0` for Fubini
      let K : ℝ × ℝ → H := fun p =>
        if p.1 < p.2 then (Real.exp (-lam * p.1) * Real.exp (-μ * (p.2 - p.1))) • S p.2 u else 0
      let ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
      have hK_meas : MeasureTheory.AEStronglyMeasurable K (ν.prod ν) := by
        have hopen : IsOpen {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd
        have hK_eq : K = Set.indicator {p : ℝ × ℝ | p.1 < p.2}
            (fun p => (Real.exp (-lam * p.1) * Real.exp (-μ * (p.2 - p.1))) • S p.2 u) := by
          ext p; dsimp [K, Set.indicator]
        rw [hK_eq]
        have hcont_on : ContinuousOn
            (fun p : ℝ × ℝ => (Real.exp (-lam * p.1) * Real.exp (-μ * (p.2 - p.1))) • S p.2 u)
            (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
          have hsc : ContinuousOn
              (fun p : ℝ × ℝ => Real.exp (-lam * p.1) * Real.exp (-μ * (p.2 - p.1)))
              (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
            ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
              (Real.continuous_exp.comp
                (continuous_const.mul (continuous_snd.sub continuous_fst)))).continuousOn
          have hS2 : ContinuousOn (fun p : ℝ × ℝ => S p.2 u)
              (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
            (hScont u).comp continuous_snd.continuousOn (fun p hp => le_of_lt hp.2)
          exact hsc.smul hS2
        have hbase_m : MeasureTheory.AEStronglyMeasurable
            (fun p : ℝ × ℝ => (Real.exp (-lam * p.1) * Real.exp (-μ * (p.2 - p.1))) • S p.2 u)
            (ν.prod ν) := by
          dsimp [ν]
          rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod]
          exact hcont_on.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
        exact hbase_m.indicator hopen.measurableSet
      have hK_int : MeasureTheory.Integrable K (ν.prod ν) := by
        refine ⟨hK_meas, ?_⟩
        rw [MeasureTheory.HasFiniteIntegral, MeasureTheory.lintegral_prod _ hK_meas.enorm]
        have hinner : ∀ s : ℝ,
            (∫⁻ τ, ‖K (s, τ)‖ₑ ∂ν) ≤
              ENNReal.ofReal (Real.exp (-lam * s) * ‖u‖) *
                (∫⁻ t, ENNReal.ofReal (Real.exp (-μ * t)) ∂ν) := by
          intro s
          have hpt : ∀ᵐ τ ∂ν, ‖K (s, τ)‖ₑ ≤
              ENNReal.ofReal (Real.exp (-lam * s) * ‖u‖) *
                (Set.Ioi s).indicator (fun τ => ENNReal.ofReal (Real.exp (-μ * (τ - s)))) τ := by
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
            dsimp [K]
            by_cases hlt : s < τ
            · have hmem : τ ∈ Set.Ioi s := hlt
              simp only [hlt, ↓reduceIte, Set.indicator_of_mem hmem]
              have hle : ‖(Real.exp (-lam * s) * Real.exp (-μ * (τ - s))) • S τ u‖ ≤
                  Real.exp (-lam * s) * ‖u‖ * Real.exp (-μ * (τ - s)) := by
                rw [norm_smul, Real.norm_of_nonneg (by positivity)]
                have hc := hScontr τ hτ.le u
                calc Real.exp (-lam * s) * Real.exp (-μ * (τ - s)) * ‖S τ u‖
                    ≤ Real.exp (-lam * s) * Real.exp (-μ * (τ - s)) * ‖u‖ :=
                      mul_le_mul_of_nonneg_left hc (by positivity)
                  _ = Real.exp (-lam * s) * ‖u‖ * Real.exp (-μ * (τ - s)) := by ring
              rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal hle
            · have hnot : τ ∉ Set.Ioi s := hlt
              simp only [hlt, ↓reduceIte, Set.indicator_of_notMem hnot, enorm_zero, mul_zero, le_rfl]
          calc ∫⁻ τ, ‖K (s, τ)‖ₑ ∂ν
              ≤ ∫⁻ τ, ENNReal.ofReal (Real.exp (-lam * s) * ‖u‖) *
                  (Set.Ioi s).indicator (fun τ => ENNReal.ofReal (Real.exp (-μ * (τ - s)))) τ ∂ν :=
                MeasureTheory.lintegral_mono_ae hpt
            _ = ENNReal.ofReal (Real.exp (-lam * s) * ‖u‖) *
                ∫⁻ τ in Set.Ioi (0 : ℝ),
                  (Set.Ioi s).indicator (fun τ => ENNReal.ofReal (Real.exp (-μ * (τ - s)))) τ :=
                MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal (Real.exp (-lam * s) * ‖u‖) *
                ∫⁻ τ : ℝ,
                  (Set.Ioi s).indicator (fun τ => ENNReal.ofReal (Real.exp (-μ * (τ - s)))) τ :=
                mul_le_mul_of_nonneg_left (MeasureTheory.setLIntegral_le_lintegral _ _) zero_le
            _ = ENNReal.ofReal (Real.exp (-lam * s) * ‖u‖) *
                ∫⁻ t, ENNReal.ofReal (Real.exp (-μ * t)) ∂ν := by
                congr 1
                rw [MeasureTheory.lintegral_indicator measurableSet_Ioi]
                have hmp : MeasureTheory.MeasurePreserving (fun t : ℝ => s + t)
                    MeasureTheory.volume MeasureTheory.volume :=
                  MeasureTheory.measurePreserving_add_left MeasureTheory.volume s
                have hpre : (fun t : ℝ => s + t) ⁻¹' Set.Ioi s = Set.Ioi (0 : ℝ) := by ext t; simp
                have hchg := hmp.setLIntegral_comp_preimage_emb
                  (MeasurableEquiv.addLeft s).measurableEmbedding
                  (fun τ : ℝ => ENNReal.ofReal (Real.exp (-μ * (τ - s)))) (Set.Ioi s)
                simpa [hpre, add_sub_cancel_left, ν] using hchg.symm
        have hfin_lam : (∫⁻ s, ENNReal.ofReal (Real.exp (-lam * s) * ‖u‖) ∂ν) < ⊤ := by
          have hi := (integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).mul_const ‖u‖
          have hf := hi.hasFiniteIntegral
          rw [MeasureTheory.hasFiniteIntegral_iff_ofReal
            (Filter.Eventually.of_forall fun s => by positivity)] at hf
          exact hf
        have hfin_mu : (∫⁻ t, ENNReal.ofReal (Real.exp (-μ * t)) ∂ν) < ⊤ := by
          have hi := integrableOn_exp_mul_Ioi (by linarith : -μ < 0) 0
          have hf := hi.hasFiniteIntegral
          rw [MeasureTheory.hasFiniteIntegral_iff_ofReal
            (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)] at hf
          exact hf
        calc ∫⁻ s, ∫⁻ τ, ‖K (s, τ)‖ₑ ∂ν ∂ν
            ≤ ∫⁻ s, ENNReal.ofReal (Real.exp (-lam * s) * ‖u‖) *
                (∫⁻ t, ENNReal.ofReal (Real.exp (-μ * t)) ∂ν) ∂ν :=
              MeasureTheory.lintegral_mono hinner
          _ = (∫⁻ s, ENNReal.ofReal (Real.exp (-lam * s) * ‖u‖) ∂ν) *
                (∫⁻ t, ENNReal.ofReal (Real.exp (-μ * t)) ∂ν) :=
              MeasureTheory.lintegral_mul_const' _ _ hfin_mu.ne
          _ < ⊤ := ENNReal.mul_lt_top hfin_lam hfin_mu
      -- Step 3: Swap `(s, τ)` and evaluate the elementary exponential `s`-integral on `(0, τ)`
      rw [hRR]
      change R lam u - R μ u = (μ - lam) • ∫ s, ∫ τ, K (s, τ) ∂ν ∂ν
      rw [MeasureTheory.integral_integral_swap hK_int, ← MeasureTheory.integral_smul]
      have hsub_eq : R lam u - R μ u =
          ∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-lam * τ) - Real.exp (-μ * τ)) • S τ u := by
        dsimp [R]
        rw [← MeasureTheory.integral_sub (hbase lam hlam u).1 (hbase μ hμ u).1]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ => by
          rw [sub_smul]
      rw [hsub_eq]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) => ?_
      have hinner_eval : (∫ s in Set.Ioi (0 : ℝ), K (s, τ)) =
          (∫ s in Set.Ioo (0 : ℝ) τ, Real.exp ((μ - lam) * s)) • (Real.exp (-μ * τ) • S τ u) := by
        have hioo : (∫ s in Set.Ioi (0 : ℝ), K (s, τ)) =
            ∫ s in Set.Ioo (0 : ℝ) τ,
              Real.exp ((μ - lam) * s) • (Real.exp (-μ * τ) • S τ u) := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
            ← MeasureTheory.integral_indicator measurableSet_Ioo]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
          by_cases h1 : 0 < s ∧ s < τ
          · have hmem_i : s ∈ Set.Ioi (0 : ℝ) := h1.1
            have hmem_o : s ∈ Set.Ioo (0 : ℝ) τ := h1
            rw [Set.indicator_of_mem hmem_i, Set.indicator_of_mem hmem_o]
            dsimp [K]
            simp only [h1.2, ↓reduceIte, smul_smul]
            congr 1
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          · have hnot : s ∉ Set.Ioo (0 : ℝ) τ := h1
            rw [Set.indicator_of_notMem hnot]
            by_cases hpos : 0 < s
            · have hmem_i : s ∈ Set.Ioi (0 : ℝ) := hpos
              have hge : ¬ s < τ := fun hlt => h1 ⟨hpos, hlt⟩
              rw [Set.indicator_of_mem hmem_i]
              dsimp [K]
              simp only [hge, ↓reduceIte]
            · have hnot_i : s ∉ Set.Ioi (0 : ℝ) := hpos
              rw [Set.indicator_of_notMem hnot_i]
        rw [hioo, integral_smul_const]
      change (Real.exp (-lam * τ) - Real.exp (-μ * τ)) • S τ u =
        (μ - lam) • ∫ s in Set.Ioi (0 : ℝ), K (s, τ)
      rw [hinner_eval, smul_smul, smul_smul]
      congr 1
      have hexp_int := exp_interval_integral_scaled (μ - lam) τ hne hτ.le
      calc Real.exp (-lam * τ) - Real.exp (-μ * τ)
          = (Real.exp ((μ - lam) * τ) - 1) * Real.exp (-μ * τ) := by
              rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
        _ = ((μ - lam) * ∫ s in Set.Ioo (0 : ℝ) τ, Real.exp ((μ - lam) * s)) *
              Real.exp (-μ * τ) := by rw [hexp_int]
        _ = (μ - lam) * (∫ s in Set.Ioo (0 : ℝ) τ, Real.exp ((μ - lam) * s)) *
              Real.exp (-μ * τ) := by ring
  · -- Part 2: Concrete `(1, 2)` Lorentz-boost invariance (all spatial directions `θ : ℝ`)
    intro m c s θ hm hc hcs rotVec boostVec1 boostVec rot2D boostSpatial1 boostSpatial μ_m
    have hrot_dot : ∀ α (k l : MinkowskiVec), (rotVec α k).dot (rotVec α l) = k.dot l := by
      intro α k l
      dsimp [rotVec, MinkowskiVec.dot]
      have hsc := Real.cos_sq_add_sin_sq α
      linear_combination -(k.p1 * l.p1 + k.p2 * l.p2) * hsc
    have hb1_dot : ∀ k l : MinkowskiVec, (boostVec1 k).dot (boostVec1 l) = k.dot l := by
      intro k l
      dsimp [boostVec1, MinkowskiVec.dot]
      linear_combination (k.e * l.e - k.p1 * l.p1) * hcs
    have hdot : ∀ k l : MinkowskiVec, (boostVec k).dot (boostVec l) = k.dot l := fun k l => by
      dsimp [boostVec]
      rw [hrot_dot, hb1_dot, hrot_dot]
    have hshell : ∀ k : MinkowskiVec, k.OnMassShell m → (boostVec k).OnMassShell m := by
      intro k ⟨hke, hkn⟩
      refine ⟨?_, ?_⟩
      · -- Future energy `> 0`
        dsimp [boostVec, boostVec1, rotVec]
        set x := Real.cos (-θ) * k.p1 - Real.sin (-θ) * k.p2
        set y := Real.sin (-θ) * k.p1 + Real.cos (-θ) * k.p2
        have hxy : x ^ 2 + y ^ 2 = k.p1 ^ 2 + k.p2 ^ 2 := by
          have hsc := Real.cos_sq_add_sin_sq (-θ)
          dsimp [x, y]; linear_combination (k.p1 ^ 2 + k.p2 ^ 2) * hsc
        have hke_eq : k.e = Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2) := by
          have h1 : k.e ^ 2 = m ^ 2 + x ^ 2 + y ^ 2 := by
            unfold MinkowskiVec.normSq MinkowskiVec.dot at hkn
            linarith
          rw [← h1, Real.sqrt_sq hke.le]
        rw [hke_eq]
        exact boost1_energy_pos m c s x y hm hc hcs
      · unfold MinkowskiVec.normSq
        exact (hdot k k).trans hkn
    have hintertwine : ∀ p : ℝ × ℝ,
        boostVec (MinkowskiVec.onShell m p.1 p.2) =
          MinkowskiVec.onShell m (boostSpatial p).1 (boostSpatial p).2 := by
      intro p
      dsimp [boostVec, boostVec1, rotVec, boostSpatial, boostSpatial1, rot2D, MinkowskiVec.onShell]
      set x := Real.cos (-θ) * p.1 - Real.sin (-θ) * p.2
      set y := Real.sin (-θ) * p.1 + Real.cos (-θ) * p.2
      have hxy : x ^ 2 + y ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
        have hsc := Real.cos_sq_add_sin_sq (-θ)
        dsimp [x, y]; linear_combination (p.1 ^ 2 + p.2 ^ 2) * hsc
      have hsq1 : m ^ 2 + p.1 ^ 2 + p.2 ^ 2 = m ^ 2 + x ^ 2 + y ^ 2 := by linarith
      set x' := c * x + s * Real.sqrt (m ^ 2 + x ^ 2 + y ^ 2)
      have hxy' : (Real.cos θ * x' - Real.sin θ * y) ^ 2 +
          (Real.sin θ * x' + Real.cos θ * y) ^ 2 = x' ^ 2 + y ^ 2 := by
        have hsc := Real.cos_sq_add_sin_sq θ
        linear_combination (x' ^ 2 + y ^ 2) * hsc
      have hsq2 : m ^ 2 + (Real.cos θ * x' - Real.sin θ * y) ^ 2 +
          (Real.sin θ * x' + Real.cos θ * y) ^ 2 = m ^ 2 + x' ^ 2 + y ^ 2 := by linarith
      rw [hsq1, hsq2]
      have hbe := boost1_sqrt_eq m c s x y hm hc hcs
      congr 1
      exact hbe.symm
    have hinv_mass : ∀ q : (ℝ × ℝ) × (ℝ × ℝ),
        twoParticleInvMass m (boostSpatial q.1, boostSpatial q.2) = twoParticleInvMass m q := by
      intro q
      unfold twoParticleInvMass
      rw [← hintertwine q.1, ← hintertwine q.2]
      have hadd : (boostVec (MinkowskiVec.onShell m q.1.1 q.1.2)).add
            (boostVec (MinkowskiVec.onShell m q.2.1 q.2.2)) =
          boostVec ((MinkowskiVec.onShell m q.1.1 q.1.2).add
            (MinkowskiVec.onShell m q.2.1 q.2.2)) := by
        dsimp [boostVec, boostVec1, rotVec, MinkowskiVec.add]
        congr 1 <;> ring
      rw [hadd]
      unfold MinkowskiVec.normSq
      rw [hdot]
    have hmeas_inv : MeasureTheory.Measure.map boostSpatial μ_m = μ_m := by
      have hcont_rot : ∀ α : ℝ, Continuous (rot2D α) := fun α =>
        ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).prodMk
          ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
      have hcont_b1 : Continuous boostSpatial1 := by
        have hsq : Continuous (fun p : ℝ × ℝ => Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)) :=
          Real.continuous_sqrt.comp
            ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))
        exact ((continuous_const.mul continuous_fst).add (continuous_const.mul hsq)).prodMk
          continuous_snd
      have hcomp : boostSpatial = rot2D θ ∘ (boostSpatial1 ∘ rot2D (-θ)) := rfl
      rw [hcomp, ← MeasureTheory.Measure.map_map (hcont_rot θ).measurable
            (hcont_b1.comp (hcont_rot (-θ))).measurable,
          ← MeasureTheory.Measure.map_map hcont_b1.measurable (hcont_rot (-θ)).measurable,
          rot2d_measure_invariant m (-θ) hm,
          boost1_measure_invariant m c s hm hc hcs,
          rot2d_measure_invariant m θ hm]
    exact ⟨hdot, hshell, hintertwine, hinv_mass, hmeas_inv⟩

end IsingStableParticles.Proofs
