-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Proofs.FiniteIsing

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators Matrix

/-! ### Part 1: Symmetry and positive definiteness of `torusTransferMatrix` (`β > 0`) -/

private lemma exp_beta_spin_mul (β : ℝ) (a b : Bool) :
    Real.exp (β * (spinVal a * spinVal b)) =
      Real.cosh β + Real.sinh β * (spinVal a * spinVal b) := by
  cases a <;> cases b <;> dsimp [spinVal]
  · simp [Real.cosh_add_sinh]
  · rw [show β * (-1 * 1) = -β by ring, ← Real.cosh_sub_sinh]; ring
  · rw [show β * (1 * -1) = -β by ring, ← Real.cosh_sub_sinh]; ring
  · simp [Real.cosh_add_sinh]

private lemma torusTransferMatrix_isHermitian (w1 w2 R : ℕ)
    [NeZero (w1 * R)] [NeZero (w2 * R)] (β h : ℝ) :
    (torusTransferMatrix w1 w2 R β h).IsHermitian := by
  ext s s'
  simp only [Matrix.conjTranspose_apply, star_trivial, torusTransferMatrix]
  congr 1
  have hsum : (∑ i : TorusRow w1 w2 R, spinVal (s' i) * spinVal (s i)) =
      ∑ i : TorusRow w1 w2 R, spinVal (s i) * spinVal (s' i) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hsum]
  ring

private lemma torusTransferMatrix_entry_pos (w1 w2 R : ℕ)
    [NeZero (w1 * R)] [NeZero (w2 * R)] (β h : ℝ)
    (s s' : SpinConfig (TorusRow w1 w2 R)) :
    0 < torusTransferMatrix w1 w2 R β h s s' :=
  Real.exp_pos _

/-- Walsh–Fourier orthogonality on `SpinConfig Λ`:
`∑_{A ⊆ Λ} ∏_{i ∈ A} (σ_i τ_i) = 2^{|Λ|}` if `σ = τ` and `0` otherwise. -/
private lemma walsh_sum_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (s t : SpinConfig Λ) :
    (∑ A : Finset Λ, ∏ i ∈ A, (spinVal (s i) * spinVal (t i))) =
      if s = t then (2 : ℝ) ^ (Fintype.card Λ) else 0 := by
  have hprod : (∏ i : Λ, ((1 : ℝ) + spinVal (s i) * spinVal (t i))) =
      ∑ A : Finset Λ, ∏ i ∈ A, (spinVal (s i) * spinVal (t i)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  rw [← hprod]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte]
    have hpt : ∀ i : Λ, (1 : ℝ) + spinVal (s i) * spinVal (s i) = 2 := fun i => by
      cases s i <;> norm_num [spinVal]
    simp_rw [hpt, Finset.prod_const, Finset.card_univ]
  · simp only [hst, ↓reduceIte]
    have hex : ∃ i : Λ, s i ≠ t i := by
      by_contra hall; push Not at hall; exact hst (funext hall)
    obtain ⟨i0, hi0⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
    cases hsi : s i0 <;> cases hti : t i0 <;> simp_all [spinVal]

/-- Positive definiteness of `torusTransferMatrix` for every `β > 0` via Walsh–Fourier expansion
`exp(β s_i s'_i) = cosh β + sinh β · s_i s'_i`. -/
private lemma torusTransferMatrix_posDef (w1 w2 R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)]
    (β h : ℝ) (hβ : 0 < β) :
    Matrix.PosDef (torusTransferMatrix w1 w2 R β h) := by
  let Λ := TorusRow w1 w2 R
  have hHerm := torusTransferMatrix_isHermitian w1 w2 R β h
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v hv => ?_⟩
  simp only [star_trivial]
  let u : SpinConfig Λ → ℝ := fun s => Real.exp ((1 / 2 : ℝ) * torusRowPotential w1 w2 R β h s) * v s
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hv; funext s
    have hs := congrFun h0 s
    dsimp [u] at hs
    exact (mul_eq_zero.mp hs).resolve_left (Real.exp_pos _).ne'
  have hquad_eq : dotProduct v (Matrix.mulVec (torusTransferMatrix w1 w2 R β h) v) =
      ∑ A : Finset Λ,
        (Real.cosh β) ^ (Finset.univ \ A).card * (Real.sinh β) ^ A.card *
        (∑ s : SpinConfig Λ, u s * ∏ i ∈ A, spinVal (s i)) ^ 2 := by
    have hK_expand : ∀ s s' : SpinConfig Λ,
        torusTransferMatrix w1 w2 R β h s s' * v s * v s' =
        ∑ A : Finset Λ,
          (Real.cosh β) ^ (Finset.univ \ A).card * (Real.sinh β) ^ A.card *
          ((u s * ∏ i ∈ A, spinVal (s i)) * (u s' * ∏ i ∈ A, spinVal (s' i))) := by
      intro s s'
      have hexp : torusTransferMatrix w1 w2 R β h s s' =
          Real.exp ((1 / 2 : ℝ) * torusRowPotential w1 w2 R β h s) *
          Real.exp ((1 / 2 : ℝ) * torusRowPotential w1 w2 R β h s') *
          ∏ i : Λ, Real.exp (β * (spinVal (s i) * spinVal (s' i))) := by
        unfold torusTransferMatrix
        rw [Real.exp_add, Real.exp_add, ← Real.exp_sum, Finset.mul_sum]
        ring
      have hprod : (∏ i : Λ, Real.exp (β * (spinVal (s i) * spinVal (s' i)))) =
          ∑ A : Finset Λ,
            (Real.cosh β) ^ (Finset.univ \ A).card * (Real.sinh β) ^ A.card *
            ((∏ i ∈ A, spinVal (s i)) * (∏ i ∈ A, spinVal (s' i))) := by
        have hpt : ∀ i : Λ, Real.exp (β * (spinVal (s i) * spinVal (s' i))) =
            Real.sinh β * (spinVal (s i) * spinVal (s' i)) + Real.cosh β := fun i => by
          rw [exp_beta_spin_mul, add_comm]
        simp_rw [hpt]
        rw [Finset.prod_add, Finset.powerset_univ]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const]
        ring
      rw [hexp, hprod]
      have hu_prod : Real.exp ((1 / 2 : ℝ) * torusRowPotential w1 w2 R β h s) *
          Real.exp ((1 / 2 : ℝ) * torusRowPotential w1 w2 R β h s') * v s * v s' = u s * u s' := by
        dsimp [u]; ring
      rw [show Real.exp ((1 / 2 : ℝ) * torusRowPotential w1 w2 R β h s) *
          Real.exp ((1 / 2 : ℝ) * torusRowPotential w1 w2 R β h s') *
          (∑ A : Finset Λ, (Real.cosh β) ^ (Finset.univ \ A).card * (Real.sinh β) ^ A.card *
            ((∏ i ∈ A, spinVal (s i)) * (∏ i ∈ A, spinVal (s' i)))) * v s * v s' =
          (u s * u s') * (∑ A : Finset Λ, (Real.cosh β) ^ (Finset.univ \ A).card * (Real.sinh β) ^ A.card *
            ((∏ i ∈ A, spinVal (s i)) * (∏ i ∈ A, spinVal (s' i)))) by rw [← hu_prod]; ring]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => by ring
    unfold dotProduct Matrix.mulVec
    calc
      (∑ s : SpinConfig Λ, v s * ∑ s' : SpinConfig Λ, torusTransferMatrix w1 w2 R β h s s' * v s')
          = ∑ s : SpinConfig Λ, ∑ s' : SpinConfig Λ, torusTransferMatrix w1 w2 R β h s s' * v s * v s' := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ => by ring
      _ = ∑ s : SpinConfig Λ, ∑ s' : SpinConfig Λ, ∑ A : Finset Λ,
            (Real.cosh β) ^ (Finset.univ \ A).card * (Real.sinh β) ^ A.card *
            ((u s * ∏ i ∈ A, spinVal (s i)) * (u s' * ∏ i ∈ A, spinVal (s' i))) := by
            simp_rw [hK_expand]
      _ = ∑ A : Finset Λ,
            (Real.cosh β) ^ (Finset.univ \ A).card * (Real.sinh β) ^ A.card *
            (∑ s : SpinConfig Λ, u s * ∏ i ∈ A, spinVal (s i)) ^ 2 := by
            rw [Finset.sum_comm]
            have hswap : (∑ s' : SpinConfig Λ, ∑ s : SpinConfig Λ, ∑ A : Finset Λ,
                (Real.cosh β) ^ (Finset.univ \ A).card * (Real.sinh β) ^ A.card *
                ((u s * ∏ i ∈ A, spinVal (s i)) * (u s' * ∏ i ∈ A, spinVal (s' i)))) =
              ∑ A : Finset Λ, ∑ s' : SpinConfig Λ, ∑ s : SpinConfig Λ,
                (Real.cosh β) ^ (Finset.univ \ A).card * (Real.sinh β) ^ A.card *
                ((u s * ∏ i ∈ A, spinVal (s i)) * (u s' * ∏ i ∈ A, spinVal (s' i))) := by
              trans (∑ s' : SpinConfig Λ, ∑ A : Finset Λ, ∑ s : SpinConfig Λ,
                (Real.cosh β) ^ (Finset.univ \ A).card * (Real.sinh β) ^ A.card *
                ((u s * ∏ i ∈ A, spinVal (s i)) * (u s' * ∏ i ∈ A, spinVal (s' i))))
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · exact Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun A _ => ?_
            simp_rw [← Finset.mul_sum]
            congr 1
            calc (∑ s' : SpinConfig Λ, ∑ s : SpinConfig Λ,
                    (u s * ∏ i ∈ A, spinVal (s i)) * (u s' * ∏ i ∈ A, spinVal (s' i)))
                = ∑ s' : SpinConfig Λ, (∑ s : SpinConfig Λ, u s * ∏ i ∈ A, spinVal (s i)) *
                    (u s' * ∏ i ∈ A, spinVal (s' i)) :=
                  Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
              _ = (∑ s : SpinConfig Λ, u s * ∏ i ∈ A, spinVal (s i)) *
                    (∑ s' : SpinConfig Λ, u s' * ∏ i ∈ A, spinVal (s' i)) :=
                  (Finset.mul_sum _ _ _).symm
              _ = (∑ s : SpinConfig Λ, u s * ∏ i ∈ A, spinVal (s i)) ^ 2 := (sq _).symm
  rw [hquad_eq]
  have hcosh_pos : 0 < Real.cosh β := Real.cosh_pos β
  have hsinh_pos : 0 < Real.sinh β := by
    rw [Real.sinh_eq]
    have hlt : Real.exp (-β) < Real.exp β := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hterm_nn : ∀ A : Finset Λ, 0 ≤
      (Real.cosh β) ^ (Finset.univ \ A).card * (Real.sinh β) ^ A.card *
      (∑ s : SpinConfig Λ, u s * ∏ i ∈ A, spinVal (s i)) ^ 2 := fun A => by positivity
  have hex_nz : ∃ A : Finset Λ, (∑ s : SpinConfig Λ, u s * ∏ i ∈ A, spinVal (s i)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu_ne; funext t
    have h0 : (∑ A : Finset Λ, (∏ i ∈ A, spinVal (t i)) *
        (∑ s : SpinConfig Λ, u s * ∏ i ∈ A, spinVal (s i))) = 0 := by
      simp [hall]
    have h1 : (∑ A : Finset Λ, (∏ i ∈ A, spinVal (t i)) *
        (∑ s : SpinConfig Λ, u s * ∏ i ∈ A, spinVal (s i))) =
        (2 : ℝ) ^ (Fintype.card Λ) * u t := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ s : SpinConfig Λ,
          (∑ A : Finset Λ, (∏ i ∈ A, spinVal (t i)) * (u s * ∏ i ∈ A, spinVal (s i))) =
          u s * (if t = s then (2 : ℝ) ^ (Fintype.card Λ) else 0) := by
        intro s
        rw [← walsh_sum_eq t s, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.prod_mul_distrib]; ring
      simp_rw [hinner]
      simp [mul_comm]
    have h2 : (2 : ℝ) ^ (Fintype.card Λ) * u t = 0 := h1.symm.trans h0
    exact (mul_eq_zero.mp h2).resolve_left (by positivity)
  obtain ⟨A0, hA0⟩ := hex_nz
  refine Finset.sum_pos' (fun A _ => hterm_nn A) ⟨A0, Finset.mem_univ _, ?_⟩
  exact mul_pos (mul_pos (pow_pos hcosh_pos _) (pow_pos hsinh_pos _)) (sq_pos_of_ne_zero hA0)

/-! ### Part 2: Symmetric Perron–Frobenius for entrywise strictly positive `PosDef` matrices -/

/-- Symmetric Perron–Frobenius theorem: every real symmetric entrywise strictly positive
`Matrix.PosDef` matrix `T` on a nonempty finite type `α` admits a unique simple top eigenvalue
`lam > 0`, a strictly positive unit eigenvector `ξ > 0`, and an orthonormal eigenbasis `{v_i}`
with `v_0 = ξ` and all remaining eigenvalues strictly in `(0, lam)`. -/
private lemma symmetric_perron_frobenius {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (T : Matrix α α ℝ) (hPos : T.PosDef) (hEntry : ∀ s s' : α, 0 < T s s') :
    ∃ (lam : ℝ) (ξ : α → ℝ) (eigs : Fin (Fintype.card α) → ℝ)
      (v : Fin (Fintype.card α) → α → ℝ),
      0 < lam ∧ (∀ s, 0 < ξ s) ∧
      eigs ⟨0, Fintype.card_pos⟩ = lam ∧
      (∀ i : Fin (Fintype.card α), i ≠ ⟨0, Fintype.card_pos⟩ → 0 < eigs i ∧ eigs i < lam) ∧
      v ⟨0, Fintype.card_pos⟩ = ξ ∧
      (∀ i j, (∑ s : α, v i s * v j s) = if i = j then 1 else 0) ∧
      (∀ i, Matrix.mulVec T (v i) = (eigs i) • v i) := by
  have hH : T.IsHermitian := hPos.isHermitian
  let μ : α → ℝ := hH.eigenvalues
  have hμ_pos : ∀ i : α, 0 < μ i := hPos.eigenvalues_pos
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ μ Finset.univ_nonempty
  set lam : ℝ := μ i0 with hlam_def
  have hlam_pos : 0 < lam := hμ_pos i0
  let eb := hH.eigenvectorBasis
  have heb_mul : ∀ i : α, Matrix.mulVec T (eb i) = (μ i) • (eb i) := fun i => by
    simpa [eb, μ] using hH.mulVec_eigenvectorBasis i
  have heb_orth : ∀ i j : α, (∑ s : α, eb i s * eb j s) = if i = j then 1 else 0 := by
    intro i j
    have h : inner ℝ (eb i) (eb j) = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp [eb.orthonormal.1 i]
      · simp [hij, eb.orthonormal.2 hij]
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  -- Spectral expansion of `dotProduct u (T *ᵥ u)` for any `u : α → ℝ`
  have hspec_quad : ∀ u : α → ℝ,
      dotProduct u (Matrix.mulVec T u) = ∑ i : α, μ i * (∑ s : α, eb i s * u s) ^ 2 ∧
      (∑ s : α, (u s) ^ 2) = ∑ i : α, (∑ s : α, eb i s * u s) ^ 2 := by
    intro u
    let eu : EuclideanSpace ℝ α := WithLp.toLp 2 u
    have hparseval : ∑ i : α, (inner ℝ (eb i) eu) ^ 2 = ‖eu‖ ^ 2 := by
      have h := eb.sum_sq_norm_inner_right eu
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hinner : ∀ i : α, inner ℝ (eb i) eu = ∑ s : α, eb i s * u s := fun i => by
      simp [eu, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hnorm : ‖eu‖ ^ 2 = ∑ s : α, (u s) ^ 2 := by
      simp [eu, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hsum_u : u = ∑ i : α, (∑ s : α, eb i s * u s) • (eb i : α → ℝ) := by
      have h := eb.sum_repr' eu
      funext s
      have hs := congrArg (fun x : EuclideanSpace ℝ α => x s) h.symm
      simpa [eu, hinner, Finset.sum_apply, Pi.smul_apply] using hs
    have hTu : Matrix.mulVec T u = ∑ i : α, (μ i * ∑ s : α, eb i s * u s) • (eb i : α → ℝ) := by
      conv_lhs => rw [hsum_u]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, heb_mul i, smul_smul, mul_comm]
    have hq_aux : ∀ (coeff : α → ℝ),
        u = ∑ i : α, coeff i • (eb i : α → ℝ) →
        Matrix.mulVec T u = ∑ i : α, (μ i * coeff i) • (eb i : α → ℝ) →
        dotProduct u (Matrix.mulVec T u) = ∑ i : α, μ i * (coeff i) ^ 2 := by
      intro coeff hsum_u' hTu'
      rw [hTu']
      conv_lhs => arg 1; rw [hsum_u']
      unfold dotProduct
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ i : α, (∑ s : α, ∑ j : α,
          coeff i * eb i s * (μ j * coeff j * eb j s)) =
          μ i * (coeff i) ^ 2 := by
        intro i
        rw [Finset.sum_comm]
        have h2 : ∀ j : α, (∑ s : α,
            coeff i * eb i s * (μ j * coeff j * eb j s)) =
            coeff i * (μ j * coeff j) * (∑ s : α, eb i s * eb j s) := by
          intro j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        simp_rw [h2, heb_orth]
        simp [sq]; ring
      exact Finset.sum_congr rfl fun i _ => h1 i
    have hq : dotProduct u (Matrix.mulVec T u) = ∑ i : α, μ i * (∑ s : α, eb i s * u s) ^ 2 :=
      hq_aux (fun i => ∑ s : α, eb i s * u s) hsum_u hTu
    exact ⟨hq, by rw [← hnorm, ← hparseval]; simp_rw [hinner]⟩
  -- Every unit top eigenvector `w` of `T` has strictly constant sign (`∀ s, 0 < |w s|` and `w = |w|` or `w = -|w|`)
  have htop_const_sign : ∀ w : α → ℝ, (∑ s : α, (w s) ^ 2) = 1 → Matrix.mulVec T w = lam • w →
      (∀ s : α, 0 < |w s|) ∧ ((∀ s, 0 < w s) ∨ (∀ s, w s < 0)) := by
    intro w hw_unit hw_eig
    let aw : α → ℝ := fun s => |w s|
    have haw_unit : ∑ s : α, (aw s) ^ 2 = 1 := by
      simpa [aw, sq_abs] using hw_unit
    have hq_w : dotProduct w (Matrix.mulVec T w) = lam := by
      rw [hw_eig]
      unfold dotProduct
      simp_rw [Pi.smul_apply, smul_eq_mul]
      have : (∑ s : α, w s * (lam * w s)) = lam * ∑ s : α, (w s) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [this, hw_unit, mul_one]
    have hq_aw_le : dotProduct aw (Matrix.mulVec T aw) ≤ lam := by
      have hsp := hspec_quad aw
      rw [hsp.1]
      calc
        ∑ i : α, μ i * (∑ s : α, eb i s * aw s) ^ 2
            ≤ ∑ i : α, lam * (∑ s : α, eb i s * aw s) ^ 2 :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_right (hi0_max i (Finset.mem_univ _)) (sq_nonneg _)
        _ = lam * ∑ i : α, (∑ s : α, eb i s * aw s) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = lam * ∑ s : α, (aw s) ^ 2 := by rw [← hsp.2]
        _ = lam := by rw [haw_unit, mul_one]
    have hq_le_aw : dotProduct w (Matrix.mulVec T w) ≤ dotProduct aw (Matrix.mulVec T aw) := by
      change (∑ s : α, w s * ∑ s' : α, T s s' * w s') ≤ ∑ s : α, aw s * ∑ s' : α, T s s' * aw s'
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun s' _ => ?_
      have hTpos := (hEntry s s').le
      have habs : w s * w s' ≤ |w s| * |w s'| := by
        rw [← abs_mul]; exact le_abs_self _
      dsimp [aw]; nlinarith
    have hq_aw_eq : dotProduct aw (Matrix.mulVec T aw) = lam := le_antisymm hq_aw_le (hq_w ▸ hq_le_aw)
    -- Deduce `T *ᵥ aw = lam • aw`
    have haw_eig : Matrix.mulVec T aw = lam • aw := by
      have hsp := hspec_quad aw
      have hdiff_zero : ∑ i : α, (lam - μ i) * (∑ s : α, eb i s * aw s) ^ 2 = 0 := by
        have h1 : (∑ i : α, (lam - μ i) * (∑ s : α, eb i s * aw s) ^ 2) =
            lam * (∑ i : α, (∑ s : α, eb i s * aw s) ^ 2) -
            (∑ i : α, μ i * (∑ s : α, eb i s * aw s) ^ 2) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [h1, ← hsp.1, ← hsp.2, haw_unit, mul_one, hq_aw_eq, sub_self]
      have hcoeff_zero : ∀ i : α, μ i ≠ lam → (∑ s : α, eb i s * aw s) = 0 := by
        intro i hne
        have hterm0 : (lam - μ i) * (∑ s : α, eb i s * aw s) ^ 2 = 0 := by
          have hnn : ∀ j ∈ (Finset.univ : Finset α),
              0 ≤ (lam - μ j) * (∑ s : α, eb j s * aw s) ^ 2 := fun j _ =>
            mul_nonneg (sub_nonneg.mpr (hi0_max j (Finset.mem_univ _))) (sq_nonneg _)
          exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff_zero i (Finset.mem_univ _)
        have hlt : 0 < lam - μ i := sub_pos.mpr (lt_of_le_of_ne (hi0_max i (Finset.mem_univ _)) hne)
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left hlt.ne')
      let eau : EuclideanSpace ℝ α := WithLp.toLp 2 aw
      have hinner : ∀ i : α, inner ℝ (eb i) eau = ∑ s : α, eb i s * aw s := fun i => by
        simp [eau, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      have hsum_aw : aw = ∑ i : α, (∑ s : α, eb i s * aw s) • (eb i : α → ℝ) := by
        have h := eb.sum_repr' eau
        funext s
        have hs := congrArg (fun x : EuclideanSpace ℝ α => x s) h.symm
        simpa [eau, hinner, Finset.sum_apply, Pi.smul_apply] using hs
      conv_lhs => rw [hsum_aw]
      rw [Matrix.mulVec_sum]
      conv_rhs => rw [hsum_aw, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, heb_mul i, smul_smul, smul_smul]
      by_cases hμeq : μ i = lam
      · rw [hμeq, mul_comm]
      · rw [hcoeff_zero i hμeq, mul_zero, zero_mul]
    -- Strictly positive `aw s > 0` for every `s`
    have haw_pos : ∀ s : α, 0 < aw s := by
      have hex_pos : ∃ s0 : α, 0 < aw s0 := by
        by_contra hall; push Not at hall
        have h0 : ∀ s, aw s = 0 := fun s => le_antisymm (hall s) (abs_nonneg _)
        simp [h0] at haw_unit
      obtain ⟨s0, hs0⟩ := hex_pos
      intro s
      have hmul : lam * aw s = ∑ s' : α, T s s' * aw s' := by
        have := congrFun haw_eig s
        simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this.symm
      have hsum_pos : 0 < ∑ s' : α, T s s' * aw s' :=
        Finset.sum_pos' (fun s' _ => mul_nonneg (hEntry s s').le (abs_nonneg _))
          ⟨s0, Finset.mem_univ _, mul_pos (hEntry s s0) hs0⟩
      nlinarith [hlam_pos]
    -- Equality `w ⬝ᵥ T w = aw ⬝ᵥ T aw` forces `w s * w s' = |w s| * |w s'|` for all `s, s'`
    have hsign_eq : ∀ s s' : α, w s * w s' = aw s * aw s' := by
      have hdiff0 : ∑ s : α, ∑ s' : α, T s s' * (aw s * aw s' - w s * w s') = 0 := by
        have h1 : (∑ s : α, ∑ s' : α, T s s' * (aw s * aw s' - w s * w s')) =
            dotProduct aw (Matrix.mulVec T aw) - dotProduct w (Matrix.mulVec T w) := by
          change _ = (∑ s : α, aw s * ∑ s' : α, T s s' * aw s') -
            (∑ s : α, w s * ∑ s' : α, T s s' * w s')
          have hsub : ∀ s : α, (∑ s' : α, T s s' * (aw s * aw s' - w s * w s')) =
              aw s * (∑ s' : α, T s s' * aw s') - w s * (∑ s' : α, T s s' * w s') := by
            intro s
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s' _ => by ring
          simp_rw [hsub, Finset.sum_sub_distrib]
        rw [h1, hq_aw_eq, hq_w, sub_self]
      have hnn_outer : ∀ s ∈ (Finset.univ : Finset α),
          0 ≤ ∑ s' : α, T s s' * (aw s * aw s' - w s * w s') := fun s _ =>
        Finset.sum_nonneg fun s' _ =>
          mul_nonneg (hEntry s s').le (sub_nonneg.mpr (by dsimp [aw]; rw [← abs_mul]; exact le_abs_self _))
      intro s s'
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_outer).mp hdiff0 s (Finset.mem_univ _)
      have hnn_inner : ∀ t ∈ (Finset.univ : Finset α),
          0 ≤ T s t * (aw s * aw t - w s * w t) := fun t _ =>
        mul_nonneg (hEntry s t).le (sub_nonneg.mpr (by dsimp [aw]; rw [← abs_mul]; exact le_abs_self _))
      have hss' := (Finset.sum_eq_zero_iff_of_nonneg hnn_inner).mp hs0 s' (Finset.mem_univ _)
      have := (mul_eq_zero.mp hss').resolve_left (hEntry s s').ne'
      linarith
    obtain ⟨s0⟩ := ‹Nonempty α›
    have hs0_ne : w s0 ≠ 0 := abs_pos.mp (haw_pos s0)
    refine ⟨haw_pos, ?_⟩
    rcases lt_or_gt_of_ne hs0_ne with hneg | hpos
    · right; intro s
      have h := hsign_eq s0 s
      have hp : 0 < aw s0 * aw s := mul_pos (haw_pos s0) (haw_pos s)
      nlinarith
    · left; intro s
      have h := hsign_eq s0 s
      have hp : 0 < aw s0 * aw s := mul_pos (haw_pos s0) (haw_pos s)
      nlinarith
  -- Apply `htop_const_sign` to `eb i0` to get `ξ` and prove simplicity of `lam`
  have hi0_unit : (∑ s : α, (eb i0 s) ^ 2) = 1 := by
    have := heb_orth i0 i0; simpa [sq] using this
  obtain ⟨hi0_abs, hi0_sign⟩ := htop_const_sign (eb i0) hi0_unit (heb_mul i0)
  let ξ : α → ℝ := fun s => |eb i0 s|
  have hξ_eq : (ξ = (eb i0 : α → ℝ)) ∨ (ξ = fun s => -(eb i0 s)) := by
    rcases hi0_sign with hpos | hneg
    · left; funext s; exact abs_of_pos (hpos s)
    · right; funext s; exact abs_of_neg (hneg s)
  have hξ_eig : Matrix.mulVec T ξ = lam • ξ := by
    rcases hξ_eq with h | h <;> rw [h]
    · exact heb_mul i0
    · change Matrix.mulVec T (-eb i0) = lam • (-eb i0)
      rw [Matrix.mulVec_neg, heb_mul i0, smul_neg]
  have hξ_orth : ∀ j : α, j ≠ i0 → (∑ s : α, ξ s * eb j s) = 0 := by
    intro j hj
    rcases hξ_eq with h | h <;> rw [h]
    · simpa [hj.symm] using heb_orth i0 j
    · have : (∑ s : α, -eb i0 s * eb j s) = -(∑ s : α, eb i0 s * eb j s) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [this, heb_orth i0 j, ite_eq_right_iff.mpr (fun h => absurd h hj.symm), neg_zero]
  have hstrict : ∀ j : α, j ≠ i0 → μ j < lam := by
    intro j hj
    refine lt_of_le_of_ne (hi0_max j (Finset.mem_univ _)) fun heq => ?_
    have hj_unit : (∑ s : α, (eb j s) ^ 2) = 1 := by
      have := heb_orth j j; simpa [sq] using this
    obtain ⟨_, hj_sign⟩ := htop_const_sign (eb j) hj_unit (by rw [← heq]; exact heb_mul j)
    have horth := hξ_orth j hj
    rcases hj_sign with hpos | hneg
    · have hgt : 0 < ∑ s : α, ξ s * eb j s :=
        Finset.sum_pos (fun s _ => mul_pos (hi0_abs s) (hpos s)) Finset.univ_nonempty
      linarith
    · have hlt : ∑ s : α, ξ s * eb j s < 0 :=
        Finset.sum_neg (fun s _ => mul_neg_of_pos_of_neg (hi0_abs s) (hneg s)) Finset.univ_nonempty
      linarith
  -- Reindex `α ≃ Fin (Fintype.card α)` sending `i0` to `z0 = ⟨0, Fintype.card_pos⟩`
  let z0 : Fin (Fintype.card α) := ⟨0, Fintype.card_pos⟩
  let eq0 : Fin (Fintype.card α) ≃ α :=
    let e := (Fintype.equivFin α).symm
    (Equiv.swap z0 (e.symm i0)).trans e
  have heq0_zero : eq0 z0 = i0 := by
    simp [eq0]
  let eigs : Fin (Fintype.card α) → ℝ := fun k => μ (eq0 k)
  let v : Fin (Fintype.card α) → α → ℝ := fun k =>
    if k = z0 then ξ else eb (eq0 k)
  refine ⟨lam, ξ, eigs, v, hlam_pos, hi0_abs, ?_, ?_, ?_, ?_, ?_⟩
  · change μ (eq0 z0) = lam; rw [heq0_zero, hlam_def]
  · intro k hk
    have hne : eq0 k ≠ i0 := by
      intro h; apply hk; exact eq0.injective (h.trans heq0_zero.symm)
    exact ⟨hμ_pos (eq0 k), hstrict (eq0 k) hne⟩
  · change (if z0 = z0 then ξ else eb (eq0 z0)) = ξ; simp
  · intro k l
    by_cases hk : k = z0 <;> by_cases hl : l = z0
    · subst hk; subst hl
      have hv0 : v z0 = ξ := by simp [v]
      simp only [hv0, ↓reduceIte]
      simpa [ξ, sq_abs, sq] using hi0_unit
    · subst hk
      have hv0 : v z0 = ξ := by simp [v]
      have hvl : v l = eb (eq0 l) := by dsimp [v]; exact ite_eq_right_iff.mpr (fun h => absurd h hl)
      have hne0 : z0 ≠ l := Ne.symm hl
      rw [hv0, hvl, ite_eq_right_iff.mpr (fun h => absurd h hne0)]
      have hne : eq0 l ≠ i0 := fun h => hl (eq0.injective (h.trans heq0_zero.symm))
      exact hξ_orth (eq0 l) hne
    · subst hl
      have hv0 : v z0 = ξ := by simp [v]
      have hvk : v k = eb (eq0 k) := by dsimp [v]; exact ite_eq_right_iff.mpr (fun h => absurd h hk)
      rw [hvk, hv0, ite_eq_right_iff.mpr (fun h => absurd h hk)]
      have hne : eq0 k ≠ i0 := fun h => hk (eq0.injective (h.trans heq0_zero.symm))
      have hcomm : (∑ s : α, eb (eq0 k) s * ξ s) = ∑ s : α, ξ s * eb (eq0 k) s :=
        Finset.sum_congr rfl fun s _ => mul_comm _ _
      rw [hcomm]; exact hξ_orth (eq0 k) hne
    · have hvk : v k = eb (eq0 k) := by dsimp [v]; exact ite_eq_right_iff.mpr (fun h => absurd h hk)
      have hvl : v l = eb (eq0 l) := by dsimp [v]; exact ite_eq_right_iff.mpr (fun h => absurd h hl)
      rw [hvk, hvl, heb_orth]
      by_cases hkl : k = l
      · simp [hkl]
      · simp [hkl, eq0.injective.ne hkl]
  · intro k
    by_cases hk : k = z0
    · subst hk
      have hv0 : v z0 = ξ := by simp [v]
      have he0' : eigs z0 = lam := by change μ (eq0 z0) = lam; rw [heq0_zero, hlam_def]
      rw [hv0, he0']; exact hξ_eig
    · have hvk : v k = eb (eq0 k) := by dsimp [v]; exact ite_eq_right_iff.mpr (fun h => absurd h hk)
      rw [hvk]; exact heb_mul (eq0 k)

/-! ### Part 3: Matrix trace power formula, Eq. (4.1), and 3D permutation symmetry -/

private lemma matrix_pow_apply_sum {α : Type*} [Fintype α] [DecidableEq α]
    (T : Matrix α α ℝ) : ∀ (n : ℕ) (s0 sn : α),
    (T ^ (n + 1)) s0 sn =
      ∑ p : Fin n → α,
        (if h0 : n = 0 then T s0 sn
         else T s0 (p ⟨0, Nat.pos_of_ne_zero h0⟩) *
              (∏ k : Fin (n - 1), T (p ⟨k.1, by omega⟩) (p ⟨k.1 + 1, by omega⟩)) *
              T (p ⟨n - 1, by omega⟩) sn) := by
  intro n
  induction n with
  | zero =>
    intro s0 sn
    simp [pow_one]
  | succ m ih =>
    intro s0 sn
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    -- Reindex `∑ s : α, ∑ p : Fin m → α` into `Fin (m + 1) → α` via `Fin.snoc`
    let eqv : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) :=
      { toFun := fun ⟨s, p⟩ => Fin.snoc p s
        invFun := fun q => (q (Fin.last m), Fin.init q)
        left_inv := fun ⟨s, p⟩ => by
          ext
          · simp
          · simp
        right_inv := fun q => by
          exact Fin.snoc_init_self q }
    have hprod : (∑ x : α, (∑ p : Fin m → α,
        (if h0 : m = 0 then T s0 x
         else T s0 (p ⟨0, Nat.pos_of_ne_zero h0⟩) *
              (∏ k : Fin (m - 1), T (p ⟨k.1, by omega⟩) (p ⟨k.1 + 1, by omega⟩)) *
              T (p ⟨m - 1, by omega⟩) x)) * T x sn) =
        ∑ q : Fin (m + 1) → α,
          T s0 (q ⟨0, Nat.succ_pos m⟩) *
          (∏ k : Fin m, T (q ⟨k.1, by omega⟩) (q ⟨k.1 + 1, by omega⟩)) *
          T (q ⟨m, by omega⟩) sn := by
      simp_rw [Finset.sum_mul]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eqv _ _ fun ⟨x, p⟩ => ?_
      cases m with
      | zero =>
        simp [eqv, Fin.snoc]
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceDIte]
        have h0 : eqv (x, p) ⟨0, Nat.succ_pos (m' + 1)⟩ = p ⟨0, Nat.succ_pos m'⟩ := by
          simp [eqv, Fin.snoc]
        have hlast : eqv (x, p) ⟨m' + 1, by omega⟩ = x := by
          have : (⟨m' + 1, by omega⟩ : Fin (m' + 2)) = Fin.last (m' + 1) := rfl
          rw [this]; simp [eqv]
        have hprod_split : (∏ k : Fin (m' + 1),
            T (eqv (x, p) ⟨k.1, by omega⟩) (eqv (x, p) ⟨k.1 + 1, by omega⟩)) =
            (∏ k : Fin m', T (p ⟨k.1, by omega⟩) (p ⟨k.1 + 1, by omega⟩)) *
            T (p ⟨m', by omega⟩) x := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun k _ => ?_
            simp only [Fin.val_castSucc]
            have h1 : eqv (x, p) ⟨k.1, by omega⟩ = p ⟨k.1, by omega⟩ := by
              have hlt : k.1 < m' + 1 := by omega
              simp [eqv, Fin.snoc, hlt]
            have h2 : eqv (x, p) ⟨k.1 + 1, by omega⟩ = p ⟨k.1 + 1, by omega⟩ := by
              have hlt : k.1 + 1 < m' + 1 := by omega
              simp [eqv, Fin.snoc, hlt]
            rw [h1, h2]
          · simp only [Fin.val_last]
            have h1 : eqv (x, p) ⟨m', by omega⟩ = p ⟨m', by omega⟩ := by
              have hlt : m' < m' + 1 := by omega
              simp [eqv, Fin.snoc, hlt]
            rw [h1, hlast]
        have hsub_eq : (∏ k : Fin (m' + 1 - 1), T (p ⟨k.1, by omega⟩) (p ⟨k.1 + 1, by omega⟩)) =
            ∏ k : Fin m', T (p ⟨k.1, by omega⟩) (p ⟨k.1 + 1, by omega⟩) := rfl
        have hlast_eq : p ⟨m' + 1 - 1, by omega⟩ = p ⟨m', by omega⟩ := rfl
        rw [hsub_eq, hlast_eq, h0, hlast, hprod_split]
        ring
    simpa [Nat.succ_ne_zero] using hprod

private lemma trace_pow_eq_cyclic_sum {α : Type*} [Fintype α] [DecidableEq α]
    (T : Matrix α α ℝ) (N : ℕ) (hN : 1 ≤ N) :
    letI : NeZero N := ⟨by omega⟩
    Matrix.trace (T ^ N) =
      ∑ p : ZMod N → α, ∏ k : ZMod N, T (p k) (p (k + 1)) := by
  let _ : NeZero N := ⟨by omega⟩
  cases N with
  | zero => omega
  | succ m =>
    unfold Matrix.trace Matrix.diag
    simp_rw [matrix_pow_apply_sum T m]
    let eqv : (α × (Fin m → α)) ≃ (ZMod (m + 1) → α) :=
      { toFun := fun ⟨s0, p⟩ k =>
          if h0 : k.val = 0 then s0 else p ⟨k.val - 1, by have := k.val_lt; omega⟩
        invFun := fun q => (q 0, fun i => q ((i.1 + 1 : ℕ) : ZMod (m + 1)))
        left_inv := fun ⟨s0, p⟩ => by
          ext
          · simp
          · rename_i i
            dsimp only
            have hval : (((i.1 + 1 : ℕ) : ZMod (m + 1))).val = i.1 + 1 := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            have hne : (((i.1 + 1 : ℕ) : ZMod (m + 1))).val ≠ 0 := by omega
            simp only [hne, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun q => by
          funext k
          by_cases h0 : k.val = 0
          · have hk0 : k = 0 := by apply ZMod.val_injective; simpa using h0
            simp [hk0]
          · simp only [h0, ↓reduceDIte]
            have h1 : ((k.val - 1 + 1 : ℕ) : ZMod (m + 1)) = k := by
              have : k.val - 1 + 1 = k.val := by omega
              rw [this, ZMod.natCast_zmod_val]
            rw [h1] }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eqv _ _ fun ⟨s0, p⟩ => ?_
    cases m with
    | zero =>
      have huniv : (Finset.univ : Finset (ZMod 1)) = {0} := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim k 0
      rw [huniv, Finset.prod_singleton]
      have h01 : (0 : ZMod 1) + 1 = 0 := Subsingleton.elim _ _
      have he0 : eqv (s0, p) (0 : ZMod 1) = s0 := by simp [eqv]
      rw [h01, he0]; simp
    | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      have hprod_fin : (∏ k : ZMod (m' + 2), T (eqv (s0, p) k) (eqv (s0, p) (k + 1))) =
          ∏ k : Fin (m' + 2),
            T (eqv (s0, p) (k.1 : ZMod (m' + 2))) (eqv (s0, p) ((k.1 : ZMod (m' + 2)) + 1)) := by
        let fEq : ZMod (m' + 2) ≃ Fin (m' + 2) := (ZMod.finEquiv (m' + 2)).toEquiv
        refine Fintype.prod_equiv fEq _ _ fun k => ?_
        have hcast : ((fEq k).1 : ZMod (m' + 2)) = k := by
          change (k.val : ZMod (m' + 2)) = k
          exact ZMod.natCast_zmod_val k
        rw [hcast]
      rw [hprod_fin, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      have hval_lt : ∀ (n : ℕ), n < m' + 2 → ((n : ZMod (m' + 2))).val = n := fun n hn => by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
      have he0 : eqv (s0, p) (0 : ZMod (m' + 2)) = s0 := by simp [eqv]
      have he_pos : ∀ (n : ℕ) (hn : n < m' + 1),
          eqv (s0, p) ((n + 1 : ℕ) : ZMod (m' + 2)) = p ⟨n, hn⟩ := fun n hn => by
        have hv := hval_lt (n + 1) (by omega)
        have hne : (((n + 1 : ℕ) : ZMod (m' + 2))).val ≠ 0 := by omega
        change (if h0 : (((n + 1 : ℕ) : ZMod (m' + 2))).val = 0 then s0
          else p ⟨(((n + 1 : ℕ) : ZMod (m' + 2))).val - 1, _⟩) = p ⟨n, hn⟩
        simp only [hne, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
      have hfirst : T (eqv (s0, p) ((0 : ℕ) : ZMod (m' + 2)))
          (eqv (s0, p) (((0 : ℕ) : ZMod (m' + 2)) + 1)) =
          T s0 (p ⟨0, Nat.succ_pos m'⟩) := by
        simp only [Nat.cast_zero, zero_add]
        have h1 : (1 : ZMod (m' + 2)) = ((0 + 1 : ℕ) : ZMod (m' + 2)) := by norm_num
        rw [he0, h1, he_pos 0 (Nat.succ_pos m')]
      have hlast : T (eqv (s0, p) ((m' + 1 : ℕ) : ZMod (m' + 2)))
          (eqv (s0, p) (((m' + 1 : ℕ) : ZMod (m' + 2)) + 1)) =
          T (p ⟨m', by omega⟩) s0 := by
        have hwrap : (((m' + 1 : ℕ) : ZMod (m' + 2)) + 1) = 0 := by
          norm_cast; exact ZMod.natCast_self (m' + 2)
        rw [he_pos m' (by omega), hwrap, he0]
      have hmid : (∏ k : Fin m',
          T (eqv (s0, p) ((k.1 + 1 : ℕ) : ZMod (m' + 2)))
            (eqv (s0, p) (((k.1 + 1 : ℕ) : ZMod (m' + 2)) + 1))) =
          ∏ k : Fin m', T (p ⟨k.1, by omega⟩) (p ⟨k.1 + 1, by omega⟩) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        have hnext : (((k.1 + 1 : ℕ) : ZMod (m' + 2)) + 1) = (((k.1 + 1) + 1 : ℕ) : ZMod (m' + 2)) := by
          push_cast; ring
        rw [hnext, he_pos k.1 (by omega), he_pos (k.1 + 1) (by omega)]
      have hfirst' : T (eqv (s0, p) ((0 : Fin (m' + 2)).1 : ZMod (m' + 2)))
          (eqv (s0, p) (((0 : Fin (m' + 2)).1 : ZMod (m' + 2)) + 1)) = T s0 (p ⟨0, Nat.succ_pos m'⟩) := hfirst
      rw [hfirst', ← mul_assoc]
      congr 1
      · congr 1
        simp only [Fin.val_succ, Fin.val_castSucc]
        exact hmid.symm
      · simp only [Fin.val_succ, Fin.val_last]
        exact hlast.symm

/-- Exact Eq. (4.1): `torusBoxPartFn w1 w2 t R β h = Matrix.trace (T ^ (t * R))`. -/
lemma torusBoxPartFn_eq_trace_pow (w1 w2 t R : ℕ) (ht : 1 ≤ t) (hR : 3 ≤ R)
    [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)] (β h : ℝ) :
    torusBoxPartFn w1 w2 t R β h =
      Matrix.trace ((torusTransferMatrix w1 w2 R β h) ^ (t * R)) := by
  have htR : 1 ≤ t * R := by nlinarith
  rw [trace_pow_eq_cyclic_sum _ (t * R) htR]
  unfold torusBoxPartFn
  let eqv : SpinConfig (TorusBox w1 w2 t R) ≃ (ZMod (t * R) → SpinConfig (TorusRow w1 w2 R)) :=
    { toFun := fun σ k i => σ (i.1, i.2, k)
      invFun := fun p x => p x.2.2 (x.1, x.2.1)
      left_inv := fun σ => by funext ⟨a, b, c⟩; rfl
      right_inv := fun p => by funext k ⟨a, b⟩; rfl }
  refine Fintype.sum_equiv eqv _ _ fun σ => ?_
  dsimp [torusTransferMatrix]
  rw [← Real.exp_sum]
  congr 1
  have hshift : (∑ k : ZMod (t * R), (1 / 2 : ℝ) * torusRowPotential w1 w2 R β h (eqv σ (k + 1))) =
      ∑ k : ZMod (t * R), (1 / 2 : ℝ) * torusRowPotential w1 w2 R β h (eqv σ k) := by
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod (t * R))) _ _ fun k => rfl
  have hpot_sum :
      (∑ k : ZMod (t * R),
        ((1 / 2 : ℝ) * torusRowPotential w1 w2 R β h (eqv σ k) +
         β * (∑ i : TorusRow w1 w2 R, spinVal (eqv σ k i) * spinVal (eqv σ (k + 1) i)) +
         (1 / 2 : ℝ) * torusRowPotential w1 w2 R β h (eqv σ (k + 1)))) =
      (∑ k : ZMod (t * R), torusRowPotential w1 w2 R β h (eqv σ k)) +
      β * (∑ k : ZMod (t * R), ∑ i : TorusRow w1 w2 R, spinVal (eqv σ k i) * spinVal (eqv σ (k + 1) i)) := by
    simp_rw [Finset.sum_add_distrib]
    rw [hshift]
    simp_rw [← Finset.mul_sum]
    ring
  rw [hpot_sum]
  unfold torusBoxHamiltonian torusRowPotential
  let boxEqv : TorusBox w1 w2 t R ≃ ZMod (t * R) × TorusRow w1 w2 R :=
    { toFun := fun ⟨a, b, c⟩ => (c, (a, b))
      invFun := fun ⟨c, a, b⟩ => (a, b, c)
      left_inv := fun ⟨a, b, c⟩ => rfl
      right_inv := fun ⟨c, a, b⟩ => rfl }
  have hfield : (∑ x : TorusBox w1 w2 t R, spinVal (σ x)) =
      ∑ k : ZMod (t * R), ∑ i : TorusRow w1 w2 R, spinVal (eqv σ k i) := by
    rw [Fintype.sum_equiv boxEqv _ (fun p => spinVal (eqv σ p.1 p.2)) (fun ⟨a, b, c⟩ => rfl)]
    exact Fintype.sum_prod_type _
  have hbond :
      (∑ x : TorusBox w1 w2 t R,
        (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2)) +
         spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2)) +
         spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1)))) =
      (∑ k : ZMod (t * R), ∑ i : TorusRow w1 w2 R,
        (spinVal (eqv σ k i) * spinVal (eqv σ k (i.1 + 1, i.2)) +
         spinVal (eqv σ k i) * spinVal (eqv σ k (i.1, i.2 + 1)))) +
      (∑ k : ZMod (t * R), ∑ i : TorusRow w1 w2 R,
        spinVal (eqv σ k i) * spinVal (eqv σ (k + 1) i)) := by
    rw [Fintype.sum_equiv boxEqv _
      (fun p => spinVal (eqv σ p.1 p.2) * spinVal (eqv σ p.1 (p.2.1 + 1, p.2.2)) +
                spinVal (eqv σ p.1 p.2) * spinVal (eqv σ p.1 (p.2.1, p.2.2 + 1)) +
                spinVal (eqv σ p.1 p.2) * spinVal (eqv σ (p.1 + 1) p.2))
      (fun ⟨a, b, c⟩ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_add_distrib]
  rw [hfield, hbond]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Shared helper: orthonormal columns `v : Fin M → α → ℝ` with `card α = M` satisfy `U * Uᵀ = 1`. -/
private lemma ortho_cols_mul_transpose {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (hcard : Fintype.card α = M) (v : Fin M → α → ℝ)
    (hv_orth : ∀ i j : Fin M, (∑ s : α, v i s * v j s) = if i = j then 1 else 0) :
    (Matrix.of (fun s i => v i s) : Matrix α (Fin M) ℝ) *
      (Matrix.of (fun s i => v i s) : Matrix α (Fin M) ℝ)ᵀ = 1 := by
  let eqM : α ≃ Fin M := (Fintype.equivFin α).trans (finCongr hcard)
  let U' : Matrix (Fin M) (Fin M) ℝ := Matrix.of (fun a b => v b (eqM.symm a))
  have h1 : U'ᵀ * U' = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, U', Matrix.of_apply]
    rw [Fintype.sum_equiv eqM.symm _ (fun s => v i s * v j s) (fun _ => rfl)]
    exact hv_orth i j
  have h2 : U' * U'ᵀ = 1 := by
    let f : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) := Matrix.mulVecLin U'
    let g : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) := Matrix.mulVecLin U'ᵀ
    have hgf : ∀ x : Fin M → ℝ, g (f x) = x := fun x => by
      change U'ᵀ *ᵥ (U' *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
    have hinj : Function.Injective f := fun x y hxy => by
      have := congrArg g hxy; rwa [hgf x, hgf y] at this
    have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
    have hfg : ∀ y : Fin M → ℝ, (U' * U'ᵀ) *ᵥ y = y := fun y => by
      obtain ⟨x, rfl⟩ := hsurj y
      change (U' * U'ᵀ) *ᵥ (U' *ᵥ x) = U' *ᵥ x
      rw [← Matrix.mulVec_mulVec, show U'ᵀ *ᵥ (U' *ᵥ x) = x from hgf x]
    ext a b
    have hcol := congrFun (hfg (Pi.single b 1)) a
    rw [Matrix.mulVec, dotProduct] at hcol
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hcol
    rw [Matrix.one_apply]
    simpa [eq_comm] using hcol
  ext s s'
  have h2' := congrFun (congrFun h2 (eqM s)) (eqM s')
  rw [Matrix.mul_apply, Matrix.one_apply] at h2' ⊢
  simp only [Matrix.transpose_apply, U', Matrix.of_apply, Equiv.symm_apply_apply,
    eqM.injective.eq_iff] at h2' ⊢
  exact h2'

/-- Spectral trace formula from `IsConcreteTorusSpectrum`:
`Matrix.trace (T ^ N) = ∑ i, (lam * exp (-S.E i / R)) ^ N`. -/
lemma concrete_trace_pow_eq (w1 w2 R : ℕ) (_hR : 3 ≤ R) [NeZero (w1 * R)] [NeZero (w2 * R)]
    (β h : ℝ) {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ)
    (hC : IsConcreteTorusSpectrum w1 w2 R β h S lam ξ) (N : ℕ) :
    Matrix.trace ((torusTransferMatrix w1 w2 R β h) ^ N) =
      ∑ i : Fin M, (lam * Real.exp (-S.E i / (R : ℝ))) ^ N := by
  let Λ := TorusRow w1 w2 R
  let T := torusTransferMatrix w1 w2 R β h
  obtain ⟨v, _, hv_orth, hv_eig⟩ := hC.exists_eigenbasis
  let U : Matrix (SpinConfig Λ) (Fin M) ℝ := Matrix.of (fun s i => v i s)
  have hUtU : Uᵀ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, U, Matrix.of_apply]
    exact hv_orth i j
  have hUUt : U * Uᵀ = 1 := ortho_cols_mul_transpose hC.dim_eq.symm v hv_orth
  let D : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal (fun i => lam * Real.exp (-S.E i / (R : ℝ)))
  have hTU : T * U = U * D := by
    ext s i
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [U, Matrix.of_apply]
    have hi := congrFun (hv_eig i) s
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, mul_comm] using hi
  have hT_eq : T = U * D * Uᵀ := by
    calc T = T * (U * Uᵀ) := by rw [hUUt, Matrix.mul_one]
      _ = (T * U) * Uᵀ := (Matrix.mul_assoc T U Uᵀ).symm
      _ = U * D * Uᵀ := by rw [hTU]
  have hTN_eq : T ^ N = U * (D ^ N) * Uᵀ := by
    induction N with
    | zero => simp [hUUt]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hT_eq]
      calc (U * D ^ k * Uᵀ) * (U * D * Uᵀ)
          = U * D ^ k * (Uᵀ * U) * (D * Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = U * D ^ k * (1 : Matrix (Fin M) (Fin M) ℝ) * (D * Uᵀ) := by rw [hUtU]
        _ = U * (D ^ k * D) * Uᵀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hTN_eq, Matrix.trace_mul_cycle, hUtU, Matrix.one_mul]
  have hDN : D ^ N = Matrix.diagonal (fun i => (lam * Real.exp (-S.E i / (R : ℝ))) ^ N) := by
    dsimp [D]; exact Matrix.diagonal_pow _ N
  rw [hDN, Matrix.trace_diagonal]

/-- Exact diagonal sum of `P^{N}` equals `S.traceAt (N / R)` (used in Lemma 4.3!). -/
lemma concrete_markov_trace_eq (w1 w2 R : ℕ) (hR : 3 ≤ R) [NeZero (w1 * R)] [NeZero (w2 * R)]
    (β h : ℝ) {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ)
    (hC : IsConcreteTorusSpectrum w1 w2 R β h S lam ξ) (t : ℕ) :
    let P := markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ
    (∑ s : SpinConfig (TorusRow w1 w2 R), (P ^ (R * t)) s s) = S.traceAt (t : ℝ) := by
  let Λ := TorusRow w1 w2 R
  let T := torusTransferMatrix w1 w2 R β h
  let P := markovKernelOfPerron T lam ξ
  let Dξ : Matrix (SpinConfig Λ) (SpinConfig Λ) ℝ := Matrix.diagonal ξ
  let Dξinv : Matrix (SpinConfig Λ) (SpinConfig Λ) ℝ := Matrix.diagonal (fun s => (ξ s)⁻¹)
  have hDinv_mul : Dξinv * Dξ = 1 := by
    ext s s'
    simp only [Dξinv, Dξ, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with hs
    · exact inv_mul_cancel₀ (hC.ξ_pos s).ne'
    · rfl
  have hD_mul_inv : Dξ * Dξinv = 1 := by
    ext s s'
    simp only [Dξinv, Dξ, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with hs
    · exact mul_inv_cancel₀ (hC.ξ_pos s).ne'
    · rfl
  have hP_eq : P = (lam⁻¹) • (Dξinv * T * Dξ) := by
    ext s s'
    simp only [P, markovKernelOfPerron, Dξinv, Dξ, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    field_simp [hC.lam_pos.ne', (hC.ξ_pos s).ne']
  have hPN_eq : ∀ N : ℕ, P ^ N = (lam⁻¹ ^ N) • (Dξinv * (T ^ N) * Dξ) := by
    intro N
    induction N with
    | zero => simp [hDinv_mul]
    | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, ih, hP_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      calc Dξinv * T ^ k * Dξ * (Dξinv * T * Dξ)
          = Dξinv * T ^ k * (Dξ * Dξinv) * T * Dξ := by simp only [Matrix.mul_assoc]
        _ = Dξinv * T ^ k * 1 * T * Dξ := by rw [hD_mul_inv]
        _ = Dξinv * (T ^ k * T) * Dξ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  have htr : Matrix.trace (P ^ (R * t)) = (lam⁻¹ ^ (R * t)) * Matrix.trace (T ^ (R * t)) := by
    rw [hPN_eq (R * t), Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle, hD_mul_inv,
      Matrix.one_mul]
  change Matrix.trace (P ^ (R * t)) = S.traceAt (t : ℝ)
  rw [htr, concrete_trace_pow_eq w1 w2 R hR β h S lam ξ hC (R * t)]
  unfold TransferSpectrum.traceAt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hC.lam_pos.ne', one_pow, one_mul,
    ← Real.exp_nat_mul]
  congr 1
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  push_cast
  field_simp [hRpos.ne']

/-- Exact 3D permutation symmetry of `torusBoxPartFn` (eliminates `Z_symm_12` and `Z_symm_13`!). -/
lemma torusBoxPartFn_symm (w1 w2 t R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)]
    (β h : ℝ) :
    torusBoxPartFn w1 w2 t R β h = torusBoxPartFn w2 w1 t R β h ∧
    torusBoxPartFn w1 w2 t R β h = torusBoxPartFn t w2 w1 R β h := by
  constructor
  · unfold torusBoxPartFn
    let eq12 : TorusBox w1 w2 t R ≃ TorusBox w2 w1 t R :=
      { toFun := fun ⟨a, b, c⟩ => (b, a, c)
        invFun := fun ⟨b, a, c⟩ => (a, b, c)
        left_inv := fun ⟨a, b, c⟩ => rfl
        right_inv := fun ⟨b, a, c⟩ => rfl }
    let cfg12 : SpinConfig (TorusBox w1 w2 t R) ≃ SpinConfig (TorusBox w2 w1 t R) :=
      Equiv.arrowCongr eq12 (Equiv.refl Bool)
    refine Fintype.sum_equiv cfg12 _ _ fun σ => ?_
    congr 1
    unfold torusBoxHamiltonian
    have h1 : (∑ x : TorusBox w1 w2 t R,
        (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2)) +
         spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2)) +
         spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1)))) =
        ∑ y : TorusBox w2 w1 t R,
        (spinVal (cfg12 σ y) * spinVal (cfg12 σ (y.1 + 1, y.2.1, y.2.2)) +
         spinVal (cfg12 σ y) * spinVal (cfg12 σ (y.1, y.2.1 + 1, y.2.2)) +
         spinVal (cfg12 σ y) * spinVal (cfg12 σ (y.1, y.2.1, y.2.2 + 1))) := by
      refine Fintype.sum_equiv eq12 _ _ fun ⟨a, b, c⟩ => ?_
      change spinVal (σ (a, b, c)) * spinVal (σ (a + 1, b, c)) +
          spinVal (σ (a, b, c)) * spinVal (σ (a, b + 1, c)) +
          spinVal (σ (a, b, c)) * spinVal (σ (a, b, c + 1)) =
        spinVal (σ (a, b, c)) * spinVal (σ (a, b + 1, c)) +
          spinVal (σ (a, b, c)) * spinVal (σ (a + 1, b, c)) +
          spinVal (σ (a, b, c)) * spinVal (σ (a, b, c + 1))
      ring
    have h2 : (∑ x : TorusBox w1 w2 t R, spinVal (σ x)) =
        ∑ y : TorusBox w2 w1 t R, spinVal (cfg12 σ y) :=
      Fintype.sum_equiv eq12 _ _ fun ⟨a, b, c⟩ => rfl
    rw [h1, h2]
  · unfold torusBoxPartFn
    let eq13 : TorusBox w1 w2 t R ≃ TorusBox t w2 w1 R :=
      { toFun := fun ⟨a, b, c⟩ => (c, b, a)
        invFun := fun ⟨c, b, a⟩ => (a, b, c)
        left_inv := fun ⟨a, b, c⟩ => rfl
        right_inv := fun ⟨c, b, a⟩ => rfl }
    let cfg13 : SpinConfig (TorusBox w1 w2 t R) ≃ SpinConfig (TorusBox t w2 w1 R) :=
      Equiv.arrowCongr eq13 (Equiv.refl Bool)
    refine Fintype.sum_equiv cfg13 _ _ fun σ => ?_
    congr 1
    unfold torusBoxHamiltonian
    have h1 : (∑ x : TorusBox w1 w2 t R,
        (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2)) +
         spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2)) +
         spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1)))) =
        ∑ y : TorusBox t w2 w1 R,
        (spinVal (cfg13 σ y) * spinVal (cfg13 σ (y.1 + 1, y.2.1, y.2.2)) +
         spinVal (cfg13 σ y) * spinVal (cfg13 σ (y.1, y.2.1 + 1, y.2.2)) +
         spinVal (cfg13 σ y) * spinVal (cfg13 σ (y.1, y.2.1, y.2.2 + 1))) := by
      refine Fintype.sum_equiv eq13 _ _ fun ⟨a, b, c⟩ => ?_
      change spinVal (σ (a, b, c)) * spinVal (σ (a + 1, b, c)) +
          spinVal (σ (a, b, c)) * spinVal (σ (a, b + 1, c)) +
          spinVal (σ (a, b, c)) * spinVal (σ (a, b, c + 1)) =
        spinVal (σ (a, b, c)) * spinVal (σ (a, b, c + 1)) +
          spinVal (σ (a, b, c)) * spinVal (σ (a, b + 1, c)) +
          spinVal (σ (a, b, c)) * spinVal (σ (a + 1, b, c))
      ring
    have h2 : (∑ x : TorusBox w1 w2 t R, spinVal (σ x)) =
        ∑ y : TorusBox t w2 w1 R, spinVal (cfg13 σ y) :=
      Fintype.sum_equiv eq13 _ _ fun ⟨a, b, c⟩ => rfl
    rw [h1, h2]

/-- Section 4.1 main theorem: concrete 3D Ising torus transfer matrix `PosDef`, Perron–Frobenius
spectral decomposition, exact Eq. (4.1), and exact 3D permutation symmetry. -/
theorem torus_transfer_posDef_and_perron_frobenius_proof (w1 w2 t R : ℕ)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R) (β h : ℝ) (hβ : 0 < β) :
    letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    letI : NeZero (t * R) := neZero_mul_of_ge ht hR
    (Matrix.transpose (torusTransferMatrix w1 w2 R β h) = torusTransferMatrix w1 w2 R β h ∧
      ∀ v : SpinConfig (TorusRow w1 w2 R) → ℝ, v ≠ 0 →
        0 < dotProduct v (Matrix.mulVec (torusTransferMatrix w1 w2 R β h) v)) ∧
    (∃ (S : TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 R))) Fintype.card_pos)
       (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
       IsConcreteTorusSpectrum w1 w2 R β h S lam ξ) ∧
    (∀ (S : TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 R))) Fintype.card_pos)
       (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
       IsConcreteTorusSpectrum w1 w2 R β h S lam ξ →
       torusBoxPartFn w1 w2 t R β h = lam ^ (t * R) * S.traceAt (t : ℝ)) ∧
    torusBoxPartFn w1 w2 t R β h = torusBoxPartFn w2 w1 t R β h ∧
    torusBoxPartFn w1 w2 t R β h = torusBoxPartFn t w2 w1 R β h := by
  let _ : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
  let _ : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
  let _ : NeZero (t * R) := neZero_mul_of_ge ht hR
  have hPos := torusTransferMatrix_posDef w1 w2 R β h hβ
  have hEntry := torusTransferMatrix_entry_pos w1 w2 R β h
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  refine ⟨⟨by simpa [Matrix.IsHermitian] using hPos.isHermitian,
    fun v hv => by simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hPos).2 hv⟩,
    ?_, ?_, (torusBoxPartFn_symm w1 w2 t R β h).1, (torusBoxPartFn_symm w1 w2 t R β h).2⟩
  · obtain ⟨lam, ξ, eigs, v, hlam, hξ, he0, he_rest, hv0, hv_orth, hv_eig⟩ :=
      symmetric_perron_frobenius (torusTransferMatrix w1 w2 R β h) hPos hEntry
    let S : TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 R))) Fintype.card_pos :=
      { E := fun i => -(R : ℝ) * Real.log (eigs i / lam)
        vacuum := by rw [he0, div_self hlam.ne', Real.log_one, mul_zero]
        pos_excited := fun i hi => by
          have ⟨h1, h2⟩ := he_rest i hi
          have hlt1 : eigs i / lam < 1 := (div_lt_one hlam).mpr h2
          have hlog : Real.log (eigs i / lam) < 0 := Real.log_neg (div_pos h1 hlam) hlt1
          nlinarith }
    refine ⟨S, lam, ξ, rfl, hlam, hξ, v, hv0, hv_orth, fun i => ?_⟩
    have hEq : lam * Real.exp (-S.E i / (R : ℝ)) = eigs i := by
      dsimp [S]
      have harg : -(-(R : ℝ) * Real.log (eigs i / lam)) / (R : ℝ) = Real.log (eigs i / lam) := by
        field_simp [hRpos.ne']
      rw [harg]
      have hdiv_pos : 0 < eigs i / lam := by
        by_cases hi : i = ⟨0, Fintype.card_pos⟩
        · rw [hi, he0, div_self hlam.ne']; exact zero_lt_one
        · exact div_pos (he_rest i hi).1 hlam
      rw [Real.exp_log hdiv_pos]
      exact mul_div_cancel₀ _ hlam.ne'
    rw [hEq]
    exact hv_eig i
  · intro S lam ξ hC
    rw [torusBoxPartFn_eq_trace_pow w1 w2 t R ht hR β h,
      concrete_trace_pow_eq w1 w2 R hR β h S lam ξ hC (t * R)]
    unfold TransferSpectrum.traceAt
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    field_simp [hRpos.ne']

/-! ### Part 4: Monotonicity of `P`, upper-set spanning, and increasing first-excited eigenfunction -/

/-- The concrete Markov kernel `P` preserves increasing functions on `SpinConfig (TorusRow w1 w2 R)`
(proved via finite-cylinder Holley monotonicity + `T^L / lam^L → ξ ξᵀ`). -/
private lemma markovKernel_preserves_monotone (w1 w2 R : ℕ) (hR : 3 ≤ R)
    [NeZero (w1 * R)] [NeZero (w2 * R)] (β h : ℝ) (hβ : 0 < β)
    {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ)
    (hC : IsConcreteTorusSpectrum w1 w2 R β h S lam ξ)
    (f : SpinConfig (TorusRow w1 w2 R) → ℝ) (hf : Monotone f) :
    Monotone (fun s => ∑ s', markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ s s' * f s') := by
  let Λ := TorusRow w1 w2 R
  let T := torusTransferMatrix w1 w2 R β h
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  obtain ⟨v, hv0, hv_orth, hv_eig⟩ := hC.exists_eigenbasis
  -- Spectral expansion of `(T ^ L) *ᵥ 1`
  let oneVec : SpinConfig Λ → ℝ := fun _ => 1
  have hT_pow_one : ∀ (L : ℕ) (s : SpinConfig Λ),
      Matrix.mulVec (T ^ L) oneVec s =
        ∑ i : Fin M, (lam * Real.exp (-S.E i / (R : ℝ))) ^ L *
          (∑ t : SpinConfig Λ, v i t) * v i s := by
    -- Expand `oneVec` in the orthonormal basis `{v i}`
    let U : Matrix (SpinConfig Λ) (Fin M) ℝ := Matrix.of (fun s i => v i s)
    have hUUt : U * Uᵀ = 1 := ortho_cols_mul_transpose hC.dim_eq.symm v hv_orth
    have hone_exp : oneVec = ∑ i : Fin M, (∑ t : SpinConfig Λ, v i t) • v i := by
      funext s
      have hs : (∑ t : SpinConfig Λ, (U * Uᵀ) s t) = 1 := by
        rw [hUUt]; simp [Matrix.one_apply]
      have hexp : (∑ t : SpinConfig Λ, (U * Uᵀ) s t) =
          ∑ i : Fin M, (∑ t : SpinConfig Λ, v i t) * v i s := by
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => mul_comm _ _
      simp only [oneVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hs.symm.trans hexp
    have hTv_pow : ∀ (L : ℕ) (i : Fin M),
        Matrix.mulVec (T ^ L) (v i) = ((lam * Real.exp (-S.E i / (R : ℝ))) ^ L) • v i := by
      intro L i
      induction L with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig i, smul_smul,
          mul_comm, pow_succ']
    intro L s
    conv_lhs => rw [hone_exp]
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hTv_pow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Limit `(T^L *ᵥ 1)(s) / lam^L → (∑ t, ξ t) * ξ s > 0`
  have hlim_ratio : ∀ s : SpinConfig Λ,
      Filter.Tendsto (fun L : ℕ => Matrix.mulVec (T ^ L) oneVec s / lam ^ L) Filter.atTop
        (nhds ((∑ t : SpinConfig Λ, ξ t) * ξ s)) := by
    intro s
    have hrew : ∀ L : ℕ, Matrix.mulVec (T ^ L) oneVec s / lam ^ L =
        ∑ i : Fin M, (Real.exp (-S.E i / (R : ℝ))) ^ L * (∑ t : SpinConfig Λ, v i t) * v i s := by
      intro L
      rw [hT_pow_one L s, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow]
      have hlp : lam ^ L ≠ 0 := (pow_pos hC.lam_pos L).ne'
      field_simp [hlp]
    simp_rw [hrew]
    have htarget : (∑ t : SpinConfig Λ, ξ t) * ξ s =
        ∑ i : Fin M, if i = ⟨0, hM⟩ then (∑ t : SpinConfig Λ, ξ t) * ξ s else 0 := by simp
    rw [htarget]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    by_cases hi : i = ⟨0, hM⟩
    · subst hi
      simp only [ite_true, S.vacuum, neg_zero, zero_div, Real.exp_zero, one_pow, one_mul, hv0]
      exact tendsto_const_nhds
    · simp only [hi, ite_false]
      have hexp_lt : Real.exp (-S.E i / (R : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (S.pos_excited i hi)) hRpos)
      have hexp_nn : 0 ≤ Real.exp (-S.E i / (R : ℝ)) := (Real.exp_pos _).le
      have ht0 : Filter.Tendsto (fun L : ℕ => (Real.exp (-S.E i / (R : ℝ))) ^ L) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hexp_nn hexp_lt
      simpa using (ht0.mul_const (∑ t : SpinConfig Λ, v i t)).mul_const (v i s)
  -- For each `L ≥ 1`, finite-cylinder conditional expectation `F_L(s)` is `Monotone` in `s`!
  let F_L : ℕ → SpinConfig Λ → ℝ := fun L s =>
    (∑ s' : SpinConfig Λ, T s s' * Matrix.mulVec (T ^ L) oneVec s' * f s') /
      Matrix.mulVec (T ^ (L + 1)) oneVec s
  have hFL_mono : ∀ L : ℕ, Monotone (F_L L) := by
    intro L s1 s2 hs
    -- Define the finite ferromagnetic Ising model on `Fin (L + 2) × Λ` whose weight equals
    -- `∏_{r=0}^{L} T(σ_r, σ_{r+1})`!
    let V := Fin (L + 2) × Λ
    let horizAdj : Λ → Λ → Bool := fun a b =>
      decide (b = (a.1 + 1, a.2) ∨ a = (b.1 + 1, b.2)) ||
      decide (b = (a.1, a.2 + 1) ∨ a = (b.1, b.2 + 1))
    -- Even cleaner: build `FiniteIsingModel V` directly with explicit symmetric `J`!
    let rowWeight : Fin (L + 2) → ℝ := fun r =>
      if r.1 = 0 ∨ r.1 = L + 1 then (1 / 2 : ℝ) else 1
    let horizJ : Λ → Λ → ℝ := fun a b =>
      (if b = (a.1 + 1, a.2) then β else 0) + (if a = (b.1 + 1, b.2) then β else 0) +
      (if b = (a.1, a.2 + 1) then β else 0) + (if a = (b.1, b.2 + 1) then β else 0)
    let M_cyl : FiniteIsingModel V :=
      { J := fun x y =>
          if x.1 = y.1 then rowWeight x.1 * horizJ x.2 y.2
          else if (x.1.1 + 1 = y.1.1 ∨ y.1.1 + 1 = x.1.1) ∧ x.2 = y.2 then β
          else 0
        J_symm := fun x y => by
          by_cases h1 : x.1 = y.1
          · simp only [h1, ite_true]
            congr 1; dsimp [horizJ]; ring
          · have h1' : y.1 ≠ x.1 := Ne.symm h1
            simp only [h1, h1', ite_false]
            by_cases h2 : (x.1.1 + 1 = y.1.1 ∨ y.1.1 + 1 = x.1.1) ∧ x.2 = y.2
            · have h2' : (y.1.1 + 1 = x.1.1 ∨ x.1.1 + 1 = y.1.1) ∧ y.2 = x.2 :=
                ⟨h2.1.symm, h2.2.symm⟩
              rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn),
                  ite_eq_left_iff.mpr (fun hn => absurd h2' hn)]
            · have h2' : ¬ ((y.1.1 + 1 = x.1.1 ∨ x.1.1 + 1 = y.1.1) ∧ y.2 = x.2) :=
                fun h => h2 ⟨h.1.symm, h.2.symm⟩
              rw [ite_eq_right_iff.mpr (fun hp => absurd hp h2),
                  ite_eq_right_iff.mpr (fun hp => absurd hp h2')]
        J_nonneg := fun x y => by
          split_ifs
          · apply mul_nonneg
            · dsimp [rowWeight]; split_ifs <;> norm_num
            · dsimp [horizJ]; positivity
          · exact hβ.le
          · exact le_rfl
        J_diag := fun x => by
          simp only [ite_true]
          have hne1 : x.2 ≠ (x.2.1 + 1, x.2.2) := by
            intro heq
            have h1 := congrArg Prod.fst heq
            have h1' : (1 : ZMod (w1 * R)) = 0 := by
              have := sub_eq_zero.mpr h1.symm; simpa using this
            have hlt : 1 < w1 * R := by
              have hne := (inferInstance : NeZero (w1 * R)).out
              have hw1_ge : 1 ≤ w1 := Nat.pos_of_ne_zero fun h0 => hne (by rw [h0, zero_mul])
              nlinarith
            have : (1 : ZMod (w1 * R)).val = (0 : ZMod (w1 * R)).val := congrArg ZMod.val h1'
            rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
            omega
          have hne2 : x.2 ≠ (x.2.1, x.2.2 + 1) := by
            intro heq
            have h2 := congrArg Prod.snd heq
            have h2' : (1 : ZMod (w2 * R)) = 0 := by
              have := sub_eq_zero.mpr h2.symm; simpa using this
            have hlt : 1 < w2 * R := by
              have hne := (inferInstance : NeZero (w2 * R)).out
              have hw2_ge : 1 ≤ w2 := Nat.pos_of_ne_zero fun h0 => hne (by rw [h0, zero_mul])
              nlinarith
            have : (1 : ZMod (w2 * R)).val = (0 : ZMod (w2 * R)).val := congrArg ZMod.val h2'
            rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
            omega
          dsimp [horizJ]; simp [hne1, hne2]
        h := fun x => rowWeight x.1 * h }
    -- Prove `M_cyl.weight σ = ∏_{r : Fin (L + 1)} T (row r) (row (r + 1))`
    have hweight_eq : ∀ σ : SpinConfig V,
        M_cyl.weight σ = ∏ r : Fin (L + 1),
          T (fun i => σ (⟨r.1, by omega⟩, i)) (fun i => σ (⟨r.1 + 1, by omega⟩, i)) := by
      intro σ
      unfold FiniteIsingModel.weight FiniteIsingModel.hamiltonian
      dsimp [T, torusTransferMatrix]
      rw [← Real.exp_sum]
      congr 1
      -- Split horizontal and vertical terms in `M_cyl.hamiltonian`
      have hhor_row : ∀ r : Fin (L + 2),
          (1 / 2 : ℝ) * (∑ i : Λ, ∑ j : Λ, (rowWeight r * horizJ i j) *
            spinVal (σ (r, i)) * spinVal (σ (r, j))) +
          (∑ i : Λ, (rowWeight r * h) * spinVal (σ (r, i))) =
          rowWeight r * torusRowPotential w1 w2 R β h (fun i => σ (r, i)) := by
        intro r
        unfold torusRowPotential
        have hsum_j : (∑ i : Λ, ∑ j : Λ, horizJ i j * spinVal (σ (r, i)) * spinVal (σ (r, j))) =
            2 * β * (∑ i : Λ,
              (spinVal (σ (r, i)) * spinVal (σ (r, (i.1 + 1, i.2))) +
               spinVal (σ (r, i)) * spinVal (σ (r, (i.1, i.2 + 1))))) := by
          have h1 : ∀ i : Λ,
              (∑ j : Λ, (if j = (i.1 + 1, i.2) then β else 0) * spinVal (σ (r, i)) * spinVal (σ (r, j))) =
              β * (spinVal (σ (r, i)) * spinVal (σ (r, (i.1 + 1, i.2)))) := by
            intro i
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
          have h2 : ∀ i : Λ,
              (∑ j : Λ, (if i = (j.1 + 1, j.2) then β else 0) * spinVal (σ (r, i)) * spinVal (σ (r, j))) =
              β * (spinVal (σ (r, (i.1 - 1, i.2))) * spinVal (σ (r, i))) := by
            intro i
            have hiff : ∀ j : Λ, (i = (j.1 + 1, j.2)) ↔ j = (i.1 - 1, i.2) := by
              intro ⟨a, b⟩
              constructor
              · intro heq; cases heq; ext <;> simp
              · intro heq; cases heq; ext <;> simp
            simp_rw [hiff]
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
          have h3 : ∀ i : Λ,
              (∑ j : Λ, (if j = (i.1, i.2 + 1) then β else 0) * spinVal (σ (r, i)) * spinVal (σ (r, j))) =
              β * (spinVal (σ (r, i)) * spinVal (σ (r, (i.1, i.2 + 1)))) := by
            intro i
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
          have h4 : ∀ i : Λ,
              (∑ j : Λ, (if i = (j.1, j.2 + 1) then β else 0) * spinVal (σ (r, i)) * spinVal (σ (r, j))) =
              β * (spinVal (σ (r, (i.1, i.2 - 1))) * spinVal (σ (r, i))) := by
            intro i
            have hiff : ∀ j : Λ, (i = (j.1, j.2 + 1)) ↔ j = (i.1, i.2 - 1) := by
              intro ⟨a, b⟩
              constructor
              · intro heq; cases heq; ext <;> simp
              · intro heq; cases heq; ext <;> simp
            simp_rw [hiff]
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
          have hshift1 : (∑ i : Λ, β * (spinVal (σ (r, (i.1 - 1, i.2))) * spinVal (σ (r, i)))) =
              ∑ i : Λ, β * (spinVal (σ (r, i)) * spinVal (σ (r, (i.1 + 1, i.2)))) := by
            let e : Λ ≃ Λ :=
              { toFun := fun ⟨a, b⟩ => (a - 1, b)
                invFun := fun ⟨a, b⟩ => (a + 1, b)
                left_inv := fun ⟨a, b⟩ => by ext <;> simp
                right_inv := fun ⟨a, b⟩ => by ext <;> simp }
            exact Fintype.sum_equiv e _ _ fun ⟨a, b⟩ => by simp [e]
          have hshift2 : (∑ i : Λ, β * (spinVal (σ (r, (i.1, i.2 - 1))) * spinVal (σ (r, i)))) =
              ∑ i : Λ, β * (spinVal (σ (r, i)) * spinVal (σ (r, (i.1, i.2 + 1)))) := by
            let e : Λ ≃ Λ :=
              { toFun := fun ⟨a, b⟩ => (a, b - 1)
                invFun := fun ⟨a, b⟩ => (a, b + 1)
                left_inv := fun ⟨a, b⟩ => by ext <;> simp
                right_inv := fun ⟨a, b⟩ => by ext <;> simp }
            exact Fintype.sum_equiv e _ _ fun ⟨a, b⟩ => by simp [e]
          dsimp [horizJ]
          simp_rw [add_mul, Finset.sum_add_distrib, h1, h2, h3, h4]
          rw [hshift1, hshift2]
          simp only [← Finset.mul_sum]
          ring
        have hlhs : (∑ i : Λ, ∑ j : Λ, (rowWeight r * horizJ i j) *
            spinVal (σ (r, i)) * spinVal (σ (r, j))) =
            rowWeight r * (∑ i : Λ, ∑ j : Λ, horizJ i j * spinVal (σ (r, i)) * spinVal (σ (r, j))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        have hflhs : (∑ i : Λ, (rowWeight r * h) * spinVal (σ (r, i))) =
            rowWeight r * (h * ∑ i : Λ, spinVal (σ (r, i))) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hlhs, hsum_j, hflhs]; dsimp only; ring
      -- Split double sum over `V = Fin (L + 2) × Λ` into `r1 = r2` (horizontal) and `|r1 - r2| = 1` (vertical)
      have hdouble : (1 / 2 : ℝ) * (∑ x : V, ∑ y : V, M_cyl.J x y * spinVal (σ x) * spinVal (σ y)) +
          (∑ x : V, M_cyl.h x * spinVal (σ x)) =
          (∑ r : Fin (L + 2), rowWeight r * torusRowPotential w1 w2 R β h (fun i => σ (r, i))) +
          (∑ r : Fin (L + 1), β * ∑ i : Λ,
            spinVal (σ (⟨r.1, by omega⟩, i)) * spinVal (σ (⟨r.1 + 1, by omega⟩, i))) := by
        have hpair : (∑ x : V, ∑ y : V, M_cyl.J x y * spinVal (σ x) * spinVal (σ y)) =
            (∑ r : Fin (L + 2), ∑ i : Λ, ∑ j : Λ,
              (rowWeight r * horizJ i j) * spinVal (σ (r, i)) * spinVal (σ (r, j))) +
            (∑ r1 : Fin (L + 2), ∑ r2 : Fin (L + 2),
              if r1.1 + 1 = r2.1 ∨ r2.1 + 1 = r1.1 then
                β * ∑ i : Λ, spinVal (σ (r1, i)) * spinVal (σ (r2, i))
              else 0) := by
          change (∑ x : Fin (L + 2) × Λ, ∑ y : Fin (L + 2) × Λ,
            M_cyl.J x y * spinVal (σ x) * spinVal (σ y)) = _
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          have hsplit : ∀ r1 : Fin (L + 2),
              (∑ i : Λ, ∑ r2 : Fin (L + 2), ∑ j : Λ,
                M_cyl.J (r1, i) (r2, j) * spinVal (σ (r1, i)) * spinVal (σ (r2, j))) =
              (∑ i : Λ, ∑ j : Λ, (rowWeight r1 * horizJ i j) * spinVal (σ (r1, i)) * spinVal (σ (r1, j))) +
              (∑ r2 : Fin (L + 2),
                if r1.1 + 1 = r2.1 ∨ r2.1 + 1 = r1.1 then
                  β * ∑ i : Λ, spinVal (σ (r1, i)) * spinVal (σ (r2, i))
                else 0) := by
            intro r1
            rw [Finset.sum_comm]
            have hterm : ∀ r2 : Fin (L + 2),
                (∑ i : Λ, ∑ j : Λ, M_cyl.J (r1, i) (r2, j) * spinVal (σ (r1, i)) * spinVal (σ (r2, j))) =
                (if r1 = r2 then ∑ i : Λ, ∑ j : Λ, (rowWeight r1 * horizJ i j) * spinVal (σ (r1, i)) * spinVal (σ (r2, j)) else 0) +
                (if r1.1 + 1 = r2.1 ∨ r2.1 + 1 = r1.1 then β * ∑ i : Λ, spinVal (σ (r1, i)) * spinVal (σ (r2, i)) else 0) := by
              intro r2
              by_cases hr : r1 = r2
              · subst hr
                have hne : ¬ (r1.1 + 1 = r1.1 ∨ r1.1 + 1 = r1.1) := by omega
                simp only [M_cyl, ↓reduceIte, hne, add_zero]
              · simp only [hr, ite_false, zero_add]
                by_cases hadj : r1.1 + 1 = r2.1 ∨ r2.1 + 1 = r1.1
                · simp only [hadj, ite_true, M_cyl, hr, ite_false, true_and]
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
                · dsimp only [M_cyl]
                  simp only [hr, hadj, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]
            simp_rw [hterm, Finset.sum_add_distrib]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          simp_rw [hsplit, Finset.sum_add_distrib]
        have hvert : (∑ r1 : Fin (L + 2), ∑ r2 : Fin (L + 2),
            if r1.1 + 1 = r2.1 ∨ r2.1 + 1 = r1.1 then
              β * ∑ i : Λ, spinVal (σ (r1, i)) * spinVal (σ (r2, i))
            else 0) =
            2 * ∑ r : Fin (L + 1), β * ∑ i : Λ,
              spinVal (σ (⟨r.1, by omega⟩, i)) * spinVal (σ (⟨r.1 + 1, by omega⟩, i)) := by
          have hdisj : ∀ r1 r2 : Fin (L + 2),
              (if r1.1 + 1 = r2.1 ∨ r2.1 + 1 = r1.1 then
                β * ∑ i : Λ, spinVal (σ (r1, i)) * spinVal (σ (r2, i)) else 0) =
              (if r1.1 + 1 = r2.1 then β * ∑ i : Λ, spinVal (σ (r1, i)) * spinVal (σ (r2, i)) else 0) +
              (if r2.1 + 1 = r1.1 then β * ∑ i : Λ, spinVal (σ (r1, i)) * spinVal (σ (r2, i)) else 0) := by
            intro r1 r2
            by_cases h1 : r1.1 + 1 = r2.1
            · have h2 : r2.1 + 1 ≠ r1.1 := by omega
              simp [h1, h2]
            · by_cases h2 : r2.1 + 1 = r1.1
              · simp [h1, h2]
              · simp [h1, h2]
          simp_rw [hdisj, Finset.sum_add_distrib]
          have hup : (∑ r1 : Fin (L + 2), ∑ r2 : Fin (L + 2),
              if r1.1 + 1 = r2.1 then β * ∑ i : Λ, spinVal (σ (r1, i)) * spinVal (σ (r2, i)) else 0) =
              ∑ r : Fin (L + 1), β * ∑ i : Λ,
                spinVal (σ (⟨r.1, by omega⟩, i)) * spinVal (σ (⟨r.1 + 1, by omega⟩, i)) := by
            rw [Fin.sum_univ_castSucc]
            have hlast0 : (∑ r2 : Fin (L + 2),
                if (Fin.last (L + 1)).1 + 1 = r2.1 then
                  β * ∑ i : Λ, spinVal (σ (Fin.last (L + 1), i)) * spinVal (σ (r2, i)) else 0) = 0 := by
              refine Finset.sum_eq_zero fun r2 _ => ?_
              have hne : ¬ ((Fin.last (L + 1)).1 + 1 = r2.1) := by
                have := r2.2; simp only [Fin.val_last]; omega
              exact ite_eq_right_iff.mpr fun h => absurd h hne
            rw [hlast0, add_zero]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hiff : ∀ r2 : Fin (L + 2), (r.1 + 1 = r2.1) ↔ r2 = ⟨r.1 + 1, by omega⟩ := fun r2 =>
              ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
            simp only [Fin.val_castSucc]
            simp_rw [hiff]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rfl
          have hdn : (∑ r1 : Fin (L + 2), ∑ r2 : Fin (L + 2),
              if r2.1 + 1 = r1.1 then β * ∑ i : Λ, spinVal (σ (r1, i)) * spinVal (σ (r2, i)) else 0) =
              ∑ r : Fin (L + 1), β * ∑ i : Λ,
                spinVal (σ (⟨r.1, by omega⟩, i)) * spinVal (σ (⟨r.1 + 1, by omega⟩, i)) := by
            rw [Finset.sum_comm]
            have hcomm : ∀ r2 r1 : Fin (L + 2),
                (∑ i : Λ, spinVal (σ (r1, i)) * spinVal (σ (r2, i))) =
                ∑ i : Λ, spinVal (σ (r2, i)) * spinVal (σ (r1, i)) := fun r2 r1 =>
              Finset.sum_congr rfl fun i _ => mul_comm _ _
            simp_rw [hcomm]
            exact hup
          rw [hup, hdn]; ring
        rw [hpair, hvert, Fintype.sum_prod_type]
        have hcomb : (1 / 2 : ℝ) * (∑ r : Fin (L + 2), ∑ i : Λ, ∑ j : Λ,
            (rowWeight r * horizJ i j) * spinVal (σ (r, i)) * spinVal (σ (r, j))) +
            (∑ r : Fin (L + 2), ∑ i : Λ, (rowWeight r * h) * spinVal (σ (r, i))) =
            ∑ r : Fin (L + 2), rowWeight r * torusRowPotential w1 w2 R β h (fun i => σ (r, i)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => hhor_row r
        dsimp [M_cyl]
        linarith
      rw [hdouble]
      have hpot_split :
          (∑ r : Fin (L + 1),
            ((1 / 2 : ℝ) * torusRowPotential w1 w2 R β h (fun i => σ (⟨r.1, by omega⟩, i)) +
             β * (∑ i : Λ, spinVal (σ (⟨r.1, by omega⟩, i)) * spinVal (σ (⟨r.1 + 1, by omega⟩, i))) +
             (1 / 2 : ℝ) * torusRowPotential w1 w2 R β h (fun i => σ (⟨r.1 + 1, by omega⟩, i)))) =
          (∑ r : Fin (L + 2), rowWeight r * torusRowPotential w1 w2 R β h (fun i => σ (r, i))) +
          (∑ r : Fin (L + 1), β * ∑ i : Λ,
            spinVal (σ (⟨r.1, by omega⟩, i)) * spinVal (σ (⟨r.1 + 1, by omega⟩, i))) := by
        simp_rw [Finset.sum_add_distrib]
        suffices hpot :
            (∑ r : Fin (L + 1), (1 / 2 : ℝ) * torusRowPotential w1 w2 R β h (fun i => σ (⟨r.1, by omega⟩, i))) +
            (∑ r : Fin (L + 1), (1 / 2 : ℝ) * torusRowPotential w1 w2 R β h (fun i => σ (⟨r.1 + 1, by omega⟩, i))) =
            ∑ r : Fin (L + 2), rowWeight r * torusRowPotential w1 w2 R β h (fun i => σ (r, i)) by
          linarith
        let p : Fin (L + 2) → ℝ := fun r => torusRowPotential w1 w2 R β h (fun i => σ (r, i))
        have h1 : (∑ r : Fin (L + 1), (1 / 2 : ℝ) * p ⟨r.1, by omega⟩) =
            (∑ r : Fin (L + 2), (1 / 2 : ℝ) * p r) - (1 / 2 : ℝ) * p (Fin.last (L + 1)) := by
          conv_rhs => rw [Fin.sum_univ_castSucc]
          simp only [add_sub_cancel_right]
          refine Finset.sum_congr rfl fun r _ => rfl
        have h2 : (∑ r : Fin (L + 1), (1 / 2 : ℝ) * p ⟨r.1 + 1, by omega⟩) =
            (∑ r : Fin (L + 2), (1 / 2 : ℝ) * p r) - (1 / 2 : ℝ) * p 0 := by
          conv_rhs => rw [Fin.sum_univ_succ]
          simp [Fin.succ]
        have h3 : (∑ r : Fin (L + 2), rowWeight r * p r) =
            (∑ r : Fin (L + 2), p r) - (1 / 2 : ℝ) * p 0 - (1 / 2 : ℝ) * p (Fin.last (L + 1)) := by
          have hpt : ∀ r : Fin (L + 2), rowWeight r * p r =
              p r - (if r = 0 then (1 / 2 : ℝ) * p r else 0) -
              (if r = Fin.last (L + 1) then (1 / 2 : ℝ) * p r else 0) := by
            intro r
            by_cases hr0 : r = 0
            · subst hr0
              have hne : (0 : Fin (L + 2)) ≠ Fin.last (L + 1) := by
                intro heq; have := congrArg Fin.val heq; simp at this
              simp [rowWeight, hne]; ring
            · by_cases hrL : r = Fin.last (L + 1)
              · subst hrL; simp [rowWeight, hr0]; ring
              · have h2' : r.1 ≠ L + 1 := fun h => hrL (Fin.ext h)
                simp [rowWeight, hr0, hrL, h2']
          simp_rw [hpt, Finset.sum_sub_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h4 : (∑ r : Fin (L + 2), (1 / 2 : ℝ) * p r) + (∑ r : Fin (L + 2), (1 / 2 : ℝ) * p r) =
            ∑ r : Fin (L + 2), p r := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
        change (∑ r : Fin (L + 1), (1 / 2 : ℝ) * p ⟨r.1, by omega⟩) +
          (∑ r : Fin (L + 1), (1 / 2 : ℝ) * p ⟨r.1 + 1, by omega⟩) =
          ∑ r : Fin (L + 2), rowWeight r * p r
        linarith
      linarith
    -- Now show `F_L L s = M_cyl.condExpect S0 (pin s) (fun σ => f (row 1))` and apply `condExpect_monotone_in_pin`!
    let S0 : Finset V := Finset.univ.filter (fun x : V => x.1 = 0)
    let f_cyl : SpinConfig V → ℝ := fun σ => f (fun i => σ (⟨1, by omega⟩, i))
    have hf_cyl_mono : Monotone f_cyl := fun σ1 σ2 hle => hf (fun i => hle (⟨1, by omega⟩, i))
    have hF_eq_cond : ∀ s0 : SpinConfig Λ,
        F_L L s0 = M_cyl.condExpect S0 (fun v => s0 v.1.2) f_cyl := by
      intro s0
      -- Biject `pinConfigs S0 (pin s0)` with `(s1 : SpinConfig Λ) × (Fin L → SpinConfig Λ)`
      let rowSum : ∀ (g : SpinConfig Λ → ℝ),
          (∑ σ ∈ pinConfigs S0 (fun v => s0 v.1.2), M_cyl.weight σ * g (fun i => σ (⟨1, by omega⟩, i))) =
          ∑ s1 : SpinConfig Λ, T s0 s1 * Matrix.mulVec (T ^ L) oneVec s1 * g s1 := by
        intro g
        let eqv : {σ : SpinConfig V // σ ∈ pinConfigs S0 (fun v => s0 v.1.2)} ≃
            (SpinConfig Λ × (Fin L → SpinConfig Λ)) :=
          { toFun := fun ⟨σ, _⟩ =>
              (fun i => σ (⟨1, by omega⟩, i), fun r i => σ (⟨r.1 + 2, by omega⟩, i))
            invFun := fun ⟨s1, rest⟩ =>
              ⟨fun ⟨r, i⟩ =>
                if hr0 : r.1 = 0 then s0 i
                else if hr1 : r.1 = 1 then s1 i
                else rest ⟨r.1 - 2, by omega⟩ i,
               by
                 rw [pinConfigs, Finset.mem_filter]
                 refine ⟨Finset.mem_univ _, fun ⟨⟨r, i⟩, hmem⟩ => ?_⟩
                 have hr0 : r = 0 := (Finset.mem_filter.mp hmem).2
                 simp [hr0]⟩
            left_inv := fun ⟨σ, hσ⟩ => by
              ext ⟨⟨r, hr⟩, i⟩
              have hpin := (Finset.mem_filter.mp hσ).2
              by_cases hr0 : r = 0
              · subst hr0
                have hmem : ((0 : Fin (L + 2)), i) ∈ S0 := by simp [S0]
                have := hpin ⟨(0, i), hmem⟩
                simpa using this.symm
              · by_cases hr1 : r = 1
                · subst hr1; simp
                · simp only [hr0, hr1, ↓reduceDIte]
                  have : r - 2 + 2 = r := by omega
                  congr 2; exact Fin.ext this
            right_inv := fun ⟨s1, rest⟩ => by
              ext i
              · simp
              · simp }
        rw [← Finset.sum_coe_sort (pinConfigs S0 _)]
        rw [Fintype.sum_equiv eqv _
          (fun p => T s0 p.1 *
            (∏ r : Fin L, T (if r.1 = 0 then p.1 else p.2 ⟨r.1 - 1, by omega⟩) (p.2 r)) * g p.1)
          (fun ⟨σ, hσ⟩ => ?_)]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s1 _ => ?_
          have htail : (∑ q : Fin L → SpinConfig Λ,
              ∏ r : Fin L, T (if r.1 = 0 then s1 else q ⟨r.1 - 1, by omega⟩) (q r)) =
              Matrix.mulVec (T ^ L) oneVec s1 := by
            clear * -
            induction L generalizing s1 with
            | zero => simp [Matrix.one_mulVec, oneVec]
            | succ m ih =>
              rw [pow_succ', ← Matrix.mulVec_mulVec]
              change _ = ∑ x : SpinConfig Λ, T s1 x * Matrix.mulVec (T ^ m) oneVec x
              let eqq : (Fin (m + 1) → SpinConfig Λ) ≃ (SpinConfig Λ × (Fin m → SpinConfig Λ)) :=
                { toFun := fun q => (q 0, fun r => q r.succ)
                  invFun := fun ⟨x, p⟩ => Fin.cons x p
                  left_inv := fun q => Fin.cons_self_tail q
                  right_inv := fun ⟨x, p⟩ => by ext <;> simp }
              rw [Fintype.sum_equiv eqq _
                (fun p => T s1 p.1 * ∏ r : Fin m, T (if r.1 = 0 then p.1 else p.2 ⟨r.1 - 1, by omega⟩) (p.2 r))
                (fun q => by
                  rw [Fin.prod_univ_succ]; simp only [eqq, Fin.val_zero, ↓reduceIte]
                  congr 1; refine Finset.prod_congr rfl fun r _ => ?_
                  by_cases hr0 : r.1 = 0
                  · have hs : r.succ.1 ≠ 0 := by simp [Fin.val_succ]
                    simp only [hr0, hs, ↓reduceIte]
                    congr 1; exact congrArg q (Fin.ext (by simp [Fin.val_succ, hr0]))
                  · have hs : r.succ.1 ≠ 0 := by simp [Fin.val_succ]
                    simp only [hr0, hs, ↓reduceIte]
                    congr 2; apply Fin.ext; simp [Fin.val_succ]; omega)]
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp only
              rw [← Finset.mul_sum, ih x]
          have hfactor : (∑ q : Fin L → SpinConfig Λ,
              T s0 s1 * (∏ r : Fin L, T (if r.1 = 0 then s1 else q ⟨r.1 - 1, by omega⟩) (q r)) * g s1) =
              T s0 s1 * (∑ q : Fin L → SpinConfig Λ,
                ∏ r : Fin L, T (if r.1 = 0 then s1 else q ⟨r.1 - 1, by omega⟩) (q r)) * g s1 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [hfactor, htail]
        · rw [hweight_eq σ, Fin.prod_univ_succ]
          simp only [Fin.val_zero, zero_add]
          have hpin := (Finset.mem_filter.mp hσ).2
          have hrow0 : (fun i : Λ => σ (⟨0, by omega⟩, i)) = s0 := by
            funext i
            exact hpin ⟨(0, i), by simp [S0]⟩
          rw [hrow0]
          dsimp [eqv]
          congr 2
          refine Finset.prod_congr rfl fun r _ => ?_
          by_cases hr0 : r.1 = 0
          · simp only [hr0, ↓reduceIte]
            congr 1
            funext i; congr 2; apply Fin.ext; simp [hr0]
          · simp only [hr0, ↓reduceIte]
            congr 1
            funext i; congr 2; apply Fin.ext; simp; omega
      have hnum := rowSum f
      have hden := rowSum (fun _ => 1)
      have hden' : (∑ s1 : SpinConfig Λ, T s0 s1 * Matrix.mulVec (T ^ L) oneVec s1 * 1) =
          Matrix.mulVec (T ^ (L + 1)) oneVec s0 := by
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        change (∑ s1 : SpinConfig Λ, T s0 s1 * Matrix.mulVec (T ^ L) oneVec s1 * 1) =
          ∑ s1 : SpinConfig Λ, T s0 s1 * Matrix.mulVec (T ^ L) oneVec s1
        refine Finset.sum_congr rfl fun s1 _ => by ring
      unfold FiniteIsingModel.condExpect
      change (∑ s1 : SpinConfig Λ, T s0 s1 * Matrix.mulVec (T ^ L) oneVec s1 * f s1) /
          Matrix.mulVec (T ^ (L + 1)) oneVec s0 =
        (∑ σ ∈ pinConfigs S0 (fun v => s0 v.1.2), M_cyl.weight σ * f (fun i => σ (⟨1, by omega⟩, i))) /
          ∑ σ ∈ pinConfigs S0 (fun v => s0 v.1.2), M_cyl.weight σ
      rw [hnum, ← hden', ← hden]
      simp
    rw [hF_eq_cond s1, hF_eq_cond s2]
    exact condExpect_monotone_in_pin M_cyl f_cyl hf_cyl_mono S0 _ _ (fun v => hs v.1.2)
  -- Pass to `L → ∞` in `F_L L s1 ≤ F_L L s2`
  have hFL_tendsto : ∀ s : SpinConfig Λ,
      Filter.Tendsto (fun L : ℕ => F_L L s) Filter.atTop
        (nhds (∑ s' : SpinConfig Λ, markovKernelOfPerron T lam ξ s s' * f s')) := by
    intro s
    have hsum_ξ_pos : 0 < ∑ t : SpinConfig Λ, ξ t :=
      Finset.sum_pos (fun t _ => hC.ξ_pos t) Finset.univ_nonempty
    have hden_pos : 0 < lam * ((∑ t : SpinConfig Λ, ξ t) * ξ s) :=
      mul_pos hC.lam_pos (mul_pos hsum_ξ_pos (hC.ξ_pos s))
    have hrew : ∀ L : ℕ, F_L L s =
        (∑ s' : SpinConfig Λ, T s s' * (Matrix.mulVec (T ^ L) oneVec s' / lam ^ L) * f s') /
          (lam * (Matrix.mulVec (T ^ (L + 1)) oneVec s / lam ^ (L + 1))) := by
      intro L
      dsimp [F_L]
      have hlp : lam ^ L ≠ 0 := (pow_pos hC.lam_pos L).ne'
      have hlp1 : lam ^ (L + 1) = lam * lam ^ L := pow_succ' lam L
      rw [hlp1]
      have h1 : (∑ s' : SpinConfig Λ, T s s' * (Matrix.mulVec (T ^ L) oneVec s' / lam ^ L) * f s') =
          (∑ s' : SpinConfig Λ, T s s' * Matrix.mulVec (T ^ L) oneVec s' * f s') / lam ^ L := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s' _ => by ring
      rw [h1]
      have h2 : lam * (Matrix.mulVec (T ^ (L + 1)) oneVec s / (lam * lam ^ L)) =
          Matrix.mulVec (T ^ (L + 1)) oneVec s / lam ^ L := by
        field_simp [hC.lam_pos.ne', hlp]
      rw [h2, div_div_div_cancel_right₀ hlp]
    simp_rw [hrew]
    have hnum_t : Filter.Tendsto
        (fun L : ℕ => ∑ s' : SpinConfig Λ, T s s' * (Matrix.mulVec (T ^ L) oneVec s' / lam ^ L) * f s')
        Filter.atTop
        (nhds (∑ s' : SpinConfig Λ, T s s' * ((∑ t : SpinConfig Λ, ξ t) * ξ s') * f s')) :=
      tendsto_finsetSum Finset.univ fun s' _ =>
        ((hlim_ratio s').const_mul (T s s')).mul_const (f s')
    have hden_t : Filter.Tendsto
        (fun L : ℕ => lam * (Matrix.mulVec (T ^ (L + 1)) oneVec s / lam ^ (L + 1)))
        Filter.atTop
        (nhds (lam * ((∑ t : SpinConfig Λ, ξ t) * ξ s))) :=
      ((hlim_ratio s).comp (Filter.tendsto_add_atTop_nat 1)).const_mul lam
    have hquot := hnum_t.div hden_t hden_pos.ne'
    have hlim_eq : (∑ s' : SpinConfig Λ, T s s' * ((∑ t : SpinConfig Λ, ξ t) * ξ s') * f s') /
        (lam * ((∑ t : SpinConfig Λ, ξ t) * ξ s)) =
        ∑ s' : SpinConfig Λ, markovKernelOfPerron T lam ξ s s' * f s' := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s' _ => ?_
      unfold markovKernelOfPerron
      field_simp [hC.lam_pos.ne', hsum_ξ_pos.ne', (hC.ξ_pos s).ne']
    rwa [hlim_eq] at hquot
  intro s1 s2 hs
  exact le_of_tendsto_of_tendsto (hFL_tendsto s1) (hFL_tendsto s2)
    (Filter.Eventually.of_forall fun L => hFL_mono L hs)

/-- Principal upper-set indicators `{1_{s ≥ t}}` separate every nonzero vector in `L²(π)`
(proved by strong induction on the number of `false` coordinates of `t`). -/
private lemma upper_set_separates {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (π φ : SpinConfig Λ → ℝ) (hπ : ∀ s, 0 < π s)
    (horth : ∀ t : SpinConfig Λ, (∑ s : SpinConfig Λ, π s * (if t ≤ s then (1 : ℝ) else 0) * φ s) = 0) :
    φ = 0 := by
  let numFalse : SpinConfig Λ → ℕ := fun t => (Finset.univ.filter (fun v : Λ => t v = false)).card
  suffices h : ∀ k : ℕ, ∀ t : SpinConfig Λ, numFalse t = k → φ t = 0 by
    funext t; exact h (numFalse t) t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t ht
    have hsum := horth t
    have hsplit : (∑ s : SpinConfig Λ, π s * (if t ≤ s then (1 : ℝ) else 0) * φ s) =
        π t * φ t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
      have hself : π t * (if t ≤ t then (1 : ℝ) else 0) * φ t = π t * φ t := by simp
      rw [hself]
      have hrest : (∑ s ∈ Finset.univ.erase t, π s * (if t ≤ s then (1 : ℝ) else 0) * φ s) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hne : s ≠ t := (Finset.mem_erase.mp hs).1
        by_cases hle : t ≤ s
        · have hlt_card : numFalse s < numFalse t := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun v hv => ?_, fun heq => hne ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              have := hle v; rw [hv] at this
              cases ht' : t v
              · rfl
              · rw [ht'] at this; exact absurd this (by decide : ¬ ((true : Bool) ≤ false))
            · funext v
              have hiff : (s v = false) ↔ (t v = false) := by
                have := congrArg (fun F : Finset Λ => v ∈ F) heq
                simpa [Finset.mem_filter] using this
              cases hs' : s v <;> cases ht' : t v <;> simp_all
          rw [ih (numFalse s) (ht ▸ hlt_card) s rfl, mul_zero]
        · simp [hle]
      rw [hrest, add_zero]
    rw [hsplit] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (hπ t).ne'

/-- Section 4.3 Lemma 4.4, for `β > 0`, `R ≥ 3` and widths `≥ 1`: existence of a nonzero real increasing
first-excited eigenfunction `ψ`
of `P = markovKernelOfPerron T lam ξ` and exact covariance identity
`Cov_π(sgn ψ(S_0), ψ(S_{Rl})) = e^{-g l} E_π|ψ|` with `0 < E_π|ψ|`. -/
theorem torus_increasing_first_excited_eigenfunction_proof (w1 w2 R : ℕ)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β h : ℝ) (hβ : 0 < β)
    (hM2 : letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
           letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
           2 ≤ Fintype.card (SpinConfig (TorusRow w1 w2 R))) :
    letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    ∀ (S : TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 R))) Fintype.card_pos)
      (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
      IsConcreteTorusSpectrum w1 w2 R β h S lam ξ →
      let P := markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ
      let π := stationaryLawOfPerron ξ
      let g := S.firstPositiveEig hM2
      ∃ ψ : SpinConfig (TorusRow w1 w2 R) → ℝ,
        Monotone ψ ∧ ψ ≠ 0 ∧ (∑ s, π s * ψ s) = 0 ∧
        (∀ s, (∑ s', P s s' * ψ s') = Real.exp (-g / (R : ℝ)) * ψ s) ∧
        0 < ∑ s, π s * |ψ s| ∧
        ∀ l : ℕ,
          (∑ s, ∑ s', π s * (P ^ (R * l)) s s' * realSgn (ψ s) * ψ s') =
            Real.exp (-g * (l : ℝ)) * (∑ s, π s * |ψ s|) := by
  let _ : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
  let _ : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
  intro S lam ξ hC
  let Λ := TorusRow w1 w2 R
  let T := torusTransferMatrix w1 w2 R β h
  let P := markovKernelOfPerron T lam ξ
  let π := stationaryLawOfPerron ξ
  let M := Fintype.card (SpinConfig Λ)
  let hM : 0 < M := Fintype.card_pos
  let g := S.firstPositiveEig hM2
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  obtain ⟨v, hv0, hv_orth, hv_eig⟩ := hC.exists_eigenbasis
  -- `L²(π)`-orthonormal eigenbasis `φ i s = v i s / ξ s` of `P` with eigenvalues `μ i = exp(-S.E i / R)`
  let φ : Fin M → SpinConfig Λ → ℝ := fun i s => v i s / ξ s
  let μ : Fin M → ℝ := fun i => Real.exp (-S.E i / (R : ℝ))
  have hπ_pos : ∀ s, 0 < π s := fun s => sq_pos_of_pos (hC.ξ_pos s)
  have hπ_sum : (∑ s : SpinConfig Λ, π s) = 1 := by
    have := hv_orth ⟨0, hM⟩ ⟨0, hM⟩
    simp only [ite_true, hv0] at this
    simpa [π, stationaryLawOfPerron, sq] using this
  have hφ_orth : ∀ i j : Fin M, (∑ s : SpinConfig Λ, π s * φ i s * φ j s) = if i = j then 1 else 0 := by
    intro i j
    have hpt : ∀ s : SpinConfig Λ, π s * φ i s * φ j s = v i s * v j s := fun s => by
      dsimp [π, stationaryLawOfPerron, φ]
      have hξ := (hC.ξ_pos s).ne'
      field_simp [hξ]
    simp_rw [hpt]
    exact hv_orth i j
  have hφ0 : φ ⟨0, hM⟩ = fun _ => 1 := by
    funext s; change v ⟨0, hM⟩ s / ξ s = 1; rw [hv0, div_self (hC.ξ_pos s).ne']
  have hPφ : ∀ (i : Fin M) (s : SpinConfig Λ), (∑ s' : SpinConfig Λ, P s s' * φ i s') = μ i * φ i s := by
    intro i s
    have hpt : ∀ s' : SpinConfig Λ, P s s' * φ i s' = (T s s' * v i s') / (lam * ξ s) := fun s' => by
      dsimp [P, markovKernelOfPerron, φ]
      have hξ' := (hC.ξ_pos s').ne'
      have hξ := (hC.ξ_pos s).ne'
      field_simp [hξ', hξ, hC.lam_pos.ne']
    simp_rw [hpt, ← Finset.sum_div]
    have he := congrFun (hv_eig i) s
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at he
    rw [he]
    dsimp [φ, μ]
    field_simp [hC.lam_pos.ne', (hC.ξ_pos s).ne']
  have hP_pow_φ : ∀ (n : ℕ) (i : Fin M) (s : SpinConfig Λ),
      (∑ s' : SpinConfig Λ, (P ^ n) s s' * φ i s') = (μ i) ^ n * φ i s := by
    intro n
    induction n with
    | zero =>
      intro i s
      simp [Matrix.one_apply]
    | succ k ih =>
      intro i s
      rw [pow_succ']
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ u : SpinConfig Λ,
          (∑ s' : SpinConfig Λ, P s u * (P ^ k) u s' * φ i s') =
          P s u * ((μ i) ^ k * φ i u) := by
        intro u
        rw [← ih i u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => by ring
      simp_rw [hinner]
      have hfac : (∑ u : SpinConfig Λ, P s u * ((μ i) ^ k * φ i u)) =
          (μ i) ^ k * (∑ u : SpinConfig Λ, P s u * φ i u) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      rw [hfac, hPφ i s, pow_succ']; ring
  -- Basis expansion of any `f : SpinConfig Λ → ℝ` in `{φ i}`
  have hφ_expand : ∀ (f : SpinConfig Λ → ℝ) (s : SpinConfig Λ),
      f s = ∑ i : Fin M, (∑ u : SpinConfig Λ, π u * φ i u * f u) * φ i s := by
    let U : Matrix (SpinConfig Λ) (Fin M) ℝ := Matrix.of (fun s i => v i s)
    have hUUt : U * Uᵀ = 1 := ortho_cols_mul_transpose hC.dim_eq.symm v hv_orth
    intro f s
    have hs : (∑ u : SpinConfig Λ, (U * Uᵀ) s u * (ξ u * f u)) = ξ s * f s := by
      rw [hUUt]; simp [Matrix.one_apply]
    have hexp : (∑ u : SpinConfig Λ, (U * Uᵀ) s u * (ξ u * f u)) =
        ∑ i : Fin M, v i s * (∑ u : SpinConfig Λ, v i u * (ξ u * f u)) := by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    have hξ := (hC.ξ_pos s).ne'
    have h1 : f s = (∑ i : Fin M, v i s * (∑ u : SpinConfig Λ, v i u * (ξ u * f u))) / ξ s := by
      rw [← hexp, hs]; exact (mul_div_cancel_left₀ (f s) hξ).symm
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcoeff : (∑ u : SpinConfig Λ, v i u * (ξ u * f u)) =
        ∑ u : SpinConfig Λ, π u * φ i u * f u := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp [π, stationaryLawOfPerron, φ]; field_simp [(hC.ξ_pos u).ne']
    rw [hcoeff]; dsimp [φ]; ring
  -- Pick an index `i_g ≠ 0` attaining `S.E i_g = g`
  have hne_er : (Finset.univ.erase (⟨0, hM⟩ : Fin M)).Nonempty :=
    ⟨⟨1, lt_of_lt_of_le (by decide : 1 < 2) hM2⟩, by simp [Fin.ext_iff]⟩
  obtain ⟨ig, hig_mem, hig_eq⟩ := Finset.exists_mem_eq_inf' hne_er S.E
  have hig_ne0 : ig ≠ ⟨0, hM⟩ := (Finset.mem_erase.mp hig_mem).1
  have hEg : S.E ig = g := hig_eq.symm
  have hg_pos : 0 < g := hEg ▸ S.pos_excited ig hig_ne0
  have hg_le : ∀ i : Fin M, i ≠ ⟨0, hM⟩ → g ≤ S.E i := fun i hi =>
    Finset.inf'_le S.E (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  -- `φ ig ≠ 0`, so some upper-set indicator `1_{· ≥ t0}` has nonzero `L²(π)` inner product with `φ ig`
  have hφig_ne0 : φ ig ≠ 0 := by
    intro h0
    have := hφ_orth ig ig
    simp [h0] at this
  have hex_t0 : ∃ t0 : SpinConfig Λ,
      (∑ s : SpinConfig Λ, π s * (if t0 ≤ s then (1 : ℝ) else 0) * φ ig s) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hφig_ne0 (upper_set_separates π (φ ig) hπ_pos hall)
  obtain ⟨t0, ht0⟩ := hex_t0
  let ind : SpinConfig Λ → ℝ := fun s => if t0 ≤ s then 1 else 0
  let meanInd : ℝ := ∑ u : SpinConfig Λ, π u * ind u
  let f : SpinConfig Λ → ℝ := fun s => ind s - meanInd
  have hf_mono : Monotone f := by
    intro s1 s2 hs
    dsimp [f, ind]
    by_cases h1 : t0 ≤ s1
    · have h2 : t0 ≤ s2 := le_trans h1 hs
      simp [h1, h2]
    · by_cases h2 : t0 ≤ s2
      · simp [h1, h2]
      · simp [h1, h2]
  let c : Fin M → ℝ := fun i => ∑ u : SpinConfig Λ, π u * φ i u * f u
  have hc0 : c ⟨0, hM⟩ = 0 := by
    change (∑ u : SpinConfig Λ, π u * φ ⟨0, hM⟩ u * (ind u - meanInd)) = 0
    rw [hφ0]
    simp_rw [mul_one, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_sum, one_mul]
    exact sub_self _
  have hcig : c ig ≠ 0 := by
    have heq : c ig = ∑ u : SpinConfig Λ, π u * ind u * φ ig u := by
      dsimp [c, f]
      have horth0 : (∑ u : SpinConfig Λ, π u * φ ig u) = 0 := by
        have := hφ_orth ig ⟨0, hM⟩
        rw [hφ0, ite_eq_right_iff.mpr (fun h => absurd h hig_ne0)] at this
        simpa using this
      calc
        (∑ u : SpinConfig Λ, π u * φ ig u * (ind u - meanInd))
            = (∑ u : SpinConfig Λ, π u * ind u * φ ig u) - meanInd * (∑ u : SpinConfig Λ, π u * φ ig u) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ u : SpinConfig Λ, π u * ind u * φ ig u := by rw [horth0, mul_zero, sub_zero]
    rw [heq]; exact ht0
  -- Define `ψ` as the projection of `f` onto the `g`-eigenspace
  let ψ : SpinConfig Λ → ℝ := fun s =>
    ∑ i : Fin M, if S.E i = g then c i * φ i s else 0
  have hψ_ne0 : ψ ≠ 0 := by
    intro h0
    have hzero : (∑ s : SpinConfig Λ, π s * φ ig s * ψ s) = 0 := by simp [h0]
    have hval : (∑ s : SpinConfig Λ, π s * φ ig s * ψ s) = c ig := by
      dsimp [ψ]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ i : Fin M,
          (∑ s : SpinConfig Λ, π s * φ ig s * (if S.E i = g then c i * φ i s else 0)) =
          if S.E i = g then c i * (if ig = i then 1 else 0) else 0 := by
        intro i
        by_cases hEi : S.E i = g
        · simp only [hEi, ite_true]
          rw [← hφ_orth ig i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
        · simp [hEi]
      simp_rw [hterm]
      have hsel : ∀ i : Fin M,
          (if S.E i = g then c i * (if ig = i then (1 : ℝ) else 0) else 0) =
          if i = ig then c ig else 0 := by
        intro i
        by_cases hi : i = ig
        · subst hi; simp [hEg]
        · have : ig ≠ i := Ne.symm hi
          simp [hi, this]
      simp_rw [hsel]
      simp
    exact hcig (hval.symm.trans hzero)
  have hψ_centered : (∑ s : SpinConfig Λ, π s * ψ s) = 0 := by
    dsimp [ψ]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hEi : S.E i = g
    · simp only [hEi, ite_true]
      have hi0 : i ≠ ⟨0, hM⟩ := by
        intro heq; subst heq
        linarith [S.vacuum]
      have horth := hφ_orth i ⟨0, hM⟩
      rw [hφ0, ite_eq_right_iff.mpr (fun h => absurd h hi0)] at horth
      have hfac : (∑ s : SpinConfig Λ, π s * (c i * φ i s)) = c i * ∑ s : SpinConfig Λ, π s * φ i s * 1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [hfac, horth, mul_zero]
    · simp [hEi]
  have hψ_eig : ∀ s : SpinConfig Λ, (∑ s' : SpinConfig Λ, P s s' * ψ s') = Real.exp (-g / (R : ℝ)) * ψ s := by
    intro s
    dsimp [ψ]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hEi : S.E i = g
    · simp only [hEi, ite_true]
      have hfac : (∑ s' : SpinConfig Λ, P s s' * (c i * φ i s')) = c i * ∑ s' : SpinConfig Λ, P s s' * φ i s' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ => by ring
      rw [hfac, hPφ i s]
      dsimp [μ]; rw [hEi]; ring
    · simp [hEi]
  -- `ψ` is `Monotone` as the pointwise limit of `μ_g^{-n} (P^n f)`
  have hψ_mono : Monotone ψ := by
    have hP_pow_mono : ∀ (n : ℕ), Monotone (fun s => ∑ s', (P ^ n) s s' * f s') := by
      intro n
      induction n with
      | zero =>
        simpa [Matrix.one_apply] using hf_mono
      | succ k ih =>
        have hstep : (fun s => ∑ s', (P ^ (k + 1)) s s' * f s') =
            (fun s => ∑ u, P s u * (∑ s', (P ^ k) u s' * f s')) := by
          funext s
          rw [pow_succ']
          simp_rw [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ => by ring
        rw [hstep]
        exact markovKernel_preserves_monotone w1 w2 R hR β h hβ S lam ξ hC _ ih
    let μg : ℝ := Real.exp (-g / (R : ℝ))
    have hμg_pos : 0 < μg := Real.exp_pos _
    have hlim_ψ : ∀ s : SpinConfig Λ,
        Filter.Tendsto (fun n : ℕ => μg⁻¹ ^ n * (∑ s', (P ^ n) s s' * f s')) Filter.atTop (nhds (ψ s)) := by
      intro s
      have hrew : ∀ n : ℕ, μg⁻¹ ^ n * (∑ s', (P ^ n) s s' * f s') =
          ∑ i : Fin M, (μ i / μg) ^ n * c i * φ i s := by
        intro n
        have hPf : (∑ s', (P ^ n) s s' * f s') = ∑ i : Fin M, c i * ((μ i) ^ n * φ i s) := by
          conv_lhs =>
            arg 2; ext s'; rw [hφ_expand f s']
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hfac : (∑ s', (P ^ n) s s' * (c i * φ i s')) = c i * ∑ s', (P ^ n) s s' * φ i s' := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ => by ring
          rw [hfac, hP_pow_φ n i s]
        rw [hPf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_eq_mul_inv, mul_pow]; ring
      simp_rw [hrew]
      dsimp [ψ]
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      by_cases hi0 : i = ⟨0, hM⟩
      · subst hi0
        have hne : S.E ⟨0, hM⟩ ≠ g := by rw [S.vacuum]; exact hg_pos.ne
        simp only [hne, ite_false, hc0, mul_zero, zero_mul]
        exact tendsto_const_nhds
      · by_cases hEi : S.E i = g
        · simp only [hEi, ite_true]
          have hμeq : μ i = μg := by dsimp [μ, μg]; rw [hEi]
          simp only [hμeq, div_self hμg_pos.ne', one_pow, one_mul]
          exact tendsto_const_nhds
        · simp only [hEi, ite_false]
          have hgt : g < S.E i := lt_of_le_of_ne (hg_le i hi0) (Ne.symm hEi)
          have hlt1 : μ i / μg < 1 := by
            rw [div_lt_one hμg_pos]
            dsimp [μ, μg]
            exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hRpos)
          have hnn : 0 ≤ μ i / μg := div_nonneg (Real.exp_pos _).le hμg_pos.le
          simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1).mul_const (c i)).mul_const (φ i s)
    intro s1 s2 hs
    exact le_of_tendsto_of_tendsto (hlim_ψ s1) (hlim_ψ s2)
      (Filter.Eventually.of_forall fun n =>
        mul_le_mul_of_nonneg_left (hP_pow_mono n hs) (pow_nonneg (inv_nonneg.mpr hμg_pos.le) n))
  have hEabs_pos : 0 < ∑ s : SpinConfig Λ, π s * |ψ s| := by
    have hex : ∃ s0 : SpinConfig Λ, ψ s0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ_ne0 (funext hall)
    obtain ⟨s0, hs0⟩ := hex
    exact Finset.sum_pos' (fun s _ => mul_nonneg (hπ_pos s).le (abs_nonneg _))
      ⟨s0, Finset.mem_univ _, mul_pos (hπ_pos s0) (abs_pos.mpr hs0)⟩
  have hP_pow_ψ : ∀ (n : ℕ) (s : SpinConfig Λ),
      (∑ s' : SpinConfig Λ, (P ^ n) s s' * ψ s') = (Real.exp (-g / (R : ℝ))) ^ n * ψ s := by
    intro n
    induction n with
    | zero => intro s; simp [Matrix.one_apply]
    | succ k ih =>
      intro s
      rw [pow_succ']
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ u : SpinConfig Λ,
          (∑ s' : SpinConfig Λ, P s u * (P ^ k) u s' * ψ s') =
          P s u * ((Real.exp (-g / (R : ℝ))) ^ k * ψ u) := by
        intro u; rw [← ih u, Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ => by ring
      simp_rw [hinner]
      have hfac : (∑ u : SpinConfig Λ, P s u * ((Real.exp (-g / (R : ℝ))) ^ k * ψ u)) =
          (Real.exp (-g / (R : ℝ))) ^ k * (∑ u : SpinConfig Λ, P s u * ψ u) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      rw [hfac, hψ_eig s, pow_succ']; ring
  refine ⟨ψ, hψ_mono, hψ_ne0, hψ_centered, hψ_eig, hEabs_pos, fun l => ?_⟩
  have hpt : ∀ s : SpinConfig Λ,
      (∑ s' : SpinConfig Λ, π s * (P ^ (R * l)) s s' * realSgn (ψ s) * ψ s') =
      Real.exp (-g * (l : ℝ)) * (π s * |ψ s|) := by
    intro s
    have hfac : (∑ s' : SpinConfig Λ, π s * (P ^ (R * l)) s s' * realSgn (ψ s) * ψ s') =
        π s * realSgn (ψ s) * (∑ s' : SpinConfig Λ, (P ^ (R * l)) s s' * ψ s') := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ => by ring
    rw [hfac, hP_pow_ψ (R * l) s, ← Real.exp_nat_mul]
    have harg : ((R * l : ℕ) : ℝ) * (-g / (R : ℝ)) = -g * (l : ℝ) := by
      push_cast; field_simp [hRpos.ne']
    have hsgn : realSgn (ψ s) * ψ s = |ψ s| := by
      unfold realSgn
      rcases lt_trichotomy (ψ s) 0 with hneg | h0 | hpos
      · have hnot : ¬ (0 < ψ s) := not_lt.mpr hneg.le
        simp only [hnot, hneg, ↓reduceIte, abs_of_neg hneg]; ring
      · rw [h0]; simp
      · simp only [hpos, ↓reduceIte, abs_of_pos hpos]; ring
    rw [harg]
    calc π s * realSgn (ψ s) * (Real.exp (-g * (l : ℝ)) * ψ s)
        = Real.exp (-g * (l : ℝ)) * (π s * (realSgn (ψ s) * ψ s)) := by ring
      _ = Real.exp (-g * (l : ℝ)) * (π s * |ψ s|) := by rw [hsgn]
  change (∑ s : SpinConfig Λ, ∑ s' : SpinConfig Λ, π s * (P ^ (R * l)) s s' * realSgn (ψ s) * ψ s') =
    Real.exp (-g * (l : ℝ)) * (∑ s : SpinConfig Λ, π s * |ψ s|)
  simp_rw [hpt, ← Finset.mul_sum]

end IsingStableParticles.Proofs
