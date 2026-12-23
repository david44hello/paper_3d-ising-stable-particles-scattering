-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.BulkExterior
public import IsingStableParticles.Proofs.TorusTransfer
public import IsingStableParticles.Proofs.TorusCounting
public import IsingStableParticles.Proofs.SpectralScattering
public import IsingStableParticles.Proofs.Wave3Unification
public import IsingStableParticles.Proofs.Wave4BulkAndKL
public import IsingStableParticles.Proofs.Wave4ScatteringAndOS

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators Matrix
open Filter Topology

/-! ### #89: Concrete 3D Ising Torus Transfer Reflection Positivity & Semigroup -/

/-- Completeness of orthonormal columns `v : Fin M → α → ℝ` with `card α = M`: `U * Uᵀ = 1`. -/
private lemma ortho_cols_mul_transpose_w5 {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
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

/-- Section 2.3 & 4.1 (`#89`): Concrete 3D Ising torus Markov kernel reflection positivity,
reversibility, discrete OS Cauchy–Schwarz/contraction, and exact spectral-gap equivalence.
For every concrete spatial torus `(w1, w2, R)` (`w1, w2 ≥ 1`, `R ≥ 3`, `β > 0`, `h : ℝ`):
1. Existence of a concrete Perron–Frobenius spectral decomposition `IsConcreteTorusSpectrum`.
2. For every `IsConcreteTorusSpectrum w1 w2 R β h S lam ξ`, letting
 `P = markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ`,
 `π = stationaryLawOfPerron ξ`, `B_π(f, g) = ∑_s π(s) f(s) g(s)`, and `E_π(f) = ∑_s π(s) f(s)`:
 - Stationary probability law `π > 0`, `∑ π = 1`, Markov stochasticity `(P^n) s s' ≥ 0`,
 `∑_{s'} (P^n) s s' = 1`, and invariance `E_π (P^n f) = E_π f`;
 - Exact detailed balance `π(s) (P^n)(s, s') = π(s') (P^n)(s', s)` and `B_π`-self-adjointness
 `B_π (P^n f) g = B_π f (P^n g)` for every `n : ℕ`;
 - Strict concrete reflection positivity `0 ≤ B_π f (P^n f)` for EVERY `n : ℕ` (including odd
 steps `n = 1, 3, ...`), and `0 < B_π f (P^n f)` whenever `f ≠ 0`;
 - Discrete OS Cauchy–Schwarz `(B_π f (P^n f))² ≤ B_π f f · B_π f (P^{2n} f)`, monotone decay
 `B_π f (P^{n+1} f) ≤ B_π f (P^n f)`, and `L²(π)` semigroup contraction;
 - Exact centered covariance identity, exact spectral-gap equivalence
 `S.HasGapAtLeast γ ↔ ∀ f, E_π f = 0 → ∀ n : ℕ, B_π f (P^{R n} f) ≤ e^{-γ n} B_π f f`,
 and `L²(π)` variance exponential convergence `Var_π(P^{R n} f) ≤ e^{-2 γ n} Var_π(f)`. -/
theorem torus_transfer_concrete_reflection_positivity_and_semigroup_proof
    (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R)
    (β h : ℝ) (hβ : 0 < β) :
    letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    (∃ (S : TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 R))) Fintype.card_pos)
       (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
       IsConcreteTorusSpectrum w1 w2 R β h S lam ξ) ∧
    (∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ)
       (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
       IsConcreteTorusSpectrum w1 w2 R β h S lam ξ →
       let T := torusTransferMatrix w1 w2 R β h
       let P := markovKernelOfPerron T lam ξ
       let π := stationaryLawOfPerron ξ
       let B_π : (SpinConfig (TorusRow w1 w2 R) → ℝ) → (SpinConfig (TorusRow w1 w2 R) → ℝ) → ℝ :=
         fun f g => ∑ s, π s * f s * g s
       let E_π : (SpinConfig (TorusRow w1 w2 R) → ℝ) → ℝ :=
         fun f => ∑ s, π s * f s
       ((∀ s, 0 < π s) ∧ (∑ s, π s) = 1 ∧
        (∀ n s s', 0 ≤ (P ^ n) s s') ∧
        (∀ n s, (∑ s', (P ^ n) s s') = 1) ∧
        (∀ n f, E_π (Matrix.mulVec (P ^ n) f) = E_π f)) ∧
       ((∀ n s s', π s * (P ^ n) s s' = π s' * (P ^ n) s' s) ∧
        (∀ n f g, B_π (Matrix.mulVec (P ^ n) f) g = B_π f (Matrix.mulVec (P ^ n) g))) ∧
       ((∀ n f, 0 ≤ B_π f (Matrix.mulVec (P ^ n) f)) ∧
        (∀ n f, f ≠ 0 → 0 < B_π f (Matrix.mulVec (P ^ n) f))) ∧
       ((∀ n f, (B_π f (Matrix.mulVec (P ^ n) f)) ^ 2 ≤
          B_π f f * B_π f (Matrix.mulVec (P ^ (2 * n)) f)) ∧
        (∀ n f, B_π f (Matrix.mulVec (P ^ (n + 1)) f) ≤ B_π f (Matrix.mulVec (P ^ n) f)) ∧
        (∀ n f, B_π f (Matrix.mulVec (P ^ n) f) ≤ B_π f f ∧
          B_π (Matrix.mulVec (P ^ n) f) (Matrix.mulVec (P ^ n) f) ≤ B_π f f)) ∧
       ((∀ n f, B_π (fun s => f s - E_π f) (Matrix.mulVec (P ^ n) (fun s => f s - E_π f)) =
          B_π f (Matrix.mulVec (P ^ n) f) - (E_π f) ^ 2) ∧
        (∀ γ : ℝ, S.HasGapAtLeast γ ↔
          ∀ f, E_π f = 0 → ∀ n : ℕ,
            B_π f (Matrix.mulVec (P ^ (R * n)) f) ≤ Real.exp (-γ * (n : ℝ)) * B_π f f) ∧
        (∀ γ : ℝ, S.HasGapAtLeast γ → ∀ f (n : ℕ),
          B_π (fun s => Matrix.mulVec (P ^ (R * n)) f s - E_π f)
              (fun s => Matrix.mulVec (P ^ (R * n)) f s - E_π f) ≤
            Real.exp (-2 * γ * (n : ℝ)) * B_π (fun s => f s - E_π f) (fun s => f s - E_π f)))) := by
  let _ : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
  let _ : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
  have hPF := torus_transfer_posDef_and_perron_frobenius_proof w1 w2 1 R hw1 hw2 le_rfl hR β h hβ
  have hT_symm : (torusTransferMatrix w1 w2 R β h)ᵀ = torusTransferMatrix w1 w2 R β h := hPF.1.1
  refine ⟨hPF.2.1, ?_⟩
  intro M hM S lam ξ hC
  let Λ := TorusRow w1 w2 R
  let T := torusTransferMatrix w1 w2 R β h
  let P := markovKernelOfPerron T lam ξ
  let π := stationaryLawOfPerron ξ
  let B_π : (SpinConfig Λ → ℝ) → (SpinConfig Λ → ℝ) → ℝ := fun f g => ∑ s, π s * f s * g s
  let E_π : (SpinConfig Λ → ℝ) → ℝ := fun f => ∑ s, π s * f s
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  obtain ⟨v, hv0, hv_orth, hv_eig⟩ := hC.exists_eigenbasis
  -- Spectral diagonalization `T ^ n = U * D ^ n * Uᵀ`
  let U : Matrix (SpinConfig Λ) (Fin M) ℝ := Matrix.of (fun s i => v i s)
  have hUtU : Uᵀ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, U, Matrix.of_apply]
    exact hv_orth i j
  have hUUt : U * Uᵀ = 1 := ortho_cols_mul_transpose_w5 hC.dim_eq.symm v hv_orth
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
  have hTN_eq : ∀ n : ℕ, T ^ n = U * (D ^ n) * Uᵀ := by
    intro n
    induction n with
    | zero => simp [hUUt]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hT_eq]
      calc (U * D ^ k * Uᵀ) * (U * D * Uᵀ)
          = U * D ^ k * (Uᵀ * U) * (D * Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = U * D ^ k * (1 : Matrix (Fin M) (Fin M) ℝ) * (D * Uᵀ) := by rw [hUtU]
        _ = U * (D ^ k * D) * Uᵀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  -- Similarity `P ^ n = (lam⁻¹ ^ n) • (Dξinv * T ^ n * Dξ)`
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
  have hPN_eq : ∀ n : ℕ, P ^ n = (lam⁻¹ ^ n) • (Dξinv * (T ^ n) * Dξ) := by
    intro n
    induction n with
    | zero => simp [hDinv_mul]
    | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, ih, hP_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      calc Dξinv * T ^ k * Dξ * (Dξinv * T * Dξ)
          = Dξinv * T ^ k * (Dξ * Dξinv) * T * Dξ := by simp only [Matrix.mul_assoc]
        _ = Dξinv * T ^ k * 1 * T * Dξ := by rw [hD_mul_inv]
        _ = Dξinv * (T ^ k * T) * Dξ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  -- Entrywise spectral expansion of `π s * (P ^ n) s s'`
  have hπ_PN_entry : ∀ (n : ℕ) (s s' : SpinConfig Λ),
      π s * (P ^ n) s s' =
        ∑ i : Fin M, Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * (ξ s * v i s) * (ξ s' * v i s') := by
    intro n s s'
    have hDN : D ^ n = Matrix.diagonal (fun i => (lam * Real.exp (-S.E i / (R : ℝ))) ^ n) := by
      dsimp [D]; exact Matrix.diagonal_pow _ n
    have hTN_entry : (T ^ n) s s' =
        ∑ i : Fin M, v i s * (lam * Real.exp (-S.E i / (R : ℝ))) ^ n * v i s' := by
      rw [hTN_eq n, hDN, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal]
      simp only [Matrix.transpose_apply, U, Matrix.of_apply]
    have hPN_entry : (P ^ n) s s' = lam⁻¹ ^ n * ((ξ s)⁻¹ * (T ^ n) s s' * ξ s') := by
      rw [hPN_eq n]
      simp only [Matrix.smul_apply, smul_eq_mul, Dξinv, Dξ, Matrix.diagonal_mul,
        Matrix.mul_diagonal]
    rw [hPN_entry, hTN_entry]
    dsimp [π, stationaryLawOfPerron]
    have hξs : ξ s ≠ 0 := (hC.ξ_pos s).ne'
    have hpref : (ξ s) ^ 2 * (lam⁻¹ ^ n * ((ξ s)⁻¹ *
        (∑ i : Fin M, v i s * (lam * Real.exp (-S.E i / (R : ℝ))) ^ n * v i s') * ξ s')) =
        ∑ i : Fin M, lam⁻¹ ^ n * (lam * Real.exp (-S.E i / (R : ℝ))) ^ n *
          (ξ s * v i s) * (ξ s' * v i s') := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [hξs]
    rw [hpref]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hexp : lam⁻¹ ^ n * (lam * Real.exp (-S.E i / (R : ℝ))) ^ n =
        Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hC.lam_pos.ne', one_pow, one_mul,
        ← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
  -- Exact spectral formula for `B_π f ((P ^ n) *ᵥ g)`
  let c : Fin M → (SpinConfig Λ → ℝ) → ℝ := fun i f => ∑ s, ξ s * v i s * f s
  have hc0 : ∀ f, c ⟨0, hM⟩ f = E_π f := by
    intro f
    dsimp [c, E_π, π, stationaryLawOfPerron]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hv0]; ring
  have hB_spec : ∀ (n : ℕ) (f g : SpinConfig Λ → ℝ),
      B_π f (Matrix.mulVec (P ^ n) g) =
        ∑ i : Fin M, Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * c i f * c i g := by
    intro n f g
    calc B_π f (Matrix.mulVec (P ^ n) g)
        = ∑ s, π s * f s * (∑ s', (P ^ n) s s' * g s') := by
          dsimp [B_π, Matrix.mulVec, dotProduct]
      _ = ∑ s, ∑ s', (π s * (P ^ n) s s') * f s * g s' := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ => by ring
      _ = ∑ s, ∑ s',
            (∑ i : Fin M, Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * (ξ s * v i s) * (ξ s' * v i s')) *
              f s * g s' := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by
            rw [hπ_PN_entry n s s']
      _ = ∑ s, ∑ s', ∑ i : Fin M,
            Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * ((ξ s * v i s * f s) * (ξ s' * v i s' * g s')) := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin M, ∑ s, ∑ s',
            Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * ((ξ s * v i s * f s) * (ξ s' * v i s' * g s')) := by
          trans (∑ s, ∑ i : Fin M, ∑ s',
            Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * ((ξ s * v i s * f s) * (ξ s' * v i s' * g s')))
          · exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ i : Fin M, Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * c i f * c i g := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [c]
          calc ∑ s, ∑ s', Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) *
                  ((ξ s * v i s * f s) * (ξ s' * v i s' * g s'))
              = ∑ s, (Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * (ξ s * v i s * f s)) *
                  (∑ s', ξ s' * v i s' * g s') := by
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun s' _ => by ring
            _ = (∑ s, Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * (ξ s * v i s * f s)) *
                  (∑ s', ξ s' * v i s' * g s') := (Finset.sum_mul _ _ _).symm
            _ = Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * (∑ s, ξ s * v i s * f s) *
                  (∑ s', ξ s' * v i s' * g s') := by rw [← Finset.mul_sum]
  have hB_parseval : ∀ f g, B_π f g = ∑ i : Fin M, c i f * c i g := by
    intro f g
    have h0 := hB_spec 0 f g
    simp only [pow_zero, Matrix.one_mulVec, Nat.cast_zero, neg_zero, zero_mul, zero_div,
      Real.exp_zero, one_mul] at h0
    exact h0
  -- (1) Stationary probability law, nonnegativity, row sums, and invariance
  have hπ_pos : ∀ s, 0 < π s := fun s => sq_pos_of_pos (hC.ξ_pos s)
  have hπ_sum : (∑ s, π s) = 1 := by
    have h00 := hv_orth ⟨0, hM⟩ ⟨0, hM⟩
    simp only [↓reduceIte, hv0] at h00
    dsimp [π, stationaryLawOfPerron]
    simpa [sq] using h00
  have hP_nonneg_one : ∀ s s', 0 ≤ P s s' := by
    intro s s'
    dsimp [P, markovKernelOfPerron, T, torusTransferMatrix]
    have h1 := hC.ξ_pos s'
    have h2 := hC.ξ_pos s
    have h3 := hC.lam_pos
    have h4 : 0 < Real.exp ((1 / 2 : ℝ) * torusRowPotential w1 w2 R β h s +
        β * (∑ i : Λ, spinVal (s i) * spinVal (s' i)) +
        (1 / 2 : ℝ) * torusRowPotential w1 w2 R β h s') := Real.exp_pos _
    positivity
  have hPN_nonneg : ∀ n s s', 0 ≤ (P ^ n) s s' := by
    intro n
    induction n with
    | zero =>
      intro s s'
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro s s'
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun u _ => mul_nonneg (ih s u) (hP_nonneg_one u s')
  have hP_row_one : ∀ s, (∑ s', P s s') = 1 := by
    intro s
    have heig0 := congrFun (hv_eig ⟨0, hM⟩) s
    rw [hv0, S.vacuum] at heig0
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one, Pi.smul_apply, smul_eq_mul] at heig0
    dsimp [P, markovKernelOfPerron]
    have hsum : (∑ s', ξ s' * T s s' / (lam * ξ s)) = (∑ s', T s s' * ξ s') / (lam * ξ s) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s' _ => by ring
    rw [hsum]
    have hdot : (∑ s', T s s' * ξ s') = lam * ξ s := by
      simpa [Matrix.mulVec, dotProduct, T] using heig0
    rw [hdot, div_self (mul_pos hC.lam_pos (hC.ξ_pos s)).ne']
  have hPN_row_one : ∀ n s, (∑ s', (P ^ n) s s') = 1 := by
    intro n
    induction n with
    | zero =>
      intro s
      simp [pow_zero, Matrix.one_apply]
    | succ k ih =>
      intro s
      rw [pow_succ]
      calc ∑ s', (P ^ k * P) s s'
          = ∑ s', ∑ u, (P ^ k) s u * P u s' :=
            Finset.sum_congr rfl fun s' _ => Matrix.mul_apply
        _ = ∑ u, ∑ s', (P ^ k) s u * P u s' := Finset.sum_comm
        _ = ∑ u, (P ^ k) s u * (∑ s', P u s') := by
            refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ u, (P ^ k) s u := by
            refine Finset.sum_congr rfl fun u _ => by rw [hP_row_one u, mul_one]
        _ = 1 := ih s
  -- (2) Detailed balance & `B_π`-self-adjointness
  have hDB : ∀ n s s', π s * (P ^ n) s s' = π s' * (P ^ n) s' s := by
    intro n s s'
    rw [hπ_PN_entry n s s', hπ_PN_entry n s' s]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hB_selfAdj : ∀ n f g, B_π (Matrix.mulVec (P ^ n) f) g = B_π f (Matrix.mulVec (P ^ n) g) := by
    intro n f g
    calc B_π (Matrix.mulVec (P ^ n) f) g
        = ∑ s, π s * (∑ s', (P ^ n) s s' * f s') * g s := by
          dsimp [B_π, Matrix.mulVec, dotProduct]
      _ = ∑ s, ∑ s', (π s * (P ^ n) s s') * f s' * g s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s' _ => by ring
      _ = ∑ s', ∑ s, (π s * (P ^ n) s s') * f s' * g s := Finset.sum_comm
      _ = ∑ s', ∑ s, (π s' * (P ^ n) s' s) * f s' * g s := by
          refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => by
            rw [hDB n s s']
      _ = ∑ s', π s' * f s' * (∑ s, (P ^ n) s' s * g s) := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = B_π f (Matrix.mulVec (P ^ n) g) := by
          dsimp [B_π, Matrix.mulVec, dotProduct]
  have hE_inv : ∀ n f, E_π (Matrix.mulVec (P ^ n) f) = E_π f := by
    intro n f
    have h1 : E_π (Matrix.mulVec (P ^ n) f) = B_π (Matrix.mulVec (P ^ n) f) (fun _ => 1) := by
      dsimp [E_π, B_π]; exact Finset.sum_congr rfl fun s _ => by ring
    have h2 : Matrix.mulVec (P ^ n) (fun _ => 1) = (fun _ => 1) := by
      funext s; simpa [Matrix.mulVec, dotProduct] using hPN_row_one n s
    rw [h1, hB_selfAdj n f (fun _ => 1), h2]
    dsimp [E_π, B_π]; exact Finset.sum_congr rfl fun s _ => by ring
  -- (3) Strict concrete reflection positivity for EVERY `n : ℕ`
  have hRP_nonneg : ∀ n f, 0 ≤ B_π f (Matrix.mulVec (P ^ n) f) := by
    intro n f
    rw [hB_spec n f f]
    exact Finset.sum_nonneg fun i _ => by
      have hsq : 0 ≤ (c i f) ^ 2 := sq_nonneg _
      have hexp : 0 < Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) := Real.exp_pos _
      nlinarith
  have hRP_pos : ∀ n f, f ≠ 0 → 0 < B_π f (Matrix.mulVec (P ^ n) f) := by
    intro n f hf
    have hex : ∃ s0, f s0 ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hf (funext hnone)
    obtain ⟨s0, hs0⟩ := hex
    have hB0_pos : 0 < B_π f f := by
      dsimp [B_π]
      refine Finset.sum_pos' (fun s _ => by
        have hπs := (hπ_pos s).le; have hsq : 0 ≤ f s ^ 2 := sq_nonneg _; nlinarith)
        ⟨s0, Finset.mem_univ s0, by
          have hπ0 := hπ_pos s0; have hsq : 0 < f s0 ^ 2 := sq_pos_of_ne_zero hs0; nlinarith⟩
    rw [hB_parseval f f] at hB0_pos
    have hex_i : ∃ i0 : Fin M, c i0 f ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hzero : (∑ i : Fin M, c i f * c i f) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hnone i, mul_zero]
      linarith
    obtain ⟨i0, hi0⟩ := hex_i
    rw [hB_spec n f f]
    refine Finset.sum_pos' (fun i _ => by
      have hexp := (Real.exp_pos (-(n : ℝ) * S.E i / (R : ℝ))).le
      have hsq : 0 ≤ c i f ^ 2 := sq_nonneg _
      nlinarith)
      ⟨i0, Finset.mem_univ i0, by
        have hexp := Real.exp_pos (-(n : ℝ) * S.E i0 / (R : ℝ))
        have hsq : 0 < c i0 f ^ 2 := sq_pos_of_ne_zero hi0
        nlinarith⟩
  -- (4) Discrete OS Cauchy–Schwarz, monotone decay, and `L²(π)` contraction
  have hE_nonneg : ∀ i : Fin M, 0 ≤ S.E i := by
    intro i
    by_cases hi : i = ⟨0, hM⟩
    · rw [hi, S.vacuum]
    · exact (S.pos_excited i hi).le
  have hOS_cs : ∀ n f, (B_π f (Matrix.mulVec (P ^ n) f)) ^ 2 ≤
      B_π f f * B_π f (Matrix.mulVec (P ^ (2 * n)) f) := by
    intro n f
    rw [hB_spec n f f, hB_parseval f f, hB_spec (2 * n) f f]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin M => c i f)
      (fun i : Fin M => Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * c i f)
    have hL : (∑ i : Fin M, Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * c i f * c i f) =
        ∑ i : Fin M, c i f * (Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * c i f) :=
      Finset.sum_congr rfl fun i _ => by ring
    have hR1 : (∑ i : Fin M, c i f * c i f) = ∑ i : Fin M, (c i f) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    have hR2 : (∑ i : Fin M, Real.exp (-((2 * n : ℕ) : ℝ) * S.E i / (R : ℝ)) * c i f * c i f) =
        ∑ i : Fin M, (Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) * c i f) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      have harg : -((2 * n : ℕ) : ℝ) * S.E i / (R : ℝ) =
          (2 : ℕ) * (-(n : ℝ) * S.E i / (R : ℝ)) := by
        push_cast; ring
      rw [harg]; ring
    rw [hL, hR1, hR2]
    exact hcs
  have hMono : ∀ n f, B_π f (Matrix.mulVec (P ^ (n + 1)) f) ≤ B_π f (Matrix.mulVec (P ^ n) f) := by
    intro n f
    rw [hB_spec (n + 1) f f, hB_spec n f f]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : Real.exp (-((n + 1 : ℕ) : ℝ) * S.E i / (R : ℝ)) ≤
        Real.exp (-(n : ℝ) * S.E i / (R : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hEi := hE_nonneg i
      have hdiff : -((n + 1 : ℕ) : ℝ) * S.E i ≤ -(n : ℝ) * S.E i := by push_cast; linarith
      exact div_le_div_of_nonneg_right hdiff hRpos.le
    have hsq : 0 ≤ c i f ^ 2 := sq_nonneg _
    nlinarith
  have hContr : ∀ n f, B_π f (Matrix.mulVec (P ^ n) f) ≤ B_π f f ∧
      B_π (Matrix.mulVec (P ^ n) f) (Matrix.mulVec (P ^ n) f) ≤ B_π f f := by
    intro n f
    have hle1 : ∀ m : ℕ, B_π f (Matrix.mulVec (P ^ m) f) ≤ B_π f f := by
      intro m
      rw [hB_spec m f f, hB_parseval f f]
      refine Finset.sum_le_sum fun i _ => ?_
      have hexp : Real.exp (-(m : ℝ) * S.E i / (R : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hEi := hE_nonneg i
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hRpos.le
      have hsq : 0 ≤ c i f ^ 2 := sq_nonneg _
      nlinarith
    refine ⟨hle1 n, ?_⟩
    rw [hB_selfAdj n f (Matrix.mulVec (P ^ n) f), Matrix.mulVec_mulVec, ← pow_add, ← two_mul]
    exact hle1 (2 * n)
  -- (5) Centered covariance identity, exact spectral-gap equivalence, & L² variance decay
  have hCentCov : ∀ n f,
      B_π (fun s => f s - E_π f) (Matrix.mulVec (P ^ n) (fun s => f s - E_π f)) =
        B_π f (Matrix.mulVec (P ^ n) f) - (E_π f) ^ 2 := by
    intro n f
    have hPsub : Matrix.mulVec (P ^ n) (fun s => f s - E_π f) =
        fun s => Matrix.mulVec (P ^ n) f s - E_π f := by
      funext s
      simp only [Matrix.mulVec, dotProduct]
      calc ∑ s', (P ^ n) s s' * (f s' - E_π f)
          = ∑ s', ((P ^ n) s s' * f s' - (P ^ n) s s' * E_π f) :=
            Finset.sum_congr rfl fun s' _ => mul_sub _ _ _
        _ = (∑ s', (P ^ n) s s' * f s') - (∑ s', (P ^ n) s s') * E_π f := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
        _ = (∑ s', (P ^ n) s s' * f s') - E_π f := by rw [hPN_row_one n s, one_mul]
    rw [hPsub]
    dsimp [B_π]
    calc ∑ s, π s * (f s - E_π f) * (Matrix.mulVec (P ^ n) f s - E_π f)
        = ∑ s, (π s * f s * Matrix.mulVec (P ^ n) f s -
            E_π f * (π s * Matrix.mulVec (P ^ n) f s) -
            E_π f * (π s * f s) + (E_π f) ^ 2 * π s) :=
          Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ s, π s * f s * Matrix.mulVec (P ^ n) f s) -
            E_π f * (∑ s, π s * Matrix.mulVec (P ^ n) f s) -
            E_π f * (∑ s, π s * f s) + (E_π f) ^ 2 * (∑ s, π s) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = (∑ s, π s * f s * Matrix.mulVec (P ^ n) f s) - (E_π f) ^ 2 := by
          have hinv := hE_inv n f
          dsimp [E_π] at hinv
          rw [hinv, hπ_sum]; ring
  have hGapIff : ∀ γ : ℝ, S.HasGapAtLeast γ ↔
      ∀ f, E_π f = 0 → ∀ n : ℕ,
        B_π f (Matrix.mulVec (P ^ (R * n)) f) ≤ Real.exp (-γ * (n : ℝ)) * B_π f f := by
    intro γ
    constructor
    · intro hgap f hf0 n
      rw [hB_spec (R * n) f f, hB_parseval f f, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i = ⟨0, hM⟩
      · have hc : c i f = 0 := by rw [hi, hc0 f, hf0]
        simp [hc]
      · have hEi : γ ≤ S.E i := hgap i hi
        have harg : -((R * n : ℕ) : ℝ) * S.E i / (R : ℝ) = -(n : ℝ) * S.E i := by
          push_cast; field_simp [hRpos.ne']
        rw [harg]
        have hexp : Real.exp (-(n : ℝ) * S.E i) ≤ Real.exp (-γ * (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        have hsq : 0 ≤ c i f ^ 2 := sq_nonneg _
        nlinarith
    · intro hdec i hi
      let fi : SpinConfig Λ → ℝ := fun s => v i s / ξ s
      have hc_fi : ∀ j : Fin M, c j fi = if j = i then 1 else 0 := by
        intro j
        dsimp [c, fi]
        have heq : (∑ s, ξ s * v j s * (v i s / ξ s)) = ∑ s, v j s * v i s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          field_simp [(hC.ξ_pos s).ne']
        rw [heq, hv_orth j i]
      have hE_fi : E_π fi = 0 := by
        rw [← hc0 fi, hc_fi ⟨0, hM⟩]
        simp [Ne.symm hi]
      have hB_fi : B_π fi fi = 1 := by
        rw [hB_parseval fi fi]
        simp [hc_fi]
      have hPR_fi : B_π fi (Matrix.mulVec (P ^ (R * 1)) fi) = Real.exp (-S.E i) := by
        rw [hB_spec (R * 1) fi fi]
        simp only [hc_fi, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        congr 1
        field_simp [hRpos.ne']
      have hbound := hdec fi hE_fi 1
      rw [hPR_fi, hB_fi, Nat.cast_one, mul_one, mul_one] at hbound
      have hle := Real.exp_le_exp.mp hbound
      linarith
  have hVarDec : ∀ γ : ℝ, S.HasGapAtLeast γ → ∀ f (n : ℕ),
      B_π (fun s => Matrix.mulVec (P ^ (R * n)) f s - E_π f)
          (fun s => Matrix.mulVec (P ^ (R * n)) f s - E_π f) ≤
        Real.exp (-2 * γ * (n : ℝ)) * B_π (fun s => f s - E_π f) (fun s => f s - E_π f) := by
    intro γ hgap f n
    let g : SpinConfig Λ → ℝ := fun s => f s - E_π f
    have hEg : E_π g = 0 := by
      dsimp [E_π, g]
      calc ∑ s, π s * (f s - E_π f)
          = (∑ s, π s * f s) - (∑ s, π s) * E_π f := by
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = 0 := by rw [hπ_sum, one_mul]; dsimp [E_π]; ring
    have hPg : Matrix.mulVec (P ^ (R * n)) g = fun s => Matrix.mulVec (P ^ (R * n)) f s - E_π f := by
      funext s
      simp only [Matrix.mulVec, dotProduct, g]
      calc ∑ s', (P ^ (R * n)) s s' * (f s' - E_π f)
          = (∑ s', (P ^ (R * n)) s s' * f s') - (∑ s', (P ^ (R * n)) s s') * E_π f := by
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = (∑ s', (P ^ (R * n)) s s' * f s') - E_π f := by
            rw [hPN_row_one (R * n) s, one_mul]
    rw [← hPg, hB_selfAdj (R * n) g (Matrix.mulVec (P ^ (R * n)) g), Matrix.mulVec_mulVec,
      ← pow_add, show R * n + R * n = R * (2 * n) by ring]
    have hdec := (hGapIff γ).mp hgap g hEg (2 * n)
    have harg : -γ * ((2 * n : ℕ) : ℝ) = -2 * γ * (n : ℝ) := by push_cast; ring
    rwa [harg] at hdec
  exact ⟨⟨hπ_pos, hπ_sum, hPN_nonneg, hPN_row_one, hE_inv⟩,
    ⟨hDB, hB_selfAdj⟩, ⟨hRP_nonneg, hRP_pos⟩, ⟨hOS_cs, hMono, hContr⟩,
    ⟨hCentCov, hGapIff, hVarDec⟩⟩

/-! ### #90: Sections 1–5 Unified Main Theorem Bridge -/

/-- Helper (reproducing `Wave4ScatteringAndOS.dense_gram_norm_tendsto` locally to keep prior files
untouched): pairwise Gram convergence along filter `l` yields norm convergence for finite `ℂ`-linear
combinations. -/
private lemma dense_gram_norm_tendsto_w5 {H F : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {m : ℕ} (c : Fin m → ℂ) (u : Fin m → ℝ → H) (v : Fin m → F) (l : Filter ℝ)
    (hgram : ∀ a b : Fin m, Filter.Tendsto (fun t => @inner ℂ H _ (u a t) (u b t)) l
      (nhds (@inner ℂ F _ (v a) (v b)))) :
    Filter.Tendsto (fun t => ‖∑ a : Fin m, c a • u a t‖) l (nhds ‖∑ a : Fin m, c a • v a‖) := by
  have hsq_u : ∀ t : ℝ, ‖∑ a : Fin m, c a • u a t‖ ^ 2 =
      (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ H _ (u a t) (u b t)).re := by
    intro t
    have h1 : ((‖∑ a : Fin m, c a • u a t‖ ^ 2 : ℝ) : ℂ) =
        @inner ℂ H _ (∑ a : Fin m, c a • u a t) (∑ b : Fin m, c b • u b t) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    rw [sum_inner] at h1
    have h2 : (∑ a : Fin m, @inner ℂ H _ (c a • u a t) (∑ b : Fin m, c b • u b t)) =
        ∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ H _ (u a t) (u b t) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_smul_left, inner_smul_right]; simp only [Complex.star_def]; ring
    rw [h2] at h1
    simpa only [Complex.ofReal_re] using congrArg Complex.re h1
  have hsq_v : ‖∑ a : Fin m, c a • v a‖ ^ 2 =
      (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ F _ (v a) (v b)).re := by
    have h1 : ((‖∑ a : Fin m, c a • v a‖ ^ 2 : ℝ) : ℂ) =
        @inner ℂ F _ (∑ a : Fin m, c a • v a) (∑ b : Fin m, c b • v b) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
    rw [sum_inner] at h1
    have h2 : (∑ a : Fin m, @inner ℂ F _ (c a • v a) (∑ b : Fin m, c b • v b)) =
        ∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ F _ (v a) (v b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_smul_left, inner_smul_right]; simp only [Complex.star_def]; ring
    rw [h2] at h1
    simpa only [Complex.ofReal_re] using congrArg Complex.re h1
  have hsum_lim : Filter.Tendsto
      (fun t => ∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ H _ (u a t) (u b t)) l
      (nhds (∑ a : Fin m, ∑ b : Fin m, star (c a) * c b * @inner ℂ F _ (v a) (v b))) :=
    tendsto_finsetSum Finset.univ fun a _ =>
      tendsto_finsetSum Finset.univ fun b _ =>
        (hgram a b).const_mul (star (c a) * c b)
  have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
  have hrt_lim := Real.continuous_sqrt.continuousAt.tendsto.comp hre_lim
  rw [← hsq_v, Real.sqrt_sq (norm_nonneg _)] at hrt_lim
  refine hrt_lim.congr fun t => ?_
  change Real.sqrt ((∑ a : Fin m, ∑ b : Fin m,
    star (c a) * c b * @inner ℂ H _ (u a t) (u b t)).re) = ‖∑ a : Fin m, c a • u a t‖
  rw [← hsq_u t, Real.sqrt_sq (norm_nonneg _)]

/-- Sections 1–5 conditional bridge (`#90`):
unites `BulkScalingSystem` (`bulk`), `ExteriorComparisonSystem` family (`E`), canonical
`torusBoxModel` local DLR + finite-box Eq. `(4.2)` inputs (`#64`), probability-realization
Schwinger linear-growth discharge (`#81`, also discharging `schwinger_perm_symm`), concrete
spectral-fiber / cylinder-sampling inputs, fixed-generator Cook limits (reusing `#79`'s
generator-Gram argument locally) + concrete weighted mass-shell measure (`#78`), and
Källén–Lehmann spin-covariance data (`spinMeasure_integrable_one`, also discharging
`spinMeasure_atom_ne_top`) to discharge 9 interface fields simultaneously (`markov_ratio_at_lw`,
`cylinder_patch_revelation_bayes`, `schwinger_holder_bound`, `schwinger_perm_symm`,
`spinMeasure_atom_ne_top`, `cook_norm_neg`, `cook_norm_pos`, `twoParticleMom_ac`,
`twoParticleMom_pos_open`), plus `0 < m` and both gap identifications (`h_gap_shells`,
`h_gap_scat`), assemble `TorusCountSystem`, `AllShellsSystem`, `HaagRuelleSystem`, and
`MainTheoremSystem`, and invoke **all 5 parts of Theorem 1.1 (`a`–`e`)** (including absolute
continuity of the two-particle invariant-mass pushforward), Theorem 4.1 (`torus_state_count`),
and `#77` exact residue & logarithmic mass-gap recovery in a single end-to-end theorem.
Physical realizations of the remaining interface premises remain hypotheses of this theorem. -/
theorem sec2_to_sec5_unified_main_theorem_from_exterior_and_bulk_proof
    {reg : Regime} {seq : RegimeSequence reg}
    {DenseSub FockSpace PhysSpace Poincare ι : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    -- Section 2: bulk scaling system + Schwinger linear-growth probability realization (`#81`)
    (bulk : BulkScalingSystem reg seq PhysSpace)
    (smulTest : ℝ → bulk.Test → bulk.Test)
    (schwartzSemi : bulk.Test → ℝ) (C_semi C_mean : ℝ)
    (hC_semi : 0 < C_semi) (hC_mean : 0 ≤ C_mean)
    (hsemi_nn : ∀ f, 0 ≤ schwartzSemi f)
    (hproxy_nn : ∀ f, 0 ≤ bulk.proxyKernelInt f)
    (hproxy_homog : ∀ (t : ℝ) (f : bulk.Test),
      bulk.proxyKernelInt (smulTest t f) = t ^ 2 * bulk.proxyKernelInt f)
    (hproxy_le : ∀ f, bulk.proxyKernelInt f ≤ C_semi ^ 2 * (schwartzSemi f) ^ 2)
    (hprob_real : ∀ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (_ : MeasureTheory.IsProbabilityMeasure μ) (field : bulk.Test → Ω → ℝ),
        (∀ f, |bulk.meanLaw X f| ≤ C_mean * schwartzSemi f) ∧
        (∀ f, MeasureTheory.AEStronglyMeasurable (fun ω => field f ω - bulk.meanLaw X f) μ) ∧
        (∀ (f : bulk.Test) (t : ℝ),
          MeasureTheory.Integrable (fun ω => Real.exp (t * (field f ω - bulk.meanLaw X f))) μ ∧
          (∫ ω, Real.exp (t * (field f ω - bulk.meanLaw X f)) ∂μ) ≤
            Real.exp (bulk.logLaplace_lim (smulTest t f))) ∧
        (∀ (j : ℕ) (fs : Fin j → bulk.Test),
          bulk.lawMom X j fs = ∫ ω, (∏ i : Fin j, field (fs i) ω) ∂μ))
    (IsOSReconstructionOf : ReconstructedWightmanData bulk.Test PhysSpace → bulk.LimitLaw → Prop)
    (IsGaussianWightman : ReconstructedWightmanData bulk.Test PhysSpace → Prop)
    (os_reconstruction : ∀ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
      (∃ C1 : ℝ, 0 < C1 ∧ ∀ (j : ℕ) (fs : Fin j → bulk.Test),
        |bulk.lawMom X j fs| ≤
          C1 ^ j * Real.sqrt (Nat.factorial j : ℝ) * ∏ i : Fin j, schwartzSemi (fs i)) →
      (∀ (j : ℕ) (σ : Equiv.Perm (Fin j)) (fs : Fin j → bulk.Test),
        bulk.lawMom X j (fs ∘ σ) = bulk.lawMom X j fs) →
      (∀ (g : bulk.Eucl) (j : ℕ) (fs : Fin j → bulk.Test),
        bulk.lawMom X j (fun i => bulk.act g (fs i)) = bulk.lawMom X j fs) →
      (∀ v : PhysSpace, bulk.isPosTime v → 0 ≤ bulk.pair 0 v v) →
      (∀ v : PhysSpace, bulk.centered v →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → bulk.pair t v v ≤ C * Real.exp (-bulk.decayRate * t)) →
      ∃ W : ReconstructedWightmanData bulk.Test PhysSpace, IsOSReconstructionOf W X)
    (gaussian_transfer : ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
      IsOSReconstructionOf W X → IsGaussianWightman W → ∀ f : bulk.Test, bulk.fourthCumulantLaw X f = 0)
    -- Section 3 & 4: `ExteriorComparisonSystem` family + concrete torus spectrum + DLR & Eq. (4.2) (`#64`)
    (E : ∀ ν : ℝ, 0 < ν → ν < bulk.spectralLowerEdge bulk.centered → ExteriorComparisonSystem reg seq)
    (hE_ν : ∀ ν (h1 : 0 < ν) (h2 : ν < bulk.spectralLowerEdge bulk.centered), (E ν h1 h2).ν = ν)
    (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
        (torusConfig_card_pos seq k w1 w2 hw1 hw2))
    (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
    (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ)
    (isConcrete : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
        (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2))
    (hlocal_dlr : ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < bulk.spectralLowerEdge bulk.centered),
      ∃ C_pat : ℝ, ∃ k_pat w_pat : ℕ, 0 < C_pat ∧
        ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → w_pat ≤ w →
          letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
          let l : ℕ := w / 4
          let d : ℝ := (l : ℝ) - 1
          ∃ (p : ℕ) (g_p : Fin p → (E ν hν0 hνm).Geom k d)
            (A_p : Fin p → Bool → Set ((E ν hν0 hνm).Ω k))
            (BIdx : Fin p → Type) (_ : ∀ j, Fintype (BIdx j)) (_ : ∀ j, Nonempty (BIdx j))
            (D_p : ∀ j, BIdx j → Set ((E ν hν0 hνm).Ω k)) (t0 : ℕ),
            (p : ℝ) ≤ C_pat * (w : ℝ) ^ 2 ∧
            (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
            (∀ j b, @MeasurableSet ((E ν hν0 hνm).Ω k)
                (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j))) (D_p j b) ∧
                0 < ((E ν hν0 hνm).prob k (D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b)).toReal) ∧
            ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t →
              letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
              let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k)
                (seq.β k) (seq.h k) (seq.β_pos k).le
              ∃ (U Int Bd : Fin p → Finset (TorusBox w w t (seq.R k))),
                (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
                Finset.univ.biUnion U = torusBoxRow0 w w t (seq.R k) ∧
                ∀ j : Fin p,
                  U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
                  Disjoint (Int j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  Disjoint (Bd j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  (∀ x ∈ Int j, ∀ y : TorusBox w w t (seq.R k), y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
                  ∀ (e : Bool) (b : SpinConfig (Bd j)),
                    ∃ idx : BIdx j,
                      Mbox.condExpect (Bd j) b
                        (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) =
                      ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j idx)).toReal /
                        ((E ν hν0 hνm).prob k (D_p j idx)).toReal)
    (C_box : ℝ) (hCbox : 0 < C_box) (w_thresh k_thresh : ℕ → ℕ)
    (hfinite_box_4_2 : ∀ K : ℕ, 1 ≤ K →
      ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        w_thresh K ≤ w → k_thresh K ≤ k →
        let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
        lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
        let ε := C_box * (w : ℝ) ^ 4 *
          Real.exp (-(bulk.spectralLowerEdge bulk.centered / 2) * (lw : ℝ) / 8)
        2 * ε ≤ 1 / 2 →
        0 < lw →
        ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → seq.R k * lw < t * seq.R k →
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
          let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          ∀ s : SpinConfig (TorusRow w1 w2 (seq.R k)),
            (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s ∧
                (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
              Mbox.prob σ) ≤
            Real.exp ε *
              ((∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                  (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s), Mbox.prob σ) *
               (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                  (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
                Mbox.prob σ)))
    -- Section 5.2: spectral fiber & cylinder-sampling approximation on `m` and `spec`
    (massSpec : Set ℝ) (multiplicity : ℝ → ℕ∞)
    (massSpec_ge_m : ∀ lam ∈ massSpec, bulk.spectralLowerEdge bulk.centered ≤ lam)
    (multiplicity_pos : ∀ lam ∈ massSpec, 0 < multiplicity lam)
    (m_is_lower_edge : ∀ ε : ℝ, 0 < ε →
      ∃ lam ∈ massSpec, lam < bulk.spectralLowerEdge bulk.centered + ε)
    (fiber : ∀ (b : ℝ), bulk.spectralLowerEdge bulk.centered ≤ b →
      b < 2 * bulk.spectralLowerEdge bulk.centered → SpectralFiberSystem)
    (fiber_m : ∀ b h1 h2, (fiber b h1 h2).m = bulk.spectralLowerEdge bulk.centered)
    (fiber_b : ∀ b h1 h2, (fiber b h1 h2).b = b)
    (fiber_spec : ∀ b h1 h2, (fiber b h1 h2).massSpec = massSpec)
    (fiber_mult : ∀ b h1 h2, (fiber b h1 h2).multiplicity = multiplicity)
    (cylinder_sampling_approx : ∀ (b : ℝ) (h1 : bulk.spectralLowerEdge bulk.centered ≤ b)
      (h2 : b < 2 * bulk.spectralLowerEdge bulk.centered),
      ∀ (y0 y a t ε : ℝ), b < y0 → y0 < y → y < 2 * bulk.spectralLowerEdge bulk.centered → 0 < a →
        b ^ 2 + 2 * a ^ 2 < y0 ^ 2 → 0 < t → 0 < ε →
        ∀ (n : ℕ), 1 ≤ n →
        ∀ (e : Fin n → (fiber b h1 h2).Fiber),
          (∀ lam p1 p2 : ℝ, bulk.spectralLowerEdge bulk.centered ≤ lam → lam ≤ b →
            |p1| ≤ a → |p2| ≤ a → Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0) →
          (∀ i j : Fin n, ∀ k1 k2 l1 l2 : ℤ,
            ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
              (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
                star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
                  spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) *
              (fiber b h1 h2).innerK (e i) (e j) =
            if (i = j ∧ k1 = l1 ∧ k2 = l2) then 1 else 0) →
          ∃ (C_n c_cmp : ℝ) (w_s : ℕ), 0 < C_n ∧ 0 < c_cmp ∧
            ∀ (j : ℕ), w_s ≤ 2 ^ j →
              let w := 2 ^ j
              have hw : 1 ≤ w := Nat.one_le_two_pow
              let Nw : ℕ := n * (Nat.floor (a * (w : ℝ) / (4 * Real.pi))) ^ 2
              ∃ (v aVec : Fin Nw → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace),
                (∀ p q : Fin Nw, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0) ∧
                (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) ∧
                (∀ p : Fin Nw, Real.exp (-t * y0) ≤ (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re) ∧
                (∀ p : Fin Nw, ‖aVec p - v p‖ ≤ ε) ∧
                ∃ k_s : ℕ, ∀ k : ℕ, k_s ≤ k →
                  letI := prod_neZero_of_pos seq k w hw
                  let M := Fintype.card (SpinConfig (TorusRow w w (seq.R k)))
                  let S := spec k w w hw hw
                  let t_R : ℝ := ((Nat.floor ((seq.R k : ℝ) * t) : ℕ) : ℝ) / (seq.R k : ℝ)
                  ∃ a_R : Fin Nw → Fin M → ℂ,
                    ∀ p q : Fin Nw,
                      ‖(∑ r : Fin M, star (a_R p r) * a_R q r) - @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤
                        C_n * Real.exp (-c_cmp * (w : ℝ)) ∧
                      ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
                        @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤
                        C_n * Real.exp (-c_cmp * (w : ℝ)))
    -- Section 5.3: Källén–Lehmann spin covariance & joint energy–mass spectral measure
    (spinCov : ℝ → ℝ) (spinMeasure : MeasureTheory.Measure ℝ)
    (spinCov_eq_kl : ∀ r : ℝ, 0 < r →
      spinCov r = kallenLehmannCov spinMeasure (bulk.spectralLowerEdge bulk.centered) r)
    (spinMeasure_supported : ∀ U : Set ℝ, MeasurableSet U → Disjoint U massSpec →
      spinMeasure U = 0)
    (spinMeasure_integrable_one :
      MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici (bulk.spectralLowerEdge bulk.centered))
        spinMeasure)
    (linSpecMeasure : PhysSpace → MeasureTheory.Measure (ℝ × ℝ))
    (linSpecMeasure_finite : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      MeasureTheory.IsFiniteMeasure (linSpecMeasure w))
    (linSpecMeasure_pair_eq : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      ∀ t : ℝ, 0 ≤ t → bulk.pair t w w = ∫ p : ℝ × ℝ, Real.exp (-t * p.1) ∂(linSpecMeasure w))
    (linSpecMeasure_energy_ge_mass : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      ∀ᵐ p : ℝ × ℝ ∂(linSpecMeasure w), p.2 ≤ p.1)
    (linSpecMeasure_mass_ac : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
      MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map Prod.snd (linSpecMeasure w)) spinMeasure)
    -- Section 5.4: Cook + boost interpolation + generator Gram + weighted mass-shell measure (`#78`/`#79`)
    (embed : DenseSub →ₗ[ℂ] FockSpace) (embed_dense : DenseRange embed)
    (embed_norm : ∀ ψ : DenseSub, ‖embed ψ‖ = ‖ψ‖)
    (VacOneSpace : Set FockSpace) (vacOne_nonempty : ∃ x ∈ VacOneSpace, x ≠ 0)
    (natFull : FockSpace →L[ℂ] PhysSpace)
    (poincare_nonempty : Nonempty Poincare)
    (U_dense : Poincare → DenseSub → DenseSub)
    (U_fock_act : Poincare → (FockSpace →L[ℂ] FockSpace))
    (U_phys_act : Poincare → (PhysSpace →L[ℂ] PhysSpace))
    (embed_U : ∀ g ψ, embed (U_dense g ψ) = U_fock_act g (embed ψ))
    (cook : ℝ → (DenseSub →ₗ[ℂ] PhysSpace))
    (cookDeriv : ℝ → DenseSub → PhysSpace)
    (cook_hasDerivAt : ∀ (ψ : DenseSub) (t : ℝ),
      HasDerivAt (fun s : ℝ => cook s ψ) (cookDeriv t ψ) t)
    (cook_deriv_bound : ∀ ψ : DenseSub, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ‖cookDeriv t ψ‖ ≤ C / (1 + t ^ 2))
    (gen : ι → DenseSub)
    (hgen_span : ∀ ψ : DenseSub, ∃ (k : ℕ) (c : Fin k → ℂ) (idx : Fin k → ι),
      ψ = ∑ a : Fin k, c a • gen (idx a))
    (hgen_gram : ∀ i j : ι,
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atBot
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))) ∧
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atTop
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))))
    (IsVacOrOneDense : DenseSub → Prop)
    (cook_nat_vac_one : ∀ t : ℝ, ∀ ψ : DenseSub, IsVacOrOneDense ψ → cook t ψ = natFull (embed ψ))
    (vacOne_in_closure : VacOneSpace ⊆ closure (embed '' {ψ : DenseSub | IsVacOrOneDense ψ}))
    (boostInterp : Poincare → ℝ → ℝ → DenseSub → PhysSpace)
    (boostInterpDeriv : Poincare → ℝ → ℝ → DenseSub → PhysSpace)
    (boostInterp_zero : ∀ g t ψ, boostInterp g t 0 ψ = U_phys_act g (cook t ψ))
    (boostInterp_one : ∀ g t ψ, boostInterp g t 1 ψ = cook t (U_dense g ψ))
    (boostInterp_hasDerivAt : ∀ g t ψ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => boostInterp g t u ψ) (boostInterpDeriv g t s ψ) s)
    (boostInterp_deriv_bound : ∀ g ψ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖boostInterpDeriv g t s ψ‖ ≤ C / (1 + t ^ 2))
    (w_scat : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
    (hw_cont : Continuous w_scat) (hw_nn : ∀ q, 0 ≤ w_scat q)
    (hw_pos : ∀ q, q.1 ≠ q.2 → 0 < w_scat q) :
    let m : ℝ := bulk.spectralLowerEdge bulk.centered
    let μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
      MeasureTheory.volume.withDensity (fun q => ENNReal.ofReal
        (w_scat q / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
          Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))))
    -- Theorem 1.1(a): Non-Gaussian local scalar Wightman theory, unique vacuum, positive finite gap `m`
    ((∃ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        (∀ f : bulk.Test,
          Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) ∧
        IsOSReconstructionOf W X ∧ ¬ IsGaussianWightman W) ∧
      (∀ v : PhysSpace,
        (∀ t : ℝ, 0 ≤ t → bulk.pair t v v = bulk.pair 0 v v) →
        bulk.pair 0 (bulk.centeredPart v) (bulk.centeredPart v) = 0) ∧
      0 < m ∧ (∃ Λ : ℝ, 0 < Λ ∧ m ≤ Λ)) ∧
    -- Theorem 4.1: Concrete `2^j × 2^j` torus state count below `2m`
    (∀ y : ℝ, 0 < y → y < 2 * m →
      ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
        ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
          ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
            C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
    -- Theorem 1.1(b): Finitely many isolated finite-multiplicity shells on `[m, b]` (`b < 2m`) & `m` isolated
    ((∀ b : ℝ, b < 2 * m →
        FiniteShellsUpTo massSpec multiplicity m b ∧
        (∀ lam ∈ massSpec ∩ Set.Icc m b,
          IsolatedInMassSpec massSpec lam ∧ 0 < multiplicity lam ∧ multiplicity lam < ⊤)) ∧
      IsolatedInMassSpec massSpec m ∧ 0 < multiplicity m ∧ multiplicity m < ⊤) ∧
    -- Theorem 1.1(c) + `#77`: Positive residue, Yukawa asymptotic, exact residue & log mass-gap recovery
    (0 < (spinMeasure {m}).toReal ∧
      (∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
        ∀ r : ℝ, 1 ≤ r →
          |spinCov r - (spinMeasure {m}).toReal * yukawaKernel r m| ≤
            C * (Real.exp (-(m + ε) * r) / r)) ∧
      (∀ r : ℝ, 1 ≤ r → 0 < spinCov r) ∧
      Filter.Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * spinCov r)
        Filter.atTop (nhds (spinMeasure {m}).toReal) ∧
      Filter.Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * spinCov r))
        Filter.atTop (nhds m)) ∧
    -- Theorem 1.1(d): Incoming & outgoing Poincaré-intertwining linear scattering isometries
    (∃ W_in W_out : FockSpace →ₗᵢ[ℂ] PhysSpace,
      (∀ ψ : DenseSub,
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atBot (nhds (W_in (embed ψ))) ∧
        Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atTop (nhds (W_out (embed ψ)))) ∧
      (∀ x ∈ VacOneSpace, W_in x = natFull x ∧ W_out x = natFull x) ∧
      (∀ g : Poincare, ∀ x : FockSpace,
        U_phys_act g (W_in x) = W_in (U_fock_act g x) ∧
        U_phys_act g (W_out x) = W_out (U_fock_act g x))) ∧
    -- Theorem 1.1(e): Absolutely continuous, atomless two-particle continuum with support `[2m, ∞)`
    (MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) MeasureTheory.volume ∧
      measureSupport (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) = Set.Ici (2 * m) ∧
      (∀ M : ℝ, (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) {M} = 0)) := by
  let m : ℝ := bulk.spectralLowerEdge bulk.centered
  -- Step 1: Discharge `0 < m` via Theorem 2.1 (`bulk_scaling_limit_proof`)
  have hbulk := bulk_scaling_limit_proof bulk
  have hm : 0 < m := hbulk.2.2.2.2.2.2.2.1
  -- Step 2: Discharge `C_holder > 0` and `schwinger_holder_bound` via `#81`
  have h81 := sec2_to_sec5_schwinger_linear_growth_and_cumulant_proof bulk smulTest schwartzSemi
    C_semi C_mean hC_semi hC_mean hsemi_nn hproxy_nn hproxy_homog hproxy_le hprob_real
  obtain ⟨C_holder, hC_holder_pos, hschwinger_holder⟩ := h81.2.1
  -- Step 3: Construct `T : TorusCountSystem reg seq` (discharging `markov_ratio_at_lw` and
  -- `cylinder_patch_revelation_bayes`) and prove Theorem 4.1 via `#64`
  have h64 := thm31_dlr_to_torus_state_count_and_shells_unified_proof m hm E hE_ν spec perron
    perronVec isConcrete hlocal_dlr C_box hCbox w_thresh k_thresh hfinite_box_4_2
  obtain ⟨T, hTm, hTspec, hTcount, hTshells⟩ := h64
  have hTm' : T.m = bulk.spectralLowerEdge bulk.centered := hTm
  -- Step 4: Construct `Sh : AllShellsSystem reg seq PhysSpace` over `T`
  let Sh : AllShellsSystem reg seq PhysSpace :=
    { torus := T
      massSpec := massSpec
      multiplicity := multiplicity
      massSpec_ge_m := fun lam hlam => by rw [hTm']; exact massSpec_ge_m lam hlam
      multiplicity_pos := multiplicity_pos
      m_is_lower_edge := fun ε hε => by rw [hTm']; exact m_is_lower_edge ε hε
      fiber := fun b h1 h2 => fiber b (by rwa [← hTm']) (by rwa [← hTm'])
      fiber_m := fun b h1 h2 =>
        (fiber_m b (by rwa [← hTm']) (by rwa [← hTm'])).trans hTm'.symm
      fiber_b := fun b h1 h2 => fiber_b b (by rwa [← hTm']) (by rwa [← hTm'])
      fiber_spec := fun b h1 h2 => fiber_spec b (by rwa [← hTm']) (by rwa [← hTm'])
      fiber_mult := fun b h1 h2 => fiber_mult b (by rwa [← hTm']) (by rwa [← hTm'])
      cylinder_sampling_approx := by
        intro b h1 h2 y0 y a t ε hby0 hy0y hy2m ha hba ht hε n hn e hsqrt horth
        have h1' : bulk.spectralLowerEdge bulk.centered ≤ b := by rwa [← hTm']
        have h2' : b < 2 * bulk.spectralLowerEdge bulk.centered := by rwa [← hTm']
        have hy2m' : y < 2 * bulk.spectralLowerEdge bulk.centered := by rwa [← hTm']
        have hsqrt' : ∀ lam p1 p2 : ℝ, bulk.spectralLowerEdge bulk.centered ≤ lam → lam ≤ b →
            |p1| ≤ a → |p2| ≤ a → Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0 := fun lam p1 p2 hlm =>
          hsqrt lam p1 p2 (by rwa [hTm'])
        obtain ⟨C_n, c_cmp, w_s, hCn, hccmp, hdyad⟩ :=
          cylinder_sampling_approx b h1' h2' y0 y a t ε hby0 hy0y hy2m' ha hba ht hε n hn e
            hsqrt' horth
        refine ⟨C_n, c_cmp, w_s, hCn, hccmp, fun j hj => ?_⟩
        obtain ⟨v, aVec, T_H, hv, hTH, hre, haVec, k_s, hk⟩ := hdyad j hj
        refine ⟨v, aVec, T_H, hv, hTH, hre, haVec, k_s, fun k hk_ge => ?_⟩
        obtain ⟨a_R, ha_R⟩ := hk k hk_ge
        refine ⟨a_R, fun p q => ?_⟩
        have hsp : T.spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow =
            spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow :=
          hTspec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow
        simpa only [hsp] using ha_R p q }
  -- Step 5: Construct `Scat : HaagRuelleSystem DenseSub FockSpace PhysSpace` discharging
  -- `cook_norm_neg`, `cook_norm_pos` (from generator Gram) and `twoParticleMom_ac`/`_pos_open` (`#78`)
  have h78 := sec5_lorentz_two_particle_measure_discharge_proof m hm w_scat hw_cont hw_nn hw_pos
  let μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
    MeasureTheory.volume.withDensity (fun q => ENNReal.ofReal
      (w_scat q / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
        Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))))
  have hcook_norm : ∀ (l : Filter ℝ),
      (∀ i j : ι, Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) l
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j))))) →
      ∀ ψ : DenseSub, Filter.Tendsto (fun t : ℝ => ‖cook t ψ‖) l (nhds ‖embed ψ‖) := by
    intro l hgram ψ
    obtain ⟨k, c, idx, rfl⟩ := hgen_span ψ
    have hlim := dense_gram_norm_tendsto_w5 c (fun a t => cook t (gen (idx a)))
      (fun a => embed (gen (idx a))) l (fun a b => hgram (idx a) (idx b))
    have hemb : embed (∑ a : Fin k, c a • gen (idx a)) = ∑ a : Fin k, c a • embed (gen (idx a)) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun a _ => map_smul embed (c a) (gen (idx a))
    rw [hemb]
    refine hlim.congr fun t => ?_
    have hck : cook t (∑ a : Fin k, c a • gen (idx a)) = ∑ a : Fin k, c a • cook t (gen (idx a)) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun a _ => map_smul (cook t) (c a) (gen (idx a))
    rw [hck]
  let Scat : HaagRuelleSystem DenseSub FockSpace PhysSpace :=
    { m := m
      hm := hm
      embed := embed
      embed_dense := embed_dense
      embed_norm := embed_norm
      VacOneSpace := VacOneSpace
      vacOne_nonempty := vacOne_nonempty
      natFull := natFull
      Poincare := Poincare
      poincare_nonempty := poincare_nonempty
      U_dense := U_dense
      U_fock_act := U_fock_act
      U_phys_act := U_phys_act
      embed_U := embed_U
      cook := cook
      cookDeriv := cookDeriv
      cook_hasDerivAt := cook_hasDerivAt
      cook_deriv_bound := cook_deriv_bound
      cook_norm_neg := hcook_norm Filter.atBot (fun i j => (hgen_gram i j).1)
      cook_norm_pos := hcook_norm Filter.atTop (fun i j => (hgen_gram i j).2)
      IsVacOrOneDense := IsVacOrOneDense
      cook_nat_vac_one := cook_nat_vac_one
      vacOne_in_closure := vacOne_in_closure
      boostInterp := boostInterp
      boostInterpDeriv := boostInterpDeriv
      boostInterp_zero := boostInterp_zero
      boostInterp_one := boostInterp_one
      boostInterp_hasDerivAt := boostInterp_hasDerivAt
      boostInterp_deriv_bound := boostInterp_deriv_bound
      twoParticleMomMeasure := μ₂
      twoParticleMom_pos_open := h78.2.1
      twoParticleMom_ac := h78.1 }
  -- Step 6: Discharge `schwinger_perm_symm` from `hprob_real` and `spinMeasure_atom_ne_top` from
  -- `spinMeasure_integrable_one`, then assemble `S_main : MainTheoremSystem`
  have hschwinger_perm_symm : ∀ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
      ∀ (j : ℕ) (σ : Equiv.Perm (Fin j)) (fs : Fin j → bulk.Test),
        bulk.lawMom X j (fs ∘ σ) = bulk.lawMom X j fs := by
    intro X hX j σ fs
    obtain ⟨Ω, _, μ, _, field, _, _, _, hmom⟩ := hprob_real X hX
    rw [hmom j (fs ∘ σ), hmom j fs]
    congr 1
    funext ω
    exact Fintype.prod_equiv σ (fun i => field (fs (σ i)) ω) (fun i => field (fs i) ω) (fun _ => rfl)
  have hspin_atom_ne_top : spinMeasure {m} ≠ ⊤ := by
    have hint_m : MeasureTheory.IntegrableOn (yukawaKernel 1) {m} spinMeasure :=
      spinMeasure_integrable_one.mono_set (Set.singleton_subset_iff.mpr le_rfl)
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => yukawaKernel 1 m) {m} spinMeasure :=
      hint_m.congr_fun (fun x hx => by rw [Set.mem_singleton_iff.mp hx]) (measurableSet_singleton m)
    have hfin : (∫⁻ _ : ℝ in {m}, ‖yukawaKernel 1 m‖ₑ ∂spinMeasure) < ⊤ := hconst.2
    rw [MeasureTheory.setLIntegral_const] at hfin
    have hyk_pos : 0 < yukawaKernel 1 m := by
      dsimp [yukawaKernel]
      have hexp : 0 < Real.exp (-m * 1) := Real.exp_pos _
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hne0 : (‖yukawaKernel 1 m‖ₑ : ENNReal) ≠ 0 := by
      simp [hyk_pos.ne']
    intro htop
    rw [htop, ENNReal.mul_top hne0] at hfin
    exact lt_irrefl _ hfin
  let S_main : MainTheoremSystem reg seq DenseSub FockSpace PhysSpace :=
    { bulk := bulk
      shells := Sh
      scattering := Scat
      h_gap_shells := hTm
      h_gap_scat := rfl
      schwartzSemi := schwartzSemi
      schwartzSemi_nonneg := hsemi_nn
      C_holder := C_holder
      C_holder_pos := hC_holder_pos
      schwinger_holder_bound := hschwinger_holder
      schwinger_perm_symm := hschwinger_perm_symm
      IsOSReconstructionOf := IsOSReconstructionOf
      IsGaussianWightman := IsGaussianWightman
      os_reconstruction := os_reconstruction
      gaussian_transfer := gaussian_transfer
      spinCov := spinCov
      spinMeasure := spinMeasure
      spinCov_eq_kl := fun r hr => by rw [show Sh.torus.m = m from hTm]; exact spinCov_eq_kl r hr
      spinMeasure_supported := spinMeasure_supported
      spinMeasure_atom_ne_top := by
        rw [show Sh.torus.m = m from hTm]; exact hspin_atom_ne_top
      spinMeasure_integrable_one := by
        rw [show Sh.torus.m = m from hTm]; exact spinMeasure_integrable_one
      linSpecMeasure := linSpecMeasure
      linSpecMeasure_finite := linSpecMeasure_finite
      linSpecMeasure_pair_eq := linSpecMeasure_pair_eq
      linSpecMeasure_energy_ge_mass := linSpecMeasure_energy_ge_mass
      linSpecMeasure_mass_ac := linSpecMeasure_mass_ac }
  -- Step 7: Invoke ALL FIVE parts of Theorem 1.1 (`a`–`e`) and `#77` analytic KL recovery!
  have h1a := main_wightman_theory_of S_main hbulk
  have h1b_shells := hTshells Sh rfl
  have h1b_m : IsolatedInMassSpec massSpec m ∧ 0 < multiplicity m ∧ multiplicity m < ⊤ :=
    (h1b_shells m (by linarith)).2.2
  have h1c := main_spin_covariance_asymptotic_of S_main
    (fun y hy0 hy2m => torus_state_count_proof S_main.shells.torus y hy0 hy2m)
  have h1d := main_scattering_isometries_proof S_main
  have h1e := main_two_particle_continuum_proof S_main
  -- Step 8: Chain `#77` using isolation of `m` in `massSpec` (`h1b_m.1`) + `spinMeasure_supported`
  obtain ⟨_, δ, hδ_pos, hδ_iso⟩ := h1b_m.1
  have hgap_zero : spinMeasure (Set.Ioo m (m + 2 * (δ / 2))) = 0 := by
    apply spinMeasure_supported _ measurableSet_Ioo
    rw [Set.disjoint_left]
    intro x hx hx_spec
    have hne : x ≠ m := ne_of_gt hx.1
    have hge := hδ_iso x hx_spec hne
    rw [abs_of_pos (sub_pos.mpr hx.1)] at hge
    linarith [hx.2]
  have h77 := sec5_kallen_lehmann_gap_and_residue_recovery_proof spinMeasure m (δ / 2) hm
    (by linarith) hgap_zero spinMeasure_integrable_one
  have hZ_pos : 0 < (spinMeasure {m}).toReal := by
    simpa only [show S_main.shells.torus.m = m from hTm] using h1c.1
  have h1c_asymp : ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
      ∀ r : ℝ, 1 ≤ r →
        |spinCov r - (spinMeasure {m}).toReal * yukawaKernel r m| ≤
          C * (Real.exp (-(m + ε) * r) / r) := by
    simpa only [show S_main.shells.torus.m = m from hTm] using h1c.2
  have hcov_pos : ∀ r : ℝ, 1 ≤ r → 0 < spinCov r := fun r hr => by
    rw [spinCov_eq_kl r (by linarith)]
    exact (h77.2.2.2.2 hZ_pos).1 r hr
  have hres_lim : Filter.Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * spinCov r)
      Filter.atTop (nhds (spinMeasure {m}).toReal) := by
    refine h77.2.2.2.1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    rw [spinCov_eq_kl r hr]
  have hlog_lim : Filter.Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * spinCov r))
      Filter.atTop (nhds m) := by
    refine (h77.2.2.2.2 hZ_pos).2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    rw [spinCov_eq_kl r hr]
  have h1e' : measureSupport (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) = Set.Ici (2 * m) ∧
      (∀ M : ℝ, (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) {M} = 0) := by
    simpa only [HaagRuelleSystem.twoParticleMassMeasure, show S_main.shells.torus.m = m from hTm]
      using h1e
  exact ⟨h1a, hTcount, ⟨fun b hb => ⟨(h1b_shells b hb).1, (h1b_shells b hb).2.1⟩, h1b_m⟩,
    ⟨hZ_pos, h1c_asymp, hcov_pos, hres_lim, hlog_lim⟩, h1d, ⟨h78.2.2.1, h1e'.1, h1e'.2⟩⟩

end IsingStableParticles.Proofs
