-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace IsingStableParticles

open scoped BigOperators Matrix

/-- Tilting a finite ferromagnetic Ising model `M` by adding external field `t * f v` at each
site `v ∈ V` preserves ferromagnetism (`J_symm`, `J_nonneg`, `J_diag` unchanged). -/
def tiltedFiniteIsing {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f : V → ℝ) (t : ℝ) : FiniteIsingModel V :=
  { J := M.J
    J_symm := M.J_symm
    J_nonneg := M.J_nonneg
    J_diag := M.J_diag
    h := fun v => M.h v + t * f v }

/-- Singular-value (nuclear / Schatten-1) trace norm `‖X‖₁ = ∑_i √(λ_i(Xᴴ X))` of an `N × N`
complex matrix `X` (Section 5.2, Eq. (5.2)). -/
noncomputable def matrixTraceNorm {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i : Fin N, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

/-- Symmetrized `n`-particle bosonic inner product `⟨S_n(⊗ f_i), S_n(⊗ g_i)⟩` on an inner product
space `H`, where `S_n = (1/n!) ∑_{π ∈ S_n} P_π` is the orthogonal symmetrizer (Section 5.4). -/
noncomputable def bosonicSymInner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (f g : Fin n → H) : ℂ :=
  ((1 / ((Nat.factorial n : ℝ) ^ 2 : ℝ) : ℝ) : ℂ) *
    ∑ π : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      ∏ i : Fin n, @inner ℂ H _ (f (π i)) (g (τ i))

/-- Operator product `B_0 ∘ B_1 ∘ ... ∘ B_{k-1}` applied to a vector `x` (Section 5.4). -/
def opProdApply {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    List (H →L[ℂ] H) → H → H
  | [], x => x
  | T :: rest, x => T (opProdApply rest x)

/-- Combine spin assignments on `S` and `U` into a spin assignment on `S ∪ U` (preferring `S`
on overlaps, exact on disjoint `S, U`). -/
def combineSpinConfig {V : Type*} [DecidableEq V] {S U : Finset V}
    (τS : SpinConfig S) (τU : SpinConfig U) : SpinConfig (S ∪ U : Finset V) :=
  fun v => if hv : v.1 ∈ S then τS ⟨v.1, hv⟩
    else τU ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩

/-- Conditional shell probability `P_M(σ_S = τS | σ_U = τU)` on a finite Ising model `M`, for disjoint
`S` and `U` (on a common site the value of `τS` is used). -/
noncomputable def FiniteIsingModel.condShellProb {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S U : Finset V) (τU : SpinConfig U) (τS : SpinConfig S) : ℝ :=
  (∑ σ ∈ pinConfigs (S ∪ U) (combineSpinConfig τS τU), M.weight σ) /
    (∑ σ ∈ pinConfigs U τU, M.weight σ)

end IsingStableParticles
