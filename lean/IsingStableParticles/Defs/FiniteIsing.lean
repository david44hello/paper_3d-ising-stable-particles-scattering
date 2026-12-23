-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace IsingStableParticles

open scoped BigOperators

/-! ### Concrete finite-volume ferromagnetic Ising model (Sections 2–4) -/

/-- Spin configurations on a finite vertex set `V`: `false` encodes `-1` and `true` encodes `+1`,
carrying the standard pointwise partial order and distributive lattice (`false ≤ true`). -/
abbrev SpinConfig (V : Type*) := V → Bool

/-- Signed spin value `σ_i ∈ {-1, +1}`. -/
def spinVal (b : Bool) : ℝ :=
  if b then 1 else -1

/-- A finite ferromagnetic Ising specification on a finite vertex set `V` with symmetric
nonnegative couplings `J_{ij} ≥ 0` (zero diagonal) and arbitrary inhomogeneous external fields
`h_i ∈ ℝ`. -/
structure FiniteIsingModel (V : Type*) [Fintype V] [DecidableEq V] where
  J : V → V → ℝ
  J_symm : ∀ i j, J i j = J j i
  J_nonneg : ∀ i j, 0 ≤ J i j
  J_diag : ∀ i, J i i = 0
  h : V → ℝ

/-- Finite-volume Ising Hamiltonian `H(σ) = (1/2) ∑_{i, j} J_{ij} σ_i σ_j + ∑_i h_i σ_i`,
counting each unoriented bond `{i, j}` once with weight `J_{ij}`. -/
noncomputable def FiniteIsingModel.hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ : SpinConfig V) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, M.J i j * spinVal (σ i) * spinVal (σ j)) +
    ∑ i : V, M.h i * spinVal (σ i)

/-- Unnormalized Gibbs weight `exp(H(σ))`. -/
noncomputable def FiniteIsingModel.weight {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ : SpinConfig V) : ℝ :=
  Real.exp (M.hamiltonian σ)

/-- Finite-volume partition function `Z = ∑_σ exp(H(σ))`. -/
noncomputable def FiniteIsingModel.partFn {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) : ℝ :=
  ∑ σ : SpinConfig V, M.weight σ

/-- Normalized Gibbs probability `P(σ) = exp(H(σ)) / Z`. -/
noncomputable def FiniteIsingModel.prob {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ : SpinConfig V) : ℝ :=
  M.weight σ / M.partFn

/-- Gibbs expectation `E[f] = ∑_σ P(σ) f(σ)`. -/
noncomputable def FiniteIsingModel.expect {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f : SpinConfig V → ℝ) : ℝ :=
  ∑ σ : SpinConfig V, M.prob σ * f σ

/-- Gibbs covariance `Cov(f, g) = E[f g] - E[f] E[g]`. -/
noncomputable def FiniteIsingModel.cov {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f g : SpinConfig V → ℝ) : ℝ :=
  M.expect (fun σ => f σ * g σ) - M.expect f * M.expect g

/-- Sub-finset of configurations matching a pinned assignment `τ` on `S ⊆ V`. -/
def pinConfigs {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (τ : SpinConfig S) : Finset (SpinConfig V) :=
  Finset.univ.filter (fun σ => ∀ v : S, σ v.1 = τ v)

/-- Conditional Gibbs expectation `E[f | σ_S = τ]`. -/
noncomputable def FiniteIsingModel.condExpect {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) (f : SpinConfig V → ℝ) : ℝ :=
  (∑ σ ∈ pinConfigs S τ, M.weight σ * f σ) / (∑ σ ∈ pinConfigs S τ, M.weight σ)

/-- Constant-pin oscillation `D(f, B) = E[f | B+] - E[f | B-]` (Section 3.1). -/
noncomputable def FiniteIsingModel.pinOsc {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f : SpinConfig V → ℝ) (B : Finset V) : ℝ :=
  M.condExpect B (fun _ => true) f - M.condExpect B (fun _ => false) f

/-- Conditional constant-pin oscillation `D(f, B | σ_S = τ)` given further pinned spins on `S`
disjoint from `B` (Section 3.1, Eq. (3.1)). -/
noncomputable def FiniteIsingModel.condPinOsc {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f : SpinConfig V → ℝ) (B S : Finset V) (τ : SpinConfig S) : ℝ :=
  M.condExpect (B ∪ S)
    (fun v => if hv : v.1 ∈ S then τ ⟨v.1, hv⟩ else true) f -
  M.condExpect (B ∪ S)
    (fun v => if hv : v.1 ∈ S then τ ⟨v.1, hv⟩ else false) f

/-- Joint marginal mass `P(σ_B = i, σ_U = j)` on disjoint finite subsets `B, U ⊆ V`. -/
noncomputable def FiniteIsingModel.jointMarginalProb {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B U : Finset V) (i : SpinConfig B) (j : SpinConfig U) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ => (∀ v : B, σ v.1 = i v) ∧ (∀ v : U, σ v.1 = j v)),
    M.prob σ

/-! ### Concrete 3D spatial torus, periodic box, and transfer matrix (Section 4.1) -/

/-- Spatial 2-torus row `Λ = (ℤ / w₁ R ℤ) × (ℤ / w₂ R ℤ)` in lattice coordinates. -/
abbrev TorusRow (w1 w2 R : ℕ) := ZMod (w1 * R) × ZMod (w2 * R)

/-- Fully periodic 3D lattice torus `(ℤ / w₁ R ℤ) × (ℤ / w₂ R ℤ) × (ℤ / t R ℤ)`. -/
abbrev TorusBox (w1 w2 t R : ℕ) := ZMod (w1 * R) × ZMod (w2 * R) × ZMod (t * R)

/-- Spatial-row potential `V(s) = β ∑_{i ~ j} s_i s_j + h ∑_i s_i` on `TorusRow w1 w2 R`.
For `w₁ R ≥ 3` and `w₂ R ≥ 3`, each unoriented nearest-neighbor bond occurs exactly once as
`(i, i + e₁)` or `(i, i + e₂)`. -/
def torusRowPotential (w1 w2 R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)]
    (β h : ℝ) (s : SpinConfig (TorusRow w1 w2 R)) : ℝ :=
  β * (∑ i : TorusRow w1 w2 R,
    (spinVal (s i) * spinVal (s (i.1 + 1, i.2)) +
     spinVal (s i) * spinVal (s (i.1, i.2 + 1)))) +
  h * (∑ i : TorusRow w1 w2 R, spinVal (s i))

/-- 3D periodic box Hamiltonian `H_{3D}(σ)` on `TorusBox w1 w2 t R`. For `w₁ R, w₂ R, t R ≥ 3`,
each unoriented nearest-neighbor bond in all three coordinate directions occurs exactly once. -/
def torusBoxHamiltonian (w1 w2 t R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)]
    (β h : ℝ) (σ : SpinConfig (TorusBox w1 w2 t R)) : ℝ :=
  β * (∑ x : TorusBox w1 w2 t R,
    (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2)) +
     spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2)) +
     spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1)))) +
  h * (∑ x : TorusBox w1 w2 t R, spinVal (σ x))

/-- Fully periodic 3D Ising partition function `Z(w₁, w₂, t)` at lattice scale `R` and parameters
`(β, h)` (Section 4.1, Eq. (4.1)). -/
noncomputable def torusBoxPartFn (w1 w2 t R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)]
    (β h : ℝ) : ℝ :=
  ∑ σ : SpinConfig (TorusBox w1 w2 t R), Real.exp (torusBoxHamiltonian w1 w2 t R β h σ)

/-- Concrete symmetric transfer matrix, positive definite for `β > 0`,
`T(s, s') = exp((1/2) V(s) + β ∑_{i ∈ Λ} s_i s'_i + (1/2) V(s'))` on `TorusRow w1 w2 R`
(Section 4.1). -/
noncomputable def torusTransferMatrix (w1 w2 R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)]
    (β h : ℝ) :
    Matrix (SpinConfig (TorusRow w1 w2 R)) (SpinConfig (TorusRow w1 w2 R)) ℝ :=
  fun s s' => Real.exp (
    (1 / 2 : ℝ) * torusRowPotential w1 w2 R β h s +
    β * (∑ i : TorusRow w1 w2 R, spinVal (s i) * spinVal (s' i)) +
    (1 / 2 : ℝ) * torusRowPotential w1 w2 R β h s')

/-- The matrix `P(s, s') = ξ(s') T(s, s') / (λ ξ(s))`. It is a reversible Markov transition matrix if `T` is
symmetric with nonnegative entries and `(λ, ξ)` is a strictly positive Perron pair of `T`. Returned explicitly as
`Matrix α α ℝ` so `P ^ n` elaborates strictly via matrix multiplication power (identity at `0`). -/
noncomputable def markovKernelOfPerron {α : Type*} [Fintype α]
    (T : Matrix α α ℝ) (lam : ℝ) (ξ : α → ℝ) : Matrix α α ℝ :=
  fun s s' => ξ s' * T s s' / (lam * ξ s)

/-- The weights `π(s) = ξ(s)²`. They are the stationary law of `markovKernelOfPerron T λ ξ` if `T` is symmetric
with nonnegative entries, `λ > 0`, and `ξ` is a strictly positive unit eigenvector of `T` for `λ`. -/
def stationaryLawOfPerron {α : Type*} (ξ : α → ℝ) (s : α) : ℝ :=
  (ξ s) ^ 2

/-- Predicate certifying that `(S, lam, ξ)` is the exact concrete Perron–Frobenius spectral
decomposition of the 3D Ising spatial-torus transfer matrix `torusTransferMatrix w1 w2 R β h`:
actual dimension `2^(w₁ R · w₂ R)`, strictly positive Perron root `lam > 0`, strictly positive
unit Perron eigenvector `ξ > 0`, and an orthonormal eigenbasis `{v_i}` of `torusTransferMatrix`
with `v_0 = ξ` and eigenvalues `lam * exp(-S.E i / R)`. -/
structure IsConcreteTorusSpectrum (w1 w2 R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)]
    (β h : ℝ) {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ) : Prop where
  dim_eq : M = Fintype.card (SpinConfig (TorusRow w1 w2 R))
  lam_pos : 0 < lam
  ξ_pos : ∀ s, 0 < ξ s
  exists_eigenbasis : ∃ v : Fin M → SpinConfig (TorusRow w1 w2 R) → ℝ,
    v ⟨0, hM⟩ = ξ ∧
    (∀ i j : Fin M, (∑ s, v i s * v j s) = if i = j then 1 else 0) ∧
    (∀ i : Fin M, Matrix.mulVec (torusTransferMatrix w1 w2 R β h) (v i) =
      (lam * Real.exp (-S.E i / (R : ℝ))) • v i)

/-- The first positive eigenvalue (spectral gap) of a nontrivial `TransferSpectrum` (`2 ≤ M`),
defined as the minimum over all excited indices `i ≠ 0`. -/
noncomputable def TransferSpectrum.firstPositiveEig {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (hM2 : 2 ≤ M) : ℝ :=
  (Finset.univ.erase (⟨0, hM⟩ : Fin M)).inf'
    (by
      refine ⟨⟨1, lt_of_lt_of_le (by decide : 1 < 2) hM2⟩, ?_⟩
      simp [Fin.ext_iff])
    S.E

/-- Explicit term witness for `NeZero (w * R)` from `1 ≤ w` and `3 ≤ R` (avoiding inline tactics
in theorem signatures). -/
lemma neZero_mul_of_ge {w R : ℕ} (hw : 1 ≤ w) (hR : 3 ≤ R) : NeZero (w * R) :=
  ⟨Nat.mul_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hw))
    (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) hR))⟩

/-- Real sign function `sgn(x) ∈ {-1, 0, 1}` used for the Lemma 4.4 observable
`G = sgn(ψ(S_0))` (Section 4.3, P786). -/
noncomputable def realSgn (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

end IsingStableParticles
