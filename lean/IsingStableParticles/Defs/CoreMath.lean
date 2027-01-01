-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

@[expose] public section

namespace IsingStableParticles

open scoped BigOperators

/-! ### Scaling regimes (Section 2) -/

/-- The two massive scaling regimes of Section 2 on the cubic lattice `ℤ³`:
- `thermal u`: `β ↑ β_c` from below with arbitrary fixed scaled field `u ∈ ℝ` (including `u = 0`);
- `magnetic u hu`: critical temperature `β = β_c` with nonzero fixed scaled field `u ≠ 0`. -/
inductive Regime where
  | thermal (u : ℝ)
  | magnetic (u : ℝ) (hu : u ≠ 0)

/-- The fixed scaled magnetic field parameter `u` of a regime. -/
def Regime.fieldVal : Regime → ℝ
  | .thermal u => u
  | .magnetic u _ => u

/-- An admissible approach to the scaling limit in a chosen `Regime` (Section 2, P154–179):
- in `thermal u`, any sequence `β_k → β_c` with `0 < β_k < β_c`, numbers `χ_k > 0` (for the zero-field
 susceptibility) and `ξ_k > 0` (for the second-moment length), rounded correlation length `R_k = ⌊ξ_k + 1/2⌋ ≥ 3`,
 `R_k → ∞`, normalization `S_k = √(R_k³ χ_k)`, and field `h_k = u / S_k`;
- in `magnetic u hu`, `β_k = β_c > 0`, `R_k ≥ 3`, `R_k → ∞`, critical scale `S_k = s_R(R_k) > 0`,
 and field `h_k = u / S_k`.
The fields ask only for these relations. That `χ_k` is the susceptibility and `ξ_k` the second-moment length of
the Ising model is the intended meaning, not a field. -/
structure RegimeSequence (reg : Regime) where
  β_c : ℝ
  hβc : 0 < β_c
  β : ℕ → ℝ
  χ : ℕ → ℝ
  ξ : ℕ → ℝ
  s_scale : ℕ → ℝ
  R : ℕ → ℕ
  S : ℕ → ℝ
  h : ℕ → ℝ
  R_ge_three : ∀ k, 3 ≤ R k
  R_tendsto : Filter.Tendsto R Filter.atTop Filter.atTop
  S_pos : ∀ k, 0 < S k
  h_def : ∀ k, h k = reg.fieldVal / S k
  β_regime : match reg with
    | .thermal _ =>
      (∀ k, 0 < β k ∧ β k < β_c ∧ 0 < χ k ∧ 0 < ξ k ∧
        R k = Nat.floor (ξ k + 1 / 2) ∧ (S k) ^ 2 = ((R k : ℝ) ^ 3) * χ k) ∧
      Filter.Tendsto β Filter.atTop (nhds β_c)
    | .magnetic _ _ =>
      ∀ k, β k = β_c ∧ S k = s_scale (R k)

/-- Every lattice scale in a `RegimeSequence` is strictly positive (`R_k ≥ 3`). -/
lemma RegimeSequence.R_pos {reg : Regime} (seq : RegimeSequence reg) (k : ℕ) : 0 < seq.R k :=
  lt_of_lt_of_le (by decide : 0 < 3) (seq.R_ge_three k)

/-- Every inverse temperature in a `RegimeSequence` is strictly positive. -/
lemma RegimeSequence.β_pos {reg : Regime} (seq : RegimeSequence reg) (k : ℕ) : 0 < seq.β k := by
  cases reg with
  | thermal u => exact (seq.β_regime.1 k).1
  | magnetic u hu => rw [(seq.β_regime k).1]; exact seq.hβc

/-! ### `(1, 2)`-dimensional Minkowski kinematics (Section 5.4) -/

/-- A three-momentum `k = (k⁰, k¹, k²)` in `(1 + 2)`-dimensional Minkowski space. -/
structure MinkowskiVec where
  e : ℝ
  p1 : ℝ
  p2 : ℝ

/-- Spatial Euclidean norm squared `|p|² = (k¹)² + (k²)²`. -/
def MinkowskiVec.spatialNormSq (k : MinkowskiVec) : ℝ :=
  k.p1 ^ 2 + k.p2 ^ 2

/-- Minkowski inner product `k · l = k⁰ l⁰ - k¹ l¹ - k² l²`. -/
def MinkowskiVec.dot (k l : MinkowskiVec) : ℝ :=
  k.e * l.e - k.p1 * l.p1 - k.p2 * l.p2

/-- Minkowski squared norm `k² = (k⁰)² - (k¹)² - (k²)²`. -/
def MinkowskiVec.normSq (k : MinkowskiVec) : ℝ :=
  k.dot k

/-- Componentwise addition of `(1, 2)` Minkowski vectors. -/
def MinkowskiVec.add (k l : MinkowskiVec) : MinkowskiVec :=
  ⟨k.e + l.e, k.p1 + l.p1, k.p2 + l.p2⟩

/-- Componentwise subtraction of `(1, 2)` Minkowski vectors. -/
def MinkowskiVec.sub (k l : MinkowskiVec) : MinkowskiVec :=
  ⟨k.e - l.e, k.p1 - l.p1, k.p2 - l.p2⟩

/-- Scalar multiplication of a `(1, 2)` Minkowski vector. -/
def MinkowskiVec.smul (c : ℝ) (k : MinkowskiVec) : MinkowskiVec :=
  ⟨c * k.e, c * k.p1, c * k.p2⟩

/-- Future timelike momentum: `k⁰ > 0` and `k² > 0`. -/
def MinkowskiVec.IsFutureTimelike (k : MinkowskiVec) : Prop :=
  0 < k.e ∧ 0 < k.normSq

/-- Spacelike displacement or momentum: `k² < 0`. -/
def MinkowskiVec.IsSpacelike (k : MinkowskiVec) : Prop :=
  k.normSq < 0

/-- Unit future timelike vector: `u⁰ > 0` and `u² = 1`. -/
def MinkowskiVec.IsUnitFuture (u : MinkowskiVec) : Prop :=
  0 < u.e ∧ u.normSq = 1

/-- Future mass shell of invariant mass `m`: `k⁰ > 0` and `k² = m²`. -/
def MinkowskiVec.OnMassShell (m : ℝ) (k : MinkowskiVec) : Prop :=
  0 < k.e ∧ k.normSq = m ^ 2

/-- Canonical on-shell momentum `(√(m² + p₁² + p₂²), p₁, p₂)` at mass `m` and spatial momentum `p`. -/
noncomputable def MinkowskiVec.onShell (m p1 p2 : ℝ) : MinkowskiVec :=
  ⟨Real.sqrt (m ^ 2 + p1 ^ 2 + p2 ^ 2), p1, p2⟩

/-- Two-particle invariant mass `√((k₁ + k₂)²)` as a function of two spatial momenta on shell `m`. -/
noncomputable def twoParticleInvMass (m : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Real.sqrt ((MinkowskiVec.onShell m q.1.1 q.1.2).add (MinkowskiVec.onShell m q.2.1 q.2.2)).normSq

/-! ### Algebras of sets and monotone classes (Section 3.3) -/

/-- A collection `𝒜` of subsets of `α` is an algebra of sets (contains `∅` and is closed under
complements and finite intersections). -/
structure IsSetAlgebra {α : Type*} (𝒜 : Set (Set α)) : Prop where
  empty_mem : ∅ ∈ 𝒜
  compl_mem : ∀ s ∈ 𝒜, sᶜ ∈ 𝒜
  inter_mem : ∀ s ∈ 𝒜, ∀ t ∈ 𝒜, s ∩ t ∈ 𝒜

/-- A collection `ℳ` of subsets of `α` is a monotone class (closed under monotone increasing
countable unions and monotone decreasing countable intersections). -/
structure IsMonotoneClass {α : Type*} (ℳ : Set (Set α)) : Prop where
  iUnion_mono : ∀ f : ℕ → Set α, Monotone f → (∀ n, f n ∈ ℳ) → (⋃ n, f n) ∈ ℳ
  iInter_anti : ∀ f : ℕ → Set α, Antitone f → (∀ n, f n ∈ ℳ) → (⋂ n, f n) ∈ ℳ

/-! ### Finite joint probability laws and odds monotonicity (Sections 3.3 & 4.2) -/

/-- A strictly positive finite joint probability distribution on `ι × κ`. -/
structure FiniteJointDist (ι κ : Type*) [Fintype ι] [Fintype κ] where
  p : ι → κ → ℝ
  pos : ∀ i j, 0 < p i j
  sum_eq_one : (∑ i : ι, ∑ j : κ, p i j) = 1

/-- Joint probability `P(A × D)` for events `A ⊆ ι` and `D ⊆ κ`. -/
def FiniteJointDist.jointProb {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : FiniteJointDist ι κ) (A : Finset ι) (D : Finset κ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ D, μ.p i j

/-- First marginal probability `P(A × κ)`. -/
def FiniteJointDist.margA {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : FiniteJointDist ι κ) (A : Finset ι) : ℝ :=
  μ.jointProb A Finset.univ

/-- Second marginal probability `P(ι × D)`. -/
def FiniteJointDist.margB {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : FiniteJointDist ι κ) (D : Finset κ) : ℝ :=
  μ.jointProb Finset.univ D

/-- Ferromagnetic odds monotonicity on `ι × κ`: for `i₀ ≤ i₁`, the conditional odds
`p(i₁, j) / p(i₀, j)` are nondecreasing in `j`. -/
def FiniteJointDist.OddsMonotone {ι κ : Type*} [Fintype ι] [Fintype κ]
    [LE ι] [LE κ] (μ : FiniteJointDist ι κ) : Prop :=
  ∀ i₀ i₁ : ι, i₀ ≤ i₁ → ∀ j₀ j₁ : κ, j₀ ≤ j₁ →
    μ.p i₁ j₀ / μ.p i₀ j₀ ≤ μ.p i₁ j₁ / μ.p i₀ j₁

/-! ### Transfer-matrix spectrum and binomial energy filter (Section 4) -/

/-- Finite non-negative transfer-matrix Hamiltonian spectrum `E : Fin M → ℝ` with a simple
vacuum state at index `0` (`E 0 = 0`, all other eigenvalues strictly positive). -/
structure TransferSpectrum (M : ℕ) (hM : 0 < M) where
  E : Fin M → ℝ
  vacuum : E ⟨0, hM⟩ = 0
  pos_excited : ∀ i : Fin M, i ≠ ⟨0, hM⟩ → 0 < E i

/-- Normalized transfer trace `R(t) = ∑_i exp(-t E_i)`. -/
noncomputable def TransferSpectrum.traceAt {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (t : ℝ) : ℝ :=
  ∑ i : Fin M, Real.exp (-t * S.E i)

/-- Eigenvalue count `N(y) = #{i : E_i ≤ y}`, including multiplicity and the simple vacuum at `0`
for `y ≥ 0`. -/
noncomputable def TransferSpectrum.eigCount {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (y : ℝ) : ℕ :=
  letI := Classical.decPred (fun i : Fin M => S.E i ≤ y)
  (Finset.univ.filter (fun i : Fin M => S.E i ≤ y)).card

/-- Sharp spectral gap bound: every positive eigenvalue is at least `γ`. -/
def TransferSpectrum.HasGapAtLeast {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (γ : ℝ) : Prop :=
  ∀ i : Fin M, i ≠ ⟨0, hM⟩ → γ ≤ S.E i

/-- Single binomial term `C(D, j) x^j (1 - x)^(D - j)` of the energy filter in Section 4.4. -/
def binomTerm (D j : ℕ) (x : ℝ) : ℝ :=
  (Nat.choose D j : ℝ) * x ^ j * (1 - x) ^ (D - j)

/-- Binomial energy filter `Q_{D, j₀}(x) = ∑_{j = j₀}^D C(D, j) x^j (1 - x)^(D - j)`. -/
def binomFilter (D j0 : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc j0 D, binomTerm D j x

/-! ### Positive `*-ring` functional for Wightman null ideal (Section 5.4) -/

/-- A real-valued positive functional on a `*-ring` satisfying Cauchy–Schwarz (no linearity
requirement is assumed; for a complex Wightman functional, apply to its real part). -/
structure PositiveStarFunctional (A : Type*) [Ring A] [StarRing A] where
  W : A → ℝ
  nonneg : ∀ a : A, 0 ≤ W (star a * a)
  cauchy_schwarz : ∀ a b : A, (W (star a * b)) ^ 2 ≤ W (star a * a) * W (star b * b)

/-! ### Källén–Lehmann spin covariance representation (Section 5.3) -/

/-- Three-dimensional Euclidean Yukawa kernel `e^{-λ r} / (4 π r)`. -/
noncomputable def yukawaKernel (r lam : ℝ) : ℝ :=
  Real.exp (-lam * r) / (4 * Real.pi * r)

/-- Connected spin covariance `C_X(r) = ∫_{[m, ∞)} e^{-λ r} / (4 π r) dσ(λ)` at Euclidean
distance `r > 0` for a nonnegative spectral mass measure `σ`. -/
noncomputable def kallenLehmannCov (σ : MeasureTheory.Measure ℝ) (m r : ℝ) : ℝ :=
  ∫ lam in Set.Ici m, yukawaKernel r lam ∂σ

/-- Topological support of a Borel measure `ν` on `ℝ`: points every open neighborhood of which
has strictly positive measure. -/
def measureSupport (ν : MeasureTheory.Measure ℝ) : Set ℝ :=
  {x : ℝ | ∀ U : Set ℝ, IsOpen U → x ∈ U → 0 < ν U}

/-! ### 2D spatial Fourier plane wave (Section 5.2) -/

/-- Complex phase `exp(-i (x₁ p₁ + x₂ p₂))` for spatial translation by `x ∈ ℝ²` in momentum space. -/
noncomputable def spatialPhase (x1 x2 p1 p2 : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ((x1 * p1 + x2 * p2 : ℝ) : ℂ)))

end IsingStableParticles
