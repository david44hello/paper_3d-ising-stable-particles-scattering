-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs
public import IsingStableParticles.Defs.Wave3Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import IsingStableParticles.Proofs.Wave10Group1Closing
import IsingStableParticles.Proofs.Wave10MasterTheoremF
import IsingStableParticles.Proofs.Wave11GlueG1G5
import IsingStableParticles.Proofs.Wave11GlueG6ToG14
import IsingStableParticles.Proofs.Wave11JaffeH1H3H4And6p
import IsingStableParticles.Proofs.Wave11ScatSupport
import IsingStableParticles.Proofs.Wave11SplitRD0
import IsingStableParticles.Proofs.Wave11SplitRD1D2
import IsingStableParticles.Proofs.Wave11SplitRD3
import IsingStableParticles.Proofs.Wave11SplitRD4
import IsingStableParticles.Proofs.Wave11SplitRD5
import IsingStableParticles.Proofs.Wave11Step10aMassRep
import IsingStableParticles.Proofs.Wave11Step10bcResidue
import IsingStableParticles.Proofs.Wave11Step14BoostCov
import IsingStableParticles.Proofs.Wave11Step1AndLevyCont
import IsingStableParticles.Proofs.Wave11Step6pSurjective
import IsingStableParticles.Proofs.Wave11Step8pdMultFam
import IsingStableParticles.Proofs.Wave11Step9pFlatVectorCap
import IsingStableParticles.Proofs.Wave11StepS123
import IsingStableParticles.Proofs.Wave11Steps7p8pNoDirectInt
import IsingStableParticles.Proofs.Wave11Thm21SDistLaw
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Master Theorem G (all 10 numbered results), assembly

`main_results_all_10_from_cited_inputs_Froehlich_and_SNAG_proof` joins Theorem F (Parts
I--III) and the Section 5 modules into one theorem on one shared scaling limit
`(μ, P, X_bar, H_OS, ι, S_semi, m)` and one reconstructed theory `(H, Φ, U, B₁, B₂, R_t)`.
Its only hypotheses are the cited inputs `(1)`--`(8)`, Fröhlich's Theorem 2.6, SNAG and the continuity
theorem of Biermé, Durieu and Wang.

1. **Packages.** The private structures `GF`, `GJV`, `GW9`, `GEmb`, `GSpec`, `GWig` record the
 clauses of Theorem F, of Step 1, of the time-ordered vectors, of the embedding `j`, of the
 spectral measure, and of the fields. They only shorten the lemma statements; the final theorem
 is stated without them.
2. **Gap (`gembed`).** The glue lemma for `p_lin` and `τ_f` is used twice. With gap `0`, which
 follows from the forward cone, it gives the time-ordered inner products of the coordinates and
 hence the embedding `j`. The embedding transfers the gap `m` from `H_OS` to `H`, and the second
 use, with the true `m`, gives the measures `τ_f` on `[m, ∞)`.
3. **Vacuum (`ginv_dirac`, `gK1_perp`).** A translation invariant vector has spectral measure
 `‖ψ‖² δ₀`. So the vacuum is unique and one-particle vectors are orthogonal to it.
4. **`G2`, `G4`, `G5`.** Flat vectors on `[-a, a]²` have energy at most `y₀` if
 `b² + 2 a² ≤ y₀²`; the cap of Step 9' bounds their number, for disjoint mass sets and for
 multiplicity families.
5. **`G3`.** If the 4-point Wick identity held for all Wightman functions, it would hold for
 ordered Euclidean tests by analytic continuation, and every fourth cumulant would vanish.
6. **`G6`--`G9`.** Steps 10a--10c give the mass formula; Steps S1--S3 and 14 give `W_in`, `W_out`;
 the Fock isometries and the two-particle continuum follow from the permanent formula.
-/

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators

/-! ### Shared notation -/

private abbrev GPt : Type := ℝ × ℝ × ℝ
private abbrev GOm : Type := ((ℝ × ℝ × ℝ) → ℝ) → ℝ
private abbrev GSc : Type := SchwartzMap (ℝ × ℝ × ℝ) ℂ
private abbrev GSr : Type := SchwartzMap (ℝ × ℝ × ℝ) ℝ

private noncomputable abbrev gL1 : ℝ → GPt → GPt := fun η k =>
  (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)
private noncomputable abbrev gL2 : ℝ → GPt → GPt := fun η k =>
  (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)
private noncomputable abbrev gmink : GPt → GPt → ℝ := fun k a =>
  k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
private noncomputable abbrev gmass : GPt → ℝ := fun k =>
  Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
private noncomputable abbrev grefl : GPt → GPt := fun x => (x.1, x.2.1, -x.2.2)
private noncomputable abbrev gtrans : GPt → GPt → GPt := fun a x =>
  (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
private abbrev GTest : (GPt → ℝ) → Prop := fun f =>
  ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
private abbrev GPos : (GPt → ℝ) → Prop := fun f =>
  GTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
private abbrev GOrdL : List (GPt → ℝ) → Prop := fun L =>
  (∀ f ∈ L, GPos f) ∧
  ∀ (i j : Fin L.length), i < j →
    ∀ x ∈ tsupport (L.get i), ∀ y ∈ tsupport (L.get j), x.2.2 < y.2.2
private noncomputable abbrev gϑ : GOm → GOm := fun ω f => ω (fun x => f (grefl x))
private noncomputable abbrev gtrO : GPt → GOm → GOm := fun a ω f => ω (fun x => f (gtrans a x))
private noncomputable abbrev gτ : ℝ → GOm → GOm := fun t => gtrO (0, 0, t)
private abbrev GCyl : Set (GOm → ℂ) :=
  {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
    (∀ l, GPos (f l)) ∧ (∀ l, 0 ≤ K l) ∧
    (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
    ∀ ω, G ω = F (fun l => ω (f l))}
private noncomputable abbrev gKc (Δ : ℝ) : GPt → GPt → ℝ := fun x y =>
  (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
private noncomputable abbrev gIc (Δ : ℝ) : (GPt → ℝ) → ℝ := fun φ =>
  ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * gKc Δ p.1 p.2 ∂MeasureTheory.volume
private noncomputable abbrev gmat : Matrix (Fin 3) (Fin 3) ℝ → GPt → GPt := fun O x =>
  (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2,
   O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
   O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)
private abbrev GEucl : (GPt → GPt) → Prop := fun T =>
  (∃ a : ℝ × ℝ × ℝ, T = gtrans a) ∨
  T = grefl ∨
  (∃ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 ∧ O.det = 1 ∧ T = gmat O)

/-- The continuous linear functionals and operators of the reconstructed theory: translations,
boosts, semigroup, spectral projections and scalar spectral measures, with the consequences
`g1`--`g5` and Step 7'. -/
private structure GSpec {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℝ) (Ω : H) (U : GPt → (H →L[ℂ] H)) (B₁ B₂ R_t : ℝ → (H →L[ℂ] H))
    (E : Set GPt → (H →L[ℂ] H)) (μ : H → MeasureTheory.Measure GPt) : Prop where
  hm : 0 < m
  nΩ : ‖Ω‖ = 1
  U0 : U (0, 0, 0) = ContinuousLinearMap.id ℂ H
  Uadd : ∀ a b ψ, U (a + b) ψ = U a (U b ψ)
  Uiso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖
  Ucont : ∀ ψ, Continuous (fun a => U a ψ)
  UΩ : ∀ a, U a Ω = Ω
  B10 : B₁ 0 = ContinuousLinearMap.id ℂ H
  B1add : ∀ η η' ψ, B₁ (η + η') ψ = B₁ η (B₁ η' ψ)
  B1iso : ∀ η ψ, ‖B₁ η ψ‖ = ‖ψ‖
  B1cont : ∀ ψ, Continuous (fun η => B₁ η ψ)
  B1U : ∀ η a ψ, B₁ η (U a ψ) = U (gL1 η a) (B₁ η ψ)
  B1Ω : ∀ η, B₁ η Ω = Ω
  B20 : B₂ 0 = ContinuousLinearMap.id ℂ H
  B2add : ∀ η η' ψ, B₂ (η + η') ψ = B₂ η (B₂ η' ψ)
  B2iso : ∀ η ψ, ‖B₂ η ψ‖ = ‖ψ‖
  B2cont : ∀ ψ, Continuous (fun η => B₂ η ψ)
  B2U : ∀ η a ψ, B₂ η (U a ψ) = U (gL2 η a) (B₂ η ψ)
  B2Ω : ∀ η, B₂ η Ω = Ω
  E1 : ∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)
  E2 : ∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)
  E3 : ∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)
  E4 : ∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
    ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((gmink k a : ℝ) : ℂ)) ∂(μ ψ)
  E5 : ∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
    ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ ψ) : ℝ) : ℂ)
  E6 : ∀ ψ, μ ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0
  gap : ∀ ψ, @inner ℂ H _ Ω ψ = 0 → μ ψ {k | k.2.2 < m} = 0
  g1a : ∀ η ψ, μ (B₁ η ψ) = MeasureTheory.Measure.map (gL1 η) (μ ψ)
  g1b : ∀ η ψ, μ (B₂ η ψ) = MeasureTheory.Measure.map (gL2 η) (μ ψ)
  g2a : ∀ A, MeasurableSet A → ∀ ψ, ‖E A ψ‖ ^ 2 = (μ ψ A).toReal
  g2b : ∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B →
    ∀ ψ₁ ψ₂, @inner ℂ H _ (E A ψ₁) (E B ψ₂) = 0
  g2c : ∀ A, MeasurableSet A → ∀ a ψ, U a (E A ψ) = E A (U a ψ)
  g2d : ∀ A, MeasurableSet A → ∀ t, 0 ≤ t → ∀ ψ, R_t t (E A ψ) = E A (R_t t ψ)
  g2e : ∀ A, MeasurableSet A → ∀ ψ, @inner ℂ H _ Ω ψ = 0 → @inner ℂ H _ Ω (E A ψ) = 0
  g3 : ∀ ψ, ∃ Φ_fc : MeasureTheory.Lp ℂ 2 (μ ψ) →L[ℂ] H,
    (∀ f g, @inner ℂ H _ (Φ_fc f) (Φ_fc g) = @inner ℂ _ _ f g) ∧
    (∀ f (A : Set (ℝ × ℝ × ℝ)), MeasurableSet A →
      μ (Φ_fc f) A = ∫⁻ k in A, ENNReal.ofReal (‖(f : (ℝ × ℝ × ℝ) → ℂ) k‖ ^ 2) ∂(μ ψ)) ∧
    (∀ f, @inner ℂ H _ Ω ψ = 0 → @inner ℂ H _ Ω (Φ_fc f) = 0)
  g4 : ∀ ψ, μ ψ {k | k ≠ (0, 0, 0)} = 0 → ∃ c : ℂ, ψ = c • Ω
  s7 : ∀ ψ, @inner ℂ H _ Ω ψ = 0 →
    μ ψ {k | k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) < m ^ 2} = 0
  g5 : ∀ ψ, μ ψ {k | ¬ (k = (0, 0, 0) ∨ (0 < k.2.2 ∧ m ^ 2 ≤ gmink k k))} = 0

/-- The flat packet correlation function on the square `[-a, a]²`. -/
private noncomputable abbrev gflat (a : ℝ) (x : ℝ × ℝ) : ℂ :=
  ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
    ∫ p in (Set.Icc (-a) a ×ˢ Set.Icc (-a) a),
      Complex.exp (-Complex.I * ((x.1 * p.1 + x.2 * p.2 : ℝ) : ℂ)) ∂MeasureTheory.volume

/-- Orthonormality of the `(π / a) ℤ²` translates. -/
private abbrev GOrth {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : GPt → (H →L[ℂ] H)) (a : ℝ) (n : ℕ) (ξ : Fin n → H) : Prop :=
  ∀ (i k : Fin n) (x y : ℤ × ℤ),
    @inner ℂ H _
      (U ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a), 0) (ξ i))
      (U ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a), 0) (ξ k)) =
    if i = k ∧ x = y then 1 else 0

/-- The uniform cap on flat families of energy at most `y₀`. -/
private abbrev GCap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : GPt → (H →L[ℂ] H)) (R_t : ℝ → (H →L[ℂ] H)) (y₀ a : ℝ) (N : ℕ) : Prop :=
  ∀ (n : ℕ) (ξ : Fin n → H), GOrth U a n ξ →
    (∀ (t : ℝ), 0 ≤ t → ∀ i, Real.exp (-t * y₀) ≤ (@inner ℂ H _ (ξ i) (R_t t (ξ i))).re) →
    n ≤ N

/-- Masses arbitrarily close to `m` (`g7`). -/
private abbrev GNear {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℝ) (Ω : H) (μ : H → MeasureTheory.Measure GPt) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧
    μ ψ {k | gmass k ∉ Set.Icc m (m + ε)} = 0

/-- The energy box for flat vectors (`G4` helper). -/
private abbrev GBox {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℝ) (Ω : H) (U : GPt → (H →L[ℂ] H)) (R_t : ℝ → (H →L[ℂ] H))
    (μ : H → MeasureTheory.Measure GPt) : Prop :=
  ∀ (b y₀ a : ℝ), m ≤ b → 0 < y₀ → 0 < a → b ^ 2 + 2 * a ^ 2 ≤ y₀ ^ 2 →
    ∀ (n : ℕ) (ξ : Fin n → H),
      (∀ i, @inner ℂ H _ Ω (ξ i) = 0 ∧
        μ (ξ i) {k | gmass k ∉ Set.Icc m b} = 0 ∧
        μ (ξ i) {k | a < |k.1| ∨ a < |k.2.1|} = 0) →
      (∀ (i k : Fin n) (x : ℝ × ℝ),
        @inner ℂ H _ (ξ i) (U (x.1, x.2, 0) (ξ k)) = if i = k then gflat a x else 0) →
      (∀ i, ‖ξ i‖ = 1 ∧ μ (ξ i) {k | y₀ < k.2.2} = 0 ∧
        ∀ t : ℝ, 0 ≤ t → Real.exp (-t * y₀) ≤ (@inner ℂ H _ (ξ i) (R_t t (ξ i))).re) ∧
      GOrth U a n ξ

/-- Hahn--Hellinger multiplicity families. -/
private abbrev GMult {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : H) (U : GPt → (H →L[ℂ] H)) (μ : H → MeasureTheory.Measure GPt)
    (n : ℕ) (ψ : Fin n → H) (S : Set ℝ) : Prop :=
  (∀ i : Fin n, @inner ℂ H _ Ω (ψ i) = 0 ∧ ψ i ≠ 0 ∧ μ (ψ i) {k | gmass k ∉ S} = 0) ∧
  (∀ i j_idx : Fin n, μ (ψ i) = μ (ψ j_idx)) ∧
  (∀ i j_idx : Fin n, i ≠ j_idx → ∀ a : ℝ × ℝ × ℝ, @inner ℂ H _ (ψ i) (U a (ψ j_idx)) = 0)

private abbrev GK1 {H : Type} (m : ℝ) (μ : H → MeasureTheory.Measure GPt) : Set H :=
  {ψ | μ ψ {k | ¬ (0 < k.2.2 ∧ m ≤ gmass k ∧ gmass k < 2 * m)} = 0}
private abbrev GKm {H : Type} (m : ℝ) (μ : H → MeasureTheory.Measure GPt) : Set H :=
  {ψ | μ ψ {k | ¬ (0 < k.2.2 ∧ gmass k = m)} = 0}

/-! ### Spectral consequences -/

section SpecFacts

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {m : ℝ} {Ω : H} {U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)} {B₁ B₂ R_t : ℝ → (H →L[ℂ] H)}
  {E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H)} {μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ)}
  [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]

/-- The spectral package from the reconstruction clauses and the energy gap. -/
private theorem gspec_mk (hm : 0 < m) {Φ : List GSc → H}
    (hn : ‖Φ []‖ = 1) (U0 : U (0, 0, 0) = ContinuousLinearMap.id ℂ H)
    (Uadd : ∀ a b ψ, U (a + b) ψ = U a (U b ψ)) (Uiso : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖)
    (Ucont : ∀ ψ, Continuous (fun a => U a ψ)) (UΩ : ∀ a, U a (Φ []) = Φ [])
    (hB1 : B₁ 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B₁ (η + η') ψ = B₁ η (B₁ η' ψ)) ∧
     (∀ η ψ, ‖B₁ η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B₁ η ψ)) ∧
     (∀ η a ψ, B₁ η (U a ψ) = U (gL1 η a) (B₁ η ψ)) ∧ (∀ η, B₁ η (Φ []) = Φ []))
    (hB2 : B₂ 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B₂ (η + η') ψ = B₂ η (B₂ η' ψ)) ∧
     (∀ η ψ, ‖B₂ η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B₂ η ψ)) ∧
     (∀ η a ψ, B₂ η (U a ψ) = U (gL2 η a) (B₂ η ψ)) ∧ (∀ η, B₂ η (Φ []) = Φ []))
    (E1 : ∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ))
    (E2 : ∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ))
    (E3 : ∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ))
    (E4 : ∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
      ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((gmink k a : ℝ) : ℂ)) ∂(μ ψ))
    (E5 : ∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
      ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ ψ) : ℝ) : ℂ))
    (E6 : ∀ ψ, μ ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0)
    (gap : ∀ ψ, @inner ℂ H _ (Φ []) ψ = 0 → μ ψ {k | k.2.2 < m} = 0) :
    GSpec m (Φ []) U B₁ B₂ R_t E μ := by
  obtain ⟨⟨g1a, g1b⟩, ⟨g2a, g2b, g2c, g2d, g2e⟩, g3, g4, g5⟩ :=
    sec5_glue_g1_to_g5_from_reconstruction_W1_to_W8_proof m hm Φ U B₁ B₂ R_t E μ hn U0 Uadd Uiso
      Ucont UΩ hB1 hB2 E1 E2 E3 E4 E5 E6 gap
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB1
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hB2
  have s7 := (sec5_steps7p_8p_lemma52_and_prop53_without_direct_integral_proof m hm (Φ []) hn U R_t
    B₁ B₂ E μ U0 Uadd Uiso b3 d3 b4 d4 b6 d6 g1a g1b E1 g2a E3 g2b g2c g2d g2e E4 E5
    (fun ψ => E6 ψ) gap g3).1
  exact ⟨hm, hn, U0, Uadd, Uiso, Ucont, UΩ, b1, b2, b3, b4, b5, b6, d1, d2, d3, d4, d5, d6, E1, E2,
    E3, E4, E5, E6, gap, g1a, g1b, g2a, g2b, g2c, g2d, g2e, g3, g4, s7, g5 s7⟩

/-- Steps 8'a, 8'b and Proposition 5.3 for the spectral package. -/
private theorem gsteps (S : GSpec m Ω U B₁ B₂ R_t E μ) :
    (∀ ψ, @inner ℂ H _ Ω ψ = 0 →
      ∀ N : Set (ℝ × ℝ), MeasurableSet N →
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 →
        E {k : ℝ × ℝ × ℝ | (k.1, k.2.1) ∈ N} ψ = 0) ∧
    (∀ ψ, @inner ℂ H _ Ω ψ = 0 → ψ ≠ 0 →
      ∀ I : Set ℝ, MeasurableSet I → I ⊆ Set.Ici m →
        μ ψ {k | gmass k ∉ I} = 0 →
        ∀ a : ℝ, 0 < a →
          ∃ ξ : H, @inner ℂ H _ Ω ξ = 0 ∧
            μ ξ {k | gmass k ∉ I} = 0 ∧
            μ ξ {k | a < |k.1| ∨ a < |k.2.1|} = 0 ∧
            ∀ x : ℝ × ℝ, @inner ℂ H _ ξ (U (x.1, x.2, 0) ξ) = gflat a x) ∧
    (∀ (b y₀ a : ℝ), m ≤ b → b < 2 * m → 0 < y₀ → 0 < a → b ^ 2 + 2 * a ^ 2 ≤ y₀ ^ 2 →
      ∀ N_cap : ℕ, GCap U R_t y₀ a N_cap → GNear m Ω μ →
        ∃ F_b : Finset ℝ,
          (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
          m ∈ F_b ∧
          (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
            μ ψ {k | m ≤ gmass k ∧ gmass k ≤ b ∧ gmass k ∉ (F_b : Set ℝ)} = 0) ∧
          (∀ lam ∈ F_b, ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧
            μ ψ {k | gmass k ≠ lam} = 0)) := by
  obtain ⟨-, h2, h3, -, h5⟩ :=
    sec5_steps7p_8p_lemma52_and_prop53_without_direct_integral_proof m S.hm Ω S.nΩ U R_t
      B₁ B₂ E μ S.U0 S.Uadd S.Uiso S.B1iso S.B2iso S.B1cont S.B2cont S.B1Ω S.B2Ω S.g1a S.g1b
      S.E1 S.g2a S.E3 S.g2b S.g2c S.g2d S.g2e S.E4 S.E5 (fun ψ => S.E6 ψ) S.gap S.g3
  exact ⟨h2, h3, h5⟩

omit [CompleteSpace H] [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)] in
private theorem gmass_meas : Measurable gmass :=
  Continuous.measurable (by fun_prop)

omit [CompleteSpace H] [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)] in
private theorem gmass_meas_mem {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet {k : GPt | gmass k ∈ I} := gmass_meas hI

omit [CompleteSpace H] [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)] in
private theorem gtotal (S : GSpec m Ω U B₁ B₂ R_t E μ) (ψ : H) :
    (μ ψ Set.univ).toReal = ‖ψ‖ ^ 2 := by
  have h := S.E4 ψ (0, 0, 0)
  rw [S.U0] at h
  simp only [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h
  have h' : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = (((μ ψ Set.univ).toReal : ℝ) : ℂ) := by
    push_cast
    simpa [MeasureTheory.Measure.real] using h
  exact (Complex.ofReal_injective h').symm

omit [CompleteSpace H] [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)] in
/-- The spectral projection fixes a vector whose spectral measure lives on the set. -/
private theorem gproj_self (S : GSpec m Ω U B₁ B₂ R_t E μ) {A : Set GPt} (hA : MeasurableSet A)
    {ψ : H} (hnull : μ ψ Aᶜ = 0) : E A ψ = ψ := by
  have hfull : μ ψ A = μ ψ Set.univ := by
    rw [← measure_add_measure_compl hA, hnull, add_zero]
  have hzero : ‖ψ - E A ψ‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, ← S.E1 A hA ψ, S.g2a A hA ψ, hfull, gtotal S ψ]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hzero))).symm

omit [CompleteSpace H] in
/-- The spectral measure of a translation invariant vector is a point mass at `0`. -/
private theorem ginv_dirac (S : GSpec m Ω U B₁ B₂ R_t E μ) {ψ : H} (hψ : ∀ a, U a ψ = ψ) :
    μ ψ = ENNReal.ofReal (‖ψ‖ ^ 2) • MeasureTheory.Measure.dirac ((0, 0, 0) : ℝ × ℝ × ℝ) := by
  have : IsFiniteMeasure
      (ENNReal.ofReal (‖ψ‖ ^ 2) • Measure.dirac ((0, 0, 0) : ℝ × ℝ × ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine w11Glue_measure_ext _ _ fun a => ?_
  rw [← S.E4 ψ a, hψ a, inner_self_eq_norm_sq_to_K, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _)]
  simp

omit [CompleteSpace H] in
private theorem ginv_null (S : GSpec m Ω U B₁ B₂ R_t E μ) {ψ : H} (hψ : ∀ a, U a ψ = ψ)
    {A : Set GPt} (hA : MeasurableSet A) (h0 : ((0, 0, 0) : ℝ × ℝ × ℝ) ∉ A) : μ ψ A = 0 := by
  rw [ginv_dirac S hψ, Measure.smul_apply, Measure.dirac_apply' _ hA, Set.indicator_of_notMem h0,
    smul_zero]

omit [CompleteSpace H] in
private theorem gunique_vacuum (S : GSpec m Ω U B₁ B₂ R_t E μ) (ψ : H) (hψ : ∀ a, U a ψ = ψ) :
    ∃ c : ℂ, ψ = c • Ω :=
  S.g4 ψ (ginv_null S hψ (measurableSet_singleton _).compl fun h => h rfl)

private theorem gK1_meas (m : ℝ) :
    MeasurableSet {k : GPt | 0 < k.2.2 ∧ m ≤ gmass k ∧ gmass k < 2 * m} := by
  have h1 : MeasurableSet {k : GPt | 0 < k.2.2} := measurableSet_lt measurable_const (by fun_prop)
  have h2 : MeasurableSet {k : GPt | m ≤ gmass k} := measurableSet_le measurable_const gmass_meas
  have h3 : MeasurableSet {k : GPt | gmass k < 2 * m} :=
    measurableSet_lt gmass_meas measurable_const
  exact h1.inter (h2.inter h3)

omit [CompleteSpace H] in
/-- One-particle vectors are orthogonal to the vacuum. -/
private theorem gK1_perp (S : GSpec m Ω U B₁ B₂ R_t E μ) {ψ : H} (hψ : ψ ∈ GK1 m μ) :
    @inner ℂ H _ Ω ψ = 0 := by
  have hself : E {k : GPt | 0 < k.2.2 ∧ m ≤ gmass k ∧ gmass k < 2 * m} ψ = ψ :=
    gproj_self S (gK1_meas m) hψ
  have hzero : E {k : GPt | 0 < k.2.2 ∧ m ≤ gmass k ∧ gmass k < 2 * m} Ω = 0 := by
    rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, S.g2a _ (gK1_meas m) Ω,
      ginv_null S S.UΩ (gK1_meas m) (fun h => lt_irrefl _ h.1), ENNReal.toReal_zero]
  rw [← hself, ← S.E2 _ (gK1_meas m), hzero, inner_zero_left]

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)] in
private theorem gKm_sub (hm : 0 < m) {ψ : H} (hψ : ψ ∈ GKm m μ) : ψ ∈ GK1 m μ := by
  refine measure_mono_null (fun k hk => ?_) hψ
  rintro ⟨h1, h2⟩
  exact hk ⟨h1, h2.ge, by rw [h2]; linarith⟩

/-- `G2`, third part: energies arbitrarily close to `m`. -/
private theorem gG2 (S : GSpec m Ω U B₁ B₂ R_t E μ) (g7 : GNear m Ω μ) (box : GBox m Ω U R_t μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧ μ ψ {k | m + ε < k.2.2} = 0 := by
  have hm := S.hm
  obtain ⟨ψ, h1, h2, h3⟩ := g7 (ε / 2) (by linarith)
  obtain ⟨ξ, x1, x2, x3, x4⟩ := (gsteps S).2.1 ψ h1 h2 (Set.Icc m (m + ε / 2)) measurableSet_Icc
    (fun _ hx => hx.1) h3 (ε / 2) (by linarith)
  obtain ⟨hb, -⟩ := box (m + ε / 2) (m + ε) (ε / 2) (by linarith) (by linarith) (by linarith)
    (by nlinarith [mul_pos hm hε]) 1 (fun _ => ξ) (fun _ => ⟨x1, x2, x3⟩)
    (fun i k x => by rw [ite_eq_left (Subsingleton.elim i k)]; exact x4 x)
  obtain ⟨hn, he, -⟩ := hb 0
  exact ⟨ξ, x1, fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn, he⟩

/-- Multiplicity families give flat vectors with orthonormal translates. -/
private theorem gmult_flat (S : GSpec m Ω U B₁ B₂ R_t E μ) (n : ℕ) (ψ : Fin n → H) (I : Set ℝ)
    (hI : MeasurableSet I) (hIm : I ⊆ Set.Ici m) (hψ : GMult Ω U μ n ψ I) (a : ℝ) (ha : 0 < a) :
    ∃ ξ : Fin n → H,
      (∀ i : Fin n, @inner ℂ H _ Ω (ξ i) = 0 ∧
        μ (ξ i) {k | gmass k ∉ I} = 0 ∧
        μ (ξ i) {k | a < |k.1| ∨ a < |k.2.1|} = 0) ∧
      (∀ (i j : Fin n) (x : ℝ × ℝ),
        @inner ℂ H _ (ξ i) (U (x.1, x.2, 0) (ξ j)) = if i = j then gflat a x else 0) :=
  sec5_step8pd_multfam_to_orthogonal_flat_vectors_proof m S.hm Ω S.nΩ U B₁ B₂ E μ S.U0 S.Uadd
    S.Uiso S.B10 S.B20 S.B1add S.B2add S.B1iso S.B2iso S.B1cont S.B2cont S.B1Ω S.B2Ω S.B1U S.B2U
    S.g1a S.g1b S.E1 S.g2a S.E3 S.g2b S.g2c S.g2e S.E4 (fun ψ => S.E6 ψ) S.gap n ψ I hI hIm hψ a ha

/-- Disjoint mass sets give flat vectors with orthogonal translates. -/
private theorem gdisj_flat (S : GSpec m Ω U B₁ B₂ R_t E μ) (n : ℕ) (I : Fin n → Set ℝ)
    (ψ : Fin n → H) (b : ℝ)
    (hI : ∀ i, MeasurableSet (I i) ∧ I i ⊆ Set.Icc m b)
    (hdis : ∀ i j_idx, i ≠ j_idx → Disjoint (I i) (I j_idx))
    (hψ : ∀ i, @inner ℂ H _ Ω (ψ i) = 0 ∧ ψ i ≠ 0 ∧ μ (ψ i) {k | gmass k ∉ I i} = 0)
    (a : ℝ) (ha : 0 < a) :
    ∃ ξ : Fin n → H,
      (∀ i : Fin n, @inner ℂ H _ Ω (ξ i) = 0 ∧
        μ (ξ i) {k | gmass k ∉ Set.Icc m b} = 0 ∧
        μ (ξ i) {k | a < |k.1| ∨ a < |k.2.1|} = 0) ∧
      (∀ (i j : Fin n) (x : ℝ × ℝ),
        @inner ℂ H _ (ξ i) (U (x.1, x.2, 0) (ξ j)) = if i = j then gflat a x else 0) := by
  choose ξ x1 x2 x3 x4 using fun i => (gsteps S).2.1 (ψ i) (hψ i).1 (hψ i).2.1 (I i) (hI i).1
    (fun _ hx => ((hI i).2 hx).1) (hψ i).2.2 a ha
  refine ⟨ξ, fun i => ⟨x1 i, measure_mono_null (fun k hk hk' => hk ((hI i).2 hk')) (x2 i), x3 i⟩,
    fun i j x => ?_⟩
  split_ifs with hij
  · subst hij
    exact x4 i x
  · have hA := fun i => gmass_meas_mem (hI i).1
    have hs : ∀ i, E {k : GPt | gmass k ∈ I i} (ξ i) = ξ i := fun i => gproj_self S (hA i) (x2 i)
    rw [← hs i, ← hs j, S.g2c _ (hA j)]
    exact S.g2b _ _ (hA i) (hA j)
      (Set.disjoint_left.mpr fun k hk hk' => Set.disjoint_left.mp (hdis i j hij) hk hk') _ _

/-- `G4`: Lemma 5.2. -/
private theorem gG4 (S : GSpec m Ω U B₁ B₂ R_t E μ) (box : GBox m Ω U R_t μ)
    (b y₀ a : ℝ) (hmb : m ≤ b) (hby : b < y₀) (ha : 0 < a) (hab : b ^ 2 + 2 * a ^ 2 < y₀ ^ 2)
    (n : ℕ)
    (h : (∃ (I : Fin n → Set ℝ) (ψ : Fin n → H),
        (∀ i, MeasurableSet (I i) ∧ I i ⊆ Set.Icc m b) ∧
        (∀ i j_idx, i ≠ j_idx → Disjoint (I i) (I j_idx)) ∧
        (∀ i, @inner ℂ H _ Ω (ψ i) = 0 ∧ ψ i ≠ 0 ∧ μ (ψ i) {k | gmass k ∉ I i} = 0)) ∨
      (∃ ψ : Fin n → H, GMult Ω U μ n ψ (Set.Icc m b))) :
    ∃ ξ : Fin n → H,
      (∀ i, ‖ξ i‖ = 1 ∧ @inner ℂ H _ Ω (ξ i) = 0 ∧ μ (ξ i) {k | y₀ < k.2.2} = 0) ∧
      GOrth U a n ξ := by
  have hm := S.hm
  have key : ∃ ξ : Fin n → H,
      (∀ i : Fin n, @inner ℂ H _ Ω (ξ i) = 0 ∧
        μ (ξ i) {k | gmass k ∉ Set.Icc m b} = 0 ∧
        μ (ξ i) {k | a < |k.1| ∨ a < |k.2.1|} = 0) ∧
      (∀ (i j : Fin n) (x : ℝ × ℝ),
        @inner ℂ H _ (ξ i) (U (x.1, x.2, 0) (ξ j)) = if i = j then gflat a x else 0) := by
    rcases h with ⟨I, ψ, hI, hdis, hψ⟩ | ⟨ψ, hψ⟩
    · exact gdisj_flat S n I ψ b hI hdis hψ a ha
    · exact gmult_flat S n ψ _ measurableSet_Icc (fun _ hx => hx.1) hψ a ha
  obtain ⟨ξ, h1, h2⟩ := key
  obtain ⟨hb, ho⟩ := box b y₀ a hmb (by linarith) ha hab.le n ξ h1 h2
  exact ⟨ξ, fun i => ⟨(hb i).1, (h1 i).1, (hb i).2.1⟩, ho⟩

/-- An intermediate energy and a box size below `2 m`. -/
private theorem gbox_params (hm : 0 < m) {b : ℝ} (hmb : m ≤ b) (hb2 : b < 2 * m) :
    ∃ y₀ a : ℝ, 0 < y₀ ∧ y₀ < 2 * m ∧ 0 < a ∧ b ^ 2 + 2 * a ^ 2 ≤ y₀ ^ 2 := by
  refine ⟨(b + 2 * m) / 2, (2 * m - b) / 4, by linarith, by linarith, by linarith, ?_⟩
  nlinarith [mul_pos (sub_pos.mpr hb2) hm, mul_pos (sub_pos.mpr hb2) (hm.trans_le hmb)]

/-- Proposition 5.3 for every `b < 2 m`. -/
private theorem gP53 (S : GSpec m Ω U B₁ B₂ R_t E μ) (g7 : GNear m Ω μ)
    (hcap : ∀ y₀ a : ℝ, 0 < a → y₀ < 2 * m → ∃ N : ℕ, GCap U R_t y₀ a N)
    (b : ℝ) (hmb : m ≤ b) (hb2 : b < 2 * m) :
    ∃ F_b : Finset ℝ,
      (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
      m ∈ F_b ∧
      (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
        μ ψ {k | m ≤ gmass k ∧ gmass k ≤ b ∧ gmass k ∉ (F_b : Set ℝ)} = 0) ∧
      (∀ lam ∈ F_b, ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧
        μ ψ {k | gmass k ≠ lam} = 0) := by
  obtain ⟨y₀, a, h1, h2, h3, h4⟩ := gbox_params S.hm hmb hb2
  obtain ⟨N, hN⟩ := hcap y₀ a h3 h2
  exact (gsteps S).2.2 b y₀ a hmb hb2 h1 h3 h4 N hN g7

/-- Finite multiplicity (`G5.5`). -/
private theorem gmult_cap (S : GSpec m Ω U B₁ B₂ R_t E μ) (box : GBox m Ω U R_t μ)
    (hcap : ∀ y₀ a : ℝ, 0 < a → y₀ < 2 * m → ∃ N : ℕ, GCap U R_t y₀ a N)
    (b : ℝ) (hmb : m ≤ b) (hb2 : b < 2 * m) :
    ∃ N : ℕ, ∀ (n : ℕ) (ψ : Fin n → H), GMult Ω U μ n ψ (Set.Icc m b) → n ≤ N := by
  obtain ⟨y₀, a, h1, h2, h3, h4⟩ := gbox_params S.hm hmb hb2
  obtain ⟨N, hN⟩ := hcap y₀ a h3 h2
  refine ⟨N, fun n ψ hψ => ?_⟩
  obtain ⟨ξ, x1, x2⟩ := gmult_flat S n ψ _ measurableSet_Icc (fun _ hx => hx.1) hψ a h3
  obtain ⟨hb, ho⟩ := box b y₀ a hmb h1 h3 h4 n ξ x1 x2
  exact hN n ξ ho fun t ht i => (hb i).2.2 t ht

end SpecFacts

/-! ### Part I of Theorem F, the complex structure and the embedding -/

/-- The clauses of Part I of Theorem F used in Section 5. -/
private structure GF (Δ : ℝ)
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    (X_bar : GSr → GOm → ℝ) {H_OS : Type} [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS]
    (ι : (GOm → ℂ) → H_OS) (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) (m : ℝ) : Prop where
  aem : ∀ f, AEMeasurable (X_bar f) P
  ae : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
    HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
    X_bar f =ᵐ[P] (fun ω => ω f)
  lin : ∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
    X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)
  bd : ∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧
    ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      (∀ a : ℝ, MeasureTheory.Integrable
        (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
      Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
        C_proxy * gIc Δ (fun x => |f x|) ∧
      (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
        C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
      (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume
  eucl : ∀ (T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)), GEucl T →
    ∀ (f f' : SchwartzMap (ℝ × ℝ × ℝ) ℝ), (∀ x, f' x = f (T x)) →
      (∫ ω, Complex.exp (Complex.I * (X_bar f' ω : ℂ)) ∂P) =
        ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
  refl : @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
    MeasurableSpace.pi MeasurableSpace.pi gϑ P P
  trans : ∀ a : ℝ × ℝ × ℝ,
    @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi (gtrO a) P P
  dense : closure (ι '' GCyl) = Set.univ
  inn : ∀ G ∈ GCyl, ∀ H ∈ GCyl,
    @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (gϑ ω)) * H ω ∂P).re
  shift : ∀ t : ℝ, 0 ≤ t → ∀ G ∈ GCyl, S_semi t (ι G) = ι (fun ω => G (gτ t ω))
  S0 : S_semi 0 = ContinuousLinearMap.id ℝ H_OS
  Sadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)
  Ssym : ∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS,
    @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)
  Scontr : ∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖
  Spos : ∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S_semi t u)
  Scont : ∀ u : H_OS, ContinuousOn (fun t : ℝ => S_semi t u) (Set.Ici 0)
  hm : 0 < m
  dec : ∀ v : H_OS, @inner ℝ H_OS _ (ι (fun _ => (1 : ℂ))) v = 0 ∧
      @inner ℝ H_OS _ (ι (fun _ => Complex.I)) v = 0 →
    ∀ t : ℝ, 0 ≤ t → ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖
  bddlin : BddAbove {r : ℝ | ∀ f, GPos f → ∀ t : ℝ, 0 ≤ t →
    ‖S_semi t (ι (fun ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)))‖ ≤
      Real.exp (-r * t) * ‖ι (fun ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ))‖}
  suplin : sSup {r : ℝ | ∀ f, GPos f → ∀ t : ℝ, 0 ≤ t →
    ‖S_semi t (ι (fun ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)))‖ ≤
      Real.exp (-r * t) * ‖ι (fun ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ))‖} = m

/-- The complex structure `J` and the spatial translations `V` on `H_OS` (Step 1). -/
private structure GJV {H_OS : Type} [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS]
    (ι : (GOm → ℂ) → H_OS) (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (J : H_OS →L[ℝ] H_OS) (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS)) : Prop where
  Jι : ∀ G ∈ GCyl, J (ι G) = ι (fun ω => Complex.I * G ω)
  JJ : ∀ u : H_OS, J (J u) = -u
  Jiso : ∀ u v : H_OS, @inner ℝ H_OS _ (J u) (J v) = @inner ℝ H_OS _ u v
  JS : ∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, J (S_semi t u) = S_semi t (J u)
  Vι : ∀ (a : ℝ × ℝ), ∀ G ∈ GCyl, V a (ι G) = ι (fun ω => G (gtrO (a.1, a.2, 0) ω))
  Viso : ∀ (a : ℝ × ℝ) (u v : H_OS), @inner ℝ H_OS _ (V a u) (V a v) = @inner ℝ H_OS _ u v
  VS : ∀ (a : ℝ × ℝ) (t : ℝ), 0 ≤ t → ∀ u : H_OS, V a (S_semi t u) = S_semi t (V a u)
  VJ : ∀ (a : ℝ × ℝ) (u : H_OS), V a (J u) = J (V a u)

/-- The time-ordered vectors for the field `X_bar` (`W9`). -/
private structure GW9 (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    (X_bar : GSr → GOm → ℝ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : H) (U : GPt → (H →L[ℂ] H)) (R_t : ℝ → (H →L[ℂ] H))
    (p_ord : List (GPt → ℝ) → H) : Prop where
  p0 : p_ord [] = Ω
  dense : closure (Submodule.span ℂ {v : H | ∃ L', GOrdL L' ∧ v = p_ord L'} : Set H) = Set.univ
  inn : ∀ (L₁ L₂ : List ((ℝ × ℝ × ℝ) → ℝ)), GOrdL L₁ → GOrdL L₂ →
    ∀ (s₁ s₂ : List (SchwartzMap (ℝ × ℝ × ℝ) ℝ))
      (hs₁ : s₁.length = L₁.length) (hs₂ : s₂.length = L₂.length),
      (∀ (i : Fin L₁.length) (x : ℝ × ℝ × ℝ),
        (s₁.get ⟨i.1, hs₁.symm ▸ i.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₁.get i (grefl x)) →
      (∀ (j_idx : Fin L₂.length) (x : ℝ × ℝ × ℝ),
        (s₂.get ⟨j_idx.1, hs₂.symm ▸ j_idx.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₂.get j_idx x) →
      @inner ℂ H _ (p_ord L₁) (p_ord L₂) =
        ((∫ ω, (s₁.map (fun f => X_bar f ω)).prod *
          (s₂.map (fun g => X_bar g ω)).prod ∂P : ℝ) : ℂ)
  Rp : ∀ t : ℝ, 0 ≤ t → ∀ L', GOrdL L' →
    R_t t (p_ord L') = p_ord (L'.map (fun f x => f (gtrans (0, 0, t) x)))
  Up : ∀ (a : ℝ × ℝ) (L' : List ((ℝ × ℝ × ℝ) → ℝ)), GOrdL L' →
    U (a.1, a.2, 0) (p_ord L') = p_ord (L'.map (fun f x => f (gtrans (a.1, a.2, 0) x)))

/-- The centred linear vector of a positive-time test function. -/
private noncomputable abbrev gplin
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Ω : H)
    (p_ord : List (GPt → ℝ) → H) : (GPt → ℝ) → H := fun f =>
  p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • Ω

private noncomputable abbrev glinC
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi) :
    (GPt → ℝ) → (GOm → ℂ) := fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)

/-- The isometric embedding `j : H → H_OS` (Step 6') and the energy measures `τ_f`. -/
private structure GEmb (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    {H_OS : Type} [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS]
    (ι : (GOm → ℂ) → H_OS) (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (J : H_OS →L[ℝ] H_OS) (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : H) (U : GPt → (H →L[ℂ] H)) (R_t : ℝ → (H →L[ℂ] H))
    (p_ord : List (GPt → ℝ) → H) (j : H →L[ℝ] H_OS) (m : ℝ) : Prop where
  iso : ∀ u v : H, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H _ u v).re
  jI : ∀ u : H, j (Complex.I • u) = J (j u)
  jΩ : j Ω = ι (fun _ => (1 : ℂ))
  jR : ∀ t : ℝ, 0 ≤ t → ∀ u : H, j (R_t t u) = S_semi t (j u)
  jU : ∀ (a : ℝ × ℝ) (u : H), j (U (a.1, a.2, 0) u) = V a (j u)
  jp : ∀ f, GPos f → j (gplin P Ω p_ord f) = ι (glinC P f)
  jsurj : Function.Surjective j
  perp : ∀ f, GPos f → @inner ℂ H _ Ω (gplin P Ω p_ord f) = 0 ∧
    j (gplin P Ω p_ord f) = ι (glinC P f)
  Uplin : ∀ f, GPos f → ∀ x : ℝ × ℝ,
    U (x.1, x.2, 0) (gplin P Ω p_ord f) = gplin P Ω p_ord (fun y => f (gtrans (x.1, x.2, 0) y))
  tau : ∀ f, GPos f → ∃ τ_f : MeasureTheory.Measure ℝ,
    MeasureTheory.IsFiniteMeasure τ_f ∧
    τ_f (Set.Iio m) = 0 ∧
    ∀ t : ℝ, 0 ≤ t →
      @inner ℝ H_OS _ (ι (glinC P f)) (S_semi t (ι (glinC P f))) =
        ∫ E : ℝ, Real.exp (-t * E) ∂τ_f

/-- Conclusion 2 of Step 6': the Wick identity on ordered tests kills every fourth cumulant. -/
private abbrev GCum (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi) :
    Prop :=
  ∀ f, GTest f →
    (∀ g : Fin 4 → (ℝ × ℝ × ℝ) → ℝ,
      (∀ l, GTest (g l)) →
      (∀ l₁ l₂, l₁ < l₂ → ∀ x ∈ tsupport (g l₁), ∀ y ∈ tsupport (g l₂), x.2.2 < y.2.2) →
      let m1 : Fin 4 → ℝ := fun l => ∫ ω, ω (g l) ∂P
      let c2 : Fin 4 → Fin 4 → ℝ := fun i j => ∫ ω, (ω (g i) - m1 i) * (ω (g j) - m1 j) ∂P
      (∫ ω, ∏ l : Fin 4, (ω (g l) - m1 l) ∂P) =
        c2 0 1 * c2 2 3 + c2 0 2 * c2 1 3 + c2 0 3 * c2 1 2) →
    let a1 := ∫ ω, ω f ∂P
    let a2 := ∫ ω, (ω f) ^ 2 ∂P
    let a3 := ∫ ω, (ω f) ^ 3 ∂P
    let a4 := ∫ ω, (ω f) ^ 4 ∂P
    a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 = 0

private theorem gcyl_const (c : ℂ) : (fun _ : GOm => c) ∈ GCyl :=
  ⟨0, fun _ _ => 0, fun _ => c, fun _ => 0, fun l => l.elim0, fun l => l.elim0,
    fun x y => by simp, fun _ => rfl⟩

section Embedding

variable {Δ : ℝ} {P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi}
  [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
  {X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ}
  {H_OS : Type} [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
  {ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS} {S_semi : ℝ → (H_OS →L[ℝ] H_OS)}
  {J : H_OS →L[ℝ] H_OS} {V : ℝ × ℝ → (H_OS →L[ℝ] H_OS)} {m : ℝ}

omit [IsProbabilityMeasure P] [CompleteSpace H_OS] in
/-- The bounds of Part I with the unused constant dropped. -/
private theorem gbd (F : GF Δ P X_bar ι S_semi m) : ∃ (C_var c_mean : ℝ), 0 ≤ C_var ∧
    ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      (∀ a : ℝ, MeasureTheory.Integrable
        (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
      (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
        C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
      (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume := by
  obtain ⟨_, C_var, c_mean, -, h2, h3⟩ := F.bd
  exact ⟨C_var, c_mean, h2, fun f => ⟨(h3 f).1, (h3 f).2.2.1, (h3 f).2.2.2⟩⟩

/-- Step 1 in packaged form. -/
private theorem gjv (F : GF Δ P X_bar ι S_semi m) :
    ∃ (J : H_OS →L[ℝ] H_OS) (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS)), GJV ι S_semi J V := by
  obtain ⟨J, V, h1, h2, h3, h4, h5, -, -, h8, h9, h10, -, -⟩ :=
    sec5_step1_complex_structure_and_spatial_translations_on_HOS_proof P X_bar H_OS ι S_semi
      F.ae F.lin (gbd F) F.refl F.trans F.dense F.inn F.shift
  exact ⟨J, V, h1, h2, h3, h4, h5, h8, h9, h10⟩

omit [CompleteSpace H_OS] in
private theorem gJone (W : GJV ι S_semi J V) :
    J (ι (fun _ => (1 : ℂ))) = ι (fun _ => Complex.I) := by
  rw [W.Jι _ (gcyl_const 1)]
  simp only [mul_one]

/-- Glue lemmas, Step 6' and the gap transfer: from the spectral clauses without gap to the
embedding `j`, the gap of `H` and the linear vectors. -/
private theorem gembed (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4) (F : GF Δ P X_bar ι S_semi m)
    (W : GJV ι S_semi J V)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)} {R_t : ℝ → (H →L[ℂ] H)}
    {p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H} {μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ)}
    [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)] (hn : ‖Ω‖ = 1)
    (hp : GW9 P X_bar Ω U R_t p_ord)
    (E5 : ∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
      ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ ψ) : ℝ) : ℂ))
    (E6 : ∀ ψ, μ ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) :
    GCum P ∧ ∃ j : H →L[ℝ] H_OS, GEmb P ι S_semi J V Ω U R_t p_ord j m ∧
      ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 → μ ψ {k | k.2.2 < m} = 0 := by
  have h0 : ∀ ψ, μ ψ {k | k.2.2 < 0} = 0 := by
    intro ψ
    refine measure_mono_null (fun k (hk : k.2.2 < 0) => ?_) (E6 ψ)
    exact fun hk' => absurd hk'.1 (not_le.mpr hk)
  have hω := (sec5_glue_g6_g11_g14_plin_and_tau_proof P X_bar H_OS ι S_semi Ω U R_t p_ord μ 0
    F.ae F.trans hp.p0 hn hp.inn hp.Up E5
    (fun ψ _ => h0 ψ)).1
  obtain ⟨j, j1, j2, j3, j4, j5, j6, jsurj⟩ :=
    sec5_step6p_isometric_equiv_HW_eq_HOS_proof Δ hΔ P X_bar H_OS ι S_semi
      J V H R_t (fun a => U (a.1, a.2, 0)) p_ord F.aem F.ae F.lin F.bd F.refl F.dense F.inn F.shift
      W.Jι W.JJ W.Jiso W.Vι hp.dense hω hp.Rp hp.Up
  have hcum :=
    (sec5_step6p_isometric_embedding_HW_into_HOS_and_nongaussian_proof Δ hΔ P X_bar H_OS ι S_semi
      J V H R_t (fun a => U (a.1, a.2, 0)) p_ord F.aem F.ae F.lin F.bd F.refl F.inn F.shift W.Jι
      W.JJ W.Jiso W.Vι hp.dense hω hp.Rp hp.Up).2
  rw [hp.p0] at j3 j6
  have hgap := sec5_D2b_mass_gap_from_F_via_embedding_proof Ω R_t μ (ι (fun _ => (1 : ℂ)))
    (ι (fun _ => Complex.I)) J S_semi j m j1 j2 j3 (gJone W) j4
    (fun v h1 h2 => F.dec v ⟨h1, h2⟩) E5 E6
  obtain ⟨p1, p2, p3⟩ := (sec5_glue_g6_g11_g14_plin_and_tau_proof P X_bar H_OS ι S_semi Ω U R_t
    p_ord μ m F.ae F.trans hp.p0 hn hp.inn hp.Up E5 hgap).2 j j1 j4 j6
  exact ⟨hcum, j, ⟨j1, j2, j3, j4, j5, j6, jsurj, p1, p2, p3⟩, hgap⟩

end Embedding

/-! ### Glue `g7`--`g13` and Theorem 1.1(c) -/

/-- The complex inner product on `H_OS` defined by `J`. -/
private noncomputable abbrev ginnC {H_OS : Type} [NormedAddCommGroup H_OS]
    [InnerProductSpace ℝ H_OS] (J : H_OS →L[ℝ] H_OS) : H_OS → H_OS → ℂ := fun u v =>
  ((@inner ℝ H_OS _ u v : ℝ) : ℂ) + Complex.I * ((@inner ℝ H_OS _ (J u) v : ℝ) : ℂ)

/-- The cap of Step 9' on `H_OS`. -/
private abbrev GCapOS {H_OS : Type} [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS]
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) (J : H_OS →L[ℝ] H_OS) (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS))
    (y₀ a : ℝ) (N : ℕ) : Prop :=
  ∀ (n : ℕ) (ξ' : Fin n → H_OS),
    (∀ (i k : Fin n) (x y : ℤ × ℤ),
      ginnC J (V ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a)) (ξ' i))
             (V ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a)) (ξ' k)) =
        if i = k ∧ x = y then 1 else 0) →
    (∀ (t : ℝ), 0 ≤ t → ∀ i, Real.exp (-t * y₀) ≤ @inner ℝ H_OS _ (ξ' i) (S_semi t (ξ' i))) →
    n ≤ N

/-- The finite mass sets below `2 m`. -/
private abbrev GFin {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℝ) (Ω : H) (μ : H → MeasureTheory.Measure GPt) : Prop :=
  ∀ b : ℝ, m ≤ b → b < 2 * m →
    ∃ F_b : Finset ℝ, m ∈ F_b ∧ (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
      ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
        μ ψ {k | m ≤ gmass k ∧ gmass k ≤ b ∧ gmass k ∉ (F_b : Set ℝ)} = 0

private abbrev GIsol {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℝ) (Ω : H) (μ : H → MeasureTheory.Measure GPt) : Prop :=
  (∀ (b : ℝ) (F_b : Finset ℝ), m ≤ b → b < 2 * m →
    (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) →
    (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
      μ ψ {k | m ≤ gmass k ∧ gmass k ≤ b ∧ gmass k ∉ (F_b : Set ℝ)} = 0) →
    ∀ lam ∈ F_b, ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
      μ ψ {k | 0 < |gmass k - lam| ∧ |gmass k - lam| < δ} = 0) ∧
  (∃ ε : ℝ, 0 < ε ∧ ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
    μ ψ {k | m < gmass k ∧ gmass k < m + 2 * ε} = 0)

private abbrev GKsub {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℝ) (E : Set GPt → (H →L[ℂ] H)) : Submodule ℂ H :=
  LinearMap.range
    (E {k : ℝ × ℝ × ℝ | 0 < k.2.2 ∧ m ≤ gmass k ∧ gmass k < 2 * m}).toLinearMap

/-- The permanent formula for the inner products of one family of multilinear maps. -/
private abbrev GPair {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℝ) (μ : H → MeasureTheory.Measure GPt)
    (W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H) : Prop :=
  ∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H),
    (∀ i, ψ i ∈ GK1 m μ) → (∀ i_s, φ i_s ∈ GK1 m μ) →
    @inner ℂ H _ (W_out r ψ) (W_out s φ) =
      if h : r = s then
        ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ perm i))
      else 0

/-- `(F, e)` is a model of the symmetric Fock space over the one-particle space. -/
private abbrev GFock {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K₁_sub : Submodule ℂ H) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : ∀ r : ℕ, (Fin r → ↥K₁_sub) → F) : Prop :=
  closure (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : Fin r → ↥K₁_sub), v = e r ψ} : Set F) =
      Set.univ ∧
    ∀ (r s : ℕ) (ψ : Fin r → ↥K₁_sub) (φ : Fin s → ↥K₁_sub),
      @inner ℂ F _ (e r ψ) (e s φ) =
        if h : r = s then
          ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ (↥K₁_sub) _ (ψ i) (φ (h ▸ perm i))
        else 0

section Glue

variable {Δ : ℝ} {P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi}
  [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
  {X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ}
  {H_OS : Type} [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
  {ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS} {S_semi : ℝ → (H_OS →L[ℝ] H_OS)}
  {J : H_OS →L[ℝ] H_OS} {V : ℝ × ℝ → (H_OS →L[ℝ] H_OS)} {m : ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)} {B₁ B₂ R_t : ℝ → (H →L[ℂ] H)}
  {E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H)} {μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ)}
  [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]
  {p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H} {j : H →L[ℝ] H_OS}

private theorem gglue2 (F : GF Δ P X_bar ι S_semi m) (S : GSpec m Ω U B₁ B₂ R_t E μ)
    (M : GEmb P ι S_semi J V Ω U R_t p_ord j m) :
    GNear m Ω μ ∧
    (∀ (y₀ a : ℝ) (N_cap : ℕ), GCapOS S_semi J V y₀ a N_cap → GCap U R_t y₀ a N_cap) ∧
    (GFin m Ω μ → GIsol m Ω μ) ∧
    ((∀ ψ ∈ GK1 m μ, (∀ a : ℝ × ℝ × ℝ, U a ψ ∈ GK1 m μ) ∧ (∀ η : ℝ, B₁ η ψ ∈ GK1 m μ) ∧
        (∀ η : ℝ, B₂ η ψ ∈ GK1 m μ)) ∧
      (∀ ψ : H, ψ ∈ GKsub m E ↔ ψ ∈ GK1 m μ)) ∧
    GBox m Ω U R_t μ ∧
    (∀ (W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H), GPair m μ W_out →
      ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
        (e : ∀ r : ℕ, (Fin r → ↥(GKsub m E)) → F), GFock (GKsub m E) F e) :=
  sec5_glue_g7_to_g13_and_G4_G8_helpers_proof P H_OS ι S_semi J V Ω U B₁ B₂ R_t E μ j
    (gplin P Ω p_ord) m S.hm F.bddlin F.suplin F.Ssym F.Sadd M.iso M.jI M.jR M.jU M.perp S.E1
    S.g2a S.E2 S.E3 S.g2c S.g2e S.E5 S.E6 S.s7 S.g1a S.g1b S.U0 S.Uadd S.E4 S.Uiso

/-- `G6`: Theorem 1.1(c). -/
private theorem gG6 (F : GF Δ P X_bar ι S_semi m) (S : GSpec m Ω U B₁ B₂ R_t E μ)
    (M : GEmb P ι S_semi J V Ω U R_t p_ord j m) (hiso : GIsol m Ω μ) :
    ∃ σ : MeasureTheory.Measure ℝ,
      σ (Set.Iio m) = 0 ∧
      (∀ r : ℝ, 0 < r →
        MeasureTheory.IntegrableOn (fun lam => yukawaKernel r lam) (Set.Ici m) σ) ∧
      (∀ f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
        HasCompactSupport (g : (ℝ × ℝ × ℝ) → ℝ) →
        Disjoint (tsupport (f : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (g : (ℝ × ℝ × ℝ) → ℝ)) →
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) * (X_bar g ω - ∫ ω', X_bar g ω' ∂P) ∂P) =
          ∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ,
            f x * g y * kallenLehmannCov σ m
              (Real.sqrt ((x - y).1 ^ 2 + (x - y).2.1 ^ 2 + (x - y).2.2 ^ 2))
              ∂MeasureTheory.volume ∂MeasureTheory.volume) ∧
      (∃ (Z ε C : ℝ), 0 < Z ∧ 0 < ε ∧ 0 < C ∧
        σ {m} = ENNReal.ofReal Z ∧
        ∀ r : ℝ, 1 ≤ r →
          |kallenLehmannCov σ m r - Z * yukawaKernel r m| ≤
            C * Real.exp (-(m + ε) * r) / r) ∧
      Filter.Tendsto
        (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r)
        Filter.atTop (nhds (σ {m}).toReal) ∧
      Filter.Tendsto
        (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * kallenLehmannCov σ m r))
        Filter.atTop (nhds m) := by
  obtain ⟨-, ε, hε, hfree⟩ := hiso
  obtain ⟨σ, s1, s2, s3⟩ := sec5_step10a_mass_representation_from_F_proof P X_bar H_OS ι S_semi m
    F.aem F.ae F.lin (gbd F) F.eucl F.refl F.trans F.inn F.shift F.S0 F.Sadd F.Ssym F.Scontr F.Spos
    F.Scont F.hm (fun v hv => F.dec v hv) M.tau
  have hpol := sec5_polarized_linear_pairing_from_reflection_inner_proof P H_OS ι S_semi F.refl
    F.trans F.inn F.shift
  have hsupp : ∀ ψ, @inner ℂ H _ Ω ψ = 0 →
      μ ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2 ∧ m ≤ gmass k)} = 0 := by
    intro ψ hψ
    refine measure_mono_null (fun k (hk : ¬ (_ ∧ _ ∧ _)) => ?_)
      (measure_union_null (S.E6 ψ) (S.s7 ψ hψ))
    by_cases hc : 0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2
    · right
      have hlt : gmass k < m := lt_of_not_ge fun hge => hk ⟨hc.1, hc.2, hge⟩
      exact (Real.sqrt_lt' F.hm).1 hlt
    · exact Or.inl hc
  obtain ⟨-, r1, r2, ⟨C, hC, r3⟩, r4, r5⟩ :=
    sec5_steps10b_10c_spin_residue_pos_and_asymptotics_of_polarized_pairing_proof P X_bar H_OS ι
      S_semi H Ω U R_t μ j (gplin P Ω p_ord) σ m ε F.hm hε s1 s2 s3 F.ae hpol F.Ssym F.Sadd
      F.Scontr F.bddlin F.suplin M.iso M.jR M.perp M.Uplin S.E4 S.E5 hsupp hfree
  exact ⟨σ, s1, s2, s3, ⟨(σ {m}).toReal, ε, C, r1, hε, hC, (ENNReal.ofReal_toReal r2).symm, r3⟩,
    r4, r5⟩

end Glue

/-! ### Scattering: Proposition 5.4, Theorem 1.1(d) and Theorem 1.1(e) -/

/-- The reconstruction clauses that involve the field operators `Φ`. -/
private structure GWig {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : List GSc → H) (U : GPt → (H →L[ℂ] H)) (B₁ B₂ : ℝ → (H →L[ℂ] H)) : Prop where
  lin : ∀ (P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b : ℂ)
    (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
    Φ (P' ++ (a • f + b • g) :: Q') = a • Φ (P' ++ f :: Q') + b • Φ (P' ++ g :: Q')
  temp : ∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
    L'.length = n → ‖Φ L'‖ ≤ C * (L'.map (fun g =>
      ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
        SchwartzMap.seminorm ℂ i j g)).prod
  herm : ∀ f f_c : SchwartzMap (ℝ × ℝ × ℝ) ℂ, (∀ x, f_c x = star (f x)) →
    ∀ P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
      @inner ℂ H _ (Φ P') (Φ (f :: Q')) = @inner ℂ H _ (Φ (f_c :: P')) (Φ Q')
  dense : closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ
  loc : ∀ (P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
    (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
      (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
    Φ (P' ++ f :: g :: Q') = Φ (P' ++ g :: f :: Q')
  UΦ : ∀ a (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
    (∀ f x, T f x = f (x - a)) → ∀ L', U a (Φ L') = Φ (L'.map T)
  B1Φ : ∀ η (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
    (∀ f x, T f x = f (gL1 (-η) x)) → ∀ L', B₁ η (Φ L') = Φ (L'.map T)
  B2Φ : ∀ η (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
    (∀ f x, T f x = f (gL2 (-η) x)) → ∀ L', B₂ η (Φ L') = Φ (L'.map T)

/-- Translations on Schwartz space. -/
private noncomputable def gTsh (a : ℝ × ℝ × ℝ) (f : GSc) : GSc := SchwartzMap.compSubConstCLM ℂ a f

private theorem gTsh_apply (a : ℝ × ℝ × ℝ) (f : GSc) (x : ℝ × ℝ × ℝ) :
    gTsh a f x = f (x - a) := rfl

/-- Pointwise complex conjugation on Schwartz space. -/
private noncomputable def gconj (f : GSc) : GSc :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) f

private theorem gconj_apply (f : GSc) (x : ℝ × ℝ × ℝ) : gconj f x = star (f x) := rfl

private theorem gL1_neg (η : ℝ) (x : ℝ × ℝ × ℝ) : gL1 η (gL1 (-η) x) = x := by
  have h := Real.cosh_sq η
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp only [Real.cosh_neg, Real.sinh_neg]
    linear_combination x.1 * h
  · simp only [Real.cosh_neg, Real.sinh_neg]
    linear_combination x.2.2 * h

private theorem gL2_neg (η : ℝ) (x : ℝ × ℝ × ℝ) : gL2 η (gL2 (-η) x) = x := by
  have h := Real.cosh_sq η
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [Real.cosh_neg, Real.sinh_neg]
    linear_combination x.2.1 * h
  · simp only [Real.cosh_neg, Real.sinh_neg]
    linear_combination x.2.2 * h

/-- The boost along the first axis as a continuous linear equivalence. -/
private noncomputable def gL1e (η : ℝ) : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) where
  toFun := gL1 η
  invFun := gL1 (-η)
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp only [Prod.fst_add, Prod.snd_add]; ring
    · simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c x := by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
  left_inv x := by simpa only [neg_neg] using gL1_neg (-η) x
  right_inv x := gL1_neg η x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The boost along the second axis as a continuous linear equivalence. -/
private noncomputable def gL2e (η : ℝ) : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) where
  toFun := gL2 η
  invFun := gL2 (-η)
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, Prod.snd_add]; ring
    · simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c x := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
  left_inv x := by simpa only [neg_neg] using gL2_neg (-η) x
  right_inv x := gL2_neg η x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Boosts of Schwartz functions along the first axis. -/
private noncomputable def gLs1 (η : ℝ) (f : GSc) : GSc :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (gL1e (-η)) f

private theorem gLs1_apply (η : ℝ) (f : GSc) (x : ℝ × ℝ × ℝ) :
    gLs1 η f x = f (gL1 (-η) x) := rfl

/-- Boosts of Schwartz functions along the second axis. -/
private noncomputable def gLs2 (η : ℝ) (f : GSc) : GSc :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (gL2e (-η)) f

private theorem gLs2_apply (η : ℝ) (f : GSc) (x : ℝ × ℝ × ℝ) :
    gLs2 η f x = f (gL2 (-η) x) := rfl

private noncomputable abbrev gvelOf : ℝ → GPt → ℝ × ℝ := fun lam k =>
  let ω := Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
  (k.1 / ω, k.2.1 / ω)
private noncomputable abbrev ghrel : ℝ → GPt → ℝ := fun lam k =>
  k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
private noncomputable abbrev gpkt : ℝ → (GPt → ℂ) → ℝ → GPt → ℂ := fun lam fh t x =>
  ∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * ghrel lam k - gmink k x : ℝ) : ℂ))
    ∂MeasureTheory.volume
private abbrev GLetter {H : Type} (m : ℝ) (μ : H → MeasureTheory.Measure GPt) :
    ℝ → ℝ → List GSc → ℝ → (GPt → ℂ) → GPt → GPt → GPt → GPt → Prop :=
  fun α β U_l lam fh c d lo hi =>
    (∀ f ∈ U_l, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) ∧
    m ≤ lam ∧ lam < 2 * m ∧
    ContDiff ℝ (⊤ : ℕ∞) fh ∧
    tsupport fh ⊆
      {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
        c.2.2 < k.2.2 ∧ k.2.2 < d.2.2} ∧
    (∀ k ∈ Set.Icc c d, 0 < k.2.2 ∧ α ^ 2 < gmink k k ∧ gmink k k < β ^ 2) ∧
    (∀ ψ, μ ψ {k | k ∈ Set.Icc c d ∧ gmass k ≠ lam} = 0) ∧
    (∀ k ∈ Set.Icc c d, ((gvelOf lam k).1, (gvelOf lam k).2, (1 : ℝ)) ∈ Set.Icc lo hi)
private noncomputable abbrev gstring {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : List GSc → H) (T : GPt → GSc → GSc) :
    ∀ (r : ℕ), (Fin r → List GSc) → (Fin r → ℝ) → (Fin r → GPt → ℂ) → ℝ → H :=
  fun r U_l lam_l fh_l t =>
    ∫ x : Fin r → ℝ × ℝ × ℝ,
      (∏ j : Fin r, gpkt (lam_l j) (fh_l j) t (x j)) •
        Φ (List.ofFn (fun j : Fin r => (U_l j).map (T (x j)))).flatten
      ∂MeasureTheory.volume

/-- The Cook limits of the strings of separated letters. -/
private abbrev GCook {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℝ) (μ : H → MeasureTheory.Measure GPt) (Φ : List GSc → H) (T : GPt → GSc → GSc)
    (W_in W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H) : Prop :=
  ∀ (r : ℕ) (α β : ℝ), 0 < α → α < m → α < β → β - α < m →
    ∀ (U_l : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ))
      (lam_l : Fin r → ℝ) (fh_l : Fin r → (ℝ × ℝ × ℝ) → ℂ)
      (c_l d_l lo_l hi_l : Fin r → ℝ × ℝ × ℝ),
      (∀ j, GLetter m μ α β (U_l j) (lam_l j) (fh_l j) (c_l j) (d_l j) (lo_l j) (hi_l j)) →
      (∀ i j, i ≠ j →
        ∀ w ∈ Set.Icc (lo_l i) (hi_l i), ∀ w' ∈ Set.Icc (lo_l j) (hi_l j),
          (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) →
      let bvec : Fin r → H := fun j =>
        ∫ x : ℝ × ℝ × ℝ, gpkt (lam_l j) (fh_l j) 0 x • Φ ((U_l j).map (T x))
          ∂MeasureTheory.volume
      Filter.Tendsto (gstring Φ T r U_l lam_l fh_l) Filter.atTop (nhds (W_out r bvec)) ∧
      Filter.Tendsto (gstring Φ T r U_l lam_l fh_l) Filter.atBot (nhds (W_in r bvec))

section Scattering

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {m : ℝ} {Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H}
  {U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)} {B₁ B₂ R_t : ℝ → (H →L[ℂ] H)}
  {E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H)} {μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ)}
  [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]

/-- The scattering maps `W_in`, `W_out`: Steps S1--S3 and Step 14. -/
private theorem gscat (S : GSpec m (Φ []) U B₁ B₂ R_t E μ) (W : GWig Φ U B₁ B₂)
    (hfin : GFin m (Φ []) μ) :
    ∃ (W_in W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H),
      (GPair m μ W_out ∧ GPair m μ W_in) ∧
      (∀ ψ : Fin 0 → H, W_out 0 ψ = Φ [] ∧ W_in 0 ψ = Φ []) ∧
      (∀ ψ : H, ψ ∈ GK1 m μ → W_out 1 (fun _ => ψ) = ψ ∧ W_in 1 (fun _ => ψ) = ψ) ∧
      (∀ (a : ℝ × ℝ × ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ GK1 m μ) →
        U a (W_out r ψ) = W_out r (fun i => U a (ψ i)) ∧
        U a (W_in r ψ) = W_in r (fun i => U a (ψ i))) ∧
      (∀ (η : ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ GK1 m μ) →
        B₁ η (W_out r ψ) = W_out r (fun i => B₁ η (ψ i)) ∧
        B₁ η (W_in r ψ) = W_in r (fun i => B₁ η (ψ i)) ∧
        B₂ η (W_out r ψ) = W_out r (fun i => B₂ η (ψ i)) ∧
        B₂ η (W_in r ψ) = W_in r (fun i => B₂ η (ψ i))) ∧
      GCook m μ Φ gTsh W_in W_out := by
  have h8a : ∀ ψ ∈ GK1 m μ, ∀ N : Set (ℝ × ℝ), MeasurableSet N →
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) N = 0 →
      E {k : ℝ × ℝ × ℝ | (k.1, k.2.1) ∈ N} ψ = 0 :=
    fun ψ hψ N hN h0 => (gsteps S).1 ψ (gK1_perp S hψ) N hN h0
  have h53 : ∀ b : ℝ, m ≤ b → b < 2 * m →
      ∃ F_b : Finset ℝ, (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
        ∀ ψ : H, @inner ℂ H _ (Φ []) ψ = 0 →
          μ ψ {k | m ≤ gmass k ∧ gmass k ≤ b ∧ gmass k ∉ (F_b : Set ℝ)} = 0 := by
    intro b h1 h2
    obtain ⟨F_b, -, h3, h4⟩ := hfin b h1 h2
    exact ⟨F_b, h3, h4⟩
  have hsh : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℂ) (P Q : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)),
      @inner ℂ H _ (Φ P) (Φ (f :: Q)) = @inner ℂ H _ (Φ (gconj f :: P)) (Φ Q) :=
    fun f P Q => W.herm f (gconj f) (gconj_apply f) P Q
  have hUΦ : ∀ a L, U a (Φ L) = Φ (L.map (gTsh a)) := fun a L => W.UΦ a (gTsh a) (gTsh_apply a) L
  obtain ⟨W_in, W_out, w1, w2, w3, w4, w5⟩ :=
    sec5_stepS123_cook_limits_pairing_and_W_extension_proof m S.hm Φ gTsh gTsh_apply gconj
      gconj_apply W.lin W.temp S.nΩ S.nΩ hsh W.dense W.loc U S.Uiso S.U0 S.Uadd S.Ucont hUΦ E μ
      S.E1 S.g2a S.E3 S.g2b S.g2c S.E4 S.g5 S.g4 S.g4 h8a h53
  have hboost := sec5_step14_boost_covariance_of_W_in_out_proof m S.hm Φ gTsh gTsh_apply gconj
    gconj_apply W.lin W.temp S.nΩ hsh W.dense W.loc U S.Uiso S.U0 S.Uadd S.Ucont hUΦ B₁ B₂ gLs1 gLs2 E μ W_in W_out gLs1_apply gLs2_apply S.B1iso
    S.B2iso S.B1cont S.B2cont S.B10 S.B20 S.B1add S.B2add
    (fun η L => W.B1Φ η (gLs1 η) (gLs1_apply η) L) (fun η L => W.B2Φ η (gLs2 η) (gLs2_apply η) L)
    S.g1a S.g1b S.E1 S.g2a S.E3 S.g2b S.g2c S.E4 S.g5 S.g4 h8a h53 w1 w5
  exact ⟨W_in, W_out, ⟨fun r s ψ φ hψ hφ => (w1 r s ψ φ hψ hφ).1,
    fun r s ψ φ hψ hφ => (w1 r s ψ φ hψ hφ).2⟩, w2, w3, w4, hboost, w5⟩

end Scattering

section Fock

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {m : ℝ} {Ω : H} {U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)} {B₁ B₂ R_t : ℝ → (H →L[ℂ] H)}
  {E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H)} {μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ)}
  [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)]

omit [∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)] in
/-- `G8`, uniqueness part: the intertwining isometry of a Fock model. -/
private theorem gfock_iso (hsub : ∀ ψ : H, ψ ∈ GKsub m E ↔ ψ ∈ GK1 m μ)
    (W : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H) (hW : GPair m μ W)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : ∀ r : ℕ, (Fin r → ↥(GKsub m E)) → F) (he : GFock (GKsub m E) F e) :
    ∃! Iso_out : F →ₗᵢ[ℂ] H,
      (∀ (r : ℕ) (ψ : Fin r → ↥(GKsub m E)), Iso_out (e r ψ) = W r (fun i => (ψ i).1)) ∧
      (∀ (U_F : F →L[ℂ] F) (U_H : H →L[ℂ] H) (u_1 : ↥(GKsub m E) → ↥(GKsub m E)),
        (∀ (r : ℕ) (ψ : Fin r → ↥(GKsub m E)), U_F (e r ψ) = e r (fun i => u_1 (ψ i))) →
        (∀ (r : ℕ) (ψ : Fin r → ↥(GKsub m E)),
          U_H (W r (fun i => (ψ i).1)) = W r (fun i => (u_1 (ψ i)).1)) →
        ∀ v : F, U_H (Iso_out v) = Iso_out (U_F v)) :=
  sec5_fock_isometry_packaging_proof e
    (fun r (ψ : Fin r → ↥(GKsub m E)) => W r (fun i => (ψ i).1)) he.1 he.2
    (fun r s ψ φ => hW r s (fun i => (ψ i).1) (fun i => (φ i).1)
      (fun i => (hsub _).1 (ψ i).2) (fun i => (hsub _).1 (φ i).2))

/-- `G9` for one family of scattering maps. -/
private theorem gtwo (S : GSpec m Ω U B₁ B₂ R_t E μ)
    (W : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H) (hW : GPair m μ W)
    (hU : ∀ (a : ℝ × ℝ × ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ GK1 m μ) →
      U a (W r ψ) = W r (fun i => U a (ψ i)))
    (hatom : ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧ μ ψ {k | gmass k ≠ m} = 0) :
    (∀ ψ ∈ GKm m μ, ∀ φ ∈ GKm m μ,
      μ (W 2 (fun i => if i = 0 then ψ else φ)) {k | gmass k < 2 * m} = 0 ∧
      MeasureTheory.Measure.AbsolutelyContinuous
        (MeasureTheory.Measure.map gmass (μ (W 2 (fun i => if i = 0 then ψ else φ))))
        MeasureTheory.volume ∧
      ∀ M : ℝ, μ (W 2 (fun i => if i = 0 then ψ else φ)) {k | gmass k = M} = 0) ∧
    (∀ u v : ℝ, u < v → (Set.Ioo u v ∩ Set.Ici (2 * m)).Nonempty →
      ∃ ψ ∈ GKm m μ, ∃ φ ∈ GKm m μ,
        0 < μ (W 2 (fun i => if i = 0 then ψ else φ)) {k | gmass k ∈ Set.Ioo u v}) := by
  have hmem : ∀ ψ φ : H, ψ ∈ GKm m μ → φ ∈ GKm m μ →
      ∀ i : Fin 2, (if i = 0 then ψ else φ) ∈ GK1 m μ := by
    intro ψ φ hψ hφ i
    split_ifs
    · exact gKm_sub S.hm hψ
    · exact gKm_sub S.hm hφ
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  refine sec5_step2P_two_particle_continuum_from_SC_proof m S.hm U E μ
    (fun ψ φ => W 2 (fun i => if i = 0 then ψ else φ)) S.E4 S.E1 S.E3 S.g2b S.g2c
    (fun ψ hψ N hN h0 => (gsteps S).1 ψ (gK1_perp S (gKm_sub S.hm hψ)) N hN h0) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ψ, h1, h2, h3⟩ := hatom
    obtain ⟨ξ, x1, x2, x3, x4⟩ := (gsteps S).2.1 ψ h1 h2 {m} (measurableSet_singleton m)
      (fun _ hx => (Set.mem_singleton_iff.1 hx).ge) h3 a ha
    refine ⟨ξ, ?_, x3, x4⟩
    refine measure_mono_null (fun k hk => ?_) (measure_union_null (S.gap ξ x1) x2)
    by_cases hm' : gmass k = m
    · left
      have hk' : ¬ 0 < k.2.2 := fun h0 => hk ⟨h0, hm'⟩
      exact (not_lt.1 hk').trans_lt S.hm
    · exact Or.inr hm'
  · intro ψ₁ φ₁ ψ₂ φ₂ h1 h2 h3 h4
    rw [hW 2 2 _ _ (hmem ψ₁ φ₁ h1 h2) (hmem ψ₂ φ₂ h3 h4), dite_eq_left rfl, hperm,
      Finset.sum_pair (by decide)]
    simp [Fin.prod_univ_two]
  · intro ψ φ a hψ hφ
    rw [hU a 2 _ (hmem ψ φ hψ hφ)]
    congr 1
    funext i
    split_ifs <;> rfl
  · intro ψ₁ ψ₂ φ _ _ _
    have hupd : ∀ χ : H, (fun i : Fin 2 => if i = 0 then χ else φ) =
        Function.update (fun _ => φ) 0 χ := by
      intro χ
      funext i
      simp [Function.update_apply]
    simp only [hupd]
    exact (W 2).map_update_add _ _ _ _
  · intro ψ φ₁ φ₂ _ _ _
    have hupd : ∀ χ : H, (fun i : Fin 2 => if i = 0 then ψ else χ) =
        Function.update (fun _ => ψ) 1 χ := by
      intro χ
      funext i
      fin_cases i <;> simp
    simp only [hupd]
    exact (W 2).map_update_add _ _ _ _

/-- Reverse Minkowski lower bound on the sum of two positive-energy momenta of mass at least `m`. -/
private lemma gmass_add_ge_two_m {m : ℝ} (hm : 0 < m) {k l : GPt}
    (hk0 : 0 < k.2.2) (hkm : m ≤ gmass k) (hl0 : 0 < l.2.2) (hlm : m ≤ gmass l) :
    2 * m ≤ gmass (k + l) := by
  have hk2 : m ^ 2 ≤ k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) := by
    have hsq := pow_le_pow_left₀ hm.le hkm 2
    by_cases hnn : 0 ≤ k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2)
    · rwa [gmass, Real.sq_sqrt hnn] at hsq
    · rw [gmass, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnn), zero_pow two_ne_zero] at hsq
      nlinarith
  have hl2 : m ^ 2 ≤ l.2.2 ^ 2 - (l.1 ^ 2 + l.2.1 ^ 2) := by
    have hsq := pow_le_pow_left₀ hm.le hlm 2
    by_cases hnn : 0 ≤ l.2.2 ^ 2 - (l.1 ^ 2 + l.2.1 ^ 2)
    · rwa [gmass, Real.sq_sqrt hnn] at hsq
    · rw [gmass, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnn), zero_pow two_ne_zero] at hsq
      nlinarith
  have hkt : m ≤ k.2.2 := by nlinarith [sq_nonneg k.1, sq_nonneg k.2.1]
  have hlt : m ≤ l.2.2 := by nlinarith [sq_nonneg l.1, sq_nonneg l.2.1]
  have hcs : (k.1 * l.1 + k.2.1 * l.2.1) ^ 2 ≤
      (k.1 ^ 2 + k.2.1 ^ 2) * (l.1 ^ 2 + l.2.1 ^ 2) := by
    nlinarith [sq_nonneg (k.1 * l.2.1 - k.2.1 * l.1)]
  have hdot_sq : (k.1 * l.1 + k.2.1 * l.2.1) ^ 2 ≤ (k.2.2 * l.2.2 - m ^ 2) ^ 2 := by
    have h1 : (k.1 ^ 2 + k.2.1 ^ 2) * (l.1 ^ 2 + l.2.1 ^ 2) ≤
        (k.2.2 ^ 2 - m ^ 2) * (l.2.2 ^ 2 - m ^ 2) := by
      refine mul_le_mul ?_ ?_ (by positivity) (by nlinarith)
      · linarith
      · linarith
    have h2 : (k.2.2 ^ 2 - m ^ 2) * (l.2.2 ^ 2 - m ^ 2) ≤ (k.2.2 * l.2.2 - m ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (k.2.2 - l.2.2)]
    exact hcs.trans (h1.trans h2)
  have hdot : k.1 * l.1 + k.2.1 * l.2.1 ≤ k.2.2 * l.2.2 - m ^ 2 := by
    nlinarith [mul_le_mul hkt hlt hm.le hk0.le]
  have hsum : (2 * m) ^ 2 ≤
      (k + l).2.2 ^ 2 - ((k + l).1 ^ 2 + (k + l).2.1 ^ 2) := by
    change (2 * m) ^ 2 ≤ (k.2.2 + l.2.2) ^ 2 - ((k.1 + l.1) ^ 2 + (k.2.1 + l.2.1) ^ 2)
    linarith
  exact (Real.le_sqrt_of_sq_le hsum)

/-- `G9` threshold on the full one-particle space `K₁`: every two-particle scattering state
`W 2 (ψ, φ)` with `ψ, φ ∈ K₁` has zero spectral mass strictly below `2 m`. -/
private theorem gtwo_K1_below (S : GSpec m Ω U B₁ B₂ R_t E μ)
    (W : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H) (hW : GPair m μ W)
    (hU : ∀ (a : ℝ × ℝ × ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ GK1 m μ) →
      U a (W r ψ) = W r (fun i => U a (ψ i))) :
    ∀ ψ ∈ GK1 m μ, ∀ φ ∈ GK1 m μ,
      μ (W 2 (fun i => if i = 0 then ψ else φ)) {k | gmass k < 2 * m} = 0 := by
  classical
  let W2 : H → H → H := fun ψ φ => W 2 (fun i => if i = 0 then ψ else φ)
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hpair : ∀ ψ₁ φ₁ ψ₂ φ₂, ψ₁ ∈ GK1 m μ → φ₁ ∈ GK1 m μ → ψ₂ ∈ GK1 m μ → φ₂ ∈ GK1 m μ →
      @inner ℂ H _ (W2 ψ₁ φ₁) (W2 ψ₂ φ₂) =
        @inner ℂ H _ ψ₁ ψ₂ * @inner ℂ H _ φ₁ φ₂ +
        @inner ℂ H _ ψ₁ φ₂ * @inner ℂ H _ φ₁ ψ₂ := by
    intro ψ₁ φ₁ ψ₂ φ₂ h1 h2 h3 h4
    have hm12 : ∀ i : Fin 2, (if i = 0 then ψ₁ else φ₁) ∈ GK1 m μ := fun i => by
      split_ifs <;> assumption
    have hm34 : ∀ i : Fin 2, (if i = 0 then ψ₂ else φ₂) ∈ GK1 m μ := fun i => by
      split_ifs <;> assumption
    rw [hW 2 2 _ _ hm12 hm34, dite_eq_left rfl, hperm, Finset.sum_pair (by decide)]
    simp [Fin.prod_univ_two]
  have hcov : ∀ ψ φ a, ψ ∈ GK1 m μ → φ ∈ GK1 m μ → U a (W2 ψ φ) = W2 (U a ψ) (U a φ) := by
    intro ψ φ a hψ hφ
    have hm12 : ∀ i : Fin 2, (if i = 0 then ψ else φ) ∈ GK1 m μ := fun i => by
      split_ifs <;> assumption
    rw [hU a 2 _ hm12]
    congr 1; funext i; split_ifs <;> rfl
  have hE_meas : ∀ {A B : Set GPt}, MeasurableSet A → MeasurableSet B → ∀ ψ : H,
      μ (E A ψ) B = μ ψ (A ∩ B) := by
    intro A B hA hB ψ
    have h1 : ((μ (E A ψ) B).toReal : ℂ) = ((μ ψ (A ∩ B)).toReal : ℂ) := by
      rw [S.E1 B hB, S.E2 A hA, ← S.E3 A B hA hB, ← S.E3 (A ∩ B) A (hA.inter hB) hA,
        show (A ∩ B) ∩ A = A ∩ B by ext x; simp only [Set.mem_inter_iff]; tauto,
        ← S.E1 (A ∩ B) (hA.inter hB)]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      (Complex.ofReal_injective h1)
  have hKc : MeasurableSet {k : GPt | ¬ (0 < k.2.2 ∧ m ≤ gmass k ∧ gmass k < 2 * m)} :=
    (gK1_meas m).compl
  have hK1_E : ∀ {ψ : H}, ψ ∈ GK1 m μ → ∀ {A : Set GPt}, MeasurableSet A → E A ψ ∈ GK1 m μ := by
    intro ψ hψ A hA
    change μ (E A ψ) {k | ¬ (0 < k.2.2 ∧ m ≤ gmass k ∧ gmass k < 2 * m)} = 0
    rw [hE_meas hA hKc]
    exact measure_mono_null Set.inter_subset_right hψ
  have hK1_U : ∀ {ψ : H}, ψ ∈ GK1 m μ → ∀ a : GPt, U a ψ ∈ GK1 m μ := by
    intro ψ hψ a
    have h1 : E {k | ¬ (0 < k.2.2 ∧ m ≤ gmass k ∧ gmass k < 2 * m)} ψ = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, S.g2a _ hKc, hψ, ENNReal.toReal_zero]
    have h2 : E {k | ¬ (0 < k.2.2 ∧ m ≤ gmass k ∧ gmass k < 2 * m)} (U a ψ) = 0 := by
      rw [← S.g2c _ hKc, h1, map_zero]
    have h3 : (μ (U a ψ) {k | ¬ (0 < k.2.2 ∧ m ≤ gmass k ∧ gmass k < 2 * m)}).toReal = 0 := by
      rw [← S.g2a _ hKc, h2, norm_zero, zero_pow two_ne_zero]
    exact (ENNReal.toReal_eq_zero_iff _).1 h3 |>.resolve_right (measure_ne_top _ _)
  have hZ_meas : MeasurableSet {k : GPt | gmass k < 2 * m} :=
    measurableSet_lt gmass_meas measurable_const
  -- Disjoint-support pairs have spectral measure equal to the convolution, hence zero mass < 2m.
  have hdisj : ∀ {ψ φ : H}, ψ ∈ GK1 m μ → φ ∈ GK1 m μ →
      ∀ {A B : Set GPt}, MeasurableSet A → MeasurableSet B → Disjoint A B →
        E A ψ = ψ → E B φ = φ → μ (W2 ψ φ) {k | gmass k < 2 * m} = 0 := by
    intro ψ φ hψ hφ A B hA hB hAB hAψ hBφ
    have hadd : Measurable fun p : GPt × GPt => p.1 + p.2 := by fun_prop
    have : IsFiniteMeasure (((μ ψ).prod (μ φ)).map fun p : GPt × GPt => p.1 + p.2) :=
      Measure.isFiniteMeasure_map _ _
    have hconv : μ (W2 ψ φ) = ((μ ψ).prod (μ φ)).map fun p : GPt × GPt => p.1 + p.2 := by
      refine w11Glue_measure_ext _ _ fun a => ?_
      have horth : @inner ℂ H _ ψ (U a φ) = 0 := by
        rw [← hAψ, ← hBφ, S.g2c _ hB]
        exact S.g2b _ _ hA hB hAB _ _
      have hcont : Continuous fun k : GPt => Complex.exp (Complex.I * ((gmink k a : ℝ) : ℂ)) := by
        unfold gmink; fun_prop
      rw [← S.E4, hcov ψ φ a hψ hφ, hpair ψ φ (U a ψ) (U a φ) hψ hφ (hK1_U hψ a) (hK1_U hφ a),
        horth, zero_mul, add_zero, S.E4, S.E4, ← integral_prod_mul,
        integral_map hadd.aemeasurable hcont.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [← Complex.exp_add]
      congr 1
      unfold gmink
      simp only [Prod.fst_add, Prod.snd_add]
      push_cast
      ring
    rw [hconv, Measure.map_apply hadd hZ_meas]
    let Kset : Set GPt := {k | 0 < k.2.2 ∧ m ≤ gmass k ∧ gmass k < 2 * m}
    have hsub : (fun p : GPt × GPt => p.1 + p.2) ⁻¹' {k | gmass k < 2 * m} ⊆
        Ksetᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Ksetᶜ := by
      rintro ⟨k, l⟩ hkl
      by_contra hmem
      rw [Set.mem_union, not_or] at hmem
      have hk : k ∈ Kset := by
        by_contra hnk; exact hmem.1 ⟨hnk, trivial⟩
      have hl : l ∈ Kset := by
        by_contra hnl; exact hmem.2 ⟨trivial, hnl⟩
      exact not_le_of_gt hkl (gmass_add_ge_two_m S.hm hk.1 hk.2.1 hl.1 hl.2.1)
    have hψc : μ ψ Ksetᶜ = 0 := hψ
    have hφc : μ φ Ksetᶜ = 0 := hφ
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hψc, zero_mul]
    · rw [Measure.prod_prod, hφc, mul_zero]
  -- Lift from disjoint supports to all pairs via an atomless 1D spatial partition.
  intro ψ hψ φ hφ
  have hnorm_sq_le : ∀ {x y : H}, x ∈ GK1 m μ → y ∈ GK1 m μ →
      ‖W2 x y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
    intro x y hx hy
    have h1 : ‖@inner ℂ H _ (W2 x y) (W2 x y)‖ = ‖W2 x y‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [← h1, hpair x y x y hx hy hx hy]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc ‖@inner ℂ H _ x x‖ * ‖@inner ℂ H _ y y‖ + ‖@inner ℂ H _ x y‖ * ‖@inner ℂ H _ y x‖
        ≤ (‖x‖ * ‖x‖) * (‖y‖ * ‖y‖) + (‖x‖ * ‖y‖) * (‖y‖ * ‖x‖) := by
          gcongr <;> exact norm_inner_le_norm _ _
      _ = 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by ring
  have hE_sum : ∀ {ι : Type} [Fintype ι] (A : ι → Set GPt),
      (∀ i, MeasurableSet (A i)) → Pairwise (Function.onFun Disjoint A) →
      (⋃ i, A i) = Set.univ → ∀ x : H, ∑ i, E (A i) x = x := by
    intro ι _ A hA hd hU x
    have hproj_eq : ∀ i, E (A i) (E (A i) x) = E (A i) x := fun i => by
      rw [← S.E3 _ _ (hA i) (hA i), Set.inter_self]
    have hsq : ‖x - ∑ i, E (A i) x‖ ^ 2 = 0 := by
      have hsum_norm : ‖∑ i, E (A i) x‖ ^ 2 = ∑ i, ‖E (A i) x‖ ^ 2 := by
        refine Complex.ofReal_injective ?_
        have h1 : @inner ℂ H _ (∑ i, E (A i) x) (∑ i, E (A i) x) =
            ∑ i, @inner ℂ H _ (E (A i) x) (E (A i) x) := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum]
          exact Finset.sum_eq_single i
            (fun j _ hj => S.g2b _ _ (hA i) (hA j) (hd hj.symm) x x)
            (fun hi => absurd (Finset.mem_univ i) hi)
        simp only [inner_self_eq_norm_sq_to_K] at h1
        push_cast; exact h1
      have htot : ∑ i, ‖E (A i) x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp_rw [S.g2a _ (hA _)]
        have hbi : (⋃ i ∈ (Finset.univ : Finset ι), A i) = Set.univ := by simpa using hU
        rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _),
          ← measure_biUnion_finset (fun i _ j _ hij => hd hij) (fun i _ => hA i), hbi, gtotal S x]
      have hcross : @inner ℂ H _ x (∑ i, E (A i) x) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_sum]
        simp_rw [← S.E1 _ (hA _), ← S.g2a _ (hA _)]
        exact_mod_cast htot
      rw [@norm_sub_sq ℂ, hsum_norm, htot, hcross]
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
      ring
    exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))).symm
  have hW2_sum : ∀ {ι : Type} [Fintype ι] (x y : ι → H),
      W2 (∑ i, x i) (∑ j, y j) = ∑ i, ∑ j, W2 (x i) (y j) := by
    intro ι _ x y
    have hL : ∀ (s : Finset ι) (z : H), W2 (∑ i ∈ s, x i) z = ∑ i ∈ s, W2 (x i) z := by
      intro s z
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have hupd : (fun i : Fin 2 => if i = 0 then (0 : H) else z) =
            Function.update (fun _ : Fin 2 => z) 0 0 := by
          funext i; simp [Function.update_apply]
        change W 2 (fun i => if i = 0 then (0 : H) else z) = 0
        rw [hupd, MultilinearMap.map_update_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hupd : ∀ χ : H, (fun i : Fin 2 => if i = 0 then χ else z) =
            Function.update (fun _ => z) 0 χ := fun χ => by
          funext i; simp [Function.update_apply]
        calc W2 (x a + ∑ i ∈ s, x i) z
            = W 2 (Function.update (fun _ => z) 0 (x a + ∑ i ∈ s, x i)) := by
              change W 2 (fun i => if i = 0 then x a + ∑ i ∈ s, x i else z) = _; rw [hupd]
          _ = W 2 (Function.update (fun _ => z) 0 (x a)) +
              W 2 (Function.update (fun _ => z) 0 (∑ i ∈ s, x i)) := (W 2).map_update_add _ _ _ _
          _ = W2 (x a) z + W2 (∑ i ∈ s, x i) z := by rw [← hupd, ← hupd]
          _ = W2 (x a) z + ∑ i ∈ s, W2 (x i) z := by rw [ih]
    have hR : ∀ (s : Finset ι) (z : H), W2 z (∑ i ∈ s, y i) = ∑ i ∈ s, W2 z (y i) := by
      intro s z
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have hupd : (fun i : Fin 2 => if i = 0 then z else (0 : H)) =
            Function.update (fun _ : Fin 2 => z) 1 0 := by
          funext i; fin_cases i <;> simp
        change W 2 (fun i => if i = 0 then z else 0) = 0
        rw [hupd, MultilinearMap.map_update_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hupd : ∀ χ : H, (fun i : Fin 2 => if i = 0 then z else χ) =
            Function.update (fun _ => z) 1 χ := fun χ => by
          funext i; fin_cases i <;> simp
        calc W2 z (y a + ∑ i ∈ s, y i)
            = W 2 (Function.update (fun _ => z) 1 (y a + ∑ i ∈ s, y i)) := by
              change W 2 (fun i => if i = 0 then z else y a + ∑ i ∈ s, y i) = _; rw [hupd]
          _ = W 2 (Function.update (fun _ => z) 1 (y a)) +
              W 2 (Function.update (fun _ => z) 1 (∑ i ∈ s, y i)) := (W 2).map_update_add _ _ _ _
          _ = W2 z (y a) + W2 z (∑ i ∈ s, y i) := by rw [← hupd, ← hupd]
          _ = W2 z (y a) + ∑ i ∈ s, W2 z (y i) := by rw [ih]
    rw [hL]
    exact Finset.sum_congr rfl fun i _ => hR _ _
  have hEZ_zero : E {k | gmass k < 2 * m} (W2 ψ φ) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    suffices key : ∀ δ : ℝ, 0 < δ →
        ‖E {k | gmass k < 2 * m} (W2 ψ φ)‖ ^ 2 ≤ δ * (2 * ‖φ‖ ^ 2) by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (sq_nonneg _)
      refine (key (ε / (2 * ‖φ‖ ^ 2 + 1)) (by positivity)).trans ?_
      rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    intro δ hδ
    have hfst : Measurable fun k : GPt => k.1 := by fun_prop
    let ν : Measure ℝ := (μ ψ).map fun k => k.1
    have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
    have hν0 : ∀ x : ℝ, ν {x} = 0 := by
      intro x
      rw [Measure.map_apply hfst (measurableSet_singleton x)]
      have hset : (fun k : GPt => k.1) ⁻¹' {x} = {k : GPt | (k.1, k.2.1) ∈ ({x} ×ˢ Set.univ)} := by
        ext k; simp
      rw [hset]
      have hvol : (volume : Measure (ℝ × ℝ)) ({x} ×ˢ Set.univ) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      have hE0 := (gsteps S).1 ψ (gK1_perp S hψ) ({x} ×ˢ Set.univ)
        ((measurableSet_singleton x).prod MeasurableSet.univ) hvol
      have hto0 : (μ ψ {k : GPt | (k.1, k.2.1) ∈ ({x} ×ˢ Set.univ)}).toReal = 0 := by
        rw [← S.g2a _ (by
          have : {k : GPt | (k.1, k.2.1) ∈ ({x} ×ˢ Set.univ)} = (fun k : GPt => k.1) ⁻¹' {x} :=
            hset.symm
          rw [this]; exact hfst (measurableSet_singleton x)), hE0, norm_zero, zero_pow two_ne_zero]
      exact (ENNReal.toReal_eq_zero_iff _).1 hto0 |>.resolve_right (measure_ne_top _ _)
    -- Finite small-mass partition of ℝ for the atomless measure ν.
    have hδ' : (0 : ENNReal) < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ν (Set.Icc (-(n : ℝ)) n)ᶜ < ENNReal.ofReal δ := by
      have h1 : Tendsto (fun n : ℕ => ν (Set.Icc (-(n : ℝ)) n)ᶜ) atTop
          (nhds (ν (⋂ n : ℕ, (Set.Icc (-(n : ℝ)) n)ᶜ))) := by
        refine tendsto_measure_iInter_atTop
          (fun n => (measurableSet_Icc.compl).nullMeasurableSet) ?_ ⟨0, measure_ne_top _ _⟩
        intro i j hij
        exact Set.compl_subset_compl.2 (Set.Icc_subset_Icc (neg_le_neg (by exact_mod_cast hij))
          (by exact_mod_cast hij))
      have h2 : (⋂ n : ℕ, (Set.Icc (-(n : ℝ)) n)ᶜ) = ∅ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
          not_forall, not_not]
        obtain ⟨k, hk⟩ := exists_nat_ge |x|
        exact ⟨k, abs_le.1 hk⟩
      rw [h2, measure_empty] at h1
      exact (h1.eventually (gt_mem_nhds hδ')).exists
    have hnb : ∀ x : ℝ, ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ ν V < ENNReal.ofReal δ := by
      intro x
      obtain ⟨V, hV, hVo, hVν⟩ := Set.exists_isOpen_lt_of_lt {x} (ENNReal.ofReal δ)
        (by rw [hν0]; exact hδ')
      exact ⟨V, hVo, hV rfl, hVν⟩
    choose V hVo hxV hVν using hnb
    obtain ⟨η, hη, hL⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := -(n : ℝ)) (b := n))
      (c := V) hVo (fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩)
    obtain ⟨M, hM⟩ := exists_nat_gt ((2 * n + 1) / η)
    have hMη : (2 * (n : ℝ) + 1) < M * η := by rwa [div_lt_iff₀ hη] at hM
    let lo : Fin M → ℝ := fun a => -(n : ℝ) + a * η
    let hi : Fin M → ℝ := fun a => -(n : ℝ) + (a + 1) * η
    let A : Option (Fin M) → Set GPt := fun o =>
      o.elim ((fun k : GPt => k.1) ⁻¹' (⋃ a, Set.Ioo (lo a) (hi a))ᶜ)
        fun a => (fun k : GPt => k.1) ⁻¹' Set.Ioo (lo a) (hi a)
    have hrm : MeasurableSet (⋃ a, Set.Ioo (lo a) (hi a))ᶜ :=
      (MeasurableSet.iUnion fun a => measurableSet_Ioo).compl
    have hA : ∀ o, MeasurableSet (A o) := fun o => by
      rcases o with _ | a
      · exact hfst hrm
      · exact hfst measurableSet_Ioo
    have hd : Pairwise (Function.onFun Disjoint A) := by
      rintro (_ | a) (_ | b) hab
      · exact absurd rfl hab
      · exact Set.disjoint_left.2 fun k hk hk' => hk (Set.mem_iUnion.2 ⟨b, hk'⟩)
      · exact Set.disjoint_left.2 fun k hk hk' => hk' (Set.mem_iUnion.2 ⟨a, hk⟩)
      · refine Set.disjoint_left.2 fun k hk hk' => ?_
        have h1 : k.1 ∈ Set.Ioo (lo a) (hi a) := hk
        have h2 : k.1 ∈ Set.Ioo (lo b) (hi b) := hk'
        rcases lt_or_gt_of_ne (fun h => hab (congrArg some (Fin.ext h)) : (a : ℕ) ≠ b) with h | h
        · have : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast h
          nlinarith [h1.2, h2.1]
        · have : ((b : ℕ) : ℝ) + 1 ≤ (a : ℕ) := by exact_mod_cast h
          nlinarith [h1.1, h2.2]
    have hU : (⋃ o, A o) = Set.univ := by
      refine Set.eq_univ_of_forall fun k => ?_
      by_cases hk : k.1 ∈ ⋃ a, Set.Ioo (lo a) (hi a)
      · obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hk
        exact Set.mem_iUnion.2 ⟨some a, ha⟩
      · exact Set.mem_iUnion.2 ⟨none, hk⟩
    have hAδ : ∀ o, ‖E (A o) ψ‖ ^ 2 ≤ δ := by
      intro o
      rw [S.g2a _ (hA o)]
      refine ENNReal.toReal_le_of_le_ofReal hδ.le ?_
      rcases o with _ | a
      · change μ ψ ((fun k : GPt => k.1) ⁻¹' (⋃ a, Set.Ioo (lo a) (hi a))ᶜ) ≤ ENNReal.ofReal δ
        rw [← Measure.map_apply hfst hrm]
        have : NullSingletonClass ν := ⟨hν0⟩
        have hsub : (⋃ a : Fin M, Set.Ioo (lo a) (hi a))ᶜ ⊆
            (Set.Icc (-(n : ℝ)) n)ᶜ ∪ Set.range (fun a : ℕ => -(n : ℝ) + a * η) := by
          intro x hx
          by_contra hcon
          rw [Set.mem_union, not_or, Set.notMem_compl_iff] at hcon
          obtain ⟨hx1, hx2⟩ := hcon
          have h0 : 0 ≤ (x + n) / η := div_nonneg (by linarith [hx1.1]) hη.le
          have hfl := Nat.floor_le h0
          have hlt := Nat.lt_floor_add_one ((x + n) / η)
          rw [le_div_iff₀ hη] at hfl
          rw [div_lt_iff₀ hη] at hlt
          have hMlt : ⌊(x + n) / η⌋₊ < M := by
            have h1 : ((⌊(x + n) / η⌋₊ : ℕ) : ℝ) * η < M * η := by linarith [hx1.2]
            exact_mod_cast lt_of_mul_lt_mul_right h1 hη.le
          refine hx (Set.mem_iUnion.2 ⟨⟨_, hMlt⟩, ?_, ?_⟩)
          · refine lt_of_le_of_ne (by simpa [lo] using (by linarith :
              -(n : ℝ) + (⌊(x + n) / η⌋₊ : ℕ) * η ≤ x)) ?_
            intro heq; exact hx2 ⟨_, heq⟩
          · change x < -(n : ℝ) + ((⌊(x + n) / η⌋₊ : ℕ) + 1) * η; linarith
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        rw [(Set.countable_range _).measure_zero ν, add_zero]
        exact hn.le
      · change μ ψ ((fun k : GPt => k.1) ⁻¹' Set.Ioo (lo a) (hi a)) ≤ ENNReal.ofReal δ
        rw [← Measure.map_apply hfst measurableSet_Ioo]
        by_cases hmem : ∃ y ∈ Set.Icc (-(n : ℝ)) n, y ∈ Set.Ioo (lo a) (hi a)
        · obtain ⟨y, hy, hy'⟩ := hmem
          obtain ⟨i, hi'⟩ := hL y hy
          refine (measure_mono fun z hz => hi' ?_).trans (hVν i).le
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> nlinarith [hz.1, hz.2, hy'.1, hy'.2]
        · push Not at hmem
          exact (measure_mono fun z hz hz' => hmem z hz' hz).trans hn.le
    have hdiag : E {k | gmass k < 2 * m} (W2 ψ φ) =
        E {k | gmass k < 2 * m} (∑ o, W2 (E (A o) ψ) (E (A o) φ)) := by
      have hexp : W2 ψ φ = ∑ o, ∑ o', W2 (E (A o) ψ) (E (A o') φ) := by
        rw [← hW2_sum, hE_sum A hA hd hU ψ, hE_sum A hA hd hU φ]
      rw [hexp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_single o (fun o' _ hne => ?_) (fun ho => absurd (Finset.mem_univ o) ho)
      have hnull := hdisj (hK1_E hψ (hA o)) (hK1_E hφ (hA o')) (hA o) (hA o') (hd hne.symm)
        (by rw [← S.E3 _ _ (hA o) (hA o), Set.inter_self])
        (by rw [← S.E3 _ _ (hA o') (hA o'), Set.inter_self])
      rw [← norm_eq_zero, ← sq_eq_zero_iff, S.g2a _ hZ_meas, hnull, ENNReal.toReal_zero]
    have hEZ_le : ∀ v : H, ‖E {k | gmass k < 2 * m} v‖ ^ 2 ≤ ‖v‖ ^ 2 := fun v => by
      rw [S.g2a _ hZ_meas, ← gtotal S v]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    have hsum_orth : ‖∑ o, W2 (E (A o) ψ) (E (A o) φ)‖ ^ 2 =
        ∑ o, ‖W2 (E (A o) ψ) (E (A o) φ)‖ ^ 2 := by
      refine Complex.ofReal_injective ?_
      have h1 : @inner ℂ H _ (∑ o, W2 (E (A o) ψ) (E (A o) φ))
          (∑ o, W2 (E (A o) ψ) (E (A o) φ)) =
          ∑ o, @inner ℂ H _ (W2 (E (A o) ψ) (E (A o) φ)) (W2 (E (A o) ψ) (E (A o) φ)) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [inner_sum]
        refine Finset.sum_eq_single a (fun b _ hab => ?_) (fun ha => absurd (Finset.mem_univ a) ha)
        rw [hpair _ _ _ _ (hK1_E hψ (hA a)) (hK1_E hφ (hA a))
            (hK1_E hψ (hA b)) (hK1_E hφ (hA b)),
          S.g2b _ _ (hA a) (hA b) (hd hab.symm) ψ ψ,
          S.g2b _ _ (hA a) (hA b) (hd hab.symm) ψ φ]
        ring
      simp only [inner_self_eq_norm_sq_to_K] at h1
      push_cast; exact h1
    have hφ_sum : ∑ o, ‖E (A o) φ‖ ^ 2 = ‖φ‖ ^ 2 := by
      simp_rw [S.g2a _ (hA _)]
      have hbi : (⋃ o ∈ (Finset.univ : Finset (Option (Fin M))), A o) = Set.univ := by
        simpa using hU
      rw [← ENNReal.toReal_sum (fun o _ => measure_ne_top _ _),
        ← measure_biUnion_finset (fun i _ j _ hij => hd hij) (fun i _ => hA i), hbi, gtotal S φ]
    rw [hdiag]
    calc ‖E {k | gmass k < 2 * m} (∑ o, W2 (E (A o) ψ) (E (A o) φ))‖ ^ 2
        ≤ ‖∑ o, W2 (E (A o) ψ) (E (A o) φ)‖ ^ 2 := hEZ_le _
      _ = ∑ o, ‖W2 (E (A o) ψ) (E (A o) φ)‖ ^ 2 := hsum_orth
      _ ≤ ∑ o, 2 * (‖E (A o) ψ‖ ^ 2 * ‖E (A o) φ‖ ^ 2) :=
          Finset.sum_le_sum fun o _ => hnorm_sq_le (hK1_E hψ (hA o)) (hK1_E hφ (hA o))
      _ ≤ ∑ o, 2 * (δ * ‖E (A o) φ‖ ^ 2) :=
          Finset.sum_le_sum fun o _ => by gcongr; exact hAδ o
      _ = δ * (2 * ∑ o, ‖E (A o) φ‖ ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ = δ * (2 * ‖φ‖ ^ 2) := by rw [hφ_sum]
  have hto0 : (μ (W2 ψ φ) {k | gmass k < 2 * m}).toReal = 0 := by
    rw [← S.g2a _ hZ_meas, hEZ_zero, norm_zero, zero_pow two_ne_zero]
  exact (ENNReal.toReal_eq_zero_iff _).1 hto0 |>.resolve_right (measure_ne_top _ _)

end Fock

/-! ### Non-Gaussianity -/

/-- `G3`: the 4-point Wightman Wick identity fails. -/
private theorem gG3
    {P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi}
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    {X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H}
    {S_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ × ℝ) → ℂ}
    {V_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ) → (Fin n → ℂ) → ℂ}
    (hae : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f))
    (hng : ∃ f_ng, GTest f_ng ∧
      let a1 := ∫ ω, ω f_ng ∂P
      let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
      let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
      let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
      a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0)
    (hcum : GCum P)
    (hint : ∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      MeasureTheory.Integrable (fun ω => ∏ i : Fin n, X_bar (f i) ω) P)
    (d2 : ∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℝ)) →
      (∀ i j, i ≠ j →
        Disjoint (tsupport (f i : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (f j : (ℝ × ℝ × ℝ) → ℝ))) →
      ((∫ ω, ∏ i : Fin n, X_bar (f i) ω ∂P : ℝ) : ℂ) =
        ∫ x : Fin n → ℝ × ℝ × ℝ,
          S_fn n x * ∏ i : Fin n, ((f i (x i) : ℝ) : ℂ) ∂MeasureTheory.volume)
    (e1 : ∀ n : ℕ, ContinuousOn (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℂ) => V_fn n p.1 p.2)
      (Set.univ ×ˢ {τ | ∀ i j, i < j → (τ i).im < (τ j).im}))
    (e2 : ∀ (n : ℕ) (x_sp : Fin n → ℝ × ℝ),
      DifferentiableOn ℂ (V_fn n x_sp) {τ | ∀ i j, i < j → (τ i).im < (τ j).im})
    (e3 : ∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℂ) (s : Fin n → ℝ),
      (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℂ)) →
      (∀ i j, i < j → s i < s j) →
      Filter.Tendsto
        (fun ε : ℝ =>
          ∫ x : Fin n → ℝ × ℝ × ℝ,
            V_fn n (fun i => ((x i).1, (x i).2.1))
                (fun l => ((x l).2.2 : ℂ) + ((ε * s l : ℝ) : ℂ) * Complex.I) *
              ∏ l : Fin n, f l (x l) ∂MeasureTheory.volume)
        (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (@inner ℂ H _ (Φ []) (Φ (List.ofFn f)))))
    (e4 : ∀ (n : ℕ) (x : Fin n → ℝ × ℝ × ℝ),
      (∀ i j, i < j → (x i).2.2 < (x j).2.2) →
      S_fn n x = V_fn n (fun i => ((x i).1, (x i).2.1))
        (fun l => (((x l).2.2 : ℝ) : ℂ) * Complex.I)) :
    ∃ f : Fin 4 → SchwartzMap (ℝ × ℝ × ℝ) ℂ,
      let w1 : Fin 4 → ℂ := fun i => @inner ℂ H _ (Φ []) (Φ [f i])
      let w2 : Fin 4 → Fin 4 → ℂ := fun i j_idx => @inner ℂ H _ (Φ []) (Φ [f i, f j_idx])
      let w3 : Fin 4 → Fin 4 → Fin 4 → ℂ := fun i j_idx k_idx =>
        @inner ℂ H _ (Φ []) (Φ [f i, f j_idx, f k_idx])
      let w4 : ℂ := @inner ℂ H _ (Φ []) (Φ [f 0, f 1, f 2, f 3])
      let W2c : Fin 4 → Fin 4 → ℂ := fun i j_idx => w2 i j_idx - w1 i * w1 j_idx
      let W4c : ℂ :=
        w4 - w1 0 * w3 1 2 3 - w1 1 * w3 0 2 3 - w1 2 * w3 0 1 3 - w1 3 * w3 0 1 2 +
        w1 0 * w1 1 * w2 2 3 + w1 0 * w1 2 * w2 1 3 + w1 0 * w1 3 * w2 1 2 +
        w1 1 * w1 2 * w2 0 3 + w1 1 * w1 3 * w2 0 2 + w1 2 * w1 3 * w2 0 1 -
        3 * w1 0 * w1 1 * w1 2 * w1 3
      W4c ≠ W2c 0 1 * W2c 2 3 + W2c 0 2 * W2c 1 3 + W2c 0 3 * W2c 1 2 := by
  by_contra hcon
  have hD5 := sec5_D5_W11_four_point_identity_from_analytic_cont_proof P X_bar Φ S_fn V_fn hint d2
    e1 e2 e3 e4 sec5_D4_holomorphic_zero_of_vertical_limits_zero_proof
    (fun f => by_contra fun hf => hcon ⟨f, hf⟩)
  obtain ⟨f_ng, ht, hne⟩ := hng
  refine hne (hcum f_ng ht fun g hg hord => ?_)
  have hD := hD5 (fun l => (hg l).2.toSchwartzMap (hg l).1) (fun l => (hg l).2) hord
  have hX : ∀ l, X_bar ((hg l).2.toSchwartzMap (hg l).1) =ᵐ[P] fun ω => ω (g l) :=
    fun l => hae _ (hg l).2
  have hm1 : ∀ l, (∫ ω, X_bar ((hg l).2.toSchwartzMap (hg l).1) ω ∂P) = ∫ ω, ω (g l) ∂P :=
    fun l => integral_congr_ae (hX l)
  have hc2 : ∀ i j, (∫ ω, (X_bar ((hg i).2.toSchwartzMap (hg i).1) ω - ∫ ω', ω' (g i) ∂P) *
      (X_bar ((hg j).2.toSchwartzMap (hg j).1) ω - ∫ ω', ω' (g j) ∂P) ∂P) =
      ∫ ω, (ω (g i) - ∫ ω', ω' (g i) ∂P) * (ω (g j) - ∫ ω', ω' (g j) ∂P) ∂P := by
    intro i j
    refine integral_congr_ae ?_
    filter_upwards [hX i, hX j] with ω h1 h2
    rw [h1, h2]
  have h4 : (∫ ω, ∏ l : Fin 4, (X_bar ((hg l).2.toSchwartzMap (hg l).1) ω -
      ∫ ω', ω' (g l) ∂P) ∂P) = ∫ ω, ∏ l : Fin 4, (ω (g l) - ∫ ω', ω' (g l) ∂P) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 hX] with ω h
    exact Finset.prod_congr rfl fun l _ => by rw [h l]
  simp only [hm1, hc2, h4] at hD
  exact hD

/-! ### Assembly -/

/-- The scale premise of Step 9' from the scale and susceptibility inputs. -/
private theorem gscale (reg : Regime) (seq : RegimeSequence reg) (A : ℕ → ℝ)
    (h3 : ∃ (C_A p_plus c_s C_s : ℝ), 0 < C_A ∧ 0 < p_plus ∧ p_plus < 3 / 2 ∧ 0 < c_s ∧ 0 < C_s ∧
      (∀ l : ℕ, 1 ≤ l → 0 < A l) ∧
      (∀ l L : ℕ, 1 ≤ l → l ≤ L → A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) ∧
      (∀ l : ℕ, 1 ≤ l → c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
        seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l)))
    (hth : ∀ u, reg = .thermal u → ∃ (c_χ : ℝ) (k₂ : ℕ), 0 < c_χ ∧
      ∀ k ≥ k₂, c_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ≤ seq.χ k) :
    Filter.Tendsto (fun k => ((seq.R k : ℝ) ^ 2) / seq.S k) Filter.atTop (nhds 0) := by
  obtain ⟨C_A, p_plus, c_s, C_s, hCA, hp0, hp1, hcs, hCs, hA, hratio, hs⟩ := h3
  have hR1 : ∀ k, 1 ≤ seq.R k := fun k => le_trans (by norm_num) (seq.R_ge_three k)
  refine sec5_scale_R_sq_div_S_tendsto_zero_proof seq.R seq.S seq.s_scale A
    (tendsto_natCast_atTop_atTop.comp seq.R_tendsto) hR1 hA ⟨C_A, p_plus, hCA, hp0, hp1, hratio⟩
    ⟨c_s, hcs, fun l hl => (hs l hl).1⟩ ?_
  cases reg with
  | magnetic u hu =>
    exact ⟨1, 0, one_pos, fun k _ => by rw [one_mul, (seq.β_regime k).2]⟩
  | thermal u =>
    obtain ⟨c_χ, k₂, hc, hχ⟩ := hth u rfl
    refine ⟨Real.sqrt c_χ / C_s, k₂, div_pos (Real.sqrt_pos.2 hc) hCs, fun k hk => ?_⟩
    have hS2 := ((seq.β_regime.1 k).2.2.2.2).2
    have hR0 : (0 : ℝ) ≤ (seq.R k : ℝ) ^ 3 := by positivity
    have hA0 := (hA _ (hR1 k)).le
    have hle : Real.sqrt c_χ * (seq.R k : ℝ) ^ 3 * Real.sqrt (A (seq.R k)) ≤ seq.S k := by
      refine le_of_sq_le_sq ?_ (seq.S_pos k).le
      rw [hS2, mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hA0]
      calc c_χ * ((seq.R k : ℝ) ^ 3) ^ 2 * A (seq.R k)
          = (seq.R k : ℝ) ^ 3 * (c_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k)) := by ring
        _ ≤ (seq.R k : ℝ) ^ 3 * seq.χ k := mul_le_mul_of_nonneg_left (hχ k hk) hR0
    calc Real.sqrt c_χ / C_s * seq.s_scale (seq.R k)
        ≤ Real.sqrt c_χ / C_s * (C_s * (seq.R k : ℝ) ^ 3 * Real.sqrt (A (seq.R k))) :=
          mul_le_mul_of_nonneg_left (hs _ (hR1 k)).2 (by positivity)
      _ = Real.sqrt c_χ * (seq.R k : ℝ) ^ 3 * Real.sqrt (A (seq.R k)) := by
          field_simp
      _ ≤ seq.S k := hle

/-- **Master Theorem G: All 10 Numbered Results (Theorems 1.1(a)–(e), 2.1, 3.1, 4.1;
Lemmas 4.2, 4.3, 4.4, 5.2; Propositions 5.3, 5.4) from Cited Inputs `(1)–(8)`, Fröhlich (1974)
Theorem 2.6, the Joint Spectral Theorem (SNAG), and the continuity theorem of Biermé, Durieu and Wang.** -/
public theorem main_results_all_10_from_cited_inputs_Froehlich_and_SNAG_proof
    (reg : Regime) (seq : RegimeSequence reg)
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (A : ℕ → ℝ) :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      (cubePts c r).filter (fun y =>
        |y.1 - c.1| = (r : ℤ) ∨ |y.2.1 - c.2.1| = (r : ℤ) ∨ |y.2.2 - c.2.2| = (r : ℤ))
    let freeCubeGen : ∀ (n : ℕ) (β : ℝ), 0 ≤ β → (↥(cubePts (0, 0, 0) n) → ℝ) →
        FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun _ β hβ h_ext =>
      { J := fun u v =>
          if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
          then β else 0
        h := h_ext
        J_symm := fun u v =>
          congrArg (fun z : ℤ => if z = 1 then β else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
              (abs_sub_comm u.1.2.2 v.1.2.2))
        J_nonneg := fun _ _ => ite_nonneg hβ le_rfl
        J_diag := fun u =>
          (congrArg (fun z : ℤ => if z = 1 then β else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
              ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
            (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
    let freeCubeWithField : ∀ (k n : ℕ), (↥(cubePts (0, 0, 0) n) → ℝ) →
        FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun k n h_ext => freeCubeGen n (seq.β k) (seq.β_pos k).le h_ext
    let freeCubeModel : ∀ (k n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun k n => freeCubeWithField k n (fun _ => seq.h k)
    let condCov : ∀ {V : Type} [Fintype V] [DecidableEq V], FiniteIsingModel V →
        (C : Finset V) → SpinConfig C → (SpinConfig V → ℝ) → (SpinConfig V → ℝ) → ℝ :=
      fun M' C τ f g =>
        M'.condExpect C τ (fun σ => (f σ - M'.condExpect C τ f) * (g σ - M'.condExpect C τ g))
    let lift : ∀ (n : ℕ), Finset (ℤ × ℤ × ℤ) → Finset ↥(cubePts (0, 0, 0) n) :=
      fun _ B => Finset.univ.filter (fun v => v.1 ∈ B)
    let pmDiff : ∀ (β : ℝ), 0 ≤ β → ℝ → ∀ (n : ℕ) (v : ℤ × ℤ × ℤ),
        v ∈ cubePts (0, 0, 0) (n + 1) → ℝ := fun β hβ h_val n v hv1 =>
      let M := freeCubeGen (n + 1) β hβ (fun _ => h_val)
      let F_bd := lift (n + 1) (cubeFaces (0, 0, 0) (n + 1))
      M.condExpect F_bd (fun _ => true) (fun σ => spinVal (σ ⟨v, hv1⟩)) -
      M.condExpect F_bd (fun _ => false) (fun σ => spinVal (σ ⟨v, hv1⟩))
    let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
      Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
        ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
    let sqNorm : (ℤ × ℤ × ℤ) → ℝ := fun v =>
      (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2 : ℝ) ^ 2
    let norm3 : (ℝ × ℝ × ℝ) → ℝ := fun x => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let matApply : Matrix (Fin 3) (Fin 3) ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun O x =>
      (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2,
       O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
       O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)
    let IsEuclMap : ((ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) → Prop := fun T =>
      (∃ a : ℝ × ℝ × ℝ, T = trans3 a) ∨
      T = refl3 ∨
      (∃ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 ∧ O.det = 1 ∧ T = matApply O)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    let pt : ℕ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let ptReal : ℝ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun L i =>
      ((i.1 : ℝ) / L, (i.2.1 : ℝ) / L, (i.2.2 : ℝ) / L)
    let smearInf : ∀ (k : ℕ), ((ℝ × ℝ × ℝ) → ℝ) → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k f σ =>
      (seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    let smearSchwartz : ∀ (k : ℕ), SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ :=
      fun k f σ => (seq.S k)⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    let IsOrderedList : List ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun L =>
      (∀ f ∈ L, IsPosTest f) ∧
      ∀ (i j : Fin L.length), i < j →
        ∀ x ∈ tsupport (L.get i), ∀ y ∈ tsupport (L.get j), x.2.2 < y.2.2
    let Λ₁ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)
    let Λ₂ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k a =>
      k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k =>
      Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let velOf : ℝ → (ℝ × ℝ × ℝ) → ℝ × ℝ := fun lam k =>
      let ω := Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
      (k.1 / ω, k.2.1 / ω)
    let h_rel : ℝ → (ℝ × ℝ × ℝ) → ℝ := fun lam k =>
      k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
    let pkt : ℝ → ((ℝ × ℝ × ℝ) → ℂ) → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun lam fh t x =>
      ∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h_rel lam k - mink k x : ℝ) : ℂ))
        ∂MeasureTheory.volume
    let p_r : ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℝ := fun r g =>
      ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1),
        SchwartzMap.seminorm ℝ a b g
    let q_r : ℕ → SchwartzMap (ℝ × ℝ) ℝ → ℝ := fun r h =>
      ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1),
        SchwartzMap.seminorm ℝ a b h
    let p_c : ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℂ → ℝ := fun J g =>
      ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
        SchwartzMap.seminorm ℂ i j g
    let NC : ∀ n : ℕ, Set (Fin n → ℝ × ℝ × ℝ) := fun _ => {x | Function.Injective x}
    let Ord : ∀ n : ℕ, Set (Fin n → ℝ × ℝ × ℝ) := fun _ =>
      {x | (∀ i, 0 < (x i).2.2) ∧ ∀ i j, i < j → (x i).2.2 < (x j).2.2}
    let OrdTest : ∀ n : ℕ, ((Fin n → ℝ × ℝ × ℝ) → ℂ) → Prop := fun n f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ord n
    let DomD : ∀ n : ℕ, Set (Fin n → ℂ) := fun _ =>
      {τ | ∀ i j, i < j → (τ i).im < (τ j).im}
    let spaceOf : ∀ {n : ℕ}, (Fin n → ℝ × ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun x i =>
      ((x i).1, (x i).2.1)
    -- =========================================================================
    -- CITED INPUTS ONLY (zero of our own intermediate arguments!)
    -- =========================================================================
    -- (1) [DSS, Thm 1.1], Griffiths, and [ADS]: vanishing boundary-pin magnetization difference
    ((∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)),
        pmDiff (seq.β k) (seq.β_pos k).le (seq.h k) n v hv1 ≤
          pmDiff (seq.β k) (seq.β_pos k).le 0 n v hv1) ∧
      (∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)),
        pmDiff (seq.β k) (seq.β_pos k).le 0 n v hv1 ≤
          pmDiff seq.β_c seq.hβc.le 0 n v hv1) ∧
      (∀ v : ℤ × ℤ × ℤ, ∃ m_seq : ℕ → ℝ, Filter.Tendsto m_seq Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, v ∈ cubePts (0, 0, 0) n → ∀ hv1 : v ∈ cubePts (0, 0, 0) (n + 1),
          pmDiff seq.β_c seq.hβc.le 0 n v hv1 ≤ 2 * m_seq n)) →
    -- (2) [DSS, Cor. 1.3]: `0 ≤ Cov ≤ G_c` (unpinned & after any pins) and `Cov ≤ G_β k` in EVERY external field
    ((∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧ G_c (-v) = G_c v) ∧
      (∀ (k n : ℕ) (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
        let M := freeCubeWithField k n h_ext
        (∀ i j : ↥(cubePts (0, 0, 0) n),
          0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1) ∧
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_β k (i.1 - j.1)) ∧
        (∀ (C : Finset ↥(cubePts (0, 0, 0) n)) (τ : SpinConfig C)
          (i j : ↥(cubePts (0, 0, 0) n)),
          0 ≤ condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1)))) →
    -- (3) Scales (`[Huang]`, earlier papers of the same author `[Mag §2]` and `[Therm (1.3)-(1.5)]`) + upper bounds on finite Gaussian sums by `s_r²`
    (∃ (c_G C_G c_A C_A p_minus p_plus c_s C_s : ℝ),
      0 < c_G ∧ 0 < C_G ∧ 0 < c_A ∧ 0 < C_A ∧
      0 < p_minus ∧ p_minus ≤ p_plus ∧ p_plus < 3 / 2 ∧
      0 < c_s ∧ 0 < C_s ∧
      (∀ l : ℕ, 1 ≤ l → 0 < A l ∧ 0 < seq.s_scale l) ∧
      (∀ v : ℤ × ℤ × ℤ,
        let d := max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))
        c_G * A d ≤ G_c v ∧ G_c v ≤ C_G * A d) ∧
      (∀ l L : ℕ, 1 ≤ l → l ≤ L →
        c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
        A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) ∧
      (∀ (r N : ℕ), 1 ≤ r →
        (∑ i ∈ cubePts (0, 0, 0) N, ∑ j ∈ cubePts (0, 0, 0) N,
          Real.exp (-((sqNorm i + sqNorm j) / (r : ℝ) ^ 2)) * G_c (i - j)) ≤
            (seq.s_scale r) ^ 2) ∧
      (∀ l : ℕ, 1 ≤ l →
        c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
        seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l))) →
    -- (4) [Huang, Theorem 1.1] + regime-specific `[Hot]` (earlier paper of the same author, with Kolmogorov extension and Lévy's continuity theorem) or `[Mag]` (earlier paper of the same author)
    (∃ (C_crit c_Φ : ℝ)
      (P_Φ : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P_Φ),
      0 ≤ C_crit ∧ 0 < c_Φ ∧
      (∀ g : (ℝ × ℝ × ℝ) → ℝ, IsTest g → (∀ x, 0 ≤ g x) →
        ∀ L : ℕ, (∀ x : ℝ × ℝ × ℝ, (L : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
          Filter.Tendsto (fun k =>
            (1 / (seq.s_scale (seq.R k)) ^ 2) *
              ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), ∑ j ∈ cubePts (0, 0, 0) (L * seq.R k),
                g (pt (seq.R k) i) * g (pt (seq.R k) j) * G_c (i - j))
            Filter.atTop (nhds (C_crit * I_cont g))) ∧
      (∀ f, IsTest f → (∫ ω, ω f ∂P_Φ) = 0) ∧
      (∀ f g, IsTest f → IsTest g →
        (∫ ω, ω f * ω g ∂P_Φ) =
          c_Φ * ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), f p.1 * g p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume) ∧
      (∀ f, IsTest f → (∀ x, 0 ≤ f x) → (∃ x, 0 < f x) →
        let a2 := ∫ ω, (ω f) ^ 2 ∂P_Φ
        let a4 := ∫ ω, (ω f) ^ 4 ∂P_Φ
        a4 - 3 * a2 ^ 2 < 0) ∧
      (match reg with
      | .thermal _ =>
        -- `[Hot, Prop. 3.3, Thm 7.1, (8.1)]` (earlier paper of the same author)
        (∃ (c_χ C_χ C_hot c_hot : ℝ) (k₂ : ℕ),
          0 < c_χ ∧ 0 < C_χ ∧ 0 < C_hot ∧ 0 < c_hot ∧
          (∀ (k : ℕ) (S_box : Finset (ℤ × ℤ × ℤ)), ∑ v ∈ S_box, G_β k v ≤ seq.χ k) ∧
          (∀ k ≥ k₂,
            c_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ≤ seq.χ k ∧
            seq.χ k ≤ C_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ∧
            ∀ v : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist v 0 →
              G_β k v ≤ C_hot * A (seq.R k) * Real.exp (-c_hot * (eucDist v 0 / (seq.R k : ℝ))))) ∧
        -- `[Hot, Theorem 1.1]` (earlier paper of the same author, in units of `ξ` + short-distance `b^Δ X⁰(f_b) → c_sd Φ(f)`)
        (∃ (P₀ : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
          (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P₀)
          (c_sd : ℝ),
          0 < c_sd ∧
          (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
            (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P₀]
              (fun ω => a * ω f + b * ω g)) ∧
          (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 →
            ∀ f, IsTest f →
              (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P₀) =
                ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀) ∧
          (∀ (μ0 : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
            (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ0 k)) →
            (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
              ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
                ∀ (τ : SpinConfig ↥S),
                  Filter.Tendsto (fun n =>
                    if hS : S ⊆ cubePts (0, 0, 0) n then
                      ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                          ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                        (freeCubeWithField k n (fun _ => 0)).prob σ
                    else 0)
                    Filter.atTop (nhds ((μ0 k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) →
            ∀ f, IsTest f →
              let smearXi : ∀ k : ℕ, ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k σ =>
                (Real.sqrt (seq.χ k * (seq.ξ k) ^ 3))⁻¹ *
                  ∑ᶠ i : ℤ × ℤ × ℤ, f (ptReal (seq.ξ k) i) * spinVal (σ i)
              Filter.Tendsto
                (fun k => ∫ σ, Complex.exp (Complex.I * (smearXi k σ : ℂ)) ∂(μ0 k))
                Filter.atTop (nhds (∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀))) ∧
          (∀ f, IsTest f → ∀ (b : ℕ → ℝ), (∀ n, 0 < b n) → Filter.Tendsto b Filter.atTop (nhds 0) →
            let fb : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun n x =>
              (b n) ^ (-3 : ℤ) * f (x.1 / b n, x.2.1 / b n, x.2.2 / b n)
            Filter.Tendsto
              (fun n => ∫ ω, Complex.exp (Complex.I * (((b n) ^ Δ * ω (fb n) : ℝ) : ℂ)) ∂P₀)
              Filter.atTop
              (nhds (∫ ω, Complex.exp (Complex.I * ((c_sd * ω f : ℝ) : ℂ)) ∂P_Φ)))) ∧
        -- Named outside input: Kolmogorov extension with Lévy's continuity theorem (continuity at 0)
        (∀ (φ_lim : ((ℝ × ℝ × ℝ) → ℝ) → ℂ)
          (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
          (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)) →
          (∀ f, IsTest f → Filter.Tendsto
            (fun k => ∫ σ, Complex.exp (Complex.I * (smearInf k f σ : ℂ)) ∂(μ k))
            Filter.atTop (nhds (φ_lim f))) →
          (∃ C : ℝ, ∀ f, IsTest f →
            ‖φ_lim f - 1‖ ≤ C * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
              ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume)) →
          ∃ (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
            (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P),
            (∀ f, ¬ IsTest f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧
            (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
                (fun ω => a * ω f + b * ω g)) ∧
            (∀ f, IsTest f → ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P = φ_lim f))
      | .magnetic _ _ =>
        -- `[Mag, Theorems 1.1 & 1.2, (1.3), (2.3), proof of Theorem 1.1]` (earlier paper of the same author)
        (∀ (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
          (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)) →
          (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
            ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
              ∀ (τ : SpinConfig ↥S),
                Filter.Tendsto (fun n =>
                  if hS : S ⊆ cubePts (0, 0, 0) n then
                    ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                        ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                      (freeCubeModel k n).prob σ
                  else 0)
                  Filter.atTop (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) →
          (∃ (C_mag c_mag c_lo : ℝ) (k₂ : ℕ),
            0 < C_mag ∧ 0 < c_mag ∧ 0 < c_lo ∧
            ∀ k ≥ k₂,
              (∀ i : ℤ × ℤ × ℤ,
                |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_mag * seq.S k / (seq.R k : ℝ) ^ 3) ∧
              (∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist i j →
                4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                  (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤
                  C_mag * A (seq.R k) * Real.exp (-c_mag * (eucDist i j / (seq.R k : ℝ)))) ∧
              (∀ i j : ℤ × ℤ × ℤ,
                norm3 (pt (seq.R k) i - (0, 0, -2)) ≤ 1 / 2 →
                norm3 (pt (seq.R k) j - (0, 0, 2)) ≤ 1 / 2 →
                c_lo * A (seq.R k) ≤
                  4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                    (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal))) ∧
          (∃ (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
            (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P),
            (∀ f, ¬ IsTest f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧
            (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
                (fun ω => a * ω f + b * ω g)) ∧
            (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
              ∀ t : Fin d → ℝ,
                Filter.Tendsto
                  (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearInf k (g l) σ : ℝ) : ℂ)) ∂(μ k))
                  Filter.atTop
                  (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) ∧
            (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 →
              ∀ f, IsTest f →
                (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P) =
                  ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P) ∧
            (∃ f_ng, IsTest f_ng ∧
              let a1 := ∫ ω, ω f_ng ∂P
              let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
              let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
              let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
              a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0))))) →
    -- (5) Thermal: [Hot, Prop. 3.3 and Thm 7.1], with stability as in [Therm, (1.5)] (earlier papers of the same author): at every small
    -- tolerance the first loss N is at least a constant times ξ. Magnetic axis: β_k = β_c.
    (match reg with
     | .thermal _ =>
       ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
         ∃ (c_N : ℝ) (k_δ : ℕ), 0 < c_N ∧
           ∀ k ≥ k_δ, ∃ N : ℕ, c_N * seq.ξ k ≤ (N : ℝ) ∧
             ∀ v : ℤ × ℤ × ℤ,
               let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
               1 ≤ d → d < N → 0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d
     | .magnetic _ _ => ∀ (k : ℕ) (v : ℤ × ℤ × ℤ), G_β k v = G_c v) →
    -- (6) `[Therm, Lemma 2.3]` as printed (earlier paper of the same author)
    (∃ L : ℕ, 1 ≤ L ∧
      ∀ a₀ : ℝ, 0 < a₀ → ∃ (δ K M_win : ℝ), 0 < δ ∧ 0 < K ∧ 1 ≤ M_win ∧
        ∀ (k n a : ℕ) (z : ℤ × ℤ × ℤ), 1 ≤ a →
          (∀ v : ℤ × ℤ × ℤ,
            let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
            1 ≤ d → (d : ℝ) ≤ M_win * ((L * a : ℕ) : ℝ) →
            0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d) →
          cubePts z (4 * L * a) ⊆ cubePts (0, 0, 0) n →
          ∀ (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
            (∀ v : ↥(cubePts (0, 0, 0) n), v.1 ∈ cubePts z (L * a) → h_ext v = 0) →
            let M₀ := freeCubeWithField k n h_ext
            let B : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z a)
            let LB : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z (L * a))
            let Z_B : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ :=
              fun σ => (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt (A a))
            ∀ F : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ, Monotone F →
              (∀ σ₁ σ₂, (∀ v, v ∉ LB → σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
              M₀.pinOsc F B ≤ a₀ * M₀.pinOsc F LB + K * M₀.cov F Z_B) →
    -- (7) `[Huang, Corollary 14.10]` general ratio bound `κ ↦ c_H κ` on `M_{k,n}`
    (∃ c_H : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → 1 ≤ c_H κ) ∧
      ∀ (k n : ℕ) (κ : ℝ), 0 < κ →
        let M := freeCubeModel k n
        ∀ (D S : Finset ↥(cubePts (0, 0, 0) n)), Disjoint D S →
          (∀ u ∈ D, ∀ u' ∈ D, ∀ x ∈ D, ∀ y ∈ S, eucDist u.1 u'.1 ≤ κ * eucDist x.1 y.1) →
          ∀ (e : Bool) (η : SpinConfig S),
            M.condExpect S η
              (fun σ => if ∀ v : D, σ v.1 = e then
                (∑ ρ' ∈ pinConfigs D (fun _ => e), M.prob ρ')⁻¹ else 0) ≤ c_H κ) →
    -- (8) `[Huang, Corollary 14.10]` two-sided pinned ratio bound on `Q_{4 R_k}(0)`
    (let freeCubeAt : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ), FiniteIsingModel ↥(cubePts x r) := fun k _ _ =>
       { J := fun u v =>
           if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
           then seq.β k else 0
         h := fun _ => seq.h k
         J_symm := fun u v =>
           congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b)
               (congrArg₂ (fun a b : ℤ => a + b)
                 (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
               (abs_sub_comm u.1.2.2 v.1.2.2))
         J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
         J_diag := fun u =>
           (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b)
               (congrArg₂ (fun a b : ℤ => a + b)
                 ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                 ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
               ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
             (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
     ∃ (c_lo c_hi : ℝ) (k_H : ℕ), 0 < c_lo ∧ 0 < c_hi ∧
       ∀ k : ℕ, k_H ≤ k →
         let M4 := freeCubeAt k (0, 0, 0) (4 * seq.R k)
         let S : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k)) :=
           (Finset.univ : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))).filter
             (fun u => u.1 ∈ cubeFaces (0, 0, 0) (4 * seq.R k))
         ∀ (D C : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))),
           D.Nonempty → (∀ u ∈ D, u.1 ∈ cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
           ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
             let indD : SpinConfig ↥(cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
               fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
             let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
             c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧
             M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD) →
    -- =========================================================================
    -- PRINTED INPUT 1: Fröhlich (1974), Theorem 2.6 with its Remark
    -- (Osterwalder-Schrader / Wightman reconstruction with construction; no gap or unique vacuum)
    -- =========================================================================
    (∀ (Q : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi Q]
      (X : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ),
      let L : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
        fun f => ∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂Q
      -- H0 random field
      (∀ f, AEMeasurable (X f) Q) →
      (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
        X (a • f + b • g) =ᵐ[Q] fun ω => a * X f ω + b * X g ω) →
      -- H1 regularity (OS moment growth)
      (∃ (r : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
        MeasureTheory.Integrable (fun ω => ∏ i : Fin n, X (f i) ω) Q ∧
        |∫ ω, ∏ i : Fin n, X (f i) ω ∂Q| ≤
          C ^ n * Real.sqrt (Nat.factorial n : ℝ) * ∏ i : Fin n, p_r r (f i)) →
      -- Axiom A: Euclidean invariance of L
      (∀ T, IsEuclMap T → ∀ (f f' : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
        (∀ x, f' x = f (T x)) → L f' = L f) →
      -- Axiom B: Reflection positivity on {t ≥ 0}
      (∀ (n : ℕ) (f f_refl : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (c : Fin n → ℂ),
        (∀ i, tsupport (f i : (ℝ × ℝ × ℝ) → ℝ) ⊆ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2}) →
        (∀ i x, f_refl i x = f i (refl3 x)) →
        0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * L (f j - f_refl i)).re) →
      -- Axiom C1: Time-slice L¹ bound on the two-point function
      (∀ h₁ h₂ : SchwartzMap (ℝ × ℝ) ℝ, ∃ C : ℝ,
        ∀ α β : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α →
          ContDiff ℝ (⊤ : ℕ∞) β → HasCompactSupport β →
          ∀ F₁ F₂ : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
            (∀ x : ℝ × ℝ × ℝ, F₁ x = h₁ (x.1, x.2.1) * α x.2.2) →
            (∀ x : ℝ × ℝ × ℝ, F₂ x = h₂ (x.1, x.2.1) * β x.2.2) →
            |∫ ω, X F₁ ω * X F₂ ω ∂Q| ≤
              C * (∫ t : ℝ, |α t| ∂MeasureTheory.volume) * (∫ t : ℝ, |β t| ∂MeasureTheory.volume)) →
      -- Axiom C2: Exponential slab bound
      (∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
        (∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1) ∧
        (∀ t : ℝ, g (-t) = g t) ∧
        (∀ t : ℝ, 1 ≤ |t| → g t = 0) ∧
        (∀ t : ℝ, |t| ≤ 1 / 2 → g t = 1) ∧
        ∃ (r : ℕ) (A_f c_f : ℝ), 0 < A_f ∧
          ∀ h : SchwartzMap (ℝ × ℝ) ℝ, A_f * q_r r h ≤ 1 →
            ∃ K : ℝ, ∀ T : ℝ, 0 ≤ T →
              ∀ F : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
                (∀ x : ℝ × ℝ × ℝ,
                  F x = h (x.1, x.2.1) * (if |x.2.2| ≤ T then 1 else g (|x.2.2| - T))) →
                MeasureTheory.Integrable (fun ω => Real.exp (X F ω)) Q ∧
                MeasureTheory.Integrable (fun ω => Real.exp (-X F ω)) Q ∧
                (∫ ω, Real.exp (X F ω) ∂Q) ≤ K * Real.exp (c_f * T) ∧
                (∫ ω, Real.exp (-X F ω) ∂Q) ≤ K * Real.exp (c_f * T)) →
      -- Conclusion of Fröhlich Theorem 2.6 + Remark: Wightman axioms (minus unique vacuum/gap),
      -- R_t = exp(-tH), OS Hilbert space construction, Schwinger functions & analytic continuation
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
        (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
        (B₁ B₂ : ℝ → (H →L[ℂ] H))
        (R_t : ℝ → (H →L[ℂ] H))
        (P_ord : ∀ n : ℕ, ((Fin n → ℝ × ℝ × ℝ) → ℂ) → H)
        (S_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ × ℝ) → ℂ)
        (V_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ) → (Fin n → ℂ) → ℂ),
        -- (a1) W1, W3, W4, W5, W6, W7
        (∀ (P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b : ℂ)
          (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
          Φ (P ++ (a • f + b • g) :: Q') = a • Φ (P ++ f :: Q') + b • Φ (P ++ g :: Q')) ∧
        ‖Φ []‖ = 1 ∧
        (∀ f f_c : SchwartzMap (ℝ × ℝ × ℝ) ℂ, (∀ x, f_c x = star (f x)) →
          ∀ P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            @inner ℂ H _ (Φ P) (Φ (f :: Q')) = @inner ℂ H _ (Φ (f_c :: P)) (Φ Q')) ∧
        closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ ∧
        (∀ (P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
          (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
            (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
          Φ (P ++ f :: g :: Q') = Φ (P ++ g :: f :: Q')) ∧
        U (0, 0, 0) = ContinuousLinearMap.id ℂ H ∧
        (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) ∧
        (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) ∧
        (∀ ψ, Continuous (fun a => U a ψ)) ∧
        (∀ a (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
          (∀ f x, T f x = f (x - a)) → ∀ L', U a (Φ L') = Φ (L'.map T)) ∧
        (B₁ 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B₁ (η + η') ψ = B₁ η (B₁ η' ψ)) ∧
         (∀ η ψ, ‖B₁ η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B₁ η ψ)) ∧
         (∀ η a ψ, B₁ η (U a ψ) = U (Λ₁ η a) (B₁ η ψ)) ∧
         (∀ η (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
           (∀ f x, T f x = f (Λ₁ (-η) x)) → ∀ L', B₁ η (Φ L') = Φ (L'.map T))) ∧
        (B₂ 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B₂ (η + η') ψ = B₂ η (B₂ η' ψ)) ∧
         (∀ η ψ, ‖B₂ η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B₂ η ψ)) ∧
         (∀ η a ψ, B₂ η (U a ψ) = U (Λ₂ η a) (B₂ η ψ)) ∧
         (∀ η (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
           (∀ f x, T f x = f (Λ₂ (-η) x)) → ∀ L', B₂ η (Φ L') = Φ (L'.map T))) ∧
        -- (a2) Vacuum expectation values are tempered
        (∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
          L'.length = n → ‖@inner ℂ H _ (Φ []) (Φ L')‖ ≤ C * (L'.map (p_c J)).prod) ∧
        -- (a3) Spectrum in closed forward cone
        (∀ (ψ : H) (ν : MeasureTheory.Measure (ℝ × ℝ × ℝ)),
          MeasureTheory.IsFiniteMeasure ν →
          (∀ a, @inner ℂ H _ ψ (U a ψ) =
            ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂ν) →
          ν {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) ∧
        -- (b) R_t = exp(-t H)
        (∀ (ψ : H) (ν : MeasureTheory.Measure (ℝ × ℝ × ℝ)),
          MeasureTheory.IsFiniteMeasure ν →
          (∀ a, @inner ℂ H _ ψ (U a ψ) =
            ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂ν) →
          ∀ t : ℝ, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
            ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂ν : ℝ) : ℂ)) ∧
        -- (c0–c5, including c2_cont) Reconstruction on the ordered tests and continuity
        P_ord 0 (fun _ => (1 : ℂ)) = Φ [] ∧
        (∀ (n : ℕ) (a b : ℂ) (f g : (Fin n → ℝ × ℝ × ℝ) → ℂ),
          OrdTest n f → OrdTest n g →
          P_ord n (fun x => a * f x + b * g x) = a • P_ord n f + b • P_ord n g) ∧
        closure (Submodule.span ℂ {v : H | ∃ (n : ℕ) (f : SchwartzMap (Fin n → ℝ × ℝ × ℝ) ℂ),
          (∀ x, x ∉ Ord n → f x = 0) ∧ v = P_ord n f} : Set H) = Set.univ ∧
        (∀ n : ℕ, ContinuousOn (fun f : SchwartzMap (Fin n → ℝ × ℝ × ℝ) ℂ => P_ord n f)
          {f | ∀ x, x ∉ Ord n → f x = 0}) ∧
        (∀ (k n : ℕ) (g : (Fin k → ℝ × ℝ × ℝ) → ℂ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ),
          OrdTest k g → OrdTest n f →
          @inner ℂ H _ (P_ord k g) (P_ord n f) =
            ∫ y : Fin k → ℝ × ℝ × ℝ, ∫ x : Fin n → ℝ × ℝ × ℝ,
              star (g y) * f x * S_fn (k + n) (Fin.append (fun i => refl3 (y i)) x)
                ∂MeasureTheory.volume ∂MeasureTheory.volume) ∧
        (∀ (t : ℝ), 0 ≤ t → ∀ (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f →
          R_t t (P_ord n f) = P_ord n (fun x => f (fun i => trans3 (0, 0, t) (x i)))) ∧
        (∀ (a : ℝ × ℝ) (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f →
          U (a.1, a.2, 0) (P_ord n f) = P_ord n (fun x => f (fun i => trans3 (a.1, a.2, 0) (x i)))) ∧
        -- (d1-d2) Continuous Schwinger functions away from coincident points
        (∀ n : ℕ, ContinuousOn (S_fn n) (NC n)) ∧
        (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℝ)) →
          (∀ i j, i ≠ j → Disjoint (tsupport (f i : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (f j : (ℝ × ℝ × ℝ) → ℝ))) →
          ((∫ ω, ∏ i : Fin n, X (f i) ω ∂Q : ℝ) : ℂ) =
            ∫ x : Fin n → ℝ × ℝ × ℝ,
              S_fn n x * ∏ i : Fin n, ((f i (x i) : ℝ) : ℂ) ∂MeasureTheory.volume) ∧
        -- (e1–e4) Analytic continuation and identification at imaginary ordered times
        (∀ n : ℕ, ContinuousOn (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℂ) => V_fn n p.1 p.2)
          (Set.univ ×ˢ DomD n)) ∧
        (∀ (n : ℕ) (x_sp : Fin n → ℝ × ℝ), DifferentiableOn ℂ (V_fn n x_sp) (DomD n)) ∧
        (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℂ) (s : Fin n → ℝ),
          (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℂ)) →
          (∀ i j, i < j → s i < s j) →
          Filter.Tendsto
            (fun ε : ℝ =>
              ∫ x : Fin n → ℝ × ℝ × ℝ,
                V_fn n (spaceOf x) (fun l => ((x l).2.2 : ℂ) + ((ε * s l : ℝ) : ℂ) * Complex.I) *
                  ∏ l : Fin n, f l (x l) ∂MeasureTheory.volume)
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
            (nhds (@inner ℂ H _ (Φ []) (Φ (List.ofFn f))))) ∧
        (∀ (n : ℕ) (x : Fin n → ℝ × ℝ × ℝ),
          (∀ i j, i < j → (x i).2.2 < (x j).2.2) →
          S_fn n x = V_fn n (spaceOf x) (fun l => (((x l).2.2 : ℝ) : ℂ) * Complex.I))) →
    -- PRINTED INPUT 2 (SNAG): Joint spectral theorem for unitary ℝ³ reps
    -- =========================================================================
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)),
      U (0, 0, 0) = ContinuousLinearMap.id ℂ H →
      (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) →
      (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) →
      (∀ ψ, Continuous (fun a => U a ψ)) →
      ∃ (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
        (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
        (_ : ∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)),
        (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) ∧
        (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)) ∧
        (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)) ∧
        (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
          ∫ k : ℝ × ℝ × ℝ,
            Complex.exp (Complex.I * ((k.1 * a.1 + k.2.1 * a.2.1 + k.2.2 * a.2.2 : ℝ) : ℂ))
              ∂(μ ψ))) →
    -- =========================================================================
    -- PRINTED INPUT 3: Biermé–Durieu–Wang (arXiv:1706.09326v1), Theorem 2.3
    -- (Lévy's continuity theorem on S'(ℝ³) in the strong dual topology)
    -- =========================================================================
    (letI : MeasurableSpace (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) := borel _
     ∀ (ν_seq : ℕ → MeasureTheory.Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
       [∀ k, MeasureTheory.IsProbabilityMeasure (ν_seq k)]
       (L_fn : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ),
       (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
         Filter.Tendsto
           (fun k => ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ,
             Complex.exp (Complex.I * (T f : ℂ)) ∂(ν_seq k))
           Filter.atTop (nhds (L_fn f))) →
       ContinuousAt L_fn 0 →
       ∃ (ν : MeasureTheory.Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
         (_ : MeasureTheory.IsProbabilityMeasure ν),
         (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
           ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ,
             Complex.exp (Complex.I * (T f : ℂ)) ∂ν = L_fn f) ∧
         ∀ (φ : BoundedContinuousFunction (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) ℝ),
           Filter.Tendsto
             (fun k => ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂(ν_seq k))
             Filter.atTop
             (nhds (∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂ν))) →
    -- =========================================================================
    ∃ (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
      (_ : ∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k))
      (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P)
      (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
      (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
      (_ : CompleteSpace H_OS)
      (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
      (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
      (m : ℝ),
      -- PART I-0: Free-cube 3D Ising thermodynamic limit defining `μ k`
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
        ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
          ∀ (τ : SpinConfig ↥S),
            Filter.Tendsto (fun n =>
              if hS : S ⊆ cubePts (0, 0, 0) n then
                ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                    ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                  (freeCubeModel k n).prob σ
              else 0)
              Filter.atTop (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) ∧
      -- PART I: Theorem 2.1 (all Schwartz tests, exponential integrability, symmetries, non-Gaussianity, sharp gap `m`)
      ((∀ f, AEMeasurable (X_bar f) P) ∧
        (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
          HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
          X_bar f =ᵐ[P] (fun ω => ω f)) ∧
        (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) ∧
        (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ),
          Filter.Tendsto
            (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearSchwartz k (g l) σ : ℝ) : ℂ)) ∂(μ k))
            Filter.atTop
            (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P))) ∧
        (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          Filter.Tendsto
            (fun k => ∫ σ, ∏ l : Fin d, smearSchwartz k (g l) σ ∂(μ k))
            Filter.atTop
            (nhds (∫ ω, ∏ l : Fin d, X_bar (g l) ω ∂P))) ∧
        (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧
          ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
            (∀ a : ℝ, MeasureTheory.Integrable
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
            Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
              C_proxy * I_cont (fun x => |f x|) ∧
            (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
              C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
            (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) ∧
        (∀ (T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)), IsEuclMap T →
          ∀ (f f' : SchwartzMap (ℝ × ℝ × ℝ) ℝ), (∀ x, f' x = f (T x)) →
            (∫ ω, Complex.exp (Complex.I * (X_bar f' ω : ℂ)) ∂P) =
              ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P) ∧
        @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
          MeasurableSpace.pi MeasurableSpace.pi ϑ P P ∧
        (∀ a : ℝ × ℝ × ℝ,
          @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
            MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) ∧
        (∃ f_ng, IsTest f_ng ∧
          let a1 := ∫ ω, ω f_ng ∂P
          let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
          let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
          let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
          a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0) ∧
        (let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
            (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
            (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
            ∀ ω, G ω = F (fun l => ω (f l))}
         let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
         let oneVec : H_OS := ι (fun _ => (1 : ℂ))
         let iVec : H_OS := ι (fun _ => Complex.I)
         let Centered : Set H_OS :=
          {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
         let R_centered : Set ℝ :=
          {r : ℝ | ∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t → ‖S_semi t v‖ ≤ Real.exp (-r * t) * ‖v‖}
         let R_linear : Set ℝ :=
          {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
            ‖S_semi t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
         closure (ι '' 𝒜_cyl) = Set.univ ∧
         (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
           @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) ∧
         S_semi 0 = ContinuousLinearMap.id ℝ H_OS ∧
         (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S_semi t u)) ∧
         (∀ u : H_OS, ContinuousOn (fun t : ℝ => S_semi t u) (Set.Ici 0)) ∧
         0 < m ∧ BddAbove R_centered ∧ m = sSup R_centered ∧
         (∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t →
           ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖ ∧
           @inner ℝ H_OS _ v (S_semi t v) ≤ Real.exp (-m * t) * ‖v‖ ^ 2) ∧
         (∀ u : H_OS, (∃ t : ℝ, 0 < t ∧ S_semi t u = u) → ∃ a b : ℝ, u = a • oneVec + b • iVec) ∧
         BddAbove R_linear ∧ sSup R_linear = m)) ∧
      -- PART I-b: Theorem 2.1 Lévy–Fernique continuity hypotheses on 𝒮(ℝ³)
      (let L_char : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
         fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
       (∀ (k : ℕ) (σ_spin : (ℤ × ℤ × ℤ) → Bool),
         ∃ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, ∀ f, T f = smearSchwartz k f σ_spin) ∧
       (∀ (k : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ), Measurable (smearSchwartz k f)) ∧
       (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
         Filter.Tendsto
           (fun k => ∫ σ_spin, Complex.exp (Complex.I * (smearSchwartz k f σ_spin : ℂ)) ∂(μ k))
           Filter.atTop (nhds (L_char f))) ∧
       (∃ C : ℝ, ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
         ‖L_char f - 1‖ ≤ C * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
           ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume)) ∧
       ContinuousAt L_char 0) ∧
      -- PART I-c: Theorem 2.1 convergence in law on S'(ℝ³) (strong dual topology, Borel σ-field)
      (letI : MeasurableSpace (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) := borel _
       let L_char : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
         fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
       ∃ (fieldDist : ℕ → ((ℤ × ℤ × ℤ) → Bool) → (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
         (ν : MeasureTheory.Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
         (_ : MeasureTheory.IsProbabilityMeasure ν),
         (∀ k, Continuous (fieldDist k)) ∧
         (∀ k σ f, fieldDist k σ f = smearSchwartz k f σ) ∧
         (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
           ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ,
             Complex.exp (Complex.I * (T f : ℂ)) ∂ν = L_char f) ∧
         ∀ (φ : BoundedContinuousFunction (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) ℝ),
           Filter.Tendsto
             (fun k => ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T
               ∂(MeasureTheory.Measure.map (fieldDist k) (μ k)))
             Filter.atTop
             (nhds (∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂ν))) ∧
      -- PART II: Theorem 3.1 (every `b > 0`, every `0 < ν < m`, finite or infinite measurable exterior `D`)
      (let EventB_b : ℝ → ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun b R x =>
         {A | ∃ Af : Finset (SpinConfig ↥(cubePts x (Nat.ceil (b * (R : ℝ))))),
           A = {σ | (fun v : ↥(cubePts x (Nat.ceil (b * (R : ℝ)))) => σ v.1) ∈ Af}}
       let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
         {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
           (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
             ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
           D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
       ∀ (b ν : ℝ), 0 < b → 0 < ν → ν < m →
         ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
           ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
             ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
               A ∈ EventB_b b (seq.R k) x →
               @MeasurableSet ((ℤ × ℤ × ℤ) → Bool)
                 (MeasurableSpace.generateFrom (FinCylU_Z3 (seq.R k) d x)) D →
               0 < (μ k A).toReal → 0 < (μ k D).toReal →
               0 < (μ k (A ∩ D)).toReal ∧
               |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
                 C * Real.exp (-ν * d)) ∧
      -- PART III: Theorem 4.1, Lemma 4.2, Lemma 4.3, and Lemma 4.4 (for the SAME `μ` and `m`)
      (∃ (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
            (torusConfig_card_pos seq k w1 w2 hw1 hw2))
        (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
        (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ),
        (∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
            (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2)) ∧
        (∃ K : ℕ, ∃ c : ℝ, ∃ w0 k0 : ℕ, 1 ≤ K ∧ 0 < c ∧
          ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2), w0 ≤ w → k0 ≤ k →
            let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
            lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
            ∀ t : ℝ, (lw : ℝ) ≤ t →
              0 ≤ (spec k w1 w2 hw1 hw2).traceAt t - 1 ∧
              (spec k w1 w2 hw1 hw2).traceAt t - 1 ≤ Real.exp (-c * t)) ∧
        (∀ γ : ℝ, 0 < γ → γ < m →
          ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
            (spec k w w hw hw).HasGapAtLeast γ) ∧
        (∀ y : ℝ, 0 < y → y < 2 * m →
          ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
            ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
              ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
                C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
        (∃ C c : ℝ, ∃ k0 w0 : ℕ, 0 < C ∧ 0 < c ∧
          ∀ (k w : ℕ), k0 ≤ k → ∀ (hw : max w0 100 ≤ w),
            let R := seq.R k
            let hw1 : 1 ≤ w :=
              Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w0 100) hw))
            letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
            let N : ℕ := w * R
            let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
              (seq.β k) (seq.h k) (seq.β_pos k).le
            let P_tr := markovKernelOfPerron (torusTransferMatrix w w R (seq.β k) (seq.h k))
              (perron k w w hw1 hw1) (perronVec k w w hw1 hw1)
            let π := stationaryLawOfPerron (perronVec k w w hw1 hw1)
            let r_A : ℕ := (7 * w * R) / 20
            let r_B : ℕ := (9 * w * R) / 20
            let k_off : ℕ := N - 2 * r_B - 2
            ∀ (x : ℤ × ℤ × ℤ) (f : SpinConfig ↥(cubePts x r_A) → ℝ) (B_f : ℝ),
              (∀ τ, |f τ| ≤ B_f) →
              let emb_A : ↥(cubePts x r_A) → TorusBox w w w R := fun u =>
                (((u.1.1 - x.1 : ℤ) : ZMod N),
                 ((u.1.2.1 - x.2.1 : ℤ) : ZMod N),
                 ((u.1.2.2 - x.2.2 : ℤ) : ZMod N))
              let emb_A_cyl : ↥(cubePts x r_A) → Fin N × TorusRow w w R := fun u =>
                (Fin.ofNat N (k_off + Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ))),
                 (((u.1.1 - x.1 : ℤ) : ZMod N), ((u.1.2.1 - x.2.1 : ℤ) : ZMod N)))
              let E_cyl : ℝ :=
                ∑ s : Fin N → SpinConfig (TorusRow w w R),
                  (π (s (Fin.ofNat N 0)) *
                    ∏ j : Fin (N - 1), P_tr (s (Fin.ofNat N j.1)) (s (Fin.ofNat N (j.1 + 1)))) *
                  f (fun u => s (emb_A_cyl u).1 (emb_A_cyl u).2)
              let E_cube : ℝ := M0.expect (fun σ => f (fun u => σ (emb_A u)))
              let E_bulk : ℝ :=
                ∑ τ : SpinConfig ↥(cubePts x r_A),
                  (μ k {σ | ∀ u : ↥(cubePts x r_A), σ u.1 = τ u}).toReal * f τ
              |E_cyl - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f ∧
              |E_cube - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f)) ∧
      -- =======================================================================
      -- PART IV: Theorem 1.1(a)-(e), Lemma 5.2, Proposition 5.3, Proposition 5.4
      -- Clauses G1 to G9 on the SAME shared (P, X_bar, H_OS, ι, S_semi, m)
      -- =======================================================================
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
        (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
        (B₁ B₂ : ℝ → (H →L[ℂ] H))
        (R_t : ℝ → (H →L[ℂ] H))
        (p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H)
        (S_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ × ℝ) → ℂ)
        (V_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ) → (Fin n → ℂ) → ℂ)
        (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
        (μ_spec : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
        (_ : ∀ ψ, MeasureTheory.IsFiniteMeasure (μ_spec ψ))
        (j : H →L[ℝ] H_OS),
        let Ω : H := Φ []
        let K₁ : Set H := {ψ | μ_spec ψ {k | ¬ (0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m)} = 0}
        let K_m : Set H := {ψ | μ_spec ψ {k | ¬ (0 < k.2.2 ∧ mass k = m)} = 0}
        let MultFam : ∀ n : ℕ, (Fin n → H) → Set ℝ → Prop := fun n ψ S =>
          (∀ i : Fin n, @inner ℂ H _ Ω (ψ i) = 0 ∧ ψ i ≠ 0 ∧ μ_spec (ψ i) {k | mass k ∉ S} = 0) ∧
          (∀ i j_idx : Fin n, μ_spec (ψ i) = μ_spec (ψ j_idx)) ∧
          (∀ i j_idx : Fin n, i ≠ j_idx → ∀ a : ℝ × ℝ × ℝ, @inner ℂ H _ (ψ i) (U a (ψ j_idx)) = 0)
        let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
            (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
            (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
            ∀ ω, G ω = F (fun l => ω (f l))}
        let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
        let oneVec : H_OS := ι (fun _ => (1 : ℂ))
        -- G1: Local scalar Wightman theory (W1-W9), link to X_bar (d1-d2, e1-e4),
        -- unique vacuum, and isometric bijection j : H -> H_OS (H = H_OS)
        ((∀ (P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b : ℂ)
            (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            Φ (P' ++ (a • f + b • g) :: Q') = a • Φ (P' ++ f :: Q') + b • Φ (P' ++ g :: Q')) ∧
          (∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            L'.length = n → ‖Φ L'‖ ≤ C * (L'.map (p_c J)).prod) ∧
          ‖Ω‖ = 1 ∧
          (∀ f f_c : SchwartzMap (ℝ × ℝ × ℝ) ℂ, (∀ x, f_c x = star (f x)) →
            ∀ P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
              @inner ℂ H _ (Φ P') (Φ (f :: Q')) = @inner ℂ H _ (Φ (f_c :: P')) (Φ Q')) ∧
          closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ ∧
          (∀ (P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
              (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
            Φ (P' ++ f :: g :: Q') = Φ (P' ++ g :: f :: Q')) ∧
          U (0, 0, 0) = ContinuousLinearMap.id ℂ H ∧
          (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) ∧
          (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) ∧
          (∀ ψ, Continuous (fun a => U a ψ)) ∧
          (∀ a (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            (∀ f x, T f x = f (x - a)) → ∀ L', U a (Φ L') = Φ (L'.map T)) ∧
          (B₁ 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B₁ (η + η') ψ = B₁ η (B₁ η' ψ)) ∧
           (∀ η ψ, ‖B₁ η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B₁ η ψ)) ∧
           (∀ η a ψ, B₁ η (U a ψ) = U (Λ₁ η a) (B₁ η ψ)) ∧
           (∀ η (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
             (∀ f x, T f x = f (Λ₁ (-η) x)) → ∀ L', B₁ η (Φ L') = Φ (L'.map T))) ∧
          (B₂ 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B₂ (η + η') ψ = B₂ η (B₂ η' ψ)) ∧
           (∀ η ψ, ‖B₂ η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B₂ η ψ)) ∧
           (∀ η a ψ, B₂ η (U a ψ) = U (Λ₂ η a) (B₂ η ψ)) ∧
           (∀ η (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
             (∀ f x, T f x = f (Λ₂ (-η) x)) → ∀ L', B₂ η (Φ L') = Φ (L'.map T))) ∧
          (∀ A, MeasurableSet A → ∀ ψ, ((μ_spec ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) ∧
          (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)) ∧
          (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)) ∧
          (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
            ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ_spec ψ)) ∧
          (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
            ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ_spec ψ) : ℝ) : ℂ)) ∧
          (∀ ψ, μ_spec ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) ∧
          p_ord [] = Ω ∧
          closure (Submodule.span ℂ {v : H | ∃ L', IsOrderedList L' ∧ v = p_ord L'} : Set H) = Set.univ ∧
          (∀ (L₁ L₂ : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L₁ → IsOrderedList L₂ →
            ∀ (s₁ s₂ : List (SchwartzMap (ℝ × ℝ × ℝ) ℝ))
              (hs₁ : s₁.length = L₁.length) (hs₂ : s₂.length = L₂.length),
              (∀ (i : Fin L₁.length) (x : ℝ × ℝ × ℝ),
                (s₁.get ⟨i.1, hs₁.symm ▸ i.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₁.get i (refl3 x)) →
              (∀ (j_idx : Fin L₂.length) (x : ℝ × ℝ × ℝ),
                (s₂.get ⟨j_idx.1, hs₂.symm ▸ j_idx.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₂.get j_idx x) →
              @inner ℂ H _ (p_ord L₁) (p_ord L₂) =
                ((∫ ω, (s₁.map (fun f => X_bar f ω)).prod * (s₂.map (fun g => X_bar g ω)).prod ∂P : ℝ) : ℂ)) ∧
          (∀ t : ℝ, 0 ≤ t → ∀ L', IsOrderedList L' →
            R_t t (p_ord L') = p_ord (L'.map (fun f x => f (trans3 (0, 0, t) x)))) ∧
          (∀ (a : ℝ × ℝ) (L' : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L' →
            U (a.1, a.2, 0) (p_ord L') = p_ord (L'.map (fun f x => f (trans3 (a.1, a.2, 0) x)))) ∧
          -- Link clauses d1-d2, e1-e4 tying Φ to the moments of X_bar
          (∀ n : ℕ, ContinuousOn (S_fn n) (NC n)) ∧
          (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
            (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℝ)) →
            (∀ i j_idx, i ≠ j_idx → Disjoint (tsupport (f i : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (f j_idx : (ℝ × ℝ × ℝ) → ℝ))) →
            ((∫ ω, ∏ i : Fin n, X_bar (f i) ω ∂P : ℝ) : ℂ) =
              ∫ x : Fin n → ℝ × ℝ × ℝ,
                S_fn n x * ∏ i : Fin n, ((f i (x i) : ℝ) : ℂ) ∂MeasureTheory.volume) ∧
          (∀ n : ℕ, ContinuousOn (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℂ) => V_fn n p.1 p.2)
            (Set.univ ×ˢ DomD n)) ∧
          (∀ (n : ℕ) (x_sp : Fin n → ℝ × ℝ), DifferentiableOn ℂ (V_fn n x_sp) (DomD n)) ∧
          (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℂ) (s : Fin n → ℝ),
            (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℂ)) →
            (∀ i j_idx, i < j_idx → s i < s j_idx) →
            Filter.Tendsto
              (fun ε : ℝ =>
                ∫ x : Fin n → ℝ × ℝ × ℝ,
                  V_fn n (spaceOf x) (fun l => ((x l).2.2 : ℂ) + ((ε * s l : ℝ) : ℂ) * Complex.I) *
                    ∏ l : Fin n, f l (x l) ∂MeasureTheory.volume)
              (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
              (nhds (@inner ℂ H _ Ω (Φ (List.ofFn f))))) ∧
          (∀ (n : ℕ) (x : Fin n → ℝ × ℝ × ℝ),
            (∀ i j_idx, i < j_idx → (x i).2.2 < (x j_idx).2.2) →
            S_fn n x = V_fn n (spaceOf x) (fun l => (((x l).2.2 : ℝ) : ℂ) * Complex.I)) ∧
          -- Unique vacuum
          (∀ ψ : H, (∀ a : ℝ × ℝ × ℝ, U a ψ = ψ) → ∃ c : ℂ, ψ = c • Ω) ∧
          -- Isometric bijection j : H ->L[ℝ] H_OS (H = H_OS, complex structure and spatial translations)
          (∀ u v : H, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H _ u v).re) ∧
          j Ω = oneVec ∧
          (∀ t : ℝ, 0 ≤ t → ∀ u : H, j (R_t t u) = S_semi t (j u)) ∧
          (∀ f, IsPosTest f →
            j (p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • Ω) = ι (linCentered f)) ∧
          Function.Surjective j ∧
          (∀ (u : H) (G : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ), G ∈ 𝒜_cyl → j u = ι G →
            j (Complex.I • u) = ι (fun ω => Complex.I * G ω) ∧
            ∀ a : ℝ × ℝ, j (U (a.1, a.2, 0) u) = ι (fun ω => G (transΩ (a.1, a.2, 0) ω)))) ∧
        -- G2: Sharp mass gap m
        (0 < m ∧
          (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 → μ_spec ψ {k | k.2.2 < m} = 0) ∧
          (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
            μ_spec ψ {k | k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) < m ^ 2} = 0) ∧
          (∀ ε : ℝ, 0 < ε → ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧
            μ_spec ψ {k | m + ε < k.2.2} = 0)) ∧
        -- G3: Non-Gaussian (4-point Wightman Wick identity fails for some f : Fin 4 -> 𝒮)
        (∃ f : Fin 4 → SchwartzMap (ℝ × ℝ × ℝ) ℂ,
          let w1 : Fin 4 → ℂ := fun i => @inner ℂ H _ Ω (Φ [f i])
          let w2 : Fin 4 → Fin 4 → ℂ := fun i j_idx => @inner ℂ H _ Ω (Φ [f i, f j_idx])
          let w3 : Fin 4 → Fin 4 → Fin 4 → ℂ := fun i j_idx k_idx =>
            @inner ℂ H _ Ω (Φ [f i, f j_idx, f k_idx])
          let w4 : ℂ := @inner ℂ H _ Ω (Φ [f 0, f 1, f 2, f 3])
          let W2c : Fin 4 → Fin 4 → ℂ := fun i j_idx => w2 i j_idx - w1 i * w1 j_idx
          let W4c : ℂ :=
            w4 - w1 0 * w3 1 2 3 - w1 1 * w3 0 2 3 - w1 2 * w3 0 1 3 - w1 3 * w3 0 1 2 +
            w1 0 * w1 1 * w2 2 3 + w1 0 * w1 2 * w2 1 3 + w1 0 * w1 3 * w2 1 2 +
            w1 1 * w1 2 * w2 0 3 + w1 1 * w1 3 * w2 0 2 + w1 2 * w1 3 * w2 0 1 -
            3 * w1 0 * w1 1 * w1 2 * w1 3
          W4c ≠ W2c 0 1 * W2c 2 3 + W2c 0 2 * W2c 1 3 + W2c 0 3 * W2c 1 2) ∧
        -- G4: Lemma 5.2 (both disjoint mass sets AND Hahn-Hellinger multiplicity families MultFam)
        (∀ (b y₀ a : ℝ), m ≤ b → b < y₀ → y₀ < 2 * m → 0 < a → b ^ 2 + 2 * a ^ 2 < y₀ ^ 2 →
          ∀ (n : ℕ),
            ((∃ (I : Fin n → Set ℝ) (ψ : Fin n → H),
                (∀ i, MeasurableSet (I i) ∧ I i ⊆ Set.Icc m b) ∧
                (∀ i j_idx, i ≠ j_idx → Disjoint (I i) (I j_idx)) ∧
                (∀ i, @inner ℂ H _ Ω (ψ i) = 0 ∧ ψ i ≠ 0 ∧ μ_spec (ψ i) {k | mass k ∉ I i} = 0)) ∨
             (∃ ψ : Fin n → H, MultFam n ψ (Set.Icc m b))) →
            ∃ ξ : Fin n → H,
              (∀ i, ‖ξ i‖ = 1 ∧ @inner ℂ H _ Ω (ξ i) = 0 ∧ μ_spec (ξ i) {k | y₀ < k.2.2} = 0) ∧
              (∀ (i j_idx : Fin n) (x y : ℤ × ℤ),
                @inner ℂ H _
                  (U ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a), 0) (ξ i))
                  (U ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a), 0) (ξ j_idx)) =
                if i = j_idx ∧ x = y then 1 else 0)) ∧
        -- G5: Proposition 5.3 (finitely many isolated masses in [m, b], m in F_b, finite multiplicity)
        (∀ b : ℝ, m ≤ b → b < 2 * m →
          ∃ F_b : Finset ℝ,
            m ∈ F_b ∧
            (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
            (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
              μ_spec ψ {k | m ≤ mass k ∧ mass k ≤ b ∧ mass k ∉ (F_b : Set ℝ)} = 0) ∧
            (∀ lam ∈ F_b, ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧
              μ_spec ψ {k | mass k ≠ lam} = 0) ∧
            (∀ lam ∈ F_b, ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
              μ_spec ψ {k | 0 < |mass k - lam| ∧ |mass k - lam| < δ} = 0) ∧
            (∃ N : ℕ, ∀ (n : ℕ) (ψ : Fin n → H), MultFam n ψ (Set.Icc m b) → n ≤ N)) ∧
        -- G6: Theorem 1.1(c) (mass representation (5.3), Z = σ({m}) > 0, sharp Yukawa asymptotic)
        (∃ σ : MeasureTheory.Measure ℝ,
          σ (Set.Iio m) = 0 ∧
          (∀ r : ℝ, 0 < r → MeasureTheory.IntegrableOn (fun lam => yukawaKernel r lam) (Set.Ici m) σ) ∧
          (∀ f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
            HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
            HasCompactSupport (g : (ℝ × ℝ × ℝ) → ℝ) →
            Disjoint (tsupport (f : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (g : (ℝ × ℝ × ℝ) → ℝ)) →
            (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) * (X_bar g ω - ∫ ω', X_bar g ω' ∂P) ∂P) =
              ∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ,
                f x * g y * kallenLehmannCov σ m (norm3 (x - y))
                  ∂MeasureTheory.volume ∂MeasureTheory.volume) ∧
          (∃ (Z ε C : ℝ), 0 < Z ∧ 0 < ε ∧ 0 < C ∧
            σ {m} = ENNReal.ofReal Z ∧
            ∀ r : ℝ, 1 ≤ r →
              |kallenLehmannCov σ m r - Z * yukawaKernel r m| ≤
                C * Real.exp (-(m + ε) * r) / r) ∧
          Filter.Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r)
            Filter.atTop (nhds (σ {m}).toReal) ∧
          Filter.Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * kallenLehmannCov σ m r))
            Filter.atTop (nhds m)) ∧
        -- G7, G8, G9: Proposition 5.4, Theorem 1.1(d) (Fock isometries), Theorem 1.1(e) (2-particle continuum)
        (∃ (W_in W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H),
          -- G7.1: Bosonic permanent inner products, vacuum, 1-particle identity
          (∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H),
            (∀ i, ψ i ∈ K₁) → (∀ i_s, φ i_s ∈ K₁) →
            @inner ℂ H _ (W_out r ψ) (W_out s φ) =
              (if h : r = s then ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ perm i)) else 0) ∧
            @inner ℂ H _ (W_in r ψ) (W_in s φ) =
              (if h : r = s then ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ perm i)) else 0)) ∧
          (∀ ψ : Fin 0 → H, W_out 0 ψ = Ω ∧ W_in 0 ψ = Ω) ∧
          (∀ ψ : H, ψ ∈ K₁ → W_out 1 (fun _ => ψ) = ψ ∧ W_in 1 (fun _ => ψ) = ψ) ∧
          -- G7.2: K₁ is invariant under U, B₁, B₂
          (∀ ψ ∈ K₁, (∀ a : ℝ × ℝ × ℝ, U a ψ ∈ K₁) ∧ (∀ η : ℝ, B₁ η ψ ∈ K₁) ∧ (∀ η : ℝ, B₂ η ψ ∈ K₁)) ∧
          -- G7.3: Full Poincaré covariance on K₁
          (∀ (a : ℝ × ℝ × ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ K₁) →
            U a (W_out r ψ) = W_out r (fun i => U a (ψ i)) ∧
            U a (W_in r ψ) = W_in r (fun i => U a (ψ i))) ∧
          (∀ (η : ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ K₁) →
            B₁ η (W_out r ψ) = W_out r (fun i => B₁ η (ψ i)) ∧
            B₁ η (W_in r ψ) = W_in r (fun i => B₁ η (ψ i)) ∧
            B₂ η (W_out r ψ) = W_out r (fun i => B₂ η (ψ i)) ∧
            B₂ η (W_in r ψ) = W_in r (fun i => B₂ η (ψ i))) ∧
          -- G7.4: Cook-limit characterization for t → +∞ (W_out) and t → -∞ (W_in)
          (∀ (T_sh : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            (∀ a f x, T_sh a f x = f (x - a)) →
            let IsLetter : ℝ → ℝ → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → ℝ →
                ((ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop :=
              fun α β U_l lam fh c d lo hi =>
                (∀ f ∈ U_l, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) ∧
                m ≤ lam ∧ lam < 2 * m ∧
                ContDiff ℝ (⊤ : ℕ∞) fh ∧
                tsupport fh ⊆
                  {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
                    c.2.2 < k.2.2 ∧ k.2.2 < d.2.2} ∧
                (∀ k ∈ Set.Icc c d, 0 < k.2.2 ∧ α ^ 2 < mink k k ∧ mink k k < β ^ 2) ∧
                (∀ ψ, μ_spec ψ {k | k ∈ Set.Icc c d ∧ mass k ≠ lam} = 0) ∧
                (∀ k ∈ Set.Icc c d, ((velOf lam k).1, (velOf lam k).2, (1 : ℝ)) ∈ Set.Icc lo hi)
            let stringOf : ∀ (r : ℕ), (Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) →
                (Fin r → ℝ) → (Fin r → (ℝ × ℝ × ℝ) → ℂ) → ℝ → H :=
              fun r U_l lam_l fh_l t =>
                ∫ x : Fin r → ℝ × ℝ × ℝ,
                  (∏ i : Fin r, pkt (lam_l i) (fh_l i) t (x i)) •
                    Φ (List.ofFn (fun i : Fin r => (U_l i).map (T_sh (x i)))).flatten
                  ∂MeasureTheory.volume
            ∀ (r : ℕ) (α β : ℝ), 0 < α → α < m → α < β → β - α < m →
              ∀ (U_l : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ))
                (lam_l : Fin r → ℝ) (fh_l : Fin r → (ℝ × ℝ × ℝ) → ℂ)
                (c_l d_l lo_l hi_l : Fin r → ℝ × ℝ × ℝ),
                (∀ i, IsLetter α β (U_l i) (lam_l i) (fh_l i) (c_l i) (d_l i) (lo_l i) (hi_l i)) →
                (∀ i j_idx, i ≠ j_idx →
                  ∀ w ∈ Set.Icc (lo_l i) (hi_l i), ∀ w' ∈ Set.Icc (lo_l j_idx) (hi_l j_idx),
                    (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) →
                let bvec : Fin r → H := fun i =>
                  ∫ x : ℝ × ℝ × ℝ, pkt (lam_l i) (fh_l i) 0 x • Φ ((U_l i).map (T_sh x))
                    ∂MeasureTheory.volume
                Filter.Tendsto (stringOf r U_l lam_l fh_l) Filter.atTop (nhds (W_out r bvec)) ∧
                Filter.Tendsto (stringOf r U_l lam_l fh_l) Filter.atBot (nhds (W_in r bvec))) ∧
          -- G8: Symmetric Fock space over K₁ (existence of a model + unique intertwining isometries)
          (let K₁_sub : Submodule ℂ H :=
             LinearMap.range (E {k : ℝ × ℝ × ℝ | 0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m}).toLinearMap
           (∀ ψ : H, ψ ∈ K₁_sub ↔ ψ ∈ K₁) ∧
           (∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
              (e : ∀ r : ℕ, (Fin r → ↥K₁_sub) → F),
              closure (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : Fin r → ↥K₁_sub), v = e r ψ} : Set F) = Set.univ ∧
              ∀ (r s : ℕ) (ψ : Fin r → ↥K₁_sub) (φ : Fin s → ↥K₁_sub),
                @inner ℂ F _ (e r ψ) (e s φ) =
                  if h : r = s then
                    ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ (↥K₁_sub) _ (ψ i) (φ (h ▸ perm i))
                  else 0) ∧
           (∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
              (e : ∀ r : ℕ, (Fin r → ↥K₁_sub) → F),
              closure (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : Fin r → ↥K₁_sub), v = e r ψ} : Set F) = Set.univ →
              (∀ (r s : ℕ) (ψ : Fin r → ↥K₁_sub) (φ : Fin s → ↥K₁_sub),
                @inner ℂ F _ (e r ψ) (e s φ) =
                  if h : r = s then
                    ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ (↥K₁_sub) _ (ψ i) (φ (h ▸ perm i))
                  else 0) →
              (∃! Iso_out : F →ₗᵢ[ℂ] H,
                (∀ (r : ℕ) (ψ : Fin r → ↥K₁_sub), Iso_out (e r ψ) = W_out r (fun i => (ψ i).1)) ∧
                (∀ (U_F : F →L[ℂ] F) (U_H : H →L[ℂ] H) (u_1 : ↥K₁_sub → ↥K₁_sub),
                  (∀ (r : ℕ) (ψ : Fin r → ↥K₁_sub), U_F (e r ψ) = e r (fun i => u_1 (ψ i))) →
                  (∀ (r : ℕ) (ψ : Fin r → ↥K₁_sub), U_H (W_out r (fun i => (ψ i).1)) = W_out r (fun i => (u_1 (ψ i)).1)) →
                  ∀ v : F, U_H (Iso_out v) = Iso_out (U_F v))) ∧
              (∃! Iso_in : F →ₗᵢ[ℂ] H,
                (∀ (r : ℕ) (ψ : Fin r → ↥K₁_sub), Iso_in (e r ψ) = W_in r (fun i => (ψ i).1)) ∧
                (∀ (U_F : F →L[ℂ] F) (U_H : H →L[ℂ] H) (u_1 : ↥K₁_sub → ↥K₁_sub),
                  (∀ (r : ℕ) (ψ : Fin r → ↥K₁_sub), U_F (e r ψ) = e r (fun i => u_1 (ψ i))) →
                  (∀ (r : ℕ) (ψ : Fin r → ↥K₁_sub), U_H (W_in r (fun i => (ψ i).1)) = W_in r (fun i => (u_1 (ψ i)).1)) →
                  ∀ v : F, U_H (Iso_in v) = Iso_in (U_F v))))) ∧
          -- G9: Theorem 1.1(e) — Two-particle continuum on [2m, ∞) for both W_out and W_in
          (let W2_out : H → H → H := fun ψ φ => W_out 2 (fun i => if i = 0 then ψ else φ)
           let W2_in : H → H → H := fun ψ φ => W_in 2 (fun i => if i = 0 then ψ else φ)
           (∀ ψ ∈ K₁, ∀ φ ∈ K₁,
             μ_spec (W2_out ψ φ) {k | mass k < 2 * m} = 0 ∧
             μ_spec (W2_in ψ φ) {k | mass k < 2 * m} = 0) ∧
           (∀ ψ ∈ K_m, ∀ φ ∈ K_m,
             μ_spec (W2_out ψ φ) {k | mass k < 2 * m} = 0 ∧
             MeasureTheory.Measure.AbsolutelyContinuous
               (MeasureTheory.Measure.map mass (μ_spec (W2_out ψ φ))) MeasureTheory.volume ∧
             (∀ M : ℝ, μ_spec (W2_out ψ φ) {k | mass k = M} = 0) ∧
             μ_spec (W2_in ψ φ) {k | mass k < 2 * m} = 0 ∧
             MeasureTheory.Measure.AbsolutelyContinuous
               (MeasureTheory.Measure.map mass (μ_spec (W2_in ψ φ))) MeasureTheory.volume ∧
             (∀ M : ℝ, μ_spec (W2_in ψ φ) {k | mass k = M} = 0)) ∧
           (∀ u v : ℝ, u < v → (Set.Ioo u v ∩ Set.Ici (2 * m)).Nonempty →
             (∃ ψ ∈ K_m, ∃ φ ∈ K_m, 0 < μ_spec (W2_out ψ φ) {k | mass k ∈ Set.Ioo u v}) ∧
             (∃ ψ ∈ K_m, ∃ φ ∈ K_m, 0 < μ_spec (W2_in ψ φ) {k | mass k ∈ Set.Ioo u v})))) := by
  intro cubePts cubeFaces freeCubeGen freeCubeWithField freeCubeModel condCov lift pmDiff eucDist
    sqNorm norm3 IsTest IsPosTest refl3 trans3 matApply IsEuclMap ϑ transΩ τ K_cont I_cont pt
    ptReal smearInf smearSchwartz IsOrderedList Λ₁ Λ₂ mink mass velOf h_rel pkt p_r q_r p_c NC Ord
    OrdTest DomD spaceOf h1 h2 h3 h4 h5 h6 h7 h8 hFr hSNAG hBDW
  -- Scales
  have hth : ∀ u, reg = .thermal u → ∃ (c_χ : ℝ) (k₂ : ℕ), 0 < c_χ ∧
      ∀ k ≥ k₂, c_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ≤ seq.χ k := by
    clear hBDW hSNAG hFr h8 h7 h6 h5 h3 h2 h1
    intro u hu
    subst hu
    obtain ⟨_, _, _, _, -, -, -, -, -, -, ⟨c_χ, _, _, _, k₂, hc, -, -, -, -, hχ⟩, -⟩ := h4
    exact ⟨c_χ, k₂, hc, fun k hk => (hχ k hk).1⟩
  have hscale : Filter.Tendsto (fun k => ((seq.R k : ℝ) ^ 2) / seq.S k) Filter.atTop (nhds 0) := by
    obtain ⟨_, _, _, C_A, p_minus, p_plus, c_s, C_s, -, -, -, hCA, hp0, hp1, hp2, hcs, hCs, hA, -,
      hr, -, hs⟩ := h3
    exact gscale reg seq A ⟨C_A, p_plus, c_s, C_s, hCA, hp0.trans_le hp1, hp2, hcs, hCs,
      fun l hl => (hA l hl).1, fun l L hl hL => (hr l L hl hL).2, hs⟩ hth
  -- Theorem F (retaining the free-cube 3D Ising limit clause defining `μ k`)
  have hC := sec2_group1_closed_theorem21_from_cited_inputs_proof reg seq Δ hΔ G_c G_β A
    h1 ⟨h2.1, fun k n h_ext i j => (h2.2 k n h_ext).1 i j⟩ h3 h4
  obtain ⟨μ, hμ, P, hP, X_bar, H_OS, iN, iI, iC, ι, S_semi, m, hIsing, hI, hII, hIII⟩ :=
    master_theoremF_from_group1_closing reg seq Δ hΔ G_c G_β A
      h2 h3 h5 h6 h7 h8 hC
  clear h1 h2 h3 h4 h5 h6 h7 h8 hth hC
  have F : GF Δ P X_bar ι S_semi m := by
    obtain ⟨i1, i2, i3, -, -, i6, i7, i8, i9, -, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, -, -, j13,
      -, j15, j16⟩ := hI
    exact ⟨i1, i2, i3, i6, i7, i8, i9, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10,
      fun v hv t ht => (j13 v hv t ht).1, j15, j16⟩
  have hchar := hI.2.2.2.1
  have hng := hI.2.2.2.2.2.2.2.2.2.1
  have hLevy := sec2_thm21_schwartz_levy_continuity_hypotheses_proof reg seq μ P X_bar F.aem hchar (gbd F)
  have hSDist := sec2_thm21_lattice_field_dist_continuous_and_sprime_convergence_proof reg seq μ P X_bar
    hLevy.2.2.1 hLevy.2.2.2.2 hBDW
  clear hBDW
  refine ⟨μ, hμ, P, hP, X_bar, H_OS, iN, iI, iC, ι, S_semi, m, hIsing, hI, hLevy, hSDist,
    hII, hIII, ?_⟩
  clear hI hII
  -- Step 1 and Step 9'
  obtain ⟨J, V, W⟩ := gjv F
  have hcapOS : ∀ y₀ a : ℝ, 0 < a → y₀ < 2 * m → ∃ N : ℕ, GCapOS S_semi J V y₀ a N := by
    obtain ⟨spec, perron, perronVec, t1, -, -, t4, ⟨C, c, k0, w0, hC, hc, t5⟩⟩ := hIII
    intro y₀ a ha hy
    exact (sec5_step9p_flat_vector_cap_in_HOS_from_F_proof reg seq μ P X_bar H_OS ι S_semi J V m
      F.hm spec perron perronVec y₀ a ha hy hscale F.ae F.lin hchar (gbd F) F.refl F.trans F.dense
      F.inn F.shift F.Scontr W.Jι W.JJ W.Jiso W.JS W.Vι W.Viso W.VS W.VJ t1 t4
      ⟨C, c, k0, w0, hC, hc, fun k w hk hw x f B_f hf => (t5 k w hk hw x f B_f hf).1⟩).2
  clear hIII hchar hscale
  -- Hypotheses of Fröhlich's theorem
  obtain ⟨⟨r, C_1, C_2, -, hC2, hH⟩, hH3, -⟩ :=
    sec5_steps2_3p_4p_jaffe_hypotheses_from_F_proof Δ hΔ P X_bar H_OS ι S_semi m F.aem F.ae F.lin
      F.bd F.refl F.trans F.inn F.shift F.hm (fun v hv => F.dec v hv)
  have hH1 : ∃ (r : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      MeasureTheory.Integrable (fun ω => ∏ i : Fin n, X_bar (f i) ω) P ∧
      |∫ ω, ∏ i : Fin n, X_bar (f i) ω ∂P| ≤
        C ^ n * Real.sqrt (Nat.factorial n : ℝ) * ∏ i : Fin n, p_r r (f i) :=
    ⟨r, C_2, hC2, fun n f => ⟨(hH n f).1, (hH n f).2.2⟩⟩
  obtain ⟨hB, hC1, hC2'⟩ := sec5_D0_froehlich_axioms_from_F_proof Δ hΔ P X_bar F.aem F.lin F.bd
    hH1 hH3
  obtain ⟨H, k1, k2, k3, Φ, U, B₁, B₂, R_t, P_ord, S_fn, V_fn, a_lin, a_norm, a_herm, a_dense,
    a_loc, a_U0, a_Uadd, a_Uiso, a_Ucont, a_UΦ, a_B1, a_B2, a2, a3, hb, c0, c1, c2, c2_cont, c3,
    c4, c5, d1, d2, e1, e2, e3, e4⟩ := hFr P X_bar F.aem F.lin hH1 F.eucl hB hC1 hC2'
  clear hFr hB hC1 hC2' hH3
  obtain ⟨b10, b1add, b1iso, b1cont, b1U, b1Φ⟩ := a_B1
  obtain ⟨b20, b2add, b2iso, b2cont, b2U, b2Φ⟩ := a_B2
  -- Spectral measure, temperedness and time-ordered vectors
  obtain ⟨E, μ_spec, hfm, E1, E2, E3, E4, E5, E6⟩ := sec5_D2a_W8_from_SNAG_and_a3_b_proof U R_t
    (hSNAG H U a_U0 a_Uadd a_Uiso a_Ucont) a3 hb
  have hW2 := sec5_D1_W2_temperedness_from_vev_proof Φ a_herm a2
  obtain ⟨p_ord, p0, p1, p2, p3, p4⟩ := sec5_D3_W9_separate_ordered_tests_density_proof P X_bar
    (Φ []) U R_t P_ord S_fn c0 c1 c2 c2_cont c3 c4 c5 d1 d2
  clear hSNAG a3 hb c0 c1 c2 c2_cont c3 c4 c5 a2
  obtain ⟨hcum, j, M, hgap⟩ := gembed hΔ F W a_norm ⟨p0, p1, p2, p3, p4⟩ E5 E6
  have S : GSpec m (Φ []) U B₁ B₂ R_t E μ_spec := gspec_mk F.hm a_norm a_U0 a_Uadd a_Uiso a_Ucont
    (fun a => a_UΦ a (gTsh a) (gTsh_apply a) [])
    ⟨b10, b1add, b1iso, b1cont, b1U, fun η => b1Φ η (gLs1 η) (gLs1_apply η) []⟩
    ⟨b20, b2add, b2iso, b2cont, b2U, fun η => b2Φ η (gLs2 η) (gLs2_apply η) []⟩
    E1 E2 E3 E4 E5 E6 hgap
  have Wg : GWig Φ U B₁ B₂ := ⟨a_lin, hW2, a_herm, a_dense, a_loc, a_UΦ, b1Φ, b2Φ⟩
  obtain ⟨g7, g8, g9, ⟨g13, hsub⟩, box, g81⟩ := gglue2 F S M
  have hcap : ∀ y₀ a : ℝ, 0 < a → y₀ < 2 * m → ∃ N : ℕ, GCap U R_t y₀ a N := by
    intro y₀ a ha hy
    obtain ⟨N, hN⟩ := hcapOS y₀ a ha hy
    exact ⟨N, g8 y₀ a N hN⟩
  have h53 := gP53 S g7 hcap
  have hfin : GFin m (Φ []) μ_spec := by
    intro b hb1 hb2
    obtain ⟨F_b, x1, x2, x3, -⟩ := h53 b hb1 hb2
    exact ⟨F_b, x2, x1, x3⟩
  have hiso := g9 hfin
  obtain ⟨W_in, W_out, ⟨w1, w1'⟩, w2, w3, w4, w5, w6⟩ := gscat S Wg hfin
  have hatom : ∃ ψ : H, @inner ℂ H _ (Φ []) ψ = 0 ∧ ψ ≠ 0 ∧ μ_spec ψ {k | gmass k ≠ m} = 0 := by
    obtain ⟨F_b, -, x2, -, x4⟩ := h53 m le_rfl (by linarith [F.hm])
    exact x4 m x2
  refine ⟨H, k1, k2, k3, Φ, U, B₁, B₂, R_t, p_ord, S_fn, V_fn, E, μ_spec, hfm, j, ?_⟩
  intro Ω K₁ K_m MultFam 𝒜_cyl linCentered oneVec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- G1
    exact ⟨a_lin, hW2, a_norm, a_herm, a_dense, a_loc, a_U0, a_Uadd, a_Uiso, a_Ucont, a_UΦ,
      ⟨b10, b1add, b1iso, b1cont, b1U, b1Φ⟩, ⟨b20, b2add, b2iso, b2cont, b2U, b2Φ⟩, E1, E2, E3, E4,
      E5, E6, p0, p1, p2, p3, p4, d1, d2, e1, e2, e3, e4, gunique_vacuum S, M.iso, M.jΩ, M.jR, M.jp,
      M.jsurj, fun u G hG hju => ⟨by rw [M.jI, hju, W.Jι G hG], fun a => by rw [M.jU, hju, W.Vι a G hG]⟩⟩
  · -- G2
    exact ⟨F.hm, S.gap, S.s7, gG2 S g7 box⟩
  · -- G3
    obtain ⟨r', C', -, hint⟩ := hH1
    exact gG3 F.ae hng hcum (fun n f => (hint n f).1) d2 e1 e2 e3 e4
  · -- G4
    intro b y₀ a hmb hby _ ha hab n hyp
    exact gG4 S box b y₀ a hmb hby ha hab n hyp
  · -- G5
    intro b hmb hb2
    obtain ⟨F_b, x1, x2, x3, x4⟩ := h53 b hmb hb2
    exact ⟨F_b, x2, x1, x3, x4, hiso.1 b F_b hmb hb2 x1 x3, gmult_cap S box hcap b hmb hb2⟩
  · -- G6
    exact gG6 F S M hiso
  · -- G7, G8, G9
    refine ⟨W_in, W_out, fun r s ψ φ hψ hφ => ⟨w1 r s ψ φ hψ hφ, w1' r s ψ φ hψ hφ⟩, w2, w3, g13,
      w4, w5, ?_, ?_, ?_⟩
    · intro T_sh hT_sh
      have hT : T_sh = gTsh := by
        funext a f
        ext x
        exact hT_sh a f x
      rw [hT]
      exact w6
    · refine ⟨hsub, g81 W_out w1, ?_⟩
      intro F' _ _ _ e he1 he2
      exact ⟨gfock_iso hsub W_out w1 F' e ⟨he1, he2⟩, gfock_iso hsub W_in w1' F' e ⟨he1, he2⟩⟩
    · have hK1_out := gtwo_K1_below S W_out w1 (fun a r ψ hψ => (w4 a r ψ hψ).1)
      have hK1_in := gtwo_K1_below S W_in w1' (fun a r ψ hψ => (w4 a r ψ hψ).2)
      obtain ⟨o1, o2⟩ := gtwo S W_out w1 (fun a r ψ hψ => (w4 a r ψ hψ).1) hatom
      obtain ⟨n1, n2⟩ := gtwo S W_in w1' (fun a r ψ hψ => (w4 a r ψ hψ).2) hatom
      exact ⟨fun ψ hψ φ hφ => ⟨hK1_out ψ hψ φ hφ, hK1_in ψ hψ φ hφ⟩,
        fun ψ hψ φ hφ => ⟨(o1 ψ hψ φ hφ).1, (o1 ψ hψ φ hφ).2.1, (o1 ψ hψ φ hφ).2.2,
          (n1 ψ hψ φ hφ).1, (n1 ψ hψ φ hφ).2.1, (n1 ψ hψ φ hφ).2.2⟩,
        fun u v huv hne => ⟨o2 u v huv hne, n2 u v huv hne⟩⟩

end IsingStableParticles.Proofs
