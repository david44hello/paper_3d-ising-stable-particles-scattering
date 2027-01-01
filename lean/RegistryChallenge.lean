-- Copyright (C) Dave Goel 2026--now. See LICENSE and NOTICE for earlier material.
module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
/-! # Stable particles and scattering states in the 3D Ising scaling limit
The combined theorem of *Stable Particles and Scattering States Proven in the 3D Ising Scaling Limit*
(doi:10.5281/zenodo.25438635) follows the definitions, eleven
hypotheses and two auxiliary facts on row periods. This file imports only Mathlib. `RegistrySolution.lean` proves it from
the library. All hypotheses are cited results (the first three are earlier papers of the same
author): [Hot] doi:10.5281/zenodo.25438018; [Mag] Hexagon 2612.03270v2; [Therm] Hexagon
2612.03280v1; [Huang] Hexagon 2612.02399v2; [DSS] arXiv:2107.09243v3; [ADS] arXiv:1311.1937v3;
Griffiths' inequalities (1967); Kolmogorov's extension theorem; [Fröhlich] Ann. Inst. H. Poincaré A
21 (1974), 271-317 (with Osterwalder-Schrader I, 1973); SNAG (arXiv:1912.07262); [BDW]
arXiv:1706.09326v1. Conventions: the third coordinate of `ℝ × ℝ × ℝ` is Euclidean time (energy for
momenta), and a random field is a law on `((ℝ × ℝ × ℝ) → ℝ) → ℝ` with the product sigma-algebra. -/
@[expose] public noncomputable section
namespace IsingStableParticles
open scoped BigOperators Matrix
/-- The two regimes of Section 2: `β ↑ β_c` at a fixed scaled field `u`, and `β = β_c` at a scaled
field `u ≠ 0`. -/
inductive Regime where
  | thermal (u : ℝ)
  | magnetic (u : ℝ) (hu : u ≠ 0)
/-- The scaled magnetic field `u`. -/
def Regime.fieldVal : Regime → ℝ
  | .thermal u => u
  | .magnetic u _ => u
/-- A sequence of parameters in a regime (Section 2): inverse temperatures `β k`, length scales
`R k → ∞`, field scales `S k` and magnetic fields `h k = u / S k`. In the thermal regime `χ k` and
`ξ k` stand for the susceptibility and the correlation length at zero field. Asked here is only that
they are positive, `R k = ⌊ξ k + 1/2⌋` and `S k = √((R k)³ χ k)`. In both regimes `R k ≥ 3` and
`S k > 0`. In the magnetic regime `S k = s_scale (R k)`. -/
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
      (∀ k, 0 < β k ∧ β k < β_c ∧ 0 < χ k ∧ 0 < ξ k ∧ R k = Nat.floor (ξ k + 1 / 2) ∧ (S k) ^ 2 = ((R k : ℝ) ^ 3) * χ k) ∧
      Filter.Tendsto β Filter.atTop (nhds β_c)
    | .magnetic _ _ =>
      ∀ k, β k = β_c ∧ S k = s_scale (R k)
/-- Every inverse temperature of the sequence is positive. -/
lemma RegimeSequence.β_pos {reg : Regime} (seq : RegimeSequence reg) (k : ℕ) : 0 < seq.β k := by
  cases reg with
  | thermal u => exact (seq.β_regime.1 k).1
  | magnetic u hu => rw [(seq.β_regime k).1]; exact seq.hβc
/-- Spin configurations: `true` is the spin `+1` and `false` is the spin `-1`. -/
abbrev SpinConfig (V : Type*) := V → Bool
/-- The value `±1` of a spin. -/
def spinVal (b : Bool) : ℝ := if b then 1 else -1
/-- A finite Ising model with couplings `J ≥ 0` and an arbitrary external field `h`. -/
structure FiniteIsingModel (V : Type*) [Fintype V] [DecidableEq V] where
  J : V → V → ℝ
  J_symm : ∀ i j, J i j = J j i
  J_nonneg : ∀ i j, 0 ≤ J i j
  J_diag : ∀ i, J i i = 0
  h : V → ℝ
section
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- `½ ∑_{i,j} J_{ij} σ_i σ_j + ∑_i h_i σ_i`. It counts each bond once. -/
noncomputable def FiniteIsingModel.hamiltonian (M : FiniteIsingModel V) (σ : SpinConfig V) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, M.J i j * spinVal (σ i) * spinVal (σ j)) + ∑ i : V, M.h i * spinVal (σ i)
/-- The Gibbs weight. -/
noncomputable def FiniteIsingModel.weight (M : FiniteIsingModel V) (σ : SpinConfig V) : ℝ := Real.exp (M.hamiltonian σ)
/-- The partition function. -/
noncomputable def FiniteIsingModel.partFn (M : FiniteIsingModel V) : ℝ := ∑ σ : SpinConfig V, M.weight σ
/-- The Gibbs probability of a configuration. -/
noncomputable def FiniteIsingModel.prob (M : FiniteIsingModel V) (σ : SpinConfig V) : ℝ := M.weight σ / M.partFn
/-- The Gibbs expectation. -/
noncomputable def FiniteIsingModel.expect (M : FiniteIsingModel V) (f : SpinConfig V → ℝ) : ℝ := ∑ σ : SpinConfig V, M.prob σ * f σ
/-- The Gibbs covariance. -/
noncomputable def FiniteIsingModel.cov (M : FiniteIsingModel V) (f g : SpinConfig V → ℝ) : ℝ :=
  M.expect (fun σ => f σ * g σ) - M.expect f * M.expect g
/-- The configurations that agree with `τ` on `S`. -/
def pinConfigs (S : Finset V) (τ : SpinConfig S) : Finset (SpinConfig V) :=
  Finset.univ.filter (fun σ => ∀ v : S, σ v.1 = τ v)
/-- The Gibbs expectation given the spins `τ` on `S`. -/
noncomputable def FiniteIsingModel.condExpect (M : FiniteIsingModel V) (S : Finset V)
    (τ : SpinConfig S) (f : SpinConfig V → ℝ) : ℝ := (∑ σ ∈ pinConfigs S τ, M.weight σ * f σ) / (∑ σ ∈ pinConfigs S τ, M.weight σ)
/-- The change of the expectation of `f` when all spins of `B` turn from `-1` to `+1`. -/
noncomputable def FiniteIsingModel.pinOsc (M : FiniteIsingModel V) (f : SpinConfig V → ℝ)
    (B : Finset V) : ℝ :=
  M.condExpect B (fun _ => true) f - M.condExpect B (fun _ => false) f
end
/-- The Yukawa kernel `e^{-λ r} / (4 π r)`. -/
noncomputable def yukawaKernel (r lam : ℝ) : ℝ := Real.exp (-lam * r) / (4 * Real.pi * r)
/-- The covariance `∫_{[m, ∞)} e^{-λ r} / (4 π r) dσ(λ)` at distance `r`. -/
noncomputable def kallenLehmannCov (σ : MeasureTheory.Measure ℝ) (m r : ℝ) : ℝ := ∫ lam in Set.Ici m, yukawaKernel r lam ∂σ
/-! The transfer spectrum and periodic lattice models. -/
lemma RegimeSequence.R_pos {reg : Regime} (seq : RegimeSequence reg) (k : ℕ) : 0 < seq.R k :=
  lt_of_lt_of_le (by decide : 0 < 3) (seq.R_ge_three k)
structure TransferSpectrum (M : ℕ) (hM : 0 < M) where
  E : Fin M → ℝ
  vacuum : E ⟨0, hM⟩ = 0
  pos_excited : ∀ i : Fin M, i ≠ ⟨0, hM⟩ → 0 < E i
noncomputable def TransferSpectrum.traceAt {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (t : ℝ) : ℝ := ∑ i : Fin M, Real.exp (-t * S.E i)
noncomputable def TransferSpectrum.eigCount {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (y : ℝ) : ℕ :=
  letI := Classical.decPred (fun i : Fin M => S.E i ≤ y)
  (Finset.univ.filter (fun i : Fin M => S.E i ≤ y)).card
def TransferSpectrum.HasGapAtLeast {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (γ : ℝ) : Prop :=
  ∀ i : Fin M, i ≠ ⟨0, hM⟩ → γ ≤ S.E i
abbrev TorusRow (w1 w2 R : ℕ) := ZMod (w1 * R) × ZMod (w2 * R)
abbrev TorusBox (w1 w2 t R : ℕ) := ZMod (w1 * R) × ZMod (w2 * R) × ZMod (t * R)
def torusRowPotential (w1 w2 R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)]
    (β h : ℝ) (s : SpinConfig (TorusRow w1 w2 R)) : ℝ := β * (∑ i : TorusRow w1 w2 R, (spinVal (s i) * spinVal (s (i.1 + 1, i.2)) +
     spinVal (s i) * spinVal (s (i.1, i.2 + 1)))) + h * (∑ i : TorusRow w1 w2 R, spinVal (s i))
noncomputable def torusTransferMatrix (w1 w2 R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)]
    (β h : ℝ) : Matrix (SpinConfig (TorusRow w1 w2 R)) (SpinConfig (TorusRow w1 w2 R)) ℝ :=
  fun s s' => Real.exp (
    (1 / 2 : ℝ) * torusRowPotential w1 w2 R β h s + β * (∑ i : TorusRow w1 w2 R, spinVal (s i) * spinVal (s' i)) +
    (1 / 2 : ℝ) * torusRowPotential w1 w2 R β h s')
noncomputable def markovKernelOfPerron {α : Type*} [Fintype α]
    (T : Matrix α α ℝ) (lam : ℝ) (ξ : α → ℝ) : Matrix α α ℝ :=
  fun s s' => ξ s' * T s s' / (lam * ξ s)
def stationaryLawOfPerron {α : Type*} (ξ : α → ℝ) (s : α) : ℝ := (ξ s) ^ 2
structure IsConcreteTorusSpectrum (w1 w2 R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)]
    (β h : ℝ) {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ) : Prop where
  dim_eq : M = Fintype.card (SpinConfig (TorusRow w1 w2 R))
  lam_pos : 0 < lam
  ξ_pos : ∀ s, 0 < ξ s
  exists_eigenbasis : ∃ v : Fin M → SpinConfig (TorusRow w1 w2 R) → ℝ, v ⟨0, hM⟩ = ξ ∧
    (∀ i j : Fin M, (∑ s, v i s * v j s) = if i = j then 1 else 0) ∧ (∀ i : Fin M, Matrix.mulVec (torusTransferMatrix w1 w2 R β h) (v i) =
      (lam * Real.exp (-S.E i / (R : ℝ))) • v i)
lemma neZero_mul_of_ge {w R : ℕ} (hw : 1 ≤ w) (hR : 3 ≤ R) : NeZero (w * R) :=
  ⟨Nat.mul_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hw))
    (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) hR))⟩
/-- Nontrivial periodic direction for the torus model. -/
lemma zmod_one_ne_zero_of_ge {w R : ℕ} (hw : 1 ≤ w) (hR : 3 ≤ R)
    [NeZero (w * R)] : (1 : ZMod (w * R)) ≠ 0 := by sorry
def torusBoxModel (w1 w2 t R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R)
    [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)] (β h : ℝ) (hβ : 0 ≤ β) : FiniteIsingModel (TorusBox w1 w2 t R) where
  J := fun x y =>
    (if y = (x.1 + 1, x.2.1, x.2.2) then β else 0) + (if x = (y.1 + 1, y.2.1, y.2.2) then β else 0) +
    (if y = (x.1, x.2.1 + 1, x.2.2) then β else 0) + (if x = (y.1, y.2.1 + 1, y.2.2) then β else 0) +
    (if y = (x.1, x.2.1, x.2.2 + 1) then β else 0) + (if x = (y.1, y.2.1, y.2.2 + 1) then β else 0)
  J_symm := fun _ _ => by ring
  J_nonneg := fun _ _ => by positivity
  J_diag := fun x => by
    have h1 := zmod_one_ne_zero_of_ge hw1 hR
    have h2 := zmod_one_ne_zero_of_ge hw2 hR
    have h3 := zmod_one_ne_zero_of_ge ht hR
    have hne1 : x ≠ (x.1 + 1, x.2.1, x.2.2) := fun heq =>
      h1 (by have := congrArg Prod.fst heq; have := sub_eq_zero.mpr this.symm; simpa using this)
    have hne2 : x ≠ (x.1, x.2.1 + 1, x.2.2) := fun heq =>
      h2 (by have := congrArg (fun p : TorusBox w1 w2 t R => p.2.1) heq; have := sub_eq_zero.mpr this.symm; simpa using this)
    have hne3 : x ≠ (x.1, x.2.1, x.2.2 + 1) := fun heq =>
      h3 (by have := congrArg (fun p : TorusBox w1 w2 t R => p.2.2) heq; have := sub_eq_zero.mpr this.symm; simpa using this)
    simp [hne1, hne2, hne3]
  h := fun _ => h
/-- Positive row periods for the transfer spectrum. -/
lemma prod_neZero_of_pos {reg : Regime} (seq : RegimeSequence reg) (k w : ℕ) (hw : 1 ≤ w) : NeZero (w * seq.R k) := by sorry
lemma torusConfig_card_pos {reg : Regime} (seq : RegimeSequence reg) (k w1 w2 : ℕ)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) :
    letI := prod_neZero_of_pos seq k w1 hw1
    letI := prod_neZero_of_pos seq k w2 hw2
    0 < Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))) := by
  let _ := prod_neZero_of_pos seq k w1 hw1
  let _ := prod_neZero_of_pos seq k w2 hw2
  exact Fintype.card_pos
namespace Registry
open MeasureTheory Filter
/-! Names for the facts that Lean needs for the numerals below. Without them it would invent names,
and different ones here and in the library, so the comparator would see different terms. -/
local instance two : Nat.AtLeastTwo 2 := ⟨by decide⟩
local instance three : Nat.AtLeastTwo 3 := ⟨by decide⟩
local instance four : Nat.AtLeastTwo 4 := ⟨by decide⟩
local instance six : Nat.AtLeastTwo 6 := ⟨by decide⟩
local instance twelve : Nat.AtLeastTwo 12 := ⟨by decide⟩
/-! ### Lattice and test functions -/
/-- The cube `Q_r(c)`. -/
def cubePts (c : ℤ × ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
    Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
/-- The faces of `Q_r(c)`. -/
def cubeFaces (c : ℤ × ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ × ℤ) := (cubePts c r).filter (fun y =>
  |y.1 - c.1| = (r : ℤ) ∨ |y.2.1 - c.2.1| = (r : ℤ) ∨ |y.2.2 - c.2.2| = (r : ℤ))
/-- The Ising model on the free cube `Q_n(0)` with the coupling `β` between neighbors. -/
def freeCubeGen (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ) : FiniteIsingModel ↥(cubePts (0, 0, 0) n) where
  J := fun u v => if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1 then β else 0
  h := h_ext
  J_symm := fun u v => by
    rw [abs_sub_comm u.1.1, abs_sub_comm u.1.2.1, abs_sub_comm u.1.2.2]
  J_nonneg := fun _ _ => ite_nonneg hβ le_rfl
  J_diag := fun u => ite_eq_right (by
    rw [sub_self, sub_self, sub_self, abs_zero]; exact Int.zero_ne_one)
/-- The same model at `β k`, with an external field. -/
def freeCubeWithField {reg : Regime} (seq : RegimeSequence reg) (k n : ℕ)
    (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ) : FiniteIsingModel ↥(cubePts (0, 0, 0) n) := freeCubeGen n (seq.β k) (seq.β_pos k).le h_ext
/-- The same model at `β k` and `h k`. -/
def freeCubeModel {reg : Regime} (seq : RegimeSequence reg) (k n : ℕ) :
    FiniteIsingModel ↥(cubePts (0, 0, 0) n) := freeCubeWithField seq k n (fun _ => seq.h k)
/-- The covariance given the spins `τ` on `C`. -/
def condCov {V : Type} [Fintype V] [DecidableEq V] (M' : FiniteIsingModel V) (C : Finset V)
    (τ : SpinConfig C) (f g : SpinConfig V → ℝ) : ℝ :=
  M'.condExpect C τ (fun σ => (f σ - M'.condExpect C τ f) * (g σ - M'.condExpect C τ g))
/-- The sites of `Q_n(0)` in `B`. -/
def lift (n : ℕ) (B : Finset (ℤ × ℤ × ℤ)) : Finset ↥(cubePts (0, 0, 0) n) :=
  Finset.univ.filter (fun v => v.1 ∈ B)
/-- The influence of the faces of `Q_{n+1}(0)` on the spin at `v`. -/
def pmDiff (β : ℝ) (hβ : 0 ≤ β) (h_val : ℝ) (n : ℕ) (v : ℤ × ℤ × ℤ)
    (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)) : ℝ :=
  let M := freeCubeGen (n + 1) β hβ (fun _ => h_val)
  let F_bd := lift (n + 1) (cubeFaces (0, 0, 0) (n + 1))
  M.condExpect F_bd (fun _ => true) (fun σ => spinVal (σ ⟨v, hv1⟩)) -
  M.condExpect F_bd (fun _ => false) (fun σ => spinVal (σ ⟨v, hv1⟩))
/-! The distance on `ℤ³`, the square of the norm on `ℤ³`, and the norm on `ℝ³`: -/
def eucDist (u v : ℤ × ℤ × ℤ) : ℝ := Real.sqrt
  (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 + ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
def sqNorm (v : ℤ × ℤ × ℤ) : ℝ := (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2 : ℝ) ^ 2
def norm3 (x : ℝ × ℝ × ℝ) : ℝ := Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
/-- Test functions: smooth with compact support. -/
def IsTest (f : (ℝ × ℝ × ℝ) → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
/-- Test functions at positive times. -/
def IsPosTest (f : (ℝ × ℝ × ℝ) → ℝ) : Prop := IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
/-! The time reflection `refl3`, the translation `trans3 a` by `-a`, and the matrix `O`: -/
def refl3 (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (x.1, x.2.1, -x.2.2)
def trans3 (a x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
def matApply (O : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2, O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2, O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)
/-- Translations, the time reflection and rotations. -/
def IsEuclMap (T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) : Prop := (∃ a : ℝ × ℝ × ℝ, T = trans3 a) ∨
  T = refl3 ∨ (∃ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 ∧ O.det = 1 ∧ T = matApply O)
/-! The time reflection of a field, its translation by `a`, and its translation in time: -/
def ϑ (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ) (f : (ℝ × ℝ × ℝ) → ℝ) : ℝ := ω (fun x => f (refl3 x))
def transΩ (a : ℝ × ℝ × ℝ) (ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ) (f : (ℝ × ℝ × ℝ) → ℝ) : ℝ :=
  ω (fun x => f (trans3 a x))
def τ (t : ℝ) : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := transΩ (0, 0, t)
/-! The kernel `|x - y|^(-2Δ)`, and the double integral of `φ` with it: -/
def K_cont (Δ : ℝ) (x y : ℝ × ℝ × ℝ) : ℝ := (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
def I_cont (Δ : ℝ) (φ : (ℝ × ℝ × ℝ) → ℝ) : ℝ := ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont Δ p.1 p.2 ∂volume
/-! The points `i / R` of the rescaled lattice, for a natural and for a real scale: -/
def pt (R : ℕ) (i : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ := ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
def ptReal (L : ℝ) (i : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ := ((i.1 : ℝ) / L, (i.2.1 : ℝ) / L, (i.2.2 : ℝ) / L)
/-- For finite lattice support, the rescaled lattice sum. `finsum` is zero for infinite support. -/
def smearInf {reg : Regime} (seq : RegimeSequence reg) (k : ℕ) (f : (ℝ × ℝ × ℝ) → ℝ)
    (σ : (ℤ × ℤ × ℤ) → Bool) : ℝ := (seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
/-- The Schwartz extension of the compact-test formula. -/
def smearSchwartz {reg : Regime} (seq : RegimeSequence reg) (k : ℕ)
    (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (σ : (ℤ × ℤ × ℤ) → Bool) : ℝ := (seq.S k)⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
/-- Lists of test functions with ordered positive times. -/
def IsOrderedList (L : List ((ℝ × ℝ × ℝ) → ℝ)) : Prop := (∀ f ∈ L, IsPosTest f) ∧
  ∀ (i j : Fin L.length), i < j → ∀ x ∈ tsupport (L.get i), ∀ y ∈ tsupport (L.get j), x.2.2 < y.2.2
/-! The boosts in the two space directions: -/
def Λ₁ (η : ℝ) (k : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)
def Λ₂ (η : ℝ) (k : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)
/-! The Minkowski product, and the mass of a momentum: -/
def mink (k a : ℝ × ℝ × ℝ) : ℝ := k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
def mass (k : ℝ × ℝ × ℝ) : ℝ := Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
/-- The velocity of a particle of mass `lam`. -/
def velOf (lam : ℝ) (k : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  let ω := Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
  (k.1 / ω, k.2.1 / ω)
/-- The energy minus the energy of a particle of mass `lam`. -/
def h_rel (lam : ℝ) (k : ℝ × ℝ × ℝ) : ℝ := k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
/-- The wave packet for the mass `lam`. -/
def pkt (lam : ℝ) (fh : (ℝ × ℝ × ℝ) → ℂ) (t : ℝ) (x : ℝ × ℝ × ℝ) : ℂ :=
  ∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h_rel lam k - mink k x : ℝ) : ℂ)) ∂volume
/-! Sums of Schwartz seminorms, on `ℝ³`, on `ℝ²`, and on `ℝ³` for complex functions: -/
def p_r (r : ℕ) (g : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : ℝ :=
  ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1), SchwartzMap.seminorm ℝ a b g
def q_r (r : ℕ) (h : SchwartzMap (ℝ × ℝ) ℝ) : ℝ := ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1), SchwartzMap.seminorm ℝ a b h
def p_c (J : ℕ) (g : SchwartzMap (ℝ × ℝ × ℝ) ℂ) : ℝ :=
  ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1), SchwartzMap.seminorm ℂ i j g
/-- Configurations of `n` different points. -/
def NC (n : ℕ) : Set (Fin n → ℝ × ℝ × ℝ) := {x | Function.Injective x}
/-- Configurations with ordered positive times. -/
def Ord (n : ℕ) : Set (Fin n → ℝ × ℝ × ℝ) := {x | (∀ i, 0 < (x i).2.2) ∧ ∀ i j, i < j → (x i).2.2 < (x j).2.2}
/-- Test functions of `n` points with ordered positive times. -/
def OrdTest (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ) : Prop := ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ord n
/-- Complex times with ordered imaginary parts. -/
def DomD (n : ℕ) : Set (Fin n → ℂ) := {τ | ∀ i j, i < j → (τ i).im < (τ j).im}
/-- The space coordinates of `n` points. -/
def spaceOf {n : ℕ} (x : Fin n → ℝ × ℝ × ℝ) (i : Fin n) : ℝ × ℝ := ((x i).1, (x i).2.1)
/-! ### Properties that occur more than once -/
/-- `μ` is the infinite-volume limit of the models `M n` on the cubes `Q_n(0)`: the probability of
each pattern of spins on a finite set converges. -/
def IsInfiniteVolumeLimit (M : ∀ n : ℕ, FiniteIsingModel ↥(cubePts (0, 0, 0) n))
    (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) : Prop :=
  ∀ S : Finset (ℤ × ℤ × ℤ), ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
    ∀ (τ : SpinConfig ↥S), Tendsto (fun n => if hS : S ⊆ cubePts (0, 0, 0) n then
          ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
              ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v), (M n).prob σ
        else 0) atTop (nhds ((μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))
/-- For given test functions, the field with the law `P` is almost surely linear. -/
def IsLinearOnTests (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) : Prop :=
  ∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
    (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
      (fun ω => a * ω f + b * ω g)
/-- Nonzero fourth cumulant expression. Its probabilistic interpretation uses finite fourth moments. -/
def IsNotGaussian (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) : Prop :=
  ∃ f_ng, IsTest f_ng ∧
    let a1 := ∫ ω, ω f_ng ∂P
    let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
    let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
    let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
    a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0
/-- Lipschitz functions of finitely many values of the field at positive times. -/
def 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) := {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
    (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧ (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
    ∀ ω, G ω = F (fun l => ω (f l))}
/-- `B` is a unitary group of boosts `Λ`, for the translations `U` and the field `Φ`. -/
def IsBoost {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Λ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H)
    (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)) (B : ℝ → (H →L[ℂ] H)) : Prop :=
  B 0 = ContinuousLinearMap.id ℂ H ∧ (∀ η η' ψ, B (η + η') ψ = B η (B η' ψ)) ∧
  (∀ η ψ, ‖B η ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun η => B η ψ)) ∧
  (∀ η a ψ, B η (U a ψ) = U (Λ η a) (B η ψ)) ∧ (∀ η (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
    (∀ f x, T f x = f (Λ (-η) x)) → ∀ L', B η (Φ L') = Φ (L'.map T))
/-- The inner product of the symmetric products of `ψ` and `φ`. -/
def bosonInner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r s : ℕ}
    (ψ : Fin r → H) (φ : Fin s → H) : ℂ := if h : r = s then ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ perm i))
  else 0
/-- The unique isometry sending each `e r ψ` to `W r ψ` intertwines operator pairs
that act through the same map `u_1` on all finite products. -/
def HasUniqueIsometry {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {K : Submodule ℂ H}
    (e : ∀ r : ℕ, (Fin r → ↥K) → F)
    (W : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H) : Prop :=
  ∃! Iso : F →ₗᵢ[ℂ] H, (∀ (r : ℕ) (ψ : Fin r → ↥K), Iso (e r ψ) = W r (fun i => (ψ i).1)) ∧
    (∀ (U_F : F →L[ℂ] F) (U_H : H →L[ℂ] H) (u_1 : ↥K → ↥K),
      (∀ (r : ℕ) (ψ : Fin r → ↥K), U_F (e r ψ) = e r (fun i => u_1 (ψ i))) →
      (∀ (r : ℕ) (ψ : Fin r → ↥K), U_H (W r (fun i => (ψ i).1)) = W r (fun i => (u_1 (ψ i)).1)) →
      ∀ v : F, U_H (Iso v) = Iso (U_F v))
/-! ### The hypotheses, which are cited results, and the conclusion -/
/-- (1) [DSS, Theorem 1.1], Griffiths' inequalities, [ADS]: the influence of the faces of a cube on
a spin is largest at zero field, is at most its value at `β_c`, and vanishes there as the cube
grows. -/
def FaceInfluence {reg : Regime} (seq : RegimeSequence reg) : Prop := (∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)),
     pmDiff (seq.β k) (seq.β_pos k).le (seq.h k) n v hv1 ≤ pmDiff (seq.β k) (seq.β_pos k).le 0 n v hv1) ∧
   (∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)),
     pmDiff (seq.β k) (seq.β_pos k).le 0 n v hv1 ≤ pmDiff seq.β_c seq.hβc.le 0 n v hv1) ∧
   (∀ v : ℤ × ℤ × ℤ, ∃ m_seq : ℕ → ℝ, Tendsto m_seq atTop (nhds 0) ∧
     ∀ n : ℕ, v ∈ cubePts (0, 0, 0) n → ∀ hv1 : v ∈ cubePts (0, 0, 0) (n + 1), pmDiff seq.β_c seq.hβc.le 0 n v hv1 ≤ 2 * m_seq n)
/-- (2) [DSS, Corollary 1.3]: `0 ≤ Cov(σ_i, σ_j) ≤ G_c (i - j)` in every external field, also given
other spins, and `Cov(σ_i, σ_j) ≤ G_β k (i - j)` at the inverse temperature `β k`. -/
def CovarianceBounds {reg : Regime} (seq : RegimeSequence reg) (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ) : Prop := (∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧ G_c (-v) = G_c v) ∧
  (∀ (k n : ℕ) (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
     let M := freeCubeWithField seq k n h_ext
     (∀ i j : ↥(cubePts (0, 0, 0) n), 0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
       M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1) ∧
       M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_β k (i.1 - j.1)) ∧
     (∀ (C : Finset ↥(cubePts (0, 0, 0) n)) (τ : SpinConfig C) (i j : ↥(cubePts (0, 0, 0) n)),
       0 ≤ condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
       condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1)))
/-- (3) [Huang], [Mag, Section 2], [Therm, (1.3)-(1.5)]: the comparison function `G_c` is
comparable to `A` under the specified power bounds below `3/2`. `s_scale l` is
comparable to `l³ √(A l)`, and its square bounds the sum of `G_c (i - j)` with Gaussian weights of
width `l`. -/
def CriticalScale {reg : Regime} (seq : RegimeSequence reg) (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (A : ℕ → ℝ) : Prop :=
  ∃ (c_G C_G c_A C_A p_minus p_plus c_s C_s : ℝ), 0 < c_G ∧ 0 < C_G ∧ 0 < c_A ∧ 0 < C_A ∧
   0 < p_minus ∧ p_minus ≤ p_plus ∧ p_plus < 3 / 2 ∧ 0 < c_s ∧ 0 < C_s ∧
   (∀ l : ℕ, 1 ≤ l → 0 < A l ∧ 0 < seq.s_scale l) ∧ (∀ v : ℤ × ℤ × ℤ,
     let d := max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))
     c_G * A d ≤ G_c v ∧ G_c v ≤ C_G * A d) ∧ (∀ l L : ℕ, 1 ≤ l → l ≤ L → c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
     A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) ∧ (∀ (r N : ℕ), 1 ≤ r → (∑ i ∈ cubePts (0, 0, 0) N, ∑ j ∈ cubePts (0, 0, 0) N,
       Real.exp (-((sqNorm i + sqNorm j) / (r : ℝ) ^ 2)) * G_c (i - j)) ≤ (seq.s_scale r) ^ 2) ∧
   (∀ l : ℕ, 1 ≤ l → c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧ seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l))
/-- (4) [Huang, Theorem 1.1]: the rescaled sums of `G_c` converge, and the critical field `P_Φ` has
finite fourth moments, mean zero, the two-point function `c_Φ |x - y|^(-2Δ)` and a negative fourth
cumulant at tests that are nonnegative and not zero. Then a block for each regime ([Hot], [Mag]). -/
def CriticalAndRegimeLimits {reg : Regime} (seq : RegimeSequence reg) (Δ : ℝ)
    (G_c : (ℤ × ℤ × ℤ) → ℝ) (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ) (A : ℕ → ℝ) : Prop :=
  -- the models and fields of `seq`; the `match` below binds the name `seq` again in each branch
  let freeCubeWithField := freeCubeWithField seq
  let freeCubeModel := freeCubeModel seq
  let smearInf := smearInf seq
  ∃ (C_crit c_Φ : ℝ) (P_Φ : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) (_ : IsProbabilityMeasure P_Φ),
   0 ≤ C_crit ∧ 0 < c_Φ ∧ (∀ g : (ℝ × ℝ × ℝ) → ℝ, IsTest g → (∀ x, 0 ≤ g x) →
     ∀ L : ℕ, (∀ x : ℝ × ℝ × ℝ, (L : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
       Tendsto (fun k => (1 / (seq.s_scale (seq.R k)) ^ 2) *
           ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), ∑ j ∈ cubePts (0, 0, 0) (L * seq.R k),
             g (pt (seq.R k) i) * g (pt (seq.R k) j) * G_c (i - j))
         atTop (nhds (C_crit * I_cont Δ g))) ∧
   (∀ f, IsTest f → Integrable (fun ω => (ω f) ^ 4) P_Φ) ∧
   (∀ f, IsTest f → (∫ ω, ω f ∂P_Φ) = 0) ∧ (∀ f g, IsTest f → IsTest g → (∫ ω, ω f * ω g ∂P_Φ) =
       c_Φ * ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), f p.1 * g p.2 * K_cont Δ p.1 p.2 ∂volume) ∧
   (∀ f, IsTest f → (∀ x, 0 ≤ f x) → (∃ x, 0 < f x) →
     let a2 := ∫ ω, (ω f) ^ 2 ∂P_Φ
     let a4 := ∫ ω, (ω f) ^ 4 ∂P_Φ
     a4 - 3 * a2 ^ 2 < 0) ∧ (match reg with
   -- [Hot, Proposition 3.3, Theorem 7.1, (8.1)]: susceptibility and exponential decay
   | .thermal _ => (∃ (c_χ C_χ C_hot c_hot : ℝ) (k₂ : ℕ), 0 < c_χ ∧ 0 < C_χ ∧ 0 < C_hot ∧
     0 < c_hot ∧ (∀ (k : ℕ) (S_box : Finset (ℤ × ℤ × ℤ)), ∑ v ∈ S_box, G_β k v ≤ seq.χ k) ∧
       (∀ k ≥ k₂, c_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ≤ seq.χ k ∧ seq.χ k ≤ C_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ∧
         ∀ v : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist v 0 →
           G_β k v ≤ C_hot * A (seq.R k) * Real.exp (-c_hot * (eucDist v 0 / (seq.R k : ℝ))))) ∧
     -- [Hot, Theorem 1.1]: the zero-field limit `P₀` and the field of law `P_Φ` scaled by `c_sd > 0` in its short-distance limit
     (∃ (P₀ : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) (_ : IsProbabilityMeasure P₀)
       (c_sd : ℝ), 0 < c_sd ∧ IsLinearOnTests P₀ ∧ (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 → ∀ f, IsTest f →
           (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P₀) =
             ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀) ∧
       (∀ (μ0 : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)), (∀ k, IsProbabilityMeasure (μ0 k)) →
         (∀ k, IsInfiniteVolumeLimit (fun n => freeCubeWithField k n (fun _ => 0)) (μ0 k)) →
         ∀ f, IsTest f →
           let smearXi : ℕ → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k σ =>
             (Real.sqrt (seq.χ k * (seq.ξ k) ^ 3))⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, f (ptReal (seq.ξ k) i) * spinVal (σ i)
           Tendsto (fun k => ∫ σ, Complex.exp (Complex.I * (smearXi k σ : ℂ)) ∂(μ0 k))
             atTop (nhds (∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀))) ∧
       (∀ f, IsTest f → ∀ (b : ℕ → ℝ), (∀ n, 0 < b n) → Tendsto b atTop (nhds 0) →
         let fb : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun n x =>
           (b n) ^ (-3 : ℤ) * f (x.1 / b n, x.2.1 / b n, x.2.2 / b n)
         Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * (((b n) ^ Δ * ω (fb n) : ℝ) : ℂ)) ∂P₀)
           atTop (nhds (∫ ω, Complex.exp (Complex.I * ((c_sd * ω f : ℝ) : ℂ)) ∂P_Φ)))) ∧
     -- Kolmogorov's extension theorem with Lévy's continuity theorem
     (∀ (φ_lim : ((ℝ × ℝ × ℝ) → ℝ) → ℂ) (μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)),
       (∀ k, IsProbabilityMeasure (μ k)) → (∀ f, IsTest f → Tendsto
         (fun k => ∫ σ, Complex.exp (Complex.I * (smearInf k f σ : ℂ)) ∂(μ k))
         atTop (nhds (φ_lim f))) → (∃ C : ℝ, ∀ f, IsTest f → ‖φ_lim f - 1‖ ≤
         C * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂volume) + ∫ x : ℝ × ℝ × ℝ, |f x| ∂volume)) →
       ∃ (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) (_ : IsProbabilityMeasure P),
         (∀ f, ¬ IsTest f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧ IsLinearOnTests P ∧
         (∀ f, IsTest f → ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P = φ_lim f))
   -- [Mag, Theorems 1.1 and 1.2, (1.3), (2.3), and the proof of Theorem 1.1]
   | .magnetic _ _ => (∀ (μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)), (∀ k, IsProbabilityMeasure (μ k)) →
       (∀ k, IsInfiniteVolumeLimit (freeCubeModel k) (μ k)) →
       (∃ (C_mag c_mag c_lo : ℝ) (k₂ : ℕ), 0 < C_mag ∧ 0 < c_mag ∧ 0 < c_lo ∧ ∀ k ≥ k₂, (∀ i : ℤ × ℤ × ℤ,
             |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_mag * seq.S k / (seq.R k : ℝ) ^ 3) ∧
           (∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist i j → 4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
               (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤
               C_mag * A (seq.R k) * Real.exp (-c_mag * (eucDist i j / (seq.R k : ℝ)))) ∧
           (∀ i j : ℤ × ℤ × ℤ, norm3 (pt (seq.R k) i - (0, 0, -2)) ≤ 1 / 2 → norm3 (pt (seq.R k) j - (0, 0, 2)) ≤ 1 / 2 →
             c_lo * A (seq.R k) ≤ 4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                 (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal))) ∧
       (∃ (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) (_ : IsProbabilityMeasure P),
         (∀ f, ¬ IsTest f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧ IsLinearOnTests P ∧
         (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) → ∀ t : Fin d → ℝ, Tendsto
               (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d,
                 t l * smearInf k (g l) σ : ℝ) : ℂ)) ∂(μ k)) atTop
               (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) ∧
         (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 → ∀ f, IsTest f →
             (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P) =
               ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P) ∧
         (∀ f, IsTest f → Integrable (fun ω => (ω f) ^ 4) P) ∧ IsNotGaussian P)))
/-- (5) [Hot, Proposition 3.3 and Theorem 7.1], [Therm, (1.5)]: in the thermal regime `G_β k` stays
close to `G_c` up to distances of order `ξ k`. In the magnetic regime, where `β k = β_c`, both are
assumed equal. -/
def NearCritical {reg : Regime} (seq : RegimeSequence reg) (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ) (A : ℕ → ℝ) : Prop :=
  match reg with
  | .thermal _ => ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ (c_N : ℝ) (k_δ : ℕ), 0 < c_N ∧
        ∀ k ≥ k_δ, ∃ N : ℕ, c_N * seq.ξ k ≤ (N : ℝ) ∧ ∀ v : ℤ × ℤ × ℤ,
            let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
            1 ≤ d → d < N → 0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d
  | .magnetic _ _ => ∀ (k : ℕ) (v : ℤ × ℤ × ℤ), G_β k v = G_c v
/-- (6) [Therm, Lemma 2.3]: a local bound for the influence of a small cube on an increasing
function of the spins outside the larger cube. -/
def LocalInfluence {reg : Regime} (seq : RegimeSequence reg) (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ) (A : ℕ → ℝ) : Prop :=
  ∃ L : ℕ, 1 ≤ L ∧ ∀ a₀ : ℝ, 0 < a₀ → ∃ (δ K M_win : ℝ), 0 < δ ∧ 0 < K ∧ 1 ≤ M_win ∧
     ∀ (k n a : ℕ) (z : ℤ × ℤ × ℤ), 1 ≤ a → (∀ v : ℤ × ℤ × ℤ,
         let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
         1 ≤ d → (d : ℝ) ≤ M_win * ((L * a : ℕ) : ℝ) → 0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d) →
       cubePts z (4 * L * a) ⊆ cubePts (0, 0, 0) n → ∀ (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
         (∀ v : ↥(cubePts (0, 0, 0) n), v.1 ∈ cubePts z (L * a) → h_ext v = 0) →
         let M₀ := freeCubeWithField seq k n h_ext
         let B : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v => v.1 ∈ cubePts z a)
         let LB : Finset ↥(cubePts (0, 0, 0) n) := Finset.univ.filter (fun v =>
           v.1 ∈ cubePts z (L * a))
         let Z_B : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ :=
           fun σ => (∑ i ∈ B, spinVal (σ i)) / ((B.card : ℝ) * Real.sqrt (A a))
         ∀ F : SpinConfig ↥(cubePts (0, 0, 0) n) → ℝ, Monotone F → (∀ σ₁ σ₂, (∀ v, v ∉ LB → σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
           M₀.pinOsc F B ≤ a₀ * M₀.pinOsc F LB + K * M₀.cov F Z_B
/-- (7) [Huang, Corollary 14.10]: fixed spins on a separate set `S` raise the probability of
constant spins on `D` at most by the factor `c_H κ`, if the diameter of `D` is at most `κ` times its
distance from `S`. -/
def SeparationBound {reg : Regime} (seq : RegimeSequence reg) : Prop :=
  ∃ c_H : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → 1 ≤ c_H κ) ∧ ∀ (k n : ℕ) (κ : ℝ), 0 < κ →
     let M := freeCubeModel seq k n
     ∀ (D S : Finset ↥(cubePts (0, 0, 0) n)), Disjoint D S →
       (∀ u ∈ D, ∀ u' ∈ D, ∀ x ∈ D, ∀ y ∈ S, eucDist u.1 u'.1 ≤ κ * eucDist x.1 y.1) →
       ∀ (e : Bool) (η : SpinConfig S), M.condExpect S η (fun σ => if ∀ v : D, σ v.1 = e then
             (∑ ρ' ∈ pinConfigs D (fun _ => e), M.prob ρ')⁻¹ else 0) ≤ c_H κ
/-- (8) [Huang, Corollary 14.10]: if the faces of the cube `Q_{4 R_k}(0)` are fixed too, the law of
the spins near `0` changes only by bounded factors. -/
def FaceBound {reg : Regime} (seq : RegimeSequence reg) : Prop :=
  ∃ (c_lo c_hi : ℝ) (k_H : ℕ), 0 < c_lo ∧ 0 < c_hi ∧ ∀ k : ℕ, k_H ≤ k →
      let M4 := freeCubeModel seq k (4 * seq.R k)
      let S : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k)) := (Finset.univ : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))).filter
          (fun u => u.1 ∈ cubeFaces (0, 0, 0) (4 * seq.R k))
      ∀ (D C : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))), D.Nonempty → (∀ u ∈ D, u.1 ∈ cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
        ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
          let indD : SpinConfig ↥(cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
            fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
          let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
          c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧ M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD
/-- Input 1. [Fröhlich, Theorem 2.6 with its Remark]: Osterwalder-Schrader reconstruction, for every
law `Q` and field `X`. Each clause is printed there or is one textbook step from it (see
WHAT_TO_READ.md). -/
def FroehlichReconstruction : Prop :=
  ∀ (Q : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) [IsProbabilityMeasure Q]
   (X : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ),
   let L : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ := fun f => ∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂Q
   -- `X` is linear in the test function, with moments of order `C^n √(n!)`
   (∀ f, AEMeasurable (X f) Q) → (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
     X (a • f + b • g) =ᵐ[Q] fun ω => a * X f ω + b * X g ω) →
   (∃ (r : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
     Integrable (fun ω => ∏ i : Fin n, X (f i) ω) Q ∧ |∫ ω, ∏ i : Fin n, X (f i) ω ∂Q| ≤
       C ^ n * Real.sqrt (Nat.factorial n : ℝ) * ∏ i : Fin n, p_r r (f i)) →
   -- Axiom A: Euclidean invariance
   (∀ T, IsEuclMap T → ∀ (f f' : SchwartzMap (ℝ × ℝ × ℝ) ℝ), (∀ x, f' x = f (T x)) → L f' = L f) →
   -- Axiom B: reflection positivity
   (∀ (n : ℕ) (f f_refl : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (c : Fin n → ℂ),
     (∀ i, tsupport (f i : (ℝ × ℝ × ℝ) → ℝ) ⊆ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2}) → (∀ i x, f_refl i x = f i (refl3 x)) →
     0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * L (f j - f_refl i)).re) →
   -- Axiom C1: a bound for the two-point function between time slices
   (∀ h₁ h₂ : SchwartzMap (ℝ × ℝ) ℝ, ∃ C : ℝ, ∀ α β : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α →
     HasCompactSupport α → ContDiff ℝ (⊤ : ℕ∞) β → HasCompactSupport β →
       ∀ F₁ F₂ : SchwartzMap (ℝ × ℝ × ℝ) ℝ, (∀ x : ℝ × ℝ × ℝ, F₁ x = h₁ (x.1, x.2.1) * α x.2.2) →
         (∀ x : ℝ × ℝ × ℝ, F₂ x = h₂ (x.1, x.2.1) * β x.2.2) → |∫ ω, X F₁ ω * X F₂ ω ∂Q| ≤
           C * (∫ t : ℝ, |α t| ∂volume) * (∫ t : ℝ, |β t| ∂volume)) →
   -- Axiom C2: exponential moments of the field in a time slab
   (∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1) ∧ (∀ t : ℝ, g (-t) = g t) ∧
     (∀ t : ℝ, 1 ≤ |t| → g t = 0) ∧ (∀ t : ℝ, |t| ≤ 1 / 2 → g t = 1) ∧
     ∃ (r : ℕ) (A_f c_f : ℝ), 0 < A_f ∧ ∀ h : SchwartzMap (ℝ × ℝ) ℝ, A_f * q_r r h ≤ 1 →
         ∃ K : ℝ, ∀ T : ℝ, 0 ≤ T → ∀ F : SchwartzMap (ℝ × ℝ × ℝ) ℝ, (∀ x : ℝ × ℝ × ℝ,
               F x = h (x.1, x.2.1) * (if |x.2.2| ≤ T then 1 else g (|x.2.2| - T))) →
             Integrable (fun ω => Real.exp (X F ω)) Q ∧ Integrable (fun ω => Real.exp (-X F ω)) Q ∧
             (∫ ω, Real.exp (X F ω) ∂Q) ≤ K * Real.exp (c_f * T) ∧ (∫ ω, Real.exp (-X F ω) ∂Q) ≤ K * Real.exp (c_f * T)) →
   -- Conclusion: a local scalar field, `Φ [f₁, …, f_n] = φ(f₁) ⋯ φ(f_n) Ω`, with unitary
   -- translations `U` and boosts `B₁`, `B₂`
   ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
     (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H) (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
     (B₁ B₂ : ℝ → (H →L[ℂ] H)) (R_t : ℝ → (H →L[ℂ] H))
     (P_ord : ∀ n : ℕ, ((Fin n → ℝ × ℝ × ℝ) → ℂ) → H) (S_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ × ℝ) → ℂ)
     (V_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ) → (Fin n → ℂ) → ℂ),
     (∀ (P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b : ℂ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
       Φ (P ++ (a • f + b • g) :: Q') = a • Φ (P ++ f :: Q') + b • Φ (P ++ g :: Q')) ∧
     ‖Φ []‖ = 1 ∧ (∀ f f_c : SchwartzMap (ℝ × ℝ × ℝ) ℂ, (∀ x, f_c x = star (f x)) →
       ∀ P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ), @inner ℂ H _ (Φ P) (Φ (f :: Q')) = @inner ℂ H _ (Φ (f_c :: P)) (Φ Q')) ∧
     closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ ∧
     (∀ (P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
       (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ), (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
       Φ (P ++ f :: g :: Q') = Φ (P ++ g :: f :: Q')) ∧ U (0, 0, 0) = ContinuousLinearMap.id ℂ H ∧ (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) ∧
     (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun a => U a ψ)) ∧
     (∀ a (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ), (∀ f x, T f x = f (x - a)) → ∀ L', U a (Φ L') = Φ (L'.map T)) ∧
     IsBoost Λ₁ Φ U B₁ ∧ IsBoost Λ₂ Φ U B₂ ∧
     -- temperedness, spectrum in the forward cone, and `R_t t = e^{-t H}`
     (∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
       L'.length = n → ‖@inner ℂ H _ (Φ []) (Φ L')‖ ≤ C * (L'.map (p_c J)).prod) ∧
     (∀ (ψ : H) (ν : Measure (ℝ × ℝ × ℝ)), IsFiniteMeasure ν → (∀ a, @inner ℂ H _ ψ (U a ψ) =
         ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂ν) →
       ν {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) ∧
     (∀ (ψ : H) (ν : Measure (ℝ × ℝ × ℝ)), IsFiniteMeasure ν → (∀ a, @inner ℂ H _ ψ (U a ψ) =
         ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂ν) →
       ∀ t : ℝ, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) = ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂ν : ℝ) : ℂ)) ∧
     -- the vectors `P_ord n f` of Schwartz time-ordered tests have dense span and depend continuously on `f`
     P_ord 0 (fun _ => (1 : ℂ)) = Φ [] ∧
     (∀ (n : ℕ) (a b : ℂ) (f g : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f → OrdTest n g →
       P_ord n (fun x => a * f x + b * g x) = a • P_ord n f + b • P_ord n g) ∧
     closure (Submodule.span ℂ {v : H | ∃ (n : ℕ) (f : SchwartzMap (Fin n → ℝ × ℝ × ℝ) ℂ),
       (∀ x, x ∉ Ord n → f x = 0) ∧ v = P_ord n f} : Set H) = Set.univ ∧
     (∀ n : ℕ, ContinuousOn (fun f : SchwartzMap (Fin n → ℝ × ℝ × ℝ) ℂ => P_ord n f)
       {f | ∀ x, x ∉ Ord n → f x = 0}) ∧ (∀ (k n : ℕ) (g : (Fin k → ℝ × ℝ × ℝ) → ℂ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ),
       OrdTest k g → OrdTest n f → @inner ℂ H _ (P_ord k g) (P_ord n f) = ∫ y : Fin k → ℝ × ℝ × ℝ, ∫ x : Fin n → ℝ × ℝ × ℝ,
           star (g y) * f x * S_fn (k + n) (Fin.append (fun i => refl3 (y i)) x) ∂volume ∂volume) ∧
     (∀ (t : ℝ), 0 ≤ t → ∀ (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f →
       R_t t (P_ord n f) = P_ord n (fun x => f (fun i => trans3 (0, 0, t) (x i)))) ∧
     (∀ (a : ℝ × ℝ) (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f →
       U (a.1, a.2, 0) (P_ord n f) = P_ord n (fun x => f (fun i => trans3 (a.1, a.2, 0) (x i)))) ∧
     -- the moments `S_fn` of `X` continue analytically to the Wightman functions
     (∀ n : ℕ, ContinuousOn (S_fn n) (NC n)) ∧ (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
       (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℝ)) → (∀ i j, i ≠ j → Disjoint
         (tsupport (f i : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (f j : (ℝ × ℝ × ℝ) → ℝ))) →
       ((∫ ω, ∏ i : Fin n, X (f i) ω ∂Q : ℝ) : ℂ) = ∫ x : Fin n → ℝ × ℝ × ℝ, S_fn n x * ∏ i : Fin n, ((f i (x i) : ℝ) : ℂ) ∂volume) ∧
     (∀ n : ℕ, ContinuousOn (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℂ) => V_fn n p.1 p.2)
       (Set.univ ×ˢ DomD n)) ∧ (∀ (n : ℕ) (x_sp : Fin n → ℝ × ℝ), DifferentiableOn ℂ (V_fn n x_sp) (DomD n)) ∧
     (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℂ) (s : Fin n → ℝ),
       (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℂ)) → (∀ i j, i < j → s i < s j) →
       Tendsto (fun ε : ℝ => ∫ x : Fin n → ℝ × ℝ × ℝ, V_fn n (spaceOf x) (fun l =>
             ((x l).2.2 : ℂ) + ((ε * s l : ℝ) : ℂ) * Complex.I) * ∏ l : Fin n, f l (x l) ∂volume)
         (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (@inner ℂ H _ (Φ []) (Φ (List.ofFn f))))) ∧
     (∀ (n : ℕ) (x : Fin n → ℝ × ℝ × ℝ), (∀ i j, i < j → (x i).2.2 < (x j).2.2) →
       S_fn n x = V_fn n (spaceOf x) (fun l => (((x l).2.2 : ℝ) : ℂ) * Complex.I))
/-- Input 2. The joint spectral theorem for a strongly continuous unitary representation `U` of
`ℝ³`. -/
def JointSpectralTheorem : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
   (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)), U (0, 0, 0) = ContinuousLinearMap.id ℂ H →
   (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) → (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) →
   (∀ ψ, Continuous (fun a => U a ψ)) →
   ∃ (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H)) (μ : H → Measure (ℝ × ℝ × ℝ))
     (_ : ∀ ψ, IsFiniteMeasure (μ ψ)), (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) ∧
     (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)) ∧
     (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)) ∧ (∀ ψ a, @inner ℂ H _ ψ (U a ψ) = ∫ k : ℝ × ℝ × ℝ,
         Complex.exp (Complex.I * ((k.1 * a.1 + k.2.1 * a.2.1 + k.2.2 * a.2.2 : ℝ) : ℂ)) ∂(μ ψ))
/-- Input 3. [BDW, Theorem 2.3]: Lévy's continuity theorem on `S'(ℝ³)` with its strong topology. -/
def LevyContinuity : Prop :=
  letI : MeasurableSpace (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) := borel _
  ∀ (ν_seq : ℕ → Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
    [∀ k, IsProbabilityMeasure (ν_seq k)] (L_fn : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ),
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, Tendsto (fun k => ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ,
          Complex.exp (Complex.I * (T f : ℂ)) ∂(ν_seq k))
        atTop (nhds (L_fn f))) → ContinuousAt L_fn 0 → ∃ (ν : Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
      (_ : IsProbabilityMeasure ν), (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, Complex.exp (Complex.I * (T f : ℂ)) ∂ν = L_fn f) ∧
      ∀ (φ : BoundedContinuousFunction (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) ℝ), Tendsto
          (fun k => ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂(ν_seq k)) atTop
          (nhds (∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂ν))
/-- The conclusion of the theorem, from (I-0) to (G9). It speaks of the laws `μ k` of the spins on
`ℤ³`, the law `P` of the limiting field, the field `X_bar` on Schwartz functions, its reflection
space `H_OS` with the semigroup `S_semi`, and the mass `m`. -/
def StableParticlesAndScattering {reg : Regime} (seq : RegimeSequence reg) (Δ : ℝ) : Prop :=
  ∃ (μ : ℕ → Measure ((ℤ × ℤ × ℤ) → Bool)) (_ : ∀ k, IsProbabilityMeasure (μ k))
    (P : Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ)) (_ : IsProbabilityMeasure P)
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
    (_ : CompleteSpace H_OS) (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) (m : ℝ),
    -- (I-0) `μ k` is the infinite-volume limit of the Ising models on free cubes, at `β k`, `h k`.
    (∀ k, IsInfiniteVolumeLimit (freeCubeModel seq k) (μ k)) ∧
    -- (I) Theorem 2.1. For given tests, `X_bar` is almost surely linear, and almost surely equal to
    -- `ω` if the test has compact support. It is the limit in law and with all moments:
    ((∀ f, AEMeasurable (X_bar f) P) ∧ (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
        X_bar f =ᵐ[P] (fun ω => ω f)) ∧
      (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
        X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) ∧
      (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ), Tendsto
          (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d,
            t l * smearSchwartz seq k (g l) σ : ℝ) : ℂ)) ∂(μ k)) atTop
          (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P))) ∧
      (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ), Tendsto
          (fun k => ∫ σ, ∏ l : Fin d, smearSchwartz seq k (g l) σ ∂(μ k)) atTop
          (nhds (∫ ω, ∏ l : Fin d, X_bar (g l) ω ∂P))) ∧
      -- the two bounds and the constant mean
      (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧ ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
          (∀ a : ℝ, Integrable (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
          Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
            C_proxy * I_cont Δ (fun x => |f x|) ∧
          (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤ C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂volume ∧
          (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂volume) ∧
      -- Euclidean invariance
      (∀ (T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)), IsEuclMap T → ∀ (f f' : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
        (∀ x, f' x = f (T x)) → (∫ ω, Complex.exp (Complex.I * (X_bar f' ω : ℂ)) ∂P) =
            ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P) ∧
      MeasurePreserving ϑ P P ∧ (∀ a : ℝ × ℝ × ℝ, MeasurePreserving (transΩ a) P P) ∧ IsNotGaussian P ∧
      -- the reflection space of the field at positive times, with its semigroup; only constants do
      -- not change in time, and the gap `m` is already the gap of the linear functions
      (let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
        fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
       let oneVec : H_OS := ι (fun _ => (1 : ℂ))
       let iVec : H_OS := ι (fun _ => Complex.I)
       let Centered : Set H_OS := {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
       let R_centered : Set ℝ := {r : ℝ | ∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t → ‖S_semi t v‖ ≤ Real.exp (-r * t) * ‖v‖}
       let R_linear : Set ℝ := {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
          ‖S_semi t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
       closure (ι '' 𝒜_cyl) = Set.univ ∧ (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl, @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) ∧
       S_semi 0 = ContinuousLinearMap.id ℝ H_OS ∧ (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖) ∧ (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S_semi t u)) ∧
       (∀ u : H_OS, ContinuousOn (fun t : ℝ => S_semi t u) (Set.Ici 0)) ∧
       0 < m ∧ BddAbove R_centered ∧ m = sSup R_centered ∧ (∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t → ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖ ∧
         @inner ℝ H_OS _ v (S_semi t v) ≤ Real.exp (-m * t) * ‖v‖ ^ 2) ∧
       (∀ u : H_OS, (∃ t : ℝ, 0 < t ∧ S_semi t u = u) → ∃ a b : ℝ, u = a • oneVec + b • iVec) ∧ BddAbove R_linear ∧ sSup R_linear = m)) ∧
    -- (I-b) The lattice fields are tempered distributions, and the limit of their characteristic
    -- functions is continuous at `0`.
    (let L_char : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
       fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
     (∀ (k : ℕ) (σ_spin : (ℤ × ℤ × ℤ) → Bool),
       ∃ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, ∀ f, T f = smearSchwartz seq k f σ_spin) ∧
     (∀ (k : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ), Measurable (smearSchwartz seq k f)) ∧ (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, Tendsto
         (fun k => ∫ σ_spin, Complex.exp (Complex.I * (smearSchwartz seq k f σ_spin : ℂ)) ∂(μ k))
         atTop (nhds (L_char f))) ∧ (∃ C : ℝ, ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, ‖L_char f - 1‖ ≤
       C * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂volume) + ∫ x : ℝ × ℝ × ℝ, |f x| ∂volume)) ∧ ContinuousAt L_char 0) ∧
    -- (I-c) Theorem 2.1, convergence in law on `S'(ℝ³)` of the lattice fields `fieldDist k` to `ν`.
    (letI : MeasurableSpace (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) := borel _
     let L_char : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
       fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
     ∃ (fieldDist : ℕ → ((ℤ × ℤ × ℤ) → Bool) → (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
       (ν : Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
       (_ : IsProbabilityMeasure ν), (∀ k, Continuous (fieldDist k)) ∧ (∀ k σ f, fieldDist k σ f = smearSchwartz seq k f σ) ∧
       (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, Complex.exp (Complex.I * (T f : ℂ)) ∂ν = L_char f) ∧
       ∀ (φ : BoundedContinuousFunction (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) ℝ), Tendsto (fun k =>
           ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂(Measure.map (fieldDist k) (μ k)))
           atTop (nhds (∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂ν))) ∧
    -- (II) Theorem 3.1. For every `b > 0` and `0 < ν < m` there are `C`, `k0` and `d0 ≥ 1` such
    -- that, for `k ≥ k0` and `d ≥ d0`, an event `A` in the cube of radius `b R` at `x` and an event
    -- `D` at distance at least `d R` from `x`, both of positive probability, are independent up to
    -- a factor `exp(± C e^{-ν d})`.
    (let EventB_b : ℝ → ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun b R x =>
       {A | ∃ Af : Finset (SpinConfig ↥(cubePts x (Nat.ceil (b * (R : ℝ))))),
         A = {σ | (fun v : ↥(cubePts x (Nat.ceil (b * (R : ℝ)))) => σ v.1) ∈ Af}}
     let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
       {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)), (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤
           ((y.1 - x.1 : ℤ) : ℝ) ^ 2 + ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
         D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
     ∀ (b ν : ℝ), 0 < b → 0 < ν → ν < m → ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
       ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d → ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
         A ∈ EventB_b b (seq.R k) x → @MeasurableSet ((ℤ × ℤ × ℤ) → Bool)
           (MeasurableSpace.generateFrom (FinCylU_Z3 (seq.R k) d x)) D →
         0 < (μ k A).toReal → 0 < (μ k D).toReal → 0 < (μ k (A ∩ D)).toReal ∧
           |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤ C * Real.exp (-ν * d)) ∧
    -- Theorem 4.1 and Lemmas 4.2–4.4 for the same spin laws and mass.
    (∃ (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        letI := prod_neZero_of_pos seq k w1 hw1
        letI := prod_neZero_of_pos seq k w2 hw2
        TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
          (torusConfig_card_pos seq k w1 w2 hw1 hw2))
      (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
      (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        letI := prod_neZero_of_pos seq k w1 hw1
        letI := prod_neZero_of_pos seq k w2 hw2
        SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ), (∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        letI := prod_neZero_of_pos seq k w1 hw1
        letI := prod_neZero_of_pos seq k w2 hw2
        IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
          (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2)) ∧ (∃ K : ℕ, ∃ c : ℝ, ∃ w0 k0 : ℕ, 1 ≤ K ∧ 0 < c ∧
        ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2), w0 ≤ w → k0 ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          ∀ t : ℝ, (lw : ℝ) ≤ t → 0 ≤ (spec k w1 w2 hw1 hw2).traceAt t - 1 ∧ (spec k w1 w2 hw1 hw2).traceAt t - 1 ≤ Real.exp (-c * t)) ∧
      (∀ γ : ℝ, 0 < γ → γ < m →
        ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w → (spec k w w hw hw).HasGapAtLeast γ) ∧ (∀ y : ℝ, 0 < y → y < 2 * m →
        ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
          ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j → ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
              C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧ (∃ C c : ℝ, ∃ k0 w0 : ℕ, 0 < C ∧ 0 < c ∧
        ∀ (k w : ℕ), k0 ≤ k → ∀ (hw : max w0 100 ≤ w),
          let R := seq.R k
          let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w0 100) hw))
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
          ∀ (x : ℤ × ℤ × ℤ) (f : SpinConfig ↥(cubePts x r_A) → ℝ) (B_f : ℝ), (∀ τ, |f τ| ≤ B_f) →
            let emb_A : ↥(cubePts x r_A) → TorusBox w w w R := fun u =>
              (((u.1.1 - x.1 : ℤ) : ZMod N), ((u.1.2.1 - x.2.1 : ℤ) : ZMod N), ((u.1.2.2 - x.2.2 : ℤ) : ZMod N))
            let emb_A_cyl : ↥(cubePts x r_A) → Fin N × TorusRow w w R := fun u =>
              (Fin.ofNat N (k_off + Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ))),
               (((u.1.1 - x.1 : ℤ) : ZMod N), ((u.1.2.1 - x.2.1 : ℤ) : ZMod N)))
            let E_cyl : ℝ := ∑ s : Fin N → SpinConfig (TorusRow w w R), (π (s (Fin.ofNat N 0)) *
                  ∏ j : Fin (N - 1), P_tr (s (Fin.ofNat N j.1)) (s (Fin.ofNat N (j.1 + 1)))) *
                f (fun u => s (emb_A_cyl u).1 (emb_A_cyl u).2)
            let E_cube : ℝ := M0.expect (fun σ => f (fun u => σ (emb_A u)))
            let E_bulk : ℝ := ∑ τ : SpinConfig ↥(cubePts x r_A), (μ k {σ | ∀ u : ↥(cubePts x r_A), σ u.1 = τ u}).toReal * f τ
            |E_cyl - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f ∧ |E_cube - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f)) ∧
    -- The quantum theory: `Φ [f₁, …, f_n] = φ(f₁) ⋯ φ(f_n) Ω`, translations `U`, boosts `B₁`, `B₂`,
    -- spectral projections `E` and measures `μ_spec` of energy and momentum, and `j : H → H_OS`.
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H) (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H))
      (B₁ B₂ : ℝ → (H →L[ℂ] H)) (R_t : ℝ → (H →L[ℂ] H)) (p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H)
      (S_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ × ℝ) → ℂ) (V_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ) → (Fin n → ℂ) → ℂ)
      (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H)) (μ_spec : H → Measure (ℝ × ℝ × ℝ))
      (_ : ∀ ψ, IsFiniteMeasure (μ_spec ψ)) (j : H →L[ℝ] H_OS),
      -- `K₁`: the single particles, with masses in `[m, 2m)`. `K_m`: those of mass `m`.
      let Ω : H := Φ []
      let K₁ : Set H := {ψ | μ_spec ψ {k | ¬ (0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m)} = 0}
      let K_m : Set H := {ψ | μ_spec ψ {k | ¬ (0 < k.2.2 ∧ mass k = m)} = 0}
      -- `MultFam n ψ S`: `n` orthogonal copies of the same spectrum, with masses in `S`.
      let MultFam : ∀ n : ℕ, (Fin n → H) → Set ℝ → Prop := fun n ψ S =>
        (∀ i : Fin n, @inner ℂ H _ Ω (ψ i) = 0 ∧ ψ i ≠ 0 ∧ μ_spec (ψ i) {k | mass k ∉ S} = 0) ∧
        (∀ i j_idx : Fin n, μ_spec (ψ i) = μ_spec (ψ j_idx)) ∧
        (∀ i j_idx : Fin n, i ≠ j_idx → ∀ a : ℝ × ℝ × ℝ, @inner ℂ H _ (ψ i) (U a (ψ j_idx)) = 0)
      let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
        fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
      let oneVec : H_OS := ι (fun _ => (1 : ℂ))
      -- (G1) Theorem 1.1(a): the Wightman axioms, with temperedness, locality and covariance.
      ((∀ (P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b : ℂ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
          Φ (P' ++ (a • f + b • g) :: Q') = a • Φ (P' ++ f :: Q') + b • Φ (P' ++ g :: Q')) ∧
        (∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ), L'.length = n → ‖Φ L'‖ ≤ C * (L'.map (p_c J)).prod) ∧
        ‖Ω‖ = 1 ∧ (∀ f f_c : SchwartzMap (ℝ × ℝ × ℝ) ℂ, (∀ x, f_c x = star (f x)) →
          ∀ P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ), @inner ℂ H _ (Φ P') (Φ (f :: Q')) = @inner ℂ H _ (Φ (f_c :: P')) (Φ Q')) ∧
        closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ ∧
        (∀ (P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
          (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
            (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) → Φ (P' ++ f :: g :: Q') = Φ (P' ++ g :: f :: Q')) ∧
        U (0, 0, 0) = ContinuousLinearMap.id ℂ H ∧ (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) ∧
        (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun a => U a ψ)) ∧
        (∀ a (T : SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ), (∀ f x, T f x = f (x - a)) → ∀ L', U a (Φ L') = Φ (L'.map T)) ∧
        IsBoost Λ₁ Φ U B₁ ∧ IsBoost Λ₂ Φ U B₂ ∧
        -- the joint spectrum of energy and momentum, in the closed forward cone
        (∀ A, MeasurableSet A → ∀ ψ, ((μ_spec ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) ∧
        (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)) ∧
        (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)) ∧ (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
          ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ_spec ψ)) ∧ (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
          ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ_spec ψ) : ℝ) : ℂ)) ∧
        (∀ ψ, μ_spec ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) ∧
        -- time-ordered products of the field; their inner products are moments of `X_bar`
        p_ord [] = Ω ∧ closure (Submodule.span ℂ {v : H | ∃ L', IsOrderedList L' ∧ v = p_ord L'} : Set H) = Set.univ ∧
        (∀ (L₁ L₂ : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L₁ → IsOrderedList L₂ →
          ∀ (s₁ s₂ : List (SchwartzMap (ℝ × ℝ × ℝ) ℝ))
            (hs₁ : s₁.length = L₁.length) (hs₂ : s₂.length = L₂.length), (∀ (i : Fin L₁.length) (x : ℝ × ℝ × ℝ),
              (s₁.get ⟨i.1, hs₁.symm ▸ i.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₁.get i (refl3 x)) → (∀ (j_idx : Fin L₂.length) (x : ℝ × ℝ × ℝ),
              (s₂.get ⟨j_idx.1, hs₂.symm ▸ j_idx.2⟩ : (ℝ × ℝ × ℝ) → ℝ) x = L₂.get j_idx x) → @inner ℂ H _ (p_ord L₁) (p_ord L₂) =
              ((∫ ω, (s₁.map (fun f => X_bar f ω)).prod *
                (s₂.map (fun g => X_bar g ω)).prod ∂P : ℝ) : ℂ)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ L', IsOrderedList L' →
          R_t t (p_ord L') = p_ord (L'.map (fun f x => f (trans3 (0, 0, t) x)))) ∧
        (∀ (a : ℝ × ℝ) (L' : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L' →
          U (a.1, a.2, 0) (p_ord L') = p_ord (L'.map (fun f x => f (trans3 (a.1, a.2, 0) x)))) ∧
        -- the moments `S_fn` of `X_bar` continue analytically to the Wightman functions
        (∀ n : ℕ, ContinuousOn (S_fn n) (NC n)) ∧ (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℝ)) → (∀ i j_idx, i ≠ j_idx → Disjoint
            (tsupport (f i : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (f j_idx : (ℝ × ℝ × ℝ) → ℝ))) →
          ((∫ ω, ∏ i : Fin n, X_bar (f i) ω ∂P : ℝ) : ℂ) = ∫ x : Fin n → ℝ × ℝ × ℝ,
              S_fn n x * ∏ i : Fin n, ((f i (x i) : ℝ) : ℂ) ∂volume) ∧
        (∀ n : ℕ, ContinuousOn (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℂ) => V_fn n p.1 p.2)
          (Set.univ ×ˢ DomD n)) ∧ (∀ (n : ℕ) (x_sp : Fin n → ℝ × ℝ), DifferentiableOn ℂ (V_fn n x_sp) (DomD n)) ∧
        (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℂ) (s : Fin n → ℝ), (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℂ)) →
          (∀ i j_idx, i < j_idx → s i < s j_idx) → Tendsto (fun ε : ℝ => ∫ x : Fin n → ℝ × ℝ × ℝ,
                V_fn n (spaceOf x) (fun l => ((x l).2.2 : ℂ) + ((ε * s l : ℝ) : ℂ) * Complex.I) *
                  ∏ l : Fin n, f l (x l) ∂volume)
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (@inner ℂ H _ Ω (Φ (List.ofFn f))))) ∧
        (∀ (n : ℕ) (x : Fin n → ℝ × ℝ × ℝ), (∀ i j_idx, i < j_idx → (x i).2.2 < (x j_idx).2.2) →
          S_fn n x = V_fn n (spaceOf x) (fun l => (((x l).2.2 : ℝ) : ℂ) * Complex.I)) ∧
        -- the vacuum is unique
        (∀ ψ : H, (∀ a : ℝ × ℝ × ℝ, U a ψ = ψ) → ∃ c : ℂ, ψ = c • Ω) ∧
        -- `H` is the reflection space of the field
        (∀ u v : H, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H _ u v).re) ∧ j Ω = oneVec ∧
        (∀ t : ℝ, 0 ≤ t → ∀ u : H, j (R_t t u) = S_semi t (j u)) ∧ (∀ f, IsPosTest f →
          j (p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • Ω) = ι (linCentered f)) ∧ Function.Surjective j ∧
        (∀ (u : H) (G : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ), G ∈ 𝒜_cyl → j u = ι G →
          j (Complex.I • u) = ι (fun ω => Complex.I * G ω) ∧
          ∀ a : ℝ × ℝ, j (U (a.1, a.2, 0) u) = ι (fun ω => G (transΩ (a.1, a.2, 0) ω)))) ∧
      -- (G2) The mass gap is exactly `m`.
      (0 < m ∧ (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 → μ_spec ψ {k | k.2.2 < m} = 0) ∧ (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
          μ_spec ψ {k | k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) < m ^ 2} = 0) ∧ (∀ ε : ℝ, 0 < ε → ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧
          μ_spec ψ {k | m + ε < k.2.2} = 0)) ∧
      -- (G3) The theory is not Gaussian: Wick's formula fails for a centered four-point function.
      (∃ f : Fin 4 → SchwartzMap (ℝ × ℝ × ℝ) ℂ,
        let w1 : Fin 4 → ℂ := fun i => @inner ℂ H _ Ω (Φ [f i])
        let w2 : Fin 4 → Fin 4 → ℂ := fun i j_idx => @inner ℂ H _ Ω (Φ [f i, f j_idx])
        let w3 : Fin 4 → Fin 4 → Fin 4 → ℂ := fun i j_idx k_idx =>
          @inner ℂ H _ Ω (Φ [f i, f j_idx, f k_idx])
        let w4 : ℂ := @inner ℂ H _ Ω (Φ [f 0, f 1, f 2, f 3])
        let W2c : Fin 4 → Fin 4 → ℂ := fun i j_idx => w2 i j_idx - w1 i * w1 j_idx
        let W4c : ℂ := w4 - w1 0 * w3 1 2 3 - w1 1 * w3 0 2 3 - w1 2 * w3 0 1 3 - w1 3 * w3 0 1 2 +
          w1 0 * w1 1 * w2 2 3 + w1 0 * w1 2 * w2 1 3 + w1 0 * w1 3 * w2 1 2 +
          w1 1 * w1 2 * w2 0 3 + w1 1 * w1 3 * w2 0 2 + w1 2 * w1 3 * w2 0 1 -
          3 * w1 0 * w1 1 * w1 2 * w1 3
        W4c ≠ W2c 0 1 * W2c 2 3 + W2c 0 2 * W2c 1 3 + W2c 0 3 * W2c 1 2) ∧
      -- Lemma 5.2. Orthonormal translates from separated masses or equal spectral copies.
      (∀ (b y₀ a : ℝ), m ≤ b → b < y₀ → y₀ < 2 * m → 0 < a → b ^ 2 + 2 * a ^ 2 < y₀ ^ 2 →
        ∀ (n : ℕ), ((∃ (I : Fin n → Set ℝ) (ψ : Fin n → H), (∀ i, MeasurableSet (I i) ∧ I i ⊆ Set.Icc m b) ∧
              (∀ i j_idx, i ≠ j_idx → Disjoint (I i) (I j_idx)) ∧
              (∀ i, @inner ℂ H _ Ω (ψ i) = 0 ∧ ψ i ≠ 0 ∧ μ_spec (ψ i) {k | mass k ∉ I i} = 0)) ∨
           (∃ ψ : Fin n → H, MultFam n ψ (Set.Icc m b))) →
          ∃ ξ : Fin n → H, (∀ i, ‖ξ i‖ = 1 ∧ @inner ℂ H _ Ω (ξ i) = 0 ∧ μ_spec (ξ i) {k | y₀ < k.2.2} = 0) ∧
            (∀ (i j_idx : Fin n) (x y : ℤ × ℤ), @inner ℂ H _
                (U ((x.1 : ℝ) * (Real.pi / a), (x.2 : ℝ) * (Real.pi / a), 0) (ξ i))
                (U ((y.1 : ℝ) * (Real.pi / a), (y.2 : ℝ) * (Real.pi / a), 0) (ξ j_idx)) = if i = j_idx ∧ x = y then 1 else 0)) ∧
      -- (G5) Theorem 1.1(b), Proposition 5.3: for each `b < 2m`, finitely many masses in `[m, b]`, of finite multiplicity.
      (∀ b : ℝ, m ≤ b → b < 2 * m → ∃ F_b : Finset ℝ, m ∈ F_b ∧ (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧ (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
            μ_spec ψ {k | m ≤ mass k ∧ mass k ≤ b ∧ mass k ∉ (F_b : Set ℝ)} = 0) ∧
          (∀ lam ∈ F_b, ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧ μ_spec ψ {k | mass k ≠ lam} = 0) ∧
          (∀ lam ∈ F_b, ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 → μ_spec ψ {k | 0 < |mass k - lam| ∧ |mass k - lam| < δ} = 0) ∧
          (∃ N : ℕ, ∀ (n : ℕ) (ψ : Fin n → H), MultFam n ψ (Set.Icc m b) → n ≤ N)) ∧
      -- (G6) Theorem 1.1(c): the covariance, from a mass measure `σ` with an atom `Z > 0` at `m`.
      (∃ σ : Measure ℝ, σ (Set.Iio m) = 0 ∧
        (∀ r : ℝ, 0 < r → IntegrableOn (fun lam => yukawaKernel r lam) (Set.Ici m) σ) ∧
        (∀ f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) → HasCompactSupport (g : (ℝ × ℝ × ℝ) → ℝ) →
          Disjoint (tsupport (f : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (g : (ℝ × ℝ × ℝ) → ℝ)) →
          (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) * (X_bar g ω - ∫ ω', X_bar g ω' ∂P) ∂P) =
            ∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ, f x * g y * kallenLehmannCov σ m (norm3 (x - y))
                ∂volume ∂volume) ∧ (∃ (Z ε C : ℝ), 0 < Z ∧ 0 < ε ∧ 0 < C ∧ σ {m} = ENNReal.ofReal Z ∧ ∀ r : ℝ, 1 ≤ r →
            |kallenLehmannCov σ m r - Z * yukawaKernel r m| ≤ C * Real.exp (-(m + ε) * r) / r) ∧
        Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r)
          atTop (nhds (σ {m}).toReal) ∧
        Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * kallenLehmannCov σ m r))
          atTop (nhds m)) ∧
      -- (G7) Proposition 5.4: `W_out r` and `W_in r` give the outgoing and incoming states.
      (∃ (W_in W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H),
        -- (G7.1) Inner products of bosons, the vacuum, and single particles.
        (∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H), (∀ i, ψ i ∈ K₁) → (∀ i_s, φ i_s ∈ K₁) →
          @inner ℂ H _ (W_out r ψ) (W_out s φ) = bosonInner ψ φ ∧ @inner ℂ H _ (W_in r ψ) (W_in s φ) = bosonInner ψ φ) ∧
        (∀ ψ : Fin 0 → H, W_out 0 ψ = Ω ∧ W_in 0 ψ = Ω) ∧
        (∀ ψ : H, ψ ∈ K₁ → W_out 1 (fun _ => ψ) = ψ ∧ W_in 1 (fun _ => ψ) = ψ) ∧
        -- (G7.2), (G7.3) Translations and boosts act on scattering states through the particles.
        (∀ ψ ∈ K₁, (∀ a : ℝ × ℝ × ℝ, U a ψ ∈ K₁) ∧ (∀ η : ℝ, B₁ η ψ ∈ K₁) ∧ (∀ η : ℝ, B₂ η ψ ∈ K₁)) ∧
        (∀ (a : ℝ × ℝ × ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ K₁) →
          U a (W_out r ψ) = W_out r (fun i => U a (ψ i)) ∧
          U a (W_in r ψ) = W_in r (fun i => U a (ψ i))) ∧
        (∀ (η : ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ K₁) →
          B₁ η (W_out r ψ) = W_out r (fun i => B₁ η (ψ i)) ∧
          B₁ η (W_in r ψ) = W_in r (fun i => B₁ η (ψ i)) ∧
          B₂ η (W_out r ψ) = W_out r (fun i => B₂ η (ψ i)) ∧
          B₂ η (W_in r ψ) = W_in r (fun i => B₂ η (ψ i))) ∧
        -- (G7.4) Products of wave packets converge to outgoing states at `t → +∞` and to incoming states at `t → -∞`, if all
        -- packets satisfy `IsLetter` for one band `(α, β)` with `0 < α < m`, `α < β` and `β - α < m`, so `β < 2m`, and if
        -- points of the velocity boxes of two different packets always differ by a spacelike vector.
        (∀ (T_sh : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ), (∀ a f x, T_sh a f x = f (x - a)) →
          -- One factor: fields `U_l` with compact support, a mass `lam` in `[m, 2m)`, and a smooth cutoff `fh` inside `[c, d]`.
          -- On all of `[c, d]`: energy `> 0`, mass in `(α, β)`, no spectrum off the shell of `lam`, velocities in `[lo, hi]`.
          let IsLetter : ℝ → ℝ → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → ℝ →
              ((ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop :=
            fun α β U_l lam fh c d lo hi => (∀ f ∈ U_l, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) ∧
              m ≤ lam ∧ lam < 2 * m ∧ ContDiff ℝ (⊤ : ℕ∞) fh ∧
              tsupport fh ⊆ {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧ c.2.2 < k.2.2 ∧ k.2.2 < d.2.2} ∧
              (∀ k ∈ Set.Icc c d, 0 < k.2.2 ∧ α ^ 2 < mink k k ∧ mink k k < β ^ 2) ∧
              (∀ ψ, μ_spec ψ {k | k ∈ Set.Icc c d ∧ mass k ≠ lam} = 0) ∧
              (∀ k ∈ Set.Icc c d, ((velOf lam k).1, (velOf lam k).2, (1 : ℝ)) ∈ Set.Icc lo hi)
          let stringOf : ∀ (r : ℕ), (Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) →
              (Fin r → ℝ) → (Fin r → (ℝ × ℝ × ℝ) → ℂ) → ℝ → H := fun r U_l lam_l fh_l t =>
              ∫ x : Fin r → ℝ × ℝ × ℝ, (∏ i : Fin r, pkt (lam_l i) (fh_l i) t (x i)) •
                  Φ (List.ofFn (fun i : Fin r => (U_l i).map (T_sh (x i)))).flatten ∂volume
          ∀ (r : ℕ) (α β : ℝ), 0 < α → α < m → α < β → β - α < m →
            ∀ (U_l : Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (lam_l : Fin r → ℝ)
              (fh_l : Fin r → (ℝ × ℝ × ℝ) → ℂ)
              (c_l d_l lo_l hi_l : Fin r → ℝ × ℝ × ℝ), (∀ i, IsLetter α β (U_l i) (lam_l i) (fh_l i) (c_l i) (d_l i) (lo_l i) (hi_l i)) →
              (∀ i j_idx, i ≠ j_idx →
                ∀ w ∈ Set.Icc (lo_l i) (hi_l i), ∀ w' ∈ Set.Icc (lo_l j_idx) (hi_l j_idx),
                  (w - w').2.2 ^ 2 < (w - w').1 ^ 2 + (w - w').2.1 ^ 2) →
              let bvec : Fin r → H := fun i =>
                ∫ x : ℝ × ℝ × ℝ, pkt (lam_l i) (fh_l i) 0 x • Φ ((U_l i).map (T_sh x)) ∂volume
              Tendsto (stringOf r U_l lam_l fh_l) atTop (nhds (W_out r bvec)) ∧
              Tendsto (stringOf r U_l lam_l fh_l) atBot (nhds (W_in r bvec))) ∧
        -- (G8) Theorem 1.1(d): the symmetric Fock space over `K₁` exists, and each model `F` of it
        -- has exactly one isometry into `H` with the outgoing states as values, and exactly one
        -- with the incoming states.
        (let K₁_sub : Submodule ℂ H := LinearMap.range (E {k : ℝ × ℝ × ℝ | 0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m}).toLinearMap
         (∀ ψ : H, ψ ∈ K₁_sub ↔ ψ ∈ K₁) ∧ (∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
            (e : ∀ r : ℕ, (Fin r → ↥K₁_sub) → F), closure (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : Fin r → ↥K₁_sub),
              v = e r ψ} : Set F) = Set.univ ∧
            ∀ (r s : ℕ) (ψ : Fin r → ↥K₁_sub) (φ : Fin s → ↥K₁_sub), @inner ℂ F _ (e r ψ) (e s φ) = bosonInner ψ φ) ∧
         (∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
            (e : ∀ r : ℕ, (Fin r → ↥K₁_sub) → F), closure (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : Fin r → ↥K₁_sub),
              v = e r ψ} : Set F) = Set.univ → (∀ (r s : ℕ) (ψ : Fin r → ↥K₁_sub) (φ : Fin s → ↥K₁_sub),
              @inner ℂ F _ (e r ψ) (e s φ) = bosonInner ψ φ) → HasUniqueIsometry e W_out ∧ HasUniqueIsometry e W_in)) ∧
        -- (G9) Theorem 1.1(e): the two-particle continuum is `[2m, ∞)`.
        (let W2_out : H → H → H := fun ψ φ => W_out 2 (fun i => if i = 0 then ψ else φ)
         let W2_in : H → H → H := fun ψ φ => W_in 2 (fun i => if i = 0 then ψ else φ)
         (∀ ψ ∈ K₁, ∀ φ ∈ K₁, μ_spec (W2_out ψ φ) {k | mass k < 2 * m} = 0 ∧ μ_spec (W2_in ψ φ) {k | mass k < 2 * m} = 0) ∧
         (∀ ψ ∈ K_m, ∀ φ ∈ K_m, μ_spec (W2_out ψ φ) {k | mass k < 2 * m} = 0 ∧
           Measure.AbsolutelyContinuous (Measure.map mass (μ_spec (W2_out ψ φ))) volume ∧
           (∀ M : ℝ, μ_spec (W2_out ψ φ) {k | mass k = M} = 0) ∧
           μ_spec (W2_in ψ φ) {k | mass k < 2 * m} = 0 ∧ Measure.AbsolutelyContinuous
             (Measure.map mass (μ_spec (W2_in ψ φ))) volume ∧ (∀ M : ℝ, μ_spec (W2_in ψ φ) {k | mass k = M} = 0)) ∧
         (∀ u v : ℝ, u < v → (Set.Ioo u v ∩ Set.Ici (2 * m)).Nonempty →
           (∃ ψ ∈ K_m, ∃ φ ∈ K_m, 0 < μ_spec (W2_out ψ φ) {k | mass k ∈ Set.Ioo u v}) ∧
           (∃ ψ ∈ K_m, ∃ φ ∈ K_m, 0 < μ_spec (W2_in ψ φ) {k | mass k ∈ Set.Ioo u v}))))
end Registry
/-- **All ten results, from cited inputs on the same witnesses.**
Let `seq` be a sequence of parameters in one of the two regimes. The rescaled fields of the
infinite-volume Ising models converge to one field that is not Gaussian (I-0 to I-c), and (II) controls events of
positive probability in a fixed scaled cube and at large scaled distance from its center. The field gives a local scalar Wightman theory with
mass gap `m > 0` (G1 to G3). Below `2m` it has only isolated masses of finite multiplicity (G5). The
covariance has a positive residue at `m` (G6). The particles have incoming and outgoing scattering
states (G7, G8), and the two-particle continuum is `[2m, ∞)` (G9).
`Δ` with `1/2 < Δ < 3/4`, `G_c`, `G_β`, `A` and the numbers in `seq` are arbitrary, with the
properties in the hypotheses. That the critical point, the susceptibility, the correlation length and the correlations
of the Ising model have these properties is what the sources say. The library theorem
`main_results_all_10_from_cited_inputs_Froehlich_and_SNAG` has the same hypotheses, only that (4)
also asks for finite fourth moments here. Both include Theorem 4.1 and Lemmas 4.2 to 4.4 and 5.2. -/
theorem stable_particles_and_scattering_from_cited_results (reg : Regime) (seq : RegimeSequence reg)
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4) (G_c : (ℤ × ℤ × ℤ) → ℝ) (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ)
    (A : ℕ → ℝ) (h1 : Registry.FaceInfluence seq) (h2 : Registry.CovarianceBounds seq G_c G_β)
    (h3 : Registry.CriticalScale seq G_c A)
    (h4 : Registry.CriticalAndRegimeLimits seq Δ G_c G_β A)
    (h5 : Registry.NearCritical seq G_c G_β A) (h6 : Registry.LocalInfluence seq G_c G_β A)
    (h7 : Registry.SeparationBound seq) (h8 : Registry.FaceBound seq)
    (i1 : Registry.FroehlichReconstruction) (i2 : Registry.JointSpectralTheorem)
    (i3 : Registry.LevyContinuity) :
    Registry.StableParticlesAndScattering seq Δ := by sorry
end IsingStableParticles
