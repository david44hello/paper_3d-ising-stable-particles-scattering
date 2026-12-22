-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # Stable particles and scattering states in the 3D Ising scaling limit

One theorem of *Stable Particles and Scattering States Proven in the 3D Ising Scaling Limit*
(doi:10.5281/zenodo.25438635) with all its definitions. The file imports only Mathlib. The proof is in
the library, which `RegistrySolution.lean` imports. All hypotheses are results of these sources. The
first three are earlier papers of the same author:
[Hot] doi:10.5281/zenodo.25438018; [Mag] Hexagon 2612.03270v2; [Therm] Hexagon 2612.03280v1;
[Huang] Hexagon 2612.02399v2; [DSS] Ding, Song, Sun, arXiv:2107.09243v3; [ADS] Aizenman, Duminil-Copin,
Sidoravicius, arXiv:1311.1937v3; Griffiths' inequalities (1967); Kolmogorov's extension theorem;
[Fröhlich] Ann. Inst. H. Poincaré A 21 (1974), 271-317; the joint spectral theorem (Bekka, de la Harpe,
arXiv:1912.07262); [BDW] Biermé, Durieu, Wang, arXiv:1706.09326v1.

Conventions: the third coordinate of `ℝ × ℝ × ℝ` is Euclidean time, and for momenta it is the energy.
A random field is a probability law on the functions `ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ` of a test function. -/

@[expose] public section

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
      (∀ k, 0 < β k ∧ β k < β_c ∧ 0 < χ k ∧ 0 < ξ k ∧
        R k = Nat.floor (ξ k + 1 / 2) ∧ (S k) ^ 2 = ((R k : ℝ) ^ 3) * χ k) ∧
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

/-- `½ ∑_{i,j} J_{ij} σ_i σ_j + ∑_i h_i σ_i`. It counts each bond once. -/
noncomputable def FiniteIsingModel.hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ : SpinConfig V) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, M.J i j * spinVal (σ i) * spinVal (σ j)) + ∑ i : V, M.h i * spinVal (σ i)

/-- The Gibbs weight. -/
noncomputable def FiniteIsingModel.weight {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ : SpinConfig V) : ℝ := Real.exp (M.hamiltonian σ)

/-- The partition function. -/
noncomputable def FiniteIsingModel.partFn {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) : ℝ := ∑ σ : SpinConfig V, M.weight σ

/-- The Gibbs probability of a configuration. -/
noncomputable def FiniteIsingModel.prob {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (σ : SpinConfig V) : ℝ := M.weight σ / M.partFn

/-- The Gibbs expectation. -/
noncomputable def FiniteIsingModel.expect {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f : SpinConfig V → ℝ) : ℝ := ∑ σ : SpinConfig V, M.prob σ * f σ

/-- The Gibbs covariance. -/
noncomputable def FiniteIsingModel.cov {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f g : SpinConfig V → ℝ) : ℝ :=
  M.expect (fun σ => f σ * g σ) - M.expect f * M.expect g

/-- The configurations that agree with `τ` on `S`. -/
def pinConfigs {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (τ : SpinConfig S) : Finset (SpinConfig V) :=
  Finset.univ.filter (fun σ => ∀ v : S, σ v.1 = τ v)

/-- The Gibbs expectation given the spins `τ` on `S`. -/
noncomputable def FiniteIsingModel.condExpect {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) (f : SpinConfig V → ℝ) : ℝ :=
  (∑ σ ∈ pinConfigs S τ, M.weight σ * f σ) / (∑ σ ∈ pinConfigs S τ, M.weight σ)

/-- The change of the expectation of `f` when all spins of `B` turn from `-1` to `+1`. -/
noncomputable def FiniteIsingModel.pinOsc {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (f : SpinConfig V → ℝ) (B : Finset V) : ℝ :=
  M.condExpect B (fun _ => true) f - M.condExpect B (fun _ => false) f

/-- The Yukawa kernel `e^{-λ r} / (4 π r)`. -/
noncomputable def yukawaKernel (r lam : ℝ) : ℝ := Real.exp (-lam * r) / (4 * Real.pi * r)

/-- The covariance `∫_{[m, ∞)} e^{-λ r} / (4 π r) dσ(λ)` at distance `r`. -/
noncomputable def kallenLehmannCov (σ : MeasureTheory.Measure ℝ) (m r : ℝ) : ℝ :=
  ∫ lam in Set.Ici m, yukawaKernel r lam ∂σ

/-- **Theorems 1.1(a)-(e), 2.1 and 3.1 and Propositions 5.3 and 5.4, from cited results.**
Let `seq` be a sequence of parameters in one of the two regimes. Then there is one limiting field
and one quantum theory with the following properties.
- (I-0), (I), (I-b), (I-c): the rescaled fields of the infinite-volume Ising models `μ k` converge
  in law on `S'(ℝ³)`, and with all joint moments, to a Euclidean invariant, reflection-positive
  field that is not Gaussian. Its semigroup `S_semi` has the gap `m > 0`.
- (II): events of the Ising models in a cube and events far away from it are almost independent, with
  every exponential rate below `m`.
- (G1), (G2), (G3): the field reconstructs a local scalar Wightman theory with a unique vacuum,
  whose Hilbert space is the reflection space of the field. Its mass gap is `m`, and it is not
  Gaussian.
- (G5): each interval `[m, b]` with `b < 2m` contains only finitely many masses. Each of them is
  isolated and has finite multiplicity, and `m` is one of them.
- (G6): the covariance of the field at distance `r ≥ 1` is `Z e^{-m r} / (4 π r)` with `Z > 0`, up
  to an error of order `e^{-(m + ε) r} / r`.
- (G7), (G8): products of wave packets with separate velocities converge to incoming and outgoing
  scattering states of these particles. The scattering states give two isometries from the symmetric
  Fock space of the particles, which respect translations and boosts.
- (G9): two particles never have a mass below `2m`, and those of mass `m` fill `[2m, ∞)`.

The hypotheses are (1)-(8) and the inputs 1-3. In them `Δ`, `G_c`, `G_β`, `A` and the numbers in
`seq` are arbitrary, with the stated properties. That the critical point, the susceptibility, the
correlation length and the correlations of the Ising model have these properties is what the sources
say.
The library theorem `main_results_all_10_from_cited_inputs_Froehlich_and_SNAG` has the same
hypotheses. It also states Theorem 4.1 and Lemmas 4.2, 4.3, 4.4 and 5.2, which are left out here. -/
theorem stable_particles_and_scattering_from_cited_results (reg : Regime) (seq : RegimeSequence reg)
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4) (G_c : (ℤ × ℤ × ℤ) → ℝ) (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ) (A : ℕ → ℝ) :
    -- The cube `Q_r(c)`, its faces, and the Ising model on the free cube `Q_n(0)`:
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r => (cubePts c r).filter (fun y =>
        |y.1 - c.1| = (r : ℤ) ∨ |y.2.1 - c.2.1| = (r : ℤ) ∨ |y.2.2 - c.2.2| = (r : ℤ))
    let freeCubeGen : ∀ (n : ℕ) (β : ℝ), 0 ≤ β → (↥(cubePts (0, 0, 0) n) → ℝ) →
        FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun _ β hβ h_ext =>
      { J := fun u v => if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1 then β else 0
        h := h_ext
        J_symm := fun u v => congrArg (fun z : ℤ => if z = 1 then β else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1) (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
              (abs_sub_comm u.1.2.2 v.1.2.2))
        J_nonneg := fun _ _ => ite_nonneg hβ le_rfl
        J_diag := fun u => (congrArg (fun z : ℤ => if z = 1 then β else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1) (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
              ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
            (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
    let freeCubeWithField : ∀ (k n : ℕ), (↥(cubePts (0, 0, 0) n) → ℝ) →
        FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun k n h_ext => freeCubeGen n (seq.β k) (seq.β_pos k).le h_ext
    let freeCubeModel : ∀ (k n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun k n => freeCubeWithField k n (fun _ => seq.h k)
    -- The covariance given the spins on `C`, and the influence of the faces of `Q_{n+1}(0)` on one spin:
    let condCov : ∀ {V : Type} [Fintype V] [DecidableEq V], FiniteIsingModel V →
        (C : Finset V) → SpinConfig C → (SpinConfig V → ℝ) → (SpinConfig V → ℝ) → ℝ := fun M' C τ f g =>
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
      Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 + ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
    let sqNorm : (ℤ × ℤ × ℤ) → ℝ := fun v => (v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2 : ℝ) ^ 2
    -- Test functions, the time reflection `refl3`, translations and Euclidean maps:
    let norm3 : (ℝ × ℝ × ℝ) → ℝ := fun x => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f => ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f => IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let matApply : Matrix (Fin 3) (Fin 3) ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun O x =>
      (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2, O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
       O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)
    let IsEuclMap : ((ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) → Prop := fun T => (∃ a : ℝ × ℝ × ℝ, T = trans3 a) ∨
      T = refl3 ∨ (∃ O : Matrix (Fin 3) (Fin 3) ℝ, O.transpose * O = 1 ∧ O.det = 1 ∧ T = matApply O)
    -- Their action on fields, and the kernel `|x - y|^(-2Δ)`:
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f => ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun t => transΩ (0, 0, t)
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    -- The rescaled lattice fields `S_k⁻¹ ∑_i f(i / R_k) σ_i`:
    let pt : ℕ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun R i =>
      ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
    let ptReal : ℝ → (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun L i => ((i.1 : ℝ) / L, (i.2.1 : ℝ) / L, (i.2.2 : ℝ) / L)
    let smearInf : ∀ (k : ℕ), ((ℝ × ℝ × ℝ) → ℝ) → ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k f σ =>
      (seq.S k)⁻¹ * ∑ᶠ i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    let smearSchwartz : ∀ (k : ℕ), SchwartzMap (ℝ × ℝ × ℝ) ℝ → ((ℤ × ℤ × ℤ) → Bool) → ℝ :=
      fun k f σ => (seq.S k)⁻¹ * ∑' i : ℤ × ℤ × ℤ, f (pt (seq.R k) i) * spinVal (σ i)
    let IsOrderedList : List ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun L => (∀ f ∈ L, IsPosTest f) ∧
      ∀ (i j : Fin L.length), i < j → ∀ x ∈ tsupport (L.get i), ∀ y ∈ tsupport (L.get j), x.2.2 < y.2.2
    -- Boosts, the Minkowski product, the mass of a momentum, and wave packets for the mass `lam`:
    let Λ₁ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (Real.cosh η * k.1 + Real.sinh η * k.2.2, k.2.1, Real.sinh η * k.1 + Real.cosh η * k.2.2)
    let Λ₂ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun η k =>
      (k.1, Real.cosh η * k.2.1 + Real.sinh η * k.2.2, Real.sinh η * k.2.1 + Real.cosh η * k.2.2)
    let mink : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun k a => k.2.2 * a.2.2 - k.1 * a.1 - k.2.1 * a.2.1
    let mass : (ℝ × ℝ × ℝ) → ℝ := fun k => Real.sqrt (k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2))
    let velOf : ℝ → (ℝ × ℝ × ℝ) → ℝ × ℝ := fun lam k =>
      let ω := Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
      (k.1 / ω, k.2.1 / ω)
    let h_rel : ℝ → (ℝ × ℝ × ℝ) → ℝ := fun lam k => k.2.2 - Real.sqrt (lam ^ 2 + k.1 ^ 2 + k.2.1 ^ 2)
    let pkt : ℝ → ((ℝ × ℝ × ℝ) → ℂ) → ℝ → (ℝ × ℝ × ℝ) → ℂ := fun lam fh t x =>
      ∫ k : ℝ × ℝ × ℝ, fh k * Complex.exp (Complex.I * ((t * h_rel lam k - mink k x : ℝ) : ℂ))
        ∂MeasureTheory.volume
    -- Sums of Schwartz seminorms, and configurations of points with ordered times:
    let p_r : ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℝ := fun r g =>
      ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1), SchwartzMap.seminorm ℝ a b g
    let q_r : ℕ → SchwartzMap (ℝ × ℝ) ℝ → ℝ := fun r h =>
      ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1), SchwartzMap.seminorm ℝ a b h
    let p_c : ℕ → SchwartzMap (ℝ × ℝ × ℝ) ℂ → ℝ := fun J g =>
      ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1), SchwartzMap.seminorm ℂ i j g
    let NC : ∀ n : ℕ, Set (Fin n → ℝ × ℝ × ℝ) := fun _ => {x | Function.Injective x}
    let Ord : ∀ n : ℕ, Set (Fin n → ℝ × ℝ × ℝ) := fun _ =>
      {x | (∀ i, 0 < (x i).2.2) ∧ ∀ i j, i < j → (x i).2.2 < (x j).2.2}
    let OrdTest : ∀ n : ℕ, ((Fin n → ℝ × ℝ × ℝ) → ℂ) → Prop := fun n f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ord n
    let DomD : ∀ n : ℕ, Set (Fin n → ℂ) := fun _ => {τ | ∀ i j, i < j → (τ i).im < (τ j).im}
    let spaceOf : ∀ {n : ℕ}, (Fin n → ℝ × ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun x i => ((x i).1, (x i).2.1)
    -- ===== HYPOTHESES: cited results =====
    -- (1) [DSS, Theorem 1.1], Griffiths' inequalities, [ADS]: the influence of the faces of a cube on a
    -- spin is largest at zero field, is at most its value at `β_c`, and vanishes there as the cube grows.
    ((∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)),
        pmDiff (seq.β k) (seq.β_pos k).le (seq.h k) n v hv1 ≤ pmDiff (seq.β k) (seq.β_pos k).le 0 n v hv1) ∧
      (∀ (k n : ℕ) (v : ℤ × ℤ × ℤ) (hv1 : v ∈ cubePts (0, 0, 0) (n + 1)),
        pmDiff (seq.β k) (seq.β_pos k).le 0 n v hv1 ≤ pmDiff seq.β_c seq.hβc.le 0 n v hv1) ∧
      (∀ v : ℤ × ℤ × ℤ, ∃ m_seq : ℕ → ℝ, Filter.Tendsto m_seq Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, v ∈ cubePts (0, 0, 0) n → ∀ hv1 : v ∈ cubePts (0, 0, 0) (n + 1),
          pmDiff seq.β_c seq.hβc.le 0 n v hv1 ≤ 2 * m_seq n)) →
    -- (2) [DSS, Corollary 1.3]: `0 ≤ Cov(σ_i, σ_j) ≤ G_c (i - j)` in every external field, also given other
    -- spins, and `Cov(σ_i, σ_j) ≤ G_β k (i - j)` at the inverse temperature `β k`.
    ((∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧ G_c (-v) = G_c v) ∧ (∀ (k n : ℕ) (h_ext : ↥(cubePts (0, 0, 0) n) → ℝ),
        let M := freeCubeWithField k n h_ext
        (∀ i j : ↥(cubePts (0, 0, 0) n), 0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1) ∧
          M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_β k (i.1 - j.1)) ∧
        (∀ (C : Finset ↥(cubePts (0, 0, 0) n)) (τ : SpinConfig C) (i j : ↥(cubePts (0, 0, 0) n)),
          0 ≤ condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
          condCov M C τ (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_c (i.1 - j.1)))) →
    -- (3) [Huang], [Mag, Section 2], [Therm, (1.3)-(1.5)]: the critical correlation `G_c` is comparable to
    -- `A`, whose decay lies between two positive powers below `3/2`. `s_scale l` is comparable to `l³ √(A l)`,
    -- and its square bounds the sum of `G_c (i - j)` with Gaussian weights of width `l`.
    (∃ (c_G C_G c_A C_A p_minus p_plus c_s C_s : ℝ), 0 < c_G ∧ 0 < C_G ∧ 0 < c_A ∧ 0 < C_A ∧
      0 < p_minus ∧ p_minus ≤ p_plus ∧ p_plus < 3 / 2 ∧ 0 < c_s ∧ 0 < C_s ∧
      (∀ l : ℕ, 1 ≤ l → 0 < A l ∧ 0 < seq.s_scale l) ∧
      (∀ v : ℤ × ℤ × ℤ,
        let d := max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))
        c_G * A d ≤ G_c v ∧ G_c v ≤ C_G * A d) ∧
      (∀ l L : ℕ, 1 ≤ l → l ≤ L → c_A * ((L : ℝ) / (l : ℝ)) ^ p_minus ≤ A l / A L ∧
        A l / A L ≤ C_A * ((L : ℝ) / (l : ℝ)) ^ p_plus) ∧
      (∀ (r N : ℕ), 1 ≤ r → (∑ i ∈ cubePts (0, 0, 0) N, ∑ j ∈ cubePts (0, 0, 0) N,
          Real.exp (-((sqNorm i + sqNorm j) / (r : ℝ) ^ 2)) * G_c (i - j)) ≤ (seq.s_scale r) ^ 2) ∧
      (∀ l : ℕ, 1 ≤ l → c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
        seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l))) →
    -- (4) [Huang, Theorem 1.1]: the rescaled sums of `G_c` converge, and the critical field `P_Φ` has mean
    -- zero, the two-point function `c_Φ |x - y|^(-2Δ)` and a negative fourth cumulant
    -- for tests `f ≥ 0` that are not zero. Then one block for each regime, from [Hot] or from [Mag].
    (∃ (C_crit c_Φ : ℝ) (P_Φ : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P_Φ),
      0 ≤ C_crit ∧ 0 < c_Φ ∧ (∀ g : (ℝ × ℝ × ℝ) → ℝ, IsTest g → (∀ x, 0 ≤ g x) →
        ∀ L : ℕ, (∀ x : ℝ × ℝ × ℝ, (L : ℝ) < max |x.1| (max |x.2.1| |x.2.2|) → g x = 0) →
          Filter.Tendsto (fun k => (1 / (seq.s_scale (seq.R k)) ^ 2) *
              ∑ i ∈ cubePts (0, 0, 0) (L * seq.R k), ∑ j ∈ cubePts (0, 0, 0) (L * seq.R k),
                g (pt (seq.R k) i) * g (pt (seq.R k) j) * G_c (i - j))
            Filter.atTop (nhds (C_crit * I_cont g))) ∧
      (∀ f, IsTest f → (∫ ω, ω f ∂P_Φ) = 0) ∧ (∀ f g, IsTest f → IsTest g → (∫ ω, ω f * ω g ∂P_Φ) =
          c_Φ * ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), f p.1 * g p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume) ∧
      (∀ f, IsTest f → (∀ x, 0 ≤ f x) → (∃ x, 0 < f x) →
        let a2 := ∫ ω, (ω f) ^ 2 ∂P_Φ
        let a4 := ∫ ω, (ω f) ^ 4 ∂P_Φ
        a4 - 3 * a2 ^ 2 < 0) ∧
      (match reg with
      -- [Hot, Proposition 3.3, Theorem 7.1, (8.1)]: susceptibility and exponential decay
      | .thermal _ => (∃ (c_χ C_χ C_hot c_hot : ℝ) (k₂ : ℕ), 0 < c_χ ∧ 0 < C_χ ∧ 0 < C_hot ∧ 0 < c_hot ∧
          (∀ (k : ℕ) (S_box : Finset (ℤ × ℤ × ℤ)), ∑ v ∈ S_box, G_β k v ≤ seq.χ k) ∧
          (∀ k ≥ k₂, c_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ≤ seq.χ k ∧
            seq.χ k ≤ C_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ∧
            ∀ v : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist v 0 →
              G_β k v ≤ C_hot * A (seq.R k) * Real.exp (-c_hot * (eucDist v 0 / (seq.R k : ℝ))))) ∧
        -- [Hot, Theorem 1.1]: the limit `P₀` at zero field and its short-distance limit `P_Φ`
        (∃ (P₀ : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
          (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P₀)
          (c_sd : ℝ), 0 < c_sd ∧ (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
            (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P₀]
              (fun ω => a * ω f + b * ω g)) ∧
          (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 → ∀ f, IsTest f →
              (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P₀) =
                ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀) ∧
          (∀ (μ0 : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
            (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ0 k)) →
            (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)), ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
                ∀ (τ : SpinConfig ↥S), Filter.Tendsto (fun n => if hS : S ⊆ cubePts (0, 0, 0) n then
                      ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                          ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v), (freeCubeWithField k n (fun _ => 0)).prob σ
                    else 0) Filter.atTop (nhds ((μ0 k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) →
            ∀ f, IsTest f →
              let smearXi : ∀ k : ℕ, ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun k σ =>
                (Real.sqrt (seq.χ k * (seq.ξ k) ^ 3))⁻¹ *
                  ∑ᶠ i : ℤ × ℤ × ℤ, f (ptReal (seq.ξ k) i) * spinVal (σ i)
              Filter.Tendsto (fun k => ∫ σ, Complex.exp (Complex.I * (smearXi k σ : ℂ)) ∂(μ0 k))
                Filter.atTop (nhds (∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P₀))) ∧
          (∀ f, IsTest f → ∀ (b : ℕ → ℝ), (∀ n, 0 < b n) → Filter.Tendsto b Filter.atTop (nhds 0) →
            let fb : ℕ → (ℝ × ℝ × ℝ) → ℝ := fun n x =>
              (b n) ^ (-3 : ℤ) * f (x.1 / b n, x.2.1 / b n, x.2.2 / b n)
            Filter.Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * (((b n) ^ Δ * ω (fb n) : ℝ) : ℂ)) ∂P₀)
              Filter.atTop (nhds (∫ ω, Complex.exp (Complex.I * ((c_sd * ω f : ℝ) : ℂ)) ∂P_Φ)))) ∧
        -- Kolmogorov's extension theorem with Lévy's continuity theorem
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
      -- [Mag, Theorems 1.1 and 1.2, (1.3), (2.3), and the proof of Theorem 1.1]
      | .magnetic _ _ => (∀ (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
          (∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)) →
          (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)), ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
              ∀ (τ : SpinConfig ↥S), Filter.Tendsto (fun n => if hS : S ⊆ cubePts (0, 0, 0) n then
                    ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                        ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v), (freeCubeModel k n).prob σ
                  else 0) Filter.atTop (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) →
          (∃ (C_mag c_mag c_lo : ℝ) (k₂ : ℕ), 0 < C_mag ∧ 0 < c_mag ∧ 0 < c_lo ∧ ∀ k ≥ k₂, (∀ i : ℤ × ℤ × ℤ,
                |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ C_mag * seq.S k / (seq.R k : ℝ) ^ 3) ∧
              (∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist i j →
                4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                  (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤
                  C_mag * A (seq.R k) * Real.exp (-c_mag * (eucDist i j / (seq.R k : ℝ)))) ∧
              (∀ i j : ℤ × ℤ × ℤ, norm3 (pt (seq.R k) i - (0, 0, -2)) ≤ 1 / 2 →
                norm3 (pt (seq.R k) j - (0, 0, 2)) ≤ 1 / 2 →
                c_lo * A (seq.R k) ≤ 4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
                    (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal))) ∧
          (∃ (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
            (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P),
            (∀ f, ¬ IsTest f → (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω f) =ᵐ[P] 0) ∧
            (∀ (a b : ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ), IsTest f → IsTest g →
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => ω (fun x => a * f x + b * g x)) =ᵐ[P]
                (fun ω => a * ω f + b * ω g)) ∧
            (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) → ∀ t : Fin d → ℝ, Filter.Tendsto
                  (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearInf k (g l) σ : ℝ) : ℂ)) ∂(μ k))
                  Filter.atTop
                  (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) ∧
            (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 → ∀ f, IsTest f →
                (∫ ω, Complex.exp (Complex.I * (ω (fun x => f (matApply O x)) : ℂ)) ∂P) =
                  ∫ ω, Complex.exp (Complex.I * (ω f : ℂ)) ∂P) ∧
            (∃ f_ng, IsTest f_ng ∧
              let a1 := ∫ ω, ω f_ng ∂P
              let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
              let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
              let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
              a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0))))) →
    -- (5) [Hot, Proposition 3.3 and Theorem 7.1], [Therm, (1.5)]: in the thermal regime `G_β k` stays close
    -- to `G_c` up to distances of order `ξ k`. In the magnetic regime, where `β k = β_c`, both are assumed equal.
    (match reg with
     | .thermal _ => ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ (c_N : ℝ) (k_δ : ℕ), 0 < c_N ∧
           ∀ k ≥ k_δ, ∃ N : ℕ, c_N * seq.ξ k ≤ (N : ℝ) ∧ ∀ v : ℤ × ℤ × ℤ,
               let d := max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)
               1 ≤ d → d < N → 0 ≤ G_c v - G_β k v ∧ G_c v - G_β k v ≤ δ * A d
     | .magnetic _ _ => ∀ (k : ℕ) (v : ℤ × ℤ × ℤ), G_β k v = G_c v) →
    -- (6) [Therm, Lemma 2.3]: a local bound for the influence of a small cube on an increasing function.
    (∃ L : ℕ, 1 ≤ L ∧ ∀ a₀ : ℝ, 0 < a₀ → ∃ (δ K M_win : ℝ), 0 < δ ∧ 0 < K ∧ 1 ≤ M_win ∧
        ∀ (k n a : ℕ) (z : ℤ × ℤ × ℤ), 1 ≤ a → (∀ v : ℤ × ℤ × ℤ,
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
    -- (7) [Huang, Corollary 14.10]: fixed spins on a separate set `S` raise the probability of constant
    -- spins on `D` at most by the factor `c_H κ`, if the diameter of `D` is at most `κ` times its distance
    -- from `S`.
    (∃ c_H : ℝ → ℝ, (∀ κ : ℝ, 0 < κ → 1 ≤ c_H κ) ∧ ∀ (k n : ℕ) (κ : ℝ), 0 < κ →
        let M := freeCubeModel k n
        ∀ (D S : Finset ↥(cubePts (0, 0, 0) n)), Disjoint D S →
          (∀ u ∈ D, ∀ u' ∈ D, ∀ x ∈ D, ∀ y ∈ S, eucDist u.1 u'.1 ≤ κ * eucDist x.1 y.1) →
          ∀ (e : Bool) (η : SpinConfig S), M.condExpect S η (fun σ => if ∀ v : D, σ v.1 = e then
                (∑ ρ' ∈ pinConfigs D (fun _ => e), M.prob ρ')⁻¹ else 0) ≤ c_H κ) →
    -- (8) [Huang, Corollary 14.10]: if the faces of the cube `Q_{4 R_k}(0)` are fixed too, the law of the
    -- spins near `0` changes only by bounded factors.
    (let freeCubeAt : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ), FiniteIsingModel ↥(cubePts x r) := fun k _ _ =>
       { J := fun u v => if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
           then seq.β k else 0
         h := fun _ => seq.h k
         J_symm := fun u v => congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b) (congrArg₂ (fun a b : ℤ => a + b)
                 (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
               (abs_sub_comm u.1.2.2 v.1.2.2))
         J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
         J_diag := fun u => (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b) (congrArg₂ (fun a b : ℤ => a + b)
                 ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                 ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
               ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
             (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
     ∃ (c_lo c_hi : ℝ) (k_H : ℕ), 0 < c_lo ∧ 0 < c_hi ∧ ∀ k : ℕ, k_H ≤ k →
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
    -- INPUT 1. [Fröhlich, Theorem 2.6 with its Remark]: Osterwalder-Schrader reconstruction, for every law
    -- `Q` and field `X`. Each clause is printed there or is one textbook step from it (see
    -- WHAT_TO_READ.md).
    (∀ (Q : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi Q]
      (X : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ),
      let L : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ := fun f => ∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂Q
      -- `X` is linear in the test function, with moments of order `C^n √(n!)`
      (∀ f, AEMeasurable (X f) Q) →
      (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
        X (a • f + b • g) =ᵐ[Q] fun ω => a * X f ω + b * X g ω) →
      (∃ (r : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
        MeasureTheory.Integrable (fun ω => ∏ i : Fin n, X (f i) ω) Q ∧
        |∫ ω, ∏ i : Fin n, X (f i) ω ∂Q| ≤
          C ^ n * Real.sqrt (Nat.factorial n : ℝ) * ∏ i : Fin n, p_r r (f i)) →
      -- Axiom A: Euclidean invariance
      (∀ T, IsEuclMap T → ∀ (f f' : SchwartzMap (ℝ × ℝ × ℝ) ℝ), (∀ x, f' x = f (T x)) → L f' = L f) →
      -- Axiom B: reflection positivity
      (∀ (n : ℕ) (f f_refl : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (c : Fin n → ℂ),
        (∀ i, tsupport (f i : (ℝ × ℝ × ℝ) → ℝ) ⊆ {x : ℝ × ℝ × ℝ | 0 ≤ x.2.2}) →
        (∀ i x, f_refl i x = f i (refl3 x)) →
        0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * L (f j - f_refl i)).re) →
      -- Axiom C1: a bound for the two-point function between time slices
      (∀ h₁ h₂ : SchwartzMap (ℝ × ℝ) ℝ, ∃ C : ℝ,
        ∀ α β : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α →
          ContDiff ℝ (⊤ : ℕ∞) β → HasCompactSupport β →
          ∀ F₁ F₂ : SchwartzMap (ℝ × ℝ × ℝ) ℝ, (∀ x : ℝ × ℝ × ℝ, F₁ x = h₁ (x.1, x.2.1) * α x.2.2) →
            (∀ x : ℝ × ℝ × ℝ, F₂ x = h₂ (x.1, x.2.1) * β x.2.2) →
            |∫ ω, X F₁ ω * X F₂ ω ∂Q| ≤
              C * (∫ t : ℝ, |α t| ∂MeasureTheory.volume) * (∫ t : ℝ, |β t| ∂MeasureTheory.volume)) →
      -- Axiom C2: exponential moments of the field in a time slab
      (∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1) ∧ (∀ t : ℝ, g (-t) = g t) ∧
        (∀ t : ℝ, 1 ≤ |t| → g t = 0) ∧ (∀ t : ℝ, |t| ≤ 1 / 2 → g t = 1) ∧
        ∃ (r : ℕ) (A_f c_f : ℝ), 0 < A_f ∧ ∀ h : SchwartzMap (ℝ × ℝ) ℝ, A_f * q_r r h ≤ 1 →
            ∃ K : ℝ, ∀ T : ℝ, 0 ≤ T → ∀ F : SchwartzMap (ℝ × ℝ × ℝ) ℝ, (∀ x : ℝ × ℝ × ℝ,
                  F x = h (x.1, x.2.1) * (if |x.2.2| ≤ T then 1 else g (|x.2.2| - T))) →
                MeasureTheory.Integrable (fun ω => Real.exp (X F ω)) Q ∧
                MeasureTheory.Integrable (fun ω => Real.exp (-X F ω)) Q ∧
                (∫ ω, Real.exp (X F ω) ∂Q) ≤ K * Real.exp (c_f * T) ∧
                (∫ ω, Real.exp (-X F ω) ∂Q) ≤ K * Real.exp (c_f * T)) →
      -- Conclusion: a local scalar field, `Φ [f₁, …, f_n] = φ(f₁) ⋯ φ(f_n) Ω`, with unitary translations
      -- `U` and boosts `B₁`, `B₂`
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H) (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)) (B₁ B₂ : ℝ → (H →L[ℂ] H))
        (R_t : ℝ → (H →L[ℂ] H)) (P_ord : ∀ n : ℕ, ((Fin n → ℝ × ℝ × ℝ) → ℂ) → H)
        (S_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ × ℝ) → ℂ) (V_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ) → (Fin n → ℂ) → ℂ),
        (∀ (P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b : ℂ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
          Φ (P ++ (a • f + b • g) :: Q') = a • Φ (P ++ f :: Q') + b • Φ (P ++ g :: Q')) ∧
        ‖Φ []‖ = 1 ∧ (∀ f f_c : SchwartzMap (ℝ × ℝ × ℝ) ℂ, (∀ x, f_c x = star (f x)) →
          ∀ P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            @inner ℂ H _ (Φ P) (Φ (f :: Q')) = @inner ℂ H _ (Φ (f_c :: P)) (Φ Q')) ∧
        closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ ∧
        (∀ (P Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
          (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
            (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
          Φ (P ++ f :: g :: Q') = Φ (P ++ g :: f :: Q')) ∧
        U (0, 0, 0) = ContinuousLinearMap.id ℂ H ∧ (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) ∧
        (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun a => U a ψ)) ∧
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
        -- temperedness, spectrum in the forward cone, and `R_t t = e^{-t H}`
        (∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
          L'.length = n → ‖@inner ℂ H _ (Φ []) (Φ L')‖ ≤ C * (L'.map (p_c J)).prod) ∧
        (∀ (ψ : H) (ν : MeasureTheory.Measure (ℝ × ℝ × ℝ)), MeasureTheory.IsFiniteMeasure ν →
          (∀ a, @inner ℂ H _ ψ (U a ψ) =
            ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂ν) →
          ν {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) ∧
        (∀ (ψ : H) (ν : MeasureTheory.Measure (ℝ × ℝ × ℝ)), MeasureTheory.IsFiniteMeasure ν →
          (∀ a, @inner ℂ H _ ψ (U a ψ) =
            ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂ν) →
          ∀ t : ℝ, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
            ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂ν : ℝ) : ℂ)) ∧
        -- the vectors `P_ord n f` of time-ordered tests have a dense complex linear span
        P_ord 0 (fun _ => (1 : ℂ)) = Φ [] ∧
        (∀ (n : ℕ) (a b : ℂ) (f g : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f → OrdTest n g →
          P_ord n (fun x => a * f x + b * g x) = a • P_ord n f + b • P_ord n g) ∧
        closure (Submodule.span ℂ {v : H | ∃ (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ),
          OrdTest n f ∧ v = P_ord n f} : Set H) = Set.univ ∧
        (∀ (k n : ℕ) (g : (Fin k → ℝ × ℝ × ℝ) → ℂ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ),
          OrdTest k g → OrdTest n f →
          @inner ℂ H _ (P_ord k g) (P_ord n f) = ∫ y : Fin k → ℝ × ℝ × ℝ, ∫ x : Fin n → ℝ × ℝ × ℝ,
              star (g y) * f x * S_fn (k + n) (Fin.append (fun i => refl3 (y i)) x)
                ∂MeasureTheory.volume ∂MeasureTheory.volume) ∧
        (∀ (t : ℝ), 0 ≤ t → ∀ (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f →
          R_t t (P_ord n f) = P_ord n (fun x => f (fun i => trans3 (0, 0, t) (x i)))) ∧
        (∀ (a : ℝ × ℝ) (n : ℕ) (f : (Fin n → ℝ × ℝ × ℝ) → ℂ), OrdTest n f →
          U (a.1, a.2, 0) (P_ord n f) = P_ord n (fun x => f (fun i => trans3 (a.1, a.2, 0) (x i)))) ∧
        -- the moments `S_fn` of `X` continue analytically to the Wightman functions
        (∀ n : ℕ, ContinuousOn (S_fn n) (NC n)) ∧
        (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℝ)) →
          (∀ i j, i ≠ j → Disjoint (tsupport (f i : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (f j : (ℝ × ℝ × ℝ) → ℝ))) →
          ((∫ ω, ∏ i : Fin n, X (f i) ω ∂Q : ℝ) : ℂ) = ∫ x : Fin n → ℝ × ℝ × ℝ,
              S_fn n x * ∏ i : Fin n, ((f i (x i) : ℝ) : ℂ) ∂MeasureTheory.volume) ∧
        (∀ n : ℕ, ContinuousOn (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℂ) => V_fn n p.1 p.2)
          (Set.univ ×ˢ DomD n)) ∧
        (∀ (n : ℕ) (x_sp : Fin n → ℝ × ℝ), DifferentiableOn ℂ (V_fn n x_sp) (DomD n)) ∧
        (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℂ) (s : Fin n → ℝ),
          (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℂ)) → (∀ i j, i < j → s i < s j) →
          Filter.Tendsto (fun ε : ℝ => ∫ x : Fin n → ℝ × ℝ × ℝ,
                V_fn n (spaceOf x) (fun l => ((x l).2.2 : ℂ) + ((ε * s l : ℝ) : ℂ) * Complex.I) *
                  ∏ l : Fin n, f l (x l) ∂MeasureTheory.volume)
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (@inner ℂ H _ (Φ []) (Φ (List.ofFn f))))) ∧
        (∀ (n : ℕ) (x : Fin n → ℝ × ℝ × ℝ), (∀ i j, i < j → (x i).2.2 < (x j).2.2) →
          S_fn n x = V_fn n (spaceOf x) (fun l => (((x l).2.2 : ℝ) : ℂ) * Complex.I))) →
    -- INPUT 2. The joint spectral theorem for a strongly continuous unitary representation `U` of `ℝ³`.
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)), U (0, 0, 0) = ContinuousLinearMap.id ℂ H →
      (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) → (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) →
      (∀ ψ, Continuous (fun a => U a ψ)) →
      ∃ (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H)) (μ : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
        (_ : ∀ ψ, MeasureTheory.IsFiniteMeasure (μ ψ)),
        (∀ A, MeasurableSet A → ∀ ψ, ((μ ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) ∧
        (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)) ∧
        (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)) ∧
        (∀ ψ a, @inner ℂ H _ ψ (U a ψ) = ∫ k : ℝ × ℝ × ℝ,
            Complex.exp (Complex.I * ((k.1 * a.1 + k.2.1 * a.2.1 + k.2.2 * a.2.2 : ℝ) : ℂ)) ∂(μ ψ))) →
    -- INPUT 3. [BDW, Theorem 2.3]: Lévy's continuity theorem on `S'(ℝ³)` with its strong topology.
    (letI : MeasurableSpace (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) := borel _
     ∀ (ν_seq : ℕ → MeasureTheory.Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
       [∀ k, MeasureTheory.IsProbabilityMeasure (ν_seq k)] (L_fn : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ),
       (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, Filter.Tendsto (fun k => ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ,
             Complex.exp (Complex.I * (T f : ℂ)) ∂(ν_seq k))
           Filter.atTop (nhds (L_fn f))) →
       ContinuousAt L_fn 0 →
       ∃ (ν : MeasureTheory.Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
         (_ : MeasureTheory.IsProbabilityMeasure ν), (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
           ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, Complex.exp (Complex.I * (T f : ℂ)) ∂ν = L_fn f) ∧
         ∀ (φ : BoundedContinuousFunction (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) ℝ), Filter.Tendsto
             (fun k => ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂(ν_seq k)) Filter.atTop
             (nhds (∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂ν))) →
    -- ===== CONCLUSION =====
    -- The laws `μ k` of the spins on `ℤ³`, the law `P` of the limiting field, the field `X_bar` on Schwartz
    -- functions, its reflection space `H_OS` with the semigroup `S_semi`, and the mass `m`:
    ∃ (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
      (_ : ∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k))
      (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
      (_ : @MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P)
      (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
      (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS) (_ : CompleteSpace H_OS)
      (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS) (S_semi : ℝ → (H_OS →L[ℝ] H_OS)) (m : ℝ),
      -- (I-0) `μ k` is the infinite-volume limit of the Ising models on free cubes, at `β k` and `h k`.
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)), ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
          ∀ (τ : SpinConfig ↥S), Filter.Tendsto (fun n => if hS : S ⊆ cubePts (0, 0, 0) n then
                ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                    ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v), (freeCubeModel k n).prob σ
              else 0) Filter.atTop (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) ∧
      -- (I) Theorem 2.1. For given tests, `X_bar` is almost surely linear, and almost surely equal to `ω` if
      -- the test has compact support. It is the limit in law and with all moments:
      ((∀ f, AEMeasurable (X_bar f) P) ∧ (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
          HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
          X_bar f =ᵐ[P] (fun ω => ω f)) ∧
        (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
          X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) ∧
        (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : Fin d → ℝ), Filter.Tendsto
            (fun k => ∫ σ, Complex.exp (Complex.I * ((∑ l : Fin d, t l * smearSchwartz k (g l) σ : ℝ) : ℂ)) ∂(μ k))
            Filter.atTop
            (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_bar (g l) ω : ℝ) : ℂ)) ∂P))) ∧
        (∀ (d : ℕ) (g : Fin d → SchwartzMap (ℝ × ℝ × ℝ) ℝ), Filter.Tendsto
            (fun k => ∫ σ, ∏ l : Fin d, smearSchwartz k (g l) σ ∂(μ k)) Filter.atTop
            (nhds (∫ ω, ∏ l : Fin d, X_bar (g l) ω ∂P))) ∧
        -- the two bounds and the constant mean
        (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧ ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
            (∀ a : ℝ, MeasureTheory.Integrable
              (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
            Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
              C_proxy * I_cont (fun x => |f x|) ∧
            (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
              C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
            (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) ∧
        -- Euclidean invariance
        (∀ (T : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)), IsEuclMap T →
          ∀ (f f' : SchwartzMap (ℝ × ℝ × ℝ) ℝ), (∀ x, f' x = f (T x)) →
            (∫ ω, Complex.exp (Complex.I * (X_bar f' ω : ℂ)) ∂P) =
              ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P) ∧
        @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
          MeasurableSpace.pi MeasurableSpace.pi ϑ P P ∧
        (∀ a : ℝ × ℝ × ℝ, @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
            MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) ∧
        -- a fourth cumulant that is not zero
        (∃ f_ng, IsTest f_ng ∧
          let a1 := ∫ ω, ω f_ng ∂P
          let a2 := ∫ ω, (ω f_ng) ^ 2 ∂P
          let a3 := ∫ ω, (ω f_ng) ^ 3 ∂P
          let a4 := ∫ ω, (ω f_ng) ^ 4 ∂P
          a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 ≠ 0) ∧
        -- the reflection space of the functions of the field at positive times, with its semigroup; the
        -- vectors without change in time are the constants; the gap `m` is already the gap of the linear
        -- functions
        (let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
            (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
            (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
            ∀ ω, G ω = F (fun l => ω (f l))}
         let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
          fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
         let oneVec : H_OS := ι (fun _ => (1 : ℂ))
         let iVec : H_OS := ι (fun _ => Complex.I)
         let Centered : Set H_OS := {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
         let R_centered : Set ℝ :=
          {r : ℝ | ∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t → ‖S_semi t v‖ ≤ Real.exp (-r * t) * ‖v‖}
         let R_linear : Set ℝ := {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
            ‖S_semi t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
         closure (ι '' 𝒜_cyl) = Set.univ ∧
         (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl, @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) ∧
         S_semi 0 = ContinuousLinearMap.id ℝ H_OS ∧
         (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S_semi (s + t) = (S_semi s).comp (S_semi t)) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S_semi t u) v = @inner ℝ H_OS _ u (S_semi t v)) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S_semi t u‖ ≤ ‖u‖) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S_semi t u)) ∧
         (∀ u : H_OS, ContinuousOn (fun t : ℝ => S_semi t u) (Set.Ici 0)) ∧
         0 < m ∧ BddAbove R_centered ∧ m = sSup R_centered ∧ (∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t →
           ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖ ∧
           @inner ℝ H_OS _ v (S_semi t v) ≤ Real.exp (-m * t) * ‖v‖ ^ 2) ∧
         (∀ u : H_OS, (∃ t : ℝ, 0 < t ∧ S_semi t u = u) → ∃ a b : ℝ, u = a • oneVec + b • iVec) ∧
         BddAbove R_linear ∧ sSup R_linear = m)) ∧
      -- (I-b) The lattice fields are tempered distributions, and the limit of their characteristic
      -- functions is continuous at `0`.
      (let L_char : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
         fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
       (∀ (k : ℕ) (σ_spin : (ℤ × ℤ × ℤ) → Bool),
         ∃ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, ∀ f, T f = smearSchwartz k f σ_spin) ∧
       (∀ (k : ℕ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ), Measurable (smearSchwartz k f)) ∧
       (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, Filter.Tendsto
           (fun k => ∫ σ_spin, Complex.exp (Complex.I * (smearSchwartz k f σ_spin : ℂ)) ∂(μ k))
           Filter.atTop (nhds (L_char f))) ∧
       (∃ C : ℝ, ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
         ‖L_char f - 1‖ ≤ C * (Real.sqrt (∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume) +
           ∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume)) ∧
       ContinuousAt L_char 0) ∧
      -- (I-c) Theorem 2.1, convergence in law on `S'(ℝ³)`: `fieldDist k` is the lattice field, `ν` the
      -- limit.
      (letI : MeasurableSpace (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) := borel _
       let L_char : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
         fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
       ∃ (fieldDist : ℕ → ((ℤ × ℤ × ℤ) → Bool) → (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
         (ν : MeasureTheory.Measure (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ))
         (_ : MeasureTheory.IsProbabilityMeasure ν), (∀ k, Continuous (fieldDist k)) ∧
         (∀ k σ f, fieldDist k σ f = smearSchwartz k f σ) ∧
         (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ,
             Complex.exp (Complex.I * (T f : ℂ)) ∂ν = L_char f) ∧
         ∀ (φ : BoundedContinuousFunction (SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ) ℝ), Filter.Tendsto
             (fun k => ∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T
               ∂(MeasureTheory.Measure.map (fieldDist k) (μ k)))
             Filter.atTop (nhds (∫ T : SchwartzMap (ℝ × ℝ × ℝ) ℝ →L[ℝ] ℝ, φ T ∂ν))) ∧
      -- (II) Theorem 3.1. For every `b > 0` and `0 < ν < m` there are `C`, `k0` and `d0 ≥ 1` such that, for `k ≥ k0`
      -- and `d ≥ d0`, an event `A` in the cube of radius `b R` at `x` and an event `D` at distance at least `d R` from
      -- `x`, both of positive probability, are independent up to a factor `exp(± C e^{-ν d})`.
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
             |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
               C * Real.exp (-ν * d)) ∧
      -- The quantum theory: `Φ [f₁, …, f_n] = φ(f₁) ⋯ φ(f_n) Ω`, translations `U`, boosts `B₁`, `B₂`, the
      -- joint spectral projections `E` and measures `μ_spec` of energy and momentum, and `j : H → H_OS`.
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (Φ : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → H) (U : (ℝ × ℝ × ℝ) → (H →L[ℂ] H)) (B₁ B₂ : ℝ → (H →L[ℂ] H))
        (R_t : ℝ → (H →L[ℂ] H)) (p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H)
        (S_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ × ℝ) → ℂ) (V_fn : ∀ n : ℕ, (Fin n → ℝ × ℝ) → (Fin n → ℂ) → ℂ)
        (E : Set (ℝ × ℝ × ℝ) → (H →L[ℂ] H)) (μ_spec : H → MeasureTheory.Measure (ℝ × ℝ × ℝ))
        (_ : ∀ ψ, MeasureTheory.IsFiniteMeasure (μ_spec ψ)) (j : H →L[ℝ] H_OS),
        -- `K₁`: the single particles, vectors with mass spectrum in `[m, 2m)`. `K_m`: those of mass `m`.
        let Ω : H := Φ []
        let K₁ : Set H := {ψ | μ_spec ψ {k | ¬ (0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m)} = 0}
        let K_m : Set H := {ψ | μ_spec ψ {k | ¬ (0 < k.2.2 ∧ mass k = m)} = 0}
        -- `MultFam n ψ S`: `n` orthogonal copies of the same spectrum, with masses in `S`.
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
        -- (G1) Theorem 1.1(a): the Wightman axioms, with temperedness, locality and covariance.
        ((∀ (P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (a b : ℂ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            Φ (P' ++ (a • f + b • g) :: Q') = a • Φ (P' ++ f :: Q') + b • Φ (P' ++ g :: Q')) ∧
          (∀ n : ℕ, ∃ (C : ℝ) (J : ℕ), ∀ L' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            L'.length = n → ‖Φ L'‖ ≤ C * (L'.map (p_c J)).prod) ∧
          ‖Ω‖ = 1 ∧ (∀ f f_c : SchwartzMap (ℝ × ℝ × ℝ) ℂ, (∀ x, f_c x = star (f x)) →
            ∀ P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ),
              @inner ℂ H _ (Φ P') (Φ (f :: Q')) = @inner ℂ H _ (Φ (f_c :: P')) (Φ Q')) ∧
          closure (Submodule.span ℂ (Set.range Φ) : Set H) = Set.univ ∧
          (∀ (P' Q' : List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            (∀ x ∈ tsupport (f : (ℝ × ℝ × ℝ) → ℂ), ∀ y ∈ tsupport (g : (ℝ × ℝ × ℝ) → ℂ),
              (x - y).2.2 ^ 2 < (x - y).1 ^ 2 + (x - y).2.1 ^ 2) →
            Φ (P' ++ f :: g :: Q') = Φ (P' ++ g :: f :: Q')) ∧
          U (0, 0, 0) = ContinuousLinearMap.id ℂ H ∧ (∀ a b ψ, U (a + b) ψ = U a (U b ψ)) ∧
          (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) ∧ (∀ ψ, Continuous (fun a => U a ψ)) ∧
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
          -- the joint spectrum of energy and momentum, in the closed forward cone
          (∀ A, MeasurableSet A → ∀ ψ, ((μ_spec ψ A).toReal : ℂ) = @inner ℂ H _ ψ (E A ψ)) ∧
          (∀ A, MeasurableSet A → ∀ ψ φ, @inner ℂ H _ (E A ψ) φ = @inner ℂ H _ ψ (E A φ)) ∧
          (∀ A A', MeasurableSet A → MeasurableSet A' → ∀ ψ, E (A ∩ A') ψ = E A (E A' ψ)) ∧
          (∀ ψ a, @inner ℂ H _ ψ (U a ψ) =
            ∫ k : ℝ × ℝ × ℝ, Complex.exp (Complex.I * ((mink k a : ℝ) : ℂ)) ∂(μ_spec ψ)) ∧
          (∀ ψ t, 0 ≤ t → @inner ℂ H _ ψ (R_t t ψ) =
            ((∫ k : ℝ × ℝ × ℝ, Real.exp (-t * k.2.2) ∂(μ_spec ψ) : ℝ) : ℂ)) ∧
          (∀ ψ, μ_spec ψ {k | ¬ (0 ≤ k.2.2 ∧ k.1 ^ 2 + k.2.1 ^ 2 ≤ k.2.2 ^ 2)} = 0) ∧
          -- time-ordered products of the field; their inner products are moments of `X_bar`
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
          -- the moments `S_fn` of `X_bar` continue analytically to the Wightman functions
          (∀ n : ℕ, ContinuousOn (S_fn n) (NC n)) ∧
          (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
            (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℝ)) →
            (∀ i j_idx, i ≠ j_idx → Disjoint (tsupport (f i : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (f j_idx : (ℝ × ℝ × ℝ) → ℝ))) →
            ((∫ ω, ∏ i : Fin n, X_bar (f i) ω ∂P : ℝ) : ℂ) = ∫ x : Fin n → ℝ × ℝ × ℝ,
                S_fn n x * ∏ i : Fin n, ((f i (x i) : ℝ) : ℂ) ∂MeasureTheory.volume) ∧
          (∀ n : ℕ, ContinuousOn (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℂ) => V_fn n p.1 p.2)
            (Set.univ ×ˢ DomD n)) ∧
          (∀ (n : ℕ) (x_sp : Fin n → ℝ × ℝ), DifferentiableOn ℂ (V_fn n x_sp) (DomD n)) ∧
          (∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℂ) (s : Fin n → ℝ),
            (∀ i, HasCompactSupport (f i : (ℝ × ℝ × ℝ) → ℂ)) →
            (∀ i j_idx, i < j_idx → s i < s j_idx) →
            Filter.Tendsto (fun ε : ℝ => ∫ x : Fin n → ℝ × ℝ × ℝ,
                  V_fn n (spaceOf x) (fun l => ((x l).2.2 : ℂ) + ((ε * s l : ℝ) : ℂ) * Complex.I) *
                    ∏ l : Fin n, f l (x l) ∂MeasureTheory.volume)
              (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (@inner ℂ H _ Ω (Φ (List.ofFn f))))) ∧
          (∀ (n : ℕ) (x : Fin n → ℝ × ℝ × ℝ), (∀ i j_idx, i < j_idx → (x i).2.2 < (x j_idx).2.2) →
            S_fn n x = V_fn n (spaceOf x) (fun l => (((x l).2.2 : ℝ) : ℂ) * Complex.I)) ∧
          -- the vacuum is unique
          (∀ ψ : H, (∀ a : ℝ × ℝ × ℝ, U a ψ = ψ) → ∃ c : ℂ, ψ = c • Ω) ∧
          -- `H` is the reflection space of the field
          (∀ u v : H, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H _ u v).re) ∧ j Ω = oneVec ∧
          (∀ t : ℝ, 0 ≤ t → ∀ u : H, j (R_t t u) = S_semi t (j u)) ∧ (∀ f, IsPosTest f →
            j (p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • Ω) = ι (linCentered f)) ∧
          Function.Surjective j ∧
          (∀ (u : H) (G : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ), G ∈ 𝒜_cyl → j u = ι G →
            j (Complex.I • u) = ι (fun ω => Complex.I * G ω) ∧
            ∀ a : ℝ × ℝ, j (U (a.1, a.2, 0) u) = ι (fun ω => G (transΩ (a.1, a.2, 0) ω)))) ∧
        -- (G2) The mass gap is exactly `m`.
        (0 < m ∧ (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 → μ_spec ψ {k | k.2.2 < m} = 0) ∧
          (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 → μ_spec ψ {k | k.2.2 ^ 2 - (k.1 ^ 2 + k.2.1 ^ 2) < m ^ 2} = 0) ∧
          (∀ ε : ℝ, 0 < ε → ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧ μ_spec ψ {k | m + ε < k.2.2} = 0)) ∧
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
        -- (G5) Theorem 1.1(b), Proposition 5.3: finitely many masses `F_b` in `[m, b]`, isolated, of finite
        -- multiplicity.
        (∀ b : ℝ, m ≤ b → b < 2 * m → ∃ F_b : Finset ℝ, m ∈ F_b ∧ (∀ lam ∈ F_b, m ≤ lam ∧ lam ≤ b) ∧
            (∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
              μ_spec ψ {k | m ≤ mass k ∧ mass k ≤ b ∧ mass k ∉ (F_b : Set ℝ)} = 0) ∧
            (∀ lam ∈ F_b, ∃ ψ : H, @inner ℂ H _ Ω ψ = 0 ∧ ψ ≠ 0 ∧ μ_spec ψ {k | mass k ≠ lam} = 0) ∧
            (∀ lam ∈ F_b, ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : H, @inner ℂ H _ Ω ψ = 0 →
              μ_spec ψ {k | 0 < |mass k - lam| ∧ |mass k - lam| < δ} = 0) ∧
            (∃ N : ℕ, ∀ (n : ℕ) (ψ : Fin n → H), MultFam n ψ (Set.Icc m b) → n ≤ N)) ∧
        -- (G6) Theorem 1.1(c): the covariance comes from a mass measure `σ` with an atom `Z > 0` at `m`,
        -- and its asymptotics.
        (∃ σ : MeasureTheory.Measure ℝ, σ (Set.Iio m) = 0 ∧
          (∀ r : ℝ, 0 < r → MeasureTheory.IntegrableOn (fun lam => yukawaKernel r lam) (Set.Ici m) σ) ∧
          (∀ f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
            HasCompactSupport (g : (ℝ × ℝ × ℝ) → ℝ) →
            Disjoint (tsupport (f : (ℝ × ℝ × ℝ) → ℝ)) (tsupport (g : (ℝ × ℝ × ℝ) → ℝ)) →
            (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) * (X_bar g ω - ∫ ω', X_bar g ω' ∂P) ∂P) =
              ∫ x : ℝ × ℝ × ℝ, ∫ y : ℝ × ℝ × ℝ, f x * g y * kallenLehmannCov σ m (norm3 (x - y))
                  ∂MeasureTheory.volume ∂MeasureTheory.volume) ∧
          (∃ (Z ε C : ℝ), 0 < Z ∧ 0 < ε ∧ 0 < C ∧ σ {m} = ENNReal.ofReal Z ∧ ∀ r : ℝ, 1 ≤ r →
              |kallenLehmannCov σ m r - Z * yukawaKernel r m| ≤ C * Real.exp (-(m + ε) * r) / r) ∧
          Filter.Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r)
            Filter.atTop (nhds (σ {m}).toReal) ∧
          Filter.Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * kallenLehmannCov σ m r))
            Filter.atTop (nhds m)) ∧
        -- (G7) Proposition 5.4: `W_out r` and `W_in r` map `r` particles to their outgoing and incoming
        -- states.
        (∃ (W_in W_out : ∀ r : ℕ, MultilinearMap ℂ (fun _ : Fin r => H) H),
          -- (G7.1) Inner products of bosons, the vacuum, and single particles.
          (∀ (r s : ℕ) (ψ : Fin r → H) (φ : Fin s → H), (∀ i, ψ i ∈ K₁) → (∀ i_s, φ i_s ∈ K₁) →
            @inner ℂ H _ (W_out r ψ) (W_out s φ) =
              (if h : r = s then ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ perm i)) else 0) ∧
            @inner ℂ H _ (W_in r ψ) (W_in s φ) =
              (if h : r = s then ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ H _ (ψ i) (φ (h ▸ perm i)) else 0)) ∧
          (∀ ψ : Fin 0 → H, W_out 0 ψ = Ω ∧ W_in 0 ψ = Ω) ∧
          (∀ ψ : H, ψ ∈ K₁ → W_out 1 (fun _ => ψ) = ψ ∧ W_in 1 (fun _ => ψ) = ψ) ∧
          -- (G7.2), (G7.3) Translations and boosts act on the scattering states through the particles.
          (∀ ψ ∈ K₁, (∀ a : ℝ × ℝ × ℝ, U a ψ ∈ K₁) ∧ (∀ η : ℝ, B₁ η ψ ∈ K₁) ∧ (∀ η : ℝ, B₂ η ψ ∈ K₁)) ∧
          (∀ (a : ℝ × ℝ × ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ K₁) →
            U a (W_out r ψ) = W_out r (fun i => U a (ψ i)) ∧
            U a (W_in r ψ) = W_in r (fun i => U a (ψ i))) ∧
          (∀ (η : ℝ) (r : ℕ) (ψ : Fin r → H), (∀ i, ψ i ∈ K₁) →
            B₁ η (W_out r ψ) = W_out r (fun i => B₁ η (ψ i)) ∧
            B₁ η (W_in r ψ) = W_in r (fun i => B₁ η (ψ i)) ∧
            B₂ η (W_out r ψ) = W_out r (fun i => B₂ η (ψ i)) ∧
            B₂ η (W_in r ψ) = W_in r (fun i => B₂ η (ψ i))) ∧
          -- (G7.4) Products of wave packets with separate velocities converge to outgoing states at
          -- `t → +∞` and to incoming states at `t → -∞`.
          (∀ (T_sh : (ℝ × ℝ × ℝ) → SchwartzMap (ℝ × ℝ × ℝ) ℂ → SchwartzMap (ℝ × ℝ × ℝ) ℂ),
            (∀ a f x, T_sh a f x = f (x - a)) →
            -- One factor: fields `U_l` and a packet `fh` in the box `[c, d]`, where no mass other than `lam`
            -- occurs. Its velocities lie in `[lo, hi]`.
            let IsLetter : ℝ → ℝ → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ) → ℝ →
                ((ℝ × ℝ × ℝ) → ℂ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop :=
              fun α β U_l lam fh c d lo hi => (∀ f ∈ U_l, HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℂ)) ∧
                m ≤ lam ∧ lam < 2 * m ∧ ContDiff ℝ (⊤ : ℕ∞) fh ∧
                tsupport fh ⊆ {k : ℝ × ℝ × ℝ | c.1 < k.1 ∧ k.1 < d.1 ∧ c.2.1 < k.2.1 ∧ k.2.1 < d.2.1 ∧
                    c.2.2 < k.2.2 ∧ k.2.2 < d.2.2} ∧
                (∀ k ∈ Set.Icc c d, 0 < k.2.2 ∧ α ^ 2 < mink k k ∧ mink k k < β ^ 2) ∧
                (∀ ψ, μ_spec ψ {k | k ∈ Set.Icc c d ∧ mass k ≠ lam} = 0) ∧
                (∀ k ∈ Set.Icc c d, ((velOf lam k).1, (velOf lam k).2, (1 : ℝ)) ∈ Set.Icc lo hi)
            let stringOf : ∀ (r : ℕ), (Fin r → List (SchwartzMap (ℝ × ℝ × ℝ) ℂ)) →
                (Fin r → ℝ) → (Fin r → (ℝ × ℝ × ℝ) → ℂ) → ℝ → H := fun r U_l lam_l fh_l t =>
                ∫ x : Fin r → ℝ × ℝ × ℝ, (∏ i : Fin r, pkt (lam_l i) (fh_l i) t (x i)) •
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
          -- (G8) Theorem 1.1(d): the symmetric Fock space over `K₁` exists, and each model `F` of it has
          -- exactly one isometry into `H` with the outgoing states as values, and exactly one with the
          -- incoming states.
          (let K₁_sub : Submodule ℂ H :=
             LinearMap.range (E {k : ℝ × ℝ × ℝ | 0 < k.2.2 ∧ m ≤ mass k ∧ mass k < 2 * m}).toLinearMap
           (∀ ψ : H, ψ ∈ K₁_sub ↔ ψ ∈ K₁) ∧
           (∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
              (e : ∀ r : ℕ, (Fin r → ↥K₁_sub) → F),
              closure (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : Fin r → ↥K₁_sub), v = e r ψ} : Set F) = Set.univ ∧
              ∀ (r s : ℕ) (ψ : Fin r → ↥K₁_sub) (φ : Fin s → ↥K₁_sub), @inner ℂ F _ (e r ψ) (e s φ) =
                  if h : r = s then
                    ∑ perm : Equiv.Perm (Fin r), ∏ i : Fin r, @inner ℂ (↥K₁_sub) _ (ψ i) (φ (h ▸ perm i))
                  else 0) ∧
           (∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
              (e : ∀ r : ℕ, (Fin r → ↥K₁_sub) → F),
              closure (Submodule.span ℂ {v : F | ∃ (r : ℕ) (ψ : Fin r → ↥K₁_sub), v = e r ψ} : Set F) = Set.univ →
              (∀ (r s : ℕ) (ψ : Fin r → ↥K₁_sub) (φ : Fin s → ↥K₁_sub), @inner ℂ F _ (e r ψ) (e s φ) =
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
          -- (G9) Theorem 1.1(e): the two-particle continuum is `[2m, ∞)`.
          (let W2_out : H → H → H := fun ψ φ => W_out 2 (fun i => if i = 0 then ψ else φ)
           let W2_in : H → H → H := fun ψ φ => W_in 2 (fun i => if i = 0 then ψ else φ)
           (∀ ψ ∈ K₁, ∀ φ ∈ K₁, μ_spec (W2_out ψ φ) {k | mass k < 2 * m} = 0 ∧
             μ_spec (W2_in ψ φ) {k | mass k < 2 * m} = 0) ∧
           (∀ ψ ∈ K_m, ∀ φ ∈ K_m, μ_spec (W2_out ψ φ) {k | mass k < 2 * m} = 0 ∧
             MeasureTheory.Measure.AbsolutelyContinuous
               (MeasureTheory.Measure.map mass (μ_spec (W2_out ψ φ))) MeasureTheory.volume ∧
             (∀ M : ℝ, μ_spec (W2_out ψ φ) {k | mass k = M} = 0) ∧
             μ_spec (W2_in ψ φ) {k | mass k < 2 * m} = 0 ∧
             MeasureTheory.Measure.AbsolutelyContinuous
               (MeasureTheory.Measure.map mass (μ_spec (W2_in ψ φ))) MeasureTheory.volume ∧
             (∀ M : ℝ, μ_spec (W2_in ψ φ) {k | mass k = M} = 0)) ∧
           (∀ u v : ℝ, u < v → (Set.Ioo u v ∩ Set.Ici (2 * m)).Nonempty →
             (∃ ψ ∈ K_m, ∃ φ ∈ K_m, 0 < μ_spec (W2_out ψ φ) {k | mass k ∈ Set.Ioo u v}) ∧
             (∃ ψ ∈ K_m, ∃ φ ∈ K_m, 0 < μ_spec (W2_in ψ φ) {k | mass k ∈ Set.Ioo u v})))) := by sorry

end IsingStableParticles
