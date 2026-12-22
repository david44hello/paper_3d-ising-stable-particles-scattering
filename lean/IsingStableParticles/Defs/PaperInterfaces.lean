-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

namespace IsingStableParticles

open scoped BigOperators

/-! ### Section 2 interface: Bulk scaling limit and reflection-positive semigroup -/

/-- Quantitative interface for Section 2 (Theorem 2.1) along an admissible `RegimeSequence reg`
(`R_k ≥ 3`, `R_k → ∞`, `β_k ↑ β_c` for thermal or `β_k = β_c` for magnetic, `h_k = u / S_k`) on
a shared physical reflection Hilbert space `PhysSpace`. -/
structure BulkScalingSystem (reg : Regime) (seq : RegimeSequence reg) (PhysSpace : Type) where
  /-- Critical spin dimension `Δ ∈ (1/2, 3/4)` (Hexagon 2612.02399v2, 2612.03270v2, 2612.03280v1). -/
  delta : ℝ
  delta_bounds : 1 / 2 < delta ∧ delta < 3 / 4
  /-- Real Schwartz test functions with Euclidean isometry action (including translations),
 `L²` norm, and `2Δ`-kernel integral `∫∫ |f(x) f(y)| |x - y|^{-2Δ} dx dy`. -/
  Test : Type
  Eucl : Type
  act : Eucl → Test → Test
  translate : (ℝ × ℝ × ℝ) → Eucl
  l2Norm : Test → ℝ
  proxyKernelInt : Test → ℝ
  /-- Single limiting random-distribution law type on `S'(ℝ³)` carrying its characteristic
 functional and joint Schwartz moments. -/
  LimitLaw : Type
  lawCharFn : LimitLaw → Test → ℂ
  lawMom : LimitLaw → (j : ℕ) → (Fin j → Test) → ℝ
  /-- Lattice characteristic functions along `seq`, cutoff-tilted characteristic functions at
 cutoff radius `M`, and their fixed-`M` scaling limits. -/
  charFn_R : ℕ → Test → ℂ
  charFn_M : ℕ → ℕ → Test → ℂ
  charFn_lim_M : ℕ → Test → ℂ
  /-- Section 2.2 uniform cutoff error on Schwartz tests along `seq`. -/
  cutoff_err : ∀ f : Test, ∃ e : ℕ → ℝ,
    Filter.Tendsto e Filter.atTop (nhds 0) ∧
    ∀ k M : ℕ, ‖charFn_R k f - charFn_M k M f‖ ≤ e M
  /-- Fixed-cutoff scaling convergence along `seq` (from zero-field thermal / magnetic limits). -/
  cutoff_R_tendsto : ∀ M : ℕ, ∀ f : Test,
    Filter.Tendsto (fun k => charFn_M k M f) Filter.atTop (nhds (charFn_lim_M M f))
  /-- Vanishing Euclidean-isometry discretization error for characteristic functions along `seq`. -/
  charFn_eucl_err : ∀ g : Eucl, ∀ f : Test,
    Filter.Tendsto (fun k => charFn_R k (act g f) - charFn_R k f) Filter.atTop (nhds 0)
  /-- Nuclear Schwartz continuity-theorem bridge: pointwise convergence of characteristic
 functions yields a limiting distributional law `X : LimitLaw` realizing those limits. -/
  continuity_bridge :
    (∀ f : Test, ∃ L : ℂ, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds L)) →
    ∃ X : LimitLaw, ∀ f : Test,
      Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f))
  /-- Lattice joint Schwartz moments along `seq` and vanishing Euclidean error. -/
  jointMom_R : ℕ → (j : ℕ) → (Fin j → Test) → ℝ
  jointMom_eucl_err : ∀ (g : Eucl) (j : ℕ) (fs : Fin j → Test),
    Filter.Tendsto (fun k => jointMom_R k j (fun i => act g (fs i)) - jointMom_R k j fs)
      Filter.atTop (nhds 0)
  /-- Lattice and limiting variance and centered log-Laplace functional along `seq`, bounded by
 discrete majorants converging to the continuum bounds (2.1)–(2.2). -/
  var_R : ℕ → Test → ℝ
  var_lim : Test → ℝ
  varMaj_R : ℕ → Test → ℝ
  C_var : ℝ
  C_var_nonneg : 0 ≤ C_var
  var_R_le_maj : ∀ k f, var_R k f ≤ varMaj_R k f
  varMaj_tendsto : ∀ f,
    Filter.Tendsto (fun k => varMaj_R k f) Filter.atTop (nhds (C_var * (l2Norm f) ^ 2))
  var_R_tendsto : ∀ f, Filter.Tendsto (fun k => var_R k f) Filter.atTop (nhds (var_lim f))
  logLaplace_R : ℕ → Test → ℝ
  logLaplace_lim : Test → ℝ
  proxyMaj_R : ℕ → Test → ℝ
  C_proxy : ℝ
  C_proxy_nonneg : 0 ≤ C_proxy
  logLaplace_R_le_maj : ∀ k f, logLaplace_R k f ≤ proxyMaj_R k f
  proxyMaj_tendsto : ∀ f,
    Filter.Tendsto (fun k => proxyMaj_R k f) Filter.atTop (nhds (C_proxy * proxyKernelInt f))
  logLaplace_R_tendsto : ∀ f,
    Filter.Tendsto (fun k => logLaplace_R k f) Filter.atTop (nhds (logLaplace_lim f))
  /-- Uniform-integrability bridge from convergence in law + proxy (2.1) to joint moments. -/
  uniform_integrability_moments : ∀ X : LimitLaw,
    (∀ f : Test, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f))) →
    (∀ f : Test, logLaplace_lim f ≤ C_proxy * proxyKernelInt f) →
    ∀ (j : ℕ) (fs : Fin j → Test),
      Filter.Tendsto (fun k => jointMom_R k j fs) Filter.atTop (nhds (lawMom X j fs))
  /-- Short-distance rescaling `f_b(x) = b^{-3} f(x/b)`: rescaled fourth cumulant tends to
 `critFourthCumulant ≠ 0` (excluding Gaussianity). -/
  shortDistTest : ℕ → Test
  shortDistScale : ℕ → ℝ
  critFourthCumulant : ℝ
  critFourthCumulant_ne_zero : critFourthCumulant ≠ 0
  shortDist_fourthCumulant_tendsto : ∀ X : LimitLaw,
    (∀ f : Test, Filter.Tendsto (fun k => charFn_R k f) Filter.atTop (nhds (lawCharFn X f))) →
    Filter.Tendsto (fun n : ℕ =>
      shortDistScale n *
        (lawMom X 4 (fun _ => shortDistTest n) -
         4 * lawMom X 3 (fun _ => shortDistTest n) * lawMom X 1 (fun _ => shortDistTest n) -
         3 * (lawMom X 2 (fun _ => shortDistTest n)) ^ 2 +
         12 * lawMom X 2 (fun _ => shortDistTest n) * (lawMom X 1 (fun _ => shortDistTest n)) ^ 2 -
         6 * (lawMom X 1 (fun _ => shortDistTest n)) ^ 4))
      Filter.atTop (nhds critFourthCumulant)
  /-- Positive-time support, centering, dense cylinder, and linear smear predicates on `PhysSpace`. -/
  isPosTime : PhysSpace → Prop
  centered : PhysSpace → Prop
  isCylinder : PhysSpace → Prop
  isLinear : PhysSpace → Prop
  centeredPart : PhysSpace → PhysSpace
  centered_centeredPart : ∀ v : PhysSpace, centered (centeredPart v)
  /-- Reflection pairing `⟨v, e^{-tH} v⟩` on `PhysSpace` for time shift `t ≥ 0`. -/
  pair : ℝ → PhysSpace → PhysSpace → ℝ
  reflForm_R : ℕ → PhysSpace → ℝ
  reflForm_R_nonneg : ∀ k : ℕ, ∀ v : PhysSpace, isPosTime v → 0 ≤ reflForm_R k v
  reflForm_tendsto : ∀ v : PhysSpace, isPosTime v →
    Filter.Tendsto (fun k => reflForm_R k v) Filter.atTop (nhds (pair 0 v v))
  pair_nonneg_of_posTime : (∀ v : PhysSpace, isPosTime v → 0 ≤ pair 0 v v) →
    ∀ t : ℝ, 0 ≤ t → ∀ v : PhysSpace, 0 ≤ pair t v v
  invariant_centeredPart : ∀ v : PhysSpace,
    (∀ t : ℝ, 0 ≤ t → pair t v v = pair 0 v v) →
    ∀ t : ℝ, 0 ≤ t → pair t (centeredPart v) (centeredPart v) = pair 0 (centeredPart v) (centeredPart v)
  semigroup_cs : ∀ t : ℝ, 0 ≤ t → ∀ v : PhysSpace,
    (pair t v v) ^ 2 ≤ pair 0 v v * pair (2 * t) v v
  semigroup_uniform_bound : ∀ v : PhysSpace, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ M
  decayRate : ℝ
  decayRate_pos : 0 < decayRate
  linear_exp_decay : ∀ w : PhysSpace, centered w → isLinear w →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t w w ≤ C * Real.exp (-decayRate * t)
  cyl_dominated_by_linear : ∀ v : PhysSpace, centered v → isCylinder v →
    ∃ w : PhysSpace, ∃ C : ℝ, centered w ∧ isLinear w ∧ 0 ≤ C ∧
      ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * pair t w w
  decay_on_cyl_to_centered : ∀ r : ℝ,
    (∀ v : PhysSpace, centered v → isCylinder v →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)) →
    ∀ v : PhysSpace, centered v →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)
  linear_lower_witness : ∃ w : PhysSpace, ∃ c : ℝ, ∃ Λ : ℝ,
    centered w ∧ isLinear w ∧ 0 < c ∧ 0 < Λ ∧
      ∀ t : ℝ, 0 ≤ t → c * Real.exp (-Λ * t) ≤ pair t w w

/-- Fourth cumulant of a limiting law `X : B.LimitLaw` at test `f`, computed from `B.lawMom X`. -/
def BulkScalingSystem.fourthCumulantLaw {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    (B : BulkScalingSystem reg seq PhysSpace) (X : B.LimitLaw) (f : B.Test) : ℝ :=
  let m1 := B.lawMom X 1 (fun _ => f)
  let m2 := B.lawMom X 2 (fun _ => f)
  let m3 := B.lawMom X 3 (fun _ => f)
  let m4 := B.lawMom X 4 (fun _ => f)
  m4 - 4 * m3 * m1 - 3 * m2 ^ 2 + 12 * m2 * m1 ^ 2 - 6 * m1 ^ 4

/-- First-moment mean `E_X[X(f)] = S₁(f)` of a limiting law `X : B.LimitLaw`. -/
def BulkScalingSystem.meanLaw {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    (B : BulkScalingSystem reg seq PhysSpace) (X : B.LimitLaw) (f : B.Test) : ℝ :=
  B.lawMom X 1 (fun _ => f)

/-- Set of common exponential decay rates valid across all vectors satisfying predicate `P`. -/
def BulkScalingSystem.decayRateSet {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    (B : BulkScalingSystem reg seq PhysSpace) (P : PhysSpace → Prop) : Set ℝ :=
  {r : ℝ | ∀ v : PhysSpace, P v → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → B.pair t v v ≤ C * Real.exp (-r * t)}

/-- Lower edge `inf spec(H|_{P})` defined as the supremum of common exponential decay rates on `P`. -/
noncomputable def BulkScalingSystem.spectralLowerEdge {reg : Regime} {seq : RegimeSequence reg}
    {PhysSpace : Type} (B : BulkScalingSystem reg seq PhysSpace) (P : PhysSpace → Prop) : ℝ :=
  sSup (B.decayRateSet P)

/-! ### Section 3 interface: Coupled `U, V, J`, concrete finite Ising odds, & monotone class -/

/-- Interface for Section 3 (Theorem 3.1) along `seq : RegimeSequence reg`:
1. Takes the actual coupled Section 3.2 observables `U, V, J` (`U ≤ (1/4) U(·-q) + K J`,
 `V ≤ (1/4) V(·-q) + K U`, `J ≤ C_J e^{-ms}`) and derives `P(s) = max(V(s), 4K U(s))` in Lean.
2. Realizes finite-cylinder exterior pairs `(A, D)` via a limiting joint table of finite
 ferromagnetic `FiniteIsingModel` marginals (whose ferromagnetic `OddsMonotone` is proved
 unconditionally in Lean via Ahlswede–Daykin/FKG and passed to the limit, not assumed)
 together with the two-shell relative probability bound on `U+` and `U-`
 (converted to extremal log-odds variation in Lean via Bayes' formula). -/
structure ExteriorComparisonSystem (reg : Regime) (seq : RegimeSequence reg) where
  m : ℝ
  hm : 0 < m
  b : ℝ
  hb : 0 < b
  ν : ℝ
  hν0 : 0 < ν
  hνm : ν < m
  q : ℝ
  hq0 : 0 < q
  hq_half : q < 1 / 2
  hq_exp : Real.exp (m * q) < 2
  /-- Coupled Section 3.2 observables `U(s), V(s), J(s)` and local-test constant `K_loc > 0`. -/
  K_loc : ℝ
  hK_pos : 0 < K_loc
  U : ℝ → ℝ
  V : ℝ → ℝ
  J : ℝ → ℝ
  U_nonneg : ∀ s, 0 ≤ U s
  V_nonneg : ∀ s, 0 ≤ V s
  U_init : ℝ
  V_init : ℝ
  U_init_nonneg : 0 ≤ U_init
  V_init_nonneg : 0 ≤ V_init
  U_base : ∀ s, 1 / 2 ≤ s → s < 1 → U s ≤ U_init
  V_base : ∀ s, 1 / 2 ≤ s → s < 1 → V s ≤ V_init
  C_J : ℝ
  C_J_nonneg : 0 ≤ C_J
  J_tail : ∀ s, 1 ≤ s → J s ≤ C_J * Real.exp (-m * s)
  U_step : ∀ s, 1 ≤ s → U s ≤ (1 / 4) * U (s - q) + K_loc * J s
  V_step : ∀ s, 1 ≤ s → V s ≤ (1 / 4) * V (s - q) + K_loc * U s
  ρ : ℝ
  hρ0 : 0 < ρ
  hρ_quarter : ρ < 1 / 4
  hνρ : ν * (1 + 2 * ρ) < m
  Ω : ℕ → Type
  instMS : ∀ k : ℕ, MeasurableSpace (Ω k)
  prob : ∀ k : ℕ, @MeasureTheory.Measure (Ω k) (instMS k)
  isProb : ∀ k : ℕ, @MeasureTheory.IsProbabilityMeasure (Ω k) (instMS k) (prob k)
  Geom : ℕ → ℝ → Type
  EventB : ∀ k d, Geom k d → Set (Set (Ω k))
  FinCylU : ∀ k d, Geom k d → Set (Set (Ω k))
  eventB_measurable : ∀ k d (g : Geom k d), ∀ A ∈ EventB k d g,
    @MeasurableSet (Ω k) (instMS k) A
  finCylU_algebra : ∀ k d (g : Geom k d), IsSetAlgebra (FinCylU k d g)
  finCylU_measurable : ∀ k d (g : Geom k d), ∀ D ∈ FinCylU k d g,
    @MeasurableSet (Ω k) (instMS k) D
  C_shell : ℝ
  C_shell_pos : 0 < C_shell
  M_term : ℝ
  M_term_pos : 0 < M_term
  d_shift : ℕ
  k_step : ℕ → ℝ → ℕ
  /-- Exhaustion-consistent finite-volume ferromagnetic Ising realization for finite exterior
 cylinders: for shell scale `s ≥ 1` with `C_shell s^6 max(V s, 4 K_loc U s) < α`, finite-cylinder
 events `(A, D)` are realized by a strictly positive joint distribution `μ` on finite sites
 `(B_set, U_set)` that is the entrywise limit of marginals of a sequence of concrete finite
 ferromagnetic Ising models `M_n` on `B_set ⊕ U_set ⊕ Ext_n` (passing our proved finite-volume
 ferromagnetic cross-product inequality to the limit proves `μ.OddsMonotone` in Lean!), together
 with the two-shell relative probability control on extremal assignments `U+` and `U-`. -/
  finite_cyl_ising_realization : ∀ (s : ℕ), 1 ≤ s → ∀ (α : ℝ), 0 < α →
    C_shell * (s : ℝ) ^ 6 * max (V (s : ℝ)) (4 * K_loc * U (s : ℝ)) < α →
    ∀ (k : ℕ) (d : ℝ), k_step s α ≤ k → ((d_shift + 2 * s + 1 : ℕ) : ℝ) ≤ d →
    ∀ (g : Geom k d) (A : Set (Ω k)) (D : Set (Ω k)),
      A ∈ EventB k d g → D ∈ FinCylU k d g →
      0 < (prob k A).toReal → 0 < (prob k D).toReal →
      ∃ (B_set U_set : Type) (_ : Fintype B_set) (_ : Fintype U_set)
        (_ : DecidableEq B_set) (_ : DecidableEq U_set)
        (μ : FiniteJointDist (SpinConfig B_set) (SpinConfig U_set))
        (Af : Finset (SpinConfig B_set)) (Df : Finset (SpinConfig U_set)),
        Af.Nonempty ∧ Df.Nonempty ∧
        (prob k (A ∩ D)).toReal = μ.jointProb Af Df ∧
        (prob k A).toReal = μ.margA Af ∧
        (prob k D).toReal = μ.margB Df ∧
        (∃ (Ext : ℕ → Type) (_ : ∀ n, Fintype (Ext n)) (_ : ∀ n, DecidableEq (Ext n))
           (M_n : ∀ n, FiniteIsingModel (B_set ⊕ U_set ⊕ Ext n)),
           ∀ (i : SpinConfig B_set) (j : SpinConfig U_set),
             Filter.Tendsto (fun n =>
               let B_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                 Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
               let U_fin : Finset (B_set ⊕ U_set ⊕ Ext n) :=
                 Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                   Sum.inr_injective.comp Sum.inl_injective⟩
               let i_fin : SpinConfig B_fin := fun v =>
                 match v.1 with
                 | Sum.inl b => i b
                 | Sum.inr _ => false
               let j_fin : SpinConfig U_fin := fun v =>
                 match v.1 with
                 | Sum.inr (Sum.inl u) => j u
                 | _ => false
               (M_n n).jointMarginalProb B_fin U_fin i_fin j_fin)
               Filter.atTop (nhds (μ.p i j))) ∧
        let δ_iter := M_term * α ^ Nat.floor (((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ)))
        ∀ (i : SpinConfig B_set) (e : Bool),
          |(μ.p i (fun _ => e) / μ.margA {i}) / μ.margB {fun _ => e} - 1| ≤ δ_iter

/-! ### Section 4 interfaces: Unified concrete 3D Ising torus transfer system -/

/-- Interface for Lemma 4.2 along `seq`: comparison of square cylinder and periodic cube against
bulk for observables of coordinate spans `≤ 2w / 3`, via concentric-cube Eq. (4.2). -/
structure CylinderBulkCompareSystem (reg : Regime) (seq : RegimeSequence reg) where
  Obs : Type
  normInf : Obs → ℝ
  normInf_nonneg : ∀ G, 0 ≤ normInf G
  AdmissibleSpan : ℕ → Obs → Prop
  expCyl : ℕ → ℕ → Obs → ℝ
  expCube : ℕ → ℕ → Obs → ℝ
  expBulk : ℕ → Obs → ℝ
  ν : ℝ
  hν : 0 < ν
  C_patch : ℝ
  C_patch_pos : 0 < C_patch
  k0 : ℕ
  w0 : ℕ
  patch_avg_bound_cyl : ∀ k w : ℕ, k0 ≤ k → w0 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
    |expCyl k w G - expBulk k G| ≤
      C_patch * (w : ℝ) ^ 5 * Real.exp (-ν * (w : ℝ) / 40) * normInf G
  patch_avg_bound_cube : ∀ k w : ℕ, k0 ≤ k → w0 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
    |expCube k w G - expBulk k G| ≤
      C_patch * (w : ℝ) ^ 5 * Real.exp (-ν * (w : ℝ) / 40) * normInf G

/-- Helper `NeZero` for `w * seq.R k` whenever `1 ≤ w` (since `seq.R k ≥ 3`). -/
lemma prod_neZero_of_pos {reg : Regime} (seq : RegimeSequence reg) (k w : ℕ) (hw : 1 ≤ w) :
    NeZero (w * seq.R k) :=
  ⟨Nat.mul_ne_zero (by omega) (Nat.ne_of_gt (seq.R_pos k))⟩

/-- Concrete dimension `2^(w₁ R_k · w₂ R_k)` of `SpinConfig (TorusRow w1 w2 (seq.R k))`, strictly
positive and at least `2` for all `w₁, w₂ ≥ 1` and `R_k ≥ 3`. -/
lemma torusConfig_card_pos {reg : Regime} (seq : RegimeSequence reg) (k w1 w2 : ℕ)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) :
    letI := prod_neZero_of_pos seq k w1 hw1
    letI := prod_neZero_of_pos seq k w2 hw2
    0 < Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))) := by
  let _ := prod_neZero_of_pos seq k w1 hw1
  let _ := prod_neZero_of_pos seq k w2 hw2
  exact Fintype.card_pos

/-- Unified concrete Section 4 interface along `seq : RegimeSequence reg` for Lemma 4.3,
Lemma 4.4, and Theorem 4.1 on the **exact same** concrete 3D Ising spatial-torus transfer
spectra (`IsConcreteTorusSpectrum` with actual dimension `2^(w₁ R_k · w₂ R_k)` and `R_k ≥ 3`):
- 3D partition-function symmetries `Z_symm_12` and `Z_symm_13` are **proved in Lean** from
 `isConcrete` (not assumed).
- Lemma 4.3's trace bound is **proved in Lean** from the `P^{R l_w}` Markov transition-ratio bound
 via diagonal summation `∑_s P^{R l_w}(s, s) = traceAt l_w`.
- The covariance bound for Lemma 4.4 is **proved in Lean** by constructing a concrete nonzero increasing
 first-excited eigenfunction `ψ` of `P`, proving `Cov_π(sgn ψ(S_0), ψ(S_{Rl})) = e^{-gl} E_π|ψ|`,
 and summing the explicit `cylinder_patch_revelation_bayes` patch-revelation input (motivated by
 martingale patch revelation + Bayes from Theorem 3.1). -/
structure TorusCountSystem (reg : Regime) (seq : RegimeSequence reg) where
  m : ℝ
  hm : 0 < m
  spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
    letI := prod_neZero_of_pos seq k w1 hw1
    letI := prod_neZero_of_pos seq k w2 hw2
    TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
      (torusConfig_card_pos seq k w1 w2 hw1 hw2)
  perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ
  perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
    letI := prod_neZero_of_pos seq k w1 hw1
    letI := prod_neZero_of_pos seq k w2 hw2
    SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ
  /-- Exact concrete identification with `torusTransferMatrix w1 w2 (seq.R k) (seq.β k) (seq.h k)`. -/
  isConcrete : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
    letI := prod_neZero_of_pos seq k w1 hw1
    letI := prod_neZero_of_pos seq k w2 hw2
    IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
      (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2)
  /-- Section 4.2 Eq. (4.2) transition-kernel ratio bound on rows `0` and `l_w` (for Lemma 4.3).
 Summing the diagonal `∑_s (P^{R l_w})(s, s) = traceAt l_w` is proved in Lean. -/
  C_mix : ℝ
  C_mix_pos : 0 < C_mix
  w_thresh : ℕ → ℕ
  k_thresh : ℕ → ℕ
  markov_ratio_at_lw : ∀ K : ℕ, 1 ≤ K →
    ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
    w_thresh K ≤ w → k_thresh K ≤ k →
    let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
    lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
    C_mix * (w : ℝ) ^ 4 * Real.exp (-(m / 2) * (lw : ℝ) / 8) ≤ 1 / 2 →
    letI := prod_neZero_of_pos seq k w1 hw1
    letI := prod_neZero_of_pos seq k w2 hw2
    let P := markovKernelOfPerron
      (torusTransferMatrix w1 w2 (seq.R k) (seq.β k) (seq.h k))
      (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2)
    let π := stationaryLawOfPerron (perronVec k w1 w2 hw1 hw2)
    ∀ s : SpinConfig (TorusRow w1 w2 (seq.R k)),
      (P ^ (seq.R k * lw)) s s ≤
        (1 + C_mix * (w : ℝ) ^ 4 * Real.exp (-(m / 2) * (lw : ℝ) / 8)) * π s
  /-- Explicit patch-revelation input on the square cylinder (for Lemma 4.4, motivated by
 Theorem 3.1 boundary-mixture patch revelation): for any `0 < ν < m`, any large `k, w`, and any
 centered increasing row function `ψ`, upper-bounds the `Rl`-step covariance of `sgn(ψ(S_0))`
 and `ψ(S_{Rl})` (`l = ⌊w/4⌋`) by a sum of `≤ C_pat w²` terms, each bounded by
 `4 C_ext e^{-ν (l - 1)} E_π|ψ|` (with constant enlarged by `e^ν` if written at rate `e^{-ν l}`). -/
  cylinder_patch_revelation_bayes : ∀ ν : ℝ, 0 < ν → ν < m →
    ∃ C_pat C_ext : ℝ, ∃ k_ν w_ν : ℕ, 0 < C_pat ∧ 0 < C_ext ∧
      ∀ (k w : ℕ) (hw : 1 ≤ w), k_ν ≤ k → w_ν ≤ w →
        letI := prod_neZero_of_pos seq k w hw
        let P := markovKernelOfPerron
          (torusTransferMatrix w w (seq.R k) (seq.β k) (seq.h k))
          (perron k w w hw hw) (perronVec k w w hw hw)
        let π := stationaryLawOfPerron (perronVec k w w hw hw)
        let l := w / 4
        ∀ ψ : SpinConfig (TorusRow w w (seq.R k)) → ℝ,
          Monotone ψ → (∑ s, π s * ψ s) = 0 →
          ∃ (N_pat : ℕ) (qPlus qMinus : Fin N_pat → SpinConfig (TorusRow w w (seq.R k)) → ℝ),
            (N_pat : ℝ) ≤ C_pat * (w : ℝ) ^ 2 ∧
            (∀ j s', |qPlus j s' - 1| ≤ C_ext * Real.exp (-ν * ((l : ℝ) - 1)) ∧
                     |qMinus j s' - 1| ≤ C_ext * Real.exp (-ν * ((l : ℝ) - 1))) ∧
            (∑ s, ∑ s', π s * (P ^ (seq.R k * l)) s s' * realSgn (ψ s) * ψ s') ≤
              ∑ j : Fin N_pat, 2 * |∑ s', π s' * ψ s' * (qPlus j s' - qMinus j s')|

/-! ### Section 5 interfaces: Spectral sampling, spin residue, and Haag–Ruelle scattering -/

/-- Direct-integral spectral data on a compact mass interval `[m, b]` (`m ≤ b < 2m`). -/
structure SpectralFiberSystem where
  m : ℝ
  hm : 0 < m
  b : ℝ
  hmb : m ≤ b
  hb2m : b < 2 * m
  massSpec : Set ℝ
  multiplicity : ℝ → ℕ∞
  Fiber : Type
  innerK : Fiber → Fiber → ℂ
  inf_dim_orthonormal :
    ¬ ((massSpec ∩ Set.Icc m b).Finite ∧ ∀ lam ∈ massSpec ∩ Set.Icc m b, multiplicity lam < ⊤) →
    ∀ n : ℕ, ∃ e : Fin n → Fiber,
      ∀ i j : Fin n, innerK (e i) (e j) = if i = j then 1 else 0

/-- Predicate that the nonvacuum mass spectrum in `[m, b]` consists of finitely many masses,
each of finite fibre multiplicity. -/
def FiniteShellsUpTo (massSpec : Set ℝ) (multiplicity : ℝ → ℕ∞) (m b : ℝ) : Prop :=
  (massSpec ∩ Set.Icc m b).Finite ∧ ∀ lam ∈ massSpec ∩ Set.Icc m b, multiplicity lam < ⊤

/-- Predicate that `lam` is an isolated point of the nonvacuum invariant mass spectrum `massSpec`. -/
def IsolatedInMassSpec (massSpec : Set ℝ) (lam : ℝ) : Prop :=
  lam ∈ massSpec ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ massSpec, μ ≠ lam → δ ≤ |μ - lam|

/-- Interface for Proposition 5.3 (rev. Prop. 5.2) on shared `PhysSpace` and concrete
`torus : TorusCountSystem reg seq`:
- `multiplicity_pos`: every represented shell in `massSpec` has strictly positive multiplicity.
- `m ∈ massSpec` is not assumed (it is proved in Lean from `m_is_lower_edge` and local finiteness).
- The lower bound for the sampling rank is no field. It is proved in Lean via the column-space projection
 `Q = proj(ran((L_R A_R)^*))` + Cauchy–Schwarz + `N^{3/2}` entrywise error from the continuum-to-
 cylinder approximation on truncated `(π/a) ℤ² ∩ [-w/8, w/8]²` translates below. -/
structure AllShellsSystem (reg : Regime) (seq : RegimeSequence reg) (PhysSpace : Type)
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace] where
  torus : TorusCountSystem reg seq
  massSpec : Set ℝ
  multiplicity : ℝ → ℕ∞
  massSpec_ge_m : ∀ lam ∈ massSpec, torus.m ≤ lam
  multiplicity_pos : ∀ lam ∈ massSpec, 0 < multiplicity lam
  m_is_lower_edge : ∀ ε : ℝ, 0 < ε → ∃ lam ∈ massSpec, lam < torus.m + ε
  fiber : ∀ (b : ℝ), torus.m ≤ b → b < 2 * torus.m → SpectralFiberSystem
  fiber_m : ∀ b h1 h2, (fiber b h1 h2).m = torus.m
  fiber_b : ∀ b h1 h2, (fiber b h1 h2).b = b
  fiber_spec : ∀ b h1 h2, (fiber b h1 h2).massSpec = massSpec
  fiber_mult : ∀ b h1 h2, (fiber b h1 h2).multiplicity = multiplicity
  /-- Continuum-to-cylinder approximation of the `N_w = n ⌊a w / (4π)⌋²` truncated `(π/a) ℤ²`
 translates on `[-w/8, w/8]²`: supplies ideal orthonormal vectors `v`, contraction `T_H` with
 `Re ⟨v_p, T_H v_p⟩ ≥ e^{-t y₀}`, `ε`-approximations `aVec`, and for large dyadic `w = 2^j`
 and `k ≥ k_s(n, w)` cylinder-lift vectors `a_R` in the concrete `torus.spec k w w` eigenbasis
 whose Gram and transfer matrices match `⟨aVec p, aVec q⟩` and `⟨aVec p, T_H (aVec q)⟩`
 entrywise up to `C_n e^{-c_cmp w}` (from Lemma 4.2 + bulk convergence).
 The entire rank lower bound is proved in Lean. -/
  cylinder_sampling_approx : ∀ (b : ℝ) (h1 : torus.m ≤ b) (h2 : b < 2 * torus.m),
    ∀ (y0 y a t ε : ℝ), b < y0 → y0 < y → y < 2 * torus.m → 0 < a →
      b ^ 2 + 2 * a ^ 2 < y0 ^ 2 → 0 < t → 0 < ε →
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (e : Fin n → (fiber b h1 h2).Fiber),
        (∀ lam p1 p2 : ℝ, torus.m ≤ lam → lam ≤ b → |p1| ≤ a → |p2| ≤ a →
          Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0) →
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
                let S := torus.spec k w w hw hw
                let t_R : ℝ := ((Nat.floor ((seq.R k : ℝ) * t) : ℕ) : ℝ) / (seq.R k : ℝ)
                ∃ a_R : Fin Nw → Fin M → ℂ,
                  ∀ p q : Fin Nw,
                    ‖(∑ r : Fin M, star (a_R p r) * a_R q r) - @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤
                      C_n * Real.exp (-c_cmp * (w : ℝ)) ∧
                    ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
                      @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤
                      C_n * Real.exp (-c_cmp * (w : ℝ))

/-- Interface for Proposition 5.4 (rev. Prop. 5.3):
- The Cauchy property of the Cook approximants at `t → ±∞` and the boost intertwining of their limits
 are no fields. They are proved in Lean via FTC / MVT from the `L¹` Cook time-derivative bound and
 the uniform `s ∈ [0, 1]` boost-interpolation derivative bound.
- Absolute continuity of the two-particle mass law is no field. It is proved in Lean from `twoParticleMom_ac`
 (`twoParticleMomMeasure ≪ volume` on `(ℝ × ℝ)²`) via slice-Jacobian + Fubini (removing the single
 critical point `x_* = q₁ √((m² + u²) / (m² + q₂²))` per slice). -/
structure HaagRuelleSystem (DenseSub FockSpace PhysSpace : Type)
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace] where
  m : ℝ
  hm : 0 < m
  embed : DenseSub →ₗ[ℂ] FockSpace
  embed_dense : DenseRange embed
  embed_norm : ∀ ψ : DenseSub, ‖embed ψ‖ = ‖ψ‖
  VacOneSpace : Set FockSpace
  vacOne_nonempty : ∃ x ∈ VacOneSpace, x ≠ 0
  natFull : FockSpace →L[ℂ] PhysSpace
  Poincare : Type
  poincare_nonempty : Nonempty Poincare
  U_dense : Poincare → DenseSub → DenseSub
  U_fock_act : Poincare → (FockSpace →L[ℂ] FockSpace)
  U_phys_act : Poincare → (PhysSpace →L[ℂ] PhysSpace)
  embed_U : ∀ g ψ, embed (U_dense g ψ) = U_fock_act g (embed ψ)
  cook : ℝ → (DenseSub →ₗ[ℂ] PhysSpace)
  /-- Cook time derivative and `L¹` decay `O((1 + t²)^{-1})` from disjoint-velocity commutator
 decay + `B'_k Ω = 0` (proving Cauchy convergence at both `t → -∞` and `t → +∞` in Lean). -/
  cookDeriv : ℝ → DenseSub → PhysSpace
  cook_hasDerivAt : ∀ (ψ : DenseSub) (t : ℝ),
    HasDerivAt (fun s : ℝ => cook s ψ) (cookDeriv t ψ) t
  cook_deriv_bound : ∀ ψ : DenseSub, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, ‖cookDeriv t ψ‖ ≤ C / (1 + t ^ 2)
  cook_norm_neg : ∀ ψ : DenseSub,
    Filter.Tendsto (fun t : ℝ => ‖cook t ψ‖) Filter.atBot (nhds ‖embed ψ‖)
  cook_norm_pos : ∀ ψ : DenseSub,
    Filter.Tendsto (fun t : ℝ => ‖cook t ψ‖) Filter.atTop (nhds ‖embed ψ‖)
  IsVacOrOneDense : DenseSub → Prop
  cook_nat_vac_one : ∀ t : ℝ, ∀ ψ : DenseSub, IsVacOrOneDense ψ → cook t ψ = natFull (embed ψ)
  vacOne_in_closure : VacOneSpace ⊆ closure (embed '' {ψ : DenseSub | IsVacOrOneDense ψ})
  /-- Boost-interpolation path `s ∈ [0, 1]` between `U_phys g (cook t ψ)` and `cook t (U_dense g ψ)`
 with uniform `s`-derivative bound `O((1 + t²)^{-1})` (proving intertwining at `t → ±∞` in Lean). -/
  boostInterp : Poincare → ℝ → ℝ → DenseSub → PhysSpace
  boostInterpDeriv : Poincare → ℝ → ℝ → DenseSub → PhysSpace
  boostInterp_zero : ∀ g t ψ, boostInterp g t 0 ψ = U_phys_act g (cook t ψ)
  boostInterp_one : ∀ g t ψ, boostInterp g t 1 ψ = cook t (U_dense g ψ)
  boostInterp_hasDerivAt : ∀ g t ψ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt (fun u : ℝ => boostInterp g t u ψ) (boostInterpDeriv g t s ψ) s
  boostInterp_deriv_bound : ∀ g ψ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖boostInterpDeriv g t s ψ‖ ≤ C / (1 + t ^ 2)
  /-- Two-particle product momentum spectral measure `μ₂` on `(ℝ × ℝ) × (ℝ × ℝ)`, absolutely
 continuous w.r.t. 4D Lebesgue measure (from Lorentz Haar averaging in Lemma 5.2) and positive on
 every nonempty open set containing a distinct-velocity pair. Pushforward mass AC is proved in Lean. -/
  twoParticleMomMeasure : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ))
  twoParticleMom_pos_open : ∀ V : Set ((ℝ × ℝ) × (ℝ × ℝ)),
    IsOpen V → (∃ q ∈ V, q.1 ≠ q.2) → 0 < twoParticleMomMeasure V
  twoParticleMom_ac :
    MeasureTheory.Measure.AbsolutelyContinuous twoParticleMomMeasure MeasureTheory.volume

/-- Pushforward invariant-mass spectral measure of the two-particle lightest-mass sector. -/
noncomputable def HaagRuelleSystem.twoParticleMassMeasure
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : HaagRuelleSystem DenseSub FockSpace PhysSpace) :
    MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.map (twoParticleInvMass S.m) S.twoParticleMomMeasure

/-! ### Structured Wightman theory record and combined interface for Theorem 1.1(a)–(e) -/

/-- Structured record for a reconstructed local scalar Wightman theory on the shared physical
reflection Hilbert space `PhysSpace`, carrying complex Wightman distributions `WightmanMom`. -/
structure ReconstructedWightmanData (Test PhysSpace : Type) where
  WightmanMom : (j : ℕ) → (Fin j → Test) → ℂ
  stateVector : Test → PhysSpace

/-- Interface assembling the Section 2–5 components on a **single shared**
`reg : Regime`, `seq : RegimeSequence reg`, and `PhysSpace`:
- The faster decay in the absence of an atom at `m` is no field. It is proved in Lean from `linSpecMeasure`
 (finite positive joint energy-mass measure for each centered linear vector, `energy ≥ mass` a.e.,
 mass marginal `≪ spinMeasure` for the exact same `spinMeasure` appearing in `spinCov_eq_kl`). -/
structure MainTheoremSystem (reg : Regime) (seq : RegimeSequence reg)
    (DenseSub FockSpace PhysSpace : Type)
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace] where
  bulk : BulkScalingSystem reg seq PhysSpace
  shells : AllShellsSystem reg seq PhysSpace
  scattering : HaagRuelleSystem DenseSub FockSpace PhysSpace
  /-- Common physical mass gap `m` across bulk, spectral, and scattering modules. -/
  h_gap_shells : shells.torus.m = bulk.spectralLowerEdge bulk.centered
  h_gap_scat : scattering.m = bulk.spectralLowerEdge bulk.centered
  /-- Section 5.1 Hölder bound and permutation symmetry on the moments `bulk.lawMom X`. -/
  schwartzSemi : bulk.Test → ℝ
  schwartzSemi_nonneg : ∀ f, 0 ≤ schwartzSemi f
  C_holder : ℝ
  C_holder_pos : 0 < C_holder
  schwinger_holder_bound : ∀ X : bulk.LimitLaw,
    (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
    ∀ (j : ℕ) (fs : Fin j → bulk.Test),
      |bulk.lawMom X j fs| ≤
        (C_holder * Real.sqrt ((j : ℝ) + 1)) ^ j * ∏ i : Fin j, schwartzSemi (fs i)
  schwinger_perm_symm : ∀ X : bulk.LimitLaw,
    (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
    ∀ (j : ℕ) (σ : Equiv.Perm (Fin j)) (fs : Fin j → bulk.Test),
      bulk.lawMom X j (fs ∘ σ) = bulk.lawMom X j fs
  IsOSReconstructionOf :
    ReconstructedWightmanData bulk.Test PhysSpace → bulk.LimitLaw → Prop
  IsGaussianWightman : ReconstructedWightmanData bulk.Test PhysSpace → Prop
  os_reconstruction : ∀ X : bulk.LimitLaw,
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
    ∃ W : ReconstructedWightmanData bulk.Test PhysSpace, IsOSReconstructionOf W X
  gaussian_transfer : ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
    IsOSReconstructionOf W X → IsGaussianWightman W → ∀ f : bulk.Test, bulk.fourthCumulantLaw X f = 0
  /-- Connected Euclidean spin covariance `C_X(r)` at radius `r > 0`, represented via (5.3) by a
 nonnegative tempered spin spectral mass measure `σ` supported on `shells.massSpec`, finite on
 `{m}`, and Yukawa-integrable at `r = 1`. -/
  spinCov : ℝ → ℝ
  spinMeasure : MeasureTheory.Measure ℝ
  spinCov_eq_kl : ∀ r : ℝ, 0 < r →
    spinCov r = kallenLehmannCov spinMeasure shells.torus.m r
  spinMeasure_supported : ∀ U : Set ℝ, MeasurableSet U → Disjoint U shells.massSpec →
    spinMeasure U = 0
  spinMeasure_atom_ne_top : spinMeasure {shells.torus.m} ≠ ⊤
  spinMeasure_integrable_one :
    MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici shells.torus.m) spinMeasure
  /-- Joint energy–mass spectral representation for each centered linear positive-time smear
 `w ∈ PhysSpace`: a finite positive measure `linSpecMeasure w` on `(E, λ) ∈ ℝ × ℝ` with
 `pair t w w = ∫ exp(-t E) d(linSpecMeasure w)` for `t ≥ 0`, `λ ≤ E` almost everywhere, and
 mass marginal `Measure.map Prod.snd (linSpecMeasure w) ≪ spinMeasure` (the exact same
 `spinMeasure` as `spinCov_eq_kl`). The faster decay without an atom at `m` is derived from it in Lean. -/
  linSpecMeasure : PhysSpace → MeasureTheory.Measure (ℝ × ℝ)
  linSpecMeasure_finite : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
    MeasureTheory.IsFiniteMeasure (linSpecMeasure w)
  linSpecMeasure_pair_eq : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
    ∀ t : ℝ, 0 ≤ t → bulk.pair t w w = ∫ p : ℝ × ℝ, Real.exp (-t * p.1) ∂(linSpecMeasure w)
  linSpecMeasure_energy_ge_mass : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
    ∀ᵐ p : ℝ × ℝ ∂(linSpecMeasure w), p.2 ≤ p.1
  linSpecMeasure_mass_ac : ∀ w : PhysSpace, bulk.centered w → bulk.isLinear w →
    MeasureTheory.Measure.AbsolutelyContinuous
      (MeasureTheory.Measure.map Prod.snd (linSpecMeasure w)) spinMeasure

end IsingStableParticles
