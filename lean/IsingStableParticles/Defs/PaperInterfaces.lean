-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath

@[expose] public section

namespace IsingStableParticles

open scoped BigOperators

/-! ### Section 2 interface: Bulk scaling limit and reflection-positive semigroup -/

/-- Quantitative interface for Section 2 (Theorem 2.1): lattice-to-continuum observables on real
Schwartz tests with `R`-dependent discrete majorants, vanishing Euclidean-isometry discretization
errors, uniform Schwartz cutoff approximation from the zero-field thermal limit (Goel 2026,
Zenodo doi:10.5281/zenodo.25438018) or critical magnetic limit (Goel 2026, Hexagon 2612.03270v2),
nuclear Schwartz continuity-theorem and uniform-integrability bridges to a single limiting law
and its joint moments, short-distance fourth-cumulant comparison of that same field, positive-time
lattice reflection positivity, and separate dense-cylinder / linear-completion subfamilies in a
common reflection Hilbert space. -/
structure BulkScalingSystem where
  regime : Regime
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
  /-- Lattice characteristic functions `E_R[exp(i X_R(f))]`, cutoff-tilted characteristic
  functions `charFn_M R M f`, and their fixed-`M` scaling limits. -/
  charFn_R : ℕ → Test → ℂ
  charFn_M : ℕ → ℕ → Test → ℂ
  charFn_lim_M : ℕ → Test → ℂ
  /-- Section 2.2 uniform cutoff error on Schwartz tests (exponential `C_f e^{-c' M}` on compact
  tests, extended to all Schwartz tests with error tending to `0` uniformly in `R`). -/
  cutoff_err : ∀ f : Test, ∃ e : ℕ → ℝ,
    Filter.Tendsto e Filter.atTop (nhds 0) ∧
    ∀ R M : ℕ, ‖charFn_R R f - charFn_M R M f‖ ≤ e M
  /-- Fixed-cutoff scaling convergence as `R → ∞` (from zero-field thermal / magnetic limits). -/
  cutoff_R_tendsto : ∀ M : ℕ, ∀ f : Test,
    Filter.Tendsto (fun R => charFn_M R M f) Filter.atTop (nhds (charFn_lim_M M f))
  /-- Vanishing Euclidean-isometry discretization error for characteristic functions as `R → ∞`. -/
  charFn_eucl_err : ∀ g : Eucl, ∀ f : Test,
    Filter.Tendsto (fun R => charFn_R R (act g f) - charFn_R R f) Filter.atTop (nhds 0)
  /-- Nuclear Schwartz continuity-theorem bridge: pointwise convergence of characteristic
  functions yields a limiting distributional law `X : LimitLaw` realizing those limits. -/
  continuity_bridge :
    (∀ f : Test, ∃ L : ℂ, Filter.Tendsto (fun R => charFn_R R f) Filter.atTop (nhds L)) →
    ∃ X : LimitLaw, ∀ f : Test,
      Filter.Tendsto (fun R => charFn_R R f) Filter.atTop (nhds (lawCharFn X f))
  /-- Lattice joint Schwartz moments `E_R[∏_{k=1}^j X_R(f_k)]` and vanishing Euclidean error. -/
  jointMom_R : ℕ → (j : ℕ) → (Fin j → Test) → ℝ
  jointMom_eucl_err : ∀ (g : Eucl) (j : ℕ) (fs : Fin j → Test),
    Filter.Tendsto (fun R => jointMom_R R j (fun i => act g (fs i)) - jointMom_R R j fs)
      Filter.atTop (nhds 0)
  /-- Lattice and limiting variance and centered log-Laplace functional, bounded on the lattice
  by `R`-dependent discrete majorants converging to the continuum bounds (2.1)–(2.2). -/
  var_R : ℕ → Test → ℝ
  var_lim : Test → ℝ
  varMaj_R : ℕ → Test → ℝ
  C_var : ℝ
  C_var_nonneg : 0 ≤ C_var
  var_R_le_maj : ∀ R f, var_R R f ≤ varMaj_R R f
  varMaj_tendsto : ∀ f,
    Filter.Tendsto (fun R => varMaj_R R f) Filter.atTop (nhds (C_var * (l2Norm f) ^ 2))
  var_R_tendsto : ∀ f, Filter.Tendsto (fun R => var_R R f) Filter.atTop (nhds (var_lim f))
  logLaplace_R : ℕ → Test → ℝ
  logLaplace_lim : Test → ℝ
  proxyMaj_R : ℕ → Test → ℝ
  C_proxy : ℝ
  C_proxy_nonneg : 0 ≤ C_proxy
  logLaplace_R_le_maj : ∀ R f, logLaplace_R R f ≤ proxyMaj_R R f
  proxyMaj_tendsto : ∀ f,
    Filter.Tendsto (fun R => proxyMaj_R R f) Filter.atTop (nhds (C_proxy * proxyKernelInt f))
  logLaplace_R_tendsto : ∀ f,
    Filter.Tendsto (fun R => logLaplace_R R f) Filter.atTop (nhds (logLaplace_lim f))
  /-- Uniform-integrability bridge: convergence in law to `X` together with the uniform
  exponential proxy bound (2.1) yields convergence of all joint Schwartz moments to `lawMom X`. -/
  uniform_integrability_moments : ∀ X : LimitLaw,
    (∀ f : Test, Filter.Tendsto (fun R => charFn_R R f) Filter.atTop (nhds (lawCharFn X f))) →
    (∀ f : Test, logLaplace_lim f ≤ C_proxy * proxyKernelInt f) →
    ∀ (j : ℕ) (fs : Fin j → Test),
      Filter.Tendsto (fun R => jointMom_R R j fs) Filter.atTop (nhds (lawMom X j fs))
  /-- Short-distance rescaling `f_b(x) = b^{-3} f(x/b)` on tests: for any limit law `X` matching
  the scaling limit, the rescaled fourth cumulant of `lawMom X` converges to `κ₄_crit ≠ 0`. -/
  shortDistTest : ℕ → Test
  shortDistScale : ℕ → ℝ
  critFourthCumulant : ℝ
  critFourthCumulant_ne_zero : critFourthCumulant ≠ 0
  shortDist_fourthCumulant_tendsto : ∀ X : LimitLaw,
    (∀ f : Test, Filter.Tendsto (fun R => charFn_R R f) Filter.atTop (nhds (lawCharFn X f))) →
    Filter.Tendsto (fun n : ℕ =>
      shortDistScale n *
        (lawMom X 4 (fun _ => shortDistTest n) -
         4 * lawMom X 3 (fun _ => shortDistTest n) * lawMom X 1 (fun _ => shortDistTest n) -
         3 * (lawMom X 2 (fun _ => shortDistTest n)) ^ 2 +
         12 * lawMom X 2 (fun _ => shortDistTest n) * (lawMom X 1 (fun _ => shortDistTest n)) ^ 2 -
         6 * (lawMom X 1 (fun _ => shortDistTest n)) ^ 4))
      Filter.atTop (nhds critFourthCumulant)
  /-- Reflection-positive Hilbert space `ReflSpace` with positive-time support predicate
  `isPosTime` (`t > 0`) and two distinct subfamilies: `isCylinder` (dense bounded Lipschitz
  positive-time cylinders) and `isLinear` (linear positive-time smears entering the completion
  by truncation). -/
  ReflSpace : Type
  isPosTime : ReflSpace → Prop
  centered : ReflSpace → Prop
  isCylinder : ReflSpace → Prop
  isLinear : ReflSpace → Prop
  centeredPart : ReflSpace → ReflSpace
  centered_centeredPart : ∀ v : ReflSpace, centered (centeredPart v)
  /-- Reflection pairing `⟨v, e^{-tH} v⟩` for time shift `t ≥ 0`, with positive-time lattice
  reflection positivity `0 ≤ reflForm_R R v → pair 0 v v` on `isPosTime v`, extended by density
  and positive-semigroup spectral positivity to all vectors and `t ≥ 0` once positive-time
  reflection positivity is established. -/
  pair : ℝ → ReflSpace → ReflSpace → ℝ
  reflForm_R : ℕ → ReflSpace → ℝ
  reflForm_R_nonneg : ∀ R : ℕ, ∀ v : ReflSpace, isPosTime v → 0 ≤ reflForm_R R v
  reflForm_tendsto : ∀ v : ReflSpace, isPosTime v →
    Filter.Tendsto (fun R => reflForm_R R v) Filter.atTop (nhds (pair 0 v v))
  pair_nonneg_of_posTime : (∀ v : ReflSpace, isPosTime v → 0 ≤ pair 0 v v) →
    ∀ t : ℝ, 0 ≤ t → ∀ v : ReflSpace, 0 ≤ pair t v v
  /-- Time-translation invariance of `v` implies time-translation invariance of its centered part. -/
  invariant_centeredPart : ∀ v : ReflSpace,
    (∀ t : ℝ, 0 ≤ t → pair t v v = pair 0 v v) →
    ∀ t : ℝ, 0 ≤ t → pair t (centeredPart v) (centeredPart v) = pair 0 (centeredPart v) (centeredPart v)
  /-- Reflection Cauchy–Schwarz: `⟨v, e^{-tH} v⟩² ≤ ⟨v, v⟩ ⟨v, e^{-2tH} v⟩`. -/
  semigroup_cs : ∀ t : ℝ, 0 ≤ t → ∀ v : ReflSpace,
    (pair t v v) ^ 2 ≤ pair 0 v v * pair (2 * t) v v
  /-- Uniform ordinary second-norm bound on translated norms. -/
  semigroup_uniform_bound : ∀ v : ReflSpace, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ M
  /-- Lattice exponential decay rate `c > 0` for centered linear smears from (2.4). -/
  decayRate : ℝ
  decayRate_pos : 0 < decayRate
  linear_exp_decay : ∀ w : ReflSpace, centered w → isLinear w →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t w w ≤ C * Real.exp (-decayRate * t)
  /-- Lipschitz association majorant domination for the dense cylinder subfamily. -/
  cyl_dominated_by_linear : ∀ v : ReflSpace, centered v → isCylinder v →
    ∃ w : ReflSpace, ∃ C : ℝ, centered w ∧ isLinear w ∧ 0 ≤ C ∧
      ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * pair t w w
  /-- Density extension from the cylinder subfamily to all centered vectors in `ReflSpace`. -/
  decay_on_cyl_to_centered : ∀ r : ℝ,
    (∀ v : ReflSpace, centered v → isCylinder v →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)) →
    ∀ v : ReflSpace, centered v →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → pair t v v ≤ C * Real.exp (-r * t)
  /-- Nonvanishing linear positive-time reflection space with finite upper energy scale `Λ > 0`. -/
  linear_lower_witness : ∃ w : ReflSpace, ∃ c : ℝ, ∃ Λ : ℝ,
    centered w ∧ isLinear w ∧ 0 < c ∧ 0 < Λ ∧
      ∀ t : ℝ, 0 ≤ t → c * Real.exp (-Λ * t) ≤ pair t w w

/-- Fourth cumulant of a limiting law `X : B.LimitLaw` at test `f`, computed directly from `B.lawMom X`. -/
def BulkScalingSystem.fourthCumulantLaw (B : BulkScalingSystem) (X : B.LimitLaw) (f : B.Test) : ℝ :=
  let m1 := B.lawMom X 1 (fun _ => f)
  let m2 := B.lawMom X 2 (fun _ => f)
  let m3 := B.lawMom X 3 (fun _ => f)
  let m4 := B.lawMom X 4 (fun _ => f)
  m4 - 4 * m3 * m1 - 3 * m2 ^ 2 + 12 * m2 * m1 ^ 2 - 6 * m1 ^ 4

/-- First-moment mean `E_X[X(f)] = S₁(f)` of a limiting law `X : B.LimitLaw`. -/
def BulkScalingSystem.meanLaw (B : BulkScalingSystem) (X : B.LimitLaw) (f : B.Test) : ℝ :=
  B.lawMom X 1 (fun _ => f)

/-- Set of common exponential decay rates valid across all vectors satisfying predicate `P`. -/
def BulkScalingSystem.decayRateSet (B : BulkScalingSystem) (P : B.ReflSpace → Prop) : Set ℝ :=
  {r : ℝ | ∀ v : B.ReflSpace, P v → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → B.pair t v v ≤ C * Real.exp (-r * t)}

/-- Lower edge `inf spec(H|_{P})` defined as the supremum of common exponential decay rates on `P`. -/
noncomputable def BulkScalingSystem.spectralLowerEdge (B : BulkScalingSystem)
    (P : B.ReflSpace → Prop) : ℝ :=
  sSup (B.decayRateSet P)

/-! ### Section 3 interface: Uniform comparison with a distant boundary (including infinite exteriors) -/

/-- Explicit interface for Section 3 (Theorem 3.1): uniform constants over all admissible pairs
`(B, U)` with `B ⊂ Q_{bR}(x)` and `dist(U, x) ≥ dR` for real `d`, covering arbitrary (including
infinite) exterior measurable events via finite-box odds monotonicity and monotone-class extension. -/
structure ExteriorComparisonSystem where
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
  P : ℝ → ℝ
  P_nonneg : ∀ s : ℝ, 0 ≤ P s
  P_init : ℝ
  P_init_nonneg : 0 ≤ P_init
  P_base : ∀ s : ℝ, 1 / 2 ≤ s → s < 1 → P s ≤ P_init
  C_smooth : ℝ
  C_smooth_nonneg : 0 ≤ C_smooth
  P_step : ∀ s : ℝ, 1 ≤ s → P s ≤ (1 / 2) * P (s - q) + C_smooth * Real.exp (-m * s)
  ρ : ℝ
  hρ0 : 0 < ρ
  hρ_quarter : ρ < 1 / 4
  hνρ : ν * (1 + 2 * ρ) < m
  Ω : ℕ → Type
  instMS : ∀ R : ℕ, MeasurableSpace (Ω R)
  prob : ∀ R : ℕ, @MeasureTheory.Measure (Ω R) (instMS R)
  isProb : ∀ R : ℕ, @MeasureTheory.IsProbabilityMeasure (Ω R) (instMS R) (prob R)
  Geom : ℕ → ℝ → Type
  EventB : ∀ R d, Geom R d → Set (Set (Ω R))
  FinCylU : ∀ R d, Geom R d → Set (Set (Ω R))
  eventB_measurable : ∀ R d (g : Geom R d), ∀ A ∈ EventB R d g,
    @MeasurableSet (Ω R) (instMS R) A
  finCylU_algebra : ∀ R d (g : Geom R d), IsSetAlgebra (FinCylU R d g)
  finCylU_measurable : ∀ R d (g : Geom R d), ∀ D ∈ FinCylU R d g,
    @MeasurableSet (Ω R) (instMS R) D
  C_shell : ℝ
  C_shell_pos : 0 < C_shell
  M_term : ℝ
  M_term_pos : 0 < M_term
  d_shift : ℕ
  R_step : ℕ → ℝ → ℕ
  finite_cyl_realization : ∀ (s : ℕ), 1 ≤ s → ∀ (α : ℝ), 0 < α →
    C_shell * (s : ℝ) ^ 6 * P (s : ℝ) < α →
    ∀ (R : ℕ) (d : ℝ), R_step s α ≤ R → ((d_shift + 2 * s + 1 : ℕ) : ℝ) ≤ d →
    ∀ (g : Geom R d) (A : Set (Ω R)) (D : Set (Ω R)),
      A ∈ EventB R d g → D ∈ FinCylU R d g →
      0 < (prob R A).toReal → 0 < (prob R D).toReal →
      ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : LE ι) (_ : LE κ)
        (μ : FiniteJointDist ι κ) (botI : ι) (botK topK : κ)
        (Af : Finset ι) (Df : Finset κ),
        (∀ i : ι, botI ≤ i) ∧ (∀ j : κ, botK ≤ j) ∧ (∀ j : κ, j ≤ topK) ∧
        μ.OddsMonotone ∧ Af.Nonempty ∧ Df.Nonempty ∧
        (prob R (A ∩ D)).toReal = μ.jointProb Af Df ∧
        (prob R A).toReal = μ.margA Af ∧
        (prob R D).toReal = μ.margB Df ∧
        ∀ i : ι,
          |Real.log (μ.p i topK / μ.p i botK) - Real.log (μ.p botI topK / μ.p botI botK)| ≤
          M_term * α ^ Nat.floor (((Nat.floor d - d_shift - 2 * s : ℕ) : ℝ) / ((1 + 2 * ρ) * (s : ℝ)))

/-! ### Section 4 interfaces: Cylinder comparison, trace bound, sharp gap, and state count -/

/-- Interface for Lemma 4.2: comparison of both the square cylinder and the fully periodic cube
of width `w` against the bulk expectation for bounded observables lifting to a box of coordinate
spans at most `2w / 3`, via the concentric-cube patch separation bound (4.2). -/
structure CylinderBulkCompareSystem where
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
  R0 : ℕ
  w0 : ℕ
  patch_avg_bound_cyl : ∀ R w : ℕ, R0 ≤ R → w0 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
    |expCyl R w G - expBulk R G| ≤
      C_patch * (w : ℝ) ^ 5 * Real.exp (-ν * (w : ℝ) / 40) * normInf G
  patch_avg_bound_cube : ∀ R w : ℕ, R0 ≤ R → w0 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
    |expCube R w G - expBulk R G| ≤
      C_patch * (w : ℝ) ^ 5 * Real.exp (-ν * (w : ℝ) / 40) * normInf G

/-- Interface for Lemma 4.3: transfer-matrix spectra on rectangular spatial tori `w₁ × w₂` with
additive trace bound at `l_w = ⌈K log w⌉`, gated by the full smallness condition
`C_mix * w⁴ * exp(-(m/2) l_w / 8) ≤ 1/2`. -/
structure CylinderTraceSystem where
  m : ℝ
  hm : 0 < m
  dim : ℕ → ℕ → ℕ → ℕ
  dim_pos : ∀ R w1 w2, 0 < dim R w1 w2
  spec : ∀ R w1 w2, TransferSpectrum (dim R w1 w2) (dim_pos R w1 w2)
  C_mix : ℝ
  C_mix_pos : 0 < C_mix
  w_thresh : ℕ → ℕ
  R_thresh : ℕ → ℕ
  trace_at_lw_bound : ∀ K : ℕ, 1 ≤ K →
    ∀ w R w1 w2 : ℕ, w_thresh K ≤ w → R_thresh K ≤ R →
    let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
    lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
    C_mix * (w : ℝ) ^ 4 * Real.exp (-(m / 2) * (lw : ℝ) / 8) ≤ 1 / 2 →
    (spec R w1 w2).traceAt (lw : ℝ) - 1 ≤
      C_mix * (w : ℝ) ^ 4 * Real.exp (-(m / 2) * (lw : ℝ) / 8)

/-- Interface for Lemma 4.4: sharp spectral gap on the square spatial torus of width `w`. -/
structure CylinderGapSystem where
  m : ℝ
  hm : 0 < m
  dim : ℕ → ℕ → ℕ
  dim_pos : ∀ R w, 0 < dim R w
  spec : ∀ R w, TransferSpectrum (dim R w) (dim_pos R w)
  firstGap : ℕ → ℕ → ℝ
  firstGap_le : ∀ R w (i : Fin (dim R w)), i ≠ ⟨0, dim_pos R w⟩ → firstGap R w ≤ (spec R w).E i
  eigen_cov_bound : ∀ ν : ℝ, 0 < ν → ν < m →
    ∃ C_ν : ℝ, ∃ R_ν w_ν : ℕ, 0 < C_ν ∧
      ∀ R w : ℕ, R_ν ≤ R → w_ν ≤ w →
        ∃ E_abs : ℝ, 0 < E_abs ∧
          Real.exp (-(firstGap R w) * ((w / 4 : ℕ) : ℝ)) * E_abs ≤
            C_ν * (w : ℝ) ^ 2 * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) * E_abs

/-- Interface for Theorem 4.1: combines a `CylinderTraceSystem` (for Lemma 4.3), the monotone-
eigenfunction covariance bound on its square tori (yielding a `CylinderGapSystem` for Lemma 4.4
on the exact same `traceSys.spec R w w`), and 3D permutation symmetry of the fully periodic
partition function `Z(w₁, w₂, t) = λ(w₁, w₂)^{Rt} R_{w₁, w₂}(t)`. -/
structure TorusCountSystem where
  traceSys : CylinderTraceSystem
  perron : ℕ → ℕ → ℕ → ℝ
  perron_pos : ∀ R w1 w2, 0 < perron R w1 w2
  Z_symm_12 : ∀ R w1 w2 t : ℕ, 1 ≤ t →
    (perron R w1 w2) ^ (R * t) * (traceSys.spec R w1 w2).traceAt (t : ℝ) =
    (perron R w2 w1) ^ (R * t) * (traceSys.spec R w2 w1).traceAt (t : ℝ)
  Z_symm_13 : ∀ R w1 w2 t : ℕ, 1 ≤ w1 → 1 ≤ t →
    (perron R w1 w2) ^ (R * t) * (traceSys.spec R w1 w2).traceAt (t : ℝ) =
    (perron R t w2) ^ (R * w1) * (traceSys.spec R t w2).traceAt (w1 : ℝ)
  firstGap : ℕ → ℕ → ℝ
  firstGap_le : ∀ R w (i : Fin (traceSys.dim R w w)),
    i ≠ ⟨0, traceSys.dim_pos R w w⟩ → firstGap R w ≤ (traceSys.spec R w w).E i
  eigen_cov_bound : ∀ ν : ℝ, 0 < ν → ν < traceSys.m →
    ∃ C_ν : ℝ, ∃ R_ν w_ν : ℕ, 0 < C_ν ∧
      ∀ R w : ℕ, R_ν ≤ R → w_ν ≤ w →
        ∃ E_abs : ℝ, 0 < E_abs ∧
          Real.exp (-(firstGap R w) * ((w / 4 : ℕ) : ℝ)) * E_abs ≤
            C_ν * (w : ℝ) ^ 2 * Real.exp (-ν * (((w / 4 : ℕ) : ℝ) - 1)) * E_abs

/-- The induced `CylinderGapSystem` on the square spatial tori of a `TorusCountSystem`. -/
def TorusCountSystem.toGapSystem (T : TorusCountSystem) : CylinderGapSystem where
  m := T.traceSys.m
  hm := T.traceSys.hm
  dim := fun R w => T.traceSys.dim R w w
  dim_pos := fun R w => T.traceSys.dim_pos R w w
  spec := fun R w => T.traceSys.spec R w w
  firstGap := T.firstGap
  firstGap_le := T.firstGap_le
  eigen_cov_bound := T.eigen_cov_bound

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

/-- Interface for Proposition 5.2 (public Proposition 5.3): links `massSpec` and `multiplicity`
to BOTH `TorusCountSystem` (Theorem 4.1) AND `SpectralFiberSystem` (Lemma 5.1), with the cylinder
approximation step explicitly consuming the flat-packet energy and Gram data produced by Lemma 5.1. -/
structure AllShellsSystem where
  torus : TorusCountSystem
  massSpec : Set ℝ
  multiplicity : ℝ → ℕ∞
  massSpec_ge_m : ∀ lam ∈ massSpec, torus.traceSys.m ≤ lam
  m_is_lower_edge : ∀ ε : ℝ, 0 < ε → ∃ lam ∈ massSpec, lam < torus.traceSys.m + ε
  fiber : ∀ (b : ℝ), torus.traceSys.m ≤ b → b < 2 * torus.traceSys.m → SpectralFiberSystem
  fiber_m : ∀ b h1 h2, (fiber b h1 h2).m = torus.traceSys.m
  fiber_b : ∀ b h1 h2, (fiber b h1 h2).b = b
  fiber_spec : ∀ b h1 h2, (fiber b h1 h2).massSpec = massSpec
  fiber_mult : ∀ b h1 h2, (fiber b h1 h2).multiplicity = multiplicity
  sampling_rank_lower : ∀ (b : ℝ) (h1 : torus.traceSys.m ≤ b) (h2 : b < 2 * torus.traceSys.m),
    ∀ (y0 y a t ε : ℝ), b < y0 → y0 < y → y < 2 * torus.traceSys.m → 0 < a →
      b ^ 2 + 2 * a ^ 2 < y0 ^ 2 → 0 < t → 0 < ε →
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (e : Fin n → (fiber b h1 h2).Fiber),
        (∀ lam p1 p2 : ℝ, torus.traceSys.m ≤ lam → lam ≤ b → |p1| ≤ a → |p2| ≤ a →
          Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0) →
        (∀ i j : Fin n, ∀ k1 k2 l1 l2 : ℤ,
          ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
            (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
              star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
                spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) *
            (fiber b h1 h2).innerK (e i) (e j) =
          if (i = j ∧ k1 = l1 ∧ k2 = l2) then 1 else 0) →
        ∃ w_s : ℕ, ∀ j : ℕ, w_s ≤ 2 ^ j →
          ∃ R_s : ℕ, ∀ R : ℕ, R_s ≤ R →
            let α := Real.exp (-t * y0)
            let β := Real.exp (-t * y)
            let η := (2 + ε) * ε
            let Nw : ℕ := n * (Nat.floor (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi))) ^ 2
            (Nw : ℝ) * (α - β - (2 + β) * η - (α - β) / 4) ≤
              ((torus.traceSys.spec R (2 ^ j) (2 ^ j)).eigCount y : ℝ)

/-- Interface for Proposition 5.3 (public Proposition 5.4): Cook-limit construction of incoming
(`t → -∞`) and outgoing (`t → +∞`) Poincaré-intertwining linear isometries `FockSpace →ₗᵢ[ℂ] PhysSpace`
from a dense velocity-separated packet subspace, continuous extension of vacuum + one-particle
sector agreement to the full sector `VacOneSpace`, and absolutely continuous two-particle
pushforward mass measure (`≪ volume`, from which atomlessness is proved). -/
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
  natFull : FockSpace →L[ℂ] PhysSpace
  Poincare : Type
  U_dense : Poincare → DenseSub → DenseSub
  U_fock_act : Poincare → (FockSpace →L[ℂ] FockSpace)
  U_phys_act : Poincare → (PhysSpace →L[ℂ] PhysSpace)
  embed_U : ∀ g ψ, embed (U_dense g ψ) = U_fock_act g (embed ψ)
  cook : ℝ → (DenseSub →ₗ[ℂ] PhysSpace)
  cook_cauchy_neg : ∀ ψ : DenseSub,
    Cauchy (Filter.map (fun t : ℝ => cook t ψ) Filter.atBot)
  cook_cauchy_pos : ∀ ψ : DenseSub,
    Cauchy (Filter.map (fun t : ℝ => cook t ψ) Filter.atTop)
  cook_norm_neg : ∀ ψ : DenseSub,
    Filter.Tendsto (fun t : ℝ => ‖cook t ψ‖) Filter.atBot (nhds ‖embed ψ‖)
  cook_norm_pos : ∀ ψ : DenseSub,
    Filter.Tendsto (fun t : ℝ => ‖cook t ψ‖) Filter.atTop (nhds ‖embed ψ‖)
  IsVacOrOneDense : DenseSub → Prop
  cook_nat_vac_one : ∀ t : ℝ, ∀ ψ : DenseSub, IsVacOrOneDense ψ → cook t ψ = natFull (embed ψ)
  vacOne_in_closure : VacOneSpace ⊆ closure (embed '' {ψ : DenseSub | IsVacOrOneDense ψ})
  cook_intertwine_neg : ∀ g : Poincare, ∀ ψ : DenseSub,
    Filter.Tendsto (fun t : ℝ => U_phys_act g (cook t ψ) - cook t (U_dense g ψ))
      Filter.atBot (nhds 0)
  cook_intertwine_pos : ∀ g : Poincare, ∀ ψ : DenseSub,
    Filter.Tendsto (fun t : ℝ => U_phys_act g (cook t ψ) - cook t (U_dense g ψ))
      Filter.atTop (nhds 0)
  /-- Two-particle product momentum spectral measure `μ₂` on `ℝ² × ℝ²` whose pushforward mass
  measure is absolutely continuous with respect to Lebesgue measure `volume` on `ℝ` (from
  absolute continuity of shell measures and rank-3 sum map away from equal velocities), and gives
  positive measure to every nonempty open set containing a distinct-velocity pair. -/
  twoParticleMomMeasure : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ))
  twoParticleMom_pos_open : ∀ V : Set ((ℝ × ℝ) × (ℝ × ℝ)),
    IsOpen V → (∃ q ∈ V, q.1 ≠ q.2) → 0 < twoParticleMomMeasure V
  twoParticleMass_ac :
    MeasureTheory.Measure.AbsolutelyContinuous
      (MeasureTheory.Measure.map (twoParticleInvMass m) twoParticleMomMeasure)
      MeasureTheory.volume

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

/-- Structured record for a reconstructed local scalar Wightman theory on the Euclidean
reflection space `ReflSpace`, carrying complex Wightman distributions `WightmanMom`. -/
structure ReconstructedWightmanData (Test ReflSpace : Type) where
  WightmanMom : (j : ℕ) → (Fin j → Test) → ℂ
  stateVector : Test → ReflSpace

/-- Complete interface assembling the Section 2–5 components for Theorem 1.1(a)–(e), preserving
all source attributions and paper scope limits. -/
structure MainTheoremSystem (DenseSub FockSpace PhysSpace : Type)
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace] where
  bulk : BulkScalingSystem
  shells : AllShellsSystem
  scattering : HaagRuelleSystem DenseSub FockSpace PhysSpace
  /-- Common physical mass gap `m` across bulk, spectral, and scattering modules. -/
  h_gap_shells : shells.torus.traceSys.m = bulk.spectralLowerEdge bulk.centered
  h_gap_scat : scattering.m = bulk.spectralLowerEdge bulk.centered
  /-- Section 5.1 Hölder bound and permutation symmetry on the moments `bulk.lawMom X` of any
  limiting law `X` realizing the scaling limit of `bulk`. -/
  schwartzSemi : bulk.Test → ℝ
  schwartzSemi_nonneg : ∀ f, 0 ≤ schwartzSemi f
  C_holder : ℝ
  C_holder_pos : 0 < C_holder
  schwinger_holder_bound : ∀ X : bulk.LimitLaw,
    (∀ f : bulk.Test, Filter.Tendsto (fun R => bulk.charFn_R R f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
    ∀ (j : ℕ) (fs : Fin j → bulk.Test),
      |bulk.lawMom X j fs| ≤
        (C_holder * Real.sqrt ((j : ℝ) + 1)) ^ j * ∏ i : Fin j, schwartzSemi (fs i)
  schwinger_perm_symm : ∀ X : bulk.LimitLaw,
    (∀ f : bulk.Test, Filter.Tendsto (fun R => bulk.charFn_R R f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
    ∀ (j : ℕ) (σ : Equiv.Perm (Fin j)) (fs : Fin j → bulk.Test),
      bulk.lawMom X j (fs ∘ σ) = bulk.lawMom X j fs
  /-- Relation specifying that `W` is the local scalar Wightman theory reconstructed via
  Osterwalder–Schrader (`OSII` Sec. IV.1 & Thm `E'' → R'`, `Jaffe` Thm VII.1 & Cor VII.2) from
  the Euclidean Schwinger field `X` on the ordered reflection space `bulk.ReflSpace`. -/
  IsOSReconstructionOf :
    ReconstructedWightmanData bulk.Test bulk.ReflSpace → bulk.LimitLaw → Prop
  /-- External predicate expressing that the reconstructed Wightman field `W` satisfies the
  Gaussian (Wick) moment identities on ordered tests. -/
  IsGaussianWightman : ReconstructedWightmanData bulk.Test bulk.ReflSpace → Prop
  /-- OS reconstruction existence for the actual scaling limit law `X` (requiring characteristic
  convergence of `bulk.charFn_R` to `bulk.lawCharFn X`) from linear growth, permutation symmetry,
  Euclidean invariance, positive-time reflection positivity, and exponential clustering on `Ω^⊥`. -/
  os_reconstruction : ∀ X : bulk.LimitLaw,
    (∀ f : bulk.Test, Filter.Tendsto (fun R => bulk.charFn_R R f) Filter.atTop (nhds (bulk.lawCharFn X f))) →
    (∃ C1 : ℝ, 0 < C1 ∧ ∀ (j : ℕ) (fs : Fin j → bulk.Test),
      |bulk.lawMom X j fs| ≤
        C1 ^ j * Real.sqrt (Nat.factorial j : ℝ) * ∏ i : Fin j, schwartzSemi (fs i)) →
    (∀ (j : ℕ) (σ : Equiv.Perm (Fin j)) (fs : Fin j → bulk.Test),
      bulk.lawMom X j (fs ∘ σ) = bulk.lawMom X j fs) →
    (∀ (g : bulk.Eucl) (j : ℕ) (fs : Fin j → bulk.Test),
      bulk.lawMom X j (fun i => bulk.act g (fs i)) = bulk.lawMom X j fs) →
    (∀ v : bulk.ReflSpace, bulk.isPosTime v → 0 ≤ bulk.pair 0 v v) →
    (∀ v : bulk.ReflSpace, bulk.centered v →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → bulk.pair t v v ≤ C * Real.exp (-bulk.decayRate * t)) →
    ∃ W : ReconstructedWightmanData bulk.Test bulk.ReflSpace, IsOSReconstructionOf W X
  /-- Section 5.1 Gaussian-transfer implication (via ordered-time continuation and coincident-time
  slab removal): if the reconstructed Wightman theory `W` of `X` satisfies the Gaussian (Wick)
  moment identities, then every Euclidean fourth cumulant of `X` vanishes identically. -/
  gaussian_transfer : ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test bulk.ReflSpace),
    IsOSReconstructionOf W X → IsGaussianWightman W → ∀ f : bulk.Test, bulk.fourthCumulantLaw X f = 0
  /-- Connected Euclidean spin covariance `C_X(r)` at radius `r > 0`, represented via (5.3) by a
  nonnegative tempered spin spectral mass measure `σ` supported on `shells.massSpec`, finite on
  `{m}`, and Yukawa-integrable at `r = 1`. -/
  spinCov : ℝ → ℝ
  spinMeasure : MeasureTheory.Measure ℝ
  spinCov_eq_kl : ∀ r : ℝ, 0 < r →
    spinCov r = kallenLehmannCov spinMeasure shells.torus.traceSys.m r
  spinMeasure_supported : ∀ U : Set ℝ, MeasurableSet U → Disjoint U shells.massSpec →
    spinMeasure U = 0
  spinMeasure_atom_ne_top : spinMeasure {shells.torus.traceSys.m} ≠ ⊤
  spinMeasure_integrable_one :
    MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici shells.torus.traceSys.m) spinMeasure
  /-- Absence of an atom at `m` together with a spectral gap `(m, m + 2ε)` forces centered linear
  positive-time smears to decay at rate `m + ε`, contradicting that `m` is the linear lower edge. -/
  no_atom_implies_faster_decay : ∀ ε : ℝ, 0 < ε →
    (spinMeasure {shells.torus.traceSys.m}).toReal = 0 →
    spinMeasure (Set.Ioo shells.torus.traceSys.m (shells.torus.traceSys.m + 2 * ε)) = 0 →
    shells.torus.traceSys.m + ε ∈ bulk.decayRateSet (fun v => bulk.centered v ∧ bulk.isLinear v)

end IsingStableParticles
