-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.FiniteIsing
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith

/-!
# Section 2: uniqueness of the bulk law on `ℤ³` (`P171–178`)

One standalone two-clause theorem, with no new `Defs`.
1. **Ordered coupling bound.** If `p ≤_st q` on `{-1, +1}^Λ` through an ordered coupling, then each
 spin mean increases, and every observable `f` with `|f| ≤ M_f` changes its mean by at most `M_f`
 times the total increase of the spin means over `Λ`. Taking `f` to be the indicator of one
 configuration bounds the change of every cylinder probability.
2. **Uniqueness.** Two probability measures `μ₁`, `μ₂` on `{-1, +1}^(ℤ³)` are sandwiched between the
 same finite-volume `-` and `+` marginals. The spin gap between the two extreme marginals is at
 most twice the zero-field critical `+` magnetization (`[DSS, Theorem 1.1]` and ferromagnetic
 monotonicity), which vanishes in infinite volume (`[ADS, Corollary 1.5 and Proposition B.1]`).
 Clause 1 then gives equality on every finite set.

The ordered couplings, the influence comparison and the vanishing magnetization enter Clause 2 as
hypotheses. No field appears in them, so they may come from any inhomogeneous field.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Ordered couplings on a finite set -/

/-- The change of a mean between the two marginals of `γ` is the `γ`-mean of the increment. -/
private theorem coupling_mean_sub {V : Type*} [Fintype V] [DecidableEq V]
    {p q : SpinConfig V → ℝ} {γ : SpinConfig V → SpinConfig V → ℝ}
    (hp : ∀ σ, ∑ τ, γ σ τ = p σ) (hq : ∀ τ, ∑ σ, γ σ τ = q τ) (g : SpinConfig V → ℝ) :
    ∑ τ, q τ * g τ - ∑ σ, p σ * g σ = ∑ σ, ∑ τ, γ σ τ * (g τ - g σ) := by
  simp_rw [← hp, ← hq, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

private theorem spinVal_mono {a b : Bool} (hab : a ≤ b) : spinVal a ≤ spinVal b := by
  revert hab
  cases a <;> cases b <;> simp [spinVal]

private theorem spinVal_gap_eq_two {a b : Bool} (hab : a ≤ b) (hne : a ≠ b) :
    spinVal b - spinVal a = 2 := by
  revert hab hne
  cases a <;> cases b <;> simp [spinVal]
  norm_num

/-- For ordered configurations, the increment of `f` is at most `M_f` times the total spin
increment: one strict increase already contributes `2`. -/
private theorem abs_increment_le_spin_increment {V : Type*} [Fintype V]
    {f : SpinConfig V → ℝ} {M_f : ℝ} (hM : 0 ≤ M_f) (hf : ∀ σ, |f σ| ≤ M_f)
    {σ τ : SpinConfig V} (hle : ∀ v, σ v ≤ τ v) :
    |f τ - f σ| ≤ M_f * ∑ v, (spinVal (τ v) - spinVal (σ v)) := by
  have hterm : ∀ v ∈ Finset.univ, 0 ≤ spinVal (τ v) - spinVal (σ v) :=
    fun v _ => sub_nonneg.mpr (spinVal_mono (hle v))
  by_cases heq : σ = τ
  · subst heq
    simp
  · obtain ⟨site, hsite⟩ := Function.ne_iff.mp heq
    have htwo : 2 ≤ ∑ v, (spinVal (τ v) - spinVal (σ v)) :=
      (spinVal_gap_eq_two (hle site) hsite).ge.trans
        (Finset.single_le_sum hterm (Finset.mem_univ site))
    calc |f τ - f σ| ≤ |f τ| + |f σ| := abs_sub _ _
      _ ≤ M_f * 2 := by linarith [hf τ, hf σ]
      _ ≤ M_f * ∑ v, (spinVal (τ v) - spinVal (σ v)) := mul_le_mul_of_nonneg_left htwo hM

/-- Under an ordered coupling every spin mean increases. -/
private theorem spin_gap_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {p q : SpinConfig V → ℝ} {γ : SpinConfig V → SpinConfig V → ℝ} (hγ : ∀ σ τ, 0 ≤ γ σ τ)
    (hp : ∀ σ, ∑ τ, γ σ τ = p σ) (hq : ∀ τ, ∑ σ, γ σ τ = q τ)
    (hle : ∀ σ τ, γ σ τ ≠ 0 → ∀ v, σ v ≤ τ v) (v : V) :
    0 ≤ ∑ τ, q τ * spinVal (τ v) - ∑ σ, p σ * spinVal (σ v) := by
  rw [coupling_mean_sub hp hq (fun σ => spinVal (σ v))]
  refine Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun τ _ => ?_
  by_cases hzero : γ σ τ = 0
  · simp [hzero]
  · exact mul_nonneg (hγ σ τ) (sub_nonneg.mpr (spinVal_mono (hle σ τ hzero v)))

/-- Clause 1 for a general observable. -/
private theorem abs_mean_sub_le_spin_gap {V : Type*} [Fintype V] [DecidableEq V]
    {p q : SpinConfig V → ℝ} {γ : SpinConfig V → SpinConfig V → ℝ} (hγ : ∀ σ τ, 0 ≤ γ σ τ)
    (hp : ∀ σ, ∑ τ, γ σ τ = p σ) (hq : ∀ τ, ∑ σ, γ σ τ = q τ)
    (hle : ∀ σ τ, γ σ τ ≠ 0 → ∀ v, σ v ≤ τ v)
    {f : SpinConfig V → ℝ} {M_f : ℝ} (hM : 0 ≤ M_f) (hf : ∀ σ, |f σ| ≤ M_f) :
    |∑ τ, q τ * f τ - ∑ σ, p σ * f σ| ≤
      M_f * ∑ v, (∑ τ, q τ * spinVal (τ v) - ∑ σ, p σ * spinVal (σ v)) := by
  have hgap : ∑ v, (∑ τ, q τ * spinVal (τ v) - ∑ σ, p σ * spinVal (σ v)) =
      ∑ σ, ∑ τ, γ σ τ * ∑ v, (spinVal (τ v) - spinVal (σ v)) := by
    simp_rw [Finset.sum_sub_distrib, ← coupling_mean_sub hp hq (fun σ => ∑ v, spinVal (σ v)),
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_comm
  rw [coupling_mean_sub hp hq f, hgap, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
  rw [abs_mul, abs_of_nonneg (hγ σ τ), mul_left_comm]
  by_cases hzero : γ σ τ = 0
  · simp [hzero]
  · exact mul_le_mul_of_nonneg_left
      (abs_increment_le_spin_increment hM hf (hle σ τ hzero)) (hγ σ τ)

/-- Clause 1 for one configuration. -/
private theorem abs_prob_sub_le_spin_gap {V : Type*} [Fintype V] [DecidableEq V]
    {p q : SpinConfig V → ℝ} {γ : SpinConfig V → SpinConfig V → ℝ} (hγ : ∀ σ τ, 0 ≤ γ σ τ)
    (hp : ∀ σ, ∑ τ, γ σ τ = p σ) (hq : ∀ τ, ∑ σ, γ σ τ = q τ)
    (hle : ∀ σ τ, γ σ τ ≠ 0 → ∀ v, σ v ≤ τ v) (α : SpinConfig V) :
    |q α - p α| ≤ ∑ v, (∑ τ, q τ * spinVal (τ v) - ∑ σ, p σ * spinVal (σ v)) := by
  have hf : ∀ σ : SpinConfig V, |if σ = α then (1 : ℝ) else 0| ≤ 1 := by
    intro σ
    split_ifs <;> simp
  simpa using abs_mean_sub_le_spin_gap hγ hp hq hle zero_le_one hf

/-! ### From finite-set marginals to measures -/

/-- Measures with the same cylinder probabilities on `Λ` have the same law on `Λ`. -/
private theorem map_restrict_eq_of_cylinders {ι : Type*} {μ₁ μ₂ : MeasureTheory.Measure (ι → Bool)}
    [MeasureTheory.IsProbabilityMeasure μ₁] [MeasureTheory.IsProbabilityMeasure μ₂] (Λ : Finset ι)
    (hcyl : ∀ α : SpinConfig ↥Λ, (μ₁ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal =
      (μ₂ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal) :
    μ₁.map Λ.restrict = μ₂.map Λ.restrict := by
  refine MeasureTheory.Measure.ext_of_singleton fun α => ?_
  have hset : (Λ.restrict (π := fun _ : ι => Bool)) ⁻¹' {α} = {σ | ∀ v : ↥Λ, σ v.1 = α v} :=
    Set.ext fun _ => funext_iff
  have hmeas : Measurable (Λ.restrict (π := fun _ : ι => Bool)) := Finset.measurable_restrict Λ
  rw [MeasureTheory.Measure.map_apply hmeas (measurableSet_singleton α),
    MeasureTheory.Measure.map_apply hmeas (measurableSet_singleton α), hset]
  exact (ENNReal.toReal_eq_toReal_iff' (MeasureTheory.measure_ne_top _ _)
    (MeasureTheory.measure_ne_top _ _)).mp (hcyl α)

/-- Equal laws on `Λ` give equal probabilities to every event that depends only on `Λ`. -/
private theorem measure_event_eq_of_map_restrict {ι : Type*}
    {μ₁ μ₂ : MeasureTheory.Measure (ι → Bool)} {Λ : Finset ι}
    (hmap : μ₁.map Λ.restrict = μ₂.map Λ.restrict) (Af : Finset (SpinConfig ↥Λ)) :
    μ₁ {σ | (fun v : ↥Λ => σ v.1) ∈ Af} = μ₂ {σ | (fun v : ↥Λ => σ v.1) ∈ Af} := by
  have hmeas : Measurable (Λ.restrict (π := fun _ : ι => Bool)) := Finset.measurable_restrict Λ
  have happly := congrArg (fun ν => ν (Af : Set (SpinConfig ↥Λ))) hmap
  simp only [MeasureTheory.Measure.map_apply hmeas Af.measurableSet] at happly
  exact happly

/-! ### The theorem -/

/-- **Uniqueness of the bulk law (`P171–178`).** `OrderedCoupling Λ p q` says that `p ≤_st q` through
a coupling carried by pairs `σ ≤ τ`, and `marginal μ Λ` lists the cylinder probabilities of `μ` on
`Λ`. The families `p_minus L`, `p_plus L` and `m_crit_plus L` are indexed by the box radius `L`, and
`r` is the exhausting sequence of radii.

In Clause 1 the bounds use only the coupling; the probability hypotheses are automatic from it once
one marginal has sum one. In Clause 2 the lower bound `0 ≤ …` in (b) is likewise automatic, by the
first part of Clause 1. Ordered couplings (a), the influence comparison (b) and the vanishing
critical magnetization (c) are the cited inputs. -/
theorem sec2_gibbs_uniqueness_from_dss_ads_and_ordered_coupling_proof :
    let OrderedCoupling : (Λ : Finset (ℤ × ℤ × ℤ)) →
        (SpinConfig ↥Λ → ℝ) → (SpinConfig ↥Λ → ℝ) → Prop :=
      fun Λ p q => ∃ γ : SpinConfig ↥Λ → SpinConfig ↥Λ → ℝ,
        (∀ σ τ, 0 ≤ γ σ τ) ∧ (∀ σ, ∑ τ, γ σ τ = p σ) ∧ (∀ τ, ∑ σ, γ σ τ = q τ) ∧
        (∀ σ τ, γ σ τ ≠ 0 → ∀ v : ↥Λ, σ v ≤ τ v)
    let marginal : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi →
        (Λ : Finset (ℤ × ℤ × ℤ)) → SpinConfig ↥Λ → ℝ :=
      fun μ Λ α => (μ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal
    -- Clause 1: ordered couplings control every observable by the spin gaps
    (∀ (Λ : Finset (ℤ × ℤ × ℤ)) (p_minus p_plus : SpinConfig ↥Λ → ℝ),
       (∀ σ, 0 ≤ p_minus σ) → ∑ σ, p_minus σ = 1 →
       (∀ τ, 0 ≤ p_plus τ) → ∑ τ, p_plus τ = 1 →
       OrderedCoupling Λ p_minus p_plus →
       (∀ v : ↥Λ,
          0 ≤ ∑ τ, p_plus τ * spinVal (τ v) - ∑ σ, p_minus σ * spinVal (σ v)) ∧
       (∀ (f : SpinConfig ↥Λ → ℝ) (M_f : ℝ), 0 ≤ M_f → (∀ σ, |f σ| ≤ M_f) →
          |∑ τ, p_plus τ * f τ - ∑ σ, p_minus σ * f σ| ≤
            M_f * ∑ v : ↥Λ,
              (∑ τ, p_plus τ * spinVal (τ v) - ∑ σ, p_minus σ * spinVal (σ v))) ∧
       (∀ α : SpinConfig ↥Λ,
          |p_plus α - p_minus α| ≤
            ∑ v : ↥Λ, (∑ τ, p_plus τ * spinVal (τ v) - ∑ σ, p_minus σ * spinVal (σ v)))) ∧
    -- Clause 2: sandwiching between the extreme boundary conditions gives uniqueness
    (∀ (μ₁ μ₂ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi),
       MeasureTheory.IsProbabilityMeasure μ₁ → MeasureTheory.IsProbabilityMeasure μ₂ →
       ∀ (r : ℕ → ℕ) (p_minus p_plus : ℕ → (Λ : Finset (ℤ × ℤ × ℤ)) → SpinConfig ↥Λ → ℝ)
         (m_crit_plus : ℕ → (ℤ × ℤ × ℤ) → ℝ),
       Filter.Tendsto r Filter.atTop Filter.atTop →
       (∀ Λ : Finset (ℤ × ℤ × ℤ), ∃ n0 : ℕ, ∀ n ≥ n0,
          ((∀ σ, 0 ≤ p_minus (r n) Λ σ) ∧ ∑ σ, p_minus (r n) Λ σ = 1) ∧
          ((∀ τ, 0 ≤ p_plus (r n) Λ τ) ∧ ∑ τ, p_plus (r n) Λ τ = 1) ∧
          -- (a) ordered couplings with the two extreme boundary conditions
          (OrderedCoupling Λ (p_minus (r n) Λ) (marginal μ₁ Λ) ∧
            OrderedCoupling Λ (marginal μ₁ Λ) (p_plus (r n) Λ)) ∧
          (OrderedCoupling Λ (p_minus (r n) Λ) (marginal μ₂ Λ) ∧
            OrderedCoupling Λ (marginal μ₂ Λ) (p_plus (r n) Λ)) ∧
          -- (b) comparison of boundary influences with the zero-field critical magnetization
          (∀ v : ↥Λ,
            0 ≤ ∑ τ, p_plus (r n) Λ τ * spinVal (τ v) -
                  ∑ σ, p_minus (r n) Λ σ * spinVal (σ v) ∧
            ∑ τ, p_plus (r n) Λ τ * spinVal (τ v) -
                  ∑ σ, p_minus (r n) Λ σ * spinVal (σ v) ≤ 2 * m_crit_plus (r n) v.1)) →
       -- (c) vanishing critical plus magnetization
       (∀ v : ℤ × ℤ × ℤ, Filter.Tendsto (fun L => m_crit_plus L v) Filter.atTop (nhds 0)) →
       (∀ (Λ : Finset (ℤ × ℤ × ℤ)) (α : SpinConfig ↥Λ),
          (μ₁ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal =
            (μ₂ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal) ∧
       (∀ (Λ : Finset (ℤ × ℤ × ℤ)) (Af : Finset (SpinConfig ↥Λ)),
          (μ₁ {σ | (fun v : ↥Λ => σ v.1) ∈ Af}).toReal =
            (μ₂ {σ | (fun v : ↥Λ => σ v.1) ∈ Af}).toReal ∧
          μ₁ {σ | (fun v : ↥Λ => σ v.1) ∈ Af} = μ₂ {σ | (fun v : ↥Λ => σ v.1) ∈ Af}) ∧
       (∀ (Λ : Finset (ℤ × ℤ × ℤ)) (α : SpinConfig ↥Λ),
          Filter.Tendsto (fun n => p_minus (r n) Λ α) Filter.atTop
            (nhds (μ₁ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal) ∧
          Filter.Tendsto (fun n => p_plus (r n) Λ α) Filter.atTop
            (nhds (μ₁ {σ | ∀ v : ↥Λ, σ v.1 = α v}).toReal)) ∧
       μ₁ = μ₂) := by
  intro OrderedCoupling marginal
  refine ⟨?_, ?_⟩
  · rintro Λ p_minus p_plus - - - - ⟨γ, hγ, hp, hq, hle⟩
    exact ⟨spin_gap_nonneg hγ hp hq hle,
      fun f M_f hM hf => abs_mean_sub_le_spin_gap hγ hp hq hle hM hf,
      abs_prob_sub_le_spin_gap hγ hp hq hle⟩
  · intro μ₁ μ₂ hμ₁ hμ₂ r p_minus p_plus m_crit_plus hr hsand hmag
    -- the total spin gap over `Λ` is at most this null sequence
    have hnull : ∀ Λ : Finset (ℤ × ℤ × ℤ),
        Filter.Tendsto (fun n => ∑ v : ↥Λ, 2 * m_crit_plus (r n) v.1) Filter.atTop (nhds 0) := by
      intro Λ
      simpa using tendsto_finsetSum (Finset.univ : Finset ↥Λ)
        fun v _ => ((hmag v.1).comp hr).const_mul 2
    -- any law sandwiched between the extreme marginals is the limit of both
    have hsqueeze : ∀ (Λ : Finset (ℤ × ℤ × ℤ)) (law : SpinConfig ↥Λ → ℝ),
        (∃ n0 : ℕ, ∀ n ≥ n0, OrderedCoupling Λ (p_minus (r n) Λ) law ∧
          OrderedCoupling Λ law (p_plus (r n) Λ)) → ∀ α : SpinConfig ↥Λ,
        Filter.Tendsto (fun n => p_minus (r n) Λ α) Filter.atTop (nhds (law α)) ∧
        Filter.Tendsto (fun n => p_plus (r n) Λ α) Filter.atTop (nhds (law α)) := by
      rintro Λ law ⟨n1, hcoup⟩ α
      obtain ⟨n0, hn0⟩ := hsand Λ
      have hbound : ∀ᶠ n in Filter.atTop,
          |p_minus (r n) Λ α - law α| ≤ ∑ v : ↥Λ, 2 * m_crit_plus (r n) v.1 ∧
          |p_plus (r n) Λ α - law α| ≤ ∑ v : ↥Λ, 2 * m_crit_plus (r n) v.1 := by
        filter_upwards [Filter.eventually_ge_atTop (max n0 n1)] with n hn
        obtain ⟨-, -, -, -, hinf⟩ := hn0 n (le_of_max_le_left hn)
        obtain ⟨⟨γ, hγ, hp, hq, hle⟩, ⟨γ', hγ', hp', hq', hle'⟩⟩ :=
          hcoup n (le_of_max_le_right hn)
        constructor
        · rw [abs_sub_comm]
          refine (abs_prob_sub_le_spin_gap hγ hp hq hle α).trans (Finset.sum_le_sum fun v _ => ?_)
          linarith [spin_gap_nonneg hγ' hp' hq' hle' v, (hinf v).2]
        · refine (abs_prob_sub_le_spin_gap hγ' hp' hq' hle' α).trans
            (Finset.sum_le_sum fun v _ => ?_)
          linarith [spin_gap_nonneg hγ hp hq hle v, (hinf v).2]
      constructor
      · exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
          (hbound.mono fun _ hn => hn.1) (hnull Λ))
      · exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
          (hbound.mono fun _ hn => hn.2) (hnull Λ))
    have hlim₁ : ∀ (Λ : Finset (ℤ × ℤ × ℤ)) (α : SpinConfig ↥Λ),
        Filter.Tendsto (fun n => p_minus (r n) Λ α) Filter.atTop (nhds (marginal μ₁ Λ α)) ∧
        Filter.Tendsto (fun n => p_plus (r n) Λ α) Filter.atTop (nhds (marginal μ₁ Λ α)) :=
      fun Λ => hsqueeze Λ _ ((hsand Λ).imp fun _ hn0 n hn => (hn0 n hn).2.2.1)
    have hlim₂ : ∀ (Λ : Finset (ℤ × ℤ × ℤ)) (α : SpinConfig ↥Λ),
        Filter.Tendsto (fun n => p_minus (r n) Λ α) Filter.atTop (nhds (marginal μ₂ Λ α)) ∧
        Filter.Tendsto (fun n => p_plus (r n) Λ α) Filter.atTop (nhds (marginal μ₂ Λ α)) :=
      fun Λ => hsqueeze Λ _ ((hsand Λ).imp fun _ hn0 n hn => (hn0 n hn).2.2.2.1)
    have hcyl : ∀ (Λ : Finset (ℤ × ℤ × ℤ)) (α : SpinConfig ↥Λ),
        marginal μ₁ Λ α = marginal μ₂ Λ α :=
      fun Λ α => tendsto_nhds_unique (hlim₁ Λ α).1 (hlim₂ Λ α).1
    have hmap : ∀ Λ : Finset (ℤ × ℤ × ℤ), μ₁.map Λ.restrict = μ₂.map Λ.restrict :=
      fun Λ => map_restrict_eq_of_cylinders Λ (hcyl Λ)
    refine ⟨hcyl, fun Λ Af => ?_, hlim₁, ?_⟩
    · have hevent := measure_event_eq_of_map_restrict (hmap Λ) Af
      exact ⟨congrArg ENNReal.toReal hevent, hevent⟩
    · have hfin : ∀ Λ : Finset (ℤ × ℤ × ℤ), MeasureTheory.IsFiniteMeasure (μ₂.map Λ.restrict) :=
        fun Λ => inferInstance
      exact MeasureTheory.IsProjectiveLimit.unique (P := fun Λ => μ₂.map Λ.restrict)
        hmap fun _ => rfl

end IsingStableParticles.Proofs
