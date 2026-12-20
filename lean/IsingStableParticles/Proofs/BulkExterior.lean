-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Proofs.BulkExteriorCore

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Helper: spectral decay-rate boundedness -/

/-- The common decay rate set on all centered vectors is bounded above by the energy scale `Λ`
of any nonvanishing linear positive-time lower witness. -/
theorem bulk_decayRateSet_bddAbove (B : BulkScalingSystem) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ r ∈ B.decayRateSet B.centered, r ≤ Λ := by
  obtain ⟨w, c, Λ, hw_c, _, hc, hΛ, hlow⟩ := B.linear_lower_witness
  refine ⟨Λ, hΛ, fun r hr => ?_⟩
  obtain ⟨C, _, hup⟩ := hr w hw_c
  by_contra hlt
  push Not at hlt
  have hdiff_pos : 0 < r - Λ := by linarith
  have hle : ∀ t : ℝ, 0 ≤ t → c ≤ C * Real.exp (-(r - Λ) * t) := by
    intro t ht
    have h1 := hlow t ht
    have h2 := hup t ht
    have h3 : c * Real.exp (-Λ * t) ≤ C * Real.exp (-r * t) := le_trans h1 h2
    have hexp_pos : 0 < Real.exp (Λ * t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h3 (le_of_lt hexp_pos)
    have hlhs : c * Real.exp (-Λ * t) * Real.exp (Λ * t) = c := by
      rw [mul_assoc, ← Real.exp_add]; simp
    have hrhs : C * Real.exp (-r * t) * Real.exp (Λ * t) = C * Real.exp (-(r - Λ) * t) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  have htend : Filter.Tendsto (fun t : ℝ => C * Real.exp (-(r - Λ) * t)) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun t : ℝ => -(r - Λ) * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-(r - Λ) * t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    simpa using hexp.const_mul C
  have hc_le : c ≤ 0 :=
    ge_of_tendsto htend ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht => hle t ht)
  linarith

/-- The common decay rate set on all centered vectors equals the common decay rate set on
centered linear positive-time smears. -/
theorem bulk_decayRateSet_eq_linear (B : BulkScalingSystem) :
    B.decayRateSet B.centered = B.decayRateSet (fun v => B.centered v ∧ B.isLinear v) := by
  ext r
  constructor
  · intro hr v hv
    exact hr v hv.1
  · intro hr
    refine B.decay_on_cyl_to_centered r (fun v hvc hvcyl => ?_)
    obtain ⟨w, C1, hwc, hwl, hC1, hdom⟩ := B.cyl_dominated_by_linear v hvc hvcyl
    obtain ⟨C2, hC2, hwdec⟩ := hr w ⟨hwc, hwl⟩
    refine ⟨C1 * C2, mul_nonneg hC1 hC2, fun t ht => ?_⟩
    calc
      B.pair t v v ≤ C1 * B.pair t w w := hdom t ht
      _ ≤ C1 * (C2 * Real.exp (-r * t)) := mul_le_mul_of_nonneg_left (hwdec t ht) hC1
      _ = (C1 * C2) * Real.exp (-r * t) := by ring

/-! ### Section 2: Theorem 2.1 -/

/-- Theorem 2.1: Convergence in law and joint Schwartz moments to a single non-Gaussian,
Euclidean-invariant, positive-time reflection-positive field `X` with constant (translation-
invariant) mean, exponential proxy (2.1) with `1/2 < Δ < 3/4`, variance bound (2.2), contraction
of positive time translations, unique vacuum (constants form the entire vacuum space), positive
finite gap `m = inf spec(H|_{Ω^⊥})`, and equality of `m` with the lower edge of centered linear
positive-time smears. -/
theorem bulk_scaling_limit_proof (B : BulkScalingSystem) :
    (∃ X : B.LimitLaw,
      (∀ f : B.Test,
        Filter.Tendsto (fun R => B.charFn_R R f) Filter.atTop (nhds (B.lawCharFn X f)) ∧
        ∀ g : B.Eucl, B.lawCharFn X (B.act g f) = B.lawCharFn X f) ∧
      (∀ (j : ℕ) (fs : Fin j → B.Test),
        Filter.Tendsto (fun R => B.jointMom_R R j fs) Filter.atTop (nhds (B.lawMom X j fs)) ∧
        ∀ g : B.Eucl, B.lawMom X j (fun i => B.act g (fs i)) = B.lawMom X j fs) ∧
      (∀ a : ℝ × ℝ × ℝ, ∀ f : B.Test, B.meanLaw X (B.act (B.translate a) f) = B.meanLaw X f) ∧
      (∃ f : B.Test, B.fourthCumulantLaw X f ≠ 0)) ∧
    (∀ v : B.ReflSpace, B.isPosTime v → 0 ≤ B.pair 0 v v) ∧
    (1 / 2 < B.delta ∧ B.delta < 3 / 4) ∧
    (∀ f : B.Test, B.logLaplace_lim f ≤ B.C_proxy * B.proxyKernelInt f) ∧
    (∀ f : B.Test, B.var_lim f ≤ B.C_var * (B.l2Norm f) ^ 2) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ v : B.ReflSpace, B.pair t v v ≤ B.pair 0 v v) ∧
    (∀ v : B.ReflSpace,
      (∀ t : ℝ, 0 ≤ t → B.pair t v v = B.pair 0 v v) →
      B.pair 0 (B.centeredPart v) (B.centeredPart v) = 0) ∧
    0 < B.spectralLowerEdge B.centered ∧
    (∃ Λ : ℝ, 0 < Λ ∧ B.spectralLowerEdge B.centered ≤ Λ) ∧
    B.spectralLowerEdge B.centered =
      B.spectralLowerEdge (fun v => B.centered v ∧ B.isLinear v) := by
  have hchar_conv : ∀ f : B.Test, ∃ L : ℂ,
      Filter.Tendsto (fun R => B.charFn_R R f) Filter.atTop (nhds L) := by
    intro f
    obtain ⟨e, he, hcut⟩ := B.cutoff_err f
    exact cutoff_diagonal_limit (fun R => B.charFn_R R f) (fun R M => B.charFn_M R M f)
      (fun M => B.charFn_lim_M M f) e he hcut (fun M => B.cutoff_R_tendsto M f)
  obtain ⟨X, hX_char⟩ := B.continuity_bridge hchar_conv
  have h_proxy : ∀ f : B.Test, B.logLaplace_lim f ≤ B.C_proxy * B.proxyKernelInt f := fun f =>
    le_of_tendsto_of_tendsto (B.logLaplace_R_tendsto f) (B.proxyMaj_tendsto f)
      (Filter.Eventually.of_forall fun R => B.logLaplace_R_le_maj R f)
  have h_var : ∀ f : B.Test, B.var_lim f ≤ B.C_var * (B.l2Norm f) ^ 2 := fun f =>
    le_of_tendsto_of_tendsto (B.var_R_tendsto f) (B.varMaj_tendsto f)
      (Filter.Eventually.of_forall fun R => B.var_R_le_maj R f)
  have hX_mom : ∀ (j : ℕ) (fs : Fin j → B.Test),
      Filter.Tendsto (fun R => B.jointMom_R R j fs) Filter.atTop (nhds (B.lawMom X j fs)) :=
    B.uniform_integrability_moments X hX_char h_proxy
  have hX_char_eucl : ∀ (f : B.Test) (g : B.Eucl), B.lawCharFn X (B.act g f) = B.lawCharFn X f := by
    intro f g
    have hsub1 : Filter.Tendsto (fun R => B.charFn_R R (B.act g f) - B.charFn_R R f)
        Filter.atTop (nhds (B.lawCharFn X (B.act g f) - B.lawCharFn X f)) :=
      (hX_char (B.act g f)).sub (hX_char f)
    have hsub0 := B.charFn_eucl_err g f
    exact sub_eq_zero.mp (tendsto_nhds_unique hsub1 hsub0)
  have hX_mom_eucl : ∀ (j : ℕ) (fs : Fin j → B.Test) (g : B.Eucl),
      B.lawMom X j (fun i => B.act g (fs i)) = B.lawMom X j fs := by
    intro j fs g
    have hsub1 : Filter.Tendsto
        (fun R => B.jointMom_R R j (fun i => B.act g (fs i)) - B.jointMom_R R j fs)
        Filter.atTop (nhds (B.lawMom X j (fun i => B.act g (fs i)) - B.lawMom X j fs)) :=
      (hX_mom j (fun i => B.act g (fs i))).sub (hX_mom j fs)
    have hsub0 := B.jointMom_eucl_err g j fs
    exact sub_eq_zero.mp (tendsto_nhds_unique hsub1 hsub0)
  have hX_mean : ∀ a : ℝ × ℝ × ℝ, ∀ f : B.Test,
      B.meanLaw X (B.act (B.translate a) f) = B.meanLaw X f := fun a f =>
    hX_mom_eucl 1 (fun _ => f) (B.translate a)
  have hX_nongauss : ∃ f : B.Test, B.fourthCumulantLaw X f ≠ 0 := by
    have h4 := B.shortDist_fourthCumulant_tendsto X hX_char
    have hev : ∀ᶠ n in Filter.atTop,
        B.shortDistScale n * B.fourthCumulantLaw X (B.shortDistTest n) ≠ 0 :=
      h4.eventually (isOpen_ne.mem_nhds B.critFourthCumulant_ne_zero)
    obtain ⟨n, hn⟩ := hev.exists
    exact ⟨B.shortDistTest n, right_ne_zero_of_mul hn⟩
  have h_posTime : ∀ v : B.ReflSpace, B.isPosTime v → 0 ≤ B.pair 0 v v := fun v hv =>
    ge_of_tendsto (B.reflForm_tendsto v hv)
      (Filter.Eventually.of_forall fun R => B.reflForm_R_nonneg R v hv)
  have h_pair_nonneg : ∀ t : ℝ, 0 ≤ t → ∀ v : B.ReflSpace, 0 ≤ B.pair t v v :=
    B.pair_nonneg_of_posTime h_posTime
  have h_contract : ∀ t : ℝ, 0 ≤ t → ∀ v : B.ReflSpace, B.pair t v v ≤ B.pair 0 v v := by
    intro t ht v
    obtain ⟨M, _, hM⟩ := B.semigroup_uniform_bound v
    exact reflection_cs_contraction (fun s => B.pair s v v) M
      (fun s hs => h_pair_nonneg s hs v) hM (fun s hs => B.semigroup_cs s hs v) t ht
  have h_decay_set_eq : B.decayRateSet B.centered =
      B.decayRateSet (fun v => B.centered v ∧ B.isLinear v) :=
    bulk_decayRateSet_eq_linear B
  have h_decayRate_mem : B.decayRate ∈ B.decayRateSet B.centered := by
    rw [h_decay_set_eq]
    intro w hw
    exact B.linear_exp_decay w hw.1 hw.2
  have h_unique_vac : ∀ v : B.ReflSpace,
      (∀ t : ℝ, 0 ≤ t → B.pair t v v = B.pair 0 v v) →
      B.pair 0 (B.centeredPart v) (B.centeredPart v) = 0 := by
    intro v hinv
    set w := B.centeredPart v
    have hw_inv : ∀ t : ℝ, 0 ≤ t → B.pair t w w = B.pair 0 w w :=
      B.invariant_centeredPart v hinv
    obtain ⟨C, _, hCdec⟩ := h_decayRate_mem w (B.centered_centeredPart v)
    have h0_le : ∀ t : ℝ, 0 ≤ t → B.pair 0 w w ≤ C * Real.exp (-B.decayRate * t) := by
      intro t ht
      rw [← hw_inv t ht]
      exact hCdec t ht
    have htend : Filter.Tendsto (fun t : ℝ => C * Real.exp (-B.decayRate * t))
        Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun t : ℝ => -B.decayRate * t) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith [B.decayRate_pos]) Filter.tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul C
    have hle0 : B.pair 0 w w ≤ 0 :=
      ge_of_tendsto htend ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht => h0_le t ht)
    exact le_antisymm hle0 (h_pair_nonneg 0 le_rfl w)
  obtain ⟨Λ, hΛ_pos, hΛ_ub⟩ := bulk_decayRateSet_bddAbove B
  have hbdd : BddAbove (B.decayRateSet B.centered) := ⟨Λ, hΛ_ub⟩
  have hne : (B.decayRateSet B.centered).Nonempty := ⟨B.decayRate, h_decayRate_mem⟩
  have hgap_pos : 0 < B.spectralLowerEdge B.centered :=
    lt_of_lt_of_le B.decayRate_pos (le_csSup hbdd h_decayRate_mem)
  have hgap_le_Λ : B.spectralLowerEdge B.centered ≤ Λ := csSup_le hne hΛ_ub
  have hedge_eq : B.spectralLowerEdge B.centered =
      B.spectralLowerEdge (fun v => B.centered v ∧ B.isLinear v) := by
    unfold BulkScalingSystem.spectralLowerEdge
    rw [h_decay_set_eq]
  exact ⟨⟨X, fun f => ⟨hX_char f, hX_char_eucl f⟩, fun j fs => ⟨hX_mom j fs, hX_mom_eucl j fs⟩,
      hX_mean, hX_nongauss⟩,
    h_posTime, B.delta_bounds, h_proxy, h_var, h_contract, h_unique_vac,
    hgap_pos, ⟨Λ, hΛ_pos, hgap_le_Λ⟩, hedge_eq⟩

/-! ### Section 3: Theorem 3.1 -/

/-- Theorem 3.1: For fixed `b > 0` and `0 < ν < m`, there exist uniform `C > 0`, `R₀`, `d₀`
independent of sets such that for all `R ≥ R₀`, real `d ≥ d₀`, every admissible geometry `(B, U)`
(including infinite exteriors `U`), every event `A` on `B`, and every measurable event `D` on `U`
with positive probabilities, `P_R(A ∩ D) > 0` and
`|log(P_R(A ∩ D) / (P_R(A) P_R(D)))| ≤ C e^{-ν d}`. -/
theorem exterior_boundary_comparison_proof (E : ExteriorComparisonSystem) :
    ∃ C : ℝ, ∃ R0 : ℕ, ∃ d0 : ℝ, 0 < C ∧
      ∀ (R : ℕ) (d : ℝ), R0 ≤ R → d0 ≤ d →
        ∀ (g : E.Geom R d) (A D : Set (E.Ω R)),
          A ∈ E.EventB R d g →
          @MeasurableSet (E.Ω R) (MeasurableSpace.generateFrom (E.FinCylU R d g)) D →
          0 < (E.prob R A).toReal → 0 < (E.prob R D).toReal →
          0 < (E.prob R (A ∩ D)).toReal ∧
          |Real.log ((E.prob R (A ∩ D)).toReal /
            ((E.prob R A).toReal * (E.prob R D).toReal))| ≤
            C * Real.exp (-E.ν * d) := by
  have hP_decay := two_scale_decay_iteration E.P E.m E.q E.P_init E.C_smooth
    E.hm E.hq0 E.hq_half E.hq_exp E.P_init_nonneg E.C_smooth_nonneg
    E.P_nonneg E.P_base E.P_step
  set C_P : ℝ := E.P_init * Real.exp E.m + E.C_smooth / (1 - Real.exp (E.m * E.q) / 2) with hCP_def
  have h1m_pos : 0 < 1 - Real.exp (E.m * E.q) / 2 := by linarith [E.hq_exp]
  have hCP_nonneg : 0 ≤ C_P :=
    add_nonneg (mul_nonneg E.P_init_nonneg (le_of_lt (Real.exp_pos _)))
      (div_nonneg E.C_smooth_nonneg (le_of_lt h1m_pos))
  obtain ⟨s, hs1, hshell_lt⟩ := two_shell_iter_decay E.m E.ν E.ρ E.C_shell C_P
    E.hν0 E.hρ0 E.hνρ E.C_shell_pos hCP_nonneg
  set α : ℝ := Real.exp (-E.ν * (1 + 2 * E.ρ) * (s : ℝ)) with hα_def
  have hα_pos : 0 < α := Real.exp_pos _
  have hs_ge_half : (1 / 2 : ℝ) ≤ (s : ℝ) := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    linarith
  have hshell_P : E.C_shell * (s : ℝ) ^ 6 * E.P (s : ℝ) < α := by
    have hPs : E.P (s : ℝ) ≤ C_P * Real.exp (-E.m * (s : ℝ)) := hP_decay (s : ℝ) hs_ge_half
    have hcoeff : 0 ≤ E.C_shell * (s : ℝ) ^ 6 := by
      have : (0 : ℝ) ≤ (s : ℝ) := by linarith
      have : 0 < E.C_shell := E.C_shell_pos
      positivity
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hPs hcoeff) hshell_lt
  set stepLen : ℝ := (1 + 2 * E.ρ) * (s : ℝ) with hstepLen_def
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs1)
  have hstepLen_pos : 0 < stepLen := mul_pos (by linarith [E.hρ0]) hs_pos
  set C : ℝ := 2 * E.M_term *
      Real.exp (E.ν * (((E.d_shift + 2 * s + 1 : ℕ) : ℝ) + stepLen)) with hC_def
  have hC_pos : 0 < C := by
    have := E.M_term_pos
    positivity
  refine ⟨C, E.R_step s α, ((E.d_shift + 2 * s + 1 : ℕ) : ℝ), hC_pos, ?_⟩
  intro R d hR hd g A D hA hD_gen hPA hPD
  let : MeasurableSpace (E.Ω R) := E.instMS R
  let : MeasureTheory.IsProbabilityMeasure (E.prob R) := E.isProb R
  set η : ℝ := C * Real.exp (-E.ν * d) with hη_def
  have hη_nonneg : 0 ≤ η := by positivity
  set k : ℕ := Nat.floor (((Nat.floor d - E.d_shift - 2 * s : ℕ) : ℝ) / stepLen) with hk_def
  set δ_d : ℝ := E.M_term * α ^ k with hδd_def
  have hδd_nonneg : 0 ≤ δ_d := by
    have := E.M_term_pos
    positivity
  have h2δ_le_η : 2 * δ_d ≤ η := by
    have hd_nonneg : 0 ≤ d := le_trans (Nat.cast_nonneg _) hd
    have hfloor_ge : E.d_shift + 2 * s + 1 ≤ Nat.floor d := Nat.le_floor hd
    have hsub_ge : E.d_shift + 2 * s ≤ Nat.floor d := by omega
    have hcast_sub : ((Nat.floor d - E.d_shift - 2 * s : ℕ) : ℝ) =
        (Nat.floor d : ℝ) - (E.d_shift : ℝ) - 2 * (s : ℝ) := by
      have h1 : E.d_shift ≤ Nat.floor d := by omega
      have h2 : 2 * s ≤ Nat.floor d - E.d_shift := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]
      push_cast
      ring
    have hfloor_gt : d - 1 < (Nat.floor d : ℝ) := Nat.sub_one_lt_floor d
    have hx_gt : ((Nat.floor d - E.d_shift - 2 * s : ℕ) : ℝ) / stepLen - 1 < (k : ℝ) :=
      Nat.sub_one_lt_floor _
    have hk_step : ((Nat.floor d - E.d_shift - 2 * s : ℕ) : ℝ) - stepLen < stepLen * (k : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hx_gt hstepLen_pos
      have hcancel : stepLen * (((Nat.floor d - E.d_shift - 2 * s : ℕ) : ℝ) / stepLen - 1) =
          ((Nat.floor d - E.d_shift - 2 * s : ℕ) : ℝ) - stepLen := by
        field_simp [ne_of_gt hstepLen_pos]
      linarith
    have hk_bound : d - (((E.d_shift + 2 * s + 1 : ℕ) : ℝ) + stepLen) < stepLen * (k : ℝ) := by
      have hcast_shift : ((E.d_shift + 2 * s + 1 : ℕ) : ℝ) =
          (E.d_shift : ℝ) + 2 * (s : ℝ) + 1 := by push_cast; ring
      linarith
    have hαk_eq : α ^ k = Real.exp (-E.ν * (stepLen * (k : ℝ))) := by
      rw [hα_def, ← Real.exp_nat_mul]
      congr 1
      rw [hstepLen_def]
      ring
    have hαk_le : α ^ k ≤ Real.exp (E.ν * (((E.d_shift + 2 * s + 1 : ℕ) : ℝ) + stepLen)) *
        Real.exp (-E.ν * d) := by
      rw [hαk_eq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hk_bound) (le_of_lt E.hν0)
      linarith
    calc
      2 * δ_d = 2 * E.M_term * α ^ k := by rw [hδd_def]; ring
      _ ≤ 2 * E.M_term *
            (Real.exp (E.ν * (((E.d_shift + 2 * s + 1 : ℕ) : ℝ) + stepLen)) *
              Real.exp (-E.ν * d)) :=
          mul_le_mul_of_nonneg_left hαk_le (by linarith [E.M_term_pos])
      _ = η := by rw [hη_def, hC_def]; ring
  let ℳ : Set (Set (E.Ω R)) :=
    {D' | MeasurableSet D' ∧
      (E.prob R (A ∩ D')).toReal ≤ Real.exp η * ((E.prob R A).toReal * (E.prob R D').toReal) ∧
      Real.exp (-η) * ((E.prob R A).toReal * (E.prob R D').toReal) ≤ (E.prob R (A ∩ D')).toReal}
  have hSubℳ : E.FinCylU R d g ⊆ ℳ := by
    intro D' hD'
    have hD'_meas : MeasurableSet D' := E.finCylU_measurable R d g D' hD'
    refine ⟨hD'_meas, ?_⟩
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := E.prob R D')) with hD0 | hDpos
    · have hAD0 : (E.prob R (A ∩ D')).toReal = 0 := by
        have hle : (E.prob R (A ∩ D')).toReal ≤ (E.prob R D').toReal :=
          ENNReal.toReal_mono (MeasureTheory.measure_ne_top (E.prob R) D')
            (MeasureTheory.measure_mono Set.inter_subset_right)
        linarith [ENNReal.toReal_nonneg (a := E.prob R (A ∩ D'))]
      rw [← hD0, hAD0]
      simp
    · obtain ⟨ι, κ, hFinI, hFinK, hLEI, hLEK, μ, botI, botK, topK, Af, Df,
        hbotI, hbotK, htopK, hmono, hAf, hDf, hjp, hmA, hmB, hext⟩ :=
        E.finite_cyl_realization s hs1 α hα_pos hshell_P R d hR hd g A D' hA hD' hPA hDpos
      have hlog := odds_mono_event_log_ratio μ botI botK topK hbotI hbotK htopK
        hmono δ_d hδd_nonneg hext Af Df hAf hDf
      rw [← hjp, ← hmA, ← hmB] at hlog
      have hlog_η : |Real.log ((E.prob R (A ∩ D')).toReal /
          ((E.prob R A).toReal * (E.prob R D').toReal))| ≤ η := le_trans hlog h2δ_le_η
      have hAD_pos : 0 < (E.prob R (A ∩ D')).toReal := by
        rw [hjp]
        obtain ⟨i0, hi0⟩ := hAf
        obtain ⟨j0, hj0⟩ := hDf
        unfold FiniteJointDist.jointProb
        exact Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => μ.pos i j) ⟨j0, hj0⟩)
          ⟨i0, hi0⟩
      have hden_pos : 0 < (E.prob R A).toReal * (E.prob R D').toReal := mul_pos hPA hDpos
      have hrat_pos : 0 < (E.prob R (A ∩ D')).toReal /
          ((E.prob R A).toReal * (E.prob R D').toReal) := div_pos hAD_pos hden_pos
      have hbounds := abs_le.mp hlog_η
      constructor
      · have h1 := Real.exp_le_exp.mpr hbounds.2
        rw [Real.exp_log hrat_pos] at h1
        exact (div_le_iff₀ hden_pos).mp h1
      · have h1 := Real.exp_le_exp.mpr hbounds.1
        rw [Real.exp_log hrat_pos] at h1
        exact (le_div_iff₀ hden_pos).mp h1
  have hMonoℳ : IsMonotoneClass ℳ := by
    have hA_meas : MeasurableSet A := E.eventB_measurable R d g A hA
    refine ⟨?_, ?_⟩
    · intro f hmf hf
      have hf_meas : ∀ n, MeasurableSet (f n) := fun n => (hf n).1
      refine ⟨MeasurableSet.iUnion hf_meas, ?_, ?_⟩
      · have htD : Filter.Tendsto (fun n => (E.prob R (f n)).toReal) Filter.atTop
            (nhds (E.prob R (⋃ n, f n)).toReal) :=
          (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top _ _)).tendsto.comp
            (MeasureTheory.tendsto_measure_iUnion_atTop hmf)
        have hmfA : Monotone (fun n => A ∩ f n) := fun m n hmn =>
          Set.inter_subset_inter_right A (hmf hmn)
        have htAD : Filter.Tendsto (fun n => (E.prob R (A ∩ f n)).toReal) Filter.atTop
            (nhds (E.prob R (A ∩ ⋃ n, f n)).toReal) := by
          rw [Set.inter_iUnion]
          exact (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top _ _)).tendsto.comp
            (MeasureTheory.tendsto_measure_iUnion_atTop hmfA)
        have htR : Filter.Tendsto
            (fun n => Real.exp η * ((E.prob R A).toReal * (E.prob R (f n)).toReal))
            Filter.atTop
            (nhds (Real.exp η * ((E.prob R A).toReal * (E.prob R (⋃ n, f n)).toReal))) :=
          (htD.const_mul (E.prob R A).toReal).const_mul (Real.exp η)
        exact le_of_tendsto_of_tendsto htAD htR (Filter.Eventually.of_forall fun n => (hf n).2.1)
      · have htD : Filter.Tendsto (fun n => (E.prob R (f n)).toReal) Filter.atTop
            (nhds (E.prob R (⋃ n, f n)).toReal) :=
          (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top _ _)).tendsto.comp
            (MeasureTheory.tendsto_measure_iUnion_atTop hmf)
        have hmfA : Monotone (fun n => A ∩ f n) := fun m n hmn =>
          Set.inter_subset_inter_right A (hmf hmn)
        have htAD : Filter.Tendsto (fun n => (E.prob R (A ∩ f n)).toReal) Filter.atTop
            (nhds (E.prob R (A ∩ ⋃ n, f n)).toReal) := by
          rw [Set.inter_iUnion]
          exact (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top _ _)).tendsto.comp
            (MeasureTheory.tendsto_measure_iUnion_atTop hmfA)
        have htL : Filter.Tendsto
            (fun n => Real.exp (-η) * ((E.prob R A).toReal * (E.prob R (f n)).toReal))
            Filter.atTop
            (nhds (Real.exp (-η) * ((E.prob R A).toReal * (E.prob R (⋃ n, f n)).toReal))) :=
          (htD.const_mul (E.prob R A).toReal).const_mul (Real.exp (-η))
        exact le_of_tendsto_of_tendsto htL htAD (Filter.Eventually.of_forall fun n => (hf n).2.2)
    · intro f haf hf
      have hf_meas : ∀ n, MeasurableSet (f n) := fun n => (hf n).1
      refine ⟨MeasurableSet.iInter hf_meas, ?_, ?_⟩
      · have htD : Filter.Tendsto (fun n => (E.prob R (f n)).toReal) Filter.atTop
            (nhds (E.prob R (⋂ n, f n)).toReal) :=
          (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top _ _)).tendsto.comp
            (MeasureTheory.tendsto_measure_iInter_atTop
              (fun n => (hf_meas n).nullMeasurableSet) haf ⟨0, MeasureTheory.measure_ne_top _ _⟩)
        have hafA : Antitone (fun n => A ∩ f n) := fun m n hmn =>
          Set.inter_subset_inter_right A (haf hmn)
        have htAD : Filter.Tendsto (fun n => (E.prob R (A ∩ f n)).toReal) Filter.atTop
            (nhds (E.prob R (A ∩ ⋂ n, f n)).toReal) := by
          rw [Set.inter_iInter]
          exact (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top _ _)).tendsto.comp
            (MeasureTheory.tendsto_measure_iInter_atTop
              (fun n => (hA_meas.inter (hf_meas n)).nullMeasurableSet) hafA
              ⟨0, MeasureTheory.measure_ne_top _ _⟩)
        have htR : Filter.Tendsto
            (fun n => Real.exp η * ((E.prob R A).toReal * (E.prob R (f n)).toReal))
            Filter.atTop
            (nhds (Real.exp η * ((E.prob R A).toReal * (E.prob R (⋂ n, f n)).toReal))) :=
          (htD.const_mul (E.prob R A).toReal).const_mul (Real.exp η)
        exact le_of_tendsto_of_tendsto htAD htR (Filter.Eventually.of_forall fun n => (hf n).2.1)
      · have htD : Filter.Tendsto (fun n => (E.prob R (f n)).toReal) Filter.atTop
            (nhds (E.prob R (⋂ n, f n)).toReal) :=
          (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top _ _)).tendsto.comp
            (MeasureTheory.tendsto_measure_iInter_atTop
              (fun n => (hf_meas n).nullMeasurableSet) haf ⟨0, MeasureTheory.measure_ne_top _ _⟩)
        have hafA : Antitone (fun n => A ∩ f n) := fun m n hmn =>
          Set.inter_subset_inter_right A (haf hmn)
        have htAD : Filter.Tendsto (fun n => (E.prob R (A ∩ f n)).toReal) Filter.atTop
            (nhds (E.prob R (A ∩ ⋂ n, f n)).toReal) := by
          rw [Set.inter_iInter]
          exact (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top _ _)).tendsto.comp
            (MeasureTheory.tendsto_measure_iInter_atTop
              (fun n => (hA_meas.inter (hf_meas n)).nullMeasurableSet) hafA
              ⟨0, MeasureTheory.measure_ne_top _ _⟩)
        have htL : Filter.Tendsto
            (fun n => Real.exp (-η) * ((E.prob R A).toReal * (E.prob R (f n)).toReal))
            Filter.atTop
            (nhds (Real.exp (-η) * ((E.prob R A).toReal * (E.prob R (⋂ n, f n)).toReal))) :=
          (htD.const_mul (E.prob R A).toReal).const_mul (Real.exp (-η))
        exact le_of_tendsto_of_tendsto htL htAD (Filter.Eventually.of_forall fun n => (hf n).2.2)
  have hD_mem : D ∈ ℳ :=
    monotone_class_theorem (E.FinCylU R d g) ℳ (E.finCylU_algebra R d g) hMonoℳ hSubℳ D hD_gen
  have hden_pos : 0 < (E.prob R A).toReal * (E.prob R D).toReal := mul_pos hPA hPD
  have hAD_pos : 0 < (E.prob R (A ∩ D)).toReal :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hden_pos) hD_mem.2.2
  refine ⟨hAD_pos, ?_⟩
  have hrat_pos : 0 < (E.prob R (A ∩ D)).toReal / ((E.prob R A).toReal * (E.prob R D).toReal) :=
    div_pos hAD_pos hden_pos
  rw [abs_le]
  constructor
  · have h1 : Real.exp (-η) ≤
        (E.prob R (A ∩ D)).toReal / ((E.prob R A).toReal * (E.prob R D).toReal) :=
      (le_div_iff₀ hden_pos).mpr hD_mem.2.2
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  · have h1 : (E.prob R (A ∩ D)).toReal / ((E.prob R A).toReal * (E.prob R D).toReal) ≤
        Real.exp η :=
      (div_le_iff₀ hden_pos).mpr hD_mem.2.1
    have h2 := Real.log_le_log hrat_pos h1
    rwa [Real.log_exp] at h2

end IsingStableParticles.Proofs
