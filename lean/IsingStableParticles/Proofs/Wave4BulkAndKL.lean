-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Proofs.BulkExterior
public import IsingStableParticles.Proofs.FiniteIsing
public import IsingStableParticles.Proofs.TorusCounting
public import IsingStableParticles.Proofs.SpectralScatteringCore
public import IsingStableParticles.Proofs.Wave2FiniteIsingBridge
public import IsingStableParticles.Proofs.Wave3SpectralAndIsing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators
open Filter Topology

/-! ### Helper: Elementary `exp x - 1 ≤ 2 x` on `[0, 1]` -/

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have h := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, div_one, zero_add, Nat.cast_ofNat] at h
  have habs := le_of_abs_le h
  rw [abs_of_nonneg hx0] at habs
  have hsq : x ^ 2 ≤ x := by nlinarith
  nlinarith

/-! ### `#76`: Section 3.1 → Section 4.2 Lemma 4.2 Conditional Bridge -/

/-- Direct Section 3.1 → Section 4.2 (`Lemma 4.2`) bridge: invokes `exterior_boundary_comparison`
on `E : ExteriorComparisonSystem reg seq` once before `(k, w, G)` to obtain uniform decay
`(C_ext, k_ext, d_ext)` at rate `E.ν > 0`, applies `sec4_additive_patch_revelation_4_2` (`#52`)
and `sec4_log_ratio_to_lem42_43_44` (`#53`) to boundary-averaged finite tables of size
`p ≤ C_p w³` inner cube patches and `q ≤ C_q w²` layer patches (`p q ≤ C_p C_q w⁵`, matching
`P725–734`) with increments bounded by `M_inc * C_ext * exp(-E.ν * w / 40)` (accommodating the
two-mixture and small-cube factors of `P689–700`) averaged over any boundary probability law
`λ : κ → ℝ`, derives `CylinderBulkCompareSystem`'s `C_patch w⁵ e^{-E.ν w / 40} ‖G‖_∞` bounds
for both square cylinders and periodic cubes, and invokes `cylinder_bulk_comparison_proof`
(`Lemma 4.2`) directly. -/
theorem thm31_to_cylinder_bulk_comparison_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq)
    (Obs : Type) (normInf : Obs → ℝ) (normInf_nonneg : ∀ G, 0 ≤ normInf G)
    (AdmissibleSpan : ℕ → Obs → Prop)
    (expCyl expCube : ℕ → ℕ → Obs → ℝ) (expBulk : ℕ → Obs → ℝ)
    (C_p C_q M_inc : ℝ) (hCp : 0 < C_p) (hCq : 0 < C_q) (hMinc : 0 < M_inc)
    (k_loc w_loc : ℕ)
    (h_patch_rep :
      ∀ (C_ext : ℝ) (k_ext : ℕ) (d_ext : ℝ), 0 < C_ext →
        (∀ (k : ℕ) (d : ℝ), k_ext ≤ k → d_ext ≤ d →
          ∀ (g : E.Geom k d) (A D : Set (E.Ω k)),
            A ∈ E.EventB k d g →
            @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d g)) D →
            0 < (E.prob k A).toReal → 0 < (E.prob k D).toReal →
            0 < (E.prob k (A ∩ D)).toReal ∧
            |Real.log ((E.prob k (A ∩ D)).toReal /
              ((E.prob k A).toReal * (E.prob k D).toReal))| ≤
              C_ext * Real.exp (-E.ν * d)) →
        ∀ (k w : ℕ), max k_ext k_loc ≤ k → max (Nat.ceil (40 * max d_ext 0)) w_loc ≤ w →
          ∀ G : Obs, AdmissibleSpan w G →
            (∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : LE ι) (_ : LE κ)
              (μ : FiniteJointDist ι κ) (botI : ι) (botK topK : κ)
              (p q : ℕ) (f : ι → ℝ) (lam : κ → ℝ),
              (∀ i : ι, botI ≤ i) ∧ (∀ j : κ, botK ≤ j) ∧ (∀ j : κ, j ≤ topK) ∧
              μ.OddsMonotone ∧
              (p : ℝ) ≤ C_p * (w : ℝ) ^ 3 ∧ (q : ℝ) ≤ C_q * (w : ℝ) ^ 2 ∧
              (∀ i : ι, |f i| ≤ normInf G) ∧
              (∀ j : κ, 0 ≤ lam j) ∧ (∑ j : κ, lam j) = 1 ∧
              expCyl k w G = ∑ j : κ, lam j * (∑ i : ι, (μ.p i j / μ.margB {j}) * f i) ∧
              expBulk k G = ∑ i : ι, μ.margA {i} * f i ∧
              (∀ i : ι,
                (∃ (r_top u_top : Fin p → ℝ) (Δ_top : Fin p → Fin q → ℝ),
                  (∀ a, 0 < r_top a) ∧ (∀ a, 0 < u_top a) ∧
                  (∏ a : Fin p, r_top a) = μ.p i topK / μ.margA {i} ∧
                  (∏ a : Fin p, u_top a) = μ.margB {topK} ∧
                  (∀ a, r_top a / u_top a - 1 = ∑ b : Fin q, Δ_top a b) ∧
                  (∀ a b, |Δ_top a b| ≤ M_inc * C_ext * Real.exp (-E.ν * ((w : ℝ) / 40)))) ∧
                (∃ (r_bot u_bot : Fin p → ℝ) (Δ_bot : Fin p → Fin q → ℝ),
                  (∀ a, 0 < r_bot a) ∧ (∀ a, 0 < u_bot a) ∧
                  (∏ a : Fin p, r_bot a) = μ.p i botK / μ.margA {i} ∧
                  (∏ a : Fin p, u_bot a) = μ.margB {botK} ∧
                  (∀ a, r_bot a / u_bot a - 1 = ∑ b : Fin q, Δ_bot a b) ∧
                  (∀ a b, |Δ_bot a b| ≤ M_inc * C_ext * Real.exp (-E.ν * ((w : ℝ) / 40)))))) ∧
            (∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : LE ι) (_ : LE κ)
              (μ : FiniteJointDist ι κ) (botI : ι) (botK topK : κ)
              (p q : ℕ) (f : ι → ℝ) (lam : κ → ℝ),
              (∀ i : ι, botI ≤ i) ∧ (∀ j : κ, botK ≤ j) ∧ (∀ j : κ, j ≤ topK) ∧
              μ.OddsMonotone ∧
              (p : ℝ) ≤ C_p * (w : ℝ) ^ 3 ∧ (q : ℝ) ≤ C_q * (w : ℝ) ^ 2 ∧
              (∀ i : ι, |f i| ≤ normInf G) ∧
              (∀ j : κ, 0 ≤ lam j) ∧ (∑ j : κ, lam j) = 1 ∧
              expCube k w G = ∑ j : κ, lam j * (∑ i : ι, (μ.p i j / μ.margB {j}) * f i) ∧
              expBulk k G = ∑ i : ι, μ.margA {i} * f i ∧
              (∀ i : ι,
                (∃ (r_top u_top : Fin p → ℝ) (Δ_top : Fin p → Fin q → ℝ),
                  (∀ a, 0 < r_top a) ∧ (∀ a, 0 < u_top a) ∧
                  (∏ a : Fin p, r_top a) = μ.p i topK / μ.margA {i} ∧
                  (∏ a : Fin p, u_top a) = μ.margB {topK} ∧
                  (∀ a, r_top a / u_top a - 1 = ∑ b : Fin q, Δ_top a b) ∧
                  (∀ a b, |Δ_top a b| ≤ M_inc * C_ext * Real.exp (-E.ν * ((w : ℝ) / 40)))) ∧
                (∃ (r_bot u_bot : Fin p → ℝ) (Δ_bot : Fin p → Fin q → ℝ),
                  (∀ a, 0 < r_bot a) ∧ (∀ a, 0 < u_bot a) ∧
                  (∏ a : Fin p, r_bot a) = μ.p i botK / μ.margA {i} ∧
                  (∏ a : Fin p, u_bot a) = μ.margB {botK} ∧
                  (∀ a, r_bot a / u_bot a - 1 = ∑ b : Fin q, Δ_bot a b) ∧
                  (∀ a b, |Δ_bot a b| ≤ M_inc * C_ext * Real.exp (-E.ν * ((w : ℝ) / 40))))))) :
    ∃ C c : ℝ, ∃ k1 w1 : ℕ, 0 < C ∧ 0 < c ∧
      ∀ k w : ℕ, k1 ≤ k → w1 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
        |expCyl k w G - expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * normInf G ∧
        |expCube k w G - expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * normInf G := by
  -- Step 1: Invoke Theorem 3.1 once uniformly on `E`.
  obtain ⟨C_ext, k_ext, d_ext, hC_ext, hThm31⟩ := exterior_boundary_comparison_proof E
  have hν_pos : 0 < E.ν := E.hν0
  set C_eff : ℝ := M_inc * C_ext with hCeff_def
  have hCeff_pos : 0 < C_eff := mul_pos hMinc hC_ext
  -- Step 2: Choose threshold `w_small` so `C_q * w^2 * δ ≤ 1/2` and `16 * C_p * C_q * w^5 * δ ≤ 1`.
  have hlim_poly5 : Tendsto (fun w : ℕ =>
      (16 * C_p * C_q * C_eff + 2 * C_q * C_eff) * ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))))
      atTop (nhds 0) := by
    have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5
    have hcomp : Tendsto (fun w : ℕ => ((E.ν / 40) * (w : ℝ)) ^ 5 *
        Real.exp (-((E.ν / 40) * (w : ℝ)))) atTop (nhds 0) :=
      hpow.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity))
    have hscale : Tendsto (fun w : ℕ =>
        ((16 * C_p * C_q * C_eff + 2 * C_q * C_eff) / (E.ν / 40) ^ 5) *
          (((E.ν / 40) * (w : ℝ)) ^ 5 * Real.exp (-((E.ν / 40) * (w : ℝ)))))
        atTop (nhds (((16 * C_p * C_q * C_eff + 2 * C_q * C_eff) / (E.ν / 40) ^ 5) * 0)) :=
      hcomp.const_mul _
    rw [mul_zero] at hscale
    refine hscale.congr (fun w => ?_)
    have hne : (E.ν / 40) ^ 5 ≠ 0 := pow_ne_zero 5 (by positivity)
    rw [mul_pow]
    field_simp [hne]
  have hev : ∀ᶠ w : ℕ in atTop,
      (16 * C_p * C_q * C_eff + 2 * C_q * C_eff) *
        ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) < 1 :=
    (tendsto_order.mp hlim_poly5).2 1 zero_lt_one
  rw [Filter.eventually_atTop] at hev
  obtain ⟨w_small, hw_small⟩ := hev
  set k0 : ℕ := max k_ext k_loc
  set w0 : ℕ := max (max (Nat.ceil (40 * max d_ext 0)) w_loc) (max w_small 1)
  set C_patch : ℝ := 32 * C_p * C_q * C_eff
  have hC_patch_pos : 0 < C_patch := by positivity
  -- Helper proving `C_patch * w^5 * exp(-E.ν * w / 40) * normInf G` by averaging `#53` over `lam`.
  have htable_bound :
      ∀ (k w : ℕ) (hw : w0 ≤ w) (G : Obs) (val : ℝ),
        (∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : LE ι) (_ : LE κ)
          (μ : FiniteJointDist ι κ) (botI : ι) (botK topK : κ)
          (p q : ℕ) (f : ι → ℝ) (lam : κ → ℝ),
          (∀ i : ι, botI ≤ i) ∧ (∀ j : κ, botK ≤ j) ∧ (∀ j : κ, j ≤ topK) ∧
          μ.OddsMonotone ∧
          (p : ℝ) ≤ C_p * (w : ℝ) ^ 3 ∧ (q : ℝ) ≤ C_q * (w : ℝ) ^ 2 ∧
          (∀ i : ι, |f i| ≤ normInf G) ∧
          (∀ j : κ, 0 ≤ lam j) ∧ (∑ j : κ, lam j) = 1 ∧
          val = ∑ j : κ, lam j * (∑ i : ι, (μ.p i j / μ.margB {j}) * f i) ∧
          expBulk k G = ∑ i : ι, μ.margA {i} * f i ∧
          (∀ i : ι,
            (∃ (r_top u_top : Fin p → ℝ) (Δ_top : Fin p → Fin q → ℝ),
              (∀ a, 0 < r_top a) ∧ (∀ a, 0 < u_top a) ∧
              (∏ a : Fin p, r_top a) = μ.p i topK / μ.margA {i} ∧
              (∏ a : Fin p, u_top a) = μ.margB {topK} ∧
              (∀ a, r_top a / u_top a - 1 = ∑ b : Fin q, Δ_top a b) ∧
              (∀ a b, |Δ_top a b| ≤ M_inc * C_ext * Real.exp (-E.ν * ((w : ℝ) / 40)))) ∧
            (∃ (r_bot u_bot : Fin p → ℝ) (Δ_bot : Fin p → Fin q → ℝ),
              (∀ a, 0 < r_bot a) ∧ (∀ a, 0 < u_bot a) ∧
              (∏ a : Fin p, r_bot a) = μ.p i botK / μ.margA {i} ∧
              (∏ a : Fin p, u_bot a) = μ.margB {botK} ∧
              (∀ a, r_bot a / u_bot a - 1 = ∑ b : Fin q, Δ_bot a b) ∧
              (∀ a b, |Δ_bot a b| ≤ M_inc * C_ext * Real.exp (-E.ν * ((w : ℝ) / 40)))))) →
        |val - expBulk k G| ≤
          C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40) * normInf G := by
    intro k w hw G val hrep
    rcases hrep with ⟨ι, κ, _, _, _, _, μ, botI, botK, topK, p, q, f, lam,
      hbotI, hbotK, htopK, hmono, hp_le, hq_le, hf_le, hlam_nn, hlam_sum, hval_eq, hbulk_eq, hfac⟩
    have hw_ge_sm : w_small ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw
    have hw_ge_one : 1 ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw
    have hw_real_ge_one : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_ge_one
    set δ : ℝ := C_eff * Real.exp (-E.ν * ((w : ℝ) / 40)) with hδ_def
    have hδ0 : 0 ≤ δ := by positivity
    have hexp_eq : Real.exp (-E.ν * ((w : ℝ) / 40)) = Real.exp (-(E.ν / 40) * (w : ℝ)) := by
      congr 1; ring
    have hexp_eq2 : Real.exp (-E.ν * (w : ℝ) / 40) = Real.exp (-(E.ν / 40) * (w : ℝ)) := by
      congr 1; ring
    have hsmall_lt : (16 * C_p * C_q * C_eff + 2 * C_q * C_eff) *
        ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) < 1 := hw_small w hw_ge_sm
    have hw2_le_w5 : (w : ℝ) ^ 2 ≤ (w : ℝ) ^ 5 := by
      have hcube : (1 : ℝ) ≤ (w : ℝ) ^ 3 := by nlinarith
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (w : ℝ)) 2]
    have hqδ : (q : ℝ) * δ ≤ 1 / 2 := by
      have h1 : (q : ℝ) * δ ≤ C_q * (w : ℝ) ^ 2 * δ :=
        mul_le_mul_of_nonneg_right hq_le hδ0
      have h2 : 2 * (C_q * (w : ℝ) ^ 2 * δ) ≤
          (16 * C_p * C_q * C_eff + 2 * C_q * C_eff) *
            ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) := by
        rw [hδ_def, hexp_eq]
        have hpos_e : 0 < Real.exp (-(E.ν / 40) * (w : ℝ)) := Real.exp_pos _
        have hpos_t1 : 0 ≤ 16 * C_p * C_q * C_eff *
            ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hw2_le_w5 (show 0 ≤ 2 * C_q * C_eff by positivity)]
      linarith
    set ε : ℝ := 16 * (p : ℝ) * (q : ℝ) * δ with hε_def
    have hε0 : 0 ≤ ε := by positivity
    have hε_le_poly : ε ≤ 16 * C_p * C_q * C_eff * ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) := by
      rw [hε_def, hδ_def, hexp_eq]
      have hpq : (p : ℝ) * (q : ℝ) ≤ (C_p * (w : ℝ) ^ 3) * (C_q * (w : ℝ) ^ 2) :=
        mul_le_mul hp_le hq_le (Nat.cast_nonneg q) (by positivity)
      have h1 : 16 * (p : ℝ) * (q : ℝ) ≤ 16 * C_p * C_q * (w : ℝ) ^ 5 := by nlinarith
      have h2 : 0 ≤ C_eff * Real.exp (-(E.ν / 40) * (w : ℝ)) := by positivity
      calc 16 * (p : ℝ) * (q : ℝ) * (C_eff * Real.exp (-(E.ν / 40) * (w : ℝ)))
          ≤ (16 * C_p * C_q * (w : ℝ) ^ 5) * (C_eff * Real.exp (-(E.ν / 40) * (w : ℝ))) :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = 16 * C_p * C_q * C_eff * ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) := by ring
    have hε1 : ε ≤ 1 := by
      have hnonneg2 : 0 ≤ 2 * C_q * C_eff *
          ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))) := by positivity
      linarith
    -- Apply `#52` (`sec4_additive_patch_revelation_4_2_proof`) to every singleton pair `{i}, {j}`.
    have hlog : ∀ i j, |Real.log (μ.p i j / (μ.margA {i} * μ.margB {j}))| ≤ ε := by
      intro i j
      have h52 := sec4_additive_patch_revelation_4_2_proof μ botI botK topK
        hbotI hbotK htopK hmono p q δ hδ0 hqδ hfac {i} {j}
        (Finset.singleton_nonempty i) (Finset.singleton_nonempty j)
      simpa only [FiniteJointDist.jointProb, Finset.sum_singleton] using h52
    -- Apply `#53` uniformly across `j : κ` and average over boundary law `lam` by triangle inequality!
    have h53_all : ∀ j : κ,
        |(∑ i : ι, (μ.p i j / μ.margB {j}) * f i) - expBulk k G| ≤ (Real.exp ε - 1) * normInf G := by
      intro j
      rw [hbulk_eq]
      exact (sec4_log_ratio_to_lem42_43_44_proof μ ε hε0 hlog).1 f (normInf G)
        (normInf_nonneg G) hf_le j
    have havg : |val - expBulk k G| ≤ (Real.exp ε - 1) * normInf G := by
      have hdiff_eq : val - expBulk k G =
          ∑ j : κ, lam j * ((∑ i : ι, (μ.p i j / μ.margB {j}) * f i) - expBulk k G) := by
        rw [hval_eq]
        calc (∑ j : κ, lam j * (∑ i : ι, (μ.p i j / μ.margB {j}) * f i)) - expBulk k G
            = (∑ j : κ, lam j * (∑ i : ι, (μ.p i j / μ.margB {j}) * f i)) -
              (∑ j : κ, lam j * expBulk k G) := by
                rw [← Finset.sum_mul, hlam_sum, one_mul]
          _ = ∑ j : κ, lam j * ((∑ i : ι, (μ.p i j / μ.margB {j}) * f i) - expBulk k G) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdiff_eq]
      calc |∑ j : κ, lam j * ((∑ i : ι, (μ.p i j / μ.margB {j}) * f i) - expBulk k G)|
          ≤ ∑ j : κ, |lam j * ((∑ i : ι, (μ.p i j / μ.margB {j}) * f i) - expBulk k G)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : κ, lam j * |(∑ i : ι, (μ.p i j / μ.margB {j}) * f i) - expBulk k G| := by
            refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hlam_nn j)]
        _ ≤ ∑ j : κ, lam j * ((Real.exp ε - 1) * normInf G) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h53_all j) (hlam_nn j)
        _ = (Real.exp ε - 1) * normInf G := by rw [← Finset.sum_mul, hlam_sum, one_mul]
    have hexp_sub : Real.exp ε - 1 ≤ 2 * ε := exp_sub_one_le_two_mul hε0 hε1
    calc |val - expBulk k G|
        ≤ (Real.exp ε - 1) * normInf G := havg
      _ ≤ (2 * ε) * normInf G := mul_le_mul_of_nonneg_right hexp_sub (normInf_nonneg G)
      _ ≤ (2 * (16 * C_p * C_q * C_eff * ((w : ℝ) ^ 5 * Real.exp (-(E.ν / 40) * (w : ℝ))))) *
            normInf G := by
          apply mul_le_mul_of_nonneg_right _ (normInf_nonneg G)
          linarith
      _ = C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40) * normInf G := by
          rw [hexp_eq2]; ring
  -- Step 3: Assemble `CylinderBulkCompareSystem reg seq` and invoke `Lemma 4.2` directly!
  let S : CylinderBulkCompareSystem reg seq :=
    { Obs := Obs
      normInf := normInf
      normInf_nonneg := normInf_nonneg
      AdmissibleSpan := AdmissibleSpan
      expCyl := expCyl
      expCube := expCube
      expBulk := expBulk
      ν := E.ν
      hν := hν_pos
      C_patch := C_patch
      C_patch_pos := hC_patch_pos
      k0 := k0
      w0 := w0
      patch_avg_bound_cyl := fun k w hk hw G hG => by
        have hw_rep : max (Nat.ceil (40 * max d_ext 0)) w_loc ≤ w :=
          le_trans (le_max_left _ _) hw
        exact htable_bound k w hw G (expCyl k w G)
          (h_patch_rep C_ext k_ext d_ext hC_ext hThm31 k w hk hw_rep G hG).1
      patch_avg_bound_cube := fun k w hk hw G hG => by
        have hw_rep : max (Nat.ceil (40 * max d_ext 0)) w_loc ≤ w :=
          le_trans (le_max_left _ _) hw
        exact htable_bound k w hw G (expCube k w G)
          (h_patch_rep C_ext k_ext d_ext hC_ext hThm31 k w hk hw_rep G hG).2 }
  exact cylinder_bulk_comparison_proof S

/-! ### `#77`: Section 5.3 Källén–Lehmann Monotonicity, Residue & Mass-Gap Recovery -/

/-- Section 5.3 analytic Källén–Lehmann properties: for any nonnegative spectral measure `σ` with
isolated gap `(m, m + 2ε)` of `σ`-measure `0`, finite atom `σ {m} ≠ ⊤`, and Yukawa integrability
at `r = 1`, proves:
1. Nonnegativity and exact Yukawa atom lower bound `(σ {m}).toReal * yukawaKernel r m ≤ kallenLehmannCov σ m r` for `r ≥ 1`;
2. Monotone decrease `kallenLehmannCov σ m r₂ ≤ kallenLehmannCov σ m r₁` for `1 ≤ r₁ ≤ r₂`;
3. Exact exponential remainder `O(e^{-(m+ε)r} / r)` and residue recovery
 `4π r e^{m r} kallenLehmannCov σ m r → (σ {m}).toReal` as `r → ∞`;
4. Whenever `(σ {m}).toReal > 0`, strict positivity for all `r ≥ 1` and exact mass-gap recovery
 `-(1 / r) log(4π r kallenLehmannCov σ m r) → m` as `r → ∞`. -/
theorem sec5_kallen_lehmann_gap_and_residue_recovery_proof
    (σ : MeasureTheory.Measure ℝ) (m ε : ℝ) (hm : 0 < m) (hε : 0 < ε)
    (hgap_zero : σ (Set.Ioo m (m + 2 * ε)) = 0)
    (hint_one : MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici m) σ) :
    (∀ r : ℝ, 1 ≤ r →
      0 ≤ kallenLehmannCov σ m r ∧
      (σ {m}).toReal * yukawaKernel r m ≤ kallenLehmannCov σ m r) ∧
    (∀ r1 r2 : ℝ, 1 ≤ r1 → r1 ≤ r2 →
      kallenLehmannCov σ m r2 ≤ kallenLehmannCov σ m r1) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℝ, 1 ≤ r →
        |kallenLehmannCov σ m r - (σ {m}).toReal * yukawaKernel r m| ≤
          C * (Real.exp (-(m + ε) * r) / r)) ∧
    Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r)
      atTop (nhds (σ {m}).toReal) ∧
    (0 < (σ {m}).toReal →
      (∀ r : ℝ, 1 ≤ r → 0 < kallenLehmannCov σ m r) ∧
      Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * kallenLehmannCov σ m r))
        atTop (nhds m)) := by
  have hyuk_nonneg : ∀ r : ℝ, 0 < r → ∀ lam : ℝ, 0 ≤ yukawaKernel r lam := by
    intro r hr lam; unfold yukawaKernel; positivity
  have hyuk_cont : ∀ r : ℝ, Continuous (yukawaKernel r) := by
    intro r; unfold yukawaKernel; fun_prop
  have hyuk_anti : ∀ r1 r2 : ℝ, 0 < r1 → r1 ≤ r2 → ∀ lam : ℝ, 0 ≤ lam →
      yukawaKernel r2 lam ≤ yukawaKernel r1 lam := by
    intro r1 r2 hr1 hr12 lam hlam
    unfold yukawaKernel
    have hr2 : 0 < r2 := lt_of_lt_of_le hr1 hr12
    have hexp : Real.exp (-lam * r2) ≤ Real.exp (-lam * r1) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hden : 4 * Real.pi * r1 ≤ 4 * Real.pi * r2 := by nlinarith [Real.pi_pos]
    exact div_le_div₀ (le_of_lt (Real.exp_pos _)) hexp (by positivity) hden
  have hint_r : ∀ r : ℝ, 1 ≤ r → MeasureTheory.IntegrableOn (yukawaKernel r) (Set.Ici m) σ := by
    intro r hr
    refine hint_one.mono' (hyuk_cont r).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with lam hlam
    rw [Real.norm_of_nonneg (hyuk_nonneg r (by linarith) lam)]
    exact hyuk_anti 1 r zero_lt_one hr lam (le_trans (le_of_lt hm) hlam)
  have hIci_split : Set.Ici m = {m} ∪ Set.Ioi m := by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun hx => (eq_or_lt_of_le hx).imp Eq.symm id, fun h => h.elim (fun e => e ▸ le_rfl) le_of_lt⟩
  have hIoi_split : Set.Ioi m = Set.Ioo m (m + 2 * ε) ∪ Set.Ici (m + 2 * ε) := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    constructor
    · intro hx
      by_cases hlt : x < m + 2 * ε
      · exact Or.inl ⟨hx, hlt⟩
      · push Not at hlt; exact Or.inr hlt
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · linarith
  have hsplit : ∀ r : ℝ, 1 ≤ r →
      kallenLehmannCov σ m r =
        (σ {m}).toReal * yukawaKernel r m +
        ∫ lam in Set.Ici (m + 2 * ε), yukawaKernel r lam ∂σ := by
    intro r hr
    have h1 : kallenLehmannCov σ m r =
        (σ {m}).toReal * yukawaKernel r m + ∫ lam in Set.Ioi m, yukawaKernel r lam ∂σ := by
      unfold kallenLehmannCov
      rw [hIci_split, MeasureTheory.setIntegral_union]
      · rw [MeasureTheory.Measure.restrict_singleton, MeasureTheory.integral_smul_measure,
            MeasureTheory.integral_dirac, smul_eq_mul]
      · simp
      · exact measurableSet_Ioi
      · exact (hint_r r hr).mono_set (by rw [hIci_split]; exact Set.subset_union_left)
      · exact (hint_r r hr).mono_set (by rw [hIci_split]; exact Set.subset_union_right)
    have h2 : (∫ lam in Set.Ioi m, yukawaKernel r lam ∂σ) =
        ∫ lam in Set.Ici (m + 2 * ε), yukawaKernel r lam ∂σ := by
      have hint_Ioi := (hint_r r hr).mono_set Set.Ioi_subset_Ici_self
      rw [hIoi_split, MeasureTheory.setIntegral_union]
      · rw [MeasureTheory.setIntegral_measure_zero (yukawaKernel r) hgap_zero, zero_add]
      · rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, Set.mem_Ici.mp hx2]
      · exact measurableSet_Ici
      · exact hint_Ioi.mono_set (by rw [hIoi_split]; exact Set.subset_union_left)
      · exact hint_Ioi.mono_set (by rw [hIoi_split]; exact Set.subset_union_right)
    rw [h1, h2]
  -- Part 1: Nonnegativity & lower bound
  have hpart1 : ∀ r : ℝ, 1 ≤ r →
      0 ≤ kallenLehmannCov σ m r ∧
      (σ {m}).toReal * yukawaKernel r m ≤ kallenLehmannCov σ m r := by
    intro r hr
    have htail_nonneg : 0 ≤ ∫ lam in Set.Ici (m + 2 * ε), yukawaKernel r lam ∂σ :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ici (fun lam _ => hyuk_nonneg r (by linarith) lam)
    have hatom_nonneg : 0 ≤ (σ {m}).toReal * yukawaKernel r m :=
      mul_nonneg ENNReal.toReal_nonneg (hyuk_nonneg r (by linarith) m)
    rw [hsplit r hr]
    exact ⟨by linarith, by linarith⟩
  -- Part 2: Monotonicity in `r ≥ 1`
  have hpart2 : ∀ r1 r2 : ℝ, 1 ≤ r1 → r1 ≤ r2 →
      kallenLehmannCov σ m r2 ≤ kallenLehmannCov σ m r1 := by
    intro r1 r2 hr1 hr12
    have hr2 : 1 ≤ r2 := le_trans hr1 hr12
    unfold kallenLehmannCov
    refine MeasureTheory.setIntegral_mono_on (hint_r r2 hr2) (hint_r r1 hr1) measurableSet_Ici ?_
    intro lam hlam
    exact hyuk_anti r1 r2 (by linarith) hr12 lam (le_trans (le_of_lt hm) hlam)
  -- Part 3: Exact exponential remainder
  set I1 : ℝ := ∫ lam in Set.Ici (m + 2 * ε), yukawaKernel 1 lam ∂σ with hI1_def
  have hI1_nonneg : 0 ≤ I1 :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ici (fun lam _ => hyuk_nonneg 1 zero_lt_one lam)
  set C : ℝ := Real.exp (m + 2 * ε) * I1 with hC_def
  have hC_nonneg : 0 ≤ C := mul_nonneg (le_of_lt (Real.exp_pos _)) hI1_nonneg
  have hrem : ∀ r : ℝ, 1 ≤ r →
      |kallenLehmannCov σ m r - (σ {m}).toReal * yukawaKernel r m| ≤
        C * (Real.exp (-(m + ε) * r) / r) := by
    intro r hr
    have hr_pos : 0 < r := by linarith
    have htail_nonneg : 0 ≤ ∫ lam in Set.Ici (m + 2 * ε), yukawaKernel r lam ∂σ :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ici (fun lam _ => hyuk_nonneg r hr_pos lam)
    rw [hsplit r hr, add_sub_cancel_left, abs_of_nonneg htail_nonneg]
    have hsub : Set.Ici (m + 2 * ε) ⊆ Set.Ici m := fun x hx => le_trans (by linarith) hx
    have hmono : (∫ lam in Set.Ici (m + 2 * ε), yukawaKernel r lam ∂σ) ≤
        ∫ lam in Set.Ici (m + 2 * ε),
          (Real.exp (-(m + 2 * ε) * (r - 1)) / r) * yukawaKernel 1 lam ∂σ := by
      refine MeasureTheory.setIntegral_mono_on
        ((hint_r r hr).mono_set hsub)
        ((hint_one.mono_set hsub).const_mul _) measurableSet_Ici ?_
      intro lam hlam
      have hlam_ge : m + 2 * ε ≤ lam := hlam
      unfold yukawaKernel
      have hexp_split : Real.exp (-lam * r) = Real.exp (-lam * (r - 1)) * Real.exp (-lam * 1) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_le : Real.exp (-lam * (r - 1)) ≤ Real.exp (-(m + 2 * ε) * (r - 1)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [hexp_split]
      have h4pi : 0 < 4 * Real.pi := by positivity
      calc Real.exp (-lam * (r - 1)) * Real.exp (-lam * 1) / (4 * Real.pi * r)
          = (Real.exp (-lam * (r - 1)) / r) * (Real.exp (-lam * 1) / (4 * Real.pi * 1)) := by
            field_simp [ne_of_gt h4pi, ne_of_gt hr_pos]
        _ ≤ (Real.exp (-(m + 2 * ε) * (r - 1)) / r) * (Real.exp (-lam * 1) / (4 * Real.pi * 1)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact div_le_div_of_nonneg_right hexp_le (le_of_lt hr_pos)
    rw [MeasureTheory.integral_const_mul] at hmono
    have hexp_dom : Real.exp (-(m + 2 * ε) * (r - 1)) ≤
        Real.exp (m + 2 * ε) * Real.exp (-(m + ε) * r) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc (∫ lam in Set.Ici (m + 2 * ε), yukawaKernel r lam ∂σ)
        ≤ (Real.exp (-(m + 2 * ε) * (r - 1)) / r) * I1 := hmono
      _ ≤ (Real.exp (m + 2 * ε) * Real.exp (-(m + ε) * r) / r) * I1 := by
          apply mul_le_mul_of_nonneg_right _ hI1_nonneg
          exact div_le_div_of_nonneg_right hexp_dom (le_of_lt hr_pos)
      _ = C * (Real.exp (-(m + ε) * r) / r) := by rw [hC_def]; ring
  -- Part 4: Exact residue recovery `4π r e^{m r} C_X(r) → (σ {m}).toReal`
  have hres_tendsto :
      Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r)
        atTop (nhds (σ {m}).toReal) := by
    have hupper : Tendsto (fun r : ℝ => 4 * Real.pi * C * Real.exp (-ε * r)) atTop (nhds 0) := by
      have hexp : Tendsto (fun r : ℝ => Real.exp (-ε * r)) atTop (nhds 0) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hε)).congr
          (fun r => by simp [neg_mul])
      simpa using hexp.const_mul (4 * Real.pi * C)
    have hdiff :
        Tendsto (fun r : ℝ => 4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r - (σ {m}).toReal)
          atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
      have hr_pos : 0 < r := by linarith
      have h4pi : 0 < 4 * Real.pi := by positivity
      have hfac_pos : 0 < 4 * Real.pi * r * Real.exp (m * r) := by positivity
      have hident : 4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r - (σ {m}).toReal =
          4 * Real.pi * r * Real.exp (m * r) *
            (kallenLehmannCov σ m r - (σ {m}).toReal * yukawaKernel r m) := by
        unfold yukawaKernel
        have hexp_cancel : Real.exp (m * r) * Real.exp (-m * r) = 1 := by
          rw [← Real.exp_add]; simp
        have hterm : (4 * Real.pi * r * Real.exp (m * r)) *
            ((σ {m}).toReal * (Real.exp (-m * r) / (4 * Real.pi * r))) = (σ {m}).toReal := by
          calc (4 * Real.pi * r * Real.exp (m * r)) *
                  ((σ {m}).toReal * (Real.exp (-m * r) / (4 * Real.pi * r)))
              = (σ {m}).toReal * (Real.exp (m * r) * Real.exp (-m * r)) := by
                field_simp [ne_of_gt h4pi, ne_of_gt hr_pos]
            _ = (σ {m}).toReal := by rw [hexp_cancel, mul_one]
        linarith
      rw [Real.norm_eq_abs, hident, abs_mul, abs_of_pos hfac_pos]
      calc 4 * Real.pi * r * Real.exp (m * r) *
              |kallenLehmannCov σ m r - (σ {m}).toReal * yukawaKernel r m|
          ≤ 4 * Real.pi * r * Real.exp (m * r) * (C * (Real.exp (-(m + ε) * r) / r)) :=
            mul_le_mul_of_nonneg_left (hrem r hr) (le_of_lt hfac_pos)
        _ = 4 * Real.pi * C * (Real.exp (m * r) * Real.exp (-(m + ε) * r)) := by
            field_simp [ne_of_gt hr_pos]
        _ = 4 * Real.pi * C * Real.exp (-ε * r) := by
            rw [← Real.exp_add]; congr 2; ring
    simpa using hdiff.add_const (σ {m}).toReal
  -- Part 5: Strict positivity & logarithmic mass-gap recovery when `(σ {m}).toReal > 0`
  have hgap_rec : 0 < (σ {m}).toReal →
      (∀ r : ℝ, 1 ≤ r → 0 < kallenLehmannCov σ m r) ∧
      Tendsto (fun r : ℝ => -(1 / r) * Real.log (4 * Real.pi * r * kallenLehmannCov σ m r))
        atTop (nhds m) := by
    intro hZpos
    have hcov_pos : ∀ r : ℝ, 1 ≤ r → 0 < kallenLehmannCov σ m r := by
      intro r hr
      have hyuk_pos : 0 < yukawaKernel r m := by unfold yukawaKernel; positivity
      exact lt_of_lt_of_le (mul_pos hZpos hyuk_pos) (hpart1 r hr).2
    refine ⟨hcov_pos, ?_⟩
    have hlog_res :
        Tendsto (fun r : ℝ => Real.log (4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r))
          atTop (nhds (Real.log (σ {m}).toReal)) :=
      (Real.continuousAt_log (ne_of_gt hZpos)).tendsto.comp hres_tendsto
    have hdiv_zero :
        Tendsto (fun r : ℝ =>
          -(1 / r) * Real.log (4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r))
          atTop (nhds 0) := by
      have hinv : Tendsto (fun r : ℝ => -(1 / r)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id).neg
      simpa using hinv.mul hlog_res
    have hm_tendsto :
        Tendsto (fun r : ℝ =>
          m + -(1 / r) * Real.log (4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r))
          atTop (nhds m) := by
      simpa using hdiv_zero.const_add m
    refine hm_tendsto.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := by linarith
    have hcov_p : 0 < kallenLehmannCov σ m r := hcov_pos r hr
    have h4pir_pos : 0 < 4 * Real.pi * r * kallenLehmannCov σ m r := by positivity
    have hrearr : 4 * Real.pi * r * Real.exp (m * r) * kallenLehmannCov σ m r =
        Real.exp (m * r) * (4 * Real.pi * r * kallenLehmannCov σ m r) := by ring
    rw [hrearr, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt h4pir_pos), Real.log_exp]
    field_simp [ne_of_gt hr_pos]
    ring
  exact ⟨hpart1, hpart2, ⟨C, hC_nonneg, hrem⟩, hres_tendsto, hgap_rec⟩

/-! ### `#81`: Theorem 2.1 → Section 5.1 OS Linear-Growth Bridge & Cumulant Non-Gaussianity -/

/-- Section 2 → Section 5.1 bridge (`PROVED GIVEN BulkScalingSystem` for clause 1; standalone
cumulant shift-invariance and Gaussian-Wick obstruction for clause 2):
1. Invokes `bulk_scaling_limit_proof` (Theorem 2.1) on `B : BulkScalingSystem reg seq PhysSpace`
 to obtain the limiting law `X` satisfying proxy `(2.1)`, converts quadratic homogeneity of
 `B.proxyKernelInt` into a sub-Gaussian MGF bound, and chains `#71`
 (`sec5_subgaussian_lq_and_holder_schwinger`) with `#29` (`linear_growth_factorial_bound`) to
 discharge BOTH `MainTheoremSystem.schwinger_holder_bound` and `os_reconstruction`'s factorial
 linear-growth bound `C1^j √(j!) ∏ schwartzSemi (fs i)`.
2. Proves exact algebraic reduction of the raw-moment fourth cumulant to centered moments
 `c₄ - 3 c₂²`, exact shift invariance under `Y ↦ Y + a`, and that the Gaussian Wick identity
 `c₄ = 3 c₂²` forces the fourth cumulant to vanish. -/
theorem sec2_to_sec5_schwinger_linear_growth_and_cumulant_proof
    {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    (B : BulkScalingSystem reg seq PhysSpace)
    (smulTest : ℝ → B.Test → B.Test)
    (schwartzSemi : B.Test → ℝ) (C_semi C_mean : ℝ)
    (hC_semi : 0 < C_semi) (hC_mean : 0 ≤ C_mean)
    (hsemi_nn : ∀ f, 0 ≤ schwartzSemi f)
    (hproxy_nn : ∀ f, 0 ≤ B.proxyKernelInt f)
    (hproxy_homog : ∀ (t : ℝ) (f : B.Test),
      B.proxyKernelInt (smulTest t f) = t ^ 2 * B.proxyKernelInt f)
    (hproxy_le : ∀ f, B.proxyKernelInt f ≤ C_semi ^ 2 * (schwartzSemi f) ^ 2)
    (hprob_real : ∀ X : B.LimitLaw,
      (∀ f : B.Test, Tendsto (fun k => B.charFn_R k f) atTop (nhds (B.lawCharFn X f))) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (_ : MeasureTheory.IsProbabilityMeasure μ) (field : B.Test → Ω → ℝ),
        (∀ f, |B.meanLaw X f| ≤ C_mean * schwartzSemi f) ∧
        (∀ f, MeasureTheory.AEStronglyMeasurable (fun ω => field f ω - B.meanLaw X f) μ) ∧
        (∀ (f : B.Test) (t : ℝ),
          MeasureTheory.Integrable (fun ω => Real.exp (t * (field f ω - B.meanLaw X f))) μ ∧
          (∫ ω, Real.exp (t * (field f ω - B.meanLaw X f)) ∂μ) ≤
            Real.exp (B.logLaplace_lim (smulTest t f))) ∧
        (∀ (j : ℕ) (fs : Fin j → B.Test),
          B.lawMom X j fs = ∫ ω, (∏ i : Fin j, field (fs i) ω) ∂μ)) :
    (∃ X0 : B.LimitLaw,
      ∀ f : B.Test, Tendsto (fun k => B.charFn_R k f) atTop (nhds (B.lawCharFn X0 f))) ∧
    (∃ C_holder : ℝ, 0 < C_holder ∧
      ∀ X : B.LimitLaw,
        (∀ f : B.Test, Tendsto (fun k => B.charFn_R k f) atTop (nhds (B.lawCharFn X f))) →
        ∀ (j : ℕ) (fs : Fin j → B.Test),
          |B.lawMom X j fs| ≤
            (C_holder * Real.sqrt ((j : ℝ) + 1)) ^ j * ∏ i : Fin j, schwartzSemi (fs i)) ∧
    (∃ C1 : ℝ, 0 < C1 ∧
      ∀ X : B.LimitLaw,
        (∀ f : B.Test, Tendsto (fun k => B.charFn_R k f) atTop (nhds (B.lawCharFn X f))) →
        ∀ (j : ℕ) (fs : Fin j → B.Test),
          |B.lawMom X j fs| ≤
            C1 ^ j * Real.sqrt (Nat.factorial j : ℝ) * ∏ i : Fin j, schwartzSemi (fs i)) ∧
    (∀ m1 m2 m3 m4 a : ℝ,
      let κ4 (x1 x2 x3 x4 : ℝ) := x4 - 4 * x3 * x1 - 3 * x2 ^ 2 + 12 * x2 * x1 ^ 2 - 6 * x1 ^ 4
      let c2 := m2 - m1 ^ 2
      let c4 := m4 - 4 * m3 * m1 + 6 * m2 * m1 ^ 2 - 3 * m1 ^ 4
      κ4 m1 m2 m3 m4 = c4 - 3 * c2 ^ 2 ∧
      κ4 (m1 + a) (m2 + 2 * a * m1 + a ^ 2)
         (m3 + 3 * a * m2 + 3 * a ^ 2 * m1 + a ^ 3)
         (m4 + 4 * a * m3 + 6 * a ^ 2 * m2 + 4 * a ^ 3 * m1 + a ^ 4) = κ4 m1 m2 m3 m4 ∧
      (c4 = 3 * c2 ^ 2 → κ4 m1 m2 m3 m4 = 0)) := by
  -- Part 1: Invoke Theorem 2.1 (`bulk_scaling_limit_proof B`) once for `X0` and uniform proxy (2.1).
  obtain ⟨⟨X0, hX0_char_eucl, _, _, _⟩, _, _, hX_proxy, _⟩ := bulk_scaling_limit_proof B
  set C0 : ℝ := max (C_mean + 1) (Real.sqrt (2 * B.C_proxy) * C_semi) with hC0_def
  have hC0_pos : 0 < C0 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hC0_nn : 0 ≤ C0 := le_of_lt hC0_pos
  set C_holder : ℝ := 3 * C0 with hCh_def
  have hCh_pos : 0 < C_holder := by positivity
  have hholder : ∀ X : B.LimitLaw,
      (∀ f : B.Test, Tendsto (fun k => B.charFn_R k f) atTop (nhds (B.lawCharFn X f))) →
      ∀ (j : ℕ) (fs : Fin j → B.Test),
        |B.lawMom X j fs| ≤
          (C_holder * Real.sqrt ((j : ℝ) + 1)) ^ j * ∏ i : Fin j, schwartzSemi (fs i) := by
    intro X hX_char j fs
    obtain ⟨Ω, _, μ, _, field, hmean_le, hmeas, hmgf, hmom⟩ := hprob_real X hX_char
    let Y : Fin j → Ω → ℝ := fun i ω => field (fs i) ω - B.meanLaw X (fs i)
    let m_v : Fin j → ℝ := fun i => B.meanLaw X (fs i)
    let σ_v : Fin j → ℝ := fun i => Real.sqrt (2 * B.C_proxy * B.proxyKernelInt (fs i))
    let p_v : Fin j → ℝ := fun i => schwartzSemi (fs i)
    have hsub := sec5_subgaussian_lq_and_holder_schwinger_proof.{0, 0}.2 μ j Y m_v σ_v p_v C0 hC0_nn
      (fun i => hsemi_nn (fs i))
      (fun i => Real.sqrt_nonneg _)
      (fun i => le_trans (hmean_le (fs i))
        (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) (hsemi_nn (fs i))))
      (fun i => by
        have hle1 : 2 * B.C_proxy * B.proxyKernelInt (fs i) ≤
            (Real.sqrt (2 * B.C_proxy) * C_semi * schwartzSemi (fs i)) ^ 2 := by
          have hsq_p : (Real.sqrt (2 * B.C_proxy)) ^ 2 = 2 * B.C_proxy :=
            Real.sq_sqrt (by nlinarith [B.C_proxy_nonneg])
          calc 2 * B.C_proxy * B.proxyKernelInt (fs i)
              ≤ (2 * B.C_proxy) * (C_semi ^ 2 * (schwartzSemi (fs i)) ^ 2) :=
                mul_le_mul_of_nonneg_left (hproxy_le (fs i)) (by nlinarith [B.C_proxy_nonneg])
            _ = (Real.sqrt (2 * B.C_proxy) * C_semi * schwartzSemi (fs i)) ^ 2 := by
                rw [mul_pow, mul_pow, hsq_p]; ring
        have hrt : σ_v i ≤ Real.sqrt (2 * B.C_proxy) * C_semi * schwartzSemi (fs i) := by
          calc σ_v i
              ≤ Real.sqrt ((Real.sqrt (2 * B.C_proxy) * C_semi * schwartzSemi (fs i)) ^ 2) :=
                Real.sqrt_le_sqrt hle1
            _ = Real.sqrt (2 * B.C_proxy) * C_semi * schwartzSemi (fs i) :=
                Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hC_semi))
                  (hsemi_nn (fs i)))
        exact le_trans hrt (mul_le_mul_of_nonneg_right (le_max_right _ _) (hsemi_nn (fs i))))
      (fun i => hmeas (fs i))
      (fun i t => by
        refine ⟨(hmgf (fs i) t).1, ?_⟩
        have h1 := (hmgf (fs i) t).2
        have h2 : B.logLaplace_lim (smulTest t (fs i)) ≤
            B.C_proxy * B.proxyKernelInt (smulTest t (fs i)) := hX_proxy (smulTest t (fs i))
        have h3 : B.C_proxy * B.proxyKernelInt (smulTest t (fs i)) =
            (1 / 2 : ℝ) * (σ_v i) ^ 2 * t ^ 2 := by
          rw [hproxy_homog t (fs i)]
          have hsq : (σ_v i) ^ 2 = 2 * B.C_proxy * B.proxyKernelInt (fs i) :=
            Real.sq_sqrt (mul_nonneg (by nlinarith [B.C_proxy_nonneg]) (hproxy_nn (fs i)))
          rw [hsq]; ring
        exact le_trans h1 (Real.exp_le_exp.mpr (h3 ▸ h2)))
    have hfield_eq : (fun ω => ∏ i : Fin j, field (fs i) ω) =
        (fun ω => ∏ i : Fin j, (Y i ω + m_v i)) := by
      ext ω; refine Finset.prod_congr rfl fun i _ => ?_; simp [Y, m_v]
    rw [hmom j fs, hfield_eq]
    exact hsub.2
  obtain ⟨C1, hC1_pos, hC1_bound⟩ := linear_growth_factorial_bound C_holder hCh_pos
  refine ⟨⟨X0, fun f => (hX0_char_eucl f).1⟩, ⟨C_holder, hCh_pos, hholder⟩,
    ⟨C1, hC1_pos, fun X hX_char j fs => ?_⟩, fun m1 m2 m3 m4 a => ⟨by ring, by ring, fun h => by linarith⟩⟩
  calc |B.lawMom X j fs|
      ≤ (C_holder * Real.sqrt ((j : ℝ) + 1)) ^ j * ∏ i : Fin j, schwartzSemi (fs i) :=
        hholder X hX_char j fs
    _ ≤ (C1 ^ j * Real.sqrt (Nat.factorial j : ℝ)) * ∏ i : Fin j, schwartzSemi (fs i) :=
        mul_le_mul_of_nonneg_right (hC1_bound j)
          (Finset.prod_nonneg fun i _ => hsemi_nn (fs i))
    _ = C1 ^ j * Real.sqrt (Nat.factorial j : ℝ) * ∏ i : Fin j, schwartzSemi (fs i) := by ring

/-! ### `#82`: Section 3.3 Finite-Ising Lipschitz Pin Oscillation & Non-Monotone Config Bayes Bound -/

private lemma condExpect_add {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (U : Finset V) (τ : SpinConfig U) (f g : SpinConfig V → ℝ) :
    M.condExpect U τ (fun σ => f σ + g σ) = M.condExpect U τ f + M.condExpect U τ g := by
  unfold FiniteIsingModel.condExpect
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun σ _ => by ring

private lemma condExpect_sub {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (U : Finset V) (τ : SpinConfig U) (f g : SpinConfig V → ℝ) :
    M.condExpect U τ (fun σ => f σ - g σ) = M.condExpect U τ f - M.condExpect U τ g := by
  unfold FiniteIsingModel.condExpect
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun σ _ => by ring

private lemma condExpect_const_mul {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (U : Finset V) (τ : SpinConfig U) (c : ℝ) (f : SpinConfig V → ℝ) :
    M.condExpect U τ (fun σ => c * f σ) = c * M.condExpect U τ f := by
  unfold FiniteIsingModel.condExpect
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun σ _ => by ring

private lemma pinConfigs_nonempty_local {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (τ : SpinConfig U) : (pinConfigs U τ).Nonempty := by
  refine ⟨fun v => if hv : v ∈ U then τ ⟨v, hv⟩ else false, ?_⟩
  rw [pinConfigs, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, fun v => by simp [v.2]⟩

private lemma condExpect_sum {V ι : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (U : Finset V) (τ : SpinConfig U) (s : Finset ι)
    (f : ι → SpinConfig V → ℝ) :
    M.condExpect U τ (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, M.condExpect U τ (f i) := by
  unfold FiniteIsingModel.condExpect
  rw [← Finset.sum_div]
  congr 1
  calc ∑ σ ∈ pinConfigs U τ, M.weight σ * ∑ i ∈ s, f i σ
      = ∑ σ ∈ pinConfigs U τ, ∑ i ∈ s, M.weight σ * f i σ :=
        Finset.sum_congr rfl fun σ _ => Finset.mul_sum s _ _
    _ = ∑ i ∈ s, ∑ σ ∈ pinConfigs U τ, M.weight σ * f i σ := Finset.sum_comm

private lemma expect_eq_sum_pin_condExpect {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (U : Finset V) (f : SpinConfig V → ℝ) :
    M.expect f = ∑ τ : SpinConfig U, (∑ σ ∈ pinConfigs U τ, M.prob σ) * M.condExpect U τ f := by
  have hterm : ∀ τ : SpinConfig U,
      (∑ σ ∈ pinConfigs U τ, M.prob σ) * M.condExpect U τ f =
        ∑ σ ∈ pinConfigs U τ, M.prob σ * f σ := by
    intro τ
    have hZτ_pos : 0 < ∑ σ ∈ pinConfigs U τ, M.weight σ :=
      Finset.sum_pos (fun σ _ => Real.exp_pos _) (pinConfigs_nonempty_local U τ)
    unfold FiniteIsingModel.prob FiniteIsingModel.condExpect
    rw [← Finset.sum_div, div_mul_div_comm, mul_comm (∑ σ ∈ pinConfigs U τ, M.weight σ),
        mul_div_mul_right _ _ (ne_of_gt hZτ_pos), Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => by ring
  simp_rw [hterm]
  unfold FiniteIsingModel.expect
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (SpinConfig U)))
    (g := fun (σ : SpinConfig V) (v : U) => σ v.1) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext σ; simp [pinConfigs, funext_iff]

private lemma expect_between_pin_extrema {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (U : Finset V) (g : SpinConfig V → ℝ) (hg : Monotone g) :
    M.condExpect U (fun _ => false) g ≤ M.expect g ∧
    M.expect g ≤ M.condExpect U (fun _ => true) g := by
  have hZpos : 0 < M.partFn :=
    Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  have hp_nn : ∀ τ : SpinConfig U, 0 ≤ ∑ σ ∈ pinConfigs U τ, M.prob σ := fun τ =>
    Finset.sum_nonneg fun σ _ => div_nonneg (Real.exp_pos _).le hZpos.le
  have hsum1 : ∑ τ : SpinConfig U, ∑ σ ∈ pinConfigs U τ, M.prob σ = 1 := by
    have h1 := expect_eq_sum_pin_condExpect M U (fun _ => (1 : ℝ))
    have hce1 : ∀ τ : SpinConfig U, M.condExpect U τ (fun _ => (1 : ℝ)) = 1 := by
      intro τ; unfold FiniteIsingModel.condExpect
      have hZτ_pos : 0 < ∑ σ ∈ pinConfigs U τ, M.weight σ :=
        Finset.sum_pos (fun σ _ => Real.exp_pos _) (pinConfigs_nonempty_local U τ)
      simp [ne_of_gt hZτ_pos]
    simp_rw [hce1, mul_one] at h1
    rw [← h1]
    unfold FiniteIsingModel.expect FiniteIsingModel.prob
    simp only [mul_one, ← Finset.sum_div]
    exact div_self (ne_of_gt hZpos)
  rw [expect_eq_sum_pin_condExpect M U g]
  constructor
  · calc M.condExpect U (fun _ => false) g
        = ∑ τ : SpinConfig U, (∑ σ ∈ pinConfigs U τ, M.prob σ) * M.condExpect U (fun _ => false) g := by
          rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ ∑ τ : SpinConfig U, (∑ σ ∈ pinConfigs U τ, M.prob σ) * M.condExpect U τ g :=
          Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left
            (condExpect_monotone_in_pin M g hg U (fun _ => false) τ (fun v => Bool.false_le _))
            (hp_nn τ)
  · calc ∑ τ : SpinConfig U, (∑ σ ∈ pinConfigs U τ, M.prob σ) * M.condExpect U τ g
        ≤ ∑ τ : SpinConfig U, (∑ σ ∈ pinConfigs U τ, M.prob σ) * M.condExpect U (fun _ => true) g :=
          Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left
            (condExpect_monotone_in_pin M g hg U τ (fun _ => true) (fun v => Bool.le_true _))
            (hp_nn τ)
      _ = M.condExpect U (fun _ => true) g := by rw [← Finset.sum_mul, hsum1, one_mul]

/-- Section 3.3 (`P500–565`) finite ferromagnetic Ising Lipschitz pin oscillation, arbitrary-`τ`
configuration Bayes bound, rare-event-free extremal-assignment bound (`P549–562`, `PaperInterfaces:269–271`),
and DLR two-shell contraction: on ANY `FiniteIsingModel V` and disjoint `B, U ⊆ V`,
1. Any coordinatewise Lipschitz `f` (`|f σ₂ - f σ₁| ≤ ∑_{v ∈ B} a_v (σ₂(v) - σ₁(v))` for `σ₁ ≤ σ₂`)
 splits into monotone `L ± f`, yielding BOTH `|E[f | σ_U = τ₁] - E[f | σ_U = τ₂]|` and
 `|E[f | σ_U = τ] - E[f]|` bounded by `∑_{v ∈ B} a_v · D(σ_v, U)`.
2. Specializing to any configuration indicator `1_{σ_B = i}` (`a_v = 1/2`) bounds
 `|P(σ_B = i | σ_U = τ) - P(σ_B = i)| ≤ (1/2) ∑_{v ∈ B} D(σ_v, U)` and the arbitrary-`τ` ratio
 `|P(σ_B = i, σ_U = τ) / (P(σ_B = i) P(σ_U = τ)) - 1| ≤ ((1/2) ∑_{v ∈ B} D(σ_v, U)) / P(σ_B = i)`.
3. For extremal `U`-assignments `e : Bool`, applying monotone pin sandwiching on pin set `B` to
 the increasing observable `W_e = sign(e) 1_{U = e} / P(U = e)` yields the exact rare-event-free
 relative bound `|P(σ_B = i, σ_U = e) / (P(σ_B = i) P(σ_U = e)) - 1| ≤ D(W_e, B)` (with NO
 division by `P(σ_B = i)`!).
4. Across any separating coupling shell `S` (`Disjoint B S`, `Disjoint S U`, `hsep`), every
 single-spin `D(σ_v, U)` contracts through `S` via `#55`'s DLR TV-pin contraction. -/
theorem finite_ising_lipschitz_pin_osc_and_config_bayes_proof
    {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (B U : Finset V)
    (f : SpinConfig V → ℝ) (a : V → ℝ) (ha_nn : ∀ v ∈ B, 0 ≤ a v)
    (hlip : ∀ σ₁ σ₂ : SpinConfig V, σ₁ ≤ σ₂ →
      |f σ₂ - f σ₁| ≤ ∑ v ∈ B, a v * (spinVal (σ₂ v) - spinVal (σ₁ v))) :
    (∀ τ₁ τ₂ : SpinConfig U,
      |M.condExpect U τ₁ f - M.condExpect U τ₂ f| ≤
        ∑ v ∈ B, a v * M.pinOsc (fun σ => spinVal (σ v)) U) ∧
    (∀ τ : SpinConfig U,
      |M.condExpect U τ f - M.expect f| ≤
        ∑ v ∈ B, a v * M.pinOsc (fun σ => spinVal (σ v)) U) ∧
    (∀ (i : SpinConfig B) (τ : SpinConfig U),
      let indB : SpinConfig V → ℝ := fun σ => if ∀ v : B, σ v.1 = i v then 1 else 0
      let pU : ℝ := ∑ σ ∈ pinConfigs U τ, M.prob σ
      |M.condExpect U τ indB - M.expect indB| ≤
        (1 / 2 : ℝ) * ∑ v ∈ B, M.pinOsc (fun σ => spinVal (σ v)) U ∧
      |M.jointMarginalProb B U i τ / (M.expect indB * pU) - 1| ≤
        ((1 / 2 : ℝ) * ∑ v ∈ B, M.pinOsc (fun σ => spinVal (σ v)) U) / M.expect indB) ∧
    (∀ (i : SpinConfig B) (e : Bool),
      let pB : ℝ := ∑ σ ∈ pinConfigs B i, M.prob σ
      let pUe : ℝ := ∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ
      let W : SpinConfig V → ℝ :=
        fun σ => spinVal e * (if ∀ u : U, σ u.1 = e then 1 else 0) / pUe
      |M.jointMarginalProb B U i (fun _ => e) / (pB * pUe) - 1| ≤ M.pinOsc W B) ∧
    (∀ (S : Finset V), Disjoint B S → Disjoint B U → Disjoint S U →
      (∀ x ∈ B, ∀ y : V, y ∉ B ∪ S → M.J x y = 0) →
      ∑ v ∈ B, a v * M.pinOsc (fun σ => spinVal (σ v)) U ≤
        ((1 / 2 : ℝ) * ∑ τS : SpinConfig S,
          |M.condShellProb S U (fun _ => true) τS - M.condShellProb S U (fun _ => false) τS|) *
          ∑ v ∈ B, a v * M.pinOsc (fun σ => spinVal (σ v)) S) := by
  have hlip_bounds : ∀ (g : SpinConfig V → ℝ) (b : V → ℝ),
      (∀ σ₁ σ₂ : SpinConfig V, σ₁ ≤ σ₂ →
        |g σ₂ - g σ₁| ≤ ∑ v ∈ B, b v * (spinVal (σ₂ v) - spinVal (σ₁ v))) →
      (∀ τ₁ τ₂ : SpinConfig U,
        |M.condExpect U τ₁ g - M.condExpect U τ₂ g| ≤
          ∑ v ∈ B, b v * M.pinOsc (fun σ => spinVal (σ v)) U) ∧
      (∀ τ : SpinConfig U,
        |M.condExpect U τ g - M.expect g| ≤
          ∑ v ∈ B, b v * M.pinOsc (fun σ => spinVal (σ v)) U) := by
    intro g b hglip
    let L : SpinConfig V → ℝ := fun σ => ∑ v ∈ B, b v * spinVal (σ v)
    let gp : SpinConfig V → ℝ := fun σ => L σ + g σ
    let gm : SpinConfig V → ℝ := fun σ => L σ - g σ
    have hL_diff : ∀ σ₁ σ₂, L σ₂ - L σ₁ = ∑ v ∈ B, b v * (spinVal (σ₂ v) - spinVal (σ₁ v)) := by
      intro σ₁ σ₂; dsimp [L]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hgp_mono : Monotone gp := by
      intro σ₁ σ₂ hle
      have habs := hglip σ₁ σ₂ hle
      rw [← hL_diff σ₁ σ₂] at habs
      have h1 := (abs_le.mp habs).1
      dsimp [gp]; linarith
    have hgm_mono : Monotone gm := by
      intro σ₁ σ₂ hle
      have habs := hglip σ₁ σ₂ hle
      rw [← hL_diff σ₁ σ₂] at habs
      have h2 := (abs_le.mp habs).2
      dsimp [gm]; linarith
    have hpin_sum : (1 / 2 : ℝ) * (M.pinOsc gp U + M.pinOsc gm U) =
        ∑ v ∈ B, b v * M.pinOsc (fun σ => spinVal (σ v)) U := by
      unfold FiniteIsingModel.pinOsc
      have h1 : M.condExpect U (fun _ => true) gp + M.condExpect U (fun _ => true) gm =
          2 * M.condExpect U (fun _ => true) L := by
        rw [← condExpect_add, ← condExpect_const_mul]
        congr 1; ext σ; dsimp [gp, gm]; ring
      have h2 : M.condExpect U (fun _ => false) gp + M.condExpect U (fun _ => false) gm =
          2 * M.condExpect U (fun _ => false) L := by
        rw [← condExpect_add, ← condExpect_const_mul]
        congr 1; ext σ; dsimp [gp, gm]; ring
      have hL_pin : M.condExpect U (fun _ => true) L - M.condExpect U (fun _ => false) L =
          ∑ v ∈ B, b v * (M.condExpect U (fun _ => true) (fun σ => spinVal (σ v)) -
            M.condExpect U (fun _ => false) (fun σ => spinVal (σ v))) := by
        dsimp [L]
        rw [condExpect_sum, condExpect_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => by
          rw [condExpect_const_mul, condExpect_const_mul]; ring
      linarith
    have hfg_ce : ∀ τ, M.condExpect U τ g =
        (1 / 2 : ℝ) * (M.condExpect U τ gp - M.condExpect U τ gm) := by
      intro τ
      rw [← condExpect_sub, ← condExpect_const_mul]
      congr 1; ext σ; dsimp [gp, gm]; ring
    have hfg_ex : M.expect g = (1 / 2 : ℝ) * (M.expect gp - M.expect gm) := by
      unfold FiniteIsingModel.expect
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by dsimp [gp, gm]; ring
    constructor
    · intro τ₁ τ₂
      have hp1 := condExpect_monotone_in_pin M gp hgp_mono U (fun _ => false) τ₁ (fun v => Bool.false_le _)
      have hp2 := condExpect_monotone_in_pin M gp hgp_mono U τ₁ (fun _ => true) (fun v => Bool.le_true _)
      have hp3 := condExpect_monotone_in_pin M gp hgp_mono U (fun _ => false) τ₂ (fun v => Bool.false_le _)
      have hp4 := condExpect_monotone_in_pin M gp hgp_mono U τ₂ (fun _ => true) (fun v => Bool.le_true _)
      have hm1 := condExpect_monotone_in_pin M gm hgm_mono U (fun _ => false) τ₁ (fun v => Bool.false_le _)
      have hm2 := condExpect_monotone_in_pin M gm hgm_mono U τ₁ (fun _ => true) (fun v => Bool.le_true _)
      have hm3 := condExpect_monotone_in_pin M gm hgm_mono U (fun _ => false) τ₂ (fun v => Bool.false_le _)
      have hm4 := condExpect_monotone_in_pin M gm hgm_mono U τ₂ (fun _ => true) (fun v => Bool.le_true _)
      rw [hfg_ce τ₁, hfg_ce τ₂, ← hpin_sum]
      unfold FiniteIsingModel.pinOsc
      rw [abs_le]; constructor <;> linarith
    · intro τ
      have hp1 := condExpect_monotone_in_pin M gp hgp_mono U (fun _ => false) τ (fun v => Bool.false_le _)
      have hp2 := condExpect_monotone_in_pin M gp hgp_mono U τ (fun _ => true) (fun v => Bool.le_true _)
      have hpE := expect_between_pin_extrema M U gp hgp_mono
      have hm1 := condExpect_monotone_in_pin M gm hgm_mono U (fun _ => false) τ (fun v => Bool.false_le _)
      have hm2 := condExpect_monotone_in_pin M gm hgm_mono U τ (fun _ => true) (fun v => Bool.le_true _)
      have hmE := expect_between_pin_extrema M U gm hgm_mono
      rw [hfg_ce τ, hfg_ex, ← hpin_sum]
      unfold FiniteIsingModel.pinOsc
      rw [abs_le]; constructor <;> linarith
  have hf_bounds := hlip_bounds f a hlip
  refine ⟨hf_bounds.1, hf_bounds.2, ?_, ?_, ?_⟩
  · -- Part 3: Configuration indicator specialization (`a_v = 1/2`) & arbitrary-`τ` Bayes ratio
    intro i τ
    let indB : SpinConfig V → ℝ := fun σ => if ∀ v : B, σ v.1 = i v then 1 else 0
    have hind_lip : ∀ σ₁ σ₂ : SpinConfig V, σ₁ ≤ σ₂ →
        |indB σ₂ - indB σ₁| ≤ ∑ v ∈ B, (1 / 2 : ℝ) * (spinVal (σ₂ v) - spinVal (σ₁ v)) := by
      intro σ₁ σ₂ hle
      have hterm_nn : ∀ v ∈ B, 0 ≤ (1 / 2 : ℝ) * (spinVal (σ₂ v) - spinVal (σ₁ v)) := by
        intro v _
        have hv : σ₁ v ≤ σ₂ v := hle v
        revert hv
        cases σ₁ v <;> cases σ₂ v <;> simp [spinVal]
      by_cases heq : ∀ v : B, σ₁ v.1 = σ₂ v.1
      · have hsame : indB σ₂ = indB σ₁ := by
          dsimp [indB]
          have hiff : (∀ v : B, σ₂ v.1 = i v) ↔ (∀ v : B, σ₁ v.1 = i v) :=
            ⟨fun h v => (heq v).trans (h v), fun h v => (heq v).symm.trans (h v)⟩
          rw [if_congr hiff rfl rfl]
        rw [hsame, sub_self, abs_zero]
        exact Finset.sum_nonneg hterm_nn
      · push Not at heq
        obtain ⟨v0, hv0_ne⟩ := heq
        have hv0_le : σ₁ v0.1 ≤ σ₂ v0.1 := hle v0.1
        have hv0_term : (1 / 2 : ℝ) * (spinVal (σ₂ v0.1) - spinVal (σ₁ v0.1)) = 1 := by
          cases h1 : σ₁ v0.1 <;> cases h2 : σ₂ v0.1
          · exact absurd (h1.trans h2.symm) hv0_ne
          · simp [spinVal]; norm_num
          · rw [h1, h2] at hv0_le; exact absurd hv0_le (by decide)
          · exact absurd (h1.trans h2.symm) hv0_ne
        have hsum_ge1 : (1 : ℝ) ≤ ∑ v ∈ B, (1 / 2 : ℝ) * (spinVal (σ₂ v) - spinVal (σ₁ v)) :=
          le_trans (le_of_eq hv0_term.symm) (Finset.single_le_sum hterm_nn v0.2)
        have habs_le1 : |indB σ₂ - indB σ₁| ≤ 1 := by
          dsimp [indB]; split_ifs <;> norm_num
        exact le_trans habs_le1 hsum_ge1
    have hind_ce := (hlip_bounds indB (fun _ => (1 / 2 : ℝ)) hind_lip).2 τ
    rw [← Finset.mul_sum] at hind_ce
    refine ⟨hind_ce, ?_⟩
    have hZpos : 0 < M.partFn :=
      Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
    have hZτ_pos : 0 < ∑ σ ∈ pinConfigs U τ, M.weight σ :=
      Finset.sum_pos (fun σ _ => Real.exp_pos _) (pinConfigs_nonempty_local U τ)
    have hpU_pos : 0 < ∑ σ ∈ pinConfigs U τ, M.prob σ := by
      unfold FiniteIsingModel.prob
      rw [← Finset.sum_div]
      exact div_pos hZτ_pos hZpos
    have hpB_pos : 0 < M.expect indB := by
      unfold FiniteIsingModel.expect
      have hmem_ex : ∃ σ0 : SpinConfig V, ∀ v : B, σ0 v.1 = i v :=
        ⟨fun v => if hv : v ∈ B then i ⟨v, hv⟩ else false, fun v => by simp [v.2]⟩
      obtain ⟨σ0, hσ0⟩ := hmem_ex
      have hind0 : indB σ0 = 1 := by dsimp [indB]; simp [hσ0]
      have hterm0 : 0 < M.prob σ0 * indB σ0 := by
        rw [hind0, mul_one]
        exact div_pos (Real.exp_pos _) hZpos
      have hle := Finset.single_le_sum (f := fun σ => M.prob σ * indB σ)
        (fun σ _ => by
          dsimp [indB]; split_ifs
          · rw [mul_one]; exact div_nonneg (Real.exp_pos _).le hZpos.le
          · rw [mul_zero])
        (Finset.mem_univ σ0)
      exact lt_of_lt_of_le hterm0 hle
    have hjoint_eq : M.jointMarginalProb B U i τ =
        (∑ σ ∈ pinConfigs U τ, M.prob σ) * M.condExpect U τ indB := by
      have h1 : (∑ σ ∈ pinConfigs U τ, M.prob σ) * M.condExpect U τ indB =
          ∑ σ ∈ pinConfigs U τ, M.prob σ * indB σ := by
        unfold FiniteIsingModel.prob FiniteIsingModel.condExpect
        rw [← Finset.sum_div, div_mul_div_comm, mul_comm (∑ σ ∈ pinConfigs U τ, M.weight σ),
            mul_div_mul_right _ _ (ne_of_gt hZτ_pos), Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => by ring
      rw [h1]
      have h2 : (∑ σ ∈ pinConfigs U τ, M.prob σ * indB σ) =
          ∑ σ ∈ (pinConfigs U τ).filter (fun σ => ∀ v : B, σ v.1 = i v), M.prob σ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => by
          dsimp [indB]; split_ifs <;> simp
      rw [h2]
      unfold FiniteIsingModel.jointMarginalProb
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext σ; simp [pinConfigs, and_comm]
    rw [hjoint_eq]
    have hratio : ((∑ σ ∈ pinConfigs U τ, M.prob σ) * M.condExpect U τ indB) /
        (M.expect indB * ∑ σ ∈ pinConfigs U τ, M.prob σ) - 1 =
        (M.condExpect U τ indB - M.expect indB) / M.expect indB := by
      field_simp [ne_of_gt hpU_pos, ne_of_gt hpB_pos]
    rw [hratio, abs_div, abs_of_pos hpB_pos]
    exact div_le_div_of_nonneg_right hind_ce hpB_pos.le
  · -- Part 4: Rare-event-free extremal-assignment bound `W = sign(e) 1_{U=e}/P(U=e)` on pin set `B`
    intro i e
    let pB : ℝ := ∑ σ ∈ pinConfigs B i, M.prob σ
    let pUe : ℝ := ∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ
    let indUe : SpinConfig V → ℝ := fun σ => if ∀ u : U, σ u.1 = e then 1 else 0
    let W : SpinConfig V → ℝ := fun σ => spinVal e * indUe σ / pUe
    have hZpos : 0 < M.partFn :=
      Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
    have hZBi_pos : 0 < ∑ σ ∈ pinConfigs B i, M.weight σ :=
      Finset.sum_pos (fun σ _ => Real.exp_pos _) (pinConfigs_nonempty_local B i)
    have hZUe_pos : 0 < ∑ σ ∈ pinConfigs U (fun _ => e), M.weight σ :=
      Finset.sum_pos (fun σ _ => Real.exp_pos _) (pinConfigs_nonempty_local U (fun _ => e))
    have hpB_pos : 0 < pB := by
      dsimp [pB]; unfold FiniteIsingModel.prob; rw [← Finset.sum_div]; exact div_pos hZBi_pos hZpos
    have hpUe_pos : 0 < pUe := by
      dsimp [pUe]; unfold FiniteIsingModel.prob; rw [← Finset.sum_div]; exact div_pos hZUe_pos hZpos
    have hW_mono : Monotone W := by
      intro σ₁ σ₂ hle
      dsimp [W, indUe]
      apply div_le_div_of_nonneg_right _ hpUe_pos.le
      cases e
      · -- `e = false`: `spinVal false = -1`, `1_{U = false}` is antitone, so `(-1) * 1_{U = false}` is monotone
        simp only [spinVal, Bool.false_eq_true, ↓reduceIte]
        split_ifs with h1 h2 h2
        · norm_num
        · norm_num
        · exfalso; apply h1; intro u
          have hu := hle u.1
          rw [h2 u] at hu
          cases hσ : σ₁ u.1
          · rfl
          · rw [hσ] at hu; exact Bool.noConfusion (le_antisymm hu (Bool.false_le _))
        · norm_num
      · -- `e = true`: `spinVal true = 1`, `1_{U = true}` is monotone
        simp only [spinVal, ↓reduceIte]
        split_ifs with h1 h2 h2
        · norm_num
        · exfalso; apply h2; intro u
          have hu := hle u.1
          rw [h1 u] at hu
          cases hσ : σ₂ u.1
          · rw [hσ] at hu; exact Bool.noConfusion (le_antisymm hu (Bool.false_le _))
          · rfl
        · norm_num
        · norm_num
    have hW_sand_i := condExpect_monotone_in_pin M W hW_mono B (fun _ => false) i (fun v => Bool.false_le _)
    have hW_sand_i2 := condExpect_monotone_in_pin M W hW_mono B i (fun _ => true) (fun v => Bool.le_true _)
    have hW_sand_E := expect_between_pin_extrema M B W hW_mono
    have hW_abs : |M.condExpect B i W - M.expect W| ≤ M.pinOsc W B := by
      unfold FiniteIsingModel.pinOsc; rw [abs_le]; constructor <;> linarith
    have hEW : M.expect W = spinVal e := by
      have h1 : M.expect W = (spinVal e / pUe) * M.expect indUe := by
        unfold FiniteIsingModel.expect
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by dsimp [W]; ring
      have h2 : M.expect indUe = pUe := by
        unfold FiniteIsingModel.expect
        rw [show (∑ σ : SpinConfig V, M.prob σ * indUe σ) =
            ∑ σ ∈ Finset.univ.filter (fun σ => ∀ u : U, σ u.1 = e), M.prob σ by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ _ => by dsimp [indUe]; split_ifs <;> simp]
        rfl
      rw [h1, h2]; field_simp [ne_of_gt hpUe_pos]
    have hceW : M.condExpect B i W = spinVal e * (M.jointMarginalProb B U i (fun _ => e) / (pB * pUe)) := by
      have hce_scale : M.condExpect B i W = (spinVal e / pUe) * M.condExpect B i indUe := by
        have : W = fun σ => (spinVal e / pUe) * indUe σ := by ext σ; dsimp [W]; ring
        rw [this, condExpect_const_mul]
      have hjointB : M.jointMarginalProb B U i (fun _ => e) = pB * M.condExpect B i indUe := by
        have h1 : pB * M.condExpect B i indUe = ∑ σ ∈ pinConfigs B i, M.prob σ * indUe σ := by
          dsimp [pB]; unfold FiniteIsingModel.prob FiniteIsingModel.condExpect
          rw [← Finset.sum_div, div_mul_div_comm, mul_comm (∑ σ ∈ pinConfigs B i, M.weight σ),
              mul_div_mul_right _ _ (ne_of_gt hZBi_pos), Finset.sum_div]
          refine Finset.sum_congr rfl fun σ _ => by ring
        rw [h1]
        have h2 : (∑ σ ∈ pinConfigs B i, M.prob σ * indUe σ) =
            ∑ σ ∈ (pinConfigs B i).filter (fun σ => ∀ u : U, σ u.1 = e), M.prob σ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ _ => by dsimp [indUe]; split_ifs <;> simp
        rw [h2]
        unfold FiniteIsingModel.jointMarginalProb
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext σ; simp [pinConfigs]
      rw [hce_scale, hjointB]; field_simp [ne_of_gt hpB_pos, ne_of_gt hpUe_pos]
    have hdiff_eq : |M.condExpect B i W - M.expect W| =
        |M.jointMarginalProb B U i (fun _ => e) / (pB * pUe) - 1| := by
      rw [hceW, hEW, show spinVal e * (M.jointMarginalProb B U i (fun _ => e) / (pB * pUe)) - spinVal e =
          spinVal e * (M.jointMarginalProb B U i (fun _ => e) / (pB * pUe) - 1) by ring, abs_mul]
      have habs_s : |spinVal e| = 1 := by cases e <;> simp [spinVal]
      rw [habs_s, one_mul]
    dsimp only
    rw [← hdiff_eq]
    exact hW_abs
  · -- Part 5: Two-shell DLR TV-pin contraction via `#55`
    intro S hBS hBU hSU hsep
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hmono_v : Monotone (fun σ : SpinConfig V => spinVal (σ v)) := by
      intro σ₁ σ₂ hle
      have hv_le : σ₁ v ≤ σ₂ v := hle v
      cases h1 : σ₁ v <;> cases h2 : σ₂ v
      · simp [spinVal, h1, h2]
      · simp [spinVal, h1, h2]
      · rw [h1, h2] at hv_le; exact absurd hv_le (by decide)
      · simp [spinVal, h1, h2]
    have hloc_v : ∀ σ₁ σ₂ : SpinConfig V, (∀ x ∈ B, σ₁ x = σ₂ x) → spinVal (σ₁ v) = spinVal (σ₂ v) :=
      fun σ₁ σ₂ heq => congrArg spinVal (heq v hv)
    have h55 := (finite_ising_two_shell_dlr_contraction_proof M B S U hBS hBU hSU hsep
      (fun σ => spinVal (σ v)) hmono_v hloc_v).2.2
    calc a v * M.pinOsc (fun σ => spinVal (σ v)) U
        ≤ a v * (((1 / 2 : ℝ) * ∑ τS : SpinConfig S,
            |M.condShellProb S U (fun _ => true) τS - M.condShellProb S U (fun _ => false) τS|) *
            M.pinOsc (fun σ => spinVal (σ v)) S) :=
          mul_le_mul_of_nonneg_left h55 (ha_nn v hv)
      _ = ((1 / 2 : ℝ) * ∑ τS : SpinConfig S,
            |M.condShellProb S U (fun _ => true) τS - M.condShellProb S U (fun _ => false) τS|) *
            (a v * M.pinOsc (fun σ => spinVal (σ v)) S) := by ring

end IsingStableParticles.Proofs
