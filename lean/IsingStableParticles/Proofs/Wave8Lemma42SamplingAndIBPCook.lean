-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs
public import IsingStableParticles.Proofs.TorusCounting
public import IsingStableParticles.Proofs.Wave3SpectralAndIsing
public import IsingStableParticles.Proofs.Wave4ScatteringAndOS
public import IsingStableParticles.Proofs.Wave6WickDescentAndResolvent
public import IsingStableParticles.Proofs.Wave7SamplingAndGaussianBridge

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp

/-!
# Lemma 4.2 → Cylinder Sampling Discharge & IBP + Swap-Wick → Proposition 5.4

This module closes two remaining Section 5 deduction bridges:
1. **`sec5_lemma42_to_cylinder_sampling_approx_discharge_proof`** (Section 4.2 → Section 5.2):
 invokes `cylinder_bulk_comparison_proof` (`Lemma 4.2`) on `C : CylinderBulkCompareSystem reg seq`
 and chains directly into `#97` (`sec5_cylinder_sampling_approx_discharge_from_columns_proof`),
 discharging `AllShellsSystem.cylinder_sampling_approx` without assuming exponential
 cylinder-vs-bulk error bounds for the centered-grid reflected-chain observables `F` (deriving
 them directly from `CylinderBulkCompareSystem` and `normInf G ≤ B_obs²`).
2. **`sec5_ibp_and_swap_wick_to_haag_ruelle_scattering_proof`** (Section 5.4):
 - Clause 1 (standalone): converts compact-time bounds (`|t| ≤ 1`) plus finite sums of `N = 2`
 non-stationary-phase oscillatory integrals (via `#74(4)`) into exact pointwise
 `C / (1 + t²)` bounds for all `t : ℝ`.
 - Clause 2 (conditional Proposition 5.4 bridge): invokes `#74(4)` (`N = 2` IBP) to discharge
 both `cook_deriv_bound` and `boostInterp_deriv_bound`, invokes `#95(2)–(3)` (velocity-partition
 equal-sector and unequal-sector swap-Wick bounds with `η(t) → 0`) to discharge `hgen_gram`,
 and invokes `#79` (`sec5_cook_ibp_to_haag_ruelle_scattering_proof`) directly to construct the
 incoming and outgoing scattering isometries `W_in, W_out` and the atomless two-particle
 continuum `[2m, ∞)`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

/-- Section 4.2 → Section 5.2 bridge: invokes `Lemma 4.2` (`cylinder_bulk_comparison_proof`) on
`C : CylinderBulkCompareSystem reg seq` to derive the four real/imaginary cylinder-vs-bulk
exponential error bounds for finite-window observables `F` on the centered `n d²`-index subset of
`(π/a) ℤ² ∩ [-w/8, w/8]²`, and chains directly into `#97` to discharge
`AllShellsSystem.cylinder_sampling_approx`. -/
theorem sec5_lemma42_to_cylinder_sampling_approx_discharge_proof
    {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (C : CylinderBulkCompareSystem reg seq)
    (torus : TorusCountSystem reg seq)
    (fiber : ∀ (b : ℝ), torus.m ≤ b → b < 2 * torus.m → SpectralFiberSystem)
    (h_cyl_obs_rep :
      ∀ (b : ℝ) (h1 : torus.m ≤ b) (h2 : b < 2 * torus.m),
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
            ∃ (B_obs c_bulk : ℝ) (w_s : ℕ),
              0 ≤ B_obs ∧ 0 < c_bulk ∧
              ∀ (j : ℕ), w_s ≤ 2 ^ j →
                let w := 2 ^ j
                have hw : 1 ≤ w := Nat.one_le_two_pow
                let d := Nat.floor (a * (w : ℝ) / (4 * Real.pi))
                (∀ i : Fin d,
                  let k : ℤ := (i : ℤ) - ((d / 2 : ℕ) : ℤ)
                  |(k : ℝ)| ≤ (d : ℝ) / 2 ∧ |(k : ℝ) * (Real.pi / a)| ≤ (w : ℝ) / 8) →
                ∃ (v_grid aVec_grid : (Fin n × Fin d × Fin d) → PhysSpace)
                  (T_H : PhysSpace →L[ℂ] PhysSpace),
                  (∀ p q, @inner ℂ PhysSpace _ (v_grid p) (v_grid q) = if p = q then 1 else 0) ∧
                  (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) ∧
                  (∀ p, Real.exp (-t * y0) ≤ (@inner ℂ PhysSpace _ (v_grid p) (T_H (v_grid p))).re) ∧
                  (∀ p, ‖aVec_grid p - v_grid p‖ ≤ ε) ∧
                  ∃ k_s : ℕ, ∀ k : ℕ, k_s ≤ k →
                    letI := prod_neZero_of_pos seq k w hw
                    let P := markovKernelOfPerron
                      (torusTransferMatrix w w (seq.R k) (seq.β k) (seq.h k))
                      (torus.perron k w w hw hw) (torus.perronVec k w w hw hw)
                    let π := stationaryLawOfPerron (torus.perronVec k w w hw hw)
                    let h_t := Nat.floor ((seq.R k : ℝ) * t)
                    ∃ (L : ℕ)
                      (F : (Fin n × Fin d × Fin d) →
                        (Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k))) → ℂ)
                      (G0_re G0_im Gt_re Gt_im :
                        (Fin n × Fin d × Fin d) → (Fin n × Fin d × Fin d) → C.Obs),
                      (∀ p path, ‖F p path‖ ≤ B_obs) ∧
                      ∀ p q : Fin n × Fin d × Fin d,
                        let E_cyl : ℕ → ℂ := fun h =>
                          ∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
                          ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
                            ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
                              (P ^ h) (pathL (Fin.last L)) (pathR 0) *
                              (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
                            star (F p (fun m => pathL m.rev)) * F q pathR
                        let z_bulk_0 : ℂ := ⟨C.expBulk k (G0_re p q), C.expBulk k (G0_im p q)⟩
                        let z_bulk_t : ℂ := ⟨C.expBulk k (Gt_re p q), C.expBulk k (Gt_im p q)⟩
                        C.AdmissibleSpan w (G0_re p q) ∧ C.normInf (G0_re p q) ≤ B_obs ^ 2 ∧
                        C.expCyl k w (G0_re p q) = (E_cyl 0).re ∧
                        C.AdmissibleSpan w (G0_im p q) ∧ C.normInf (G0_im p q) ≤ B_obs ^ 2 ∧
                        C.expCyl k w (G0_im p q) = (E_cyl 0).im ∧
                        C.AdmissibleSpan w (Gt_re p q) ∧ C.normInf (Gt_re p q) ≤ B_obs ^ 2 ∧
                        C.expCyl k w (Gt_re p q) = (E_cyl h_t).re ∧
                        C.AdmissibleSpan w (Gt_im p q) ∧ C.normInf (Gt_im p q) ≤ B_obs ^ 2 ∧
                        C.expCyl k w (Gt_im p q) = (E_cyl h_t).im ∧
                        ‖z_bulk_0 - @inner ℂ PhysSpace _ (aVec_grid p) (aVec_grid q)‖ ≤
                          Real.exp (-c_bulk * (w : ℝ)) ∧
                        ‖z_bulk_t - @inner ℂ PhysSpace _ (aVec_grid p) (T_H (aVec_grid q))‖ ≤
                          Real.exp (-c_bulk * (w : ℝ))) :
    ∀ (b : ℝ) (h1 : torus.m ≤ b) (h2 : b < 2 * torus.m),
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
                      ‖(∑ r : Fin M, star (a_R p r) * a_R q r) -
                        @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤
                        C_n * Real.exp (-c_cmp * (w : ℝ)) ∧
                      ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
                        @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤
                        C_n * Real.exp (-c_cmp * (w : ℝ)) := by
  obtain ⟨C_42, c_42, k1, w1, hC42, hc42, hlem42⟩ := cylinder_bulk_comparison_proof C
  refine (sec5_cylinder_sampling_approx_discharge_from_columns_proof torus fiber ?_).2
  intro b h1 h2 y0 y a t ε hby0 hy0y hy2m ha hba ht hε n hn e hsqrt horth
  obtain ⟨B_obs, c_bulk, w_s, hBobs, hcbulk, hdyad⟩ :=
    h_cyl_obs_rep b h1 h2 y0 y a t ε hby0 hy0y hy2m ha hba ht hε n hn e hsqrt horth
  let c_cmp : ℝ := min c_42 c_bulk
  have hccmp : 0 < c_cmp := lt_min hc42 hcbulk
  refine ⟨C_42, B_obs, c_cmp, max w_s w1, hC42.le, hBobs, hccmp, fun j hj => ?_⟩
  have hj_ws : w_s ≤ 2 ^ j := le_trans (le_max_left _ _) hj
  have hj_w1 : w1 ≤ 2 ^ j := le_trans (le_max_right _ _) hj
  dsimp only
  intro hgrid
  obtain ⟨v_grid, aVec_grid, T_H, hv_orth, hTH, hv_diag, haVec_err, k_s, hk_s⟩ :=
    hdyad j hj_ws hgrid
  refine ⟨v_grid, aVec_grid, T_H, hv_orth, hTH, hv_diag, haVec_err, max k_s k1, fun k hk => ?_⟩
  have hk_ks : k_s ≤ k := le_trans (le_max_left _ _) hk
  have hk_k1 : k1 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨L, F, G0_re, G0_im, Gt_re, Gt_im, hF_bd, hobs⟩ := hk_s k hk_ks
  refine ⟨L, F,
    fun p q => ⟨C.expBulk k (G0_re p q), C.expBulk k (G0_im p q)⟩,
    fun p q => ⟨C.expBulk k (Gt_re p q), C.expBulk k (Gt_im p q)⟩,
    hF_bd, fun p q => ?_⟩
  rcases hobs p q with ⟨h0r_a, h0r_n, h0r_e, h0i_a, h0i_n, h0i_e,
    htr_a, htr_n, htr_e, hti_a, hti_n, hti_e, hbulk0, hbulkt⟩
  have hw_nn : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := Nat.cast_nonneg (2 ^ j)
  have hexp_42 : Real.exp (-c_42 * ((2 ^ j : ℕ) : ℝ)) ≤ Real.exp (-c_cmp * ((2 ^ j : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left c_42 c_bulk])
  have hexp_bulk : Real.exp (-c_bulk * ((2 ^ j : ℕ) : ℝ)) ≤ Real.exp (-c_cmp * ((2 ^ j : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right c_42 c_bulk])
  have hbound : ∀ G : C.Obs, C.AdmissibleSpan (2 ^ j) G → C.normInf G ≤ B_obs ^ 2 →
      |C.expCyl k (2 ^ j) G - C.expBulk k G| ≤ C_42 * B_obs ^ 2 * Real.exp (-c_cmp * ((2 ^ j : ℕ) : ℝ)) := by
    intro G hGa hGn
    have h1 := (hlem42 k (2 ^ j) hk_k1 hj_w1 G hGa).1
    calc |C.expCyl k (2 ^ j) G - C.expBulk k G|
        ≤ C_42 * Real.exp (-c_42 * ((2 ^ j : ℕ) : ℝ)) * C.normInf G := h1
      _ ≤ C_42 * Real.exp (-c_cmp * ((2 ^ j : ℕ) : ℝ)) * B_obs ^ 2 := by
          have hstep1 : C_42 * Real.exp (-c_42 * ((2 ^ j : ℕ) : ℝ)) ≤
              C_42 * Real.exp (-c_cmp * ((2 ^ j : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_42 hC42.le
          exact mul_le_mul hstep1 hGn (C.normInf_nonneg G) (by positivity)
      _ = C_42 * B_obs ^ 2 * Real.exp (-c_cmp * ((2 ^ j : ℕ) : ℝ)) := by ring
  refine ⟨?_, ?_, le_trans hbulk0 hexp_bulk, ?_, ?_, le_trans hbulkt hexp_bulk⟩
  · simpa [h0r_e] using hbound (G0_re p q) h0r_a h0r_n
  · simpa [h0i_e] using hbound (G0_im p q) h0i_a h0i_n
  · simpa [htr_e] using hbound (Gt_re p q) htr_a htr_n
  · simpa [hti_e] using hbound (Gt_im p q) hti_a hti_n

private lemma ibp_two_sum_to_inv_one_add_sq
    {PhysSpace : Type} [NormedAddCommGroup PhysSpace]
    (v : ℝ → PhysSpace) (M0 : ℝ) (hM0 : 0 ≤ M0)
    (hv_compact : ∀ t : ℝ, |t| ≤ 1 → ‖v t‖ ≤ M0)
    (K : ℕ) (a b : Fin K → ℝ) (hab : ∀ j : Fin K, a j ≤ b j)
    (φ φ' : Fin K → ℝ → ℝ) (h : Fin K → Fin 3 → ℝ → ℂ)
    (hφ_deriv : ∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ j) (φ' j k) k)
    (hφ'_ne : ∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), φ' j k ≠ 0)
    (hφ_cont : ∀ j : Fin K, ContinuousOn (φ j) (Set.Icc (a j) (b j)))
    (hh_cont : ∀ j : Fin K, ∀ m : Fin 3, ContinuousOn (h j m) (Set.Icc (a j) (b j)))
    (hh_deriv : ∀ j : Fin K, ∀ m : Fin 2, ∀ k ∈ Set.Icc (a j) (b j),
      HasDerivAt (fun x => h j m.castSucc x / (Complex.I * (φ' j x : ℂ))) (h j m.succ k) k)
    (hh_bdry : ∀ j : Fin K, ∀ m : Fin 2, h j m.castSucc (a j) = 0 ∧ h j m.castSucc (b j) = 0)
    (hv_tail : ∀ t : ℝ, 1 ≤ |t| →
      ‖v t‖ ≤ ∑ j : Fin K,
        ‖∫ k in a j..b j, h j 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ j k : ℂ))‖) :
    let M2 : ℝ := ∑ j : Fin K, ∫ k in a j..b j, ‖h j (Fin.last 2) k‖
    0 ≤ 2 * max M0 M2 ∧
    ∀ t : ℝ, ‖v t‖ ≤ (2 * max M0 M2) / (1 + t ^ 2) := by
  intro M2
  have hM2_nn : 0 ≤ M2 := Finset.sum_nonneg fun j _ =>
    intervalIntegral.integral_nonneg (hab j) fun k _ => norm_nonneg _
  refine ⟨by positivity, fun t => ?_⟩
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  by_cases ht : |t| ≤ 1
  · have hsq : t ^ 2 ≤ 1 := by
      have h1 : |t| ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [abs_nonneg t]) ht
      simpa [sq_abs] using h1
    have hvt := hv_compact t ht
    have hle_max : M0 ≤ max M0 M2 := le_max_left _ _
    nlinarith [norm_nonneg (v t)]
  · push Not at ht
    have ht_ne : t ≠ 0 := by
      intro h0; rw [h0, abs_zero] at ht; linarith
    have ht2_pos : 0 < |t| ^ 2 := sq_pos_of_pos (lt_trans zero_lt_one ht)
    have hsum_le : ‖v t‖ ≤ M2 / |t| ^ 2 := by
      calc ‖v t‖
          ≤ ∑ j : Fin K,
              ‖∫ k in a j..b j, h j 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ j k : ℂ))‖ :=
            hv_tail t ht.le
        _ ≤ ∑ j : Fin K, (∫ k in a j..b j, ‖h j (Fin.last 2) k‖) / |t| ^ 2 :=
            Finset.sum_le_sum fun j _ =>
              sec5_asymptotic_wick_and_nonstationary_ibp_proof.2.2.2 (a j) (b j) (hab j) 2
                (φ j) (φ' j) (h j) (hφ_deriv j) (hφ'_ne j) (hφ_cont j)
                (hh_cont j) (hh_deriv j) (hh_bdry j) t ht_ne
        _ = M2 / |t| ^ 2 := by rw [← Finset.sum_div]
    have hsq_ge : 1 ≤ t ^ 2 := by
      have h1 : 1 ^ 2 ≤ |t| ^ 2 := sq_le_sq' (by linarith [abs_nonneg t]) ht.le
      simpa [sq_abs] using h1
    have hvt_mul : ‖v t‖ * t ^ 2 ≤ M2 := by
      have h1 : ‖v t‖ * |t| ^ 2 ≤ M2 := (le_div_iff₀ ht2_pos).mp hsum_le
      simpa [sq_abs] using h1
    have hle_max : M2 ≤ max M0 M2 := le_max_right _ _
    nlinarith [norm_nonneg (v t)]

/-- Section 5.4 bridge (`#74(4)` `N = 2` IBP + `#95(2)–(3)` velocity-partition swap-Wick →
`#79` / `Proposition 5.4`):
1. Standalone `N = 2` non-stationary-phase IBP → `C / (1 + t²)` bound (for both Cook derivatives
 and uniform-in-`s` boost-interpolation derivatives).
2. Conditional Proposition 5.4 bridge discharging `cook_deriv_bound`, `boostInterp_deriv_bound`,
 and `hgen_gram` directly via `#74(4)` and `#95(2)–(3)`, and invoking `#79` to construct
 `W_in, W_out : FockSpace →ₗᵢ[ℂ] PhysSpace` and the atomless two-particle continuum `[2m, ∞)`. -/
theorem sec5_ibp_and_swap_wick_to_haag_ruelle_scattering_proof :
    (∀ {PhysSpace : Type} [NormedAddCommGroup PhysSpace]
       (v : ℝ → PhysSpace) (M0 : ℝ), 0 ≤ M0 →
       (∀ t : ℝ, |t| ≤ 1 → ‖v t‖ ≤ M0) →
       ∀ (K : ℕ) (a b : Fin K → ℝ), (∀ j : Fin K, a j ≤ b j) →
       ∀ (φ φ' : Fin K → ℝ → ℝ) (h : Fin K → Fin 3 → ℝ → ℂ),
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ j) (φ' j k) k) →
       (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), φ' j k ≠ 0) →
       (∀ j : Fin K, ContinuousOn (φ j) (Set.Icc (a j) (b j))) →
       (∀ j : Fin K, ∀ m : Fin 3, ContinuousOn (h j m) (Set.Icc (a j) (b j))) →
       (∀ j : Fin K, ∀ m : Fin 2, ∀ k ∈ Set.Icc (a j) (b j),
         HasDerivAt (fun x => h j m.castSucc x / (Complex.I * (φ' j x : ℂ))) (h j m.succ k) k) →
       (∀ j : Fin K, ∀ m : Fin 2, h j m.castSucc (a j) = 0 ∧ h j m.castSucc (b j) = 0) →
       (∀ t : ℝ, 1 ≤ |t| →
         ‖v t‖ ≤ ∑ j : Fin K,
           ‖∫ k in a j..b j, h j 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ j k : ℂ))‖) →
       let M2 : ℝ := ∑ j : Fin K, ∫ k in a j..b j, ‖h j (Fin.last 2) k‖
       0 ≤ 2 * max M0 M2 ∧ ∀ t : ℝ, ‖v t‖ ≤ (2 * max M0 M2) / (1 + t ^ 2)) ∧
    (∀ {DenseSub FockSpace PhysSpace Poincare ι : Type}
       [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
       [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace] [CompleteSpace FockSpace]
       [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
       (m : ℝ), 0 < m →
       ∀ (embed : DenseSub →ₗ[ℂ] FockSpace), DenseRange embed →
       (∀ ψ : DenseSub, ‖embed ψ‖ = ‖ψ‖) →
       ∀ (VacOneSpace : Set FockSpace), (∃ x ∈ VacOneSpace, x ≠ 0) →
       ∀ (natFull : FockSpace →L[ℂ] PhysSpace), Nonempty Poincare →
       ∀ (U_dense : Poincare → DenseSub → DenseSub)
         (U_fock_act : Poincare → (FockSpace →L[ℂ] FockSpace))
         (U_phys_act : Poincare → (PhysSpace →L[ℂ] PhysSpace)),
       (∀ g ψ, embed (U_dense g ψ) = U_fock_act g (embed ψ)) →
       ∀ (cook : ℝ → (DenseSub →ₗ[ℂ] PhysSpace))
         (cookDeriv : ℝ → DenseSub → PhysSpace),
       (∀ (ψ : DenseSub) (t : ℝ), HasDerivAt (fun s : ℝ => cook s ψ) (cookDeriv t ψ) t) →
       -- `N = 2` non-stationary-phase IBP representation for `cookDeriv` (discharges `cook_deriv_bound`)
       (∀ ψ : DenseSub,
         ∃ (M0 : ℝ) (K : ℕ) (a b : Fin K → ℝ) (φ φ' : Fin K → ℝ → ℝ) (h : Fin K → Fin 3 → ℝ → ℂ),
           0 ≤ M0 ∧ (∀ t : ℝ, |t| ≤ 1 → ‖cookDeriv t ψ‖ ≤ M0) ∧
           (∀ j : Fin K, a j ≤ b j) ∧
           (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ j) (φ' j k) k) ∧
           (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), φ' j k ≠ 0) ∧
           (∀ j : Fin K, ContinuousOn (φ j) (Set.Icc (a j) (b j))) ∧
           (∀ j : Fin K, ∀ m : Fin 3, ContinuousOn (h j m) (Set.Icc (a j) (b j))) ∧
           (∀ j : Fin K, ∀ m : Fin 2, ∀ k ∈ Set.Icc (a j) (b j),
             HasDerivAt (fun x => h j m.castSucc x / (Complex.I * (φ' j x : ℂ))) (h j m.succ k) k) ∧
           (∀ j : Fin K, ∀ m : Fin 2, h j m.castSucc (a j) = 0 ∧ h j m.castSucc (b j) = 0) ∧
           (∀ t : ℝ, 1 ≤ |t| →
             ‖cookDeriv t ψ‖ ≤ ∑ j : Fin K,
               ‖∫ k in a j..b j, h j 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ j k : ℂ))‖)) →
       -- Spanning generators with velocity-partition swap-Wick bounds (discharges `hgen_gram`)
       ∀ (gen : ι → DenseSub) (deg : ι → ℕ),
       (∀ ψ : DenseSub, ∃ (k : ℕ) (c : Fin k → ℂ) (idx : Fin k → ι),
         ψ = ∑ a : Fin k, c a • gen (idx a)) →
       (∀ i j : ι,
         (deg i = deg j →
           ∃ (P : ℕ) (ψ_v φ_v : Fin (deg i) → PhysSpace)
             (ψ_p φ_p : Fin (deg i) → Fin P → PhysSpace)
             (B_term C_term : ℝ → (Fin (deg i) → Fin P) → PhysSpace)
             (K : ℝ) (η : ℝ → ℝ),
             1 ≤ K ∧ (∀ t, 0 ≤ η t) ∧
             Filter.Tendsto η Filter.atBot (nhds 0) ∧
             Filter.Tendsto η Filter.atTop (nhds 0) ∧
             @inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)) =
               ((Nat.factorial (deg i) : ℝ) : ℂ) * bosonicSymInner ψ_v φ_v ∧
             (∀ a : Fin (deg i), ψ_v a = ∑ p : Fin P, ψ_p a p) ∧
             (∀ a : Fin (deg i), φ_v a = ∑ p : Fin P, φ_p a p) ∧
             (∀ t : ℝ, cook t (gen i) = ∑ α : Fin (deg i) → Fin P, B_term t α) ∧
             (∀ t : ℝ, cook t (gen j) = ∑ β : Fin (deg i) → Fin P, C_term t β) ∧
             (∀ (t : ℝ) (α β : Fin (deg i) → Fin P),
               (∃ σ : Equiv.Perm (Fin (deg i)),
                 ‖@inner ℂ PhysSpace _ (B_term t α) (C_term t β) -
                   ∏ a : Fin (deg i),
                     @inner ℂ PhysSpace _ (ψ_p a (α a)) (φ_p (σ a) (β (σ a)))‖ ≤
                   ((((deg i) * ((deg i) - 1) / 2 : ℕ) : ℝ) +
                     2 * ((deg i) : ℝ) ^ 2 * K ^ (deg i)) * η t ∧
                 ∀ τ : Equiv.Perm (Fin (deg i)), τ ≠ σ →
                   (∏ a : Fin (deg i),
                     @inner ℂ PhysSpace _ (ψ_p a (α a)) (φ_p (τ a) (β (τ a)))) = 0) ∨
               (‖@inner ℂ PhysSpace _ (B_term t α) (C_term t β)‖ ≤ (2 * ((deg i) : ℝ)) * η t ∧
                 ∀ τ : Equiv.Perm (Fin (deg i)),
                   (∏ a : Fin (deg i),
                     @inner ℂ PhysSpace _ (ψ_p a (α a)) (φ_p (τ a) (β (τ a)))) = 0))) ∧
         (deg i ≠ deg j →
           @inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)) = 0 ∧
           ∃ (P : ℕ) (B_term : ℝ → (Fin (deg i) → Fin P) → PhysSpace)
             (C_term : ℝ → (Fin (deg j) → Fin P) → PhysSpace) (η : ℝ → ℝ),
             Filter.Tendsto η Filter.atBot (nhds 0) ∧
             Filter.Tendsto η Filter.atTop (nhds 0) ∧
             (∀ t : ℝ, cook t (gen i) = ∑ α : Fin (deg i) → Fin P, B_term t α) ∧
             (∀ t : ℝ, cook t (gen j) = ∑ β : Fin (deg j) → Fin P, C_term t β) ∧
             (∀ t α β, ‖@inner ℂ PhysSpace _ (B_term t α) (C_term t β)‖ ≤
               ((deg i + deg j : ℕ) : ℝ) * η t))) →
       ∀ (IsVacOrOneDense : DenseSub → Prop),
       (∀ t : ℝ, ∀ ψ : DenseSub, IsVacOrOneDense ψ → cook t ψ = natFull (embed ψ)) →
       VacOneSpace ⊆ closure (embed '' {ψ : DenseSub | IsVacOrOneDense ψ}) →
       ∀ (boostInterp boostInterpDeriv : Poincare → ℝ → ℝ → DenseSub → PhysSpace),
       (∀ g t ψ, boostInterp g t 0 ψ = U_phys_act g (cook t ψ)) →
       (∀ g t ψ, boostInterp g t 1 ψ = cook t (U_dense g ψ)) →
       (∀ g t ψ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
         HasDerivAt (fun u : ℝ => boostInterp g t u ψ) (boostInterpDeriv g t s ψ) s) →
       -- Uniform-in-`s ∈ [0, 1]` `N = 2` IBP bound for `boostInterpDeriv` (discharges `boostInterp_deriv_bound`)
       (∀ g ψ,
         ∃ (M0 M2_cap : ℝ), 0 ≤ M0 ∧ 0 ≤ M2_cap ∧
           ∀ s ∈ Set.Icc (0 : ℝ) 1,
             (∀ t : ℝ, |t| ≤ 1 → ‖boostInterpDeriv g t s ψ‖ ≤ M0) ∧
             ∃ (K : ℕ) (a b : Fin K → ℝ) (φ φ' : Fin K → ℝ → ℝ) (h : Fin K → Fin 3 → ℝ → ℂ),
               (∀ j : Fin K, a j ≤ b j) ∧
               (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), HasDerivAt (φ j) (φ' j k) k) ∧
               (∀ j : Fin K, ∀ k ∈ Set.Icc (a j) (b j), φ' j k ≠ 0) ∧
               (∀ j : Fin K, ContinuousOn (φ j) (Set.Icc (a j) (b j))) ∧
               (∀ j : Fin K, ∀ m : Fin 3, ContinuousOn (h j m) (Set.Icc (a j) (b j))) ∧
               (∀ j : Fin K, ∀ m : Fin 2, ∀ k ∈ Set.Icc (a j) (b j),
                 HasDerivAt (fun x => h j m.castSucc x / (Complex.I * (φ' j x : ℂ))) (h j m.succ k) k) ∧
               (∀ j : Fin K, ∀ m : Fin 2, h j m.castSucc (a j) = 0 ∧ h j m.castSucc (b j) = 0) ∧
               (∑ j : Fin K, ∫ k in a j..b j, ‖h j (Fin.last 2) k‖) ≤ M2_cap ∧
               (∀ t : ℝ, 1 ≤ |t| →
                 ‖boostInterpDeriv g t s ψ‖ ≤ ∑ j : Fin K,
                   ‖∫ k in a j..b j, h j 0 k * Complex.exp (Complex.I * (t : ℂ) * (φ j k : ℂ))‖)) →
       ∀ (w : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ),
       Continuous w → (∀ q, 0 ≤ w q) → (∀ q, q.1 ≠ q.2 → 0 < w q) →
       let μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
         MeasureTheory.volume.withDensity (fun q => ENNReal.ofReal
           (w q / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
             Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))))
       (∃ W_in W_out : FockSpace →ₗᵢ[ℂ] PhysSpace,
         (∀ ψ : DenseSub,
           Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atBot (nhds (W_in (embed ψ))) ∧
           Filter.Tendsto (fun t : ℝ => cook t ψ) Filter.atTop (nhds (W_out (embed ψ)))) ∧
         (∀ x ∈ VacOneSpace, W_in x = natFull x ∧ W_out x = natFull x) ∧
         (∀ g : Poincare, ∀ x : FockSpace,
           U_phys_act g (W_in x) = W_in (U_fock_act g x) ∧
           U_phys_act g (W_out x) = W_out (U_fock_act g x))) ∧
       measureSupport (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) = Set.Ici (2 * m) ∧
       (∀ M : ℝ, (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) {M} = 0)) := by
  refine ⟨fun {PhysSpace} _ v M0 hM0 hcomp K a b hab φ φ' h hφd hφne hφc hhc hhd hhbd htail =>
    ibp_two_sum_to_inv_one_add_sq v M0 hM0 hcomp K a b hab φ φ' h hφd hφne hφc hhc hhd hhbd htail, ?_⟩
  intro DenseSub FockSpace PhysSpace Poincare ι _ _ _ _ _ _ _ _
    m hm embed embed_dense embed_norm VacOneSpace vacOne_nonempty natFull poincare_nonempty
    U_dense U_fock_act U_phys_act embed_U cook cookDeriv cook_hasDerivAt hcook_ibp
    gen deg hgen_span hgen_wick IsVacOrOneDense cook_nat_vac_one vacOne_in_closure
    boostInterp boostInterpDeriv boostInterp_zero boostInterp_one boostInterp_hasDerivAt
    hboost_ibp w hw_cont hw_nn hw_pos
  -- Step 1: Discharge `cook_deriv_bound` via `#74(4)`
  have hcook_deriv_bound : ∀ ψ : DenseSub, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ‖cookDeriv t ψ‖ ≤ C / (1 + t ^ 2) := by
    intro ψ
    obtain ⟨M0, K, a, b, φ, φ', h, hM0, hcomp, hab, hφd, hφne, hφc, hhc, hhd, hhbd, htail⟩ :=
      hcook_ibp ψ
    have hbd := ibp_two_sum_to_inv_one_add_sq (fun t => cookDeriv t ψ) M0 hM0 hcomp
      K a b hab φ φ' h hφd hφne hφc hhc hhd hhbd htail
    exact ⟨_, hbd.1, hbd.2⟩
  -- Step 2: Discharge `boostInterp_deriv_bound` uniformly in `s ∈ [0, 1]` via `#74(4)`
  have hboost_deriv_bound : ∀ g ψ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖boostInterpDeriv g t s ψ‖ ≤ C / (1 + t ^ 2) := by
    intro g ψ
    obtain ⟨M0, M2_cap, hM0, hM2_cap, hs_rep⟩ := hboost_ibp g ψ
    refine ⟨2 * max M0 M2_cap, by positivity, fun t s hs => ?_⟩
    obtain ⟨hcomp, K, a, b, φ, φ', h, hab, hφd, hφne, hφc, hhc, hhd, hhbd, hM2_le, htail⟩ :=
      hs_rep s hs
    have hbd := (ibp_two_sum_to_inv_one_add_sq (fun t => boostInterpDeriv g t s ψ) M0 hM0 hcomp
      K a b hab φ φ' h hφd hφne hφc hhc hhd hhbd htail).2 t
    have hmax_le : 2 * max M0 (∑ j : Fin K, ∫ k in a j..b j, ‖h j (Fin.last 2) k‖) ≤
        2 * max M0 M2_cap := by
      have : max M0 (∑ j : Fin K, ∫ k in a j..b j, ‖h j (Fin.last 2) k‖) ≤ max M0 M2_cap :=
        max_le_max_left M0 hM2_le
      linarith
    exact le_trans hbd (div_le_div_of_nonneg_right hmax_le (by positivity))
  -- Step 3: Discharge `hgen_gram` via `#95(2)–(3)`
  have hgen_gram : ∀ i j : ι,
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atBot
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))) ∧
      Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) Filter.atTop
        (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))) := by
    intro i j
    by_cases hdeg : deg i = deg j
    · obtain ⟨P, ψ_v, φ_v, ψ_p, φ_p, B_term, C_term, K, η, hK, hη_nn, hη_bot, hη_top,
        hinner_eq, hψ_sum, hφ_sum, hBi, hCj, hmatch⟩ := (hgen_wick i j).1 hdeg
      have hbd := sec5_two_letter_swap_orthogonality_and_quotient_descent_proof.2.1
        ψ_v φ_v ψ_p φ_p hψ_sum hφ_sum B_term C_term K η hK hη_nn hmatch
      let C_fac : ℝ := (P : ℝ) ^ (2 * deg i) *
        (2 * (deg i : ℝ) + ((deg i * (deg i - 1) / 2 : ℕ) : ℝ) +
          2 * (deg i : ℝ) ^ 2 * K ^ deg i)
      have hconv : ∀ (l : Filter ℝ), Filter.Tendsto η l (nhds 0) →
          Filter.Tendsto (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) l
            (nhds (@inner ℂ FockSpace _ (embed (gen i)) (embed (gen j)))) := by
        intro l hηl
        rw [hinner_eq]
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) (by
          simpa using hηl.const_mul C_fac)
        rw [hBi t, hCj t]
        exact hbd t
      exact ⟨hconv Filter.atBot hη_bot, hconv Filter.atTop hη_top⟩
    · obtain ⟨hzero, P, B_term, C_term, η, hη_bot, hη_top, hBi, hCj, hterm⟩ :=
        (hgen_wick i j).2 hdeg
      have h95_3 := sec5_two_letter_swap_orthogonality_and_quotient_descent_proof.2.2.1
        B_term C_term η hterm
      rw [hzero]
      have hrew : (fun t => @inner ℂ PhysSpace _ (cook t (gen i)) (cook t (gen j))) =
          fun t => @inner ℂ PhysSpace _ (∑ α : Fin (deg i) → Fin P, B_term t α)
            (∑ β : Fin (deg j) → Fin P, C_term t β) := funext fun t => by rw [hBi t, hCj t]
      rw [hrew]
      exact ⟨h95_3.2 Filter.atBot hη_bot, h95_3.2 Filter.atTop hη_top⟩
  -- Step 4: Invoke `#79` (`sec5_cook_ibp_to_haag_ruelle_scattering_proof`) directly!
  exact sec5_cook_ibp_to_haag_ruelle_scattering_proof m hm embed embed_dense embed_norm
    VacOneSpace vacOne_nonempty natFull poincare_nonempty U_dense U_fock_act U_phys_act embed_U
    cook cookDeriv cook_hasDerivAt hcook_deriv_bound gen hgen_span hgen_gram IsVacOrOneDense
    cook_nat_vac_one vacOne_in_closure boostInterp boostInterpDeriv boostInterp_zero boostInterp_one
    boostInterp_hasDerivAt hboost_deriv_bound w hw_cont hw_nn hw_pos

private lemma sigmaFinite_of_yukawa_integrableOn
    (σ : MeasureTheory.Measure ℝ) (m : ℝ) (_hm : 0 < m)
    (hbelow : σ (Set.Iio m) = 0)
    (hint : MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici m) σ) :
    MeasureTheory.SigmaFinite σ := by
  refine ⟨⟨⟨fun n : ℕ => Set.Iio (m + (n : ℝ) + 1), fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · have hsplit : Set.Iio (m + (n : ℝ) + 1) ⊆ Set.Iio m ∪ Set.Ico m (m + (n : ℝ) + 1) := by
      intro x hx
      by_cases hxm : x < m
      · exact Or.inl hxm
      · exact Or.inr ⟨not_lt.mp hxm, hx⟩
    have hfin_ico : σ (Set.Ico m (m + (n : ℝ) + 1)) < ⊤ := by
      let c : ℝ := Real.exp (-(m + (n : ℝ) + 1)) / (4 * Real.pi)
      have hc_pos : 0 < c := by positivity
      have hge : ∀ x ∈ Set.Ico m (m + (n : ℝ) + 1), c ≤ yukawaKernel 1 x := fun x hx => by
        unfold yukawaKernel
        have h1 : Real.exp (-(m + (n : ℝ) + 1)) ≤ Real.exp (-1 * x) :=
          Real.exp_le_exp.mpr (by linarith [hx.2])
        have hden : (0 : ℝ) < 4 * Real.pi * 1 := by positivity
        simpa [c, mul_one] using div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 4 * Real.pi)
      have hsub : Set.Ico m (m + (n : ℝ) + 1) ⊆ Set.Ici m := fun x hx => hx.1
      have hle_lint : ENNReal.ofReal c * σ (Set.Ico m (m + (n : ℝ) + 1)) ≤
          ∫⁻ x in Set.Ici m, ‖yukawaKernel 1 x‖ₑ ∂σ := by
        calc ENNReal.ofReal c * σ (Set.Ico m (m + (n : ℝ) + 1))
            = ∫⁻ _ in Set.Ico m (m + (n : ℝ) + 1), ENNReal.ofReal c ∂σ := by simp
          _ ≤ ∫⁻ x in Set.Ico m (m + (n : ℝ) + 1), ‖yukawaKernel 1 x‖ₑ ∂σ := by
              refine MeasureTheory.setLIntegral_mono' measurableSet_Ico fun x hx => ?_
              have hnn : 0 ≤ yukawaKernel 1 x := le_trans hc_pos.le (hge x hx)
              rw [Real.enorm_eq_ofReal hnn]
              exact ENNReal.ofReal_le_ofReal (hge x hx)
          _ ≤ ∫⁻ x in Set.Ici m, ‖yukawaKernel 1 x‖ₑ ∂σ :=
              MeasureTheory.lintegral_mono_set hsub
      have hlt_top : (∫⁻ x in Set.Ici m, ‖yukawaKernel 1 x‖ₑ ∂σ) < ⊤ := hint.2
      have hprod_lt : ENNReal.ofReal c * σ (Set.Ico m (m + (n : ℝ) + 1)) < ⊤ :=
        lt_of_le_of_lt hle_lint hlt_top
      have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hc_ne] at hprod_lt
      exact lt_irrefl ⊤ hprod_lt
    calc σ (Set.Iio (m + (n : ℝ) + 1))
        ≤ σ (Set.Iio m ∪ Set.Ico m (m + (n : ℝ) + 1)) := MeasureTheory.measure_mono hsplit
      _ ≤ σ (Set.Iio m) + σ (Set.Ico m (m + (n : ℝ) + 1)) := MeasureTheory.measure_union_le _ _
      _ = σ (Set.Ico m (m + (n : ℝ) + 1)) := by rw [hbelow, zero_add]
      _ < ⊤ := hfin_ico
  · ext x
    simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_univ, iff_true]
    refine ⟨Nat.floor (max 0 (x - m)), ?_⟩
    have h1 := Nat.lt_floor_add_one (max 0 (x - m))
    have h2 : x - m ≤ max 0 (x - m) := le_max_right 0 (x - m)
    linarith

/-- Section 5.3 (`#109`, standalone Section 5.3 closure): Given any nonnegative spin spectral mass
measure `σ` with `σ (Set.Iio m) = 0` (`m > 0`) and `IntegrableOn (yukawaKernel 1) (Set.Ici m) σ`
(from `#106`), and any measurable nonnegative squared test-transform weight
`W : ℝ → (ℝ × ℝ) → ℝ` integrable on `σ.prod volume`, constructs the concrete joint energy–mass
spectral measure `linSpecMeasure = Measure.map (fun (λ, p) => (√(λ² + p₁² + p₂²), λ))
((σ.prod volume).withDensity (ENNReal.ofReal ∘ W))` and proves all three `MainTheoremSystem`
structural properties simultaneously (`IsFiniteMeasure`, `∀ᵐ q, q.2 ≤ q.1`, and
`Measure.map Prod.snd linSpecMeasure ≪ σ`), together with the exact Laplace-pairing evaluation
`∫ q, exp(-t q.1) d(linSpecMeasure) = ∫ x, exp(-t √(x.1² + x.2.1² + x.2.2²)) * W x.1 x.2 d(σ × dp)`
for every `t ≥ 0`. -/
theorem sec5_linear_energy_mass_marginal_ac_from_shell_weight_proof
    (σ : MeasureTheory.Measure ℝ) (m : ℝ) (hm : 0 < m)
    (hbelow : σ (Set.Iio m) = 0)
    (hint : MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici m) σ)
    (W : ℝ → (ℝ × ℝ) → ℝ)
    (hW_meas : Measurable (fun x : ℝ × (ℝ × ℝ) => W x.1 x.2))
    (hW_nn : ∀ lam p, 0 ≤ W lam p)
    (hW_int : MeasureTheory.Integrable (fun x : ℝ × (ℝ × ℝ) => W x.1 x.2)
      (σ.prod MeasureTheory.volume)) :
    let κ : MeasureTheory.Measure (ℝ × (ℝ × ℝ)) :=
      (σ.prod MeasureTheory.volume).withDensity (fun x => ENNReal.ofReal (W x.1 x.2))
    let shellMap : ℝ × (ℝ × ℝ) → ℝ × ℝ :=
      fun x => (Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2), x.1)
    let μ_lin : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.Measure.map shellMap κ
    MeasureTheory.IsFiniteMeasure μ_lin ∧
    (∀ᵐ q : ℝ × ℝ ∂μ_lin, q.2 ≤ q.1) ∧
    MeasureTheory.Measure.AbsolutelyContinuous (MeasureTheory.Measure.map Prod.snd μ_lin) σ ∧
    (∀ t : ℝ, 0 ≤ t →
      (∫ q : ℝ × ℝ, Real.exp (-t * q.1) ∂μ_lin) =
        ∫ x : ℝ × (ℝ × ℝ),
          Real.exp (-t * Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * W x.1 x.2
            ∂(σ.prod MeasureTheory.volume)) := by
  intro κ shellMap μ_lin
  have : MeasureTheory.SigmaFinite σ := sigmaFinite_of_yukawa_integrableOn σ m hm hbelow hint
  have hshell_cont : Continuous shellMap := by
    have hsq : Continuous (fun x : ℝ × (ℝ × ℝ) => Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) :=
      Real.continuous_sqrt.comp
        (((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2)).add
          ((continuous_snd.comp continuous_snd).pow 2))
    exact hsq.prodMk continuous_fst
  have hshell_meas : Measurable shellMap := hshell_cont.measurable
  have hρ_meas : Measurable (fun x : ℝ × (ℝ × ℝ) => ENNReal.ofReal (W x.1 x.2)) :=
    ENNReal.continuous_ofReal.measurable.comp hW_meas
  have hκ_fin : κ Set.univ < ⊤ := by
    dsimp [κ]
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ]
    have hlt := hW_int.2
    have heq : (∫⁻ x, ENNReal.ofReal (W x.1 x.2) ∂(σ.prod MeasureTheory.volume)) =
        ∫⁻ x, ‖W x.1 x.2‖ₑ ∂(σ.prod MeasureTheory.volume) :=
      MeasureTheory.lintegral_congr fun x => (Real.enorm_eq_ofReal (hW_nn x.1 x.2)).symm
    rwa [heq]
  have hμ_fin : MeasureTheory.IsFiniteMeasure μ_lin := by
    refine ⟨?_⟩
    dsimp [μ_lin]
    rw [MeasureTheory.Measure.map_apply hshell_meas MeasurableSet.univ, Set.preimage_univ]
    exact hκ_fin
  have hae_nonneg : ∀ᵐ x : ℝ × (ℝ × ℝ) ∂(σ.prod MeasureTheory.volume), 0 ≤ x.1 := by
    have hnull : (σ.prod MeasureTheory.volume) ((Set.Iio m) ×ˢ (Set.univ : Set (ℝ × ℝ))) = 0 := by
      rw [MeasureTheory.Measure.prod_prod, hbelow, zero_mul]
    have hae_m : ∀ᵐ x : ℝ × (ℝ × ℝ) ∂(σ.prod MeasureTheory.volume), m ≤ x.1 := by
      rw [MeasureTheory.ae_iff]
      have hsub : {x : ℝ × (ℝ × ℝ) | ¬ m ≤ x.1} ⊆ (Set.Iio m) ×ˢ (Set.univ : Set (ℝ × ℝ)) := by
        intro x hx
        exact ⟨not_le.mp hx, trivial⟩
      exact MeasureTheory.measure_mono_null hsub hnull
    filter_upwards [hae_m] with x hx
    linarith
  have hae_ge : ∀ᵐ q : ℝ × ℝ ∂μ_lin, q.2 ≤ q.1 := by
    dsimp [μ_lin]
    have hset : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
      isClosed_le continuous_snd continuous_fst |>.measurableSet
    rw [MeasureTheory.ae_map_iff hshell_meas.aemeasurable hset]
    have hκ_ac : MeasureTheory.Measure.AbsolutelyContinuous κ (σ.prod MeasureTheory.volume) :=
      MeasureTheory.withDensity_absolutelyContinuous _ _
    filter_upwards [hκ_ac.ae_le hae_nonneg] with x hx
    dsimp [shellMap]
    calc x.1 = Real.sqrt (x.1 ^ 2) := (Real.sqrt_sq hx).symm
      _ ≤ Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2])
  have hmac : MeasureTheory.Measure.AbsolutelyContinuous
      (MeasureTheory.Measure.map Prod.snd μ_lin) σ := by
    refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun E hE hσE => ?_
    dsimp [μ_lin]
    rw [MeasureTheory.Measure.map_map measurable_snd hshell_meas,
      MeasureTheory.Measure.map_apply (measurable_snd.comp hshell_meas) hE]
    have hpre : (Prod.snd ∘ shellMap) ⁻¹' E = E ×ˢ (Set.univ : Set (ℝ × ℝ)) := by
      ext x; simp [shellMap]
    rw [hpre]
    have hκ_ac : MeasureTheory.Measure.AbsolutelyContinuous κ (σ.prod MeasureTheory.volume) :=
      MeasureTheory.withDensity_absolutelyContinuous _ _
    apply hκ_ac
    rw [MeasureTheory.Measure.prod_prod, hσE, zero_mul]
  have hpair : ∀ t : ℝ, 0 ≤ t →
      (∫ q : ℝ × ℝ, Real.exp (-t * q.1) ∂μ_lin) =
        ∫ x : ℝ × (ℝ × ℝ),
          Real.exp (-t * Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * W x.1 x.2
            ∂(σ.prod MeasureTheory.volume) := by
    intro t _ht
    dsimp [μ_lin]
    have hexp_cont : Continuous (fun q : ℝ × ℝ => Real.exp (-t * q.1)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_fst)
    rw [MeasureTheory.integral_map hshell_meas.aemeasurable hexp_cont.aestronglyMeasurable]
    have hexp_shell_meas : Measurable (fun x : ℝ × (ℝ × ℝ) =>
        Real.exp (-t * Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2))) :=
      (hexp_cont.comp hshell_cont).measurable
    have hlhs : (∫ x, Real.exp (-t * (shellMap x).1) ∂κ) =
        (∫⁻ x, ENNReal.ofReal (Real.exp (-t * (shellMap x).1)) ∂κ).toReal :=
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (hexp_cont.comp hshell_cont).aestronglyMeasurable
    have hrhs : (∫ x : ℝ × (ℝ × ℝ),
          Real.exp (-t * Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * W x.1 x.2
            ∂(σ.prod MeasureTheory.volume)) =
        (∫⁻ x : ℝ × (ℝ × ℝ),
          ENNReal.ofReal (Real.exp (-t * Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) * W x.1 x.2)
            ∂(σ.prod MeasureTheory.volume)).toReal :=
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (hW_nn x.1 x.2))
        (hexp_shell_meas.mul hW_meas).aestronglyMeasurable
    rw [hlhs, hrhs]
    congr 1
    dsimp only [κ, shellMap]
    have hg_meas : Measurable (fun y : ℝ × (ℝ × ℝ) =>
        ENNReal.ofReal (Real.exp (-t * Real.sqrt (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2)))) :=
      ENNReal.continuous_ofReal.measurable.comp hexp_shell_meas
    rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ hρ_meas hg_meas]
    refine MeasureTheory.lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hW_nn x.1 x.2), mul_comm]
  exact ⟨hμ_fin, hae_ge, hmac, hpair⟩

end IsingStableParticles.Proofs
