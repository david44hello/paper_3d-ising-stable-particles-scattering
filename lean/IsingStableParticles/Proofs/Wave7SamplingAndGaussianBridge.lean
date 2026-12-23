-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Proofs.BulkExterior
public import IsingStableParticles.Proofs.Wave5TorusRPAndMainBridge
public import IsingStableParticles.Proofs.Wave6LocalDiagSamplingAndMainV2
public import IsingStableParticles.Proofs.Wave6WickDescentAndResolvent

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# (`#97`–`#98`): Cylinder Sampling Discharge & Ordered-Wick Non-Gaussian Bridge

This file proves two interface-discharging bridge theorems using the concrete constructions of the earlier files:

1. **`#97` `sec5_cylinder_sampling_approx_discharge_from_columns`** (Section 5.2 & Prop. 5.3):
 - Proves the concrete `L`-step Markov path-weight sum identity (`∑_{path, path 0 = s₀} ∏_j P = 1`),
 conditional row norm bound `‖f p s₀‖ ≤ B`, and reflected-chain Gram norm bound
 `‖E_cyl h p q‖ ≤ B²` for bounded `L`-step complex observables (`‖F p path‖ ≤ B`) on any
 concrete 3D Ising torus spectrum `IsConcreteTorusSpectrum`.
 - Uses `#92` (`sec5_stationary_chain_sampling_columns_and_centered_grid_proof`) to directly
 discharge `AllShellsSystem.cylinder_sampling_approx` (`Nw = n * ⌊a w / (4π)⌋²`, single
 complex column family `a_R : Fin Nw → Fin M → ℂ`, both ordinary and time-transferred Gram
 errors `≤ (2 C B² + 1) exp(-c w)`) from `L`-step bounded complex cylinder observables on the
 centered `(π/a) ℤ² ∩ [-w/8, w/8]²` sampling grid with real/imaginary cylinder comparison error
 `≤ C B² exp(-c w)` and fixed-`w` bulk-to-continuum error `≤ exp(-c w)`.

2. **`#98` `sec5_ordered_wick_to_non_gaussian_wightman_bridge`** (Sections 1.1(a) & 5.1):
 - Uses `#94` (`sec5_ordered_wick_to_fourth_cumulant_vanishing_proof`) and `L⁴` binomial moment
 expansion on actual probability spaces `(Ω, μ)` (`AEStronglyMeasurable` + `Integrable (Y a ^ 4)`)
 to directly discharge `MainTheoremSystem.gaussian_transfer` from separated-slab ordered Wick
 approximations at arbitrarily small mesh `δ ∈ (0, δ₀]` (`M δ ≤ T`, avoiding `δ > T` empty
 partitions) and compact-test 1st–4th moment approximation.
 - Combines that discharge with `bulk_scaling_limit_proof` (short-distance fourth-cumulant limit
 `critFourthCumulant ≠ 0`) to prove `¬ IsGaussianWightman W` for every OS reconstruction `W`
 of any qualifying limiting law `X` (and in particular for the bulk scaling limit law), without
 assuming `MainTheoremSystem.gaussian_transfer`.
-/

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators

/-! ### Part 1: Concrete `L`-step Markov path normalization and `#97` -/

private lemma markov_path_prod_nonneg {α : Type*} [Fintype α]
    (P : Matrix α α ℝ) (hP_nn : ∀ s s', 0 ≤ P s s') :
    ∀ (L : ℕ) (path : Fin (L + 1) → α),
      0 ≤ ∏ j : Fin L, P (path j.castSucc) (path j.succ) := by
  intro L path
  exact Finset.prod_nonneg fun j _ => hP_nn (path j.castSucc) (path j.succ)

private lemma markov_path_sum_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (hP_row : ∀ s, (∑ s', P s s') = 1) :
    ∀ (L : ℕ) (s0 : α),
      (∑ path : Fin (L + 1) → α,
        if path 0 = s0 then (∏ j : Fin L, P (path j.castSucc) (path j.succ)) else 0) = 1 := by
  intro L
  induction L with
  | zero =>
    intro s0
    have hcard : ∑ path : Fin 1 → α, (if path 0 = s0 then (1 : ℝ) else 0) = 1 := by
      have heq : (∑ path : Fin 1 → α, if path 0 = s0 then (1 : ℝ) else 0) =
          ∑ path ∈ ({fun _ : Fin 1 => s0} : Finset (Fin 1 → α)), (1 : ℝ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext path
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; funext i; rw [Fin.eq_zero i]; exact h
        · intro h; rw [h]
      simpa using heq
    simpa using hcard
  | succ L ih =>
    intro s0
    let e : (α × (Fin (L + 1) → α)) ≃ (Fin (L + 2) → α) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun path => (path 0, fun i => path i.succ)
        left_inv := fun ⟨a, q⟩ => by
          ext
          · rfl
          · simp [Fin.cons_succ]
        right_inv := fun path => by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp }
    rw [← Fintype.sum_equiv e
      (fun p => if (e p) 0 = s0 then ∏ j : Fin (L + 1), P ((e p) j.castSucc) ((e p) j.succ) else 0)
      (fun path => if path 0 = s0 then ∏ j : Fin (L + 1), P (path j.castSucc) (path j.succ) else 0)
      (fun _ => rfl)]
    simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk, Fin.cons_zero]
    have hsplit : ∀ (a : α) (q : Fin (L + 1) → α),
        (∏ j : Fin (L + 1),
          P ((Fin.cons a q : Fin (L + 2) → α) j.castSucc)
            ((Fin.cons a q : Fin (L + 2) → α) j.succ)) =
        P a (q 0) * ∏ j : Fin L, P (q j.castSucc) (q j.succ) := by
      intro a q
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ]
    simp_rw [hsplit]
    have hzero : ∀ a : α, a ≠ s0 →
        (∑ q : Fin (L + 1) → α,
          if a = s0 then P a (q 0) * ∏ j : Fin L, P (q j.castSucc) (q j.succ) else 0) = 0 := by
      intro a ha; simp [ha]
    rw [Finset.sum_eq_single s0 (fun a _ ha => hzero a ha) (by simp)]
    simp only [↓reduceIte]
    have hpart : (∑ q : Fin (L + 1) → α, P s0 (q 0) * ∏ j : Fin L, P (q j.castSucc) (q j.succ)) =
        ∑ s1 : α, P s0 s1 *
          ∑ q : Fin (L + 1) → α,
            if q 0 = s1 then ∏ j : Fin L, P (q j.castSucc) (q j.succ) else 0 := by
      have hfib : ∀ q : Fin (L + 1) → α,
          P s0 (q 0) * (∏ j : Fin L, P (q j.castSucc) (q j.succ)) =
          ∑ s1 : α, P s0 s1 * (if q 0 = s1 then ∏ j : Fin L, P (q j.castSucc) (q j.succ) else 0) := by
        intro q
        rw [Finset.sum_eq_single (q 0) (fun s1 _ hs1 => by simp [Ne.symm hs1]) (by simp)]
        simp
      calc (∑ q : Fin (L + 1) → α, P s0 (q 0) * ∏ j : Fin L, P (q j.castSucc) (q j.succ))
          = ∑ q : Fin (L + 1) → α, ∑ s1 : α,
              P s0 s1 * (if q 0 = s1 then ∏ j : Fin L, P (q j.castSucc) (q j.succ) else 0) :=
            Finset.sum_congr rfl fun q _ => hfib q
        _ = ∑ s1 : α, ∑ q : Fin (L + 1) → α,
              P s0 s1 * (if q 0 = s1 then ∏ j : Fin L, P (q j.castSucc) (q j.succ) else 0) :=
            Finset.sum_comm
        _ = ∑ s1 : α, P s0 s1 *
              ∑ q : Fin (L + 1) → α,
                if q 0 = s1 then ∏ j : Fin L, P (q j.castSucc) (q j.succ) else 0 := by
            refine Finset.sum_congr rfl fun s1 _ => ?_
            rw [← Finset.mul_sum]
    rw [hpart]
    simp_rw [ih, mul_one]
    exact hP_row s0

private lemma cond_row_norm_le {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (hP_nn : ∀ s s', 0 ≤ P s s') (hP_row : ∀ s, (∑ s', P s s') = 1)
    {L : ℕ} (F : (Fin (L + 1) → α) → ℂ) (B : ℝ)
    (hF : ∀ path, ‖F path‖ ≤ B) (s0 : α) :
    ‖∑ path : Fin (L + 1) → α,
      if path 0 = s0 then
        ((∏ j : Fin L, P (path j.castSucc) (path j.succ) : ℝ) : ℂ) * F path
      else 0‖ ≤ B := by
  calc ‖∑ path : Fin (L + 1) → α,
          if path 0 = s0 then
            ((∏ j : Fin L, P (path j.castSucc) (path j.succ) : ℝ) : ℂ) * F path
          else 0‖
      ≤ ∑ path : Fin (L + 1) → α,
          ‖if path 0 = s0 then
            ((∏ j : Fin L, P (path j.castSucc) (path j.succ) : ℝ) : ℂ) * F path
          else 0‖ := norm_sum_le _ _
    _ ≤ ∑ path : Fin (L + 1) → α,
          (if path 0 = s0 then (∏ j : Fin L, P (path j.castSucc) (path j.succ)) else 0) * B := by
        refine Finset.sum_le_sum fun path _ => ?_
        by_cases h0 : path 0 = s0
        · simp only [h0, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hnn := markov_path_prod_nonneg P hP_nn L path
          rw [abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hF path) hnn
        · simp [h0]
    _ = (∑ path : Fin (L + 1) → α,
          if path 0 = s0 then (∏ j : Fin L, P (path j.castSucc) (path j.succ)) else 0) * B := by
        rw [← Finset.sum_mul]
    _ = 1 * B := by rw [markov_path_sum_eq_one P hP_row L s0]
    _ = B := one_mul B

private lemma gram_markov_norm_le {α : Type*} [Fintype α]
    (π : α → ℝ) (P : Matrix α α ℝ)
    (hπ_nn : ∀ s, 0 ≤ π s) (hπ_sum : (∑ s, π s) = 1)
    (hPh_nn : ∀ s u, 0 ≤ P s u) (hPh_row : ∀ s, (∑ u, P s u) = 1)
    (f g : α → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ s, ‖f s‖ ≤ B) (hg : ∀ u, ‖g u‖ ≤ B) :
    ‖∑ s : α, ∑ u : α, ((π s * P s u : ℝ) : ℂ) * star (f s) * g u‖ ≤ B ^ 2 := by
  calc ‖∑ s : α, ∑ u : α, ((π s * P s u : ℝ) : ℂ) * star (f s) * g u‖
      ≤ ∑ s : α, ‖∑ u : α, ((π s * P s u : ℝ) : ℂ) * star (f s) * g u‖ := norm_sum_le _ _
    _ ≤ ∑ s : α, ∑ u : α, ‖((π s * P s u : ℝ) : ℂ) * star (f s) * g u‖ :=
        Finset.sum_le_sum fun s _ => norm_sum_le _ _
    _ ≤ ∑ s : α, ∑ u : α, (π s * P s u) * B ^ 2 := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun u _ => ?_
        have hw_nn : 0 ≤ π s * P s u := mul_nonneg (hπ_nn s) (hPh_nn s u)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn,
            norm_star]
        have hfg : ‖f s‖ * ‖g u‖ ≤ B ^ 2 := by
          rw [sq]
          exact mul_le_mul (hf s) (hg u) (norm_nonneg _) hB
        calc π s * P s u * ‖f s‖ * ‖g u‖
            = (π s * P s u) * (‖f s‖ * ‖g u‖) := by ring
          _ ≤ (π s * P s u) * B ^ 2 := mul_le_mul_of_nonneg_left hfg hw_nn
    _ = (∑ s : α, π s * (∑ u : α, P s u)) * B ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ s : α, π s * 1) * B ^ 2 := by simp_rw [hPh_row]
    _ = 1 * B ^ 2 := by simp [hπ_sum]
    _ = B ^ 2 := one_mul _

/-- `#97` (`sec5_cylinder_sampling_approx_discharge_from_columns`):
1. Concrete `L`-step Markov path normalization, conditional row norm bound `‖f p s₀‖ ≤ B`, and
 reflected-chain Gram norm bound `‖E_cyl h p q‖ ≤ B²` for bounded `L`-step complex observables on
 any concrete 3D Ising torus spectrum `IsConcreteTorusSpectrum`.
2. Direct discharge of `AllShellsSystem.cylinder_sampling_approx` via `#92`
 (`sec5_stationary_chain_sampling_columns_and_centered_grid_proof`), constructing ONE complex
 column family `a_R : Fin Nw → Fin M → ℂ` (`Nw = n * ⌊a w / (4π)⌋²`) matching both ordinary and
 time-transferred continuum Gram matrices within `(2 C B² + 1) exp(-c w)` from `L`-step bounded
 complex cylinder observables on the centered `(π/a) ℤ² ∩ [-w/8, w/8]²` grid. -/
theorem sec5_cylinder_sampling_approx_discharge_from_columns_proof
    {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (torus : TorusCountSystem reg seq)
    (fiber : ∀ (b : ℝ), torus.m ≤ b → b < 2 * torus.m → SpectralFiberSystem)
    (h_cyl_sampling :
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
            ∃ (C_cmp B_obs c_cmp : ℝ) (w_s : ℕ),
              0 ≤ C_cmp ∧ 0 ≤ B_obs ∧ 0 < c_cmp ∧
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
                    let _ := prod_neZero_of_pos seq k w hw
                    let P := markovKernelOfPerron
                      (torusTransferMatrix w w (seq.R k) (seq.β k) (seq.h k))
                      (torus.perron k w w hw hw) (torus.perronVec k w w hw hw)
                    let π := stationaryLawOfPerron (torus.perronVec k w w hw hw)
                    let h_t := Nat.floor ((seq.R k : ℝ) * t)
                    ∃ (L : ℕ)
                      (F : (Fin n × Fin d × Fin d) →
                        (Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k))) → ℂ)
                      (z_bulk_0 z_bulk_t : (Fin n × Fin d × Fin d) → (Fin n × Fin d × Fin d) → ℂ),
                      (∀ p path, ‖F p path‖ ≤ B_obs) ∧
                      ∀ p q : Fin n × Fin d × Fin d,
                        let E_cyl : ℕ → ℂ := fun h =>
                          ∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
                          ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
                            ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
                              (P ^ h) (pathL (Fin.last L)) (pathR 0) *
                              (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
                            star (F p (fun m => pathL m.rev)) * F q pathR
                        |(E_cyl 0).re - (z_bulk_0 p q).re| ≤
                          C_cmp * B_obs ^ 2 * Real.exp (-c_cmp * (w : ℝ)) ∧
                        |(E_cyl 0).im - (z_bulk_0 p q).im| ≤
                          C_cmp * B_obs ^ 2 * Real.exp (-c_cmp * (w : ℝ)) ∧
                        ‖z_bulk_0 p q - @inner ℂ PhysSpace _ (aVec_grid p) (aVec_grid q)‖ ≤
                          Real.exp (-c_cmp * (w : ℝ)) ∧
                        |(E_cyl h_t).re - (z_bulk_t p q).re| ≤
                          C_cmp * B_obs ^ 2 * Real.exp (-c_cmp * (w : ℝ)) ∧
                        |(E_cyl h_t).im - (z_bulk_t p q).im| ≤
                          C_cmp * B_obs ^ 2 * Real.exp (-c_cmp * (w : ℝ)) ∧
                        ‖z_bulk_t p q - @inner ℂ PhysSpace _ (aVec_grid p) (T_H (aVec_grid q))‖ ≤
                          Real.exp (-c_cmp * (w : ℝ))) :
    (∀ (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β h_field : ℝ),
       0 < β →
       letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
       letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
       ∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ)
         (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
         IsConcreteTorusSpectrum w1 w2 R β h_field S lam ξ →
         let P := markovKernelOfPerron (torusTransferMatrix w1 w2 R β h_field) lam ξ
         let π := stationaryLawOfPerron ξ
         ∀ {N L : ℕ} (F : Fin N → (Fin (L + 1) → SpinConfig (TorusRow w1 w2 R)) → ℂ)
           (B : ℝ), 0 ≤ B → (∀ p path, ‖F p path‖ ≤ B) →
           let f : Fin N → SpinConfig (TorusRow w1 w2 R) → ℂ := fun p s0 =>
             ∑ path : Fin (L + 1) → SpinConfig (TorusRow w1 w2 R),
               if path 0 = s0 then
                 ((∏ m : Fin L, P (path m.castSucc) (path m.succ) : ℝ) : ℂ) * F p path
               else 0
           (∀ (p : Fin N) (s0 : SpinConfig (TorusRow w1 w2 R)), ‖f p s0‖ ≤ B) ∧
           (∀ (h : ℕ) (p q : Fin N),
             ‖∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w1 w2 R),
              ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w1 w2 R),
                ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
                  (P ^ h) (pathL (Fin.last L)) (pathR 0) *
                  (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
                star (F p (fun m => pathL m.rev)) * F q pathR‖ ≤ B ^ 2)) ∧
    (∀ (b : ℝ) (h1 : torus.m ≤ b) (h2 : b < 2 * torus.m),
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
                  let _ := prod_neZero_of_pos seq k w hw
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
                        C_n * Real.exp (-c_cmp * (w : ℝ))) := by
  have h92 := sec5_stationary_chain_sampling_columns_and_centered_grid_proof
  refine ⟨?_, ?_⟩
  · -- Clause 1: Concrete L-step conditional-row norm bound & reflected-chain Gram norm bound
    intro w1 w2 R hw1 hw2 hR β h_field hβ M hM S lam ξ hC P π N L F B hB hF
    let _ : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    let _ : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    have h89 := (torus_transfer_concrete_reflection_positivity_and_semigroup_proof
      w1 w2 R hw1 hw2 hR β h_field hβ).2 S lam ξ hC
    have hπ_pos := h89.1.1
    have hπ_sum := h89.1.2.1
    have hPn_nn := h89.1.2.2.1
    have hPn_row := h89.1.2.2.2.1
    have hP_nn : ∀ s s', 0 ≤ P s s' := by
      intro s s'; simpa [P, pow_one] using hPn_nn 1 s s'
    have hP_row : ∀ s, (∑ s', P s s') = 1 := by
      intro s; simpa [P, pow_one] using hPn_row 1 s
    let f : Fin N → SpinConfig (TorusRow w1 w2 R) → ℂ := fun p s0 =>
      ∑ path : Fin (L + 1) → SpinConfig (TorusRow w1 w2 R),
        if path 0 = s0 then
          ((∏ m : Fin L, P (path m.castSucc) (path m.succ) : ℝ) : ℂ) * F p path
        else 0
    have hf_bd : ∀ (p : Fin N) (s0 : SpinConfig (TorusRow w1 w2 R)), ‖f p s0‖ ≤ B :=
      fun p s0 => cond_row_norm_le P hP_nn hP_row (F p) B (hF p) s0
    refine ⟨hf_bd, ?_⟩
    intro h p q
    have hred := h92.2.1 w1 w2 R hw1 hw2 hR β h_field hβ S lam ξ hC F h p q
    rw [hred]
    exact gram_markov_norm_le π (P ^ h) (fun s => (hπ_pos s).le) hπ_sum
      (hPn_nn h) (hPn_row h) (f p) (f q) B hB (hf_bd p) (hf_bd q)
  · -- Clause 2: Direct discharge of `AllShellsSystem.cylinder_sampling_approx`
    intro b h1 h2 y0 y a t ε hby0 hy0y hy2m ha hba ht hε n hn e hy0_bd hortho
    obtain ⟨C_cmp, B_obs, c_cmp, w_s, hC_nn, hB_nn, hc_pos, hgrid_data⟩ :=
      h_cyl_sampling b h1 h2 y0 y a t ε hby0 hy0y hy2m ha hba ht hε n hn e hy0_bd hortho
    refine ⟨2 * C_cmp * B_obs ^ 2 + 1, c_cmp, w_s, by positivity, hc_pos, ?_⟩
    intro j hw_s
    let w := 2 ^ j
    have hw : 1 ≤ w := Nat.one_le_two_pow
    let d := Nat.floor (a * (w : ℝ) / (4 * Real.pi))
    let Nw : ℕ := n * d ^ 2
    have hgrid92 := h92.2.2.1 a ha n w
    have hcard : Fintype.card (Fin n × Fin d × Fin d) = Nw := hgrid92.1
    have hcoord : ∀ i : Fin d,
        let k : ℤ := (i : ℤ) - ((d / 2 : ℕ) : ℤ)
        |(k : ℝ)| ≤ (d : ℝ) / 2 ∧ |(k : ℝ) * (Real.pi / a)| ≤ (w : ℝ) / 8 :=
      hgrid92.2
    obtain ⟨v_grid, aVec_grid, T_H, hv_ortho, hTH_contr, hv_lower, haVec_approx, k_s, hk_data⟩ :=
      hgrid_data j hw_s hcoord
    let eGrid : (Fin n × Fin d × Fin d) ≃ Fin Nw := Fintype.equivFinOfCardEq hcard
    let v : Fin Nw → PhysSpace := fun p => v_grid (eGrid.symm p)
    let aVec : Fin Nw → PhysSpace := fun p => aVec_grid (eGrid.symm p)
    refine ⟨v, aVec, T_H, ?_, hTH_contr, ?_, ?_, k_s, ?_⟩
    · intro p q
      dsimp only [v]
      rw [hv_ortho (eGrid.symm p) (eGrid.symm q)]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : eGrid.symm p ≠ eGrid.symm q := fun h => hpq (eGrid.symm.injective h)
        simp [hpq, hne]
    · intro p
      exact hv_lower (eGrid.symm p)
    · intro p
      exact haVec_approx (eGrid.symm p)
    · intro k hk
      let _ := prod_neZero_of_pos seq k w hw
      let M := Fintype.card (SpinConfig (TorusRow w w (seq.R k)))
      let S := torus.spec k w w hw hw
      let t_R : ℝ := ((Nat.floor ((seq.R k : ℝ) * t) : ℕ) : ℝ) / (seq.R k : ℝ)
      let P := markovKernelOfPerron
        (torusTransferMatrix w w (seq.R k) (seq.β k) (seq.h k))
        (torus.perron k w w hw hw) (torus.perronVec k w w hw hw)
      let π := stationaryLawOfPerron (torus.perronVec k w w hw hw)
      let h_t := Nat.floor ((seq.R k : ℝ) * t)
      obtain ⟨L, F, z_bulk_0, z_bulk_t, _hF_bd, hF_err⟩ := hk_data k hk
      let F' : Fin Nw → (Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k))) → ℂ :=
        fun p path => F (eGrid.symm p) path
      let f' : Fin Nw → SpinConfig (TorusRow w w (seq.R k)) → ℂ := fun p s0 =>
        ∑ path : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
          if path 0 = s0 then
            ((∏ m : Fin L, P (path m.castSucc) (path m.succ) : ℝ) : ℂ) * F' p path
          else 0
      obtain ⟨a_R, ha_h, ha_0, ha_t⟩ :=
        h92.1 w w (seq.R k) hw hw (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k)
          S (torus.perron k w w hw hw) (torus.perronVec k w w hw hw)
          (torus.isConcrete k w w hw hw) f'
      refine ⟨a_R, fun p q => ?_⟩
      have herr_pq := hF_err (eGrid.symm p) (eGrid.symm q)
      have hred0 := h92.2.1 w w (seq.R k) hw hw (seq.R_ge_three k) (seq.β k) (seq.h k)
        (seq.β_pos k) S (torus.perron k w w hw hw) (torus.perronVec k w w hw hw)
        (torus.isConcrete k w w hw hw) F' 0 p q
      have hredt := h92.2.1 w w (seq.R k) hw hw (seq.R_ge_three k) (seq.β k) (seq.h k)
        (seq.β_pos k) S (torus.perron k w w hw hw) (torus.perronVec k w w hw hw)
        (torus.isConcrete k w w hw hw) F' h_t p q
      have hgram0_eq :
          (∑ r : Fin M, star (a_R p r) * a_R q r) =
          ∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
          ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
            ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
              (P ^ 0) (pathL (Fin.last L)) (pathR 0) *
              (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
            star (F (eGrid.symm p) (fun m => pathL m.rev)) * F (eGrid.symm q) pathR := by
        have hdiag0 :
            (∑ s : SpinConfig (TorusRow w w (seq.R k)),
             ∑ u : SpinConfig (TorusRow w w (seq.R k)),
               ((π s * (P ^ 0) s u : ℝ) : ℂ) * star (f' p s) * f' q u) =
            ∑ s : SpinConfig (TorusRow w w (seq.R k)),
              ((π s : ℝ) : ℂ) * star (f' p s) * f' q s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [pow_zero]
          rw [Finset.sum_eq_single s]
          · simp [Matrix.one_apply_eq]
          · intro u _ hus
            simp [Matrix.one_apply_ne (Ne.symm hus)]
          · simp
        calc (∑ r : Fin M, star (a_R p r) * a_R q r)
            = ∑ s : SpinConfig (TorusRow w w (seq.R k)),
                ((π s : ℝ) : ℂ) * star (f' p s) * f' q s := (ha_0 p q).symm
          _ = ∑ s : SpinConfig (TorusRow w w (seq.R k)),
              ∑ u : SpinConfig (TorusRow w w (seq.R k)),
                ((π s * (P ^ 0) s u : ℝ) : ℂ) * star (f' p s) * f' q u := hdiag0.symm
          _ = _ := hred0.symm
      have hgramt_eq :
          (∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) =
          ∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
          ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w (seq.R k)),
            ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
              (P ^ h_t) (pathL (Fin.last L)) (pathR 0) *
              (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
            star (F (eGrid.symm p) (fun m => pathL m.rev)) * F (eGrid.symm q) pathR := by
        calc (∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r)
            = ∑ s : SpinConfig (TorusRow w w (seq.R k)),
              ∑ u : SpinConfig (TorusRow w w (seq.R k)),
                ((π s * (P ^ h_t) s u : ℝ) : ℂ) * star (f' p s) * f' q u := (ha_t t p q).symm
          _ = _ := hredt.symm
      constructor
      · rw [hgram0_eq]
        exact h92.2.2.2 C_cmp B_obs c_cmp (w : ℝ) _ (z_bulk_0 (eGrid.symm p) (eGrid.symm q))
          (@inner ℂ PhysSpace _ (aVec p) (aVec q)) hC_nn hB_nn
          herr_pq.1 herr_pq.2.1 herr_pq.2.2.1
      · rw [hgramt_eq]
        exact h92.2.2.2 C_cmp B_obs c_cmp (w : ℝ) _ (z_bulk_t (eGrid.symm p) (eGrid.symm q))
          (@inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))) hC_nn hB_nn
          herr_pq.2.2.2.1 herr_pq.2.2.2.2.1 herr_pq.2.2.2.2.2

/-! ### Part 2: `L⁴` binomial shift helpers and `#98` -/

private lemma abs_pow_le_one_add_pow_four (x : ℝ) :
    |x| ≤ 1 + x ^ 4 ∧ |x ^ 2| ≤ 1 + x ^ 4 ∧ |x ^ 3| ≤ 1 + x ^ 4 := by
  have h1 : |x| ≤ 1 + x ^ 4 := by
    by_cases hx : |x| ≤ 1
    · have h4 : 0 ≤ x ^ 4 := by positivity
      linarith
    · have hx' : 1 < |x| := lt_of_not_ge hx
      have hge1 : 1 ≤ |x| := hx'.le
      have h4 : |x| ≤ |x| ^ 4 := by
        have h2 : |x| ≤ |x| * |x| := le_mul_of_one_le_right (abs_nonneg x) hge1
        have h3 : |x| * |x| ≤ |x| * |x| * |x| :=
          le_mul_of_one_le_right (mul_nonneg (abs_nonneg x) (abs_nonneg x)) hge1
        have h4' : |x| * |x| * |x| ≤ |x| * |x| * |x| * |x| :=
          le_mul_of_one_le_right (by positivity) hge1
        calc |x| ≤ |x| * |x| * |x| * |x| := le_trans h2 (le_trans h3 h4')
          _ = |x| ^ 4 := by ring
      have heq : |x| ^ 4 = x ^ 4 := by
        have : |x| ^ 2 = x ^ 2 := sq_abs x
        calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          _ = (x ^ 2) ^ 2 := by rw [this]
          _ = x ^ 4 := by ring
      linarith
  have h2 : |x ^ 2| ≤ 1 + x ^ 4 := by
    rw [abs_of_nonneg (sq_nonneg x)]
    nlinarith [sq_nonneg (x ^ 2 - 1)]
  have h3 : |x ^ 3| ≤ 1 + x ^ 4 := by
    rw [abs_pow]
    by_cases hx : |x| ≤ 1
    · have h3le : |x| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      have h4 : 0 ≤ x ^ 4 := by positivity
      linarith
    · have hx' : 1 < |x| := lt_of_not_ge hx
      have h4 : |x| ^ 3 ≤ |x| ^ 4 := by
        calc |x| ^ 3 = |x| ^ 3 * 1 := (mul_one _).symm
          _ ≤ |x| ^ 3 * |x| := mul_le_mul_of_nonneg_left hx'.le (by positivity)
          _ = |x| ^ 4 := by ring
      have heq : |x| ^ 4 = x ^ 4 := by
        have : |x| ^ 2 = x ^ 2 := sq_abs x
        calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          _ = (x ^ 2) ^ 2 := by rw [this]
          _ = x ^ 4 := by ring
      linarith
  exact ⟨h1, h2, h3⟩

private lemma fin_sum_pow_two_eq {M : ℕ} (u : Fin M → ℝ) :
    (∑ a : Fin M, u a) ^ 2 = ∑ a : Fin M, ∑ b : Fin M, u a * u b := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

private lemma fin_sum_pow_four_eq {M : ℕ} (u : Fin M → ℝ) :
    (∑ a : Fin M, u a) ^ 4 =
      ∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M, u a * u b * u c * u d := by
  have hsq : (∑ a : Fin M, u a) ^ 4 = ((∑ a : Fin M, u a) ^ 2) ^ 2 := by ring
  rw [hsq, fin_sum_pow_two_eq, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

private lemma slab_sum_integrability_and_binomial_moments
    {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (hμ : μ Set.univ = 1)
    (M : ℕ) (Y : Fin M → Ω → ℝ) (C δ m₁ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hY_meas : ∀ a : Fin M, AEStronglyMeasurable (Y a) μ)
    (hY_int4 : ∀ a : Fin M, Integrable (fun ω => (Y a ω) ^ 4) μ)
    (hY_bd4 : ∀ a : Fin M, (∫ ω, (Y a ω) ^ 4 ∂μ) ≤ C ^ 4 * δ ^ 4) :
    let S : Ω → ℝ := fun ω => ∑ a : Fin M, Y a ω
    Integrable S μ ∧ Integrable (fun ω => (S ω) ^ 2) μ ∧
    Integrable (fun ω => (S ω) ^ 3) μ ∧ Integrable (fun ω => (S ω) ^ 4) μ ∧
    (∫ ω, (S ω) ^ 2 ∂μ = ∑ a : Fin M, ∑ b : Fin M, ∫ ω, Y a ω * Y b ω ∂μ) ∧
    (∫ ω, (S ω) ^ 4 ∂μ =
      ∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
        ∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂μ) ∧
    (∫ ω, (m₁ + S ω) ∂μ = m₁ + ∫ ω, S ω ∂μ) ∧
    (∫ ω, (m₁ + S ω) ^ 2 ∂μ =
      (∫ ω, (S ω) ^ 2 ∂μ) + 2 * m₁ * (∫ ω, S ω ∂μ) + m₁ ^ 2) ∧
    (∫ ω, (m₁ + S ω) ^ 3 ∂μ =
      (∫ ω, (S ω) ^ 3 ∂μ) + 3 * m₁ * (∫ ω, (S ω) ^ 2 ∂μ) +
        3 * m₁ ^ 2 * (∫ ω, S ω ∂μ) + m₁ ^ 3) ∧
    (∫ ω, (m₁ + S ω) ^ 4 ∂μ =
      (∫ ω, (S ω) ^ 4 ∂μ) + 4 * m₁ * (∫ ω, (S ω) ^ 3 ∂μ) +
        6 * m₁ ^ 2 * (∫ ω, (S ω) ^ 2 ∂μ) + 4 * m₁ ^ 3 * (∫ ω, S ω ∂μ) + m₁ ^ 4) := by
  have : IsProbabilityMeasure μ := ⟨hμ⟩
  have h94 := sec5_ordered_wick_to_fourth_cumulant_vanishing_proof
  have hpair_quad := h94.2.1 μ hμ M Y C δ hC hδ hY_meas hY_int4 hY_bd4
  have hint2_ab : ∀ a b : Fin M, Integrable (fun ω => Y a ω * Y b ω) μ :=
    fun a b => (hpair_quad.1 a b).1
  have hint4_abcd : ∀ a b c d : Fin M,
      Integrable (fun ω => Y a ω * Y b ω * Y c ω * Y d ω) μ :=
    fun a b c d => (hpair_quad.2 a b c d).1
  let S : Ω → ℝ := fun ω => ∑ a : Fin M, Y a ω
  have hS_meas : AEStronglyMeasurable S μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ => hY_meas a
  have hS2_eq : (fun ω => (S ω) ^ 2) = fun ω => ∑ a : Fin M, ∑ b : Fin M, Y a ω * Y b ω := by
    funext ω; exact fin_sum_pow_two_eq (fun a => Y a ω)
  have hS4_eq : (fun ω => (S ω) ^ 4) =
      fun ω => ∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
        Y a ω * Y b ω * Y c ω * Y d ω := by
    funext ω; exact fin_sum_pow_four_eq (fun a => Y a ω)
  have hS2_int : Integrable (fun ω => (S ω) ^ 2) μ := by
    rw [hS2_eq]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint2_ab a b
  have hS4_int : Integrable (fun ω => (S ω) ^ 4) μ := by
    rw [hS4_eq]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hint4_abcd a b c d
  have hdom_int : Integrable (fun ω => (1 : ℝ) + (S ω) ^ 4) μ :=
    (integrable_const (1 : ℝ)).add hS4_int
  have hS1_int : Integrable S μ :=
    hdom_int.mono' hS_meas (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using (abs_pow_le_one_add_pow_four (S ω)).1)
  have hS3_int : Integrable (fun ω => (S ω) ^ 3) μ :=
    hdom_int.mono' (hS_meas.pow 3) (Filter.Eventually.of_forall fun ω => by
      simpa [Real.norm_eq_abs] using (abs_pow_le_one_add_pow_four (S ω)).2.2)
  have hS2_sum : (∫ ω, (S ω) ^ 2 ∂μ) = ∑ a : Fin M, ∑ b : Fin M, ∫ ω, Y a ω * Y b ω ∂μ := by
    rw [hS2_eq, integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hint2_ab a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact integral_finsetSum _ (fun b _ => hint2_ab a b)
  have hS4_sum : (∫ ω, (S ω) ^ 4 ∂μ) =
      ∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M,
        ∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂μ := by
    rw [hS4_eq, integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hint4_abcd a b c d)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ (fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hint4_abcd a b c d)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ fun d _ => hint4_abcd a b c d)]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact integral_finsetSum _ (fun d _ => hint4_abcd a b c d)
  have hconst_int : ∀ c : ℝ, (∫ _ : Ω, c ∂μ) = c := fun c => by
    simp [integral_const]
  have hbin1 : (∫ ω, (m₁ + S ω) ∂μ) = m₁ + ∫ ω, S ω ∂μ := by
    rw [integral_add (integrable_const m₁) hS1_int, hconst_int]
  have hbin2 : (∫ ω, (m₁ + S ω) ^ 2 ∂μ) =
      (∫ ω, (S ω) ^ 2 ∂μ) + 2 * m₁ * (∫ ω, S ω ∂μ) + m₁ ^ 2 := by
    have hfun : (fun ω => (m₁ + S ω) ^ 2) =
        fun ω => ((S ω) ^ 2 + (2 * m₁) * S ω) + m₁ ^ 2 := by funext ω; ring
    have hi1 : Integrable (fun ω => (2 * m₁) * S ω) μ := hS1_int.const_mul (2 * m₁)
    have hi2 : Integrable (fun ω => (S ω) ^ 2 + (2 * m₁) * S ω) μ := hS2_int.add hi1
    rw [hfun, integral_add hi2 (integrable_const (m₁ ^ 2)), integral_add hS2_int hi1,
        integral_const_mul, hconst_int]
  have hbin3 : (∫ ω, (m₁ + S ω) ^ 3 ∂μ) =
      (∫ ω, (S ω) ^ 3 ∂μ) + 3 * m₁ * (∫ ω, (S ω) ^ 2 ∂μ) +
        3 * m₁ ^ 2 * (∫ ω, S ω ∂μ) + m₁ ^ 3 := by
    have hfun : (fun ω => (m₁ + S ω) ^ 3) =
        fun ω => (((S ω) ^ 3 + (3 * m₁) * (S ω) ^ 2) + (3 * m₁ ^ 2) * S ω) + m₁ ^ 3 := by
      funext ω; ring
    have hi1 : Integrable (fun ω => (3 * m₁) * (S ω) ^ 2) μ := hS2_int.const_mul (3 * m₁)
    have hi2 : Integrable (fun ω => (3 * m₁ ^ 2) * S ω) μ := hS1_int.const_mul (3 * m₁ ^ 2)
    have hi12 : Integrable (fun ω => (S ω) ^ 3 + (3 * m₁) * (S ω) ^ 2) μ := hS3_int.add hi1
    have hi123 : Integrable (fun ω => ((S ω) ^ 3 + (3 * m₁) * (S ω) ^ 2) + (3 * m₁ ^ 2) * S ω) μ :=
      hi12.add hi2
    rw [hfun, integral_add hi123 (integrable_const (m₁ ^ 3)), integral_add hi12 hi2,
        integral_add hS3_int hi1, integral_const_mul, integral_const_mul, hconst_int]
  have hbin4 : (∫ ω, (m₁ + S ω) ^ 4 ∂μ) =
      (∫ ω, (S ω) ^ 4 ∂μ) + 4 * m₁ * (∫ ω, (S ω) ^ 3 ∂μ) +
        6 * m₁ ^ 2 * (∫ ω, (S ω) ^ 2 ∂μ) + 4 * m₁ ^ 3 * (∫ ω, S ω ∂μ) + m₁ ^ 4 := by
    have hfun : (fun ω => (m₁ + S ω) ^ 4) =
        fun ω => ((((S ω) ^ 4 + (4 * m₁) * (S ω) ^ 3) + (6 * m₁ ^ 2) * (S ω) ^ 2) +
          (4 * m₁ ^ 3) * S ω) + m₁ ^ 4 := by
      funext ω; ring
    have hi1 : Integrable (fun ω => (4 * m₁) * (S ω) ^ 3) μ := hS3_int.const_mul (4 * m₁)
    have hi2 : Integrable (fun ω => (6 * m₁ ^ 2) * (S ω) ^ 2) μ := hS2_int.const_mul (6 * m₁ ^ 2)
    have hi3 : Integrable (fun ω => (4 * m₁ ^ 3) * S ω) μ := hS1_int.const_mul (4 * m₁ ^ 3)
    have ha1 : Integrable (fun ω => (S ω) ^ 4 + (4 * m₁) * (S ω) ^ 3) μ := hS4_int.add hi1
    have ha2 : Integrable (fun ω => ((S ω) ^ 4 + (4 * m₁) * (S ω) ^ 3) +
        (6 * m₁ ^ 2) * (S ω) ^ 2) μ := ha1.add hi2
    have ha3 : Integrable (fun ω => (((S ω) ^ 4 + (4 * m₁) * (S ω) ^ 3) +
        (6 * m₁ ^ 2) * (S ω) ^ 2) + (4 * m₁ ^ 3) * S ω) μ := ha2.add hi3
    rw [hfun, integral_add ha3 (integrable_const (m₁ ^ 4)), integral_add ha2 hi3,
        integral_add ha1 hi2, integral_add hS4_int hi1,
        integral_const_mul, integral_const_mul, integral_const_mul, hconst_int]
  exact ⟨hS1_int, hS2_int, hS3_int, hS4_int, hS2_sum, hS4_sum, hbin1, hbin2, hbin3, hbin4⟩

/-- `#98` (`sec5_ordered_wick_to_non_gaussian_wightman_bridge`):
Discharges `MainTheoremSystem.gaussian_transfer` directly via `#94`
(`sec5_ordered_wick_to_fourth_cumulant_vanishing_proof`) from separated-slab ordered Wick
approximations on actual probability spaces `(Ω, μ)` (explicitly keeping `AEStronglyMeasurable`
and fourth-power integrability `Integrable (fun ω => (Y a ω) ^ 4) μ`, and requiring small mesh
`δ ∈ (0, δ₀]` with `M δ ≤ T` for each `δ₀ > 0` to avoid `δ > T` empty-partition pathologies) plus
compact-test 1st–4th moment approximation, and combines this with `bulk_scaling_limit_proof`
(`shortDist_fourthCumulant_tendsto` + `critFourthCumulant_ne_zero`) to prove
`¬ IsGaussianWightman W` for every OS reconstruction `W` of any qualifying limiting law `X`
(and in particular for the bulk scaling limit law), WITHOUT assuming `gaussian_transfer`. -/
theorem sec5_ordered_wick_to_non_gaussian_wightman_bridge_proof
    {reg : Regime} {seq : RegimeSequence reg} {PhysSpace : Type}
    (bulk : BulkScalingSystem reg seq PhysSpace)
    (IsOSReconstructionOf : ReconstructedWightmanData bulk.Test PhysSpace → bulk.LimitLaw → Prop)
    (IsGaussianWightman : ReconstructedWightmanData bulk.Test PhysSpace → Prop)
    (IsCompactTest : bulk.Test → Prop)
    (hcompact_approx :
      ∀ (X : bulk.LimitLaw) (f : bulk.Test),
        ∃ g : ℕ → bulk.Test,
          (∀ n : ℕ, IsCompactTest (g n)) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 1 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 1 (fun _ => f))) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 2 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 2 (fun _ => f))) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 3 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 3 (fun _ => f))) ∧
          Filter.Tendsto (fun n => bulk.lawMom X 4 (fun _ => g n)) Filter.atTop
            (nhds (bulk.lawMom X 4 (fun _ => f))))
    (hordered_wick :
      ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → IsGaussianWightman W →
        ∀ g : bulk.Test, IsCompactTest g →
          ∃ (r : ℕ) (C T : ℝ), 0 ≤ C ∧ 0 ≤ T ∧
            ∀ δ0 : ℝ, 0 < δ0 →
              ∃ (δ : ℝ) (M : ℕ) (Ω : Type) (_ : MeasurableSpace Ω)
                (μ : MeasureTheory.Measure Ω) (Y : Fin M → Ω → ℝ),
                0 < δ ∧ δ ≤ δ0 ∧ (M : ℝ) * δ ≤ T ∧ μ Set.univ = 1 ∧
                (∀ a : Fin M, MeasureTheory.AEStronglyMeasurable (Y a) μ) ∧
                (∀ a : Fin M, MeasureTheory.Integrable (fun ω => (Y a ω) ^ 4) μ) ∧
                (∀ a : Fin M, (∫ ω, (Y a ω) ^ 4 ∂μ) ≤ C ^ 4 * δ ^ 4) ∧
                (let m1 := bulk.lawMom X 1 (fun _ => g)
                 let S : Ω → ℝ := fun ω => ∑ a : Fin M, Y a ω
                 bulk.lawMom X 1 (fun _ => g) = ∫ ω, (m1 + S ω) ∂μ ∧
                 bulk.lawMom X 2 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 2 ∂μ ∧
                 bulk.lawMom X 3 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 3 ∂μ ∧
                 bulk.lawMom X 4 (fun _ => g) = ∫ ω, (m1 + S ω) ^ 4 ∂μ) ∧
                (∀ α : Fin 4 → Fin M,
                  (∀ u v : Fin 4, u ≠ v → (r : ℤ) < |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)|) →
                  (∫ ω, Y (α 0) ω * Y (α 1) ω * Y (α 2) ω * Y (α 3) ω ∂μ) =
                    (∫ ω, Y (α 0) ω * Y (α 1) ω ∂μ) * (∫ ω, Y (α 2) ω * Y (α 3) ω ∂μ) +
                    (∫ ω, Y (α 0) ω * Y (α 2) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 3) ω ∂μ) +
                    (∫ ω, Y (α 0) ω * Y (α 3) ω ∂μ) * (∫ ω, Y (α 1) ω * Y (α 2) ω ∂μ))) :
    (∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
      IsOSReconstructionOf W X → IsGaussianWightman W →
      ∀ f : bulk.Test, bulk.fourthCumulantLaw X f = 0) ∧
    (∀ (X : bulk.LimitLaw),
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop
        (nhds (bulk.lawCharFn X f))) →
      ∀ (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → ¬ IsGaussianWightman W) ∧
    (∃ X : bulk.LimitLaw,
      (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop
        (nhds (bulk.lawCharFn X f))) ∧
      (∀ (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → ¬ IsGaussianWightman W)) := by
  have h94 := sec5_ordered_wick_to_fourth_cumulant_vanishing_proof
  have hgauss_transfer :
      ∀ (X : bulk.LimitLaw) (W : ReconstructedWightmanData bulk.Test PhysSpace),
        IsOSReconstructionOf W X → IsGaussianWightman W →
        ∀ f : bulk.Test, bulk.fourthCumulantLaw X f = 0 := by
    intro X W hOS hG f
    have hcompact_zero : ∀ g : bulk.Test, IsCompactTest g → bulk.fourthCumulantLaw X g = 0 := by
      intro g hg
      obtain ⟨r, C, T, hC, hT, hwick⟩ := hordered_wick X W hOS hG g hg
      let m1 := bulk.lawMom X 1 (fun _ => g)
      let m2 := bulk.lawMom X 2 (fun _ => g)
      let m3 := bulk.lawMom X 3 (fun _ => g)
      let m4 := bulk.lawMom X 4 (fun _ => g)
      let c2 := m2 - m1 ^ 2
      let c3 := m3 - 3 * m1 * c2 - m1 ^ 3
      let c4 := m4 - 4 * m1 * c3 - 6 * m1 ^ 2 * c2 - m1 ^ 4
      have hc4_bound : ∀ δ0 : ℝ, 0 < δ0 →
          |c4 - 3 * c2 ^ 2| ≤ 24 * (2 * (r : ℝ) + 1) * C ^ 4 * T ^ 3 * δ0 := by
        intro δ0 hδ0
        obtain ⟨δ, M, Ω, hΩ, μ, Y, hδ_pos, hδ_le, hMδ, hμ, hY_meas, hY_int4, hY_bd4, hmom_eq,
          hsep_wick⟩ := hwick δ0 hδ0
        have hbin := slab_sum_integrability_and_binomial_moments μ hμ M Y C δ m1 hC hδ_pos.le
          hY_meas hY_int4 hY_bd4
        have hS0 : (∫ ω, (∑ a : Fin M, Y a ω) ∂μ) = 0 := by
          have h1 := hmom_eq.1
          rw [hbin.2.2.2.2.2.2.1] at h1
          linarith
        have hS2_eq_c2 : (∫ ω, (∑ a : Fin M, Y a ω) ^ 2 ∂μ) = c2 := by
          have h2 := hmom_eq.2.1
          rw [hbin.2.2.2.2.2.2.2.1, hS0] at h2
          dsimp only [c2, m2, m1] at *
          linarith
        have hS3_eq_c3 : (∫ ω, (∑ a : Fin M, Y a ω) ^ 3 ∂μ) = c3 := by
          have h3 := hmom_eq.2.2.1
          rw [hbin.2.2.2.2.2.2.2.2.1, hS0, hS2_eq_c2] at h3
          dsimp only [c3, m3, m1] at *
          linarith
        have hS4_eq_c4 : (∫ ω, (∑ a : Fin M, Y a ω) ^ 4 ∂μ) = c4 := by
          have h4 := hmom_eq.2.2.2
          rw [hbin.2.2.2.2.2.2.2.2.2, hS0, hS2_eq_c2, hS3_eq_c3] at h4
          dsimp only [c4, m4, m1] at *
          linarith
        let Q : Fin M → Fin M → ℝ := fun a b => ∫ ω, Y a ω * Y b ω ∂μ
        let R : Fin M → Fin M → Fin M → Fin M → ℝ :=
          fun a b c d => ∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂μ
        have hpair_quad := h94.2.1 μ hμ M Y C δ hC hδ_pos.le hY_meas hY_int4 hY_bd4
        have hQ_bd : ∀ a b : Fin M, |Q a b| ≤ C ^ 2 * δ ^ 2 := fun a b => (hpair_quad.1 a b).2
        have hR_bd : ∀ a b c d : Fin M, |R a b c d| ≤ C ^ 4 * δ ^ 4 :=
          fun a b c d => (hpair_quad.2 a b c d).2
        have hsum_bd := h94.1 M r C δ T Q R hC hδ_pos.le hMδ hQ_bd hR_bd hsep_wick
        have hc2_sum : (∑ a : Fin M, ∑ b : Fin M, Q a b) = c2 := by
          rw [← hbin.2.2.2.2.1, hS2_eq_c2]
        have hc4_sum : (∑ a : Fin M, ∑ b : Fin M, ∑ c : Fin M, ∑ d : Fin M, R a b c d) = c4 := by
          rw [← hbin.2.2.2.2.2.1, hS4_eq_c4]
        rw [hc4_sum, hc2_sum] at hsum_bd
        have hcoef_nn : 0 ≤ 24 * (2 * (r : ℝ) + 1) * C ^ 4 * T ^ 3 := by positivity
        exact le_trans hsum_bd (mul_le_mul_of_nonneg_left hδ_le hcoef_nn)
      have hshift := h94.2.2.1 c2 c3 c4 m1 r C T hC hT hc4_bound
      have hm2_eq : c2 + m1 ^ 2 = m2 := by dsimp only [c2]; ring
      have hm3_eq : c3 + 3 * m1 * c2 + m1 ^ 3 = m3 := by dsimp only [c3]; ring
      have hm4_eq : c4 + 4 * m1 * c3 + 6 * m1 ^ 2 * c2 + m1 ^ 4 = m4 := by dsimp only [c4]; ring
      have hcum : m4 - 4 * m1 * m3 - 3 * m2 ^ 2 + 12 * m1 ^ 2 * m2 - 6 * m1 ^ 4 = 0 := by
        simpa [hm2_eq, hm3_eq, hm4_eq] using hshift.2
      unfold BulkScalingSystem.fourthCumulantLaw
      dsimp only [m1, m2, m3, m4] at hcum
      linarith
    obtain ⟨g, hg_comp, hm1, hm2, hm3, hm4⟩ := hcompact_approx X f
    have hcont := h94.2.2.2.1 Filter.atTop
      (fun n => bulk.lawMom X 1 (fun _ => g n))
      (fun n => bulk.lawMom X 2 (fun _ => g n))
      (fun n => bulk.lawMom X 3 (fun _ => g n))
      (fun n => bulk.lawMom X 4 (fun _ => g n))
      (bulk.lawMom X 1 (fun _ => f))
      (bulk.lawMom X 2 (fun _ => f))
      (bulk.lawMom X 3 (fun _ => f))
      (bulk.lawMom X 4 (fun _ => f))
      hm1 hm2 hm3 hm4
      (Filter.Eventually.of_forall fun n => by
        have hz := hcompact_zero (g n) (hg_comp n)
        unfold BulkScalingSystem.fourthCumulantLaw at hz
        linarith)
    unfold BulkScalingSystem.fourthCumulantLaw
    linarith
  have hnon_gauss_all :
      ∀ (X : bulk.LimitLaw),
        (∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop
          (nhds (bulk.lawCharFn X f))) →
        ∀ (W : ReconstructedWightmanData bulk.Test PhysSpace),
          IsOSReconstructionOf W X → ¬ IsGaussianWightman W := by
    intro X hX_char W hOS hG
    have h4 := bulk.shortDist_fourthCumulant_tendsto X hX_char
    have hev : ∀ᶠ n in Filter.atTop,
        bulk.shortDistScale n * bulk.fourthCumulantLaw X (bulk.shortDistTest n) ≠ 0 :=
      h4.eventually (isOpen_ne.mem_nhds bulk.critFourthCumulant_ne_zero)
    obtain ⟨n, hn⟩ := hev.exists
    have hzero := hgauss_transfer X W hOS hG (bulk.shortDistTest n)
    exact right_ne_zero_of_mul hn hzero
  refine ⟨hgauss_transfer, hnon_gauss_all, ?_⟩
  obtain ⟨⟨X, hX_char_eucl, _⟩, _⟩ := bulk_scaling_limit_proof bulk
  have hX_char : ∀ f : bulk.Test, Filter.Tendsto (fun k => bulk.charFn_R k f) Filter.atTop
      (nhds (bulk.lawCharFn X f)) := fun f => (hX_char_eucl f).1
  exact ⟨X, hX_char, hnon_gauss_all X hX_char⟩

end IsingStableParticles.Proofs
