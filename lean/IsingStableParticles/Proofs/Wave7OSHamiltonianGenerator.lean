-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Proofs.Wave5HyperboloidAndGNS
public import IsingStableParticles.Proofs.Wave6WickDescentAndResolvent

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp

/-!
# Concrete OS Hille–Yosida Hamiltonian Generator & Spectral-Gap Lower Bound

This module extends `#87` (`sec5_os_gns_quotient_hilbert_space_construction`) and `#96`
(`sec5_os_hille_yosida_resolvent_and_lorentz_measure_invariance`) to construct the concrete
Hille–Yosida Hamiltonian generator `A` on the dense resolvent domain `range(R_λ)` of any strongly
continuous self-adjoint contraction semigroup `S : ℝ → (H →L[ℝ] H)` on a complete real Hilbert
space `H`, and chains it directly with `#87`'s GNS Hilbert space `H_OS`:

1. **Resolvent–semigroup commutation:** `S t (R_λ u) = R_λ (S t u)` for all `t ≥ 0`, `λ > 0`.
2. **Strong approximation `λ • R_λ u → u` as `λ → ∞`:** proved via change of variables
 `t = s / λ` and dominated convergence.
3. **Injectivity and dense range of `R_λ`:** `R_λ u = 0 → u = 0` and `DenseRange (R_λ)` for every
 `λ > 0` (via the first resolvent identity and strong approximation).
4. **Exact strong right-derivative & well-defined generator `A` on `range(R_λ)`:** for every
 `λ > 0` and `u ∈ H`, setting `v = R_λ u` and `Av = u - λ • v`,
 `h⁻¹ • (S h v - v) → -Av` as `h → 0⁺`, `Av` is independent of the representation `v = R_λ u`,
 and `A` is symmetric on `range(R_λ)`: `⟪v₁, u₂ - λ • v₂⟫ = ⟪u₁ - λ • v₁, v₂⟫`.
5. **Nonnegativity and exact Hamiltonian spectral-gap quadratic-form lower bound:** for any `r ≥ 0`
 and `v = R_λ u` satisfying `∀ t ≥ 0, ‖S t v‖ ≤ e^{-r t} ‖v‖`, proves
 `r * ‖v‖² ≤ ⟪v, u - λ • v⟫` (with `r = 0` giving `0 ≤ ⟪v, u - λ • v⟫` on the whole domain).
6. **Closed `S`-invariant subspace invariance & end-to-end `#87` GNS Hamiltonian closure:**
 every closed `S`-invariant subspace `K : Submodule ℝ H` is `R_λ`-invariant (via `Kᗮᗮ = K`),
 and given any reflection-positive symmetric bilinear form `B` on `A` with weak right-continuous
 `B`-symmetric semigroup `T` and a `T`-invariant `ℝ`-submodule `D ≤ A` with diagonal `e^{-r t}`
 decay (`r ≥ 0`), constructs `H_OS`, `ι`, `S`, and `R_λ` with `R_λ` preserving `closure (ι '' D)`
 and proving `r * ‖R_λ u‖² ≤ ⟪R_λ u, u - λ • R_λ u⟫` for every `u ∈ closure (ι '' D)`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

private lemma exp_deriv_at_zero (a : ℝ) :
    Filter.Tendsto (fun h : ℝ => (Real.exp (a * h) - 1) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
  have hd : HasDerivAt (fun x : ℝ => Real.exp (a * x)) a 0 := by
    have h1 : HasDerivAt (fun x : ℝ => a * x) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    simpa [mul_zero, Real.exp_zero] using h1.exp
  have hslope := hd.tendsto_slope_zero_right
  simpa [smul_eq_mul, div_eq_inv_mul, mul_zero, Real.exp_zero] using hslope

private lemma integral_Ioo_div_tendsto_at_zero
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (g : ℝ → H) (hg_cont : ContinuousOn g (Set.Ici 0)) :
    Filter.Tendsto (fun h : ℝ => h⁻¹ • ∫ t in Set.Ioo (0 : ℝ) h, g t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont0 : ContinuousWithinAt g (Set.Ici 0) 0 := hg_cont 0 (Set.mem_Ici.mpr le_rfl)
  rw [Metric.continuousWithinAt_iff] at hcont0
  obtain ⟨δ, hδ, hδ_bound⟩ := hcont0 (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun h (hh_pos : 0 < h) hh_dist => ?_⟩
  have hh_lt : h < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hh_dist
    exact hh_dist
  have hsub : Set.Icc (0 : ℝ) h ⊆ Set.Ici (0 : ℝ) := fun t ht => ht.1
  have hint_g : MeasureTheory.IntegrableOn g (Set.Ioo (0 : ℝ) h) MeasureTheory.volume :=
    ((hg_cont.mono hsub).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint_c : MeasureTheory.IntegrableOn (fun _ : ℝ => g 0) (Set.Ioo (0 : ℝ) h)
      MeasureTheory.volume :=
    MeasureTheory.integrableOn_const (by simp [Real.volume_Ioo])
  have hconst_int : (∫ _ in Set.Ioo (0 : ℝ) h, g 0) = h • g 0 := by
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal hh_pos.le]
  have hdiff_eq : h⁻¹ • (∫ t in Set.Ioo (0 : ℝ) h, g t) - g 0 =
      h⁻¹ • ∫ t in Set.Ioo (0 : ℝ) h, (g t - g 0) := by
    rw [MeasureTheory.integral_sub hint_g hint_c, hconst_int, smul_sub,
      inv_smul_smul₀ hh_pos.ne']
  rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le)]
  have hbound : ‖∫ t in Set.Ioo (0 : ℝ) h, (g t - g 0)‖ ≤ (ε / 2) * h := by
    calc ‖∫ t in Set.Ioo (0 : ℝ) h, (g t - g 0)‖
        ≤ ∫ t in Set.Ioo (0 : ℝ) h, ‖g t - g 0‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioo (0 : ℝ) h, (ε / 2) := by
          refine MeasureTheory.setIntegral_mono_on (hint_g.sub hint_c).norm
            (MeasureTheory.integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo
            fun t ht => ?_
          have htd : dist t 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
            exact lt_trans ht.2 hh_lt
          have hlt := hδ_bound ht.1.le htd
          rw [dist_eq_norm] at hlt
          exact hlt.le
      _ = (ε / 2) * h := by
          rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Ioo,
            sub_zero, ENNReal.toReal_ofReal hh_pos.le, smul_eq_mul, mul_comm]
  calc h⁻¹ * ‖∫ t in Set.Ioo (0 : ℝ) h, (g t - g 0)‖
      ≤ h⁻¹ * ((ε / 2) * h) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hh_pos.le)
    _ = ε / 2 := by field_simp [hh_pos.ne']
    _ < ε := half_lt_self hε

theorem sec2_os_hille_yosida_generator_and_hamiltonian_gap_proof :
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
       (S : ℝ → (H →L[ℝ] H)),
       (∀ u : H, S 0 u = u) →
       (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ u : H, S (s + t) u = S s (S t u)) →
       (∀ t : ℝ, 0 ≤ t → ∀ u v : H, @inner ℝ H _ (S t u) v = @inner ℝ H _ u (S t v)) →
       (∀ t : ℝ, 0 ≤ t → ∀ u : H, ‖S t u‖ ≤ ‖u‖) →
       (∀ u : H, ContinuousOn (fun t : ℝ => S t u) (Set.Ici 0)) →
       let R : ℝ → H → H := fun lam u => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t u
       -- 1. Commutation with `S t`
       (∀ (lam t : ℝ), 0 < lam → 0 ≤ t → ∀ u : H, S t (R lam u) = R lam (S t u)) ∧
       -- 2. Strong approximation `λ • R_λ u → u` as `λ → ∞`
       (∀ u : H, Filter.Tendsto (fun lam : ℝ => lam • R lam u) Filter.atTop (nhds u)) ∧
       -- 3. Injectivity & dense range of `R_λ`
       (∀ lam : ℝ, 0 < lam → Function.Injective (R lam) ∧ DenseRange (R lam)) ∧
       -- 4. Exact strong right-derivative, representation independence & symmetry of generator `A`
       (∀ (lam : ℝ), 0 < lam → ∀ u : H,
         Filter.Tendsto (fun h : ℝ => h⁻¹ • (S h (R lam u) - R lam u))
           (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam • R lam u - u))) ∧
       (∀ (lam μ : ℝ), 0 < lam → 0 < μ → ∀ u₁ u₂ : H,
         R lam u₁ = R μ u₂ → u₁ - lam • R lam u₁ = u₂ - μ • R μ u₂) ∧
       (∀ (lam : ℝ), 0 < lam → ∀ u₁ u₂ : H,
         @inner ℝ H _ (R lam u₁) (u₂ - lam • R lam u₂) =
           @inner ℝ H _ (u₁ - lam • R lam u₁) (R lam u₂)) ∧
       -- 5. Nonnegativity & spectral-gap quadratic-form lower bound `r ‖v‖² ≤ ⟪v, Av⟫`
       (∀ (lam r : ℝ), 0 < lam → 0 ≤ r → ∀ u : H,
         (∀ t : ℝ, 0 ≤ t → ‖S t (R lam u)‖ ≤ Real.exp (-r * t) * ‖R lam u‖) →
         r * ‖R lam u‖ ^ 2 ≤ @inner ℝ H _ (R lam u) (u - lam • R lam u)) ∧
       -- 6. Closed `S`-invariant subspace invariance of `R_λ`
       (∀ (K : Submodule ℝ H), IsClosed (K : Set H) →
         (∀ t : ℝ, 0 ≤ t → ∀ w ∈ K, S t w ∈ K) →
         ∀ (lam : ℝ), 0 < lam → ∀ u ∈ K, R lam u ∈ K)) ∧
    -- 7. End-to-end `#87` + `#96` GNS Hilbert-space Hamiltonian generator & spectral-gap closure
    (∀ {A : Type} [AddCommGroup A] [Module ℝ A]
       (B : A → A → ℝ),
       (∀ x : A, 0 ≤ B x x) →
       (∀ x y : A, B x y = B y x) →
       (∀ x y z : A, B (x + y) z = B x z + B y z) →
       (∀ (c : ℝ) (x y : A), B (c • x) y = c * B x y) →
       ∀ (T : ℝ → A → A),
       (∀ x : A, T 0 x = x) →
       (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x : A, T (s + t) x = T s (T t x)) →
       (∀ t : ℝ, 0 ≤ t → ∀ x y : A, B (T t x) y = B x (T t y)) →
       (∀ x : A, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → B x (T t x) ≤ M) →
       ∀ (D₀ : Set A),
       (∀ y ∈ D₀, Filter.Tendsto (fun t : ℝ => B y (T t y))
         (nhdsWithin 0 (Set.Ici 0)) (nhds (B y y))) →
       (∀ x : A, ∀ ε : ℝ, 0 < ε → ∃ y ∈ D₀, B (x - y) (x - y) < ε) →
       ∃ (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
         (_ : CompleteSpace H_OS) (ι : A →ₗ[ℝ] H_OS) (S : ℝ → (H_OS →L[ℝ] H_OS)),
         DenseRange ι ∧
         (∀ x y : A, @inner ℝ H_OS _ (ι x) (ι y) = B x y) ∧
         (∀ t : ℝ, 0 ≤ t → ∀ x : A, S t (ι x) = ι (T t x)) ∧
         (∀ u : H_OS, ContinuousOn (fun t : ℝ => S t u) (Set.Ici 0)) ∧
         let R : ℝ → H_OS → H_OS :=
           fun lam u => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t u
         (∀ lam : ℝ, 0 < lam → Function.Injective (R lam) ∧ DenseRange (R lam)) ∧
         (∀ (lam : ℝ), 0 < lam → ∀ u : H_OS,
           Filter.Tendsto (fun h : ℝ => h⁻¹ • (S h (R lam u) - R lam u))
             (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam • R lam u - u)) ∧
           0 ≤ @inner ℝ H_OS _ (R lam u) (u - lam • R lam u)) ∧
         (∀ (D : Submodule ℝ A) (r : ℝ), 0 ≤ r →
           (∀ t : ℝ, 0 ≤ t → ∀ x ∈ D, T t x ∈ D) →
           (∀ y ∈ D, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → B y (T t y) ≤ C * Real.exp (-r * t)) →
           ∀ (lam : ℝ), 0 < lam → ∀ u ∈ closure (ι '' (D : Set A)),
             R lam u ∈ closure (ι '' (D : Set A)) ∧
             r * ‖R lam u‖ ^ 2 ≤ @inner ℝ H_OS _ (R lam u) (u - lam • R lam u))) := by
  have hpart1 :
      ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (S : ℝ → (H →L[ℝ] H)),
        (∀ u : H, S 0 u = u) →
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ u : H, S (s + t) u = S s (S t u)) →
        (∀ t : ℝ, 0 ≤ t → ∀ u v : H, @inner ℝ H _ (S t u) v = @inner ℝ H _ u (S t v)) →
        (∀ t : ℝ, 0 ≤ t → ∀ u : H, ‖S t u‖ ≤ ‖u‖) →
        (∀ u : H, ContinuousOn (fun t : ℝ => S t u) (Set.Ici 0)) →
        let R : ℝ → H → H := fun lam u => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t u
        (∀ (lam t : ℝ), 0 < lam → 0 ≤ t → ∀ u : H, S t (R lam u) = R lam (S t u)) ∧
        (∀ u : H, Filter.Tendsto (fun lam : ℝ => lam • R lam u) Filter.atTop (nhds u)) ∧
        (∀ lam : ℝ, 0 < lam → Function.Injective (R lam) ∧ DenseRange (R lam)) ∧
        (∀ (lam : ℝ), 0 < lam → ∀ u : H,
          Filter.Tendsto (fun h : ℝ => h⁻¹ • (S h (R lam u) - R lam u))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam • R lam u - u))) ∧
        (∀ (lam μ : ℝ), 0 < lam → 0 < μ → ∀ u₁ u₂ : H,
          R lam u₁ = R μ u₂ → u₁ - lam • R lam u₁ = u₂ - μ • R μ u₂) ∧
        (∀ (lam : ℝ), 0 < lam → ∀ u₁ u₂ : H,
          @inner ℝ H _ (R lam u₁) (u₂ - lam • R lam u₂) =
            @inner ℝ H _ (u₁ - lam • R lam u₁) (R lam u₂)) ∧
        (∀ (lam r : ℝ), 0 < lam → 0 ≤ r → ∀ u : H,
          (∀ t : ℝ, 0 ≤ t → ‖S t (R lam u)‖ ≤ Real.exp (-r * t) * ‖R lam u‖) →
          r * ‖R lam u‖ ^ 2 ≤ @inner ℝ H _ (R lam u) (u - lam • R lam u)) ∧
        (∀ (K : Submodule ℝ H), IsClosed (K : Set H) →
          (∀ t : ℝ, 0 ≤ t → ∀ w ∈ K, S t w ∈ K) →
          ∀ (lam : ℝ), 0 < lam → ∀ u ∈ K, R lam u ∈ K) := by
    intro H _ _ _ S hS0 hSadd hSsymm hScontr hScont R
    have hS0' : S 0 = ContinuousLinearMap.id ℝ H := by ext u; exact hS0 u
    have hSadd' : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t) := fun s t hs ht => by
      ext u; exact hSadd s t hs ht u
    have h96 := sec5_os_hille_yosida_resolvent_and_lorentz_measure_invariance_proof.1
      S hS0' hSadd' hSsymm hScontr hScont
    have hR_int : ∀ (lam : ℝ), 0 < lam → ∀ u : H,
        MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-lam * t) • S t u)
          (Set.Ioi 0) MeasureTheory.volume := fun lam hlam u => (h96.1 lam hlam u).1
    have hR_symm : ∀ (lam : ℝ), 0 < lam → ∀ u v : H,
        @inner ℝ H _ (R lam u) v = @inner ℝ H _ u (R lam v) := h96.2.1
    have hR_res : ∀ (lam μ : ℝ), 0 < lam → 0 < μ → ∀ u : H,
        R lam u - R μ u = (μ - lam) • R lam (R μ u) := h96.2.2.2.1
    -- 1. Commutation with `S t`
    have hcomm : ∀ (lam t : ℝ), 0 < lam → 0 ≤ t → ∀ u : H, S t (R lam u) = R lam (S t u) := by
      intro lam t hlam ht u
      dsimp [R]
      rw [← (S t).integral_comp_comm (hR_int lam hlam u)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
      rw [map_smul, ← hSadd t s ht hs.le u, add_comm, hSadd s t hs.le ht u]
    -- 2. Strong approximation `λ • R_λ u → u` as `λ → ∞`
    have happrox : ∀ u : H,
        Filter.Tendsto (fun lam : ℝ => lam • R lam u) Filter.atTop (nhds u) := by
      intro u
      have hrew : ∀ lam : ℝ, 0 < lam →
          lam • R lam u = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • S (s / lam) u := by
        intro lam hlam
        dsimp [R]
        have hchg := MeasureTheory.integral_comp_mul_left_Ioi
          (g := fun t : ℝ => Real.exp (-lam * t) • S t u) (a := (0 : ℝ)) (b := lam⁻¹)
          (hb := inv_pos.mpr hlam)
        have hsmul : lam • (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t u) =
            ∫ s in Set.Ioi (0 : ℝ), Real.exp (-lam * (lam⁻¹ * s)) • S (lam⁻¹ * s) u := by
          have h0 : lam⁻¹ * (0 : ℝ) = 0 := mul_zero _
          rw [h0] at hchg
          calc lam • (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t u)
              = (lam⁻¹)⁻¹ • (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t u) := by
                rw [inv_inv]
            _ = (lam⁻¹)⁻¹ • (lam⁻¹ • ∫ s in Set.Ioi (0 : ℝ),
                  Real.exp (-lam * (lam⁻¹ * s)) • S (lam⁻¹ * s) u) := by
                rw [← hchg, smul_smul, inv_mul_cancel₀ (inv_ne_zero hlam.ne'), one_smul]
            _ = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-lam * (lam⁻¹ * s)) • S (lam⁻¹ * s) u := by
                rw [smul_smul, inv_mul_cancel₀ (inv_ne_zero hlam.ne'), one_smul]
        rw [hsmul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        have h1 : -lam * (lam⁻¹ * s) = -s := by field_simp [hlam.ne']
        have h2 : lam⁻¹ * s = s / lam := by rw [div_eq_inv_mul]
        rw [h1, h2]
      have hint_exp : MeasureTheory.IntegrableOn (fun s : ℝ => Real.exp (-s))
          (Set.Ioi 0) MeasureTheory.volume := by
        simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
      have hu_eq : u = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • u := by
        rw [integral_smul_const]
        have heval : (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s)) = 1 := by
          have h1 := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
          simpa [neg_one_mul] using h1
        rw [heval, one_smul]
      have hdom : Filter.Tendsto
          (fun lam : ℝ => ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • S (s / lam) u)
          Filter.atTop (nhds (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) • u)) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (fun s : ℝ => Real.exp (-s) * ‖u‖) ?_ ?_ (hint_exp.mul_const ‖u‖) ?_
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
          have hcont_s : ContinuousOn (fun s : ℝ => Real.exp (-s) • S (s / lam) u) (Set.Ici 0) :=
            (Real.continuous_exp.comp continuous_neg).continuousOn.smul
              ((hScont u).comp (continuous_id.div_const lam).continuousOn
                fun s (hs : 0 ≤ s) => div_nonneg hs hlam.le)
          exact (hcont_s.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (hScontr (s / lam) (div_nonneg hs.le hlam.le) u)
            (Real.exp_pos _).le
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          have hdiv : Filter.Tendsto (fun lam : ℝ => s / lam) Filter.atTop
              (nhdsWithin 0 (Set.Ici 0)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨tendsto_const_nhds.div_atTop Filter.tendsto_id, ?_⟩
            filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
            exact div_nonneg hs.le hlam.le
          have hSt : Filter.Tendsto (fun lam : ℝ => S (s / lam) u) Filter.atTop (nhds u) := by
            have h0 := (hScont u 0 (Set.mem_Ici.mpr le_rfl)).tendsto.comp hdiv
            simpa [Function.comp_def, hS0 u] using h0
          exact tendsto_const_nhds.smul hSt
      rw [← hu_eq] at hdom
      refine hdom.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact (hrew lam hlam).symm
    -- 3. Injectivity & dense range of `R_λ`
    have hinj_dense : ∀ lam : ℝ, 0 < lam → Function.Injective (R lam) ∧ DenseRange (R lam) := by
      intro lam hlam
      have hR_add : ∀ (μ : ℝ), 0 < μ → ∀ u v : H, R μ (u + v) = R μ u + R μ v := by
        intro μ hμ u v
        dsimp [R]
        rw [← MeasureTheory.integral_add (hR_int μ hμ u) (hR_int μ hμ v)]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => by
          rw [map_add, smul_add]
      have hR_sub : ∀ (μ : ℝ), 0 < μ → ∀ u v : H, R μ (u - v) = R μ u - R μ v := by
        intro μ hμ u v
        dsimp [R]
        rw [← MeasureTheory.integral_sub (hR_int μ hμ u) (hR_int μ hμ v)]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => by
          rw [map_sub, smul_sub]
      have hR_smul : ∀ (μ : ℝ), 0 < μ → ∀ (c : ℝ) (u : H), R μ (c • u) = c • R μ u := by
        intro μ hμ c u
        dsimp [R]
        rw [← MeasureTheory.integral_smul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => by
          rw [map_smul, smul_comm]
      have hR_zero : ∀ (μ : ℝ), 0 < μ → R μ 0 = 0 := by
        intro μ hμ
        have h := hR_smul μ hμ 0 0
        simpa using h
      constructor
      · intro u₁ u₂ heq
        have hz : R lam (u₁ - u₂) = 0 := by rw [hR_sub lam hlam u₁ u₂, heq, sub_self]
        have hall : ∀ μ : ℝ, 0 < μ → R μ (u₁ - u₂) = 0 := by
          intro μ hμ
          have hr := hR_res μ lam hμ hlam (u₁ - u₂)
          rw [hz, hR_zero μ hμ, smul_zero, sub_zero] at hr
          exact hr
        have hlim0 : Filter.Tendsto (fun μ : ℝ => μ • R μ (u₁ - u₂)) Filter.atTop (nhds (0 : H)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with μ hμ
          rw [hall μ hμ, smul_zero]
        have h0 : u₁ - u₂ = 0 := tendsto_nhds_unique (happrox (u₁ - u₂)) hlim0
        exact sub_eq_zero.mp h0
      · intro u
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hlim := happrox u
        rw [Metric.tendsto_atTop] at hlim
        obtain ⟨M, hM⟩ := hlim ε hε
        let μ : ℝ := max M 1
        have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
        have hdist : dist (μ • R μ u) u < ε := hM μ (le_max_left M 1)
        have hmem : μ • R μ u ∈ Set.range (R lam) := by
          refine ⟨μ • (u + (lam - μ) • R μ u), ?_⟩
          have hr := hR_res lam μ hlam hμ_pos u
          have h1 : R μ u = R lam (u + (lam - μ) • R μ u) := by
            rw [hR_add lam hlam, hR_smul lam hlam]
            have hneg : (lam - μ) • R lam (R μ u) = -( (μ - lam) • R lam (R μ u) ) := by
              rw [← neg_smul]; congr 1; ring
            rw [hneg, ← hr]
            abel
          rw [hR_smul lam hlam, ← h1]
        exact ⟨μ • R μ u, hmem, by rwa [dist_comm]⟩
    -- 4. Exact strong right-derivative of `S h (R_λ u)` at `h → 0⁺`
    have hderiv : ∀ (lam : ℝ), 0 < lam → ∀ u : H,
        Filter.Tendsto (fun h : ℝ => h⁻¹ • (S h (R lam u) - R lam u))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam • R lam u - u)) := by
      intro lam hlam u
      have hdecomp : ∀ h : ℝ, 0 < h →
          h⁻¹ • (S h (R lam u) - R lam u) =
            ((Real.exp (lam * h) - 1) / h) • R lam u -
              Real.exp (lam * h) • (h⁻¹ • ∫ t in Set.Ioo (0 : ℝ) h, Real.exp (-lam * t) • S t u) := by
        intro h hh
        have hsplit : R lam u =
            (∫ t in Set.Ioo (0 : ℝ) h, Real.exp (-lam * t) • S t u) +
              (∫ t in Set.Ioi h, Real.exp (-lam * t) • S t u) := by
          dsimp [R]
          have hdisj : Disjoint (Set.Ioo (0 : ℝ) h) (Set.Ioi h) :=
            Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2.le ht2
          have hunion : (Set.Ioo (0 : ℝ) h ∪ Set.Ioi h : Set ℝ) =ᵐ[MeasureTheory.volume] Set.Ioi 0 := by
            have heq : Set.Ioo (0 : ℝ) h ∪ Set.Ici h = Set.Ioi 0 := by
              ext t
              simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
              constructor
              · rintro (⟨h1, _⟩ | h2)
                · exact h1
                · exact lt_of_lt_of_le hh h2
              · intro ht
                by_cases hlt : t < h
                · exact Or.inl ⟨ht, hlt⟩
                · exact Or.inr (not_lt.mp hlt)
            rw [← heq]
            have hdiff : (Set.Ioi h : Set ℝ) =ᵐ[MeasureTheory.volume] Set.Ici h :=
              MeasureTheory.Ioi_ae_eq_Ici
            exact Filter.EventuallyEqSet.union (Filter.EventuallyEq.refl _ _) hdiff
          rw [← MeasureTheory.setIntegral_congr_set hunion,
            MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
              ((hR_int lam hlam u).mono_set (fun t ht => ht.1))
              ((hR_int lam hlam u).mono_set (fun t ht => lt_trans hh ht))]
        have hshift : S h (R lam u) =
            Real.exp (lam * h) • ∫ t in Set.Ioi h, Real.exp (-lam * t) • S t u := by
          rw [hcomm lam h hlam hh.le u]
          dsimp [R]
          have hchg : (∫ s in Set.Ioi (0 : ℝ), Real.exp (-lam * s) • S s (S h u)) =
              ∫ t in Set.Ioi h, Real.exp (-lam * (t - h)) • S t u := by
            rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
              ← MeasureTheory.integral_indicator measurableSet_Ioi,
              ← MeasureTheory.integral_add_right_eq_self
                (fun t : ℝ => (Set.Ioi h).indicator (fun t => Real.exp (-lam * (t - h)) • S t u) t) h]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
            dsimp only
            by_cases hs : 0 < s
            · have hs1 : s ∈ Set.Ioi (0 : ℝ) := hs
              have hs2 : s + h ∈ Set.Ioi h := Set.mem_Ioi.mpr (by linarith)
              rw [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, add_sub_cancel_right,
                hSadd s h hs.le hh.le u]
            · have hs1 : s ∉ Set.Ioi (0 : ℝ) := hs
              have hs2 : s + h ∉ Set.Ioi h := fun hmem => hs (by linarith [Set.mem_Ioi.mp hmem])
              rw [Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2]
          rw [hchg, ← MeasureTheory.integral_smul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
          rw [smul_smul, ← Real.exp_add]
          congr 2; ring
        have htail : (∫ t in Set.Ioi h, Real.exp (-lam * t) • S t u) =
            R lam u - ∫ t in Set.Ioo (0 : ℝ) h, Real.exp (-lam * t) • S t u :=
          eq_sub_of_add_eq' hsplit.symm
        have hcoeff : h⁻¹ * Real.exp (lam * h) - h⁻¹ = (Real.exp (lam * h) - 1) / h := by ring
        rw [hshift, htail, smul_sub, smul_sub, smul_sub, smul_smul,
          smul_comm h⁻¹ (Real.exp (lam * h)), sub_right_comm, ← sub_smul, hcoeff]
      have hg_cont : ContinuousOn (fun t : ℝ => Real.exp (-lam * t) • S t u) (Set.Ici 0) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul (hScont u)
      have hterm1 : Filter.Tendsto (fun h : ℝ => ((Real.exp (lam * h) - 1) / h) • R lam u)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam • R lam u)) :=
        (exp_deriv_at_zero lam).smul_const (R lam u)
      have hterm2a : Filter.Tendsto (fun h : ℝ => Real.exp (lam * h))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
        have hc : Continuous (fun h : ℝ => Real.exp (lam * h)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        have ht0 : Filter.Tendsto (fun h : ℝ => Real.exp (lam * h))
            (nhds (0 : ℝ)) (nhds (Real.exp (lam * 0))) := hc.continuousAt.tendsto
        simpa [mul_zero, Real.exp_zero] using ht0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hterm2b : Filter.Tendsto
          (fun h : ℝ => h⁻¹ • ∫ t in Set.Ioo (0 : ℝ) h, Real.exp (-lam * t) • S t u)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds u) := by
        simpa [mul_zero, Real.exp_zero, one_smul, hS0 u] using
          integral_Ioo_div_tendsto_at_zero (fun t : ℝ => Real.exp (-lam * t) • S t u) hg_cont
      have hterm2 : Filter.Tendsto
          (fun h : ℝ => Real.exp (lam * h) •
            (h⁻¹ • ∫ t in Set.Ioo (0 : ℝ) h, Real.exp (-lam * t) • S t u))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds u) := by
        simpa [one_smul] using hterm2a.smul hterm2b
      refine (hterm1.sub hterm2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact (hdecomp h hh).symm
    -- 5. Representation independence & symmetry of `A`
    have hindep : ∀ (lam μ : ℝ), 0 < lam → 0 < μ → ∀ u₁ u₂ : H,
        R lam u₁ = R μ u₂ → u₁ - lam • R lam u₁ = u₂ - μ • R μ u₂ := by
      intro lam μ hlam hμ u₁ u₂ heq
      have h1 := hderiv lam hlam u₁
      have h2 := hderiv μ hμ u₂
      rw [heq] at h1
      have hneg := tendsto_nhds_unique h1 h2
      have h3 : -(lam • R μ u₂ - u₁) = -(μ • R μ u₂ - u₂) := congrArg Neg.neg hneg
      rw [heq]
      simpa [sub_eq_add_neg, add_comm] using h3
    have hsymm_A : ∀ (lam : ℝ), 0 < lam → ∀ u₁ u₂ : H,
        @inner ℝ H _ (R lam u₁) (u₂ - lam • R lam u₂) =
          @inner ℝ H _ (u₁ - lam • R lam u₁) (R lam u₂) := by
      intro lam hlam u₁ u₂
      rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
        hR_symm lam hlam u₁ u₂]
      simp
    -- 6. Spectral-gap quadratic-form lower bound `r * ‖v‖² ≤ ⟪v, Av⟫`
    have hgap_form : ∀ (lam r : ℝ), 0 < lam → 0 ≤ r → ∀ u : H,
        (∀ t : ℝ, 0 ≤ t → ‖S t (R lam u)‖ ≤ Real.exp (-r * t) * ‖R lam u‖) →
        r * ‖R lam u‖ ^ 2 ≤ @inner ℝ H _ (R lam u) (u - lam • R lam u) := by
      intro lam r hlam hr u hdec
      set v := R lam u
      have hlhs : Filter.Tendsto (fun h : ℝ => ((1 - Real.exp (-r * h)) / h) * ‖v‖ ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (r * ‖v‖ ^ 2)) := by
        have h1 : Filter.Tendsto (fun h : ℝ => -((Real.exp ((-r) * h) - 1) / h))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds r) := by
          simpa using (exp_deriv_at_zero (-r)).neg
        have h2 : Filter.Tendsto (fun h : ℝ => (1 - Real.exp (-r * h)) / h)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds r) :=
          h1.congr fun h => by ring
        exact h2.mul_const (‖v‖ ^ 2)
      have hrhs : Filter.Tendsto (fun h : ℝ => -@inner ℝ H _ v (h⁻¹ • (S h v - v)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (@inner ℝ H _ v (u - lam • v))) := by
        have h2 : Filter.Tendsto (fun h : ℝ => -@inner ℝ H _ v (h⁻¹ • (S h v - v)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (-@inner ℝ H _ v (lam • v - u))) :=
          (Filter.Tendsto.inner tendsto_const_nhds (hderiv lam hlam u)).neg
        have hneg_eq : -@inner ℝ H _ v (lam • v - u) = @inner ℝ H _ v (u - lam • v) := by
          rw [← inner_neg_right, neg_sub]
        rwa [hneg_eq] at h2
      refine le_of_tendsto_of_tendsto hlhs hrhs ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hcs : @inner ℝ H _ v (S h v) ≤ ‖v‖ * ‖S h v‖ := real_inner_le_norm v (S h v)
      have hdec_h := hdec h hh.le
      have hbd : @inner ℝ H _ v (S h v) ≤ Real.exp (-r * h) * ‖v‖ ^ 2 := by
        calc @inner ℝ H _ v (S h v)
            ≤ ‖v‖ * ‖S h v‖ := hcs
          _ ≤ ‖v‖ * (Real.exp (-r * h) * ‖v‖) := mul_le_mul_of_nonneg_left hdec_h (norm_nonneg v)
          _ = Real.exp (-r * h) * ‖v‖ ^ 2 := by ring
      have hvv : @inner ℝ H _ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      rw [inner_smul_right, inner_sub_right, hvv]
      have hstep : (1 - Real.exp (-r * h)) * ‖v‖ ^ 2 ≤ -( @inner ℝ H _ v (S h v) - ‖v‖ ^ 2 ) := by
        linarith
      calc ((1 - Real.exp (-r * h)) / h) * ‖v‖ ^ 2
          = h⁻¹ * ((1 - Real.exp (-r * h)) * ‖v‖ ^ 2) := by ring
        _ ≤ h⁻¹ * (-(@inner ℝ H _ v (S h v) - ‖v‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hh.le)
        _ = -(h⁻¹ * (@inner ℝ H _ v (S h v) - ‖v‖ ^ 2)) := by ring
    -- 7. Closed `S`-invariant subspace invariance via `Kᗮᗮ = K`
    have hsub_inv : ∀ (K : Submodule ℝ H), IsClosed (K : Set H) →
        (∀ t : ℝ, 0 ≤ t → ∀ w ∈ K, S t w ∈ K) →
        ∀ (lam : ℝ), 0 < lam → ∀ u ∈ K, R lam u ∈ K := by
      intro K hK_closed hK_inv lam hlam u hu
      have : CompleteSpace K := hK_closed.completeSpace_coe
      have hmem_orth : R lam u ∈ Kᗮᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        have hlin : (innerSL ℝ w) (R lam u) =
            ∫ t in Set.Ioi (0 : ℝ), (innerSL ℝ w) (Real.exp (-lam * t) • S t u) := by
          dsimp [R]
          exact ((innerSL ℝ w).integral_comp_comm (hR_int lam hlam u)).symm
        change (innerSL ℝ w) (R lam u) = 0
        rw [hlin]
        have hzero : ∀ t ∈ Set.Ioi (0 : ℝ),
            (innerSL ℝ w) (Real.exp (-lam * t) • S t u) = 0 := fun t (ht : 0 < t) => by
          rw [map_smul]
          have hwS : @inner ℝ H _ w (S t u) = 0 := by
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal K w).mp hw (S t u) (hK_inv t ht.le u hu)
          change Real.exp (-lam * t) * @inner ℝ H _ w (S t u) = 0
          rw [hwS, mul_zero]
        rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hzero]
      rwa [K.orthogonal_orthogonal] at hmem_orth
    exact ⟨hcomm, happrox, hinj_dense, hderiv, hindep, hsymm_A, hgap_form, hsub_inv⟩
  refine ⟨hpart1, ?_⟩
  -- Part 2: End-to-end `#87` + `#96` GNS Hilbert-space Hamiltonian generator & spectral-gap closure
  intro A _ _ B hB_pos hB_symm hB_add_left hB_smul_left T hT_zero hT_add hT_symm hT_bound
    D₀ hD₀_weak hD₀_span
  obtain ⟨H_OS, hNG, hIPS, hCS, ι, S, hι_dense, hι_inner, hSinter, hS0_id, hSadd_comp,
    hSsymm, hScontr, _, hSgap, hScont_fn⟩ :=
    sec5_os_gns_quotient_hilbert_space_construction_proof B T hB_pos hB_symm hB_add_left
      hB_smul_left hT_zero hT_add hT_symm hT_bound
  have hD₀_dense : closure (ι '' D₀) = Set.univ := by
    ext u
    simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (hι_dense u) (ε / 2) (half_pos hε)
    obtain ⟨y, hy, hBxy⟩ := hD₀_span x ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε))
    have hxy_dist : dist (ι x) (ι y) < ε / 2 := by
      rw [dist_eq_norm, ← map_sub]
      have hsq : ‖ι (x - y)‖ ^ 2 = B (x - y) (x - y) := by
        rw [← real_inner_self_eq_norm_sq, hι_inner]
      have hlt : ‖ι (x - y)‖ ^ 2 < (ε / 2) ^ 2 := by linarith
      have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (half_pos hε).le] at hrt
    refine ⟨ι y, ⟨y, hy, rfl⟩, ?_⟩
    calc dist u (ι y) ≤ dist u (ι x) + dist (ι x) (ι y) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hx hxy_dist
      _ = ε := add_halves ε
  have hScont : ∀ u : H_OS, ContinuousOn (fun t : ℝ => S t u) (Set.Ici 0) :=
    hScont_fn D₀ hD₀_dense hD₀_weak
  have hS0 : ∀ u : H_OS, S 0 u = u := fun u => by rw [hS0_id]; rfl
  have hSadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ u : H_OS, S (s + t) u = S s (S t u) :=
    fun s t hs ht u => by rw [hSadd_comp s t hs ht]; rfl
  have h1 := hpart1 S hS0 hSadd hSsymm hScontr hScont
  rcases h1 with ⟨_, _, hinj_dense, hderiv, _, _, hgap_form, hsub_inv⟩
  refine ⟨H_OS, hNG, hIPS, hCS, ι, S, hι_dense, hι_inner, hSinter, hScont, hinj_dense, ?_, ?_⟩
  · intro lam hlam u
    refine ⟨hderiv lam hlam u, ?_⟩
    have h0 := hgap_form lam 0 hlam le_rfl u (fun t ht => by
      simpa using hScontr t ht _)
    simpa using h0
  · intro D r hr hD_inv hD_dec lam hlam u hu
    let K : Submodule ℝ H_OS := (D.map ι).topologicalClosure
    have hK_coe : (K : Set H_OS) = closure (ι '' (D : Set A)) := by
      rw [Submodule.topologicalClosure_coe]
      rfl
    have hK_closed : IsClosed (K : Set H_OS) := (D.map ι).isClosed_topologicalClosure
    have hK_inv : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ K, S t w ∈ K := by
      intro t ht w hw
      rw [← SetLike.mem_coe, hK_coe] at hw ⊢
      have hsub : ι '' (D : Set A) ⊆ (S t) ⁻¹' closure (ι '' (D : Set A)) := by
        rintro _ ⟨x, hx, rfl⟩
        change S t (ι x) ∈ closure (ι '' (D : Set A))
        rw [hSinter t ht x]
        exact subset_closure ⟨T t x, hD_inv t ht x hx, rfl⟩
      exact closure_minimal hsub (isClosed_closure.preimage (S t).continuous) hw
    have huK : u ∈ K := by rwa [← SetLike.mem_coe, hK_coe]
    have hRuK : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t u) ∈ K :=
      hsub_inv K hK_closed hK_inv lam hlam u huK
    have hRu_mem : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S t u) ∈
        closure (ι '' (D : Set A)) := by
      rwa [← hK_coe]
    have hdec_Ru : ∀ t : ℝ, 0 ≤ t →
        ‖S t (∫ s in Set.Ioi (0 : ℝ), Real.exp (-lam * s) • S s u)‖ ≤
          Real.exp (-r * t) * ‖∫ s in Set.Ioi (0 : ℝ), Real.exp (-lam * s) • S s u‖ :=
      hSgap (D : Set A) r hD_dec _ hRu_mem
    exact ⟨hRu_mem, hgap_form lam r hlam hr u hdec_Ru⟩

end IsingStableParticles.Proofs
