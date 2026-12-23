-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Proofs.SpectralScatteringCore

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators RealInnerProductSpace

/-! ### Section 2.1: Tilt log-Laplace bound & Schur convolution variance bound -/

/-- Section 2.1 (tilt-integration log-Laplace bound): if `g(0) = 0`, `g'(0) = 0`, and
`g''(t) ≤ V` on `[0, 1]`, then `g(1) ≤ V / 2`. -/
theorem sec2_tilt_log_laplace_bound (g g' g'' : ℝ → ℝ) (V : ℝ)
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0)
    (hd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hd2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, g'' t ≤ V) :
    g 1 ≤ V / 2 := by
  let h1 : ℝ → ℝ := fun t => V * t - g' t
  have hh1_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h1 (V - g'' t) t := by
    intro t ht
    have hVt : HasDerivAt (fun x : ℝ => V * x) V t := by
      simpa using (hasDerivAt_id t).const_mul V
    exact hVt.sub (hd2 t ht)
  have hh1_mono : MonotoneOn h1 (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (hh1_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh1_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => ?_)
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    linarith [hV t htIcc]
  have hg'_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, g' t ≤ V * t := by
    intro t ht
    have h0le := hh1_mono (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
    simp only [h1, mul_zero, hg'0, sub_self] at h0le
    linarith
  let h2 : ℝ → ℝ := fun t => V * t ^ 2 / 2 - g t
  have hh2_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h2 (V * t - g' t) t := by
    intro t ht
    have hsq : HasDerivAt (fun x : ℝ => V * x ^ 2 / 2) (V * t) t := by
      have h1' : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2' : HasDerivAt (fun x : ℝ => V * x ^ 2 / 2) (V * (2 * t) / 2) t :=
        (h1'.const_mul V).div_const 2
      convert h2' using 1
      ring
    exact hsq.sub (hd1 t ht)
  have hh2_mono : MonotoneOn h2 (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (hh2_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh2_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => ?_)
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    linarith [hg'_le t htIcc]
  have h01 := hh2_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [h2, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_div, hg0, sub_self, one_pow,
    mul_one] at h01
  linarith

/-- Section 2.1 (Schur's test / convolution variance bound): for any symmetric nonnegative kernel
`K` on a finite index set with row sums `≤ M`, `∑_{i, j} |f_i| |f_j| K(i, j) ≤ M ∑_i f_i²`. -/
theorem sec2_schur_variance_bound {ι : Type*} [Fintype ι]
    (K : ι → ι → ℝ) (f : ι → ℝ) (M : ℝ)
    (hK_symm : ∀ i j, K i j = K j i) (hK_nn : ∀ i j, 0 ≤ K i j)
    (hK_row : ∀ i, (∑ j : ι, K i j) ≤ M) :
    (∑ i : ι, ∑ j : ι, |f i| * |f j| * K i j) ≤ M * (∑ i : ι, (f i) ^ 2) := by
  have hpt : ∀ i j : ι, |f i| * |f j| * K i j ≤
      ((f i) ^ 2 * K i j + (f j) ^ 2 * K i j) / 2 := by
    intro i j
    have hsq : 0 ≤ (|f i| - |f j|) ^ 2 := sq_nonneg _
    have ham : |f i| * |f j| ≤ ((f i) ^ 2 + (f j) ^ 2) / 2 := by
      have hi : |f i| ^ 2 = (f i) ^ 2 := sq_abs (f i)
      have hj : |f j| ^ 2 = (f j) ^ 2 := sq_abs (f j)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right ham (hK_nn i j)
    linarith
  have hsum1 : (∑ i : ι, ∑ j : ι, |f i| * |f j| * K i j) ≤
      ∑ i : ι, ∑ j : ι, ((f i) ^ 2 * K i j + (f j) ^ 2 * K i j) / 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
  have hsplit : (∑ i : ι, ∑ j : ι, ((f i) ^ 2 * K i j + (f j) ^ 2 * K i j) / 2) =
      ((∑ i : ι, ∑ j : ι, (f i) ^ 2 * K i j) + (∑ i : ι, ∑ j : ι, (f j) ^ 2 * K i j)) / 2 := by
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hswap : (∑ i : ι, ∑ j : ι, (f j) ^ 2 * K i j) = ∑ i : ι, ∑ j : ι, (f i) ^ 2 * K i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hK_symm i j]
  have hhalf : (∑ i : ι, ∑ j : ι, ((f i) ^ 2 * K i j + (f j) ^ 2 * K i j) / 2) =
      ∑ i : ι, (f i) ^ 2 * (∑ j : ι, K i j) := by
    rw [hsplit, hswap]
    have h2 : ∀ x : ℝ, (x + x) / 2 = x := fun x => by ring
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum Finset.univ (fun j => K i j) _).symm
  have hrow : (∑ i : ι, (f i) ^ 2 * (∑ j : ι, K i j)) ≤ ∑ i : ι, (f i) ^ 2 * M :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hK_row i) (sq_nonneg _)
  have hfin : (∑ i : ι, (f i) ^ 2 * M) = M * (∑ i : ι, (f i) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  linarith

/-! ### Section 5.2: Column-space projection `Q` rank lower bound -/

private lemma finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, RCLike.conj_mul]
  norm_cast

private lemma orthogonal_decomp_parseval {N : ℕ}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin N)))
    (bW : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W)
    (bK : OrthonormalBasis (Fin (Module.finrank ℂ Wᗮ)) ℂ Wᗮ)
    (x y : EuclideanSpace ℂ (Fin N)) :
    (∑ i : Fin (Module.finrank ℂ W), @inner ℂ _ _ x (bW i : EuclideanSpace ℂ (Fin N)) *
        @inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) y) +
    (∑ j : Fin (Module.finrank ℂ Wᗮ), @inner ℂ _ _ x (bK j : EuclideanSpace ℂ (Fin N)) *
        @inner ℂ _ _ (bK j : EuclideanSpace ℂ (Fin N)) y) =
    @inner ℂ _ _ x y := by
  have hWx : (W.orthogonalProjectionOnto x : EuclideanSpace ℂ (Fin N)) +
      (Wᗮ.orthogonalProjectionOnto x : EuclideanSpace ℂ (Fin N)) = x := by
    simp
  have hWy : (W.orthogonalProjectionOnto y : EuclideanSpace ℂ (Fin N)) +
      (Wᗮ.orthogonalProjectionOnto y : EuclideanSpace ℂ (Fin N)) = y := by
    simp
  have hsumW : (∑ i : Fin (Module.finrank ℂ W),
      @inner ℂ _ _ x (bW i : EuclideanSpace ℂ (Fin N)) *
      @inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) y) =
      @inner ℂ _ _ (W.orthogonalProjectionOnto x : EuclideanSpace ℂ (Fin N))
        (W.orthogonalProjectionOnto y : EuclideanSpace ℂ (Fin N)) := by
    have hinner : @inner ℂ W _ (W.orthogonalProjectionOnto x) (W.orthogonalProjectionOnto y) =
        ∑ i : Fin (Module.finrank ℂ W),
          (starRingEnd ℂ) (bW.repr (W.orthogonalProjectionOnto x) i) *
            bW.repr (W.orthogonalProjectionOnto y) i := by
      rw [← bW.repr.inner_map_map (W.orthogonalProjectionOnto x) (W.orthogonalProjectionOnto y)]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    change _ = @inner ℂ W _ (W.orthogonalProjectionOnto x) (W.orthogonalProjectionOnto y)
    rw [hinner]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hri_x : bW.repr (W.orthogonalProjectionOnto x) i =
        @inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) x := by
      rw [bW.repr_apply_apply]
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bW i) x
    have hri_y : bW.repr (W.orthogonalProjectionOnto y) i =
        @inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) y := by
      rw [bW.repr_apply_apply]
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bW i) y
    rw [hri_x, hri_y, inner_conj_symm]
  have hsumK : (∑ j : Fin (Module.finrank ℂ Wᗮ),
      @inner ℂ _ _ x (bK j : EuclideanSpace ℂ (Fin N)) *
      @inner ℂ _ _ (bK j : EuclideanSpace ℂ (Fin N)) y) =
      @inner ℂ _ _ (Wᗮ.orthogonalProjectionOnto x : EuclideanSpace ℂ (Fin N))
        (Wᗮ.orthogonalProjectionOnto y : EuclideanSpace ℂ (Fin N)) := by
    have hinner : @inner ℂ Wᗮ _ (Wᗮ.orthogonalProjectionOnto x) (Wᗮ.orthogonalProjectionOnto y) =
        ∑ j : Fin (Module.finrank ℂ Wᗮ),
          (starRingEnd ℂ) (bK.repr (Wᗮ.orthogonalProjectionOnto x) j) *
            bK.repr (Wᗮ.orthogonalProjectionOnto y) j := by
      rw [← bK.repr.inner_map_map (Wᗮ.orthogonalProjectionOnto x) (Wᗮ.orthogonalProjectionOnto y)]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_comm]
    change _ = @inner ℂ Wᗮ _ (Wᗮ.orthogonalProjectionOnto x) (Wᗮ.orthogonalProjectionOnto y)
    rw [hinner]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hri_x : bK.repr (Wᗮ.orthogonalProjectionOnto x) j =
        @inner ℂ _ _ (bK j : EuclideanSpace ℂ (Fin N)) x := by
      rw [bK.repr_apply_apply]
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bK j) x
    have hri_y : bK.repr (Wᗮ.orthogonalProjectionOnto y) j =
        @inner ℂ _ _ (bK j : EuclideanSpace ℂ (Fin N)) y := by
      rw [bK.repr_apply_apply]
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bK j) y
    rw [hri_x, hri_y, inner_conj_symm]
  rw [hsumW, hsumK]
  conv_rhs => rw [← hWx, ← hWy]
  rw [inner_add_left, inner_add_right, inner_add_right]
  have horth1 : @inner ℂ _ _ (W.orthogonalProjectionOnto x : EuclideanSpace ℂ (Fin N))
      (Wᗮ.orthogonalProjectionOnto y : EuclideanSpace ℂ (Fin N)) = 0 :=
    (Wᗮ.orthogonalProjectionOnto y).2 _ (W.orthogonalProjectionOnto x).2
  have horth2 : @inner ℂ _ _ (Wᗮ.orthogonalProjectionOnto x : EuclideanSpace ℂ (Fin N))
      (W.orthogonalProjectionOnto y : EuclideanSpace ℂ (Fin N)) = 0 := by
    rw [← inner_conj_symm]
    rw [(Wᗮ.orthogonalProjectionOnto x).2 _ (W.orthogonalProjectionOnto y).2]
    simp
  rw [horth1, horth2]
  ring

private lemma basis_coord_completeness {N : ℕ}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin N)))
    (bW : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W)
    (bK : OrthonormalBasis (Fin (Module.finrank ℂ Wᗮ)) ℂ Wᗮ)
    (p q : Fin N) :
    (∑ i : Fin (Module.finrank ℂ W),
        star ((bW i : EuclideanSpace ℂ (Fin N)) p) * (bW i : EuclideanSpace ℂ (Fin N)) q) +
    (∑ j : Fin (Module.finrank ℂ Wᗮ),
        star ((bK j : EuclideanSpace ℂ (Fin N)) p) * (bK j : EuclideanSpace ℂ (Fin N)) q) =
    if p = q then 1 else 0 := by
  let ep : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single p 1
  let eq_ : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single q 1
  have h := orthogonal_decomp_parseval W bW bK eq_ ep
  have hinner_single : ∀ (r : Fin N) (u : EuclideanSpace ℂ (Fin N)),
      @inner ℂ _ _ (EuclideanSpace.single r (1 : ℂ)) u = u r := by
    intro r u
    simp [EuclideanSpace.inner_single_left]
  have hinner_single_r : ∀ (r : Fin N) (u : EuclideanSpace ℂ (Fin N)),
      @inner ℂ _ _ u (EuclideanSpace.single r (1 : ℂ)) = star (u r) := by
    intro r u
    rw [← inner_conj_symm, hinner_single]
    rfl
  have hLHS1 : (∑ i : Fin (Module.finrank ℂ W),
      @inner ℂ _ _ eq_ (bW i : EuclideanSpace ℂ (Fin N)) *
      @inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) ep) =
      ∑ i : Fin (Module.finrank ℂ W),
        star ((bW i : EuclideanSpace ℂ (Fin N)) p) * (bW i : EuclideanSpace ℂ (Fin N)) q := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hinner_single, hinner_single_r, mul_comm]
  have hLHS2 : (∑ j : Fin (Module.finrank ℂ Wᗮ),
      @inner ℂ _ _ eq_ (bK j : EuclideanSpace ℂ (Fin N)) *
      @inner ℂ _ _ (bK j : EuclideanSpace ℂ (Fin N)) ep) =
      ∑ j : Fin (Module.finrank ℂ Wᗮ),
        star ((bK j : EuclideanSpace ℂ (Fin N)) p) * (bK j : EuclideanSpace ℂ (Fin N)) q := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hinner_single, hinner_single_r, mul_comm]
  rw [hLHS1, hLHS2] at h
  rw [h, hinner_single]
  change (EuclideanSpace.single p (1 : ℂ)) q = _
  simp [EuclideanSpace.single, eq_comm]

/-- Section 5.2 Proposition 5.3 (column-space projection `Q` + Cauchy–Schwarz `(2 + ε) ε N` +
`N^{3/2}` entrywise error rank lower bound): proves the exact low-energy eigenvalue count lower
bound from continuum `ε`-approximation and entrywise Gram/transfer comparison without Ky Fan. -/
theorem sec5_sampling_rank_q_projection
    {PhysSpace : Type} [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
    {N M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM)
    (y t_R α ε δ_G δ_D : ℝ) (hε : 0 ≤ ε) (hδG : 0 ≤ δ_G) (hδD : 0 ≤ δ_D)
    (v aVec : Fin N → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace)
    (hv_orth : ∀ p q : Fin N, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0)
    (hT_contr : ∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖)
    (hT_low : ∀ p : Fin N, α ≤ (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re)
    (ha_approx : ∀ p : Fin N, ‖aVec p - v p‖ ≤ ε)
    (a_R : Fin N → Fin M → ℂ)
    (hG_err : ∀ p q : Fin N,
      ‖(∑ r : Fin M, star (a_R p r) * a_R q r) - @inner ℂ PhysSpace _ (aVec p) (aVec q)‖ ≤ δ_G)
    (hD_err : ∀ p q : Fin N,
      ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r) -
        @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q))‖ ≤ δ_D)
    (htR : 0 ≤ t_R) :
    let β_R := Real.exp (-t_R * y)
    let η := (2 + ε) * ε
    (N : ℝ) * (α - β_R - (2 + β_R) * η) - (N : ℝ) * δ_D -
      (β_R * (N : ℝ) + ((N : ℝ) ^ (3 / 2 : ℝ))) * δ_G ≤
    (S.eigCount y : ℝ) := by
  intro β_R η
  have _ := hδD
  by_cases hN0 : N = 0
  · subst hN0
    have h0pow : (0 : ℝ) ^ (3 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simp only [Nat.cast_zero, zero_mul, sub_zero, mul_zero, add_zero, h0pow]
    exact Nat.cast_nonneg _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hβ_pos : 0 < β_R := Real.exp_pos _
  have hv_norm : ∀ p : Fin N, ‖v p‖ = 1 := by
    intro p
    have h1 := hv_orth p p
    simp only [↓reduceIte] at h1
    have h2 : ‖v p‖ ^ 2 = 1 := by
      have hsq : (@inner ℂ PhysSpace _ (v p) (v p)).re = ‖v p‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [← hsq, h1]
      simp
    nlinarith [norm_nonneg (v p)]
  have ha_norm : ∀ p : Fin N, ‖aVec p‖ ≤ 1 + ε := by
    intro p
    have h1 : aVec p = v p + (aVec p - v p) := by abel
    rw [h1]
    calc
      ‖v p + (aVec p - v p)‖ ≤ ‖v p‖ + ‖aVec p - v p‖ := norm_add_le _ _
      _ ≤ 1 + ε := by rw [hv_norm p]; linarith [ha_approx p]
  have hE_nonneg : ∀ r : Fin M, 0 ≤ S.E r := by
    intro r
    by_cases hr : r = ⟨0, hM⟩
    · rw [hr, S.vacuum]
    · exact le_of_lt (S.pos_excited r hr)
  -- Step 1: Lower bound on Tr(D_R)
  have hTrD_low : (N : ℝ) * (α - η) - (N : ℝ) * δ_D ≤
      ∑ p : Fin N, ∑ r : Fin M, Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2 := by
    have hterm : ∀ p : Fin N, α - η - δ_D ≤
        ∑ r : Fin M, Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2 := by
      intro p
      have hre_D : (∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R p r).re =
          ∑ r : Fin M, Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2 := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hmul : star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R p r =
            ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * (star (a_R p r) * a_R p r) := by ring
        have hc : ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * (star (a_R p r) * a_R p r) =
            ((Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.star_def, RCLike.conj_mul]
          rfl
        rw [hmul, hc, Complex.ofReal_re]
      have hdiff1 : |(@inner ℂ PhysSpace _ (aVec p) (T_H (aVec p))).re -
          (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re| ≤ η := by
        have hsub : @inner ℂ PhysSpace _ (aVec p) (T_H (aVec p)) -
            @inner ℂ PhysSpace _ (v p) (T_H (v p)) =
            @inner ℂ PhysSpace _ (aVec p - v p) (T_H (aVec p)) +
            @inner ℂ PhysSpace _ (v p) (T_H (aVec p - v p)) := by
          rw [inner_sub_left, map_sub, inner_sub_right]
          ring
        calc
          |(@inner ℂ PhysSpace _ (aVec p) (T_H (aVec p))).re -
              (@inner ℂ PhysSpace _ (v p) (T_H (v p))).re|
              = |(@inner ℂ PhysSpace _ (aVec p) (T_H (aVec p)) -
                  @inner ℂ PhysSpace _ (v p) (T_H (v p))).re| := by simp
          _ ≤ ‖@inner ℂ PhysSpace _ (aVec p) (T_H (aVec p)) -
                @inner ℂ PhysSpace _ (v p) (T_H (v p))‖ := Complex.abs_re_le_norm _
          _ = ‖@inner ℂ PhysSpace _ (aVec p - v p) (T_H (aVec p)) +
                @inner ℂ PhysSpace _ (v p) (T_H (aVec p - v p))‖ := by rw [hsub]
          _ ≤ ‖@inner ℂ PhysSpace _ (aVec p - v p) (T_H (aVec p))‖ +
                ‖@inner ℂ PhysSpace _ (v p) (T_H (aVec p - v p))‖ := norm_add_le _ _
          _ ≤ ‖aVec p - v p‖ * ‖T_H (aVec p)‖ + ‖v p‖ * ‖T_H (aVec p - v p)‖ :=
                add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
          _ ≤ ‖aVec p - v p‖ * ‖aVec p‖ + ‖v p‖ * ‖aVec p - v p‖ :=
                add_le_add (mul_le_mul_of_nonneg_left (hT_contr _) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_left (hT_contr _) (norm_nonneg _))
          _ ≤ ε * (1 + ε) + 1 * ε := by
                rw [hv_norm p]
                have h1 := mul_le_mul (ha_approx p) (ha_norm p) (norm_nonneg _) hε
                have h2 := ha_approx p
                linarith
          _ = η := by simp only [η]; ring
      have hdiff2 : |(∑ r : Fin M, Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2) -
          (@inner ℂ PhysSpace _ (aVec p) (T_H (aVec p))).re| ≤ δ_D := by
        rw [← hre_D]
        calc
          |(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R p r).re -
              (@inner ℂ PhysSpace _ (aVec p) (T_H (aVec p))).re|
              = |((∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R p r) -
                  @inner ℂ PhysSpace _ (aVec p) (T_H (aVec p))).re| := by simp
          _ ≤ ‖(∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R p r) -
                @inner ℂ PhysSpace _ (aVec p) (T_H (aVec p))‖ := Complex.abs_re_le_norm _
          _ ≤ δ_D := hD_err p p
      have h1 := (abs_le.mp hdiff1).1
      have h2 := (abs_le.mp hdiff2).1
      linarith [hT_low p]
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hterm p
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  -- Step 2: Upper bound on Tr(G_R)
  have hTrG_up : (∑ p : Fin N, ∑ r : Fin M, ‖a_R p r‖ ^ 2) ≤ (N : ℝ) * (1 + η) + (N : ℝ) * δ_G := by
    have hterm : ∀ p : Fin N, (∑ r : Fin M, ‖a_R p r‖ ^ 2) ≤ 1 + η + δ_G := by
      intro p
      have hre_G : (∑ r : Fin M, star (a_R p r) * a_R p r).re = ∑ r : Fin M, ‖a_R p r‖ ^ 2 := by
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun r _ => re_star_mul_self (a_R p r)
      have hre_a : (@inner ℂ PhysSpace _ (aVec p) (aVec p)).re = ‖aVec p‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      have hdiff : |(∑ r : Fin M, ‖a_R p r‖ ^ 2) - ‖aVec p‖ ^ 2| ≤ δ_G := by
        rw [← hre_G, ← hre_a]
        calc
          |(∑ r : Fin M, star (a_R p r) * a_R p r).re -
              (@inner ℂ PhysSpace _ (aVec p) (aVec p)).re|
              = |((∑ r : Fin M, star (a_R p r) * a_R p r) -
                  @inner ℂ PhysSpace _ (aVec p) (aVec p)).re| := by simp
          _ ≤ ‖(∑ r : Fin M, star (a_R p r) * a_R p r) -
                @inner ℂ PhysSpace _ (aVec p) (aVec p)‖ := Complex.abs_re_le_norm _
          _ ≤ δ_G := hG_err p p
      have ha_sq : ‖aVec p‖ ^ 2 ≤ 1 + η := by
        have h1 : ‖aVec p‖ ^ 2 ≤ (1 + ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ha_norm p) 2
        have h2 : (1 + ε) ^ 2 = 1 + η := by simp only [η]; ring
        linarith
      linarith [(abs_le.mp hdiff).2]
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hterm p
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  -- Step 3: Split Tr(D_R) into high-energy (≤ β_R Tr(G_R)) + low-energy block L_set
  let _ := Classical.decPred (fun r : Fin M => S.E r ≤ y)
  let L_set : Finset (Fin M) := Finset.univ.filter (fun r : Fin M => S.E r ≤ y)
  have hTrD_split : (∑ p : Fin N, ∑ r : Fin M, Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2) ≤
      β_R * (∑ p : Fin N, ∑ r : Fin M, ‖a_R p r‖ ^ 2) +
      ∑ p : Fin N, ∑ r ∈ L_set, ‖a_R p r‖ ^ 2 := by
    have hinner : ∀ p : Fin N, (∑ r : Fin M, Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2) ≤
        β_R * (∑ r : Fin M, ‖a_R p r‖ ^ 2) + ∑ r ∈ L_set, ‖a_R p r‖ ^ 2 := by
      intro p
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin M => S.E r ≤ y)]
      have h1 : (∑ r ∈ L_set, Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2) ≤
          ∑ r ∈ L_set, (β_R * ‖a_R p r‖ ^ 2 + ‖a_R p r‖ ^ 2) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hexp_le1 : Real.exp (-t_R * S.E r) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [hE_nonneg r]
        nlinarith [sq_nonneg ‖a_R p r‖, hβ_pos]
      have h2 : (∑ r ∈ Finset.univ.filter (fun r : Fin M => ¬ S.E r ≤ y),
          Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2) ≤
          ∑ r ∈ Finset.univ.filter (fun r : Fin M => ¬ S.E r ≤ y), β_R * ‖a_R p r‖ ^ 2 := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hgt : y < S.E r := not_le.mp (Finset.mem_filter.mp hr).2
        have hexp_le : Real.exp (-t_R * S.E r) ≤ β_R :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
      have hsplit_G : (∑ r : Fin M, β_R * ‖a_R p r‖ ^ 2) =
          (∑ r ∈ L_set, β_R * ‖a_R p r‖ ^ 2) +
          (∑ r ∈ Finset.univ.filter (fun r : Fin M => ¬ S.E r ≤ y), β_R * ‖a_R p r‖ ^ 2) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin M => S.E r ≤ y) _).symm
      rw [Finset.sum_add_distrib] at h1
      rw [hsplit_G]
      linarith
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hinner p
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  -- Step 4: Column-space projection Q onto W = (ker B)ᗮ where B : ℂ^N → ℂ^{L_set}
  let B : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] ({r : Fin M // r ∈ L_set} → ℂ) :=
    { toFun := fun u r => ∑ p : Fin N, u p * a_R p r.1
      map_add' := fun u1 u2 => by
        ext r
        simp only [Pi.add_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext r
        simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring }
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := LinearMap.ker B
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := Kᗮ
  have hWK : Wᗮ = K := Submodule.orthogonal_orthogonal K
  let dW := Module.finrank ℂ W
  let dK := Module.finrank ℂ Wᗮ
  let bW : OrthonormalBasis (Fin dW) ℂ W := stdOrthonormalBasis ℂ W
  let bK : OrthonormalBasis (Fin dK) ℂ Wᗮ := stdOrthonormalBasis ℂ Wᗮ
  have hdW_le_eig : dW ≤ S.eigCount y := by
    have h1 : Module.finrank ℂ K + Module.finrank ℂ W =
        Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) :=
      Submodule.finrank_add_finrank_orthogonal K
    have h2 : Module.finrank ℂ (LinearMap.range B) + Module.finrank ℂ K =
        Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) :=
      LinearMap.finrank_range_add_finrank_ker B
    have h3 : dW = Module.finrank ℂ (LinearMap.range B) := by omega
    have h4 : Module.finrank ℂ (LinearMap.range B) ≤
        Module.finrank ℂ ({r : Fin M // r ∈ L_set} → ℂ) :=
      Submodule.finrank_le _
    have h5 : Module.finrank ℂ ({r : Fin M // r ∈ L_set} → ℂ) = S.eigCount y := by
      rw [Module.finrank_pi_fintype]
      simp [Module.finrank_self, L_set, TransferSpectrum.eigCount]
    omega
  have hdW_le_N : dW ≤ N := by
    have h1 : Module.finrank ℂ W ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) :=
      Submodule.finrank_le W
    simpa [finrank_euclideanSpace_fin] using h1
  -- Parseval on low-energy trace: ∑_{p, r ∈ L_set} |a_R p r|^2 = ∑_{i ∈ Fin dW} ∑_{r ∈ L_set} |B (bW i) r|^2
  have hlow_eq : (∑ p : Fin N, ∑ r ∈ L_set, ‖a_R p r‖ ^ 2) =
      ∑ i : Fin dW, ∑ r ∈ L_set, ‖∑ p : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) p * a_R p r‖ ^ 2 := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    let cr : EuclideanSpace ℂ (Fin N) := (EuclideanSpace.equiv (Fin N) ℂ).symm (fun p => star (a_R p r))
    have hcr_inner : ∀ u : EuclideanSpace ℂ (Fin N),
        @inner ℂ _ _ cr u = ∑ p : Fin N, u p * a_R p r := by
      intro u
      simp [cr, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hcr_norm : (@inner ℂ _ _ cr cr).re = ∑ p : Fin N, ‖a_R p r‖ ^ 2 := by
      rw [hcr_inner]
      simp only [cr, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      change (star (a_R p r) * a_R p r).re = ‖a_R p r‖ ^ 2
      exact re_star_mul_self (a_R p r)
    have hpar := congrArg Complex.re (orthogonal_decomp_parseval W bW bK cr cr)
    rw [Complex.add_re, hcr_norm] at hpar
    have hK_zero : ∀ j : Fin dK, @inner ℂ _ _ cr (bK j : EuclideanSpace ℂ (Fin N)) = 0 := by
      intro j
      have hjK : (bK j : EuclideanSpace ℂ (Fin N)) ∈ K := by
        rw [← hWK]; exact (bK j).2
      have hB0 : B (bK j : EuclideanSpace ℂ (Fin N)) ⟨r, hr⟩ = 0 := by
        have hmem := LinearMap.mem_ker.mp hjK
        exact congrFun hmem ⟨r, hr⟩
      rw [hcr_inner]
      exact hB0
    have hsumK0 : (∑ j : Fin dK, @inner ℂ _ _ cr (bK j : EuclideanSpace ℂ (Fin N)) *
        @inner ℂ _ _ (bK j : EuclideanSpace ℂ (Fin N)) cr).re = 0 := by
      simp [hK_zero]
    rw [hsumK0, add_zero] at hpar
    rw [← hpar, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_conj_symm (bW i : EuclideanSpace ℂ (Fin N)) cr, hcr_inner, ← Complex.star_def,
      mul_comm]
    exact re_star_mul_self _
  -- Bound low-energy block by full G_R on bW
  have hlow_le_GR : (∑ i : Fin dW, ∑ r ∈ L_set,
        ‖∑ p : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) p * a_R p r‖ ^ 2) ≤
      ∑ i : Fin dW, ∑ r : Fin M,
        ‖∑ p : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) p * a_R p r‖ ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L_set) fun _ _ _ => sq_nonneg _
  -- Rewrite full G_R quadratic form in terms of A^* A and entry error E = G_R - A^* A
  let A_lin : EuclideanSpace ℂ (Fin N) → PhysSpace := fun u => ∑ p : Fin N, u p • aVec p
  let V_lin : EuclideanSpace ℂ (Fin N) → PhysSpace := fun u => ∑ p : Fin N, u p • v p
  let E_mat : Fin N → Fin N → ℂ := fun p q =>
    (∑ r : Fin M, star (a_R p r) * a_R q r) - @inner ℂ PhysSpace _ (aVec p) (aVec q)
  have hGR_quad_eq : ∀ u : EuclideanSpace ℂ (Fin N),
      (∑ r : Fin M, ‖∑ p : Fin N, u p * a_R p r‖ ^ 2) =
      ‖A_lin u‖ ^ 2 + (∑ p : Fin N, ∑ q : Fin N, star (u p) * u q * E_mat p q).re := by
    intro u
    have hL : (∑ r : Fin M, ‖∑ p : Fin N, u p * a_R p r‖ ^ 2) =
        (∑ p : Fin N, ∑ q : Fin N, star (u p) * u q * (∑ r : Fin M, star (a_R p r) * a_R q r)).re := by
      have hc : (∑ r : Fin M, ((‖∑ p : Fin N, u p * a_R p r‖ ^ 2 : ℝ) : ℂ)) =
          ∑ p : Fin N, ∑ q : Fin N, star (u p) * u q * (∑ r : Fin M, star (a_R p r) * a_R q r) := by
        calc
          (∑ r : Fin M, ((‖∑ p : Fin N, u p * a_R p r‖ ^ 2 : ℝ) : ℂ))
              = ∑ r : Fin M, star (∑ p : Fin N, u p * a_R p r) * (∑ q : Fin N, u q * a_R q r) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Complex.star_def, RCLike.conj_mul]
                norm_cast
          _ = ∑ r : Fin M, ∑ p : Fin N, ∑ q : Fin N,
                star (u p) * u q * (star (a_R p r) * a_R q r) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [star_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [star_mul]; ring
          _ = ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin M,
                star (u p) * u q * (star (a_R p r) * a_R q r) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ p : Fin N, ∑ q : Fin N, star (u p) * u q * (∑ r : Fin M, star (a_R p r) * a_R q r) := by
                refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.mul_sum]
      have hre := congrArg Complex.re hc
      rw [Complex.re_sum] at hre
      simpa only [Complex.ofReal_re] using hre
    have hA : ‖A_lin u‖ ^ 2 =
        (∑ p : Fin N, ∑ q : Fin N, star (u p) * u q * @inner ℂ PhysSpace _ (aVec p) (aVec q)).re := by
      have hc : ((‖A_lin u‖ ^ 2 : ℝ) : ℂ) =
          ∑ p : Fin N, ∑ q : Fin N, star (u p) * u q * @inner ℂ PhysSpace _ (aVec p) (aVec q) := by
        have hnorm_in : ((‖A_lin u‖ ^ 2 : ℝ) : ℂ) = @inner ℂ PhysSpace _ (A_lin u) (A_lin u) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          norm_cast
        rw [hnorm_in]
        dsimp only [A_lin]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [inner_smul_left, inner_smul_right]
        simp only [Complex.star_def]
        ring
      have hre := congrArg Complex.re hc
      simpa only [Complex.ofReal_re] using hre
    rw [hL, hA, ← Complex.add_re]
    congr 1
    simp only [E_mat, mul_sub, Finset.sum_sub_distrib]
    ring
  -- Step 5: Bound ∑_i (‖A_lin (bW i)‖^2 - 1) ≤ η N via Parseval on A_lin - V_lin
  have hV_norm : ∀ i : Fin dW, ‖V_lin (bW i : EuclideanSpace ℂ (Fin N))‖ = 1 := by
    intro i
    have hsq : ((‖V_lin (bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have hnorm_in : ((‖V_lin (bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2 : ℝ) : ℂ) =
          @inner ℂ PhysSpace _ (V_lin (bW i : EuclideanSpace ℂ (Fin N)))
            (V_lin (bW i : EuclideanSpace ℂ (Fin N))) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        norm_cast
      rw [hnorm_in]
      dsimp only [V_lin]
      rw [sum_inner]
      have hdiag : (∑ p : Fin N, @inner ℂ PhysSpace _
          ((bW i : EuclideanSpace ℂ (Fin N)) p • v p)
          (∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q • v q)) =
          ∑ p : Fin N, (starRingEnd ℂ) ((bW i : EuclideanSpace ℂ (Fin N)) p) *
            (bW i : EuclideanSpace ℂ (Fin N)) p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [inner_sum]
        simp only [inner_smul_left, inner_smul_right, hv_orth, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
      rw [hdiag]
      have hunit : ‖(bW i : EuclideanSpace ℂ (Fin N))‖ = 1 := bW.orthonormal.1 i
      have hnorm : ((‖(bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2 : ℝ) : ℂ) =
          ∑ p : Fin N, (starRingEnd ℂ) ((bW i : EuclideanSpace ℂ (Fin N)) p) *
            (bW i : EuclideanSpace ℂ (Fin N)) p := by
        have h1 : ((‖(bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2 : ℝ) : ℂ) =
            @inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) (bW i : EuclideanSpace ℂ (Fin N)) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          norm_cast
        rw [h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun p _ => by simp [mul_comm]
      rw [← hnorm, hunit]
      norm_cast
    have hre : ‖V_lin (bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2 = 1 := by
      have := congrArg Complex.re hsq
      simpa only [Complex.ofReal_re, Complex.one_re] using this
    nlinarith [norm_nonneg (V_lin (bW i : EuclideanSpace ℂ (Fin N)))]
  have hD_parseval : (∑ i : Fin dW, ‖A_lin (bW i : EuclideanSpace ℂ (Fin N)) -
        V_lin (bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2) ≤ (N : ℝ) * ε ^ 2 := by
    let D_lin : EuclideanSpace ℂ (Fin N) → PhysSpace := fun u => ∑ p : Fin N, u p • (aVec p - v p)
    have hDeq : ∀ u, A_lin u - V_lin u = D_lin u := fun u => by
      simp only [A_lin, V_lin, D_lin, ← Finset.sum_sub_distrib, ← smul_sub]
    have hfull : (∑ i : Fin dW, ‖D_lin (bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2) +
        (∑ j : Fin dK, ‖D_lin (bK j : EuclideanSpace ℂ (Fin N))‖ ^ 2) =
        ∑ p : Fin N, ‖aVec p - v p‖ ^ 2 := by
      have hD_sq : ∀ u : EuclideanSpace ℂ (Fin N), ((‖D_lin u‖ ^ 2 : ℝ) : ℂ) =
          ∑ p : Fin N, ∑ q : Fin N, star (u p) * u q *
            @inner ℂ PhysSpace _ (aVec p - v p) (aVec q - v q) := by
        intro u
        have hnorm_in : ((‖D_lin u‖ ^ 2 : ℝ) : ℂ) = @inner ℂ PhysSpace _ (D_lin u) (D_lin u) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          norm_cast
        rw [hnorm_in]
        dsimp only [D_lin]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [inner_smul_left, inner_smul_right]
        simp only [Complex.star_def]
        ring
      have hc : (∑ i : Fin dW, ((‖D_lin (bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2 : ℝ) : ℂ)) +
          (∑ j : Fin dK, ((‖D_lin (bK j : EuclideanSpace ℂ (Fin N))‖ ^ 2 : ℝ) : ℂ)) =
          ∑ p : Fin N, ((‖aVec p - v p‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [hD_sq]
        have hswapW : (∑ i : Fin dW, ∑ p : Fin N, ∑ q : Fin N,
              star ((bW i : EuclideanSpace ℂ (Fin N)) p) *
              (bW i : EuclideanSpace ℂ (Fin N)) q *
              @inner ℂ PhysSpace _ (aVec p - v p) (aVec q - v q)) =
            ∑ p : Fin N, ∑ q : Fin N, ∑ i : Fin dW,
              star ((bW i : EuclideanSpace ℂ (Fin N)) p) *
              (bW i : EuclideanSpace ℂ (Fin N)) q *
              @inner ℂ PhysSpace _ (aVec p - v p) (aVec q - v q) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
        have hswapK : (∑ j : Fin dK, ∑ p : Fin N, ∑ q : Fin N,
              star ((bK j : EuclideanSpace ℂ (Fin N)) p) *
              (bK j : EuclideanSpace ℂ (Fin N)) q *
              @inner ℂ PhysSpace _ (aVec p - v p) (aVec q - v q)) =
            ∑ p : Fin N, ∑ q : Fin N, ∑ j : Fin dK,
              star ((bK j : EuclideanSpace ℂ (Fin N)) p) *
              (bK j : EuclideanSpace ℂ (Fin N)) q *
              @inner ℂ PhysSpace _ (aVec p - v p) (aVec q - v q) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
        rw [hswapW, hswapK, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]
        have hinner : (∑ q : Fin N,
            ((∑ i : Fin dW, star ((bW i : EuclideanSpace ℂ (Fin N)) p) *
                (bW i : EuclideanSpace ℂ (Fin N)) q *
                @inner ℂ PhysSpace _ (aVec p - v p) (aVec q - v q)) +
             (∑ j : Fin dK, star ((bK j : EuclideanSpace ℂ (Fin N)) p) *
                (bK j : EuclideanSpace ℂ (Fin N)) q *
                @inner ℂ PhysSpace _ (aVec p - v p) (aVec q - v q)))) =
            ∑ q : Fin N, (if p = q then (1 : ℂ) else 0) *
              @inner ℂ PhysSpace _ (aVec p - v p) (aVec q - v q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, basis_coord_completeness W bW bK p q]
        rw [hinner]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          inner_self_eq_norm_sq_to_K]
        norm_cast
      have hre := congrArg Complex.re hc
      rw [Complex.add_re, Complex.re_sum, Complex.re_sum, Complex.re_sum] at hre
      simpa only [Complex.ofReal_re] using hre
    have hK_nn : 0 ≤ ∑ j : Fin dK, ‖D_lin (bK j : EuclideanSpace ℂ (Fin N))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum_eps : (∑ p : Fin N, ‖aVec p - v p‖ ^ 2) ≤ (N : ℝ) * ε ^ 2 := by
      have h1 : (∑ p : Fin N, ‖aVec p - v p‖ ^ 2) ≤ ∑ _p : Fin N, ε ^ 2 :=
        Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (ha_approx p) 2
      simpa using h1
    simp_rw [hDeq]
    linarith
  have hA_bound : (∑ i : Fin dW, ‖A_lin (bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2) ≤
      (dW : ℝ) + η * (N : ℝ) := by
    have hpt : ∀ i : Fin dW, ‖A_lin (bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2 ≤
        1 + 2 * ‖A_lin (bW i : EuclideanSpace ℂ (Fin N)) - V_lin (bW i : EuclideanSpace ℂ (Fin N))‖ +
          ‖A_lin (bW i : EuclideanSpace ℂ (Fin N)) - V_lin (bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2 := by
      intro i
      have htri : ‖A_lin (bW i : EuclideanSpace ℂ (Fin N))‖ ≤
          1 + ‖A_lin (bW i : EuclideanSpace ℂ (Fin N)) - V_lin (bW i : EuclideanSpace ℂ (Fin N))‖ := by
        have h1 : A_lin (bW i : EuclideanSpace ℂ (Fin N)) =
            V_lin (bW i : EuclideanSpace ℂ (Fin N)) +
            (A_lin (bW i : EuclideanSpace ℂ (Fin N)) - V_lin (bW i : EuclideanSpace ℂ (Fin N))) := by abel
        conv_lhs => rw [h1]
        calc
          ‖V_lin (bW i : EuclideanSpace ℂ (Fin N)) +
              (A_lin (bW i : EuclideanSpace ℂ (Fin N)) - V_lin (bW i : EuclideanSpace ℂ (Fin N)))‖
              ≤ ‖V_lin (bW i : EuclideanSpace ℂ (Fin N))‖ +
                ‖A_lin (bW i : EuclideanSpace ℂ (Fin N)) - V_lin (bW i : EuclideanSpace ℂ (Fin N))‖ :=
                norm_add_le _ _
          _ = 1 + ‖A_lin (bW i : EuclideanSpace ℂ (Fin N)) - V_lin (bW i : EuclideanSpace ℂ (Fin N))‖ := by
                rw [hV_norm i]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      linarith
    have hcs : (∑ i : Fin dW, ‖A_lin (bW i : EuclideanSpace ℂ (Fin N)) -
          V_lin (bW i : EuclideanSpace ℂ (Fin N))‖) ≤ (N : ℝ) * ε := by
      have hsq_cs := finset_sq_sum_le_card_mul_sum_sq Finset.univ
        (fun i : Fin dW => ‖A_lin (bW i : EuclideanSpace ℂ (Fin N)) -
          V_lin (bW i : EuclideanSpace ℂ (Fin N))‖)
      simp only [Finset.card_univ, Fintype.card_fin] at hsq_cs
      have hdW_r : (dW : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hdW_le_N
      have hle_sq : (∑ i : Fin dW, ‖A_lin (bW i : EuclideanSpace ℂ (Fin N)) -
            V_lin (bW i : EuclideanSpace ℂ (Fin N))‖) ^ 2 ≤ ((N : ℝ) * ε) ^ 2 := by
        calc
          (∑ i : Fin dW, ‖A_lin (bW i : EuclideanSpace ℂ (Fin N)) -
                V_lin (bW i : EuclideanSpace ℂ (Fin N))‖) ^ 2
              ≤ (dW : ℝ) * ∑ i : Fin dW, ‖A_lin (bW i : EuclideanSpace ℂ (Fin N)) -
                  V_lin (bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2 := hsq_cs
          _ ≤ (N : ℝ) * ((N : ℝ) * ε ^ 2) :=
              mul_le_mul hdW_r hD_parseval (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hN_pos)
          _ = ((N : ℝ) * ε) ^ 2 := by ring
      nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
        norm_nonneg (A_lin (bW i : EuclideanSpace ℂ (Fin N)) - V_lin (bW i : EuclideanSpace ℂ (Fin N))),
        mul_nonneg (le_of_lt hN_pos) hε]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum
    have hη_eq : η * (N : ℝ) = 2 * ((N : ℝ) * ε) + (N : ℝ) * ε ^ 2 := by simp only [η]; ring
    linarith
  -- Step 6: Bound ∑_i Re(u_i^* E_mat u_i) ≤ N^{3/2} δ_G via Parseval on rows of E_mat
  have hE_bound : (∑ i : Fin dW, (∑ p : Fin N, ∑ q : Fin N,
        star ((bW i : EuclideanSpace ℂ (Fin N)) p) *
        (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q).re) ≤
      ((N : ℝ) ^ (3 / 2 : ℝ)) * δ_G := by
    have hrow_sum : (∑ i : Fin dW, ∑ p : Fin N,
          ‖∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q‖ ^ 2) ≤
        (N : ℝ) ^ 2 * δ_G ^ 2 := by
      rw [Finset.sum_comm]
      have hper_p : ∀ p : Fin N,
          (∑ i : Fin dW, ‖∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q‖ ^ 2) ≤
          (N : ℝ) * δ_G ^ 2 := by
        intro p
        let cp : EuclideanSpace ℂ (Fin N) :=
          (EuclideanSpace.equiv (Fin N) ℂ).symm (fun q => star (E_mat p q))
        have hcp_inner : ∀ u : EuclideanSpace ℂ (Fin N),
            @inner ℂ _ _ cp u = ∑ q : Fin N, u q * E_mat p q := by
          intro u
          simp [cp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        have hpar := congrArg Complex.re (orthogonal_decomp_parseval W bW bK cp cp)
        rw [Complex.add_re] at hpar
        have hcp_norm : (@inner ℂ _ _ cp cp).re = ∑ q : Fin N, ‖E_mat p q‖ ^ 2 := by
          rw [hcp_inner]
          simp only [cp, Complex.re_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          change (star (E_mat p q) * E_mat p q).re = ‖E_mat p q‖ ^ 2
          exact re_star_mul_self (E_mat p q)
        have hW_eq : (∑ i : Fin dW, @inner ℂ _ _ cp (bW i : EuclideanSpace ℂ (Fin N)) *
            @inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) cp).re =
            ∑ i : Fin dW, ‖∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q‖ ^ 2 := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← inner_conj_symm (bW i : EuclideanSpace ℂ (Fin N)) cp, hcp_inner, ← Complex.star_def,
            mul_comm]
          exact re_star_mul_self _
        have hK_nn : 0 ≤ (∑ j : Fin dK, @inner ℂ _ _ cp (bK j : EuclideanSpace ℂ (Fin N)) *
            @inner ℂ _ _ (bK j : EuclideanSpace ℂ (Fin N)) cp).re := by
          rw [Complex.re_sum]
          refine Finset.sum_nonneg fun j _ => ?_
          rw [← inner_conj_symm (bK j : EuclideanSpace ℂ (Fin N)) cp, ← Complex.star_def, mul_comm,
            re_star_mul_self]
          exact sq_nonneg _
        have hE_sq : (∑ q : Fin N, ‖E_mat p q‖ ^ 2) ≤ (N : ℝ) * δ_G ^ 2 := by
          have h1 : (∑ q : Fin N, ‖E_mat p q‖ ^ 2) ≤ ∑ _q : Fin N, δ_G ^ 2 :=
            Finset.sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg _) (hG_err p q) 2
          simpa using h1
        linarith
      have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hper_p p
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith
    -- For each i, |u_i^* E_mat u_i| ≤ ‖E_mat u_i‖₂ since ‖u_i‖₂ = 1
    have hpt_i : ∀ i : Fin dW,
        (∑ p : Fin N, ∑ q : Fin N, star ((bW i : EuclideanSpace ℂ (Fin N)) p) *
          (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q).re ≤
        Real.sqrt (∑ p : Fin N, ‖∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q‖ ^ 2) := by
      intro i
      let Eu : EuclideanSpace ℂ (Fin N) :=
        (EuclideanSpace.equiv (Fin N) ℂ).symm
          (fun p => ∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q)
      have hinner_eq : @inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) Eu =
          ∑ p : Fin N, ∑ q : Fin N, star ((bW i : EuclideanSpace ℂ (Fin N)) p) *
            (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun p _ => ?_
        change (∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q) *
            (starRingEnd ℂ) ((bW i : EuclideanSpace ℂ (Fin N)) p) = _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by simp; ring
      have hEu_norm : ‖Eu‖ = Real.sqrt (∑ p : Fin N,
          ‖∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q‖ ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        rfl
      calc
        (∑ p : Fin N, ∑ q : Fin N, star ((bW i : EuclideanSpace ℂ (Fin N)) p) *
            (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q).re
            = (@inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) Eu).re := by rw [hinner_eq]
        _ ≤ ‖@inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) Eu‖ := Complex.re_le_norm _
        _ ≤ ‖(bW i : EuclideanSpace ℂ (Fin N))‖ * ‖Eu‖ := norm_inner_le_norm _ _
        _ = ‖Eu‖ := by
              have h1 : ‖(bW i : EuclideanSpace ℂ (Fin N))‖ = 1 := bW.orthonormal.1 i
              rw [h1, one_mul]
        _ = Real.sqrt (∑ p : Fin N,
              ‖∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q‖ ^ 2) := hEu_norm
    have hsum_sqrt : (∑ i : Fin dW, Real.sqrt (∑ p : Fin N,
          ‖∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q‖ ^ 2)) ≤
        ((N : ℝ) ^ (3 / 2 : ℝ)) * δ_G := by
      have hsq_cs := finset_sq_sum_le_card_mul_sum_sq Finset.univ
        (fun i : Fin dW => Real.sqrt (∑ p : Fin N,
          ‖∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q‖ ^ 2))
      simp only [Finset.card_univ, Fintype.card_fin] at hsq_cs
      have hsq_simp : (∑ i : Fin dW, (Real.sqrt (∑ p : Fin N,
            ‖∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q‖ ^ 2)) ^ 2) =
          ∑ i : Fin dW, ∑ p : Fin N,
            ‖∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ =>
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [hsq_simp] at hsq_cs
      have hdW_r : (dW : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hdW_le_N
      have hN32_sq : ((N : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (N : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hN_pos)]
        norm_num
      have hle_sq : (∑ i : Fin dW, Real.sqrt (∑ p : Fin N,
            ‖∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q‖ ^ 2)) ^ 2 ≤
          (((N : ℝ) ^ (3 / 2 : ℝ)) * δ_G) ^ 2 := by
        calc
          (∑ i : Fin dW, Real.sqrt (∑ p : Fin N,
                ‖∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q‖ ^ 2)) ^ 2
              ≤ (dW : ℝ) * (∑ i : Fin dW, ∑ p : Fin N,
                  ‖∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q‖ ^ 2) := hsq_cs
          _ ≤ (N : ℝ) * ((N : ℝ) ^ 2 * δ_G ^ 2) :=
              mul_le_mul hdW_r hrow_sum (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (le_of_lt hN_pos)
          _ = (N : ℝ) ^ 3 * δ_G ^ 2 := by ring
          _ = (((N : ℝ) ^ (3 / 2 : ℝ)) * δ_G) ^ 2 := by rw [mul_pow, hN32_sq]
      have hRHS_nn : 0 ≤ ((N : ℝ) ^ (3 / 2 : ℝ)) * δ_G :=
        mul_nonneg (Real.rpow_nonneg (le_of_lt hN_pos) _) hδG
      nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
        Real.sqrt_nonneg (∑ p : Fin N, ‖∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q‖ ^ 2)]
    exact le_trans (Finset.sum_le_sum fun i _ => hpt_i i) hsum_sqrt
  -- Step 7: Combine all inequalities
  have hlow_bound : (∑ p : Fin N, ∑ r ∈ L_set, ‖a_R p r‖ ^ 2) ≤
      (S.eigCount y : ℝ) + η * (N : ℝ) + ((N : ℝ) ^ (3 / 2 : ℝ)) * δ_G := by
    have hsum_quad : (∑ i : Fin dW, ∑ r : Fin M,
          ‖∑ p : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) p * a_R p r‖ ^ 2) =
        (∑ i : Fin dW, ‖A_lin (bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2) +
        (∑ i : Fin dW, (∑ p : Fin N, ∑ q : Fin N,
          star ((bW i : EuclideanSpace ℂ (Fin N)) p) *
          (bW i : EuclideanSpace ℂ (Fin N)) q * E_mat p q).re) := by
      simp_rw [hGR_quad_eq, Finset.sum_add_distrib]
    have hdW_cast : (dW : ℝ) ≤ (S.eigCount y : ℝ) := Nat.cast_le.mpr hdW_le_eig
    linarith [hlow_eq, hlow_le_GR, hsum_quad, hA_bound, hE_bound]
  have hβ_TrG : β_R * (∑ p : Fin N, ∑ r : Fin M, ‖a_R p r‖ ^ 2) ≤
      β_R * ((N : ℝ) * (1 + η) + (N : ℝ) * δ_G) :=
    mul_le_mul_of_nonneg_left hTrG_up (le_of_lt hβ_pos)
  linarith

/-! ### Section 5.3: Faster decay without an atom at `m`, from the joint energy–mass measure -/

/-- Section 5.3 Theorem 1.1(c) (faster decay without an atom at `m`, derived directly from the finite
joint energy–mass spectral measure): if `σ` vanishes on `(-∞, m)`, `{m}`, and `(m, m + 2ε)`,
`map Prod.snd μ ≪ σ`, and `energy ≥ mass` `μ`-a.e., then `∫ e^{-t E} dμ ≤ μ(univ) e^{-(m+ε)t}`
for all `t ≥ 0`. -/
theorem sec5_no_atom_faster_decay
    (μ : MeasureTheory.Measure (ℝ × ℝ)) [MeasureTheory.IsFiniteMeasure μ]
    (σ : MeasureTheory.Measure ℝ) (m ε : ℝ) (hε : 0 < ε)
    (h_below : σ (Set.Iio m) = 0)
    (h_atom : σ {m} = 0)
    (h_gap : σ (Set.Ioo m (m + 2 * ε)) = 0)
    (h_ac : MeasureTheory.Measure.AbsolutelyContinuous (MeasureTheory.Measure.map Prod.snd μ) σ)
    (h_ge : ∀ᵐ p : ℝ × ℝ ∂μ, p.2 ≤ p.1) :
    ∀ t : ℝ, 0 ≤ t →
      (∫ p : ℝ × ℝ, Real.exp (-t * p.1) ∂μ) ≤
        (μ Set.univ).toReal * Real.exp (-(m + ε) * t) := by
  have hσ_zero : σ (Set.Iio (m + 2 * ε)) = 0 := by
    have hsub : Set.Iio (m + 2 * ε) ⊆ Set.Iio m ∪ ({m} ∪ Set.Ioo m (m + 2 * ε)) := by
      intro x hx
      rcases lt_trichotomy x m with hlt | rfl | hgt
      · exact Or.inl hlt
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hgt, hx⟩)
    refine MeasureTheory.measure_mono_null hsub ?_
    exact MeasureTheory.measure_union_null h_below (MeasureTheory.measure_union_null h_atom h_gap)
  have hmap_zero : (MeasureTheory.Measure.map Prod.snd μ) (Set.Iio (m + 2 * ε)) = 0 :=
    h_ac hσ_zero
  have hpre_zero : μ (Prod.snd ⁻¹' Set.Iio (m + 2 * ε)) = 0 := by
    rwa [MeasureTheory.Measure.map_apply measurable_snd measurableSet_Iio] at hmap_zero
  have hae_snd : ∀ᵐ p : ℝ × ℝ ∂μ, m + 2 * ε ≤ p.2 := by
    rw [MeasureTheory.ae_iff]
    have hset : {p : ℝ × ℝ | ¬ m + 2 * ε ≤ p.2} = Prod.snd ⁻¹' Set.Iio (m + 2 * ε) := by
      ext p; simp
    rw [hset]
    exact hpre_zero
  have hae_fst : ∀ᵐ p : ℝ × ℝ ∂μ, m + ε ≤ p.1 := by
    filter_upwards [hae_snd, h_ge] with p hp2 hp12
    linarith
  intro t ht
  have hae_le : ∀ᵐ p : ℝ × ℝ ∂μ, Real.exp (-t * p.1) ≤ Real.exp (-(m + ε) * t) := by
    filter_upwards [hae_fst] with p hp
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hint_const : MeasureTheory.Integrable (fun _ : ℝ × ℝ => Real.exp (-(m + ε) * t)) μ :=
    MeasureTheory.integrable_const _
  have hint_exp : MeasureTheory.Integrable (fun p : ℝ × ℝ => Real.exp (-t * p.1)) μ := by
    refine hint_const.mono' (by fun_prop) ?_
    filter_upwards [hae_le] with p hp
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    exact hp
  calc
    (∫ p : ℝ × ℝ, Real.exp (-t * p.1) ∂μ)
        ≤ ∫ _ : ℝ × ℝ, Real.exp (-(m + ε) * t) ∂μ :=
          MeasureTheory.integral_mono_ae hint_exp hint_const hae_le
    _ = (μ Set.univ).toReal * Real.exp (-(m + ε) * t) := by
          rw [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.Measure.real_def]

/-! ### Section 5.4: Two-particle invariant-mass pushforward absolute continuity -/

private lemma twoParticleMassSq_slice_hasDerivAt (m u q1 q2 x : ℝ) (hm : 0 < m) :
    let ωx := Real.sqrt (m ^ 2 + x ^ 2 + u ^ 2)
    let ωq := Real.sqrt (m ^ 2 + q1 ^ 2 + q2 ^ 2)
    HasDerivAt
      (fun t : ℝ =>
        ((MinkowskiVec.onShell m t u).add (MinkowskiVec.onShell m q1 q2)).normSq)
      (2 * (x * ωq - q1 * ωx) / ωx) x := by
  intro ωx ωq
  have hrad_pos : 0 < m ^ 2 + x ^ 2 + u ^ 2 := by positivity
  have hωx_pos : 0 < ωx := Real.sqrt_pos.mpr hrad_pos
  have h1 : HasDerivAt (fun t : ℝ => m ^ 2 + t ^ 2 + u ^ 2) (2 * x) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    simpa using (hsq.const_add (m ^ 2)).add_const (u ^ 2)
  have hω : HasDerivAt (fun t : ℝ => Real.sqrt (m ^ 2 + t ^ 2 + u ^ 2)) (x / ωx) x := by
    have h := (Real.hasDerivAt_sqrt (ne_of_gt hrad_pos)).comp x h1
    refine h.congr_deriv ?_
    have hωne : ωx ≠ 0 := ne_of_gt hωx_pos
    field_simp [hωne]
    rfl
  have hadd_sq : HasDerivAt
      (fun t : ℝ => (Real.sqrt (m ^ 2 + t ^ 2 + u ^ 2) + ωq) ^ 2)
      (2 * (ωx + ωq) * (x / ωx)) x := by
    have h := (hasDerivAt_pow 2 (ωx + ωq)).comp x (hω.add_const ωq)
    refine h.congr_deriv ?_
    norm_num
  have hsub_sq : HasDerivAt (fun t : ℝ => (t + q1) ^ 2) (2 * (x + q1)) x := by
    have h := (hasDerivAt_pow 2 (x + q1)).comp x ((hasDerivAt_id x).add_const q1)
    refine h.congr_deriv ?_
    norm_num
  have htot : HasDerivAt
      (fun t : ℝ => (Real.sqrt (m ^ 2 + t ^ 2 + u ^ 2) + ωq) ^ 2 - (t + q1) ^ 2 - (u + q2) ^ 2)
      (2 * (ωx + ωq) * (x / ωx) - 2 * (x + q1)) x := by
    simpa using (hadd_sq.sub hsub_sq).sub_const ((u + q2) ^ 2)
  have hfun_eq : (fun t : ℝ =>
      ((MinkowskiVec.onShell m t u).add (MinkowskiVec.onShell m q1 q2)).normSq) =
      (fun t : ℝ => (Real.sqrt (m ^ 2 + t ^ 2 + u ^ 2) + ωq) ^ 2 - (t + q1) ^ 2 - (u + q2) ^ 2) := by
    ext t
    unfold MinkowskiVec.onShell MinkowskiVec.add MinkowskiVec.normSq MinkowskiVec.dot
    ring
  rw [hfun_eq]
  convert htot using 1
  have hωne : ωx ≠ 0 := ne_of_gt hωx_pos
  field_simp [hωne]
  ring

private lemma twoParticle_deriv_sign (m u q1 q2 x : ℝ) (hm : 0 < m) :
    let x0 := q1 * Real.sqrt ((m ^ 2 + u ^ 2) / (m ^ 2 + q2 ^ 2))
    let ωx := Real.sqrt (m ^ 2 + x ^ 2 + u ^ 2)
    let ωq := Real.sqrt (m ^ 2 + q1 ^ 2 + q2 ^ 2)
    (x0 < x → 0 < x * ωq - q1 * ωx) ∧ (x < x0 → x * ωq - q1 * ωx < 0) := by
  intro x0 ωx ωq
  have hωx_pos : 0 < ωx := Real.sqrt_pos.mpr (by positivity)
  have hωq_pos : 0 < ωq := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < m ^ 2 + q2 ^ 2 := by positivity
  have hx0_sq : x0 ^ 2 * (m ^ 2 + q2 ^ 2) = q1 ^ 2 * (m ^ 2 + u ^ 2) := by
    have hsq : (Real.sqrt ((m ^ 2 + u ^ 2) / (m ^ 2 + q2 ^ 2))) ^ 2 =
        (m ^ 2 + u ^ 2) / (m ^ 2 + q2 ^ 2) := Real.sq_sqrt (by positivity)
    calc
      x0 ^ 2 * (m ^ 2 + q2 ^ 2)
          = q1 ^ 2 * (Real.sqrt ((m ^ 2 + u ^ 2) / (m ^ 2 + q2 ^ 2))) ^ 2 * (m ^ 2 + q2 ^ 2) := by
            simp only [x0]; ring
      _ = q1 ^ 2 * ((m ^ 2 + u ^ 2) / (m ^ 2 + q2 ^ 2)) * (m ^ 2 + q2 ^ 2) := by rw [hsq]
      _ = q1 ^ 2 * (m ^ 2 + u ^ 2) := by field_simp [ne_of_gt hden_pos]
  have hdiff_sq : (x * ωq) ^ 2 - (q1 * ωx) ^ 2 = (x ^ 2 - x0 ^ 2) * (m ^ 2 + q2 ^ 2) := by
    have h1 : ωq ^ 2 = m ^ 2 + q1 ^ 2 + q2 ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : ωx ^ 2 = m ^ 2 + x ^ 2 + u ^ 2 := Real.sq_sqrt (by positivity)
    calc
      (x * ωq) ^ 2 - (q1 * ωx) ^ 2
          = x ^ 2 * ωq ^ 2 - q1 ^ 2 * ωx ^ 2 := by ring
      _ = x ^ 2 * (m ^ 2 + q1 ^ 2 + q2 ^ 2) - q1 ^ 2 * (m ^ 2 + x ^ 2 + u ^ 2) := by rw [h1, h2]
      _ = x ^ 2 * (m ^ 2 + q2 ^ 2) - q1 ^ 2 * (m ^ 2 + u ^ 2) := by ring
      _ = x ^ 2 * (m ^ 2 + q2 ^ 2) - x0 ^ 2 * (m ^ 2 + q2 ^ 2) := by rw [← hx0_sq]
      _ = (x ^ 2 - x0 ^ 2) * (m ^ 2 + q2 ^ 2) := by ring
  have hrt_pos : 0 < Real.sqrt ((m ^ 2 + u ^ 2) / (m ^ 2 + q2 ^ 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  constructor
  · intro hgt
    rcases le_or_gt 0 q1 with hq1 | hq1
    · have hx0_nn : 0 ≤ x0 := mul_nonneg hq1 (le_of_lt hrt_pos)
      have hx_pos : 0 < x := lt_of_le_of_lt hx0_nn hgt
      have hsq_gt : x0 ^ 2 < x ^ 2 := by nlinarith
      have hprod_gt : (q1 * ωx) ^ 2 < (x * ωq) ^ 2 := by nlinarith
      nlinarith [mul_nonneg hq1 (le_of_lt hωx_pos), mul_pos hx_pos hωq_pos]
    · rcases le_or_gt 0 x with hx | hx
      · have h1 : 0 ≤ x * ωq := mul_nonneg hx (le_of_lt hωq_pos)
        have h2 : q1 * ωx < 0 := mul_neg_of_neg_of_pos hq1 hωx_pos
        linarith
      · have hsq_lt : x ^ 2 < x0 ^ 2 := by nlinarith
        have hprod_lt : (x * ωq) ^ 2 < (q1 * ωx) ^ 2 := by nlinarith
        have h1 : x * ωq < 0 := mul_neg_of_neg_of_pos hx hωq_pos
        have h2 : q1 * ωx < 0 := mul_neg_of_neg_of_pos hq1 hωx_pos
        nlinarith
  · intro hlt
    rcases le_or_gt 0 q1 with hq1 | hq1
    · rcases le_or_gt 0 x with hx | hx
      · have hsq_lt : x ^ 2 < x0 ^ 2 := by nlinarith
        have hprod_lt : (x * ωq) ^ 2 < (q1 * ωx) ^ 2 := by nlinarith
        nlinarith [mul_nonneg hq1 (le_of_lt hωx_pos), mul_nonneg hx (le_of_lt hωq_pos)]
      · have h1 : x * ωq < 0 := mul_neg_of_neg_of_pos hx hωq_pos
        have h2 : 0 ≤ q1 * ωx := mul_nonneg hq1 (le_of_lt hωx_pos)
        linarith
    · have hx0_neg : x0 < 0 := mul_neg_of_neg_of_pos hq1 hrt_pos
      have hx_neg : x < 0 := lt_trans hlt hx0_neg
      have hsq_gt : x0 ^ 2 < x ^ 2 := by nlinarith
      have hprod_gt : (q1 * ωx) ^ 2 < (x * ωq) ^ 2 := by nlinarith
      have h1 : x * ωq < 0 := mul_neg_of_neg_of_pos hx_neg hωq_pos
      have h2 : q1 * ωx < 0 := mul_neg_of_neg_of_pos hq1 hωx_pos
      nlinarith

private lemma twoParticleMass_slice_null (m u q1 q2 : ℝ) (hm : 0 < m)
    (t : Set ℝ) (ht_meas : MeasurableSet t) (ht_null : MeasureTheory.volume t = 0) :
    MeasureTheory.volume {x : ℝ | twoParticleInvMass m ((x, u), (q1, q2)) ∈ t} = 0 := by
  let g : ℝ → ℝ := fun x => twoParticleInvMass m ((x, u), (q1, q2))
  let F : ℝ → ℝ := fun x =>
    ((MinkowskiVec.onShell m x u).add (MinkowskiVec.onShell m q1 q2)).normSq
  have hF_ge : ∀ x : ℝ, (2 * m) ^ 2 ≤ F x := by
    intro x
    have hon1 : (MinkowskiVec.onShell m x u).OnMassShell m := by
      refine ⟨Real.sqrt_pos.mpr (by positivity), ?_⟩
      unfold MinkowskiVec.onShell MinkowskiVec.normSq MinkowskiVec.dot
      have hsq := Real.sq_sqrt (show 0 ≤ m ^ 2 + x ^ 2 + u ^ 2 by positivity)
      nlinarith
    have hon2 : (MinkowskiVec.onShell m q1 q2).OnMassShell m := by
      refine ⟨Real.sqrt_pos.mpr (by positivity), ?_⟩
      unfold MinkowskiVec.onShell MinkowskiVec.normSq MinkowskiVec.dot
      have hsq := Real.sq_sqrt (show 0 ≤ m ^ 2 + q1 ^ 2 + q2 ^ 2 by positivity)
      nlinarith
    have h2m := (two_particle_mass_support m hm).1 _ _ hon1 hon2
    have hF_nn : 0 ≤ F x := by
      have h1 := pow_le_pow_left₀ (by positivity) h2m 2
      by_contra hlt
      push Not at hlt
      have : Real.sqrt (F x) = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_lt hlt)
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) h2m 2
    rwa [Real.sq_sqrt hF_nn] at hsq
  have hF_pos : ∀ x : ℝ, 0 < F x := fun x => lt_of_lt_of_le (by positivity) (hF_ge x)
  let g' : ℝ → ℝ := fun x =>
    (2 * (x * Real.sqrt (m ^ 2 + q1 ^ 2 + q2 ^ 2) - q1 * Real.sqrt (m ^ 2 + x ^ 2 + u ^ 2)) /
      Real.sqrt (m ^ 2 + x ^ 2 + u ^ 2)) / (2 * Real.sqrt (F x))
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have hF' := twoParticleMassSq_slice_hasDerivAt m u q1 q2 x hm
    have h := (Real.hasDerivAt_sqrt (ne_of_gt (hF_pos x))).comp x hF'
    refine h.congr_deriv ?_
    simp only [g']
    ring
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt
  let x0 : ℝ := q1 * Real.sqrt ((m ^ 2 + u ^ 2) / (m ^ 2 + q2 ^ 2))
  have hg'_pos : ∀ x ∈ Set.Ioi x0, 0 < g' x := by
    intro x hx
    have hnum := (twoParticle_deriv_sign m u q1 q2 x hm).1 hx
    have hωx : 0 < Real.sqrt (m ^ 2 + x ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsqrtF : 0 < Real.sqrt (F x) := Real.sqrt_pos.mpr (hF_pos x)
    simp only [g']
    positivity
  have hg'_neg : ∀ x ∈ Set.Iio x0, g' x < 0 := by
    intro x hx
    have hnum := (twoParticle_deriv_sign m u q1 q2 x hm).2 hx
    have hωx : 0 < Real.sqrt (m ^ 2 + x ^ 2 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsqrtF : 0 < Real.sqrt (F x) := Real.sqrt_pos.mpr (hF_pos x)
    simp only [g']
    have h1 : 2 * (x * Real.sqrt (m ^ 2 + q1 ^ 2 + q2 ^ 2) -
        q1 * Real.sqrt (m ^ 2 + x ^ 2 + u ^ 2)) / Real.sqrt (m ^ 2 + x ^ 2 + u ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hωx
    exact div_neg_of_neg_of_pos h1 (by positivity)
  have hg_mono : MonotoneOn g (Set.Ioi x0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi x0) hg_cont.continuousOn
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hg_deriv x).deriv]
    exact le_of_lt (hg'_pos x (interior_subset hx))
  have hg_anti : AntitoneOn g (Set.Iio x0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iio x0) hg_cont.continuousOn
      (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hg_deriv x).deriv]
    exact le_of_lt (hg'_neg x (interior_subset hx))
  let S : Set ℝ := g ⁻¹' t
  have hS_meas : MeasurableSet S := hg_cont.measurable ht_meas
  let Sp : Set ℝ := S ∩ Set.Ioi x0
  let Sm : Set ℝ := S ∩ Set.Iio x0
  have hSp_meas : MeasurableSet Sp := hS_meas.inter measurableSet_Ioi
  have hSm_meas : MeasurableSet Sm := hS_meas.inter measurableSet_Iio
  have hSp_null : MeasureTheory.volume Sp = 0 := by
    have hjac := MeasureTheory.lintegral_deriv_eq_volume_image_of_monotoneOn
      hSp_meas (fun x _ => (hg_deriv x).hasDerivWithinAt) (hg_mono.mono Set.inter_subset_right)
    have himg : MeasureTheory.volume (g '' Sp) = 0 :=
      MeasureTheory.measure_mono_null (fun _ ⟨x, hx, hgx⟩ => hgx ▸ hx.1) ht_null
    rw [himg] at hjac
    have hmeas_g' : Measurable (fun x => ENNReal.ofReal (g' x)) := by
      have hc : Continuous g' := by
        unfold g' F MinkowskiVec.onShell MinkowskiVec.add MinkowskiVec.normSq MinkowskiVec.dot
        have hne1 : ∀ x : ℝ, Real.sqrt (m ^ 2 + x ^ 2 + u ^ 2) ≠ 0 := fun x =>
          ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        have hne2 : ∀ x : ℝ, 2 * Real.sqrt (F x) ≠ 0 := fun x =>
          ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr (hF_pos x)))
        fun_prop (disch := assumption)
      exact ENNReal.continuous_ofReal.measurable.comp hc.measurable
    have hae0 : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ∈ Sp → ENNReal.ofReal (g' x) = 0 :=
      (MeasureTheory.setLIntegral_eq_zero_iff hSp_meas hmeas_g').mp hjac
    rw [MeasureTheory.ae_iff] at hae0
    have hsub : Sp ⊆ {x : ℝ | ¬ (x ∈ Sp → ENNReal.ofReal (g' x) = 0)} := by
      intro x hx h_imp
      have h0 : ENNReal.ofReal (g' x) = 0 := h_imp hx
      rw [ENNReal.ofReal_eq_zero] at h0
      linarith [hg'_pos x hx.2]
    exact MeasureTheory.measure_mono_null hsub hae0
  have hSm_null : MeasureTheory.volume Sm = 0 := by
    have hjac := MeasureTheory.lintegral_deriv_eq_volume_image_of_antitoneOn
      hSm_meas (fun x _ => (hg_deriv x).hasDerivWithinAt) (hg_anti.mono Set.inter_subset_right)
    have himg : MeasureTheory.volume (g '' Sm) = 0 :=
      MeasureTheory.measure_mono_null (fun _ ⟨x, hx, hgx⟩ => hgx ▸ hx.1) ht_null
    rw [himg] at hjac
    have hmeas_ng' : Measurable (fun x => ENNReal.ofReal (-g' x)) := by
      have hc : Continuous (fun x => -g' x) := by
        unfold g' F MinkowskiVec.onShell MinkowskiVec.add MinkowskiVec.normSq MinkowskiVec.dot
        have hne1 : ∀ x : ℝ, Real.sqrt (m ^ 2 + x ^ 2 + u ^ 2) ≠ 0 := fun x =>
          ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        have hne2 : ∀ x : ℝ, 2 * Real.sqrt (F x) ≠ 0 := fun x =>
          ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr (hF_pos x)))
        fun_prop (disch := assumption)
      exact ENNReal.continuous_ofReal.measurable.comp hc.measurable
    have hae0 : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ∈ Sm → ENNReal.ofReal (-g' x) = 0 :=
      (MeasureTheory.setLIntegral_eq_zero_iff hSm_meas hmeas_ng').mp hjac
    rw [MeasureTheory.ae_iff] at hae0
    have hsub : Sm ⊆ {x : ℝ | ¬ (x ∈ Sm → ENNReal.ofReal (-g' x) = 0)} := by
      intro x hx h_imp
      have h0 : ENNReal.ofReal (-g' x) = 0 := h_imp hx
      rw [ENNReal.ofReal_eq_zero] at h0
      linarith [hg'_neg x hx.2]
    exact MeasureTheory.measure_mono_null hsub hae0
  have hS_sub : S ⊆ {x0} ∪ (Sp ∪ Sm) := by
    intro x hx
    rcases lt_trichotomy x x0 with hlt | rfl | hgt
    · exact Or.inr (Or.inr ⟨hx, hlt⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hx, hgt⟩)
  exact MeasureTheory.measure_mono_null hS_sub
    (MeasureTheory.measure_union_null (Real.volume_singleton (a := x0))
      (MeasureTheory.measure_union_null hSp_null hSm_null))

/-- Section 5.4 Proposition 5.4 / Theorem 1.1(e) (two-particle invariant-mass pushforward
absolute continuity): if `μ₂ ≪ volume` on `(ℝ × ℝ) × (ℝ × ℝ)` and `m > 0`, then
`Measure.map (twoParticleInvMass m) μ₂ ≪ volume` on `ℝ` (proved by removing the single critical
point `x_* = q₁ √((m² + u²) / (m² + q₂²))` per slice and applying `JacobianOneDim` + Fubini). -/
theorem sec5_two_particle_mass_pushforward_ac (m : ℝ) (hm : 0 < m)
    (μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)))
    (hac : MeasureTheory.Measure.AbsolutelyContinuous μ₂ MeasureTheory.volume) :
    MeasureTheory.Measure.AbsolutelyContinuous
      (MeasureTheory.Measure.map (twoParticleInvMass m) μ₂) MeasureTheory.volume := by
  have hcont : Continuous (twoParticleInvMass m) := by
    unfold twoParticleInvMass MinkowskiVec.onShell MinkowskiVec.add MinkowskiVec.normSq
      MinkowskiVec.dot
    fun_prop
  have hmeas : Measurable (twoParticleInvMass m) := hcont.measurable
  refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs_meas hs_null => ?_
  rw [MeasureTheory.Measure.map_apply hmeas hs_meas]
  apply hac
  have hpre_meas : MeasurableSet ((twoParticleInvMass m) ⁻¹' s) := hmeas hs_meas
  change (MeasureTheory.volume.prod MeasureTheory.volume) ((twoParticleInvMass m) ⁻¹' s) = 0
  rw [MeasureTheory.Measure.prod_apply_symm hpre_meas]
  have hinner0 : ∀ q : ℝ × ℝ,
      MeasureTheory.volume ((fun p : ℝ × ℝ => (p, q)) ⁻¹' ((twoParticleInvMass m) ⁻¹' s)) = 0 := by
    intro q
    have hq_meas : MeasurableSet ((fun p : ℝ × ℝ => (p, q)) ⁻¹' ((twoParticleInvMass m) ⁻¹' s)) :=
      (measurable_id.prodMk measurable_const) hpre_meas
    change (MeasureTheory.volume.prod MeasureTheory.volume)
      ((fun p : ℝ × ℝ => (p, q)) ⁻¹' ((twoParticleInvMass m) ⁻¹' s)) = 0
    rw [MeasureTheory.Measure.prod_apply_symm hq_meas]
    have hslice : ∀ u : ℝ,
        MeasureTheory.volume
          ((fun x : ℝ => (x, u)) ⁻¹' ((fun p : ℝ × ℝ => (p, q)) ⁻¹' ((twoParticleInvMass m) ⁻¹' s))) = 0 := by
      intro u
      exact twoParticleMass_slice_null m u q.1 q.2 hm s hs_meas hs_null
    simp [hslice]
  simp [hinner0]

/-! ### Section 5.4 & 5.2: Cook `L¹` Cauchy criterion, boost derivative P1330, & Lorentz mass bound -/

private lemma cook_norm_sub_le_arctan {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f f' : ℝ → E) (C : ℝ)
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hbound : ∀ t : ℝ, ‖f' t‖ ≤ C / (1 + t ^ 2))
    {a b : ℝ} (hab : a ≤ b) :
    ‖f b - f a‖ ≤ C * (Real.arctan b - Real.arctan a) := by
  let h : ℝ → ℝ := fun t => ‖f t - f a‖
  let B : ℝ → ℝ := fun t => C * (Real.arctan t - Real.arctan a)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hh_cont : ContinuousOn h (Set.Icc a b) :=
    (hf_cont.sub continuous_const).norm.continuousOn
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (C / (1 + t ^ 2)) t := by
    intro t
    have h1 := (Real.hasDerivAt_arctan t).sub_const (Real.arctan a)
    have h2 := h1.const_mul C
    convert h2 using 1
    ring
  have hB_cont : ContinuousOn B (Set.Icc a b) :=
    (continuous_iff_continuousAt.mpr fun t => (hB_deriv t).continuousAt).continuousOn
  have hlim : ∀ x ∈ Set.Ico a b,
      ∀ r : ℝ, C / (1 + x ^ 2) < r →
        ∃ᶠ y in nhdsWithin x (Set.Ioi x), slope h x y < r := by
    intro x _ r hr
    have hsub_t : Filter.Tendsto (fun y : ℝ => y - x) (nhdsWithin x (Set.Ioi x))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Filter.Tendsto (fun y : ℝ => y - x) (nhds x) (nhds (x - x)) :=
          (continuous_id.sub continuous_const).continuousAt.tendsto
        rw [sub_self] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun y hy => sub_pos.mpr hy
    have hsl : Filter.Tendsto (fun y : ℝ => (y - x)⁻¹ • (f y - f x)) (nhdsWithin x (Set.Ioi x))
        (nhds (f' x)) := by
      have h1 := (hderiv x).tendsto_slope_zero_right.comp hsub_t
      simpa [Function.comp_def, sub_add_cancel] using h1
    have hnorm_t : Filter.Tendsto (fun y : ℝ => ‖(y - x)⁻¹ • (f y - f x)‖)
        (nhdsWithin x (Set.Ioi x)) (nhds ‖f' x‖) := hsl.norm
    have hlt : ‖f' x‖ < r := lt_of_le_of_lt (hbound x) hr
    have hev : ∀ᶠ y in nhdsWithin x (Set.Ioi x), ‖(y - x)⁻¹ • (f y - f x)‖ < r :=
      hnorm_t.eventually (Iio_mem_nhds hlt)
    have hev_gt : ∀ᶠ y in nhdsWithin x (Set.Ioi x), x < y := self_mem_nhdsWithin
    refine (hev.and hev_gt).frequently.mono fun y ⟨hy1, hy2⟩ => ?_
    have hpos : 0 < y - x := sub_pos.mpr hy2
    have htri : h y - h x ≤ ‖f y - f x‖ := by
      have := norm_sub_norm_le (f y - f a) (f x - f a)
      simpa [h, sub_sub_sub_cancel_right] using this
    have hdiv : slope h x y ≤ ‖(y - x)⁻¹ • (f y - f x)‖ := by
      rw [slope_def_field, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right htri (le_of_lt hpos)
    linarith
  have hle := image_le_of_liminf_slope_right_le_deriv_boundary hh_cont
    (by simp [h, B]) hB_cont (fun x _ => (hB_deriv x).hasDerivWithinAt) hlim
    (Set.right_mem_Icc.mpr hab)
  exact hle

/-- Section 5.4 & 5.2 (Cook `L¹` derivative Cauchy criterion at both ends of time, boost-phase
derivative identity P1330, and forward-cone Lorentz mass-gap lower bound). -/
theorem sec5_cook_cauchy_and_boost_deriv :
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
       (f f' : ℝ → E) (C : ℝ), 0 ≤ C →
       (∀ t : ℝ, HasDerivAt f (f' t) t) →
       (∀ t : ℝ, ‖f' t‖ ≤ C / (1 + t ^ 2)) →
       Cauchy (Filter.map f Filter.atBot) ∧ Cauchy (Filter.map f Filter.atTop)) ∧
    (∀ (lam : ℝ) (L_inv : MinkowskiVec → MinkowskiVec) (k v : MinkowskiVec),
      (∀ a b : MinkowskiVec, ∀ s : ℝ, L_inv (a.add (b.smul s)) = (L_inv a).add ((L_inv b).smul s)) →
      (∀ a b : MinkowskiVec, (L_inv a).dot (L_inv b) = a.dot b) →
      0 < (L_inv k).e → (L_inv k).normSq = lam ^ 2 →
      HasDerivAt (fun s : ℝ => (L_inv (k.add (v.smul s))).e -
        Real.sqrt (lam ^ 2 + (L_inv (k.add (v.smul s))).spatialNormSq))
        (k.dot v / (L_inv k).e) 0) ∧
    (∀ (m : ℝ) (k : MinkowskiVec), 0 < m → 0 < k.e → 0 ≤ k.normSq → k.normSq < m ^ 2 →
      ∃ c s : ℝ, c ^ 2 - s ^ 2 = 1 ∧ 0 < c ∧
        c * k.e - s * Real.sqrt k.spatialNormSq < m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ _ f f' C hC hderiv hbound
    have hdist : ∀ a b : ℝ, dist (f a) (f b) ≤ C * |Real.arctan a - Real.arctan b| := by
      intro a b
      rw [dist_eq_norm]
      rcases le_total a b with hab | hba
      · rw [norm_sub_rev]
        have h1 := cook_norm_sub_le_arctan f f' C hderiv hbound hab
        have hmono : Real.arctan a ≤ Real.arctan b := Real.arctan_mono hab
        rw [abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub]
        exact h1
      · have h1 := cook_norm_sub_le_arctan f f' C hderiv hbound hba
        have hmono : Real.arctan b ≤ Real.arctan a := Real.arctan_mono hba
        rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
        exact h1
    constructor
    · rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
      have hc : Cauchy (Filter.map Real.arctan Filter.atBot) :=
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).cauchy_map
      have hε' : 0 < ε / (C + 1) := div_pos hε (by linarith)
      obtain ⟨s, hs, hdiam⟩ := (Metric.cauchy_iff.mp hc).2 (ε / (C + 1)) hε'
      rw [Filter.mem_map] at hs
      refine ⟨f '' (Real.arctan ⁻¹' s), Filter.image_mem_map hs, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have h1 : dist (Real.arctan a) (Real.arctan b) < ε / (C + 1) :=
        hdiam (Real.arctan a) ha (Real.arctan b) hb
      rw [Real.dist_eq] at h1
      calc
        dist (f a) (f b) ≤ C * |Real.arctan a - Real.arctan b| := hdist a b
        _ ≤ (C + 1) * |Real.arctan a - Real.arctan b| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left h1 (by linarith)
        _ = ε := by field_simp [show C + 1 ≠ 0 by linarith]
    · rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
      have hc : Cauchy (Filter.map Real.arctan Filter.atTop) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).cauchy_map
      have hε' : 0 < ε / (C + 1) := div_pos hε (by linarith)
      obtain ⟨s, hs, hdiam⟩ := (Metric.cauchy_iff.mp hc).2 (ε / (C + 1)) hε'
      rw [Filter.mem_map] at hs
      refine ⟨f '' (Real.arctan ⁻¹' s), Filter.image_mem_map hs, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have h1 : dist (Real.arctan a) (Real.arctan b) < ε / (C + 1) :=
        hdiam (Real.arctan a) ha (Real.arctan b) hb
      rw [Real.dist_eq] at h1
      calc
        dist (f a) (f b) ≤ C * |Real.arctan a - Real.arctan b| := hdist a b
        _ ≤ (C + 1) * |Real.arctan a - Real.arctan b| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left h1 (by linarith)
        _ = ε := by field_simp [show C + 1 ≠ 0 by linarith]
  · intro lam L_inv k v hLlin hLdot hqe hqnorm
    set q : MinkowskiVec := L_inv k with hq_def
    set w : MinkowskiVec := L_inv v with hw_def
    have hfun_eq : (fun s : ℝ => (L_inv (k.add (v.smul s))).e -
        Real.sqrt (lam ^ 2 + (L_inv (k.add (v.smul s))).spatialNormSq)) =
        (fun s : ℝ => (q.e + s * w.e) -
          Real.sqrt (lam ^ 2 + (q.p1 + s * w.p1) ^ 2 + (q.p2 + s * w.p2) ^ 2)) := by
      ext s
      rw [hLlin k v s, ← hq_def, ← hw_def]
      unfold MinkowskiVec.add MinkowskiVec.smul MinkowskiVec.spatialNormSq
      dsimp only
      ring_nf
    rw [hfun_eq, ← hLdot k v, ← hq_def, ← hw_def]
    have hrad_eq : lam ^ 2 + (q.p1 + 0 * w.p1) ^ 2 + (q.p2 + 0 * w.p2) ^ 2 = q.e ^ 2 := by
      unfold MinkowskiVec.normSq MinkowskiVec.dot at hqnorm
      linarith
    have hrad_pos : 0 < lam ^ 2 + (q.p1 + 0 * w.p1) ^ 2 + (q.p2 + 0 * w.p2) ^ 2 := by
      rw [hrad_eq]; positivity
    have hsqrt_eq : Real.sqrt (lam ^ 2 + (q.p1 + 0 * w.p1) ^ 2 + (q.p2 + 0 * w.p2) ^ 2) = q.e := by
      rw [hrad_eq, Real.sqrt_sq (le_of_lt hqe)]
    have hlin : HasDerivAt (fun s : ℝ => q.e + s * w.e) w.e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.e).const_add q.e
    have hp1 : HasDerivAt (fun s : ℝ => (q.p1 + s * w.p1) ^ 2) (2 * q.p1 * w.p1) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => q.p1 + s * w.p1) w.p1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.p1).const_add q.p1
      have h2 := (hasDerivAt_pow 2 (q.p1 + 0 * w.p1)).comp 0 h1
      refine h2.congr_deriv ?_
      norm_num
    have hp2 : HasDerivAt (fun s : ℝ => (q.p2 + s * w.p2) ^ 2) (2 * q.p2 * w.p2) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => q.p2 + s * w.p2) w.p2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.p2).const_add q.p2
      have h2 := (hasDerivAt_pow 2 (q.p2 + 0 * w.p2)).comp 0 h1
      refine h2.congr_deriv ?_
      norm_num
    have hrad : HasDerivAt
        (fun s : ℝ => lam ^ 2 + (q.p1 + s * w.p1) ^ 2 + (q.p2 + s * w.p2) ^ 2)
        (2 * q.p1 * w.p1 + 2 * q.p2 * w.p2) 0 :=
      (hp1.const_add (lam ^ 2)).add hp2
    have hsqrt : HasDerivAt
        (fun s : ℝ => Real.sqrt (lam ^ 2 + (q.p1 + s * w.p1) ^ 2 + (q.p2 + s * w.p2) ^ 2))
        ((q.p1 * w.p1 + q.p2 * w.p2) / q.e) 0 := by
      have h := (Real.hasDerivAt_sqrt (ne_of_gt hrad_pos)).comp 0 hrad
      rw [hsqrt_eq] at h
      refine h.congr_deriv ?_
      have hne : q.e ≠ 0 := ne_of_gt hqe
      field_simp [hne]
    have hsub := hlin.sub hsqrt
    convert hsub using 1
    unfold MinkowskiVec.dot
    have hne : q.e ≠ 0 := ne_of_gt hqe
    field_simp [hne]
    ring
  · intro m k hm hke hkn_nn hkn_lt
    set p : ℝ := Real.sqrt k.spatialNormSq with hp_def
    have hsp_nn : 0 ≤ k.spatialNormSq := by unfold MinkowskiVec.spatialNormSq; positivity
    have hp_sq : p ^ 2 = k.p1 ^ 2 + k.p2 ^ 2 := by rw [hp_def, Real.sq_sqrt hsp_nn]; rfl
    have hkn_eq : k.normSq = k.e ^ 2 - p ^ 2 := by
      unfold MinkowskiVec.normSq MinkowskiVec.dot; linarith [hp_sq]
    rcases eq_or_lt_of_le hkn_nn with hzero | hpos
    · have hp_eq : p = k.e := by
        have hp_nn : 0 ≤ p := Real.sqrt_nonneg _
        nlinarith
      set t : ℝ := k.e / m + 1 with ht_def
      have ht_pos : 0 < t := by positivity
      refine ⟨(t + t⁻¹) / 2, (t - t⁻¹) / 2, ?_, by positivity, ?_⟩
      · field_simp [ne_of_gt ht_pos]; ring
      · rw [hp_eq]
        have hcs : ((t + t⁻¹) / 2) * k.e - ((t - t⁻¹) / 2) * k.e = k.e / t := by
          field_simp [ne_of_gt ht_pos]; ring
        rw [hcs, div_lt_iff₀ ht_pos]
        have h1 : k.e < m * (k.e / m + 1) := by
          have : m * (k.e / m + 1) = k.e + m := by field_simp [ne_of_gt hm]
          linarith
        exact h1
    · set μ : ℝ := Real.sqrt k.normSq with hμ_def
      have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hpos
      have hμ_sq : μ ^ 2 = k.normSq := Real.sq_sqrt (le_of_lt hpos)
      have hμ_lt : μ < m := by
        have h1 : Real.sqrt k.normSq < Real.sqrt (m ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hpos) hkn_lt
        rwa [Real.sqrt_sq (le_of_lt hm)] at h1
      refine ⟨k.e / μ, p / μ, ?_, div_pos hke hμ_pos, ?_⟩
      · have hne : μ ≠ 0 := ne_of_gt hμ_pos
        field_simp [hne]
        linarith [hμ_sq, hkn_eq]
      · have hne : μ ≠ 0 := ne_of_gt hμ_pos
        have heq : k.e / μ * k.e - p / μ * p = μ := by
          field_simp [hne]
          linarith [hμ_sq, hkn_eq]
        rw [heq]
        exact hμ_lt

end IsingStableParticles.Proofs
