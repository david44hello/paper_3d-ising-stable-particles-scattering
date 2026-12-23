-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.Wave2Defs
public import IsingStableParticles.Proofs.SpectralApplication

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators Matrix ComplexOrder

/-! ### True Singular-Value Trace Norm, Eq. (5.2), & Ky Fan Rank Bound -/

private lemma mulVec_inner_eq_dot {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (x y : EuclideanSpace ℂ (Fin N)) :
    @inner ℂ _ _ x (WithLp.toLp 2 (X *ᵥ y.ofLp)) =
      ∑ p : Fin N, ∑ q : Fin N, star (x p) * y q * X p q := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (X *ᵥ y.ofLp) p * (starRingEnd ℂ) (x p) = _
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => by simp; ring

private lemma matrix_trace_eq_sum_onb {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    Matrix.trace M = ∑ i : Fin N, @inner ℂ _ _ (b i) (WithLp.toLp 2 (M *ᵥ (b i).ofLp)) := by
  simp_rw [mulVec_inner_eq_dot]
  rw [Finset.sum_comm]
  have hswap : (∑ p : Fin N, ∑ i : Fin N, ∑ q : Fin N, star ((b i) p) * (b i) q * M p q) =
      ∑ p : Fin N, ∑ q : Fin N, (∑ i : Fin N, star ((b i) p) * (b i) q) * M p q := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
  rw [hswap]
  have hcomp : ∀ p q : Fin N,
      (∑ i : Fin N, star ((b i) p) * (b i) q) = if p = q then 1 else 0 := by
    intro p q
    let ep : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single p 1
    let eq_ : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single q 1
    have hpar := b.repr.inner_map_map eq_ ep
    rw [PiLp.inner_apply] at hpar
    have hinner_s : ∀ (r : Fin N) (u : EuclideanSpace ℂ (Fin N)),
        @inner ℂ _ _ (EuclideanSpace.single r (1 : ℂ)) u = u r := by
      intro r u; simp [EuclideanSpace.inner_single_left]
    have hinner_sr : ∀ (r : Fin N) (u : EuclideanSpace ℂ (Fin N)),
        @inner ℂ _ _ u (EuclideanSpace.single r (1 : ℂ)) = star (u r) := by
      intro r u; rw [← inner_conj_symm, hinner_s]; rfl
    have hsum_eq : (∑ i : Fin N, @inner ℂ ℂ _ (b.repr eq_ i) (b.repr ep i)) =
        ∑ i : Fin N, star ((b i) p) * (b i) q := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [b.repr_apply_apply, b.repr_apply_apply, RCLike.inner_apply, hinner_sr, hinner_sr]
      simp [mul_comm]
    rw [hsum_eq] at hpar
    rw [hpar, hinner_s]
    change (EuclideanSpace.single p (1 : ℂ)) q = _
    simp [EuclideanSpace.single, eq_comm]
  simp_rw [hcomp]
  simp [Matrix.trace, Matrix.diag]

private lemma bessel_parseval_ortho_le {PhysSpace : Type}
    [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
    {N : ℕ} (w : Fin N → EuclideanSpace ℂ (Fin N))
    (hw_ortho : ∀ i j : Fin N, i ≠ j → @inner ℂ _ _ (w i) (w j) = 0)
    (hw_norm_le : ∀ i : Fin N, ‖w i‖ ≤ 1)
    (x : Fin N → PhysSpace) :
    (∑ i : Fin N, ‖∑ p : Fin N, (w i) p • x p‖ ^ 2) ≤ ∑ p : Fin N, ‖x p‖ ^ 2 := by
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => w i ≠ 0)
  have hzero_drop : (∑ i : Fin N, ‖∑ p : Fin N, (w i) p • x p‖ ^ 2) =
      ∑ i ∈ S, ‖∑ p : Fin N, (w i) p • x p‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    have hw0 : w i = 0 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    simp [hw0]
  rw [hzero_drop]
  -- Normalize nonzero vectors w i (i ∈ S) to unit vectors u_i; then ‖X (w i)‖ ≤ ‖X (u i)‖
  let u : {i : Fin N // i ∈ S} → EuclideanSpace ℂ (Fin N) :=
    fun i => ((‖w i.1‖ : ℂ)⁻¹) • w i.1
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi_ne : w i.1 ≠ 0 := (Finset.mem_filter.mp i.2).2
    have hj_ne : w j.1 ≠ 0 := (Finset.mem_filter.mp j.2).2
    have hi_pos : (0 : ℝ) < ‖w i.1‖ := norm_pos_iff.mpr hi_ne
    simp only [u, inner_smul_left, inner_smul_right]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hself : @inner ℂ _ _ (w i.1) (w i.1) = ((‖w i.1‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [hself]
      have hne : (‖w i.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hi_pos)
      simp only [map_inv₀, Complex.conj_ofReal, Complex.ofReal_pow]
      field_simp [hne]
    · have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      simp [hij, hw_ortho i.1 j.1 hij']
  -- Compare ∑_{i ∈ S} ‖X (w i)‖^2 ≤ ∑_{i : S} ‖X (u i)‖^2
  have hle_u : (∑ i ∈ S, ‖∑ p : Fin N, (w i) p • x p‖ ^ 2) ≤
      ∑ i : {i : Fin N // i ∈ S}, ‖∑ p : Fin N, (u i) p • x p‖ ^ 2 := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi_ne : w i.1 ≠ 0 := (Finset.mem_filter.mp i.2).2
    have hi_pos : (0 : ℝ) < ‖w i.1‖ := norm_pos_iff.mpr hi_ne
    have hsmul : (∑ p : Fin N, (w i.1) p • x p) =
        ((‖w i.1‖ : ℂ)) • (∑ p : Fin N, (u i) p • x p) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [u, PiLp.smul_apply, smul_eq_mul, smul_smul]
      have hne : (‖w i.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hi_pos)
      rw [mul_inv_cancel_left₀ hne]
    rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hi_pos), mul_pow]
    have hsq_le : ‖w i.1‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hw_norm_le i.1) 2
      simpa using this
    nlinarith [sq_nonneg ‖∑ p : Fin N, (u i) p • x p‖]
  -- Complete orthonormal family u to an ONB of ℂ^N via Submodule.span ℂ (range u) and its orthogonal complement
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := Submodule.span ℂ (Set.range u)
  let bU : OrthonormalBasis {i : Fin N // i ∈ S} ℂ U :=
    OrthonormalBasis.mkOfOrthogonalEqBot
      (v := fun i => ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩)
      (by
        rw [orthonormal_iff_ite]
        intro i j
        exact orthonormal_iff_ite.mp hu_orth i j)
      (by
        rw [Submodule.eq_bot_iff]
        intro z hz
        have hmem := z.2
        have h1 : ∀ y ∈ U, @inner ℂ _ _ y (z : EuclideanSpace ℂ (Fin N)) = 0 := by
          intro y hy
          have hsub : y ∈ Submodule.span ℂ (Set.range (fun i => (u i : EuclideanSpace ℂ (Fin N)))) := hy
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
          · rintro _ ⟨i, rfl⟩
            have hi := hz (⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩) (Submodule.subset_span ⟨i, rfl⟩)
            exact hi
          · simp
          · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
          · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
        have h0 := h1 z.1 z.2
        have hz0 : (z : EuclideanSpace ℂ (Fin N)) = 0 := inner_self_eq_zero.mp h0
        exact Subtype.ext hz0)
  let dK := Module.finrank ℂ Uᗮ
  let bK : OrthonormalBasis (Fin dK) ℂ Uᗮ := stdOrthonormalBasis ℂ Uᗮ
  -- Parseval completeness on U ⊕ Uᗮ
  have hcomp : ∀ p q : Fin N,
      (∑ i : {i : Fin N // i ∈ S}, star ((u i) p) * (u i) q) +
      (∑ j : Fin dK, star ((bK j : EuclideanSpace ℂ (Fin N)) p) *
        (bK j : EuclideanSpace ℂ (Fin N)) q) =
      if p = q then 1 else 0 := by
    intro p q
    let ep : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single p 1
    let eq_ : EuclideanSpace ℂ (Fin N) := EuclideanSpace.single q 1
    have hinner_s : ∀ (r : Fin N) (v : EuclideanSpace ℂ (Fin N)),
        @inner ℂ _ _ (EuclideanSpace.single r (1 : ℂ)) v = v r := by
      intro r v; simp [EuclideanSpace.inner_single_left]
    have hinner_sr : ∀ (r : Fin N) (v : EuclideanSpace ℂ (Fin N)),
        @inner ℂ _ _ v (EuclideanSpace.single r (1 : ℂ)) = star (v r) := by
      intro r v; rw [← inner_conj_symm, hinner_s]; rfl
    have hWx : (U.orthogonalProjectionOnto eq_ : EuclideanSpace ℂ (Fin N)) +
        (Uᗮ.orthogonalProjectionOnto eq_ : EuclideanSpace ℂ (Fin N)) = eq_ := by simp
    have hWy : (U.orthogonalProjectionOnto ep : EuclideanSpace ℂ (Fin N)) +
        (Uᗮ.orthogonalProjectionOnto ep : EuclideanSpace ℂ (Fin N)) = ep := by simp
    have hU_eq : (∑ i : {i : Fin N // i ∈ S}, star ((u i) p) * (u i) q) =
        @inner ℂ _ _ (U.orthogonalProjectionOnto eq_ : EuclideanSpace ℂ (Fin N))
          (U.orthogonalProjectionOnto ep : EuclideanSpace ℂ (Fin N)) := by
      change _ = @inner ℂ U _ (U.orthogonalProjectionOnto eq_) (U.orthogonalProjectionOnto ep)
      rw [← bU.repr.inner_map_map, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [bU.repr_apply_apply, bU.repr_apply_apply,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bU i) eq_,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bU i) ep,
        RCLike.inner_apply]
      have hbi : (bU i : EuclideanSpace ℂ (Fin N)) = u i := by
        simp [bU]
      rw [hbi, hinner_sr, hinner_sr]
      simp [mul_comm]
    have hK_eq : (∑ j : Fin dK, star ((bK j : EuclideanSpace ℂ (Fin N)) p) *
          (bK j : EuclideanSpace ℂ (Fin N)) q) =
        @inner ℂ _ _ (Uᗮ.orthogonalProjectionOnto eq_ : EuclideanSpace ℂ (Fin N))
          (Uᗮ.orthogonalProjectionOnto ep : EuclideanSpace ℂ (Fin N)) := by
      change _ = @inner ℂ Uᗮ _ (Uᗮ.orthogonalProjectionOnto eq_) (Uᗮ.orthogonalProjectionOnto ep)
      rw [← bK.repr.inner_map_map, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [bK.repr_apply_apply, bK.repr_apply_apply,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bK j) eq_,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bK j) ep,
        RCLike.inner_apply, hinner_sr, hinner_sr]
      simp [mul_comm]
    rw [hU_eq, hK_eq]
    have htot : @inner ℂ _ _ (U.orthogonalProjectionOnto eq_ : EuclideanSpace ℂ (Fin N))
        (U.orthogonalProjectionOnto ep : EuclideanSpace ℂ (Fin N)) +
      @inner ℂ _ _ (Uᗮ.orthogonalProjectionOnto eq_ : EuclideanSpace ℂ (Fin N))
        (Uᗮ.orthogonalProjectionOnto ep : EuclideanSpace ℂ (Fin N)) = @inner ℂ _ _ eq_ ep := by
      conv_rhs => rw [← hWx, ← hWy]
      rw [inner_add_left, inner_add_right, inner_add_right]
      have h1 : @inner ℂ _ _ (U.orthogonalProjectionOnto eq_ : EuclideanSpace ℂ (Fin N))
          (Uᗮ.orthogonalProjectionOnto ep : EuclideanSpace ℂ (Fin N)) = 0 :=
        (Uᗮ.orthogonalProjectionOnto ep).2 _ (U.orthogonalProjectionOnto eq_).2
      have h2 : @inner ℂ _ _ (Uᗮ.orthogonalProjectionOnto eq_ : EuclideanSpace ℂ (Fin N))
          (U.orthogonalProjectionOnto ep : EuclideanSpace ℂ (Fin N)) = 0 := by
        rw [← inner_conj_symm, (Uᗮ.orthogonalProjectionOnto eq_).2 _ (U.orthogonalProjectionOnto ep).2]
        simp
      rw [h1, h2]; ring
    rw [htot, hinner_s]
    change (EuclideanSpace.single p (1 : ℂ)) q = _
    simp [EuclideanSpace.single, eq_comm]
  -- Now Parseval sum over u and bK equals ∑_p ‖x p‖^2
  have hfull : (∑ i : {i : Fin N // i ∈ S}, ‖∑ p : Fin N, (u i) p • x p‖ ^ 2) +
      (∑ j : Fin dK, ‖∑ p : Fin N, (bK j : EuclideanSpace ℂ (Fin N)) p • x p‖ ^ 2) =
      ∑ p : Fin N, ‖x p‖ ^ 2 := by
    have hsq : ∀ v : EuclideanSpace ℂ (Fin N), ((‖∑ p : Fin N, v p • x p‖ ^ 2 : ℝ) : ℂ) =
        ∑ p : Fin N, ∑ q : Fin N, star (v p) * v q * @inner ℂ PhysSpace _ (x p) (x q) := by
      intro v
      have h1 : ((‖∑ p : Fin N, v p • x p‖ ^ 2 : ℝ) : ℂ) =
          @inner ℂ PhysSpace _ (∑ p : Fin N, v p • x p) (∑ p : Fin N, v p • x p) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [h1, sum_inner]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [inner_smul_left, inner_smul_right]
      simp only [Complex.star_def]; ring
    have hc : (∑ i : {i : Fin N // i ∈ S}, ((‖∑ p : Fin N, (u i) p • x p‖ ^ 2 : ℝ) : ℂ)) +
        (∑ j : Fin dK, ((‖∑ p : Fin N, (bK j : EuclideanSpace ℂ (Fin N)) p • x p‖ ^ 2 : ℝ) : ℂ)) =
        ∑ p : Fin N, ((‖x p‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hsq]
      have hsw1 : (∑ i : {i : Fin N // i ∈ S}, ∑ p : Fin N, ∑ q : Fin N,
            star ((u i) p) * (u i) q * @inner ℂ PhysSpace _ (x p) (x q)) =
          ∑ p : Fin N, ∑ q : Fin N, ∑ i : {i : Fin N // i ∈ S},
            star ((u i) p) * (u i) q * @inner ℂ PhysSpace _ (x p) (x q) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      have hsw2 : (∑ j : Fin dK, ∑ p : Fin N, ∑ q : Fin N,
            star ((bK j : EuclideanSpace ℂ (Fin N)) p) * (bK j : EuclideanSpace ℂ (Fin N)) q *
            @inner ℂ PhysSpace _ (x p) (x q)) =
          ∑ p : Fin N, ∑ q : Fin N, ∑ j : Fin dK,
            star ((bK j : EuclideanSpace ℂ (Fin N)) p) * (bK j : EuclideanSpace ℂ (Fin N)) q *
            @inner ℂ PhysSpace _ (x p) (x q) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      rw [hsw1, hsw2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      have hinner : (∑ q : Fin N,
          ((∑ i : {i : Fin N // i ∈ S}, star ((u i) p) * (u i) q * @inner ℂ PhysSpace _ (x p) (x q)) +
           (∑ j : Fin dK, star ((bK j : EuclideanSpace ℂ (Fin N)) p) *
              (bK j : EuclideanSpace ℂ (Fin N)) q * @inner ℂ PhysSpace _ (x p) (x q)))) =
          ∑ q : Fin N, (if p = q then (1 : ℂ) else 0) * @inner ℂ PhysSpace _ (x p) (x q) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, hcomp p q]
      rw [hinner]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        inner_self_eq_norm_sq_to_K]
      norm_cast
    have hre := congrArg Complex.re hc
    rw [Complex.add_re, Complex.re_sum, Complex.re_sum, Complex.re_sum] at hre
    simpa only [Complex.ofReal_re] using hre
  have hK_nn : 0 ≤ ∑ j : Fin dK, ‖∑ p : Fin N, (bK j : EuclideanSpace ℂ (Fin N)) p • x p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Section 5.2 Eq. (5.2) & Ky Fan Trace-Norm Contraction Bound (general singular-value trace norm):
1. For any Hilbert space `PhysSpace`, contraction `T_H`, orthonormal columns `v : Fin N → PhysSpace`,
 and `ε`-approximations `aVec` (`‖aVec p - v p‖ ≤ ε`), the Gram-difference matrix
 `X_{p, q} = ⟨aVec p, T_H (aVec q)⟩ - ⟨v p, T_H (v q)⟩` satisfies
 `‖X‖₁ = ∑_i √(λ_i(Xᴴ X)) ≤ (2 + ε) * ε * N`.
2. For any `N × N` contraction `Q` (`∀ u, ‖Qᴴ *ᵥ u‖ ≤ ‖u‖`) and any `Y : Matrix (Fin N) (Fin N) ℂ`,
 `|(Matrix.trace (Q * Y)).re| ≤ matrixTraceNorm Y` (yielding Ky Fan's rank inequality
 `Tr(A_R^* L A_R) ≤ rank L + ‖G_R - I‖₁` when applied to `Q = proj(ran((L A_R)^*))`). -/
theorem sec5_trace_norm_comparison_5_2 :
    (∀ {PhysSpace : Type} [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
       {N : ℕ} (ε : ℝ), 0 ≤ ε →
       ∀ (v aVec : Fin N → PhysSpace) (T_H : PhysSpace →L[ℂ] PhysSpace),
       (∀ p q : Fin N, @inner ℂ PhysSpace _ (v p) (v q) = if p = q then 1 else 0) →
       (∀ x : PhysSpace, ‖T_H x‖ ≤ ‖x‖) →
       (∀ p : Fin N, ‖aVec p - v p‖ ≤ ε) →
       matrixTraceNorm (Matrix.of fun p q : Fin N =>
         @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q)) -
         @inner ℂ PhysSpace _ (v p) (T_H (v q))) ≤ (2 + ε) * ε * (N : ℝ)) ∧
    (∀ {N : ℕ} (Q Y : Matrix (Fin N) (Fin N) ℂ),
       (∀ u : EuclideanSpace ℂ (Fin N), ‖WithLp.toLp 2 (Qᴴ *ᵥ u.ofLp)‖ ≤ ‖u‖) →
       |(Matrix.trace (Q * Y)).re| ≤ matrixTraceNorm Y) := by
  have hinner_XHX : ∀ {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (x y : EuclideanSpace ℂ (Fin N)),
      @inner ℂ _ _ (WithLp.toLp 2 (X *ᵥ x.ofLp)) (WithLp.toLp 2 (X *ᵥ y.ofLp)) =
        @inner ℂ _ _ x (WithLp.toLp 2 ((Xᴴ * X) *ᵥ y.ofLp)) := by
    intro N X x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ r : Fin N, (X *ᵥ y.ofLp) r * (starRingEnd ℂ) ((X *ᵥ x.ofLp) r) =
      ∑ p : Fin N, ((Xᴴ * X) *ᵥ y.ofLp) p * (starRingEnd ℂ) (x.ofLp p)
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ r : Fin N, ∑ p : Fin N, ∑ q : Fin N, X r q * y.ofLp q * ((starRingEnd ℂ) (X r p) * (starRingEnd ℂ) (x.ofLp p)))
          = ∑ p : Fin N, ∑ r : Fin N, ∑ q : Fin N, X r q * y.ofLp q * ((starRingEnd ℂ) (X r p) * (starRingEnd ℂ) (x.ofLp p)) :=
            Finset.sum_comm
      _ = ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, X r q * y.ofLp q * ((starRingEnd ℂ) (X r p) * (starRingEnd ℂ) (x.ofLp p)) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
            (starRingEnd ℂ) (X r p) * X r q * y.ofLp q * (starRingEnd ℂ) (x.ofLp p) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
              Finset.sum_congr rfl fun r _ => by ring
  constructor
  · intro PhysSpace _ _ N ε hε v aVec T_H hv_orth hT_contr ha_approx
    let X : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p q =>
      @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q)) - @inner ℂ PhysSpace _ (v p) (T_H (v q))
    let hH := Matrix.isHermitian_conjTranspose_mul_self X
    let u : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) := hH.eigenvectorBasis
    let σ : Fin N → ℝ := fun i => Real.sqrt (hH.eigenvalues i)
    have hlam_nn : ∀ i : Fin N, 0 ≤ hH.eigenvalues i :=
      fun i => Matrix.PosSemidef.eigenvalues_nonneg (Matrix.posSemidef_conjTranspose_mul_self X) i
    have hσ_nn : ∀ i : Fin N, 0 ≤ σ i := fun i => Real.sqrt_nonneg _
    have hXu_inner : ∀ i j : Fin N,
        @inner ℂ _ _ (WithLp.toLp 2 (X *ᵥ (u i).ofLp)) (WithLp.toLp 2 (X *ᵥ (u j).ofLp)) =
          if i = j then ((hH.eigenvalues i : ℝ) : ℂ) else 0 := by
      intro i j
      rw [hinner_XHX X (u i) (u j)]
      have heig : WithLp.toLp 2 ((Xᴴ * X) *ᵥ (u j).ofLp) =
          ((hH.eigenvalues j : ℝ) : ℂ) • (u j) := by
        ext k
        exact congrFun (hH.mulVec_eigenvectorBasis j) k
      rw [heig, inner_smul_right, orthonormal_iff_ite.mp u.orthonormal i j]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hXu_norm : ∀ i : Fin N, ‖WithLp.toLp 2 (X *ᵥ (u i).ofLp)‖ = σ i := by
      intro i
      have hsq : ((‖WithLp.toLp 2 (X *ᵥ (u i).ofLp)‖ ^ 2 : ℝ) : ℂ) = ((hH.eigenvalues i : ℝ) : ℂ) := by
        have h1 : ((‖WithLp.toLp 2 (X *ᵥ (u i).ofLp)‖ ^ 2 : ℝ) : ℂ) =
            @inner ℂ _ _ (WithLp.toLp 2 (X *ᵥ (u i).ofLp)) (WithLp.toLp 2 (X *ᵥ (u i).ofLp)) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
        rw [h1, hXu_inner i i]; simp
      have hre : ‖WithLp.toLp 2 (X *ᵥ (u i).ofLp)‖ ^ 2 = hH.eigenvalues i := by
        simpa only [Complex.ofReal_re] using congrArg Complex.re hsq
      have hσ_sq : (σ i) ^ 2 = hH.eigenvalues i := Real.sq_sqrt (hlam_nn i)
      nlinarith [norm_nonneg (WithLp.toLp 2 (X *ᵥ (u i).ofLp)), hσ_nn i]
    let w : Fin N → EuclideanSpace ℂ (Fin N) := fun i =>
      if σ i = 0 then 0 else ((σ i : ℂ)⁻¹) • WithLp.toLp 2 (X *ᵥ (u i).ofLp)
    have hw_ortho : ∀ i j : Fin N, i ≠ j → @inner ℂ _ _ (w i) (w j) = 0 := by
      intro i j hij
      simp only [w]
      split_ifs <;> simp [inner_smul_left, inner_smul_right, hXu_inner i j, hij]
    have hw_norm_le : ∀ i : Fin N, ‖w i‖ ≤ 1 := by
      intro i
      simp only [w]
      split_ifs with h0
      · simp
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hσ_nn i), hXu_norm i,
          inv_mul_cancel₀ h0]
    have hσ_eq_inner : ∀ i : Fin N, σ i = (@inner ℂ _ _ (w i) (WithLp.toLp 2 (X *ᵥ (u i).ofLp))).re := by
      intro i
      simp only [w]
      split_ifs with h0
      · simp [h0]
      · rw [inner_smul_left, hXu_inner i i]
        simp only [↓reduceIte, map_inv₀, Complex.conj_ofReal]
        have hσ_sq : (σ i) ^ 2 = hH.eigenvalues i := Real.sq_sqrt (hlam_nn i)
        have hc : ((σ i : ℂ)⁻¹) * ((hH.eigenvalues i : ℝ) : ℂ) = (σ i : ℂ) := by
          rw [← hσ_sq, Complex.ofReal_pow]
          have hne : (σ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
          field_simp [hne]
        rw [hc, Complex.ofReal_re]
    let A_lin : EuclideanSpace ℂ (Fin N) → PhysSpace := fun y => ∑ p : Fin N, y p • aVec p
    let V_lin : EuclideanSpace ℂ (Fin N) → PhysSpace := fun y => ∑ p : Fin N, y p • v p
    let D_lin : EuclideanSpace ℂ (Fin N) → PhysSpace := fun y => ∑ p : Fin N, y p • (aVec p - v p)
    have hAD_eq : ∀ y, A_lin y - V_lin y = D_lin y := fun y => by
      simp only [A_lin, V_lin, D_lin, ← Finset.sum_sub_distrib, ← smul_sub]
    have hquad_X : ∀ x y : EuclideanSpace ℂ (Fin N),
        @inner ℂ _ _ x (WithLp.toLp 2 (X *ᵥ y.ofLp)) =
          @inner ℂ PhysSpace _ (A_lin x) (T_H (D_lin y)) +
          @inner ℂ PhysSpace _ (D_lin x) (T_H (V_lin y)) := by
      intro x y
      rw [mulVec_inner_eq_dot]
      have hAV : @inner ℂ PhysSpace _ (A_lin x) (T_H (A_lin y)) -
          @inner ℂ PhysSpace _ (V_lin x) (T_H (V_lin y)) =
          @inner ℂ PhysSpace _ (A_lin x) (T_H (D_lin y)) +
          @inner ℂ PhysSpace _ (D_lin x) (T_H (V_lin y)) := by
        rw [← hAD_eq y, ← hAD_eq x, map_sub, inner_sub_right, inner_sub_left]; ring
      rw [← hAV]
      have hA_exp : @inner ℂ PhysSpace _ (A_lin x) (T_H (A_lin y)) =
          ∑ p : Fin N, ∑ q : Fin N, star (x p) * y q * @inner ℂ PhysSpace _ (aVec p) (T_H (aVec q)) := by
        dsimp only [A_lin]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_sum, inner_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [map_smul, inner_smul_left, inner_smul_right]
        simp only [Complex.star_def]; ring
      have hV_exp : @inner ℂ PhysSpace _ (V_lin x) (T_H (V_lin y)) =
          ∑ p : Fin N, ∑ q : Fin N, star (x p) * y q * @inner ℂ PhysSpace _ (v p) (T_H (v q)) := by
        dsimp only [V_lin]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_sum, inner_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [map_smul, inner_smul_left, inner_smul_right]
        simp only [Complex.star_def]; ring
      rw [hA_exp, hV_exp, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [X, Matrix.of_apply]; ring
    -- Bound each σ i by ‖A_lin (w i)‖ * ‖D_lin (u i)‖ + ‖D_lin (w i)‖ * ‖V_lin (u i)‖
    have hσ_le : ∀ i : Fin N,
        σ i ≤ ‖A_lin (w i)‖ * ‖D_lin (u i)‖ + ‖D_lin (w i)‖ * ‖V_lin (u i)‖ := by
      intro i
      rw [hσ_eq_inner i, hquad_X (w i) (u i)]
      calc
        (@inner ℂ PhysSpace _ (A_lin (w i)) (T_H (D_lin (u i))) +
            @inner ℂ PhysSpace _ (D_lin (w i)) (T_H (V_lin (u i)))).re
            ≤ ‖@inner ℂ PhysSpace _ (A_lin (w i)) (T_H (D_lin (u i))) +
                @inner ℂ PhysSpace _ (D_lin (w i)) (T_H (V_lin (u i)))‖ := Complex.re_le_norm _
        _ ≤ ‖@inner ℂ PhysSpace _ (A_lin (w i)) (T_H (D_lin (u i)))‖ +
              ‖@inner ℂ PhysSpace _ (D_lin (w i)) (T_H (V_lin (u i)))‖ := norm_add_le _ _
        _ ≤ ‖A_lin (w i)‖ * ‖T_H (D_lin (u i))‖ + ‖D_lin (w i)‖ * ‖T_H (V_lin (u i))‖ :=
              add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ ≤ ‖A_lin (w i)‖ * ‖D_lin (u i)‖ + ‖D_lin (w i)‖ * ‖V_lin (u i)‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (hT_contr _) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (hT_contr _) (norm_nonneg _))
    -- Norms of v p and aVec p
    have hv_norm : ∀ p : Fin N, ‖v p‖ = 1 := by
      intro p
      have h1 := hv_orth p p
      simp only [↓reduceIte] at h1
      have hsq : (@inner ℂ PhysSpace _ (v p) (v p)).re = ‖v p‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [h1] at hsq
      simp only [Complex.one_re] at hsq
      nlinarith [norm_nonneg (v p)]
    have ha_norm : ∀ p : Fin N, ‖aVec p‖ ≤ 1 + ε := by
      intro p
      have h1 : aVec p = v p + (aVec p - v p) := by abel
      rw [h1]
      calc
        ‖v p + (aVec p - v p)‖ ≤ ‖v p‖ + ‖aVec p - v p‖ := norm_add_le _ _
        _ ≤ 1 + ε := by rw [hv_norm p]; linarith [ha_approx p]
    -- Four Parseval / Bessel sums
    have hsum_Aw : (∑ i : Fin N, ‖A_lin (w i)‖ ^ 2) ≤ (N : ℝ) * (1 + ε) ^ 2 := by
      calc
        (∑ i : Fin N, ‖A_lin (w i)‖ ^ 2) ≤ ∑ p : Fin N, ‖aVec p‖ ^ 2 :=
          bessel_parseval_ortho_le w hw_ortho hw_norm_le aVec
        _ ≤ ∑ _p : Fin N, (1 + ε) ^ 2 :=
          Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (ha_norm p) 2
        _ = (N : ℝ) * (1 + ε) ^ 2 := by simp
    have hsum_Dw : (∑ i : Fin N, ‖D_lin (w i)‖ ^ 2) ≤ (N : ℝ) * ε ^ 2 := by
      calc
        (∑ i : Fin N, ‖D_lin (w i)‖ ^ 2) ≤ ∑ p : Fin N, ‖aVec p - v p‖ ^ 2 :=
          bessel_parseval_ortho_le w hw_ortho hw_norm_le (fun p => aVec p - v p)
        _ ≤ ∑ _p : Fin N, ε ^ 2 :=
          Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (ha_approx p) 2
        _ = (N : ℝ) * ε ^ 2 := by simp
    have hu_ortho : ∀ i j : Fin N, i ≠ j → @inner ℂ _ _ (u i) (u j) = 0 :=
      fun _ _ hij => u.orthonormal.2 hij
    have hu_norm_le : ∀ i : Fin N, ‖u i‖ ≤ 1 := fun i => le_of_eq (u.orthonormal.1 i)
    have hsum_Du : (∑ i : Fin N, ‖D_lin (u i)‖ ^ 2) ≤ (N : ℝ) * ε ^ 2 := by
      calc
        (∑ i : Fin N, ‖D_lin (u i)‖ ^ 2) ≤ ∑ p : Fin N, ‖aVec p - v p‖ ^ 2 :=
          bessel_parseval_ortho_le (fun i => u i) hu_ortho hu_norm_le (fun p => aVec p - v p)
        _ ≤ ∑ _p : Fin N, ε ^ 2 :=
          Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (ha_approx p) 2
        _ = (N : ℝ) * ε ^ 2 := by simp
    have hsum_Vu : (∑ i : Fin N, ‖V_lin (u i)‖ ^ 2) ≤ (N : ℝ) := by
      calc
        (∑ i : Fin N, ‖V_lin (u i)‖ ^ 2) ≤ ∑ p : Fin N, ‖v p‖ ^ 2 :=
          bessel_parseval_ortho_le (fun i => u i) hu_ortho hu_norm_le v
        _ = ∑ _p : Fin N, (1 : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun p _ => by rw [hv_norm p]
        _ = (N : ℝ) := by simp
    -- Two Cauchy-Schwarz inequalities
    have hcs1 : (∑ i : Fin N, ‖A_lin (w i)‖ * ‖D_lin (u i)‖) ≤ (1 + ε) * ε * (N : ℝ) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin N => ‖A_lin (w i)‖) (fun i : Fin N => ‖D_lin (u i)‖)
      have hprod : (∑ i : Fin N, ‖A_lin (w i)‖ ^ 2) * (∑ i : Fin N, ‖D_lin (u i)‖ ^ 2) ≤
          ((1 + ε) * ε * (N : ℝ)) ^ 2 := by
        calc
          (∑ i : Fin N, ‖A_lin (w i)‖ ^ 2) * (∑ i : Fin N, ‖D_lin (u i)‖ ^ 2)
              ≤ ((N : ℝ) * (1 + ε) ^ 2) * ((N : ℝ) * ε ^ 2) :=
                mul_le_mul hsum_Aw hsum_Du (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = ((1 + ε) * ε * (N : ℝ)) ^ 2 := by ring
      nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
        mul_nonneg (norm_nonneg (A_lin (w i))) (norm_nonneg (D_lin (u i))),
        show (0 : ℝ) ≤ (1 + ε) * ε * (N : ℝ) by positivity]
    have hcs2 : (∑ i : Fin N, ‖D_lin (w i)‖ * ‖V_lin (u i)‖) ≤ ε * (N : ℝ) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin N => ‖D_lin (w i)‖) (fun i : Fin N => ‖V_lin (u i)‖)
      have hprod : (∑ i : Fin N, ‖D_lin (w i)‖ ^ 2) * (∑ i : Fin N, ‖V_lin (u i)‖ ^ 2) ≤
          (ε * (N : ℝ)) ^ 2 := by
        calc
          (∑ i : Fin N, ‖D_lin (w i)‖ ^ 2) * (∑ i : Fin N, ‖V_lin (u i)‖ ^ 2)
              ≤ ((N : ℝ) * ε ^ 2) * (N : ℝ) :=
                mul_le_mul hsum_Dw hsum_Vu (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = (ε * (N : ℝ)) ^ 2 := by ring
      nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
        mul_nonneg (norm_nonneg (D_lin (w i))) (norm_nonneg (V_lin (u i))),
        show (0 : ℝ) ≤ ε * (N : ℝ) by positivity]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hσ_le i
    rw [Finset.sum_add_distrib] at hsum
    change (∑ i : Fin N, σ i) ≤ (2 + ε) * ε * (N : ℝ)
    linarith
  · intro N Q Y hQ_contr
    let hH := Matrix.isHermitian_conjTranspose_mul_self Y
    let u : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) := hH.eigenvectorBasis
    have hlam_nn : ∀ i : Fin N, 0 ≤ hH.eigenvalues i :=
      fun i => Matrix.PosSemidef.eigenvalues_nonneg (Matrix.posSemidef_conjTranspose_mul_self Y) i
    have hYu_norm : ∀ i : Fin N,
        ‖WithLp.toLp 2 (Y *ᵥ (u i).ofLp)‖ = Real.sqrt (hH.eigenvalues i) := by
      intro i
      have hsq : ((‖WithLp.toLp 2 (Y *ᵥ (u i).ofLp)‖ ^ 2 : ℝ) : ℂ) = ((hH.eigenvalues i : ℝ) : ℂ) := by
        have h1 : ((‖WithLp.toLp 2 (Y *ᵥ (u i).ofLp)‖ ^ 2 : ℝ) : ℂ) =
            @inner ℂ _ _ (WithLp.toLp 2 (Y *ᵥ (u i).ofLp)) (WithLp.toLp 2 (Y *ᵥ (u i).ofLp)) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
        rw [h1, hinner_XHX Y (u i) (u i)]
        have heig : WithLp.toLp 2 ((Yᴴ * Y) *ᵥ (u i).ofLp) =
            ((hH.eigenvalues i : ℝ) : ℂ) • (u i) := by
          ext k; exact congrFun (hH.mulVec_eigenvectorBasis i) k
        rw [heig, inner_smul_right, orthonormal_iff_ite.mp u.orthonormal i i]; simp
      have hre : ‖WithLp.toLp 2 (Y *ᵥ (u i).ofLp)‖ ^ 2 = hH.eigenvalues i := by
        simpa only [Complex.ofReal_re] using congrArg Complex.re hsq
      have hrt_sq : (Real.sqrt (hH.eigenvalues i)) ^ 2 = hH.eigenvalues i := Real.sq_sqrt (hlam_nn i)
      nlinarith [norm_nonneg (WithLp.toLp 2 (Y *ᵥ (u i).ofLp)), Real.sqrt_nonneg (hH.eigenvalues i)]
    have htr := matrix_trace_eq_sum_onb (Q * Y) u
    have hinner_Q : ∀ i : Fin N,
        @inner ℂ _ _ (u i) (WithLp.toLp 2 ((Q * Y) *ᵥ (u i).ofLp)) =
          @inner ℂ _ _ (WithLp.toLp 2 (Qᴴ *ᵥ (u i).ofLp)) (WithLp.toLp 2 (Y *ᵥ (u i).ofLp)) := by
      intro i
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      change ∑ p : Fin N, ((Q * Y) *ᵥ (u i).ofLp) p * (starRingEnd ℂ) ((u i).ofLp p) =
        ∑ r : Fin N, (Y *ᵥ (u i).ofLp) r * (starRingEnd ℂ) ((Qᴴ *ᵥ (u i).ofLp) r)
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
        starRingEnd_self_apply]
      calc
        (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N, Q p r * Y r q * (u i).ofLp q * (starRingEnd ℂ) ((u i).ofLp p))
            = ∑ p : Fin N, ∑ r : Fin N, ∑ q : Fin N, Q p r * Y r q * (u i).ofLp q * (starRingEnd ℂ) ((u i).ofLp p) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ r : Fin N, ∑ p : Fin N, ∑ q : Fin N, Q p r * Y r q * (u i).ofLp q * (starRingEnd ℂ) ((u i).ofLp p) :=
              Finset.sum_comm
        _ = ∑ r : Fin N, ∑ p : Fin N, ∑ q : Fin N, Y r q * (u i).ofLp q * (Q p r * (starRingEnd ℂ) ((u i).ofLp p)) :=
              Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
                Finset.sum_congr rfl fun q _ => by ring
    calc
      |(Matrix.trace (Q * Y)).re|
          ≤ ‖Matrix.trace (Q * Y)‖ := Complex.abs_re_le_norm _
      _ = ‖∑ i : Fin N, @inner ℂ _ _ (WithLp.toLp 2 (Qᴴ *ᵥ (u i).ofLp))
            (WithLp.toLp 2 (Y *ᵥ (u i).ofLp))‖ := by rw [htr]; simp_rw [hinner_Q]
      _ ≤ ∑ i : Fin N, ‖@inner ℂ _ _ (WithLp.toLp 2 (Qᴴ *ᵥ (u i).ofLp))
            (WithLp.toLp 2 (Y *ᵥ (u i).ofLp))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin N, ‖WithLp.toLp 2 (Qᴴ *ᵥ (u i).ofLp)‖ *
            ‖WithLp.toLp 2 (Y *ᵥ (u i).ofLp)‖ :=
            Finset.sum_le_sum fun i _ => norm_inner_le_norm _ _
      _ ≤ ∑ i : Fin N, 1 * Real.sqrt (hH.eigenvalues i) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hYu_norm i]
            have h1 : ‖WithLp.toLp 2 (Qᴴ *ᵥ (u i).ofLp)‖ ≤ 1 := by
              calc
                ‖WithLp.toLp 2 (Qᴴ *ᵥ (u i).ofLp)‖ ≤ ‖u i‖ := hQ_contr (u i)
                _ = 1 := u.orthonormal.1 i
            exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = matrixTraceNorm Y := by simp [matrixTraceNorm]

/-! ### Bosonic Symmetric Fock-Space Permanent & Haag–Ruelle Wick Contraction -/

private lemma opProdApply_comm_past {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (L : List (H →L[ℂ] H)) (x : H)
    (hcomm : ∀ T ∈ L, ∀ v : H, A (T v) = T (A v)) :
    A (opProdApply L x) = opProdApply L (A x) := by
  induction L with
  | nil => rfl
  | cons T rest ih =>
    simp only [opProdApply]
    rw [hcomm T (by simp) _, ih (fun S hS => hcomm S (by simp [hS]))]

private lemma opProdApply_smul {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L : List (H →L[ℂ] H)) (c : ℂ) (x : H) :
    opProdApply L (c • x) = c • opProdApply L x := by
  induction L with
  | nil => rfl
  | cons T rest ih =>
    simp only [opProdApply, ih, map_smul]

/-- Section 5.4 (`P1241–1260`, `P1297–1309`) Bosonic Symmetric Fock-Space Permanent Pairing &
Haag–Ruelle Wick Contraction:
1. Exact bosonic permanent identity: the double average equals the permanent divided by `n!`
 (`bosonicSymInner f g = (1 / n!) ∑_{σ ∈ S_n} ∏_i ⟨f_i, g_{σ(i)}⟩`), and multiplying both
 symmetrized vectors by `√(n!)` gives exactly the permanent (`P1306–1309`).
2. Haag–Ruelle Wick contraction on disjointly supported packets:
 - Unmatched bra operator `B_adj` annihilating `Ω` and commuting with all ket operators gives `0`;
 - Exact pair contraction `(5.4)` + pairwise commutation on a bijective packet list `L_B, L_C`
 yields the product `∏_i ⟨B_i Ω, C_i Ω⟩` (with `‖Ω‖ = 1`). -/
theorem sec5_bosonic_fock_permanent_pairing :
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       {n : ℕ} (f g : Fin n → H),
       bosonicSymInner f g =
         ((1 / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
           ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, @inner ℂ H _ (f i) (g (σ i)) ∧
       ((Nat.factorial n : ℝ) : ℂ) * bosonicSymInner f g =
         ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, @inner ℂ H _ (f i) (g (σ i))) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       (Ω : H) (B B_adj : H →L[ℂ] H) (L_B L_C : List (H →L[ℂ] H)),
       (∀ x y : H, @inner ℂ H _ (B x) y = @inner ℂ H _ x (B_adj y)) →
       B_adj Ω = 0 →
       (∀ T ∈ L_C, ∀ v : H, B_adj (T v) = T (B_adj v)) →
       @inner ℂ H _ (B (opProdApply L_B Ω)) (opProdApply L_C Ω) = 0) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       (Ω : H), ‖Ω‖ = 1 →
       ∀ (pairs : List ((H →L[ℂ] H) × (H →L[ℂ] H) × (H →L[ℂ] H))),
       (∀ p ∈ pairs, ∀ x y : H, @inner ℂ H _ (p.1 x) y = @inner ℂ H _ x (p.2.1 y)) →
       (∀ p ∈ pairs, p.2.1 Ω = 0) →
       (∀ p ∈ pairs, p.2.1 (p.2.2 Ω) = @inner ℂ H _ (p.1 Ω) (p.2.2 Ω) • Ω) →
       (∀ i j : Fin pairs.length, i ≠ j → ∀ v : H,
         (pairs.get i).2.1 ((pairs.get j).2.2 v) = (pairs.get j).2.2 ((pairs.get i).2.1 v)) →
       (∀ i j : Fin pairs.length, i ≠ j → ∀ v : H,
         (pairs.get i).2.2 ((pairs.get j).2.2 v) = (pairs.get j).2.2 ((pairs.get i).2.2 v)) →
       @inner ℂ H _ (opProdApply (pairs.map Prod.fst) Ω)
         (opProdApply (pairs.map (fun p => p.2.2)) Ω) =
         (pairs.map (fun p => @inner ℂ H _ (p.1 Ω) (p.2.2 Ω))).prod) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ n f g
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hfac_ne : ((Nat.factorial n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hfac_pos)
    have hinner_eq : ∀ π : Equiv.Perm (Fin n),
        (∑ τ : Equiv.Perm (Fin n), ∏ i : Fin n, @inner ℂ H _ (f (π i)) (g (τ i))) =
          ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, @inner ℂ H _ (f i) (g (σ i)) := by
      intro π
      refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun τ => ?_
      have hreidx := Equiv.prod_comp π (fun j : Fin n => @inner ℂ H _ (f j) (g (τ (π⁻¹ j))))
      simpa [Equiv.Perm.mul_apply] using hreidx
    have hsum_eq : (∑ π : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          ∏ i : Fin n, @inner ℂ H _ (f (π i)) (g (τ i))) =
        ((Nat.factorial n : ℝ) : ℂ) *
          ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, @inner ℂ H _ (f i) (g (σ i)) := by
      simp_rw [hinner_eq]
      simp [Fintype.card_perm, Fintype.card_fin]
    have h1 : bosonicSymInner f g =
        ((1 / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
          ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, @inner ℂ H _ (f i) (g (σ i)) := by
      unfold bosonicSymInner
      rw [hsum_eq]
      push_cast
      field_simp [hfac_ne]
    refine ⟨h1, ?_⟩
    rw [h1]
    push_cast
    field_simp [hfac_ne]
  · intro H _ _ Ω B B_adj L_B L_C hadj hkill hcomm
    rw [hadj, opProdApply_comm_past B_adj L_C Ω hcomm, hkill]
    have h0 : ∀ L : List (H →L[ℂ] H), opProdApply L (0 : H) = 0 := by
      intro L
      induction L with
      | nil => rfl
      | cons T rest ih => simp [opProdApply, ih]
    rw [h0, inner_zero_right]
  · intro H _ _ Ω hΩ pairs
    induction pairs with
    | nil =>
      intro _ _ _ _ _
      simp only [List.map_nil, List.prod_nil, opProdApply]
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ]
      simp
    | cons p rest ih =>
      intro hadj hkill hpair hcomm_bc hcomm_cc
      simp only [List.map_cons, List.prod_cons, opProdApply]
      rw [hadj p (by simp)]
      have hcomm_pC : ∀ T ∈ rest.map (fun q => q.2.2), ∀ v : H, p.2.2 (T v) = T (p.2.2 v) := by
        intro T hT v
        rw [List.mem_map] at hT
        obtain ⟨q, hq, rfl⟩ := hT
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        have hj_lt : j + 1 < (p :: rest).length := by simp; omega
        have hne : (⟨0, by simp⟩ : Fin (p :: rest).length) ≠ ⟨j + 1, hj_lt⟩ := by
          intro heq; simp at heq
        simpa using hcomm_cc ⟨0, by simp⟩ ⟨j + 1, hj_lt⟩ hne v
      have hcomm_pB : ∀ T ∈ rest.map (fun q => q.2.2), ∀ v : H, p.2.1 (T v) = T (p.2.1 v) := by
        intro T hT v
        rw [List.mem_map] at hT
        obtain ⟨q, hq, rfl⟩ := hT
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        have hj_lt : j + 1 < (p :: rest).length := by simp; omega
        have hne : (⟨0, by simp⟩ : Fin (p :: rest).length) ≠ ⟨j + 1, hj_lt⟩ := by
          intro heq; simp at heq
        simpa using hcomm_bc ⟨0, by simp⟩ ⟨j + 1, hj_lt⟩ hne v
      have hstep : p.2.1 (p.2.2 (opProdApply (rest.map (fun q => q.2.2)) Ω)) =
          @inner ℂ H _ (p.1 Ω) (p.2.2 Ω) • opProdApply (rest.map (fun q => q.2.2)) Ω := by
        rw [opProdApply_comm_past p.2.2 (rest.map (fun q => q.2.2)) Ω hcomm_pC,
          opProdApply_comm_past p.2.1 (rest.map (fun q => q.2.2)) (p.2.2 Ω) hcomm_pB,
          hpair p (by simp), opProdApply_smul]
      change @inner ℂ H _ (opProdApply (rest.map Prod.fst) Ω)
        (p.2.1 (p.2.2 (opProdApply (rest.map (fun q => q.2.2)) Ω))) = _
      rw [hstep, inner_smul_right]
      have hih := ih
        (fun q hq => hadj q (by simp [hq]))
        (fun q hq => hkill q (by simp [hq]))
        (fun q hq => hpair q (by simp [hq]))
        (fun i j hij v => by
          have hi : i.1 + 1 < (p :: rest).length := by simp
          have hj : j.1 + 1 < (p :: rest).length := by simp
          have hne : (⟨i.1 + 1, hi⟩ : Fin (p :: rest).length) ≠ ⟨j.1 + 1, hj⟩ := by
            intro h; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h)
          simpa using hcomm_bc ⟨i.1 + 1, hi⟩ ⟨j.1 + 1, hj⟩ hne v)
        (fun i j hij v => by
          have hi : i.1 + 1 < (p :: rest).length := by simp
          have hj : j.1 + 1 < (p :: rest).length := by simp
          have hne : (⟨i.1 + 1, hi⟩ : Fin (p :: rest).length) ≠ ⟨j.1 + 1, hj⟩ := by
            intro h; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h)
          simpa using hcomm_cc ⟨i.1 + 1, hi⟩ ⟨j.1 + 1, hj⟩ hne v)
      rw [hih]

/-! ### General `L¹` Cook Cauchy Criterion & Vanishing-Rate Boost Intertwining -/

/-- Section 5.4 (`P1293–1296` & `P1326–1355`):
1. General `L¹`-integrable Cook Cauchy criterion in any complex Banach space `E`: if
 `∀ t, HasDerivAt f (f' t) t` with continuous `f'` and `IntegrableOn (fun t => ‖f' t‖) (Set.Ici 0)`
 (resp. `Set.Iic 0`), then `f` is `Cauchy` at `Filter.atTop` (resp. `Filter.atBot`).
2. General vanishing-rate boost-interpolation intertwining: any `s ∈ [0, 1]` differentiable path
 `Φ t s` with `‖Φ' t s‖ ≤ η t` and `η t → 0` at `atTop` (resp. `atBot`) satisfies
 `Φ t 0 - Φ t 1 → 0`. -/
theorem sec5_general_L1_cook_and_boost_intertwine :
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
       (f f' : ℝ → E),
       (∀ t : ℝ, HasDerivAt f (f' t) t) → Continuous f' →
       MeasureTheory.IntegrableOn (fun t : ℝ => ‖f' t‖) (Set.Ici (0 : ℝ)) MeasureTheory.volume →
       Cauchy (Filter.map f Filter.atTop)) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
       (f f' : ℝ → E),
       (∀ t : ℝ, HasDerivAt f (f' t) t) → Continuous f' →
       MeasureTheory.IntegrableOn (fun t : ℝ => ‖f' t‖) (Set.Iic (0 : ℝ)) MeasureTheory.volume →
       Cauchy (Filter.map f Filter.atBot)) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
       (Φ Φ' : ℝ → ℝ → E) (η : ℝ → ℝ),
       (∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (Φ t) (Φ' t s) s) →
       (∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Φ' t s‖ ≤ η t) →
       (Filter.Tendsto η Filter.atTop (nhds 0) →
         Filter.Tendsto (fun t : ℝ => Φ t 0 - Φ t 1) Filter.atTop (nhds 0)) ∧
       (Filter.Tendsto η Filter.atBot (nhds 0) →
         Filter.Tendsto (fun t : ℝ => Φ t 0 - Φ t 1) Filter.atBot (nhds 0))) := by
  have htop : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (f f' : ℝ → E),
      (∀ t : ℝ, HasDerivAt f (f' t) t) → Continuous f' →
      MeasureTheory.IntegrableOn (fun t : ℝ => ‖f' t‖) (Set.Ici (0 : ℝ)) MeasureTheory.volume →
      Cauchy (Filter.map f Filter.atTop) := by
    intro E _ _ _ f f' hderiv hf'_cont hint
    let g : ℝ → ℝ := fun t => ‖f' t‖
    have hg_int : MeasureTheory.IntegrableOn g (Set.Ici (0 : ℝ)) MeasureTheory.volume := hint
    have htail : Filter.Tendsto (fun R : ℝ => ∫ t in Set.Ici R, g t) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto
          (fun R : ℝ => ∫ t in Set.Ici (0 : ℝ), Set.indicator (Set.Ici R) g t)
          Filter.atTop (nhds (∫ _t in Set.Ici (0 : ℝ), (0 : ℝ))) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (bound := g) ?_ ?_ hg_int ?_
        · filter_upwards with R
          exact (hf'_cont.norm.aestronglyMeasurable.indicator measurableSet_Ici)
        · filter_upwards with R
          filter_upwards with t
          by_cases ht : t ∈ Set.Ici R
          · simp [ht, g]
          · simp [ht, g]
        · filter_upwards with t
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop t] with R hR
          have hnot : t ∉ Set.Ici R := by simp [Set.mem_Ici]; linarith
          simp [hnot]
      simp only [MeasureTheory.integral_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ici,
        Set.inter_eq_right.mpr (Set.Ici_subset_Ici.mpr hR)]
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    have hev : ∀ᶠ R : ℝ in Filter.atTop, (∫ t in Set.Ici R, g t) < ε :=
      htail.eventually (Iio_mem_nhds hε)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨R0, hR0⟩ := hev
    set R := max R0 0
    have hR_int : (∫ t in Set.Ici R, g t) < ε := hR0 R (le_max_left R0 0)
    have hR_nn : 0 ≤ R := le_max_right R0 0
    refine ⟨f '' Set.Ici R, Filter.image_mem_map (Filter.Ici_mem_atTop R), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hdist_le : ∀ x y : ℝ, R ≤ x → x ≤ y → ‖f y - f x‖ ≤ ∫ t in Set.Ici R, g t := by
      intro x y hx hxy
      have hftc : (∫ t in x..y, f' t) = f y - f x :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
          (hf'_cont.intervalIntegrable x y)
      rw [← hftc]
      calc
        ‖∫ t in x..y, f' t‖ ≤ ∫ t in x..y, ‖f' t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hxy
        _ = ∫ t in Set.Ioc x y, g t := intervalIntegral.integral_of_le hxy
        _ ≤ ∫ t in Set.Ici R, g t := by
          refine MeasureTheory.setIntegral_mono_set
            (hg_int.mono_set (Set.Ici_subset_Ici.mpr hR_nn))
            (Filter.Eventually.of_forall fun t => norm_nonneg (f' t))
            (Filter.Eventually.of_forall fun t ht => le_trans hx (le_of_lt ht.1))
    rw [dist_eq_norm]
    rcases le_total a b with hab | hba
    · rw [norm_sub_rev]; exact lt_of_le_of_lt (hdist_le a b ha hab) hR_int
    · exact lt_of_le_of_lt (hdist_le b a hb hba) hR_int
  refine ⟨htop, ?_, ?_⟩
  · intro E _ _ _ f f' hderiv hf'_cont hint
    let g : ℝ → ℝ := fun t => ‖f' t‖
    have hg_int : MeasureTheory.IntegrableOn g (Set.Iic (0 : ℝ)) MeasureTheory.volume := hint
    have htail : Filter.Tendsto (fun R : ℝ => ∫ t in Set.Iic R, g t) Filter.atBot (nhds 0) := by
      have h1 : Filter.Tendsto
          (fun R : ℝ => ∫ t in Set.Iic (0 : ℝ), Set.indicator (Set.Iic R) g t)
          Filter.atBot (nhds (∫ _t in Set.Iic (0 : ℝ), (0 : ℝ))) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (bound := g) ?_ ?_ hg_int ?_
        · filter_upwards with R
          exact (hf'_cont.norm.aestronglyMeasurable.indicator measurableSet_Iic)
        · filter_upwards with R
          filter_upwards with t
          by_cases ht : t ∈ Set.Iic R
          · simp [ht, g]
          · simp [ht, g]
        · filter_upwards with t
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_lt_atBot t] with R hR
          have hnot : t ∉ Set.Iic R := by simp [Set.mem_Iic]; linarith
          simp [hnot]
      simp only [MeasureTheory.integral_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with R hR
      rw [MeasureTheory.setIntegral_indicator measurableSet_Iic,
        Set.inter_eq_right.mpr (Set.Iic_subset_Iic.mpr hR)]
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    have hev : ∀ᶠ R : ℝ in Filter.atBot, (∫ t in Set.Iic R, g t) < ε :=
      htail.eventually (Iio_mem_nhds hε)
    rw [Filter.eventually_atBot] at hev
    obtain ⟨R0, hR0⟩ := hev
    set R := min R0 0
    have hR_int : (∫ t in Set.Iic R, g t) < ε := hR0 R (min_le_left R0 0)
    have hR_np : R ≤ 0 := min_le_right R0 0
    refine ⟨f '' Set.Iic R, Filter.image_mem_map (Filter.Iic_mem_atBot R), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hdist_le : ∀ x y : ℝ, x ≤ y → y ≤ R → ‖f y - f x‖ ≤ ∫ t in Set.Iic R, g t := by
      intro x y hxy hy
      have hftc : (∫ t in x..y, f' t) = f y - f x :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
          (hf'_cont.intervalIntegrable x y)
      rw [← hftc]
      calc
        ‖∫ t in x..y, f' t‖ ≤ ∫ t in x..y, ‖f' t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hxy
        _ = ∫ t in Set.Ioc x y, g t := intervalIntegral.integral_of_le hxy
        _ ≤ ∫ t in Set.Iic R, g t := by
          refine MeasureTheory.setIntegral_mono_set
            (hg_int.mono_set (Set.Iic_subset_Iic.mpr hR_np))
            (Filter.Eventually.of_forall fun t => norm_nonneg (f' t))
            (Filter.Eventually.of_forall fun t ht => le_trans ht.2 hy)
    rw [dist_eq_norm]
    rcases le_total a b with hab | hba
    · rw [norm_sub_rev]; exact lt_of_le_of_lt (hdist_le a b hab hb) hR_int
    · exact lt_of_le_of_lt (hdist_le b a hba ha) hR_int
  · intro E _ _ Φ Φ' η hderiv hbd
    have hnorm_le : ∀ t : ℝ, ‖Φ t 0 - Φ t 1‖ ≤ η t := by
      intro t
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
        (f := Φ t) (f' := Φ' t) (C := η t)
        (fun s hs => (hderiv t s hs).hasDerivWithinAt)
        (fun s hs => hbd t s (Set.Ico_subset_Icc_self hs))
      rwa [norm_sub_rev] at hmvt
    exact ⟨fun ht => squeeze_zero_norm hnorm_le ht, fun hb => squeeze_zero_norm hnorm_le hb⟩

end IsingStableParticles.Proofs
