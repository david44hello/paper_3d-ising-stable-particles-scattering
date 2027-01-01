-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Proofs.Wave2Spectral

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators Matrix

/-! ### Bridge 1: Direct Ky Fan Low-Mode Projection Rank Inequality (P1127–1133) -/

/-- Section 5.2 (P1127–1133) Exact Ky Fan Trace-Norm Rank Inequality via Orthogonal Projection `Q`:
for any finite transfer spectrum `S : TransferSpectrum M hM`, energy cutoff `y`, `t_R ≥ 0`,
`β_R = exp(-t_R y)`, and column vectors `a_R : Fin N → Fin M → ℂ` with Gram matrix
`G_R(p, q) = ∑_r star(a_R p r) * a_R q r` and transfer Gram matrix
`D_R(p, q) = ∑_r star(a_R p r) * exp(-t_R E_r) * a_R q r`:
1. The low-energy trace `∑_p ∑_{E_r ≤ y} ‖a_R p r‖²` is at most `(S.eigCount y : ℝ) + matrixTraceNorm (G_R - 1)`
 (proved by forming the orthogonal projection matrix `Q` onto `(ker B)ᗮ` and invoking
 `sec5_trace_norm_comparison_5_2.2`).
2. Consequently, `(Matrix.trace D_R).re - β_R * (Matrix.trace G_R).re - matrixTraceNorm (G_R - 1) ≤ (S.eigCount y : ℝ)`. -/
theorem sec5_low_mode_trace_norm_rank_bound
    {N M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM)
    (y t_R : ℝ) (htR : 0 ≤ t_R)
    (a_R : Fin N → Fin M → ℂ) :
    let G_R : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p q => ∑ r : Fin M, star (a_R p r) * a_R q r
    let D_R : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p q =>
      ∑ r : Fin M, star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R q r
    let _ := Classical.decPred (fun r : Fin M => S.E r ≤ y)
    let L_set : Finset (Fin M) := Finset.univ.filter (fun r : Fin M => S.E r ≤ y)
    (∑ p : Fin N, ∑ r ∈ L_set, ‖a_R p r‖ ^ 2) ≤ (S.eigCount y : ℝ) + matrixTraceNorm (G_R - 1) ∧
    (Matrix.trace D_R).re - Real.exp (-t_R * y) * (Matrix.trace G_R).re -
      matrixTraceNorm (G_R - 1) ≤ (S.eigCount y : ℝ) := by
  intro G_R D_R _ L_set
  -- Linear map B : ℂ^N → ℂ^{L_set}, W = (ker B)ᗮ
  let B : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] ({r : Fin M // r ∈ L_set} → ℂ) :=
    { toFun := fun u r => ∑ p : Fin N, u p * a_R p r.1
      map_add' := fun u1 u2 => by
        ext r; simp only [Pi.add_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext r; simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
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
  -- Orthogonal projection matrix Q onto W in standard coordinates: Q p q = ∑_i (bW i) p * star ((bW i) q)
  let Q : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun p q =>
    ∑ i : Fin dW, (bW i : EuclideanSpace ℂ (Fin N)) p * star ((bW i : EuclideanSpace ℂ (Fin N)) q)
  have hQH : Qᴴ = Q := by
    ext p q
    simp only [Q, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hQ_mulVec : ∀ u : EuclideanSpace ℂ (Fin N),
      WithLp.toLp 2 (Q *ᵥ u.ofLp) = (W.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin N)) := by
    intro u
    have hrepr : W.orthogonalProjectionOnto u =
        ∑ i : Fin dW, @inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) u • bW i := by
      have h1 := (bW.sum_repr' (W.orthogonalProjectionOnto u)).symm
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bW i) u]
    have hcoe : (W.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin N)) =
        ∑ i : Fin dW, @inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) u •
          (bW i : EuclideanSpace ℂ (Fin N)) := by
      rw [hrepr]; simp
    ext p
    rw [hcoe]
    change (Q *ᵥ u.ofLp) p = (∑ i : Fin dW,
      @inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) u • (bW i : EuclideanSpace ℂ (Fin N))).ofLp p
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [Q, Matrix.mulVec, dotProduct, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct,
      PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [Pi.star_apply, Complex.star_def]; ring
  have hQ_contr : ∀ u : EuclideanSpace ℂ (Fin N), ‖WithLp.toLp 2 (Qᴴ *ᵥ u.ofLp)‖ ≤ ‖u‖ := by
    intro u
    rw [hQH, hQ_mulVec u]
    have hsum : (W.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin N)) +
        (Wᗮ.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin N)) = u := by simp
    have horth : @inner ℂ _ _ (W.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin N))
        (Wᗮ.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin N)) = 0 :=
      (Wᗮ.orthogonalProjectionOnto u).2 _ (W.orthogonalProjectionOnto u).2
    have hpyth : ‖(W.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin N))‖ ^ 2 +
        ‖(Wᗮ.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin N))‖ ^ 2 = ‖u‖ ^ 2 := by
      have h1 : ‖(W.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin N)) +
          (Wᗮ.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin N))‖ ^ 2 =
          ‖(W.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin N))‖ ^ 2 +
          ‖(Wᗮ.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin N))‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ), horth]
        simp
      rw [hsum] at h1
      exact h1.symm
    nlinarith [norm_nonneg (W.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin N)),
      norm_nonneg u, sq_nonneg ‖(Wᗮ.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin N))‖]
  have hQ_trace : (Matrix.trace Q).re = (dW : ℝ) := by
    have htr : Matrix.trace Q = ∑ i : Fin dW, ((‖(bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Q, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ((‖(bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2 : ℝ) : ℂ) =
          @inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) (bW i : EuclideanSpace ℂ (Fin N)) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
      rw [h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun p _ => by simp
    rw [htr, Complex.re_sum]
    have h1 : (∑ i : Fin dW, (((‖(bW i : EuclideanSpace ℂ (Fin N))‖ ^ 2 : ℝ) : ℂ)).re) =
        ∑ _i : Fin dW, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hu : ‖(bW i : EuclideanSpace ℂ (Fin N))‖ = 1 := bW.orthonormal.1 i
      rw [Complex.ofReal_re, hu]; norm_num
    rw [h1]; simp
  -- Parseval on low-energy trace: ∑_{p, r ∈ L_set} |a_R p r|^2 = ∑_i ∑_{r ∈ L_set} |B (bW i) r|^2
  have hlow_eq_QGR : (∑ p : Fin N, ∑ r ∈ L_set, ‖a_R p r‖ ^ 2) ≤ (Matrix.trace (Q * G_R)).re := by
    have hQGR_eq : (Matrix.trace (Q * G_R)).re =
        ∑ i : Fin dW, ∑ r : Fin M,
          ‖∑ p : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) p * a_R p r‖ ^ 2 := by
      have hc : Matrix.trace (Q * G_R) =
          ∑ i : Fin dW, ∑ r : Fin M,
            ((‖∑ p : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) p * a_R p r‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Q, G_R, Matrix.of_apply]
        calc
          (∑ q : Fin N, ∑ p : Fin N,
              (∑ i : Fin dW, (bW i : EuclideanSpace ℂ (Fin N)) q *
                star ((bW i : EuclideanSpace ℂ (Fin N)) p)) *
              (∑ r : Fin M, star (a_R p r) * a_R q r))
              = ∑ q : Fin N, ∑ p : Fin N, ∑ i : Fin dW, ∑ r : Fin M,
                  (bW i : EuclideanSpace ℂ (Fin N)) q * star ((bW i : EuclideanSpace ℂ (Fin N)) p) *
                  (star (a_R p r) * a_R q r) := by
                refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ i : Fin dW, ∑ r : Fin M, ∑ p : Fin N, ∑ q : Fin N,
                star ((bW i : EuclideanSpace ℂ (Fin N)) p * a_R p r) *
                  ((bW i : EuclideanSpace ℂ (Fin N)) q * a_R q r) := by
                rw [Finset.sum_comm]
                have h1 : (∑ p : Fin N, ∑ q : Fin N, ∑ i : Fin dW, ∑ r : Fin M,
                      (bW i : EuclideanSpace ℂ (Fin N)) q * star ((bW i : EuclideanSpace ℂ (Fin N)) p) *
                      (star (a_R p r) * a_R q r)) =
                    ∑ p : Fin N, ∑ i : Fin dW, ∑ q : Fin N, ∑ r : Fin M,
                      (bW i : EuclideanSpace ℂ (Fin N)) q * star ((bW i : EuclideanSpace ℂ (Fin N)) p) *
                      (star (a_R p r) * a_R q r) :=
                  Finset.sum_congr rfl fun p _ => Finset.sum_comm
                rw [h1, Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                have h2 : (∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin M,
                      (bW i : EuclideanSpace ℂ (Fin N)) q * star ((bW i : EuclideanSpace ℂ (Fin N)) p) *
                      (star (a_R p r) * a_R q r)) =
                    ∑ p : Fin N, ∑ r : Fin M, ∑ q : Fin N,
                      (bW i : EuclideanSpace ℂ (Fin N)) q * star ((bW i : EuclideanSpace ℂ (Fin N)) p) *
                      (star (a_R p r) * a_R q r) :=
                  Finset.sum_congr rfl fun p _ => Finset.sum_comm
                rw [h2, Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
                  Finset.sum_congr rfl fun q _ => by rw [star_mul]; ring
          _ = ∑ i : Fin dW, ∑ r : Fin M,
                star (∑ p : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) p * a_R p r) *
                  (∑ q : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) q * a_R q r) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
                rw [star_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ i : Fin dW, ∑ r : Fin M,
                ((‖∑ p : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) p * a_R p r‖ ^ 2 : ℝ) : ℂ) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
                rw [Complex.star_def, RCLike.conj_mul]; norm_cast
      have hre := congrArg Complex.re hc
      rw [Complex.re_sum] at hre
      simpa only [Complex.re_sum, Complex.ofReal_re] using hre
    -- Low-energy trace equals ∑_i ∑_{r ∈ L_set} |B (bW i) r|^2
    have hlow_parseval : (∑ p : Fin N, ∑ r ∈ L_set, ‖a_R p r‖ ^ 2) =
        ∑ i : Fin dW, ∑ r ∈ L_set,
          ‖∑ p : Fin N, (bW i : EuclideanSpace ℂ (Fin N)) p * a_R p r‖ ^ 2 := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr => ?_
      let cr : EuclideanSpace ℂ (Fin N) :=
        (EuclideanSpace.equiv (Fin N) ℂ).symm (fun p => star (a_R p r))
      have hcr_inner : ∀ u : EuclideanSpace ℂ (Fin N),
          @inner ℂ _ _ cr u = ∑ p : Fin N, u p * a_R p r := by
        intro u; simp [cr, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hcr_W : cr ∈ W := by
        intro u huK
        have hB0 : (∑ p : Fin N, u p * a_R p r) = 0 := congrFun (LinearMap.mem_ker.mp huK) ⟨r, hr⟩
        rw [← inner_conj_symm, hcr_inner u, hB0, map_zero]
      have hproj_cr : (W.orthogonalProjectionOnto cr : EuclideanSpace ℂ (Fin N)) = cr := by
        have hsum : (W.orthogonalProjectionOnto cr : EuclideanSpace ℂ (Fin N)) +
            (Wᗮ.orthogonalProjectionOnto cr : EuclideanSpace ℂ (Fin N)) = cr := by simp
        have hmem_W : (Wᗮ.orthogonalProjectionOnto cr : EuclideanSpace ℂ (Fin N)) ∈ W := by
          have heq : (Wᗮ.orthogonalProjectionOnto cr : EuclideanSpace ℂ (Fin N)) =
              cr - (W.orthogonalProjectionOnto cr : EuclideanSpace ℂ (Fin N)) := eq_sub_of_add_eq' hsum
          rw [heq]
          exact W.sub_mem hcr_W (W.orthogonalProjectionOnto cr).2
        have hzero : (Wᗮ.orthogonalProjectionOnto cr : EuclideanSpace ℂ (Fin N)) = 0 :=
          inner_self_eq_zero.mp ((Wᗮ.orthogonalProjectionOnto cr).2 _ hmem_W)
        rw [hzero, add_zero] at hsum
        exact hsum
      have hnorm_cr : ‖cr‖ ^ 2 = ∑ p : Fin N, ‖a_R p r‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun p _ => by simp [cr]
      have hpar : ‖W.orthogonalProjectionOnto cr‖ ^ 2 =
          ∑ i : Fin dW, ‖@inner ℂ _ _ (bW i : EuclideanSpace ℂ (Fin N)) cr‖ ^ 2 := by
        have h1 := bW.repr.norm_map (W.orthogonalProjectionOnto cr)
        have h2 : ‖bW.repr (W.orthogonalProjectionOnto cr)‖ ^ 2 =
            ∑ i : Fin dW, ‖bW.repr (W.orthogonalProjectionOnto cr) i‖ ^ 2 :=
          EuclideanSpace.norm_sq_eq _
        rw [← h1, h2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [bW.repr_apply_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bW i) cr]
      have hnorm_eq : ‖W.orthogonalProjectionOnto cr‖ ^ 2 = ‖cr‖ ^ 2 := by
        change ‖(W.orthogonalProjectionOnto cr : EuclideanSpace ℂ (Fin N))‖ ^ 2 = ‖cr‖ ^ 2
        rw [hproj_cr]
      rw [← hnorm_cr, ← hnorm_eq, hpar]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hcr_inner (bW i : EuclideanSpace ℂ (Fin N)), norm_inner_symm]
    rw [hlow_parseval, hQGR_eq]
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L_set) fun _ _ _ => sq_nonneg _
  have hdual := sec5_trace_norm_comparison_5_2.2 Q (G_R - 1) hQ_contr
  have hQ_split : (Matrix.trace (Q * G_R)).re =
      (dW : ℝ) + (Matrix.trace (Q * (G_R - 1))).re := by
    have h1 : Q * G_R = Q + Q * (G_R - 1) := by rw [mul_sub, mul_one]; abel
    rw [h1, Matrix.trace_add, Complex.add_re, hQ_trace]
  have hpart1 : (∑ p : Fin N, ∑ r ∈ L_set, ‖a_R p r‖ ^ 2) ≤
      (S.eigCount y : ℝ) + matrixTraceNorm (G_R - 1) := by
    have hdW_r : (dW : ℝ) ≤ (S.eigCount y : ℝ) := Nat.cast_le.mpr hdW_le_eig
    have hle := (abs_le.mp hdual).2
    linarith
  refine ⟨hpart1, ?_⟩
  -- Part 2: Tr D_R ≤ β_R Tr G_R + ∑_{p, r ∈ L_set} |a_R p r|^2 ≤ β_R Tr G_R + eigCount y + ‖G_R - 1‖₁
  have hE_nn : ∀ r : Fin M, 0 ≤ S.E r := fun r =>
    if hr : r = ⟨0, hM⟩ then hr ▸ le_of_eq S.vacuum.symm else le_of_lt (S.pos_excited r hr)
  have hTrD_re : (Matrix.trace D_R).re =
      ∑ p : Fin N, ∑ r : Fin M, Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, D_R, Matrix.of_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    have hmul : star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R p r =
        ((Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow]
      calc
        star (a_R p r) * ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * a_R p r
            = ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * (star (a_R p r) * a_R p r) := by ring
        _ = ((Real.exp (-t_R * S.E r) : ℝ) : ℂ) * ((‖a_R p r‖ : ℂ) ^ 2) := by
              rw [Complex.star_def, RCLike.conj_mul]; rfl
    rw [hmul, Complex.ofReal_re]
  have hTrG_re : (Matrix.trace G_R).re = ∑ p : Fin N, ∑ r : Fin M, ‖a_R p r‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, G_R, Matrix.of_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.star_def, RCLike.conj_mul]; norm_cast
  have hsplit : (∑ p : Fin N, ∑ r : Fin M, Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2) ≤
      Real.exp (-t_R * y) * (∑ p : Fin N, ∑ r : Fin M, ‖a_R p r‖ ^ 2) +
      ∑ p : Fin N, ∑ r ∈ L_set, ‖a_R p r‖ ^ 2 := by
    have hinner : ∀ p : Fin N, (∑ r : Fin M, Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2) ≤
        Real.exp (-t_R * y) * (∑ r : Fin M, ‖a_R p r‖ ^ 2) + ∑ r ∈ L_set, ‖a_R p r‖ ^ 2 := by
      intro p
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin M => S.E r ≤ y)]
      have h1 : (∑ r ∈ L_set, Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2) ≤
          (∑ r ∈ L_set, Real.exp (-t_R * y) * ‖a_R p r‖ ^ 2) + ∑ r ∈ L_set, ‖a_R p r‖ ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r _ => ?_
        have hexp1 : Real.exp (-t_R * S.E r) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [hE_nn r]
        nlinarith [sq_nonneg ‖a_R p r‖, Real.exp_pos (-t_R * y)]
      have h2 : (∑ r ∈ Finset.univ.filter (fun r : Fin M => ¬ S.E r ≤ y),
          Real.exp (-t_R * S.E r) * ‖a_R p r‖ ^ 2) ≤
          ∑ r ∈ Finset.univ.filter (fun r : Fin M => ¬ S.E r ≤ y),
            Real.exp (-t_R * y) * ‖a_R p r‖ ^ 2 := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hgt : y < S.E r := not_le.mp (Finset.mem_filter.mp hr).2
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)
      have hGsplit : (∑ r : Fin M, Real.exp (-t_R * y) * ‖a_R p r‖ ^ 2) =
          (∑ r ∈ L_set, Real.exp (-t_R * y) * ‖a_R p r‖ ^ 2) +
          (∑ r ∈ Finset.univ.filter (fun r : Fin M => ¬ S.E r ≤ y),
            Real.exp (-t_R * y) * ‖a_R p r‖ ^ 2) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin M => S.E r ≤ y) _).symm
      rw [hGsplit]; linarith
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hinner p
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  rw [hTrD_re, hTrG_re]
  linarith

/-! ### Bridge 2: Direct Theorem 3.1 Boundary-Mixture Ratio Lemma (P792–804) -/

/-- Section 4.3 Lemma 4.4 (P792–804) Direct Theorem 3.1 Boundary-Mixture Ratio Bound:
given one common positive bulk patch probability `p_bulk > 0`, boundary-conditioned probabilities
`p_bdy b > 0` satisfying Theorem 3.1's comparison `|log(p_bdy b / p_bulk)| ≤ δ` (`0 ≤ δ ≤ 1/2`),
and any two normalized probability mixtures `w_cond, w_uncond` over boundaries `Bdy`:
1. Both mixtures `P_cond = ∑_b w_cond b * p_bdy b` and `P_uncond = ∑_b w_uncond b * p_bdy b`
 are strictly positive and satisfy `exp(-2δ) ≤ P_cond / P_uncond ≤ exp(2δ)`.
2. Consequently `|P_cond / P_uncond - 1| ≤ 4 δ` (matching `TorusCountSystem.cylinder_patch_revelation_bayes`
 directly from Theorem 3.1 without arbitrary array assumptions). -/
theorem sec4_boundary_mixture_ratio_of_ext {Bdy : Type*} [Fintype Bdy]
    (p_bulk δ : ℝ) (hp_bulk : 0 < p_bulk) (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (p_bdy w_cond w_uncond : Bdy → ℝ)
    (hp_pos : ∀ b, 0 < p_bdy b)
    (h_ext : ∀ b, |Real.log (p_bdy b / p_bulk)| ≤ δ)
    (hw1_nn : ∀ b, 0 ≤ w_cond b) (hw1_sum : (∑ b : Bdy, w_cond b) = 1)
    (hw2_nn : ∀ b, 0 ≤ w_uncond b) (hw2_sum : (∑ b : Bdy, w_uncond b) = 1) :
    let P_cond := ∑ b : Bdy, w_cond b * p_bdy b
    let P_uncond := ∑ b : Bdy, w_uncond b * p_bdy b
    0 < P_cond ∧ 0 < P_uncond ∧
    Real.exp (-2 * δ) ≤ P_cond / P_uncond ∧ P_cond / P_uncond ≤ Real.exp (2 * δ) ∧
    |P_cond / P_uncond - 1| ≤ 4 * δ := by
  intro P_cond P_uncond
  have hbounds : ∀ b : Bdy,
      p_bulk * Real.exp (-δ) ≤ p_bdy b ∧ p_bdy b ≤ p_bulk * Real.exp δ := by
    intro b
    have hlog := abs_le.mp (h_ext b)
    have hrat_pos : 0 < p_bdy b / p_bulk := div_pos (hp_pos b) hp_bulk
    constructor
    · have h1 := Real.exp_le_exp.mpr hlog.1
      rw [Real.exp_log hrat_pos] at h1
      have h2 := (le_div_iff₀ hp_bulk).mp h1
      linarith
    · have h1 := Real.exp_le_exp.mpr hlog.2
      rw [Real.exp_log hrat_pos] at h1
      have h2 := (div_le_iff₀ hp_bulk).mp h1
      linarith
  have hmix : ∀ w : Bdy → ℝ, (∀ b, 0 ≤ w b) → (∑ b : Bdy, w b) = 1 →
      p_bulk * Real.exp (-δ) ≤ (∑ b : Bdy, w b * p_bdy b) ∧
      (∑ b : Bdy, w b * p_bdy b) ≤ p_bulk * Real.exp δ := by
    intro w hwnn hwsum
    constructor
    · calc
        p_bulk * Real.exp (-δ) = (∑ b : Bdy, w b) * (p_bulk * Real.exp (-δ)) := by rw [hwsum, one_mul]
        _ = ∑ b : Bdy, w b * (p_bulk * Real.exp (-δ)) := Finset.sum_mul _ _ _
        _ ≤ ∑ b : Bdy, w b * p_bdy b :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hbounds b).1 (hwnn b)
    · calc
        (∑ b : Bdy, w b * p_bdy b)
            ≤ ∑ b : Bdy, w b * (p_bulk * Real.exp δ) :=
              Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hbounds b).2 (hwnn b)
        _ = (∑ b : Bdy, w b) * (p_bulk * Real.exp δ) := (Finset.sum_mul _ _ _).symm
        _ = p_bulk * Real.exp δ := by rw [hwsum, one_mul]
  have h1 := hmix w_cond hw1_nn hw1_sum
  have h2 := hmix w_uncond hw2_nn hw2_sum
  have hP1_pos : 0 < P_cond := lt_of_lt_of_le (mul_pos hp_bulk (Real.exp_pos _)) h1.1
  have hP2_pos : 0 < P_uncond := lt_of_lt_of_le (mul_pos hp_bulk (Real.exp_pos _)) h2.1
  have hrat_lo : Real.exp (-2 * δ) ≤ P_cond / P_uncond := by
    rw [le_div_iff₀ hP2_pos]
    have hmul : Real.exp (-2 * δ) * P_uncond ≤ Real.exp (-2 * δ) * (p_bulk * Real.exp δ) :=
      mul_le_mul_of_nonneg_left h2.2 (le_of_lt (Real.exp_pos _))
    have hsimp : Real.exp (-2 * δ) * (p_bulk * Real.exp δ) = p_bulk * Real.exp (-δ) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    linarith [h1.1]
  have hrat_hi : P_cond / P_uncond ≤ Real.exp (2 * δ) := by
    rw [div_le_iff₀ hP2_pos]
    have hmul : Real.exp (2 * δ) * (p_bulk * Real.exp (-δ)) ≤ Real.exp (2 * δ) * P_uncond :=
      mul_le_mul_of_nonneg_left h2.1 (le_of_lt (Real.exp_pos _))
    have hsimp : Real.exp (2 * δ) * (p_bulk * Real.exp (-δ)) = p_bulk * Real.exp δ := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    linarith [h1.2]
  have habs : |P_cond / P_uncond - 1| ≤ 4 * δ := by
    rw [abs_le]
    constructor
    · have hexp_lo : 1 - 2 * δ ≤ Real.exp (-2 * δ) := by
        linarith [Real.add_one_le_exp (-2 * δ)]
      linarith
    · have hx0 : 0 ≤ 2 * δ := by linarith
      have hx1 : 2 * δ ≤ 1 := by linarith
      have hexp_hi : Real.exp (2 * δ) ≤ 1 + 4 * δ := by
        have hconv := Real.exp_bound (x := 2 * δ) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1)
          (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one, Nat.cast_mul, Nat.cast_ofNat] at hconv
        have hup := (abs_le.mp hconv).2
        rw [abs_of_nonneg hx0] at hup
        have hnum : ((Nat.succ 2 : ℕ) : ℝ) / (((Nat.succ 1 : ℕ) : ℝ) * (1 * 1) * 2) = 3 / 4 := by
          norm_num
        rw [hnum] at hup
        have hsq : (2 * δ) ^ 2 ≤ 2 * δ := by nlinarith
        linarith
      linarith
  exact ⟨hP1_pos, hP2_pos, hrat_lo, hrat_hi, habs⟩

end IsingStableParticles.Proofs
