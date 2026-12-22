-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.PaperInterfaces
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
import IsingStableParticles.Proofs.SpectralScatteringCore
import IsingStableParticles.Proofs.Wave3SpectralAndIsing

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1, Step 2: moment growth and OS linear growth from Theorem F

1. **Kernel split.** The Euclidean distance dominates the product (sup) norm on `ℝ × ℝ × ℝ`, so
 `|x - y|^{-2Δ} ≤ ‖x - y‖^{-2Δ}` when `‖x - y‖ < 1` and `|x - y|^{-2Δ} ≤ 1` otherwise. The first
 piece is integrable in dimension three because `2Δ < 3`, and the convolution integral gives
 `I_cont |f| ≤ M_inf C_ball ∫ |f| + (∫ |f|)²`.
2. **Sub-Gaussian bound.** The log-Laplace bound at `t • f` and the quadratic homogeneity of
 `I_cont` give the centered moment generating function bound with `σ² = 2 C_proxy I_cont |f|`.
3. **Moments.** `sec5_subgaussian_lq_and_holder_schwinger_proof` supplies the `L^q` bound and the
 `j`-fold Hölder bound; `linear_growth_factorial_bound` converts it to the factorial form.
-/

public section

namespace IsingStableParticles.Proofs

open MeasureTheory
open scoped BigOperators

/-! ### The kernel split at distance one -/

/-- Local part of the kernel: `‖z‖^{-2Δ}` on the open unit ball, zero outside. -/
private noncomputable def nearKernel (Δ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (Set.Iio (1 : ℝ)).indicator (fun rad => rad ^ (-(2 * Δ))) ‖z‖

private lemma nearKernel_nonneg (Δ : ℝ) (z : ℝ × ℝ × ℝ) : 0 ≤ nearKernel Δ z :=
  Set.indicator_apply_nonneg fun _ => Real.rpow_nonneg (norm_nonneg z) _

private lemma nearKernel_integrable (Δ : ℝ) (hΔ : Δ < 3 / 4) :
    Integrable (nearKernel Δ) (volume : Measure (ℝ × ℝ × ℝ)) := by
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod
      ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure
  have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp
  unfold nearKernel
  rw [integrable_fun_norm_addHaar (volume : Measure (ℝ × ℝ × ℝ))
    (f := (Set.Iio (1 : ℝ)).indicator (fun rad => rad ^ (-(2 * Δ)))), hdim]
  have hbase : IntegrableOn (fun rad : ℝ => rad ^ (2 - 2 * Δ)) (Set.Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hind : IntegrableOn
      ((Set.Iio (1 : ℝ)).indicator (fun rad : ℝ => rad ^ (2 - 2 * Δ))) (Set.Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi]
    exact hbase
  refine hind.congr_fun (fun rad hrad => ?_) measurableSet_Ioi
  have hpos : (0 : ℝ) < rad := hrad
  by_cases hlt : rad < 1
  · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hlt), Set.indicator_of_mem (Set.mem_Iio.mpr hlt),
      smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hpos]
    congr 1
  · rw [Set.indicator_of_notMem (by simpa using hlt), Set.indicator_of_notMem (by simpa using hlt),
      smul_zero]

/-- The Euclidean length dominates the product norm on `ℝ × ℝ × ℝ`. -/
private lemma norm_le_euclidean (z : ℝ × ℝ × ℝ) :
    ‖z‖ ≤ Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2) := by
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le ?_ (max_le ?_ ?_) <;> rw [Real.norm_eq_abs] <;>
    refine Real.abs_le_sqrt ?_ <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2.1, sq_nonneg z.2.2]

/-- Pointwise split of the kernel at (product-norm) distance one. -/
private lemma kernel_split (Δ : ℝ) (hΔ : 0 < Δ) (z : ℝ × ℝ × ℝ) :
    (‖z‖ < 1 → (Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2)) ^ (-(2 * Δ)) ≤ nearKernel Δ z) ∧
    (1 ≤ ‖z‖ → (Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2)) ^ (-(2 * Δ)) ≤ 1) := by
  have hle := norm_le_euclidean z
  have hexp : -(2 * Δ) ≤ 0 := by linarith
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · unfold nearKernel
    rw [Set.indicator_of_mem (Set.mem_Iio.mpr hlt)]
    rcases (norm_nonneg z).eq_or_lt with h0 | hpos
    · have hz : z = 0 := norm_eq_zero.mp h0.symm
      subst hz
      simp
    · exact Real.rpow_le_rpow_of_nonpos hpos hle hexp
  · exact Real.rpow_le_one_of_one_le_of_nonpos (le_trans hge hle) hexp

/-- `I_cont |f| ≤ M_inf C_ball ∫ |f| + (∫ |f|)²`. -/
private lemma energy_le (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ : Δ < 3 / 4) (dens : ℝ × ℝ × ℝ → ℝ)
    (hint : Integrable dens volume) (hnn : ∀ x, 0 ≤ dens x) (M_inf : ℝ)
    (hbd : ∀ x, dens x ≤ M_inf) :
    (∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), dens p.1 * dens p.2 *
      (Real.sqrt ((p.1.1 - p.2.1) ^ 2 + (p.1.2.1 - p.2.2.1) ^ 2 + (p.1.2.2 - p.2.2.2) ^ 2)) ^
        (-(2 * Δ)) ∂volume) ≤
      M_inf * ((∫ x, dens x ∂volume) * ∫ z, nearKernel Δ z ∂volume) +
        (∫ x, dens x ∂volume) * ∫ x, dens x ∂volume := by
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod
      ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure
  have hker := nearKernel_integrable Δ hΔ
  have hconv : Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      dens p.2 * nearKernel Δ (p.1 - p.2)) (volume.prod volume) :=
    hint.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hker
  have hprod : Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => dens p.1 * dens p.2)
      (volume.prod volume) := hint.mul_prod hint
  have hconv_eq : (∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), dens p.2 * nearKernel Δ (p.1 - p.2)
      ∂(volume.prod volume)) = (∫ x, dens x ∂volume) * ∫ z, nearKernel Δ z ∂volume := by
    rw [integral_prod _ hconv]
    exact integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hint hker
  have hprod_eq : (∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), dens p.1 * dens p.2
      ∂(volume.prod volume)) = (∫ x, dens x ∂volume) * ∫ x, dens x ∂volume :=
    integral_prod_mul dens dens
  rw [← hconv_eq, ← hprod_eq, ← integral_const_mul, ← integral_add (hconv.const_mul M_inf) hprod,
    Measure.volume_eq_prod]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => ?_)
    ((hconv.const_mul M_inf).add hprod) (Filter.Eventually.of_forall fun p => ?_)
  · exact mul_nonneg (mul_nonneg (hnn _) (hnn _)) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  · have hsplit := kernel_split Δ hΔ0 (p.1 - p.2)
    simp only [Prod.fst_sub, Prod.snd_sub] at hsplit
    have h12 : 0 ≤ dens p.1 * dens p.2 := mul_nonneg (hnn _) (hnn _)
    have hnk := nearKernel_nonneg Δ (p.1 - p.2)
    dsimp only
    rcases lt_or_ge ‖p.1 - p.2‖ 1 with hlt | hge
    · have h1 := mul_le_mul_of_nonneg_left (hsplit.1 hlt) h12
      have h2 : dens p.1 * dens p.2 * nearKernel Δ (p.1 - p.2) ≤
          M_inf * (dens p.2 * nearKernel Δ (p.1 - p.2)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbd _) (mul_nonneg (hnn _) hnk)
      linarith
    · have h1 := mul_le_mul_of_nonneg_left (hsplit.2 hge) h12
      have hM : 0 ≤ M_inf := le_trans (hnn p.1) (hbd p.1)
      have h2 : 0 ≤ M_inf * (dens p.2 * nearKernel Δ (p.1 - p.2)) :=
        mul_nonneg hM (mul_nonneg (hnn _) hnk)
      linarith

/-! ### Step 2 -/

/-- **Section 5.1, Step 2 (Moment growth `(5.1)` and OS linear growth from Theorem F Part I).**
From the `(2.1)` log-Laplace bound, constant-mean identity, and exponential integrability of
`X_bar` in Part I of Theorem F (with `1/2 < Δ < 3/4` so `2Δ < 2`), proves:
1. the `L^q` bound (`q ≥ 2`): `‖X_bar f‖_{L^q} ≤ C * (∫ |f|) + C * √q * √(I_cont |f|)`;
2. splitting `|x - y|^{-2Δ}` at distance `1` bounds `√(I_cont |f|) ≤ C_sp * (∫ |f| + sup |f|)`;
3. the product OS linear-growth bound on every `j`-fold moment of `X_bar` with uniform constants
 independent of `j` (both `(C_1 * √(j + 1))^j` and `C_2^j * √(j!)`). -/
theorem sec5_step2_moment_growth_and_os_linear_growth_from_F_proof
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ) :
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    -- Part I clauses of Theorem F (word for word)
    (∀ f, AEMeasurable (X_bar f) P) →
    (∀ (a b : ℝ) (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      X_bar (a • f + b • g) =ᵐ[P] (fun ω => a * X_bar f ω + b * X_bar g ω)) →
    (∃ (C_proxy C_var c_mean : ℝ), 0 ≤ C_proxy ∧ 0 ≤ C_var ∧
      ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
        (∀ a : ℝ, MeasureTheory.Integrable
          (fun ω : ((ℝ × ℝ × ℝ) → ℝ) → ℝ => Real.exp (a * X_bar f ω)) P) ∧
        Real.log (∫ ω, Real.exp (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ∂P) ≤
          C_proxy * I_cont (fun x => |f x|) ∧
        (∫ ω, (X_bar f ω - ∫ ω', X_bar f ω' ∂P) ^ 2 ∂P) ≤
          C_var * ∫ x : ℝ × ℝ × ℝ, (f x) ^ 2 ∂MeasureTheory.volume ∧
        (∫ ω, X_bar f ω ∂P) = c_mean * ∫ x : ℝ × ℝ × ℝ, f x ∂MeasureTheory.volume) →
    -- Conclusion (Step 2)
    ∃ (C_q C_sp C_1 C_2 : ℝ), 0 < C_q ∧ 0 < C_sp ∧ 0 < C_1 ∧ 0 < C_2 ∧
      (∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (q : ℝ), 2 ≤ q →
        MeasureTheory.Integrable (fun ω => |X_bar f ω| ^ q) P ∧
        (∫ ω, |X_bar f ω| ^ q ∂P) ^ (1 / q) ≤
          C_q * (∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume) +
          C_q * Real.sqrt q * Real.sqrt (I_cont (fun x => |f x|))) ∧
      (∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (M_inf : ℝ),
        (∀ x : ℝ × ℝ × ℝ, |f x| ≤ M_inf) →
        Real.sqrt (I_cont (fun x => |f x|)) ≤
          C_sp * ((∫ x : ℝ × ℝ × ℝ, |f x| ∂MeasureTheory.volume) + M_inf)) ∧
      (∀ (j : ℕ) (f : Fin j → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (M_inf : Fin j → ℝ),
        (∀ i : Fin j, ∀ x : ℝ × ℝ × ℝ, |f i x| ≤ M_inf i) →
        MeasureTheory.Integrable (fun ω => ∏ i : Fin j, X_bar (f i) ω) P ∧
        |∫ ω, ∏ i : Fin j, X_bar (f i) ω ∂P| ≤
          (C_1 * Real.sqrt ((j : ℝ) + 1)) ^ j *
            ∏ i : Fin j, ((∫ x : ℝ × ℝ × ℝ, |f i x| ∂MeasureTheory.volume) + M_inf i) ∧
        |∫ ω, ∏ i : Fin j, X_bar (f i) ω ∂P| ≤
          C_2 ^ j * Real.sqrt (Nat.factorial j : ℝ) *
            ∏ i : Fin j, ((∫ x : ℝ × ℝ × ℝ, |f i x| ∂MeasureTheory.volume) + M_inf i)) := by
  intro K_cont I_cont hmeas hlin hpart
  obtain ⟨C_proxy, C_var, c_mean, hCp, _, hF⟩ := hpart
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod
      ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure
  have hΔ0 : 0 < Δ := by linarith [hΔ.1]
  -- basic facts on `∫ |f|` and `I_cont |f|`
  have hL1_nn : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, 0 ≤ ∫ x : ℝ × ℝ × ℝ, |f x| ∂volume :=
    fun f => integral_nonneg fun x => abs_nonneg _
  have hI_nn : ∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ, 0 ≤ I_cont (fun x => |f x|) := fun f =>
    integral_nonneg fun p => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hI_smul : ∀ (t : ℝ) (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      I_cont (fun x => |(t • f) x|) = t ^ 2 * I_cont (fun x => |f x|) := by
    intro t f
    change (∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
        |(t • f) p.1| * |(t • f) p.2| * K_cont p.1 p.2 ∂volume) =
      t ^ 2 * ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |f p.1| * |f p.2| * K_cont p.1 p.2 ∂volume
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [smul_apply,smul_eq_mul, abs_mul]
    rw [← sq_abs t]
    ring
  -- centered field, its scale, and the sub-Gaussian moment generating function bound
  let mean : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℝ := fun f => ∫ ω, X_bar f ω ∂P
  let scale : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℝ := fun f =>
    Real.sqrt (2 * C_proxy) * Real.sqrt (I_cont (fun x => |f x|))
  have hscale_nn : ∀ f, 0 ≤ scale f := fun f =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hscale_sq : ∀ f, scale f ^ 2 = 2 * C_proxy * I_cont (fun x => |f x|) := by
    intro f
    change (Real.sqrt (2 * C_proxy) * Real.sqrt (I_cont (fun x => |f x|))) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (hI_nn f)]
  have hcent_meas : ∀ f, AEStronglyMeasurable (fun ω => X_bar f ω - mean f) P := fun f =>
    ((hmeas f).sub_const (mean f)).aestronglyMeasurable
  have hmgf : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (t : ℝ),
      Integrable (fun ω => Real.exp (t * (X_bar f ω - mean f))) P ∧
      (∫ ω, Real.exp (t * (X_bar f ω - mean f)) ∂P) ≤
        Real.exp ((1 / 2 : ℝ) * scale f ^ 2 * t ^ 2) := by
    intro f t
    have hint : Integrable (fun ω => Real.exp (t * (X_bar f ω - mean f))) P := by
      refine (((hF f).1 t).const_mul (Real.exp (-(t * mean f)))).congr
        (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring
    have hae : X_bar (t • f) =ᵐ[P] fun ω => t * X_bar f ω := by
      have h := hlin t 0 f f
      simpa only [zero_smul, add_zero, zero_mul] using h
    have hmean : (∫ ω, X_bar (t • f) ω ∂P) = t * mean f := by
      rw [integral_congr_ae hae, integral_const_mul]
    have hexp_eq : (∫ ω, Real.exp (X_bar (t • f) ω - ∫ ω', X_bar (t • f) ω' ∂P) ∂P) =
        ∫ ω, Real.exp (t * (X_bar f ω - mean f)) ∂P := by
      rw [hmean]
      refine integral_congr_ae (hae.mono fun ω hω => ?_)
      dsimp only at hω ⊢
      rw [hω, mul_sub]
    have hlog := (hF (t • f)).2.1
    rw [hexp_eq, hI_smul t f] at hlog
    have hpos : 0 < ∫ ω, Real.exp (t * (X_bar f ω - mean f)) ∂P := integral_exp_pos hint
    refine ⟨hint, ?_⟩
    rw [← Real.log_le_iff_le_exp hpos, hscale_sq f]
    linarith
  have hmean_le : ∀ f, |mean f| ≤ |c_mean| * ∫ x : ℝ × ℝ × ℝ, |f x| ∂volume := by
    intro f
    change |∫ ω, X_bar f ω ∂P| ≤ _
    rw [(hF f).2.2.2, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (abs_nonneg _)
  -- constants
  set C_ball : ℝ := ∫ z, nearKernel Δ z ∂volume with hC_ball
  have hCb_nn : 0 ≤ C_ball := integral_nonneg fun z => nearKernel_nonneg Δ z
  set s_proxy : ℝ := Real.sqrt (2 * C_proxy) with hs_proxy
  have hs_nn : 0 ≤ s_proxy := Real.sqrt_nonneg _
  have hcm_nn : 0 ≤ |c_mean| := abs_nonneg _
  -- clause 2: the kernel split at distance one
  have hclause2 : ∀ (f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) (M_inf : ℝ),
      (∀ x : ℝ × ℝ × ℝ, |f x| ≤ M_inf) →
      Real.sqrt (I_cont (fun x => |f x|)) ≤
        (1 + C_ball) * ((∫ x : ℝ × ℝ × ℝ, |f x| ∂volume) + M_inf) := by
    intro f M_inf hbd
    have hM : 0 ≤ M_inf := le_trans (abs_nonneg _) (hbd 0)
    have hA := hL1_nn f
    have hE : I_cont (fun x => |f x|) ≤
        M_inf * ((∫ x : ℝ × ℝ × ℝ, |f x| ∂volume) * C_ball) +
          (∫ x : ℝ × ℝ × ℝ, |f x| ∂volume) * ∫ x : ℝ × ℝ × ℝ, |f x| ∂volume :=
      energy_le Δ hΔ0 hΔ.2 (fun x => |f x|) f.integrable.abs (fun x => abs_nonneg _) M_inf hbd
    refine Real.sqrt_le_iff.mpr ⟨by positivity, le_trans hE ?_⟩
    generalize (∫ x : ℝ × ℝ × ℝ, |f x| ∂volume) = A_one at hA ⊢
    have h1 : 0 ≤ A_one * M_inf := mul_nonneg hA hM
    have h2 : 0 ≤ A_one * M_inf * C_ball := mul_nonneg h1 hCb_nn
    have h3 : (A_one + M_inf) ^ 2 * (1 + C_ball) ≤ ((1 + C_ball) * (A_one + M_inf)) ^ 2 := by
      have h4 : 0 ≤ (A_one + M_inf) ^ 2 * (1 + C_ball) * C_ball := by positivity
      nlinarith
    have h5 : 0 ≤ (A_one ^ 2 + M_inf ^ 2) * C_ball := by positivity
    nlinarith [sq_nonneg M_inf]
  -- clause 3: the uniform Hölder constant
  set C_unif : ℝ := |c_mean| + s_proxy * (1 + C_ball) + 1 with hC_unif
  have hspb_nn : 0 ≤ s_proxy * (1 + C_ball) := mul_nonneg hs_nn (by linarith)
  have hCu_pos : 0 < C_unif := by linarith
  obtain ⟨C_fac, hCf_pos, hCf⟩ := linear_growth_factorial_bound (3 * C_unif) (by linarith)
  refine ⟨|c_mean| + 2 * s_proxy + 1, 1 + C_ball, 3 * C_unif, C_fac, by linarith, by linarith,
    by linarith, hCf_pos, ?_, hclause2, ?_⟩
  · -- clause 1
    intro f q hq
    have hsub := sec5_subgaussian_lq_and_holder_schwinger_proof.{0, 0}.1 P
      (fun ω => X_bar f ω - mean f) (scale f) (mean f) (hscale_nn f) (hcent_meas f) (hmgf f)
      q (by linarith)
    simp only [sub_add_cancel] at hsub
    refine ⟨hsub.2.2.1, le_trans hsub.2.2.2 ?_⟩
    have hA := hL1_nn f
    have hm := hmean_le f
    have hrt : 0 ≤ Real.sqrt q * Real.sqrt (I_cont (fun x => |f x|)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 : 2 * scale f * Real.sqrt q =
        2 * s_proxy * (Real.sqrt q * Real.sqrt (I_cont (fun x => |f x|))) := by
      change 2 * (s_proxy * Real.sqrt (I_cont (fun x => |f x|))) * Real.sqrt q = _
      ring
    have h2 : |c_mean| * (∫ x : ℝ × ℝ × ℝ, |f x| ∂volume) ≤
        (|c_mean| + 2 * s_proxy + 1) * ∫ x : ℝ × ℝ × ℝ, |f x| ∂volume :=
      mul_le_mul_of_nonneg_right (by linarith) hA
    have h3 : 2 * s_proxy * (Real.sqrt q * Real.sqrt (I_cont (fun x => |f x|))) ≤
        (|c_mean| + 2 * s_proxy + 1) * (Real.sqrt q * Real.sqrt (I_cont (fun x => |f x|))) :=
      mul_le_mul_of_nonneg_right (by linarith) hrt
    rw [h1, mul_assoc (|c_mean| + 2 * s_proxy + 1) (Real.sqrt q)]
    linarith
  · -- clause 3
    intro j f M_inf hbd
    have hM : ∀ i, 0 ≤ M_inf i := fun i => le_trans (abs_nonneg _) (hbd i 0)
    have hp_nn : ∀ i, 0 ≤ (∫ x : ℝ × ℝ × ℝ, |f i x| ∂volume) + M_inf i := fun i =>
      add_nonneg (hL1_nn (f i)) (hM i)
    have hhold := sec5_subgaussian_lq_and_holder_schwinger_proof.{0, 0}.2 P j
      (fun i ω => X_bar (f i) ω - mean (f i)) (fun i => mean (f i)) (fun i => scale (f i))
      (fun i => (∫ x : ℝ × ℝ × ℝ, |f i x| ∂volume) + M_inf i) C_unif hCu_pos.le hp_nn
      (fun i => hscale_nn (f i))
      (fun i => by
        refine le_trans (hmean_le (f i)) (mul_le_mul (by linarith) ?_ (hL1_nn (f i)) hCu_pos.le)
        linarith [hM i])
      (fun i => by
        refine le_trans (mul_le_mul_of_nonneg_left (hclause2 (f i) (M_inf i) (hbd i)) hs_nn) ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (hp_nn i))
      (fun i => hcent_meas (f i)) (fun i t => hmgf (f i) t)
    simp only [sub_add_cancel] at hhold
    exact ⟨hhold.1, hhold.2, le_trans hhold.2
      (mul_le_mul_of_nonneg_right (hCf j) (Finset.prod_nonneg fun i _ => hp_nn i))⟩

end IsingStableParticles.Proofs
