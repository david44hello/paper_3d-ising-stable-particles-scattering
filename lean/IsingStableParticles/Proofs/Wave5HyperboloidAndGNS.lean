-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs
public import IsingStableParticles.Proofs.SpectralScatteringCore
public import IsingStableParticles.Proofs.Wave4ScatteringAndOS

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### #86: 2D Cartesian Hyperboloid Källén–Lehmann Integral -/

/-- Section 5.3 Eq. `(5.3)` (`P1160–1175`): exact 2D Cartesian hyperboloid Fourier/Laplace
integral at zero spatial displacement on `ℝ × ℝ` via polar coordinates
(`integral_comp_polarCoord_symm` + `lintegral_comp_polarCoord_symm` + `#32`
`yukawa_radial_laplace_integral`), proving both Lebesgue integrability on `ℝ × ℝ` and
exact equality with `yukawaKernel r lam` for all `r > 0` and `lam > 0` (spectral
disintegration and analytic continuation are not part of this theorem). -/
theorem sec5_2d_hyperboloid_kallen_lehmann_integral_proof (r lam : ℝ) (hr : 0 < r) (hlam : 0 < lam) :
    MeasureTheory.Integrable
      (fun p : ℝ × ℝ =>
        Real.exp (-r * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) /
          ((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2))))
      MeasureTheory.volume ∧
    (∫ p : ℝ × ℝ,
      Real.exp (-r * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) /
        ((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)))) =
    yukawaKernel r lam := by
  let f : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-r * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) /
      ((2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)))
  have hf_nn : ∀ p : ℝ × ℝ, 0 ≤ f p := fun p => by
    dsimp [f]; positivity
  have hf_cont : Continuous f := by
    have hrad : Continuous (fun p : ℝ × ℝ => Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) :=
      Real.continuous_sqrt.comp
        (((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)))
    have hden_ne : ∀ p : ℝ × ℝ,
        (2 * Real.pi) ^ 2 * (2 * Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2)) ≠ 0 := fun p => by
      have hsq : 0 < Real.sqrt (lam ^ 2 + p.1 ^ 2 + p.2 ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    exact (Real.continuous_exp.comp (continuous_const.mul hrad)).div
      (continuous_const.mul (continuous_const.mul hrad)) hden_ne
  have hpolar_eq : ∀ q : ℝ × ℝ,
      q.1 * f (polarCoord.symm q) =
        (q.1 * Real.exp (-r * Real.sqrt (lam ^ 2 + q.1 ^ 2)) /
          (4 * Real.pi * Real.sqrt (lam ^ 2 + q.1 ^ 2))) * (1 / (2 * Real.pi)) := by
    intro q
    have htrig : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
      calc (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2
          = q.1 ^ 2 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
        _ = q.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = q.1 ^ 2 := mul_one _
    have hsum : lam ^ 2 + (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 =
        lam ^ 2 + q.1 ^ 2 := by linarith
    dsimp [f, polarCoord]
    rw [hsum]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq : Real.sqrt (lam ^ 2 + q.1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hpi, hsq]
    ring
  -- Part 1: Lebesgue integrability via `lintegral_comp_polarCoord_symm`
  have hf_int : MeasureTheory.Integrable f MeasureTheory.volume := by
    refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nn)]
    rw [← lintegral_comp_polarCoord_symm (fun p => ENNReal.ofReal (f p))]
    have hmaj_int_r : MeasureTheory.IntegrableOn
        (fun ρ : ℝ => Real.exp (-r * ρ)) (Set.Ioi 0) MeasureTheory.volume :=
      integrableOn_exp_mul_Ioi (by linarith : -r < 0) 0
    have hmaj_int_θ : MeasureTheory.IntegrableOn
        (fun _ : ℝ => (1 / (8 * Real.pi ^ 2) : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
        MeasureTheory.volume :=
      MeasureTheory.integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hmaj_int : MeasureTheory.IntegrableOn
        (fun q : ℝ × ℝ => Real.exp (-r * q.1) * (1 / (8 * Real.pi ^ 2)))
        polarCoord.target MeasureTheory.volume := by
      unfold MeasureTheory.IntegrableOn
      rw [polarCoord_target, MeasureTheory.Measure.volume_eq_prod,
        ← MeasureTheory.Measure.prod_restrict]
      exact hmaj_int_r.smul_prod hmaj_int_θ
    have hpt : ∀ q ∈ polarCoord.target,
        ENNReal.ofReal q.1 • ENNReal.ofReal (f (polarCoord.symm q)) ≤
          ENNReal.ofReal (Real.exp (-r * q.1) * (1 / (8 * Real.pi ^ 2))) := by
      intro q hq
      have hq1 : 0 < q.1 := hq.1
      rw [smul_eq_mul, ← ENNReal.ofReal_mul hq1.le]
      apply ENNReal.ofReal_le_ofReal
      rw [hpolar_eq q]
      have hsq_ge : q.1 ≤ Real.sqrt (lam ^ 2 + q.1 ^ 2) := by
        calc q.1 = Real.sqrt (q.1 ^ 2) := (Real.sqrt_sq hq1.le).symm
          _ ≤ Real.sqrt (lam ^ 2 + q.1 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg lam])
      have hsq_pos : 0 < Real.sqrt (lam ^ 2 + q.1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hexp_le : Real.exp (-r * Real.sqrt (lam ^ 2 + q.1 ^ 2)) ≤ Real.exp (-r * q.1) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hrat_le : q.1 / Real.sqrt (lam ^ 2 + q.1 ^ 2) ≤ 1 :=
        (div_le_one hsq_pos).mpr hsq_ge
      have hrew : (q.1 * Real.exp (-r * Real.sqrt (lam ^ 2 + q.1 ^ 2)) /
            (4 * Real.pi * Real.sqrt (lam ^ 2 + q.1 ^ 2))) * (1 / (2 * Real.pi)) =
          (q.1 / Real.sqrt (lam ^ 2 + q.1 ^ 2)) * Real.exp (-r * Real.sqrt (lam ^ 2 + q.1 ^ 2)) *
            (1 / (8 * Real.pi ^ 2)) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi, hsq_pos.ne']
        ring
      rw [hrew]
      have hprod_le : (q.1 / Real.sqrt (lam ^ 2 + q.1 ^ 2)) *
            Real.exp (-r * Real.sqrt (lam ^ 2 + q.1 ^ 2)) ≤ Real.exp (-r * q.1) := by
        calc (q.1 / Real.sqrt (lam ^ 2 + q.1 ^ 2)) *
              Real.exp (-r * Real.sqrt (lam ^ 2 + q.1 ^ 2))
            ≤ 1 * Real.exp (-r * q.1) :=
              mul_le_mul hrat_le hexp_le (Real.exp_pos _).le (by norm_num)
          _ = Real.exp (-r * q.1) := one_mul _
      exact mul_le_mul_of_nonneg_right hprod_le (by positivity)
    calc ∫⁻ q in polarCoord.target,
            ENNReal.ofReal q.1 • ENNReal.ofReal (f (polarCoord.symm q))
        ≤ ∫⁻ q in polarCoord.target,
            ENNReal.ofReal (Real.exp (-r * q.1) * (1 / (8 * Real.pi ^ 2))) :=
          MeasureTheory.setLIntegral_mono' polarCoord.open_target.measurableSet hpt
      _ < ⊤ := by
          have hfin := hmaj_int.hasFiniteIntegral
          rw [MeasureTheory.hasFiniteIntegral_iff_ofReal
            (Filter.Eventually.of_forall fun q => by positivity)] at hfin
          exact hfin
  -- Part 2: Exact evaluation via `integral_comp_polarCoord_symm` + `yukawa_radial_laplace_integral`
  refine ⟨hf_int, ?_⟩
  rw [← integral_comp_polarCoord_symm f]
  have hcongr : (∫ q in polarCoord.target, q.1 • f (polarCoord.symm q)) =
      ∫ q in polarCoord.target,
        (q.1 * Real.exp (-r * Real.sqrt (lam ^ 2 + q.1 ^ 2)) /
          (4 * Real.pi * Real.sqrt (lam ^ 2 + q.1 ^ 2))) * (1 / (2 * Real.pi)) :=
    MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet fun q _ => by
      simpa [smul_eq_mul] using hpolar_eq q
  rw [hcongr, polarCoord_target, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul
      (fun ρ : ℝ => ρ * Real.exp (-r * Real.sqrt (lam ^ 2 + ρ ^ 2)) /
        (4 * Real.pi * Real.sqrt (lam ^ 2 + ρ ^ 2)))
      (fun _ : ℝ => (1 / (2 * Real.pi) : ℝ))
      (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)]
  rw [yukawa_radial_laplace_integral r lam hr hlam]
  have hθ : (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 / (2 * Real.pi) : ℝ)) = 1 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [hθ, mul_one]

/-! ### #87: Concrete OS GNS Quotient & Hilbert-Space Completion -/

/-- Section 2.3 & 5.1 (`P306–318`): Concrete Osterwalder–Schrader GNS quotient and
Hilbert-space completion with strong time continuity.
Given any real vector space `A`, reflection-positive symmetric bilinear form `B`, and
`B`-symmetric time-shift semigroup `T` (`t ≥ 0`) with explicit per-vector time-uniform upper
bound `∀ x, ∃ M ≥ 0, ∀ t ≥ 0, B x (T t x) ≤ M`, constructs a complete real Hilbert space
`H_OS = UniformSpace.Completion (A, B)` (quotienting the null space `N = {x | B x x = 0}` and
completing), a dense `B`-preserving linear map `ι : A →ₗ[ℝ] H_OS` (isometric after quotienting
`N`; raw `ι` need not be injective when `B` is degenerate), and a self-adjoint contractive
positive semigroup `S : ℝ → (H_OS →L[ℝ] H_OS)` (`t ≥ 0`) intertwining `T`, with:
- same-rate spectral-gap norm sharpening `‖S t u‖ ≤ e^{-r t} ‖u‖` on `closure (ι '' D)` for
 every `r : ℝ` given per-vector `C_y e^{-r t}` decay on `D`, and
- full strong time continuity `ContinuousOn (fun t => S t u) (Set.Ici 0)` for every `u : H_OS`
 given weak right-continuity at `0` (`B y (T t y) → B y y` as `t ↓ 0`) on any subset `D₀ ⊆ A`
 with `closure (ι '' D₀) = Set.univ`. -/
theorem sec5_os_gns_quotient_hilbert_space_construction_proof :
    ∀ {A : Type} [AddCommGroup A] [Module ℝ A]
      (B : A → A → ℝ) (T : ℝ → A → A),
      (∀ x, 0 ≤ B x x) →
      (∀ x y, B x y = B y x) →
      (∀ x y z, B (x + y) z = B x z + B y z) →
      (∀ (c : ℝ) x y, B (c • x) y = c * B x y) →
      (∀ x, T 0 x = x) →
      (∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, T (s + t) x = T s (T t x)) →
      (∀ t, 0 ≤ t → ∀ x y, B (T t x) y = B x (T t y)) →
      (∀ x, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → B x (T t x) ≤ M) →
      ∃ (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
        (_ : CompleteSpace H_OS) (ι : A →ₗ[ℝ] H_OS) (S : ℝ → (H_OS →L[ℝ] H_OS)),
        DenseRange ι ∧
        (∀ x y : A, @inner ℝ H_OS _ (ι x) (ι y) = B x y) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x : A, S t (ι x) = ι (T t x)) ∧
        S 0 = ContinuousLinearMap.id ℝ H_OS ∧
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS,
          @inner ℝ H_OS _ (S t u) v = @inner ℝ H_OS _ u (S t v)) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S t u‖ ≤ ‖u‖) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S t u)) ∧
        (∀ (D : Set A) (r : ℝ),
          (∀ y ∈ D, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → B y (T t y) ≤ C * Real.exp (-r * t)) →
          ∀ u ∈ closure (ι '' D), ∀ t : ℝ, 0 ≤ t → ‖S t u‖ ≤ Real.exp (-r * t) * ‖u‖) ∧
        (∀ (D₀ : Set A),
          closure (ι '' D₀) = Set.univ →
          (∀ y ∈ D₀, Filter.Tendsto (fun t : ℝ => B y (T t y))
            (nhdsWithin 0 (Set.Ici 0)) (nhds (B y y))) →
          ∀ u : H_OS, ContinuousOn (fun t : ℝ => S t u) (Set.Ici 0)) := by
  intro A _ _ B T hB_pos hB_symm hB_add hB_smul hT_zero hT_add hT_symm hT_unif
  -- Step 1: Equip `A` with the pre-inner product space structure induced by `B`
  let coreB : PreInnerProductSpace.Core ℝ A :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => by simpa using (hB_symm x y).symm
      re_inner_nonneg := hB_pos
      add_left := hB_add
      smul_left := fun x y c => hB_smul c x y }
  let _ : SeminormedAddCommGroup A := InnerProductSpace.Core.toSeminormedAddCommGroup (c := coreB)
  let _ : InnerProductSpace ℝ A := InnerProductSpace.ofCore coreB
  -- Step 2: Construct `H_OS = UniformSpace.Completion A` (quotients null space `N` & completes)
  let H_OS : Type := UniformSpace.Completion A
  let ι : A →ₗ[ℝ] H_OS := (UniformSpace.Completion.toComplₗᵢ : A →ₗᵢ[ℝ] H_OS).toLinearMap
  have hι_dense : DenseRange ι := UniformSpace.Completion.denseRange_coe
  have hι_inner : ∀ x y : A, @inner ℝ H_OS _ (ι x) (ι y) = B x y := fun x y =>
    UniformSpace.Completion.inner_coe x y
  have hι_norm_sq : ∀ x : A, ‖ι x‖ ^ 2 = B x x := fun x => by
    rw [← real_inner_self_eq_norm_sq, hι_inner x x]
  -- Pull OS Cauchy–Schwarz, contraction, and sharpening from #80
  have h80 := sec2_os_gns_hilbert_and_semigroup_contraction_proof B
    hB_pos hB_symm hB_add hB_smul T hT_zero hT_add hT_symm
  -- Step 3: For each `t ≥ 0`, show `x ↦ ι (T t x)` is linear and contractive into `H_OS`
  have hB_add_r : ∀ x y z : A, B x (y + z) = B x y + B x z := fun x y z => by
    rw [hB_symm, hB_add, hB_symm y x, hB_symm z x]
  have hB_sub_l : ∀ x y z : A, B (x - y) z = B x z - B y z := fun x y z => by
    have hneg : B (-y) z = -B y z := by
      have h1 := hB_smul (-1 : ℝ) y z
      simpa using h1
    rw [sub_eq_add_neg, hB_add, hneg, sub_eq_add_neg]
  have hT_map_add : ∀ (t : ℝ), 0 ≤ t → ∀ x y : A, ι (T t (x + y)) = ι (T t x) + ι (T t y) := by
    intro t ht x y
    apply sub_eq_zero.mp
    rw [← map_add ι, ← map_sub ι]
    have hzero : ‖ι (T t (x + y) - (T t x + T t y))‖ ^ 2 = 0 := by
      rw [hι_norm_sq]
      set w : A := T t (x + y) - (T t x + T t y)
      rw [hB_sub_l, hB_add, hT_symm t ht (x + y) w, hT_symm t ht x w, hT_symm t ht y w,
        hB_add x y (T t w)]
      ring
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have hT_map_smul : ∀ (t : ℝ), 0 ≤ t → ∀ (c : ℝ) (x : A), ι (T t (c • x)) = c • ι (T t x) := by
    intro t ht c x
    apply sub_eq_zero.mp
    rw [← map_smul ι, ← map_sub ι]
    have hzero : ‖ι (T t (c • x) - c • T t x)‖ ^ 2 = 0 := by
      rw [hι_norm_sq]
      set w : A := T t (c • x) - c • T t x
      rw [hB_sub_l, hB_smul, hT_symm t ht (c • x) w, hT_symm t ht x w, hB_smul c x (T t w)]
      ring
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  let g_lin : ∀ (t : ℝ), 0 ≤ t → (A →ₗ[ℝ] H_OS) := fun t ht =>
    { toFun := fun x => ι (T t x)
      map_add' := hT_map_add t ht
      map_smul' := fun c x => hT_map_smul t ht c x }
  have hg_norm : ∀ (t : ℝ) (ht : 0 ≤ t) (x : A), ‖g_lin t ht x‖ ≤ 1 * ‖ι x‖ := by
    intro t ht x
    rw [one_mul]
    obtain ⟨M, hM_nn, hM_bd⟩ := hT_unif x
    have hcontr := (h80.2.2.1 x M hM_nn hM_bd t ht).2
    have hsq : ‖ι (T t x)‖ ^ 2 ≤ ‖ι x‖ ^ 2 := by
      rw [hι_norm_sq, hι_norm_sq]; exact hcontr
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt
  -- Step 4: Extend `g_lin t ht` to `S t : H_OS →L[ℝ] H_OS` via `LinearMap.extendOfNorm`
  let S : ℝ → (H_OS →L[ℝ] H_OS) := fun t =>
    if ht : 0 ≤ t then (g_lin t ht).extendOfNorm ι else ContinuousLinearMap.id ℝ H_OS
  have hS_intertwine : ∀ t : ℝ, 0 ≤ t → ∀ x : A, S t (ι x) = ι (T t x) := by
    intro t ht x
    dsimp [S]
    simp only [ht, ↓reduceDIte]
    exact LinearMap.extendOfNorm_eq hι_dense ⟨1, hg_norm t ht⟩ x
  have hS_zero : S 0 = ContinuousLinearMap.id ℝ H_OS := by
    ext u
    refine hι_dense.induction_on u ?_ ?_
    · exact isClosed_eq (S 0).continuous continuous_id
    · intro x
      simp [hS_intertwine 0 le_rfl x, hT_zero x]
  have hS_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t) := by
    intro s t hs ht
    ext u
    refine hι_dense.induction_on u ?_ ?_
    · exact isClosed_eq (S (s + t)).continuous ((S s).comp (S t)).continuous
    · intro x
      simp only [ContinuousLinearMap.comp_apply]
      rw [hS_intertwine (s + t) (add_nonneg hs ht) x, hS_intertwine t ht x,
        hS_intertwine s hs (T t x), hT_add s t hs ht x]
  have hS_selfadj : ∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS,
      @inner ℝ H_OS _ (S t u) v = @inner ℝ H_OS _ u (S t v) := by
    intro t ht u v
    refine hι_dense.induction_on u ?_ ?_
    · exact isClosed_eq
        (continuous_inner.comp ((S t).continuous.prodMk continuous_const))
        (continuous_inner.comp (continuous_id.prodMk continuous_const))
    · intro x
      refine hι_dense.induction_on v ?_ ?_
      · exact isClosed_eq
          (continuous_inner.comp (continuous_const.prodMk continuous_id))
          (continuous_inner.comp (continuous_const.prodMk (S t).continuous))
      · intro y
        rw [hS_intertwine t ht x, hS_intertwine t ht y, hι_inner, hι_inner, hT_symm t ht x y]
  have hS_contr : ∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S t u‖ ≤ ‖u‖ := by
    intro t ht u
    refine hι_dense.induction_on u ?_ ?_
    · exact isClosed_le (continuous_norm.comp (S t).continuous) continuous_norm
    · intro x
      rw [hS_intertwine t ht x]
      simpa [g_lin, one_mul] using hg_norm t ht x
  have hS_pos : ∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S t u) := by
    intro t ht u
    refine hι_dense.induction_on u ?_ ?_
    · exact isClosed_le continuous_const
        (continuous_inner.comp (continuous_id.prodMk (S t).continuous))
    · intro x
      rw [hS_intertwine t ht x, hι_inner]
      exact (h80.2.1 x t ht).1
  have hS_gap : ∀ (D : Set A) (r : ℝ),
      (∀ y ∈ D, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → B y (T t y) ≤ C * Real.exp (-r * t)) →
      ∀ u ∈ closure (ι '' D), ∀ t : ℝ, 0 ≤ t → ‖S t u‖ ≤ Real.exp (-r * t) * ‖u‖ := by
    intro D r hD u hu t ht
    have hclosed : IsClosed {w : H_OS | ‖S t w‖ ≤ Real.exp (-r * t) * ‖w‖} :=
      isClosed_le (continuous_norm.comp (S t).continuous)
        (continuous_const.mul continuous_norm)
    have hsub : ι '' D ⊆ {w : H_OS | ‖S t w‖ ≤ Real.exp (-r * t) * ‖w‖} := by
      rintro _ ⟨y, hyD, rfl⟩
      obtain ⟨C, hC_nn, hC_dec⟩ := hD y hyD
      have hsharp := (h80.2.2.2.1 y C r hC_nn hC_dec t ht).2
      have hsq : ‖S t (ι y)‖ ^ 2 ≤ (Real.exp (-r * t) * ‖ι y‖) ^ 2 := by
        rw [hS_intertwine t ht y, hι_norm_sq, mul_pow, hι_norm_sq,
          ← Real.exp_nat_mul]
        have hexp : (2 : ℕ) * (-r * t) = -2 * r * t := by push_cast; ring
        rw [hexp]
        linarith
      have hrhs_nn : 0 ≤ Real.exp (-r * t) * ‖ι y‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] at hrt
    exact closure_minimal hsub hclosed hu
  have hS_cont : ∀ (D₀ : Set A),
      closure (ι '' D₀) = Set.univ →
      (∀ y ∈ D₀, Filter.Tendsto (fun t : ℝ => B y (T t y))
        (nhdsWithin 0 (Set.Ici 0)) (nhds (B y y))) →
      ∀ u : H_OS, ContinuousOn (fun t : ℝ => S t u) (Set.Ici 0) := by
    intro D₀ hD₀_dense hD₀_wk
    -- Step A: Right-continuity at `0` on `ι '' D₀` via `‖S t (ι y) - ι y‖² ≤ 2 (B y y - B y (T t y))`
    have h0_D₀ : ∀ y ∈ D₀, Filter.Tendsto (fun t : ℝ => S t (ι y))
        (nhdsWithin 0 (Set.Ici 0)) (nhds (ι y)) := by
      intro y hy
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbd : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ici 0),
          ‖S t (ι y) - ι y‖ ≤ Real.sqrt (2 * (B y y - B y (T t y))) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
        have hcontr_y := hS_contr t ht (ι y)
        have hnorm_sq : ‖S t (ι y) - ι y‖ ^ 2 ≤ 2 * (B y y - B y (T t y)) := by
          rw [norm_sub_sq_real, hS_intertwine t ht y, hι_inner (T t y) y, hB_symm (T t y) y]
          have hsq1 : ‖ι (T t y)‖ ^ 2 ≤ ‖ι y‖ ^ 2 := by
            have h1 := hS_contr t ht (ι y)
            rw [hS_intertwine t ht y] at h1
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
          rw [hι_norm_sq y] at hsq1 ⊢
          linarith
        have hrt := Real.sqrt_le_sqrt hnorm_sq
        rwa [Real.sqrt_sq (norm_nonneg _)] at hrt
      have hlim0 : Filter.Tendsto (fun t : ℝ => Real.sqrt (2 * (B y y - B y (T t y))))
          (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
        have hsub : Filter.Tendsto (fun t : ℝ => 2 * (B y y - B y (T t y)))
            (nhdsWithin 0 (Set.Ici 0)) (nhds (2 * (B y y - B y y))) :=
          ((tendsto_const_nhds.sub (hD₀_wk y hy)).const_mul 2)
        have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsub
        simpa only [Function.comp_def, sub_self, mul_zero, Real.sqrt_zero] using hrt
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbd hlim0
    -- Step B: Right-continuity at `0` for every `u : H_OS` by density + contraction
    have h0_all : ∀ u : H_OS, Filter.Tendsto (fun t : ℝ => S t u)
        (nhdsWithin 0 (Set.Ici 0)) (nhds u) := by
      intro u
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hu_mem : u ∈ closure (ι '' D₀) := by rw [hD₀_dense]; trivial
      obtain ⟨v, hv_mem, hv_dist⟩ := Metric.mem_closure_iff.mp hu_mem (ε / 3) (by linarith)
      obtain ⟨y, hyD₀, rfl⟩ := hv_mem
      have hev_y := (Metric.tendsto_nhds.mp (h0_D₀ y hyD₀)) (ε / 3) (by linarith)
      filter_upwards [self_mem_nhdsWithin, hev_y] with t (ht : 0 ≤ t) hyt
      rw [dist_eq_norm] at hv_dist hyt ⊢
      have htri : ‖S t u - u‖ ≤ ‖S t (u - ι y)‖ + ‖S t (ι y) - ι y‖ + ‖ι y - u‖ := by
        have hsplit : S t u - u = S t (u - ι y) + (S t (ι y) - ι y) + (ι y - u) := by
          rw [map_sub]; abel
        rw [hsplit]
        exact le_trans (norm_add_le _ _) (add_le_add_left (norm_add_le _ _) _)
      have hc1 : ‖S t (u - ι y)‖ ≤ ‖u - ι y‖ := hS_contr t ht (u - ι y)
      have hsym : ‖ι y - u‖ = ‖u - ι y‖ := norm_sub_rev _ _
      linarith
    -- Step C: Continuity at every `t₀ ∈ Set.Ici 0` via `‖S t u - S t₀ u‖ ≤ ‖S |t - t₀| u - u‖`
    intro u t₀ ht₀
    change Filter.Tendsto (fun t : ℝ => S t u) (nhdsWithin t₀ (Set.Ici 0)) (nhds (S t₀ u))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd_abs : ∀ᶠ t : ℝ in nhdsWithin t₀ (Set.Ici 0),
        ‖S t u - S t₀ u‖ ≤ ‖S |t - t₀| u - u‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
      rcases le_total t₀ t with hle | hle
      · have hd : 0 ≤ t - t₀ := sub_nonneg.mpr hle
        rw [abs_of_nonneg hd]
        have hcomp : S t u - S t₀ u = S t₀ (S (t - t₀) u - u) := by
          have hadd : t₀ + (t - t₀) = t := by ring
          rw [map_sub, ← ContinuousLinearMap.comp_apply, ← hS_add t₀ (t - t₀) ht₀ hd, hadd]
        rw [hcomp]
        exact hS_contr t₀ ht₀ _
      · have hd : 0 ≤ t₀ - t := sub_nonneg.mpr hle
        have habs : |t - t₀| = t₀ - t := by rw [abs_sub_comm, abs_of_nonneg hd]
        rw [habs]
        have hcomp : S t u - S t₀ u = S t (u - S (t₀ - t) u) := by
          have hadd : t + (t₀ - t) = t₀ := by ring
          rw [map_sub, ← ContinuousLinearMap.comp_apply, ← hS_add t (t₀ - t) ht hd, hadd]
        rw [hcomp]
        calc ‖S t (u - S (t₀ - t) u)‖
            ≤ ‖u - S (t₀ - t) u‖ := hS_contr t ht _
          _ = ‖S (t₀ - t) u - u‖ := norm_sub_rev _ _
    have habs_to0 : Filter.Tendsto (fun t : ℝ => |t - t₀|)
        (nhdsWithin t₀ (Set.Ici 0)) (nhdsWithin 0 (Set.Ici 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun t => abs_nonneg _⟩
      have h1 : Filter.Tendsto (fun t : ℝ => |t - t₀|) (nhds t₀) (nhds |t₀ - t₀|) :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.tendsto
      simpa [sub_self] using h1.mono_left nhdsWithin_le_nhds
    have hlim0 : Filter.Tendsto (fun t : ℝ => ‖S |t - t₀| u - u‖)
        (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp (h0_all u)).comp habs_to0
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbd_abs hlim0
  exact ⟨H_OS, inferInstance, inferInstance, inferInstance, ι, S,
    hι_dense, hι_inner, hS_intertwine, hS_zero, hS_add, hS_selfadj, hS_contr, hS_pos,
    hS_gap, hS_cont⟩

/-! ### #88: Cook Isometry Uniqueness & Bosonic Symmetrized Kernel PSD -/

/-- Section 5.4 (Proposition 5.4, `P1293–1322`):
1. **Cook wave-operator linear isometry uniqueness** (for the same `cook` and same nontrivial
 filter `l`; does not equate incoming and outgoing wave operators) and orthogonality
 preservation on dense domains.
2. **Bosonic symmetrized `r`-particle inner product `bosonicSymInner`:** full `S_r × S_r`
 permutation invariance, Hermitian symmetry, diagonal real nonnegativity, AND **full kernel
 positive semidefiniteness** — for every finite family `ψ : Fin m → Fin r → H` and complex
 weights `c : Fin m → ℂ`, the Gram sum `∑ p, ∑ q, star (c p) * c q * bosonicSymInner (ψ p) (ψ q)`
 has nonnegative real part and zero imaginary part (proved by spanning all `m * r` vectors
 simultaneously with `stdOrthonormalBasis`). -/
theorem sec5_wightman_two_point_and_fock_isometry_uniqueness_proof :
    (∀ {DenseSub FockSpace PhysSpace : Type}
       [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
       [NormedAddCommGroup FockSpace] [InnerProductSpace ℂ FockSpace]
       [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
       (embed : DenseSub →ₗ[ℂ] FockSpace) (cook : ℝ → DenseSub → PhysSpace)
       (l : Filter ℝ) [l.NeBot] (W₁ W₂ : FockSpace →ₗᵢ[ℂ] PhysSpace),
       DenseRange embed →
       (∀ ψ : DenseSub, Filter.Tendsto (fun t => cook t ψ) l (nhds (W₁ (embed ψ)))) →
       (∀ ψ : DenseSub, Filter.Tendsto (fun t => cook t ψ) l (nhds (W₂ (embed ψ)))) →
       W₁ = W₂ ∧
       (∀ x y : FockSpace, @inner ℂ FockSpace _ x y = 0 →
         @inner ℂ PhysSpace _ (W₁ x) (W₁ y) = 0)) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       {r : ℕ} (ψ φ : Fin r → H),
       (∀ σ τ : Equiv.Perm (Fin r), bosonicSymInner (ψ ∘ σ) (φ ∘ τ) = bosonicSymInner ψ φ) ∧
       bosonicSymInner φ ψ = star (bosonicSymInner ψ φ) ∧
       0 ≤ (bosonicSymInner ψ ψ).re ∧
       (bosonicSymInner ψ ψ).im = 0) ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
       {m r : ℕ} (c : Fin m → ℂ) (ψ : Fin m → Fin r → H),
       0 ≤ (∑ p : Fin m, ∑ q : Fin m,
         star (c p) * c q * bosonicSymInner (ψ p) (ψ q)).re ∧
       (∑ p : Fin m, ∑ q : Fin m,
         star (c p) * c q * bosonicSymInner (ψ p) (ψ q)).im = 0) := by
  have hgram_psd : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      {m r : ℕ} (c : Fin m → ℂ) (ψ : Fin m → Fin r → H),
      0 ≤ (∑ p : Fin m, ∑ q : Fin m,
        star (c p) * c q * bosonicSymInner (ψ p) (ψ q)).re ∧
      (∑ p : Fin m, ∑ q : Fin m,
        star (c p) * c q * bosonicSymInner (ψ p) (ψ q)).im = 0 := by
    intro H _ _ m r c ψ
    let S : Submodule ℂ H := Submodule.span ℂ (Set.range fun pq : Fin m × Fin r => ψ pq.1 pq.2)
    have _ : FiniteDimensional ℂ S :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range fun pq : Fin m × Fin r => ψ pq.1 pq.2)
    let k : ℕ := Module.finrank ℂ S
    let b : OrthonormalBasis (Fin k) ℂ S := stdOrthonormalBasis ℂ S
    let e : Fin k → H := fun a => (b a : H)
    have hψ_mem : ∀ (p : Fin m) (i : Fin r), ψ p i ∈ S := fun p i =>
      Submodule.subset_span ⟨(p, i), rfl⟩
    let coord : Fin m → Fin r → Fin k → ℂ := fun p i a => @inner ℂ H _ (e a) (ψ p i)
    have hgram : ∀ (p q : Fin m) (i j : Fin r),
        @inner ℂ H _ (ψ p i) (ψ q j) = ∑ a : Fin k, star (coord p i a) * coord q j a := by
      intro p q i j
      have hψp : ψ p i = ∑ a : Fin k, coord p i a • e a := by
        have h := congrArg Subtype.val (b.sum_repr' ⟨ψ p i, hψ_mem p i⟩).symm
        simpa [e, coord] using h
      have hψq : ψ q j = ∑ a : Fin k, coord q j a • e a := by
        have h := congrArg Subtype.val (b.sum_repr' ⟨ψ q j, hψ_mem q j⟩).symm
        simpa [e, coord] using h
      have hortho : ∀ a₁ a₂ : Fin k, @inner ℂ H _ (e a₁) (e a₂) = if a₁ = a₂ then 1 else 0 := by
        intro a₁ a₂
        change @inner ℂ S _ (b a₁) (b a₂) = if a₁ = a₂ then 1 else 0
        rw [orthonormal_iff_ite.mp b.orthonormal]
      conv_lhs => rw [hψp, hψq]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [inner_sum]
      have hterm : ∀ a₂ : Fin k,
          @inner ℂ H _ (coord p i a₁ • e a₁) (coord q j a₂ • e a₂) =
            if a₂ = a₁ then star (coord p i a₁) * coord q j a₁ else 0 := fun a₂ => by
        rw [inner_smul_left, inner_smul_right, hortho a₁ a₂]
        by_cases h : a₁ = a₂
        · subst h; simp
        · have h' : a₂ ≠ a₁ := fun he => h he.symm
          simp [h, h']
      simp [hterm]
    -- Expand each `bosonicSymInner (ψ p) (ψ q)` into a sum over `α : Fin r → Fin k`
    let Z : (Fin r → Fin k) → Fin m → ℂ := fun α q =>
      c q * ∑ τ : Equiv.Perm (Fin r), ∏ i : Fin r, coord q (τ i) (α i)
    have hpair : ∀ p q : Fin m,
        star (c p) * c q *
          (∑ π : Equiv.Perm (Fin r), ∑ τ : Equiv.Perm (Fin r),
            ∏ i : Fin r, @inner ℂ H _ (ψ p (π i)) (ψ q (τ i))) =
        ∑ α : Fin r → Fin k, star (Z α p) * Z α q := by
      intro p q
      have hstep : ∀ π τ : Equiv.Perm (Fin r),
          (∏ i : Fin r, @inner ℂ H _ (ψ p (π i)) (ψ q (τ i))) =
            ∑ α : Fin r → Fin k,
              (∏ i : Fin r, star (coord p (π i) (α i))) * (∏ i : Fin r, coord q (τ i) (α i)) := by
        intro π τ
        simp_rw [hgram]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.prod_mul_distrib]
      simp_rw [hstep]
      have hsum_α : (∑ π : Equiv.Perm (Fin r), ∑ τ : Equiv.Perm (Fin r), ∑ α : Fin r → Fin k,
            (∏ i : Fin r, star (coord p (π i) (α i))) * (∏ i : Fin r, coord q (τ i) (α i))) =
          ∑ α : Fin r → Fin k,
            star (∑ π : Equiv.Perm (Fin r), ∏ i : Fin r, coord p (π i) (α i)) *
              (∑ τ : Equiv.Perm (Fin r), ∏ i : Fin r, coord q (τ i) (α i)) := by
        have hswap2 : (∑ x : Equiv.Perm (Fin r), ∑ y : Fin r → Fin k,
              ∑ z : Equiv.Perm (Fin r),
                (∏ i : Fin r, star (coord p (z i) (y i))) * (∏ i : Fin r, coord q (x i) (y i))) =
            ∑ y : Fin r → Fin k, ∑ z : Equiv.Perm (Fin r), ∑ x : Equiv.Perm (Fin r),
              (∏ i : Fin r, star (coord p (z i) (y i))) * (∏ i : Fin r, coord q (x i) (y i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
        calc (∑ π : Equiv.Perm (Fin r), ∑ τ : Equiv.Perm (Fin r), ∑ α : Fin r → Fin k,
                (∏ i : Fin r, star (coord p (π i) (α i))) * (∏ i : Fin r, coord q (τ i) (α i)))
            = ∑ τ : Equiv.Perm (Fin r), ∑ π : Equiv.Perm (Fin r), ∑ α : Fin r → Fin k,
                (∏ i : Fin r, star (coord p (π i) (α i))) * (∏ i : Fin r, coord q (τ i) (α i)) :=
              Finset.sum_comm
          _ = ∑ τ : Equiv.Perm (Fin r), ∑ α : Fin r → Fin k, ∑ π : Equiv.Perm (Fin r),
                (∏ i : Fin r, star (coord p (π i) (α i))) * (∏ i : Fin r, coord q (τ i) (α i)) :=
              Finset.sum_congr rfl fun τ _ => Finset.sum_comm
          _ = ∑ α : Fin r → Fin k, ∑ π : Equiv.Perm (Fin r), ∑ τ : Equiv.Perm (Fin r),
                (∏ i : Fin r, star (coord p (π i) (α i))) * (∏ i : Fin r, coord q (τ i) (α i)) := hswap2
          _ = ∑ α : Fin r → Fin k,
                star (∑ π : Equiv.Perm (Fin r), ∏ i : Fin r, coord p (π i) (α i)) *
                  (∑ τ : Equiv.Perm (Fin r), ∏ i : Fin r, coord q (τ i) (α i)) := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun π _ => ?_
              rw [Finset.mul_sum, star_prod]
      rw [hsum_α, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      dsimp [Z]
      rw [map_mul]
      ring
    have htotal : (∑ p : Fin m, ∑ q : Fin m,
          star (c p) * c q * bosonicSymInner (ψ p) (ψ q)) =
        ((1 / ((Nat.factorial r : ℝ) ^ 2 : ℝ) : ℝ) : ℂ) *
          ∑ α : Fin r → Fin k, star (∑ p : Fin m, Z α p) * (∑ q : Fin m, Z α q) := by
      have hfactor : (∑ p : Fin m, ∑ q : Fin m,
            star (c p) * c q * bosonicSymInner (ψ p) (ψ q)) =
          ((1 / ((Nat.factorial r : ℝ) ^ 2 : ℝ) : ℝ) : ℂ) *
            ∑ p : Fin m, ∑ q : Fin m, ∑ α : Fin r → Fin k, star (Z α p) * Z α q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← hpair p q]
        unfold bosonicSymInner
        ring
      rw [hfactor]
      congr 1
      have hswap2 : (∑ x : Fin m, ∑ y : Fin r → Fin k, ∑ z : Fin m, star (Z y z) * Z y x) =
          ∑ y : Fin r → Fin k, ∑ z : Fin m, ∑ x : Fin m, star (Z y z) * Z y x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
      calc (∑ p : Fin m, ∑ q : Fin m, ∑ α : Fin r → Fin k, star (Z α p) * Z α q)
          = ∑ q : Fin m, ∑ p : Fin m, ∑ α : Fin r → Fin k, star (Z α p) * Z α q := Finset.sum_comm
        _ = ∑ q : Fin m, ∑ α : Fin r → Fin k, ∑ p : Fin m, star (Z α p) * Z α q :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = ∑ α : Fin r → Fin k, ∑ p : Fin m, ∑ q : Fin m, star (Z α p) * Z α q := hswap2
        _ = ∑ α : Fin r → Fin k, star (∑ p : Fin m, Z α p) * (∑ q : Fin m, Z α q) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    rw [htotal]
    constructor
    · rw [Complex.re_ofReal_mul]
      refine mul_nonneg (by positivity) ?_
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun α _ => ?_
      set w : ℂ := ∑ q : Fin m, Z α q
      have hre : (star w * w).re = ‖w‖ ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hre]
      exact sq_nonneg _
    · rw [Complex.im_ofReal_mul, Complex.im_sum]
      have hsum0 : (∑ α : Fin r → Fin k,
          (star (∑ p : Fin m, Z α p) * ∑ q : Fin m, Z α q).im) = 0 := by
        refine Finset.sum_eq_zero fun α _ => ?_
        set w : ℂ := ∑ q : Fin m, Z α q
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
      rw [hsum0, mul_zero]
  refine ⟨?_, ?_, fun c ψ => hgram_psd c ψ⟩
  · -- Part 1: Cook isometry uniqueness & orthogonality preservation
    intro DenseSub FockSpace PhysSpace _ _ _ _ _ _ embed cook l _ W₁ W₂ hdense hlim₁ hlim₂
    refine ⟨?_, fun x y hxy => by rw [W₁.inner_map_map, hxy]⟩
    ext x
    refine hdense.induction_on x (isClosed_eq W₁.continuous W₂.continuous) ?_
    intro ψ
    exact tendsto_nhds_unique (hlim₁ ψ) (hlim₂ ψ)
  · -- Part 2: `bosonicSymInner` full `S_r × S_r` invariance, Hermitian symmetry, & diagonal nonnegativity
    intro H _ _ r ψ φ
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Full `S_r × S_r` permutation invariance
      intro σ τ
      unfold bosonicSymInner
      congr 1
      rw [← Equiv.sum_comp (Equiv.mulLeft σ⁻¹)]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    · -- Hermitian symmetry
      unfold bosonicSymInner
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm, map_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (inner_conj_symm (φ (π i)) (ψ (τ i))).symm
    · -- Diagonal real nonnegativity (1-term specialization of full Gram PSD)
      have h1 := (hgram_psd (m := 1) (fun _ => (1 : ℂ)) (fun _ => ψ)).1
      simpa using h1
    · -- Diagonal zero imaginary part (1-term specialization of full Gram PSD)
      have h2 := (hgram_psd (m := 1) (fun _ => (1 : ℂ)) (fun _ => ψ)).2
      simpa using h2

end IsingStableParticles.Proofs
