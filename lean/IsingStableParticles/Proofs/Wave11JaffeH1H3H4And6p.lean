-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.PaperInterfaces
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
import IsingStableParticles.Proofs.Wave6WickDescentAndResolvent
import IsingStableParticles.Proofs.Wave11Step2MomentGrowth

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1, Steps 2, 3', 4', 6': Jaffe hypotheses and the embedding `H_W → H_OS`

First theorem (`sec5_steps2_3p_4p_jaffe_hypotheses_from_F_proof`), from Part I of Theorem F:
1. **(H1)** The Step 2 theorem bounds moments by `∫ |f| + sup |f|`; a finite sum of Schwartz
 seminorms bounds that quantity (`jH1`).
2. **(H3)** For compactly supported tests the double sum is `‖ι G‖²` with
 `G ω = ∑ j, c j * exp (i ω (f j))` (`jH3_compact`). Smooth cutoffs and the variance and mean
 bounds give the general Schwartz case (`jH3`).
3. **(H4)** After a time shift, the truncated correlation is a matrix element of `S_semi (t - 2 c)`
 between cylinder vectors, one of them centered, so the gap bound applies (`jH4`).

Second theorem (`sec5_step6p_isometric_embedding_HW_into_HOS_and_nongaussian_proof`):
1. **Embedding.** Truncated ordered products are cylinder observables. Their images under `ι`
 converge in `H_OS`, and the limits have the same real Gram matrix as the vectors `p_ord L`,
 so the correspondence extends to an isometry (`jgram`, `jstep6_embedding`).
2. **Fourth cumulant.** A smooth time-slab partition splits `f`. The Wick identity holds on
 separated slab tuples, each slab has fourth moment `O(δ⁴)`, and the `O(M³)` coincident tuples
 contribute `O(δ)` (`jslab_energy`, `jslab_moment`, `jfourth_cumulant`).
-/

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators

/-! ### Shared notation -/

private abbrev JPt : Type := ℝ × ℝ × ℝ
private abbrev JOm : Type := (JPt → ℝ) → ℝ
private abbrev JTest (f : JPt → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
private abbrev JPos (f : JPt → ℝ) : Prop := JTest f ∧ tsupport f ⊆ {x : JPt | 0 < x.2.2}
private abbrev jrefl : JPt → JPt := fun x => (x.1, x.2.1, -x.2.2)
private abbrev jtrans : JPt → JPt → JPt := fun a x => (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
private abbrev JCyl : Set (JOm → ℂ) :=
  {G | ∃ (d : ℕ) (f : Fin d → JPt → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
    (∀ l, JPos (f l)) ∧ (∀ l, 0 ≤ K l) ∧
    (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
    ∀ ω, G ω = F (fun l => ω (f l))}

/-! ### Test functions under reflection and translation -/

private lemma jhaar : (volume : Measure JPt).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod
    ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure

private lemma jrefl_contDiff : ContDiff ℝ (⊤ : ℕ∞) jrefl := by
  unfold jrefl; fun_prop

private lemma jtrans_contDiff (a : JPt) : ContDiff ℝ (⊤ : ℕ∞) (jtrans a) := by
  unfold jtrans; fun_prop

private def jreflHomeo : JPt ≃ₜ JPt where
  toFun := jrefl
  invFun := jrefl
  left_inv x := by simp [jrefl]
  right_inv x := by simp [jrefl]
  continuous_toFun := jrefl_contDiff.continuous
  continuous_invFun := jrefl_contDiff.continuous

private def jtransHomeo (a : JPt) : JPt ≃ₜ JPt where
  toFun := jtrans a
  invFun := jtrans (-a)
  left_inv x := by simp [jtrans]
  right_inv x := by simp [jtrans]
  continuous_toFun := (jtrans_contDiff a).continuous
  continuous_invFun := (jtrans_contDiff (-a)).continuous

private lemma JTest.refl {f : JPt → ℝ} (hf : JTest f) : JTest (fun x => f (jrefl x)) :=
  ⟨hf.1.comp jrefl_contDiff, hf.2.comp_homeomorph jreflHomeo⟩

private lemma JTest.trans {f : JPt → ℝ} (hf : JTest f) (a : JPt) :
    JTest (fun x => f (jtrans a x)) :=
  ⟨hf.1.comp (jtrans_contDiff a), hf.2.comp_homeomorph (jtransHomeo a)⟩

private lemma jtsupport_trans (f : JPt → ℝ) (a : JPt) {x : JPt}
    (hx : x ∈ tsupport (fun x => f (jtrans a x))) : jtrans a x ∈ tsupport f :=
  tsupport_comp_subset_preimage f (jtrans_contDiff a).continuous hx

private lemma jtsupport_refl (f : JPt → ℝ) {x : JPt}
    (hx : x ∈ tsupport (fun x => f (jrefl x))) : jrefl x ∈ tsupport f :=
  tsupport_comp_subset_preimage f jrefl_contDiff.continuous hx

private lemma JPos.trans {f : JPt → ℝ} (hf : JPos f) (a : JPt) (ha : 0 ≤ a.2.2) :
    JPos (fun x => f (jtrans a x)) := by
  refine ⟨hf.1.trans a, fun x hx => ?_⟩
  have h1 : 0 < x.2.2 - a.2.2 := hf.2 (jtsupport_trans f a hx)
  change 0 < x.2.2
  linarith

/-! ### Cylinder observables -/

private lemma jcyl_const (c : ℂ) : (fun _ => c) ∈ JCyl :=
  ⟨0, fun _ _ => 0, fun _ => c, fun _ => 0, fun l => l.elim0, fun l => l.elim0,
    fun x y => by simp, fun _ => rfl⟩

private lemma jcyl_trans {G : JOm → ℂ} (hG : G ∈ JCyl) (a : JPt) (ha : 0 ≤ a.2.2) :
    (fun ω : JOm => G (fun f => ω (fun x => f (jtrans a x)))) ∈ JCyl := by
  obtain ⟨d, f, F, K, hf, hK, hF, hG⟩ := hG
  exact ⟨d, fun l x => f l (jtrans a x), F, K, fun l => (hf l).trans a ha, hK, hF,
    fun ω => hG _⟩

private lemma jcyl_const_mul {G : JOm → ℂ} (hG : G ∈ JCyl) (c : ℂ) :
    (fun ω : JOm => c * G ω) ∈ JCyl := by
  obtain ⟨d, f, F, K, hf, hK, hF, hG⟩ := hG
  refine ⟨d, f, fun x => c * F x, fun l => ‖c‖ * K l, hf,
    fun l => mul_nonneg (norm_nonneg _) (hK l), fun x y => ?_, fun ω => congrArg (c * ·) (hG ω)⟩
  rw [← mul_sub, norm_mul]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hF x y) (norm_nonneg _)

private lemma jcyl_single {f : JPt → ℝ} (hf : JPos f) (h : ℝ → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hh : ∀ x y, ‖h x - h y‖ ≤ K * |x - y|) : (fun ω : JOm => h (ω f)) ∈ JCyl :=
  ⟨1, fun _ => f, fun x => h (x 0), fun _ => K, fun _ => hf, fun _ => hK,
    fun x y => by simpa using hh (x 0) (y 0), fun _ => rfl⟩

private lemma jcyl_measurable {G : JOm → ℂ} (hG : G ∈ JCyl) : Measurable G := by
  obtain ⟨d, f, F, K, _, hK, hF, hG⟩ := hG
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => hF y x) ?_
    have : Continuous fun y : Fin d → ℝ => ∑ l : Fin d, K l * |y l - x l| := by fun_prop
    simpa using this.tendsto x
  have : G = fun ω => F (fun l => ω (f l)) := funext hG
  rw [this]
  exact hcont.measurable.comp (Measurable.of_eval fun l => measurable_pi_apply (f l))

private lemma jexp_lipschitz (s : ℝ) (hs : |s| = 1) (x y : ℝ) :
    ‖Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) - Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))‖ ≤
      |x - y| := by
  have h1 : Complex.exp (Complex.I * ((s * x : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((s * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast; ring
  rw [h1, norm_mul, mul_comm Complex.I ((s * y : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, hs, one_mul]

private lemma jnorm_exp_I (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma jstar_exp_I (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp

/-! ### Moments of the coordinate field on compactly supported tests -/

private lemma jeval_ae {P : Measure JOm} {X : SchwartzMap JPt ℝ → JOm → ℝ}
    (hcs : ∀ f : SchwartzMap JPt ℝ, HasCompactSupport (f : JPt → ℝ) →
      X f =ᵐ[P] (fun ω => ω f)) {f : JPt → ℝ} (hf : JTest f) :
    X (hf.2.toSchwartzMap hf.1) =ᵐ[P] fun ω => ω f :=
  hcs (hf.2.toSchwartzMap hf.1) hf.2

private lemma jeval_memLp {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ}
    (hcs : ∀ f : SchwartzMap JPt ℝ, HasCompactSupport (f : JPt → ℝ) →
      X f =ᵐ[P] (fun ω => ω f))
    (hexp : ∀ (f : SchwartzMap JPt ℝ) (a : ℝ), Integrable (fun ω => Real.exp (a * X f ω)) P)
    {f : JPt → ℝ} (hf : JTest f) (p : NNReal) :
    MemLp (fun ω : JOm => ω f) (p : ENNReal) P := by
  refine ProbabilityTheory.memLp_of_mem_interior_integrableExpSet ?_ p
  have : ProbabilityTheory.integrableExpSet (fun ω : JOm => ω f) P = Set.univ := by
    refine Set.eq_univ_of_forall fun a => ?_
    refine (hexp (hf.2.toSchwartzMap hf.1) a).congr ?_
    filter_upwards [jeval_ae hcs hf] with ω hω
    rw [hω]
  rw [this, interior_univ]
  trivial

private lemma jeval_prod_memLp {P : Measure JOm} [IsProbabilityMeasure P]
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal,
      MemLp (fun ω : JOm => ω f) (p : ENNReal) P) (l : List (JPt → ℝ)) :
    (∀ f ∈ l, JTest f) → ∀ p : NNReal,
      MemLp (fun ω : JOm => (l.map (fun f => ω f)).prod) (p : ENNReal) P := by
  induction l with
  | nil => intro _ p; simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : JOm => (1 : ℝ)) p P)
  | cons f l ih =>
    intro hl p
    have h1 := hev f (hl f (by simp)) (2 * p)
    have h2 := ih (fun g hg => hl g (by simp [hg])) (2 * p)
    have : ENNReal.HolderTriple ((2 * p : NNReal) : ENNReal) ((2 * p : NNReal) : ENNReal) p := by
      refine ⟨?_⟩
      push_cast
      rw [ENNReal.mul_inv (by simp) (by simp), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    have h3 := h2.mul (r := (p : ENNReal)) h1
    have h4 : (fun ω : JOm => ((f :: l).map (fun g => ω g)).prod) =
        (fun ω : JOm => (l.map (fun g => ω g)).prod) * fun ω : JOm => ω f := by
      funext ω
      simp [mul_comm]
    rw [h4]
    exact h3

/-! ### The characteristic functional on Schwartz functions -/

private noncomputable abbrev jL (P : Measure JOm) (X : SchwartzMap JPt ℝ → JOm → ℝ)
    (f : SchwartzMap JPt ℝ) : ℂ := ∫ ω, Complex.exp (Complex.I * (X f ω : ℂ)) ∂P

private lemma jmp_integral {P : Measure JOm} {φ : JOm → JOm} (hφ : MeasurePreserving φ P P)
    {F : JOm → ℂ} (hF : Measurable F) : ∫ ω, F (φ ω) ∂P = ∫ ω, F ω ∂P := by
  have h := integral_map (μ := P) hφ.measurable.aemeasurable (f := F) hF.aestronglyMeasurable
  rw [hφ.map_eq] at h
  exact h.symm

private lemma jadd_ae {P : Measure JOm} {X : SchwartzMap JPt ℝ → JOm → ℝ}
    (hlin : ∀ (a b : ℝ) (f g : SchwartzMap JPt ℝ),
      X (a • f + b • g) =ᵐ[P] (fun ω => a * X f ω + b * X g ω)) (f g : SchwartzMap JPt ℝ) :
    X (f + g) =ᵐ[P] fun ω => X f ω + X g ω := by
  simpa using hlin 1 1 f g

private lemma jsub_ae {P : Measure JOm} {X : SchwartzMap JPt ℝ → JOm → ℝ}
    (hlin : ∀ (a b : ℝ) (f g : SchwartzMap JPt ℝ),
      X (a • f + b • g) =ᵐ[P] (fun ω => a * X f ω + b * X g ω)) (f g : SchwartzMap JPt ℝ) :
    X (f - g) =ᵐ[P] fun ω => X f ω - X g ω := by
  have h := hlin 1 (-1) f g
  have h1 : (1 : ℝ) • f + (-1 : ℝ) • g = f - g := by rw [one_smul, neg_one_smul, sub_eq_add_neg]
  rw [h1] at h
  filter_upwards [h] with ω hω
  rw [hω]; ring

private lemma jexp_integrable {P : Measure JOm} [IsProbabilityMeasure P] {u : JOm → ℝ}
    (hu : AEMeasurable u P) : Integrable (fun ω => Complex.exp (Complex.I * (u ω : ℂ))) P := by
  refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => (jnorm_exp_I _).le)
  exact (Complex.continuous_exp.measurable.comp_aemeasurable
    ((Complex.measurable_ofReal.comp_aemeasurable hu).const_mul Complex.I)).aestronglyMeasurable

private lemma jL_sub_le {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ} (hmeas : ∀ f, AEMeasurable (X f) P)
    (hlin : ∀ (a b : ℝ) (f g : SchwartzMap JPt ℝ),
      X (a • f + b • g) =ᵐ[P] (fun ω => a * X f ω + b * X g ω))
    (hint : ∀ f, Integrable (X f) P) (f g : SchwartzMap JPt ℝ) :
    ‖jL P X f - jL P X g‖ ≤ ∫ ω, |X (f - g) ω| ∂P := by
  rw [jL, jL, ← integral_sub (jexp_integrable (hmeas f)) (jexp_integrable (hmeas g))]
  refine norm_integral_le_of_norm_le (hint (f - g)).abs ?_
  filter_upwards [jsub_ae hlin f g] with ω hω
  rw [hω]
  simpa using jexp_lipschitz 1 (by simp) (X f ω) (X g ω)

private lemma jL_one_le {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ} (f : SchwartzMap JPt ℝ) : ‖jL P X f‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1)
    (Eventually.of_forall fun ω => (jnorm_exp_I _).le)).trans ?_
  simp

private lemma jX_memLp {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ}
    (hexp : ∀ (f : SchwartzMap JPt ℝ) (a : ℝ), Integrable (fun ω => Real.exp (a * X f ω)) P)
    (f : SchwartzMap JPt ℝ) (p : NNReal) : MemLp (X f) (p : ENNReal) P := by
  refine ProbabilityTheory.memLp_of_mem_interior_integrableExpSet ?_ p
  have : ProbabilityTheory.integrableExpSet (X f) P = Set.univ :=
    Set.eq_univ_of_forall fun a => hexp f a
  rw [this, interior_univ]
  trivial

private lemma jabs_integral_le {P : Measure JOm} [IsProbabilityMeasure P]
    {Y : JOm → ℝ} (hY : MemLp Y 2 P) : ∫ ω, |Y ω| ∂P ≤ Real.sqrt (∫ ω, (Y ω) ^ 2 ∂P) := by
  have h1 : Integrable (fun ω => |Y ω|) P := (hY.integrable (by norm_num)).abs
  have h2 : Integrable (fun ω => (Y ω) ^ 2) P := hY.integrable_sq
  refine Real.le_sqrt_of_sq_le ?_
  set a := ∫ ω, |Y ω| ∂P with ha
  have h3 : 0 ≤ ∫ ω, (|Y ω| - a) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h4 : ∫ ω, (|Y ω| - a) ^ 2 ∂P = (∫ ω, (Y ω) ^ 2 ∂P) - 2 * a * a + a ^ 2 := by
    have h5 : (fun ω => (|Y ω| - a) ^ 2) = fun ω => ((Y ω) ^ 2 - 2 * a * |Y ω|) + a ^ 2 := by
      funext ω; rw [← sq_abs (Y ω)]; ring
    have h6 : Integrable (fun ω => (Y ω) ^ 2 - 2 * a * |Y ω|) P := h2.sub (h1.const_mul _)
    rw [h5, integral_add h6 (integrable_const _), integral_sub h2 (h1.const_mul _),
      integral_const_mul]
    simp [ha]
  rw [h4] at h3
  linarith

private lemma jX_abs_le {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ} {Cv cm : ℝ}
    (hexp : ∀ (f : SchwartzMap JPt ℝ) (a : ℝ), Integrable (fun ω => Real.exp (a * X f ω)) P)
    (hvar : ∀ f : SchwartzMap JPt ℝ, (∫ ω, (X f ω - ∫ ω', X f ω' ∂P) ^ 2 ∂P) ≤
      Cv * ∫ x : JPt, (f x) ^ 2 ∂volume)
    (hmean : ∀ f : SchwartzMap JPt ℝ, (∫ ω, X f ω ∂P) = cm * ∫ x : JPt, f x ∂volume)
    (f : SchwartzMap JPt ℝ) :
    ∫ ω, |X f ω| ∂P ≤ Real.sqrt (Cv * ∫ x : JPt, (f x) ^ 2 ∂volume) +
      |cm * ∫ x : JPt, f x ∂volume| := by
  have hm2 : MemLp (X f) 2 P := by simpa using jX_memLp hexp f 2
  have hYm : MemLp (fun ω => X f ω - ∫ ω', X f ω' ∂P) 2 P := hm2.sub (memLp_const _)
  have h1 := (jabs_integral_le hYm).trans (Real.sqrt_le_sqrt (hvar f))
  have h2 : ∫ ω, |X f ω| ∂P ≤
      ∫ ω, (|X f ω - ∫ ω', X f ω' ∂P| + |∫ ω', X f ω' ∂P|) ∂P := by
    refine integral_mono (hm2.integrable (by norm_num)).abs
      ((hYm.integrable (by norm_num)).abs.add (integrable_const _)) fun ω => ?_
    simpa using abs_add_le (X f ω - ∫ ω', X f ω' ∂P) (∫ ω', X f ω' ∂P)
  rw [integral_add (hYm.integrable (by norm_num)).abs (integrable_const _)] at h2
  rw [← hmean f]
  simp only [integral_const, probReal_univ, one_smul] at h2
  linarith

/-! ### (H3): exponential reflection positivity -/

private lemma jH3_compact {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (JOm → ℂ) → H}
    (hcs : ∀ f : SchwartzMap JPt ℝ, HasCompactSupport (f : JPt → ℝ) →
      X f =ᵐ[P] (fun ω => ω f))
    (hlin : ∀ (a b : ℝ) (f g : SchwartzMap JPt ℝ),
      X (a • f + b • g) =ᵐ[P] (fun ω => a * X f ω + b * X g ω))
    (hinner : ∀ G ∈ JCyl, ∀ G' ∈ JCyl, @inner ℝ H _ (ι G) (ι G') =
      (∫ ω : JOm, star (G (fun f => ω (fun x => f (jrefl x)))) * G' ω ∂P).re)
    (n : ℕ) (f f_refl : Fin n → SchwartzMap JPt ℝ) (c : Fin n → ℂ)
    (hf : ∀ i, JPos (f i)) (hrefl : ∀ i x, f_refl i x = f i (jrefl x)) :
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * jL P X (f j - f_refl i)).re := by
  let G : JOm → ℂ := fun ω => ∑ j : Fin n, c j * Complex.exp (Complex.I * (ω (f j) : ℂ))
  have hG : G ∈ JCyl := by
    refine ⟨n, fun j => f j, fun x => ∑ j : Fin n, c j * Complex.exp (Complex.I * (x j : ℂ)),
      fun j => ‖c j‖, hf, fun j => norm_nonneg _, fun x y => ?_, fun ω => rfl⟩
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa using jexp_lipschitz 1 (by simp) (x j) (y j)
  have hterm : ∀ i j, jL P X (f j - f_refl i) = ∫ ω : JOm,
      star (Complex.exp (Complex.I * (ω (fun x => f i (jrefl x)) : ℂ))) *
        Complex.exp (Complex.I * (ω (f j) : ℂ)) ∂P := by
    intro i j
    have hfr : ((f_refl i : SchwartzMap JPt ℝ) : JPt → ℝ) = fun x => f i (jrefl x) :=
      funext (hrefl i)
    have hc : HasCompactSupport ((f_refl i : SchwartzMap JPt ℝ) : JPt → ℝ) := by
      rw [hfr]; exact (hf i).1.refl.2
    refine integral_congr_ae ?_
    filter_upwards [jsub_ae hlin (f j) (f_refl i), hcs _ (hf j).1.2, hcs _ hc] with ω h1 h2 h3
    rw [h1, h2, h3, hfr, jstar_exp_I, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have hint : ∀ i j, Integrable (fun ω : JOm => star (c i) * c j *
      (star (Complex.exp (Complex.I * (ω (fun x => f i (jrefl x)) : ℂ))) *
        Complex.exp (Complex.I * (ω (f j) : ℂ)))) P := by
    intro i j
    refine Integrable.const_mul ?_ _
    have h1 : (fun ω : JOm => star (Complex.exp (Complex.I * (ω (fun x => f i (jrefl x)) : ℂ))) *
        Complex.exp (Complex.I * (ω (f j) : ℂ))) = fun ω : JOm =>
        Complex.exp (Complex.I * ((ω (f j) - ω (fun x => f i (jrefl x)) : ℝ) : ℂ)) := by
      funext ω
      rw [jstar_exp_I, ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [h1]
    exact jexp_integrable (((measurable_pi_apply (f j : JPt → ℝ)).sub
      (measurable_pi_apply (fun x => f i (jrefl x)))).aemeasurable)
  have hkey : ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * jL P X (f j - f_refl i) =
      ∫ ω : JOm, star (G (fun f => ω (fun x => f (jrefl x)))) * G ω ∂P := by
    simp_rw [hterm, ← integral_const_mul]
    simp_rw [← integral_finsetSum Finset.univ fun j _ => hint _ j]
    rw [← integral_finsetSum Finset.univ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [G]
    rw [star_sum, Finset.sum_mul_sum]
    simp only [star_mul']
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hkey, ← hinner G hG G hG]
  exact real_inner_self_nonneg

private lemma jcutoff : ∃ χ : ℕ → JPt → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n)) ∧
    (∀ n, HasCompactSupport (χ n)) ∧ (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
    ∀ x, ∀ᶠ n in atTop, χ n x = 1 := by
  let b : ℕ → ContDiffBump (0 : JPt) := fun n =>
    { rIn := n + 1, rOut := n + 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  refine ⟨fun n => b n, fun n => (b n).contDiff, fun n => (b n).hasCompactSupport,
    fun n x => ⟨(b n).nonneg, (b n).le_one⟩, fun x => ?_⟩
  filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
  refine (b n).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff]
  have : (Nat.ceil ‖x‖ : ℝ) ≤ n := by exact_mod_cast hn
  change ‖x‖ ≤ (n : ℝ) + 1
  linarith [Nat.le_ceil ‖x‖]

private lemma jL_tendsto {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ} {Cv cm : ℝ} (hmeas : ∀ f, AEMeasurable (X f) P)
    (hlin : ∀ (a b : ℝ) (f g : SchwartzMap JPt ℝ),
      X (a • f + b • g) =ᵐ[P] (fun ω => a * X f ω + b * X g ω))
    (hexp : ∀ (f : SchwartzMap JPt ℝ) (a : ℝ), Integrable (fun ω => Real.exp (a * X f ω)) P)
    (hvar : ∀ f : SchwartzMap JPt ℝ, (∫ ω, (X f ω - ∫ ω', X f ω' ∂P) ^ 2 ∂P) ≤
      Cv * ∫ x : JPt, (f x) ^ 2 ∂volume)
    (hmean : ∀ f : SchwartzMap JPt ℝ, (∫ ω, X f ω ∂P) = cm * ∫ x : JPt, f x ∂volume)
    (h : SchwartzMap JPt ℝ) (hs : ℕ → SchwartzMap JPt ℝ) (B : JPt → ℝ)
    (hB1 : Integrable B volume) (hB2 : Integrable (fun x => (B x) ^ 2) volume)
    (hbd : ∀ n x, |hs n x - h x| ≤ B x) (hlim : ∀ x, ∀ᶠ n in atTop, hs n x = h x) :
    Tendsto (fun n => jL P X (hs n)) atTop (𝓝 (jL P X h)) := by
  have hint : ∀ f, Integrable (X f) P := fun f => by
    simpa using (jX_memLp hexp f 1).integrable (by simp)
  have h1 : Tendsto (fun n => ∫ x : JPt, (hs n - h) x ∂volume) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := (volume : Measure JPt))
      (F := fun n x => (hs n - h) x) (f := fun _ => (0 : ℝ)) B
      (fun n => (hs n - h).continuous.aestronglyMeasurable) hB1
      (fun n => Eventually.of_forall fun x => by simpa using hbd n x)
      (Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlim x] with n hn
        simp [hn])
    simpa using this
  have h2 : Tendsto (fun n => ∫ x : JPt, ((hs n - h) x) ^ 2 ∂volume) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := (volume : Measure JPt))
      (F := fun n x => ((hs n - h) x) ^ 2) (f := fun _ => (0 : ℝ)) (fun x => (B x) ^ 2)
      (fun n => ((hs n - h).continuous.pow 2).aestronglyMeasurable) hB2
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hbd n x) 2)
      (Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlim x] with n hn
        simp [hn])
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    (jL_sub_le hmeas hlin hint (hs n) h).trans (jX_abs_le hexp hvar hmean (hs n - h))) ?_
  have h3 := ((Real.continuous_sqrt.tendsto _).comp (h2.const_mul Cv)).add
    ((continuous_abs.tendsto _).comp (h1.const_mul cm))
  simpa using h3

private lemma jH3 {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ} {Cv cm : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (JOm → ℂ) → H}
    (hmeas : ∀ f, AEMeasurable (X f) P)
    (hcs : ∀ f : SchwartzMap JPt ℝ, HasCompactSupport (f : JPt → ℝ) →
      X f =ᵐ[P] (fun ω => ω f))
    (hlin : ∀ (a b : ℝ) (f g : SchwartzMap JPt ℝ),
      X (a • f + b • g) =ᵐ[P] (fun ω => a * X f ω + b * X g ω))
    (hexp : ∀ (f : SchwartzMap JPt ℝ) (a : ℝ), Integrable (fun ω => Real.exp (a * X f ω)) P)
    (hvar : ∀ f : SchwartzMap JPt ℝ, (∫ ω, (X f ω - ∫ ω', X f ω' ∂P) ^ 2 ∂P) ≤
      Cv * ∫ x : JPt, (f x) ^ 2 ∂volume)
    (hmean : ∀ f : SchwartzMap JPt ℝ, (∫ ω, X f ω ∂P) = cm * ∫ x : JPt, f x ∂volume)
    (hinner : ∀ G ∈ JCyl, ∀ G' ∈ JCyl, @inner ℝ H _ (ι G) (ι G') =
      (∫ ω : JOm, star (G (fun f => ω (fun x => f (jrefl x)))) * G' ω ∂P).re)
    (n : ℕ) (f f_refl : Fin n → SchwartzMap JPt ℝ) (c : Fin n → ℂ)
    (hf : ∀ i, tsupport (f i : JPt → ℝ) ⊆ {x : JPt | 0 < x.2.2})
    (hrefl : ∀ i x, f_refl i x = f i (jrefl x)) :
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * jL P X (f j - f_refl i)).re := by
  have := jhaar
  obtain ⟨χ, hχ1, hχ2, hχ3, hχ4⟩ := jcutoff
  have htest : ∀ k i, JTest (fun x => χ k x * f i x) := fun k i =>
    ⟨(hχ1 k).mul ((f i).smooth ⊤), (hχ2 k).mul_right⟩
  let fk : ℕ → Fin n → SchwartzMap JPt ℝ := fun k i => (htest k i).2.toSchwartzMap (htest k i).1
  let fr : ℕ → Fin n → SchwartzMap JPt ℝ := fun k i =>
    (htest k i).refl.2.toSchwartzMap (htest k i).refl.1
  have hnn : ∀ k, 0 ≤ (∑ i : Fin n, ∑ j : Fin n,
      star (c i) * c j * jL P X (fk k j - fr k i)).re := fun k =>
    jH3_compact hcs hlin hinner n (fk k) (fr k) c
      (fun i => ⟨htest k i, (tsupport_mul_subset_right).trans (hf i)⟩) (fun i x => rfl)
  have hlim : ∀ i j, Tendsto (fun k => jL P X (fk k j - fr k i)) atTop
      (𝓝 (jL P X (f j - f_refl i))) := by
    intro i j
    refine jL_tendsto hmeas hlin hexp hvar hmean _ _ (fun x => |f j x| + |f_refl i x|)
      ((f j).integrable.abs.add (f_refl i).integrable.abs) ?_ (fun k x => ?_) (fun x => ?_)
    · have h1 : MemLp (fun x => |f j x| + |f_refl i x|) 2 (volume : Measure JPt) :=
        ((f j).memLp 2 volume).abs.add ((f_refl i).memLp 2 volume).abs
      exact h1.integrable_sq
    · change |(χ k x * f j x - χ k (jrefl x) * f i (jrefl x)) - (f j x - f_refl i x)| ≤ _
      rw [← hrefl i x]
      have h1 : (χ k x * f j x - χ k (jrefl x) * f_refl i x) - (f j x - f_refl i x) =
          (χ k x - 1) * f j x + (1 - χ k (jrefl x)) * f_refl i x := by ring
      rw [h1]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
          linarith [(hχ3 k x).1, (hχ3 k x).2]
      · refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
          linarith [(hχ3 k (jrefl x)).1, (hχ3 k (jrefl x)).2]
    · filter_upwards [hχ4 x, hχ4 (jrefl x)] with k h1 h2
      change χ k x * f j x - χ k (jrefl x) * f i (jrefl x) = f j x - f_refl i x
      rw [h1, h2, hrefl i x, one_mul, one_mul]
  have hsum : Tendsto (fun k => (∑ i : Fin n, ∑ j : Fin n,
      star (c i) * c j * jL P X (fk k j - fr k i)).re) atTop
      (𝓝 (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * jL P X (f j - f_refl i)).re) :=
    (Complex.continuous_re.tendsto _).comp
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hlim i j).const_mul _)
  exact ge_of_tendsto' hsum hnn

/-! ### (H4): exponential clustering -/

private lemma jtime_bound {f : JPt → ℝ} (hf : HasCompactSupport f) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ tsupport f, |x.2.2| < c := by
  obtain ⟨C, hC⟩ := hf.isCompact.exists_bound_of_continuousOn
    (f := fun x : JPt => x.2.2) (by fun_prop)
  refine ⟨|C| + 1, by positivity, fun x hx => ?_⟩
  have := hC x hx
  rw [Real.norm_eq_abs] at this
  linarith [le_abs_self C]

private lemma jH4 {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (JOm → ℂ) → H}
    {S : ℝ → (H →L[ℝ] H)} {m : ℝ}
    (hcs : ∀ f : SchwartzMap JPt ℝ, HasCompactSupport (f : JPt → ℝ) →
      X f =ᵐ[P] (fun ω => ω f))
    (hlin : ∀ (a b : ℝ) (f g : SchwartzMap JPt ℝ),
      X (a • f + b • g) =ᵐ[P] (fun ω => a * X f ω + b * X g ω))
    (htrans : ∀ a : JPt,
      MeasurePreserving (fun (ω : JOm) (f : JPt → ℝ) => ω (fun x => f (jtrans a x))) P P)
    (hinner : ∀ G ∈ JCyl, ∀ G' ∈ JCyl, @inner ℝ H _ (ι G) (ι G') =
      (∫ ω : JOm, star (G (fun f => ω (fun x => f (jrefl x)))) * G' ω ∂P).re)
    (hS : ∀ t : ℝ, 0 ≤ t → ∀ G ∈ JCyl,
      S t (ι G) = ι (fun ω => G (fun f => ω (fun x => f (jtrans (0, 0, t) x)))))
    (hm : 0 < m)
    (hgap : ∀ v ∈ {v : H | @inner ℝ H _ (ι fun _ => (1 : ℂ)) v = 0 ∧
        @inner ℝ H _ (ι fun _ => Complex.I) v = 0}, ∀ t : ℝ, 0 ≤ t →
      ‖S t v‖ ≤ Real.exp (-m * t) * ‖v‖)
    (f g : SchwartzMap JPt ℝ) (hf : HasCompactSupport (f : JPt → ℝ))
    (hg : HasCompactSupport (g : JPt → ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 ≤ t →
      ∀ (g_t : SchwartzMap JPt ℝ), (∀ x, g_t x = g (jtrans (0, 0, t) x)) →
        ‖jL P X (f + g_t) - jL P X f * jL P X g‖ ≤ C * Real.exp (-m * t) := by
  have hft : JTest f := ⟨f.smooth ⊤, hf⟩
  have hgt : JTest g := ⟨g.smooth ⊤, hg⟩
  obtain ⟨c1, hc1, hc1f⟩ := jtime_bound hf
  obtain ⟨c2, hc2, hc2g⟩ := jtime_bound hg
  set c : ℝ := max c1 c2 with hc
  have hcpos : 0 < c := lt_max_of_lt_left hc1
  have hcf : ∀ x ∈ tsupport (f : JPt → ℝ), |x.2.2| < c := fun x hx =>
    (hc1f x hx).trans_le (le_max_left _ _)
  have hcg : ∀ x ∈ tsupport (g : JPt → ℝ), |x.2.2| < c := fun x hx =>
    (hc2g x hx).trans_le (le_max_right _ _)
  let fref : JPt → ℝ := fun x => f (jtrans (0, 0, -c) (jrefl x))
  let gpos : JPt → ℝ := fun x => g (jtrans (0, 0, c) x)
  have hfref : JPos fref := by
    refine ⟨(hft.trans (0, 0, -c)).refl, fun x hx => ?_⟩
    have h1 := hcf _ (jtsupport_trans f _ (jtsupport_refl (fun x => f (jtrans (0, 0, -c) x)) hx))
    have h2 : |-x.2.2 - -c| < c := h1
    change 0 < x.2.2
    linarith [(abs_lt.1 h2).2]
  have hgpos : JPos gpos := by
    refine ⟨hgt.trans (0, 0, c), fun x hx => ?_⟩
    have h1 : |x.2.2 - c| < c := hcg _ (jtsupport_trans g _ hx)
    change 0 < x.2.2
    linarith [(abs_lt.1 h1).1]
  -- characteristic functions through the coordinate field
  have hev : ∀ u : JPt → ℝ, Measurable fun ω : JOm => Complex.exp (Complex.I * (ω u : ℂ)) :=
    fun u => Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp (measurable_pi_apply u)).const_mul Complex.I)
  have hevi : ∀ u : JPt → ℝ, Integrable (fun ω : JOm => Complex.exp (Complex.I * (ω u : ℂ))) P :=
    fun u => jexp_integrable (measurable_pi_apply u).aemeasurable
  have hLf : jL P X f = ∫ ω : JOm, Complex.exp (Complex.I * (ω f : ℂ)) ∂P :=
    integral_congr_ae ((hcs f hf).mono fun ω hω => by dsimp only; rw [hω])
  have hLg : jL P X g = ∫ ω : JOm, Complex.exp (Complex.I * (ω g : ℂ)) ∂P :=
    integral_congr_ae ((hcs g hg).mono fun ω hω => by dsimp only; rw [hω])
  have hshift : ∀ (a : JPt) (u : JPt → ℝ),
      ∫ ω : JOm, Complex.exp (Complex.I * (ω (fun x => u (jtrans a x)) : ℂ)) ∂P =
        ∫ ω : JOm, Complex.exp (Complex.I * (ω u : ℂ)) ∂P := fun a u =>
    jmp_integral (htrans a) (hev u)
  set α : ℂ := jL P X f with hα
  set β : ℂ := jL P X g with hβ
  let G1 : JOm → ℂ := fun ω => Complex.exp (Complex.I * ((-1 * ω fref : ℝ) : ℂ)) - star α
  let G2 : JOm → ℂ := fun ω => Complex.exp (Complex.I * (ω gpos : ℂ)) - β
  have hG1 : G1 ∈ JCyl := jcyl_single hfref
    (fun r => Complex.exp (Complex.I * ((-1 * r : ℝ) : ℂ)) - star α) 1 zero_le_one fun x y => by
      rw [sub_sub_sub_cancel_right, one_mul]
      exact jexp_lipschitz (-1) (by simp) x y
  have hG2 : G2 ∈ JCyl := jcyl_single hgpos
    (fun r => Complex.exp (Complex.I * (r : ℂ)) - β) 1 zero_le_one fun x y => by
      rw [sub_sub_sub_cancel_right, one_mul]
      simpa using jexp_lipschitz 1 (by simp) x y
  have hG1' : (fun ω => Complex.I * G1 ω) ∈ JCyl := jcyl_const_mul hG1 Complex.I
  have hG2_mean : ∫ ω, G2 ω ∂P = 0 := by
    have h1 : ∫ ω, G2 ω ∂P = (∫ ω : JOm, Complex.exp (Complex.I * (ω gpos : ℂ)) ∂P) -
        ∫ _ω : JOm, β ∂P := integral_sub (hevi gpos) (integrable_const β)
    rw [h1, hshift (0, 0, c) g, ← hLg]
    simp
  have hcent : ι G2 ∈ {v : H | @inner ℝ H _ (ι fun _ => (1 : ℂ)) v = 0 ∧
      @inner ℝ H _ (ι fun _ => Complex.I) v = 0} := by
    constructor
    · rw [hinner _ (jcyl_const 1) _ hG2]
      simp [hG2_mean]
    · rw [hinner _ (jcyl_const Complex.I) _ hG2]
      rw [integral_const_mul, hG2_mean]
      simp
  set N : ℝ := (‖ι G1‖ + ‖ι (fun ω => Complex.I * G1 ω)‖) * ‖ι G2‖ with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨(2 + N) * Real.exp (2 * m * c), by positivity, fun t ht g_t hg_t => ?_⟩
  have hgtfun : ((g_t : SchwartzMap JPt ℝ) : JPt → ℝ) = fun x => g (jtrans (0, 0, t) x) :=
    funext hg_t
  have hexp_eq : (2 + N) * Real.exp (2 * m * c) * Real.exp (-m * t) =
      2 * Real.exp (-m * (t - 2 * c)) + N * Real.exp (-m * (t - 2 * c)) := by
    rw [mul_assoc, ← Real.exp_add, ← add_mul]
    congr 2
    ring
  rw [hexp_eq]
  rcases le_or_gt t (2 * c) with hle | hlt
  · have h1 : ‖jL P X (f + g_t) - α * β‖ ≤ 1 + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add (jL_one_le _) ?_)
      rw [norm_mul]
      exact (mul_le_mul (jL_one_le f) (jL_one_le g) (norm_nonneg _) zero_le_one).trans
        (mul_one (1 : ℝ)).le
    have h2 : 1 ≤ Real.exp (-m * (t - 2 * c)) := Real.one_le_exp (by nlinarith)
    have h3 : 0 ≤ N * Real.exp (-m * (t - 2 * c)) := by positivity
    linarith
  · have hs : 0 ≤ t - 2 * c := by linarith
    have hcgt : HasCompactSupport ((g_t : SchwartzMap JPt ℝ) : JPt → ℝ) := by
      rw [hgtfun]; exact (hgt.trans (0, 0, t)).2
    let F1 : JOm → ℂ := fun ω => Complex.exp (Complex.I * (ω f : ℂ))
    let F2 : JOm → ℂ := fun ω => Complex.exp (Complex.I * (ω g_t : ℂ))
    have hF1m : ∫ ω, F1 ω ∂P = α := hLf.symm
    have hF2m : ∫ ω, F2 ω ∂P = β := by
      have h1 := hshift (0, 0, t) g
      rw [← hgtfun, ← hLg] at h1
      exact h1
    have hF12i : Integrable (fun ω => F1 ω * F2 ω) P := by
      have h1 : (fun ω => F1 ω * F2 ω) = fun ω : JOm =>
          Complex.exp (Complex.I * ((ω f + ω g_t : ℝ) : ℂ)) := by
        funext ω
        simp only [F1, F2]
        rw [← Complex.exp_add]
        congr 1
        push_cast; ring
      rw [h1]
      exact jexp_integrable ((measurable_pi_apply (f : JPt → ℝ)).add
        (measurable_pi_apply (g_t : JPt → ℝ))).aemeasurable
    have hF12 : ∫ ω, F1 ω * F2 ω ∂P = jL P X (f + g_t) := by
      symm
      refine integral_congr_ae ?_
      filter_upwards [jadd_ae hlin f g_t, hcs f hf, hcs g_t hcgt] with ω h1 h2 h3
      rw [h1, h2, h3]
      simp only [F1, F2]
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    let W : JOm → ℂ := fun ω => (F1 ω - α) * (F2 ω - β)
    have hW : ∫ ω, W ω ∂P = jL P X (f + g_t) - α * β := by
      have h1 : W = fun ω => ((F1 ω * F2 ω - α * F2 ω) - β * F1 ω) + α * β := by
        funext ω; simp only [W]; ring
      have hi1 : Integrable (fun ω => α * F2 ω) P := (hevi g_t).const_mul α
      have hi2 : Integrable (fun ω => β * F1 ω) P := (hevi f).const_mul β
      have hi3 : Integrable (fun ω => F1 ω * F2 ω - α * F2 ω) P := hF12i.sub hi1
      have hi4 : Integrable (fun ω => (F1 ω * F2 ω - α * F2 ω) - β * F1 ω) P := hi3.sub hi2
      rw [h1, integral_add hi4 (integrable_const _), integral_sub hi3 hi2, integral_sub hF12i hi1,
        integral_const_mul, integral_const_mul, hF12, hF1m, hF2m]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    have hWm : Measurable W := ((hev f).sub_const α).mul ((hev g_t).sub_const β)
    have hpair : ∀ ω : JOm, star (G1 (fun u => ω (fun x => u (jrefl x)))) *
        G2 (fun u => ω (fun x => u (jtrans (0, 0, t - 2 * c) x))) =
        W (fun u => ω (fun x => u (jtrans (0, 0, -c) x))) := by
      intro ω
      have h1 : (fun x => fref (jrefl x)) = fun x => f (jtrans (0, 0, -c) x) := by
        funext x
        simp [fref, jrefl]
      have h2 : (fun x => gpos (jtrans (0, 0, t - 2 * c) x)) =
          fun x => g_t (jtrans (0, 0, -c) x) := by
        funext x
        rw [hg_t]
        simp only [gpos, jtrans]
        congr 1
        refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
      simp only [G1, G2, W, F1, F2]
      rw [h1, h2, star_sub, star_star, jstar_exp_I]
      congr 4
      push_cast; ring
    have hwint : ∫ ω : JOm, star (G1 (fun u => ω (fun x => u (jrefl x)))) *
        G2 (fun u => ω (fun x => u (jtrans (0, 0, t - 2 * c) x))) ∂P =
        jL P X (f + g_t) - α * β := by
      simp_rw [hpair]
      rw [jmp_integral (htrans (0, 0, -c)) hWm, hW]
    have hSG := hS (t - 2 * c) hs G2 hG2
    have hcylS := jcyl_trans hG2 (0, 0, t - 2 * c) hs
    have hSnorm := hgap (ι G2) hcent (t - 2 * c) hs
    have hre : (jL P X (f + g_t) - α * β).re = @inner ℝ H _ (ι G1) (S (t - 2 * c) (ι G2)) := by
      rw [hSG, hinner _ hG1 _ hcylS, hwint]
    have him : (jL P X (f + g_t) - α * β).im =
        @inner ℝ H _ (ι fun ω => Complex.I * G1 ω) (S (t - 2 * c) (ι G2)) := by
      rw [hSG, hinner _ hG1' _ hcylS]
      have h1 : (fun ω : JOm => star (Complex.I * G1 (fun u => ω (fun x => u (jrefl x)))) *
          G2 (fun u => ω (fun x => u (jtrans (0, 0, t - 2 * c) x)))) =
          fun ω : JOm => -Complex.I * (star (G1 (fun u => ω (fun x => u (jrefl x)))) *
            G2 (fun u => ω (fun x => u (jtrans (0, 0, t - 2 * c) x)))) := by
        funext ω
        rw [star_mul', Complex.star_def, Complex.conj_I, mul_assoc]
      rw [h1, integral_const_mul, hwint]
      simp
    have hb1 := (abs_real_inner_le_norm (ι G1) (S (t - 2 * c) (ι G2))).trans
      (mul_le_mul_of_nonneg_left hSnorm (norm_nonneg _))
    have hb2 := (abs_real_inner_le_norm (ι fun ω => Complex.I * G1 ω) (S (t - 2 * c) (ι G2))).trans
      (mul_le_mul_of_nonneg_left hSnorm (norm_nonneg _))
    have hb3 := Complex.norm_le_abs_re_add_abs_im (jL P X (f + g_t) - α * β)
    rw [hre, him] at hb3
    have h4 : 0 ≤ 2 * Real.exp (-m * (t - 2 * c)) := by positivity
    have h5 : N * Real.exp (-m * (t - 2 * c)) =
        ‖ι G1‖ * (Real.exp (-m * (t - 2 * c)) * ‖ι G2‖) +
        ‖ι (fun ω => Complex.I * G1 ω)‖ * (Real.exp (-m * (t - 2 * c)) * ‖ι G2‖) := by
      rw [hN]; ring
    linarith

/-! ### (H1): moment growth in a Schwartz seminorm -/

private lemma jH1 {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ} {C1 C2 : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2)
    (hmom : ∀ (n : ℕ) (f : Fin n → SchwartzMap JPt ℝ) (M : Fin n → ℝ),
      (∀ i x, |f i x| ≤ M i) →
      Integrable (fun ω => ∏ i : Fin n, X (f i) ω) P ∧
      |∫ ω, ∏ i : Fin n, X (f i) ω ∂P| ≤ (C1 * Real.sqrt ((n : ℝ) + 1)) ^ n *
        ∏ i : Fin n, ((∫ x : JPt, |f i x| ∂volume) + M i) ∧
      |∫ ω, ∏ i : Fin n, X (f i) ω ∂P| ≤ C2 ^ n * Real.sqrt (Nat.factorial n : ℝ) *
        ∏ i : Fin n, ((∫ x : JPt, |f i x| ∂volume) + M i)) :
    ∃ (r : ℕ) (C_1 C_2 : ℝ), 0 < C_1 ∧ 0 < C_2 ∧
      ∀ (n : ℕ) (f : Fin n → SchwartzMap JPt ℝ),
        let p_r : SchwartzMap JPt ℝ → ℝ := fun g =>
          ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1), SchwartzMap.seminorm ℝ a b g
        Integrable (fun ω => ∏ i : Fin n, X (f i) ω) P ∧
        |∫ ω, ∏ i : Fin n, X (f i) ω ∂P| ≤
          (C_1 * Real.sqrt ((n : ℝ) + 1)) ^ n * ∏ i : Fin n, p_r (f i) ∧
        |∫ ω, ∏ i : Fin n, X (f i) ω ∂P| ≤
          C_2 ^ n * Real.sqrt (Nat.factorial n : ℝ) * ∏ i : Fin n, p_r (f i) := by
  have := jhaar
  let r : ℕ := (volume : Measure JPt).integrablePower
  let c0 : ℝ := 2 ^ r * ∫ x : JPt, (1 + ‖x‖) ^ (-(r : ℝ)) ∂volume
  have hc0 : 0 ≤ c0 := mul_nonneg (by positivity)
    (integral_nonneg fun x => Real.rpow_nonneg (by positivity) _)
  let q : SchwartzMap JPt ℝ → ℝ := fun g =>
    ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1), SchwartzMap.seminorm ℝ a b g
  have hle : ∀ (a : ℕ), a ≤ r → ∀ g, SchwartzMap.seminorm ℝ a 0 g ≤ q g := by
    intro a ha g
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range (r + 1),
      SchwartzMap.seminorm ℝ a b g) (fun i _ => Finset.sum_nonneg fun j _ => apply_nonneg _ _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ha)))
    exact Finset.single_le_sum (f := fun b => SchwartzMap.seminorm ℝ a b g)
      (fun j _ => apply_nonneg _ _) (Finset.mem_range.2 (Nat.succ_pos r))
  have hq0 : ∀ g, 0 ≤ q g := fun g =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => apply_nonneg _ _
  have hsup : ∀ (g : SchwartzMap JPt ℝ) x, |g x| ≤ SchwartzMap.seminorm ℝ 0 0 g := fun g x => by
    simpa using SchwartzMap.norm_le_seminorm ℝ g x
  have hL1 : ∀ g : SchwartzMap JPt ℝ, (∫ x : JPt, |g x| ∂volume) +
      SchwartzMap.seminorm ℝ 0 0 g ≤ (2 * c0 + 1) * q g := by
    intro g
    have h1 := SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ (volume : Measure JPt) g 0 0
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs, zero_add] at h1
    have h2 : (∫ x : JPt, |g x| ∂volume) ≤ c0 * (q g + q g) :=
      h1.trans (mul_le_mul_of_nonneg_left (add_le_add (hle 0 (Nat.zero_le _) g)
        (hle r le_rfl g)) hc0)
    linarith [hle 0 (Nat.zero_le _) g]
  have hC0 : 0 < 2 * c0 + 1 := by linarith
  refine ⟨r, C1 * (2 * c0 + 1), C2 * (2 * c0 + 1), by positivity, by positivity, fun n f => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hmom n f (fun i => SchwartzMap.seminorm ℝ 0 0 (f i)) fun i x =>
    hsup (f i) x
  have hprod : ∏ i : Fin n, ((∫ x : JPt, |f i x| ∂volume) + SchwartzMap.seminorm ℝ 0 0 (f i)) ≤
      (2 * c0 + 1) ^ n * ∏ i : Fin n, q (f i) := by
    refine (Finset.prod_le_prod₀ (fun i _ => add_nonneg (integral_nonneg fun x => abs_nonneg _)
      (apply_nonneg _ _)) fun i _ => hL1 (f i)).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib]
    simp
  refine ⟨h1, h2.trans ?_, h3.trans ?_⟩
  · refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans (le_of_eq ?_)
    change _ = (C1 * (2 * c0 + 1) * Real.sqrt ((n : ℝ) + 1)) ^ n * ∏ i : Fin n, q (f i)
    rw [mul_pow, mul_pow, mul_pow]; ring
  · refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans (le_of_eq ?_)
    change _ = (C2 * (2 * c0 + 1)) ^ n * Real.sqrt (Nat.factorial n : ℝ) * ∏ i : Fin n, q (f i)
    rw [mul_pow]; ring

/-! ### Isometric extension from equal Gram matrices -/

private lemma jgram {κ E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (φ : κ → E) (ψ : κ → F)
    (hd : Dense (Submodule.span ℝ (Set.range φ) : Set E))
    (hg : ∀ k l, @inner ℝ F _ (ψ k) (ψ l) = @inner ℝ E _ (φ k) (φ l)) :
    ∃ j : E →L[ℝ] F, (∀ u v, @inner ℝ F _ (j u) (j v) = @inner ℝ E _ u v) ∧
      ∀ k, j (φ k) = ψ k := by
  let e : (κ →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ φ
  let f : (κ →₀ ℝ) →ₗ[ℝ] F := Finsupp.linearCombination ℝ ψ
  have hinner : ∀ a b, @inner ℝ F _ (f a) (f b) = @inner ℝ E _ (e a) (e b) := by
    intro a b
    simp only [e, f, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, hg]
  have hnorm : ∀ a, ‖f a‖ = ‖e a‖ := fun a => by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hinner]
  have hdense : DenseRange e := by
    have h1 : Set.range e = (Submodule.span ℝ (Set.range φ) : Set E) := by
      rw [← Finsupp.range_linearCombination]
      rfl
    rw [DenseRange, h1]
    exact hd
  let j := f.extendOfIsometry hdense hnorm
  refine ⟨j.toContinuousLinearMap, fun u v => j.inner_map_map u v, fun k => ?_⟩
  have h1 := f.extendOfIsometry_eq hdense hnorm (Finsupp.single k 1)
  simpa [e, f] using h1

/-! ### Truncated ordered products as cylinder observables -/

private noncomputable def jclip (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)

private lemma jclip_abs_le (n : ℕ) (x : ℝ) : |jclip n x| ≤ |x| := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  unfold jclip
  rcases le_total (n : ℝ) x with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg hn]
    exact h.trans (le_abs_self x)
  · rw [min_eq_right h]
    rcases le_total (-(n : ℝ)) x with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h', abs_neg, abs_of_nonneg hn]
      linarith [neg_abs_le x]

private lemma jclip_abs_le_nat (n : ℕ) (x : ℝ) : |jclip n x| ≤ n := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  unfold jclip
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma jclip_lip (n : ℕ) (x y : ℝ) : |jclip n x - jclip n y| ≤ |x - y| := by
  have h := (LipschitzWith.id.const_min (n : ℝ)).const_max (-(n : ℝ))
  simpa [Real.dist_eq, jclip] using h.dist_le_mul x y

private lemma jclip_eventually (x : ℝ) : ∀ᶠ n : ℕ in atTop, jclip n x = x := by
  filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with n hn
  have h1 : |x| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  unfold jclip
  rw [min_eq_right ((le_abs_self x).trans h1), max_eq_right (by linarith [neg_abs_le x])]

private lemma jprod_lip (B : ℝ) (hB : 1 ≤ B) (d : ℕ) : ∀ a b : Fin d → ℝ,
    (∀ i, |a i| ≤ B) → (∀ i, |b i| ≤ B) →
    |∏ i, a i| ≤ B ^ d ∧ |∏ i, a i - ∏ i, b i| ≤ ∑ i, B ^ d * |a i - b i| := by
  have hB0 : 0 ≤ B := by linarith
  induction d with
  | zero => intro a b _ _; simp
  | succ d ih =>
    intro a b ha hb
    obtain ⟨h1, h2⟩ := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _) (fun i => hb _)
    obtain ⟨h3, -⟩ := ih (fun i => b i.succ) (fun i => a i.succ) (fun i => hb _) (fun i => ha _)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    constructor
    · rw [abs_mul, pow_succ, mul_comm]
      exact mul_le_mul h1 (ha 0) (abs_nonneg _) (by positivity)
    · have h4 : a 0 * ∏ i : Fin d, a i.succ - b 0 * ∏ i : Fin d, b i.succ =
          (a 0 - b 0) * ∏ i : Fin d, b i.succ +
            a 0 * (∏ i : Fin d, a i.succ - ∏ i : Fin d, b i.succ) := by ring
      rw [h4]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right (h3.trans ?_) (abs_nonneg _)
        exact pow_le_pow_right₀ hB (Nat.le_succ d)
      · rw [abs_mul]
        refine (mul_le_mul (ha 0) h2 (abs_nonneg _) hB0).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ]; ring

private noncomputable def jG (l : List (JPt → ℝ)) (n : ℕ) : JOm → ℂ :=
  fun ω => (((l.map fun f => jclip n (ω f)).prod : ℝ) : ℂ)

private lemma jG_cyl (l : List (JPt → ℝ)) (hl : ∀ f ∈ l, JPos f) (n : ℕ) : jG l n ∈ JCyl := by
  have hB : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  refine ⟨l.length, fun i => l[i.1], fun x => ((∏ i, jclip n (x i) : ℝ) : ℂ),
    fun _ => ((n : ℝ) + 1) ^ l.length, fun i => hl _ (List.getElem_mem _), fun _ => by positivity,
    fun x y => ?_, fun ω => ?_⟩
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hb : ∀ z : Fin l.length → ℝ, ∀ i, |jclip n (z i)| ≤ (n : ℝ) + 1 := fun z i =>
      (jclip_abs_le_nat n _).trans (by linarith)
    refine (jprod_lip _ hB _ _ _ (hb x) (hb y)).2.trans (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left (jclip_lip n _ _) (by positivity)
  · unfold jG
    rw [← Fin.prod_univ_fun_getElem l (fun f => jclip n (ω f))]

private lemma jclip_prod_le (l : List (JPt → ℝ)) (n : ℕ) (a : (JPt → ℝ) → ℝ) :
    |(l.map fun f => jclip n (a f)).prod| ≤ |(l.map fun f => a f).prod| := by
  induction l with
  | nil => simp
  | cons f l ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul]
    exact mul_le_mul (jclip_abs_le n _) ih (abs_nonneg _) (abs_nonneg _)

private lemma jclip_prod_eventually (l : List (JPt → ℝ)) (a : (JPt → ℝ) → ℝ) :
    ∀ᶠ n : ℕ in atTop, (l.map fun f => jclip n (a f)).prod = (l.map fun f => a f).prod := by
  induction l with
  | nil => simp
  | cons f l ih =>
    filter_upwards [ih, jclip_eventually (a f)] with n h1 h2
    simp only [List.map_cons, List.prod_cons, h1, h2]

private lemma jlist_measurable (l : List (JPt → ℝ)) (h : (JPt → ℝ) → (JPt → ℝ)) (c : ℝ → ℝ)
    (hc : Measurable c) : Measurable fun ω : JOm => (l.map fun f => c (ω (h f))).prod := by
  induction l with
  | nil => simp
  | cons f l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hc.comp (measurable_pi_apply (h f))).mul ih

private lemma jclip_measurable (n : ℕ) : Measurable (jclip n) := by
  unfold jclip; fun_prop

/-- Reflected pair moment `∫ (∏ ω(f ∘ refl)) (∏ ω g)`. -/
private noncomputable abbrev jM (P : Measure JOm) (l₁ l₂ : List (JPt → ℝ)) : ℝ :=
  ∫ ω : JOm, (l₁.map (fun f => ω (fun x => f (jrefl x)))).prod * (l₂.map (fun g => ω g)).prod ∂P

private lemma jre_integral {P : Measure JOm} (r : JOm → ℝ) :
    (∫ ω, ((r ω : ℝ) : ℂ) ∂P).re = ∫ ω, r ω ∂P := by
  rw [integral_complex_ofReal, Complex.ofReal_re]

private lemma jrefl_list_memLp {P : Measure JOm} [IsProbabilityMeasure P]
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    (l : List (JPt → ℝ)) (hl : ∀ f ∈ l, JTest f) :
    MemLp (fun ω : JOm => (l.map (fun f => ω (fun x => f (jrefl x)))).prod) 2 P := by
  have h := jeval_prod_memLp hev (l.map fun f x => f (jrefl x)) (by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    exact (hl g hg).refl) 2
  simpa [List.map_map, Function.comp_def] using h

private lemma jinner_tendsto {P : Measure JOm} [IsProbabilityMeasure P]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (JOm → ℂ) → H}
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    (hinner : ∀ G ∈ JCyl, ∀ G' ∈ JCyl, @inner ℝ H _ (ι G) (ι G') =
      (∫ ω : JOm, star (G (fun f => ω (fun x => f (jrefl x)))) * G' ω ∂P).re)
    (l₁ l₂ : List (JPt → ℝ)) (h1 : ∀ f ∈ l₁, JPos f) (h2 : ∀ f ∈ l₂, JPos f) :
    Tendsto (fun q : ℕ × ℕ => @inner ℝ H _ (ι (jG l₁ q.1)) (ι (jG l₂ q.2)))
      (atTop ×ˢ atTop) (𝓝 (jM P l₁ l₂)) := by
  have hform : ∀ q : ℕ × ℕ, @inner ℝ H _ (ι (jG l₁ q.1)) (ι (jG l₂ q.2)) =
      ∫ ω : JOm, (l₁.map fun f => jclip q.1 (ω (fun x => f (jrefl x)))).prod *
        (l₂.map fun f => jclip q.2 (ω f)).prod ∂P := by
    intro q
    rw [hinner _ (jG_cyl l₁ h1 _) _ (jG_cyl l₂ h2 _), ← jre_integral]
    congr 2
    funext ω
    simp only [jG, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  simp_rw [hform]
  have hm1 := jrefl_list_memLp hev l₁ fun f hf => (h1 f hf).1
  have hm2 : MemLp (fun ω : JOm => (l₂.map (fun f => ω f)).prod) 2 P := by
    simpa using jeval_prod_memLp hev l₂ (fun f hf => (h2 f hf).1) 2
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω : JOm => |(l₁.map (fun f => ω (fun x => f (jrefl x)))).prod *
      (l₂.map (fun f => ω f)).prod|) ?_ ?_ (hm1.integrable_mul hm2).abs ?_
  · refine Eventually.of_forall fun q => Measurable.aestronglyMeasurable ?_
    exact (jlist_measurable l₁ (fun f x => f (jrefl x)) _ (jclip_measurable q.1)).mul
      (jlist_measurable l₂ (fun f => f) _ (jclip_measurable q.2))
  · refine Eventually.of_forall fun q => Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (jclip_prod_le l₁ _ fun f => ω (fun x => f (jrefl x)))
      (jclip_prod_le l₂ _ fun f => ω f) (abs_nonneg _) (abs_nonneg _)
  · refine Eventually.of_forall fun ω => ?_
    refine tendsto_const_nhds.congr' ?_
    have e1 := (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ))).eventually
      (jclip_prod_eventually l₁ fun f => ω (fun x => f (jrefl x)))
    have e2 := (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ))).eventually
      (jclip_prod_eventually l₂ fun f => ω f)
    filter_upwards [e1, e2] with q h3 h4
    rw [h3, h4]

private lemma jdiag_tendsto : Tendsto (fun n : ℕ => (n, n)) atTop (atTop ×ˢ atTop) :=
  tendsto_id.prodMk tendsto_id

private lemma jinner_tendsto_diag {P : Measure JOm} [IsProbabilityMeasure P]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (JOm → ℂ) → H}
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    (hinner : ∀ G ∈ JCyl, ∀ G' ∈ JCyl, @inner ℝ H _ (ι G) (ι G') =
      (∫ ω : JOm, star (G (fun f => ω (fun x => f (jrefl x)))) * G' ω ∂P).re)
    (l₁ l₂ : List (JPt → ℝ)) (h1 : ∀ f ∈ l₁, JPos f) (h2 : ∀ f ∈ l₂, JPos f) :
    Tendsto (fun n : ℕ => @inner ℝ H _ (ι (jG l₁ n)) (ι (jG l₂ n))) atTop (𝓝 (jM P l₁ l₂)) := by
  have h := Tendsto.comp (jinner_tendsto hev hinner l₁ l₂ h1 h2) jdiag_tendsto
  simpa only [Function.comp_def] using h

private lemma jlimit_exists {P : Measure JOm} [IsProbabilityMeasure P]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : (JOm → ℂ) → H}
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    (hinner : ∀ G ∈ JCyl, ∀ G' ∈ JCyl, @inner ℝ H _ (ι G) (ι G') =
      (∫ ω : JOm, star (G (fun f => ω (fun x => f (jrefl x)))) * G' ω ∂P).re)
    (l : List (JPt → ℝ)) (hl : ∀ f ∈ l, JPos f) :
    ∃ v : H, Tendsto (fun n => ι (jG l n)) atTop (𝓝 v) := by
  refine cauchySeq_tendsto_of_complete ?_
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have h0 := jinner_tendsto hev hinner l l hl hl
  have hdiag : Tendsto (fun n : ℕ => @inner ℝ H _ (ι (jG l n)) (ι (jG l n))) atTop
      (𝓝 (jM P l l)) := jinner_tendsto_diag hev hinner l l hl hl
  have h1 := ((hdiag.comp (tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))).sub
    (h0.const_mul 2)).add
      (hdiag.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ))))
  have h2 := (Real.continuous_sqrt.tendsto _).comp h1
  have h3 : Real.sqrt (jM P l l - 2 * jM P l l + jM P l l) = 0 := by
    rw [show jM P l l - 2 * jM P l l + jM P l l = 0 by ring, Real.sqrt_zero]
  rw [h3] at h2
  refine h2.congr fun q => ?_
  rw [dist_eq_norm]
  simp only [Function.comp]
  rw [← Real.sqrt_sq (norm_nonneg (ι (jG l q.1) - ι (jG l q.2))), norm_sub_sq_real,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-! ### Ordered lists -/

private abbrev JOrd (L : List (JPt → ℝ)) : Prop :=
  (∀ f ∈ L, JPos f) ∧ ∀ (i j : Fin L.length), i < j →
    ∀ x ∈ tsupport (L.get i), ∀ y ∈ tsupport (L.get j), x.2.2 < y.2.2

private lemma jord_shift {L : List (JPt → ℝ)} (hL : JOrd L) (a : JPt) (ha : 0 ≤ a.2.2) :
    JOrd (L.map (fun f x => f (jtrans a x))) := by
  constructor
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    exact (hL.1 g hg).trans a ha
  · intro i j hij x hx y hy
    have hi : i.1 < L.length := by simpa using i.2
    have hj : j.1 < L.length := by simpa using j.2
    have hx' : x ∈ tsupport (fun z => L.get ⟨i.1, hi⟩ (jtrans a z)) := by simpa using hx
    have hy' : y ∈ tsupport (fun z => L.get ⟨j.1, hj⟩ (jtrans a z)) := by simpa using hy
    have h := hL.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij _ (jtsupport_trans _ a hx') _ (jtsupport_trans _ a hy')
    change x.2.2 - a.2.2 < y.2.2 - a.2.2 at h
    linarith

private lemma jord_nil : JOrd [] := ⟨by simp, fun i => i.elim0⟩

private lemma jord_single {f : JPt → ℝ} (hf : JPos f) : JOrd [f] := by
  refine ⟨by simpa using hf, fun i j hij => ?_⟩
  have hi : i.1 < 1 := i.2
  have hj : j.1 < 1 := j.2
  have : i.1 < j.1 := hij
  omega

/-! ### Step 6', part 1: the isometric embedding -/

private lemma jstep6_embedding {P : Measure JOm} [IsProbabilityMeasure P]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : (JOm → ℂ) → H} {S : ℝ → (H →L[ℝ] H)} {J : H →L[ℝ] H} {V : ℝ × ℝ → (H →L[ℝ] H)}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {R : ℝ → (W →L[ℂ] W)} {U : ℝ × ℝ → (W →L[ℂ] W)} {p : List (JPt → ℝ) → W}
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    (hrefl : MeasurePreserving (fun (ω : JOm) (f : JPt → ℝ) => ω (fun x => f (jrefl x))) P P)
    (hinner : ∀ G ∈ JCyl, ∀ G' ∈ JCyl, @inner ℝ H _ (ι G) (ι G') =
      (∫ ω : JOm, star (G (fun f => ω (fun x => f (jrefl x)))) * G' ω ∂P).re)
    (hS : ∀ t : ℝ, 0 ≤ t → ∀ G ∈ JCyl,
      S t (ι G) = ι (fun ω => G (fun f => ω (fun x => f (jtrans (0, 0, t) x)))))
    (hJ : ∀ G ∈ JCyl, J (ι G) = ι (fun ω => Complex.I * G ω))
    (hJJ : ∀ u, J (J u) = -u)
    (hJi : ∀ u v, @inner ℝ H _ (J u) (J v) = @inner ℝ H _ u v)
    (hV : ∀ a : ℝ × ℝ, ∀ G ∈ JCyl,
      V a (ι G) = ι (fun ω => G (fun f => ω (fun x => f (jtrans (a.1, a.2, 0) x)))))
    (hdense : closure (Submodule.span ℂ {v : W | ∃ L, JOrd L ∧ v = p L} : Set W) = Set.univ)
    (hgram : ∀ L₁ L₂, JOrd L₁ → JOrd L₂ → @inner ℂ W _ (p L₁) (p L₂) = ((jM P L₁ L₂ : ℝ) : ℂ))
    (hR : ∀ t : ℝ, 0 ≤ t → ∀ L, JOrd L →
      R t (p L) = p (L.map (fun f x => f (jtrans (0, 0, t) x))))
    (hU : ∀ (a : ℝ × ℝ) L, JOrd L →
      U a (p L) = p (L.map (fun f x => f (jtrans (a.1, a.2, 0) x)))) :
    ∃ j : W →L[ℝ] H,
      (∀ u v : W, @inner ℝ H _ (j u) (j v) = (@inner ℂ W _ u v).re) ∧
      (∀ u : W, j (Complex.I • u) = J (j u)) ∧
      j (p []) = ι (fun _ => (1 : ℂ)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u : W, j (R t u) = S t (j u)) ∧
      (∀ (a : ℝ × ℝ) (u : W), j (U a u) = V a (j u)) ∧
      (∀ f, JPos f → j (p [f] - (((∫ ω : JOm, ω f ∂P : ℝ) : ℂ)) • p []) =
        ι (fun ω => ((ω f - ∫ ω' : JOm, ω' f ∂P : ℝ) : ℂ))) := by
  have hex : ∀ l : List (JPt → ℝ), (∀ f ∈ l, JPos f) →
      ∃ v : H, Tendsto (fun n => ι (jG l n)) atTop (𝓝 v) := fun l hl =>
    jlimit_exists hev hinner l hl
  choose! v hv using hex
  have hvv : ∀ l₁ l₂, (∀ f ∈ l₁, JPos f) → (∀ f ∈ l₂, JPos f) →
      @inner ℝ H _ (v l₁) (v l₂) = jM P l₁ l₂ := fun l₁ l₂ h1 h2 =>
    tendsto_nhds_unique ((hv l₁ h1).inner (hv l₂ h2))
      (jinner_tendsto_diag hev hinner l₁ l₂ h1 h2)
  have hvJ : ∀ l, (∀ f ∈ l, JPos f) →
      Tendsto (fun n => ι (fun ω => Complex.I * jG l n ω)) atTop (𝓝 (J (v l))) := fun l hl => by
    refine ((J.continuous.tendsto _).comp (hv l hl)).congr fun n => ?_
    exact hJ _ (jG_cyl l hl n)
  have hJv : ∀ l₁ l₂, (∀ f ∈ l₁, JPos f) → (∀ f ∈ l₂, JPos f) →
      @inner ℝ H _ (J (v l₁)) (v l₂) = 0 := fun l₁ l₂ h1 h2 => by
    refine tendsto_nhds_unique ((hvJ l₁ h1).inner (hv l₂ h2)) (tendsto_const_nhds.congr fun n => ?_)
    rw [hinner _ (jcyl_const_mul (jG_cyl l₁ h1 n) Complex.I) _ (jG_cyl l₂ h2 n)]
    have h3 : (fun ω : JOm => star (Complex.I * jG l₁ n (fun f => ω (fun x => f (jrefl x)))) *
        jG l₂ n ω) = fun ω : JOm => -Complex.I *
        ((((l₁.map fun f => jclip n (ω (fun x => f (jrefl x)))).prod *
          (l₂.map fun f => jclip n (ω f)).prod : ℝ)) : ℂ) := by
      funext ω
      simp only [jG, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_mul]
      ring
    rw [h3, integral_const_mul, integral_complex_ofReal]
    simp
  -- the two generating families
  let κ := {L : List (JPt → ℝ) // JOrd L} ⊕ {L : List (JPt → ℝ) // JOrd L}
  let φ : κ → W := Sum.elim (fun L => p L.1) (fun L => Complex.I • p L.1)
  let ψ : κ → H := Sum.elim (fun L => v L.1) (fun L => J (v L.1))
  have hspan : (Submodule.span ℂ {v : W | ∃ L, JOrd L ∧ v = p L} : Set W) ⊆
      (Submodule.span ℝ (Set.range φ) : Set W) := by
    have hI : ∀ u ∈ Submodule.span ℝ (Set.range φ),
        Complex.I • u ∈ Submodule.span ℝ (Set.range φ) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        rcases k with L | L
        · exact Submodule.subset_span ⟨Sum.inr L, rfl⟩
        · have h1 : Complex.I • φ (Sum.inr L) = -φ (Sum.inl L) := by
            simp only [φ, Sum.elim_inr, Sum.elim_inl, smul_smul, Complex.I_mul_I, neg_one_smul]
          rw [h1]
          exact Submodule.neg_mem _ (Submodule.subset_span ⟨Sum.inl L, rfl⟩)
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx
    intro u hu
    have hu' : u ∈ Submodule.span ℂ {v : W | ∃ L, JOrd L ∧ v = p L} := hu
    change u ∈ Submodule.span ℝ (Set.range φ)
    induction hu' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨L, hL, rfl⟩ := hx
      exact Submodule.subset_span ⟨Sum.inl ⟨L, hL⟩, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add x y hx' hy' hx hy => exact Submodule.add_mem _ (hx hx') (hy hy')
    | smul a x hx' hx =>
      have h1 : a • x = a.re • x + a.im • (Complex.I • x) := by
        conv_lhs => rw [← Complex.re_add_im a]
        rw [add_smul, mul_smul]
        rfl
      rw [h1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hx hx'))
        (Submodule.smul_mem _ _ (hI _ (hx hx')))
  have hd : Dense (Submodule.span ℝ (Set.range φ) : Set W) :=
    (dense_iff_closure_eq.2 hdense).mono hspan
  let : InnerProductSpace ℝ W := InnerProductSpace.complexToReal
  have hre : ∀ u w : W, @inner ℝ W _ u w = (@inner ℂ W _ u w).re := fun u w => rfl
  obtain ⟨j, hj1, hj2⟩ := jgram φ ψ hd (by
    rintro (L | L) (L' | L')
    · simp only [φ, ψ, Sum.elim_inl]
      rw [hvv _ _ L.2.1 L'.2.1, hre, hgram _ _ L.2 L'.2, Complex.ofReal_re]
    · simp only [φ, ψ, Sum.elim_inl, Sum.elim_inr]
      rw [real_inner_comm, hJv _ _ L'.2.1 L.2.1, hre, inner_smul_right, hgram _ _ L.2 L'.2]
      simp
    · simp only [φ, ψ, Sum.elim_inl, Sum.elim_inr]
      rw [hJv _ _ L.2.1 L'.2.1, hre, inner_smul_left, hgram _ _ L.2 L'.2]
      simp
    · simp only [φ, ψ, Sum.elim_inr]
      rw [hJi, hvv _ _ L.2.1 L'.2.1, hre, inner_smul_left, inner_smul_right, hgram _ _ L.2 L'.2]
      simp)
  have hjp : ∀ L, JOrd L → j (p L) = v L := fun L hL => hj2 (Sum.inl ⟨L, hL⟩)
  have hjIp : ∀ L, JOrd L → j (Complex.I • p L) = J (v L) := fun L hL => hj2 (Sum.inr ⟨L, hL⟩)
  have hvnil : v [] = ι (fun _ => (1 : ℂ)) := by
    refine tendsto_nhds_unique (hv [] (by simp)) (tendsto_const_nhds.congr fun n => ?_)
    congr 1
  -- a shift intertwined on the generators is intertwined everywhere
  have hintertwine : ∀ (a : JPt), 0 ≤ a.2.2 → ∀ (T : H →L[ℝ] H) (A : W →L[ℂ] W),
      (∀ G ∈ JCyl, T (ι G) = ι (fun ω => G (fun f => ω (fun x => f (jtrans a x))))) →
      (∀ L, JOrd L → A (p L) = p (L.map (fun f x => f (jtrans a x)))) →
      ∀ u, j (A u) = T (j u) := by
    intro a ha T A hT hA
    have hTv : ∀ L, JOrd L → T (v L) = v (L.map (fun f x => f (jtrans a x))) := fun L hL => by
      refine tendsto_nhds_unique ((T.continuous.tendsto _).comp (hv L hL.1))
        ((hv _ (jord_shift hL a ha).1).congr fun n => ?_)
      simp only [Function.comp]
      rw [hT _ (jG_cyl L hL.1 n)]
      congr 1
      funext ω
      simp only [jG, List.map_map, Function.comp_def]
    have hTJv : ∀ L, JOrd L → T (J (v L)) = J (v (L.map (fun f x => f (jtrans a x)))) :=
        fun L hL => by
      refine tendsto_nhds_unique ((T.continuous.tendsto _).comp (hvJ L hL.1))
        ((hvJ _ (jord_shift hL a ha).1).congr fun n => ?_)
      simp only [Function.comp]
      rw [hT _ (jcyl_const_mul (jG_cyl L hL.1 n) Complex.I)]
      congr 1
      funext ω
      simp only [jG, List.map_map, Function.comp_def]
    have heq : j.comp (A.restrictScalars ℝ) = T.comp j := by
      refine ContinuousLinearMap.ext_on hd ?_
      rintro _ ⟨k, rfl⟩
      rcases k with L | L
      · change j (A (p L.1)) = T (j (p L.1))
        rw [hA _ L.2, hjp _ L.2, hjp _ (jord_shift L.2 a ha), hTv _ L.2]
      · change j (A (Complex.I • p L.1)) = T (j (Complex.I • p L.1))
        rw [map_smul, hA _ L.2, hjIp _ L.2, hjIp _ (jord_shift L.2 a ha), hTJv _ L.2]
    intro u
    exact DFunLike.congr_fun heq u
  refine ⟨j, fun u w => (hj1 u w).trans (hre u w), ?_, ?_, ?_, ?_, ?_⟩
  · have heq : j.comp ((Complex.I • ContinuousLinearMap.id ℂ W).restrictScalars ℝ) =
        J.comp j := by
      refine ContinuousLinearMap.ext_on hd ?_
      rintro _ ⟨k, rfl⟩
      rcases k with L | L
      · change j (Complex.I • p L.1) = J (j (p L.1))
        rw [hjIp _ L.2, hjp _ L.2]
      · change j (Complex.I • (Complex.I • p L.1)) = J (j (Complex.I • p L.1))
        rw [hjIp _ L.2, hJJ, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, hjp _ L.2]
    intro u
    exact DFunLike.congr_fun heq u
  · rw [hjp _ jord_nil, hvnil]
  · intro t ht
    exact hintertwine (0, 0, t) ht (S t) (R t) (hS t ht) (hR t ht)
  · intro a
    exact hintertwine (a.1, a.2, 0) le_rfl (V a) (U a) (hV a) (hU a)
  · intro f hf
    set μ : ℝ := ∫ ω : JOm, ω f ∂P with hμ
    have hlin : (fun ω : JOm => ((ω f - μ : ℝ) : ℂ)) ∈ JCyl :=
      jcyl_single hf (fun r => ((r - μ : ℝ) : ℂ)) 1 zero_le_one fun x y => by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul]
        simp
    set w : H := ι (fun ω : JOm => ((ω f - μ : ℝ) : ℂ)) with hw
    have hsingle : ∀ g ∈ [f], JPos g := by simpa using hf
    have hnil : ∀ g ∈ ([] : List (JPt → ℝ)), JPos g := by simp
    have h1 : j (p [f] - ((μ : ℝ) : ℂ) • p []) = v [f] - μ • v [] := by
      have h2 : ((μ : ℝ) : ℂ) • p [] = μ • p [] := rfl
      rw [h2, map_sub, map_smul, hjp _ (jord_single hf), hjp _ jord_nil]
    rw [h1]
    -- moments
    have hm1 : MemLp (fun ω : JOm => ω f) 2 P := by simpa using hev f hf.1 2
    have hm2 : MemLp (fun ω : JOm => ω (fun x => f (jrefl x))) 2 P := by
      simpa using hev _ hf.1.refl 2
    have hi1 : Integrable (fun ω : JOm => ω f) P := hm1.integrable (by norm_num)
    have hi2 : Integrable (fun ω : JOm => ω (fun x => f (jrefl x))) P :=
      hm2.integrable (by norm_num)
    have hi12 : Integrable (fun ω : JOm => ω (fun x => f (jrefl x)) * ω f) P :=
      hm2.integrable_mul hm1
    set A : ℝ := ∫ ω : JOm, ω (fun x => f (jrefl x)) * ω f ∂P with hA
    have hμ' : ∫ ω : JOm, ω (fun x => f (jrefl x)) ∂P = μ := by
      have h3 := integral_map (μ := P) hrefl.measurable.aemeasurable (f := fun ω : JOm => ω f)
        (measurable_pi_apply f).aestronglyMeasurable
      rw [hrefl.map_eq] at h3
      exact h3.symm
    have hff : @inner ℝ H _ (v [f]) (v [f]) = A := by
      rw [hvv _ _ hsingle hsingle]; simp [jM, hA]
    have hf0 : @inner ℝ H _ (v [f]) (v []) = μ := by
      rw [hvv _ _ hsingle hnil]; simp [jM, hμ']
    have h00 : @inner ℝ H _ (v []) (v []) = 1 := by
      rw [hvv _ _ hnil hnil]; simp [jM]
    have h0w : @inner ℝ H _ (v []) w = 0 := by
      rw [hvnil, hw, hinner _ (jcyl_const 1) _ hlin]
      simp only [star_one, one_mul]
      rw [jre_integral, integral_sub hi1 (integrable_const _)]
      simp [hμ]
    have hww : @inner ℝ H _ w w = A - μ ^ 2 := by
      rw [hw, hinner _ hlin _ hlin]
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [jre_integral]
      have h3 : (fun ω : JOm => (ω (fun x => f (jrefl x)) - μ) * (ω f - μ)) =
          fun ω : JOm => ((ω (fun x => f (jrefl x)) * ω f - μ * ω (fun x => f (jrefl x))) -
            μ * ω f) + μ * μ := by funext ω; ring
      have h4 : Integrable (fun ω : JOm => ω (fun x => f (jrefl x)) * ω f -
          μ * ω (fun x => f (jrefl x))) P := hi12.sub (hi2.const_mul μ)
      have h5 : Integrable (fun ω : JOm => (ω (fun x => f (jrefl x)) * ω f -
          μ * ω (fun x => f (jrefl x))) - μ * ω f) P := h4.sub (hi1.const_mul μ)
      rw [h3, integral_add h5 (integrable_const _), integral_sub h4 (hi1.const_mul μ),
        integral_sub hi12 (hi2.const_mul μ), integral_const_mul, integral_const_mul, hμ', ← hμ,
        ← hA]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    have hfw : @inner ℝ H _ (v [f]) w = A - μ ^ 2 := by
      have hform : ∀ n, @inner ℝ H _ (ι (jG [f] n)) w =
          ∫ ω : JOm, jclip n (ω (fun x => f (jrefl x))) * (ω f - μ) ∂P := fun n => by
        rw [hw, hinner _ (jG_cyl _ hsingle n) _ hlin, ← jre_integral]
        congr 2
        funext ω
        simp [jG]
      have hlim : Tendsto (fun n => ∫ ω : JOm, jclip n (ω (fun x => f (jrefl x))) * (ω f - μ) ∂P)
          atTop (𝓝 (∫ ω : JOm, ω (fun x => f (jrefl x)) * (ω f - μ) ∂P)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun ω : JOm => |ω (fun x => f (jrefl x)) * (ω f - μ)|) (fun n => ?_)
          (hm2.integrable_mul (hm1.sub (memLp_const μ))).abs (fun n => ?_) ?_
        · exact (((jclip_measurable n).comp (measurable_pi_apply _)).mul
            ((measurable_pi_apply f).sub (measurable_const (a := μ)))).aestronglyMeasurable
        · refine Eventually.of_forall fun ω => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (jclip_abs_le n _) (abs_nonneg _)
        · refine Eventually.of_forall fun ω => tendsto_const_nhds.congr' ?_
          filter_upwards [jclip_eventually (ω (fun x => f (jrefl x)))] with n hn
          rw [hn]
      have h3 := tendsto_nhds_unique (((hv _ hsingle).inner
        (tendsto_const_nhds (x := w))).congr hform) hlim
      rw [h3]
      have h4 : (fun ω : JOm => ω (fun x => f (jrefl x)) * (ω f - μ)) =
          fun ω : JOm => ω (fun x => f (jrefl x)) * ω f - μ * ω (fun x => f (jrefl x)) := by
        funext ω; ring
      rw [h4, integral_sub hi12 (hi2.const_mul μ), integral_const_mul, hμ', ← hA]
      ring
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (v [f]) (v []), real_inner_comm (v [f]) w, real_inner_comm (v []) w,
      hff, hf0, h00, h0w, hww, hfw]
    ring

/-! ### Smooth time slabs -/

private lemma jslab_partition {t_min t_max δ : ℝ} (ht : t_min < t_max) (hδ : 0 < δ) :
    let N : ℕ := Nat.ceil ((t_max - t_min) / δ)
    let M : ℕ := N + 1
    let χ : Fin M → ℝ → ℝ := fun a t =>
      Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ) + 1) -
      Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ))
    1 ≤ N ∧
    (M : ℝ) * δ ≤ (t_max - t_min) + 2 * δ ∧
    (∀ (a : Fin M) (n : ℕ∞), ContDiff ℝ n (χ a)) ∧
    (∀ a t, 0 ≤ χ a t ∧ χ a t ≤ 1) ∧
    (∀ a t, t ∉ Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ) → χ a t = 0) ∧
    (∀ a b : Fin M, (2 : ℤ) < |((a.1 : ℤ) - (b.1 : ℤ))| →
      Disjoint (Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ))
               (Set.Icc (t_min + ((b.1 : ℝ) - 1) * δ) (t_min + ((b.1 : ℝ) + 1) * δ))) ∧
    (∀ t ∈ Set.Icc t_min t_max, (∑ a : Fin M, χ a t) = 1) := by
  intro N M χ
  have hpos_div : 0 < (t_max - t_min) / δ := div_pos (by linarith) hδ
  have hN_pos : 1 ≤ N := by
    have h0 : (0 : ℕ) < N := Nat.ceil_pos.mpr hpos_div
    omega
  have hN_ge : (t_max - t_min) / δ ≤ (N : ℝ) := Nat.le_ceil _
  have hN_lt : (N : ℝ) < (t_max - t_min) / δ + 1 := Nat.ceil_lt_add_one hpos_div.le
  have hMδ : (M : ℝ) * δ ≤ (t_max - t_min) + 2 * δ := by
    have hM_cast : (M : ℝ) = (N : ℝ) + 1 := by dsimp only [M]; push_cast; ring
    rw [hM_cast]
    have hmul : (N : ℝ) * δ < ((t_max - t_min) / δ + 1) * δ :=
      mul_lt_mul_of_pos_right hN_lt hδ
    have hsimp : ((t_max - t_min) / δ + 1) * δ = (t_max - t_min) + δ := by
      field_simp [hδ.ne']
    linarith
  have hsmooth : ∀ (a : Fin M) (n : ℕ∞), ContDiff ℝ n (χ a) := by
    intro a n
    have hlin : ContDiff ℝ n (fun t : ℝ => (t - t_min) / δ) :=
      (contDiff_id.sub contDiff_const).div_const δ
    have h1 : ContDiff ℝ n (fun t : ℝ => Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ) + 1)) :=
      Real.smoothTransition.contDiff.comp ((hlin.sub contDiff_const).add contDiff_const)
    have h2 : ContDiff ℝ n (fun t : ℝ => Real.smoothTransition ((t - t_min) / δ - (a.1 : ℝ))) :=
      Real.smoothTransition.contDiff.comp (hlin.sub contDiff_const)
    exact h1.sub h2
  have hbd : ∀ a t, 0 ≤ χ a t ∧ χ a t ≤ 1 := by
    intro a t
    dsimp only [χ]
    constructor
    · have hmono := Real.smoothTransition.monotone
        (show (t - t_min) / δ - (a.1 : ℝ) ≤ (t - t_min) / δ - (a.1 : ℝ) + 1 by linarith)
      linarith
    · have hle1 := Real.smoothTransition.le_one ((t - t_min) / δ - (a.1 : ℝ) + 1)
      have hnn := Real.smoothTransition.nonneg ((t - t_min) / δ - (a.1 : ℝ))
      linarith
  have hsupp : ∀ a t,
      t ∉ Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ) → χ a t = 0 := by
    intro a t ht_out
    dsimp only [χ]
    rw [Set.mem_Icc, not_and_or] at ht_out
    rcases ht_out with hlt | hgt
    · push Not at hlt
      have hu1 : (t - t_min) / δ - (a.1 : ℝ) + 1 ≤ 0 := by
        have h1 : (t - t_min) / δ ≤ (a.1 : ℝ) - 1 :=
          (div_le_iff₀ hδ).mpr (by linarith)
        linarith
      have hu0 : (t - t_min) / δ - (a.1 : ℝ) ≤ 0 := by linarith
      rw [Real.smoothTransition.zero_of_nonpos hu1, Real.smoothTransition.zero_of_nonpos hu0,
          sub_self]
    · push Not at hgt
      have hu0 : 1 ≤ (t - t_min) / δ - (a.1 : ℝ) := by
        have h1 : (a.1 : ℝ) + 1 ≤ (t - t_min) / δ :=
          (le_div_iff₀ hδ).mpr (by linarith)
        linarith
      have hu1 : 1 ≤ (t - t_min) / δ - (a.1 : ℝ) + 1 := by linarith
      rw [Real.smoothTransition.one_of_one_le hu1, Real.smoothTransition.one_of_one_le hu0,
          sub_self]
  have hdisj : ∀ a b : Fin M, (2 : ℤ) < |((a.1 : ℤ) - (b.1 : ℤ))| →
      Disjoint (Set.Icc (t_min + ((a.1 : ℝ) - 1) * δ) (t_min + ((a.1 : ℝ) + 1) * δ))
               (Set.Icc (t_min + ((b.1 : ℝ) - 1) * δ) (t_min + ((b.1 : ℝ) + 1) * δ)) := by
    intro a b hsep
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hcases : (a.1 : ℤ) - (b.1 : ℤ) > 2 ∨ (b.1 : ℤ) - (a.1 : ℤ) > 2 := by
      rcases le_or_gt 0 ((a.1 : ℤ) - (b.1 : ℤ)) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hsep; exact Or.inl hsep
      · rw [abs_of_neg hneg] at hsep; exact Or.inr (by linarith)
    rcases hcases with hgt | hgt
    · have hreal : ((b.1 : ℝ) + 1) < ((a.1 : ℝ) - 1) := by
        have : (b.1 : ℝ) + 2 < (a.1 : ℝ) := by exact_mod_cast (by omega : b.1 + 2 < a.1)
        linarith
      have : t_min + ((b.1 : ℝ) + 1) * δ < t_min + ((a.1 : ℝ) - 1) * δ := by
        linarith [mul_lt_mul_of_pos_right hreal hδ]
      linarith [hxa.1, hxb.2]
    · have hreal : ((a.1 : ℝ) + 1) < ((b.1 : ℝ) - 1) := by
        have : (a.1 : ℝ) + 2 < (b.1 : ℝ) := by exact_mod_cast (by omega : a.1 + 2 < b.1)
        linarith
      have : t_min + ((a.1 : ℝ) + 1) * δ < t_min + ((b.1 : ℝ) - 1) * δ := by
        linarith [mul_lt_mul_of_pos_right hreal hδ]
      linarith [hxb.1, hxa.2]
  have hsum : ∀ t ∈ Set.Icc t_min t_max, (∑ a : Fin M, χ a t) = 1 := by
    intro t ht_mem
    let u : ℝ := (t - t_min) / δ
    let F : ℕ → ℝ := fun k => Real.smoothTransition (u - (k : ℝ) + 1)
    have hterm : ∀ a : Fin M, χ a t = F a.1 - F (a.1 + 1) := by
      intro a
      dsimp only [χ, F, u]
      congr 2
      push_cast
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => F k - F (k + 1)) M]
    rw [Finset.sum_range_sub' F M]
    dsimp only [F, M, u]
    have hu_nn : 0 ≤ (t - t_min) / δ := div_nonneg (by linarith [ht_mem.1]) hδ.le
    have hu_le : (t - t_min) / δ ≤ (N : ℝ) :=
      le_trans (div_le_div_of_nonneg_right (by linarith [ht_mem.2]) hδ.le) hN_ge
    have h0 : 1 ≤ (t - t_min) / δ - (0 : ℕ) + 1 := by simp; linarith
    have hM_le : (t - t_min) / δ - ((N + 1 : ℕ) : ℝ) + 1 ≤ 0 := by push_cast; linarith
    rw [Real.smoothTransition.one_of_one_le h0, Real.smoothTransition.zero_of_nonpos hM_le,
        sub_zero]
  exact ⟨hN_pos, hMδ, hsmooth, hbd, hsupp, hdisj, hsum⟩

/-! ### Energy of a function supported in a thin time slab -/

/-- One-dimensional factor `|u|^{-Δ}` cut off at `|u| ≤ ρ`. -/
private noncomputable def jcut (Δ ρ : ℝ) (u : ℝ) : ℝ :=
  (Set.Iic ρ).indicator (fun s => s ^ (-Δ)) ‖u‖

private lemma jcut_nonneg (Δ ρ u : ℝ) : 0 ≤ jcut Δ ρ u :=
  Set.indicator_apply_nonneg fun _ => Real.rpow_nonneg (norm_nonneg u) _

private lemma jcut_integrable (Δ ρ : ℝ) (hΔ : Δ < 1) (hρ : 0 ≤ ρ) :
    Integrable (jcut Δ ρ) (volume : Measure ℝ) := by
  unfold jcut
  rw [integrable_fun_norm_addHaar (volume : Measure ℝ)
    (f := (Set.Iic ρ).indicator (fun s => s ^ (-Δ))), Module.finrank_self]
  simp only [Nat.sub_self, pow_zero, one_smul]
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hρ).1
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))

private lemma jkernel_le (Δ : ℝ) (hΔ : 0 < Δ) (z1 z2 z3 : ℝ) (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) :
    (Real.sqrt (z1 ^ 2 + z2 ^ 2 + z3 ^ 2)) ^ (-(2 * Δ)) ≤ |z1| ^ (-Δ) * |z2| ^ (-Δ) := by
  have hp1 : 0 < |z1| := abs_pos.2 h1
  have hp2 : 0 < |z2| := abs_pos.2 h2
  have hle : |z1| * |z2| ≤ z1 ^ 2 + z2 ^ 2 + z3 ^ 2 := by
    nlinarith [sq_nonneg (|z1| - |z2|), sq_abs z1, sq_abs z2, sq_nonneg z3,
      mul_pos hp1 hp2]
  have h3 : (Real.sqrt (z1 ^ 2 + z2 ^ 2 + z3 ^ 2)) ^ (-(2 * Δ)) ≤
      (Real.sqrt (|z1| * |z2|)) ^ (-(2 * Δ)) :=
    Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 (mul_pos hp1 hp2)) (Real.sqrt_le_sqrt hle)
      (by linarith)
  refine h3.trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos hp1 hp2).le,
    show 1 / 2 * -(2 * Δ) = -Δ by ring, Real.mul_rpow hp1.le hp2.le]

private lemma jslab_energy (Δ : ℝ) (hΔ0 : 0 < Δ) (hΔ : Δ < 1) {f : JPt → ℝ} (hf : JTest f) :
    ∃ D : ℝ, 0 < D ∧ ∀ (δ s : ℝ) (χ : ℝ → ℝ) (g : SchwartzMap JPt ℝ), 0 < δ →
      (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) → (∀ t, t ∉ Set.Icc (s - δ) (s + δ) → χ t = 0) →
      (∀ x : JPt, g x = χ x.2.2 * f x) →
      (∫ x : JPt, |g x| ∂volume) ≤ D * δ ∧
      (∫ p : JPt × JPt, |g p.1| * |g p.2| *
        (Real.sqrt ((p.1.1 - p.2.1) ^ 2 + (p.1.2.1 - p.2.2.1) ^ 2 + (p.1.2.2 - p.2.2.2) ^ 2)) ^
          (-(2 * Δ)) ∂volume) ≤ (D * δ) ^ 2 := by
  have := jhaar
  obtain ⟨M0, hM0⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2
  obtain ⟨R0, hR0⟩ := hf.2.isCompact.exists_bound_of_continuousOn (f := fun x : JPt => x)
    continuous_id.continuousOn
  set M : ℝ := |M0| + 1 with hM
  set R : ℝ := |R0| + 1 with hR
  have hMpos : 0 < M := by positivity
  have hRpos : 0 < R := by positivity
  have hfM : ∀ x, |f x| ≤ M := fun x => by
    have := hM0 x
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self M0]
  have hfR : ∀ x, f x ≠ 0 → |x.1| ≤ R ∧ |x.2.1| ≤ R := by
    intro x hx
    have h1 : ‖x‖ ≤ R := (hR0 x (subset_tsupport f hx)).trans (by linarith [le_abs_self R0])
    exact ⟨(norm_fst_le x).trans h1, ((norm_fst_le x.2).trans (norm_snd_le x)).trans h1⟩
  set Φ : ℝ := ∫ u, jcut Δ (2 * R) u ∂volume with hΦ
  have hΦ0 : 0 ≤ Φ := integral_nonneg fun u => jcut_nonneg _ _ _
  set A : ℝ := M * ((2 * R) * ((2 * R) * 2)) with hA
  have hApos : 0 < A := by positivity
  refine ⟨A + M * (Φ * (Φ * 4)) + 1, by positivity, fun δ s χ g hδ hχ hχs hg => ?_⟩
  have hgf : ∀ x, |g x| ≤ |f x| := fun x => by
    rw [hg, abs_mul, abs_of_nonneg (hχ _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ _).2
  have hsupp : ∀ x, g x ≠ 0 → |x.1| ≤ R ∧ |x.2.1| ≤ R ∧ x.2.2 ∈ Set.Icc (s - δ) (s + δ) := by
    intro x hx
    rw [hg] at hx
    refine ⟨(hfR x (right_ne_zero_of_mul hx)).1, (hfR x (right_ne_zero_of_mul hx)).2, ?_⟩
    by_contra hcon
    exact left_ne_zero_of_mul hx (hχs _ hcon)
  have hgint : Integrable (fun x : JPt => |g x|) volume := g.integrable.abs
  -- `∫ |g| ≤ A δ`
  have hvol : ∀ a b : ℝ, a ≤ b →
      ∫ u, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) u ∂volume = b - a :=
    fun a b hab => by
      rw [integral_indicator measurableSet_Icc]
      simp [hab]
  have hindint : ∀ a b : ℝ, Integrable ((Set.Icc a b).indicator (fun _ => (1 : ℝ))) volume :=
    fun a b => (integrable_indicator_iff measurableSet_Icc).2 (by simp)
  have hL1 : (∫ x : JPt, |g x| ∂volume) ≤ A * δ := by
    let e1 : ℝ → ℝ := (Set.Icc (-R) R).indicator (fun _ => 1)
    let e3 : ℝ → ℝ := (Set.Icc (s - δ) (s + δ)).indicator (fun _ => 1)
    have hbint : Integrable (fun x : JPt => M * (e1 x.1 * (e1 x.2.1 * e3 x.2.2))) volume :=
      ((hindint (-R) R).mul_prod ((hindint (-R) R).mul_prod (hindint (s - δ) (s + δ)))).const_mul M
    have hbval : ∫ x : JPt, M * (e1 x.1 * (e1 x.2.1 * e3 x.2.2)) ∂volume = A * δ := by
      rw [integral_const_mul]
      have h1 : ∫ x : JPt, e1 x.1 * (e1 x.2.1 * e3 x.2.2) ∂volume =
          (∫ u, e1 u ∂volume) * ∫ y : ℝ × ℝ, e1 y.1 * e3 y.2 ∂volume :=
        integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ))) e1
          (fun y : ℝ × ℝ => e1 y.1 * e3 y.2)
      have h2 : ∫ y : ℝ × ℝ, e1 y.1 * e3 y.2 ∂volume =
          (∫ u, e1 u ∂volume) * ∫ u, e3 u ∂volume :=
        integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) e1 e3
      rw [h1, h2, hvol _ _ (by linarith), hvol _ _ (by linarith)]
      rw [hA]; ring
    rw [← hbval]
    refine integral_mono hgint hbint fun x => ?_
    by_cases hx : g x = 0
    · simp only [hx, abs_zero]
      refine mul_nonneg hMpos.le (mul_nonneg ?_ (mul_nonneg ?_ ?_)) <;>
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · obtain ⟨h1, h2, h3⟩ := hsupp x hx
      simp only [e1, e3]
      rw [Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 h1)),
        Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 h2)), Set.indicator_of_mem h3]
      simpa using (hgf x).trans (hfM x)
  -- the convolution majorant
  let ψ : ℝ → ℝ := (Set.Icc (-(2 * δ)) (2 * δ)).indicator (fun _ => 1)
  let b : JPt → ℝ := fun z => jcut Δ (2 * R) z.1 * (jcut Δ (2 * R) z.2.1 * ψ z.2.2)
  have hcutint := jcut_integrable Δ (2 * R) hΔ (by positivity)
  have hbint : Integrable b volume :=
    hcutint.mul_prod (hcutint.mul_prod (hindint (-(2 * δ)) (2 * δ)))
  have hbnn : ∀ z, 0 ≤ b z := fun z => mul_nonneg (jcut_nonneg _ _ _)
    (mul_nonneg (jcut_nonneg _ _ _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  have hbval : ∫ z, b z ∂volume = Φ * (Φ * 4) * δ := by
    have h1 : ∫ z : JPt, b z ∂volume = (∫ u, jcut Δ (2 * R) u ∂volume) *
        ∫ y : ℝ × ℝ, jcut Δ (2 * R) y.1 * ψ y.2 ∂volume :=
      integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
        (jcut Δ (2 * R)) (fun y : ℝ × ℝ => jcut Δ (2 * R) y.1 * ψ y.2)
    have h2 : ∫ y : ℝ × ℝ, jcut Δ (2 * R) y.1 * ψ y.2 ∂volume =
        (∫ u, jcut Δ (2 * R) u ∂volume) * ∫ u, ψ u ∂volume :=
      integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (jcut Δ (2 * R)) ψ
    rw [h1, h2, hvol _ _ (by linarith), ← hΦ]
    ring
  have hconv : Integrable (fun p : JPt × JPt => |g p.2| * b (p.1 - p.2)) (volume.prod volume) :=
    hgint.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hbint
  have hconv_eq : (∫ p : JPt × JPt, |g p.2| * b (p.1 - p.2) ∂(volume.prod volume)) =
      (∫ x, |g x| ∂volume) * ∫ z, b z ∂volume := by
    rw [integral_prod _ hconv]
    exact integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hgint hbint
  have hne : ∀ᵐ z : JPt ∂volume, z.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    have h0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by simp [ae_iff]
    have h1 : ∀ᵐ z : JPt ∂((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))), z.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae h0
    have h2 : ∀ᵐ y : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), y.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae h0
    have h3 : ∀ᵐ z : JPt ∂((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))), z.2.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_snd.ae h2
    exact h1.and h3
  have hne2 : ∀ᵐ p : JPt × JPt ∂(volume.prod volume), (p.1 - p.2).1 ≠ 0 ∧ (p.1 - p.2).2.1 ≠ 0 :=
    (quasiMeasurePreserving_sub_of_right_invariant (volume : Measure JPt) volume).ae hne
  have hmain : (∫ p : JPt × JPt, |g p.1| * |g p.2| *
      (Real.sqrt ((p.1.1 - p.2.1) ^ 2 + (p.1.2.1 - p.2.2.1) ^ 2 + (p.1.2.2 - p.2.2.2) ^ 2)) ^
        (-(2 * Δ)) ∂volume) ≤ M * ((A * δ) * (Φ * (Φ * 4) * δ)) := by
    have hle1 : M * ((∫ x, |g x| ∂volume) * ∫ z, b z ∂volume) ≤
        M * ((A * δ) * (Φ * (Φ * 4) * δ)) := by
      rw [hbval]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL1 (by positivity)) hMpos.le
    refine le_trans ?_ hle1
    rw [← hconv_eq, ← integral_const_mul, Measure.volume_eq_prod]
    refine integral_mono_of_nonneg (Eventually.of_forall fun p => ?_) (hconv.const_mul M) ?_
    · exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    · filter_upwards [hne2] with p hp
      by_cases h1 : g p.1 = 0
      · simp only [h1, abs_zero, zero_mul]
        exact mul_nonneg hMpos.le (mul_nonneg (abs_nonneg _) (hbnn _))
      by_cases h2 : g p.2 = 0
      · simp [h2]
      obtain ⟨a1, a2, a3⟩ := hsupp _ h1
      obtain ⟨b1, b2, b3⟩ := hsupp _ h2
      have hk := jkernel_le Δ hΔ0 (p.1.1 - p.2.1) (p.1.2.1 - p.2.2.1) (p.1.2.2 - p.2.2.2)
        hp.1 hp.2
      have hbeq : b (p.1 - p.2) = |p.1.1 - p.2.1| ^ (-Δ) * |p.1.2.1 - p.2.2.1| ^ (-Δ) := by
        have c1 : ‖p.1.1 - p.2.1‖ ∈ Set.Iic (2 * R) := by
          rw [Set.mem_Iic, Real.norm_eq_abs]
          exact (abs_sub _ _).trans (by linarith)
        have c2 : ‖p.1.2.1 - p.2.2.1‖ ∈ Set.Iic (2 * R) := by
          rw [Set.mem_Iic, Real.norm_eq_abs]
          exact (abs_sub _ _).trans (by linarith)
        have c3 : p.1.2.2 - p.2.2.2 ∈ Set.Icc (-(2 * δ)) (2 * δ) := by
          constructor <;> linarith [a3.1, a3.2, b3.1, b3.2]
        simp only [b, ψ, jcut, Prod.fst_sub, Prod.snd_sub]
        rw [Set.indicator_of_mem c1, Set.indicator_of_mem c2, Set.indicator_of_mem c3, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]
      rw [hbeq]
      have hg1 : |g p.1| ≤ M := (hgf _).trans (hfM _)
      calc |g p.1| * |g p.2| * _ ≤ M * |g p.2| *
            (|p.1.1 - p.2.1| ^ (-Δ) * |p.1.2.1 - p.2.2.1| ^ (-Δ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hg1 (abs_nonneg _)) hk
            (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by positivity)
        _ = _ := by ring
  have hB0 : 0 ≤ M * (Φ * (Φ * 4)) := by positivity
  constructor
  · refine hL1.trans (mul_le_mul_of_nonneg_right (by linarith) hδ.le)
  · refine hmain.trans ?_
    have h1 : M * ((A * δ) * (Φ * (Φ * 4) * δ)) = (A * (M * (Φ * (Φ * 4)))) * δ ^ 2 := by ring
    rw [h1, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [mul_nonneg hApos.le hB0]

/-! ### Step 6', part 2: removal of coincident time slabs -/

private lemma jsort4 {κ : Type*} (lt : κ → κ → Prop) 
    (Q : κ → κ → κ → κ → Prop)
    (s1 : ∀ a b c d, Q a b c d → Q b a c d) (s2 : ∀ a b c d, Q a b c d → Q a c b d)
    (s3 : ∀ a b c d, Q a b c d → Q a b d c)
    (h : ∀ a b c d, lt a b → lt b c → lt c d → Q a b c d) (a b c d : κ)
    (hab : lt a b ∨ lt b a) (hac : lt a c ∨ lt c a) (had : lt a d ∨ lt d a)
    (hbc : lt b c ∨ lt c b) (hbd : lt b d ∨ lt d b) (hcd : lt c d ∨ lt d c) : Q a b c d := by
  have base : ∀ a b c d, lt a b → lt c d → (lt a c ∨ lt c a) → (lt a d ∨ lt d a) →
      (lt b c ∨ lt c b) → (lt b d ∨ lt d b) → Q a b c d := by
    intro a b c d ab cd hac had hbc hbd
    rcases hbc with bc | cb
    · exact h a b c d ab bc cd
    · refine s2 _ _ _ _ ?_
      rcases hac with ac | ca
      · rcases hbd with bd | db
        · exact h a c b d ac cb bd
        · exact s3 _ _ _ _ (h a c d b ac cd db)
      · rcases hbd with bd | db
        · exact s1 _ _ _ _ (h c a b d ca ab bd)
        · refine s3 _ _ _ _ (s1 _ _ _ _ ?_)
          rcases had with ad | da
          · exact h c a d b ca ad db
          · exact s2 _ _ _ _ (h c d a b cd da ab)
  rcases hab with ab | ba
  · rcases hcd with cd | dc
    · exact base a b c d ab cd hac had hbc hbd
    · exact s3 _ _ _ _ (base a b d c ab dc had hac hbd hbc)
  · rcases hcd with cd | dc
    · exact s1 _ _ _ _ (base b a c d ba cd hbc hbd hac had)
    · exact s1 _ _ _ _ (s3 _ _ _ _ (base b a d c ba dc hbd hbc had hac))

private lemma jsum_pow_two {M : ℕ} (u : Fin M → ℝ) :
    (∑ a, u a) ^ 2 = ∑ a, ∑ b, u a * u b := by
  rw [sq, Finset.sum_mul_sum]

private lemma jsum_pow_four {M : ℕ} (u : Fin M → ℝ) :
    (∑ a, u a) ^ 4 = ∑ a, ∑ b, ∑ c, ∑ d, u a * u b * u c * u d := by
  rw [show (∑ a, u a) ^ 4 = (∑ a, u a) ^ 2 * (∑ a, u a) * (∑ a, u a) by ring, jsum_pow_two,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : u a * u b * (∑ c, u c) = ∑ c, u a * u b * u c := Finset.mul_sum _ _ _
  rw [h1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _

private lemma jeval_pow_integrable {P : Measure JOm} [IsProbabilityMeasure P]
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    {f : JPt → ℝ} (hf : JTest f) (k : ℕ) : Integrable (fun ω : JOm => (ω f) ^ k) P := by
  have h := jeval_prod_memLp hev (List.replicate k f)
    (fun g hg => by rw [List.eq_of_mem_replicate hg]; exact hf) 1
  simpa [List.map_replicate, List.prod_replicate] using h.integrable (by simp)

private lemma jfourth_le {P : Measure JOm} [IsProbabilityMeasure P] {Y : JOm → ℝ} {B : ℝ}
    (hi : Integrable (fun ω => |Y ω| ^ (4 : ℝ)) P)
    (h : (∫ ω, |Y ω| ^ (4 : ℝ) ∂P) ^ (1 / (4 : ℝ)) ≤ B) :
    Integrable (fun ω => (Y ω) ^ 4) P ∧ ∫ ω, (Y ω) ^ 4 ∂P ≤ B ^ 4 := by
  have h1 : (fun ω => |Y ω| ^ (4 : ℝ)) = fun ω => (Y ω) ^ 4 := by
    funext ω
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Even.pow_abs (by decide) _
  rw [h1] at hi h
  refine ⟨hi, ?_⟩
  have h0 : 0 ≤ ∫ ω, (Y ω) ^ 4 ∂P := integral_nonneg fun ω => by positivity
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h 4
  rwa [← Real.rpow_natCast, ← Real.rpow_mul h0, show 1 / (4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one] at h2

/-- The raw fourth cumulant is `E[Z⁴] - 3 E[Z²]²` for the centered variable `Z`. -/
private lemma jcentered_cumulant {P : Measure JOm} [IsProbabilityMeasure P]
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    {f : JPt → ℝ} (hf : JTest f) (a1 : ℝ) (ha1 : a1 = ∫ ω : JOm, ω f ∂P)
    (hzero : (∫ ω : JOm, (ω f - a1) ^ 4 ∂P) - 3 * (∫ ω : JOm, (ω f - a1) ^ 2 ∂P) ^ 2 = 0) :
    (∫ ω : JOm, (ω f) ^ 4 ∂P) - 4 * (∫ ω : JOm, (ω f) ^ 3 ∂P) * a1 -
      3 * (∫ ω : JOm, (ω f) ^ 2 ∂P) ^ 2 + 12 * (∫ ω : JOm, (ω f) ^ 2 ∂P) * a1 ^ 2 -
      6 * a1 ^ 4 = 0 := by
  have hi1 : Integrable (fun ω : JOm => ω f) P := by
    simpa using jeval_pow_integrable hev hf 1
  have hi2 := jeval_pow_integrable hev hf 2
  have hi3 := jeval_pow_integrable hev hf 3
  have hi4 := jeval_pow_integrable hev hf 4
  have hc2' : (∫ ω : JOm, (ω f - a1) ^ 2 ∂P) = (∫ ω : JOm, (ω f) ^ 2 ∂P) - a1 ^ 2 := by
    have h1 : (fun ω : JOm => (ω f - a1) ^ 2) =
        fun ω : JOm => ((ω f) ^ 2 - (2 * a1) * ω f) + a1 ^ 2 := by funext ω; ring
    have h2 : Integrable (fun ω : JOm => (ω f) ^ 2 - (2 * a1) * ω f) P :=
      hi2.sub (hi1.const_mul _)
    rw [h1, integral_add h2 (integrable_const _), integral_sub hi2 (hi1.const_mul _),
      integral_const_mul, ← ha1]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hc4' : (∫ ω : JOm, (ω f - a1) ^ 4 ∂P) =
      (∫ ω : JOm, (ω f) ^ 4 ∂P) - 4 * a1 * (∫ ω : JOm, (ω f) ^ 3 ∂P) +
      6 * a1 ^ 2 * (∫ ω : JOm, (ω f) ^ 2 ∂P) - 3 * a1 ^ 4 := by
    have h1 : (fun ω : JOm => (ω f - a1) ^ 4) =
        fun ω : JOm => ((((ω f) ^ 4 - (4 * a1) * (ω f) ^ 3) + (6 * a1 ^ 2) * (ω f) ^ 2) -
          (4 * a1 ^ 3) * ω f) + a1 ^ 4 := by funext ω; ring
    have h2 : Integrable (fun ω : JOm => (ω f) ^ 4 - (4 * a1) * (ω f) ^ 3) P :=
      hi4.sub (hi3.const_mul _)
    have h3 : Integrable (fun ω : JOm => ((ω f) ^ 4 - (4 * a1) * (ω f) ^ 3) +
        (6 * a1 ^ 2) * (ω f) ^ 2) P := h2.add (hi2.const_mul _)
    have h4 : Integrable (fun ω : JOm => (((ω f) ^ 4 - (4 * a1) * (ω f) ^ 3) +
        (6 * a1 ^ 2) * (ω f) ^ 2) - (4 * a1 ^ 3) * ω f) P := h3.sub (hi1.const_mul _)
    rw [h1, integral_add h4 (integrable_const _), integral_sub h3 (hi1.const_mul _),
      integral_add h2 (hi2.const_mul _), integral_sub hi4 (hi3.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, ← ha1]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  rw [hc4', hc2'] at hzero
  linarith

/-- Fourth moment of the centered field on a time slab of width `2 δ`: `O(δ⁴)`. -/
private lemma jslab_moment (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ} {Cq cm : ℝ} (hCq : 0 < Cq)
    (hcs : ∀ f : SchwartzMap JPt ℝ, HasCompactSupport (f : JPt → ℝ) →
      X f =ᵐ[P] (fun ω => ω f))
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    (hmean : ∀ f : SchwartzMap JPt ℝ, (∫ ω, X f ω ∂P) = cm * ∫ x : JPt, f x ∂volume)
    (hLq : ∀ (f : SchwartzMap JPt ℝ) (q : ℝ), 2 ≤ q →
      Integrable (fun ω => |X f ω| ^ q) P ∧
      (∫ ω, |X f ω| ^ q ∂P) ^ (1 / q) ≤ Cq * (∫ x : JPt, |f x| ∂volume) +
        Cq * Real.sqrt q * Real.sqrt (∫ p : JPt × JPt, |f p.1| * |f p.2| *
          (Real.sqrt ((p.1.1 - p.2.1) ^ 2 + (p.1.2.1 - p.2.2.1) ^ 2 + (p.1.2.2 - p.2.2.2) ^ 2)) ^
            (-(2 * Δ)) ∂volume))
    {f : JPt → ℝ} (hf : JTest f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ s : ℝ) (χ : ℝ → ℝ) (u : JPt → ℝ), 0 < δ → JTest u →
      (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) → (∀ t, t ∉ Set.Icc (s - δ) (s + δ) → χ t = 0) →
      (∀ x : JPt, u x = χ x.2.2 * f x) →
      Integrable (fun ω : JOm => (ω u - ∫ ω' : JOm, ω' u ∂P) ^ 4) P ∧
      (∫ ω : JOm, (ω u - ∫ ω' : JOm, ω' u ∂P) ^ 4 ∂P) ≤ C ^ 4 * δ ^ 4 := by
  obtain ⟨D, hD, hslab⟩ := jslab_energy Δ (by linarith [hΔ.1]) (by linarith [hΔ.2]) hf
  set C : ℝ := 2 * (3 * Cq * D + |cm| * D) with hC
  refine ⟨C, by positivity, fun δ s χ u hδ hu hχb hχsupp hux => ?_⟩
  set mu : ℝ := ∫ ω : JOm, ω u ∂P with hmu
  let g : SchwartzMap JPt ℝ := hu.2.toSchwartzMap hu.1
  have hXu : X g =ᵐ[P] fun ω => ω u := hcs g hu.2
  have hYi : Integrable (fun ω : JOm => (ω u - mu) ^ 4) P := by
    have h0 : MemLp (fun ω : JOm => ω u) 4 P := by simpa using hev _ hu 4
    have h1 := (h0.sub (memLp_const mu)).integrable_norm_pow (p := 4) (by norm_num)
    refine h1.congr (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, Pi.sub_apply]
    exact Even.pow_abs (by decide) _
  obtain ⟨hL1, hI⟩ := hslab δ s χ g hδ hχb hχsupp hux
  refine ⟨hYi, ?_⟩
  have hsqrt : Real.sqrt (∫ p : JPt × JPt, |g p.1| * |g p.2| *
      (Real.sqrt ((p.1.1 - p.2.1) ^ 2 + (p.1.2.1 - p.2.2.1) ^ 2 + (p.1.2.2 - p.2.2.2) ^ 2)) ^
        (-(2 * Δ)) ∂volume) ≤ D * δ :=
    (Real.sqrt_le_sqrt hI).trans (Real.sqrt_sq (by positivity)).le
  obtain ⟨hq1, hq2⟩ := hLq (g) 4 (by norm_num)
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq3 : (∫ ω, |X (g) ω| ^ (4 : ℝ) ∂P) ^ (1 / (4 : ℝ)) ≤ 3 * Cq * D * δ := by
    refine hq2.trans ?_
    rw [hs4]
    have e1 := mul_le_mul_of_nonneg_left hL1 hCq.le
    have e2 := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ Cq * 2)
    linarith
  obtain ⟨hr1, hr2⟩ := jfourth_le hq1 hq3
  have hr1' : Integrable (fun ω : JOm => (ω u) ^ 4) P :=
    jeval_pow_integrable hev hu 4
  have hr2' : ∫ ω : JOm, (ω u) ^ 4 ∂P ≤ (3 * Cq * D * δ) ^ 4 := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hr2
    filter_upwards [hXu] with ω hω
    rw [hω]
  have hmm : |mu| ≤ |cm| * D * δ := by
    have e1 : mu = cm * ∫ x : JPt, g x ∂volume := by
      rw [← hmean]
      exact (integral_congr_ae hXu).symm
    rw [e1, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans hL1) (abs_nonneg _)
  have hpt : ∀ ω : JOm, (ω u - mu) ^ 4 ≤ 8 * ((ω u) ^ 4 + (mu) ^ 4) := fun ω => by
    have e1 : (ω u - mu) ^ 2 ≤ 2 * ((ω u) ^ 2 + (mu) ^ 2) := by
      nlinarith [sq_nonneg (ω u + mu)]
    have e2 : ((ω u) ^ 2 + (mu) ^ 2) ^ 2 ≤ 2 * ((ω u) ^ 4 + (mu) ^ 4) := by
      nlinarith [sq_nonneg ((ω u) ^ 2 - (mu) ^ 2)]
    have e3 := pow_le_pow_left₀ (sq_nonneg _) e1 2
    change (ω u - mu) ^ 4 ≤ _
    nlinarith
  have hint := integral_mono hYi ((hr1'.add (integrable_const _)).const_mul 8) hpt
  have e4 : ∫ ω : JOm, 8 * ((ω u) ^ 4 + (mu) ^ 4) ∂P =
      8 * ((∫ ω : JOm, (ω u) ^ 4 ∂P) + (mu) ^ 4) := by
    rw [integral_const_mul, integral_add hr1' (integrable_const _)]
    simp
  have e5 : (mu) ^ 4 ≤ (|cm| * D * δ) ^ 4 := by
    rw [← Even.pow_abs (by decide : Even 4) (mu)]
    exact pow_le_pow_left₀ (abs_nonneg _) hmm 4
  have e6 : ∀ u w : ℝ, 0 ≤ u → 0 ≤ w → 8 * (u ^ 4 + w ^ 4) ≤ (2 * (u + w)) ^ 4 := by
    intro u w hu hw
    have : 0 ≤ u ^ 3 * w + u ^ 2 * w ^ 2 + u * w ^ 3 + u ^ 4 + w ^ 4 := by positivity
    have h3 : (2 * (u + w)) ^ 4 = 16 * (u ^ 4 + w ^ 4) + 64 * (u ^ 3 * w) +
      96 * (u ^ 2 * w ^ 2) + 64 * (u * w ^ 3) := by ring
    have h4 : 0 ≤ u ^ 3 * w := by positivity
    have h5 : 0 ≤ u ^ 2 * w ^ 2 := by positivity
    have h6 : 0 ≤ u * w ^ 3 := by positivity
    have h7 : 0 ≤ u ^ 4 + w ^ 4 := by positivity
    linarith
  have e7 := e6 (3 * Cq * D * δ) (|cm| * D * δ) (by positivity) (by positivity)
  have e8 : (2 * (3 * Cq * D * δ + |cm| * D * δ)) ^ 4 = C ^ 4 * δ ^ 4 := by rw [hC]; ring
  rw [e8] at e7
  refine hint.trans ?_
  change (∫ ω : JOm, 8 * ((ω u) ^ 4 + (mu) ^ 4) ∂P) ≤ _
  rw [e4]
  linarith

/-- The coordinate field is almost surely additive over a finite family of test functions. -/
private lemma jeval_sum_ae {P : Measure JOm} {X : SchwartzMap JPt ℝ → JOm → ℝ}
    (hcs : ∀ f : SchwartzMap JPt ℝ, HasCompactSupport (f : JPt → ℝ) →
      X f =ᵐ[P] (fun ω => ω f))
    (hlin : ∀ (a b : ℝ) (f g : SchwartzMap JPt ℝ),
      X (a • f + b • g) =ᵐ[P] (fun ω => a * X f ω + b * X g ω))
    {f : JPt → ℝ} (hf : JTest f) {M : ℕ} (fs : Fin M → JPt → ℝ) (hfs : ∀ a, JTest (fs a))
    (hsum : ∀ x, ∑ a, fs a x = f x) :
    (fun ω : JOm => ω f) =ᵐ[P] fun ω => ∑ a, ω (fs a) := by
  let gs : Fin M → SchwartzMap JPt ℝ := fun a => (hfs a).2.toSchwartzMap (hfs a).1
  have hXY : ∀ a, X (gs a) =ᵐ[P] fun ω => ω (fs a) := fun a => hcs (gs a) (hfs a).2
  have hfin : ∀ s : Finset (Fin M), X (∑ a ∈ s, gs a) =ᵐ[P] fun ω => ∑ a ∈ s, X (gs a) ω := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h := hlin 0 0 0 0
      simpa using h
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h := hlin 1 1 (gs a) (∑ a ∈ s, gs a)
      rw [one_smul, one_smul] at h
      filter_upwards [h, ih] with ω h1 h2
      rw [h1, h2, Finset.sum_insert ha]
      ring
  have hsumfun : ((∑ a, gs a : SchwartzMap JPt ℝ) : JPt → ℝ) = f := by
    funext x
    have h1 : (∑ a, gs a : SchwartzMap JPt ℝ) x = ∑ a, gs a x := by simp
    rw [h1]
    exact hsum x
  have h1 := hcs (∑ a, gs a) (by rw [hsumfun]; exact hf.2)
  rw [hsumfun] at h1
  have h2 : ∀ᵐ ω ∂P, ∀ a, X (gs a) ω = ω (fs a) := ae_all_iff.2 hXY
  filter_upwards [h1, hfin Finset.univ, h2] with ω e1 e2 e3
  rw [← e1, e2]
  exact Finset.sum_congr rfl fun a _ => e3 a

/-- Second and fourth moments of a finite sum, expanded over index tuples. -/
private lemma jsum_moments {P : Measure JOm} {M : ℕ} (Y : Fin M → JOm → ℝ) {Z : JOm → ℝ}
    (hS : Z =ᵐ[P] fun ω => ∑ a, Y a ω)
    (hQ : ∀ a b, Integrable (fun ω => Y a ω * Y b ω) P)
    (hR : ∀ a b c d, Integrable (fun ω => Y a ω * Y b ω * Y c ω * Y d ω) P) :
    (∑ a, ∑ b, ∫ ω, Y a ω * Y b ω ∂P) = ∫ ω, (Z ω) ^ 2 ∂P ∧
    (∑ a, ∑ b, ∑ c, ∑ d, ∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂P) = ∫ ω, (Z ω) ^ 4 ∂P := by
  constructor
  · have h1 : (∫ ω, (Z ω) ^ 2 ∂P) = ∫ ω, ∑ a, ∑ b, Y a ω * Y b ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hS] with ω hω
      rw [hω, jsum_pow_two]
    rw [h1, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hQ a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hQ a b]
  · have h1 : (∫ ω, (Z ω) ^ 4 ∂P) = ∫ ω, ∑ a, ∑ b, ∑ c, ∑ d, Y a ω * Y b ω * Y c ω * Y d ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hS] with ω hω
      rw [hω, jsum_pow_four]
    rw [h1, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hR a b c d]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hR a b c d]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hR a b c d]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum _ fun d _ => hR a b c d]

/-- The Wick identity passes from time-ordered tuples to all pairwise separated tuples. -/
private lemma jwick_separated {P : Measure JOm} {M : ℕ} (Y : Fin M → JOm → ℝ)
    (hWk : ∀ a b c d : Fin M, a.1 + 2 < b.1 → b.1 + 2 < c.1 → c.1 + 2 < d.1 →
      (∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂P) =
        (∫ ω, Y a ω * Y b ω ∂P) * (∫ ω, Y c ω * Y d ω ∂P) +
        (∫ ω, Y a ω * Y c ω ∂P) * (∫ ω, Y b ω * Y d ω ∂P) +
        (∫ ω, Y a ω * Y d ω ∂P) * (∫ ω, Y b ω * Y c ω ∂P))
    (α : Fin 4 → Fin M)
    (hα : ∀ u v : Fin 4, u ≠ v → ((2 : ℕ) : ℤ) < |((α u : ℕ) : ℤ) - ((α v : ℕ) : ℤ)|) :
    (∫ ω, Y (α 0) ω * Y (α 1) ω * Y (α 2) ω * Y (α 3) ω ∂P) =
      (∫ ω, Y (α 0) ω * Y (α 1) ω ∂P) * (∫ ω, Y (α 2) ω * Y (α 3) ω ∂P) +
      (∫ ω, Y (α 0) ω * Y (α 2) ω ∂P) * (∫ ω, Y (α 1) ω * Y (α 3) ω ∂P) +
      (∫ ω, Y (α 0) ω * Y (α 3) ω ∂P) * (∫ ω, Y (α 1) ω * Y (α 2) ω ∂P) := by
  let lt : Fin M → Fin M → Prop := fun a b => a.1 + 2 < b.1
  let Wk : Fin M → Fin M → Fin M → Fin M → Prop := fun a b c d =>
    (∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂P) =
      (∫ ω, Y a ω * Y b ω ∂P) * (∫ ω, Y c ω * Y d ω ∂P) +
      (∫ ω, Y a ω * Y c ω ∂P) * (∫ ω, Y b ω * Y d ω ∂P) +
      (∫ ω, Y a ω * Y d ω ∂P) * (∫ ω, Y b ω * Y c ω ∂P)
  have hQsymm : ∀ a b, (∫ ω, Y a ω * Y b ω ∂P) = ∫ ω, Y b ω * Y a ω ∂P := fun a b => by
    simp only [mul_comm]
  have hsort : ∀ a b c d, (lt a b ∨ lt b a) → (lt a c ∨ lt c a) → (lt a d ∨ lt d a) →
      (lt b c ∨ lt c b) → (lt b d ∨ lt d b) → (lt c d ∨ lt d c) → Wk a b c d := by
    refine jsort4 lt Wk ?_ ?_ ?_ hWk
    · intro a b c d h
      have h1 : (∫ ω, Y b ω * Y a ω * Y c ω * Y d ω ∂P) =
          ∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂P := by
        congr 1; funext ω; ring
      change (∫ ω, Y b ω * Y a ω * Y c ω * Y d ω ∂P) = _
      rw [h1, h, hQsymm b a]
      ring
    · intro a b c d h
      have h1 : (∫ ω, Y a ω * Y c ω * Y b ω * Y d ω ∂P) =
          ∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂P := by
        congr 1; funext ω; ring
      change (∫ ω, Y a ω * Y c ω * Y b ω * Y d ω ∂P) = _
      rw [h1, h, hQsymm c b]
      ring
    · intro a b c d h
      have h1 : (∫ ω, Y a ω * Y b ω * Y d ω * Y c ω ∂P) =
          ∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂P := by
        congr 1; funext ω; ring
      change (∫ ω, Y a ω * Y b ω * Y d ω * Y c ω ∂P) = _
      rw [h1, h, hQsymm d c]
      ring
  have hs : ∀ u w : Fin 4, u ≠ w → lt (α u) (α w) ∨ lt (α w) (α u) := by
    intro u w huw
    have h1 := hα u w huw
    change (α u).1 + 2 < (α w).1 ∨ (α w).1 + 2 < (α u).1
    rcases lt_abs.1 h1 with h2 | h2
    · right; push_cast at h2; omega
    · left; push_cast at h2; omega
  exact hsort _ _ _ _ (hs 0 1 (by decide)) (hs 0 2 (by decide)) (hs 0 3 (by decide))
    (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 2 3 (by decide))

private lemma jfourth_cumulant (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    {P : Measure JOm} [IsProbabilityMeasure P]
    {X : SchwartzMap JPt ℝ → JOm → ℝ} {Cq cm : ℝ} (hCq : 0 < Cq)
    (hcs : ∀ f : SchwartzMap JPt ℝ, HasCompactSupport (f : JPt → ℝ) →
      X f =ᵐ[P] (fun ω => ω f))
    (hlin : ∀ (a b : ℝ) (f g : SchwartzMap JPt ℝ),
      X (a • f + b • g) =ᵐ[P] (fun ω => a * X f ω + b * X g ω))
    (hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal, MemLp (fun ω : JOm => ω f) (p : ENNReal) P)
    (hmean : ∀ f : SchwartzMap JPt ℝ, (∫ ω, X f ω ∂P) = cm * ∫ x : JPt, f x ∂volume)
    (hLq : ∀ (f : SchwartzMap JPt ℝ) (q : ℝ), 2 ≤ q →
      Integrable (fun ω => |X f ω| ^ q) P ∧
      (∫ ω, |X f ω| ^ q ∂P) ^ (1 / q) ≤ Cq * (∫ x : JPt, |f x| ∂volume) +
        Cq * Real.sqrt q * Real.sqrt (∫ p : JPt × JPt, |f p.1| * |f p.2| *
          (Real.sqrt ((p.1.1 - p.2.1) ^ 2 + (p.1.2.1 - p.2.2.1) ^ 2 + (p.1.2.2 - p.2.2.2) ^ 2)) ^
            (-(2 * Δ)) ∂volume))
    {f : JPt → ℝ} (hf : JTest f)
    (hwick : ∀ g : Fin 4 → JPt → ℝ, (∀ l, JTest (g l)) →
      (∀ l₁ l₂, l₁ < l₂ → ∀ x ∈ tsupport (g l₁), ∀ y ∈ tsupport (g l₂), x.2.2 < y.2.2) →
      (∫ ω : JOm, ∏ l : Fin 4, (ω (g l) - ∫ ω' : JOm, ω' (g l) ∂P) ∂P) =
        (∫ ω : JOm, (ω (g 0) - ∫ ω' : JOm, ω' (g 0) ∂P) * (ω (g 1) - ∫ ω' : JOm, ω' (g 1) ∂P) ∂P) *
        (∫ ω : JOm, (ω (g 2) - ∫ ω' : JOm, ω' (g 2) ∂P) * (ω (g 3) - ∫ ω' : JOm, ω' (g 3) ∂P) ∂P) +
        (∫ ω : JOm, (ω (g 0) - ∫ ω' : JOm, ω' (g 0) ∂P) * (ω (g 2) - ∫ ω' : JOm, ω' (g 2) ∂P) ∂P) *
        (∫ ω : JOm, (ω (g 1) - ∫ ω' : JOm, ω' (g 1) ∂P) * (ω (g 3) - ∫ ω' : JOm, ω' (g 3) ∂P) ∂P) +
        (∫ ω : JOm, (ω (g 0) - ∫ ω' : JOm, ω' (g 0) ∂P) * (ω (g 3) - ∫ ω' : JOm, ω' (g 3) ∂P) ∂P) *
        (∫ ω : JOm, (ω (g 1) - ∫ ω' : JOm, ω' (g 1) ∂P) * (ω (g 2) - ∫ ω' : JOm, ω' (g 2) ∂P) ∂P)) :
    (∫ ω : JOm, (ω f) ^ 4 ∂P) - 4 * (∫ ω : JOm, (ω f) ^ 3 ∂P) * (∫ ω : JOm, ω f ∂P) -
      3 * (∫ ω : JOm, (ω f) ^ 2 ∂P) ^ 2 +
      12 * (∫ ω : JOm, (ω f) ^ 2 ∂P) * (∫ ω : JOm, ω f ∂P) ^ 2 -
      6 * (∫ ω : JOm, ω f ∂P) ^ 4 = 0 := by
  have h94 := sec5_ordered_wick_to_fourth_cumulant_vanishing_proof
  obtain ⟨C, hC0, hslab⟩ := jslab_moment Δ hΔ hCq hcs hev hmean hLq hf
  -- time support of `f`
  obtain ⟨T0, hT0', hT0⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ tsupport f, |x.2.2| < c := by
    obtain ⟨C, hC⟩ := hf.2.isCompact.exists_bound_of_continuousOn
      (f := fun x : JPt => x.2.2) (by fun_prop)
    refine ⟨|C| + 1, by positivity, fun x hx => ?_⟩
    have := hC x hx
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C]
  set a1 : ℝ := ∫ ω : JOm, ω f ∂P with ha1
  set c2 : ℝ := ∫ ω : JOm, (ω f - a1) ^ 2 ∂P with hc2
  set c4 : ℝ := ∫ ω : JOm, (ω f - a1) ^ 4 ∂P with hc4
  refine jcentered_cumulant hev hf a1 ha1 ?_
  change c4 - 3 * c2 ^ 2 = 0
  set T : ℝ := 2 * T0 + 2 with hT
  have hTnn : 0 ≤ T := by positivity
  have hbound : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      |c4 - 3 * c2 ^ 2| ≤ 24 * (2 * ((2 : ℕ) : ℝ) + 1) * C ^ 4 * T ^ 3 * δ := by
    intro δ hδ hδ1
    obtain ⟨-, hMδ, hχs, hχb, hχsupp, -, hχsum⟩ :=
      jslab_partition (t_min := -T0) (t_max := T0) (by linarith) hδ
    set M : ℕ := Nat.ceil ((T0 - -T0) / δ) + 1 with hM
    set χ : Fin M → ℝ → ℝ := fun a t =>
      Real.smoothTransition ((t - -T0) / δ - (a.1 : ℝ) + 1) -
      Real.smoothTransition ((t - -T0) / δ - (a.1 : ℝ)) with hχ
    let fs : Fin M → JPt → ℝ := fun a x => χ a x.2.2 * f x
    have hfs : ∀ a, JTest (fs a) := fun a =>
      ⟨((hχs a ⊤).comp (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) fun x : JPt => x.2.2)).mul hf.1,
        hf.2.mul_left⟩
    have hts : ∀ a, ∀ x ∈ tsupport (fs a),
        x.2.2 ∈ Set.Icc (-T0 + ((a.1 : ℝ) - 1) * δ) (-T0 + ((a.1 : ℝ) + 1) * δ) := by
      intro a x hx
      have hcl : IsClosed {x : JPt |
          x.2.2 ∈ Set.Icc (-T0 + ((a.1 : ℝ) - 1) * δ) (-T0 + ((a.1 : ℝ) + 1) * δ)} :=
        isClosed_Icc.preimage (by fun_prop)
      refine closure_minimal (fun y hy => ?_) hcl hx
      by_contra hcon
      exact hy (by simp only [fs]; rw [hχsupp a _ hcon, zero_mul])
    let mm : Fin M → ℝ := fun a => ∫ ω : JOm, ω (fs a) ∂P
    let Y : Fin M → JOm → ℝ := fun a ω => ω (fs a) - mm a
    have hYmem : ∀ a, MemLp (Y a) 4 P := fun a => by
      have h1 : MemLp (fun ω : JOm => ω (fs a)) 4 P := by simpa using hev _ (hfs a) 4
      exact h1.sub (memLp_const _)
    have hYm : ∀ a, AEStronglyMeasurable (Y a) P := fun a => (hYmem a).aestronglyMeasurable
    have hYi : ∀ a, Integrable (fun ω => (Y a ω) ^ 4) P := fun a => by
      have h1 := (hYmem a).integrable_norm_pow (p := 4) (by norm_num)
      refine h1.congr (Eventually.of_forall fun ω => ?_)
      simp only [Real.norm_eq_abs]
      exact Even.pow_abs (by decide) _
    have hYb : ∀ a, (∫ ω, (Y a ω) ^ 4 ∂P) ≤ C ^ 4 * δ ^ 4 := fun a =>
      (hslab δ (-T0 + (a.1 : ℝ) * δ) (χ a) (fs a) hδ (hfs a) (hχb a)
        (fun t ht => hχsupp a t (by convert ht using 3 <;> ring)) fun x => rfl).2
    obtain ⟨hQ, hR⟩ := h94.2.1 P measure_univ M Y C δ hC0 hδ.le hYm hYi hYb
    -- Wick identity on separated tuples
    have hWk : ∀ a b c d : Fin M, a.1 + 2 < b.1 → b.1 + 2 < c.1 → c.1 + 2 < d.1 →
        (∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂P) =
          (∫ ω, Y a ω * Y b ω ∂P) * (∫ ω, Y c ω * Y d ω ∂P) +
          (∫ ω, Y a ω * Y c ω ∂P) * (∫ ω, Y b ω * Y d ω ∂P) +
          (∫ ω, Y a ω * Y d ω ∂P) * (∫ ω, Y b ω * Y c ω ∂P) := by
      intro a b c d hab hbc hcd
      have hsep : ∀ u w : Fin M, u.1 + 2 < w.1 → ∀ x ∈ tsupport (fs u), ∀ y ∈ tsupport (fs w),
          x.2.2 < y.2.2 := by
        intro u w huw x hx y hy
        have h1 := (hts u x hx).2
        have h2 := (hts w y hy).1
        have h3 : (u.1 : ℝ) + 2 < (w.1 : ℝ) := by exact_mod_cast huw
        have h4 : ((u.1 : ℝ) + 1) * δ < ((w.1 : ℝ) - 1) * δ :=
          mul_lt_mul_of_pos_right (by linarith) hδ
        linarith
      have h := hwick ![fs a, fs b, fs c, fs d]
        (by intro l; fin_cases l; exacts [hfs a, hfs b, hfs c, hfs d])
        (by
          intro l₁ l₂ hl
          fin_cases l₁ <;> fin_cases l₂ <;>
            first
              | exact absurd hl (by decide)
              | exact hsep _ _ (by omega))
      simp only [Fin.prod_univ_four] at h
      exact h
    have hdisc := h94.1 M 2 C δ T (fun a b => ∫ ω, Y a ω * Y b ω ∂P)
      (fun a b c d => ∫ ω, Y a ω * Y b ω * Y c ω * Y d ω ∂P) hC0 hδ.le
      (hMδ.trans (by rw [hT]; linarith)) (fun a b => (hQ a b).2) (fun a b c d => (hR a b c d).2)
      (jwick_separated Y hWk)
    -- the slab sum is the centered field
    have hsumae : (fun ω : JOm => ω f) =ᵐ[P] fun ω => ∑ a, ω (fs a) := by
      refine jeval_sum_ae hcs hlin hf fs hfs fun x => ?_
      simp only [fs, ← Finset.sum_mul]
      by_cases hx : f x = 0
      · simp [hx]
      · have h2 := abs_lt.1 (hT0 x (subset_tsupport f hx))
        rw [hχsum _ ⟨h2.1.le, h2.2.le⟩, one_mul]
    have hevi : ∀ a, Integrable (fun ω : JOm => ω (fs a)) P := fun a => by
      simpa using jeval_pow_integrable hev (hfs a) 1
    have hmsum : a1 = ∑ a, mm a := by
      rw [ha1, integral_congr_ae hsumae, integral_finsetSum _ fun a _ => hevi a]
    have hS : (fun ω : JOm => ω f - a1) =ᵐ[P] fun ω => ∑ a, Y a ω := by
      filter_upwards [hsumae] with ω hω
      simp only [Y, Finset.sum_sub_distrib]
      rw [hω, hmsum]
    obtain ⟨hc2s, hc4s⟩ := jsum_moments Y hS (fun a b => (hQ a b).1) fun a b c d => (hR a b c d).1
    rw [hc2s, hc4s] at hdisc
    exact hdisc
  refine (h94.2.2.1 c2 0 c4 0 2 C T hC0 hTnn fun δ hδ => ?_).1
  refine (hbound (min δ 1) (lt_min hδ one_pos) (min_le_right _ _)).trans ?_
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)

/-! ### Main theorems -/

/-- **Section 5.1, Steps 2 (H1), 3' (H3), and 4' (H4): Jaffe Corollary VII.2 hypotheses from
Theorem F Part I.**
Takes ONLY clauses from Part I of Theorem F (word for word, shortened to the needed clauses) and
proves all three non-trivial hypotheses of `[Jaffe, Corollary VII.2]` / `[OSII, E'' -> R']`:
- **(H1) Regularity / Moment growth `(5.1)`:** `∃ (r : ℕ) (α β : ℝ)` (`0 < α`, `β = 1/2`) such
 that every `n`-fold product of `X_bar (f i)` (`f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ`) is
 integrable with `|∫ ∏ i, X_bar (f i) ∂P| ≤ α * (n ! : ℝ) ^ β * ∏ i, p_r (f i)` where
 `p_r f = ∑ a ∈ range (r+1), ∑ b ∈ range (r+1), SchwartzMap.seminorm ℝ a b f` (plus the explicit
 `(5.1)` `L^q` and `I_cont` bounds);
- **(H3) Exponential reflection positivity:** for every `n`, every `f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ`
 with `tsupport (f i) ⊆ {x | 0 < x.2.2}` and every `c : Fin n → ℂ`,
 `0 ≤ (∑ i, ∑ j, star (c i) * c j * L (f j - f_refl i)).re` where `L g = ∫ exp(i X_bar g) ∂P`;
- **(H4) Exponential clustering with rate `m`:** for all compactly supported smooth real `f, g`,
 `∃ C > 0, ∀ t ≥ 0, ‖L (f + g_t) - L f * L g‖ ≤ C * Real.exp (-m * t)`. -/
theorem sec5_steps2_3p_4p_jaffe_hypotheses_from_F_proof
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (m : ℝ) :
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
        (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
        (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
        ∀ ω, G ω = F (fun l => ω (f l))}
    let oneVec : H_OS := ι (fun _ => (1 : ℂ))
    let iVec : H_OS := ι (fun _ => Complex.I)
    let Centered : Set H_OS :=
      {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
    let L : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℂ :=
      fun f => ∫ ω, Complex.exp (Complex.I * (X_bar f ω : ℂ)) ∂P
    -- Part I clauses of Theorem F
    (∀ f, AEMeasurable (X_bar f) P) →
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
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
    @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi ϑ P P →
    (∀ a : ℝ × ℝ × ℝ,
      @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
        MeasurableSpace.pi MeasurableSpace.pi (transΩ a) P P) →
    (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) →
    0 < m →
    (∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t →
      ‖S_semi t v‖ ≤ Real.exp (-m * t) * ‖v‖) →
    -- Conclusion: (H1), (H3), and (H4)
    (∃ (r : ℕ) (C_1 C_2 : ℝ), 0 < C_1 ∧ 0 < C_2 ∧
      ∀ (n : ℕ) (f : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ),
        let p_r : SchwartzMap (ℝ × ℝ × ℝ) ℝ → ℝ := fun g =>
          ∑ a ∈ Finset.range (r + 1), ∑ b ∈ Finset.range (r + 1),
            SchwartzMap.seminorm ℝ a b g
        MeasureTheory.Integrable (fun ω => ∏ i : Fin n, X_bar (f i) ω) P ∧
        |∫ ω, ∏ i : Fin n, X_bar (f i) ω ∂P| ≤
          (C_1 * Real.sqrt ((n : ℝ) + 1)) ^ n * ∏ i : Fin n, p_r (f i) ∧
        |∫ ω, ∏ i : Fin n, X_bar (f i) ω ∂P| ≤
          C_2 ^ n * Real.sqrt (Nat.factorial n : ℝ) * ∏ i : Fin n, p_r (f i)) ∧
    (∀ (n : ℕ) (f f_refl : Fin n → SchwartzMap (ℝ × ℝ × ℝ) ℝ) (c : Fin n → ℂ),
      (∀ i, tsupport (f i : (ℝ × ℝ × ℝ) → ℝ) ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}) →
      (∀ i x, f_refl i x = f i (refl3 x)) →
      0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * L (f j - f_refl i)).re) ∧
    (∀ (f g : SchwartzMap (ℝ × ℝ × ℝ) ℝ),
      HasCompactSupport (f : (ℝ × ℝ × ℝ) → ℝ) →
      HasCompactSupport (g : (ℝ × ℝ × ℝ) → ℝ) →
      ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 ≤ t →
        ∀ (g_t : SchwartzMap (ℝ × ℝ × ℝ) ℝ), (∀ x, g_t x = g (trans3 (0, 0, t) x)) →
          ‖L (f + g_t) - L f * L g‖ ≤ C * Real.exp (-m * t)) := by
  intro K_cont I_cont IsTest IsPosTest refl3 trans3 ϑ transΩ τ 𝒜_cyl oneVec iVec Centered L
    hmeas hcs hlin hpart hϑ htrans hinner hS hm hgap
  have hpart' := hpart
  obtain ⟨C_proxy, C_var, c_mean, -, -, hF⟩ := hpart'
  have hexp : ∀ (f : SchwartzMap JPt ℝ) (a : ℝ),
      Integrable (fun ω => Real.exp (a * X_bar f ω)) P := fun f => (hF f).1
  obtain ⟨-, -, C_1, C_2, -, -, hC1, hC2, -, -, hmom⟩ :=
    sec5_step2_moment_growth_and_os_linear_growth_from_F_proof Δ hΔ P X_bar hmeas hlin hpart
  refine ⟨jH1 hC1 hC2 hmom, ?_, ?_⟩
  · exact fun n f f_refl c hf hrefl => jH3 hmeas hcs hlin hexp (fun f => (hF f).2.2.1)
      (fun f => (hF f).2.2.2) hinner n f f_refl c hf hrefl
  · exact fun f g hf hg => jH4 hcs hlin htrans hinner hS hm hgap f g hf hg

/-- **Section 5.1, Step 6' (Isometric embedding `j : H_W →L[ℝ] H_OS` from W9 + Theorem F Part I
+ Step 1, plus non-Gaussianity of the reconstructed Wightman field).**
From Part I of Theorem F, Step 1 (`J, V`), and clause `W9` of the cited reconstruction theorem
(ordered positive-time real compact tests `p : List ((ℝ × ℝ × ℝ) → ℝ) → H_W` with dense complex
span, reflected inner product, and intertwining `R t` and `U_sp a`):
1. Constructs an `ℝ`-linear isometry `j : H_W →L[ℝ] H_OS` (`∀ u v, ⟪j u, j v⟫_ℝ = (⟪u, v⟫_ℂ).re`)
 satisfying `j (p []) = oneVec`, `j (I • u) = J (j u)`, `j (R t u) = S_semi t (j u)` (`t ≥ 0`),
 `j (U_sp a u) = V a (j u)` (`a ∈ ℝ²`), and for every single `IsPosTest f` with `K`-truncation
 limit, `j (p [f]) = ι (fun ω => (ω f : ℂ))` (and `j (p [f] - (∫ ω f ∂P : ℂ) • p []) = ι (linCentered f)`);
2. Coincident-time strip removal for 4-point moments: if a reconstructed field agrees with `X_bar`
 on strictly time-ordered 4-tuples and satisfies the Gaussian Wick identity on strictly ordered
 4-tuples, then every `IsTest f` has vanishing fourth cumulant, contradicting Part I's
 non-Gaussianity. -/
theorem sec5_step6p_isometric_embedding_HW_into_HOS_and_nongaussian_proof
    (Δ : ℝ) (hΔ : 1 / 2 < Δ ∧ Δ < 3 / 4)
    (P : @MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi)
    [@MeasureTheory.IsProbabilityMeasure (((ℝ × ℝ × ℝ) → ℝ) → ℝ) MeasurableSpace.pi P]
    (X_bar : SchwartzMap (ℝ × ℝ × ℝ) ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ)
    (H_OS : Type) [NormedAddCommGroup H_OS] [InnerProductSpace ℝ H_OS] [CompleteSpace H_OS]
    (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
    (S_semi : ℝ → (H_OS →L[ℝ] H_OS))
    (J : H_OS →L[ℝ] H_OS)
    (V : ℝ × ℝ → (H_OS →L[ℝ] H_OS))
    (H_W : Type) [NormedAddCommGroup H_W] [InnerProductSpace ℂ H_W] [CompleteSpace H_W]
    (R_t : ℝ → (H_W →L[ℂ] H_W))
    (U_sp : ℝ × ℝ → (H_W →L[ℂ] H_W))
    (p_ord : List ((ℝ × ℝ × ℝ) → ℝ) → H_W) :
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let IsOrderedList : List ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun L =>
      (∀ f ∈ L, IsPosTest f) ∧
      ∀ (i j : Fin L.length), i < j →
        ∀ x ∈ tsupport (L.get i), ∀ y ∈ tsupport (L.get j), x.2.2 < y.2.2
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
        (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
        (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
        ∀ ω, G ω = F (fun l => ω (f l))}
    let oneVec : H_OS := ι (fun _ => (1 : ℂ))
    let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
    -- Part I of Theorem F + Step 1 (J, V)
    (∀ f, AEMeasurable (X_bar f) P) →
    (∀ f : SchwartzMap (ℝ × ℝ × ℝ) ℝ,
      HasCompactSupport ((f : SchwartzMap (ℝ × ℝ × ℝ) ℝ) : (ℝ × ℝ × ℝ) → ℝ) →
      X_bar f =ᵐ[P] (fun ω => ω f)) →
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
    @MeasureTheory.MeasurePreserving (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ)
      MeasurableSpace.pi MeasurableSpace.pi ϑ P P →
    (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
      @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) →
    (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S_semi t (ι G) = ι (fun ω => G (τ t ω))) →
    (∀ G ∈ 𝒜_cyl, J (ι G) = ι (fun ω => Complex.I * G ω)) →
    (∀ u : H_OS, J (J u) = -u) →
    (∀ u v : H_OS, @inner ℝ H_OS _ (J u) (J v) = @inner ℝ H_OS _ u v) →
    (∀ (a : ℝ × ℝ), ∀ G ∈ 𝒜_cyl, V a (ι G) = ι (fun ω => G (transΩ (a.1, a.2, 0) ω))) →
    -- W9 clauses of the cited reconstruction theorem
    closure (Submodule.span ℂ {v : H_W | ∃ L, IsOrderedList L ∧ v = p_ord L} : Set H_W) = Set.univ →
    (∀ L₁ L₂, IsOrderedList L₁ → IsOrderedList L₂ →
      @inner ℂ H_W _ (p_ord L₁) (p_ord L₂) =
        ((∫ ω, (L₁.map (fun f => ω (fun x => f (refl3 x)))).prod *
               (L₂.map (fun g => ω g)).prod ∂P : ℝ) : ℂ)) →
    (∀ t : ℝ, 0 ≤ t → ∀ L, IsOrderedList L →
      R_t t (p_ord L) = p_ord (L.map (fun f x => f (trans3 (0, 0, t) x)))) →
    (∀ (a : ℝ × ℝ) (L : List ((ℝ × ℝ × ℝ) → ℝ)), IsOrderedList L →
      U_sp a (p_ord L) = p_ord (L.map (fun f x => f (trans3 (a.1, a.2, 0) x)))) →
    -- Conclusion (Step 6': isometric embedding j + coincident-strip non-Gaussianity)
    (∃ j : H_W →L[ℝ] H_OS,
      (∀ u v : H_W, @inner ℝ H_OS _ (j u) (j v) = (@inner ℂ H_W _ u v).re) ∧
      (∀ u : H_W, j (Complex.I • u) = J (j u)) ∧
      j (p_ord []) = oneVec ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u : H_W, j (R_t t u) = S_semi t (j u)) ∧
      (∀ (a : ℝ × ℝ) (u : H_W), j (U_sp a u) = V a (j u)) ∧
      (∀ f, IsPosTest f →
        j (p_ord [f] - (((∫ ω, ω f ∂P : ℝ) : ℂ)) • p_ord []) = ι (linCentered f))) ∧
    (∀ f, IsTest f →
      (∀ g : Fin 4 → (ℝ × ℝ × ℝ) → ℝ,
        (∀ l, IsTest (g l)) →
        (∀ l₁ l₂, l₁ < l₂ → ∀ x ∈ tsupport (g l₁), ∀ y ∈ tsupport (g l₂), x.2.2 < y.2.2) →
        let m1 : Fin 4 → ℝ := fun l => ∫ ω, ω (g l) ∂P
        let c2 : Fin 4 → Fin 4 → ℝ := fun i j => ∫ ω, (ω (g i) - m1 i) * (ω (g j) - m1 j) ∂P
        (∫ ω, ∏ l : Fin 4, (ω (g l) - m1 l) ∂P) =
          c2 0 1 * c2 2 3 + c2 0 2 * c2 1 3 + c2 0 3 * c2 1 2) →
      let a1 := ∫ ω, ω f ∂P
      let a2 := ∫ ω, (ω f) ^ 2 ∂P
      let a3 := ∫ ω, (ω f) ^ 3 ∂P
      let a4 := ∫ ω, (ω f) ^ 4 ∂P
      a4 - 4 * a3 * a1 - 3 * a2 ^ 2 + 12 * a2 * a1 ^ 2 - 6 * a1 ^ 4 = 0) := by
  intro K_cont I_cont IsTest IsPosTest IsOrderedList refl3 trans3 ϑ transΩ τ 𝒜_cyl oneVec
    linCentered hmeas hcs hlin hpart hϑ hinner hS hJ hJJ hJi hV hdense hgram hR hU
  have hpart' := hpart
  obtain ⟨C_proxy, C_var, c_mean, -, -, hF⟩ := hpart'
  have hexp : ∀ (f : SchwartzMap JPt ℝ) (a : ℝ),
      Integrable (fun ω => Real.exp (a * X_bar f ω)) P := fun f => (hF f).1
  have hev : ∀ f : JPt → ℝ, JTest f → ∀ p : NNReal,
      MemLp (fun ω : JOm => ω f) (p : ENNReal) P := fun f hf p => jeval_memLp hcs hexp hf p
  obtain ⟨C_q, -, -, -, hCq, -, -, -, hLq, -, -⟩ :=
    sec5_step2_moment_growth_and_os_linear_growth_from_F_proof Δ hΔ P X_bar hmeas hlin hpart
  refine ⟨jstep6_embedding hev hϑ hinner hS hJ hJJ hJi hV hdense hgram hR hU, ?_⟩
  intro f hf hwick
  exact jfourth_cumulant Δ hΔ hCq hcs hlin hev (fun f => (hF f).2.2.2) hLq hf hwick

end IsingStableParticles.Proofs
