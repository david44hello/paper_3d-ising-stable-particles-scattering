-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Proofs.Wave4ScatteringAndOS
public import IsingStableParticles.Proofs.Wave6WickDescentAndResolvent

/-!
# Concrete `(1, 2)` Poincaré Unitary Mass-Shell Action & Boost-Invariant Weighted Two-Particle Measure

This module proves:
- `sec5_lorentz_poincare_unitary_mass_shell_and_weighted_two_particle_proof`:
 1. Exact two-sided invertibility and `MeasurePreserving` invariance of general-direction `(1, 2)`
 Lorentz spatial boosts on the bare mass-shell measure `μ_m`, unitary preservation of one-particle
 `L²(μ_m)` Bochner inner products and `L²` seminorms, exact 3D Poincaré semidirect-product
 phase covariance `poincarePhase x (boostSpatial (-s) p) = poincarePhase (boostVec s x) p`,
 and unitarity of spacetime translations on `L²(μ_m)`.
 2. Exact diagonal boost invariance and bosonic exchange (`Prod.swap`) invariance of the
 two-particle product mass-shell measure `μ_m.prod μ_m`, distinct-velocity preservation,
 unitary preservation of two-particle `L²(μ_m.prod μ_m)` inner products, two-particle
 Poincaré phase covariance, and preservation of bosonic exchange symmetry.
 3. Exact boost invariance and (when `w` is exchange-symmetric) exchange invariance of the
 concrete weighted two-particle spectral measure `μ₂`, exact density factorization
 `μ₂ = (μ_m.prod μ_m).withDensity (ENNReal.ofReal ∘ w)`, and all seven measure/support
 conclusions (`μ₂ ≪ volume`, positivity on open sets meeting `q.1 ≠ q.2`, pushforward
 `ν = Measure.map (twoParticleInvMass m) μ₂ ≪ volume`, atomlessness, vanishing on `(-∞, 2m)`,
 positivity on open intervals meeting `[2m, ∞)`, and `measureSupport ν = Set.Ici (2 * m)`).
 4. Strict threshold separation `2 * m < twoParticleInvMass m q` for distinct velocities `q.1 ≠ q.2`
 (via the exact Lagrange identity `m² ‖q₁ - q₂‖² + (q₁.1 q₂.2 - q₁.2 q₂.1)² > 0`), exchange
 symmetry of `twoParticleInvMass m`, and non-vacuous construction of boost-invariant,
 exchange-symmetric continuous two-particle weights `w(q) = g (twoParticleInvMass m q)`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

private lemma massShell_measure_sigmaFinite (m : ℝ) (hm : 0 < m) :
    MeasureTheory.SigmaFinite
      (MeasureTheory.volume.withDensity (fun p : ℝ × ℝ =>
        ENNReal.ofReal (1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2))))) := by
  let μ_m := MeasureTheory.volume.withDensity (fun p : ℝ × ℝ =>
    ENNReal.ofReal (1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2))))
  let c : ENNReal := ENNReal.ofReal (1 / (2 * m))
  refine ⟨⟨⟨fun n : ℕ => Metric.ball (0 : ℝ × ℝ) ((n : ℝ) + 1),
    fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · have hmeas : MeasurableSet (Metric.ball (0 : ℝ × ℝ) ((n : ℝ) + 1)) :=
      Metric.isOpen_ball.measurableSet
    change μ_m (Metric.ball (0 : ℝ × ℝ) ((n : ℝ) + 1)) < ⊤
    rw [MeasureTheory.withDensity_apply _ hmeas]
    have hpt : ∀ p : ℝ × ℝ,
        ENNReal.ofReal (1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2))) ≤ c := fun p => by
      apply ENNReal.ofReal_le_ofReal
      have hsq : m ≤ Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2) := by
        calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
          _ ≤ Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    calc ∫⁻ p in Metric.ball (0 : ℝ × ℝ) ((n : ℝ) + 1),
            ENNReal.ofReal (1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)))
        ≤ ∫⁻ _ in Metric.ball (0 : ℝ × ℝ) ((n : ℝ) + 1), c :=
            MeasureTheory.setLIntegral_mono' hmeas fun p _ => hpt p
      _ = c * MeasureTheory.volume (Metric.ball (0 : ℝ × ℝ) ((n : ℝ) + 1)) := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top MeasureTheory.measure_ball_lt_top
  · ext p
    simp only [Set.mem_iUnion, Metric.mem_ball, Set.mem_univ, iff_true]
    refine ⟨Nat.floor (dist p 0), ?_⟩
    exact Nat.lt_floor_add_one (dist p 0)

private lemma massShell_density_measurable (m : ℝ) (hm : 0 < m) :
    Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)))) := by
  have hsq : Continuous (fun p : ℝ × ℝ => Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)) :=
    Real.continuous_sqrt.comp
      ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))
  have hreal : Continuous (fun p : ℝ × ℝ => 1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2))) :=
    continuous_const.div (continuous_const.mul hsq) fun p =>
      (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))).ne'
  exact ENNReal.continuous_ofReal.measurable.comp hreal.measurable

private lemma twoParticleInvMass_gt_two_m_of_ne (m : ℝ) (hm : 0 < m)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) (hne : q.1 ≠ q.2) :
    2 * m < twoParticleInvMass m q := by
  unfold twoParticleInvMass MinkowskiVec.normSq MinkowskiVec.dot
    MinkowskiVec.add MinkowskiVec.onShell
  set ω₁ := Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2)
  set ω₂ := Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)
  have hω₁_pos : 0 < ω₁ := Real.sqrt_pos.mpr (by positivity)
  have hω₂_pos : 0 < ω₂ := Real.sqrt_pos.mpr (by positivity)
  have hω₁_sq : ω₁ ^ 2 = m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hω₂_sq : ω₂ ^ 2 = m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff_pos : 0 < (q.1.1 - q.2.1) ^ 2 + (q.1.2 - q.2.2) ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : q.1.1 - q.2.1 = 0 := by nlinarith [sq_nonneg (q.1.1 - q.2.1), sq_nonneg (q.1.2 - q.2.2)]
    have h2 : q.1.2 - q.2.2 = 0 := by nlinarith [sq_nonneg (q.1.1 - q.2.1), sq_nonneg (q.1.2 - q.2.2)]
    exact hne (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))
  have hlag : (ω₁ * ω₂) ^ 2 - (m ^ 2 + q.1.1 * q.2.1 + q.1.2 * q.2.2) ^ 2 =
      m ^ 2 * ((q.1.1 - q.2.1) ^ 2 + (q.1.2 - q.2.2) ^ 2) +
        (q.1.1 * q.2.2 - q.1.2 * q.2.1) ^ 2 := by
    rw [mul_pow, hω₁_sq, hω₂_sq]
    ring
  have hsq_lt : (m ^ 2 + q.1.1 * q.2.1 + q.1.2 * q.2.2) ^ 2 < (ω₁ * ω₂) ^ 2 := by
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
    have hpos : 0 < m ^ 2 * ((q.1.1 - q.2.1) ^ 2 + (q.1.2 - q.2.2) ^ 2) +
        (q.1.1 * q.2.2 - q.1.2 * q.2.1) ^ 2 := by
      nlinarith [sq_nonneg (q.1.1 * q.2.2 - q.1.2 * q.2.1)]
    linarith
  have hlt_inner : m ^ 2 + q.1.1 * q.2.1 + q.1.2 * q.2.2 < ω₁ * ω₂ := by
    have hrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_pos hω₁_pos hω₂_pos).le] at hrt
    exact lt_of_le_of_lt (le_abs_self _) hrt
  have hnorm_gt : (2 * m) ^ 2 <
      (ω₁ + ω₂) * (ω₁ + ω₂) - (q.1.1 + q.2.1) * (q.1.1 + q.2.1) -
        (q.1.2 + q.2.2) * (q.1.2 + q.2.2) := by
    have hcalc : (ω₁ + ω₂) * (ω₁ + ω₂) - (q.1.1 + q.2.1) * (q.1.1 + q.2.1) -
        (q.1.2 + q.2.2) * (q.1.2 + q.2.2) =
        2 * m ^ 2 + 2 * (ω₁ * ω₂ - q.1.1 * q.2.1 - q.1.2 * q.2.2) := by
      have h1 : ω₁ * ω₁ = m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2 := by simpa [sq] using hω₁_sq
      have h2 : ω₂ * ω₂ = m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 := by simpa [sq] using hω₂_sq
      nlinarith
    linarith
  calc 2 * m = Real.sqrt ((2 * m) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ < Real.sqrt ((ω₁ + ω₂) * (ω₁ + ω₂) - (q.1.1 + q.2.1) * (q.1.1 + q.2.1) -
          (q.1.2 + q.2.2) * (q.1.2 + q.2.2)) := Real.sqrt_lt_sqrt (by positivity) hnorm_gt

theorem sec5_lorentz_poincare_unitary_mass_shell_and_weighted_two_particle_proof :
    ∀ (m c s θ : ℝ), 0 < m → 0 < c → c ^ 2 - s ^ 2 = 1 →
      let rotVec : ℝ → MinkowskiVec → MinkowskiVec := fun α k =>
        ⟨k.e, Real.cos α * k.p1 - Real.sin α * k.p2, Real.sin α * k.p1 + Real.cos α * k.p2⟩
      let boostVec1 : ℝ → MinkowskiVec → MinkowskiVec := fun s' k =>
        ⟨c * k.e + s' * k.p1, c * k.p1 + s' * k.e, k.p2⟩
      let boostVec : ℝ → MinkowskiVec → MinkowskiVec := fun s' k =>
        rotVec θ (boostVec1 s' (rotVec (-θ) k))
      let rot2D : ℝ → ℝ × ℝ → ℝ × ℝ := fun α p =>
        (Real.cos α * p.1 - Real.sin α * p.2, Real.sin α * p.1 + Real.cos α * p.2)
      let boostSpatial1 : ℝ → ℝ × ℝ → ℝ × ℝ := fun s' p =>
        (c * p.1 + s' * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2), p.2)
      let boostSpatial : ℝ → ℝ × ℝ → ℝ × ℝ := fun s' p =>
        rot2D θ (boostSpatial1 s' (rot2D (-θ) p))
      let μ_m : MeasureTheory.Measure (ℝ × ℝ) :=
        MeasureTheory.volume.withDensity (fun p : ℝ × ℝ =>
          ENNReal.ofReal (1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2))))
      let poincarePhase : MinkowskiVec → ℝ × ℝ → ℂ := fun x p =>
        Complex.exp (Complex.I * ((x.dot (MinkowskiVec.onShell m p.1 p.2) : ℝ) : ℂ))
      -- 1. Invertibility, measure preservation, 1-particle L²(μ_m) unitarity & Poincaré covariance
      ((∀ p : ℝ × ℝ,
          boostSpatial (-s) (boostSpatial s p) = p ∧
          boostSpatial s (boostSpatial (-s) p) = p) ∧
        MeasureTheory.MeasurePreserving (boostSpatial s) μ_m μ_m ∧
        (∀ ψ₁ ψ₂ : ℝ × ℝ → ℂ,
          (∫ p, star (ψ₁ (boostSpatial (-s) p)) * ψ₂ (boostSpatial (-s) p) ∂μ_m) =
            ∫ p, star (ψ₁ p) * ψ₂ p ∂μ_m) ∧
        (∀ ψ : ℝ × ℝ → ℂ,
          (∫⁻ p, ‖ψ (boostSpatial (-s) p)‖ₑ ^ 2 ∂μ_m) = ∫⁻ p, ‖ψ p‖ₑ ^ 2 ∂μ_m) ∧
        (∀ (x : MinkowskiVec) (p : ℝ × ℝ),
          poincarePhase x (boostSpatial (-s) p) = poincarePhase (boostVec s x) p ∧
          ‖poincarePhase x p‖ = 1) ∧
        (∀ (x : MinkowskiVec) (ψ₁ ψ₂ : ℝ × ℝ → ℂ),
          (∫ p, star (poincarePhase x p * ψ₁ p) * (poincarePhase x p * ψ₂ p) ∂μ_m) =
            ∫ p, star (ψ₁ p) * ψ₂ p ∂μ_m)) ∧
      -- 2. Two-particle product measure invariance, bosonic exchange & Poincaré covariance
      (MeasureTheory.MeasurePreserving
          (Prod.map (boostSpatial s) (boostSpatial s)) (μ_m.prod μ_m) (μ_m.prod μ_m) ∧
        MeasureTheory.MeasurePreserving Prod.swap (μ_m.prod μ_m) (μ_m.prod μ_m) ∧
        (∀ q : (ℝ × ℝ) × (ℝ × ℝ), q.1 ≠ q.2 ↔ boostSpatial s q.1 ≠ boostSpatial s q.2) ∧
        (∀ ψ₁ ψ₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℂ,
          (∫ q, star (ψ₁ (boostSpatial (-s) q.1, boostSpatial (-s) q.2)) *
              ψ₂ (boostSpatial (-s) q.1, boostSpatial (-s) q.2) ∂(μ_m.prod μ_m)) =
            ∫ q, star (ψ₁ q) * ψ₂ q ∂(μ_m.prod μ_m)) ∧
        (∀ (x : MinkowskiVec) (q : (ℝ × ℝ) × (ℝ × ℝ)),
          poincarePhase x (boostSpatial (-s) q.1) * poincarePhase x (boostSpatial (-s) q.2) =
            poincarePhase (boostVec s x) q.1 * poincarePhase (boostVec s x) q.2) ∧
        (∀ ψ : (ℝ × ℝ) × (ℝ × ℝ) → ℂ,
          (∀ q : (ℝ × ℝ) × (ℝ × ℝ), ψ (q.2, q.1) = ψ q) →
          ∀ q : (ℝ × ℝ) × (ℝ × ℝ), ψ (boostSpatial (-s) q.2, boostSpatial (-s) q.1) =
            ψ (boostSpatial (-s) q.1, boostSpatial (-s) q.2))) ∧
      -- 3. Boost-invariant & exchange-symmetric weighted two-particle spectral measure (#78 + #96)
      (∀ w : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ,
        Continuous w → (∀ q, 0 ≤ w q) → (∀ q, q.1 ≠ q.2 → 0 < w q) →
        (∀ q, w (boostSpatial s q.1, boostSpatial s q.2) = w q) →
        let μ₂ : MeasureTheory.Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
          MeasureTheory.volume.withDensity (fun q => ENNReal.ofReal
            (w q / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
              Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))))
        let ν : MeasureTheory.Measure ℝ := MeasureTheory.Measure.map (twoParticleInvMass m) μ₂
        μ₂ = (μ_m.prod μ_m).withDensity (fun q => ENNReal.ofReal (w q)) ∧
        MeasureTheory.Measure.map (Prod.map (boostSpatial s) (boostSpatial s)) μ₂ = μ₂ ∧
        ((∀ q, w (q.2, q.1) = w q) → MeasureTheory.Measure.map Prod.swap μ₂ = μ₂) ∧
        MeasureTheory.Measure.AbsolutelyContinuous μ₂ MeasureTheory.volume ∧
        (∀ V : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsOpen V → (∃ q ∈ V, q.1 ≠ q.2) → 0 < μ₂ V) ∧
        MeasureTheory.Measure.AbsolutelyContinuous ν MeasureTheory.volume ∧
        (∀ M : ℝ, ν {M} = 0) ∧
        ν (Set.Iio (2 * m)) = 0 ∧
        (∀ M : ℝ, 2 * m ≤ M → ∀ ε : ℝ, 0 < ε → 0 < ν (Set.Ioo (M - ε) (M + ε))) ∧
        measureSupport ν = Set.Ici (2 * m)) ∧
      -- 4. Strict threshold separation & canonical non-vacuous invariant two-particle weights
      ((∀ q : (ℝ × ℝ) × (ℝ × ℝ),
          twoParticleInvMass m (q.2, q.1) = twoParticleInvMass m q ∧
          (q.1 ≠ q.2 → 2 * m < twoParticleInvMass m q)) ∧
        (∀ g : ℝ → ℝ, Continuous g → (∀ M, 0 ≤ g M) → (∀ M, 2 * m < M → 0 < g M) →
          let w := fun q : (ℝ × ℝ) × (ℝ × ℝ) => g (twoParticleInvMass m q)
          Continuous w ∧ (∀ q, 0 ≤ w q) ∧ (∀ q, q.1 ≠ q.2 → 0 < w q) ∧
          (∀ q, w (boostSpatial s q.1, boostSpatial s q.2) = w q) ∧
          (∀ q, w (q.2, q.1) = w q))) := by
  intro m c s θ hm hc hcs
    rotVec boostVec1 boostVec rot2D boostSpatial1 boostSpatial μ_m poincarePhase
  -- Extract `#96` Part 2 for both `+s` and `-s`
  have hcs_neg : c ^ 2 - (-s) ^ 2 = 1 := by linarith
  have h96_pos := sec5_os_hille_yosida_resolvent_and_lorentz_measure_invariance_proof.2
    m c s θ hm hc hcs
  have h96_neg := sec5_os_hille_yosida_resolvent_and_lorentz_measure_invariance_proof.2
    m c (-s) θ hm hc hcs_neg
  have hdot_pos : ∀ k l : MinkowskiVec, (boostVec s k).dot (boostVec s l) = k.dot l :=
    h96_pos.1
  have hintertwine_pos : ∀ p : ℝ × ℝ,
      boostVec s (MinkowskiVec.onShell m p.1 p.2) =
        MinkowskiVec.onShell m (boostSpatial s p).1 (boostSpatial s p).2 :=
    h96_pos.2.2.1
  have hinv_mass_pos : ∀ q : (ℝ × ℝ) × (ℝ × ℝ),
      twoParticleInvMass m (boostSpatial s q.1, boostSpatial s q.2) = twoParticleInvMass m q :=
    h96_pos.2.2.2.1
  have hmeas_pos : MeasureTheory.Measure.map (boostSpatial s) μ_m = μ_m :=
    h96_pos.2.2.2.2
  have hintertwine_neg : ∀ p : ℝ × ℝ,
      boostVec (-s) (MinkowskiVec.onShell m p.1 p.2) =
        MinkowskiVec.onShell m (boostSpatial (-s) p).1 (boostSpatial (-s) p).2 :=
    h96_neg.2.2.1
  have hmeas_neg : MeasureTheory.Measure.map (boostSpatial (-s)) μ_m = μ_m :=
    h96_neg.2.2.2.2
  -- Continuity of `rot2D`, `boostSpatial1`, `boostSpatial`
  have hcont_rot : ∀ α : ℝ, Continuous (rot2D α) := fun α =>
    ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).prodMk
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  have hcont_bs : ∀ s' : ℝ, Continuous (boostSpatial s') := fun s' => by
    have hsq : Continuous (fun p : ℝ × ℝ => Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)) :=
      Real.continuous_sqrt.comp
        ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))
    have hb1 : Continuous (boostSpatial1 s') :=
      ((continuous_const.mul continuous_fst).add (continuous_const.mul hsq)).prodMk continuous_snd
    exact (hcont_rot θ).comp (hb1.comp (hcont_rot (-θ)))
  -- Exact two-sided inverse on `MinkowskiVec` and `ℝ × ℝ`
  have hrotVec_inv : ∀ α k, rotVec (-α) (rotVec α k) = k := fun α k => by
    have hsc := Real.cos_sq_add_sin_sq α
    dsimp [rotVec]
    simp only [Real.cos_neg, Real.sin_neg]
    cases k with | mk e p1 p2 =>
      congr 1
      · linear_combination p1 * hsc
      · linear_combination p2 * hsc
  have hrotVec_inv' : ∀ α k, rotVec α (rotVec (-α) k) = k := fun α k => by
    simpa [neg_neg] using hrotVec_inv (-α) k
  have hboostVec_inv : ∀ s' k, c ^ 2 - s' ^ 2 = 1 → boostVec (-s') (boostVec s' k) = k := by
    intro s' k hs'
    dsimp [boostVec]
    rw [hrotVec_inv]
    have hb1 : boostVec1 (-s') (boostVec1 s' (rotVec (-θ) k)) = rotVec (-θ) k := by
      dsimp [boostVec1]
      cases rotVec (-θ) k with | mk e p1 p2 =>
        congr 1
        · linear_combination e * hs'
        · linear_combination p1 * hs'
    rw [hb1, hrotVec_inv']
  have hbs_inv_lr : ∀ p : ℝ × ℝ, boostSpatial (-s) (boostSpatial s p) = p := fun p => by
    have h1 : MinkowskiVec.onShell m (boostSpatial (-s) (boostSpatial s p)).1
          (boostSpatial (-s) (boostSpatial s p)).2 =
        MinkowskiVec.onShell m p.1 p.2 := by
      rw [← hintertwine_neg, ← hintertwine_pos, hboostVec_inv s _ hcs]
    have hp1 := congrArg MinkowskiVec.p1 h1
    have hp2 := congrArg MinkowskiVec.p2 h1
    exact Prod.ext hp1 hp2
  have hbs_inv_rl : ∀ p : ℝ × ℝ, boostSpatial s (boostSpatial (-s) p) = p := fun p => by
    have h1 : MinkowskiVec.onShell m (boostSpatial s (boostSpatial (-s) p)).1
          (boostSpatial s (boostSpatial (-s) p)).2 =
        MinkowskiVec.onShell m p.1 p.2 := by
      have hinv := hboostVec_inv (-s) (MinkowskiVec.onShell m p.1 p.2) hcs_neg
      rw [neg_neg] at hinv
      rw [← hintertwine_pos, ← hintertwine_neg, hinv]
    have hp1 := congrArg MinkowskiVec.p1 h1
    have hp2 := congrArg MinkowskiVec.p2 h1
    exact Prod.ext hp1 hp2
  -- Measurable equivalence for `boostSpatial (-s)` and `boostSpatial s`
  let eqv_neg : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := boostSpatial (-s)
      invFun := boostSpatial s
      left_inv := hbs_inv_rl
      right_inv := hbs_inv_lr
      measurable_toFun := (hcont_bs (-s)).measurable
      measurable_invFun := (hcont_bs s).measurable }
  let eqv_pos : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := eqv_neg.symm
  have hmp_pos : MeasureTheory.MeasurePreserving (boostSpatial s) μ_m μ_m :=
    ⟨(hcont_bs s).measurable, hmeas_pos⟩
  have hmp_neg : MeasureTheory.MeasurePreserving (boostSpatial (-s)) μ_m μ_m :=
    ⟨(hcont_bs (-s)).measurable, hmeas_neg⟩
  have : MeasureTheory.SigmaFinite μ_m := massShell_measure_sigmaFinite m hm
  -- Two-particle measurable equivalences & measure preservation
  let eqv2_neg : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) :=
    MeasurableEquiv.prodCongr eqv_neg eqv_neg
  let eqv2_pos : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) := eqv2_neg.symm
  have hmp2_pos : MeasureTheory.MeasurePreserving
      (Prod.map (boostSpatial s) (boostSpatial s)) (μ_m.prod μ_m) (μ_m.prod μ_m) :=
    hmp_pos.prod hmp_pos
  have hmp2_neg : MeasureTheory.MeasurePreserving
      (Prod.map (boostSpatial (-s)) (boostSpatial (-s))) (μ_m.prod μ_m) (μ_m.prod μ_m) :=
    hmp_neg.prod hmp_neg
  have hmp_swap : MeasureTheory.MeasurePreserving Prod.swap (μ_m.prod μ_m) (μ_m.prod μ_m) :=
    MeasureTheory.Measure.measurePreserving_swap
  -- Phase covariance helper
  have hphase_cov : ∀ (x : MinkowskiVec) (p : ℝ × ℝ),
      poincarePhase x (boostSpatial (-s) p) = poincarePhase (boostVec s x) p := fun x p => by
    dsimp [poincarePhase]
    have hdot_eq : x.dot (MinkowskiVec.onShell m (boostSpatial (-s) p).1 (boostSpatial (-s) p).2) =
        (boostVec s x).dot (MinkowskiVec.onShell m p.1 p.2) := by
      rw [← hintertwine_neg p]
      have h1 := hdot_pos x (boostVec (-s) (MinkowskiVec.onShell m p.1 p.2))
      have hinv := hboostVec_inv (-s) (MinkowskiVec.onShell m p.1 p.2) hcs_neg
      rw [neg_neg] at hinv
      rw [hinv] at h1
      exact h1.symm
    rw [hdot_eq]
  have hphase_norm : ∀ (x : MinkowskiVec) (p : ℝ × ℝ), ‖poincarePhase x p‖ = 1 := fun x p => by
    dsimp [poincarePhase]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  -- Exact product density formula: `μ_m.prod μ_m = volume.withDensity (fun q => 1 / (4 ω₁ ω₂))`
  have hprod_density : μ_m.prod μ_m =
      MeasureTheory.volume.withDensity (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        ENNReal.ofReal (1 / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
          Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)))) := by
    let ρ : ℝ × ℝ → ENNReal := fun p =>
      ENNReal.ofReal (1 / (2 * Real.sqrt (m ^ 2 + p.1 ^ 2 + p.2 ^ 2)))
    have hρ_meas : Measurable ρ := massShell_density_measurable m hm
    have hprod_meas : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        ENNReal.ofReal (1 / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
          Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)))) := by
      have heq : (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          ENNReal.ofReal (1 / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
            Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)))) =
          fun q => ρ q.1 * ρ q.2 := by
        funext q
        dsimp [ρ]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [heq]
      exact (hρ_meas.comp measurable_fst).mul (hρ_meas.comp measurable_snd)
    ext E hE
    rw [MeasureTheory.Measure.prod_apply hE,
      MeasureTheory.withDensity_apply _ hE,
      ← MeasureTheory.lintegral_indicator hE,
      MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.lintegral_prod _ (hprod_meas.indicator hE).aemeasurable]
    have hslice_eq : (fun x : ℝ × ℝ => (MeasureTheory.volume.withDensity ρ) (Prod.mk x ⁻¹' E)) =
        fun x : ℝ × ℝ => ∫⁻ y : ℝ × ℝ, E.indicator (fun q => ρ q.2) (x, y) := by
      funext x
      have hEx : MeasurableSet (Prod.mk x ⁻¹' E) := measurable_prodMk_left hE
      rw [MeasureTheory.withDensity_apply _ hEx, ← MeasureTheory.lintegral_indicator hEx]
      refine MeasureTheory.lintegral_congr fun y => ?_
      by_cases hmem : (x, y) ∈ E
      · have hmem' : y ∈ Prod.mk x ⁻¹' E := hmem
        rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
      · have hmem' : y ∉ Prod.mk x ⁻¹' E := hmem
        rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
    have hslice_meas : Measurable (fun x : ℝ × ℝ => (MeasureTheory.volume.withDensity ρ) (Prod.mk x ⁻¹' E)) := by
      rw [hslice_eq]
      exact ((hρ_meas.comp measurable_snd).indicator hE).lintegral_prod_right'
    change ∫⁻ x, (MeasureTheory.volume.withDensity ρ) (Prod.mk x ⁻¹' E) ∂(MeasureTheory.volume.withDensity ρ) = _
    rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ hρ_meas hslice_meas]
    refine MeasureTheory.lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]
    have hEx : MeasurableSet (Prod.mk x ⁻¹' E) := measurable_prodMk_left hE
    rw [MeasureTheory.withDensity_apply _ hEx,
      ← MeasureTheory.lintegral_indicator hEx,
      ← MeasureTheory.lintegral_const_mul _ (hρ_meas.indicator hEx)]
    refine MeasureTheory.lintegral_congr fun y => ?_
    by_cases hmem : (x, y) ∈ E
    · have hmem' : y ∈ Prod.mk x ⁻¹' E := hmem
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
      dsimp [ρ]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · have hmem' : y ∉ Prod.mk x ⁻¹' E := hmem
      rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: 1-particle invertibility, measure preservation, L² unitarity & Poincaré covariance
    refine ⟨fun p => ⟨hbs_inv_lr p, hbs_inv_rl p⟩, hmp_pos, ?_, ?_, ?_, ?_⟩
    · intro ψ₁ ψ₂
      exact hmp_neg.integral_comp' (f := eqv_neg) (g := fun p => star (ψ₁ p) * ψ₂ p)
    · intro ψ
      exact hmp_neg.lintegral_comp_emb eqv_neg.measurableEmbedding (fun p => ‖ψ p‖ₑ ^ 2)
    · intro x p
      exact ⟨hphase_cov x p, hphase_norm x p⟩
    · intro x ψ₁ ψ₂
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      have hunit : star (poincarePhase x p) * poincarePhase x p = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hphase_norm x p]
        norm_num
      calc star (poincarePhase x p * ψ₁ p) * (poincarePhase x p * ψ₂ p)
          = (star (poincarePhase x p) * poincarePhase x p) * (star (ψ₁ p) * ψ₂ p) := by
            rw [star_mul]; ring
        _ = 1 * (star (ψ₁ p) * ψ₂ p) := by rw [hunit]
        _ = star (ψ₁ p) * ψ₂ p := one_mul _
  · -- Part 2: Two-particle product invariance, exchange & Poincaré covariance
    refine ⟨hmp2_pos, hmp_swap, ?_, ?_, ?_, ?_⟩
    · intro q
      constructor
      · intro hne heq
        apply hne
        have h1 := congrArg (boostSpatial (-s)) heq
        rwa [hbs_inv_lr, hbs_inv_lr] at h1
      · intro hne heq
        exact hne (congrArg (boostSpatial s) heq)
    · intro ψ₁ ψ₂
      exact hmp2_neg.integral_comp' (f := eqv2_neg) (g := fun q => star (ψ₁ q) * ψ₂ q)
    · intro x q
      rw [hphase_cov x q.1, hphase_cov x q.2]
    · intro ψ hsym q
      exact hsym (boostSpatial (-s) q.1, boostSpatial (-s) q.2)
  · -- Part 3: Boost-invariant & exchange-symmetric weighted two-particle spectral measure
    intro w hw_cont hw_nn hw_pos hw_boost μ₂ ν
    have hw_meas : Measurable (fun q => ENNReal.ofReal (w q)) :=
      ENNReal.continuous_ofReal.measurable.comp hw_cont.measurable
    have hμ₂_eq : μ₂ = (μ_m.prod μ_m).withDensity (fun q => ENNReal.ofReal (w q)) := by
      rw [hprod_density]
      have hbase_meas : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          ENNReal.ofReal (1 / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
            Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)))) := by
        have h1 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
            Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2)) :=
          Real.continuous_sqrt.comp
            ((continuous_const.add ((continuous_fst.comp continuous_fst).pow 2)).add
              ((continuous_snd.comp continuous_fst).pow 2))
        have h2 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
            Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) :=
          Real.continuous_sqrt.comp
            ((continuous_const.add ((continuous_fst.comp continuous_snd).pow 2)).add
              ((continuous_snd.comp continuous_snd).pow 2))
        have hreal : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
            1 / (4 * Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) *
              Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2))) :=
          continuous_const.div ((continuous_const.mul h1).mul h2) fun q =>
            (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity)))
              (Real.sqrt_pos.mpr (by positivity))).ne'
        exact ENNReal.continuous_ofReal.measurable.comp hreal.measurable
      ext E hE
      dsimp only [μ₂]
      rw [MeasureTheory.withDensity_apply _ hE, MeasureTheory.withDensity_apply _ hE,
        ← MeasureTheory.lintegral_indicator hE, ← MeasureTheory.lintegral_indicator hE,
        MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ hbase_meas (hw_meas.indicator hE)]
      refine MeasureTheory.lintegral_congr fun q => ?_
      simp only [Pi.mul_apply]
      by_cases hmem : q ∈ E
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]
    have hμ₂_boost : MeasureTheory.Measure.map
        (Prod.map (boostSpatial s) (boostSpatial s)) μ₂ = μ₂ := by
      rw [hμ₂_eq]
      have hmap_meas : Measurable (Prod.map (boostSpatial s) (boostSpatial s)) :=
        ((hcont_bs s).prodMap (hcont_bs s)).measurable
      ext E hE
      rw [MeasureTheory.Measure.map_apply hmap_meas hE,
        MeasureTheory.withDensity_apply _ (hmap_meas hE),
        MeasureTheory.withDensity_apply _ hE]
      have hchg := hmp2_pos.setLIntegral_comp_preimage_emb eqv2_pos.measurableEmbedding
        (fun q => ENNReal.ofReal (w q)) E
      have hfun : (fun a : (ℝ × ℝ) × (ℝ × ℝ) =>
            ENNReal.ofReal (w (Prod.map (boostSpatial s) (boostSpatial s) a))) =
          fun a => ENNReal.ofReal (w a) := funext fun a =>
        congrArg ENNReal.ofReal (hw_boost a)
      simpa only [hfun] using hchg
    have hμ₂_swap : (∀ q, w (q.2, q.1) = w q) → MeasureTheory.Measure.map Prod.swap μ₂ = μ₂ := by
      intro hw_swap
      rw [hμ₂_eq]
      ext E hE
      rw [MeasureTheory.Measure.map_apply measurable_swap hE,
        MeasureTheory.withDensity_apply _ (measurable_swap hE),
        MeasureTheory.withDensity_apply _ hE]
      have hchg := hmp_swap.setLIntegral_comp_preimage_emb
        (MeasurableEquiv.prodComm (α := ℝ × ℝ) (β := ℝ × ℝ)).measurableEmbedding
        (fun q => ENNReal.ofReal (w q)) E
      have hfun : (fun a : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal (w a.swap)) =
          fun a => ENNReal.ofReal (w a) := funext fun a =>
        congrArg ENNReal.ofReal (hw_swap a)
      simpa only [hfun] using hchg
    have h78 := sec5_lorentz_two_particle_measure_discharge_proof m hm w hw_cont hw_nn hw_pos
    rcases h78 with ⟨hμ₂_ac, hμ₂_open, hν_ac, hν_atom, hν_below, hν_open, hν_supp⟩
    exact ⟨hμ₂_eq, hμ₂_boost, hμ₂_swap, hμ₂_ac, hμ₂_open, hν_ac, hν_atom, hν_below, hν_open, hν_supp⟩
  · -- Part 4: Strict threshold separation & canonical non-vacuous invariant two-particle weights
    have hswap_mass : ∀ q : (ℝ × ℝ) × (ℝ × ℝ),
        twoParticleInvMass m (q.2, q.1) = twoParticleInvMass m q := fun q => by
      unfold twoParticleInvMass MinkowskiVec.normSq MinkowskiVec.dot
        MinkowskiVec.add MinkowskiVec.onShell
      congr 1; ring
    have hcont_mass : Continuous (twoParticleInvMass m) := by
      unfold twoParticleInvMass MinkowskiVec.normSq MinkowskiVec.dot
        MinkowskiVec.add MinkowskiVec.onShell
      have h1 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          Real.sqrt (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2)) :=
        Real.continuous_sqrt.comp
          ((continuous_const.add ((continuous_fst.comp continuous_fst).pow 2)).add
            ((continuous_snd.comp continuous_fst).pow 2))
      have h2 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
          Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) :=
        Real.continuous_sqrt.comp
          ((continuous_const.add ((continuous_fst.comp continuous_snd).pow 2)).add
            ((continuous_snd.comp continuous_snd).pow 2))
      have hp1 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.1 + q.2.1) :=
        (continuous_fst.comp continuous_fst).add (continuous_fst.comp continuous_snd)
      have hp2 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.1.2 + q.2.2) :=
        (continuous_snd.comp continuous_fst).add (continuous_snd.comp continuous_snd)
      exact Real.continuous_sqrt.comp
        ((((h1.add h2).mul (h1.add h2)).sub (hp1.mul hp1)).sub (hp2.mul hp2))
    refine ⟨fun q => ⟨hswap_mass q, twoParticleInvMass_gt_two_m_of_ne m hm q⟩, ?_⟩
    intro g hg_cont hg_nn hg_pos w
    refine ⟨hg_cont.comp hcont_mass, fun q => hg_nn _,
      fun q hne => hg_pos _ (twoParticleInvMass_gt_two_m_of_ne m hm q hne),
      fun q => by dsimp [w]; rw [hinv_mass_pos q],
      fun q => by dsimp [w]; rw [hswap_mass q]⟩

end IsingStableParticles.Proofs
