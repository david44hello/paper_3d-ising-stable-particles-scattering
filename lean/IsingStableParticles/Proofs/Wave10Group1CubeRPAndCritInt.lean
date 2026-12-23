-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-!
# Section 2: free-cube plane reflection positivity, and the critical pair sum (`P244–252`)

Two standalone theorems (no new `Defs`).

1. **`finite_free_cube_plane_reflection_positivity_proof`.** On the free cube `Q_n(0)` the time is
 the third coordinate. No bond joins `{i₃ > 0}` to `{i₃ < 0}`, so the Gibbs weight factors as
 `a(σ) a(σ ∘ ϑ)`, where `a > 0` depends only on the spins with `i₃ ≥ 0` (each bond and field term
 inside the plane `i₃ = 0` is shared equally between the two factors). For fixed plane spins `τ`
 the sum over the remaining spins is a product of two half-cube sums, which gives the square.
2. **`sec2_critical_pair_sum_to_proxy_integral_proof`.** The pair sum and the continuum integral
 are both continuous in the weighted uniform norm, uniformly in the lattice scale. The limit for
 each approximant `g m` therefore passes to `|f|`.
-/

/-! ### Part 1: reflection across a plane, for an abstract reflected weight -/

section PlaneReflection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The configuration with plane spins `τ`, positive-time spins `ρ.1`, and negative-time spins equal
to the reflection of `ρ.2`. -/
private def glueHalves (t : V → ℤ) (θ : V → V) (hθt : ∀ v, t (θ v) = -t v) (S : Finset V)
    (hS : ∀ v, v ∈ S ↔ t v = 0) (τ : SpinConfig S)
    (ρ : ({v : V // 0 < t v} → Bool) × ({v : V // 0 < t v} → Bool)) : SpinConfig V := fun v =>
  if h1 : 0 < t v then ρ.1 ⟨v, h1⟩
  else if h2 : t v < 0 then ρ.2 ⟨θ v, by rw [hθt]; omega⟩
  else τ ⟨v, (hS v).2 (by omega)⟩

variable {t : V → ℤ} {θ : V → V} (hθt : ∀ v, t (θ v) = -t v) (hθθ : ∀ v, θ (θ v) = v)
  (hθ0 : ∀ v, t v = 0 → θ v = v) {S : Finset V} (hS : ∀ v, v ∈ S ↔ t v = 0)

include hθθ hθ0 in
/-- With the plane spins fixed, a sum of `F₁(σ) F₂(σ ∘ θ)`, where both factors see only times
`≥ 0`, is the product of the two half sums. -/
private lemma sum_pin_mul_reflect (τ : SpinConfig S) (F₁ F₂ : SpinConfig V → ℂ)
    (h₁ : ∀ σ σ' : SpinConfig V, (∀ v, 0 ≤ t v → σ v = σ' v) → F₁ σ = F₁ σ')
    (h₂ : ∀ σ σ' : SpinConfig V, (∀ v, 0 ≤ t v → σ v = σ' v) → F₂ σ = F₂ σ') :
    ∑ σ ∈ pinConfigs S τ, F₁ σ * F₂ (fun v => σ (θ v)) =
      (∑ ρ, F₁ (glueHalves t θ hθt S hS τ (ρ, ρ))) *
        ∑ ρ, F₂ (glueHalves t θ hθt S hS τ (ρ, ρ)) := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_nbij' (fun σ => (fun v => σ v.1, fun v => σ (θ v.1)))
    (fun ρ => glueHalves t θ hθt S hS τ ρ) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro ρ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩
    have hv : t v.1 = 0 := (hS v.1).1 v.2
    simp [glueHalves, hv]
  · intro σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).2
    funext v
    by_cases h1 : 0 < t v
    · simp [glueHalves, h1]
    · by_cases h2 : t v < 0
      · simp [glueHalves, h1, h2, hθθ]
      · have h0 : v ∈ S := (hS v).2 (by omega)
        simpa [glueHalves, h1, h2] using (hσ' ⟨v, h0⟩).symm
  · intro ρ _
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · simp [glueHalves, v.2]
    · have h1 : ¬ 0 < t (θ v.1) := by rw [hθt]; have := v.2; omega
      have h2 : t (θ v.1) < 0 := by rw [hθt]; have := v.2; omega
      simp [glueHalves, h1, h2, hθθ]
  · intro σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).2
    have hplane : ∀ v, t v = 0 → ∀ ρ, σ v = glueHalves t θ hθt S hS τ ρ v := by
      intro v hv ρ
      simpa [glueHalves, hv] using hσ' ⟨v, (hS v).2 hv⟩
    congr 1
    · refine h₁ _ _ fun v hv => ?_
      rcases hv.eq_or_lt with h0 | hpos
      · exact hplane v h0.symm _
      · simp [glueHalves, hpos]
    · refine h₂ _ _ fun v hv => ?_
      rcases hv.eq_or_lt with h0 | hpos
      · rw [hθ0 v h0.symm]
        exact hplane v h0.symm _
      · simp [glueHalves, hpos]

include hθt hθθ hθ0 hS in
/-- For a weight `W(σ) = a(σ) a(σ ∘ θ)` with `a > 0` seeing only times `≥ 0`, the three plane-pinned
sums are `‖X‖ ^ 2`, `X A` and `A ^ 2`. -/
private lemma pinned_sums_of_reflected_weight (W a : SpinConfig V → ℝ) (ha : ∀ σ, 0 < a σ)
    (hadep : ∀ σ σ' : SpinConfig V, (∀ v, 0 ≤ t v → σ v = σ' v) → a σ = a σ')
    (hW : ∀ σ, W σ = a σ * a (fun v => σ (θ v))) (G : SpinConfig V → ℂ)
    (hG : ∀ σ σ' : SpinConfig V, (∀ v, 0 ≤ t v → σ v = σ' v) → G σ = G σ')
    (τ : SpinConfig S) :
    ∃ (X : ℂ) (A : ℝ), 0 < A ∧
      ∑ σ ∈ pinConfigs S τ, (W σ : ℂ) * (starRingEnd ℂ (G fun v => σ (θ v)) * G σ) =
        ((‖X‖ ^ 2 : ℝ) : ℂ) ∧
      ∑ σ ∈ pinConfigs S τ, (W σ : ℂ) * G σ = X * (A : ℂ) ∧
      ∑ σ ∈ pinConfigs S τ, W σ = A ^ 2 := by
  have key := sum_pin_mul_reflect hθt hθθ hθ0 hS τ
  have hac : ∀ σ σ' : SpinConfig V, (∀ v, 0 ≤ t v → σ v = σ' v) → (a σ : ℂ) = (a σ' : ℂ) :=
    fun σ σ' h => by rw [hadep σ σ' h]
  have haG : ∀ σ σ' : SpinConfig V, (∀ v, 0 ≤ t v → σ v = σ' v) →
      (a σ : ℂ) * G σ = (a σ' : ℂ) * G σ' := fun σ σ' h => by rw [hadep σ σ' h, hG σ σ' h]
  refine ⟨∑ ρ, (a (glueHalves t θ hθt S hS τ (ρ, ρ)) : ℂ) * G (glueHalves t θ hθt S hS τ (ρ, ρ)),
    ∑ ρ, a (glueHalves t θ hθt S hS τ (ρ, ρ)),
    Finset.sum_pos (fun _ _ => ha _) Finset.univ_nonempty, ?_, ?_, ?_⟩
  · have h := key (fun σ => (a σ : ℂ) * G σ) (fun σ => (a σ : ℂ) * starRingEnd ℂ (G σ)) haG
      (fun σ σ' h => by rw [hadep σ σ' h, hG σ σ' h])
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
    simp only [map_mul, Complex.conj_ofReal]
    rw [← h]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hW σ]
    push_cast
    ring
  · have h := key (fun σ => (a σ : ℂ) * G σ) (fun σ => (a σ : ℂ)) haG hac
    rw [Complex.ofReal_sum, ← h]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hW σ]
    push_cast
    ring
  · have h := key (fun σ => (a σ : ℂ)) (fun σ => (a σ : ℂ)) hac hac
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, sq, Complex.ofReal_sum, Complex.ofReal_sum, ← h]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hW σ]
    push_cast
    ring

/-- Summing over all configurations is summing over the plane spins and then over the pinned
configurations. -/
private lemma sum_pinConfigs (S : Finset V) (F : SpinConfig V → ℂ) :
    ∑ σ, F σ = ∑ τ : SpinConfig S, ∑ σ ∈ pinConfigs S τ, F σ := by
  rw [← Finset.sum_fiberwise Finset.univ (fun (σ : SpinConfig V) (v : S) => σ v.1) F]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext σ
  simp [pinConfigs, funext_iff]

/-- Share of the site term at `v` that goes to the factor seeing times `≥ 0`. -/
private noncomputable def siteShare (s : ℤ) : ℝ := if 0 < s then 1 else if s = 0 then 1 / 2 else 0

/-- Share of the bond term at `(u, v)` that goes to the factor seeing times `≥ 0`. -/
private noncomputable def bondShare (s r : ℤ) : ℝ :=
  if 0 ≤ s ∧ 0 ≤ r then (if s = 0 ∧ r = 0 then 1 / 2 else 1) else 0

private lemma siteShare_add_neg (s : ℤ) : siteShare s + siteShare (-s) = 1 := by
  unfold siteShare
  split_ifs <;> first | omega | norm_num

private lemma bondShare_add_neg {s r : ℤ} (h : |s - r| ≤ 1) :
    bondShare s r + bondShare (-s) (-r) = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  unfold bondShare
  split_ifs <;> first | omega | norm_num

/-- The part of the Hamiltonian assigned to times `≥ 0`. -/
private noncomputable def halfHamiltonian (M : FiniteIsingModel V) (t : V → ℤ)
    (σ : SpinConfig V) : ℝ :=
  (1 / 2 : ℝ) * (∑ u, ∑ v, bondShare (t u) (t v) * (M.J u v * spinVal (σ u) * spinVal (σ v))) +
    ∑ u, siteShare (t u) * (M.h u * spinVal (σ u))

private lemma halfHamiltonian_congr (M : FiniteIsingModel V) (t : V → ℤ) (σ σ' : SpinConfig V)
    (h : ∀ v, 0 ≤ t v → σ v = σ' v) : halfHamiltonian M t σ = halfHamiltonian M t σ' := by
  unfold halfHamiltonian
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : 0 ≤ t u ∧ 0 ≤ t v
    · rw [h u huv.1, h v huv.2]
    · simp [bondShare, huv]
  · refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : 0 ≤ t u
    · rw [h u hu]
    · have h1 : ¬ 0 < t u := by omega
      have h2 : ¬ t u = 0 := by omega
      simp [siteShare, h1, h2]

include hθt hθθ in
/-- If no bond crosses the plane and the model is `θ`-invariant, the Hamiltonian is the sum of the
half Hamiltonian and its reflection. -/
private lemma hamiltonian_eq_half_add_reflect (M : FiniteIsingModel V)
    (hJ : ∀ u v, M.J (θ u) (θ v) = M.J u v) (hh : ∀ u, M.h (θ u) = M.h u)
    (hcross : ∀ u v, M.J u v ≠ 0 → |t u - t v| ≤ 1) (σ : SpinConfig V) :
    M.hamiltonian σ = halfHamiltonian M t σ + halfHamiltonian M t (fun v => σ (θ v)) := by
  have hinv : Function.Involutive θ := hθθ
  have hbond : ∑ u, ∑ v, bondShare (t u) (t v) *
        (M.J u v * spinVal (σ (θ u)) * spinVal (σ (θ v))) =
      ∑ u, ∑ v, bondShare (-t u) (-t v) * (M.J u v * spinVal (σ u) * spinVal (σ v)) := by
    rw [← Equiv.sum_comp hinv.toPerm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp hinv.toPerm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Function.Involutive.coe_toPerm, hθt, hθθ, hJ]
  have hsite : ∑ u, siteShare (t u) * (M.h u * spinVal (σ (θ u))) =
      ∑ u, siteShare (-t u) * (M.h u * spinVal (σ u)) := by
    rw [← Equiv.sum_comp hinv.toPerm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Function.Involutive.coe_toPerm, hθt, hθθ, hh]
  unfold halfHamiltonian FiniteIsingModel.hamiltonian
  rw [hbond, hsite, add_add_add_comm, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← add_mul]
    by_cases hz : M.J u v = 0
    · simp [hz]
    · rw [bondShare_add_neg (hcross u v hz), one_mul]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [← add_mul, siteShare_add_neg, one_mul]

include hθt hθθ hθ0 hS in
/-- Reflection positivity with the exact plane-conditioning square, for a `θ`-invariant finite
Ising model without bonds across the plane. -/
private lemma plane_reflection_identity (M : FiniteIsingModel V)
    (hJ : ∀ u v, M.J (θ u) (θ v) = M.J u v) (hh : ∀ u, M.h (θ u) = M.h u)
    (hcross : ∀ u v, M.J u v ≠ 0 → |t u - t v| ≤ 1) (G : SpinConfig V → ℂ)
    (hG : ∀ σ σ' : SpinConfig V, (∀ v, 0 ≤ t v → σ v = σ' v) → G σ = G σ') :
    ∑ σ, (M.prob σ : ℂ) * (starRingEnd ℂ (G fun v => σ (θ v)) * G σ) =
      ((∑ τ : SpinConfig S, (∑ σ ∈ pinConfigs S τ, M.prob σ) *
        ‖(∑ σ ∈ pinConfigs S τ, (M.weight σ : ℂ) * G σ) /
          ((∑ σ ∈ pinConfigs S τ, M.weight σ : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have hW : ∀ σ, M.weight σ = Real.exp (halfHamiltonian M t σ) *
      Real.exp (halfHamiltonian M t fun v => σ (θ v)) := fun σ => by
    rw [← Real.exp_add, ← hamiltonian_eq_half_add_reflect hθt hθθ M hJ hh hcross]
    rfl
  rw [sum_pinConfigs S, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  obtain ⟨X, A, hA, h1, h2, h3⟩ := pinned_sums_of_reflected_weight hθt hθθ hθ0 hS M.weight
    (fun σ => Real.exp (halfHamiltonian M t σ)) (fun _ => Real.exp_pos _)
    (fun σ σ' h => by rw [halfHamiltonian_congr M t σ σ' h]) hW G hG τ
  have hlhs : ∑ σ ∈ pinConfigs S τ, (M.prob σ : ℂ) * (starRingEnd ℂ (G fun v => σ (θ v)) * G σ) =
      ((‖X‖ ^ 2 / M.partFn : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, ← h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [FiniteIsingModel.prob, Complex.ofReal_div]
    ring
  have hprob : ∑ σ ∈ pinConfigs S τ, M.prob σ = A ^ 2 / M.partFn := by
    rw [← h3, Finset.sum_div]
    rfl
  have hcond : ‖X * (A : ℂ) / ((A ^ 2 : ℝ) : ℂ)‖ = ‖X‖ / A := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hA.le,
      Real.norm_of_nonneg (sq_nonneg A)]
    field_simp
  rw [hlhs, hprob, h2, h3, hcond]
  congr 1
  field_simp

include hθθ in
/-- Hermitian symmetry of the reflected form, for a `θ`-invariant finite Ising model. -/
private lemma reflected_form_hermitian (M : FiniteIsingModel V)
    (hJ : ∀ u v, M.J (θ u) (θ v) = M.J u v) (hh : ∀ u, M.h (θ u) = M.h u)
    (G H : SpinConfig V → ℂ) :
    ∑ σ, (M.prob σ : ℂ) * (starRingEnd ℂ (H fun v => σ (θ v)) * G σ) =
      starRingEnd ℂ (∑ σ, (M.prob σ : ℂ) * (starRingEnd ℂ (G fun v => σ (θ v)) * H σ)) := by
  have hinv : Function.Involutive θ := hθθ
  have hcfg : Function.Involutive (fun (σ : SpinConfig V) v => σ (θ v)) := fun σ =>
    funext fun v => congrArg σ (hθθ v)
  have hham : ∀ σ : SpinConfig V, M.hamiltonian (fun v => σ (θ v)) = M.hamiltonian σ := by
    intro σ
    unfold FiniteIsingModel.hamiltonian
    congr 1
    · congr 1
      rw [← Equiv.sum_comp hinv.toPerm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Equiv.sum_comp hinv.toPerm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Function.Involutive.coe_toPerm, hθθ, hJ]
    · rw [← Equiv.sum_comp hinv.toPerm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Function.Involutive.coe_toPerm, hθθ, hh]
  have hprob : ∀ σ : SpinConfig V, M.prob (fun v => σ (θ v)) = M.prob σ := fun σ => by
    unfold FiniteIsingModel.prob FiniteIsingModel.weight
    rw [hham]
  rw [map_sum, ← Equiv.sum_comp hcfg.toPerm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Function.Involutive.coe_toPerm, hθθ, hprob, map_mul, Complex.conj_ofReal,
    Complex.conj_conj]
  ring

end PlaneReflection

/-- **Reflection positivity across the plane `i₃ = 0` on the free cube** (standalone, finite Ising).

The model is the ferromagnetic nearest-neighbour Ising model on `Q_n(0) = [-n, n]³ ∩ ℤ³` with free
boundary, coupling `β ≥ 0` and constant field `h`. Time is the third coordinate `u.1.2.2`, and
`ϑ(x, y, z) = (x, y, -z)`.

1. If `G : SpinConfig Q_n(0) → ℂ` depends only on the spins at times `≥ 1`, then
 `E[conj(G ∘ ϑ) G]` is real, equals
 `∑_{τ on the plane i₃ = 0} P(plane = τ) ‖E[G | plane = τ]‖ ^ 2`, and is therefore nonnegative.
2. For all `G, H` (no support condition is needed),
 `E[conj(H ∘ ϑ) G] = conj (E[conj(G ∘ ϑ) H])`. -/
theorem finite_free_cube_plane_reflection_positivity_proof
    (n : ℕ) (hn : 1 ≤ n) (β h : ℝ) (hβ : 0 ≤ β) :
    let cubePts : Finset (ℤ × ℤ × ℤ) :=
      Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ
        Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)
    let M : FiniteIsingModel ↥cubePts :=
      { J := fun u v =>
          if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1 then β else 0
        h := fun _ => h
        J_symm := fun u v =>
          congrArg (fun k : ℤ => if k = 1 then β else 0)
            (congrArg₂ (fun a b : ℤ => a + b)
              (congrArg₂ (fun a b : ℤ => a + b)
                (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
              (abs_sub_comm u.1.2.2 v.1.2.2))
        J_nonneg := fun _ _ => ite_nonneg hβ le_rfl
        J_diag := fun u =>
          (congrArg (fun k : ℤ => if k = 1 then β else 0)
            (congrArg₂ (fun a b : ℤ => a + b)
              (congrArg₂ (fun a b : ℤ => a + b)
                ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
              ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
            (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
    let reflSite : ↥cubePts → ↥cubePts := fun u =>
      ⟨(u.1.1, u.1.2.1, -u.1.2.2),
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp u.2).1,
          Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_product.mp u.2).2).1,
            Finset.mem_Icc.mpr
              ⟨neg_le_neg
                (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp u.2).2).2).2,
              neg_le.mp
                (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp u.2).2).2).1⟩⟩⟩⟩
    let reflCfg : SpinConfig ↥cubePts → SpinConfig ↥cubePts := fun σ u => σ (reflSite u)
    let plane0 : Finset ↥cubePts := Finset.univ.filter (fun u => u.1.2.2 = 0)
    let expectC : (SpinConfig ↥cubePts → ℂ) → ℂ := fun F => ∑ σ, (M.prob σ : ℂ) * F σ
    let condExpectC : SpinConfig plane0 → (SpinConfig ↥cubePts → ℂ) → ℂ := fun τ F =>
      (∑ σ ∈ pinConfigs plane0 τ, (M.weight σ : ℂ) * F σ) /
        ((∑ σ ∈ pinConfigs plane0 τ, M.weight σ : ℝ) : ℂ)
    -- (1) Exact plane-conditioning square identity and nonnegativity for positive-time `G`
    (∀ G : SpinConfig ↥cubePts → ℂ,
      (∀ σ₁ σ₂, (∀ u : ↥cubePts, 1 ≤ u.1.2.2 → σ₁ u = σ₂ u) → G σ₁ = G σ₂) →
      (expectC (fun σ => starRingEnd ℂ (G (reflCfg σ)) * G σ)).im = 0 ∧
      (expectC (fun σ => starRingEnd ℂ (G (reflCfg σ)) * G σ)).re =
        ∑ τ : SpinConfig plane0,
          (∑ σ ∈ pinConfigs plane0 τ, M.prob σ) * ‖condExpectC τ G‖ ^ 2 ∧
      0 ≤ (expectC (fun σ => starRingEnd ℂ (G (reflCfg σ)) * G σ)).re) ∧
    -- (2) Hermitian symmetry (for all observables)
    (∀ G H : SpinConfig ↥cubePts → ℂ,
      expectC (fun σ => starRingEnd ℂ (H (reflCfg σ)) * G σ) =
        starRingEnd ℂ (expectC (fun σ => starRingEnd ℂ (G (reflCfg σ)) * H σ))) := by
  have _ := hn
  intro cubePts M reflSite reflCfg plane0 expectC condExpectC
  have hrefl : ∀ u, reflSite (reflSite u) = u := fun u =>
    Subtype.ext (Prod.ext rfl (Prod.ext rfl (neg_neg u.1.2.2)))
  have hplane : ∀ u : ↥cubePts, u.1.2.2 = 0 → reflSite u = u := fun u hu =>
    Subtype.ext (Prod.ext rfl (Prod.ext rfl (show -u.1.2.2 = u.1.2.2 by rw [hu, neg_zero])))
  have hJ : ∀ u v, M.J (reflSite u) (reflSite v) = M.J u v := fun u v => by
    have habs : |-u.1.2.2 - -v.1.2.2| = |u.1.2.2 - v.1.2.2| := by
      rw [neg_sub_neg, abs_sub_comm]
    change (if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |-u.1.2.2 - -v.1.2.2| = 1 then β else 0) = _
    rw [habs]
  have hcross : ∀ u v, M.J u v ≠ 0 → |u.1.2.2 - v.1.2.2| ≤ 1 := fun u v huv => by
    have hbond : |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1 := by
      by_contra hne
      exact huv (ite_eq_right hne)
    linarith [abs_nonneg (u.1.1 - v.1.1), abs_nonneg (u.1.2.1 - v.1.2.1)]
  refine ⟨fun G hG => ?_, fun G H => reflected_form_hermitian hrefl M hJ (fun _ => rfl) G H⟩
  have hid : expectC (fun σ => starRingEnd ℂ (G (reflCfg σ)) * G σ) =
      ((∑ τ : SpinConfig plane0,
        (∑ σ ∈ pinConfigs plane0 τ, M.prob σ) * ‖condExpectC τ G‖ ^ 2 : ℝ) : ℂ) :=
    plane_reflection_identity (t := fun u : ↥cubePts => u.1.2.2) (fun _ => rfl) hrefl hplane
      (fun u => by simp [plane0]) M hJ (fun _ => rfl) hcross G
      (fun σ σ' hσ => hG σ σ' fun u hu => hσ u (by omega))
  have hpart : 0 ≤ M.partFn := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  rw [hid]
  refine ⟨Complex.ofReal_im _, Complex.ofReal_re _, ?_⟩
  rw [Complex.ofReal_re]
  exact Finset.sum_nonneg fun τ _ => mul_nonneg
    (Finset.sum_nonneg fun σ _ => div_nonneg (Real.exp_pos _).le hpart) (sq_nonneg _)

/-! ### Part 2: critical pair sum and the continuum integral -/

/-- Two products of functions that are close in the weighted uniform norm are close. -/
private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ w₁ w₂ B d : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hw₁ : 0 ≤ w₁) (hB : 0 ≤ B) (hd : 0 ≤ d) (h₁ : b₁ ≤ B * w₁) (h₂ : b₂ ≤ B * w₂)
    (hab₁ : |a₁ - b₁| ≤ d * w₁) (hab₂ : |a₂ - b₂| ≤ d * w₂) :
    |a₁ * a₂ - b₁ * b₂| ≤ d * (2 * B + d) * (w₁ * w₂) := by
  have ha₂ : |a₂| ≤ (B + d) * w₂ := by
    have h := abs_add_le (a₂ - b₂) b₂
    rw [sub_add_cancel, abs_of_nonneg hb₂] at h
    linarith
  calc |a₁ * a₂ - b₁ * b₂| = |(a₁ - b₁) * a₂ + b₁ * (a₂ - b₂)| := by ring_nf
    _ ≤ |a₁ - b₁| * |a₂| + b₁ * |a₂ - b₂| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hb₁]
    _ ≤ (d * w₁) * ((B + d) * w₂) + (B * w₁) * (d * w₂) :=
        add_le_add (mul_le_mul hab₁ ha₂ (abs_nonneg _) (mul_nonneg hd hw₁))
          (mul_le_mul h₁ hab₂ (abs_nonneg _) (mul_nonneg hB hw₁))
    _ = d * (2 * B + d) * (w₁ * w₂) := by ring

/-- **Critical pair sum to the continuum proxy integral** (standalone, Section 2 Step 4,
`P244–252`). The ratio `s_R / S` is not assumed to converge.

Here `K_cont x y = |x - y| ^ (-2 Δ)` with the Euclidean distance and `1 / 2 < Δ < 3 / 4` (in Lean
the value on the diagonal is `0`, which does not affect the integral), and
`I_cont φ = ∫∫ φ(x) φ(y) |x - y| ^ (-2 Δ) dx dy` is the Bochner integral for Lebesgue measure on
`ℝ³ × ℝ³`.

**Assumed:**
- `c_S s_R ≤ S` with `c_S > 0` (from `S ≍ s_R`, cited earlier papers of the same author);
- a weight `w ≥ 0` for which `w(x) w(y) K_cont x y` is integrable, together with the uniform lattice
 bound `s_R ^ (-2) ∑ w(i / R) w(j / R) G_c(i - j) ≤ M_K` (from the scale comparisons of `[Huang]`);
- `|f| ≤ B_f w`, and approximants `g m ≥ 0` with `|g m - |f|| ≤ δ m w` and `δ m → 0`;
- for each `g m`, the critical limit of the pair sum is `C_crit I_cont (g m)`, which is what
 `[Huang, Thm 1.1]` supplies.

**Proved:**
- `|f(x)| |f(y)| K_cont x y` and `g m(x) g m(y) K_cont x y` are integrable, and
 `|I_cont (g m) - I_cont |f|| ≤ (∫∫ w w K_cont) δ m (2 B_f + δ m)`;
- (a) the pair sum for `|f|` converges to `C_crit I_cont |f|`;
- (b) for every `ε > 0`, eventually
 `(2 S ^ 2) ^ (-1) ∑ |f(i / R)| |f(j / R)| G_c(i - j) ≤ C_crit / (2 c_S ^ 2) I_cont |f| + ε`;
- (c) if `L_R` is at most the left side of (b) and `L_R → L_lim`, then
 `L_lim ≤ C_crit / (2 c_S ^ 2) I_cont |f|`.

**Open step outside this theorem:** for a given Schwartz function `f`, the existence of smooth
nonnegative approximants `g m` with `|g m x - |f x|| ≤ δ m * (1 + |x|) ^ (-4)` and `δ m → 0` is a
hypothesis here and is not proved. Integrability of `w(x) w(y) K_cont x y` is also a hypothesis, to
be supplied for the chosen weight. -/
theorem sec2_critical_pair_sum_to_proxy_integral_proof :
    ∀ (Δ c_S C_crit M_K : ℝ), 1 / 2 < Δ ∧ Δ < 3 / 4 → 0 < c_S → 0 ≤ C_crit → 0 ≤ M_K →
    let K_cont : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → ℝ := fun x y =>
      (Real.sqrt ((x.1 - y.1) ^ 2 + (x.2.1 - y.2.1) ^ 2 + (x.2.2 - y.2.2) ^ 2)) ^ (-(2 * Δ))
    let I_cont : ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun φ =>
      ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), φ p.1 * φ p.2 * K_cont p.1 p.2 ∂MeasureTheory.volume
    ∀ (R : ℕ → ℕ) (s_R S : ℕ → ℝ) (Λ : ℕ → Finset (ℤ × ℤ × ℤ))
      (G_c : (ℤ × ℤ × ℤ) → ℝ) (w : (ℝ × ℝ × ℝ) → ℝ),
      (∀ k, 1 ≤ R k) → (∀ k, 0 < s_R k) → (∀ k, c_S * s_R k ≤ S k) →
      (∀ v, 0 ≤ G_c v) → (∀ x, 0 ≤ w x) →
      MeasureTheory.AEStronglyMeasurable w MeasureTheory.volume →
      MeasureTheory.Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        w p.1 * w p.2 * K_cont p.1 p.2) MeasureTheory.volume →
      -- Uniform weighted lattice critical-kernel sum bound
      (∀ k, (1 / (s_R k) ^ 2) * ∑ i ∈ Λ k, ∑ j ∈ Λ k,
        w ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k) *
          w ((j.1 : ℝ) / R k, (j.2.1 : ℝ) / R k, (j.2.2 : ℝ) / R k) * G_c (i - j) ≤ M_K) →
      ∀ (f : (ℝ × ℝ × ℝ) → ℝ) (g : ℕ → (ℝ × ℝ × ℝ) → ℝ) (δ : ℕ → ℝ) (B_f : ℝ),
        MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume →
        (∀ m, MeasureTheory.AEStronglyMeasurable (g m) MeasureTheory.volume) →
        0 ≤ B_f → (∀ x, |f x| ≤ B_f * w x) →
        (∀ m x, 0 ≤ g m x ∧ |g m x - (|f x|)| ≤ δ m * w x) →
        (∀ m, 0 ≤ δ m) → Filter.Tendsto δ Filter.atTop (nhds 0) →
        -- Critical field limit for each approximant `g m` (`[Huang, Thm 1.1]`)
        (∀ m, Filter.Tendsto (fun k =>
          (1 / (s_R k) ^ 2) * ∑ i ∈ Λ k, ∑ j ∈ Λ k,
            g m ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k) *
              g m ((j.1 : ℝ) / R k, (j.2.1 : ℝ) / R k, (j.2.2 : ℝ) / R k) * G_c (i - j))
          Filter.atTop (nhds (C_crit * I_cont (g m)))) →
        -- Continuum integral: integrability and continuity in the weighted uniform norm
        (MeasureTheory.Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
            |f p.1| * |f p.2| * K_cont p.1 p.2) MeasureTheory.volume ∧
          (∀ m, MeasureTheory.Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
            g m p.1 * g m p.2 * K_cont p.1 p.2) MeasureTheory.volume) ∧
          (∀ m, |I_cont (g m) - I_cont (fun x => |f x|)| ≤
            (∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), w p.1 * w p.2 * K_cont p.1 p.2
              ∂MeasureTheory.volume) * δ m * (2 * B_f + δ m))) ∧
        -- (a) Exact critical limit for `|f|`
        Filter.Tendsto (fun k =>
          (1 / (s_R k) ^ 2) * ∑ i ∈ Λ k, ∑ j ∈ Λ k,
            |f ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)| *
              |f ((j.1 : ℝ) / R k, (j.2.1 : ℝ) / R k, (j.2.2 : ℝ) / R k)| * G_c (i - j))
          Filter.atTop (nhds (C_crit * I_cont (fun x => |f x|))) ∧
        -- (b) Asymptotic upper bound; `s_R / S` need not converge
        (∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k ≥ k0,
          (1 / (2 * (S k) ^ 2)) * ∑ i ∈ Λ k, ∑ j ∈ Λ k,
            |f ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)| *
              |f ((j.1 : ℝ) / R k, (j.2.1 : ℝ) / R k, (j.2.2 : ℝ) / R k)| * G_c (i - j) ≤
          (C_crit / (2 * c_S ^ 2)) * I_cont (fun x => |f x|) + ε) ∧
        -- (c) Passage to the limiting log-Laplace functional
        (∀ (L_R : ℕ → ℝ) (L_lim : ℝ),
          (∀ k, L_R k ≤ (1 / (2 * (S k) ^ 2)) * ∑ i ∈ Λ k, ∑ j ∈ Λ k,
            |f ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)| *
              |f ((j.1 : ℝ) / R k, (j.2.1 : ℝ) / R k, (j.2.2 : ℝ) / R k)| * G_c (i - j)) →
          Filter.Tendsto L_R Filter.atTop (nhds L_lim) →
          L_lim ≤ (C_crit / (2 * c_S ^ 2)) * I_cont (fun x => |f x|)) := by
  intro Δ c_S C_crit M_K _ hc _ _ K_cont I_cont R s_R S Λ G_c w _ hs hS hG hw _ hint hMK
    f g δ B_f hf hg hB hfw hgf hδ hδ0 hlim
  have hK0 : ∀ x y, 0 ≤ K_cont x y := fun x y => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hKm : MeasureTheory.AEStronglyMeasurable
      (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => K_cont p.1 p.2) MeasureTheory.volume := by
    refine Measurable.aestronglyMeasurable (Measurable.pow_const ?_ _)
    fun_prop
  -- Integrability of `φ(x) φ(y) K_cont x y` for measurable `φ` dominated by a multiple of `w`
  have hdom : ∀ (φ : (ℝ × ℝ × ℝ) → ℝ) (B : ℝ),
      MeasureTheory.AEStronglyMeasurable φ MeasureTheory.volume → (∀ x, |φ x| ≤ B * w x) →
      MeasureTheory.Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        φ p.1 * φ p.2 * K_cont p.1 p.2) MeasureTheory.volume := by
    intro φ B hφ hφw
    refine (hint.const_mul (B * B)).mono' ((hφ.comp_fst.mul hφ.comp_snd).mul hKm)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK0 p.1 p.2)]
    calc |φ p.1| * |φ p.2| * K_cont p.1 p.2
        ≤ (B * w p.1) * (B * w p.2) * K_cont p.1 p.2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hφw p.1) (hφw p.2) (abs_nonneg _)
            ((abs_nonneg _).trans (hφw p.1))) (hK0 p.1 p.2)
      _ = B * B * (w p.1 * w p.2 * K_cont p.1 p.2) := by ring
  have hfint : MeasureTheory.Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      |f p.1| * |f p.2| * K_cont p.1 p.2) MeasureTheory.volume :=
    hdom (fun x => |f x|) B_f hf.norm fun x => by rw [abs_abs]; exact hfw x
  have hgint : ∀ m, MeasureTheory.Integrable (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      g m p.1 * g m p.2 * K_cont p.1 p.2) MeasureTheory.volume := fun m =>
    hdom (g m) (B_f + δ m) (hg m) fun x => by
      have h := abs_add_le (g m x - |f x|) (|f x|)
      rw [sub_add_cancel, abs_abs] at h
      linarith [hfw x, (hgf m x).2]
  have hpair : ∀ m x y, |g m x * g m y - (|f x| * |f y|)| ≤
      δ m * (2 * B_f + δ m) * (w x * w y) := fun m x y =>
    abs_mul_sub_mul_le (abs_nonneg _) (abs_nonneg _) (hw x) hB (hδ m) (hfw x) (hfw y)
      (hgf m x).2 (hgf m y).2
  have hcont : ∀ m, |I_cont (g m) - I_cont (fun x => |f x|)| ≤
      (∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), w p.1 * w p.2 * K_cont p.1 p.2
        ∂MeasureTheory.volume) * δ m * (2 * B_f + δ m) := by
    intro m
    have hsub : I_cont (g m) - I_cont (fun x => |f x|) =
        ∫ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), (g m p.1 * g m p.2 * K_cont p.1 p.2 -
          |f p.1| * |f p.2| * K_cont p.1 p.2) ∂MeasureTheory.volume :=
      (MeasureTheory.integral_sub (hgint m) hfint).symm
    have hle := MeasureTheory.norm_integral_le_of_norm_le
      (hint.const_mul (δ m * (2 * B_f + δ m)))
      (Filter.Eventually.of_forall fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        show ‖g m p.1 * g m p.2 * K_cont p.1 p.2 - |f p.1| * |f p.2| * K_cont p.1 p.2‖ ≤
            δ m * (2 * B_f + δ m) * (w p.1 * w p.2 * K_cont p.1 p.2) by
          rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK0 p.1 p.2), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hpair m p.1 p.2) (hK0 p.1 p.2))
    rw [MeasureTheory.integral_const_mul] at hle
    rw [hsub, ← Real.norm_eq_abs]
    exact hle.trans_eq (by ring)
  -- The lattice pair sum, and its continuity in the weighted uniform norm, uniformly in `k`
  let pt : ℕ → (ℤ × ℤ × ℤ) → (ℝ × ℝ × ℝ) := fun k i =>
    ((i.1 : ℝ) / R k, (i.2.1 : ℝ) / R k, (i.2.2 : ℝ) / R k)
  let T : ((ℝ × ℝ × ℝ) → ℝ) → ℕ → ℝ := fun φ k =>
    (1 / (s_R k) ^ 2) * ∑ i ∈ Λ k, ∑ j ∈ Λ k, φ (pt k i) * φ (pt k j) * G_c (i - j)
  have hTsub : ∀ m k, |T (g m) k - T (fun x => |f x|) k| ≤ M_K * δ m * (2 * B_f + δ m) := by
    intro m k
    have hs2 : 0 ≤ 1 / (s_R k) ^ 2 := by positivity
    have hd : 0 ≤ δ m * (2 * B_f + δ m) :=
      mul_nonneg (hδ m) (add_nonneg (mul_nonneg zero_le_two hB) (hδ m))
    have hsum : |(∑ i ∈ Λ k, ∑ j ∈ Λ k, g m (pt k i) * g m (pt k j) * G_c (i - j)) -
          ∑ i ∈ Λ k, ∑ j ∈ Λ k, |f (pt k i)| * |f (pt k j)| * G_c (i - j)| ≤
        δ m * (2 * B_f + δ m) *
          ∑ i ∈ Λ k, ∑ j ∈ Λ k, w (pt k i) * w (pt k j) * G_c (i - j) := by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← sub_mul, abs_mul, abs_of_nonneg (hG (i - j)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpair m (pt k i) (pt k j)) (hG (i - j))
    calc |T (g m) k - T (fun x => |f x|) k|
        ≤ 1 / (s_R k) ^ 2 * (δ m * (2 * B_f + δ m) *
            ∑ i ∈ Λ k, ∑ j ∈ Λ k, w (pt k i) * w (pt k j) * G_c (i - j)) := by
          change |1 / (s_R k) ^ 2 * _ - 1 / (s_R k) ^ 2 * _| ≤ _
          rw [← mul_sub, abs_mul, abs_of_nonneg hs2]
          exact mul_le_mul_of_nonneg_left hsum hs2
      _ = δ m * (2 * B_f + δ m) * (1 / (s_R k) ^ 2 *
            ∑ i ∈ Λ k, ∑ j ∈ Λ k, w (pt k i) * w (pt k j) * G_c (i - j)) := by ring
      _ ≤ δ m * (2 * B_f + δ m) * M_K := mul_le_mul_of_nonneg_left (hMK k) hd
      _ = M_K * δ m * (2 * B_f + δ m) := by ring
  have herr : ∀ C : ℝ, Filter.Tendsto (fun m => C * δ m * (2 * B_f + δ m)) Filter.atTop (nhds 0) :=
    fun C => by
      have h := (hδ0.const_mul C).mul (hδ0.const_add (2 * B_f))
      rwa [mul_zero, zero_mul] at h
  have hIlim : Filter.Tendsto (fun m => C_crit * I_cont (g m)) Filter.atTop
      (nhds (C_crit * I_cont (fun x => |f x|))) := by
    refine Filter.Tendsto.const_mul C_crit (tendsto_iff_dist_tendsto_zero.mpr ?_)
    exact squeeze_zero (fun _ => dist_nonneg) hcont (herr _)
  -- (a) interchange of the limits `m → ∞` and `k → ∞`
  have hunif : TendstoUniformly (fun m k => T (g m) k) (T fun x => |f x|) Filter.atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [(herr M_K).eventually (gt_mem_nhds hε)] with m hm k
    rw [dist_comm]
    exact (hTsub m k).trans_lt hm
  have hA : Filter.Tendsto (T fun x => |f x|) Filter.atTop
      (nhds (C_crit * I_cont (fun x => |f x|))) :=
    hunif.tendsto_of_eventually_tendsto (Filter.Eventually.of_forall hlim) hIlim
  -- comparison of the `S`-normalized sum with the `s_R`-normalized sum
  have hcmp : ∀ k, (1 / (2 * (S k) ^ 2)) * ∑ i ∈ Λ k, ∑ j ∈ Λ k,
      |f (pt k i)| * |f (pt k j)| * G_c (i - j) ≤ 1 / (2 * c_S ^ 2) * T (fun x => |f x|) k := by
    intro k
    have hcs : 0 < c_S * s_R k := mul_pos hc (hs k)
    have hsq : (c_S * s_R k) ^ 2 ≤ (S k) ^ 2 := pow_le_pow_left₀ hcs.le (hS k) 2
    have hsum : 0 ≤ ∑ i ∈ Λ k, ∑ j ∈ Λ k, |f (pt k i)| * |f (pt k j)| * G_c (i - j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hG (i - j))
    have hfac : 1 / (2 * (S k) ^ 2) ≤ 1 / (2 * c_S ^ 2) * (1 / (s_R k) ^ 2) := by
      rw [one_div_mul_one_div]
      refine one_div_le_one_div_of_le (by have := hs k; positivity) ?_
      calc 2 * c_S ^ 2 * (s_R k) ^ 2 = 2 * (c_S * s_R k) ^ 2 := by ring
        _ ≤ 2 * (S k) ^ 2 := mul_le_mul_of_nonneg_left hsq zero_le_two
    exact (mul_le_mul_of_nonneg_right hfac hsum).trans_eq (mul_assoc _ _ _)
  have hlimS : Filter.Tendsto (fun k => 1 / (2 * c_S ^ 2) * T (fun x => |f x|) k) Filter.atTop
      (nhds (C_crit / (2 * c_S ^ 2) * I_cont (fun x => |f x|))) := by
    have h := hA.const_mul (1 / (2 * c_S ^ 2))
    rwa [← mul_assoc, one_div_mul_eq_div] at h
  refine ⟨⟨hfint, hgint, hcont⟩, hA, fun ε hε => ?_, fun L_R L_lim hL hLlim => ?_⟩
  · obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp
      (hlimS.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))
    exact ⟨k0, fun k hk => (hcmp k).trans (hk0 k hk).le⟩
  · exact le_of_tendsto_of_tendsto' hLlim hlimS fun k => (hL k).trans (hcmp k)

end IsingStableParticles.Proofs
