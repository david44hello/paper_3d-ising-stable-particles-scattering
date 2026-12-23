-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Proofs.Wave5HyperboloidAndGNS
public import IsingStableParticles.Proofs.Wave9Group1CharFunExpMomTilt
public import IsingStableParticles.Proofs.Wave9Group1FieldConnectorAndReflectionCylinders
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.Compact

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-!
# /10 Section 2 Step 2d: Free-Cube Plane Reflection Positivity & Concrete Reflection Block (`P306–340`, Auxiliary lemma Premises `(b)` & `(c)`)

1. **`sec2_free_cube_plane_reflection_positivity_proof`** (`2d-finite`, standalone):
 Plane reflection positivity across `i₃ = 0` on `V = Fin (2 * N + 1) × Fin (2 * N + 1) × Fin (2 * N + 1)`
 for every reflection-symmetric, plane-separated `FiniteIsingModel V`, plus concrete existence of
 the non-periodic nearest-neighbor free 3D Ising cube `M_free`.
2. **`sec2_concrete_reflection_block_and_helper10_from_K1_to_K5_proof`** (`2d-main`, standalone):
 Concrete reflection-positive OS–GNS Hilbert space (`H_OS` = the paper's complex space seen as a
 real Hilbert space via `Re B` with complex vacuum plane `ℂ · 1 = ℝ · ι(1) ⊕ ℝ · ι(i)`), strongly
 continuous semigroup `S t`, sharp mass gap `0 < m < ∞`, linear-smear gap equality, and Auxiliary lemma
 premises `(b)` and `(c)` directly from named inputs `(K1)–(K5)` on `Ω = (ℝ³ → ℝ) → ℝ`.
-/

/-! ### Part 1: Concrete Free-Cube Plane Reflection Positivity (`2d-finite`) -/

private abbrev CubeV (N : ℕ) := Fin (2 * N + 1) × Fin (2 * N + 1) × Fin (2 * N + 1)

private def cubeRefl (N : ℕ) (u : CubeV N) : CubeV N :=
  (u.1, u.2.1, Fin.rev u.2.2)

private lemma cubeRefl_involutive (N : ℕ) : Function.Involutive (cubeRefl N) := by
  intro u
  rcases u with ⟨u1, u2, u3⟩
  simp [cubeRefl]

private lemma cubeRefl_val (N : ℕ) (u : CubeV N) :
    (cubeRefl N u).2.2.1 = 2 * N - u.2.2.1 := by
  simp [cubeRefl, Fin.val_rev]

private lemma cubeRefl_gt_iff (N : ℕ) (u : CubeV N) :
    N < (cubeRefl N u).2.2.1 ↔ u.2.2.1 < N := by
  rw [cubeRefl_val]
  have hu := u.2.2.2
  omega

private lemma cubeRefl_lt_iff (N : ℕ) (u : CubeV N) :
    (cubeRefl N u).2.2.1 < N ↔ N < u.2.2.1 := by
  rw [cubeRefl_val]
  have hu := u.2.2.2
  omega

private lemma cubeRefl_eq_iff (N : ℕ) (u : CubeV N) :
    (cubeRefl N u).2.2.1 = N ↔ u.2.2.1 = N := by
  rw [cubeRefl_val]
  have hu := u.2.2.2
  omega

private lemma cubeRefl_fix_plane (N : ℕ) {u : CubeV N} (hu : u.2.2.1 = N) :
    cubeRefl N u = u := by
  rcases u with ⟨u1, u2, u3⟩
  simp only [cubeRefl, Prod.mk.injEq, true_and]
  ext
  simp only [Fin.val_rev]
  have hlt := u3.2
  dsimp at hu
  omega

private def cubeCfgRefl (N : ℕ) (σ : SpinConfig (CubeV N)) : SpinConfig (CubeV N) :=
  fun u => σ (cubeRefl N u)

private lemma cubeCfgRefl_involutive (N : ℕ) : Function.Involutive (cubeCfgRefl N) := by
  intro σ
  funext u
  simp [cubeCfgRefl, cubeRefl_involutive N u]

private def cubeDistNat (x y : ℕ) : ℕ :=
  if y ≤ x then x - y else y - x

private lemma cubeDistNat_symm (x y : ℕ) : cubeDistNat x y = cubeDistNat y x := by
  unfold cubeDistNat; split_ifs <;> omega

private lemma cubeDistNat_self (x : ℕ) : cubeDistNat x x = 0 := by
  unfold cubeDistNat; simp

private lemma cubeDistNat_rev {M a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    cubeDistNat (M - a) (M - b) = cubeDistNat a b := by
  unfold cubeDistNat
  split_ifs <;> omega

private def cubeFreeModel (N : ℕ) (β h : ℝ) (hβ : 0 ≤ β) : FiniteIsingModel (CubeV N) where
  J := fun u v =>
    if cubeDistNat u.1.1 v.1.1 + cubeDistNat u.2.1.1 v.2.1.1 + cubeDistNat u.2.2.1 v.2.2.1 = 1
    then β else 0
  J_symm := fun u v => by
    rw [cubeDistNat_symm u.1.1 v.1.1, cubeDistNat_symm u.2.1.1 v.2.1.1,
      cubeDistNat_symm u.2.2.1 v.2.2.1]
  J_nonneg := fun _ _ => by split_ifs <;> linarith
  J_diag := fun u => by simp [cubeDistNat_self]
  h := fun _ => h

private lemma cube_sum_three_blocks (N : ℕ) (F : CubeV N → ℝ) :
    (∑ u : CubeV N, F u) =
      (∑ u ∈ Finset.univ.filter (fun u : CubeV N => N < u.2.2.1), F u) +
      (∑ u ∈ Finset.univ.filter (fun u : CubeV N => u.2.2.1 = N), F u) +
      (∑ u ∈ Finset.univ.filter (fun u : CubeV N => u.2.2.1 < N), F u) := by
  have hdisj1 : Disjoint (Finset.univ.filter (fun u : CubeV N => N < u.2.2.1))
      (Finset.univ.filter (fun u : CubeV N => u.2.2.1 = N)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hdisj2 : Disjoint
      (Finset.univ.filter (fun u : CubeV N => N < u.2.2.1) ∪
        Finset.univ.filter (fun u : CubeV N => u.2.2.1 = N))
      (Finset.univ.filter (fun u : CubeV N => u.2.2.1 < N)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : (Finset.univ.filter (fun u : CubeV N => N < u.2.2.1) ∪
      Finset.univ.filter (fun u : CubeV N => u.2.2.1 = N)) ∪
      Finset.univ.filter (fun u : CubeV N => u.2.2.1 < N) = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion]

private lemma cube_sum_neg_eq_pos (N : ℕ) (F : CubeV N → ℝ) :
    (∑ u ∈ Finset.univ.filter (fun u : CubeV N => u.2.2.1 < N), F u) =
      ∑ u ∈ Finset.univ.filter (fun u : CubeV N => N < u.2.2.1), F (cubeRefl N u) := by
  refine Finset.sum_bij (fun u _ => cubeRefl N u) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact (cubeRefl_gt_iff N u).mpr hu
  · intro u₁ _ u₂ _ h
    exact (cubeRefl_involutive N).injective h
  · intro v hv
    refine ⟨cubeRefl N v, ?_, cubeRefl_involutive N v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact (cubeRefl_lt_iff N v).mpr hv
  · intro u _
    rw [cubeRefl_involutive N u]

/-- Section 2 Step 2d-finite (`P307–312`): Concrete free-cube plane reflection positivity across
`i₃ = 0` on `V = Fin (2 * N + 1) × Fin (2 * N + 1) × Fin (2 * N + 1)` for every
reflection-symmetric, plane-separated `FiniteIsingModel V`, plus concrete existence of the
non-periodic nearest-neighbor free 3D Ising cube `M_free`. -/
theorem sec2_free_cube_plane_reflection_positivity_proof (N : ℕ) :
    let V := Fin (2 * N + 1) × Fin (2 * N + 1) × Fin (2 * N + 1)
    let θ : V → V := fun u => (u.1, u.2.1, Fin.rev u.2.2)
    let ϑ : SpinConfig V → SpinConfig V := fun σ u => σ (θ u)
    let P₀ : Finset V := Finset.univ.filter (fun u => u.2.2.1 = N)
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    (∀ (M : FiniteIsingModel V),
      (∀ u v : V, M.J (θ u) (θ v) = M.J u v) →
      (∀ u : V, M.h (θ u) = M.h u) →
      (∀ u v : V, N < u.2.2.1 → v.2.2.1 < N → M.J u v = 0) →
      let p_plane : SpinConfig P₀ → ℝ := fun τ => ∑ σ ∈ pinConfigs P₀ τ, M.prob σ
      let condE_C : SpinConfig P₀ → (SpinConfig V → ℂ) → ℂ := fun τ G =>
        (∑ σ ∈ pinConfigs P₀ τ, (M.weight σ : ℂ) * G σ) /
          ((∑ σ ∈ pinConfigs P₀ τ, M.weight σ : ℝ) : ℂ)
      ((∀ σ, M.hamiltonian (ϑ σ) = M.hamiltonian σ) ∧
        (∀ σ, M.prob (ϑ σ) = M.prob σ) ∧
        (∀ τ : SpinConfig P₀, 0 < p_plane τ) ∧
        (∑ τ : SpinConfig P₀, p_plane τ) = 1) ∧
      (∀ G H : SpinConfig V → ℂ,
        (∑ σ : SpinConfig V, (M.prob σ : ℂ) * star (G (ϑ σ)) * H σ) =
          star (∑ σ : SpinConfig V, (M.prob σ : ℂ) * star (H (ϑ σ)) * G σ)) ∧
      (∀ G : SpinConfig V → ℂ,
        (∀ σ σ' : SpinConfig V, (∀ u : V, N < u.2.2.1 → σ u = σ' u) → G σ = G σ') →
        (∑ σ : SpinConfig V, (M.prob σ : ℂ) * star (G (ϑ σ)) * G σ) =
          (∑ τ : SpinConfig P₀, (p_plane τ : ℂ) * ((‖condE_C τ G‖ ^ 2 : ℝ) : ℂ)) ∧
        (∑ σ : SpinConfig V, (M.prob σ : ℂ) * star (G (ϑ σ)) * G σ).im = 0 ∧
        0 ≤ (∑ σ : SpinConfig V, (M.prob σ : ℂ) * star (G (ϑ σ)) * G σ).re) ∧
      (∀ f : SpinConfig V → ℝ,
        (∀ σ σ' : SpinConfig V, (∀ u : V, N < u.2.2.1 → σ u = σ' u) → f σ = f σ') →
        M.expect (fun σ => f (ϑ σ) * f σ) =
          ∑ τ : SpinConfig P₀, p_plane τ * (M.condExpect P₀ τ f) ^ 2 ∧
        0 ≤ M.expect (fun σ => f (ϑ σ) * f σ))) ∧
    (∀ (β h : ℝ), 0 ≤ β →
      ∃ M_free : FiniteIsingModel V,
        (∀ u v : V, M_free.J u v =
          if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
          then β else 0) ∧
        (∀ u : V, M_free.h u = h) ∧
        (∀ u v : V, M_free.J (θ u) (θ v) = M_free.J u v) ∧
        (∀ u : V, M_free.h (θ u) = M_free.h u) ∧
        (∀ u v : V, N < u.2.2.1 → v.2.2.1 < N → M_free.J u v = 0)) := by
  intro V θ ϑ P₀ distNat
  constructor
  · intro M hJ_refl hh_refl hJ_sep p_plane condE_C
    have hθ_inv : Function.Involutive θ := cubeRefl_involutive N
    have hϑ_inv : Function.Involutive ϑ := cubeCfgRefl_involutive N
    have hham : ∀ σ : SpinConfig V, M.hamiltonian (ϑ σ) = M.hamiltonian σ := by
      intro σ
      unfold FiniteIsingModel.hamiltonian
      congr 1
      · congr 1
        refine Fintype.sum_equiv hθ_inv.toPerm _ _ fun u => ?_
        refine Fintype.sum_equiv hθ_inv.toPerm _ _ fun v => ?_
        simp only [Function.Involutive.coe_toPerm, ϑ, hJ_refl u v]
      · refine Fintype.sum_equiv hθ_inv.toPerm _ _ fun u => ?_
        simp only [Function.Involutive.coe_toPerm, ϑ, hh_refl u]
    have hwt : ∀ σ : SpinConfig V, M.weight (ϑ σ) = M.weight σ := fun σ => by
      unfold FiniteIsingModel.weight; rw [hham σ]
    have hpart_pos : 0 < M.partFn := by
      unfold FiniteIsingModel.partFn
      exact Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
    have hprob : ∀ σ : SpinConfig V, M.prob (ϑ σ) = M.prob σ := fun σ => by
      unfold FiniteIsingModel.prob; rw [hwt σ]
    have hprob_pos : ∀ σ : SpinConfig V, 0 < M.prob σ := fun σ =>
      div_pos (Real.exp_pos _) hpart_pos
    have hpin_nonempty : ∀ τ : SpinConfig P₀, (pinConfigs P₀ τ).Nonempty := by
      intro τ
      refine ⟨fun u => if hu : u ∈ P₀ then τ ⟨u, hu⟩ else false, ?_⟩
      simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v
      simp [v.2]
    have hp_pos : ∀ τ : SpinConfig P₀, 0 < p_plane τ := fun τ =>
      Finset.sum_pos (fun σ _ => hprob_pos σ) (hpin_nonempty τ)
    have hfiber_sum : ∀ {α : Type} [AddCommMonoid α] (F : SpinConfig V → α),
        (∑ σ : SpinConfig V, F σ) =
          ∑ τ : SpinConfig P₀, ∑ σ ∈ pinConfigs P₀ τ, F σ := by
      intro α _ F
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun (σ : SpinConfig V) (v : P₀) => σ v.1)
        (t := (Finset.univ : Finset (SpinConfig P₀))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext σ
      simp [pinConfigs, funext_iff]
    have hp_sum : (∑ τ : SpinConfig P₀, p_plane τ) = 1 := by
      change (∑ τ : SpinConfig P₀, ∑ σ ∈ pinConfigs P₀ τ, M.prob σ) = 1
      rw [← hfiber_sum M.prob]
      unfold FiniteIsingModel.prob
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt hpart_pos)
    have hherm : ∀ G H : SpinConfig V → ℂ,
        (∑ σ : SpinConfig V, (M.prob σ : ℂ) * star (G (ϑ σ)) * H σ) =
          star (∑ σ : SpinConfig V, (M.prob σ : ℂ) * star (H (ϑ σ)) * G σ) := by
      intro G H
      rw [star_sum]
      refine Fintype.sum_equiv hϑ_inv.toPerm _ _ fun σ => ?_
      simp only [Function.Involutive.coe_toPerm, hprob σ, hϑ_inv σ, star_mul',
        Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      ring
    -- Complex plane-conditioning square identity
    have hRP_C : ∀ G : SpinConfig V → ℂ,
        (∀ σ σ' : SpinConfig V, (∀ u : V, N < u.2.2.1 → σ u = σ' u) → G σ = G σ') →
        (∑ σ : SpinConfig V, (M.prob σ : ℂ) * star (G (ϑ σ)) * G σ) =
          (∑ τ : SpinConfig P₀, (p_plane τ : ℂ) * ((‖condE_C τ G‖ ^ 2 : ℝ) : ℂ)) := by
      intro G hG_pos
      let Vpos : Finset V := Finset.univ.filter (fun u : V => N < u.2.2.1)
      let Vneg : Finset V := Finset.univ.filter (fun u : V => u.2.2.1 < N)
      rw [hfiber_sum (fun σ => (M.prob σ : ℂ) * star (G (ϑ σ)) * G σ)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      -- Build the explicit split bijection (SpinConfig Vpos × SpinConfig Vpos) ≃ pinConfigs P₀ τ
      let glue : SpinConfig Vpos → SpinConfig Vpos → SpinConfig V := fun α β u =>
        if h1 : N < u.2.2.1 then α ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩⟩
        else if h0 : u.2.2.1 = N then τ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h0⟩⟩
        else β ⟨θ u, Finset.mem_filter.mpr ⟨Finset.mem_univ (θ u),
          (cubeRefl_gt_iff N u).mpr (by omega)⟩⟩
      have hglue_mem : ∀ α β, glue α β ∈ pinConfigs P₀ τ := by
        intro α β
        simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
        intro v
        have hv : v.1.2.2.1 = N := (Finset.mem_filter.mp v.2).2
        have hnot : ¬ (N < v.1.2.2.1) := by omega
        simp [glue, hv]
      have hglue_pos : ∀ α β (u : V) (h1 : N < u.2.2.1),
          glue α β u = α ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩⟩ := by
        intro α β u h1; simp [glue, h1]
      have hglue_plane : ∀ α β (u : V) (h0 : u.2.2.1 = N),
          glue α β u = τ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h0⟩⟩ := by
        intro α β u h0
        simp [glue, h0]
      have hglue_neg : ∀ α β (u : V) (h2 : u.2.2.1 < N),
          glue α β u = β ⟨θ u, Finset.mem_filter.mpr ⟨Finset.mem_univ (θ u),
            (cubeRefl_gt_iff N u).mpr h2⟩⟩ := by
        intro α β u h2
        have hnot1 : ¬ (N < u.2.2.1) := by omega
        have hnot0 : u.2.2.1 ≠ N := by omega
        simp [glue, hnot1, hnot0]
      have hglue_refl : ∀ α β, ϑ (glue α β) = glue β α := by
        intro α β
        funext u
        by_cases h1 : N < u.2.2.1
        · have h2 : (θ u).2.2.1 < N := (cubeRefl_lt_iff N u).mpr h1
          change glue α β (θ u) = glue β α u
          rw [hglue_neg α β (θ u) h2, hglue_pos β α u h1]
          congr 1; exact Subtype.ext (hθ_inv u)
        · by_cases h0 : u.2.2.1 = N
          · have hfix : θ u = u := cubeRefl_fix_plane N h0
            change glue α β (θ u) = glue β α u
            rw [hfix, hglue_plane α β u h0, hglue_plane β α u h0]
          · have h2 : u.2.2.1 < N := by omega
            have h1' : N < (θ u).2.2.1 := (cubeRefl_gt_iff N u).mpr h2
            change glue α β (θ u) = glue β α u
            rw [hglue_pos α β (θ u) h1', hglue_neg β α u h2]
      have hglue_sum : ∀ {γ : Type} [AddCommMonoid γ] (F : SpinConfig V → γ),
          (∑ σ ∈ pinConfigs P₀ τ, F σ) =
            ∑ α : SpinConfig Vpos, ∑ β : SpinConfig Vpos, F (glue α β) := by
        intro γ _ F
        rw [← Fintype.sum_prod_type']
        symm
        refine Finset.sum_bij (fun (p : SpinConfig Vpos × SpinConfig Vpos) _ => glue p.1 p.2)
          (fun p _ => hglue_mem p.1 p.2) ?_ ?_ (fun _ _ => rfl)
        · intro p₁ _ p₂ _ h
          ext u
          · have hu := (Finset.mem_filter.mp u.2).2
            have heq := congrFun h u.1
            rw [hglue_pos p₁.1 p₁.2 u.1 hu, hglue_pos p₂.1 p₂.2 u.1 hu] at heq
            exact heq
          · have hu := (Finset.mem_filter.mp u.2).2
            have hlt : (θ u.1).2.2.1 < N := (cubeRefl_lt_iff N u.1).mpr hu
            have heq := congrFun h (θ u.1)
            rw [hglue_neg p₁.1 p₁.2 (θ u.1) hlt, hglue_neg p₂.1 p₂.2 (θ u.1) hlt] at heq
            simpa [hθ_inv u.1] using heq
        · intro σ hσ
          have hσ_plane : ∀ v : P₀, σ v.1 = τ v := (Finset.mem_filter.mp hσ).2
          let α : SpinConfig Vpos := fun u => σ u.1
          let β : SpinConfig Vpos := fun u => σ (θ u.1)
          refine ⟨(α, β), Finset.mem_univ _, ?_⟩
          funext u
          by_cases h1 : N < u.2.2.1
          · rw [hglue_pos α β u h1]
          · by_cases h0 : u.2.2.1 = N
            · rw [hglue_plane α β u h0]
              exact (hσ_plane ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h0⟩⟩).symm
            · have h2 : u.2.2.1 < N := by omega
              rw [hglue_neg α β u h2]
              simp [β, hθ_inv u]
      -- Hamiltonian splits into H₀(τ) + H₊(α, τ) + H₊(β, τ)
      let H0 : ℝ :=
        (1 / 2 : ℝ) * (∑ u ∈ P₀, ∑ v ∈ P₀,
          M.J u v * spinVal (glue (fun _ => false) (fun _ => false) u) *
            spinVal (glue (fun _ => false) (fun _ => false) v)) +
        ∑ u ∈ P₀, M.h u * spinVal (glue (fun _ => false) (fun _ => false) u)
      let Hpos : SpinConfig Vpos → ℝ := fun α =>
        (1 / 2 : ℝ) * (∑ u ∈ Vpos, ∑ v ∈ Vpos,
          M.J u v * spinVal (glue α (fun _ => false) u) *
            spinVal (glue α (fun _ => false) v)) +
        (1 / 2 : ℝ) * (∑ u ∈ Vpos, ∑ v ∈ P₀,
          M.J u v * spinVal (glue α (fun _ => false) u) *
            spinVal (glue α (fun _ => false) v)) +
        (1 / 2 : ℝ) * (∑ u ∈ P₀, ∑ v ∈ Vpos,
          M.J u v * spinVal (glue α (fun _ => false) u) *
            spinVal (glue α (fun _ => false) v)) +
        ∑ u ∈ Vpos, M.h u * spinVal (glue α (fun _ => false) u)
      have hham_split : ∀ α β : SpinConfig Vpos,
          M.hamiltonian (glue α β) = H0 + Hpos α + Hpos β := by
        intro α β
        have hglue_pos_eq : ∀ u ∈ Vpos, glue α β u = glue α (fun _ => false) u := by
          intro u hu
          have h1 := (Finset.mem_filter.mp hu).2
          rw [hglue_pos α β u h1, hglue_pos α (fun _ => false) u h1]
        have hglue_plane_eq : ∀ u ∈ P₀, glue α β u = glue (fun _ => false) (fun _ => false) u := by
          intro u hu
          have h0 := (Finset.mem_filter.mp hu).2
          rw [hglue_plane α β u h0, hglue_plane (fun _ => false) (fun _ => false) u h0]
        have hglue_plane_eq_α : ∀ u ∈ P₀, glue α β u = glue α (fun _ => false) u := by
          intro u hu
          have h0 := (Finset.mem_filter.mp hu).2
          rw [hglue_plane α β u h0, hglue_plane α (fun _ => false) u h0]
        have hglue_plane_eq_β : ∀ u ∈ P₀, glue α β u = glue β (fun _ => false) u := by
          intro u hu
          have h0 := (Finset.mem_filter.mp hu).2
          rw [hglue_plane α β u h0, hglue_plane β (fun _ => false) u h0]
        have hglue_neg_eq : ∀ u ∈ Vpos, glue α β (θ u) = glue β (fun _ => false) u := by
          intro u hu
          have h1 := (Finset.mem_filter.mp hu).2
          have h2 : (θ u).2.2.1 < N := (cubeRefl_lt_iff N u).mpr h1
          rw [hglue_neg α β (θ u) h2, hglue_pos β (fun _ => false) u h1]
          congr 1; exact Subtype.ext (hθ_inv u)
        -- Split double sum into 3x3 blocks
        have hdouble :
            (∑ u : V, ∑ v : V, M.J u v * spinVal (glue α β u) * spinVal (glue α β v)) =
              (∑ u ∈ P₀, ∑ v ∈ P₀,
                M.J u v * spinVal (glue (fun _ => false) (fun _ => false) u) *
                  spinVal (glue (fun _ => false) (fun _ => false) v)) +
              ((∑ u ∈ Vpos, ∑ v ∈ Vpos,
                M.J u v * spinVal (glue α (fun _ => false) u) *
                  spinVal (glue α (fun _ => false) v)) +
               (∑ u ∈ Vpos, ∑ v ∈ P₀,
                M.J u v * spinVal (glue α (fun _ => false) u) *
                  spinVal (glue α (fun _ => false) v)) +
               (∑ u ∈ P₀, ∑ v ∈ Vpos,
                M.J u v * spinVal (glue α (fun _ => false) u) *
                  spinVal (glue α (fun _ => false) v))) +
              ((∑ u ∈ Vpos, ∑ v ∈ Vpos,
                M.J u v * spinVal (glue β (fun _ => false) u) *
                  spinVal (glue β (fun _ => false) v)) +
               (∑ u ∈ Vpos, ∑ v ∈ P₀,
                M.J u v * spinVal (glue β (fun _ => false) u) *
                  spinVal (glue β (fun _ => false) v)) +
               (∑ u ∈ P₀, ∑ v ∈ Vpos,
                M.J u v * spinVal (glue β (fun _ => false) u) *
                  spinVal (glue β (fun _ => false) v))) := by
          rw [cube_sum_three_blocks N]
          have hinner : ∀ u : V,
              (∑ v : V, M.J u v * spinVal (glue α β u) * spinVal (glue α β v)) =
                (∑ v ∈ Vpos, M.J u v * spinVal (glue α β u) * spinVal (glue α β v)) +
                (∑ v ∈ P₀, M.J u v * spinVal (glue α β u) * spinVal (glue α β v)) +
                (∑ v ∈ Vneg, M.J u v * spinVal (glue α β u) * spinVal (glue α β v)) :=
            fun u => cube_sum_three_blocks N _
          simp_rw [hinner, Finset.sum_add_distrib]
          -- Cross terms (Vpos, Vneg) and (Vneg, Vpos) vanish by hJ_sep
          have hpn : (∑ u ∈ Vpos, ∑ v ∈ Vneg,
              M.J u v * spinVal (glue α β u) * spinVal (glue α β v)) = 0 := by
            refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
            have h1 := (Finset.mem_filter.mp hu).2
            have h2 := (Finset.mem_filter.mp hv).2
            rw [hJ_sep u v h1 h2]; ring
          have hnp : (∑ u ∈ Vneg, ∑ v ∈ Vpos,
              M.J u v * spinVal (glue α β u) * spinVal (glue α β v)) = 0 := by
            refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
            have h2 := (Finset.mem_filter.mp hu).2
            have h1 := (Finset.mem_filter.mp hv).2
            rw [M.J_symm u v, hJ_sep v u h1 h2]; ring
          -- Match each of the 7 nonzero blocks
          have h00 : (∑ u ∈ P₀, ∑ v ∈ P₀, M.J u v * spinVal (glue α β u) * spinVal (glue α β v)) =
              ∑ u ∈ P₀, ∑ v ∈ P₀, M.J u v *
                spinVal (glue (fun _ => false) (fun _ => false) u) *
                spinVal (glue (fun _ => false) (fun _ => false) v) :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
              rw [hglue_plane_eq u hu, hglue_plane_eq v hv]
          have hpp : (∑ u ∈ Vpos, ∑ v ∈ Vpos, M.J u v * spinVal (glue α β u) * spinVal (glue α β v)) =
              ∑ u ∈ Vpos, ∑ v ∈ Vpos, M.J u v *
                spinVal (glue α (fun _ => false) u) * spinVal (glue α (fun _ => false) v) :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
              rw [hglue_pos_eq u hu, hglue_pos_eq v hv]
          have hp0 : (∑ u ∈ Vpos, ∑ v ∈ P₀, M.J u v * spinVal (glue α β u) * spinVal (glue α β v)) =
              ∑ u ∈ Vpos, ∑ v ∈ P₀, M.J u v *
                spinVal (glue α (fun _ => false) u) * spinVal (glue α (fun _ => false) v) :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
              rw [hglue_pos_eq u hu, hglue_plane_eq_α v hv]
          have h0p : (∑ u ∈ P₀, ∑ v ∈ Vpos, M.J u v * spinVal (glue α β u) * spinVal (glue α β v)) =
              ∑ u ∈ P₀, ∑ v ∈ Vpos, M.J u v *
                spinVal (glue α (fun _ => false) u) * spinVal (glue α (fun _ => false) v) :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
              rw [hglue_plane_eq_α u hu, hglue_pos_eq v hv]
          have hnn : (∑ u ∈ Vneg, ∑ v ∈ Vneg, M.J u v * spinVal (glue α β u) * spinVal (glue α β v)) =
              ∑ u ∈ Vpos, ∑ v ∈ Vpos, M.J u v *
                spinVal (glue β (fun _ => false) u) * spinVal (glue β (fun _ => false) v) := by
            rw [cube_sum_neg_eq_pos N]
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [cube_sum_neg_eq_pos N]
            refine Finset.sum_congr rfl fun v hv => ?_
            change M.J (θ u) (θ v) * spinVal (glue α β (θ u)) * spinVal (glue α β (θ v)) = _
            rw [hJ_refl u v, hglue_neg_eq u hu, hglue_neg_eq v hv]
          have hn0 : (∑ u ∈ Vneg, ∑ v ∈ P₀, M.J u v * spinVal (glue α β u) * spinVal (glue α β v)) =
              ∑ u ∈ Vpos, ∑ v ∈ P₀, M.J u v *
                spinVal (glue β (fun _ => false) u) * spinVal (glue β (fun _ => false) v) := by
            rw [cube_sum_neg_eq_pos N]
            refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
            have hv0 := (Finset.mem_filter.mp hv).2
            have hfix : θ v = v := cubeRefl_fix_plane N hv0
            change M.J (θ u) v * spinVal (glue α β (θ u)) * spinVal (glue α β v) = _
            rw [← hfix, hJ_refl u v, hfix, hglue_neg_eq u hu, hglue_plane_eq_β v hv]
          have h0n : (∑ u ∈ P₀, ∑ v ∈ Vneg, M.J u v * spinVal (glue α β u) * spinVal (glue α β v)) =
              ∑ u ∈ P₀, ∑ v ∈ Vpos, M.J u v *
                spinVal (glue β (fun _ => false) u) * spinVal (glue β (fun _ => false) v) := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [cube_sum_neg_eq_pos N]
            refine Finset.sum_congr rfl fun v hv => ?_
            have hu0 := (Finset.mem_filter.mp hu).2
            have hfix : θ u = u := cubeRefl_fix_plane N hu0
            change M.J u (θ v) * spinVal (glue α β u) * spinVal (glue α β (θ v)) = _
            rw [← hfix, hJ_refl u v, hfix, hglue_plane_eq_β u hu, hglue_neg_eq v hv]
          rw [hpn, hnp, h00, hpp, hp0, h0p, hnn, hn0, h0n]
          ring
        have hfield :
            (∑ u : V, M.h u * spinVal (glue α β u)) =
              (∑ u ∈ P₀, M.h u * spinVal (glue (fun _ => false) (fun _ => false) u)) +
              (∑ u ∈ Vpos, M.h u * spinVal (glue α (fun _ => false) u)) +
              (∑ u ∈ Vpos, M.h u * spinVal (glue β (fun _ => false) u)) := by
          rw [cube_sum_three_blocks N]
          have hf0 : (∑ u ∈ P₀, M.h u * spinVal (glue α β u)) =
              ∑ u ∈ P₀, M.h u * spinVal (glue (fun _ => false) (fun _ => false) u) :=
            Finset.sum_congr rfl fun u hu => by rw [hglue_plane_eq u hu]
          have hfp : (∑ u ∈ Vpos, M.h u * spinVal (glue α β u)) =
              ∑ u ∈ Vpos, M.h u * spinVal (glue α (fun _ => false) u) :=
            Finset.sum_congr rfl fun u hu => by rw [hglue_pos_eq u hu]
          have hfn : (∑ u ∈ Vneg, M.h u * spinVal (glue α β u)) =
              ∑ u ∈ Vpos, M.h u * spinVal (glue β (fun _ => false) u) := by
            rw [cube_sum_neg_eq_pos N]
            refine Finset.sum_congr rfl fun u hu => ?_
            change M.h (θ u) * spinVal (glue α β (θ u)) = _
            rw [hh_refl u, hglue_neg_eq u hu]
          rw [hf0, hfp, hfn]; ring
        unfold FiniteIsingModel.hamiltonian
        rw [hdouble, hfield]
        dsimp only [H0, Hpos]
        ring
      -- Factorized weights and positive-time observable g(α)
      let w0 : ℝ := Real.exp H0
      let wp : SpinConfig Vpos → ℝ := fun α => Real.exp (Hpos α)
      let Wp : ℝ := ∑ α : SpinConfig Vpos, wp α
      have hw0_pos : 0 < w0 := Real.exp_pos _
      have hWp_pos : 0 < Wp :=
        Finset.sum_pos (fun α _ => Real.exp_pos _) Finset.univ_nonempty
      have hwt_split : ∀ α β, M.weight (glue α β) = w0 * wp α * wp β := by
        intro α β
        unfold FiniteIsingModel.weight
        rw [hham_split α β, Real.exp_add, Real.exp_add]
      let g : SpinConfig Vpos → ℂ := fun α => G (glue α (fun _ => false))
      have hG_glue : ∀ α β, G (glue α β) = g α := by
        intro α β
        refine hG_pos _ _ fun u hu => ?_
        rw [hglue_pos α β u hu, hglue_pos α (fun _ => false) u hu]
      have hG_refl_glue : ∀ α β, G (ϑ (glue α β)) = g β := by
        intro α β
        rw [hglue_refl α β, hG_glue β α]
      -- Compute fiber weight sum, condE_C, and reflection pairing
      have hZ_fiber : (∑ σ ∈ pinConfigs P₀ τ, M.weight σ) = w0 * Wp * Wp := by
        rw [hglue_sum M.weight]
        simp_rw [hwt_split, ← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hp_eq : p_plane τ = (w0 * Wp * Wp) / M.partFn := by
        dsimp only [p_plane, FiniteIsingModel.prob]
        rw [← Finset.sum_div, hZ_fiber]
      let S_g : ℂ := ∑ α : SpinConfig Vpos, (wp α : ℂ) * g α
      have hcond_eq : condE_C τ G = S_g / (Wp : ℂ) := by
        dsimp only [condE_C]
        rw [hZ_fiber, hglue_sum (fun σ => (M.weight σ : ℂ) * G σ)]
        have hnum : (∑ α : SpinConfig Vpos, ∑ β : SpinConfig Vpos,
            (M.weight (glue α β) : ℂ) * G (glue α β)) = (w0 : ℂ) * (Wp : ℂ) * S_g := by
          have h1 : ∀ α β, (M.weight (glue α β) : ℂ) * G (glue α β) =
              ((w0 : ℂ) * ((wp α : ℂ) * g α)) * (wp β : ℂ) := fun α β => by
            rw [hwt_split α β, hG_glue α β]; push_cast; ring
          simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
          have hWpC : (∑ β : SpinConfig Vpos, (wp β : ℂ)) = (Wp : ℂ) := by
            dsimp only [Wp]; push_cast; rfl
          rw [hWpC]
          dsimp only [S_g]
          rw [← Finset.mul_sum]
          ring
        rw [hnum]
        have hw0C : (w0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hw0_pos)
        have hWpC : (Wp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hWp_pos)
        push_cast
        field_simp [hw0C, hWpC]
      have hrefl_fiber :
          (∑ σ ∈ pinConfigs P₀ τ, (M.prob σ : ℂ) * star (G (ϑ σ)) * G σ) =
            ((w0 : ℂ) / (M.partFn : ℂ)) * (star S_g * S_g) := by
        rw [hglue_sum (fun σ => (M.prob σ : ℂ) * star (G (ϑ σ)) * G σ)]
        have hterm : ∀ α β,
            (M.prob (glue α β) : ℂ) * star (G (ϑ (glue α β))) * G (glue α β) =
              ((w0 : ℂ) / (M.partFn : ℂ)) * (((wp α : ℂ) * g α) *
                star ((wp β : ℂ) * g β)) := fun α β => by
          unfold FiniteIsingModel.prob
          rw [hwt_split α β, hG_refl_glue α β, hG_glue α β]
          simp only [Complex.ofReal_div, Complex.ofReal_mul, star_mul',
            Complex.star_def, Complex.conj_ofReal]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        rw [← Finset.sum_mul, ← star_sum]
        dsimp only [S_g]
        ring
      rw [hrefl_fiber, hp_eq, hcond_eq]
      have hnorm_sq : ((‖S_g / (Wp : ℂ)‖ ^ 2 : ℝ) : ℂ) =
          star (S_g / (Wp : ℂ)) * (S_g / (Wp : ℂ)) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hnorm_sq, star_div₀]
      have hWpC : (Wp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hWp_pos)
      have hpartC : (M.partFn : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpart_pos)
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]
      field_simp [hWpC, hpartC]
    refine ⟨⟨hham, hprob, hp_pos, hp_sum⟩, hherm, ?_, ?_⟩
    · intro G hG_pos
      have heq := hRP_C G hG_pos
      refine ⟨heq, ?_, ?_⟩
      · rw [heq, Complex.im_sum]
        refine Finset.sum_eq_zero fun τ _ => ?_
        rw [← Complex.ofReal_mul, Complex.ofReal_im]
      · rw [heq, Complex.re_sum]
        refine Finset.sum_nonneg fun τ _ => ?_
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_nonneg (le_of_lt (hp_pos τ)) (sq_nonneg _)
    · intro f hf_pos
      have hC := hRP_C (fun σ => (f σ : ℂ)) (fun σ σ' h => by rw [hf_pos σ σ' h])
      have hre : M.expect (fun σ => f (ϑ σ) * f σ) =
          (∑ σ : SpinConfig V, (M.prob σ : ℂ) * star ((f (ϑ σ) : ℂ)) * (f σ : ℂ)).re := by
        unfold FiniteIsingModel.expect
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      have hcond_real : ∀ τ : SpinConfig P₀,
          condE_C τ (fun σ => (f σ : ℂ)) = (M.condExpect P₀ τ f : ℂ) := by
        intro τ
        dsimp only [condE_C, FiniteIsingModel.condExpect]
        rw [Complex.ofReal_div]
        congr 1
        push_cast
        rfl
      have heq : M.expect (fun σ => f (ϑ σ) * f σ) =
          ∑ τ : SpinConfig P₀, p_plane τ * (M.condExpect P₀ τ f) ^ 2 := by
        rw [hre, hC, Complex.re_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [hcond_real τ, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      refine ⟨heq, ?_⟩
      rw [heq]
      exact Finset.sum_nonneg fun τ _ => mul_nonneg (le_of_lt (hp_pos τ)) (sq_nonneg _)
  · intro β h hβ
    refine ⟨cubeFreeModel N β h hβ, fun _ _ => rfl, fun _ => rfl, ?_, fun _ => rfl, ?_⟩
    · intro u v
      change (if cubeDistNat u.1.1 v.1.1 + cubeDistNat u.2.1.1 v.2.1.1 +
          cubeDistNat (Fin.rev u.2.2).1 (Fin.rev v.2.2).1 = 1 then β else 0) =
        (if cubeDistNat u.1.1 v.1.1 + cubeDistNat u.2.1.1 v.2.1.1 +
          cubeDistNat u.2.2.1 v.2.2.1 = 1 then β else 0)
      have hu : u.2.2.1 ≤ 2 * N := by have := u.2.2.2; omega
      have hv : v.2.2.1 ≤ 2 * N := by have := v.2.2.2; omega
      have hru : (Fin.rev u.2.2).1 = 2 * N - u.2.2.1 := by simp [Fin.val_rev]
      have hrv : (Fin.rev v.2.2).1 = 2 * N - v.2.2.1 := by simp [Fin.val_rev]
      rw [hru, hrv, cubeDistNat_rev hu hv]
    · intro u v hu hv
      change (if cubeDistNat u.1.1 v.1.1 + cubeDistNat u.2.1.1 v.2.1.1 +
          cubeDistNat u.2.2.1 v.2.2.1 = 1 then β else 0) = 0
      have hge : 2 ≤ cubeDistNat u.2.2.1 v.2.2.1 := by
        unfold cubeDistNat; split_ifs <;> omega
      exact ite_eq_right_iff.mpr fun h1 => by omega

/-! ### Part 2: Geometry, Smooth Majorant, `SO(3)` Rotation, and Radial Cut Helpers -/

private def isTest3 (f : (ℝ × ℝ × ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f

private def isPosTest3 (f : (ℝ × ℝ × ℝ) → ℝ) : Prop :=
  isTest3 f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}

private def refl3Pt (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (x.1, x.2.1, -x.2.2)

private def trans3Pt (a x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)

private noncomputable def eucNorm3 (x : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)

private def matApply3 (O : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2,
   O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
   O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)

private lemma isTest3_refl3 {f : (ℝ × ℝ × ℝ) → ℝ} (hf : isTest3 f) :
    isTest3 (fun x => f (refl3Pt x)) := by
  refine ⟨?_, ?_⟩
  · have hcd : ContDiff ℝ (⊤ : ℕ∞) refl3Pt :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd |>.prodMk (contDiff_snd.comp contDiff_snd).neg)
    exact hf.1.comp hcd
  · let e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
      { toFun := refl3Pt
        invFun := refl3Pt
        left_inv := fun ⟨x1, x2, x3⟩ => by simp [refl3Pt]
        right_inv := fun ⟨x1, x2, x3⟩ => by simp [refl3Pt]
        continuous_toFun := continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd).neg)
        continuous_invFun := continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd).neg) }
    exact hf.2.comp_homeomorph e

private lemma isTest3_trans3 {f : (ℝ × ℝ × ℝ) → ℝ} (a : ℝ × ℝ × ℝ) (hf : isTest3 f) :
    isTest3 (fun x => f (trans3Pt a x)) := by
  refine ⟨?_, ?_⟩
  · have hcd : ContDiff ℝ (⊤ : ℕ∞) (trans3Pt a) :=
      (contDiff_fst.sub contDiff_const).prodMk
        (((contDiff_fst.comp contDiff_snd).sub contDiff_const).prodMk
          ((contDiff_snd.comp contDiff_snd).sub contDiff_const))
    exact hf.1.comp hcd
  · let e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
      { toFun := trans3Pt a
        invFun := fun x => (x.1 + a.1, x.2.1 + a.2.1, x.2.2 + a.2.2)
        left_inv := fun ⟨x1, x2, x3⟩ => by simp [trans3Pt]
        right_inv := fun ⟨x1, x2, x3⟩ => by simp [trans3Pt]
        continuous_toFun := (continuous_fst.sub continuous_const).prodMk
          (((continuous_fst.comp continuous_snd).sub continuous_const).prodMk
            ((continuous_snd.comp continuous_snd).sub continuous_const))
        continuous_invFun := (continuous_fst.add continuous_const).prodMk
          (((continuous_fst.comp continuous_snd).add continuous_const).prodMk
            ((continuous_snd.comp continuous_snd).add continuous_const)) }
    exact hf.2.comp_homeomorph e

private lemma isPosTest3_shift {f : (ℝ × ℝ × ℝ) → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : isPosTest3 f) :
    isPosTest3 (fun x => f (trans3Pt (0, 0, t) x)) := by
  refine ⟨isTest3_trans3 (0, 0, t) hf.1, ?_⟩
  let e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
    { toFun := trans3Pt (0, 0, t)
      invFun := fun x => (x.1, x.2.1, x.2.2 + t)
      left_inv := fun ⟨x1, x2, x3⟩ => by simp [trans3Pt]
      right_inv := fun ⟨x1, x2, x3⟩ => by simp [trans3Pt]
      continuous_toFun := (continuous_fst.sub continuous_const).prodMk
        (((continuous_fst.comp continuous_snd).sub continuous_const).prodMk
          ((continuous_snd.comp continuous_snd).sub continuous_const))
      continuous_invFun := continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).add continuous_const)) }
  intro x hx
  have hts : tsupport (f ∘ e) = e ⁻¹' tsupport f := tsupport_comp_eq_preimage f e
  have hx' : trans3Pt (0, 0, t) x ∈ tsupport f := by
    have : x ∈ tsupport (f ∘ e) := hx
    rw [hts] at this
    exact this
  have hpos : 0 < (trans3Pt (0, 0, t) x).2.2 := hf.2 hx'
  dsimp only [trans3Pt] at hpos
  change 0 < x.2.2
  linarith

private lemma isTest3_sub {f g : (ℝ × ℝ × ℝ) → ℝ} (hf : isTest3 f) (hg : isTest3 g) :
    isTest3 (fun x => f x - g x) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

private lemma isTest3_support_bound {f : (ℝ × ℝ × ℝ) → ℝ} (hf : isTest3 f) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ y : ℝ × ℝ × ℝ, f y ≠ 0 →
      |y.1| ≤ (B : ℝ) ∧ |y.2.1| ≤ (B : ℝ) ∧ |y.2.2| ≤ (B : ℝ) := by
  have hbdd : Bornology.IsBounded (tsupport f) := hf.2.isBounded
  rcases hbdd.subset_closedBall (0 : ℝ × ℝ × ℝ) with ⟨r, hr⟩
  refine ⟨max 1 (Nat.ceil (max r 0)), le_max_left _ _, ?_⟩
  intro y hy
  have hymem : y ∈ tsupport f := subset_tsupport f hy
  have hdist : dist y (0 : ℝ × ℝ × ℝ) ≤ r := hr hymem
  rw [dist_zero_right] at hdist
  have hB : r ≤ (max 1 (Nat.ceil (max r 0)) : ℕ) := by
    have h1 : r ≤ max r 0 := le_max_left _ _
    have h2 : max r 0 ≤ (Nat.ceil (max r 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max r 0) : ℝ) ≤ ((max 1 (Nat.ceil (max r 0)) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (max r 0))
    linarith
  have h1 : |y.1| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le y
  have h2 : |y.2.1| ≤ ‖y‖ := by
    have ha : ‖y.2.1‖ ≤ ‖y.2‖ := norm_fst_le y.2
    have hb : ‖y.2‖ ≤ ‖y‖ := norm_snd_le y
    simpa [Real.norm_eq_abs] using ha.trans hb
  have h3 : |y.2.2| ≤ ‖y‖ := by
    have ha : ‖y.2.2‖ ≤ ‖y.2‖ := norm_snd_le y.2
    have hb : ‖y.2‖ ≤ ‖y‖ := norm_snd_le y
    simpa [Real.norm_eq_abs] using ha.trans hb
  exact ⟨h1.trans (hdist.trans hB), h2.trans (hdist.trans hB), h3.trans (hdist.trans hB)⟩

private noncomputable def bump1D (lo hi δ : ℝ) (u : ℝ) : ℝ :=
  Real.smoothTransition ((u - (lo - δ)) / δ) * Real.smoothTransition (((hi + δ) - u) / δ)

private lemma bump1D_contDiff (lo hi δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bump1D lo hi δ) := by
  unfold bump1D
  refine (Real.smoothTransition.contDiff.comp ?_).mul (Real.smoothTransition.contDiff.comp ?_)
  · exact (contDiff_id.sub contDiff_const).div_const δ
  · exact (contDiff_const.sub contDiff_id).div_const δ

private lemma bump1D_nonneg (lo hi δ u : ℝ) : 0 ≤ bump1D lo hi δ u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma bump1D_eq_one {lo hi δ u : ℝ} (hδ : 0 < δ) (hlo : lo ≤ u) (hhi : u ≤ hi) :
    bump1D lo hi δ u = 1 := by
  unfold bump1D
  have h1 : 1 ≤ (u - (lo - δ)) / δ := by rw [le_div_iff₀ hδ]; linarith
  have h2 : 1 ≤ ((hi + δ) - u) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma bump1D_eq_zero_of_outside {lo hi δ u : ℝ} (hδ : 0 < δ)
    (h : u ≤ lo - δ ∨ hi + δ ≤ u) : bump1D lo hi δ u = 0 := by
  unfold bump1D
  rcases h with h1 | h2
  · have hle : (u - (lo - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hδ)
    rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]
  · have hle : ((hi + δ) - u) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hδ)
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]

private lemma exists_posTest3_majorant {d : ℕ}
    (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (K : Fin d → ℝ)
    (hf : ∀ l, isPosTest3 (f l)) (_hK : ∀ l, 0 ≤ K l) :
    ∃ w : (ℝ × ℝ × ℝ) → ℝ, isPosTest3 w ∧ (∀ x, 0 ≤ w x) ∧
      ∀ x, ∑ l : Fin d, K l * |f l x| ≤ w x := by
  let S_cup : Set (ℝ × ℝ × ℝ) := ⋃ l : Fin d, tsupport (f l)
  have hS_comp : IsCompact S_cup := isCompact_iUnion fun l => (hf l).1.2
  have hS_pos : S_cup ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2} := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨l, hl⟩
    exact (hf l).2 hl
  by_cases hne : S_cup.Nonempty
  · -- Minimum of x.2.2 on compact S_cup is > 0
    have hcont_z : ContinuousOn (fun x : ℝ × ℝ × ℝ => x.2.2) S_cup :=
      (continuous_snd.comp continuous_snd).continuousOn
    rcases hS_comp.exists_isMinOn hne hcont_z with ⟨x_min, hx_min_mem, hx_min⟩
    let a : ℝ := x_min.2.2
    have ha_pos : 0 < a := hS_pos hx_min_mem
    -- Bound on coordinates on S_cup
    rcases hS_comp.isBounded.subset_closedBall (0 : ℝ × ℝ × ℝ) with ⟨r, hr⟩
    let B : ℝ := max r (a + 1)
    have hB_ge_a : a ≤ B := le_trans (by linarith) (le_max_right r (a + 1))
    -- Upper bound on ∑ K_l |f_l(x)| on S_cup
    let gsum : (ℝ × ℝ × ℝ) → ℝ := fun x => ∑ l : Fin d, K l * |f l x|
    have hg_cont : Continuous gsum :=
      continuous_finsetSum Finset.univ fun l _ =>
        continuous_const.mul ((hf l).1.1.continuous.abs)
    rcases hS_comp.exists_isMaxOn hne hg_cont.continuousOn with ⟨x_max, _, hx_max⟩
    let M : ℝ := max (gsum x_max) 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    let w : (ℝ × ℝ × ℝ) → ℝ := fun x =>
      M * bump1D (-B) B 1 x.1 * bump1D (-B) B 1 x.2.1 * bump1D a B (a / 2) x.2.2
    have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := by
      refine (((contDiff_const.mul ((bump1D_contDiff (-B) B 1).comp contDiff_fst)).mul
        ((bump1D_contDiff (-B) B 1).comp (contDiff_fst.comp contDiff_snd))).mul
        ((bump1D_contDiff a B (a / 2)).comp (contDiff_snd.comp contDiff_snd)))
    let Kbox : Set (ℝ × ℝ × ℝ) :=
      Set.Icc (-(B + 1)) (B + 1) ×ˢ Set.Icc (-(B + 1)) (B + 1) ×ˢ Set.Icc (a / 2) (B + a / 2)
    have hKbox_comp : IsCompact Kbox :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hsupp_sub : Function.support w ⊆ Kbox := by
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      apply hx
      simp only [Kbox, Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hnot
      dsimp only [w]
      rcases hnot with (h1 | h1) | (h2 | h2) | (h3 | h3)
      · rw [bump1D_eq_zero_of_outside (u := x.1) zero_lt_one (Or.inl (by linarith))]; ring
      · rw [bump1D_eq_zero_of_outside (u := x.1) zero_lt_one (Or.inr (by linarith))]; ring
      · rw [bump1D_eq_zero_of_outside (u := x.2.1) zero_lt_one (Or.inl (by linarith))]; ring
      · rw [bump1D_eq_zero_of_outside (u := x.2.1) zero_lt_one (Or.inr (by linarith))]; ring
      · rw [bump1D_eq_zero_of_outside (u := x.2.2) (half_pos ha_pos) (Or.inl (by linarith))]; ring
      · rw [bump1D_eq_zero_of_outside (u := x.2.2) (half_pos ha_pos) (Or.inr (by linarith))]; ring
    have htsupp_sub : tsupport w ⊆ Kbox :=
      closure_minimal hsupp_sub hKbox_comp.isClosed
    have hw_comp : HasCompactSupport w :=
      hKbox_comp.of_isClosed_subset isClosed_closure htsupp_sub
    have hw_pos : tsupport w ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2} := by
      intro x hx
      have hxK := htsupp_sub hx
      have hge : a / 2 ≤ x.2.2 := hxK.2.2.1
      change 0 < x.2.2
      linarith
    refine ⟨w, ⟨⟨hw_cd, hw_comp⟩, hw_pos⟩, ?_, ?_⟩
    · intro x
      exact mul_nonneg (mul_nonneg (mul_nonneg hM_nn (bump1D_nonneg _ _ _ _))
        (bump1D_nonneg _ _ _ _)) (bump1D_nonneg _ _ _ _)
    · intro x
      by_cases hxS : x ∈ S_cup
      · have hdist : ‖x‖ ≤ r := by simpa [dist_zero_right] using hr hxS
        have hx1 : |x.1| ≤ B := (by simpa [Real.norm_eq_abs] using norm_fst_le x : |x.1| ≤ ‖x‖).trans
          (hdist.trans (le_max_left _ _))
        have hx2 : |x.2.1| ≤ B := ((by simpa [Real.norm_eq_abs] using (norm_fst_le x.2).trans (norm_snd_le x) : |x.2.1| ≤ ‖x‖)).trans
          (hdist.trans (le_max_left _ _))
        have hx3_hi : x.2.2 ≤ B := (le_abs_self x.2.2).trans
          (((by simpa [Real.norm_eq_abs] using (norm_snd_le x.2).trans (norm_snd_le x) : |x.2.2| ≤ ‖x‖)).trans
            (hdist.trans (le_max_left _ _)))
        have hx3_lo : a ≤ x.2.2 := hx_min hxS
        have hb1 : bump1D (-B) B 1 x.1 = 1 :=
          bump1D_eq_one zero_lt_one (neg_le_of_abs_le hx1) (le_of_abs_le hx1)
        have hb2 : bump1D (-B) B 1 x.2.1 = 1 :=
          bump1D_eq_one zero_lt_one (neg_le_of_abs_le hx2) (le_of_abs_le hx2)
        have hb3 : bump1D a B (a / 2) x.2.2 = 1 :=
          bump1D_eq_one (half_pos ha_pos) hx3_lo hx3_hi
        have hwx : w x = M := by dsimp only [w]; rw [hb1, hb2, hb3]; ring
        rw [hwx]
        exact le_trans (hx_max hxS) (le_max_left _ _)
      · have hzero : ∑ l : Fin d, K l * |f l x| = 0 := by
          refine Finset.sum_eq_zero fun l _ => ?_
          have hfl : f l x = 0 := by
            by_contra hne0
            exact hxS (Set.mem_iUnion.mpr ⟨l, subset_tsupport (f l) hne0⟩)
          simp [hfl]
        rw [hzero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hM_nn (bump1D_nonneg _ _ _ _))
          (bump1D_nonneg _ _ _ _)) (bump1D_nonneg _ _ _ _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, ⟨⟨contDiff_const, HasCompactSupport.zero⟩, by simp⟩, fun _ => le_rfl, ?_⟩
    intro x
    have hzero : ∑ l : Fin d, K l * |f l x| = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hfl : f l x = 0 := by
        by_contra hne0
        have : x ∈ S_cup := Set.mem_iUnion.mpr ⟨l, subset_tsupport (f l) hne0⟩
        rw [hne] at this
        exact this
      simp [hfl]
    simp [hzero]

private lemma radialCutC_lipschitz (N : ℕ) (a b : ℂ) :
    let cut : ℂ → ℂ := fun z => if ‖z‖ ≤ (N : ℝ) then z else ((N : ℝ) / ‖z‖ : ℝ) • z
    ‖cut a - cut b‖ ≤ ‖a - b‖ := by
  intro cut
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  -- Radial projection onto closed ball of radius N in ℂ is 1-Lipschitz
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre_cs : ∀ z w : ℂ, z.re * w.re + z.im * w.im ≤ ‖z‖ * ‖w‖ := by
    intro z w
    have h1 : (z.re * w.re + z.im * w.im) ^ 2 ≤ (z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2) := by
      nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
    rw [← hnorm_sq z, ← hnorm_sq w, ← mul_pow] at h1
    exact le_of_sq_le_sq h1 (mul_nonneg (norm_nonneg z) (norm_nonneg w))
  have hscale : ∀ (s t : ℝ), 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      (s < 1 → s * ‖a‖ = (N : ℝ)) → (t < 1 → t * ‖b‖ = (N : ℝ)) →
      s * ‖a‖ ≤ (N : ℝ) → t * ‖b‖ ≤ (N : ℝ) →
      ‖(s : ℝ) • a - (t : ℝ) • b‖ ≤ ‖a - b‖ := by
    intro s t hs0 hs1 ht0 ht1 hsa htb hsa_le htb_le
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hnorm_sq, hnorm_sq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have hdiff :
        ((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2) -
          ((s * a.re - t * b.re) ^ 2 + (s * a.im - t * b.im) ^ 2) =
        (1 - s ^ 2) * ‖a‖ ^ 2 + (1 - t ^ 2) * ‖b‖ ^ 2 -
          2 * (1 - s * t) * (a.re * b.re + a.im * b.im) := by
      rw [hnorm_sq a, hnorm_sq b]; ring
    have hnonneg : 0 ≤ (1 - s ^ 2) * ‖a‖ ^ 2 + (1 - t ^ 2) * ‖b‖ ^ 2 -
        2 * (1 - s * t) * (a.re * b.re + a.im * b.im) := by
      have h1st : 0 ≤ 1 - s * t := by nlinarith
      have hstep : 2 * (1 - s * t) * (a.re * b.re + a.im * b.im) ≤
          2 * (1 - s * t) * (‖a‖ * ‖b‖) :=
        mul_le_mul_of_nonneg_left (hre_cs a b) (by linarith)
      suffices 0 ≤ (1 - s ^ 2) * ‖a‖ ^ 2 + (1 - t ^ 2) * ‖b‖ ^ 2 -
          2 * (1 - s * t) * (‖a‖ * ‖b‖) by linarith
      have hfac : (1 - s ^ 2) * ‖a‖ ^ 2 + (1 - t ^ 2) * ‖b‖ ^ 2 -
          2 * (1 - s * t) * (‖a‖ * ‖b‖) =
          (‖a‖ - ‖b‖) ^ 2 - (s * ‖a‖ - t * ‖b‖) ^ 2 := by ring
      rw [hfac]
      rcases lt_or_eq_of_le hs1 with hs_lt | rfl
      · rcases lt_or_eq_of_le ht1 with ht_lt | rfl
        · rw [hsa hs_lt, htb ht_lt, sub_self]; simp; positivity
        · have hN_eq : s * ‖a‖ = (N : ℝ) := hsa hs_lt
          have h1 : (N : ℝ) ≤ ‖a‖ := by nlinarith [norm_nonneg a]
          have h2 : ‖b‖ ≤ (N : ℝ) := by linarith
          nlinarith
      · rcases lt_or_eq_of_le ht1 with ht_lt | rfl
        · have hN_eq : t * ‖b‖ = (N : ℝ) := htb ht_lt
          have h1 : (N : ℝ) ≤ ‖b‖ := by nlinarith [norm_nonneg b]
          have h2 : ‖a‖ ≤ (N : ℝ) := by linarith
          nlinarith
        · simp
    linarith
  dsimp only [cut]
  by_cases ha : ‖a‖ ≤ (N : ℝ) <;> by_cases hb : ‖b‖ ≤ (N : ℝ)
  · simp [ha, hb]
  · simp only [ha, hb, ↓reduceIte]
    have hb_pos : 0 < ‖b‖ := lt_of_le_of_lt hN (not_le.mp hb)
    have ht1 : (N : ℝ) / ‖b‖ ≤ 1 := (div_le_one hb_pos).mpr (le_of_lt (not_le.mp hb))
    simpa [one_smul] using hscale 1 ((N : ℝ) / ‖b‖) zero_le_one le_rfl
      (div_nonneg hN (le_of_lt hb_pos)) ht1 (fun h => absurd h (lt_irrefl 1))
      (fun _ => div_mul_cancel₀ _ (ne_of_gt hb_pos)) (by linarith)
      (by rw [div_mul_cancel₀ _ (ne_of_gt hb_pos)])
  · simp only [ha, hb, ↓reduceIte]
    have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt hN (not_le.mp ha)
    have hs1 : (N : ℝ) / ‖a‖ ≤ 1 := (div_le_one ha_pos).mpr (le_of_lt (not_le.mp ha))
    simpa [one_smul] using hscale ((N : ℝ) / ‖a‖) 1
      (div_nonneg hN (le_of_lt ha_pos)) hs1 zero_le_one le_rfl
      (fun _ => div_mul_cancel₀ _ (ne_of_gt ha_pos)) (fun h => absurd h (lt_irrefl 1))
      (by rw [div_mul_cancel₀ _ (ne_of_gt ha_pos)]) (by linarith)
  · simp only [ha, hb, ↓reduceIte]
    have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt hN (not_le.mp ha)
    have hb_pos : 0 < ‖b‖ := lt_of_le_of_lt hN (not_le.mp hb)
    have hs1 : (N : ℝ) / ‖a‖ ≤ 1 := (div_le_one ha_pos).mpr (le_of_lt (not_le.mp ha))
    have ht1 : (N : ℝ) / ‖b‖ ≤ 1 := (div_le_one hb_pos).mpr (le_of_lt (not_le.mp hb))
    exact hscale ((N : ℝ) / ‖a‖) ((N : ℝ) / ‖b‖)
      (div_nonneg hN (le_of_lt ha_pos)) hs1
      (div_nonneg hN (le_of_lt hb_pos)) ht1
      (fun _ => div_mul_cancel₀ _ (ne_of_gt ha_pos))
      (fun _ => div_mul_cancel₀ _ (ne_of_gt hb_pos))
      (by rw [div_mul_cancel₀ _ (ne_of_gt ha_pos)])
      (by rw [div_mul_cancel₀ _ (ne_of_gt hb_pos)])

private lemma matApply3_eucNorm {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O.transpose * O = 1)
    (x : ℝ × ℝ × ℝ) : eucNorm3 (matApply3 O x) = eucNorm3 x := by
  have hentry : ∀ i j : Fin 3,
      O 0 i * O 0 j + O 1 i * O 1 j + O 2 i * O 2 j = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun hO i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three] using h
  have h00 := hentry 0 0; have h11 := hentry 1 1; have h22 := hentry 2 2
  have h01 := hentry 0 1; have h02 := hentry 0 2; have h12 := hentry 1 2
  simp only [↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide] at h00 h11 h22 h01 h02 h12
  unfold eucNorm3 matApply3
  congr 1
  calc (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2) ^ 2 +
        (O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2) ^ 2 +
        (O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2) ^ 2
      = (O 0 0 * O 0 0 + O 1 0 * O 1 0 + O 2 0 * O 2 0) * x.1 ^ 2 +
        (O 0 1 * O 0 1 + O 1 1 * O 1 1 + O 2 1 * O 2 1) * x.2.1 ^ 2 +
        (O 0 2 * O 0 2 + O 1 2 * O 1 2 + O 2 2 * O 2 2) * x.2.2 ^ 2 +
        2 * (O 0 0 * O 0 1 + O 1 0 * O 1 1 + O 2 0 * O 2 1) * x.1 * x.2.1 +
        2 * (O 0 0 * O 0 2 + O 1 0 * O 1 2 + O 2 0 * O 2 2) * x.1 * x.2.2 +
        2 * (O 0 1 * O 0 2 + O 1 1 * O 1 2 + O 2 1 * O 2 2) * x.2.1 * x.2.2 := by ring
    _ = x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 := by
        rw [h00, h11, h22, h01, h02, h12]; ring

private lemma exists_SO3_axis_to_vec (x : ℝ × ℝ × ℝ) :
    ∃ O : Matrix (Fin 3) (Fin 3) ℝ,
      O.transpose * O = 1 ∧ O.det = 1 ∧ matApply3 O (0, 0, eucNorm3 x) = x := by
  let r : ℝ := eucNorm3 x
  have hr_sq : r ^ 2 = x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  by_cases hxeq : x = (0, 0, r)
  · refine ⟨1, by simp, Matrix.det_one, ?_⟩
    change matApply3 1 (0, 0, r) = x
    rw [hxeq]
    simp [matApply3]
  · let v : Fin 3 → ℝ := fun i => match i with | 0 => -x.1 | 1 => -x.2.1 | 2 => r - x.2.2
    let nv : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
    have hnv_pos : 0 < nv := by
      have hne0 : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hxeq
        rcases x with ⟨x1, x2, x3⟩
        dsimp only [v] at hall
        ext <;> dsimp <;> linarith
      rcases hne0 with h | h | h <;>
        nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hnv_ne : nv ≠ 0 := ne_of_gt hnv_pos
    let H : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - 2 * v i * v j / nv
    let D : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => if i = j then (if i = 0 then (-1 : ℝ) else 1) else 0
    let O : Matrix (Fin 3) (Fin 3) ℝ := H * D
    have hH_symm : H.transpose = H := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, H]
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp only [h, h', ↓reduceIte, zero_sub]
        ring
    have hH_sq : H * H = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three] <;>
        field_simp [hnv_ne] <;>
        dsimp only [nv] <;> ring
    have hD_orth : D.transpose * D = 1 := by
      ext i j
      simp only [D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [Fin.isValue]
    have hO_orth : O.transpose * O = 1 := by
      dsimp only [O]
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc H.transpose, hH_symm, hH_sq,
        Matrix.one_mul, hD_orth]
    have hH_det : H.det = -1 := by
      rw [Matrix.det_fin_three]
      simp only [H, Matrix.of_apply, Fin.isValue, ↓reduceIte,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
      field_simp [hnv_ne]
      dsimp only [nv]; ring
    have hD_det : D.det = -1 := by
      rw [Matrix.det_fin_three]
      simp only [D, Matrix.of_apply, Fin.isValue, ↓reduceIte,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
      ring
    have hO_det : O.det = 1 := by
      dsimp only [O]
      rw [Matrix.det_mul, hH_det, hD_det]; ring
    have hO_apply : matApply3 O (0, 0, r) = x := by
      have hnv_eq : nv = 2 * r * (r - x.2.2) := by
        dsimp only [nv, v]
        nlinarith [hr_sq]
      have hO_col2 : ∀ i : Fin 3, O i 2 = H i 2 := by
        intro i
        simp only [O, D, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
          ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
          show (2 : Fin 3) ≠ 0 by decide, mul_zero, zero_add, mul_one]
      change (O 0 0 * 0 + O 0 1 * 0 + O 0 2 * r,
              O 1 0 * 0 + O 1 1 * 0 + O 1 2 * r,
              O 2 0 * 0 + O 2 1 * 0 + O 2 2 * r) = x
      simp only [mul_zero, zero_add, hO_col2, H, Matrix.of_apply, Fin.isValue, ↓reduceIte,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, zero_sub]
      rcases x with ⟨x1, x2, x3⟩
      dsimp only [v] at hnv_eq ⊢
      ext <;> dsimp
      · field_simp [hnv_ne]; rw [hnv_eq]; ring
      · field_simp [hnv_ne]; rw [hnv_eq]; ring
      · field_simp [hnv_ne]; rw [hnv_eq]; ring
    exact ⟨O, hO_orth, hO_det, hO_apply⟩

private lemma card_box_le (L : ℕ) (hL : 1 ≤ L) :
    ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ
      Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ
      Finset.Icc (-(L : ℤ)) (L : ℤ)).card : ℝ) ≤ 27 * (L : ℝ) ^ 3 := by
  have h1 : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
    rw [Int.card_Icc]; omega
  rw [Finset.card_product, Finset.card_product, h1]
  push_cast
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  nlinarith [sq_nonneg ((L : ℝ))]

private lemma box_mesh_bounds {R B : ℕ} (hR : 1 ≤ R) (hB : 1 ≤ B)
    (g : (ℝ × ℝ × ℝ) → ℝ) (M : ℝ) (hM : 0 ≤ M) (hg : ∀ y, |g y| ≤ M) :
    let box := Finset.Icc (-((B * R : ℕ) : ℤ)) ((B * R : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((B * R : ℕ) : ℤ)) ((B * R : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((B * R : ℕ) : ℤ)) ((B * R : ℕ) : ℤ)
    (((R : ℝ) ^ 3)⁻¹ * ∑ i ∈ box,
      (g ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))) ^ 2) ≤
        27 * (B : ℝ) ^ 3 * M ^ 2 ∧
    (((R : ℝ) ^ 3)⁻¹ * ∑ i ∈ box,
      |g ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))|) ≤
        27 * (B : ℝ) ^ 3 * M := by
  intro box
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hR3_pos : (0 : ℝ) < (R : ℝ) ^ 3 := pow_pos hR_pos 3
  have hBR : 1 ≤ B * R := Nat.mul_le_mul hB hR
  have hcard : (box.card : ℝ) ≤ 27 * (B : ℝ) ^ 3 * (R : ℝ) ^ 3 := by
    have h := card_box_le (B * R) hBR
    have hpow : 27 * ((B * R : ℕ) : ℝ) ^ 3 = 27 * (B : ℝ) ^ 3 * (R : ℝ) ^ 3 := by
      push_cast; ring
    exact h.trans_eq hpow
  constructor
  · have hsum : (∑ i ∈ box,
        (g ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))) ^ 2) ≤
        (box.card : ℝ) * M ^ 2 := by
      calc _ ≤ ∑ _i ∈ box, M ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (g ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))), hM]) (hg _)
        _ = (box.card : ℝ) * M ^ 2 := by simp
    calc ((R : ℝ) ^ 3)⁻¹ * _ ≤ ((R : ℝ) ^ 3)⁻¹ * ((box.card : ℝ) * M ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hR3_pos))
      _ ≤ ((R : ℝ) ^ 3)⁻¹ * ((27 * (B : ℝ) ^ 3 * (R : ℝ) ^ 3) * M ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (sq_nonneg M))
            (inv_nonneg.mpr (le_of_lt hR3_pos))
      _ = 27 * (B : ℝ) ^ 3 * M ^ 2 := by field_simp [ne_of_gt hR3_pos]
  · have hsum : (∑ i ∈ box,
        |g ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))|) ≤
        (box.card : ℝ) * M := by
      calc _ ≤ ∑ _i ∈ box, M := Finset.sum_le_sum fun i _ => hg _
        _ = (box.card : ℝ) * M := by simp
    calc ((R : ℝ) ^ 3)⁻¹ * _ ≤ ((R : ℝ) ^ 3)⁻¹ * ((box.card : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hR3_pos))
      _ ≤ ((R : ℝ) ^ 3)⁻¹ * ((27 * (B : ℝ) ^ 3 * (R : ℝ) ^ 3) * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hM)
            (inv_nonneg.mpr (le_of_lt hR3_pos))
      _ = 27 * (B : ℝ) ^ 3 * M := by field_simp [ne_of_gt hR3_pos]

private lemma integral_cov_eq_centered {α : Type*} [MeasurableSpace α]
    (μM : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μM]
    (X Y : α → ℝ) (hX : MeasureTheory.MemLp X 2 μM) (hY : MeasureTheory.MemLp Y 2 μM) :
    ∫ ω, (X ω - ∫ ω', X ω' ∂μM) * (Y ω - ∫ ω', Y ω' ∂μM) ∂μM =
      (∫ ω, X ω * Y ω ∂μM) - (∫ ω, X ω ∂μM) * (∫ ω, Y ω ∂μM) := by
  let μX := ∫ ω', X ω' ∂μM
  let μY := ∫ ω', Y ω' ∂μM
  have hIX : MeasureTheory.Integrable X μM := hX.integrable one_le_two
  have hIY : MeasureTheory.Integrable Y μM := hY.integrable one_le_two
  have hIXY : MeasureTheory.Integrable (fun ω => X ω * Y ω) μM := hX.integrable_mul hY
  have h1 : MeasureTheory.Integrable (fun ω => X ω * Y ω - μX * Y ω) μM :=
    hIXY.sub (hIY.const_mul μX)
  have h2 : MeasureTheory.Integrable (fun ω => (X ω * Y ω - μX * Y ω) - μY * X ω) μM :=
    h1.sub (hIX.const_mul μY)
  have hexp : (fun ω => (X ω - μX) * (Y ω - μY)) =
      fun ω => ((X ω * Y ω - μX * Y ω) - μY * X ω) + μX * μY := by funext ω; ring
  rw [hexp, MeasureTheory.integral_add h2 (MeasureTheory.integrable_const _),
    MeasureTheory.integral_sub h1 (hIX.const_mul μY),
    MeasureTheory.integral_sub hIXY (hIY.const_mul μX),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  dsimp only [μX, μY]; ring

private lemma integral_var_eq_centered {α : Type*} [MeasurableSpace α]
    (μM : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μM]
    (X : α → ℝ) (hX : MeasureTheory.MemLp X 2 μM) :
    ∫ ω, (X ω - ∫ ω', X ω' ∂μM) ^ 2 ∂μM =
      (∫ ω, X ω * X ω ∂μM) - (∫ ω, X ω ∂μM) * (∫ ω, X ω ∂μM) := by
  simpa [sq] using integral_cov_eq_centered μM X X hX hX

/-! ### Part 3: Concrete Reflection Block, OS–GNS Hilbert Space, Sharp Gap, and Auxiliary lemma `(b), (c)` (`2d-main`) -/

set_option maxHeartbeats 1600000 in
/-- Section 2 Step 2d-main (`P306–340`, Auxiliary lemma premises `(b)` & `(c)`):
Concrete reflection block on `Ω = (ℝ³ → ℝ) → ℝ` with third coordinate `x.2.2` as time,
smooth compactly supported tests `IsTest`, positive-time tests `IsPosTest`, and complex Lipschitz
cylinders `𝒜_cyl`.

Named inputs `(K1)–(K5)` and provenance:
- `(K1)` *[standard infinite-volume Gibbs exhaustion]*: reflection-symmetric
 plane-separated free-cube models `M_cube k n` exhausting `(P_k k, X_k k, covSpin k)`.
- `(K2)` *[from another step of Section 2 — Step 1]*: joint characteristic-function convergence and
 uniform exponential moments of all real orders on `IsTest`.
- `(K3)` *[from another step of Section 2 — Schur variance bound `S604` from `(2.2)` + mean bound]*:
 uniform lattice-mesh second-moment bound on `IsTest`.
- `(K4)` *[cited earlier papers of the same author `[Hot, Thm 7.1, (8.1)]` and `[Mag, (1.3), §2]` — display `(2.2)` & scaling hypothesis]*: long-distance spin
 covariance decay for `|j₃ - i₃| ≥ R_k` and `A_R k * R_k⁶ ≤ C_scale * S_norm k ^ 2`.
- `(K5)` *[from another step of Section 2 — Step 5 Euclidean symmetry & short-distance nondegeneracy
 `P292–305`, plus the passage from characteristic functions to the law]*: reflection and 3D
 translation invariance of `P`, `SO(3)` rotation invariance of `Cov_P`, and one positive-time
 linear smear `w₀` with `0 < B(w₀_c, w₀_c)`.

Discharges (standalone theorem supplying the concrete reflection block for Theorem 2.1 plus
Auxiliary lemma premises `(b)` and `(c)`):
1. Complete real OS–GNS Hilbert space `H_OS` (the paper's complex space seen as a real Hilbert space
 via `Re B`, with complex vacuum plane `ℂ · 1 = ℝ · ι(1) ⊕ ℝ · ι(i)`), `ℝ`-linear map `ι`,
 dense bounded Lipschitz cylinders, and strongly continuous self-adjoint contractive positive
 semigroup `S t` (`t ≥ 0`);
2. Sharp spectral gap `0 < m < ∞`, attainment on `Centered = {oneVec, iVec}⊥`, vacuum-plane
 uniqueness of invariant vectors, and exact equality `sSup R_linear = m`;
3. Auxiliary lemma premise `(c)`: radial covariance exponential decay with constant `Var_P(X(φ))`;
4. Auxiliary lemma premise `(b)`: covariance convergence along `x_seq → x`. -/
theorem sec2_concrete_reflection_block_and_helper10_from_K1_to_K5_proof
    {mΩ : MeasurableSpace (((ℝ × ℝ × ℝ) → ℝ) → ℝ)}
    (P : MeasureTheory.Measure (((ℝ × ℝ × ℝ) → ℝ) → ℝ))
    [MeasureTheory.IsProbabilityMeasure P]
    {Ω_k : ℕ → Type} {mΩ_k : ∀ k, MeasurableSpace (Ω_k k)}
    (P_k : ∀ k, MeasureTheory.Measure (Ω_k k))
    [∀ k, MeasureTheory.IsProbabilityMeasure (P_k k)]
    (R : ℕ → ℕ) (hR : ∀ k, 1 ≤ R k)
    (S_norm : ℕ → ℝ) (hS_pos : ∀ k, 0 < S_norm k)
    (X_k : ∀ k, ((ℝ × ℝ × ℝ) → ℝ) → Ω_k k → ℝ)
    (M_cube : ∀ k n : ℕ,
      FiniteIsingModel (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)))
    (covSpin : ℕ → (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ) :
    -- Concrete model primitives
    let IsTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
    let IsPosTest : ((ℝ × ℝ × ℝ) → ℝ) → Prop := fun f =>
      IsTest f ∧ tsupport f ⊆ {x : ℝ × ℝ × ℝ | 0 < x.2.2}
    let refl3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun x => (x.1, x.2.1, -x.2.2)
    let trans3 : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun a x =>
      (x.1 - a.1, x.2.1 - a.2.1, x.2.2 - a.2.2)
    let eucNorm : (ℝ × ℝ × ℝ) → ℝ := fun x =>
      Real.sqrt (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)
    let matApply : Matrix (Fin 3) (Fin 3) ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun O x =>
      (O 0 0 * x.1 + O 0 1 * x.2.1 + O 0 2 * x.2.2,
       O 1 0 * x.1 + O 1 1 * x.2.1 + O 1 2 * x.2.2,
       O 2 0 * x.1 + O 2 1 * x.2.1 + O 2 2 * x.2.2)
    let ϑ : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) := fun ω f =>
      ω (fun x => f (refl3 x))
    let transΩ : (ℝ × ℝ × ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun a ω f => ω (fun x => f (trans3 a x))
    let τ : ℝ → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) → (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
      fun t => transΩ (0, 0, t)
    let coord : ∀ n : ℕ, (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) → ℤ × ℤ × ℤ :=
      fun n u => ((u.1.1 : ℤ) - (n : ℤ), (u.2.1.1 : ℤ) - (n : ℤ), (u.2.2.1 : ℤ) - (n : ℤ))
    let scaledCoord : ∀ k n : ℕ,
      (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) → ℝ × ℝ × ℝ := fun k n u =>
      (((coord n u).1 : ℝ) / (R k : ℝ),
       ((coord n u).2.1 : ℝ) / (R k : ℝ),
       ((coord n u).2.2 : ℝ) / (R k : ℝ))
    let X_cube : ∀ k n : ℕ, ((ℝ × ℝ × ℝ) → ℝ) →
      SpinConfig (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) → ℝ :=
      fun k n f σ => (S_norm k)⁻¹ * ∑ u, f (scaledCoord k n u) * spinVal (σ u)
    let siteSpin : ∀ n : ℕ, (ℤ × ℤ × ℤ) →
      SpinConfig (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) → ℝ :=
      fun n i σ => ∑ u, if coord n u = i then spinVal (σ u) else 0
    let covP : ((ℝ × ℝ × ℝ) → ℝ) → ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun f g =>
      (∫ ω, ω f * ω g ∂P) - (∫ ω, ω f ∂P) * (∫ ω, ω g ∂P)
    let covPk : ∀ k, ((ℝ × ℝ × ℝ) → ℝ) → ((ℝ × ℝ × ℝ) → ℝ) → ℝ := fun k f g =>
      (∫ ω, X_k k f ω * X_k k g ω ∂(P_k k)) -
        (∫ ω, X_k k f ω ∂(P_k k)) * (∫ ω, X_k k g ω ∂(P_k k))
    let box : ℕ → Finset (ℤ × ℤ × ℤ) := fun L =>
      Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ
        Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ
        Finset.Icc (-(L : ℤ)) (L : ℤ)
    -- (K1) Free-cube reflection-symmetry, plane-separation, and n -> ∞ exhaustion to P_k & covSpin
    (∀ k n : ℕ,
      let θ_n : (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) →
        (Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1)) :=
        fun u => (u.1, u.2.1, Fin.rev u.2.2)
      (∀ u v, (M_cube k n).J (θ_n u) (θ_n v) = (M_cube k n).J u v) ∧
      (∀ u, (M_cube k n).h (θ_n u) = (M_cube k n).h u) ∧
      (∀ u v, n < u.2.2.1 → v.2.2.1 < n → (M_cube k n).J u v = 0)) →
    (∀ k f, IsTest f → AEMeasurable (X_k k f) (P_k k)) →
    (∀ f, IsTest f → AEMeasurable (fun ω : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) => ω f) P) →
    (∀ (k d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
      ∀ H : (Fin d → ℝ) → ℂ, Continuous H →
        Filter.Tendsto
          (fun n => ∑ σ, ((M_cube k n).prob σ : ℂ) * H (fun l => X_cube k n (g l) σ))
          Filter.atTop
          (nhds (∫ ω, H (fun l => X_k k (g l) ω) ∂(P_k k)))) →
    (∀ k (i j : ℤ × ℤ × ℤ),
      Filter.Tendsto
        (fun n => (M_cube k n).cov (siteSpin n i) (siteSpin n j))
        Filter.atTop
        (nhds (covSpin k i j))) →
    -- (K2) Joint charFun convergence + uniform exponential moments of all real orders
    (∀ (d : ℕ) (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
      ∀ t : Fin d → ℝ,
        Filter.Tendsto
          (fun k => ∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * X_k k (g l) ω : ℝ) : ℂ)) ∂(P_k k))
          Filter.atTop
          (nhds (∫ ω, Complex.exp (Complex.I * ((∑ l : Fin d, t l * ω (g l) : ℝ) : ℂ)) ∂P))) →
    (∀ g, IsTest g → ∀ a : ℝ, ∃ M : ℝ, ∀ k : ℕ,
      MeasureTheory.Integrable (fun ω => Real.exp (a * X_k k g ω)) (P_k k) ∧
      ∫ ω, Real.exp (a * X_k k g ω) ∂(P_k k) ≤ M) →
    -- (K3) Uniform lattice-mesh second-moment bound
    (∃ C_K3 : ℝ, 0 ≤ C_K3 ∧ ∀ (k B : ℕ) (g : (ℝ × ℝ × ℝ) → ℝ),
      IsTest g →
      (∀ y : ℝ × ℝ × ℝ, g y ≠ 0 → |y.1| ≤ (B : ℝ) ∧ |y.2.1| ≤ (B : ℝ) ∧ |y.2.2| ≤ (B : ℝ)) →
      ∫ ω, (X_k k g ω) ^ 2 ∂(P_k k) ≤
        C_K3 * ((((R k : ℝ) ^ 3)⁻¹ *
            ∑ i ∈ box (B * R k),
              (g ((i.1 : ℝ) / (R k : ℝ), (i.2.1 : ℝ) / (R k : ℝ), (i.2.2 : ℝ) / (R k : ℝ))) ^ 2) +
          ((((R k : ℝ) ^ 3)⁻¹ *
            ∑ i ∈ box (B * R k),
              |g ((i.1 : ℝ) / (R k : ℝ), (i.2.1 : ℝ) / (R k : ℝ), (i.2.2 : ℝ) / (R k : ℝ))|) ^ 2))) →
    -- (K4) Display (2.2) long-distance spin-covariance decay + scaling bound A_R R^6 ≤ C S^2
    (∃ (C_cov c_lat C_scale : ℝ) (A_R : ℕ → ℝ),
      0 ≤ C_cov ∧ 0 < c_lat ∧ 0 ≤ C_scale ∧
      (∀ k, 0 ≤ A_R k ∧ A_R k * (R k : ℝ) ^ 6 ≤ C_scale * (S_norm k) ^ 2) ∧
      (∀ k (i j : ℤ × ℤ × ℤ),
        (R k : ℝ) ≤ |((j.2.2 - i.2.2 : ℤ) : ℝ)| →
        covSpin k i j ≤
          C_cov * A_R k * Real.exp (-c_lat * |((j.2.2 - i.2.2 : ℤ) : ℝ)| / (R k : ℝ)))) →
    -- (K5) Reflection + 3D translation invariance of P, SO(3) invariance of Cov_P, nondegeneracy
    MeasureTheory.MeasurePreserving ϑ P P →
    (∀ a : ℝ × ℝ × ℝ, MeasureTheory.MeasurePreserving (transΩ a) P P) →
    (∀ (O : Matrix (Fin 3) (Fin 3) ℝ), O.transpose * O = 1 → O.det = 1 →
      ∀ f g, IsTest f → IsTest g →
        covP (fun x => f (matApply O x)) (fun x => g (matApply O x)) = covP f g) →
    (∃ w₀ : (ℝ × ℝ × ℝ) → ℝ, IsPosTest w₀ ∧ 0 < covP (fun x => w₀ (refl3 x)) w₀) →
    -- Concrete complex Lipschitz cylinder class 𝒜_cyl
    let 𝒜_cyl : Set ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      {G | ∃ (d : ℕ) (f : Fin d → (ℝ × ℝ × ℝ) → ℝ) (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
        (∀ l, IsPosTest (f l)) ∧ (∀ l, 0 ≤ K l) ∧
        (∀ x y : Fin d → ℝ, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) ∧
        ∀ ω, G ω = F (fun l => ω (f l))}
    let linCentered : ((ℝ × ℝ × ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
      fun f ω => ((ω f - ∫ ω', ω' f ∂P : ℝ) : ℂ)
    ∃ (H_OS : Type) (_ : NormedAddCommGroup H_OS) (_ : InnerProductSpace ℝ H_OS)
      (_ : CompleteSpace H_OS)
      (ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS)
      (S : ℝ → (H_OS →L[ℝ] H_OS))
      (m : ℝ),
      let oneVec : H_OS := ι (fun _ => (1 : ℂ))
      let iVec : H_OS := ι (fun _ => Complex.I)
      let Centered : Set H_OS :=
        {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
      let R_centered : Set ℝ :=
        {r : ℝ | ∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t → ‖S t v‖ ≤ Real.exp (-r * t) * ‖v‖}
      let R_linear : Set ℝ :=
        {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
          ‖S t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
      -- (1) Concrete OS–GNS Hilbert space, density (incl. bounded cylinders), and semigroup
      (closure (ι '' 𝒜_cyl) = Set.univ ∧
       closure (ι '' {G ∈ 𝒜_cyl | ∃ M : ℝ, ∀ ω, ‖G ω‖ ≤ M}) = Set.univ ∧
       ι (fun _ => (0 : ℂ)) = 0 ∧
       (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl, ι (fun ω => G ω + H ω) = ι G + ι H) ∧
       (∀ (c : ℝ), ∀ G ∈ 𝒜_cyl, ι (fun ω => (c : ℂ) * G ω) = c • ι G) ∧
       (∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl,
         @inner ℝ H_OS _ (ι G) (ι H) = (∫ ω, star (G (ϑ ω)) * H ω ∂P).re) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, S t (ι G) = ι (fun ω => G (τ t ω))) ∧
       S 0 = ContinuousLinearMap.id ℝ H_OS ∧
       (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t)) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ u v : H_OS, @inner ℝ H_OS _ (S t u) v = @inner ℝ H_OS _ u (S t v)) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, ‖S t u‖ ≤ ‖u‖) ∧
       (∀ t : ℝ, 0 ≤ t → ∀ u : H_OS, 0 ≤ @inner ℝ H_OS _ u (S t u)) ∧
       (∀ u : H_OS, ContinuousOn (fun t : ℝ => S t u) (Set.Ici 0))) ∧
      -- (2) Conclusions (i)–(iv): sharp mass gap 0 < m < ∞, attainment, vacuum plane, linear equality
      (0 < m ∧ BddAbove R_centered ∧ m = sSup R_centered ∧
       (∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t →
         ‖S t v‖ ≤ Real.exp (-m * t) * ‖v‖ ∧
         @inner ℝ H_OS _ v (S t v) ≤ Real.exp (-m * t) * ‖v‖ ^ 2) ∧
       (∀ u : H_OS, (∃ t : ℝ, 0 < t ∧ S t u = u) → ∃ a b : ℝ, u = a • oneVec + b • iVec) ∧
       BddAbove R_linear ∧ sSup R_linear = m) ∧
      -- (3) Auxiliary lemma premise (c): radial covariance exponential decay with constant Var(X(φ))
      (∀ (φ : (ℝ × ℝ × ℝ) → ℝ) (r₀ r₁ : ℝ),
        IsTest φ → 0 < r₀ → r₀ < r₁ →
        (∀ x y : ℝ × ℝ × ℝ, eucNorm x = eucNorm y → φ x = φ y) →
        tsupport φ ⊆ {y : ℝ × ℝ × ℝ | eucNorm y ≤ r₀} →
        ∀ x : ℝ × ℝ × ℝ,
          |covP φ (fun y => φ (trans3 x y))| ≤
            covP φ φ * Real.exp (-m * (eucNorm x - 2 * r₁)) ∧
          (2 * r₁ ≤ eucNorm x → 0 ≤ covP φ (fun y => φ (trans3 x y)))) ∧
      -- (4) Auxiliary lemma premise (b): covariance convergence along x_seq → x
      (∀ (φ : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) (x_seq : ℕ → ℝ × ℝ × ℝ),
        IsTest φ →
        Filter.Tendsto x_seq Filter.atTop (nhds x) →
        Filter.Tendsto
          (fun k => covPk k φ (fun y => φ (trans3 (x_seq k) y)))
          Filter.atTop
          (nhds (covP φ (fun y => φ (trans3 x y))))) := by
  intro IsTest IsPosTest refl3 trans3 eucNorm matApply ϑ transΩ τ coord scaledCoord X_cube
    siteSpin covP covPk box hK1_cube hXk_meas hP_meas hK1_lim hK1_cov hK2_char hK2_exp
    hK3 hK4 hϑ_mp htrans_mp hSO3 hw0_ex 𝒜_cyl linCentered
  -- Basic algebraic identities for ϑ, transΩ, τ
  have hϑ_inv : ∀ ω, ϑ (ϑ ω) = ω := fun ω => by
    funext f; dsimp only [ϑ, refl3]; congr 1; funext x; simp
  have hτ_mp : ∀ t : ℝ, MeasureTheory.MeasurePreserving (τ t) P P := fun t => htrans_mp (0, 0, t)
  have hτ_zero : ∀ ω, τ 0 ω = ω := fun ω => by
    funext f; dsimp only [τ, transΩ, trans3]; congr 1; funext x; simp
  have hτ_add : ∀ s t ω, τ (s + t) ω = τ s (τ t ω) := fun s t ω => by
    funext f; dsimp only [τ, transΩ, trans3]; congr 1; funext x; congr 1
    ext <;> dsimp <;> ring
  have hϑτ : ∀ t ω, ϑ (τ t ω) = τ (-t) (ϑ ω) := fun t ω => by
    funext f; dsimp only [ϑ, τ, transΩ, refl3, trans3]; congr 1; funext x; congr 1
    ext <;> dsimp <;> ring
  -- Measurable equivalences for ϑ and transΩ a so MeasurePreserving.integral_comp works cleanly
  let eϑ : MeasurableEquiv (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
    { toFun := ϑ
      invFun := ϑ
      left_inv := hϑ_inv
      right_inv := hϑ_inv
      measurable_toFun := hϑ_mp.measurable
      measurable_invFun := hϑ_mp.measurable }
  let etrans : (ℝ × ℝ × ℝ) → MeasurableEquiv (((ℝ × ℝ × ℝ) → ℝ) → ℝ) (((ℝ × ℝ × ℝ) → ℝ) → ℝ) :=
    fun a =>
      { toFun := transΩ a
        invFun := transΩ (-a.1, -a.2.1, -a.2.2)
        left_inv := fun ω => by
          funext f; dsimp only [transΩ, trans3]; congr 1; funext x; congr 1
          ext <;> dsimp <;> ring
        right_inv := fun ω => by
          funext f; dsimp only [transΩ, trans3]; congr 1; funext x; congr 1
          ext <;> dsimp <;> ring
        measurable_toFun := (htrans_mp a).measurable
        measurable_invFun := (htrans_mp (-a.1, -a.2.1, -a.2.2)).measurable }
  -- Step 1 master wrapper for finite tuples of IsTest functions
  have hStep1 : ∀ {d : ℕ} (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
      (∀ (H : (Fin d → ℝ) → ℂ) (C α : ℝ), Continuous H → 0 ≤ C → 0 ≤ α →
        (∀ x, ‖H x‖ ≤ C * Real.exp (α * ∑ l : Fin d, |x l|)) →
        (∀ k, MeasureTheory.Integrable (fun ω => H (fun l => X_k k (g l) ω)) (P_k k)) ∧
        MeasureTheory.Integrable (fun ω => H (fun l => ω (g l))) P ∧
        Filter.Tendsto (fun k => ∫ ω, H (fun l => X_k k (g l) ω) ∂(P_k k)) Filter.atTop
          (nhds (∫ ω, H (fun l => ω (g l)) ∂P))) ∧
      (∀ (H : (Fin d → ℝ) → ℝ) (C α : ℝ), Continuous H → 0 ≤ C → 0 ≤ α →
        (∀ x, |H x| ≤ C * Real.exp (α * ∑ l : Fin d, |x l|)) →
        (∀ k, MeasureTheory.Integrable (fun ω => H (fun l => X_k k (g l) ω)) (P_k k)) ∧
        MeasureTheory.Integrable (fun ω => H (fun l => ω (g l))) P ∧
        Filter.Tendsto (fun k => ∫ ω, H (fun l => X_k k (g l) ω) ∂(P_k k)) Filter.atTop
          (nhds (∫ ω, H (fun l => ω (g l)) ∂P))) := by
    intro d g hg
    have hmaster := charFun_expMom_to_moments_var_logLaplace_proof
      P_k P (fun k ω l => X_k k (g l) ω) (fun ω l => ω (g l))
      (fun k => aemeasurable_pi_iff.mpr fun l => hXk_meas k (g l) (hg l))
      (aemeasurable_pi_iff.mpr fun l => hP_meas (g l) (hg l))
      (fun t => hK2_char d g hg t)
      (fun l a => hK2_exp (g l) (hg l) a)
    exact ⟨hmaster.2.1, hmaster.2.2.1⟩
  -- Helper: Lipschitz functions on Fin d → ℝ are continuous and exponentially bounded
  have hLip_cont_exp : ∀ {d : ℕ} (F : (Fin d → ℝ) → ℂ) (K : Fin d → ℝ),
      (∀ l, 0 ≤ K l) → (∀ x y, ‖F x - F y‖ ≤ ∑ l : Fin d, K l * |x l - y l|) →
      Continuous F ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖F x‖ ≤ C * Real.exp (1 * ∑ l : Fin d, |x l|) := by
    intro d F K hK hLip
    have hcont : Continuous F := by
      rw [Metric.continuous_iff]
      intro x ε hε
      let Ksum : ℝ := ∑ l : Fin d, K l
      have hKsum_nn : 0 ≤ Ksum := Finset.sum_nonneg fun l _ => hK l
      refine ⟨ε / (Ksum + 1), div_pos hε (by linarith), fun y hy => ?_⟩
      rw [dist_eq_norm]
      have hle : ‖F y - F x‖ ≤ Ksum * dist y x := by
        calc ‖F y - F x‖ ≤ ∑ l : Fin d, K l * |y l - x l| := hLip y x
          _ ≤ ∑ l : Fin d, K l * dist y x := Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_left (by
                have := dist_le_pi_dist y x l
                simpa [Real.dist_eq] using this) (hK l)
          _ = Ksum * dist y x := by rw [← Finset.sum_mul]
      calc ‖F y - F x‖ ≤ Ksum * dist y x := hle
        _ ≤ Ksum * (ε / (Ksum + 1)) := mul_le_mul_of_nonneg_left (le_of_lt hy) hKsum_nn
        _ < (Ksum + 1) * (ε / (Ksum + 1)) := by nlinarith [div_pos hε (by linarith : 0 < Ksum + 1)]
        _ = ε := mul_div_cancel₀ ε (by linarith)
    refine ⟨hcont, ‖F 0‖ + ∑ l : Fin d, K l,
      add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun l _ => hK l), fun x => ?_⟩
    have htri : ‖F x‖ ≤ ‖F 0‖ + ∑ l : Fin d, K l * |x l| := by
      have h1 : ‖F x‖ ≤ ‖F 0‖ + ‖F x - F 0‖ := norm_le_insert' (F x) (F 0)
      have h2 : ‖F x - F 0‖ ≤ ∑ l : Fin d, K l * |x l| := by simpa using hLip x 0
      linarith
    have hsum_le : ∑ l : Fin d, K l * |x l| ≤ (∑ l : Fin d, K l) * ∑ l : Fin d, |x l| := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun m _ => abs_nonneg (x m)) (Finset.mem_univ l)) (hK l)
    have hexp_ge : 1 + ∑ l : Fin d, |x l| ≤ Real.exp (1 * ∑ l : Fin d, |x l|) := by
      rw [one_mul]; linarith [Real.add_one_le_exp (∑ l : Fin d, |x l|)]
    have hKsum_nn : 0 ≤ ∑ l : Fin d, K l := Finset.sum_nonneg fun l _ => hK l
    have habs_nn : 0 ≤ ∑ l : Fin d, |x l| := Finset.sum_nonneg fun l _ => abs_nonneg _
    nlinarith [norm_nonneg (F 0)]
  -- Real version of (K1) expectation convergence
  have hK1_lim_R : ∀ (k : ℕ) {d : ℕ} (g : Fin d → (ℝ × ℝ × ℝ) → ℝ), (∀ l, IsTest (g l)) →
      ∀ H : (Fin d → ℝ) → ℝ, Continuous H →
        Filter.Tendsto
          (fun n => (M_cube k n).expect (fun σ => H (fun l => X_cube k n (g l) σ)))
          Filter.atTop
          (nhds (∫ ω, H (fun l => X_k k (g l) ω) ∂(P_k k))) := by
    intro k d g hg H hH
    have hC := hK1_lim k d g hg (fun x => (H x : ℂ)) (Complex.continuous_ofReal.comp hH)
    have hre := (Complex.continuous_re.tendsto _).comp hC
    have h1 : (Complex.re ∘ fun n => ∑ σ, ((M_cube k n).prob σ : ℂ) * ((H (fun l => X_cube k n (g l) σ) : ℝ) : ℂ)) =
        fun n => (M_cube k n).expect (fun σ => H (fun l => X_cube k n (g l) σ)) := by
      funext n
      dsimp only [Function.comp_apply, FiniteIsingModel.expect]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun σ _ => by
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h1] at hre
    have h2 : (∫ ω, ((H (fun l => X_k k (g l) ω) : ℝ) : ℂ) ∂(P_k k)).re =
        ∫ ω, H (fun l => X_k k (g l) ω) ∂(P_k k) := by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    rwa [h2] at hre
  -- X_k linearity in L²(P_k): E[(X_k(f) - X_k(g) - X_k(f - g))²] = 0
  have hXk_sub_L2 : ∀ k f g, IsTest f → IsTest g →
      ∫ ω, (X_k k f ω - X_k k g ω - X_k k (fun x => f x - g x) ω) ^ 2 ∂(P_k k) = 0 := by
    intro k f g hf hg
    let fs : Fin 3 → (ℝ × ℝ × ℝ) → ℝ := ![f, g, fun x => f x - g x]
    have hfs : ∀ l, IsTest (fs l) := fun l => by
      fin_cases l
      · exact hf
      · exact hg
      · exact isTest3_sub hf hg
    let H : (Fin 3 → ℝ) → ℝ := fun v => (v 0 - v 1 - v 2) ^ 2
    have hH : Continuous H :=
      (((continuous_apply 0).sub (continuous_apply 1)).sub (continuous_apply 2)).pow 2
    have hlim := hK1_lim_R k fs hfs H hH
    have hzero : ∀ n, (M_cube k n).expect (fun σ => H (fun l => X_cube k n (fs l) σ)) = 0 := by
      intro n
      unfold FiniteIsingModel.expect
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hlin : X_cube k n f σ - X_cube k n g σ - X_cube k n (fun x => f x - g x) σ = 0 := by
        dsimp only [X_cube]
        rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        suffices (∑ u, (f (scaledCoord k n u) * spinVal (σ u) -
            g (scaledCoord k n u) * spinVal (σ u) -
            (f (scaledCoord k n u) - g (scaledCoord k n u)) * spinVal (σ u))) = 0 by
          rw [this, mul_zero]
        refine Finset.sum_eq_zero fun u _ => by ring
      dsimp only [H, fs]
      simp [hlin]
    simp_rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- Covariance convergence under P_k -> P, and L2 moment bounds under P
  have hcov_tendsto : ∀ f g, IsTest f → IsTest g →
      Filter.Tendsto (fun k => covPk k f g) Filter.atTop (nhds (covP f g)) := by
    intro f g hf hg
    let fs : Fin 2 → (ℝ × ℝ × ℝ) → ℝ := ![f, g]
    have hfs : ∀ l, IsTest (fs l) := fun l => by fin_cases l <;> assumption
    have hmaster := charFun_expMom_to_moments_var_logLaplace_proof
      P_k P (fun k ω l => X_k k (fs l) ω) (fun ω l => ω (fs l))
      (fun k => aemeasurable_pi_iff.mpr fun l => hXk_meas k (fs l) (hfs l))
      (aemeasurable_pi_iff.mpr fun l => hP_meas (fs l) (hfs l))
      (fun t => hK2_char 2 fs hfs t)
      (fun l a => hK2_exp (fs l) (hfs l) a)
    exact (hmaster.2.2.2.2.1 0 1).1
  have hL2_P_test : ∀ f, IsTest f → MeasureTheory.MemLp (fun ω => ω f) 2 P := by
    intro f hf
    have h1 := (hStep1 (fun _ : Fin 1 => f) (fun _ => hf)).2 (fun x => (x 0) ^ 2) 2 2
      ((continuous_apply 0).pow 2) (by norm_num) (by norm_num) (fun x => by
        have habs : |x 0| ≤ Real.exp |x 0| := le_trans (by linarith) (Real.add_one_le_exp |x 0|)
        have hsq : (x 0) ^ 2 ≤ Real.exp (2 * |x 0|) := by
          rw [← sq_abs, show (2 : ℝ) * |x 0| = |x 0| + |x 0| by ring, Real.exp_add, ← sq]
          exact sq_le_sq' (by linarith [abs_nonneg (x 0), Real.exp_pos |x 0|]) habs
        rw [abs_of_nonneg (sq_nonneg _), Fin.sum_univ_one]
        linarith [Real.exp_pos (2 * |x 0|)])
    have hint : MeasureTheory.Integrable (fun ω => ‖ω f‖ ^ 2) P := by
      simpa [Real.norm_eq_abs, sq_abs] using h1.2.1
    exact (MeasureTheory.memLp_two_iff_integrable_sq_norm
      (hP_meas f hf).aestronglyMeasurable).mpr hint
  -- Verify 𝒜_cyl properties: MemLp 2, 1, add, ℂ-smul, shift, and hRP!
  have h𝒜_L2 : ∀ G ∈ 𝒜_cyl, MeasureTheory.MemLp G 2 P := by
    intro G hG
    rcases hG with ⟨d, f, F, K, hf, hK, hLip, hGeq⟩
    rcases hLip_cont_exp F K hK hLip with ⟨hFcont, C, hC, hFexp⟩
    have hsq := (hStep1 f (fun l => (hf l).1)).2 (fun x => ‖F x‖ ^ 2) (C ^ 2) 2
      (hFcont.norm.pow 2) (sq_nonneg C) (by norm_num) (fun x => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have hle := hFexp x
        have hsq' : ‖F x‖ ^ 2 ≤ (C * Real.exp (1 * ∑ l : Fin d, |x l|)) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (F x)]) hle
        calc ‖F x‖ ^ 2 ≤ (C * Real.exp (1 * ∑ l : Fin d, |x l|)) ^ 2 := hsq'
          _ = C ^ 2 * Real.exp (2 * ∑ l : Fin d, |x l|) := by
              rw [mul_pow, ← Real.exp_nat_mul]; ring_nf)
    have hmeas : MeasureTheory.AEStronglyMeasurable G P := by
      have heq : G = fun ω => F (fun l => ω (f l)) := funext hGeq
      rw [heq]
      exact (hFcont.measurable.comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun l => hP_meas (f l) (hf l).1)).aestronglyMeasurable
    have hint : MeasureTheory.Integrable (fun ω => ‖G ω‖ ^ 2) P := by
      have heq : (fun ω => ‖G ω‖ ^ 2) = fun ω => ‖F (fun l => ω (f l))‖ ^ 2 := by
        funext ω; rw [hGeq ω]
      rw [heq]; exact hsq.2.1
    exact (MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas).mpr hint
  have h𝒜_const : ∀ c : ℂ, (fun _ => c) ∈ 𝒜_cyl := fun c =>
    ⟨0, Fin.elim0, fun _ => c, Fin.elim0, fun l => Fin.elim0 l, fun l => Fin.elim0 l,
      fun _ _ => by simp, fun _ => rfl⟩
  have h𝒜_one : (fun _ => (1 : ℂ)) ∈ 𝒜_cyl := h𝒜_const 1
  have h𝒜_add : ∀ G ∈ 𝒜_cyl, ∀ H ∈ 𝒜_cyl, (fun ω => G ω + H ω) ∈ 𝒜_cyl := by
    intro G hG H hH
    rcases hG with ⟨d1, f1, F1, K1, hf1, hK1, hLip1, hGeq⟩
    rcases hH with ⟨d2, f2, F2, K2, hf2, hK2, hLip2, hHeq⟩
    let f12 : Fin (d1 + d2) → (ℝ × ℝ × ℝ) → ℝ :=
      fun l => if h : l.1 < d1 then f1 ⟨l.1, h⟩ else f2 ⟨l.1 - d1, by omega⟩
    let K12 : Fin (d1 + d2) → ℝ :=
      fun l => if h : l.1 < d1 then K1 ⟨l.1, h⟩ else K2 ⟨l.1 - d1, by omega⟩
    refine ⟨d1 + d2, f12,
      fun x => F1 (fun l => x (Fin.castAdd d2 l)) + F2 (fun l => x (Fin.natAdd d1 l)),
      K12, ?_, ?_, ?_, ?_⟩
    · intro l; dsimp only [f12]; split_ifs with h
      · exact hf1 ⟨l.1, h⟩
      · exact hf2 ⟨l.1 - d1, by omega⟩
    · intro l; dsimp only [K12]; split_ifs with h
      · exact hK1 ⟨l.1, h⟩
      · exact hK2 ⟨l.1 - d1, by omega⟩
    · intro x y
      rw [Fin.sum_univ_add]
      have h1 : ‖F1 (fun l => x (Fin.castAdd d2 l)) + F2 (fun l => x (Fin.natAdd d1 l)) -
          (F1 (fun l => y (Fin.castAdd d2 l)) + F2 (fun l => y (Fin.natAdd d1 l)))‖ ≤
          ‖F1 (fun l => x (Fin.castAdd d2 l)) - F1 (fun l => y (Fin.castAdd d2 l))‖ +
          ‖F2 (fun l => x (Fin.natAdd d1 l)) - F2 (fun l => y (Fin.natAdd d1 l))‖ := by
        simpa [add_sub_add_comm] using norm_add_le
          (F1 (fun l => x (Fin.castAdd d2 l)) - F1 (fun l => y (Fin.castAdd d2 l)))
          (F2 (fun l => x (Fin.natAdd d1 l)) - F2 (fun l => y (Fin.natAdd d1 l)))
      have h2 := add_le_add
        (hLip1 (fun l => x (Fin.castAdd d2 l)) (fun l => y (Fin.castAdd d2 l)))
        (hLip2 (fun l => x (Fin.natAdd d1 l)) (fun l => y (Fin.natAdd d1 l)))
      refine h1.trans (h2.trans_eq ?_)
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [K12, i.2]
      · refine Finset.sum_congr rfl fun j _ => by
          have hnot : ¬ (d1 + j.1 < d1) := by omega
          simp [K12, hnot]
    · intro ω
      dsimp only
      rw [hGeq ω, hHeq ω]
      congr 1
      · congr 1; funext i; simp [f12, i.2]
      · congr 1; funext j; dsimp only [f12]; simp
  have h𝒜_smul : ∀ (c : ℂ), ∀ G ∈ 𝒜_cyl, (fun ω => c * G ω) ∈ 𝒜_cyl := by
    intro c G hG
    rcases hG with ⟨d, f, F, K, hf, hK, hLip, hGeq⟩
    refine ⟨d, f, fun x => c * F x, fun l => ‖c‖ * K l, hf,
      fun l => mul_nonneg (norm_nonneg c) (hK l), fun x y => ?_, fun ω => by dsimp only; rw [hGeq ω]⟩
    rw [← mul_sub, norm_mul]
    calc ‖c‖ * ‖F x - F y‖ ≤ ‖c‖ * ∑ l : Fin d, K l * |x l - y l| :=
          mul_le_mul_of_nonneg_left (hLip x y) (norm_nonneg c)
      _ = ∑ l : Fin d, (‖c‖ * K l) * |x l - y l| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  have h𝒜_shift : ∀ t : ℝ, 0 ≤ t → ∀ G ∈ 𝒜_cyl, (fun ω => G (τ t ω)) ∈ 𝒜_cyl := by
    intro t ht G hG
    rcases hG with ⟨d, f, F, K, hf, hK, hLip, hGeq⟩
    refine ⟨d, fun l x => f l (trans3 (0, 0, t) x), F, K,
      fun l => isPosTest3_shift ht (hf l), hK, hLip, fun ω => by dsimp only; rw [hGeq (τ t ω)]⟩
  have hlin_mem : ∀ f, IsPosTest f → linCentered f ∈ 𝒜_cyl := by
    intro f hf
    refine ⟨1, fun _ => f, fun x => ((x 0 - ∫ ω', ω' f ∂P : ℝ) : ℂ), fun _ => 1,
      fun _ => hf, fun _ => zero_le_one, fun x y => ?_, fun _ => rfl⟩
    simp only [Fin.sum_univ_one, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have : x 0 - ∫ ω', ω' f ∂P - (y 0 - ∫ ω', ω' f ∂P) = x 0 - y 0 := by ring
    rw [this]
  -- Reflection positivity hRP on 𝒜_cyl from 2d-finite + (K1) + (K2) + Step 1
  have hRP : ∀ G ∈ 𝒜_cyl,
      (∫ ω, star (G (ϑ ω)) * G ω ∂P).im = 0 ∧
      0 ≤ (∫ ω, star (G (ϑ ω)) * G ω ∂P).re := by
    intro G hG
    rcases hG with ⟨d, f, F, K, hf, hK, hLip, hGeq⟩
    rcases hLip_cont_exp F K hK hLip with ⟨hFcont, C, hC, hFexp⟩
    let g : Fin (d + d) → (ℝ × ℝ × ℝ) → ℝ :=
      fun l => if h : l.1 < d then fun x => f ⟨l.1, h⟩ (refl3 x) else f ⟨l.1 - d, by omega⟩
    have hg_left : ∀ i : Fin d, g (Fin.castAdd d i) = fun x => f i (refl3 x) := fun i => by
      simp [g, i.2]
    have hg_right : ∀ j : Fin d, g (Fin.natAdd d j) = f j := fun j => by
      simp [g]
    have hg : ∀ l, IsTest (g l) := fun l => by
      dsimp only [g]
      split_ifs with h
      · exact isTest3_refl3 (hf ⟨l.1, h⟩).1
      · exact (hf ⟨l.1 - d, by omega⟩).1
    let H : (Fin (d + d) → ℝ) → ℂ := fun x =>
      star (F (fun l => x (Fin.castAdd d l))) * F (fun l => x (Fin.natAdd d l))
    have hH_cont : Continuous H :=
      (continuous_star.comp (hFcont.comp (continuous_pi fun l => continuous_apply _))).mul
        (hFcont.comp (continuous_pi fun l => continuous_apply _))
    have hH_exp : ∀ x, ‖H x‖ ≤ C ^ 2 * Real.exp (1 * ∑ l : Fin (d + d), |x l|) := by
      intro x
      dsimp only [H]
      rw [norm_mul, norm_star, Fin.sum_univ_add, mul_add, Real.exp_add]
      have h1 := hFexp (fun l => x (Fin.castAdd d l))
      have h2 := hFexp (fun l => x (Fin.natAdd d l))
      calc ‖F _‖ * ‖F _‖ ≤ (C * Real.exp (1 * ∑ l, |x (Fin.castAdd d l)|)) *
            (C * Real.exp (1 * ∑ l, |x (Fin.natAdd d l)|)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = C ^ 2 * (Real.exp (1 * ∑ l, |x (Fin.castAdd d l)|) *
            Real.exp (1 * ∑ l, |x (Fin.natAdd d l)|)) := by ring
    -- For each k, n: 2d-finite gives im = 0 and re ≥ 0 on M_cube k n
    have hPk_RP : ∀ k,
        (∫ ω, H (fun l => X_k k (g l) ω) ∂(P_k k)).im = 0 ∧
        0 ≤ (∫ ω, H (fun l => X_k k (g l) ω) ∂(P_k k)).re := by
      intro k
      have hlim_n := hK1_lim k (d + d) g hg H hH_cont
      have hcube_RP : ∀ n,
          (∑ σ, ((M_cube k n).prob σ : ℂ) * H (fun l => X_cube k n (g l) σ)).im = 0 ∧
          0 ≤ (∑ σ, ((M_cube k n).prob σ : ℂ) * H (fun l => X_cube k n (g l) σ)).re := by
        intro n
        have h2df := (sec2_free_cube_plane_reflection_positivity_proof n).1 (M_cube k n)
          (hK1_cube k n).1 (hK1_cube k n).2.1 (hK1_cube k n).2.2
        let G_kn : SpinConfig (CubeV n) → ℂ := fun σ => F (fun l => X_cube k n (f l) σ)
        have hG_kn_pos : ∀ σ σ', (∀ u : CubeV n, n < u.2.2.1 → σ u = σ' u) →
            G_kn σ = G_kn σ' := by
          intro σ σ' hagree
          dsimp only [G_kn]
          congr 1; funext l
          dsimp only [X_cube]
          congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hgt : n < u.2.2.1
          · rw [hagree u hgt]
          · have hf0 : f l (scaledCoord k n u) = 0 := by
              by_contra hne
              have hpos := (hf l).2 (subset_tsupport (f l) hne)
              dsimp only [scaledCoord, coord] at hpos
              have hRk_pos : (0 : ℝ) < (R k : ℝ) := by
                exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hR k))
              have hz_pos : (0 : ℝ) < (((u.2.2.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) :=
                (div_pos_iff_of_pos_right hRk_pos).mp hpos
              have hz_int : (0 : ℤ) < (u.2.2.1 : ℤ) - (n : ℤ) := by exact_mod_cast hz_pos
              omega
            simp [hf0]
        have hRP_n := h2df.2.2.1 G_kn hG_kn_pos
        -- Match H (X_cube g σ) with star (G_kn (ϑ_n σ)) * G_kn σ
        have hmatch : ∀ σ : SpinConfig (CubeV n),
            H (fun l => X_cube k n (g l) σ) = star (G_kn (cubeCfgRefl n σ)) * G_kn σ := by
          intro σ
          dsimp only [H, G_kn]
          refine congrArg₂ (· * ·) (congrArg star (congrArg F (funext fun l => ?_)))
            (congrArg F (funext fun l => by rw [hg_right l]))
          rw [hg_left l]
          dsimp only [X_cube, cubeCfgRefl]
          congr 1
          refine (Fintype.sum_equiv (cubeRefl_involutive n).toPerm _ _ fun u => ?_).symm
          simp only [Function.Involutive.coe_toPerm]
          have hsc : scaledCoord k n (cubeRefl n u) = refl3 (scaledCoord k n u) := by
            dsimp only [scaledCoord, coord, refl3]
            have hval := cubeRefl_val n u
            have hu_le : u.2.2.1 ≤ 2 * n := by have := u.2.2.2; omega
            have hz : ((((cubeRefl n u).2.2.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) =
                -(((u.2.2.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) := by
              rw [hval]; push_cast [hu_le]; ring
            exact Prod.ext rfl (Prod.ext rfl (by
              change ((((cubeRefl n u).2.2.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) / (R k : ℝ) =
                  -((((u.2.2.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) / (R k : ℝ))
              rw [hz, neg_div]))
          have hrefl3_inv : ∀ x, refl3 (refl3 x) = x := fun ⟨a, b, c⟩ => by simp [refl3]
          rw [hsc, hrefl3_inv]
        have hsum_eq : (∑ σ : SpinConfig (CubeV n), ((M_cube k n).prob σ : ℂ) * H (fun l => X_cube k n (g l) σ)) =
            ∑ σ : SpinConfig (CubeV n), ((M_cube k n).prob σ : ℂ) * star (G_kn (cubeCfgRefl n σ)) * G_kn σ :=
          Finset.sum_congr rfl fun σ _ => by rw [hmatch σ, mul_assoc]
        rw [hsum_eq]
        exact ⟨hRP_n.2.1, hRP_n.2.2⟩
      have him := (Complex.continuous_im.tendsto _).comp hlim_n
      have hre := (Complex.continuous_re.tendsto _).comp hlim_n
      refine ⟨?_, ?_⟩
      · have h0 : (Complex.im ∘ fun n => ∑ σ, ((M_cube k n).prob σ : ℂ) * H (fun l => X_cube k n (g l) σ)) =
            fun _ => 0 := funext fun n => (hcube_RP n).1
        rw [h0] at him
        exact tendsto_nhds_unique him tendsto_const_nhds
      · exact ge_of_tendsto hre (Filter.Eventually.of_forall fun n => (hcube_RP n).2)
    have hlim_k := ((hStep1 g hg).1 H (C ^ 2) 1 hH_cont (sq_nonneg C) zero_le_one hH_exp).2.2
    have hmatchP : (fun ω => H (fun l => ω (g l))) = fun ω => star (G (ϑ ω)) * G ω := by
      funext ω
      dsimp only [H]
      rw [hGeq (ϑ ω), hGeq ω]
      congr 1
      · congr 1; congr 1; funext l; rw [hg_left l]
      · congr 1; funext l; rw [hg_right l]
    rw [hmatchP] at hlim_k
    have him := (Complex.continuous_im.tendsto _).comp hlim_k
    have hre := (Complex.continuous_re.tendsto _).comp hlim_k
    refine ⟨?_, ?_⟩
    · have h0 : (Complex.im ∘ fun k => ∫ ω, H (fun l => X_k k (g l) ω) ∂(P_k k)) = fun _ => 0 :=
        funext fun k => (hPk_RP k).1
      rw [h0] at him
      exact tendsto_nhds_unique him tendsto_const_nhds
    · exact ge_of_tendsto hre (Filter.Eventually.of_forall fun k => (hPk_RP k).2)
  -- Invoke Step 2b on (P, ϑ, τ, 𝒜_cyl)
  have h2b := reflection_positive_semigroup_block_and_sharp_decay_proof
    P ϑ τ hϑ_mp hτ_mp hϑ_inv hτ_zero hτ_add hϑτ 𝒜_cyl
    h𝒜_L2 h𝒜_one h𝒜_add h𝒜_smul h𝒜_shift hRP
  -- Build ℝ-submodule A_sub for 𝒜_cyl and invoke S2191
  let A_sub : Submodule ℝ ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) :=
    { carrier := 𝒜_cyl
      add_mem' := fun {G H} hG hH => h𝒜_add G hG H hH
      zero_mem' := h𝒜_const 0
      smul_mem' := fun c {G} hG => by
        simpa [Pi.smul_def, Complex.real_smul] using h𝒜_smul (c : ℂ) G hG }
  let B_R : ↥A_sub → ↥A_sub → ℝ := fun G H => (∫ ω, star (G.1 (ϑ ω)) * H.1 ω ∂P).re
  let T_R : ℝ → ↥A_sub → ↥A_sub := fun t G =>
    ⟨fun ω => G.1 (τ (max t 0) ω), h𝒜_shift (max t 0) (le_max_right t 0) G.1 G.2⟩
  have hB_int : ∀ G H : ↥A_sub, MeasureTheory.Integrable (fun ω => star (G.1 (ϑ ω)) * H.1 ω) P := by
    intro G H
    have hG2 : MeasureTheory.MemLp (fun ω => star (G.1 (ϑ ω))) 2 P :=
      ((h𝒜_L2 G.1 G.2).comp_measurePreserving hϑ_mp).continuousLinearMap_comp
        Complex.conjCLE.toContinuousLinearMap
    exact hG2.integrable_mul (h𝒜_L2 H.1 H.2)
  have hB_pos : ∀ G : ↥A_sub, 0 ≤ B_R G G := fun G => (hRP G.1 G.2).2
  have hB_symm : ∀ G H : ↥A_sub, B_R G H = B_R H G := by
    intro G H
    dsimp only [B_R]
    have h1 : (∫ ω, star (G.1 (ϑ ω)) * H.1 ω ∂P) =
        star (∫ ω, star (H.1 (ϑ ω)) * G.1 ω ∂P) := by
      have hchange : (∫ ω, star (G.1 (ϑ ω)) * H.1 ω ∂P) =
          ∫ ω, star (G.1 ω) * H.1 (ϑ ω) ∂P := by
        simpa [hϑ_inv] using
          (hϑ_mp.integral_comp eϑ.measurableEmbedding (fun ω => star (G.1 (ϑ ω)) * H.1 ω)).symm
      rw [hchange]
      have hstar : star (∫ ω, star (H.1 (ϑ ω)) * G.1 ω ∂P) =
          ∫ ω, star (star (H.1 (ϑ ω)) * G.1 ω) ∂P :=
        (Complex.conjCLE.integral_comp_comm (fun ω => star (H.1 (ϑ ω)) * G.1 ω)).symm
      rw [hstar]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp [star_mul', mul_comm]
    rw [h1, Complex.star_def, Complex.conj_re]
  have hB_add_left : ∀ G1 G2 H : ↥A_sub, B_R (G1 + G2) H = B_R G1 H + B_R G2 H := by
    intro G1 G2 H
    dsimp only [B_R]
    have heq : (fun ω => star ((G1 + G2).1 (ϑ ω)) * H.1 ω) =
        fun ω => star (G1.1 (ϑ ω)) * H.1 ω + star (G2.1 (ϑ ω)) * H.1 ω := by
      funext ω; simp [add_mul]
    rw [heq, MeasureTheory.integral_add (hB_int G1 H) (hB_int G2 H), Complex.add_re]
  have hB_smul_left : ∀ (c : ℝ) (G H : ↥A_sub), B_R (c • G) H = c * B_R G H := by
    intro c G H
    dsimp only [B_R]
    have heq : (fun ω => star ((c • G).1 (ϑ ω)) * H.1 ω) =
        fun ω => (c : ℂ) * (star (G.1 (ϑ ω)) * H.1 ω) := by
      funext ω
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, Complex.real_smul, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      ring
    rw [heq, MeasureTheory.integral_const_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hT_zero : ∀ G : ↥A_sub, T_R 0 G = G := by
    intro G; ext ω; simp [T_R, hτ_zero]
  have hT_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ G : ↥A_sub, T_R (s + t) G = T_R s (T_R t G) := by
    intro s t hs ht G
    have hst : 0 ≤ s + t := add_nonneg hs ht
    refine Subtype.ext (funext fun ω => ?_)
    change G.1 (τ (max (s + t) 0) ω) = G.1 (τ (max t 0) (τ (max s 0) ω))
    rw [max_eq_left hs, max_eq_left ht, max_eq_left hst, ← hτ_add t s ω, add_comm]
  have hT_symm : ∀ t : ℝ, 0 ≤ t → ∀ G H : ↥A_sub, B_R (T_R t G) H = B_R G (T_R t H) := by
    intro t ht G H
    dsimp only [B_R, T_R]
    rw [max_eq_left ht]
    exact congrArg Complex.re (h2b.1.1 t ht G.1 G.2 H.1 H.2)
  have hB_unif : ∀ G : ↥A_sub, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → B_R G (T_R t G) ≤ M := by
    intro G
    refine ⟨∫ ω, ‖G.1 ω‖ ^ 2 ∂P, MeasureTheory.integral_nonneg fun ω => sq_nonneg _, fun t ht => ?_⟩
    dsimp only [B_R, T_R]
    rw [max_eq_left ht]
    exact (h2b.2.2.1 G.1 G.2 t ht).2
  -- Construct concrete (H_OS, ι_sub, S) via S2191!
  rcases sec5_os_gns_quotient_hilbert_space_construction_proof B_R T_R hB_pos hB_symm
      hB_add_left hB_smul_left hT_zero hT_add hT_symm hB_unif with
    ⟨H_OS, hNorm, hInner, hComp, ι_sub, S, hι_dense, hι_inner, hS_intertwine, hS_zero,
      hS_add, hS_symm, hS_contr, hS_nonneg, hS_gap, hS_cont⟩
  classical
  let ι : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) → H_OS :=
    fun G => if h : G ∈ 𝒜_cyl then ι_sub ⟨G, h⟩ else 0
  have hι_eq : ∀ G (hG : G ∈ 𝒜_cyl), ι G = ι_sub ⟨G, hG⟩ := fun G hG => by simp [ι, hG]
  have hι_image : ι '' 𝒜_cyl = Set.range ι_sub := by
    ext u; constructor
    · rintro ⟨G, hG, rfl⟩; exact ⟨⟨G, hG⟩, (hι_eq G hG).symm⟩
    · rintro ⟨⟨G, hG⟩, rfl⟩; exact ⟨G, hG, hι_eq G hG⟩
  -- Strong continuity of S via weak right-continuity at 0 on A_sub from (K3)
  have hL2_shift_tendsto : ∀ f : (ℝ × ℝ × ℝ) → ℝ, IsTest f →
      Filter.Tendsto
        (fun t : ℝ => ∫ ω, (ω (fun x => f (trans3 (0, 0, t) x)) - ω f) ^ 2 ∂P)
        (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
    intro f hf
    rcases hK3 with ⟨C_K3, hCK3_nn, hK3_bound⟩
    rcases isTest3_support_bound hf with ⟨B0, hB0_ge, hB0_supp⟩
    let B : ℕ := B0 + 1
    have hB_ge : 1 ≤ B := by omega
    have hunif : UniformContinuous f := hf.2.uniformContinuous_of_continuous hf.1.continuous
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let Cfac : ℝ := C_K3 * (27 * (B : ℝ) ^ 3 + (27 * (B : ℝ) ^ 3) ^ 2) + 1
    have hCfac_pos : 0 < Cfac := by positivity
    let η : ℝ := Real.sqrt (ε / Cfac)
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos hε hCfac_pos)
    rcases Metric.uniformContinuous_iff.mp hunif η hη_pos with ⟨δ0, hδ0_pos, hδ0⟩
    refine ⟨min δ0 1, lt_min hδ0_pos zero_lt_one, fun t ht_ici ht_dist => ?_⟩
    have ht0 : 0 ≤ t := ht_ici
    have ht_lt_δ : t < δ0 := by
      have : |t| < min δ0 1 := by simpa [Real.dist_eq] using ht_dist
      rw [abs_of_nonneg ht0] at this
      exact lt_of_lt_of_le this (min_le_left _ _)
    have ht_lt_1 : t < 1 := by
      have : |t| < min δ0 1 := by simpa [Real.dist_eq] using ht_dist
      rw [abs_of_nonneg ht0] at this
      exact lt_of_lt_of_le this (min_le_right _ _)
    let f_t : (ℝ × ℝ × ℝ) → ℝ := fun x => f (trans3 (0, 0, t) x)
    let diff_t : (ℝ × ℝ × ℝ) → ℝ := fun x => f_t x - f x
    have hft_test : IsTest f_t := isTest3_trans3 (0, 0, t) hf
    have hdiff_test : IsTest diff_t := isTest3_sub hft_test hf
    have hdiff_supp : ∀ y, diff_t y ≠ 0 →
        |y.1| ≤ (B : ℝ) ∧ |y.2.1| ≤ (B : ℝ) ∧ |y.2.2| ≤ (B : ℝ) := by
      intro y hy
      by_cases h1 : f y ≠ 0
      · rcases hB0_supp y h1 with ⟨a, b, c⟩
        have hB0B : (B0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show B0 ≤ B by omega)
        exact ⟨a.trans hB0B, b.trans hB0B, c.trans hB0B⟩
      · push Not at h1
        have h2 : f (trans3 (0, 0, t) y) ≠ 0 := by
          intro hz; apply hy; simp [diff_t, f_t, h1, hz]
        rcases hB0_supp (trans3 (0, 0, t) y) h2 with ⟨a, b, c⟩
        dsimp only [trans3] at a b c
        simp only [sub_zero] at a b
        have hB_cast : (B : ℝ) = (B0 : ℝ) + 1 := by exact_mod_cast rfl
        refine ⟨by linarith, by linarith, ?_⟩
        rw [abs_le] at c ⊢
        constructor <;> linarith
    have hdiff_sup : ∀ y, |diff_t y| ≤ η := by
      intro y
      have hdist_pt : dist (trans3 (0, 0, t) y) y < δ0 := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa [trans3] using hδ0_pos, ?_⟩
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa [trans3] using hδ0_pos, ?_⟩
        simpa [trans3, Real.dist_eq, abs_of_nonneg ht0] using ht_lt_δ
      exact le_of_lt (by simpa [diff_t, f_t, Real.dist_eq] using hδ0 hdist_pt)
    -- Bound E_P[(ω f_t - ω f)²] via Step 1 + hXk_sub_L2 + (K3) + box_mesh_bounds
    let fs2 : Fin 2 → (ℝ × ℝ × ℝ) → ℝ := ![f_t, f]
    have hfs2 : ∀ l, IsTest (fs2 l) := fun l => by fin_cases l <;> assumption
    have hStep1_sq := (hStep1 fs2 hfs2).2 (fun v => (v 0 - v 1) ^ 2) 4 2
      (((continuous_apply 0).sub (continuous_apply 1)).pow 2) (by norm_num) (by norm_num)
      (fun v => by
        rw [abs_of_nonneg (sq_nonneg _), Fin.sum_univ_two]
        have h1 : |v 0 - v 1| ≤ |v 0| + |v 1| := abs_sub _ _
        have h2 : |v 0| + |v 1| ≤ Real.exp (|v 0| + |v 1|) :=
          le_trans (by linarith) (Real.add_one_le_exp _)
        have h3 : (v 0 - v 1) ^ 2 ≤ Real.exp (2 * (|v 0| + |v 1|)) := by
          rw [← sq_abs, show (2 : ℝ) * (|v 0| + |v 1|) = (|v 0| + |v 1|) + (|v 0| + |v 1|) by ring,
            Real.exp_add, ← sq]
          exact sq_le_sq' (by linarith [abs_nonneg (v 0 - v 1), Real.exp_pos (|v 0| + |v 1|)])
            (h1.trans h2)
        linarith [Real.exp_pos (2 * (|v 0| + |v 1|))])
    have hbound_k : ∀ k, ∫ ω, (X_k k f_t ω - X_k k f ω) ^ 2 ∂(P_k k) ≤
        C_K3 * (27 * (B : ℝ) ^ 3 + (27 * (B : ℝ) ^ 3) ^ 2) * η ^ 2 := by
      intro k
      have hae_zero : (fun ω => (X_k k f_t ω - X_k k f ω - X_k k diff_t ω) ^ 2) =ᵐ[P_k k] 0 := by
        have hint0 : MeasureTheory.Integrable
            (fun ω => (X_k k f_t ω - X_k k f ω - X_k k diff_t ω) ^ 2) (P_k k) := by
          let fs3 : Fin 3 → (ℝ × ℝ × ℝ) → ℝ := ![f_t, f, diff_t]
          have hfs3 : ∀ l, IsTest (fs3 l) := fun l => by
            fin_cases l
            · exact hft_test
            · exact hf
            · exact hdiff_test
          exact ((hStep1 fs3 hfs3).2 (fun v => (v 0 - v 1 - v 2) ^ 2) 4 2
            ((((continuous_apply 0).sub (continuous_apply 1)).sub (continuous_apply 2)).pow 2)
            (by norm_num) (by norm_num) (fun v => by
              rw [abs_of_nonneg (sq_nonneg _), Fin.sum_univ_three]
              have h1 : |v 0 - v 1 - v 2| ≤ |v 0| + |v 1| + |v 2| := by
                linarith [abs_sub (v 0 - v 1) (v 2), abs_sub (v 0) (v 1)]
              have h2 : |v 0| + |v 1| + |v 2| ≤ Real.exp (|v 0| + |v 1| + |v 2|) :=
                le_trans (by linarith) (Real.add_one_le_exp _)
              have h3 : (v 0 - v 1 - v 2) ^ 2 ≤ Real.exp (2 * (|v 0| + |v 1| + |v 2|)) := by
                rw [← sq_abs, show (2 : ℝ) * (|v 0| + |v 1| + |v 2|) =
                    (|v 0| + |v 1| + |v 2|) + (|v 0| + |v 1| + |v 2|) by ring,
                  Real.exp_add, ← sq]
                exact sq_le_sq' (by linarith [abs_nonneg (v 0 - v 1 - v 2), Real.exp_pos (|v 0| + |v 1| + |v 2|)]) (h1.trans h2)
              linarith [Real.exp_pos (2 * (|v 0| + |v 1| + |v 2|))])).1 k
        exact (MeasureTheory.integral_eq_zero_iff_of_nonneg
          (fun _ => sq_nonneg _) hint0).mp (hXk_sub_L2 k f_t f hft_test hf)
      have hae_eq : (fun ω => (X_k k f_t ω - X_k k f ω) ^ 2) =ᵐ[P_k k]
          fun ω => (X_k k diff_t ω) ^ 2 := by
        filter_upwards [hae_zero] with ω hω
        have hsub : X_k k f_t ω - X_k k f ω - X_k k diff_t ω = 0 := sq_eq_zero_iff.mp hω
        have : X_k k f_t ω - X_k k f ω = X_k k diff_t ω := sub_eq_zero.mp hsub
        rw [this]
      rw [MeasureTheory.integral_congr_ae hae_eq]
      have hmb := box_mesh_bounds (hR k) hB_ge diff_t η (le_of_lt hη_pos) hdiff_sup
      have hk3 := hK3_bound k B diff_t hdiff_test hdiff_supp
      have hsq_mb : ((((R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ box (B * R k),
          |diff_t ((i.1 : ℝ) / (R k : ℝ), (i.2.1 : ℝ) / (R k : ℝ), (i.2.2 : ℝ) / (R k : ℝ))|) ^ 2) ≤
          (27 * (B : ℝ) ^ 3 * η) ^ 2 := by
        refine sq_le_sq' ?_ hmb.2
        have hnn : 0 ≤ (((R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ box (B * R k),
            |diff_t ((i.1 : ℝ) / (R k : ℝ), (i.2.1 : ℝ) / (R k : ℝ), (i.2.2 : ℝ) / (R k : ℝ))|) :=
          mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) 3))
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        have h27 : 0 ≤ 27 * (B : ℝ) ^ 3 * η := by positivity
        linarith
      calc ∫ ω, (X_k k diff_t ω) ^ 2 ∂(P_k k)
          ≤ C_K3 * (27 * (B : ℝ) ^ 3 * η ^ 2 + (27 * (B : ℝ) ^ 3 * η) ^ 2) :=
            hk3.trans (mul_le_mul_of_nonneg_left (add_le_add hmb.1 hsq_mb) hCK3_nn)
        _ = C_K3 * (27 * (B : ℝ) ^ 3 + (27 * (B : ℝ) ^ 3) ^ 2) * η ^ 2 := by ring
    have hP_le : ∫ ω, (ω f_t - ω f) ^ 2 ∂P ≤
        C_K3 * (27 * (B : ℝ) ^ 3 + (27 * (B : ℝ) ^ 3) ^ 2) * η ^ 2 :=
      le_of_tendsto hStep1_sq.2.2 (Filter.Eventually.of_forall hbound_k)
    have hP_nn : 0 ≤ ∫ ω, (ω f_t - ω f) ^ 2 ∂P :=
      MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hP_nn]
    have hη_sq : η ^ 2 = ε / Cfac := Real.sq_sqrt (le_of_lt (div_pos hε hCfac_pos))
    calc ∫ ω, (ω f_t - ω f) ^ 2 ∂P
        ≤ C_K3 * (27 * (B : ℝ) ^ 3 + (27 * (B : ℝ) ^ 3) ^ 2) * (ε / Cfac) := by
          rw [← hη_sq]; exact hP_le
      _ < Cfac * (ε / Cfac) := by
          have : C_K3 * (27 * (B : ℝ) ^ 3 + (27 * (B : ℝ) ^ 3) ^ 2) < Cfac := by
            dsimp only [Cfac]; linarith
          exact mul_lt_mul_of_pos_right this (div_pos hε hCfac_pos)
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hCfac_pos)
  have hS_strong_cont : ∀ u : H_OS, ContinuousOn (fun t : ℝ => S t u) (Set.Ici 0) := by
    refine hS_cont Set.univ (by rw [Set.image_univ]; exact hι_dense.closure_eq) ?_
    intro G _
    rcases G.2 with ⟨d, f, F, K, hf, hK, hLip, hGeq⟩
    -- Weak right-continuity at 0: |B_R G (T_R t G) - B_R G G| ≤ √(B_R G G) * √(E‖T_R t G - G‖²) → 0
    have hnorm_diff : Filter.Tendsto
        (fun t : ℝ => ∫ ω, ‖(T_R t G).1 ω - G.1 ω‖ ^ 2 ∂P)
        (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
      let bound : ℝ → ℝ := fun t =>
        (d : ℝ) * ∑ l : Fin d, (K l) ^ 2 *
          ∫ ω, (ω (fun x => f l (trans3 (0, 0, t) x)) - ω (f l)) ^ 2 ∂P
      have hbound_lim : Filter.Tendsto bound (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
        have hsum : Filter.Tendsto (fun t => ∑ l : Fin d, (K l) ^ 2 *
            ∫ ω, (ω (fun x => f l (trans3 (0, 0, t) x)) - ω (f l)) ^ 2 ∂P)
            (nhdsWithin 0 (Set.Ici 0)) (nhds (∑ _l : Fin d, (0 : ℝ))) :=
          tendsto_finsetSum Finset.univ fun l _ => by
            simpa [mul_zero] using (hL2_shift_tendsto (f l) (hf l).1).const_mul ((K l) ^ 2)
        simpa [bound] using hsum.const_mul (d : ℝ)
      refine squeeze_zero_norm' ?_ hbound_lim
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hnn : 0 ≤ ∫ ω, ‖(T_R t G).1 ω - G.1 ω‖ ^ 2 ∂P :=
        MeasureTheory.integral_nonneg fun _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hpt : ∀ ω, ‖(T_R t G).1 ω - G.1 ω‖ ^ 2 ≤
          (d : ℝ) * ∑ l : Fin d, (K l) ^ 2 *
            (ω (fun x => f l (trans3 (0, 0, t) x)) - ω (f l)) ^ 2 := by
        intro ω
        have h1 : ‖(T_R t G).1 ω - G.1 ω‖ ≤
            ∑ l : Fin d, K l * |ω (fun x => f l (trans3 (0, 0, t) x)) - ω (f l)| := by
          dsimp only [T_R]
          rw [max_eq_left ht, hGeq (τ t ω), hGeq ω]
          exact hLip _ _
        have h2 : (∑ l : Fin d, K l * |ω (fun x => f l (trans3 (0, 0, t) x)) - ω (f l)|) ^ 2 ≤
            (d : ℝ) * ∑ l : Fin d, (K l * |ω (fun x => f l (trans3 (0, 0, t) x)) - ω (f l)|) ^ 2 := by
          let a : Fin d → ℝ := fun l => K l * |ω (fun x => f l (trans3 (0, 0, t) x)) - ω (f l)|
          have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (a i - a j) ^ 2 :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hexp : (∑ i : Fin d, ∑ j : Fin d, (a i - a j) ^ 2) =
              2 * ((d : ℝ) * ∑ i : Fin d, (a i) ^ 2 - (∑ i : Fin d, a i) ^ 2) := by
            have h1 : ∀ i j : Fin d, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * (a i * a j) + (a j) ^ 2 :=
              fun _ _ => by ring
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
          linarith
        have h3 : (∑ l : Fin d, (K l * |ω (fun x => f l (trans3 (0, 0, t) x)) - ω (f l)|) ^ 2) =
            ∑ l : Fin d, (K l) ^ 2 * (ω (fun x => f l (trans3 (0, 0, t) x)) - ω (f l)) ^ 2 :=
          Finset.sum_congr rfl fun l _ => by rw [mul_pow, sq_abs]
        rw [h3] at h2
        have hsum_nn : 0 ≤ ∑ l : Fin d, K l * |ω (fun x => f l (trans3 (0, 0, t) x)) - ω (f l)| :=
          Finset.sum_nonneg fun l _ => mul_nonneg (hK l) (abs_nonneg _)
        exact (sq_le_sq' (by linarith [norm_nonneg ((T_R t G).1 ω - G.1 ω), hsum_nn]) h1).trans h2
      have hintL : MeasureTheory.Integrable (fun ω => ‖(T_R t G).1 ω - G.1 ω‖ ^ 2) P :=
        (MeasureTheory.memLp_two_iff_integrable_sq_norm
          (((h𝒜_L2 (T_R t G).1 (T_R t G).2).sub (h𝒜_L2 G.1 G.2)).aestronglyMeasurable)).mp
          ((h𝒜_L2 (T_R t G).1 (T_R t G).2).sub (h𝒜_L2 G.1 G.2))
      have hint_term : ∀ l : Fin d, MeasureTheory.Integrable
          (fun ω => (K l) ^ 2 * (ω (fun x => f l (trans3 (0, 0, t) x)) - ω (f l)) ^ 2) P := by
        intro l
        have hm : MeasureTheory.MemLp (fun ω => ω (fun x => f l (trans3 (0, 0, t) x)) - ω (f l)) 2 P :=
          (hL2_P_test (fun x => f l (trans3 (0, 0, t) x)) (isTest3_trans3 (0, 0, t) (hf l).1)).sub
            (hL2_P_test (f l) (hf l).1)
        have hsq := (MeasureTheory.memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
        simpa [Real.norm_eq_abs, sq_abs] using hsq.const_mul ((K l) ^ 2)
      have hintR : MeasureTheory.Integrable (fun ω => (d : ℝ) * ∑ l : Fin d, (K l) ^ 2 *
          (ω (fun x => f l (trans3 (0, 0, t) x)) - ω (f l)) ^ 2) P :=
        (MeasureTheory.integrable_finsetSum Finset.univ fun l _ => hint_term l).const_mul (d : ℝ)
      calc ∫ ω, ‖(T_R t G).1 ω - G.1 ω‖ ^ 2 ∂P
          ≤ ∫ ω, (d : ℝ) * ∑ l : Fin d, (K l) ^ 2 *
              (ω (fun x => f l (trans3 (0, 0, t) x)) - ω (f l)) ^ 2 ∂P :=
            MeasureTheory.integral_mono hintL hintR hpt
        _ = bound t := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ (fun l _ => hint_term l)]
            congr 1
            refine Finset.sum_congr rfl fun l _ => MeasureTheory.integral_const_mul _ _
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsqrt_lim : Filter.Tendsto
        (fun t => Real.sqrt (B_R G G) * Real.sqrt (∫ ω, ‖(T_R t G).1 ω - G.1 ω‖ ^ 2 ∂P))
        (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hnorm_diff).const_mul (Real.sqrt (B_R G G))
    filter_upwards [Metric.tendsto_nhds.mp hsqrt_lim ε hε] with t ht
    have hcs : |B_R G (T_R t G) - B_R G G| ≤
        Real.sqrt (B_R G G) * Real.sqrt (∫ ω, ‖(T_R t G).1 ω - G.1 ω‖ ^ 2 ∂P) := by
      have hsub : B_R G (T_R t G) - B_R G G = B_R G (T_R t G - G) := by
        have := hB_add_left (T_R t G - G) G G
        rw [sub_add_cancel, hB_symm _ G, hB_symm _ G] at this
        linarith
      rw [hsub, ← hι_inner G (T_R t G - G)]
      have h1 : |@inner ℝ H_OS _ (ι_sub G) (ι_sub (T_R t G - G))| ≤
          ‖ι_sub G‖ * ‖ι_sub (T_R t G - G)‖ := abs_real_inner_le_norm _ _
      have h2 : ‖ι_sub G‖ = Real.sqrt (B_R G G) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hι_inner]
      have h3 : ‖ι_sub (T_R t G - G)‖ ≤ Real.sqrt (∫ ω, ‖(T_R t G).1 ω - G.1 ω‖ ^ 2 ∂P) := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hι_inner]
        exact Real.sqrt_le_sqrt (by
          simpa [B_R, hτ_zero] using (h2b.2.2.1 (T_R t G - G).1 (T_R t G - G).2 0 le_rfl).2)
      exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
    have hnn : 0 ≤ Real.sqrt (B_R G G) * Real.sqrt (∫ ω, ‖(T_R t G).1 ω - G.1 ω‖ ^ 2 ∂P) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.dist_eq] at ht ⊢
    rw [sub_zero, abs_of_nonneg hnn] at ht
    exact lt_of_le_of_lt hcs ht
  -- Density of bounded Lipschitz cylinders via radial cut in ℂ
  have hbounded_dense : closure (ι '' {G ∈ 𝒜_cyl | ∃ M : ℝ, ∀ ω, ‖G ω‖ ≤ M}) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro u
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hu_mem : u ∈ closure (ι '' 𝒜_cyl) := by
      rw [hι_image, hι_dense.closure_eq]; exact Set.mem_univ u
    rcases Metric.mem_closure_iff.mp hu_mem (ε / 2) (half_pos hε) with ⟨v, ⟨G, hG, rfl⟩, huv⟩
    rcases hG with ⟨d, f, F, K, hf, hK, hLip, hGeq⟩
    let cutN : ℕ → ℂ → ℂ := fun N z => if ‖z‖ ≤ (N : ℝ) then z else ((N : ℝ) / ‖z‖ : ℝ) • z
    let GN : ℕ → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℂ) := fun N ω => cutN N (G ω)
    have hGN_mem : ∀ N, GN N ∈ {H ∈ 𝒜_cyl | ∃ M : ℝ, ∀ ω, ‖H ω‖ ≤ M} := by
      intro N
      refine ⟨⟨d, f, fun x => cutN N (F x), K, hf, hK, fun x y =>
        (radialCutC_lipschitz N (F x) (F y)).trans (hLip x y),
        fun ω => by dsimp only [GN]; rw [hGeq ω]⟩, (N : ℝ), fun ω => ?_⟩
      dsimp only [GN, cutN]
      split_ifs with h
      · exact h
      · have hpos : 0 < ‖G ω‖ := lt_of_le_of_lt (Nat.cast_nonneg N) (not_le.mp h)
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg N) (le_of_lt hpos)),
          div_mul_cancel₀ _ (ne_of_gt hpos)]
    have hGN_lim : Filter.Tendsto (fun N => ∫ ω, ‖GN N ω - G ω‖ ^ 2 ∂P) Filter.atTop (nhds 0) := by
      have hdom : MeasureTheory.Integrable (fun ω => ‖G ω‖ ^ 2) P :=
        (MeasureTheory.memLp_two_iff_integrable_sq_norm
          (h𝒜_L2 G ⟨d, f, F, K, hf, hK, hLip, hGeq⟩).aestronglyMeasurable).mp
          (h𝒜_L2 G ⟨d, f, F, K, hf, hK, hLip, hGeq⟩)
      have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence
        (f := fun _ => (0 : ℝ)) (fun ω => ‖G ω‖ ^ 2)
        (fun N => (((h𝒜_L2 (GN N) (hGN_mem N).1).sub
          (h𝒜_L2 G ⟨d, f, F, K, hf, hK, hLip, hGeq⟩)).aestronglyMeasurable.norm.pow 2))
        hdom
        (fun N => Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          change ‖(if ‖G ω‖ ≤ (N : ℝ) then G ω else ((N : ℝ) / ‖G ω‖ : ℝ) • G ω) - G ω‖ ^ 2 ≤ ‖G ω‖ ^ 2
          split_ifs with h
          · simp
          · have hpos : 0 < ‖G ω‖ := lt_of_le_of_lt (Nat.cast_nonneg N) (not_le.mp h)
            have hle1 : (N : ℝ) / ‖G ω‖ ≤ 1 := (div_le_one hpos).mpr (le_of_lt (not_le.mp h))
            have hsub : ((N : ℝ) / ‖G ω‖ : ℝ) • G ω - G ω =
                (((N : ℝ) / ‖G ω‖ - 1 : ℝ)) • G ω := by rw [sub_smul, one_smul]
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
            have hfac : 1 - (N : ℝ) / ‖G ω‖ ≤ 1 := by
              linarith [div_nonneg (Nat.cast_nonneg N) (le_of_lt hpos)]
            have hmul : (1 - (N : ℝ) / ‖G ω‖) * ‖G ω‖ ≤ 1 * ‖G ω‖ :=
              mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
            have hnn_term : 0 ≤ (1 - (N : ℝ) / ‖G ω‖) * ‖G ω‖ :=
              mul_nonneg (by linarith) (norm_nonneg (G ω))
            exact sq_le_sq' (by linarith [norm_nonneg (G ω), hnn_term]) (by linarith))
        (Filter.Eventually.of_forall fun ω => by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖G ω‖)] with N hN
          have hle : ‖G ω‖ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
          simp [GN, cutN, hle])
      simpa using hlim
    rcases (Metric.tendsto_atTop.mp hGN_lim ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε))) with ⟨N, hN⟩
    have hdistN := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)] at hdistN
    refine ⟨ι (GN N), ⟨GN N, hGN_mem N, rfl⟩, ?_⟩
    have hdiff_norm : dist (ι G) (ι (GN N)) < ε / 2 := by
      have hG_mem : G ∈ 𝒜_cyl := ⟨d, f, F, K, hf, hK, hLip, hGeq⟩
      rw [dist_comm, dist_eq_norm, hι_eq (GN N) (hGN_mem N).1, hι_eq G hG_mem,
        ← map_sub]
      have hsq : ‖ι_sub (⟨GN N, (hGN_mem N).1⟩ - ⟨G, hG_mem⟩)‖ ^ 2 ≤
          ∫ ω, ‖GN N ω - G ω‖ ^ 2 ∂P := by
        rw [← real_inner_self_eq_norm_sq, hι_inner]
        simpa [B_R, hτ_zero] using (h2b.2.2.1 (fun ω => GN N ω - G ω)
          (A_sub.sub_mem (hGN_mem N).1 hG_mem) 0 le_rfl).2
      have hlt : ‖ι_sub (⟨GN N, (hGN_mem N).1⟩ - ⟨G, hG_mem⟩)‖ ^ 2 < (ε / 2) ^ 2 :=
        lt_of_le_of_lt hsq hdistN
      nlinarith [norm_nonneg (ι_sub (⟨GN N, (hGN_mem N).1⟩ - ⟨G, hG_mem⟩)), half_pos hε]
    exact lt_of_le_of_lt (dist_triangle u (ι G) (ι (GN N))) (by linarith)
  -- Step 4: Cylinder domination via Step 2a + (K1) + (K2) + Step 2c(a)
  have hdom_cyl : ∀ G (hG : G ∈ 𝒜_cyl), ∃ w : (ℝ × ℝ × ℝ) → ℝ, ∃ hw_pos : IsPosTest w,
      (∀ x, 0 ≤ w x) ∧
      ∀ t : ℝ, 0 ≤ t →
        B_R ⟨fun ω => G ω - ∫ ω', G ω' ∂P, (h2b.2.2.2.1 G hG).1⟩
          (T_R t ⟨fun ω => G ω - ∫ ω', G ω' ∂P, (h2b.2.2.2.1 G hG).1⟩) ≤
        2 * B_R ⟨linCentered w, hlin_mem w hw_pos⟩ (T_R t ⟨linCentered w, hlin_mem w hw_pos⟩) := by
    intro G hG
    rcases hG with ⟨d, f, F, K, hf, hK, hLip, hGeq⟩
    have hG_mem : G ∈ 𝒜_cyl := ⟨d, f, F, K, hf, hK, hLip, hGeq⟩
    rcases exists_posTest3_majorant f K hf hK with ⟨w, hw_pos, hw_nn, hw_maj⟩
    refine ⟨w, hw_pos, hw_nn, ?_⟩
    -- Prove |covR (part (G ∘ ϑ)) (part (G ∘ τ s))| ≤ covR (w ∘ ϑ) (w ∘ τ s) for ALL s ≥ 0
    have hcov_part : ∀ (s : ℝ), 0 ≤ s → ∀ (part : ℂ → ℝ), (∀ z w : ℂ, |part z - part w| ≤ ‖z - w‖) →
        let covR : ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ) → ((((ℝ × ℝ × ℝ) → ℝ) → ℝ) → ℝ) → ℝ :=
          fun a b => (∫ ω, a ω * b ω ∂P) - (∫ ω, a ω ∂P) * (∫ ω, b ω ∂P)
        |covR (fun ω => part (G (ϑ ω))) (fun ω => part (G (τ s ω)))| ≤
          covR (fun ω => ω (fun x => w (refl3 x))) (fun ω => ω (fun x => w (trans3 (0, 0, s) x))) := by
      intro s hs part hpart_lip covR
      have hpart_cont : Continuous part := by
        rw [Metric.continuous_iff]
        intro z ε hε
        exact ⟨ε, hε, fun z' hz' => lt_of_le_of_lt (hpart_lip z' z) (by rwa [← dist_eq_norm])⟩
      rcases hLip_cont_exp F K hK hLip with ⟨hFcont, C, hC, hFexp⟩
      have hpart_norm : ∀ z : ℂ, |part z| ≤ |part 0| + ‖z‖ := fun z => by
        have h1 : |part z - part 0| ≤ ‖z‖ := by simpa using hpart_lip z 0
        have h2 : |part z| - |part 0| ≤ |part z - part 0| := abs_sub_abs_le_abs_sub _ _
        linarith
      let g_refl : Fin d → (ℝ × ℝ × ℝ) → ℝ := fun l x => f l (refl3 x)
      let g_sh : Fin d → (ℝ × ℝ × ℝ) → ℝ := fun l x => f l (trans3 (0, 0, s) x)
      let w_refl : (ℝ × ℝ × ℝ) → ℝ := fun x => w (refl3 x)
      let w_sh : (ℝ × ℝ × ℝ) → ℝ := fun x => w (trans3 (0, 0, s) x)
      have h2a_kn : ∀ k n,
          |(M_cube k n).cov
            (fun σ => part (F (fun l => X_cube k n (g_refl l) σ)))
            (fun σ => part (F (fun l => X_cube k n (g_sh l) σ)))| ≤
          (M_cube k n).cov (X_cube k n w_refl) (X_cube k n w_sh) := by
        intro k n
        have h2a := finite_ising_lipschitz_cylinder_cov_le_linear_majorant_proof (M_cube k n)
        let cA : Fin d → CubeV n → ℝ := fun l u => (S_norm k)⁻¹ * g_refl l (scaledCoord k n u)
        let cB : Fin d → CubeV n → ℝ := fun l u => (S_norm k)⁻¹ * g_sh l (scaledCoord k n u)
        let a_u : CubeV n → ℝ := fun u => ∑ l : Fin d, K l * |cA l u|
        let b_u : CubeV n → ℝ := fun u => ∑ l : Fin d, K l * |cB l u|
        let wa_u : CubeV n → ℝ := fun u => (S_norm k)⁻¹ * w_refl (scaledCoord k n u)
        let wb_u : CubeV n → ℝ := fun u => (S_norm k)⁻¹ * w_sh (scaledCoord k n u)
        have hSinv_nn : 0 ≤ (S_norm k)⁻¹ := inv_nonneg.mpr (le_of_lt (hS_pos k))
        have hoscA : ∀ (u : CubeV n) (σ : SpinConfig (CubeV n)),
            |part (F (fun l => X_cube k n (g_refl l) (Function.update σ u true))) -
             part (F (fun l => X_cube k n (g_refl l) (Function.update σ u false)))| ≤ 2 * a_u u := by
          intro u σ
          refine (hpart_lip _ _).trans ((hLip _ _).trans ?_)
          have hdiff : ∀ l, |X_cube k n (g_refl l) (Function.update σ u true) -
              X_cube k n (g_refl l) (Function.update σ u false)| = 2 * |cA l u| := by
            intro l
            dsimp only [X_cube, cA]
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            have hsingle : (∑ v : CubeV n,
                (g_refl l (scaledCoord k n v) * spinVal (Function.update σ u true v) -
                 g_refl l (scaledCoord k n v) * spinVal (Function.update σ u false v))) =
                2 * g_refl l (scaledCoord k n u) := by
              rw [Finset.sum_eq_single u]
              · simp [spinVal]; ring
              · intro v _ hvu; simp [Function.update_of_ne hvu]
              · intro hu; exact absurd (Finset.mem_univ u) hu
            rw [hsingle, abs_mul, abs_mul, abs_mul, abs_of_nonneg hSinv_nn,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            ring
          simp_rw [hdiff]
          dsimp only [a_u]
          rw [Finset.mul_sum]
          refine le_of_eq (Finset.sum_congr rfl fun l _ => by ring)
        have hoscB : ∀ (u : CubeV n) (σ : SpinConfig (CubeV n)),
            |part (F (fun l => X_cube k n (g_sh l) (Function.update σ u true))) -
             part (F (fun l => X_cube k n (g_sh l) (Function.update σ u false)))| ≤ 2 * b_u u := by
          intro u σ
          refine (hpart_lip _ _).trans ((hLip _ _).trans ?_)
          have hdiff : ∀ l, |X_cube k n (g_sh l) (Function.update σ u true) -
              X_cube k n (g_sh l) (Function.update σ u false)| = 2 * |cB l u| := by
            intro l
            dsimp only [X_cube, cB]
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            have hsingle : (∑ v : CubeV n,
                (g_sh l (scaledCoord k n v) * spinVal (Function.update σ u true v) -
                 g_sh l (scaledCoord k n v) * spinVal (Function.update σ u false v))) =
                2 * g_sh l (scaledCoord k n u) := by
              rw [Finset.sum_eq_single u]
              · simp [spinVal]; ring
              · intro v _ hvu; simp [Function.update_of_ne hvu]
              · intro hu; exact absurd (Finset.mem_univ u) hu
            rw [hsingle, abs_mul, abs_mul, abs_mul, abs_of_nonneg hSinv_nn,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            ring
          simp_rw [hdiff]
          dsimp only [b_u]
          rw [Finset.mul_sum]
          refine le_of_eq (Finset.sum_congr rfl fun l _ => by ring)
        have h3 := h2a.2.2
          (fun σ => part (F (fun l => X_cube k n (g_refl l) σ)))
          (fun σ => part (F (fun l => X_cube k n (g_sh l) σ)))
          a_u b_u wa_u wb_u
          (fun u => Finset.sum_nonneg fun l _ => mul_nonneg (hK l) (abs_nonneg _))
          (fun u => Finset.sum_nonneg fun l _ => mul_nonneg (hK l) (abs_nonneg _))
          (fun u => by
            dsimp only [a_u, wa_u, cA, g_refl, w_refl]
            calc ∑ l : Fin d, K l * |(S_norm k)⁻¹ * f l (refl3 (scaledCoord k n u))|
                = (S_norm k)⁻¹ * ∑ l : Fin d, K l * |f l (refl3 (scaledCoord k n u))| := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun l _ => by
                    rw [abs_mul, abs_of_nonneg hSinv_nn]; ring
              _ ≤ (S_norm k)⁻¹ * w (refl3 (scaledCoord k n u)) :=
                  mul_le_mul_of_nonneg_left (hw_maj _) hSinv_nn)
          (fun u => by
            dsimp only [b_u, wb_u, cB, g_sh, w_sh]
            calc ∑ l : Fin d, K l * |(S_norm k)⁻¹ * f l (trans3 (0, 0, s) (scaledCoord k n u))|
                = (S_norm k)⁻¹ * ∑ l : Fin d, K l * |f l (trans3 (0, 0, s) (scaledCoord k n u))| := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun l _ => by
                    rw [abs_mul, abs_of_nonneg hSinv_nn]; ring
              _ ≤ (S_norm k)⁻¹ * w (trans3 (0, 0, s) (scaledCoord k n u)) :=
                  mul_le_mul_of_nonneg_left (hw_maj _) hSinv_nn)
          hoscA hoscB
        have hwa_eq : (fun σ => ∑ u : CubeV n, wa_u u * spinVal (σ u)) = X_cube k n w_refl := by
          funext σ; dsimp only [wa_u, X_cube]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        have hwb_eq : (fun σ => ∑ u : CubeV n, wb_u u * spinVal (σ u)) = X_cube k n w_sh := by
          funext σ; dsimp only [wb_u, X_cube]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        rwa [hwa_eq, hwb_eq] at h3
      let g_all : Fin (d + d) → (ℝ × ℝ × ℝ) → ℝ :=
        fun l => if h : l.1 < d then g_refl ⟨l.1, h⟩ else g_sh ⟨l.1 - d, by omega⟩
      have hg_all_left : ∀ i : Fin d, g_all (Fin.castAdd d i) = g_refl i := fun i => by
        simp [g_all, i.2]
      have hg_all_right : ∀ j : Fin d, g_all (Fin.natAdd d j) = g_sh j := fun j => by
        simp [g_all]
      have hg_all : ∀ l, IsTest (g_all l) := fun l => by
        dsimp only [g_all]
        split_ifs with h
        · exact isTest3_refl3 (hf ⟨l.1, h⟩).1
        · exact isTest3_trans3 (0, 0, s) (hf ⟨l.1 - d, by omega⟩).1
      let p1 : (Fin (d + d) → ℝ) → ℝ := fun v => part (F (fun l => v (Fin.castAdd d l)))
      let p2 : (Fin (d + d) → ℝ) → ℝ := fun v => part (F (fun l => v (Fin.natAdd d l)))
      have hp1_cont : Continuous p1 := hpart_cont.comp (hFcont.comp (continuous_pi fun _ => continuous_apply _))
      have hp2_cont : Continuous p2 := hpart_cont.comp (hFcont.comp (continuous_pi fun _ => continuous_apply _))
      have hPk_le : ∀ k,
          |(∫ ω, p1 (fun l => X_k k (g_all l) ω) * p2 (fun l => X_k k (g_all l) ω) ∂(P_k k)) -
           (∫ ω, p1 (fun l => X_k k (g_all l) ω) ∂(P_k k)) *
           (∫ ω, p2 (fun l => X_k k (g_all l) ω) ∂(P_k k))| ≤ covPk k w_refl w_sh := by
        intro k
        have hl1 := hK1_lim_R k g_all hg_all (fun v => p1 v * p2 v) (hp1_cont.mul hp2_cont)
        have hl2 := hK1_lim_R k g_all hg_all p1 hp1_cont
        have hl3 := hK1_lim_R k g_all hg_all p2 hp2_cont
        have hLHS := ((hl1.sub (hl2.mul hl3)).abs)
        let ws : Fin 2 → (ℝ × ℝ × ℝ) → ℝ := ![w_refl, w_sh]
        have hws : ∀ l, IsTest (ws l) := fun l => by
          fin_cases l
          · exact isTest3_refl3 hw_pos.1
          · exact isTest3_trans3 (0, 0, s) hw_pos.1
        have hr1 := hK1_lim_R k ws hws (fun v => v 0 * v 1)
          ((continuous_apply 0).mul (continuous_apply 1))
        have hr2 := hK1_lim_R k ws hws (fun v => v 0) (continuous_apply 0)
        have hr3 := hK1_lim_R k ws hws (fun v => v 1) (continuous_apply 1)
        have hRHS := hr1.sub (hr2.mul hr3)
        refine le_of_tendsto_of_tendsto hLHS hRHS (Filter.Eventually.of_forall fun n => ?_)
        have hbn := h2a_kn k n
        have hL_eq : |(M_cube k n).expect (fun σ => p1 (fun l => X_cube k n (g_all l) σ) *
              p2 (fun l => X_cube k n (g_all l) σ)) -
            (M_cube k n).expect (fun σ => p1 (fun l => X_cube k n (g_all l) σ)) *
            (M_cube k n).expect (fun σ => p2 (fun l => X_cube k n (g_all l) σ))| =
            |(M_cube k n).cov
              (fun σ => part (F (fun l => X_cube k n (g_refl l) σ)))
              (fun σ => part (F (fun l => X_cube k n (g_sh l) σ)))| := by
          unfold FiniteIsingModel.cov
          congr 1; congr 1
          · congr 1; funext σ; dsimp only [p1, p2]; simp_rw [hg_all_left, hg_all_right]
          · congr 1
            · congr 1; funext σ; dsimp only [p1]; simp_rw [hg_all_left]
            · congr 1; funext σ; dsimp only [p2]; simp_rw [hg_all_right]
        dsimp only [Function.comp_apply]
        rw [hL_eq]
        exact hbn
      let C1 : ℝ := |part 0| + C
      have hC1_nn : 0 ≤ C1 := by positivity
      have hp1_exp : ∀ v, |p1 v| ≤ C1 * Real.exp (1 * ∑ l : Fin (d + d), |v l|) := fun v => by
        have h1 := hpart_norm (F (fun l => v (Fin.castAdd d l)))
        have h2 := hFexp (fun l => v (Fin.castAdd d l))
        have h3 : Real.exp (1 * ∑ l : Fin d, |v (Fin.castAdd d l)|) ≤
            Real.exp (1 * ∑ l : Fin (d + d), |v l|) := by
          refine Real.exp_le_exp.mpr ?_
          rw [Fin.sum_univ_add]
          have hnn : 0 ≤ ∑ l : Fin d, |v (Fin.natAdd d l)| :=
            Finset.sum_nonneg fun l _ => abs_nonneg (v (Fin.natAdd d l))
          linarith
        have hge1 : 1 ≤ Real.exp (1 * ∑ l : Fin (d + d), |v l|) :=
          Real.one_le_exp (mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        dsimp only [p1, C1]
        nlinarith [abs_nonneg (part 0), hC]
      have hp2_exp : ∀ v, |p2 v| ≤ C1 * Real.exp (1 * ∑ l : Fin (d + d), |v l|) := fun v => by
        have h1 := hpart_norm (F (fun l => v (Fin.natAdd d l)))
        have h2 := hFexp (fun l => v (Fin.natAdd d l))
        have h3 : Real.exp (1 * ∑ l : Fin d, |v (Fin.natAdd d l)|) ≤
            Real.exp (1 * ∑ l : Fin (d + d), |v l|) := by
          refine Real.exp_le_exp.mpr ?_
          rw [Fin.sum_univ_add]
          have hnn : 0 ≤ ∑ l : Fin d, |v (Fin.castAdd d l)| :=
            Finset.sum_nonneg fun l _ => abs_nonneg (v (Fin.castAdd d l))
          linarith
        have hge1 : 1 ≤ Real.exp (1 * ∑ l : Fin (d + d), |v l|) :=
          Real.one_le_exp (mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _))
        dsimp only [p2, C1]
        nlinarith [abs_nonneg (part 0), hC]
      have hp12_exp : ∀ v, |p1 v * p2 v| ≤ C1 ^ 2 * Real.exp (2 * ∑ l : Fin (d + d), |v l|) := fun v => by
        rw [abs_mul]
        calc |p1 v| * |p2 v| ≤ (C1 * Real.exp (1 * ∑ l, |v l|)) * (C1 * Real.exp (1 * ∑ l, |v l|)) :=
              mul_le_mul (hp1_exp v) (hp2_exp v) (abs_nonneg _) (by positivity)
          _ = C1 ^ 2 * Real.exp (2 * ∑ l, |v l|) := by
              rw [show (2 : ℝ) * ∑ l, |v l| = (1 * ∑ l, |v l|) + (1 * ∑ l, |v l|) by ring, Real.exp_add]
              ring
      have hk1 := ((hStep1 g_all hg_all).2 (fun v => p1 v * p2 v) (C1 ^ 2) 2
        (hp1_cont.mul hp2_cont) (sq_nonneg C1) (by norm_num) hp12_exp).2.2
      have hk2 := ((hStep1 g_all hg_all).2 p1 C1 1 hp1_cont hC1_nn zero_le_one hp1_exp).2.2
      have hk3 := ((hStep1 g_all hg_all).2 p2 C1 1 hp2_cont hC1_nn zero_le_one hp2_exp).2.2
      have hLHS_k := (hk1.sub (hk2.mul hk3)).abs
      have hRHS_k := hcov_tendsto w_refl w_sh (isTest3_refl3 hw_pos.1) (isTest3_trans3 (0, 0, s) hw_pos.1)
      have hlim := le_of_tendsto_of_tendsto hLHS_k hRHS_k (Filter.Eventually.of_forall hPk_le)
      have heqL : (fun ω => p1 (fun l => ω (g_all l))) = fun ω => part (G (ϑ ω)) := by
        funext ω; rw [hGeq (ϑ ω)]; dsimp only [p1]; congr 1; congr 1; funext l; rw [hg_all_left l]
      have heqR : (fun ω => p2 (fun l => ω (g_all l))) = fun ω => part (G (τ s ω)) := by
        funext ω; rw [hGeq (τ s ω)]; dsimp only [p2]; congr 1; congr 1; funext l; rw [hg_all_right l]
      have hmul_eq : (fun ω => p1 (fun l => ω (g_all l)) * p2 (fun l => ω (g_all l))) =
          fun ω => part (G (ϑ ω)) * part (G (τ s ω)) := by
        funext ω; rw [congrFun heqL ω, congrFun heqR ω]
      rw [hmul_eq, heqL, heqR] at hlim
      exact hlim
    have h2ca := (sec2_reflection_cyl_domination_and_lattice_linear_exp_decay_proof
      P ϑ τ hϑ_mp hτ_mp).1 G (fun ω => ω w) (h𝒜_L2 G hG_mem) (hL2_P_test w hw_pos.1)
      (fun s hs => ⟨hcov_part s hs Complex.re (fun z z' => by
          rw [← Complex.sub_re]; exact Complex.abs_re_le_norm (z - z')),
        hcov_part s hs Complex.im (fun z z' => by
          rw [← Complex.sub_im]; exact Complex.abs_im_le_norm (z - z'))⟩)
    intro t ht
    have hstep := h2ca t ht
    dsimp only [B_R, T_R, linCentered]
    rw [max_eq_left ht]
    exact hstep
  -- Step 5: Exponential decay of centered linear smears B_R (linCentered w) (T_R t (linCentered w))
  -- from (K1) + (K2) + (K4) + Step 2c(b)
  rcases hK4 with ⟨C_cov, c_lat, C_scale, A_R, hCcov_nn, hclat_pos, hCscale_nn, hAR_scale, hAR_decay⟩
  have hlin_decay : ∀ (w : (ℝ × ℝ × ℝ) → ℝ) (hw_pos : IsPosTest w), (∀ x, 0 ≤ w x) →
      ∃ C_w : ℝ, 0 ≤ C_w ∧ ∀ t : ℝ, 0 ≤ t →
        B_R ⟨linCentered w, hlin_mem w hw_pos⟩ (T_R t ⟨linCentered w, hlin_mem w hw_pos⟩) ≤
          C_w * Real.exp (-c_lat * t) := by
    intro w hw_pos hw_nn
    rcases isTest3_support_bound hw_pos.1 with ⟨Bw, hBw_ge, hBw_supp⟩
    -- Supremum M_w of w on its compact support
    have hMw_ex : ∃ Mw : ℝ, 0 ≤ Mw ∧ ∀ x, w x ≤ Mw := by
      by_cases hne : (tsupport w).Nonempty
      · rcases hw_pos.1.2.exists_isMaxOn hne hw_pos.1.1.continuous.continuousOn with ⟨xm, _, hxm⟩
        refine ⟨max (w xm) 0, le_max_right _ _, fun x => ?_⟩
        by_cases hx : x ∈ tsupport w
        · exact (hxm hx).trans (le_max_left _ _)
        · have hz : w x = 0 := by
            by_contra h0; exact hx (subset_tsupport w h0)
          rw [hz]; exact le_max_right _ _
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨0, le_rfl, fun x => ?_⟩
        have hz : w x = 0 := by
          by_contra h0
          have : x ∈ tsupport w := subset_tsupport w h0
          rw [hne] at this; exact this
        rw [hz]
    rcases hMw_ex with ⟨Mw, hMw_nn, hMw_le⟩
    -- Helper: for any t ≥ 1, B_R (linCentered w) (T_R t (linCentered w)) ≤ C_tail * exp(-c_lat * t)
    let C_tail : ℝ := C_cov * C_scale * (64 * (Bw : ℝ) ^ 3 * Mw) ^ 2
    have hCtail_nn : 0 ≤ C_tail := by positivity
    have htail : ∀ t : ℝ, 1 ≤ t →
        B_R ⟨linCentered w, hlin_mem w hw_pos⟩ (T_R t ⟨linCentered w, hlin_mem w hw_pos⟩) ≤
          C_tail * Real.exp (-c_lat * t) := by
      intro t ht1
      have ht0 : 0 ≤ t := by linarith
      let w_refl : (ℝ × ℝ × ℝ) → ℝ := fun x => w (refl3 x)
      let w_sh : (ℝ × ℝ × ℝ) → ℝ := fun x => w (trans3 (0, 0, t) x)
      -- B_R (linCentered w) (T_R t (linCentered w)) = covP w_refl w_sh
      have hBR_eq_cov : B_R ⟨linCentered w, hlin_mem w hw_pos⟩
          (T_R t ⟨linCentered w, hlin_mem w hw_pos⟩) = covP w_refl w_sh := by
        dsimp only [B_R, T_R, linCentered, covP]
        rw [max_eq_left ht0]
        have hmu_refl : ∫ ω, ω w_refl ∂P = ∫ ω, ω w ∂P := by
          simpa [ϑ, w_refl] using hϑ_mp.integral_comp eϑ.measurableEmbedding (fun ω => ω w)
        have hmu_sh : ∫ ω, ω w_sh ∂P = ∫ ω, ω w ∂P := by
          simpa [τ, transΩ, w_sh] using (hτ_mp t).integral_comp (etrans (0, 0, t)).measurableEmbedding (fun ω => ω w)
        have h1 : (∫ ω, star (((ω w_refl - ∫ ω', ω' w ∂P : ℝ) : ℂ)) *
            ((ω w_sh - ∫ ω', ω' w ∂P : ℝ) : ℂ) ∂P).re =
            ∫ ω, (ω w_refl - ∫ ω', ω' w ∂P) * (ω w_sh - ∫ ω', ω' w ∂P) ∂P := by
          have heq : (fun ω : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) =>
              star (((ω w_refl - ∫ ω', ω' w ∂P : ℝ) : ℂ)) *
              ((ω w_sh - ∫ ω', ω' w ∂P : ℝ) : ℂ)) =
              fun ω : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) =>
                (((ω w_refl - ∫ ω', ω' w ∂P) * (ω w_sh - ∫ ω', ω' w ∂P) : ℝ) : ℂ) := by
            funext ω; simp
          rw [heq, integral_complex_ofReal, Complex.ofReal_re]
        rw [h1]
        have h2 : (∫ ω, (ω w_refl - ∫ ω', ω' w ∂P) * (ω w_sh - ∫ ω', ω' w ∂P) ∂P) =
            ∫ ω, (ω w_refl - ∫ ω', ω' w_refl ∂P) * (ω w_sh - ∫ ω', ω' w_sh ∂P) ∂P := by
          rw [hmu_refl, hmu_sh]
        rw [h2]
        exact integral_cov_eq_centered P (fun ω => ω w_refl) (fun ω => ω w_sh)
          (hL2_P_test w_refl (isTest3_refl3 hw_pos.1))
          (hL2_P_test w_sh (isTest3_trans3 (0, 0, t) hw_pos.1))
      rw [hBR_eq_cov]
      -- Bound covPk k w_refl w_sh ≤ C_tail * exp(-c_lat * t) for EVERY k, then let k -> ∞
      have hPk_tail : ∀ k, covPk k w_refl w_sh ≤ C_tail * Real.exp (-c_lat * t) := by
        intro k
        have hRk_pos : (0 : ℝ) < (R k : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hR k))
        have hSinv_nn : 0 ≤ (S_norm k)⁻¹ := inv_nonneg.mpr (le_of_lt (hS_pos k))
        -- Finite lattice supports S_a and S_b on ℤ³
        let Sa_box : Finset (ℤ × ℤ × ℤ) := box (Bw * R k)
        let tz : ℤ := ⌊t * (R k : ℝ)⌋
        let Sb_box : Finset (ℤ × ℤ × ℤ) :=
          Finset.Icc (-((Bw * R k : ℕ) : ℤ)) ((Bw * R k : ℕ) : ℤ) ×ˢ
          Finset.Icc (-((Bw * R k : ℕ) : ℤ)) ((Bw * R k : ℕ) : ℤ) ×ˢ
          Finset.Icc (tz - ((Bw * R k : ℕ) : ℤ)) (tz + ((Bw * R k : ℕ) : ℤ) + 1)
        let S_a : Finset (ℤ × ℤ × ℤ) := Sa_box.filter (fun i =>
          w_refl ((i.1 : ℝ) / (R k : ℝ), (i.2.1 : ℝ) / (R k : ℝ), (i.2.2 : ℝ) / (R k : ℝ)) ≠ 0)
        let S_b : Finset (ℤ × ℤ × ℤ) := Sb_box.filter (fun j =>
          w_sh ((j.1 : ℝ) / (R k : ℝ), (j.2.1 : ℝ) / (R k : ℝ), (j.2.2 : ℝ) / (R k : ℝ)) ≠ 0)
        let a_lat : (ℤ × ℤ × ℤ) → ℝ := fun i =>
          (S_norm k)⁻¹ * w_refl ((i.1 : ℝ) / (R k : ℝ), (i.2.1 : ℝ) / (R k : ℝ), (i.2.2 : ℝ) / (R k : ℝ))
        let b_lat : (ℤ × ℤ × ℤ) → ℝ := fun j =>
          (S_norm k)⁻¹ * w_sh ((j.1 : ℝ) / (R k : ℝ), (j.2.1 : ℝ) / (R k : ℝ), (j.2.2 : ℝ) / (R k : ℝ))
        -- Every nonzero lattice point of w_refl lies in S_a, and of w_sh lies in S_b
        have hSa_cover : ∀ i : ℤ × ℤ × ℤ,
            w_refl ((i.1 : ℝ) / (R k : ℝ), (i.2.1 : ℝ) / (R k : ℝ), (i.2.2 : ℝ) / (R k : ℝ)) ≠ 0 →
            i ∈ S_a := by
          intro i hi
          rw [Finset.mem_filter]
          refine ⟨?_, hi⟩
          rcases hBw_supp _ hi with ⟨h1, h2, h3⟩
          dsimp only [refl3] at h1 h2 h3
          rw [abs_neg] at h3
          have hmul : ∀ z : ℤ, |(z : ℝ) / (R k : ℝ)| ≤ (Bw : ℝ) →
              z ∈ Finset.Icc (-((Bw * R k : ℕ) : ℤ)) ((Bw * R k : ℕ) : ℤ) := by
            intro z hz
            rw [abs_div, abs_of_pos hRk_pos, div_le_iff₀ hRk_pos] at hz
            rw [Finset.mem_Icc]
            have hz' : |z| ≤ ((Bw * R k : ℕ) : ℤ) := by
              have : (|z| : ℝ) ≤ ((Bw * R k : ℕ) : ℝ) := by push_cast; simpa using hz
              exact_mod_cast this
            exact abs_le.mp hz'
          exact Finset.mem_product.mpr ⟨hmul i.1 h1,
            Finset.mem_product.mpr ⟨hmul i.2.1 h2, hmul i.2.2 h3⟩⟩
        have hSb_cover : ∀ j : ℤ × ℤ × ℤ,
            w_sh ((j.1 : ℝ) / (R k : ℝ), (j.2.1 : ℝ) / (R k : ℝ), (j.2.2 : ℝ) / (R k : ℝ)) ≠ 0 →
            j ∈ S_b := by
          intro j hj
          rw [Finset.mem_filter]
          refine ⟨?_, hj⟩
          rcases hBw_supp _ hj with ⟨h1, h2, h3⟩
          dsimp only [trans3] at h1 h2 h3
          simp only [sub_zero] at h1 h2
          have hmul : ∀ z : ℤ, |(z : ℝ) / (R k : ℝ)| ≤ (Bw : ℝ) →
              z ∈ Finset.Icc (-((Bw * R k : ℕ) : ℤ)) ((Bw * R k : ℕ) : ℤ) := by
            intro z hz
            rw [abs_div, abs_of_pos hRk_pos, div_le_iff₀ hRk_pos] at hz
            rw [Finset.mem_Icc]
            have hz' : |z| ≤ ((Bw * R k : ℕ) : ℤ) := by
              have : (|z| : ℝ) ≤ ((Bw * R k : ℕ) : ℝ) := by push_cast; simpa using hz
              exact_mod_cast this
            exact abs_le.mp hz'
          refine Finset.mem_product.mpr ⟨hmul j.1 h1, Finset.mem_product.mpr ⟨hmul j.2.1 h2, ?_⟩⟩
          rw [Finset.mem_Icc]
          rw [abs_le] at h3
          have hj_lo : (t - (Bw : ℝ)) * (R k : ℝ) ≤ (j.2.2 : ℝ) := by
            have := (le_div_iff₀ hRk_pos).mp (by linarith : t - (Bw : ℝ) ≤ (j.2.2 : ℝ) / (R k : ℝ))
            linarith
          have hj_hi : (j.2.2 : ℝ) ≤ (t + (Bw : ℝ)) * (R k : ℝ) := by
            have := (div_le_iff₀ hRk_pos).mp (by linarith : (j.2.2 : ℝ) / (R k : ℝ) ≤ t + (Bw : ℝ))
            linarith
          have htz_le : (tz : ℝ) ≤ t * (R k : ℝ) := Int.floor_le (t * (R k : ℝ))
          have htz_lt : t * (R k : ℝ) < (tz : ℝ) + 1 := Int.lt_floor_add_one (t * (R k : ℝ))
          constructor
          · have : ((tz - ((Bw * R k : ℕ) : ℤ) : ℤ) : ℝ) ≤ (j.2.2 : ℝ) := by
              push_cast; nlinarith
            exact_mod_cast this
          · have : (j.2.2 : ℝ) < ((tz + ((Bw * R k : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
              push_cast; nlinarith
            exact le_of_lt (by exact_mod_cast this)
        -- Express covPk k w_refl w_sh as finite double sum over S_a × S_b via (K1)
        let n0 : ℕ := Bw * R k + Nat.ceil (t * (R k : ℝ)) + 2
        have hcov_eq_sum : covPk k w_refl w_sh =
            ∑ i ∈ S_a, ∑ j ∈ S_b, a_lat i * b_lat j * covSpin k i j := by
          let ws : Fin 2 → (ℝ × ℝ × ℝ) → ℝ := ![w_refl, w_sh]
          have hws : ∀ l, IsTest (ws l) := fun l => by
            fin_cases l
            · exact isTest3_refl3 hw_pos.1
            · exact isTest3_trans3 (0, 0, t) hw_pos.1
          have hr1 := hK1_lim_R k ws hws (fun v => v 0 * v 1)
            ((continuous_apply 0).mul (continuous_apply 1))
          have hr2 := hK1_lim_R k ws hws (fun v => v 0) (continuous_apply 0)
          have hr3 := hK1_lim_R k ws hws (fun v => v 1) (continuous_apply 1)
          have hLHS_tend : Filter.Tendsto
              (fun n => (M_cube k n).cov (X_cube k n w_refl) (X_cube k n w_sh))
              Filter.atTop (nhds (covPk k w_refl w_sh)) := hr1.sub (hr2.mul hr3)
          have hRHS_tend : Filter.Tendsto
              (fun n => ∑ i ∈ S_a, ∑ j ∈ S_b,
                a_lat i * b_lat j * (M_cube k n).cov (siteSpin n i) (siteSpin n j))
              Filter.atTop (nhds (∑ i ∈ S_a, ∑ j ∈ S_b, a_lat i * b_lat j * covSpin k i j)) :=
            tendsto_finsetSum S_a fun i _ => tendsto_finsetSum S_b fun j _ =>
              (hK1_cov k i j).const_mul (a_lat i * b_lat j)
          refine tendsto_nhds_unique hLHS_tend (hRHS_tend.congr' ?_)
          filter_upwards [Filter.eventually_ge_atTop n0] with n _
          -- For n ≥ n0, X_cube k n w_refl = ∑ i ∈ S_a, a_lat i * siteSpin n i (and same for w_sh)
          have hX_eq_a : X_cube k n w_refl =
              fun σ => ∑ i ∈ S_a, a_lat i * siteSpin n i σ := by
            funext σ
            dsimp only [X_cube, a_lat, siteSpin]
            rw [Finset.mul_sum]
            have hswap : (∑ i ∈ S_a, (S_norm k)⁻¹ *
                w_refl ((i.1 : ℝ) / (R k : ℝ), (i.2.1 : ℝ) / (R k : ℝ), (i.2.2 : ℝ) / (R k : ℝ)) *
                ∑ u : CubeV n, if coord n u = i then spinVal (σ u) else 0) =
                ∑ u : CubeV n, (S_norm k)⁻¹ * (w_refl (scaledCoord k n u) * spinVal (σ u)) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu : coord n u ∈ S_a
              · rw [Finset.sum_eq_single (coord n u)]
                · simp [scaledCoord]; ring
                · intro i _ hne; simp [Ne.symm hne]
                · intro hnot; exact absurd hu hnot
              · have hz : w_refl (scaledCoord k n u) = 0 := by
                  by_contra hne
                  exact hu (hSa_cover (coord n u) hne)
                rw [hz, zero_mul, mul_zero]
                refine Finset.sum_eq_zero fun i hi => ?_
                have hne : coord n u ≠ i := fun h => hu (h ▸ hi)
                simp [hne]
            exact hswap.symm
          have hX_eq_b : X_cube k n w_sh =
              fun σ => ∑ j ∈ S_b, b_lat j * siteSpin n j σ := by
            funext σ
            dsimp only [X_cube, b_lat, siteSpin]
            rw [Finset.mul_sum]
            have hswap : (∑ j ∈ S_b, (S_norm k)⁻¹ *
                w_sh ((j.1 : ℝ) / (R k : ℝ), (j.2.1 : ℝ) / (R k : ℝ), (j.2.2 : ℝ) / (R k : ℝ)) *
                ∑ u : CubeV n, if coord n u = j then spinVal (σ u) else 0) =
                ∑ u : CubeV n, (S_norm k)⁻¹ * (w_sh (scaledCoord k n u) * spinVal (σ u)) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu : coord n u ∈ S_b
              · rw [Finset.sum_eq_single (coord n u)]
                · simp [scaledCoord]; ring
                · intro j _ hne; simp [Ne.symm hne]
                · intro hnot; exact absurd hu hnot
              · have hz : w_sh (scaledCoord k n u) = 0 := by
                  by_contra hne
                  exact hu (hSb_cover (coord n u) hne)
                rw [hz, zero_mul, mul_zero]
                refine Finset.sum_eq_zero fun j hj => ?_
                have hne : coord n u ≠ j := fun h => hu (h ▸ hj)
                simp [hne]
            exact hswap.symm
          -- Bilinearity of FiniteIsingModel.cov
          rw [hX_eq_a, hX_eq_b]
          unfold FiniteIsingModel.cov FiniteIsingModel.expect
          have hpart1 : (∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ *
              ((∑ i ∈ S_a, a_lat i * siteSpin n i σ) * (∑ j ∈ S_b, b_lat j * siteSpin n j σ))) =
              ∑ i ∈ S_a, ∑ j ∈ S_b, a_lat i * b_lat j *
                ∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * (siteSpin n i σ * siteSpin n j σ) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun σ _ => by ring
          have hpart2 : (∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * (∑ i ∈ S_a, a_lat i * siteSpin n i σ)) *
              (∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * (∑ j ∈ S_b, b_lat j * siteSpin n j σ)) =
              ∑ i ∈ S_a, ∑ j ∈ S_b, a_lat i * b_lat j *
                ((∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * siteSpin n i σ) *
                 (∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * siteSpin n j σ)) := by
            have h1 : (∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * (∑ i ∈ S_a, a_lat i * siteSpin n i σ)) =
                ∑ i ∈ S_a, a_lat i * ∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * siteSpin n i σ := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
            have h2 : (∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * (∑ j ∈ S_b, b_lat j * siteSpin n j σ)) =
                ∑ j ∈ S_b, b_lat j * ∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * siteSpin n j σ := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => by ring
            rw [h1, h2, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          symm
          calc (∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ *
                ((∑ i ∈ S_a, a_lat i * siteSpin n i σ) * (∑ j ∈ S_b, b_lat j * siteSpin n j σ))) -
              (∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * (∑ i ∈ S_a, a_lat i * siteSpin n i σ)) *
              (∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * (∑ j ∈ S_b, b_lat j * siteSpin n j σ))
              = (∑ i ∈ S_a, ∑ j ∈ S_b, a_lat i * b_lat j *
                  ∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * (siteSpin n i σ * siteSpin n j σ)) -
                (∑ i ∈ S_a, ∑ j ∈ S_b, a_lat i * b_lat j *
                  ((∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * siteSpin n i σ) *
                   (∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * siteSpin n j σ))) := by
                rw [hpart1, hpart2]
            _ = ∑ i ∈ S_a, ∑ j ∈ S_b, a_lat i * b_lat j *
                  ((∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * (siteSpin n i σ * siteSpin n j σ)) -
                   (∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * siteSpin n i σ) *
                   (∑ σ : SpinConfig (CubeV n), (M_cube k n).prob σ * siteSpin n j σ)) := by
                simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hcov_eq_sum]
        -- Apply Step 2c(b) with D = t * R_k ≥ R_k!
        have h2cb := (sec2_reflection_cyl_domination_and_lattice_linear_exp_decay_proof
          P ϑ τ hϑ_mp hτ_mp).2 (R k) (hR k) (A_R k) C_cov c_lat (t * (R k : ℝ))
          (hAR_scale k).1 hCcov_nn (le_of_lt hclat_pos) (by nlinarith) (covSpin k) (hAR_decay k)
          S_a S_b a_lat b_lat
          (fun i _ => mul_nonneg hSinv_nn (hw_nn _))
          (fun j _ => mul_nonneg hSinv_nn (hw_nn _))
          (fun i hi j hj => by
            have hi_ne := (Finset.mem_filter.mp hi).2
            have hj_ne := (Finset.mem_filter.mp hj).2
            have hi_pos : 0 < -((i.2.2 : ℝ) / (R k : ℝ)) := hw_pos.2 (subset_tsupport w hi_ne)
            have hj_pos : 0 < (j.2.2 : ℝ) / (R k : ℝ) - t := hw_pos.2 (subset_tsupport w hj_ne)
            have hi_neg : (i.2.2 : ℝ) < 0 := by
              have : (i.2.2 : ℝ) / (R k : ℝ) < 0 := by linarith
              nlinarith [div_mul_cancel₀ (i.2.2 : ℝ) (ne_of_gt hRk_pos)]
            have hj_gt : t * (R k : ℝ) < (j.2.2 : ℝ) := by
              have : t < (j.2.2 : ℝ) / (R k : ℝ) := by linarith
              exact (lt_div_iff₀ hRk_pos).mp this
            have hcast : ((j.2.2 - i.2.2 : ℤ) : ℝ) = (j.2.2 : ℝ) - (i.2.2 : ℝ) := by push_cast; ring
            rw [hcast]
            linarith)
        -- Bound ∑_{i ∈ S_a} a_lat i and ∑_{j ∈ S_b} b_lat j by S_norm⁻¹ * 64 * Bw³ * R_k³ * Mw
        have hcard_Sa : (S_a.card : ℝ) ≤ 64 * (Bw : ℝ) ^ 3 * (R k : ℝ) ^ 3 := by
          have hsub : S_a.card ≤ Sa_box.card := Finset.card_le_card (Finset.filter_subset _ _)
          have hc : (Sa_box.card : ℝ) ≤ 27 * (Bw : ℝ) ^ 3 * (R k : ℝ) ^ 3 :=
            (card_box_le (Bw * R k) (Nat.mul_le_mul hBw_ge (hR k))).trans_eq (by push_cast; ring)
          have h1 : (S_a.card : ℝ) ≤ (Sa_box.card : ℝ) := by exact_mod_cast hsub
          nlinarith [pow_nonneg (Nat.cast_nonneg Bw : (0 : ℝ) ≤ Bw) 3,
            pow_nonneg (Nat.cast_nonneg (R k) : (0 : ℝ) ≤ R k) 3]
        have hcard_Sb : (S_b.card : ℝ) ≤ 64 * (Bw : ℝ) ^ 3 * (R k : ℝ) ^ 3 := by
          have hsub : S_b.card ≤ Sb_box.card := Finset.card_le_card (Finset.filter_subset _ _)
          have hc1 : (Finset.Icc (-((Bw * R k : ℕ) : ℤ)) ((Bw * R k : ℕ) : ℤ)).card = 2 * (Bw * R k) + 1 := by
            rw [Int.card_Icc]; omega
          have hc3 : (Finset.Icc (tz - ((Bw * R k : ℕ) : ℤ)) (tz + ((Bw * R k : ℕ) : ℤ) + 1)).card =
              2 * (Bw * R k) + 2 := by
            rw [Int.card_Icc]; omega
          have hSb_card : Sb_box.card = (2 * (Bw * R k) + 1) * ((2 * (Bw * R k) + 1) * (2 * (Bw * R k) + 2)) := by
            dsimp only [Sb_box]
            rw [Finset.card_product, Finset.card_product, hc1, hc3]
          have h1 : (S_b.card : ℝ) ≤ (Sb_box.card : ℝ) := by exact_mod_cast hsub
          rw [hSb_card] at h1
          push_cast at h1
          have hBR1 : (1 : ℝ) ≤ (Bw : ℝ) * (R k : ℝ) := by
            have : 1 ≤ Bw * R k := Nat.mul_le_mul hBw_ge (hR k)
            exact_mod_cast this
          have h2 : (2 * ((Bw : ℝ) * (R k : ℝ)) + 1) ≤ 4 * ((Bw : ℝ) * (R k : ℝ)) := by linarith
          have h3 : (2 * ((Bw : ℝ) * (R k : ℝ)) + 2) ≤ 4 * ((Bw : ℝ) * (R k : ℝ)) := by linarith
          have h4 : (2 * ((Bw : ℝ) * (R k : ℝ)) + 1) *
              ((2 * ((Bw : ℝ) * (R k : ℝ)) + 1) * (2 * ((Bw : ℝ) * (R k : ℝ)) + 2)) ≤
              (4 * ((Bw : ℝ) * (R k : ℝ))) * ((4 * ((Bw : ℝ) * (R k : ℝ))) * (4 * ((Bw : ℝ) * (R k : ℝ)))) :=
            mul_le_mul h2 (mul_le_mul h2 h3 (by positivity) (by positivity)) (by positivity) (by positivity)
          linarith [show (4 * ((Bw : ℝ) * (R k : ℝ))) * ((4 * ((Bw : ℝ) * (R k : ℝ))) *
              (4 * ((Bw : ℝ) * (R k : ℝ)))) = 64 * (Bw : ℝ) ^ 3 * (R k : ℝ) ^ 3 by ring]
        have hSa_sum : (∑ i ∈ S_a, a_lat i) ≤ (S_norm k)⁻¹ * (64 * (Bw : ℝ) ^ 3 * (R k : ℝ) ^ 3 * Mw) := by
          calc ∑ i ∈ S_a, a_lat i
              ≤ ∑ _i ∈ S_a, (S_norm k)⁻¹ * Mw :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hMw_le _) hSinv_nn
            _ = (S_norm k)⁻¹ * ((S_a.card : ℝ) * Mw) := by simp [Finset.sum_const]; ring
            _ ≤ (S_norm k)⁻¹ * (64 * (Bw : ℝ) ^ 3 * (R k : ℝ) ^ 3 * Mw) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_Sa hMw_nn) hSinv_nn
        have hSb_sum : (∑ j ∈ S_b, b_lat j) ≤ (S_norm k)⁻¹ * (64 * (Bw : ℝ) ^ 3 * (R k : ℝ) ^ 3 * Mw) := by
          calc ∑ j ∈ S_b, b_lat j
              ≤ ∑ _j ∈ S_b, (S_norm k)⁻¹ * Mw :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hMw_le _) hSinv_nn
            _ = (S_norm k)⁻¹ * ((S_b.card : ℝ) * Mw) := by simp [Finset.sum_const]; ring
            _ ≤ (S_norm k)⁻¹ * (64 * (Bw : ℝ) ^ 3 * (R k : ℝ) ^ 3 * Mw) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_Sb hMw_nn) hSinv_nn
        have hSa_nn : 0 ≤ ∑ i ∈ S_a, a_lat i := Finset.sum_nonneg fun i _ => mul_nonneg hSinv_nn (hw_nn _)
        have hSb_nn : 0 ≤ ∑ j ∈ S_b, b_lat j := Finset.sum_nonneg fun j _ => mul_nonneg hSinv_nn (hw_nn _)
        have hexp_eq : -c_lat * (t * (R k : ℝ)) / (R k : ℝ) = -c_lat * t := by
          field_simp [ne_of_gt hRk_pos]
        rw [hexp_eq] at h2cb
        have hAR_div : A_R k * ((R k : ℝ) ^ 3) ^ 2 * ((S_norm k)⁻¹) ^ 2 ≤ C_scale := by
          have hS2_pos : 0 < (S_norm k) ^ 2 := sq_pos_of_pos (hS_pos k)
          have hsc := (hAR_scale k).2
          have hpow : ((R k : ℝ) ^ 3) ^ 2 = (R k : ℝ) ^ 6 := by ring
          rw [hpow, inv_pow]
          calc A_R k * (R k : ℝ) ^ 6 * ((S_norm k) ^ 2)⁻¹
              ≤ (C_scale * (S_norm k) ^ 2) * ((S_norm k) ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_right hsc (inv_nonneg.mpr (le_of_lt hS2_pos))
            _ = C_scale := mul_inv_cancel_right₀ (ne_of_gt hS2_pos) C_scale
        calc ∑ i ∈ S_a, ∑ j ∈ S_b, a_lat i * b_lat j * covSpin k i j
            ≤ C_cov * A_R k * Real.exp (-c_lat * t) * (∑ i ∈ S_a, a_lat i) * (∑ j ∈ S_b, b_lat j) := h2cb
          _ ≤ C_cov * A_R k * Real.exp (-c_lat * t) *
              ((S_norm k)⁻¹ * (64 * (Bw : ℝ) ^ 3 * (R k : ℝ) ^ 3 * Mw)) *
              ((S_norm k)⁻¹ * (64 * (Bw : ℝ) ^ 3 * (R k : ℝ) ^ 3 * Mw)) := by
              have hpref_nn : 0 ≤ C_cov * A_R k * Real.exp (-c_lat * t) :=
                mul_nonneg (mul_nonneg hCcov_nn (hAR_scale k).1) (le_of_lt (Real.exp_pos _))
              exact mul_le_mul (mul_le_mul_of_nonneg_left hSa_sum hpref_nn) hSb_sum hSb_nn
                (mul_nonneg hpref_nn (by positivity))
          _ = C_cov * (A_R k * ((R k : ℝ) ^ 3) ^ 2 * ((S_norm k)⁻¹) ^ 2) *
              (64 * (Bw : ℝ) ^ 3 * Mw) ^ 2 * Real.exp (-c_lat * t) := by ring
          _ ≤ C_cov * C_scale * (64 * (Bw : ℝ) ^ 3 * Mw) ^ 2 * Real.exp (-c_lat * t) := by
              have hrest_nn : 0 ≤ (64 * (Bw : ℝ) ^ 3 * Mw) ^ 2 * Real.exp (-c_lat * t) := by positivity
              have h1 := mul_le_mul_of_nonneg_left hAR_div hCcov_nn
              have h2 := mul_le_mul_of_nonneg_right h1 hrest_nn
              linarith
      exact le_of_tendsto (hcov_tendsto w_refl w_sh (isTest3_refl3 hw_pos.1) (isTest3_trans3 (0, 0, t) hw_pos.1))
        (Filter.Eventually.of_forall hPk_tail)
    -- Combine t ≥ 1 (tail) and 0 ≤ t < 1 (uniform bound ≤ B_R(w_c, w_c))
    let w_el : ↥A_sub := ⟨linCentered w, hlin_mem w hw_pos⟩
    let C_w : ℝ := max C_tail (B_R w_el w_el * Real.exp c_lat)
    refine ⟨C_w, le_trans hCtail_nn (le_max_left _ _), fun t ht => ?_⟩
    by_cases ht1 : 1 ≤ t
    · exact (htail t ht1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (Real.exp_pos _)))
    · push Not at ht1
      have hle0 : B_R w_el (T_R t w_el) ≤ B_R w_el w_el := by
        simpa [B_R, T_R, max_eq_left ht, hτ_zero] using (h2b.2.2.1 w_el.1 w_el.2 t ht).1
      have hexp1 : 1 ≤ Real.exp c_lat * Real.exp (-c_lat * t) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have hle1 : B_R w_el w_el ≤ (B_R w_el w_el * Real.exp c_lat) * Real.exp (-c_lat * t) := by
        calc B_R w_el w_el = B_R w_el w_el * 1 := (mul_one _).symm
          _ ≤ B_R w_el w_el * (Real.exp c_lat * Real.exp (-c_lat * t)) :=
              mul_le_mul_of_nonneg_left hexp1 (hB_pos w_el)
          _ = (B_R w_el w_el * Real.exp c_lat) * Real.exp (-c_lat * t) := by ring
      exact hle0.trans (hle1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.exp_pos _))))
  -- Vacuum plane {oneVec, iVec} and Centered = {v | ⟪oneVec, v⟫ = 0 ∧ ⟪iVec, v⟫ = 0}
  let oneA : ↥A_sub := ⟨fun _ => (1 : ℂ), h𝒜_one⟩
  let iA : ↥A_sub := ⟨fun _ => Complex.I, h𝒜_const Complex.I⟩
  let oneVec : H_OS := ι (fun _ => (1 : ℂ))
  let iVec : H_OS := ι (fun _ => Complex.I)
  have honeVec_eq : oneVec = ι_sub oneA := hι_eq _ h𝒜_one
  have hiVec_eq : iVec = ι_sub iA := hι_eq _ (h𝒜_const Complex.I)
  have hone_norm : @inner ℝ H_OS _ oneVec oneVec = 1 := by
    rw [honeVec_eq, hι_inner]; dsimp only [B_R, oneA]
    simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  have hi_norm : @inner ℝ H_OS _ iVec iVec = 1 := by
    rw [hiVec_eq, hι_inner]; dsimp only [B_R, iA]
    simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  have hone_i_orth : @inner ℝ H_OS _ oneVec iVec = 0 := by
    rw [honeVec_eq, hiVec_eq, hι_inner]; dsimp only [B_R, oneA, iA]
    simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  have hi_one_orth : @inner ℝ H_OS _ iVec oneVec = 0 := by
    rw [real_inner_comm, hone_i_orth]
  have hS_one : ∀ t : ℝ, 0 ≤ t → S t oneVec = oneVec := fun t ht => by
    rw [honeVec_eq, hS_intertwine t ht oneA]
  have hS_i : ∀ t : ℝ, 0 ≤ t → S t iVec = iVec := fun t ht => by
    rw [hiVec_eq, hS_intertwine t ht iA]
  -- Inner products of oneVec and iVec with ι_sub G give (E[G]).re and (E[G]).im
  have hinner_one : ∀ G : ↥A_sub, @inner ℝ H_OS _ oneVec (ι_sub G) = (∫ ω, G.1 ω ∂P).re := by
    intro G; rw [honeVec_eq, hι_inner]; dsimp only [B_R, oneA]; simp
  have hinner_i : ∀ G : ↥A_sub, @inner ℝ H_OS _ iVec (ι_sub G) = (∫ ω, G.1 ω ∂P).im := by
    intro G; rw [hiVec_eq, hι_inner]; dsimp only [B_R, iA]
    have h1 : (fun ω => star Complex.I * G.1 ω) = fun ω => (-Complex.I) * G.1 ω := by
      funext ω; simp
    rw [h1, MeasureTheory.integral_const_mul]
    simp
  let Centered : Set H_OS :=
    {v : H_OS | @inner ℝ H_OS _ oneVec v = 0 ∧ @inner ℝ H_OS _ iVec v = 0}
  let CenteredCyl : Set ↥A_sub :=
    {G : ↥A_sub | ∫ ω, G.1 ω ∂P = 0}
  -- Centered = closure (ι_sub '' CenteredCyl)
  have hCentered_eq_closure : Centered = closure (ι_sub '' CenteredCyl) := by
    ext v
    constructor
    · intro hv
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hv_cl : v ∈ closure (Set.range ι_sub) := by rw [hι_dense.closure_eq]; exact Set.mem_univ v
      rcases Metric.mem_closure_iff.mp hv_cl (ε / 3) (by linarith) with ⟨_, ⟨G, rfl⟩, hdist⟩
      let c : ℂ := ∫ ω, G.1 ω ∂P
      let Gc : ↥A_sub := ⟨fun ω => G.1 ω - c, (h2b.2.2.2.1 G.1 G.2).1⟩
      have hGc_mem : Gc ∈ CenteredCyl := (h2b.2.2.2.1 G.1 G.2).2.1
      have hGc_eq : Gc = G - c.re • oneA - c.im • iA := by
        ext ω
        change G.1 ω - c = G.1 ω - (c.re : ℂ) * 1 - (c.im : ℂ) * Complex.I
        nth_rw 1 [← Complex.re_add_im c]
        ring
      have hι_Gc : ι_sub Gc = ι_sub G - c.re • oneVec - c.im • iVec := by
        rw [hGc_eq, map_sub, map_sub, map_smul, map_smul, honeVec_eq, hiVec_eq]
      have hcre : c.re = @inner ℝ H_OS _ oneVec (ι_sub G - v) := by
        rw [inner_sub_right, hinner_one G, hv.1, sub_zero]
      have hcim : c.im = @inner ℝ H_OS _ iVec (ι_sub G - v) := by
        rw [inner_sub_right, hinner_i G, hv.2, sub_zero]
      have hone_n : ‖oneVec‖ = 1 := by
        have h1 : ‖oneVec‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hone_norm]
        nlinarith [norm_nonneg oneVec]
      have hi_n : ‖iVec‖ = 1 := by
        have h1 : ‖iVec‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hi_norm]
        nlinarith [norm_nonneg iVec]
      have hcre_le : |c.re| ≤ ‖ι_sub G - v‖ := by
        rw [hcre]
        calc |@inner ℝ H_OS _ oneVec (ι_sub G - v)| ≤ ‖oneVec‖ * ‖ι_sub G - v‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖ι_sub G - v‖ := by rw [hone_n, one_mul]
      have hcim_le : |c.im| ≤ ‖ι_sub G - v‖ := by
        rw [hcim]
        calc |@inner ℝ H_OS _ iVec (ι_sub G - v)| ≤ ‖iVec‖ * ‖ι_sub G - v‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖ι_sub G - v‖ := by rw [hi_n, one_mul]
      refine ⟨ι_sub Gc, ⟨Gc, hGc_mem, rfl⟩, ?_⟩
      rw [dist_comm, dist_eq_norm, hι_Gc]
      have hsub_eq : ι_sub G - c.re • oneVec - c.im • iVec - v =
          (ι_sub G - v) - c.re • oneVec - c.im • iVec := by abel
      rw [hsub_eq]
      have htri : ‖(ι_sub G - v) - c.re • oneVec - c.im • iVec‖ ≤
          ‖ι_sub G - v‖ + ‖c.re • oneVec‖ + ‖c.im • iVec‖ := by
        linarith [norm_sub_le ((ι_sub G - v) - c.re • oneVec) (c.im • iVec),
          norm_sub_le (ι_sub G - v) (c.re • oneVec)]
      rw [norm_smul, Real.norm_eq_abs, hone_n, mul_one,
        norm_smul, Real.norm_eq_abs, hi_n, mul_one] at htri
      have hdv : ‖ι_sub G - v‖ < ε / 3 := by
        rw [norm_sub_rev]; simpa [dist_eq_norm] using hdist
      linarith
    · intro hv
      have hclosed : IsClosed Centered :=
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
          (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      have hsub : ι_sub '' CenteredCyl ⊆ Centered := by
        rintro _ ⟨G, hG, rfl⟩
        exact ⟨by rw [hinner_one G, hG]; simp, by rw [hinner_i G, hG]; simp⟩
      exact closure_minimal hsub hclosed hv
  -- Rate sets R_centered and R_linear
  let R_centered : Set ℝ :=
    {r : ℝ | ∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t → ‖S t v‖ ≤ Real.exp (-r * t) * ‖v‖}
  let R_linear : Set ℝ :=
    {r : ℝ | ∀ f, IsPosTest f → ∀ t : ℝ, 0 ≤ t →
      ‖S t (ι (linCentered f))‖ ≤ Real.exp (-r * t) * ‖ι (linCentered f)‖}
  -- Centered linear smears lie in Centered
  have hlin_in_Centered : ∀ f (hf : IsPosTest f), ι (linCentered f) ∈ Centered := by
    intro f hf
    rw [hι_eq (linCentered f) (hlin_mem f hf)]
    have hmean0 : ∫ ω, linCentered f ω ∂P = 0 := by
      dsimp only [linCentered]
      rw [integral_complex_ofReal]
      have hI : MeasureTheory.Integrable (fun ω => ω f) P :=
        (hL2_P_test f hf.1).integrable one_le_two
      rw [MeasureTheory.integral_sub hI (MeasureTheory.integrable_const _),
        MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, sub_self]
      simp
    exact ⟨by rw [hinner_one, hmean0]; simp, by rw [hinner_i, hmean0]; simp⟩
  -- R_centered = R_linear!
  have hR_eq : R_linear = R_centered := by
    ext r
    constructor
    · intro hr v hv t ht
      rw [hCentered_eq_closure] at hv
      refine hS_gap CenteredCyl r ?_ v hv t ht
      intro G hG
      rcases hdom_cyl G.1 G.2 with ⟨w, hw_pos, _, hdom⟩
      have hGc_eq : (⟨fun ω => G.1 ω - ∫ ω', G.1 ω' ∂P, (h2b.2.2.2.1 G.1 G.2).1⟩ : ↥A_sub) = G := by
        ext ω; simp [show ∫ ω', G.1 ω' ∂P = 0 from hG]
      let w_el : ↥A_sub := ⟨linCentered w, hlin_mem w hw_pos⟩
      refine ⟨2 * B_R w_el w_el, mul_nonneg (by norm_num) (hB_pos w_el), fun s hs => ?_⟩
      have h1 := hdom s hs
      rw [hGc_eq] at h1
      have h2 : B_R w_el (T_R s w_el) ≤ B_R w_el w_el * Real.exp (-r * s) := by
        have hlin_s := hr w hw_pos s hs
        rw [hι_eq (linCentered w) (hlin_mem w hw_pos)] at hlin_s
        have hcs : @inner ℝ H_OS _ (ι_sub w_el) (S s (ι_sub w_el)) ≤
            ‖ι_sub w_el‖ * ‖S s (ι_sub w_el)‖ := real_inner_le_norm _ _
        have hlhs : B_R w_el (T_R s w_el) = @inner ℝ H_OS _ (ι_sub w_el) (S s (ι_sub w_el)) := by
          rw [hS_intertwine s hs w_el, hι_inner]
        have hnorm2 : ‖ι_sub w_el‖ * ‖ι_sub w_el‖ = B_R w_el w_el := by
          rw [← sq, ← real_inner_self_eq_norm_sq, hι_inner]
        rw [hlhs]
        calc @inner ℝ H_OS _ (ι_sub w_el) (S s (ι_sub w_el))
            ≤ ‖ι_sub w_el‖ * ‖S s (ι_sub w_el)‖ := hcs
          _ ≤ ‖ι_sub w_el‖ * (Real.exp (-r * s) * ‖ι_sub w_el‖) :=
              mul_le_mul_of_nonneg_left hlin_s (norm_nonneg _)
          _ = B_R w_el w_el * Real.exp (-r * s) := by rw [← hnorm2]; ring
      linarith
    · intro hr f hf t ht
      exact hr (ι (linCentered f)) (hlin_in_Centered f hf) t ht
  -- c_lat ∈ R_centered (so R_centered is nonempty and 0 < c_lat ≤ m)
  have hclat_mem : c_lat ∈ R_centered := by
    intro v hv t ht
    rw [hCentered_eq_closure] at hv
    refine hS_gap CenteredCyl c_lat ?_ v hv t ht
    intro G hG
    rcases hdom_cyl G.1 G.2 with ⟨w, hw_pos, hw_nn, hdom⟩
    rcases hlin_decay w hw_pos hw_nn with ⟨C_w, hCw_nn, hCw⟩
    have hGc_eq : (⟨fun ω => G.1 ω - ∫ ω', G.1 ω' ∂P, (h2b.2.2.2.1 G.1 G.2).1⟩ : ↥A_sub) = G := by
      ext ω; simp [show ∫ ω', G.1 ω' ∂P = 0 from hG]
    refine ⟨2 * C_w, by linarith, fun s hs => ?_⟩
    have h1 := hdom s hs
    rw [hGc_eq] at h1
    linarith [hCw s hs]
  -- BddAbove R_centered (and R_linear) from (K5) nondegeneracy w₀ + strong continuity of S!
  have hBdd_centered : BddAbove R_centered := by
    rcases hw0_ex with ⟨w₀, hw0_pos, hw0_cov⟩
    let v₀ : H_OS := ι (linCentered w₀)
    have hv0_mem : v₀ ∈ Centered := hlin_in_Centered w₀ hw0_pos
    have hv0_sq : @inner ℝ H_OS _ v₀ v₀ = covP (fun x => w₀ (refl3 x)) w₀ := by
      dsimp only [v₀]
      rw [hι_eq (linCentered w₀) (hlin_mem w₀ hw0_pos), hι_inner]
      dsimp only [B_R, linCentered, covP]
      have hmu_refl : ∫ ω, ω (fun x => w₀ (refl3 x)) ∂P = ∫ ω, ω w₀ ∂P := by
        simpa [ϑ] using hϑ_mp.integral_comp eϑ.measurableEmbedding (fun ω => ω w₀)
      have h1 : (∫ ω, star (((ω (fun x => w₀ (refl3 x)) - ∫ ω', ω' w₀ ∂P : ℝ) : ℂ)) *
          ((ω w₀ - ∫ ω', ω' w₀ ∂P : ℝ) : ℂ) ∂P).re =
          ∫ ω, (ω (fun x => w₀ (refl3 x)) - ∫ ω', ω' w₀ ∂P) * (ω w₀ - ∫ ω', ω' w₀ ∂P) ∂P := by
        have heq : (fun ω : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) =>
            star (((ω (fun x => w₀ (refl3 x)) - ∫ ω', ω' w₀ ∂P : ℝ) : ℂ)) *
            ((ω w₀ - ∫ ω', ω' w₀ ∂P : ℝ) : ℂ)) =
            fun ω : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) =>
              (((ω (fun x => w₀ (refl3 x)) - ∫ ω', ω' w₀ ∂P) *
              (ω w₀ - ∫ ω', ω' w₀ ∂P) : ℝ) : ℂ) := by
          funext ω; simp
        rw [heq, integral_complex_ofReal, Complex.ofReal_re]
      rw [h1]
      have h2 : (∫ ω, (ω (fun x => w₀ (refl3 x)) - ∫ ω', ω' w₀ ∂P) * (ω w₀ - ∫ ω', ω' w₀ ∂P) ∂P) =
          ∫ ω, (ω (fun x => w₀ (refl3 x)) - ∫ ω', ω' (fun x => w₀ (refl3 x)) ∂P) *
            (ω w₀ - ∫ ω', ω' w₀ ∂P) ∂P := by rw [hmu_refl]
      rw [h2]
      exact integral_cov_eq_centered P (fun ω => ω (fun x => w₀ (refl3 x))) (fun ω => ω w₀)
        (hL2_P_test _ (isTest3_refl3 hw0_pos.1)) (hL2_P_test w₀ hw0_pos.1)
    have hv0_pos : 0 < @inner ℝ H_OS _ v₀ v₀ := by rw [hv0_sq]; exact hw0_cov
    have hcont0 : ContinuousWithinAt (fun t : ℝ => @inner ℝ H_OS _ v₀ (S t v₀)) (Set.Ici 0) 0 :=
      (continuous_const.inner continuous_id).continuousAt.comp_continuousWithinAt
        (hS_strong_cont v₀ 0 le_rfl)
    have hval0 : @inner ℝ H_OS _ v₀ (S 0 v₀) = @inner ℝ H_OS _ v₀ v₀ := by rw [hS_zero]; simp
    have hmem_nhds : {t : ℝ | 0 < @inner ℝ H_OS _ v₀ (S t v₀)} ∈ nhdsWithin 0 (Set.Ici 0) :=
      hcont0.eventually (isOpen_Ioi.mem_nhds (by change 0 < @inner ℝ H_OS _ v₀ (S 0 v₀); rw [hval0]; exact hv0_pos))
    rcases Metric.mem_nhdsWithin_iff.mp hmem_nhds with ⟨ε, hε, hε_sub⟩
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε
    have hδ_in : δ ∈ Metric.ball (0 : ℝ) ε ∩ Set.Ici 0 := by
      refine ⟨?_, le_of_lt hδ_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      dsimp only [δ]; linarith
    have hfδ_pos : 0 < @inner ℝ H_OS _ v₀ (S δ v₀) := hε_sub hδ_in
    refine ⟨-Real.log (@inner ℝ H_OS _ v₀ (S δ v₀) / @inner ℝ H_OS _ v₀ v₀) / δ, fun r hr => ?_⟩
    have hdecay := hr v₀ hv0_mem δ (le_of_lt hδ_pos)
    have hle : @inner ℝ H_OS _ v₀ (S δ v₀) ≤ Real.exp (-r * δ) * @inner ℝ H_OS _ v₀ v₀ := by
      calc @inner ℝ H_OS _ v₀ (S δ v₀) ≤ ‖v₀‖ * ‖S δ v₀‖ := real_inner_le_norm _ _
        _ ≤ ‖v₀‖ * (Real.exp (-r * δ) * ‖v₀‖) := mul_le_mul_of_nonneg_left hdecay (norm_nonneg _)
        _ = Real.exp (-r * δ) * (‖v₀‖ ^ 2) := by ring
        _ = Real.exp (-r * δ) * @inner ℝ H_OS _ v₀ v₀ := by rw [real_inner_self_eq_norm_sq]
    have hdiv : @inner ℝ H_OS _ v₀ (S δ v₀) / @inner ℝ H_OS _ v₀ v₀ ≤ Real.exp (-r * δ) :=
      (div_le_iff₀ hv0_pos).mpr hle
    have hlog := Real.log_le_log (div_pos hfδ_pos hv0_pos) hdiv
    rw [Real.log_exp] at hlog
    rw [le_div_iff₀ hδ_pos]
    linarith
  -- Define m := sSup R_centered and prove (i)–(iv)!
  let m : ℝ := sSup R_centered
  have hm_pos : 0 < m := lt_of_lt_of_le hclat_pos (le_csSup hBdd_centered hclat_mem)
  have hm_attained : ∀ v ∈ Centered, ∀ t : ℝ, 0 ≤ t →
      ‖S t v‖ ≤ Real.exp (-m * t) * ‖v‖ ∧
      @inner ℝ H_OS _ v (S t v) ≤ Real.exp (-m * t) * ‖v‖ ^ 2 := by
    intro v hv t ht
    have hnorm_le : ‖S t v‖ ≤ Real.exp (-m * t) * ‖v‖ := by
      by_contra hlt
      push Not at hlt
      let hcont_r : Continuous (fun r : ℝ => Real.exp (-r * t) * ‖v‖) :=
        ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul continuous_const)
      have hopen : {r : ℝ | Real.exp (-r * t) * ‖v‖ < ‖S t v‖} ∈ nhds m :=
        (isOpen_lt hcont_r continuous_const).mem_nhds hlt
      rcases Metric.mem_nhds_iff.mp hopen with ⟨ε, hε, hε_sub⟩
      rcases exists_lt_of_lt_csSup ⟨c_lat, hclat_mem⟩ (show m - ε / 2 < m by linarith) with
        ⟨r, hr_mem, hr_gt⟩
      have hr_le : r ≤ m := le_csSup hBdd_centered hr_mem
      have hr_ball : r ∈ Metric.ball m ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
        linarith
      have hbad : Real.exp (-r * t) * ‖v‖ < ‖S t v‖ := hε_sub hr_ball
      linarith [hr_mem v hv t ht]
    refine ⟨hnorm_le, ?_⟩
    calc @inner ℝ H_OS _ v (S t v) ≤ ‖v‖ * ‖S t v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (Real.exp (-m * t) * ‖v‖) := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)
      _ = Real.exp (-m * t) * ‖v‖ ^ 2 := by ring
  have hinv_unique : ∀ u : H_OS, (∃ t : ℝ, 0 < t ∧ S t u = u) →
      ∃ a b : ℝ, u = a • oneVec + b • iVec := by
    intro u ⟨t, ht_pos, hSt⟩
    let a : ℝ := @inner ℝ H_OS _ oneVec u
    let b : ℝ := @inner ℝ H_OS _ iVec u
    let v : H_OS := u - a • oneVec - b • iVec
    have hv_mem : v ∈ Centered := by
      refine ⟨?_, ?_⟩
      · dsimp only [v, a, b]
        rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          hone_norm, hone_i_orth]
        ring
      · dsimp only [v, a, b]
        rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          hi_one_orth, hi_norm]
        ring
    have hSv : S t v = v := by
      dsimp only [v]
      rw [map_sub, map_sub, map_smul, map_smul, hSt, hS_one t (le_of_lt ht_pos),
        hS_i t (le_of_lt ht_pos)]
    have hle := (hm_attained v hv_mem t (le_of_lt ht_pos)).1
    rw [hSv] at hle
    have hexp_lt : Real.exp (-m * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hv0 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
    have hv_zero : v = 0 := norm_eq_zero.mp hv0
    refine ⟨a, b, ?_⟩
    dsimp only [v] at hv_zero
    calc u = (u - a • oneVec - b • iVec) + (a • oneVec + b • iVec) := by abel
      _ = a • oneVec + b • iVec := by rw [hv_zero, zero_add]
  -- (3) Auxiliary lemma premise (c): radial covariance exponential decay with constant Var(X(φ))
  have hHelper10_c : ∀ (φ : (ℝ × ℝ × ℝ) → ℝ) (r₀ r₁ : ℝ),
      IsTest φ → 0 < r₀ → r₀ < r₁ →
      (∀ x y : ℝ × ℝ × ℝ, eucNorm x = eucNorm y → φ x = φ y) →
      tsupport φ ⊆ {y : ℝ × ℝ × ℝ | eucNorm y ≤ r₀} →
      ∀ x : ℝ × ℝ × ℝ,
        |covP φ (fun y => φ (trans3 x y))| ≤
          covP φ φ * Real.exp (-m * (eucNorm x - 2 * r₁)) ∧
        (2 * r₁ ≤ eucNorm x → 0 ≤ covP φ (fun y => φ (trans3 x y))) := by
    intro φ r₀ r₁ hφ_test hr0 hr01 hφ_rad hφ_supp x
    -- Translation invariance of covP
    have hcovP_trans : ∀ (a : ℝ × ℝ × ℝ) (f g : (ℝ × ℝ × ℝ) → ℝ),
        covP (fun y => f (trans3 a y)) (fun y => g (trans3 a y)) = covP f g := by
      intro a f g
      dsimp only [covP]
      have h1 : (∫ ω, ω (fun y => f (trans3 a y)) * ω (fun y => g (trans3 a y)) ∂P) =
          ∫ ω, ω f * ω g ∂P := by
        simpa [transΩ] using (htrans_mp a).integral_comp (etrans a).measurableEmbedding (fun ω => ω f * ω g)
      have h2 : (∫ ω, ω (fun y => f (trans3 a y)) ∂P) = ∫ ω, ω f ∂P := by
        simpa [transΩ] using (htrans_mp a).integral_comp (etrans a).measurableEmbedding (fun ω => ω f)
      have h3 : (∫ ω, ω (fun y => g (trans3 a y)) ∂P) = ∫ ω, ω g ∂P := by
        simpa [transΩ] using (htrans_mp a).integral_comp (etrans a).measurableEmbedding (fun ω => ω g)
      rw [h1, h2, h3]
    -- Var(X(φ)) = covP φ φ ≥ 0 and Cauchy–Schwarz |covP φ (φ_shift x)| ≤ covP φ φ
    have hcov_cs : |covP φ (fun y => φ (trans3 x y))| ≤ covP φ φ := by
      let φx : (ℝ × ℝ × ℝ) → ℝ := fun y => φ (trans3 x y)
      let μ := ∫ ω, ω φ ∂P
      have hμx : ∫ ω, ω φx ∂P = μ := by
        simpa [transΩ, φx] using (htrans_mp x).integral_comp (etrans x).measurableEmbedding (fun ω => ω φ)
      have hIφ := (hL2_P_test φ hφ_test).integrable one_le_two
      have hIφx := (hL2_P_test φx (isTest3_trans3 x hφ_test)).integrable one_le_two
      have hIprod := (hL2_P_test φ hφ_test).integrable_mul (hL2_P_test φx (isTest3_trans3 x hφ_test))
      have hI2 := (hL2_P_test φ hφ_test).integrable_mul (hL2_P_test φ hφ_test)
      have hI2x := (hL2_P_test φx (isTest3_trans3 x hφ_test)).integrable_mul
        (hL2_P_test φx (isTest3_trans3 x hφ_test))
      have hcov_eq : covP φ φx = ∫ ω, (ω φ - μ) * (ω φx - μ) ∂P := by
        have h2 : (∫ ω, (ω φ - μ) * (ω φx - μ) ∂P) =
            ∫ ω, (ω φ - ∫ ω', ω' φ ∂P) * (ω φx - ∫ ω', ω' φx ∂P) ∂P := by rw [hμx]
        rw [h2]
        exact (integral_cov_eq_centered P (fun ω => ω φ) (fun ω => ω φx)
          (hL2_P_test φ hφ_test) (hL2_P_test φx (isTest3_trans3 x hφ_test))).symm
      have hvar_eq : covP φ φ = ∫ ω, (ω φ - μ) ^ 2 ∂P :=
        (integral_var_eq_centered P (fun ω => ω φ) (hL2_P_test φ hφ_test)).symm
      have hvar_x : ∫ ω, (ω φx - μ) ^ 2 ∂P = covP φ φ := by
        rw [← hμx, integral_var_eq_centered P (fun ω => ω φx) (hL2_P_test φx (isTest3_trans3 x hφ_test))]
        exact hcovP_trans x φ φ
      have hint_a : MeasureTheory.Integrable (fun ω => (ω φ - μ) ^ 2) P := by
        have hm := (hL2_P_test φ hφ_test).sub (MeasureTheory.memLp_const μ)
        simpa [Real.norm_eq_abs, sq_abs] using
          (MeasureTheory.memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      have hint_b : MeasureTheory.Integrable (fun ω => (ω φx - μ) ^ 2) P := by
        have hm := (hL2_P_test φx (isTest3_trans3 x hφ_test)).sub (MeasureTheory.memLp_const μ)
        simpa [Real.norm_eq_abs, sq_abs] using
          (MeasureTheory.memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      have hint_ab : MeasureTheory.Integrable (fun ω => (ω φ - μ) * (ω φx - μ)) P :=
        ((hL2_P_test φ hφ_test).sub (MeasureTheory.memLp_const μ)).integrable_mul
          ((hL2_P_test φx (isTest3_trans3 x hφ_test)).sub (MeasureTheory.memLp_const μ))
      have hpt : ∀ ω : (((ℝ × ℝ × ℝ) → ℝ) → ℝ),
          |(ω φ - μ) * (ω φx - μ)| ≤ ((ω φ - μ) ^ 2 + (ω φx - μ) ^ 2) / 2 := fun ω => by
        rw [abs_mul]
        nlinarith [sq_nonneg (|ω φ - μ| - |ω φx - μ|), sq_abs (ω φ - μ), sq_abs (ω φx - μ)]
      calc |covP φ φx| = |∫ ω, (ω φ - μ) * (ω φx - μ) ∂P| := by rw [hcov_eq]
        _ ≤ ∫ ω, |(ω φ - μ) * (ω φx - μ)| ∂P := MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ ω, ((ω φ - μ) ^ 2 + (ω φx - μ) ^ 2) / 2 ∂P :=
            MeasureTheory.integral_mono hint_ab.abs ((hint_a.add hint_b).div_const 2) hpt
        _ = (∫ ω, (ω φ - μ) ^ 2 ∂P + ∫ ω, (ω φx - μ) ^ 2 ∂P) / 2 := by
            rw [MeasureTheory.integral_div, MeasureTheory.integral_add hint_a hint_b]
        _ = covP φ φ := by rw [← hvar_eq, hvar_x]; ring
    have hvar_nn : 0 ≤ covP φ φ := le_trans (abs_nonneg _) hcov_cs
    by_cases hx2 : 2 * r₁ ≤ eucNorm x
    · -- Long-distance regime: identify covP φ (φ_shift x) = ⟨v, S s v⟩ with s = eucNorm x - 2 r₁ ≥ 0
      let φ₁ : (ℝ × ℝ × ℝ) → ℝ := fun y => φ (trans3 (0, 0, r₁) y)
      have hφ1_pos : IsPosTest φ₁ := by
        refine ⟨isTest3_trans3 (0, 0, r₁) hφ_test, ?_⟩
        let e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
          { toFun := trans3 (0, 0, r₁)
            invFun := fun y => (y.1, y.2.1, y.2.2 + r₁)
            left_inv := fun ⟨a, b, c⟩ => by simp [trans3]
            right_inv := fun ⟨a, b, c⟩ => by simp [trans3]
            continuous_toFun := (continuous_fst.sub continuous_const).prodMk
              (((continuous_fst.comp continuous_snd).sub continuous_const).prodMk
                ((continuous_snd.comp continuous_snd).sub continuous_const))
            continuous_invFun := continuous_fst.prodMk
              ((continuous_fst.comp continuous_snd).prodMk
                ((continuous_snd.comp continuous_snd).add continuous_const)) }
        intro y hy
        have hts : tsupport (φ ∘ e) = e ⁻¹' tsupport φ := tsupport_comp_eq_preimage φ e
        have hy' : trans3 (0, 0, r₁) y ∈ tsupport φ := by
          have : y ∈ tsupport (φ ∘ e) := hy
          rw [hts] at this; exact this
        have hnorm_le : eucNorm (trans3 (0, 0, r₁) y) ≤ r₀ := hφ_supp hy'
        have hz_abs : |y.2.2 - r₁| ≤ eucNorm (trans3 (0, 0, r₁) y) := by
          dsimp only [eucNorm, trans3]
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y.1 - 0), sq_nonneg (y.2.1 - 0)])
        have h1 : |y.2.2 - r₁| ≤ r₀ := hz_abs.trans hnorm_le
        rw [abs_le] at h1
        change 0 < y.2.2
        linarith
      let s : ℝ := eucNorm x - 2 * r₁
      have hs0 : 0 ≤ s := by linarith
      let v : H_OS := ι (linCentered φ₁)
      have hv_mem : v ∈ Centered := hlin_in_Centered φ₁ hφ1_pos
      -- Step A: covP φ (φ_shift x) = covP φ (φ_shift (0, 0, eucNorm x)) via SO(3)
      rcases exists_SO3_axis_to_vec x with ⟨O, hO_orth, hO_det, hO_x⟩
      have hrot_eq : covP φ (fun y => φ (trans3 x y)) =
          covP φ (fun y => φ (trans3 (0, 0, eucNorm x) y)) := by
        have hso3 := hSO3 O hO_orth hO_det φ (fun y => φ (trans3 x y))
          hφ_test (isTest3_trans3 x hφ_test)
        rw [← hso3]
        have hf1 : (fun y => φ (matApply O y)) = φ := by
          funext y; exact hφ_rad (matApply O y) y (matApply3_eucNorm hO_orth y)
        have hf2 : (fun y => φ (trans3 x (matApply O y))) =
            fun y => φ (trans3 (0, 0, eucNorm x) y) := by
          funext y
          have hlin : trans3 x (matApply O y) = matApply O (trans3 (0, 0, eucNorm x) y) := by
            let r := eucNorm x
            have hx_eq : x = matApply O (0, 0, r) := hO_x.symm
            change trans3 x (matApply O y) = matApply O (trans3 (0, 0, r) y)
            rw [hx_eq]
            dsimp only [trans3, matApply, matApply3]
            exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
          rw [hlin]
          exact hφ_rad _ _ (matApply3_eucNorm hO_orth _)
        rw [hf1, hf2]
      -- Step B: covP φ (φ_shift (0, 0, eucNorm x)) = ⟨v, S s v⟩
      have hinner_eq : @inner ℝ H_OS _ v (S s v) = covP φ (fun y => φ (trans3 (0, 0, eucNorm x) y)) := by
        let φ₁_el : ↥A_sub := ⟨linCentered φ₁, hlin_mem φ₁ hφ1_pos⟩
        have h1 : @inner ℝ H_OS _ v (S s v) = B_R φ₁_el (T_R s φ₁_el) := by
          dsimp only [v]
          rw [hι_eq (linCentered φ₁) (hlin_mem φ₁ hφ1_pos), hS_intertwine s hs0 φ₁_el, hι_inner]
        rw [h1]
        -- Expand B_R φ₁_el (T_R s φ₁_el) = covP (φ₁ ∘ refl3) (φ₁ ∘ shift s)
        have h2 : B_R φ₁_el (T_R s φ₁_el) =
            covP (fun y => φ₁ (refl3 y)) (fun y => φ₁ (trans3 (0, 0, s) y)) := by
          dsimp only [B_R, T_R, φ₁_el, linCentered, covP]
          rw [max_eq_left hs0]
          have hmu1 : ∫ ω, ω (fun y => φ₁ (refl3 y)) ∂P = ∫ ω, ω φ₁ ∂P := by
            simpa [ϑ] using hϑ_mp.integral_comp eϑ.measurableEmbedding (fun ω => ω φ₁)
          have hmu2 : ∫ ω, ω (fun y => φ₁ (trans3 (0, 0, s) y)) ∂P = ∫ ω, ω φ₁ ∂P := by
            simpa [τ, transΩ] using (hτ_mp s).integral_comp (etrans (0, 0, s)).measurableEmbedding (fun ω => ω φ₁)
          have hre : (∫ ω, star (((ω (fun y => φ₁ (refl3 y)) - ∫ ω', ω' φ₁ ∂P : ℝ) : ℂ)) *
              ((ω (fun y => φ₁ (trans3 (0, 0, s) y)) - ∫ ω', ω' φ₁ ∂P : ℝ) : ℂ) ∂P).re =
              ∫ ω, (ω (fun y => φ₁ (refl3 y)) - ∫ ω', ω' φ₁ ∂P) *
                (ω (fun y => φ₁ (trans3 (0, 0, s) y)) - ∫ ω', ω' φ₁ ∂P) ∂P := by
            have heq : (fun ω : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) =>
                star (((ω (fun y => φ₁ (refl3 y)) - ∫ ω', ω' φ₁ ∂P : ℝ) : ℂ)) *
                ((ω (fun y => φ₁ (trans3 (0, 0, s) y)) - ∫ ω', ω' φ₁ ∂P : ℝ) : ℂ)) =
                fun ω : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) =>
                  (((ω (fun y => φ₁ (refl3 y)) - ∫ ω', ω' φ₁ ∂P) *
                  (ω (fun y => φ₁ (trans3 (0, 0, s) y)) - ∫ ω', ω' φ₁ ∂P) : ℝ) : ℂ) := by
              funext ω; simp
            rw [heq, integral_complex_ofReal, Complex.ofReal_re]
          rw [hre]
          have h2 : (∫ ω, (ω (fun y => φ₁ (refl3 y)) - ∫ ω', ω' φ₁ ∂P) *
                (ω (fun y => φ₁ (trans3 (0, 0, s) y)) - ∫ ω', ω' φ₁ ∂P) ∂P) =
              ∫ ω, (ω (fun y => φ₁ (refl3 y)) - ∫ ω', ω' (fun y => φ₁ (refl3 y)) ∂P) *
                (ω (fun y => φ₁ (trans3 (0, 0, s) y)) - ∫ ω', ω' (fun y => φ₁ (trans3 (0, 0, s) y)) ∂P) ∂P := by
            rw [hmu1, hmu2]
          rw [h2]
          exact integral_cov_eq_centered P (fun ω => ω (fun y => φ₁ (refl3 y)))
            (fun ω => ω (fun y => φ₁ (trans3 (0, 0, s) y)))
            (hL2_P_test _ (isTest3_refl3 hφ1_pos.1))
            (hL2_P_test _ (isTest3_trans3 (0, 0, s) hφ1_pos.1))
        rw [h2]
        -- By radiality: φ₁ (refl3 y) = φ (trans3 (0, 0, -r₁) y)
        have hrefl_rad : (fun y => φ₁ (refl3 y)) = fun y => φ (trans3 (0, 0, -r₁) y) := by
          funext y
          dsimp only [φ₁, refl3, trans3]
          refine hφ_rad _ _ ?_
          dsimp only [eucNorm]
          congr 1; ring
        have hsh_eq : (fun y => φ₁ (trans3 (0, 0, s) y)) =
            fun y => φ (trans3 (0, 0, r₁ + s) y) := by
          funext y; dsimp only [φ₁, trans3]; congr 1; ext <;> dsimp <;> ring
        rw [hrefl_rad, hsh_eq]
        -- Translate both arguments by (0, 0, -r₁)
        have htr := hcovP_trans (0, 0, -r₁) φ (fun y => φ (trans3 (0, 0, eucNorm x) y))
        rw [← htr]
        congr 1
        funext y
        dsimp only [trans3, s]
        congr 1
        ext <;> dsimp <;> ring
      -- Combine: 0 ≤ ⟨v, S s v⟩ ≤ exp(-m s) * ‖v‖² ≤ exp(-m s) * covP φ φ!
      have hpos_cov : 0 ≤ covP φ (fun y => φ (trans3 x y)) := by
        rw [hrot_eq, ← hinner_eq]; exact hS_nonneg s hs0 v
      have hv_norm_le : ‖v‖ ^ 2 ≤ covP φ φ := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [v]
        rw [hι_eq (linCentered φ₁) (hlin_mem φ₁ hφ1_pos), hι_inner]
        have hle : B_R ⟨linCentered φ₁, hlin_mem φ₁ hφ1_pos⟩ ⟨linCentered φ₁, hlin_mem φ₁ hφ1_pos⟩ ≤
            ∫ ω, ‖linCentered φ₁ ω‖ ^ 2 ∂P := by
          simpa [B_R, hτ_zero] using (h2b.2.2.1 (linCentered φ₁) (hlin_mem φ₁ hφ1_pos) 0 le_rfl).2
        have hvar1 : (∫ ω, ‖linCentered φ₁ ω‖ ^ 2 ∂P) = covP φ₁ φ₁ := by
          have heq : (fun ω : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) => ‖linCentered φ₁ ω‖ ^ 2) =
              fun ω : (((ℝ × ℝ × ℝ) → ℝ) → ℝ) => (ω φ₁ - ∫ ω', ω' φ₁ ∂P) ^ 2 := by
            funext ω
            dsimp only [linCentered]
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          rw [heq]
          exact integral_var_eq_centered P (fun ω => ω φ₁) (hL2_P_test φ₁ hφ1_pos.1)
        have hvar_tr : covP φ₁ φ₁ = covP φ φ := hcovP_trans (0, 0, r₁) φ φ
        exact hle.trans (by rw [hvar1, hvar_tr])
      have hdecay := (hm_attained v hv_mem s hs0).2
      rw [hinner_eq, ← hrot_eq] at hdecay
      refine ⟨?_, fun _ => hpos_cov⟩
      rw [abs_of_nonneg hpos_cov]
      have hmul := mul_le_mul_of_nonneg_left hv_norm_le (le_of_lt (Real.exp_pos (-m * s)))
      exact hdecay.trans (hmul.trans_eq (by dsimp only [s]; ring))
    · push Not at hx2
      refine ⟨?_, fun hge => absurd hge (not_le.mpr hx2)⟩
      have hexp_ge : 1 ≤ Real.exp (-m * (eucNorm x - 2 * r₁)) :=
        Real.one_le_exp (by nlinarith)
      calc |covP φ (fun y => φ (trans3 x y))| ≤ covP φ φ := hcov_cs
        _ = covP φ φ * 1 := (mul_one _).symm
        _ ≤ covP φ φ * Real.exp (-m * (eucNorm x - 2 * r₁)) :=
            mul_le_mul_of_nonneg_left hexp_ge hvar_nn
  -- (4) Auxiliary lemma premise (b): covariance convergence along x_seq → x
  have hHelper10_b : ∀ (φ : (ℝ × ℝ × ℝ) → ℝ) (x : ℝ × ℝ × ℝ) (x_seq : ℕ → ℝ × ℝ × ℝ),
      IsTest φ →
      Filter.Tendsto x_seq Filter.atTop (nhds x) →
      Filter.Tendsto
        (fun k => covPk k φ (fun y => φ (trans3 (x_seq k) y)))
        Filter.atTop
        (nhds (covP φ (fun y => φ (trans3 x y)))) := by
    intro φ x x_seq hφ_test hx_lim
    let φx : (ℝ × ℝ × ℝ) → ℝ := fun y => φ (trans3 x y)
    have hφx_test : IsTest φx := isTest3_trans3 x hφ_test
    have hbase := hcov_tendsto φ φx hφ_test hφx_test
    -- Show |covPk k φ (φ_shift (x_seq k)) - covPk k φ φx| → 0
    suffices hdiff0 : Filter.Tendsto
        (fun k => covPk k φ (fun y => φ (trans3 (x_seq k) y)) - covPk k φ φx)
        Filter.atTop (nhds 0) by
      have hadd := hdiff0.add hbase
      simpa using hadd
    rcases hK3 with ⟨C_K3, hCK3_nn, hK3_bound⟩
    rcases isTest3_support_bound hφ_test with ⟨B0, hB0_ge, hB0_supp⟩
    let B : ℕ := B0 + Nat.ceil ‖x‖ + 2
    have hB_ge : 1 ≤ B := by omega
    -- Uniform bound M_var on Var_{P_k}(φ) from convergence covPk k φ φ → covP φ φ
    have hvar_lim := hcov_tendsto φ φ hφ_test hφ_test
    rcases (Metric.tendsto_atTop.mp hvar_lim 1 zero_lt_one) with ⟨K_var, hK_var⟩
    let M_var : ℝ := max (covP φ φ + 1) 1
    have hMvar_pos : 0 < M_var := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hvar_bdd : ∀ k ≥ K_var, covPk k φ φ ≤ M_var := fun k hk => by
      have hd := hK_var k hk
      rw [Real.dist_eq] at hd
      exact le_trans (by linarith [(abs_lt.mp hd).2]) (le_max_left _ _)
    have hunif : UniformContinuous φ := hφ_test.2.uniformContinuous_of_continuous hφ_test.1.continuous
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Cfac : ℝ := C_K3 * (27 * (B : ℝ) ^ 3 + (27 * (B : ℝ) ^ 3) ^ 2) + 1
    have hCfac_pos : 0 < Cfac := by positivity
    let η : ℝ := Real.sqrt (ε ^ 2 / (M_var * Cfac))
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hε) (mul_pos hMvar_pos hCfac_pos))
    rcases Metric.uniformContinuous_iff.mp hunif η hη_pos with ⟨δ0, hδ0_pos, hδ0⟩
    rcases Metric.tendsto_atTop.mp hx_lim (min δ0 1) (lt_min hδ0_pos zero_lt_one) with ⟨K_x, hK_x⟩
    refine ⟨max K_var K_x, fun k hk => ?_⟩
    have hk_var : K_var ≤ k := le_trans (le_max_left _ _) hk
    have hk_x : K_x ≤ k := le_trans (le_max_right _ _) hk
    have hdx : dist (x_seq k) x < min δ0 1 := hK_x k hk_x
    have hdx_δ : dist (x_seq k) x < δ0 := lt_of_lt_of_le hdx (min_le_left _ _)
    have hdx_1 : dist (x_seq k) x < 1 := lt_of_lt_of_le hdx (min_le_right _ _)
    let φk : (ℝ × ℝ × ℝ) → ℝ := fun y => φ (trans3 (x_seq k) y)
    let Δk : (ℝ × ℝ × ℝ) → ℝ := fun y => φk y - φx y
    have hφk_test : IsTest φk := isTest3_trans3 (x_seq k) hφ_test
    have hΔk_test : IsTest Δk := isTest3_sub hφk_test hφx_test
    have hΔk_supp : ∀ y, Δk y ≠ 0 →
        |y.1| ≤ (B : ℝ) ∧ |y.2.1| ≤ (B : ℝ) ∧ |y.2.2| ≤ (B : ℝ) := by
      intro y hy
      have hcoord_norm : |x.1| ≤ ‖x‖ ∧ |x.2.1| ≤ ‖x‖ ∧ |x.2.2| ≤ ‖x‖ :=
        ⟨by simpa [Real.norm_eq_abs] using norm_fst_le x,
         by simpa [Real.norm_eq_abs] using (norm_fst_le x.2).trans (norm_snd_le x),
         by simpa [Real.norm_eq_abs] using (norm_snd_le x.2).trans (norm_snd_le x)⟩
      have hnx_ceil : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil _
      have hB_cast : (B : ℝ) = (B0 : ℝ) + (Nat.ceil ‖x‖ : ℝ) + 2 := by
        dsimp only [B]; push_cast; ring
      by_cases h1 : φx y ≠ 0
      · rcases hB0_supp (trans3 x y) h1 with ⟨a, b, c⟩
        dsimp only [trans3] at a b c
        rw [abs_le] at a b c
        refine ⟨abs_le.mpr ⟨by linarith [abs_le.mp hcoord_norm.1], by linarith [abs_le.mp hcoord_norm.1]⟩,
          abs_le.mpr ⟨by linarith [abs_le.mp hcoord_norm.2.1], by linarith [abs_le.mp hcoord_norm.2.1]⟩,
          abs_le.mpr ⟨by linarith [abs_le.mp hcoord_norm.2.2], by linarith [abs_le.mp hcoord_norm.2.2]⟩⟩
      · push Not at h1
        have h2 : φk y ≠ 0 := by intro hz; apply hy; simp [Δk, h1, hz]
        rcases hB0_supp (trans3 (x_seq k) y) h2 with ⟨a, b, c⟩
        dsimp only [trans3] at a b c
        rw [abs_le] at a b c
        have hd1 : |(x_seq k).1 - x.1| < 1 := by
          have hle : dist (x_seq k).1 x.1 ≤ dist (x_seq k) x := by
            rw [Prod.dist_eq]; exact le_max_left _ _
          simpa [Real.dist_eq] using lt_of_le_of_lt hle hdx_1
        have hd2 : |(x_seq k).2.1 - x.2.1| < 1 := by
          have hle : dist (x_seq k).2.1 x.2.1 ≤ dist (x_seq k) x := by
            rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
          simpa [Real.dist_eq] using lt_of_le_of_lt hle hdx_1
        have hd3 : |(x_seq k).2.2 - x.2.2| < 1 := by
          have hle : dist (x_seq k).2.2 x.2.2 ≤ dist (x_seq k) x := by
            rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
          simpa [Real.dist_eq] using lt_of_le_of_lt hle hdx_1
        rw [abs_lt] at hd1 hd2 hd3
        refine ⟨abs_le.mpr ⟨by linarith [abs_le.mp hcoord_norm.1], by linarith [abs_le.mp hcoord_norm.1]⟩,
          abs_le.mpr ⟨by linarith [abs_le.mp hcoord_norm.2.1], by linarith [abs_le.mp hcoord_norm.2.1]⟩,
          abs_le.mpr ⟨by linarith [abs_le.mp hcoord_norm.2.2], by linarith [abs_le.mp hcoord_norm.2.2]⟩⟩
    have hΔk_sup : ∀ y, |Δk y| ≤ η := by
      intro y
      have hdist_pt : dist (trans3 (x_seq k) y) (trans3 x y) < δ0 := by
        have heq : dist (trans3 (x_seq k) y) (trans3 x y) = dist (x_seq k) x := by
          simp only [Prod.dist_eq, trans3, Real.dist_eq]
          congr 1
          · rw [show y.1 - (x_seq k).1 - (y.1 - x.1) = -((x_seq k).1 - x.1) by ring, abs_neg]
          · congr 1
            · rw [show y.2.1 - (x_seq k).2.1 - (y.2.1 - x.2.1) = -((x_seq k).2.1 - x.2.1) by ring, abs_neg]
            · rw [show y.2.2 - (x_seq k).2.2 - (y.2.2 - x.2.2) = -((x_seq k).2.2 - x.2.2) by ring, abs_neg]
        rw [heq]; exact hdx_δ
      exact le_of_lt (by simpa [Δk, φk, φx, Real.dist_eq] using hδ0 hdist_pt)
    -- Bound E_{P_k}[(X_k k Δk)²] via (K3) + box_mesh_bounds
    have hmb := box_mesh_bounds (hR k) hB_ge Δk η (le_of_lt hη_pos) hΔk_sup
    have hk3 := hK3_bound k B Δk hΔk_test hΔk_supp
    have hsq_mb : ((((R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ box (B * R k),
        |Δk ((i.1 : ℝ) / (R k : ℝ), (i.2.1 : ℝ) / (R k : ℝ), (i.2.2 : ℝ) / (R k : ℝ))|) ^ 2) ≤
        (27 * (B : ℝ) ^ 3 * η) ^ 2 := by
      refine sq_le_sq' ?_ hmb.2
      have hnn : 0 ≤ (((R k : ℝ) ^ 3)⁻¹ * ∑ i ∈ box (B * R k),
          |Δk ((i.1 : ℝ) / (R k : ℝ), (i.2.1 : ℝ) / (R k : ℝ), (i.2.2 : ℝ) / (R k : ℝ))|) :=
        mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) 3))
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have h27 : 0 ≤ 27 * (B : ℝ) ^ 3 * η := by positivity
      linarith
    have hΔk_L2 : ∫ ω, (X_k k Δk ω) ^ 2 ∂(P_k k) ≤
        C_K3 * (27 * (B : ℝ) ^ 3 + (27 * (B : ℝ) ^ 3) ^ 2) * η ^ 2 := by
      calc ∫ ω, (X_k k Δk ω) ^ 2 ∂(P_k k)
          ≤ C_K3 * (27 * (B : ℝ) ^ 3 * η ^ 2 + (27 * (B : ℝ) ^ 3 * η) ^ 2) :=
            hk3.trans (mul_le_mul_of_nonneg_left (add_le_add hmb.1 hsq_mb) hCK3_nn)
        _ = C_K3 * (27 * (B : ℝ) ^ 3 + (27 * (B : ℝ) ^ 3) ^ 2) * η ^ 2 := by ring
    -- Relate covPk k φ φk - covPk k φ φx = covPk k φ Δk via X_k linearity in L²
    have hL2_Pk : ∀ g, IsTest g → MeasureTheory.MemLp (X_k k g) 2 (P_k k) := by
      intro g hg
      have h1 := (hStep1 (fun _ : Fin 1 => g) (fun _ => hg)).2 (fun v => (v 0) ^ 2) 2 2
        ((continuous_apply 0).pow 2) (by norm_num) (by norm_num) (fun v => by
          rw [abs_of_nonneg (sq_nonneg _), Fin.sum_univ_one]
          have h1 : |v 0| ≤ Real.exp |v 0| := le_trans (by linarith) (Real.add_one_le_exp |v 0|)
          have h2 : (v 0) ^ 2 ≤ Real.exp (2 * |v 0|) := by
            rw [← sq_abs, show (2 : ℝ) * |v 0| = |v 0| + |v 0| by ring, Real.exp_add, ← sq]
            exact sq_le_sq' (by linarith [abs_nonneg (v 0), Real.exp_pos |v 0|]) h1
          linarith [Real.exp_pos (2 * |v 0|)])
      exact (MeasureTheory.memLp_two_iff_integrable_sq_norm
        (hXk_meas k g hg).aestronglyMeasurable).mpr (by simpa [Real.norm_eq_abs, sq_abs] using h1.1 k)
    have hae_sub : (fun ω => X_k k φk ω - X_k k φx ω) =ᵐ[P_k k] X_k k Δk := by
      have hm_diff : MeasureTheory.MemLp (fun ω => X_k k φk ω - X_k k φx ω - X_k k Δk ω) 2 (P_k k) :=
        ((hL2_Pk φk hφk_test).sub (hL2_Pk φx hφx_test)).sub (hL2_Pk Δk hΔk_test)
      have hint0 : MeasureTheory.Integrable (fun ω => (X_k k φk ω - X_k k φx ω - X_k k Δk ω) ^ 2) (P_k k) := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (MeasureTheory.memLp_two_iff_integrable_sq_norm hm_diff.aestronglyMeasurable).mp hm_diff
      have h0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint0).mp
        (hXk_sub_L2 k φk φx hφk_test hφx_test)
      filter_upwards [h0] with ω hω
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
    have hcov_diff_eq : covPk k φ φk - covPk k φ φx = covPk k φ Δk := by
      dsimp only [covPk]
      have hI_prod1 : MeasureTheory.Integrable (fun ω => X_k k φ ω * X_k k φk ω) (P_k k) :=
        (hL2_Pk φ hφ_test).integrable_mul (hL2_Pk φk hφk_test)
      have hI_prod2 : MeasureTheory.Integrable (fun ω => X_k k φ ω * X_k k φx ω) (P_k k) :=
        (hL2_Pk φ hφ_test).integrable_mul (hL2_Pk φx hφx_test)
      have hI_k : MeasureTheory.Integrable (fun ω => X_k k φk ω) (P_k k) :=
        (hL2_Pk φk hφk_test).integrable one_le_two
      have hI_x : MeasureTheory.Integrable (fun ω => X_k k φx ω) (P_k k) :=
        (hL2_Pk φx hφx_test).integrable one_le_two
      have hp_eq : (∫ ω, X_k k φ ω * X_k k φk ω ∂(P_k k)) -
          (∫ ω, X_k k φ ω * X_k k φx ω ∂(P_k k)) =
          ∫ ω, X_k k φ ω * X_k k Δk ω ∂(P_k k) := by
        rw [← MeasureTheory.integral_sub hI_prod1 hI_prod2]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hae_sub] with ω hω
        rw [← mul_sub, hω]
      have hm_eq : (∫ ω, X_k k φk ω ∂(P_k k)) - (∫ ω, X_k k φx ω ∂(P_k k)) =
          ∫ ω, X_k k Δk ω ∂(P_k k) := by
        rw [← MeasureTheory.integral_sub hI_k hI_x]
        exact MeasureTheory.integral_congr_ae hae_sub
      calc (∫ ω, X_k k φ ω * X_k k φk ω ∂(P_k k)) -
            (∫ ω, X_k k φ ω ∂(P_k k)) * (∫ ω, X_k k φk ω ∂(P_k k)) -
            ((∫ ω, X_k k φ ω * X_k k φx ω ∂(P_k k)) -
              (∫ ω, X_k k φ ω ∂(P_k k)) * (∫ ω, X_k k φx ω ∂(P_k k)))
          = ((∫ ω, X_k k φ ω * X_k k φk ω ∂(P_k k)) - (∫ ω, X_k k φ ω * X_k k φx ω ∂(P_k k))) -
            (∫ ω, X_k k φ ω ∂(P_k k)) *
              ((∫ ω, X_k k φk ω ∂(P_k k)) - (∫ ω, X_k k φx ω ∂(P_k k))) := by ring
        _ = (∫ ω, X_k k φ ω * X_k k Δk ω ∂(P_k k)) -
            (∫ ω, X_k k φ ω ∂(P_k k)) * (∫ ω, X_k k Δk ω ∂(P_k k)) := by rw [hp_eq, hm_eq]
    -- Cauchy–Schwarz: (covPk k φ Δk)² ≤ covPk k φ φ * covPk k Δk Δk ≤ M_var * E[X_k Δk²]
    have hcs_sq : (covPk k φ Δk) ^ 2 ≤ covPk k φ φ * ∫ ω, (X_k k Δk ω) ^ 2 ∂(P_k k) := by
      let μ1 := ∫ ω, X_k k φ ω ∂(P_k k)
      let μ2 := ∫ ω, X_k k Δk ω ∂(P_k k)
      have hI1 := (hL2_Pk φ hφ_test).integrable one_le_two
      have hI2 := (hL2_Pk Δk hΔk_test).integrable one_le_two
      have hI11 := (hL2_Pk φ hφ_test).integrable_mul (hL2_Pk φ hφ_test)
      have hI22 := (hL2_Pk Δk hΔk_test).integrable_mul (hL2_Pk Δk hΔk_test)
      have hI12 := (hL2_Pk φ hφ_test).integrable_mul (hL2_Pk Δk hΔk_test)
      have hc12 : covPk k φ Δk = ∫ ω, (X_k k φ ω - μ1) * (X_k k Δk ω - μ2) ∂(P_k k) :=
        (integral_cov_eq_centered (P_k k) (X_k k φ) (X_k k Δk)
          (hL2_Pk φ hφ_test) (hL2_Pk Δk hΔk_test)).symm
      have hv1 : covPk k φ φ = ∫ ω, (X_k k φ ω - μ1) ^ 2 ∂(P_k k) :=
        (integral_var_eq_centered (P_k k) (X_k k φ) (hL2_Pk φ hφ_test)).symm
      have hv2 : covPk k Δk Δk = ∫ ω, (X_k k Δk ω - μ2) ^ 2 ∂(P_k k) :=
        (integral_var_eq_centered (P_k k) (X_k k Δk) (hL2_Pk Δk hΔk_test)).symm
      have hv2_le : covPk k Δk Δk ≤ ∫ ω, (X_k k Δk ω) ^ 2 ∂(P_k k) := by
        dsimp only [covPk]
        have hsq_eq : (fun ω => X_k k Δk ω * X_k k Δk ω) = fun ω => (X_k k Δk ω) ^ 2 := by
          funext ω; ring
        rw [hsq_eq]
        nlinarith [sq_nonneg (∫ ω, X_k k Δk ω ∂(P_k k))]
      have hA_int : MeasureTheory.Integrable (fun ω => (X_k k φ ω - μ1) ^ 2) (P_k k) := by
        have hm := (hL2_Pk φ hφ_test).sub (MeasureTheory.memLp_const μ1)
        simpa [Real.norm_eq_abs, sq_abs] using
          (MeasureTheory.memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      have hB_int : MeasureTheory.Integrable (fun ω => (X_k k Δk ω - μ2) ^ 2) (P_k k) := by
        have hm := (hL2_Pk Δk hΔk_test).sub (MeasureTheory.memLp_const μ2)
        simpa [Real.norm_eq_abs, sq_abs] using
          (MeasureTheory.memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      have hAB_int : MeasureTheory.Integrable (fun ω => (X_k k φ ω - μ1) * (X_k k Δk ω - μ2)) (P_k k) :=
        ((hL2_Pk φ hφ_test).sub (MeasureTheory.memLp_const μ1)).integrable_mul
          ((hL2_Pk Δk hΔk_test).sub (MeasureTheory.memLp_const μ2))
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (covPk k φ φ) + 2 * t * (covPk k φ Δk) + covPk k Δk Δk := by
        intro t
        have hnn : 0 ≤ ∫ ω, (t * (X_k k φ ω - μ1) + (X_k k Δk ω - μ2)) ^ 2 ∂(P_k k) :=
          MeasureTheory.integral_nonneg fun _ => sq_nonneg _
        have h1 : MeasureTheory.Integrable
            (fun ω => t ^ 2 * (X_k k φ ω - μ1) ^ 2 + (2 * t) * ((X_k k φ ω - μ1) * (X_k k Δk ω - μ2))) (P_k k) :=
          (hA_int.const_mul (t ^ 2)).add (hAB_int.const_mul (2 * t))
        have hexp : (fun ω => (t * (X_k k φ ω - μ1) + (X_k k Δk ω - μ2)) ^ 2) =
            fun ω => (t ^ 2 * (X_k k φ ω - μ1) ^ 2 + (2 * t) * ((X_k k φ ω - μ1) * (X_k k Δk ω - μ2))) +
              (X_k k Δk ω - μ2) ^ 2 := by funext ω; ring
        rw [hexp, MeasureTheory.integral_add h1 hB_int,
          MeasureTheory.integral_add (hA_int.const_mul (t ^ 2)) (hAB_int.const_mul (2 * t)),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ← hv1, ← hc12, ← hv2] at hnn
        linarith
      have hv1_nn : 0 ≤ covPk k φ φ := by rw [hv1]; exact MeasureTheory.integral_nonneg fun _ => sq_nonneg _
      have hv2_nn : 0 ≤ covPk k Δk Δk := by rw [hv2]; exact MeasureTheory.integral_nonneg fun _ => sq_nonneg _
      have hdisc : (covPk k φ Δk) ^ 2 ≤ covPk k φ φ * covPk k Δk Δk := by
        by_cases hv1_0 : covPk k φ φ = 0
        · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * covPk k φ Δk + covPk k Δk Δk := fun t => by
            have := hquad t; rw [hv1_0] at this; linarith
          have h0 : covPk k φ Δk = 0 := by
            by_contra hne
            have h := hlin (-(covPk k Δk Δk + 1) / (2 * covPk k φ Δk))
            have hmul : 2 * (-(covPk k Δk Δk + 1) / (2 * covPk k φ Δk)) * covPk k φ Δk =
                -(covPk k Δk Δk + 1) := by field_simp [hne]
            linarith
          rw [h0, hv1_0]; simp
        · have hv1_pos : 0 < covPk k φ φ := lt_of_le_of_ne hv1_nn (Ne.symm hv1_0)
          have h := hquad (-covPk k φ Δk / covPk k φ φ)
          have hmul : (-covPk k φ Δk / covPk k φ φ) ^ 2 * covPk k φ φ +
              2 * (-covPk k φ Δk / covPk k φ φ) * covPk k φ Δk + covPk k Δk Δk =
              (covPk k φ φ * covPk k Δk Δk - (covPk k φ Δk) ^ 2) / covPk k φ φ := by
            field_simp [ne_of_gt hv1_pos]; ring
          rw [hmul, div_nonneg_iff] at h
          rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
          · linarith
          · linarith
      exact hdisc.trans (mul_le_mul_of_nonneg_left hv2_le hv1_nn)
    rw [Real.dist_eq, sub_zero, hcov_diff_eq]
    have hη_sq : η ^ 2 = ε ^ 2 / (M_var * Cfac) :=
      Real.sq_sqrt (le_of_lt (div_pos (sq_pos_of_pos hε) (mul_pos hMvar_pos hCfac_pos)))
    have hsq_lt : (covPk k φ Δk) ^ 2 < ε ^ 2 := by
      calc (covPk k φ Δk) ^ 2
          ≤ covPk k φ φ * ∫ ω, (X_k k Δk ω) ^ 2 ∂(P_k k) := hcs_sq
        _ ≤ M_var * (C_K3 * (27 * (B : ℝ) ^ 3 + (27 * (B : ℝ) ^ 3) ^ 2) * η ^ 2) :=
            mul_le_mul (hvar_bdd k hk_var) hΔk_L2
              (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (le_of_lt hMvar_pos)
        _ < M_var * (Cfac * η ^ 2) := by
            have h1 : C_K3 * (27 * (B : ℝ) ^ 3 + (27 * (B : ℝ) ^ 3) ^ 2) < Cfac := by
              dsimp only [Cfac]; linarith
            exact mul_lt_mul_of_pos_left
              (mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hη_pos)) hMvar_pos
        _ = ε ^ 2 := by
            rw [hη_sq]
            have hne : M_var * Cfac ≠ 0 := ne_of_gt (mul_pos hMvar_pos hCfac_pos)
            field_simp [hne]
    rw [← sq_abs] at hsq_lt
    nlinarith [abs_nonneg (covPk k φ Δk), hε]
  -- Assemble the final existential witness (H_OS, ι, S, m)!
  refine ⟨H_OS, hNorm, hInner, hComp, ι, S, m, ?_, ?_, hHelper10_c, hHelper10_b⟩
  · -- (1) Concrete OS–GNS Hilbert space, density, linearity, inner product, and semigroup
    refine ⟨?_, hbounded_dense, ?_, ?_, ?_, ?_, ?_, hS_zero, hS_add, hS_symm, hS_contr, hS_nonneg,
      hS_strong_cont⟩
    · rw [hι_image]; exact hι_dense.closure_eq
    · rw [hι_eq (fun _ => (0 : ℂ)) (h𝒜_const 0)]
      exact map_zero ι_sub
    · intro G hG H hH
      rw [hι_eq _ (h𝒜_add G hG H hH), hι_eq G hG, hι_eq H hH]
      exact map_add ι_sub ⟨G, hG⟩ ⟨H, hH⟩
    · intro c G hG
      have hcm : (fun ω => (c : ℂ) * G ω) ∈ 𝒜_cyl := h𝒜_smul (c : ℂ) G hG
      rw [hι_eq _ hcm, hι_eq G hG]
      have heq : (⟨fun ω => (c : ℂ) * G ω, hcm⟩ : ↥A_sub) = c • ⟨G, hG⟩ := by
        ext ω; simp [Complex.real_smul]
      rw [heq, map_smul]
    · intro G hG H hH
      rw [hι_eq G hG, hι_eq H hH, hι_inner]
    · intro t ht G hG
      rw [hι_eq G hG, hS_intertwine t ht ⟨G, hG⟩, hι_eq _ (h𝒜_shift t ht G hG)]
      congr 1
      ext ω; simp [T_R, max_eq_left ht]
  · -- (2) Sharp mass gap 0 < m < ∞, attainment, vacuum plane uniqueness, linear equality
    refine ⟨hm_pos, hBdd_centered, rfl, hm_attained, hinv_unique, ?_, ?_⟩
    · change BddAbove R_linear; rw [hR_eq]; exact hBdd_centered
    · change sSup R_linear = m; rw [hR_eq]

end IsingStableParticles.Proofs

