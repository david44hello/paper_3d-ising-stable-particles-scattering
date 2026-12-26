-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-!
# Connector E: Section 3 `(J1)` + Theorem 3.1 (`h22`) → Section 4 closure `#139` Premises `(I1)`, `(I2)`, `(I4)`

Standalone bridge (`0` new `Defs`, `parts=3`) connecting Section 3 Closing (`h22`, `773e4e5d`)
directly to Section 4 closure `#139` (`sec4_groups3_and_4_closed_from_gibbs_huang_and_thm31`):
1. **`(I1)`:** Finite-cube Markov factorization on `Q_r(x) ⊆ Q_n(0)` (`r ≥ 1`, no bond crosses
 from `cubeInt x r` to `Q_n(0) \ Q_r(x)`) + `(J1)` free-cube exhaustion → Gibbs DLR ratio on
 every `Q_r(x)`.
2. **`(I2)`:** Reindexing `freeCubeModel k (n + n0)` along the canonical bijection
 `(↥B_fin ⊕ ↥U_fin ⊕ ↥(Q_{n+n0}(0) \ (B_fin ∪ U_fin))) ≃ ↥(Q_{n+n0}(0))` → converging
 finite-volume ferromagnetic Ising joint marginals on `B_fin ⊕ U_fin ⊕ Ext n`.
3. **`(I4)`:** Specializing `h22` Theorem 3.1 to `b = 1` (`⌈1 · R⌉ = R` and
 `MeasurableSpace.measurableSet_generateFrom`).
-/

private lemma measurableSet_finset_cylinder {S : Finset (ℤ × ℤ × ℤ)}
    (τ : SpinConfig ↥S) :
    @MeasurableSet ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi
      {σ : (ℤ × ℤ × ℤ) → Bool | ∀ v : ↥S, σ v.1 = τ v} := by
  have heq : {σ : (ℤ × ℤ × ℤ) → Bool | ∀ v : ↥S, σ v.1 = τ v} =
      ⋂ v : ↥S, (fun σ : (ℤ × ℤ × ℤ) → Bool => σ v.1) ⁻¹' {τ v} := by
    ext σ; simp
  rw [heq]
  refine MeasurableSet.iInter fun v => ?_
  exact (measurable_pi_apply v.1) (MeasurableSet.singleton (τ v))

private lemma finiteIsing_equiv_prob {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (M : FiniteIsingModel W) (e : V ≃ W) :
    let M' : FiniteIsingModel V :=
      { J := fun u v => M.J (e u) (e v)
        J_symm := fun u v => M.J_symm (e u) (e v)
        J_nonneg := fun u v => M.J_nonneg (e u) (e v)
        J_diag := fun u => M.J_diag (e u)
        h := fun u => M.h (e u) }
    (∀ σ : SpinConfig W, M'.hamiltonian (fun u => σ (e u)) = M.hamiltonian σ) ∧
    (∀ σ : SpinConfig W, M'.prob (fun u => σ (e u)) = M.prob σ) := by
  intro M'
  have hham : ∀ σ : SpinConfig W, M'.hamiltonian (fun u => σ (e u)) = M.hamiltonian σ := by
    intro σ
    unfold FiniteIsingModel.hamiltonian
    congr 1
    · congr 1
      refine Fintype.sum_equiv e _ _ fun u => ?_
      exact Fintype.sum_equiv e _ _ fun v => rfl
    · exact Fintype.sum_equiv e _ _ fun u => rfl
  have hwt : ∀ σ : SpinConfig W, M'.weight (fun u => σ (e u)) = M.weight σ := fun σ => by
    unfold FiniteIsingModel.weight; rw [hham σ]
  have hpart : M'.partFn = M.partFn := by
    unfold FiniteIsingModel.partFn
    let eCfg : SpinConfig W ≃ SpinConfig V :=
      { toFun := fun σ u => σ (e u)
        invFun := fun τ w => τ (e.symm w)
        left_inv := fun σ => funext fun w => by simp
        right_inv := fun τ => funext fun u => by simp }
    exact (Fintype.sum_equiv eCfg _ _ fun σ => (hwt σ).symm).symm
  refine ⟨hham, fun σ => ?_⟩
  unfold FiniteIsingModel.prob
  rw [hwt σ, hpart]

/-- Connector E (`sec4_connectorE_J1_and_thm31_to_I1_I2_I4_proof`): bridges `(J1)` + Section 3 Closing (`h22`) directly into `(I1)`, `(I2)`, and `(I4)` of
Section 4 closure `#139`. -/
theorem sec4_connectorE_J1_and_thm31_to_I1_I2_I4_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (hm : 0 < m)
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [∀ k : ℕ, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    -- `(J1)` positive finite marginals & free-cube exhaustion `M_{k,n} → μ_k` (exact text of Section 3 Closing)
    (hJ1_pos_and_exhaust :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let freeCubeModel : ℕ → ∀ (n : ℕ), FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun k _ =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
            then seq.β k else 0
          h := fun _ => seq.h k
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        0 < (μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
        ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
          ∀ (τ : SpinConfig ↥S),
            Filter.Tendsto (fun n =>
              if hS : S ⊆ cubePts (0, 0, 0) n then
                ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                    ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                  (freeCubeModel k n).prob σ
              else 0)
              Filter.atTop
              (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))))
    -- Theorem 3.1 conclusion of `h22` (`Wave10Group2Closing`)
    (hThm31_g2 :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
          Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
      let EventB_b : ℝ → ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun b R x =>
        {A | ∃ Af : Finset (SpinConfig ↥(cubePts x (Nat.ceil (b * (R : ℝ))))),
          A = {σ | (fun v : ↥(cubePts x (Nat.ceil (b * (R : ℝ)))) => σ v.1) ∈ Af}}
      let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
        {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
          (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
            ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
          D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
      ∀ (b ν : ℝ), 0 < b → 0 < ν → ν < m →
        ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
          ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
            ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
              A ∈ EventB_b b (seq.R k) x →
              @MeasurableSet ((ℤ × ℤ × ℤ) → Bool)
                (MeasurableSpace.generateFrom (FinCylU_Z3 (seq.R k) d x)) D →
              0 < (μ k A).toReal → 0 < (μ k D).toReal →
              0 < (μ k (A ∩ D)).toReal ∧
              |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
                C * Real.exp (-ν * d)) :
    -- Conclusions: exact `(I1)`, `(I2)`, and `(I4)` of Section 4 closure `#139`!
    -- (I1) Gibbs DLR equation on every cube `Q_r(x)` (`r ≥ 1`)
    (let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
       Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
         Finset.Icc (x.2.2 - r) (x.2.2 + r)
     let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
       (cubePts x r).filter (fun y =>
         |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
     let cubeInt : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
       (cubePts x r).filter (fun y =>
         |y.1 - x.1| < (r : ℤ) ∧ |y.2.1 - x.2.1| < (r : ℤ) ∧ |y.2.2 - x.2.2| < (r : ℤ))
     let freeCubeModel : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ),
         FiniteIsingModel ↥(cubePts x r) := fun k _ _ =>
       { J := fun u v =>
           if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
           then seq.β k else 0
         h := fun _ => seq.h k
         J_symm := fun u v =>
           congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b)
               (congrArg₂ (fun a b : ℤ => a + b)
                 (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
               (abs_sub_comm u.1.2.2 v.1.2.2))
         J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
         J_diag := fun u =>
           (congrArg (fun n : ℤ => if n = 1 then seq.β k else 0)
             (congrArg₂ (fun a b : ℤ => a + b)
               (congrArg₂ (fun a b : ℤ => a + b)
                 ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                 ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
               ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
             (ite_eq_right_iff.mpr fun h => absurd h zero_ne_one) }
     ∀ (k : ℕ) (x : ℤ × ℤ × ℤ) (r : ℕ), 1 ≤ r →
       ∀ (b : SpinConfig ↥(cubeFaces x r)) (E_set : Finset (SpinConfig ↥(cubeInt x r))),
         0 < (μ k {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal ∧
         (μ k ({σ | (fun v : ↥(cubeInt x r) => σ v.1) ∈ E_set} ∩
               {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v})).toReal /
           (μ k {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal =
         (freeCubeModel k x r).condExpect
           ((Finset.univ : Finset ↥(cubePts x r)).filter (fun u => u.1 ∈ cubeFaces x r))
           (fun u => b ⟨u.1, (Finset.mem_filter.mp u.2).2⟩)
           (fun τ => if (fun v : ↥(cubeInt x r) =>
             τ ⟨v.1, (Finset.mem_filter.mp v.2).1⟩) ∈ E_set then (1 : ℝ) else 0)) ∧
    -- (I2) Finite-volume ferromagnetic Ising marginals on `↥B_fin ⊕ ↥U_fin ⊕ Ext n`
    (∀ (k : ℕ) (B_fin U_fin : Finset (ℤ × ℤ × ℤ)), Disjoint B_fin U_fin →
      (∀ (i : SpinConfig ↥B_fin) (j : SpinConfig ↥U_fin),
        0 < (μ k {σ | (∀ v : ↥B_fin, σ v.1 = i v) ∧ (∀ v : ↥U_fin, σ v.1 = j v)}).toReal) ∧
      ∃ (Ext : ℕ → Type) (_ : ∀ n, Fintype (Ext n)) (_ : ∀ n, DecidableEq (Ext n))
        (M_n : ∀ n, FiniteIsingModel (↥B_fin ⊕ ↥U_fin ⊕ Ext n)),
        ∀ (i : SpinConfig ↥B_fin) (j : SpinConfig ↥U_fin),
          Filter.Tendsto (fun n =>
            let B_s : Finset (↥B_fin ⊕ ↥U_fin ⊕ Ext n) :=
              Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
            let U_s : Finset (↥B_fin ⊕ ↥U_fin ⊕ Ext n) :=
              Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
                Sum.inr_injective.comp Sum.inl_injective⟩
            let i_s : SpinConfig B_s := fun v => Sum.elim i (fun _ => false) v.1
            let j_s : SpinConfig U_s := fun v =>
              Sum.elim (fun _ => false) (Sum.elim j (fun _ => false)) v.1
            (M_n n).jointMarginalProb B_s U_s i_s j_s)
            Filter.atTop
            (nhds ((μ k {σ | (∀ v : ↥B_fin, σ v.1 = i v) ∧
              (∀ v : ↥U_fin, σ v.1 = j v)}).toReal))) ∧
    -- (I4) Printed Theorem 3.1 at `b = 1` on `EventB_Z3` and `FinCylU_Z3`
    (let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
       Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
         Finset.Icc (x.2.2 - r) (x.2.2 + r)
     let EventB_Z3 : ℕ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R x =>
       {A | ∃ Af : Finset (SpinConfig ↥(cubePts x R)),
         A = {σ | (fun v : ↥(cubePts x R) => σ v.1) ∈ Af}}
     let FinCylU_Z3 : ℕ → ℝ → (ℤ × ℤ × ℤ) → Set (Set ((ℤ × ℤ × ℤ) → Bool)) := fun R d x =>
       {D | ∃ (U : Finset (ℤ × ℤ × ℤ)) (Df : Finset (SpinConfig ↥U)),
         (∀ y ∈ U, (d * (R : ℝ)) ^ 2 ≤ ((y.1 - x.1 : ℤ) : ℝ) ^ 2 +
           ((y.2.1 - x.2.1 : ℤ) : ℝ) ^ 2 + ((y.2.2 - x.2.2 : ℤ) : ℝ) ^ 2) ∧
         D = {σ | (fun v : ↥U => σ v.1) ∈ Df}}
     ∀ ν : ℝ, 0 < ν → ν < m →
       ∃ (C : ℝ) (k0 : ℕ) (d0 : ℝ), 0 < C ∧ 1 ≤ d0 ∧
         ∀ (k : ℕ) (d : ℝ), k0 ≤ k → d0 ≤ d →
           ∀ (x : ℤ × ℤ × ℤ) (A D : Set ((ℤ × ℤ × ℤ) → Bool)),
             A ∈ EventB_Z3 (seq.R k) x → D ∈ FinCylU_Z3 (seq.R k) d x →
             0 < (μ k A).toReal → 0 < (μ k D).toReal →
             0 < (μ k (A ∩ D)).toReal ∧
             |Real.log ((μ k (A ∩ D)).toReal / ((μ k A).toReal * (μ k D).toReal))| ≤
               C * Real.exp (-ν * d)) := by
  have _ := hm
  rcases hJ1_pos_and_exhaust with ⟨hJ1_pos, hJ1_exhaust⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Clause 1: (I1) Gibbs DLR equation on every cube `Q_r(x)` (`r ≥ 1`)
    intro cubePts cubeFaces cubeInt freeCubeModel k x r _hr b E_set
    have hb_pos : 0 < (μ k {σ | ∀ v : ↥(cubeFaces x r), σ v.1 = b v}).toReal :=
      hJ1_pos k (cubeFaces x r) b
    refine ⟨hb_pos, ?_⟩
    let Q := cubePts x r
    let F := cubeFaces x r
    let I := cubeInt x r
    have hIF_disj : Disjoint I F := by
      rw [Finset.disjoint_left]
      intro y hyI hyF
      have h1 := (Finset.mem_filter.mp hyI).2
      have h2 := (Finset.mem_filter.mp hyF).2
      omega
    have hQ_part : ∀ y ∈ Q, y ∈ I ∨ y ∈ F := by
      intro y hy
      have hmem : (x.1 - r ≤ y.1 ∧ y.1 ≤ x.1 + r) ∧
          (x.2.1 - r ≤ y.2.1 ∧ y.2.1 ≤ x.2.1 + r) ∧
          (x.2.2 - r ≤ y.2.2 ∧ y.2.2 ≤ x.2.2 + r) := by
        simpa [Q, cubePts, Finset.mem_product, Finset.mem_Icc] using hy
      by_cases hlt : |y.1 - x.1| < (r : ℤ) ∧ |y.2.1 - x.2.1| < (r : ℤ) ∧ |y.2.2 - x.2.2| < (r : ℤ)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hy, hlt⟩)
      · refine Or.inr (Finset.mem_filter.mpr ⟨hy, ?_⟩)
        rcases abs_cases (y.1 - x.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases abs_cases (y.2.1 - x.2.1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rcases abs_cases (y.2.2 - x.2.2) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
    let glueQ : SpinConfig ↥I → SpinConfig ↥Q := fun a v =>
      if hv : v.1 ∈ I then a ⟨v.1, hv⟩
      else b ⟨v.1, (hQ_part v.1 v.2).resolve_left hv⟩
    have hglueQ_I : ∀ a (v : ↥I), glueQ a ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ = a v := by
      intro a v; simp [glueQ, v.2]
    have hglueQ_F : ∀ a (v : ↥F), glueQ a ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ = b v := by
      intro a v
      have hnot : v.1 ∉ I := Finset.disjoint_right.mp hIF_disj v.2
      simp [glueQ, hnot]
    have hglueQ_inj : Function.Injective glueQ := by
      intro a₁ a₂ h
      funext v
      have := congrFun h ⟨v.1, (Finset.mem_filter.mp v.2).1⟩
      rwa [hglueQ_I, hglueQ_I] at this
    -- Express both μ k probabilities as finite sums of Q-cylinder probabilities
    have hmeas_union : ∀ (S_sub : Finset (SpinConfig ↥I)),
        (μ k ({σ | (fun v : ↥I => σ v.1) ∈ S_sub} ∩ {σ | ∀ v : ↥F, σ v.1 = b v})).toReal =
          ∑ a ∈ S_sub, (μ k {σ | ∀ v : ↥Q, σ v.1 = glueQ a v}).toReal := by
      intro S_sub
      have hset : ({σ : (ℤ × ℤ × ℤ) → Bool | (fun v : ↥I => σ v.1) ∈ S_sub} ∩
            {σ | ∀ v : ↥F, σ v.1 = b v}) =
          ⋃ a ∈ S_sub, {σ | ∀ v : ↥Q, σ v.1 = glueQ a v} := by
        ext σ
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · rintro ⟨ha, hb⟩
          refine ⟨fun v => σ v.1, ha, fun v => ?_⟩
          by_cases hv : v.1 ∈ I
          · simp [glueQ, hv]
          · have hvF : v.1 ∈ F := (hQ_part v.1 v.2).resolve_left hv
            simp only [glueQ, hv, ↓reduceDIte]
            exact hb ⟨v.1, hvF⟩
        · rintro ⟨a, ha, hσ⟩
          refine ⟨?_, fun v => ?_⟩
          · have heq : (fun v : ↥I => σ v.1) = a := funext fun v => by
              have := hσ ⟨v.1, (Finset.mem_filter.mp v.2).1⟩
              rwa [hglueQ_I] at this
            rwa [heq]
          · have := hσ ⟨v.1, (Finset.mem_filter.mp v.2).1⟩
            rwa [hglueQ_F] at this
      rw [hset, MeasureTheory.measure_biUnion_finset]
      · rw [ENNReal.toReal_sum fun a _ => MeasureTheory.measure_ne_top (μ k) _]
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        intro σ h1 h2
        apply hne
        apply hglueQ_inj
        funext v
        exact (h1 v).symm.trans (h2 v)
      · intro a _; exact measurableSet_finset_cylinder (glueQ a)
    have hnum_eq := hmeas_union E_set
    have hden_eq : (μ k {σ | ∀ v : ↥F, σ v.1 = b v}).toReal =
        ∑ a : SpinConfig ↥I, (μ k {σ | ∀ v : ↥Q, σ v.1 = glueQ a v}).toReal := by
      have h := hmeas_union (Finset.univ : Finset (SpinConfig ↥I))
      simpa using h
    -- Express RHS `condExpect` directly in terms of `glueQ a` weights
    let F_Q : Finset ↥Q := (Finset.univ : Finset ↥Q).filter (fun u => u.1 ∈ F)
    let b_Q : SpinConfig F_Q := fun u => b ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
    let M_Q : FiniteIsingModel ↥Q := freeCubeModel k x r
    have hpin_bij : ∀ (g : SpinConfig ↥Q → ℝ),
        (∑ τ ∈ pinConfigs F_Q b_Q, g τ) = ∑ a : SpinConfig ↥I, g (glueQ a) := by
      intro g
      symm
      refine Finset.sum_bij (fun a _ => glueQ a) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a _
        simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
        intro u
        have huF : u.1.1 ∈ F := (Finset.mem_filter.mp u.2).2
        have hnot : u.1.1 ∉ I := Finset.disjoint_right.mp hIF_disj huF
        simp [glueQ, hnot, b_Q]
      · intro a₁ _ a₂ _ h; exact hglueQ_inj h
      · intro τ hτ
        have hτF := (Finset.mem_filter.mp hτ).2
        refine ⟨fun v => τ ⟨v.1, (Finset.mem_filter.mp v.2).1⟩, Finset.mem_univ _, ?_⟩
        funext u
        by_cases huI : u.1 ∈ I
        · simp [glueQ, huI]
        · have huF : u.1 ∈ F := (hQ_part u.1 u.2).resolve_left huI
          simp only [glueQ, huI, ↓reduceDIte]
          exact (hτF ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huF⟩⟩).symm
    have hrhs_eq : M_Q.condExpect F_Q b_Q
          (fun τ => if (fun v : ↥I => τ ⟨v.1, (Finset.mem_filter.mp v.2).1⟩) ∈ E_set then 1 else 0) =
        (∑ a ∈ E_set, M_Q.weight (glueQ a)) / (∑ a : SpinConfig ↥I, M_Q.weight (glueQ a)) := by
      unfold FiniteIsingModel.condExpect
      rw [hpin_bij (fun τ => M_Q.weight τ *
        (if (fun v : ↥I => τ ⟨v.1, (Finset.mem_filter.mp v.2).1⟩) ∈ E_set then (1 : ℝ) else 0)),
        hpin_bij M_Q.weight]
      congr 1
      have hite : ∀ a : SpinConfig ↥I,
          M_Q.weight (glueQ a) *
            (if (fun v : ↥I => glueQ a ⟨v.1, (Finset.mem_filter.mp v.2).1⟩) ∈ E_set then (1 : ℝ) else 0) =
          if a ∈ E_set then M_Q.weight (glueQ a) else 0 := by
        intro a
        have heq : (fun v : ↥I => glueQ a ⟨v.1, (Finset.mem_filter.mp v.2).1⟩) = a :=
          funext fun v => hglueQ_I a v
        rw [heq]; split_ifs <;> ring
      simp_rw [hite]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    -- Finite-volume Markov ratio equality for every n ≥ n0
    rcases hJ1_exhaust k Q with ⟨n0, hn0_sub, hn0_lim⟩
    let M0 : ∀ n : ℕ, FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun n =>
      freeCubeModel k (0, 0, 0) n
    let P_n : ℕ → SpinConfig ↥I → ℝ := fun n a =>
      if hS : Q ⊆ cubePts (0, 0, 0) n then
        ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
            ∀ v : ↥Q, σ ⟨v.1, hS v.2⟩ = glueQ a v), (M0 n).prob σ
      else 0
    have hPn_lim : ∀ a : SpinConfig ↥I,
        Filter.Tendsto (fun n => P_n n a) Filter.atTop
          (nhds ((μ k {σ | ∀ v : ↥Q, σ v.1 = glueQ a v}).toReal)) := fun a => by
      have h := hn0_lim (glueQ a)
      exact h
    have hratio_const : ∀ n ≥ n0,
        (∑ a ∈ E_set, P_n n a) / (∑ a : SpinConfig ↥I, P_n n a) =
        (∑ a ∈ E_set, M_Q.weight (glueQ a)) / (∑ a : SpinConfig ↥I, M_Q.weight (glueQ a)) := by
      intro n hn
      have hQ : Q ⊆ cubePts (0, 0, 0) n := hn0_sub n hn
      let Λ := cubePts (0, 0, 0) n
      let Ext := Λ \ Q
      -- Bijection between extensions of `glueQ a` on `Λ` and `SpinConfig ↥Ext`
      let extCfg : SpinConfig ↥I → SpinConfig ↥Ext → SpinConfig ↥Λ := fun a η u =>
        if hu : u.1 ∈ Q then glueQ a ⟨u.1, hu⟩
        else η ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩
      have hext_sum : ∀ (a : SpinConfig ↥I) (f : SpinConfig ↥Λ → ℝ),
          (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥Λ =>
              ∀ v : ↥Q, σ ⟨v.1, hQ v.2⟩ = glueQ a v), f σ) =
          ∑ η : SpinConfig ↥Ext, f (extCfg a η) := by
        intro a f
        symm
        refine Finset.sum_bij (fun η _ => extCfg a η) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro η _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro v; simp [extCfg, v.2]
        · intro η₁ _ η₂ _ h
          funext u
          have huQ : u.1 ∉ Q := (Finset.mem_sdiff.mp u.2).2
          have huΛ : u.1 ∈ Λ := (Finset.mem_sdiff.mp u.2).1
          have := congrFun h ⟨u.1, huΛ⟩
          simpa [extCfg, huQ] using this
        · intro σ hσ
          have hσQ := (Finset.mem_filter.mp hσ).2
          refine ⟨fun u => σ ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩, Finset.mem_univ _, ?_⟩
          funext u
          by_cases huQ : u.1 ∈ Q
          · simp only [extCfg, huQ, ↓reduceDIte]
            exact (hσQ ⟨u.1, huQ⟩).symm
          · simp [extCfg, huQ]
      -- Hamiltonian difference `M0 n (extCfg a η) - M_Q (glueQ a)` is independent of `a`!
      have hno_bond : ∀ (u v : ↥Λ), u.1 ∈ I → v.1 ∉ Q → (M0 n).J u v = 0 := by
        intro u v huI hvQ
        have hI_lt : |u.1.1 - x.1| < (r : ℤ) ∧ |u.1.2.1 - x.2.1| < (r : ℤ) ∧
            |u.1.2.2 - x.2.2| < (r : ℤ) := (Finset.mem_filter.mp huI).2
        have hv_out : (r : ℤ) < |v.1.1 - x.1| ∨ (r : ℤ) < |v.1.2.1 - x.2.1| ∨
            (r : ℤ) < |v.1.2.2 - x.2.2| := by
          by_contra hall
          push Not at hall
          apply hvQ
          simp only [Q, cubePts, Finset.mem_product, Finset.mem_Icc]
          rcases abs_cases (v.1.1 - x.1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases abs_cases (v.1.2.1 - x.2.1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases abs_cases (v.1.2.2 - x.2.2) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        change (if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
          then seq.β k else 0) = 0
        have hge2 : 2 ≤ |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| := by
          have htri : ∀ a b c : ℤ, |b - c| - |a - c| ≤ |a - b| := fun a b c => by
            have := abs_sub_abs_le_abs_sub (b - c) (a - c)
            rw [show b - c - (a - c) = -(a - b) by ring, abs_neg] at this
            exact this
          rcases hv_out with h1 | h2 | h3
          · linarith [htri u.1.1 v.1.1 x.1, abs_nonneg (u.1.2.1 - v.1.2.1), abs_nonneg (u.1.2.2 - v.1.2.2), hI_lt.1, h1]
          · linarith [htri u.1.2.1 v.1.2.1 x.2.1, abs_nonneg (u.1.1 - v.1.1), abs_nonneg (u.1.2.2 - v.1.2.2), hI_lt.2.1, h2]
          · linarith [htri u.1.2.2 v.1.2.2 x.2.2, abs_nonneg (u.1.1 - v.1.1), abs_nonneg (u.1.2.1 - v.1.2.1), hI_lt.2.2, h3]
        exact ite_eq_right_iff.mpr fun h1 => by omega
      -- Express `M0 n.hamiltonian (extCfg a η) = M_Q.hamiltonian (glueQ a) + H_rest η`
      let a0 : SpinConfig ↥I := fun _ => false
      let H_rest : SpinConfig ↥Ext → ℝ := fun η =>
        (M0 n).hamiltonian (extCfg a0 η) - M_Q.hamiltonian (glueQ a0)
      have hham_diff : ∀ (a : SpinConfig ↥I) (η : SpinConfig ↥Ext),
          (M0 n).hamiltonian (extCfg a η) = M_Q.hamiltonian (glueQ a) + H_rest η := by
        intro a η
        suffices hdiff : (M0 n).hamiltonian (extCfg a η) - M_Q.hamiltonian (glueQ a) =
            (M0 n).hamiltonian (extCfg a0 η) - M_Q.hamiltonian (glueQ a0) by
          dsimp only [H_rest]; linarith
        -- Split sums over Λ into Q_sub (= {u : u.1 ∈ Q}) and E_sub (= {u : u.1 ∉ Q})
        let Q_sub : Finset ↥Λ := Finset.univ.filter (fun u : ↥Λ => u.1 ∈ Q)
        let E_sub : Finset ↥Λ := Finset.univ.filter (fun u : ↥Λ => u.1 ∉ Q)
        have hQE_split : ∀ (g : ↥Λ → ℝ),
            (∑ u : ↥Λ, g u) = (∑ u ∈ Q_sub, g u) + (∑ u ∈ E_sub, g u) := by
          intro g
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : ↥Λ => u.1 ∈ Q) g]
        have hQ_bij : ∀ (g : ↥Λ → ℝ),
            (∑ u ∈ Q_sub, g u) = ∑ u : ↥Q, g ⟨u.1, hQ u.2⟩ := by
          intro g
          symm
          refine Finset.sum_bij (fun u _ => ⟨u.1, hQ u.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
          · intro u₁ _ u₂ _ h; exact Subtype.ext (congrArg (Subtype.val : ↥Λ → ℤ × ℤ × ℤ) h)
          · intro v hv; exact ⟨⟨v.1, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        -- For every a', (M0 n).hamiltonian (extCfg a' η) - M_Q.hamiltonian (glueQ a') equals
        -- the sum over (E_sub × E_sub), (Q_sub × E_sub), (E_sub × Q_sub), and field on E_sub,
        -- NONE of which depend on a' (since on Q_sub × E_sub only F sites have nonzero coupling)!
        have hexact : ∀ (a' : SpinConfig ↥I),
            (M0 n).hamiltonian (extCfg a' η) - M_Q.hamiltonian (glueQ a') =
              (1 / 2 : ℝ) * (∑ u ∈ Q_sub, ∑ v ∈ E_sub,
                (M0 n).J u v * spinVal (extCfg a0 η u) * spinVal (extCfg a0 η v)) +
              (1 / 2 : ℝ) * (∑ u ∈ E_sub, ∑ v ∈ Q_sub,
                (M0 n).J u v * spinVal (extCfg a0 η u) * spinVal (extCfg a0 η v)) +
              (1 / 2 : ℝ) * (∑ u ∈ E_sub, ∑ v ∈ E_sub,
                (M0 n).J u v * spinVal (extCfg a0 η u) * spinVal (extCfg a0 η v)) +
              (∑ u ∈ E_sub, (M0 n).h u * spinVal (extCfg a0 η u)) := by
          intro a'
          have hext_E : ∀ u ∈ E_sub, extCfg a' η u = extCfg a0 η u := by
            intro u hu
            have hnot : u.1 ∉ Q := (Finset.mem_filter.mp hu).2
            simp [extCfg, hnot]
          have hQE_indep : ∀ u ∈ Q_sub, ∀ v ∈ E_sub,
              (M0 n).J u v * spinVal (extCfg a' η u) * spinVal (extCfg a' η v) =
              (M0 n).J u v * spinVal (extCfg a0 η u) * spinVal (extCfg a0 η v) := by
            intro u hu v hv
            have hvQ : v.1 ∉ Q := (Finset.mem_filter.mp hv).2
            by_cases huI : u.1 ∈ I
            · rw [hno_bond u v huI hvQ]; ring
            · have huQ : u.1 ∈ Q := (Finset.mem_filter.mp hu).2
              rw [hext_E v hv]
              have hval : extCfg a' η u = extCfg a0 η u := by
                simp [extCfg, glueQ, huQ, huI]
              rw [hval]
          have hEQ_indep : ∀ u ∈ E_sub, ∀ v ∈ Q_sub,
              (M0 n).J u v * spinVal (extCfg a' η u) * spinVal (extCfg a' η v) =
              (M0 n).J u v * spinVal (extCfg a0 η u) * spinVal (extCfg a0 η v) := by
            intro u hu v hv
            have huQ : u.1 ∉ Q := (Finset.mem_filter.mp hu).2
            by_cases hvI : v.1 ∈ I
            · rw [(M0 n).J_symm u v, hno_bond v u hvI huQ]; ring
            · have hvQ : v.1 ∈ Q := (Finset.mem_filter.mp hv).2
              rw [hext_E u hu]
              have hval : extCfg a' η v = extCfg a0 η v := by
                simp [extCfg, glueQ, hvQ, hvI]
              rw [hval]
          have hQQ : (∑ u ∈ Q_sub, ∑ v ∈ Q_sub,
                (M0 n).J u v * spinVal (extCfg a' η u) * spinVal (extCfg a' η v)) =
              ∑ u : ↥Q, ∑ v : ↥Q, M_Q.J u v * spinVal (glueQ a' u) * spinVal (glueQ a' v) := by
            rw [hQ_bij]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hQ_bij]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp [extCfg, u.2, v.2, M0, M_Q, freeCubeModel]
          have hfieldQ : (∑ u ∈ Q_sub, (M0 n).h u * spinVal (extCfg a' η u)) =
              ∑ u : ↥Q, M_Q.h u * spinVal (glueQ a' u) := by
            rw [hQ_bij]
            refine Finset.sum_congr rfl fun u _ => by simp [extCfg, u.2, M0, M_Q, freeCubeModel]
          have hQE_eq : (∑ u ∈ Q_sub, ∑ v ∈ E_sub,
                (M0 n).J u v * spinVal (extCfg a' η u) * spinVal (extCfg a' η v)) =
              ∑ u ∈ Q_sub, ∑ v ∈ E_sub,
                (M0 n).J u v * spinVal (extCfg a0 η u) * spinVal (extCfg a0 η v) :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hQE_indep u hu v hv
          have hEQ_eq : (∑ u ∈ E_sub, ∑ v ∈ Q_sub,
                (M0 n).J u v * spinVal (extCfg a' η u) * spinVal (extCfg a' η v)) =
              ∑ u ∈ E_sub, ∑ v ∈ Q_sub,
                (M0 n).J u v * spinVal (extCfg a0 η u) * spinVal (extCfg a0 η v) :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hEQ_indep u hu v hv
          have hEE_eq : (∑ u ∈ E_sub, ∑ v ∈ E_sub,
                (M0 n).J u v * spinVal (extCfg a' η u) * spinVal (extCfg a' η v)) =
              ∑ u ∈ E_sub, ∑ v ∈ E_sub,
                (M0 n).J u v * spinVal (extCfg a0 η u) * spinVal (extCfg a0 η v) :=
            Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by
              rw [hext_E u hu, hext_E v hv]
          have hFE_eq : (∑ u ∈ E_sub, (M0 n).h u * spinVal (extCfg a' η u)) =
              ∑ u ∈ E_sub, (M0 n).h u * spinVal (extCfg a0 η u) :=
            Finset.sum_congr rfl fun u hu => by rw [hext_E u hu]
          unfold FiniteIsingModel.hamiltonian
          rw [hQE_split (fun u => ∑ v : ↥Λ, (M0 n).J u v * spinVal (extCfg a' η u) * spinVal (extCfg a' η v)),
            hQE_split (fun u => (M0 n).h u * spinVal (extCfg a' η u))]
          have hinner : ∀ u : ↥Λ,
              (∑ v : ↥Λ, (M0 n).J u v * spinVal (extCfg a' η u) * spinVal (extCfg a' η v)) =
                (∑ v ∈ Q_sub, (M0 n).J u v * spinVal (extCfg a' η u) * spinVal (extCfg a' η v)) +
                (∑ v ∈ E_sub, (M0 n).J u v * spinVal (extCfg a' η u) * spinVal (extCfg a' η v)) :=
            fun u => hQE_split _
          simp_rw [hinner, Finset.sum_add_distrib]
          rw [hQQ, hfieldQ, hQE_eq, hEQ_eq, hEE_eq, hFE_eq]
          ring
        rw [hexact a, hexact a0]
      -- Factor P_n n a = C_ext * M_Q.weight (glueQ a) with C_ext > 0!
      let C_ext : ℝ := (∑ η : SpinConfig ↥Ext, Real.exp (H_rest η)) / (M0 n).partFn
      have hpart_pos : 0 < (M0 n).partFn := by
        unfold FiniteIsingModel.partFn
        exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      have hC_pos : 0 < C_ext :=
        div_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty) hpart_pos
      have hPn_fac : ∀ a : SpinConfig ↥I, P_n n a = C_ext * M_Q.weight (glueQ a) := by
        intro a
        dsimp only [P_n]
        simp only [hQ, ↓reduceDIte]
        rw [hext_sum a (M0 n).prob]
        unfold FiniteIsingModel.prob FiniteIsingModel.weight
        simp_rw [hham_diff a, Real.exp_add]
        rw [← Finset.sum_div, ← Finset.mul_sum]
        dsimp only [C_ext]
        ring
      simp_rw [hPn_fac, ← Finset.mul_sum]
      have hC_ne : C_ext ≠ 0 := ne_of_gt hC_pos
      have hW_pos : 0 < ∑ a : SpinConfig ↥I, M_Q.weight (glueQ a) :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      field_simp [hC_ne, ne_of_gt hW_pos]
    -- Pass n -> ∞ to conclude (I1)!
    have hnum_lim : Filter.Tendsto (fun n => ∑ a ∈ E_set, P_n n a) Filter.atTop
        (nhds ((μ k ({σ | (fun v : ↥I => σ v.1) ∈ E_set} ∩ {σ | ∀ v : ↥F, σ v.1 = b v})).toReal)) := by
      rw [hnum_eq]
      exact tendsto_finsetSum E_set fun a _ => hPn_lim a
    have hden_lim : Filter.Tendsto (fun n => ∑ a : SpinConfig ↥I, P_n n a) Filter.atTop
        (nhds ((μ k {σ | ∀ v : ↥F, σ v.1 = b v}).toReal)) := by
      rw [hden_eq]
      exact tendsto_finsetSum Finset.univ fun a _ => hPn_lim a
    have hdiv_lim := hnum_lim.div hden_lim (ne_of_gt hb_pos)
    have hconst_lim : Filter.Tendsto (fun n => (∑ a ∈ E_set, P_n n a) / (∑ a : SpinConfig ↥I, P_n n a))
        Filter.atTop (nhds ((∑ a ∈ E_set, M_Q.weight (glueQ a)) / (∑ a : SpinConfig ↥I, M_Q.weight (glueQ a)))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop n0] with n hn
      exact (hratio_const n hn).symm
    rw [hrhs_eq]
    exact tendsto_nhds_unique hdiv_lim hconst_lim
  · -- Clause 2: (I2) Finite-volume ferromagnetic Ising marginals on `↥B_fin ⊕ ↥U_fin ⊕ Ext n`
    intro k B_fin U_fin hdisj
    let S := B_fin ∪ U_fin
    let glueS : SpinConfig ↥B_fin → SpinConfig ↥U_fin → SpinConfig ↥S := fun i j v =>
      if hv : v.1 ∈ B_fin then i ⟨v.1, hv⟩
      else j ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
    have hset_eq : ∀ (i : SpinConfig ↥B_fin) (j : SpinConfig ↥U_fin),
        {σ : (ℤ × ℤ × ℤ) → Bool | (∀ v : ↥B_fin, σ v.1 = i v) ∧ (∀ v : ↥U_fin, σ v.1 = j v)} =
        {σ | ∀ v : ↥S, σ v.1 = glueS i j v} := by
      intro i j; ext σ; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hi, hj⟩ v
        by_cases hv : v.1 ∈ B_fin
        · simp only [glueS, hv, ↓reduceDIte]; exact hi ⟨v.1, hv⟩
        · simp only [glueS, hv, ↓reduceDIte]
          exact hj ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
      · intro h
        refine ⟨fun v => ?_, fun v => ?_⟩
        · have := h ⟨v.1, Finset.mem_union_left U_fin v.2⟩
          simpa [glueS, v.2] using this
        · have hvB : v.1 ∉ B_fin := Finset.disjoint_right.mp hdisj v.2
          have := h ⟨v.1, Finset.mem_union_right B_fin v.2⟩
          simpa [glueS, hvB] using this
    refine ⟨fun i j => by rw [hset_eq i j]; exact hJ1_pos k S (glueS i j), ?_⟩
    rcases hJ1_exhaust k S with ⟨n0, hn0_sub, hn0_lim⟩
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let Ext : ℕ → Type := fun n => ↥((cubePts (0, 0, 0) (n + n0)) \ S)
    let e_n : ∀ n : ℕ, (↥B_fin ⊕ ↥U_fin ⊕ Ext n) ≃ ↥(cubePts (0, 0, 0) (n + n0)) := fun n =>
      let hsub : S ⊆ cubePts (0, 0, 0) (n + n0) := hn0_sub (n + n0) (Nat.le_add_left n0 n)
      { toFun := fun z => match z with
          | Sum.inl b => ⟨b.1, hsub (Finset.mem_union_left U_fin b.2)⟩
          | Sum.inr (Sum.inl u) => ⟨u.1, hsub (Finset.mem_union_right B_fin u.2)⟩
          | Sum.inr (Sum.inr w) => ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩
        invFun := fun x =>
          if hxB : x.1 ∈ B_fin then Sum.inl ⟨x.1, hxB⟩
          else if hxU : x.1 ∈ U_fin then Sum.inr (Sum.inl ⟨x.1, hxU⟩)
          else Sum.inr (Sum.inr ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by
            rw [Finset.mem_union]; push Not; exact ⟨hxB, hxU⟩⟩⟩)
        left_inv := fun z => by
          rcases z with b | u | w
          · simp [b.2]
          · have huB : u.1 ∉ B_fin := Finset.disjoint_right.mp hdisj u.2
            simp [huB, u.2]
          · have hwS : w.1 ∉ S := (Finset.mem_sdiff.mp w.2).2
            have hwB : w.1 ∉ B_fin := fun h => hwS (Finset.mem_union_left U_fin h)
            have hwU : w.1 ∉ U_fin := fun h => hwS (Finset.mem_union_right B_fin h)
            simp [hwB, hwU]
        right_inv := fun x => by
          by_cases hxB : x.1 ∈ B_fin
          · simp [hxB]
          · by_cases hxU : x.1 ∈ U_fin
            · simp [hxB, hxU]
            · simp [hxB, hxU] }
    let M0 : ∀ n : ℕ, FiniteIsingModel ↥(cubePts (0, 0, 0) n) := fun _ =>
      { J := fun u v =>
          if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1
          then seq.β k else 0
        h := fun _ => seq.h k
        J_symm := fun u v =>
          congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
              (abs_sub_comm u.1.2.2 v.1.2.2))
        J_nonneg := fun _ _ => ite_nonneg (seq.β_pos k).le le_rfl
        J_diag := fun u =>
          (congrArg (fun z : ℤ => if z = 1 then seq.β k else 0)
            (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
              ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
            (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
    let M_n : ∀ n : ℕ, FiniteIsingModel (↥B_fin ⊕ ↥U_fin ⊕ Ext n) := fun n =>
      { J := fun u v => (M0 (n + n0)).J (e_n n u) (e_n n v)
        J_symm := fun u v => (M0 (n + n0)).J_symm (e_n n u) (e_n n v)
        J_nonneg := fun u v => (M0 (n + n0)).J_nonneg (e_n n u) (e_n n v)
        J_diag := fun u => (M0 (n + n0)).J_diag (e_n n u)
        h := fun u => (M0 (n + n0)).h (e_n n u) }
    refine ⟨Ext, inferInstance, inferInstance, M_n, fun i j => ?_⟩
    rw [hset_eq i j]
    have hshift := (hn0_lim (glueS i j)).comp (Filter.tendsto_add_atTop_nat n0)
    refine hshift.congr fun n => ?_
    dsimp only [Function.comp_apply]
    have hsub : S ⊆ cubePts (0, 0, 0) (n + n0) := hn0_sub (n + n0) (Nat.le_add_left n0 n)
    dsimp only [cubePts] at hsub
    simp only [hsub, ↓reduceDIte]
    unfold FiniteIsingModel.jointMarginalProb
    have hprob_eq := (finiteIsing_equiv_prob (M0 (n + n0)) (e_n n)).2
    refine Finset.sum_bij (fun σ _ => fun u => σ (e_n n u)) ?_ ?_ ?_ (fun σ _ => (hprob_eq σ).symm)
    · intro σ hσ
      have hσS := (Finset.mem_filter.mp hσ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro v
        rcases Finset.mem_map.mp v.2 with ⟨b, _, hbv⟩
        have hb := hσS ⟨b.1, Finset.mem_union_left U_fin b.2⟩
        rw [← hbv]
        simpa [e_n, glueS, b.2] using hb
      · intro v
        rcases Finset.mem_map.mp v.2 with ⟨u, _, huv⟩
        have huB : u.1 ∉ B_fin := Finset.disjoint_right.mp hdisj u.2
        have hu := hσS ⟨u.1, Finset.mem_union_right B_fin u.2⟩
        rw [← huv]
        simpa [e_n, glueS, huB] using hu
    · intro σ₁ _ σ₂ _ h
      funext w
      have := congrFun h ((e_n n).symm w)
      simpa using this
    · intro τ hτ
      rcases (Finset.mem_filter.mp hτ).2 with ⟨hτB, hτU⟩
      refine ⟨fun w => τ ((e_n n).symm w), ?_, funext fun u => by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro v
      by_cases hvB : v.1 ∈ B_fin
      · have hv_mem : (Sum.inl ⟨v.1, hvB⟩ : ↥B_fin ⊕ ↥U_fin ⊕ Ext n) ∈
            Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ :=
          Finset.mem_map.mpr ⟨⟨v.1, hvB⟩, Finset.mem_univ _, rfl⟩
        have h1 := hτB ⟨Sum.inl ⟨v.1, hvB⟩, hv_mem⟩
        have heinv : (e_n n).symm ⟨v.1, hsub v.2⟩ = Sum.inl ⟨v.1, hvB⟩ := by simp [e_n, hvB]
        rw [heinv]
        simpa [glueS, hvB] using h1
      · have hvU : v.1 ∈ U_fin := (Finset.mem_union.mp v.2).resolve_left hvB
        have hv_mem : (Sum.inr (Sum.inl ⟨v.1, hvU⟩) : ↥B_fin ⊕ ↥U_fin ⊕ Ext n) ∈
            Finset.univ.map ⟨fun u => Sum.inr (Sum.inl u),
              Sum.inr_injective.comp Sum.inl_injective⟩ :=
          Finset.mem_map.mpr ⟨⟨v.1, hvU⟩, Finset.mem_univ _, rfl⟩
        have h1 := hτU ⟨Sum.inr (Sum.inl ⟨v.1, hvU⟩), hv_mem⟩
        have heinv : (e_n n).symm ⟨v.1, hsub v.2⟩ = Sum.inr (Sum.inl ⟨v.1, hvU⟩) := by
          simp [e_n, hvB, hvU]
        rw [heinv]
        simpa [glueS, hvB] using h1
  · -- Clause 3: (I4) Printed Theorem 3.1 at `b = 1`
    intro cubePts EventB_Z3 FinCylU_Z3 ν hν_pos hν_lt
    rcases hThm31_g2 1 ν zero_lt_one hν_pos hν_lt with ⟨C, k0, d0, hC, hd0, hmain⟩
    refine ⟨C, k0, d0, hC, hd0, fun k d hk hd x A D hA hD hA_pos hD_pos => ?_⟩
    have hceil : Nat.ceil ((1 : ℝ) * (seq.R k : ℝ)) = seq.R k := by
      rw [one_mul]; exact Nat.ceil_natCast (seq.R k)
    have hA' : A ∈ {A' | ∃ Af : Finset (SpinConfig ↥(cubePts x (Nat.ceil ((1 : ℝ) * (seq.R k : ℝ))))),
        A' = {σ | (fun v => σ v.1) ∈ Af}} := by
      rw [hceil]; exact hA
    have hD' : @MeasurableSet ((ℤ × ℤ × ℤ) → Bool)
        (MeasurableSpace.generateFrom (FinCylU_Z3 (seq.R k) d x)) D :=
      MeasurableSpace.measurableSet_generateFrom hD
    exact hmain k d hk hd x A D hA' hD' hA_pos hD_pos

end IsingStableParticles.Proofs
