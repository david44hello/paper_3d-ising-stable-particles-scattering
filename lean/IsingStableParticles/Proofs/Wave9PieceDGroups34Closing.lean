-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.Wave8Lemma42ConcentricCubes
public import IsingStableParticles.Proofs.Wave9PieceABulkMatch
public import IsingStableParticles.Proofs.Wave9PieceBExtFromThm31
public import IsingStableParticles.Proofs.Wave9PieceCConcentricCubes
public import IsingStableParticles.Proofs.Wave9PieceDGroup3Closed
public import IsingStableParticles.Proofs.Wave9PieceDLemma42ObsDLR

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 closure (Section 4 Complete Closure): Theorem 4.1, Lemma 4.2, Lemma 4.3, and Lemma 4.4
from `(I1)` Gibbs law on `ℤ³`, `(I2)` finite-volume Ising marginals, `(I3)` Huang Cor. 14.10 on the
free cube of radius `4 R`, and `(I4)` printed Theorem 3.1 (`b = 1`) ONLY

Closes BOTH Section 4 (torus spectrum) (`Theorem 4.1`, `Lemma 4.3`, `Lemma 4.4`) AND Section 4.2 (`Lemma 4.2`) on
constructed concrete 3D Ising torus spectra, without an abstract `ExteriorComparisonSystem`, abstract
matches, abstract torus spectra or a limit of periodic boxes.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-- **Section 4 closure (Section 4 Complete Closure):**
Closes Theorem 4.1, Lemma 4.2, Lemma 4.3, and Lemma 4.4 on constructed concrete 3D Ising torus
spectra from ONLY `(I1)` Gibbs law on `ℤ³`, `(I2)` finite-volume Ising marginals, `(I3)` Huang
Cor. 14.10 on the free cube of radius `4 R` (`D ⊆ Q_R(0)` against distant boundary faces `S` with
same other pins `C`), and `(I4)` printed Theorem 3.1 (`b = 1`) for every `0 < ν < m`.
Note on Lemma 4.2 placement: every bulk center `x ∈ ℤ³` is covered; in the cylinder and periodic
cube the box sits at one canonical centered placement (other placements follow by torus
translation). -/
theorem sec4_groups3_and_4_closed_from_gibbs_huang_and_thm31_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (m : ℝ) (hm : 0 < m)
    (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
    [∀ k : ℕ, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
    (hI1_gibbs :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
          Finset.Icc (x.2.2 - r) (x.2.2 + r)
      let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        (cubePts x r).filter (fun y =>
          |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
      let cubeInt : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        (cubePts x r).filter (fun y =>
          |y.1 - x.1| < (r : ℤ) ∧ |y.2.1 - x.2.1| < (r : ℤ) ∧ |y.2.2 - x.2.2| < (r : ℤ))
      let freeCubeModel : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ),
          FiniteIsingModel ↥(cubePts x r) := fun k x r =>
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
              τ ⟨v.1, (Finset.mem_filter.mp v.2).1⟩) ∈ E_set then (1 : ℝ) else 0))
    (hI2_fin_marginals :
      ∀ (k : ℕ) (B_fin U_fin : Finset (ℤ × ℤ × ℤ)), Disjoint B_fin U_fin →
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
                (∀ v : ↥U_fin, σ v.1 = j v)}).toReal)))
    (hI3_huang :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
          Finset.Icc (x.2.2 - r) (x.2.2 + r)
      let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
        (cubePts x r).filter (fun y =>
          |y.1 - x.1| = (r : ℤ) ∨ |y.2.1 - x.2.1| = (r : ℤ) ∨ |y.2.2 - x.2.2| = (r : ℤ))
      let freeCubeModel : ℕ → ∀ (x : ℤ × ℤ × ℤ) (r : ℕ),
          FiniteIsingModel ↥(cubePts x r) := fun k x r =>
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
      ∃ (c_lo c_hi : ℝ) (k_H : ℕ), 0 < c_lo ∧ 0 < c_hi ∧
        ∀ k : ℕ, k_H ≤ k →
          let M4 := freeCubeModel k (0, 0, 0) (4 * seq.R k)
          let S : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k)) :=
            (Finset.univ : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))).filter
              (fun u => u.1 ∈ cubeFaces (0, 0, 0) (4 * seq.R k))
          ∀ (D C : Finset ↥(cubePts (0, 0, 0) (4 * seq.R k))),
            D.Nonempty → (∀ u ∈ D, u.1 ∈ cubePts (0, 0, 0) (seq.R k)) → Disjoint D C →
            ∀ (i : SpinConfig D) (η : SpinConfig ↥(C ∪ S)),
              let indD : SpinConfig ↥(cubePts (0, 0, 0) (4 * seq.R k)) → ℝ :=
                fun σ => if ∀ v : D, σ v.1 = i v then (1 : ℝ) else 0
              let ηC : SpinConfig C := fun v => η ⟨v.1, Finset.mem_union_left S v.2⟩
              c_lo * M4.condExpect C ηC indD ≤ M4.condExpect (C ∪ S) η indD ∧
              M4.condExpect (C ∪ S) η indD ≤ c_hi * M4.condExpect C ηC indD)
    (hI4_thm31 :
      let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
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
                C * Real.exp (-ν * d)) :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun x r =>
      Finset.Icc (x.1 - r) (x.1 + r) ×ˢ Finset.Icc (x.2.1 - r) (x.2.1 + r) ×ˢ
        Finset.Icc (x.2.2 - r) (x.2.2 + r)
    ∃ (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        letI := prod_neZero_of_pos seq k w1 hw1
        letI := prod_neZero_of_pos seq k w2 hw2
        TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
          (torusConfig_card_pos seq k w1 w2 hw1 hw2))
      (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
      (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        letI := prod_neZero_of_pos seq k w1 hw1
        letI := prod_neZero_of_pos seq k w2 hw2
        SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ),
      (∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        letI := prod_neZero_of_pos seq k w1 hw1
        letI := prod_neZero_of_pos seq k w2 hw2
        IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
          (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2)) ∧
      (∃ K : ℕ, ∃ c : ℝ, ∃ w0 k0 : ℕ, 1 ≤ K ∧ 0 < c ∧
        ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2), w0 ≤ w → k0 ≤ k →
          let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
          lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
          ∀ t : ℝ, (lw : ℝ) ≤ t →
            0 ≤ (spec k w1 w2 hw1 hw2).traceAt t - 1 ∧
            (spec k w1 w2 hw1 hw2).traceAt t - 1 ≤ Real.exp (-c * t)) ∧
      (∀ γ : ℝ, 0 < γ → γ < m →
        ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
          (spec k w w hw hw).HasGapAtLeast γ) ∧
      (∀ y : ℝ, 0 < y → y < 2 * m →
        ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
          ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
            ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
              C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
      (∃ C c : ℝ, ∃ k0 w0 : ℕ, 0 < C ∧ 0 < c ∧
        ∀ (k w : ℕ), k0 ≤ k → ∀ (hw : max w0 100 ≤ w),
          let R := seq.R k
          let hw1 : 1 ≤ w :=
            Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w0 100) hw))
          letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
          let N : ℕ := w * R
          let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          let P := markovKernelOfPerron (torusTransferMatrix w w R (seq.β k) (seq.h k))
            (perron k w w hw1 hw1) (perronVec k w w hw1 hw1)
          let π := stationaryLawOfPerron (perronVec k w w hw1 hw1)
          let r_A : ℕ := (7 * w * R) / 20
          let r_B : ℕ := (9 * w * R) / 20
          let k_off : ℕ := N - 2 * r_B - 2
          ∀ (x : ℤ × ℤ × ℤ) (f : SpinConfig ↥(cubePts x r_A) → ℝ) (B_f : ℝ),
            (∀ τ, |f τ| ≤ B_f) →
            let emb_A : ↥(cubePts x r_A) → TorusBox w w w R := fun u =>
              (((u.1.1 - x.1 : ℤ) : ZMod N),
               ((u.1.2.1 - x.2.1 : ℤ) : ZMod N),
               ((u.1.2.2 - x.2.2 : ℤ) : ZMod N))
            let emb_A_cyl : ↥(cubePts x r_A) → Fin N × TorusRow w w R := fun u =>
              (Fin.ofNat N (k_off + Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ))),
               (((u.1.1 - x.1 : ℤ) : ZMod N), ((u.1.2.1 - x.2.1 : ℤ) : ZMod N)))
            let E_cyl : ℝ :=
              ∑ s : Fin N → SpinConfig (TorusRow w w R),
                (π (s (Fin.ofNat N 0)) *
                  ∏ j : Fin (N - 1), P (s (Fin.ofNat N j.1)) (s (Fin.ofNat N (j.1 + 1)))) *
                f (fun u => s (emb_A_cyl u).1 (emb_A_cyl u).2)
            let E_cube : ℝ := M0.expect (fun σ => f (fun u => σ (emb_A u)))
            let E_bulk : ℝ :=
              ∑ τ : SpinConfig ↥(cubePts x r_A),
                (μ k {σ | ∀ u : ↥(cubePts x r_A), σ u.1 = τ u}).toReal * f τ
            |E_cyl - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f ∧
            |E_cube - E_bulk| ≤ C * Real.exp (-c * (w : ℝ)) * B_f) := by
  -- Step 1: Close Section 4 (torus spectrum) (`Theorem 4.1`, `Lemma 4.3`, `Lemma 4.4`) via `Wave9PieceDGroup3Closed`
  rcases PieceD.sec4_group3_closed_from_gibbs_huang_and_thm31_proof m hm μ hI1_gibbs hI2_fin_marginals
      hI3_huang hI4_thm31 with
    ⟨spec, perron, perronVec, hConcrete, hLem43, hLem44, hThm41⟩
  refine ⟨spec, perron, perronVec, hConcrete, hLem43, hLem44, hThm41, ?_⟩
  -- Step 2: Close Section 4.2 (`Lemma 4.2`) via exterior-bound bridge + concentric-cube bridge + Section 4 closure ObsDLR + Lemma 4.2
  have hν0_half : 0 < m / 2 := half_pos hm
  have hνm_half : m / 2 < m := half_lt_self hm
  have hρ0_half : 0 < PieceB.rhoOf m (m / 2) := PieceB.rhoOf_pos hν0_half hνm_half
  have hν'_pos : 0 < m / (1 + 2 * PieceB.rhoOf m (m / 2)) := div_pos hm (by linarith)
  have hν'_lt : m / (1 + 2 * PieceB.rhoOf m (m / 2)) < m :=
    (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  rcases hI4_thm31 (m / (1 + 2 * PieceB.rhoOf m (m / 2))) hν'_pos hν'_lt with
    ⟨C_half, k0_half, d0_half, hC_half, _, hThm31_half⟩
  let E_half : ExteriorComparisonSystem reg seq :=
    PieceB.extSystem m (m / 2) hm hν0_half hνm_half μ inferInstance hI2_fin_marginals
      C_half k0_half d0_half hC_half hThm31_half
  rcases hI3_huang with ⟨c_lo, c_hi, k_H, hc_lo, hc_hi, hH⟩
  -- Step 2a: Discharge `h_local_concentric_dlr` using Concentric-cube theorem + `PieceD.freeCube_fin_to_bulk_ratio`
  have h_large_free_cube_match :
      ∀ (k w : ℕ), k_H ≤ k → max 100 100 ≤ w →
        let R := seq.R k
        let rad_L : ℕ := (w * R + 39) / 40
        let d : ℝ := (w : ℝ) / 40
        let VL := Fin (2 * rad_L + 1) × Fin (2 * rad_L + 1) × Fin (2 * rad_L + 1)
        let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
        let FreeBd_L : Finset VL := Finset.univ.filter (fun u =>
          u.1.1 = 0 ∨ u.1.1 = 2 * rad_L ∨ u.2.1.1 = 0 ∨ u.2.1.1 = 2 * rad_L ∨
          u.2.2.1 = 0 ∨ u.2.2.1 = 2 * rad_L)
        ∀ (M_free_L : FiniteIsingModel VL),
          (∀ u v : VL, M_free_L.J u v =
            if distNat u.1.1 v.1.1 + distNat u.2.1.1 v.2.1.1 + distNat u.2.2.1 v.2.2.1 = 1
            then seq.β k else 0) →
          (∀ u : VL, M_free_L.h u = seq.h k) →
          ∀ (U : Finset VL),
            (∀ v ∈ U, distNat v.1.1 rad_L < R ∧ distNat v.2.1.1 rad_L < R ∧
              distNat v.2.2.1 rad_L < R) →
            ∃ (g_L : E_half.Geom k d) (A_L : Bool → Set (E_half.Ω k))
              (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
              (D_L : BIdx → Set (E_half.Ω k)),
              (∀ u : Bool, A_L u ∈ E_half.EventB k d g_L ∧ 0 < (E_half.prob k (A_L u)).toReal) ∧
              (∀ idx : BIdx,
                @MeasurableSet (E_half.Ω k)
                  (MeasurableSpace.generateFrom (E_half.FinCylU k d g_L)) (D_L idx) ∧
                0 < (E_half.prob k (D_L idx)).toReal) ∧
              (∀ (u : Bool) (b_ref : SpinConfig FreeBd_L),
                ∃ idx : BIdx,
                  M_free_L.condExpect FreeBd_L b_ref
                    (fun σ => if ∀ v : U, σ v.1 = u then (1 : ℝ) else 0) =
                  (E_half.prob k (A_L u ∩ D_L idx)).toReal / (E_half.prob k (D_L idx)).toReal) := by
    intro k w _ hw R rad_L d VL distNat FreeBd_L M_free_L hJ_L hH_L U hU_dist
    have hw100 : 100 ≤ w := le_trans (le_max_left 100 100) hw
    have hR3 : 3 ≤ R := seq.R_ge_three k
    have hrad := (sec4_z3_bulk_match_and_gibbs_cylinder_average_proof (μ k)).2.2.1.2.2
      w R (by omega) (by omega)
    have hR_lt_radL : R < rad_L := by
      dsimp only [rad_L]
      have : 80 * R < w * R + 39 := by nlinarith
      omega
    have hPatch_sub : ∀ u ∈ U,
        ((PieceA.cubeEquiv (0, 0, 0) rad_L).symm u).1 ∈ PieceA.cubePts (0, 0, 0) R ∧
        ((PieceA.cubeEquiv (0, 0, 0) rad_L).symm u).1 ∈ PieceA.cubeInt (0, 0, 0) rad_L := by
      intro u hu
      have hd := hU_dist u hu
      dsimp only [distNat] at hd
      set y := ((PieceA.cubeEquiv (0, 0, 0) rad_L).symm u).1 with hy_def
      have hy1 : y.1 = (u.1.1 : ℤ) - (rad_L : ℤ) := by
        simp [hy_def, PieceA.cubeEquiv]
      have hy2 : y.2.1 = (u.2.1.1 : ℤ) - (rad_L : ℤ) := by
        simp [hy_def, PieceA.cubeEquiv]
      have hy3 : y.2.2 = (u.2.2.1 : ℤ) - (rad_L : ℤ) := by
        simp [hy_def, PieceA.cubeEquiv]
      have h1 : |y.1| < (R : ℤ) := abs_lt.mpr ⟨by split_ifs at hd <;> omega, by split_ifs at hd <;> omega⟩
      have h2 : |y.2.1| < (R : ℤ) := abs_lt.mpr ⟨by split_ifs at hd <;> omega, by split_ifs at hd <;> omega⟩
      have h3 : |y.2.2| < (R : ℤ) := abs_lt.mpr ⟨by split_ifs at hd <;> omega, by split_ifs at hd <;> omega⟩
      have h1' := abs_lt.mp h1
      have h2' := abs_lt.mp h2
      have h3' := abs_lt.mp h3
      constructor
      · simp only [PieceA.cubePts, Finset.mem_product, Finset.mem_Icc, zero_sub, zero_add]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · simp only [PieceA.cubeInt, PieceA.cubePts, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, sub_zero, zero_sub, zero_add]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
          ⟨lt_trans h1 (by exact_mod_cast hR_lt_radL),
           lt_trans h2 (by exact_mod_cast hR_lt_radL),
           lt_trans h3 (by exact_mod_cast hR_lt_radL)⟩⟩
    rcases PieceD.freeCube_fin_to_bulk_ratio (μ k) (seq.β k) (seq.h k) (seq.β_pos k).le
        R rad_L d hrad.1 hrad.2.2 hrad.2.1 (hI1_gibbs k (0, 0, 0) rad_L hrad.2.2)
        M_free_L hJ_L hH_L U hPatch_sub with
      ⟨A_ev, D_ev, hA_ev, hD_ev, hEq⟩
    refine ⟨(0, 0, 0), A_ev, SpinConfig FreeBd_L, inferInstance, ⟨fun _ => false⟩, D_ev,
      hA_ev, fun idx => ⟨(hD_ev idx).1, (hD_ev idx).2.1⟩, fun u b_ref => ⟨b_ref, hEq u b_ref⟩⟩
  rcases sec4_concentric_cubes_local_dlr_from_free_cube_and_huang_proof
      E_half c_lo c_hi k_H hc_lo hc_hi k_H 100 le_rfl h_large_free_cube_match hH with
    ⟨hMbd, h_local_concentric_dlr⟩
  -- Step 2b: Package `(k0, w0, x, f, B_f)` into `Obs` and discharge `h_obs_dlr`
  let Obs : Type :=
    Σ (k0 w0 : ℕ) (x : ℤ × ℤ × ℤ),
      { fB : (SpinConfig ↥(PieceA.cubePts x ((7 * w0 * seq.R k0) / 20)) → ℝ) × ℝ //
        ∀ τ, |fB.1 τ| ≤ fB.2 }
  let normInf : Obs → ℝ := fun G => G.2.2.2.1.2
  have hnorm_nn : ∀ G : Obs, 0 ≤ normInf G := fun G =>
    le_trans (abs_nonneg _) (G.2.2.2.2 (fun _ => false))
  let AdmissibleSpan : ℕ → Obs → Prop := fun w G => G.2.1 = w ∧ 100 ≤ w
  let evalCyl : ∀ (k w : ℕ), 100 ≤ w → ∀ (x : ℤ × ℤ × ℤ),
      (SpinConfig ↥(PieceA.cubePts x ((7 * w * seq.R k) / 20)) → ℝ) → ℝ :=
    fun k w hw x f =>
      let R := seq.R k
      let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
      letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
      let N : ℕ := w * R
      let P := markovKernelOfPerron (torusTransferMatrix w w R (seq.β k) (seq.h k))
        (perron k w w hw1 hw1) (perronVec k w w hw1 hw1)
      let π := stationaryLawOfPerron (perronVec k w w hw1 hw1)
      let r_B : ℕ := (9 * w * R) / 20
      let k_off : ℕ := N - 2 * r_B - 2
      let emb_A_cyl : ↥(PieceA.cubePts x ((7 * w * R) / 20)) → Fin N × TorusRow w w R := fun u =>
        (Fin.ofNat N (k_off + Int.toNat (u.1.2.2 - x.2.2 + (r_B : ℤ))),
         (((u.1.1 - x.1 : ℤ) : ZMod N), ((u.1.2.1 - x.2.1 : ℤ) : ZMod N)))
      ∑ s : Fin N → SpinConfig (TorusRow w w R),
        (π (s (Fin.ofNat N 0)) *
          ∏ j : Fin (N - 1), P (s (Fin.ofNat N j.1)) (s (Fin.ofNat N (j.1 + 1)))) *
        f (fun u => s (emb_A_cyl u).1 (emb_A_cyl u).2)
  let evalCube : ∀ (k w : ℕ), 100 ≤ w → ∀ (x : ℤ × ℤ × ℤ),
      (SpinConfig ↥(PieceA.cubePts x ((7 * w * seq.R k) / 20)) → ℝ) → ℝ :=
    fun k w hw x f =>
      let R := seq.R k
      let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
      letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
      let N : ℕ := w * R
      let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
        (seq.β k) (seq.h k) (seq.β_pos k).le
      let emb_A : ↥(PieceA.cubePts x ((7 * w * R) / 20)) → TorusBox w w w R := fun u =>
        (((u.1.1 - x.1 : ℤ) : ZMod N),
         ((u.1.2.1 - x.2.1 : ℤ) : ZMod N),
         ((u.1.2.2 - x.2.2 : ℤ) : ZMod N))
      M0.expect (fun σ => f (fun u => σ (emb_A u)))
  let evalBulk : ∀ (k w : ℕ) (x : ℤ × ℤ × ℤ),
      (SpinConfig ↥(PieceA.cubePts x ((7 * w * seq.R k) / 20)) → ℝ) → ℝ :=
    fun k w x f =>
      ∑ τ : SpinConfig ↥(PieceA.cubePts x ((7 * w * seq.R k) / 20)),
        (μ k {σ | ∀ u : ↥(PieceA.cubePts x ((7 * w * seq.R k) / 20)), σ u.1 = τ u}).toReal * f τ
  let expCyl : ℕ → ℕ → Obs → ℝ := fun k w G =>
    if h : G.1 = k ∧ G.2.1 = w ∧ 100 ≤ w then
      evalCyl G.1 G.2.1 (by omega) G.2.2.1 G.2.2.2.1.1
    else 0
  let expCube : ℕ → ℕ → Obs → ℝ := fun k w G =>
    if h : G.1 = k ∧ G.2.1 = w ∧ 100 ≤ w then
      evalCube G.1 G.2.1 (by omega) G.2.2.1 G.2.2.2.1.1
    else 0
  let expBulk : ℕ → Obs → ℝ := fun k G =>
    if h : G.1 = k ∧ 100 ≤ G.2.1 then
      evalBulk G.1 G.2.1 G.2.2.1 G.2.2.2.1.1
    else 0
  have h_obs_dlr :
      ∀ (k w : ℕ), k_H ≤ k → ∀ (hw : max 100 100 ≤ w),
        ∀ G : Obs, AdmissibleSpan w G →
          let R := seq.R k
          let hw1 : 1 ≤ w :=
            Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right 100 100) hw))
          letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
          let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          let r_A : ℕ := (7 * w * R) / 20
          let r_B : ℕ := (9 * w * R) / 20
          let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
          let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
            fun u =>
              (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
               ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
               ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
          let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
            max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
          let B0 := (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
          ∃ (f_G : SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) → ℝ)
            (lam_cyl lam_cube lam_bulk : SpinConfig B0 → ℝ),
            (∀ τ, |f_G τ| ≤ normInf G) ∧
            (∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) → f_G τ₁ = f_G τ₂) ∧
            (∀ j, 0 ≤ lam_cyl j) ∧ (∑ j : SpinConfig B0, lam_cyl j) = 1 ∧
            (∀ j, 0 ≤ lam_cube j) ∧ (∑ j : SpinConfig B0, lam_cube j) = 1 ∧
            (∀ j, 0 ≤ lam_bulk j) ∧ (∑ j : SpinConfig B0, lam_bulk j) = 1 ∧
            expCyl k w G = ∑ j : SpinConfig B0, lam_cyl j *
              M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) ∧
            expCube k w G = ∑ j : SpinConfig B0, lam_cube j *
              M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) ∧
            expBulk k G = ∑ j : SpinConfig B0, lam_bulk j *
              M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) := by
    intro k w _ hw G hAdm
    rcases G with ⟨k0, w0, x, ⟨⟨f, B_f⟩, hf⟩⟩
    dsimp only [AdmissibleSpan] at hAdm
    rcases hAdm with ⟨hw0, hw100⟩
    subst hw0
    intro R_l hw1_l M0_l rA_l rB_l dn_l emb0_l cD_l B0_l
    have : NeZero (w0 * R_l) := neZero_mul_of_ge hw1_l (seq.R_ge_three k)
    by_cases hk0 : k0 = k
    · subst hk0
      have hrB_pos : 1 ≤ (9 * w0 * seq.R k0) / 20 := by
        have hR3 := seq.R_ge_three k0
        have : 300 ≤ w0 * seq.R k0 := Nat.mul_le_mul hw100 hR3
        have : 9 * w0 * seq.R k0 = 9 * (w0 * seq.R k0) := by ring
        omega
      let hw1 : 1 ≤ w0 := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw100)
      have hSpec := hConcrete k0 w0 w0 hw1 hw1
      have hObs := PieceD.lemma42_obs_dlr_single_cut_and_gibbs w0 (seq.R k0) hw100
        (seq.R_ge_three k0) (seq.β k0) (seq.h k0) (seq.β_pos k0)
        (spec k0 w0 w0 hw1 hw1) (perron k0 w0 w0 hw1 hw1) (perronVec k0 w0 w0 hw1 hw1) hSpec
        (μ k0) x (hI1_gibbs k0 x ((9 * w0 * seq.R k0) / 20) hrB_pos) f B_f hf
      rcases hObs with ⟨f_G, lam_cyl, lam_cube, lam_bulk, hbd, hloc, h1, h2, h3, h4, h5, h6,
        hcyl, hcube, hbulk⟩
      refine ⟨f_G, lam_cyl, lam_cube, lam_bulk, hbd, hloc, h1, h2, h3, h4, h5, h6, ?_, ?_, ?_⟩
      · dsimp only [expCyl]
        split_ifs with h_if
        · exact hcyl
        · exact absurd ⟨rfl, rfl, hw100⟩ h_if
      · dsimp only [expCube]
        split_ifs with h_if
        · exact hcube
        · exact absurd ⟨rfl, rfl, hw100⟩ h_if
      · dsimp only [expBulk]
        split_ifs with h_if
        · exact hbulk
        · exact absurd ⟨rfl, hw100⟩ h_if
    · -- `k0 ≠ k`: all three expectations are `0`, trivially represented by `f_G = 0` and delta law
      let lam0 : SpinConfig B0_l → ℝ := fun j => if j = (fun _ => false) then 1 else 0
      have hlam_nn : ∀ j : SpinConfig B0_l, 0 ≤ lam0 j := fun j => by
        dsimp only [lam0]; split_ifs <;> norm_num
      have hlam_sum : (∑ j : SpinConfig B0_l, lam0 j) = 1 := by simp [lam0]
      have hcond0 : ∀ j : SpinConfig B0_l,
          M0_l.condExpect B0_l j (fun _ => (0 : ℝ)) = 0 := fun j => by
        unfold FiniteIsingModel.condExpect
        simp
      have hsum0 : (∑ j : SpinConfig B0_l, lam0 j * M0_l.condExpect B0_l j (fun _ => (0 : ℝ))) = 0 := by
        simp only [hcond0, mul_zero, Finset.sum_const_zero]
      refine ⟨fun _ => 0, lam0, lam0, lam0,
        fun _ => by
          change |(0 : ℝ)| ≤ B_f
          rw [abs_zero]
          exact le_trans (abs_nonneg _) (hf (fun _ => false)),
        fun _ _ _ => rfl, hlam_nn, hlam_sum, hlam_nn, hlam_sum, hlam_nn, hlam_sum, ?_, ?_, ?_⟩
      · rw [hsum0]; dsimp only [expCyl]; split_ifs with h_if; exact absurd h_if.1 hk0; rfl
      · rw [hsum0]; dsimp only [expCube]; split_ifs with h_if; exact absurd h_if.1 hk0; rfl
      · rw [hsum0]; dsimp only [expBulk]; split_ifs with h_if; exact absurd h_if.1 hk0; rfl
  -- Step 2c: Invoke Lemma 4.2 concentric-cube theorem and specialize to `(k, w, x, f, B_f)`
  rcases (sec4_concentric_cubes_to_cylinder_bulk_compare_system_proof
      E_half (c_hi / c_lo) hMbd Obs normInf hnorm_nn AdmissibleSpan expCyl expCube expBulk
      k_H 100 h_local_concentric_dlr h_obs_dlr).2 with
    ⟨C, c, k1, w1, hC, hc, hLem42_all⟩
  refine ⟨C, c, max k1 k_H, max w1 100, hC, hc, ?_⟩
  intro k w hk hw
  have hw100 : 100 ≤ w := le_trans (le_max_right _ 100) hw
  have hw1 : w1 ≤ w := le_trans (le_max_left w1 100) (le_trans (le_max_left _ 100) hw)
  have hk1 : k1 ≤ k := le_trans (le_max_left k1 k_H) hk
  intro R hw1_pos N M0 P π r_A r_B k_off x f B_f hf emb_A emb_A_cyl E_cyl E_cube E_bulk
  let G : Obs := ⟨k, w, x, ⟨(f, B_f), hf⟩⟩
  have hAdm : AdmissibleSpan w G := ⟨rfl, hw100⟩
  rcases hLem42_all k w hk1 hw1 G hAdm with ⟨h1, h2⟩
  have hEcyl_eq : expCyl k w G = E_cyl := by
    dsimp only [expCyl, G]
    split_ifs with h_if
    · rfl
    · exact absurd ⟨rfl, rfl, hw100⟩ h_if
  have hEcube_eq : expCube k w G = E_cube := by
    dsimp only [expCube, G]
    split_ifs with h_if
    · rfl
    · exact absurd ⟨rfl, rfl, hw100⟩ h_if
  have hEbulk_eq : expBulk k G = E_bulk := by
    dsimp only [expBulk, G]
    split_ifs with h_if
    · rfl
    · exact absurd ⟨rfl, hw100⟩ h_if
  rw [hEcyl_eq, hEbulk_eq] at h1
  rw [hEcube_eq, hEbulk_eq] at h2
  exact ⟨h1, h2⟩

end IsingStableParticles.Proofs
