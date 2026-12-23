-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval

import IsingStableParticles.Proofs.BulkExteriorCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: `U` and `V` recurrences (`P450–510`)

One standalone two-clause theorem for Section 3.2, with no new `Defs`:
1. **Concrete `ℤ³` cube-boundary partition for the enlargement `(3.3)` (`P450–456`).** The boundary
 layer `Bd` of the cube of radius `3 L a` about `z` is split into at most `6 (6 L + 1)²` disjoint
 patches. Each nonempty patch lies in the cube of radius `a` about one of its own sites. The layer
 is disjoint from the cube of radius `L a`, and no nearest-neighbor bond joins the open cube to
 the complement of the closed cube.
2. **Passage from finite-scale recurrences to the sharp pin bound `(3.5)` (`P475–510`).** The
 finite-scale recurrences for `U_R`, `V_R` and the smooth-tail bound `(3.4)` on `J_R` give the
 recurrences of the `limsup sup` envelopes `U_lim`, `V_lim`; iteration gives
 `max (V_lim s) (4 K U_lim s) ≤ C_P e^{-m s}` with one constant `C_P` for all `s ≥ 1/2`, and then
 the uniform bound at every large finite scale index `k ≥ k_s`.

Proof of clause 1: the coordinates of `y - z + 3 L a` lie in `[0, 6 L a]`; dividing them by `a` maps
`Bd` into the boundary cells of the grid `[0, 6 L]³`, of which there are `(6 L + 1)³ - (6 L - 1)³`.
-/

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Clause 1: grid partition of the cube boundary -/

/-- A finite set `Bd` is partitioned by the fibers of a map `code` into a finite set `T`. -/
private lemma exists_fiber_partition {α β : Type} [DecidableEq α] [DecidableEq β]
    (Bd : Finset α) (T : Finset β) (code : α → β) (hcode : ∀ y ∈ Bd, code y ∈ T) (z : α) :
    ∃ (V_pat : Fin T.card → Finset α) (w : Fin T.card → α),
      (∀ i j, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
      Finset.univ.biUnion V_pat = Bd ∧
      (∀ j, (V_pat j).Nonempty → w j ∈ Bd ∧ ∀ y ∈ V_pat j, code y = code (w j)) ∧
      (∀ j, w j ∈ Bd ∨ w j = z) := by
  classical
  let V_pat : Fin T.card → Finset α := fun i => Bd.filter (fun y => code y = (T.equivFin.symm i).1)
  let w : Fin T.card → α := fun i => if hne : (V_pat i).Nonempty then hne.choose else z
  have hw : ∀ i, (V_pat i).Nonempty → w i ∈ V_pat i := by
    intro i hne
    simp only [w, dite_eq_left hne]
    exact hne.choose_spec
  refine ⟨V_pat, w, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr fun y hyi hyj => hij ?_
    have h1 := (Finset.mem_filter.mp hyi).2
    have h2 := (Finset.mem_filter.mp hyj).2
    exact T.equivFin.symm.injective (Subtype.ext (h1.symm.trans h2))
  · ext y
    constructor
    · intro hy
      obtain ⟨i, -, hyi⟩ := Finset.mem_biUnion.mp hy
      exact (Finset.mem_filter.mp hyi).1
    · intro hy
      refine Finset.mem_biUnion.mpr
        ⟨T.equivFin ⟨code y, hcode y hy⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hy, ?_⟩⟩
      rw [Equiv.symm_apply_apply]
  · intro j hne
    have hwj := Finset.mem_filter.mp (hw j hne)
    exact ⟨hwj.1, fun y hy => (Finset.mem_filter.mp hy).2.trans hwj.2.symm⟩
  · intro j
    by_cases hne : (V_pat j).Nonempty
    · exact Or.inl (Finset.mem_filter.mp (hw j hne)).1
    · exact Or.inr (by simp only [w, dite_eq_right hne])

/-- Two integers with the same quotient by `a > 0` differ by at most `a`. -/
private lemma abs_sub_le_of_ediv_eq {a u v : ℤ} (ha : 0 < a) (huv : u / a = v / a) :
    |u - v| ≤ a := by
  have hu1 := Int.emod_add_mul_ediv u a
  have hv1 := Int.emod_add_mul_ediv v a
  have hu2 := Int.emod_nonneg u ha.ne'
  have hv2 := Int.emod_nonneg v ha.ne'
  have hu3 := Int.emod_lt_of_pos u ha
  have hv3 := Int.emod_lt_of_pos v ha
  rw [huv] at hu1
  rw [abs_le]
  constructor <;> linarith

/-- The boundary cells of the grid `[0, 6 L]³` number at most `6 (6 L + 1)²`. -/
private lemma boundary_cells_card_le {L : ℕ} (hL : 1 ≤ L) :
    ((Finset.Icc (0 : ℤ) (6 * L) ×ˢ Finset.Icc (0 : ℤ) (6 * L) ×ˢ Finset.Icc (0 : ℤ) (6 * L)) \
      (Finset.Icc (1 : ℤ) (6 * L - 1) ×ˢ Finset.Icc (1 : ℤ) (6 * L - 1) ×ˢ
        Finset.Icc (1 : ℤ) (6 * L - 1))).card ≤ 6 * (6 * L + 1) ^ 2 := by
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, L = l + 1 := ⟨L - 1, by omega⟩
  have hsub : Finset.Icc (1 : ℤ) (6 * ((l + 1 : ℕ) : ℤ) - 1) ⊆
      Finset.Icc (0 : ℤ) (6 * ((l + 1 : ℕ) : ℤ)) :=
    Finset.Icc_subset_Icc (by norm_num) (by linarith)
  have hsub3 := Finset.product_subset_product hsub (Finset.product_subset_product hsub hsub)
  have hadd := Finset.card_sdiff_add_card_eq_card hsub3
  have hc1 : (Finset.Icc (0 : ℤ) (6 * ((l + 1 : ℕ) : ℤ))).card = 6 * l + 7 := by
    rw [Int.card_Icc]; omega
  have hc2 : (Finset.Icc (1 : ℤ) (6 * ((l + 1 : ℕ) : ℤ) - 1)).card = 6 * l + 5 := by
    rw [Int.card_Icc]; omega
  simp only [Finset.card_product, hc1, hc2] at hadd
  nlinarith [hadd]

/-! ### Clause 2: `limsup sup` envelopes -/

/-- Triangle inequality for the explicit Euclidean length on `ℤ³`. -/
private lemma sqrt_triangle_int3 (z w : ℤ × ℤ × ℤ) :
    Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) ≤
      Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
        ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) +
      Real.sqrt ((w.1 : ℝ) ^ 2 + (w.2.1 : ℝ) ^ 2 + (w.2.2 : ℝ) ^ 2) := by
  set d1 : ℝ := (w.1 : ℝ) - (z.1 : ℝ)
  set d2 : ℝ := (w.2.1 : ℝ) - (z.2.1 : ℝ)
  set d3 : ℝ := (w.2.2 : ℝ) - (z.2.2 : ℝ)
  have hz1 : (z.1 : ℝ) = (w.1 : ℝ) - d1 := by simp only [d1]; ring
  have hz2 : (z.2.1 : ℝ) = (w.2.1 : ℝ) - d2 := by simp only [d2]; ring
  have hz3 : (z.2.2 : ℝ) = (w.2.2 : ℝ) - d3 := by simp only [d3]; ring
  have hD : 0 ≤ d1 ^ 2 + d2 ^ 2 + d3 ^ 2 := by positivity
  have hW : 0 ≤ (w.1 : ℝ) ^ 2 + (w.2.1 : ℝ) ^ 2 + (w.2.2 : ℝ) ^ 2 := by positivity
  have hcs : |d1 * (w.1 : ℝ) + d2 * (w.2.1 : ℝ) + d3 * (w.2.2 : ℝ)| ≤
      Real.sqrt (d1 ^ 2 + d2 ^ 2 + d3 ^ 2) *
        Real.sqrt ((w.1 : ℝ) ^ 2 + (w.2.1 : ℝ) ^ 2 + (w.2.2 : ℝ) ^ 2) := by
    rw [← Real.sqrt_mul hD]
    refine Real.abs_le_sqrt ?_
    nlinarith [sq_nonneg (d1 * (w.2.1 : ℝ) - d2 * (w.1 : ℝ)),
      sq_nonneg (d1 * (w.2.2 : ℝ) - d3 * (w.1 : ℝ)),
      sq_nonneg (d2 * (w.2.2 : ℝ) - d3 * (w.2.1 : ℝ))]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hD, Real.sq_sqrt hW, hz1, hz2, hz3]
  have := neg_le_of_abs_le hcs
  linarith

/-- Basic properties of the envelope `E s = inf {B | eventually F_k ≤ B on N ≥ s R_k}` of a
nonnegative family that is bounded on `N ≥ R_k / 2`. -/
private lemma envelope_props {X : Type} (N : X → ℝ) (R : ℕ → ℕ) (F : ℕ → X → ℝ) (M : ℝ)
    (hN : ∀ t : ℝ, ∃ x, t ≤ N x) (hF : ∀ k x, 0 ≤ F k x)
    (hM : ∀ k x, (1 / 2 : ℝ) * (R k : ℝ) ≤ N x → F k x ≤ M) :
    let E : ℝ → ℝ := fun s =>
      sInf {B : ℝ | ∃ k0 : ℕ, ∀ k ≥ k0, ∀ x, s * (R k : ℝ) ≤ N x → F k x ≤ B}
    (∀ s, 0 ≤ E s) ∧
    (∀ s B, (∃ k0 : ℕ, ∀ k ≥ k0, ∀ x, s * (R k : ℝ) ≤ N x → F k x ≤ B) → E s ≤ B) ∧
    (∀ s, 1 / 2 ≤ s → ∀ ε > 0,
      ∃ k0 : ℕ, ∀ k ≥ k0, ∀ x, s * (R k : ℝ) ≤ N x → F k x ≤ E s + ε) ∧
    (∀ s, 1 / 2 ≤ s → E s ≤ M) := by
  intro E
  have hlow : ∀ s B, (∃ k0 : ℕ, ∀ k ≥ k0, ∀ x, s * (R k : ℝ) ≤ N x → F k x ≤ B) → 0 ≤ B := by
    rintro s B ⟨k0, hk0⟩
    obtain ⟨x, hx⟩ := hN (s * (R k0 : ℝ))
    exact (hF k0 x).trans (hk0 k0 le_rfl x hx)
  have hbase : ∀ s, 1 / 2 ≤ s →
      ∃ k0 : ℕ, ∀ k ≥ k0, ∀ x, s * (R k : ℝ) ≤ N x → F k x ≤ M := by
    intro s hs
    refine ⟨0, fun k _ x hx => hM k x (le_trans ?_ hx)⟩
    exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
  have hle : ∀ s B, (∃ k0 : ℕ, ∀ k ≥ k0, ∀ x, s * (R k : ℝ) ≤ N x → F k x ≤ B) → E s ≤ B :=
    fun s B hB => csInf_le ⟨0, fun B' hB' => hlow s B' hB'⟩ hB
  refine ⟨fun s => Real.sInf_nonneg fun B hB => hlow s B hB, hle, ?_, fun s hs => hle s M (hbase s hs)⟩
  intro s hs ε hε
  obtain ⟨B, ⟨k0, hk0⟩, hBlt⟩ := exists_lt_of_csInf_lt ⟨M, hbase s hs⟩ (lt_add_of_pos_right (E s) hε)
  exact ⟨k0, fun k hk x hx => (hk0 k hk x hx).trans hBlt.le⟩

/-- One recurrence step for envelopes. A finite-scale recurrence
`F_k x ≤ (1/4) sup_{D y x ≤ q R_k} F_k y + K G_k x` on `N ≥ R_k`, together with an asymptotic bound
`g` for `G_k` on `N ≥ s R_k`, gives `E s ≤ (1/4) E (s - q) + K g`. -/
private lemma envelope_step {X : Type} (N : X → ℝ) (D : X → X → ℝ) (R : ℕ → ℕ)
    (F G : ℕ → X → ℝ) (E : ℝ → ℝ) (q K g s : ℝ)
    (hD0 : ∀ x, D x x = 0) (htri : ∀ x y, N x ≤ D y x + N y)
    (hq0 : 0 < q) (hq : q < 1 / 2) (hK : 0 < K) (hs : 1 ≤ s)
    (hEle : ∀ s B, (∃ k0 : ℕ, ∀ k ≥ k0, ∀ x, s * (R k : ℝ) ≤ N x → F k x ≤ B) → E s ≤ B)
    (hEge : ∀ s, 1 / 2 ≤ s → ∀ ε > 0,
      ∃ k0 : ℕ, ∀ k ≥ k0, ∀ x, s * (R k : ℝ) ≤ N x → F k x ≤ E s + ε)
    (hrec : ∃ k0 : ℕ, ∀ k ≥ k0, ∀ x, (R k : ℝ) ≤ N x →
      F k x ≤ (1 / 4 : ℝ) * sSup (F k '' {y | D y x ≤ q * (R k : ℝ)}) + K * G k x)
    (hG : ∀ ε > 0, ∃ k0 : ℕ, ∀ k ≥ k0, ∀ x, s * (R k : ℝ) ≤ N x → G k x ≤ g + ε) :
    E s ≤ (1 / 4 : ℝ) * E (s - q) + K * g := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hKδ : 0 < δ / (2 * K) := by positivity
  obtain ⟨k1, hk1⟩ := hrec
  obtain ⟨k2, hk2⟩ := hEge (s - q) (by linarith) (2 * δ) (by linarith)
  obtain ⟨k3, hk3⟩ := hG (δ / (2 * K)) hKδ
  refine hEle s _ ⟨max k1 (max k2 k3), fun k hk x hx => ?_⟩
  have hkk1 : k1 ≤ k := (le_max_left _ _).trans hk
  have hkk2 : k2 ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkk3 : k3 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hRnn : (0 : ℝ) ≤ (R k : ℝ) := Nat.cast_nonneg _
  have hRx : (R k : ℝ) ≤ N x := le_trans (by nlinarith) hx
  have hsup : sSup (F k '' {y | D y x ≤ q * (R k : ℝ)}) ≤ E (s - q) + 2 * δ := by
    refine csSup_le ⟨F k x, x, ?_, rfl⟩ ?_
    · change D x x ≤ q * (R k : ℝ)
      rw [hD0]
      positivity
    · rintro _ ⟨y, hy, rfl⟩
      have hy' : D y x ≤ q * (R k : ℝ) := hy
      refine hk2 k hkk2 y ?_
      have := htri x y
      linarith
  have hGx := mul_le_mul_of_nonneg_left (hk3 k hkk3 x hx) hK.le
  have hKmul : K * (g + δ / (2 * K)) = K * g + δ / 2 := by field_simp
  have := hk1 k hkk1 x hRx
  linarith

/-- The two envelope recurrences give exponential decay of `max (EV s) (4 K EU s)` with a constant
independent of `s`. -/
private lemma envelope_decay (EU EV : ℝ → ℝ) (m q K C_J M : ℝ)
    (hm : 0 < m) (hq0 : 0 < q) (hq : q < 1 / 2) (hqexp : Real.exp (m * q) < 2)
    (hK : 0 < K) (hCJ : 0 ≤ C_J) (hM : 0 ≤ M)
    (hEV0 : ∀ s, 0 ≤ EV s)
    (hEUM : ∀ s, 1 / 2 ≤ s → EU s ≤ M) (hEVM : ∀ s, 1 / 2 ≤ s → EV s ≤ M)
    (hU : ∀ s, 1 ≤ s → EU s ≤ (1 / 4 : ℝ) * EU (s - q) + K * (C_J * Real.exp (-m * s)))
    (hV : ∀ s, 1 ≤ s → EV s ≤ (1 / 4 : ℝ) * EV (s - q) + K * EU s) :
    ∃ C_P : ℝ, 0 < C_P ∧
      ∀ s, 1 / 2 ≤ s → max (EV s) (4 * K * EU s) ≤ C_P * Real.exp (-m * s) := by
  have hstep : ∀ s : ℝ, 1 ≤ s → max (EV s) (4 * K * EU s) ≤
      (1 / 2) * max (EV (s - q)) (4 * K * EU (s - q)) + (4 * K ^ 2 * C_J) * Real.exp (-m * s) := by
    intro s hs
    have h1 := le_max_left (EV (s - q)) (4 * K * EU (s - q))
    have h2 := le_max_right (EV (s - q)) (4 * K * EU (s - q))
    have h0 : 0 ≤ EV (s - q) := hEV0 _
    have hUs := mul_le_mul_of_nonneg_left (hU s hs) hK.le
    have hVs := hV s hs
    have hexp : 0 ≤ K ^ 2 * C_J * Real.exp (-m * s) := by positivity
    refine max_le ?_ ?_ <;> nlinarith
  have hbase : ∀ s : ℝ, 1 / 2 ≤ s → s < 1 → max (EV s) (4 * K * EU s) ≤ max M (4 * K * M) :=
    fun s hs _ => max_le_max (hEVM s hs) (mul_le_mul_of_nonneg_left (hEUM s hs) (by positivity))
  have hdecay := two_scale_decay_iteration (fun s => max (EV s) (4 * K * EU s)) m q
    (max M (4 * K * M)) (4 * K ^ 2 * C_J) hm hq0 hq hqexp (le_max_of_le_left hM) (by positivity)
    (fun s => le_max_of_le_left (hEV0 s)) hbase hstep
  have hα : 0 < 1 - Real.exp (m * q) / 2 := by linarith
  refine ⟨max M (4 * K * M) * Real.exp m + 4 * K ^ 2 * C_J / (1 - Real.exp (m * q) / 2) + 1,
    ?_, fun s hs => (hdecay s hs).trans ?_⟩
  · have h1 : 0 ≤ max M (4 * K * M) * Real.exp m :=
      mul_nonneg (le_max_of_le_left hM) (Real.exp_pos _).le
    have h2 : 0 ≤ 4 * K ^ 2 * C_J / (1 - Real.exp (m * q) / 2) :=
      div_nonneg (by positivity) hα.le
    linarith
  · exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- **Section 3.2, `(3.3)` geometry and `(3.5)` (`P450–510`, standalone).**
1. *Cube-boundary partition.* The boundary layer `Bd` of the cube of radius `3 L a` about `z ∈ ℤ³`
 splits into `p₂ ≤ 6 (6 L + 1)²` disjoint patches, each nonempty one inside the cube of radius `a`
 about one of its sites `w j`. The layer is disjoint from the cube of radius `L a` and separates
 the open cube from the complement of the closed cube for nearest-neighbor bonds.
2. *Recurrence passage.* Finite-scale recurrences for `U_R`, `V_R` on `|z| ≥ R_k`, the smooth-tail
 bound `(3.4)` for `J_R`, and boundedness on `|z| ≥ R_k / 2` give the recurrences for the
 `limsup sup` envelopes `U_lim`, `V_lim`, the decay `max (V_lim s) (4 K U_lim s) ≤ C_P e^{-m s}`
 with `C_P` independent of `s`, and the uniform finite-`k` bound `(3.5)` for each fixed `s ≥ 1`. -/
theorem sec3_cube_enlargement_partition_and_limsup_uv_recurrence_proof :
    -- Clause 1: concrete `ℤ³` separating cube-boundary partition for the enlargement `(3.3)`
    (∀ (L a : ℕ) (z : ℤ × ℤ × ℤ), 1 ≤ L → 1 ≤ a →
      let cubePts : (ℤ × ℤ × ℤ) → ℤ → Finset (ℤ × ℤ × ℤ) := fun c r =>
        Finset.Icc (c.1 - r) (c.1 + r) ×ˢ Finset.Icc (c.2.1 - r) (c.2.1 + r) ×ˢ
          Finset.Icc (c.2.2 - r) (c.2.2 + r)
      let Bd : Finset (ℤ × ℤ × ℤ) :=
        (cubePts z (3 * (L : ℤ) * (a : ℤ))).filter (fun y =>
          |y.1 - z.1| = 3 * (L : ℤ) * (a : ℤ) ∨ |y.2.1 - z.2.1| = 3 * (L : ℤ) * (a : ℤ) ∨
            |y.2.2 - z.2.2| = 3 * (L : ℤ) * (a : ℤ))
      let Inner : Finset (ℤ × ℤ × ℤ) := cubePts z ((L : ℤ) * (a : ℤ))
      let ClosedOuter : Finset (ℤ × ℤ × ℤ) := cubePts z (3 * (L : ℤ) * (a : ℤ))
      ∃ (p₂ : ℕ) (V_pat : Fin p₂ → Finset (ℤ × ℤ × ℤ)) (w : Fin p₂ → ℤ × ℤ × ℤ),
        p₂ ≤ 6 * (6 * L + 1) ^ 2 ∧
        (∀ i j, i ≠ j → Disjoint (V_pat i) (V_pat j)) ∧
        Finset.univ.biUnion V_pat = Bd ∧
        (∀ j, (V_pat j).Nonempty → w j ∈ Bd ∧ V_pat j ⊆ cubePts (w j) (a : ℤ)) ∧
        (∀ j, |(w j).1 - z.1| ≤ 3 * (L : ℤ) * (a : ℤ) ∧
          |(w j).2.1 - z.2.1| ≤ 3 * (L : ℤ) * (a : ℤ) ∧
          |(w j).2.2 - z.2.2| ≤ 3 * (L : ℤ) * (a : ℤ)) ∧
        Disjoint Inner Bd ∧
        (∀ x ∈ ClosedOuter, x ∉ Bd → ∀ y : ℤ × ℤ × ℤ, y ∉ ClosedOuter →
          |x.1 - y.1| + |x.2.1 - y.2.1| + |x.2.2 - y.2.2| ≠ 1)) ∧
    -- Clause 2: finite-scale `U_R`, `V_R` recurrences to the `limsup sup` envelopes and `(3.5)`
    (∀ (m q K_loc U_init V_init C_J M_bdd : ℝ) (R : ℕ → ℕ)
      (U_R V_R J_R : ℕ → (ℤ × ℤ × ℤ) → ℝ),
      0 < m → 0 < q → q < 1 / 2 → Real.exp (m * q) < 2 → 0 < K_loc →
      0 ≤ U_init → 0 ≤ V_init → 0 ≤ C_J →
      (∀ k, 1 ≤ R k) →
      (∀ k z, 0 ≤ U_R k z) → (∀ k z, 0 ≤ V_R k z) → (∀ k z, 0 ≤ J_R k z) →
      -- Uniform base bounds on `R_k / 2 ≤ |z| < R_k`
      (∀ (k : ℕ) (z : ℤ × ℤ × ℤ),
        (1 / 2 : ℝ) * (R k : ℝ) ≤
          Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) < (R k : ℝ) →
        U_R k z ≤ U_init ∧ V_R k z ≤ V_init) →
      -- Uniform boundedness for `|z| ≥ R_k / 2` (`P467`)
      (∀ (k : ℕ) (z : ℤ × ℤ × ℤ),
        (1 / 2 : ℝ) * (R k : ℝ) ≤
          Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        U_R k z ≤ M_bdd ∧ V_R k z ≤ M_bdd) →
      -- Finite-scale recurrences on `|z| ≥ R_k`
      (∃ k_rec : ℕ, ∀ k ≥ k_rec, ∀ z : ℤ × ℤ × ℤ,
        (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        U_R k z ≤ (1 / 4 : ℝ) * sSup (U_R k '' {w : ℤ × ℤ × ℤ |
            Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
              ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R k : ℝ)}) + K_loc * J_R k z ∧
        V_R k z ≤ (1 / 4 : ℝ) * sSup (V_R k '' {w : ℤ × ℤ × ℤ |
            Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
              ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2) ≤ q * (R k : ℝ)}) + K_loc * U_R k z) →
      -- Smooth-tail bound `(3.4)`
      (∀ s : ℝ, 1 ≤ s → ∀ ε > 0, ∃ k0 : ℕ, ∀ k ≥ k0, ∀ z : ℤ × ℤ × ℤ,
        s * (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        J_R k z ≤ C_J * Real.exp (-m * s) + ε) →
      let U_lim : ℝ → ℝ := fun s => sInf {B : ℝ | ∃ k0 : ℕ, ∀ k ≥ k0, ∀ z : ℤ × ℤ × ℤ,
        s * (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        U_R k z ≤ B}
      let V_lim : ℝ → ℝ := fun s => sInf {B : ℝ | ∃ k0 : ℕ, ∀ k ≥ k0, ∀ z : ℤ × ℤ × ℤ,
        s * (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
        V_R k z ≤ B}
      ∃ C_P : ℝ, 0 < C_P ∧
        (∀ s, 1 ≤ s →
          U_lim s ≤ (1 / 4 : ℝ) * U_lim (s - q) + K_loc * (C_J * Real.exp (-m * s))) ∧
        (∀ s, 1 ≤ s → V_lim s ≤ (1 / 4 : ℝ) * V_lim (s - q) + K_loc * U_lim s) ∧
        (∀ s, 1 / 2 ≤ s →
          max (V_lim s) (4 * K_loc * U_lim s) ≤ C_P * Real.exp (-m * s)) ∧
        -- Sharp `(3.5)`: uniform in `z` for every `k ≥ k_s`
        (∀ s : ℝ, 1 ≤ s → ∃ k_s : ℕ, ∀ k ≥ k_s, ∀ z : ℤ × ℤ × ℤ,
          s * (R k : ℝ) ≤ Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2) →
          V_R k z ≤ (C_P + 1) * Real.exp (-m * s) ∧
          4 * K_loc * U_R k z ≤ (C_P + 1) * Real.exp (-m * s))) := by
  refine ⟨?_, ?_⟩
  · intro L a z hL ha cubePts Bd Inner ClosedOuter
    have haZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
    have hLZ : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
    have hLa : (0 : ℤ) < (L : ℤ) * (a : ℤ) := by positivity
    have hmem : ∀ (c y : ℤ × ℤ × ℤ) (r : ℤ), y ∈ cubePts c r ↔
        |y.1 - c.1| ≤ r ∧ |y.2.1 - c.2.1| ≤ r ∧ |y.2.2 - c.2.2| ≤ r := by
      intro c y r
      simp only [cubePts, Finset.mem_product, Finset.mem_Icc, abs_le]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have hBd : ∀ y, y ∈ Bd ↔ y ∈ cubePts z (3 * (L : ℤ) * (a : ℤ)) ∧
        (|y.1 - z.1| = 3 * (L : ℤ) * (a : ℤ) ∨ |y.2.1 - z.2.1| = 3 * (L : ℤ) * (a : ℤ) ∨
          |y.2.2 - z.2.2| = 3 * (L : ℤ) * (a : ℤ)) := fun y => Finset.mem_filter
    let cell : ℤ → ℤ := fun t => (t + 3 * (L : ℤ) * (a : ℤ)) / (a : ℤ)
    have hcell_mem : ∀ t : ℤ, |t| ≤ 3 * (L : ℤ) * (a : ℤ) → cell t ∈ Finset.Icc (0 : ℤ) (6 * L) := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := abs_le.mp ht
      refine Finset.mem_Icc.mpr ⟨Int.ediv_nonneg (by linarith) haZ.le, ?_⟩
      exact Int.ediv_le_of_le_mul haZ (by linarith)
    have hcell_edge : ∀ t : ℤ, |t| = 3 * (L : ℤ) * (a : ℤ) →
        cell t ∉ Finset.Icc (1 : ℤ) (6 * L - 1) := by
      intro t ht hc
      obtain ⟨hc1, hc2⟩ := Finset.mem_Icc.mp hc
      rcases (abs_eq (by positivity)).mp ht with h1 | h1
      · have hval : cell t = 6 * (L : ℤ) := by
          simp only [cell, h1]
          exact Int.ediv_eq_of_eq_mul_left haZ.ne' (by ring)
        linarith
      · have hval : cell t = 0 := by simp [cell, h1]
        linarith
    let T : Finset (ℤ × ℤ × ℤ) :=
      (Finset.Icc (0 : ℤ) (6 * L) ×ˢ Finset.Icc (0 : ℤ) (6 * L) ×ˢ Finset.Icc (0 : ℤ) (6 * L)) \
        (Finset.Icc (1 : ℤ) (6 * L - 1) ×ˢ Finset.Icc (1 : ℤ) (6 * L - 1) ×ˢ
          Finset.Icc (1 : ℤ) (6 * L - 1))
    let code : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun y =>
      (cell (y.1 - z.1), cell (y.2.1 - z.2.1), cell (y.2.2 - z.2.2))
    have hcode : ∀ y ∈ Bd, code y ∈ T := by
      intro y hy
      obtain ⟨hyc, hye⟩ := (hBd y).mp hy
      obtain ⟨h1, h2, h3⟩ := (hmem _ _ _).mp hyc
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hcell_mem _ h1,
        Finset.mem_product.mpr ⟨hcell_mem _ h2, hcell_mem _ h3⟩⟩, fun hin => ?_⟩
      obtain ⟨hi1, hi23⟩ := Finset.mem_product.mp hin
      obtain ⟨hi2, hi3⟩ := Finset.mem_product.mp hi23
      rcases hye with he | he | he
      · exact hcell_edge _ he hi1
      · exact hcell_edge _ he hi2
      · exact hcell_edge _ he hi3
    have hcell_close : ∀ s t c : ℤ, cell (s - c) = cell (t - c) → |s - t| ≤ (a : ℤ) := by
      intro s t c hst
      have := abs_sub_le_of_ediv_eq haZ hst
      have heq : s - c + 3 * (L : ℤ) * (a : ℤ) - (t - c + 3 * (L : ℤ) * (a : ℤ)) = s - t := by ring
      rwa [heq] at this
    obtain ⟨V_pat, w, hdisj, hunion, hpatch, hwz⟩ := exists_fiber_partition Bd T code hcode z
    refine ⟨T.card, V_pat, w, boundary_cells_card_le hL, hdisj, hunion, ?_, ?_, ?_, ?_⟩
    · intro j hne
      obtain ⟨hwj, hsame⟩ := hpatch j hne
      refine ⟨hwj, fun y hy => (hmem _ _ _).mpr ?_⟩
      have heq := hsame y hy
      simp only [code, Prod.mk.injEq] at heq
      exact ⟨hcell_close _ _ _ heq.1, hcell_close _ _ _ heq.2.1, hcell_close _ _ _ heq.2.2⟩
    · intro j
      rcases hwz j with hwj | hwj
      · exact (hmem _ _ _).mp ((hBd _).mp hwj).1
      · have h0 : (0 : ℤ) ≤ 3 * (L : ℤ) * (a : ℤ) := by positivity
        rw [hwj]
        simp only [sub_self, abs_zero]
        exact ⟨h0, h0, h0⟩
    · refine Finset.disjoint_left.mpr fun y hyI hyB => ?_
      obtain ⟨h1, h2, h3⟩ := (hmem _ _ _).mp hyI
      rcases ((hBd y).mp hyB).2 with he | he | he <;> linarith
    · intro x hx hxB y hy hadj
      obtain ⟨hx1, hx2, hx3⟩ := (hmem _ _ _).mp hx
      obtain ⟨hxe1, hxe23⟩ := not_or.mp fun he => hxB ((hBd x).mpr ⟨hx, he⟩)
      obtain ⟨hxe2, hxe3⟩ := not_or.mp hxe23
      have hx1' := lt_of_le_of_ne hx1 hxe1
      have hx2' := lt_of_le_of_ne hx2 hxe2
      have hx3' := lt_of_le_of_ne hx3 hxe3
      refine hy ((hmem _ _ _).mpr ?_)
      have hn1 := abs_nonneg (x.1 - y.1)
      have hn2 := abs_nonneg (x.2.1 - y.2.1)
      have hn3 := abs_nonneg (x.2.2 - y.2.2)
      have hstep : ∀ p r c : ℤ, |p - c| < 3 * (L : ℤ) * (a : ℤ) → |p - r| ≤ 1 →
          |r - c| ≤ 3 * (L : ℤ) * (a : ℤ) := by
        intro p r c hp hr
        have htri := abs_sub_le r p c
        rw [abs_sub_comm r p] at htri
        linarith [Int.add_one_le_iff.mpr hp]
      exact ⟨hstep _ _ _ hx1' (by linarith), hstep _ _ _ hx2' (by linarith),
        hstep _ _ _ hx3' (by linarith)⟩
  · intro m q K_loc U_init V_init C_J M_bdd R U_R V_R J_R hm hq0 hq hqexp hK _hUi _hVi hCJ _hR
      hU0 hV0 _hJ0 _hbase hbdd hrec hJ U_lim V_lim
    let N : ℤ × ℤ × ℤ → ℝ := fun z =>
      Real.sqrt ((z.1 : ℝ) ^ 2 + (z.2.1 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2)
    let D : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℝ := fun w z =>
      Real.sqrt (((w.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w.2.1 : ℝ) - (z.2.1 : ℝ)) ^ 2 +
        ((w.2.2 : ℝ) - (z.2.2 : ℝ)) ^ 2)
    have hN : ∀ t : ℝ, ∃ x, t ≤ N x := by
      intro t
      obtain ⟨n, hn⟩ := exists_nat_ge t
      refine ⟨((n : ℤ), 0, 0), hn.trans ?_⟩
      simp [N]
    have hD0 : ∀ x, D x x = 0 := fun x => by simp [D]
    have htri : ∀ x y, N x ≤ D y x + N y := sqrt_triangle_int3
    obtain ⟨hUnn, hUle, hUge, hUM⟩ := envelope_props N R U_R M_bdd hN hU0 fun k x hx => (hbdd k x hx).1
    obtain ⟨hVnn, hVle, hVge, hVM⟩ := envelope_props N R V_R M_bdd hN hV0 fun k x hx => (hbdd k x hx).2
    obtain ⟨k_rec, hk_rec⟩ := hrec
    have hUstep : ∀ s, 1 ≤ s →
        U_lim s ≤ (1 / 4 : ℝ) * U_lim (s - q) + K_loc * (C_J * Real.exp (-m * s)) := fun s hs =>
      envelope_step N D R U_R J_R U_lim q K_loc _ s hD0 htri hq0 hq hK hs hUle hUge
        ⟨k_rec, fun k hk x hx => (hk_rec k hk x hx).1⟩ (hJ s hs)
    have hVstep : ∀ s, 1 ≤ s → V_lim s ≤ (1 / 4 : ℝ) * V_lim (s - q) + K_loc * U_lim s := fun s hs =>
      envelope_step N D R V_R U_R V_lim q K_loc _ s hD0 htri hq0 hq hK hs hVle hVge
        ⟨k_rec, fun k hk x hx => (hk_rec k hk x hx).2⟩ (hUge s (by linarith))
    have hM0 : 0 ≤ M_bdd := (hUnn 1).trans (hUM 1 (by norm_num))
    obtain ⟨C_P, hCP, hdecay⟩ := envelope_decay U_lim V_lim m q K_loc C_J M_bdd hm hq0 hq hqexp hK
      hCJ hM0 hVnn hUM hVM hUstep hVstep
    refine ⟨C_P, hCP, hUstep, hVstep, hdecay, fun s hs => ?_⟩
    have hexp : 0 < Real.exp (-m * s) := Real.exp_pos _
    obtain ⟨hVs, hUs⟩ := max_le_iff.mp (hdecay s (by linarith))
    obtain ⟨k1, hk1⟩ := hVge s (by linarith) (Real.exp (-m * s)) hexp
    obtain ⟨k2, hk2⟩ := hUge s (by linarith) (Real.exp (-m * s) / (4 * K_loc)) (by positivity)
    refine ⟨max k1 k2, fun k hk z hz => ⟨?_, ?_⟩⟩
    · have := hk1 k ((le_max_left _ _).trans hk) z hz
      linarith
    · have h4K : 0 ≤ 4 * K_loc := by positivity
      have hmul := mul_le_mul_of_nonneg_left (hk2 k ((le_max_right _ _).trans hk) z hz) h4K
      have hcancel : 4 * K_loc * (U_lim s + Real.exp (-m * s) / (4 * K_loc)) =
          4 * K_loc * U_lim s + Real.exp (-m * s) := by field_simp
      linarith

end IsingStableParticles.Proofs
