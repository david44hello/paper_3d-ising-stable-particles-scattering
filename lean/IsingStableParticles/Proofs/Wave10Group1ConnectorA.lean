-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.Wave2Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import IsingStableParticles.Proofs.FiniteIsing
import IsingStableParticles.Proofs.Wave9PieceABulkMatch

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Metrizable.Basic

public section

namespace IsingStableParticles.Proofs

open MeasureTheory Filter Topology
open scoped BigOperators

/-!
# Section 2, Connector A: bulk law on `ℤ³`, displays `(2.2)`, and the bulk Schur bound

One standalone three-clause theorem, `sec2_g1_connectorA_bulk_law_display22_and_bulk_schur_proof`,
with no new `Defs`.

1. **Bulk law.** A free cube `Q_N(0)` averages a local observable over the boundary conditions of
 any smaller cube inside it, also when the smaller cube is moved by a bijection of `ℤ³` that
 preserves the `ℓ¹` distance (`le_expect_of_forall_condExpect_h23`, `free_cube_le_expect_h23`).
 For `|f| ≤ c`, both `c ∑_v σ_v + f` and `c ∑_v σ_v - f` are increasing, so by FKG the boundary
 condition moves `E[f]` by at most `c` times the total gap of the spin means. This gives
 convergence, translation invariance and inversion invariance at once. Positivity is read off
 from one fixed cube. The measure is a weak limit point, by compactness of the probability
 measures on `{±1}^{ℤ³}`.
2. **Displays `(2.2)`.** `d/dt E_t[σ_i] = ∑_j Cov_t(σ_i, σ_j) ∈ [0, χ]` along the constant field
 `t`, and `E_0[σ_i] = 0` by spin flip. Both bounds pass to the limit of the free cubes.
3. **Row sums and Schur.** Near the origin `(R / l) ^ p_+ ≤ (R / l)²`, and
 `∑_{|v| ≤ R} max(1, |v|)⁻² ≤ 27 R`; the tail is dominated by a product of three geometric sums.
 The variance of a smear is a finite double sum, bounded by Schur's test.
-/

/-! ### Averaging over the boundary of an embedded volume -/

section Embedding

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Let `emb : V → W` carry the couplings and fields of `M` at the sites of `B` to those of `N`, and
let the image of `B` interact only with the image of `V`. If `σ` and `τ` agree off the image of
`B`, then replacing `τ` by `σ` changes both energies by the same amount. -/
private lemma hamiltonian_sub_emb_h23 (M : FiniteIsingModel V) (N : FiniteIsingModel W)
    (emb : V ↪ W) (B : Finset V)
    (hJ : ∀ x ∈ B, ∀ y, N.J (emb x) (emb y) = M.J x y)
    (hJ0 : ∀ x ∈ B, ∀ w, w ∉ Set.range emb → N.J (emb x) w = 0)
    (hh : ∀ x ∈ B, N.h (emb x) = M.h x)
    (σ τ : SpinConfig W) (hστ : ∀ w, w ∉ B.map emb → σ w = τ w) :
    N.hamiltonian σ - N.hamiltonian τ =
      M.hamiltonian (fun x => σ (emb x)) - M.hamiltonian (fun x => τ (emb x)) := by
  have hoff : ∀ x, x ∉ B → σ (emb x) = τ (emb x) := fun x hx =>
    hστ _ fun hmem => hx ((Finset.mem_map' emb).mp hmem)
  have hout : ∀ w, w ∉ Set.range emb → σ w = τ w := fun w hw =>
    hστ _ fun hmem => by
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hmem
      exact hw ⟨x, hx⟩
  have hfield : ∑ x, M.h x * (spinVal (σ (emb x)) - spinVal (τ (emb x))) =
      ∑ w, N.h w * (spinVal (σ w) - spinVal (τ w)) := by
    refine Fintype.sum_of_injective emb emb.injective _ _ (fun w hw => ?_) fun x => ?_
    · rw [hout w hw, sub_self, mul_zero]
    · by_cases hx : x ∈ B
      · rw [hh x hx]
      · rw [hoff x hx, sub_self, mul_zero, mul_zero]
  have hpair : ∑ pp : V × V, M.J pp.1 pp.2 *
        (spinVal (σ (emb pp.1)) * spinVal (σ (emb pp.2)) -
          spinVal (τ (emb pp.1)) * spinVal (τ (emb pp.2))) =
      ∑ qq : W × W, N.J qq.1 qq.2 *
        (spinVal (σ qq.1) * spinVal (σ qq.2) - spinVal (τ qq.1) * spinVal (τ qq.2)) := by
    refine Fintype.sum_of_injective (Prod.map emb emb) (emb.injective.prodMap emb.injective) _ _
      (fun qq hqq => ?_) fun pp => ?_
    · obtain ⟨w₁, w₂⟩ := qq
      dsimp only
      by_cases h1 : w₁ ∈ B.map emb
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h1
        have hw₂ : w₂ ∉ Set.range emb := by
          rintro ⟨y, rfl⟩
          exact hqq ⟨(x, y), rfl⟩
        rw [hJ0 x hx w₂ hw₂, zero_mul]
      · by_cases h2 : w₂ ∈ B.map emb
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp h2
          have hw₁ : w₁ ∉ Set.range emb := by
            rintro ⟨x, rfl⟩
            exact hqq ⟨(x, y), rfl⟩
          rw [N.J_symm, hJ0 y hy w₁ hw₁, zero_mul]
        · rw [hστ w₁ h1, hστ w₂ h2, sub_self, mul_zero]
    · obtain ⟨x, y⟩ := pp
      simp only [Prod.map_apply]
      by_cases hx : x ∈ B
      · rw [hJ x hx y]
      · by_cases hy : y ∈ B
        · rw [N.J_symm, hJ y hy x, M.J_symm]
        · rw [hoff x hx, hoff y hy, sub_self, mul_zero, mul_zero]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hpair
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc] at hfield hpair
  unfold FiniteIsingModel.hamiltonian
  linarith

/-- A lower bound that holds for `E_M[f | σ_F = η]` under every boundary condition `η` passes to the
larger volume: there `f` is averaged over the boundary conditions. -/
private lemma le_expect_of_forall_condExpect_h23 (M : FiniteIsingModel V) (N : FiniteIsingModel W)
    (emb : V ↪ W) (B F : Finset V)
    (hJ : ∀ x ∈ B, ∀ y, N.J (emb x) (emb y) = M.J x y)
    (hJ0 : ∀ x ∈ B, ∀ w, w ∉ Set.range emb → N.J (emb x) w = 0)
    (hh : ∀ x ∈ B, N.h (emb x) = M.h x)
    (hBF : ∀ x, x ∉ B ↔ x ∈ F) (f : SpinConfig V → ℝ) (lo : ℝ)
    (hlo : ∀ η : SpinConfig F, lo ≤ M.condExpect F η f) :
    lo ≤ N.expect (fun σ => f fun x => σ (emb x)) := by
  have hsum : 0 ≤ ∑ σ : SpinConfig W, N.weight σ * ((f fun x => σ (emb x)) - lo) := by
    rw [← Finset.sum_fiberwise Finset.univ
      fun (σ : SpinConfig W) (w : W) => if w ∈ B.map emb then false else σ w]
    refine Finset.sum_nonneg fun κ _ => ?_
    rcases (Finset.univ.filter fun σ : SpinConfig W =>
      (fun w => if w ∈ B.map emb then false else σ w) = κ).eq_empty_or_nonempty with hem | ⟨σ₀, hσ₀⟩
    · rw [hem, Finset.sum_empty]
    have hκ : (fun w => if w ∈ B.map emb then false else σ₀ w) = κ := (Finset.mem_filter.mp hσ₀).2
    have hmem : ∀ σ : SpinConfig W, (σ ∈ Finset.univ.filter fun σ : SpinConfig W =>
        (fun w => if w ∈ B.map emb then false else σ w) = κ) ↔
          ∀ w, w ∉ B.map emb → σ w = σ₀ w := by
      intro σ
      rw [Finset.mem_filter, ← hκ, funext_iff]
      refine ⟨fun hh w hw => ?_, fun hh => ⟨Finset.mem_univ _, fun w => ?_⟩⟩
      · have h1 := hh.2 w
        simpa only [hw, ite_false] using h1
      · by_cases hw : w ∈ B.map emb
        · simp only [hw, ite_true]
        · simp only [hw, ite_false, hh w hw]
    set η : SpinConfig F := fun v => σ₀ (emb v.1) with hη
    set c : ℝ := N.weight σ₀ / M.weight (fun x => σ₀ (emb x)) with hc
    have hc0 : 0 ≤ c := div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hweight : ∀ σ : SpinConfig W, (∀ w, w ∉ B.map emb → σ w = σ₀ w) →
        N.weight σ = c * M.weight (fun x => σ (emb x)) := by
      intro σ hσ
      have hdiff := hamiltonian_sub_emb_h23 M N emb B hJ hJ0 hh σ σ₀ hσ
      rw [hc]
      unfold FiniteIsingModel.weight
      rw [← Real.exp_sub, ← Real.exp_add]
      congr 1
      linarith
    have hpin : ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig W =>
          (fun w => if w ∈ B.map emb then false else σ w) = κ),
          N.weight σ * ((f fun x => σ (emb x)) - lo) =
        ∑ ρ ∈ pinConfigs F η, c * (M.weight ρ * (f ρ - lo)) := by
      refine Finset.sum_nbij' (fun σ x => σ (emb x)) (fun ρ => Function.extend emb ρ σ₀)
        (fun σ hσ => ?_) (fun ρ hρ => ?_) (fun σ hσ => ?_) (fun ρ hρ => ?_) fun σ hσ => ?_
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩
        exact (hmem σ).mp hσ _ fun hv => (hBF v.1).mpr v.2 ((Finset.mem_map' emb).mp hv)
      · refine (hmem _).mpr fun w hw => ?_
        by_cases hr : ∃ x, emb x = w
        · obtain ⟨x, rfl⟩ := hr
          rw [emb.injective.extend_apply]
          have hx : x ∈ F := (hBF x).mp fun hx => hw ((Finset.mem_map' emb).mpr hx)
          exact (Finset.mem_filter.mp hρ).2 ⟨x, hx⟩
        · exact Function.extend_apply' _ _ _ hr
      · funext w
        by_cases hr : ∃ x, emb x = w
        · obtain ⟨x, rfl⟩ := hr
          exact emb.injective.extend_apply _ _ _
        · rw [Function.extend_apply' _ _ _ hr]
          refine ((hmem σ).mp hσ w fun hw => ?_).symm
          obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hw
          exact hr ⟨x, hx⟩
      · funext x
        exact emb.injective.extend_apply _ _ _
      · rw [hweight σ ((hmem σ).mp hσ), mul_assoc]
    rw [hpin, ← Finset.mul_sum]
    refine mul_nonneg hc0 ?_
    have hZ := PieceA.sum_weight_pin_pos M F η
    have hle := (le_div_iff₀ hZ).mp (hlo η)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linarith
  have hN := finiteIsing_partFn_pos N
  have hexp : N.expect (fun σ => f fun x => σ (emb x)) =
      (∑ σ, N.weight σ * f fun x => σ (emb x)) / N.partFn := by
    unfold FiniteIsingModel.expect FiniteIsingModel.prob
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hexp, le_div_iff₀ hN]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  unfold FiniteIsingModel.partFn
  linarith

end Embedding

/-! ### Boundary conditions change a local observable by at most the spin gaps -/

section SpinGap

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma condExpect_add_h23 (M : FiniteIsingModel V) (F : Finset V) (η : SpinConfig F)
    (f g : SpinConfig V → ℝ) :
    M.condExpect F η (fun σ => f σ + g σ) = M.condExpect F η f + M.condExpect F η g := by
  unfold FiniteIsingModel.condExpect
  simp only [mul_add, Finset.sum_add_distrib, add_div]

private lemma condExpect_neg_h23 (M : FiniteIsingModel V) (F : Finset V) (η : SpinConfig F)
    (f : SpinConfig V → ℝ) :
    M.condExpect F η (fun σ => -f σ) = -M.condExpect F η f := by
  unfold FiniteIsingModel.condExpect
  simp only [mul_neg, Finset.sum_neg_distrib, neg_div]

private lemma spinVal_mono_h23 {a b : Bool} (hab : a ≤ b) : spinVal a ≤ spinVal b := by
  revert hab
  cases a <;> cases b <;> simp [spinVal]

private lemma spinVal_gap_h23 {a b : Bool} (hab : a ≤ b) (hne : a ≠ b) :
    spinVal b - spinVal a = 2 := by
  revert hab hne
  cases a <;> cases b <;> simp [spinVal]
  norm_num

omit [Fintype V] [DecidableEq V] in
/-- If `|f| ≤ c` depends only on the spins at the sites `s i`, then `c ∑_i σ_{s i} + f` is
increasing: one strict increase of a spin already contributes `2 c`. -/
private lemma monotone_spinSum_add_h23 {ι : Type*} [Fintype ι] (s : ι → V)
    (f : SpinConfig ι → ℝ) (c : ℝ) (hf : ∀ ρ, |f ρ| ≤ c) :
    Monotone fun σ : SpinConfig V => ∑ i, c * spinVal (σ (s i)) + f fun i => σ (s i) := by
  intro σ τ hle
  have hc : 0 ≤ c := (abs_nonneg _).trans (hf fun _ => false)
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ spinVal (τ (s i)) - spinVal (σ (s i)) :=
    fun i _ => sub_nonneg.mpr (spinVal_mono_h23 (hle (s i)))
  dsimp only
  by_cases heq : (fun i => σ (s i)) = fun i => τ (s i)
  · have h1 : ∀ i, σ (s i) = τ (s i) := fun i => congrFun heq i
    simp only [h1, le_refl]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
    have htwo : 2 ≤ ∑ i, (spinVal (τ (s i)) - spinVal (σ (s i))) :=
      (spinVal_gap_h23 (hle (s i)) hi).ge.trans (Finset.single_le_sum hterm (Finset.mem_univ i))
    have hmul := mul_le_mul_of_nonneg_left htwo hc
    rw [Finset.mul_sum] at hmul
    simp only [mul_sub, Finset.sum_sub_distrib] at hmul
    have h1 := (abs_le.mp (hf fun i => τ (s i))).1
    have h2 := (abs_le.mp (hf fun i => σ (s i))).2
    linarith

/-- Changing the boundary condition moves the conditional mean of a local observable by at most its
bound times the total gap of the spin means between the two extreme boundary conditions. -/
private lemma abs_condExpect_sub_le_h23 (M : FiniteIsingModel V) (F : Finset V) {ι : Type*}
    [Fintype ι] (s : ι → V) (f : SpinConfig ι → ℝ) (c : ℝ) (hf : ∀ ρ, |f ρ| ≤ c)
    (η : SpinConfig F) :
    |M.condExpect F η (fun σ => f fun i => σ (s i)) -
        M.condExpect F (fun _ => false) (fun σ => f fun i => σ (s i))| ≤
      ∑ i, c * (M.condExpect F (fun _ => true) (fun σ => spinVal (σ (s i))) -
        M.condExpect F (fun _ => false) fun σ => spinVal (σ (s i))) := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hf fun _ => false)
  have hlin : ∀ (ζ : SpinConfig F) (g : SpinConfig V → ℝ),
      M.condExpect F ζ (fun σ => ∑ i, c * spinVal (σ (s i)) + g σ) =
        ∑ i, c * M.condExpect F ζ (fun σ => spinVal (σ (s i))) + M.condExpect F ζ g := by
    intro ζ g
    rw [condExpect_add_h23, PieceA.condExpect_sum M F ζ Finset.univ (fun _ => c)
      fun i σ => spinVal (σ (s i))]
  have hplus := condExpect_monotone_in_pin M _ (monotone_spinSum_add_h23 s f c hf) F
    (fun _ => false) η fun _ => Bool.false_le _
  have hminus := condExpect_monotone_in_pin M _
    (monotone_spinSum_add_h23 s (fun ρ => -f ρ) c fun ρ => by rw [abs_neg]; exact hf ρ) F
    (fun _ => false) η fun _ => Bool.false_le _
  have hspin : ∑ i, c * M.condExpect F η (fun σ => spinVal (σ (s i))) ≤
      ∑ i, c * M.condExpect F (fun _ => true) (fun σ => spinVal (σ (s i))) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (condExpect_monotone_in_pin M _ (fun _ _ h => spinVal_mono_h23 (h (s i))) F η
        (fun _ => true) fun _ => Bool.le_true _) hc
  rw [hlin, hlin] at hplus hminus
  rw [condExpect_neg_h23, condExpect_neg_h23] at hminus
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [abs_le]
  constructor <;> linarith

end SpinGap

/-! ### Free cubes inside larger free cubes -/

section Cubes

/-- A bijection of `ℤ³` that preserves the `ℓ¹` distance: translations and `x ↦ -x`. -/
private def IsLatticeSymm (g : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ)) : Prop :=
  Function.Bijective g ∧ ∀ u v : ℤ × ℤ × ℤ,
    |(g u).1 - (g v).1| + |(g u).2.1 - (g v).2.1| + |(g u).2.2 - (g v).2.2| =
      |u.1 - v.1| + |u.2.1 - v.2.1| + |u.2.2 - v.2.2|

/-- Extension of a finite configuration to `ℤ³` by `false`. -/
private def extendCfg {Λ : Finset (ℤ × ℤ × ℤ)} (σ : SpinConfig ↥Λ) : (ℤ × ℤ × ℤ) → Bool :=
  fun x => if hx : x ∈ Λ then σ ⟨x, hx⟩ else false

private lemma isLatticeSymm_id_h23 : IsLatticeSymm fun x => x :=
  ⟨Function.bijective_id, fun _ _ => rfl⟩

private lemma isLatticeSymm_shift_h23 (a : ℤ × ℤ × ℤ) :
    IsLatticeSymm fun x => (x.1 + a.1, x.2.1 + a.2.1, x.2.2 + a.2.2) := by
  refine ⟨⟨fun x y hxy => ?_, fun y => ⟨(y.1 - a.1, y.2.1 - a.2.1, y.2.2 - a.2.2), ?_⟩⟩,
    fun u v => ?_⟩
  · simp only [Prod.mk.injEq, add_left_inj] at hxy
    exact Prod.ext hxy.1 (Prod.ext hxy.2.1 hxy.2.2)
  · simp only [sub_add_cancel]
  · simp only [add_sub_add_right_eq_sub]

private lemma isLatticeSymm_neg_h23 : IsLatticeSymm fun x => (-x.1, -x.2.1, -x.2.2) := by
  refine ⟨⟨fun x y hxy => ?_, fun y => ⟨(-y.1, -y.2.1, -y.2.2), ?_⟩⟩, fun u v => ?_⟩
  · simp only [Prod.mk.injEq, neg_inj] at hxy
    exact Prod.ext hxy.1 (Prod.ext hxy.2.1 hxy.2.2)
  · simp only [neg_neg]
  · simp only [neg_sub_neg]
    rw [abs_sub_comm v.1, abs_sub_comm v.2.1, abs_sub_comm v.2.2]

/-- Every finite set lies in all large cubes. -/
private lemma exists_cube_superset_h23 (T : Finset (ℤ × ℤ × ℤ)) :
    ∃ n0 : ℕ, ∀ n ≥ n0, T ⊆ PieceA.cubePts (0, 0, 0) n := by
  refine ⟨T.sup fun x => x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs, fun n hn x hx => ?_⟩
  have hle : x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs ≤ n :=
    (Finset.le_sup (f := fun x : ℤ × ℤ × ℤ => x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs) hx).trans hn
  rw [PieceA.mem_cubePts]
  simp only [abs_le]
  omega

/-- If a lattice symmetry `g` maps `Q_{n+1}(0)` into `Q_N(0)`, then a lower bound for a local
observable on `Q_{n+1}(0)` under all boundary conditions on its faces also holds for the free cube
`Q_N(0)`, with the observable moved by `g`. -/
private lemma free_cube_le_expect_h23 (β h : ℝ) (hβ : 0 ≤ β) {g : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ)}
    (hg : IsLatticeSymm g) {r N : ℕ}
    (hN : ∀ x ∈ PieceA.cubePts (0, 0, 0) r, g x ∈ PieceA.cubePts (0, 0, 0) N)
    {S : Finset (ℤ × ℤ × ℤ)} (hS : S ⊆ PieceA.cubePts (0, 0, 0) r) (f : SpinConfig ↥S → ℝ) (lo : ℝ)
    (hlo : ∀ η, lo ≤ (PieceA.freeCubeModel (0, 0, 0) r β h hβ).condExpect
      (PieceA.cubeFaces_sub (0, 0, 0) r) η fun σ => f fun v => σ ⟨v.1, hS v.2⟩) :
    lo ≤ (PieceA.freeCubeModel (0, 0, 0) N β h hβ).expect
      fun σ => f fun v => extendCfg σ (g v.1) := by
  let emb : ↥(PieceA.cubePts (0, 0, 0) r) ↪ ↥(PieceA.cubePts (0, 0, 0) N) :=
    ⟨fun x => ⟨g x.1, hN x.1 x.2⟩, fun x y hxy =>
      Subtype.ext (hg.1.1 (congrArg Subtype.val hxy))⟩
  have hres := le_expect_of_forall_condExpect_h23 (PieceA.freeCubeModel (0, 0, 0) r β h hβ)
    (PieceA.freeCubeModel (0, 0, 0) N β h hβ) emb
    (Finset.univ.filter fun x => x.1 ∉ PieceA.cubeFaces (0, 0, 0) r)
    (PieceA.cubeFaces_sub (0, 0, 0) r) (fun x _ y => ?_) (fun x hx w hw => ?_) (fun _ _ => rfl)
    (fun x => ?_) (fun σ => f fun v => σ ⟨v.1, hS v.2⟩) lo hlo
  · refine hres.trans (le_of_eq (congrArg _ (funext fun σ => congrArg f (funext fun v => ?_))))
    unfold extendCfg
    rw [dite_eq_left (hN v.1 (hS v.2))]
    rfl
  · refine if_congr ?_ rfl rfl
    rw [← hg.2 x.1 y.1]
    exact Iff.rfl
  · refine ite_eq_right fun hone => hw ?_
    obtain ⟨y, hy⟩ := hg.1.2 w.1
    have hdist := hg.2 x.1 y
    rw [hy] at hdist
    have hone' : |x.1.1 - y.1| + |x.1.2.1 - y.2.1| + |x.1.2.2 - y.2.2| = 1 := hdist.symm.trans hone
    have hint := (PieceA.mem_cubePts_iff_int_or_faces.mp x.2).resolve_right
      (Finset.mem_filter.mp hx).2
    have hlt := (Finset.mem_filter.mp hint).2
    have h1 : |x.1.1 - y.1| ≤ 1 := by
      linarith [abs_nonneg (x.1.2.1 - y.2.1), abs_nonneg (x.1.2.2 - y.2.2)]
    have h2 : |x.1.2.1 - y.2.1| ≤ 1 := by
      linarith [abs_nonneg (x.1.1 - y.1), abs_nonneg (x.1.2.2 - y.2.2)]
    have h3 : |x.1.2.2 - y.2.2| ≤ 1 := by
      linarith [abs_nonneg (x.1.1 - y.1), abs_nonneg (x.1.2.1 - y.2.1)]
    have hyr : y ∈ PieceA.cubePts (0, 0, 0) r := by
      rw [PieceA.mem_cubePts]
      simp only [abs_le, abs_lt] at h1 h2 h3 hlt ⊢
      omega
    exact ⟨⟨y, hyr⟩, Subtype.ext hy⟩
  · rw [PieceA.cubeFaces_sub, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, not_not]

/-- If the gap of every spin mean between the two extreme boundary conditions vanishes, then the
means of a local observable in the free cubes converge, and moving the observable by a lattice
symmetry does not change the limit. -/
private lemma exists_local_limit_h23 (β h : ℝ) (hβ : 0 ≤ β)
    (hgap : ∀ v : ℤ × ℤ × ℤ, ∃ m_seq : ℕ → ℝ, Tendsto m_seq atTop (𝓝 0) ∧
      ∀ n : ℕ, v ∈ PieceA.cubePts (0, 0, 0) n → ∀ hv1 : v ∈ PieceA.cubePts (0, 0, 0) (n + 1),
        (PieceA.freeCubeModel (0, 0, 0) (n + 1) β h hβ).condExpect
            (PieceA.cubeFaces_sub (0, 0, 0) (n + 1)) (fun _ => true)
            (fun σ => spinVal (σ ⟨v, hv1⟩)) -
          (PieceA.freeCubeModel (0, 0, 0) (n + 1) β h hβ).condExpect
            (PieceA.cubeFaces_sub (0, 0, 0) (n + 1)) (fun _ => false)
            (fun σ => spinVal (σ ⟨v, hv1⟩)) ≤ 2 * m_seq n)
    (S : Finset (ℤ × ℤ × ℤ)) (f : SpinConfig ↥S → ℝ) :
    ∃ L : ℝ, ∀ g, IsLatticeSymm g →
      Tendsto (fun N => (PieceA.freeCubeModel (0, 0, 0) N β h hβ).expect
        fun σ => f fun v => extendCfg σ (g v.1)) atTop (𝓝 L) := by
  choose m hm0 hm using hgap
  set c : ℝ := ∑ ρ, |f ρ| with hc
  have hf : ∀ ρ, |f ρ| ≤ c := fun ρ =>
    Finset.single_le_sum (f := fun ρ => |f ρ|) (fun ρ _ => abs_nonneg (f ρ)) (Finset.mem_univ ρ)
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hf fun _ => false)
  set err : ℕ → ℝ := fun n => ∑ v : ↥S, c * (2 * m v.1 n) with herr
  have herr0 : Tendsto err atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset ↥S)
      fun v _ => ((hm0 v.1).const_mul 2).const_mul c
    simpa only [mul_zero, Finset.sum_const_zero] using h1
  -- all large free cubes agree up to `err n`, uniformly over the symmetries
  have hkey : ∀ n, S ⊆ PieceA.cubePts (0, 0, 0) n → ∃ ctr : ℝ, ∀ g, IsLatticeSymm g → ∀ N,
      (∀ x ∈ PieceA.cubePts (0, 0, 0) (n + 1), g x ∈ PieceA.cubePts (0, 0, 0) N) →
        |(PieceA.freeCubeModel (0, 0, 0) N β h hβ).expect
          (fun σ => f fun v => extendCfg σ (g v.1)) - ctr| ≤ err n := by
    intro n hSn
    have hS : S ⊆ PieceA.cubePts (0, 0, 0) (n + 1) := fun x hx => by
      have hxn := PieceA.mem_cubePts.mp (hSn hx)
      rw [PieceA.mem_cubePts]
      push_cast
      exact ⟨by linarith [hxn.1], by linarith [hxn.2.1], by linarith [hxn.2.2]⟩
    set M := PieceA.freeCubeModel (0, 0, 0) (n + 1) β h hβ with hM
    have hb : ∀ η, |M.condExpect (PieceA.cubeFaces_sub (0, 0, 0) (n + 1)) η
          (fun σ => f fun v => σ ⟨v.1, hS v.2⟩) -
        M.condExpect (PieceA.cubeFaces_sub (0, 0, 0) (n + 1)) (fun _ => false)
          (fun σ => f fun v => σ ⟨v.1, hS v.2⟩)| ≤ err n := by
      intro η
      refine (abs_condExpect_sub_le_h23 M _ (fun v : ↥S => ⟨v.1, hS v.2⟩) f c hf η).trans ?_
      exact Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (hm v.1 n (hSn v.2) (hS v.2)) hc0
    refine ⟨M.condExpect (PieceA.cubeFaces_sub (0, 0, 0) (n + 1)) (fun _ => false)
      (fun σ => f fun v => σ ⟨v.1, hS v.2⟩), fun g hg N hN => ?_⟩
    have hlow := free_cube_le_expect_h23 β h hβ hg hN hS f
      (M.condExpect (PieceA.cubeFaces_sub (0, 0, 0) (n + 1)) (fun _ => false)
        (fun σ => f fun v => σ ⟨v.1, hS v.2⟩) - err n) fun η => by
          linarith [(abs_le.mp (hb η)).1]
    have hupp := free_cube_le_expect_h23 β h hβ hg hN hS (fun ρ => -f ρ)
      (-(M.condExpect (PieceA.cubeFaces_sub (0, 0, 0) (n + 1)) (fun _ => false)
        (fun σ => f fun v => σ ⟨v.1, hS v.2⟩) + err n)) fun η => by
          rw [condExpect_neg_h23, neg_le_neg_iff]
          linarith [(abs_le.mp (hb η)).2]
    have hneg : (PieceA.freeCubeModel (0, 0, 0) N β h hβ).expect
        (fun σ => -f fun v => extendCfg σ (g v.1)) =
        -(PieceA.freeCubeModel (0, 0, 0) N β h hβ).expect
          fun σ => f fun v => extendCfg σ (g v.1) := by
      unfold FiniteIsingModel.expect
      simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hneg] at hupp
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨n0, hn0⟩ := exists_cube_superset_h23 S
  have hlarge : ∀ (g : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ)) (n : ℕ), ∃ N0, ∀ N ≥ N0,
      ∀ x ∈ PieceA.cubePts (0, 0, 0) (n + 1), g x ∈ PieceA.cubePts (0, 0, 0) N := by
    intro g n
    obtain ⟨N0, hN0⟩ := exists_cube_superset_h23 ((PieceA.cubePts (0, 0, 0) (n + 1)).image g)
    exact ⟨N0, fun N hN x hx => hN0 N hN (Finset.mem_image_of_mem g hx)⟩
  have hsmall : ∀ ε > 0, ∃ n ≥ n0, err n < ε := fun ε hε =>
    ((eventually_ge_atTop n0).and (herr0.eventually_lt_const hε)).exists
  have hcauchy : CauchySeq fun N => (PieceA.freeCubeModel (0, 0, 0) N β h hβ).expect
      fun σ => f fun v => extendCfg σ v.1 := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n, hn, hlt⟩ := hsmall (ε / 2) (half_pos hε)
    obtain ⟨ctr, hctr⟩ := hkey n (hn0 n hn)
    obtain ⟨N0, hN0⟩ := hlarge (fun x => x) n
    refine ⟨N0, fun N hN => ?_⟩
    have h1 := abs_le.mp (hctr _ isLatticeSymm_id_h23 N (hN0 N hN))
    have h2 := abs_le.mp (hctr _ isLatticeSymm_id_h23 N0 (hN0 N0 le_rfl))
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, fun g hg => Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨n, hn, hlt⟩ := hsmall (ε / 2) (half_pos hε)
  obtain ⟨ctr, hctr⟩ := hkey n (hn0 n hn)
  obtain ⟨N0, hN0⟩ := hlarge (fun x => x) n
  obtain ⟨N1, hN1⟩ := hlarge g n
  have hLctr : |L - ctr| ≤ err n := le_of_tendsto (hL.sub_const ctr).abs
    (eventually_atTop.mpr ⟨N0, fun N hN => hctr _ isLatticeSymm_id_h23 N (hN0 N hN)⟩)
  refine ⟨N1, fun N hN => ?_⟩
  have h1 := abs_le.mp (hctr g hg N (hN1 N hN))
  have h2 := abs_le.mp hLctr
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Every assignment on a finite set keeps a positive probability in all large free cubes: it is
bounded below by its smallest conditional probability in one fixed cube. -/
private lemma exists_pos_lower_h23 (β h : ℝ) (hβ : 0 ≤ β) (S : Finset (ℤ × ℤ × ℤ))
    (τ : SpinConfig ↥S) :
    ∃ δ > 0, ∀ᶠ N in atTop, δ ≤ (PieceA.freeCubeModel (0, 0, 0) N β h hβ).expect
      fun σ => if (fun v : ↥S => extendCfg σ v.1) = τ then (1 : ℝ) else 0 := by
  obtain ⟨n, hn⟩ := exists_cube_superset_h23 S
  have hSn := hn n le_rfl
  have hS : S ⊆ PieceA.cubePts (0, 0, 0) (n + 1) := hn (n + 1) (Nat.le_succ n)
  set M := PieceA.freeCubeModel (0, 0, 0) (n + 1) β h hβ with hM
  set F := PieceA.cubeFaces_sub (0, 0, 0) (n + 1) with hF
  have hpos : ∀ η : SpinConfig ↥F, 0 < M.condExpect F η
      fun σ => if (fun v : ↥S => σ ⟨v.1, hS v.2⟩) = τ then (1 : ℝ) else 0 := by
    intro η
    refine PieceA.condExpect_indicator_pos M F η
      (fun σ => (fun v : ↥S => σ ⟨v.1, hS v.2⟩) = τ)
      ⟨fun x => if hx : x.1 ∈ S then τ ⟨x.1, hx⟩ else if hy : x ∈ F then η ⟨x, hy⟩ else false,
        fun v => ?_, funext fun v => ?_⟩
    · have hv : v.1.1 ∉ S := fun hv => by
        have h1 := PieceA.mem_cubePts.mp (hSn hv)
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp v.2).2).2
        push_cast at h2
        rcases h2 with h2 | h2 | h2 <;> linarith [h1.1, h1.2.1, h1.2.2]
      dsimp only
      rw [dite_eq_right hv, dite_eq_left v.2]
    · dsimp only
      rw [dite_eq_left v.2]
  obtain ⟨η₀, -, hη₀⟩ := Finset.exists_min_image (Finset.univ : Finset (SpinConfig ↥F))
    (fun η => M.condExpect F η
      fun σ => if (fun v : ↥S => σ ⟨v.1, hS v.2⟩) = τ then (1 : ℝ) else 0)
    ⟨fun _ => false, Finset.mem_univ _⟩
  refine ⟨_, hpos η₀, ?_⟩
  obtain ⟨N0, hN0⟩ := exists_cube_superset_h23 (PieceA.cubePts (0, 0, 0) (n + 1))
  refine eventually_atTop.mpr ⟨N0, fun N hN => ?_⟩
  exact free_cube_le_expect_h23 β h hβ isLatticeSymm_id_h23 (fun x hx => hN0 N hN hx) hS
    (fun ρ => if ρ = τ then (1 : ℝ) else 0) _ fun η => hη₀ η (Finset.mem_univ η)

end Cubes

/-! ### The bulk law as a weak limit -/

section BulkLaw

/-- The finite-volume laws, extended by `false`, have a weak limit point `μ`. If the probabilities
of a clopen event converge, then `μ` gives it the limit. -/
private lemma exists_weak_limit_h23 {Λ : ℕ → Finset (ℤ × ℤ × ℤ)}
    (M : ∀ n, FiniteIsingModel ↥(Λ n)) :
    ∃ (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) (_ : IsProbabilityMeasure μ),
      ∀ (C : Set ((ℤ × ℤ × ℤ) → Bool)) [DecidablePred (· ∈ C)] (L : ℝ), IsClopen C →
        Tendsto (fun n => (M n).expect fun σ => if extendCfg σ ∈ C then (1 : ℝ) else 0)
          atTop (𝓝 L) → (μ C).toReal = L := by
  have hprob : ∀ n, IsProbabilityMeasure (∑ σ : SpinConfig ↥(Λ n),
      ENNReal.ofReal ((M n).prob σ) • Measure.dirac (extendCfg σ)) := by
    intro n
    refine ⟨?_⟩
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => (finiteIsing_prob_pos (M n) σ).le,
      finiteIsing_sum_prob, ENNReal.ofReal_one]
  let ν : ℕ → ProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) := fun n => ⟨_, hprob n⟩
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.ultrafilter_le_nhds (U.map ν)
    (by rw [Filter.principal_univ]; exact le_top)
  have hlim : Tendsto ν U (𝓝 μ) := hμ
  refine ⟨μ, μ.2, fun C _ L hC hL => ?_⟩
  have h1 := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hlim hC
  have h2 : Tendsto (fun n => ((ν n C : NNReal) : ℝ)) U (𝓝 ((μ C : NNReal) : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp h1
  have hval : ∀ n, ((ν n C : NNReal) : ℝ) =
      (M n).expect fun σ => if extendCfg σ ∈ C then (1 : ℝ) else 0 := by
    intro n
    have h3 : ((ν n C : NNReal) : ℝ) = ((∑ σ : SpinConfig ↥(Λ n),
        ENNReal.ofReal ((M n).prob σ) • Measure.dirac (extendCfg σ)) C).toReal := rfl
    rw [h3]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum fun σ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)]
    unfold FiniteIsingModel.expect
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (finiteIsing_prob_pos (M n) σ).le,
      Measure.dirac_apply' _ hC.isOpen.measurableSet]
    dsimp only
    by_cases hσ : extendCfg σ ∈ C
    · rw [Set.indicator_of_mem hσ, ite_eq_left hσ, Pi.one_apply, ENNReal.toReal_one]
    · rw [Set.indicator_of_notMem hσ, ite_eq_right hσ, ENNReal.toReal_zero]
  simp only [hval] at h2
  exact tendsto_nhds_unique h2 (hL.mono_left (Ultrafilter.of_le atTop))

private lemma isClopen_cylinder_h23 {ι : Type*} [Finite ι] (s : ι → ℤ × ℤ × ℤ) (τ : ι → Bool) :
    IsClopen {σ : (ℤ × ℤ × ℤ) → Bool | ∀ i, σ (s i) = τ i} := by
  have hset : {σ : (ℤ × ℤ × ℤ) → Bool | ∀ i, σ (s i) = τ i} =
      ⋂ i, (fun σ : (ℤ × ℤ × ℤ) → Bool => σ (s i)) ⁻¹' {τ i} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
  rw [hset]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_discrete {τ i}).preimage (continuous_apply (s i))

/-- Clause A1: the bulk law, its positive marginals, its invariance, and the free-cube
exhaustion. -/
private lemma bulk_law_h23 (β h : ℝ) (hβ : 0 ≤ β)
    (hgap : ∀ v : ℤ × ℤ × ℤ, ∃ m_seq : ℕ → ℝ, Tendsto m_seq atTop (𝓝 0) ∧
      ∀ n : ℕ, v ∈ PieceA.cubePts (0, 0, 0) n → ∀ hv1 : v ∈ PieceA.cubePts (0, 0, 0) (n + 1),
        (PieceA.freeCubeModel (0, 0, 0) (n + 1) β h hβ).condExpect
            (PieceA.cubeFaces_sub (0, 0, 0) (n + 1)) (fun _ => true)
            (fun σ => spinVal (σ ⟨v, hv1⟩)) -
          (PieceA.freeCubeModel (0, 0, 0) (n + 1) β h hβ).condExpect
            (PieceA.cubeFaces_sub (0, 0, 0) (n + 1)) (fun _ => false)
            (fun σ => spinVal (σ ⟨v, hv1⟩)) ≤ 2 * m_seq n) :
    ∃ (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) (_ : IsProbabilityMeasure μ),
      (∀ (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        0 < (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      (∀ (shift : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        (μ {σ | ∀ v : ↥S,
            σ (v.1.1 + shift.1, v.1.2.1 + shift.2.1, v.1.2.2 + shift.2.2) = τ v}).toReal =
          (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      (∀ (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
        (μ {σ | ∀ v : ↥S, σ (-v.1.1, -v.1.2.1, -v.1.2.2) = τ v}).toReal =
          (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
      ∀ S : Finset (ℤ × ℤ × ℤ),
        ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ PieceA.cubePts (0, 0, 0) n) ∧
          ∀ τ : SpinConfig ↥S,
            Tendsto (fun n =>
              if hS : S ⊆ PieceA.cubePts (0, 0, 0) n then
                ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) =>
                    ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                  (PieceA.freeCubeModel (0, 0, 0) n β h hβ).prob σ
              else 0) atTop (𝓝 ((μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal)) := by
  obtain ⟨μ, hμ, hweak⟩ := exists_weak_limit_h23
    fun n => PieceA.freeCubeModel (0, 0, 0) n β h hβ
  have hcyl : ∀ (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S), ∃ L : ℝ, 0 < L ∧
      Tendsto (fun N => (PieceA.freeCubeModel (0, 0, 0) N β h hβ).expect
        fun σ => if (fun v : ↥S => extendCfg σ v.1) = τ then (1 : ℝ) else 0) atTop (𝓝 L) ∧
      ∀ g, IsLatticeSymm g → (μ {σ | ∀ v : ↥S, σ (g v.1) = τ v}).toReal = L := by
    intro S τ
    obtain ⟨L, hL⟩ := exists_local_limit_h23 β h hβ hgap S fun ρ => if ρ = τ then (1 : ℝ) else 0
    obtain ⟨δ, hδ, hδN⟩ := exists_pos_lower_h23 β h hβ S τ
    refine ⟨L, hδ.trans_le (ge_of_tendsto (hL (fun x => x) isLatticeSymm_id_h23) hδN),
      hL (fun x => x) isLatticeSymm_id_h23, fun g hg => ?_⟩
    let _ : DecidablePred (· ∈ {σ : (ℤ × ℤ × ℤ) → Bool | ∀ v : ↥S, σ (g v.1) = τ v}) :=
      Classical.decPred _
    refine hweak _ L (isClopen_cylinder_h23 (fun v : ↥S => g v.1) τ) ?_
    refine (hL g hg).congr fun N => congrArg _ (funext fun σ => if_congr ?_ rfl rfl)
    exact funext_iff
  refine ⟨μ, hμ, fun S τ => ?_, fun a S τ => ?_, fun S τ => ?_, fun S => ?_⟩
  · obtain ⟨L, hL0, -, hL⟩ := hcyl S τ
    rw [hL (fun x => x) isLatticeSymm_id_h23]
    exact hL0
  · obtain ⟨L, -, -, hL⟩ := hcyl S τ
    exact (hL _ (isLatticeSymm_shift_h23 a)).trans (hL (fun x => x) isLatticeSymm_id_h23).symm
  · obtain ⟨L, -, -, hL⟩ := hcyl S τ
    exact (hL _ isLatticeSymm_neg_h23).trans (hL (fun x => x) isLatticeSymm_id_h23).symm
  · obtain ⟨n0, hn0⟩ := exists_cube_superset_h23 S
    refine ⟨n0, hn0, fun τ => ?_⟩
    obtain ⟨L, -, hlim, hL⟩ := hcyl S τ
    rw [hL (fun x => x) isLatticeSymm_id_h23]
    refine hlim.congr' (eventually_atTop.mpr ⟨n0, fun n hn => ?_⟩)
    have hS := hn0 n hn
    dsimp only
    rw [dite_eq_left hS, Finset.sum_filter]
    unfold FiniteIsingModel.expect
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hiff : (fun v : ↥S => extendCfg σ v.1) = τ ↔ ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v := by
      rw [funext_iff]
      refine forall_congr' fun v => ?_
      rw [extendCfg, dite_eq_left (hS v.2)]
    dsimp only
    by_cases hp : ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v
    · rw [ite_eq_left (hiff.mpr hp), ite_eq_left hp, mul_one]
    · rw [ite_eq_right fun h1 => hp (hiff.mp h1), ite_eq_right hp, mul_zero]

end BulkLaw

/-! ### The magnetization in a small field -/

section Field

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma expect_eq_div_h23 (M : FiniteIsingModel V) (F : SpinConfig V → ℝ) :
    M.expect F = (∑ σ, M.weight σ * F σ) / M.partFn := by
  unfold FiniteIsingModel.expect FiniteIsingModel.prob
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- `d/dt E_t[F] = Cov_t(F, ∑_j σ_j)` for a family of models with constant field `t`. -/
private lemma hasDerivAt_expect_field_h23 (M : ℝ → FiniteIsingModel V)
    (hJ : ∀ s t, (M s).J = (M t).J) (hh : ∀ t v, (M t).h v = t) (F : SpinConfig V → ℝ) (t : ℝ) :
    HasDerivAt (fun s => (M s).expect F) ((M t).cov F fun σ => ∑ j, spinVal (σ j)) t := by
  obtain ⟨w₀, hweight⟩ : ∃ w₀ : SpinConfig V → ℝ, ∀ s σ,
      (M s).weight σ = w₀ σ * Real.exp (s * ∑ j, spinVal (σ j)) := by
    refine ⟨(M 0).weight, fun s σ => ?_⟩
    unfold FiniteIsingModel.weight FiniteIsingModel.hamiltonian
    rw [← Real.exp_add, hJ s 0]
    simp only [hh, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  have hsum : ∀ G : SpinConfig V → ℝ, HasDerivAt (fun s => ∑ σ, (M s).weight σ * G σ)
      (∑ σ, (M t).weight σ * (G σ * ∑ j, spinVal (σ j))) t := by
    intro G
    simp only [hweight]
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have hexp := ((hasDerivAt_id t).mul_const (∑ j, spinVal (σ j))).exp
    refine ((hexp.const_mul (w₀ σ)).mul_const (G σ)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hZ : HasDerivAt (fun s => (M s).partFn)
      (∑ σ, (M t).weight σ * ∑ j, spinVal (σ j)) t := by
    have h1 := hsum fun _ => 1
    simp only [mul_one, one_mul] at h1
    exact h1
  have hne := (finiteIsing_partFn_pos (M t)).ne'
  have hquot := (hsum F).fun_div hZ hne
  simp only [← expect_eq_div_h23] at hquot
  refine hquot.congr_deriv ?_
  unfold FiniteIsingModel.cov
  simp only [expect_eq_div_h23]
  field_simp

private lemma cov_sum_right_h23 (M : FiniteIsingModel V) (F : SpinConfig V → ℝ) :
    M.cov F (fun σ => ∑ j, spinVal (σ j)) = ∑ j, M.cov F fun σ => spinVal (σ j) := by
  unfold FiniteIsingModel.cov FiniteIsingModel.expect
  simp only [Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_comm

/-- Without a field the spin means vanish. -/
private lemma expect_spin_zero_field_h23 (M : FiniteIsingModel V) (hh : ∀ v, M.h v = 0) (i : V) :
    M.expect (fun σ => spinVal (σ i)) = 0 := by
  have hflip : ∀ b : Bool, spinVal (!b) = -spinVal b := by
    intro b
    cases b <;> simp [spinVal]
  have hweight : ∀ σ : SpinConfig V, M.weight (fun v => !σ v) = M.weight σ := by
    intro σ
    unfold FiniteIsingModel.weight FiniteIsingModel.hamiltonian
    simp only [hflip, hh, zero_mul, mul_neg, neg_mul, neg_neg, neg_zero]
  have hneg : M.expect (fun σ => spinVal (σ i)) = -M.expect fun σ => spinVal (σ i) := by
    unfold FiniteIsingModel.expect
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun σ v => !σ v) (fun σ v => !σ v) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _) (fun σ _ => funext fun v => Bool.not_not (σ v))
      (fun σ _ => funext fun v => Bool.not_not (σ v)) fun σ _ => ?_
    unfold FiniteIsingModel.prob
    dsimp only
    rw [hweight, hflip]
    ring
  linarith

/-- `|E_t[σ_i]| ≤ |t| χ` when all row sums of the spin covariances are in `[0, χ]`, for every
constant field. -/
private lemma abs_expect_spin_le_h23 (M : ℝ → FiniteIsingModel V)
    (hJ : ∀ s t, (M s).J = (M t).J) (hh : ∀ t v, (M t).h v = t) (i : V) (χ : ℝ)
    (hnn : ∀ t j, 0 ≤ (M t).cov (fun σ => spinVal (σ i)) fun σ => spinVal (σ j))
    (hrow : ∀ t, ∑ j, (M t).cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ χ) (t : ℝ) :
    |(M t).expect fun σ => spinVal (σ i)| ≤ χ * |t| := by
  have hder := fun s => hasDerivAt_expect_field_h23 M hJ hh (fun σ => spinVal (σ i)) s
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := χ)
    (x := 0) (y := t) (fun s _ => (hder s).hasDerivWithinAt) (fun s _ => ?_) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  · rw [expect_spin_zero_field_h23 (M 0) (hh 0) i, sub_zero, sub_zero, Real.norm_eq_abs,
      Real.norm_eq_abs] at hmvt
    exact hmvt
  · rw [Real.norm_eq_abs, cov_sum_right_h23, abs_of_nonneg (Finset.sum_nonneg fun j _ => hnn s j)]
    exact hrow s

end Field

/-! ### Displays `(2.2)` for the bulk law -/

section Thermal

private lemma expect_spin_eq_h23 {V : Type*} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
    (i : V) : M.expect (fun σ => spinVal (σ i)) =
      2 * (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V => σ i = true), M.prob σ) - 1 := by
  have h1 := finiteIsing_sum_prob M
  unfold FiniteIsingModel.expect
  rw [Finset.sum_filter, ← h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hi : σ i = true
  · simp only [spinVal, hi, ite_true]
    ring
  · simp only [spinVal, hi, Bool.false_eq_true, ite_false]
    ring

private lemma cov_spin_eq_h23 {V : Type*} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
    (i j : V) : M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) =
      4 * ((∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V => σ i = true ∧ σ j = true), M.prob σ) -
        (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V => σ i = true), M.prob σ) *
          ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V => σ j = true), M.prob σ) := by
  have h2 : M.expect (fun σ => spinVal (σ i) * spinVal (σ j)) =
      4 * (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V => σ i = true ∧ σ j = true), M.prob σ) -
        2 * (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V => σ i = true), M.prob σ) -
        2 * (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V => σ j = true), M.prob σ) + 1 := by
    have h1 := finiteIsing_sum_prob M
    unfold FiniteIsingModel.expect
    simp only [Finset.sum_filter]
    rw [← h1]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hi : σ i = true <;> by_cases hj : σ j = true <;>
      simp only [spinVal, hi, hj, Bool.false_eq_true, ite_true, ite_false, and_self, and_true,
        and_false] <;> ring
  unfold FiniteIsingModel.cov
  rw [h2, expect_spin_eq_h23, expect_spin_eq_h23]
  ring

/-- The scale comparison `S ≍ s_R` from `S² = R³ χ`, `χ ≍ R³ A` and `s_R ≍ R³ √A`. -/
private lemma scale_compare_h23 {c_χ C_χ c_s C_s : ℝ} (hc_χ : 0 < c_χ) (hC_χ : 0 < C_χ)
    (hc_s : 0 < c_s) (hC_s : 0 < C_s) {Rr S χ a s : ℝ} (hR : 0 < Rr) (hS : 0 < S) (ha : 0 < a)
    (hS2 : S ^ 2 = Rr ^ 3 * χ) (h1 : c_χ * Rr ^ 3 * a ≤ χ) (h2 : χ ≤ C_χ * Rr ^ 3 * a)
    (h3 : c_s * Rr ^ 3 * Real.sqrt a ≤ s) (h4 : s ≤ C_s * Rr ^ 3 * Real.sqrt a) :
    Real.sqrt c_χ / C_s * s ≤ S ∧ S ≤ Real.sqrt C_χ / c_s * s := by
  have hR3 : 0 < Rr ^ 3 := pow_pos hR 3
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hlow : Real.sqrt c_χ * (Rr ^ 3 * Real.sqrt a) ≤ S := by
    refine abs_le_of_sq_le_sq' ?_ hS.le |>.2
    rw [mul_pow, mul_pow, hsq, Real.sq_sqrt hc_χ.le, hS2]
    calc c_χ * ((Rr ^ 3) ^ 2 * a) = Rr ^ 3 * (c_χ * Rr ^ 3 * a) := by ring
      _ ≤ Rr ^ 3 * χ := mul_le_mul_of_nonneg_left h1 hR3.le
  have hupp : S ≤ Real.sqrt C_χ * (Rr ^ 3 * Real.sqrt a) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, hsq, Real.sq_sqrt hC_χ.le, hS2]
    calc Rr ^ 3 * χ ≤ Rr ^ 3 * (C_χ * Rr ^ 3 * a) := mul_le_mul_of_nonneg_left h2 hR3.le
      _ = C_χ * ((Rr ^ 3) ^ 2 * a) := by ring
  constructor
  · refine le_trans ?_ hlow
    rw [div_mul_eq_mul_div, div_le_iff₀ hC_s]
    calc Real.sqrt c_χ * s ≤ Real.sqrt c_χ * (C_s * Rr ^ 3 * Real.sqrt a) :=
          mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
      _ = Real.sqrt c_χ * (Rr ^ 3 * Real.sqrt a) * C_s := by ring
  · refine hupp.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_s]
    calc Real.sqrt C_χ * (Rr ^ 3 * Real.sqrt a) * c_s
        = Real.sqrt C_χ * (c_s * Rr ^ 3 * Real.sqrt a) := by ring
      _ ≤ Real.sqrt C_χ * s := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)

/-- Clause A2 for one law: `|2 μ(σ_i = 1) - 1| ≤ |h| χ`, and the pair covariance of `μ` is at most
`G (i - j)`, if both hold with room in every free cube. -/
private lemma bulk_mean_and_cov_le_h23 (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) (β h : ℝ) (hβ : 0 ≤ β)
    (G : (ℤ × ℤ × ℤ) → ℝ) (χ : ℝ)
    (hexh : ∀ S : Finset (ℤ × ℤ × ℤ),
      ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ PieceA.cubePts (0, 0, 0) n) ∧
        ∀ τ : SpinConfig ↥S,
          Tendsto (fun n =>
            if hS : S ⊆ PieceA.cubePts (0, 0, 0) n then
              ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) =>
                  ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                (PieceA.freeCubeModel (0, 0, 0) n β h hβ).prob σ
            else 0) atTop (𝓝 ((μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal)))
    (hcov : ∀ (n : ℕ) (t : ℝ) (i j : ↥(PieceA.cubePts (0, 0, 0) n)),
      0 ≤ (PieceA.freeCubeModel (0, 0, 0) n β t hβ).cov
          (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
        (PieceA.freeCubeModel (0, 0, 0) n β t hβ).cov
          (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G (i.1 - j.1))
    (hsum : ∀ T : Finset (ℤ × ℤ × ℤ), ∑ v ∈ T, G v ≤ χ) :
    (∀ i, |2 * (μ {σ | σ i = true}).toReal - 1| ≤ χ * |h|) ∧
    ∀ i j, 4 * ((μ {σ | σ i = true ∧ σ j = true}).toReal -
      (μ {σ | σ i = true}).toReal * (μ {σ | σ j = true}).toReal) ≤ G (i - j) := by
  have hone : ∀ i : ℤ × ℤ × ℤ, ∃ n0 : ℕ, (∀ n ≥ n0, i ∈ PieceA.cubePts (0, 0, 0) n) ∧
      Tendsto (fun n => if hi : i ∈ PieceA.cubePts (0, 0, 0) n then
          ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) =>
            σ ⟨i, hi⟩ = true), (PieceA.freeCubeModel (0, 0, 0) n β h hβ).prob σ
        else 0) atTop (𝓝 (μ {σ | σ i = true}).toReal) := by
    intro i
    obtain ⟨n0, hn0, hlim⟩ := hexh {i}
    refine ⟨n0, fun n hn => hn0 n hn (Finset.mem_singleton_self i), ?_⟩
    have hset : {σ : (ℤ × ℤ × ℤ) → Bool | ∀ v : ↥({i} : Finset (ℤ × ℤ × ℤ)), σ v.1 = true} =
        {σ | σ i = true} := by
      ext σ
      simp
    rw [← hset]
    refine (hlim fun _ => true).congr fun n => ?_
    by_cases hi : i ∈ PieceA.cubePts (0, 0, 0) n
    · rw [dite_eq_left hi, dite_eq_left (Finset.singleton_subset_iff.mpr hi)]
      refine Finset.sum_congr (Finset.filter_congr fun σ _ => ?_) fun _ _ => rfl
      refine ⟨fun hh => hh ⟨i, Finset.mem_singleton_self i⟩, ?_⟩
      rintro hh ⟨v, hv⟩
      obtain rfl := Finset.mem_singleton.mp hv
      exact hh
    · rw [dite_eq_right hi, dite_eq_right fun hs => hi (Finset.singleton_subset_iff.mp hs)]
  have htwo : ∀ i j : ℤ × ℤ × ℤ,
      Tendsto (fun n =>
        if hij : i ∈ PieceA.cubePts (0, 0, 0) n ∧ j ∈ PieceA.cubePts (0, 0, 0) n then
          ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(PieceA.cubePts (0, 0, 0) n) =>
            σ ⟨i, hij.1⟩ = true ∧ σ ⟨j, hij.2⟩ = true),
            (PieceA.freeCubeModel (0, 0, 0) n β h hβ).prob σ
        else 0) atTop (𝓝 (μ {σ | σ i = true ∧ σ j = true}).toReal) := by
    intro i j
    obtain ⟨n0, hn0, hlim⟩ := hexh {i, j}
    have hset : {σ : (ℤ × ℤ × ℤ) → Bool | ∀ v : ↥({i, j} : Finset (ℤ × ℤ × ℤ)), σ v.1 = true} =
        {σ | σ i = true ∧ σ j = true} := by
      ext σ
      simp
    rw [← hset]
    refine (hlim fun _ => true).congr fun n => ?_
    by_cases hij : i ∈ PieceA.cubePts (0, 0, 0) n ∧ j ∈ PieceA.cubePts (0, 0, 0) n
    · have hs : {i, j} ⊆ PieceA.cubePts (0, 0, 0) n :=
        Finset.insert_subset hij.1 (Finset.singleton_subset_iff.mpr hij.2)
      rw [dite_eq_left hij, dite_eq_left hs]
      refine Finset.sum_congr (Finset.filter_congr fun σ _ => ?_) fun _ _ => rfl
      refine ⟨fun hh => ⟨hh ⟨i, Finset.mem_insert_self _ _⟩,
        hh ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩, ?_⟩
      rintro hh ⟨v, hv⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hh.1
      · obtain rfl := Finset.mem_singleton.mp hv
        exact hh.2
    · rw [dite_eq_right hij, dite_eq_right fun hs => hij
        ⟨hs (Finset.mem_insert_self _ _),
          hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩]
  constructor
  · intro i
    obtain ⟨n0, hn0, hlim⟩ := hone i
    refine le_of_tendsto ((hlim.const_mul 2).sub_const 1).abs
      (Filter.eventually_atTop.mpr ⟨n0, fun n hn => ?_⟩)
    have hi := hn0 n hn
    rw [dite_eq_left hi, ← expect_spin_eq_h23]
    refine abs_expect_spin_le_h23 (fun t => PieceA.freeCubeModel (0, 0, 0) n β t hβ)
      (fun _ _ => rfl) (fun _ _ => rfl) ⟨i, hi⟩ χ (fun t j => (hcov n t ⟨i, hi⟩ j).1)
      (fun t => ?_) h
    refine (Finset.sum_le_sum fun j _ => (hcov n t ⟨i, hi⟩ j).2).trans ?_
    have hinj : Function.Injective fun j : ↥(PieceA.cubePts (0, 0, 0) n) => i - j.1 :=
      fun a b hab => Subtype.ext (sub_right_injective hab)
    exact (Finset.sum_map Finset.univ ⟨_, hinj⟩ G).symm.trans_le (hsum _)
  · intro i j
    obtain ⟨n1, hn1, hlim1⟩ := hone i
    obtain ⟨n2, hn2, hlim2⟩ := hone j
    refine le_of_tendsto (((htwo i j).sub (hlim1.mul hlim2)).const_mul 4)
      (Filter.eventually_atTop.mpr ⟨max n1 n2, fun n hn => ?_⟩)
    have hi := hn1 n (le_of_max_le_left hn)
    have hj := hn2 n (le_of_max_le_right hn)
    rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left ⟨hi, hj⟩, ← cov_spin_eq_h23]
    exact (hcov n h ⟨i, hi⟩ ⟨j, hj⟩).2

end Thermal

/-! ### Row sum of the piecewise kernel -/

section Kernel

/-- `∑_{|x| ≤ n} e^{-a |x|} ≤ 1 + 2 / a` on `ℤ`. -/
private lemma sum_exp_neg_abs_le_h23 {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ x ∈ Finset.Icc (-(n : ℤ)) n, Real.exp (-a * |(x : ℝ)|) ≤ 1 + 2 / a := by
  have hstrong : ∑ x ∈ Finset.Icc (-(n : ℤ)) n, Real.exp (-a * |(x : ℝ)|) ≤
      1 + 2 / a * (1 - Real.exp (-a * n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hset : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
          insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (Finset.Icc (-(n : ℤ)) n)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast
        omega
      have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      push_cast
      rw [abs_neg, abs_of_nonneg hn1]
      have hstep : a * Real.exp (-a * ((n : ℝ) + 1)) ≤
          Real.exp (-a * n) - Real.exp (-a * ((n : ℝ) + 1)) := by
        have h1 : Real.exp (-a * n) = Real.exp (-a * ((n : ℝ) + 1)) * Real.exp a := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [h1]
        nlinarith [Real.add_one_le_exp a, Real.exp_pos (-a * ((n : ℝ) + 1))]
      have hdiv : 2 * Real.exp (-a * ((n : ℝ) + 1)) ≤
          2 / a * (Real.exp (-a * n) - Real.exp (-a * ((n : ℝ) + 1))) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        linarith
      linarith
  refine hstrong.trans ?_
  have h2 : 0 < 2 / a := div_pos two_pos ha
  nlinarith [Real.exp_pos (-a * n)]

/-- `∑_{v ∈ T} e^{-c |v| / R} ≤ ((1 + 6 / c) R)³` for every finite `T ⊆ ℤ³` and every `|v|` that
dominates the coordinates. -/
private lemma sum_exp_norm_le_h23 {c : ℝ} (hc : 0 < c) {Rr : ℝ} (hR : 1 ≤ Rr)
    (nrm : (ℤ × ℤ × ℤ) → ℝ)
    (hnrm : ∀ v, |(v.1 : ℝ)| ≤ nrm v ∧ |(v.2.1 : ℝ)| ≤ nrm v ∧ |(v.2.2 : ℝ)| ≤ nrm v)
    (T : Finset (ℤ × ℤ × ℤ)) :
    ∑ v ∈ T, Real.exp (-c * (nrm v / Rr)) ≤ ((1 + 6 / c) * Rr) ^ 3 := by
  have hR0 : 0 < Rr := zero_lt_one.trans_le hR
  set a : ℝ := c / (3 * Rr) with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨n, hn⟩ : ∃ n : ℕ, T ⊆ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ
      Finset.Icc (-(n : ℤ)) n := by
    refine ⟨T.sup fun x => x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs, fun x hx => ?_⟩
    have hle := Finset.le_sup (f := fun x : ℤ × ℤ × ℤ =>
      x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs) hx
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  have hterm : ∀ v : ℤ × ℤ × ℤ, Real.exp (-c * (nrm v / Rr)) ≤
      Real.exp (-a * |(v.1 : ℝ)|) * (Real.exp (-a * |(v.2.1 : ℝ)|) *
        Real.exp (-a * |(v.2.2 : ℝ)|)) := by
    intro v
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    obtain ⟨h1, h2, h3⟩ := hnrm v
    have heq : -c * (nrm v / Rr) = -a * (3 * nrm v) := by
      rw [ha]
      field_simp
    rw [heq]
    nlinarith
  have hone := sum_exp_neg_abs_le_h23 ha0 n
  have h0 : 0 ≤ ∑ x ∈ Finset.Icc (-(n : ℤ)) n, Real.exp (-a * |(x : ℝ)|) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hbound : 1 + 2 / a ≤ (1 + 6 / c) * Rr := by
    have heq : 2 / a = 6 / c * Rr := by
      rw [ha]
      field_simp
      norm_num
    rw [heq]
    linarith
  calc ∑ v ∈ T, Real.exp (-c * (nrm v / Rr))
      ≤ ∑ v ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n,
          Real.exp (-a * |(v.1 : ℝ)|) * (Real.exp (-a * |(v.2.1 : ℝ)|) *
            Real.exp (-a * |(v.2.2 : ℝ)|)) :=
        (Finset.sum_le_sum fun v _ => hterm v).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hn fun _ _ _ => by positivity)
    _ = (∑ x ∈ Finset.Icc (-(n : ℤ)) n, Real.exp (-a * |(x : ℝ)|)) ^ 3 := by
        simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ ≤ ((1 + 6 / c) * Rr) ^ 3 := pow_le_pow_left₀ h0 (hone.trans hbound) 3

/-- The `ℓ∞` norm on `ℤ³`, replaced by `1` at the origin. -/
private def supOne (v : ℤ × ℤ × ℤ) : ℕ :=
  max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))

private lemma mem_cube_iff_h23 {v : ℤ × ℤ × ℤ} {n : ℕ} :
    v ∈ PieceA.cubePts (0, 0, 0) n ↔
      v.1.natAbs ≤ n ∧ v.2.1.natAbs ≤ n ∧ v.2.2.natAbs ≤ n := by
  rw [PieceA.mem_cubePts]
  simp only [abs_le]
  omega

private lemma card_cube_h23 (n : ℕ) : (PieceA.cubePts (0, 0, 0) n).card = (2 * n + 1) ^ 3 := by
  have hone : (Finset.Icc ((0 : ℤ) - n) (0 + n)).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  rw [PieceA.cubePts, Finset.card_product, Finset.card_product, hone]
  ring

/-- `∑_{|v|_∞ ≤ n} max(1, |v|_∞)⁻² ≤ 1 + 26 n`: the shell of radius `n + 1` has `24 (n + 1)² + 2`
points. -/
private lemma sum_inv_sq_le_h23 (n : ℕ) :
    ∑ v ∈ PieceA.cubePts (0, 0, 0) n, ((supOne v : ℝ) ^ 2)⁻¹ ≤ 1 + 26 * n := by
  induction n with
  | zero =>
    have hset : PieceA.cubePts (0, 0, 0) 0 = {(0, 0, 0)} := by
      ext ⟨x, y, z⟩
      rw [mem_cube_iff_h23]
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hset, Finset.sum_singleton]
    simp [supOne]
  | succ n ih =>
    have hsub : PieceA.cubePts (0, 0, 0) n ⊆ PieceA.cubePts (0, 0, 0) (n + 1) := by
      intro v hv
      rw [mem_cube_iff_h23] at hv ⊢
      omega
    rw [← Finset.sum_sdiff hsub]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hshell : ∑ v ∈ PieceA.cubePts (0, 0, 0) (n + 1) \ PieceA.cubePts (0, 0, 0) n,
        ((supOne v : ℝ) ^ 2)⁻¹ ≤ 26 := by
      have hterm : ∀ v ∈ PieceA.cubePts (0, 0, 0) (n + 1) \ PieceA.cubePts (0, 0, 0) n,
          ((supOne v : ℝ) ^ 2)⁻¹ ≤ (((n : ℝ) + 1) ^ 2)⁻¹ := by
        intro v hv
        have hnot := (Finset.mem_sdiff.mp hv).2
        rw [mem_cube_iff_h23] at hnot
        have hle : n + 1 ≤ supOne v := by
          unfold supOne
          omega
        have hle' : (n : ℝ) + 1 ≤ (supOne v : ℝ) := by exact_mod_cast hle
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hn1.le hle' 2)
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      have hcard : ((PieceA.cubePts (0, 0, 0) (n + 1) \ PieceA.cubePts (0, 0, 0) n).card : ℝ) =
          24 * ((n : ℝ) + 1) ^ 2 + 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card hsub
        rw [card_cube_h23, card_cube_h23] at h1
        have h2 : ((PieceA.cubePts (0, 0, 0) (n + 1) \ PieceA.cubePts (0, 0, 0) n).card : ℝ) +
            (2 * (n : ℝ) + 1) ^ 3 = (2 * ((n : ℝ) + 1) + 1) ^ 3 := by exact_mod_cast h1
        linarith [h2, (by ring : (2 * ((n : ℝ) + 1) + 1) ^ 3 - (2 * (n : ℝ) + 1) ^ 3 =
          24 * ((n : ℝ) + 1) ^ 2 + 2)]
      rw [nsmul_eq_mul, hcard, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    push_cast
    linarith

/-- Clause A3, first part: the row sum of the piecewise kernel is at most `C_row R³ A_R`. -/
private lemma piecewise_row_sum_h23 (nrm : (ℤ × ℤ × ℤ) → ℝ)
    (hnrm : ∀ v, |(v.1 : ℝ)| ≤ nrm v ∧ |(v.2.1 : ℝ)| ≤ nrm v ∧ |(v.2.2 : ℝ)| ≤ nrm v)
    {C_G C_A C_22 c_22 p_plus : ℝ} (hC_G : 0 < C_G) (hC_A : 0 < C_A) (hC_22 : 0 < C_22)
    (hc_22 : 0 < c_22) (hp : p_plus < 3 / 2) (R : ℕ) (A : ℕ → ℝ) (G_c : (ℤ × ℤ × ℤ) → ℝ)
    (hR : 1 ≤ R) (hA : ∀ l : ℕ, 1 ≤ l → 0 < A l)
    (hG : ∀ v, 0 ≤ G_c v ∧ G_c v ≤ C_G * A (supOne v))
    (hreg : ∀ l : ℕ, 1 ≤ l → l ≤ R → A l / A R ≤ C_A * ((R : ℝ) / (l : ℝ)) ^ p_plus)
    (Λ : Finset (ℤ × ℤ × ℤ)) (i : ℤ × ℤ × ℤ) :
    ∑ j ∈ Λ, (if nrm (i - j) < (R : ℝ) then G_c (i - j)
        else C_22 * A R * Real.exp (-c_22 * (nrm (i - j) / (R : ℝ)))) ≤
      (27 * (C_G * C_A) + C_22 * (1 + 6 / c_22) ^ 3) * (R : ℝ) ^ 3 * A R := by
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < (R : ℝ) := zero_lt_one.trans_le hR1
  have hAR := hA R hR
  set K : ℝ := C_G * C_A * A R * (R : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  -- pointwise bound: an inverse square near the origin plus the exponential tail
  have hpoint : ∀ v : ℤ × ℤ × ℤ, (if nrm v < (R : ℝ) then G_c v
        else C_22 * A R * Real.exp (-c_22 * (nrm v / (R : ℝ)))) ≤
      (if v ∈ PieceA.cubePts (0, 0, 0) R then K * ((supOne v : ℝ) ^ 2)⁻¹ else 0) +
        C_22 * A R * Real.exp (-c_22 * (nrm v / (R : ℝ))) := by
    intro v
    have htail : 0 ≤ C_22 * A R * Real.exp (-c_22 * (nrm v / (R : ℝ))) := by positivity
    by_cases hv : nrm v < (R : ℝ)
    · obtain ⟨h1, h2, h3⟩ := hnrm v
      have hcoord : ∀ x : ℤ, |(x : ℝ)| ≤ nrm v → x.natAbs ≤ R := by
        intro x hx
        have hlt : ((x.natAbs : ℕ) : ℝ) < (R : ℝ) := by
          rw [Nat.cast_natAbs, Int.cast_abs]
          exact hx.trans_lt hv
        exact (Nat.cast_lt.mp hlt).le
      have hmem : v ∈ PieceA.cubePts (0, 0, 0) R :=
        mem_cube_iff_h23.mpr ⟨hcoord _ h1, hcoord _ h2, hcoord _ h3⟩
      have hs1 : 1 ≤ supOne v := le_max_left _ _
      have hsR : supOne v ≤ R :=
        max_le hR (max_le (hcoord _ h1) (max_le (hcoord _ h2) (hcoord _ h3)))
      have hs0 : (0 : ℝ) < (supOne v : ℝ) := by exact_mod_cast hs1
      have hsR' : (supOne v : ℝ) ≤ (R : ℝ) := by exact_mod_cast hsR
      have hratio : 1 ≤ (R : ℝ) / (supOne v : ℝ) := (one_le_div hs0).mpr hsR'
      have hpow : ((R : ℝ) / (supOne v : ℝ)) ^ p_plus ≤ ((R : ℝ) / (supOne v : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hratio ?_
        push_cast
        linarith
      have hAs : A (supOne v) ≤ C_A * ((R : ℝ) / (supOne v : ℝ)) ^ 2 * A R :=
        ((div_le_iff₀ hAR).mp (hreg _ hs1 hsR)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC_A.le) hAR.le)
      rw [ite_eq_left hv, ite_eq_left hmem]
      have hmain : G_c v ≤ K * ((supOne v : ℝ) ^ 2)⁻¹ := by
        refine (hG v).2.trans ((mul_le_mul_of_nonneg_left hAs hC_G.le).trans (le_of_eq ?_))
        rw [hK, div_pow]
        ring
      linarith
    · rw [ite_eq_right hv]
      have hfirst : 0 ≤ (if v ∈ PieceA.cubePts (0, 0, 0) R then K * ((supOne v : ℝ) ^ 2)⁻¹
          else 0) := by
        split_ifs
        · positivity
        · exact le_rfl
      linarith
  have hinj : Function.Injective fun j : ℤ × ℤ × ℤ => i - j := sub_right_injective
  refine (Finset.sum_map Λ ⟨_, hinj⟩ fun v => if nrm v < (R : ℝ) then G_c v
    else C_22 * A R * Real.exp (-c_22 * (nrm v / (R : ℝ)))).symm.trans_le ?_
  generalize Λ.map ⟨_, hinj⟩ = T
  refine (Finset.sum_le_sum fun v _ => hpoint v).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.mul_sum]
  have hnear : ∑ v ∈ T.filter (· ∈ PieceA.cubePts (0, 0, 0) R), ((supOne v : ℝ) ^ 2)⁻¹ ≤
      27 * (R : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v hv => (Finset.mem_filter.mp hv).2) fun _ _ _ => by positivity).trans
      ((sum_inv_sq_le_h23 R).trans ?_)
    linarith
  have hfar := sum_exp_norm_le_h23 hc_22 hR1 nrm hnrm T
  calc K * ∑ v ∈ T.filter (· ∈ PieceA.cubePts (0, 0, 0) R), ((supOne v : ℝ) ^ 2)⁻¹ +
        C_22 * A R * ∑ v ∈ T, Real.exp (-c_22 * (nrm v / (R : ℝ)))
      ≤ K * (27 * (R : ℝ)) + C_22 * A R * ((1 + 6 / c_22) * (R : ℝ)) ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left hnear hK0)
          (mul_le_mul_of_nonneg_left hfar (by positivity))
    _ = (27 * (C_G * C_A) + C_22 * (1 + 6 / c_22) ^ 3) * (R : ℝ) ^ 3 * A R := by
        rw [hK]
        ring

end Kernel

/-! ### The Schur bound for smears under the bulk law -/

section Schur

variable (μ : Measure ((ℤ × ℤ × ℤ) → Bool)) [IsProbabilityMeasure μ]

private lemma measurable_spin_h23 (i : ℤ × ℤ × ℤ) :
    Measurable fun σ : (ℤ × ℤ × ℤ) → Bool => spinVal (σ i) :=
  (measurable_of_finite spinVal).comp (measurable_pi_apply i)

private lemma abs_spinVal_h23 (b : Bool) : |spinVal b| = 1 := by
  cases b <;> simp [spinVal]

private lemma integrable_spin_h23 (i : ℤ × ℤ × ℤ) :
    Integrable (fun σ : (ℤ × ℤ × ℤ) → Bool => spinVal (σ i)) μ :=
  Integrable.of_bound (measurable_spin_h23 i).aestronglyMeasurable 1
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (abs_spinVal_h23 (σ i)).le)

private lemma integrable_spin_mul_h23 (i j : ℤ × ℤ × ℤ) :
    Integrable (fun σ : (ℤ × ℤ × ℤ) → Bool => spinVal (σ i) * spinVal (σ j)) μ :=
  Integrable.of_bound
    ((measurable_spin_h23 i).mul (measurable_spin_h23 j)).aestronglyMeasurable 1
    (.of_forall fun σ => by
      rw [Real.norm_eq_abs, abs_mul, abs_spinVal_h23, abs_spinVal_h23, one_mul])

private lemma measurableSet_spin_h23 (i : ℤ × ℤ × ℤ) :
    MeasurableSet {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true} := by
  have hset : {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true} =
      (fun σ : (ℤ × ℤ × ℤ) → Bool => σ i) ⁻¹' {true} := Set.ext fun _ => Iff.rfl
  rw [hset]
  exact (measurable_pi_apply (X := fun _ : ℤ × ℤ × ℤ => Bool) i) (measurableSet_singleton true)

private lemma integral_spin_h23 (i : ℤ × ℤ × ℤ) :
    ∫ σ, spinVal (σ i) ∂μ = 2 * (μ {σ | σ i = true}).toReal - 1 := by
  have hpt : ∀ σ : (ℤ × ℤ × ℤ) → Bool, spinVal (σ i) =
      2 * {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true}.indicator (fun _ => (1 : ℝ)) σ - 1 := by
    intro σ
    by_cases hi : σ i = true
    · rw [Set.indicator_of_mem (by exact hi), hi]
      norm_num [spinVal]
    · rw [Set.indicator_of_notMem (by exact hi), Bool.eq_false_of_not_eq_true hi]
      norm_num [spinVal]
  have hint : Integrable ({σ : (ℤ × ℤ × ℤ) → Bool | σ i = true}.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_spin_h23 i)
  simp only [hpt]
  rw [integral_sub (hint.const_mul 2) (integrable_const _), integral_const_mul,
    integral_indicator_const _ (measurableSet_spin_h23 i), integral_const]
  simp [Measure.real]

private lemma integral_spin_mul_h23 (i j : ℤ × ℤ × ℤ) :
    ∫ σ, spinVal (σ i) * spinVal (σ j) ∂μ =
      4 * (μ {σ | σ i = true ∧ σ j = true}).toReal - 2 * (μ {σ | σ i = true}).toReal -
        2 * (μ {σ | σ j = true}).toReal + 1 := by
  have hmeas : MeasurableSet {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true ∧ σ j = true} :=
    (measurableSet_spin_h23 i).inter (measurableSet_spin_h23 j)
  have hpt : ∀ σ : (ℤ × ℤ × ℤ) → Bool, spinVal (σ i) * spinVal (σ j) =
      4 * {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true ∧ σ j = true}.indicator (fun _ => (1 : ℝ)) σ -
        spinVal (σ i) - spinVal (σ j) - 1 := by
    intro σ
    by_cases hij : σ i = true ∧ σ j = true
    · rw [Set.indicator_of_mem (by exact hij), hij.1, hij.2]
      norm_num [spinVal]
    · rw [Set.indicator_of_notMem (by exact hij)]
      by_cases hi : σ i = true
      · rw [hi, Bool.eq_false_of_not_eq_true fun hj => hij ⟨hi, hj⟩]
        norm_num [spinVal]
      · rw [Bool.eq_false_of_not_eq_true hi]
        cases σ j <;> norm_num [spinVal]
  have hint : Integrable ({σ : (ℤ × ℤ × ℤ) → Bool | σ i = true ∧ σ j = true}.indicator
      fun _ => (1 : ℝ)) μ := (integrable_const (1 : ℝ)).indicator hmeas
  have hint1 : Integrable (fun σ : (ℤ × ℤ × ℤ) → Bool =>
      4 * {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true ∧ σ j = true}.indicator (fun _ => (1 : ℝ)) σ -
        spinVal (σ i)) μ := (hint.const_mul 4).sub (integrable_spin_h23 μ i)
  have hint2 : Integrable (fun σ : (ℤ × ℤ × ℤ) → Bool =>
      4 * {σ : (ℤ × ℤ × ℤ) → Bool | σ i = true ∧ σ j = true}.indicator (fun _ => (1 : ℝ)) σ -
        spinVal (σ i) - spinVal (σ j)) μ := hint1.sub (integrable_spin_h23 μ j)
  simp only [hpt]
  rw [integral_sub hint2 (integrable_const _), integral_sub hint1 (integrable_spin_h23 μ j),
    integral_sub (hint.const_mul 4) (integrable_spin_h23 μ i), integral_const_mul,
    integral_indicator_const _ hmeas, integral_const, integral_spin_h23, integral_spin_h23]
  simp only [Measure.real, smul_eq_mul, measure_univ, ENNReal.toReal_one]
  ring

/-- Schur's test: a covariance form dominated by a symmetric kernel with row sums at most `K` is at
most `K ∑ a_i²`. -/
private lemma schur_test_h23 (Q : Finset (ℤ × ℤ × ℤ)) (a : (ℤ × ℤ × ℤ) → ℝ)
    (cc : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ) (G : (ℤ × ℤ × ℤ) → ℝ) (K : ℝ)
    (hsymm : ∀ v, G (-v) = G v)
    (hcov : ∀ i ∈ Q, ∀ j ∈ Q, 0 ≤ cc i j ∧ cc i j ≤ G (i - j))
    (hrow : ∀ i ∈ Q, ∑ j ∈ Q, G (i - j) ≤ K) :
    ∑ i ∈ Q, ∑ j ∈ Q, a i * a j * cc i j ≤ K * ∑ i ∈ Q, a i ^ 2 := by
  have hterm : ∀ i ∈ Q, ∀ j ∈ Q, a i * a j * cc i j ≤
      1 / 2 * (a i ^ 2 * G (i - j)) + 1 / 2 * (a j ^ 2 * G (j - i)) := by
    intro i hi j hj
    obtain ⟨h0, h1⟩ := hcov i hi j hj
    have hG : G (j - i) = G (i - j) := by rw [← neg_sub, hsymm]
    have h2 : a i * a j ≤ 1 / 2 * (a i ^ 2 + a j ^ 2) := by nlinarith [sq_nonneg (a i - a j)]
    have h3 : 0 ≤ 1 / 2 * (a i ^ 2 + a j ^ 2) := by positivity
    calc a i * a j * cc i j ≤ 1 / 2 * (a i ^ 2 + a j ^ 2) * cc i j :=
          mul_le_mul_of_nonneg_right h2 h0
      _ ≤ 1 / 2 * (a i ^ 2 + a j ^ 2) * G (i - j) := mul_le_mul_of_nonneg_left h1 h3
      _ = 1 / 2 * (a i ^ 2 * G (i - j)) + 1 / 2 * (a j ^ 2 * G (j - i)) := by
          rw [hG]
          ring
  have hdiag : ∑ i ∈ Q, ∑ j ∈ Q, a i ^ 2 * G (i - j) ≤ K * ∑ i ∈ Q, a i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.mul_sum, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
  have hswap : ∑ i ∈ Q, ∑ j ∈ Q, a j ^ 2 * G (j - i) = ∑ i ∈ Q, ∑ j ∈ Q, a i ^ 2 * G (i - j) :=
    Finset.sum_comm
  calc ∑ i ∈ Q, ∑ j ∈ Q, a i * a j * cc i j
      ≤ ∑ i ∈ Q, ∑ j ∈ Q,
          (1 / 2 * (a i ^ 2 * G (i - j)) + 1 / 2 * (a j ^ 2 * G (j - i))) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
    _ = 1 / 2 * (∑ i ∈ Q, ∑ j ∈ Q, a i ^ 2 * G (i - j)) +
          1 / 2 * ∑ i ∈ Q, ∑ j ∈ Q, a j ^ 2 * G (j - i) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ K * ∑ i ∈ Q, a i ^ 2 := by
        rw [hswap]
        linarith

/-- Mean, variance and second moment of a smear `c ∑_{i ∈ Q} a_i σ_i` under `μ`. -/
private lemma smear_moments_h23 (Q : Finset (ℤ × ℤ × ℤ)) (a : (ℤ × ℤ × ℤ) → ℝ) (c : ℝ) :
    (∫ σ, c * ∑ i ∈ Q, a i * spinVal (σ i) ∂μ =
      c * ∑ i ∈ Q, a i * (2 * (μ {σ | σ i = true}).toReal - 1)) ∧
    (∫ σ, (c * ∑ i ∈ Q, a i * spinVal (σ i) -
        ∫ τ, c * ∑ i ∈ Q, a i * spinVal (τ i) ∂μ) ^ 2 ∂μ =
      c ^ 2 * ∑ i ∈ Q, ∑ j ∈ Q, a i * a j *
        (4 * ((μ {σ | σ i = true ∧ σ j = true}).toReal -
          (μ {σ | σ i = true}).toReal * (μ {σ | σ j = true}).toReal))) ∧
    ∫ σ, (c * ∑ i ∈ Q, a i * spinVal (σ i)) ^ 2 ∂μ =
      ∫ σ, (c * ∑ i ∈ Q, a i * spinVal (σ i) -
        ∫ τ, c * ∑ i ∈ Q, a i * spinVal (τ i) ∂μ) ^ 2 ∂μ +
      (∫ τ, c * ∑ i ∈ Q, a i * spinVal (τ i) ∂μ) ^ 2 := by
  have hX : Integrable (fun σ : (ℤ × ℤ × ℤ) → Bool => c * ∑ i ∈ Q, a i * spinVal (σ i)) μ :=
    (integrable_finsetSum _ fun i _ => (integrable_spin_h23 μ i).const_mul (a i)).const_mul c
  have hsq : ∀ σ : (ℤ × ℤ × ℤ) → Bool, (c * ∑ i ∈ Q, a i * spinVal (σ i)) ^ 2 =
      c ^ 2 * ∑ i ∈ Q, ∑ j ∈ Q, a i * a j * (spinVal (σ i) * spinVal (σ j)) := by
    intro σ
    rw [mul_pow, sq (∑ i ∈ Q, a i * spinVal (σ i)), Finset.sum_mul_sum]
    refine congrArg (c ^ 2 * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    ring
  have hX2 : Integrable (fun σ : (ℤ × ℤ × ℤ) → Bool =>
      (c * ∑ i ∈ Q, a i * spinVal (σ i)) ^ 2) μ := by
    simp only [hsq]
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_spin_mul_h23 μ i j).const_mul (a i * a j)).const_mul _
  have hmean : ∫ σ, c * ∑ i ∈ Q, a i * spinVal (σ i) ∂μ =
      c * ∑ i ∈ Q, a i * (2 * (μ {σ | σ i = true}).toReal - 1) := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      (integrable_spin_h23 μ i).const_mul (a i)]
    simp only [integral_const_mul, integral_spin_h23]
  have hsecond : ∫ σ, (c * ∑ i ∈ Q, a i * spinVal (σ i)) ^ 2 ∂μ =
      c ^ 2 * ∑ i ∈ Q, ∑ j ∈ Q, a i * a j *
        (4 * (μ {σ | σ i = true ∧ σ j = true}).toReal - 2 * (μ {σ | σ i = true}).toReal -
          2 * (μ {σ | σ j = true}).toReal + 1) := by
    simp only [hsq]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_spin_mul_h23 μ i j).const_mul (a i * a j)]
    refine congrArg (c ^ 2 * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [integral_finsetSum _ fun j _ => (integrable_spin_mul_h23 μ i j).const_mul (a i * a j)]
    simp only [integral_const_mul, integral_spin_mul_h23]
  have hsplit : ∫ σ, (c * ∑ i ∈ Q, a i * spinVal (σ i)) ^ 2 ∂μ =
      ∫ σ, (c * ∑ i ∈ Q, a i * spinVal (σ i) -
        ∫ τ, c * ∑ i ∈ Q, a i * spinVal (τ i) ∂μ) ^ 2 ∂μ +
      (∫ τ, c * ∑ i ∈ Q, a i * spinVal (τ i) ∂μ) ^ 2 := by
    set mm : ℝ := ∫ τ, c * ∑ i ∈ Q, a i * spinVal (τ i) ∂μ with hmm
    have hexpand : ∀ σ : (ℤ × ℤ × ℤ) → Bool, (c * ∑ i ∈ Q, a i * spinVal (σ i) - mm) ^ 2 =
        (c * ∑ i ∈ Q, a i * spinVal (σ i)) ^ 2 -
          2 * mm * (c * ∑ i ∈ Q, a i * spinVal (σ i)) + mm ^ 2 := fun σ => by ring
    have hdiff : Integrable (fun σ : (ℤ × ℤ × ℤ) → Bool =>
        (c * ∑ i ∈ Q, a i * spinVal (σ i)) ^ 2 -
          2 * mm * (c * ∑ i ∈ Q, a i * spinVal (σ i))) μ := hX2.sub (hX.const_mul (2 * mm))
    simp only [hexpand]
    rw [integral_add hdiff (integrable_const _),
      integral_sub hX2 (hX.const_mul (2 * mm)), integral_const_mul (2 * mm), ← hmm, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  refine ⟨hmean, ?_, hsplit⟩
  have hvar := hsplit
  rw [hsecond, hmean] at hvar
  rw [hmean]
  have hprod : (c * ∑ i ∈ Q, a i * (2 * (μ {σ | σ i = true}).toReal - 1)) ^ 2 =
      c ^ 2 * ∑ i ∈ Q, ∑ j ∈ Q, a i * a j * ((2 * (μ {σ | σ i = true}).toReal - 1) *
        (2 * (μ {σ | σ j = true}).toReal - 1)) := by
    rw [mul_pow, sq (∑ i ∈ Q, a i * (2 * (μ {σ | σ i = true}).toReal - 1)), Finset.sum_mul_sum]
    refine congrArg (c ^ 2 * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    ring
  rw [hprod] at hvar
  rw [← sub_eq_iff_eq_add.mpr hvar, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg (c ^ 2 * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Clause A3, second part: the variance and the second moment of a smear under `μ`. -/
private lemma bulk_schur_h23 (Q : Finset (ℤ × ℤ × ℤ)) (a : (ℤ × ℤ × ℤ) → ℝ)
    (Rr S C_row c_S A_R : ℝ) (G : (ℤ × ℤ × ℤ) → ℝ) (hR : 0 < Rr) (hS : 0 < S) (hC : 0 ≤ C_row)
    (hc : 0 < c_S) (hscale : c_S * Rr ^ 6 * A_R ≤ S ^ 2) (hsymm : ∀ v, G (-v) = G v)
    (hcov : ∀ i ∈ Q, ∀ j ∈ Q, 0 ≤ 4 * ((μ {σ | σ i = true ∧ σ j = true}).toReal -
        (μ {σ | σ i = true}).toReal * (μ {σ | σ j = true}).toReal) ∧
      4 * ((μ {σ | σ i = true ∧ σ j = true}).toReal -
        (μ {σ | σ i = true}).toReal * (μ {σ | σ j = true}).toReal) ≤ G (i - j))
    (hrow : ∀ i ∈ Q, ∑ j ∈ Q, G (i - j) ≤ C_row * Rr ^ 3 * A_R) :
    (∫ σ, (S⁻¹ * ∑ i ∈ Q, a i * spinVal (σ i) -
        ∫ τ, S⁻¹ * ∑ i ∈ Q, a i * spinVal (τ i) ∂μ) ^ 2 ∂μ ≤
      C_row / c_S * (1 / Rr ^ 3 * ∑ i ∈ Q, a i ^ 2)) ∧
    ∀ C_m : ℝ, 0 ≤ C_m →
      (∀ i ∈ Q, |2 * (μ {σ | σ i = true}).toReal - 1| ≤ C_m * S / Rr ^ 3) →
      ∫ σ, (S⁻¹ * ∑ i ∈ Q, a i * spinVal (σ i)) ^ 2 ∂μ ≤
        C_row / c_S * (1 / Rr ^ 3 * ∑ i ∈ Q, a i ^ 2) +
          (C_m * (1 / Rr ^ 3 * ∑ i ∈ Q, |a i|)) ^ 2 := by
  obtain ⟨hmean, hvar, hsplit⟩ := smear_moments_h23 μ Q a S⁻¹
  have hR3 : 0 < Rr ^ 3 := pow_pos hR 3
  have hsum0 : 0 ≤ ∑ i ∈ Q, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfirst : ∫ σ, (S⁻¹ * ∑ i ∈ Q, a i * spinVal (σ i) -
        ∫ τ, S⁻¹ * ∑ i ∈ Q, a i * spinVal (τ i) ∂μ) ^ 2 ∂μ ≤
      C_row / c_S * (1 / Rr ^ 3 * ∑ i ∈ Q, a i ^ 2) := by
    rw [hvar]
    have hschur := schur_test_h23 Q a _ G _ hsymm hcov hrow
    have hcoef : S⁻¹ ^ 2 * (C_row * Rr ^ 3 * A_R) ≤ C_row / c_S * (1 / Rr ^ 3) := by
      rw [inv_pow, inv_mul_le_iff₀ (pow_pos hS 2)]
      have h1 : C_row * Rr ^ 3 * A_R = C_row / c_S * (1 / Rr ^ 3) * (c_S * Rr ^ 6 * A_R) := by
        field_simp
      rw [h1, mul_comm (S ^ 2)]
      exact mul_le_mul_of_nonneg_left hscale (by positivity)
    calc S⁻¹ ^ 2 * ∑ i ∈ Q, ∑ j ∈ Q, a i * a j *
          (4 * ((μ {σ | σ i = true ∧ σ j = true}).toReal -
            (μ {σ | σ i = true}).toReal * (μ {σ | σ j = true}).toReal))
        ≤ S⁻¹ ^ 2 * (C_row * Rr ^ 3 * A_R * ∑ i ∈ Q, a i ^ 2) :=
          mul_le_mul_of_nonneg_left hschur (sq_nonneg _)
      _ = S⁻¹ ^ 2 * (C_row * Rr ^ 3 * A_R) * ∑ i ∈ Q, a i ^ 2 := by ring
      _ ≤ C_row / c_S * (1 / Rr ^ 3) * ∑ i ∈ Q, a i ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef hsum0
      _ = C_row / c_S * (1 / Rr ^ 3 * ∑ i ∈ Q, a i ^ 2) := by ring
  refine ⟨hfirst, fun C_m hC_m hm => ?_⟩
  rw [hsplit]
  refine add_le_add hfirst ?_
  rw [hmean]
  have habs : |S⁻¹ * ∑ i ∈ Q, a i * (2 * (μ {σ | σ i = true}).toReal - 1)| ≤
      C_m * (1 / Rr ^ 3 * ∑ i ∈ Q, |a i|) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hS), inv_mul_le_iff₀ hS]
    calc |∑ i ∈ Q, a i * (2 * (μ {σ | σ i = true}).toReal - 1)|
        ≤ ∑ i ∈ Q, |a i| * (C_m * S / Rr ^ 3) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hm i hi) (abs_nonneg _)
      _ = S * (C_m * (1 / Rr ^ 3 * ∑ i ∈ Q, |a i|)) := by
          rw [← Finset.sum_mul]
          ring
  exact sq_le_sq' (by linarith [(abs_le.mp habs).1]) (abs_le.mp habs).2

end Schur

/-! ### The theorem -/

/-- **Bulk law on `ℤ³`, displays `(2.2)`, and the bulk Schur bound** (standalone, Section 2,
Section 2.1).

1. **Bulk law.** Fix `β ≥ 0` and a field `h`. If the gap of every spin mean between the `+` and `-`
 boundary conditions on the faces of `Q_{n+1}(0)` is at most `2 m_n(v) → 0`, then there is a
 probability measure `μ` on `{±1}^{ℤ³}` with positive cylinder probabilities, invariant under all
 translations and under `z ↦ -z`, and the cylinder probabilities of the free cubes `Q_n(0)`
 converge to those of `μ`.
2. **Thermal regime.** Let `μ_k` be the limits of the free cubes at `(β_k, h_k)`. Suppose the spin
 covariances in every free cube and every constant field lie between `0` and `G_β k (i - j)`, with
 `∑ G_β k ≤ χ_k`. Then `|E_{μ_k}[σ_i]| ≤ |u| S_k / R_k³`, the pair covariances of `μ_k` inherit
 the exponential bound assumed for `G_β` at distance at least `R_k`, and `S_k ≍ s_{R_k}`, for
 `k ≥ k₂`.
3. **Row sums and Schur bound.**
 (a) The kernel that equals `G_c ≤ C_G A` below distance `R` and `C_22 A_R e^{-c_22 |v| / R}` from
 there on has row sums at most `C_row R³ A_R`, where `C_row` depends only on the constants.
 (b) If the pair covariances of a law `μ` are nonnegative and dominated by a symmetric kernel with
 such row sums, and `c_S R⁶ A_R ≤ S²`, then the smear `S⁻¹ ∑_i f(i / R) σ_i` has variance at most
 `(C_row / c_S)` times the mesh `L²` norm squared of `f`. If also `|E_μ[σ_i]| ≤ C_m S / R³`, its
 second moment is at most this plus `(C_m · mesh L¹ norm)²`.

The vanishing spin gap in 1, the covariance bounds and scale comparisons in 2, and the regularity of
`A` in 3 are inputs. -/
theorem sec2_g1_connectorA_bulk_law_display22_and_bulk_schur_proof :
    let cubePts : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      Finset.Icc (c.1 - (r : ℤ)) (c.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.1 - (r : ℤ)) (c.2.1 + (r : ℤ)) ×ˢ
        Finset.Icc (c.2.2 - (r : ℤ)) (c.2.2 + (r : ℤ))
    let cubeFaces : (ℤ × ℤ × ℤ) → ℕ → Finset (ℤ × ℤ × ℤ) := fun c r =>
      (cubePts c r).filter (fun y =>
        |y.1 - c.1| = (r : ℤ) ∨ |y.2.1 - c.2.1| = (r : ℤ) ∨ |y.2.2 - c.2.2| = (r : ℤ))
    let freeCubeWithField : ∀ (n : ℕ) (β : ℝ) (_ : 0 ≤ β),
        (↥(cubePts (0, 0, 0) n) → ℝ) → FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
      fun _ β hβ h_ext =>
        { J := fun u v =>
            if |u.1.1 - v.1.1| + |u.1.2.1 - v.1.2.1| + |u.1.2.2 - v.1.2.2| = 1 then β else 0
          h := h_ext
          J_symm := fun u v =>
            congrArg (fun z : ℤ => if z = 1 then β else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  (abs_sub_comm u.1.1 v.1.1) (abs_sub_comm u.1.2.1 v.1.2.1))
                (abs_sub_comm u.1.2.2 v.1.2.2))
          J_nonneg := fun _ _ => ite_nonneg hβ le_rfl
          J_diag := fun u =>
            (congrArg (fun z : ℤ => if z = 1 then β else 0)
              (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                (congrArg₂ (fun a1 b1 : ℤ => a1 + b1)
                  ((congrArg abs (sub_self u.1.1)).trans abs_zero)
                  ((congrArg abs (sub_self u.1.2.1)).trans abs_zero))
                ((congrArg abs (sub_self u.1.2.2)).trans abs_zero))).trans
              (ite_eq_right_iff.mpr fun h0 => absurd h0 zero_ne_one) }
    let eucDist : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun u v =>
      Real.sqrt (((u.1 - v.1 : ℤ) : ℝ) ^ 2 + ((u.2.1 - v.2.1 : ℤ) : ℝ) ^ 2 +
        ((u.2.2 - v.2.2 : ℤ) : ℝ) ^ 2)
    -- Clause A1: bulk law `μ` on `{±1}^{ℤ³}` from `E⁺_n σ_v - E⁻_n σ_v ≤ 2 m_n(v) → 0`:
    -- positive marginals, invariance under translations and `z ↦ -z`, free-cube exhaustion
    (∀ (β h : ℝ) (hβ : 0 ≤ β),
      let M_free : ∀ n : ℕ, FiniteIsingModel ↥(cubePts (0, 0, 0) n) :=
        fun n => freeCubeWithField n β hβ (fun _ => h)
      let lift : ∀ n : ℕ, Finset (ℤ × ℤ × ℤ) → Finset ↥(cubePts (0, 0, 0) n) :=
        fun _ B => Finset.univ.filter (fun v => v.1 ∈ B)
      (∀ v : ℤ × ℤ × ℤ, ∃ m_seq : ℕ → ℝ, Filter.Tendsto m_seq Filter.atTop (nhds 0) ∧
        ∀ n : ℕ, v ∈ cubePts (0, 0, 0) n → ∀ hv1 : v ∈ cubePts (0, 0, 0) (n + 1),
          let F_bd := lift (n + 1) (cubeFaces (0, 0, 0) (n + 1))
          (M_free (n + 1)).condExpect F_bd (fun _ => true) (fun σ => spinVal (σ ⟨v, hv1⟩)) -
          (M_free (n + 1)).condExpect F_bd (fun _ => false) (fun σ => spinVal (σ ⟨v, hv1⟩)) ≤
            2 * m_seq n) →
      ∃ (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
        (_ : @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi μ),
        (∀ (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
          0 < (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
        (∀ (shift : ℤ × ℤ × ℤ) (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
          (μ {σ | ∀ v : ↥S, σ (v.1.1 + shift.1, v.1.2.1 + shift.2.1, v.1.2.2 + shift.2.2) = τ v}).toReal =
            (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
        (∀ (S : Finset (ℤ × ℤ × ℤ)) (τ : SpinConfig ↥S),
          (μ {σ | ∀ v : ↥S, σ (-v.1.1, -v.1.2.1, -v.1.2.2) = τ v}).toReal =
            (μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal) ∧
        (∀ (S : Finset (ℤ × ℤ × ℤ)),
          ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
            ∀ (τ : SpinConfig ↥S),
              Filter.Tendsto (fun n =>
                if hS : S ⊆ cubePts (0, 0, 0) n then
                  ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                      ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                    (M_free n).prob σ
                else 0)
                Filter.atTop
                (nhds ((μ {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal)))) ∧
    -- Clause A2: Thermal regime displays `(2.2)` and `S ≍ s_R` from `[DSS, Cor. 1.3]` + `[Hot]`
    (∀ (u : ℝ) (seq : RegimeSequence (.thermal u))
      (μ : ℕ → @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
      [∀ k, @MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi (μ k)]
      (G_β : ℕ → (ℤ × ℤ × ℤ) → ℝ) (A : ℕ → ℝ)
      (c_χ C_χ C_hot c_hot c_s C_s : ℝ) (k₂ : ℕ),
      0 < c_χ → 0 < C_χ → 0 < C_hot → 0 < c_hot → 0 < c_s → 0 < C_s →
      -- Free-cube exhaustion `M_{k,n} → μ_k`
      (∀ (k : ℕ) (S : Finset (ℤ × ℤ × ℤ)),
        ∃ n0 : ℕ, (∀ n ≥ n0, S ⊆ cubePts (0, 0, 0) n) ∧
          ∀ (τ : SpinConfig ↥S),
            Filter.Tendsto (fun n =>
              if hS : S ⊆ cubePts (0, 0, 0) n then
                ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig ↥(cubePts (0, 0, 0) n) =>
                    ∀ v : ↥S, σ ⟨v.1, hS v.2⟩ = τ v),
                  (freeCubeWithField n (seq.β k) (seq.β_pos k).le (fun _ => seq.h k)).prob σ
              else 0)
              Filter.atTop
              (nhds ((μ k {σ | ∀ v : ↥S, σ v.1 = τ v}).toReal))) →
      -- `[DSS, Cor. 1.3]` in every free cube & every constant field `h_val`
      (∀ (k n : ℕ) (h_val : ℝ) (i j : ↥(cubePts (0, 0, 0) n)),
        let M := freeCubeWithField n (seq.β k) (seq.β_pos k).le (fun _ => h_val)
        0 ≤ M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ∧
        M.cov (fun σ => spinVal (σ i)) (fun σ => spinVal (σ j)) ≤ G_β k (i.1 - j.1)) →
      -- `∑ G_β ≤ χ`
      (∀ (k : ℕ) (S_box : Finset (ℤ × ℤ × ℤ)), ∑ v ∈ S_box, G_β k v ≤ seq.χ k) →
      -- Scales & `[Hot]` for `k ≥ k₂`
      (∀ l : ℕ, 1 ≤ l → 0 < A l ∧ c_s * (l : ℝ) ^ 3 * Real.sqrt (A l) ≤ seq.s_scale l ∧
        seq.s_scale l ≤ C_s * (l : ℝ) ^ 3 * Real.sqrt (A l)) →
      (∀ k ≥ k₂,
        c_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ≤ seq.χ k ∧
        seq.χ k ≤ C_χ * (seq.R k : ℝ) ^ 3 * A (seq.R k) ∧
        ∀ v : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist v 0 →
          G_β k v ≤ C_hot * A (seq.R k) * Real.exp (-c_hot * (eucDist v 0 / (seq.R k : ℝ)))) →
      -- Conclusions: `(2.2)` for `μ_k` (`k ≥ k₂`) AND `S ≍ s_R` (`k ≥ k₂`)
      (∀ k ≥ k₂,
        (∀ i : ℤ × ℤ × ℤ,
          |2 * (μ k {σ | σ i = true}).toReal - 1| ≤ |u| * seq.S k / (seq.R k : ℝ) ^ 3) ∧
        (∀ i j : ℤ × ℤ × ℤ, (seq.R k : ℝ) ≤ eucDist i j →
          4 * ((μ k {σ | σ i = true ∧ σ j = true}).toReal -
            (μ k {σ | σ i = true}).toReal * (μ k {σ | σ j = true}).toReal) ≤
            C_hot * A (seq.R k) * Real.exp (-c_hot * (eucDist i j / (seq.R k : ℝ))))) ∧
      ∃ (c_S C_S : ℝ), 0 < c_S ∧ 0 < C_S ∧
        ∀ k ≥ k₂, c_S * seq.s_scale (seq.R k) ≤ seq.S k ∧ seq.S k ≤ C_S * seq.s_scale (seq.R k)) ∧
    -- Clause A3: row sum of the piecewise kernel, and the bulk Schur variance and second-moment bound
    ((∀ (C_G C_A C_22 c_22 p_plus : ℝ),
        0 < C_G → 0 < C_A → 0 < C_22 → 0 < c_22 → 0 < p_plus → p_plus < 3 / 2 →
        ∃ C_row : ℝ, 0 < C_row ∧
          ∀ (R : ℕ) (A : ℕ → ℝ) (G_c : (ℤ × ℤ × ℤ) → ℝ),
            1 ≤ R → (∀ l : ℕ, 1 ≤ l → 0 < A l) →
            (∀ v : ℤ × ℤ × ℤ, 0 ≤ G_c v ∧
              G_c v ≤ C_G * A (max 1 (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)))) →
            (∀ l : ℕ, 1 ≤ l → l ≤ R → A l / A R ≤ C_A * ((R : ℝ) / (l : ℝ)) ^ p_plus) →
            let G : (ℤ × ℤ × ℤ) → ℝ := fun v =>
              if eucDist v 0 < (R : ℝ) then G_c v
              else C_22 * A R * Real.exp (-c_22 * (eucDist v 0 / (R : ℝ)))
            ∀ (Λ : Finset (ℤ × ℤ × ℤ)), ∀ i ∈ Λ,
              ∑ j ∈ Λ, G (i - j) ≤ C_row * (R : ℝ) ^ 3 * A R) ∧
     (∀ (μ : @MeasureTheory.Measure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi)
        [@MeasureTheory.IsProbabilityMeasure ((ℤ × ℤ × ℤ) → Bool) MeasurableSpace.pi μ]
        (L R : ℕ) (S C_row c_S A_R : ℝ) (G : (ℤ × ℤ × ℤ) → ℝ) (f : (ℝ × ℝ × ℝ) → ℝ),
        1 ≤ R → 0 < S → 0 ≤ C_row → 0 < c_S → 0 ≤ A_R → c_S * (R : ℝ) ^ 6 * A_R ≤ S ^ 2 →
        (∀ v, 0 ≤ G v ∧ G (-v) = G v) →
        let Q_LR := cubePts (0, 0, 0) (L * R)
        let covSpin : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℝ := fun i j =>
          4 * ((μ {σ | σ i = true ∧ σ j = true}).toReal -
            (μ {σ | σ i = true}).toReal * (μ {σ | σ j = true}).toReal)
        (∀ i ∈ Q_LR, ∀ j ∈ Q_LR, 0 ≤ covSpin i j ∧ covSpin i j ≤ G (i - j)) →
        (∀ i ∈ Q_LR, ∑ j ∈ Q_LR, G (i - j) ≤ C_row * (R : ℝ) ^ 3 * A_R) →
        let pt : (ℤ × ℤ × ℤ) → ℝ × ℝ × ℝ := fun i =>
          ((i.1 : ℝ) / (R : ℝ), (i.2.1 : ℝ) / (R : ℝ), (i.2.2 : ℝ) / (R : ℝ))
        let Xμ : ((ℤ × ℤ × ℤ) → Bool) → ℝ := fun σ =>
          S⁻¹ * ∑ i ∈ Q_LR, f (pt i) * spinVal (σ i)
        let meshL2 : ℝ := (1 / (R : ℝ) ^ 3) * ∑ i ∈ Q_LR, (f (pt i)) ^ 2
        let meshL1 : ℝ := (1 / (R : ℝ) ^ 3) * ∑ i ∈ Q_LR, |f (pt i)|
        (∫ σ, (Xμ σ - ∫ τ, Xμ τ ∂μ) ^ 2 ∂μ ≤ (C_row / c_S) * meshL2) ∧
        (∀ C_m : ℝ, 0 ≤ C_m →
          (∀ i ∈ Q_LR, |2 * (μ {σ | σ i = true}).toReal - 1| ≤ C_m * S / (R : ℝ) ^ 3) →
          ∫ σ, (Xμ σ) ^ 2 ∂μ ≤ (C_row / c_S) * meshL2 + (C_m * meshL1) ^ 2))) := by
  intro cubePts cubeFaces freeCubeWithField eucDist
  have hnrm : ∀ v : ℤ × ℤ × ℤ, |(v.1 : ℝ)| ≤ eucDist v 0 ∧ |(v.2.1 : ℝ)| ≤ eucDist v 0 ∧
      |(v.2.2 : ℝ)| ≤ eucDist v 0 := by
    intro v
    have heq : eucDist v 0 = Real.sqrt ((v.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 + (v.2.2 : ℝ) ^ 2) := by
      simp only [eucDist, Prod.fst_zero, Prod.snd_zero, sub_zero]
    rw [heq]
    refine ⟨Real.abs_le_sqrt ?_, Real.abs_le_sqrt ?_, Real.abs_le_sqrt ?_⟩ <;>
      linarith [sq_nonneg (v.1 : ℝ), sq_nonneg (v.2.1 : ℝ), sq_nonneg (v.2.2 : ℝ)]
  refine ⟨fun β h hβ => bulk_law_h23 β h hβ, ?_, ?_, ?_⟩
  · intro u seq μ hprob G_β A c_χ C_χ C_hot c_hot c_s C_s k₂ hc_χ hC_χ _ _ hc_s hC_s hexh hcov hsum
      hscale hhot
    have hbulk := fun k => bulk_mean_and_cov_le_h23 (μ k) (seq.β k) (seq.h k) (seq.β_pos k).le
      (G_β k) (seq.χ k) (hexh k) (fun n t i j => hcov k n t i j) (hsum k)
    have hS2 : ∀ k, (seq.S k) ^ 2 = (seq.R k : ℝ) ^ 3 * seq.χ k :=
      fun k => (seq.β_regime.1 k).2.2.2.2.2
    have hR0 : ∀ k, (0 : ℝ) < (seq.R k : ℝ) := fun k => Nat.cast_pos.mpr (seq.R_pos k)
    refine ⟨fun k hk => ⟨fun i => ?_, fun i j hij => ?_⟩, Real.sqrt c_χ / C_s, Real.sqrt C_χ / c_s,
      div_pos (Real.sqrt_pos.mpr hc_χ) hC_s, div_pos (Real.sqrt_pos.mpr hC_χ) hc_s, fun k hk => ?_⟩
    · refine ((hbulk k).1 i).trans (le_of_eq ?_)
      have hR3 := (pow_pos (hR0 k) 3).ne'
      have hSk := (seq.S_pos k).ne'
      have hu : seq.h k = u / seq.S k := seq.h_def k
      have hχ : seq.χ k = (seq.S k) ^ 2 / (seq.R k : ℝ) ^ 3 := by
        rw [hS2 k, mul_div_cancel_left₀ _ hR3]
      rw [hu, abs_div, abs_of_pos (seq.S_pos k), hχ]
      field_simp
    · have hdist : eucDist (i - j) 0 = eucDist i j := by
        simp only [eucDist, Prod.fst_zero, Prod.snd_zero, sub_zero, Prod.fst_sub, Prod.snd_sub]
      have h1 := (hhot k hk).2.2 (i - j) (hij.trans_eq hdist.symm)
      rw [hdist] at h1
      exact ((hbulk k).2 i j).trans h1
    · have hR1 : 1 ≤ seq.R k := seq.R_pos k
      obtain ⟨hA, hs1, hs2⟩ := hscale (seq.R k) hR1
      exact scale_compare_h23 hc_χ hC_χ hc_s hC_s (hR0 k) (seq.S_pos k) hA (hS2 k) (hhot k hk).1
        (hhot k hk).2.1 hs1 hs2
  · intro C_G C_A C_22 c_22 p_plus hC_G hC_A hC_22 hc_22 _ hp
    refine ⟨27 * (C_G * C_A) + C_22 * (1 + 6 / c_22) ^ 3, by positivity, ?_⟩
    intro R A G_c hR hA hG hreg G Λ i _
    exact piecewise_row_sum_h23 (fun v => eucDist v 0) hnrm hC_G hC_A hC_22 hc_22 hp R A G_c hR hA
      hG hreg Λ i
  · intro μ hμ L R S C_row c_S A_R G f hR hS hC hc _ hscale hG Q_LR covSpin hcov hrow pt Xμ meshL2
      meshL1
    exact bulk_schur_h23 μ Q_LR (fun i => f (pt i)) (R : ℝ) S C_row c_S A_R G
      (Nat.cast_pos.mpr hR) hS hC hc hscale (fun v => (hG v).2) hcov hrow

end IsingStableParticles.Proofs
