-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.TorusTransfer
public import IsingStableParticles.Proofs.Wave2FiniteIsingBridge
public import IsingStableParticles.Proofs.Wave3RowTransfer
public import IsingStableParticles.Proofs.Wave3Unification
public import IsingStableParticles.Proofs.Wave5TorusRPAndMainBridge
public import IsingStableParticles.Proofs.Wave8Lemma42ConcentricCubes

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators Matrix
open Filter Topology

/-!
# Exact Single-Cut Stationary Cylinder & Periodic Cube Boundary Averages

This module formalizes the exact finite-volume cut identity on the single reference periodic cube
`M₀ = torusBoxModel w w w R` (`N = w * R ≥ 300`) and discharges the boundary-mixture hypotheses
`lam_cyl`, `lam_cube`, and `lam_bulk` of Lemma 4.2 (Section 4.2, Section 4.2) as well as the exact
reflected-window trimming for finite-window cylinder sampling (`E_cyl h`, Section 5.2, Section 5.2):

1. **`finite_ising_weighted_dlr_boundary_average_proof`** (standalone):
 On any `FiniteIsingModel V` with pairwise disjoint `I, B, U : Finset V` where `B` separates `I`
 from `V \ (I ∪ B)`, and any nonnegative `U`-local weight `H` with `M.expect H = 1`, proves the
 exact finite identity `M.expect (H * f) = ∑ b, lam b * M.condExpect B b f` for every `I`-local
 observable `f`, with a single `f`-independent probability law `lam b = ∑_{σ|_B = b} M.prob σ * H σ`.

2. **`torus_single_cut_cylinder_and_cube_boundary_average_proof`** (standalone):
 On `M₀ = torusBoxModel w w w R` (`w ≥ 100`, `R ≥ 3`, `β > 0`, `h : ℝ`) with any concrete
 Perron–Frobenius spectrum `IsConcreteTorusSpectrum w w R β h S lam ξ`, cuts the directed time
 edge from `r_B + 1` to `r_B + 2` (both full spatial rows strictly outside `[-r_B, r_B]`) using
 `H(s) = Z · π(s₀) / P(s_{N-1}, s₀)` (`Z = tr(T^N) / λ^N`) to derive ONE `f`-independent
 probability law `lam_cyl` on `SpinConfig B₀` and ONE `f`-independent probability law `lam_cube`
 on `SpinConfig B₀` (from `H = 1`) representing the exact `N`-row stationary cylinder expectation
 and the exact periodic cube expectation `M₀.expect` for every observable supported strictly
 inside `B₀` (without any cylinder-length limit).

3. **`stationary_cylinder_reflected_window_trimming_proof`** (standalone):
 Trims unused leading and trailing rows of the `N`-row stationary Markov chain by stationarity
 and stochasticity and sums intervening `h` edges to `P^h` (both `h = 0` with shared row `0`
 and `h ≥ 1`), proving that the reflected-window sampling expectation `E_cyl h` equals the
 `N`-row stationary cylinder expectation on the embedded window, and hence its real and imaginary
 parts are exact `B₀`-boundary mixtures under `lam_cyl` whenever `2 L + h ≤ 2 r_A` and spatial
 supports lie inside `[-r_A, r_A]²`.

4. **`sec4_concentric_cubes_to_cylinder_bulk_compare_from_single_cut_and_periodic_exhaustion_proof`**
 (conditional Lemma 4.2 bridge):
 Discharges ALL THREE boundary-mixture laws (`lam_cyl` via Theorem 2 single-cut, `lam_cube` via
 Theorem 2 `H = 1`, and `lam_bulk` via Section 4.2 Theorem 1 + closedness of `[min g, max g]` under
 periodic-box local convergence) and invokes Section 4.2 Theorem 2 directly to derive Lemma 4.2.
-/

/-! ### Part 1: General Finite-Ising Weighted Spatial Markov Identity -/

private lemma pinConfigs_nonempty_w9 {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (τ : SpinConfig S) : (pinConfigs S τ).Nonempty := by
  refine ⟨fun v => if hv : v ∈ S then τ ⟨v, hv⟩ else false, ?_⟩
  simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
  intro v
  simp [v.2]

private lemma sum_weight_pinConfigs_pos_w9 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) :
    0 < ∑ σ ∈ pinConfigs S τ, M.weight σ := by
  refine Finset.sum_pos (fun σ _ => ?_) (pinConfigs_nonempty_w9 S τ)
  exact Real.exp_pos _

private lemma partFn_pos_w9 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) : 0 < M.partFn := by
  unfold FiniteIsingModel.partFn
  refine Finset.sum_pos (fun σ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩

private lemma sum_prob_mul_eq_sum_prob_mul_condExpect_w9 {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) (f : SpinConfig V → ℝ) :
    (∑ σ ∈ pinConfigs S τ, M.prob σ * f σ) =
      (∑ σ ∈ pinConfigs S τ, M.prob σ) * M.condExpect S τ f := by
  have hZ : M.partFn ≠ 0 := ne_of_gt (partFn_pos_w9 M)
  have hW : (∑ σ ∈ pinConfigs S τ, M.weight σ) ≠ 0 :=
    ne_of_gt (sum_weight_pinConfigs_pos_w9 M S τ)
  unfold FiniteIsingModel.prob FiniteIsingModel.condExpect
  have h1 : (∑ σ ∈ pinConfigs S τ, M.weight σ / M.partFn * f σ) =
      (∑ σ ∈ pinConfigs S τ, M.weight σ * f σ) / M.partFn := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => by ring
  have h2 : (∑ σ ∈ pinConfigs S τ, M.weight σ / M.partFn) =
      (∑ σ ∈ pinConfigs S τ, M.weight σ) / M.partFn := by
    rw [Finset.sum_div]
  rw [h1, h2]
  field_simp [hZ, hW]

private lemma sum_univ_eq_sum_pinConfigs_w9 {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (g : SpinConfig V → ℝ) :
    (∑ σ : SpinConfig V, g σ) = ∑ τ : SpinConfig S, ∑ σ ∈ pinConfigs S τ, g σ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : SpinConfig V => fun v : S => σ v.1)
    (t := (Finset.univ : Finset (SpinConfig S))) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, pinConfigs, funext_iff]

/-- Theorem 1 (standalone): General finite-Ising weighted spatial Markov identity.
For any `FiniteIsingModel V`, pairwise disjoint `I, B, U : Finset V` with `B` separating `I` from
`V \ (I ∪ B)`, and any nonnegative `U`-local weight `H` with `M.expect H = 1`, the single
`f`-independent probability distribution `lam b = ∑_{σ|_B = b} M.prob σ * H σ` on `SpinConfig B`
satisfies `M.expect (H * f) = ∑ b, lam b * M.condExpect B b f` for every `I`-local `f`. -/
theorem finite_ising_weighted_dlr_boundary_average_proof {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (I B U : Finset V)
    (hIB : Disjoint I B) (hIU : Disjoint I U) (hBU : Disjoint B U)
    (hsep : ∀ x ∈ I, ∀ y : V, y ∉ I ∪ B → M.J x y = 0)
    (H : SpinConfig V → ℝ)
    (hH_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ U, σ₁ v = σ₂ v) → H σ₁ = H σ₂)
    (hH_nn : ∀ σ : SpinConfig V, 0 ≤ H σ)
    (hH_norm : M.expect H = 1) :
    let lam : SpinConfig B → ℝ := fun b => ∑ σ ∈ pinConfigs B b, M.prob σ * H σ
    (∀ b : SpinConfig B, 0 ≤ lam b) ∧
    (∑ b : SpinConfig B, lam b) = 1 ∧
    (∀ f : SpinConfig V → ℝ,
      (∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ I, σ₁ v = σ₂ v) → f σ₁ = f σ₂) →
      M.expect (fun σ => H σ * f σ) = ∑ b : SpinConfig B, lam b * M.condExpect B b f) := by
  intro lam
  have hprob_nn : ∀ σ : SpinConfig V, 0 ≤ M.prob σ := fun σ =>
    div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (partFn_pos_w9 M))
  have hlam_nn : ∀ b : SpinConfig B, 0 ≤ lam b := fun b =>
    Finset.sum_nonneg fun σ _ => mul_nonneg (hprob_nn σ) (hH_nn σ)
  have hlam_sum : (∑ b : SpinConfig B, lam b) = 1 := by
    have h := (sum_univ_eq_sum_pinConfigs_w9 B (fun σ => M.prob σ * H σ)).symm
    simpa [lam, FiniteIsingModel.expect] using h.trans hH_norm
  refine ⟨hlam_nn, hlam_sum, ?_⟩
  intro f hf_loc
  -- Equivalence `SpinConfig (B ∪ U) ≃ SpinConfig B × SpinConfig U`
  let eqvBU : SpinConfig (B ∪ U : Finset V) ≃ SpinConfig B × SpinConfig U :=
    { toFun := fun τ =>
        (fun v => τ ⟨v.1, Finset.mem_union_left U v.2⟩,
         fun v => τ ⟨v.1, Finset.mem_union_right B v.2⟩)
      invFun := fun p v =>
        if hv : v.1 ∈ B then p.1 ⟨v.1, hv⟩
        else p.2 ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
      left_inv := fun τ => by
        funext ⟨v, hv⟩
        by_cases hvB : v ∈ B <;> simp [hvB]
      right_inv := fun ⟨b, u⟩ => by
        ext ⟨v, hv⟩
        · simp [hv]
        · have hvB : v ∉ B := Finset.disjoint_right.mp hBU hv
          simp [hvB] }
  let extH : SpinConfig (B ∪ U : Finset V) → ℝ := fun τ =>
    H (fun v => if hv : v ∈ (B ∪ U : Finset V) then τ ⟨v, hv⟩ else false)
  have hH_const : ∀ (τ : SpinConfig (B ∪ U : Finset V)) (σ : SpinConfig V),
      σ ∈ pinConfigs (B ∪ U) τ → H σ = extH τ := by
    intro τ σ hσ
    have hpin := (Finset.mem_filter.mp hσ).2
    refine hH_loc σ _ fun v hvU => ?_
    have hvBU : v ∈ (B ∪ U : Finset V) := Finset.mem_union_right B hvU
    simp only [hvBU, ↓reduceDIte]
    exact hpin ⟨v, hvBU⟩
  unfold FiniteIsingModel.expect
  rw [sum_univ_eq_sum_pinConfigs_w9 (B ∪ U)]
  have hstep1 :
      (∑ τ : SpinConfig (B ∪ U : Finset V), ∑ σ ∈ pinConfigs (B ∪ U) τ, M.prob σ * (H σ * f σ)) =
      ∑ τ : SpinConfig (B ∪ U : Finset V),
        (∑ σ ∈ pinConfigs (B ∪ U) τ, M.prob σ * H σ) *
          M.condExpect B (fun v => τ ⟨v.1, Finset.mem_union_left U v.2⟩) f := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hpull1 : (∑ σ ∈ pinConfigs (B ∪ U) τ, M.prob σ * (H σ * f σ)) =
        extH τ * ∑ σ ∈ pinConfigs (B ∪ U) τ, M.prob σ * f σ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ => by rw [hH_const τ σ hσ]; ring
    have hpull2 : (∑ σ ∈ pinConfigs (B ∪ U) τ, M.prob σ * H σ) =
        extH τ * ∑ σ ∈ pinConfigs (B ∪ U) τ, M.prob σ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ => by rw [hH_const τ σ hσ]; ring
    rw [hpull1, hpull2, sum_prob_mul_eq_sum_prob_mul_condExpect_w9,
      finite_ising_dlr_markov_property_proof M I B U hIB hIU hBU hsep f hf_loc τ, mul_assoc]
  rw [hstep1]
  rw [Fintype.sum_equiv eqvBU _
    (fun p : SpinConfig B × SpinConfig U =>
      (∑ σ ∈ pinConfigs (B ∪ U) (eqvBU.symm p), M.prob σ * H σ) * M.condExpect B p.1 f)
    (fun τ => by
      have hfst : (eqvBU τ).1 = fun v => τ ⟨v.1, Finset.mem_union_left U v.2⟩ := rfl
      rw [Equiv.symm_apply_apply, hfst])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  rw [← Finset.sum_mul]
  congr 1
  -- Partition `pinConfigs B b` by the `U`-restriction `u : SpinConfig U`
  dsimp only [lam]
  rw [← Finset.sum_fiberwise_of_maps_to (s := pinConfigs B b)
    (g := fun σ : SpinConfig V => fun v : U => σ v.1)
    (t := (Finset.univ : Finset (SpinConfig U))) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hσ
    refine ⟨?_, ?_⟩
    · intro ⟨v, hvB⟩
      have h := hσ ⟨v, Finset.mem_union_left U hvB⟩
      simpa [eqvBU, hvB] using h
    · funext ⟨v, hvU⟩
      have hvB : v ∉ B := Finset.disjoint_right.mp hBU hvU
      have h := hσ ⟨v, Finset.mem_union_right B hvU⟩
      simpa [eqvBU, hvB] using h
  · rintro ⟨hB, hU⟩ ⟨v, hvBU⟩
    by_cases hvB : v ∈ B
    · simpa [eqvBU, hvB] using hB ⟨v, hvB⟩
    · have hvU : v ∈ U := (Finset.mem_union.mp hvBU).resolve_left hvB
      have h := congrFun hU ⟨v, hvU⟩
      simpa [eqvBU, hvB] using h

/-! ### Part 2: Exact Single-Cut Stationary Cylinder & Cube Boundary Averages on `M₀` -/

/-- Exact cyclic weight identity for `torusBoxModel w w w R` expressed as a product of
`torusTransferMatrix` entries along the cyclic time order starting at `t0 : ZMod (w * R)`. -/
private lemma torusBoxModel_weight_eq_cyclic_prod_w9 (w R : ℕ) (hw : 1 ≤ w) (hR : 3 ≤ R)
    [NeZero (w * R)] (β h : ℝ) (hβ : 0 ≤ β) (t0 : ZMod (w * R))
    (σ : SpinConfig (TorusBox w w w R)) :
    (torusBoxModel w w w R hw hw hw hR β h hβ).weight σ =
      ∏ k : Fin (w * R),
        torusTransferMatrix w w R β h
          (fun i : TorusRow w w R => σ (i.1, i.2, t0 + (k.1 : ZMod (w * R))))
          (fun i : TorusRow w w R => σ (i.1, i.2, t0 + ((k.1 : ZMod (w * R)) + 1))) := by
  let N := w * R
  let M0 := torusBoxModel w w w R hw hw hw hR β h hβ
  let slice : ZMod N → SpinConfig (TorusRow w w R) := fun k i => σ (i.1, i.2, k)
  have h1 : M0.weight σ = ∏ k : ZMod N, torusTransferMatrix w w R β h (slice k) (slice (k + 1)) := by
    unfold FiniteIsingModel.weight
    rw [torusBoxModel_hamiltonian_eq w w w R hw hw hw hR β h hβ σ]
    dsimp [torusTransferMatrix]
    rw [← Real.exp_sum]
    congr 1
    have hshift : (∑ k : ZMod N, (1 / 2 : ℝ) * torusRowPotential w w R β h (slice (k + 1))) =
        ∑ k : ZMod N, (1 / 2 : ℝ) * torusRowPotential w w R β h (slice k) :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ => rfl
    have hpot :
        (∑ k : ZMod N,
          ((1 / 2 : ℝ) * torusRowPotential w w R β h (slice k) +
           β * (∑ i : TorusRow w w R, spinVal (slice k i) * spinVal (slice (k + 1) i)) +
           (1 / 2 : ℝ) * torusRowPotential w w R β h (slice (k + 1)))) =
        (∑ k : ZMod N, torusRowPotential w w R β h (slice k)) +
        β * (∑ k : ZMod N, ∑ i : TorusRow w w R, spinVal (slice k i) * spinVal (slice (k + 1) i)) := by
      simp_rw [Finset.sum_add_distrib]
      rw [hshift]; simp_rw [← Finset.mul_sum]; ring
    rw [hpot]
    unfold torusBoxHamiltonian torusRowPotential
    let boxEqv : TorusBox w w w R ≃ ZMod N × TorusRow w w R :=
      { toFun := fun ⟨a, b, c⟩ => (c, (a, b))
        invFun := fun ⟨c, a, b⟩ => (a, b, c)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hfield : (∑ x : TorusBox w w w R, spinVal (σ x)) =
        ∑ k : ZMod N, ∑ i : TorusRow w w R, spinVal (slice k i) := by
      rw [Fintype.sum_equiv boxEqv _ (fun p => spinVal (slice p.1 p.2)) (fun ⟨_, _, _⟩ => rfl)]
      exact Fintype.sum_prod_type _
    have hbond :
        (∑ x : TorusBox w w w R,
          (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2)) +
           spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2)) +
           spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1)))) =
        (∑ k : ZMod N, ∑ i : TorusRow w w R,
          (spinVal (slice k i) * spinVal (slice k (i.1 + 1, i.2)) +
           spinVal (slice k i) * spinVal (slice k (i.1, i.2 + 1)))) +
        (∑ k : ZMod N, ∑ i : TorusRow w w R,
          spinVal (slice k i) * spinVal (slice (k + 1) i)) := by
      rw [Fintype.sum_equiv boxEqv _
        (fun p => spinVal (slice p.1 p.2) * spinVal (slice p.1 (p.2.1 + 1, p.2.2)) +
                  spinVal (slice p.1 p.2) * spinVal (slice p.1 (p.2.1, p.2.2 + 1)) +
                  spinVal (slice p.1 p.2) * spinVal (slice (p.1 + 1) p.2))
        (fun ⟨_, _, _⟩ => rfl)]
      rw [Fintype.sum_prod_type]; simp_rw [Finset.sum_add_distrib]
    rw [hfield, hbond]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [h1]
  let eqZ : Fin N ≃ ZMod N :=
    { toFun := fun k => t0 + (k.1 : ZMod N)
      invFun := fun z => ⟨(z - t0).val, ZMod.val_lt _⟩
      left_inv := fun k => by
        apply Fin.ext
        simp only [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt k.2]
      right_inv := fun z => by
        simp only [ZMod.natCast_zmod_val, add_sub_cancel] }
  symm
  refine Fintype.prod_equiv eqZ _ (fun z => torusTransferMatrix w w R β h (slice z) (slice (z + 1))) ?_
  intro k
  dsimp only [eqZ, Equiv.coe_fn_mk, slice]
  rw [add_assoc]

/-- Exact cyclic cancellation of `ξ` ratios in `markovKernelOfPerron`:
for any `N ≥ 1` (`[NeZero N]`) and path `s : Fin N → α`, the cyclic product of `P` equals the
cyclic product of `T` divided by `lam ^ N`. -/
private lemma cyclic_prod_markovKernel_eq_div_pow_w9 {α : Type*} [Fintype α]
    (T : Matrix α α ℝ) (lam : ℝ) (ξ : α → ℝ)
    (hlam : 0 < lam) (hξ : ∀ a, 0 < ξ a)
    (N : ℕ) [NeZero N] (s : Fin N → α) :
    let P := markovKernelOfPerron T lam ξ
    (∏ k : Fin (N - 1), P (s (Fin.ofNat N k.1)) (s (Fin.ofNat N (k.1 + 1)))) *
      P (s (Fin.ofNat N (N - 1))) (s (Fin.ofNat N 0)) =
    ((∏ k : Fin (N - 1), T (s (Fin.ofNat N k.1)) (s (Fin.ofNat N (k.1 + 1)))) *
      T (s (Fin.ofNat N (N - 1))) (s (Fin.ofNat N 0))) / lam ^ N := by
  intro P
  have hNpos : 0 < N := NeZero.pos N
  have htele : ∀ m : ℕ, m ≤ N - 1 →
      (∏ k : Fin m, P (s (Fin.ofNat N k.1)) (s (Fin.ofNat N (k.1 + 1)))) =
      (ξ (s (Fin.ofNat N m)) / ξ (s (Fin.ofNat N 0))) *
        ((∏ k : Fin m, T (s (Fin.ofNat N k.1)) (s (Fin.ofNat N (k.1 + 1)))) / lam ^ m) := by
    intro m hm
    induction m with
    | zero =>
      have hξ0 : ξ (s (Fin.ofNat N 0)) ≠ 0 := ne_of_gt (hξ _)
      simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, div_one, mul_one]
      exact (div_self hξ0).symm
    | succ m ih =>
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      simp only [P, markovKernelOfPerron]
      have hξm : ξ (s (Fin.ofNat N m)) ≠ 0 := ne_of_gt (hξ _)
      have hξ0 : ξ (s (Fin.ofNat N 0)) ≠ 0 := ne_of_gt (hξ _)
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam
      rw [pow_succ]
      field_simp [hξm, hξ0, hlam_ne]
  rw [htele (N - 1) le_rfl]
  simp only [P, markovKernelOfPerron]
  have hξlast : ξ (s (Fin.ofNat N (N - 1))) ≠ 0 := ne_of_gt (hξ _)
  have hξ0 : ξ (s (Fin.ofNat N 0)) ≠ 0 := ne_of_gt (hξ _)
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam
  have hpow : lam ^ (N - 1) * lam = lam ^ N := by
    rw [← pow_succ, Nat.sub_add_cancel hNpos]
  field_simp [hξlast, hξ0, hlam_ne]
  rw [← hpow]
  ring

/-- Exact normalization of the stationary `N`-row Markov path law:
if `∑ s', P s s' = 1` and `∑ s, π s = 1`, then the sum of `π(s_0) ∏_{k=0}^{N-2} P(s_k, s_{k+1})`
over all `s : Fin N → α` equals `1`. -/
private lemma markov_chain_total_mass_succ_w9 {α : Type*} [Fintype α]
    (P : Matrix α α ℝ) (π : α → ℝ)
    (hP_stoch : ∀ s, (∑ s', P s s') = 1)
    (hπ_sum : (∑ s, π s) = 1) :
    ∀ m : ℕ,
      (∑ s : Fin (m + 1) → α,
        π (s (Fin.ofNat (m + 1) 0)) *
          ∏ k : Fin m, P (s (Fin.ofNat (m + 1) k.1)) (s (Fin.ofNat (m + 1) (k.1 + 1)))) = 1 := by
  intro m
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    let e0 : (Fin 1 → α) ≃ α :=
      { toFun := fun s => s 0
        invFun := fun a _ => a
        left_inv := fun s => by funext i; fin_cases i; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e0 _ π (fun s => by congr 1)]
    exact hπ_sum
  | succ m ih =>
    let eqv : (Fin (m + 2) → α) ≃ (Fin (m + 1) → α) × α :=
      { toFun := fun s => (fun i => s i.castSucc, s (Fin.last (m + 1)))
        invFun := fun p i =>
          if hi : i.1 < m + 1 then p.1 ⟨i.1, hi⟩ else p.2
        left_inv := fun s => by
          funext i
          by_cases hi : i.1 < m + 1
          · simp only [hi, ↓reduceDIte]; rfl
          · have hlast : i = Fin.last (m + 1) := by
              apply Fin.ext; simp only [Fin.val_last]; have := i.2; omega
            simp only [hi, ↓reduceDIte]
            rw [hlast]
        right_inv := fun ⟨p, a⟩ => by
          ext i
          · simp [i.2]
          · simp }
    rw [Fintype.sum_equiv eqv _
      (fun p : (Fin (m + 1) → α) × α =>
        (π (p.1 (Fin.ofNat (m + 1) 0)) *
          ∏ k : Fin m, P (p.1 (Fin.ofNat (m + 1) k.1)) (p.1 (Fin.ofNat (m + 1) (k.1 + 1)))) *
          P (p.1 (Fin.ofNat (m + 1) m)) p.2)
      (fun s => by
        have h0 : Fin.ofNat (m + 2) 0 = (Fin.ofNat (m + 1) 0).castSucc := Fin.ext (by simp)
        have hprod :
            (∏ k : Fin (m + 1), P (s (Fin.ofNat (m + 2) k.1)) (s (Fin.ofNat (m + 2) (k.1 + 1)))) =
            (∏ k : Fin m, P (s (Fin.ofNat (m + 1) k.1).castSucc)
              (s (Fin.ofNat (m + 1) (k.1 + 1)).castSucc)) *
            P (s (Fin.ofNat (m + 1) m).castSucc) (s (Fin.last (m + 1))) := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun k _ => ?_
            simp only [Fin.val_castSucc]
            have ha : Fin.ofNat (m + 2) k.1 = (Fin.ofNat (m + 1) k.1).castSucc := by
              apply Fin.ext
              simp only [Fin.val_castSucc, Fin.val_ofNat]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hb : Fin.ofNat (m + 2) (k.1 + 1) = (Fin.ofNat (m + 1) (k.1 + 1)).castSucc := by
              apply Fin.ext
              simp only [Fin.val_castSucc, Fin.val_ofNat]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [ha, hb]
          · have hc : Fin.ofNat (m + 2) (Fin.last m).1 = (Fin.ofNat (m + 1) m).castSucc := by
              apply Fin.ext
              simp only [Fin.val_castSucc, Fin.val_last, Fin.val_ofNat]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hd : Fin.ofNat (m + 2) ((Fin.last m).1 + 1) = Fin.last (m + 1) := by
              apply Fin.ext
              simp only [Fin.val_last, Fin.val_ofNat]
              rw [Nat.mod_eq_of_lt (by omega)]
            rw [hc, hd]
        simp only [eqv, Equiv.coe_fn_mk]
        rw [h0, hprod, mul_assoc])]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ p : Fin (m + 1) → α,
        (∑ a : α,
          (π (p (Fin.ofNat (m + 1) 0)) *
            ∏ k : Fin m, P (p (Fin.ofNat (m + 1) k.1)) (p (Fin.ofNat (m + 1) (k.1 + 1)))) *
          P (p (Fin.ofNat (m + 1) m)) a) =
        π (p (Fin.ofNat (m + 1) 0)) *
          ∏ k : Fin m, P (p (Fin.ofNat (m + 1) k.1)) (p (Fin.ofNat (m + 1) (k.1 + 1))) := by
      intro p
      rw [← Finset.mul_sum, hP_stoch, mul_one]
    simp_rw [hinner]
    exact ih

private lemma markov_chain_total_mass_w9 {α : Type*} [Fintype α]
    (P : Matrix α α ℝ) (π : α → ℝ)
    (hP_stoch : ∀ s, (∑ s', P s s') = 1)
    (hπ_sum : (∑ s, π s) = 1)
    (N : ℕ) [NeZero N] :
    (∑ s : Fin N → α,
      π (s (Fin.ofNat N 0)) *
        ∏ k : Fin (N - 1), P (s (Fin.ofNat N k.1)) (s (Fin.ofNat N (k.1 + 1)))) = 1 := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    convert markov_chain_total_mass_succ_w9 P π hP_stoch hπ_sum m

private lemma emb0_inj_w9 (w R : ℕ) (hw : 100 ≤ w) (hR : 3 ≤ R) [NeZero (w * R)] :
    let N := w * R
    let r_B : ℕ := (9 * w * R) / 20
    Function.Injective (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
      ((((u.1.1 : ZMod N) - (r_B : ZMod N)),
        ((u.2.1.1 : ZMod N) - (r_B : ZMod N)),
        ((u.2.2.1 : ZMod N) - (r_B : ZMod N))) : TorusBox w w w R)) := by
  intro N r_B u v huv
  have h2r : 2 * r_B + 1 < N := by
    have hN : 300 ≤ N := Nat.mul_le_mul hw hR
    have hrB : r_B = (9 * N) / 20 := by dsimp only [r_B, N]; congr 1; ring
    omega
  have hinj1 : ∀ a b : Fin (2 * r_B + 1),
      ((a.1 : ZMod N) - (r_B : ZMod N)) = ((b.1 : ZMod N) - (r_B : ZMod N)) → a = b := by
    intro a b hab
    have hEq : (a.1 : ZMod N) = (b.1 : ZMod N) := sub_left_inj.mp hab
    have hval := congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_trans a.2 h2r), Nat.mod_eq_of_lt (lt_trans b.2 h2r)] at hval
    exact Fin.ext hval
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  have h1 := congrArg Prod.fst huv
  have h2 := congrArg (fun p : TorusBox w w w R => p.2.1) huv
  have h3 := congrArg (fun p : TorusBox w w w R => p.2.2) huv
  exact Prod.ext (hinj1 u1 v1 h1) (Prod.ext (hinj1 u2 v2 h2) (hinj1 u3 v3 h3))

private lemma torusBoxModel_sep_intB0_w9 (w R : ℕ) (hw : 100 ≤ w) (hR : 3 ≤ R) [NeZero (w * R)]
    (β h : ℝ) (hβ : 0 ≤ β) :
    let N := w * R
    let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
    let M0 := torusBoxModel w w w R hw1 hw1 hw1 hR β h hβ
    let r_B : ℕ := (9 * w * R) / 20
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
      fun u =>
        (((u.1.1 : ZMod N) - (r_B : ZMod N)),
         ((u.2.1.1 : ZMod N) - (r_B : ZMod N)),
         ((u.2.2.1 : ZMod N) - (r_B : ZMod N)))
    let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
      max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
    let Int_B0 := (Finset.univ.filter (fun u => centerDist u < r_B)).image emb0
    let B0 := (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
    Disjoint Int_B0 B0 ∧
    (∀ x ∈ Int_B0, ∀ y : TorusBox w w w R, y ∉ Int_B0 ∪ B0 → M0.J x y = 0) := by
  intro N hw1 M0 r_B distNat emb0 centerDist Int_B0 B0
  have hgeo := sec4_concentric_cubes_torus_box_geometry_and_dlr_iso_proof
    w w w w R hw le_rfl le_rfl le_rfl hR β h hβ
  exact ⟨hgeo.2.2.2.2.1, hgeo.2.2.2.2.2.2.2.1⟩

/-- Theorem 2 (standalone): Exact single-cut stationary cylinder and periodic cube boundary
averages on the single reference periodic cube `M₀ = torusBoxModel w w w R` (`w ≥ 100`, `R ≥ 3`,
`β > 0`, `h : ℝ`) for ANY concrete Perron–Frobenius spectrum `IsConcreteTorusSpectrum w w R β h S lam ξ`.
Cuts the directed time edge from `r_B + 1` to `r_B + 2` (both full spatial rows strictly outside
`[-r_B, r_B]`) using `H(s) = Z · π(s₀) / P(s_{N-1}, s₀)` (`Z = tr(T^N) / λ^N`) to derive TWO
observable-independent probability distributions `lam_cyl, lam_cube : SpinConfig B₀ → ℝ` matching
the exact `N`-row stationary cylinder expectation and the exact periodic cube expectation for EVERY
observable `f` supported strictly inside `B₀` (with zero cylinder-length limit). -/
theorem torus_single_cut_cylinder_and_cube_boundary_average_proof
    (w R : ℕ) (hw : 100 ≤ w) (hR : 3 ≤ R) (β h : ℝ) (hβ : 0 < β)
    {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ)
    (ξ : let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
         letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
         SpinConfig (TorusRow w w R) → ℝ)
    (hC : let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
          letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
          IsConcreteTorusSpectrum w w R β h S lam ξ) :
    let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
    letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
    let N : ℕ := w * R
    let M0 := torusBoxModel w w w R hw1 hw1 hw1 hR β h hβ.le
    let T := torusTransferMatrix w w R β h
    let P := markovKernelOfPerron T lam ξ
    let π := stationaryLawOfPerron ξ
    let r_B : ℕ := (9 * w * R) / 20
    let k_off : ℕ := N - 2 * r_B - 2
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
      fun u =>
        (((u.1.1 : ZMod N) - (r_B : ZMod N)),
         ((u.2.1.1 : ZMod N) - (r_B : ZMod N)),
         ((u.2.2.1 : ZMod N) - (r_B : ZMod N)))
    let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
      max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
    let B0 := (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
    ∃ (lam_cyl lam_cube : SpinConfig B0 → ℝ),
      (∀ j, 0 ≤ lam_cyl j) ∧ (∑ j : SpinConfig B0, lam_cyl j) = 1 ∧
      (∀ j, 0 ≤ lam_cube j) ∧ (∑ j : SpinConfig B0, lam_cube j) = 1 ∧
      ∀ (f : SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) → ℝ),
        (∀ τ₁ τ₂, (∀ u, centerDist u < r_B → τ₁ u = τ₂ u) → f τ₁ = f τ₂) →
        (∑ s : Fin N → SpinConfig (TorusRow w w R),
          (π (s (Fin.ofNat N 0)) *
            ∏ k : Fin (N - 1), P (s (Fin.ofNat N k.1)) (s (Fin.ofNat N (k.1 + 1)))) *
          f (fun u => s (Fin.ofNat N (k_off + u.2.2.1))
            (((u.1.1 : ZMod N) - (r_B : ZMod N)),
             ((u.2.1.1 : ZMod N) - (r_B : ZMod N))))) =
          (∑ j : SpinConfig B0, lam_cyl j * M0.condExpect B0 j (fun σ => f (fun u => σ (emb0 u)))) ∧
        M0.expect (fun σ => f (fun u => σ (emb0 u))) =
          (∑ j : SpinConfig B0, lam_cube j * M0.condExpect B0 j (fun σ => f (fun u => σ (emb0 u)))) := by
  let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
  have : NeZero (w * R) := neZero_mul_of_ge hw1 hR
  dsimp only
  let N : ℕ := w * R
  let M0 := torusBoxModel w w w R hw1 hw1 hw1 hR β h hβ.le
  let T := torusTransferMatrix w w R β h
  let P := markovKernelOfPerron T lam ξ
  let π := stationaryLawOfPerron ξ
  let r_B : ℕ := (9 * w * R) / 20
  let k_off : ℕ := N - 2 * r_B - 2
  let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
  let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
    fun u =>
      (((u.1.1 : ZMod N) - (r_B : ZMod N)),
       ((u.2.1.1 : ZMod N) - (r_B : ZMod N)),
       ((u.2.2.1 : ZMod N) - (r_B : ZMod N)))
  let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
    max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
  let Int_B0 := (Finset.univ.filter (fun u => centerDist u < r_B)).image emb0
  let B0 := (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
  have hN_ge : 300 ≤ N := Nat.mul_le_mul hw hR
  have hrB_eq : r_B = (9 * N) / 20 := by dsimp only [r_B, N]; congr 1; ring
  have h2rB : 2 * r_B + 2 < N := by omega
  have hNpos : 0 < N := by omega
  -- Extract Perron properties from `#89`
  have h89 := (torus_transfer_concrete_reflection_positivity_and_semigroup_proof
    w w R hw1 hw1 hR β h hβ).2 S lam ξ hC
  have hπ_pos : ∀ s, 0 < π s := h89.1.1
  have hπ_sum : (∑ s, π s) = 1 := h89.1.2.1
  have hP_stoch : ∀ s, (∑ s', P s s') = 1 := fun s => by
    have h1 := h89.1.2.2.2.1 1 s
    simpa only [pow_one] using h1
  have hT_pos : ∀ s s', 0 < T s s' := fun _ _ => Real.exp_pos _
  have hP_pos : ∀ s s', 0 < P s s' := fun s s' =>
    div_pos (mul_pos (hC.ξ_pos s') (hT_pos s s')) (mul_pos hC.lam_pos (hC.ξ_pos s))
  -- Separation and disjointness for `Int_B0` and `B0`
  obtain ⟨hIB_disj, hsep⟩ := torusBoxModel_sep_intB0_w9 w R hw hR β h hβ.le
  -- Define `U_cut`: the two full spatial rows at times `r_B + 2` (`k = 0`) and `r_B + 1` (`k = N - 1`)
  let t_start : ZMod N := ((r_B + 2 : ℕ) : ZMod N)
  let t_end : ZMod N := ((r_B + 1 : ℕ) : ZMod N)
  let U_cut : Finset (TorusBox w w w R) :=
    Finset.univ.filter (fun x : TorusBox w w w R => x.2.2 = t_start ∨ x.2.2 = t_end)
  -- Show `U_cut` is disjoint from every `emb0 u` (so disjoint from `Int_B0` and `B0`)
  have hemb_time : ∀ u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1),
      (emb0 u).2.2 = t_start + ((k_off + u.2.2.1 : ℕ) : ZMod N) := by
    intro u
    have harith : r_B + 2 + (k_off + u.2.2.1) + r_B = N + u.2.2.1 := by omega
    have hz : ((r_B + 2 + (k_off + u.2.2.1) + r_B : ℕ) : ZMod N) =
        ((N + u.2.2.1 : ℕ) : ZMod N) := congrArg Nat.cast harith
    push_cast at hz
    rw [ZMod.natCast_self, zero_add] at hz
    dsimp only [emb0, t_start]
    push_cast
    linear_combination -hz
  have hemb_notin_U : ∀ u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1),
      emb0 u ∉ U_cut := by
    intro u hu
    have hmem := (Finset.mem_filter.mp hu).2
    rw [hemb_time u] at hmem
    have hk_lo : 1 ≤ k_off + u.2.2.1 := by omega
    have hk_hi : k_off + u.2.2.1 ≤ N - 2 := by have := u.2.2.2; omega
    rcases hmem with hst | hen
    · have h0 : ((k_off + u.2.2.1 : ℕ) : ZMod N) = 0 := by linear_combination hst
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · have ht_end_eq : t_end = t_start + ((N - 1 : ℕ) : ZMod N) := by
        have ha : r_B + 2 + (N - 1) = N + (r_B + 1) := by omega
        have hz := congrArg (Nat.cast (R := ZMod N)) ha
        push_cast at hz
        rw [ZMod.natCast_self, zero_add] at hz
        dsimp only [t_end, t_start]
        push_cast at hz ⊢
        linear_combination -hz
      rw [ht_end_eq] at hen
      have h0 : ((k_off + u.2.2.1 : ℕ) : ZMod N) = ((N - 1 : ℕ) : ZMod N) := by
        linear_combination hen
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      omega
  have hIU_disj : Disjoint Int_B0 U_cut := by
    rw [Finset.disjoint_left]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact hemb_notin_U u
  have hBU_disj : Disjoint B0 U_cut := by
    rw [Finset.disjoint_left]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact hemb_notin_U u
  -- Bijection `rowPath : SpinConfig (TorusBox w w w R) ≃ (Fin N → SpinConfig (TorusRow w w R))`
  let rowPath : SpinConfig (TorusBox w w w R) ≃ (Fin N → SpinConfig (TorusRow w w R)) :=
    { toFun := fun σ k i => σ (i.1, i.2, t_start + (k.1 : ZMod N))
      invFun := fun s x => s ⟨(x.2.2 - t_start).val, ZMod.val_lt _⟩ (x.1, x.2.1)
      left_inv := fun σ => by
        funext ⟨a, b, c⟩
        change σ (a, b, t_start + ((c - t_start).val : ZMod N)) = σ (a, b, c)
        rw [ZMod.natCast_zmod_val, add_sub_cancel]
      right_inv := fun s => by
        funext k ⟨a, b⟩
        change s ⟨(t_start + (k.1 : ZMod N) - t_start).val, _⟩ (a, b) = s k (a, b)
        congr 1
        apply Fin.ext
        simp only [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt k.2] }
  -- Single-cut weight `H_cut σ = Z_norm * π (s_0) / P (s_{N-1}, s_0)`
  let Z_norm : ℝ := M0.partFn / lam ^ N
  have hZ_norm_pos : 0 < Z_norm := div_pos (partFn_pos_w9 M0) (pow_pos hC.lam_pos N)
  let H_cut : SpinConfig (TorusBox w w w R) → ℝ := fun σ =>
    Z_norm * π (rowPath σ (Fin.ofNat N 0)) /
      P (rowPath σ (Fin.ofNat N (N - 1))) (rowPath σ (Fin.ofNat N 0))
  have hH_nn : ∀ σ, 0 ≤ H_cut σ := fun σ =>
    le_of_lt (div_pos (mul_pos hZ_norm_pos (hπ_pos _)) (hP_pos _ _))
  -- Exact identity `M0.prob σ * H_cut σ = π (s_0) * ∏_{k=0}^{N-2} P (s_k, s_{k+1})`
  have hprob_mul_H : ∀ σ : SpinConfig (TorusBox w w w R),
      M0.prob σ * H_cut σ =
        π (rowPath σ (Fin.ofNat N 0)) *
          ∏ k : Fin (N - 1),
            P (rowPath σ (Fin.ofNat N k.1)) (rowPath σ (Fin.ofNat N (k.1 + 1))) := by
    intro σ
    have hwt : M0.weight σ =
        (∏ k : Fin (N - 1),
          T (rowPath σ (Fin.ofNat N k.1)) (rowPath σ (Fin.ofNat N (k.1 + 1)))) *
        T (rowPath σ (Fin.ofNat N (N - 1))) (rowPath σ (Fin.ofNat N 0)) := by
      rw [torusBoxModel_weight_eq_cyclic_prod_w9 w R hw1 hR β h hβ.le t_start σ]
      have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel hNpos).symm
      let eqF : Fin ((N - 1) + 1) ≃ Fin N := finCongr hN1.symm
      rw [← Fintype.prod_equiv eqF
        (fun k => T (fun i => σ (i.1, i.2, t_start + (k.1 : ZMod N)))
                    (fun i => σ (i.1, i.2, t_start + ((k.1 : ZMod N) + 1))))
        (fun k => T (fun i => σ (i.1, i.2, t_start + (k.1 : ZMod N)))
                    (fun i => σ (i.1, i.2, t_start + ((k.1 : ZMod N) + 1))))
        (fun k => by simp [eqF])]
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        have h1 : (Fin.ofNat N k.1).1 = k.1 := by
          simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (Fin.ofNat N (k.1 + 1)).1 = k.1 + 1 := by
          simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        simp only [rowPath, Equiv.coe_fn_mk, Fin.val_castSucc, h1, h2]
        congr 1
        funext i
        push_cast
        rfl
      · have h1 : (Fin.ofNat N (N - 1)).1 = N - 1 := by
          simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (Fin.ofNat N 0).1 = 0 := by simp
        have hwrap : (((N - 1 : ℕ) : ZMod N) + 1) = (0 : ZMod N) := by
          norm_cast; rw [Nat.sub_add_cancel hNpos, ZMod.natCast_self]
        simp only [rowPath, Equiv.coe_fn_mk, Fin.val_last, h1, h2, Nat.cast_zero, hwrap]
    have hcyc := cyclic_prod_markovKernel_eq_div_pow_w9 T lam ξ hC.lam_pos hC.ξ_pos N (rowPath σ)
    have hprob_eq : M0.prob σ =
        ((∏ k : Fin (N - 1),
            P (rowPath σ (Fin.ofNat N k.1)) (rowPath σ (Fin.ofNat N (k.1 + 1)))) *
          P (rowPath σ (Fin.ofNat N (N - 1))) (rowPath σ (Fin.ofNat N 0))) / Z_norm := by
      unfold FiniteIsingModel.prob
      rw [hwt]
      dsimp only [Z_norm]
      have hlamN : lam ^ N ≠ 0 := ne_of_gt (pow_pos hC.lam_pos N)
      have hpart_ne : M0.partFn ≠ 0 := ne_of_gt (partFn_pos_w9 M0)
      rw [hcyc]
      field_simp [hlamN, hpart_ne]
    rw [hprob_eq]
    dsimp only [H_cut]
    have hZn_ne : Z_norm ≠ 0 := ne_of_gt hZ_norm_pos
    have hP_ne : P (rowPath σ (Fin.ofNat N (N - 1))) (rowPath σ (Fin.ofNat N 0)) ≠ 0 :=
      ne_of_gt (hP_pos _ _)
    field_simp [hZn_ne, hP_ne]
  -- `H_cut` depends ONLY on `U_cut`
  have hH_loc : ∀ σ₁ σ₂ : SpinConfig (TorusBox w w w R),
      (∀ v ∈ U_cut, σ₁ v = σ₂ v) → H_cut σ₁ = H_cut σ₂ := by
    intro σ₁ σ₂ hEq
    have hr0 : rowPath σ₁ (Fin.ofNat N 0) = rowPath σ₂ (Fin.ofNat N 0) := by
      funext i
      have h0v : (Fin.ofNat N 0).1 = 0 := by simp
      simp only [rowPath, Equiv.coe_fn_mk, h0v, Nat.cast_zero, add_zero]
      exact hEq (i.1, i.2, t_start) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
    have hrL : rowPath σ₁ (Fin.ofNat N (N - 1)) = rowPath σ₂ (Fin.ofNat N (N - 1)) := by
      funext i
      have hLv : (Fin.ofNat N (N - 1)).1 = N - 1 := by
        simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have ht_end_eq : t_start + ((N - 1 : ℕ) : ZMod N) = t_end := by
        have ha : r_B + 2 + (N - 1) = N + (r_B + 1) := by omega
        have hz := congrArg (Nat.cast (R := ZMod N)) ha
        push_cast at hz
        rw [ZMod.natCast_self, zero_add] at hz
        dsimp only [t_end, t_start]
        push_cast at hz ⊢
        linear_combination hz
      simp only [rowPath, Equiv.coe_fn_mk, hLv, ht_end_eq]
      exact hEq (i.1, i.2, t_end) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩)
    dsimp only [H_cut]
    rw [hr0, hrL]
  -- `M0.expect H_cut = 1`
  have hH_norm : M0.expect H_cut = 1 := by
    unfold FiniteIsingModel.expect
    simp_rw [hprob_mul_H]
    rw [Fintype.sum_equiv rowPath _
      (fun s : Fin N → SpinConfig (TorusRow w w R) =>
        π (s (Fin.ofNat N 0)) *
          ∏ k : Fin (N - 1), P (s (Fin.ofNat N k.1)) (s (Fin.ofNat N (k.1 + 1))))
      (fun _ => rfl)]
    exact markov_chain_total_mass_w9 P π hP_stoch hπ_sum N
  -- Apply Theorem 1 with `H = H_cut` (for `lam_cyl`) and `H = 1` (for `lam_cube`)
  have h1_norm : M0.expect (fun _ => (1 : ℝ)) = 1 := by
    unfold FiniteIsingModel.expect FiniteIsingModel.prob
    simp only [mul_one, ← Finset.sum_div]
    exact div_self (ne_of_gt (partFn_pos_w9 M0))
  obtain ⟨hcyl_nn, hcyl_sum, hcyl_eq⟩ :=
    finite_ising_weighted_dlr_boundary_average_proof M0 Int_B0 B0 U_cut
      hIB_disj hIU_disj hBU_disj hsep H_cut hH_loc hH_nn hH_norm
  obtain ⟨hcube_nn, hcube_sum, hcube_eq⟩ :=
    finite_ising_weighted_dlr_boundary_average_proof M0 Int_B0 B0 U_cut
      hIB_disj hIU_disj hBU_disj hsep (fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one) h1_norm
  refine ⟨_, _, hcyl_nn, hcyl_sum, hcube_nn, hcube_sum, ?_⟩
  intro f hf_loc
  have hf_Int : ∀ σ₁ σ₂ : SpinConfig (TorusBox w w w R),
      (∀ v ∈ Int_B0, σ₁ v = σ₂ v) →
      f (fun u => σ₁ (emb0 u)) = f (fun u => σ₂ (emb0 u)) := by
    intro σ₁ σ₂ hEq
    refine hf_loc _ _ fun u hu => ?_
    exact hEq (emb0 u) (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
  -- Check that `rowPath` maps `emb0 u` to the exact `Fin.ofNat N (k_off + u.2.2.1)` entry
  have hpath_emb : ∀ (σ : SpinConfig (TorusBox w w w R))
      (u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)),
      rowPath σ (Fin.ofNat N (k_off + u.2.2.1))
        (((u.1.1 : ZMod N) - (r_B : ZMod N)), ((u.2.1.1 : ZMod N) - (r_B : ZMod N))) =
      σ (emb0 u) := by
    intro σ u
    have hk_lt : k_off + u.2.2.1 < N := by have := u.2.2.2; omega
    have hv : (Fin.ofNat N (k_off + u.2.2.1)).1 = k_off + u.2.2.1 := by
      simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt hk_lt
    simp only [rowPath, Equiv.coe_fn_mk, hv, ← hemb_time u]
    rfl
  constructor
  · have hcyl_f := hcyl_eq (fun σ => f (fun u => σ (emb0 u))) hf_Int
    rw [← hcyl_f]
    unfold FiniteIsingModel.expect
    have hrew : (∑ σ : SpinConfig (TorusBox w w w R),
        M0.prob σ * (H_cut σ * f (fun u => σ (emb0 u)))) =
        ∑ σ : SpinConfig (TorusBox w w w R),
          (π (rowPath σ (Fin.ofNat N 0)) *
            ∏ k : Fin (N - 1),
              P (rowPath σ (Fin.ofNat N k.1)) (rowPath σ (Fin.ofNat N (k.1 + 1)))) *
          f (fun u => rowPath σ (Fin.ofNat N (k_off + u.2.2.1))
            (((u.1.1 : ZMod N) - (r_B : ZMod N)), ((u.2.1.1 : ZMod N) - (r_B : ZMod N)))) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← mul_assoc, hprob_mul_H σ]
      congr 2
      funext u
      exact (hpath_emb σ u).symm
    rw [hrew]
    symm
    exact Fintype.sum_equiv rowPath _ _ fun _ => rfl
  · have hcube_f := hcube_eq (fun σ => f (fun u => σ (emb0 u))) hf_Int
    simpa only [one_mul] using hcube_f

/-! ### Part 3: Stationary Cylinder Reflected-Window Trimming (`E_cyl h`, `h = 0` and `h ≥ 1`) -/

/-- Right-tail trimming for any stationary/stochastic finite Markov chain. -/
private lemma markov_chain_trim_right_w9 {α : Type*} [Fintype α]
    (P : Matrix α α ℝ) (π : α → ℝ) (hP_stoch : ∀ s, (∑ s', P s s') = 1)
    (M : ℕ) [NeZero M] (d : ℕ) (Φ : (Fin M → α) → ℝ) :
    letI : NeZero (M + d) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos M) (Nat.le_add_right M d))⟩
    (∑ s : Fin (M + d) → α,
      (π (s (Fin.ofNat (M + d) 0)) *
        ∏ k : Fin (M + d - 1), P (s (Fin.ofNat (M + d) k.1)) (s (Fin.ofNat (M + d) (k.1 + 1)))) *
      Φ (fun j => s (Fin.ofNat (M + d) j.1))) =
    ∑ s : Fin M → α,
      (π (s (Fin.ofNat M 0)) *
        ∏ k : Fin (M - 1), P (s (Fin.ofNat M k.1)) (s (Fin.ofNat M (k.1 + 1)))) * Φ s := by
  have hMpos : 0 < M := NeZero.pos M
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 2
    funext j
    congr 1
    apply Fin.ext
    simp only [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt j.2
  | succ d ih =>
    have hMd : NeZero (M + d) := ⟨by omega⟩
    have hMd1 : NeZero (M + (d + 1)) := ⟨by omega⟩
    let eqv : (Fin (M + (d + 1)) → α) ≃ (Fin (M + d) → α) × α :=
      { toFun := fun s => (fun i => s i.castSucc, s (Fin.last (M + d)))
        invFun := fun p i => if hi : i.1 < M + d then p.1 ⟨i.1, hi⟩ else p.2
        left_inv := fun s => by
          funext i
          by_cases hi : i.1 < M + d
          · simp only [hi, ↓reduceDIte]; rfl
          · have hlast : i = Fin.last (M + d) := by
              apply Fin.ext; simp only [Fin.val_last]; have := i.2; omega
            simp only [hi, ↓reduceDIte]
            rw [hlast]
        right_inv := fun ⟨p, a⟩ => by
          ext i
          · simp [i.2]
          · simp }
    rw [Fintype.sum_equiv eqv _
      (fun p : (Fin (M + d) → α) × α =>
        ((π (p.1 (Fin.ofNat (M + d) 0)) *
          ∏ k : Fin (M + d - 1), P (p.1 (Fin.ofNat (M + d) k.1)) (p.1 (Fin.ofNat (M + d) (k.1 + 1)))) *
          Φ (fun j => p.1 (Fin.ofNat (M + d) j.1))) *
        P (p.1 (Fin.ofNat (M + d) (M + d - 1))) p.2)
      (fun s => by
        have h0 : Fin.ofNat (M + (d + 1)) 0 = (Fin.ofNat (M + d) 0).castSucc := Fin.ext (by simp)
        have hΦ : (fun j : Fin M => s (Fin.ofNat (M + (d + 1)) j.1)) =
            fun j : Fin M => (eqv s).1 (Fin.ofNat (M + d) j.1) := by
          funext j
          simp only [eqv, Equiv.coe_fn_mk]
          congr 1
          apply Fin.ext
          simp only [Fin.val_castSucc, Fin.val_ofNat]
          rw [Nat.mod_eq_of_lt (by have := j.2; omega), Nat.mod_eq_of_lt (by have := j.2; omega)]
        have hsub : M + (d + 1) - 1 = (M + d - 1) + 1 := by omega
        let eqP : Fin ((M + d - 1) + 1) ≃ Fin (M + (d + 1) - 1) := finCongr hsub.symm
        have hprod :
            (∏ k : Fin (M + (d + 1) - 1),
              P (s (Fin.ofNat (M + (d + 1)) k.1)) (s (Fin.ofNat (M + (d + 1)) (k.1 + 1)))) =
            (∏ k : Fin (M + d - 1),
              P ((eqv s).1 (Fin.ofNat (M + d) k.1)) ((eqv s).1 (Fin.ofNat (M + d) (k.1 + 1)))) *
            P ((eqv s).1 (Fin.ofNat (M + d) (M + d - 1))) (eqv s).2 := by
          rw [← Fintype.prod_equiv eqP
            (fun k => P (s (Fin.ofNat (M + (d + 1)) k.1)) (s (Fin.ofNat (M + (d + 1)) (k.1 + 1))))
            (fun k => P (s (Fin.ofNat (M + (d + 1)) k.1)) (s (Fin.ofNat (M + (d + 1)) (k.1 + 1))))
            (fun k => by simp [eqP])]
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun k _ => ?_
            simp only [eqv, Equiv.coe_fn_mk, Fin.val_castSucc]
            have ha : Fin.ofNat (M + (d + 1)) k.1 = (Fin.ofNat (M + d) k.1).castSucc := by
              apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_ofNat]
              rw [Nat.mod_eq_of_lt (by have := k.2; omega), Nat.mod_eq_of_lt (by have := k.2; omega)]
            have hb : Fin.ofNat (M + (d + 1)) (k.1 + 1) = (Fin.ofNat (M + d) (k.1 + 1)).castSucc := by
              apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_ofNat]
              rw [Nat.mod_eq_of_lt (by have := k.2; omega), Nat.mod_eq_of_lt (by have := k.2; omega)]
            rw [ha, hb]
          · simp only [eqv, Equiv.coe_fn_mk]
            have hc : Fin.ofNat (M + (d + 1)) (Fin.last (M + d - 1)).1 =
                (Fin.ofNat (M + d) (M + d - 1)).castSucc := by
              apply Fin.ext; simp only [Fin.val_castSucc, Fin.val_last, Fin.val_ofNat]
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hd : Fin.ofNat (M + (d + 1)) ((Fin.last (M + d - 1)).1 + 1) = Fin.last (M + d) := by
              apply Fin.ext; simp only [Fin.val_last, Fin.val_ofNat]
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [hc, hd]
        rw [h0, hΦ, hprod]
        simp only [eqv, Equiv.coe_fn_mk]
        ring)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ p : Fin (M + d) → α,
        (∑ a : α,
          ((π (p (Fin.ofNat (M + d) 0)) *
            ∏ k : Fin (M + d - 1), P (p (Fin.ofNat (M + d) k.1)) (p (Fin.ofNat (M + d) (k.1 + 1)))) *
            Φ (fun j => p (Fin.ofNat (M + d) j.1))) *
          P (p (Fin.ofNat (M + d) (M + d - 1))) a) =
        (π (p (Fin.ofNat (M + d) 0)) *
          ∏ k : Fin (M + d - 1), P (p (Fin.ofNat (M + d) k.1)) (p (Fin.ofNat (M + d) (k.1 + 1)))) *
          Φ (fun j => p (Fin.ofNat (M + d) j.1)) := by
      intro p; rw [← Finset.mul_sum, hP_stoch, mul_one]
    simp_rw [hinner]
    exact ih

/-- Left-prefix trimming for any stationary finite Markov chain (`∑ s, π s * P s s' = π s'`). -/
private lemma markov_chain_trim_left_w9 {α : Type*} [Fintype α]
    (P : Matrix α α ℝ) (π : α → ℝ) (hπ_stat : ∀ s', (∑ s, π s * P s s') = π s')
    (M : ℕ) [NeZero M] (t0 : ℕ) (Φ : (Fin M → α) → ℝ) :
    letI : NeZero (t0 + M) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos M) (Nat.le_add_left M t0))⟩
    (∑ s : Fin (t0 + M) → α,
      (π (s (Fin.ofNat (t0 + M) 0)) *
        ∏ k : Fin (t0 + M - 1), P (s (Fin.ofNat (t0 + M) k.1)) (s (Fin.ofNat (t0 + M) (k.1 + 1)))) *
      Φ (fun j => s (Fin.ofNat (t0 + M) (t0 + j.1)))) =
    ∑ s : Fin M → α,
      (π (s (Fin.ofNat M 0)) *
        ∏ k : Fin (M - 1), P (s (Fin.ofNat M k.1)) (s (Fin.ofNat M (k.1 + 1)))) * Φ s := by
  have hMpos : 0 < M := NeZero.pos M
  induction t0 with
  | zero =>
    have h0M : 0 + M = M := Nat.zero_add M
    let eq0 : (Fin (0 + M) → α) ≃ (Fin M → α) :=
      Equiv.arrowCongr (finCongr h0M) (Equiv.refl _)
    refine Fintype.sum_equiv eq0 _ _ fun s => ?_
    have heq0 : ∀ (x : ℕ) (hx : x < M), eq0 s (Fin.ofNat M x) = s (Fin.ofNat (0 + M) x) := by
      intro x hx
      change s ((finCongr h0M).symm (Fin.ofNat M x)) = s (Fin.ofNat (0 + M) x)
      congr 1; apply Fin.ext
      simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]
    have h0 : eq0 s (Fin.ofNat M 0) = s (Fin.ofNat (0 + M) 0) := heq0 0 hMpos
    have hprod :
        (∏ k : Fin (0 + M - 1), P (s (Fin.ofNat (0 + M) k.1)) (s (Fin.ofNat (0 + M) (k.1 + 1)))) =
        ∏ k : Fin (M - 1), P (eq0 s (Fin.ofNat M k.1)) (eq0 s (Fin.ofNat M (k.1 + 1))) := by
      refine Fintype.prod_equiv (finCongr (by omega : 0 + M - 1 = M - 1)) _ _ fun k => ?_
      rw [← heq0 k.1 (by have := k.2; omega), ← heq0 (k.1 + 1) (by have := k.2; omega)]
      rfl
    have hΦ : (fun j : Fin M => s (Fin.ofNat (0 + M) (0 + j.1))) = eq0 s := by
      funext j
      have hj0 : 0 + j.1 = j.1 := Nat.zero_add j.1
      rw [hj0, ← heq0 j.1 j.2]
      exact congrArg (eq0 s) (Fin.ext (by simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt j.2))
    rw [h0, hprod, hΦ]
  | succ t0 ih =>
    have htM : NeZero (t0 + M) := ⟨by omega⟩
    have htM1 : NeZero (t0 + 1 + M) := ⟨by omega⟩
    let eqv : (Fin (t0 + 1 + M) → α) ≃ α × (Fin (t0 + M) → α) :=
      { toFun := fun s =>
          (s ⟨0, by omega⟩, fun i => s ⟨i.1 + 1, by omega⟩)
        invFun := fun p i =>
          if hi : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by have := i.2; omega⟩
        left_inv := fun s => by
          funext i
          by_cases hi : i.1 = 0
          · simp only [hi, ↓reduceDIte]
            congr 1; exact Fin.ext hi.symm
          · simp only [hi, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨a, p⟩ => by
          ext
          · simp
          · rename_i i
            have hne : i.1 + 1 ≠ 0 := Nat.succ_ne_zero _
            simp only [hne, ↓reduceDIte]
            congr 1 }
    rw [Fintype.sum_equiv eqv _
      (fun p : α × (Fin (t0 + M) → α) =>
        (π p.1 * P p.1 (p.2 (Fin.ofNat (t0 + M) 0))) *
        ((∏ k : Fin (t0 + M - 1), P (p.2 (Fin.ofNat (t0 + M) k.1)) (p.2 (Fin.ofNat (t0 + M) (k.1 + 1)))) *
          Φ (fun j => p.2 (Fin.ofNat (t0 + M) (t0 + j.1)))))
      (fun s => by
        have h0 : Fin.ofNat (t0 + 1 + M) 0 = ⟨0, by omega⟩ := Fin.ext (by simp)
        have hΦ : (fun j : Fin M => s (Fin.ofNat (t0 + 1 + M) (t0 + 1 + j.1))) =
            fun j : Fin M => (eqv s).2 (Fin.ofNat (t0 + M) (t0 + j.1)) := by
          funext j
          simp only [eqv, Equiv.coe_fn_mk]
          congr 1
          apply Fin.ext
          simp only [Fin.val_ofNat]
          rw [Nat.mod_eq_of_lt (by have := j.2; omega), Nat.mod_eq_of_lt (by have := j.2; omega)]; omega
        have hsub : t0 + 1 + M - 1 = (t0 + M - 1) + 1 := by omega
        let eqP : Fin ((t0 + M - 1) + 1) ≃ Fin (t0 + 1 + M - 1) := finCongr hsub.symm
        have hprod :
            (∏ k : Fin (t0 + 1 + M - 1),
              P (s (Fin.ofNat (t0 + 1 + M) k.1)) (s (Fin.ofNat (t0 + 1 + M) (k.1 + 1)))) =
            P (eqv s).1 ((eqv s).2 (Fin.ofNat (t0 + M) 0)) *
            (∏ k : Fin (t0 + M - 1),
              P ((eqv s).2 (Fin.ofNat (t0 + M) k.1)) ((eqv s).2 (Fin.ofNat (t0 + M) (k.1 + 1)))) := by
          rw [← Fintype.prod_equiv eqP
            (fun k => P (s (Fin.ofNat (t0 + 1 + M) k.1)) (s (Fin.ofNat (t0 + 1 + M) (k.1 + 1))))
            (fun k => P (s (Fin.ofNat (t0 + 1 + M) k.1)) (s (Fin.ofNat (t0 + 1 + M) (k.1 + 1))))
            (fun k => by simp [eqP])]
          rw [Fin.prod_univ_succ]
          congr 1
          · simp only [eqv, Equiv.coe_fn_mk]
            have ha : Fin.ofNat (t0 + 1 + M) (0 : Fin ((t0 + M - 1) + 1)).1 = ⟨0, by omega⟩ :=
              Fin.ext (by simp)
            have hb : Fin.ofNat (t0 + 1 + M) ((0 : Fin ((t0 + M - 1) + 1)).1 + 1) =
                ⟨(Fin.ofNat (t0 + M) 0).1 + 1, by omega⟩ := by
              apply Fin.ext; simp only [Fin.val_zero, zero_add, Fin.val_ofNat]
              rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod]
            rw [ha, hb]
          · refine Finset.prod_congr rfl fun k _ => ?_
            simp only [eqv, Equiv.coe_fn_mk]
            have ha : Fin.ofNat (t0 + 1 + M) k.succ.1 =
                ⟨(Fin.ofNat (t0 + M) k.1).1 + 1, by omega⟩ := by
              apply Fin.ext; simp only [Fin.val_succ, Fin.val_ofNat]
              rw [Nat.mod_eq_of_lt (by have := k.2; omega), Nat.mod_eq_of_lt (by have := k.2; omega)]
            have hb : Fin.ofNat (t0 + 1 + M) (k.succ.1 + 1) =
                ⟨(Fin.ofNat (t0 + M) (k.1 + 1)).1 + 1, by omega⟩ := by
              apply Fin.ext; simp only [Fin.val_succ, Fin.val_ofNat]
              rw [Nat.mod_eq_of_lt (by have := k.2; omega), Nat.mod_eq_of_lt (by have := k.2; omega)]
            rw [ha, hb]
        rw [h0, hΦ, hprod]
        simp only [eqv, Equiv.coe_fn_mk]
        ring)]
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ p : Fin (t0 + M) → α,
        (∑ a : α,
          (π a * P a (p (Fin.ofNat (t0 + M) 0))) *
          ((∏ k : Fin (t0 + M - 1), P (p (Fin.ofNat (t0 + M) k.1)) (p (Fin.ofNat (t0 + M) (k.1 + 1)))) *
            Φ (fun j => p (Fin.ofNat (t0 + M) (t0 + j.1))))) =
        (π (p (Fin.ofNat (t0 + M) 0)) *
          ∏ k : Fin (t0 + M - 1), P (p (Fin.ofNat (t0 + M) k.1)) (p (Fin.ofNat (t0 + M) (k.1 + 1)))) *
          Φ (fun j => p (Fin.ofNat (t0 + M) (t0 + j.1))) := by
      intro p
      rw [← Finset.sum_mul, hπ_stat, mul_assoc]
    simp_rw [hinner]
    exact ih

/-- Matrix power entry expressed as a path sum of `h` transitions (`h ≥ 1`):
`(P ^ (m + 1)) u v = ∑ mid : Fin m → α, P u (mid 0) * ... * P (mid (m-1)) v`. -/
private lemma matrix_pow_succ_sum_w9 {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (m : ℕ) :
    ∀ u v : α,
      (P ^ (m + 1)) u v =
        ∑ q : Fin (m + 2) → α,
          if q 0 = u ∧ q (Fin.last (m + 1)) = v then
            ∏ k : Fin (m + 1), P (q k.castSucc) (q k.succ)
          else 0 := by
  induction m with
  | zero =>
    intro u v
    rw [pow_one]
    let eqv : (Fin 2 → α) ≃ α × α :=
      { toFun := fun q => (q 0, q 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun q => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.sum_equiv eqv _
      (fun p : α × α => if p.1 = u ∧ p.2 = v then P p.1 p.2 else 0)
      (fun q => by
        dsimp only [eqv]
        rw [Fin.prod_univ_one]
        rfl)]
    rw [Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single u]
    · simp only [true_and]
      rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hbv; simp [hbv]
      · intro h; exact absurd (Finset.mem_univ v) h
    · intro a _ hau
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [hau]
    · intro h; exact absurd (Finset.mem_univ u) h
  | succ m ih =>
    intro u v
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    let eqv : (Fin (m + 3) → α) ≃ (Fin (m + 2) → α) × α :=
      { toFun := fun q => (fun i => q i.castSucc, q (Fin.last (m + 2)))
        invFun := fun p i => if hi : i.1 < m + 2 then p.1 ⟨i.1, hi⟩ else p.2
        left_inv := fun q => by
          funext i
          by_cases hi : i.1 < m + 2
          · simp only [hi, ↓reduceDIte]; rfl
          · have hlast : i = Fin.last (m + 2) := by
              apply Fin.ext; simp only [Fin.val_last]; have := i.2; omega
            simp only [hi, ↓reduceDIte]
            rw [hlast]
        right_inv := fun ⟨p, a⟩ => by
          ext i
          · simp [i.2]
          · simp }
    symm
    rw [Fintype.sum_equiv eqv _
      (fun p : (Fin (m + 2) → α) × α =>
        if p.1 0 = u ∧ p.2 = v then
          (∏ k : Fin (m + 1), P (p.1 k.castSucc) (p.1 k.succ)) * P (p.1 (Fin.last (m + 1))) p.2
        else 0)
      (fun q => by
        simp only [eqv, Equiv.coe_fn_mk]
        rw [Fin.prod_univ_castSucc]
        rfl)]
    rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single v]
    · rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin (m + 2) → α => p (Fin.last (m + 1)))
        (t := (Finset.univ : Finset α)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hpu : p 0 = u <;> by_cases hpw : p (Fin.last (m + 1)) = w <;> simp [hpu, hpw]
    · intro a _ hav
      refine Finset.sum_eq_zero fun p _ => by simp [hav]
    · intro h; exact absurd (Finset.mem_univ v) h

/-- Exact identification of the `(2 L + h + 1)`-row stationary Markov chain with the two-window
expectation `E_cyl h` (covering BOTH `h = 0` with shared row `0` AND `h ≥ 1` with `P ^ h`). -/
private lemma markov_chain_two_window_real_w9 {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (π : α → ℝ)
    (L h : ℕ) (Ψ : (Fin (L + 1) → α) → (Fin (L + 1) → α) → ℝ) :
    let M := 2 * L + h + 1
    letI : NeZero M := ⟨Nat.succ_ne_zero _⟩
    (∑ s : Fin M → α,
      (π (s (Fin.ofNat M 0)) *
        ∏ k : Fin (M - 1), P (s (Fin.ofNat M k.1)) (s (Fin.ofNat M (k.1 + 1)))) *
      Ψ (fun m => s (Fin.ofNat M m.1)) (fun m => s (Fin.ofNat M (L + h + m.1)))) =
    ∑ pathL : Fin (L + 1) → α, ∑ pathR : Fin (L + 1) → α,
      (π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
        (P ^ h) (pathL (Fin.last L)) (pathR 0) *
        (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ))) *
      Ψ pathL pathR := by
  intro M
  have hM_val : ∀ x : ℕ, x < M → (Fin.ofNat M x).1 = x := fun x hx => by
    simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt hx
  cases h with
  | zero =>
    simp only [Nat.add_zero, pow_zero]
    -- At `h = 0`, `(1 : Matrix α α ℝ) u v = if u = v then 1 else 0`
    have hsplit : ∀ pathL : Fin (L + 1) → α,
        (∑ pathR : Fin (L + 1) → α,
          (π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
            (1 : Matrix α α ℝ) (pathL (Fin.last L)) (pathR 0) *
            (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ))) *
          Ψ pathL pathR) =
        ∑ tail : Fin L → α,
          let pathR : Fin (L + 1) → α := fun m =>
            if hm : m.1 = 0 then pathL (Fin.last L) else tail ⟨m.1 - 1, by omega⟩
          (π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
            (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ))) *
          Ψ pathL pathR := by
      intro pathL
      let eqR : (Fin (L + 1) → α) ≃ α × (Fin L → α) :=
        { toFun := fun r => (r 0, fun i => r i.succ)
          invFun := fun p m => if hm : m.1 = 0 then p.1 else p.2 ⟨m.1 - 1, by omega⟩
          left_inv := fun r => by
            funext m
            by_cases hm : m.1 = 0
            · simp only [hm, ↓reduceDIte]; congr 1; exact Fin.ext hm.symm
            · simp only [hm, ↓reduceDIte]; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
          right_inv := fun ⟨a, t⟩ => by
            ext
            · simp
            · rename_i i
              have hne : i.succ.1 ≠ 0 := Nat.succ_ne_zero _
              simp only [hne, ↓reduceDIte]
              congr 1 }
      rw [Fintype.sum_equiv eqR _
        (fun p : α × (Fin L → α) =>
          (π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
            (1 : Matrix α α ℝ) (pathL (Fin.last L)) p.1 *
            (∏ m : Fin L, P (eqR.symm p m.castSucc) (eqR.symm p m.succ))) *
          Ψ pathL (eqR.symm p))
        (fun r => by rw [Equiv.symm_apply_apply]; rfl)]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (pathL (Fin.last L))]
      · refine Finset.sum_congr rfl fun tail _ => ?_
        simp only [Matrix.one_apply_eq, mul_one]
        rfl
      · intro a _ ha
        refine Finset.sum_eq_zero fun tail _ => ?_
        have hne : pathL (Fin.last L) ≠ a := ha.symm
        simp [Matrix.one_apply_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsplit]
    rw [← Fintype.sum_prod_type']
    let eqS : (Fin (2 * L + 1) → α) ≃ (Fin (L + 1) → α) × (Fin L → α) :=
      { toFun := fun s =>
          (fun m => s ⟨m.1, by omega⟩, fun i => s ⟨L + 1 + i.1, by omega⟩)
        invFun := fun p j =>
          if hj : j.1 ≤ L then p.1 ⟨j.1, by omega⟩ else p.2 ⟨j.1 - (L + 1), by omega⟩
        left_inv := fun s => by
          funext j
          by_cases hj : j.1 ≤ L
          · simp only [hj, ↓reduceDIte]
          · simp only [hj, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨pL, tail⟩ => by
          ext m
          · have hm : m.1 ≤ L := by omega
            simp only [hm, ↓reduceDIte]
          · have hm : ¬ (L + 1 + m.1 ≤ L) := by omega
            simp only [hm, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
    refine Fintype.sum_equiv eqS _ _ fun s => ?_
    dsimp only [eqS]
    have hL_eq : (fun m : Fin (L + 1) => s (Fin.ofNat M m.1)) = fun m => s ⟨m.1, by omega⟩ := by
      funext m; congr 1; exact Fin.ext (hM_val m.1 (by omega))
    have hR_eq : (fun m : Fin (L + 1) => s (Fin.ofNat M (L + m.1))) =
        fun m => if hm : m.1 = 0 then s ⟨(Fin.last L).1, by omega⟩
                 else s ⟨L + 1 + (m.1 - 1), by have := m.2; omega⟩ := by
      funext m
      by_cases hm : m.1 = 0
      · simp only [hm, ↓reduceDIte, Fin.val_last]
        exact congrArg s (Fin.ext (by rw [hM_val (L + 0) (by omega)]; exact Nat.add_zero L))
      · simp only [hm, ↓reduceDIte]
        exact congrArg s (Fin.ext (by rw [hM_val (L + m.1) (by have := m.2; omega)]; show L + m.1 = L + 1 + (m.1 - 1); omega))
    have h0_eq : s (Fin.ofNat M 0) = s ⟨(0 : Fin (L + 1)).1, by omega⟩ :=
      congrArg s (Fin.ext (hM_val 0 (by omega)))
    have hprod_split :
        (∏ k : Fin (M - 1), P (s (Fin.ofNat M k.1)) (s (Fin.ofNat M (k.1 + 1)))) =
        (∏ m : Fin L, P (s ⟨m.castSucc.1, by omega⟩) (s ⟨m.succ.1, by omega⟩)) *
        (∏ m : Fin L, P (s (Fin.ofNat M (L + m.castSucc.1))) (s (Fin.ofNat M (L + m.succ.1)))) := by
      let eqP : (Fin L ⊕ Fin L) ≃ Fin (M - 1) :=
        { toFun := fun x => match x with
            | Sum.inl m => ⟨m.1, by omega⟩
            | Sum.inr m => ⟨L + m.1, by omega⟩
          invFun := fun k =>
            if hk : k.1 < L then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - L, by omega⟩
          left_inv := fun x => by
            cases x with
            | inl m => simp [m.2]
            | inr m =>
              have hlt : ¬ (L + m.1 < L) := by omega
              simp only [hlt, ↓reduceDIte]; congr 1; apply Fin.ext; simp only [Nat.add_sub_cancel_left]
          right_inv := fun k => by
            by_cases hk : k.1 < L
            · simp [hk]
            · simp only [hk, ↓reduceDIte]; apply Fin.ext; show L + (k.1 - L) = k.1; omega }
      rw [← Fintype.prod_equiv eqP
        (fun x => P (s (Fin.ofNat M (eqP x).1)) (s (Fin.ofNat M ((eqP x).1 + 1))))
        (fun k => P (s (Fin.ofNat M k.1)) (s (Fin.ofNat M (k.1 + 1))))
        (fun _ => rfl)]
      rw [Fintype.prod_sum_type]
      congr 1
      refine Finset.prod_congr rfl fun m _ => ?_
      simp only [eqP, Equiv.coe_fn_mk]
      have ha : Fin.ofNat M m.1 = ⟨m.castSucc.1, by omega⟩ :=
        Fin.ext (hM_val m.1 (by omega))
      have hb : Fin.ofNat M (m.1 + 1) = ⟨m.succ.1, by omega⟩ :=
        Fin.ext (hM_val (m.1 + 1) (by omega))
      rw [ha, hb]
    have hprodR :
        (∏ m : Fin L, P (s (Fin.ofNat M (L + m.castSucc.1))) (s (Fin.ofNat M (L + m.succ.1)))) =
        ∏ m : Fin L,
          P (if hm : m.castSucc.1 = 0 then s ⟨(Fin.last L).1, by omega⟩
             else s ⟨L + 1 + (m.castSucc.1 - 1), by have := m.castSucc.2; omega⟩)
            (if hm : m.succ.1 = 0 then s ⟨(Fin.last L).1, by omega⟩
             else s ⟨L + 1 + (m.succ.1 - 1), by have := m.succ.2; omega⟩) := by
      refine Finset.prod_congr rfl fun m _ => by
        rw [congrFun hR_eq m.castSucc, congrFun hR_eq m.succ]
    simp only [Equiv.coe_fn_mk]
    rw [h0_eq, hprod_split, hprodR, hL_eq, hR_eq]
    ring
  | succ h' =>
    -- Case `h = h' + 1 ≥ 1`: expand `(P ^ (h' + 1))` using `matrix_pow_succ_sum_w9`
    have hpow_rew : ∀ pathL pathR : Fin (L + 1) → α,
        (π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
          (P ^ (h' + 1)) (pathL (Fin.last L)) (pathR 0) *
          (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ))) *
        Ψ pathL pathR =
        ∑ mid : Fin h' → α,
          let q : Fin (h' + 2) → α := fun i =>
            if hi0 : i.1 = 0 then pathL (Fin.last L)
            else if hiL : i.1 = h' + 1 then pathR 0
            else mid ⟨i.1 - 1, by omega⟩
          (π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
            (∏ k : Fin (h' + 1), P (q k.castSucc) (q k.succ)) *
            (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ))) *
          Ψ pathL pathR := by
      intro pathL pathR
      rw [matrix_pow_succ_sum_w9 P h' (pathL (Fin.last L)) (pathR 0)]
      -- Filter sum over `q : Fin (h' + 2) → α` with endpoints `(pathL (last), pathR 0)` to `mid : Fin h' → α`
      have hmid_eq :
          (∑ q : Fin (h' + 2) → α,
            if q 0 = pathL (Fin.last L) ∧ q (Fin.last (h' + 1)) = pathR 0 then
              ∏ k : Fin (h' + 1), P (q k.castSucc) (q k.succ)
            else 0) =
          ∑ mid : Fin h' → α,
            let q : Fin (h' + 2) → α := fun i =>
              if hi0 : i.1 = 0 then pathL (Fin.last L)
              else if hiL : i.1 = h' + 1 then pathR 0
              else mid ⟨i.1 - 1, by omega⟩
            ∏ k : Fin (h' + 1), P (q k.castSucc) (q k.succ) := by
        let eqQ : (Fin (h' + 2) → α) ≃ (α × α) × (Fin h' → α) :=
          { toFun := fun q => ((q 0, q (Fin.last (h' + 1))), fun i => q ⟨i.1 + 1, by omega⟩)
            invFun := fun p i =>
              if hi0 : i.1 = 0 then p.1.1
              else if hiL : i.1 = h' + 1 then p.1.2
              else p.2 ⟨i.1 - 1, by omega⟩
            left_inv := fun q => by
              funext i
              by_cases hi0 : i.1 = 0
              · simp only [hi0, ↓reduceDIte]; congr 1; exact Fin.ext hi0.symm
              · simp only [hi0, ↓reduceDIte]
                by_cases hiL : i.1 = h' + 1
                · simp only [hiL, ↓reduceDIte]; congr 1; exact Fin.ext hiL.symm
                · simp only [hiL, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
            right_inv := fun ⟨⟨a, b⟩, m⟩ => by
              ext
              · simp
              · simp
              · rename_i i
                have hne0 : i.1 + 1 ≠ 0 := Nat.succ_ne_zero _
                have hneL : i.1 + 1 ≠ h' + 1 := by omega
                simp only [hne0, hneL, ↓reduceDIte]
                congr 1 }
        rw [Fintype.sum_equiv eqQ _
          (fun p : (α × α) × (Fin h' → α) =>
            if p.1 = (pathL (Fin.last L), pathR 0) then
              ∏ k : Fin (h' + 1), P (eqQ.symm p k.castSucc) (eqQ.symm p k.succ)
            else 0)
          (fun q => by
            rw [Equiv.symm_apply_apply]
            dsimp only [eqQ]
            simp [Prod.mk.injEq])]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (pathL (Fin.last L), pathR 0)]
        · simp only [↓reduceIte]
          rfl
        · intro ab _ hab
          refine Finset.sum_eq_zero fun _ _ => by simp [hab]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmid_eq]
      simp only [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hpow_rew]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let eqS : (Fin M → α) ≃ ((Fin (L + 1) → α) × (Fin (L + 1) → α)) × (Fin h' → α) :=
      { toFun := fun s =>
          ((fun m => s ⟨m.1, by omega⟩, fun m => s ⟨L + (h' + 1) + m.1, by omega⟩),
           fun i => s ⟨L + 1 + i.1, by omega⟩)
        invFun := fun p j =>
          if h1 : j.1 ≤ L then p.1.1 ⟨j.1, by omega⟩
          else if h2 : j.1 < L + (h' + 1) then p.2 ⟨j.1 - (L + 1), by omega⟩
          else p.1.2 ⟨j.1 - (L + (h' + 1)), by omega⟩
        left_inv := fun s => by
          funext j
          by_cases h1 : j.1 ≤ L
          · simp only [h1, ↓reduceDIte]
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : j.1 < L + (h' + 1)
            · simp only [h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
            · simp only [h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨⟨pL, pR⟩, mid⟩ => by
          ext m
          · have h1 : m.1 ≤ L := by omega
            simp only [h1, ↓reduceDIte]
          · have h1 : ¬ (L + (h' + 1) + m.1 ≤ L) := by omega
            have h2 : ¬ (L + (h' + 1) + m.1 < L + (h' + 1)) := by omega
            simp only [h1, h2, ↓reduceDIte]; congr 1; exact Fin.ext (Nat.add_sub_cancel_left _ _)
          · have h1 : ¬ (L + 1 + m.1 ≤ L) := by omega
            have h2 : L + 1 + m.1 < L + (h' + 1) := by omega
            simp only [h1, h2, ↓reduceDIte]; congr 1; exact Fin.ext (Nat.add_sub_cancel_left _ _) }
    refine Fintype.sum_equiv eqS _ _ fun s => ?_
    have hL_eq : (fun m : Fin (L + 1) => s (Fin.ofNat M m.1)) = fun m => s ⟨m.1, by omega⟩ := by
      funext m; congr 1; exact Fin.ext (hM_val m.1 (by omega))
    have hR_eq : (fun m : Fin (L + 1) => s (Fin.ofNat M (L + (h' + 1) + m.1))) =
        fun m => s ⟨L + (h' + 1) + m.1, by omega⟩ := by
      funext m; congr 1; exact Fin.ext (hM_val (L + (h' + 1) + m.1) (by omega))
    have h0_eq : s (Fin.ofNat M 0) = s ⟨(0 : Fin (L + 1)).1, by omega⟩ :=
      congrArg s (Fin.ext (hM_val 0 (by omega)))
    have hq_eq : ∀ i : Fin (h' + 2),
        (if hi0 : i.1 = 0 then s ⟨(Fin.last L).1, by omega⟩
         else if hiL : i.1 = h' + 1 then s ⟨L + (h' + 1) + (0 : Fin (L + 1)).1, by omega⟩
         else s ⟨L + 1 + (i.1 - 1), by omega⟩) =
        s ⟨L + i.1, by omega⟩ := by
      intro i
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceDIte, Fin.val_last]; congr 1
      · simp only [hi0, ↓reduceDIte]
        by_cases hiL : i.1 = h' + 1
        · simp only [hiL, ↓reduceDIte, Fin.val_zero]; congr 1
        · simp only [hiL, ↓reduceDIte]; exact congrArg s (Fin.ext (by show L + 1 + (i.1 - 1) = L + i.1; omega))
    have hprod_split :
        (∏ k : Fin (M - 1), P (s (Fin.ofNat M k.1)) (s (Fin.ofNat M (k.1 + 1)))) =
        (∏ m : Fin L, P (s ⟨m.castSucc.1, by omega⟩) (s ⟨m.succ.1, by omega⟩)) *
        (∏ k : Fin (h' + 1), P (s ⟨L + k.castSucc.1, by omega⟩) (s ⟨L + k.succ.1, by omega⟩)) *
        (∏ m : Fin L, P (s ⟨L + (h' + 1) + m.castSucc.1, by omega⟩)
                        (s ⟨L + (h' + 1) + m.succ.1, by omega⟩)) := by
      let eqP : ((Fin L ⊕ Fin (h' + 1)) ⊕ Fin L) ≃ Fin (M - 1) :=
        { toFun := fun x => match x with
            | Sum.inl (Sum.inl m) => ⟨m.1, by omega⟩
            | Sum.inl (Sum.inr k) => ⟨L + k.1, by omega⟩
            | Sum.inr m => ⟨L + (h' + 1) + m.1, by omega⟩
          invFun := fun k =>
            if h1 : k.1 < L then Sum.inl (Sum.inl ⟨k.1, h1⟩)
            else if h2 : k.1 < L + (h' + 1) then Sum.inl (Sum.inr ⟨k.1 - L, by omega⟩)
            else Sum.inr ⟨k.1 - (L + (h' + 1)), by omega⟩
          left_inv := fun x => by
            cases x with
            | inl y =>
              cases y with
              | inl m => simp [m.2]
              | inr k =>
                have h1 : ¬ (L + k.1 < L) := by omega
                have h2 : L + k.1 < L + (h' + 1) := by omega
                simp only [h1, h2, ↓reduceDIte]; congr 2; apply Fin.ext; simp
            | inr m =>
              have h1 : ¬ (L + (h' + 1) + m.1 < L) := by omega
              have h2 : ¬ (L + (h' + 1) + m.1 < L + (h' + 1)) := by omega
              simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; simp
          right_inv := fun k => by
            by_cases h1 : k.1 < L
            · simp [h1]
            · simp only [h1, ↓reduceDIte]
              by_cases h2 : k.1 < L + (h' + 1)
              · simp only [h2, ↓reduceDIte]; apply Fin.ext; simp only; omega
              · simp only [h2, ↓reduceDIte]; apply Fin.ext; simp only; omega }
      rw [← Fintype.prod_equiv eqP
        (fun x => P (s (Fin.ofNat M (eqP x).1)) (s (Fin.ofNat M ((eqP x).1 + 1))))
        (fun k => P (s (Fin.ofNat M k.1)) (s (Fin.ofNat M (k.1 + 1))))
        (fun _ => rfl)]
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun m _ => ?_
          simp only [eqP, Equiv.coe_fn_mk]
          have ha : Fin.ofNat M m.1 = ⟨m.castSucc.1, by omega⟩ := Fin.ext (hM_val m.1 (by omega))
          have hb : Fin.ofNat M (m.1 + 1) = ⟨m.succ.1, by omega⟩ :=
            Fin.ext (hM_val (m.1 + 1) (by omega))
          rw [ha, hb]
        · refine Finset.prod_congr rfl fun k _ => ?_
          simp only [eqP, Equiv.coe_fn_mk]
          have ha : Fin.ofNat M (L + k.1) = ⟨L + k.castSucc.1, by omega⟩ :=
            Fin.ext (hM_val (L + k.1) (by omega))
          have hb : Fin.ofNat M (L + k.1 + 1) = ⟨L + k.succ.1, by omega⟩ :=
            Fin.ext (by rw [hM_val (L + k.1 + 1) (by omega)]; simp [Fin.val_succ]; omega)
          rw [ha, hb]
      · refine Finset.prod_congr rfl fun m _ => ?_
        simp only [eqP, Equiv.coe_fn_mk]
        have ha : Fin.ofNat M (L + (h' + 1) + m.1) = ⟨L + (h' + 1) + m.castSucc.1, by omega⟩ :=
          Fin.ext (hM_val (L + (h' + 1) + m.1) (by omega))
        have hb : Fin.ofNat M (L + (h' + 1) + m.1 + 1) = ⟨L + (h' + 1) + m.succ.1, by omega⟩ :=
          Fin.ext (by rw [hM_val (L + (h' + 1) + m.1 + 1) (by omega)]; simp [Fin.val_succ]; omega)
        rw [ha, hb]
    have hq_prod :
        (∏ k : Fin (h' + 1),
          P (if hi0 : k.castSucc.1 = 0 then s ⟨(Fin.last L).1, by omega⟩
             else if hiL : k.castSucc.1 = h' + 1 then s ⟨L + (h' + 1) + (0 : Fin (L + 1)).1, by omega⟩
             else s ⟨L + 1 + (k.castSucc.1 - 1), by omega⟩)
            (if hi0 : k.succ.1 = 0 then s ⟨(Fin.last L).1, by omega⟩
             else if hiL : k.succ.1 = h' + 1 then s ⟨L + (h' + 1) + (0 : Fin (L + 1)).1, by omega⟩
             else s ⟨L + 1 + (k.succ.1 - 1), by omega⟩)) =
        ∏ k : Fin (h' + 1), P (s ⟨L + k.castSucc.1, by omega⟩) (s ⟨L + k.succ.1, by omega⟩) := by
      refine Finset.prod_congr rfl fun k _ => by rw [hq_eq k.castSucc, hq_eq k.succ]
    simp only [eqS, Equiv.coe_fn_mk]
    rw [h0_eq, hprod_split, hL_eq, hR_eq, hq_prod]
    ring

/-- Theorem 3 (standalone): Exact reflected-window trimming for finite-window cylinder sampling
`E_cyl h` (`h = 0` with shared row `0`, AND `h ≥ 1` with `P ^ h`).
1. For any concrete Perron–Frobenius spectrum `IsConcreteTorusSpectrum w w R β h S lam ξ` on
 `TorusRow w w R` (`w ≥ 100`, `R ≥ 3`, `β > 0`, `N = w * R`), any `L, step, t0 : ℕ` with
 `t0 + 2 * L + step < N`, and any complex finite-window observables `F_L, F_R`, the reflected
 two-window expectation `E_cyl step` equals the exact `N`-row stationary cylinder expectation
 embedded at `[t0, t0 + 2 * L + step]`.
2. Furthermore, when `2 * L + step ≤ 2 * r_A` (taking `t0 = k_off + (r_B - r_A)`), `‖F_L ·‖ ≤ B_L`,
 `‖F_R ·‖ ≤ B_R`, and both `F_L, F_R` depend only on spatial spins inside `[-r_A, r_A]²`, there
 exist concrete `A₀`-supported real observables `f_re, f_im` bounded by `B_L * B_R` whose
 `B₀`-boundary mixtures under the EXACT observable-independent `lam_cyl` from Theorem 2 equal
 `(E_cyl step).re` and `(E_cyl step).im`. -/
theorem stationary_cylinder_reflected_window_trimming_proof
    (w R : ℕ) (hw : 100 ≤ w) (hR : 3 ≤ R) (β h_ext : ℝ) (hβ : 0 < β)
    {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ)
    (ξ : let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
         letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
         SpinConfig (TorusRow w w R) → ℝ)
    (hC : let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
          letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
          IsConcreteTorusSpectrum w w R β h_ext S lam ξ) :
    let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
    letI : NeZero (w * R) := neZero_mul_of_ge hw1 hR
    let N : ℕ := w * R
    let M0 := torusBoxModel w w w R hw1 hw1 hw1 hR β h_ext hβ.le
    let T := torusTransferMatrix w w R β h_ext
    let P := markovKernelOfPerron T lam ξ
    let π := stationaryLawOfPerron ξ
    let r_A : ℕ := (7 * w * R) / 20
    let r_B : ℕ := (9 * w * R) / 20
    let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
    let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
      fun u =>
        (((u.1.1 : ZMod N) - (r_B : ZMod N)),
         ((u.2.1.1 : ZMod N) - (r_B : ZMod N)),
         ((u.2.2.1 : ZMod N) - (r_B : ZMod N)))
    let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
      max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
    let B0 := (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
    let SpatialA : Finset (TorusRow w w R) :=
      (Finset.univ.filter (fun p : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
        distNat p.1.1 r_B ≤ r_A ∧ distNat p.2.1 r_B ≤ r_A)).image
        (fun p => (((p.1.1 : ZMod N) - (r_B : ZMod N)), ((p.2.1 : ZMod N) - (r_B : ZMod N))))
    (∀ (L step t0 : ℕ), t0 + 2 * L + step < N →
      ∀ (F_L F_R : (Fin (L + 1) → SpinConfig (TorusRow w w R)) → ℂ),
        (∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w R),
         ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w R),
           ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
             (P ^ step) (pathL (Fin.last L)) (pathR 0) *
             (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
           star (F_L (fun m => pathL m.rev)) * F_R pathR) =
        ∑ s : Fin N → SpinConfig (TorusRow w w R),
          ((π (s (Fin.ofNat N 0)) *
            ∏ k : Fin (N - 1), P (s (Fin.ofNat N k.1)) (s (Fin.ofNat N (k.1 + 1))) : ℝ) : ℂ) *
          star (F_L (fun m => s (Fin.ofNat N (t0 + m.rev.1)))) *
          F_R (fun m => s (Fin.ofNat N (t0 + L + step + m.1)))) ∧
    (∃ lam_cyl : SpinConfig B0 → ℝ,
      (∀ j, 0 ≤ lam_cyl j) ∧ (∑ j : SpinConfig B0, lam_cyl j) = 1 ∧
      ∀ (L step : ℕ), 2 * L + step ≤ 2 * r_A →
        ∀ (B_L B_R : ℝ) (F_L F_R : (Fin (L + 1) → SpinConfig (TorusRow w w R)) → ℂ),
          (∀ path, ‖F_L path‖ ≤ B_L) → (∀ path, ‖F_R path‖ ≤ B_R) →
          0 ≤ B_L → 0 ≤ B_R →
          (∀ path₁ path₂, (∀ m i, i ∈ SpatialA → path₁ m i = path₂ m i) → F_L path₁ = F_L path₂) →
          (∀ path₁ path₂, (∀ m i, i ∈ SpatialA → path₁ m i = path₂ m i) → F_R path₁ = F_R path₂) →
          let E_cyl : ℂ :=
            ∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w R),
            ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w R),
              ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
                (P ^ step) (pathL (Fin.last L)) (pathR 0) *
                (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
              star (F_L (fun m => pathL m.rev)) * F_R pathR
          ∃ f_re f_im : SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) → ℝ,
            (∀ τ, |f_re τ| ≤ B_L * B_R) ∧ (∀ τ, |f_im τ| ≤ B_L * B_R) ∧
            (∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) → f_re τ₁ = f_re τ₂) ∧
            (∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) → f_im τ₁ = f_im τ₂) ∧
            E_cyl.re =
              ∑ j : SpinConfig B0, lam_cyl j * M0.condExpect B0 j (fun σ => f_re (fun u => σ (emb0 u))) ∧
            E_cyl.im =
              ∑ j : SpinConfig B0, lam_cyl j * M0.condExpect B0 j (fun σ => f_im (fun u => σ (emb0 u)))) := by
  let hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw)
  have : NeZero (w * R) := neZero_mul_of_ge hw1 hR
  dsimp only
  let N : ℕ := w * R
  let M0 := torusBoxModel w w w R hw1 hw1 hw1 hR β h_ext hβ.le
  let T := torusTransferMatrix w w R β h_ext
  let P := markovKernelOfPerron T lam ξ
  let π := stationaryLawOfPerron ξ
  let r_A : ℕ := (7 * w * R) / 20
  let r_B : ℕ := (9 * w * R) / 20
  let k_off : ℕ := N - 2 * r_B - 2
  let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
  let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
    fun u =>
      (((u.1.1 : ZMod N) - (r_B : ZMod N)),
       ((u.2.1.1 : ZMod N) - (r_B : ZMod N)),
       ((u.2.2.1 : ZMod N) - (r_B : ZMod N)))
  let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
    max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
  let B0 := (Finset.univ.filter (fun u => centerDist u = r_B)).image emb0
  let SpatialA : Finset (TorusRow w w R) :=
    (Finset.univ.filter (fun p : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
      distNat p.1.1 r_B ≤ r_A ∧ distNat p.2.1 r_B ≤ r_A)).image
      (fun p => (((p.1.1 : ZMod N) - (r_B : ZMod N)), ((p.2.1 : ZMod N) - (r_B : ZMod N))))
  have hN_ge : 300 ≤ N := Nat.mul_le_mul hw hR
  have hrA_eq : r_A = (7 * N) / 20 := by dsimp only [r_A, N]; congr 1; ring
  have hrB_eq : r_B = (9 * N) / 20 := by dsimp only [r_B, N]; congr 1; ring
  have hrA_lt_rB : r_A < r_B := by omega
  have h2rB : 2 * r_B + 2 < N := by omega
  -- Extract stochasticity and stationarity from `#89`
  have h89 := (torus_transfer_concrete_reflection_positivity_and_semigroup_proof
    w w R hw1 hw1 hR β h_ext hβ).2 S lam ξ hC
  have hP_stoch : ∀ s, (∑ s', P s s') = 1 := fun s => by
    simpa only [pow_one] using h89.1.2.2.2.1 1 s
  have hP_db : ∀ s s', π s * P s s' = π s' * P s' s := fun s s' => by
    simpa only [pow_one] using h89.2.1.1 1 s s'
  have hπ_stat : ∀ s', (∑ s, π s * P s s') = π s' := fun s' => by
    simp_rw [hP_db]
    rw [← Finset.mul_sum, hP_stoch, mul_one]
  -- Real trimming helper for any real `Ψ`
  have htrim_real : ∀ (L step t0 : ℕ), t0 + 2 * L + step < N →
      ∀ (Ψ : (Fin (L + 1) → SpinConfig (TorusRow w w R)) →
             (Fin (L + 1) → SpinConfig (TorusRow w w R)) → ℝ),
      (∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w R),
       ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w R),
         (π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
           (P ^ step) (pathL (Fin.last L)) (pathR 0) *
           (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ))) *
         Ψ pathL pathR) =
      ∑ s : Fin N → SpinConfig (TorusRow w w R),
        (π (s (Fin.ofNat N 0)) *
          ∏ k : Fin (N - 1), P (s (Fin.ofNat N k.1)) (s (Fin.ofNat N (k.1 + 1)))) *
        Ψ (fun m => s (Fin.ofNat N (t0 + m.1)))
          (fun m => s (Fin.ofNat N (t0 + L + step + m.1))) := by
    intro L step t0 ht0 Ψ
    let Mlen := 2 * L + step + 1
    let d := N - (t0 + Mlen)
    have hNd : (t0 + Mlen) + d = N := by omega
    have : NeZero Mlen := ⟨Nat.succ_ne_zero _⟩
    have : NeZero (t0 + Mlen) := ⟨by omega⟩
    have : NeZero ((t0 + Mlen) + d) := ⟨by omega⟩
    let Φ : (Fin Mlen → SpinConfig (TorusRow w w R)) → ℝ := fun q =>
      Ψ (fun m => q (Fin.ofNat Mlen m.1)) (fun m => q (Fin.ofNat Mlen (L + step + m.1)))
    have htwo := markov_chain_two_window_real_w9 P π L step Ψ
    have hleft := markov_chain_trim_left_w9 P π hπ_stat Mlen t0 Φ
    have hright := markov_chain_trim_right_w9 P π hP_stoch (t0 + Mlen) d
      (fun q => Φ (fun j => q (Fin.ofNat (t0 + Mlen) (t0 + j.1))))
    rw [← htwo, ← hleft, ← hright]
    -- Reindex `Fin ((t0 + Mlen) + d)` to `Fin N` via `finCongr hNd`
    let eqN : (Fin ((t0 + Mlen) + d) → SpinConfig (TorusRow w w R)) ≃
              (Fin N → SpinConfig (TorusRow w w R)) :=
      Equiv.arrowCongr (finCongr hNd) (Equiv.refl _)
    refine Fintype.sum_equiv eqN _ _ fun s => ?_
    have heqN_apply : ∀ (x : ℕ) (hx : x < N),
        eqN s (Fin.ofNat N x) = s (Fin.ofNat ((t0 + Mlen) + d) x) := by
      intro x hx
      change s ((finCongr hNd).symm (Fin.ofNat N x)) = s (Fin.ofNat ((t0 + Mlen) + d) x)
      congr 1
      apply Fin.ext
      simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]
    have h0 : eqN s (Fin.ofNat N 0) = s (Fin.ofNat ((t0 + Mlen) + d) 0) :=
      heqN_apply 0 (by omega)
    have hprod :
        (∏ k : Fin ((t0 + Mlen) + d - 1),
          P (s (Fin.ofNat ((t0 + Mlen) + d) k.1)) (s (Fin.ofNat ((t0 + Mlen) + d) (k.1 + 1)))) =
        ∏ k : Fin (N - 1), P (eqN s (Fin.ofNat N k.1)) (eqN s (Fin.ofNat N (k.1 + 1))) := by
      refine Fintype.prod_equiv (finCongr (by omega : (t0 + Mlen) + d - 1 = N - 1)) _ _ fun k => ?_
      have hk1 : k.1 < N := by omega
      have hk2 : k.1 + 1 < N := by omega
      rw [← heqN_apply k.1 hk1, ← heqN_apply (k.1 + 1) hk2]
      rfl
    have hΦeq :
        Φ (fun j => s (Fin.ofNat ((t0 + Mlen) + d) (Fin.ofNat (t0 + Mlen) (t0 + j.1)).1)) =
        Ψ (fun m => eqN s (Fin.ofNat N (t0 + m.1)))
          (fun m => eqN s (Fin.ofNat N (t0 + L + step + m.1))) := by
      dsimp only [Φ]
      congr 1
      · funext m
        have hm1 : (Fin.ofNat Mlen m.1).1 = m.1 := by
          simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (Fin.ofNat (t0 + Mlen) (t0 + m.1)).1 = t0 + m.1 := by
          simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [hm1, hm2, heqN_apply (t0 + m.1) (by omega)]
      · funext m
        have hm1 : (Fin.ofNat Mlen (L + step + m.1)).1 = L + step + m.1 := by
          simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (Fin.ofNat (t0 + Mlen) (t0 + (L + step + m.1))).1 = t0 + L + step + m.1 := by
          simp only [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hm1, hm2, heqN_apply (t0 + L + step + m.1) (by omega)]
    rw [h0, hprod, hΦeq]
  -- Part 1: Complex `E_cyl` trimming via real & imaginary parts
  have hpart1 :
      ∀ (L step t0 : ℕ), t0 + 2 * L + step < N →
        ∀ (F_L F_R : (Fin (L + 1) → SpinConfig (TorusRow w w R)) → ℂ),
          (∑ pathL : Fin (L + 1) → SpinConfig (TorusRow w w R),
           ∑ pathR : Fin (L + 1) → SpinConfig (TorusRow w w R),
             ((π (pathL 0) * (∏ m : Fin L, P (pathL m.castSucc) (pathL m.succ)) *
               (P ^ step) (pathL (Fin.last L)) (pathR 0) *
               (∏ m : Fin L, P (pathR m.castSucc) (pathR m.succ)) : ℝ) : ℂ) *
             star (F_L (fun m => pathL m.rev)) * F_R pathR) =
          ∑ s : Fin N → SpinConfig (TorusRow w w R),
            ((π (s (Fin.ofNat N 0)) *
              ∏ k : Fin (N - 1), P (s (Fin.ofNat N k.1)) (s (Fin.ofNat N (k.1 + 1))) : ℝ) : ℂ) *
            star (F_L (fun m => s (Fin.ofNat N (t0 + m.rev.1)))) *
            F_R (fun m => s (Fin.ofNat N (t0 + L + step + m.1))) := by
    intro L step t0 ht0 F_L F_R
    apply Complex.ext
    · simp only [Complex.re_sum]
      have hre := htrim_real L step t0 ht0 (fun pL pR => (star (F_L (fun m => pL m.rev)) * F_R pR).re)
      simpa only [mul_assoc, Complex.re_ofReal_mul] using hre
    · simp only [Complex.im_sum]
      have him := htrim_real L step t0 ht0 (fun pL pR => (star (F_L (fun m => pL m.rev)) * F_R pR).im)
      simpa only [mul_assoc, Complex.im_ofReal_mul] using him
  refine ⟨hpart1, ?_⟩
  -- Part 2: Combine with Theorem 2's `lam_cyl` for spatially-`[-r_A, r_A]²` & temporally-`2 L + step ≤ 2 r_A` observables
  obtain ⟨lam_cyl, _, hcyl_nn, hcyl_sum, _, _, hcyl_eq⟩ :=
    torus_single_cut_cylinder_and_cube_boundary_average_proof w R hw hR β h_ext hβ S lam ξ hC
  refine ⟨lam_cyl, hcyl_nn, hcyl_sum, ?_⟩
  intro L step hspan B_L B_R F_L F_R hBL hBR hBL0 hBR0 hFL_loc hFR_loc
  let t0 : ℕ := k_off + (r_B - r_A)
  have ht0_lt : t0 + 2 * L + step < N := by omega
  -- Helper: reconstruct a `TorusRow w w R` spin configuration from a `Fin (2*r_B+1) × Fin (2*r_B+1) × Fin (2*r_B+1)`
  -- configuration `τ` at fixed time coordinate `u3 : Fin (2 * r_B + 1)` (setting outside spins to `false`).
  have hinj_coord : ∀ a b : Fin (2 * r_B + 1),
      ((a.1 : ZMod N) - (r_B : ZMod N)) = ((b.1 : ZMod N) - (r_B : ZMod N)) → a = b := by
    intro a b hab
    have hEq : (a.1 : ZMod N) = (b.1 : ZMod N) := sub_left_inj.mp hab
    have hval := congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by have := a.2; omega), Nat.mod_eq_of_lt (by have := b.2; omega)] at hval
    exact Fin.ext hval
  let rowFromBox :
      SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) →
      Fin (2 * r_B + 1) → SpinConfig (TorusRow w w R) := fun τ u3 i =>
    let x1 := (i.1 + (r_B : ZMod N)).val
    let x2 := (i.2 + (r_B : ZMod N)).val
    if hx1 : x1 < 2 * r_B + 1 then
      if hx2 : x2 < 2 * r_B + 1 then τ (⟨x1, hx1⟩, ⟨x2, hx2⟩, u3) else false
    else false
  -- Key recovery property: on `SpatialA`, `rowFromBox` reads the exact embedded spin!
  have hrowFromBox_eq :
      ∀ (s : Fin N → SpinConfig (TorusRow w w R)) (u3 : Fin (2 * r_B + 1))
        (i : TorusRow w w R), i ∈ SpatialA →
        rowFromBox
          (fun u => s (Fin.ofNat N (k_off + u.2.2.1))
            (((u.1.1 : ZMod N) - (r_B : ZMod N)), ((u.2.1.1 : ZMod N) - (r_B : ZMod N))))
          u3 i =
        s (Fin.ofNat N (k_off + u3.1)) i := by
    intro s u3 i hi
    rcases Finset.mem_image.mp hi with ⟨⟨p1, p2⟩, hp, rfl⟩
    have hx1 : (((p1.1 : ZMod N) - (r_B : ZMod N)) + (r_B : ZMod N)).val = p1.1 := by
      rw [sub_add_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := p1.2; omega)]
    have hx2 : (((p2.1 : ZMod N) - (r_B : ZMod N)) + (r_B : ZMod N)).val = p2.1 := by
      rw [sub_add_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := p2.2; omega)]
    dsimp only [rowFromBox]
    simp only [hx1, hx2, p1.2, p2.2, ↓reduceDIte]
  let f_cplx : SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) → ℂ :=
    fun τ =>
      star (F_L (fun m => rowFromBox τ ⟨r_B - r_A + m.rev.1, by have := m.rev.2; omega⟩)) *
      F_R (fun m => rowFromBox τ ⟨r_B - r_A + L + step + m.1, by have := m.2; omega⟩)
  let f_re := fun τ => (f_cplx τ).re
  let f_im := fun τ => (f_cplx τ).im
  have hf_norm : ∀ τ, ‖f_cplx τ‖ ≤ B_L * B_R := fun τ => by
    dsimp only [f_cplx]
    rw [norm_mul, norm_star]
    exact mul_le_mul (hBL _) (hBR _) (norm_nonneg _) hBL0
  have hf_re_bd : ∀ τ, |f_re τ| ≤ B_L * B_R := fun τ =>
    le_trans (Complex.abs_re_le_norm _) (hf_norm τ)
  have hf_im_bd : ∀ τ, |f_im τ| ≤ B_L * B_R := fun τ =>
    le_trans (Complex.abs_im_le_norm _) (hf_norm τ)
  have hf_cplx_loc : ∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) →
      f_cplx τ₁ = f_cplx τ₂ := by
    intro τ₁ τ₂ hEq
    have hrow_loc : ∀ (u3 : Fin (2 * r_B + 1)), distNat u3.1 r_B ≤ r_A →
        ∀ i ∈ SpatialA, rowFromBox τ₁ u3 i = rowFromBox τ₂ u3 i := by
      intro u3 hu3 i hi
      rcases Finset.mem_image.mp hi with ⟨⟨p1, p2⟩, hp, rfl⟩
      have hp_dist := (Finset.mem_filter.mp hp).2
      have hx1 : (((p1.1 : ZMod N) - (r_B : ZMod N)) + (r_B : ZMod N)).val = p1.1 := by
        rw [sub_add_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := p1.2; omega)]
      have hx2 : (((p2.1 : ZMod N) - (r_B : ZMod N)) + (r_B : ZMod N)).val = p2.1 := by
        rw [sub_add_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := p2.2; omega)]
      dsimp only [rowFromBox]
      simp only [hx1, hx2, p1.2, p2.2, ↓reduceDIte]
      refine hEq (p1, p2, u3) ?_
      exact max_le hp_dist.1 (max_le hp_dist.2 hu3)
    dsimp only [f_cplx]
    congr 1
    · congr 1
      refine hFL_loc _ _ fun m i hi => hrow_loc ⟨r_B - r_A + m.rev.1, by have := m.rev.2; omega⟩ ?_ i hi
      dsimp only [distNat]; have := m.rev.2; split_ifs <;> omega
    · refine hFR_loc _ _ fun m i hi =>
        hrow_loc ⟨r_B - r_A + L + step + m.1, by have := m.2; omega⟩ ?_ i hi
      dsimp only [distNat]; have := m.2; split_ifs <;> omega
  have hf_re_loc : ∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) → f_re τ₁ = f_re τ₂ :=
    fun τ₁ τ₂ hEq => congrArg Complex.re (hf_cplx_loc τ₁ τ₂ hEq)
  have hf_im_loc : ∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) → f_im τ₁ = f_im τ₂ :=
    fun τ₁ τ₂ hEq => congrArg Complex.im (hf_cplx_loc τ₁ τ₂ hEq)
  -- Identify `f_cplx` evaluated on the `N`-row cylinder path `s`
  have hf_on_s : ∀ s : Fin N → SpinConfig (TorusRow w w R),
      f_cplx (fun u => s (Fin.ofNat N (k_off + u.2.2.1))
        (((u.1.1 : ZMod N) - (r_B : ZMod N)), ((u.2.1.1 : ZMod N) - (r_B : ZMod N)))) =
      star (F_L (fun m => s (Fin.ofNat N (t0 + m.rev.1)))) *
      F_R (fun m => s (Fin.ofNat N (t0 + L + step + m.1))) := by
    intro s
    dsimp only [f_cplx]
    congr 1
    · congr 1
      refine hFL_loc _ _ fun m i hi => ?_
      rw [hrowFromBox_eq s ⟨r_B - r_A + m.rev.1, by have := m.rev.2; omega⟩ i hi]
      have ha : k_off + (r_B - r_A + m.rev.1) = t0 + m.rev.1 := by omega
      rw [ha]
    · refine hFR_loc _ _ fun m i hi => ?_
      rw [hrowFromBox_eq s ⟨r_B - r_A + L + step + m.1, by have := m.2; omega⟩ i hi]
      have ha : k_off + (r_B - r_A + L + step + m.1) = t0 + L + step + m.1 := by omega
      rw [ha]
  -- Apply Theorem 2 to `f_re` and `f_im` (both supported in `centerDist u ≤ r_A`, hence `< r_B`)
  have hre_cyl := (hcyl_eq f_re (fun τ₁ τ₂ hEq =>
    hf_re_loc τ₁ τ₂ fun u hu => hEq u (lt_of_le_of_lt hu hrA_lt_rB))).1
  have him_cyl := (hcyl_eq f_im (fun τ₁ τ₂ hEq =>
    hf_im_loc τ₁ τ₂ fun u hu => hEq u (lt_of_le_of_lt hu hrA_lt_rB))).1
  refine ⟨f_re, f_im, hf_re_bd, hf_im_bd, hf_re_loc, hf_im_loc, ?_, ?_⟩
  · have h1 := congrArg Complex.re (hpart1 L step t0 ht0_lt F_L F_R)
    rw [h1, ← hre_cyl]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul]
    dsimp only [f_re]
    rw [hf_on_s s]
  · have h1 := congrArg Complex.im (hpart1 L step t0 ht0_lt F_L F_R)
    rw [h1, ← him_cyl]
    simp only [Complex.im_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_assoc, Complex.im_ofReal_mul]
    dsimp only [f_im]
    rw [hf_on_s s]

/-! ### Part 4: Discharging ALL THREE Boundary Mixtures (`lam_cyl`, `lam_cube`, `lam_bulk`) in Section 4.2 -/

/-- Closed-interval convex representation lemma:
if `α` is a nonempty finite type, `g : α → ℝ`, and `x : ℝ` is the limit of convex combinations
`∑ j, lam_n j * g j`, then `x` itself is a convex combination `∑ j, lam_bulk j * g j`
supported on at most two extreme points `(j_min, j_max)`. -/
private lemma convex_comb_of_tendsto_convex_comb_w9 {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (g : α → ℝ) (x : ℝ)
    (lam_seq : ℕ → α → ℝ)
    (hnn : ∀ n j, 0 ≤ lam_seq n j)
    (hsum : ∀ n, (∑ j : α, lam_seq n j) = 1)
    (htend : Filter.Tendsto (fun n => ∑ j : α, lam_seq n j * g j) Filter.atTop (nhds x)) :
    ∃ lam_bulk : α → ℝ,
      (∀ j, 0 ≤ lam_bulk j) ∧ (∑ j : α, lam_bulk j) = 1 ∧
      x = ∑ j : α, lam_bulk j * g j := by
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have hle_n : ∀ n, g j_min ≤ ∑ j : α, lam_seq n j * g j := fun n => by
    calc g j_min = (∑ j : α, lam_seq n j) * g j_min := by rw [hsum n, one_mul]
      _ = ∑ j : α, lam_seq n j * g j_min := Finset.sum_mul _ _ _
      _ ≤ ∑ j : α, lam_seq n j * g j :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hj_min j (Finset.mem_univ j)) (hnn n j)
  have hge_n : ∀ n, (∑ j : α, lam_seq n j * g j) ≤ g j_max := fun n => by
    calc (∑ j : α, lam_seq n j * g j)
        ≤ ∑ j : α, lam_seq n j * g j_max :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hj_max j (Finset.mem_univ j)) (hnn n j)
      _ = (∑ j : α, lam_seq n j) * g j_max := (Finset.sum_mul _ _ _).symm
      _ = g j_max := by rw [hsum n, one_mul]
  have hx_lo : g j_min ≤ x := ge_of_tendsto' htend hle_n
  have hx_hi : x ≤ g j_max := le_of_tendsto' htend hge_n
  by_cases heq : g j_min = g j_max
  · refine ⟨fun j => if j = j_min then 1 else 0, ?_, ?_, ?_⟩
    · intro j; dsimp only; split_ifs <;> norm_num
    · simp
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith
  · have hlt : g j_min < g j_max := lt_of_le_of_ne (le_trans hx_lo hx_hi) heq
    let θ : ℝ := (x - g j_min) / (g j_max - g j_min)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    refine ⟨fun j => (if j = j_min then 1 - θ else 0) + (if j = j_max then θ else 0), ?_, ?_, ?_⟩
    · intro j
      dsimp only
      have h1 : 0 ≤ (if j = j_min then 1 - θ else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if j = j_max then θ else 0) := by split_ifs <;> linarith
      linarith
    · rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [θ]
      have hden : g j_max - g j_min ≠ 0 := by linarith
      field_simp [hden]
      ring

/-- Theorem 4 (Section 4.2 Lemma 4.2 with ALL THREE boundary mixtures `lam_cyl`, `lam_cube`, `lam_bulk`
discharged directly from concrete single-cut transfer matrix + periodic cube + periodic-box local
convergence):
Replaces the abstract boundary-mixture hypothesis `h_obs_dlr` of Section 4.2 (`#113`) by the concrete
physical identifications:
- `expCyl k w G` equals the concrete `N`-row stationary cylinder expectation of an `A₀`-supported
 observable `f_G` (`|f_G| ≤ normInf G`) for a concrete Perron–Frobenius spectrum
 `IsConcreteTorusSpectrum w w R (seq.β k) (seq.h k) S lam ξ`,
- `expCube k w G` equals the concrete periodic cube expectation `M₀.expect (f_G ∘ emb0)`, and
- `expBulk k G` is the limit (`Tendsto`) of concrete periodic torus-box expectations
 `(torusBoxModel (W1 n) (W2 n) (W3 n) R ...).expect (f_G ∘ emb_n)` along a sequence of periodic
 torus boxes with `w ≤ W1 n, W2 n, W3 n`.
Discharges `lam_cyl` via Theorem 2 (single cut), `lam_cube` via Theorem 2 (`H = 1`), and
`lam_bulk` via Section 4.2 Theorem 1 + closedness of `[min g, max g]`, and invokes Section 4.2 Theorem 2
to prove Lemma 4.2 at rate `E.ν` and uniform exponential rate `c > 0`. -/
theorem sec4_concentric_cubes_to_cylinder_bulk_compare_from_single_cut_and_periodic_exhaustion_proof
    {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq)
    (M_bd : ℝ) (hMbd : 1 ≤ M_bd)
    (Obs : Type) (normInf : Obs → ℝ) (normInf_nonneg : ∀ G, 0 ≤ normInf G)
    (AdmissibleSpan : ℕ → Obs → Prop)
    (expCyl expCube : ℕ → ℕ → Obs → ℝ) (expBulk : ℕ → Obs → ℝ)
    (k_loc w_loc : ℕ)
    (h_local_concentric_dlr :
      ∀ (k w : ℕ), k_loc ≤ k → ∀ (hw : max w_loc 100 ≤ w),
        let R := seq.R k
        let hw1 : 1 ≤ w :=
          Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w_loc 100) hw))
        letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
        let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
          (seq.β k) (seq.h k) (seq.β_pos k).le
        let r_A : ℕ := (7 * w * R) / 20
        let r_L : ℕ := (8 * w * R) / 20
        let r_B : ℕ := (9 * w * R) / 20
        let rad_L : ℕ := (w * R + 39) / 40
        let rad_s : ℕ := 4 * R
        let s_A : ℕ := (2 * r_A) / R + 1
        let s_L : ℕ := (2 * r_L) / R + 1
        let p : ℕ := s_A * s_A * s_A
        let q : ℕ := 6 * (s_L * s_L)
        let d : ℝ := (w : ℝ) / 40
        let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
        let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
          fun u =>
            (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
             ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
             ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
        let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
          max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
        let A0 := (Finset.univ.filter (fun u => centerDist u ≤ r_A)).image emb0
        let A_pat0 : Fin p → Finset (TorusBox w w w R) := fun a =>
          let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
          let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
          (Finset.univ.filter (fun u =>
            centerDist u ≤ r_A ∧
            (u.1.1 - (r_B - r_A)) / R = p1.1.1 ∧
            (u.2.1.1 - (r_B - r_A)) / R = p1.2.1 ∧
            (u.2.2.1 - (r_B - r_A)) / R = p12.2.1)).image emb0
        let L_pat0 : Fin q → Finset (TorusBox w w w R) := fun b =>
          let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
          let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
          let faceP : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → Prop := fun u =>
            if fb.1.1 = 0 then u.1.1 = r_B - r_L ∧ distNat u.2.1.1 r_B ≤ r_L ∧ distNat u.2.2.1 r_B ≤ r_L
            else if fb.1.1 = 1 then u.1.1 = r_B + r_L ∧ distNat u.2.1.1 r_B ≤ r_L ∧ distNat u.2.2.1 r_B ≤ r_L
            else if fb.1.1 = 2 then distNat u.1.1 r_B < r_L ∧ u.2.1.1 = r_B - r_L ∧ distNat u.2.2.1 r_B ≤ r_L
            else if fb.1.1 = 3 then distNat u.1.1 r_B < r_L ∧ u.2.1.1 = r_B + r_L ∧ distNat u.2.2.1 r_B ≤ r_L
            else if fb.1.1 = 4 then distNat u.1.1 r_B < r_L ∧ distNat u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B - r_L
            else distNat u.1.1 r_B < r_L ∧ distNat u.2.1.1 r_B < r_L ∧ u.2.2.1 = r_B + r_L
          let t1 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
            if fb.1.1 < 2 then u.2.1.1 else u.1.1
          let t2 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
            if fb.1.1 < 4 then u.2.2.1 else u.2.1.1
          (Finset.univ.filter (fun u =>
            faceP u ∧
            (t1 u - (r_B - r_L)) / R = ij.1.1 ∧
            (t2 u - (r_B - r_L)) / R = ij.2.1)).image emb0
        let S_L0 : Fin q → Finset (TorusBox w w w R) := fun b =>
          let fb := (finProdFinEquiv (m := 6) (n := s_L * s_L)).symm b
          let ij := (finProdFinEquiv (m := s_L) (n := s_L)).symm fb.2
          let c1 : ℕ := r_B - r_L + ij.1.1 * R
          let c2 : ℕ := r_B - r_L + ij.2.1 * R
          let cb : ℕ × ℕ × ℕ :=
            if fb.1.1 = 0 then (r_B - r_L, c1, c2)
            else if fb.1.1 = 1 then (r_B + r_L, c1, c2)
            else if fb.1.1 = 2 then (c1, r_B - r_L, c2)
            else if fb.1.1 = 3 then (c1, r_B + r_L, c2)
            else if fb.1.1 = 4 then (c1, c2, r_B - r_L)
            else (c1, c2, r_B + r_L)
          (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
            max (distNat u.1.1 cb.1) (max (distNat u.2.1.1 cb.2.1) (distNat u.2.2.1 cb.2.2)) = rad_L)).image emb0
        let S_s0 : Fin p → Finset (TorusBox w w w R) := fun a =>
          let p12 := (finProdFinEquiv (m := s_A * s_A) (n := s_A)).symm a
          let p1 := (finProdFinEquiv (m := s_A) (n := s_A)).symm p12.1
          let c1 : ℕ := r_B - r_A + p1.1.1 * R
          let c2 : ℕ := r_B - r_A + p1.2.1 * R
          let c3 : ℕ := r_B - r_A + p12.2.1 * R
          (Finset.univ.filter (fun u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) =>
            max (distNat u.1.1 c1) (max (distNat u.2.1.1 c2) (distNat u.2.2.1 c3)) = rad_s)).image emb0
        (∀ b : Fin q,
          ∃ (g_L : E.Geom k d) (A_L : Bool → Set (E.Ω k))
            (BIdx : Type) (_ : Fintype BIdx) (_ : Nonempty BIdx)
            (D_L : BIdx → Set (E.Ω k)),
            (∀ u : Bool, A_L u ∈ E.EventB k d g_L ∧ 0 < (E.prob k (A_L u)).toReal) ∧
            (∀ idx : BIdx,
              @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d g_L)) (D_L idx) ∧
              0 < (E.prob k (D_L idx)).toReal) ∧
            (∀ (u : Bool) (b_cfg : SpinConfig (S_L0 b)),
              ∃ idx : BIdx,
                M0.condExpect (S_L0 b) b_cfg
                  (fun σ => if ∀ v : L_pat0 b, σ v.1 = u then (1 : ℝ) else 0) =
                (E.prob k (A_L u ∩ D_L idx)).toReal / (E.prob k (D_L idx)).toReal)) ∧
        (∀ (hA0_u : Finset.univ.biUnion A_pat0 = A0) (i0 : SpinConfig A0) (a : Fin p),
          let C_a0 := prefixSubset A_pat0 a.1
          let τ_a0 := restrictToPrefix A_pat0 hA0_u i0 a.1
          let M0_a := pinnedPrefixModel M0 C_a0 τ_a0
          let D_a0 := A_pat0 a
          let τD0 := restrictToPatch A_pat0 hA0_u i0 a
          ∃ m_s : ℝ, 0 < m_s ∧
            ∀ b_cfg : SpinConfig (S_s0 a),
              m_s ≤ M0_a.condExpect (S_s0 a) b_cfg
                (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ∧
              M0_a.condExpect (S_s0 a) b_cfg
                (fun σ => if ∀ v : D_a0, σ v.1 = τD0 v then (1 : ℝ) else 0) ≤ M_bd * m_s))
    (h_obs_concrete :
      ∀ (k w : ℕ), k_loc ≤ k → ∀ (hw : max w_loc 100 ≤ w),
        ∀ G : Obs, AdmissibleSpan w G →
          let R := seq.R k
          let N := w * R
          let hw1 : 1 ≤ w :=
            Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) (le_trans (le_max_right w_loc 100) hw))
          letI : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
          let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          let r_A : ℕ := (7 * w * R) / 20
          let r_B : ℕ := (9 * w * R) / 20
          let k_off : ℕ := N - 2 * r_B - 2
          let distNat : ℕ → ℕ → ℕ := fun x y => if y ≤ x then x - y else y - x
          let emb0 : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → TorusBox w w w R :=
            fun u =>
              (((u.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
               ((u.2.1.1 : ZMod (w * R)) - (r_B : ZMod (w * R))),
               ((u.2.2.1 : ZMod (w * R)) - (r_B : ZMod (w * R))))
          let centerDist : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) → ℕ := fun u =>
            max (distNat u.1.1 r_B) (max (distNat u.2.1.1 r_B) (distNat u.2.2.1 r_B))
          ∃ (f_G : SpinConfig (Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1)) → ℝ),
            (∀ τ, |f_G τ| ≤ normInf G) ∧
            (∀ τ₁ τ₂, (∀ u, centerDist u ≤ r_A → τ₁ u = τ₂ u) → f_G τ₁ = f_G τ₂) ∧
            (∃ (Mdim : ℕ) (hMdim : 0 < Mdim) (S : TransferSpectrum Mdim hMdim) (lam : ℝ)
               (ξ : SpinConfig (TorusRow w w R) → ℝ),
               IsConcreteTorusSpectrum w w R (seq.β k) (seq.h k) S lam ξ ∧
               let T := torusTransferMatrix w w R (seq.β k) (seq.h k)
               let P := markovKernelOfPerron T lam ξ
               let π := stationaryLawOfPerron ξ
               expCyl k w G =
                 ∑ s : Fin N → SpinConfig (TorusRow w w R),
                   (π (s (Fin.ofNat N 0)) *
                     ∏ m : Fin (N - 1), P (s (Fin.ofNat N m.1)) (s (Fin.ofNat N (m.1 + 1)))) *
                   f_G (fun u => s (Fin.ofNat N (k_off + u.2.2.1))
                     (((u.1.1 : ZMod N) - (r_B : ZMod N)),
                      ((u.2.1.1 : ZMod N) - (r_B : ZMod N))))) ∧
            expCube k w G = M0.expect (fun σ => f_G (fun u => σ (emb0 u))) ∧
            (∃ (W1 W2 W3 : ℕ → ℕ)
               (hW1 : ∀ n, w ≤ W1 n) (hW2 : ∀ n, w ≤ W2 n) (hW3 : ∀ n, w ≤ W3 n),
               Filter.Tendsto
                 (fun n : ℕ =>
                   let hW1' : 1 ≤ W1 n := le_trans hw1 (hW1 n)
                   let hW2' : 1 ≤ W2 n := le_trans hw1 (hW2 n)
                   let hW3' : 1 ≤ W3 n := le_trans hw1 (hW3 n)
                   letI : NeZero (W1 n * R) := neZero_mul_of_ge hW1' (seq.R_ge_three k)
                   letI : NeZero (W2 n * R) := neZero_mul_of_ge hW2' (seq.R_ge_three k)
                   letI : NeZero (W3 n * R) := neZero_mul_of_ge hW3' (seq.R_ge_three k)
                   let Mn := torusBoxModel (W1 n) (W2 n) (W3 n) R hW1' hW2' hW3'
                     (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le
                   let embn : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) →
                       TorusBox (W1 n) (W2 n) (W3 n) R := fun u =>
                     (((u.1.1 : ZMod (W1 n * R)) - (r_B : ZMod (W1 n * R))),
                      ((u.2.1.1 : ZMod (W2 n * R)) - (r_B : ZMod (W2 n * R))),
                      ((u.2.2.1 : ZMod (W3 n * R)) - (r_B : ZMod (W3 n * R))))
                   Mn.expect (fun σ => f_G (fun u => σ (embn u))))
                 Filter.atTop (nhds (expBulk k G)))) :
    (∃ (C_patch : ℝ) (k0 w0 : ℕ), 0 < C_patch ∧
      (∀ k w : ℕ, k0 ≤ k → w0 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
        |expCyl k w G - expBulk k G| ≤
          C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40) * normInf G) ∧
      (∀ k w : ℕ, k0 ≤ k → w0 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
        |expCube k w G - expBulk k G| ≤
          C_patch * (w : ℝ) ^ 5 * Real.exp (-E.ν * (w : ℝ) / 40) * normInf G)) ∧
    (∃ C c : ℝ, ∃ k1 w1 : ℕ, 0 < C ∧ 0 < c ∧
      ∀ k w : ℕ, k1 ≤ k → w1 ≤ w → ∀ G : Obs, AdmissibleSpan w G →
        |expCyl k w G - expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * normInf G ∧
        |expCube k w G - expBulk k G| ≤ C * Real.exp (-c * (w : ℝ)) * normInf G) := by
  refine sec4_concentric_cubes_to_cylinder_bulk_compare_system_proof
    E M_bd hMbd Obs normInf normInf_nonneg AdmissibleSpan expCyl expCube expBulk
    k_loc w_loc h_local_concentric_dlr ?_
  intro k w hk hw G hG
  have hw100 : 100 ≤ w := le_trans (le_max_right w_loc 100) hw
  have hw1 : 1 ≤ w := Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 99) hw100)
  let R := seq.R k
  have : NeZero (w * R) := neZero_mul_of_ge hw1 (seq.R_ge_three k)
  obtain ⟨f_G, hf_bd, hf_loc, ⟨Mdim, hMdim, S, lam, ξ, hC, hexpCyl⟩, hexpCube,
    ⟨W1, W2, W3, hW1, hW2, hW3, htend⟩⟩ := h_obs_concrete k w hk hw G hG
  have hN_ge : 300 ≤ w * R := by have := seq.R_ge_three k; nlinarith
  have hrA_lt_rB : (7 * w * R) / 20 < (9 * w * R) / 20 := by
    have : 7 * (w * R) = 7 * w * R := by ring
    have : 9 * (w * R) = 9 * w * R := by ring
    omega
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
  let M0 := torusBoxModel w w w R hw1 hw1 hw1 (seq.R_ge_three k)
    (seq.β k) (seq.h k) (seq.β_pos k).le
  -- Discharge `lam_cyl` and `lam_cube` from Theorem 2 (single cut + `H = 1`)
  obtain ⟨lam_cyl, lam_cube, hcyl_nn, hcyl_sum, hcube_nn, hcube_sum, hcyl_cube⟩ :=
    torus_single_cut_cylinder_and_cube_boundary_average_proof
      w R hw100 (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k) S lam ξ hC
  have hf_lt : ∀ τ₁ τ₂, (∀ u, centerDist u < r_B → τ₁ u = τ₂ u) → f_G τ₁ = f_G τ₂ :=
    fun τ₁ τ₂ hEq => hf_loc τ₁ τ₂ fun u hu => hEq u (lt_of_le_of_lt hu hrA_lt_rB)
  -- Discharge `lam_bulk` from Section 4.2 Theorem 1 + closed-interval convex representation
  have hex_lam_n : ∀ n : ℕ,
      ∃ lam_n : SpinConfig B0 → ℝ,
        (∀ j, 0 ≤ lam_n j) ∧ (∑ j, lam_n j) = 1 ∧
        (let hW1' : 1 ≤ W1 n := le_trans hw1 (hW1 n)
         let hW2' : 1 ≤ W2 n := le_trans hw1 (hW2 n)
         let hW3' : 1 ≤ W3 n := le_trans hw1 (hW3 n)
         letI : NeZero (W1 n * R) := neZero_mul_of_ge hW1' (seq.R_ge_three k)
         letI : NeZero (W2 n * R) := neZero_mul_of_ge hW2' (seq.R_ge_three k)
         letI : NeZero (W3 n * R) := neZero_mul_of_ge hW3' (seq.R_ge_three k)
         let Mn := torusBoxModel (W1 n) (W2 n) (W3 n) R hW1' hW2' hW3'
           (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le
         let embn : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) →
             TorusBox (W1 n) (W2 n) (W3 n) R := fun u =>
           (((u.1.1 : ZMod (W1 n * R)) - (r_B : ZMod (W1 n * R))),
            ((u.2.1.1 : ZMod (W2 n * R)) - (r_B : ZMod (W2 n * R))),
            ((u.2.2.1 : ZMod (W3 n * R)) - (r_B : ZMod (W3 n * R))))
         Mn.expect (fun σ => f_G (fun u => σ (embn u)))) =
        ∑ j : SpinConfig B0, lam_n j * M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))) := by
    intro n
    have hgeo := sec4_concentric_cubes_torus_box_geometry_and_dlr_iso_proof
      w (W1 n) (W2 n) (W3 n) R hw100 (hW1 n) (hW2 n) (hW3 n) (seq.R_ge_three k)
      (seq.β k) (seq.h k) (seq.β_pos k).le
    rcases hgeo.2.2.2.2.2.2.2.2.2 with ⟨_, _, _, _, _, _, ⟨_, hrep⟩, _⟩
    have hfA : ∀ τ₁ τ₂,
        (∀ u : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1),
          let hW1' : 1 ≤ W1 n := le_trans hw1 (hW1 n)
          let hW2' : 1 ≤ W2 n := le_trans hw1 (hW2 n)
          let hW3' : 1 ≤ W3 n := le_trans hw1 (hW3 n)
          letI : NeZero (W1 n * R) := neZero_mul_of_ge hW1' (seq.R_ge_three k)
          letI : NeZero (W2 n * R) := neZero_mul_of_ge hW2' (seq.R_ge_three k)
          letI : NeZero (W3 n * R) := neZero_mul_of_ge hW3' (seq.R_ge_three k)
          let embn : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) →
              TorusBox (W1 n) (W2 n) (W3 n) R := fun v =>
            (((v.1.1 : ZMod (W1 n * R)) - (r_B : ZMod (W1 n * R))),
             ((v.2.1.1 : ZMod (W2 n * R)) - (r_B : ZMod (W2 n * R))),
             ((v.2.2.1 : ZMod (W3 n * R)) - (r_B : ZMod (W3 n * R))))
          embn u ∈ (Finset.univ.filter (fun v => centerDist v ≤ r_A)).image embn →
          τ₁ u = τ₂ u) → f_G τ₁ = f_G τ₂ := by
      intro τ₁ τ₂ hEq
      refine hf_loc τ₁ τ₂ fun u hu => ?_
      exact hEq u (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
    exact (hrep f_G hfA).2
  choose lam_seq hlam_nn hlam_sum hlam_eq using hex_lam_n
  have htend_conv : Filter.Tendsto
      (fun n => ∑ j : SpinConfig B0,
        lam_seq n j * M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u))))
      Filter.atTop (nhds (expBulk k G)) := by
    have hfun : (fun n => ∑ j : SpinConfig B0,
        lam_seq n j * M0.condExpect B0 j (fun σ => f_G (fun u => σ (emb0 u)))) =
        (fun n : ℕ =>
          let hW1' : 1 ≤ W1 n := le_trans hw1 (hW1 n)
          let hW2' : 1 ≤ W2 n := le_trans hw1 (hW2 n)
          let hW3' : 1 ≤ W3 n := le_trans hw1 (hW3 n)
          letI : NeZero (W1 n * R) := neZero_mul_of_ge hW1' (seq.R_ge_three k)
          letI : NeZero (W2 n * R) := neZero_mul_of_ge hW2' (seq.R_ge_three k)
          letI : NeZero (W3 n * R) := neZero_mul_of_ge hW3' (seq.R_ge_three k)
          let Mn := torusBoxModel (W1 n) (W2 n) (W3 n) R hW1' hW2' hW3'
            (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le
          let embn : Fin (2 * r_B + 1) × Fin (2 * r_B + 1) × Fin (2 * r_B + 1) →
              TorusBox (W1 n) (W2 n) (W3 n) R := fun u =>
            (((u.1.1 : ZMod (W1 n * R)) - (r_B : ZMod (W1 n * R))),
             ((u.2.1.1 : ZMod (W2 n * R)) - (r_B : ZMod (W2 n * R))),
             ((u.2.2.1 : ZMod (W3 n * R)) - (r_B : ZMod (W3 n * R))))
          Mn.expect (fun σ => f_G (fun u => σ (embn u)))) := by
      funext n; exact (hlam_eq n).symm
    rw [hfun]
    exact htend
  obtain ⟨lam_bulk, hbulk_nn, hbulk_sum, hbulk_eq⟩ :=
    convex_comb_of_tendsto_convex_comb_w9 _ (expBulk k G) lam_seq hlam_nn hlam_sum htend_conv
  have hcc := hcyl_cube f_G hf_lt
  exact ⟨f_G, lam_cyl, lam_cube, lam_bulk, hf_bd, hf_loc, hcyl_nn, hcyl_sum, hcube_nn, hcube_sum,
    hbulk_nn, hbulk_sum, hexpCyl.trans hcc.1, hexpCube.trans hcc.2, hbulk_eq⟩

end IsingStableParticles.Proofs
