-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs
public import IsingStableParticles.Proofs.FiniteIsing
public import IsingStableParticles.Proofs.TorusTransfer
public import IsingStableParticles.Proofs.Wave2FiniteIsingBridge

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators Matrix

/-! ### Part 1: Finite-Ising Patch Martingale Revelation & Bayes Pin Bound (P786–804) -/

/-- Exact partition of `pinConfigs S τ` by the spins on an additional disjoint set `B`:
every `σ ∈ pinConfigs S τ` restricts uniquely to `τB : SpinConfig B` giving `σ ∈ pinConfigs (B ∪ S) (combineSpinConfig τB τ)`. -/
private lemma sum_pinConfigs_split {V : Type*} [Fintype V] [DecidableEq V]
    (B S : Finset V) (hBS : Disjoint B S) (τ : SpinConfig S) (g : SpinConfig V → ℝ) :
    (∑ σ ∈ pinConfigs S τ, g σ) =
      ∑ τB : SpinConfig B, ∑ σ ∈ pinConfigs (B ∪ S) (combineSpinConfig τB τ), g σ := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := pinConfigs S τ) (t := Finset.univ)
    (g := fun σ => (fun v : B => σ v.1)) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun τB _ => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [Finset.mem_filter, pinConfigs, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hS, hB⟩ ⟨v, hv⟩
    dsimp [combineSpinConfig]
    by_cases hvB : v ∈ B
    · simp only [hvB, ↓reduceDIte]
      exact congrFun hB ⟨v, hvB⟩
    · simp only [hvB, ↓reduceDIte]
      exact hS ⟨v, (Finset.mem_union.mp hv).resolve_left hvB⟩
  · intro hBS_eq
    refine ⟨fun ⟨v, hvS⟩ => ?_, funext fun ⟨v, hvB⟩ => ?_⟩
    · have hvB : v ∉ B := Finset.disjoint_right.mp hBS hvS
      have := hBS_eq ⟨v, Finset.mem_union_right B hvS⟩
      dsimp [combineSpinConfig] at this
      simpa [hvB] using this
    · have := hBS_eq ⟨v, Finset.mem_union_left S hvB⟩
      dsimp [combineSpinConfig] at this
      simpa [hvB] using this

/-- Partition of `Finset.univ : Finset (SpinConfig V)` by restriction to any subset `S : Finset V`. -/
private lemma sum_univ_by_pin {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (g : SpinConfig V → ℝ) :
    (∑ σ : SpinConfig V, g σ) = ∑ τ : SpinConfig S, ∑ σ ∈ pinConfigs S τ, g σ := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun σ => (fun v : S => σ v.1)) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [Finset.mem_filter, pinConfigs, Finset.mem_univ, true_and]
  constructor
  · intro h v; exact congrFun h v
  · intro h; funext v; exact h v

/-- Positivity of the unnormalized weight sum over `pinConfigs S τ`. -/
private lemma pin_weight_pos {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S : Finset V) (τ : SpinConfig S) :
    0 < ∑ σ ∈ pinConfigs S τ, M.weight σ := by
  refine Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) ?_
  refine ⟨fun v => if hv : v ∈ S then τ ⟨v, hv⟩ else false, ?_⟩
  rw [pinConfigs, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, fun v => by simp [v.2]⟩

/-- Conditional expectation on the empty set equals the unconditional expectation `M.expect F`. -/
private lemma condExpect_empty {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (F : SpinConfig V → ℝ) (τ : SpinConfig (∅ : Finset V)) :
    M.condExpect ∅ τ F = M.expect F := by
  have huniv : pinConfigs (∅ : Finset V) τ = Finset.univ := by
    ext σ; simp [pinConfigs]
  unfold FiniteIsingModel.condExpect FiniteIsingModel.expect FiniteIsingModel.prob
    FiniteIsingModel.partFn
  rw [huniv, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => by ring

/-- Tower property for a function `G` depending only on `S`:
`M.expect (fun σ => G σ * F σ) = M.expect (fun σ => G σ * M.condExpect S (fun v => σ v.1) F)`. -/
private lemma expect_mul_condExpect_of_loc {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (S : Finset V) (G F : SpinConfig V → ℝ)
    (hG_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ S, σ₁ v = σ₂ v) → G σ₁ = G σ₂) :
    M.expect (fun σ => G σ * F σ) =
      M.expect (fun σ => G σ * M.condExpect S (fun v => σ v.1) F) := by
  unfold FiniteIsingModel.expect FiniteIsingModel.prob
  rw [sum_univ_by_pin S, sum_univ_by_pin S]
  refine Finset.sum_congr rfl fun τ _ => ?_
  let σ0 : SpinConfig V := fun v => if hv : v ∈ S then τ ⟨v, hv⟩ else false
  have hG_const : ∀ σ ∈ pinConfigs S τ, G σ = G σ0 := fun σ hσ =>
    hG_loc σ σ0 fun v hv => by
      have := (Finset.mem_filter.mp hσ).2 ⟨v, hv⟩
      simpa [σ0, hv] using this
  have hτ_const : ∀ σ ∈ pinConfigs S τ, (fun v : S => σ v.1) = τ := fun σ hσ => by
    funext v; exact (Finset.mem_filter.mp hσ).2 v
  have hZpos : 0 < ∑ σ ∈ pinConfigs S τ, M.weight σ := pin_weight_pos M S τ
  have hMpos : 0 < M.partFn := Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) Finset.univ_nonempty
  have hL : (∑ σ ∈ pinConfigs S τ, M.weight σ / M.partFn * (G σ * F σ)) =
      (G σ0 / M.partFn) * ∑ σ ∈ pinConfigs S τ, M.weight σ * F σ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => by rw [hG_const σ hσ]; ring
  have hR : (∑ σ ∈ pinConfigs S τ, M.weight σ / M.partFn * (G σ * M.condExpect S (fun v => σ v.1) F)) =
      (G σ0 / M.partFn) * ((∑ σ ∈ pinConfigs S τ, M.weight σ) * M.condExpect S τ F) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => by rw [hG_const σ hσ, hτ_const σ hσ]; ring
  rw [hL, hR]
  unfold FiniteIsingModel.condExpect
  rw [mul_div_cancel₀ _ hZpos.ne']

/-- Stepwise conditional oscillation bound: for disjoint `B, S : Finset V`, monotone `F`, and any
configuration `σ`, the jump `|E[F | B ∪ S](σ) - E[F | S](σ)|` is bounded by the conditional pin
oscillation `M.condPinOsc F B S (σ|_S)`. -/
private lemma abs_condExpect_union_sub_le_condPinOsc {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (F : SpinConfig V → ℝ) (hF_mono : Monotone F)
    (B S : Finset V) (hBS : Disjoint B S) (σ : SpinConfig V) :
    |M.condExpect (B ∪ S) (fun v => σ v.1) F - M.condExpect S (fun v => σ v.1) F| ≤
      M.condPinOsc F B S (fun v => σ v.1) := by
  let τS : SpinConfig S := fun v => σ v.1
  let extPin : Bool → SpinConfig (B ∪ S : Finset V) := fun e v =>
    if hv : v.1 ∈ S then τS ⟨v.1, hv⟩ else e
  let lo : ℝ := M.condExpect (B ∪ S) (extPin false) F
  let hi : ℝ := M.condExpect (B ∪ S) (extPin true) F
  have hbound_tau : ∀ τB : SpinConfig B,
      lo ≤ M.condExpect (B ∪ S) (combineSpinConfig τB τS) F ∧
      M.condExpect (B ∪ S) (combineSpinConfig τB τS) F ≤ hi := by
    intro τB
    constructor
    · refine condExpect_monotone_in_pin M F hF_mono (B ∪ S) (extPin false) (combineSpinConfig τB τS) fun v => ?_
      dsimp [extPin, combineSpinConfig]
      by_cases hvS : v.1 ∈ S
      · have hvB : v.1 ∉ B := Finset.disjoint_right.mp hBS hvS
        simp [hvS, hvB]
      · have hvB : v.1 ∈ B := (Finset.mem_union.mp v.2).resolve_right hvS
        simp [hvS, hvB]
    · refine condExpect_monotone_in_pin M F hF_mono (B ∪ S) (combineSpinConfig τB τS) (extPin true) fun v => ?_
      dsimp [extPin, combineSpinConfig]
      by_cases hvS : v.1 ∈ S
      · have hvB : v.1 ∉ B := Finset.disjoint_right.mp hBS hvS
        simp [hvS, hvB]
      · have hvB : v.1 ∈ B := (Finset.mem_union.mp v.2).resolve_right hvS
        simp [hvS, hvB]
  -- Pointwise `(fun v : B ∪ S => σ v.1) = combineSpinConfig (fun v : B => σ v.1) τS`
  have hcur_eq : (fun v : (B ∪ S : Finset V) => σ v.1) =
      combineSpinConfig (fun v : B => σ v.1) τS := by
    funext ⟨v, hv⟩
    dsimp [combineSpinConfig, τS]
    by_cases hvB : v ∈ B <;> simp [hvB]
  have hcur : lo ≤ M.condExpect (B ∪ S) (fun v => σ v.1) F ∧
      M.condExpect (B ∪ S) (fun v => σ v.1) F ≤ hi := by
    rw [hcur_eq]; exact hbound_tau (fun v => σ v.1)
  -- `M.condExpect S τS F` is a convex combination of `M.condExpect (B ∪ S) (combineSpinConfig τB τS) F`
  have hZpos : 0 < ∑ σ' ∈ pinConfigs S τS, M.weight σ' := pin_weight_pos M S τS
  have havg_lo : lo ≤ M.condExpect S τS F := by
    unfold FiniteIsingModel.condExpect
    rw [le_div_iff₀ hZpos]
    rw [sum_pinConfigs_split B S hBS τS (fun σ' => M.weight σ' * F σ'),
        sum_pinConfigs_split B S hBS τS M.weight, Finset.mul_sum]
    refine Finset.sum_le_sum fun τB _ => ?_
    have hZsub : 0 < ∑ σ' ∈ pinConfigs (B ∪ S) (combineSpinConfig τB τS), M.weight σ' :=
      pin_weight_pos M (B ∪ S) _
    have h1 := (hbound_tau τB).1
    unfold FiniteIsingModel.condExpect at h1
    exact (le_div_iff₀ hZsub).mp h1
  have havg_hi : M.condExpect S τS F ≤ hi := by
    unfold FiniteIsingModel.condExpect
    rw [div_le_iff₀ hZpos]
    rw [sum_pinConfigs_split B S hBS τS (fun σ' => M.weight σ' * F σ'),
        sum_pinConfigs_split B S hBS τS M.weight, Finset.mul_sum]
    refine Finset.sum_le_sum fun τB _ => ?_
    have hZsub : 0 < ∑ σ' ∈ pinConfigs (B ∪ S) (combineSpinConfig τB τS), M.weight σ' :=
      pin_weight_pos M (B ∪ S) _
    have h1 := (hbound_tau τB).2
    unfold FiniteIsingModel.condExpect at h1
    exact (div_le_iff₀ hZsub).mp h1
  have hosc_eq : M.condPinOsc F B S τS = hi - lo := rfl
  rw [hosc_eq, abs_le]
  constructor <;> linarith [hcur.1, hcur.2, havg_lo, havg_hi]

/-- Exact finite-Ising patch-revelation covariance bound (P786–804, Steps 1–2):
for ANY `FiniteIsingModel V`, ANY `p` pairwise-disjoint patches `U : Fin p → Finset V`, ANY
observable `G` depending only on `⋃_j U j` with `|G σ| ≤ 1`, and ANY monotone observable `F`,
revealing the patches sequentially `H_k = E[F | U_0 ∪ ... ∪ U_{k-1}]` and applying the finite
ferromagnetic pin inequality (`finite_ising_pin_inequality_proof`) at each step proves:
`|M.cov G F| ≤ ∑ j : Fin p, M.pinOsc F (U j)` (with NO centering assumption on `F`!). -/
theorem finite_ising_patch_martingale_cov_le_sum_pinOsc {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) {p : ℕ} (U : Fin p → Finset V)
    (hU_disj : ∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j))
    (G F : SpinConfig V → ℝ)
    (hG_loc : ∀ σ₁ σ₂ : SpinConfig V,
      (∀ v ∈ Finset.univ.biUnion U, σ₁ v = σ₂ v) → G σ₁ = G σ₂)
    (hG_bd : ∀ σ : SpinConfig V, |G σ| ≤ 1)
    (hF_mono : Monotone F) :
    |M.cov G F| ≤ ∑ j : Fin p, M.pinOsc F (U j) := by
  let Pref : ℕ → Finset V := fun k =>
    (Finset.univ.filter (fun j : Fin p => j.1 < k)).biUnion U
  have hPref0 : Pref 0 = ∅ := by
    ext v; simp [Pref]
  have hPrefp : Pref p = Finset.univ.biUnion U := by
    ext v; simp [Pref]
  have hPref_succ : ∀ j : Fin p, Pref (j.1 + 1) = U j ∪ Pref j.1 := by
    intro j
    ext v
    simp only [Pref, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · rintro ⟨i, hi, hv⟩
      by_cases hij : i = j
      · left; exact hij ▸ hv
      · right; refine ⟨i, ?_, hv⟩
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        omega
    · rintro (hv | ⟨i, hi, hv⟩)
      · exact ⟨j, by omega, hv⟩
      · exact ⟨i, by omega, hv⟩
  have hPref_disj : ∀ j : Fin p, Disjoint (U j) (Pref j.1) := by
    intro j
    rw [Finset.disjoint_biUnion_right]
    intro i hi
    have hlt : i.1 < j.1 := (Finset.mem_filter.mp hi).2
    exact hU_disj j i (fun h => by subst h; omega)
  let H : ℕ → SpinConfig V → ℝ := fun k σ => M.condExpect (Pref k) (fun v => σ v.1) F
  have hH0 : ∀ σ, H 0 σ = M.expect F := fun σ => by
    dsimp [H]
    have hcast : ∀ (S : Finset V) (hS : S = ∅) (τ : SpinConfig S), M.condExpect S τ F = M.expect F := by
      intro S hS τ; subst hS; exact condExpect_empty M F τ
    exact hcast (Pref 0) hPref0 _
  -- Step 1: `M.cov G F = M.expect (fun σ => G σ * (H p σ - H 0 σ))`
  have hcov_eq : M.cov G F = M.expect (fun σ => G σ * (H p σ - H 0 σ)) := by
    unfold FiniteIsingModel.cov
    have h1 : M.expect (fun σ => G σ * F σ) = M.expect (fun σ => G σ * H p σ) := by
      have hG_loc' : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ Pref p, σ₁ v = σ₂ v) → G σ₁ = G σ₂ := by
        rw [hPrefp]; exact hG_loc
      exact expect_mul_condExpect_of_loc M (Pref p) G F hG_loc'
    have h2 : M.expect (fun σ => G σ * (H p σ - H 0 σ)) =
        M.expect (fun σ => G σ * H p σ) - M.expect G * M.expect F := by
      change (∑ σ, M.prob σ * (G σ * (H p σ - H 0 σ))) =
        (∑ σ, M.prob σ * (G σ * H p σ)) - (∑ σ, M.prob σ * G σ) * M.expect F
      simp_rw [hH0, mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => by ring
    linarith
  -- Step 2: Telescoping `H p σ - H 0 σ = ∑ j : Fin p, (H (j+1) σ - H j σ)`
  have htel : ∀ σ : SpinConfig V, H p σ - H 0 σ = ∑ j : Fin p, (H (j.1 + 1) σ - H j.1 σ) := by
    intro σ
    rw [Fin.sum_univ_eq_sum_range (fun k => H (k + 1) σ - H k σ) p]
    exact (Finset.sum_range_sub (fun k => H k σ) p).symm
  -- Step 3: For each step `j`, `M.expect |H (j+1) - H j| ≤ M.pinOsc F (U j)` via `finite_ising_pin_inequality_proof`
  have hstep_le : ∀ j : Fin p,
      M.expect (fun σ => |H (j.1 + 1) σ - H j.1 σ|) ≤ M.pinOsc F (U j) := by
    intro j
    have hpt : ∀ σ : SpinConfig V,
        |H (j.1 + 1) σ - H j.1 σ| ≤ M.condPinOsc F (U j) (Pref j.1) (fun v => σ v.1) := by
      intro σ
      have hHsucc : H (j.1 + 1) σ = M.condExpect (U j ∪ Pref j.1) (fun v => σ v.1) F := by
        dsimp [H]
        have hrew : ∀ (S₁ S₂ : Finset V) (hEq : S₁ = S₂),
            M.condExpect S₁ (fun v => σ v.1) F = M.condExpect S₂ (fun v => σ v.1) F := by
          intro S₁ S₂ hEq; subst hEq; rfl
        exact hrew _ _ (hPref_succ j)
      rw [hHsucc]
      exact abs_condExpect_union_sub_le_condPinOsc M F hF_mono (U j) (Pref j.1) (hPref_disj j) σ
    have havg : M.expect (fun σ => M.condPinOsc F (U j) (Pref j.1) (fun v => σ v.1)) =
        ∑ τ : SpinConfig (Pref j.1),
          (∑ σ ∈ pinConfigs (Pref j.1) τ, M.prob σ) * M.condPinOsc F (U j) (Pref j.1) τ := by
      unfold FiniteIsingModel.expect
      rw [sum_univ_by_pin (Pref j.1)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hτ : (fun v : Pref j.1 => σ v.1) = τ := by
        funext v; exact (Finset.mem_filter.mp hσ).2 v
      dsimp only; rw [hτ]
    calc M.expect (fun σ => |H (j.1 + 1) σ - H j.1 σ|)
        ≤ M.expect (fun σ => M.condPinOsc F (U j) (Pref j.1) (fun v => σ v.1)) := by
          unfold FiniteIsingModel.expect
          exact Finset.sum_le_sum fun σ _ =>
            mul_le_mul_of_nonneg_left (hpt σ) (finiteIsing_prob_pos M σ).le
      _ = ∑ τ : SpinConfig (Pref j.1),
            (∑ σ ∈ pinConfigs (Pref j.1) τ, M.prob σ) * M.condPinOsc F (U j) (Pref j.1) τ := havg
      _ ≤ M.pinOsc F (U j) :=
          finite_ising_pin_inequality_proof M F hF_mono (U j) (Pref j.1) (hPref_disj j)
  -- Combine Steps 1, 2, 3
  rw [hcov_eq]
  unfold FiniteIsingModel.expect
  calc |∑ σ : SpinConfig V, M.prob σ * (G σ * (H p σ - H 0 σ))|
      ≤ ∑ σ : SpinConfig V, |M.prob σ * (G σ * (H p σ - H 0 σ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ : SpinConfig V, M.prob σ * (∑ j : Fin p, |H (j.1 + 1) σ - H j.1 σ|) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul, abs_mul, abs_of_pos (finiteIsing_prob_pos M σ)]
        refine mul_le_mul_of_nonneg_left ?_ (finiteIsing_prob_pos M σ).le
        calc |G σ| * |H p σ - H 0 σ|
            ≤ 1 * |H p σ - H 0 σ| := mul_le_mul_of_nonneg_right (hG_bd σ) (abs_nonneg _)
          _ = |∑ j : Fin p, (H (j.1 + 1) σ - H j.1 σ)| := by rw [one_mul, htel σ]
          _ ≤ ∑ j : Fin p, |H (j.1 + 1) σ - H j.1 σ| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin p, M.expect (fun σ => |H (j.1 + 1) σ - H j.1 σ|) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        rfl
    _ ≤ ∑ j : Fin p, M.pinOsc F (U j) := Finset.sum_le_sum fun j _ => hstep_le j

/-- Exact Bayes formula for the pin oscillation `M.pinOsc F U` of a `Y`-local observable `F`
(Lemma 4.4, P792–804):
if `U, Y : Finset V` are disjoint, `F` depends only on `Y`, and for both constant signs
`e ∈ {true, false}` and every `y : SpinConfig Y` the conditional probability ratio
`r_e(y) = P(σ_U ≡ e | σ_Y = y) / P(σ_U ≡ e)` satisfies `|r_e(y) - 1| ≤ η`, then:
`M.pinOsc F U ≤ 2 * η * M.expect (fun σ => |F σ|)` (NO centering assumption on `F`!). -/
theorem finite_ising_pinOsc_le_bayes_ratio {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (U Y : Finset V) (hUY : Disjoint U Y)
    (F : SpinConfig V → ℝ)
    (hF_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ Y, σ₁ v = σ₂ v) → F σ₁ = F σ₂)
    (η : ℝ) (_hη : 0 ≤ η)
    (hratio : ∀ (e : Bool) (y : SpinConfig Y),
      |(M.jointMarginalProb U Y (fun _ => e) y /
          ((∑ σ ∈ pinConfigs Y y, M.prob σ) * (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ))) - 1| ≤ η) :
    M.pinOsc F U ≤ 2 * η * M.expect (fun σ => |F σ|) := by
  have hMpos : 0 < M.partFn := Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) Finset.univ_nonempty
  have hpU_pos : ∀ e : Bool, 0 < ∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ := fun e => by
    unfold FiniteIsingModel.prob
    rw [← Finset.sum_div]
    exact div_pos (pin_weight_pos M U _) hMpos
  have hpY_pos : ∀ y : SpinConfig Y, 0 < ∑ σ ∈ pinConfigs Y y, M.prob σ := fun y => by
    unfold FiniteIsingModel.prob
    rw [← Finset.sum_div]
    exact div_pos (pin_weight_pos M Y y) hMpos
  let fY : SpinConfig Y → ℝ := fun y => F (fun v => if hv : v ∈ Y then y ⟨v, hv⟩ else false)
  have hF_eq : ∀ (y : SpinConfig Y) (σ : SpinConfig V), σ ∈ pinConfigs Y y → F σ = fY y := by
    intro y σ hσ
    exact hF_loc σ _ fun v hv => by
      have := (Finset.mem_filter.mp hσ).2 ⟨v, hv⟩
      simpa [hv] using this
  have hjoint_eq : ∀ (e : Bool) (y : SpinConfig Y),
      M.jointMarginalProb U Y (fun _ => e) y =
        ∑ σ ∈ pinConfigs (U ∪ Y) (combineSpinConfig (fun _ => e) y), M.prob σ := by
    intro e y
    unfold FiniteIsingModel.jointMarginalProb
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext σ
    simp only [Finset.mem_filter, pinConfigs, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hU, hY⟩ ⟨v, hv⟩
      dsimp [combineSpinConfig]
      by_cases hvU : v ∈ U
      · simp only [hvU, ↓reduceDIte]; exact hU ⟨v, hvU⟩
      · simp only [hvU, ↓reduceDIte]
        exact hY ⟨v, (Finset.mem_union.mp hv).resolve_left hvU⟩
    · intro hUY_eq
      refine ⟨fun ⟨v, hvU⟩ => ?_, fun ⟨v, hvY⟩ => ?_⟩
      · have := hUY_eq ⟨v, Finset.mem_union_left Y hvU⟩
        dsimp [combineSpinConfig] at this; simpa [hvU] using this
      · have hvU : v ∉ U := Finset.disjoint_right.mp hUY hvY
        have := hUY_eq ⟨v, Finset.mem_union_right U hvY⟩
        dsimp [combineSpinConfig] at this; simpa [hvU] using this
  have hEabs : M.expect (fun σ => |F σ|) = ∑ y : SpinConfig Y, (∑ σ ∈ pinConfigs Y y, M.prob σ) * |fY y| := by
    unfold FiniteIsingModel.expect
    rw [sum_univ_by_pin Y]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => by dsimp only; rw [hF_eq y σ hσ]
  have hEF : M.expect F = ∑ y : SpinConfig Y, (∑ σ ∈ pinConfigs Y y, M.prob σ) * fY y := by
    unfold FiniteIsingModel.expect
    rw [sum_univ_by_pin Y]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ => by rw [hF_eq y σ hσ]
  -- For each sign `e`, `|M.condExpect U (fun _ => e) F - M.expect F| ≤ η * M.expect |F|`
  have hsign : ∀ e : Bool, |M.condExpect U (fun _ => e) F - M.expect F| ≤ η * M.expect (fun σ => |F σ|) := by
    intro e
    have hcond_eq : M.condExpect U (fun _ => e) F =
        ∑ y : SpinConfig Y,
          (M.jointMarginalProb U Y (fun _ => e) y / (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ)) * fY y := by
      unfold FiniteIsingModel.condExpect
      have hdiv_num : (∑ σ ∈ pinConfigs U (fun _ => e), M.weight σ * F σ) /
            (∑ σ ∈ pinConfigs U (fun _ => e), M.weight σ) =
          (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ * F σ) /
            (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ) := by
        unfold FiniteIsingModel.prob
        have h1 : (∑ σ ∈ pinConfigs U (fun _ => e), M.weight σ / M.partFn * F σ) =
            (∑ σ ∈ pinConfigs U (fun _ => e), M.weight σ * F σ) / M.partFn := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => by ring
        have h2 : (∑ σ ∈ pinConfigs U (fun _ => e), M.weight σ / M.partFn) =
            (∑ σ ∈ pinConfigs U (fun _ => e), M.weight σ) / M.partFn := (Finset.sum_div _ _ _).symm
        rw [h1, h2, div_div_div_cancel_right₀ hMpos.ne']
      rw [hdiv_num, sum_pinConfigs_split Y U hUY.symm (fun _ => e) (fun σ => M.prob σ * F σ), Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hswap : pinConfigs (Y ∪ U) (combineSpinConfig y (fun _ => e)) =
          pinConfigs (U ∪ Y) (combineSpinConfig (fun _ => e) y) := by
        ext σ
        simp only [pinConfigs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h ⟨v, hv⟩
          have hv' : v ∈ Y ∪ U := Finset.union_comm U Y ▸ hv
          have := h ⟨v, hv'⟩
          dsimp [combineSpinConfig] at this ⊢
          by_cases hvU : v ∈ U
          · have hvY : v ∉ Y := Finset.disjoint_left.mp hUY hvU
            simpa [hvU, hvY] using this
          · have hvY : v ∈ Y := (Finset.mem_union.mp hv).resolve_left hvU
            simpa [hvU, hvY] using this
        · intro h ⟨v, hv⟩
          have hv' : v ∈ U ∪ Y := Finset.union_comm Y U ▸ hv
          have := h ⟨v, hv'⟩
          dsimp [combineSpinConfig] at this ⊢
          by_cases hvY : v ∈ Y
          · have hvU : v ∉ U := Finset.disjoint_right.mp hUY hvY
            simpa [hvU, hvY] using this
          · have hvU : v ∈ U := (Finset.mem_union.mp hv).resolve_left hvY
            simpa [hvU, hvY] using this
      have hconst : (∑ σ ∈ pinConfigs (U ∪ Y) (combineSpinConfig (fun _ => e) y), M.prob σ * F σ) =
          ∑ σ ∈ pinConfigs (U ∪ Y) (combineSpinConfig (fun _ => e) y), M.prob σ * fY y := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hYmem : σ ∈ pinConfigs Y y := by
          rw [pinConfigs, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun ⟨v, hvY⟩ => ?_⟩
          have hvU : v ∉ U := Finset.disjoint_right.mp hUY hvY
          have := (Finset.mem_filter.mp hσ).2 ⟨v, Finset.mem_union_right U hvY⟩
          dsimp [combineSpinConfig] at this
          simpa [hvU] using this
        rw [hF_eq y σ hYmem]
      rw [hswap, hconst, ← Finset.sum_mul, ← hjoint_eq e y, mul_div_right_comm]
    rw [hcond_eq, hEF, ← Finset.sum_sub_distrib, hEabs, Finset.mul_sum]
    calc |∑ y : SpinConfig Y,
            ((M.jointMarginalProb U Y (fun _ => e) y / (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ)) * fY y -
             (∑ σ ∈ pinConfigs Y y, M.prob σ) * fY y)|
        ≤ ∑ y : SpinConfig Y,
            |(M.jointMarginalProb U Y (fun _ => e) y / (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ)) * fY y -
             (∑ σ ∈ pinConfigs Y y, M.prob σ) * fY y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : SpinConfig Y, η * ((∑ σ ∈ pinConfigs Y y, M.prob σ) * |fY y|) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hpY := hpY_pos y
          have hpU := hpU_pos e
          have hrew : (M.jointMarginalProb U Y (fun _ => e) y / (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ)) * fY y -
              (∑ σ ∈ pinConfigs Y y, M.prob σ) * fY y =
              ((M.jointMarginalProb U Y (fun _ => e) y /
                ((∑ σ ∈ pinConfigs Y y, M.prob σ) * (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ))) - 1) *
              ((∑ σ ∈ pinConfigs Y y, M.prob σ) * fY y) := by
            field_simp [hpY.ne', hpU.ne']
          rw [hrew, abs_mul, abs_mul, abs_of_pos hpY]
          exact mul_le_mul_of_nonneg_right (hratio e y) (mul_nonneg hpY.le (abs_nonneg _))
  unfold FiniteIsingModel.pinOsc
  have h1 := hsign true
  have h2 := hsign false
  have htri : M.condExpect U (fun _ => true) F - M.condExpect U (fun _ => false) F =
      (M.condExpect U (fun _ => true) F - M.expect F) - (M.condExpect U (fun _ => false) F - M.expect F) := by ring
  rw [htri]
  have habs := le_trans (le_abs_self _)
    (abs_sub (M.condExpect U (fun _ => true) F - M.expect F)
             (M.condExpect U (fun _ => false) F - M.expect F))
  linarith

/-! ### Part 2: Exact Cyclic Two-Row Joint Marginal & Perron Limit on `TorusBox` -/

/-- Exact matrix-power spectral decomposition from `IsConcreteTorusSpectrum`:
`(T ^ K) s s' = ∑ r : Fin M, (lam * exp (-S.E r / R)) ^ K * v r s * v r s'`. -/
lemma concrete_transfer_pow_entry (w1 w2 R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)]
    (β h : ℝ) {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ)
    (hC : IsConcreteTorusSpectrum w1 w2 R β h S lam ξ) :
    ∃ v : Fin M → SpinConfig (TorusRow w1 w2 R) → ℝ,
      v ⟨0, hM⟩ = ξ ∧
      ∀ (K : ℕ) (s s' : SpinConfig (TorusRow w1 w2 R)),
        ((torusTransferMatrix w1 w2 R β h) ^ K) s s' =
          ∑ r : Fin M, (lam * Real.exp (-S.E r / (R : ℝ))) ^ K * v r s * v r s' := by
  let Λ := TorusRow w1 w2 R
  let T := torusTransferMatrix w1 w2 R β h
  obtain ⟨v, hv0, hv_orth, hv_eig⟩ := hC.exists_eigenbasis
  let U : Matrix (SpinConfig Λ) (Fin M) ℝ := Matrix.of (fun s i => v i s)
  have hUtU : Uᵀ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, U, Matrix.of_apply]
    exact hv_orth i j
  -- Prove `U * Uᵀ = 1` via finite-dimensional linear-map injectivity
  have hUUt : U * Uᵀ = 1 := by
    let eqM : SpinConfig Λ ≃ Fin M := (Fintype.equivFin (SpinConfig Λ)).trans (finCongr hC.dim_eq.symm)
    let U' : Matrix (Fin M) (Fin M) ℝ := Matrix.of (fun a b => v b (eqM.symm a))
    have h1 : U'ᵀ * U' = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply, U', Matrix.of_apply]
      rw [Fintype.sum_equiv eqM.symm _ (fun s => v i s * v j s) (fun _ => rfl)]
      exact hv_orth i j
    have h2 : U' * U'ᵀ = 1 := by
      let f : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) := Matrix.mulVecLin U'
      let g : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ) := Matrix.mulVecLin U'ᵀ
      have hgf : ∀ x : Fin M → ℝ, g (f x) = x := fun x => by
        change U'ᵀ *ᵥ (U' *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      have hsurj : Function.Surjective f :=
        LinearMap.injective_iff_surjective.mp (fun x y hxy => by
          have := congrArg g hxy; rwa [hgf x, hgf y] at this)
      have hfg : ∀ y : Fin M → ℝ, (U' * U'ᵀ) *ᵥ y = y := fun y => by
        obtain ⟨x, rfl⟩ := hsurj y
        change (U' * U'ᵀ) *ᵥ (U' *ᵥ x) = U' *ᵥ x
        rw [← Matrix.mulVec_mulVec, show U'ᵀ *ᵥ (U' *ᵥ x) = x from hgf x]
      ext a b
      have hcol := congrFun (hfg (Pi.single b 1)) a
      rw [Matrix.mulVec, dotProduct] at hcol
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hcol
      rw [Matrix.one_apply]; simpa [eq_comm] using hcol
    ext s s'
    have h2' := congrFun (congrFun h2 (eqM s)) (eqM s')
    rw [Matrix.mul_apply, Matrix.one_apply] at h2' ⊢
    simp only [Matrix.transpose_apply, U', Matrix.of_apply, Equiv.symm_apply_apply,
      eqM.injective.eq_iff] at h2' ⊢
    exact h2'
  let D : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal (fun i => lam * Real.exp (-S.E i / (R : ℝ)))
  have hTU : T * U = U * D := by
    ext s i
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [U, Matrix.of_apply]
    have hi := congrFun (hv_eig i) s
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, mul_comm] using hi
  have hT_eq : T = U * D * Uᵀ := by
    calc T = T * (U * Uᵀ) := by rw [hUUt, Matrix.mul_one]
      _ = (T * U) * Uᵀ := (Matrix.mul_assoc T U Uᵀ).symm
      _ = U * D * Uᵀ := by rw [hTU]
  have hTK : ∀ K : ℕ, T ^ K = U * (D ^ K) * Uᵀ := fun K => by
    induction K with
    | zero => simp [hUUt]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hT_eq]
      calc (U * D ^ k * Uᵀ) * (U * D * Uᵀ)
          = U * D ^ k * (Uᵀ * U) * (D * Uᵀ) := by simp only [Matrix.mul_assoc]
        _ = U * D ^ k * (1 : Matrix (Fin M) (Fin M) ℝ) * (D * Uᵀ) := by rw [hUtU]
        _ = U * (D ^ k * D) * Uᵀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  refine ⟨v, hv0, fun K s s' => ?_⟩
  change (T ^ K) s s' = _
  rw [hTK K]
  have hDK : D ^ K = Matrix.diagonal (fun i => (lam * Real.exp (-S.E i / (R : ℝ))) ^ K) := by
    dsimp [D]; exact Matrix.diagonal_pow _ K
  rw [hDK, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_diagonal]
  simp only [U, Matrix.transpose_apply, Matrix.of_apply]
  ring

/-- Normalized matrix-power limit: for any concrete torus spectrum,
`lam⁻¹ ^ K * (T ^ K) s s' → ξ s * ξ s'` as `K → ∞`, and `lam⁻¹ ^ K * Tr(T ^ K) → 1` as `K → ∞`. -/
lemma concrete_transfer_perron_limits (w1 w2 R : ℕ) (hR : 3 ≤ R) [NeZero (w1 * R)] [NeZero (w2 * R)]
    (β h : ℝ) {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ)
    (hC : IsConcreteTorusSpectrum w1 w2 R β h S lam ξ) :
    (∀ s s' : SpinConfig (TorusRow w1 w2 R),
      Filter.Tendsto (fun K : ℕ => lam⁻¹ ^ K * ((torusTransferMatrix w1 w2 R β h) ^ K) s s')
        Filter.atTop (nhds (ξ s * ξ s'))) ∧
    Filter.Tendsto (fun K : ℕ => lam⁻¹ ^ K * Matrix.trace ((torusTransferMatrix w1 w2 R β h) ^ K))
      Filter.atTop (nhds 1) := by
  obtain ⟨v, hv0, hpow⟩ := concrete_transfer_pow_entry w1 w2 R β h S lam ξ hC
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hdecay : ∀ r : Fin M, r ≠ ⟨0, hM⟩ →
      Filter.Tendsto (fun K : ℕ => (Real.exp (-S.E r / (R : ℝ))) ^ K) Filter.atTop (nhds 0) := by
    intro r hr
    have hEpos : 0 < S.E r := S.pos_excited r hr
    have hlt1 : Real.exp (-S.E r / (R : ℝ)) < 1 := by
      rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hEpos) hRpos
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt1
  have hterm : ∀ r : Fin M,
      Filter.Tendsto (fun K : ℕ => (Real.exp (-S.E r / (R : ℝ))) ^ K)
        Filter.atTop (nhds (if r = ⟨0, hM⟩ then 1 else 0)) := by
    intro r
    by_cases hr : r = ⟨0, hM⟩
    · subst hr
      simp only [↓reduceIte, S.vacuum, neg_zero, zero_div, Real.exp_zero, one_pow]
      exact tendsto_const_nhds
    · simp only [hr, ↓reduceIte]; exact hdecay r hr
  have hlam_cancel : ∀ (K : ℕ) (r : Fin M),
      lam⁻¹ ^ K * (lam * Real.exp (-S.E r / (R : ℝ))) ^ K = (Real.exp (-S.E r / (R : ℝ))) ^ K := by
    intro K r
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hC.lam_pos.ne', one_pow, one_mul]
  constructor
  · intro s s'
    have hfn : (fun K : ℕ => lam⁻¹ ^ K * ((torusTransferMatrix w1 w2 R β h) ^ K) s s') =
        fun K : ℕ => ∑ r : Fin M, (Real.exp (-S.E r / (R : ℝ))) ^ K * (v r s * v r s') := by
      funext K
      rw [hpow K s s', Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [← mul_assoc, ← mul_assoc, hlam_cancel K r]; ring
    rw [hfn]
    have hlim : (∑ r : Fin M, (if r = ⟨0, hM⟩ then (1 : ℝ) else 0) * (v r s * v r s')) = ξ s * ξ s' := by
      simp [hv0]
    rw [← hlim]
    exact tendsto_finsetSum _ fun r _ => (hterm r).mul tendsto_const_nhds
  · have hfn : (fun K : ℕ => lam⁻¹ ^ K * Matrix.trace ((torusTransferMatrix w1 w2 R β h) ^ K)) =
        fun K : ℕ => ∑ r : Fin M, (Real.exp (-S.E r / (R : ℝ))) ^ K := by
      funext K
      rw [concrete_trace_pow_eq w1 w2 R hR β h S lam ξ hC K, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => hlam_cancel K r
    rw [hfn]
    have hlim : (∑ r : Fin M, if r = (⟨0, hM⟩ : Fin M) then (1 : ℝ) else 0) = 1 := by simp
    rw [← hlim]
    exact tendsto_finsetSum _ fun r _ => hterm r

/-- Markov transition-power identity from `IsConcreteTorusSpectrum`:
`lam⁻¹ ^ n * (T ^ n) s s' * (ξ s' * ξ s) = stationaryLawOfPerron ξ s * (P ^ n) s s'`. -/
lemma concrete_markov_pow_mul_stationary (w1 w2 R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)]
    (β h : ℝ) {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ)
    (hC : IsConcreteTorusSpectrum w1 w2 R β h S lam ξ) (n : ℕ)
    (s s' : SpinConfig (TorusRow w1 w2 R)) :
    lam⁻¹ ^ n * ((torusTransferMatrix w1 w2 R β h) ^ n) s s' * (ξ s' * ξ s) =
      stationaryLawOfPerron ξ s *
        ((markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ) ^ n) s s' := by
  let Λ := TorusRow w1 w2 R
  let T := torusTransferMatrix w1 w2 R β h
  let P := markovKernelOfPerron T lam ξ
  let Dξ : Matrix (SpinConfig Λ) (SpinConfig Λ) ℝ := Matrix.diagonal ξ
  let Dξinv : Matrix (SpinConfig Λ) (SpinConfig Λ) ℝ := Matrix.diagonal (fun a => (ξ a)⁻¹)
  have hD_mul_inv : Dξ * Dξinv = 1 := by
    ext a b
    simp only [Dξ, Dξinv, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with hab
    · exact mul_inv_cancel₀ (hC.ξ_pos a).ne'
    · rfl
  have hDinv_mul : Dξinv * Dξ = 1 := by
    ext a b
    simp only [Dξ, Dξinv, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with hab
    · exact inv_mul_cancel₀ (hC.ξ_pos a).ne'
    · rfl
  have hP_eq : P = (lam⁻¹) • (Dξinv * T * Dξ) := by
    ext a b
    simp only [P, markovKernelOfPerron, Dξinv, Dξ, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_mul, Matrix.mul_diagonal]
    field_simp [hC.lam_pos.ne', (hC.ξ_pos a).ne']
  have hPn : P ^ n = (lam⁻¹ ^ n) • (Dξinv * (T ^ n) * Dξ) := by
    induction n with
    | zero => simp [hDinv_mul]
    | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, ih, hP_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      calc Dξinv * T ^ k * Dξ * (Dξinv * T * Dξ)
          = Dξinv * T ^ k * (Dξ * Dξinv) * T * Dξ := by simp only [Matrix.mul_assoc]
        _ = Dξinv * T ^ k * 1 * T * Dξ := by rw [hD_mul_inv]
        _ = Dξinv * (T ^ k * T) * Dξ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hentry : (P ^ n) s s' = lam⁻¹ ^ n * ((ξ s)⁻¹ * (T ^ n) s s' * ξ s') := by
    rw [hPn]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul, Dξ, Dξinv]
  change lam⁻¹ ^ n * (T ^ n) s s' * (ξ s' * ξ s) = stationaryLawOfPerron ξ s * (P ^ n) s s'
  rw [hentry]
  unfold stationaryLawOfPerron
  have hξs : ξ s ≠ 0 := (hC.ξ_pos s).ne'
  field_simp [hξs]

/-- Path-sum formula for `((T ^ n) s0 sn)` over `Fin (n - 1) → α` for any `n ≥ 1`. -/
private lemma matrix_pow_path_sum {α : Type*} [Fintype α] [DecidableEq α]
    (T : Matrix α α ℝ) : ∀ (m : ℕ) (s0 sn : α),
    (T ^ (m + 1)) s0 sn =
      ∑ p : Fin m → α,
        (if h0 : m = 0 then T s0 sn
         else T s0 (p ⟨0, Nat.pos_of_ne_zero h0⟩) *
              (∏ k : Fin (m - 1), T (p ⟨k.1, by omega⟩) (p ⟨k.1 + 1, by omega⟩)) *
              T (p ⟨m - 1, by omega⟩) sn) := by
  intro m
  induction m with
  | zero => intro s0 sn; simp [pow_one]
  | succ m ih =>
    intro s0 sn
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    let eqv : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) :=
      { toFun := fun ⟨s, p⟩ => Fin.snoc p s
        invFun := fun q => (q (Fin.last m), Fin.init q)
        left_inv := fun ⟨s, p⟩ => by ext <;> simp
        right_inv := fun q => Fin.snoc_init_self q }
    have hprod : (∑ x : α, (∑ p : Fin m → α,
        (if h0 : m = 0 then T s0 x
         else T s0 (p ⟨0, Nat.pos_of_ne_zero h0⟩) *
              (∏ k : Fin (m - 1), T (p ⟨k.1, by omega⟩) (p ⟨k.1 + 1, by omega⟩)) *
              T (p ⟨m - 1, by omega⟩) x)) * T x sn) =
        ∑ q : Fin (m + 1) → α,
          T s0 (q ⟨0, Nat.succ_pos m⟩) *
          (∏ k : Fin m, T (q ⟨k.1, by omega⟩) (q ⟨k.1 + 1, by omega⟩)) *
          T (q ⟨m, by omega⟩) sn := by
      simp_rw [Finset.sum_mul]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eqv _ _ fun ⟨x, p⟩ => ?_
      cases m with
      | zero => simp [eqv, Fin.snoc]
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceDIte]
        have h0 : eqv (x, p) ⟨0, Nat.succ_pos (m' + 1)⟩ = p ⟨0, Nat.succ_pos m'⟩ := by
          simp [eqv, Fin.snoc]
        have hlast : eqv (x, p) ⟨m' + 1, by omega⟩ = x := by
          have : (⟨m' + 1, by omega⟩ : Fin (m' + 2)) = Fin.last (m' + 1) := rfl
          rw [this]; simp [eqv]
        have hprod_split : (∏ k : Fin (m' + 1),
            T (eqv (x, p) ⟨k.1, by omega⟩) (eqv (x, p) ⟨k.1 + 1, by omega⟩)) =
            (∏ k : Fin m', T (p ⟨k.1, by omega⟩) (p ⟨k.1 + 1, by omega⟩)) *
            T (p ⟨m', by omega⟩) x := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun k _ => ?_
            simp only [Fin.val_castSucc]
            have h1 : eqv (x, p) ⟨k.1, by omega⟩ = p ⟨k.1, by omega⟩ := by
              have hlt : k.1 < m' + 1 := by omega
              simp [eqv, Fin.snoc, hlt]
            have h2 : eqv (x, p) ⟨k.1 + 1, by omega⟩ = p ⟨k.1 + 1, by omega⟩ := by
              have hlt : k.1 + 1 < m' + 1 := by omega
              simp [eqv, Fin.snoc, hlt]
            rw [h1, h2]
          · simp only [Fin.val_last]
            have h1 : eqv (x, p) ⟨m', by omega⟩ = p ⟨m', by omega⟩ := by
              have hlt : m' < m' + 1 := by omega
              simp [eqv, Fin.snoc, hlt]
            rw [h1, hlast]
        have hsub_eq : (∏ k : Fin (m' + 1 - 1), T (p ⟨k.1, by omega⟩) (p ⟨k.1 + 1, by omega⟩)) =
            ∏ k : Fin m', T (p ⟨k.1, by omega⟩) (p ⟨k.1 + 1, by omega⟩) := rfl
        have hlast_eq : p ⟨m' + 1 - 1, by omega⟩ = p ⟨m', by omega⟩ := rfl
        rw [hsub_eq, hlast_eq, h0, hlast, hprod_split]; ring
    simpa [Nat.succ_ne_zero] using hprod

/-- Exact cyclic cut at two marked time slices `0` and `n` (`0 < n < N`):
summing the cyclic product `∏_{k ∈ ZMod N} T(q k, q (k+1))` over all `q : ZMod N → α` with
`q 0 = s0` and `q n = sn` equals `(T ^ n) s0 sn * (T ^ (N - n)) sn s0`. -/
lemma cyclic_sum_two_marked_rows {α : Type*} [Fintype α] [DecidableEq α]
    (T : Matrix α α ℝ) (N n : ℕ) (hn0 : 0 < n) (hnN : n < N) (s0 sn : α) :
    letI : NeZero N := ⟨by omega⟩
    (∑ q ∈ Finset.univ.filter (fun q : ZMod N → α => q 0 = s0 ∧ q (n : ZMod N) = sn),
      ∏ k : ZMod N, T (q k) (q (k + 1))) =
      (T ^ n) s0 sn * (T ^ (N - n)) sn s0 := by
  let _ : NeZero N := ⟨by omega⟩
  -- Write `n = a + 1` and `N - n = b + 1`
  obtain ⟨a, ha⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, N - n = b + 1 := ⟨N - n - 1, by omega⟩
  have hN_eq : N = (a + 1) + (b + 1) := by omega
  have hTn : (T ^ n) s0 sn = (T ^ (a + 1)) s0 sn := by rw [ha]
  have hTNn : (T ^ (N - n)) sn s0 = (T ^ (b + 1)) sn s0 := by rw [hb]
  rw [hTn, hTNn, matrix_pow_path_sum T a s0 sn, matrix_pow_path_sum T b sn s0, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  let Sfilt := Finset.univ.filter (fun q : ZMod N → α => q 0 = s0 ∧ q (n : ZMod N) = sn)
  -- Bijection between `(Fin a → α) × (Fin b → α)` and `Sfilt`
  let build : (Fin a → α) × (Fin b → α) → (ZMod N → α) := fun x k =>
    if h0 : k.val = 0 then s0
    else if h1 : k.val < n then x.1 ⟨k.val - 1, by omega⟩
    else if h2 : k.val = n then sn
    else x.2 ⟨k.val - n - 1, by have := k.val_lt; omega⟩
  have hbuild_mem : ∀ x : (Fin a → α) × (Fin b → α), build x ∈ Sfilt := fun x => by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · dsimp [build]; simp
    · have hvn : ((n : ZMod N)).val = n := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hnN]
      have hne0 : ((n : ZMod N)).val ≠ 0 := by omega
      have hnlt : ¬ ((n : ZMod N)).val < n := by omega
      dsimp [build]
      simp only [hne0, hnlt, ↓reduceDIte]
      simp only [hvn, ↓reduceDIte]
  let eqv : ((Fin a → α) × (Fin b → α)) ≃ {q : ZMod N → α // q ∈ Sfilt} :=
    { toFun := fun x => ⟨build x, hbuild_mem x⟩
      invFun := fun ⟨q, _⟩ =>
        (fun i => q ((i.1 + 1 : ℕ) : ZMod N), fun j => q ((n + j.1 + 1 : ℕ) : ZMod N))
      left_inv := fun ⟨p1, p2⟩ => by
        ext i
        · dsimp [build]
          have hv : (((i.1 + 1 : ℕ) : ZMod N)).val = i.1 + 1 := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have hne0 : (((i.1 + 1 : ℕ) : ZMod N)).val ≠ 0 := by omega
          have hlt : (((i.1 + 1 : ℕ) : ZMod N)).val < n := by omega
          simp only [hne0, hlt, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        · dsimp [build]
          have hv : (((n + i.1 + 1 : ℕ) : ZMod N)).val = n + i.1 + 1 := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have hne0 : (((n + i.1 + 1 : ℕ) : ZMod N)).val ≠ 0 := by omega
          have hnlt : ¬ (((n + i.1 + 1 : ℕ) : ZMod N)).val < n := by omega
          have hnen : (((n + i.1 + 1 : ℕ) : ZMod N)).val ≠ n := by omega
          simp only [hne0, hnlt, hnen, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨q, hq⟩ => by
        obtain ⟨hq0, hqn⟩ := (Finset.mem_filter.mp hq).2
        apply Subtype.ext; funext k
        change build _ k = q k
        dsimp only [build]
        by_cases h0 : k.val = 0
        · simp only [h0, ↓reduceDIte]
          have hk0 : k = 0 := ZMod.val_injective N (by simpa using h0)
          rw [hk0, hq0]
        · simp only [h0, ↓reduceDIte]
          by_cases h1 : k.val < n
          · simp only [h1, ↓reduceDIte]
            have hcast : ((k.val - 1 + 1 : ℕ) : ZMod N) = k := by
              have : k.val - 1 + 1 = k.val := by omega
              rw [this, ZMod.natCast_zmod_val]
            rw [hcast]
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : k.val = n
            · simp only [h2, ↓reduceDIte]
              have hkn : k = (n : ZMod N) := by
                apply ZMod.val_injective N
                rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt hnN]
              rw [hkn, hqn]
            · simp only [h2, ↓reduceDIte]
              have hcast : ((n + (k.val - n - 1) + 1 : ℕ) : ZMod N) = k := by
                have : n + (k.val - n - 1) + 1 = k.val := by omega
                rw [this, ZMod.natCast_zmod_val]
              rw [hcast] }
  rw [← Finset.sum_coe_sort Sfilt]
  symm
  refine Fintype.sum_equiv eqv _ _ fun ⟨p1, p2⟩ => ?_
  -- Split `∏ k : ZMod N` into `k < n` (`Fin (a + 1)`) and `n ≤ k < N` (`Fin (b + 1)`)
  let q := build (p1, p2)
  have hq0 : q 0 = s0 := (Finset.mem_filter.mp (hbuild_mem (p1, p2))).2.1
  have hqn : q (n : ZMod N) = sn := (Finset.mem_filter.mp (hbuild_mem (p1, p2))).2.2
  have hqp1 : ∀ i : Fin a, q ((i.1 + 1 : ℕ) : ZMod N) = p1 i := fun i => by
    dsimp [q, build]
    have hv : (((i.1 + 1 : ℕ) : ZMod N)).val = i.1 + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hne0 : (((i.1 + 1 : ℕ) : ZMod N)).val ≠ 0 := by omega
    have hlt : (((i.1 + 1 : ℕ) : ZMod N)).val < n := by omega
    simp only [hne0, hlt, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega
  have hqp2 : ∀ j : Fin b, q ((n + j.1 + 1 : ℕ) : ZMod N) = p2 j := fun j => by
    dsimp [q, build]
    have hv : (((n + j.1 + 1 : ℕ) : ZMod N)).val = n + j.1 + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hne0 : (((n + j.1 + 1 : ℕ) : ZMod N)).val ≠ 0 := by omega
    have hnlt : ¬ (((n + j.1 + 1 : ℕ) : ZMod N)).val < n := by omega
    have hnen : (((n + j.1 + 1 : ℕ) : ZMod N)).val ≠ n := by omega
    simp only [hne0, hnlt, hnen, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega
  have hprod_fin : (∏ k : ZMod N, T (q k) (q (k + 1))) =
      (∏ k : Fin (a + 1), T (q (k.1 : ZMod N)) (q ((k.1 : ZMod N) + 1))) *
      (∏ k : Fin (b + 1), T (q ((n + k.1 : ℕ) : ZMod N)) (q (((n + k.1 : ℕ) : ZMod N) + 1))) := by
    let splitEq : (Fin (a + 1) ⊕ Fin (b + 1)) ≃ ZMod N :=
      { toFun := fun x => match x with
          | Sum.inl k => (k.1 : ZMod N)
          | Sum.inr k => ((n + k.1 : ℕ) : ZMod N)
        invFun := fun k => if h1 : k.val < n then Sum.inl ⟨k.val, by omega⟩
          else Sum.inr ⟨k.val - n, by have := k.val_lt; omega⟩
        left_inv := fun x => by
          cases x with
          | inl k =>
            have hv : ((k.1 : ZMod N)).val = k.1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            have hlt : ((k.1 : ZMod N)).val < n := by omega
            simp only [hlt, ↓reduceDIte]
            congr 1; exact Fin.ext hv
          | inr k =>
            have hv : (((n + k.1 : ℕ) : ZMod N)).val = n + k.1 := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            have hnlt : ¬ (((n + k.1 : ℕ) : ZMod N)).val < n := by omega
            simp only [hnlt, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun k => by
          by_cases h1 : k.val < n
          · simp only [h1, ↓reduceDIte]; exact ZMod.natCast_zmod_val k
          · simp only [h1, ↓reduceDIte]
            have : n + (k.val - n) = k.val := by omega
            rw [this, ZMod.natCast_zmod_val] }
    rw [← Fintype.prod_equiv splitEq (fun x => T (q (splitEq x)) (q (splitEq x + 1)))
      (fun k => T (q k) (q (k + 1))) (fun _ => rfl)]
    exact Fintype.prod_sum_type _
  -- Evaluate the two halves
  have hpart1 : (∏ k : Fin (a + 1), T (q (k.1 : ZMod N)) (q ((k.1 : ZMod N) + 1))) =
      if h0 : a = 0 then T s0 sn
      else T s0 (p1 ⟨0, Nat.pos_of_ne_zero h0⟩) *
           (∏ k : Fin (a - 1), T (p1 ⟨k.1, by omega⟩) (p1 ⟨k.1 + 1, by omega⟩)) *
           T (p1 ⟨a - 1, by omega⟩) sn := by
    cases a with
    | zero =>
      simp only [↓reduceDIte]
      rw [Fin.prod_univ_one]
      have h0c : (((0 : Fin 1).1 : ℕ) : ZMod N) = 0 := by simp
      have h1n : ((0 : ZMod N) + 1) = (n : ZMod N) := by rw [ha]; norm_num
      rw [h0c, h1n, hq0, hqn]
    | succ a' =>
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      have hfirst : T (q ((0 : Fin (a' + 2)).1 : ZMod N)) (q (((0 : Fin (a' + 2)).1 : ZMod N) + 1)) =
          T s0 (p1 ⟨0, Nat.succ_pos a'⟩) := by
        have h0c : (((0 : Fin (a' + 2)).1 : ℕ) : ZMod N) = 0 := by simp
        have h1c : ((0 : ZMod N) + 1) = ((0 + 1 : ℕ) : ZMod N) := by norm_num
        have hp0 : q ((0 + 1 : ℕ) : ZMod N) = p1 ⟨0, Nat.succ_pos a'⟩ := hqp1 ⟨0, Nat.succ_pos a'⟩
        rw [h0c, h1c, hq0, hp0]
      have hlast : T (q (((Fin.last a').succ : Fin (a' + 2)).1 : ZMod N))
          (q ((((Fin.last a').succ : Fin (a' + 2)).1 : ZMod N) + 1)) =
          T (p1 ⟨a', by omega⟩) sn := by
        have hlc : ((((Fin.last a').succ : Fin (a' + 2)).1 : ℕ) : ZMod N) = ((a' + 1 : ℕ) : ZMod N) := by
          simp [Fin.val_last]
        have hwrap : (((a' + 1 : ℕ) : ZMod N) + 1) = (n : ZMod N) := by
          rw [ha]; push_cast; ring
        have hpl : q ((a' + 1 : ℕ) : ZMod N) = p1 ⟨a', by omega⟩ := hqp1 ⟨a', by omega⟩
        rw [hlc, hwrap, hqn, hpl]
      have hmid : (∏ k : Fin a',
          T (q ((k.castSucc.succ : Fin (a' + 2)).1 : ZMod N))
            (q (((k.castSucc.succ : Fin (a' + 2)).1 : ZMod N) + 1))) =
          ∏ k : Fin a', T (p1 ⟨k.1, by omega⟩) (p1 ⟨k.1 + 1, by omega⟩) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        have hkc : (((k.castSucc.succ : Fin (a' + 2)).1 : ℕ) : ZMod N) = ((k.1 + 1 : ℕ) : ZMod N) := by
          simp [Fin.val_succ, Fin.val_castSucc]
        have hnext : (((k.1 + 1 : ℕ) : ZMod N) + 1) = (((k.1 + 1) + 1 : ℕ) : ZMod N) := by
          push_cast; ring
        have hpk1 : q ((k.1 + 1 : ℕ) : ZMod N) = p1 ⟨k.1, by omega⟩ := hqp1 ⟨k.1, by omega⟩
        have hpk2 : q (((k.1 + 1) + 1 : ℕ) : ZMod N) = p1 ⟨k.1 + 1, by omega⟩ := hqp1 ⟨k.1 + 1, by omega⟩
        rw [hkc, hnext, hpk1, hpk2]
      rw [hfirst, hmid, hlast, mul_assoc]
      rfl
  have hpart2 : (∏ k : Fin (b + 1), T (q ((n + k.1 : ℕ) : ZMod N)) (q (((n + k.1 : ℕ) : ZMod N) + 1))) =
      if h0 : b = 0 then T sn s0
      else T sn (p2 ⟨0, Nat.pos_of_ne_zero h0⟩) *
           (∏ k : Fin (b - 1), T (p2 ⟨k.1, by omega⟩) (p2 ⟨k.1 + 1, by omega⟩)) *
           T (p2 ⟨b - 1, by omega⟩) s0 := by
    cases b with
    | zero =>
      simp only [↓reduceDIte]
      rw [Fin.prod_univ_one]
      have h0c : ((n + (0 : Fin 1).1 : ℕ) : ZMod N) = (n : ZMod N) := by simp
      have hwrap : ((n : ZMod N) + 1) = 0 := by
        have : n + 1 = N := by omega
        norm_cast; rw [this, ZMod.natCast_self]
      rw [h0c, hwrap, hqn, hq0]
    | succ b' =>
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
      have hfirst : T (q ((n + (0 : Fin (b' + 2)).1 : ℕ) : ZMod N))
          (q (((n + (0 : Fin (b' + 2)).1 : ℕ) : ZMod N) + 1)) =
          T sn (p2 ⟨0, Nat.succ_pos b'⟩) := by
        have h0c : ((n + (0 : Fin (b' + 2)).1 : ℕ) : ZMod N) = (n : ZMod N) := by simp
        have h1 : ((n : ZMod N) + 1) = ((n + 0 + 1 : ℕ) : ZMod N) := by push_cast; ring
        have hp0 : q ((n + 0 + 1 : ℕ) : ZMod N) = p2 ⟨0, Nat.succ_pos b'⟩ := hqp2 ⟨0, Nat.succ_pos b'⟩
        rw [h0c, h1, hqn, hp0]
      have hlast : T (q ((n + ((Fin.last b').succ : Fin (b' + 2)).1 : ℕ) : ZMod N))
          (q (((n + ((Fin.last b').succ : Fin (b' + 2)).1 : ℕ) : ZMod N) + 1)) =
          T (p2 ⟨b', by omega⟩) s0 := by
        have hlc : ((n + ((Fin.last b').succ : Fin (b' + 2)).1 : ℕ) : ZMod N) = ((n + b' + 1 : ℕ) : ZMod N) := by
          congr 1
        have hwrap : (((n + b' + 1 : ℕ) : ZMod N) + 1) = 0 := by
          have : n + b' + 1 + 1 = N := by omega
          norm_cast; rw [this, ZMod.natCast_self]
        have hpl : q ((n + b' + 1 : ℕ) : ZMod N) = p2 ⟨b', by omega⟩ := hqp2 ⟨b', by omega⟩
        rw [hlc, hwrap, hq0, hpl]
      have hmid : (∏ k : Fin b',
          T (q ((n + (k.castSucc.succ : Fin (b' + 2)).1 : ℕ) : ZMod N))
            (q (((n + (k.castSucc.succ : Fin (b' + 2)).1 : ℕ) : ZMod N) + 1))) =
          ∏ k : Fin b', T (p2 ⟨k.1, by omega⟩) (p2 ⟨k.1 + 1, by omega⟩) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        have h1 : ((n + (k.castSucc.succ : Fin (b' + 2)).1 : ℕ) : ZMod N) = ((n + k.1 + 1 : ℕ) : ZMod N) := by
          congr 1
        have h2 : (((n + k.1 + 1 : ℕ) : ZMod N) + 1) = ((n + (k.1 + 1) + 1 : ℕ) : ZMod N) := by
          push_cast; ring
        have hpk1 : q ((n + k.1 + 1 : ℕ) : ZMod N) = p2 ⟨k.1, by omega⟩ := hqp2 ⟨k.1, by omega⟩
        have hpk2 : q ((n + (k.1 + 1) + 1 : ℕ) : ZMod N) = p2 ⟨k.1 + 1, by omega⟩ := hqp2 ⟨k.1 + 1, by omega⟩
        rw [h1, h2, hpk1, hpk2]
      rw [hfirst, hmid, hlast, mul_assoc]
      rfl
  change _ = ∏ k : ZMod N, T (q k) (q (k + 1))
  rw [hprod_fin, hpart1, hpart2]

/-- Exact finite-box Gibbs two-row joint marginal on `TorusBox w1 w2 t R`:
for `M` realizing `TorusBox w1 w2 t R` (`M.hamiltonian = torusBoxHamiltonian`), any `0 < n < t * R`,
and any two row configurations `s0, sn`, the probability that row `0` equals `s0` and row `n` equals
`sn` is exactly `((T ^ n) s0 sn * (T ^ (t * R - n)) sn s0) / Matrix.trace (T ^ (t * R))`. -/
lemma torusBox_two_row_joint_prob (w1 w2 t R : ℕ) (ht : 1 ≤ t) (hR : 3 ≤ R)
    [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)] (β h : ℝ)
    (M : FiniteIsingModel (TorusBox w1 w2 t R))
    (hM_ham : ∀ σ, M.hamiltonian σ = torusBoxHamiltonian w1 w2 t R β h σ)
    (n : ℕ) (hn0 : 0 < n) (hnN : n < t * R)
    (s0 sn : SpinConfig (TorusRow w1 w2 R)) :
    (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
        (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s0 ∧
        (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = sn), M.prob σ) =
      (((torusTransferMatrix w1 w2 R β h) ^ n) s0 sn *
       ((torusTransferMatrix w1 w2 R β h) ^ (t * R - n)) sn s0) /
      Matrix.trace ((torusTransferMatrix w1 w2 R β h) ^ (t * R)) := by
  have hpart : M.partFn = Matrix.trace ((torusTransferMatrix w1 w2 R β h) ^ (t * R)) := by
    rw [← torusBoxPartFn_eq_trace_pow w1 w2 t R ht hR β h]
    unfold FiniteIsingModel.partFn FiniteIsingModel.weight torusBoxPartFn
    exact Finset.sum_congr rfl fun σ _ => by rw [hM_ham σ]
  unfold FiniteIsingModel.prob
  rw [← Finset.sum_div, hpart]
  congr 1
  rw [← cyclic_sum_two_marked_rows (torusTransferMatrix w1 w2 R β h) (t * R) n hn0 hnN s0 sn]
  -- Bijection `SpinConfig (TorusBox w1 w2 t R) ≃ (ZMod (t * R) → SpinConfig (TorusRow w1 w2 R))`
  let eqv : SpinConfig (TorusBox w1 w2 t R) ≃ (ZMod (t * R) → SpinConfig (TorusRow w1 w2 R)) :=
    { toFun := fun σ k i => σ (i.1, i.2, k)
      invFun := fun q x => q x.2.2 (x.1, x.2.1)
      left_inv := fun σ => by funext ⟨a, b, c⟩; rfl
      right_inv := fun q => by funext k ⟨a, b⟩; rfl }
  have hweight_eq : ∀ σ : SpinConfig (TorusBox w1 w2 t R),
      M.weight σ = ∏ k : ZMod (t * R), torusTransferMatrix w1 w2 R β h (eqv σ k) (eqv σ (k + 1)) := by
    intro σ
    unfold FiniteIsingModel.weight
    rw [hM_ham σ]
    dsimp [torusTransferMatrix]
    rw [← Real.exp_sum]
    congr 1
    have hshift : (∑ k : ZMod (t * R), (1 / 2 : ℝ) * torusRowPotential w1 w2 R β h (eqv σ (k + 1))) =
        ∑ k : ZMod (t * R), (1 / 2 : ℝ) * torusRowPotential w1 w2 R β h (eqv σ k) :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod (t * R))) _ _ fun _ => rfl
    have hpot_sum :
        (∑ k : ZMod (t * R),
          ((1 / 2 : ℝ) * torusRowPotential w1 w2 R β h (eqv σ k) +
           β * (∑ i : TorusRow w1 w2 R, spinVal (eqv σ k i) * spinVal (eqv σ (k + 1) i)) +
           (1 / 2 : ℝ) * torusRowPotential w1 w2 R β h (eqv σ (k + 1)))) =
        (∑ k : ZMod (t * R), torusRowPotential w1 w2 R β h (eqv σ k)) +
        β * (∑ k : ZMod (t * R), ∑ i : TorusRow w1 w2 R, spinVal (eqv σ k i) * spinVal (eqv σ (k + 1) i)) := by
      simp_rw [Finset.sum_add_distrib]
      rw [hshift]; simp_rw [← Finset.mul_sum]; ring
    rw [hpot_sum]
    unfold torusBoxHamiltonian torusRowPotential
    let boxEqv : TorusBox w1 w2 t R ≃ ZMod (t * R) × TorusRow w1 w2 R :=
      { toFun := fun ⟨a, b, c⟩ => (c, (a, b))
        invFun := fun ⟨c, a, b⟩ => (a, b, c)
        left_inv := fun ⟨a, b, c⟩ => rfl
        right_inv := fun ⟨c, a, b⟩ => rfl }
    have hfield : (∑ x : TorusBox w1 w2 t R, spinVal (σ x)) =
        ∑ k : ZMod (t * R), ∑ i : TorusRow w1 w2 R, spinVal (eqv σ k i) := by
      rw [Fintype.sum_equiv boxEqv _ (fun p => spinVal (eqv σ p.1 p.2)) (fun ⟨a, b, c⟩ => rfl)]
      exact Fintype.sum_prod_type _
    have hbond :
        (∑ x : TorusBox w1 w2 t R,
          (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2)) +
           spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2)) +
           spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1)))) =
        (∑ k : ZMod (t * R), ∑ i : TorusRow w1 w2 R,
          (spinVal (eqv σ k i) * spinVal (eqv σ k (i.1 + 1, i.2)) +
           spinVal (eqv σ k i) * spinVal (eqv σ k (i.1, i.2 + 1)))) +
        (∑ k : ZMod (t * R), ∑ i : TorusRow w1 w2 R,
          spinVal (eqv σ k i) * spinVal (eqv σ (k + 1) i)) := by
      rw [Fintype.sum_equiv boxEqv _
        (fun p => spinVal (eqv σ p.1 p.2) * spinVal (eqv σ p.1 (p.2.1 + 1, p.2.2)) +
                  spinVal (eqv σ p.1 p.2) * spinVal (eqv σ p.1 (p.2.1, p.2.2 + 1)) +
                  spinVal (eqv σ p.1 p.2) * spinVal (eqv σ (p.1 + 1) p.2))
        (fun ⟨a, b, c⟩ => rfl)]
      rw [Fintype.sum_prod_type]; simp_rw [Finset.sum_add_distrib]
    rw [hfield, hbond]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  refine Finset.sum_nbij eqv ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hσ
  · intro σ₁ _ σ₂ _ h; exact eqv.injective h
  · intro q hq
    refine ⟨eqv.symm q, ?_, eqv.apply_symm_apply q⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact hq
  · intro σ _; exact hweight_eq σ

/-- Exact `t → ∞` Perron limit of the finite-box two-row joint marginal on `TorusBox w1 w2 t R`:
for fixed `w1, w2, R ≥ 3`, `β > 0, h`, and fixed step `n > 0`, as the periodic time length `t → ∞`
(with `n < t * R`), the finite-box joint probability `P_t(S_0 = s0, S_n = sn)` converges to the
infinite-cylinder reversible Markov joint law `π(s0) * (P ^ n) s0 sn`! -/
theorem torusBox_two_row_joint_tendsto_markov (w1 w2 R : ℕ) (_hw1 : 1 ≤ w1) (_hw2 : 1 ≤ w2)
    (hR : 3 ≤ R) (β h : ℝ)
    [NeZero (w1 * R)] [NeZero (w2 * R)]
    {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ)
    (hC : IsConcreteTorusSpectrum w1 w2 R β h S lam ξ)
    (Mbox : ∀ (t : ℕ) (ht : 1 ≤ t),
      letI : NeZero (t * R) := neZero_mul_of_ge ht hR
      FiniteIsingModel (TorusBox w1 w2 t R))
    (hMbox : ∀ (t : ℕ) (ht : 1 ≤ t),
      letI : NeZero (t * R) := neZero_mul_of_ge ht hR
      ∀ σ, (Mbox t ht).hamiltonian σ = torusBoxHamiltonian w1 w2 t R β h σ)
    (n : ℕ) (hn0 : 0 < n) (s0 sn : SpinConfig (TorusRow w1 w2 R)) :
    Filter.Tendsto
      (fun t : ℕ =>
        if ht : 1 ≤ t then
          letI : NeZero (t * R) := neZero_mul_of_ge ht hR
          ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
              (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s0 ∧
              (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = sn),
            (Mbox t ht).prob σ
        else 0)
      Filter.atTop
      (nhds (stationaryLawOfPerron ξ s0 *
        ((markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ) ^ n) s0 sn)) := by
  let T := torusTransferMatrix w1 w2 R β h
  obtain ⟨hlim_entry, hlim_tr⟩ := concrete_transfer_perron_limits w1 w2 R hR β h S lam ξ hC
  have hcomp_tr : Filter.Tendsto (fun t : ℕ => lam⁻¹ ^ (t * R) * Matrix.trace (T ^ (t * R)))
      Filter.atTop (nhds 1) := by
    refine hlim_tr.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b; refine ⟨b, fun t ht => by nlinarith⟩
  have hcomp_rem : Filter.Tendsto (fun t : ℕ => lam⁻¹ ^ (t * R - n) * (T ^ (t * R - n)) sn s0)
      Filter.atTop (nhds (ξ sn * ξ s0)) := by
    refine (hlim_entry sn s0).comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b; refine ⟨b + n, fun t ht => ?_⟩
    have hmul : b + n ≤ t * R := by nlinarith
    omega
  have hnum : Filter.Tendsto
      (fun t : ℕ => (lam⁻¹ ^ n * (T ^ n) s0 sn) * (lam⁻¹ ^ (t * R - n) * (T ^ (t * R - n)) sn s0))
      Filter.atTop (nhds ((lam⁻¹ ^ n * (T ^ n) s0 sn) * (ξ sn * ξ s0))) :=
    tendsto_const_nhds.mul hcomp_rem
  have hquot : Filter.Tendsto
      (fun t : ℕ =>
        ((lam⁻¹ ^ n * (T ^ n) s0 sn) * (lam⁻¹ ^ (t * R - n) * (T ^ (t * R - n)) sn s0)) /
          (lam⁻¹ ^ (t * R) * Matrix.trace (T ^ (t * R))))
      Filter.atTop (nhds (((lam⁻¹ ^ n * (T ^ n) s0 sn) * (ξ sn * ξ s0)) / 1)) :=
    hnum.div hcomp_tr one_ne_zero
  rw [div_one, concrete_markov_pow_mul_stationary w1 w2 R β h S lam ξ hC n s0 sn] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (n + 1)] with t ht
  have ht1 : 1 ≤ t := by omega
  have hnN : n < t * R := by nlinarith
  let _ : NeZero (t * R) := neZero_mul_of_ge ht1 hR
  simp only [ht1, ↓reduceDIte]
  rw [torusBox_two_row_joint_prob w1 w2 t R ht1 hR β h (Mbox t ht1) (hMbox t ht1) n hn0 hnN s0 sn]
  have hpow_add : lam⁻¹ ^ (t * R) = lam⁻¹ ^ n * lam⁻¹ ^ (t * R - n) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hnN)]
  have hlam_ne : lam⁻¹ ^ (t * R) ≠ 0 := pow_ne_zero _ (inv_ne_zero hC.lam_pos.ne')
  have hnum_rew : (lam⁻¹ ^ n * (T ^ n) s0 sn) * (lam⁻¹ ^ (t * R - n) * (T ^ (t * R - n)) sn s0) =
      lam⁻¹ ^ (t * R) * ((T ^ n) s0 sn * (T ^ (t * R - n)) sn s0) := by
    rw [hpow_add]; ring
  rw [hnum_rew, mul_div_mul_left _ _ hlam_ne]

/-! ### Part 3: DLR Extremal-Boundary Ratio, Perron Covariance Limit, and `hpatch_martingale`-Free Theorem 3.1 → Lemma 4.4 Bridge -/

/-- Elementary extremal-ratio bound: if `0 < m ≤ M` and both `a, b ∈ [m, M]`, then
`|a / b - 1| ≤ M / m - 1`. -/
private lemma abs_div_sub_one_le_of_mem_Icc {m M a b : ℝ}
    (hm : 0 < m) (ha_lo : m ≤ a) (ha_hi : a ≤ M) (hb_lo : m ≤ b) (hb_hi : b ≤ M) :
    |a / b - 1| ≤ M / m - 1 := by
  have hb_pos : 0 < b := lt_of_lt_of_le hm hb_lo
  have hM_pos : 0 < M := lt_of_lt_of_le hm (le_trans ha_lo ha_hi)
  have hhi : a / b ≤ M / m := by
    rw [div_le_div_iff₀ hb_pos hm]
    exact mul_le_mul ha_hi hb_lo hm.le (le_trans hm.le (le_trans ha_lo ha_hi))
  have hlo : m / M ≤ a / b := by
    rw [div_le_div_iff₀ hM_pos hb_pos]
    exact mul_le_mul ha_lo hb_hi hb_pos.le (lt_of_lt_of_le hm ha_lo).le
  have hsym : 1 - m / M ≤ M / m - 1 := by
    have h1 : 1 - m / M = (M - m) / M := by field_simp [hM_pos.ne']
    have h2 : M / m - 1 = (M - m) / m := by field_simp [hm.ne']
    rw [h1, h2]
    exact div_le_div_of_nonneg_left (by linarith) hm (le_trans ha_lo ha_hi)
  rw [abs_le]
  constructor <;> linarith

/-- DLR extremal-boundary ratio bound on any `FiniteIsingModel V`:
if `U ⊆ Int`, `Int, Bd, Y` are pairwise disjoint, `Bd` separates `Int` from `V \ (Int ∪ Bd)` in
`M.J`, and for sign `e : Bool` every boundary assignment `b : SpinConfig Bd` satisfies
`0 < m_e ≤ M.condExpect Bd b (1_{U ≡ e}) ≤ M_e`, then both `P_M(U ≡ e | Y = y)` and `P_M(U ≡ e)`
are convex mixtures in `[m_e, M_e]`, and therefore for every `y : SpinConfig Y`:
`|(M.jointMarginalProb U Y (fun _ => e) y / (P(Y = y) * P(U ≡ e))) - 1| ≤ M_e / m_e - 1`. -/
theorem finite_ising_dlr_extremal_boundary_ratio {V : Type*} [Fintype V] [DecidableEq V]
    (M : FiniteIsingModel V) (U Int Bd Y : Finset V)
    (hU_sub : U ⊆ Int) (hIB : Disjoint Int Bd) (hIY : Disjoint Int Y) (hBY : Disjoint Bd Y)
    (hsep : ∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Bd → M.J x y = 0)
    (e : Bool) (m_e M_e : ℝ) (hm_pos : 0 < m_e)
    (hbd : ∀ b : SpinConfig Bd,
      m_e ≤ M.condExpect Bd b (fun σ => if ∀ v : U, σ v.1 = e then (1 : ℝ) else 0) ∧
      M.condExpect Bd b (fun σ => if ∀ v : U, σ v.1 = e then (1 : ℝ) else 0) ≤ M_e)
    (y : SpinConfig Y) :
    |(M.jointMarginalProb U Y (fun _ => e) y /
        ((∑ σ ∈ pinConfigs Y y, M.prob σ) * (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ))) - 1| ≤
      M_e / m_e - 1 := by
  let indU : SpinConfig V → ℝ := fun σ => if ∀ v : U, σ v.1 = e then 1 else 0
  have hindU_loc : ∀ σ₁ σ₂ : SpinConfig V, (∀ v ∈ Int, σ₁ v = σ₂ v) → indU σ₁ = indU σ₂ := by
    intro σ₁ σ₂ h
    dsimp [indU]
    have hiff : (∀ v : U, σ₁ v.1 = e) ↔ (∀ v : U, σ₂ v.1 = e) :=
      ⟨fun h1 v => by rw [← h v.1 (hU_sub v.2)]; exact h1 v,
       fun h2 v => by rw [h v.1 (hU_sub v.2)]; exact h2 v⟩
    by_cases h1 : ∀ v : U, σ₁ v.1 = e
    · have h2 : ∀ v : U, σ₂ v.1 = e := hiff.mp h1
      simp only [h1, h2]
    · have h2 : ¬ ∀ v : U, σ₂ v.1 = e := mt hiff.mpr h1
      simp only [h1, h2]
  have hMpos : 0 < M.partFn := Finset.sum_pos (fun σ _ => finiteIsing_weight_pos M σ) Finset.univ_nonempty
  have hZY_pos : 0 < ∑ σ ∈ pinConfigs Y y, M.weight σ := pin_weight_pos M Y y
  have hpY_pos : 0 < ∑ σ ∈ pinConfigs Y y, M.prob σ := by
    unfold FiniteIsingModel.prob; rw [← Finset.sum_div]; exact div_pos hZY_pos hMpos
  have hpU_pos : 0 < ∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ := by
    unfold FiniteIsingModel.prob; rw [← Finset.sum_div]; exact div_pos (pin_weight_pos M U _) hMpos
  -- Express `M.jointMarginalProb U Y (fun _ => e) y / P(Y = y) = M.condExpect Y y indU`
  have ha_eq : M.jointMarginalProb U Y (fun _ => e) y / (∑ σ ∈ pinConfigs Y y, M.prob σ) =
      M.condExpect Y y indU := by
    unfold FiniteIsingModel.condExpect FiniteIsingModel.jointMarginalProb
    have hnum_eq : (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig V =>
        (∀ v : U, σ v.1 = e) ∧ (∀ v : Y, σ v.1 = y v)), M.prob σ) =
        (∑ σ ∈ pinConfigs Y y, M.weight σ * indU σ) / M.partFn := by
      rw [Finset.sum_div]
      have h1 : (∑ σ ∈ pinConfigs Y y, M.weight σ * indU σ / M.partFn) =
          ∑ σ ∈ pinConfigs Y y, if ∀ v : U, σ v.1 = e then M.prob σ else 0 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        dsimp [indU, FiniteIsingModel.prob]; split_ifs <;> ring
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext σ; simp [pinConfigs, and_comm]
    have hden_eq : (∑ σ ∈ pinConfigs Y y, M.prob σ) = (∑ σ ∈ pinConfigs Y y, M.weight σ) / M.partFn := by
      unfold FiniteIsingModel.prob; exact (Finset.sum_div _ _ _).symm
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hMpos.ne']
  -- Express `P(U ≡ e) = M.expect indU`
  have hb_eq : (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ) = M.expect indU := by
    unfold FiniteIsingModel.expect pinConfigs
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp [indU]; split_ifs <;> ring
  -- Disintegrate `M.condExpect Y y indU` over `b : SpinConfig Bd` via DLR
  have ha_mix : M.condExpect Y y indU =
      ∑ b : SpinConfig Bd, M.condShellProb Bd Y y b * M.condExpect Bd b indU := by
    have hstep : ∀ b : SpinConfig Bd,
        M.condShellProb Bd Y y b * M.condExpect Bd b indU =
          (∑ σ ∈ pinConfigs (Bd ∪ Y) (combineSpinConfig b y), M.weight σ * indU σ) /
            (∑ σ ∈ pinConfigs Y y, M.weight σ) := by
      intro b
      have hdlr := finite_ising_dlr_markov_property_proof M Int Bd Y hIB hIY hBY hsep indU hindU_loc
        (combineSpinConfig b y)
      have hcombB : (fun v : Bd => combineSpinConfig b y ⟨v.1, Finset.mem_union_left Y v.2⟩) = b := by
        funext ⟨v, hv⟩; simp [combineSpinConfig, hv]
      rw [hcombB] at hdlr
      rw [← hdlr]
      unfold FiniteIsingModel.condExpect FiniteIsingModel.condShellProb
      have hZsub := (pin_weight_pos M (Bd ∪ Y) (combineSpinConfig b y)).ne'
      field_simp [hZsub, hZY_pos.ne']
    simp_rw [hstep]
    rw [← Finset.sum_div, ← sum_pinConfigs_split Bd Y hBY y (fun σ => M.weight σ * indU σ)]
    rfl
  have ha_wsum : (∑ b : SpinConfig Bd, M.condShellProb Bd Y y b) = 1 := by
    unfold FiniteIsingModel.condShellProb
    rw [← Finset.sum_div, ← sum_pinConfigs_split Bd Y hBY y M.weight, div_self hZY_pos.ne']
  have ha_bounds : m_e ≤ M.condExpect Y y indU ∧ M.condExpect Y y indU ≤ M_e := by
    rw [ha_mix]
    have hwnn : ∀ b, 0 ≤ M.condShellProb Bd Y y b := fun b =>
      div_nonneg (pin_weight_pos M (Bd ∪ Y) _).le hZY_pos.le
    constructor
    · calc m_e = (∑ b : SpinConfig Bd, M.condShellProb Bd Y y b) * m_e := by rw [ha_wsum, one_mul]
        _ = ∑ b : SpinConfig Bd, M.condShellProb Bd Y y b * m_e := Finset.sum_mul _ _ _
        _ ≤ ∑ b : SpinConfig Bd, M.condShellProb Bd Y y b * M.condExpect Bd b indU :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hbd b).1 (hwnn b)
    · calc (∑ b : SpinConfig Bd, M.condShellProb Bd Y y b * M.condExpect Bd b indU)
          ≤ ∑ b : SpinConfig Bd, M.condShellProb Bd Y y b * M_e :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hbd b).2 (hwnn b)
        _ = (∑ b : SpinConfig Bd, M.condShellProb Bd Y y b) * M_e := (Finset.sum_mul _ _ _).symm
        _ = M_e := by rw [ha_wsum, one_mul]
  -- Disintegrate `M.expect indU` over `b : SpinConfig Bd`
  have hb_mix : M.expect indU =
      ∑ b : SpinConfig Bd, (∑ σ ∈ pinConfigs Bd b, M.prob σ) * M.condExpect Bd b indU := by
    unfold FiniteIsingModel.expect
    rw [sum_univ_by_pin Bd]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold FiniteIsingModel.condExpect FiniteIsingModel.prob
    rw [← Finset.sum_div]
    have hZB := (pin_weight_pos M Bd b).ne'
    have hL : (∑ σ ∈ pinConfigs Bd b, M.weight σ / M.partFn * indU σ) =
        (∑ σ ∈ pinConfigs Bd b, M.weight σ * indU σ) / M.partFn := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hL]; field_simp [hZB, hMpos.ne']
  have hb_wsum : (∑ b : SpinConfig Bd, ∑ σ ∈ pinConfigs Bd b, M.prob σ) = 1 := by
    rw [← sum_univ_by_pin Bd]
    unfold FiniteIsingModel.prob
    rw [← Finset.sum_div]
    exact div_self hMpos.ne'
  have hb_bounds : m_e ≤ M.expect indU ∧ M.expect indU ≤ M_e := by
    rw [hb_mix]
    have hwnn : ∀ b, 0 ≤ ∑ σ ∈ pinConfigs Bd b, M.prob σ := fun b =>
      Finset.sum_nonneg fun σ _ => (finiteIsing_prob_pos M σ).le
    constructor
    · calc m_e = (∑ b : SpinConfig Bd, ∑ σ ∈ pinConfigs Bd b, M.prob σ) * m_e := by rw [hb_wsum, one_mul]
        _ = ∑ b : SpinConfig Bd, (∑ σ ∈ pinConfigs Bd b, M.prob σ) * m_e := Finset.sum_mul _ _ _
        _ ≤ ∑ b : SpinConfig Bd, (∑ σ ∈ pinConfigs Bd b, M.prob σ) * M.condExpect Bd b indU :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hbd b).1 (hwnn b)
    · calc (∑ b : SpinConfig Bd, (∑ σ ∈ pinConfigs Bd b, M.prob σ) * M.condExpect Bd b indU)
          ≤ ∑ b : SpinConfig Bd, (∑ σ ∈ pinConfigs Bd b, M.prob σ) * M_e :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hbd b).2 (hwnn b)
        _ = (∑ b : SpinConfig Bd, ∑ σ ∈ pinConfigs Bd b, M.prob σ) * M_e := (Finset.sum_mul _ _ _).symm
        _ = M_e := by rw [hb_wsum, one_mul]
  have hrew : M.jointMarginalProb U Y (fun _ => e) y /
        ((∑ σ ∈ pinConfigs Y y, M.prob σ) * (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ)) =
      M.condExpect Y y indU / M.expect indU := by
    rw [← div_div, ha_eq, hb_eq]
  rw [hrew]
  exact abs_div_sub_one_le_of_mem_Icc hm_pos ha_bounds.1 ha_bounds.2 hb_bounds.1 hb_bounds.2

/-- Stationarity & stochasticity of `P ^ n` with respect to `π = ξ²` from `IsConcreteTorusSpectrum`. -/
lemma concrete_markov_pow_row_and_stationary (w1 w2 R : ℕ) [NeZero (w1 * R)] [NeZero (w2 * R)]
    (β h : ℝ) {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ)
    (hC : IsConcreteTorusSpectrum w1 w2 R β h S lam ξ) (n : ℕ) :
    let P := markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ
    let π := stationaryLawOfPerron ξ
    (∀ s0, (∑ sn, (P ^ n) s0 sn) = 1) ∧
    (∀ sn, (∑ s0, π s0 * (P ^ n) s0 sn) = π sn) := by
  let Λ := TorusRow w1 w2 R
  let T := torusTransferMatrix w1 w2 R β h
  let P := markovKernelOfPerron T lam ξ
  let π := stationaryLawOfPerron ξ
  obtain ⟨v, hv0, _, hv_eig⟩ := hC.exists_eigenbasis
  have hTξ : Matrix.mulVec T ξ = lam • ξ := by
    have h0 := hv_eig ⟨0, hM⟩
    rw [hv0, S.vacuum, neg_zero, zero_div, Real.exp_zero, mul_one] at h0
    exact h0
  have hTsymm : ∀ a b, T a b = T b a := fun a b => by
    unfold T torusTransferMatrix
    congr 1
    have hmul : (∑ i : Λ, spinVal (a i) * spinVal (b i)) = ∑ i : Λ, spinVal (b i) * spinVal (a i) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hmul]; ring
  have hP1 : ∀ s0, (∑ sn, P s0 sn) = 1 := fun s0 => by
    have hrow := congrFun hTξ s0
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
    unfold P markovKernelOfPerron
    rw [← Finset.sum_div]
    have hnum : (∑ sn, ξ sn * T s0 sn) = lam * ξ s0 := by
      calc (∑ sn, ξ sn * T s0 sn) = ∑ sn, T s0 sn * ξ sn := Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = lam * ξ s0 := hrow
    rw [hnum, div_self (mul_ne_zero hC.lam_pos.ne' (hC.ξ_pos s0).ne')]
  have hPrev : ∀ a b, π a * P a b = π b * P b a := fun a b => by
    unfold π stationaryLawOfPerron P markovKernelOfPerron
    rw [hTsymm a b]
    have ha := (hC.ξ_pos a).ne'
    have hb := (hC.ξ_pos b).ne'
    have hl := hC.lam_pos.ne'
    field_simp [ha, hb, hl]
  have hPn_row : ∀ m s0, (∑ sn, (P ^ m) s0 sn) = 1 := by
    intro m
    induction m with
    | zero =>
      intro s0
      simp [Matrix.one_apply]
    | succ k ih =>
      intro s0
      rw [pow_succ]
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hinner : ∀ x, (∑ sn, (P ^ k) s0 x * P x sn) = (P ^ k) s0 x := fun x => by
        rw [← Finset.mul_sum, hP1 x, mul_one]
      simp_rw [hinner]
      exact ih s0
  have hPn_stat : ∀ m sn, (∑ s0, π s0 * (P ^ m) s0 sn) = π sn := by
    intro m
    induction m with
    | zero =>
      intro sn
      simp [Matrix.one_apply]
    | succ k ih =>
      intro sn
      rw [pow_succ]
      simp_rw [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ x, (∑ s0, π s0 * ((P ^ k) s0 x * P x sn)) = π x * P x sn := fun x => by
        have hrew : (∑ s0, π s0 * ((P ^ k) s0 x * P x sn)) = (∑ s0, π s0 * (P ^ k) s0 x) * P x sn := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s0 _ => by ring
        rw [hrew, ih x]
      simp_rw [hinner]
      have hrev : (∑ x, π x * P x sn) = ∑ x, π sn * P sn x :=
        Finset.sum_congr rfl fun x _ => hPrev x sn
      rw [hrev, ← Finset.mul_sum, hP1 sn, mul_one]
  exact ⟨hPn_row n, hPn_stat n⟩

/-- Exact `t → ∞` Perron limit of the finite-box two-row covariance and `L¹` norm on `TorusBox`:
for any row observables `g, f : SpinConfig (TorusRow w1 w2 R) → ℝ` where `f` is centered under
`π = ξ²`, as `t → ∞` we have:
1. `M_t.cov (fun σ => g (slice 0 σ)) (fun σ => f (slice n σ)) → ∑ s0, ∑ sn, π s0 * (P ^ n) s0 sn * g s0 * f sn`,
2. `M_t.expect (fun σ => |f (slice n σ)|) → ∑ sn, π sn * |f sn|`. -/
theorem torusBox_two_row_cov_and_abs_tendsto (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2)
    (hR : 3 ≤ R) (β h : ℝ)
    [NeZero (w1 * R)] [NeZero (w2 * R)]
    {M : ℕ} {hM : 0 < M}
    (S : TransferSpectrum M hM) (lam : ℝ) (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ)
    (hC : IsConcreteTorusSpectrum w1 w2 R β h S lam ξ)
    (Mbox : ∀ (t : ℕ) (ht : 1 ≤ t),
      letI : NeZero (t * R) := neZero_mul_of_ge ht hR
      FiniteIsingModel (TorusBox w1 w2 t R))
    (hMbox : ∀ (t : ℕ) (ht : 1 ≤ t),
      letI : NeZero (t * R) := neZero_mul_of_ge ht hR
      ∀ σ, (Mbox t ht).hamiltonian σ = torusBoxHamiltonian w1 w2 t R β h σ)
    (n : ℕ) (hn0 : 0 < n)
    (g f : SpinConfig (TorusRow w1 w2 R) → ℝ)
    (hf_cent : (∑ s, stationaryLawOfPerron ξ s * f s) = 0) :
    let P := markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ
    let π := stationaryLawOfPerron ξ
    Filter.Tendsto
      (fun t : ℕ =>
        if ht : 1 ≤ t then
          letI : NeZero (t * R) := neZero_mul_of_ge ht hR
          (Mbox t ht).cov
            (fun σ => g (fun i => σ (i.1, i.2, 0)))
            (fun σ => f (fun i => σ (i.1, i.2, (n : ZMod (t * R)))))
        else 0)
      Filter.atTop
      (nhds (∑ s0, ∑ sn, π s0 * (P ^ n) s0 sn * g s0 * f sn)) ∧
    Filter.Tendsto
      (fun t : ℕ =>
        if ht : 1 ≤ t then
          letI : NeZero (t * R) := neZero_mul_of_ge ht hR
          (Mbox t ht).expect (fun σ => |f (fun i => σ (i.1, i.2, (n : ZMod (t * R))))|)
        else 0)
      Filter.atTop
      (nhds (∑ sn, π sn * |f sn|)) := by
  let P := markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ
  let π := stationaryLawOfPerron ξ
  let pJoint : ℕ → SpinConfig (TorusRow w1 w2 R) → SpinConfig (TorusRow w1 w2 R) → ℝ :=
    fun t s0 sn =>
      if ht : 1 ≤ t then
        letI : NeZero (t * R) := neZero_mul_of_ge ht hR
        ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
            (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s0 ∧
            (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = sn),
          (Mbox t ht).prob σ
      else 0
  have hpLim : ∀ s0 sn, Filter.Tendsto (fun t => pJoint t s0 sn) Filter.atTop (nhds (π s0 * (P ^ n) s0 sn)) :=
    fun s0 sn => torusBox_two_row_joint_tendsto_markov w1 w2 R hw1 hw2 hR β h S lam ξ hC Mbox hMbox n hn0 s0 sn
  have hexpect_two : ∀ (t : ℕ) (ht : 1 ≤ t)
      (H : SpinConfig (TorusRow w1 w2 R) → SpinConfig (TorusRow w1 w2 R) → ℝ),
      letI : NeZero (t * R) := neZero_mul_of_ge ht hR
      (Mbox t ht).expect (fun σ =>
        H (fun i => σ (i.1, i.2, 0)) (fun i => σ (i.1, i.2, (n : ZMod (t * R))))) =
      ∑ s0, ∑ sn, pJoint t s0 sn * H s0 sn := by
    intro t ht H
    let _ : NeZero (t * R) := neZero_mul_of_ge ht hR
    unfold FiniteIsingModel.expect
    rw [← Fintype.sum_prod_type']
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : SpinConfig (TorusBox w1 w2 t R) =>
        ((fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)),
         (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R))))))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ⟨s0, sn⟩ _ => ?_
    dsimp [pJoint]
    simp only [ht, ↓reduceDIte, Finset.sum_mul]
    refine Finset.sum_congr ?_ fun σ hσ => ?_
    · ext σ; simp [Prod.mk.injEq]
    · obtain ⟨h0, hn'⟩ := (Finset.mem_filter.mp hσ).2
      rw [h0, hn']
  have hlim_two : ∀ H : SpinConfig (TorusRow w1 w2 R) → SpinConfig (TorusRow w1 w2 R) → ℝ,
      Filter.Tendsto
        (fun t : ℕ =>
          if ht : 1 ≤ t then
            letI : NeZero (t * R) := neZero_mul_of_ge ht hR
            (Mbox t ht).expect (fun σ =>
              H (fun i => σ (i.1, i.2, 0)) (fun i => σ (i.1, i.2, (n : ZMod (t * R)))))
          else 0)
        Filter.atTop
        (nhds (∑ s0, ∑ sn, π s0 * (P ^ n) s0 sn * H s0 sn)) := by
    intro H
    have hsum : Filter.Tendsto (fun t => ∑ s0, ∑ sn, pJoint t s0 sn * H s0 sn)
        Filter.atTop (nhds (∑ s0, ∑ sn, π s0 * (P ^ n) s0 sn * H s0 sn)) :=
      tendsto_finsetSum _ fun s0 _ => tendsto_finsetSum _ fun sn _ => (hpLim s0 sn).mul tendsto_const_nhds
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    simp only [ht, ↓reduceDIte]
    exact (hexpect_two t ht H).symm
  obtain ⟨hPn_row, hPn_stat⟩ := concrete_markov_pow_row_and_stationary w1 w2 R β h S lam ξ hC n
  have hlim_gf := hlim_two (fun s0 sn => g s0 * f sn)
  have hlim_g := hlim_two (fun s0 _ => g s0)
  have hlim_f := hlim_two (fun _ sn => f sn)
  have hlim_abs := hlim_two (fun _ sn => |f sn|)
  have hEf_zero : (∑ s0, ∑ sn, π s0 * (P ^ n) s0 sn * f sn) = 0 := by
    rw [Finset.sum_comm]
    have hinner : ∀ sn, (∑ s0, π s0 * (P ^ n) s0 sn * f sn) = π sn * f sn := fun sn => by
      rw [← Finset.sum_mul, hPn_stat sn]
    simp_rw [hinner]; exact hf_cent
  have hEabs_eq : (∑ s0, ∑ sn, π s0 * (P ^ n) s0 sn * |f sn|) = ∑ sn, π sn * |f sn| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sn _ => by rw [← Finset.sum_mul, hPn_stat sn]
  constructor
  · have hsub := hlim_gf.sub (hlim_g.mul hlim_f)
    rw [hEf_zero, mul_zero, sub_zero] at hsub
    have hlim_rew : (∑ s0, ∑ sn, π s0 * (P ^ n) s0 sn * (g s0 * f sn)) =
        ∑ s0, ∑ sn, π s0 * (P ^ n) s0 sn * g s0 * f sn :=
      Finset.sum_congr rfl fun s0 _ => Finset.sum_congr rfl fun sn _ => by ring
    rw [hlim_rew] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    simp only [ht, ↓reduceDIte]
    rfl
  · rw [hEabs_eq] at hlim_abs
    exact hlim_abs

/-- Direct `hpatch_martingale`-FREE Theorem 3.1 → Lemma 4.4 sharp-gap theorem (P786–804):
combining finite-`TorusBox` patch martingale revelation (`finite_ising_patch_martingale_cov_le_sum_pinOsc`),
exact Bayes pin bound (`finite_ising_pinOsc_le_bayes_ratio`), DLR extremal-boundary ratio bound
(`finite_ising_dlr_extremal_boundary_ratio`), exact `t → ∞` cyclic Perron limit
(`torusBox_two_row_cov_and_abs_tendsto`), and Theorem 3.1 (`thm31_to_cylinder_sharp_gap_proof`),
proves `(spec k w hw).HasGapAtLeast γ` for every `0 < γ < E.ν` from ONLY the local finite-box
DLR boundary specification on `≤ C_pat w²` row-`0` patches (completely discharging `hpatch_martingale`
and requiring NO long-time boundary-weight limits!). -/
theorem thm31_finite_box_dlr_to_cylinder_sharp_gap_proof {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq) (γ : ℝ) (hγ0 : 0 < γ) (hγν : γ < E.ν)
    (spec : ∀ (k w : ℕ) (hw : 1 ≤ w),
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      TransferSpectrum (Fintype.card (SpinConfig (TorusRow w w (seq.R k)))) Fintype.card_pos)
    (lam : ℕ → ∀ w : ℕ, 1 ≤ w → ℝ)
    (ξ : ∀ (k w : ℕ) (hw : 1 ≤ w),
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      SpinConfig (TorusRow w w (seq.R k)) → ℝ)
    (hConcrete : ∀ (k w : ℕ) (hw : 1 ≤ w),
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      IsConcreteTorusSpectrum w w (seq.R k) (seq.β k) (seq.h k)
        (spec k w hw) (lam k w hw) (ξ k w hw))
    (C_pat : ℝ) (hCpat : 0 < C_pat) (k_pat w_pat : ℕ)
    /- Local finite-box DLR specification on `TorusBox w w t R` (`l = w / 4`, `n = R l`):
 for all large `k, w`, row `0` partitions into `p ≤ C_pat w²` disjoint patches `U_j` (`j : Fin p`),
 each with fixed `t`-independent bulk events `A_p j e ∈ E.EventB k (l - 1) (g_p j)` and finite
 boundary events `D_p j b` (`b : BIdx j`, `Nonempty (BIdx j)`), such that for all sufficiently
 large `t` on the concrete `TorusBox` Ising model `M_t`, each patch `U_j` lies inside a separating
 interior+boundary `(Int_j, Bd_j)` disjoint from row `n = R l` whose conditional law
 `P_{M_t}(U_j ≡ e | Bd_j = b)` is realized by one of the fixed bulk boundary conditional
 probabilities `P_k(A_p j e ∩ D_p j (idx b)) / P_k(D_p j (idx b))`. -/
    (hlocal_dlr : ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → w_pat ≤ w →
      letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
      let l : ℕ := w / 4
      let d : ℝ := (l : ℝ) - 1
      ∃ (p : ℕ) (g_p : Fin p → E.Geom k d)
        (A_p : Fin p → Bool → Set (E.Ω k))
        (BIdx : Fin p → Type) (_ : ∀ j, Fintype (BIdx j)) (_ : ∀ j, Nonempty (BIdx j))
        (D_p : ∀ j, BIdx j → Set (E.Ω k)) (t0 : ℕ),
        (p : ℝ) ≤ C_pat * (w : ℝ) ^ 2 ∧
        (∀ j e, A_p j e ∈ E.EventB k d (g_p j) ∧ 0 < (E.prob k (A_p j e)).toReal) ∧
        (∀ j b, @MeasurableSet (E.Ω k) (MeasurableSpace.generateFrom (E.FinCylU k d (g_p j))) (D_p j b) ∧
                0 < (E.prob k (D_p j b)).toReal ∧
                0 < (E.prob k (A_p j true ∩ D_p j b)).toReal ∧
                0 < (E.prob k (A_p j false ∩ D_p j b)).toReal) ∧
        ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t →
          letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
          ∀ (Mbox : FiniteIsingModel (TorusBox w w t (seq.R k))),
            (∀ σ, Mbox.hamiltonian σ = torusBoxHamiltonian w w t (seq.R k) (seq.β k) (seq.h k) σ) →
            ∃ (U Int Bd : Fin p → Finset (TorusBox w w t (seq.R k))),
              (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
              (Finset.univ.biUnion U = Finset.univ.filter (fun x : TorusBox w w t (seq.R k) => x.2.2 = 0)) ∧
              let RowN : Finset (TorusBox w w t (seq.R k)) :=
                Finset.univ.filter (fun x => x.2.2 = ((seq.R k * l : ℕ) : ZMod (t * seq.R k)))
              ∀ j : Fin p,
                U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧ Disjoint (Int j) RowN ∧ Disjoint (Bd j) RowN ∧
                (∀ x ∈ Int j, ∀ y : TorusBox w w t (seq.R k), y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
                ∀ (e : Bool) (b : SpinConfig (Bd j)),
                  ∃ idx : BIdx j,
                    Mbox.condExpect (Bd j) b
                      (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) =
                    (E.prob k (A_p j e ∩ D_p j idx)).toReal / (E.prob k (D_p j idx)).toReal) :
    ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
      (spec k w hw).HasGapAtLeast γ := by
  -- Directly discharge `hpatch_martingale` in `thm31_to_cylinder_sharp_gap_proof` with `2 * C_pat`!
  refine thm31_to_cylinder_sharp_gap_proof E γ hγ0 hγν spec lam ξ hConcrete
    (2 * C_pat) (by linarith) k_pat (max w_pat 4) ?_
  intro k w hw hk hw_ge
  have hw_pat : w_pat ≤ w := le_trans (le_max_left _ _) hw_ge
  have hw4 : 4 ≤ w := le_trans (le_max_right _ _) hw_ge
  let _ : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
  let l : ℕ := w / 4
  have hl_pos : 0 < l := by dsimp [l]; omega
  have hRl_pos : 0 < seq.R k * l := Nat.mul_pos (seq.R_pos k) hl_pos
  let d : ℝ := (l : ℝ) - 1
  let P := markovKernelOfPerron (torusTransferMatrix w w (seq.R k) (seq.β k) (seq.h k))
    (lam k w hw) (ξ k w hw)
  let π := stationaryLawOfPerron (ξ k w hw)
  dsimp only
  intro ψ hψ_mono hψ_cent
  obtain ⟨p, g_p, A_p, BIdx, _, hBne, D_p, t0, hp_le, hA_p, hD_p, hbox_dlr⟩ :=
    hlocal_dlr k w hw hk hw_pat
  -- For each patch `j` and sign `e`, pick extremal bulk boundary indices `bMin j e, bMax j e`
  let uVal : ∀ j : Fin p, Bool → BIdx j → ℝ := fun j e b =>
    (E.prob k (A_p j e ∩ D_p j b)).toReal / (E.prob k (D_p j b)).toReal
  have huVal_pos : ∀ j e b, 0 < uVal j e b := fun j e b => by
    dsimp [uVal]
    cases e
    · exact div_pos (hD_p j b).2.2.2 (hD_p j b).2.1
    · exact div_pos (hD_p j b).2.2.1 (hD_p j b).2.1
  have hexist_ext : ∀ (j : Fin p) (e : Bool),
      ∃ bMin bMax : BIdx j,
        (∀ b : BIdx j, uVal j e bMin ≤ uVal j e b) ∧
        (∀ b : BIdx j, uVal j e b ≤ uVal j e bMax) := fun j e => by
    have hne : (Finset.univ : Finset (BIdx j)).Nonempty := Finset.univ_nonempty_iff.mpr (hBne j)
    obtain ⟨bMin, _, hbMin⟩ := Finset.exists_min_image Finset.univ (uVal j e) hne
    obtain ⟨bMax, _, hbMax⟩ := Finset.exists_max_image Finset.univ (uVal j e) hne
    exact ⟨bMin, bMax, fun b => hbMin b (Finset.mem_univ b), fun b => hbMax b (Finset.mem_univ b)⟩
  choose bMin bMax hbMin hbMax using hexist_ext
  -- For each patch `j`, pick the sign `eStar j` maximizing `uVal j e (bMax j e) / uVal j e (bMin j e) - 1`
  let eStar : Fin p → Bool := fun j =>
    if uVal j false (bMax j false) / uVal j false (bMin j false) - 1 ≤
       uVal j true (bMax j true) / uVal j true (bMin j true) - 1
    then true else false
  let η : Fin p → ℝ := fun j =>
    uVal j (eStar j) (bMax j (eStar j)) / uVal j (eStar j) (bMin j (eStar j)) - 1
  have hη_ge : ∀ (j : Fin p) (e : Bool),
      uVal j e (bMax j e) / uVal j e (bMin j e) - 1 ≤ η j := fun j e => by
    dsimp [η, eStar]
    split_ifs with hcmp
    · cases e
      · exact hcmp
      · exact le_rfl
    · cases e
      · exact le_rfl
      · linarith
  have hη_nn : ∀ j : Fin p, 0 ≤ η j := fun j => by
    have h1 : uVal j (eStar j) (bMin j (eStar j)) ≤ uVal j (eStar j) (bMax j (eStar j)) :=
      hbMax j (eStar j) (bMin j (eStar j))
    have h2 : 1 ≤ uVal j (eStar j) (bMax j (eStar j)) / uVal j (eStar j) (bMin j (eStar j)) :=
      (one_le_div (huVal_pos j (eStar j) (bMin j (eStar j)))).mpr h1
    dsimp [η]; linarith
  -- Construct concrete `Mbox t ht` for every `t ≥ 1` via `torusBox_is_finiteIsingModel_proof`
  have hex_box : ∀ (t : ℕ) (ht : 1 ≤ t),
      letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
      ∃ Mbox : FiniteIsingModel (TorusBox w w t (seq.R k)),
        ∀ σ, Mbox.hamiltonian σ = torusBoxHamiltonian w w t (seq.R k) (seq.β k) (seq.h k) σ := fun t ht => by
    obtain ⟨Mbox, hham, _⟩ := torusBox_is_finiteIsingModel_proof w w t (seq.R k) hw hw ht
      (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k)
    exact ⟨Mbox, hham⟩
  choose Mbox hMbox using hex_box
  -- Finite-box inequality for every `t ≥ max t0 1`
  have hcov_finite : ∀ (t : ℕ) (ht_ge : max t0 1 ≤ t),
      let ht : 1 ≤ t := le_trans (le_max_right _ _) ht_ge
      letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
      (Mbox t ht).cov
        (fun σ => realSgn (ψ (fun i => σ (i.1, i.2, 0))))
        (fun σ => ψ (fun i => σ (i.1, i.2, ((seq.R k * l : ℕ) : ZMod (t * seq.R k))))) ≤
      (∑ j : Fin p, 2 * η j) *
        (Mbox t ht).expect (fun σ => |ψ (fun i => σ (i.1, i.2, ((seq.R k * l : ℕ) : ZMod (t * seq.R k))))|) := by
    intro t ht_ge
    have ht : 1 ≤ t := le_trans (le_max_right _ _) ht_ge
    have ht0 : t0 ≤ t := le_trans (le_max_left _ _) ht_ge
    let _ : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
    obtain ⟨U, Int, Bd, hU_disj, hU_union, hpatch⟩ := hbox_dlr t ht ht0 (Mbox t ht) (hMbox t ht)
    let RowN : Finset (TorusBox w w t (seq.R k)) :=
      Finset.univ.filter (fun x => x.2.2 = ((seq.R k * l : ℕ) : ZMod (t * seq.R k)))
    let G : SpinConfig (TorusBox w w t (seq.R k)) → ℝ :=
      fun σ => realSgn (ψ (fun i => σ (i.1, i.2, 0)))
    let F : SpinConfig (TorusBox w w t (seq.R k)) → ℝ :=
      fun σ => ψ (fun i => σ (i.1, i.2, ((seq.R k * l : ℕ) : ZMod (t * seq.R k))))
    have hG_loc : ∀ σ₁ σ₂, (∀ v ∈ Finset.univ.biUnion U, σ₁ v = σ₂ v) → G σ₁ = G σ₂ := by
      intro σ₁ σ₂ h
      dsimp [G]; congr 1; congr 1; funext i
      exact h (i.1, i.2, 0) (by rw [hU_union]; simp)
    have hG_bd : ∀ σ, |G σ| ≤ 1 := fun σ => by
      dsimp [G, realSgn]; split_ifs <;> norm_num
    have hF_mono : Monotone F := fun σ₁ σ₂ hle => hψ_mono fun i => hle (i.1, i.2, _)
    have hF_loc : ∀ σ₁ σ₂, (∀ v ∈ RowN, σ₁ v = σ₂ v) → F σ₁ = F σ₂ := fun σ₁ σ₂ h => by
      dsimp [F]; congr 1; funext i
      exact h (i.1, i.2, ((seq.R k * l : ℕ) : ZMod (t * seq.R k))) (by simp [RowN])
    have hmart := finite_ising_patch_martingale_cov_le_sum_pinOsc (Mbox t ht) U hU_disj G F
      hG_loc hG_bd hF_mono
    have hpin_le : ∀ j : Fin p, (Mbox t ht).pinOsc F (U j) ≤ 2 * η j * (Mbox t ht).expect (fun σ => |F σ|) := by
      intro j
      obtain ⟨hU_sub, hIB, hIY, hBY, hsep, hdlr_eq⟩ := hpatch j
      have hUY : Disjoint (U j) RowN := Disjoint.mono_left hU_sub hIY
      refine finite_ising_pinOsc_le_bayes_ratio (Mbox t ht) (U j) RowN hUY F hF_loc (η j) (hη_nn j) ?_
      intro e y
      have hbd : ∀ b : SpinConfig (Bd j),
          uVal j e (bMin j e) ≤ (Mbox t ht).condExpect (Bd j) b
            (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) ∧
          (Mbox t ht).condExpect (Bd j) b
            (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) ≤ uVal j e (bMax j e) := by
        intro b
        obtain ⟨idx, hidx⟩ := hdlr_eq e b
        rw [hidx]
        exact ⟨hbMin j e idx, hbMax j e idx⟩
      have hrat := finite_ising_dlr_extremal_boundary_ratio (Mbox t ht) (U j) (Int j) (Bd j) RowN
        hU_sub hIB hIY hBY hsep e (uVal j e (bMin j e)) (uVal j e (bMax j e))
        (huVal_pos j e (bMin j e)) hbd y
      exact le_trans hrat (hη_ge j e)
    calc (Mbox t ht).cov G F
        ≤ |(Mbox t ht).cov G F| := le_abs_self _
      _ ≤ ∑ j : Fin p, (Mbox t ht).pinOsc F (U j) := hmart
      _ ≤ ∑ j : Fin p, 2 * η j * (Mbox t ht).expect (fun σ => |F σ|) :=
          Finset.sum_le_sum fun j _ => hpin_le j
      _ = (∑ j : Fin p, 2 * η j) * (Mbox t ht).expect (fun σ => |F σ|) := (Finset.sum_mul _ _ _).symm
  -- Pass the scalar inequality to `t → ∞` using `torusBox_two_row_cov_and_abs_tendsto`!
  obtain ⟨hlim_cov, hlim_abs⟩ := torusBox_two_row_cov_and_abs_tendsto w w (seq.R k) hw hw
    (seq.R_ge_three k) (seq.β k) (seq.h k) (spec k w hw) (lam k w hw) (ξ k w hw) (hConcrete k w hw)
    Mbox hMbox (seq.R k * l) hRl_pos (fun s => realSgn (ψ s)) ψ hψ_cent
  have hcov_inf : (∑ s0, ∑ sn, π s0 * (P ^ (seq.R k * l)) s0 sn * realSgn (ψ s0) * ψ sn) ≤
      (∑ j : Fin p, 2 * η j) * (∑ s, π s * |ψ s|) := by
    refine le_of_tendsto_of_tendsto hlim_cov (tendsto_const_nhds.mul hlim_abs) ?_
    filter_upwards [Filter.eventually_ge_atTop (max t0 1)] with t ht_ge
    have ht : 1 ≤ t := le_trans (le_max_right _ _) ht_ge
    simp only [ht, ↓reduceDIte]
    exact hcov_finite t ht_ge
  -- Supply the `P_idx = Fin p`, `I₁ = I₂ = PUnit` fixed extremal-boundary witnesses!
  refine ⟨Fin p, inferInstance,
    (fun _ => 2 * ∑ s, π s * |ψ s|),
    g_p,
    (fun j => A_p j (eStar j)),
    (fun _ => PUnit), (fun _ => PUnit),
    (fun _ => inferInstance), (fun _ => inferInstance),
    (fun _ _ => 1), (fun j _ => D_p j (bMax j (eStar j))),
    (fun _ _ => 1), (fun j _ => D_p j (bMin j (eStar j))),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ =>
      mul_nonneg (sq_nonneg _) (abs_nonneg _))
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hEabs_nn : 0 ≤ ∑ s, π s * |ψ s| := Finset.sum_nonneg fun s _ =>
      mul_nonneg (sq_nonneg _) (abs_nonneg _)
    calc (p : ℝ) * (2 * ∑ s, π s * |ψ s|)
        = 2 * (p : ℝ) * (∑ s, π s * |ψ s|) := by ring
      _ ≤ 2 * (C_pat * (w : ℝ) ^ 2) * (∑ s, π s * |ψ s|) := by
          exact mul_le_mul_of_nonneg_right (by linarith) hEabs_nn
      _ = 2 * C_pat * (w : ℝ) ^ 2 * (∑ s, π s * |ψ s|) := by ring
  · intro j; exact hA_p j (eStar j)
  · intro j
    refine ⟨fun _ => by norm_num, by simp,
      fun _ => (hD_p j (bMax j (eStar j))).1,
      fun _ => (hD_p j (bMax j (eStar j))).2.1⟩
  · intro j
    refine ⟨fun _ => by norm_num, by simp,
      fun _ => (hD_p j (bMin j (eStar j))).1,
      fun _ => (hD_p j (bMin j (eStar j))).2.1⟩
  · refine le_trans hcov_inf (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fintype.sum_unique, one_mul]
    have hη_abs : |uVal j (eStar j) (bMax j (eStar j)) / uVal j (eStar j) (bMin j (eStar j)) - 1| = η j :=
      abs_of_nonneg (hη_nn j)
    change 2 * η j * (∑ s, π s * |ψ s|) =
      2 * (∑ s, π s * |ψ s|) *
        |uVal j (eStar j) (bMax j (eStar j)) / uVal j (eStar j) (bMin j (eStar j)) - 1|
    rw [hη_abs]; ring

end IsingStableParticles.Proofs
