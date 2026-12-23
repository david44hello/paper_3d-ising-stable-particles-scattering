-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.FiniteIsing
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Defs.Wave2Defs
public import IsingStableParticles.Defs.Wave3Defs
public import IsingStableParticles.Proofs.BulkExteriorCore
public import IsingStableParticles.Proofs.FiniteIsing
public import IsingStableParticles.Proofs.TorusTransfer
public import IsingStableParticles.Proofs.TorusCounting
public import IsingStableParticles.Proofs.SpectralScattering
public import IsingStableParticles.Proofs.Wave2FiniteIsingBridge
public import IsingStableParticles.Proofs.Wave3RowTransfer
public import IsingStableParticles.Proofs.Wave3PrefixAndUnification

@[expose] public section

namespace IsingStableParticles.Proofs

open scoped BigOperators Matrix

/-! ### Helper: Canonical `torusBoxModel` Hamiltonian & Separation Properties -/

/-- Exact Hamiltonian identity for `torusBoxModel`: matches `torusBoxHamiltonian` identically. -/
lemma torusBoxModel_hamiltonian_eq (w1 w2 t R : ℕ)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R)
    [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)]
    (β h : ℝ) (hβ : 0 ≤ β) (σ : SpinConfig (TorusBox w1 w2 t R)) :
    (torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ).hamiltonian σ =
      torusBoxHamiltonian w1 w2 t R β h σ := by
  let B := TorusBox w1 w2 t R
  let M := torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ
  unfold FiniteIsingModel.hamiltonian torusBoxHamiltonian
  have hfield : (∑ x : B, M.h x * spinVal (σ x)) = h * ∑ x : B, spinVal (σ x) := by
    dsimp [M, torusBoxModel]; rw [Finset.mul_sum]
  have hbond : (∑ x : B, ∑ y : B, M.J x y * spinVal (σ x) * spinVal (σ y)) =
      2 * β * ∑ x : B,
        (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2)) +
         spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2)) +
         spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1))) := by
    have ha1 : ∀ x : B, (∑ y : B, (if y = (x.1 + 1, x.2.1, x.2.2) then β else 0) *
        spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2))) := by
      intro x; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hb1 : ∀ x : B, (∑ y : B, (if x = (y.1 + 1, y.2.1, y.2.2) then β else 0) *
        spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ (x.1 - 1, x.2.1, x.2.2)) * spinVal (σ x)) := by
      intro x
      have hiff : ∀ y : B, (x = (y.1 + 1, y.2.1, y.2.2)) ↔ y = (x.1 - 1, x.2.1, x.2.2) := by
        intro ⟨a, b, c⟩; constructor <;> intro heq <;> cases heq <;> ext <;> simp
      simp_rw [hiff]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have ha2 : ∀ x : B, (∑ y : B, (if y = (x.1, x.2.1 + 1, x.2.2) then β else 0) *
        spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2))) := by
      intro x; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hb2 : ∀ x : B, (∑ y : B, (if x = (y.1, y.2.1 + 1, y.2.2) then β else 0) *
        spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ (x.1, x.2.1 - 1, x.2.2)) * spinVal (σ x)) := by
      intro x
      have hiff : ∀ y : B, (x = (y.1, y.2.1 + 1, y.2.2)) ↔ y = (x.1, x.2.1 - 1, x.2.2) := by
        intro ⟨a, b, c⟩; constructor <;> intro heq <;> cases heq <;> ext <;> simp
      simp_rw [hiff]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have ha3 : ∀ x : B, (∑ y : B, (if y = (x.1, x.2.1, x.2.2 + 1) then β else 0) *
        spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1))) := by
      intro x; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hb3 : ∀ x : B, (∑ y : B, (if x = (y.1, y.2.1, y.2.2 + 1) then β else 0) *
        spinVal (σ x) * spinVal (σ y)) = β * (spinVal (σ (x.1, x.2.1, x.2.2 - 1)) * spinVal (σ x)) := by
      intro x
      have hiff : ∀ y : B, (x = (y.1, y.2.1, y.2.2 + 1)) ↔ y = (x.1, x.2.1, x.2.2 - 1) := by
        intro ⟨a, b, c⟩; constructor <;> intro heq <;> cases heq <;> ext <;> simp
      simp_rw [hiff]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hs1 : (∑ x : B, β * (spinVal (σ (x.1 - 1, x.2.1, x.2.2)) * spinVal (σ x))) =
        ∑ x : B, β * (spinVal (σ x) * spinVal (σ (x.1 + 1, x.2.1, x.2.2))) :=
      Fintype.sum_equiv ⟨fun ⟨a, b, c⟩ => (a - 1, b, c), fun ⟨a, b, c⟩ => (a + 1, b, c),
        fun ⟨a, b, c⟩ => by ext <;> simp, fun ⟨a, b, c⟩ => by ext <;> simp⟩ _ _ fun ⟨_, _, _⟩ => by simp
    have hs2 : (∑ x : B, β * (spinVal (σ (x.1, x.2.1 - 1, x.2.2)) * spinVal (σ x))) =
        ∑ x : B, β * (spinVal (σ x) * spinVal (σ (x.1, x.2.1 + 1, x.2.2))) :=
      Fintype.sum_equiv ⟨fun ⟨a, b, c⟩ => (a, b - 1, c), fun ⟨a, b, c⟩ => (a, b + 1, c),
        fun ⟨a, b, c⟩ => by ext <;> simp, fun ⟨a, b, c⟩ => by ext <;> simp⟩ _ _ fun ⟨_, _, _⟩ => by simp
    have hs3 : (∑ x : B, β * (spinVal (σ (x.1, x.2.1, x.2.2 - 1)) * spinVal (σ x))) =
        ∑ x : B, β * (spinVal (σ x) * spinVal (σ (x.1, x.2.1, x.2.2 + 1))) :=
      Fintype.sum_equiv ⟨fun ⟨a, b, c⟩ => (a, b, c - 1), fun ⟨a, b, c⟩ => (a, b, c + 1),
        fun ⟨a, b, c⟩ => by ext <;> simp, fun ⟨a, b, c⟩ => by ext <;> simp⟩ _ _ fun ⟨_, _, _⟩ => by simp
    dsimp [M, torusBoxModel]
    simp_rw [add_mul, Finset.sum_add_distrib, ha1, hb1, ha2, hb2, ha3, hb3]
    rw [hs1, hs2, hs3]; simp only [← Finset.mul_sum]; ring
  rw [hbond, hfield]; ring

/-- Canonical `torusBoxModel` two-midpoint separation lemma matching `Defs/Wave3Defs.lean` sets. -/
lemma torusBoxModel_two_midpoint_separate (w1 w2 t R : ℕ)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R)
    [NeZero (w1 * R)] [NeZero (w2 * R)] [NeZero (t * R)]
    (β h : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn2 : 2 ≤ n) (hN_ge : n + 2 ≤ t * R) :
    torusBoxRow0 w1 w2 t R ⊆ torusBoxIntArc w1 w2 t R n ∧
    Disjoint (torusBoxIntArc w1 w2 t R n) (torusBoxMidLayers w1 w2 t R n) ∧
    Disjoint (torusBoxIntArc w1 w2 t R n) (torusBoxRowAt w1 w2 t R n) ∧
    Disjoint (torusBoxMidLayers w1 w2 t R n) (torusBoxRowAt w1 w2 t R n) ∧
    ∀ x ∈ torusBoxIntArc w1 w2 t R n, ∀ y : TorusBox w1 w2 t R,
      y ∉ torusBoxIntArc w1 w2 t R n ∪ torusBoxMidLayers w1 w2 t R n →
      (torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ).J x y = 0 := by
  let N := t * R
  let m1 : ℕ := n / 2
  let m2 : ℕ := n + (N - n) / 2
  have hm1_pos : 1 ≤ m1 := by dsimp [m1]; omega
  have hm1_lt : m1 < n := by dsimp [m1]; omega
  have hm2_gt : n < m2 := by dsimp [m2]; omega
  have hm2_lt : m2 < N := by dsimp [m2, N]; omega
  have hval_n : ((n : ZMod N)).val = n := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : x.2.2 = 0 := (Finset.mem_filter.mp hx).2
    rw [torusBoxIntArc, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Or.inl ?_⟩
    rw [hx0, ZMod.val_zero]; omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    dsimp [m1, m2, N] at *; omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    rw [h2, hval_n] at h1; dsimp [m1, m2, N] at *; omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    rw [h2, hval_n] at h1; dsimp [m1, m2, N] at *; omega
  · intro x hx y hy
    have hx_val := (Finset.mem_filter.mp hx).2
    have hy_not : ¬ (y.2.2.val ≤ m1 ∨ m2 ≤ y.2.2.val) := by
      intro hor; apply hy
      rw [Finset.mem_union, torusBoxIntArc, torusBoxMidLayers, Finset.mem_filter, Finset.mem_filter]
      rcases hor with hle | hge
      · rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨Finset.mem_univ _, Or.inl hlt⟩
        · exact Or.inr ⟨Finset.mem_univ _, Or.inl heq⟩
      · rcases lt_or_eq_of_le hge with hlt | heq
        · exact Or.inl ⟨Finset.mem_univ _, Or.inr hlt⟩
        · exact Or.inr ⟨Finset.mem_univ _, Or.inr heq.symm⟩
    have hy_mid : m1 < y.2.2.val ∧ y.2.2.val < m2 := by omega
    have hval_add1 : ∀ c : ZMod N, (c + 1).val = if c.val + 1 < N then c.val + 1 else 0 := by
      intro c
      have h1 : (c + 1).val = (c.val + 1) % N := by
        rw [ZMod.val_add, ZMod.val_one'' (by omega)]
      rw [h1]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have hceq : c.val + 1 = N := by have := c.val_lt; omega
        rw [hceq, Nat.mod_self]
    have hne_same : y.2.2 ≠ x.2.2 := fun heq => by rw [heq] at hy_mid; dsimp [m1, m2, N] at *; omega
    have hne_plus : y.2.2 ≠ x.2.2 + 1 := fun heq => by
      have hv : y.2.2.val = (x.2.2 + 1).val := congrArg ZMod.val heq
      rw [hval_add1 x.2.2] at hv
      split_ifs at hv <;> (dsimp [m1, m2, N] at *; omega)
    have hne_minus : x.2.2 ≠ y.2.2 + 1 := fun heq => by
      have hv : x.2.2.val = (y.2.2 + 1).val := congrArg ZMod.val heq
      rw [hval_add1 y.2.2] at hv
      split_ifs at hv <;> (dsimp [m1, m2, N] at *; omega)
    dsimp [torusBoxModel]
    have c1 : y ≠ (x.1 + 1, x.2.1, x.2.2) := fun h => hne_same (by rw [h])
    have c2 : x ≠ (y.1 + 1, y.2.1, y.2.2) := fun h => hne_same (by rw [h])
    have c3 : y ≠ (x.1, x.2.1 + 1, x.2.2) := fun h => hne_same (by rw [h])
    have c4 : x ≠ (y.1, y.2.1 + 1, y.2.2) := fun h => hne_same (by rw [h])
    have c5 : y ≠ (x.1, x.2.1, x.2.2 + 1) := fun h => hne_plus (by rw [h])
    have c6 : x ≠ (y.1, y.2.1, y.2.2 + 1) := fun h => hne_minus (by rw [h])
    simp [c1, c2, c3, c4, c5, c6]

/-! ### Public Target #61: Finite-Ising Patch Martingale, Bayes Pin, DLR Extrema, & Perron Two-Row Limit -/

/-- 1. Finite-Ising patch-revelation martingale + Eq. (3.1) pin bound `|M.cov G F| ≤ ∑ j, M.pinOsc F (U j)`
 for disjoint `U j`, increasing `F`, and `|G| ≤ 1` depending only on the spins in the `U j`
 (no centering assumption on `F`).
2. Non-centered Bayes pin oscillation bound `M.pinOsc F U ≤ 2 η M.expect |F|`.
3. DLR extremal-boundary ratio bound `|P(U ≡ e | Y = y) / P(U ≡ e) - 1| ≤ M_e / m_e - 1`.
4. Exact cyclic two-row joint marginal on `torusBoxModel` and its `t → ∞` Perron limit `π(s0) (P^n)_{s0, sn}`
 (widths `≥ 1`, `R ≥ 3`, given concrete spectrum). -/
theorem finite_ising_martingale_and_perron_two_row_limit_proof :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V) {p : ℕ}
       (U : Fin p → Finset V),
       (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) →
       ∀ (G F : SpinConfig V → ℝ),
         (∀ σ₁ σ₂, (∀ v ∈ Finset.univ.biUnion U, σ₁ v = σ₂ v) → G σ₁ = G σ₂) →
         (∀ σ, |G σ| ≤ 1) → Monotone F →
         |M.cov G F| ≤ ∑ j : Fin p, M.pinOsc F (U j)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
       (U Y : Finset V), Disjoint U Y →
       ∀ (F : SpinConfig V → ℝ),
         (∀ σ₁ σ₂, (∀ v ∈ Y, σ₁ v = σ₂ v) → F σ₁ = F σ₂) →
         ∀ η : ℝ, 0 ≤ η →
           (∀ (e : Bool) (y : SpinConfig Y),
             |(M.jointMarginalProb U Y (fun _ => e) y /
                 ((∑ σ ∈ pinConfigs Y y, M.prob σ) * (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ))) - 1| ≤ η) →
           M.pinOsc F U ≤ 2 * η * M.expect (fun σ => |F σ|)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
       (U Int Bd Y : Finset V),
       U ⊆ Int → Disjoint Int Bd → Disjoint Int Y → Disjoint Bd Y →
       (∀ x ∈ Int, ∀ y : V, y ∉ Int ∪ Bd → M.J x y = 0) →
       ∀ (e : Bool) (m_e M_e : ℝ), 0 < m_e →
         (∀ b : SpinConfig Bd,
           m_e ≤ M.condExpect Bd b (fun σ => if ∀ v : U, σ v.1 = e then (1 : ℝ) else 0) ∧
           M.condExpect Bd b (fun σ => if ∀ v : U, σ v.1 = e then (1 : ℝ) else 0) ≤ M_e) →
         ∀ y : SpinConfig Y,
           |(M.jointMarginalProb U Y (fun _ => e) y /
               ((∑ σ ∈ pinConfigs Y y, M.prob σ) * (∑ σ ∈ pinConfigs U (fun _ => e), M.prob σ))) - 1| ≤
             M_e / m_e - 1) ∧
    (∀ (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β h : ℝ) (hβ : 0 ≤ β),
       letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
       letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
       ∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ)
         (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
         IsConcreteTorusSpectrum w1 w2 R β h S lam ξ →
         ∀ (n : ℕ), 0 < n → ∀ (s0 sn : SpinConfig (TorusRow w1 w2 R)),
           Filter.Tendsto
             (fun t : ℕ =>
               if ht : 1 ≤ t then
                 letI : NeZero (t * R) := neZero_mul_of_ge ht hR
                 ∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
                     (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s0 ∧
                     (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = sn),
                   (torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ).prob σ
               else 0)
             Filter.atTop
             (nhds (stationaryLawOfPerron ξ s0 *
               ((markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ) ^ n) s0 sn))) := by
  refine ⟨fun M _ U hU G F hGl hGb hFm => finite_ising_patch_martingale_cov_le_sum_pinOsc M U hU G F hGl hGb hFm,
    fun M U Y hUY F hFl η hη hr => finite_ising_pinOsc_le_bayes_ratio M U Y hUY F hFl η hη hr,
    fun M U Int Bd Y hUs hIB hIY hBY hsep e m_e M_e hm hbd y =>
      finite_ising_dlr_extremal_boundary_ratio M U Int Bd Y hUs hIB hIY hBY hsep e m_e M_e hm hbd y,
    ?_⟩
  intro w1 w2 R hw1 hw2 hR β h hβ M hM S lam ξ hC n hn0 s0 sn
  let _ : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
  let _ : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
  exact torusBox_two_row_joint_tendsto_markov w1 w2 R hw1 hw2 hR β h S lam ξ hC
    (fun t ht => letI : NeZero (t * R) := neZero_mul_of_ge ht hR; torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ)
    (fun t ht σ => letI : NeZero (t * R) := neZero_mul_of_ge ht hR; torusBoxModel_hamiltonian_eq w1 w2 t R hw1 hw2 ht hR β h hβ σ)
    n hn0 s0 sn

/-! ### Public Target #62: `hpatch_martingale`-Free Theorem 3.1 → Lemma 4.4 Sharp Gap on `torusBoxModel` -/

/-- Helper proving the `Cov_π(sgn ψ, ψ) ≤ 8 p C_ext e^{-ν (l-1)} E_π|ψ|` bound directly from
`ExteriorComparisonSystem` + canonical `torusBoxModel` local DLR boundary specification (reused
for both `#62` sharp gap and `#64` unified `Theorem 4.1`/`Proposition 5.3`!). -/
lemma thm31_torusBoxModel_dlr_cov_bound {reg : Regime} {seq : RegimeSequence reg}
    (E : ExteriorComparisonSystem reg seq)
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
    (C_pat : ℝ) (_hCpat : 0 < C_pat) (k_pat w_pat : ℕ)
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
          let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le
          ∃ (U Int Bd : Fin p → Finset (TorusBox w w t (seq.R k))),
            (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
            Finset.univ.biUnion U = torusBoxRow0 w w t (seq.R k) ∧
            ∀ j : Fin p,
              U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
              Disjoint (Int j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
              Disjoint (Bd j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
              (∀ x ∈ Int j, ∀ y : TorusBox w w t (seq.R k), y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
              ∀ (e : Bool) (b : SpinConfig (Bd j)),
                ∃ idx : BIdx j,
                  Mbox.condExpect (Bd j) b
                    (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) =
                  (E.prob k (A_p j e ∩ D_p j idx)).toReal / (E.prob k (D_p j idx)).toReal) :
    ∃ C_ext : ℝ, ∃ k0 w0 : ℕ, 0 < C_ext ∧
      ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
        letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
        let P := markovKernelOfPerron (torusTransferMatrix w w (seq.R k) (seq.β k) (seq.h k))
          (lam k w hw) (ξ k w hw)
        let π := stationaryLawOfPerron (ξ k w hw)
        let l : ℕ := w / 4
        ∀ ψ : SpinConfig (TorusRow w w (seq.R k)) → ℝ,
          Monotone ψ → (∑ s, π s * ψ s) = 0 →
          ∃ p : ℕ, (p : ℝ) ≤ C_pat * (w : ℝ) ^ 2 ∧
            (∑ s, ∑ s', π s * (P ^ (seq.R k * l)) s s' * realSgn (ψ s) * ψ s') ≤
              (p : ℝ) * (8 * C_ext * Real.exp (-E.ν * ((l : ℝ) - 1))) * (∑ s, π s * |ψ s|) := by
  obtain ⟨C_ext, k_ext, d0, hCext, hmix⟩ := thm31_two_mixture_ratio_bound_proof E
  let w_d0 : ℕ := 4 * (Nat.ceil (max 0 d0) + 2)
  let w_half : ℕ := 4 * (Nat.ceil (max 0 (Real.log (2 * C_ext) / E.ν)) + 2)
  refine ⟨C_ext, max k_pat k_ext, max w_pat (max 4 (max w_d0 w_half)), hCext, ?_⟩
  intro k w hw hk hw_ge
  let _ : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
  have hk_pat : k_pat ≤ k := le_trans (le_max_left _ _) hk
  have hk_ext : k_ext ≤ k := le_trans (le_max_right _ _) hk
  have hw_pat : w_pat ≤ w := le_trans (le_max_left _ _) hw_ge
  have hw4 : 4 ≤ w := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hw_ge)
  have hw_d0 : w_d0 ≤ w := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hw_ge))
  have hw_half : w_half ≤ w := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hw_ge))
  set l : ℕ := w / 4
  set d : ℝ := (l : ℝ) - 1
  have hl_pos : 0 < l := by dsimp [l]; omega
  have hRl_pos : 0 < seq.R k * l := Nat.mul_pos (seq.R_pos k) hl_pos
  have hl_ge_d0 : d0 ≤ d := by
    have hl1 : Nat.ceil (max 0 d0) + 2 ≤ l := by dsimp [l, w_d0] at *; omega
    have h1 : d0 ≤ (Nat.ceil (max 0 d0) : ℝ) := le_trans (le_max_right 0 d0) (Nat.le_ceil _)
    have h2 : (Nat.ceil (max 0 d0) : ℝ) + 2 ≤ (l : ℝ) := by exact_mod_cast hl1
    dsimp [d]; linarith
  have h2δ : 2 * (C_ext * Real.exp (-E.ν * d)) ≤ 1 := by
    have hl2 : Nat.ceil (max 0 (Real.log (2 * C_ext) / E.ν)) + 2 ≤ l := by dsimp [l, w_half] at *; omega
    have h1 : Real.log (2 * C_ext) / E.ν ≤ (Nat.ceil (max 0 (Real.log (2 * C_ext) / E.ν)) : ℝ) :=
      le_trans (le_max_right _ _) (Nat.le_ceil _)
    have h2 : (Nat.ceil (max 0 (Real.log (2 * C_ext) / E.ν)) : ℝ) + 2 ≤ (l : ℝ) := by exact_mod_cast hl2
    have h3 : Real.log (2 * C_ext) / E.ν ≤ d := by dsimp [d]; linarith
    have h4 : Real.log (2 * C_ext) ≤ E.ν * d := by linarith [(div_le_iff₀ E.hν0).mp h3]
    have h5 : 2 * C_ext ≤ Real.exp (E.ν * d) := by
      rw [← Real.exp_log (by positivity : 0 < 2 * C_ext)]
      exact Real.exp_le_exp.mpr h4
    have h6 : Real.exp (E.ν * d) * Real.exp (-E.ν * d) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-E.ν * d)]
  dsimp only
  intro ψ hψ_mono hψ_cent
  obtain ⟨p, g_p, A_p, BIdx, _, hBne, D_p, t0, hp_le, hA_p, hD_p, hbox_dlr⟩ :=
    hlocal_dlr k w hw hk_pat hw_pat
  let uVal : ∀ j : Fin p, Bool → BIdx j → ℝ := fun j e b =>
    (E.prob k (A_p j e ∩ D_p j b)).toReal / (E.prob k (D_p j b)).toReal
  have huVal_pos : ∀ j e b, 0 < uVal j e b := fun j e b => by
    dsimp [uVal]; cases e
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
  -- Every extremal ratio is bounded by `4 C_ext exp(-E.ν d)` via Theorem 3.1 (`hmix`)!
  have hratio_thm31 : ∀ (j : Fin p) (e : Bool),
      uVal j e (bMax j e) / uVal j e (bMin j e) - 1 ≤ 4 * C_ext * Real.exp (-E.ν * d) := by
    intro j e
    have h := (hmix k d hk_ext hl_ge_d0 h2δ (g_p j) (A_p j e) (hA_p j e).1 (hA_p j e).2
      (fun _ : PUnit => (1 : ℝ)) (fun _ => D_p j (bMax j e))
      (fun _ : PUnit => (1 : ℝ)) (fun _ => D_p j (bMin j e))
      (fun _ => by norm_num) (by simp) (fun _ => (hD_p j (bMax j e)).1) (fun _ => (hD_p j (bMax j e)).2.1)
      (fun _ => by norm_num) (by simp) (fun _ => (hD_p j (bMin j e)).1) (fun _ => (hD_p j (bMin j e)).2.1)).2.2.2.2
    simp only [Fintype.sum_unique, one_mul] at h
    have hnn : 0 ≤ uVal j e (bMax j e) / uVal j e (bMin j e) - 1 := by
      have h1 : 1 ≤ uVal j e (bMax j e) / uVal j e (bMin j e) :=
        (one_le_div (huVal_pos j e (bMin j e))).mpr (hbMax j e (bMin j e))
      linarith
    have habs : |uVal j e (bMax j e) / uVal j e (bMin j e) - 1| = uVal j e (bMax j e) / uVal j e (bMin j e) - 1 :=
      abs_of_nonneg hnn
    dsimp [uVal] at habs ⊢
    linarith [habs ▸ h]
  let η : ℝ := 4 * C_ext * Real.exp (-E.ν * d)
  have hη_nn : 0 ≤ η := by dsimp [η]; positivity
  -- Finite-box inequality for all `t ≥ max t0 1` on `torusBoxModel`
  have hcov_finite : ∀ (t : ℕ) (ht_ge : max t0 1 ≤ t),
      let ht : 1 ≤ t := le_trans (le_max_right _ _) ht_ge
      letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
      let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le
      Mbox.cov
        (fun σ => realSgn (ψ (fun i => σ (i.1, i.2, 0))))
        (fun σ => ψ (fun i => σ (i.1, i.2, ((seq.R k * l : ℕ) : ZMod (t * seq.R k))))) ≤
      ((p : ℝ) * (2 * η)) *
        Mbox.expect (fun σ => |ψ (fun i => σ (i.1, i.2, ((seq.R k * l : ℕ) : ZMod (t * seq.R k))))|) := by
    intro t ht_ge
    have ht : 1 ≤ t := le_trans (le_max_right _ _) ht_ge
    have ht0 : t0 ≤ t := le_trans (le_max_left _ _) ht_ge
    let _ : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
    let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le
    obtain ⟨U, Int, Bd, hU_disj, hU_union, hpatch⟩ := hbox_dlr t ht ht0
    let RowN := torusBoxRowAt w w t (seq.R k) (seq.R k * l)
    let G : SpinConfig (TorusBox w w t (seq.R k)) → ℝ :=
      fun σ => realSgn (ψ (fun i => σ (i.1, i.2, 0)))
    let F : SpinConfig (TorusBox w w t (seq.R k)) → ℝ :=
      fun σ => ψ (fun i => σ (i.1, i.2, ((seq.R k * l : ℕ) : ZMod (t * seq.R k))))
    have hG_loc : ∀ σ₁ σ₂, (∀ v ∈ Finset.univ.biUnion U, σ₁ v = σ₂ v) → G σ₁ = G σ₂ := fun σ₁ σ₂ h => by
      dsimp [G]; congr 1; congr 1; funext i
      exact h (i.1, i.2, 0) (by rw [hU_union]; simp [torusBoxRow0])
    have hG_bd : ∀ σ, |G σ| ≤ 1 := fun σ => by dsimp [G, realSgn]; split_ifs <;> norm_num
    have hF_mono : Monotone F := fun σ₁ σ₂ hle => hψ_mono fun i => hle (i.1, i.2, _)
    have hF_loc : ∀ σ₁ σ₂, (∀ v ∈ RowN, σ₁ v = σ₂ v) → F σ₁ = F σ₂ := fun σ₁ σ₂ h => by
      dsimp [F]; congr 1; funext i
      exact h (i.1, i.2, ((seq.R k * l : ℕ) : ZMod (t * seq.R k))) (by simp [RowN, torusBoxRowAt])
    have hmart := finite_ising_patch_martingale_cov_le_sum_pinOsc Mbox U hU_disj G F hG_loc hG_bd hF_mono
    have hpin_le : ∀ j : Fin p, Mbox.pinOsc F (U j) ≤ 2 * η * Mbox.expect (fun σ => |F σ|) := by
      intro j
      obtain ⟨hU_sub, hIB, hIY, hBY, hsep, hdlr_eq⟩ := hpatch j
      refine finite_ising_pinOsc_le_bayes_ratio Mbox (U j) RowN (Disjoint.mono_left hU_sub hIY) F hF_loc η hη_nn ?_
      intro e y
      have hbd : ∀ b : SpinConfig (Bd j),
          uVal j e (bMin j e) ≤ Mbox.condExpect (Bd j) b
            (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) ∧
          Mbox.condExpect (Bd j) b
            (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) ≤ uVal j e (bMax j e) := by
        intro b; obtain ⟨idx, hidx⟩ := hdlr_eq e b; rw [hidx]
        exact ⟨hbMin j e idx, hbMax j e idx⟩
      have hrat := finite_ising_dlr_extremal_boundary_ratio Mbox (U j) (Int j) (Bd j) RowN
        hU_sub hIB hIY hBY hsep e (uVal j e (bMin j e)) (uVal j e (bMax j e))
        (huVal_pos j e (bMin j e)) hbd y
      exact le_trans hrat (hratio_thm31 j e)
    calc Mbox.cov G F ≤ |Mbox.cov G F| := le_abs_self _
      _ ≤ ∑ j : Fin p, Mbox.pinOsc F (U j) := hmart
      _ ≤ ∑ _j : Fin p, (2 * η * Mbox.expect (fun σ => |F σ|)) := Finset.sum_le_sum fun j _ => hpin_le j
      _ = ((p : ℝ) * (2 * η)) * Mbox.expect (fun σ => |F σ|) := by simp; ring
  -- Pass to `t → ∞` using `torusBox_two_row_cov_and_abs_tendsto`!
  obtain ⟨hlim_cov, hlim_abs⟩ := torusBox_two_row_cov_and_abs_tendsto w w (seq.R k) hw hw
    (seq.R_ge_three k) (seq.β k) (seq.h k) (spec k w hw) (lam k w hw) (ξ k w hw) (hConcrete k w hw)
    (fun t ht => letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k);
      torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le)
    (fun t ht σ => letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k);
      torusBoxModel_hamiltonian_eq w w t (seq.R k) hw hw ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le σ)
    (seq.R k * l) hRl_pos (fun s => realSgn (ψ s)) ψ hψ_cent
  refine ⟨p, hp_le, ?_⟩
  have hcov_inf := le_of_tendsto_of_tendsto hlim_cov (tendsto_const_nhds.mul hlim_abs) (by
    filter_upwards [Filter.eventually_ge_atTop (max t0 1)] with t ht_ge
    have ht : 1 ≤ t := le_trans (le_max_right _ _) ht_ge
    simp only [ht, ↓reduceDIte]
    exact hcov_finite t ht_ge)
  have hrhs : (p : ℝ) * (2 * η) * (∑ s, stationaryLawOfPerron (ξ k w hw) s * |ψ s|) =
      (p : ℝ) * (8 * C_ext * Real.exp (-E.ν * ((l : ℝ) - 1))) *
        (∑ s, stationaryLawOfPerron (ξ k w hw) s * |ψ s|) := by
    dsimp [η, d]; ring
  rw [hrhs] at hcov_inf
  exact hcov_inf

/-- `hpatch_martingale`-FREE Theorem 3.1 → Lemma 4.4 sharp gap on the
canonical `torusBoxModel`, given the local finite-box DLR specification `hlocal_dlr`,
invoking Theorem 3.1 + finite-box martingale + Bayes + DLR extremal
boundaries + `t → ∞` Perron limit! -/
theorem thm31_finite_box_dlr_to_sharp_gap_proof {reg : Regime} {seq : RegimeSequence reg}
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
          let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le
          ∃ (U Int Bd : Fin p → Finset (TorusBox w w t (seq.R k))),
            (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
            Finset.univ.biUnion U = torusBoxRow0 w w t (seq.R k) ∧
            ∀ j : Fin p,
              U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
              Disjoint (Int j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
              Disjoint (Bd j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
              (∀ x ∈ Int j, ∀ y : TorusBox w w t (seq.R k), y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
              ∀ (e : Bool) (b : SpinConfig (Bd j)),
                ∃ idx : BIdx j,
                  Mbox.condExpect (Bd j) b
                    (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) =
                  (E.prob k (A_p j e ∩ D_p j idx)).toReal / (E.prob k (D_p j idx)).toReal) :
    ∃ k0 w0 : ℕ, ∀ (k w : ℕ) (hw : 1 ≤ w), k0 ≤ k → w0 ≤ w →
      (spec k w hw).HasGapAtLeast γ := by
  obtain ⟨C_ext, k_c, w_c, hCext, hcov⟩ :=
    thm31_torusBoxModel_dlr_cov_bound E spec lam ξ hConcrete C_pat hCpat k_pat w_pat hlocal_dlr
  have hν_pos : 0 < E.ν := lt_trans hγ0 hγν
  let A_c : ℝ := 8 * C_pat * C_ext * Real.exp E.ν
  have hAc_pos : 0 < A_c := by dsimp [A_c]; positivity
  let w_exp : ℕ := max 8 (Nat.ceil (6 * A_c / ((E.ν - γ) / 8) ^ 3) + 1)
  refine ⟨k_c, max w_c w_exp, ?_⟩
  intro k w hw hk hw_ge
  let _ : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
  have hw_c : w_c ≤ w := le_trans (le_max_left _ _) hw_ge
  have hw_exp : w_exp ≤ w := le_trans (le_max_right _ _) hw_ge
  have hw8 : 8 ≤ w := le_trans (le_max_left _ _) hw_exp
  have hM2 : 2 ≤ Fintype.card (SpinConfig (TorusRow w w (seq.R k))) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Fintype.card (TorusRow w w (seq.R k)) := Nat.pow_le_pow_right (by norm_num) Fintype.card_pos
  obtain ⟨ψ, hψ_mono, _, hψ_cent, _, hEabs_pos, hcov_id⟩ :=
    torus_increasing_first_excited_eigenfunction_proof w w (seq.R k) hw hw (seq.R_ge_three k)
      (seq.β k) (seq.h k) (seq.β_pos k) hM2 (spec k w hw) (lam k w hw) (ξ k w hw) (hConcrete k w hw)
  obtain ⟨p, hp_le, hcov_le⟩ := hcov k w hw hk hw_c ψ hψ_mono hψ_cent
  set l : ℕ := w / 4
  set g := (spec k w hw).firstPositiveEig hM2
  have hexp_d : Real.exp (-E.ν * ((l : ℝ) - 1)) = Real.exp E.ν * Real.exp (-E.ν * (l : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcov_ub : Real.exp (-g * (l : ℝ)) * (∑ s, stationaryLawOfPerron (ξ k w hw) s * |ψ s|) ≤
      A_c * (w : ℝ) ^ 2 * Real.exp (-E.ν * (l : ℝ)) *
        (∑ s, stationaryLawOfPerron (ξ k w hw) s * |ψ s|) := by
    rw [← hcov_id l]
    refine le_trans hcov_le ?_
    rw [hexp_d]
    have hcoeff : (p : ℝ) * (8 * C_ext * (Real.exp E.ν * Real.exp (-E.ν * (l : ℝ)))) ≤
        A_c * (w : ℝ) ^ 2 * Real.exp (-E.ν * (l : ℝ)) := by
      have h1 : A_c * (w : ℝ) ^ 2 * Real.exp (-E.ν * (l : ℝ)) =
          (C_pat * (w : ℝ) ^ 2) * (8 * C_ext * (Real.exp E.ν * Real.exp (-E.ν * (l : ℝ)))) := by
        dsimp [A_c]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hp_le (by positivity)
    exact mul_le_mul_of_nonneg_right hcoeff hEabs_pos.le
  have hexp_cmp : Real.exp (-g * (l : ℝ)) ≤ A_c * (w : ℝ) ^ 2 * Real.exp (-E.ν * (l : ℝ)) :=
    le_of_mul_le_mul_right hcov_ub hEabs_pos
  have hl_ge : (w : ℝ) / 8 ≤ (l : ℝ) := by
    have h1 : w ≤ 4 * l + 3 := by dsimp [l]; omega
    have h2 : (8 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw8
    have h3 : (w : ℝ) ≤ 4 * (l : ℝ) + 3 := by exact_mod_cast h1
    linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by
    have h2 : (8 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw8
    linarith
  have hAc_lt : A_c * (w : ℝ) ^ 2 < Real.exp ((E.ν - γ) * (l : ℝ)) := by
    let α_r : ℝ := (E.ν - γ) / 8
    have hα_pos : 0 < α_r := by dsimp [α_r]; linarith
    have hw_ceil : 6 * A_c / α_r ^ 3 < (w : ℝ) := by
      have h1 : Nat.ceil (6 * A_c / α_r ^ 3) + 1 ≤ w := le_trans (le_max_right _ _) hw_exp
      have h2 : 6 * A_c / α_r ^ 3 ≤ (Nat.ceil (6 * A_c / α_r ^ 3) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (6 * A_c / α_r ^ 3) : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast h1
      linarith
    have hx_le : α_r * (w : ℝ) ≤ (E.ν - γ) * (l : ℝ) := by dsimp [α_r]; nlinarith
    have hcube : (α_r * (w : ℝ)) ^ 3 / 6 ≤ Real.exp (α_r * (w : ℝ)) := by
      have hx0 : 0 ≤ α_r * (w : ℝ) := by positivity
      have hsum := Real.sum_le_exp_of_nonneg hx0 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have h1 : 0 ≤ (α_r * (w : ℝ)) ^ 2 / 2 := by positivity
      linarith
    have hstrict : A_c * (w : ℝ) ^ 2 < (α_r * (w : ℝ)) ^ 3 / 6 := by
      have h1 : 6 * A_c < α_r ^ 3 * (w : ℝ) := by
        have := (div_lt_iff₀ (pow_pos hα_pos 3)).mp hw_ceil; linarith
      have hw2_pos : 0 < (w : ℝ) ^ 2 := by
        have : (8 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw8
        positivity
      have h2 := mul_lt_mul_of_pos_right h1 hw2_pos
      nlinarith [show (α_r * (w : ℝ)) ^ 3 = α_r ^ 3 * (w : ℝ) * (w : ℝ) ^ 2 by ring]
    exact lt_of_lt_of_le hstrict (le_trans hcube (Real.exp_le_exp.mpr hx_le))
  have hg_ge_γ : γ ≤ g := by
    have hlt : Real.exp (-g * (l : ℝ)) < Real.exp (-γ * (l : ℝ)) := by
      calc Real.exp (-g * (l : ℝ))
          ≤ A_c * (w : ℝ) ^ 2 * Real.exp (-E.ν * (l : ℝ)) := hexp_cmp
        _ < Real.exp ((E.ν - γ) * (l : ℝ)) * Real.exp (-E.ν * (l : ℝ)) :=
            mul_lt_mul_of_pos_right hAc_lt (Real.exp_pos _)
        _ = Real.exp (-γ * (l : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have h1 := Real.exp_lt_exp.mp hlt
    nlinarith
  intro i hi
  exact le_trans hg_ge_γ (Finset.inf'_le (spec k w hw).E (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩))

/-! ### Public Target #63: Pinned-Prefix DLR Factorization (Discharging `#52 hfactor`) + Two-Midpoint Separation + Lemma 4.3 Perron Limit -/

/-- (comparator-safe signature using `Defs/Wave3Defs.lean` exclusively):
1. Same-vertex `pinnedPrefixModel` expectation equivalence `(pinnedPrefixModel M C τ).expect f = M.condExpect C τ f`.
2. Concrete finite-Ising DLR prefix factorization discharging `#52 hfactor` (stated directly via `M.jointEventProb`).
3. Concrete two-midpoint separation on `torusBoxModel`.
4. Exact `t → ∞` Perron limit deriving Lemma 4.3's `(P ^ n) s s ≤ exp(ε) * π s` (and `≤ (1 + 2 ε) * π s`
 for `ε ≤ 1/2`) from finite-box Eq. `(4.2)` two-row ratio bounds. -/
theorem finite_ising_dlr_prefix_factorization_and_two_midpoint_markov_proof :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
       (C : Finset V) (τ : SpinConfig C) (f : SpinConfig V → ℝ),
       (∀ σ₁ σ₂, (∀ v, v ∉ C → σ₁ v = σ₂ v) → f σ₁ = f σ₂) →
       (pinnedPrefixModel M C τ).expect f = M.condExpect C τ f) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M : FiniteIsingModel V)
       (A B : Finset V), Disjoint A B →
       ∀ {p q : ℕ}, 1 ≤ p → ∀ (A_pat : Fin p → Finset V),
         (∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → Disjoint (A_pat a₁) (A_pat a₂)) →
         ∀ (hA_union : Finset.univ.biUnion A_pat = A) (M_bd η : ℝ),
           0 < M_bd → 0 ≤ η → (q : ℝ) * (2 * M_bd * η) ≤ 1 / 2 →
           (∀ (i : SpinConfig A) (a : Fin p),
             let C_a := prefixSubset A_pat a.1
             let τ_a := restrictToPrefix A_pat hA_union i a.1
             let M_a := pinnedPrefixModel M C_a τ_a
             let D_a := A_pat a
             let τD := restrictToPatch A_pat hA_union i a
             ∃ (Int_a : Finset V) (L_pat : Fin q → Finset V),
               D_a ⊆ Int_a ∧
               (∀ b₁ b₂ : Fin q, b₁ ≠ b₂ → Disjoint (L_pat b₁) (L_pat b₂)) ∧
               let L_a := Finset.univ.biUnion L_pat
               Disjoint Int_a L_a ∧ Disjoint Int_a B ∧ Disjoint L_a B ∧ Disjoint C_a L_a ∧
               (∀ x ∈ Int_a, ∀ y : V, y ∉ Int_a ∪ L_a → M_a.J x y = 0) ∧
               (∀ τL : SpinConfig L_a,
                 M_a.condExpect L_a τL
                   (fun σ => (if ∀ v : D_a, σ v.1 = τD v then (1 : ℝ) else 0) /
                     (∑ σ' ∈ pinConfigs D_a τD, M_a.prob σ')) ≤ M_bd) ∧
               (∀ (b : Fin q) (u e : Bool),
                 |(M_a.jointMarginalProb (L_pat b) B (fun _ => u) (fun _ => e) /
                   ((∑ σ ∈ pinConfigs B (fun _ => e), M_a.prob σ) *
                    (∑ σ ∈ pinConfigs (L_pat b) (fun _ => u), M_a.prob σ))) - 1| ≤ η)) →
           ∀ (Af : Finset (SpinConfig A)) (Df : Finset (SpinConfig B)),
             Af.Nonempty → Df.Nonempty →
             |Real.log (M.jointEventProb A B Af Df /
               (M.jointEventProb A B Af Finset.univ * M.jointEventProb A B Finset.univ Df))| ≤
               16 * (p : ℝ) * (q : ℝ) * (2 * M_bd * η)) ∧
    (∀ (w1 w2 t R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (ht : 1 ≤ t) (hR : 3 ≤ R)
       (β h : ℝ) (hβ : 0 ≤ β) (n : ℕ), 2 ≤ n → n + 2 ≤ t * R →
       letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
       letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
       letI : NeZero (t * R) := neZero_mul_of_ge ht hR
       torusBoxRow0 w1 w2 t R ⊆ torusBoxIntArc w1 w2 t R n ∧
       Disjoint (torusBoxIntArc w1 w2 t R n) (torusBoxMidLayers w1 w2 t R n) ∧
       Disjoint (torusBoxIntArc w1 w2 t R n) (torusBoxRowAt w1 w2 t R n) ∧
       Disjoint (torusBoxMidLayers w1 w2 t R n) (torusBoxRowAt w1 w2 t R n) ∧
       ∀ x ∈ torusBoxIntArc w1 w2 t R n, ∀ y : TorusBox w1 w2 t R,
         y ∉ torusBoxIntArc w1 w2 t R n ∪ torusBoxMidLayers w1 w2 t R n →
         (torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ).J x y = 0) ∧
    (∀ (w1 w2 R : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hR : 3 ≤ R) (β h : ℝ) (hβ : 0 ≤ β),
       letI : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
       letI : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
       ∀ {M : ℕ} {hM : 0 < M} (S : TransferSpectrum M hM) (lam : ℝ)
         (ξ : SpinConfig (TorusRow w1 w2 R) → ℝ),
         IsConcreteTorusSpectrum w1 w2 R β h S lam ξ →
         ∀ (n : ℕ), 0 < n → ∀ (ε : ℝ), 0 ≤ ε → ∀ (t0 : ℕ),
           (∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → n < t * R →
             letI : NeZero (t * R) := neZero_mul_of_ge ht hR
             let Mbox := torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ
             ∀ s : SpinConfig (TorusRow w1 w2 R),
               (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
                   (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s ∧
                   (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = s), Mbox.prob σ) ≤
               Real.exp ε *
                 ((∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
                     (fun i : TorusRow w1 w2 R => σ (i.1, i.2, 0)) = s), Mbox.prob σ) *
                  (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t R) =>
                     (fun i : TorusRow w1 w2 R => σ (i.1, i.2, (n : ZMod (t * R)))) = s), Mbox.prob σ))) →
           ∀ s : SpinConfig (TorusRow w1 w2 R),
             ((markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ) ^ n) s s ≤
               Real.exp ε * stationaryLawOfPerron ξ s ∧
             (ε ≤ 1 / 2 →
               ((markovKernelOfPerron (torusTransferMatrix w1 w2 R β h) lam ξ) ^ n) s s ≤
                 (1 + 2 * ε) * stationaryLawOfPerron ξ s)) := by
  refine ⟨fun M C τ f hf => pinnedPrefixModel_expect_eq M C τ f hf, ?_, ?_, ?_⟩
  · intro V _ _ M A B hAB p q hp A_pat hA_disj hA_union M_bd η hM hη hqδ hstep Af Df hAf hDf
    exact finite_ising_dlr_prefix_factorization_4_2_proof M A B hAB hp A_pat hA_disj hA_union
      M_bd η hM hη hqδ hstep Af Df hAf hDf
  · intro w1 w2 t R hw1 hw2 ht hR β h hβ n hn2 hN
    let _ : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    let _ : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    let _ : NeZero (t * R) := neZero_mul_of_ge ht hR
    exact torusBoxModel_two_midpoint_separate w1 w2 t R hw1 hw2 ht hR β h hβ n hn2 hN
  · intro w1 w2 R hw1 hw2 hR β h hβ M hM S lam ξ hC n hn0 ε hε t0 hlog s
    let _ : NeZero (w1 * R) := neZero_mul_of_ge hw1 hR
    let _ : NeZero (w2 * R) := neZero_mul_of_ge hw2 hR
    exact torusBox_log_ratio_to_markov_ratio_4_3_proof w1 w2 R hw1 hw2 hR β h S lam ξ hC
      (fun t ht => letI : NeZero (t * R) := neZero_mul_of_ge ht hR; torusBoxModel w1 w2 t R hw1 hw2 ht hR β h hβ)
      (fun t ht σ => letI : NeZero (t * R) := neZero_mul_of_ge ht hR; torusBoxModel_hamiltonian_eq w1 w2 t R hw1 hw2 ht hR β h hβ σ)
      n hn0 ε hε t0 hlog s

/-! ### Public Target #64: Unified `Theorem 3.1 + Finite-Box DLR + Eq. (4.2) → Theorem 4.1 → Proposition 5.3` -/

/-- (End-to-End Section 3 → Section 4 → Section 5 Unification):
constructs a genuine `T : TorusCountSystem reg seq` directly from:
1. `ExteriorComparisonSystem` family `E ν` (`0 < ν < m`) + canonical `torusBoxModel` local DLR
 specification (completely discharging `T.cylinder_patch_revelation_bayes` and `hpatch_martingale`!),
2. Concrete 3D Ising torus spectra `(spec, perron, perronVec, isConcrete)`, and
3. Canonical `torusBoxModel` finite-box Eq. `(4.2)` two-row ratio bound (completely discharging
 `T.markov_ratio_at_lw` via the `t → ∞` Perron limit!),
and invokes the existing unmodified `torus_state_count_proof` (Theorem 4.1) and
`all_shells_below_threshold_of` (Proposition 5.3) on the exact same concrete 3D Ising torus spectra! -/
theorem thm31_dlr_to_torus_state_count_and_shells_unified_proof {reg : Regime}
    {seq : RegimeSequence reg} (m : ℝ) (hm : 0 < m)
    (E : ∀ ν : ℝ, 0 < ν → ν < m → ExteriorComparisonSystem reg seq)
    (hE_ν : ∀ ν (h1 : 0 < ν) (h2 : ν < m), (E ν h1 h2).ν = ν)
    (spec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      TransferSpectrum (Fintype.card (SpinConfig (TorusRow w1 w2 (seq.R k))))
        (torusConfig_card_pos seq k w1 w2 hw1 hw2))
    (perron : ℕ → ∀ (w1 w2 : ℕ), 1 ≤ w1 → 1 ≤ w2 → ℝ)
    (perronVec : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      SpinConfig (TorusRow w1 w2 (seq.R k)) → ℝ)
    (isConcrete : ∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
      letI := prod_neZero_of_pos seq k w1 hw1
      letI := prod_neZero_of_pos seq k w2 hw2
      IsConcreteTorusSpectrum w1 w2 (seq.R k) (seq.β k) (seq.h k)
        (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2))
    (hlocal_dlr : ∀ (ν : ℝ) (hν0 : 0 < ν) (hνm : ν < m),
      ∃ C_pat : ℝ, ∃ k_pat w_pat : ℕ, 0 < C_pat ∧
        ∀ (k w : ℕ) (hw : 1 ≤ w), k_pat ≤ k → w_pat ≤ w →
          letI : NeZero (w * seq.R k) := neZero_mul_of_ge hw (seq.R_ge_three k)
          let l : ℕ := w / 4
          let d : ℝ := (l : ℝ) - 1
          ∃ (p : ℕ) (g_p : Fin p → (E ν hν0 hνm).Geom k d)
            (A_p : Fin p → Bool → Set ((E ν hν0 hνm).Ω k))
            (BIdx : Fin p → Type) (_ : ∀ j, Fintype (BIdx j)) (_ : ∀ j, Nonempty (BIdx j))
            (D_p : ∀ j, BIdx j → Set ((E ν hν0 hνm).Ω k)) (t0 : ℕ),
            (p : ℝ) ≤ C_pat * (w : ℝ) ^ 2 ∧
            (∀ j e, A_p j e ∈ (E ν hν0 hνm).EventB k d (g_p j) ∧
                    0 < ((E ν hν0 hνm).prob k (A_p j e)).toReal) ∧
            (∀ j b, @MeasurableSet ((E ν hν0 hνm).Ω k)
                (MeasurableSpace.generateFrom ((E ν hν0 hνm).FinCylU k d (g_p j))) (D_p j b) ∧
                0 < ((E ν hν0 hνm).prob k (D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j true ∩ D_p j b)).toReal ∧
                0 < ((E ν hν0 hνm).prob k (A_p j false ∩ D_p j b)).toReal) ∧
            ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t →
              letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
              let Mbox := torusBoxModel w w t (seq.R k) hw hw ht (seq.R_ge_three k)
                (seq.β k) (seq.h k) (seq.β_pos k).le
              ∃ (U Int Bd : Fin p → Finset (TorusBox w w t (seq.R k))),
                (∀ i j : Fin p, i ≠ j → Disjoint (U i) (U j)) ∧
                Finset.univ.biUnion U = torusBoxRow0 w w t (seq.R k) ∧
                ∀ j : Fin p,
                  U j ⊆ Int j ∧ Disjoint (Int j) (Bd j) ∧
                  Disjoint (Int j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  Disjoint (Bd j) (torusBoxRowAt w w t (seq.R k) (seq.R k * l)) ∧
                  (∀ x ∈ Int j, ∀ y : TorusBox w w t (seq.R k), y ∉ Int j ∪ Bd j → Mbox.J x y = 0) ∧
                  ∀ (e : Bool) (b : SpinConfig (Bd j)),
                    ∃ idx : BIdx j,
                      Mbox.condExpect (Bd j) b
                        (fun σ => if ∀ v : U j, σ v.1 = e then (1 : ℝ) else 0) =
                      ((E ν hν0 hνm).prob k (A_p j e ∩ D_p j idx)).toReal /
                        ((E ν hν0 hνm).prob k (D_p j idx)).toReal)
    (C_box : ℝ) (hCbox : 0 < C_box) (w_thresh k_thresh : ℕ → ℕ)
    (hfinite_box_4_2 : ∀ K : ℕ, 1 ≤ K →
      ∀ (w k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        w_thresh K ≤ w → k_thresh K ≤ k →
        let lw := Nat.ceil ((K : ℝ) * Real.log (w : ℝ))
        lw ≤ w1 → w1 ≤ 2 * w → lw ≤ w2 → w2 ≤ 2 * w →
        let ε := C_box * (w : ℝ) ^ 4 * Real.exp (-(m / 2) * (lw : ℝ) / 8)
        2 * ε ≤ 1 / 2 →
        0 < lw →
        ∃ t0 : ℕ, ∀ (t : ℕ) (ht : 1 ≤ t), t0 ≤ t → seq.R k * lw < t * seq.R k →
          letI := prod_neZero_of_pos seq k w1 hw1
          letI := prod_neZero_of_pos seq k w2 hw2
          letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k)
          let Mbox := torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k)
            (seq.β k) (seq.h k) (seq.β_pos k).le
          ∀ s : SpinConfig (TorusRow w1 w2 (seq.R k)),
            (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s ∧
                (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
              Mbox.prob σ) ≤
            Real.exp ε *
              ((∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                  (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, 0)) = s), Mbox.prob σ) *
               (∑ σ ∈ Finset.univ.filter (fun σ : SpinConfig (TorusBox w1 w2 t (seq.R k)) =>
                  (fun i : TorusRow w1 w2 (seq.R k) => σ (i.1, i.2, ((seq.R k * lw : ℕ) : ZMod (t * seq.R k)))) = s),
                Mbox.prob σ))) :
    ∃ T : TorusCountSystem reg seq,
      T.m = m ∧
      (∀ (k w1 w2 : ℕ) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2),
        T.spec k w1 w2 hw1 hw2 = spec k w1 w2 hw1 hw2) ∧
      (∀ y : ℝ, 0 < y → y < 2 * m →
        ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
          ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
            ((spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
              C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) ∧
      (∀ {PhysSpace : Type} [NormedAddCommGroup PhysSpace] [InnerProductSpace ℂ PhysSpace]
         [CompleteSpace PhysSpace] (S : AllShellsSystem reg seq PhysSpace),
         S.torus = T →
         ∀ b : ℝ, b < 2 * m →
           FiniteShellsUpTo S.massSpec S.multiplicity m b ∧
           (∀ lam ∈ S.massSpec ∩ Set.Icc m b,
             IsolatedInMassSpec S.massSpec lam ∧ 0 < S.multiplicity lam ∧ S.multiplicity lam < ⊤) ∧
           IsolatedInMassSpec S.massSpec m ∧
           0 < S.multiplicity m ∧ S.multiplicity m < ⊤) := by
  -- Construct `T : TorusCountSystem reg seq` discharging BOTH `markov_ratio_at_lw` and `cylinder_patch_revelation_bayes`!
  let T : TorusCountSystem reg seq :=
    { m := m
      hm := hm
      spec := spec
      perron := perron
      perronVec := perronVec
      isConcrete := isConcrete
      C_mix := 2 * C_box
      C_mix_pos := by linarith
      w_thresh := fun K => max (w_thresh K) 2
      k_thresh := k_thresh
      markov_ratio_at_lw := by
        intro K hK w k w1 w2 hw1 hw2 hw_ge hk_ge lw hlw1 hw1_le hlw2 hw2_le hsmall
        have hw_orig : w_thresh K ≤ w := le_trans (le_max_left _ _) hw_ge
        have hw2' : 2 ≤ w := le_trans (le_max_right _ _) hw_ge
        have hlw_pos : 0 < lw := by
          have hlog_pos : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
          have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
          exact Nat.ceil_pos.mpr (mul_pos hK_pos hlog_pos)
        let ε : ℝ := C_box * (w : ℝ) ^ 4 * Real.exp (-(m / 2) * (lw : ℝ) / 8)
        have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
        have h2ε : 2 * ε ≤ 1 / 2 := by dsimp [ε]; linarith
        obtain ⟨t0, ht0⟩ := hfinite_box_4_2 K hK w k w1 w2 hw1 hw2 hw_orig hk_ge hlw1 hw1_le hlw2 hw2_le h2ε hlw_pos
        let _ := prod_neZero_of_pos seq k w1 hw1
        let _ := prod_neZero_of_pos seq k w2 hw2
        dsimp only
        intro s
        have hres := torusBox_log_ratio_to_markov_ratio_4_3_proof w1 w2 (seq.R k) hw1 hw2
          (seq.R_ge_three k) (seq.β k) (seq.h k)
          (spec k w1 w2 hw1 hw2) (perron k w1 w2 hw1 hw2) (perronVec k w1 w2 hw1 hw2)
          (isConcrete k w1 w2 hw1 hw2)
          (fun t ht => letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k);
            torusBoxModel w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le)
          (fun t ht σ => letI : NeZero (t * seq.R k) := neZero_mul_of_ge ht (seq.R_ge_three k);
            torusBoxModel_hamiltonian_eq w1 w2 t (seq.R k) hw1 hw2 ht (seq.R_ge_three k) (seq.β k) (seq.h k) (seq.β_pos k).le σ)
          (seq.R k * lw) (Nat.mul_pos (seq.R_pos k) hlw_pos) ε hε_nn t0 ht0 s
        have h1 := hres.2 (by linarith)
        have hrew : 1 + 2 * ε = 1 + 2 * C_box * (w : ℝ) ^ 4 * Real.exp (-(m / 2) * (lw : ℝ) / 8) := by
          dsimp [ε]; ring
        rw [hrew] at h1
        exact h1
      cylinder_patch_revelation_bayes := by
        intro ν hν0 hνm
        obtain ⟨C_pat, k_pat, w_pat, hCpat, hdlr⟩ := hlocal_dlr ν hν0 hνm
        obtain ⟨C_ext, k0, w0, hCext, hcov⟩ :=
          thm31_torusBoxModel_dlr_cov_bound (E ν hν0 hνm)
            (fun k w hw => spec k w w hw hw) (fun k w hw => perron k w w hw hw)
            (fun k w hw => perronVec k w w hw hw) (fun k w hw => isConcrete k w w hw hw)
            C_pat hCpat k_pat w_pat hdlr
        refine ⟨C_pat, 4 * C_ext, k0, w0, hCpat, by linarith, ?_⟩
        intro k w hw hk hw_ge
        let _ := prod_neZero_of_pos seq k w hw
        dsimp only
        intro ψ hψ_mono hψ_cent
        obtain ⟨p, hp_le, hcov_le⟩ := hcov k w hw hk hw_ge ψ hψ_mono hψ_cent
        rw [hE_ν ν hν0 hνm] at hcov_le
        let l : ℕ := w / 4
        let c : ℝ := 4 * C_ext * Real.exp (-ν * ((l : ℝ) - 1))
        have hc_nn : 0 ≤ c := by dsimp [c]; positivity
        refine ⟨p, (fun _ s' => 1 + c * realSgn (ψ s')), (fun _ _ => 1), hp_le, ?_, ?_⟩
        · intro _ s'
          refine ⟨?_, ?_⟩
          · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hc_nn]
            have hsgn : |realSgn (ψ s')| ≤ 1 := by dsimp [realSgn]; split_ifs <;> norm_num
            nlinarith
          · rw [sub_self, abs_zero]; exact hc_nn
        · refine le_trans hcov_le (le_of_eq ?_)
          have hEabs_nn : 0 ≤ ∑ s', stationaryLawOfPerron (perronVec k w w hw hw) s' * |ψ s'| :=
            Finset.sum_nonneg fun s' _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)
          have hterm : ∀ j : Fin p,
              2 * |∑ s', stationaryLawOfPerron (perronVec k w w hw hw) s' * ψ s' *
                ((1 + c * realSgn (ψ s')) - 1)| =
              (8 * C_ext * Real.exp (-ν * ((l : ℝ) - 1))) *
                (∑ s', stationaryLawOfPerron (perronVec k w w hw hw) s' * |ψ s'|) := by
            intro _
            have hinner : (∑ s', stationaryLawOfPerron (perronVec k w w hw hw) s' * ψ s' *
                  ((1 + c * realSgn (ψ s')) - 1)) =
                c * ∑ s', stationaryLawOfPerron (perronVec k w w hw hw) s' * |ψ s'| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s' _ => ?_
              have hpsgn : ψ s' * realSgn (ψ s') = |ψ s'| := by
                dsimp [realSgn]
                split_ifs with h1 h2
                · rw [mul_one, abs_of_pos h1]
                · rw [mul_neg_one, abs_of_neg h2]
                · have h0 : ψ s' = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
                  simp [h0]
              calc stationaryLawOfPerron (perronVec k w w hw hw) s' * ψ s' * (1 + c * realSgn (ψ s') - 1)
                  = c * (stationaryLawOfPerron (perronVec k w w hw hw) s' * (ψ s' * realSgn (ψ s'))) := by ring
                _ = c * (stationaryLawOfPerron (perronVec k w w hw hw) s' * |ψ s'|) := by rw [hpsgn]
            rw [hinner, abs_of_nonneg (mul_nonneg hc_nn hEabs_nn)]
            dsimp [c]; ring
          rw [Finset.sum_congr rfl fun j _ => hterm j]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring }
  refine ⟨T, rfl, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro y hy0 hy2m
    exact torus_state_count_proof T y hy0 hy2m
  · intro PhysSpace _ _ _ S hST b hb
    have h41 : ∀ y : ℝ, 0 < y → y < 2 * S.torus.m →
        ∃ C_y : ℝ, ∃ k_y w_y : ℕ, 0 < C_y ∧
          ∀ k j : ℕ, k_y ≤ k → w_y ≤ 2 ^ j →
            ((S.torus.spec k (2 ^ j) (2 ^ j) Nat.one_le_two_pow Nat.one_le_two_pow).eigCount y : ℝ) ≤
              C_y * ((2 ^ j : ℕ) : ℝ) ^ 2 := by
      rw [hST]; exact fun y hy0 hy2m => torus_state_count_proof T y hy0 hy2m
    have hres := all_shells_below_threshold_of S h41 b (by rw [hST]; exact hb)
    rw [hST] at hres
    exact hres

/-! ### Public Target #65: Common Limiting Characteristic Functional Across Admissible Approaches & Hamiltonian Coupling Uniqueness -/

/-- (`P155–190`, `P260–272`, and two-spin four-configuration Ising coupling recovery):
1. **Two-approach common characteristic functional (`Theorem 2.1` comparison):** given any two
 admissible `BulkScalingSystem`s `B₁` (along `seq₁`) and `B₂` (along `seq₂`) with test maps
 `f₁, f₂ : Test → ...` whose fixed-cutoff limits `charFn_lim_M` agree for every `M`, the
 limiting laws `X₁ : B₁.LimitLaw` and `X₂ : B₂.LimitLaw` produced via `cutoff_diagonal_limit`
 and `continuity_bridge` have **identical characteristic values on the mapped tests**
 `B₁.lawCharFn X₁ (f₁ f) = B₂.lawCharFn X₂ (f₂ f)` for every `f : Test`.
2. **Fixed-cutoff tilted quotient convergence & finite weight tail:** for any complex numerator
 sequence `N_k → N_∞` and real denominator sequence `D_k → D_∞ > 0`, `N_k / (D_k : ℂ) → N_∞ / (D_∞ : ℂ)`;
 and under a finite second-moment bound `∑ p a * (W a)² ≤ K`, the truncation tail
 `∑ p a * (if T < W a then W a else 0) ≤ K / T`.
3. **Exact two-spin four-configuration mixed finite-difference recovery of `FiniteIsingModel`
 couplings & fields:** for any `M : FiniteIsingModel V` and distinct `x ≠ y`, toggling `(σ x, σ y)`
 across the four configurations `(++, +-, -+, --)` recovers `4 * M.J x y`, hence
 `∀ σ, M₁.hamiltonian σ = M₂.hamiltonian σ` implies `∀ x y, M₁.J x y = M₂.J x y` and
 `∀ x, M₁.h x = M₂.h x`. -/
theorem sec2_common_limit_and_hamiltonian_uniqueness_proof :
    (∀ {reg₁ reg₂ : Regime} {seq₁ : RegimeSequence reg₁} {seq₂ : RegimeSequence reg₂}
       {Phys₁ Phys₂ Test : Type}
       (B₁ : BulkScalingSystem reg₁ seq₁ Phys₁) (B₂ : BulkScalingSystem reg₂ seq₂ Phys₂)
       (f₁ : Test → B₁.Test) (f₂ : Test → B₂.Test),
       (∀ (M : ℕ) (f : Test), B₁.charFn_lim_M M (f₁ f) = B₂.charFn_lim_M M (f₂ f)) →
       ∃ (X₁ : B₁.LimitLaw) (X₂ : B₂.LimitLaw),
         (∀ f : B₁.Test, Filter.Tendsto (fun k => B₁.charFn_R k f) Filter.atTop (nhds (B₁.lawCharFn X₁ f))) ∧
         (∀ f : B₂.Test, Filter.Tendsto (fun k => B₂.charFn_R k f) Filter.atTop (nhds (B₂.lawCharFn X₂ f))) ∧
         ∀ f : Test, B₁.lawCharFn X₁ (f₁ f) = B₂.lawCharFn X₂ (f₂ f)) ∧
    ((∀ (N : ℕ → ℂ) (D : ℕ → ℝ) (N_lim : ℂ) (D_lim : ℝ),
        0 < D_lim → Filter.Tendsto N Filter.atTop (nhds N_lim) →
        Filter.Tendsto D Filter.atTop (nhds D_lim) →
        Filter.Tendsto (fun k => N k / (D k : ℂ)) Filter.atTop (nhds (N_lim / (D_lim : ℂ)))) ∧
     (∀ {α : Type} [Fintype α] (p W : α → ℝ) (K T : ℝ),
        (∀ a, 0 ≤ p a) → (∀ a, 0 ≤ W a) → 0 < T →
        (∑ a, p a * (W a) ^ 2) ≤ K →
        (∑ a, p a * (if T < W a then W a else 0)) ≤ K / T)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (M₁ M₂ : FiniteIsingModel V),
       (∀ σ : SpinConfig V, M₁.hamiltonian σ = M₂.hamiltonian σ) →
       (∀ x y : V, M₁.J x y = M₂.J x y) ∧ (∀ x : V, M₁.h x = M₂.h x)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · -- Part 1: Two-approach common characteristic functional
    intro reg₁ reg₂ seq₁ seq₂ Phys₁ Phys₂ Test B₁ B₂ f₁ f₂ hlim_eq
    have h1 : ∀ f : B₁.Test, ∃ L : ℂ, Filter.Tendsto (fun k => B₁.charFn_R k f) Filter.atTop (nhds L) := fun f => by
      obtain ⟨e, he_lim, he_bd⟩ := B₁.cutoff_err f
      exact cutoff_diagonal_limit (fun k => B₁.charFn_R k f) (fun k M => B₁.charFn_M k M f)
        (fun M => B₁.charFn_lim_M M f) e he_lim he_bd (fun M => B₁.cutoff_R_tendsto M f)
    have h2 : ∀ f : B₂.Test, ∃ L : ℂ, Filter.Tendsto (fun k => B₂.charFn_R k f) Filter.atTop (nhds L) := fun f => by
      obtain ⟨e, he_lim, he_bd⟩ := B₂.cutoff_err f
      exact cutoff_diagonal_limit (fun k => B₂.charFn_R k f) (fun k M => B₂.charFn_M k M f)
        (fun M => B₂.charFn_lim_M M f) e he_lim he_bd (fun M => B₂.cutoff_R_tendsto M f)
    obtain ⟨X₁, hX₁⟩ := B₁.continuity_bridge h1
    obtain ⟨X₂, hX₂⟩ := B₂.continuity_bridge h2
    refine ⟨X₁, X₂, hX₁, hX₂, fun f => ?_⟩
    obtain ⟨e₁, he₁_lim, he₁_bd⟩ := B₁.cutoff_err (f₁ f)
    obtain ⟨e₂, he₂_lim, he₂_bd⟩ := B₂.cutoff_err (f₂ f)
    have hdist_le : ∀ M : ℕ, ‖B₁.lawCharFn X₁ (f₁ f) - B₂.lawCharFn X₂ (f₂ f)‖ ≤ e₁ M + e₂ M := by
      intro M
      have hbd1 : ‖B₁.lawCharFn X₁ (f₁ f) - B₁.charFn_lim_M M (f₁ f)‖ ≤ e₁ M := by
        have hsub := (hX₁ (f₁ f)).sub (B₁.cutoff_R_tendsto M (f₁ f))
        exact le_of_tendsto hsub.norm (Filter.Eventually.of_forall fun k => he₁_bd k M)
      have hbd2 : ‖B₂.lawCharFn X₂ (f₂ f) - B₂.charFn_lim_M M (f₂ f)‖ ≤ e₂ M := by
        have hsub := (hX₂ (f₂ f)).sub (B₂.cutoff_R_tendsto M (f₂ f))
        exact le_of_tendsto hsub.norm (Filter.Eventually.of_forall fun k => he₂_bd k M)
      rw [← hlim_eq M f] at hbd2
      have htri : B₁.lawCharFn X₁ (f₁ f) - B₂.lawCharFn X₂ (f₂ f) =
          (B₁.lawCharFn X₁ (f₁ f) - B₁.charFn_lim_M M (f₁ f)) -
          (B₂.lawCharFn X₂ (f₂ f) - B₁.charFn_lim_M M (f₁ f)) := by ring
      rw [htri]
      exact le_trans (norm_sub_le _ _) (add_le_add hbd1 hbd2)
    have hle0 : ‖B₁.lawCharFn X₁ (f₁ f) - B₂.lawCharFn X₂ (f₂ f)‖ ≤ 0 := by
      have hsum_lim : Filter.Tendsto (fun M => e₁ M + e₂ M) Filter.atTop (nhds (0 + 0)) :=
        he₁_lim.add he₂_lim
      rw [add_zero] at hsum_lim
      exact ge_of_tendsto hsum_lim (Filter.Eventually.of_forall hdist_le)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
  · -- Part 2a: Tilted quotient limit
    intro N D N_lim D_lim hD_pos hN hD
    have hDc : Filter.Tendsto (fun k => (D k : ℂ)) Filter.atTop (nhds (D_lim : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hD
    exact hN.div hDc (Complex.ofReal_ne_zero.mpr hD_pos.ne')
  · -- Part 2b: Uniform `L²` Markov-Chebyshev truncation tail `≤ K / T`
    intro α _ p W K T hp hW hT hL2
    rw [le_div_iff₀ hT]
    calc (∑ a, p a * (if T < W a then W a else 0)) * T
        = ∑ a, p a * ((if T < W a then W a else 0) * T) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a, p a * (W a) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hp a)
          split_ifs with hlt
          · nlinarith [hW a]
          · simp [sq_nonneg]
      _ ≤ K := hL2
  · -- Part 3: 4-spin discrete second-difference uniqueness of `FiniteIsingModel` couplings & fields
    intro V _ _ M₁ M₂ hH
    -- Helper: flipping a single site `x` from `false` to `true` (all other sites fixed at `σ`) changes `H` by
    -- `2 * M.h x + 2 * ∑_{z ≠ x} M.J x z * spinVal (σ z)`
    have hflip1 : ∀ (M : FiniteIsingModel V) (x : V) (σ : SpinConfig V),
        M.hamiltonian (Function.update σ x true) - M.hamiltonian (Function.update σ x false) =
          2 * M.h x + 2 * ∑ z ∈ Finset.univ.erase x, M.J x z * spinVal (σ z) := by
      intro M x σ
      let σp := Function.update σ x true
      let σm := Function.update σ x false
      have hval_p : spinVal (σp x) = 1 := by simp [σp, spinVal]
      have hval_m : spinVal (σm x) = -1 := by simp [σm, spinVal]
      have hoth_p : ∀ z ≠ x, σp z = σ z := fun z hz => Function.update_of_ne hz true σ
      have hoth_m : ∀ z ≠ x, σm z = σ z := fun z hz => Function.update_of_ne hz false σ
      unfold FiniteIsingModel.hamiltonian
      have hfield : (∑ i : V, M.h i * spinVal (σp i)) - (∑ i : V, M.h i * spinVal (σm i)) = 2 * M.h x := by
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        have hzero : (∑ i ∈ Finset.univ.erase x, (M.h i * spinVal (σp i) - M.h i * spinVal (σm i))) = 0 :=
          Finset.sum_eq_zero fun z hz => by
            have hzx := (Finset.mem_erase.mp hz).1
            rw [hoth_p z hzx, hoth_m z hzx, sub_self]
        rw [hzero, add_zero, hval_p, hval_m]; ring
      have hbond :
          (∑ i : V, ∑ j : V, M.J i j * spinVal (σp i) * spinVal (σp j)) -
          (∑ i : V, ∑ j : V, M.J i j * spinVal (σm i) * spinVal (σm j)) =
          4 * ∑ z ∈ Finset.univ.erase x, M.J x z * spinVal (σ z) := by
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        have hrow_x :
            (∑ j : V, M.J x j * spinVal (σp x) * spinVal (σp j)) -
            (∑ j : V, M.J x j * spinVal (σm x) * spinVal (σm j)) =
            2 * ∑ z ∈ Finset.univ.erase x, M.J x z * spinVal (σ z) := by
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
            M.J_diag x, zero_mul, zero_mul, zero_mul, zero_mul, sub_self, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z hz => ?_
          have hzx := (Finset.mem_erase.mp hz).1
          rw [hval_p, hval_m, hoth_p z hzx, hoth_m z hzx]; ring
        have hrows_other :
            (∑ i ∈ Finset.univ.erase x,
              ((∑ j : V, M.J i j * spinVal (σp i) * spinVal (σp j)) -
               (∑ j : V, M.J i j * spinVal (σm i) * spinVal (σm j)))) =
            2 * ∑ z ∈ Finset.univ.erase x, M.J x z * spinVal (σ z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hix := (Finset.mem_erase.mp hi).1
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
          have hrest : (∑ j ∈ Finset.univ.erase x,
              (M.J i j * spinVal (σp i) * spinVal (σp j) - M.J i j * spinVal (σm i) * spinVal (σm j))) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have hjx := (Finset.mem_erase.mp hj).1
              rw [hoth_p i hix, hoth_m i hix, hoth_p j hjx, hoth_m j hjx, sub_self]
          rw [hrest, add_zero, hoth_p i hix, hoth_m i hix, hval_p, hval_m, M.J_symm i x]; ring
        rw [hrow_x, hrows_other]; ring
      linarith
    have hJ_eq : ∀ x y : V, M₁.J x y = M₂.J x y := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; rw [M₁.J_diag x, M₂.J_diag x]
      · let σ0 : SpinConfig V := fun _ => false
        have hdiff : ∀ M : FiniteIsingModel V,
            (M.hamiltonian (Function.update (Function.update σ0 y true) x true) -
             M.hamiltonian (Function.update (Function.update σ0 y true) x false)) -
            (M.hamiltonian (Function.update (Function.update σ0 y false) x true) -
             M.hamiltonian (Function.update (Function.update σ0 y false) x false)) =
            4 * M.J x y := by
          intro M
          rw [hflip1 M x (Function.update σ0 y true), hflip1 M x (Function.update σ0 y false)]
          have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩
          have hsum_sub :
              (∑ z ∈ Finset.univ.erase x, M.J x z * spinVal (Function.update σ0 y true z)) -
              (∑ z ∈ Finset.univ.erase x, M.J x z * spinVal (Function.update σ0 y false z)) =
              2 * M.J x y := by
            rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hy_mem]
            have hrest : (∑ z ∈ (Finset.univ.erase x).erase y,
                (M.J x z * spinVal (Function.update σ0 y true z) -
                 M.J x z * spinVal (Function.update σ0 y false z))) = 0 :=
              Finset.sum_eq_zero fun z hz => by
                have hzy := (Finset.mem_erase.mp hz).1
                rw [Function.update_of_ne hzy, Function.update_of_ne hzy, sub_self]
            rw [hrest, add_zero, Function.update_self, Function.update_self]
            simp [spinVal]; ring
          linarith
        have h1 := hdiff M₁
        have h2 := hdiff M₂
        rw [hH _, hH _, hH _, hH _] at h1
        linarith
    refine ⟨hJ_eq, fun x => ?_⟩
    let σ0 : SpinConfig V := fun _ => false
    have h1 := hflip1 M₁ x σ0
    have h2 := hflip1 M₂ x σ0
    rw [hH _, hH _] at h1
    have hsum_eq : (∑ z ∈ Finset.univ.erase x, M₁.J x z * spinVal (σ0 z)) =
        ∑ z ∈ Finset.univ.erase x, M₂.J x z * spinVal (σ0 z) :=
      Finset.sum_congr rfl fun z _ => by rw [hJ_eq x z]
    linarith

end IsingStableParticles.Proofs
