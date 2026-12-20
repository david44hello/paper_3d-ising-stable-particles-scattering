-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingStableParticles.Defs.CoreMath
public import IsingStableParticles.Defs.PaperInterfaces
public import IsingStableParticles.Proofs.BulkExterior
public import IsingStableParticles.Proofs.SpectralScatteringCore

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.ENNReal.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

public section

namespace IsingStableParticles.Proofs

open scoped BigOperators

/-! ### Section 5: Lemma 5.1 (public Lemma 5.2) -/

/-- Lemma 5.1 (public Lemma 5.2): For `m ≤ b < y₀ < 2m` and `a > 0` with `b² + 2a² < y₀²`,
unless the `[m, b]` representation consists of finitely many mass shells of finite multiplicity,
for every `n` there exist `n` flat-packet unit vectors supported on `[-a, a]²` with energy at most
`y₀` whose spatial translates by `(π / a) ℤ²` are pairwise orthonormal. -/
theorem flat_packets_orthonormal_translates_proof (S : SpectralFiberSystem)
    (y0 a : ℝ) (hby0 : S.b < y0) (hy02m : y0 < 2 * S.m) (ha : 0 < a)
    (hsq : S.b ^ 2 + 2 * a ^ 2 < y0 ^ 2)
    (hnotfin : ¬ FiniteShellsUpTo S.massSpec S.multiplicity S.m S.b) (n : ℕ) :
    ∃ e : Fin n → S.Fiber,
      (∀ lam p1 p2 : ℝ, S.m ≤ lam → lam ≤ S.b → |p1| ≤ a → |p2| ≤ a →
        Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0) ∧
      (∀ i j : Fin n, ∀ k1 k2 l1 l2 : ℤ,
        ((1 / (4 * a ^ 2) : ℝ) : ℂ) *
          (∫ p1 in (-a)..a, ∫ p2 in (-a)..a,
            star (spatialPhase ((k1 : ℝ) * Real.pi / a) ((k2 : ℝ) * Real.pi / a) p1 p2) *
              spatialPhase ((l1 : ℝ) * Real.pi / a) ((l2 : ℝ) * Real.pi / a) p1 p2) *
          S.innerK (e i) (e j) =
        if (i = j ∧ k1 = l1 ∧ k2 = l2) then 1 else 0) := by
  have _ := hy02m
  obtain ⟨e, he⟩ := S.inf_dim_orthonormal hnotfin n
  refine ⟨e, ?_, ?_⟩
  · intro lam p1 p2 hmlam hlamb hp1 hp2
    have hlam_nonneg : 0 ≤ lam := le_trans (le_of_lt S.hm) hmlam
    have hy0_pos : 0 < y0 := lt_of_lt_of_le S.hm (le_trans S.hmb (le_of_lt hby0))
    have hlam_sq : lam ^ 2 ≤ S.b ^ 2 :=
      pow_le_pow_left₀ hlam_nonneg hlamb 2
    have hp1_sq : p1 ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs p1]
      exact pow_le_pow_left₀ (abs_nonneg p1) hp1 2
    have hp2_sq : p2 ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs p2]
      exact pow_le_pow_left₀ (abs_nonneg p2) hp2 2
    have hsum : lam ^ 2 + p1 ^ 2 + p2 ^ 2 ≤ y0 ^ 2 := by linarith
    calc
      Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ Real.sqrt (y0 ^ 2) := Real.sqrt_le_sqrt hsum
      _ = y0 := Real.sqrt_sq (le_of_lt hy0_pos)
  · intro i j k1 k2 l1 l2
    rw [spatial_fourier_orthonormal_square a ha k1 k2 l1 l2, he i j]
    by_cases hij : i = j <;> by_cases hkl : k1 = l1 ∧ k2 = l2
    · simp [hij, hkl]
    · simp [hij, hkl]
    · simp [hij, hkl]
    · simp [hij, hkl]

/-! ### Section 5: Proposition 5.2 (public Proposition 5.3) -/

private lemma finite_shells_up_to_of_torus (S : AllShellsSystem)
    (h_torus : ∀ y : ℝ, 0 < y → y < 2 * S.torus.traceSys.m →
      ∃ C_y : ℝ, ∃ R_y w_y : ℕ, 0 < C_y ∧
        ∀ R j : ℕ, R_y ≤ R → w_y ≤ 2 ^ j →
          ((S.torus.traceSys.spec R (2 ^ j) (2 ^ j)).eigCount y : ℝ) ≤
            C_y * ((2 ^ j : ℕ) : ℝ) ^ 2)
    (b : ℝ) (hb : b < 2 * S.torus.traceSys.m) :
    FiniteShellsUpTo S.massSpec S.multiplicity S.torus.traceSys.m b := by
  set m := S.torus.traceSys.m
  have hm : 0 < m := S.torus.traceSys.hm
  by_cases hbm : b < m
  · have hempty : S.massSpec ∩ Set.Icc m b = ∅ := by
      ext lam
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h1 h2
      linarith
    exact ⟨by rw [hempty]; exact Set.finite_empty, by rw [hempty]; simp⟩
  · push Not at hbm
    by_contra hnotfin
    set y0 : ℝ := b + (2 * m - b) / 3 with hy0_def
    set y : ℝ := b + 2 * (2 * m - b) / 3 with hy_def
    have hby0 : b < y0 := by linarith
    have hy0y : y0 < y := by linarith
    have hy2m : y < 2 * m := by linarith
    have hy_pos : 0 < y := by linarith
    have hdiff_sq : 0 < y0 ^ 2 - b ^ 2 := by nlinarith
    set a : ℝ := Real.sqrt ((y0 ^ 2 - b ^ 2) / 4) with ha_def
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have hsq : b ^ 2 + 2 * a ^ 2 < y0 ^ 2 := by
      have ha_sq : a ^ 2 = (y0 ^ 2 - b ^ 2) / 4 := Real.sq_sqrt (by linarith)
      linarith
    set t : ℝ := 1 with ht_def
    set α : ℝ := Real.exp (-t * y0) with hα_def
    set β : ℝ := Real.exp (-t * y) with hβ_def
    have hβα : β < α := Real.exp_lt_exp.mpr (by linarith)
    have hαβ_pos : 0 < α - β := by linarith
    have h2β_pos : 0 < 2 + β := by
      have : 0 < β := Real.exp_pos _
      linarith
    set ε : ℝ := min 1 ((α - β) / (12 * (2 + β))) with hε_def
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hαβ_pos (by linarith))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le2 : ε ≤ (α - β) / (12 * (2 + β)) := min_le_right _ _
    set η : ℝ := (2 + ε) * ε with hη_def
    have hη_bound : (2 + β) * η ≤ (α - β) / 4 := by
      have h1 : 2 + ε ≤ 3 := by linarith
      have h2 : η ≤ 3 * ε := by nlinarith
      have h3 : (2 + β) * (3 * ε) ≤ (α - β) / 4 := by
        have hmul := mul_le_mul_of_nonneg_left hε_le2 (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 3) h2β_pos))
        have hrhs : 3 * (2 + β) * ((α - β) / (12 * (2 + β))) = (α - β) / 4 := by
          field_simp [ne_of_gt h2β_pos]
          ring
        linarith
      nlinarith
    set δ : ℝ := α - β - (2 + β) * η - (α - β) / 4 with hδ_def
    have hδ_pos : 0 < δ := by linarith
    obtain ⟨C_y, R_y, w_y, hCy_pos, hcount⟩ := h_torus y hy_pos hy2m
    have hcontrad : ∀ n : ℕ, 1 ≤ n → ∃ w_s : ℕ, ∀ j : ℕ, w_s ≤ 2 ^ j →
        (n : ℝ) * ((Nat.floor (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi)) : ℕ) : ℝ) ^ 2 * δ ≤
          C_y * ((2 ^ j : ℕ) : ℝ) ^ 2 := by
      intro n hn1
      set F := S.fiber b hbm hb
      have hFm : F.m = m := S.fiber_m b hbm hb
      have hFb : F.b = b := S.fiber_b b hbm hb
      have hFspec : F.massSpec = S.massSpec := S.fiber_spec b hbm hb
      have hFmult : F.multiplicity = S.multiplicity := S.fiber_mult b hbm hb
      have hnotfinF : ¬ FiniteShellsUpTo F.massSpec F.multiplicity F.m F.b := by
        rw [hFm, hFb, hFspec, hFmult]; exact hnotfin
      obtain ⟨e, he_energy, he_gram⟩ := flat_packets_orthonormal_translates_proof F y0 a
        (by rw [hFb]; exact hby0) (by rw [hFm]; linarith) ha_pos
        (by rw [hFb]; exact hsq) hnotfinF n
      have he_energy' : ∀ lam p1 p2 : ℝ, m ≤ lam → lam ≤ b → |p1| ≤ a → |p2| ≤ a →
          Real.sqrt (lam ^ 2 + p1 ^ 2 + p2 ^ 2) ≤ y0 := by
        intro lam p1 p2 h1 h2 hp1 hp2
        exact he_energy lam p1 p2 (by rw [hFm]; exact h1) (by rw [hFb]; exact h2) hp1 hp2
      obtain ⟨w_s0, hw_s0⟩ := S.sampling_rank_lower b hbm hb y0 y a t ε
        hby0 hy0y hy2m ha_pos hsq zero_lt_one hε_pos n hn1 e he_energy' he_gram
      refine ⟨max w_y w_s0, fun j hj => ?_⟩
      have hj_y : w_y ≤ 2 ^ j := le_trans (le_max_left _ _) hj
      have hj_s : w_s0 ≤ 2 ^ j := le_trans (le_max_right _ _) hj
      obtain ⟨R_s, hR_s⟩ := hw_s0 j hj_s
      set R := max R_y R_s
      have hlow := hR_s R (le_max_right _ _)
      have hhigh := hcount R j (le_max_left _ _) hj_y
      have hNw_cast : ((n * (Nat.floor (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi))) ^ 2 : ℕ) : ℝ) =
          (n : ℝ) * ((Nat.floor (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi)) : ℕ) : ℝ) ^ 2 := by
        push_cast; rfl
      have hlow' : (n : ℝ) * ((Nat.floor (a * ((2 ^ j : ℕ) : ℝ) / (4 * Real.pi)) : ℕ) : ℝ) ^ 2 * δ ≤
          ((S.torus.traceSys.spec R (2 ^ j) (2 ^ j)).eigCount y : ℝ) := by
        simpa [hNw_cast, hδ_def, hα_def, hβ_def, hη_def] using hlow
      exact le_trans hlow' hhigh
    exact sampling_rank_contradiction C_y a δ hCy_pos ha_pos hδ_pos hcontrad

private lemma isolated_of_finite_larger_interval (massSpec : Set ℝ) (m b b' : ℝ)
    (hge : ∀ μ ∈ massSpec, m ≤ μ)
    (hfin : (massSpec ∩ Set.Icc m b').Finite)
    (hbb' : b < b')
    (lam : ℝ) (hlam : lam ∈ massSpec ∩ Set.Icc m b) :
    IsolatedInMassSpec massSpec lam := by
  refine ⟨hlam.1, ?_⟩
  let F : Finset ℝ := hfin.toFinset.erase lam
  have hF_pos : ∀ μ ∈ F, 0 < |μ - lam| := by
    intro μ hμ
    have hne : μ ≠ lam := (Finset.mem_erase.mp hμ).1
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  have hmargin : 0 < b' - lam := by linarith [hlam.2.2]
  by_cases hF_empty : F = ∅
  · refine ⟨b' - lam, hmargin, fun μ hμ hne => ?_⟩
    have hμ_gt : b' < μ := by
      by_contra hle
      push Not at hle
      have hmem : μ ∈ F := by
        rw [Finset.mem_erase]
        refine ⟨hne, hfin.mem_toFinset.mpr ⟨hμ, hge μ hμ, hle⟩⟩
      rw [hF_empty] at hmem
      exact Finset.notMem_empty μ hmem
    rw [abs_of_pos (by linarith [hlam.2.2])]
    linarith
  · have hF_ne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF_empty
    set dF : ℝ := (F.image (fun μ => |μ - lam|)).min' (hF_ne.image _) with hdF_def
    have hdF_pos : 0 < dF := by
      have hmem := Finset.min'_mem (F.image (fun μ => |μ - lam|)) (hF_ne.image _)
      rw [Finset.mem_image] at hmem
      obtain ⟨μ, hμF, hμeq⟩ := hmem
      rw [hdF_def, ← hμeq]
      exact hF_pos μ hμF
    refine ⟨min (b' - lam) dF, lt_min hmargin hdF_pos, fun μ hμ hne => ?_⟩
    by_cases hμ_le : μ ≤ b'
    · have hμF : μ ∈ F := by
        rw [Finset.mem_erase]
        exact ⟨hne, hfin.mem_toFinset.mpr ⟨hμ, hge μ hμ, hμ_le⟩⟩
      have hle : dF ≤ |μ - lam| :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hμF)
      exact le_trans (min_le_right _ _) hle
    · push Not at hμ_le
      have hle : b' - lam ≤ |μ - lam| := by
        rw [abs_of_pos (by linarith [hlam.2.2])]
        linarith
      exact le_trans (min_le_left _ _) hle

/-- Hypothesis-parametrized proof of Proposition 5.2 (public Proposition 5.3), taking the torus
state count (Theorem 4.1) for `S.torus` as an explicit hypothesis. -/
theorem all_shells_below_threshold_of (S : AllShellsSystem)
    (h_torus : ∀ y : ℝ, 0 < y → y < 2 * S.torus.traceSys.m →
      ∃ C_y : ℝ, ∃ R_y w_y : ℕ, 0 < C_y ∧
        ∀ R j : ℕ, R_y ≤ R → w_y ≤ 2 ^ j →
          ((S.torus.traceSys.spec R (2 ^ j) (2 ^ j)).eigCount y : ℝ) ≤
            C_y * ((2 ^ j : ℕ) : ℝ) ^ 2)
    (b : ℝ) (hb : b < 2 * S.torus.traceSys.m) :
    FiniteShellsUpTo S.massSpec S.multiplicity S.torus.traceSys.m b ∧
    (∀ lam ∈ S.massSpec ∩ Set.Icc S.torus.traceSys.m b,
      IsolatedInMassSpec S.massSpec lam ∧ S.multiplicity lam < ⊤) ∧
    IsolatedInMassSpec S.massSpec S.torus.traceSys.m ∧
    S.multiplicity S.torus.traceSys.m < ⊤ := by
  set m := S.torus.traceSys.m
  have hm : 0 < m := S.torus.traceSys.hm
  have hfin_b : FiniteShellsUpTo S.massSpec S.multiplicity m b :=
    finite_shells_up_to_of_torus S h_torus b hb
  set b' : ℝ := (b + 2 * m) / 2 with hb'_def
  have hbb' : b < b' := by linarith
  have hb'2m : b' < 2 * m := by linarith
  have hfin_b' : FiniteShellsUpTo S.massSpec S.multiplicity m b' :=
    finite_shells_up_to_of_torus S h_torus b' hb'2m
  have hiso_b : ∀ lam ∈ S.massSpec ∩ Set.Icc m b,
      IsolatedInMassSpec S.massSpec lam ∧ S.multiplicity lam < ⊤ := fun lam hlam =>
    ⟨isolated_of_finite_larger_interval S.massSpec m b b' S.massSpec_ge_m hfin_b'.1 hbb' lam hlam,
     hfin_b.2 lam hlam⟩
  have hfin_mid : FiniteShellsUpTo S.massSpec S.multiplicity m (3 / 2 * m) :=
    finite_shells_up_to_of_torus S h_torus (3 / 2 * m) (by linarith)
  have hm_mem : m ∈ S.massSpec := by
    by_contra hm_not
    let F : Finset ℝ := hfin_mid.1.toFinset
    by_cases hF_empty : F = ∅
    · obtain ⟨lam, hlam_spec, hlam_lt⟩ := S.m_is_lower_edge (m / 2) (by linarith)
      have hlam_mem : lam ∈ F :=
        hfin_mid.1.mem_toFinset.mpr ⟨hlam_spec, S.massSpec_ge_m lam hlam_spec, by linarith⟩
      rw [hF_empty] at hlam_mem
      exact Finset.notMem_empty lam hlam_mem
    · have hF_ne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF_empty
      set μ0 : ℝ := F.min' hF_ne
      have hμ0_mem : μ0 ∈ S.massSpec ∩ Set.Icc m (3 / 2 * m) :=
        hfin_mid.1.mem_toFinset.mp (Finset.min'_mem F hF_ne)
      have hμ0_gt : m < μ0 := lt_of_le_of_ne hμ0_mem.2.1 (fun heq => hm_not (heq ▸ hμ0_mem.1))
      obtain ⟨lam, hlam_spec, hlam_lt⟩ := S.m_is_lower_edge (μ0 - m) (by linarith)
      have hlam_mem : lam ∈ F :=
        hfin_mid.1.mem_toFinset.mpr ⟨hlam_spec, S.massSpec_ge_m lam hlam_spec, by linarith [hμ0_mem.2.2]⟩
      have hle : μ0 ≤ lam := Finset.min'_le F lam hlam_mem
      linarith
  have hm_in_Icc : m ∈ S.massSpec ∩ Set.Icc m m := ⟨hm_mem, le_rfl, le_rfl⟩
  have hm_iso : IsolatedInMassSpec S.massSpec m :=
    isolated_of_finite_larger_interval S.massSpec m m (3 / 2 * m) S.massSpec_ge_m
      hfin_mid.1 (by linarith) m hm_in_Icc
  have hm_mult : S.multiplicity m < ⊤ :=
    hfin_mid.2 m ⟨hm_mem, le_rfl, by linarith⟩
  exact ⟨hfin_b, hiso_b, hm_iso, hm_mult⟩

/-! ### Section 5: Proposition 5.3 (public Proposition 5.4) -/

private lemma cook_limit_isometry
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (embed : DenseSub →ₗ[ℂ] FockSpace)
    (embed_dense : DenseRange embed)
    (embed_norm : ∀ ψ : DenseSub, ‖embed ψ‖ = ‖ψ‖)
    (VacOneSpace : Set FockSpace)
    (natFull : FockSpace →L[ℂ] PhysSpace)
    (Poincare : Type)
    (U_dense : Poincare → DenseSub → DenseSub)
    (U_fock_act : Poincare → (FockSpace →L[ℂ] FockSpace))
    (U_phys_act : Poincare → (PhysSpace →L[ℂ] PhysSpace))
    (embed_U : ∀ g ψ, embed (U_dense g ψ) = U_fock_act g (embed ψ))
    (cook : ℝ → (DenseSub →ₗ[ℂ] PhysSpace))
    (IsVacOrOneDense : DenseSub → Prop)
    (cook_nat_vac_one : ∀ t : ℝ, ∀ ψ : DenseSub, IsVacOrOneDense ψ → cook t ψ = natFull (embed ψ))
    (vacOne_in_closure : VacOneSpace ⊆ closure (embed '' {ψ : DenseSub | IsVacOrOneDense ψ}))
    (l : Filter ℝ) [Filter.NeBot l]
    (h_cauchy : ∀ ψ : DenseSub, Cauchy (Filter.map (fun t : ℝ => cook t ψ) l))
    (h_norm : ∀ ψ : DenseSub, Filter.Tendsto (fun t : ℝ => ‖cook t ψ‖) l (nhds ‖embed ψ‖))
    (h_intertwine : ∀ g : Poincare, ∀ ψ : DenseSub,
      Filter.Tendsto (fun t : ℝ => U_phys_act g (cook t ψ) - cook t (U_dense g ψ)) l (nhds 0)) :
    ∃ W : FockSpace →ₗᵢ[ℂ] PhysSpace,
      (∀ ψ : DenseSub, Filter.Tendsto (fun t : ℝ => cook t ψ) l (nhds (W (embed ψ)))) ∧
      (∀ x ∈ VacOneSpace, W x = natFull x) ∧
      (∀ g : Poincare, ∀ x : FockSpace, U_phys_act g (W x) = W (U_fock_act g x)) := by
  have hex : ∀ ψ : DenseSub, ∃ y : PhysSpace, Filter.Tendsto (fun t : ℝ => cook t ψ) l (nhds y) :=
    fun ψ => CompleteSpace.complete (h_cauchy ψ)
  let wFun : DenseSub → PhysSpace := fun ψ => Classical.choose (hex ψ)
  have hw_tendsto : ∀ ψ : DenseSub, Filter.Tendsto (fun t : ℝ => cook t ψ) l (nhds (wFun ψ)) :=
    fun ψ => Classical.choose_spec (hex ψ)
  have hw_add : ∀ ψ1 ψ2 : DenseSub, wFun (ψ1 + ψ2) = wFun ψ1 + wFun ψ2 := by
    intro ψ1 ψ2
    have h1 : Filter.Tendsto (fun t : ℝ => cook t (ψ1 + ψ2)) l (nhds (wFun (ψ1 + ψ2))) :=
      hw_tendsto (ψ1 + ψ2)
    have h2 : Filter.Tendsto (fun t : ℝ => cook t (ψ1 + ψ2)) l (nhds (wFun ψ1 + wFun ψ2)) := by
      simpa only [map_add] using (hw_tendsto ψ1).add (hw_tendsto ψ2)
    exact tendsto_nhds_unique h1 h2
  have hw_smul : ∀ (c : ℂ) (ψ : DenseSub), wFun (c • ψ) = c • wFun ψ := by
    intro c ψ
    have h1 : Filter.Tendsto (fun t : ℝ => cook t (c • ψ)) l (nhds (wFun (c • ψ))) :=
      hw_tendsto (c • ψ)
    have h2 : Filter.Tendsto (fun t : ℝ => cook t (c • ψ)) l (nhds (c • wFun ψ)) := by
      simpa only [map_smul] using (hw_tendsto ψ).const_smul c
    exact tendsto_nhds_unique h1 h2
  have hw_norm : ∀ ψ : DenseSub, ‖wFun ψ‖ = ‖ψ‖ := by
    intro ψ
    have h1 : Filter.Tendsto (fun t : ℝ => ‖cook t ψ‖) l (nhds ‖wFun ψ‖) := (hw_tendsto ψ).norm
    have h2 := h_norm ψ
    rw [embed_norm ψ] at h2
    exact tendsto_nhds_unique h1 h2
  let wLin : DenseSub →ₗ[ℂ] PhysSpace :=
    { toFun := wFun
      map_add' := hw_add
      map_smul' := hw_smul }
  let wCLM : DenseSub →L[ℂ] PhysSpace :=
    wLin.mkContinuous 1 (fun ψ => by rw [one_mul]; exact le_of_eq (hw_norm ψ))
  let eIso : DenseSub →ₗᵢ[ℂ] FockSpace :=
    { toLinearMap := embed
      norm_map' := embed_norm }
  let W_clm : FockSpace →L[ℂ] PhysSpace :=
    wCLM.extend eIso.toContinuousLinearMap
  have hW_eq : ∀ ψ : DenseSub, W_clm (embed ψ) = wFun ψ := fun ψ =>
    wCLM.extend_eq (e := eIso.toContinuousLinearMap) embed_dense eIso.isometry.isUniformInducing ψ
  have hW_norm : ∀ x : FockSpace, ‖W_clm x‖ = ‖x‖ := by
    have hclosed : IsClosed {x : FockSpace | ‖W_clm x‖ = ‖x‖} :=
      isClosed_eq W_clm.continuous.norm continuous_norm
    have hsub : Set.range embed ⊆ {x : FockSpace | ‖W_clm x‖ = ‖x‖} := by
      rintro _ ⟨ψ, rfl⟩
      change ‖W_clm (embed ψ)‖ = ‖embed ψ‖
      rw [hW_eq ψ, hw_norm ψ, embed_norm ψ]
    have huniv : Set.univ ⊆ {x : FockSpace | ‖W_clm x‖ = ‖x‖} := by
      rw [← embed_dense.closure_eq]
      exact closure_minimal hsub hclosed
    intro x
    exact huniv (Set.mem_univ x)
  let W : FockSpace →ₗᵢ[ℂ] PhysSpace :=
    { toLinearMap := W_clm.toLinearMap
      norm_map' := hW_norm }
  have hW_tendsto : ∀ ψ : DenseSub, Filter.Tendsto (fun t : ℝ => cook t ψ) l (nhds (W (embed ψ))) := by
    intro ψ
    change Filter.Tendsto (fun t : ℝ => cook t ψ) l (nhds (W_clm (embed ψ)))
    rw [hW_eq ψ]
    exact hw_tendsto ψ
  have hW_vac : ∀ x ∈ VacOneSpace, W x = natFull x := by
    have hclosed : IsClosed {x : FockSpace | W x = natFull x} :=
      isClosed_eq W.continuous natFull.continuous
    have hsub : embed '' {ψ : DenseSub | IsVacOrOneDense ψ} ⊆ {x : FockSpace | W x = natFull x} := by
      rintro _ ⟨ψ, hψ, rfl⟩
      change W (embed ψ) = natFull (embed ψ)
      have h1 := hW_tendsto ψ
      have h2 : Filter.Tendsto (fun t : ℝ => cook t ψ) l (nhds (natFull (embed ψ))) := by
        simpa only [cook_nat_vac_one _ ψ hψ] using tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    intro x hx
    exact closure_minimal hsub hclosed (vacOne_in_closure hx)
  have hW_intertwine : ∀ g : Poincare, ∀ x : FockSpace,
      U_phys_act g (W x) = W (U_fock_act g x) := by
    intro g
    have hclosed : IsClosed {x : FockSpace | U_phys_act g (W x) = W (U_fock_act g x)} :=
      isClosed_eq ((U_phys_act g).continuous.comp W.continuous)
        (W.continuous.comp (U_fock_act g).continuous)
    have hsub : Set.range embed ⊆
        {x : FockSpace | U_phys_act g (W x) = W (U_fock_act g x)} := by
      rintro _ ⟨ψ, rfl⟩
      change U_phys_act g (W (embed ψ)) = W (U_fock_act g (embed ψ))
      have h1 : Filter.Tendsto (fun t : ℝ => U_phys_act g (cook t ψ)) l
          (nhds (U_phys_act g (W (embed ψ)))) :=
        ((U_phys_act g).continuous.tendsto _).comp (hW_tendsto ψ)
      have h2 : Filter.Tendsto (fun t : ℝ => cook t (U_dense g ψ)) l
          (nhds (W (U_fock_act g (embed ψ)))) := by
        rw [← embed_U g ψ]
        exact hW_tendsto (U_dense g ψ)
      have hdiff1 := h1.sub h2
      have hdiff0 := h_intertwine g ψ
      exact sub_eq_zero.mp (tendsto_nhds_unique hdiff1 hdiff0)
    have huniv : Set.univ ⊆ {x : FockSpace | U_phys_act g (W x) = W (U_fock_act g x)} := by
      rw [← embed_dense.closure_eq]
      exact closure_minimal hsub hclosed
    intro x
    exact huniv (Set.mem_univ x)
  exact ⟨W, hW_tendsto, hW_vac, hW_intertwine⟩

private lemma continuous_twoParticleInvMass (m : ℝ) : Continuous (twoParticleInvMass m) := by
  unfold twoParticleInvMass MinkowskiVec.onShell MinkowskiVec.add MinkowskiVec.normSq
    MinkowskiVec.dot
  fun_prop

/-- Proposition 5.3 (public Proposition 5.4): There are incoming (`t → -∞`) and outgoing
(`t → +∞`) connected Poincaré-intertwining linear isometries from the symmetric Fock space over
`K₁ = 1_{[m, 2m)}(M) H` into `H`, matching the natural maps on the full vacuum and one-particle
sector; in particular the two-particle continuum is continuous and has exact invariant mass
support `[2m, ∞)`. -/
theorem haag_ruelle_scattering_proof
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : HaagRuelleSystem DenseSub FockSpace PhysSpace) :
    (∃ W_in W_out : FockSpace →ₗᵢ[ℂ] PhysSpace,
      (∀ ψ : DenseSub,
        Filter.Tendsto (fun t : ℝ => S.cook t ψ) Filter.atBot (nhds (W_in (S.embed ψ))) ∧
        Filter.Tendsto (fun t : ℝ => S.cook t ψ) Filter.atTop (nhds (W_out (S.embed ψ)))) ∧
      (∀ x ∈ S.VacOneSpace, W_in x = S.natFull x ∧ W_out x = S.natFull x) ∧
      (∀ g : S.Poincare, ∀ x : FockSpace,
        S.U_phys_act g (W_in x) = W_in (S.U_fock_act g x) ∧
        S.U_phys_act g (W_out x) = W_out (S.U_fock_act g x))) ∧
    measureSupport S.twoParticleMassMeasure = Set.Ici (2 * S.m) ∧
    (∀ M : ℝ, S.twoParticleMassMeasure {M} = 0) := by
  obtain ⟨W_in, hWin_t, hWin_v, hWin_i⟩ := cook_limit_isometry S.embed S.embed_dense S.embed_norm
    S.VacOneSpace S.natFull S.Poincare S.U_dense S.U_fock_act S.U_phys_act S.embed_U S.cook
    S.IsVacOrOneDense S.cook_nat_vac_one S.vacOne_in_closure Filter.atBot
    S.cook_cauchy_neg S.cook_norm_neg S.cook_intertwine_neg
  obtain ⟨W_out, hWout_t, hWout_v, hWout_i⟩ := cook_limit_isometry S.embed S.embed_dense S.embed_norm
    S.VacOneSpace S.natFull S.Poincare S.U_dense S.U_fock_act S.U_phys_act S.embed_U S.cook
    S.IsVacOrOneDense S.cook_nat_vac_one S.vacOne_in_closure Filter.atTop
    S.cook_cauchy_pos S.cook_norm_pos S.cook_intertwine_pos
  have hcont : Continuous (twoParticleInvMass S.m) := continuous_twoParticleInvMass S.m
  have hmeas : Measurable (twoParticleInvMass S.m) := hcont.measurable
  have hkin := two_particle_mass_support S.m S.hm
  have hsupp : measureSupport S.twoParticleMassMeasure = Set.Ici (2 * S.m) := by
    ext M
    simp only [measureSupport, Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · intro hM
      by_contra hlt
      push Not at hlt
      have hpos := hM (Set.Iio (2 * S.m)) isOpen_Iio hlt
      have hpre : (twoParticleInvMass S.m) ⁻¹' Set.Iio (2 * S.m) = ∅ := by
        ext q
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
        have hon1 : (MinkowskiVec.onShell S.m q.1.1 q.1.2).OnMassShell S.m := by
          refine ⟨Real.sqrt_pos.mpr (by nlinarith [S.hm]), ?_⟩
          unfold MinkowskiVec.onShell MinkowskiVec.normSq MinkowskiVec.dot
          have hsq := Real.sq_sqrt (show 0 ≤ S.m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2 by positivity)
          nlinarith
        have hon2 : (MinkowskiVec.onShell S.m q.2.1 q.2.2).OnMassShell S.m := by
          refine ⟨Real.sqrt_pos.mpr (by nlinarith [S.hm]), ?_⟩
          unfold MinkowskiVec.onShell MinkowskiVec.normSq MinkowskiVec.dot
          have hsq := Real.sq_sqrt (show 0 ≤ S.m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 by positivity)
          nlinarith
        exact hkin.1 _ _ hon1 hon2
      have hzero : S.twoParticleMassMeasure (Set.Iio (2 * S.m)) = 0 := by
        unfold HaagRuelleSystem.twoParticleMassMeasure
        rw [MeasureTheory.Measure.map_apply hmeas isOpen_Iio.measurableSet, hpre,
          MeasureTheory.measure_empty]
      rw [hzero] at hpos
      exact lt_irrefl _ hpos
    · intro hM U hU hMU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU M hMU
      set M' : ℝ := M + ε / 2 with hM'_def
      have hM'_in : M' ∈ U := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq]
        have : M' - M = ε / 2 := by rw [hM'_def]; ring
        rw [this, abs_of_pos (by linarith)]
        linarith
      have hM'_gt : 2 * S.m < M' := by linarith
      obtain ⟨p1, p2, hp_eq, hp_ne⟩ := hkin.2 M' (le_of_lt hM'_gt)
      have hV_open : IsOpen ((twoParticleInvMass S.m) ⁻¹' U) := hU.preimage hcont
      have hV_ex : ∃ q ∈ (twoParticleInvMass S.m) ⁻¹' U, q.1 ≠ q.2 :=
        ⟨(p1, p2), by simpa [Set.mem_preimage, hp_eq] using hM'_in, hp_ne hM'_gt⟩
      unfold HaagRuelleSystem.twoParticleMassMeasure
      rw [MeasureTheory.Measure.map_apply hmeas hU.measurableSet]
      exact S.twoParticleMom_pos_open _ hV_open hV_ex
  have hno_atoms : ∀ M : ℝ, S.twoParticleMassMeasure {M} = 0 := fun M =>
    S.twoParticleMass_ac (Real.volume_singleton (a := M))
  exact ⟨⟨W_in, W_out, fun ψ => ⟨hWin_t ψ, hWout_t ψ⟩, fun x hx => ⟨hWin_v x hx, hWout_v x hx⟩,
      fun g x => ⟨hWin_i g x, hWout_i g x⟩⟩, hsupp, hno_atoms⟩

/-! ### Section 1: Main Theorem (Theorem 1.1, parts (a)–(e)) -/

/-- Theorem 1.1(a): In both massive scaling regimes of Section 2, the limiting field `X`
reconstructs a non-Gaussian local scalar Wightman theory `W` on `bulk.ReflSpace` with unique vacuum
and positive finite mass gap `m`. -/
theorem main_wightman_theory_proof
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem DenseSub FockSpace PhysSpace) :
    (∃ (X : S.bulk.LimitLaw) (W : ReconstructedWightmanData S.bulk.Test S.bulk.ReflSpace),
      (∀ f : S.bulk.Test,
        Filter.Tendsto (fun R => S.bulk.charFn_R R f) Filter.atTop (nhds (S.bulk.lawCharFn X f))) ∧
      S.IsOSReconstructionOf W X ∧ ¬ S.IsGaussianWightman W) ∧
    (∀ v : S.bulk.ReflSpace,
      (∀ t : ℝ, 0 ≤ t → S.bulk.pair t v v = S.bulk.pair 0 v v) →
      S.bulk.pair 0 (S.bulk.centeredPart v) (S.bulk.centeredPart v) = 0) ∧
    0 < S.bulk.spectralLowerEdge S.bulk.centered ∧
    (∃ Λ : ℝ, 0 < Λ ∧ S.bulk.spectralLowerEdge S.bulk.centered ≤ Λ) := by
  obtain ⟨⟨X, hX_char, hX_mom, _, ⟨f0, hf0_ne⟩⟩, h_posTime, _, _, _, _, h_unique_vac,
      hgap_pos, hgap_fin, _⟩ := bulk_scaling_limit_proof S.bulk
  have hX_char' : ∀ f : S.bulk.Test,
      Filter.Tendsto (fun R => S.bulk.charFn_R R f) Filter.atTop (nhds (S.bulk.lawCharFn X f)) :=
    fun f => (hX_char f).1
  obtain ⟨C1, hC1_pos, hC1_bound⟩ := linear_growth_factorial_bound S.C_holder S.C_holder_pos
  have h_lin_growth : ∃ C1 : ℝ, 0 < C1 ∧ ∀ (j : ℕ) (fs : Fin j → S.bulk.Test),
      |S.bulk.lawMom X j fs| ≤
        C1 ^ j * Real.sqrt (Nat.factorial j : ℝ) * ∏ i : Fin j, S.schwartzSemi (fs i) := by
    refine ⟨C1, hC1_pos, fun j fs => ?_⟩
    have hprod_nonneg : 0 ≤ ∏ i : Fin j, S.schwartzSemi (fs i) :=
      Finset.prod_nonneg (fun i _ => S.schwartzSemi_nonneg (fs i))
    calc
      |S.bulk.lawMom X j fs|
          ≤ (S.C_holder * Real.sqrt ((j : ℝ) + 1)) ^ j * ∏ i : Fin j, S.schwartzSemi (fs i) :=
            S.schwinger_holder_bound X hX_char' j fs
      _ ≤ (C1 ^ j * Real.sqrt (Nat.factorial j : ℝ)) * ∏ i : Fin j, S.schwartzSemi (fs i) :=
            mul_le_mul_of_nonneg_right (hC1_bound j) hprod_nonneg
  have h_eucl : ∀ (g : S.bulk.Eucl) (j : ℕ) (fs : Fin j → S.bulk.Test),
      S.bulk.lawMom X j (fun i => S.bulk.act g (fs i)) = S.bulk.lawMom X j fs :=
    fun g j fs => (hX_mom j fs).2 g
  have h_cluster : ∀ v : S.bulk.ReflSpace, S.bulk.centered v →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
        S.bulk.pair t v v ≤ C * Real.exp (-S.bulk.decayRate * t) := by
    have hmem : S.bulk.decayRate ∈ S.bulk.decayRateSet S.bulk.centered := by
      rw [bulk_decayRateSet_eq_linear S.bulk]
      intro w hw
      exact S.bulk.linear_exp_decay w hw.1 hw.2
    exact hmem
  obtain ⟨W, hW_rec⟩ := S.os_reconstruction X hX_char' h_lin_growth
    (S.schwinger_perm_symm X hX_char') h_eucl h_posTime h_cluster
  have hW_nongauss : ¬ S.IsGaussianWightman W := fun hG =>
    hf0_ne (S.gaussian_transfer X W hW_rec hG f0)
  exact ⟨⟨X, W, hX_char', hW_rec, hW_nongauss⟩, h_unique_vac, hgap_pos, hgap_fin⟩

/-- Hypothesis-parametrized proof of Theorem 1.1(b). -/
theorem main_isolated_mass_shells_of
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem DenseSub FockSpace PhysSpace)
    (h_torus : ∀ y : ℝ, 0 < y → y < 2 * S.shells.torus.traceSys.m →
      ∃ C_y : ℝ, ∃ R_y w_y : ℕ, 0 < C_y ∧
        ∀ R j : ℕ, R_y ≤ R → w_y ≤ 2 ^ j →
          ((S.shells.torus.traceSys.spec R (2 ^ j) (2 ^ j)).eigCount y : ℝ) ≤
            C_y * ((2 ^ j : ℕ) : ℝ) ^ 2)
    (b : ℝ) (hb : b < 2 * S.shells.torus.traceSys.m) :
    FiniteShellsUpTo S.shells.massSpec S.shells.multiplicity S.shells.torus.traceSys.m b ∧
    (∀ lam ∈ S.shells.massSpec ∩ Set.Icc S.shells.torus.traceSys.m b,
      IsolatedInMassSpec S.shells.massSpec lam ∧ S.shells.multiplicity lam < ⊤) := by
  have h := all_shells_below_threshold_of S.shells h_torus b hb
  exact ⟨h.1, h.2.1⟩

/-- Hypothesis-parametrized proof of Theorem 1.1(c). -/
theorem main_spin_covariance_asymptotic_of
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem DenseSub FockSpace PhysSpace)
    (h_torus : ∀ y : ℝ, 0 < y → y < 2 * S.shells.torus.traceSys.m →
      ∃ C_y : ℝ, ∃ R_y w_y : ℕ, 0 < C_y ∧
        ∀ R j : ℕ, R_y ≤ R → w_y ≤ 2 ^ j →
          ((S.shells.torus.traceSys.spec R (2 ^ j) (2 ^ j)).eigCount y : ℝ) ≤
            C_y * ((2 ^ j : ℕ) : ℝ) ^ 2) :
    0 < (S.spinMeasure {S.shells.torus.traceSys.m}).toReal ∧
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
      ∀ r : ℝ, 1 ≤ r →
        |S.spinCov r - (S.spinMeasure {S.shells.torus.traceSys.m}).toReal *
          yukawaKernel r S.shells.torus.traceSys.m| ≤
          C * (Real.exp (-(S.shells.torus.traceSys.m + ε) * r) / r) := by
  set m := S.shells.torus.traceSys.m
  have hm : 0 < m := S.shells.torus.traceSys.hm
  have hshells := all_shells_below_threshold_of S.shells h_torus m (by linarith)
  obtain ⟨_, δ, hδ, hδ_sep⟩ := hshells.2.2.1
  set ε : ℝ := δ / 3 with hε_def
  have hε : 0 < ε := by linarith
  have hdisj_gap : Disjoint (Set.Ioo m (m + 2 * ε)) S.shells.massSpec := by
    rw [Set.disjoint_left]
    intro lam hlam hspec
    have hne : lam ≠ m := ne_of_gt hlam.1
    have h1 := hδ_sep lam hspec hne
    rw [abs_of_pos (by linarith [hlam.1])] at h1
    linarith [hlam.2]
  have hgap_zero : S.spinMeasure (Set.Ioo m (m + 2 * ε)) = 0 :=
    S.spinMeasure_supported (Set.Ioo m (m + 2 * ε)) measurableSet_Ioo hdisj_gap
  have hZ_pos : 0 < (S.spinMeasure {m}).toReal := by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := S.spinMeasure {m})) with hZ0 | hZpos
    · exfalso
      have hmem_lin : m + ε ∈ S.bulk.decayRateSet (fun v => S.bulk.centered v ∧ S.bulk.isLinear v) :=
        S.no_atom_implies_faster_decay ε hε hZ0.symm hgap_zero
      have hmem_cen : m + ε ∈ S.bulk.decayRateSet S.bulk.centered := by
        rw [bulk_decayRateSet_eq_linear S.bulk]; exact hmem_lin
      obtain ⟨Λ, _, hΛ⟩ := bulk_decayRateSet_bddAbove S.bulk
      have hle : m + ε ≤ S.bulk.spectralLowerEdge S.bulk.centered :=
        le_csSup ⟨Λ, hΛ⟩ hmem_cen
      linarith [S.h_gap_shells]
    · exact hZpos
  have hyuk_nonneg : ∀ r : ℝ, 0 < r → ∀ lam : ℝ, 0 ≤ yukawaKernel r lam := by
    intro r hr lam
    unfold yukawaKernel
    positivity
  have hyuk_cont : ∀ r : ℝ, Continuous (yukawaKernel r) := by
    intro r
    unfold yukawaKernel
    fun_prop
  set I1 : ℝ := ∫ lam in Set.Ici (m + 2 * ε), yukawaKernel 1 lam ∂S.spinMeasure with hI1_def
  have hI1_nonneg : 0 ≤ I1 :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ici (fun lam _ => hyuk_nonneg 1 zero_lt_one lam)
  set C : ℝ := Real.exp (m + 2 * ε) * I1 with hC_def
  have hC_nonneg : 0 ≤ C := mul_nonneg (le_of_lt (Real.exp_pos _)) hI1_nonneg
  refine ⟨hZ_pos, ε, C, hε, hC_nonneg, ?_⟩
  intro r hr
  have hr_pos : 0 < r := by linarith
  have hint_r : MeasureTheory.IntegrableOn (yukawaKernel r) (Set.Ici m) S.spinMeasure := by
    refine S.spinMeasure_integrable_one.mono' (hyuk_cont r).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with lam hlam
    have hlam_nonneg : 0 ≤ lam := le_trans (le_of_lt hm) hlam
    rw [Real.norm_of_nonneg (hyuk_nonneg r hr_pos lam)]
    unfold yukawaKernel
    have hexp_le : Real.exp (-lam * r) ≤ Real.exp (-lam * 1) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h4pi : 0 < 4 * Real.pi := by positivity
    have hden_le : 4 * Real.pi * 1 ≤ 4 * Real.pi * r := by nlinarith
    exact div_le_div₀ (le_of_lt (Real.exp_pos _)) hexp_le (by positivity) hden_le
  have hIci_split : Set.Ici m = {m} ∪ Set.Ioi m := by
    ext x
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
    constructor
    · intro hx
      rcases eq_or_lt_of_le hx with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr hlt
    · rintro (rfl | hlt)
      · exact le_rfl
      · exact le_of_lt hlt
  have hIoi_split : Set.Ioi m = Set.Ioo m (m + 2 * ε) ∪ Set.Ici (m + 2 * ε) := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    constructor
    · intro hx
      by_cases hlt : x < m + 2 * ε
      · exact Or.inl ⟨hx, hlt⟩
      · push Not at hlt; exact Or.inr hlt
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · linarith
  have hsplit1 : kallenLehmannCov S.spinMeasure m r =
      (S.spinMeasure {m}).toReal * yukawaKernel r m +
      ∫ lam in Set.Ioi m, yukawaKernel r lam ∂S.spinMeasure := by
    unfold kallenLehmannCov
    rw [hIci_split, MeasureTheory.setIntegral_union]
    · rw [MeasureTheory.Measure.restrict_singleton, MeasureTheory.integral_smul_measure,
          MeasureTheory.integral_dirac, smul_eq_mul]
    · simp
    · exact measurableSet_Ioi
    · exact hint_r.mono_set (by rw [hIci_split]; exact Set.subset_union_left)
    · exact hint_r.mono_set (by rw [hIci_split]; exact Set.subset_union_right)
  have hint_Ioi : MeasureTheory.IntegrableOn (yukawaKernel r) (Set.Ioi m) S.spinMeasure :=
    hint_r.mono_set Set.Ioi_subset_Ici_self
  have hsplit2 : (∫ lam in Set.Ioi m, yukawaKernel r lam ∂S.spinMeasure) =
      ∫ lam in Set.Ici (m + 2 * ε), yukawaKernel r lam ∂S.spinMeasure := by
    rw [hIoi_split, MeasureTheory.setIntegral_union]
    · rw [MeasureTheory.setIntegral_measure_zero _ hgap_zero, zero_add]
    · rw [Set.disjoint_left]; intro x hx1 hx2
      have h1 : x < m + 2 * ε := hx1.2
      have h2 : m + 2 * ε ≤ x := hx2
      linarith
    · exact measurableSet_Ici
    · exact hint_Ioi.mono_set (by rw [hIoi_split]; exact Set.subset_union_left)
    · exact hint_Ioi.mono_set (by rw [hIoi_split]; exact Set.subset_union_right)
  have hdiff_eq : S.spinCov r - (S.spinMeasure {m}).toReal * yukawaKernel r m =
      ∫ lam in Set.Ici (m + 2 * ε), yukawaKernel r lam ∂S.spinMeasure := by
    rw [S.spinCov_eq_kl r hr_pos, hsplit1, hsplit2]
    ring
  rw [hdiff_eq]
  have htail_nonneg : 0 ≤ ∫ lam in Set.Ici (m + 2 * ε), yukawaKernel r lam ∂S.spinMeasure :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ici (fun lam _ => hyuk_nonneg r hr_pos lam)
  rw [abs_of_nonneg htail_nonneg]
  set factor : ℝ := Real.exp (m + 2 * ε) * (Real.exp (-(m + ε) * r) / r) with hfac_def
  have hpointwise : ∀ lam ∈ Set.Ici (m + 2 * ε),
      yukawaKernel r lam ≤ factor * yukawaKernel 1 lam := by
    intro lam hlam
    have hlam_ge : m + 2 * ε ≤ lam := hlam
    unfold yukawaKernel
    have h4pi_ne : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hrewrite : Real.exp (-lam * r) / (4 * Real.pi * r) =
        (Real.exp (-lam * (r - 1)) / r) * (Real.exp (-lam * 1) / (4 * Real.pi * 1)) := by
      have hexp : Real.exp (-lam * r) = Real.exp (-lam * (r - 1)) * Real.exp (-lam * 1) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      field_simp [h4pi_ne, hr_ne]
    rw [hrewrite]
    have hcoeff_le : Real.exp (-lam * (r - 1)) / r ≤ factor := by
      rw [hfac_def]
      have h1 : Real.exp (-lam * (r - 1)) ≤ Real.exp (-(m + 2 * ε) * (r - 1)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2 : Real.exp (-(m + 2 * ε) * (r - 1)) ≤
          Real.exp (m + 2 * ε) * Real.exp (-(m + ε) * r) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      have h3 : Real.exp (-lam * (r - 1)) ≤ Real.exp (m + 2 * ε) * Real.exp (-(m + ε) * r) :=
        le_trans h1 h2
      have hdiv := div_le_div_of_nonneg_right h3 (le_of_lt hr_pos)
      linarith [mul_div_assoc (Real.exp (m + 2 * ε)) (Real.exp (-(m + ε) * r)) r]
    exact mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
  have hint_tail_r :
      MeasureTheory.IntegrableOn (yukawaKernel r) (Set.Ici (m + 2 * ε)) S.spinMeasure :=
    hint_r.mono_set (Set.Ici_subset_Ici.mpr (by linarith))
  have hint_tail_1 :
      MeasureTheory.IntegrableOn (yukawaKernel 1) (Set.Ici (m + 2 * ε)) S.spinMeasure :=
    S.spinMeasure_integrable_one.mono_set (Set.Ici_subset_Ici.mpr (by linarith))
  have hmono_int := MeasureTheory.setIntegral_mono_on hint_tail_r (hint_tail_1.const_mul factor)
    measurableSet_Ici hpointwise
  rw [MeasureTheory.integral_const_mul] at hmono_int
  calc
    (∫ lam in Set.Ici (m + 2 * ε), yukawaKernel r lam ∂S.spinMeasure)
        ≤ factor * I1 := hmono_int
    _ = C * (Real.exp (-(m + ε) * r) / r) := by rw [hfac_def, hC_def]; ring

/-- Theorem 1.1(d): Existence of incoming and outgoing connected Poincaré-intertwining linear
isometries agreeing with the natural map on the full vacuum and one-particle sector. -/
theorem main_scattering_isometries_proof
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem DenseSub FockSpace PhysSpace) :
    ∃ W_in W_out : FockSpace →ₗᵢ[ℂ] PhysSpace,
      (∀ ψ : DenseSub,
        Filter.Tendsto (fun t : ℝ => S.scattering.cook t ψ) Filter.atBot (nhds (W_in (S.scattering.embed ψ))) ∧
        Filter.Tendsto (fun t : ℝ => S.scattering.cook t ψ) Filter.atTop (nhds (W_out (S.scattering.embed ψ)))) ∧
      (∀ x ∈ S.scattering.VacOneSpace,
        W_in x = S.scattering.natFull x ∧ W_out x = S.scattering.natFull x) ∧
      (∀ g : S.scattering.Poincare, ∀ x : FockSpace,
        S.scattering.U_phys_act g (W_in x) = W_in (S.scattering.U_fock_act g x) ∧
        S.scattering.U_phys_act g (W_out x) = W_out (S.scattering.U_fock_act g x)) :=
  (haag_ruelle_scattering_proof S.scattering).1

/-- Theorem 1.1(e): The two-particle continuum generated by pairs of lightest particles of mass
`m` is continuous (atomless) and has exact invariant mass spectral support `[2m, ∞)`. -/
theorem main_two_particle_continuum_proof
    {DenseSub FockSpace PhysSpace : Type}
    [NormedAddCommGroup DenseSub] [NormedSpace ℂ DenseSub]
    [NormedAddCommGroup FockSpace] [NormedSpace ℂ FockSpace] [CompleteSpace FockSpace]
    [NormedAddCommGroup PhysSpace] [NormedSpace ℂ PhysSpace] [CompleteSpace PhysSpace]
    (S : MainTheoremSystem DenseSub FockSpace PhysSpace) :
    measureSupport S.scattering.twoParticleMassMeasure = Set.Ici (2 * S.shells.torus.traceSys.m) ∧
    (∀ M : ℝ, S.scattering.twoParticleMassMeasure {M} = 0) := by
  have h := (haag_ruelle_scattering_proof S.scattering).2
  have hm_eq : S.scattering.m = S.shells.torus.traceSys.m := by
    rw [S.h_gap_scat, S.h_gap_shells]
  rwa [hm_eq] at h

end IsingStableParticles.Proofs
