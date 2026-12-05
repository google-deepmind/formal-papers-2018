module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Communication Complexity
   with Small Advantage", lipics-ccc-2018-9, DOI: https://doi.org/10.4230/LIPIcs.CCC.2018.9.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2018_9.Defs

import Papers.lipics_ccc_2018_9.InfoCostBasics
import Papers.lipics_ccc_2018_9.TranscriptInequalities
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tribes Upper and Lower Bounds (§1.1, §2.1–2.2)

This module proves the communication complexity upper bound for $\mathrm{TRIBES}_{\ell, m}$ and
the conditioning / 2-gadget information lower bound (Lemma 4 and Step 1) of Thomas Watson's
*Communication Complexity with Small Advantage* (LIPIcs CCC 2018):

- `theorem_1_upper`: $\mathrm{R}_{1/2+\varepsilon}(\mathrm{TRIBES}_{\ell, m}) \le
  10 \varepsilon \ell m$ whenever $0 \le \varepsilon \le 1/2$ and $\varepsilon \ell \ge 1$.
- `window1`, `window0`, `twoGadgetInfo`, `windowMutualInfo`: 1-windows and 0-windows of
  $\mathrm{3EQ}$ and the conditional mutual information $\mathbb{I}(\tau; (X_k, Y_k) \mid
  k, w_1, w_0)$ on the 2-gadget distribution.
- `lemma_4_quantitative` and `lemma_4`: the 2-gadget lower bound showing no private-coin
  protocol with `twoGadgetInfo P < ε / 128` can be `(1 / 2 + ε)`-correct for
  $\mathrm{OR}_2 \circ \mathrm{3EQ}^2$.
- `tribesThreeEq_lower`: Step 1 direct-sum and embedding lower bound
  $\mathrm{R}_{1/2+\varepsilon}(\mathrm{TRIBES}'_{\ell, m}) \ge \frac{1}{128} \varepsilon \ell
  (m - 1)$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open CommunicationComplexity InformationTheory

namespace Papers.lipics_ccc_2018_9

/-! ### Theorem 1 Upper Bound (§1.1) -/

private def firstS {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ)) (s : ℕ) (hs : s ≤ ℓ) : List (Fin ℓ) :=
  (List.finRange s).map fun r ↦ σ ⟨r.1, lt_of_lt_of_le r.2 hs⟩

private lemma mem_firstS_iff {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ)) {s : ℕ} (hs : s ≤ ℓ)
    (i : Fin ℓ) : i ∈ firstS σ s hs ↔ (σ.symm i).1 < s := by
  simp only [firstS, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨r, hr⟩
    have h1 : (⟨r.1, lt_of_lt_of_le r.2 hs⟩ : Fin ℓ) = σ.symm i := by
      rw [← hr, Equiv.symm_apply_apply]
    have h2 : r.1 = (σ.symm i).1 := congrArg Fin.val h1
    rw [← h2]
    exact r.2
  · intro hlt
    exact ⟨⟨(σ.symm i).1, hlt⟩, by simp⟩

private lemma card_perm_apply_eq_tribes {ℓ : ℕ} (i r₁ r₂ : Fin ℓ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin ℓ) ↦ σ i = r₁).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin ℓ) ↦ σ i = r₂).card := by
  refine Finset.card_bij (fun σ _ ↦ Equiv.swap r₁ r₂ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    simp [Equiv.Perm.mul_apply, hσ]
  · intro _ _ _ _ h
    exact mul_left_cancel h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨Equiv.swap r₁ r₂ * σ, ?_, by simp [← mul_assoc]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hσ,
      Equiv.swap_apply_right]

private lemma card_perm_mem_firstS {ℓ : ℕ} (hℓ : 0 < ℓ) {s : ℕ} (hs : s ≤ ℓ) (i : Fin ℓ) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin ℓ) ↦ i ∈ firstS σ s hs).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin ℓ)) : ℝ) = (s : ℝ) / (ℓ : ℝ) := by
  let r₀ : Fin ℓ := ⟨0, hℓ⟩
  let c : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin ℓ) ↦ σ i = r₀).card
  have hfiber : ∀ r : Fin ℓ,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin ℓ) ↦ σ i = r).card = c :=
    fun r ↦ card_perm_apply_eq_tribes i r r₀
  have htot : Fintype.card (Equiv.Perm (Fin ℓ)) = ℓ * c := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin ℓ))))
      (t := (Finset.univ : Finset (Fin ℓ))) (f := fun σ ↦ σ i) (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ] at hpart
    rw [hpart]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hinv : (Finset.univ.filter fun σ : Equiv.Perm (Fin ℓ) ↦ i ∈ firstS σ s hs).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin ℓ) ↦ (σ i).1 < s).card := by
    refine Finset.card_bij (fun σ _ ↦ σ.symm) ?_ ?_ ?_
    · intro σ hσ
      simpa [mem_firstS_iff] using hσ
    · intro _ _ _ _ h
      exact Equiv.symm_bijective.injective h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact ⟨σ.symm, by simpa [mem_firstS_iff] using hσ, by simp⟩
  have hlt : (Finset.univ.filter fun σ : Equiv.Perm (Fin ℓ) ↦ (σ i).1 < s).card = s * c := by
    let T : Finset (Fin ℓ) := Finset.univ.filter fun r : Fin ℓ ↦ r.1 < s
    have hTcard : T.card = s := by
      rw [← Fintype.card_fin s, ← Finset.card_univ]
      refine Finset.card_bij (fun (r : Fin ℓ) hr ↦ (⟨r.1,
          (Finset.mem_filter.mp hr).2⟩ : Fin s)) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun r _ ↦ ⟨⟨r.1, lt_of_lt_of_le r.2 hs⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun σ : Equiv.Perm (Fin ℓ) ↦ (σ i).1 < s)
      (t := T) (f := fun σ ↦ σ i) fun σ hσ ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hσ
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.2⟩)
    have hsum : ∑ r ∈ T, ((Finset.univ.filter fun σ : Equiv.Perm (Fin ℓ) ↦ (σ i).1 < s).filter
        fun σ ↦ σ i = r).card = ∑ _ ∈ T, c := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [← hfiber r]
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hr ⊢
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa [h] using hr, h⟩⟩
    rw [hpart, hsum, Finset.sum_const, smul_eq_mul, hTcard]
  have hc_pos : 0 < c := by
    have hcard_pos : 0 < Fintype.card (Equiv.Perm (Fin ℓ)) := Fintype.card_pos
    rw [htot] at hcard_pos
    exact Nat.pos_of_mul_pos_left hcard_pos
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  rw [hinv, hlt, htot]
  push_cast
  field_simp [hℓ_ne, hc_ne]

/-- Theorem 1 upper bound (§1.1): $\mathrm{R}_{1/2 + \varepsilon}(\mathrm{TRIBES}_{\ell, m}) \le
10 \varepsilon \ell m$ whenever $0 \le \varepsilon \le 1/2$ and $\varepsilon \ell \ge 1$. -/
theorem theorem_1_upper (ℓ m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hℓε : 1 ≤ ε * (ℓ : ℝ)) :
    (randCC (1 / 2 + ε) (tribes ℓ m) : ℝ) ≤ 10 * ε * (ℓ : ℝ) * (m : ℝ) := by
  have hε_pos : 0 < ε := by
    by_contra hle
    push Not at hle
    have hzero : ε = 0 := le_antisymm hle hε0
    rw [hzero, zero_mul] at hℓε
    linarith
  have hℓ_pos_r : (0 : ℝ) < ℓ := by
    by_contra hle
    push Not at hle
    have : ε * (ℓ : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε0 hle
    linarith
  have hℓ_pos : 0 < ℓ := by exact_mod_cast hℓ_pos_r
  let s : ℕ := min ℓ ⌈4 * ε * (ℓ : ℝ)⌉₊
  have hs_le_ℓ : s ≤ ℓ := min_le_left _ _
  have hs_upper : (s : ℝ) ≤ 5 * ε * (ℓ : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * ε * (ℓ : ℝ))
    have hs1 : (s : ℝ) ≤ (⌈4 * ε * (ℓ : ℝ)⌉₊ : ℝ) := by
      exact_mod_cast min_le_right ℓ ⌈4 * ε * (ℓ : ℝ)⌉₊
    linarith [hs1, hceil, hℓε]
  have hs_lower : min (1 : ℝ) (4 * ε) ≤ (s : ℝ) / (ℓ : ℝ) := by
    by_cases hℓc : ℓ ≤ ⌈4 * ε * (ℓ : ℝ)⌉₊
    · have hs_eq : s = ℓ := min_eq_left hℓc
      rw [hs_eq, div_self hℓ_pos_r.ne']
      exact min_le_left _ _
    · push Not at hℓc
      have hs_eq : s = ⌈4 * ε * (ℓ : ℝ)⌉₊ := min_eq_right hℓc.le
      have hceil_le : 4 * ε * (ℓ : ℝ) ≤ (s : ℝ) := by
        rw [hs_eq]
        exact Nat.le_ceil _
      exact (min_le_right _ _).trans ((le_div_iff₀ hℓ_pos_r).mpr hceil_le)
  let N : ℕ := Fintype.card (Equiv.Perm (Fin ℓ))
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let e : Fin N ≃ Equiv.Perm (Fin ℓ) := (Fintype.equivFin (Equiv.Perm (Fin ℓ))).symm
  let p0 : ℝ := 1 / 2 - ε
  let p1 : ℝ := (1 / 2 + ε) / (N : ℝ)
  have hp0_nonneg : 0 ≤ p0 := by dsimp [p0]; linarith
  have hp1_nonneg : 0 ≤ p1 := by dsimp [p1]; positivity
  let distFun : Fin (N + 1) → ℝ≥0∞ :=
    Fin.cases (ENNReal.ofReal p0) (fun _ ↦ ENNReal.ofReal p1)
  have hdist_sum : ∑ r : Fin (N + 1), distFun r = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [distFun, Fin.cases_zero, Fin.cases_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add hp0_nonneg (by positivity)]
    have hsum1 : p0 + (N : ℝ) * p1 = 1 := by
      simp only [p0, p1]
      field_simp [hN_ne]
      ring
    simp [nsmul_eq_mul, hsum1]
  let eSM : Fin s × Fin m ≃ Fin (s * m) := finProdFinEquiv
  let treePerm (σ : Equiv.Perm (Fin ℓ)) :
      CommTree ((Fin ℓ → Fin m → Bool) × Fin 1) ((Fin ℓ → Fin m → Bool) × Fin 1) Bool :=
    CommTree.ofAliceBits (s * m)
      (fun x k ↦ x.1 (σ ⟨(eSM.symm k).1.1, lt_of_lt_of_le (eSM.symm k).1.2 hs_le_ℓ⟩)
        (eSM.symm k).2)
      fun a ↦ CommTree.ofBobBits (s * m)
        (fun y k ↦ y.1 (σ ⟨(eSM.symm k).1.1, lt_of_lt_of_le (eSM.symm k).1.2 hs_le_ℓ⟩)
          (eSM.symm k).2)
        fun b ↦ CommTree.leaf
          (decide (∀ r : Fin s, ∃ j : Fin m, a (eSM (r, j)) = true ∧ b (eSM (r, j)) = true))
  have htreePerm_reach : ∀ (σ : Equiv.Perm (Fin ℓ)) (x y : Fin ℓ → Fin m → Bool)
      (rA rB : Fin 1),
      (treePerm σ).reachLabel (x, rA) (y, rB) =
        decide (∀ r : Fin s, ∃ j : Fin m,
          x (σ ⟨r.1, lt_of_lt_of_le r.2 hs_le_ℓ⟩) j = true ∧
          y (σ ⟨r.1, lt_of_lt_of_le r.2 hs_le_ℓ⟩) j = true) := by
    intro σ x y rA rB
    simp only [treePerm, CommTree.reachLabel_ofAliceBits, CommTree.reachLabel_ofBobBits,
      CommTree.reachLabel_leaf, Equiv.symm_apply_apply]
  have htreePerm_depth : ∀ σ : Equiv.Perm (Fin ℓ), (treePerm σ).depth ≤ 2 * s * m := by
    intro σ
    dsimp only [treePerm]
    have h1 := CommTree.depth_ofAliceBits_le
      (bits := fun (x : (Fin ℓ → Fin m → Bool) × Fin 1) k ↦
        x.1 (σ ⟨(eSM.symm k).1.1, lt_of_lt_of_le (eSM.symm k).1.2 hs_le_ℓ⟩) (eSM.symm k).2)
      (cont := fun a ↦ CommTree.ofBobBits (s * m)
        (fun (y : (Fin ℓ → Fin m → Bool) × Fin 1) k ↦
          y.1 (σ ⟨(eSM.symm k).1.1, lt_of_lt_of_le (eSM.symm k).1.2 hs_le_ℓ⟩) (eSM.symm k).2)
        fun b ↦ CommTree.leaf
          (decide (∀ r : Fin s, ∃ j : Fin m, a (eSM (r, j)) = true ∧ b (eSM (r, j)) = true)))
      (d := s * m) fun a ↦
        (CommTree.depth_ofBobBits_le (d := 0) fun _ ↦ by simp).trans (Nat.add_zero _).le
    rw [mul_assoc, two_mul]
    exact h1
  let P : RandCommProtocol (Fin ℓ → Fin m → Bool) (Fin ℓ → Fin m → Bool) Bool :=
    { nPub := N + 1
      nPub_pos := Nat.succ_pos N
      pubDist := PMF.ofFintype distFun hdist_sum
      nAlice := 1
      nAlice_pos := Nat.one_pos
      aliceDist := PMF.pure 0
      nBob := 1
      nBob_pos := Nat.one_pos
      bobDist := PMF.pure 0
      tree := Fin.cases (CommTree.leaf false) fun i ↦ treePerm (e i) }
  have hdepth : P.worstCaseCost ≤ 2 * s * m := by
    rw [RandCommProtocol.worstCaseCost_le_iff]
    intro r
    refine Fin.cases (by simp [P, CommTree.depth_leaf]) (fun i ↦ ?_) r
    exact htreePerm_depth (e i)
  have hcorr : P.IsCorrect (1 / 2 + ε) (tribes ℓ m) := by
    rw [RandCommProtocol.isCorrect_iff]
    rintro ⟨x, y⟩ _
    rw [RandCommProtocol.outputProb_eq_sum]
    have h0_toReal : (ENNReal.ofReal p0).toReal = p0 := ENNReal.toReal_ofReal hp0_nonneg
    have h1_toReal : (ENNReal.ofReal p1).toReal = p1 := ENNReal.toReal_ofReal hp1_nonneg
    have hsum_simp : (∑ r : Fin (N + 1), ∑ rA : Fin 1, ∑ rB : Fin 1,
        if (P.tree r).reachLabel (x, rA) (y, rB) = (tribes ℓ m).eval (x, y) then
          (P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal
        else 0) =
        ∑ r : Fin (N + 1),
          if (P.tree r).reachLabel (x, 0) (y, 0) = (tribes ℓ m).eval (x, y) then
            (distFun r).toReal
          else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [P]
    rw [hsum_simp, Fin.sum_univ_succ]
    simp only [P, Fin.cases_zero, Fin.cases_succ, distFun, CommTree.reachLabel_leaf, tribes_eval]
    cases hval : decide (∀ i : Fin ℓ, ∃ j : Fin m, x i j = true ∧ y i j = true)
    · have hfalse : ∃ i₀ : Fin ℓ, ∀ j : Fin m, ¬ (x i₀ j = true ∧ y i₀ j = true) := by
        simpa [Bool.decide_eq_false] using hval
      rcases hfalse with ⟨i₀, hi₀⟩
      have hperm_sub : p1 * ((Finset.univ.filter fun σ : Equiv.Perm (Fin ℓ) ↦
            i₀ ∈ firstS σ s hs_le_ℓ).card : ℝ) ≤
          ∑ i : Fin N, if (treePerm (e i)).reachLabel (x, 0) (y, 0) = false then
            (ENNReal.ofReal p1).toReal else 0 := by
        rw [h1_toReal, Equiv.sum_comp e fun σ ↦
          if (treePerm σ).reachLabel (x, 0) (y, 0) = false then p1 else 0]
        have hsub : ∑ σ : Equiv.Perm (Fin ℓ),
              (if i₀ ∈ firstS σ s hs_le_ℓ then p1 else 0) ≤
            ∑ σ : Equiv.Perm (Fin ℓ),
              if (treePerm σ).reachLabel (x, 0) (y, 0) = false then p1 else 0 := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          split_ifs with hmem hev hev
          · exact le_rfl
          · exfalso
            apply hev
            rw [htreePerm_reach, decide_eq_false_iff_not]
            intro hall
            simp only [firstS, List.mem_map, List.mem_finRange, true_and] at hmem
            rcases hmem with ⟨r, hr⟩
            obtain ⟨j, hj⟩ := hall r
            rw [hr] at hj
            exact hi₀ j hj
          · exact hp1_nonneg
          · exact le_rfl
        have hcnt : (∑ σ : Equiv.Perm (Fin ℓ),
              if i₀ ∈ firstS σ s hs_le_ℓ then p1 else 0) =
            p1 * ((Finset.univ.filter fun σ : Equiv.Perm (Fin ℓ) ↦
              i₀ ∈ firstS σ s hs_le_ℓ).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact hcnt.symm.le.trans hsub
      have hcard_eq : p1 * ((Finset.univ.filter fun σ : Equiv.Perm (Fin ℓ) ↦
            i₀ ∈ firstS σ s hs_le_ℓ).card : ℝ) =
          (1 / 2 + ε) * ((s : ℝ) / (ℓ : ℝ)) := by
        dsimp only [p1]
        rw [← card_perm_mem_firstS hℓ_pos hs_le_ℓ i₀]
        dsimp only [N]
        field_simp [hN_ne]
      have hmin_bound : 1 / 2 + ε ≤ p0 + (1 / 2 + ε) * min (1 : ℝ) (4 * ε) := by
        dsimp only [p0]
        rcases le_total (4 * ε) 1 with h4 | h4
        · rw [min_eq_right h4]
          nlinarith [sq_nonneg ε]
        · rw [min_eq_left h4]
          linarith
      have hmul_bound : (1 / 2 + ε) * min (1 : ℝ) (4 * ε) ≤
          (1 / 2 + ε) * ((s : ℝ) / (ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_left hs_lower (by linarith)
      simp only [↓reduceIte, h0_toReal]
      linarith [hperm_sub, hcard_eq, hmin_bound, hmul_bound]
    · have htrue : ∀ i : Fin ℓ, ∃ j : Fin m, x i j = true ∧ y i j = true := by
        simpa [decide_eq_true_eq] using hval
      have hall : ∀ i : Fin N, (treePerm (e i)).reachLabel (x, 0) (y, 0) = true := fun i ↦ by
        rw [htreePerm_reach, decide_eq_true_eq]
        intro r
        exact htrue _
      simp only [Bool.false_eq_true, ↓reduceIte, hall, h1_toReal, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum1 : (N : ℝ) * p1 = 1 / 2 + ε := by
        simp only [p1]
        field_simp [hN_ne]
      linarith
  have hcc : (randCC (1 / 2 + ε) (tribes ℓ m) : ℝ) ≤ (2 * s * m : ℕ) := by
    exact_mod_cast (randCC_le_of_isCorrect P hcorr).trans hdepth
  calc (randCC (1 / 2 + ε) (tribes ℓ m) : ℝ)
      ≤ 2 * (s : ℝ) * (m : ℝ) := by exact_mod_cast hcc
    _ ≤ 2 * (5 * ε * (ℓ : ℝ)) * (m : ℝ) := by gcongr
    _ = 10 * ε * (ℓ : ℝ) * (m : ℝ) := by ring

/-! ### Conditioning Windows & Lemma 4 (§2.1–2.2) -/

/-- Canonical 1-window `{(w, w)}` of `3EQ` (§2.1). -/
def window1 (w : Fin 3) : Fin 3 × Fin 3 := (w, w)

/-- Canonical enumeration of the six 0-windows of size 2 in `3EQ` (§2.1):
`0..2` are rows `0..2`, and `3..5` are columns `0..2`. -/
def window0 (w : Fin 6) (b : Bool) : Fin 3 × Fin 3 :=
  match w.1 with
  | 0 => if b then (0, 2) else (0, 1)
  | 1 => if b then (1, 2) else (1, 0)
  | 2 => if b then (2, 1) else (2, 0)
  | 3 => if b then (2, 0) else (1, 0)
  | 4 => if b then (2, 1) else (0, 1)
  | _ => if b then (1, 2) else (0, 2)

private lemma window0_ne (w : Fin 6) (b : Bool) : (window0 w b).1 ≠ (window0 w b).2 := by
  fin_cases w <;> cases b <;> decide

private lemma window0_inj (w : Fin 6) : Function.Injective (window0 w) := by
  intro b₁ b₂ h
  fin_cases w <;> cases b₁ <;> cases b₂ <;> first | rfl | cases h

private def twoGadgetX (k : Fin 2) (w1 : Fin 3) (w0 : Fin 6) (b : Bool) : Fin 2 → Fin 3 :=
  fun c ↦ if c = k then (window0 w0 b).1 else w1

private def twoGadgetY (k : Fin 2) (w1 : Fin 3) (w0 : Fin 6) (b : Bool) : Fin 2 → Fin 3 :=
  fun c ↦ if c = k then (window0 w0 b).2 else w1

private def twoGadgetPMF (P : PrivateCoinProtocol (Fin 2 → Fin 3) (Fin 2 → Fin 3) Bool) :
    PMF ((Fin 2 × Fin 3 × Fin 6 × Bool) × (Fin P.nAlice × Fin P.nBob)) :=
  pmfProd (PMF.uniformFintype (Fin 2 × Fin 3 × Fin 6 × Bool)) (pmfProd P.aliceDist P.bobDist)

/-- Conditional mutual information $\mathbb{I}(\tau; (X_k, Y_k) \mid (k, w_1, w_0))$ on the
uniform 2-gadget distribution (§2.2). -/
def twoGadgetInfo (P : PrivateCoinProtocol (Fin 2 → Fin 3) (Fin 2 → Fin 3) Bool) : ℝ :=
  condMutualInfoRVBits (twoGadgetPMF P)
    (fun ω ↦ P.tree.leafIndex
      (twoGadgetX ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2, ω.2.1)
      (twoGadgetY ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2, ω.2.2))
    (fun ω ↦ ω.1.2.2.2)
    (fun ω ↦ (ω.1.1, ω.1.2.1, ω.1.2.2.1))

/-- Rectangle mutual information for a single 2-gadget window `(k, w1, w0)` (§2.2). -/
def windowMutualInfo (P : PrivateCoinProtocol (Fin 2 → Fin 3) (Fin 2 → Fin 3) Bool)
    (k : Fin 2) (w1 : Fin 3) (w0 : Fin 6) : ℝ :=
  if w0.1 < 3 then
    P.rowMutualInfo (twoGadgetX k w1 w0 false) (twoGadgetY k w1 w0 false)
      (twoGadgetY k w1 w0 true)
  else
    P.colMutualInfo (twoGadgetX k w1 w0 false) (twoGadgetX k w1 w0 true)
      (twoGadgetY k w1 w0 false)

private lemma twoGadgetX_const_of_lt (k : Fin 2) (w1 : Fin 3) {w0 : Fin 6} (hw : w0.1 < 3)
    (b : Bool) : twoGadgetX k w1 w0 b = twoGadgetX k w1 w0 false := by
  ext c
  simp only [twoGadgetX]
  split_ifs with hc
  · fin_cases w0 <;> cases b <;> simp_all [window0]
  · rfl

private lemma twoGadgetY_const_of_ge (k : Fin 2) (w1 : Fin 3) {w0 : Fin 6} (hw : ¬ w0.1 < 3)
    (b : Bool) : twoGadgetY k w1 w0 b = twoGadgetY k w1 w0 false := by
  ext c
  simp only [twoGadgetY]
  split_ifs with hc
  · fin_cases w0 <;> cases b <;> simp_all [window0]
  · rfl

private lemma condMutualInfoRVBits_map_tb {Ω Ω' α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (φ : Ω → Ω') (U : Ω' → α) (V : Ω' → β) (W : Ω' → γ) :
    condMutualInfoRVBits (P.map φ) U V W = condMutualInfoRVBits P (U ∘ φ) (V ∘ φ) (W ∘ φ) := by
  simp only [condMutualInfoRVBits_def, condEntropyRVBits_def, PMF.map_comp]
  rfl

private lemma bind_map_pair_apply_tb {ι Ω : Type*} (μ : PMF ι) (Q : ι → PMF Ω)
    (i : ι) (ω : Ω) :
    (μ.bind fun j ↦ (Q j).map fun ω' ↦ (j, ω')) (i, ω) = μ i * Q i ω := by
  classical
  simp only [PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single i]
  · congr 1
    rw [tsum_eq_single ω]
    · simp
    · intro ω' hω'
      simp [Ne.symm hω']
  · intro j hj
    rw [mul_eq_zero]
    right
    rw [tsum_eq_zero_iff]
    intro ω'
    simp [Ne.symm hj]

private lemma pmf_map_congr_support_tb {Ω α : Type*} (P : PMF Ω) {f g : Ω → α}
    (h : ∀ ω, P ω ≠ 0 → f ω = g ω) : P.map f = P.map g := by
  classical
  ext a
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  by_cases hω : P ω = 0
  · simp [hω]
  · simp [h ω hω]

private lemma condEntropyRVBits_congr_support_tb {Ω α β : Type*} [Fintype α] [Fintype β]
    (P : PMF Ω) {U U' : Ω → α} {V V' : Ω → β}
    (hU : ∀ ω, P ω ≠ 0 → U ω = U' ω) (hV : ∀ ω, P ω ≠ 0 → V ω = V' ω) :
    condEntropyRVBits P U V = condEntropyRVBits P U' V' := by
  have hmap : P.map (fun ω ↦ (U ω, V ω)) = P.map (fun ω ↦ (U' ω, V' ω)) :=
    pmf_map_congr_support_tb P fun ω hω ↦ by simp [hU ω hω, hV ω hω]
  rw [condEntropyRVBits_def, condEntropyRVBits_def, hmap]

private lemma condMutualInfoRVBits_congr_support_tb {Ω α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    {U U' : Ω → α} {V V' : Ω → β} {W W' : Ω → γ}
    (hU : ∀ ω, P ω ≠ 0 → U ω = U' ω)
    (hV : ∀ ω, P ω ≠ 0 → V ω = V' ω)
    (hW : ∀ ω, P ω ≠ 0 → W ω = W' ω) :
    condMutualInfoRVBits P U V W = condMutualInfoRVBits P U' V' W' := by
  rw [condMutualInfoRVBits_def, condMutualInfoRVBits_def,
    condEntropyRVBits_congr_support_tb P hU hW,
    condEntropyRVBits_congr_support_tb P hV hW,
    condEntropyRVBits_congr_support_tb P (U := fun ω ↦ (U ω, V ω))
      (U' := fun ω ↦ (U' ω, V' ω)) (fun ω hω ↦ by simp [hU ω hω, hV ω hω]) hW]

private lemma condMutualInfoRVBits_bind_dep {ι Ω α β γ : Type*}
    [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF ι) (Q : ι → PMF Ω) (U : ι → Ω → α) (V : ι → Ω → β) (W : ι → Ω → γ) :
    condMutualInfoRVBits (μ.bind fun i ↦ (Q i).map fun ω ↦ (i, ω))
      (fun p ↦ U p.1 p.2) (fun p ↦ V p.1 p.2) (fun p ↦ (p.1, W p.1 p.2)) =
      ∑ i : ι, (μ i).toReal * condMutualInfoRVBits (Q i) (U i) (V i) (W i) := by
  classical
  let Q' : ι → PMF (ι × Ω) := fun i ↦ (Q i).map fun ω ↦ (i, ω)
  let M' : PMF (ι × (ι × Ω)) := μ.bind fun i ↦ (Q' i).map fun ω ↦ (i, ω)
  have hmap : M'.map Prod.snd = μ.bind fun i ↦ (Q i).map fun ω ↦ (i, ω) := by
    ext ⟨i, ω⟩
    rw [PMF.map_apply, bind_map_pair_apply_tb, tsum_eq_single (i, (i, ω))]
    · rw [bind_map_pair_apply_tb]
      have hQ' : Q' i (i, ω) = Q i ω := by
        dsimp only [Q']
        rw [PMF.map_apply, tsum_eq_single ω]
        · simp
        · intro ω' hω'
          simp [Ne.symm hω']
      simp [hQ']
    · rintro ⟨j, ⟨j', ω'⟩⟩ hne
      by_cases hφ : (i, ω) = (j', ω')
      · rcases Prod.mk.inj hφ with ⟨rfl, rfl⟩
        have hj : j ≠ i := fun h ↦ hne (by subst h; rfl)
        have hQ'0 : Q' j (i, ω) = 0 := by
          dsimp only [Q']
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro x
          simp [hj.symm]
        split_ifs with h
        · dsimp only [M']
          rw [bind_map_pair_apply_tb, hQ'0, mul_zero]
        · exact absurd rfl h
      · simp [hφ]
  have hsupp : ∀ p : ι × (ι × Ω), M' p ≠ 0 → p.2.1 = p.1 := by
    rintro ⟨i, j, ω⟩ hp
    rw [bind_map_pair_apply_tb] at hp
    by_contra hne
    apply hp
    rw [mul_eq_zero]
    right
    dsimp only [Q']
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro x
    simp [hne]
  rw [← hmap, condMutualInfoRVBits_map_tb]
  change condMutualInfoRVBits M'
      (fun p ↦ U p.2.1 p.2.2) (fun p ↦ V p.2.1 p.2.2) (fun p ↦ (p.2.1, W p.2.1 p.2.2)) = _
  have hcongr := condMutualInfoRVBits_congr_support_tb M'
    (U := fun p ↦ U p.2.1 p.2.2) (U' := fun p ↦ U p.2.1 p.2.2)
    (V := fun p ↦ V p.2.1 p.2.2) (V' := fun p ↦ V p.2.1 p.2.2)
    (W := fun p ↦ (p.2.1, W p.2.1 p.2.2)) (W' := fun p ↦ (p.1, W p.2.1 p.2.2))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun p hp ↦ by simp [hsupp p hp])
  rw [hcongr, condMutualInfoRVBits_bind_right μ Q'
    (fun q ↦ U q.1 q.2) (fun q ↦ V q.1 q.2) (fun q ↦ W q.1 q.2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  dsimp only [Q']
  rw [condMutualInfoRVBits_map_tb]
  rfl

private lemma twoGadgetPMF_eq_bind (P : PrivateCoinProtocol (Fin 2 → Fin 3) (Fin 2 → Fin 3) Bool) :
    let I := Fin 2 × Fin 3 × Fin 6
    let Q : PMF (Bool × Fin P.nAlice × Fin P.nBob) :=
      pmfProd pmfUnifBool (pmfProd P.aliceDist P.bobDist)
    let φ : I × (Bool × Fin P.nAlice × Fin P.nBob) →
        (Fin 2 × Fin 3 × Fin 6 × Bool) × (Fin P.nAlice × Fin P.nBob) :=
      fun p ↦ ((p.1.1, p.1.2.1, p.1.2.2, p.2.1), p.2.2)
    ((PMF.uniformFintype I).bind fun i ↦ Q.map fun ω ↦ (i, ω)).map φ = twoGadgetPMF P := by
  intro I Q φ
  classical
  ext ⟨⟨k, w1, w0, b⟩, ⟨rA, rB⟩⟩
  rw [PMF.map_apply, tsum_eq_single ((k, w1, w0), (b, rA, rB))]
  · split_ifs with h
    · rw [bind_map_pair_apply_tb]
      simp only [Q, twoGadgetPMF, pmfProd_apply, PMF.uniformFintype_apply, pmfUnifBool_apply]
      have hcard : (Fintype.card (Fin 2 × Fin 3 × Fin 6 × Bool) : ℝ≥0∞) =
          (Fintype.card (Fin 2 × Fin 3 × Fin 6) : ℝ≥0∞) * 2 := by
        simp [Fintype.card_prod]
        ring
      rw [hcard, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by norm_num))]
      ring
    · exact absurd rfl h
  · rintro ⟨⟨k', w1', w0'⟩, ⟨b', rA', rB'⟩⟩ hne
    have hneq : ((k, w1, w0, b), (rA, rB)) ≠ φ ((k', w1', w0'), (b', rA', rB')) := fun h ↦ by
      dsimp only [φ] at h
      cases h
      exact hne rfl
    simp [hneq]

/-- Expansion of `twoGadgetInfo P` as the average of `windowMutualInfo P k w1 w0` over the 36
2-gadget windows `(k, w1, w0)` (§2.2). -/
theorem twoGadgetInfo_eq (P : PrivateCoinProtocol (Fin 2 → Fin 3) (Fin 2 → Fin 3) Bool) :
    twoGadgetInfo P =
      (1 / 36 : ℝ) * ∑ k : Fin 2, ∑ w1 : Fin 3, ∑ w0 : Fin 6, windowMutualInfo P k w1 w0 := by
  let I := Fin 2 × Fin 3 × Fin 6
  let Q : PMF (Bool × Fin P.nAlice × Fin P.nBob) :=
    pmfProd pmfUnifBool (pmfProd P.aliceDist P.bobDist)
  rw [twoGadgetInfo, ← twoGadgetPMF_eq_bind P, condMutualInfoRVBits_map_tb]
  dsimp only [Function.comp_def]
  let eW : I × Unit ≃ I := Equiv.prodPUnit I
  have heW := condMutualInfoRVBits_comp_equiv_right
    ((PMF.uniformFintype I).bind fun i ↦ Q.map fun ω ↦ (i, ω)) eW
    (fun p ↦ P.tree.leafIndex
      (twoGadgetX p.1.1 p.1.2.1 p.1.2.2 p.2.1, p.2.2.1)
      (twoGadgetY p.1.1 p.1.2.1 p.1.2.2 p.2.1, p.2.2.2))
    (fun p ↦ p.2.1)
    (fun p ↦ (p.1, ()))
  change condMutualInfoRVBits
      ((PMF.uniformFintype I).bind fun i ↦ Q.map fun ω ↦ (i, ω))
      (fun p ↦ P.tree.leafIndex
        (twoGadgetX p.1.1 p.1.2.1 p.1.2.2 p.2.1, p.2.2.1)
        (twoGadgetY p.1.1 p.1.2.1 p.1.2.2 p.2.1, p.2.2.2))
      (fun p ↦ p.2.1) (fun p ↦ p.1) = _ at heW
  change condMutualInfoRVBits
      ((PMF.uniformFintype I).bind fun i ↦ Q.map fun ω ↦ (i, ω))
      (fun p ↦ P.tree.leafIndex
        (twoGadgetX p.1.1 p.1.2.1 p.1.2.2 p.2.1, p.2.2.1)
        (twoGadgetY p.1.1 p.1.2.1 p.1.2.2 p.2.1, p.2.2.2))
      (fun p ↦ p.2.1) (fun p ↦ p.1) = _
  rw [heW, condMutualInfoRVBits_bind_dep (PMF.uniformFintype I) (fun _ ↦ Q)
    (fun i ω ↦ P.tree.leafIndex
      (twoGadgetX i.1 i.2.1 i.2.2 ω.1, ω.2.1)
      (twoGadgetY i.1 i.2.1 i.2.2 ω.1, ω.2.2))
    (fun _ ω ↦ ω.1) (fun _ _ ↦ ())]
  have hcard : (Fintype.card I : ℝ) = 36 := by
    simp [I, Fintype.card_prod]
  have hprob : ∀ i : I, ((PMF.uniformFintype I i).toReal : ℝ) = (1 / 36 : ℝ) := fun i ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard, one_div]
  simp_rw [hprob, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w1 _ ↦ Finset.sum_congr rfl fun w0 _ ↦ ?_
  dsimp only [windowMutualInfo]
  by_cases hw : w0.1 < 3
  · simp only [hw, ↓reduceIte, P.rowMutualInfo_eq]
    congr 1
    ext ⟨b, rA, rB⟩
    rw [twoGadgetX_const_of_lt k w1 hw b]
    cases b <;> rfl
  · simp only [hw, ↓reduceIte, P.colMutualInfo_eq]
    congr 1
    ext ⟨b, rA, rB⟩
    rw [twoGadgetY_const_of_ge k w1 hw b]
    cases b <;> rfl

private lemma rowMutualInfo_symm {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (u : X) (v w : Y) : P.rowMutualInfo u v w = P.rowMutualInfo u w v := by
  rw [P.rowMutualInfo_eq, P.rowMutualInfo_eq]
  let μ : PMF (Bool × Fin P.nAlice × Fin P.nBob) :=
    pmfProd pmfUnifBool (pmfProd P.aliceDist P.bobDist)
  let eNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let e : Bool × Fin P.nAlice × Fin P.nBob ≃ Bool × Fin P.nAlice × Fin P.nBob :=
    Equiv.prodCongr eNot (Equiv.refl _)
  have hμ : μ.map e = μ := by
    ext ⟨b, rA, rB⟩
    rw [PMF.map_apply, tsum_eq_single (!b, rA, rB)]
    · simp [e, eNot, μ, pmfProd_apply, pmfUnifBool_apply]
    · rintro ⟨b', rA', rB'⟩ hne
      have hneq : (b, rA, rB) ≠ e (b', rA', rB') := fun h ↦ by
        apply hne
        dsimp only [e, eNot] at h
        rcases Prod.mk.inj h with ⟨hb, hr⟩
        have hb' : b' = !b := by cases b <;> cases b' <;> simp at hb ⊢
        rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
        exact Prod.ext hb' rfl
      simp [hneq]
  have h := condMutualInfoRVBits_map_tb μ e
    (fun ω ↦ P.tree.leafIndex (u, ω.2.1) (if ω.1 then v else w, ω.2.2))
    (fun ω ↦ ω.1) (fun _ ↦ ())
  rw [hμ] at h
  have hsnd := condMutualInfoRVBits_comp_equiv_snd μ eNot
    (fun ω ↦ P.tree.leafIndex (u, ω.2.1) (if ω.1 then w else v, ω.2.2))
    (fun ω ↦ ω.1) (fun _ ↦ ())
  dsimp only [Function.comp_def, eNot, Equiv.coe_fn_mk] at hsnd
  rw [← hsnd]
  convert h.symm using 2
  · ext ⟨b, rA, rB⟩
    cases b <;> rfl
  · rfl

private lemma colMutualInfo_symm {X Y Z : Type*} (P : PrivateCoinProtocol X Y Z)
    (v w : X) (u : Y) : P.colMutualInfo v w u = P.colMutualInfo w v u := by
  rw [P.colMutualInfo_eq, P.colMutualInfo_eq]
  let μ : PMF (Bool × Fin P.nAlice × Fin P.nBob) :=
    pmfProd pmfUnifBool (pmfProd P.aliceDist P.bobDist)
  let eNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let e : Bool × Fin P.nAlice × Fin P.nBob ≃ Bool × Fin P.nAlice × Fin P.nBob :=
    Equiv.prodCongr eNot (Equiv.refl _)
  have hμ : μ.map e = μ := by
    ext ⟨b, rA, rB⟩
    rw [PMF.map_apply, tsum_eq_single (!b, rA, rB)]
    · simp [e, eNot, μ, pmfProd_apply, pmfUnifBool_apply]
    · rintro ⟨b', rA', rB'⟩ hne
      have hneq : (b, rA, rB) ≠ e (b', rA', rB') := fun h ↦ by
        apply hne
        dsimp only [e, eNot] at h
        rcases Prod.mk.inj h with ⟨hb, hr⟩
        have hb' : b' = !b := by cases b <;> cases b' <;> simp at hb ⊢
        rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
        exact Prod.ext hb' rfl
      simp [hneq]
  have h := condMutualInfoRVBits_map_tb μ e
    (fun ω ↦ P.tree.leafIndex (if ω.1 then v else w, ω.2.1) (u, ω.2.2))
    (fun ω ↦ ω.1) (fun _ ↦ ())
  rw [hμ] at h
  have hsnd := condMutualInfoRVBits_comp_equiv_snd μ eNot
    (fun ω ↦ P.tree.leafIndex (if ω.1 then w else v, ω.2.1) (u, ω.2.2))
    (fun ω ↦ ω.1) (fun _ ↦ ())
  dsimp only [Function.comp_def, eNot, Equiv.coe_fn_mk] at hsnd
  rw [← hsnd]
  convert h.symm using 2
  · ext ⟨b, rA, rB⟩
    cases b <;> rfl
  · rfl

private abbrev Lemma4Tuple := Fin 3 × Fin 3 × Bool × Bool

private def l4d1 (t : Lemma4Tuple) : Fin 3 := if t.2.2.1 then 1 else 2
private def l4d2 (t : Lemma4Tuple) : Fin 3 := if t.2.2.2 then 1 else 2
private def l4A (t : Lemma4Tuple) : Fin 2 → Fin 3 := ![t.1, t.2.1 + l4d2 t]
private def l4B (t : Lemma4Tuple) : Fin 2 → Fin 3 := ![t.1, t.2.1]
private def l4C (t : Lemma4Tuple) : Fin 2 → Fin 3 := ![t.1 + l4d1 t, t.2.1]
private def l4D (t : Lemma4Tuple) : Fin 2 → Fin 3 := ![t.1, t.2.1 - l4d2 t]
private def l4E (t : Lemma4Tuple) : Fin 2 → Fin 3 := ![t.1, t.2.1]
private def l4F (t : Lemma4Tuple) : Fin 2 → Fin 3 := ![t.1 - l4d1 t, t.2.1]

private def l4W1 (t : Lemma4Tuple) : Fin 2 × Fin 3 × Fin 6 :=
  (1, t.1, ⟨(t.2.1 + l4d2 t).1, by omega⟩)

private def l4W2 (t : Lemma4Tuple) : Fin 2 × Fin 3 × Fin 6 :=
  (1, t.1, ⟨3 + (t.2.1 - l4d2 t).1, by omega⟩)

private def l4W3 (t : Lemma4Tuple) : Fin 2 × Fin 3 × Fin 6 :=
  (0, t.2.1, ⟨(t.1 + l4d1 t).1, by omega⟩)

private def l4W4 (t : Lemma4Tuple) : Fin 2 × Fin 3 × Fin 6 :=
  (0, t.2.1, ⟨3 + (t.1 - l4d1 t).1, by omega⟩)

private lemma sum_fiber_const {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (S : Finset β) (c : ℕ) (f : β → ℝ)
    (hmap : ∀ a : α, g a ∈ S)
    (hcard : ∀ b ∈ S, (Finset.univ.filter fun a : α ↦ g a = b).card = c) :
    ∑ a : α, f (g a) = (c : ℝ) * ∑ b ∈ S, f b := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := g)
    (fun a _ ↦ hmap a) (fun a ↦ f (g a))
  rw [← hfib]
  have hterm : ∀ b ∈ S, (∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), f (g a)) = (c : ℝ) * f b :=
    fun b hb ↦ by
      have hcongr : (∑ a ∈ Finset.univ.filter (fun a ↦ g a = b), f (g a)) =
          ∑ _ ∈ Finset.univ.filter (fun a ↦ g a = b), f b :=
        Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
      rw [hcongr, Finset.sum_const, hcard b hb, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

private lemma l4_row1_eq (P : PrivateCoinProtocol (Fin 2 → Fin 3) (Fin 2 → Fin 3) Bool)
    (t : Lemma4Tuple) :
    P.rowMutualInfo (l4A t) (l4D t) (l4E t) =
      windowMutualInfo P (l4W1 t).1 (l4W1 t).2.1 (l4W1 t).2.2 := by
  have hlt : (l4W1 t).2.2.1 < 3 := by dsimp only [l4W1]; omega
  simp only [windowMutualInfo, hlt, ↓reduceIte]
  have hspec : ∀ s : Lemma4Tuple,
      l4A s = twoGadgetX (l4W1 s).1 (l4W1 s).2.1 (l4W1 s).2.2 false ∧
      ((l4D s = twoGadgetY (l4W1 s).1 (l4W1 s).2.1 (l4W1 s).2.2 false ∧
        l4E s = twoGadgetY (l4W1 s).1 (l4W1 s).2.1 (l4W1 s).2.2 true) ∨
       (l4D s = twoGadgetY (l4W1 s).1 (l4W1 s).2.1 (l4W1 s).2.2 true ∧
        l4E s = twoGadgetY (l4W1 s).1 (l4W1 s).2.1 (l4W1 s).2.2 false)) := by
    decide
  rcases hspec t with ⟨hA, ⟨hD, hE⟩ | ⟨hD, hE⟩⟩
  · rw [hA, hD, hE]
  · rw [hA, hD, hE, rowMutualInfo_symm]

private lemma l4_col1_eq (P : PrivateCoinProtocol (Fin 2 → Fin 3) (Fin 2 → Fin 3) Bool)
    (t : Lemma4Tuple) :
    P.colMutualInfo (l4A t) (l4B t) (l4D t) =
      windowMutualInfo P (l4W2 t).1 (l4W2 t).2.1 (l4W2 t).2.2 := by
  have hge : ¬ (l4W2 t).2.2.1 < 3 := by dsimp only [l4W2]; omega
  simp only [windowMutualInfo, hge, ↓reduceIte]
  have hspec : ∀ s : Lemma4Tuple,
      l4D s = twoGadgetY (l4W2 s).1 (l4W2 s).2.1 (l4W2 s).2.2 false ∧
      ((l4A s = twoGadgetX (l4W2 s).1 (l4W2 s).2.1 (l4W2 s).2.2 false ∧
        l4B s = twoGadgetX (l4W2 s).1 (l4W2 s).2.1 (l4W2 s).2.2 true) ∨
       (l4A s = twoGadgetX (l4W2 s).1 (l4W2 s).2.1 (l4W2 s).2.2 true ∧
        l4B s = twoGadgetX (l4W2 s).1 (l4W2 s).2.1 (l4W2 s).2.2 false)) := by
    decide
  rcases hspec t with ⟨hD, ⟨hA, hB⟩ | ⟨hA, hB⟩⟩
  · rw [hD, hA, hB]
  · rw [hD, hA, hB, colMutualInfo_symm]

private lemma l4_row2_eq (P : PrivateCoinProtocol (Fin 2 → Fin 3) (Fin 2 → Fin 3) Bool)
    (t : Lemma4Tuple) :
    P.rowMutualInfo (l4C t) (l4F t) (l4E t) =
      windowMutualInfo P (l4W3 t).1 (l4W3 t).2.1 (l4W3 t).2.2 := by
  have hlt : (l4W3 t).2.2.1 < 3 := by dsimp only [l4W3]; omega
  simp only [windowMutualInfo, hlt, ↓reduceIte]
  have hspec : ∀ s : Lemma4Tuple,
      l4C s = twoGadgetX (l4W3 s).1 (l4W3 s).2.1 (l4W3 s).2.2 false ∧
      ((l4F s = twoGadgetY (l4W3 s).1 (l4W3 s).2.1 (l4W3 s).2.2 false ∧
        l4E s = twoGadgetY (l4W3 s).1 (l4W3 s).2.1 (l4W3 s).2.2 true) ∨
       (l4F s = twoGadgetY (l4W3 s).1 (l4W3 s).2.1 (l4W3 s).2.2 true ∧
        l4E s = twoGadgetY (l4W3 s).1 (l4W3 s).2.1 (l4W3 s).2.2 false)) := by
    decide
  rcases hspec t with ⟨hC, ⟨hF, hE⟩ | ⟨hF, hE⟩⟩
  · rw [hC, hF, hE]
  · rw [hC, hF, hE, rowMutualInfo_symm]

private lemma l4_col2_eq (P : PrivateCoinProtocol (Fin 2 → Fin 3) (Fin 2 → Fin 3) Bool)
    (t : Lemma4Tuple) :
    P.colMutualInfo (l4C t) (l4B t) (l4F t) =
      windowMutualInfo P (l4W4 t).1 (l4W4 t).2.1 (l4W4 t).2.2 := by
  have hge : ¬ (l4W4 t).2.2.1 < 3 := by dsimp only [l4W4]; omega
  simp only [windowMutualInfo, hge, ↓reduceIte]
  have hspec : ∀ s : Lemma4Tuple,
      l4F s = twoGadgetY (l4W4 s).1 (l4W4 s).2.1 (l4W4 s).2.2 false ∧
      ((l4C s = twoGadgetX (l4W4 s).1 (l4W4 s).2.1 (l4W4 s).2.2 false ∧
        l4B s = twoGadgetX (l4W4 s).1 (l4W4 s).2.1 (l4W4 s).2.2 true) ∨
       (l4C s = twoGadgetX (l4W4 s).1 (l4W4 s).2.1 (l4W4 s).2.2 true ∧
        l4B s = twoGadgetX (l4W4 s).1 (l4W4 s).2.1 (l4W4 s).2.2 false)) := by
    decide
  rcases hspec t with ⟨hF, ⟨hC, hB⟩ | ⟨hC, hB⟩⟩
  · rw [hF, hC, hB]
  · rw [hF, hC, hB, colMutualInfo_symm]

/-- Quantitative Lemma 4 (§2.2): for any private-coin protocol `P` on `Fin 2 → Fin 3`,
the acceptance-probability advantage between `{(1,0), (0,1)}` and `{(0,0)}` is at most
`9216 * twoGadgetInfo P`. -/
theorem lemma_4_quantitative (P : PrivateCoinProtocol (Fin 2 → Fin 3) (Fin 2 → Fin 3) Bool) :
    (∑ xy ∈ Finset.univ.filter
        (fun p : (Fin 2 → Fin 3) × (Fin 2 → Fin 3) ↦ (p.1 0 = p.2 0) ≠ (p.1 1 = p.2 1)),
        P.acceptProb xy.1 xy.2) -
      (∑ xy ∈ Finset.univ.filter
        (fun p : (Fin 2 → Fin 3) × (Fin 2 → Fin 3) ↦ p.1 0 ≠ p.2 0 ∧ p.1 1 ≠ p.2 1),
        P.acceptProb xy.1 xy.2) ≤
      9216 * twoGadgetInfo P := by
  let S10 : Finset ((Fin 2 → Fin 3) × (Fin 2 → Fin 3)) :=
    Finset.univ.filter fun p ↦ p.1 0 = p.2 0 ∧ p.1 1 ≠ p.2 1
  let S01 : Finset ((Fin 2 → Fin 3) × (Fin 2 → Fin 3)) :=
    Finset.univ.filter fun p ↦ p.1 0 ≠ p.2 0 ∧ p.1 1 = p.2 1
  let S00 : Finset ((Fin 2 → Fin 3) × (Fin 2 → Fin 3)) :=
    Finset.univ.filter fun p ↦ p.1 0 ≠ p.2 0 ∧ p.1 1 ≠ p.2 1
  let Sdiff : Finset ((Fin 2 → Fin 3) × (Fin 2 → Fin 3)) :=
    Finset.univ.filter fun p ↦ (p.1 0 = p.2 0) ≠ (p.1 1 = p.2 1)
  have hSdiff : Sdiff = S10 ∪ S01 := by
    ext p
    simp only [Sdiff, S10, S01, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hSdisj : Disjoint S10 S01 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S10, S01, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact hp2.1 hp1.1
  have hAD : ∑ t : Lemma4Tuple, P.acceptProb (l4A t) (l4D t) =
      2 * ∑ xy ∈ S10, P.acceptProb xy.1 xy.2 := by
    simpa [Nat.cast_ofNat] using sum_fiber_const (fun t ↦ (l4A t, l4D t)) S10 2
      (fun xy ↦ P.acceptProb xy.1 xy.2) (by decide) (by decide)
  have hCF : ∑ t : Lemma4Tuple, P.acceptProb (l4C t) (l4F t) =
      2 * ∑ xy ∈ S01, P.acceptProb xy.1 xy.2 := by
    simpa [Nat.cast_ofNat] using sum_fiber_const (fun t ↦ (l4C t, l4F t)) S01 2
      (fun xy ↦ P.acceptProb xy.1 xy.2) (by decide) (by decide)
  have hAF : ∑ t : Lemma4Tuple, P.acceptProb (l4A t) (l4F t) =
      ∑ xy ∈ S00, P.acceptProb xy.1 xy.2 := by
    simpa using sum_fiber_const (fun t ↦ (l4A t, l4F t)) S00 1
      (fun xy ↦ P.acceptProb xy.1 xy.2) (by decide) (by decide)
  have hCD : ∑ t : Lemma4Tuple, P.acceptProb (l4C t) (l4D t) =
      ∑ xy ∈ S00, P.acceptProb xy.1 xy.2 := by
    simpa using sum_fiber_const (fun t ↦ (l4C t, l4D t)) S00 1
      (fun xy ↦ P.acceptProb xy.1 xy.2) (by decide) (by decide)
  let B1 : Finset (Fin 2 × Fin 3 × Fin 6) := Finset.univ.filter fun w ↦ w.1 = 1 ∧ w.2.2.1 < 3
  let B2 : Finset (Fin 2 × Fin 3 × Fin 6) := Finset.univ.filter fun w ↦ w.1 = 1 ∧ 3 ≤ w.2.2.1
  let B3 : Finset (Fin 2 × Fin 3 × Fin 6) := Finset.univ.filter fun w ↦ w.1 = 0 ∧ w.2.2.1 < 3
  let B4 : Finset (Fin 2 × Fin 3 × Fin 6) := Finset.univ.filter fun w ↦ w.1 = 0 ∧ 3 ≤ w.2.2.1
  have hW1 : ∑ t : Lemma4Tuple, P.rowMutualInfo (l4A t) (l4D t) (l4E t) =
      4 * ∑ w ∈ B1, windowMutualInfo P w.1 w.2.1 w.2.2 := by
    simp_rw [l4_row1_eq]
    simpa [Nat.cast_ofNat] using sum_fiber_const l4W1 B1 4
      (fun w ↦ windowMutualInfo P w.1 w.2.1 w.2.2) (by decide) (by decide)
  have hW2 : ∑ t : Lemma4Tuple, P.colMutualInfo (l4A t) (l4B t) (l4D t) =
      4 * ∑ w ∈ B2, windowMutualInfo P w.1 w.2.1 w.2.2 := by
    simp_rw [l4_col1_eq]
    simpa [Nat.cast_ofNat] using sum_fiber_const l4W2 B2 4
      (fun w ↦ windowMutualInfo P w.1 w.2.1 w.2.2) (by decide) (by decide)
  have hW3 : ∑ t : Lemma4Tuple, P.rowMutualInfo (l4C t) (l4F t) (l4E t) =
      4 * ∑ w ∈ B3, windowMutualInfo P w.1 w.2.1 w.2.2 := by
    simp_rw [l4_row2_eq]
    simpa [Nat.cast_ofNat] using sum_fiber_const l4W3 B3 4
      (fun w ↦ windowMutualInfo P w.1 w.2.1 w.2.2) (by decide) (by decide)
  have hW4 : ∑ t : Lemma4Tuple, P.colMutualInfo (l4C t) (l4B t) (l4F t) =
      4 * ∑ w ∈ B4, windowMutualInfo P w.1 w.2.1 w.2.2 := by
    simp_rw [l4_col2_eq]
    simpa [Nat.cast_ofNat] using sum_fiber_const l4W4 B4 4
      (fun w ↦ windowMutualInfo P w.1 w.2.1 w.2.2) (by decide) (by decide)
  have hsum5 :
      (∑ t : Lemma4Tuple,
        (P.acceptProb (l4A t) (l4D t) - P.acceptProb (l4A t) (l4F t) -
         P.acceptProb (l4C t) (l4D t) + P.acceptProb (l4C t) (l4F t))) ≤
      128 * ∑ t : Lemma4Tuple,
        (P.rowMutualInfo (l4A t) (l4D t) (l4E t) +
         P.colMutualInfo (l4A t) (l4B t) (l4D t) +
         P.rowMutualInfo (l4C t) (l4F t) (l4E t) +
         P.colMutualInfo (l4C t) (l4B t) (l4F t)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ ↦ lemma_5 P (l4A t) (l4B t) (l4C t) (l4D t) (l4E t) (l4F t)
  have hlhs_eq :
      (∑ t : Lemma4Tuple,
        (P.acceptProb (l4A t) (l4D t) - P.acceptProb (l4A t) (l4F t) -
         P.acceptProb (l4C t) (l4D t) + P.acceptProb (l4C t) (l4F t))) =
      2 * ((∑ xy ∈ Sdiff, P.acceptProb xy.1 xy.2) -
           (∑ xy ∈ S00, P.acceptProb xy.1 xy.2)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hAD, hAF, hCD, hCF, hSdiff,
      Finset.sum_union hSdisj]
    ring
  have hB12 : ∑ w ∈ B1, windowMutualInfo P w.1 w.2.1 w.2.2 +
      ∑ w ∈ B2, windowMutualInfo P w.1 w.2.1 w.2.2 =
      ∑ w ∈ Finset.univ.filter (fun w : Fin 2 × Fin 3 × Fin 6 ↦ w.1 = 1),
        windowMutualInfo P w.1 w.2.1 w.2.2 := by
    rw [← Finset.sum_union]
    · congr 1
      ext w
      simp only [B1, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [B1, B2, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      omega
  have hB34 : ∑ w ∈ B3, windowMutualInfo P w.1 w.2.1 w.2.2 +
      ∑ w ∈ B4, windowMutualInfo P w.1 w.2.1 w.2.2 =
      ∑ w ∈ Finset.univ.filter (fun w : Fin 2 × Fin 3 × Fin 6 ↦ w.1 = 0),
        windowMutualInfo P w.1 w.2.1 w.2.2 := by
    rw [← Finset.sum_union]
    · congr 1
      ext w
      simp only [B3, B4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [B3, B4, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      omega
  have hBall : (∑ w ∈ Finset.univ.filter (fun w : Fin 2 × Fin 3 × Fin 6 ↦ w.1 = 1),
        windowMutualInfo P w.1 w.2.1 w.2.2) +
      (∑ w ∈ Finset.univ.filter (fun w : Fin 2 × Fin 3 × Fin 6 ↦ w.1 = 0),
        windowMutualInfo P w.1 w.2.1 w.2.2) =
      ∑ k : Fin 2, ∑ w1 : Fin 3, ∑ w0 : Fin 6, windowMutualInfo P k w1 w0 := by
    rw [← Finset.sum_union]
    · have huniv : (Finset.univ.filter (fun w : Fin 2 × Fin 3 × Fin 6 ↦ w.1 = 1)) ∪
          (Finset.univ.filter (fun w : Fin 2 × Fin 3 × Fin 6 ↦ w.1 = 0)) = Finset.univ := by
        ext ⟨k, w1, w0⟩
        fin_cases k <;> simp
      rw [huniv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.sum_prod_type]
    · rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      omega
  have hrhs_eq :
      128 * ∑ t : Lemma4Tuple,
        (P.rowMutualInfo (l4A t) (l4D t) (l4E t) +
         P.colMutualInfo (l4A t) (l4B t) (l4D t) +
         P.rowMutualInfo (l4C t) (l4F t) (l4E t) +
         P.colMutualInfo (l4C t) (l4B t) (l4F t)) =
      2 * (9216 * twoGadgetInfo P) := by
    simp only [Finset.sum_add_distrib, hW1, hW2, hW3, hW4]
    have hsumw :
        4 * ∑ w ∈ B1, windowMutualInfo P w.1 w.2.1 w.2.2 +
        4 * ∑ w ∈ B2, windowMutualInfo P w.1 w.2.1 w.2.2 +
        4 * ∑ w ∈ B3, windowMutualInfo P w.1 w.2.1 w.2.2 +
        4 * ∑ w ∈ B4, windowMutualInfo P w.1 w.2.1 w.2.2 =
        4 * ∑ k : Fin 2, ∑ w1 : Fin 3, ∑ w0 : Fin 6, windowMutualInfo P k w1 w0 := by
      linarith [hB12, hB34, hBall]
    rw [hsumw, twoGadgetInfo_eq]
    ring
  rw [hlhs_eq, hrhs_eq] at hsum5
  linarith

/-- Lemma 4 of Watson (CCC 2018) (§2.2): any private-coin protocol on `Fin 2 → Fin 3` with
`twoGadgetInfo P < ε / 128` fails to be `(1 / 2 + ε)`-correct for `orTwoThreeEq`. -/
theorem lemma_4 (P : PrivateCoinProtocol (Fin 2 → Fin 3) (Fin 2 → Fin 3) Bool)
    {ε : ℝ} (_hε : 0 < ε) (hinfo : twoGadgetInfo P < ε / 128) :
    ¬ P.toRandCommProtocol.IsCorrect (1 / 2 + ε) orTwoThreeEq := by
  intro hcorr
  rw [RandCommProtocol.isCorrect_iff] at hcorr
  let Sdiff : Finset ((Fin 2 → Fin 3) × (Fin 2 → Fin 3)) :=
    Finset.univ.filter fun p ↦ (p.1 0 = p.2 0) ≠ (p.1 1 = p.2 1)
  let S00 : Finset ((Fin 2 → Fin 3) × (Fin 2 → Fin 3)) :=
    Finset.univ.filter fun p ↦ p.1 0 ≠ p.2 0 ∧ p.1 1 ≠ p.2 1
  have hcardDiff : Sdiff.card = 36 := by decide
  have hcard00 : S00.card = 36 := by decide
  have hDiff_ge : ∀ xy ∈ Sdiff, 1 / 2 + ε ≤ P.acceptProb xy.1 xy.2 := by
    intro xy hxy
    have heval : orTwoThreeEq.eval xy = true := by
      rw [orTwoThreeEq_eval, decide_eq_true_eq]
      simp only [Sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      by_cases h0 : xy.1 0 = xy.2 0
      · exact Or.inl h0
      · refine Or.inr ?_
        by_contra h1
        exact hxy (eq_iff_iff.mpr ⟨fun h ↦ absurd h h0, fun h ↦ absurd h h1⟩)
    have hprob := hcorr xy (by rw [orTwoThreeEq_dom]; exact Set.mem_univ _)
    rw [heval, ← RandCommProtocol.acceptProb_eq, P.toRandCommProtocol_acceptProb] at hprob
    exact hprob
  have h00_le : ∀ xy ∈ S00, P.acceptProb xy.1 xy.2 ≤ 1 / 2 - ε := by
    intro xy hxy
    have heval : orTwoThreeEq.eval xy = false := by
      rw [orTwoThreeEq_eval, decide_eq_false_iff_not]
      simp only [S00, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      push Not
      exact hxy
    have hprob := hcorr xy (by rw [orTwoThreeEq_dom]; exact Set.mem_univ _)
    rw [heval, P.toRandCommProtocol.outputProb_false_eq_one_sub,
      P.toRandCommProtocol_acceptProb] at hprob
    linarith
  have hsumDiff : (36 : ℝ) * (1 / 2 + ε) ≤ ∑ xy ∈ Sdiff, P.acceptProb xy.1 xy.2 := by
    calc (36 : ℝ) * (1 / 2 + ε) = ∑ _ ∈ Sdiff, (1 / 2 + ε) := by
          rw [Finset.sum_const, hcardDiff, nsmul_eq_mul]; norm_num
      _ ≤ ∑ xy ∈ Sdiff, P.acceptProb xy.1 xy.2 := Finset.sum_le_sum hDiff_ge
  have hsum00 : ∑ xy ∈ S00, P.acceptProb xy.1 xy.2 ≤ (36 : ℝ) * (1 / 2 - ε) := by
    calc ∑ xy ∈ S00, P.acceptProb xy.1 xy.2 ≤ ∑ _ ∈ S00, (1 / 2 - ε) :=
          Finset.sum_le_sum h00_le
      _ = (36 : ℝ) * (1 / 2 - ε) := by
          rw [Finset.sum_const, hcard00, nsmul_eq_mul]; norm_num
  have hquant := lemma_4_quantitative P
  linarith

end Papers.lipics_ccc_2018_9

end
end
