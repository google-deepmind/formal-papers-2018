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
public import Papers.lipics_ccc_2018_9.SetIntersectionIC

import all Papers.lipics_ccc_2018_9.Defs
import all Papers.lipics_ccc_2018_9.SetIntersectionIC
import Papers.lipics_ccc_2018_9.GadgetReductions
import Papers.lipics_ccc_2018_9.WhichOneMinimax
import Papers.lipics_ccc_2018_9.WhichOneLemma9
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathrm{WHICH}_\ell$ Bounds and Theorem 3 (§1.3, §4.1)

This module proves Theorem 3 (upper and lower bounds), the `UP ∩ coUP` black-box
corollary of Lemma 10, and concrete non-vacuity witnesses for Thomas Watson's
*Communication Complexity with Small Advantage* (LIPIcs CCC 2018):

1. `theorem_3_upper`, `theorem_3_lower`, `theorem_3`: tight $\Theta(\varepsilon \ell m)$
   randomized communication complexity bounds for
   $\mathrm{WHICH}_\ell \circ \mathrm{UNAMBIG\text{-}INTER}_m^\ell$ at success probability
   $1 / \ell + \varepsilon$ (§1.3, §4.1).
2. `corollary_which2_unambigInter`: black-box reduction from $\mathrm{UNAMBIG\text{-}INTER}_m$ at
   advantage $\varepsilon / 4$ to $\mathrm{WHICH}_2 \circ \mathrm{UNAMBIG\text{-}INTER}_m^2$ at
   advantage $\varepsilon$ (§4.1).
3. Non-vacuity witnesses for `theorem_3`, `lemma_9`, and `lemma_10`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open CommunicationComplexity

namespace Papers.lipics_ccc_2018_9

private def pmfUnifFin (n : ℕ) (hn : 0 < n) : PMF (Fin n) :=
  PMF.ofFintype (fun _ : Fin n ↦ (n : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n))

private lemma pmfUnifFin_apply (n : ℕ) (hn : 0 < n) (i : Fin n) :
    pmfUnifFin n hn i = (n : ℝ≥0∞)⁻¹ := by
  simp [pmfUnifFin]

private lemma composeFun_whichFn_unambigThreeEq_eq (ℓ m : ℕ) (hℓ : 0 < ℓ) :
    composeFun (whichFn ℓ hℓ) (unambigThreeEq m) = whichUnambigThreeEq ℓ m hℓ :=
  PartialCommFun.ext (whichUnambigThreeEq_dom ℓ m hℓ).symm
    (funext fun p ↦ (whichUnambigThreeEq_eval ℓ m hℓ p.1 p.2).symm)

private lemma whichUnambigInter_eq (ℓ m : ℕ) (hℓ : 0 < ℓ) :
    whichUnambigInter ℓ m hℓ = composeFun (whichFn ℓ hℓ) (unambigInter m) := rfl

/-! ### 2. Theorem 3 Upper Bound (§1.3) -/

private def firstS {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : ℕ) (hs : s ≤ n) : List (Fin n) :=
  (List.finRange s).map fun r ↦ σ ⟨r.1, lt_of_lt_of_le r.2 hs⟩

private lemma mem_firstS_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {s : ℕ} (hs : s ≤ n) (i : Fin n) :
    i ∈ firstS σ s hs ↔ (σ.symm i).1 < s := by
  simp only [firstS, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨r, hr⟩
    have h1 : (⟨r.1, lt_of_lt_of_le r.2 hs⟩ : Fin n) = σ.symm i := by
      rw [← hr, Equiv.symm_apply_apply]
    rw [← congrArg Fin.val h1]; exact r.2
  · intro hlt; exact ⟨⟨(σ.symm i).1, hlt⟩, by simp⟩

private lemma card_perm_apply_eq {n : ℕ} (i r₁ r₂ : Fin n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = r₁).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = r₂).card := by
  refine Finset.card_bij (fun σ _ ↦ Equiv.swap r₁ r₂ * σ) ?_ ?_ ?_
  · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    simp [Equiv.Perm.mul_apply, hσ]
  · intro _ _ _ _ h; exact mul_left_cancel h
  · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨Equiv.swap r₁ r₂ * σ, ?_, by simp [← mul_assoc]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hσ,
      Equiv.swap_apply_right]

private lemma card_perm_mem_firstS {n : ℕ} (hn : 0 < n) {s : ℕ} (hs : s ≤ n) (i : Fin n) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ i ∈ firstS σ s hs).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (s : ℝ) / (n : ℝ) := by
  let r₀ : Fin n := ⟨0, hn⟩
  let c : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = r₀).card
  have hfiber : ∀ r : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = r).card = c :=
    fun r ↦ card_perm_apply_eq i r r₀
  have htot : Fintype.card (Equiv.Perm (Fin n)) = n * c := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := (Finset.univ : Finset (Fin n))) (f := fun σ ↦ σ i) (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ] at hpart; rw [hpart]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hinv : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ i ∈ firstS σ s hs).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (σ i).1 < s).card := by
    refine Finset.card_bij (fun σ _ ↦ σ.symm) ?_ ?_ ?_
    · intro σ hσ; simpa [mem_firstS_iff] using hσ
    · intro _ _ _ _ h; exact Equiv.symm_bijective.injective h
    · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact ⟨σ.symm, by simpa [mem_firstS_iff] using hσ, by simp⟩
  have hlt : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (σ i).1 < s).card = s * c := by
    let T : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ r.1 < s
    have hTcard : T.card = s := by
      rw [← Fintype.card_fin s, ← Finset.card_univ]
      refine Finset.card_bij (fun (r : Fin n) hr ↦ (⟨r.1,
          (Finset.mem_filter.mp hr).2⟩ : Fin s)) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun r _ ↦ ⟨⟨r.1, lt_of_lt_of_le r.2 hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩,
          rfl⟩)
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (σ i).1 < s)
      (t := T) (f := fun σ ↦ σ i) fun σ hσ ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hσ
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.2⟩)
    have hsum : ∑ r ∈ T, ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ (σ i).1 < s).filter
        fun σ ↦ σ i = r).card = ∑ _ ∈ T, c := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [← hfiber r]; congr 1; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hr ⊢
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa [h] using hr, h⟩⟩
    rw [hpart, hsum, Finset.sum_const, smul_eq_mul, hTcard]
  have hc_pos : 0 < c := by
    have hcard_pos : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    rw [htot] at hcard_pos; exact Nat.pos_of_mul_pos_left hcard_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  rw [hinv, hlt, htot]; push_cast; field_simp [hn_ne, hc_ne]

/-- **Theorem 3 upper bound** (§1.3): for `ℓ ≥ 2`, `0 ≤ ε`, `1 / ℓ + ε ≤ 1`, and `1 ≤ ε * ℓ * m`,
$\mathrm{R}_{1/\ell + \varepsilon}(\mathrm{WHICH}_\ell \circ \mathrm{UNAMBIG\text{-}INTER}_m^\ell)
\le 6 \varepsilon \ell m$. -/
theorem theorem_3_upper (ℓ m : ℕ) (hℓ : 2 ≤ ℓ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_le : 1 / (ℓ : ℝ) + ε ≤ 1) (hεℓm : 1 ≤ ε * (ℓ : ℝ) * (m : ℝ)) :
    (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) : ℝ) ≤
      6 * ε * (ℓ : ℝ) * (m : ℝ) := by
  classical
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by
    by_contra hle; push Not at hle
    have hle0 : ε * (ℓ : ℝ) * (m : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hε0 (Nat.cast_nonneg ℓ)) hle
    linarith
  have hm_pos : 0 < m := by exact_mod_cast hm_pos_r
  let n : ℕ := ℓ * m
  have hn_pos : 0 < n := Nat.mul_pos (by omega) hm_pos
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_cast : (n : ℝ) = (ℓ : ℝ) * (m : ℝ) := by dsimp only [n]; push_cast; rfl
  have hεn : 1 ≤ ε * (n : ℝ) := by rw [hn_cast]; linarith
  let s : ℕ := min n ⌈2 * ε * (n : ℝ)⌉₊
  have hs_le_n : s ≤ n := min_le_left _ _
  have hs_upper : (s : ℝ) ≤ 3 * ε * (n : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ε * (n : ℝ))
    have hs1 : (s : ℝ) ≤ (⌈2 * ε * (n : ℝ)⌉₊ : ℝ) := by
      exact_mod_cast min_le_right n ⌈2 * ε * (n : ℝ)⌉₊
    linarith [hs1, hceil, hεn]
  let eProd : Fin ℓ × Fin m ≃ Fin n := finProdFinEquiv
  let PubType := Equiv.Perm (Fin n) × Fin ℓ
  have : Nonempty (Fin ℓ) := ⟨⟨0, by omega⟩⟩
  have : Nonempty PubType := ⟨(1, ⟨0, by omega⟩)⟩
  let ePub : Fin (Fintype.card PubType) ≃ PubType := (Fintype.equivFin PubType).symm
  let N : ℕ := Fintype.card PubType
  have hN_pos : 0 < N := Fintype.card_pos
  let treePerm (σ : Equiv.Perm (Fin n)) (g : Fin ℓ) :
      CommTree ((Fin ℓ → Fin m → Bool) × Fin 1) ((Fin ℓ → Fin m → Bool) × Fin 1) (Fin ℓ) :=
    CommTree.ofAliceBits s
      (fun x r ↦ let ij := eProd.symm (σ ⟨r.1, lt_of_lt_of_le r.2 hs_le_n⟩); x.1 ij.1 ij.2)
      fun a ↦ CommTree.ofBobBits s
        (fun y r ↦ let ij := eProd.symm (σ ⟨r.1, lt_of_lt_of_le r.2 hs_le_n⟩); y.1 ij.1 ij.2)
        fun b ↦ CommTree.leaf
          (if h : ∃ r : Fin s, a r = true ∧ b r = true then
            (eProd.symm (σ ⟨(Classical.choose h).1,
              lt_of_lt_of_le (Classical.choose h).2 hs_le_n⟩)).1
          else g)
  have htree_depth : ∀ σ g, (treePerm σ g).depth ≤ 2 * s := fun σ g ↦ by
    dsimp only [treePerm]
    refine (CommTree.depth_ofAliceBits_le (d := s) fun a ↦ ?_).trans (by omega)
    exact (CommTree.depth_ofBobBits_le (d := 0) fun _ ↦ by simp).trans (Nat.add_zero _).le
  have htree_reach : ∀ σ g (x y : Fin ℓ → Fin m → Bool) (rA rB : Fin 1),
      (treePerm σ g).reachLabel (x, rA) (y, rB) =
        let a := fun r : Fin s ↦
          let ij := eProd.symm (σ ⟨r.1, lt_of_lt_of_le r.2 hs_le_n⟩); x ij.1 ij.2
        let b := fun r : Fin s ↦
          let ij := eProd.symm (σ ⟨r.1, lt_of_lt_of_le r.2 hs_le_n⟩); y ij.1 ij.2
        if h : ∃ r : Fin s, a r = true ∧ b r = true then
          (eProd.symm (σ ⟨(Classical.choose h).1,
            lt_of_lt_of_le (Classical.choose h).2 hs_le_n⟩)).1
        else g := fun σ g x y rA rB ↦ by
    simp only [treePerm, CommTree.reachLabel_ofAliceBits, CommTree.reachLabel_ofBobBits,
      CommTree.reachLabel_leaf]
  let P : RandCommProtocol (Fin ℓ → Fin m → Bool) (Fin ℓ → Fin m → Bool) (Fin ℓ) :=
    { nPub := N, nPub_pos := hN_pos, pubDist := pmfUnifFin N hN_pos,
      nAlice := 1, nAlice_pos := Nat.one_pos, aliceDist := PMF.pure 0,
      nBob := 1, nBob_pos := Nat.one_pos, bobDist := PMF.pure 0,
      tree := fun r ↦ treePerm (ePub r).1 (ePub r).2 }
  have hcost : P.worstCaseCost ≤ 2 * s := by
    rw [RandCommProtocol.worstCaseCost_le_iff]; intro r; exact htree_depth (ePub r).1 (ePub r).2
  have hcorr : P.IsCorrect (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) := by
    rw [RandCommProtocol.isCorrect_iff]
    rintro ⟨x, y⟩ hdom
    rw [whichUnambigInter_dom, Set.mem_ofPred_eq] at hdom
    obtain ⟨_, hwhich⟩ := hdom; rw [mem_whichFn_dom_iff (by omega)] at hwhich
    obtain ⟨i₀, hi₀, huniq⟩ := hwhich
    have heval : (whichUnambigInter ℓ m (by omega)).eval (x, y) = i₀ := by
      rw [whichUnambigInter_eval]; exact whichFn_eval_eq (by omega) hi₀ huniq
    dsimp only at hi₀; rw [unambigInter_eval, decide_eq_true_iff] at hi₀
    obtain ⟨j₀, hx₀, hy₀⟩ := hi₀
    have huniq_pair : ∀ (i : Fin ℓ) (j : Fin m), x i j = true ∧ y i j = true → i = i₀ :=
      fun i j hij ↦ huniq i (by
        dsimp only; rw [unambigInter_eval, decide_eq_true_iff]; exact ⟨j, hij⟩)
    rw [heval, P.outputProb_eq_sum]
    have hsum_eq :
        (∑ r : Fin P.nPub, ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
          if (P.tree r).reachLabel (x, rA) (y, rB) = i₀ then
            (P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal
          else 0) =
        (N : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ∑ g : Fin ℓ,
          if (treePerm σ g).reachLabel (x, 0) (y, 0) = i₀ then (1 : ℝ) else 0 := by
      have hr_eq : ∀ r : Fin P.nPub,
          (∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
            if (P.tree r).reachLabel (x, rA) (y, rB) = i₀ then
              (P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal
            else 0) =
          (N : ℝ)⁻¹ * if (treePerm (ePub r).1 (ePub r).2).reachLabel (x, 0) (y, 0) = i₀ then 1
            else 0 := fun r ↦ by
        simp only [P, Fin.sum_univ_one, PMF.pure_apply_self, ENNReal.toReal_one, mul_one,
          pmfUnifFin_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        split_ifs <;> ring
      simp_rw [hr_eq, ← Finset.mul_sum]; congr 1
      rw [Equiv.sum_comp ePub fun sg : PubType ↦
        if (treePerm sg.1 sg.2).reachLabel (x, 0) (y, 0) = i₀ then (1 : ℝ) else 0,
        Fintype.sum_prod_type]
    rw [hsum_eq]
    have hperm_ge : ∀ σ : Equiv.Perm (Fin n),
        (if eProd (i₀, j₀) ∈ firstS σ s hs_le_n then (ℓ : ℝ) else 1) ≤
          ∑ g : Fin ℓ, if (treePerm σ g).reachLabel (x, 0) (y, 0) = i₀ then (1 : ℝ) else 0 := by
      intro σ
      by_cases hhit : eProd (i₀, j₀) ∈ firstS σ s hs_le_n
      · simp only [hhit, ↓reduceIte]
        have hex_r : ∃ r : Fin s,
            (let ij := eProd.symm (σ ⟨r.1, lt_of_lt_of_le r.2 hs_le_n⟩);
              x ij.1 ij.2 = true ∧ y ij.1 ij.2 = true) := by
          simp only [firstS, List.mem_map, List.mem_finRange, true_and] at hhit
          obtain ⟨r, hr⟩ := hhit; refine ⟨r, ?_⟩
          have hij : eProd.symm (σ ⟨r.1, lt_of_lt_of_le r.2 hs_le_n⟩) = (i₀, j₀) := by
            rw [hr, Equiv.symm_apply_apply]
          simp [hij, hx₀, hy₀]
        have hall_g : ∀ g : Fin ℓ, (treePerm σ g).reachLabel (x, 0) (y, 0) = i₀ := fun g ↦ by
          rw [htree_reach]; dsimp only; split_ifs with h
          · exact huniq_pair _ _ (Classical.choose_spec h)
          · exact absurd hex_r h
        simp [hall_g]
      · simp only [hhit, ↓reduceIte]
        have hgi₀ : (treePerm σ i₀).reachLabel (x, 0) (y, 0) = i₀ := by
          rw [htree_reach]; dsimp only; split_ifs with hex
          · exact huniq_pair _ _ (Classical.choose_spec hex)
          · rfl
        have hsum_ge := Finset.single_le_sum (f := fun g : Fin ℓ ↦
          if (treePerm σ g).reachLabel (x, 0) (y, 0) = i₀ then (1 : ℝ) else 0)
          (fun g _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ i₀)
        simpa [hgi₀] using hsum_ge
    let S := Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      eProd (i₀, j₀) ∈ firstS σ s hs_le_n
    have hsum_perm_ge :
        (S.card : ℝ) * (ℓ : ℝ) + ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) - (S.card : ℝ)) ≤
          ∑ σ : Equiv.Perm (Fin n), ∑ g : Fin ℓ,
            if (treePerm σ g).reachLabel (x, 0) (y, 0) = i₀ then (1 : ℝ) else 0 := by
      have h1 : ∑ σ : Equiv.Perm (Fin n),
          (if eProd (i₀, j₀) ∈ firstS σ s hs_le_n then (ℓ : ℝ) else 1) =
          (S.card : ℝ) * (ℓ : ℝ) + ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) - (S.card : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun σ ↦ eProd (i₀, j₀) ∈ firstS σ s hs_le_n)]
        have hS1 : (∑ σ ∈ Finset.univ.filter (fun σ ↦ eProd (i₀, j₀) ∈ firstS σ s hs_le_n),
            if eProd (i₀, j₀) ∈ firstS σ s hs_le_n then (ℓ : ℝ) else 1) =
              (S.card : ℝ) * (ℓ : ℝ) := by
          have hc : ∀ σ ∈ Finset.univ.filter (fun σ ↦ eProd (i₀, j₀) ∈ firstS σ s hs_le_n),
              (if eProd (i₀, j₀) ∈ firstS σ s hs_le_n then (ℓ : ℝ) else 1) = (ℓ : ℝ) :=
                fun σ hσ ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ; simp [hσ]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
        have hS2 : (∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ eProd (i₀, j₀) ∈ firstS σ s hs_le_n),
            if eProd (i₀, j₀) ∈ firstS σ s hs_le_n then (ℓ : ℝ) else 1) =
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) - (S.card : ℝ) := by
          have hc : ∀ σ ∈ Finset.univ.filter (fun σ ↦ ¬ eProd (i₀, j₀) ∈ firstS σ s hs_le_n),
              (if eProd (i₀, j₀) ∈ firstS σ s hs_le_n then (ℓ : ℝ) else 1) = 1 := fun σ hσ ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ; simp [hσ]
          have hcard_c : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
              ¬ eProd (i₀, j₀) ∈ firstS σ s hs_le_n).card =
              Fintype.card (Equiv.Perm (Fin n)) - S.card := by
            have hc' : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
                ¬ eProd (i₀, j₀) ∈ firstS σ s hs_le_n) = Sᶜ := by ext σ; simp [S]
            rw [hc', Finset.card_compl]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_c,
            Nat.cast_sub (Finset.card_le_univ S)]
        rw [hS1, hS2]
      rw [← h1]
      exact Finset.sum_le_sum fun σ _ ↦ hperm_ge σ
    have hcard_eq := card_perm_mem_firstS hn_pos hs_le_n (eProd (i₀, j₀))
    have hN_eq : (N : ℝ) = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (ℓ : ℝ) := by
      dsimp only [N, PubType]; rw [Fintype.card_prod, Fintype.card_fin]; push_cast; rfl
    have hprob_ge : (1 : ℝ) / (ℓ : ℝ) + (1 - 1 / (ℓ : ℝ)) * ((s : ℝ) / (n : ℝ)) ≤
        (N : ℝ)⁻¹ * ((S.card : ℝ) * (ℓ : ℝ) +
          ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) - (S.card : ℝ))) := by
      set M : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
      set K : ℝ := (S.card : ℝ)
      have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
      have hK_eq : K / M = (s : ℝ) / (n : ℝ) := hcard_eq
      have hN_ne' : M * (ℓ : ℝ) ≠ 0 := mul_ne_zero hM_pos.ne' hℓ_pos.ne'
      rw [hN_eq, ← hK_eq]; field_simp [hN_ne', hM_pos.ne', hℓ_pos.ne']; ring_nf; rfl
    have hε_bound : 1 / (ℓ : ℝ) + ε ≤ 1 / (ℓ : ℝ) + (1 - 1 / (ℓ : ℝ)) * ((s : ℝ) / (n : ℝ)) := by
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
      have h1m_ge : (1 / 2 : ℝ) ≤ 1 - 1 / (ℓ : ℝ) := by
        have hinv : 1 / (ℓ : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hℓ_pos (by norm_num : (0 : ℝ) < 2)]
          exact_mod_cast (by omega : 1 * 2 ≤ 1 * ℓ)
        linarith
      by_cases hnc : n ≤ ⌈2 * ε * (n : ℝ)⌉₊
      · have hs_eq : s = n := min_eq_left hnc
        rw [hs_eq, div_self hn_pos_r.ne', mul_one]; linarith
      · push Not at hnc
        have hs_eq : s = ⌈2 * ε * (n : ℝ)⌉₊ := min_eq_right hnc.le
        have hceil : 2 * ε ≤ (s : ℝ) / (n : ℝ) := by
          rw [hs_eq, le_div_iff₀ hn_pos_r]; exact Nat.le_ceil _
        have hmul : (1 / 2 : ℝ) * (2 * ε) ≤ (1 - 1 / (ℓ : ℝ)) * ((s : ℝ) / (n : ℝ)) := by
          nlinarith [mul_nonneg hε0 (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
    have hmul_le := mul_le_mul_of_nonneg_left hsum_perm_ge (by positivity : 0 ≤ (N : ℝ)⁻¹)
    linarith
  have hcc : (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) : ℝ) ≤ (2 * s : ℕ) := by
    exact_mod_cast (randCC_le_of_isCorrect P hcorr).trans hcost
  calc (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) : ℝ)
      ≤ 2 * (s : ℝ) := by exact_mod_cast hcc
    _ ≤ 2 * (3 * ε * (n : ℝ)) := by gcongr
    _ = 6 * ε * (ℓ : ℝ) * (m : ℝ) := by rw [hn_cast]; ring

/-! ### 3. Theorem 3 Lower Bound and Main Theorem (§1.3, §4.1) -/

/-- **Theorem 3 lower bound** (§4.1): for `ℓ ≥ 2`, `m ≥ 1`, `0 ≤ ε`, and `1 / ℓ + ε ≤ 1`,
$\frac{1}{480} \varepsilon \ell m \le
\mathrm{R}_{1/\ell +
  \varepsilon}(\mathrm{WHICH}_\ell \circ \mathrm{UNAMBIG\text{-}INTER}_m^\ell)$. -/
theorem theorem_3_lower (ℓ m : ℕ) (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_le : 1 / (ℓ : ℝ) + ε ≤ 1) :
    (1 / 480 : ℝ) * ε * (ℓ : ℝ) * (m : ℝ) ≤
      (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) : ℝ) := by
  by_cases hε_zero : ε = 0
  · subst hε_zero; simp
  · have hε_pos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε_zero)
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    have hε_lt_1 : ε ≤ 1 := by
      have hinv : (0 : ℝ) ≤ 1 / (ℓ : ℝ) := by positivity
      linarith
    by_cases hm3 : 3 ≤ m
    · have hm_div_pos : 0 < m / 3 := by omega
      have hbm := braverman_moitra_unambigThreeEq_ic (m / 3) hm_div_pos (ε := ε / 2)
        (by linarith) (by linarith)
      have hmix_eq : unambigThreeEqBalancedDist (m / 3) hm_div_pos =
          pmfMixHalf (unambigThreeEqZeroDist (m / 3))
            (unambigThreeEqOneDist (m / 3) hm_div_pos) := rfl
      rw [hmix_eq] at hbm
      have hl9 := lemma_9 (unambigThreeEq (m / 3)) (unambigThreeEqZeroDist (m / 3))
        (unambigThreeEqOneDist (m / 3) hm_div_pos) (unambigThreeEqZeroDist_support (m / 3))
        (unambigThreeEqOneDist_support (m / 3) hm_div_pos) ℓ (by omega) hε0 hε_le
      have hred := randCC_whichUnambigThreeEq_le_whichUnambigInter ℓ m (by omega)
        (p := 1 / (ℓ : ℝ) + ε)
      have hred_r : (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigThreeEq ℓ (m / 3) (by omega)) : ℝ) ≤
          (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) : ℝ) := by
        exact_mod_cast hred
      have hl9' : (1 / 4 : ℝ) * (ε / 2) * ((m / 3 : ℕ) : ℝ) ≤
          (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) : ℝ) / (ℓ : ℝ) := by
        rw [composeFun_whichFn_unambigThreeEq_eq ℓ (m / 3) (by omega)] at hl9
        have hdiv : (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigThreeEq ℓ (m / 3) (by omega)) : ℝ) /
            (ℓ : ℝ) ≤
            (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) : ℝ) / (ℓ : ℝ) :=
          div_le_div_of_nonneg_right hred_r hℓ_pos.le
        linarith
      rw [le_div_iff₀ hℓ_pos] at hl9'
      have hm_le_5 : (m : ℝ) ≤ 5 * ((m / 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m ≤ 5 * (m / 3))
      have h40 : (1 / 40 : ℝ) * ε * (ℓ : ℝ) * (m : ℝ) ≤
          (1 / 4 : ℝ) * (ε / 2) * ((m / 3 : ℕ) : ℝ) * (ℓ : ℝ) := by
        nlinarith [mul_nonneg hε0 hℓ_pos.le]
      have h480 : (1 / 480 : ℝ) * ε * (ℓ : ℝ) * (m : ℝ) ≤
          (1 / 40 : ℝ) * ε * (ℓ : ℝ) * (m : ℝ) := by
        nlinarith [mul_nonneg (mul_nonneg hε0 hℓ_pos.le) (Nat.cast_nonneg m)]
      linarith [h480]
    · have hpos := randCC_whichUnambigInter_pos ℓ m hℓ hm hε_pos hε_le
      have hpos_r : (1 : ℝ) ≤
          (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) : ℝ) := by
        exact_mod_cast hpos
      by_cases hℓ3 : 3 ≤ ℓ
      · have hlb := randCC_unambigThreeEq_lower (ℓ / 3) (ε := ε / 4) (by linarith) (by linarith)
        have hred1 : (randCC (1 / 2 + ε / 4) (unambigThreeEq (ℓ / 3)) : ℝ) ≤
            (randCC (1 / 2 + ε / 4) (unambigInter ℓ) : ℝ) := by
          exact_mod_cast randCC_unambigThreeEq_le_unambigInter ℓ (p := 1 / 2 + ε / 4)
        have hred2 : (randCC (1 / 2 + ε / 4) (unambigInter ℓ) : ℝ) ≤
            (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) : ℝ) + 2 := by
          exact_mod_cast randCC_unambigInter_le_whichUnambigInter_add_two ℓ m hℓ hm hε0 hε_le
        have hℓ_le_5 : (ℓ : ℝ) ≤ 5 * ((ℓ / 3 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : ℓ ≤ 5 * (ℓ / 3))
        have hm_le_2 : (m : ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
        have h3C : (1 / 16 : ℝ) * ε * ((ℓ / 3 : ℕ) : ℝ) ≤
            3 * (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) : ℝ) := by linarith
        have h240 : (1 / 240 : ℝ) * ε * (ℓ : ℝ) ≤
            (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) : ℝ) := by
          nlinarith [h3C]
        nlinarith [mul_nonneg hε0 hℓ_pos.le]
      · have hℓ2 : ℓ = 2 := by omega
        subst hℓ2
        have hε_half : ε ≤ 1 / 2 := by norm_num at hε_le; linarith
        have hm_le_2 : (m : ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
        have hprod_le : ε * (2 : ℝ) * (m : ℝ) ≤ 2 := by nlinarith [hε_half]
        nlinarith

/-- **Theorem 3** (§1.3, §4.1): tight randomized communication complexity bounds
$\frac{1}{480} \varepsilon \ell m \le
\mathrm{R}_{1/\ell + \varepsilon}(\mathrm{WHICH}_\ell \circ \mathrm{UNAMBIG\text{-}INTER}_m^\ell)
\le 6 \varepsilon \ell m$. -/
theorem theorem_3 (ℓ m : ℕ) (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_le : 1 / (ℓ : ℝ) + ε ≤ 1) (hεℓm : 1 ≤ ε * (ℓ : ℝ) * (m : ℝ)) :
    (1 / 480 : ℝ) * ε * (ℓ : ℝ) * (m : ℝ) ≤
      (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) : ℝ) ∧
    (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) : ℝ) ≤
      6 * ε * (ℓ : ℝ) * (m : ℝ) :=
  ⟨theorem_3_lower ℓ m hℓ hm hε0 hε_le, theorem_3_upper ℓ m hℓ hε0 hε_le hεℓm⟩

/-! ### 4. `UP ∩ coUP` Black-Box Corollary (§4.1) -/

/-- Black-box reduction corollary of Lemma 10 (§4.1, remark on $\mathrm{UP} \cap \mathrm{coUP}$):
$\mathrm{R}_{1/2 + \varepsilon/4}(\mathrm{UNAMBIG\text{-}INTER}_m) \le
\mathrm{R}_{1/2 + \varepsilon}(\mathrm{WHICH}_2 \circ \mathrm{UNAMBIG\text{-}INTER}_m^2)$. -/
theorem corollary_which2_unambigInter (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε_le : ε ≤ 1 / 2) :
    randCC (1 / 2 + ε / 4) (unambigInter m) ≤
      randCC (1 / 2 + ε) (whichUnambigInter 2 m (by omega)) := by
  rw [whichUnambigInter_eq 2 m (by omega)]
  exact lemma_10_two (unambigInter m) hε0 hε_le

/-! ### 5. Non-vacuity Witnesses -/

/-- Non-vacuity witness for `theorem_3` with concrete parameters `ℓ = 2`, `m = 4`, `ε = 1 / 4`. -/
theorem theorem_3_nonvacuity_witness :
    (1 / 480 : ℝ) * (1 / 4 : ℝ) * (2 : ℝ) * (4 : ℝ) ≤
      (randCC (3 / 4) (whichUnambigInter 2 4 (by omega)) : ℝ) ∧
    (randCC (3 / 4) (whichUnambigInter 2 4 (by omega)) : ℝ) ≤
      6 * (1 / 4 : ℝ) * (2 : ℝ) * (4 : ℝ) := by
  have h := theorem_3 2 4 (by omega) (by omega) (ε := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h ⊢
  exact h

/-- Non-vacuity witness for `lemma_9` on `unambigThreeEq 2` with `ℓ = 2` and `ε = 1 / 4`. -/
theorem lemma_9_nonvacuity_witness :
    (∀ xy, unambigThreeEqZeroDist 2 xy ≠ 0 →
      xy ∈ (unambigThreeEq 2).dom ∧ (unambigThreeEq 2).eval xy = false) ∧
    (∀ xy, unambigThreeEqOneDist 2 (by omega) xy ≠ 0 →
      xy ∈ (unambigThreeEq 2).dom ∧ (unambigThreeEq 2).eval xy = true) ∧
    distInfoComplexity (5 / 8)
        (pmfMixHalf (unambigThreeEqZeroDist 2) (unambigThreeEqOneDist 2 (by omega)))
        (unambigThreeEqZeroDist 2) (unambigThreeEq 2) ≤
      (randCC (3 / 4) (composeFun (whichFn 2 (by omega)) (unambigThreeEq 2)) : ℝ) / (2 : ℝ) := by
  refine ⟨unambigThreeEqZeroDist_support 2, unambigThreeEqOneDist_support 2 (by omega), ?_⟩
  have h := lemma_9 (unambigThreeEq 2) (unambigThreeEqZeroDist 2)
    (unambigThreeEqOneDist 2 (by omega)) (unambigThreeEqZeroDist_support 2)
    (unambigThreeEqOneDist_support 2 (by omega)) 2 (by omega) (ε := 1 / 4) (by norm_num)
    (by norm_num)
  norm_num at h ⊢
  exact h

/-- Non-vacuity witness for `lemma_10` / `lemma_10_two` on `unambigInter 3` with `ℓ = 2` and
`ε = 1 / 4`. -/
theorem lemma_10_nonvacuity_witness :
    randCC (9 / 16) (unambigInter 3) ≤
      randCC (3 / 4) (composeFun (whichFn 2 (by omega)) (unambigInter 3)) := by
  have h := corollary_which2_unambigInter 3 (ε := 1 / 4) (by norm_num) (by norm_num)
  rw [whichUnambigInter_eq 2 3 (by omega)] at h
  norm_num at h ⊢
  exact h

end Papers.lipics_ccc_2018_9

end
end
