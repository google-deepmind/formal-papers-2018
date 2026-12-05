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
import all Papers.lipics_ccc_2018_9.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gadget Reductions and Small-Case Communication Bounds (§1.4)

This module formalizes the gadget reductions and small-case communication complexity bounds of
Section 1.4 of Thomas Watson's *Communication Complexity with Small Advantage* (LIPIcs CCC 2018):

- Protocol pullback (`randCC_le_of_reduction`).
- Trit-to-bit reductions (`randCC_tribesThreeEq_le_tribes`,
  `randCC_whichUnambigThreeEq_le_whichUnambigInter`, `randCC_unambigThreeEq_le_unambigInter`).
- Unambiguous intersection to Tribes (`randCC_unambigInter_le_tribes`).
- Positivity bounds (`randCC_tribes_pos`, `randCC_whichUnambigInter_pos`).
- The verification reduction (`randCC_unambigInter_le_whichUnambigInter_add_two`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open CommunicationComplexity

namespace Papers.lipics_ccc_2018_9

private lemma sum_pmf_coe_one {α : Type*} [Fintype α] (P : PMF α) : ∑ a : α, P a = 1 := by
  have hts : (∑' a : α, P a) = ∑ a : α, P a :=
    tsum_eq_sum fun a ha ↦ absurd (Finset.mem_univ a) ha
  rw [← hts, PMF.tsum_coe]

private def RandCommProtocol.pullback {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    (P : RandCommProtocol X₂ Y₂ Z₂) (fA : X₁ → X₂) (fB : Y₁ → Y₂) (post : Z₂ → Z₁) :
    RandCommProtocol X₁ Y₁ Z₁ where
  nPub := P.nPub; nPub_pos := P.nPub_pos; pubDist := P.pubDist
  nAlice := P.nAlice; nAlice_pos := P.nAlice_pos; aliceDist := P.aliceDist
  nBob := P.nBob; nBob_pos := P.nBob_pos; bobDist := P.bobDist
  tree := fun r ↦
    ((P.tree r).restrict (fun p ↦ (fA p.1, p.2)) (fun q ↦ (fB q.1, q.2))).mapLeaves post

private lemma RandCommProtocol.pullback_worstCaseCost {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    (P : RandCommProtocol X₂ Y₂ Z₂) (fA : X₁ → X₂) (fB : Y₁ → Y₂) (post : Z₂ → Z₁) :
    (P.pullback fA fB post).worstCaseCost = P.worstCaseCost := by
  refine le_antisymm ?_ ?_
  · rw [RandCommProtocol.worstCaseCost_le_iff]; intro r
    simpa [RandCommProtocol.pullback] using P.depth_le_worstCaseCost r
  · rw [RandCommProtocol.worstCaseCost_le_iff]; intro r
    simpa [RandCommProtocol.pullback] using (P.pullback fA fB post).depth_le_worstCaseCost r

private lemma RandCommProtocol.outputProb_le_pullback {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    (P : RandCommProtocol X₂ Y₂ Z₂) (fA : X₁ → X₂) (fB : Y₁ → Y₂) (post : Z₂ → Z₁)
    (x : X₁) (y : Y₁) (z₂ : Z₂) :
    P.outputProb (fA x) (fB y) z₂ ≤ (P.pullback fA fB post).outputProb x y (post z₂) := by
  classical
  rw [RandCommProtocol.outputProb_eq_sum, RandCommProtocol.outputProb_eq_sum]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun rA _ ↦ Finset.sum_le_sum fun rB _ ↦ ?_
  simp only [RandCommProtocol.pullback, CommTree.reachLabel_mapLeaves, CommTree.reachLabel_restrict]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (congrArg post h1) h2
  · positivity
  · exact le_rfl

/-- Randomized communication complexity is monotone under local input reductions `(fA, fB)` with
output post-processing `post`. -/
theorem randCC_le_of_reduction {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Finite X₂] [Finite Y₂] [Nonempty Z₁] [Nonempty Z₂]
    {F₁ : PartialCommFun X₁ Y₁ Z₁} {F₂ : PartialCommFun X₂ Y₂ Z₂} {p : ℝ}
    (fA : X₁ → X₂) (fB : Y₁ → Y₂) (post : Z₂ → Z₁)
    (hdom : ∀ xy ∈ F₁.dom, (fA xy.1, fB xy.2) ∈ F₂.dom)
    (heval : ∀ xy ∈ F₁.dom, post (F₂.eval (fA xy.1, fB xy.2)) = F₁.eval xy) :
    randCC p F₁ ≤ randCC p F₂ := by
  by_cases hp : p ≤ 1
  · obtain ⟨P₀, hP₀⟩ := exists_correct_protocol_of_finite F₂ hp
    have hne : {c : ℕ | ∃ P : RandCommProtocol X₂ Y₂ Z₂,
        P.IsCorrect p F₂ ∧ P.worstCaseCost ≤ c}.Nonempty :=
      ⟨P₀.worstCaseCost, P₀, hP₀, le_rfl⟩
    obtain ⟨P, hP, hle⟩ := Nat.sInf_mem hne
    have hP' : (P.pullback fA fB post).IsCorrect p F₁ := fun xy hxy ↦ by
      rw [← heval xy hxy]
      exact (hP (fA xy.1, fB xy.2) (hdom xy hxy)).trans
        (P.outputProb_le_pullback fA fB post xy.1 xy.2 _)
    exact (randCC_le_of_isCorrect (P.pullback fA fB post) hP').trans
      (by rwa [P.pullback_worstCaseCost])
  · push Not at hp
    by_cases hF₁ : F₁.dom.Nonempty
    · obtain ⟨xy, hxy⟩ := hF₁
      have hemp : {c : ℕ | ∃ P : RandCommProtocol X₁ Y₁ Z₁,
          P.IsCorrect p F₁ ∧ P.worstCaseCost ≤ c} = ∅ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro P hP _; linarith [hP xy hxy, P.outputProb_le_one xy.1 xy.2 (F₁.eval xy)]
      have h0 : randCC p F₁ = 0 := by
        change sInf {c : ℕ | ∃ P : RandCommProtocol X₁ Y₁ Z₁,
          P.IsCorrect p F₁ ∧ P.worstCaseCost ≤ c} = 0
        rw [hemp]; exact Nat.sInf_empty
      rw [h0]; exact Nat.zero_le _
    · rw [Set.not_nonempty_iff_eq_empty] at hF₁
      obtain ⟨z₁⟩ := ‹Nonempty Z₁›
      let P₀ : RandCommProtocol X₁ Y₁ Z₁ := RandCommProtocol.ofCommTree (.leaf z₁)
      have hP₀ : P₀.IsCorrect p F₁ := fun xy hxy ↦ by simp [hF₁] at hxy
      have h0 : randCC p F₁ ≤ 0 := by
        simpa [P₀, RandCommProtocol.ofCommTree_worstCaseCost] using
          randCC_le_of_isCorrect P₀ hP₀
      omega

private def tritBlockEnc (m : ℕ) (x : Fin (m / 3) → Fin 3) : Fin m → Bool :=
  fun k ↦ if hk : k.1 / 3 < m / 3 then decide (k.1 % 3 = (x ⟨k.1 / 3, hk⟩).1) else false

private lemma tritBlockEnc_and_card (m : ℕ) (x y : Fin (m / 3) → Fin 3) :
    (Finset.univ.filter fun k : Fin m ↦
        (tritBlockEnc m x k && tritBlockEnc m y k) = true).card =
      (Finset.univ.filter fun j : Fin (m / 3) ↦ decide (x j = y j) = true).card := by
  refine Finset.card_bij
    (fun (k : Fin m) (hk : k ∈ Finset.univ.filter fun k : Fin m ↦
      (tritBlockEnc m x k && tritBlockEnc m y k) = true) ↦
      (⟨k.1 / 3, by
        have h := (Finset.mem_filter.mp hk).2
        simp only [tritBlockEnc, Bool.and_eq_true] at h
        by_contra hlt; simp [hlt] at h⟩ : Fin (m / 3)))
    ?_ ?_ ?_
  · intro k hk
    have h := (Finset.mem_filter.mp hk).2; simp only [tritBlockEnc, Bool.and_eq_true] at h
    have hlt : k.1 / 3 < m / 3 := by by_contra h'; simp [h'] at h
    simp only [hlt, ↓reduceDIte, decide_eq_true_eq] at h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact Fin.ext (h.1.symm.trans h.2)
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
    simp only [tritBlockEnc, Bool.and_eq_true] at h1 h2
    have hlt1 : k₁.1 / 3 < m / 3 := by by_contra h'; simp [h'] at h1
    have hlt2 : k₂.1 / 3 < m / 3 := by by_contra h'; simp [h'] at h2
    simp only [hlt1, hlt2, ↓reduceDIte, decide_eq_true_eq] at h1 h2
    have hdiv : k₁.1 / 3 = k₂.1 / 3 := congrArg Fin.val heq
    have hmod : k₁.1 % 3 = k₂.1 % 3 := by
      rw [h1.1, h2.1]; exact congrArg (fun j ↦ (x j).1) heq
    exact Fin.ext (by omega)
  · intro j hj
    have heq : x j = y j := by simpa using (Finset.mem_filter.mp hj).2
    let k : Fin m := ⟨3 * j.1 + (x j).1, by have := j.2; have := (x j).2; omega⟩
    have hdiv : k.1 / 3 = j.1 := by dsimp only [k]; have := (x j).2; omega
    have hmod : k.1 % 3 = (x j).1 := by dsimp only [k]; have := (x j).2; omega
    refine ⟨k, ?_, Fin.ext hdiv⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tritBlockEnc, Bool.and_eq_true]
    have hlt : k.1 / 3 < m / 3 := hdiv ▸ j.2
    have hj' : (⟨k.1 / 3, hlt⟩ : Fin (m / 3)) = j := Fin.ext hdiv
    simp [hlt, hj', hmod, heq]

private lemma tritBlockEnc_exists_iff (m : ℕ) (x y : Fin (m / 3) → Fin 3) :
    (∃ k : Fin m, tritBlockEnc m x k = true ∧ tritBlockEnc m y k = true) ↔
      (∃ j : Fin (m / 3), x j = y j) := by
  have hc := tritBlockEnc_and_card m x y
  have h1 : (∃ k : Fin m, tritBlockEnc m x k = true ∧ tritBlockEnc m y k = true) ↔
      0 < (Finset.univ.filter fun k : Fin m ↦
        (tritBlockEnc m x k && tritBlockEnc m y k) = true).card := by
    rw [Finset.card_pos, Finset.filter_nonempty_iff]; simp [Bool.and_eq_true]
  have h2 : (∃ j : Fin (m / 3), x j = y j) ↔
      0 < (Finset.univ.filter fun j : Fin (m / 3) ↦ decide (x j = y j) = true).card := by
    rw [Finset.card_pos, Finset.filter_nonempty_iff]; simp
  rw [h1, hc, ← h2]

/-- Gadget reduction from `tribesThreeEq ℓ (m / 3)` to `tribes ℓ m` (§1.4). -/
theorem randCC_tribesThreeEq_le_tribes (ℓ m : ℕ) {p : ℝ} :
    randCC p (tribesThreeEq ℓ (m / 3)) ≤ randCC p (tribes ℓ m) :=
  randCC_le_of_reduction (fun x i ↦ tritBlockEnc m (x i)) (fun y i ↦ tritBlockEnc m (y i)) id
    (fun _ _ ↦ by simp [tribes_dom])
    (fun ⟨x, y⟩ _ ↦ by simp only [id_eq, tribes_eval, tribesThreeEq_eval, tritBlockEnc_exists_iff])

/-- Gadget reduction from `whichUnambigThreeEq ℓ (m / 3)` to `whichUnambigInter ℓ m` (§1.4). -/
theorem randCC_whichUnambigThreeEq_le_whichUnambigInter (ℓ m : ℕ) (hℓ : 0 < ℓ) {p : ℝ} :
    randCC p (whichUnambigThreeEq ℓ (m / 3) hℓ) ≤ randCC p (whichUnambigInter ℓ m hℓ) := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  refine randCC_le_of_reduction (fun x i ↦ tritBlockEnc m (x i)) (fun y i ↦ tritBlockEnc m (y i))
    id ?_ ?_
  · rintro ⟨x, y⟩ ⟨hrows, hwhich⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := hrows i; rw [unambigThreeEq_dom, Set.mem_ofPred_eq] at hi
      rw [unambigInter_dom, Set.mem_ofPred_eq, tritBlockEnc_and_card]; exact hi
    · have heq : (fun i : Fin ℓ ↦
          (unambigInter m).eval (tritBlockEnc m (x i), tritBlockEnc m (y i))) =
          (fun i : Fin ℓ ↦ (unambigThreeEq (m / 3)).eval (x i, y i)) :=
        funext fun i ↦ by simp [unambigInter_eval, unambigThreeEq_eval, tritBlockEnc_exists_iff]
      rwa [heq]
  · rintro ⟨x, y⟩ _
    simp only [id_eq, whichUnambigInter_eval, whichUnambigThreeEq_eval]
    exact congrArg (whichFn ℓ hℓ).eval <| funext fun i ↦ by
      simp [unambigInter_eval, unambigThreeEq_eval, tritBlockEnc_exists_iff]

/-- Gadget reduction from `unambigThreeEq (m / 3)` to `unambigInter m` (§1.4). -/
theorem randCC_unambigThreeEq_le_unambigInter (m : ℕ) {p : ℝ} :
    randCC p (unambigThreeEq (m / 3)) ≤ randCC p (unambigInter m) :=
  randCC_le_of_reduction (tritBlockEnc m) (tritBlockEnc m) id
    (fun ⟨x, y⟩ hxy ↦ by
      rw [unambigThreeEq_dom, Set.mem_ofPred_eq] at hxy
      rw [unambigInter_dom, Set.mem_ofPred_eq, tritBlockEnc_and_card]; exact hxy)
    (fun ⟨x, y⟩ _ ↦ by simp [unambigInter_eval, unambigThreeEq_eval, tritBlockEnc_exists_iff])

/-- Reduction from `unambigInter ℓ` to `tribes ℓ m` for `m ≥ 2` (§1.4). -/
theorem randCC_unambigInter_le_tribes (ℓ m : ℕ) (hm : 2 ≤ m) {p : ℝ} :
    randCC p (unambigInter ℓ) ≤ randCC p (tribes ℓ m) := by
  let fA : (Fin ℓ → Bool) → (Fin ℓ → Fin m → Bool) := fun x i j ↦
    if j.1 = 0 then true else if j.1 = 1 then !x i else false
  let fB : (Fin ℓ → Bool) → (Fin ℓ → Fin m → Bool) := fun y i j ↦
    if j.1 = 0 then !y i else if j.1 = 1 then true else false
  refine randCC_le_of_reduction fA fB Bool.not (fun _ _ ↦ by simp [tribes_dom]) ?_
  rintro ⟨x, y⟩ _
  rw [tribes_eval, unambigInter_eval]
  have hrow : ∀ i : Fin ℓ,
      (∃ j : Fin m, fA x i j = true ∧ fB y i j = true) ↔ ¬ (x i = true ∧ y i = true) := by
    intro i; constructor
    · rintro ⟨j, hjA, hjB⟩ ⟨hx, hy⟩
      dsimp only [fA, fB] at hjA hjB; split_ifs at hjA hjB <;> simp_all
    · intro hnot; cases hx : x i
      · exact ⟨⟨1, by omega⟩, by simp [fA, hx], by simp [fB]⟩
      · have hy : y i = false := by cases hy' : y i <;> simp_all
        exact ⟨⟨0, by omega⟩, by simp [fA], by simp [fB, hy]⟩
  simp only [hrow]
  by_cases hex : ∃ i : Fin ℓ, x i = true ∧ y i = true
  · simp [hex]
  · have hall : ∀ i : Fin ℓ, ¬ (x i = true ∧ y i = true) := fun i hi ↦ hex ⟨i, hi⟩
    simp [hall]

private lemma outputProb_eq_of_worstCaseCost_zero {X Y Z : Type*}
    (P : RandCommProtocol X Y Z) (h0 : P.worstCaseCost = 0)
    (x₁ x₂ : X) (y₁ y₂ : Y) (z : Z) :
    P.outputProb x₁ y₁ z = P.outputProb x₂ y₂ z := by
  classical
  rw [RandCommProtocol.outputProb_eq_sum, RandCommProtocol.outputProb_eq_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun rA _ ↦
    Finset.sum_congr rfl fun rB _ ↦ ?_
  have hd : (P.tree r).depth = 0 := Nat.le_zero.mp (h0 ▸ P.depth_le_worstCaseCost r)
  cases htr : P.tree r with
  | leaf l => simp only [CommTree.reachLabel_leaf]; rfl
  | alice _ _ _ => simp [htr] at hd
  | bob _ _ _ => simp [htr] at hd

/-- Any protocol with non-trivial advantage `1 / 2 + ε` for `tribes ℓ m` (`ℓ, m > 0`) communicates
at least 1 bit. -/
theorem randCC_tribes_pos (ℓ m : ℕ) (hℓ : 0 < ℓ) (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) :
    1 ≤ randCC (1 / 2 + ε) (tribes ℓ m) := by
  have hreal : (1 : ℝ) ≤ (randCC (1 / 2 + ε) (tribes ℓ m) : ℝ) := by
    refine le_randCC_of_forall (by linarith) fun P hP ↦ ?_
    by_contra hlt
    have hc0 : P.worstCaseCost = 0 := by
      have : P.worstCaseCost < 1 := by exact_mod_cast not_le.mp hlt
      omega
    let x₁ : Fin ℓ → Fin m → Bool := fun _ _ ↦ true
    let x₀ : Fin ℓ → Fin m → Bool := fun _ _ ↦ false
    have hev1 : (tribes ℓ m).eval (x₁, x₁) = true := by
      rw [tribes_eval, decide_eq_true_iff]; exact fun _ ↦ ⟨⟨0, hm⟩, rfl, rfl⟩
    have hev0 : (tribes ℓ m).eval (x₀, x₀) = false := by
      rw [tribes_eval, decide_eq_false_iff_not]; intro h
      obtain ⟨_, hj, _⟩ := h ⟨0, hℓ⟩; exact Bool.false_ne_true hj
    have h1 := hP (x₁, x₁) (by simp [tribes_dom])
    have h0 := hP (x₀, x₀) (by simp [tribes_dom])
    rw [hev1, outputProb_eq_of_worstCaseCost_zero P hc0 x₁ x₀ x₁ x₀ true] at h1
    rw [hev0, P.outputProb_false_eq_one_sub, RandCommProtocol.acceptProb_eq] at h0
    linarith
  exact_mod_cast hreal

/-- Any protocol with advantage `1 / ℓ + ε` for `whichUnambigInter ℓ m` (`ℓ ≥ 2, m > 0`)
communicates at least 1 bit. -/
theorem randCC_whichUnambigInter_pos (ℓ m : ℕ) (hℓ : 2 ≤ ℓ) (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) (hε_le : 1 / (ℓ : ℝ) + ε ≤ 1) :
    1 ≤ randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, by omega⟩⟩
  have hreal : (1 : ℝ) ≤ (randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) : ℝ) := by
    refine le_randCC_of_forall hε_le fun P hP ↦ ?_
    by_contra hlt
    have hc0 : P.worstCaseCost = 0 := by
      have : P.worstCaseCost < 1 := by exact_mod_cast not_le.mp hlt
      omega
    let x₀ : Fin ℓ → Fin m → Bool := fun _ _ ↦ false
    have hbound : ∀ i : Fin ℓ, 1 / (ℓ : ℝ) + ε ≤ P.outputProb x₀ x₀ i := by
      intro i
      let xi : Fin ℓ → Fin m → Bool := fun r c ↦ decide (r = i ∧ c.1 = 0)
      have huniq : ∀ r : Fin ℓ, (unambigInter m).eval (xi r, xi r) = true → r = i := by
        intro r hr; rw [unambigInter_eval, decide_eq_true_iff] at hr
        obtain ⟨c, hc, _⟩ := hr; exact (by simpa [xi] using hc : r = i ∧ c.1 = 0).1
      have hri_true : (unambigInter m).eval (xi i, xi i) = true := by
        rw [unambigInter_eval, decide_eq_true_iff]; exact ⟨⟨0, hm⟩, by simp [xi]⟩
      have hdom : (xi, xi) ∈ (whichUnambigInter ℓ m (by omega)).dom := by
        refine ⟨fun r ↦ ?_, (mem_whichFn_dom_iff (by omega)).mpr ⟨i, hri_true, huniq⟩⟩
        rw [unambigInter_dom, Set.mem_ofPred_eq]
        by_cases hri : r = i
        · subst hri
          have hsing : (Finset.univ.filter fun c : Fin m ↦ xi r c = true) = {⟨0, hm⟩} := by
            ext c; simp [xi, Fin.ext_iff]
          simp only [Bool.and_self, hsing, Finset.card_singleton, le_rfl]
        · have hemp : (Finset.univ.filter fun c : Fin m ↦ xi r c = true) = ∅ := by
            ext c; simp [xi, hri]
          simp only [Bool.and_self, hemp, Finset.card_empty, Nat.zero_le]
      have hev : (whichUnambigInter ℓ m (by omega)).eval (xi, xi) = i :=
        whichFn_eval_eq (by omega) hri_true huniq
      have hi := hP (xi, xi) hdom
      rw [hev, outputProb_eq_of_worstCaseCost_zero P hc0 xi x₀ xi x₀ i] at hi
      exact hi
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hbound i
    rw [P.sum_outputProb x₀ x₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    have hlhs : (ℓ : ℝ) * (1 / (ℓ : ℝ) + ε) = 1 + (ℓ : ℝ) * ε := by field_simp [hℓ_pos.ne']
    rw [hlhs] at hsum; nlinarith
  exact_mod_cast hreal

private def commTreeBindLeaves {X Y Λ Λ' : Type*} :
    CommTree X Y Λ → (Λ → CommTree X Y Λ') → CommTree X Y Λ'
  | .leaf l, f => f l
  | .alice d z o, f => .alice d (commTreeBindLeaves z f) (commTreeBindLeaves o f)
  | .bob d z o, f => .bob d (commTreeBindLeaves z f) (commTreeBindLeaves o f)

private lemma commTreeBindLeaves_depth_le {X Y Λ Λ' : Type*}
    (T : CommTree X Y Λ) (f : Λ → CommTree X Y Λ') (c : ℕ) (hf : ∀ l, (f l).depth ≤ c) :
    (commTreeBindLeaves T f).depth ≤ T.depth + c := by
  induction T with
  | leaf l => simpa [commTreeBindLeaves] using hf l
  | alice _ _ _ ihz iho => simp only [commTreeBindLeaves, CommTree.depth_alice]; omega
  | bob _ _ _ ihz iho => simp only [commTreeBindLeaves, CommTree.depth_bob]; omega

private lemma commTreeBindLeaves_reachLabel {X Y Λ Λ' : Type*}
    (T : CommTree X Y Λ) (f : Λ → CommTree X Y Λ') (x : X) (y : Y) :
    (commTreeBindLeaves T f).reachLabel x y = (f (T.reachLabel x y)).reachLabel x y := by
  induction T with
  | leaf _ => rfl
  | alice d _ _ ihz iho =>
    simp only [commTreeBindLeaves, CommTree.reachLabel_alice]; cases d x <;> simp [ihz, iho]
  | bob d _ _ ihz iho =>
    simp only [commTreeBindLeaves, CommTree.reachLabel_bob]; cases d y <;> simp [ihz, iho]

/-- Reduction from `unambigInter ℓ` with advantage `ε / 4` to `whichUnambigInter ℓ m` with
advantage `ε`, adding at most 2 bits of communication to verify the reported index (§1.4). -/
theorem randCC_unambigInter_le_whichUnambigInter_add_two (ℓ m : ℕ) (hℓ : 2 ≤ ℓ) (hm : 0 < m)
    {ε : ℝ} (_hε0 : 0 ≤ ε) (hε_le : 1 / (ℓ : ℝ) + ε ≤ 1) :
    randCC (1 / 2 + ε / 4) (unambigInter ℓ) ≤
      randCC (1 / (ℓ : ℝ) + ε) (whichUnambigInter ℓ m (by omega)) + 2 := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, by omega⟩⟩
  set p : ℝ := 1 / (ℓ : ℝ) + ε
  obtain ⟨P₀, hP₀⟩ := exists_correct_protocol_of_finite (whichUnambigInter ℓ m (by omega)) hε_le
  have hne : {c : ℕ | ∃ P : RandCommProtocol (Fin ℓ → Fin m → Bool) (Fin ℓ → Fin m → Bool) (Fin ℓ),
      P.IsCorrect p (whichUnambigInter ℓ m (by omega)) ∧ P.worstCaseCost ≤ c}.Nonempty :=
    ⟨P₀.worstCaseCost, P₀, hP₀, le_rfl⟩
  obtain ⟨P, hP, hle⟩ := Nat.sInf_mem hne
  have h2mp_pos : 0 < 2 - p := by linarith
  set α : ℝ := (1 - p) / (2 - p)
  have hα0 : 0 ≤ α := div_nonneg (by linarith) h2mp_pos.le
  have h1mα : 1 - α = 1 / (2 - p) := by dsimp only [α]; field_simp [h2mp_pos.ne']; ring
  have h1mα0 : 0 ≤ 1 - α := by rw [h1mα]; positivity
  let pubDist' : PMF (Fin (P.nPub + 1)) :=
    PMF.ofFintype (fun r : Fin (P.nPub + 1) ↦
      Fin.cases (ENNReal.ofReal α) (fun r' ↦ ENNReal.ofReal (1 - α) * P.pubDist r') r) (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum, sum_pmf_coe_one, mul_one,
        ← ENNReal.ofReal_add hα0 h1mα0]; norm_num)
  let liftX : (Fin ℓ → Bool) → (Fin ℓ → Fin m → Bool) := fun x i j ↦
    if j.1 = 0 then x i else false
  let verifyTree (i : Fin ℓ) :
      CommTree ((Fin ℓ → Bool) × Fin P.nAlice) ((Fin ℓ → Bool) × Fin P.nBob) Bool :=
    .alice (fun q ↦ q.1 i) (.leaf false) (.bob (fun q ↦ q.1 i) (.leaf false) (.leaf true))
  let P' : RandCommProtocol (Fin ℓ → Bool) (Fin ℓ → Bool) Bool :=
    { nPub := P.nPub + 1, nPub_pos := Nat.succ_pos P.nPub, pubDist := pubDist',
      nAlice := P.nAlice, nAlice_pos := P.nAlice_pos, aliceDist := P.aliceDist,
      nBob := P.nBob, nBob_pos := P.nBob_pos, bobDist := P.bobDist,
      tree := Fin.cases (.leaf true) fun r ↦
        commTreeBindLeaves
          ((P.tree r).restrict (fun q ↦ (liftX q.1, q.2)) (fun q ↦ (liftX q.1, q.2)))
          verifyTree }
  have hcost : P'.worstCaseCost ≤ P.worstCaseCost + 2 := by
    rw [RandCommProtocol.worstCaseCost_le_iff]; intro r
    refine Fin.cases (by simp [P']) (fun r' ↦ ?_) r
    simp only [P', Fin.cases_succ]
    have hbd := commTreeBindLeaves_depth_le
      ((P.tree r').restrict (fun q ↦ (liftX q.1, q.2)) (fun q ↦ (liftX q.1, q.2)))
      verifyTree 2 (fun i ↦ by simp [verifyTree])
    rw [CommTree.depth_restrict] at hbd
    exact hbd.trans (Nat.add_le_add_right (P.depth_le_worstCaseCost r') 2)
  have hbound_val : 1 / 2 + ε / 4 ≤ 1 / (2 - p) := by
    rw [le_div_iff₀ h2mp_pos]
    have hinv : (0 : ℝ) ≤ 1 / (ℓ : ℝ) := by positivity
    have hεp : ε ≤ p := by linarith
    nlinarith [sq_nonneg p, hεp]
  have hP'_corr : P'.IsCorrect (1 / 2 + ε / 4) (unambigInter ℓ) := by
    rintro ⟨x, y⟩ hxy
    have hreach_succ : ∀ (r : Fin P.nPub) (rA : Fin P.nAlice) (rB : Fin P.nBob),
        (P'.tree r.succ).reachLabel (x, rA) (y, rB) =
          (x ((P.tree r).reachLabel (liftX x, rA) (liftX y, rB)) &&
           y ((P.tree r).reachLabel (liftX x, rA) (liftX y, rB))) := fun r rA rB ↦ by
      simp only [P', Fin.cases_succ, commTreeBindLeaves_reachLabel, CommTree.reachLabel_restrict,
        verifyTree, CommTree.reachLabel_alice, CommTree.reachLabel_bob, CommTree.reachLabel_leaf]
      by_cases hx : x ((P.tree r).reachLabel (liftX x, rA) (liftX y, rB)) = true <;>
        by_cases hy : y ((P.tree r).reachLabel (liftX x, rA) (liftX y, rB)) = true <;>
        simp [hx, hy]
    cases hev : (unambigInter ℓ).eval (x, y)
    · have hno : ∀ i : Fin ℓ, (x i && y i) = false := fun i ↦ by
        rw [unambigInter_eval] at hev
        simp only [decide_eq_false_iff_not, not_exists, not_and] at hev
        cases hx : x i <;> cases hy : y i <;> simp_all
      rw [RandCommProtocol.outputProb_eq_sum]
      change 1 / 2 + ε / 4 ≤ ∑ r : Fin (P.nPub + 1), ∑ rA, ∑ rB,
        if (P'.tree r).reachLabel (x, rA) (y, rB) = false then
          (pubDist' r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal else 0
      rw [Fin.sum_univ_succ]
      have h0 : ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
          (if (P'.tree 0).reachLabel (x, rA) (y, rB) = false then
            (pubDist' 0).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal else 0) = 0 := by
        simp [P']
      have hterm : ∀ r : Fin P.nPub, ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
          (if (P'.tree r.succ).reachLabel (x, rA) (y, rB) = false then
            (pubDist' r.succ).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal else 0) =
          (1 - α) * (P.pubDist r).toReal := fun r ↦ by
        simp only [hreach_succ, hno, ↓reduceIte, pubDist', PMF.ofFintype_apply, Fin.cases_succ,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal h1mα0]
        simp_rw [← Finset.mul_sum, sum_pmf_toReal, mul_one]
        rw [← Finset.mul_sum, sum_pmf_toReal, mul_one]
      rw [h0, zero_add, Finset.sum_congr rfl (fun r _ ↦ hterm r), ← Finset.mul_sum,
        sum_pmf_toReal, mul_one, h1mα]
      exact hbound_val
    · rw [unambigInter_dom, Set.mem_ofPred_eq] at hxy
      rw [unambigInter_eval, decide_eq_true_iff] at hev
      obtain ⟨i₀, hx₀, hy₀⟩ := hev
      have huniq : ∀ j : Fin ℓ, x j = true ∧ y j = true → j = i₀ := fun j ⟨hxj, hyj⟩ ↦
        Finset.card_le_one.mp hxy j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [hxj, hyj]⟩)
          i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, by simp [hx₀, hy₀]⟩)
      have hlift_i₀ : (unambigInter m).eval (liftX x i₀, liftX y i₀) = true := by
        rw [unambigInter_eval, decide_eq_true_iff]; exact ⟨⟨0, hm⟩, by simp [liftX, hx₀, hy₀]⟩
      have hlift_uniq : ∀ j : Fin ℓ, (unambigInter m).eval (liftX x j, liftX y j) = true →
          j = i₀ := fun j hj ↦ by
        rw [unambigInter_eval, decide_eq_true_iff] at hj; obtain ⟨c, hcx, hcy⟩ := hj
        have hc0 : c.1 = 0 := by by_contra h0; simp [liftX, h0] at hcx
        simp only [liftX, hc0, ↓reduceIte] at hcx hcy; exact huniq j ⟨hcx, hcy⟩
      have hlift_dom : (liftX x, liftX y) ∈ (whichUnambigInter ℓ m (by omega)).dom := by
        refine ⟨fun i ↦ ?_, (mem_whichFn_dom_iff (by omega)).mpr ⟨i₀, hlift_i₀, hlift_uniq⟩⟩
        rw [unambigInter_dom, Set.mem_ofPred_eq]
        refine (Finset.card_le_card (t := {⟨0, hm⟩}) fun j hj ↦ ?_).trans (by simp)
        have h := (Finset.mem_filter.mp hj).2; simp only [liftX, Finset.mem_singleton] at h ⊢
        by_contra hne0; have hj0 : j.1 ≠ 0 := fun h0 ↦ hne0 (Fin.ext h0); simp [hj0] at h
      have hPi₀ : p ≤ P.outputProb (liftX x) (liftX y) i₀ := by
        have hev' : (whichUnambigInter ℓ m (by omega)).eval (liftX x, liftX y) = i₀ := by
          rw [whichUnambigInter_eval]
          exact whichFn_eval_eq (by omega) hlift_i₀ hlift_uniq
        simpa [hev'] using hP (liftX x, liftX y) hlift_dom
      have hge : α + (1 - α) * P.outputProb (liftX x) (liftX y) i₀ ≤ P'.outputProb x y true := by
        rw [RandCommProtocol.outputProb_eq_sum, RandCommProtocol.outputProb_eq_sum]
        change α + (1 - α) * (∑ r, ∑ rA, ∑ rB,
            if (P.tree r).reachLabel (liftX x, rA) (liftX y, rB) = i₀ then
              (P.pubDist r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal else 0) ≤
          ∑ r : Fin (P.nPub + 1), ∑ rA, ∑ rB,
            if (P'.tree r).reachLabel (x, rA) (y, rB) = true then
              (pubDist' r).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal else 0
        rw [Fin.sum_univ_succ]
        have h0 : ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
            (if (P'.tree 0).reachLabel (x, rA) (y, rB) = true then
              (pubDist' 0).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal else 0) =
                α := by
          simp only [P', Fin.cases_zero, CommTree.reachLabel_leaf, ↓reduceIte, pubDist',
            PMF.ofFintype_apply, ENNReal.toReal_ofReal hα0]
          simp_rw [← Finset.mul_sum, sum_pmf_toReal, mul_one]
          rw [← Finset.mul_sum, sum_pmf_toReal, mul_one]
        rw [h0]; refine add_le_add_right ?_ α
        simp_rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun rA _ ↦
          Finset.sum_le_sum fun rB _ ↦ ?_
        rw [hreach_succ]
        simp only [pubDist', PMF.ofFintype_apply, Fin.cases_succ, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal h1mα0]
        split_ifs with h1 h2
        · linarith
        · rw [h1, hx₀, hy₀] at h2; simp at h2
        · rw [mul_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg h1mα0 ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
        · simp
      have hcomb : α + (1 - α) * p = 1 / (2 - p) := by
        dsimp only [α]; field_simp [h2mp_pos.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left hPi₀ h1mα0
      linarith
  exact (randCC_le_of_isCorrect P' hP'_corr).trans (hcost.trans (Nat.add_le_add_right hle 2))

end Papers.lipics_ccc_2018_9

end
end
