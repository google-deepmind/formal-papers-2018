module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mélodie Lapointe, "Number of Orbits of Discrete Interval Exchanges", arXiv:1810.13000
(DMTCS 21(3), #17, 2019; DOI: 10.23638/DMTCS-21-3-17), https://arxiv.org/abs/1810.13000.
Original paper copyright © 2019 by the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.NumberTheory.ContinuedFractions.CalkinWilf.Basic
public import Papers.arxiv_1810_13000.Substitution
public import Papers.arxiv_1810_13000.CyclicType

import Mathlib.Tactic.FinCases

/-!
# Tree of Circular Compositions: Raney Tree and Generation Rules (Section 4)

Formalization of the first half of Section 4 (, lines 468–558 and Figures 3–4)
of Mélodie Lapointe, *Number of Orbits of Discrete Interval Exchanges* (`arXiv:1810.13000`;
DMTCS **21**(3), 2019, #17), under standard Lean axioms. Uniqueness of parents, the Tree
Enumeration Theorem,
and Section 4 errata counterexamples are formalized in `TreeEnumeration`.

## Source correspondence

- `number_orbits_diet.tex` (, lines 468–558):
  - Lines 470–493 (Raney / Calkin–Wilf bijection & `f` path): `calkinWilfPairToComp`,
    `calkinWilf_lengthTwoEquiv`, `calkinWilfPairToComp_append_false`,
    `calkinWilfPairToComp_append_true`, `raneyPathToRoot`, `raneyPathToRoot_calkinWilf`,
    `raneyPathToRoot_eq_symm`.
  - Lines 493–558 & Figures 3–4: `deltaParam`, `transParam_insertBlock_self_eq_deltaParam`,
    `Type2Cond`, `type2Cond_zero`, `type2Cond_last`, `TreeStep`, `IsValidStep`, `applyTreeStep`,
    `applyTreeStep_isCircular`, `shortlexLT_applyTreeStep`, `ValidTreeChild`, `IsValidPathFrom`,
    `evalTreePathFrom`, `IsValidPath`, `evalTreePath`, `evalTreePath_length_ge_two`,
    `evalTreePath_isCircular`, `calkinWilf_eq_evalTreePath`, `comp112`, `comp114`, `comp1124`,
    `transParam_comp1124`, `deltaParam_comp1124`, `validTreeChild_comp112_comp1124`,
    `not_validTreeChild_comp114_comp1124`, `evalTreePath_comp1124`, `isCircular_comp1124`.
-/

public section

namespace Papers.arxiv_1810_13000

open _root_.Equiv _root_.Equiv.Perm PaperLib

/-! ### 1. Raney / Calkin–Wilf Tree on Length-2 Circular Compositions -/

section RaneyLengthTwo

/-- Extensionality of sigma-bundled compositions `(Σ n, Composition n)` from block list equality. -/
lemma composition_ext_blocks {n₁ n₂ : ℕ} {c₁ : Composition n₁} {c₂ : Composition n₂}
    (hb : c₁.blocks = c₂.blocks) : (⟨n₁, c₁⟩ : Σ n, Composition n) = ⟨n₂, c₂⟩ := by
  have hn : n₁ = n₂ := by rw [← c₁.blocks_sum, ← c₂.blocks_sum, hb]
  subst hn; exact Sigma.ext rfl (heq_of_eq (Composition.ext hb))

private lemma orbitCount_dietPerm_eq_of_blocks {n₁ n₂ : ℕ} {c₁ : Composition n₁}
    {c₂ : Composition n₂} (hb : c₁.blocks = c₂.blocks) :
    TauCeti.orbitCount (dietPerm c₁) = TauCeti.orbitCount (dietPerm c₂) := by
  have hn : n₁ = n₂ := by rw [← c₁.blocks_sum, ← c₂.blocks_sum, hb]
  subst hn; rw [Composition.ext hb]

/-- A composition of positive length has a strictly positive number of DIET orbits. -/
lemma orbitCount_pos_of_length_pos {n : ℕ} (c : Composition n) (hc : 0 < c.length) :
    0 < TauCeti.orbitCount (dietPerm c) := by
  have hn : 0 < n := by
    rw [← c.blocks_sum]
    exact lt_of_lt_of_le (c.one_le_blocksFun ⟨0, hc⟩) (List.le_sum_of_mem (List.getElem_mem hc))
  have : Nonempty (Quotient (SameCycle.setoid (dietPerm c))) :=
    ⟨Quotient.mk (SameCycle.setoid (dietPerm c)) ⟨0, hn⟩⟩
  rw [TauCeti.orbitCount_def]; exact Nat.card_pos

/-- A length-2 composition has block list `[c.blocksFun 0, c.blocksFun 1]`. -/
lemma length_two_blocks_eq {n : ℕ} (c : Composition n) (hc : c.length = 2) :
    c.blocks = [c.blocksFun ⟨0, by omega⟩, c.blocksFun ⟨1, by omega⟩] := by
  have hlen : c.blocks.length = 2 := hc
  match hb : c.blocks with
  | [] | [_] | _ :: _ :: _ :: _ => simp [hb] at hlen
  | [a, b] => change [a, b] = [c.blocks[0]'(by omega), c.blocks[1]'(by omega)]; simp [hb]

/-- Prefix sums and translation parameters of a length-2 composition. -/
lemma length_two_transParam_abs {n : ℕ} (c : Composition n) (hc : c.length = 2) :
    c.sizeUpTo 1 = c.blocksFun ⟨0, by omega⟩ ∧ c.sizeUpTo 2 = n ∧
      (transParam c) ⟨0, by omega⟩ = (c.blocksFun ⟨1, by omega⟩ : ℤ) ∧
      (transParam c) ⟨1, by omega⟩ = -(c.blocksFun ⟨0, by omega⟩ : ℤ) := by
  have h01 : c.sizeUpTo 1 = c.blocksFun ⟨0, by omega⟩ := by
    have h := sizeUpTo_add_blocksFun c ⟨0, by omega⟩
    rw [c.sizeUpTo_zero, zero_add] at h; exact h.symm
  have h12 : c.sizeUpTo 1 + c.blocksFun ⟨1, by omega⟩ = c.sizeUpTo 2 :=
    sizeUpTo_add_blocksFun c ⟨1, by omega⟩
  have h2n : c.sizeUpTo 2 = n := hc ▸ c.sizeUpTo_length
  have htp0 : (transParam c) ⟨0, by omega⟩ = (c.blocksFun ⟨1, by omega⟩ : ℤ) := by
    rw [transParam_eq_sub_sizeUpTo]; change (n : ℤ) - (c.sizeUpTo 0 : ℤ) - (c.sizeUpTo 1 : ℤ) = _
    rw [c.sizeUpTo_zero, h01]; omega
  have htp1 : (transParam c) ⟨1, by omega⟩ = -(c.blocksFun ⟨0, by omega⟩ : ℤ) := by
    rw [transParam_eq_sub_sizeUpTo]; change (n : ℤ) - (c.sizeUpTo 1 : ℤ) - (c.sizeUpTo 2 : ℤ) = _
    rw [h01, h2n]; omega
  exact ⟨h01, h2n, htp0, htp1⟩

private lemma length_two_transParam_ne_zero {n : ℕ} (c : Composition n) (hc : c.length = 2)
    (t : Fin c.length) : transParam c t ≠ 0 := by
  obtain ⟨_, _, htp0, htp1⟩ := length_two_transParam_abs c hc
  have hb0 := c.one_le_blocksFun ⟨0, by omega⟩; have hb1 := c.one_le_blocksFun ⟨1, by omega⟩
  have ht_lt : t.1 < 2 := by rw [← hc]; exact t.isLt
  rcases show t.1 = 0 ∨ t.1 = 1 by omega with ht | ht
  · rw [show t = ⟨0, by omega⟩ from Fin.ext ht, htp0]; omega
  · rw [show t = ⟨1, by omega⟩ from Fin.ext ht, htp1]; omega

/-- Pair `CalkinWilf.pair w = (a, b)` into the length-2 composition `(a, b)` of `a + b`. -/
def calkinWilfPairToComp (w : List Bool) : Σ n, Composition n :=
  ⟨(CalkinWilf.pair w).1 + (CalkinWilf.pair w).2,
    compTwo (CalkinWilf.pair w).1 (CalkinWilf.pair w).2
      (CalkinWilf.pair_pos w).1 (CalkinWilf.pair_pos w).2⟩

/-- Definitional unfolding of `calkinWilfPairToComp`. -/
lemma calkinWilfPairToComp_def (w : List Bool) :
    calkinWilfPairToComp w =
      ⟨(CalkinWilf.pair w).1 + (CalkinWilf.pair w).2,
        compTwo (CalkinWilf.pair w).1 (CalkinWilf.pair w).2
          (CalkinWilf.pair_pos w).1 (CalkinWilf.pair_pos w).2⟩ := (rfl)

/-- Total sum of `calkinWilfPairToComp w`. -/
@[simp] lemma calkinWilfPairToComp_fst (w : List Bool) :
    (calkinWilfPairToComp w).1 = (CalkinWilf.pair w).1 + (CalkinWilf.pair w).2 := (rfl)

/-- Block list of `calkinWilfPairToComp w`. -/
@[simp] lemma calkinWilfPairToComp_blocks (w : List Bool) :
    (calkinWilfPairToComp w).2.blocks = [(CalkinWilf.pair w).1, (CalkinWilf.pair w).2] := (rfl)

/-- Length of `calkinWilfPairToComp w` is `2`. -/
@[simp] lemma calkinWilfPairToComp_length (w : List Bool) :
    (calkinWilfPairToComp w).2.length = 2 := (rfl)

/-- Every `calkinWilfPairToComp w` is circular. -/
lemma calkinWilfPairToComp_isCircular (w : List Bool) : IsCircular (calkinWilfPairToComp w).2 := by
  rw [calkinWilfPairToComp_def]
  exact (isCircular_compTwo_iff _ _ (CalkinWilf.pair_pos w).1
    (CalkinWilf.pair_pos w).2).mpr (CalkinWilf.pair_coprime w)

/-- At `[]`, `calkinWilfPairToComp []` is `(1, 1)`. -/
@[simp] lemma calkinWilfPairToComp_nil : calkinWilfPairToComp [] = ⟨2, Composition.ones 2⟩ := by
  apply composition_ext_blocks
  change [(CalkinWilf.pair []).1, (CalkinWilf.pair []).2] = (Composition.ones 2).blocks
  simp [CalkinWilf.pair_nil, Composition.ones_blocks]

/-- Bijection between Calkin–Wilf paths `List Bool` and length-2 circular compositions. -/
def calkinWilf_lengthTwoEquiv :
    List Bool ≃ {c : Σ n, Composition n // c.2.length = 2 ∧ IsCircular c.2} where
  toFun w := ⟨calkinWilfPairToComp w, calkinWilfPairToComp_length w,
    calkinWilfPairToComp_isCircular w⟩
  invFun c := CalkinWilf.pathPair
    (c.1.2.blocksFun ⟨0, by rw [c.2.1]; decide⟩) (c.1.2.blocksFun ⟨1, by rw [c.2.1]; decide⟩)
  left_inv w := CalkinWilf.pathPair_pair w
  right_inv c := by
    apply Subtype.ext; apply composition_ext_blocks
    have hpair := CalkinWilf.pair_pathPair (c.1.2.one_le_blocksFun ⟨0, by rw [c.2.1]; decide⟩)
      (c.1.2.one_le_blocksFun ⟨1, by rw [c.2.1]; decide⟩)
      ((isCircular_of_length_two_iff c.1.2 c.2.1).mp c.2.2)
    change (calkinWilfPairToComp _).2.blocks = c.1.2.blocks
    rw [calkinWilfPairToComp_blocks, hpair]; exact (length_two_blocks_eq c.1.2 c.2.1).symm

/-- Forward evaluation of `calkinWilf_lengthTwoEquiv`. -/
@[simp] lemma calkinWilf_lengthTwoEquiv_apply (w : List Bool) :
    (calkinWilf_lengthTwoEquiv w).1 = calkinWilfPairToComp w := (rfl)

/-- Inverse evaluation of `calkinWilf_lengthTwoEquiv`. -/
@[simp] lemma calkinWilf_lengthTwoEquiv_symm_apply
    (c : {c : Σ n, Composition n // c.2.length = 2 ∧ IsCircular c.2}) :
    calkinWilf_lengthTwoEquiv.symm c =
      CalkinWilf.pathPair (c.1.2.blocksFun ⟨0, by rw [c.2.1]; decide⟩)
        (c.1.2.blocksFun ⟨1, by rw [c.2.1]; decide⟩) := (rfl)

/-- Appending `false` in the Calkin–Wilf tree adds `|s_1|` to part `1` (`t = 1`). -/
theorem calkinWilfPairToComp_append_false (w : List Bool) :
    (calkinWilfPairToComp (w ++ [false])).2.blocks =
      ((addBlock (calkinWilfPairToComp w).2 ⟨1, by simp⟩
        ((transParam (calkinWilfPairToComp w).2) ⟨1, by simp⟩).natAbs)).blocks := by
  have htp : (transParam (calkinWilfPairToComp w).2) ⟨1, by simp⟩ =
      -((CalkinWilf.pair w).1 : ℤ) :=
    transParam_compTwo_one _ _ (CalkinWilf.pair_pos w).1 (CalkinWilf.pair_pos w).2
  rw [calkinWilfPairToComp_blocks, CalkinWilf.pair_append_false, addBlock_blocks, htp]
  have hbf : (calkinWilfPairToComp w).2.blocksFun ⟨1, by simp⟩ = (CalkinWilf.pair w).2 := rfl
  rw [calkinWilfPairToComp_blocks, hbf]; simp [add_comm]

/-- Appending `true` in the Calkin–Wilf tree adds `|s_0|` to part `0` (`t = 0`). -/
theorem calkinWilfPairToComp_append_true (w : List Bool) :
    (calkinWilfPairToComp (w ++ [true])).2.blocks =
      ((addBlock (calkinWilfPairToComp w).2 ⟨0, by simp⟩
        ((transParam (calkinWilfPairToComp w).2) ⟨0, by simp⟩).natAbs)).blocks := by
  have htp : (transParam (calkinWilfPairToComp w).2) ⟨0, by simp⟩ =
      ((CalkinWilf.pair w).2 : ℤ) :=
    transParam_compTwo_zero _ _ (CalkinWilf.pair_pos w).1 (CalkinWilf.pair_pos w).2
  rw [calkinWilfPairToComp_blocks, CalkinWilf.pair_append_true, addBlock_blocks, htp]
  have hbf : (calkinWilfPairToComp w).2.blocksFun ⟨0, by simp⟩ = (CalkinWilf.pair w).1 := rfl
  rw [calkinWilfPairToComp_blocks, hbf]; simp

/-- Recursive `subBlock` path from a length-2 circular composition to `(1, 1)` (`line 492`). -/
noncomputable def raneyPathToRoot
    (c : {c : Σ n, Composition n // c.2.length = 2 ∧ IsCircular c.2}) : List Bool :=
  let t := pivotIndex c.1.2 (by rw [c.2.1]; decide)
  if heq : |(transParam c.1.2) t| = (c.1.2.blocksFun t : ℤ) then []
  else
    let m := ((transParam c.1.2) t).natAbs
    have hlt : m < c.1.2.blocksFun t :=
      natAbs_lt_of_abs_le_of_ne (abs_transParam_pivotIndex_le c.1.2 (by rw [c.2.1]; decide)) heq
    have hsub : IsCircular (subBlock c.1.2 t m hlt) := by
      rw [isCircular_iff, ← orbitCount_dietPerm_subBlock c.1.2 t hlt]
      exact (isCircular_iff c.1.2).mp c.2.2
    raneyPathToRoot ⟨⟨c.1.1 - m, subBlock c.1.2 t m hlt⟩, by simp [c.2.1], hsub⟩ ++
      [decide (t.1 = 0)]
termination_by c.1.1
decreasing_by
  have hm_pos : 0 < ((transParam c.1.2) (pivotIndex c.1.2 (by rw [c.2.1]; decide))).natAbs :=
    Int.natAbs_pos.mpr (length_two_transParam_ne_zero c.1.2 c.2.1 _)
  exact Nat.sub_lt (lt_of_lt_of_le hm_pos (lt_of_lt_of_le hlt (c.1.2.blocksFun_le _)).le) hm_pos

private lemma raneyPathToRoot_eq
    (c : {c : Σ n, Composition n // c.2.length = 2 ∧ IsCircular c.2}) :
    raneyPathToRoot c =
      let t := pivotIndex c.1.2 (by rw [c.2.1]; decide)
      if heq : |(transParam c.1.2) t| = (c.1.2.blocksFun t : ℤ) then []
      else
        let m := ((transParam c.1.2) t).natAbs
        have hlt : m < c.1.2.blocksFun t :=
          natAbs_lt_of_abs_le_of_ne
            (abs_transParam_pivotIndex_le c.1.2 (by rw [c.2.1]; decide)) heq
        have hsub : IsCircular (subBlock c.1.2 t m hlt) := by
          rw [isCircular_iff, ← orbitCount_dietPerm_subBlock c.1.2 t hlt]
          exact (isCircular_iff c.1.2).mp c.2.2
        raneyPathToRoot ⟨⟨c.1.1 - m, subBlock c.1.2 t m hlt⟩, by simp [c.2.1], hsub⟩ ++
          [decide (t.1 = 0)] :=
  raneyPathToRoot.eq_1 c

private lemma pivotIndex_eq_one_of_lt {n : ℕ} (c : Composition n) (hc : c.length = 2)
    (hlt : c.blocksFun ⟨0, by omega⟩ < c.blocksFun ⟨1, by omega⟩) :
    pivotIndex c (by omega) = ⟨1, by omega⟩ := by
  have ht2 : (pivotIndex c (by omega)).1 < 2 := by rw [← hc]; exact (pivotIndex c (by omega)).isLt
  rcases show (pivotIndex c (by omega)).1 = 0 ∨ (pivotIndex c (by omega)).1 = 1 by omega with
    ht0_val | ht1_val
  · exfalso
    have ht0 : pivotIndex c (by omega) = ⟨0, by omega⟩ := Fin.ext ht0_val
    have hle := abs_transParam_pivotIndex_le c (by omega)
    rw [ht0, (length_two_transParam_abs c hc).2.2.1, abs_of_nonneg (Int.natCast_nonneg _)] at hle
    omega
  · exact Fin.ext ht1_val

private lemma pivotIndex_eq_zero_of_lt {n : ℕ} (c : Composition n) (hc : c.length = 2)
    (hlt : c.blocksFun ⟨1, by omega⟩ < c.blocksFun ⟨0, by omega⟩) :
    pivotIndex c (by omega) = ⟨0, by omega⟩ := by
  have ht2 : (pivotIndex c (by omega)).1 < 2 := by rw [← hc]; exact (pivotIndex c (by omega)).isLt
  rcases show (pivotIndex c (by omega)).1 = 0 ∨ (pivotIndex c (by omega)).1 = 1 by omega with
    ht0_val | ht1_val
  · exact Fin.ext ht0_val
  · exfalso
    have ht1 : pivotIndex c (by omega) = ⟨1, by omega⟩ := Fin.ext ht1_val
    have hle := abs_transParam_pivotIndex_le c (by omega)
    rw [ht1, (length_two_transParam_abs c hc).2.2.2, abs_neg,
      abs_of_nonneg (Int.natCast_nonneg _)] at hle
    omega

/-- Evaluating `raneyPathToRoot` on `calkinWilf_lengthTwoEquiv w` recovers `w`. -/
@[simp]
theorem raneyPathToRoot_calkinWilf (w : List Bool) :
    raneyPathToRoot (calkinWilf_lengthTwoEquiv w) = w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [raneyPathToRoot_eq]; dsimp only
    split_ifs with htp
    · rfl
    · exfalso
      have hblocks : (calkinWilf_lengthTwoEquiv []).1.2.blocks = [1, 1] := by
        rw [calkinWilf_lengthTwoEquiv_apply, calkinWilfPairToComp_blocks, CalkinWilf.pair_nil]
      set c₀ := (calkinWilf_lengthTwoEquiv []).1.2
      have hlen2 : c₀.length = 2 := (calkinWilf_lengthTwoEquiv []).2.1
      have hb0' : c₀.blocksFun ⟨0, by omega⟩ = 1 := by
        change c₀.blocks[0]'(by rw [c₀.blocks_length]; omega) = 1
        simp [hblocks]
      have hb1' : c₀.blocksFun ⟨1, by omega⟩ = 1 := by
        change c₀.blocks[1]'(by rw [c₀.blocks_length]; omega) = 1
        simp [hblocks]
      have h01' := length_two_transParam_abs c₀ hlen2
      set t := pivotIndex c₀ (by omega)
      have ht_lt : t.1 < 2 := Nat.lt_of_lt_of_eq t.isLt hlen2
      apply htp
      change |(transParam c₀) t| = (c₀.blocksFun t : ℤ)
      rcases show t.1 = 0 ∨ t.1 = 1 by omega with ht | ht
      · rw [show t = ⟨0, by omega⟩ from Fin.ext ht, h01'.2.2.1, hb0', hb1']; decide
      · rw [show t = ⟨1, by omega⟩ from Fin.ext ht, h01'.2.2.2, hb0', hb1']; decide
  | append_singleton w b ih =>
    rw [raneyPathToRoot_eq]; dsimp only
    have hpos := CalkinWilf.pair_pos w
    have hlen : (calkinWilf_lengthTwoEquiv (w ++ [b])).1.2.length = 2 :=
      calkinWilfPairToComp_length _
    have h01 := length_two_transParam_abs (calkinWilf_lengthTwoEquiv (w ++ [b])).1.2 hlen
    cases b
    · have hpair := CalkinWilf.pair_append_false w
      have hbf0 : (calkinWilf_lengthTwoEquiv (w ++ [false])).1.2.blocksFun ⟨0, by omega⟩ =
          (CalkinWilf.pair w).1 := by
        change (CalkinWilf.pair (w ++ [false])).1 = _; rw [hpair]
      have hbf1 : (calkinWilf_lengthTwoEquiv (w ++ [false])).1.2.blocksFun ⟨1, by omega⟩ =
          (CalkinWilf.pair w).1 + (CalkinWilf.pair w).2 := by
        change (CalkinWilf.pair (w ++ [false])).2 = _; rw [hpair]
      have ht1 : pivotIndex (calkinWilf_lengthTwoEquiv (w ++ [false])).1.2
          (by rw [hlen]; decide) = ⟨1, by omega⟩ :=
        pivotIndex_eq_one_of_lt _ hlen (by rw [hbf0, hbf1]; omega)
      split_ifs with hcond
      · exfalso
        rw [ht1, h01.2.2.2, hbf0, hbf1, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)] at hcond
        omega
      · rw [show decide ((pivotIndex _ _).1 = 0) = false by rw [ht1]; rfl]
        refine congrArg (· ++ [false]) (Eq.trans (congrArg raneyPathToRoot ?_) ih)
        apply Subtype.ext; apply composition_ext_blocks
        rw [subBlock_blocks, compTwo_blocks]
        have hbl : (calkinWilf_lengthTwoEquiv (w ++ [false])).1.2.blocks =
            [(CalkinWilf.pair w).1, (CalkinWilf.pair w).1 + (CalkinWilf.pair w).2] := by
          change [(CalkinWilf.pair (w ++ [false])).1, (CalkinWilf.pair (w ++ [false])).2] = _
          rw [hpair]
        rw [ht1, hbf1, h01.2.2.2, hbf0, hbl]; simp
    · have hpair := CalkinWilf.pair_append_true w
      have hbf0 : (calkinWilf_lengthTwoEquiv (w ++ [true])).1.2.blocksFun ⟨0, by omega⟩ =
          (CalkinWilf.pair w).1 + (CalkinWilf.pair w).2 := by
        change (CalkinWilf.pair (w ++ [true])).1 = _; rw [hpair]
      have hbf1 : (calkinWilf_lengthTwoEquiv (w ++ [true])).1.2.blocksFun ⟨1, by omega⟩ =
          (CalkinWilf.pair w).2 := by
        change (CalkinWilf.pair (w ++ [true])).2 = _; rw [hpair]
      have ht0 : pivotIndex (calkinWilf_lengthTwoEquiv (w ++ [true])).1.2
          (by rw [hlen]; decide) = ⟨0, by omega⟩ :=
        pivotIndex_eq_zero_of_lt _ hlen (by rw [hbf0, hbf1]; omega)
      split_ifs with hcond
      · exfalso
        rw [ht0, h01.2.2.1, hbf0, hbf1, abs_of_nonneg (Int.natCast_nonneg _)] at hcond
        omega
      · rw [show decide ((pivotIndex _ _).1 = 0) = true by rw [ht0]; rfl]
        refine congrArg (· ++ [true]) (Eq.trans (congrArg raneyPathToRoot ?_) ih)
        apply Subtype.ext; apply composition_ext_blocks
        rw [subBlock_blocks, compTwo_blocks]
        have hbl : (calkinWilf_lengthTwoEquiv (w ++ [true])).1.2.blocks =
            [(CalkinWilf.pair w).1 + (CalkinWilf.pair w).2, (CalkinWilf.pair w).2] := by
          change [(CalkinWilf.pair (w ++ [true])).1, (CalkinWilf.pair (w ++ [true])).2] = _
          rw [hpair]
        rw [ht0, hbf0, h01.2.2.1, hbf1, hbl]; simp

/-- `raneyPathToRoot` equals `calkinWilf_lengthTwoEquiv.symm`. -/
theorem raneyPathToRoot_eq_symm
    (c : {c : Σ n, Composition n // c.2.length = 2 ∧ IsCircular c.2}) :
    raneyPathToRoot c = calkinWilf_lengthTwoEquiv.symm c := by
  conv_lhs => rw [← calkinWilf_lengthTwoEquiv.apply_symm_apply c]
  exact raneyPathToRoot_calkinWilf _

end RaneyLengthTwo

/-! ### 2. Tree of Circular Compositions (, lines 493–558) -/

section TreeDefinition

/-- Parameter $\delta_t = n - 2 \sum_{j < t} \lambda_j$ (`t : Fin (c.length + 1)`). -/
def deltaParam {n : ℕ} (c : Composition n) (t : Fin (c.length + 1)) : ℤ :=
  (n : ℤ) - 2 * (c.sizeUpTo t.1 : ℤ)

/-- Definitional expansion of `deltaParam`. -/
lemma deltaParam_def {n : ℕ} (c : Composition n) (t : Fin (c.length + 1)) :
    deltaParam c t = (n : ℤ) - 2 * (c.sizeUpTo t.1 : ℤ) := (rfl)

/-- At `t = 0`, `deltaParam c 0 = n`. -/
@[simp] lemma deltaParam_zero {n : ℕ} (c : Composition n) : deltaParam c 0 = (n : ℤ) := by
  rw [deltaParam_def, Fin.val_zero, c.sizeUpTo_zero]; omega

/-- At `t = Fin.last c.length`, `deltaParam c (Fin.last c.length) = -n`. -/
@[simp] lemma deltaParam_last {n : ℕ} (c : Composition n) :
    deltaParam c (Fin.last c.length) = -(n : ℤ) := by
  rw [deltaParam_def, Fin.val_last, c.sizeUpTo_length]; omega

/-- Inserting `k > 0` at `t` produces `t`-th translation parameter `deltaParam c t` (`line 531`). -/
theorem transParam_insertBlock_self_eq_deltaParam {n : ℕ} (c : Composition n)
    (t : Fin (c.length + 1)) (k : ℕ) (hk : 0 < k) :
    (transParam (insertBlock c t k hk))
      ⟨t.1, by rw [insertBlock_length]; exact t.isLt⟩ = deltaParam c t :=
  (transParam_insertBlock_self c t k hk).trans (deltaParam_def c t).symm

/-- Type 2 parent-uniqueness condition at `t : Fin (c.length + 1)` (`line 542`). -/
def Type2Cond {n : ℕ} (c : Composition n) (t : Fin (c.length + 1)) : Prop :=
  (∃ ht : t.1 < c.length, (c.blocksFun ⟨t.1, ht⟩ : ℤ) < deltaParam c t) ∨
    (∃ ht : 0 < t.1, (c.blocksFun ⟨t.1 - 1, by have := t.isLt; omega⟩ : ℤ) < -deltaParam c t)

/-- Definitional expansion of `Type2Cond`. -/
lemma type2Cond_def {n : ℕ} (c : Composition n) (t : Fin (c.length + 1)) :
    Type2Cond c t =
      ((∃ ht : t.1 < c.length, (c.blocksFun ⟨t.1, ht⟩ : ℤ) < deltaParam c t) ∨
        (∃ ht : 0 < t.1,
          (c.blocksFun ⟨t.1 - 1, by have := t.isLt; omega⟩ : ℤ) < -deltaParam c t)) := (rfl)

/-- If `Type2Cond c t` holds, then `deltaParam c t ≠ 0`. -/
theorem deltaParam_ne_zero_of_type2Cond {n : ℕ} {c : Composition n} {t : Fin (c.length + 1)}
    (h : Type2Cond c t) : deltaParam c t ≠ 0 := by
  rw [type2Cond_def] at h
  rcases h with ⟨ht, hlt⟩ | ⟨ht, hlt⟩
  · have := c.one_le_blocksFun ⟨t.1, ht⟩; omega
  · have := c.one_le_blocksFun ⟨t.1 - 1, by have := t.isLt; omega⟩; omega

/-- If `Type2Cond c t` holds, then `0 < (deltaParam c t).natAbs`. -/
theorem natAbs_deltaParam_pos_of_type2Cond {n : ℕ} {c : Composition n} {t : Fin (c.length + 1)}
    (h : Type2Cond c t) : 0 < (deltaParam c t).natAbs :=
  Int.natAbs_pos.mpr (deltaParam_ne_zero_of_type2Cond h)

/-- When `2 ≤ c.length`, `Type2Cond c 0` always holds (`δ_0 > λ_1`, `line 556`). -/
@[simp] theorem type2Cond_zero {n : ℕ} {c : Composition n} (hc : 2 ≤ c.length) :
    Type2Cond c 0 := by
  rw [type2Cond_def]; left; refine ⟨by rw [Fin.val_zero]; omega, ?_⟩
  rw [deltaParam_zero]
  have h1 : c.sizeUpTo 1 = c.blocksFun ⟨0, by omega⟩ := by
    have h := sizeUpTo_add_blocksFun c ⟨0, by omega⟩
    rw [c.sizeUpTo_zero, zero_add] at h; exact h.symm
  have h2 : c.sizeUpTo 1 + c.blocksFun ⟨1, by omega⟩ = c.sizeUpTo 2 :=
    sizeUpTo_add_blocksFun c ⟨1, by omega⟩
  have hle := c.sizeUpTo_le 2; have hb1 := c.one_le_blocksFun ⟨1, by omega⟩
  rw [show (⟨(0 : Fin (c.length + 1)).1, by rw [Fin.val_zero]; omega⟩ : Fin c.length) =
    ⟨0, by omega⟩ from Fin.ext rfl]; omega

/-- When `2 ≤ c.length`, `Type2Cond c (Fin.last c.length)` always holds (`-δ_r > λ_r`, `line 556`).
-/
@[simp] theorem type2Cond_last {n : ℕ} {c : Composition n} (hc : 2 ≤ c.length) :
    Type2Cond c (Fin.last c.length) := by
  rw [type2Cond_def]; right; refine ⟨by rw [Fin.val_last]; omega, ?_⟩
  rw [deltaParam_last]
  have hlen := c.sizeUpTo_length
  have hs : c.sizeUpTo (c.length - 1) + c.blocksFun ⟨c.length - 1, by omega⟩ =
      c.sizeUpTo c.length := by
    have h := sizeUpTo_add_blocksFun c ⟨c.length - 1, by omega⟩
    dsimp only at h; rwa [show c.length - 1 + 1 = c.length from by omega] at h
  have h1 : c.sizeUpTo 1 = c.blocksFun ⟨0, by omega⟩ := by
    have h := sizeUpTo_add_blocksFun c ⟨0, by omega⟩
    rw [c.sizeUpTo_zero, zero_add] at h; exact h.symm
  have hmono := c.monotone_sizeUpTo (by omega : 1 ≤ c.length - 1)
  have hb0 := c.one_le_blocksFun ⟨0, by omega⟩
  rw [show (⟨(Fin.last c.length).1 - 1, by
    have := (Fin.last c.length).isLt; omega⟩ : Fin c.length) =
    ⟨c.length - 1, by omega⟩ from Fin.ext (by simp)]; omega

/-- Step label in the tree of circular compositions. -/
inductive TreeStep : Type
  /-- Type 1 step incrementing part `t` by `|s_t|`. -/
  | type1 (t : ℕ)
  /-- Type 2 step inserting `|δ_t|` at boundary `t`. -/
  | type2 (t : ℕ)
  deriving DecidableEq

/-- Validity predicate for applying `s : TreeStep` to `c : Σ n, Composition n`. -/
def IsValidStep (c : Σ n, Composition n) : TreeStep → Prop
  | .type1 t => ∃ ht : t < c.2.length, transParam c.2 ⟨t, ht⟩ ≠ 0
  | .type2 t => ∃ ht : t < c.2.length + 1, Type2Cond c.2 ⟨t, ht⟩

/-- Expansion of `IsValidStep` on `TreeStep.type1`. -/
@[simp] lemma isValidStep_type1_iff {c : Σ n, Composition n} {t : ℕ} :
    IsValidStep c (TreeStep.type1 t) ↔
      ∃ ht : t < c.2.length, transParam c.2 ⟨t, ht⟩ ≠ 0 := Iff.rfl

/-- Expansion of `IsValidStep` on `TreeStep.type2`. -/
@[simp] lemma isValidStep_type2_iff {c : Σ n, Composition n} {t : ℕ} :
    IsValidStep c (TreeStep.type2 t) ↔
      ∃ ht : t < c.2.length + 1, Type2Cond c.2 ⟨t, ht⟩ := Iff.rfl

/-- Any composition admitting a valid tree step has length at least `2`. -/
lemma two_le_length_of_isValidStep {c : Σ n, Composition n} {s : TreeStep}
    (hs : IsValidStep c s) : 2 ≤ c.2.length := by
  by_contra hlt
  rcases (by omega : c.2.length = 0 ∨ c.2.length = 1) with h0 | h1
  · cases s with
    | type1 t => rcases isValidStep_type1_iff.mp hs with ⟨ht, _⟩; omega
    | type2 t =>
      rcases isValidStep_type2_iff.mp hs with ⟨_, hc⟩
      rw [type2Cond_def] at hc; rcases hc with ⟨ht', _⟩ | ⟨ht', _⟩ <;> omega
  · have hsz1 : c.2.sizeUpTo 1 = c.1 := h1 ▸ c.2.sizeUpTo_length
    have hbf0 : c.2.blocksFun ⟨0, by omega⟩ = c.1 := by
      have h := sizeUpTo_add_blocksFun c.2 ⟨0, by omega⟩
      rwa [c.2.sizeUpTo_zero, zero_add, hsz1] at h
    cases s with
    | type1 t =>
      rcases isValidStep_type1_iff.mp hs with ⟨ht, hne⟩; have ht0 : t = 0 := by omega
      apply hne; rw [transParam_eq_sub_sizeUpTo]; dsimp only
      rw [ht0, c.2.sizeUpTo_zero, zero_add, hsz1]; omega
    | type2 t =>
      rcases isValidStep_type2_iff.mp hs with ⟨ht, hc⟩; rw [type2Cond_def] at hc
      rcases hc with ⟨ht', hlt'⟩ | ⟨ht', hlt'⟩ <;> dsimp only at ht' hlt'
      · have ht0 : t = 0 := by omega
        have hdel : deltaParam c.2 ⟨t, ht⟩ = (c.1 : ℤ) := by
          rw [deltaParam_def]; dsimp only; rw [ht0, c.2.sizeUpTo_zero]; omega
        rw [show (⟨t, ht'⟩ : Fin c.2.length) = ⟨0, by omega⟩ from Fin.ext ht0, hbf0, hdel] at hlt'
        omega
      · have ht1 : t = 1 := by omega
        have hdel : deltaParam c.2 ⟨t, ht⟩ = -(c.1 : ℤ) := by
          rw [deltaParam_def]; dsimp only; rw [ht1, hsz1]; omega
        rw [show (⟨t - 1, by omega⟩ : Fin c.2.length) = ⟨0, by omega⟩ from Fin.ext (by omega),
          hbf0, hdel] at hlt'; omega

/-- Every translation parameter of a circular composition of length `≥ 2` is nonzero (`line 497`).
-/
theorem transParam_ne_zero_of_isCircular {n : ℕ} {c : Composition n}
    (hlen : 2 ≤ c.length) (hc : IsCircular c) (t : Fin c.length) : transParam c t ≠ 0 := by
  intro hs0
  have hcnt := orbitCount_dietPerm_of_transParam_eq_zero c t hs0
  rw [(isCircular_iff c).mp hc] at hcnt
  have := c.one_le_blocksFun t
  have := orbitCount_pos_of_length_pos (eraseBlock c t) (by rw [eraseBlock_length]; omega)
  omega

/-- Apply a valid `TreeStep` to `c : Σ n, Composition n`. -/
def applyTreeStep (c : Σ n, Composition n) (s : TreeStep) (hs : IsValidStep c s) :
    Σ m, Composition m :=
  match s with
  | .type1 t =>
    have ht := (isValidStep_type1_iff.mp hs).1
    ⟨c.1 + (transParam c.2 ⟨t, ht⟩).natAbs, addBlock c.2 ⟨t, ht⟩ (transParam c.2 ⟨t, ht⟩).natAbs⟩
  | .type2 t =>
    have ht := (isValidStep_type2_iff.mp hs).1
    ⟨c.1 + (deltaParam c.2 ⟨t, ht⟩).natAbs,
      insertBlock c.2 ⟨t, ht⟩ (deltaParam c.2 ⟨t, ht⟩).natAbs
        (natAbs_deltaParam_pos_of_type2Cond (isValidStep_type2_iff.mp hs).2)⟩

/-- Expansion of `applyTreeStep` for `TreeStep.type1`. -/
@[simp] lemma applyTreeStep_type1 (c : Σ n, Composition n) (t : ℕ)
    (hs : IsValidStep c (TreeStep.type1 t)) :
    applyTreeStep c (TreeStep.type1 t) hs =
      ⟨c.1 + (transParam c.2 ⟨t, (isValidStep_type1_iff.mp hs).1⟩).natAbs,
        addBlock c.2 ⟨t, (isValidStep_type1_iff.mp hs).1⟩
          (transParam c.2 ⟨t, (isValidStep_type1_iff.mp hs).1⟩).natAbs⟩ := (rfl)

/-- Expansion of `applyTreeStep` for `TreeStep.type2`. -/
@[simp] lemma applyTreeStep_type2 (c : Σ n, Composition n) (t : ℕ)
    (hs : IsValidStep c (TreeStep.type2 t)) :
    applyTreeStep c (TreeStep.type2 t) hs =
      ⟨c.1 + (deltaParam c.2 ⟨t, (isValidStep_type2_iff.mp hs).1⟩).natAbs,
        insertBlock c.2 ⟨t, (isValidStep_type2_iff.mp hs).1⟩
          (deltaParam c.2 ⟨t, (isValidStep_type2_iff.mp hs).1⟩).natAbs
          (natAbs_deltaParam_pos_of_type2Cond (isValidStep_type2_iff.mp hs).2)⟩ := (rfl)

/-- `applyTreeStep` preserves having at least two parts. -/
theorem applyTreeStep_length_ge_two {c : Σ n, Composition n} {s : TreeStep}
    (hs : IsValidStep c s) : 2 ≤ (applyTreeStep c s hs).2.length := by
  have h2 := two_le_length_of_isValidStep hs
  cases s with
  | type1 t => rw [applyTreeStep_type1]; simpa [addBlock_length] using h2
  | type2 t => rw [applyTreeStep_type2]; dsimp only; rw [insertBlock_length]; omega

private lemma orbitCount_insertBlock_deltaParam {n : ℕ} (c : Composition n)
    (t : Fin (c.length + 1)) (hk : 0 < (deltaParam c t).natAbs) :
    TauCeti.orbitCount (dietPerm (insertBlock c t (deltaParam c t).natAbs hk)) =
      TauCeti.orbitCount (dietPerm c) := by
  let c' := insertBlock c t (deltaParam c t).natAbs hk
  let t' : Fin c'.length := ⟨t.1, by rw [insertBlock_length]; exact t.isLt⟩
  have heq : |(transParam c') t'| = (c'.blocksFun t' : ℤ) := by
    rw [transParam_insertBlock_self_eq_deltaParam c t _ hk, insertBlock_blocksFun_self c t _ hk,
      Int.abs_eq_natAbs]
  rw [orbitCount_dietPerm_eraseBlock_of_abs_transParam_eq c' t' heq]
  exact orbitCount_dietPerm_eq_of_blocks (insertBlock_eraseBlock_self c t _ hk)

/-- `applyTreeStep` preserves circularity (`lines 498 & 532`). -/
theorem applyTreeStep_isCircular {c : Σ n, Composition n} {s : TreeStep}
    (hs : IsValidStep c s) (hc : IsCircular c.2) : IsCircular (applyTreeStep c s hs).2 := by
  rw [isCircular_iff] at hc ⊢
  cases s with
  | type1 t => rw [applyTreeStep_type1]; exact (orbitCount_dietPerm_addBlock c.2 _).trans hc
  | type2 t =>
    rw [applyTreeStep_type2]
    exact (orbitCount_insertBlock_deltaParam c.2 _
      (natAbs_deltaParam_pos_of_type2Cond (isValidStep_type2_iff.mp hs).2)).trans hc

private lemma list_lex_set_add {l : List ℕ} {t k : ℕ} (ht : t < l.length) (hk : 0 < k) :
    List.Lex (· < ·) l (l.set t (l[t] + k)) := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a tl ih =>
    cases t with
    | zero => simp only [List.set_cons_zero, List.getElem_cons_zero]; exact List.Lex.rel (by omega)
    | succ t =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at ht
      simp only [List.set_cons_succ, List.getElem_cons_succ]; exact List.Lex.cons (ih ht)

/-- `applyTreeStep` strictly increases in `ShortlexLT`. -/
theorem shortlexLT_applyTreeStep {c : Σ n, Composition n} {s : TreeStep}
    (hs : IsValidStep c s) : ShortlexLT c (applyTreeStep c s hs) := by
  cases s with
  | type1 t =>
    rcases isValidStep_type1_iff.mp hs with ⟨ht, hne⟩; right; rw [applyTreeStep_type1]
    refine ⟨by simp [addBlock_length], ?_⟩
    dsimp only; rw [addBlock_blocks]; exact list_lex_set_add ht (Int.natAbs_pos.mpr hne)
  | type2 t => left; rw [applyTreeStep_type2]; dsimp only; rw [insertBlock_length]; omega

/-- Child edge relation `ValidTreeChild p s c` in the tree of circular compositions. -/
def ValidTreeChild (p : Σ m, Composition m) (s : TreeStep) (c : Σ n, Composition n) : Prop :=
  ∃ hs : IsValidStep p s, applyTreeStep p s hs = c

/-- Definitional expansion of `ValidTreeChild`. -/
lemma validTreeChild_def (p : Σ m, Composition m) (s : TreeStep) (c : Σ n, Composition n) :
    ValidTreeChild p s c = (∃ hs : IsValidStep p s, applyTreeStep p s hs = c) := (rfl)

/-- Characterization of `ValidTreeChild`. -/
lemma validTreeChild_iff {p : Σ m, Composition m} {s : TreeStep} {c : Σ n, Composition n} :
    ValidTreeChild p s c ↔ ∃ hs : IsValidStep p s, applyTreeStep p s hs = c := Iff.rfl

/-- Both parent and child of a `ValidTreeChild` edge have length at least `2`. -/
lemma two_le_length_of_validTreeChild {p c : Σ n, Composition n} {s : TreeStep}
    (h : ValidTreeChild p s c) : 2 ≤ p.2.length ∧ 2 ≤ c.2.length := by
  rcases validTreeChild_iff.mp h with ⟨hs, rfl⟩
  exact ⟨two_le_length_of_isValidStep hs, applyTreeStep_length_ge_two hs⟩

/-- `ValidTreeChild` preserves circularity from parent to child. -/
lemma isCircular_of_validTreeChild {p c : Σ n, Composition n} {s : TreeStep}
    (h : ValidTreeChild p s c) (hp : IsCircular p.2) : IsCircular c.2 := by
  rcases validTreeChild_iff.mp h with ⟨hs, rfl⟩; exact applyTreeStep_isCircular hs hp

/-- `ValidTreeChild` preserves circularity from child back to parent. -/
lemma isCircular_parent_of_validTreeChild {p c : Σ n, Composition n} {s : TreeStep}
    (h : ValidTreeChild p s c) (hc : IsCircular c.2) : IsCircular p.2 := by
  rcases validTreeChild_iff.mp h with ⟨hs, rfl⟩; rw [isCircular_iff] at hc ⊢
  cases s with
  | type1 t => rw [applyTreeStep_type1] at hc; rwa [orbitCount_dietPerm_addBlock] at hc
  | type2 t => rw [applyTreeStep_type2] at hc; rwa [orbitCount_insertBlock_deltaParam] at hc

/-- Every `ValidTreeChild` edge strictly increases in `ShortlexLT`. -/
lemma shortlexLT_of_validTreeChild {p c : Σ n, Composition n} {s : TreeStep}
    (h : ValidTreeChild p s c) : ShortlexLT p c := by
  rcases validTreeChild_iff.mp h with ⟨hs, rfl⟩; exact shortlexLT_applyTreeStep hs

/-- Validity predicate for a step sequence `w : List TreeStep` starting from `c`. -/
def IsValidPathFrom : (Σ n, Composition n) → List TreeStep → Prop
  | _, [] => True
  | c, s :: w => ∃ hs : IsValidStep c s, IsValidPathFrom (applyTreeStep c s hs) w

/-- Base case of `IsValidPathFrom`. -/
@[simp] lemma isValidPathFrom_nil (c : Σ n, Composition n) : IsValidPathFrom c [] := trivial

/-- Cons characterization of `IsValidPathFrom`. -/
@[simp] lemma isValidPathFrom_cons (c : Σ n, Composition n) (s : TreeStep) (w : List TreeStep) :
    IsValidPathFrom c (s :: w) ↔
      ∃ hs : IsValidStep c s, IsValidPathFrom (applyTreeStep c s hs) w := Iff.rfl

/-- Evaluate a valid step sequence `w : List TreeStep` starting from `c`. -/
def evalTreePathFrom :
    ∀ (c : Σ n, Composition n) (w : List TreeStep), IsValidPathFrom c w → Σ n, Composition n
  | c, [], _ => c
  | c, s :: w, h =>
    have hs := (isValidPathFrom_cons c s w).mp h |>.1
    evalTreePathFrom (applyTreeStep c s hs) w ((isValidPathFrom_cons c s w).mp h).2

/-- Base case of `evalTreePathFrom`. -/
@[simp] lemma evalTreePathFrom_nil (c : Σ n, Composition n) (h : IsValidPathFrom c []) :
    evalTreePathFrom c [] h = c := (rfl)

/-- Cons step of `evalTreePathFrom`. -/
lemma evalTreePathFrom_cons (c : Σ n, Composition n) (s : TreeStep) (w : List TreeStep)
    (h : IsValidPathFrom c (s :: w)) :
    evalTreePathFrom c (s :: w) h =
      evalTreePathFrom (applyTreeStep c s ((isValidPathFrom_cons c s w).mp h).1) w
        ((isValidPathFrom_cons c s w).mp h).2 := (rfl)

/-- Snoc characterization of `IsValidPathFrom`. -/
lemma isValidPathFrom_append {c : Σ n, Composition n} {w : List TreeStep} {s : TreeStep} :
    IsValidPathFrom c (w ++ [s]) ↔
      ∃ hw : IsValidPathFrom c w, IsValidStep (evalTreePathFrom c w hw) s := by
  induction w generalizing c with
  | nil =>
    rw [List.nil_append, isValidPathFrom_cons]
    exact ⟨fun ⟨hs, _⟩ ↦ ⟨trivial, hs⟩, fun ⟨_, hs⟩ ↦ ⟨hs, trivial⟩⟩
  | cons s₀ w ih =>
    rw [List.cons_append, isValidPathFrom_cons]
    exact ⟨fun ⟨hs₀, hws⟩ ↦ let ⟨hw, hs⟩ := ih.mp hws; ⟨⟨hs₀, hw⟩, hs⟩,
      fun ⟨h, hs⟩ ↦ ⟨((isValidPathFrom_cons c s₀ w).mp h).1,
        ih.mpr ⟨((isValidPathFrom_cons c s₀ w).mp h).2, hs⟩⟩⟩

/-- Snoc evaluation of `evalTreePathFrom`. -/
lemma evalTreePathFrom_append {c : Σ n, Composition n} (w : List TreeStep) (s : TreeStep)
    (hw : IsValidPathFrom c w) (hs : IsValidStep (evalTreePathFrom c w hw) s)
    (hws : IsValidPathFrom c (w ++ [s])) :
    evalTreePathFrom c (w ++ [s]) hws = applyTreeStep (evalTreePathFrom c w hw) s hs := by
  induction w generalizing c with
  | nil => rfl
  | cons s₀ w ih =>
    have hw' := ((isValidPathFrom_cons c s₀ w).mp hw).2
    change evalTreePathFrom c (s₀ :: (w ++ [s])) hws = _
    rw [evalTreePathFrom_cons]
    exact ih hw' hs (isValidPathFrom_append.mpr ⟨hw', hs⟩)

/-- Validity of a path `w : List TreeStep` from the root `(1, 1)`. -/
def IsValidPath (w : List TreeStep) : Prop := IsValidPathFrom ⟨2, Composition.ones 2⟩ w

/-- Definitional expansion of `IsValidPath`. -/
lemma isValidPath_iff (w : List TreeStep) :
    IsValidPath w ↔ IsValidPathFrom ⟨2, Composition.ones 2⟩ w := Iff.rfl

/-- The empty path `[]` is always valid. -/
@[simp] lemma isValidPath_nil : IsValidPath [] := trivial

/-- Evaluate a valid path `w : List TreeStep` from root `(1, 1)`. -/
def evalTreePath (w : List TreeStep) (hw : IsValidPath w) : Σ n, Composition n :=
  evalTreePathFrom ⟨2, Composition.ones 2⟩ w hw

/-- Definitional expansion of `evalTreePath`. -/
lemma evalTreePath_def (w : List TreeStep) (hw : IsValidPath w) :
    evalTreePath w hw = evalTreePathFrom ⟨2, Composition.ones 2⟩ w ((isValidPath_iff w).mp hw) :=
  (rfl)

/-- Snoc characterization of `IsValidPath`. -/
lemma isValidPath_append {w : List TreeStep} {s : TreeStep} :
    IsValidPath (w ++ [s]) ↔ ∃ hw : IsValidPath w, IsValidStep (evalTreePath w hw) s :=
  isValidPathFrom_append

/-- At `[]`, `evalTreePath` returns the root `(1, 1)`. -/
@[simp] lemma evalTreePath_nil (hw : IsValidPath []) :
    evalTreePath [] hw = ⟨2, Composition.ones 2⟩ := (rfl)

/-- Snoc evaluation of `evalTreePath`. -/
lemma evalTreePath_append (w : List TreeStep) (s : TreeStep)
    (hw : IsValidPath w) (hs : IsValidStep (evalTreePath w hw) s) (hws : IsValidPath (w ++ [s])) :
    evalTreePath (w ++ [s]) hws = applyTreeStep (evalTreePath w hw) s hs :=
  evalTreePathFrom_append w s hw hs hws

/-- Every node along a valid path has length at least `2`. -/
theorem evalTreePath_length_ge_two (w : List TreeStep) (hw : IsValidPath w) :
    2 ≤ (evalTreePath w hw).2.length := by
  induction w using List.reverseRecOn with
  | nil => rw [evalTreePath_nil]; simp
  | append_singleton w s _ =>
    obtain ⟨hw', hs⟩ := isValidPath_append.mp hw
    rw [evalTreePath_append w s hw' hs hw]; exact applyTreeStep_length_ge_two hs

/-- Every composition appearing in the tree of circular compositions is circular (`line 683`). -/
theorem evalTreePath_isCircular (w : List TreeStep) (hw : IsValidPath w) :
    IsCircular (evalTreePath w hw).2 := by
  induction w using List.reverseRecOn with
  | nil => rw [evalTreePath_nil]; exact isCircular_ones_two
  | append_singleton w s ih =>
    obtain ⟨hw', hs⟩ := isValidPath_append.mp hw
    rw [evalTreePath_append w s hw' hs hw]; exact applyTreeStep_isCircular hs (ih hw')

private lemma addBlock_blocks_congr {n₁ n₂ : ℕ} {c₁ : Composition n₁} {c₂ : Composition n₂}
    (heq : (⟨n₁, c₁⟩ : Σ n, Composition n) = ⟨n₂, c₂⟩) {t : ℕ}
    (ht₁ : t < c₁.length) (ht₂ : t < c₂.length) :
    (addBlock c₁ ⟨t, ht₁⟩ (transParam c₁ ⟨t, ht₁⟩).natAbs).blocks =
      (addBlock c₂ ⟨t, ht₂⟩ (transParam c₂ ⟨t, ht₂⟩).natAbs).blocks := by
  obtain ⟨rfl, hc⟩ := Sigma.ext_iff.mp heq
  cases eq_of_heq hc
  rfl

/-- Embedding of the Raney / Calkin–Wilf tree into the tree of circular compositions. -/
theorem calkinWilf_eq_evalTreePath (w : List Bool) :
    ∃ hw : IsValidPath (w.map fun b ↦ if b then TreeStep.type1 0 else TreeStep.type1 1),
      evalTreePath (w.map fun b ↦ if b then TreeStep.type1 0 else TreeStep.type1 1) hw =
        calkinWilfPairToComp w := by
  induction w using List.reverseRecOn with
  | nil => refine ⟨trivial, by simp⟩
  | append_singleton w b ih =>
    obtain ⟨hw, heq⟩ := ih
    rw [List.map_append, List.map_singleton]
    have hpos := CalkinWilf.pair_pos w
    cases b
    · rw [ite_eq_right_iff.mpr (by decide)]
      have hs0 : IsValidStep (calkinWilfPairToComp w) (TreeStep.type1 1) := by
        refine ⟨by simp, ?_⟩
        have htp := transParam_compTwo_one _ _ hpos.1 hpos.2
        change transParam (compTwo _ _ hpos.1 hpos.2) ⟨1, by simp⟩ ≠ 0; rw [htp]; omega
      have hs : IsValidStep (evalTreePath _ hw) (TreeStep.type1 1) := by rwa [heq]
      have hws : IsValidPath (_ ++ [TreeStep.type1 1]) := isValidPath_append.mpr ⟨hw, hs⟩
      refine ⟨hws, ?_⟩
      rw [evalTreePath_append _ _ hw hs hws, applyTreeStep_type1]
      apply composition_ext_blocks
      exact (addBlock_blocks_congr heq (isValidStep_type1_iff.mp hs).1
        (by simp : 1 < (calkinWilfPairToComp w).2.length)).trans
        (calkinWilfPairToComp_append_false w).symm
    · rw [ite_eq_left_iff.mpr (by decide)]
      have hs0 : IsValidStep (calkinWilfPairToComp w) (TreeStep.type1 0) := by
        refine ⟨by simp, ?_⟩
        have htp := transParam_compTwo_zero _ _ hpos.1 hpos.2
        change transParam (compTwo _ _ hpos.1 hpos.2) ⟨0, by simp⟩ ≠ 0; rw [htp]; omega
      have hs : IsValidStep (evalTreePath _ hw) (TreeStep.type1 0) := by rwa [heq]
      have hws : IsValidPath (_ ++ [TreeStep.type1 0]) := isValidPath_append.mpr ⟨hw, hs⟩
      refine ⟨hws, ?_⟩
      rw [evalTreePath_append _ _ hw hs hws, applyTreeStep_type1]
      apply composition_ext_blocks
      exact (addBlock_blocks_congr heq (isValidStep_type1_iff.mp hs).1
        (by simp : 0 < (calkinWilfPairToComp w).2.length)).trans
        (calkinWilfPairToComp_append_true w).symm

end TreeDefinition

section WorkedExamplesTree

/-- The composition `(1, 1, 2)` of `4` from Figures 3–4 (`line 502`). -/
def comp112 : Composition 4 := compThree 1 1 2 (by decide) (by decide) (by decide)

/-- Blocks of `comp112`. -/
@[simp] lemma comp112_blocks : comp112.blocks = [1, 1, 2] := (rfl)

/-- Length of `comp112`. -/
@[simp] lemma comp112_length : comp112.length = 3 := (rfl)

/-- The composition `(1, 1, 4)` of `6` from Figures 3–4 (`line 502`). -/
def comp114 : Composition 6 := compThree 1 1 4 (by decide) (by decide) (by decide)

/-- Blocks of `comp114`. -/
@[simp] lemma comp114_blocks : comp114.blocks = [1, 1, 4] := (rfl)

/-- Length of `comp114`. -/
@[simp] lemma comp114_length : comp114.length = 3 := (rfl)

/-- The composition `(1, 1, 2, 4)` of `8` from Figures 3–4 (`line 496`). -/
def comp1124 : Composition 8 where
  blocks := [1, 1, 2, 4]
  blocks_pos {i} hi := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  blocks_sum := by decide

/-- Blocks of `comp1124`. -/
@[simp] lemma comp1124_blocks : comp1124.blocks = [1, 1, 2, 4] := (rfl)

/-- Length of `comp1124`. -/
@[simp] lemma comp1124_length : comp1124.length = 4 := (rfl)

/-- Translation vector of `(1, 1, 2, 4)`: `(7, 5, 2, -4)` (Figure 3, `line 518`). -/
theorem transParam_comp1124 :
    (fun i : Fin 4 ↦ transParam comp1124 (Fin.cast (by decide : 4 = comp1124.length) i)) =
      ![7, 5, 2, -4] := by
  ext i; rw [transParam_eq_sub_sizeUpTo]
  fin_cases i <;> simp [comp1124, Composition.length, Composition.sizeUpTo]

/-- Vector of `δ`-parameters of `(1, 1, 2, 4)`: `(8, 6, 4, 0, -8)` (Figure 3, `line 518`). -/
theorem deltaParam_comp1124 :
    (fun t : Fin 5 ↦
      deltaParam comp1124 (Fin.cast (by decide : 5 = comp1124.length + 1) t)) =
      ![8, 6, 4, 0, -8] := by
  ext t; rw [deltaParam_def]
  fin_cases t <;> simp [comp1124, Composition.length, Composition.sizeUpTo]

/-- `(1, 1, 2, 4)` is a valid Type 2 child of `(1, 1, 2)` at `t = 3` (`line 557`). -/
theorem validTreeChild_comp112_comp1124 :
    ValidTreeChild ⟨4, comp112⟩ (TreeStep.type2 3) ⟨8, comp1124⟩ := by
  have hdel : deltaParam comp112 ⟨3, by decide⟩ = -4 := by
    rw [deltaParam_def]; dsimp only; rw [Composition.sizeUpTo, comp112_blocks]; decide
  have hcond : Type2Cond comp112 ⟨3, by decide⟩ := by
    rw [type2Cond_def]; right; refine ⟨by decide, ?_⟩
    have hbf : comp112.blocksFun ⟨(⟨3, by decide⟩ : Fin (comp112.length + 1)).1 - 1,
        by decide⟩ = 2 := rfl
    rw [hbf, hdel]; decide
  refine ⟨⟨by decide, hcond⟩, composition_ext_blocks ?_⟩
  change (insertBlock comp112 ⟨3, by decide⟩ (deltaParam comp112 ⟨3, by decide⟩).natAbs
    _).blocks = comp1124.blocks
  rw [insertBlock_blocks, hdel]; rfl

/-- `(1, 1, 2, 4)` is NOT a valid Type 2 child of `(1, 1, 4)` at `t = 2` (`line 557`). -/
theorem not_validTreeChild_comp114_comp1124 :
    ¬ IsValidStep ⟨6, comp114⟩ (TreeStep.type2 2) ∧
      ¬ ValidTreeChild ⟨6, comp114⟩ (TreeStep.type2 2) ⟨8, comp1124⟩ := by
  have hnot : ¬ IsValidStep ⟨6, comp114⟩ (TreeStep.type2 2) := by
    rw [isValidStep_type2_iff]; rintro ⟨ht, hcond⟩
    rw [show (⟨2, ht⟩ : Fin (comp114.length + 1)) = ⟨2, by decide⟩ from Fin.ext rfl,
      type2Cond_def] at hcond
    have hdel : deltaParam comp114 ⟨2, by decide⟩ = 2 := by
      rw [deltaParam_def]; dsimp only; rw [Composition.sizeUpTo, comp114_blocks]; decide
    rcases hcond with ⟨ht', hlt⟩ | ⟨ht', hlt⟩
    · have hbf : comp114.blocksFun ⟨2, ht'⟩ = 4 := rfl; rw [hbf, hdel] at hlt; omega
    · have hidx : (⟨(⟨2, by decide⟩ : Fin (comp114.length + 1)).1 - 1, by
          have := (⟨2, by decide⟩ : Fin (comp114.length + 1)).isLt; omega⟩ :
          Fin comp114.length) = ⟨1, by decide⟩ := Fin.ext rfl
      have hbf : comp114.blocksFun ⟨1, by decide⟩ = 1 := rfl; rw [hidx, hbf, hdel] at hlt; omega
  exact ⟨hnot, fun ⟨hs, _⟩ ↦ hnot hs⟩

/-- Explicit tree path `[.type2 2, .type2 3]` reaching `(1, 1, 2, 4)` from `(1, 1)`. -/
theorem evalTreePath_comp1124 :
    ∃ hw : IsValidPath [TreeStep.type2 2, TreeStep.type2 3],
      evalTreePath [TreeStep.type2 2, TreeStep.type2 3] hw = ⟨8, comp1124⟩ := by
  have hs0 : IsValidStep ⟨2, Composition.ones 2⟩ (TreeStep.type2 2) :=
    ⟨by decide, type2Cond_last (by simp)⟩
  have hstep0 : applyTreeStep ⟨2, Composition.ones 2⟩ (TreeStep.type2 2) hs0 = ⟨4, comp112⟩ := by
    apply composition_ext_blocks
    change (insertBlock (Composition.ones 2) ⟨2, by decide⟩
      (deltaParam (Composition.ones 2) ⟨2, by decide⟩).natAbs _).blocks = comp112.blocks
    have hdel : deltaParam (Composition.ones 2) ⟨2, by decide⟩ = -2 := by
      rw [deltaParam_def]; simp [Composition.sizeUpTo]
    rw [insertBlock_blocks, hdel]; rfl
  rcases validTreeChild_comp112_comp1124 with ⟨hs1, hstep1⟩
  have hw : IsValidPath [TreeStep.type2 2, TreeStep.type2 3] :=
    (isValidPath_iff _).mpr ((isValidPathFrom_cons _ _ _).mpr
      ⟨hs0, by rw [hstep0]; exact ⟨hs1, trivial⟩⟩)
  refine ⟨hw, ?_⟩
  rw [evalTreePath_def, evalTreePathFrom_cons]
  have h1 : applyTreeStep ⟨2, Composition.ones 2⟩ (TreeStep.type2 2)
      ((isValidPathFrom_cons _ _ _).mp ((isValidPath_iff _).mp hw)).1 = ⟨4, comp112⟩ := hstep0
  simp only [h1]; rw [evalTreePathFrom_cons, evalTreePathFrom_nil]; exact hstep1

/-- `(1, 1, 2, 4)` is circular (as a node in the tree of circular compositions). -/
theorem isCircular_comp1124 : IsCircular comp1124 := by
  obtain ⟨hw, heq⟩ := evalTreePath_comp1124; have h := evalTreePath_isCircular _ hw; rwa [heq] at h

end WorkedExamplesTree

end Papers.arxiv_1810_13000
