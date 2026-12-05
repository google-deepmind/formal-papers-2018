module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Supantha Pandit, "Covering
   and Packing of Rectilinear Subdivision", arXiv:1809.07214, https://arxiv.org/abs/1809.07214.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_07214.StabbingHardnessGeom

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Canonical Shifted Stabbing Points for `Stabbing-Subdivision`

Defines the shifted canonical stabbing sets `stabVarPoints` (`P^i_1` and `P^i_2` with one point kept
on `h₂`/`h₃` for `R₅` and all remaining unextended points shifted to `h₁`/`h₄`) and proves that
they stab every variable rectangle and every satisfied clause rectangle.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

/-! ### 4. Completeness for ALL Bounded Rectilinear Faces -/

/-- Canonical shifted stabbing point set `P^i_1` (`σ i = true`) or `P^i_2` (`σ i = false`) of
cardinality `4m + 2` for variable gadget `i`, placing one point on `h₂`/`h₃` (to stab `R₅`) and all
other unextended points on `h₁`/`h₄` (to stab every outer rectilinear face). -/
noncomputable def stabVarPoints (φ : RP3SATInstance) (_hval : IsValidRP3SAT φ)
    (σ : ℕ → Bool) (i : ℕ) : Finset (ℝ × ℝ) := by
  classical
  let m := φ.clauses.length
  let x0 := stabX0 m i
  let shiftTop : Bool :=
    decide (∀ c ∈ φ.clauses, c.side = true → clauseTouches c i = true → portRank φ i c + 1 < m)
  let topPt : Fin (2 * m + 1) → ℝ × ℝ := fun u =>
    if σ i then
      if u.1 = 2 * m ∧ shiftTop = true then (((x0 + 4 * (m : ℤ) + 1 : ℤ) : ℝ), 2)
      else if u.1 % 2 = 1 then
        (((x0 + 2 * (u.1 : ℤ) + 1 : ℤ) : ℝ), (stabTopHeight φ i (2 * u.1 - 1) : ℝ))
      else (((x0 + 2 * (u.1 : ℤ) + 1 : ℤ) : ℝ), 3)
    else
      if u.1 = 2 * m ∧ shiftTop = true then (((x0 + 4 * (m : ℤ) + 2 : ℤ) : ℝ), 2)
      else if u.1 % 2 = 1 then
        (((x0 + 2 * (u.1 : ℤ) + 2 : ℤ) : ℝ), (stabTopHeight φ i (2 * u.1 + 1) : ℝ))
      else (((x0 + 2 * (u.1 : ℤ) + 2 : ℤ) : ℝ), 3)
  let botPt : Fin (2 * m + 1) → ℝ × ℝ := fun u =>
    if σ i then
      if u.1 = 2 * m ∧ shiftTop = false then (((x0 + 4 * (m : ℤ) + 2 : ℤ) : ℝ), 1)
      else if u.1 % 2 = 1 then
        (((x0 + 2 * (u.1 : ℤ) + 2 : ℤ) : ℝ), (stabBotDepth φ i (2 * u.1 + 1) : ℝ))
      else (((x0 + 2 * (u.1 : ℤ) + 2 : ℤ) : ℝ), 0)
    else
      if u.1 = 2 * m ∧ shiftTop = false then (((x0 + 4 * (m : ℤ) + 1 : ℤ) : ℝ), 1)
      else if u.1 % 2 = 1 then
        (((x0 + 2 * (u.1 : ℤ) + 1 : ℤ) : ℝ), (stabBotDepth φ i (2 * u.1 - 1) : ℝ))
      else (((x0 + 2 * (u.1 : ℤ) + 1 : ℤ) : ℝ), 0)
  exact (Finset.univ.image topPt) ∪ (Finset.univ.image botPt)

lemma card_stabVarPoints_le (φ : RP3SATInstance) (hval : IsValidRP3SAT φ)
    (σ : ℕ → Bool) (i : ℕ) :
    (stabVarPoints φ hval σ i).card ≤ 4 * φ.clauses.length + 2 := by
  classical
  unfold stabVarPoints
  calc _ ≤ (Finset.univ.image _).card + (Finset.univ.image _).card := Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin (2 * φ.clauses.length + 1))).card +
        (Finset.univ : Finset (Fin (2 * φ.clauses.length + 1))).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 4 * φ.clauses.length + 2 := by simp; omega

lemma mem_stabVarPoints_top_true {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {σ : ℕ → Bool} {i : ℕ} (hσ : σ i = true) {u : ℕ} (hu : u < 2 * φ.clauses.length + 1) :
    let m := φ.clauses.length
    let x0 := stabX0 m i
    let shiftTop : Bool :=
      decide (∀ c ∈ φ.clauses, c.side = true → clauseTouches c i = true → portRank φ i c + 1 < m)
    (if u = 2 * m ∧ shiftTop = true then (((x0 + 4 * (m : ℤ) + 1 : ℤ) : ℝ), 2)
     else if u % 2 = 1 then
       (((x0 + 2 * (u : ℤ) + 1 : ℤ) : ℝ), (stabTopHeight φ i (2 * u - 1) : ℝ))
     else (((x0 + 2 * (u : ℤ) + 1 : ℤ) : ℝ), 3)) ∈ stabVarPoints φ hval σ i := by
  classical
  unfold stabVarPoints
  apply Finset.mem_union_left
  refine Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, ?_⟩
  simp [hσ]

lemma mem_stabVarPoints_top_false {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {σ : ℕ → Bool} {i : ℕ} (hσ : σ i = false) {u : ℕ} (hu : u < 2 * φ.clauses.length + 1) :
    let m := φ.clauses.length
    let x0 := stabX0 m i
    let shiftTop : Bool :=
      decide (∀ c ∈ φ.clauses, c.side = true → clauseTouches c i = true → portRank φ i c + 1 < m)
    (if u = 2 * m ∧ shiftTop = true then (((x0 + 4 * (m : ℤ) + 2 : ℤ) : ℝ), 2)
     else if u % 2 = 1 then
       (((x0 + 2 * (u : ℤ) + 2 : ℤ) : ℝ), (stabTopHeight φ i (2 * u + 1) : ℝ))
     else (((x0 + 2 * (u : ℤ) + 2 : ℤ) : ℝ), 3)) ∈ stabVarPoints φ hval σ i := by
  classical
  unfold stabVarPoints
  apply Finset.mem_union_left
  refine Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, ?_⟩
  simp [hσ]

lemma mem_stabVarPoints_bot_true {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {σ : ℕ → Bool} {i : ℕ} (hσ : σ i = true) {u : ℕ} (hu : u < 2 * φ.clauses.length + 1) :
    let m := φ.clauses.length
    let x0 := stabX0 m i
    let shiftTop : Bool :=
      decide (∀ c ∈ φ.clauses, c.side = true → clauseTouches c i = true → portRank φ i c + 1 < m)
    (if u = 2 * m ∧ shiftTop = false then (((x0 + 4 * (m : ℤ) + 2 : ℤ) : ℝ), 1)
     else if u % 2 = 1 then
       (((x0 + 2 * (u : ℤ) + 2 : ℤ) : ℝ), (stabBotDepth φ i (2 * u + 1) : ℝ))
     else (((x0 + 2 * (u : ℤ) + 2 : ℤ) : ℝ), 0)) ∈ stabVarPoints φ hval σ i := by
  classical
  unfold stabVarPoints
  apply Finset.mem_union_right
  refine Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, ?_⟩
  simp [hσ]

lemma mem_stabVarPoints_bot_false {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {σ : ℕ → Bool} {i : ℕ} (hσ : σ i = false) {u : ℕ} (hu : u < 2 * φ.clauses.length + 1) :
    let m := φ.clauses.length
    let x0 := stabX0 m i
    let shiftTop : Bool :=
      decide (∀ c ∈ φ.clauses, c.side = true → clauseTouches c i = true → portRank φ i c + 1 < m)
    (if u = 2 * m ∧ shiftTop = false then (((x0 + 4 * (m : ℤ) + 1 : ℤ) : ℝ), 1)
     else if u % 2 = 1 then
       (((x0 + 2 * (u : ℤ) + 1 : ℤ) : ℝ), (stabBotDepth φ i (2 * u - 1) : ℝ))
     else (((x0 + 2 * (u : ℤ) + 1 : ℤ) : ℝ), 0)) ∈ stabVarPoints φ hval σ i := by
  classical
  unfold stabVarPoints
  apply Finset.mem_union_right
  refine Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, ?_⟩
  simp [hσ]

lemma stabVarPoints_stabs_var_rects {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    (σ : ℕ → Bool) {i : ℕ} :
    let m := φ.clauses.length
    let x0 := stabX0 m i
    let P := stabVarPoints φ hval σ i
    (∃ p ∈ P, p ∈ intRect x0 (x0 + 1) 0 3) ∧
    (∃ p ∈ P, p ∈ intRect (x0 + 4 * (m : ℤ) + 2) (x0 + 4 * (m : ℤ) + 3) 0 3) ∧
    (∃ p ∈ P, p ∈ intRect (x0 + 1) (x0 + 4 * (m : ℤ) + 2) 1 2) ∧
    (∀ j < 4 * m + 1, ∃ p ∈ P, p ∈ intRect (x0 + 1 + (j : ℤ)) (x0 + 2 + (j : ℤ)) 2
      (stabTopHeight φ i j)) ∧
    (∀ j < 4 * m + 1, ∃ p ∈ P, p ∈ intRect (x0 + 1 + (j : ℤ)) (x0 + 2 + (j : ℤ))
      (stabBotDepth φ i j) 1) := by
  dsimp only
  have hm := hval.2.1
  let m := φ.clauses.length
  let x0 := stabX0 m i
  let shiftTop : Bool :=
    decide (∀ c ∈ φ.clauses, c.side = true → clauseTouches c i = true → portRank φ i c + 1 < m)
  cases hσ : σ i
  · -- σ i = false
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨_, mem_stabVarPoints_bot_false hval hσ (u := 0) (by omega), ?_⟩
      split_ifs with h1 h2
      · omega
      · simp at h2
      · simp only [mem_intRect_iff, Nat.cast_zero, mul_zero, add_zero]
        exact ⟨⟨by exact_mod_cast (show x0 ≤ x0 + 1 by omega), le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩
    · refine ⟨_, mem_stabVarPoints_top_false hval hσ (u := 2 * m) (by omega), ?_⟩
      split_ifs with h1 h2
      · simp only [mem_intRect_iff]
        exact ⟨⟨le_rfl, by exact_mod_cast (show x0 + 4 * (m : ℤ) + 2 ≤
          x0 + 4 * (m : ℤ) + 3 by omega)⟩, ⟨by norm_num, by norm_num⟩⟩
      · omega
      · simp only [mem_intRect_iff]
        have hx_eq : x0 + 2 * ((2 * m : ℕ) : ℤ) + 2 = x0 + 4 * (m : ℤ) + 2 := by push_cast; ring
        rw [hx_eq]
        exact ⟨⟨le_rfl, by exact_mod_cast (show x0 + 4 * (m : ℤ) + 2 ≤
          x0 + 4 * (m : ℤ) + 3 by omega)⟩, ⟨by norm_num, by norm_num⟩⟩
    · by_cases hst : shiftTop = true
      · refine ⟨_, mem_stabVarPoints_top_false hval hσ (u := 2 * m) (by omega), ?_⟩
        split_ifs with h1
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (show x0 + 1 ≤ x0 + 4 * (m : ℤ) + 2 by omega), le_rfl⟩,
            ⟨by norm_num, by norm_num⟩⟩
        · exact (h1 ⟨rfl, hst⟩).elim
        · exact (h1 ⟨rfl, hst⟩).elim
      · have hstf : shiftTop = false := by cases h : shiftTop <;> simp_all
        refine ⟨_, mem_stabVarPoints_bot_false hval hσ (u := 2 * m) (by omega), ?_⟩
        split_ifs with h1
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (show x0 + 1 ≤ x0 + 4 * (m : ℤ) + 1 by omega),
            by exact_mod_cast (show x0 + 4 * (m : ℤ) + 1 ≤ x0 + 4 * (m : ℤ) + 2 by omega)⟩,
            ⟨by norm_num, by norm_num⟩⟩
        · exact (h1 ⟨rfl, hstf⟩).elim
        · exact (h1 ⟨rfl, hstf⟩).elim
    · intro j hj
      let u := j / 2
      have hu : u < 2 * m + 1 := by omega
      refine ⟨_, mem_stabVarPoints_top_false hval hσ hu, ?_⟩
      have hge := stabTopHeight_ge_three hval i j
      split_ifs with hlast hodd
      · simp only [mem_intRect_iff]
        have hj4m : j = 4 * m := by omega
        subst hj4m
        have hx1 : x0 + 1 + ((4 * m : ℕ) : ℤ) ≤ x0 + 4 * (m : ℤ) + 2 := by push_cast; omega
        have hx2 : x0 + 4 * (m : ℤ) + 2 ≤ x0 + 2 + ((4 * m : ℕ) : ℤ) := by push_cast; omega
        exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
          ⟨le_rfl, by exact_mod_cast (show (2 : ℤ) ≤ stabTopHeight φ i (4 * m) by omega)⟩⟩
      · simp only [mem_intRect_iff]
        have hx1 : x0 + 1 + (j : ℤ) ≤ x0 + 2 * (u : ℤ) + 2 := by omega
        have hx2 : x0 + 2 * (u : ℤ) + 2 ≤ x0 + 2 + (j : ℤ) := by omega
        have hH_le : stabTopHeight φ i (2 * u + 1) ≤ stabTopHeight φ i j := by
          by_cases hj_eq : j = 2 * u + 1
          · rw [hj_eq]
          · have hj2u : j = 2 * u := by omega
            have hp : ∃ p, u = 2 * p + 1 := ⟨u / 2, by omega⟩
            rcases hp with ⟨p, hp⟩
            rcases stabTopHeight_cases hval i (2 * u + 1) with h3 | ⟨c, hc, hm_c, hH⟩
            · rw [h3]; exact hge
            · obtain ⟨hs_c, ht_c, hj_c, hpos, hneg⟩ := stabTopMatch_port_eq hm_c
              have hpr : portRank φ i c = p := by omega
              have hpol : clausePol c i = false := by
                cases hcp : clausePol c i
                · rfl
                · have := hpos hcp; omega
              have hmatch_j : stabTopMatch φ i j c = true := by
                simp only [stabTopMatch_eq]
                simp only [hs_c, ht_c, hpol, hpr, Bool.and_self, Bool.true_and,
                  Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
                left; omega
              rw [hH, stabTopHeight_eq_of_match hval hc hmatch_j]
        have hge' := stabTopHeight_ge_three hval i (2 * u + 1)
        exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
          ⟨by exact_mod_cast (show (2 : ℤ) ≤ stabTopHeight φ i (2 * u + 1) by omega),
           by exact_mod_cast hH_le⟩⟩
      · simp only [mem_intRect_iff]
        have hx1 : x0 + 1 + (j : ℤ) ≤ x0 + 2 * (u : ℤ) + 2 := by omega
        have hx2 : x0 + 2 * (u : ℤ) + 2 ≤ x0 + 2 + (j : ℤ) := by omega
        exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
          ⟨by norm_num, by exact_mod_cast hge⟩⟩
    · intro j hj
      let u := (j + 1) / 2
      have hu : u < 2 * m + 1 := by omega
      refine ⟨_, mem_stabVarPoints_bot_false hval hσ hu, ?_⟩
      have hle := stabBotDepth_le_zero hval i j
      split_ifs with hlast hodd
      · simp only [mem_intRect_iff]
        have hx1 : x0 + 1 + (j : ℤ) ≤ x0 + 4 * (m : ℤ) + 1 := by omega
        have hx2 : x0 + 4 * (m : ℤ) + 1 ≤ x0 + 2 + (j : ℤ) := by omega
        exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
          ⟨by exact_mod_cast (show stabBotDepth φ i j ≤ 1 by omega), by norm_num⟩⟩
      · simp only [mem_intRect_iff]
        have hx1 : x0 + 1 + (j : ℤ) ≤ x0 + 2 * (u : ℤ) + 1 := by omega
        have hx2 : x0 + 2 * (u : ℤ) + 1 ≤ x0 + 2 + (j : ℤ) := by omega
        have hD_ge : stabBotDepth φ i j ≤ stabBotDepth φ i (2 * u - 1) := by
          by_cases hj_eq : j = 2 * u - 1
          · rw [hj_eq]
          · have hj2u : j = 2 * u := by omega
            have hp : ∃ p, u = 2 * p + 1 := ⟨u / 2, by omega⟩
            rcases hp with ⟨p, hp⟩
            rcases stabBotDepth_cases hval i (2 * u - 1) with h0 | ⟨c, hc, hm_c, hD⟩
            · rw [h0]; exact hle
            · obtain ⟨hs_c, ht_c, hj_c, hpos, hneg⟩ := stabBotMatch_port_eq hm_c
              have hpr : portRank φ i c = p := by omega
              have hpol : clausePol c i = false := by
                cases hcp : clausePol c i
                · rfl
                · have := hpos hcp; omega
              have hmatch_j : stabBotMatch φ i j c = true := by
                simp only [stabBotMatch_eq]
                simp only [hs_c, ht_c, hpol, hpr, Bool.not_false, Bool.and_self, Bool.true_and,
                  Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
                right; omega
              rw [hD, stabBotDepth_eq_of_match hval hc hmatch_j]
        have hle' := stabBotDepth_le_zero hval i (2 * u - 1)
        exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
          ⟨by exact_mod_cast hD_ge,
           by exact_mod_cast (show stabBotDepth φ i (2 * u - 1) ≤ 1 by omega)⟩⟩
      · simp only [mem_intRect_iff]
        have hx1 : x0 + 1 + (j : ℤ) ≤ x0 + 2 * (u : ℤ) + 1 := by omega
        have hx2 : x0 + 2 * (u : ℤ) + 1 ≤ x0 + 2 + (j : ℤ) := by omega
        exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
          ⟨by exact_mod_cast hle, by norm_num⟩⟩
  · -- σ i = true
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨_, mem_stabVarPoints_top_true hval hσ (u := 0) (by omega), ?_⟩
      split_ifs with h1 h2
      · omega
      · simp at h2
      · simp only [mem_intRect_iff, Nat.cast_zero, mul_zero, add_zero]
        exact ⟨⟨by exact_mod_cast (show x0 ≤ x0 + 1 by omega), le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩
    · refine ⟨_, mem_stabVarPoints_bot_true hval hσ (u := 2 * m) (by omega), ?_⟩
      split_ifs with h1 h2
      · simp only [mem_intRect_iff]
        exact ⟨⟨le_rfl, by exact_mod_cast (show x0 + 4 * (m : ℤ) + 2 ≤
          x0 + 4 * (m : ℤ) + 3 by omega)⟩, ⟨by norm_num, by norm_num⟩⟩
      · omega
      · simp only [mem_intRect_iff]
        have hx_eq : x0 + 2 * ((2 * m : ℕ) : ℤ) + 2 = x0 + 4 * (m : ℤ) + 2 := by push_cast; ring
        rw [hx_eq]
        exact ⟨⟨le_rfl, by exact_mod_cast (show x0 + 4 * (m : ℤ) + 2 ≤
          x0 + 4 * (m : ℤ) + 3 by omega)⟩, ⟨by norm_num, by norm_num⟩⟩
    · by_cases hst : shiftTop = true
      · refine ⟨_, mem_stabVarPoints_top_true hval hσ (u := 2 * m) (by omega), ?_⟩
        split_ifs with h1
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (show x0 + 1 ≤ x0 + 4 * (m : ℤ) + 1 by omega),
            by exact_mod_cast (show x0 + 4 * (m : ℤ) + 1 ≤ x0 + 4 * (m : ℤ) + 2 by omega)⟩,
            ⟨by norm_num, by norm_num⟩⟩
        · exact (h1 ⟨rfl, hst⟩).elim
        · exact (h1 ⟨rfl, hst⟩).elim
      · have hstf : shiftTop = false := by cases h : shiftTop <;> simp_all
        refine ⟨_, mem_stabVarPoints_bot_true hval hσ (u := 2 * m) (by omega), ?_⟩
        split_ifs with h1
        · simp only [mem_intRect_iff]
          exact ⟨⟨by exact_mod_cast (show x0 + 1 ≤ x0 + 4 * (m : ℤ) + 2 by omega), le_rfl⟩,
            ⟨by norm_num, by norm_num⟩⟩
        · exact (h1 ⟨rfl, hstf⟩).elim
        · exact (h1 ⟨rfl, hstf⟩).elim
    · intro j hj
      let u := (j + 1) / 2
      have hu : u < 2 * m + 1 := by omega
      refine ⟨_, mem_stabVarPoints_top_true hval hσ hu, ?_⟩
      have hge := stabTopHeight_ge_three hval i j
      split_ifs with hlast hodd
      · simp only [mem_intRect_iff]
        have hx1 : x0 + 1 + (j : ℤ) ≤ x0 + 4 * (m : ℤ) + 1 := by omega
        have hx2 : x0 + 4 * (m : ℤ) + 1 ≤ x0 + 2 + (j : ℤ) := by omega
        exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
          ⟨le_rfl, by exact_mod_cast (show (2 : ℤ) ≤ stabTopHeight φ i j by omega)⟩⟩
      · simp only [mem_intRect_iff]
        have hx1 : x0 + 1 + (j : ℤ) ≤ x0 + 2 * (u : ℤ) + 1 := by omega
        have hx2 : x0 + 2 * (u : ℤ) + 1 ≤ x0 + 2 + (j : ℤ) := by omega
        have hH_le : stabTopHeight φ i (2 * u - 1) ≤ stabTopHeight φ i j := by
          by_cases hj_eq : j = 2 * u - 1
          · rw [hj_eq]
          · have hj2u : j = 2 * u := by omega
            have hp : ∃ p, u = 2 * p + 1 := ⟨u / 2, by omega⟩
            rcases hp with ⟨p, hp⟩
            rcases stabTopHeight_cases hval i (2 * u - 1) with h3 | ⟨c, hc, hm_c, hH⟩
            · rw [h3]; exact hge
            · obtain ⟨hs_c, ht_c, hj_c, hpos, hneg⟩ := stabTopMatch_port_eq hm_c
              have hpr : portRank φ i c = p := by omega
              have hpol : clausePol c i = true := by
                cases hcp : clausePol c i
                · have := hneg hcp; omega
                · rfl
              have hmatch_j : stabTopMatch φ i j c = true := by
                simp only [stabTopMatch_eq]
                simp only [hs_c, ht_c, hpol, hpr, Bool.and_self, Bool.true_and,
                  ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
                right; omega
              rw [hH, stabTopHeight_eq_of_match hval hc hmatch_j]
        have hge' := stabTopHeight_ge_three hval i (2 * u - 1)
        exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
          ⟨by exact_mod_cast (show (2 : ℤ) ≤ stabTopHeight φ i (2 * u - 1) by omega),
           by exact_mod_cast hH_le⟩⟩
      · simp only [mem_intRect_iff]
        have hx1 : x0 + 1 + (j : ℤ) ≤ x0 + 2 * (u : ℤ) + 1 := by omega
        have hx2 : x0 + 2 * (u : ℤ) + 1 ≤ x0 + 2 + (j : ℤ) := by omega
        exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
          ⟨by norm_num, by exact_mod_cast hge⟩⟩
    · intro j hj
      let u := j / 2
      have hu : u < 2 * m + 1 := by omega
      refine ⟨_, mem_stabVarPoints_bot_true hval hσ hu, ?_⟩
      have hle := stabBotDepth_le_zero hval i j
      split_ifs with hlast hodd
      · simp only [mem_intRect_iff]
        have hj4m : j = 4 * m := by omega
        subst hj4m
        have hx1 : x0 + 1 + ((4 * m : ℕ) : ℤ) ≤ x0 + 4 * (m : ℤ) + 2 := by push_cast; omega
        have hx2 : x0 + 4 * (m : ℤ) + 2 ≤ x0 + 2 + ((4 * m : ℕ) : ℤ) := by push_cast; omega
        exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
          ⟨by exact_mod_cast (show stabBotDepth φ i (4 * m) ≤ 1 by omega), by norm_num⟩⟩
      · simp only [mem_intRect_iff]
        have hx1 : x0 + 1 + (j : ℤ) ≤ x0 + 2 * (u : ℤ) + 2 := by omega
        have hx2 : x0 + 2 * (u : ℤ) + 2 ≤ x0 + 2 + (j : ℤ) := by omega
        have hD_ge : stabBotDepth φ i j ≤ stabBotDepth φ i (2 * u + 1) := by
          by_cases hj_eq : j = 2 * u + 1
          · rw [hj_eq]
          · have hj2u : j = 2 * u := by omega
            have hp : ∃ p, u = 2 * p + 1 := ⟨u / 2, by omega⟩
            rcases hp with ⟨p, hp⟩
            rcases stabBotDepth_cases hval i (2 * u + 1) with h0 | ⟨c, hc, hm_c, hD⟩
            · rw [h0]; exact hle
            · obtain ⟨hs_c, ht_c, hj_c, hpos, hneg⟩ := stabBotMatch_port_eq hm_c
              have hpr : portRank φ i c = p := by omega
              have hpol : clausePol c i = true := by
                cases hcp : clausePol c i
                · have := hneg hcp; omega
                · rfl
              have hmatch_j : stabBotMatch φ i j c = true := by
                simp only [stabBotMatch_eq]
                simp only [hs_c, ht_c, hpol, hpr, Bool.not_false, Bool.and_self, Bool.true_and,
                  ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
                left; omega
              rw [hD, stabBotDepth_eq_of_match hval hc hmatch_j]
        have hle' := stabBotDepth_le_zero hval i (2 * u + 1)
        exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
          ⟨by exact_mod_cast hD_ge,
           by exact_mod_cast (show stabBotDepth φ i (2 * u + 1) ≤ 1 by omega)⟩⟩
      · simp only [mem_intRect_iff]
        have hx1 : x0 + 1 + (j : ℤ) ≤ x0 + 2 * (u : ℤ) + 2 := by omega
        have hx2 : x0 + 2 * (u : ℤ) + 2 ≤ x0 + 2 + (j : ℤ) := by omega
        exact ⟨⟨by exact_mod_cast hx1, by exact_mod_cast hx2⟩,
          ⟨by exact_mod_cast hle, by norm_num⟩⟩

lemma stabVarPoints_stabs_clause {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {σ : ℕ → Bool} {c : RP3SATClause} (hc : c ∈ φ.clauses) (hsat : c.eval σ = true) :
    ∃ i < φ.numVars, ∃ p ∈ stabVarPoints φ hval σ i, p ∈ stabClauseRect φ c := by
  have hv := hval.2.2.2.1 c hc
  have hv12 : c.v1 < c.v2 := hv.1
  have hv23 : c.v2 < c.v3 := hv.2.1
  have hv3n : c.v3 < φ.numVars := hv.2.2.1
  have hdisj : (σ c.v1 = c.p1) ∨ (σ c.v2 = c.p2) ∨ (σ c.v3 = c.p3) := by
    simp only [RP3SATClause.eval_eq, Bool.or_eq_true, beq_iff_eq] at hsat
    rcases hsat with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have hlit : ∃ v, v < φ.numVars ∧ clauseTouches c v = true ∧ σ v = clausePol c v ∧
      stabClauseXL φ c ≤ stabLegLeft φ c v (clausePol c v) + 1 ∧
      stabLegLeft φ c v (clausePol c v) + 1 ≤ stabClauseXR φ c := by
    rcases hdisj with h1 | h2 | h3
    · refine ⟨c.v1, by omega, by simp [clauseTouches_eq], by rw [clausePol_v1]; exact h1, ?_, ?_⟩
      · rw [clausePol_v1]; simp only [stabClauseXL_eq]; omega
      · rw [clausePol_v1]
        have hlt := stabX0_lt_of_lt (m := φ.clauses.length) (lt_trans hv12 hv23)
        have hpr1 := portRank_lt_length hval hc c.v1
        simp only [stabClauseXR_eq, stabLegRight_eq, stabLegLeft_eq]
        split_ifs <;> omega
    · refine ⟨c.v2, by omega, by simp [clauseTouches_eq],
        by rw [clausePol_v2 hv12]; exact h2, ?_, ?_⟩
      · rw [clausePol_v2 hv12]
        have hlt := stabX0_lt_of_lt (m := φ.clauses.length) hv12
        have hpr1 := portRank_lt_length hval hc c.v1
        simp only [stabClauseXL_eq, stabLegLeft_eq]; split_ifs <;> omega
      · rw [clausePol_v2 hv12]
        have hlt := stabX0_lt_of_lt (m := φ.clauses.length) hv23
        have hpr2 := portRank_lt_length hval hc c.v2
        simp only [stabClauseXR_eq, stabLegRight_eq, stabLegLeft_eq]; split_ifs <;> omega
    · refine ⟨c.v3, by omega, by simp [clauseTouches_eq],
        by rw [clausePol_v3 hv12 hv23]; exact h3, ?_, ?_⟩
      · rw [clausePol_v3 hv12 hv23]
        have hlt := stabX0_lt_of_lt (m := φ.clauses.length) (lt_trans hv12 hv23)
        have hpr1 := portRank_lt_length hval hc c.v1
        simp only [stabClauseXL_eq, stabLegLeft_eq]; split_ifs <;> omega
      · rw [clausePol_v3 hv12 hv23]; simp only [stabClauseXR_eq, stabLegRight_eq]; omega
  obtain ⟨v, hv_lt, htouch, hσv, hxl, hxr⟩ := hlit
  refine ⟨v, hv_lt, ?_⟩
  set p := portRank φ v c
  have hp_lt : p < φ.clauses.length := portRank_lt_length hval hc v
  set u := 2 * p + 1
  have hu_lt : u < 2 * φ.clauses.length + 1 := by omega
  have hu_ne : u ≠ 2 * φ.clauses.length := by omega
  have hu_odd : u % 2 = 1 := by omega
  cases hcs : c.side
  · -- bottom clause
    cases hpol : clausePol c v
    · have hσf : σ v = false := hσv.trans hpol
      refine ⟨_, mem_stabVarPoints_bot_false hval hσf hu_lt, ?_⟩
      simp only [hu_ne, false_and, ↓reduceIte, hu_odd]
      have hmatch : stabBotMatch φ v (2 * u - 1) c = true := by
        simp only [stabBotMatch_eq]
        simp only [hcs, Bool.not_false, htouch, hpol, Bool.and_self, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        left; omega
      rw [stabBotDepth_eq_of_match hval hc hmatch]
      simp only [stabClauseRect_eq]
      simp only [hcs, Bool.false_eq_true, ↓reduceIte, mem_intRect_iff]
      have hxeq : stabX0 φ.clauses.length v + 2 * (u : ℤ) + 1 =
          stabLegLeft φ c v (clausePol c v) + 1 := by
        simp only [stabLegLeft_eq]; simp [hcs, hpol, u, p]; ring
      rw [hxeq]
      exact ⟨⟨by exact_mod_cast hxl, by exact_mod_cast hxr⟩,
        ⟨by exact_mod_cast (show -2 * (c.height : ℤ) - 1 ≤ -2 * (c.height : ℤ) by omega), le_rfl⟩⟩
    · have hσt : σ v = true := hσv.trans hpol
      refine ⟨_, mem_stabVarPoints_bot_true hval hσt hu_lt, ?_⟩
      simp only [hu_ne, false_and, ↓reduceIte, hu_odd]
      have hmatch : stabBotMatch φ v (2 * u + 1) c = true := by
        simp only [stabBotMatch_eq]
        simp only [hcs, Bool.not_false, htouch, hpol, Bool.and_self, Bool.true_and,
          ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        right; omega
      rw [stabBotDepth_eq_of_match hval hc hmatch]
      simp only [stabClauseRect_eq]
      simp only [hcs, Bool.false_eq_true, ↓reduceIte, mem_intRect_iff]
      have hxeq : stabX0 φ.clauses.length v + 2 * (u : ℤ) + 2 =
          stabLegLeft φ c v (clausePol c v) + 1 := by
        simp only [stabLegLeft_eq]; simp [hcs, hpol, u, p]; ring
      rw [hxeq]
      exact ⟨⟨by exact_mod_cast hxl, by exact_mod_cast hxr⟩,
        ⟨by exact_mod_cast (show -2 * (c.height : ℤ) - 1 ≤ -2 * (c.height : ℤ) by omega), le_rfl⟩⟩
  · -- top clause
    cases hpol : clausePol c v
    · have hσf : σ v = false := hσv.trans hpol
      refine ⟨_, mem_stabVarPoints_top_false hval hσf hu_lt, ?_⟩
      simp only [hu_ne, false_and, ↓reduceIte, hu_odd]
      have hmatch : stabTopMatch φ v (2 * u + 1) c = true := by
        simp only [stabTopMatch_eq]
        simp only [hcs, htouch, hpol, Bool.and_self, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        right; omega
      rw [stabTopHeight_eq_of_match hval hc hmatch]
      simp only [stabClauseRect_eq]
      simp only [hcs, ↓reduceIte, mem_intRect_iff]
      have hxeq : stabX0 φ.clauses.length v + 2 * (u : ℤ) + 2 =
          stabLegLeft φ c v (clausePol c v) + 1 := by
        simp only [stabLegLeft_eq]; simp [hcs, hpol, u, p]; ring
      rw [hxeq]
      exact ⟨⟨by exact_mod_cast hxl, by exact_mod_cast hxr⟩,
        ⟨le_rfl, by exact_mod_cast (show 3 + 2 * (c.height : ℤ) ≤ 4 + 2 * (c.height : ℤ) by omega)⟩⟩
    · have hσt : σ v = true := hσv.trans hpol
      refine ⟨_, mem_stabVarPoints_top_true hval hσt hu_lt, ?_⟩
      simp only [hu_ne, false_and, ↓reduceIte, hu_odd]
      have hmatch : stabTopMatch φ v (2 * u - 1) c = true := by
        simp only [stabTopMatch_eq]
        simp only [hcs, htouch, hpol, Bool.and_self, Bool.true_and,
          ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
        left; omega
      rw [stabTopHeight_eq_of_match hval hc hmatch]
      simp only [stabClauseRect_eq]
      simp only [hcs, ↓reduceIte, mem_intRect_iff]
      have hxeq : stabX0 φ.clauses.length v + 2 * (u : ℤ) + 1 =
          stabLegLeft φ c v (clausePol c v) + 1 := by
        simp only [stabLegLeft_eq]; simp [hcs, hpol, u, p]; ring
      rw [hxeq]
      exact ⟨⟨by exact_mod_cast hxl, by exact_mod_cast hxr⟩,
        ⟨le_rfl, by exact_mod_cast (show 3 + 2 * (c.height : ℤ) ≤ 4 + 2 * (c.height : ℤ) by omega)⟩⟩


end Papers.arxiv_1809_07214
