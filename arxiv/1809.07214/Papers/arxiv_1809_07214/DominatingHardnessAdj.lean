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

public import Papers.arxiv_1809_07214.DominatingHardnessNbr

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Adjacencies, Distinctness, and Clause Attachments for `Dominating-Subdivision` (Section 4)

Establishes bounding boxes, inter-variable disjointness, cycle/pocket/R₅ adjacencies, face
distinctness, exact buffer-face neighborhoods within buckets, and exact clause-to-leg attachment
characterizations for both `allFaces = false` (`rectFaces`) and `allFaces = true` (`boundedFaces`)
in Section 4 of `arXiv:1809.07214`.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

/-! ### 4. Bounding Boxes, Adjacencies, Distinctness, and Clause Attachments -/

/-- Every cycle face is contained in its bounding `intRect` from `domCycleSpec`. -/
lemma domCycleFace_subset_specRect {allFaces : Bool} {m i u : ℕ} {topH botD : ℕ → ℤ}
    (htop : ∀ j, 18 ≤ topH j) (hbot : ∀ j, botD j ≤ 0) :
    let s := domCycleSpec allFaces m i topH botD u
    domCycleFaceFrom allFaces m i topH botD u ⊆ intRect s.1 s.2.1 s.2.2.1 s.2.2.2.1 := by
  dsimp only
  intro p hp
  simp only [domCycleFaceFrom_eq] at hp
  have hspec : (domCycleSpec allFaces m i topH botD u).2.2.2.2 = 1 →
      (domCycleSpec allFaces m i topH botD u).2.2.1 ≤ 14 ∧
      (16 : ℤ) ≤ (domCycleSpec allFaces m i topH botD u).2.2.2.1 := by
    simp only [domCycleSpec_eq]; split_ifs <;> dsimp only <;> intro h <;> first
      | omega | (have := htop u; omega) | simp at h
  have hspec2 : (domCycleSpec allFaces m i topH botD u).2.2.2.2 = 2 →
      (domCycleSpec allFaces m i topH botD u).2.2.1 ≤ 14 ∧
      (16 : ℤ) ≤ (domCycleSpec allFaces m i topH botD u).2.2.2.1 := by
    simp only [domCycleSpec_eq]; split_ifs <;> dsimp only <;> intro h <;> first
      | omega | (have := htop u; omega) | simp at h
  have hspec3 : (domCycleSpec allFaces m i topH botD u).2.2.2.2 = 3 →
      (domCycleSpec allFaces m i topH botD u).2.2.1 ≤ 2 ∧
      (4 : ℤ) ≤ (domCycleSpec allFaces m i topH botD u).2.2.2.1 := by
    simp only [domCycleSpec_eq]; split_ifs <;> dsimp only <;> intro h <;> first
      | omega | (have := hbot (6 * m + 3 - u); omega) | simp at h
  have hspec4 : (domCycleSpec allFaces m i topH botD u).2.2.2.2 = 4 →
      (domCycleSpec allFaces m i topH botD u).2.2.1 ≤ 2 ∧
      (4 : ℤ) ≤ (domCycleSpec allFaces m i topH botD u).2.2.2.1 := by
    simp only [domCycleSpec_eq]; split_ifs <;> dsimp only <;> intro h <;> first
      | omega | (have := hbot (6 * m + 3 - u); omega) | simp at h
  generalize hk : (domCycleSpec allFaces m i topH botD u).2.2.2.2 =
    nk at hp hspec hspec2 hspec3 hspec4
  match nk with
  | 1 =>
    have ⟨h1, h2⟩ := hspec rfl
    exact notchedRightClosed_subset_intRect h1 h2 (by omega) hp
  | 2 =>
    have ⟨h1, h2⟩ := hspec2 rfl
    exact notchedLeftClosed_subset_intRect h1 h2 (by omega) hp
  | 3 =>
    have ⟨h1, h2⟩ := hspec3 rfl
    exact notchedLeftClosed_subset_intRect h1 h2 (by omega) hp
  | 4 =>
    have ⟨h1, h2⟩ := hspec4 rfl
    exact notchedRightClosed_subset_intRect h1 h2 (by omega) hp
  | 0 => exact hp
  | n + 5 => exact hp

/-- Every cycle face of variable `i` lies in x-band `[domX0 m i, domXR m i + 6]`. -/
lemma domCycleFace_x_subset {allFaces : Bool} {m i u : ℕ} {topH botD : ℕ → ℤ}
    (hu : u < 6 * m + 6) (htop : ∀ j, 18 ≤ topH j) (hbot : ∀ j, botD j ≤ 0)
    {p : ℝ × ℝ} (hp : p ∈ domCycleFaceFrom allFaces m i topH botD u) :
    (domX0 m i : ℝ) ≤ p.1 ∧ p.1 ≤ ((domXR m i + 6 : ℤ) : ℝ) := by
  have hsub := domCycleFace_subset_specRect htop hbot hp
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  have hxl : domXL m i = domX0 m i + 6 := rfl
  have hxb : domX0 m i ≤ (domCycleSpec allFaces m i topH botD u).1 ∧
      (domCycleSpec allFaces m i topH botD u).2.1 ≤ domXR m i + 6 := by
    simp only [domCycleSpec_eq]; split_ifs <;> dsimp only <;> omega
  exact ⟨le_trans (by exact_mod_cast hxb.1) hsub.1.1, le_trans hsub.1.2 (by exact_mod_cast hxb.2)⟩

/-- Every pocket rectangle of variable `i` lies in x-band `[domX0 m i, domXR m i + 6]`. -/
lemma domPocketRect_x_subset {allFaces : Bool} {m i k : ℕ} (hm : 1 ≤ m) (hk : k < 2 * m + 2)
    {p : ℝ × ℝ} (hp : p ∈ domPocketRect allFaces m i k) :
    (domX0 m i : ℝ) ≤ p.1 ∧ p.1 ≤ ((domXR m i + 6 : ℤ) : ℝ) := by
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  have hxl : domXL m i = domX0 m i + 6 := rfl
  simp only [domPocketRect_eq, domPocketCoords_eq] at hp
  have hxb : domX0 m i ≤ (domPocketCoords allFaces m i k).1 ∧
      (domPocketCoords allFaces m i k).2.1 ≤ domXR m i + 6 := by
    simp only [domPocketCoords_eq]; by_cases hkm : k ≤ m
    · simp only [hkm, ↓reduceIte]; cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · split_ifs <;> omega
      · omega
    · simp only [hkm, ↓reduceIte]; cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · split_ifs <;> omega
      · omega
  exact ⟨le_trans (by exact_mod_cast hxb.1) hp.1.1, le_trans hp.1.2 (by exact_mod_cast hxb.2)⟩

/-- Any two sets contained in distinct variable x-bands (`i₁ ≠ i₂`) are disjoint. -/
lemma domVar_xBand_disjoint {m i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) {A B : Set (ℝ × ℝ)}
    (hA : ∀ p ∈ A, (domX0 m i₁ : ℝ) ≤ p.1 ∧ p.1 ≤ ((domXR m i₁ + 6 : ℤ) : ℝ))
    (hB : ∀ p ∈ B, (domX0 m i₂ : ℝ) ≤ p.1 ∧ p.1 ≤ ((domXR m i₂ + 6 : ℤ) : ℝ)) :
    Disjoint A B := by
  rw [Set.disjoint_left]
  intro p hpA hpB
  have ha := hA p hpA; have hb := hB p hpB
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsep : ((domXR m i₁ + 6 : ℤ) : ℝ) < (domX0 m i₂ : ℝ) :=
      by exact_mod_cast domX0_lt_of_lt (m := m) hlt
    linarith [ha.2, hb.1]
  · have hsep : ((domXR m i₂ + 6 : ℤ) : ℝ) < (domX0 m i₁ : ℝ) :=
      by exact_mod_cast domX0_lt_of_lt (m := m) hgt
    linarith [hb.2, ha.1]

/-- Helper: membership of a point `(px, py)` in `domCycleFaceFrom` when it lies in the unnotched
boundary strip (`py ≤ 14 ∨ 16 ≤ py` for top faces, `py ≤ 2 ∨ 4 ≤ py` for bottom faces). -/
lemma mem_domCycleFaceFrom_of_rect {allFaces : Bool} {m i u : ℕ} {topH botD : ℕ → ℤ}
    {px py : ℝ}
    (hp : let s := domCycleSpec allFaces m i topH botD u
      ((s.1 : ℝ) ≤ px ∧ px ≤ (s.2.1 : ℝ)) ∧ ((s.2.2.1 : ℝ) ≤ py ∧ py ≤ (s.2.2.2.1 : ℝ)))
    (hy : (let s := domCycleSpec allFaces m i topH botD u
      (s.2.2.2.2 = 1 ∨ s.2.2.2.2 = 2) → py ≤ ((14 : ℤ) : ℝ) ∨ ((16 : ℤ) : ℝ) ≤ py) ∧
      (let s := domCycleSpec allFaces m i topH botD u
      (s.2.2.2.2 = 3 ∨ s.2.2.2.2 = 4) → py ≤ ((2 : ℤ) : ℝ) ∨ ((4 : ℤ) : ℝ) ≤ py)) :
    (px, py) ∈ domCycleFaceFrom allFaces m i topH botD u := by
  simp only [domCycleFaceFrom_eq]
  dsimp only at hp hy ⊢
  generalize hk : (domCycleSpec allFaces m i topH botD u).2.2.2.2 = nk at hy
  match nk with
  | 0 => exact hp
  | 1 =>
    rcases hy.1 (Or.inl rfl) with h14 | h16
    · exact Or.inl (Or.inr ⟨hp.1, ⟨hp.2.1, h14⟩⟩)
    · exact Or.inr ⟨hp.1, ⟨h16, hp.2.2⟩⟩
  | 2 =>
    rcases hy.1 (Or.inr rfl) with h14 | h16
    · exact Or.inl (Or.inr ⟨hp.1, ⟨hp.2.1, h14⟩⟩)
    · exact Or.inr ⟨hp.1, ⟨h16, hp.2.2⟩⟩
  | 3 =>
    rcases hy.2 (Or.inl rfl) with h2 | h4
    · exact Or.inl (Or.inr ⟨hp.1, ⟨hp.2.1, h2⟩⟩)
    · exact Or.inr ⟨hp.1, ⟨h4, hp.2.2⟩⟩
  | 4 =>
    rcases hy.2 (Or.inr rfl) with h2 | h4
    · exact Or.inl (Or.inr ⟨hp.1, ⟨hp.2.1, h2⟩⟩)
    · exact Or.inr ⟨hp.1, ⟨h4, hp.2.2⟩⟩
  | n + 5 => exact hp

/-- Every cycle face `u` intersects the next cycle face `(u + 1) % (6*m + 6)`. -/
lemma domCycleFace_adj_next {allFaces : Bool} {m i u : ℕ} {topH botD : ℕ → ℤ}
    (hm : 1 ≤ m) (hu : u < 6 * m + 6) (htop : ∀ j, 18 ≤ topH j) (hbot : ∀ j, botD j ≤ 0) :
    (domCycleFaceFrom allFaces m i topH botD u ∩
      domCycleFaceFrom allFaces m i topH botD ((u + 1) % (6 * m + 6))).Nonempty := by
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  have hxl : domXL m i = domX0 m i + 6 := rfl
  by_cases h1 : u < 3 * m
  · refine ⟨(((domXL m i + 6 * (u : ℤ) + 6 : ℤ) : ℝ), ((18 : ℤ) : ℝ)), ?_, ?_⟩
    · apply mem_domCycleFaceFrom_of_rect
      · simp only [domCycleSpec_eq]; simp only [show u ≤ 3 * m by omega, ↓reduceIte]
        exact ⟨⟨by exact_mod_cast (by omega), le_rfl⟩,
          ⟨by exact_mod_cast (by omega), by exact_mod_cast htop u⟩⟩
      · exact ⟨fun _ => Or.inr (by norm_num), fun _ => Or.inr (by norm_num)⟩
    · rw [Nat.mod_eq_of_lt (by omega)]
      apply mem_domCycleFaceFrom_of_rect
      · simp only [domCycleSpec_eq]; simp only [show u + 1 ≤ 3 * m by omega, ↓reduceIte]
        have hxe : domXL m i + 6 * ((u + 1 : ℕ) : ℤ) = domXL m i + 6 * (u : ℤ) + 6 := by omega
        exact ⟨⟨by exact_mod_cast hxe.le, by exact_mod_cast (by omega)⟩,
          ⟨by exact_mod_cast (by omega), by exact_mod_cast htop (u + 1)⟩⟩
      · exact ⟨fun _ => Or.inr (by norm_num), fun _ => Or.inr (by norm_num)⟩
  · by_cases h2 : u = 3 * m
    · subst h2
      refine ⟨((domXR m i : ℝ), ((18 : ℤ) : ℝ)), ?_, ?_⟩
      · apply mem_domCycleFaceFrom_of_rect
        · simp only [domCycleSpec_eq]; simp only [le_refl, ↓reduceIte]
          exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
            ⟨by exact_mod_cast (by omega), by exact_mod_cast htop (3 * m)⟩⟩
        · exact ⟨fun _ => Or.inr (by norm_num), fun _ => Or.inr (by norm_num)⟩
      · rw [Nat.mod_eq_of_lt (by omega)]
        apply mem_domCycleFaceFrom_of_rect
        · simp only [domCycleSpec_eq]; simp only [show ¬(3 * m + 1 ≤ 3 * m) by omega, ↓reduceIte]
          exact ⟨⟨le_rfl, by exact_mod_cast (by omega)⟩, ⟨by exact_mod_cast (by omega), le_rfl⟩⟩
        · exact ⟨fun _ => Or.inr (by norm_num), fun _ => Or.inr (by norm_num)⟩
    · by_cases h3 : u = 3 * m + 1
      · subst h3
        refine ⟨((domXR m i : ℝ), ((9 : ℤ) : ℝ)), ?_, ?_⟩
        · apply mem_domCycleFaceFrom_of_rect
          · simp only [domCycleSpec_eq]; simp only [show ¬(3 * m + 1 ≤ 3 * m) by omega, ↓reduceIte]
            exact ⟨⟨le_rfl, by exact_mod_cast (by omega)⟩, ⟨le_rfl, by exact_mod_cast (by omega)⟩⟩
          · exact ⟨fun _ => Or.inl (by norm_num), fun _ => Or.inr (by norm_num)⟩
        · rw [Nat.mod_eq_of_lt (by omega)]
          apply mem_domCycleFaceFrom_of_rect
          · simp only [domCycleSpec_eq]
            simp only [show ¬(3 * m + 1 + 1 ≤ 3 * m) by omega,
              show 3 * m + 1 + 1 ≠ 3 * m + 1 by omega, show 3 * m + 1 + 1 = 3 * m + 2 by omega,
              ↓reduceIte]
            exact ⟨⟨le_rfl, by exact_mod_cast (by omega)⟩, ⟨by exact_mod_cast (by omega), le_rfl⟩⟩
          · exact ⟨fun _ => Or.inl (by norm_num), fun _ => Or.inr (by norm_num)⟩
      · by_cases h4 : u = 3 * m + 2
        · subst h4
          refine ⟨((domXR m i : ℝ), ((0 : ℤ) : ℝ)), ?_, ?_⟩
          · apply mem_domCycleFaceFrom_of_rect
            · simp only [domCycleSpec_eq]
              simp only [show ¬(3 * m + 2 ≤ 3 * m) by omega, show 3 * m + 2 ≠ 3 * m + 1 by omega,
                ↓reduceIte]
              exact ⟨⟨le_rfl, by exact_mod_cast (by omega)⟩, ⟨le_rfl, by exact_mod_cast (by omega)⟩⟩
            · exact ⟨fun _ => Or.inl (by norm_num), fun _ => Or.inl (by norm_num)⟩
          · rw [Nat.mod_eq_of_lt (by omega)]
            apply mem_domCycleFaceFrom_of_rect
            · simp only [domCycleSpec_eq]
              simp only [show ¬(3 * m + 2 + 1 ≤ 3 * m) by omega,
                show 3 * m + 2 + 1 ≠ 3 * m + 1 by omega, show 3 * m + 2 + 1 ≠ 3 * m + 2 by omega,
                show 3 * m + 2 + 1 ≤ 6 * m + 3 by omega, ↓reduceIte]
              have hjeq : 6 * m + 3 - (3 * m + 2 + 1) = 3 * m := by omega
              rw [hjeq]
              exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
                ⟨by exact_mod_cast hbot (3 * m), by exact_mod_cast (by omega)⟩⟩
            · exact ⟨fun _ => Or.inl (by norm_num), fun _ => Or.inl (by norm_num)⟩
        · by_cases h5 : u < 6 * m + 3
          · set j := 6 * m + 3 - u
            refine ⟨(((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ), ((0 : ℤ) : ℝ)), ?_, ?_⟩
            · apply mem_domCycleFaceFrom_of_rect
              · simp only [domCycleSpec_eq]
                simp only [show ¬(u ≤ 3 * m) by omega, show u ≠ 3 * m + 1 by omega,
                  show u ≠ 3 * m + 2 by omega, show u ≤ 6 * m + 3 by omega, ↓reduceIte]
                exact ⟨⟨le_rfl, by exact_mod_cast (by omega)⟩,
                  ⟨by exact_mod_cast hbot j, by exact_mod_cast (by omega)⟩⟩
              · exact ⟨fun _ => Or.inl (by norm_num), fun _ => Or.inl (by norm_num)⟩
            · rw [Nat.mod_eq_of_lt (by omega)]
              apply mem_domCycleFaceFrom_of_rect
              · simp only [domCycleSpec_eq]
                simp only [show ¬(u + 1 ≤ 3 * m) by omega, show u + 1 ≠ 3 * m + 1 by omega,
                  show u + 1 ≠ 3 * m + 2 by omega, show u + 1 ≤ 6 * m + 3 by omega, ↓reduceIte]
                exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
                  ⟨by exact_mod_cast hbot (6 * m + 3 - (u + 1)), by exact_mod_cast (by omega)⟩⟩
              · exact ⟨fun _ => Or.inl (by norm_num), fun _ => Or.inl (by norm_num)⟩
          · by_cases h6 : u = 6 * m + 3
            · subst h6
              refine ⟨((domXL m i : ℝ), ((0 : ℤ) : ℝ)), ?_, ?_⟩
              · apply mem_domCycleFaceFrom_of_rect
                · simp only [domCycleSpec_eq]
                  simp only [show ¬(6 * m + 3 ≤ 3 * m) by omega,
                    show 6 * m + 3 ≠ 3 * m + 1 by omega, show 6 * m + 3 ≠ 3 * m + 2 by omega,
                    show 6 * m + 3 ≤ 6 * m + 3 from le_rfl, Nat.sub_self, Nat.cast_zero, mul_zero,
                    add_zero, ↓reduceIte]
                  exact ⟨⟨le_rfl, by exact_mod_cast (by omega : domXL m i ≤ domXL m i + 6)⟩,
                    ⟨by exact_mod_cast hbot 0, by exact_mod_cast (by omega : (0 : ℤ) ≤ 6)⟩⟩
                · exact ⟨fun _ => Or.inl (by norm_num), fun _ => Or.inl (by norm_num)⟩
              · rw [Nat.mod_eq_of_lt (by omega)]
                apply mem_domCycleFaceFrom_of_rect
                · simp only [domCycleSpec_eq]
                  simp only [show ¬(6 * m + 3 + 1 ≤ 3 * m) by omega,
                    show 6 * m + 3 + 1 ≠ 3 * m + 1 by omega,
                    show 6 * m + 3 + 1 ≠ 3 * m + 2 by omega,
                    show ¬(6 * m + 3 + 1 ≤ 6 * m + 3) by omega,
                    show 6 * m + 3 + 1 = 6 * m + 4 by omega, ↓reduceIte]
                  exact ⟨⟨by exact_mod_cast (by omega), le_rfl⟩,
                    ⟨le_rfl, by exact_mod_cast (by omega)⟩⟩
                · exact ⟨fun _ => Or.inl (by norm_num), fun _ => Or.inl (by norm_num)⟩
            · by_cases h7 : u = 6 * m + 4
              · subst h7
                refine ⟨((domXL m i : ℝ), ((9 : ℤ) : ℝ)), ?_, ?_⟩
                · apply mem_domCycleFaceFrom_of_rect
                  · simp only [domCycleSpec_eq]
                    simp only [show ¬(6 * m + 4 ≤ 3 * m) by omega,
                      show 6 * m + 4 ≠ 3 * m + 1 by omega, show 6 * m + 4 ≠ 3 * m + 2 by omega,
                      show ¬(6 * m + 4 ≤ 6 * m + 3) by omega, ↓reduceIte]
                    exact ⟨⟨by exact_mod_cast (by omega), le_rfl⟩,
                      ⟨by exact_mod_cast (by omega), le_rfl⟩⟩
                  · exact ⟨fun _ => Or.inl (by norm_num), fun _ => Or.inr (by norm_num)⟩
                · rw [Nat.mod_eq_of_lt (by omega)]
                  apply mem_domCycleFaceFrom_of_rect
                  · simp only [domCycleSpec_eq]
                    simp only [show ¬(6 * m + 4 + 1 ≤ 3 * m) by omega,
                      show 6 * m + 4 + 1 ≠ 3 * m + 1 by omega,
                      show 6 * m + 4 + 1 ≠ 3 * m + 2 by omega,
                      show ¬(6 * m + 4 + 1 ≤ 6 * m + 3) by omega,
                      show 6 * m + 4 + 1 ≠ 6 * m + 4 by omega, ↓reduceIte]
                    exact ⟨⟨by exact_mod_cast (by omega), le_rfl⟩,
                      ⟨le_rfl, by exact_mod_cast (by omega)⟩⟩
                  · exact ⟨fun _ => Or.inl (by norm_num), fun _ => Or.inr (by norm_num)⟩
              · have h8 : u = 6 * m + 5 := by omega
                subst h8
                refine ⟨((domXL m i : ℝ), ((18 : ℤ) : ℝ)), ?_, ?_⟩
                · apply mem_domCycleFaceFrom_of_rect
                  · simp only [domCycleSpec_eq]
                    simp only [show ¬(6 * m + 5 ≤ 3 * m) by omega,
                      show 6 * m + 5 ≠ 3 * m + 1 by omega, show 6 * m + 5 ≠ 3 * m + 2 by omega,
                      show ¬(6 * m + 5 ≤ 6 * m + 3) by omega,
                      show 6 * m + 5 ≠ 6 * m + 4 by omega, ↓reduceIte]
                    exact ⟨⟨by exact_mod_cast (by omega), le_rfl⟩,
                      ⟨by exact_mod_cast (by omega), le_rfl⟩⟩
                  · exact ⟨fun _ => Or.inr (by norm_num), fun _ => Or.inr (by norm_num)⟩
                · rw [show 6 * m + 5 + 1 = 6 * m + 6 by omega, Nat.mod_self]
                  apply mem_domCycleFaceFrom_of_rect
                  · simp only [domCycleSpec_eq]
                    simp only [Nat.zero_le, Nat.cast_zero, mul_zero, add_zero, ↓reduceIte]
                    exact ⟨⟨le_rfl, by exact_mod_cast (by omega)⟩,
                      ⟨by exact_mod_cast (by omega), by exact_mod_cast htop 0⟩⟩
                  · exact ⟨fun _ => Or.inr (by norm_num), fun _ => Or.inr (by norm_num)⟩

/-- Both `r_{3k}` and `r_{3k+1}` intersect pocket `p_k`. -/
lemma domCycleFace_adj_pocket {allFaces : Bool} {m i k : ℕ} {topH botD : ℕ → ℤ}
    (hm : 1 ≤ m) (hk : k < 2 * m + 2) (htop : ∀ j, 18 ≤ topH j) (hbot : ∀ j, botD j ≤ 0) :
    (domCycleFaceFrom allFaces m i topH botD (3 * k) ∩ domPocketRect allFaces m i k).Nonempty ∧
    (domCycleFaceFrom allFaces m i topH botD (3 * k +
      1) ∩ domPocketRect allFaces m i k).Nonempty := by
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  have hxl : domXL m i = domX0 m i + 6 := rfl
  by_cases hkm : k ≤ m
  · let y0 : ℤ := if allFaces then 14 else 12
    refine ⟨⟨(((domXL m i + 18 * (k : ℤ) + 6 : ℤ) : ℝ), (y0 : ℝ)), ?_, ?_⟩,
      ⟨(((domXL m i + 18 * (k : ℤ) + 6 : ℤ) : ℝ), (y0 : ℝ)), ?_, ?_⟩⟩
    · apply mem_domCycleFaceFrom_of_rect
      · simp only [domCycleSpec_eq]; simp only [show 3 * k ≤ 3 * m by omega, ↓reduceIte]
        exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
          ⟨by dsimp [y0]; split_ifs <;> exact_mod_cast (by omega),
           by have := htop (3 * k); dsimp [y0]; split_ifs <;> exact_mod_cast (by omega)⟩⟩
      · exact ⟨fun _ => Or.inl (by dsimp [y0]; split_ifs <;> norm_num),
          fun _ => Or.inr (by dsimp [y0]; split_ifs <;> norm_num)⟩
    · simp only [domPocketRect_eq, domPocketCoords_eq]
      simp only [hkm, ↓reduceIte, mem_intRect_iff]
      cases allFaces <;> dsimp only [y0] <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨⟨by exact_mod_cast (by omega), by split_ifs <;> exact_mod_cast (by omega)⟩,
          ⟨by exact_mod_cast (by omega), le_rfl⟩⟩
      · exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
          ⟨le_rfl, by exact_mod_cast (by omega)⟩⟩
    · apply mem_domCycleFaceFrom_of_rect
      · simp only [domCycleSpec_eq]
        by_cases hkl : k < m
        · simp only [show 3 * k + 1 ≤ 3 * m by omega, ↓reduceIte]
          exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
            ⟨by dsimp [y0]; split_ifs <;> exact_mod_cast (by omega),
             by have := htop (3 * k + 1); dsimp [y0]; split_ifs <;> exact_mod_cast (by omega)⟩⟩
        · have hkeq : k = m := by omega
          rw [hkeq]; simp only [show ¬(3 * m + 1 ≤ 3 * m) by omega, ↓reduceIte]
          exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
            ⟨by dsimp [y0]; split_ifs <;> exact_mod_cast (by omega),
             by dsimp [y0]; split_ifs <;> exact_mod_cast (by omega)⟩⟩
      · exact ⟨fun _ => Or.inl (by dsimp [y0]; split_ifs <;> norm_num),
          fun _ => Or.inr (by dsimp [y0]; split_ifs <;> norm_num)⟩
    · simp only [domPocketRect_eq, domPocketCoords_eq]
      simp only [hkm, ↓reduceIte, mem_intRect_iff]
      cases allFaces <;> dsimp only [y0] <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨⟨by exact_mod_cast (by omega), by split_ifs <;> exact_mod_cast (by omega)⟩,
          ⟨by exact_mod_cast (by omega), le_rfl⟩⟩
      · exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
          ⟨le_rfl, by exact_mod_cast (by omega)⟩⟩
  · set q := 2 * m + 1 - k
    let y0 : ℤ := if allFaces then 4 else 6
    refine ⟨⟨(((domXL m i + 18 * (q : ℤ) : ℤ) : ℝ), (y0 : ℝ)), ?_, ?_⟩,
      ⟨(((domXL m i + 18 * (q : ℤ) : ℤ) : ℝ), (y0 : ℝ)), ?_, ?_⟩⟩
    · apply mem_domCycleFaceFrom_of_rect
      · simp only [domCycleSpec_eq]
        simp only [show ¬(3 * k ≤ 3 * m) by omega, show 3 * k ≠ 3 * m + 1 by omega,
          show 3 * k ≠ 3 * m + 2 by omega, show 3 * k ≤ 6 * m + 3 by omega, ↓reduceIte]
        exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
          ⟨by have := hbot (6 * m + 3 - 3 * k); dsimp [y0]; split_ifs <;> exact_mod_cast (by omega),
           by dsimp [y0]; split_ifs <;> exact_mod_cast (by omega)⟩⟩
      · exact ⟨fun _ => Or.inl (by dsimp [y0]; split_ifs <;> norm_num),
          fun _ => Or.inr (by dsimp [y0]; split_ifs <;> norm_num)⟩
    · simp only [domPocketRect_eq, domPocketCoords_eq]
      simp only [hkm, ↓reduceIte, mem_intRect_iff]
      cases allFaces <;> dsimp only [y0] <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨⟨by split_ifs <;> exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
          ⟨le_rfl, by exact_mod_cast (by omega)⟩⟩
      · exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
          ⟨by exact_mod_cast (by omega), le_rfl⟩⟩
    · apply mem_domCycleFaceFrom_of_rect
      · simp only [domCycleSpec_eq]
        by_cases hqpos : 0 < q
        · simp only [show ¬(3 * k + 1 ≤ 3 * m) by omega, show 3 * k + 1 ≠ 3 * m + 1 by omega,
            show 3 * k + 1 ≠ 3 * m + 2 by omega, show 3 * k + 1 ≤ 6 * m + 3 by omega, ↓reduceIte]
          exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
            ⟨by have := hbot (6 * m + 3 - (3 * k + 1)); dsimp [y0]; split_ifs <;>
                exact_mod_cast (by omega),
             by dsimp [y0]; split_ifs <;> exact_mod_cast (by omega)⟩⟩
        · have hk_eq : 3 * k + 1 = 6 * m + 4 := by omega
          rw [hk_eq]
          simp only [show ¬(6 * m + 4 ≤ 3 * m) by omega, show 6 * m + 4 ≠ 3 * m + 1 by omega,
            show 6 * m + 4 ≠ 3 * m + 2 by omega, show ¬(6 * m + 4 ≤ 6 * m + 3) by omega,
            ↓reduceIte]
          exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
            ⟨by dsimp [y0]; split_ifs <;> exact_mod_cast (by omega),
             by dsimp [y0]; split_ifs <;> exact_mod_cast (by omega)⟩⟩
      · exact ⟨fun _ => Or.inl (by dsimp [y0]; split_ifs <;> norm_num),
          fun _ => Or.inr (by dsimp [y0]; split_ifs <;> norm_num)⟩
    · simp only [domPocketRect_eq, domPocketCoords_eq]
      simp only [hkm, ↓reduceIte, mem_intRect_iff]
      cases allFaces <;> dsimp only [y0] <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact ⟨⟨by split_ifs <;> exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
          ⟨le_rfl, by exact_mod_cast (by omega)⟩⟩
      · exact ⟨⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩,
          ⟨by exact_mod_cast (by omega), le_rfl⟩⟩

/-- Both `r_0` (`∈ D₁`) and `r_1` (`∈ D₂`) intersect `R₅` when `allFaces = true`. -/
lemma domCycleFace_adj_R5 {m i : ℕ} {topH botD : ℕ → ℤ}
    (hm : 1 ≤ m) (htop : ∀ j, 18 ≤ topH j) :
    (domCycleFaceFrom true m i topH botD 0 ∩ domR5Rect m i).Nonempty ∧
    (domCycleFaceFrom true m i topH botD 1 ∩ domR5Rect m i).Nonempty := by
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  refine ⟨⟨((domXL m i : ℝ), ((12 : ℤ) : ℝ)), ?_, ?_⟩,
    ⟨(((domXL m i + 6 : ℤ) : ℝ), ((12 : ℤ) : ℝ)), ?_, ?_⟩⟩
  · apply mem_domCycleFaceFrom_of_rect
    · simp only [domCycleSpec_eq]; simp only [Nat.zero_le, Nat.cast_zero, mul_zero, add_zero,
      ↓reduceIte]
      exact ⟨⟨le_rfl, by exact_mod_cast (by omega : domXL m i ≤ domXL m i + 6)⟩,
        ⟨le_rfl, by have := htop 0; exact_mod_cast (by omega : (12 : ℤ) ≤ topH 0)⟩⟩
    · exact ⟨fun _ => Or.inl (by norm_num), fun _ => Or.inr (by norm_num)⟩
  · exact ⟨⟨le_rfl, by dsimp only; exact_mod_cast (by omega : domXL m i ≤ domXR m i)⟩,
      ⟨by dsimp only; exact_mod_cast (by omega : (6 : ℤ) ≤ 12), le_rfl⟩⟩
  · apply mem_domCycleFaceFrom_of_rect
    · simp only [domCycleSpec_eq]; simp only [show 1 ≤ 3 * m by omega, ↓reduceIte]
      exact ⟨⟨by exact_mod_cast (by omega : domXL m i + 6 * (1 : ℤ) ≤ domXL m i + 6),
          by exact_mod_cast (by omega : domXL m i + 6 ≤ domXL m i + 6 * (1 : ℤ) + 6)⟩,
        ⟨le_rfl, by have := htop 1; exact_mod_cast (by omega : (12 : ℤ) ≤ topH 1)⟩⟩
    · exact ⟨fun _ => Or.inl (by norm_num), fun _ => Or.inr (by norm_num)⟩
  · exact ⟨⟨by dsimp only; exact_mod_cast (by omega : domXL m i ≤ domXL m i + 6),
        by dsimp only; exact_mod_cast (by omega : domXL m i + 6 ≤ domXR m i)⟩,
      ⟨by dsimp only; exact_mod_cast (by omega : (6 : ℤ) ≤ 12), le_rfl⟩⟩

/-- Distinct cycle faces within the same embedded variable gadget are unequal. -/
lemma domCycleFace_ne_of_ne {allFaces : Bool} {m i u₁ u₂ : ℕ} {topH botD : ℕ → ℤ}
    {segs : SubdivisionInput} (hemb : DomVarEmbedded allFaces m i topH botD segs)
    (hu₁ : u₁ < 6 * m + 6) (hu₂ : u₂ < 6 * m + 6) (hne : u₁ ≠ u₂) :
    domCycleFaceFrom allFaces m i topH botD u₁ ≠ domCycleFaceFrom allFaces m i topH botD u₂ := by
  obtain ⟨hop1, hcl1, _⟩ := domCycleFace_mem_of_embedded hemb hu₁
  obtain ⟨hop2, hcl2, _⟩ := domCycleFace_mem_of_embedded hemb hu₂
  rw [← hcl1, ← hcl2]
  have hne_open : domCycleOpenFrom allFaces m i topH botD u₁ ≠
      domCycleOpenFrom allFaces m i topH botD u₂ := by
    intro heq
    have hdisj : Disjoint (domCycleOpenFrom allFaces m i topH botD u₁)
        (domCycleOpenFrom allFaces m i topH botD u₂) := by
      have hsub1 : domCycleOpenFrom allFaces m i topH botD u₁ ⊆
          intOpenRect (domCycleSpec allFaces m i topH botD u₁).1
            (domCycleSpec allFaces m i topH botD u₁).2.1
            (domCycleSpec allFaces m i topH botD u₁).2.2.1
            (domCycleSpec allFaces m i topH botD u₁).2.2.2.1 := by
        intro p hp; simp only [domCycleOpenFrom_eq] at hp
        have hht := hemb.2.1; have hhb := hemb.2.2.1
        have hs1 : (domCycleSpec allFaces m i topH botD u₁).2.2.2.2 = 1 ∨
            (domCycleSpec allFaces m i topH botD u₁).2.2.2.2 = 2 →
            (domCycleSpec allFaces m i topH botD u₁).2.2.1 < 14 ∧
            (16 : ℤ) < (domCycleSpec allFaces m i topH botD u₁).2.2.2.1 := by
          simp only [domCycleSpec_eq]; split_ifs <;> dsimp only <;> intro h <;> first
            | omega | (have := hht u₁; omega) | simp at h
        have hs2 : (domCycleSpec allFaces m i topH botD u₁).2.2.2.2 = 3 ∨
            (domCycleSpec allFaces m i topH botD u₁).2.2.2.2 = 4 →
            (domCycleSpec allFaces m i topH botD u₁).2.2.1 < 2 ∧
            (4 : ℤ) < (domCycleSpec allFaces m i topH botD u₁).2.2.2.1 := by
          simp only [domCycleSpec_eq]; split_ifs <;> dsimp only <;> intro h <;> first
            | omega | (have := hhb (6 * m + 3 - u₁); omega) | simp at h
        generalize hk : (domCycleSpec allFaces m i topH botD u₁).2.2.2.2 = nk at hp hs1 hs2
        match nk with
        | 0 => exact hp
        | 1 =>
          have ⟨h1, h2⟩ := hs1 (Or.inl rfl)
          rcases hp with (h | h) | h
          · exact ⟨⟨h.1.1, lt_trans h.1.2 (by exact_mod_cast (by omega))⟩, h.2⟩
          · exact ⟨h.1, ⟨h.2.1, lt_trans h.2.2 (by exact_mod_cast (by omega))⟩⟩
          · exact ⟨h.1, ⟨lt_trans (by exact_mod_cast (by omega)) h.2.1, h.2.2⟩⟩
        | 2 =>
          have ⟨h1, h2⟩ := hs1 (Or.inr rfl)
          rcases hp with (h | h) | h
          · exact ⟨⟨lt_trans (by exact_mod_cast (by omega)) h.1.1, h.1.2⟩, h.2⟩
          · exact ⟨h.1, ⟨h.2.1, lt_trans h.2.2 (by exact_mod_cast (by omega))⟩⟩
          · exact ⟨h.1, ⟨lt_trans (by exact_mod_cast (by omega)) h.2.1, h.2.2⟩⟩
        | 3 =>
          have ⟨h1, h2⟩ := hs2 (Or.inl rfl)
          rcases hp with (h | h) | h
          · exact ⟨⟨lt_trans (by exact_mod_cast (by omega)) h.1.1, h.1.2⟩, h.2⟩
          · exact ⟨h.1, ⟨h.2.1, lt_trans h.2.2 (by exact_mod_cast (by omega))⟩⟩
          · exact ⟨h.1, ⟨lt_trans (by exact_mod_cast (by omega)) h.2.1, h.2.2⟩⟩
        | 4 =>
          have ⟨h1, h2⟩ := hs2 (Or.inr rfl)
          rcases hp with (h | h) | h
          · exact ⟨⟨h.1.1, lt_trans h.1.2 (by exact_mod_cast (by omega))⟩, h.2⟩
          · exact ⟨h.1, ⟨h.2.1, lt_trans h.2.2 (by exact_mod_cast (by omega))⟩⟩
          · exact ⟨h.1, ⟨lt_trans (by exact_mod_cast (by omega)) h.2.1, h.2.2⟩⟩
        | n + 5 => exact hp
      have hsub2 : domCycleOpenFrom allFaces m i topH botD u₂ ⊆
          intOpenRect (domCycleSpec allFaces m i topH botD u₂).1
            (domCycleSpec allFaces m i topH botD u₂).2.1
            (domCycleSpec allFaces m i topH botD u₂).2.2.1
            (domCycleSpec allFaces m i topH botD u₂).2.2.2.1 := by
        intro p hp; simp only [domCycleOpenFrom_eq] at hp
        have hht := hemb.2.1; have hhb := hemb.2.2.1
        have hs1 : (domCycleSpec allFaces m i topH botD u₂).2.2.2.2 = 1 ∨
            (domCycleSpec allFaces m i topH botD u₂).2.2.2.2 = 2 →
            (domCycleSpec allFaces m i topH botD u₂).2.2.1 < 14 ∧
            (16 : ℤ) < (domCycleSpec allFaces m i topH botD u₂).2.2.2.1 := by
          simp only [domCycleSpec_eq]; split_ifs <;> dsimp only <;> intro h <;> first
            | omega | (have := hht u₂; omega) | simp at h
        have hs2 : (domCycleSpec allFaces m i topH botD u₂).2.2.2.2 = 3 ∨
            (domCycleSpec allFaces m i topH botD u₂).2.2.2.2 = 4 →
            (domCycleSpec allFaces m i topH botD u₂).2.2.1 < 2 ∧
            (4 : ℤ) < (domCycleSpec allFaces m i topH botD u₂).2.2.2.1 := by
          simp only [domCycleSpec_eq]; split_ifs <;> dsimp only <;> intro h <;> first
            | omega | (have := hhb (6 * m + 3 - u₂); omega) | simp at h
        generalize hk : (domCycleSpec allFaces m i topH botD u₂).2.2.2.2 = nk at hp hs1 hs2
        match nk with
        | 0 => exact hp
        | 1 =>
          have ⟨h1, h2⟩ := hs1 (Or.inl rfl)
          rcases hp with (h | h) | h
          · exact ⟨⟨h.1.1, lt_trans h.1.2 (by exact_mod_cast (by omega))⟩, h.2⟩
          · exact ⟨h.1, ⟨h.2.1, lt_trans h.2.2 (by exact_mod_cast (by omega))⟩⟩
          · exact ⟨h.1, ⟨lt_trans (by exact_mod_cast (by omega)) h.2.1, h.2.2⟩⟩
        | 2 =>
          have ⟨h1, h2⟩ := hs1 (Or.inr rfl)
          rcases hp with (h | h) | h
          · exact ⟨⟨lt_trans (by exact_mod_cast (by omega)) h.1.1, h.1.2⟩, h.2⟩
          · exact ⟨h.1, ⟨h.2.1, lt_trans h.2.2 (by exact_mod_cast (by omega))⟩⟩
          · exact ⟨h.1, ⟨lt_trans (by exact_mod_cast (by omega)) h.2.1, h.2.2⟩⟩
        | 3 =>
          have ⟨h1, h2⟩ := hs2 (Or.inl rfl)
          rcases hp with (h | h) | h
          · exact ⟨⟨lt_trans (by exact_mod_cast (by omega)) h.1.1, h.1.2⟩, h.2⟩
          · exact ⟨h.1, ⟨h.2.1, lt_trans h.2.2 (by exact_mod_cast (by omega))⟩⟩
          · exact ⟨h.1, ⟨lt_trans (by exact_mod_cast (by omega)) h.2.1, h.2.2⟩⟩
        | 4 =>
          have ⟨h1, h2⟩ := hs2 (Or.inr rfl)
          rcases hp with (h | h) | h
          · exact ⟨⟨h.1.1, lt_trans h.1.2 (by exact_mod_cast (by omega))⟩, h.2⟩
          · exact ⟨h.1, ⟨h.2.1, lt_trans h.2.2 (by exact_mod_cast (by omega))⟩⟩
          · exact ⟨h.1, ⟨lt_trans (by exact_mod_cast (by omega)) h.2.1, h.2.2⟩⟩
        | n + 5 => exact hp
      rw [Set.disjoint_left]
      intro p hp1 hp2
      have h1 := hsub1 hp1; have h2 := hsub2 hp2
      have hsep : (domCycleSpec allFaces m i topH botD u₁).2.1 ≤
            (domCycleSpec allFaces m i topH botD u₂).1 ∨
          (domCycleSpec allFaces m i topH botD u₂).2.1 ≤
            (domCycleSpec allFaces m i topH botD u₁).1 ∨
          (domCycleSpec allFaces m i topH botD u₁).2.2.2.1 ≤
            (domCycleSpec allFaces m i topH botD u₂).2.2.1 ∨
          (domCycleSpec allFaces m i topH botD u₂).2.2.2.1 ≤
            (domCycleSpec allFaces m i topH botD u₁).2.2.1 := by
        have hm := hemb.1; have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
        have hxl : domXL m i = domX0 m i + 6 := rfl
        have hbox : ∀ u, u < 6 * m + 6 →
            let s := domCycleSpec allFaces m i topH botD u
            (u ≤ 3 * m ∧ s.1 = domXL m i + 6 * (u : ℤ) ∧ s.2.1 = domXL m i + 6 * (u : ℤ) + 6 ∧
              s.2.2.1 = 12 ∧ 18 ≤ s.2.2.2.1) ∨
            (u = 3 * m + 1 ∧ s.1 = domXR m i ∧ s.2.1 = domXR m i + 6 ∧
              s.2.2.1 = 9 ∧ s.2.2.2.1 = 18) ∨
            (u = 3 * m + 2 ∧ s.1 = domXR m i ∧ s.2.1 = domXR m i + 6 ∧
              s.2.2.1 = 0 ∧ s.2.2.2.1 = 9) ∨
            (3 * m + 3 ≤ u ∧ u ≤ 6 * m + 3 ∧
              s.1 = domXL m i + 6 * ((6 * m + 3 - u : ℕ) : ℤ) ∧
              s.2.1 = domXL m i + 6 * ((6 * m + 3 - u : ℕ) : ℤ) + 6 ∧
              s.2.2.1 ≤ 0 ∧ s.2.2.2.1 = 6) ∨
            (u = 6 * m + 4 ∧ s.1 = domX0 m i ∧ s.2.1 = domXL m i ∧
              s.2.2.1 = 0 ∧ s.2.2.2.1 = 9) ∨
            (u = 6 * m + 5 ∧ s.1 = domX0 m i ∧ s.2.1 = domXL m i ∧
              s.2.2.1 = 9 ∧ s.2.2.2.1 = 18) := by
          intro u hu; dsimp only; simp only [domCycleSpec_eq]
          by_cases h1 : u ≤ 3 * m
          · left; refine ⟨h1, ?_, ?_, ?_, ?_⟩
            · simp only [h1, ↓reduceIte]
            · simp only [h1, ↓reduceIte]
            · simp only [h1, ↓reduceIte]
            · simp only [h1, ↓reduceIte]; exact hemb.2.1 u
          · by_cases h2 : u = 3 * m + 1
            · right; left; refine ⟨h2, ?_, ?_, ?_, ?_⟩ <;>
                (simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte])
            · by_cases h3 : u = 3 * m + 2
              · right; right; left; refine ⟨h3, ?_, ?_, ?_, ?_⟩ <;>
                  (simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte])
              · by_cases h4 : u ≤ 6 * m + 3
                · right; right; right; left; refine ⟨by omega, h4, ?_, ?_, ?_, ?_⟩
                  · simp only [h1, h2, h3, h4, ↓reduceIte]
                  · simp only [h1, h2, h3, h4, ↓reduceIte]
                  · simp only [h1, h2, h3, h4, ↓reduceIte]; exact hemb.2.2.1 _
                  · simp only [h1, h2, h3, h4, ↓reduceIte]
                · by_cases h5 : u = 6 * m + 4
                  · right; right; right; right; left; refine ⟨h5, ?_, ?_, ?_, ?_⟩ <;>
                      (simp only [h1, h2, h3, h4, ↓reduceIte]; simp only [h5, ↓reduceIte])
                  · right; right; right; right; right; refine ⟨by omega, ?_, ?_, ?_, ?_⟩ <;>
                      simp only [h1, h2, h3, h4, h5, ↓reduceIte]
        rcases hbox u₁ hu₁ with h1 | h1 | h1 | h1 | h1 | h1 <;>
          rcases hbox u₂ hu₂ with h2 | h2 | h2 | h2 | h2 | h2 <;> omega
      rcases hsep with h | h | h | h
      · have : ((domCycleSpec allFaces m i topH botD u₁).2.1 : ℝ) ≤
            ((domCycleSpec allFaces m i topH botD u₂).1 : ℝ) := by exact_mod_cast h
        linarith [h1.1.2, h2.1.1]
      · have : ((domCycleSpec allFaces m i topH botD u₂).2.1 : ℝ) ≤
            ((domCycleSpec allFaces m i topH botD u₁).1 : ℝ) := by exact_mod_cast h
        linarith [h2.1.2, h1.1.1]
      · have : ((domCycleSpec allFaces m i topH botD u₁).2.2.2.1 : ℝ) ≤
            ((domCycleSpec allFaces m i topH botD u₂).2.2.1 : ℝ) := by exact_mod_cast h
        linarith [h1.2.2, h2.2.1]
      · have : ((domCycleSpec allFaces m i topH botD u₂).2.2.2.1 : ℝ) ≤
            ((domCycleSpec allFaces m i topH botD u₁).2.2.1 : ℝ) := by exact_mod_cast h
        linarith [h2.2.2, h1.2.1]
    obtain ⟨x, hxna, hxU, _⟩ := hop1
    have hx1 : x ∈ domCycleOpenFrom allFaces m i topH botD u₁ := hxU ▸ mem_connectedComponentIn hxna
    exact Set.disjoint_left.mp hdisj hx1 (heq ▸ hx1)
  have ⟨x, hxna, hxU, _⟩ := hop1
  exact closure_ne_of_openFaces_ne hop1 hop2 isOpen_domCycleOpenFrom
    ⟨x, hxU ▸ mem_connectedComponentIn hxna⟩ hne_open

/-- Distinct pocket rectangles within the same embedded variable gadget are unequal. -/
lemma domPocketRect_ne_of_ne {allFaces : Bool} {m i k₁ k₂ : ℕ} {topH botD : ℕ → ℤ}
    {segs : SubdivisionInput} (hemb : DomVarEmbedded allFaces m i topH botD segs)
    (hk₁ : k₁ < 2 * m + 2) (hk₂ : k₂ < 2 * m + 2) (hne : k₁ ≠ k₂) :
    domPocketRect allFaces m i k₁ ≠ domPocketRect allFaces m i k₂ := by
  have hm := hemb.1
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  obtain ⟨hop1, _⟩ := domPocket_mem_of_embedded hemb hk₁
  obtain ⟨hop2, _⟩ := domPocket_mem_of_embedded hemb hk₂
  rw [← closure_domPocketOpen, ← closure_domPocketOpen]
  have hdisj : Disjoint (domPocketOpen allFaces m i k₁) (domPocketOpen allFaces m i k₂) := by
    rw [Set.disjoint_left]; intro p hp1 hp2
    have hsep : (domPocketCoords allFaces m i k₁).2.1 ≤ (domPocketCoords allFaces m i k₂).1 ∨
        (domPocketCoords allFaces m i k₂).2.1 ≤ (domPocketCoords allFaces m i k₁).1 ∨
        (domPocketCoords allFaces m i k₁).2.2.2 ≤ (domPocketCoords allFaces m i k₂).2.2.1 ∨
        (domPocketCoords allFaces m i k₂).2.2.2 ≤ (domPocketCoords allFaces m i k₁).2.2.1 := by
      simp only [domPocketCoords_eq]
      by_cases h1 : k₁ ≤ m <;> by_cases h2 : k₂ ≤ m <;> cases allFaces <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      all_goals try split_ifs
      all_goals omega
    simp only [domPocketOpen_eq] at hp1 hp2
    rcases hsep with h | h | h | h
    · have : ((domPocketCoords allFaces m i k₁).2.1 : ℝ) ≤
          ((domPocketCoords allFaces m i k₂).1 : ℝ) := by exact_mod_cast h
      linarith [hp1.1.2, hp2.1.1]
    · have : ((domPocketCoords allFaces m i k₂).2.1 : ℝ) ≤
          ((domPocketCoords allFaces m i k₁).1 : ℝ) := by exact_mod_cast h
      linarith [hp2.1.2, hp1.1.1]
    · have : ((domPocketCoords allFaces m i k₁).2.2.2 : ℝ) ≤
          ((domPocketCoords allFaces m i k₂).2.2.1 : ℝ) := by exact_mod_cast h
      linarith [hp1.2.2, hp2.2.1]
    · have : ((domPocketCoords allFaces m i k₂).2.2.2 : ℝ) ≤
          ((domPocketCoords allFaces m i k₁).2.2.1 : ℝ) := by exact_mod_cast h
      linarith [hp2.2.2, hp1.2.1]
  have ⟨x, hxna, hxU, _⟩ := hop1
  have hx1 : x ∈ domPocketOpen allFaces m i k₁ := hxU ▸ mem_connectedComponentIn hxna
  exact closure_ne_of_openFaces_ne hop1 hop2 isOpen_domPocketOpen ⟨x, hx1⟩
    (fun heq => Set.disjoint_left.mp hdisj hx1 (heq ▸ hx1))

/-- No cycle face equals a pocket rectangle in the same embedded variable gadget. -/
lemma domCycleFace_ne_domPocketRect {allFaces : Bool} {m i u k : ℕ} {topH botD : ℕ → ℤ}
    {segs : SubdivisionInput} (hemb : DomVarEmbedded allFaces m i topH botD segs)
    (hu : u < 6 * m + 6) (hk : k < 2 * m + 2) :
    domCycleFaceFrom allFaces m i topH botD u ≠ domPocketRect allFaces m i k := by
  have hm := hemb.1
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  obtain ⟨hop1, hcl1, _⟩ := domCycleFace_mem_of_embedded hemb hu
  obtain ⟨hop2, _⟩ := domPocket_mem_of_embedded hemb hk
  rw [← hcl1, ← closure_domPocketOpen]
  have hdisj : Disjoint (domPocketOpen allFaces m i k)
      (domCycleOpenFrom allFaces m i topH botD u) := by
    rw [Set.disjoint_left]; intro p hp1 hp2
    have hna : p ∉ arrangement segs := by
      obtain ⟨x, _, hU, _⟩ := hop2
      exact connectedComponentIn_subset (arrangement segs)ᶜ x (hU ▸ hp1)
    have h_eq := boundedOpenFaces_eq_of_mem hop2 hop1 hp1 hp2
    -- Every pocket open rect has width ≤ 2 and height 2, whereas every cycle open face contains
    -- a point outside the pocket's bounding `intRect` (height ≥ 6, width 6)
    have hcl_eq : domPocketRect allFaces m i k = domCycleFaceFrom allFaces m i topH botD u := by
      rw [← closure_domPocketOpen, h_eq, hcl1]
    have hwid_p : ∀ q₁ q₂ : ℝ × ℝ, q₁ ∈ domPocketRect allFaces m i k →
        q₂ ∈ domPocketRect allFaces m i k → q₂.1 - q₁.1 ≤ 2 := by
      intro q₁ q₂ h1 h2
      simp only [domPocketRect_eq, domPocketCoords_eq] at h1 h2
      by_cases hkm : k ≤ m <;> cases allFaces <;>
        simp only [hkm, Bool.false_eq_true, ↓reduceIte, mem_intRect_iff] at h1 h2
      · have hle : (if k < m then domXL m i + 18 * (k : ℤ) + 7 else domXR m i) -
            (domXL m i + 18 * (k : ℤ) + 5) ≤ 2 := by split_ifs <;> omega
        have : ((if k < m then domXL m i + 18 * (k : ℤ) + 7 else domXR m i : ℤ) : ℝ) -
            ((domXL m i + 18 * (k : ℤ) + 5 : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hle
        linarith [h1.1.1, h2.1.2]
      · push_cast at h1 h2; linarith [h1.1.1, h2.1.2]
      · have hle : (domXL m i + 18 * ((2 * m + 1 - k : ℕ) : ℤ) + 1) -
            (if 0 < 2 * m + 1 - k then domXL m i + 18 * ((2 * m + 1 - k : ℕ) : ℤ) - 1
              else domXL m i) ≤ 2 := by split_ifs <;> omega
        have : ((domXL m i + 18 * ((2 * m + 1 - k : ℕ) : ℤ) + 1 : ℤ) : ℝ) -
            ((if 0 < 2 * m + 1 - k then domXL m i + 18 * ((2 * m + 1 - k : ℕ) : ℤ) - 1
              else domXL m i : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hle
        linarith [h1.1.1, h2.1.2]
      · push_cast at h1 h2; linarith [h1.1.1, h2.1.2]
    -- Every cycle face contains both `(s.1, s.2.2.1)` and `(s.2.1, s.2.2.1)` with `s.2.1 - s.1 = 6`
    set s := domCycleSpec allFaces m i topH botD u
    have hsw : s.2.1 - s.1 = 6 := by
      have hxl : domXL m i = domX0 m i + 6 := rfl
      dsimp only [s]; simp only [domCycleSpec_eq]; split_ifs <;> dsimp only <;> omega
    have hsh : s.2.2.1 ≤ s.2.2.2.1 ∧ (s.2.2.2.2 = 1 ∨ s.2.2.2.2 = 2 → s.2.2.1 ≤ 14) ∧
        (s.2.2.2.2 = 3 ∨ s.2.2.2.2 = 4 → s.2.2.1 ≤ 2) := by
      have hht := hemb.2.1; have hhb := hemb.2.2.1
      dsimp only [s]; simp only [domCycleSpec_eq]
      refine ⟨?_, ?_, ?_⟩
      · split_ifs <;> dsimp only <;>
          first | omega | (have := hht u; omega) | (have := hhb (6 * m + 3 - u); omega)
      · split_ifs <;> dsimp only <;> intro h <;> first | omega | simp at h
      · split_ifs <;> dsimp only <;> intro h <;> first
          | omega | (have := hhb (6 * m + 3 - u); omega) | simp at h
    have hpt1 : ((s.1 : ℝ), (s.2.2.1 : ℝ)) ∈ domCycleFaceFrom allFaces m i topH botD u :=
      mem_domCycleFaceFrom_of_rect ⟨⟨le_rfl, by exact_mod_cast (by omega : s.1 ≤ s.2.1)⟩,
        ⟨le_rfl, by exact_mod_cast hsh.1⟩⟩
        ⟨fun h => Or.inl (by exact_mod_cast hsh.2.1 h),
          fun h => Or.inl (by exact_mod_cast hsh.2.2 h)⟩
    have hpt2 : ((s.2.1 : ℝ), (s.2.2.1 : ℝ)) ∈ domCycleFaceFrom allFaces m i topH botD u :=
      mem_domCycleFaceFrom_of_rect ⟨⟨by exact_mod_cast (by omega : s.1 ≤ s.2.1), le_rfl⟩,
        ⟨le_rfl, by exact_mod_cast hsh.1⟩⟩
        ⟨fun h => Or.inl (by exact_mod_cast hsh.2.1 h),
          fun h => Or.inl (by exact_mod_cast hsh.2.2 h)⟩
    have h6 := hwid_p _ _ (hcl_eq ▸ hpt1) (hcl_eq ▸ hpt2)
    have : (s.2.1 : ℝ) - (s.1 : ℝ) = 6 := by exact_mod_cast hsw
    linarith
  have ⟨x, hxna, hxU, _⟩ := hop1
  have hx1 : x ∈ domCycleOpenFrom allFaces m i topH botD u := hxU ▸ mem_connectedComponentIn hxna
  exact closure_ne_of_openFaces_ne hop1 hop2 isOpen_domCycleOpenFrom ⟨x, hx1⟩
    (fun heq => Set.disjoint_left.mp hdisj (heq ▸ hx1) hx1)

/-- In any embedded variable gadget, a buffer face `r_{3k+2}` is disjoint from every pocket `p_{k'}`
and from every non-buffer cycle face `r_u` (`u % 3 ≠ 2`) except its two cycle neighbors
`r_{3k+1}` and `r_{(3k+3) % (6m+6)}`. -/
lemma domBuffer_nbr_in_buckets {allFaces : Bool} {m i k : ℕ} {topH botD : ℕ → ℤ}
    {segs : SubdivisionInput} (hemb : DomVarEmbedded allFaces m i topH botD segs)
    (hk : k < 2 * m + 2) :
    (∀ k' < 2 * m + 2,
      Disjoint (domCycleFaceFrom allFaces m i topH botD (3 * k + 2))
        (domPocketRect allFaces m i k')) ∧
    (∀ u < 6 * m + 6, u % 3 ≠ 2 →
      (domCycleFaceFrom allFaces m i topH botD (3 * k + 2) ∩
        domCycleFaceFrom allFaces m i topH botD u).Nonempty →
      u = 3 * k + 1 ∨ u = (3 * k + 3) % (6 * m + 6)) := by
  have hm := hemb.1
  have htop := hemb.2.1
  have hbot := hemb.2.2.1
  have htop_mod := hemb.2.2.2.2.2.1
  have hbot_mod := hemb.2.2.2.2.2.2.1
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  have hxl : domXL m i = domX0 m i + 6 := rfl
  constructor
  · intro k' hk'
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have hmem : domCycleFaceFrom allFaces m i topH botD (3 * k + 2) ∈
        if allFaces then boundedFaces segs else rectFaces segs := by
      obtain ⟨hop, hcl, hrec⟩ := domCycleFace_mem_of_embedded hemb (u := 3 * k + 2) (by omega)
      cases hAF : allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · subst hAF; exact hrec rfl
      · subst hAF; exact ⟨_, hop, hcl⟩
    rcases domPocket_nbr_of_embedded hemb hk' hmem ⟨p, hp1, hp2⟩ with h | h | h
    · exact domCycleFace_ne_domPocketRect hemb (by omega) hk' h
    · exact domCycleFace_ne_of_ne hemb (by omega) (by omega) (by omega) h
    · exact domCycleFace_ne_of_ne hemb (by omega) (by omega) (by omega) h
  · intro u hu hum ⟨p, hp1, hp2⟩
    have hsub1 := domCycleFace_subset_specRect htop hbot hp1
    have hsub2 := domCycleFace_subset_specRect htop hbot hp2
    -- Both lie in their bounding boxes; coordinate separation forces `u ∈ {3k+1, (3k+3)%(6m+6)}`
    by_contra hne
    push Not at hne
    have hsep : (domCycleSpec allFaces m i topH botD (3 * k + 2)).2.1 <
          (domCycleSpec allFaces m i topH botD u).1 ∨
        (domCycleSpec allFaces m i topH botD u).2.1 <
          (domCycleSpec allFaces m i topH botD (3 * k + 2)).1 ∨
        (domCycleSpec allFaces m i topH botD (3 * k + 2)).2.2.2.1 <
          (domCycleSpec allFaces m i topH botD u).2.2.1 ∨
        (domCycleSpec allFaces m i topH botD u).2.2.2.1 <
          (domCycleSpec allFaces m i topH botD (3 * k + 2)).2.2.1 := by
      have hne1 : u ≠ 3 * k + 1 := hne.1
      have hne2 : u ≠ (3 * k + 3) % (6 * m + 6) := hne.2
      have htu := htop u
      have hbu := hbot (6 * m + 3 - u)
      have ht_buf : topH (3 * k + 2) = 18 := htop_mod (3 * k + 2) (by omega)
      have hb_buf : 3 * k + 2 ≤ 6 * m + 3 → 3 * m + 3 ≤ 3 * k + 2 →
          botD (6 * m + 3 - (3 * k + 2)) = 0 := fun h1 h2 =>
        hbot_mod (6 * m + 3 - (3 * k + 2)) (by omega)
      have hbox : ∀ v, v < 6 * m + 6 →
          let s := domCycleSpec allFaces m i topH botD v
          (v ≤ 3 * m ∧ s.1 = domXL m i + 6 * (v : ℤ) ∧ s.2.1 = domXL m i + 6 * (v : ℤ) + 6 ∧
            s.2.2.1 = 12 ∧ s.2.2.2.1 = topH v) ∨
          (v = 3 * m + 1 ∧ s.1 = domXR m i ∧ s.2.1 = domXR m i + 6 ∧
            s.2.2.1 = 9 ∧ s.2.2.2.1 = 18) ∨
          (v = 3 * m + 2 ∧ s.1 = domXR m i ∧ s.2.1 = domXR m i + 6 ∧
            s.2.2.1 = 0 ∧ s.2.2.2.1 = 9) ∨
          (3 * m + 3 ≤ v ∧ v ≤ 6 * m + 3 ∧
            s.1 = domXL m i + 6 * ((6 * m + 3 - v : ℕ) : ℤ) ∧
            s.2.1 = domXL m i + 6 * ((6 * m + 3 - v : ℕ) : ℤ) + 6 ∧
            s.2.2.1 = botD (6 * m + 3 - v) ∧ s.2.2.2.1 = 6) ∨
          (v = 6 * m + 4 ∧ s.1 = domX0 m i ∧ s.2.1 = domXL m i ∧
            s.2.2.1 = 0 ∧ s.2.2.2.1 = 9) ∨
          (v = 6 * m + 5 ∧ s.1 = domX0 m i ∧ s.2.1 = domXL m i ∧
            s.2.2.1 = 9 ∧ s.2.2.2.1 = 18) := by
        intro v hv; dsimp only; simp only [domCycleSpec_eq]
        by_cases h1 : v ≤ 3 * m
        · left; refine ⟨h1, ?_, ?_, ?_, ?_⟩ <;> simp only [h1, ↓reduceIte]
        · by_cases h2 : v = 3 * m + 1
          · right; left; refine ⟨h2, ?_, ?_, ?_, ?_⟩ <;>
              (simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte])
          · by_cases h3 : v = 3 * m + 2
            · right; right; left; refine ⟨h3, ?_, ?_, ?_, ?_⟩ <;>
                (simp only [h1, h2, ↓reduceIte]; simp only [h3, ↓reduceIte])
            · by_cases h4 : v ≤ 6 * m + 3
              · right; right; right; left; refine ⟨by omega, h4, ?_, ?_, ?_, ?_⟩ <;>
                  simp only [h1, h2, h3, h4, ↓reduceIte]
              · by_cases h5 : v = 6 * m + 4
                · right; right; right; right; left; refine ⟨h5, ?_, ?_, ?_, ?_⟩ <;>
                    (simp only [h1, h2, h3, h4, ↓reduceIte]; simp only [h5, ↓reduceIte])
                · right; right; right; right; right; refine ⟨by omega, ?_, ?_, ?_, ?_⟩ <;>
                    simp only [h1, h2, h3, h4, h5, ↓reduceIte]
      rcases hbox (3 * k + 2) (by omega) with hk_b | hk_b | hk_b | hk_b | hk_b | hk_b
      · have hmod_eq : (3 * k + 3) % (6 * m + 6) = 3 * k + 3 := Nat.mod_eq_of_lt (by omega)
        rw [hmod_eq] at hne2
        rcases hbox u hu with hu_b | hu_b | hu_b | hu_b | hu_b | hu_b <;> omega
      · omega
      · have hmod_eq : (3 * k + 3) % (6 * m + 6) = 3 * m + 3 := by
          rw [show 3 * k + 3 = 3 * m + 3 by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [hmod_eq] at hne2
        rcases hbox u hu with hu_b | hu_b | hu_b | hu_b | hu_b | hu_b <;> omega
      · have hmod_eq : (3 * k + 3) % (6 * m + 6) = 3 * k + 3 := Nat.mod_eq_of_lt (by omega)
        rw [hmod_eq] at hne2
        have hbb := hb_buf hk_b.2.1 hk_b.1
        rcases hbox u hu with hu_b | hu_b | hu_b | hu_b | hu_b | hu_b <;> omega
      · omega
      · have hmod_eq : (3 * k + 3) % (6 * m + 6) = 0 := by
          rw [show 3 * k + 3 = 6 * m + 6 by omega, Nat.mod_self]
        rw [hmod_eq] at hne2
        rcases hbox u hu with hu_b | hu_b | hu_b | hu_b | hu_b | hu_b <;> omega
    rcases hsep with h | h | h | h
    · have : ((domCycleSpec allFaces m i topH botD (3 * k + 2)).2.1 : ℝ) <
          ((domCycleSpec allFaces m i topH botD u).1 : ℝ) := by exact_mod_cast h
      linarith [hsub1.1.2, hsub2.1.1]
    · have : ((domCycleSpec allFaces m i topH botD u).2.1 : ℝ) <
          ((domCycleSpec allFaces m i topH botD (3 * k + 2)).1 : ℝ) := by exact_mod_cast h
      linarith [hsub2.1.2, hsub1.1.1]
    · have : ((domCycleSpec allFaces m i topH botD (3 * k + 2)).2.2.2.1 : ℝ) <
          ((domCycleSpec allFaces m i topH botD u).2.2.1 : ℝ) := by exact_mod_cast h
      linarith [hsub1.2.2, hsub2.2.1]
    · have : ((domCycleSpec allFaces m i topH botD u).2.2.2.1 : ℝ) <
          ((domCycleSpec allFaces m i topH botD (3 * k + 2)).2.2.1 : ℝ) := by exact_mod_cast h
      linarith [hsub2.2.2, hsub1.2.1]

/-- Cycle index `u < 6m + 6` of the literal leg attached to port `(side, p, pol)`. -/
@[expose] def domAttachCycleIdx (m : ℕ) (side : Bool) (p : ℕ) (pol : Bool) : ℕ :=
  if side then domFaceIdx true p pol else 6 * m + 3 - domFaceIdx false p pol

lemma domAttachCycleIdx_lt {m p : ℕ} (hp : p < m) (side pol : Bool) :
    domAttachCycleIdx m side p pol < 6 * m + 6 := by
  unfold domAttachCycleIdx; simp only [domFaceIdx_eq]
  cases side <;> cases pol <;> simp <;> omega

lemma domAttachCycleIdx_mod {m p : ℕ} (hp : p < m) (side pol : Bool) :
    domAttachCycleIdx m side p pol % 3 = if pol then 1 else 0 := by
  unfold domAttachCycleIdx; simp only [domFaceIdx_eq]
  cases side <;> cases pol <;> simp <;> omega

/-- Each of the 3 literal legs of clause `c` intersects `domClauseRect φ c`. -/
lemma domClauseRect_adj_leg (allFaces : Bool) {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) {v : ℕ} {pol : Bool}
    (hlit : (v = c.v1 ∧ pol = c.p1) ∨ (v = c.v2 ∧ pol = c.p2) ∨ (v = c.v3 ∧ pol = c.p3)) :
    (domClauseRect φ c ∩ domCycleFace allFaces φ v
      (domAttachCycleIdx φ.clauses.length c.side (portRank φ v c) pol)).Nonempty := by
  have hm := hval.2.1
  have hcv := hval.2.2.2.1 c hc
  have hv12 := hcv.1
  have hv23 := hcv.2.1
  have hch := hcv.2.2.2
  set m := φ.clauses.length
  set p := portRank φ v c
  have hp : p < m := portRank_lt_length hval hc v
  set j := domFaceIdx c.side p pol
  have hj_le : j ≤ 3 * m := domFaceIdx_le hp c.side pol
  have hv_mem : clauseTouches c v = true := by
    simp only [clauseTouches_eq]
    rcases hlit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hpol_eq : pol = domClausePol c v := by
    simp only [domClausePol_eq]
    rcases hlit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · simp [show c.v1 ≠ c.v2 by omega]
    · simp [show c.v1 ≠ c.v3 by omega, show c.v2 ≠ c.v3 by omega]
  have hleg := domLegHeight_eq_of_clause hval hc hv_mem
  rw [← hpol_eq] at hleg
  have hml : φ.clauses.length = m := rfl
  have hx_in : domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ) ≤
      domXL m v + 6 * (j : ℤ) ∧
      domXL m v + 6 * (j : ℤ) ≤
      domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6 := by
    rcases hlit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) c.side c.p1
      have hlt := domX0_lt_of_lt (m := m) (lt_trans hcv.1 hcv.2.1)
      dsimp only [j, p]; simp only [domXR_eq] at hlt; simp only [domXL_eq] at hlt ⊢; omega
    · have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) c.side c.p1
      have h2 := domFaceIdx_le (portRank_lt_length hval hc c.v2) c.side c.p2
      have hlt1 := domX0_lt_of_lt (m := m) hcv.1
      have hlt2 := domX0_lt_of_lt (m := m) hcv.2.1
      dsimp only [j,
        p]; simp only [domXR_eq] at hlt1 hlt2; simp only [domXL_eq] at hlt1 hlt2 ⊢; omega
    · have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) c.side c.p1
      have hlt := domX0_lt_of_lt (m := m) (lt_trans hcv.1 hcv.2.1)
      dsimp only [j, p]; simp only [domXR_eq] at hlt; simp only [domXL_eq] at hlt ⊢; omega
  cases hcs : c.side
  · -- Bottom clause: touch at `(domXL m v + 6*j, -6*c.height)`
    refine ⟨(((domXL m v + 6 * (j : ℤ) : ℤ) : ℝ), ((-(6 * (c.height : ℤ)) : ℤ) : ℝ)), ?_, ?_⟩
    · simp only [domClauseRect_eq]; simp only [hml, hcs, Bool.false_eq_true, ↓reduceIte]
      rw [hcs] at hx_in
      exact ⟨⟨by dsimp only; exact_mod_cast hx_in.1, by dsimp only; exact_mod_cast hx_in.2⟩,
        ⟨by dsimp only; exact_mod_cast
            (by omega : -(6 * (c.height : ℤ)) - 3 ≤ -(6 * (c.height : ℤ))),
          le_rfl⟩⟩
    · unfold domAttachCycleIdx; simp only [domCycleFace_eq, hml, Bool.false_eq_true, ↓reduceIte]
      have hj_pos : 1 ≤ domFaceIdx false p pol := by simp only [domFaceIdx_eq]; cases pol <;> simp
      have hju : 6 * m + 3 - (6 * m + 3 - domFaceIdx false p pol) = domFaceIdx false p pol := by
        have := domFaceIdx_le hp false pol; omega
      have hbot_eq : domBotY φ v (domFaceIdx false p pol) = -(6 * (c.height : ℤ)) := by
        simp only [domBotY_eq]; dsimp only [p]; rw [← hcs, hleg]
      apply mem_domCycleFaceFrom_of_rect
      · simp only [domCycleSpec_eq]
        simp only [show ¬(6 * m + 3 - domFaceIdx false p pol ≤ 3 * m) by
            have := domFaceIdx_le hp false pol; omega,
          show 6 * m + 3 - domFaceIdx false p pol ≠ 3 * m + 1 by
            have := domFaceIdx_le hp false pol; omega,
          show 6 * m + 3 - domFaceIdx false p pol ≠ 3 * m + 2 by
            have := domFaceIdx_le hp false pol; omega,
          show 6 * m + 3 - domFaceIdx false p pol ≤ 6 * m + 3 by omega, hju, ↓reduceIte]
        rw [hbot_eq]
        exact ⟨⟨by dsimp only [j]; rw [hcs],
          by dsimp only [j]; rw [hcs]; exact_mod_cast (by omega :
            domXL m v + 6 * (domFaceIdx false p pol : ℤ) ≤
            domXL m v + 6 * (domFaceIdx false p pol : ℤ) + 6)⟩,
          ⟨le_rfl, by exact_mod_cast (by omega : -(6 * (c.height : ℤ)) ≤ 6)⟩⟩
      · exact ⟨fun _ => Or.inl (by exact_mod_cast (by omega : -(6 * (c.height : ℤ)) ≤ 14)),
          fun _ => Or.inl (by exact_mod_cast (by omega : -(6 * (c.height : ℤ)) ≤ 2))⟩
  · -- Top clause: touch at `(domXL m v + 6*j, 18 + 6*c.height)`
    refine ⟨(((domXL m v + 6 * (j : ℤ) : ℤ) : ℝ), ((18 + 6 * (c.height : ℤ) : ℤ) : ℝ)), ?_, ?_⟩
    · simp only [domClauseRect_eq]; simp only [hml, hcs, ↓reduceIte]
      rw [hcs] at hx_in
      exact ⟨⟨by dsimp only; exact_mod_cast hx_in.1, by dsimp only; exact_mod_cast hx_in.2⟩,
        ⟨le_rfl, by dsimp only; exact_mod_cast (by omega :
          (18 : ℤ) + 6 * (c.height : ℤ) ≤ 21 + 6 * (c.height : ℤ))⟩⟩
    · unfold domAttachCycleIdx; simp only [domCycleFace_eq, hml, ↓reduceIte]
      have htop_eq : domTopY φ v (domFaceIdx true p pol) = 18 + 6 * (c.height : ℤ) := by
        simp only [domTopY_eq]; dsimp only [p]; rw [← hcs, hleg]
      apply mem_domCycleFaceFrom_of_rect
      · simp only [domCycleSpec_eq]
        simp only [domFaceIdx_le hp true pol, ↓reduceIte]
        rw [htop_eq]
        exact ⟨⟨by dsimp only [j]; rw [hcs],
          by dsimp only [j]; rw [hcs]; exact_mod_cast (by omega :
            domXL m v + 6 * (domFaceIdx true p pol : ℤ) ≤
            domXL m v + 6 * (domFaceIdx true p pol : ℤ) + 6)⟩,
          ⟨by exact_mod_cast (by omega : (12 : ℤ) ≤ 18 + 6 * (c.height : ℤ)), le_rfl⟩⟩
      · exact ⟨fun _ => Or.inr (by exact_mod_cast (by omega : (16 : ℤ) ≤ 18 + 6 * (c.height : ℤ))),
          fun _ => Or.inr (by exact_mod_cast (by omega : (4 : ℤ) ≤ 18 + 6 * (c.height : ℤ)))⟩

/-- No pocket rectangle intersects any clause rectangle, and the ONLY cycle faces intersecting
`domClauseRect φ c` are the 3 literal legs of `c`. -/
lemma domClauseRect_nbr_in_buckets {allFaces : Bool} {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) {i : ℕ} (hi : i < φ.numVars) :
    (∀ k < 2 * φ.clauses.length + 2,
      Disjoint (domClauseRect φ c) (domPocketRect allFaces φ.clauses.length i k)) ∧
    (∀ u < 6 * φ.clauses.length + 6,
      (domClauseRect φ c ∩ domCycleFace allFaces φ i u).Nonempty →
      (i = c.v1 ∧ u = domAttachCycleIdx φ.clauses.length c.side (portRank φ c.v1 c) c.p1) ∨
      (i = c.v2 ∧ u = domAttachCycleIdx φ.clauses.length c.side (portRank φ c.v2 c) c.p2) ∨
      (i = c.v3 ∧ u = domAttachCycleIdx φ.clauses.length c.side (portRank φ c.v3 c) c.p3)) := by
  have hm := hval.2.1
  have hcv := hval.2.2.2.1 c hc
  have hch := hcv.2.2.2
  set m := φ.clauses.length
  constructor
  · intro k hk
    rw [Set.disjoint_left]; intro p hp1 hp2
    have hyc : (c.side = true → (24 : ℝ) ≤ p.2) ∧ (c.side = false → p.2 ≤ (-6 : ℝ)) := by
      simp only [domClauseRect_eq] at hp1
      constructor <;> intro hcs <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hp1
      · have h1 : (24 : ℝ) ≤ ((18 + 6 * (c.height : ℤ) : ℤ) : ℝ) := by exact_mod_cast (by omega)
        linarith [hp1.2.1]
      · have h1 : ((-(6 * (c.height : ℤ)) : ℤ) : ℝ) ≤ (-6 : ℝ) := by exact_mod_cast (by omega)
        linarith [hp1.2.2]
    have hyp : (2 : ℝ) ≤ p.2 ∧ p.2 ≤ (16 : ℝ) := by
      simp only [domPocketRect_eq, domPocketCoords_eq] at hp2
      by_cases hkm : k ≤ m <;> cases allFaces <;>
        simp only [hkm, Bool.false_eq_true, ↓reduceIte, mem_intRect_iff] at hp2
      all_goals (push_cast at hp2; exact ⟨by linarith [hp2.2.1], by linarith [hp2.2.2]⟩)
    cases hcs : c.side
    · linarith [hyc.2 hcs, hyp.1]
    · linarith [hyc.1 hcs, hyp.2]
  · intro u hu ⟨p, hp1, hp2⟩
    have hsub := domCycleFace_subset_specRect (domTopY_ge_18 φ i) (domBotY_le_0 φ i) hp2
    have hml : φ.clauses.length = m := rfl
    rw [hml] at hsub
    set x1 := domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ)
    set x3 := domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6
    -- Helper: if a leg `(i, j)` on `c.side` reaches height `≥ c.height` and overlaps `[x1, x3]`,
    -- then its owning clause `c'` must equal `c`.
    have hleg_eq_c : ∀ (j : ℕ), 0 < domLegHeight φ c.side i j →
        c.height ≤ domLegHeight φ c.side i j →
        (x1 : ℝ) ≤ ((domXL m i + 6 * (j : ℤ) + 6 : ℤ) : ℝ) →
        ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ) ≤ (x3 : ℝ) →
        (i = c.v1 ∧ j = domFaceIdx c.side (portRank φ c.v1 c) c.p1) ∨
        (i = c.v2 ∧ j = domFaceIdx c.side (portRank φ c.v2 c) c.p2) ∨
        (i = c.v3 ∧ j = domFaceIdx c.side (portRank φ c.v3 c) c.p3) := by
      intro j hpos hge hlo hhi
      have hloz : x1 ≤ domXL m i + 6 * (j : ℤ) + 6 := by exact_mod_cast hlo
      have hhiz : domXL m i + 6 * (j : ℤ) ≤ x3 := by exact_mod_cast hhi
      obtain ⟨c', hc', hcs', hv', hj', hh'⟩ := exists_clause_of_domLegHeight_pos hval hpos
      have hv'_or : i = c'.v1 ∨ i = c'.v2 ∨ i = c'.v3 := by
        simp only [clauseTouches_eq] at hv'
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hv'
        rcases hv' with (h | h) | h <;> tauto
      have heq : c' = c := by
        by_contra hne
        by_cases hgt : c.height < c'.height
        · rcases rp3_clause_nonCrossing_port hval hc hc' hcs'.symm hgt hv' with
            hvlt | ⟨rfl, hplt⟩ | ⟨rfl, hpgt⟩ | hvgt
          · have hltX := domX0_lt_of_lt (m := m) hvlt
            have hjle := domFaceIdx_le (portRank_lt_length hval hc' i) c'.side (domClausePol c' i)
            rw [hcs', hj'] at hjle
            dsimp only [x1] at hloz; simp only [domXR_eq, domXL_eq] at hltX hloz; omega
          · have hlt_idx : j + 1 < domFaceIdx c.side (portRank φ c.v1 c) c.p1 := by
              rw [← hj']; simp only [domFaceIdx_eq]
              cases c.side <;> cases domClausePol c' c.v1 <;> cases c.p1 <;> simp <;> omega
            dsimp only [x1] at hloz; omega
          · have hgt_idx : domFaceIdx c.side (portRank φ c.v3 c) c.p3 + 1 < j := by
              rw [← hj']; simp only [domFaceIdx_eq]
              cases c.side <;> cases domClausePol c' c.v3 <;> cases c.p3 <;> simp <;> omega
            dsimp only [x3] at hhiz; omega
          · have hltX := domX0_lt_of_lt (m := m) hvgt
            have h3le := domFaceIdx_le (portRank_lt_length hval hc c.v3) c.side c.p3
            dsimp only [x3] at hhiz; simp only [domXR_eq, domXL_eq] at hltX hhiz; omega
        · have hheq : c'.height = c.height := by omega
          rcases rp3_clause_sameHeight_disjoint hval hc' hc hne hcs' hheq with hlt | hgt
          · have hcv' := hval.2.2.2.1 c' hc'
            have hv12' := hcv'.1; have hv23' := hcv'.2.1
            have hvle : i ≤ c'.v3 := by rcases hv'_or with rfl | rfl | rfl <;> omega
            have hltX := domX0_lt_of_lt (m := m) (lt_of_le_of_lt hvle hlt)
            have hjle := domFaceIdx_le (portRank_lt_length hval hc' i) c'.side (domClausePol c' i)
            rw [hcs', hj'] at hjle
            dsimp only [x1] at hloz; simp only [domXR_eq, domXL_eq] at hltX hloz; omega
          · have hcv' := hval.2.2.2.1 c' hc'
            have hv12' := hcv'.1; have hv23' := hcv'.2.1
            have hvge : c'.v1 ≤ i := by rcases hv'_or with rfl | rfl | rfl <;> omega
            have hltX := domX0_lt_of_lt (m := m) (lt_of_lt_of_le hgt hvge)
            have h3le := domFaceIdx_le (portRank_lt_length hval hc c.v3) c.side c.p3
            dsimp only [x3] at hhiz; simp only [domXR_eq, domXL_eq] at hltX hhiz; omega
      subst c'
      have hv12 := hcv.1; have hv23 := hcv.2.1
      rcases hv'_or with rfl | rfl | rfl
      · left; exact ⟨rfl, by simpa [domClausePol_eq] using hj'.symm⟩
      · right; left; exact ⟨rfl, by
          simpa [domClausePol_eq, show c.v1 ≠ c.v2 by omega] using hj'.symm⟩
      · right; right; exact ⟨rfl, by
          simpa [domClausePol_eq, show c.v1 ≠ c.v3 by omega,
            show c.v2 ≠ c.v3 by omega] using hj'.symm⟩
    cases hcs : c.side
    · -- Bottom clause: `p.2 ≤ -6*c.height ≤ -6`, so `u` is a bottom face `3m+3 ≤ u ≤ 6m+3`
      simp only [domClauseRect_eq] at hp1; simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hp1
      have hpy : p.2 ≤ ((-(6 * (c.height : ℤ)) : ℤ) : ℝ) := hp1.2.2
      have hu_bot : ¬(u ≤ 3 * m) ∧ u ≠ 3 * m + 1 ∧ u ≠ 3 * m + 2 ∧ u ≤ 6 * m + 3 := by
        simp only [domCycleSpec_eq] at hsub
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h1; simp only [h1, ↓reduceIte] at hsub
          have : (-(6 * (c.height : ℤ)) : ℤ) < 12 := by omega
          have : ((-(6 * (c.height : ℤ)) : ℤ) : ℝ) < ((12 : ℤ) : ℝ) := by exact_mod_cast this
          linarith [hsub.2.1]
        · intro h2; simp only [show ¬(u ≤ 3 * m) by omega, ↓reduceIte] at hsub
          simp only [h2, ↓reduceIte] at hsub
          have : ((-(6 * (c.height : ℤ)) : ℤ) : ℝ) < ((9 : ℤ) : ℝ) := by exact_mod_cast (by omega)
          linarith [hsub.2.1]
        · intro h3
          simp only [show ¬(u ≤ 3 * m) by omega, show u ≠ 3 * m + 1 by omega, ↓reduceIte] at hsub
          simp only [h3, ↓reduceIte] at hsub
          have : ((-(6 * (c.height : ℤ)) : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by exact_mod_cast (by omega)
          linarith [hsub.2.1]
        · by_contra h4
          by_cases h5 : u = 6 * m + 4
          · simp only [show ¬(u ≤ 3 * m) by omega, show u ≠ 3 * m + 1 by omega,
              show u ≠ 3 * m + 2 by omega, h4, ↓reduceIte] at hsub
            simp only [h5, ↓reduceIte] at hsub
            have : ((-(6 * (c.height : ℤ)) : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by
              exact_mod_cast (by omega)
            linarith [hsub.2.1]
          · simp only [show ¬(u ≤ 3 * m) by omega, show u ≠ 3 * m + 1 by omega,
              show u ≠ 3 * m + 2 by omega, h4, h5, ↓reduceIte] at hsub
            have : ((-(6 * (c.height : ℤ)) : ℤ) : ℝ) < ((9 : ℤ) : ℝ) := by
              exact_mod_cast (by omega)
            linarith [hsub.2.1]
      simp only [domCycleSpec_eq] at hsub
      simp only [hu_bot.1, hu_bot.2.1, hu_bot.2.2.1, hu_bot.2.2.2, ↓reduceIte] at hsub
      set j := 6 * m + 3 - u
      have hge : c.height ≤ domLegHeight φ false i j := by
        have hb : (domBotY φ i j : ℝ) ≤ ((-(6 * (c.height : ℤ)) : ℤ) : ℝ) := le_trans hsub.2.1 hpy
        have hbz : domBotY φ i j ≤ -(6 * (c.height : ℤ)) := by exact_mod_cast hb
        simp only [domBotY_eq] at hbz; omega
      have hlo : (x1 : ℝ) ≤ ((domXL m i + 6 * (j : ℤ) + 6 : ℤ) : ℝ) := by
        have hx1e : (x1 : ℝ) = ((domXL m c.v1 +
            6 * (domFaceIdx false (portRank φ c.v1 c) c.p1 : ℤ) : ℤ) : ℝ) := by
          dsimp only [x1]; rw [hcs]
        rw [hx1e]; exact le_trans hp1.1.1 hsub.1.2
      have hhi : ((domXL m i + 6 * (j : ℤ) : ℤ) : ℝ) ≤ (x3 : ℝ) := by
        have hx3e : (x3 : ℝ) = ((domXL m c.v3 +
            6 * (domFaceIdx false (portRank φ c.v3 c) c.p3 : ℤ) + 6 : ℤ) : ℝ) := by
          dsimp only [x3]; rw [hcs]
        rw [hx3e]; exact le_trans hsub.1.1 hp1.1.2
      rw [← hcs] at hge
      rcases hleg_eq_c j (by omega) hge hlo hhi with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩
      · left; refine ⟨rfl, ?_⟩
        unfold domAttachCycleIdx; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hcs] at hj; omega
      · right; left; refine ⟨rfl, ?_⟩
        unfold domAttachCycleIdx; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hcs] at hj; omega
      · right; right; refine ⟨rfl, ?_⟩
        unfold domAttachCycleIdx; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hcs] at hj; omega
    · -- Top clause: `p.2 ≥ 18 + 6*c.height ≥ 24`, so `u` must be a top cycle face `u ≤ 3m`
      simp only [domClauseRect_eq] at hp1; simp only [hcs, ↓reduceIte] at hp1
      have hpy : ((18 + 6 * (c.height : ℤ) : ℤ) : ℝ) ≤ p.2 := hp1.2.1
      have hu_top : u ≤ 3 * m := by
        by_contra h1
        have h18z : (domCycleSpec allFaces m i (domTopY φ i) (domBotY φ i) u).2.2.2.1 ≤ 18 := by
          simp only [domCycleSpec_eq]; simp only [h1,
            ↓reduceIte]; split_ifs <;> dsimp only <;> omega
        have h18r : ((domCycleSpec allFaces m i (domTopY φ i) (domBotY φ i) u).2.2.2.1 : ℝ) ≤
            ((18 : ℤ) : ℝ) := by exact_mod_cast h18z
        have h24 : ((18 : ℤ) : ℝ) < ((18 + 6 * (c.height : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast (by omega : (18 : ℤ) < 18 + 6 * (c.height : ℤ))
        linarith [hsub.2.2]
      simp only [domCycleSpec_eq] at hsub; simp only [hu_top, ↓reduceIte] at hsub
      have hge : c.height ≤ domLegHeight φ true i u := by
        have ht : ((18 + 6 * (c.height : ℤ) : ℤ) : ℝ) ≤ (domTopY φ i u : ℝ) := le_trans hpy hsub.2.2
        have htz : 18 + 6 * (c.height : ℤ) ≤ domTopY φ i u := by exact_mod_cast ht
        simp only [domTopY_eq] at htz; omega
      have hlo : (x1 : ℝ) ≤ ((domXL m i + 6 * (u : ℤ) + 6 : ℤ) : ℝ) := by
        have hx1e : (x1 : ℝ) = ((domXL m c.v1 +
            6 * (domFaceIdx true (portRank φ c.v1 c) c.p1 : ℤ) : ℤ) : ℝ) := by
          dsimp only [x1]; rw [hcs]
        rw [hx1e]; exact le_trans hp1.1.1 hsub.1.2
      have hhi : ((domXL m i + 6 * (u : ℤ) : ℤ) : ℝ) ≤ (x3 : ℝ) := by
        have hx3e : (x3 : ℝ) = ((domXL m c.v3 +
            6 * (domFaceIdx true (portRank φ c.v3 c) c.p3 : ℤ) + 6 : ℤ) : ℝ) := by
          dsimp only [x3]; rw [hcs]
        rw [hx3e]; exact le_trans hsub.1.1 hp1.1.2
      rw [← hcs] at hge
      rcases hleg_eq_c u (by omega) hge hlo hhi with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩
      · left; refine ⟨rfl, ?_⟩
        unfold domAttachCycleIdx; simp only [↓reduceIte]; rwa [hcs] at hj
      · right; left; refine ⟨rfl, ?_⟩
        unfold domAttachCycleIdx; simp only [↓reduceIte]; rwa [hcs] at hj
      · right; right; refine ⟨rfl, ?_⟩
        unfold domAttachCycleIdx; simp only [↓reduceIte]; rwa [hcs] at hj

end Papers.arxiv_1809_07214
