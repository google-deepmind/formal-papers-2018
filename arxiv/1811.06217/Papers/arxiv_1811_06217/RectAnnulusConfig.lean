module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Won Bae, Arpita Baral, Priya Ranjan
   Sinha Mahapatra, "Maximum-Width Empty Square and Rectangular Annulus", arXiv:1811.06217,
   https://arxiv.org/abs/1811.06217. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06217.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Canonical Configurations and Symmetries for Empty Rectangular Annuli

This module formalizes Section 4.1 and the monotonicity observation of Section 4.2 of
Sang Won Bae, Arpita Baral, and Priya Ranjan Sinha Mahapatra, *"Maximum-Width Empty Square and
Rectangular Annulus"* (`arXiv:1811.06217`).

## Main definitions

- `Papers.arxiv_1811_06217.negY`: Reflection `(x, y) ↦ (x, -y)` and its action on finite and
  extended rectangles and rectangular annuli.
- `Papers.arxiv_1811_06217.ExtRectAnnulus.swap`: Coordinate swap `(x, y) ↦ (y, x)` on extended
  rectangular annuli (together with `RectAnnulus.swap`).
- `Papers.arxiv_1811_06217.OuterTopBottom`: Predicate that the outer rectangle has `pi` on its
  top side and `pj` on its bottom side (or its bottom side at `-∞` when `jOpt = none`).
- `Papers.arxiv_1811_06217.RectDecisionPred`: The decision problem `D_{ij}(w)`
  (`main.tex:742–752`).

## Main results

- `Papers.arxiv_1811_06217.obs_rect_conf1_ge`,
  `Papers.arxiv_1811_06217.obs_rect_conf1_of_exists`: Observation 2 (`obs:rect_conf1`,
  `main.tex:582–615`).
- `Papers.arxiv_1811_06217.obs_rect_conf_uniform_ge`,
  `Papers.arxiv_1811_06217.obs_rect_conf_uniform_of_exists`: Observation 3
  (`obs:rect_conf_uniform`, `main.tex:631–649`).
- `Papers.arxiv_1811_06217.obs_rect_conf_anchored_ge`,
  `Papers.arxiv_1811_06217.obs_rect_conf_anchored_of_exists`: Observation 4
  (`obs:rect_conf_anchored`, `main.tex:665–688`).
- `Papers.arxiv_1811_06217.obs_dera`: Observation 5 (`obs:dera`, `main.tex:755–758`).
- `Papers.arxiv_1811_06217.rectDecisionPred_iff_exists_uniform`: Equivalence between
  `RectDecisionPred` and existence of a uniform valid empty extended rectangular annulus of exact
  width `w`.
- `Papers.arxiv_1811_06217.topAnchored_width_reduction`: Discretization of top-anchored widths
  to `y(p_i) - y(p_k)` and reduction to `RectDecisionPred`.
-/

namespace Papers.arxiv_1811_06217

public section

/-! ### Reflection across the `x`-axis (`negY`) and coordinate swap (`swap`) -/

/-- Reflection across the horizontal axis `(x, y) ↦ (x, -y)`. -/
@[expose] def negY (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

/-- `negY` is an involution. -/
@[simp]
theorem negY_negY (p : ℝ × ℝ) : negY (negY p) = p := by
  simp [negY]

/-- `negY` is injective. -/
theorem negY_injective : Function.Injective negY :=
  Function.LeftInverse.injective negY_negY

/-- Map `WithTop ℝ` to `WithBot ℝ` by negation (`⊤ ↦ ⊥`, `a ↦ -a`). -/
@[expose] def negTopBot : WithTop ℝ → WithBot ℝ
  | ⊤ => ⊥
  | (a : ℝ) => ((-a : ℝ) : WithBot ℝ)

/-- Map `WithBot ℝ` to `WithTop ℝ` by negation (`⊥ ↦ ⊤`, `a ↦ -a`). -/
@[expose] def negBotTop : WithBot ℝ → WithTop ℝ
  | ⊥ => ⊤
  | (a : ℝ) => ((-a : ℝ) : WithTop ℝ)

@[simp]
theorem negBotTop_negTopBot (x : WithTop ℝ) : negBotTop (negTopBot x) = x := by
  cases x with
  | top => rfl
  | coe a => exact congrArg WithTop.some (neg_neg a)

@[simp]
theorem negTopBot_negBotTop (x : WithBot ℝ) : negTopBot (negBotTop x) = x := by
  cases x with
  | bot => rfl
  | coe a => exact congrArg WithBot.some (neg_neg a)

theorem negTopBot_le_iff {x : WithTop ℝ} {y : ℝ} :
    negTopBot x ≤ (y : WithBot ℝ) ↔ ((-y : ℝ) : WithTop ℝ) ≤ x := by
  cases x with
  | top => simp [negTopBot]
  | coe a =>
    simp only [negTopBot, WithBot.coe_le_coe, WithTop.coe_le_coe]
    constructor <;> intro h <;> linarith

theorem negTopBot_lt_iff {x : WithTop ℝ} {y : ℝ} :
    negTopBot x < (y : WithBot ℝ) ↔ ((-y : ℝ) : WithTop ℝ) < x := by
  cases x with
  | top =>
    exact iff_of_true (WithBot.bot_lt_coe y) (WithTop.coe_lt_top (-y))
  | coe a =>
    simp only [negTopBot, WithBot.coe_lt_coe, WithTop.coe_lt_coe]
    constructor <;> intro h <;> linarith

theorem le_negBotTop_iff {x : WithBot ℝ} {y : ℝ} :
    (y : WithTop ℝ) ≤ negBotTop x ↔ x ≤ ((-y : ℝ) : WithBot ℝ) := by
  cases x with
  | bot => simp [negBotTop]
  | coe a =>
    simp only [negBotTop, WithBot.coe_le_coe, WithTop.coe_le_coe]
    constructor <;> intro h <;> linarith

theorem lt_negBotTop_iff {x : WithBot ℝ} {y : ℝ} :
    (y : WithTop ℝ) < negBotTop x ↔ x < ((-y : ℝ) : WithBot ℝ) := by
  cases x with
  | bot =>
    exact iff_of_true (WithTop.coe_lt_top y) (WithBot.bot_lt_coe (-y))
  | coe a =>
    simp only [negBotTop, WithBot.coe_lt_coe, WithTop.coe_lt_coe]
    constructor <;> intro h <;> linarith

theorem negTopBot_le_negTopBot {a b : WithTop ℝ} (h : b ≤ a) :
    negTopBot a ≤ negTopBot b := by
  cases a with
  | top => simp [negTopBot]
  | coe x =>
    cases b with
    | top => exact absurd h (not_le_of_gt (WithTop.coe_lt_top x))
    | coe y =>
      simp only [WithTop.coe_le_coe] at h
      simp only [negTopBot, WithBot.coe_le_coe]
      linarith

theorem negBotTop_le_negBotTop {a b : WithBot ℝ} (h : b ≤ a) :
    negBotTop a ≤ negBotTop b := by
  cases b with
  | bot => simp [negBotTop]
  | coe y =>
    cases a with
    | bot => exact absurd h (not_le_of_gt (WithBot.bot_lt_coe y))
    | coe x =>
      simp only [WithBot.coe_le_coe] at h
      simp only [negBotTop, WithTop.coe_le_coe]
      linarith

theorem lowerSideWidth_negTopBot (o i : WithTop ℝ) :
    lowerSideWidth (negTopBot o) (negTopBot i) = upperSideWidth o i := by
  cases o with
  | top => rfl
  | coe a =>
    cases i with
    | top => rfl
    | coe b =>
      change ((-b - -a : ℝ) : WithTop ℝ) = ((a - b : ℝ) : WithTop ℝ)
      exact congrArg WithTop.some (by ring)

theorem upperSideWidth_negBotTop (o i : WithBot ℝ) :
    upperSideWidth (negBotTop o) (negBotTop i) = lowerSideWidth o i := by
  cases o with
  | bot => rfl
  | coe a =>
    cases i with
    | bot => rfl
    | coe b =>
      change ((-a - -b : ℝ) : WithTop ℝ) = ((b - a : ℝ) : WithTop ℝ)
      exact congrArg WithTop.some (by ring)

/-- Reflect a finite `Rect` across the `x`-axis. -/
@[expose] def Rect.negY (R : Rect) : Rect where
  left := R.left
  right := R.right
  bottom := -R.top
  top := -R.bottom
  left_le_right := R.left_le_right
  bottom_le_top := by linarith [R.bottom_le_top]

/-- Reflect a finite `RectAnnulus` across the `x`-axis. -/
@[expose] def RectAnnulus.negY (A : RectAnnulus) : RectAnnulus where
  outer := A.outer.negY
  inner := A.inner.negY
  left_le := A.left_le
  right_le := A.right_le
  bottom_le := by dsimp [Rect.negY]; linarith [A.top_le]
  top_le := by dsimp [Rect.negY]; linarith [A.bottom_le]

/-- `RectAnnulus.negY` preserves width. -/
@[simp]
theorem RectAnnulus.width_negY (A : RectAnnulus) : A.negY.width = A.width := by
  simp only [width, topWidth, bottomWidth, leftWidth, rightWidth, negY, Rect.negY]
  have h1 : -A.outer.bottom - -A.inner.bottom = A.inner.bottom - A.outer.bottom := by ring
  have h2 : -A.inner.top - -A.outer.top = A.outer.top - A.inner.top := by ring
  rw [h1, h2, min_comm (A.inner.bottom - A.outer.bottom)]

/-- `RectAnnulus.negY` preserves `IsValidEmpty` on reflected point sets. -/
theorem RectAnnulus.isValidEmpty_negY_iff (A : RectAnnulus) (P : Finset (ℝ × ℝ)) :
    A.negY.IsValidEmpty (P.image Papers.arxiv_1811_06217.negY) ↔ A.IsValidEmpty P := by
  have hIn : ∀ p : ℝ × ℝ,
      Papers.arxiv_1811_06217.negY p ∈ A.negY.inner.closedSet ↔ p ∈ A.inner.closedSet := by
    intro p
    simp only [Rect.mem_closedSet_iff, Rect.negY, RectAnnulus.negY, Papers.arxiv_1811_06217.negY]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by linarith, by linarith⟩
  have hOut : ∀ p : ℝ × ℝ,
      Papers.arxiv_1811_06217.negY p ∈ A.negY.outer.openSet ↔ p ∈ A.outer.openSet := by
    intro p
    simp only [Rect.mem_openSet_iff, Rect.negY, RectAnnulus.negY, Papers.arxiv_1811_06217.negY]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by linarith, by linarith⟩
  constructor
  · rintro ⟨hE, ⟨q, hq, hqIn⟩, ⟨r, hr, hrOut⟩⟩
    rw [Finset.mem_image] at hq hr
    obtain ⟨p1, hp1, rfl⟩ := hq
    obtain ⟨p2, hp2, rfl⟩ := hr
    refine ⟨fun p hp hO => (hIn p).mp (hE _ (Finset.mem_image_of_mem _ hp) ((hOut p).mpr hO)),
      ⟨p1, hp1, (hIn p1).mp hqIn⟩, ⟨p2, hp2, fun h => hrOut ((hIn p2).mpr h)⟩⟩
  · rintro ⟨hE, ⟨p1, hp1, h1⟩, ⟨p2, hp2, h2⟩⟩
    refine ⟨fun q hq hO => ?_, ⟨_, Finset.mem_image_of_mem _ hp1, (hIn p1).mpr h1⟩,
      ⟨_, Finset.mem_image_of_mem _ hp2, fun h => h2 ((hIn p2).mp h)⟩⟩
    rw [Finset.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact (hIn p).mpr (hE p hp ((hOut p).mp hO))

/-- Swap coordinates `(x, y) ↦ (y, x)` on a finite `Rect`. -/
@[expose] def Rect.swap (R : Rect) : Rect where
  left := R.bottom
  right := R.top
  bottom := R.left
  top := R.right
  left_le_right := R.bottom_le_top
  bottom_le_top := R.left_le_right

/-- Swap coordinates `(x, y) ↦ (y, x)` on a finite `RectAnnulus`. -/
@[expose] def RectAnnulus.swap (A : RectAnnulus) : RectAnnulus where
  outer := A.outer.swap
  inner := A.inner.swap
  left_le := A.bottom_le
  right_le := A.top_le
  bottom_le := A.left_le
  top_le := A.right_le

/-- `RectAnnulus.swap` preserves width. -/
@[simp]
theorem RectAnnulus.width_swap (A : RectAnnulus) : A.swap.width = A.width := by
  simp only [width, topWidth, bottomWidth, leftWidth, rightWidth, swap, Rect.swap]
  have h1 : min (A.outer.right - A.inner.right) (A.inner.left - A.outer.left) =
      min (A.inner.left - A.outer.left) (A.outer.right - A.inner.right) := min_comm _ _
  have h2 : min (A.inner.bottom - A.outer.bottom) (A.outer.top - A.inner.top) =
      min (A.outer.top - A.inner.top) (A.inner.bottom - A.outer.bottom) := min_comm _ _
  rw [h1, h2, min_comm]

/-- `RectAnnulus.swap` preserves `IsValidEmpty` on swapped point sets. -/
theorem RectAnnulus.isValidEmpty_swap_iff (A : RectAnnulus) (P : Finset (ℝ × ℝ)) :
    A.swap.IsValidEmpty (P.image Prod.swap) ↔ A.IsValidEmpty P := by
  have hIn : ∀ p : ℝ × ℝ, p.swap ∈ A.swap.inner.closedSet ↔ p ∈ A.inner.closedSet := by
    intro p; simp only [Rect.mem_closedSet_iff, Rect.swap, RectAnnulus.swap, Prod.swap]
    tauto
  have hOut : ∀ p : ℝ × ℝ, p.swap ∈ A.swap.outer.openSet ↔ p ∈ A.outer.openSet := by
    intro p; simp only [Rect.mem_openSet_iff, Rect.swap, RectAnnulus.swap, Prod.swap]
    tauto
  constructor
  · rintro ⟨hE, ⟨q, hq, hqIn⟩, ⟨r, hr, hrOut⟩⟩
    rw [Finset.mem_image] at hq hr
    obtain ⟨p1, hp1, rfl⟩ := hq
    obtain ⟨p2, hp2, rfl⟩ := hr
    refine ⟨fun p hp hO => (hIn p).mp (hE _ (Finset.mem_image_of_mem _ hp) ((hOut p).mpr hO)),
      ⟨p1, hp1, (hIn p1).mp hqIn⟩, ⟨p2, hp2, fun h => hrOut ((hIn p2).mpr h)⟩⟩
  · rintro ⟨hE, ⟨p1, hp1, h1⟩, ⟨p2, hp2, h2⟩⟩
    refine ⟨fun q hq hO => ?_, ⟨_, Finset.mem_image_of_mem _ hp1, (hIn p1).mpr h1⟩,
      ⟨_, Finset.mem_image_of_mem _ hp2, fun h => h2 ((hIn p2).mp h)⟩⟩
    rw [Finset.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact (hIn p).mpr (hE p hp ((hOut p).mp hO))

/-- Reflect an extended rectangle `ExtRect` across the `x`-axis. -/
@[expose] def ExtRect.negY (R : ExtRect) : ExtRect where
  left := R.left
  right := R.right
  bottom := negTopBot R.top
  top := negBotTop R.bottom
  left_le_right := R.left_le_right
  bottom_le_top b t hb ht := by
    cases hT : R.top with
    | top => simp [negTopBot, hT] at hb
    | coe a =>
      cases hB : R.bottom with
      | bot => simp [negBotTop, hB] at ht
      | coe c =>
        simp only [negTopBot, hT, WithBot.coe_inj] at hb
        simp only [negBotTop, hB, WithTop.coe_inj] at ht
        have := R.bottom_le_top c a hB hT
        linarith

/-- `ExtRect.negY` is an involution. -/
@[simp]
theorem ExtRect.negY_negY (R : ExtRect) : R.negY.negY = R := by
  ext <;> simp [ExtRect.negY]

theorem ExtRect.mem_closedSet_negY (R : ExtRect) (p : ℝ × ℝ) :
    Papers.arxiv_1811_06217.negY p ∈ R.negY.closedSet ↔ p ∈ R.closedSet := by
  simp only [closedSet, ExtRect.negY, Papers.arxiv_1811_06217.negY, Set.mem_ofPred_eq,
    negTopBot_le_iff, le_negBotTop_iff, neg_neg]
  tauto

theorem ExtRect.mem_openSet_negY (R : ExtRect) (p : ℝ × ℝ) :
    Papers.arxiv_1811_06217.negY p ∈ R.negY.openSet ↔ p ∈ R.openSet := by
  simp only [openSet, ExtRect.negY, Papers.arxiv_1811_06217.negY, Set.mem_ofPred_eq,
    negTopBot_lt_iff, lt_negBotTop_iff, neg_neg]
  tauto

theorem ExtRect.mem_topSide_negY (R : ExtRect) (p : ℝ × ℝ) :
    Papers.arxiv_1811_06217.negY p ∈ R.negY.topSide ↔ p ∈ R.bottomSide := by
  simp only [topSide, bottomSide, ExtRect.negY, Papers.arxiv_1811_06217.negY, Set.mem_ofPred_eq]
  cases hB : R.bottom with
  | bot =>
    change (⊤ = ((-p.2 : ℝ) : WithTop ℝ) ∧ _) ↔ (⊥ = (p.2 : WithBot ℝ) ∧ _)
    constructor
    · rintro ⟨h, _⟩; exact absurd h (WithTop.top_ne_coe)
    · rintro ⟨h, _⟩; exact absurd h (WithBot.bot_ne_coe)
  | coe a =>
    change (((-a : ℝ) : WithTop ℝ) = ((-p.2 : ℝ) : WithTop ℝ) ∧ _) ↔
      ((a : WithBot ℝ) = (p.2 : WithBot ℝ) ∧ _)
    simp only [WithTop.coe_inj, WithBot.coe_inj]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, h2, h3⟩

theorem ExtRect.mem_bottomSide_negY (R : ExtRect) (p : ℝ × ℝ) :
    Papers.arxiv_1811_06217.negY p ∈ R.negY.bottomSide ↔ p ∈ R.topSide := by
  simpa [ExtRect.negY_negY, negY_negY] using
    (R.negY.mem_topSide_negY (Papers.arxiv_1811_06217.negY p)).symm

theorem ExtRect.mem_leftSide_negY (R : ExtRect) (p : ℝ × ℝ) :
    Papers.arxiv_1811_06217.negY p ∈ R.negY.leftSide ↔ p ∈ R.leftSide := by
  simp only [leftSide, ExtRect.negY, Papers.arxiv_1811_06217.negY, Set.mem_ofPred_eq,
    negTopBot_le_iff, le_negBotTop_iff, neg_neg]
  tauto

theorem ExtRect.mem_rightSide_negY (R : ExtRect) (p : ℝ × ℝ) :
    Papers.arxiv_1811_06217.negY p ∈ R.negY.rightSide ↔ p ∈ R.rightSide := by
  simp only [rightSide, ExtRect.negY, Papers.arxiv_1811_06217.negY, Set.mem_ofPred_eq,
    negTopBot_le_iff, le_negBotTop_iff, neg_neg]
  tauto

/-- Reflect an extended rectangular annulus `ExtRectAnnulus` across the `x`-axis. -/
@[expose] def ExtRectAnnulus.negY (A : ExtRectAnnulus) : ExtRectAnnulus where
  outer := A.outer.negY
  inner := A.inner.negY
  left_le := A.left_le
  right_le := A.right_le
  bottom_le := negTopBot_le_negTopBot A.top_le
  top_le := negBotTop_le_negBotTop A.bottom_le

/-- `ExtRectAnnulus.negY` is an involution. -/
@[simp]
theorem ExtRectAnnulus.negY_negY (A : ExtRectAnnulus) : A.negY.negY = A := by
  ext <;> simp [ExtRectAnnulus.negY, ExtRect.negY]

/-- `ExtRectAnnulus.negY` preserves `extWidth`. -/
@[simp]
theorem ExtRectAnnulus.extWidth_negY (A : ExtRectAnnulus) : A.negY.extWidth = A.extWidth := by
  simp only [extWidth, topWidth, bottomWidth, leftWidth, rightWidth, ExtRectAnnulus.negY,
    ExtRect.negY, upperSideWidth_negBotTop, lowerSideWidth_negTopBot]
  rw [min_comm (lowerSideWidth A.outer.bottom A.inner.bottom)]

/-- `ExtRectAnnulus.negY` preserves `width`. -/
@[simp]
theorem ExtRectAnnulus.width_negY (A : ExtRectAnnulus) : A.negY.width = A.width := by
  simp [width]

/-- `ExtRectAnnulus.negY` preserves `IsValidEmpty` on reflected point sets. -/
theorem ExtRectAnnulus.isValidEmpty_negY_iff (A : ExtRectAnnulus) (P : Finset (ℝ × ℝ)) :
    A.negY.IsValidEmpty (P.image Papers.arxiv_1811_06217.negY) ↔ A.IsValidEmpty P := by
  constructor
  · rintro ⟨hE, ⟨q, hq, hqIn⟩, ⟨r, hr, hrOut⟩⟩
    rw [Finset.mem_image] at hq hr
    obtain ⟨p1, hp1, rfl⟩ := hq
    obtain ⟨p2, hp2, rfl⟩ := hr
    refine ⟨fun p hp hO => (A.inner.mem_closedSet_negY p).mp
      (hE _ (Finset.mem_image_of_mem _ hp) ((A.outer.mem_openSet_negY p).mpr hO)),
      ⟨p1, hp1, (A.inner.mem_closedSet_negY p1).mp hqIn⟩,
      ⟨p2, hp2, fun h => hrOut ((A.inner.mem_closedSet_negY p2).mpr h)⟩⟩
  · rintro ⟨hE, ⟨p1, hp1, h1⟩, ⟨p2, hp2, h2⟩⟩
    refine ⟨fun q hq hO => ?_,
      ⟨_, Finset.mem_image_of_mem _ hp1, (A.inner.mem_closedSet_negY p1).mpr h1⟩,
      ⟨_, Finset.mem_image_of_mem _ hp2, fun h => h2 ((A.inner.mem_closedSet_negY p2).mp h)⟩⟩
    rw [Finset.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact (A.inner.mem_closedSet_negY p).mpr (hE p hp ((A.outer.mem_openSet_negY p).mp hO))

/-- `ExtRectAnnulus.negY` preserves `IsUniform`. -/
theorem ExtRectAnnulus.isUniform_negY_iff (A : ExtRectAnnulus) :
    A.negY.IsUniform ↔ A.IsUniform := by
  rw [IsUniform, width_negY]
  simp only [IsUniform, ExtRectAnnulus.negY, ExtRect.negY]
  have h1 : negTopBot A.inner.top = (negTopBot A.outer.top).map (· + A.width) ↔
      A.inner.top = A.outer.top.map (· - A.width) := by
    cases A.outer.top with
    | top =>
      cases A.inner.top with
      | top => rfl
      | coe b =>
        exact ⟨fun h => absurd h WithBot.coe_ne_bot, fun h => absurd h WithTop.coe_ne_top⟩
    | coe a =>
      cases A.inner.top with
      | top =>
        change (⊥ = ((-a + A.width : ℝ) : WithBot ℝ)) ↔ (⊤ = ((a - A.width : ℝ) : WithTop ℝ))
        exact ⟨fun h => absurd h WithBot.bot_ne_coe, fun h => absurd h WithTop.top_ne_coe⟩
      | coe b =>
        change (((-b : ℝ) : WithBot ℝ) = ((-a + A.width : ℝ) : WithBot ℝ)) ↔
          ((b : WithTop ℝ) = ((a - A.width : ℝ) : WithTop ℝ))
        simp only [WithBot.coe_inj, WithTop.coe_inj]
        constructor <;> intro h <;> linarith
  have h2 : negBotTop A.inner.bottom = (negBotTop A.outer.bottom).map (· - A.width) ↔
      A.inner.bottom = A.outer.bottom.map (· + A.width) := by
    cases A.outer.bottom with
    | bot =>
      cases A.inner.bottom with
      | bot => rfl
      | coe b =>
        exact ⟨fun h => absurd h WithTop.coe_ne_top, fun h => absurd h WithBot.coe_ne_bot⟩
    | coe a =>
      cases A.inner.bottom with
      | bot =>
        change (⊤ = ((-a - A.width : ℝ) : WithTop ℝ)) ↔ (⊥ = ((a + A.width : ℝ) : WithBot ℝ))
        exact ⟨fun h => absurd h WithTop.top_ne_coe, fun h => absurd h WithBot.bot_ne_coe⟩
      | coe b =>
        change (((-b : ℝ) : WithTop ℝ) = ((-a - A.width : ℝ) : WithTop ℝ)) ↔
          ((b : WithBot ℝ) = ((a + A.width : ℝ) : WithBot ℝ))
        simp only [WithTop.coe_inj, WithBot.coe_inj]
        constructor <;> intro h <;> linarith
  tauto

/-- `ExtRect.negY` preserves `SidesHitOrInf` on reflected point sets. -/
theorem ExtRect.sidesHitOrInf_negY_iff (R : ExtRect) (P : Finset (ℝ × ℝ)) :
    R.negY.SidesHitOrInf (P.image Papers.arxiv_1811_06217.negY) ↔ R.SidesHitOrInf P := by
  have hT : (R.negY.top = ⊤ ∨ ∃ q ∈ P.image Papers.arxiv_1811_06217.negY, q ∈ R.negY.topSide) ↔
      (R.bottom = ⊥ ∨ ∃ p ∈ P, p ∈ R.bottomSide) := by
    have h1 : R.negY.top = ⊤ ↔ R.bottom = ⊥ := by
      cases hB : R.bottom with
      | bot =>
        exact iff_of_true (by change negBotTop R.bottom = ⊤; rw [hB]; rfl) rfl
      | coe a =>
        exact iff_of_false
          (by change negBotTop R.bottom ≠ ⊤; rw [hB]; exact WithTop.coe_ne_top)
          WithBot.coe_ne_bot
    have h2 : (∃ q ∈ P.image Papers.arxiv_1811_06217.negY, q ∈ R.negY.topSide) ↔
        (∃ p ∈ P, p ∈ R.bottomSide) := by
      constructor
      · rintro ⟨q, hq, hS⟩; rw [Finset.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
        exact ⟨p, hp, (R.mem_topSide_negY p).mp hS⟩
      · rintro ⟨p, hp, hS⟩
        exact ⟨_, Finset.mem_image_of_mem _ hp, (R.mem_topSide_negY p).mpr hS⟩
    exact or_congr h1 h2
  have hB : (R.negY.bottom = ⊥ ∨
      ∃ q ∈ P.image Papers.arxiv_1811_06217.negY, q ∈ R.negY.bottomSide) ↔
      (R.top = ⊤ ∨ ∃ p ∈ P, p ∈ R.topSide) := by
    have h1 : R.negY.bottom = ⊥ ↔ R.top = ⊤ := by
      cases hTop : R.top with
      | top =>
        exact iff_of_true (by change negTopBot R.top = ⊥; rw [hTop]; rfl) rfl
      | coe a =>
        exact iff_of_false
          (by change negTopBot R.top ≠ ⊥; rw [hTop]; exact WithBot.coe_ne_bot)
          WithTop.coe_ne_top
    have h2 : (∃ q ∈ P.image Papers.arxiv_1811_06217.negY, q ∈ R.negY.bottomSide) ↔
        (∃ p ∈ P, p ∈ R.topSide) := by
      constructor
      · rintro ⟨q, hq, hS⟩; rw [Finset.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
        exact ⟨p, hp, (R.mem_bottomSide_negY p).mp hS⟩
      · rintro ⟨p, hp, hS⟩
        exact ⟨_, Finset.mem_image_of_mem _ hp, (R.mem_bottomSide_negY p).mpr hS⟩
    exact or_congr h1 h2
  have hL : (R.negY.left = ⊥ ∨
      ∃ q ∈ P.image Papers.arxiv_1811_06217.negY, q ∈ R.negY.leftSide) ↔
      (R.left = ⊥ ∨ ∃ p ∈ P, p ∈ R.leftSide) := by
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨q, hq, hS⟩; rw [Finset.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
      exact ⟨p, hp, (R.mem_leftSide_negY p).mp hS⟩
    · rintro ⟨p, hp, hS⟩
      exact ⟨_, Finset.mem_image_of_mem _ hp, (R.mem_leftSide_negY p).mpr hS⟩
  have hR : (R.negY.right = ⊤ ∨
      ∃ q ∈ P.image Papers.arxiv_1811_06217.negY, q ∈ R.negY.rightSide) ↔
      (R.right = ⊤ ∨ ∃ p ∈ P, p ∈ R.rightSide) := by
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨q, hq, hS⟩; rw [Finset.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
      exact ⟨p, hp, (R.mem_rightSide_negY p).mp hS⟩
    · rintro ⟨p, hp, hS⟩
      exact ⟨_, Finset.mem_image_of_mem _ hp, (R.mem_rightSide_negY p).mpr hS⟩
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨hB.mp b, hT.mp a, hL.mp c, hR.mp d⟩,
    fun ⟨a, b, c, d⟩ => ⟨hT.mpr b, hB.mpr a, hL.mpr c, hR.mpr d⟩⟩

/-- `ExtRectAnnulus.negY` converts bottom-anchored to top-anchored. -/
theorem ExtRectAnnulus.isTopAnchored_negY_iff (A : ExtRectAnnulus) (P : Finset (ℝ × ℝ)) :
    A.negY.IsTopAnchored (P.image Papers.arxiv_1811_06217.negY) ↔ A.IsBottomAnchored P := by
  simp only [IsTopAnchored, IsBottomAnchored, ExtRectAnnulus.negY]
  constructor
  · rintro ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩
    rw [Finset.mem_image] at hq1 hq2
    obtain ⟨p1, hp1, rfl⟩ := hq1; obtain ⟨p2, hp2, rfl⟩ := hq2
    exact ⟨⟨p1, hp1, (A.outer.mem_topSide_negY p1).mp h1⟩,
      ⟨p2, hp2, (A.inner.mem_topSide_negY p2).mp h2⟩⟩
  · rintro ⟨⟨p1, hp1, h1⟩, ⟨p2, hp2, h2⟩⟩
    exact ⟨⟨_, Finset.mem_image_of_mem _ hp1, (A.outer.mem_topSide_negY p1).mpr h1⟩,
      ⟨_, Finset.mem_image_of_mem _ hp2, (A.inner.mem_topSide_negY p2).mpr h2⟩⟩

/-- Swap coordinates `(x, y) ↦ (y, x)` on an `ExtRect`. -/
@[expose] def ExtRect.swap (R : ExtRect) : ExtRect where
  left := R.bottom
  right := R.top
  bottom := R.left
  top := R.right
  left_le_right := R.bottom_le_top
  bottom_le_top := R.left_le_right

/-- `ExtRect.swap` is an involution. -/
@[simp]
theorem ExtRect.swap_swap (R : ExtRect) : R.swap.swap = R := by
  ext <;> rfl

theorem ExtRect.mem_closedSet_swap (R : ExtRect) (p : ℝ × ℝ) :
    p.swap ∈ R.swap.closedSet ↔ p ∈ R.closedSet := by
  simp only [closedSet, ExtRect.swap, Prod.swap, Set.mem_ofPred_eq]; tauto

theorem ExtRect.mem_openSet_swap (R : ExtRect) (p : ℝ × ℝ) :
    p.swap ∈ R.swap.openSet ↔ p ∈ R.openSet := by
  simp only [openSet, ExtRect.swap, Prod.swap, Set.mem_ofPred_eq]; tauto

theorem ExtRect.mem_topSide_swap (R : ExtRect) (p : ℝ × ℝ) :
    p.swap ∈ R.swap.topSide ↔ p ∈ R.rightSide := by
  simp only [topSide, rightSide, ExtRect.swap, Prod.swap, Set.mem_ofPred_eq]

theorem ExtRect.mem_bottomSide_swap (R : ExtRect) (p : ℝ × ℝ) :
    p.swap ∈ R.swap.bottomSide ↔ p ∈ R.leftSide := by
  simp only [bottomSide, leftSide, ExtRect.swap, Prod.swap, Set.mem_ofPred_eq]

theorem ExtRect.mem_leftSide_swap (R : ExtRect) (p : ℝ × ℝ) :
    p.swap ∈ R.swap.leftSide ↔ p ∈ R.bottomSide := by
  simp only [leftSide, bottomSide, ExtRect.swap, Prod.swap, Set.mem_ofPred_eq]

theorem ExtRect.mem_rightSide_swap (R : ExtRect) (p : ℝ × ℝ) :
    p.swap ∈ R.swap.rightSide ↔ p ∈ R.topSide := by
  simp only [rightSide, topSide, ExtRect.swap, Prod.swap, Set.mem_ofPred_eq]

/-- Swap coordinates `(x, y) ↦ (y, x)` on an `ExtRectAnnulus`. -/
@[expose] def ExtRectAnnulus.swap (A : ExtRectAnnulus) : ExtRectAnnulus where
  outer := A.outer.swap
  inner := A.inner.swap
  left_le := A.bottom_le
  right_le := A.top_le
  bottom_le := A.left_le
  top_le := A.right_le

/-- `ExtRectAnnulus.swap` is an involution. -/
@[simp]
theorem ExtRectAnnulus.swap_swap (A : ExtRectAnnulus) : A.swap.swap = A := by
  ext <;> rfl

/-- `ExtRectAnnulus.swap` preserves `extWidth`. -/
@[simp]
theorem ExtRectAnnulus.extWidth_swap (A : ExtRectAnnulus) : A.swap.extWidth = A.extWidth := by
  simp only [extWidth, topWidth, bottomWidth, leftWidth, rightWidth, ExtRectAnnulus.swap,
    ExtRect.swap]
  have h1 : min (upperSideWidth A.outer.right A.inner.right)
      (lowerSideWidth A.outer.left A.inner.left) =
      min (lowerSideWidth A.outer.left A.inner.left)
        (upperSideWidth A.outer.right A.inner.right) := min_comm _ _
  have h2 : min (lowerSideWidth A.outer.bottom A.inner.bottom)
      (upperSideWidth A.outer.top A.inner.top) =
      min (upperSideWidth A.outer.top A.inner.top)
        (lowerSideWidth A.outer.bottom A.inner.bottom) := min_comm _ _
  rw [h1, h2, min_comm]

/-- `ExtRectAnnulus.swap` preserves `width`. -/
@[simp]
theorem ExtRectAnnulus.width_swap (A : ExtRectAnnulus) : A.swap.width = A.width := by
  simp [width]

/-- `ExtRectAnnulus.swap` preserves `IsValidEmpty` on swapped point sets. -/
theorem ExtRectAnnulus.isValidEmpty_swap_iff (A : ExtRectAnnulus) (P : Finset (ℝ × ℝ)) :
    A.swap.IsValidEmpty (P.image Prod.swap) ↔ A.IsValidEmpty P := by
  constructor
  · rintro ⟨hE, ⟨q, hq, hqIn⟩, ⟨r, hr, hrOut⟩⟩
    rw [Finset.mem_image] at hq hr
    obtain ⟨p1, hp1, rfl⟩ := hq
    obtain ⟨p2, hp2, rfl⟩ := hr
    refine ⟨fun p hp hO => (A.inner.mem_closedSet_swap p).mp
      (hE _ (Finset.mem_image_of_mem _ hp) ((A.outer.mem_openSet_swap p).mpr hO)),
      ⟨p1, hp1, (A.inner.mem_closedSet_swap p1).mp hqIn⟩,
      ⟨p2, hp2, fun h => hrOut ((A.inner.mem_closedSet_swap p2).mpr h)⟩⟩
  · rintro ⟨hE, ⟨p1, hp1, h1⟩, ⟨p2, hp2, h2⟩⟩
    refine ⟨fun q hq hO => ?_,
      ⟨_, Finset.mem_image_of_mem _ hp1, (A.inner.mem_closedSet_swap p1).mpr h1⟩,
      ⟨_, Finset.mem_image_of_mem _ hp2, fun h => h2 ((A.inner.mem_closedSet_swap p2).mp h)⟩⟩
    rw [Finset.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact (A.inner.mem_closedSet_swap p).mpr (hE p hp ((A.outer.mem_openSet_swap p).mp hO))

/-- `ExtRectAnnulus.swap` preserves `IsUniform`. -/
theorem ExtRectAnnulus.isUniform_swap_iff (A : ExtRectAnnulus) :
    A.swap.IsUniform ↔ A.IsUniform := by
  rw [IsUniform, width_swap]
  simp only [IsUniform, ExtRectAnnulus.swap, ExtRect.swap]
  tauto

/-- `ExtRect.swap` preserves `SidesHitOrInf` on swapped point sets. -/
theorem ExtRect.sidesHitOrInf_swap_iff (R : ExtRect) (P : Finset (ℝ × ℝ)) :
    R.swap.SidesHitOrInf (P.image Prod.swap) ↔ R.SidesHitOrInf P := by
  have lift : ∀ (S1 S2 : Set (ℝ × ℝ)), (∀ p : ℝ × ℝ, p.swap ∈ S1 ↔ p ∈ S2) →
      ((∃ q ∈ P.image Prod.swap, q ∈ S1) ↔ (∃ p ∈ P, p ∈ S2)) := fun S1 S2 hiff => by
    constructor
    · rintro ⟨q, hq, hS⟩; rw [Finset.mem_image] at hq; obtain ⟨p, hp, rfl⟩ := hq
      exact ⟨p, hp, (hiff p).mp hS⟩
    · rintro ⟨p, hp, hS⟩; exact ⟨_, Finset.mem_image_of_mem _ hp, (hiff p).mpr hS⟩
  simp only [SidesHitOrInf]
  rw [lift _ _ R.mem_topSide_swap, lift _ _ R.mem_bottomSide_swap,
    lift _ _ R.mem_leftSide_swap, lift _ _ R.mem_rightSide_swap]
  change (R.right = ⊤ ∨ _) ∧ (R.left = ⊥ ∨ _) ∧ (R.bottom = ⊥ ∨ _) ∧ (R.top = ⊤ ∨ _) ↔ _
  tauto

/-- `ExtRectAnnulus.swap` converts right-anchored to top-anchored. -/
theorem ExtRectAnnulus.isTopAnchored_swap_iff (A : ExtRectAnnulus) (P : Finset (ℝ × ℝ)) :
    A.swap.IsTopAnchored (P.image Prod.swap) ↔ A.IsRightAnchored P := by
  simp only [IsTopAnchored, IsRightAnchored, ExtRectAnnulus.swap]
  constructor
  · rintro ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩
    rw [Finset.mem_image] at hq1 hq2
    obtain ⟨p1, hp1, rfl⟩ := hq1; obtain ⟨p2, hp2, rfl⟩ := hq2
    exact ⟨⟨p1, hp1, (A.outer.mem_topSide_swap p1).mp h1⟩,
      ⟨p2, hp2, (A.inner.mem_topSide_swap p2).mp h2⟩⟩
  · rintro ⟨⟨p1, hp1, h1⟩, ⟨p2, hp2, h2⟩⟩
    exact ⟨⟨_, Finset.mem_image_of_mem _ hp1, (A.outer.mem_topSide_swap p1).mpr h1⟩,
      ⟨_, Finset.mem_image_of_mem _ hp2, (A.inner.mem_topSide_swap p2).mpr h2⟩⟩

/-- `ExtRectAnnulus.swap` converts left-anchored to bottom-anchored. -/
theorem ExtRectAnnulus.isBottomAnchored_swap_iff (A : ExtRectAnnulus) (P : Finset (ℝ × ℝ)) :
    A.swap.IsBottomAnchored (P.image Prod.swap) ↔ A.IsLeftAnchored P := by
  simp only [IsBottomAnchored, IsLeftAnchored, ExtRectAnnulus.swap]
  constructor
  · rintro ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩
    rw [Finset.mem_image] at hq1 hq2
    obtain ⟨p1, hp1, rfl⟩ := hq1; obtain ⟨p2, hp2, rfl⟩ := hq2
    exact ⟨⟨p1, hp1, (A.outer.mem_bottomSide_swap p1).mp h1⟩,
      ⟨p2, hp2, (A.inner.mem_bottomSide_swap p2).mp h2⟩⟩
  · rintro ⟨⟨p1, hp1, h1⟩, ⟨p2, hp2, h2⟩⟩
    exact ⟨⟨_, Finset.mem_image_of_mem _ hp1, (A.outer.mem_bottomSide_swap p1).mpr h1⟩,
      ⟨_, Finset.mem_image_of_mem _ hp2, (A.inner.mem_bottomSide_swap p2).mpr h2⟩⟩

/-! ### Observation 2 (`obs:rect_conf1`, `main.tex:582–615`) -/

private theorem upperSideWidth_mono_left {o1 o2 i : WithTop ℝ} (h : o1 ≤ o2) (hi : i ≤ o1) :
    upperSideWidth o1 i ≤ upperSideWidth o2 i := by
  cases o2 with
  | top => simp
  | coe a2 =>
    cases o1 with
    | top => exact absurd h (not_le_of_gt (WithTop.coe_lt_top a2))
    | coe a1 =>
      cases i with
      | top => exact absurd hi (not_le_of_gt (WithTop.coe_lt_top a1))
      | coe b =>
        simp only [WithTop.coe_le_coe] at h
        simp only [upperSideWidth_coe_coe,
          WithTop.coe_le_coe]
        linarith

private theorem upperSideWidth_anti_right {o i1 i2 : WithTop ℝ} (h : i2 ≤ i1) (hi : i1 ≤ o) :
    upperSideWidth o i1 ≤ upperSideWidth o i2 := by
  cases o with
  | top => simp
  | coe a =>
    cases i1 with
    | top => exact absurd hi (not_le_of_gt (WithTop.coe_lt_top a))
    | coe b1 =>
      cases i2 with
      | top => exact absurd h (not_le_of_gt (WithTop.coe_lt_top b1))
      | coe b2 =>
        simp only [WithTop.coe_le_coe] at h
        simp only [upperSideWidth_coe_coe,
          WithTop.coe_le_coe]
        linarith

private theorem lowerSideWidth_mono_right {o i1 i2 : WithBot ℝ} (h : i1 ≤ i2) (hi : o ≤ i1) :
    lowerSideWidth o i1 ≤ lowerSideWidth o i2 := by
  cases o with
  | bot => simp
  | coe a =>
    cases i1 with
    | bot => exact absurd hi (not_le_of_gt (WithBot.bot_lt_coe a))
    | coe b1 =>
      cases i2 with
      | bot => exact absurd h (not_le_of_gt (WithBot.bot_lt_coe b1))
      | coe b2 =>
        simp only [WithBot.coe_le_coe] at h
        simp only [lowerSideWidth_coe_coe,
          WithTop.coe_le_coe]
        linarith

private theorem slideOuterTop_exists {A : ExtRectAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) :
    ∃ B : ExtRectAnnulus,
      B.IsValidEmpty P ∧ A.width ≤ B.width ∧
      B.outer.left = A.outer.left ∧ B.outer.right = A.outer.right ∧
      B.outer.bottom = A.outer.bottom ∧ A.outer.top ≤ B.outer.top ∧
      B.inner = A.inner ∧
      (B.outer.top = ⊤ ∨ ∃ p ∈ P, p ∈ B.outer.topSide) := by
  classical
  cases hOT : A.outer.top with
  | top =>
    exact ⟨A, hA, le_rfl, rfl, rfl, rfl, by rw [hOT], rfl, Or.inl hOT⟩
  | coe t =>
    let S : Finset (ℝ × ℝ) := P.filter fun p =>
      A.outer.left < (p.1 : WithBot ℝ) ∧ (p.1 : WithTop ℝ) < A.outer.right ∧ t ≤ p.2
    have hNew : ∃ t' : WithTop ℝ,
        (t : WithTop ℝ) ≤ t' ∧
        (∀ p ∈ P, A.outer.left < (p.1 : WithBot ℝ) → (p.1 : WithTop ℝ) < A.outer.right →
          (p.2 : WithTop ℝ) < t' → p.2 < t) ∧
        (t' = ⊤ ∨ ∃ p ∈ P, t' = (p.2 : WithTop ℝ) ∧
          A.outer.left ≤ (p.1 : WithBot ℝ) ∧ (p.1 : WithTop ℝ) ≤ A.outer.right) := by
      by_cases hSne : S.Nonempty
      · set yMin : ℝ := (S.image Prod.snd).min' (hSne.image _)
        obtain ⟨p0, hp0S, hp0y⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image Prod.snd) _)
        have hp0y' : p0.2 = yMin := hp0y
        obtain ⟨hp0P, hp0L, hp0R, hp0t⟩ := Finset.mem_filter.mp hp0S
        refine ⟨(yMin : WithTop ℝ), WithTop.coe_le_coe.mpr (hp0y' ▸ hp0t), ?_,
          Or.inr ⟨p0, hp0P, by rw [hp0y'], le_of_lt hp0L, le_of_lt hp0R⟩⟩
        intro p hp hL hR hlt
        rw [WithTop.coe_lt_coe] at hlt
        by_contra hge
        push Not at hge
        have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp, hL, hR, hge⟩
        have hle : yMin ≤ p.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hpS)
        linarith
      · refine ⟨⊤, le_top, ?_, Or.inl rfl⟩
        intro p hp hL hR _
        by_contra hge
        push Not at hge
        exact hSne ⟨p, Finset.mem_filter.mpr ⟨hp, hL, hR, hge⟩⟩
    obtain ⟨t', htLe, hOpenBack, hHit⟩ := hNew
    let R' : ExtRect :=
      { left := A.outer.left
        right := A.outer.right
        bottom := A.outer.bottom
        top := t'
        left_le_right := A.outer.left_le_right
        bottom_le_top := fun b u hb hu => by
          have hbt : b ≤ t := A.outer.bottom_le_top b t hb hOT
          have htu : t ≤ u := by rw [hu] at htLe; exact WithTop.coe_le_coe.mp htLe
          linarith }
    let B : ExtRectAnnulus :=
      { outer := R'
        inner := A.inner
        left_le := A.left_le
        right_le := A.right_le
        bottom_le := A.bottom_le
        top_le := le_trans A.top_le (hOT ▸ htLe) }
    have hBVE : B.IsValidEmpty P := by
      refine ⟨fun p hp hO => ?_, hA.2⟩
      obtain ⟨hL, hR, hB, hT⟩ := hO
      have hpt : p.2 < t := hOpenBack p hp hL hR hT
      exact hA.1 p hp ⟨hL, hR, hB, by rw [hOT]; exact WithTop.coe_lt_coe.mpr hpt⟩
    have hWle : A.width ≤ B.width := by
      rw [← WithTop.coe_le_coe, A.coe_width hA, B.coe_width hBVE]
      simp only [ExtRectAnnulus.extWidth_eq_min, ExtRectAnnulus.topWidth_eq_upper,
        ExtRectAnnulus.bottomWidth_eq_lower, ExtRectAnnulus.leftWidth_eq_lower,
        ExtRectAnnulus.rightWidth_eq_upper, B, R']
      exact min_le_min
        (min_le_min (upperSideWidth_mono_left (hOT ▸ htLe) A.top_le) le_rfl) le_rfl
    refine ⟨B, hBVE, hWle, rfl, rfl, rfl, hOT ▸ htLe, rfl, ?_⟩
    rcases hHit with hTop | ⟨p, hp, hpt, hL, hR⟩
    · exact Or.inl hTop
    · exact Or.inr ⟨p, hp, hpt, hL, hR⟩

private theorem enlargeOuter_exists {A : ExtRectAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) :
    ∃ B : ExtRectAnnulus,
      B.IsValidEmpty P ∧ A.width ≤ B.width ∧ B.inner = A.inner ∧ B.outer.SidesHitOrInf P := by
  -- Step 1: slide top
  obtain ⟨A1, hA1VE, hW1, _, _, _, _, hIn1, hTop1⟩ := slideOuterTop_exists hA
  -- Step 2: slide bottom via negY
  have hA1N : A1.negY.IsValidEmpty (P.image negY) := (A1.isValidEmpty_negY_iff P).mpr hA1VE
  obtain ⟨B2, hB2VE, hW2, hL2, hR2, hBot2, hTop2, hIn2, hHit2⟩ := slideOuterTop_exists hA1N
  let A2 := B2.negY
  have hA2VE : A2.IsValidEmpty P := (A2.isValidEmpty_negY_iff P).mp (by simpa [A2] using hB2VE)
  have hW12 : A1.width ≤ A2.width := by simpa [A2] using hW2
  have hIn2' : A2.inner = A.inner := by
    calc A2.inner = B2.inner.negY := rfl
      _ = A1.negY.inner.negY := by rw [hIn2]
      _ = A1.inner := ExtRect.negY_negY _
      _ = A.inner := hIn1
  have hTop2Keep : A2.outer.top = ⊤ ∨ ∃ p ∈ P, p ∈ A2.outer.topSide := by
    have hOT : A2.outer.top = A1.outer.top := by
      change negBotTop B2.outer.bottom = A1.outer.top
      rw [hBot2]; exact negBotTop_negTopBot _
    have hOL : A2.outer.left = A1.outer.left := hL2
    have hOR : A2.outer.right = A1.outer.right := hR2
    rcases hTop1 with h | ⟨p, hp, h1, h2, h3⟩
    · exact Or.inl (hOT.trans h)
    · exact Or.inr ⟨p, hp, hOT.trans h1, hOL.symm ▸ h2, hOR.symm ▸ h3⟩
  have hBot2Hit : A2.outer.bottom = ⊥ ∨ ∃ p ∈ P, p ∈ A2.outer.bottomSide := by
    rcases hHit2 with h | ⟨q, hq, hS⟩
    · exact Or.inl (by change negTopBot B2.outer.top = ⊥; rw [h]; rfl)
    · rw [Finset.mem_image] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      have hEq : A2.outer.negY = B2.outer := ExtRect.negY_negY _
      exact Or.inr ⟨p, hp, (A2.outer.mem_topSide_negY p).mp (hEq.symm ▸ hS)⟩
  -- Step 3: slide right via swap
  have hA2S : A2.swap.IsValidEmpty (P.image Prod.swap) := (A2.isValidEmpty_swap_iff P).mpr hA2VE
  obtain ⟨B3, hB3VE, hW3, hL3, hR3, hBot3, hTop3, hIn3, hHit3⟩ := slideOuterTop_exists hA2S
  let A3 := B3.swap
  have hA3VE : A3.IsValidEmpty P := (A3.isValidEmpty_swap_iff P).mp (by simpa [A3] using hB3VE)
  have hW23 : A2.width ≤ A3.width := by simpa [A3] using hW3
  have hIn3' : A3.inner = A.inner := by
    calc A3.inner = B3.inner.swap := rfl
      _ = A2.swap.inner.swap := by rw [hIn3]
      _ = A2.inner := ExtRect.swap_swap _
      _ = A.inner := hIn2'
  have hTop3Keep : A3.outer.top = ⊤ ∨ ∃ p ∈ P, p ∈ A3.outer.topSide := by
    rcases hTop2Keep with h | ⟨p, hp, h1, h2, h3⟩
    · exact Or.inl (by change B3.outer.right = ⊤; rw [hR3]; exact h)
    · refine Or.inr ⟨p, hp, ?_, ?_, ?_⟩
      · change B3.outer.right = (p.2 : WithTop ℝ); rw [hR3]; exact h1
      · change B3.outer.bottom ≤ (p.1 : WithBot ℝ); rw [hBot3]; exact h2
      · exact le_trans h3 hTop3
  have hBot3Keep : A3.outer.bottom = ⊥ ∨ ∃ p ∈ P, p ∈ A3.outer.bottomSide := by
    rcases hBot2Hit with h | ⟨p, hp, h1, h2, h3⟩
    · exact Or.inl (by change B3.outer.left = ⊥; rw [hL3]; exact h)
    · refine Or.inr ⟨p, hp, ?_, ?_, ?_⟩
      · change B3.outer.left = (p.2 : WithBot ℝ); rw [hL3]; exact h1
      · change B3.outer.bottom ≤ (p.1 : WithBot ℝ); rw [hBot3]; exact h2
      · exact le_trans h3 hTop3
  have hRight3Hit : A3.outer.right = ⊤ ∨ ∃ p ∈ P, p ∈ A3.outer.rightSide := by
    rcases hHit3 with h | ⟨q, hq, hS⟩
    · exact Or.inl h
    · rw [Finset.mem_image] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      have hEq : A3.outer.swap = B3.outer := ExtRect.swap_swap _
      exact Or.inr ⟨p, hp, (A3.outer.mem_topSide_swap p).mp (hEq.symm ▸ hS)⟩
  -- Step 4: slide left via swap then negY
  have hA3SN : A3.swap.negY.IsValidEmpty ((P.image Prod.swap).image negY) :=
    (A3.swap.isValidEmpty_negY_iff _).mpr ((A3.isValidEmpty_swap_iff P).mpr hA3VE)
  obtain ⟨B4, hB4VE, hW4, hL4, hR4, hBot4, hTop4, hIn4, hHit4⟩ := slideOuterTop_exists hA3SN
  let A4 := B4.negY.swap
  have hA4VE : A4.IsValidEmpty P := by
    have h1 : B4.negY.IsValidEmpty (P.image Prod.swap) :=
      (B4.negY.isValidEmpty_negY_iff _).mp (by simpa using hB4VE)
    exact (A4.isValidEmpty_swap_iff P).mp (by simpa [A4] using h1)
  have hW34 : A3.width ≤ A4.width := by simpa [A4] using hW4
  have hIn4' : A4.inner = A.inner := by
    calc A4.inner = B4.inner.negY.swap := rfl
      _ = A3.swap.negY.inner.negY.swap := by rw [hIn4]
      _ = A3.inner.swap.negY.negY.swap := rfl
      _ = A3.inner.swap.swap := by rw [ExtRect.negY_negY]
      _ = A3.inner := ExtRect.swap_swap _
      _ = A.inner := hIn3'
  have hLeft4Le : A4.outer.left ≤ A3.outer.left := by
    change negTopBot B4.outer.top ≤ A3.outer.left
    have h1 : negTopBot B4.outer.top ≤ negTopBot (negBotTop A3.outer.left) :=
      negTopBot_le_negTopBot hTop4
    rwa [negTopBot_negBotTop] at h1
  have hRight4Eq : A4.outer.right = A3.outer.right := by
    change negBotTop B4.outer.bottom = A3.outer.right
    rw [hBot4]
    exact negBotTop_negTopBot A3.outer.right
  have hTop4Eq : A4.outer.top = A3.outer.top := hR4
  have hBot4Eq : A4.outer.bottom = A3.outer.bottom := hL4
  have hTop4Keep : A4.outer.top = ⊤ ∨ ∃ p ∈ P, p ∈ A4.outer.topSide := by
    rcases hTop3Keep with h | ⟨p, hp, h1, h2, h3⟩
    · exact Or.inl (hTop4Eq.trans h)
    · exact Or.inr ⟨p, hp, hTop4Eq.trans h1, le_trans hLeft4Le h2, hRight4Eq.symm ▸ h3⟩
  have hBot4Keep : A4.outer.bottom = ⊥ ∨ ∃ p ∈ P, p ∈ A4.outer.bottomSide := by
    rcases hBot3Keep with h | ⟨p, hp, h1, h2, h3⟩
    · exact Or.inl (hBot4Eq.trans h)
    · exact Or.inr ⟨p, hp, hBot4Eq.trans h1, le_trans hLeft4Le h2, hRight4Eq.symm ▸ h3⟩
  have hRight4Keep : A4.outer.right = ⊤ ∨ ∃ p ∈ P, p ∈ A4.outer.rightSide := by
    rcases hRight3Hit with h | ⟨p, hp, h1, h2, h3⟩
    · exact Or.inl (hRight4Eq.trans h)
    · exact Or.inr ⟨p, hp, hRight4Eq.trans h1, hBot4Eq.symm ▸ h2, hTop4Eq.symm ▸ h3⟩
  have hLeft4Hit : A4.outer.left = ⊥ ∨ ∃ p ∈ P, p ∈ A4.outer.leftSide := by
    rcases hHit4 with h | ⟨q, hq, hS⟩
    · exact Or.inl (by change negTopBot B4.outer.top = ⊥; rw [h]; rfl)
    · rw [Finset.mem_image] at hq
      obtain ⟨r, hr, rfl⟩ := hq
      rw [Finset.mem_image] at hr
      obtain ⟨p, hp, rfl⟩ := hr
      have hEq1 : B4.negY.outer.negY = B4.outer := ExtRect.negY_negY _
      have h1 : p.swap ∈ B4.negY.outer.bottomSide :=
        (B4.negY.outer.mem_topSide_negY p.swap).mp (hEq1.symm ▸ hS)
      have hEq2 : A4.outer.swap = B4.negY.outer := ExtRect.swap_swap _
      exact Or.inr ⟨p, hp, (A4.outer.mem_bottomSide_swap p).mp (hEq2.symm ▸ h1)⟩
  exact ⟨A4, hA4VE, le_trans hW1 (le_trans hW12 (le_trans hW23 hW34)), hIn4',
    ⟨hTop4Keep, hBot4Keep, hLeft4Hit, hRight4Keep⟩⟩

/-- Constructive version of Observation 2 (`obs:rect_conf1`, `main.tex:582–615`): for any valid
empty extended rectangular annulus `A`, there exists a valid empty `B` with `A.width ≤ B.width`
whose outer sides each hit `P` or lie at infinity and whose inner sides all hit `P`. -/
theorem obs_rect_conf1_ge {A : ExtRectAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) :
    ∃ B : ExtRectAnnulus,
      B.IsValidEmpty P ∧ A.width ≤ B.width ∧
      B.outer.SidesHitOrInf P ∧ B.inner.AllSidesHit P := by
  classical
  obtain ⟨A1, hA1VE, hW1, _, hOuterHit⟩ := enlargeOuter_exists hA
  let Pin : Finset (ℝ × ℝ) := P.filter (· ∈ A1.inner.closedSet)
  have hPinNe : Pin.Nonempty := by
    obtain ⟨p, hp, hIn⟩ := hA1VE.2.1
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hIn⟩⟩
  set iL : ℝ := (Pin.image Prod.fst).min' (hPinNe.image _)
  set iR : ℝ := (Pin.image Prod.fst).max' (hPinNe.image _)
  set iB : ℝ := (Pin.image Prod.snd).min' (hPinNe.image _)
  set iT : ℝ := (Pin.image Prod.snd).max' (hPinNe.image _)
  obtain ⟨pL, hpL, hpLx⟩ := Finset.mem_image.mp (Finset.min'_mem (Pin.image Prod.fst) _)
  obtain ⟨pR, hpR, hpRx⟩ := Finset.mem_image.mp (Finset.max'_mem (Pin.image Prod.fst) _)
  obtain ⟨pB, hpB, hpBy⟩ := Finset.mem_image.mp (Finset.min'_mem (Pin.image Prod.snd) _)
  obtain ⟨pT, hpT, hpTy⟩ := Finset.mem_image.mp (Finset.max'_mem (Pin.image Prod.snd) _)
  have hMemPin : ∀ p ∈ Pin, iL ≤ p.1 ∧ p.1 ≤ iR ∧ iB ≤ p.2 ∧ p.2 ≤ iT := fun p hp =>
    ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp),
     Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp),
     Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp),
     Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)⟩
  have hLeL : A1.inner.left ≤ (iL : WithBot ℝ) := by
    have hEq : pL.1 = iL := hpLx
    rw [← hEq]; exact (Finset.mem_filter.mp hpL).2.1
  have hLeR : (iR : WithTop ℝ) ≤ A1.inner.right := by
    have hEq : pR.1 = iR := hpRx
    rw [← hEq]; exact (Finset.mem_filter.mp hpR).2.2.1
  have hLeB : A1.inner.bottom ≤ (iB : WithBot ℝ) := by
    have hEq : pB.2 = iB := hpBy
    rw [← hEq]; exact (Finset.mem_filter.mp hpB).2.2.2.1
  have hLeT : (iT : WithTop ℝ) ≤ A1.inner.top := by
    have hEq : pT.2 = iT := hpTy
    rw [← hEq]; exact (Finset.mem_filter.mp hpT).2.2.2.2
  have hiLR : iL ≤ iR := le_trans (hMemPin pL hpL).1 (hMemPin pL hpL).2.1
  have hiBT : iB ≤ iT := le_trans (hMemPin pB hpB).2.2.1 (hMemPin pB hpB).2.2.2
  let Rin : ExtRect := ExtRect.ofRect ⟨iL, iR, iB, iT, hiLR, hiBT⟩
  let B : ExtRectAnnulus :=
    { outer := A1.outer
      inner := Rin
      left_le := le_trans A1.left_le hLeL
      right_le := le_trans hLeR A1.right_le
      bottom_le := le_trans A1.bottom_le hLeB
      top_le := le_trans hLeT A1.top_le }
  have hSub : B.inner.closedSet ⊆ A1.inner.closedSet := by
    intro p ⟨h1, h2, h3, h4⟩
    exact ⟨le_trans hLeL h1, le_trans h2 hLeR, le_trans hLeB h3, le_trans h4 hLeT⟩
  have hBVE : B.IsValidEmpty P := by
    refine ⟨fun p hp hO => ?_, ?_, ?_⟩
    · have hpPin : p ∈ Pin := Finset.mem_filter.mpr ⟨hp, hA1VE.1 p hp hO⟩
      obtain ⟨h1, h2, h3, h4⟩ := hMemPin p hpPin
      exact ⟨WithBot.coe_le_coe.mpr h1, WithTop.coe_le_coe.mpr h2,
        WithBot.coe_le_coe.mpr h3, WithTop.coe_le_coe.mpr h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hMemPin pL hpL
      exact ⟨pL, (Finset.mem_filter.mp hpL).1,
        WithBot.coe_le_coe.mpr h1, WithTop.coe_le_coe.mpr h2,
        WithBot.coe_le_coe.mpr h3, WithTop.coe_le_coe.mpr h4⟩
    · obtain ⟨q, hq, hqOut⟩ := hA1VE.2.2
      exact ⟨q, hq, fun h => hqOut (hSub h)⟩
  have hW12 : A1.width ≤ B.width := by
    rw [← WithTop.coe_le_coe, A1.coe_width hA1VE, B.coe_width hBVE]
    simp only [ExtRectAnnulus.extWidth_eq_min, ExtRectAnnulus.topWidth_eq_upper,
      ExtRectAnnulus.bottomWidth_eq_lower, ExtRectAnnulus.leftWidth_eq_lower,
      ExtRectAnnulus.rightWidth_eq_upper, B, Rin, ExtRect.ofRect_left, ExtRect.ofRect_right,
      ExtRect.ofRect_bottom, ExtRect.ofRect_top]
    exact min_le_min
      (min_le_min (upperSideWidth_anti_right hLeT A1.top_le)
        (lowerSideWidth_mono_right hLeB A1.bottom_le))
      (min_le_min (lowerSideWidth_mono_right hLeL A1.left_le)
        (upperSideWidth_anti_right hLeR A1.right_le))
  refine ⟨B, hBVE, le_trans hW1 hW12, hOuterHit, ?_, ?_, ?_, ?_⟩
  · refine ⟨pT, (Finset.mem_filter.mp hpT).1, ?_, ?_, ?_⟩
    · exact congrArg WithTop.some hpTy.symm
    · exact WithBot.coe_le_coe.mpr (hMemPin pT hpT).1
    · exact WithTop.coe_le_coe.mpr (hMemPin pT hpT).2.1
  · refine ⟨pB, (Finset.mem_filter.mp hpB).1, ?_, ?_, ?_⟩
    · exact congrArg WithBot.some hpBy.symm
    · exact WithBot.coe_le_coe.mpr (hMemPin pB hpB).1
    · exact WithTop.coe_le_coe.mpr (hMemPin pB hpB).2.1
  · refine ⟨pL, (Finset.mem_filter.mp hpL).1, ?_, ?_, ?_⟩
    · exact congrArg WithBot.some hpLx.symm
    · exact WithBot.coe_le_coe.mpr (hMemPin pL hpL).2.2.1
    · exact WithTop.coe_le_coe.mpr (hMemPin pL hpL).2.2.2
  · refine ⟨pR, (Finset.mem_filter.mp hpR).1, ?_, ?_, ?_⟩
    · exact congrArg WithTop.some hpRx.symm
    · exact WithBot.coe_le_coe.mpr (hMemPin pR hpR).2.2.1
    · exact WithTop.coe_le_coe.mpr (hMemPin pR hpR).2.2.2

/-- Observation 2 (`obs:rect_conf1`, `main.tex:582–615`), conditioned on existence of a
maximum-width extended rectangular annulus (discharged unconditionally in `RectAnnulus.lean`). -/
theorem obs_rect_conf1_of_exists {P : Finset (ℝ × ℝ)}
    (hMax : ∃ A : ExtRectAnnulus, A.IsMaxWidth P) :
    ∃ B : ExtRectAnnulus, B.IsMaxWidth P ∧
      B.outer.SidesHitOrInf P ∧ B.inner.AllSidesHit P := by
  obtain ⟨A, hA⟩ := hMax
  obtain ⟨B, hBVE, hW, hOut, hIn⟩ := obs_rect_conf1_ge hA.1
  exact ⟨B, ⟨hBVE, fun C hC => le_trans (hA.2 C hC) hW⟩, hOut, hIn⟩

/-! ### Observations 3 and 4 (`obs:rect_conf_uniform`, `obs:rect_conf_anchored`) -/

private theorem uniform_side_le_inner_left {A : ExtRectAnnulus}
    {w : ℝ} (hw : (w : WithTop ℝ) ≤ A.extWidth) :
    A.outer.left.map (· + w) ≤ A.inner.left := by
  cases hOL : A.outer.left with
  | bot => simp
  | coe oL =>
    cases hIL : A.inner.left with
    | bot =>
      have := A.left_le; rw [hOL, hIL] at this
      exact absurd this (not_le_of_gt (WithBot.bot_lt_coe oL))
    | coe iL =>
      have hle : (w : WithTop ℝ) ≤ A.leftWidth :=
        le_trans hw (le_trans (min_le_right _ _) (min_le_left _ _))
      simp only [ExtRectAnnulus.leftWidth_eq_lower,
        lowerSideWidth_coe_coe, hOL, hIL, WithTop.coe_le_coe] at hle
      exact WithBot.coe_le_coe.mpr (by linarith)

private theorem uniform_inner_right_le {A : ExtRectAnnulus}
    {w : ℝ} (hw : (w : WithTop ℝ) ≤ A.extWidth) :
    A.inner.right ≤ A.outer.right.map (· - w) := by
  cases hOR : A.outer.right with
  | top => simp
  | coe oR =>
    cases hIR : A.inner.right with
    | top =>
      have := A.right_le; rw [hOR, hIR] at this
      exact absurd this (not_le_of_gt (WithTop.coe_lt_top oR))
    | coe iR =>
      have hle : (w : WithTop ℝ) ≤ A.rightWidth :=
        le_trans hw (le_trans (min_le_right _ _) (min_le_right _ _))
      simp only [ExtRectAnnulus.rightWidth_eq_upper,
        upperSideWidth_coe_coe, hOR, hIR, WithTop.coe_le_coe] at hle
      exact WithTop.coe_le_coe.mpr (by linarith)

private theorem uniform_side_le_inner_bottom {A : ExtRectAnnulus}
    {w : ℝ} (hw : (w : WithTop ℝ) ≤ A.extWidth) :
    A.outer.bottom.map (· + w) ≤ A.inner.bottom := by
  cases hOB : A.outer.bottom with
  | bot => simp
  | coe oB =>
    cases hIB : A.inner.bottom with
    | bot =>
      have := A.bottom_le; rw [hOB, hIB] at this
      exact absurd this (not_le_of_gt (WithBot.bot_lt_coe oB))
    | coe iB =>
      have hle : (w : WithTop ℝ) ≤ A.bottomWidth :=
        le_trans hw (le_trans (min_le_left _ _) (min_le_right _ _))
      simp only [ExtRectAnnulus.bottomWidth_eq_lower,
        lowerSideWidth_coe_coe, hOB, hIB, WithTop.coe_le_coe] at hle
      exact WithBot.coe_le_coe.mpr (by linarith)

private theorem uniform_inner_top_le {A : ExtRectAnnulus}
    {w : ℝ} (hw : (w : WithTop ℝ) ≤ A.extWidth) :
    A.inner.top ≤ A.outer.top.map (· - w) := by
  cases hOT : A.outer.top with
  | top => simp
  | coe oT =>
    cases hIT : A.inner.top with
    | top =>
      have := A.top_le; rw [hOT, hIT] at this
      exact absurd this (not_le_of_gt (WithTop.coe_lt_top oT))
    | coe iT =>
      have hle : (w : WithTop ℝ) ≤ A.topWidth :=
        le_trans hw (le_trans (min_le_left _ _) (min_le_left _ _))
      simp only [ExtRectAnnulus.topWidth_eq_upper,
        upperSideWidth_coe_coe, hOT, hIT, WithTop.coe_le_coe] at hle
      exact WithTop.coe_le_coe.mpr (by linarith)

/-- Build the uniform inset `ExtRectAnnulus` of width `w` inside `A.outer` whenever
`0 ≤ w ≤ A.width` and `A.IsValidEmpty P`. -/
private def uniformInset (A : ExtRectAnnulus) {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) (w : ℝ) (hw0 : 0 ≤ w) (hw : (w : WithTop ℝ) ≤ A.extWidth) :
    ExtRectAnnulus :=
  have hL := uniform_side_le_inner_left hw
  have hR := uniform_inner_right_le hw
  have hB := uniform_side_le_inner_bottom hw
  have hT := uniform_inner_top_le hw
  have hPin : ∃ p ∈ P, p ∈ A.inner.closedSet := hA.2.1
  let Rin : ExtRect :=
    { left := A.outer.left.map (· + w)
      right := A.outer.right.map (· - w)
      bottom := A.outer.bottom.map (· + w)
      top := A.outer.top.map (· - w)
      left_le_right := fun l r hl hr => by
        obtain ⟨p, _, hpL, hpR, _, _⟩ := hPin
        have h1 : (l : WithBot ℝ) ≤ (p.1 : WithBot ℝ) := hl ▸ le_trans hL hpL
        have h2 : (p.1 : WithTop ℝ) ≤ (r : WithTop ℝ) := hr ▸ le_trans hpR hR
        exact le_trans (WithBot.coe_le_coe.mp h1) (WithTop.coe_le_coe.mp h2)
      bottom_le_top := fun b t hb ht => by
        obtain ⟨p, _, _, _, hpB, hpT⟩ := hPin
        have h1 : (b : WithBot ℝ) ≤ (p.2 : WithBot ℝ) := hb ▸ le_trans hB hpB
        have h2 : (p.2 : WithTop ℝ) ≤ (t : WithTop ℝ) := ht ▸ le_trans hpT hT
        exact le_trans (WithBot.coe_le_coe.mp h1) (WithTop.coe_le_coe.mp h2) }
  { outer := A.outer
    inner := Rin
    left_le := by
      dsimp only [Rin]
      cases A.outer.left with
      | bot => exact bot_le
      | coe a => exact WithBot.coe_le_coe.mpr (by linarith)
    right_le := by
      dsimp only [Rin]
      cases A.outer.right with
      | top => exact le_top
      | coe a => exact WithTop.coe_le_coe.mpr (by linarith)
    bottom_le := by
      dsimp only [Rin]
      cases A.outer.bottom with
      | bot => exact bot_le
      | coe a => exact WithBot.coe_le_coe.mpr (by linarith)
    top_le := by
      dsimp only [Rin]
      cases A.outer.top with
      | top => exact le_top
      | coe a => exact WithTop.coe_le_coe.mpr (by linarith) }

private theorem uniformInset_extWidth_eq (A : ExtRectAnnulus) {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) (w : ℝ) (hw0 : 0 ≤ w) (hw : (w : WithTop ℝ) ≤ A.extWidth) :
    (uniformInset A hA w hw0 hw).extWidth = (w : WithTop ℝ) := by
  have hUp : ∀ x : WithTop ℝ,
      upperSideWidth x (x.map (· - w)) = if x = ⊤ then ⊤ else (w : WithTop ℝ) := fun x => by
    cases x with
    | top => rfl
    | coe a =>
      change ((a - (a - w) : ℝ) : WithTop ℝ) = if (a : WithTop ℝ) = ⊤ then ⊤ else (w : WithTop ℝ)
      simp only [WithTop.coe_ne_top, ↓reduceIte]
      exact congrArg WithTop.some (by ring)
  have hLo : ∀ x : WithBot ℝ,
      lowerSideWidth x (x.map (· + w)) = if x = ⊥ then ⊤ else (w : WithTop ℝ) := fun x => by
    cases x with
    | bot => rfl
    | coe a =>
      change (((a + w) - a : ℝ) : WithTop ℝ) = if (a : WithBot ℝ) = ⊥ then ⊤ else (w : WithTop ℝ)
      simp only [WithBot.coe_ne_bot, ↓reduceIte]
      exact congrArg WithTop.some (by ring)
  have hNotAllInf : A.outer.top ≠ ⊤ ∨ A.outer.bottom ≠ ⊥ ∨
      A.outer.left ≠ ⊥ ∨ A.outer.right ≠ ⊤ := by
    by_contra hall
    push Not at hall
    obtain ⟨hT, hB, hL, hR⟩ := hall
    have htop : A.extWidth = ⊤ := by
      simp [ExtRectAnnulus.extWidth_eq_min, ExtRectAnnulus.topWidth_eq_upper,
        ExtRectAnnulus.bottomWidth_eq_lower, ExtRectAnnulus.leftWidth_eq_lower,
        ExtRectAnnulus.rightWidth_eq_upper, hT, hB, hL, hR]
    exact A.extWidth_ne_top hA htop
  simp only [ExtRectAnnulus.extWidth_eq_min, ExtRectAnnulus.topWidth_eq_upper,
    ExtRectAnnulus.bottomWidth_eq_lower, ExtRectAnnulus.leftWidth_eq_lower,
    ExtRectAnnulus.rightWidth_eq_upper, uniformInset, hUp, hLo]
  rcases hNotAllInf with h | h | h | h <;> (
    split_ifs <;> simp_all)

private theorem uniformInset_isUniform (A : ExtRectAnnulus) {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) (w : ℝ) (hw0 : 0 ≤ w) (hw : (w : WithTop ℝ) ≤ A.extWidth) :
    (uniformInset A hA w hw0 hw).IsUniform ∧ (uniformInset A hA w hw0 hw).width = w := by
  have hEW := uniformInset_extWidth_eq A hA w hw0 hw
  have hW : (uniformInset A hA w hw0 hw).width = w := by
    simp [ExtRectAnnulus.width_eq_untopD, hEW]
  refine ⟨?_, hW⟩
  rw [ExtRectAnnulus.isUniform_iff, hW]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Constructive Observation 3 (`obs:rect_conf_uniform`, `main.tex:631–649`) combined with
Observation 4 (`obs:rect_conf_anchored`, `main.tex:665–688`): for any valid empty extended
rectangular annulus `A` of strictly positive width, there exists a uniform valid empty `B` with
`A.width ≤ B.width` whose outer sides hit `P` or lie at infinity, at least one inner side hits `P`,
and `B` is anchored on at least one of the four sides. -/
theorem obs_rect_conf_uniform_ge {A : ExtRectAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) (hwPos : 0 < A.width) :
    ∃ B : ExtRectAnnulus,
      B.IsValidEmpty P ∧ A.width ≤ B.width ∧ B.IsUniform ∧
      B.outer.SidesHitOrInf P ∧ B.inner.SomeSideHit P := by
  obtain ⟨A1, hA1VE, hW1, hOut1, hIn1⟩ := obs_rect_conf1_ge hA
  have hw1Pos : 0 < A1.width := lt_of_lt_of_le hwPos hW1
  have hcoe1 := A1.coe_width hA1VE
  let w := A1.width
  let B := uniformInset A1 hA1VE w (le_of_lt hw1Pos) (by rw [hcoe1])
  have ⟨hBUnif, hBW⟩ := uniformInset_isUniform A1 hA1VE w (le_of_lt hw1Pos) (by rw [hcoe1])
  have hL := uniform_side_le_inner_left (A := A1) (by rw [hcoe1])
  have hR := uniform_inner_right_le (A := A1) (by rw [hcoe1])
  have hB := uniform_side_le_inner_bottom (A := A1) (by rw [hcoe1])
  have hT := uniform_inner_top_le (A := A1) (by rw [hcoe1])
  have hSub : A1.inner.closedSet ⊆ B.inner.closedSet := fun p ⟨h1, h2, h3, h4⟩ =>
    ⟨le_trans hL h1, le_trans h2 hR, le_trans hB h3, le_trans h4 hT⟩
  -- At least one of the 4 directional widths of A1 achieves w = A1.width.
  have hMin : A1.topWidth = (w : WithTop ℝ) ∨ A1.bottomWidth = (w : WithTop ℝ) ∨
      A1.leftWidth = (w : WithTop ℝ) ∨ A1.rightWidth = (w : WithTop ℝ) := by
    rcases min_choice (min A1.topWidth A1.bottomWidth) (min A1.leftWidth A1.rightWidth) with
      h1 | h1
    · rcases min_choice A1.topWidth A1.bottomWidth with h2 | h2
      · exact Or.inl (by rw [← h2, ← h1]; exact hcoe1.symm)
      · exact Or.inr (Or.inl (by rw [← h2, ← h1]; exact hcoe1.symm))
    · rcases min_choice A1.leftWidth A1.rightWidth with h2 | h2
      · exact Or.inr (Or.inr (Or.inl (by rw [← h2, ← h1]; exact hcoe1.symm)))
      · exact Or.inr (Or.inr (Or.inr (by rw [← h2, ← h1]; exact hcoe1.symm)))
  have hOutAndHit : (∃ q ∈ P, q ∉ B.inner.closedSet) ∧ B.inner.SomeSideHit P := by
    rcases hMin with h | h | h | h
    · -- Top side achieves w
      cases hOT : A1.outer.top with
      | top => simp [ExtRectAnnulus.topWidth_eq_upper, hOT] at h
      | coe oT =>
        obtain ⟨pOut, hpOutP, hpOutT, _, _⟩ := hOut1.1.resolve_left (by simp [hOT])
        obtain ⟨pIn, hpInP, hpInT, hpInL, hpInR⟩ := hIn1.1
        have hEq : oT - w = pIn.2 := by
          simp only [ExtRectAnnulus.topWidth_eq_upper,
            upperSideWidth_coe_coe, hOT, hpInT, WithTop.coe_inj] at h
          linarith
        have hBTop : B.inner.top = (pIn.2 : WithTop ℝ) := by
          change A1.outer.top.map (· - w) = (pIn.2 : WithTop ℝ)
          rw [hOT, WithTop.map_coe, hEq]
        refine ⟨⟨pOut, hpOutP, fun hIn => ?_⟩, Or.inl ⟨pIn, hpInP, hBTop,
          le_trans hL hpInL, le_trans hpInR hR⟩⟩
        have hle := hIn.2.2.2
        rw [hBTop] at hle
        rw [hOT] at hpOutT
        simp only [WithTop.coe_inj] at hpOutT
        have := WithTop.coe_le_coe.mp hle
        linarith
    · -- Bottom side achieves w
      cases hOB : A1.outer.bottom with
      | bot => simp [ExtRectAnnulus.bottomWidth_eq_lower, hOB] at h
      | coe oB =>
        obtain ⟨pOut, hpOutP, hpOutB, _, _⟩ := hOut1.2.1.resolve_left (by simp [hOB])
        obtain ⟨pIn, hpInP, hpInB, hpInL, hpInR⟩ := hIn1.2.1
        have hEq : oB + w = pIn.2 := by
          simp only [ExtRectAnnulus.bottomWidth_eq_lower,
            lowerSideWidth_coe_coe, hOB, hpInB, WithTop.coe_inj] at h
          linarith
        have hBBot : B.inner.bottom = (pIn.2 : WithBot ℝ) := by
          change A1.outer.bottom.map (· + w) = (pIn.2 : WithBot ℝ)
          rw [hOB, WithBot.map_coe, hEq]
        refine ⟨⟨pOut, hpOutP, fun hIn => ?_⟩, Or.inr (Or.inl ⟨pIn, hpInP, hBBot,
          le_trans hL hpInL, le_trans hpInR hR⟩)⟩
        have hle := hIn.2.2.1
        rw [hBBot] at hle
        rw [hOB] at hpOutB
        simp only [WithBot.coe_inj] at hpOutB
        have := WithBot.coe_le_coe.mp hle
        linarith
    · -- Left side achieves w
      cases hOL : A1.outer.left with
      | bot => simp [ExtRectAnnulus.leftWidth_eq_lower, hOL] at h
      | coe oL =>
        obtain ⟨pOut, hpOutP, hpOutL, _, _⟩ := hOut1.2.2.1.resolve_left (by simp [hOL])
        obtain ⟨pIn, hpInP, hpInL, hpInB, hpInT⟩ := hIn1.2.2.1
        have hEq : oL + w = pIn.1 := by
          simp only [ExtRectAnnulus.leftWidth_eq_lower,
            lowerSideWidth_coe_coe, hOL, hpInL, WithTop.coe_inj] at h
          linarith
        have hBLeft : B.inner.left = (pIn.1 : WithBot ℝ) := by
          change A1.outer.left.map (· + w) = (pIn.1 : WithBot ℝ)
          rw [hOL, WithBot.map_coe, hEq]
        refine ⟨⟨pOut, hpOutP, fun hIn => ?_⟩, Or.inr (Or.inr (Or.inl ⟨pIn, hpInP, hBLeft,
          le_trans hB hpInB, le_trans hpInT hT⟩))⟩
        have hle := hIn.1
        rw [hBLeft] at hle
        rw [hOL] at hpOutL
        simp only [WithBot.coe_inj] at hpOutL
        have := WithBot.coe_le_coe.mp hle
        linarith
    · -- Right side achieves w
      cases hOR : A1.outer.right with
      | top => simp [ExtRectAnnulus.rightWidth_eq_upper, hOR] at h
      | coe oR =>
        obtain ⟨pOut, hpOutP, hpOutR, _, _⟩ := hOut1.2.2.2.resolve_left (by simp [hOR])
        obtain ⟨pIn, hpInP, hpInR, hpInB, hpInT⟩ := hIn1.2.2.2
        have hEq : oR - w = pIn.1 := by
          simp only [ExtRectAnnulus.rightWidth_eq_upper,
            upperSideWidth_coe_coe, hOR, hpInR, WithTop.coe_inj] at h
          linarith
        have hBRight : B.inner.right = (pIn.1 : WithTop ℝ) := by
          change A1.outer.right.map (· - w) = (pIn.1 : WithTop ℝ)
          rw [hOR, WithTop.map_coe, hEq]
        refine ⟨⟨pOut, hpOutP, fun hIn => ?_⟩, Or.inr (Or.inr (Or.inr ⟨pIn, hpInP, hBRight,
          le_trans hB hpInB, le_trans hpInT hT⟩))⟩
        have hle := hIn.2.1
        rw [hBRight] at hle
        rw [hOR] at hpOutR
        simp only [WithTop.coe_inj] at hpOutR
        have := WithTop.coe_le_coe.mp hle
        linarith
  have hBVE : B.IsValidEmpty P := by
    refine ⟨fun p hp hO => hSub (hA1VE.1 p hp hO), ?_, hOutAndHit.1⟩
    obtain ⟨p, hp, hIn⟩ := hA1VE.2.1
    exact ⟨p, hp, hSub hIn⟩
  exact ⟨B, hBVE, hBW.symm ▸ hW1, hBUnif, hOut1, hOutAndHit.2⟩

/-- Observation 3 (`obs:rect_conf_uniform`, `main.tex:631–649`), conditioned on existence of a
maximum-width extended rectangular annulus with `2 ≤ P.card`. -/
theorem obs_rect_conf_uniform_of_exists {P : Finset (ℝ × ℝ)} (hP : 2 ≤ P.card)
    (hMax : ∃ A : ExtRectAnnulus, A.IsMaxWidth P) :
    ∃ B : ExtRectAnnulus, B.IsMaxWidth P ∧ B.IsUniform ∧
      B.outer.SidesHitOrInf P ∧ B.inner.SomeSideHit P := by
  obtain ⟨A, hA⟩ := hMax
  obtain ⟨Rpos, hRpos, hWpos⟩ := exists_pos_width_rectAnnulus hP
  have hApos : 0 < A.width := by
    have h1 := hA.2 (ExtRectAnnulus.ofRectAnnulus Rpos)
      ((ExtRectAnnulus.isValidEmpty_ofRectAnnulus_iff Rpos P).mpr hRpos)
    rw [ExtRectAnnulus.width_ofRectAnnulus] at h1
    linarith
  obtain ⟨B, hBVE, hW, hUnif, hOut, hIn⟩ := obs_rect_conf_uniform_ge hA.1 hApos
  exact ⟨B, ⟨hBVE, fun C hC => le_trans (hA.2 C hC) hW⟩, hUnif, hOut, hIn⟩

/-- Any uniform `ExtRectAnnulus` whose outer sides hit `P` or lie at infinity and at least one
inner side hits `P` is anchored on at least one of its four sides (`main.tex:670–688`). -/
theorem isAnchored_of_uniform_someSideHit {A : ExtRectAnnulus} {P : Finset (ℝ × ℝ)}
    (hUnif : A.IsUniform) (hOut : A.outer.SidesHitOrInf P) (hIn : A.inner.SomeSideHit P) :
    A.IsTopAnchored P ∨ A.IsBottomAnchored P ∨ A.IsLeftAnchored P ∨ A.IsRightAnchored P := by
  rcases hIn with ⟨p, hp, hS⟩ | ⟨p, hp, hS⟩ | ⟨p, hp, hS⟩ | ⟨p, hp, hS⟩
  · have hOTne : A.outer.top ≠ ⊤ := by
      intro htop
      have h1 := hUnif.2.2.2
      rw [htop, hS.1] at h1
      simp at h1
    exact Or.inl ⟨hOut.1.resolve_left hOTne, ⟨p, hp, hS⟩⟩
  · have hOBne : A.outer.bottom ≠ ⊥ := by
      intro hbot
      have h1 := hUnif.2.2.1
      rw [hbot, hS.1] at h1
      simp at h1
    exact Or.inr (Or.inl ⟨hOut.2.1.resolve_left hOBne, ⟨p, hp, hS⟩⟩)
  · have hOLne : A.outer.left ≠ ⊥ := by
      intro hbot
      have h1 := hUnif.1
      rw [hbot, hS.1] at h1
      simp at h1
    exact Or.inr (Or.inr (Or.inl ⟨hOut.2.2.1.resolve_left hOLne, ⟨p, hp, hS⟩⟩))
  · have hORne : A.outer.right ≠ ⊤ := by
      intro htop
      have h1 := hUnif.2.1
      rw [htop, hS.1] at h1
      simp at h1
    exact Or.inr (Or.inr (Or.inr ⟨hOut.2.2.2.resolve_left hORne, ⟨p, hp, hS⟩⟩))

/-- Constructive version of Observation 4 (`obs:rect_conf_anchored`, `main.tex:665–688`). -/
theorem obs_rect_conf_anchored_ge {A : ExtRectAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) (hwPos : 0 < A.width) :
    ∃ B : ExtRectAnnulus,
      B.IsValidEmpty P ∧ A.width ≤ B.width ∧ B.IsUniform ∧
      B.outer.SidesHitOrInf P ∧ B.inner.SomeSideHit P ∧
      (B.IsTopAnchored P ∨ B.IsBottomAnchored P ∨ B.IsLeftAnchored P ∨ B.IsRightAnchored P) := by
  obtain ⟨B, hBVE, hW, hUnif, hOut, hIn⟩ := obs_rect_conf_uniform_ge hA hwPos
  exact ⟨B, hBVE, hW, hUnif, hOut, hIn, isAnchored_of_uniform_someSideHit hUnif hOut hIn⟩

/-- Observation 4 (`obs:rect_conf_anchored`, `main.tex:665–688`), conditioned on existence of a
maximum-width extended rectangular annulus with `2 ≤ P.card`. -/
theorem obs_rect_conf_anchored_of_exists {P : Finset (ℝ × ℝ)} (hP : 2 ≤ P.card)
    (hMax : ∃ A : ExtRectAnnulus, A.IsMaxWidth P) :
    ∃ B : ExtRectAnnulus, B.IsMaxWidth P ∧ B.IsUniform ∧
      B.outer.SidesHitOrInf P ∧ B.inner.SomeSideHit P ∧
      (B.IsTopAnchored P ∨ B.IsBottomAnchored P ∨ B.IsLeftAnchored P ∨ B.IsRightAnchored P) := by
  obtain ⟨B, hBMax, hUnif, hOut, hIn⟩ := obs_rect_conf_uniform_of_exists hP hMax
  exact ⟨B, hBMax, hUnif, hOut, hIn, isAnchored_of_uniform_someSideHit hUnif hOut hIn⟩

/-! ### Decision Predicate `D_{ij}(w)`, Observation 5, and Top-Anchored Reduction -/

/-- Predicate expressing that `pi` lies on the top side of `R` and either `pj` lies on the bottom
side of `R` (when `jOpt = some pj`) or the bottom side of `R` lies at `-∞` (when `jOpt = none`). -/
@[expose] def OuterTopBottom (R : ExtRect) (pi : ℝ × ℝ) (jOpt : Option (ℝ × ℝ)) : Prop :=
  pi ∈ R.topSide ∧ match jOpt with
    | some pj => pj ∈ R.bottomSide
    | none => R.bottom = ⊥

/-- Decision problem `D_{ij}(w)` (`main.tex:742–752`): does there exist a valid empty extended
rectangular annulus of width at least `w` whose outer rectangle has `pi` on its top side and
`pj` (or `-∞`) on its bottom side? -/
@[expose] def RectDecisionPred (P : Finset (ℝ × ℝ)) (pi : ℝ × ℝ) (jOpt : Option (ℝ × ℝ))
    (w : ℝ) : Prop :=
  ∃ A : ExtRectAnnulus, A.IsValidEmpty P ∧ w ≤ A.width ∧ OuterTopBottom A.outer pi jOpt

/-- Observation 5 (`obs:dera`, `main.tex:755–758`): monotonicity of `D_{ij}(w)`. If `D_{ij}(w)`
holds then `D_{ij}(w')` holds for all `w' ≤ w`, and contrapositively if `¬D_{ij}(w)` holds then
`¬D_{ij}(w')` holds for all `w' ≥ w`. -/
theorem obs_dera {P : Finset (ℝ × ℝ)} {pi : ℝ × ℝ} {jOpt : Option (ℝ × ℝ)} {w : ℝ} :
    (RectDecisionPred P pi jOpt w → ∀ w' : ℝ, w' ≤ w → RectDecisionPred P pi jOpt w') ∧
    (¬RectDecisionPred P pi jOpt w → ∀ w' : ℝ, w ≤ w' → ¬RectDecisionPred P pi jOpt w') := by
  constructor
  · rintro ⟨A, hVE, hw, hTB⟩ w' hw'
    exact ⟨A, hVE, le_trans hw' hw, hTB⟩
  · intro hNot w' hw' hPred
    obtain ⟨A, hVE, hw, hTB⟩ := hPred
    exact hNot ⟨A, hVE, le_trans hw' hw, hTB⟩

/-- For `pi ∈ P` and `0 < w`, `RectDecisionPred P pi jOpt w` is equivalent to the existence of a
*uniform* valid empty `ExtRectAnnulus` of *exact* width `w` with `OuterTopBottom`. -/
theorem rectDecisionPred_iff_exists_uniform {P : Finset (ℝ × ℝ)} {pi : ℝ × ℝ} (hpi : pi ∈ P)
    {jOpt : Option (ℝ × ℝ)} {w : ℝ} (hw : 0 < w) :
    RectDecisionPred P pi jOpt w ↔
      ∃ B : ExtRectAnnulus,
        B.IsValidEmpty P ∧ B.IsUniform ∧ B.width = w ∧ OuterTopBottom B.outer pi jOpt := by
  constructor
  · rintro ⟨A, hAVE, hwLe, hTB⟩
    have hcoe := A.coe_width hAVE
    have hwEW : (w : WithTop ℝ) ≤ A.extWidth := hcoe ▸ WithTop.coe_le_coe.mpr hwLe
    let B := uniformInset A hAVE w (le_of_lt hw) hwEW
    have ⟨hBUnif, hBW⟩ := uniformInset_isUniform A hAVE w (le_of_lt hw) hwEW
    have hL := uniform_side_le_inner_left hwEW
    have hR := uniform_inner_right_le hwEW
    have hB := uniform_side_le_inner_bottom hwEW
    have hT := uniform_inner_top_le hwEW
    have hSub : A.inner.closedSet ⊆ B.inner.closedSet := fun p ⟨h1, h2, h3, h4⟩ =>
      ⟨le_trans hL h1, le_trans h2 hR, le_trans hB h3, le_trans h4 hT⟩
    have hpiOut : pi ∉ B.inner.closedSet := by
      intro hIn
      have hle : (pi.2 : WithTop ℝ) ≤ A.outer.top.map (· - w) := hIn.2.2.2
      rw [hTB.1.1, WithTop.map_coe, WithTop.coe_le_coe] at hle
      linarith
    refine ⟨B, ⟨fun p hp hO => hSub (hAVE.1 p hp hO), ?_, ⟨pi, hpi, hpiOut⟩⟩, hBUnif, hBW, hTB⟩
    obtain ⟨p, hp, hIn⟩ := hAVE.2.1
    exact ⟨p, hp, hSub hIn⟩
  · rintro ⟨B, hBVE, _, hBW, hTB⟩
    exact ⟨B, hBVE, le_of_eq hBW.symm, hTB⟩

/-- Width discretization and top-anchored reduction (`main.tex:708–722`): every uniform
top-anchored valid empty `ExtRectAnnulus` of positive width with `SidesHitOrInf` has width
`pi.2 - pk.2` for some `pi, pk ∈ P` with `pk.2 < pi.2`, and satisfies `RectDecisionPred` for
either `jOpt = none` or `jOpt = some pj` with `pj ∈ P` and `pj.2 + 2 * A.width ≤ pi.2`. -/
theorem topAnchored_width_reduction {A : ExtRectAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) (hwPos : 0 < A.width) (hUnif : A.IsUniform)
    (hOut : A.outer.SidesHitOrInf P) (hTop : A.IsTopAnchored P) :
    ∃ pi ∈ P, ∃ pk ∈ P, pk.2 < pi.2 ∧ A.width = pi.2 - pk.2 ∧
      (RectDecisionPred P pi none A.width ∨
        ∃ pj ∈ P, pj.2 + 2 * A.width ≤ pi.2 ∧ RectDecisionPred P pi (some pj) A.width) := by
  obtain ⟨⟨pi, hpiP, hpiTop⟩, ⟨pk, hpkP, hpkTop⟩⟩ := hTop
  have hIT : A.inner.top = ((pi.2 - A.width : ℝ) : WithTop ℝ) := by
    rw [hUnif.2.2.2, hpiTop.1]; rfl
  have hWeq : A.width = pi.2 - pk.2 := by
    have h1 : ((pi.2 - A.width : ℝ) : WithTop ℝ) = (pk.2 : WithTop ℝ) := hIT.symm.trans hpkTop.1
    have h2 := WithTop.coe_inj.mp h1
    linarith
  have hpkLt : pk.2 < pi.2 := by linarith
  refine ⟨pi, hpiP, pk, hpkP, hpkLt, hWeq, ?_⟩
  rcases hOut.2.1 with hBotInf | ⟨pj, hpjP, hpjBot⟩
  · exact Or.inl ⟨A, hA, le_rfl, hpiTop, hBotInf⟩
  · refine Or.inr ⟨pj, hpjP, ?_, ⟨A, hA, le_rfl, hpiTop, hpjBot⟩⟩
    have hIB : A.inner.bottom = ((pj.2 + A.width : ℝ) : WithBot ℝ) := by
      rw [hUnif.2.2.1, hpjBot.1]; rfl
    have hbt := A.inner.bottom_le_top (pj.2 + A.width) (pi.2 - A.width) hIB hIT
    linarith

end

end Papers.arxiv_1811_06217
