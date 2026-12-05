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

public import Papers.arxiv_1811_06217.RectAnnulusConfig

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Literal Algorithm 1 (`alg:ours`) and Compiling Counterexamples

This module formalizes the literal specification of Algorithm 1 (`alg:ours`, `main.tex:800–831`)
and proves four compiling counterexamples under standard Lean axioms showing why the sharp repairs
implemented in `RectDecision.lean` are necessary:

1. `alg_ours_literal_closed_y_counterexample`: Using closed `y`-intervals `[y(p_i) - w, y(p_i)]`
   and `[y(p_j), y(p_j) + w]` (`main.tex:810, 812`) instead of open intervals produces a false
   negative on a 3-point general-position set.
2. `alg_ours_literal_overlap_counterexample`: Omitting `r - l ≥ 2w` (`main.tex:820–826`) allows
   the literal algorithm to return `TRUE` (with inverted inner bounds `l + w > r - w`) when
   `D_{ij}(w)` is false on a 5-point general-position set.
3. `alg_ours_literal_same_gap_counterexample`: Even when `r - l ≥ 2w` is appended to the literal
   maximum-gap endpoints `(l, l')` and `(r', r)` (`main.tex:820–826`), both queries can pick the
   same central gap with `r - l < 2w` while valid extreme boundaries `L_min + 2w ≤ R_max` exist
   on an 8-point general-position set.
4. `alg_ours_literal_empty_inner_counterexample`: Omitting the inner nonemptiness check
   `P ∩ R_in ≠ ∅` (`main.tex:824–827`) causes the literal algorithm to return `TRUE` with an
   invalid hollow annulus on a 4-point general-position set where `D_{ij}(w)` is false.
-/

namespace Papers.arxiv_1811_06217

public section

/-! ### Relational specification of literal Algorithm 1 (`main.tex:800–831`) -/

/-- Points strictly between `p_j` and `p_i` in `y`-order (`P_{ij}`, `main.tex:765`). -/
@[expose] noncomputable def stripPoints (P : Finset (ℝ × ℝ)) (pi pj : ℝ × ℝ) : Finset (ℝ × ℝ) :=
  P.filter (fun p => pj.2 < p.2 ∧ p.2 < pi.2)

/-- Literal closed `y`-range left `x`-neighbor query (`main.tex:771–779`): rightmost point of
`Pij ∩ (-∞, x] × [y1, y2]` (`⊥` if empty). -/
@[expose] def IsLiteralLeftNbr (Pij : Finset (ℝ × ℝ)) (x y1 y2 : ℝ) (res : WithBot ℝ) : Prop :=
  (res = ⊥ ∧ ∀ p ∈ Pij, ¬(p.1 ≤ x ∧ y1 ≤ p.2 ∧ p.2 ≤ y2)) ∨
  (∃ q ∈ Pij, q.1 ≤ x ∧ y1 ≤ q.2 ∧ q.2 ≤ y2 ∧ res = (q.1 : WithBot ℝ) ∧
    ∀ p ∈ Pij, p.1 ≤ x → y1 ≤ p.2 → p.2 ≤ y2 → p.1 ≤ q.1)

/-- Literal closed `y`-range right `x`-neighbor query (`main.tex:771–779`): leftmost point of
`Pij ∩ [x, ∞) × [y1, y2]` (`⊤` if empty). -/
@[expose] def IsLiteralRightNbr (Pij : Finset (ℝ × ℝ)) (x y1 y2 : ℝ) (res : WithTop ℝ) : Prop :=
  (res = ⊤ ∧ ∀ p ∈ Pij, ¬(x ≤ p.1 ∧ y1 ≤ p.2 ∧ p.2 ≤ y2)) ∨
  (∃ q ∈ Pij, x ≤ q.1 ∧ y1 ≤ q.2 ∧ q.2 ≤ y2 ∧ res = (q.1 : WithTop ℝ) ∧
    ∀ p ∈ Pij, x ≤ p.1 → y1 ≤ p.2 → p.2 ≤ y2 → q.1 ≤ p.1)

/-- Literal range maximum-gap pair `(u, v)` on `{p.1 | a ≤ p.1 ≤ b, p ∈ Pij} ∪ {a, b}`
(`main.tex:780–788`), where `(u, v)` is an empty consecutive gap maximizing `v - u`. -/
@[expose] def IsLiteralMaxGap (Pij : Finset (ℝ × ℝ)) (a b u v : ℝ) : Prop :=
  a ≤ u ∧ u ≤ v ∧ v ≤ b ∧
  (∀ p ∈ Pij, ¬(u < p.1 ∧ p.1 < v)) ∧
  (∀ u' v' : ℝ, a ≤ u' → v' ≤ b → (∀ p ∈ Pij, ¬(u' < p.1 ∧ p.1 < v')) → v' - u' ≤ v - u)

/-- Literal Algorithm 1 (`alg:ours`, `main.tex:807–827`) returns `FALSE` at line 7
(`main.tex:817–818`) via its closed `y`-range neighbor queries. -/
@[expose] def AlgOursLiteralRejectsLine6 (P : Finset (ℝ × ℝ)) (pi pj : ℝ × ℝ) (w : ℝ) : Prop :=
  ∃ (xl1 xl2 : WithBot ℝ) (xr1 xr2 : WithTop ℝ),
    IsLiteralLeftNbr (stripPoints P pi pj) pi.1 (pi.2 - w) pi.2 xl1 ∧
    IsLiteralRightNbr (stripPoints P pi pj) pi.1 (pi.2 - w) pi.2 xr1 ∧
    IsLiteralLeftNbr (stripPoints P pi pj) pj.1 pj.2 (pj.2 + w) xl2 ∧
    IsLiteralRightNbr (stripPoints P pi pj) pj.1 pj.2 (pj.2 + w) xr2 ∧
    ((∃ a : ℝ, max xl1 xl2 = (a : WithBot ℝ) ∧ min pi.1 pj.1 < a ∧ a < max pi.1 pj.1) ∨
     (∃ b : ℝ, min xr1 xr2 = (b : WithTop ℝ) ∧ min pi.1 pj.1 < b ∧ b < max pi.1 pj.1))

/-- Literal Algorithm 1 (`alg:ours`, `main.tex:807–827`) returns `TRUE` with outer horizontal
bounds `(l, r)` when `x(p_l)` and `x(p_r)` are finite. -/
@[expose] def AlgOursLiteralAccepts (P : Finset (ℝ × ℝ)) (pi pj : ℝ × ℝ) (w l r : ℝ) : Prop :=
  2 * w ≤ pi.2 - pj.2 ∧
  ∃ (xl1 xl2 : WithBot ℝ) (xr1 xr2 : WithTop ℝ) (xpl xpr l' r' : ℝ),
    IsLiteralLeftNbr (stripPoints P pi pj) pi.1 (pi.2 - w) pi.2 xl1 ∧
    IsLiteralRightNbr (stripPoints P pi pj) pi.1 (pi.2 - w) pi.2 xr1 ∧
    IsLiteralLeftNbr (stripPoints P pi pj) pj.1 pj.2 (pj.2 + w) xl2 ∧
    IsLiteralRightNbr (stripPoints P pi pj) pj.1 pj.2 (pj.2 + w) xr2 ∧
    max xl1 xl2 = (xpl : WithBot ℝ) ∧
    min xr1 xr2 = (xpr : WithTop ℝ) ∧
    ¬(min pi.1 pj.1 < xpl ∧ xpl < max pi.1 pj.1) ∧
    ¬(min pi.1 pj.1 < xpr ∧ xpr < max pi.1 pj.1) ∧
    IsLiteralMaxGap (stripPoints P pi pj) xpl (min pi.1 pj.1 + w) l l' ∧
    IsLiteralMaxGap (stripPoints P pi pj) (max pi.1 pj.1 - w) xpr r' r ∧
    w ≤ l' - l ∧ w ≤ r - r'

/-! ### Counterexample 1: Closed vs. open `y`-range queries (`main.tex:810, 812`) -/

/-- Counterexample 1 (`main.tex:810, 812`): on the 3-point general-position set
`P = {(0, 10), (2, 7), (4, 0)}` with `w = 3`, `D_{ij}(3)` holds (`RectDecisionPred`), yet the
literal closed-`y` neighbor query in `alg:ours` hits `(2, 7)` on `y = y(p_i) - w = 7` and rejects
at line 6 (`main.tex:817`). -/
theorem alg_ours_literal_closed_y_counterexample :
    let pi : ℝ × ℝ := (0, 10)
    let pk : ℝ × ℝ := (2, 7)
    let pj : ℝ × ℝ := (4, 0)
    let P : Finset (ℝ × ℝ) := {pi, pk, pj}
    RectDecisionPred P pi (some pj) 3 ∧
    AlgOursLiteralRejectsLine6 P pi pj 3 := by
  intro pi pk pj P
  constructor
  · -- True witness: outer [-∞, +∞] × [0, 10], inner [-∞, +∞] × [3, 7], width 3.
    let R_out : ExtRect :=
      { left := ⊥, right := ⊤, bottom := ((0 : ℝ) : WithBot ℝ), top := ((10 : ℝ) : WithTop ℝ)
        left_le_right := fun _ _ h _ => absurd h WithBot.bot_ne_coe
        bottom_le_top := fun b t hb ht => by
          have := WithBot.coe_inj.mp hb; have := WithTop.coe_inj.mp ht; linarith }
    let R_in : ExtRect :=
      { left := ⊥, right := ⊤, bottom := ((3 : ℝ) : WithBot ℝ), top := ((7 : ℝ) : WithTop ℝ)
        left_le_right := fun _ _ h _ => absurd h WithBot.bot_ne_coe
        bottom_le_top := fun b t hb ht => by
          have := WithBot.coe_inj.mp hb; have := WithTop.coe_inj.mp ht; linarith }
    let A : ExtRectAnnulus :=
      { outer := R_out, inner := R_in
        left_le := bot_le, right_le := le_top
        bottom_le := WithBot.coe_le_coe.mpr (by norm_num)
        top_le := WithTop.coe_le_coe.mpr (by norm_num) }
    have hW : A.width = 3 := by
      have hEW : A.extWidth = ((3 : ℝ) : WithTop ℝ) := by
        change min (min ((10 - 7 : ℝ) : WithTop ℝ) ((3 - 0 : ℝ) : WithTop ℝ)) (min ⊤ ⊤) =
          ((3 : ℝ) : WithTop ℝ)
        norm_num
      rw [ExtRectAnnulus.width_eq_untopD, hEW]; rfl
    refine ⟨A, ⟨?_, ?_, ?_⟩, by linarith, ?_, ?_⟩
    · intro p hp hO
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exfalso; exact absurd hO.2.2.2 (by simp [A, R_out, pi])
      · refine ⟨bot_le, le_top, WithBot.coe_le_coe.mpr (by norm_num),
          WithTop.coe_le_coe.mpr (by norm_num)⟩
      · exfalso; exact absurd hO.2.2.1 (by simp [A, R_out, pj])
    · refine ⟨pk, by simp [P], bot_le, le_top, WithBot.coe_le_coe.mpr (by norm_num),
        WithTop.coe_le_coe.mpr (by norm_num)⟩
    · refine ⟨pi, by simp [P], fun h => ?_⟩
      have hle := WithTop.coe_le_coe.mp h.2.2.2
      norm_num [pi] at hle
    · exact ⟨rfl, bot_le, le_top⟩
    · exact ⟨rfl, bot_le, le_top⟩
  · -- Literal closed y-range queries: Pij = {pk = (2, 7)}, so xr1 = 2 ∈ (0, 4).
    have hPij : ∀ p, p ∈ stripPoints P pi pj ↔ p = pk := by
      intro p
      simp only [stripPoints, Finset.mem_filter, P, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h1, h2⟩
        · norm_num [pi] at h2
        · rfl
        · norm_num [pj] at h1
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by norm_num [pk, pj, pi]⟩
    refine ⟨⊥, ⊥, (2 : WithTop ℝ), ⊤, ?_, ?_, ?_, ?_, Or.inr ⟨2, by simp, by norm_num [pi, pj]⟩⟩
    · left; refine ⟨rfl, fun p hp h => ?_⟩
      rw [hPij] at hp; subst hp; norm_num [pk, pi] at h
    · right
      refine ⟨pk, (hPij pk).mpr rfl, by norm_num [pk, pi], by norm_num [pk, pi],
        by norm_num [pk, pi], rfl, fun p hp _ _ _ => ?_⟩
      rw [hPij] at hp; subst hp; exact le_rfl
    · left; refine ⟨rfl, fun p hp h => ?_⟩
      rw [hPij] at hp; subst hp; norm_num [pk, pj] at h
    · left; refine ⟨rfl, fun p hp h => ?_⟩
      rw [hPij] at hp; subst hp; norm_num [pk, pj] at h

/-! ### Counterexample 2: Missing `r - l ≥ 2w` check (`main.tex:820–826`) -/

/-- Counterexample 2 (`main.tex:820–826`): on the 5-point general-position set
`P = {(0, 10), (-1, 9), (5, 8), (-1/2, 5), (1, 0)}` with `w = 4`, `D_{ij}(4)` is false
(`¬RectDecisionPred`), yet literal `alg:ours` accepts with `l = -1/2`, `r = 5` (`r - l = 5.5 < 8`,
giving inverted inner horizontal bounds `l + w = 3.5 > 1 = r - w`). -/
theorem alg_ours_literal_overlap_counterexample :
    let pi : ℝ × ℝ := (0, 10)
    let p1 : ℝ × ℝ := (-1, 9)
    let p2 : ℝ × ℝ := (5, 8)
    let p3 : ℝ × ℝ := (-1 / 2, 5)
    let pj : ℝ × ℝ := (1, 0)
    let P : Finset (ℝ × ℝ) := {pi, p1, p2, p3, pj}
    ¬RectDecisionPred P pi (some pj) 4 ∧
    AlgOursLiteralAccepts P pi pj 4 (-1 / 2) 5 ∧
    (5 : ℝ) - (-1 / 2) < 2 * 4 := by
  intro pi p1 p2 p3 pj P
  refine ⟨?_, ?_, by norm_num⟩
  · -- Disprove RectDecisionPred P pi (some pj) 4.
    intro hPred
    rw [rectDecisionPred_iff_exists_uniform (by simp [P]) (by norm_num)] at hPred
    obtain ⟨B, hBVE, hBUnif, hBW, hpiTop, hpjBot⟩ := hPred
    have hLle0 : B.outer.left ≤ (0 : WithBot ℝ) := hpiTop.2.1
    have h1leR : (1 : WithTop ℝ) ≤ B.outer.right := hpjBot.2.2
    have hIT : B.inner.top = ((6 : ℝ) : WithTop ℝ) := by
      rw [hBUnif.2.2.2, hBW, hpiTop.1]; exact congrArg WithTop.some (by norm_num [pi])
    -- p1 = (-1, 9) ∉ B.inner.closedSet since 9 > 6; hence p1 ∉ B.outer.openSet, forcing left ≥ -1.
    have hNeg1LeL : ((-1 : ℝ) : WithBot ℝ) ≤ B.outer.left := by
      by_contra hlt; push Not at hlt
      have hp1Open : p1 ∈ B.outer.openSet := by
        refine ⟨hlt, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num [p1])) h1leR, ?_, ?_⟩
        · rw [hpjBot.1]; exact WithBot.coe_lt_coe.mpr (by norm_num [p1, pj])
        · rw [hpiTop.1]; exact WithTop.coe_lt_coe.mpr (by norm_num [p1, pi])
      have hp1In := hBVE.1 p1 (by simp [P]) hp1Open
      have hle := hp1In.2.2.2
      rw [hIT, WithTop.coe_le_coe] at hle
      norm_num [p1] at hle
    -- p2 = (5, 8) ∉ B.inner.closedSet since 8 > 6; hence p2 ∉ B.outer.openSet, forcing right ≤ 5.
    have hRle5 : B.outer.right ≤ ((5 : ℝ) : WithTop ℝ) := by
      by_contra hgt; push Not at hgt
      have hp2Open : p2 ∈ B.outer.openSet := by
        refine ⟨lt_of_le_of_lt hLle0 (WithBot.coe_lt_coe.mpr (by norm_num [p2])), hgt, ?_, ?_⟩
        · rw [hpjBot.1]; exact WithBot.coe_lt_coe.mpr (by norm_num [p2, pj])
        · rw [hpiTop.1]; exact WithTop.coe_lt_coe.mpr (by norm_num [p2, pi])
      have hp2In := hBVE.1 p2 (by simp [P]) hp2Open
      have hle := hp2In.2.2.2
      rw [hIT, WithTop.coe_le_coe] at hle
      norm_num [p2] at hle
    -- Thus inner.left ≥ -1 + 4 = 3 and inner.right ≤ 5 - 4 = 1, impossible!
    cases hOL : B.outer.left with
    | bot => exact absurd (hOL ▸ hNeg1LeL) (not_le_of_gt (WithBot.bot_lt_coe (-1)))
    | coe oL =>
      cases hOR : B.outer.right with
      | top => exact absurd (hOR ▸ hRle5) (not_le_of_gt (WithTop.coe_lt_top 5))
      | coe oR =>
        have hoL : -1 ≤ oL := WithBot.coe_le_coe.mp (hOL ▸ hNeg1LeL)
        have hoR : oR ≤ 5 := WithTop.coe_le_coe.mp (hOR ▸ hRle5)
        have hIL : B.inner.left = ((oL + 4 : ℝ) : WithBot ℝ) := by
          rw [hBUnif.1, hBW, hOL]; rfl
        have hIR : B.inner.right = ((oR - 4 : ℝ) : WithTop ℝ) := by
          rw [hBUnif.2.1, hBW, hOR]; rfl
        have hle := B.inner.left_le_right (oL + 4) (oR - 4) hIL hIR
        linarith
  · -- Verify AlgOursLiteralAccepts P pi pj 4 (-1/2) 5.
    have hPij : ∀ p, p ∈ stripPoints P pi pj ↔ p = p1 ∨ p = p2 ∨ p = p3 := by
      intro p
      simp only [stripPoints, Finset.mem_filter, P, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, h1, h2⟩
        · norm_num [pi] at h2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · norm_num [pj] at h1
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by norm_num [p1, pj, pi]⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by norm_num [p2, pj, pi]⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by norm_num [p3, pj, pi]⟩
    refine ⟨by norm_num [pi, pj], ((-1 : ℝ) : WithBot ℝ), ⊥, ((5 : ℝ) : WithTop ℝ), ⊤,
      -1, 5, 4, -1 / 2, ?_, ?_, ?_, ?_, by simp, by simp,
      by norm_num [pi, pj], by norm_num [pi, pj], ?_, ?_, by norm_num, by norm_num⟩
    · right
      refine ⟨p1, (hPij p1).mpr (Or.inl rfl), by norm_num [p1, pi], by norm_num [p1, pi],
        by norm_num [p1, pi], rfl, fun p hp hx h1 h2 => ?_⟩
      rcases (hPij p).mp hp with rfl | rfl | rfl
      · exact le_rfl
      · norm_num [p2, pi] at hx
      · norm_num [p3, pi] at h1
    · right
      refine ⟨p2, (hPij p2).mpr (Or.inr (Or.inl rfl)), by norm_num [p2, pi], by norm_num [p2, pi],
        by norm_num [p2, pi], rfl, fun p hp hx h1 h2 => ?_⟩
      rcases (hPij p).mp hp with rfl | rfl | rfl
      · norm_num [p1, pi] at hx
      · exact le_rfl
      · norm_num [p3, pi] at h1
    · left; refine ⟨rfl, fun p hp h => ?_⟩
      rcases (hPij p).mp hp with rfl | rfl | rfl <;> norm_num [p1, p2, p3, pj] at h
    · left; refine ⟨rfl, fun p hp h => ?_⟩
      rcases (hPij p).mp hp with rfl | rfl | rfl <;> norm_num [p1, p2, p3, pj] at h
    · -- Left max gap on [-1, 4] is (-1/2, 4) of width 4.5.
      refine ⟨by norm_num, by norm_num, by norm_num [pi, pj], fun p hp h => ?_,
        fun u' v' hu hv hEmpty => ?_⟩
      · rcases (hPij p).mp hp with rfl | rfl | rfl <;> norm_num [p1, p2, p3] at h
      · have hp3 := hEmpty p3 ((hPij p3).mpr (Or.inr (Or.inr rfl)))
        have hmin : min pi.1 pj.1 + 4 = 4 := by norm_num [pi, pj]
        rw [hmin] at hv
        by_cases h1 : u' < -1 / 2
        · have : v' ≤ -1 / 2 := by by_contra hc; push Not at hc; exact hp3 ⟨h1, hc⟩
          linarith
        · push Not at h1; linarith
    · -- Right max gap on [-3, 5] is (-1/2, 5) of width 5.5.
      refine ⟨by norm_num [pi, pj], by norm_num, by norm_num, fun p hp h => ?_,
        fun u' v' hu hv hEmpty => ?_⟩
      · rcases (hPij p).mp hp with rfl | rfl | rfl <;> norm_num [p1, p2, p3] at h
      · have hp3 := hEmpty p3 ((hPij p3).mpr (Or.inr (Or.inr rfl)))
        have hmax : max pi.1 pj.1 - 4 = -3 := by norm_num [pi, pj]
        rw [hmax] at hu
        by_cases h1 : u' < -1 / 2
        · have : v' ≤ -1 / 2 := by by_contra hc; push Not at hc; exact hp3 ⟨h1, hc⟩
          linarith
        · push Not at h1; linarith

/-! ### Counterexample 3: Max-gap vs. extreme valid boundaries (`main.tex:820–826`) -/

/-- Counterexample 3 (`main.tex:820–826`): on an 8-point general-position set with `w = 4`,
`D_{ij}(4)` is true (`RectDecisionPred`, realized by outer `[-10, 10] × [0, 10]`), yet EVERY
maximum-gap pair `(l, l')` in `[-10, 4]` has `l = -3/2` and EVERY maximum-gap pair `(r', r)` in
`[-7/2, 10]` has `r = 7/2`, so `r - l = 5 < 8 = 2w`. Hence even augmenting literal `alg:ours`
with `r - l ≥ 2w` still produces a false negative unless extreme valid boundaries `L_min` and
`R_max` are queried instead of arbitrary maximum gaps. -/
theorem alg_ours_literal_same_gap_counterexample :
    let pi : ℝ × ℝ := (0, 10)
    let pj : ℝ × ℝ := (1 / 2, 0)
    let pL : ℝ × ℝ := (-10, 9)
    let pR : ℝ × ℝ := (10, 8)
    let m1 : ℝ × ℝ := (-6, 11 / 2)
    let m2 : ℝ × ℝ := (-3 / 2, 5)
    let m3 : ℝ × ℝ := (7 / 2, 9 / 2)
    let m4 : ℝ × ℝ := (6, 4)
    let P : Finset (ℝ × ℝ) := {pi, pj, pL, pR, m1, m2, m3, m4}
    RectDecisionPred P pi (some pj) 4 ∧
    (∀ l l' r' r : ℝ,
      IsLiteralMaxGap (stripPoints P pi pj) (-10) (min pi.1 pj.1 + 4) l l' →
      IsLiteralMaxGap (stripPoints P pi pj) (max pi.1 pj.1 - 4) 10 r' r →
      r - l < 2 * 4) := by
  intro pi pj pL pR m1 m2 m3 m4 P
  have hPij : ∀ p, p ∈ stripPoints P pi pj ↔
      p = pL ∨ p = pR ∨ p = m1 ∨ p = m2 ∨ p = m3 ∨ p = m4 := by
    intro p
    simp only [stripPoints, Finset.mem_filter, P, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩
      · norm_num [pi] at h2
      · norm_num [pj] at h1
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact ⟨by simp, by norm_num [pi, pj, pL, pR, m1, m2, m3, m4]⟩
  constructor
  · -- Witness: outer [-10, 10] × [0, 10], inner [-6, 6] × [4, 6], width 4.
    let R_out : Rect := ⟨-10, 10, 0, 10, by norm_num, by norm_num⟩
    let R_in : Rect := ⟨-6, 6, 4, 6, by norm_num, by norm_num⟩
    let B : RectAnnulus := ⟨R_out, R_in, by norm_num, by norm_num, by norm_num, by norm_num⟩
    let A : ExtRectAnnulus := ExtRectAnnulus.ofRectAnnulus B
    have hBW : B.width = 4 := by
      simp [B, R_out, R_in, RectAnnulus.width_eq_min, RectAnnulus.topWidth_eq_sub,
        RectAnnulus.bottomWidth_eq_sub, RectAnnulus.leftWidth_eq_sub, RectAnnulus.rightWidth_eq_sub]
      norm_num
    refine ⟨A, (ExtRectAnnulus.isValidEmpty_ofRectAnnulus_iff B P).mpr ⟨?_, ?_, ?_⟩,
      by simp [A, hBW], ?_, ?_⟩
    · intro p hp hO
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; simp [B, R_out, Rect.mem_openSet_iff, pi] at hO
      · exfalso; simp [B, R_out, Rect.mem_openSet_iff, pj] at hO
      · exfalso; simp [B, R_out, Rect.mem_openSet_iff, pL] at hO
      · exfalso; simp [B, R_out, Rect.mem_openSet_iff, pR] at hO
      · simp [B, R_in, Rect.mem_closedSet_iff, m1]; norm_num
      · simp [B, R_in, Rect.mem_closedSet_iff, m2]; norm_num
      · simp [B, R_in, Rect.mem_closedSet_iff, m3]; norm_num
      · simp [B, R_in, Rect.mem_closedSet_iff, m4]; norm_num
    · exact ⟨m2, by simp [P], by simp [B, R_in, Rect.mem_closedSet_iff, m2]; norm_num⟩
    · exact ⟨pi, by simp [P], by simp [B, R_in, Rect.mem_closedSet_iff, pi]; norm_num⟩
    · exact ⟨rfl, WithBot.coe_le_coe.mpr (by norm_num [pi]),
        WithTop.coe_le_coe.mpr (by norm_num [pi])⟩
    · exact ⟨rfl, WithBot.coe_le_coe.mpr (by norm_num [pj]),
        WithTop.coe_le_coe.mpr (by norm_num [pj])⟩
  · -- Any max gap in [-10, 4] has width ≥ 5, forcing l ≥ -3/2; any in [-7/2, 10] forces r ≤ 7/2.
    intro l l' r' r hL hR
    have hL5 : 5 ≤ l' - l := by
      have h := hL.2.2.2.2 (-3 / 2) (7 / 2) (by norm_num) (by norm_num [pi, pj]) (fun p hp hc => by
        rcases (hPij p).mp hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          norm_num [pL, pR, m1, m2, m3, m4] at hc)
      linarith
    have hR5 : 5 ≤ r - r' := by
      have h := hR.2.2.2.2 (-3 / 2) (7 / 2) (by norm_num [pi, pj]) (by norm_num) (fun p hp hc => by
        rcases (hPij p).mp hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          norm_num [pL, pR, m1, m2, m3, m4] at hc)
      linarith
    have hlGe : -3 / 2 ≤ l := by
      by_contra hlt; push Not at hlt
      have hm1 := hL.2.2.2.1 m1 ((hPij m1).mpr (Or.inr (Or.inr (Or.inl rfl))))
      have hm2 := hL.2.2.2.1 m2 ((hPij m2).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      by_cases h1 : l < -6
      · have : l' ≤ -6 := by by_contra hc; push Not at hc; exact hm1 ⟨h1, hc⟩
        linarith [hL.1]
      · push Not at h1
        have : l' ≤ -3 / 2 := by by_contra hc; push Not at hc; exact hm2 ⟨hlt, hc⟩
        linarith
    have hrLe : r ≤ 7 / 2 := by
      by_contra hgt; push Not at hgt
      have hm3 := hR.2.2.2.1 m3 ((hPij m3).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have hm4 := hR.2.2.2.1 m4 ((hPij m4).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      by_cases h1 : 6 < r
      · have : 6 ≤ r' := by by_contra hc; push Not at hc; exact hm4 ⟨hc, h1⟩
        linarith [hR.2.2.1]
      · push Not at h1
        have : 7 / 2 ≤ r' := by by_contra hc; push Not at hc; exact hm3 ⟨hc, hgt⟩
        linarith
    linarith

/-! ### Counterexample 4: Missing inner nonemptiness check (`main.tex:824–827`) -/

/-- Counterexample 4 (`main.tex:824–827`): on the 4-point general-position set
`P = {(0, 10), (1, 0), (-10, 9), (10, 8)}` with `w = 4`, `D_{ij}(4)` is false
(`¬RectDecisionPred`, because no point of `P` has `y ∈ [4, 6]`), yet literal `alg:ours` accepts
with `l = -10`, `r = 10` (`r - l = 20 ≥ 2w`) returning an invalid hollow annulus. -/
theorem alg_ours_literal_empty_inner_counterexample :
    let pi : ℝ × ℝ := (0, 10)
    let pj : ℝ × ℝ := (1, 0)
    let pL : ℝ × ℝ := (-10, 9)
    let pR : ℝ × ℝ := (10, 8)
    let P : Finset (ℝ × ℝ) := {pi, pj, pL, pR}
    ¬RectDecisionPred P pi (some pj) 4 ∧
    AlgOursLiteralAccepts P pi pj 4 (-10) 10 ∧
    2 * (4 : ℝ) ≤ 10 - (-10) := by
  intro pi pj pL pR P
  refine ⟨?_, ?_, by norm_num⟩
  · -- No point of P can lie in A.inner.closedSet when top = 10, bottom = 0, width ≥ 4.
    intro hPred
    rw [rectDecisionPred_iff_exists_uniform (by simp [P]) (by norm_num)] at hPred
    obtain ⟨B, hBVE, hBUnif, hBW, hpiTop, hpjBot⟩ := hPred
    obtain ⟨q, hqP, hqIn⟩ := hBVE.2.1
    have hIB : B.inner.bottom = ((4 : ℝ) : WithBot ℝ) := by
      rw [hBUnif.2.2.1, hBW, hpjBot.1]; exact congrArg WithBot.some (by norm_num [pj])
    have hIT : B.inner.top = ((6 : ℝ) : WithTop ℝ) := by
      rw [hBUnif.2.2.2, hBW, hpiTop.1]; exact congrArg WithTop.some (by norm_num [pi])
    have h4le : 4 ≤ q.2 := WithBot.coe_le_coe.mp (hIB ▸ hqIn.2.2.1)
    have hle6 : q.2 ≤ 6 := WithTop.coe_le_coe.mp (hIT ▸ hqIn.2.2.2)
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hqP
    rcases hqP with rfl | rfl | rfl | rfl
    · norm_num [pi] at hle6
    · norm_num [pj] at h4le
    · norm_num [pL] at hle6
    · norm_num [pR] at hle6
  · -- Verify AlgOursLiteralAccepts P pi pj 4 (-10) 10.
    have hPij : ∀ p, p ∈ stripPoints P pi pj ↔ p = pL ∨ p = pR := by
      intro p
      simp only [stripPoints, Finset.mem_filter, P, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h1, h2⟩
        · norm_num [pi] at h2
        · norm_num [pj] at h1
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> exact ⟨by simp, by norm_num [pi, pj, pL, pR]⟩
    refine ⟨by norm_num [pi, pj], ((-10 : ℝ) : WithBot ℝ), ⊥, ((10 : ℝ) : WithTop ℝ), ⊤,
      -10, 10, 4, -3, ?_, ?_, ?_, ?_, by simp, by simp,
      by norm_num [pi, pj], by norm_num [pi, pj], ?_, ?_, by norm_num, by norm_num⟩
    · right
      refine ⟨pL, (hPij pL).mpr (Or.inl rfl), by norm_num [pL, pi], by norm_num [pL, pi],
        by norm_num [pL, pi], rfl, fun p hp hx _ _ => ?_⟩
      rcases (hPij p).mp hp with rfl | rfl
      · exact le_rfl
      · norm_num [pR, pi] at hx
    · right
      refine ⟨pR, (hPij pR).mpr (Or.inr rfl), by norm_num [pR, pi], by norm_num [pR, pi],
        by norm_num [pR, pi], rfl, fun p hp hx _ _ => ?_⟩
      rcases (hPij p).mp hp with rfl | rfl
      · norm_num [pL, pi] at hx
      · exact le_rfl
    · left; refine ⟨rfl, fun p hp h => ?_⟩
      rcases (hPij p).mp hp with rfl | rfl <;> norm_num [pL, pR, pj] at h
    · left; refine ⟨rfl, fun p hp h => ?_⟩
      rcases (hPij p).mp hp with rfl | rfl <;> norm_num [pL, pR, pj] at h
    · refine ⟨by norm_num, by norm_num, by norm_num [pi, pj], fun p hp h => ?_,
        fun u' v' hu hv _ => ?_⟩
      · rcases (hPij p).mp hp with rfl | rfl <;> norm_num [pL, pR] at h
      · have hmin : min pi.1 pj.1 + 4 = 4 := by norm_num [pi, pj]
        rw [hmin] at hv; linarith
    · refine ⟨by norm_num [pi, pj], by norm_num, by norm_num, fun p hp h => ?_,
        fun u' v' hu hv _ => ?_⟩
      · rcases (hPij p).mp hp with rfl | rfl <;> norm_num [pL, pR] at h
      · have hmax : max pi.1 pj.1 - 4 = -3 := by norm_num [pi, pj]
        rw [hmax] at hu; linarith

end

end Papers.arxiv_1811_06217
