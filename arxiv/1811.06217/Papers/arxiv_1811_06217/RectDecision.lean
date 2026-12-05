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
public import Papers.arxiv_1811_06217.SegmentDragging

import Mathlib.Tactic.Linarith

/-!
# Repaired Rectangular Annulus Decision Algorithm (Lemma 2)

This module formalizes the abstract decision algorithm of Section 4.2 of Sang Won Bae, Arpita
Baral, and Priya Ranjan Sinha Mahapatra, *"Maximum-Width Empty Square and Rectangular Annulus"*
(`arXiv:1811.06217`), incorporating the four sharp repairs documented in
`RectDecisionCounterexamples.lean` and `README.md`:

1. Open `y`-slabs `(y(p_i) - w, y(p_i))` and `(y(p_j), y(p_j) + w)`.
2. Leftmost/rightmost valid vertical-strip boundaries `L_min` / `R_max` with `L_min + 2w ≤ R_max`.
3. Inner nonemptiness verification `P ∩ R_in ≠ ∅` via one additional `dragRight` query.
4. General-position-free handling of collinear endpoints `x(p_i) = x(p_j)` and `j = ∞`.

## Main definitions

- `Papers.arxiv_1811_06217.stripXSet`: The `x`-coordinate set of `P_{ij}` strictly between
  `y(p_j)` (or `-∞`) and `y(p_i)`.
- `Papers.arxiv_1811_06217.RectDecisionOracle`: Abstract oracle packaging `y`-range `x`-neighbor
  (`dragLeft`/`dragRight`) and extreme valid boundary (`leftmostValidLeft`/`rightmostValidRight`)
  queries with time/space bounds.
- `Papers.arxiv_1811_06217.decideRectAnnulus`: Repaired Algorithm 1 (`alg:ours`,
  `main.tex:800–831`).

## Main results

- `Papers.arxiv_1811_06217.lem_correct_alg1`: Lemma 2 (`lem:correct-alg1`, `main.tex:847–942`).
-/

namespace Papers.arxiv_1811_06217

public section

/-! ### Abstract Decision Oracle (`lem:correct-alg1`) -/

/-- Set of `x`-coordinates of points in `P` strictly between `jOpt` (or `-∞`) and `pi.2`. -/
@[expose] def stripXSet (P : Finset (ℝ × ℝ)) (pi : ℝ × ℝ) (jOpt : Option (ℝ × ℝ)) : Set ℝ :=
  {x : ℝ | ∃ p ∈ P, p.1 = x ∧
    (match jOpt with | some pj => pj.2 < p.2 | none => True) ∧ p.2 < pi.2}

/-- Membership characterization for `stripXSet`. -/
theorem mem_stripXSet_iff {P : Finset (ℝ × ℝ)} {pi : ℝ × ℝ} {jOpt : Option (ℝ × ℝ)} {x : ℝ} :
    x ∈ stripXSet P pi jOpt ↔
      ∃ p ∈ P, p.1 = x ∧
        (match jOpt with | some pj => pj.2 < p.2 | none => True) ∧ p.2 < pi.2 :=
  Iff.rfl

/-- Abstract query oracle for `alg:ours` (`lem:correct-alg1`), combining horizontal segment-dragging
queries on `P` with leftmost/rightmost valid vertical-strip queries on `S`. -/
structure RectDecisionOracle where
  /-- Horizontal leftward `y`-range `x`-neighbor query. -/
  dragLeft : ℝ → Bool → ℝ → ℝ → Bool → TimeSpaceM (Option (ℝ × ℝ))
  /-- Horizontal rightward `y`-range `x`-neighbor query. -/
  dragRight : ℝ → Bool → ℝ → ℝ → Bool → TimeSpaceM (Option (ℝ × ℝ))
  /-- Leftmost valid left boundary query on `S`. -/
  leftmostValidLeft : WithBot ℝ → ℝ → ℝ → TimeSpaceM (Option (WithBot ℝ))
  /-- Rightmost valid right boundary query on `S`. -/
  rightmostValidRight : ℝ → WithTop ℝ → ℝ → TimeSpaceM (Option (WithTop ℝ))
  /-- Strict lower bound on `x`-coordinates of `P` (used when `L = ⊥`). -/
  xFloor : ℝ
  /-- Strict lower bound on `y`-coordinates of `P` (used when `jOpt = none`). -/
  yFloor : ℝ
  /-- Uniform per-query time bound `T`. -/
  timeBound : ℕ
  /-- Uniform per-query extra space bound. -/
  spaceBound : ℕ

/-- Correctness and complexity specification for `RectDecisionOracle` on `(P, S)`. -/
structure RectDecisionOracle.WF (O : RectDecisionOracle) (P : Finset (ℝ × ℝ)) (S : Set ℝ) :
    Prop where
  /-- `xFloor` lies strictly below all `x`-coordinates in `P`. -/
  xFloor_lt : ∀ p ∈ P, O.xFloor < p.1
  /-- `yFloor` lies strictly below all `y`-coordinates in `P`. -/
  yFloor_lt : ∀ p ∈ P, O.yFloor < p.2
  /-- `dragLeft` returns the rightmost matching point in `P`. -/
  dragLeft_spec : ∀ x0 strictX y1 y2 openY,
    (∀ p, (O.dragLeft x0 strictX y1 y2 openY).ret = some p →
      p ∈ P ∧ SegDragStruct.satisfiesXLeft x0 strictX p.1 ∧
      SegDragStruct.satisfiesYRange y1 y2 openY p.2 ∧
      ∀ q ∈ P, SegDragStruct.satisfiesXLeft x0 strictX q.1 →
        SegDragStruct.satisfiesYRange y1 y2 openY q.2 → q.1 ≤ p.1) ∧
    ((O.dragLeft x0 strictX y1 y2 openY).ret = none ↔
      ∀ q ∈ P, SegDragStruct.satisfiesXLeft x0 strictX q.1 →
        ¬SegDragStruct.satisfiesYRange y1 y2 openY q.2)
  /-- `dragRight` returns the leftmost matching point in `P`. -/
  dragRight_spec : ∀ x0 strictX y1 y2 openY,
    (∀ p, (O.dragRight x0 strictX y1 y2 openY).ret = some p →
      p ∈ P ∧ SegDragStruct.satisfiesXRight x0 strictX p.1 ∧
      SegDragStruct.satisfiesYRange y1 y2 openY p.2 ∧
      ∀ q ∈ P, SegDragStruct.satisfiesXRight x0 strictX q.1 →
        SegDragStruct.satisfiesYRange y1 y2 openY q.2 → p.1 ≤ q.1) ∧
    ((O.dragRight x0 strictX y1 y2 openY).ret = none ↔
      ∀ q ∈ P, SegDragStruct.satisfiesXRight x0 strictX q.1 →
        ¬SegDragStruct.satisfiesYRange y1 y2 openY q.2)
  /-- `leftmostValidLeft` returns `some ⊥` when `xL = ⊥`. -/
  leftmost_bot : ∀ xMax w, (O.leftmostValidLeft ⊥ xMax w).ret = some ⊥
  /-- `leftmostValidLeft` specification for finite `xL = (a : WithBot ℝ)`. -/
  leftmost_finite : ∀ {a xMax w : ℝ}, 0 < w → a ≤ xMax →
    (∀ lv : ℝ, (O.leftmostValidLeft (a : WithBot ℝ) xMax w).ret = some (lv : WithBot ℝ) →
      a ≤ lv ∧ lv ≤ xMax ∧ (∀ x ∈ S, ¬(lv < x ∧ x < lv + w)) ∧
      (∀ lv' : ℝ, a ≤ lv' → lv' < lv → ∃ x ∈ S, lv' < x ∧ x < lv' + w)) ∧
    ((O.leftmostValidLeft (a : WithBot ℝ) xMax w).ret ≠ some ⊥) ∧
    ((O.leftmostValidLeft (a : WithBot ℝ) xMax w).ret = none ↔
      ∀ lv : ℝ, a ≤ lv → lv ≤ xMax → ∃ x ∈ S, lv < x ∧ x < lv + w)
  /-- `rightmostValidRight` returns `some ⊤` when `xR = ⊤`. -/
  rightmost_top : ∀ xMin w, (O.rightmostValidRight xMin ⊤ w).ret = some ⊤
  /-- `rightmostValidRight` specification for finite `xR = (b : WithTop ℝ)`. -/
  rightmost_finite : ∀ {xMin b w : ℝ}, 0 < w → xMin ≤ b →
    (∀ rv : ℝ, (O.rightmostValidRight xMin (b : WithTop ℝ) w).ret = some (rv : WithTop ℝ) →
      xMin ≤ rv ∧ rv ≤ b ∧ (∀ x ∈ S, ¬(rv - w < x ∧ x < rv)) ∧
      (∀ rv' : ℝ, rv < rv' → rv' ≤ b → ∃ x ∈ S, rv' - w < x ∧ x < rv')) ∧
    ((O.rightmostValidRight xMin (b : WithTop ℝ) w).ret ≠ some ⊤) ∧
    ((O.rightmostValidRight xMin (b : WithTop ℝ) w).ret = none ↔
      ∀ rv : ℝ, xMin ≤ rv → rv ≤ b → ∃ x ∈ S, rv - w < x ∧ x < rv)
  /-- Time bound on `dragLeft`. -/
  dragLeft_time : ∀ x0 s y1 y2 o, (O.dragLeft x0 s y1 y2 o).time ≤ O.timeBound
  /-- Time bound on `dragRight`. -/
  dragRight_time : ∀ x0 s y1 y2 o, (O.dragRight x0 s y1 y2 o).time ≤ O.timeBound
  /-- Time bound on `leftmostValidLeft`. -/
  leftmost_time : ∀ xL xMax w, (O.leftmostValidLeft xL xMax w).time ≤ O.timeBound
  /-- Time bound on `rightmostValidRight`. -/
  rightmost_time : ∀ xMin xR w, (O.rightmostValidRight xMin xR w).time ≤ O.timeBound
  /-- Space bound on `dragLeft`. -/
  dragLeft_space : ∀ x0 s y1 y2 o, (O.dragLeft x0 s y1 y2 o).space ≤ O.spaceBound
  /-- Space bound on `dragRight`. -/
  dragRight_space : ∀ x0 s y1 y2 o, (O.dragRight x0 s y1 y2 o).space ≤ O.spaceBound
  /-- Space bound on `leftmostValidLeft`. -/
  leftmost_space : ∀ xL xMax w, (O.leftmostValidLeft xL xMax w).space ≤ O.spaceBound
  /-- Space bound on `rightmostValidRight`. -/
  rightmost_space : ∀ xMin xR w, (O.rightmostValidRight xMin xR w).space ≤ O.spaceBound

/-! ### Repaired Algorithm 1 (`decideRectAnnulus`) -/

/-- Summary of an open horizontal slab `(y1, y2)` relative to `[xMin, xMax]`. -/
private structure SlabSummary where
  xL : WithBot ℝ
  xR : WithTop ℝ
  hasMid : Bool
  hasMin : Bool
  hasMax : Bool

private noncomputable def querySlab (O : RectDecisionOracle) (xMin xMax y1 y2 : ℝ) :
    TimeSpaceM SlabSummary :=
  let mL := O.dragLeft xMin true y1 y2 true
  let mR := O.dragRight xMax true y1 y2 true
  let mAtMin := O.dragRight xMin false y1 y2 true
  let xL : WithBot ℝ := match mL.ret with | some q => (q.1 : WithBot ℝ) | none => ⊥
  let xR : WithTop ℝ := match mR.ret with | some q => (q.1 : WithTop ℝ) | none => ⊤
  let hasMin : Bool := match mAtMin.ret with | some q => decide (q.1 = xMin) | none => false
  if xMin < xMax then
    let mMid := O.dragRight xMin true y1 y2 true
    let hasMid : Bool := match mMid.ret with | some q => decide (q.1 < xMax) | none => false
    let hasMax : Bool := match mMid.ret with | some q => decide (q.1 = xMax) | none => false
    ⟨⟨xL, xR, hasMid, hasMin, hasMax⟩,
      mL.time + mR.time + mAtMin.time + mMid.time + 4,
      max (max mL.space mR.space) (max (max mAtMin.space mMid.space) 4)⟩
  else
    ⟨⟨xL, xR, false, hasMin, hasMin⟩,
      mL.time + mR.time + mAtMin.time + 3,
      max (max mL.space mR.space) (max mAtMin.space 4)⟩

/-- Height feasibility condition `2w ≤ y(p_i) - y(p_j)` (vacuous when `jOpt = none`). -/
@[expose] def HeightFeasible (pi : ℝ × ℝ) (jOpt : Option (ℝ × ℝ)) (w : ℝ) : Prop :=
  match jOpt with
  | some pj => 2 * w ≤ pi.2 - pj.2
  | none => True

/-- Minimum of `pi.1` and `pj.1` (or `pi.1` when `jOpt = none`). -/
@[expose] def xMinOf (pi : ℝ × ℝ) (jOpt : Option (ℝ × ℝ)) : ℝ :=
  match jOpt with
  | some pj => min pi.1 pj.1
  | none => pi.1

/-- Maximum of `pi.1` and `pj.1` (or `pi.1` when `jOpt = none`). -/
@[expose] def xMaxOf (pi : ℝ × ℝ) (jOpt : Option (ℝ × ℝ)) : ℝ :=
  match jOpt with
  | some pj => max pi.1 pj.1
  | none => pi.1

/-- Construct a uniform `ExtRectAnnulus` of width `w > 0` with outer bounds `(L, R, yB, pi.2)`. -/
private def mkUniformRectAnnulus (L : WithBot ℝ) (R : WithTop ℝ)
    (pi : ℝ × ℝ) (jOpt : Option (ℝ × ℝ)) (w : ℝ) (hw : 0 < w)
    (hLR : ∀ lv rv : ℝ, L = (lv : WithBot ℝ) → R = (rv : WithTop ℝ) → lv + 2 * w ≤ rv)
    (hH : HeightFeasible pi jOpt w) :
    ExtRectAnnulus :=
  let yB : WithBot ℝ := match jOpt with | some pj => (pj.2 : WithBot ℝ) | none => ⊥
  let yBin : WithBot ℝ := match jOpt with | some pj => ((pj.2 + w : ℝ) : WithBot ℝ) | none => ⊥
  let R_out : ExtRect :=
    { left := L
      right := R
      bottom := yB
      top := (pi.2 : WithTop ℝ)
      left_le_right := fun lv rv hL hR => by linarith [hLR lv rv hL hR]
      bottom_le_top := fun b t hb ht => by
        cases jOpt with
        | none => exact absurd hb WithBot.bot_ne_coe
        | some pj =>
          have hb' : pj.2 = b := WithBot.coe_inj.mp hb
          have ht' : pi.2 = t := WithTop.coe_inj.mp ht
          dsimp only [HeightFeasible] at hH
          linarith }
  let R_in : ExtRect :=
    { left := L.map (· + w)
      right := R.map (· - w)
      bottom := yBin
      top := ((pi.2 - w : ℝ) : WithTop ℝ)
      left_le_right := fun lv rv hL hR => by
        cases hLo : L with
        | bot => rw [hLo] at hL; exact absurd hL WithBot.bot_ne_coe
        | coe a =>
          cases hRo : R with
          | top => rw [hRo] at hR; exact absurd hR WithTop.top_ne_coe
          | coe b =>
            rw [hLo, WithBot.map_coe] at hL
            rw [hRo, WithTop.map_coe] at hR
            have ha : a + w = lv := WithBot.coe_inj.mp hL
            have hb : b - w = rv := WithTop.coe_inj.mp hR
            linarith [hLR a b hLo hRo]
      bottom_le_top := fun b t hb ht => by
        cases jOpt with
        | none => exact absurd hb WithBot.bot_ne_coe
        | some pj =>
          have hb' : pj.2 + w = b := WithBot.coe_inj.mp hb
          have ht' : pi.2 - w = t := WithTop.coe_inj.mp ht
          dsimp only [HeightFeasible] at hH
          linarith }
  { outer := R_out
    inner := R_in
    left_le := by
      dsimp only [R_out, R_in]
      cases L with
      | bot => exact bot_le
      | coe a => exact WithBot.coe_le_coe.mpr (by linarith)
    right_le := by
      dsimp only [R_out, R_in]
      cases R with
      | top => exact le_top
      | coe b => exact WithTop.coe_le_coe.mpr (by linarith)
    bottom_le := by
      dsimp only [R_out, R_in, yB, yBin]
      cases jOpt with
      | none => exact bot_le
      | some pj => exact WithBot.coe_le_coe.mpr (by linarith)
    top_le := by
      dsimp only [R_out, R_in]
      exact WithTop.coe_le_coe.mpr (by linarith) }

private theorem mkUniformRectAnnulus_width_uniform (L : WithBot ℝ) (R : WithTop ℝ)
    (pi : ℝ × ℝ) (jOpt : Option (ℝ × ℝ)) (w : ℝ) (hw : 0 < w)
    (hLR : ∀ lv rv : ℝ, L = (lv : WithBot ℝ) → R = (rv : WithTop ℝ) → lv + 2 * w ≤ rv)
    (hH : HeightFeasible pi jOpt w) :
    (mkUniformRectAnnulus L R pi jOpt w hw hLR hH).width = w ∧
    (mkUniformRectAnnulus L R pi jOpt w hw hLR hH).IsUniform := by
  let A := mkUniformRectAnnulus L R pi jOpt w hw hLR hH
  have hT : A.topWidth = (w : WithTop ℝ) := by
    change ((pi.2 - (pi.2 - w) : ℝ) : WithTop ℝ) = (w : WithTop ℝ)
    exact congrArg WithTop.some (by ring)
  have hB : (w : WithTop ℝ) ≤ A.bottomWidth := by
    cases jOpt with
    | none => simp [A, mkUniformRectAnnulus, ExtRectAnnulus.bottomWidth_eq_lower]
    | some pj =>
      change (w : WithTop ℝ) ≤ (((pj.2 + w) - pj.2 : ℝ) : WithTop ℝ)
      exact WithTop.coe_le_coe.mpr (by ring_nf; exact le_rfl)
  have hL : (w : WithTop ℝ) ≤ A.leftWidth := by
    cases L with
    | bot => simp [A, mkUniformRectAnnulus, ExtRectAnnulus.leftWidth_eq_lower]
    | coe a =>
      change (w : WithTop ℝ) ≤ (((a + w) - a : ℝ) : WithTop ℝ)
      exact WithTop.coe_le_coe.mpr (by ring_nf; exact le_rfl)
  have hR : (w : WithTop ℝ) ≤ A.rightWidth := by
    cases R with
    | top => simp [A, mkUniformRectAnnulus, ExtRectAnnulus.rightWidth_eq_upper]
    | coe b =>
      change (w : WithTop ℝ) ≤ ((b - (b - w) : ℝ) : WithTop ℝ)
      exact WithTop.coe_le_coe.mpr (by ring_nf; exact le_rfl)
  have hEW : A.extWidth = (w : WithTop ℝ) := by
    apply le_antisymm
    · calc A.extWidth ≤ A.topWidth := le_trans (min_le_left _ _) (min_le_left _ _)
        _ = (w : WithTop ℝ) := hT
    · simp only [ExtRectAnnulus.extWidth_eq_min, le_min_iff]
      exact ⟨⟨le_of_eq hT.symm, hB⟩, ⟨hL, hR⟩⟩
  have hW : A.width = w := by simp [ExtRectAnnulus.width_eq_untopD, hEW]
  refine ⟨hW, ?_⟩
  rw [ExtRectAnnulus.isUniform_iff, hW]
  refine ⟨rfl, rfl, ?_, rfl⟩
  cases jOpt <;> rfl

/-- Predicate expressing that `y` lies in the open bottom slab `(pj.2, pj.2 + w)` when
`jOpt = some pj` (and `False` when `jOpt = none`). -/
private def inBotSlab (jOpt : Option (ℝ × ℝ)) (w y : ℝ) : Prop :=
  match jOpt with
  | some pj => pj.2 < y ∧ y < pj.2 + w
  | none => False

/-- Lower `x`-bound for the inner-rectangle nonemptiness query. -/
private def xLoOf (xFloor : ℝ) (L : WithBot ℝ) (w : ℝ) : ℝ :=
  match L with
  | ⊥ => xFloor
  | (lv : ℝ) => lv + w

/-- Lower `y`-bound for the inner-rectangle nonemptiness query. -/
private def yLoOf (yFloor : ℝ) (jOpt : Option (ℝ × ℝ)) (w : ℝ) : ℝ :=
  match jOpt with
  | some pj => pj.2 + w
  | none => yFloor

/-- Bottom slab query (returns vacuous summary when `jOpt = none`). -/
private noncomputable def queryBotSlab (O : RectDecisionOracle) (xMin xMax : ℝ)
    (jOpt : Option (ℝ × ℝ)) (w : ℝ) : TimeSpaceM SlabSummary :=
  match jOpt with
  | some pj => querySlab O xMin xMax pj.2 (pj.2 + w)
  | none => ⟨⟨⊥, ⊤, false, false, false⟩, 1, 1⟩

/-- Given constrained outer horizontal bounds `(xL, xR)`, query `L_min` and `R_max`, check
`L_min + 2w ≤ R_max`, and verify inner nonemptiness `P ∩ R_in ≠ ∅`. -/
private noncomputable def tryBounds (O : RectDecisionOracle)
    (pi : ℝ × ℝ) (jOpt : Option (ℝ × ℝ)) (xMin xMax w : ℝ) (hw : 0 < w)
    (hH : HeightFeasible pi jOpt w)
    (xL : WithBot ℝ) (xR : WithTop ℝ) : TimeSpaceM (Option ExtRectAnnulus) :=
  let mL := O.leftmostValidLeft xL xMin w
  let mR := O.rightmostValidRight xMax xR w
  match mL.ret, mR.ret with
  | some L, some R =>
    have : Decidable (∀ lv rv : ℝ, L = (lv : WithBot ℝ) → R = (rv : WithTop ℝ) → lv + 2 * w ≤ rv) :=
      Classical.propDecidable _
    if hLR : ∀ lv rv : ℝ, L = (lv : WithBot ℝ) → R = (rv : WithTop ℝ) → lv + 2 * w ≤ rv then
      let xLo := xLoOf O.xFloor L w
      let yLo := yLoOf O.yFloor jOpt w
      let mIn := O.dragRight xLo false yLo (pi.2 - w) false
      let res : Option ExtRectAnnulus :=
        match mIn.ret with
        | some q =>
          if (q.1 : WithTop ℝ) ≤ R.map (· - w) then
            some (mkUniformRectAnnulus L R pi jOpt w hw hLR hH)
          else none
        | none => none
      ⟨res, mL.time + mR.time + mIn.time + 3,
        max (max mL.space mR.space) (max mIn.space 4)⟩
    else
      ⟨none, mL.time + mR.time + 2, max (max mL.space mR.space) 4⟩
  | _, _ =>
    ⟨none, mL.time + mR.time + 2, max (max mL.space mR.space) 4⟩

/-- Repaired Algorithm 1 (`alg:ours`, `main.tex:800–831`): decides `D_{ij}(w)` for `w > 0` and
returns an explicit uniform valid empty `ExtRectAnnulus` of width `w` whenever `D_{ij}(w)` holds. -/
noncomputable def decideRectAnnulus (O : RectDecisionOracle)
    (pi : ℝ × ℝ) (jOpt : Option (ℝ × ℝ)) (w : ℝ) : TimeSpaceM (Option ExtRectAnnulus) :=
  if hw : 0 < w then
    have : Decidable (HeightFeasible pi jOpt w) := Classical.propDecidable _
    if hH : HeightFeasible pi jOpt w then
      let xMin : ℝ := xMinOf pi jOpt
      let xMax : ℝ := xMaxOf pi jOpt
      let mTop := querySlab O xMin xMax (pi.2 - w) pi.2
      let sTop := mTop.ret
      let mBot := queryBotSlab O xMin xMax jOpt w
      let sBot := mBot.ret
      let xL0 : WithBot ℝ := max sTop.xL sBot.xL
      let xR0 : WithTop ℝ := min sTop.xR sBot.xR
      let hasMid : Bool := sTop.hasMid || sBot.hasMid
      let hasMin : Bool := sTop.hasMin || sBot.hasMin
      let hasMax : Bool := sTop.hasMax || sBot.hasMax
      if hasMid then
        ⟨none, mTop.time + mBot.time + 2, max (max mTop.space mBot.space) 4⟩
      else if xMin < xMax then
        let xL : WithBot ℝ := if hasMin then (xMin : WithBot ℝ) else xL0
        let xR : WithTop ℝ := if hasMax then (xMax : WithTop ℝ) else xR0
        let mTry := tryBounds O pi jOpt xMin xMax w hw hH xL xR
        ⟨mTry.ret, mTop.time + mBot.time + mTry.time + 3,
          max (max mTop.space mBot.space) (max mTry.space 4)⟩
      else if !hasMin then
        let mTry := tryBounds O pi jOpt xMin xMax w hw hH xL0 xR0
        ⟨mTry.ret, mTop.time + mBot.time + mTry.time + 3,
          max (max mTop.space mBot.space) (max mTry.space 4)⟩
      else
        let mTry1 := tryBounds O pi jOpt xMin xMax w hw hH (xMin : WithBot ℝ) xR0
        match mTry1.ret with
        | some A =>
          ⟨some A, mTop.time + mBot.time + mTry1.time + 4,
            max (max mTop.space mBot.space) (max mTry1.space 4)⟩
        | none =>
          let mTry2 := tryBounds O pi jOpt xMin xMax w hw hH xL0 (xMax : WithTop ℝ)
          ⟨mTry2.ret, mTop.time + mBot.time + mTry1.time + mTry2.time + 4,
            max (max mTop.space mBot.space) (max (max mTry1.space mTry2.space) 4)⟩
    else
      ⟨none, 1, 1⟩
  else
    ⟨none, 1, 1⟩

/-! ### Correctness and complexity proofs for `decideRectAnnulus` (`lem:correct-alg1`) -/

private theorem querySlab_spec {O : RectDecisionOracle} {P : Finset (ℝ × ℝ)} {S : Set ℝ}
    (hO : O.WF P S) {xMin xMax : ℝ} (hxLe : xMin ≤ xMax) (y1 y2 : ℝ) :
    let s := (querySlab O xMin xMax y1 y2).ret
    (s.xL = ⊥ ∨ ∃ q ∈ P, y1 < q.2 ∧ q.2 < y2 ∧ q.1 < xMin ∧ s.xL = (q.1 : WithBot ℝ)) ∧
    (∀ q ∈ P, y1 < q.2 → q.2 < y2 → q.1 < xMin → (q.1 : WithBot ℝ) ≤ s.xL) ∧
    (s.xR = ⊤ ∨ ∃ q ∈ P, y1 < q.2 ∧ q.2 < y2 ∧ xMax < q.1 ∧ s.xR = (q.1 : WithTop ℝ)) ∧
    (∀ q ∈ P, y1 < q.2 → q.2 < y2 → xMax < q.1 → s.xR ≤ (q.1 : WithTop ℝ)) ∧
    (s.hasMid = true ↔ ∃ q ∈ P, y1 < q.2 ∧ q.2 < y2 ∧ xMin < q.1 ∧ q.1 < xMax) ∧
    (s.hasMin = true ↔ ∃ q ∈ P, y1 < q.2 ∧ q.2 < y2 ∧ q.1 = xMin) ∧
    (s.hasMid = false → (s.hasMax = true ↔ ∃ q ∈ P, y1 < q.2 ∧ q.2 < y2 ∧ q.1 = xMax)) ∧
    (querySlab O xMin xMax y1 y2).time ≤ 4 * O.timeBound + 4 ∧
    (querySlab O xMin xMax y1 y2).space ≤ max O.spaceBound 4 := by
  have hDL := hO.dragLeft_spec xMin true y1 y2 true
  have hDR := hO.dragRight_spec xMax true y1 y2 true
  have hAtMin := hO.dragRight_spec xMin false y1 y2 true
  have hL1 : (match (O.dragLeft xMin true y1 y2 true).ret with
        | some q => (q.1 : WithBot ℝ) | none => ⊥) = ⊥ ∨
      ∃ q ∈ P, y1 < q.2 ∧ q.2 < y2 ∧ q.1 < xMin ∧
        (match (O.dragLeft xMin true y1 y2 true).ret with
          | some q => (q.1 : WithBot ℝ) | none => ⊥) = (q.1 : WithBot ℝ) := by
    cases h : (O.dragLeft xMin true y1 y2 true).ret with
    | none => exact Or.inl rfl
    | some q =>
      obtain ⟨hqP, hqx, hqy, _⟩ := hDL.1 q h
      simp only [SegDragStruct.satisfiesXLeft_true,
        SegDragStruct.satisfiesYRange_true_iff]
        at hqx hqy
      exact Or.inr ⟨q, hqP, hqy.1, hqy.2, hqx, rfl⟩
  have hL2 : ∀ q ∈ P, y1 < q.2 → q.2 < y2 → q.1 < xMin →
      (q.1 : WithBot ℝ) ≤ (match (O.dragLeft xMin true y1 y2 true).ret with
        | some r => (r.1 : WithBot ℝ) | none => ⊥) := by
    intro q hqP hy1 hy2 hqx
    cases h : (O.dragLeft xMin true y1 y2 true).ret with
    | none =>
      exfalso
      exact hDL.2.mp h q hqP (by simp [hqx])
        (by simp [SegDragStruct.satisfiesYRange_true_iff,
          hy1, hy2])
    | some r =>
      have hmax := (hDL.1 r h).2.2.2 q hqP (by simp [hqx])
        (by simp [SegDragStruct.satisfiesYRange_true_iff,
          hy1, hy2])
      exact WithBot.coe_le_coe.mpr hmax
  have hR1 : (match (O.dragRight xMax true y1 y2 true).ret with
        | some q => (q.1 : WithTop ℝ) | none => ⊤) = ⊤ ∨
      ∃ q ∈ P, y1 < q.2 ∧ q.2 < y2 ∧ xMax < q.1 ∧
        (match (O.dragRight xMax true y1 y2 true).ret with
          | some q => (q.1 : WithTop ℝ) | none => ⊤) = (q.1 : WithTop ℝ) := by
    cases h : (O.dragRight xMax true y1 y2 true).ret with
    | none => exact Or.inl rfl
    | some q =>
      obtain ⟨hqP, hqx, hqy, _⟩ := hDR.1 q h
      simp only [SegDragStruct.satisfiesXRight_true,
        SegDragStruct.satisfiesYRange_true_iff]
        at hqx hqy
      exact Or.inr ⟨q, hqP, hqy.1, hqy.2, hqx, rfl⟩
  have hR2 : ∀ q ∈ P, y1 < q.2 → q.2 < y2 → xMax < q.1 →
      (match (O.dragRight xMax true y1 y2 true).ret with
        | some r => (r.1 : WithTop ℝ) | none => ⊤) ≤ (q.1 : WithTop ℝ) := by
    intro q hqP hy1 hy2 hqx
    cases h : (O.dragRight xMax true y1 y2 true).ret with
    | none =>
      exfalso
      exact hDR.2.mp h q hqP (by simp [hqx])
        (by simp [SegDragStruct.satisfiesYRange_true_iff,
          hy1, hy2])
    | some r =>
      have hmin := (hDR.1 r h).2.2.2 q hqP (by simp [hqx])
        (by simp [SegDragStruct.satisfiesYRange_true_iff,
          hy1, hy2])
      exact WithTop.coe_le_coe.mpr hmin
  have hMinIff : (match (O.dragRight xMin false y1 y2 true).ret with
        | some q => decide (q.1 = xMin) | none => false) = true ↔
      ∃ q ∈ P, y1 < q.2 ∧ q.2 < y2 ∧ q.1 = xMin := by
    constructor
    · intro h
      cases hq : (O.dragRight xMin false y1 y2 true).ret with
      | none => simp [hq] at h
      | some q =>
        simp only [hq, decide_eq_true_eq] at h
        obtain ⟨hqP, _, hqy, _⟩ := hAtMin.1 q hq
        simp only [SegDragStruct.satisfiesYRange_true_iff] at hqy
        exact ⟨q, hqP, hqy.1, hqy.2, h⟩
    · rintro ⟨q, hqP, hy1, hy2, hqx⟩
      cases hr : (O.dragRight xMin false y1 y2 true).ret with
      | none =>
        exfalso
        exact hAtMin.2.mp hr q hqP
          (by simp [hqx])
          (by simp [SegDragStruct.satisfiesYRange_true_iff,
            hy1, hy2])
      | some r =>
        obtain ⟨_, hrx, _, hrMin⟩ := hAtMin.1 r hr
        simp only [SegDragStruct.satisfiesXRight_false] at hrx
        have hle := hrMin q hqP (by simp [hqx])
          (by simp [SegDragStruct.satisfiesYRange_true_iff,
            hy1, hy2])
        simp only [decide_eq_true_eq]
        linarith
  have ht1 := hO.dragLeft_time xMin true y1 y2 true
  have ht2 := hO.dragRight_time xMax true y1 y2 true
  have ht3 := hO.dragRight_time xMin false y1 y2 true
  have hs1 := hO.dragLeft_space xMin true y1 y2 true
  have hs2 := hO.dragRight_space xMax true y1 y2 true
  have hs3 := hO.dragRight_space xMin false y1 y2 true
  unfold querySlab
  by_cases hlt : xMin < xMax
  · simp only [hlt, ↓reduceIte]
    have hMid := hO.dragRight_spec xMin true y1 y2 true
    have ht4 := hO.dragRight_time xMin true y1 y2 true
    have hs4 := hO.dragRight_space xMin true y1 y2 true
    have hMidIff : (match (O.dragRight xMin true y1 y2 true).ret with
          | some q => decide (q.1 < xMax) | none => false) = true ↔
        ∃ q ∈ P, y1 < q.2 ∧ q.2 < y2 ∧ xMin < q.1 ∧ q.1 < xMax := by
      constructor
      · intro h
        cases hq : (O.dragRight xMin true y1 y2 true).ret with
        | none => simp [hq] at h
        | some q =>
          simp only [hq, decide_eq_true_eq] at h
          obtain ⟨hqP, hqx, hqy, _⟩ := hMid.1 q hq
          simp only [SegDragStruct.satisfiesXRight_true,
            SegDragStruct.satisfiesYRange_true_iff] at hqx hqy
          exact ⟨q, hqP, hqy.1, hqy.2, hqx, h⟩
      · rintro ⟨q, hqP, hy1, hy2, hx1, hx2⟩
        cases hr : (O.dragRight xMin true y1 y2 true).ret with
        | none =>
          exfalso
          exact hMid.2.mp hr q hqP (by simp [hx1])
            (by simp [SegDragStruct.satisfiesYRange_true_iff,
              hy1, hy2])
        | some r =>
          have hle := (hMid.1 r hr).2.2.2 q hqP (by simp [hx1])
            (by simp [SegDragStruct.satisfiesYRange_true_iff,
              hy1, hy2])
          simp only [decide_eq_true_eq]
          linarith
    have hMaxIff : (match (O.dragRight xMin true y1 y2 true).ret with
          | some q => decide (q.1 < xMax) | none => false) = false →
        ((match (O.dragRight xMin true y1 y2 true).ret with
          | some q => decide (q.1 = xMax) | none => false) = true ↔
          ∃ q ∈ P, y1 < q.2 ∧ q.2 < y2 ∧ q.1 = xMax) := by
      intro hNoMid
      constructor
      · intro h
        cases hq : (O.dragRight xMin true y1 y2 true).ret with
        | none => simp [hq] at h
        | some q =>
          simp only [hq, decide_eq_true_eq] at h
          obtain ⟨hqP, _, hqy, _⟩ := hMid.1 q hq
          simp only [SegDragStruct.satisfiesYRange_true_iff] at hqy
          exact ⟨q, hqP, hqy.1, hqy.2, h⟩
      · rintro ⟨q, hqP, hy1, hy2, hqx⟩
        cases hr : (O.dragRight xMin true y1 y2 true).ret with
        | none =>
          exfalso
          exact hMid.2.mp hr q hqP
            (by simp [hqx, hlt])
            (by simp [SegDragStruct.satisfiesYRange_true_iff,
              hy1, hy2])
        | some r =>
          simp only [hr, decide_eq_false_iff_not, not_lt] at hNoMid
          have hle := (hMid.1 r hr).2.2.2 q hqP
            (by simp [hqx, hlt])
            (by simp [SegDragStruct.satisfiesYRange_true_iff,
              hy1, hy2])
          simp only [decide_eq_true_eq]
          linarith
    exact ⟨hL1, hL2, hR1, hR2, hMidIff, hMinIff, hMaxIff, by omega, by omega⟩
  · have hEq : xMin = xMax := le_antisymm hxLe (not_lt.mp hlt)
    simp only [hlt, ↓reduceIte]
    refine ⟨hL1, hL2, hR1, hR2, ?_, hMinIff, ?_, by omega, by omega⟩
    · constructor
      · intro h; simp at h
      · rintro ⟨_, _, _, _, h1, h2⟩; linarith
    · intro _; rw [← hEq]; exact hMinIff

private theorem tryBounds_spec {O : RectDecisionOracle} {P : Finset (ℝ × ℝ)}
    {pi : ℝ × ℝ} (hpi : pi ∈ P) {jOpt : Option (ℝ × ℝ)}
    (hO : O.WF P (stripXSet P pi jOpt))
    {w : ℝ} (hw : 0 < w)
    (hH : HeightFeasible pi jOpt w)
    {xL : WithBot ℝ} {xR : WithTop ℝ}
    (hxLle : xL ≤ (xMinOf pi jOpt : WithBot ℝ))
    (hxMaxLe : (xMaxOf pi jOpt : WithTop ℝ) ≤ xR) :
    let xMin : ℝ := xMinOf pi jOpt
    let xMax : ℝ := xMaxOf pi jOpt
    let m := tryBounds O pi jOpt xMin xMax w hw hH xL xR
    (∀ A : ExtRectAnnulus, m.ret = some A →
      A.IsUniform ∧ A.width = w ∧ OuterTopBottom A.outer pi jOpt ∧
      xL ≤ A.outer.left ∧ A.outer.right ≤ xR ∧ A.IsValid P ∧
      (∀ p ∈ P, p ∈ A.outer.openSet →
        A.inner.left ≤ (p.1 : WithBot ℝ) ∧ (p.1 : WithTop ℝ) ≤ A.inner.right)) ∧
    (∀ B : ExtRectAnnulus, B.IsValidEmpty P → B.IsUniform → B.width = w →
      OuterTopBottom B.outer pi jOpt → xL ≤ B.outer.left → B.outer.right ≤ xR →
      m.ret.isSome) ∧
    m.time ≤ 3 * O.timeBound + 3 ∧
    m.space ≤ max O.spaceBound 4 := by
  intro xMin xMax m
  have hxMinMax : xMin ≤ xMax := by
    cases jOpt with
    | none => exact le_rfl
    | some pj => exact le_trans (min_le_left _ _) (le_max_left _ _)
  have hLspec :
      (∀ L, (O.leftmostValidLeft xL xMin w).ret = some L →
        xL ≤ L ∧ L ≤ (xMin : WithBot ℝ) ∧
        (∀ lv : ℝ, L = (lv : WithBot ℝ) →
          (∀ x ∈ stripXSet P pi jOpt, ¬(lv < x ∧ x < lv + w)) ∧
          (∀ lv' : ℝ, xL ≤ (lv' : WithBot ℝ) → lv' < lv →
            ∃ x ∈ stripXSet P pi jOpt, lv' < x ∧ x < lv' + w))) ∧
      ((O.leftmostValidLeft xL xMin w).ret = none →
        ∀ L : WithBot ℝ, xL ≤ L → L ≤ (xMin : WithBot ℝ) →
          ∃ lv : ℝ, L = (lv : WithBot ℝ) ∧ ∃ x ∈ stripXSet P pi jOpt, lv < x ∧ x < lv + w) := by
    cases hxL : xL with
    | bot =>
      have hbot := hO.leftmost_bot xMin w
      refine ⟨fun L hL => ?_, fun hnone => by simp [hbot] at hnone⟩
      rw [hbot, Option.some.injEq] at hL; subst hL
      exact ⟨bot_le, bot_le, fun _ h => absurd h WithBot.bot_ne_coe⟩
    | coe a =>
      have haLe : a ≤ xMin := WithBot.coe_le_coe.mp (hxL ▸ hxLle)
      have hs := hO.leftmost_finite hw haLe
      refine ⟨fun L hL => ?_, fun hnone L hLe1 hLe2 => ?_⟩
      · cases L with
        | bot => exact absurd hL hs.2.1
        | coe lv =>
          obtain ⟨h1, h2, h3, h4⟩ := hs.1 lv hL
          exact ⟨WithBot.coe_le_coe.mpr h1, WithBot.coe_le_coe.mpr h2, fun lv' hEq => by
            cases WithBot.coe_inj.mp hEq
            exact ⟨h3, fun lv'' h1' h2' => h4 lv'' (WithBot.coe_le_coe.mp h1') h2'⟩⟩
      · cases L with
        | bot => exact absurd hLe1 (not_le_of_gt (WithBot.bot_lt_coe a))
        | coe lv =>
          exact ⟨lv, rfl, hs.2.2.mp hnone lv (WithBot.coe_le_coe.mp hLe1)
            (WithBot.coe_le_coe.mp hLe2)⟩
  have hRspec :
      (∀ R, (O.rightmostValidRight xMax xR w).ret = some R →
        (xMax : WithTop ℝ) ≤ R ∧ R ≤ xR ∧
        (∀ rv : ℝ, R = (rv : WithTop ℝ) →
          (∀ x ∈ stripXSet P pi jOpt, ¬(rv - w < x ∧ x < rv)) ∧
          (∀ rv' : ℝ, rv < rv' → (rv' : WithTop ℝ) ≤ xR →
            ∃ x ∈ stripXSet P pi jOpt, rv' - w < x ∧ x < rv'))) ∧
      ((O.rightmostValidRight xMax xR w).ret = none →
        ∀ R : WithTop ℝ, (xMax : WithTop ℝ) ≤ R → R ≤ xR →
          ∃ rv : ℝ, R = (rv : WithTop ℝ) ∧ ∃ x ∈ stripXSet P pi jOpt, rv - w < x ∧ x < rv) := by
    cases hxR : xR with
    | top =>
      have htop := hO.rightmost_top xMax w
      refine ⟨fun R hR => ?_, fun hnone => by simp [htop] at hnone⟩
      rw [htop, Option.some.injEq] at hR; subst hR
      exact ⟨le_top, le_top, fun _ h => absurd h WithTop.top_ne_coe⟩
    | coe b =>
      have hbLe : xMax ≤ b := WithTop.coe_le_coe.mp (hxR ▸ hxMaxLe)
      have hs := hO.rightmost_finite hw hbLe
      refine ⟨fun R hR => ?_, fun hnone R hLe1 hLe2 => ?_⟩
      · cases R with
        | top => exact absurd hR hs.2.1
        | coe rv =>
          obtain ⟨h1, h2, h3, h4⟩ := hs.1 rv hR
          exact ⟨WithTop.coe_le_coe.mpr h1, WithTop.coe_le_coe.mpr h2, fun rv' hEq => by
            cases WithTop.coe_inj.mp hEq
            exact ⟨h3, fun rv'' h1' h2' => h4 rv'' h1' (WithTop.coe_le_coe.mp h2')⟩⟩
      · cases R with
        | top => exact absurd hLe2 (not_le_of_gt (WithTop.coe_lt_top b))
        | coe rv =>
          exact ⟨rv, rfl, hs.2.2.mp hnone rv (WithTop.coe_le_coe.mp hLe1)
            (WithTop.coe_le_coe.mp hLe2)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Soundness
    intro A hA
    unfold m tryBounds at hA
    cases hL : (O.leftmostValidLeft xL xMin w).ret with
    | none => simp [hL] at hA
    | some L =>
      cases hR : (O.rightmostValidRight xMax xR w).ret with
      | none => simp [hL, hR] at hA
      | some R =>
        simp only [hL, hR] at hA
        split_ifs at hA with hLR
        · set xLo := xLoOf O.xFloor L w
          set yLo := yLoOf O.yFloor jOpt w
          cases hIn : (O.dragRight xLo false yLo (pi.2 - w) false).ret with
          | none => simp [hIn] at hA
          | some q =>
            simp only [hIn] at hA
            split_ifs at hA with hqR
            · simp only [Option.some.injEq] at hA
              subst hA
              obtain ⟨hW, hUnif⟩ := mkUniformRectAnnulus_width_uniform L R pi jOpt w hw hLR hH
              obtain ⟨hxLL, hLxMin, hLno⟩ := hLspec.1 L hL
              obtain ⟨hxMaxR, hRxR, hRno⟩ := hRspec.1 R hR
              obtain ⟨hqP, hqxLo, hqyLo, _⟩ :=
                (hO.dragRight_spec xLo false yLo (pi.2 - w) false).1 q hIn
              simp only [SegDragStruct.satisfiesXRight_false,
                SegDragStruct.satisfiesYRange_false_iff] at hqxLo hqyLo
              have hTB :
                  OuterTopBottom (mkUniformRectAnnulus L R pi jOpt w hw hLR hH).outer pi jOpt := by
                cases jOpt with
                | none =>
                  refine ⟨⟨rfl, hLxMin, hxMaxR⟩, rfl⟩
                | some pj =>
                  refine ⟨⟨rfl, le_trans hLxMin (WithBot.coe_le_coe.mpr (min_le_left _ _)),
                    le_trans (WithTop.coe_le_coe.mpr (le_max_left _ _)) hxMaxR⟩,
                    ⟨rfl, le_trans hLxMin (WithBot.coe_le_coe.mpr (min_le_right _ _)),
                    le_trans (WithTop.coe_le_coe.mpr (le_max_right _ _)) hxMaxR⟩⟩
              have hqIn : q ∈ (mkUniformRectAnnulus L R pi jOpt w hw hLR hH).inner.closedSet := by
                refine ⟨?_, hqR, ?_, WithTop.coe_le_coe.mpr hqyLo.2⟩
                · cases L with
                  | bot => exact bot_le
                  | coe lv => exact WithBot.coe_le_coe.mpr hqxLo
                · cases jOpt with
                  | none => exact bot_le
                  | some pj => exact WithBot.coe_le_coe.mpr hqyLo.1
              have hpiOut :
                  pi ∉ (mkUniformRectAnnulus L R pi jOpt w hw hLR hH).inner.closedSet := by
                intro hIn'
                have hle := WithTop.coe_le_coe.mp hIn'.2.2.2
                linarith
              refine ⟨hUnif, hW, hTB, hxLL, hRxR, ⟨⟨q, hqP, hqIn⟩, ⟨pi, hpi, hpiOut⟩⟩, ?_⟩
              intro p hpP hpOpen
              have hpS : p.1 ∈ stripXSet P pi jOpt := by
                refine ⟨p, hpP, rfl, ?_, WithTop.coe_lt_coe.mp hpOpen.2.2.2⟩
                cases jOpt with
                | none => trivial
                | some pj => exact WithBot.coe_lt_coe.mp hpOpen.2.2.1
              constructor
              · have hLcase : L = ⊥ ∨ ∃ lv : ℝ, L = (lv : WithBot ℝ) := by
                  cases L with
                  | bot => exact Or.inl rfl
                  | coe lv => exact Or.inr ⟨lv, rfl⟩
                rcases hLcase with hLo | ⟨lv, hLo⟩
                · change L.map (· + w) ≤ (p.1 : WithBot ℝ)
                  rw [hLo]; exact bot_le
                · have hlvLt : lv < p.1 := WithBot.coe_lt_coe.mp (hLo ▸ hpOpen.1)
                  change L.map (· + w) ≤ (p.1 : WithBot ℝ)
                  rw [hLo, WithBot.map_coe]
                  apply WithBot.coe_le_coe.mpr
                  by_contra hlt; push Not at hlt
                  exact (hLno lv hLo).1 p.1 hpS ⟨hlvLt, hlt⟩
              · have hRcase : R = ⊤ ∨ ∃ rv : ℝ, R = (rv : WithTop ℝ) := by
                  cases R with
                  | top => exact Or.inl rfl
                  | coe rv => exact Or.inr ⟨rv, rfl⟩
                rcases hRcase with hRo | ⟨rv, hRo⟩
                · change (p.1 : WithTop ℝ) ≤ R.map (· - w)
                  rw [hRo]; exact le_top
                · have hrvGt : p.1 < rv := WithTop.coe_lt_coe.mp (hRo ▸ hpOpen.2.1)
                  change (p.1 : WithTop ℝ) ≤ R.map (· - w)
                  rw [hRo, WithTop.map_coe]
                  apply WithTop.coe_le_coe.mpr
                  by_contra hlt; push Not at hlt
                  exact (hRno rv hRo).1 p.1 hpS ⟨hlt, hrvGt⟩
  · -- Completeness
    intro B hBVE hBUnif hBW hBTB hxLB hBRx
    have hBLle : B.outer.left ≤ (xMin : WithBot ℝ) := by
      cases jOpt with
      | none => exact hBTB.1.2.1
      | some pj =>
        cases h : B.outer.left with
        | bot => exact bot_le
        | coe lb =>
          have h1 : lb ≤ pi.1 := WithBot.coe_le_coe.mp (h ▸ hBTB.1.2.1)
          have h2 : lb ≤ pj.1 := WithBot.coe_le_coe.mp (h ▸ hBTB.2.2.1)
          exact WithBot.coe_le_coe.mpr (le_min h1 h2)
    have hxMaxBR : (xMax : WithTop ℝ) ≤ B.outer.right := by
      cases jOpt with
      | none => exact hBTB.1.2.2
      | some pj =>
        cases h : B.outer.right with
        | top => exact le_top
        | coe rb =>
          have h1 : pi.1 ≤ rb := WithTop.coe_le_coe.mp (h ▸ hBTB.1.2.2)
          have h2 : pj.1 ≤ rb := WithTop.coe_le_coe.mp (h ▸ hBTB.2.2.2)
          exact WithTop.coe_le_coe.mpr (max_le h1 h2)
    have hBNoLeft : ∀ lb : ℝ, B.outer.left = (lb : WithBot ℝ) →
        ∀ x ∈ stripXSet P pi jOpt, ¬(lb < x ∧ x < lb + w) := by
      intro lb hLb x ⟨p, hpP, hpx, hpB, hpT⟩ ⟨h1, h2⟩
      subst hpx
      have hIL : B.inner.left = ((lb + w : ℝ) : WithBot ℝ) := by
        rw [hBUnif.1, hBW, hLb]; rfl
      have hpR : (p.1 : WithTop ℝ) < B.outer.right := by
        cases hRb : B.outer.right with
        | top => exact WithTop.coe_lt_top p.1
        | coe rb =>
          have hIR : B.inner.right = ((rb - w : ℝ) : WithTop ℝ) := by
            rw [hBUnif.2.1, hBW, hRb]; rfl
          have hle := B.inner.left_le_right (lb + w) (rb - w) hIL hIR
          exact WithTop.coe_lt_coe.mpr (by linarith)
      have hpOpen : p ∈ B.outer.openSet := by
        refine ⟨hLb ▸ WithBot.coe_lt_coe.mpr h1, hpR, ?_, hBTB.1.1 ▸ WithTop.coe_lt_coe.mpr hpT⟩
        cases jOpt with
        | none => rw [hBTB.2]; exact WithBot.bot_lt_coe p.2
        | some pj => rw [hBTB.2.1]; exact WithBot.coe_lt_coe.mpr hpB
      have hpIn := hBVE.1 p hpP hpOpen
      have hle := WithBot.coe_le_coe.mp (hIL ▸ hpIn.1)
      linarith
    have hBNoRight : ∀ rb : ℝ, B.outer.right = (rb : WithTop ℝ) →
        ∀ x ∈ stripXSet P pi jOpt, ¬(rb - w < x ∧ x < rb) := by
      intro rb hRb x ⟨p, hpP, hpx, hpB, hpT⟩ ⟨h1, h2⟩
      subst hpx
      have hIR : B.inner.right = ((rb - w : ℝ) : WithTop ℝ) := by
        rw [hBUnif.2.1, hBW, hRb]; rfl
      have hpL : B.outer.left < (p.1 : WithBot ℝ) := by
        cases hLb : B.outer.left with
        | bot => exact WithBot.bot_lt_coe p.1
        | coe lb =>
          have hIL : B.inner.left = ((lb + w : ℝ) : WithBot ℝ) := by
            rw [hBUnif.1, hBW, hLb]; rfl
          have hle := B.inner.left_le_right (lb + w) (rb - w) hIL hIR
          exact WithBot.coe_lt_coe.mpr (by linarith)
      have hpOpen : p ∈ B.outer.openSet := by
        refine ⟨hpL, hRb ▸ WithTop.coe_lt_coe.mpr h2, ?_, hBTB.1.1 ▸ WithTop.coe_lt_coe.mpr hpT⟩
        cases jOpt with
        | none => rw [hBTB.2]; exact WithBot.bot_lt_coe p.2
        | some pj => rw [hBTB.2.1]; exact WithBot.coe_lt_coe.mpr hpB
      have hpIn := hBVE.1 p hpP hpOpen
      have hle := WithTop.coe_le_coe.mp (hIR ▸ hpIn.2.1)
      linarith
    -- leftmostValidLeft succeeds with L ≤ B.outer.left
    have hLsome : ∃ L, (O.leftmostValidLeft xL xMin w).ret = some L ∧ L ≤ B.outer.left := by
      cases hL : (O.leftmostValidLeft xL xMin w).ret with
      | none =>
        obtain ⟨lb, hLb, x, hx, h1, h2⟩ := hLspec.2 hL B.outer.left hxLB hBLle
        exact absurd ⟨h1, h2⟩ (hBNoLeft lb hLb x hx)
      | some L =>
        refine ⟨L, rfl, ?_⟩
        cases hLo : L with
        | bot => exact bot_le
        | coe lv =>
          cases hLb : B.outer.left with
          | bot =>
            have hxBot : xL = ⊥ := le_bot_iff.mp (hLb ▸ hxLB)
            have := hO.leftmost_bot xMin w
            rw [hxBot] at hL; rw [this] at hL; cases hL; cases hLo
          | coe lb =>
            apply WithBot.coe_le_coe.mpr
            by_contra hlt; push Not at hlt
            obtain ⟨x, hx, h1, h2⟩ := (hLspec.1 L hL).2.2 lv hLo |>.2 lb (hLb ▸ hxLB) hlt
            exact hBNoLeft lb hLb x hx ⟨h1, h2⟩
    -- rightmostValidRight succeeds with B.outer.right ≤ R
    have hRsome : ∃ R, (O.rightmostValidRight xMax xR w).ret = some R ∧ B.outer.right ≤ R := by
      cases hR : (O.rightmostValidRight xMax xR w).ret with
      | none =>
        obtain ⟨rb, hRb, x, hx, h1, h2⟩ := hRspec.2 hR B.outer.right hxMaxBR hBRx
        exact absurd ⟨h1, h2⟩ (hBNoRight rb hRb x hx)
      | some R =>
        refine ⟨R, rfl, ?_⟩
        cases hRo : R with
        | top => exact le_top
        | coe rv =>
          cases hRb : B.outer.right with
          | top =>
            have hxTop : xR = ⊤ := top_le_iff.mp (hRb ▸ hBRx)
            have := hO.rightmost_top xMax w
            rw [hxTop] at hR; rw [this] at hR; cases hR; cases hRo
          | coe rb =>
            apply WithTop.coe_le_coe.mpr
            by_contra hlt; push Not at hlt
            obtain ⟨x, hx, h1, h2⟩ := (hRspec.1 R hR).2.2 rv hRo |>.2 rb hlt (hRb ▸ hBRx)
            exact hBNoRight rb hRb x hx ⟨h1, h2⟩
    obtain ⟨L, hL, hLLb⟩ := hLsome
    obtain ⟨R, hR, hRbR⟩ := hRsome
    have hLR : ∀ lv rv : ℝ, L = (lv : WithBot ℝ) → R = (rv : WithTop ℝ) → lv + 2 * w ≤ rv := by
      intro lv rv hLo hRo
      cases hLb : B.outer.left with
      | bot => exact absurd (hLo ▸ hLb ▸ hLLb) (not_le_of_gt (WithBot.bot_lt_coe lv))
      | coe lb =>
        cases hRb : B.outer.right with
        | top => exact absurd (hRo ▸ hRb ▸ hRbR) (not_le_of_gt (WithTop.coe_lt_top rv))
        | coe rb =>
          have h1 : lv ≤ lb := WithBot.coe_le_coe.mp (hLo ▸ hLb ▸ hLLb)
          have h2 : rb ≤ rv := WithTop.coe_le_coe.mp (hRo ▸ hRb ▸ hRbR)
          have hIL : B.inner.left = ((lb + w : ℝ) : WithBot ℝ) := by
            rw [hBUnif.1, hBW, hLb]; rfl
          have hIR : B.inner.right = ((rb - w : ℝ) : WithTop ℝ) := by
            rw [hBUnif.2.1, hBW, hRb]; rfl
          have hle := B.inner.left_le_right (lb + w) (rb - w) hIL hIR
          linarith
    -- Inner nonemptiness succeeds because B.inner.closedSet ⊆ inner(L, R)
    obtain ⟨r, hrP, hrIn⟩ := hBVE.2.1
    have hrxLo : xLoOf O.xFloor L w ≤ r.1 := by
      cases hLo : L with
      | bot => exact le_of_lt (hO.xFloor_lt r hrP)
      | coe lv =>
        cases hLb : B.outer.left with
        | bot => exact absurd (hLo ▸ hLb ▸ hLLb) (not_le_of_gt (WithBot.bot_lt_coe lv))
        | coe lb =>
          have h1 : lv ≤ lb := WithBot.coe_le_coe.mp (hLo ▸ hLb ▸ hLLb)
          have hIL : B.inner.left = ((lb + w : ℝ) : WithBot ℝ) := by
            rw [hBUnif.1, hBW, hLb]; rfl
          have h2 : lb + w ≤ r.1 := WithBot.coe_le_coe.mp (hIL ▸ hrIn.1)
          change lv + w ≤ r.1; linarith
    have hryLo : yLoOf O.yFloor jOpt w ≤ r.2 ∧ r.2 ≤ pi.2 - w := by
      have hIT : B.inner.top = ((pi.2 - w : ℝ) : WithTop ℝ) := by
        rw [hBUnif.2.2.2, hBW, hBTB.1.1]; rfl
      refine ⟨?_, WithTop.coe_le_coe.mp (hIT ▸ hrIn.2.2.2)⟩
      cases jOpt with
      | none => exact le_of_lt (hO.yFloor_lt r hrP)
      | some pj =>
        have hIB : B.inner.bottom = ((pj.2 + w : ℝ) : WithBot ℝ) := by
          rw [hBUnif.2.2.1, hBW, hBTB.2.1]; rfl
        exact WithBot.coe_le_coe.mp (hIB ▸ hrIn.2.2.1)
    have hrR : (r.1 : WithTop ℝ) ≤ R.map (· - w) := by
      cases hRo : R with
      | top => exact le_top
      | coe rv =>
        cases hRb : B.outer.right with
        | top => exact absurd (hRo ▸ hRb ▸ hRbR) (not_le_of_gt (WithTop.coe_lt_top rv))
        | coe rb =>
          have h1 : rb ≤ rv := WithTop.coe_le_coe.mp (hRo ▸ hRb ▸ hRbR)
          have hIR : B.inner.right = ((rb - w : ℝ) : WithTop ℝ) := by
            rw [hBUnif.2.1, hBW, hRb]; rfl
          have h2 : r.1 ≤ rb - w := WithTop.coe_le_coe.mp (hIR ▸ hrIn.2.1)
          rw [WithTop.map_coe]; exact WithTop.coe_le_coe.mpr (by linarith)
    set xLo := xLoOf O.xFloor L w
    set yLo := yLoOf O.yFloor jOpt w
    have hDR := hO.dragRight_spec xLo false yLo (pi.2 - w) false
    dsimp only [m, tryBounds]
    rw [hL, hR]
    dsimp only
    split_ifs with hLR'
    swap
    · exact absurd hLR hLR'
    cases hIn : (O.dragRight xLo false yLo (pi.2 - w) false).ret with
    | none =>
      exfalso
      exact hDR.2.mp hIn r hrP (by simp [hrxLo])
        (by simp [SegDragStruct.satisfiesYRange_false_iff,
          hryLo])
    | some q =>
      have hqLeR : q.1 ≤ r.1 := (hDR.1 q hIn).2.2.2 r hrP
        (by simp [hrxLo])
        (by simp [SegDragStruct.satisfiesYRange_false_iff,
          hryLo])
      have hqR : (q.1 : WithTop ℝ) ≤ R.map (· - w) :=
        le_trans (WithTop.coe_le_coe.mpr hqLeR) hrR
      simp [hqR]
  · -- Time bound
    dsimp only [m, tryBounds]
    have ht1 := hO.leftmost_time xL xMin w
    have ht2 := hO.rightmost_time xMax xR w
    cases hL : (O.leftmostValidLeft xL xMin w).ret with
    | none => dsimp only; omega
    | some L =>
      cases hR : (O.rightmostValidRight xMax xR w).ret with
      | none => dsimp only; omega
      | some R =>
        dsimp only; split_ifs
        · have ht3 := hO.dragRight_time (xLoOf O.xFloor L w) false
            (yLoOf O.yFloor jOpt w) (pi.2 - w) false
          dsimp only; omega
        · dsimp only; omega
  · -- Space bound
    dsimp only [m, tryBounds]
    have hs1 := hO.leftmost_space xL xMin w
    have hs2 := hO.rightmost_space xMax xR w
    cases hL : (O.leftmostValidLeft xL xMin w).ret with
    | none => dsimp only; omega
    | some L =>
      cases hR : (O.rightmostValidRight xMax xR w).ret with
      | none => dsimp only; omega
      | some R =>
        dsimp only; split_ifs
        · have hs3 := hO.dragRight_space (xLoOf O.xFloor L w) false
            (yLoOf O.yFloor jOpt w) (pi.2 - w) false
          dsimp only; omega
        · dsimp only; omega

/-- Lemma 2 (`lem:correct-alg1`, `main.tex:847–942`): for any well-formed query oracle `O` with
per-query time `T = O.timeBound` and extra space `O.spaceBound`, `decideRectAnnulus O pi jOpt w`
correctly decides `D_{ij}(w)` (`RectDecisionPred P pi jOpt w`) for any `w > 0`, returns an
explicit uniform valid empty `ExtRectAnnulus` of width `w` whenever `D_{ij}(w)` holds, and runs
in `O(T)` time (`≤ 14 * T + 25`) and `O(1)` extra space (`≤ max O.spaceBound 4`). -/
theorem lem_correct_alg1 {O : RectDecisionOracle} {P : Finset (ℝ × ℝ)}
    {pi : ℝ × ℝ} (hpi : pi ∈ P) {jOpt : Option (ℝ × ℝ)}
    (hO : O.WF P (stripXSet P pi jOpt)) {w : ℝ} (hw : 0 < w) :
    (∀ A : ExtRectAnnulus, (decideRectAnnulus O pi jOpt w).ret = some A →
      A.IsValidEmpty P ∧ A.IsUniform ∧ A.width = w ∧ OuterTopBottom A.outer pi jOpt) ∧
    ((decideRectAnnulus O pi jOpt w).ret.isSome ↔ RectDecisionPred P pi jOpt w) ∧
    (decideRectAnnulus O pi jOpt w).time ≤ 14 * O.timeBound + 25 ∧
    (decideRectAnnulus O pi jOpt w).space ≤ max O.spaceBound 4 := by
  unfold decideRectAnnulus
  simp only [hw, ↓reduceDIte]
  by_cases hH : HeightFeasible pi jOpt w
  · simp only [hH, ↓reduceDIte]
    set xMin : ℝ := xMinOf pi jOpt
    set xMax : ℝ := xMaxOf pi jOpt
    have hxLe : xMin ≤ xMax := by
      cases jOpt with
      | none => exact le_rfl
      | some pj => exact le_trans (min_le_left _ _) (le_max_left _ _)
    have hTop := querySlab_spec hO hxLe (pi.2 - w) pi.2
    set mTop := querySlab O xMin xMax (pi.2 - w) pi.2
    set sTop := mTop.ret
    set mBot := queryBotSlab O xMin xMax jOpt w
    set sBot := mBot.ret
    have hBot :
        (sBot.xL = ⊥ ∨ match jOpt with
          | some pj => ∃ q ∈ P, pj.2 < q.2 ∧ q.2 < pj.2 + w ∧ q.1 < xMin ∧
              sBot.xL = (q.1 : WithBot ℝ)
          | none => False) ∧
        (∀ q ∈ P, inBotSlab jOpt w q.2 → q.1 < xMin → (q.1 : WithBot ℝ) ≤ sBot.xL) ∧
        (sBot.xR = ⊤ ∨ match jOpt with
          | some pj => ∃ q ∈ P, pj.2 < q.2 ∧ q.2 < pj.2 + w ∧ xMax < q.1 ∧
              sBot.xR = (q.1 : WithTop ℝ)
          | none => False) ∧
        (∀ q ∈ P, inBotSlab jOpt w q.2 → xMax < q.1 → sBot.xR ≤ (q.1 : WithTop ℝ)) ∧
        (sBot.hasMid = true ↔ ∃ q ∈ P, inBotSlab jOpt w q.2 ∧ xMin < q.1 ∧ q.1 < xMax) ∧
        (sBot.hasMin = true ↔ ∃ q ∈ P, inBotSlab jOpt w q.2 ∧ q.1 = xMin) ∧
        (sBot.hasMid = false → (sBot.hasMax = true ↔ ∃ q ∈ P, inBotSlab jOpt w q.2 ∧ q.1 = xMax)) ∧
        mBot.time ≤ 4 * O.timeBound + 4 ∧
        mBot.space ≤ max O.spaceBound 4 := by
      cases jOpt with
      | none =>
        refine ⟨Or.inl rfl, fun _ _ h => False.elim h, Or.inl rfl, fun _ _ h => False.elim h,
          by simp [sBot, mBot, queryBotSlab, inBotSlab],
          by simp [sBot, mBot, queryBotSlab, inBotSlab],
          fun _ => by simp [sBot, mBot, queryBotSlab, inBotSlab],
          by dsimp [mBot, queryBotSlab]; omega, by dsimp [mBot, queryBotSlab]; omega⟩
      | some pj =>
        have hb := querySlab_spec hO hxLe pj.2 (pj.2 + w)
        refine ⟨hb.1, fun q hq ⟨h1, h2⟩ hx => hb.2.1 q hq h1 h2 hx,
          hb.2.2.1, fun q hq ⟨h1, h2⟩ hx => hb.2.2.2.1 q hq h1 h2 hx,
          ?_, ?_, ?_, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2⟩
        · change (querySlab O xMin xMax pj.2 (pj.2 + w)).ret.hasMid = true ↔ _
          rw [hb.2.2.2.2.1]; constructor
          · rintro ⟨q, hq, h1, h2, h3, h4⟩; exact ⟨q, hq, ⟨h1, h2⟩, h3, h4⟩
          · rintro ⟨q, hq, ⟨h1, h2⟩, h3, h4⟩; exact ⟨q, hq, h1, h2, h3, h4⟩
        · change (querySlab O xMin xMax pj.2 (pj.2 + w)).ret.hasMin = true ↔ _
          rw [hb.2.2.2.2.2.1]; constructor
          · rintro ⟨q, hq, h1, h2, h3⟩; exact ⟨q, hq, ⟨h1, h2⟩, h3⟩
          · rintro ⟨q, hq, ⟨h1, h2⟩, h3⟩; exact ⟨q, hq, h1, h2, h3⟩
        · intro hno
          change (querySlab O xMin xMax pj.2 (pj.2 + w)).ret.hasMax = true ↔ _
          rw [hb.2.2.2.2.2.2.1 hno]; constructor
          · rintro ⟨q, hq, h1, h2, h3⟩; exact ⟨q, hq, ⟨h1, h2⟩, h3⟩
          · rintro ⟨q, hq, ⟨h1, h2⟩, h3⟩; exact ⟨q, hq, h1, h2, h3⟩
    set xL0 : WithBot ℝ := max sTop.xL sBot.xL
    set xR0 : WithTop ℝ := min sTop.xR sBot.xR
    set hasMid : Bool := sTop.hasMid || sBot.hasMid
    set hasMin : Bool := sTop.hasMin || sBot.hasMin
    set hasMax : Bool := sTop.hasMax || sBot.hasMax
    -- Combined slab predicate
    let inSlab : ℝ × ℝ → Prop := fun q =>
      (pi.2 - w < q.2 ∧ q.2 < pi.2) ∨ inBotSlab jOpt w q.2
    have hxL0Lt : xL0 ≤ (xMin : WithBot ℝ) := by
      apply max_le
      · rcases hTop.1 with h | ⟨q, _, _, _, hq, hEq⟩
        · rw [h]; exact bot_le
        · rw [hEq]; exact WithBot.coe_le_coe.mpr (le_of_lt hq)
      · rcases hBot.1 with h | h
        · rw [h]; exact bot_le
        · cases jOpt with
          | none => exact False.elim h
          | some pj =>
            obtain ⟨q, _, _, _, hq, hEq⟩ := h
            rw [hEq]; exact WithBot.coe_le_coe.mpr (le_of_lt hq)
    have hxR0Gt : (xMax : WithTop ℝ) ≤ xR0 := by
      apply le_min
      · rcases hTop.2.2.1 with h | ⟨q, _, _, _, hq, hEq⟩
        · rw [h]; exact le_top
        · rw [hEq]; exact WithTop.coe_le_coe.mpr (le_of_lt hq)
      · rcases hBot.2.2.1 with h | h
        · rw [h]; exact le_top
        · cases jOpt with
          | none => exact False.elim h
          | some pj =>
            obtain ⟨q, _, _, _, hq, hEq⟩ := h
            rw [hEq]; exact WithTop.coe_le_coe.mpr (le_of_lt hq)
    -- Every slab point outside B.inner must lie outside (B.outer.left, B.outer.right)
    have hSlabAvoid : ∀ B : ExtRectAnnulus, B.IsValidEmpty P → B.IsUniform → B.width = w →
        OuterTopBottom B.outer pi jOpt →
        ∀ q ∈ P, inSlab q →
          (q.1 : WithBot ℝ) ≤ B.outer.left ∨ B.outer.right ≤ (q.1 : WithTop ℝ) := by
      intro B hBVE hBUnif hBW hBTB q hqP hqSlab
      have hqNotIn : q ∉ B.inner.closedSet := by
        intro hIn
        rcases hqSlab with ⟨h1, _⟩ | h2
        · have hIT : B.inner.top = ((pi.2 - w : ℝ) : WithTop ℝ) := by
            rw [hBUnif.2.2.2, hBW, hBTB.1.1]; rfl
          have hle := WithTop.coe_le_coe.mp (hIT ▸ hIn.2.2.2)
          linarith
        · cases jOpt with
          | none => exact h2
          | some pj =>
            have hIB : B.inner.bottom = ((pj.2 + w : ℝ) : WithBot ℝ) := by
              rw [hBUnif.2.2.1, hBW, hBTB.2.1]; rfl
            have hle := WithBot.coe_le_coe.mp (hIB ▸ hIn.2.2.1)
            linarith [h2.2]
      have hqY : B.outer.bottom < (q.2 : WithBot ℝ) ∧ (q.2 : WithTop ℝ) < B.outer.top := by
        rcases hqSlab with ⟨h1, h2⟩ | h3
        · refine ⟨?_, hBTB.1.1 ▸ WithTop.coe_lt_coe.mpr h2⟩
          cases jOpt with
          | none => rw [hBTB.2]; exact WithBot.bot_lt_coe q.2
          | some pj =>
            rw [hBTB.2.1]
            exact WithBot.coe_lt_coe.mpr (by dsimp only [HeightFeasible] at hH; linarith)
        · cases jOpt with
          | none => exact False.elim h3
          | some pj =>
            exact ⟨hBTB.2.1 ▸ WithBot.coe_lt_coe.mpr h3.1,
              hBTB.1.1 ▸ WithTop.coe_lt_coe.mpr
                (by dsimp only [HeightFeasible] at hH; linarith [h3.2])⟩
      by_contra hBoth
      push Not at hBoth
      exact hqNotIn (hBVE.1 q hqP ⟨hBoth.1, hBoth.2, hqY.1, hqY.2⟩)
    -- Every valid uniform B satisfies xL0 ≤ B.outer.left and B.outer.right ≤ xR0
    have hBBox : ∀ B : ExtRectAnnulus, B.IsValidEmpty P → B.IsUniform → B.width = w →
        OuterTopBottom B.outer pi jOpt →
        B.outer.left ≤ (xMin : WithBot ℝ) ∧ (xMax : WithTop ℝ) ≤ B.outer.right ∧
        xL0 ≤ B.outer.left ∧ B.outer.right ≤ xR0 := by
      intro B hBVE hBUnif hBW hBTB
      have hBL : B.outer.left ≤ (xMin : WithBot ℝ) := by
        cases jOpt with
        | none => exact hBTB.1.2.1
        | some pj =>
          cases h : B.outer.left with
          | bot => exact bot_le
          | coe lb =>
            exact WithBot.coe_le_coe.mpr (le_min (WithBot.coe_le_coe.mp (h ▸ hBTB.1.2.1))
              (WithBot.coe_le_coe.mp (h ▸ hBTB.2.2.1)))
      have hBR : (xMax : WithTop ℝ) ≤ B.outer.right := by
        cases jOpt with
        | none => exact hBTB.1.2.2
        | some pj =>
          cases h : B.outer.right with
          | top => exact le_top
          | coe rb =>
            exact WithTop.coe_le_coe.mpr (max_le (WithTop.coe_le_coe.mp (h ▸ hBTB.1.2.2))
              (WithTop.coe_le_coe.mp (h ▸ hBTB.2.2.2)))
      have hL0 : xL0 ≤ B.outer.left := by
        apply max_le
        · rcases hTop.1 with h | ⟨q, hqP, hy1, hy2, hqx, hEq⟩
          · rw [h]; exact bot_le
          · rw [hEq]
            rcases hSlabAvoid B hBVE hBUnif hBW hBTB q hqP (Or.inl ⟨hy1, hy2⟩) with h1 | h2
            · exact h1
            · exfalso
              have := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_of_lt_of_le hqx hxLe)) hBR
              exact not_le_of_gt this h2
        · rcases hBot.1 with h | h
          · rw [h]; exact bot_le
          · cases jOpt with
            | none => exact False.elim h
            | some pj =>
              obtain ⟨q, hqP, hy1, hy2, hqx, hEq⟩ := h
              rw [hEq]
              rcases hSlabAvoid B hBVE hBUnif hBW hBTB q hqP (Or.inr ⟨hy1, hy2⟩) with h1 | h2
              · exact h1
              · exfalso
                have := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_of_lt_of_le hqx hxLe)) hBR
                exact not_le_of_gt this h2
      have hR0 : B.outer.right ≤ xR0 := by
        apply le_min
        · rcases hTop.2.2.1 with h | ⟨q, hqP, hy1, hy2, hqx, hEq⟩
          · rw [h]; exact le_top
          · rw [hEq]
            rcases hSlabAvoid B hBVE hBUnif hBW hBTB q hqP (Or.inl ⟨hy1, hy2⟩) with h1 | h2
            · exfalso
              have := lt_of_le_of_lt hBL (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hxLe hqx))
              exact not_le_of_gt this h1
            · exact h2
        · rcases hBot.2.2.1 with h | h
          · rw [h]; exact le_top
          · cases jOpt with
            | none => exact False.elim h
            | some pj =>
              obtain ⟨q, hqP, hy1, hy2, hqx, hEq⟩ := h
              rw [hEq]
              rcases hSlabAvoid B hBVE hBUnif hBW hBTB q hqP (Or.inr ⟨hy1, hy2⟩) with h1 | h2
              · exfalso
                have := lt_of_le_of_lt hBL (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hxLe hqx))
                exact not_le_of_gt this h1
              · exact h2
      exact ⟨hBL, hBR, hL0, hR0⟩
    -- Helper: turning a tryBounds result into full A.IsValidEmpty P when slab points are excluded
    have hSound : ∀ {xL : WithBot ℝ} {xR : WithTop ℝ} {A : ExtRectAnnulus},
        xL0 ≤ xL → xR ≤ xR0 →
        (∀ q ∈ P, inSlab q → (q.1 : WithBot ℝ) ≤ xL ∨ xR ≤ (q.1 : WithTop ℝ)) →
        A.IsUniform → A.width = w → OuterTopBottom A.outer pi jOpt →
        xL ≤ A.outer.left → A.outer.right ≤ xR → A.IsValid P →
        (∀ p ∈ P, p ∈ A.outer.openSet →
          A.inner.left ≤ (p.1 : WithBot ℝ) ∧ (p.1 : WithTop ℝ) ≤ A.inner.right) →
        A.IsValidEmpty P := by
      intro xL xR A _ _ hExcl hAUnif hAW hATB hxLA hARx hAVal hAx
      refine ⟨fun p hpP hpOpen => ?_, hAVal⟩
      obtain ⟨hpIL, hpIR⟩ := hAx p hpP hpOpen
      refine ⟨hpIL, hpIR, ?_, ?_⟩
      · cases jOpt with
        | none =>
          rw [hAUnif.2.2.1, hATB.2]; exact bot_le
        | some pj =>
          have hIB : A.inner.bottom = ((pj.2 + w : ℝ) : WithBot ℝ) := by
            rw [hAUnif.2.2.1, hAW, hATB.2.1]; rfl
          rw [hIB]; apply WithBot.coe_le_coe.mpr
          by_contra hlt; push Not at hlt
          have hpB : pj.2 < p.2 := WithBot.coe_lt_coe.mp (hATB.2.1 ▸ hpOpen.2.2.1)
          rcases hExcl p hpP (Or.inr ⟨hpB, hlt⟩) with h1 | h2
          · exact not_lt_of_ge (le_trans h1 hxLA) hpOpen.1
          · exact not_lt_of_ge (le_trans hARx h2) hpOpen.2.1
      · have hIT : A.inner.top = ((pi.2 - w : ℝ) : WithTop ℝ) := by
          rw [hAUnif.2.2.2, hAW, hATB.1.1]; rfl
        rw [hIT]; apply WithTop.coe_le_coe.mpr
        by_contra hlt; push Not at hlt
        have hpT : p.2 < pi.2 := WithTop.coe_lt_coe.mp (hATB.1.1 ▸ hpOpen.2.2.2)
        rcases hExcl p hpP (Or.inl ⟨hlt, hpT⟩) with h1 | h2
        · exact not_lt_of_ge (le_trans h1 hxLA) hpOpen.1
        · exact not_lt_of_ge (le_trans hARx h2) hpOpen.2.1
    have hHasMidIff : hasMid = true ↔ ∃ q ∈ P, inSlab q ∧ xMin < q.1 ∧ q.1 < xMax := by
      simp only [hasMid, Bool.or_eq_true, hTop.2.2.2.2.1, hBot.2.2.2.2.1, inSlab]
      constructor
      · rintro (⟨q, hq, h1, h2, h3, h4⟩ | ⟨q, hq, h1, h2, h3⟩)
        · exact ⟨q, hq, Or.inl ⟨h1, h2⟩, h3, h4⟩
        · exact ⟨q, hq, Or.inr h1, h2, h3⟩
      · rintro ⟨q, hq, ⟨h1, h2⟩ | h1, h3, h4⟩
        · exact Or.inl ⟨q, hq, h1, h2, h3, h4⟩
        · exact Or.inr ⟨q, hq, h1, h3, h4⟩
    have hHasMinIff : hasMin = true ↔ ∃ q ∈ P, inSlab q ∧ q.1 = xMin := by
      simp only [hasMin, Bool.or_eq_true, hTop.2.2.2.2.2.1, hBot.2.2.2.2.2.1, inSlab]
      constructor
      · rintro (⟨q, hq, h1, h2, h3⟩ | ⟨q, hq, h1, h2⟩)
        · exact ⟨q, hq, Or.inl ⟨h1, h2⟩, h3⟩
        · exact ⟨q, hq, Or.inr h1, h2⟩
      · rintro ⟨q, hq, ⟨h1, h2⟩ | h1, h3⟩
        · exact Or.inl ⟨q, hq, h1, h2, h3⟩
        · exact Or.inr ⟨q, hq, h1, h3⟩
    by_cases hMid : hasMid = true
    · simp only [hMid, ↓reduceIte]
      refine ⟨fun _ h => by simp at h, ?_, by omega, by omega⟩
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hPred
      rw [rectDecisionPred_iff_exists_uniform hpi hw] at hPred
      obtain ⟨B, hBVE, hBUnif, hBW, hBTB⟩ := hPred
      obtain ⟨hBL, hBR, _, _⟩ := hBBox B hBVE hBUnif hBW hBTB
      obtain ⟨q, hqP, hqSlab, hx1, hx2⟩ := hHasMidIff.mp hMid
      rcases hSlabAvoid B hBVE hBUnif hBW hBTB q hqP hqSlab with h1 | h2
      · exact not_lt_of_ge (le_trans h1 hBL) (WithBot.coe_lt_coe.mpr hx1)
      · exact not_lt_of_ge (le_trans hBR h2) (WithTop.coe_lt_coe.mpr hx2)
    · have hMidF : hasMid = false := Bool.eq_false_iff.mpr hMid
      have hTopMidF : sTop.hasMid = false := by
        simp only [hasMid, Bool.or_eq_false_iff] at hMidF; exact hMidF.1
      have hBotMidF : sBot.hasMid = false := by
        simp only [hasMid, Bool.or_eq_false_iff] at hMidF; exact hMidF.2
      have hNoMid : ∀ q ∈ P, inSlab q → ¬(xMin < q.1 ∧ q.1 < xMax) := fun q hq hs hc =>
        hMid (hHasMidIff.mpr ⟨q, hq, hs, hc.1, hc.2⟩)
      have hHasMaxIff : hasMax = true ↔ ∃ q ∈ P, inSlab q ∧ q.1 = xMax := by
        simp only [hasMax, Bool.or_eq_true, hTop.2.2.2.2.2.2.1 hTopMidF,
          hBot.2.2.2.2.2.2.1 hBotMidF, inSlab]
        constructor
        · rintro (⟨q, hq, h1, h2, h3⟩ | ⟨q, hq, h1, h2⟩)
          · exact ⟨q, hq, Or.inl ⟨h1, h2⟩, h3⟩
          · exact ⟨q, hq, Or.inr h1, h2⟩
        · rintro ⟨q, hq, ⟨h1, h2⟩ | h1, h3⟩
          · exact Or.inl ⟨q, hq, h1, h2, h3⟩
          · exact Or.inr ⟨q, hq, h1, h3⟩
      simp only [hMidF, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : xMin < xMax
      · simp only [hlt, ↓reduceIte]
        set xL : WithBot ℝ := if hasMin then (xMin : WithBot ℝ) else xL0
        set xR : WithTop ℝ := if hasMax then (xMax : WithTop ℝ) else xR0
        have hxLLe : xL ≤ (xMin : WithBot ℝ) := by
          dsimp only [xL]; split_ifs
          · exact le_rfl
          · exact hxL0Lt
        have hxRGe : (xMax : WithTop ℝ) ≤ xR := by
          dsimp only [xR]; split_ifs
          · exact le_rfl
          · exact hxR0Gt
        have hTry := tryBounds_spec hpi hO hw hH hxLLe hxRGe
        have hExcl : ∀ q ∈ P, inSlab q → (q.1 : WithBot ℝ) ≤ xL ∨ xR ≤ (q.1 : WithTop ℝ) := by
          intro q hqP hqSlab
          rcases lt_trichotomy q.1 xMin with h1 | h1 | h1
          · left
            have hqLe0 : (q.1 : WithBot ℝ) ≤ xL0 := by
              rcases hqSlab with ⟨hy1, hy2⟩ | hb
              · exact le_trans (hTop.2.1 q hqP hy1 hy2 h1) (le_max_left _ _)
              · exact le_trans (hBot.2.1 q hqP hb h1) (le_max_right _ _)
            dsimp only [xL]; split_ifs
            · exact WithBot.coe_le_coe.mpr (le_of_lt h1)
            · exact hqLe0
          · left
            have hminT : hasMin = true := hHasMinIff.mpr ⟨q, hqP, hqSlab, h1⟩
            simp [xL, hminT, h1]
          · rcases lt_trichotomy q.1 xMax with h2 | h2 | h2
            · exact absurd ⟨h1, h2⟩ (hNoMid q hqP hqSlab)
            · right
              have hmaxT : hasMax = true := hHasMaxIff.mpr ⟨q, hqP, hqSlab, h2⟩
              simp [xR, hmaxT, h2]
            · right
              have hqGe0 : xR0 ≤ (q.1 : WithTop ℝ) := by
                rcases hqSlab with ⟨hy1, hy2⟩ | hb
                · exact le_trans (min_le_left _ _) (hTop.2.2.2.1 q hqP hy1 hy2 h2)
                · exact le_trans (min_le_right _ _) (hBot.2.2.2.1 q hqP hb h2)
              dsimp only [xR]; split_ifs
              · exact WithTop.coe_le_coe.mpr (le_of_lt h2)
              · exact hqGe0
        have hRetSound : ∀ A, (tryBounds O pi jOpt xMin xMax w hw hH xL xR).ret = some A →
            A.IsValidEmpty P ∧ A.IsUniform ∧ A.width = w ∧ OuterTopBottom A.outer pi jOpt := by
          intro A hA
          obtain ⟨hU, hW, hTB, hxLA, hARx, hV, hAx⟩ := hTry.1 A hA
          have hxL0xL : xL0 ≤ xL := by dsimp only [xL]; split_ifs <;> [exact hxL0Lt; exact le_rfl]
          have hxRxR0 : xR ≤ xR0 := by dsimp only [xR]; split_ifs <;> [exact hxR0Gt; exact le_rfl]
          exact ⟨hSound hxL0xL hxRxR0 hExcl hU hW hTB hxLA hARx hV hAx, hU, hW, hTB⟩
        refine ⟨hRetSound, ?_,
          by have := hTry.2.2.1; dsimp only [xMin, xMax] at *; omega,
          by have := hTry.2.2.2; dsimp only [xMin, xMax] at *; omega⟩
        constructor
        · intro hSome
          rw [Option.isSome_iff_exists] at hSome
          obtain ⟨A, hA⟩ := hSome
          obtain ⟨hVE, _, hW, hTB⟩ := hRetSound A hA
          exact ⟨A, hVE, le_of_eq hW.symm, hTB⟩
        · intro hPred
          rw [rectDecisionPred_iff_exists_uniform hpi hw] at hPred
          obtain ⟨B, hBVE, hBUnif, hBW, hBTB⟩ := hPred
          obtain ⟨hBL, hBR, hL0, hR0⟩ := hBBox B hBVE hBUnif hBW hBTB
          have hxLB : xL ≤ B.outer.left := by
            dsimp only [xL]; split_ifs with hm
            · obtain ⟨q, hqP, hqSlab, hqx⟩ := hHasMinIff.mp hm
              rcases hSlabAvoid B hBVE hBUnif hBW hBTB q hqP hqSlab with h1 | h2
              · exact hqx ▸ h1
              · exfalso
                have := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (hqx.symm ▸ hlt)) hBR
                exact not_le_of_gt this h2
            · exact hL0
          have hBRx : B.outer.right ≤ xR := by
            dsimp only [xR]; split_ifs with hm
            · obtain ⟨q, hqP, hqSlab, hqx⟩ := hHasMaxIff.mp hm
              rcases hSlabAvoid B hBVE hBUnif hBW hBTB q hqP hqSlab with h1 | h2
              · exfalso
                have := lt_of_le_of_lt hBL (WithBot.coe_lt_coe.mpr (hqx.symm ▸ hlt))
                exact not_le_of_gt this h1
              · exact hqx ▸ h2
            · exact hR0
          exact hTry.2.1 B hBVE hBUnif hBW hBTB hxLB hBRx
      · have hxEq : xMin = xMax := le_antisymm hxLe (not_lt.mp hlt)
        simp only [hlt, ↓reduceIte]
        by_cases hminF : hasMin = false
        · simp only [hminF, Bool.not_false, ↓reduceIte]
          have hTry := tryBounds_spec hpi hO hw hH hxL0Lt hxR0Gt
          have hExcl : ∀ q ∈ P, inSlab q →
              (q.1 : WithBot ℝ) ≤ xL0 ∨ xR0 ≤ (q.1 : WithTop ℝ) := by
            intro q hqP hqSlab
            rcases lt_trichotomy q.1 xMin with h1 | h1 | h1
            · left
              rcases hqSlab with ⟨hy1, hy2⟩ | hb
              · exact le_trans (hTop.2.1 q hqP hy1 hy2 h1) (le_max_left _ _)
              · exact le_trans (hBot.2.1 q hqP hb h1) (le_max_right _ _)
            · exfalso
              have := hHasMinIff.mpr ⟨q, hqP, hqSlab, h1⟩
              rw [hminF] at this; exact Bool.false_ne_true this
            · right
              have h1' : xMax < q.1 := hxEq ▸ h1
              rcases hqSlab with ⟨hy1, hy2⟩ | hb
              · exact le_trans (min_le_left _ _) (hTop.2.2.2.1 q hqP hy1 hy2 h1')
              · exact le_trans (min_le_right _ _) (hBot.2.2.2.1 q hqP hb h1')
          have hRetSound : ∀ A, (tryBounds O pi jOpt xMin xMax w hw hH xL0 xR0).ret = some A →
              A.IsValidEmpty P ∧ A.IsUniform ∧ A.width = w ∧ OuterTopBottom A.outer pi jOpt := by
            intro A hA
            obtain ⟨hU, hW, hTB, hxLA, hARx, hV, hAx⟩ := hTry.1 A hA
            exact ⟨hSound le_rfl le_rfl hExcl hU hW hTB hxLA hARx hV hAx, hU, hW, hTB⟩
          refine ⟨hRetSound, ?_,
          by have := hTry.2.2.1; dsimp only [xMin, xMax] at *; omega,
          by have := hTry.2.2.2; dsimp only [xMin, xMax] at *; omega⟩
          constructor
          · intro hSome
            rw [Option.isSome_iff_exists] at hSome
            obtain ⟨A, hA⟩ := hSome
            obtain ⟨hVE, _, hW, hTB⟩ := hRetSound A hA
            exact ⟨A, hVE, le_of_eq hW.symm, hTB⟩
          · intro hPred
            rw [rectDecisionPred_iff_exists_uniform hpi hw] at hPred
            obtain ⟨B, hBVE, hBUnif, hBW, hBTB⟩ := hPred
            obtain ⟨_, _, hL0, hR0⟩ := hBBox B hBVE hBUnif hBW hBTB
            exact hTry.2.1 B hBVE hBUnif hBW hBTB hL0 hR0
        · have hminT : hasMin = true := Bool.eq_true_of_not_eq_false hminF
          simp only [hminT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hTry1 := tryBounds_spec hpi hO hw hH (xL := (xMin : WithBot ℝ)) le_rfl hxR0Gt
          have hTry2 := tryBounds_spec hpi hO hw hH (xR := (xMax : WithTop ℝ)) hxL0Lt le_rfl
          have hExcl1 : ∀ q ∈ P, inSlab q →
              (q.1 : WithBot ℝ) ≤ (xMin : WithBot ℝ) ∨ xR0 ≤ (q.1 : WithTop ℝ) := by
            intro q hqP hqSlab
            rcases le_or_gt q.1 xMin with h1 | h1
            · exact Or.inl (WithBot.coe_le_coe.mpr h1)
            · right
              have h1' : xMax < q.1 := hxEq ▸ h1
              rcases hqSlab with ⟨hy1, hy2⟩ | hb
              · exact le_trans (min_le_left _ _) (hTop.2.2.2.1 q hqP hy1 hy2 h1')
              · exact le_trans (min_le_right _ _) (hBot.2.2.2.1 q hqP hb h1')
          have hExcl2 : ∀ q ∈ P, inSlab q →
              (q.1 : WithBot ℝ) ≤ xL0 ∨ (xMax : WithTop ℝ) ≤ (q.1 : WithTop ℝ) := by
            intro q hqP hqSlab
            rcases lt_or_ge q.1 xMin with h1 | h1
            · left
              rcases hqSlab with ⟨hy1, hy2⟩ | hb
              · exact le_trans (hTop.2.1 q hqP hy1 hy2 h1) (le_max_left _ _)
              · exact le_trans (hBot.2.1 q hqP hb h1) (le_max_right _ _)
            · exact Or.inr (WithTop.coe_le_coe.mpr (hxEq ▸ h1))
          cases hR1 : (tryBounds O pi jOpt xMin xMax w hw hH (xMin : WithBot ℝ) xR0).ret with
          | some A1 =>
            obtain ⟨hU, hW, hTB, hxLA, hARx, hV, hAx⟩ := hTry1.1 A1 hR1
            have hVE := hSound hxL0Lt le_rfl hExcl1 hU hW hTB hxLA hARx hV hAx
            refine ⟨fun A hA => by cases hA; exact ⟨hVE, hU, hW, hTB⟩, ?_,
              by have := hTry1.2.2.1; dsimp only [xMin, xMax] at *; omega,
              by have := hTry1.2.2.2; dsimp only [xMin, xMax] at *; omega⟩
            simp only [Option.isSome_some, true_iff]
            exact ⟨A1, hVE, le_of_eq hW.symm, hTB⟩
          | none =>
            have hRetSound : ∀ A,
                (tryBounds O pi jOpt xMin xMax w hw hH xL0 (xMax : WithTop ℝ)).ret = some A →
                A.IsValidEmpty P ∧ A.IsUniform ∧ A.width = w ∧ OuterTopBottom A.outer pi jOpt := by
              intro A hA
              obtain ⟨hU, hW, hTB, hxLA, hARx, hV, hAx⟩ := hTry2.1 A hA
              exact ⟨hSound le_rfl hxR0Gt hExcl2 hU hW hTB hxLA hARx hV hAx, hU, hW, hTB⟩
            refine ⟨hRetSound, ?_,
              by have := hTry1.2.2.1; have := hTry2.2.2.1; dsimp only [xMin, xMax] at *; omega,
              by have := hTry1.2.2.2; have := hTry2.2.2.2; dsimp only [xMin, xMax] at *; omega⟩
            constructor
            · intro hSome
              rw [Option.isSome_iff_exists] at hSome
              obtain ⟨A, hA⟩ := hSome
              obtain ⟨hVE, _, hW, hTB⟩ := hRetSound A hA
              exact ⟨A, hVE, le_of_eq hW.symm, hTB⟩
            · intro hPred
              rw [rectDecisionPred_iff_exists_uniform hpi hw] at hPred
              obtain ⟨B, hBVE, hBUnif, hBW, hBTB⟩ := hPred
              obtain ⟨_, _, hL0, hR0⟩ := hBBox B hBVE hBUnif hBW hBTB
              obtain ⟨q, hqP, hqSlab, hqx⟩ := hHasMinIff.mp hminT
              rcases hSlabAvoid B hBVE hBUnif hBW hBTB q hqP hqSlab with h1 | h2
              · exfalso
                have h1' : (xMin : WithBot ℝ) ≤ B.outer.left := hqx ▸ h1
                have hs := hTry1.2.1 B hBVE hBUnif hBW hBTB h1' hR0
                rw [hR1] at hs; simp at hs
              · have h2' : B.outer.right ≤ (xMax : WithTop ℝ) := hxEq ▸ hqx ▸ h2
                exact hTry2.2.1 B hBVE hBUnif hBW hBTB hL0 h2'
  · simp only [hH, ↓reduceDIte]
    refine ⟨fun _ h => by simp at h, ?_, by omega, by omega⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hPred
    rw [rectDecisionPred_iff_exists_uniform hpi hw] at hPred
    obtain ⟨B, _, hBUnif, hBW, hBTB⟩ := hPred
    cases jOpt with
    | none => exact hH trivial
    | some pj =>
      have hIB : B.inner.bottom = ((pj.2 + w : ℝ) : WithBot ℝ) := by
        rw [hBUnif.2.2.1, hBW, hBTB.2.1]; rfl
      have hIT : B.inner.top = ((pi.2 - w : ℝ) : WithTop ℝ) := by
        rw [hBUnif.2.2.2, hBW, hBTB.1.1]; rfl
      have hle := B.inner.bottom_le_top (pj.2 + w) (pi.2 - w) hIB hIT
      exact hH (by dsimp only [HeightFeasible]; linarith)

end

end Papers.arxiv_1811_06217
