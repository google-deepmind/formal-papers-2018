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

public import Papers.arxiv_1809_07214.HardnessGeom

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Geometric Construction for `Dominating-Subdivision` NP-Hardness (Section 4)

Defines the unified rectilinear subdivision `domSubdivision allFaces φ` (and standalone variable
gadget `domStandaloneVarSegs allFaces m`) for the Section 4 reduction from `RP3SAT` to
`DominatingSubdivisionRect` (`allFaces = false`) and `DominatingSubdivision` (`allFaces = true`):

* Each variable gadget `i` has a cycle of `6m + 6` faces `r_0, ..., r_{6m+5}` (`3m + 1` top,
  `R₃` split into 2, `3m + 1` bottom, `R₁` split into 2) surrounding `R₅`, plus `2m + 2` pocket
  rectangles `s_0, ..., s_{2m+1}` inside `R₅` (`allFaces = false`) or `b_0, ..., b_{2m+1}`
  straddling the shared vertical walls of each pair `(r_{3k}, r_{3k+1})` (`allFaces = true`).
* Each clause gadget `c` is a single horizontal rectangle `r_c` attached to the three extended
  literal legs of `c`.

## Main definitions

* `domStandaloneVarSegs`, `domSubdivision`, `domTarget`, `domReduction`
* `domCycleFaceFrom`, `domPocketRect`, `domR5Rect`, `domR5NotchedOpen`, `domClauseRect`

## Main results

* `domStandaloneVarSegs_valid`, `domSubdivision_valid`
* `domPocketRect_mem_standalone`, `domPocketRect_mem`, `domR5Rect_mem_standalone`, `domR5Rect_mem`
* `notchedRightOpen_mem_boundedOpenFaces`, `notchedLeftOpen_mem_boundedOpenFaces`
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Coordinates, Segment Builders, and Reduction Instance -/

/-- Horizontal stride separating consecutive variable gadgets in `domSubdivision`. -/
@[expose] def domStride (m : ℕ) : ℤ := 18 * (m : ℤ) + 30

/-- Leftmost x-coordinate of variable gadget `i`. -/
@[expose] def domX0 (m i : ℕ) : ℤ := (i : ℤ) * domStride m

/-- Left boundary of `R₅` (`x0 + 6`) for variable gadget `i`. -/
@[expose] def domXL (m i : ℕ) : ℤ := domX0 m i + 6

/-- Right boundary of `R₅` (`xL + 6*(3m + 1) = x0 + 18m + 12`) for variable gadget `i`. -/
@[expose] def domXR (m i : ℕ) : ℤ := domXL m i + 6 * (3 * (m : ℤ) + 1)

/-- Literal polarity of variable `i` in clause `c` (when `clauseTouches c i = true`). -/
@[expose] def domClausePol (c : RP3SATClause) (i : ℕ) : Bool :=
  if c.v1 == i then c.p1 else if c.v2 == i then c.p2 else c.p3

/-- Row index `j ∈ [0, 3m]` on variable `i` attached to a literal with port `p` and polarity
`pol`: positive literals attach to `D₂` (`3p + 1` top, `3p + 2` bottom); negative literals attach
to `D₁` (`3p` top, `3p + 3` bottom). -/
@[expose] def domFaceIdx (side : Bool) (p : ℕ) (pol : Bool) : ℕ :=
  if side then (if pol then 3 * p + 1 else 3 * p)
  else (if pol then 3 * p + 2 else 3 * p + 3)

/-- Clause height (`0` if no clause on `side` attaches to `(i, j)`, else `c.height` of the unique
attaching clause). Defined via `flatMap`/`range`/`length` for direct polynomial-time computability.
-/
@[expose] def domLegHeight (φ : RP3SATInstance) (side : Bool) (i j : ℕ) : ℕ :=
  ((φ.clauses.filter fun c =>
    (c.side == side) && clauseTouches c i &&
    (domFaceIdx side (portRank φ i c) (domClausePol c i) == j)).flatMap
    fun c => List.range c.height).length

/-- Top y-coordinate of top face `(i, j)` (`18` if unextended, `18 + 6*h` if a top leg). -/
@[expose] def domTopY (φ : RP3SATInstance) (i j : ℕ) : ℤ :=
  18 + 6 * (domLegHeight φ true i j : ℤ)

/-- Bottom y-coordinate of bottom face `(i, j)` (`0` if unextended, `-6*h` if a bottom leg). -/
@[expose] def domBotY (φ : RP3SATInstance) (i j : ℕ) : ℤ :=
  -(6 * (domLegHeight φ false i j : ℤ))

/-- Segments forming variable gadget `i` with top heights `topH` (`≥ 18`) and bottom depths `botD`
(`≤ 0`). When `allFaces = false`, places `2m + 2` pocket rectangles `s_k` inside `R₅`; when
`allFaces = true`, places `2m + 2` enclosed pocket rectangles `b_k` straddling the shared vertical
walls of `(r_{3k}, r_{3k+1})`. -/
@[expose] def domVarSegsFrom (allFaces : Bool) (m i : ℕ) (topH botD : ℕ → ℤ) :
    List SegmentInput :=
  let x0 := domX0 m i
  let xL := domXL m i
  let xR := domXR m i
  let frame : List SegmentInput :=
    [vSeg x0 0 18, vSeg (xR + 6) 0 18,
     hSeg x0 xL 0, hSeg x0 xL 9, hSeg x0 xL 18,
     hSeg xR (xR + 6) 0, hSeg xR (xR + 6) 9, hSeg xR (xR + 6) 18,
     hSeg xL xR 6, hSeg xL xR 12, vSeg xL 6 12, vSeg xR 6 12]
  let topCaps : List SegmentInput :=
    (List.range (3 * m + 1)).flatMap fun j : ℕ =>
      let xa := xL + 6 * (j : ℤ)
      let h := topH j
      hSeg xa (xa + 6) h ::
        if 18 < h then [vSeg xa 18 h, vSeg (xa + 6) 18 h] else []
  let botCaps : List SegmentInput :=
    (List.range (3 * m + 1)).flatMap fun j : ℕ =>
      let xa := xL + 6 * (j : ℤ)
      let d := botD j
      hSeg xa (xa + 6) d ::
        if d < 0 then [vSeg xa d 0, vSeg (xa + 6) d 0] else []
  let wallsMid : List SegmentInput :=
    (List.range m).flatMap fun q : ℕ =>
      let xA := xL + 18 * (q : ℤ)
      let xB := xA + 6
      let xC := xA + 12
      let wA := if allFaces then [vSeg xA 12 18, vSeg xA 0 2, vSeg xA 4 6]
                else [vSeg xA 12 18, vSeg xA 0 6]
      let wB := if allFaces then [vSeg xB 12 14, vSeg xB 16 18, vSeg xB 0 6]
                else [vSeg xB 12 18, vSeg xB 0 6]
      wA ++ wB ++ [vSeg xC 12 18, vSeg xC 0 6]
  let wallsEnd : List SegmentInput :=
    let xA := xL + 18 * (m : ℤ)
    let wA := if allFaces then [vSeg xA 12 18, vSeg xA 0 2, vSeg xA 4 6]
              else [vSeg xA 12 18, vSeg xA 0 6]
    let wR := if allFaces then [vSeg xR 12 14, vSeg xR 16 18, vSeg xR 0 6]
              else [vSeg xR 12 18, vSeg xR 0 6]
    wA ++ wR
  let pockets : List SegmentInput :=
    (List.range (m + 1)).flatMap fun q : ℕ =>
      let xA := xL + 18 * (q : ℤ)
      if allFaces then
        rectSegs (xA + 5) (xA + 7) 14 16 ++ rectSegs (xA - 1) (xA + 1) 2 4
      else
        rectSegs (xA + 5) (if q < m then xA + 7 else xR) 10 12 ++
        rectSegs (if 0 < q then xA - 1 else xL) (xA + 1) 6 8
  frame ++ topCaps ++ botCaps ++ wallsMid ++ wallsEnd ++ pockets

/-- Standalone variable gadget (`i = 0`, unextended top/bottom) for Lemma 4 and Modified Lemma 4. -/
@[expose] def domStandaloneVarSegs (allFaces : Bool) (m : ℕ) : SubdivisionInput :=
  domVarSegsFrom allFaces m 0 (fun _ => 18) (fun _ => 0)

/-- Variable gadget `i` inside `domSubdivision allFaces φ`. -/
@[expose] def domVarSegs (allFaces : Bool) (φ : RP3SATInstance) (i : ℕ) : List SegmentInput :=
  domVarSegsFrom allFaces φ.clauses.length i (domTopY φ i) (domBotY φ i)

/-- Four segments forming the horizontal clause rectangle `r_c`. -/
@[expose] def domClauseSegs (φ : RP3SATInstance) (c : RP3SATClause) : List SegmentInput :=
  let m := φ.clauses.length
  let x1 := domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ)
  let x3 := domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6
  let hz : ℤ := (c.height : ℤ)
  if c.side then rectSegs x1 x3 (18 + 6 * hz) (21 + 6 * hz)
  else rectSegs x1 x3 (-(6 * hz) - 3) (-(6 * hz))

/-- Complete rectilinear subdivision for the `Dominating-Subdivision` reduction (Section 4). -/
@[expose] def domSubdivision (allFaces : Bool) (φ : RP3SATInstance) : SubdivisionInput :=
  ((List.range φ.numVars).flatMap (domVarSegs allFaces φ)) ++
  (φ.clauses.flatMap (domClauseSegs φ))

/-- Target dominating-set size `n(2m + 2)` from Lemma 5. -/
@[expose] def domTarget (φ : RP3SATInstance) : ℕ :=
  φ.numVars * (2 * φ.clauses.length + 2)

/-- Polynomial-time reduction from `RP3SAT` to `DominatingSubdivisionRect` (`allFaces = false`) or
`DominatingSubdivision` (`allFaces = true`). Invalid inputs map to `(unitSquareSegs, 0)`. -/
@[expose] def domReduction (allFaces : Bool) (φ : RP3SATInstance) : SubdivisionTargetInstance :=
  if isValidRP3SATBool φ then ⟨domSubdivision allFaces φ, domTarget φ⟩ else ⟨unitSquareSegs, 0⟩

lemma domStride_eq (m : ℕ) : domStride m = 18 * (m : ℤ) + 30 := rfl
lemma domX0_eq (m i : ℕ) : domX0 m i = (i : ℤ) * domStride m := rfl
lemma domXL_eq (m i : ℕ) : domXL m i = domX0 m i + 6 := rfl
lemma domXR_eq (m i : ℕ) : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
lemma domClausePol_eq (c : RP3SATClause) (i : ℕ) :
    domClausePol c i = (if c.v1 == i then c.p1 else if c.v2 == i then c.p2 else c.p3) := rfl
lemma domFaceIdx_eq (side : Bool) (p : ℕ) (pol : Bool) :
    domFaceIdx side p pol = (if side then (if pol then 3 * p + 1 else 3 * p)
      else (if pol then 3 * p + 2 else 3 * p + 3)) := rfl
lemma domLegHeight_eq (φ : RP3SATInstance) (side : Bool) (i j : ℕ) :
    domLegHeight φ side i j = ((φ.clauses.filter fun c =>
      (c.side == side) && clauseTouches c i &&
      (domFaceIdx side (portRank φ i c) (domClausePol c i) == j)).flatMap
      fun c => List.range c.height).length := rfl
lemma domTopY_eq (φ : RP3SATInstance) (i j : ℕ) :
    domTopY φ i j = 18 + 6 * (domLegHeight φ true i j : ℤ) := rfl
lemma domBotY_eq (φ : RP3SATInstance) (i j : ℕ) :
    domBotY φ i j = -(6 * (domLegHeight φ false i j : ℤ)) := rfl
lemma domVarSegsFrom_eq (allFaces : Bool) (m i : ℕ) (topH botD : ℕ → ℤ) :
    domVarSegsFrom allFaces m i topH botD =
      let x0 := domX0 m i; let xL := domXL m i; let xR := domXR m i
      ([vSeg x0 0 18, vSeg (xR + 6) 0 18, hSeg x0 xL 0, hSeg x0 xL 9, hSeg x0 xL 18,
        hSeg xR (xR + 6) 0, hSeg xR (xR + 6) 9, hSeg xR (xR + 6) 18,
        hSeg xL xR 6, hSeg xL xR 12, vSeg xL 6 12, vSeg xR 6 12] ++
       ((List.range (3 * m + 1)).flatMap fun j : ℕ =>
          let xa := xL + 6 * (j : ℤ); let h := topH j
          hSeg xa (xa + 6) h :: if 18 < h then [vSeg xa 18 h, vSeg (xa + 6) 18 h] else []) ++
       ((List.range (3 * m + 1)).flatMap fun j : ℕ =>
          let xa := xL + 6 * (j : ℤ); let d := botD j
          hSeg xa (xa + 6) d :: if d < 0 then [vSeg xa d 0, vSeg (xa + 6) d 0] else []) ++
       ((List.range m).flatMap fun q : ℕ =>
          let xA := xL + 18 * (q : ℤ); let xB := xA + 6; let xC := xA + 12
          (if allFaces then [vSeg xA 12 18, vSeg xA 0 2, vSeg xA 4 6]
           else [vSeg xA 12 18, vSeg xA 0 6]) ++
          (if allFaces then [vSeg xB 12 14, vSeg xB 16 18, vSeg xB 0 6]
           else [vSeg xB 12 18, vSeg xB 0 6]) ++ [vSeg xC 12 18, vSeg xC 0 6]) ++
       (let xA := xL + 18 * (m : ℤ)
        (if allFaces then [vSeg xA 12 18, vSeg xA 0 2, vSeg xA 4 6]
         else [vSeg xA 12 18, vSeg xA 0 6]) ++
        (if allFaces then [vSeg xR 12 14, vSeg xR 16 18, vSeg xR 0 6]
         else [vSeg xR 12 18, vSeg xR 0 6])) ++
       ((List.range (m + 1)).flatMap fun q : ℕ =>
          let xA := xL + 18 * (q : ℤ)
          if allFaces then rectSegs (xA + 5) (xA + 7) 14 16 ++ rectSegs (xA - 1) (xA + 1) 2 4
          else rectSegs (xA + 5) (if q < m then xA + 7 else xR) 10 12 ++
            rectSegs (if 0 < q then xA - 1 else xL) (xA + 1) 6 8)) := rfl
lemma domStandaloneVarSegs_eq (allFaces : Bool) (m : ℕ) :
    domStandaloneVarSegs allFaces m = domVarSegsFrom allFaces m 0 (fun _ => 18) (fun _ => 0) := rfl
lemma domVarSegs_eq (allFaces : Bool) (φ : RP3SATInstance) (i : ℕ) :
    domVarSegs allFaces φ i =
      domVarSegsFrom allFaces φ.clauses.length i (domTopY φ i) (domBotY φ i) := rfl
lemma domClauseSegs_eq (φ : RP3SATInstance) (c : RP3SATClause) :
    domClauseSegs φ c =
      let m := φ.clauses.length
      let x1 := domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ)
      let x3 := domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6
      let hz : ℤ := (c.height : ℤ)
      if c.side then rectSegs x1 x3 (18 + 6 * hz) (21 + 6 * hz)
      else rectSegs x1 x3 (-(6 * hz) - 3) (-(6 * hz)) := rfl
lemma domSubdivision_eq (allFaces : Bool) (φ : RP3SATInstance) :
    domSubdivision allFaces φ = ((List.range φ.numVars).flatMap (domVarSegs allFaces φ)) ++
      (φ.clauses.flatMap (domClauseSegs φ)) := rfl
lemma domTarget_eq (φ : RP3SATInstance) : domTarget φ = φ.numVars * (2 * φ.clauses.length + 2) :=
  rfl
lemma domReduction_eq (allFaces : Bool) (φ : RP3SATInstance) :
    domReduction allFaces φ = if isValidRP3SATBool φ then
      ⟨domSubdivision allFaces φ, domTarget φ⟩ else ⟨unitSquareSegs, 0⟩ := rfl

/-! ### 2. Notched-Rectangle Topology and Non-Rectangularity of `R₅ \ ⋃ s_k` -/

/-- Open rectangle `(x₁, x₂) × (y₁, y₂)` with a right-side notch `[x₂ - 1, x₂ + 1] × [b₁, b₂]`
removed, expressed as a union of three overlapping open rectangles. -/
@[expose] def notchedRightOpen (x₁ x₂ y₁ y₂ b₁ b₂ : ℤ) : Set (ℝ × ℝ) :=
  intOpenRect x₁ (x₂ - 1) y₁ y₂ ∪ intOpenRect x₁ x₂ y₁ b₁ ∪ intOpenRect x₁ x₂ b₂ y₂

/-- Closure of `notchedRightOpen`: union of three closed rectangles. -/
@[expose] def notchedRightClosed (x₁ x₂ y₁ y₂ b₁ b₂ : ℤ) : Set (ℝ × ℝ) :=
  intRect x₁ (x₂ - 1) y₁ y₂ ∪ intRect x₁ x₂ y₁ b₁ ∪ intRect x₁ x₂ b₂ y₂

/-- Open rectangle `(x₁, x₂) × (y₁, y₂)` with a left-side notch `[x₁ - 1, x₁ + 1] × [b₁, b₂]`
removed, expressed as a union of three overlapping open rectangles. -/
@[expose] def notchedLeftOpen (x₁ x₂ y₁ y₂ b₁ b₂ : ℤ) : Set (ℝ × ℝ) :=
  intOpenRect (x₁ + 1) x₂ y₁ y₂ ∪ intOpenRect x₁ x₂ y₁ b₁ ∪ intOpenRect x₁ x₂ b₂ y₂

/-- Closure of `notchedLeftOpen`: union of three closed rectangles. -/
@[expose] def notchedLeftClosed (x₁ x₂ y₁ y₂ b₁ b₂ : ℤ) : Set (ℝ × ℝ) :=
  intRect (x₁ + 1) x₂ y₁ y₂ ∪ intRect x₁ x₂ y₁ b₁ ∪ intRect x₁ x₂ b₂ y₂

lemma notchedRightOpen_eq (x₁ x₂ y₁ y₂ b₁ b₂ : ℤ) :
    notchedRightOpen x₁ x₂ y₁ y₂ b₁ b₂ =
      intOpenRect x₁ (x₂ - 1) y₁ y₂ ∪ intOpenRect x₁ x₂ y₁ b₁ ∪ intOpenRect x₁ x₂ b₂ y₂ := rfl

lemma notchedLeftOpen_eq (x₁ x₂ y₁ y₂ b₁ b₂ : ℤ) :
    notchedLeftOpen x₁ x₂ y₁ y₂ b₁ b₂ =
      intOpenRect (x₁ + 1) x₂ y₁ y₂ ∪ intOpenRect x₁ x₂ y₁ b₁ ∪ intOpenRect x₁ x₂ b₂ y₂ := rfl

theorem closure_notchedRightOpen {x₁ x₂ y₁ y₂ b₁ b₂ : ℤ}
    (hx : x₁ + 1 < x₂) (hb1 : y₁ < b₁) (hb2 : b₂ < y₂) (hb : b₁ < b₂) :
    closure (notchedRightOpen x₁ x₂ y₁ y₂ b₁ b₂) = notchedRightClosed x₁ x₂ y₁ y₂ b₁ b₂ := by
  unfold notchedRightOpen notchedRightClosed
  rw [closure_union, closure_union, closure_intOpenRect (by omega) (by omega),
    closure_intOpenRect (by omega) hb1, closure_intOpenRect (by omega) hb2]

theorem closure_notchedLeftOpen {x₁ x₂ y₁ y₂ b₁ b₂ : ℤ}
    (hx : x₁ + 1 < x₂) (hb1 : y₁ < b₁) (hb2 : b₂ < y₂) (hb : b₁ < b₂) :
    closure (notchedLeftOpen x₁ x₂ y₁ y₂ b₁ b₂) = notchedLeftClosed x₁ x₂ y₁ y₂ b₁ b₂ := by
  unfold notchedLeftOpen notchedLeftClosed
  rw [closure_union, closure_union, closure_intOpenRect (by omega) (by omega),
    closure_intOpenRect (by omega) hb1, closure_intOpenRect (by omega) hb2]

theorem notchedRightClosed_subset_intRect {x₁ x₂ y₁ y₂ b₁ b₂ : ℤ}
    (hb1 : y₁ ≤ b₁) (hb2 : b₂ ≤ y₂) (hb : b₁ ≤ b₂) :
    notchedRightClosed x₁ x₂ y₁ y₂ b₁ b₂ ⊆ intRect x₁ x₂ y₁ y₂ := by
  rintro p ((h | h) | h) <;>
    exact ⟨⟨h.1.1, le_trans h.1.2 (by exact_mod_cast (by omega))⟩,
      ⟨le_trans (by exact_mod_cast (by omega)) h.2.1,
       le_trans h.2.2 (by exact_mod_cast (by omega))⟩⟩

theorem notchedLeftClosed_subset_intRect {x₁ x₂ y₁ y₂ b₁ b₂ : ℤ}
    (hb1 : y₁ ≤ b₁) (hb2 : b₂ ≤ y₂) (hb : b₁ ≤ b₂) :
    notchedLeftClosed x₁ x₂ y₁ y₂ b₁ b₂ ⊆ intRect x₁ x₂ y₁ y₂ := by
  rintro p ((h | h) | h) <;>
    exact ⟨⟨le_trans (by exact_mod_cast (by omega)) h.1.1, h.1.2⟩,
      ⟨le_trans (by exact_mod_cast (by omega)) h.2.1,
       le_trans h.2.2 (by exact_mod_cast (by omega))⟩⟩

/-- Recognition criterion for a right-notched C-shaped bounded open face. -/
theorem notchedRightOpen_mem_boundedOpenFaces {segs : SubdivisionInput}
    {x₁ x₂ y₁ y₂ b₁ b₂ : ℤ} (hx : x₁ + 1 < x₂) (hb1 : y₁ < b₁) (hb : b₁ < b₂) (hb2 : b₂ < y₂)
    (hdisj : ∀ s ∈ segs, Disjoint (notchedRightOpen x₁ x₂ y₁ y₂ b₁ b₂)
      (Cslib.Orthogonal.segment s.1 s.2))
    (hL : ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x₁ : ℝ), y) ∈ arrangement segs)
    (hB : ∀ x : ℝ, (x₁ : ℝ) ≤ x → x ≤ (x₂ : ℝ) → (x, (y₁ : ℝ)) ∈ arrangement segs)
    (hT : ∀ x : ℝ, (x₁ : ℝ) ≤ x → x ≤ (x₂ : ℝ) → (x, (y₂ : ℝ)) ∈ arrangement segs)
    (hRb : ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (b₁ : ℝ) → ((x₂ : ℝ), y) ∈ arrangement segs)
    (hRt : ∀ y : ℝ, (b₂ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x₂ : ℝ), y) ∈ arrangement segs)
    (hNv : ∀ y : ℝ, (b₁ : ℝ) ≤ y → y ≤ (b₂ : ℝ) → (((x₂ - 1 : ℤ) : ℝ), y) ∈ arrangement segs)
    (hNb : ∀ x : ℝ, (((x₂ - 1 : ℤ) : ℝ)) ≤ x → x ≤ (x₂ : ℝ) → (x, (b₁ : ℝ)) ∈ arrangement segs)
    (hNt : ∀ x : ℝ, (((x₂ - 1 : ℤ) : ℝ)) ≤ x → x ≤ (x₂ : ℝ) → (x, (b₂ : ℝ)) ∈ arrangement segs) :
    notchedRightOpen x₁ x₂ y₁ y₂ b₁ b₂ ∈ boundedOpenFaces segs := by
  have hO1 : IsOpen (intOpenRect x₁ (x₂ - 1) y₁ y₂) := isOpen_Ioo.prod isOpen_Ioo
  have hO2 : IsOpen (intOpenRect x₁ x₂ y₁ b₁) := isOpen_Ioo.prod isOpen_Ioo
  have hO3 : IsOpen (intOpenRect x₁ x₂ b₂ y₂) := isOpen_Ioo.prod isOpen_Ioo
  have hC1 : IsConnected (intOpenRect x₁ (x₂ - 1) y₁ y₂) :=
    (isConnected_Ioo (by exact_mod_cast (by omega : x₁ < x₂ - 1))).prod
      (isConnected_Ioo (by exact_mod_cast (by omega : y₁ < y₂)))
  have hC2 : IsConnected (intOpenRect x₁ x₂ y₁ b₁) :=
    (isConnected_Ioo (by exact_mod_cast (by omega : x₁ < x₂))).prod
      (isConnected_Ioo (by exact_mod_cast hb1))
  have hC3 : IsConnected (intOpenRect x₁ x₂ b₂ y₂) :=
    (isConnected_Ioo (by exact_mod_cast (by omega : x₁ < x₂))).prod
      (isConnected_Ioo (by exact_mod_cast hb2))
  have h12 : (intOpenRect x₁ (x₂ - 1) y₁ y₂ ∩ intOpenRect x₁ x₂ y₁ b₁).Nonempty := by
    refine ⟨((((x₁ : ℝ) + ((x₂ - 1 : ℤ) : ℝ)) / 2), (((y₁ : ℝ) + (b₁ : ℝ)) / 2)), ?_, ?_⟩
    · have h1 : (x₁ : ℝ) < ((x₂ - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : x₁ < x₂ - 1)
      have h2 : (y₁ : ℝ) < (b₁ : ℝ) := by exact_mod_cast hb1
      have h3 : (b₁ : ℝ) < (y₂ : ℝ) := by exact_mod_cast (by omega : b₁ < y₂)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · have h1 : (x₁ : ℝ) < ((x₂ - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : x₁ < x₂ - 1)
      have h1' : ((x₂ - 1 : ℤ) : ℝ) < (x₂ : ℝ) := by exact_mod_cast (by omega : x₂ - 1 < x₂)
      have h2 : (y₁ : ℝ) < (b₁ : ℝ) := by exact_mod_cast hb1
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h13 : ((intOpenRect x₁ (x₂ - 1) y₁ y₂ ∪ intOpenRect x₁ x₂ y₁ b₁) ∩
      intOpenRect x₁ x₂ b₂ y₂).Nonempty := by
    refine ⟨((((x₁ : ℝ) + ((x₂ - 1 : ℤ) : ℝ)) / 2), (((b₂ : ℝ) + (y₂ : ℝ)) / 2)), Or.inl ?_, ?_⟩
    · have h1 : (x₁ : ℝ) < ((x₂ - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : x₁ < x₂ - 1)
      have h2 : (y₁ : ℝ) < (b₂ : ℝ) := by exact_mod_cast (by omega : y₁ < b₂)
      have h3 : (b₂ : ℝ) < (y₂ : ℝ) := by exact_mod_cast hb2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · have h1 : (x₁ : ℝ) < ((x₂ - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : x₁ < x₂ - 1)
      have h1' : ((x₂ - 1 : ℤ) : ℝ) < (x₂ : ℝ) := by exact_mod_cast (by omega : x₂ - 1 < x₂)
      have h3 : (b₂ : ℝ) < (y₂ : ℝ) := by exact_mod_cast hb2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hConn : IsConnected (notchedRightOpen x₁ x₂ y₁ y₂ b₁ b₂) :=
    IsConnected.union h13 (IsConnected.union h12 hC1 hC2) hC3
  apply mem_boundedOpenFaces_of_frontier
  · exact (hO1.union hO2).union hO3
  · exact hConn.nonempty
  · exact hConn
  · exact ((Metric.isBounded_Ioo (x₁ : ℝ) x₂).prod (Metric.isBounded_Ioo (y₁ : ℝ) y₂)).subset
      fun p hp => by
        rcases hp with (h | h) | h
        · exact ⟨⟨h.1.1, lt_trans h.1.2 (by exact_mod_cast (by omega : x₂ - 1 < x₂))⟩, h.2⟩
        · exact ⟨h.1, ⟨h.2.1, lt_trans h.2.2 (by exact_mod_cast (by omega : b₁ < y₂))⟩⟩
        · exact ⟨h.1, ⟨lt_trans (by exact_mod_cast (by omega : y₁ < b₂)) h.2.1, h.2.2⟩⟩
  · rw [Set.disjoint_left]
    intro p hp harr
    rw [mem_arrangement_iff] at harr
    obtain ⟨s, hs, hps⟩ := harr
    exact Set.disjoint_left.mp (hdisj s hs) hp hps
  · rintro ⟨px, py⟩ ⟨hcl, hnot⟩
    unfold notchedRightOpen at hnot
    rw [IsOpen.interior_eq ((hO1.union hO2).union hO3)] at hnot
    rw [closure_notchedRightOpen hx hb1 hb2 hb] at hcl
    have hbox := notchedRightClosed_subset_intRect hb1.le hb2.le hb.le hcl
    have hnot1 : ¬(px, py) ∈ intOpenRect x₁ (x₂ - 1) y₁ y₂ := fun h => hnot (Or.inl (Or.inl h))
    have hnot2 : ¬(px, py) ∈ intOpenRect x₁ x₂ y₁ b₁ := fun h => hnot (Or.inl (Or.inr h))
    have hnot3 : ¬(px, py) ∈ intOpenRect x₁ x₂ b₂ y₂ := fun h => hnot (Or.inr h)
    by_cases hx1 : px = (x₁ : ℝ)
    · rw [hx1]; exact hL py hbox.2.1 hbox.2.2
    · by_cases hy1 : py = (y₁ : ℝ)
      · rw [hy1]; exact hB px hbox.1.1 hbox.1.2
      · by_cases hy2 : py = (y₂ : ℝ)
        · rw [hy2]; exact hT px hbox.1.1 hbox.1.2
        · have hx1_lt : (x₁ : ℝ) < px := lt_of_le_of_ne hbox.1.1 (Ne.symm hx1)
          have hy1_lt : (y₁ : ℝ) < py := lt_of_le_of_ne hbox.2.1 (Ne.symm hy1)
          have hy2_lt : py < (y₂ : ℝ) := lt_of_le_of_ne hbox.2.2 hy2
          have hxge : ((x₂ - 1 : ℤ) : ℝ) ≤ px := by
            by_contra hlt; push Not at hlt
            exact hnot1 ⟨⟨hx1_lt, hlt⟩, ⟨hy1_lt, hy2_lt⟩⟩
          by_cases hx2 : px = (x₂ : ℝ)
          · rw [hx2]
            rcases hcl with (h | h) | h
            · have : ((x₂ - 1 : ℤ) : ℝ) < (x₂ : ℝ) := by exact_mod_cast (by omega : x₂ - 1 < x₂)
              linarith [h.1.2]
            · exact hRb py h.2.1 h.2.2
            · exact hRt py h.2.1 h.2.2
          · have hx2_lt : px < (x₂ : ℝ) := lt_of_le_of_ne hbox.1.2 hx2
            have hyge : (b₁ : ℝ) ≤ py := by
              by_contra hlt; push Not at hlt
              exact hnot2 ⟨⟨hx1_lt, hx2_lt⟩, ⟨hy1_lt, hlt⟩⟩
            have hyle : py ≤ (b₂ : ℝ) := by
              by_contra hlt; push Not at hlt
              exact hnot3 ⟨⟨hx1_lt, hx2_lt⟩, ⟨hlt, hy2_lt⟩⟩
            rcases hcl with (h | h) | h
            · have heq : px = ((x₂ - 1 : ℤ) : ℝ) := le_antisymm h.1.2 hxge
              rw [heq]; exact hNv py hyge hyle
            · have heq : py = (b₁ : ℝ) := le_antisymm h.2.2 hyge
              rw [heq]; exact hNb px hxge hbox.1.2
            · have heq : py = (b₂ : ℝ) := le_antisymm hyle h.2.1
              rw [heq]; exact hNt px hxge hbox.1.2

/-- Recognition criterion for a left-notched C-shaped bounded open face. -/
theorem notchedLeftOpen_mem_boundedOpenFaces {segs : SubdivisionInput}
    {x₁ x₂ y₁ y₂ b₁ b₂ : ℤ} (hx : x₁ + 1 < x₂) (hb1 : y₁ < b₁) (hb : b₁ < b₂) (hb2 : b₂ < y₂)
    (hdisj : ∀ s ∈ segs, Disjoint (notchedLeftOpen x₁ x₂ y₁ y₂ b₁ b₂)
      (Cslib.Orthogonal.segment s.1 s.2))
    (hR : ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x₂ : ℝ), y) ∈ arrangement segs)
    (hB : ∀ x : ℝ, (x₁ : ℝ) ≤ x → x ≤ (x₂ : ℝ) → (x, (y₁ : ℝ)) ∈ arrangement segs)
    (hT : ∀ x : ℝ, (x₁ : ℝ) ≤ x → x ≤ (x₂ : ℝ) → (x, (y₂ : ℝ)) ∈ arrangement segs)
    (hLb : ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (b₁ : ℝ) → ((x₁ : ℝ), y) ∈ arrangement segs)
    (hLt : ∀ y : ℝ, (b₂ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x₁ : ℝ), y) ∈ arrangement segs)
    (hNv : ∀ y : ℝ, (b₁ : ℝ) ≤ y → y ≤ (b₂ : ℝ) → (((x₁ + 1 : ℤ) : ℝ), y) ∈ arrangement segs)
    (hNb : ∀ x : ℝ, (x₁ : ℝ) ≤ x → x ≤ (((x₁ + 1 : ℤ) : ℝ)) → (x, (b₁ : ℝ)) ∈ arrangement segs)
    (hNt : ∀ x : ℝ, (x₁ : ℝ) ≤ x → x ≤ (((x₁ + 1 : ℤ) : ℝ)) → (x, (b₂ : ℝ)) ∈ arrangement segs) :
    notchedLeftOpen x₁ x₂ y₁ y₂ b₁ b₂ ∈ boundedOpenFaces segs := by
  have hO1 : IsOpen (intOpenRect (x₁ + 1) x₂ y₁ y₂) := isOpen_Ioo.prod isOpen_Ioo
  have hO2 : IsOpen (intOpenRect x₁ x₂ y₁ b₁) := isOpen_Ioo.prod isOpen_Ioo
  have hO3 : IsOpen (intOpenRect x₁ x₂ b₂ y₂) := isOpen_Ioo.prod isOpen_Ioo
  have hC1 : IsConnected (intOpenRect (x₁ + 1) x₂ y₁ y₂) :=
    (isConnected_Ioo (by exact_mod_cast (by omega : x₁ + 1 < x₂))).prod
      (isConnected_Ioo (by exact_mod_cast (by omega : y₁ < y₂)))
  have hC2 : IsConnected (intOpenRect x₁ x₂ y₁ b₁) :=
    (isConnected_Ioo (by exact_mod_cast (by omega : x₁ < x₂))).prod
      (isConnected_Ioo (by exact_mod_cast hb1))
  have hC3 : IsConnected (intOpenRect x₁ x₂ b₂ y₂) :=
    (isConnected_Ioo (by exact_mod_cast (by omega : x₁ < x₂))).prod
      (isConnected_Ioo (by exact_mod_cast hb2))
  have h12 : (intOpenRect (x₁ + 1) x₂ y₁ y₂ ∩ intOpenRect x₁ x₂ y₁ b₁).Nonempty := by
    refine ⟨((((x₁ + 1 : ℤ) : ℝ) + (x₂ : ℝ)) / 2, (((y₁ : ℝ) + (b₁ : ℝ)) / 2)), ?_, ?_⟩
    · have h1 : ((x₁ + 1 : ℤ) : ℝ) < (x₂ : ℝ) := by exact_mod_cast hx
      have h2 : (y₁ : ℝ) < (b₁ : ℝ) := by exact_mod_cast hb1
      have h3 : (b₁ : ℝ) < (y₂ : ℝ) := by exact_mod_cast (by omega : b₁ < y₂)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · have h1 : ((x₁ + 1 : ℤ) : ℝ) < (x₂ : ℝ) := by exact_mod_cast hx
      have h1' : (x₁ : ℝ) < ((x₁ + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : x₁ < x₁ + 1)
      have h2 : (y₁ : ℝ) < (b₁ : ℝ) := by exact_mod_cast hb1
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h13 : ((intOpenRect (x₁ + 1) x₂ y₁ y₂ ∪ intOpenRect x₁ x₂ y₁ b₁) ∩
      intOpenRect x₁ x₂ b₂ y₂).Nonempty := by
    refine ⟨((((x₁ + 1 : ℤ) : ℝ) + (x₂ : ℝ)) / 2, (((b₂ : ℝ) + (y₂ : ℝ)) / 2)), Or.inl ?_, ?_⟩
    · have h1 : ((x₁ + 1 : ℤ) : ℝ) < (x₂ : ℝ) := by exact_mod_cast hx
      have h2 : (y₁ : ℝ) < (b₂ : ℝ) := by exact_mod_cast (by omega : y₁ < b₂)
      have h3 : (b₂ : ℝ) < (y₂ : ℝ) := by exact_mod_cast hb2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · have h1 : ((x₁ + 1 : ℤ) : ℝ) < (x₂ : ℝ) := by exact_mod_cast hx
      have h1' : (x₁ : ℝ) < ((x₁ + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : x₁ < x₁ + 1)
      have h3 : (b₂ : ℝ) < (y₂ : ℝ) := by exact_mod_cast hb2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hConn : IsConnected (notchedLeftOpen x₁ x₂ y₁ y₂ b₁ b₂) :=
    IsConnected.union h13 (IsConnected.union h12 hC1 hC2) hC3
  apply mem_boundedOpenFaces_of_frontier
  · exact (hO1.union hO2).union hO3
  · exact hConn.nonempty
  · exact hConn
  · exact ((Metric.isBounded_Ioo (x₁ : ℝ) x₂).prod (Metric.isBounded_Ioo (y₁ : ℝ) y₂)).subset
      fun p hp => by
        rcases hp with (h | h) | h
        · exact ⟨⟨lt_trans (by exact_mod_cast (by omega : x₁ < x₁ + 1)) h.1.1, h.1.2⟩, h.2⟩
        · exact ⟨h.1, ⟨h.2.1, lt_trans h.2.2 (by exact_mod_cast (by omega : b₁ < y₂))⟩⟩
        · exact ⟨h.1, ⟨lt_trans (by exact_mod_cast (by omega : y₁ < b₂)) h.2.1, h.2.2⟩⟩
  · rw [Set.disjoint_left]
    intro p hp harr
    rw [mem_arrangement_iff] at harr
    obtain ⟨s, hs, hps⟩ := harr
    exact Set.disjoint_left.mp (hdisj s hs) hp hps
  · rintro ⟨px, py⟩ ⟨hcl, hnot⟩
    unfold notchedLeftOpen at hnot
    rw [IsOpen.interior_eq ((hO1.union hO2).union hO3)] at hnot
    rw [closure_notchedLeftOpen hx hb1 hb2 hb] at hcl
    have hbox := notchedLeftClosed_subset_intRect hb1.le hb2.le hb.le hcl
    have hnot1 : ¬(px, py) ∈ intOpenRect (x₁ + 1) x₂ y₁ y₂ := fun h => hnot (Or.inl (Or.inl h))
    have hnot2 : ¬(px, py) ∈ intOpenRect x₁ x₂ y₁ b₁ := fun h => hnot (Or.inl (Or.inr h))
    have hnot3 : ¬(px, py) ∈ intOpenRect x₁ x₂ b₂ y₂ := fun h => hnot (Or.inr h)
    by_cases hx2 : px = (x₂ : ℝ)
    · rw [hx2]; exact hR py hbox.2.1 hbox.2.2
    · by_cases hy1 : py = (y₁ : ℝ)
      · rw [hy1]; exact hB px hbox.1.1 hbox.1.2
      · by_cases hy2 : py = (y₂ : ℝ)
        · rw [hy2]; exact hT px hbox.1.1 hbox.1.2
        · have hx2_lt : px < (x₂ : ℝ) := lt_of_le_of_ne hbox.1.2 hx2
          have hy1_lt : (y₁ : ℝ) < py := lt_of_le_of_ne hbox.2.1 (Ne.symm hy1)
          have hy2_lt : py < (y₂ : ℝ) := lt_of_le_of_ne hbox.2.2 hy2
          have hxle : px ≤ ((x₁ + 1 : ℤ) : ℝ) := by
            by_contra hlt; push Not at hlt
            exact hnot1 ⟨⟨hlt, hx2_lt⟩, ⟨hy1_lt, hy2_lt⟩⟩
          by_cases hx1 : px = (x₁ : ℝ)
          · rw [hx1]
            rcases hcl with (h | h) | h
            · have : (x₁ : ℝ) < ((x₁ + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : x₁ < x₁ + 1)
              linarith [h.1.1]
            · exact hLb py h.2.1 h.2.2
            · exact hLt py h.2.1 h.2.2
          · have hx1_lt : (x₁ : ℝ) < px := lt_of_le_of_ne hbox.1.1 (Ne.symm hx1)
            have hyge : (b₁ : ℝ) ≤ py := by
              by_contra hlt; push Not at hlt
              exact hnot2 ⟨⟨hx1_lt, hx2_lt⟩, ⟨hy1_lt, hlt⟩⟩
            have hyle : py ≤ (b₂ : ℝ) := by
              by_contra hlt; push Not at hlt
              exact hnot3 ⟨⟨hx1_lt, hx2_lt⟩, ⟨hlt, hy2_lt⟩⟩
            rcases hcl with (h | h) | h
            · have heq : px = ((x₁ + 1 : ℤ) : ℝ) := le_antisymm hxle h.1.1
              rw [heq]; exact hNv py hyge hyle
            · have heq : py = (b₁ : ℝ) := le_antisymm h.2.2 hyge
              rw [heq]; exact hNb px hbox.1.1 hxle
            · have heq : py = (b₂ : ℝ) := le_antisymm hyle h.2.1
              rw [heq]; exact hNt px hbox.1.1 hxle

/-! ### 3. Explicit Faces of Variable and Clause Gadgets -/

/-- Pocket rectangle `k < 2m + 2` of variable gadget `i`: `s_k` inside `R₅` (`allFaces = false`)
or `b_k` straddling the shared wall of `(r_{3k}, r_{3k+1})` (`allFaces = true`). -/
@[expose] def domPocketCoords (allFaces : Bool) (m i k : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let xL := domXL m i
  let xR := domXR m i
  if k ≤ m then
    let xA := xL + 18 * (k : ℤ)
    if allFaces then (xA + 5, xA + 7, 14, 16)
    else (xA + 5, if k < m then xA + 7 else xR, 10, 12)
  else
    let q := 2 * m + 1 - k
    let xA := xL + 18 * (q : ℤ)
    if allFaces then (xA - 1, xA + 1, 2, 4)
    else (if 0 < q then xA - 1 else xL, xA + 1, 6, 8)

/-- Closed pocket rectangle `s_k` (for `allFaces = false`) or `b_k` (for `allFaces = true`). -/
@[expose] def domPocketRect (allFaces : Bool) (m i k : ℕ) : Set (ℝ × ℝ) :=
  let c := domPocketCoords allFaces m i k
  intRect c.1 c.2.1 c.2.2.1 c.2.2.2

/-- Open interior of the `k`-th pocket rectangle of variable gadget `i`. -/
@[expose] def domPocketOpen (allFaces : Bool) (m i k : ℕ) : Set (ℝ × ℝ) :=
  let c := domPocketCoords allFaces m i k
  intOpenRect c.1 c.2.1 c.2.2.1 c.2.2.2

/-- Center rectangle `R₅ = [xL, xR] × [6, 12]` (clean rectangle when `allFaces = true`). -/
@[expose] def domR5Rect (m i : ℕ) : Set (ℝ × ℝ) :=
  intRect (domXL m i) (domXR m i) 6 12

/-- Non-rectangular open face `R₅ \ ⋃ s_k` when `allFaces = false`. -/
@[expose] def domR5NotchedOpen (m i : ℕ) : Set (ℝ × ℝ) :=
  intOpenRect (domXL m i) (domXR m i) 6 12 \
    ⋃ k : Fin (2 * m + 2), domPocketRect false m i k.1

/-- Bounding box and notch specification `(x₁, x₂, y₁, y₂, notchKind)` for cycle face `u < 6m + 6`
of variable gadget `i`: `notchKind = 0` (plain rect), `1` (right-notched at `[14, 16]`), `2`
(left-notched at `[14, 16]`), `3` (left-notched at `[2, 4]`), `4` (right-notched at `[2, 4]`). -/
@[expose] def domCycleSpec (allFaces : Bool) (m i : ℕ) (topH botD : ℕ → ℤ) (u : ℕ) :
    ℤ × ℤ × ℤ × ℤ × ℕ :=
  let x0 := domX0 m i
  let xL := domXL m i
  let xR := domXR m i
  if u ≤ 3 * m then
    let xa := xL + 6 * (u : ℤ)
    let nk := if allFaces then (if u % 3 == 0 then 1 else if u % 3 == 1 then 2 else 0) else 0
    (xa, xa + 6, 12, topH u, nk)
  else if u = 3 * m + 1 then
    (xR, xR + 6, 9, 18, if allFaces then 2 else 0)
  else if u = 3 * m + 2 then
    (xR, xR + 6, 0, 9, 0)
  else if u ≤ 6 * m + 3 then
    let j := 6 * m + 3 - u
    let xa := xL + 6 * (j : ℤ)
    let nk := if allFaces then (if j % 3 == 0 then 3 else if j % 3 == 2 then 4 else 0) else 0
    (xa, xa + 6, botD j, 6, nk)
  else if u = 6 * m + 4 then
    (x0, xL, 0, 9, if allFaces then 4 else 0)
  else
    (x0, xL, 9, 18, 0)

/-- Open cycle face `u < 6m + 6` of variable gadget `i`. -/
@[expose] def domCycleOpenFrom (allFaces : Bool) (m i : ℕ) (topH botD : ℕ → ℤ) (u : ℕ) :
    Set (ℝ × ℝ) :=
  let s := domCycleSpec allFaces m i topH botD u
  match s.2.2.2.2 with
  | 1 => notchedRightOpen s.1 s.2.1 s.2.2.1 s.2.2.2.1 14 16
  | 2 => notchedLeftOpen s.1 s.2.1 s.2.2.1 s.2.2.2.1 14 16
  | 3 => notchedLeftOpen s.1 s.2.1 s.2.2.1 s.2.2.2.1 2 4
  | 4 => notchedRightOpen s.1 s.2.1 s.2.2.1 s.2.2.2.1 2 4
  | _ => intOpenRect s.1 s.2.1 s.2.2.1 s.2.2.2.1

/-- Closed cycle face `u < 6m + 6` of variable gadget `i`. -/
@[expose] def domCycleFaceFrom (allFaces : Bool) (m i : ℕ) (topH botD : ℕ → ℤ) (u : ℕ) :
    Set (ℝ × ℝ) :=
  let s := domCycleSpec allFaces m i topH botD u
  match s.2.2.2.2 with
  | 1 => notchedRightClosed s.1 s.2.1 s.2.2.1 s.2.2.2.1 14 16
  | 2 => notchedLeftClosed s.1 s.2.1 s.2.2.1 s.2.2.2.1 14 16
  | 3 => notchedLeftClosed s.1 s.2.1 s.2.2.1 s.2.2.2.1 2 4
  | 4 => notchedRightClosed s.1 s.2.1 s.2.2.1 s.2.2.2.1 2 4
  | _ => intRect s.1 s.2.1 s.2.2.1 s.2.2.2.1

/-- Cycle face `u < 6m + 6` of variable `i` inside `domSubdivision allFaces φ`. -/
@[expose] def domCycleFace (allFaces : Bool) (φ : RP3SATInstance) (i u : ℕ) : Set (ℝ × ℝ) :=
  domCycleFaceFrom allFaces φ.clauses.length i (domTopY φ i) (domBotY φ i) u

/-- Open cycle face `u < 6m + 6` of variable `i` inside `domSubdivision allFaces φ`. -/
@[expose] def domCycleOpen (allFaces : Bool) (φ : RP3SATInstance) (i u : ℕ) : Set (ℝ × ℝ) :=
  domCycleOpenFrom allFaces φ.clauses.length i (domTopY φ i) (domBotY φ i) u

/-- Closed horizontal clause rectangle `r_c`. -/
@[expose] def domClauseRect (φ : RP3SATInstance) (c : RP3SATClause) : Set (ℝ × ℝ) :=
  let m := φ.clauses.length
  let x1 := domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ)
  let x3 := domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6
  let hz : ℤ := (c.height : ℤ)
  if c.side then intRect x1 x3 (18 + 6 * hz) (21 + 6 * hz)
  else intRect x1 x3 (-(6 * hz) - 3) (-(6 * hz))

/-- Open horizontal clause rectangle `r_c`. -/
@[expose] def domClauseOpen (φ : RP3SATInstance) (c : RP3SATClause) : Set (ℝ × ℝ) :=
  let m := φ.clauses.length
  let x1 := domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ)
  let x3 := domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6
  let hz : ℤ := (c.height : ℤ)
  if c.side then intOpenRect x1 x3 (18 + 6 * hz) (21 + 6 * hz)
  else intOpenRect x1 x3 (-(6 * hz) - 3) (-(6 * hz))

lemma domPocketCoords_eq (allFaces : Bool) (m i k : ℕ) :
    domPocketCoords allFaces m i k =
      let xL := domXL m i; let xR := domXR m i
      if k ≤ m then
        let xA := xL + 18 * (k : ℤ)
        if allFaces then (xA + 5, xA + 7, 14, 16)
        else (xA + 5, if k < m then xA + 7 else xR, 10, 12)
      else
        let q := 2 * m + 1 - k; let xA := xL + 18 * (q : ℤ)
        if allFaces then (xA - 1, xA + 1, 2, 4)
        else (if 0 < q then xA - 1 else xL, xA + 1, 6, 8) := rfl
lemma domPocketRect_eq (allFaces : Bool) (m i k : ℕ) :
    domPocketRect allFaces m i k = let c := domPocketCoords allFaces m i k
      intRect c.1 c.2.1 c.2.2.1 c.2.2.2 := rfl
lemma domPocketOpen_eq (allFaces : Bool) (m i k : ℕ) :
    domPocketOpen allFaces m i k = let c := domPocketCoords allFaces m i k
      intOpenRect c.1 c.2.1 c.2.2.1 c.2.2.2 := rfl
lemma domCycleSpec_eq (allFaces : Bool) (m i : ℕ) (topH botD : ℕ → ℤ) (u : ℕ) :
    domCycleSpec allFaces m i topH botD u =
      let x0 := domX0 m i; let xL := domXL m i; let xR := domXR m i
      if u ≤ 3 * m then
        let xa := xL + 6 * (u : ℤ)
        let nk := if allFaces then (if u % 3 == 0 then 1 else if u % 3 == 1 then 2 else 0) else 0
        (xa, xa + 6, 12, topH u, nk)
      else if u = 3 * m + 1 then (xR, xR + 6, 9, 18, if allFaces then 2 else 0)
      else if u = 3 * m + 2 then (xR, xR + 6, 0, 9, 0)
      else if u ≤ 6 * m + 3 then
        let j := 6 * m + 3 - u; let xa := xL + 6 * (j : ℤ)
        let nk := if allFaces then (if j % 3 == 0 then 3 else if j % 3 == 2 then 4 else 0) else 0
        (xa, xa + 6, botD j, 6, nk)
      else if u = 6 * m + 4 then (x0, xL, 0, 9, if allFaces then 4 else 0)
      else (x0, xL, 9, 18, 0) := rfl
lemma domCycleOpenFrom_eq (allFaces : Bool) (m i : ℕ) (topH botD : ℕ → ℤ) (u : ℕ) :
    domCycleOpenFrom allFaces m i topH botD u =
      let s := domCycleSpec allFaces m i topH botD u
      match s.2.2.2.2 with
      | 1 => notchedRightOpen s.1 s.2.1 s.2.2.1 s.2.2.2.1 14 16
      | 2 => notchedLeftOpen s.1 s.2.1 s.2.2.1 s.2.2.2.1 14 16
      | 3 => notchedLeftOpen s.1 s.2.1 s.2.2.1 s.2.2.2.1 2 4
      | 4 => notchedRightOpen s.1 s.2.1 s.2.2.1 s.2.2.2.1 2 4
      | _ => intOpenRect s.1 s.2.1 s.2.2.1 s.2.2.2.1 := rfl
lemma domCycleFaceFrom_eq (allFaces : Bool) (m i : ℕ) (topH botD : ℕ → ℤ) (u : ℕ) :
    domCycleFaceFrom allFaces m i topH botD u =
      let s := domCycleSpec allFaces m i topH botD u
      match s.2.2.2.2 with
      | 1 => notchedRightClosed s.1 s.2.1 s.2.2.1 s.2.2.2.1 14 16
      | 2 => notchedLeftClosed s.1 s.2.1 s.2.2.1 s.2.2.2.1 14 16
      | 3 => notchedLeftClosed s.1 s.2.1 s.2.2.1 s.2.2.2.1 2 4
      | 4 => notchedRightClosed s.1 s.2.1 s.2.2.1 s.2.2.2.1 2 4
      | _ => intRect s.1 s.2.1 s.2.2.1 s.2.2.2.1 := rfl
lemma domCycleFace_eq (allFaces : Bool) (φ : RP3SATInstance) (i u : ℕ) :
    domCycleFace allFaces φ i u =
      domCycleFaceFrom allFaces φ.clauses.length i (domTopY φ i) (domBotY φ i) u := rfl
lemma domClauseRect_eq (φ : RP3SATInstance) (c : RP3SATClause) :
    domClauseRect φ c = let m := φ.clauses.length
      let x1 := domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ)
      let x3 := domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6
      let hz : ℤ := (c.height : ℤ)
      if c.side then intRect x1 x3 (18 + 6 * hz) (21 + 6 * hz)
      else intRect x1 x3 (-(6 * hz) - 3) (-(6 * hz)) := rfl
lemma domClauseOpen_eq (φ : RP3SATInstance) (c : RP3SATClause) :
    domClauseOpen φ c = let m := φ.clauses.length
      let x1 := domXL m c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ)
      let x3 := domXL m c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6
      let hz : ℤ := (c.height : ℤ)
      if c.side then intOpenRect x1 x3 (18 + 6 * hz) (21 + 6 * hz)
      else intOpenRect x1 x3 (-(6 * hz) - 3) (-(6 * hz)) := rfl

/-! ### 4. Coordinate Bounds, Port Uniqueness, and Subdivision Validity -/

lemma domX0_lt_of_lt {m i₁ i₂ : ℕ} (h : i₁ < i₂) : domXR m i₁ + 6 < domX0 m i₂ := by
  have hle : (i₁ : ℤ) + 1 ≤ (i₂ : ℤ) := by omega
  have hstr : 0 ≤ domStride m := by unfold domStride; omega
  have hmul : ((i₁ : ℤ) + 1) * domStride m ≤ (i₂ : ℤ) * domStride m :=
    mul_le_mul_of_nonneg_right hle hstr
  unfold domStride at hmul
  unfold domXR domXL domX0 domStride
  linarith

lemma domFaceIdx_le {m p : ℕ} (hp : p < m) (side pol : Bool) :
    domFaceIdx side p pol ≤ 3 * m := by
  unfold domFaceIdx; cases side <;> cases pol <;> simp <;> omega

lemma domFaceIdx_top_lt {m p : ℕ} (hp : p < m) (pol : Bool) :
    domFaceIdx true p pol < 3 * m := by
  unfold domFaceIdx; cases pol <;> simp <;> omega

lemma domFaceIdx_bot_ge {p : ℕ} (pol : Bool) : 2 ≤ domFaceIdx false p pol := by
  unfold domFaceIdx; cases pol <;> simp

lemma domFaceIdx_inj_port {side : Bool} {p₁ p₂ : ℕ} {pol₁ pol₂ : Bool}
    (h : domFaceIdx side p₁ pol₁ = domFaceIdx side p₂ pol₂) : p₁ = p₂ := by
  unfold domFaceIdx at h
  cases side <;> cases pol₁ <;> cases pol₂ <;> simp at h <;> omega

lemma domFaceIdx_lt_of_lt {side : Bool} {p₁ p₂ : ℕ} {pol₁ pol₂ : Bool} (hlt : p₁ < p₂) :
    domFaceIdx side p₁ pol₁ + 1 < domFaceIdx side p₂ pol₂ := by
  unfold domFaceIdx
  cases side <;> cases pol₁ <;> cases pol₂ <;> simp <;> omega

lemma domClausePol_v1 (c : RP3SATClause) : domClausePol c c.v1 = c.p1 := by
  simp [domClausePol]

lemma domClausePol_v2 {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {c : RP3SATClause}
    (hc : c ∈ φ.clauses) : domClausePol c c.v2 = c.p2 := by
  rcases hval.2.2.2.1 c hc with ⟨h12, _, _, _⟩
  simp [domClausePol, show c.v1 ≠ c.v2 by omega]

lemma domClausePol_v3 {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {c : RP3SATClause}
    (hc : c ∈ φ.clauses) : domClausePol c c.v3 = c.p3 := by
  rcases hval.2.2.2.1 c hc with ⟨h12, h23, _, _⟩
  simp [domClausePol, show c.v1 ≠ c.v3 by omega, show c.v2 ≠ c.v3 by omega]

/-- If `c ∈ φ.clauses` attaches to `(side, i, j)`, then `domLegHeight φ side i j = c.height`. -/
lemma domLegHeight_eq_of_clause {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) {i : ℕ} (ht : clauseTouches c i = true) :
    domLegHeight φ c.side i (domFaceIdx c.side (portRank φ i c) (domClausePol c i)) = c.height := by
  unfold domLegHeight
  set p := fun c' : RP3SATClause =>
    (c'.side == c.side) && clauseTouches c' i &&
    (domFaceIdx c.side (portRank φ i c') (domClausePol c' i) ==
      domFaceIdx c.side (portRank φ i c) (domClausePol c i))
  have hpc : p c = true := by simp [p, ht]
  have huniq : ∀ c' ∈ φ.clauses, p c' = true → c' = c := by
    intro c' hc' hpc'
    simp only [p, Bool.and_eq_true, beq_iff_eq] at hpc'
    by_contra hne
    exact portRank_ne_of_ne hval hc' hc hne hpc'.1.1 hpc'.1.2 ht (domFaceIdx_inj_port hpc'.2)
  have hfilt : φ.clauses.filter p = [c] := by
    have hnodup : (φ.clauses.filter p).Nodup := hval.2.2.1.filter p
    have hmem : c ∈ φ.clauses.filter p := List.mem_filter.mpr ⟨hc, hpc⟩
    have hsub : ∀ x ∈ φ.clauses.filter p, x = c := fun x hx =>
      huniq x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2
    cases hfl : φ.clauses.filter p with
    | nil => rw [hfl] at hmem; simp at hmem
    | cons a as =>
      have ha : a = c := hsub a (by rw [hfl]; exact List.mem_cons_self)
      subst ha
      cases as with
      | nil => rfl
      | cons b bs =>
        have hb : b = a := hsub b (by rw [hfl]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hfl, List.nodup_cons] at hnodup
        exact (hnodup.1 (hb ▸ List.mem_cons_self)).elim
  rw [hfilt]; simp

/-- If `domLegHeight φ side i j ≠ 0`, there is a unique clause `c ∈ φ.clauses` attaching to
`(side, i, j)` with `c.height = domLegHeight φ side i j`. -/
lemma exists_clause_of_domLegHeight_pos {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {side : Bool} {i j : ℕ} (hpos : 0 < domLegHeight φ side i j) :
    ∃ c ∈ φ.clauses, c.side = side ∧ clauseTouches c i = true ∧
      domFaceIdx side (portRank φ i c) (domClausePol c i) = j ∧
      domLegHeight φ side i j = c.height := by
  unfold domLegHeight at hpos
  set L := φ.clauses.filter fun c =>
    (c.side == side) && clauseTouches c i &&
    (domFaceIdx side (portRank φ i c) (domClausePol c i) == j)
  cases hL : L with
  | nil => rw [hL] at hpos; simp at hpos
  | cons c cs =>
    have hcL : c ∈ L := by rw [hL]; exact List.mem_cons_self
    obtain ⟨hc, hp⟩ := List.mem_filter.mp hcL
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    refine ⟨c, hc, hp.1.1, hp.1.2, hp.2, ?_⟩
    rw [← hp.2, ← hp.1.1]
    exact domLegHeight_eq_of_clause hval hc hp.1.2

lemma domTopY_ge_18 (φ : RP3SATInstance) (i j : ℕ) : 18 ≤ domTopY φ i j := by
  unfold domTopY; omega

lemma domBotY_le_0 (φ : RP3SATInstance) (i j : ℕ) : domBotY φ i j ≤ 0 := by
  unfold domBotY; omega

lemma domTopY_eq_18_of_ge {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i j : ℕ}
    (hj : 3 * φ.clauses.length ≤ j) : domTopY φ i j = 18 := by
  by_contra hne
  have hpos : 0 < domLegHeight φ true i j := by unfold domTopY at hne; omega
  obtain ⟨c, hc, _, _, hidx, _⟩ := exists_clause_of_domLegHeight_pos hval hpos
  have := domFaceIdx_top_lt (portRank_lt_length hval hc i) (domClausePol c i)
  omega

lemma domTopY_eq_18_of_mod_two {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i j : ℕ}
    (hj : j % 3 = 2) : domTopY φ i j = 18 := by
  by_contra hne
  have hpos : 0 < domLegHeight φ true i j := by unfold domTopY at hne; omega
  obtain ⟨c, hc, _, _, hidx, _⟩ := exists_clause_of_domLegHeight_pos hval hpos
  simp only [domFaceIdx, ↓reduceIte] at hidx; split_ifs at hidx <;> omega

lemma domBotY_eq_0_of_lt_two {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i j : ℕ}
    (hj : j < 2) : domBotY φ i j = 0 := by
  by_contra hne
  have hpos : 0 < domLegHeight φ false i j := by unfold domBotY at hne; omega
  obtain ⟨c, hc, _, _, hidx, _⟩ := exists_clause_of_domLegHeight_pos hval hpos
  have := domFaceIdx_bot_ge (p := portRank φ i c) (domClausePol c i)
  omega

lemma domBotY_eq_0_of_mod_one {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i j : ℕ}
    (hj : j % 3 = 1) : domBotY φ i j = 0 := by
  by_contra hne
  have hpos : 0 < domLegHeight φ false i j := by unfold domBotY at hne; omega
  obtain ⟨c, hc, _, _, hidx, _⟩ := exists_clause_of_domLegHeight_pos hval hpos
  simp only [domFaceIdx, Bool.false_eq_true, ↓reduceIte] at hidx; split_ifs at hidx <;> omega

lemma domVarSegsFrom_valid {allFaces : Bool} {m i : ℕ} {topH botD : ℕ → ℤ} :
    IsValidSubdivision (domVarSegsFrom allFaces m i topH botD) := by
  intro s hs
  unfold domVarSegsFrom at hs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range] at hs
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  have hxl : domXL m i = domX0 m i + 6 := rfl
  rcases hs with (((((hfr | ⟨j, _, hj⟩) | ⟨j, _, hj⟩) | ⟨q, hq, hqm⟩) | hend) | ⟨q, hq, hp⟩)
  · rcases hfr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact axisAligned_hSeg (by omega) | exact axisAligned_vSeg (by omega)
  · rcases hj with rfl | hj
    · exact axisAligned_hSeg (by omega)
    · split_ifs at hj with hh
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> exact axisAligned_vSeg (by omega)
      · simp at hj
  · rcases hj with rfl | hj
    · exact axisAligned_hSeg (by omega)
    · split_ifs at hj with hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> exact axisAligned_vSeg (by omega)
      · simp at hj
  · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hqm
    · rcases hqm with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
        exact axisAligned_vSeg (by omega)
    · rcases hqm with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl) <;>
        exact axisAligned_vSeg (by omega)
  · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hend
    · rcases hend with (rfl | rfl) | (rfl | rfl) <;> exact axisAligned_vSeg (by omega)
    · rcases hend with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> exact axisAligned_vSeg (by omega)
  · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hp
    · rcases hp with hp | hp
      · exact isValidSubdivision_rectSegs (by split_ifs <;> omega) (by omega) s hp
      · exact isValidSubdivision_rectSegs (by split_ifs <;> omega) (by omega) s hp
    · rcases hp with hp | hp
      · exact isValidSubdivision_rectSegs (by omega) (by omega) s hp
      · exact isValidSubdivision_rectSegs (by omega) (by omega) s hp

theorem domStandaloneVarSegs_valid (allFaces : Bool) (m : ℕ) :
    IsValidSubdivision (domStandaloneVarSegs allFaces m) :=
  domVarSegsFrom_valid

theorem domSubdivision_valid (allFaces : Bool) {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) :
    IsValidSubdivision (domSubdivision allFaces φ) := by
  intro s hs
  simp only [domSubdivision, List.mem_append, List.mem_flatMap, List.mem_range] at hs
  rcases hs with ⟨i, _, hi⟩ | ⟨c, hc, hcs⟩
  · exact domVarSegsFrom_valid s hi
  · unfold domClauseSegs at hcs
    have hv := hval.2.2.2.1 c hc
    have hx13 : domXL φ.clauses.length c.v1 +
        6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ) <
        domXL φ.clauses.length c.v3 +
        6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6 := by
      have h1 := domFaceIdx_le (portRank_lt_length hval hc c.v1) c.side c.p1
      have hlt := domX0_lt_of_lt (m := φ.clauses.length) (lt_trans hv.1 hv.2.1)
      unfold domXR at hlt; unfold domXL at hlt ⊢; omega
    split_ifs at hcs <;> exact isValidSubdivision_rectSegs (by omega) (by omega) s hcs

/-! ### 5. Unified Face Recognition on Variable Gadgets and Full Subdivisions -/

/-- Predicate expressing that `segs` embeds variable gadget `i` with heights `topH`/`botD` without
any external segment intruding into `[x0_i, xR_i + 6] × [0, 18]` or any extended leg of `i`. -/
@[expose] def DomVarEmbedded (allFaces : Bool) (m i : ℕ) (topH botD : ℕ → ℤ)
    (segs : SubdivisionInput) : Prop :=
  1 ≤ m ∧ (∀ j, 18 ≤ topH j) ∧ (∀ j, botD j ≤ 0) ∧
  topH (3 * m) = 18 ∧ botD 0 = 0 ∧
  (∀ j, j % 3 = 2 → topH j = 18) ∧ (∀ j, j % 3 = 1 → botD j = 0) ∧
  (∀ s ∈ domVarSegsFrom allFaces m i topH botD, s ∈ segs) ∧
  (∀ s ∈ segs, s ∉ domVarSegsFrom allFaces m i topH botD →
    Disjoint (intOpenRect (domX0 m i) (domXR m i + 6) 0 18) (Cslib.Orthogonal.segment s.1 s.2) ∧
    (∀ j ≤ 3 * m,
      Disjoint (intOpenRect (domXL m i + 6 * (j : ℤ)) (domXL m i + 6 * (j : ℤ) + 6) 12 (topH j))
        (Cslib.Orthogonal.segment s.1 s.2)) ∧
    (∀ j ≤ 3 * m,
      Disjoint (intOpenRect (domXL m i + 6 * (j : ℤ)) (domXL m i + 6 * (j : ℤ) + 6) (botD j) 6)
        (Cslib.Orthogonal.segment s.1 s.2)))

lemma domVarEmbedded_standalone {allFaces : Bool} {m : ℕ} (hm : 1 ≤ m) :
    DomVarEmbedded allFaces m 0 (fun _ => 18) (fun _ => 0) (domStandaloneVarSegs allFaces m) :=
  ⟨hm, fun _ => le_rfl, fun _ => le_rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ h => h, fun _ h hnot => (hnot h).elim⟩

lemma domVarSegsFrom_xBounds {allFaces : Bool} {m i : ℕ} {topH botD : ℕ → ℤ}
    {s : SegmentInput} (hs : s ∈ domVarSegsFrom allFaces m i topH botD) :
    domX0 m i ≤ s.1.1 ∧ s.1.1 ≤ domXR m i + 6 ∧
    domX0 m i ≤ s.2.1 ∧ s.2.1 ≤ domXR m i + 6 := by
  unfold domVarSegsFrom at hs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range] at hs
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  have hxl : domXL m i = domX0 m i + 6 := rfl
  rcases hs with (((((hfr | ⟨j, hj, h⟩) | ⟨j, hj, h⟩) | ⟨q, hq, h⟩) | h) | ⟨q, hq, h⟩)
  · rcases hfr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hSeg_eq, vSeg_eq] <;> omega
  · rcases h with rfl | h
    · simp only [hSeg_eq]; omega
    · split_ifs at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp only [vSeg_eq] <;> omega
      · simp at h
  · rcases h with rfl | h
    · simp only [hSeg_eq]; omega
    · split_ifs at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp only [vSeg_eq] <;> omega
      · simp at h
  · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at h
    · rcases h with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;> simp only [vSeg_eq] <;> omega
    · rcases h with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl) <;>
        simp only [vSeg_eq] <;> omega
  · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at h
    · rcases h with (rfl | rfl) | (rfl | rfl) <;> simp only [vSeg_eq] <;> omega
    · rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp only [vSeg_eq] <;> omega
  · cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append,
      mem_rectSegs_iff] at h
    · rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        simp only [hSeg_eq, vSeg_eq] <;> (try split_ifs) <;> omega
    · rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
        simp only [hSeg_eq, vSeg_eq] <;> omega

private lemma domClauseSeg_disjoint_leg {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) {i j : ℕ} (hj : j ≤ 3 * φ.clauses.length)
    {s : SegmentInput} (hs : s ∈ domClauseSegs φ c) :
    Disjoint (intOpenRect (domX0 φ.clauses.length i) (domXR φ.clauses.length i + 6) 0 18)
      (Cslib.Orthogonal.segment s.1 s.2) ∧
    Disjoint (intOpenRect (domXL φ.clauses.length i + 6 * (j : ℤ))
        (domXL φ.clauses.length i + 6 * (j : ℤ) + 6) 12 (domTopY φ i j))
      (Cslib.Orthogonal.segment s.1 s.2) ∧
    Disjoint (intOpenRect (domXL φ.clauses.length i + 6 * (j : ℤ))
        (domXL φ.clauses.length i + 6 * (j : ℤ) + 6) (domBotY φ i j) 6)
      (Cslib.Orthogonal.segment s.1 s.2) := by
  have hm := hval.2.1
  have hcv := hval.2.2.2.1 c hc
  have h1le := domFaceIdx_le (portRank_lt_length hval hc c.v1) c.side c.p1
  have h3le := domFaceIdx_le (portRank_lt_length hval hc c.v3) c.side c.p3
  have hx13 : domXL φ.clauses.length c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ) <
      domXL φ.clauses.length c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6 := by
    have hlt := domX0_lt_of_lt (m := φ.clauses.length) (lt_trans hcv.1 hcv.2.1)
    unfold domXR at hlt; unfold domXL at hlt ⊢; omega
  have hsep_leg : ∀ (side : Bool) (hpos : 0 < domLegHeight φ side i j),
      side = c.side →
      domLegHeight φ side i j ≤ c.height ∨
      domXL φ.clauses.length i + 6 * (j : ℤ) + 6 ≤
        domXL φ.clauses.length c.v1 + 6 * (domFaceIdx c.side (portRank φ c.v1 c) c.p1 : ℤ) ∨
      domXL φ.clauses.length c.v3 + 6 * (domFaceIdx c.side (portRank φ c.v3 c) c.p3 : ℤ) + 6 ≤
        domXL φ.clauses.length i + 6 * (j : ℤ) := by
    intro side hpos hsd
    subst hsd
    obtain ⟨c', hc', hcs', ht', hidx', hheq⟩ := exists_clause_of_domLegHeight_pos hval hpos
    by_cases hle : c'.height ≤ c.height
    · left; omega
    · right
      have hlt : c.height < c'.height := by omega
      have hnc := rp3_clause_nonCrossing_port hval hc hc' hcs'.symm hlt ht'
      rcases hnc with hvlt | ⟨rfl, hplt⟩ | ⟨rfl, hpgt⟩ | hvgt
      · left
        have hltX := domX0_lt_of_lt (m := φ.clauses.length) hvlt
        unfold domXR at hltX; unfold domXL at hltX ⊢; omega
      · left
        have hfl := domFaceIdx_lt_of_lt (side := c.side)
          (pol₁ := domClausePol c' c.v1) (pol₂ := c.p1) hplt
        rw [hidx'] at hfl; omega
      · right
        have hfl := domFaceIdx_lt_of_lt (side := c.side)
          (pol₁ := c.p3) (pol₂ := domClausePol c' c.v3) hpgt
        rw [hidx'] at hfl; omega
      · right
        have hltX := domX0_lt_of_lt (m := φ.clauses.length) hvgt
        unfold domXR at hltX; unfold domXL at hltX ⊢; omega
  unfold domClauseSegs at hs
  cases hcs : c.side <;> simp only [hcs, Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs
  · rw [hcs] at hx13
    have htop_ge := domTopY_ge_18 φ i j
    have hbot_le := domBotY_le_0 φ i j
    have hbot_disj : -(6 * (c.height : ℤ)) ≤ domBotY φ i j ∨
        domXL φ.clauses.length i + 6 * (j : ℤ) + 6 ≤
          domXL φ.clauses.length c.v1 + 6 * (domFaceIdx false (portRank φ c.v1 c) c.p1 : ℤ) ∨
        domXL φ.clauses.length c.v3 + 6 * (domFaceIdx false (portRank φ c.v3 c) c.p3 : ℤ) + 6 ≤
          domXL φ.clauses.length i + 6 * (j : ℤ) := by
      by_cases h0 : domLegHeight φ false i j = 0
      · left; unfold domBotY; omega
      · rcases hsep_leg false (by omega) hcs.symm with h | h | h
        · left; unfold domBotY; omega
        · right; left; rwa [hcs] at h
        · right; right; rwa [hcs] at h
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨disjoint_intOpenRect_hSeg (by omega) (by omega),
        disjoint_intOpenRect_hSeg (by omega) (by omega),
        disjoint_intOpenRect_hSeg (by omega) (by omega)⟩
    · exact ⟨disjoint_intOpenRect_hSeg (by omega) (by omega),
        disjoint_intOpenRect_hSeg (by omega) (by omega),
        disjoint_intOpenRect_hSeg (by omega) (by omega)⟩
    · exact ⟨disjoint_intOpenRect_vSeg (by omega) (by omega),
        disjoint_intOpenRect_vSeg (by omega) (by omega),
        disjoint_intOpenRect_vSeg (by omega) (by omega)⟩
    · exact ⟨disjoint_intOpenRect_vSeg (by omega) (by omega),
        disjoint_intOpenRect_vSeg (by omega) (by omega),
        disjoint_intOpenRect_vSeg (by omega) (by omega)⟩
  · rw [hcs] at hx13
    have htop_ge := domTopY_ge_18 φ i j
    have hbot_le := domBotY_le_0 φ i j
    have htop_disj : domTopY φ i j ≤ 18 + 6 * (c.height : ℤ) ∨
        domXL φ.clauses.length i + 6 * (j : ℤ) + 6 ≤
          domXL φ.clauses.length c.v1 + 6 * (domFaceIdx true (portRank φ c.v1 c) c.p1 : ℤ) ∨
        domXL φ.clauses.length c.v3 + 6 * (domFaceIdx true (portRank φ c.v3 c) c.p3 : ℤ) + 6 ≤
          domXL φ.clauses.length i + 6 * (j : ℤ) := by
      by_cases h0 : domLegHeight φ true i j = 0
      · left; unfold domTopY; omega
      · rcases hsep_leg true (by omega) hcs.symm with h | h | h
        · left; unfold domTopY; omega
        · right; left; rwa [hcs] at h
        · right; right; rwa [hcs] at h
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨disjoint_intOpenRect_hSeg (by omega) (by omega),
        disjoint_intOpenRect_hSeg (by omega) (by omega),
        disjoint_intOpenRect_hSeg (by omega) (by omega)⟩
    · exact ⟨disjoint_intOpenRect_hSeg (by omega) (by omega),
        disjoint_intOpenRect_hSeg (by omega) (by omega),
        disjoint_intOpenRect_hSeg (by omega) (by omega)⟩
    · exact ⟨disjoint_intOpenRect_vSeg (by omega) (by omega),
        disjoint_intOpenRect_vSeg (by omega) (by omega),
        disjoint_intOpenRect_vSeg (by omega) (by omega)⟩
    · exact ⟨disjoint_intOpenRect_vSeg (by omega) (by omega),
        disjoint_intOpenRect_vSeg (by omega) (by omega),
        disjoint_intOpenRect_vSeg (by omega) (by omega)⟩

lemma domVarEmbedded_subdivision {allFaces : Bool} {φ : RP3SATInstance}
    (hval : IsValidRP3SAT φ) {i : ℕ} (hi : i < φ.numVars) :
    DomVarEmbedded allFaces φ.clauses.length i (domTopY φ i) (domBotY φ i)
      (domSubdivision allFaces φ) := by
  refine ⟨hval.2.1, domTopY_ge_18 φ i, domBotY_le_0 φ i,
    domTopY_eq_18_of_ge hval le_rfl, domBotY_eq_0_of_lt_two hval (by omega),
    fun j hj => domTopY_eq_18_of_mod_two hval hj,
    fun j hj => domBotY_eq_0_of_mod_one hval hj, ?_, ?_⟩
  · intro s hs
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hs⟩)
  · intro s hs hnot
    simp only [domSubdivision, List.mem_append, List.mem_flatMap, List.mem_range] at hs
    rcases hs with ⟨i', _, hi'⟩ | ⟨c, hc, hcs⟩
    · have hne : i' ≠ i := fun h => hnot (h ▸ hi')
      have hxb := domVarSegsFrom_xBounds hi'
      have hsval := domVarSegsFrom_valid (allFaces := allFaces) (m := φ.clauses.length) (i := i')
        (topH := domTopY φ i') (botD := domBotY φ i') s hi'
      have hsep : ∀ {x₁ x₂ y₁ y₂ : ℤ}, domX0 φ.clauses.length i ≤ x₁ →
          x₂ ≤ domXR φ.clauses.length i + 6 →
          Disjoint (intOpenRect x₁ x₂ y₁ y₂) (Cslib.Orthogonal.segment s.1 s.2) := by
        intro x₁ x₂ y₁ y₂ hx₁ hx₂
        rw [Set.disjoint_left]
        intro p hp hps
        have hbox : min (s.1.1 : ℝ) (s.2.1 : ℝ) ≤ p.1 ∧ p.1 ≤ max (s.1.1 : ℝ) (s.2.1 : ℝ) := by
          rcases hsval.1 with hv | hh
          · have hseg : Cslib.Orthogonal.segment s.1 s.2 =
                _root_.segment ℝ ((s.1.1 : ℝ), (s.1.2 : ℝ)) ((s.1.1 : ℝ), (s.2.2 : ℝ)) := by
              change _root_.segment ℝ ((s.1.1 : ℝ), (s.1.2 : ℝ)) ((s.2.1 : ℝ), (s.2.2 : ℝ)) = _
              rw [hv]
            rw [hseg, mem_vertical] at hps
            rw [hps.1, hv, min_self, max_self]; exact ⟨le_rfl, le_rfl⟩
          · have hseg : Cslib.Orthogonal.segment s.1 s.2 =
                _root_.segment ℝ ((s.1.1 : ℝ), (s.1.2 : ℝ)) ((s.2.1 : ℝ), (s.1.2 : ℝ)) := by
              change _root_.segment ℝ ((s.1.1 : ℝ), (s.1.2 : ℝ)) ((s.2.1 : ℝ), (s.2.2 : ℝ)) = _
              rw [hh]
            rw [hseg, mem_horizontal] at hps
            exact hps.2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hltX := domX0_lt_of_lt (m := φ.clauses.length) hlt
          have h1 : (s.1.1 : ℝ) ≤ ((domXR φ.clauses.length i' + 6 : ℤ) : ℝ) := by
            exact_mod_cast hxb.2.1
          have h2 : (s.2.1 : ℝ) ≤ ((domXR φ.clauses.length i' + 6 : ℤ) : ℝ) := by
            exact_mod_cast hxb.2.2.2
          have h3 : ((domXR φ.clauses.length i' + 6 : ℤ) : ℝ) < (x₁ : ℝ) := by
            exact_mod_cast (by omega : domXR φ.clauses.length i' + 6 < x₁)
          linarith [hp.1.1, hbox.2, max_le h1 h2]
        · have hltX := domX0_lt_of_lt (m := φ.clauses.length) hgt
          have h1 : (domX0 φ.clauses.length i' : ℝ) ≤ (s.1.1 : ℝ) := by exact_mod_cast hxb.1
          have h2 : (domX0 φ.clauses.length i' : ℝ) ≤ (s.2.1 : ℝ) := by exact_mod_cast hxb.2.2.1
          have h3 : (x₂ : ℝ) < (domX0 φ.clauses.length i' : ℝ) := by
            exact_mod_cast (by omega : x₂ < domX0 φ.clauses.length i')
          linarith [hp.1.2, hbox.1, le_min h1 h2]
      have hxr : domXR φ.clauses.length i =
          domXL φ.clauses.length i + 6 * (3 * (φ.clauses.length : ℤ) + 1) := rfl
      have hxl : domXL φ.clauses.length i = domX0 φ.clauses.length i + 6 := rfl
      exact ⟨hsep le_rfl le_rfl,
        fun j hj => hsep (by omega) (by omega),
        fun j hj => hsep (by omega) (by omega)⟩
    · refine ⟨(domClauseSeg_disjoint_leg hval hc (j := 0) (by omega) hcs).1,
        fun j hj => (domClauseSeg_disjoint_leg hval hc hj hcs).2.1,
        fun j hj => (domClauseSeg_disjoint_leg hval hc hj hcs).2.2⟩

/-- Helper: disjointness of an open rectangle `intOpenRect x₁ x₂ y₁ y₂` from all segments of
`domVarSegsFrom allFaces m i topH botD` when given explicit separation checks against the 6
segment families. -/
lemma disjoint_domVarSegsFrom_of_checks {allFaces : Bool} {m i : ℕ} {topH botD : ℕ → ℤ}
    {x₁ x₂ y₁ y₂ : ℤ}
    (hframe : ∀ s ∈ [vSeg (domX0 m i) 0 18, vSeg (domXR m i + 6) 0 18,
      hSeg (domX0 m i) (domXL m i) 0, hSeg (domX0 m i) (domXL m i) 9,
      hSeg (domX0 m i) (domXL m i) 18, hSeg (domXR m i) (domXR m i + 6) 0,
      hSeg (domXR m i) (domXR m i + 6) 9, hSeg (domXR m i) (domXR m i + 6) 18,
      hSeg (domXL m i) (domXR m i) 6, hSeg (domXL m i) (domXR m i) 12,
      vSeg (domXL m i) 6 12, vSeg (domXR m i) 6 12],
      Disjoint (intOpenRect x₁ x₂ y₁ y₂) (Cslib.Orthogonal.segment s.1 s.2))
    (htop : ∀ j < 3 * m + 1,
      (topH j ≤ y₁ ∨ y₂ ≤ topH j ∨ domXL m i + 6 * (j : ℤ) + 6 ≤ x₁ ∨
        x₂ ≤ domXL m i + 6 * (j : ℤ)) ∧
      (18 < topH j →
        (domXL m i + 6 * (j : ℤ) ≤ x₁ ∨ x₂ ≤ domXL m i + 6 * (j : ℤ) ∨
          topH j ≤ y₁ ∨ y₂ ≤ 18) ∧
        (domXL m i + 6 * (j : ℤ) + 6 ≤ x₁ ∨ x₂ ≤ domXL m i + 6 * (j : ℤ) + 6 ∨
          topH j ≤ y₁ ∨ y₂ ≤ 18)))
    (hbot : ∀ j < 3 * m + 1,
      (botD j ≤ y₁ ∨ y₂ ≤ botD j ∨ domXL m i + 6 * (j : ℤ) + 6 ≤ x₁ ∨
        x₂ ≤ domXL m i + 6 * (j : ℤ)) ∧
      (botD j < 0 →
        (domXL m i + 6 * (j : ℤ) ≤ x₁ ∨ x₂ ≤ domXL m i + 6 * (j : ℤ) ∨
          0 ≤ y₁ ∨ y₂ ≤ botD j) ∧
        (domXL m i + 6 * (j : ℤ) + 6 ≤ x₁ ∨ x₂ ≤ domXL m i + 6 * (j : ℤ) + 6 ∨
          0 ≤ y₁ ∨ y₂ ≤ botD j)))
    (hwalls : ∀ t ≤ 3 * m + 1,
      (domXL m i + 6 * (t : ℤ) ≤ x₁ ∨ x₂ ≤ domXL m i + 6 * (t : ℤ) ∨ 18 ≤ y₁ ∨ y₂ ≤ 12) ∧
      (domXL m i + 6 * (t : ℤ) ≤ x₁ ∨ x₂ ≤ domXL m i + 6 * (t : ℤ) ∨ 6 ≤ y₁ ∨ y₂ ≤ 0))
    (hpockets : ∀ q ≤ m,
      if allFaces then
        (x₂ ≤ domXL m i + 18 * (q : ℤ) + 5 ∨ domXL m i + 18 * (q : ℤ) + 7 ≤ x₁ ∨
          y₂ ≤ 14 ∨ 16 ≤ y₁ ∨
          (domXL m i + 18 * (q : ℤ) + 5 ≤ x₁ ∧ x₂ ≤ domXL m i + 18 * (q : ℤ) + 7 ∧
            14 ≤ y₁ ∧ y₂ ≤ 16)) ∧
        (x₂ ≤ domXL m i + 18 * (q : ℤ) - 1 ∨ domXL m i + 18 * (q : ℤ) + 1 ≤ x₁ ∨
          y₂ ≤ 2 ∨ 4 ≤ y₁ ∨
          (domXL m i + 18 * (q : ℤ) - 1 ≤ x₁ ∧ x₂ ≤ domXL m i + 18 * (q : ℤ) + 1 ∧
            2 ≤ y₁ ∧ y₂ ≤ 4))
      else
        (let r := if q < m then domXL m i + 18 * (q : ℤ) + 7 else domXR m i
         x₂ ≤ domXL m i + 18 * (q : ℤ) + 5 ∨ r ≤ x₁ ∨ y₂ ≤ 10 ∨ 12 ≤ y₁ ∨
          (domXL m i + 18 * (q : ℤ) + 5 ≤ x₁ ∧ x₂ ≤ r ∧ 10 ≤ y₁ ∧ y₂ ≤ 12)) ∧
        (let l := if 0 < q then domXL m i + 18 * (q : ℤ) - 1 else domXL m i
         x₂ ≤ l ∨ domXL m i + 18 * (q : ℤ) + 1 ≤ x₁ ∨ y₂ ≤ 6 ∨ 8 ≤ y₁ ∨
          (l ≤ x₁ ∧ x₂ ≤ domXL m i + 18 * (q : ℤ) + 1 ∧ 6 ≤ y₁ ∧ y₂ ≤ 8)))
    {s : SegmentInput} (hs : s ∈ domVarSegsFrom allFaces m i topH botD) :
    Disjoint (intOpenRect x₁ x₂ y₁ y₂) (Cslib.Orthogonal.segment s.1 s.2) := by
  have hrect_disj : ∀ {a b c d : ℤ}, a ≤ b → c ≤ d →
      (x₂ ≤ a ∨ b ≤ x₁ ∨ y₂ ≤ c ∨ d ≤ y₁ ∨ (a ≤ x₁ ∧ x₂ ≤ b ∧ c ≤ y₁ ∧ y₂ ≤ d)) →
      ∀ seg ∈ rectSegs a b c d,
        Disjoint (intOpenRect x₁ x₂ y₁ y₂) (Cslib.Orthogonal.segment seg.1 seg.2) := by
    intro a b c d hab hcd hchk seg hseg
    simp only [mem_rectSegs_iff] at hseg
    rcases hseg with rfl | rfl | rfl | rfl
    · exact disjoint_intOpenRect_hSeg hab (by omega)
    · exact disjoint_intOpenRect_hSeg hab (by omega)
    · exact disjoint_intOpenRect_vSeg hcd (by omega)
    · exact disjoint_intOpenRect_vSeg hcd (by omega)
  unfold domVarSegsFrom at hs
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hs
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  rcases hs with (((((hfr | ⟨j, hj, h⟩) | ⟨j, hj, h⟩) | ⟨q, hq, h⟩) | h) | ⟨q, hq, h⟩)
  · exact hframe s hfr
  · simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact disjoint_intOpenRect_hSeg (by omega) (htop j hj).1
    · split_ifs at h with hh
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact disjoint_intOpenRect_vSeg (by omega) ((htop j hj).2 hh).1
        · exact disjoint_intOpenRect_vSeg (by omega) ((htop j hj).2 hh).2
      · simp at h
  · simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact disjoint_intOpenRect_hSeg (by omega) (hbot j hj).1
    · split_ifs at h with hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact disjoint_intOpenRect_vSeg (by omega) ((hbot j hj).2 hd).1
        · exact disjoint_intOpenRect_vSeg (by omega) ((hbot j hj).2 hd).2
      · simp at h
  · have hwA := hwalls (3 * q) (by omega)
    have hwB := hwalls (3 * q + 1) (by omega)
    have hwC := hwalls (3 * q + 2) (by omega)
    cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at h
    · rcases h with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;>
        exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · rcases h with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl) <;>
        exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  · have hwA := hwalls (3 * m) (by omega)
    have hwR := hwalls (3 * m + 1) (by omega)
    cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at h
    · rcases h with (rfl | rfl) | (rfl | rfl) <;>
        exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  · have hp := hpockets q (by omega)
    cases hAF : allFaces <;>
      simp only [hAF, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h hp
    · rcases h with h | h
      · exact hrect_disj (by split_ifs <;> omega) (by omega) hp.1 s h
      · exact hrect_disj (by split_ifs <;> omega) (by omega) hp.2 s h
    · rcases h with h | h
      · exact hrect_disj (by omega) (by omega) hp.1 s h
      · exact hrect_disj (by omega) (by omega) hp.2 s h

lemma domPocket_mem_of_embedded {allFaces : Bool} {m i k : ℕ} {topH botD : ℕ → ℤ}
    {segs : SubdivisionInput} (hemb : DomVarEmbedded allFaces m i topH botD segs)
    (hk : k < 2 * m + 2) :
    domPocketOpen allFaces m i k ∈ boundedOpenFaces segs ∧
    domPocketRect allFaces m i k ∈ rectFaces segs := by
  rcases hemb with ⟨hm, htop, hbot, _, _, _, _, hvar, hext⟩
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  have hxl : domXL m i = domX0 m i + 6 := rfl
  have hmem_rect : ∀ {a b c d : ℤ}, a < b → c < d →
      domX0 m i ≤ a → b ≤ domXR m i + 6 → 0 ≤ c → d ≤ 18 →
      (∀ s ∈ rectSegs a b c d, s ∈ domVarSegsFrom allFaces m i topH botD) →
      (∀ s ∈ domVarSegsFrom allFaces m i topH botD,
        Disjoint (intOpenRect a b c d) (Cslib.Orthogonal.segment s.1 s.2)) →
      intOpenRect a b c d ∈ boundedOpenFaces segs ∧ intRect a b c d ∈ rectFaces segs := by
    intro a b c d hab hcd ha hb hc hd hrec hdv
    have hdisj : ∀ s ∈ segs, Disjoint (intOpenRect a b c d) (Cslib.Orthogonal.segment s.1 s.2) := by
      intro s hs
      by_cases hvs : s ∈ domVarSegsFrom allFaces m i topH botD
      · exact hdv s hvs
      · apply Disjoint.mono_left _ (hext s hs hvs).1
        intro p hp
        exact ⟨⟨lt_of_le_of_lt (by exact_mod_cast ha) hp.1.1,
          lt_of_lt_of_le hp.1.2 (by exact_mod_cast hb)⟩,
          ⟨lt_of_le_of_lt (by exact_mod_cast hc) hp.2.1,
           lt_of_lt_of_le hp.2.2 (by exact_mod_cast hd)⟩⟩
    have hL : ∀ y : ℝ, (c : ℝ) ≤ y → y ≤ (d : ℝ) → ((a : ℝ), y) ∈ arrangement segs :=
      fun y hy1 hy2 =>
        mem_arrangement_of_vSeg (hvar _ (hrec _ (by simp [mem_rectSegs_iff]))) hcd.le hy1 hy2
    have hR : ∀ y : ℝ, (c : ℝ) ≤ y → y ≤ (d : ℝ) → ((b : ℝ), y) ∈ arrangement segs :=
      fun y hy1 hy2 =>
        mem_arrangement_of_vSeg (hvar _ (hrec _ (by simp [mem_rectSegs_iff]))) hcd.le hy1 hy2
    have hB : ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → (x, (c : ℝ)) ∈ arrangement segs :=
      fun x hx1 hx2 =>
        mem_arrangement_of_hSeg (hvar _ (hrec _ (by simp [mem_rectSegs_iff]))) hab.le hx1 hx2
    have hT : ∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → (x, (d : ℝ)) ∈ arrangement segs :=
      fun x hx1 hx2 =>
        mem_arrangement_of_hSeg (hvar _ (hrec _ (by simp [mem_rectSegs_iff]))) hab.le hx1 hx2
    exact ⟨intOpenRect_mem_boundedOpenFaces hab hcd hdisj hL hR hB hT,
      intRect_mem_rectFaces hab hcd hdisj hL hR hB hT⟩
  have hmem_pocket_seg : ∀ (q : ℕ), q ≤ m →
      (if allFaces then
        (∀ s ∈ rectSegs (domXL m i + 18 * (q : ℤ) + 5) (domXL m i + 18 * (q : ℤ) + 7) 14 16,
          s ∈ domVarSegsFrom true m i topH botD) ∧
        (∀ s ∈ rectSegs (domXL m i + 18 * (q : ℤ) - 1) (domXL m i + 18 * (q : ℤ) + 1) 2 4,
          s ∈ domVarSegsFrom true m i topH botD)
      else
        (∀ s ∈ rectSegs (domXL m i + 18 * (q : ℤ) + 5)
            (if q < m then domXL m i + 18 * (q : ℤ) + 7 else domXR m i) 10 12,
          s ∈ domVarSegsFrom false m i topH botD) ∧
        (∀ s ∈ rectSegs (if 0 < q then domXL m i + 18 * (q : ℤ) - 1 else domXL m i)
            (domXL m i + 18 * (q : ℤ) + 1) 6 8,
          s ∈ domVarSegsFrom false m i topH botD)) := by
    intro q hq
    cases allFaces <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun s hs => by
          unfold domVarSegsFrom; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
          exact Or.inr (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr (by omega),
            List.mem_append_left _ hs⟩),
        fun s hs => by
          unfold domVarSegsFrom; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
          exact Or.inr (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr (by omega),
            List.mem_append_right _ hs⟩)⟩
    · exact ⟨fun s hs => by
          unfold domVarSegsFrom; simp only [↓reduceIte, List.mem_append]
          exact Or.inr (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr (by omega),
            List.mem_append_left _ hs⟩),
        fun s hs => by
          unfold domVarSegsFrom; simp only [↓reduceIte, List.mem_append]
          exact Or.inr (List.mem_flatMap.mpr ⟨q, List.mem_range.mpr (by omega),
            List.mem_append_right _ hs⟩)⟩
  unfold domPocketOpen domPocketRect domPocketCoords
  by_cases hkm : k ≤ m
  · simp only [hkm, ↓reduceIte]
    cases hAF : allFaces
    · subst hAF; simp only [Bool.false_eq_true, ↓reduceIte]
      have hps := hmem_pocket_seg k hkm; simp only [Bool.false_eq_true, ↓reduceIte] at hps
      apply hmem_rect (by split_ifs <;> omega) (by omega) (by omega) (by split_ifs <;> omega)
        (by omega) (by omega) hps.1
      intro s hs
      apply disjoint_domVarSegsFrom_of_checks _ _ _ _ _ hs
      · intro s' hs'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact disjoint_intOpenRect_hSeg (by omega) (by split_ifs <;> omega)
          | exact disjoint_intOpenRect_vSeg (by omega) (by split_ifs <;> omega)
      · intro j _; have := htop j; exact ⟨by split_ifs <;> omega, fun _ => by split_ifs <;> omega⟩
      · intro j _; have := hbot j; exact ⟨by split_ifs <;> omega, fun _ => by split_ifs <;> omega⟩
      · intro t _; exact ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩
      · intro q hq; dsimp only; exact ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩
    · subst hAF; simp only [↓reduceIte]
      have hps := hmem_pocket_seg k hkm; simp only [↓reduceIte] at hps
      apply hmem_rect (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hps.1
      intro s hs
      unfold domVarSegsFrom at hs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_range, ↓reduceIte] at hs
      rcases hs with (((((hfr | ⟨j, _, h⟩) | ⟨j, _, h⟩) | ⟨q, hq, h⟩) | h) | ⟨q, hq, h⟩)
      · rcases hfr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          | exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · rcases h with rfl | h
        · have := htop j; exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · split_ifs at h with hh
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl <;> exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · simp at h
      · rcases h with rfl | h
        · have := hbot j; exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · split_ifs at h with hd
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl <;> exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · simp at h
      · rcases h with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl) <;>
          exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
          exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · simp only [mem_rectSegs_iff] at h
        rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
        all_goals first
          | exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          | exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  · simp only [hkm, ↓reduceIte]
    set q := 2 * m + 1 - k
    have hqm : q ≤ m := by omega
    cases hAF : allFaces
    · subst hAF; simp only [Bool.false_eq_true, ↓reduceIte]
      have hps := hmem_pocket_seg q hqm; simp only [Bool.false_eq_true, ↓reduceIte] at hps
      apply hmem_rect (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega) (by omega)
        (by omega) (by omega) hps.2
      intro s hs
      apply disjoint_domVarSegsFrom_of_checks _ _ _ _ _ hs
      · intro s' hs'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact disjoint_intOpenRect_hSeg (by omega) (by split_ifs <;> omega)
          | exact disjoint_intOpenRect_vSeg (by omega) (by split_ifs <;> omega)
      · intro j _; have := htop j; exact ⟨by split_ifs <;> omega, fun _ => by split_ifs <;> omega⟩
      · intro j _; have := hbot j; exact ⟨by split_ifs <;> omega, fun _ => by split_ifs <;> omega⟩
      · intro t _; exact ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩
      · intro q' hq'; dsimp only; exact ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩
    · subst hAF; simp only [↓reduceIte]
      have hps := hmem_pocket_seg q hqm; simp only [↓reduceIte] at hps
      apply hmem_rect (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hps.2
      intro s hs
      unfold domVarSegsFrom at hs
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_range, ↓reduceIte] at hs
      rcases hs with (((((hfr | ⟨j, _, h⟩) | ⟨j, _, h⟩) | ⟨q', hq', h⟩) | h) | ⟨q', hq', h⟩)
      · rcases hfr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          | exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · rcases h with rfl | h
        · have := htop j; exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · split_ifs at h with hh
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl <;> exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · simp at h
      · rcases h with rfl | h
        · have := hbot j; exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · split_ifs at h with hd
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl <;> exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · simp at h
      · rcases h with ((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl) <;>
          exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
          exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · simp only [mem_rectSegs_iff] at h
        rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
        all_goals first
          | exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          | exact disjoint_intOpenRect_vSeg (by omega) (by omega)

theorem domPocketRect_mem_standalone {allFaces : Bool} {m k : ℕ} (hm : 1 ≤ m) (hk : k < 2 * m + 2) :
    domPocketRect allFaces m 0 k ∈ rectFaces (domStandaloneVarSegs allFaces m) :=
  (domPocket_mem_of_embedded (domVarEmbedded_standalone hm) hk).2

theorem domPocketRect_mem {allFaces : Bool} {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {i k : ℕ} (hi : i < φ.numVars) (hk : k < 2 * φ.clauses.length + 2) :
    domPocketRect allFaces φ.clauses.length i k ∈ rectFaces (domSubdivision allFaces φ) :=
  (domPocket_mem_of_embedded (domVarEmbedded_subdivision hval hi) hk).2

lemma domR5_mem_of_embedded_true {m i : ℕ} {topH botD : ℕ → ℤ} {segs : SubdivisionInput}
    (hemb : DomVarEmbedded true m i topH botD segs) :
    intOpenRect (domXL m i) (domXR m i) 6 12 ∈ boundedOpenFaces segs ∧
    domR5Rect m i ∈ rectFaces segs := by
  rcases hemb with ⟨hm, htop, hbot, _, _, _, _, hvar, hext⟩
  have hxr : domXR m i = domXL m i + 6 * (3 * (m : ℤ) + 1) := rfl
  have hxl : domXL m i = domX0 m i + 6 := rfl
  have hdisj : ∀ s ∈ segs, Disjoint (intOpenRect (domXL m i) (domXR m i) 6 12)
      (Cslib.Orthogonal.segment s.1 s.2) := by
    intro s hs
    by_cases hvs : s ∈ domVarSegsFrom true m i topH botD
    · apply disjoint_domVarSegsFrom_of_checks _ _ _ _ _ hvs
      · intro s' hs'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          | exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · intro j _; have := htop j; exact ⟨by omega, fun _ => by omega⟩
      · intro j _; have := hbot j; exact ⟨by omega, fun _ => by omega⟩
      · intro t _; exact ⟨by omega, by omega⟩
      · intro q _; exact ⟨by omega, by omega⟩
    · apply Disjoint.mono_left _ (hext s hs hvs).1
      intro p hp
      exact ⟨⟨lt_of_le_of_lt (by exact_mod_cast (by omega)) hp.1.1,
        lt_of_lt_of_le hp.1.2 (by exact_mod_cast (by omega))⟩,
        ⟨lt_of_le_of_lt (by exact_mod_cast (by omega)) hp.2.1,
         lt_of_lt_of_le hp.2.2 (by exact_mod_cast (by omega))⟩⟩
  have hL : ∀ y : ℝ, ((6 : ℤ) : ℝ) ≤ y → y ≤ ((12 : ℤ) : ℝ) →
      ((domXL m i : ℝ), y) ∈ arrangement segs :=
    fun y h1 h2 => mem_arrangement_of_vSeg (a := 6) (b := 12)
      (hvar _ (by simp [domVarSegsFrom])) (by omega) h1 h2
  have hR : ∀ y : ℝ, ((6 : ℤ) : ℝ) ≤ y → y ≤ ((12 : ℤ) : ℝ) →
      ((domXR m i : ℝ), y) ∈ arrangement segs :=
    fun y h1 h2 => mem_arrangement_of_vSeg (a := 6) (b := 12)
      (hvar _ (by simp [domVarSegsFrom])) (by omega) h1 h2
  have hB : ∀ x : ℝ, (domXL m i : ℝ) ≤ x → x ≤ (domXR m i : ℝ) →
      (x, ((6 : ℤ) : ℝ)) ∈ arrangement segs :=
    fun x h1 h2 => mem_arrangement_of_hSeg (a := domXL m i) (b := domXR m i)
      (hvar _ (by simp [domVarSegsFrom])) (by omega) h1 h2
  have hT : ∀ x : ℝ, (domXL m i : ℝ) ≤ x → x ≤ (domXR m i : ℝ) →
      (x, ((12 : ℤ) : ℝ)) ∈ arrangement segs :=
    fun x h1 h2 => mem_arrangement_of_hSeg (a := domXL m i) (b := domXR m i)
      (hvar _ (by simp [domVarSegsFrom])) (by omega) h1 h2
  exact ⟨intOpenRect_mem_boundedOpenFaces (by omega) (by omega) hdisj hL hR hB hT,
    intRect_mem_rectFaces (by omega) (by omega) hdisj hL hR hB hT⟩

theorem domR5Rect_mem_standalone {m : ℕ} (hm : 1 ≤ m) :
    domR5Rect m 0 ∈ rectFaces (domStandaloneVarSegs true m) :=
  (domR5_mem_of_embedded_true (domVarEmbedded_standalone hm)).2

theorem domR5Rect_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i : ℕ} (hi : i < φ.numVars) :
    domR5Rect φ.clauses.length i ∈ rectFaces (domSubdivision true φ) :=
  (domR5_mem_of_embedded_true (domVarEmbedded_subdivision hval hi)).2


end Papers.arxiv_1809_07214
