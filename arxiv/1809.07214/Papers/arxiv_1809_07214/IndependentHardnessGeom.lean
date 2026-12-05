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
import Mathlib.Tactic.Ring

/-!
# Geometric Construction for `Independent-Subdivision` NP-Hardness (Section 3)

Defines the rectilinear subdivision `indSubdivision φ` for the reduction from `RP3SAT` to
`IndependentSubdivisionRect` and `IndependentSubdivision` (Section 3 of arXiv:1809.07214):
each variable gadget `i` has `8m - 1` rectangles (`R₁`, `R₃`, `R₅`, `4m - 2` width-3 top
rectangles, `4m - 2` width-3 bottom rectangles), and each clause gadget `c` has `10` rectangles
`r_c⁰, ..., r_c⁹` forming a 9-wheel `W₉ = C₉ + {r_c⁰}` whose three vertical legs attach to the
middle thirds of the corresponding variable rectangles.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Coordinates and Segment Construction -/

/-- Horizontal stride separating consecutive variable gadgets in `indSubdivision`. -/
@[expose] def indStride (m : ℕ) : ℤ := 12 * (m : ℤ) + 10

/-- Leftmost x-coordinate of variable gadget `i`. -/
@[expose] def indX0 (m i : ℕ) : ℤ := (i : ℤ) * indStride m

/-- Right boundary of `R₅` (`x0 + 1 + 3*(4m - 2) = x0 + 12m - 5`) for variable gadget `i`. -/
@[expose] def indXR (m i : ℕ) : ℤ := indX0 m i + 12 * (m : ℤ) - 5

/-- Index `j ∈ [0, 4m - 3]` of the cycle rectangle where a literal with port `p` and polarity `pol`
attaches: `4p` (in `S¹_i`, free under `S²_i = TRUE`) for positive literals, `4p + 1` (in `S²_i`,
free under `S¹_i = FALSE`) for negative literals. -/
@[expose] def indLegIdx (p : ℕ) (pol : Bool) : ℕ :=
  if pol then 4 * p else 4 * p + 1

/-- Left x-coordinate of the width-1 leg of clause `c` on variable `v` with polarity `pol`
(placed in the strict middle third of the width-3 rectangle `indLegIdx`). -/
@[expose] def indLegX (φ : RP3SATInstance) (c : RP3SATClause) (v : ℕ) (pol : Bool) : ℤ :=
  indX0 φ.clauses.length v + 1 + 3 * (indLegIdx (portRank φ v c) pol : ℤ) + 1

/-- Segments forming variable gadget `i` (`R₁`, `R₃`, `R₅`, `4m - 2` top and `4m - 2` bottom
width-3 rectangles). -/
@[expose] def indVarSegs (m i : ℕ) : List SegmentInput :=
  let x0 := indX0 m i
  let xR := indXR m i
  [vSeg x0 0 3, vSeg (x0 + 1) 0 3, vSeg xR 0 3, vSeg (xR + 1) 0 3,
   hSeg x0 (xR + 1) 0, hSeg (x0 + 1) xR 1, hSeg (x0 + 1) xR 2, hSeg x0 (xR + 1) 3] ++
  ((List.range (4 * m - 3)).flatMap fun t : ℕ =>
    [vSeg (x0 + 4 + 3 * (t : ℤ)) 2 3, vSeg (x0 + 4 + 3 * (t : ℤ)) 0 1])

/-- Fourteen axis-parallel segments forming the 10-rectangle clause gadget `r_c⁰..r_c⁹`. -/
@[expose] def indClauseSegs (φ : RP3SATInstance) (c : RP3SATClause) : List SegmentInput :=
  let x1L := indLegX φ c c.v1 c.p1
  let x1R := x1L + 1
  let x2L := indLegX φ c c.v2 c.p2
  let x2R := x2L + 1
  let x3L := indLegX φ c c.v3 c.p3
  let x3R := x3L + 1
  let hz : ℤ := (c.height : ℤ)
  if c.side then
    let y0 := 5 * hz + 2; let y1 := 5 * hz + 3; let y2 := 5 * hz + 4; let y3 := 5 * hz + 5
    [vSeg x1L 3 y2, vSeg x1R 3 y3, vSeg (x2L - 1) y0 y1, vSeg x2L 3 y1,
     vSeg x2L y2 y3, vSeg x2R 3 y1, vSeg (x2R + 1) y0 y1, vSeg x3L 3 y3, vSeg x3R 3 y2,
     hSeg x1R x2L y0, hSeg x2R x3L y0, hSeg x1R x3L y1, hSeg x1L x3R y2, hSeg x1R x3L y3]
  else
    let y0 := -5 * hz + 1; let y1 := -5 * hz; let y2 := -5 * hz - 1; let y3 := -5 * hz - 2
    [vSeg x1L y2 0, vSeg x1R y3 0, vSeg (x2L - 1) y1 y0, vSeg x2L y1 0,
     vSeg x2L y3 y2, vSeg x2R y1 0, vSeg (x2R + 1) y1 y0, vSeg x3L y3 0, vSeg x3R y2 0,
     hSeg x1R x2L y0, hSeg x2R x3L y0, hSeg x1R x3L y1, hSeg x1L x3R y2, hSeg x1R x3L y3]

/-- Complete rectilinear subdivision for the `Independent-Subdivision` reduction (Section 3). -/
@[expose] def indSubdivision (φ : RP3SATInstance) : SubdivisionInput :=
  ((List.range φ.numVars).flatMap (indVarSegs φ.clauses.length)) ++
  (φ.clauses.flatMap (indClauseSegs φ))

/-- Target independent-set size `n(4m - 1) + 4m` from Lemma 3. -/
@[expose] def indTarget (φ : RP3SATInstance) : ℕ :=
  φ.numVars * (4 * φ.clauses.length - 1) + 4 * φ.clauses.length

/-- Polynomial-time reduction `RP3SAT → IndependentSubdivisionRect / IndependentSubdivision`. -/
@[expose] def indReduction (φ : RP3SATInstance) : SubdivisionTargetInstance :=
  if isValidRP3SATBool φ then ⟨indSubdivision φ, indTarget φ⟩ else ⟨unitSquareSegs, 2⟩

lemma indStride_eq (m : ℕ) : indStride m = 12 * (m : ℤ) + 10 := rfl
lemma indX0_eq (m i : ℕ) : indX0 m i = (i : ℤ) * indStride m := rfl
lemma indXR_eq (m i : ℕ) : indXR m i = indX0 m i + 12 * (m : ℤ) - 5 := rfl
lemma indLegIdx_eq (p : ℕ) (pol : Bool) : indLegIdx p pol = (if pol then 4 * p else 4 * p + 1) :=
  rfl
lemma indLegX_eq (φ : RP3SATInstance) (c : RP3SATClause) (v : ℕ) (pol : Bool) :
    indLegX φ c v pol =
      indX0 φ.clauses.length v + 1 + 3 * (indLegIdx (portRank φ v c) pol : ℤ) + 1 := rfl
lemma indVarSegs_eq (m i : ℕ) :
    indVarSegs m i =
      let x0 := indX0 m i
      let xR := indXR m i
      [vSeg x0 0 3, vSeg (x0 + 1) 0 3, vSeg xR 0 3, vSeg (xR + 1) 0 3,
       hSeg x0 (xR + 1) 0, hSeg (x0 + 1) xR 1, hSeg (x0 + 1) xR 2, hSeg x0 (xR + 1) 3] ++
      ((List.range (4 * m - 3)).flatMap fun t : ℕ =>
        [vSeg (x0 + 4 + 3 * (t : ℤ)) 2 3, vSeg (x0 + 4 + 3 * (t : ℤ)) 0 1]) := rfl
lemma indClauseSegs_eq (φ : RP3SATInstance) (c : RP3SATClause) :
    indClauseSegs φ c =
      let x1L := indLegX φ c c.v1 c.p1
      let x1R := x1L + 1
      let x2L := indLegX φ c c.v2 c.p2
      let x2R := x2L + 1
      let x3L := indLegX φ c c.v3 c.p3
      let x3R := x3L + 1
      let hz : ℤ := (c.height : ℤ)
      if c.side then
        let y0 := 5 * hz + 2; let y1 := 5 * hz + 3; let y2 := 5 * hz + 4; let y3 := 5 * hz + 5
        [vSeg x1L 3 y2, vSeg x1R 3 y3, vSeg (x2L - 1) y0 y1, vSeg x2L 3 y1,
         vSeg x2L y2 y3, vSeg x2R 3 y1, vSeg (x2R + 1) y0 y1, vSeg x3L 3 y3, vSeg x3R 3 y2,
         hSeg x1R x2L y0, hSeg x2R x3L y0, hSeg x1R x3L y1, hSeg x1L x3R y2, hSeg x1R x3L y3]
      else
        let y0 := -5 * hz + 1; let y1 := -5 * hz; let y2 := -5 * hz - 1; let y3 := -5 * hz - 2
        [vSeg x1L y2 0, vSeg x1R y3 0, vSeg (x2L - 1) y1 y0, vSeg x2L y1 0,
         vSeg x2L y3 y2, vSeg x2R y1 0, vSeg (x2R + 1) y1 y0, vSeg x3L y3 0, vSeg x3R y2 0,
         hSeg x1R x2L y0, hSeg x2R x3L y0, hSeg x1R x3L y1, hSeg x1L x3R y2, hSeg x1R x3L y3] :=
  rfl
lemma indSubdivision_eq (φ : RP3SATInstance) :
    indSubdivision φ =
      ((List.range φ.numVars).flatMap (indVarSegs φ.clauses.length)) ++
      (φ.clauses.flatMap (indClauseSegs φ)) := rfl
lemma indTarget_eq (φ : RP3SATInstance) :
    indTarget φ = φ.numVars * (4 * φ.clauses.length - 1) + 4 * φ.clauses.length := rfl
lemma indReduction_eq (φ : RP3SATInstance) :
    indReduction φ =
      if isValidRP3SATBool φ then ⟨indSubdivision φ, indTarget φ⟩ else ⟨unitSquareSegs, 2⟩ := rfl

/-! ### 2. Coordinate Separation and Non-Crossing Bounds -/

lemma indX0_lt_of_lt {m i₁ i₂ : ℕ} (h : i₁ < i₂) :
    indXR m i₁ + 1 < indX0 m i₂ := by
  have hle : (i₁ : ℤ) + 1 ≤ (i₂ : ℤ) := by omega
  have hstr : 0 ≤ indStride m := by unfold indStride; omega
  have hmul : ((i₁ : ℤ) + 1) * indStride m ≤ (i₂ : ℤ) * indStride m :=
    mul_le_mul_of_nonneg_right hle hstr
  unfold indStride at hmul
  unfold indXR indX0 indStride
  linarith

lemma indLegIdx_lt {m p : ℕ} (hp : p < m) (pol : Bool) : indLegIdx p pol < 4 * m - 2 := by
  unfold indLegIdx; cases pol <;> simp <;> omega

lemma indLegX_bounds {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {c : RP3SATClause}
    (hc : c ∈ φ.clauses) (v : ℕ) (pol : Bool) :
    indX0 φ.clauses.length v + 2 ≤ indLegX φ c v pol ∧
    indLegX φ c v pol + 2 ≤ indXR φ.clauses.length v := by
  have hpr := portRank_lt_length hval hc v
  have hidx := indLegIdx_lt hpr pol
  unfold indLegX indXR; omega

lemma indClause_x_order {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {c : RP3SATClause}
    (hc : c ∈ φ.clauses) :
    indLegX φ c c.v1 c.p1 + 2 < indLegX φ c c.v2 c.p2 ∧
    indLegX φ c c.v2 c.p2 + 2 < indLegX φ c c.v3 c.p3 := by
  have hv := hval.2.2.2.1 c hc
  have h1 := indLegX_bounds hval hc c.v1 c.p1
  have h2 := indLegX_bounds hval hc c.v2 c.p2
  have h3 := indLegX_bounds hval hc c.v3 c.p3
  have h12 := indX0_lt_of_lt (m := φ.clauses.length) hv.1
  have h23 := indX0_lt_of_lt (m := φ.clauses.length) hv.2.1
  omega

lemma indLegX_sep_of_ne_port {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c₁ c₂ : RP3SATClause} (hc₁ : c₁ ∈ φ.clauses) (hc₂ : c₂ ∈ φ.clauses)
    {v : ℕ} {pol₁ pol₂ : Bool} (hlt : portRank φ v c₁ < portRank φ v c₂) :
    indLegX φ c₁ v pol₁ + 4 < indLegX φ c₂ v pol₂ := by
  have h1 := portRank_lt_length hval hc₁ v
  have h2 := portRank_lt_length hval hc₂ v
  unfold indLegX indLegIdx
  cases pol₁ <;> cases pol₂ <;> simp <;> omega

lemma indLeg_outside_lower_clause {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c₁ c₂ : RP3SATClause} (hc₁ : c₁ ∈ φ.clauses) (hc₂ : c₂ ∈ φ.clauses)
    (hside : c₁.side = c₂.side) (hh : c₁.height < c₂.height)
    {v : ℕ} (hv : clauseTouches c₂ v = true) (pol : Bool) :
    indLegX φ c₂ v pol + 4 < indLegX φ c₁ c₁.v1 c₁.p1 ∨
    indLegX φ c₁ c₁.v3 c₁.p3 + 4 < indLegX φ c₂ v pol := by
  have hb1 := indLegX_bounds hval hc₁ c₁.v1 c₁.p1
  have hb3 := indLegX_bounds hval hc₁ c₁.v3 c₁.p3
  have hb2 := indLegX_bounds hval hc₂ v pol
  rcases rp3_clause_nonCrossing_port hval hc₁ hc₂ hside hh hv with
    h | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | h
  · left; have := indX0_lt_of_lt (m := φ.clauses.length) h; omega
  · left; exact indLegX_sep_of_ne_port hval hc₂ hc₁ hlt
  · right; exact indLegX_sep_of_ne_port hval hc₁ hc₂ hlt
  · right; have := indX0_lt_of_lt (m := φ.clauses.length) h; omega

lemma indClause_sameHeight_sep {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c₁ c₂ : RP3SATClause} (hc₁ : c₁ ∈ φ.clauses) (hc₂ : c₂ ∈ φ.clauses)
    (hne : c₁ ≠ c₂) (hside : c₁.side = c₂.side) (hheq : c₁.height = c₂.height) :
    indLegX φ c₁ c₁.v3 c₁.p3 + 4 < indLegX φ c₂ c₂.v1 c₂.p1 ∨
    indLegX φ c₂ c₂.v3 c₂.p3 + 4 < indLegX φ c₁ c₁.v1 c₁.p1 := by
  have hb1 := indLegX_bounds hval hc₁ c₁.v1 c₁.p1
  have hb3 := indLegX_bounds hval hc₁ c₁.v3 c₁.p3
  have hb1' := indLegX_bounds hval hc₂ c₂.v1 c₂.p1
  have hb3' := indLegX_bounds hval hc₂ c₂.v3 c₂.p3
  rcases rp3_clause_sameHeight_disjoint hval hc₁ hc₂ hne hside hheq with h | h
  · left; have := indX0_lt_of_lt (m := φ.clauses.length) h; omega
  · right; have := indX0_lt_of_lt (m := φ.clauses.length) h; omega

lemma mem_indSubdivision_of_var {φ : RP3SATInstance} {i : ℕ} (hi : i < φ.numVars)
    {s : SegmentInput} (hs : s ∈ indVarSegs φ.clauses.length i) : s ∈ indSubdivision φ :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hs⟩)

lemma mem_indSubdivision_of_clause {φ : RP3SATInstance} {c : RP3SATClause}
    (hc : c ∈ φ.clauses) {s : SegmentInput} (hs : s ∈ indClauseSegs φ c) :
    s ∈ indSubdivision φ :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hs⟩)

/-- Every valid `RP3SAT` instance maps to a valid rectilinear subdivision. -/
theorem indSubdivision_valid {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) :
    IsValidSubdivision (indSubdivision φ) := by
  have hm := hval.2.1
  intro s hs
  unfold indSubdivision at hs
  rcases List.mem_append.mp hs with hvar | hcls
  · obtain ⟨i, _, hs_i⟩ := List.mem_flatMap.mp hvar
    unfold indVarSegs at hs_i
    rcases List.mem_append.mp hs_i with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      have hxr : indX0 φ.clauses.length i + 1 < indXR φ.clauses.length i := by
        unfold indXR; omega
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_hSeg (by omega)
      · exact axisAligned_hSeg (by omega)
      · exact axisAligned_hSeg (by omega)
      · exact axisAligned_hSeg (by omega)
    · obtain ⟨t, _, hs_t⟩ := List.mem_flatMap.mp h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
      rcases hs_t with rfl | rfl
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
  · obtain ⟨c, hc, hs_c⟩ := List.mem_flatMap.mp hcls
    have hh := (hval.2.2.2.1 c hc).2.2.2
    have hxo := indClause_x_order hval hc
    unfold indClauseSegs at hs_c
    cases hcs : c.side
    · simp only [hcs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hs_c
      rcases hs_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_hSeg (by omega)
      · exact axisAligned_hSeg (by omega)
      · exact axisAligned_hSeg (by omega)
      · exact axisAligned_hSeg (by omega)
      · exact axisAligned_hSeg (by omega)
    · simp only [hcs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs_c
      rcases hs_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_vSeg (by omega)
      · exact axisAligned_hSeg (by omega)
      · exact axisAligned_hSeg (by omega)
      · exact axisAligned_hSeg (by omega)
      · exact axisAligned_hSeg (by omega)
      · exact axisAligned_hSeg (by omega)

/-! ### 3. Explicit Variable and Clause Rectangles in `rectFaces (indSubdivision φ)` -/

/-- Disjointness of every segment in `indSubdivision φ` from an open box inside `[0, 3]` on
variable `i` with no interior vertical or horizontal walls. -/
lemma ind_seg_disjoint_varBox {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {i : ℕ} {x₁ x₂ y₁ y₂ : ℤ}
    (hx_range : indX0 φ.clauses.length i ≤ x₁ ∧ x₂ ≤ indXR φ.clauses.length i + 1)
    (hy_range : 0 ≤ y₁ ∧ y₂ ≤ 3)
    (hno_v : ∀ x : ℤ, x = indX0 φ.clauses.length i ∨ x = indX0 φ.clauses.length i + 1 ∨
      x = indXR φ.clauses.length i ∨ x = indXR φ.clauses.length i + 1 → x ≤ x₁ ∨ x₂ ≤ x)
    (hno_div : ∀ t : ℕ, t < 4 * φ.clauses.length - 3 →
      indX0 φ.clauses.length i + 4 + 3 * (t : ℤ) ≤ x₁ ∨
      x₂ ≤ indX0 φ.clauses.length i + 4 + 3 * (t : ℤ) ∨ (1 ≤ y₁ ∧ y₂ ≤ 2))
    (hno_h12 : x₂ ≤ indX0 φ.clauses.length i + 1 ∨ indXR φ.clauses.length i ≤ x₁ ∨
      ((1 ≤ y₁ ∨ y₂ ≤ 1) ∧ (2 ≤ y₁ ∨ y₂ ≤ 2))) :
    ∀ s ∈ indSubdivision φ,
      Disjoint (intOpenRect x₁ x₂ y₁ y₂) (Cslib.Orthogonal.segment s.1 s.2) := by
  have hm := hval.2.1
  intro s hs
  unfold indSubdivision at hs
  rcases List.mem_append.mp hs with hvar | hcls
  · obtain ⟨i', _, hs_i⟩ := List.mem_flatMap.mp hvar
    have hxr' : indX0 φ.clauses.length i' + 1 < indXR φ.clauses.length i' := by
      unfold indXR; omega
    by_cases hii : i' = i
    · rcases hii.symm with rfl
      unfold indVarSegs at hs_i
      rcases List.mem_append.mp hs_i with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact disjoint_intOpenRect_vSeg (by omega) (by have := hno_v _ (Or.inl rfl); omega)
        · exact disjoint_intOpenRect_vSeg (by omega)
            (by have := hno_v _ (Or.inr (Or.inl rfl)); omega)
        · exact disjoint_intOpenRect_vSeg (by omega)
            (by have := hno_v _ (Or.inr (Or.inr (Or.inl rfl))); omega)
        · exact disjoint_intOpenRect_vSeg (by omega)
            (by have := hno_v _ (Or.inr (Or.inr (Or.inr rfl))); omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · obtain ⟨t, ht, hs_t⟩ := List.mem_flatMap.mp h2
        rw [List.mem_range] at ht
        have hd := hno_div t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
        rcases hs_t with rfl | rfl
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · have hsep : indXR φ.clauses.length i' + 1 < x₁ ∨ x₂ < indX0 φ.clauses.length i' := by
        rcases lt_or_gt_of_ne hii with hlt | hgt
        · left; have := indX0_lt_of_lt (m := φ.clauses.length) hlt; omega
        · right; have := indX0_lt_of_lt (m := φ.clauses.length) hgt; omega
      unfold indVarSegs at hs_i
      rcases List.mem_append.mp hs_i with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · obtain ⟨t, ht, hs_t⟩ := List.mem_flatMap.mp h2
        rw [List.mem_range] at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
        have htb : indX0 φ.clauses.length i' + 4 + 3 * (t : ℤ) ≤ indXR φ.clauses.length i' := by
          unfold indXR; omega
        rcases hs_t with rfl | rfl
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  · obtain ⟨c, hc, hs_c⟩ := List.mem_flatMap.mp hcls
    have hh := (hval.2.2.2.1 c hc).2.2.2
    have hxo := indClause_x_order hval hc
    unfold indClauseSegs at hs_c
    cases hcs : c.side
    · simp only [hcs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hs_c
      rcases hs_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
    · simp only [hcs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs_c
      rcases hs_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)

lemma indR1_open_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i : ℕ}
    (hi : i < φ.numVars) :
    intOpenRect (indX0 φ.clauses.length i) (indX0 φ.clauses.length i + 1) 0 3 ∈
      boundedOpenFaces (indSubdivision φ) := by
  have hm := hval.2.1
  have hxr : indX0 φ.clauses.length i + 1 < indXR φ.clauses.length i := by unfold indXR; omega
  apply intOpenRect_mem_boundedOpenFaces (by omega) (by omega)
  · exact ind_seg_disjoint_varBox hval (i := i) (by omega) (by omega)
      (fun _ hx => by rcases hx with rfl | rfl | rfl | rfl <;> omega)
      (fun _ _ => Or.inr (Or.inl (by omega))) (Or.inl (by omega))
  · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg
      (mem_indSubdivision_of_var hi (by simp [indVarSegs])) (by omega) hy₁ hy₂
  · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg
      (mem_indSubdivision_of_var hi (by simp [indVarSegs])) (by omega) hy₁ hy₂
  · intro x hx₁ hx₂
    have hseg : hSeg (indX0 φ.clauses.length i) (indXR φ.clauses.length i + 1) 0 ∈
        indSubdivision φ := mem_indSubdivision_of_var hi (by simp [indVarSegs])
    exact mem_arrangement_of_hSeg hseg (by omega) hx₁
      (le_trans hx₂ (by exact_mod_cast (show indX0 φ.clauses.length i + 1 ≤
        indXR φ.clauses.length i + 1 by omega)))
  · intro x hx₁ hx₂
    have hseg : hSeg (indX0 φ.clauses.length i) (indXR φ.clauses.length i + 1) 3 ∈
        indSubdivision φ := mem_indSubdivision_of_var hi (by simp [indVarSegs])
    exact mem_arrangement_of_hSeg hseg (by omega) hx₁
      (le_trans hx₂ (by exact_mod_cast (show indX0 φ.clauses.length i + 1 ≤
        indXR φ.clauses.length i + 1 by omega)))

lemma indR3_open_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i : ℕ}
    (hi : i < φ.numVars) :
    intOpenRect (indXR φ.clauses.length i) (indXR φ.clauses.length i + 1) 0 3 ∈
      boundedOpenFaces (indSubdivision φ) := by
  have hm := hval.2.1
  have hxr : indX0 φ.clauses.length i + 1 < indXR φ.clauses.length i := by unfold indXR; omega
  apply intOpenRect_mem_boundedOpenFaces (by omega) (by omega)
  · exact ind_seg_disjoint_varBox hval (i := i) (by omega) (by omega)
      (fun _ hx => by rcases hx with rfl | rfl | rfl | rfl <;> omega)
      (fun t ht => Or.inl (by unfold indXR; omega)) (Or.inr (Or.inl (by omega)))
  · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg
      (mem_indSubdivision_of_var hi (by simp [indVarSegs])) (by omega) hy₁ hy₂
  · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg
      (mem_indSubdivision_of_var hi (by simp [indVarSegs])) (by omega) hy₁ hy₂
  · intro x hx₁ hx₂
    have hseg : hSeg (indX0 φ.clauses.length i) (indXR φ.clauses.length i + 1) 0 ∈
        indSubdivision φ := mem_indSubdivision_of_var hi (by simp [indVarSegs])
    exact mem_arrangement_of_hSeg hseg (by omega)
      (le_trans (by exact_mod_cast (show indX0 φ.clauses.length i ≤
        indXR φ.clauses.length i by omega)) hx₁) hx₂
  · intro x hx₁ hx₂
    have hseg : hSeg (indX0 φ.clauses.length i) (indXR φ.clauses.length i + 1) 3 ∈
        indSubdivision φ := mem_indSubdivision_of_var hi (by simp [indVarSegs])
    exact mem_arrangement_of_hSeg hseg (by omega)
      (le_trans (by exact_mod_cast (show indX0 φ.clauses.length i ≤
        indXR φ.clauses.length i by omega)) hx₁) hx₂

lemma indR5_open_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i : ℕ}
    (hi : i < φ.numVars) :
    intOpenRect (indX0 φ.clauses.length i + 1) (indXR φ.clauses.length i) 1 2 ∈
      boundedOpenFaces (indSubdivision φ) := by
  have hm := hval.2.1
  have hxr : indX0 φ.clauses.length i + 1 < indXR φ.clauses.length i := by unfold indXR; omega
  apply intOpenRect_mem_boundedOpenFaces hxr (by omega)
  · exact ind_seg_disjoint_varBox hval (i := i) (by omega) (by omega)
      (fun _ hx => by rcases hx with rfl | rfl | rfl | rfl <;> omega)
      (fun _ _ => Or.inr (Or.inr (by omega))) (Or.inr (Or.inr (by omega)))
  · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg (a := 0) (b := 3)
      (mem_indSubdivision_of_var hi (by simp [indVarSegs])) (by omega)
      (by norm_num at hy₁ hy₂ ⊢; linarith) (by norm_num at hy₁ hy₂ ⊢; linarith)
  · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg (a := 0) (b := 3)
      (mem_indSubdivision_of_var hi (by simp [indVarSegs])) (by omega)
      (by norm_num at hy₁ hy₂ ⊢; linarith) (by norm_num at hy₁ hy₂ ⊢; linarith)
  · intro x hx₁ hx₂; exact mem_arrangement_of_hSeg
      (mem_indSubdivision_of_var hi (by simp [indVarSegs])) hxr.le hx₁ hx₂
  · intro x hx₁ hx₂; exact mem_arrangement_of_hSeg
      (mem_indSubdivision_of_var hi (by simp [indVarSegs])) hxr.le hx₁ hx₂

lemma indTopRect_open_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i j : ℕ}
    (hi : i < φ.numVars) (hj : j < 4 * φ.clauses.length - 2) :
    intOpenRect (indX0 φ.clauses.length i + 1 + 3 * (j : ℤ))
      (indX0 φ.clauses.length i + 4 + 3 * (j : ℤ)) 2 3 ∈
      boundedOpenFaces (indSubdivision φ) := by
  have hm := hval.2.1
  let m := φ.clauses.length
  let x0 := indX0 m i
  let xR := indXR m i
  have hxr : indX0 φ.clauses.length i + 1 < indXR φ.clauses.length i := by unfold indXR; omega
  have hjR : indX0 φ.clauses.length i + 4 + 3 * (j : ℤ) ≤ indXR φ.clauses.length i := by
    unfold indXR; omega
  apply intOpenRect_mem_boundedOpenFaces (by omega) (by omega)
  · exact ind_seg_disjoint_varBox hval (i := i) (by omega) (by omega)
      (fun _ hx => by rcases hx with rfl | rfl | rfl | rfl <;> omega)
      (fun t _ => if h : t < j then Or.inl (by omega) else Or.inr (Or.inl (by omega)))
      (Or.inr (Or.inr (by omega)))
  · intro y hy₁ hy₂
    by_cases hj0 : j = 0
    · subst hj0
      have hx_eq : ((x0 + 1 + 3 * ((0 : ℕ) : ℤ) : ℤ) : ℝ) = ((x0 + 1 : ℤ) : ℝ) := by norm_num
      rw [hx_eq]
      exact mem_arrangement_of_vSeg (a := 0) (b := 3)
        (mem_indSubdivision_of_var hi (by simp [indVarSegs, x0, m])) (by omega)
        (by norm_num at hy₁ hy₂ ⊢; linarith) hy₂
    · have hseg : vSeg (x0 + 4 + 3 * ((j - 1 : ℕ) : ℤ)) 2 3 ∈ indSubdivision φ := by
        apply mem_indSubdivision_of_var hi; unfold indVarSegs; apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨j - 1, List.mem_range.mpr (by omega), by simp [x0, m]⟩
      have hx_eq : ((x0 + 1 + 3 * (j : ℤ) : ℤ) : ℝ) =
          ((x0 + 4 + 3 * ((j - 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (show x0 + 1 + 3 * (j : ℤ) = x0 + 4 + 3 * ((j - 1 : ℕ) : ℤ) by omega)
      rw [hx_eq]
      exact mem_arrangement_of_vSeg hseg (by omega) hy₁ hy₂
  · intro y hy₁ hy₂
    by_cases hjlast : j = 4 * m - 3
    · have hx_eq : ((x0 + 4 + 3 * (j : ℤ) : ℤ) : ℝ) = ((xR : ℤ) : ℝ) := by
        exact_mod_cast (show x0 + 4 + 3 * (j : ℤ) = xR by unfold xR x0 indXR; omega)
      rw [hx_eq]
      exact mem_arrangement_of_vSeg (a := 0) (b := 3)
        (mem_indSubdivision_of_var hi (by simp [indVarSegs, xR, m])) (by omega)
        (by norm_num at hy₁ hy₂ ⊢; linarith) hy₂
    · have hseg : vSeg (x0 + 4 + 3 * (j : ℤ)) 2 3 ∈ indSubdivision φ := by
        apply mem_indSubdivision_of_var hi; unfold indVarSegs; apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), by simp [x0, m]⟩
      exact mem_arrangement_of_vSeg hseg (by omega) hy₁ hy₂
  · intro x hx₁ hx₂
    have hseg : hSeg (x0 + 1) xR 2 ∈ indSubdivision φ :=
      mem_indSubdivision_of_var hi (by simp [indVarSegs, x0, xR, m])
    exact mem_arrangement_of_hSeg hseg hxr.le
      (le_trans (by exact_mod_cast (show x0 + 1 ≤ x0 + 1 + 3 * (j : ℤ) by omega)) hx₁)
      (le_trans hx₂ (by exact_mod_cast hjR))
  · intro x hx₁ hx₂
    have hseg : hSeg x0 (xR + 1) 3 ∈ indSubdivision φ :=
      mem_indSubdivision_of_var hi (by simp [indVarSegs, x0, xR, m])
    exact mem_arrangement_of_hSeg hseg (by dsimp only [x0, xR, m]; omega)
      (le_trans (by exact_mod_cast (show x0 ≤ x0 + 1 + 3 * (j : ℤ) by omega)) hx₁)
      (le_trans hx₂ (by exact_mod_cast (show x0 + 4 + 3 * (j : ℤ) ≤ xR + 1 by
        dsimp only [x0, xR, m]; omega)))

lemma indBotRect_open_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i j : ℕ}
    (hi : i < φ.numVars) (hj : j < 4 * φ.clauses.length - 2) :
    intOpenRect (indX0 φ.clauses.length i + 1 + 3 * (j : ℤ))
      (indX0 φ.clauses.length i + 4 + 3 * (j : ℤ)) 0 1 ∈
      boundedOpenFaces (indSubdivision φ) := by
  have hm := hval.2.1
  let m := φ.clauses.length
  let x0 := indX0 m i
  let xR := indXR m i
  have hxr : indX0 φ.clauses.length i + 1 < indXR φ.clauses.length i := by unfold indXR; omega
  have hjR : indX0 φ.clauses.length i + 4 + 3 * (j : ℤ) ≤ indXR φ.clauses.length i := by
    unfold indXR; omega
  apply intOpenRect_mem_boundedOpenFaces (by omega) (by omega)
  · exact ind_seg_disjoint_varBox hval (i := i) (by omega) (by omega)
      (fun _ hx => by rcases hx with rfl | rfl | rfl | rfl <;> omega)
      (fun t _ => if h : t < j then Or.inl (by omega) else Or.inr (Or.inl (by omega)))
      (Or.inr (Or.inr (by omega)))
  · intro y hy₁ hy₂
    by_cases hj0 : j = 0
    · subst hj0
      have hx_eq : ((x0 + 1 + 3 * ((0 : ℕ) : ℤ) : ℤ) : ℝ) = ((x0 + 1 : ℤ) : ℝ) := by norm_num
      rw [hx_eq]
      exact mem_arrangement_of_vSeg (a := 0) (b := 3)
        (mem_indSubdivision_of_var hi (by simp [indVarSegs, x0, m])) (by omega)
        hy₁ (by norm_num at hy₁ hy₂ ⊢; linarith)
    · have hseg : vSeg (x0 + 4 + 3 * ((j - 1 : ℕ) : ℤ)) 0 1 ∈ indSubdivision φ := by
        apply mem_indSubdivision_of_var hi; unfold indVarSegs; apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨j - 1, List.mem_range.mpr (by omega), by simp [x0, m]⟩
      have hx_eq : ((x0 + 1 + 3 * (j : ℤ) : ℤ) : ℝ) =
          ((x0 + 4 + 3 * ((j - 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (show x0 + 1 + 3 * (j : ℤ) = x0 + 4 + 3 * ((j - 1 : ℕ) : ℤ) by omega)
      rw [hx_eq]
      exact mem_arrangement_of_vSeg hseg (by omega) hy₁ hy₂
  · intro y hy₁ hy₂
    by_cases hjlast : j = 4 * m - 3
    · have hx_eq : ((x0 + 4 + 3 * (j : ℤ) : ℤ) : ℝ) = ((xR : ℤ) : ℝ) := by
        exact_mod_cast (show x0 + 4 + 3 * (j : ℤ) = xR by unfold xR x0 indXR; omega)
      rw [hx_eq]
      exact mem_arrangement_of_vSeg (a := 0) (b := 3)
        (mem_indSubdivision_of_var hi (by simp [indVarSegs, xR, m])) (by omega)
        hy₁ (by norm_num at hy₁ hy₂ ⊢; linarith)
    · have hseg : vSeg (x0 + 4 + 3 * (j : ℤ)) 0 1 ∈ indSubdivision φ := by
        apply mem_indSubdivision_of_var hi; unfold indVarSegs; apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), by simp [x0, m]⟩
      exact mem_arrangement_of_vSeg hseg (by omega) hy₁ hy₂
  · intro x hx₁ hx₂
    have hseg : hSeg x0 (xR + 1) 0 ∈ indSubdivision φ :=
      mem_indSubdivision_of_var hi (by simp [indVarSegs, x0, xR, m])
    exact mem_arrangement_of_hSeg hseg (by dsimp only [x0, xR, m]; omega)
      (le_trans (by exact_mod_cast (show x0 ≤ x0 + 1 + 3 * (j : ℤ) by omega)) hx₁)
      (le_trans hx₂ (by exact_mod_cast (show x0 + 4 + 3 * (j : ℤ) ≤ xR + 1 by
        dsimp only [x0, xR, m]; omega)))
  · intro x hx₁ hx₂
    have hseg : hSeg (x0 + 1) xR 1 ∈ indSubdivision φ :=
      mem_indSubdivision_of_var hi (by simp [indVarSegs, x0, xR, m])
    exact mem_arrangement_of_hSeg hseg hxr.le
      (le_trans (by exact_mod_cast (show x0 + 1 ≤ x0 + 1 + 3 * (j : ℤ) by omega)) hx₁)
      (le_trans hx₂ (by exact_mod_cast hjR))

/-- Integer coordinates `(x₁, x₂, y₁, y₂)` of the 10 clause rectangles `r_c^k` (`k : Fin 10`) for
clause `c`. -/
@[expose] def indClauseRectCoords (φ : RP3SATInstance) (c : RP3SATClause) (k : Fin 10) :
    ℤ × ℤ × ℤ × ℤ :=
  let x1L := indLegX φ c c.v1 c.p1
  let x1R := x1L + 1
  let x2L := indLegX φ c c.v2 c.p2
  let x2R := x2L + 1
  let x3L := indLegX φ c c.v3 c.p3
  let x3R := x3L + 1
  let hz : ℤ := (c.height : ℤ)
  match c.side with
  | true =>
    let y0 := 5 * hz + 2; let y1 := 5 * hz + 3; let y2 := 5 * hz + 4; let y3 := 5 * hz + 5
    match k with
    | ⟨0, _⟩ => (x1R, x3L, y1, y2)
    | ⟨1, _⟩ => (x1L, x1R, 3, y2)
    | ⟨2, _⟩ => (x2L, x2R, 3, y1)
    | ⟨3, _⟩ => (x3L, x3R, 3, y2)
    | ⟨4, _⟩ => (x1R, x2L - 1, y0, y1)
    | ⟨5, _⟩ => (x2L - 1, x2L, y0, y1)
    | ⟨6, _⟩ => (x2R, x2R + 1, y0, y1)
    | ⟨7, _⟩ => (x2R + 1, x3L, y0, y1)
    | ⟨8, _⟩ => (x1R, x2L, y2, y3)
    | ⟨9, _⟩ => (x2L, x3L, y2, y3)
  | false =>
    let y0 := -5 * hz + 1; let y1 := -5 * hz; let y2 := -5 * hz - 1; let y3 := -5 * hz - 2
    match k with
    | ⟨0, _⟩ => (x1R, x3L, y2, y1)
    | ⟨1, _⟩ => (x1L, x1R, y2, 0)
    | ⟨2, _⟩ => (x2L, x2R, y1, 0)
    | ⟨3, _⟩ => (x3L, x3R, y2, 0)
    | ⟨4, _⟩ => (x1R, x2L - 1, y1, y0)
    | ⟨5, _⟩ => (x2L - 1, x2L, y1, y0)
    | ⟨6, _⟩ => (x2R, x2R + 1, y1, y0)
    | ⟨7, _⟩ => (x2R + 1, x3L, y1, y0)
    | ⟨8, _⟩ => (x1R, x2L, y3, y2)
    | ⟨9, _⟩ => (x2L, x3L, y3, y2)

/-- Closed clause rectangle `r_c^k` (`k : Fin 10`). -/
@[expose] def indClauseRect (φ : RP3SATInstance) (c : RP3SATClause) (k : Fin 10) : Set (ℝ × ℝ) :=
  let (x₁, x₂, y₁, y₂) := indClauseRectCoords φ c k
  intRect x₁ x₂ y₁ y₂

/-- Open clause rectangle `intOpenRect` for `r_c^k` (`k : Fin 10`). -/
@[expose] def indClauseOpenRect (φ : RP3SATInstance) (c : RP3SATClause) (k : Fin 10) :
    Set (ℝ × ℝ) :=
  let (x₁, x₂, y₁, y₂) := indClauseRectCoords φ c k
  intOpenRect x₁ x₂ y₁ y₂

lemma indClauseRectCoords_eq (φ : RP3SATInstance) (c : RP3SATClause) (k : Fin 10) :
    indClauseRectCoords φ c k =
      let x1L := indLegX φ c c.v1 c.p1
      let x1R := x1L + 1
      let x2L := indLegX φ c c.v2 c.p2
      let x2R := x2L + 1
      let x3L := indLegX φ c c.v3 c.p3
      let x3R := x3L + 1
      let hz : ℤ := (c.height : ℤ)
      match c.side with
      | true =>
        let y0 := 5 * hz + 2; let y1 := 5 * hz + 3; let y2 := 5 * hz + 4; let y3 := 5 * hz + 5
        match k with
        | ⟨0, _⟩ => (x1R, x3L, y1, y2) | ⟨1, _⟩ => (x1L, x1R, 3, y2)
        | ⟨2, _⟩ => (x2L, x2R, 3, y1) | ⟨3, _⟩ => (x3L, x3R, 3, y2)
        | ⟨4, _⟩ => (x1R, x2L - 1, y0, y1) | ⟨5, _⟩ => (x2L - 1, x2L, y0, y1)
        | ⟨6, _⟩ => (x2R, x2R + 1, y0, y1) | ⟨7, _⟩ => (x2R + 1, x3L, y0, y1)
        | ⟨8, _⟩ => (x1R, x2L, y2, y3) | ⟨9, _⟩ => (x2L, x3L, y2, y3)
      | false =>
        let y0 := -5 * hz + 1; let y1 := -5 * hz; let y2 := -5 * hz - 1; let y3 := -5 * hz - 2
        match k with
        | ⟨0, _⟩ => (x1R, x3L, y2, y1) | ⟨1, _⟩ => (x1L, x1R, y2, 0)
        | ⟨2, _⟩ => (x2L, x2R, y1, 0) | ⟨3, _⟩ => (x3L, x3R, y2, 0)
        | ⟨4, _⟩ => (x1R, x2L - 1, y1, y0) | ⟨5, _⟩ => (x2L - 1, x2L, y1, y0)
        | ⟨6, _⟩ => (x2R, x2R + 1, y1, y0) | ⟨7, _⟩ => (x2R + 1, x3L, y1, y0)
        | ⟨8, _⟩ => (x1R, x2L, y3, y2) | ⟨9, _⟩ => (x2L, x3L, y3, y2) := rfl

lemma indClauseRect_eq (φ : RP3SATInstance) (c : RP3SATClause) (k : Fin 10) :
    indClauseRect φ c k =
      let (x₁, x₂, y₁, y₂) := indClauseRectCoords φ c k
      intRect x₁ x₂ y₁ y₂ := rfl

lemma indClauseOpenRect_eq (φ : RP3SATInstance) (c : RP3SATClause) (k : Fin 10) :
    indClauseOpenRect φ c k =
      let (x₁, x₂, y₁, y₂) := indClauseRectCoords φ c k
      intOpenRect x₁ x₂ y₁ y₂ := rfl

/-- Every segment of another clause `c' ≠ c` is disjoint from every open rectangle `r_c^k`
of `c`. -/
lemma ind_otherClause_disjoint_clauseRect {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c c' : RP3SATClause} (hc : c ∈ φ.clauses) (hc' : c' ∈ φ.clauses) (hne : c' ≠ c)
    (k : Fin 10) :
    let (x₁, x₂, y₁, y₂) := indClauseRectCoords φ c k
    ∀ s ∈ indClauseSegs φ c',
      Disjoint (intOpenRect x₁ x₂ y₁ y₂) (Cslib.Orthogonal.segment s.1 s.2) := by
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hh' := (hval.2.2.2.1 c' hc').2.2.2
  have hxo := indClause_x_order hval hc
  have hxo' := indClause_x_order hval hc'
  -- Helper: either `c'` is on the opposite side, or separated in height/x!
  intro s hs
  -- Split on `c.side` and `c'.side`:
  by_cases hside : c.side = c'.side
  · -- Same side: compare `c.height` and `c'.height`
    have ht1' : clauseTouches c' c'.v1 = true := by simp [clauseTouches_eq]
    have ht2' : clauseTouches c' c'.v2 = true := by simp [clauseTouches_eq]
    have ht3' : clauseTouches c' c'.v3 = true := by simp [clauseTouches_eq]
    unfold indClauseSegs at hs
    cases hcs : c.side
    · have hcs' : c'.side = false := hside.symm.trans hcs
      simp only [hcs', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases lt_trichotomy c'.height c.height with hlt | heq | hgt
      · have hleg1 := indLeg_outside_lower_clause hval hc' hc hside.symm hlt (v := c.v1)
          (by simp [clauseTouches_eq]) c.p1
        have hleg2 := indLeg_outside_lower_clause hval hc' hc hside.symm hlt (v := c.v2)
          (by simp [clauseTouches_eq]) c.p2
        have hleg3 := indLeg_outside_lower_clause hval hc' hc hside.symm hlt (v := c.v3)
          (by simp [clauseTouches_eq]) c.p3
        fin_cases k <;>
          (dsimp only;
           rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
             rfl | rfl | rfl
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega))
      · have hsep := indClause_sameHeight_sep hval hc' hc hne hside.symm heq
        fin_cases k <;>
          (dsimp only;
           rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
             rfl | rfl | rfl
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega))
      · have ho1 := indLeg_outside_lower_clause hval hc hc' hside hgt ht1' c'.p1
        have ho2 := indLeg_outside_lower_clause hval hc hc' hside hgt ht2' c'.p2
        have ho3 := indLeg_outside_lower_clause hval hc hc' hside hgt ht3' c'.p3
        fin_cases k <;>
          (dsimp only;
           rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
             rfl | rfl | rfl
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega))
    · have hcs' : c'.side = true := hside.symm.trans hcs
      simp only [hcs', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases lt_trichotomy c'.height c.height with hlt | heq | hgt
      · have hleg1 := indLeg_outside_lower_clause hval hc' hc hside.symm hlt (v := c.v1)
          (by simp [clauseTouches_eq]) c.p1
        have hleg2 := indLeg_outside_lower_clause hval hc' hc hside.symm hlt (v := c.v2)
          (by simp [clauseTouches_eq]) c.p2
        have hleg3 := indLeg_outside_lower_clause hval hc' hc hside.symm hlt (v := c.v3)
          (by simp [clauseTouches_eq]) c.p3
        fin_cases k <;>
          (dsimp only;
           rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
             rfl | rfl | rfl
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega))
      · have hsep := indClause_sameHeight_sep hval hc' hc hne hside.symm heq
        fin_cases k <;>
          (dsimp only;
           rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
             rfl | rfl | rfl
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega))
      · have ho1 := indLeg_outside_lower_clause hval hc hc' hside hgt ht1' c'.p1
        have ho2 := indLeg_outside_lower_clause hval hc hc' hside hgt ht2' c'.p2
        have ho3 := indLeg_outside_lower_clause hval hc hc' hside hgt ht3' c'.p3
        fin_cases k <;>
          (dsimp only;
           rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
             rfl | rfl | rfl
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega))
  · -- Opposite sides: strictly separated by `y ≤ 0` vs `y ≥ 3`!
    unfold indClauseSegs at hs
    cases hcs : c.side
    · have hcs' : c'.side = true := by cases h' : c'.side <;> simp_all
      simp only [hcs', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs
      fin_cases k <;>
        (dsimp only;
         rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_hSeg (by omega) (by omega))
    · have hcs' : c'.side = false := by cases h' : c'.side <;> simp_all
      simp only [hcs', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      fin_cases k <;>
        (dsimp only;
         rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
           rfl | rfl | rfl
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
         · exact disjoint_intOpenRect_hSeg (by omega) (by omega))

/-- Every segment of `indSubdivision φ` is disjoint from the open interior of clause rectangle
`r_c^k`. -/
lemma ind_seg_disjoint_clauseRect {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (k : Fin 10) :
    let (x₁, x₂, y₁, y₂) := indClauseRectCoords φ c k
    ∀ s ∈ indSubdivision φ,
      Disjoint (intOpenRect x₁ x₂ y₁ y₂) (Cslib.Orthogonal.segment s.1 s.2) := by
  have hm := hval.2.1
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hxo := indClause_x_order hval hc
  intro s hs
  unfold indSubdivision at hs
  rcases List.mem_append.mp hs with hvar | hcls
  · obtain ⟨i', _, hs_i⟩ := List.mem_flatMap.mp hvar
    have hxr' : indX0 φ.clauses.length i' + 1 < indXR φ.clauses.length i' := by
      unfold indXR; omega
    -- Variable segments all satisfy `0 ≤ y ≤ 3`, while clause rectangles lie in `y ≤ 0` or `y ≥ 3`
    have hy_var :
        (indClauseRectCoords φ c k).2.2.2 ≤ 0 ∨ 3 ≤ (indClauseRectCoords φ c k).2.2.1 := by
      cases hcs : c.side <;> fin_cases k <;> (simp only [indClauseRectCoords, hcs]; omega)
    change Disjoint (intOpenRect (indClauseRectCoords φ c k).1 (indClauseRectCoords φ c k).2.1
      (indClauseRectCoords φ c k).2.2.1 (indClauseRectCoords φ c k).2.2.2) _
    generalize hrect : indClauseRectCoords φ c k = rect at hy_var ⊢
    rcases rect with ⟨x₁, x₂, y₁, y₂⟩
    dsimp only at hy_var ⊢
    unfold indVarSegs at hs_i
    rcases List.mem_append.mp hs_i with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
    · obtain ⟨t, _, hs_t⟩ := List.mem_flatMap.mp h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
      rcases hs_t with rfl | rfl
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  · obtain ⟨c', hc', hs_c'⟩ := List.mem_flatMap.mp hcls
    by_cases hcc : c' = c
    · subst c'
      unfold indClauseSegs at hs_c'
      cases hcs : c.side
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at hs_c'
        fin_cases k <;>
          (dsimp only;
           rcases hs_c' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
             rfl | rfl | rfl
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega))
      · simp only [hcs, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs_c'
        fin_cases k <;>
          (dsimp only;
           rcases hs_c' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
             rfl | rfl | rfl
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
           · exact disjoint_intOpenRect_hSeg (by omega) (by omega))
    · exact ind_otherClause_disjoint_clauseRect hval hc hc' hcc k s hs_c'

/-- Helper for proving boundary membership of a clause rectangle using one vertical/horizontal
segment of `c` or of one of its variables `c.v1, c.v2, c.v3`. -/
private lemma indClause_hWall_var {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) {v : ℕ} (hv : v < φ.numVars) {pol : Bool}
    {y : ℤ} (hy : y = 0 ∨ y = 3) :
    ∀ x : ℝ, ((indLegX φ c v pol : ℤ) : ℝ) ≤ x → x ≤ ((indLegX φ c v pol + 1 : ℤ) : ℝ) →
      (x, (y : ℝ)) ∈ arrangement (indSubdivision φ) := by
  have hm := hval.2.1
  have hb := indLegX_bounds hval hc v pol
  have hxr : indX0 φ.clauses.length v ≤ indXR φ.clauses.length v + 1 := by unfold indXR; omega
  intro x hx₁ hx₂
  rcases hy with rfl | rfl
  · exact mem_arrangement_of_hSeg (mem_indSubdivision_of_var hv (by simp [indVarSegs])) hxr
      (le_trans (by exact_mod_cast (show indX0 φ.clauses.length v ≤ indLegX φ c v pol by omega))
        hx₁)
      (le_trans hx₂ (by exact_mod_cast (show indLegX φ c v pol + 1 ≤
        indXR φ.clauses.length v + 1 by omega)))
  · exact mem_arrangement_of_hSeg (mem_indSubdivision_of_var hv (by simp [indVarSegs])) hxr
      (le_trans (by exact_mod_cast (show indX0 φ.clauses.length v ≤ indLegX φ c v pol by omega))
        hx₁)
      (le_trans hx₂ (by exact_mod_cast (show indLegX φ c v pol + 1 ≤
        indXR φ.clauses.length v + 1 by omega)))

private lemma mem_arr_vSeg_clause {φ : RP3SATInstance} {c : RP3SATClause} (hc : c ∈ φ.clauses)
    {x a b y₁ y₂ : ℤ} (hmem : vSeg x a b ∈ indClauseSegs φ c) (hab : a ≤ b)
    (ha : a ≤ y₁) (hb : y₂ ≤ b) :
    ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x : ℝ), y) ∈ arrangement (indSubdivision φ) :=
  fun _ hy₁ hy₂ => mem_arrangement_of_vSeg (mem_indSubdivision_of_clause hc hmem) hab
    (le_trans (by exact_mod_cast ha) hy₁) (le_trans hy₂ (by exact_mod_cast hb))

private lemma mem_arr_hSeg_clause {φ : RP3SATInstance} {c : RP3SATClause} (hc : c ∈ φ.clauses)
    {a b y x₁ x₂ : ℤ} (hmem : hSeg a b y ∈ indClauseSegs φ c) (hab : a ≤ b)
    (ha : a ≤ x₁) (hb : x₂ ≤ b) :
    ∀ x : ℝ, (x₁ : ℝ) ≤ x → x ≤ (x₂ : ℝ) → (x, (y : ℝ)) ∈ arrangement (indSubdivision φ) :=
  fun _ hx₁ hx₂ => mem_arrangement_of_hSeg (mem_indSubdivision_of_clause hc hmem) hab
    (le_trans (by exact_mod_cast ha) hx₁) (le_trans hx₂ (by exact_mod_cast hb))

/-- Every clause rectangle `r_c^k` (`k : Fin 10`) is an open face in
`boundedOpenFaces (indSubdivision φ)`. -/
lemma indClauseRect_open_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (k : Fin 10) :
    indClauseOpenRect φ c k ∈ boundedOpenFaces (indSubdivision φ) := by
  rcases hval.2.2.2.1 c hc with ⟨hv12, hv23, hv3n, hh⟩
  have hv1 : c.v1 < φ.numVars := by omega
  have hv2 : c.v2 < φ.numVars := by omega
  have hv3 : c.v3 < φ.numVars := by omega
  have hxo := indClause_x_order hval hc
  have hdisj := ind_seg_disjoint_clauseRect hval hc k
  unfold indClauseOpenRect
  cases hcs : c.side
  · -- Bottom clause (`c.side = false`)
    set x1L := indLegX φ c c.v1 c.p1
    set x1R := x1L + 1
    set x2L := indLegX φ c c.v2 c.p2
    set x2R := x2L + 1
    set x3L := indLegX φ c c.v3 c.p3
    set x3R := x3L + 1
    set y0 : ℤ := -5 * (c.height : ℤ) + 1
    set y1 : ℤ := -5 * (c.height : ℤ)
    set y2 : ℤ := -5 * (c.height : ℤ) - 1
    set y3 : ℤ := -5 * (c.height : ℤ) - 2
    have hV : ∀ x a b, vSeg x a b ∈ indClauseSegs φ c → ∀ y₁ y₂, a ≤ b → a ≤ y₁ → y₂ ≤ b →
        ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x : ℝ), y) ∈ arrangement (indSubdivision φ) :=
      fun _ _ _ hm _ _ hab ha hb => mem_arr_vSeg_clause hc hm hab ha hb
    have hH : ∀ a b y, hSeg a b y ∈ indClauseSegs φ c → ∀ x₁ x₂, a ≤ b → a ≤ x₁ → x₂ ≤ b →
        ∀ x : ℝ, (x₁ : ℝ) ≤ x → x ≤ (x₂ : ℝ) → (x, (y : ℝ)) ∈ arrangement (indSubdivision φ) :=
      fun _ _ _ hm _ _ hab ha hb => mem_arr_hSeg_clause hc hm hab ha hb
    have hm_c : ∀ s, s ∈ ([vSeg x1L y2 0, vSeg x1R y3 0, vSeg (x2L - 1) y1 y0, vSeg x2L y1 0,
        vSeg x2L y3 y2, vSeg x2R y1 0, vSeg (x2R + 1) y1 y0, vSeg x3L y3 0, vSeg x3R y2 0,
        hSeg x1R x2L y0, hSeg x2R x3L y0, hSeg x1R x3L y1, hSeg x1L x3R y2, hSeg x1R x3L y3]) →
        s ∈ indClauseSegs φ c := fun s hs => by
      simpa [indClauseSegs, hcs, x1L, x1R, x2L, x2R, x3L, x3R, y0, y1, y2, y3] using hs
    fin_cases k <;>
      (simp only [indClauseRectCoords, hcs] at hdisj ⊢;
       apply intOpenRect_mem_boundedOpenFaces (by omega) (by omega) hdisj)
    · exact hV x1R y3 0 (hm_c _ (by simp)) y2 y1 (by omega) (by omega) (by omega)
    · exact hV x3L y3 0 (hm_c _ (by simp)) y2 y1 (by omega) (by omega) (by omega)
    · exact hH x1L x3R y2 (hm_c _ (by simp)) x1R x3L (by omega) (by omega) (by omega)
    · exact hH x1R x3L y1 (hm_c _ (by simp)) x1R x3L (by omega) (by omega) (by omega)
    · exact hV x1L y2 0 (hm_c _ (by simp)) y2 0 (by omega) (by omega) (by omega)
    · exact hV x1R y3 0 (hm_c _ (by simp)) y2 0 (by omega) (by omega) (by omega)
    · exact hH x1L x3R y2 (hm_c _ (by simp)) x1L x1R (by omega) (by omega) (by omega)
    · exact indClause_hWall_var hval hc hv1 (Or.inl rfl)
    · exact hV x2L y1 0 (hm_c _ (by simp)) y1 0 (by omega) (by omega) (by omega)
    · exact hV x2R y1 0 (hm_c _ (by simp)) y1 0 (by omega) (by omega) (by omega)
    · exact hH x1R x3L y1 (hm_c _ (by simp)) x2L x2R (by omega) (by omega) (by omega)
    · exact indClause_hWall_var hval hc hv2 (Or.inl rfl)
    · exact hV x3L y3 0 (hm_c _ (by simp)) y2 0 (by omega) (by omega) (by omega)
    · exact hV x3R y2 0 (hm_c _ (by simp)) y2 0 (by omega) (by omega) (by omega)
    · exact hH x1L x3R y2 (hm_c _ (by simp)) x3L x3R (by omega) (by omega) (by omega)
    · exact indClause_hWall_var hval hc hv3 (Or.inl rfl)
    · exact hV x1R y3 0 (hm_c _ (by simp)) y1 y0 (by omega) (by omega) (by omega)
    · exact hV (x2L - 1) y1 y0 (hm_c _ (by simp)) y1 y0 (by omega) (by omega) (by omega)
    · exact hH x1R x3L y1 (hm_c _ (by simp)) x1R (x2L - 1) (by omega) (by omega) (by omega)
    · exact hH x1R x2L y0 (hm_c _ (by simp)) x1R (x2L - 1) (by omega) (by omega) (by omega)
    · exact hV (x2L - 1) y1 y0 (hm_c _ (by simp)) y1 y0 (by omega) (by omega) (by omega)
    · exact hV x2L y1 0 (hm_c _ (by simp)) y1 y0 (by omega) (by omega) (by omega)
    · exact hH x1R x3L y1 (hm_c _ (by simp)) (x2L - 1) x2L (by omega) (by omega) (by omega)
    · exact hH x1R x2L y0 (hm_c _ (by simp)) (x2L - 1) x2L (by omega) (by omega) (by omega)
    · exact hV x2R y1 0 (hm_c _ (by simp)) y1 y0 (by omega) (by omega) (by omega)
    · exact hV (x2R + 1) y1 y0 (hm_c _ (by simp)) y1 y0 (by omega) (by omega) (by omega)
    · exact hH x1R x3L y1 (hm_c _ (by simp)) x2R (x2R + 1) (by omega) (by omega) (by omega)
    · exact hH x2R x3L y0 (hm_c _ (by simp)) x2R (x2R + 1) (by omega) (by omega) (by omega)
    · exact hV (x2R + 1) y1 y0 (hm_c _ (by simp)) y1 y0 (by omega) (by omega) (by omega)
    · exact hV x3L y3 0 (hm_c _ (by simp)) y1 y0 (by omega) (by omega) (by omega)
    · exact hH x1R x3L y1 (hm_c _ (by simp)) (x2R + 1) x3L (by omega) (by omega) (by omega)
    · exact hH x2R x3L y0 (hm_c _ (by simp)) (x2R + 1) x3L (by omega) (by omega) (by omega)
    · exact hV x1R y3 0 (hm_c _ (by simp)) y3 y2 (by omega) (by omega) (by omega)
    · exact hV x2L y3 y2 (hm_c _ (by simp)) y3 y2 (by omega) (by omega) (by omega)
    · exact hH x1R x3L y3 (hm_c _ (by simp)) x1R x2L (by omega) (by omega) (by omega)
    · exact hH x1L x3R y2 (hm_c _ (by simp)) x1R x2L (by omega) (by omega) (by omega)
    · exact hV x2L y3 y2 (hm_c _ (by simp)) y3 y2 (by omega) (by omega) (by omega)
    · exact hV x3L y3 0 (hm_c _ (by simp)) y3 y2 (by omega) (by omega) (by omega)
    · exact hH x1R x3L y3 (hm_c _ (by simp)) x2L x3L (by omega) (by omega) (by omega)
    · exact hH x1L x3R y2 (hm_c _ (by simp)) x2L x3L (by omega) (by omega) (by omega)
  · -- Top clause (`c.side = true`)
    set x1L := indLegX φ c c.v1 c.p1
    set x1R := x1L + 1
    set x2L := indLegX φ c c.v2 c.p2
    set x2R := x2L + 1
    set x3L := indLegX φ c c.v3 c.p3
    set x3R := x3L + 1
    set y0 : ℤ := 5 * (c.height : ℤ) + 2
    set y1 : ℤ := 5 * (c.height : ℤ) + 3
    set y2 : ℤ := 5 * (c.height : ℤ) + 4
    set y3 : ℤ := 5 * (c.height : ℤ) + 5
    have hV : ∀ x a b, vSeg x a b ∈ indClauseSegs φ c → ∀ y₁ y₂, a ≤ b → a ≤ y₁ → y₂ ≤ b →
        ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x : ℝ), y) ∈ arrangement (indSubdivision φ) :=
      fun _ _ _ hm _ _ hab ha hb => mem_arr_vSeg_clause hc hm hab ha hb
    have hH : ∀ a b y, hSeg a b y ∈ indClauseSegs φ c → ∀ x₁ x₂, a ≤ b → a ≤ x₁ → x₂ ≤ b →
        ∀ x : ℝ, (x₁ : ℝ) ≤ x → x ≤ (x₂ : ℝ) → (x, (y : ℝ)) ∈ arrangement (indSubdivision φ) :=
      fun _ _ _ hm _ _ hab ha hb => mem_arr_hSeg_clause hc hm hab ha hb
    have hm_c : ∀ s, s ∈ ([vSeg x1L 3 y2, vSeg x1R 3 y3, vSeg (x2L - 1) y0 y1, vSeg x2L 3 y1,
        vSeg x2L y2 y3, vSeg x2R 3 y1, vSeg (x2R + 1) y0 y1, vSeg x3L 3 y3, vSeg x3R 3 y2,
        hSeg x1R x2L y0, hSeg x2R x3L y0, hSeg x1R x3L y1, hSeg x1L x3R y2, hSeg x1R x3L y3]) →
        s ∈ indClauseSegs φ c := fun s hs => by
      simpa [indClauseSegs, hcs, x1L, x1R, x2L, x2R, x3L, x3R, y0, y1, y2, y3] using hs
    fin_cases k <;>
      (simp only [indClauseRectCoords, hcs] at hdisj ⊢;
       apply intOpenRect_mem_boundedOpenFaces (by omega) (by omega) hdisj)
    · exact hV x1R 3 y3 (hm_c _ (by simp)) y1 y2 (by omega) (by omega) (by omega)
    · exact hV x3L 3 y3 (hm_c _ (by simp)) y1 y2 (by omega) (by omega) (by omega)
    · exact hH x1R x3L y1 (hm_c _ (by simp)) x1R x3L (by omega) (by omega) (by omega)
    · exact hH x1L x3R y2 (hm_c _ (by simp)) x1R x3L (by omega) (by omega) (by omega)
    · exact hV x1L 3 y2 (hm_c _ (by simp)) 3 y2 (by omega) (by omega) (by omega)
    · exact hV x1R 3 y3 (hm_c _ (by simp)) 3 y2 (by omega) (by omega) (by omega)
    · exact indClause_hWall_var hval hc hv1 (Or.inr rfl)
    · exact hH x1L x3R y2 (hm_c _ (by simp)) x1L x1R (by omega) (by omega) (by omega)
    · exact hV x2L 3 y1 (hm_c _ (by simp)) 3 y1 (by omega) (by omega) (by omega)
    · exact hV x2R 3 y1 (hm_c _ (by simp)) 3 y1 (by omega) (by omega) (by omega)
    · exact indClause_hWall_var hval hc hv2 (Or.inr rfl)
    · exact hH x1R x3L y1 (hm_c _ (by simp)) x2L x2R (by omega) (by omega) (by omega)
    · exact hV x3L 3 y3 (hm_c _ (by simp)) 3 y2 (by omega) (by omega) (by omega)
    · exact hV x3R 3 y2 (hm_c _ (by simp)) 3 y2 (by omega) (by omega) (by omega)
    · exact indClause_hWall_var hval hc hv3 (Or.inr rfl)
    · exact hH x1L x3R y2 (hm_c _ (by simp)) x3L x3R (by omega) (by omega) (by omega)
    · exact hV x1R 3 y3 (hm_c _ (by simp)) y0 y1 (by omega) (by omega) (by omega)
    · exact hV (x2L - 1) y0 y1 (hm_c _ (by simp)) y0 y1 (by omega) (by omega) (by omega)
    · exact hH x1R x2L y0 (hm_c _ (by simp)) x1R (x2L - 1) (by omega) (by omega) (by omega)
    · exact hH x1R x3L y1 (hm_c _ (by simp)) x1R (x2L - 1) (by omega) (by omega) (by omega)
    · exact hV (x2L - 1) y0 y1 (hm_c _ (by simp)) y0 y1 (by omega) (by omega) (by omega)
    · exact hV x2L 3 y1 (hm_c _ (by simp)) y0 y1 (by omega) (by omega) (by omega)
    · exact hH x1R x2L y0 (hm_c _ (by simp)) (x2L - 1) x2L (by omega) (by omega) (by omega)
    · exact hH x1R x3L y1 (hm_c _ (by simp)) (x2L - 1) x2L (by omega) (by omega) (by omega)
    · exact hV x2R 3 y1 (hm_c _ (by simp)) y0 y1 (by omega) (by omega) (by omega)
    · exact hV (x2R + 1) y0 y1 (hm_c _ (by simp)) y0 y1 (by omega) (by omega) (by omega)
    · exact hH x2R x3L y0 (hm_c _ (by simp)) x2R (x2R + 1) (by omega) (by omega) (by omega)
    · exact hH x1R x3L y1 (hm_c _ (by simp)) x2R (x2R + 1) (by omega) (by omega) (by omega)
    · exact hV (x2R + 1) y0 y1 (hm_c _ (by simp)) y0 y1 (by omega) (by omega) (by omega)
    · exact hV x3L 3 y3 (hm_c _ (by simp)) y0 y1 (by omega) (by omega) (by omega)
    · exact hH x2R x3L y0 (hm_c _ (by simp)) (x2R + 1) x3L (by omega) (by omega) (by omega)
    · exact hH x1R x3L y1 (hm_c _ (by simp)) (x2R + 1) x3L (by omega) (by omega) (by omega)
    · exact hV x1R 3 y3 (hm_c _ (by simp)) y2 y3 (by omega) (by omega) (by omega)
    · exact hV x2L y2 y3 (hm_c _ (by simp)) y2 y3 (by omega) (by omega) (by omega)
    · exact hH x1L x3R y2 (hm_c _ (by simp)) x1R x2L (by omega) (by omega) (by omega)
    · exact hH x1R x3L y3 (hm_c _ (by simp)) x1R x2L (by omega) (by omega) (by omega)
    · exact hV x2L y2 y3 (hm_c _ (by simp)) y2 y3 (by omega) (by omega) (by omega)
    · exact hV x3L 3 y3 (hm_c _ (by simp)) y2 y3 (by omega) (by omega) (by omega)
    · exact hH x1L x3R y2 (hm_c _ (by simp)) x2L x3L (by omega) (by omega) (by omega)
    · exact hH x1R x3L y3 (hm_c _ (by simp)) x2L x3L (by omega) (by omega) (by omega)

private lemma indRect_of_open {segs : SubdivisionInput} {x₁ x₂ y₁ y₂ : ℤ}
    (hx : x₁ < x₂) (hy : y₁ < y₂) (hopen : intOpenRect x₁ x₂ y₁ y₂ ∈ boundedOpenFaces segs) :
    intRect x₁ x₂ y₁ y₂ ∈ rectFaces segs :=
  ⟨⟨intOpenRect x₁ x₂ y₁ y₂, hopen, closure_intOpenRect hx hy⟩,
    ⟨(x₁ : ℝ), (x₂ : ℝ), (y₁ : ℝ), (y₂ : ℝ), by exact_mod_cast hx, by exact_mod_cast hy, rfl⟩⟩

lemma indClauseRect_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (k : Fin 10) :
    indClauseRect φ c k ∈ rectFaces (indSubdivision φ) := by
  have h := indClauseRect_open_mem hval hc k
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hxo := indClause_x_order hval hc
  unfold indClauseRect
  unfold indClauseOpenRect at h
  cases hcs : c.side <;> fin_cases k <;>
    (simp only [indClauseRectCoords, hcs] at h ⊢;
     exact indRect_of_open (by omega) (by omega) h)

/-! ### 4. Variable Cycle Indexing (`C_{8m - 2}`) and Coordinate Membership Helpers -/

/-- Even-cycle rectangle `r_k` (`k : Fin (8m - 2)`) of variable gadget `i`:
* `k = 0`: `R₁`
* `1 ≤ k ≤ 4m - 2`: top rectangle `j = k - 1`
* `k = 4m - 1`: `R₃`
* `4m ≤ k < 8m - 2`: bottom rectangle `j = (8m - 3) - k`. -/
@[expose] def indCycleRect (m i k : ℕ) : Set (ℝ × ℝ) :=
  let x0 := indX0 m i
  let xR := indXR m i
  if k = 0 then intRect x0 (x0 + 1) 0 3
  else if k ≤ 4 * m - 2 then
    intRect (x0 + 1 + 3 * ((k - 1 : ℕ) : ℤ)) (x0 + 4 + 3 * ((k - 1 : ℕ) : ℤ)) 2 3
  else if k = 4 * m - 1 then intRect xR (xR + 1) 0 3
  else
    let j := (8 * m - 3) - k
    intRect (x0 + 1 + 3 * (j : ℤ)) (x0 + 4 + 3 * (j : ℤ)) 0 1

lemma indCycleRect_eq (m i k : ℕ) :
    indCycleRect m i k =
      let x0 := indX0 m i
      let xR := indXR m i
      if k = 0 then intRect x0 (x0 + 1) 0 3
      else if k ≤ 4 * m - 2 then
        intRect (x0 + 1 + 3 * ((k - 1 : ℕ) : ℤ)) (x0 + 4 + 3 * ((k - 1 : ℕ) : ℤ)) 2 3
      else if k = 4 * m - 1 then intRect xR (xR + 1) 0 3
      else
        let j := (8 * m - 3) - k
        intRect (x0 + 1 + 3 * (j : ℤ)) (x0 + 4 + 3 * (j : ℤ)) 0 1 := rfl

lemma indCycleRect_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i k : ℕ}
    (hi : i < φ.numVars) :
    indCycleRect φ.clauses.length i k ∈ rectFaces (indSubdivision φ) := by
  have hm := hval.2.1
  unfold indCycleRect
  split_ifs with h0 htop hmid
  · exact indRect_of_open (by omega) (by omega) (indR1_open_mem hval hi)
  · exact indRect_of_open (by omega) (by omega) (indTopRect_open_mem hval hi (by omega))
  · exact indRect_of_open (by omega) (by omega) (indR3_open_mem hval hi)
  · exact indRect_of_open (by omega) (by omega) (indBotRect_open_mem hval hi (by omega))

lemma indR5_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i : ℕ} (hi : i < φ.numVars) :
    intRect (indX0 φ.clauses.length i + 1) (indXR φ.clauses.length i) 1 2 ∈
      rectFaces (indSubdivision φ) := by
  have hm := hval.2.1
  have hxr : indX0 φ.clauses.length i + 1 < indXR φ.clauses.length i := by unfold indXR; omega
  exact indRect_of_open hxr (by omega) (indR5_open_mem hval hi)

lemma indCycleRect_adj_next {m i k : ℕ} (hm : 1 ≤ m) (hk : k < 8 * m - 2) :
    (indCycleRect m i k ∩ indCycleRect m i ((k + 1) % (8 * m - 2))).Nonempty := by
  have hxr : indXR m i = indX0 m i + 1 + 3 * ((4 * m - 2 : ℕ) : ℤ) := by unfold indXR; omega
  unfold indCycleRect
  by_cases h0 : k = 0
  · subst h0
    have h1 : (0 + 1) % (8 * m - 2) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]; simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show 1 ≤ 4 * m - 2 by omega]
    rw [intRect_inter_nonempty_iff (by omega) (by omega) (by omega) (by omega)]; omega
  · by_cases htop : k < 4 * m - 2
    · have hmod : (k + 1) % (8 * m - 2) = k + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      simp only [h0, ↓reduceIte, show k ≤ 4 * m - 2 by omega, show k + 1 ≠ 0 by omega,
        show k + 1 ≤ 4 * m - 2 by omega]
      rw [intRect_inter_nonempty_iff (by omega) (by omega) (by omega) (by omega)]; omega
    · by_cases htop_last : k = 4 * m - 2
      · have hmod : (k + 1) % (8 * m - 2) = 4 * m - 1 := by
          rw [htop_last, show 4 * m - 2 + 1 = 4 * m - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        simp only [h0, ↓reduceIte, show k ≤ 4 * m - 2 by omega, show 4 * m - 1 ≠ 0 by omega,
          show ¬(4 * m - 1 ≤ 4 * m - 2) by omega]
        rw [intRect_inter_nonempty_iff (by omega) (by omega) (by omega) (by omega)]; omega
      · by_cases hmid : k = 4 * m - 1
        · have hmod : (k + 1) % (8 * m - 2) = 4 * m := by
            rw [hmid, show 4 * m - 1 + 1 = 4 * m by omega]; exact Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          simp only [hmid, show 4 * m - 1 ≠ 0 by omega, show ¬(4 * m - 1 ≤ 4 * m - 2) by omega,
            ↓reduceIte, show 4 * m ≠ 0 by omega, show ¬(4 * m ≤ 4 * m - 2) by omega,
            show 4 * m ≠ 4 * m - 1 by omega]
          rw [intRect_inter_nonempty_iff (by omega) (by omega) (by omega) (by omega)]; omega
        · by_cases hlast : k = 8 * m - 3
          · have hmod : (k + 1) % (8 * m - 2) = 0 := by
              rw [hlast, show 8 * m - 3 + 1 = 8 * m - 2 by omega, Nat.mod_self]
            rw [hmod]
            simp only [h0, ↓reduceIte, show ¬(k ≤ 4 * m - 2) by omega, hmid]
            rw [intRect_inter_nonempty_iff (by omega) (by omega) (by omega) (by omega)]; omega
          · have hmod : (k + 1) % (8 * m - 2) = k + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod]
            simp only [h0, ↓reduceIte, show ¬(k ≤ 4 * m - 2) by omega, hmid,
              show k + 1 ≠ 0 by omega, show ¬(k + 1 ≤ 4 * m - 2) by omega,
              show k + 1 ≠ 4 * m - 1 by omega]
            rw [intRect_inter_nonempty_iff (by omega) (by omega) (by omega) (by omega)]; omega

lemma indR5_adj_cycle {m i k : ℕ} (hm : 1 ≤ m) :
    (intRect (indX0 m i + 1) (indXR m i) 1 2 ∩ indCycleRect m i k).Nonempty := by
  have hxr : indXR m i = indX0 m i + 1 + 3 * ((4 * m - 2 : ℕ) : ℤ) := by unfold indXR; omega
  unfold indCycleRect
  split_ifs with h0 htop hmid <;>
    (rw [intRect_inter_nonempty_iff (by omega) (by omega) (by omega) (by omega)]; omega)

lemma ind_x_mem_xCoords {φ : RP3SATInstance} {i : ℕ}
    (hi : i < φ.numVars) {x : ℤ}
    (hx : x = indX0 φ.clauses.length i ∨ x = indX0 φ.clauses.length i + 1 ∨
      x = indXR φ.clauses.length i ∨ x = indXR φ.clauses.length i + 1 ∨
      ∃ t < 4 * φ.clauses.length - 3, x = indX0 φ.clauses.length i + 4 + 3 * (t : ℤ)) :
    x ∈ xCoords (indSubdivision φ) := by
  rw [mem_xCoords_iff]
  rcases hx with rfl | rfl | rfl | rfl | ⟨t, ht, rfl⟩
  · exact ⟨vSeg (indX0 φ.clauses.length i) 0 3,
      mem_indSubdivision_of_var hi (by simp [indVarSegs]), Or.inl rfl⟩
  · exact ⟨vSeg (indX0 φ.clauses.length i + 1) 0 3,
      mem_indSubdivision_of_var hi (by simp [indVarSegs]), Or.inl rfl⟩
  · exact ⟨vSeg (indXR φ.clauses.length i) 0 3,
      mem_indSubdivision_of_var hi (by simp [indVarSegs]), Or.inl rfl⟩
  · exact ⟨vSeg (indXR φ.clauses.length i + 1) 0 3,
      mem_indSubdivision_of_var hi (by simp [indVarSegs]), Or.inl rfl⟩
  · refine ⟨vSeg (indX0 φ.clauses.length i + 4 + 3 * (t : ℤ)) 2 3, ?_, Or.inl rfl⟩
    apply mem_indSubdivision_of_var hi; unfold indVarSegs; apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, by simp⟩

lemma ind_y0123_mem_yCoords {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {y : ℤ}
    (hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) : y ∈ yCoords (indSubdivision φ) := by
  have h0 : 0 < φ.numVars := hval.1
  rw [mem_yCoords_iff]
  rcases hy with rfl | rfl | rfl | rfl
  · exact ⟨vSeg (indX0 φ.clauses.length 0) 0 3,
      mem_indSubdivision_of_var h0 (by simp [indVarSegs]), Or.inl rfl⟩
  · exact ⟨hSeg (indX0 φ.clauses.length 0 + 1) (indXR φ.clauses.length 0) 1,
      mem_indSubdivision_of_var h0 (by simp [indVarSegs]), Or.inl rfl⟩
  · exact ⟨hSeg (indX0 φ.clauses.length 0 + 1) (indXR φ.clauses.length 0) 2,
      mem_indSubdivision_of_var h0 (by simp [indVarSegs]), Or.inl rfl⟩
  · exact ⟨vSeg (indX0 φ.clauses.length 0) 0 3,
      mem_indSubdivision_of_var h0 (by simp [indVarSegs]), Or.inr rfl⟩

end Papers.arxiv_1809_07214
