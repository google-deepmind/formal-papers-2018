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
# Geometry of the `Stabbing-Subdivision` Reduction (Section 2.1)

Defines `stabSubdivision`, `stabTarget`, `stabReduction`, and proves validity together with the
explicit membership of all variable and clause rectangles in `boundedOpenFaces` and `rectFaces`.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Integer-Coordinate Construction for `Stabbing-Subdivision` -/

/-- Horizontal stride allocated to each variable gadget in `stabSubdivision`. -/
@[expose] def stabStride (m : ℕ) : ℤ := 4 * (m : ℤ) + 10

/-- Leftmost `x`-coordinate of variable gadget `i`. -/
@[expose] def stabX0 (m i : ℕ) : ℤ := (i : ℤ) * stabStride m

/-- Polarity of variable `v` inside clause `c` (when `clauseTouches c v = true`). -/
@[expose] def clausePol (c : RP3SATClause) (v : ℕ) : Bool :=
  if v == c.v1 then c.p1 else if v == c.v2 then c.p2 else c.p3

/-- Whether clause `c` extends top rectangle `j` (`0 ≤ j ≤ 4m`) of variable gadget `i`. -/
@[expose] def stabTopMatch (φ : RP3SATInstance) (i j : ℕ) (c : RP3SATClause) : Bool :=
  c.side && clauseTouches c i &&
    (let p := portRank φ i c
     if clausePol c i then decide (j = 4 * p + 1) || decide (j = 4 * p + 2)
     else decide (j = 4 * p + 2) || decide (j = 4 * p + 3))

/-- Whether clause `c` extends bottom rectangle `j` (`0 ≤ j ≤ 4m`) of variable gadget `i`. -/
@[expose] def stabBotMatch (φ : RP3SATInstance) (i j : ℕ) (c : RP3SATClause) : Bool :=
  !c.side && clauseTouches c i &&
    (let p := portRank φ i c
     if clausePol c i then decide (j = 4 * p + 2) || decide (j = 4 * p + 3)
     else decide (j = 4 * p + 1) || decide (j = 4 * p + 2))

/-- Top `y`-coordinate of top rectangle `j` (`0 ≤ j ≤ 4m`) in variable gadget `i`. -/
@[expose] def stabTopHeight (φ : RP3SATInstance) (i j : ℕ) : ℤ :=
  let cs := φ.clauses.filter (stabTopMatch φ i j)
  if cs.isEmpty then 3 else 3 + 2 * ((cs.getD 0 default).height : ℤ)

/-- Bottom `y`-coordinate of bottom rectangle `j` (`0 ≤ j ≤ 4m`) in variable gadget `i`. -/
@[expose] def stabBotDepth (φ : RP3SATInstance) (i j : ℕ) : ℤ :=
  let cs := φ.clauses.filter (stabBotMatch φ i j)
  if cs.isEmpty then 0 else -2 * ((cs.getD 0 default).height : ℤ)

/-- Left `x`-coordinate of the two extended rectangles connecting variable `v` to clause `c`. -/
@[expose] def stabLegLeft (φ : RP3SATInstance) (c : RP3SATClause) (v : ℕ) (pol : Bool) : ℤ :=
  stabX0 φ.clauses.length v + 4 * (portRank φ v c : ℤ) + if c.side == pol then 2 else 3

/-- Right `x`-coordinate of the two extended rectangles connecting variable `v` to clause `c`. -/
@[expose] def stabLegRight (φ : RP3SATInstance) (c : RP3SATClause) (v : ℕ) (pol : Bool) : ℤ :=
  stabLegLeft φ c v pol + 2

/-- Left `x`-coordinate of clause rectangle `r_c`. -/
@[expose] def stabClauseXL (φ : RP3SATInstance) (c : RP3SATClause) : ℤ :=
  stabLegLeft φ c c.v1 c.p1

/-- Right `x`-coordinate of clause rectangle `r_c`. -/
@[expose] def stabClauseXR (φ : RP3SATInstance) (c : RP3SATClause) : ℤ :=
  stabLegRight φ c c.v3 c.p3

/-- Axis-parallel segments for variable gadget `i` (including its extended top/bottom tubes). -/
@[expose] def stabVarSegs (φ : RP3SATInstance) (i : ℕ) : List SegmentInput :=
  let m := φ.clauses.length
  let x0 := stabX0 m i
  let mz : ℤ := (m : ℤ)
  [vSeg x0 0 3, vSeg (x0 + 1) 0 3, vSeg (x0 + 4 * mz + 2) 0 3, vSeg (x0 + 4 * mz + 3) 0 3,
   hSeg (x0 + 1) (x0 + 4 * mz + 2) 2, hSeg (x0 + 1) (x0 + 4 * mz + 2) 1,
   hSeg x0 (x0 + 1) 3, hSeg (x0 + 4 * mz + 2) (x0 + 4 * mz + 3) 3,
   hSeg x0 (x0 + 1) 0, hSeg (x0 + 4 * mz + 2) (x0 + 4 * mz + 3) 0] ++
  ((List.range (4 * m + 1)).flatMap fun j : ℕ =>
    [hSeg (x0 + 1 + (j : ℤ)) (x0 + 2 + (j : ℤ)) (stabTopHeight φ i j),
     hSeg (x0 + 1 + (j : ℤ)) (x0 + 2 + (j : ℤ)) (stabBotDepth φ i j)]) ++
  ((List.range (4 * m)).flatMap fun t : ℕ =>
    [vSeg (x0 + 2 + (t : ℤ)) 2 (max (stabTopHeight φ i t) (stabTopHeight φ i (t + 1))),
     vSeg (x0 + 2 + (t : ℤ)) (min (stabBotDepth φ i t) (stabBotDepth φ i (t + 1))) 1])

/-- Four segments forming clause rectangle `r_c`. -/
@[expose] def stabClauseSegs (φ : RP3SATInstance) (c : RP3SATClause) : List SegmentInput :=
  let xL := stabClauseXL φ c
  let xR := stabClauseXR φ c
  let hz : ℤ := (c.height : ℤ)
  if c.side then rectSegs xL xR (3 + 2 * hz) (4 + 2 * hz)
  else rectSegs xL xR (-2 * hz - 1) (-2 * hz)

/-- Complete rectilinear subdivision constructed from an `RP3SAT` instance `φ`. -/
@[expose] def stabSubdivision (φ : RP3SATInstance) : SubdivisionInput :=
  ((List.range φ.numVars).flatMap (stabVarSegs φ)) ++ (φ.clauses.flatMap (stabClauseSegs φ))

/-- Target stabbing budget `n(4m + 2)` from Lemma 1. -/
@[expose] def stabTarget (φ : RP3SATInstance) : ℕ :=
  φ.numVars * (4 * φ.clauses.length + 2)

/-- Full polynomial-time reduction `RP3SAT → StabbingSubdivisionRect / StabbingSubdivision`. -/
@[expose] def stabReduction (φ : RP3SATInstance) : SubdivisionTargetInstance :=
  if isValidRP3SATBool φ then ⟨stabSubdivision φ, stabTarget φ⟩ else ⟨unitSquareSegs, 0⟩

lemma stabStride_eq (m : ℕ) : stabStride m = 4 * (m : ℤ) + 10 := rfl
lemma stabX0_eq (m i : ℕ) : stabX0 m i = (i : ℤ) * stabStride m := rfl
lemma clausePol_eq (c : RP3SATClause) (v : ℕ) :
    clausePol c v = (if v == c.v1 then c.p1 else if v == c.v2 then c.p2 else c.p3) := rfl
lemma stabTopMatch_eq (φ : RP3SATInstance) (i j : ℕ) (c : RP3SATClause) :
    stabTopMatch φ i j c = (c.side && clauseTouches c i &&
      (let p := portRank φ i c
       if clausePol c i then decide (j = 4 * p + 1) || decide (j = 4 * p + 2)
       else decide (j = 4 * p + 2) || decide (j = 4 * p + 3))) := rfl
lemma stabBotMatch_eq (φ : RP3SATInstance) (i j : ℕ) (c : RP3SATClause) :
    stabBotMatch φ i j c = (!c.side && clauseTouches c i &&
      (let p := portRank φ i c
       if clausePol c i then decide (j = 4 * p + 2) || decide (j = 4 * p + 3)
       else decide (j = 4 * p + 1) || decide (j = 4 * p + 2))) := rfl
lemma stabTopHeight_eq (φ : RP3SATInstance) (i j : ℕ) :
    stabTopHeight φ i j =
      (let cs := φ.clauses.filter (stabTopMatch φ i j)
       if cs.isEmpty then 3 else 3 + 2 * ((cs.getD 0 default).height : ℤ)) := rfl
lemma stabBotDepth_eq (φ : RP3SATInstance) (i j : ℕ) :
    stabBotDepth φ i j =
      (let cs := φ.clauses.filter (stabBotMatch φ i j)
       if cs.isEmpty then 0 else -2 * ((cs.getD 0 default).height : ℤ)) := rfl
lemma stabLegLeft_eq (φ : RP3SATInstance) (c : RP3SATClause) (v : ℕ) (pol : Bool) :
    stabLegLeft φ c v pol =
      stabX0 φ.clauses.length v + 4 * (portRank φ v c : ℤ) + if c.side == pol then 2 else 3 := rfl
lemma stabLegRight_eq (φ : RP3SATInstance) (c : RP3SATClause) (v : ℕ) (pol : Bool) :
    stabLegRight φ c v pol = stabLegLeft φ c v pol + 2 := rfl
lemma stabClauseXL_eq (φ : RP3SATInstance) (c : RP3SATClause) :
    stabClauseXL φ c = stabLegLeft φ c c.v1 c.p1 := rfl
lemma stabClauseXR_eq (φ : RP3SATInstance) (c : RP3SATClause) :
    stabClauseXR φ c = stabLegRight φ c c.v3 c.p3 := rfl
lemma stabVarSegs_eq (φ : RP3SATInstance) (i : ℕ) :
    stabVarSegs φ i =
      let m := φ.clauses.length
      let x0 := stabX0 m i
      let mz : ℤ := (m : ℤ)
      [vSeg x0 0 3, vSeg (x0 + 1) 0 3, vSeg (x0 + 4 * mz + 2) 0 3, vSeg (x0 + 4 * mz + 3) 0 3,
       hSeg (x0 + 1) (x0 + 4 * mz + 2) 2, hSeg (x0 + 1) (x0 + 4 * mz + 2) 1,
       hSeg x0 (x0 + 1) 3, hSeg (x0 + 4 * mz + 2) (x0 + 4 * mz + 3) 3,
       hSeg x0 (x0 + 1) 0, hSeg (x0 + 4 * mz + 2) (x0 + 4 * mz + 3) 0] ++
      ((List.range (4 * m + 1)).flatMap fun j : ℕ =>
        [hSeg (x0 + 1 + (j : ℤ)) (x0 + 2 + (j : ℤ)) (stabTopHeight φ i j),
         hSeg (x0 + 1 + (j : ℤ)) (x0 + 2 + (j : ℤ)) (stabBotDepth φ i j)]) ++
      ((List.range (4 * m)).flatMap fun t : ℕ =>
        [vSeg (x0 + 2 + (t : ℤ)) 2 (max (stabTopHeight φ i t) (stabTopHeight φ i (t + 1))),
         vSeg (x0 + 2 + (t : ℤ)) (min (stabBotDepth φ i t) (stabBotDepth φ i (t + 1))) 1]) := rfl
lemma stabClauseSegs_eq (φ : RP3SATInstance) (c : RP3SATClause) :
    stabClauseSegs φ c =
      let xL := stabClauseXL φ c
      let xR := stabClauseXR φ c
      let hz : ℤ := (c.height : ℤ)
      if c.side then rectSegs xL xR (3 + 2 * hz) (4 + 2 * hz)
      else rectSegs xL xR (-2 * hz - 1) (-2 * hz) := rfl
lemma stabSubdivision_eq (φ : RP3SATInstance) :
    stabSubdivision φ =
      ((List.range φ.numVars).flatMap (stabVarSegs φ)) ++
      (φ.clauses.flatMap (stabClauseSegs φ)) := rfl
lemma stabTarget_eq (φ : RP3SATInstance) :
    stabTarget φ = φ.numVars * (4 * φ.clauses.length + 2) := rfl
lemma stabReduction_eq (φ : RP3SATInstance) :
    stabReduction φ =
      if isValidRP3SATBool φ then ⟨stabSubdivision φ, stabTarget φ⟩ else ⟨unitSquareSegs, 0⟩ := rfl
lemma stabReduction_of_valid {φ : RP3SATInstance} (h : isValidRP3SATBool φ = true) :
    stabReduction φ = ⟨stabSubdivision φ, stabTarget φ⟩ := by
  simp [stabReduction, h]
lemma stabReduction_of_not_valid {φ : RP3SATInstance} (h : isValidRP3SATBool φ = false) :
    stabReduction φ = ⟨unitSquareSegs, 0⟩ := by
  simp [stabReduction, h]

/-! ### 2. Structural Properties of `stabTopHeight`, `stabBotDepth`, and Non-Crossing Legs -/

lemma clausePol_v1 {c : RP3SATClause} : clausePol c c.v1 = c.p1 := by
  simp [clausePol]

lemma clausePol_v2 {c : RP3SATClause} (h : c.v1 < c.v2) : clausePol c c.v2 = c.p2 := by
  simp [clausePol, show c.v2 ≠ c.v1 by omega]

lemma clausePol_v3 {c : RP3SATClause} (h1 : c.v1 < c.v2) (h2 : c.v2 < c.v3) :
    clausePol c c.v3 = c.p3 := by
  simp [clausePol, show c.v3 ≠ c.v1 by omega, show c.v3 ≠ c.v2 by omega]

lemma stabTopMatch_port_eq {φ : RP3SATInstance} {i j : ℕ} {c : RP3SATClause}
    (hm : stabTopMatch φ i j c = true) :
    c.side = true ∧ clauseTouches c i = true ∧
    (j = 4 * portRank φ i c + 1 ∨ j = 4 * portRank φ i c + 2 ∨ j = 4 * portRank φ i c + 3) ∧
    (clausePol c i = true → j = 4 * portRank φ i c + 1 ∨ j = 4 * portRank φ i c + 2) ∧
    (clausePol c i = false → j = 4 * portRank φ i c + 2 ∨ j = 4 * portRank φ i c + 3) := by
  unfold stabTopMatch at hm
  simp only [Bool.and_eq_true] at hm
  rcases hm with ⟨⟨hs, ht⟩, hj⟩
  cases hp : clausePol c i
  · rw [hp] at hj; simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
      decide_eq_true_eq] at hj
    exact ⟨hs, ht, by omega, fun h => by simp at h, fun _ => hj⟩
  · rw [hp] at hj; simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hj
    exact ⟨hs, ht, by omega, fun _ => hj, fun h => by simp at h⟩

lemma stabBotMatch_port_eq {φ : RP3SATInstance} {i j : ℕ} {c : RP3SATClause}
    (hm : stabBotMatch φ i j c = true) :
    c.side = false ∧ clauseTouches c i = true ∧
    (j = 4 * portRank φ i c + 1 ∨ j = 4 * portRank φ i c + 2 ∨ j = 4 * portRank φ i c + 3) ∧
    (clausePol c i = true → j = 4 * portRank φ i c + 2 ∨ j = 4 * portRank φ i c + 3) ∧
    (clausePol c i = false → j = 4 * portRank φ i c + 1 ∨ j = 4 * portRank φ i c + 2) := by
  unfold stabBotMatch at hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
  rcases hm with ⟨⟨hs, ht⟩, hj⟩
  cases hp : clausePol c i
  · rw [hp] at hj; simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
      decide_eq_true_eq] at hj
    exact ⟨hs, ht, by omega, fun h => by simp at h, fun _ => hj⟩
  · rw [hp] at hj; simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hj
    exact ⟨hs, ht, by omega, fun _ => hj, fun h => by simp at h⟩

lemma stabTopMatch_unique {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i j : ℕ}
    {c₁ c₂ : RP3SATClause} (hc₁ : c₁ ∈ φ.clauses) (hc₂ : c₂ ∈ φ.clauses)
    (hm₁ : stabTopMatch φ i j c₁ = true) (hm₂ : stabTopMatch φ i j c₂ = true) : c₁ = c₂ := by
  by_contra hne
  obtain ⟨hs₁, ht₁, hj₁, _, _⟩ := stabTopMatch_port_eq hm₁
  obtain ⟨hs₂, ht₂, hj₂, _, _⟩ := stabTopMatch_port_eq hm₂
  have hpr := portRank_ne_of_ne hval hc₁ hc₂ hne (hs₁.trans hs₂.symm) ht₁ ht₂
  omega

lemma stabBotMatch_unique {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i j : ℕ}
    {c₁ c₂ : RP3SATClause} (hc₁ : c₁ ∈ φ.clauses) (hc₂ : c₂ ∈ φ.clauses)
    (hm₁ : stabBotMatch φ i j c₁ = true) (hm₂ : stabBotMatch φ i j c₂ = true) : c₁ = c₂ := by
  by_contra hne
  obtain ⟨hs₁, ht₁, hj₁, _, _⟩ := stabBotMatch_port_eq hm₁
  obtain ⟨hs₂, ht₂, hj₂, _, _⟩ := stabBotMatch_port_eq hm₂
  have hpr := portRank_ne_of_ne hval hc₁ hc₂ hne (hs₁.trans hs₂.symm) ht₁ ht₂
  omega

lemma stabTopHeight_eq_of_match {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i j : ℕ}
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (hm : stabTopMatch φ i j c = true) :
    stabTopHeight φ i j = 3 + 2 * (c.height : ℤ) := by
  unfold stabTopHeight
  set cs := φ.clauses.filter (stabTopMatch φ i j)
  have hmem : c ∈ cs := List.mem_filter.mpr ⟨hc, hm⟩
  have hne : cs ≠ [] := List.ne_nil_of_mem hmem
  have hemp : cs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  have h0_mem : cs.getD 0 default ∈ cs := by
    cases hcs : cs with
    | nil => exact (hne hcs).elim
    | cons a as => simp
  obtain ⟨h0c, h0m⟩ := List.mem_filter.mp h0_mem
  have heq := stabTopMatch_unique hval h0c hc h0m hm
  rw [heq]

lemma stabBotDepth_eq_of_match {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i j : ℕ}
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (hm : stabBotMatch φ i j c = true) :
    stabBotDepth φ i j = -2 * (c.height : ℤ) := by
  unfold stabBotDepth
  set cs := φ.clauses.filter (stabBotMatch φ i j)
  have hmem : c ∈ cs := List.mem_filter.mpr ⟨hc, hm⟩
  have hne : cs ≠ [] := List.ne_nil_of_mem hmem
  have hemp : cs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  have h0_mem : cs.getD 0 default ∈ cs := by
    cases hcs : cs with
    | nil => exact (hne hcs).elim
    | cons a as => simp
  obtain ⟨h0c, h0m⟩ := List.mem_filter.mp h0_mem
  have heq := stabBotMatch_unique hval h0c hc h0m hm
  rw [heq]

lemma stabTopHeight_cases {φ : RP3SATInstance} (_hval : IsValidRP3SAT φ) (i j : ℕ) :
    stabTopHeight φ i j = 3 ∨
    ∃ c ∈ φ.clauses, stabTopMatch φ i j c = true ∧
      stabTopHeight φ i j = 3 + 2 * (c.height : ℤ) := by
  unfold stabTopHeight
  set cs := φ.clauses.filter (stabTopMatch φ i j)
  cases hcs : cs with
  | nil => left; simp
  | cons a as =>
    right
    have ha : a ∈ φ.clauses.filter (stabTopMatch φ i j) := by
      change a ∈ cs; rw [hcs]; exact List.mem_cons_self
    obtain ⟨hac, ham⟩ := List.mem_filter.mp ha
    exact ⟨a, hac, ham, by simp⟩

lemma stabBotDepth_cases {φ : RP3SATInstance} (_hval : IsValidRP3SAT φ) (i j : ℕ) :
    stabBotDepth φ i j = 0 ∨
    ∃ c ∈ φ.clauses, stabBotMatch φ i j c = true ∧
      stabBotDepth φ i j = -2 * (c.height : ℤ) := by
  unfold stabBotDepth
  set cs := φ.clauses.filter (stabBotMatch φ i j)
  cases hcs : cs with
  | nil => left; simp
  | cons a as =>
    right
    have ha : a ∈ φ.clauses.filter (stabBotMatch φ i j) := by
      change a ∈ cs; rw [hcs]; exact List.mem_cons_self
    obtain ⟨hac, ham⟩ := List.mem_filter.mp ha
    exact ⟨a, hac, ham, by simp⟩

lemma stabTopHeight_ge_three {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) (i j : ℕ) :
    3 ≤ stabTopHeight φ i j := by
  rcases stabTopHeight_cases hval i j with h | ⟨c, hc, _, h⟩
  · omega
  · have := (hval.2.2.2.1 c hc).2.2.2; omega

lemma stabBotDepth_le_zero {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) (i j : ℕ) :
    stabBotDepth φ i j ≤ 0 := by
  rcases stabBotDepth_cases hval i j with h | ⟨c, hc, _, h⟩
  · omega
  · have := (hval.2.2.2.1 c hc).2.2.2; omega

lemma stabTopHeight_eq_three_of_mod4 {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    (i j : ℕ) (hmod : j % 4 = 0) : stabTopHeight φ i j = 3 := by
  rcases stabTopHeight_cases hval i j with h | ⟨c, _, hm, _⟩
  · exact h
  · obtain ⟨_, _, hj, _, _⟩ := stabTopMatch_port_eq hm; omega

lemma stabBotDepth_eq_zero_of_mod4 {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    (i j : ℕ) (hmod : j % 4 = 0) : stabBotDepth φ i j = 0 := by
  rcases stabBotDepth_cases hval i j with h | ⟨c, _, hm, _⟩
  · exact h
  · obtain ⟨_, _, hj, _, _⟩ := stabBotMatch_port_eq hm; omega

lemma stabX0_lt_of_lt {m i₁ i₂ : ℕ} (h : i₁ < i₂) :
    stabX0 m i₁ + 4 * (m : ℤ) + 3 < stabX0 m i₂ := by
  have hle : (i₁ : ℤ) + 1 ≤ (i₂ : ℤ) := by omega
  have hstr : 0 ≤ stabStride m := by unfold stabStride; omega
  have hmul : ((i₁ : ℤ) + 1) * stabStride m ≤ (i₂ : ℤ) * stabStride m :=
    mul_le_mul_of_nonneg_right hle hstr
  unfold stabX0 stabStride at hmul ⊢
  linarith

lemma stabClauseXL_lt_XR {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) :
    stabClauseXL φ c < stabClauseXR φ c := by
  have hv := hval.2.2.2.1 c hc
  have hpr1 := portRank_lt_length hval hc c.v1
  have hlt := stabX0_lt_of_lt (m := φ.clauses.length) (lt_trans hv.1 hv.2.1)
  unfold stabClauseXL stabClauseXR stabLegRight stabLegLeft
  split_ifs <;> omega

lemma stabLeg_outside_lower_clause {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c₁ c₂ : RP3SATClause} (hc₁ : c₁ ∈ φ.clauses) (hc₂ : c₂ ∈ φ.clauses)
    (hside : c₁.side = c₂.side) (hh : c₁.height < c₂.height)
    {v j : ℕ} (hv : clauseTouches c₂ v = true)
    (hj : j = 4 * portRank φ v c₂ + 1 ∨ j = 4 * portRank φ v c₂ + 2 ∨ j = 4 * portRank φ v c₂ + 3) :
    stabX0 φ.clauses.length v + 2 + (j : ℤ) ≤ stabClauseXL φ c₁ ∨
    stabClauseXR φ c₁ ≤ stabX0 φ.clauses.length v + 1 + (j : ℤ) := by
  have hpr1 := portRank_lt_length hval hc₁ c₁.v1
  have hpr3 := portRank_lt_length hval hc₁ c₁.v3
  have hpr2 := portRank_lt_length hval hc₂ v
  rcases rp3_clause_nonCrossing_port hval hc₁ hc₂ hside hh hv with
    h | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ | h
  · left
    have := stabX0_lt_of_lt (m := φ.clauses.length) h
    unfold stabClauseXL stabLegLeft; split_ifs <;> omega
  · left
    unfold stabClauseXL stabLegLeft; split_ifs <;> omega
  · right
    unfold stabClauseXR stabLegRight stabLegLeft; split_ifs <;> omega
  · right
    have := stabX0_lt_of_lt (m := φ.clauses.length) h
    unfold stabClauseXR stabLegRight stabLegLeft; split_ifs <;> omega

/-- Every valid `RP3SAT` instance maps to a valid rectilinear subdivision. -/
theorem stabSubdivision_valid {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) :
    IsValidSubdivision (stabSubdivision φ) := by
  intro s hs
  unfold stabSubdivision at hs
  rcases List.mem_append.mp hs with hvar | hcls
  · obtain ⟨i, hi, hs_i⟩ := List.mem_flatMap.mp hvar
    unfold stabVarSegs at hs_i
    rcases List.mem_append.mp hs_i with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        have hm := hval.2.1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact axisAligned_vSeg (by omega)
        · exact axisAligned_vSeg (by omega)
        · exact axisAligned_vSeg (by omega)
        · exact axisAligned_vSeg (by omega)
        · exact axisAligned_hSeg (by omega)
        · exact axisAligned_hSeg (by omega)
        · exact axisAligned_hSeg (by omega)
        · exact axisAligned_hSeg (by omega)
        · exact axisAligned_hSeg (by omega)
        · exact axisAligned_hSeg (by omega)
      · obtain ⟨j, _, hs_j⟩ := List.mem_flatMap.mp h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_j
        rcases hs_j with rfl | rfl <;> exact axisAligned_hSeg (by omega)
    · obtain ⟨t, _, hs_t⟩ := List.mem_flatMap.mp h3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
      rcases hs_t with rfl | rfl
      · have h1 := stabTopHeight_ge_three hval i t
        exact axisAligned_vSeg (by omega)
      · have h1 := stabBotDepth_le_zero hval i t
        exact axisAligned_vSeg (by omega)
  · obtain ⟨c, hc, hs_c⟩ := List.mem_flatMap.mp hcls
    have hxlt := stabClauseXL_lt_XR hval hc
    unfold stabClauseSegs at hs_c
    split_ifs at hs_c
    · exact isValidSubdivision_rectSegs hxlt.ne (by omega) s hs_c
    · exact isValidSubdivision_rectSegs hxlt.ne (by omega) s hs_c

/-! ### 3. Explicit Variable and Clause Rectangles in `rectFaces (stabSubdivision φ)` -/

private lemma forall_mem_stabSubdivision_wrt_var {φ : RP3SATInstance} (i : ℕ)
    {P : SegmentInput → Prop}
    (hsame : ∀ s ∈ stabVarSegs φ i, P s)
    (hother : ∀ i' : ℕ, i' ≠ i → ∀ s ∈ stabVarSegs φ i', P s)
    (hcls : ∀ c ∈ φ.clauses, ∀ s ∈ stabClauseSegs φ c, P s) :
    ∀ s ∈ stabSubdivision φ, P s := by
  intro s hs
  unfold stabSubdivision at hs
  rcases List.mem_append.mp hs with hvar | hcl
  · obtain ⟨i', _, hs_i⟩ := List.mem_flatMap.mp hvar
    by_cases hii : i' = i
    · exact hsame s (hii ▸ hs_i)
    · exact hother i' hii s hs_i
  · obtain ⟨c, hc, hs_c⟩ := List.mem_flatMap.mp hcl
    exact hcls c hc s hs_c

private lemma disjoint_intOpenRect_stabVarSegs_of_ne {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {i i' : ℕ} (hii : i' ≠ i) {x₁ x₂ y₁ y₂ : ℤ}
    (hx_range : stabX0 φ.clauses.length i ≤ x₁ ∧
      x₂ ≤ stabX0 φ.clauses.length i + 4 * φ.clauses.length + 3) :
    ∀ s ∈ stabVarSegs φ i',
      Disjoint (intOpenRect x₁ x₂ y₁ y₂) (Cslib.Orthogonal.segment s.1 s.2) := by
  have hsep : stabX0 φ.clauses.length i' + 4 * φ.clauses.length + 3 < x₁ ∨
      x₂ < stabX0 φ.clauses.length i' := by
    rcases lt_or_gt_of_ne hii with hlt | hgt
    · left; have := stabX0_lt_of_lt (m := φ.clauses.length) hlt; omega
    · right; have := stabX0_lt_of_lt (m := φ.clauses.length) hgt; omega
  intro s hs_i
  unfold stabVarSegs at hs_i
  rcases List.mem_append.mp hs_i with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
    · obtain ⟨j, hj, hs_j⟩ := List.mem_flatMap.mp h2
      rw [List.mem_range] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_j
      rcases hs_j with rfl | rfl <;> exact disjoint_intOpenRect_hSeg (by omega) (by omega)
  · obtain ⟨t, ht, hs_t⟩ := List.mem_flatMap.mp h3
    rw [List.mem_range] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
    rcases hs_t with rfl | rfl
    · have := stabTopHeight_ge_three hval i' t
      exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · have := stabBotDepth_le_zero hval i' t
      exact disjoint_intOpenRect_vSeg (by omega) (by omega)

private lemma disjoint_intOpenRect_stabVarSegs_strip {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {i j : ℕ} (hj : j < 4 * φ.clauses.length + 1) {y₁ y₂ : ℤ}
    (hy : (2 ≤ y₁ ∧ y₂ ≤ stabTopHeight φ i j) ∨ (stabBotDepth φ i j ≤ y₁ ∧ y₂ ≤ 1)) :
    ∀ s ∈ stabVarSegs φ i,
      Disjoint (intOpenRect (stabX0 φ.clauses.length i + 1 + (j : ℤ))
        (stabX0 φ.clauses.length i + 2 + (j : ℤ)) y₁ y₂)
        (Cslib.Orthogonal.segment s.1 s.2) := by
  have hm := hval.2.1
  intro s hs_i
  unfold stabVarSegs at hs_i
  rcases List.mem_append.mp hs_i with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
    · obtain ⟨j', _, hs_j⟩ := List.mem_flatMap.mp h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_j
      rcases hs_j with rfl | rfl
      · by_cases hjj : j' = j
        · subst hjj
          have := stabTopHeight_ge_three hval i j'
          exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · by_cases hjj : j' = j
        · subst hjj
          have := stabBotDepth_le_zero hval i j'
          exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
  · obtain ⟨t, _, hs_t⟩ := List.mem_flatMap.mp h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
    rcases hs_t with rfl | rfl
    · have := stabTopHeight_ge_three hval i t
      exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · have := stabBotDepth_le_zero hval i t
      exact disjoint_intOpenRect_vSeg (by omega) (by omega)

/-- Disjointness of every segment in `stabSubdivision φ` from a box inside `[0, 3]` on variable `i`
that has no interior vertical or horizontal dividers. -/
lemma stab_seg_disjoint_varBox {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {i : ℕ} (_hi : i < φ.numVars) {x₁ x₂ y₁ y₂ : ℤ}
    (hx_range : stabX0 φ.clauses.length i ≤ x₁ ∧
      x₂ ≤ stabX0 φ.clauses.length i + 4 * φ.clauses.length + 3)
    (hy_range : 0 ≤ y₁ ∧ y₂ ≤ 3)
    (hno_v : ∀ x : ℤ, x = stabX0 φ.clauses.length i ∨ x = stabX0 φ.clauses.length i + 1 ∨
      x = stabX0 φ.clauses.length i + 4 * φ.clauses.length + 2 ∨
      x = stabX0 φ.clauses.length i + 4 * φ.clauses.length + 3 → x ≤ x₁ ∨ x₂ ≤ x)
    (hno_div : ∀ t : ℕ, t < 4 * φ.clauses.length →
      (stabX0 φ.clauses.length i + 2 + (t : ℤ) ≤ x₁ ∨
        x₂ ≤ stabX0 φ.clauses.length i + 2 + (t : ℤ) ∨ (y₂ ≤ 2 ∧ 1 ≤ y₁)))
    (hno_h12 : x₂ ≤ stabX0 φ.clauses.length i + 1 ∨
      stabX0 φ.clauses.length i + 4 * φ.clauses.length + 2 ≤ x₁ ∨
      ((1 ≤ y₁ ∨ y₂ ≤ 1) ∧ (2 ≤ y₁ ∨ y₂ ≤ 2))) :
    ∀ s ∈ stabSubdivision φ,
      Disjoint (intOpenRect x₁ x₂ y₁ y₂) (Cslib.Orthogonal.segment s.1 s.2) := by
  refine forall_mem_stabSubdivision_wrt_var i ?_
    (fun i' hii => disjoint_intOpenRect_stabVarSegs_of_ne hval hii hx_range) ?_
  · intro s hs_i
    unfold stabVarSegs at hs_i
    rcases List.mem_append.mp hs_i with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
      · obtain ⟨j, _, hs_j⟩ := List.mem_flatMap.mp h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_j
        rcases hs_j with rfl | rfl
        · have := stabTopHeight_ge_three hval i j
          exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · have := stabBotDepth_le_zero hval i j
          exact disjoint_intOpenRect_hSeg (by omega) (by omega)
    · obtain ⟨t, ht, hs_t⟩ := List.mem_flatMap.mp h3
      rw [List.mem_range] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
      have hdiv := hno_div t ht
      rcases hs_t with rfl | rfl
      · have := stabTopHeight_ge_three hval i t
        exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · have := stabBotDepth_le_zero hval i t
        exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  · intro c hc s hs_c
    have hh := (hval.2.2.2.1 c hc).2.2.2
    have hxlt := stabClauseXL_lt_XR hval hc
    unfold stabClauseSegs at hs_c
    split_ifs at hs_c
    · rw [mem_rectSegs_iff] at hs_c
      rcases hs_c with rfl | rfl | rfl | rfl
      · exact disjoint_intOpenRect_hSeg hxlt.le (by omega)
      · exact disjoint_intOpenRect_hSeg hxlt.le (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · rw [mem_rectSegs_iff] at hs_c
      rcases hs_c with rfl | rfl | rfl | rfl
      · exact disjoint_intOpenRect_hSeg hxlt.le (by omega)
      · exact disjoint_intOpenRect_hSeg hxlt.le (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · exact disjoint_intOpenRect_vSeg (by omega) (by omega)

lemma mem_stabSubdivision_of_var {φ : RP3SATInstance} {i : ℕ} (hi : i < φ.numVars)
    {s : SegmentInput} (hs : s ∈ stabVarSegs φ i) : s ∈ stabSubdivision φ :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hs⟩)

lemma mem_stabSubdivision_of_clause {φ : RP3SATInstance} {c : RP3SATClause}
    (hc : c ∈ φ.clauses) {s : SegmentInput} (hs : s ∈ stabClauseSegs φ c) :
    s ∈ stabSubdivision φ :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, hs⟩)

lemma stabR1_open_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i : ℕ}
    (hi : i < φ.numVars) :
    intOpenRect (stabX0 φ.clauses.length i) (stabX0 φ.clauses.length i + 1) 0 3 ∈
      boundedOpenFaces (stabSubdivision φ) := by
  have hm := hval.2.1
  apply intOpenRect_mem_boundedOpenFaces (by omega) (by omega)
  · exact stab_seg_disjoint_varBox hval hi (by omega) (by omega)
      (fun _ hx => by rcases hx with rfl | rfl | rfl | rfl <;> omega)
      (fun _ _ => Or.inr (Or.inl (by omega))) (Or.inl (by omega))
  · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg
      (mem_stabSubdivision_of_var hi (by simp [stabVarSegs])) (by omega) hy₁ hy₂
  · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg
      (mem_stabSubdivision_of_var hi (by simp [stabVarSegs])) (by omega) hy₁ hy₂
  · intro x hx₁ hx₂; exact mem_arrangement_of_hSeg
      (mem_stabSubdivision_of_var hi (by simp [stabVarSegs])) (by omega) hx₁ hx₂
  · intro x hx₁ hx₂; exact mem_arrangement_of_hSeg
      (mem_stabSubdivision_of_var hi (by simp [stabVarSegs])) (by omega) hx₁ hx₂

lemma stabR3_open_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i : ℕ}
    (hi : i < φ.numVars) :
    intOpenRect (stabX0 φ.clauses.length i + 4 * φ.clauses.length + 2)
      (stabX0 φ.clauses.length i + 4 * φ.clauses.length + 3) 0 3 ∈
      boundedOpenFaces (stabSubdivision φ) := by
  have hm := hval.2.1
  apply intOpenRect_mem_boundedOpenFaces (by omega) (by omega)
  · exact stab_seg_disjoint_varBox hval hi (by omega) (by omega)
      (fun _ hx => by rcases hx with rfl | rfl | rfl | rfl <;> omega)
      (fun _ ht => Or.inl (by omega)) (Or.inr (Or.inl (by omega)))
  · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg
      (mem_stabSubdivision_of_var hi (by simp [stabVarSegs])) (by omega) hy₁ hy₂
  · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg
      (mem_stabSubdivision_of_var hi (by simp [stabVarSegs])) (by omega) hy₁ hy₂
  · intro x hx₁ hx₂; exact mem_arrangement_of_hSeg
      (mem_stabSubdivision_of_var hi (by simp [stabVarSegs])) (by omega) hx₁ hx₂
  · intro x hx₁ hx₂; exact mem_arrangement_of_hSeg
      (mem_stabSubdivision_of_var hi (by simp [stabVarSegs])) (by omega) hx₁ hx₂

lemma stabR5_open_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i : ℕ}
    (hi : i < φ.numVars) :
    intOpenRect (stabX0 φ.clauses.length i + 1)
      (stabX0 φ.clauses.length i + 4 * φ.clauses.length + 2) 1 2 ∈
      boundedOpenFaces (stabSubdivision φ) := by
  have hm := hval.2.1
  apply intOpenRect_mem_boundedOpenFaces (by omega) (by omega)
  · exact stab_seg_disjoint_varBox hval hi (by omega) (by omega)
      (fun _ hx => by rcases hx with rfl | rfl | rfl | rfl <;> omega)
      (fun _ _ => by omega) (Or.inr (Or.inr (by omega)))
  · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg (a := 0) (b := 3)
      (mem_stabSubdivision_of_var hi (by simp [stabVarSegs])) (by omega)
      (by norm_num at hy₁ hy₂ ⊢; linarith) (by norm_num at hy₁ hy₂ ⊢; linarith)
  · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg (a := 0) (b := 3)
      (mem_stabSubdivision_of_var hi (by simp [stabVarSegs])) (by omega)
      (by norm_num at hy₁ hy₂ ⊢; linarith) (by norm_num at hy₁ hy₂ ⊢; linarith)
  · intro x hx₁ hx₂; exact mem_arrangement_of_hSeg
      (mem_stabSubdivision_of_var hi (by simp [stabVarSegs])) (by omega) hx₁ hx₂
  · intro x hx₁ hx₂; exact mem_arrangement_of_hSeg
      (mem_stabSubdivision_of_var hi (by simp [stabVarSegs])) (by omega) hx₁ hx₂

lemma stabTopRect_open_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i j : ℕ}
    (hi : i < φ.numVars) (hj : j < 4 * φ.clauses.length + 1) :
    intOpenRect (stabX0 φ.clauses.length i + 1 + (j : ℤ))
      (stabX0 φ.clauses.length i + 2 + (j : ℤ)) 2 (stabTopHeight φ i j) ∈
      boundedOpenFaces (stabSubdivision φ) := by
  have hm := hval.2.1
  have htop_ge := stabTopHeight_ge_three hval i j
  set x0 := stabX0 φ.clauses.length i
  set H := stabTopHeight φ i j
  apply intOpenRect_mem_boundedOpenFaces (by omega) (by omega)
  · refine forall_mem_stabSubdivision_wrt_var i
      (disjoint_intOpenRect_stabVarSegs_strip hval hj (Or.inl ⟨le_rfl, le_rfl⟩))
      (fun i' hii => disjoint_intOpenRect_stabVarSegs_of_ne hval hii (by omega)) ?_
    · intro c hc s hs_c
      have hh := (hval.2.2.2.1 c hc).2.2.2
      have hxlt := stabClauseXL_lt_XR hval hc
      unfold stabClauseSegs at hs_c
      by_cases hcs : c.side = true
      · simp only [hcs, ↓reduceIte, mem_rectSegs_iff] at hs_c
        have hdisj_c : H ≤ 3 + 2 * (c.height : ℤ) ∨
            x0 + 2 + (j : ℤ) ≤ stabClauseXL φ c ∨ stabClauseXR φ c ≤ x0 + 1 + (j : ℤ) := by
          rcases stabTopHeight_cases hval i j with h3 | ⟨c₂, hc₂, hm₂, hH⟩
          · left; omega
          · obtain ⟨hs₂, ht₂, hj₂, _, _⟩ := stabTopMatch_port_eq hm₂
            by_cases hhh : c.height < c₂.height
            · right
              exact stabLeg_outside_lower_clause hval hc hc₂ (hcs.trans hs₂.symm) hhh ht₂ hj₂
            · left; omega
        rcases hs_c with rfl | rfl | rfl | rfl
        · exact disjoint_intOpenRect_hSeg hxlt.le (by omega)
        · exact disjoint_intOpenRect_hSeg hxlt.le (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs_c
        rcases hs_c with rfl | rfl | rfl | rfl
        · exact disjoint_intOpenRect_hSeg hxlt.le (by omega)
        · exact disjoint_intOpenRect_hSeg hxlt.le (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  · intro y hy₁ hy₂
    by_cases hj0 : j = 0
    · subst hj0
      have hH3 : H = 3 := stabTopHeight_eq_three_of_mod4 hval i 0 rfl
      have hseg : vSeg (x0 + 1) 0 3 ∈ stabSubdivision φ :=
        mem_stabSubdivision_of_var hi (by simp [stabVarSegs, x0])
      have hy2' : y ≤ ((3 : ℤ) : ℝ) := by rw [hH3] at hy₂; exact hy₂
      have hx_eq : ((x0 + 1 + (0 : ℕ) : ℤ) : ℝ) = ((x0 + 1 : ℤ) : ℝ) := by norm_num
      rw [hx_eq]
      exact mem_arrangement_of_vSeg hseg (by omega) (by norm_num at hy₁ ⊢; linarith) hy2'
    · have ht : j - 1 < 4 * φ.clauses.length := by omega
      have hseg : vSeg (x0 + 2 + ((j - 1 : ℕ) : ℤ)) 2
          (max (stabTopHeight φ i (j - 1)) (stabTopHeight φ i j)) ∈ stabSubdivision φ := by
        apply mem_stabSubdivision_of_var hi
        unfold stabVarSegs
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨j - 1, List.mem_range.mpr ht, ?_⟩
        simp [x0, show j - 1 + 1 = j by omega]
      have hx_eq : ((x0 + 1 + (j : ℤ) : ℤ) : ℝ) = ((x0 + 2 + ((j - 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (show x0 + 1 + (j : ℤ) = x0 + 2 + ((j - 1 : ℕ) : ℤ) by omega)
      rw [hx_eq]
      have hle_max : H ≤ max (stabTopHeight φ i (j - 1)) (stabTopHeight φ i j) := le_max_right _ _
      exact mem_arrangement_of_vSeg hseg (by omega) hy₁ (le_trans hy₂ (by exact_mod_cast hle_max))
  · intro y hy₁ hy₂
    by_cases hjlast : j = 4 * φ.clauses.length
    · subst hjlast
      have hH3 : H = 3 := stabTopHeight_eq_three_of_mod4 hval i _ (by omega)
      have hseg : vSeg (x0 + 4 * (φ.clauses.length : ℤ) + 2) 0 3 ∈ stabSubdivision φ :=
        mem_stabSubdivision_of_var hi (by simp [stabVarSegs, x0])
      have hy2' : y ≤ ((3 : ℤ) : ℝ) := by rw [hH3] at hy₂; exact hy₂
      have hx_eq : ((x0 + 2 + ((4 * φ.clauses.length : ℕ) : ℤ) : ℤ) : ℝ) =
          ((x0 + 4 * (φ.clauses.length : ℤ) + 2 : ℤ) : ℝ) := by push_cast; ring
      rw [hx_eq]
      exact mem_arrangement_of_vSeg hseg (by omega) (by norm_num at hy₁ ⊢; linarith) hy2'
    · have ht : j < 4 * φ.clauses.length := by omega
      have hseg : vSeg (x0 + 2 + (j : ℤ)) 2
          (max (stabTopHeight φ i j) (stabTopHeight φ i (j + 1))) ∈ stabSubdivision φ := by
        apply mem_stabSubdivision_of_var hi
        unfold stabVarSegs
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr ht, by simp [x0]⟩
      have hle_max : H ≤ max (stabTopHeight φ i j) (stabTopHeight φ i (j + 1)) := le_max_left _ _
      exact mem_arrangement_of_vSeg hseg (by omega) hy₁ (le_trans hy₂ (by exact_mod_cast hle_max))
  · intro x hx₁ hx₂
    have hseg : hSeg (x0 + 1) (x0 + 4 * (φ.clauses.length : ℤ) + 2) 2 ∈ stabSubdivision φ :=
      mem_stabSubdivision_of_var hi (by simp [stabVarSegs, x0])
    exact mem_arrangement_of_hSeg hseg (by omega)
      (le_trans (by exact_mod_cast (show x0 + 1 ≤ x0 + 1 + (j : ℤ) by omega)) hx₁)
      (le_trans hx₂ (by exact_mod_cast (show x0 + 2 + (j : ℤ) ≤ x0 + 4 * (φ.clauses.length : ℤ) + 2
        by omega)))
  · intro x hx₁ hx₂
    have hseg : hSeg (x0 + 1 + (j : ℤ)) (x0 + 2 + (j : ℤ)) H ∈ stabSubdivision φ := by
      apply mem_stabSubdivision_of_var hi
      unfold stabVarSegs
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp [x0, H]⟩
    exact mem_arrangement_of_hSeg hseg (by omega) hx₁ hx₂

lemma stabBotRect_open_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {i j : ℕ}
    (hi : i < φ.numVars) (hj : j < 4 * φ.clauses.length + 1) :
    intOpenRect (stabX0 φ.clauses.length i + 1 + (j : ℤ))
      (stabX0 φ.clauses.length i + 2 + (j : ℤ)) (stabBotDepth φ i j) 1 ∈
      boundedOpenFaces (stabSubdivision φ) := by
  have hm := hval.2.1
  have hbot_le := stabBotDepth_le_zero hval i j
  set x0 := stabX0 φ.clauses.length i
  set D := stabBotDepth φ i j
  apply intOpenRect_mem_boundedOpenFaces (by omega) (by omega)
  · refine forall_mem_stabSubdivision_wrt_var i
      (disjoint_intOpenRect_stabVarSegs_strip hval hj (Or.inr ⟨le_rfl, le_rfl⟩))
      (fun i' hii => disjoint_intOpenRect_stabVarSegs_of_ne hval hii (by omega)) ?_
    · intro c hc s hs_c
      have hh := (hval.2.2.2.1 c hc).2.2.2
      have hxlt := stabClauseXL_lt_XR hval hc
      unfold stabClauseSegs at hs_c
      by_cases hcs : c.side = true
      · simp only [hcs, ↓reduceIte, mem_rectSegs_iff] at hs_c
        rcases hs_c with rfl | rfl | rfl | rfl
        · exact disjoint_intOpenRect_hSeg hxlt.le (by omega)
        · exact disjoint_intOpenRect_hSeg hxlt.le (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · have hcs' : c.side = false := by cases hc_s : c.side <;> simp_all
        simp only [hcs', Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs_c
        have hdisj_c : -2 * (c.height : ℤ) ≤ D ∨
            x0 + 2 + (j : ℤ) ≤ stabClauseXL φ c ∨ stabClauseXR φ c ≤ x0 + 1 + (j : ℤ) := by
          rcases stabBotDepth_cases hval i j with h0 | ⟨c₂, hc₂, hm₂, hD⟩
          · left; omega
          · obtain ⟨hs₂, ht₂, hj₂, _, _⟩ := stabBotMatch_port_eq hm₂
            by_cases hhh : c.height < c₂.height
            · right
              exact stabLeg_outside_lower_clause hval hc hc₂ (hcs'.trans hs₂.symm) hhh ht₂ hj₂
            · left; omega
        rcases hs_c with rfl | rfl | rfl | rfl
        · exact disjoint_intOpenRect_hSeg hxlt.le (by omega)
        · exact disjoint_intOpenRect_hSeg hxlt.le (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  · intro y hy₁ hy₂
    by_cases hj0 : j = 0
    · subst hj0
      have hD0 : D = 0 := stabBotDepth_eq_zero_of_mod4 hval i 0 rfl
      have hseg : vSeg (x0 + 1) 0 3 ∈ stabSubdivision φ :=
        mem_stabSubdivision_of_var hi (by simp [stabVarSegs, x0])
      have hy1' : ((0 : ℤ) : ℝ) ≤ y := by rw [hD0] at hy₁; exact hy₁
      have hx_eq : ((x0 + 1 + (0 : ℕ) : ℤ) : ℝ) = ((x0 + 1 : ℤ) : ℝ) := by norm_num
      rw [hx_eq]
      exact mem_arrangement_of_vSeg hseg (by omega) hy1' (by norm_num at hy₂ ⊢; linarith)
    · have ht : j - 1 < 4 * φ.clauses.length := by omega
      have hseg : vSeg (x0 + 2 + ((j - 1 : ℕ) : ℤ))
          (min (stabBotDepth φ i (j - 1)) (stabBotDepth φ i j)) 1 ∈ stabSubdivision φ := by
        apply mem_stabSubdivision_of_var hi
        unfold stabVarSegs
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨j - 1, List.mem_range.mpr ht, ?_⟩
        simp [x0, show j - 1 + 1 = j by omega]
      have hx_eq : ((x0 + 1 + (j : ℤ) : ℤ) : ℝ) = ((x0 + 2 + ((j - 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (show x0 + 1 + (j : ℤ) = x0 + 2 + ((j - 1 : ℕ) : ℤ) by omega)
      rw [hx_eq]
      have hmin_le : min (stabBotDepth φ i (j - 1)) (stabBotDepth φ i j) ≤ D := min_le_right _ _
      exact mem_arrangement_of_vSeg hseg (by omega) (le_trans (by exact_mod_cast hmin_le) hy₁) hy₂
  · intro y hy₁ hy₂
    by_cases hjlast : j = 4 * φ.clauses.length
    · subst hjlast
      have hD0 : D = 0 := stabBotDepth_eq_zero_of_mod4 hval i _ (by omega)
      have hseg : vSeg (x0 + 4 * (φ.clauses.length : ℤ) + 2) 0 3 ∈ stabSubdivision φ :=
        mem_stabSubdivision_of_var hi (by simp [stabVarSegs, x0])
      have hy1' : ((0 : ℤ) : ℝ) ≤ y := by rw [hD0] at hy₁; exact hy₁
      have hx_eq : ((x0 + 2 + ((4 * φ.clauses.length : ℕ) : ℤ) : ℤ) : ℝ) =
          ((x0 + 4 * (φ.clauses.length : ℤ) + 2 : ℤ) : ℝ) := by push_cast; ring
      rw [hx_eq]
      exact mem_arrangement_of_vSeg hseg (by omega) hy1' (by norm_num at hy₂ ⊢; linarith)
    · have ht : j < 4 * φ.clauses.length := by omega
      have hseg : vSeg (x0 + 2 + (j : ℤ))
          (min (stabBotDepth φ i j) (stabBotDepth φ i (j + 1))) 1 ∈ stabSubdivision φ := by
        apply mem_stabSubdivision_of_var hi
        unfold stabVarSegs
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr ht, by simp [x0]⟩
      have hmin_le : min (stabBotDepth φ i j) (stabBotDepth φ i (j + 1)) ≤ D := min_le_left _ _
      exact mem_arrangement_of_vSeg hseg (by omega) (le_trans (by exact_mod_cast hmin_le) hy₁) hy₂
  · intro x hx₁ hx₂
    have hseg : hSeg (x0 + 1 + (j : ℤ)) (x0 + 2 + (j : ℤ)) D ∈ stabSubdivision φ := by
      apply mem_stabSubdivision_of_var hi
      unfold stabVarSegs
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by simp [x0, D]⟩
    exact mem_arrangement_of_hSeg hseg (by omega) hx₁ hx₂
  · intro x hx₁ hx₂
    have hseg : hSeg (x0 + 1) (x0 + 4 * (φ.clauses.length : ℤ) + 2) 1 ∈ stabSubdivision φ :=
      mem_stabSubdivision_of_var hi (by simp [stabVarSegs, x0])
    exact mem_arrangement_of_hSeg hseg (by omega)
      (le_trans (by exact_mod_cast (show x0 + 1 ≤ x0 + 1 + (j : ℤ) by omega)) hx₁)
      (le_trans hx₂ (by exact_mod_cast (show x0 + 2 + (j : ℤ) ≤ x0 + 4 * (φ.clauses.length : ℤ) + 2
        by omega)))

/-- Clause rectangle `r_c` of clause `c`. -/
@[expose] def stabClauseRect (φ : RP3SATInstance) (c : RP3SATClause) : Set (ℝ × ℝ) :=
  if c.side then
    intRect (stabClauseXL φ c) (stabClauseXR φ c) (3 + 2 * (c.height : ℤ)) (4 + 2 * (c.height : ℤ))
  else
    intRect (stabClauseXL φ c) (stabClauseXR φ c) (-2 * (c.height : ℤ) - 1) (-2 * (c.height : ℤ))

lemma stabClauseRect_eq (φ : RP3SATInstance) (c : RP3SATClause) :
    stabClauseRect φ c =
      if c.side then
        intRect (stabClauseXL φ c) (stabClauseXR φ c)
          (3 + 2 * (c.height : ℤ)) (4 + 2 * (c.height : ℤ))
      else
        intRect (stabClauseXL φ c) (stabClauseXR φ c)
          (-2 * (c.height : ℤ) - 1) (-2 * (c.height : ℤ)) := rfl

/-- Open interior of the clause rectangle for clause `c` in `stabSubdivision φ`. -/
@[expose] def stabClauseOpenRect (φ : RP3SATInstance) (c : RP3SATClause) : Set (ℝ × ℝ) :=
  if c.side then
    intOpenRect (stabClauseXL φ c) (stabClauseXR φ c)
      (3 + 2 * (c.height : ℤ)) (4 + 2 * (c.height : ℤ))
  else
    intOpenRect (stabClauseXL φ c) (stabClauseXR φ c)
      (-2 * (c.height : ℤ) - 1) (-2 * (c.height : ℤ))

lemma stabClauseOpenRect_eq (φ : RP3SATInstance) (c : RP3SATClause) :
    stabClauseOpenRect φ c =
      if c.side then
        intOpenRect (stabClauseXL φ c) (stabClauseXR φ c)
          (3 + 2 * (c.height : ℤ)) (4 + 2 * (c.height : ℤ))
      else
        intOpenRect (stabClauseXL φ c) (stabClauseXR φ c)
          (-2 * (c.height : ℤ) - 1) (-2 * (c.height : ℤ)) := rfl

lemma stabClauseRect_open_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) :
    stabClauseOpenRect φ c ∈ boundedOpenFaces (stabSubdivision φ) := by
  have hxlt := stabClauseXL_lt_XR hval hc
  have hh := (hval.2.2.2.1 c hc).2.2.2
  have hv := hval.2.2.2.1 c hc
  unfold stabClauseOpenRect
  cases hcs : c.side
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply intOpenRect_mem_boundedOpenFaces hxlt (by omega)
    · intro s hs
      unfold stabSubdivision at hs
      rcases List.mem_append.mp hs with hvar | hcls
      · obtain ⟨i', _, hs_i⟩ := List.mem_flatMap.mp hvar
        unfold stabVarSegs at hs_i
        rcases List.mem_append.mp hs_i with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · obtain ⟨j', _, hs_j⟩ := List.mem_flatMap.mp h2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_j
            rcases hs_j with rfl | rfl
            · have := stabTopHeight_ge_three hval i' j'
              exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · rcases stabBotDepth_cases hval i' j' with h0 | ⟨c₂, _, _, hD⟩
              · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
              · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · obtain ⟨t, _, hs_t⟩ := List.mem_flatMap.mp h3
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
          rcases hs_t with rfl | rfl
          · have := stabTopHeight_ge_three hval i' t
            exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · have hle : ∀ j', stabBotDepth φ i' j' < -2 * (c.height : ℤ) →
                (j' = t ∨ j' = t + 1) →
                stabX0 φ.clauses.length i' + 2 + (t : ℤ) ≤ stabClauseXL φ c ∨
                stabClauseXR φ c ≤ stabX0 φ.clauses.length i' + 2 + (t : ℤ) := by
              intro j' hlt hjt
              rcases stabBotDepth_cases hval i' j' with h0 | ⟨c₂, hc₂, hm₂, hD⟩
              · omega
              · obtain ⟨hs₂, ht₂, hj₂, _, _⟩ := stabBotMatch_port_eq hm₂
                have hhh : c.height < c₂.height := by omega
                have hout := stabLeg_outside_lower_clause hval hc hc₂ (hcs.trans hs₂.symm)
                  hhh ht₂ hj₂
                omega
            have hdisj_v : -2 * (c.height : ℤ) ≤
                min (stabBotDepth φ i' t) (stabBotDepth φ i' (t + 1)) ∨
                stabX0 φ.clauses.length i' + 2 + (t : ℤ) ≤ stabClauseXL φ c ∨
                stabClauseXR φ c ≤ stabX0 φ.clauses.length i' + 2 + (t : ℤ) := by
              by_cases h1 : stabBotDepth φ i' t < -2 * (c.height : ℤ)
              · exact Or.inr (hle t h1 (Or.inl rfl))
              · by_cases h2 : stabBotDepth φ i' (t + 1) < -2 * (c.height : ℤ)
                · exact Or.inr (hle (t + 1) h2 (Or.inr rfl))
                · left; exact le_min (by omega) (by omega)
            have := stabBotDepth_le_zero hval i' t
            exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · obtain ⟨c', hc', hs_c'⟩ := List.mem_flatMap.mp hcls
        have hxlt' := stabClauseXL_lt_XR hval hc'
        have hh' := (hval.2.2.2.1 c' hc').2.2.2
        unfold stabClauseSegs at hs_c'
        cases hcs' : c'.side
        · simp only [hcs', Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs_c'
          have hsep : c'.height ≠ c.height ∨ c' = c ∨
              stabClauseXR φ c' ≤ stabClauseXL φ c ∨ stabClauseXR φ c ≤ stabClauseXL φ c' := by
            by_cases hheq : c'.height = c.height
            · by_cases hceq : c' = c
              · exact Or.inr (Or.inl hceq)
              · right; right
                have hpr1 := portRank_lt_length hval hc c.v1
                have hpr3 := portRank_lt_length hval hc c.v3
                have hpr1' := portRank_lt_length hval hc' c'.v1
                have hpr3' := portRank_lt_length hval hc' c'.v3
                rcases rp3_clause_sameHeight_disjoint hval hc hc' (Ne.symm hceq)
                    (hcs.trans hcs'.symm) hheq.symm with h1 | h2
                · right; have := stabX0_lt_of_lt (m := φ.clauses.length) h1
                  unfold stabClauseXL stabClauseXR stabLegRight stabLegLeft; split_ifs <;> omega
                · left; have := stabX0_lt_of_lt (m := φ.clauses.length) h2
                  unfold stabClauseXL stabClauseXR stabLegRight stabLegLeft; split_ifs <;> omega
            · exact Or.inl hheq
          rcases hs_c' with rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_hSeg hxlt'.le (by rcases hsep with h | rfl | h | h <;> omega)
          · exact disjoint_intOpenRect_hSeg hxlt'.le (by rcases hsep with h | rfl | h | h <;> omega)
          · exact disjoint_intOpenRect_vSeg (by omega)
              (by rcases hsep with h | rfl | h | h <;> omega)
          · exact disjoint_intOpenRect_vSeg (by omega)
              (by rcases hsep with h | rfl | h | h <;> omega)
        · simp only [hcs', ↓reduceIte, mem_rectSegs_iff] at hs_c'
          rcases hs_c' with rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_hSeg hxlt'.le (by omega)
          · exact disjoint_intOpenRect_hSeg hxlt'.le (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg
        (mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs, hcs,
          mem_rectSegs_iff])) (by omega) hy₁ hy₂
    · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg
        (mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs, hcs,
          mem_rectSegs_iff])) (by omega) hy₁ hy₂
    · intro x hx₁ hx₂; exact mem_arrangement_of_hSeg
        (mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs, hcs, mem_rectSegs_iff]))
        hxlt.le hx₁ hx₂
    · intro x hx₁ hx₂; exact mem_arrangement_of_hSeg
        (mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs, hcs, mem_rectSegs_iff]))
        hxlt.le hx₁ hx₂
  · simp only [↓reduceIte]
    apply intOpenRect_mem_boundedOpenFaces hxlt (by omega)
    · intro s hs
      unfold stabSubdivision at hs
      rcases List.mem_append.mp hs with hvar | hcls
      · obtain ⟨i', _, hs_i⟩ := List.mem_flatMap.mp hvar
        unfold stabVarSegs at hs_i
        rcases List.mem_append.mp hs_i with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
          · obtain ⟨j', _, hs_j⟩ := List.mem_flatMap.mp h2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_j
            rcases hs_j with rfl | rfl
            · rcases stabTopHeight_cases hval i' j' with h3 | ⟨c₂, _, _, hH⟩
              · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
              · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
            · have := stabBotDepth_le_zero hval i' j'
              exact disjoint_intOpenRect_hSeg (by omega) (by omega)
        · obtain ⟨t, _, hs_t⟩ := List.mem_flatMap.mp h3
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_t
          rcases hs_t with rfl | rfl
          · have hge : ∀ j', 3 + 2 * (c.height : ℤ) < stabTopHeight φ i' j' →
                (j' = t ∨ j' = t + 1) →
                stabX0 φ.clauses.length i' + 2 + (t : ℤ) ≤ stabClauseXL φ c ∨
                stabClauseXR φ c ≤ stabX0 φ.clauses.length i' + 2 + (t : ℤ) := by
              intro j' hgt hjt
              rcases stabTopHeight_cases hval i' j' with h3 | ⟨c₂, hc₂, hm₂, hH⟩
              · omega
              · obtain ⟨hs₂, ht₂, hj₂, _, _⟩ := stabTopMatch_port_eq hm₂
                have hhh : c.height < c₂.height := by omega
                have hout := stabLeg_outside_lower_clause hval hc hc₂ (hcs.trans hs₂.symm)
                  hhh ht₂ hj₂
                omega
            have hdisj_v : max (stabTopHeight φ i' t) (stabTopHeight φ i' (t + 1)) ≤
                3 + 2 * (c.height : ℤ) ∨
                stabX0 φ.clauses.length i' + 2 + (t : ℤ) ≤ stabClauseXL φ c ∨
                stabClauseXR φ c ≤ stabX0 φ.clauses.length i' + 2 + (t : ℤ) := by
              by_cases h1 : 3 + 2 * (c.height : ℤ) < stabTopHeight φ i' t
              · exact Or.inr (hge t h1 (Or.inl rfl))
              · by_cases h2 : 3 + 2 * (c.height : ℤ) < stabTopHeight φ i' (t + 1)
                · exact Or.inr (hge (t + 1) h2 (Or.inr rfl))
                · left; exact max_le (by omega) (by omega)
            have := stabTopHeight_ge_three hval i' t
            exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · have := stabBotDepth_le_zero hval i' t
            exact disjoint_intOpenRect_vSeg (by omega) (by omega)
      · obtain ⟨c', hc', hs_c'⟩ := List.mem_flatMap.mp hcls
        have hxlt' := stabClauseXL_lt_XR hval hc'
        have hh' := (hval.2.2.2.1 c' hc').2.2.2
        unfold stabClauseSegs at hs_c'
        cases hcs' : c'.side
        · simp only [hcs', Bool.false_eq_true, ↓reduceIte, mem_rectSegs_iff] at hs_c'
          rcases hs_c' with rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_hSeg hxlt'.le (by omega)
          · exact disjoint_intOpenRect_hSeg hxlt'.le (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
          · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
        · simp only [hcs', ↓reduceIte, mem_rectSegs_iff] at hs_c'
          have hsep : c'.height ≠ c.height ∨ c' = c ∨
              stabClauseXR φ c' ≤ stabClauseXL φ c ∨ stabClauseXR φ c ≤ stabClauseXL φ c' := by
            by_cases hheq : c'.height = c.height
            · by_cases hceq : c' = c
              · exact Or.inr (Or.inl hceq)
              · right; right
                have hpr1 := portRank_lt_length hval hc c.v1
                have hpr3 := portRank_lt_length hval hc c.v3
                have hpr1' := portRank_lt_length hval hc' c'.v1
                have hpr3' := portRank_lt_length hval hc' c'.v3
                rcases rp3_clause_sameHeight_disjoint hval hc hc' (Ne.symm hceq)
                    (hcs.trans hcs'.symm) hheq.symm with h1 | h2
                · right; have := stabX0_lt_of_lt (m := φ.clauses.length) h1
                  unfold stabClauseXL stabClauseXR stabLegRight stabLegLeft; split_ifs <;> omega
                · left; have := stabX0_lt_of_lt (m := φ.clauses.length) h2
                  unfold stabClauseXL stabClauseXR stabLegRight stabLegLeft; split_ifs <;> omega
            · exact Or.inl hheq
          rcases hs_c' with rfl | rfl | rfl | rfl
          · exact disjoint_intOpenRect_hSeg hxlt'.le (by rcases hsep with h | rfl | h | h <;> omega)
          · exact disjoint_intOpenRect_hSeg hxlt'.le (by rcases hsep with h | rfl | h | h <;> omega)
          · exact disjoint_intOpenRect_vSeg (by omega)
              (by rcases hsep with h | rfl | h | h <;> omega)
          · exact disjoint_intOpenRect_vSeg (by omega)
              (by rcases hsep with h | rfl | h | h <;> omega)
    · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg
        (mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs, hcs,
          mem_rectSegs_iff])) (by omega) hy₁ hy₂
    · intro y hy₁ hy₂; exact mem_arrangement_of_vSeg
        (mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs, hcs,
          mem_rectSegs_iff])) (by omega) hy₁ hy₂
    · intro x hx₁ hx₂; exact mem_arrangement_of_hSeg
        (mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs, hcs, mem_rectSegs_iff]))
        hxlt.le hx₁ hx₂
    · intro x hx₁ hx₂; exact mem_arrangement_of_hSeg
        (mem_stabSubdivision_of_clause hc (by simp [stabClauseSegs, hcs, mem_rectSegs_iff]))
        hxlt.le hx₁ hx₂

lemma stabRect_of_open {segs : SubdivisionInput} {x₁ x₂ y₁ y₂ : ℤ}
    (hx : x₁ < x₂) (hy : y₁ < y₂) (h : intOpenRect x₁ x₂ y₁ y₂ ∈ boundedOpenFaces segs) :
    intRect x₁ x₂ y₁ y₂ ∈ rectFaces segs :=
  ⟨⟨_, h, closure_intOpenRect hx hy⟩, ⟨(x₁ : ℝ), (x₂ : ℝ), (y₁ : ℝ), (y₂ : ℝ),
    by exact_mod_cast hx, by exact_mod_cast hy, rfl⟩⟩

lemma stabClauseRect_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) :
    stabClauseRect φ c ∈ rectFaces (stabSubdivision φ) := by
  have h := stabClauseRect_open_mem hval hc
  have hxlt := stabClauseXL_lt_XR hval hc
  unfold stabClauseRect
  unfold stabClauseOpenRect at h
  cases hcs : c.side
  · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact stabRect_of_open hxlt (by omega) h
  · simp only [hcs, ↓reduceIte] at h ⊢
    exact stabRect_of_open hxlt (by omega) h


lemma stab_x_mem_xCoords {φ : RP3SATInstance} (_hval : IsValidRP3SAT φ) {i : ℕ}
    (hi : i < φ.numVars) {x : ℤ}
    (hx : stabX0 φ.clauses.length i ≤ x ∧
      x ≤ stabX0 φ.clauses.length i + 4 * φ.clauses.length + 3) :
    x ∈ xCoords (stabSubdivision φ) := by
  rw [mem_xCoords_iff]
  set m := φ.clauses.length
  set x0 := stabX0 m i
  by_cases hx0 : x = x0
  · exact ⟨vSeg x0 0 3, mem_stabSubdivision_of_var hi (by simp [stabVarSegs, x0, m]), Or.inl hx0⟩
  · by_cases hxlast : x = x0 + 4 * (m : ℤ) + 3
    · exact ⟨vSeg (x0 + 4 * (m : ℤ) + 3) 0 3,
        mem_stabSubdivision_of_var hi (by simp [stabVarSegs, x0, m]), Or.inl hxlast⟩
    · by_cases hx1 : x = x0 + 1
      · exact ⟨vSeg (x0 + 1) 0 3, mem_stabSubdivision_of_var hi (by simp [stabVarSegs, x0, m]),
          Or.inl hx1⟩
      · by_cases hx4m2 : x = x0 + 4 * (m : ℤ) + 2
        · exact ⟨vSeg (x0 + 4 * (m : ℤ) + 2) 0 3,
            mem_stabSubdivision_of_var hi (by simp [stabVarSegs, x0, m]), Or.inl hx4m2⟩
        · let t : ℕ := (x - x0 - 2).toNat
          have ht : t < 4 * m := by omega
          have hxeq : x = x0 + 2 + (t : ℤ) := by omega
          refine ⟨vSeg (x0 + 2 + (t : ℤ)) 2
            (max (stabTopHeight φ i t) (stabTopHeight φ i (t + 1))), ?_, Or.inl hxeq⟩
          apply mem_stabSubdivision_of_var hi
          unfold stabVarSegs
          apply List.mem_append_right
          exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, by simp [x0, m]⟩

lemma stab_y0123_mem_yCoords {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {y : ℤ}
    (hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) : y ∈ yCoords (stabSubdivision φ) := by
  have h0 : 0 < φ.numVars := hval.1
  rw [mem_yCoords_iff]
  rcases hy with rfl | rfl | rfl | rfl
  · exact ⟨vSeg (stabX0 φ.clauses.length 0) 0 3,
      mem_stabSubdivision_of_var h0 (by simp [stabVarSegs]), Or.inl rfl⟩
  · exact ⟨hSeg (stabX0 φ.clauses.length 0 + 1)
      (stabX0 φ.clauses.length 0 + 4 * (φ.clauses.length : ℤ) + 2) 1,
      mem_stabSubdivision_of_var h0 (by simp [stabVarSegs]), Or.inl rfl⟩
  · exact ⟨hSeg (stabX0 φ.clauses.length 0 + 1)
      (stabX0 φ.clauses.length 0 + 4 * (φ.clauses.length : ℤ) + 2) 2,
      mem_stabSubdivision_of_var h0 (by simp [stabVarSegs]), Or.inl rfl⟩
  · exact ⟨vSeg (stabX0 φ.clauses.length 0) 0 3,
      mem_stabSubdivision_of_var h0 (by simp [stabVarSegs]), Or.inr rfl⟩

end Papers.arxiv_1809_07214
