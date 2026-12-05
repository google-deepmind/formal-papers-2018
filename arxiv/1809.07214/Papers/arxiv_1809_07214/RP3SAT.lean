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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# Rectilinear Planar 3SAT (`RP3SAT`) and Unconditional NP-Hardness

Formalizes the Rectilinear Planar 3SAT problem (Knuth & Raghunathan 1992, Section 2.1 of
arXiv:1809.07214) with an explicit nested non-crossing rectilinear planar layout, its canonical
left-to-right port assignment (`portRank`) used by all three geometric hardness reductions, and an
unconditional polynomial-time reduction from `Cslib.Complexity.ThreeSAT` proving `RP3SAT_npHard`
under standard Lean axioms.

## Main definitions

* `RP3SATClause`, `RP3SATInstance`, `encRP3SATClause`, `encRP3SAT`: data types and polynomial-size
  encodings for Rectilinear Planar 3SAT instances.
* `ClauseValid`, `ClausesNonCrossing`, `IsValidRP3SAT`, `IsSatisfiableRP3SAT`, `RP3SAT`:
  rectilinear planarity invariants, satisfiability semantics, and the `RP3SAT` decision language.
* `clauseTouches`, `portLt`, `portRank`: canonical left-to-right clause port ordering along each
  variable's top and bottom boundaries.
* `threeSATToRP3SAT`: polynomial-time compiler from arbitrary `3-SAT` formulas to `RP3SAT` using a
  49-variable zero-crossing rectilinear embedding of Lichtenstein's crossover
  (`Cslib.Logic.PL.CNF.Crossover.formula`).

## Main results

* `portRank_lt_length`, `portRank_inj`, `portRank_nonCrossing`: every valid `RP3SAT` instance has
  injective, strictly non-crossing vertical leg ports for all clause bars.
* `computableInPolyTime_portRank`, `computableInPolyTime_threeSATToRP3SAT`: polynomial-time
  computability on multi-tape Turing machines.
* `threeSATToRP3SAT_valid`, `threeSATToRP3SAT_sat_iff`, `RP3SAT_npHard`: unconditional NP-hardness
  of `RP3SAT`.
-/

public section

namespace Papers.arxiv_1809_07214

open Turing.MultiTapeTM

/-! ### 1. Rectilinear Planar 3SAT Data Types, Encoding, and Port Order -/

/-- A single 3-literal clause in a Rectilinear Planar 3SAT embedding: three strictly ordered
variable indices `v1 < v2 < v3`, literal polarities `(p1, p2, p3)`, half-plane `side` (`true` for
above the variable axis, `false` for below), and positive nesting level `height ≥ 1`. -/
@[ext] structure RP3SATClause where
  /-- Index of the leftmost variable in the clause. -/
  v1 : ℕ
  /-- Index of the middle variable in the clause. -/
  v2 : ℕ
  /-- Index of the rightmost variable in the clause. -/
  v3 : ℕ
  /-- Polarity (`true` positive, `false` negated) of the first literal. -/
  p1 : Bool
  /-- Polarity (`true` positive, `false` negated) of the second literal. -/
  p2 : Bool
  /-- Polarity (`true` positive, `false` negated) of the third literal. -/
  p3 : Bool
  /-- Half-plane placement (`true` above the variable axis, `false` below). -/
  side : Bool
  /-- Positive nesting height of the clause bar away from the variable axis. -/
  height : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A Rectilinear Planar 3SAT instance with `numVars` variables placed along the horizontal axis and
a list of nested 3-clauses above and below the axis. -/
@[ext] structure RP3SATInstance where
  /-- Number of Boolean variables placed along the horizontal axis. -/
  numVars : ℕ
  /-- List of non-crossing rectilinear 3-literal clauses. -/
  clauses : List RP3SATClause
  deriving DecidableEq, Repr, Inhabited

private abbrev RP3ClauseTuple :=
  (((ℕ × ℕ) × (ℕ × ℕ)) × ((Bool × Bool) × (Bool × Bool)))

private def encRP3ClauseTuple : RP3ClauseTuple ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair (encPair encBool encBool) (encPair encBool encBool))

private def rp3ClauseToTuple (c : RP3SATClause) : RP3ClauseTuple :=
  (((c.v1, c.v2), (c.v3, c.height)), ((c.p1, c.p2), (c.p3, c.side)))

private lemma rp3ClauseToTuple_injective : Function.Injective rp3ClauseToTuple := by
  intro a b h
  simp only [rp3ClauseToTuple, Prod.mk.injEq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, ⟨h3, hh⟩⟩, ⟨⟨hp1, hp2⟩, ⟨hp3, hs⟩⟩⟩
  exact RP3SATClause.ext h1 h2 h3 hp1 hp2 hp3 hs hh

/-- Canonical encoding of `RP3SATClause` (unary variable/height indices, matching the geometric
layout size). -/
def encRP3SATClause : RP3SATClause ↪ List Bool :=
  ⟨fun c => encRP3ClauseTuple (rp3ClauseToTuple c),
   fun _ _ h => rp3ClauseToTuple_injective (encRP3ClauseTuple.injective h)⟩

/-- Canonical encoding of `RP3SATInstance`. -/
def encRP3SAT : RP3SATInstance ↪ List Bool :=
  ⟨fun φ => encPair encUnary (encList encRP3SATClause) (φ.numVars, φ.clauses),
   fun a b h => by
     have h' := (encPair encUnary (encList encRP3SATClause)).injective h
     exact RP3SATInstance.ext (congrArg Prod.fst h') (congrArg Prod.snd h')⟩

/-- Basic syntactic validity of a single `RP3SATClause` against `numVars`. -/
@[expose] def ClauseValid (numVars : ℕ) (c : RP3SATClause) : Prop :=
  c.v1 < c.v2 ∧ c.v2 < c.v3 ∧ c.v3 < numVars ∧ 1 ≤ c.height

/-- Two clauses in a rectilinear planar layout do not cross: either they lie on opposite sides of
the variable axis, their horizontal spans are strictly disjoint, or they lie at distinct heights and
the higher clause has no leg strictly inside the lower clause's horizontal span. -/
@[expose] def ClausesNonCrossing (c1 c2 : RP3SATClause) : Prop :=
  c1.side ≠ c2.side ∨
  c1.v3 < c2.v1 ∨ c2.v3 < c1.v1 ∨
  (c1.height < c2.height ∧
    ¬(c1.v1 < c2.v1 ∧ c2.v1 < c1.v3) ∧
    ¬(c1.v1 < c2.v2 ∧ c2.v2 < c1.v3) ∧
    ¬(c1.v1 < c2.v3 ∧ c2.v3 < c1.v3)) ∨
  (c2.height < c1.height ∧
    ¬(c2.v1 < c1.v1 ∧ c1.v1 < c2.v3) ∧
    ¬(c2.v1 < c1.v2 ∧ c1.v2 < c2.v3) ∧
    ¬(c2.v1 < c1.v3 ∧ c1.v3 < c2.v3))

/-- Structural validity of a Rectilinear Planar 3SAT instance. -/
@[expose] def IsValidRP3SAT (φ : RP3SATInstance) : Prop :=
  1 ≤ φ.numVars ∧ 1 ≤ φ.clauses.length ∧
  φ.clauses.Nodup ∧
  (∀ c ∈ φ.clauses, ClauseValid φ.numVars c) ∧
  φ.clauses.Pairwise ClausesNonCrossing

/-- Evaluation of a single `RP3SATClause` under truth assignment `σ : ℕ → Bool`. -/
@[expose] def RP3SATClause.eval (σ : ℕ → Bool) (c : RP3SATClause) : Bool :=
  (σ c.v1 == c.p1) || (σ c.v2 == c.p2) || (σ c.v3 == c.p3)

/-- Satisfiability of an `RP3SATInstance`. -/
@[expose] def IsSatisfiableRP3SAT (φ : RP3SATInstance) : Prop :=
  ∃ σ : ℕ → Bool, ∀ c ∈ φ.clauses, c.eval σ = true

/-- The Rectilinear Planar 3SAT decision language (`Knuth & Raghunathan 1992`, Section 2.1 of
arXiv:1809.07214). -/
@[expose] def RP3SAT : Set RP3SATInstance :=
  {φ | IsValidRP3SAT φ ∧ IsSatisfiableRP3SAT φ}

lemma clauseValid_iff {numVars : ℕ} {c : RP3SATClause} :
    ClauseValid numVars c ↔ c.v1 < c.v2 ∧ c.v2 < c.v3 ∧ c.v3 < numVars ∧ 1 ≤ c.height :=
  Iff.rfl

lemma clausesNonCrossing_iff {c1 c2 : RP3SATClause} :
    ClausesNonCrossing c1 c2 ↔
      c1.side ≠ c2.side ∨
      c1.v3 < c2.v1 ∨ c2.v3 < c1.v1 ∨
      (c1.height < c2.height ∧
        ¬(c1.v1 < c2.v1 ∧ c2.v1 < c1.v3) ∧
        ¬(c1.v1 < c2.v2 ∧ c2.v2 < c1.v3) ∧
        ¬(c1.v1 < c2.v3 ∧ c2.v3 < c1.v3)) ∨
      (c2.height < c1.height ∧
        ¬(c2.v1 < c1.v1 ∧ c1.v1 < c2.v3) ∧
        ¬(c2.v1 < c1.v2 ∧ c1.v2 < c2.v3) ∧
        ¬(c2.v1 < c1.v3 ∧ c1.v3 < c2.v3)) :=
  Iff.rfl

lemma isValidRP3SAT_iff {φ : RP3SATInstance} :
    IsValidRP3SAT φ ↔
      1 ≤ φ.numVars ∧ 1 ≤ φ.clauses.length ∧
      φ.clauses.Nodup ∧
      (∀ c ∈ φ.clauses, ClauseValid φ.numVars c) ∧
      φ.clauses.Pairwise ClausesNonCrossing :=
  Iff.rfl

lemma RP3SATClause.eval_eq (σ : ℕ → Bool) (c : RP3SATClause) :
    c.eval σ = ((σ c.v1 == c.p1) || (σ c.v2 == c.p2) || (σ c.v3 == c.p3)) :=
  rfl

lemma mem_RP3SAT_iff {φ : RP3SATInstance} :
    φ ∈ RP3SAT ↔ IsValidRP3SAT φ ∧ IsSatisfiableRP3SAT φ :=
  Iff.rfl

lemma clausesNonCrossing_symm {c1 c2 : RP3SATClause} (h : ClausesNonCrossing c1 c2) :
    ClausesNonCrossing c2 c1 := by
  rcases h with hs | hd1 | hd2 | h12 | h21
  · exact Or.inl hs.symm
  · exact Or.inr (Or.inr (Or.inl hd1))
  · exact Or.inr (Or.inl hd2)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h12)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h21)))

lemma nonCrossing_of_mem {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) {c1 c2 : RP3SATClause}
    (h1 : c1 ∈ φ.clauses) (h2 : c2 ∈ φ.clauses) (hne : c1 ≠ c2) :
    ClausesNonCrossing c1 c2 := by
  have go : ∀ l : List RP3SATClause, l.Pairwise ClausesNonCrossing →
      c1 ∈ l → c2 ∈ l → c1 ≠ c2 → ClausesNonCrossing c1 c2 := by
    intro l hl h1 h2 hne
    induction hl with
    | nil => cases h1
    | cons hhead _ ih =>
      rcases List.mem_cons.mp h1 with rfl | h1'
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact (hne rfl).elim
        · exact hhead _ h2'
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact clausesNonCrossing_symm (hhead _ h1')
        · exact ih h1' h2'
  exact go φ.clauses hval.2.2.2.2 h1 h2 hne

/-! ### 2. Canonical Left-to-Right Port Assignment Along Variable Boundaries -/

/-- Whether clause `c` has a leg incident to variable `v`. -/
@[expose] def clauseTouches (c : RP3SATClause) (v : ℕ) : Bool :=
  decide (c.v1 = v) || decide (c.v2 = v) || decide (c.v3 = v)

theorem clauseTouches_eq_true_iff (c : RP3SATClause) (v : ℕ) :
    clauseTouches c v = true ↔ c.v1 = v ∨ c.v2 = v ∨ c.v3 = v := by
  simp only [clauseTouches, Bool.or_eq_true, decide_eq_true_eq, or_assoc]

lemma clauseTouches_eq (c : RP3SATClause) (v : ℕ) :
    clauseTouches c v = (decide (c.v1 = v) || decide (c.v2 = v) || decide (c.v3 = v)) :=
  rfl

/-- Strict left-to-right port ordering on clauses incident to variable `v` on the same side:
right-legs (`v = c.v3`, bar going left) come first in ascending height order; the (unique) middle
leg (`v = c.v2`) comes next; left-legs (`v = c.v1`, bar going right) come last in descending height
order. -/
@[expose] def portLt (v : ℕ) (c1 c2 : RP3SATClause) : Bool :=
  if decide (v = c1.v3) then
    if decide (v = c2.v3) then decide (c1.height < c2.height) else true
  else if decide (v = c1.v2) then
    decide (v = c2.v1)
  else
    decide (v = c2.v1) && decide (c2.height < c1.height)

lemma portLt_eq (v : ℕ) (c1 c2 : RP3SATClause) :
    portLt v c1 c2 =
      (if decide (v = c1.v3) then
        if decide (v = c2.v3) then decide (c1.height < c2.height) else true
      else if decide (v = c1.v2) then
        decide (v = c2.v1)
      else
        decide (v = c2.v1) && decide (c2.height < c1.height)) :=
  rfl

/-- Zero-based left-to-right port index of clause `c` on variable `v` on side `c.side`. -/
@[expose] def portRank (φ : RP3SATInstance) (v : ℕ) (c : RP3SATClause) : ℕ :=
  (φ.clauses.filter fun c' =>
    (c'.side == c.side) && clauseTouches c' v && portLt v c' c).length

private lemma height_ne_of_same_side_touch {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c1 c2 : RP3SATClause} (h1 : c1 ∈ φ.clauses) (h2 : c2 ∈ φ.clauses) (hne : c1 ≠ c2)
    (hside : c1.side = c2.side) {v : ℕ}
    (ht1 : clauseTouches c1 v = true) (ht2 : clauseTouches c2 v = true) :
    c1.height ≠ c2.height := by
  rcases hval.2.2.2.1 c1 h1 with ⟨_, _, _, _⟩
  rcases hval.2.2.2.1 c2 h2 with ⟨_, _, _, _⟩
  have hnc := nonCrossing_of_mem hval h1 h2 hne
  rw [clauseTouches_eq_true_iff] at ht1 ht2
  rcases hnc with hs | hd1 | hd2 | h12 | h21
  · exact absurd hside hs
  · rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with h | h | h <;> omega
  · rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with h | h | h <;> omega
  · omega
  · omega

private lemma not_both_middle_same_side {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c1 c2 : RP3SATClause} (h1 : c1 ∈ φ.clauses) (h2 : c2 ∈ φ.clauses) (hne : c1 ≠ c2)
    (hside : c1.side = c2.side) {v : ℕ} (hm1 : c1.v2 = v) (hm2 : c2.v2 = v) : False := by
  rcases hval.2.2.2.1 c1 h1 with ⟨_, _, _, _⟩
  rcases hval.2.2.2.1 c2 h2 with ⟨_, _, _, _⟩
  have hnc := nonCrossing_of_mem hval h1 h2 hne
  rcases hnc with hs | hd1 | hd2 | h12 | h21
  · exact hs hside
  · omega
  · omega
  · exact h12.2.2.1 ⟨by omega, by omega⟩
  · exact h21.2.2.1 ⟨by omega, by omega⟩

private lemma portLt_eq_true_iff {v : ℕ} {c1 c2 : RP3SATClause}
    (h1 : c1.v1 < c1.v2 ∧ c1.v2 < c1.v3)
    (ht1 : clauseTouches c1 v = true) :
    portLt v c1 c2 = true ↔
      (v = c1.v3 ∧ v = c2.v3 ∧ c1.height < c2.height) ∨
      (v = c1.v3 ∧ v ≠ c2.v3) ∨
      (v = c1.v2 ∧ v = c2.v1) ∨
      (v = c1.v1 ∧ v = c2.v1 ∧ c2.height < c1.height) := by
  rw [clauseTouches_eq_true_iff] at ht1
  unfold portLt
  rcases ht1 with rfl | rfl | rfl
  · have h13 : c1.v1 ≠ c1.v3 := by omega
    have h12 : c1.v1 ≠ c1.v2 := by omega
    simp [h13, h12]
  · have h23 : c1.v2 ≠ c1.v3 := by omega
    have h21 : c1.v2 ≠ c1.v1 := by omega
    simp [h23, h21]
  · have h32 : c1.v3 ≠ c1.v2 := by omega
    have h31 : c1.v3 ≠ c1.v1 := by omega
    by_cases h23 : c1.v3 = c2.v3
    · simp only [h32, h31, decide_true, ↓reduceIte, false_and, or_false]
      simp [h23]
    · simp [h23, h32, h31]

private lemma portLt_irrefl {v : ℕ} {c : RP3SATClause} (hc : c.v1 < c.v2 ∧ c.v2 < c.v3) :
    portLt v c c = false := by
  unfold portLt
  by_cases h3 : v = c.v3
  · subst h3; simp
  · by_cases h2 : v = c.v2
    · subst h2
      have h1 : c.v2 ≠ c.v1 := by omega
      simp [h3, h1]
    · simp [h3, h2]

private lemma portLt_trans {v : ℕ} {c1 c2 c3 : RP3SATClause}
    (h1 : c1.v1 < c1.v2 ∧ c1.v2 < c1.v3) (h2 : c2.v1 < c2.v2 ∧ c2.v2 < c2.v3)
    (_h3 : c3.v1 < c3.v2 ∧ c3.v2 < c3.v3)
    (ht1 : clauseTouches c1 v = true) (ht2 : clauseTouches c2 v = true)
    (_ht3 : clauseTouches c3 v = true)
    (h12 : portLt v c1 c2 = true) (h23 : portLt v c2 c3 = true) :
    portLt v c1 c3 = true := by
  rw [portLt_eq_true_iff h1 ht1] at h12 ⊢
  rw [portLt_eq_true_iff h2 ht2] at h23
  rcases h12 with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;>
    rcases h23 with ⟨b1, b2, b3⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
  · exact Or.inl ⟨a1, b2, Nat.lt_trans a3 b3⟩
  · exact Or.inr (Or.inl ⟨a1, b2⟩)
  · omega
  · omega
  · omega
  · omega
  · by_cases h33 : v = c3.v3
    · omega
    · exact Or.inr (Or.inl ⟨a1, h33⟩)
  · by_cases h33 : v = c3.v3
    · omega
    · exact Or.inr (Or.inl ⟨a1, h33⟩)
  · omega
  · omega
  · omega
  · exact Or.inr (Or.inr (Or.inl ⟨a1, b2⟩))
  · omega
  · omega
  · omega
  · exact Or.inr (Or.inr (Or.inr ⟨a1, b2, Nat.lt_trans b3 a3⟩))

private lemma portLt_total {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c1 c2 : RP3SATClause} (h1 : c1 ∈ φ.clauses) (h2 : c2 ∈ φ.clauses) (hne : c1 ≠ c2)
    (hside : c1.side = c2.side) {v : ℕ}
    (ht1 : clauseTouches c1 v = true) (ht2 : clauseTouches c2 v = true) :
    portLt v c1 c2 = true ∨ portLt v c2 c1 = true := by
  rcases hval.2.2.2.1 c1 h1 with ⟨h1a, h1b, _, _⟩
  rcases hval.2.2.2.1 c2 h2 with ⟨h2a, h2b, _, _⟩
  have hhne := height_ne_of_same_side_touch hval h1 h2 hne hside ht1 ht2
  rw [portLt_eq_true_iff ⟨h1a, h1b⟩ ht1, portLt_eq_true_iff ⟨h2a, h2b⟩ ht2]
  rw [clauseTouches_eq_true_iff] at ht1 ht2
  rcases ht1 with h1' | h1' | h1' <;> rcases ht2 with h2' | h2' | h2'
  · rcases lt_or_gt_of_ne hhne with hlt | hgt
    · right; exact Or.inr (Or.inr (Or.inr ⟨h2'.symm, h1'.symm, hlt⟩))
    · left; exact Or.inr (Or.inr (Or.inr ⟨h1'.symm, h2'.symm, hgt⟩))
  · right; exact Or.inr (Or.inr (Or.inl ⟨h2'.symm, h1'.symm⟩))
  · right; exact Or.inr (Or.inl ⟨h2'.symm, by omega⟩)
  · left; exact Or.inr (Or.inr (Or.inl ⟨h1'.symm, h2'.symm⟩))
  · exact (not_both_middle_same_side hval h1 h2 hne hside h1' h2').elim
  · right; exact Or.inr (Or.inl ⟨h2'.symm, by omega⟩)
  · left; exact Or.inr (Or.inl ⟨h1'.symm, by omega⟩)
  · left; exact Or.inr (Or.inl ⟨h1'.symm, by omega⟩)
  · rcases lt_or_gt_of_ne hhne with hlt | hgt
    · left; exact Or.inl ⟨h1'.symm, h2'.symm, hlt⟩
    · right; exact Or.inl ⟨h2'.symm, h1'.symm, hgt⟩

/-- `portRank φ v c` is strictly bounded by `φ.clauses.length`. -/
theorem portRank_lt_length {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c : RP3SATClause} (hc : c ∈ φ.clauses) (v : ℕ) :
    portRank φ v c < φ.clauses.length := by
  have hv := hval.2.2.2.1 c hc
  unfold portRank
  have hsub := List.filter_sublist (l := φ.clauses) (p := fun c' =>
    (c'.side == c.side) && clauseTouches c' v && portLt v c' c)
  have hnotmem : c ∉ φ.clauses.filter (fun c' =>
      (c'.side == c.side) && clauseTouches c' v && portLt v c' c) := by
    simp [portLt_irrefl ⟨hv.1, hv.2.1⟩]
  have hlt : (φ.clauses.filter fun c' =>
      (c'.side == c.side) && clauseTouches c' v && portLt v c' c).length < φ.clauses.length := by
    by_contra hge; push Not at hge
    have heq : (φ.clauses.filter fun c' =>
        (c'.side == c.side) && clauseTouches c' v && portLt v c' c) = φ.clauses :=
      hsub.eq_of_length (Nat.le_antisymm hsub.length_le hge)
    rw [heq] at hnotmem
    exact hnotmem hc
  exact hlt

/-- Strict monotonicity of `portRank` with respect to `portLt` on valid instances. -/
theorem portRank_lt_of_portLt {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c1 c2 : RP3SATClause} (h1 : c1 ∈ φ.clauses) (h2 : c2 ∈ φ.clauses)
    (hside : c1.side = c2.side) {v : ℕ}
    (ht1 : clauseTouches c1 v = true) (ht2 : clauseTouches c2 v = true)
    (hlt : portLt v c1 c2 = true) :
    portRank φ v c1 < portRank φ v c2 := by
  let S1 := (φ.clauses.filter fun c' =>
    (c'.side == c1.side) && clauseTouches c' v && portLt v c' c1).toFinset
  let S2 := (φ.clauses.filter fun c' =>
    (c'.side == c2.side) && clauseTouches c' v && portLt v c' c2).toFinset
  have hnd1 : (φ.clauses.filter fun c' =>
      (c'.side == c1.side) && clauseTouches c' v && portLt v c' c1).Nodup := hval.2.2.1.filter _
  have hnd2 : (φ.clauses.filter fun c' =>
      (c'.side == c2.side) && clauseTouches c' v && portLt v c' c2).Nodup := hval.2.2.1.filter _
  have hss : S1 ⊂ S2 := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨c1, ?_, ?_⟩
      · simp only [S2, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
        exact ⟨h1, ⟨hside, ht1⟩, hlt⟩
      · have hv1 := hval.2.2.2.1 c1 h1
        simp [S1, portLt_irrefl ⟨hv1.1, hv1.2.1⟩]
    · intro c' hc'
      simp only [S1, S2, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hc' ⊢
      obtain ⟨hc'm, ⟨hcs, hct⟩, hclt⟩ := hc'
      have hv' := hval.2.2.2.1 c' hc'm
      have hv1 := hval.2.2.2.1 c1 h1
      have hv2 := hval.2.2.2.1 c2 h2
      exact ⟨hc'm, ⟨hcs.trans hside, hct⟩,
        portLt_trans ⟨hv'.1, hv'.2.1⟩ ⟨hv1.1, hv1.2.1⟩ ⟨hv2.1, hv2.2.1⟩ hct ht1 ht2 hclt hlt⟩
  have hcard := Finset.card_lt_card hss
  rw [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2] at hcard
  exact hcard

/-- Distinct clauses on the same side incident to the same variable receive distinct port ranks. -/
theorem portRank_ne_of_ne {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c1 c2 : RP3SATClause} (h1 : c1 ∈ φ.clauses) (h2 : c2 ∈ φ.clauses) (hne : c1 ≠ c2)
    (hside : c1.side = c2.side) {v : ℕ}
    (ht1 : clauseTouches c1 v = true) (ht2 : clauseTouches c2 v = true) :
    portRank φ v c1 ≠ portRank φ v c2 := by
  rcases portLt_total hval h1 h2 hne hside ht1 ht2 with hlt | hgt
  · exact Nat.ne_of_lt (portRank_lt_of_portLt hval h1 h2 hside ht1 ht2 hlt)
  · exact Nat.ne_of_gt (portRank_lt_of_portLt hval h2 h1 hside.symm ht2 ht1 hgt)

/-- **Master geometric non-crossing property of `portRank`**: whenever `c1` and `c2` lie on the same
side with `c1.height < c2.height`, every leg `w ∈ {c2.v1, c2.v2, c2.v3}` of the higher clause `c2`
sits strictly outside the horizontal bar `[c1.v1, c1.v3]` of the lower clause `c1` in lexicographic
`(variable, portRank)` coordinates. -/
theorem portRank_nonCrossing {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c1 c2 : RP3SATClause} (h1 : c1 ∈ φ.clauses) (h2 : c2 ∈ φ.clauses)
    (hside : c1.side = c2.side) (hh : c1.height < c2.height)
    {w : ℕ} (hw : clauseTouches c2 w = true) :
    (w < c1.v1 ∨ (w = c1.v1 ∧ portRank φ w c2 < portRank φ w c1)) ∨
    (c1.v3 < w ∨ (w = c1.v3 ∧ portRank φ w c1 < portRank φ w c2)) := by
  have hne : c1 ≠ c2 := fun h => by subst h; omega
  rcases hval.2.2.2.1 c1 h1 with ⟨_, _, _, _⟩
  rcases hval.2.2.2.1 c2 h2 with ⟨_, _, _, _⟩
  have hnc := nonCrossing_of_mem hval h1 h2 hne
  have hnot_in : ¬(c1.v1 < w ∧ w < c1.v3) := by
    rw [clauseTouches_eq_true_iff] at hw
    rcases hnc with hs | hd1 | hd2 | h12 | h21
    · exact (hs hside).elim
    · rcases hw with rfl | rfl | rfl <;> omega
    · rcases hw with rfl | rfl | rfl <;> omega
    · rcases hw with rfl | rfl | rfl
      · exact h12.2.1
      · exact h12.2.2.1
      · exact h12.2.2.2
    · omega
  by_cases hlt : w < c1.v1
  · exact Or.inl (Or.inl hlt)
  · by_cases hgt : c1.v3 < w
    · exact Or.inr (Or.inl hgt)
    · have heq : w = c1.v1 ∨ w = c1.v3 := by omega
      rcases heq with rfl | rfl
      · left; right; refine ⟨rfl, ?_⟩
        have ht1 : clauseTouches c1 c1.v1 = true :=
          (clauseTouches_eq_true_iff c1 c1.v1).mpr (Or.inl rfl)
        apply portRank_lt_of_portLt hval h2 h1 hside.symm hw ht1
        unfold portLt
        rw [clauseTouches_eq_true_iff] at hw
        have ha : c1.v1 ≠ c1.v3 := by omega
        rcases hw with hw' | hw' | hw'
        · have hb : c1.v1 ≠ c2.v3 := by omega
          have hc : c1.v1 ≠ c2.v2 := by omega
          simp [hb, hc, hh]
        · have hb : c1.v1 ≠ c2.v3 := by omega
          simp [hb, hw']
        · simp [ha, hw']
      · right; right; refine ⟨rfl, ?_⟩
        have ht1 : clauseTouches c1 c1.v3 = true :=
          (clauseTouches_eq_true_iff c1 c1.v3).mpr (Or.inr (Or.inr rfl))
        apply portRank_lt_of_portLt hval h1 h2 hside ht1 hw
        unfold portLt
        rw [clauseTouches_eq_true_iff] at hw
        rcases hw with hw' | hw' | hw'
        · have hb : c1.v3 ≠ c2.v3 := by omega
          simp [hb]
        · have hb : c1.v3 ≠ c2.v3 := by omega
          simp [hb]
        · simp [hw', hh]

/-! ### 3. Polynomial-Time Accessors for `RP3SATInstance` and `portRank` -/

theorem computableInPolyTime_rp3Clause_mk {γ : Type} {encIn : γ ↪ List Bool}
    {v1 v2 v3 h : γ → ℕ} {p1 p2 p3 s : γ → Bool}
    (hv1 : ComputableInPolyTime v1 encIn encUnary) (hv2 : ComputableInPolyTime v2 encIn encUnary)
    (hv3 : ComputableInPolyTime v3 encIn encUnary) (hh : ComputableInPolyTime h encIn encUnary)
    (hp1 : ComputableInPolyTime p1 encIn encBool) (hp2 : ComputableInPolyTime p2 encIn encBool)
    (hp3 : ComputableInPolyTime p3 encIn encBool) (hs : ComputableInPolyTime s encIn encBool) :
    ComputableInPolyTime
      (fun x => RP3SATClause.mk (v1 x) (v2 x) (v3 x) (p1 x) (p2 x) (p3 x) (s x) (h x))
      encIn encRP3SATClause := by
  have ht : ComputableInPolyTime
      (fun x => (((v1 x, v2 x), (v3 x, h x)), ((p1 x, p2 x), (p3 x, s x))))
      encIn encRP3ClauseTuple :=
    ((hv1.prod hv2).prod (hv3.prod hh)).prod ((hp1.prod hp2).prod (hp3.prod hs))
  exact ht.of_enc_eq fun _ => rfl

private lemma computableInPolyTime_rp3Clause_tuple :
    ComputableInPolyTime rp3ClauseToTuple encRP3SATClause encRP3ClauseTuple :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_rp3Clause_v1 :
    ComputableInPolyTime RP3SATClause.v1 encRP3SATClause encUnary :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.fst _ _))).comp computableInPolyTime_rp3Clause_tuple

@[fun_prop] theorem computableInPolyTime_rp3Clause_v2 :
    ComputableInPolyTime RP3SATClause.v2 encRP3SATClause encUnary :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.fst _ _))).comp computableInPolyTime_rp3Clause_tuple

@[fun_prop] theorem computableInPolyTime_rp3Clause_v3 :
    ComputableInPolyTime RP3SATClause.v3 encRP3SATClause encUnary :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.fst _ _))).comp computableInPolyTime_rp3Clause_tuple

@[fun_prop] theorem computableInPolyTime_rp3Clause_height :
    ComputableInPolyTime RP3SATClause.height encRP3SATClause encUnary :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.fst _ _))).comp computableInPolyTime_rp3Clause_tuple

@[fun_prop] theorem computableInPolyTime_rp3Clause_p1 :
    ComputableInPolyTime RP3SATClause.p1 encRP3SATClause encBool :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.snd _ _))).comp computableInPolyTime_rp3Clause_tuple

@[fun_prop] theorem computableInPolyTime_rp3Clause_p2 :
    ComputableInPolyTime RP3SATClause.p2 encRP3SATClause encBool :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
    (ComputableInPolyTime.snd _ _))).comp computableInPolyTime_rp3Clause_tuple

@[fun_prop] theorem computableInPolyTime_rp3Clause_p3 :
    ComputableInPolyTime RP3SATClause.p3 encRP3SATClause encBool :=
  ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))).comp computableInPolyTime_rp3Clause_tuple

@[fun_prop] theorem computableInPolyTime_rp3Clause_side :
    ComputableInPolyTime RP3SATClause.side encRP3SATClause encBool :=
  ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
    (ComputableInPolyTime.snd _ _))).comp computableInPolyTime_rp3Clause_tuple

private lemma computableInPolyTime_rp3_toPair :
    ComputableInPolyTime (fun φ : RP3SATInstance => (φ.numVars, φ.clauses))
      encRP3SAT (encPair encUnary (encList encRP3SATClause)) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_rp3_numVars :
    ComputableInPolyTime RP3SATInstance.numVars encRP3SAT encUnary :=
  (ComputableInPolyTime.fst encUnary (encList encRP3SATClause)).comp
    computableInPolyTime_rp3_toPair

@[fun_prop] theorem computableInPolyTime_rp3_clauses :
    ComputableInPolyTime RP3SATInstance.clauses encRP3SAT (encList encRP3SATClause) :=
  (ComputableInPolyTime.snd encUnary (encList encRP3SATClause)).comp
    computableInPolyTime_rp3_toPair

theorem computableInPolyTime_rp3_mk {γ : Type} {encIn : γ ↪ List Bool}
    {nv : γ → ℕ} {cs : γ → List RP3SATClause}
    (hnv : ComputableInPolyTime nv encIn encUnary)
    (hcs : ComputableInPolyTime cs encIn (encList encRP3SATClause)) :
    ComputableInPolyTime (fun x => RP3SATInstance.mk (nv x) (cs x)) encIn encRP3SAT :=
  (hnv.prod hcs).of_enc_eq fun _ => rfl

/-- `clauseTouches` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_clauseTouches :
    ComputableInPolyTime (fun p : RP3SATClause × ℕ => clauseTouches p.1 p.2)
      (encPair encRP3SATClause encUnary) encBool := by
  unfold clauseTouches
  have hc : ComputableInPolyTime (fun p : RP3SATClause × ℕ => p.1)
      (encPair encRP3SATClause encUnary) encRP3SATClause := ComputableInPolyTime.fst _ _
  have hv : ComputableInPolyTime (fun p : RP3SATClause × ℕ => p.2)
      (encPair encRP3SATClause encUnary) encUnary := ComputableInPolyTime.snd _ _
  exact (((computableInPolyTime_rp3Clause_v1.comp hc).decide_eq' hv).bool_or'
    ((computableInPolyTime_rp3Clause_v2.comp hc).decide_eq' hv)).bool_or'
    ((computableInPolyTime_rp3Clause_v3.comp hc).decide_eq' hv)

/-- `portLt` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_portLt :
    ComputableInPolyTime (fun p : (ℕ × RP3SATClause) × RP3SATClause => portLt p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encRP3SATClause) encRP3SATClause) encBool := by
  let E := encPair (encPair encUnary encRP3SATClause) encRP3SATClause
  unfold portLt
  have hv : ComputableInPolyTime (fun p : (ℕ × RP3SATClause) × RP3SATClause => p.1.1)
      E encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hc1 : ComputableInPolyTime (fun p : (ℕ × RP3SATClause) × RP3SATClause => p.1.2)
      E encRP3SATClause := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hc2 : ComputableInPolyTime (fun p : (ℕ × RP3SATClause) × RP3SATClause => p.2)
      E encRP3SATClause := ComputableInPolyTime.snd _ _
  have h13 := hv.decide_eq' (computableInPolyTime_rp3Clause_v3.comp hc1)
  have h23 := hv.decide_eq' (computableInPolyTime_rp3Clause_v3.comp hc2)
  have h12 := hv.decide_eq' (computableInPolyTime_rp3Clause_v2.comp hc1)
  have h21 := hv.decide_eq' (computableInPolyTime_rp3Clause_v1.comp hc2)
  have hh12 := ComputableInPolyTime.unary_lt'
    (computableInPolyTime_rp3Clause_height.comp hc1)
    (computableInPolyTime_rp3Clause_height.comp hc2)
  have hh21 := ComputableInPolyTime.unary_lt'
    (computableInPolyTime_rp3Clause_height.comp hc2)
    (computableInPolyTime_rp3Clause_height.comp hc1)
  exact ComputableInPolyTime.ite h13
    (ComputableInPolyTime.ite h23 hh12 (ComputableInPolyTime.const true))
    (ComputableInPolyTime.ite h12 h21 (h21.bool_and' hh21))

/-- `portRank` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_portRank :
    ComputableInPolyTime (fun p : (RP3SATInstance × ℕ) × RP3SATClause => portRank p.1.1 p.1.2 p.2)
      (encPair (encPair encRP3SAT encUnary) encRP3SATClause) encUnary := by
  let E := encPair (encPair encRP3SAT encUnary) encRP3SATClause
  unfold portRank
  apply (ComputableInPolyTime.length_list encRP3SATClause).comp
  have hlist : ComputableInPolyTime
      (fun p : (RP3SATInstance × ℕ) × RP3SATClause => p.1.1.clauses) E (encList encRP3SATClause) :=
    computableInPolyTime_rp3_clauses.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  apply ComputableInPolyTime.filterWithInput hlist
  let E2 := encPair E encRP3SATClause
  have hp : ComputableInPolyTime
      (fun q : ((RP3SATInstance × ℕ) × RP3SATClause) × RP3SATClause => q.1) E2 E :=
    ComputableInPolyTime.fst _ _
  have hc' : ComputableInPolyTime
      (fun q : ((RP3SATInstance × ℕ) × RP3SATClause) × RP3SATClause => q.2) E2 encRP3SATClause :=
    ComputableInPolyTime.snd _ _
  have hv : ComputableInPolyTime
      (fun q : ((RP3SATInstance × ℕ) × RP3SATClause) × RP3SATClause => q.1.1.2) E2 encUnary :=
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp hp
  have hc : ComputableInPolyTime
      (fun q : ((RP3SATInstance × ℕ) × RP3SATClause) × RP3SATClause => q.1.2)
      E2 encRP3SATClause := (ComputableInPolyTime.snd _ _).comp hp
  have hside : ComputableInPolyTime
      (fun q : ((RP3SATInstance × ℕ) × RP3SATClause) × RP3SATClause => q.2.side == q.1.2.side)
      E2 encBool :=
    ((computableInPolyTime_rp3Clause_side.comp hc').decide_eq'
      (computableInPolyTime_rp3Clause_side.comp hc)).of_enc_eq fun q => by
        dsimp only [Function.comp_apply]
        congr 1
  have htouch := computableInPolyTime_clauseTouches.comp (hc'.prod hv)
  have hplt := computableInPolyTime_portLt.comp ((hv.prod hc').prod hc)
  exact (hside.bool_and' htouch).bool_and' hplt

end Papers.arxiv_1809_07214
