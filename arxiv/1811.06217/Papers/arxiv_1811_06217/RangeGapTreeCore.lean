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

public import Papers.arxiv_1811_06217.CostModel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith

/-!
# Range-Gap Segment Tree Core (`GapSummary`, `GapNode`, `collectRange`, `rangeSummary`)

This module defines the monoid gap summary `GapSummary` and the static-skeleton binary segment
tree `GapNode` backing the dynamic 1D range-gap structure `RangeGapTree` (`𝒳` in Section 4).

## Main definitions

* `GapSummary` and `GapSummary.combine`: monoid summary of `(minVal, maxVal, maxGap, gapL, gapR)`
  with semantic invariant `GapSummary.Represents`.
* `GapNode`: binary segment tree over a sorted coordinate array `xs` with boolean leaf activations.
* `GapNode.buildEmpty`, `GapNode.activate`: `O(n)` empty initialization and `O(log n)` activation.
* `GapNode.collectRange`, `GapNode.rangeSummary`: `O(log n)` canonical range decomposition and
  summary query.
-/

public section

namespace Papers.arxiv_1811_06217

/-! ### Monoid summary of 1D active-key gaps -/

/-- Summary of a nonempty set of active real keys in a contiguous index range. -/
@[ext]
structure GapSummary where
  /-- Minimum active value. -/
  minVal : ℝ
  /-- Maximum active value. -/
  maxVal : ℝ
  /-- Maximum empty gap strictly between `minVal` and `maxVal`. -/
  maxGap : ℝ
  /-- Left endpoint of a maximal gap. -/
  gapL : ℝ
  /-- Right endpoint of a maximal gap. -/
  gapR : ℝ

namespace GapSummary

/-- Semantic invariant: `s` accurately summarizes the set `S ⊆ ℝ`. -/
@[expose] def Represents (S : Set ℝ) : Option GapSummary → Prop
  | none => S = ∅
  | some g =>
      (g.minVal ∈ S ∧ ∀ x ∈ S, g.minVal ≤ x) ∧
      (g.maxVal ∈ S ∧ ∀ x ∈ S, x ≤ g.maxVal) ∧
      (g.gapL ∈ S ∧ g.gapR ∈ S ∧ g.gapL ≤ g.gapR ∧ g.gapR - g.gapL = g.maxGap) ∧
      (∀ x ∈ S, ¬(g.gapL < x ∧ x < g.gapR)) ∧
      (∀ u v : ℝ, g.minVal ≤ u → v ≤ g.maxVal →
        (∀ x ∈ S, ¬(u < x ∧ x < v)) → v - u ≤ g.maxGap)

/-- Singleton summary for a single active value `x`. -/
@[expose] def singleton (x : ℝ) : GapSummary := ⟨x, x, 0, x, x⟩

/-- `singleton x` represents `{x}`. -/
theorem represents_singleton (x : ℝ) : Represents {x} (some (singleton x)) := by
  refine ⟨⟨rfl, fun y hy => le_of_eq hy.symm⟩, ⟨rfl, fun y hy => le_of_eq hy⟩,
    ⟨rfl, rfl, le_rfl, sub_self x⟩, fun y hy h => ?_, fun u v hu hv _ => ?_⟩
  · rw [Set.mem_singleton_iff] at hy; simp only [singleton] at h; linarith
  · simp only [singleton] at hu hv ⊢; linarith

/-- Combine two summaries whose left keys are all `≤` all right keys. -/
@[expose] noncomputable def combine (sL sR : Option GapSummary) : Option GapSummary :=
  match sL, sR with
  | none, s => s
  | s, none => s
  | some a, some b =>
      let bridge := b.minVal - a.maxVal
      if a.maxGap ≥ bridge ∧ a.maxGap ≥ b.maxGap then
        some ⟨a.minVal, b.maxVal, a.maxGap, a.gapL, a.gapR⟩
      else if bridge ≥ b.maxGap then
        some ⟨a.minVal, b.maxVal, bridge, a.maxVal, b.minVal⟩
      else
        some ⟨a.minVal, b.maxVal, b.maxGap, b.gapL, b.gapR⟩

/-- `GapSummary.combine` preserves `Represents` whenever `SL` lies to the left of `SR`. -/
theorem combine_represents {SL SR : Set ℝ} {sL sR : Option GapSummary}
    (hL : Represents SL sL) (hR : Represents SR sR)
    (hord : ∀ x ∈ SL, ∀ y ∈ SR, x ≤ y) :
    Represents (SL ∪ SR) (combine sL sR) := by
  cases sL with
  | none =>
    simp only [Represents] at hL
    simpa [combine, hL] using hR
  | some a =>
    cases sR with
    | none =>
      simp only [Represents] at hR
      simpa [combine, hR] using hL
    | some b =>
      obtain ⟨⟨haMinM, haMin⟩, ⟨haMaxM, haMax⟩, ⟨haGL, haGR, haGle, haGeq⟩, haEmp, haMaxG⟩ := hL
      obtain ⟨⟨hbMinM, hbMin⟩, ⟨hbMaxM, hbMax⟩, ⟨hbGL, hbGR, hbGle, hbGeq⟩, hbEmp, hbMaxG⟩ := hR
      have hab : a.maxVal ≤ b.minVal := hord a.maxVal haMaxM b.minVal hbMinM
      have hminU : a.minVal ∈ SL ∪ SR ∧ ∀ x ∈ SL ∪ SR, a.minVal ≤ x := by
        refine ⟨Or.inl haMinM, fun x hx => ?_⟩
        rcases hx with hxL | hxR
        · exact haMin x hxL
        · exact le_trans (haMin a.maxVal haMaxM) (hord a.maxVal haMaxM x hxR)
      have hmaxU : b.maxVal ∈ SL ∪ SR ∧ ∀ x ∈ SL ∪ SR, x ≤ b.maxVal := by
        refine ⟨Or.inr hbMaxM, fun x hx => ?_⟩
        rcases hx with hxL | hxR
        · exact le_trans (hord x hxL b.minVal hbMinM) (hbMax b.minVal hbMinM)
        · exact hbMax x hxR
      have hbound : ∀ u v : ℝ, a.minVal ≤ u → v ≤ b.maxVal →
          (∀ x ∈ SL ∪ SR, ¬(u < x ∧ x < v)) →
          v - u ≤ max a.maxGap (max (b.minVal - a.maxVal) b.maxGap) := by
        intro u v hu hv hemp
        by_cases h1 : v ≤ a.maxVal
        · exact le_trans (haMaxG u v hu h1 (fun x hx => hemp x (Or.inl hx))) (le_max_left _ _)
        · by_cases h2 : b.minVal ≤ u
          · exact le_trans (hbMaxG u v h2 hv (fun x hx => hemp x (Or.inr hx)))
              (le_trans (le_max_right _ _) (le_max_right _ _))
          · push Not at h1 h2
            have hu' : a.maxVal ≤ u := by
              by_contra hlt; push Not at hlt
              exact hemp a.maxVal (Or.inl haMaxM) ⟨hlt, h1⟩
            have hv' : v ≤ b.minVal := by
              by_contra hlt; push Not at hlt
              exact hemp b.minVal (Or.inr hbMinM) ⟨h2, hlt⟩
            exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
      unfold combine; dsimp only
      split_ifs with h1 h2
      · refine ⟨hminU, hmaxU, ⟨Or.inl haGL, Or.inl haGR, haGle, haGeq⟩, ?_, ?_⟩
        · intro x hx ⟨hxl, hxr⟩
          rcases hx with hxL | hxR
          · exact haEmp x hxL ⟨hxl, hxr⟩
          · have := haMax a.gapR haGR; have := hbMin x hxR; linarith
        · intro u v hu hv hemp
          have := hbound u v hu hv hemp
          have hle : max a.maxGap (max (b.minVal - a.maxVal) b.maxGap) ≤ a.maxGap :=
            max_le le_rfl (max_le h1.1 h1.2)
          linarith
      · refine ⟨hminU, hmaxU, ⟨Or.inl haMaxM, Or.inr hbMinM, hab, rfl⟩, ?_, ?_⟩
        · intro x hx ⟨hxl, hxr⟩
          rcases hx with hxL | hxR
          · have := haMax x hxL; linarith
          · have := hbMin x hxR; linarith
        · intro u v hu hv hemp
          have := hbound u v hu hv hemp
          have haLt : a.maxGap ≤ b.minVal - a.maxVal := by
            by_contra hgt; push Not at hgt
            exact h1 ⟨le_of_lt hgt, le_trans h2 (le_of_lt hgt)⟩
          have hle : max a.maxGap (max (b.minVal - a.maxVal) b.maxGap) ≤ b.minVal - a.maxVal :=
            max_le haLt (max_le le_rfl h2)
          linarith
      · refine ⟨hminU, hmaxU, ⟨Or.inr hbGL, Or.inr hbGR, hbGle, hbGeq⟩, ?_, ?_⟩
        · intro x hx ⟨hxl, hxr⟩
          rcases hx with hxL | hxR
          · have := haMax x hxL; have := hbMin b.gapL hbGL; linarith
          · exact hbEmp x hxR ⟨hxl, hxr⟩
        · intro u v hu hv hemp
          have := hbound u v hu hv hemp
          have hbrLt : b.minVal - a.maxVal ≤ b.maxGap := le_of_not_ge h2
          have haLt : a.maxGap ≤ b.maxGap := by
            by_contra hgt; push Not at hgt
            exact h1 ⟨le_trans hbrLt (le_of_lt hgt), le_of_lt hgt⟩
          have hle : max a.maxGap (max (b.minVal - a.maxVal) b.maxGap) ≤ b.maxGap :=
            max_le haLt (max_le hbrLt le_rfl)
          linarith

/-- `maxGap` in a represented summary is nonnegative. -/
theorem maxGap_nonneg {S : Set ℝ} {g : GapSummary} (h : Represents S (some g)) :
    0 ≤ g.maxGap := by
  obtain ⟨_, _, ⟨_, _, hle, heq⟩, _, _⟩ := h; linarith

/-- `minVal ≤ maxVal` in a represented summary. -/
theorem minVal_le_maxVal {S : Set ℝ} {g : GapSummary} (h : Represents S (some g)) :
    g.minVal ≤ g.maxVal := h.1.2 g.maxVal h.2.1.1

/-- `combine` `maxGap` equals the maximum of left, bridge, and right gaps. -/
theorem combine_maxGap_eq (a b : GapSummary) :
    ∃ g : GapSummary, combine (some a) (some b) = some g ∧
      g.minVal = a.minVal ∧ g.maxVal = b.maxVal ∧
      g.maxGap = max a.maxGap (max (b.minVal - a.maxVal) b.maxGap) := by
  unfold combine; dsimp only
  split_ifs with h1 h2
  · refine ⟨⟨a.minVal, b.maxVal, a.maxGap, a.gapL, a.gapR⟩, rfl, rfl, rfl, ?_⟩
    symm; exact max_eq_left (max_le h1.1 h1.2)
  · refine ⟨⟨a.minVal, b.maxVal, b.minVal - a.maxVal, a.maxVal, b.minVal⟩, rfl, rfl, rfl, ?_⟩
    have haLt : a.maxGap ≤ b.minVal - a.maxVal := by
      by_contra hgt; push Not at hgt; exact h1 ⟨le_of_lt hgt, le_trans h2 (le_of_lt hgt)⟩
    rw [max_eq_left h2, max_eq_right haLt]
  · refine ⟨⟨a.minVal, b.maxVal, b.maxGap, b.gapL, b.gapR⟩, rfl, rfl, rfl, ?_⟩
    have hbr : b.minVal - a.maxVal ≤ b.maxGap := le_of_not_ge h2
    have haLt : a.maxGap ≤ b.maxGap := by
      by_contra hgt; push Not at hgt; exact h1 ⟨le_trans hbr (le_of_lt hgt), le_of_lt hgt⟩
    rw [max_eq_right hbr, max_eq_right haLt]

@[simp] theorem represents_none_iff {S : Set ℝ} : Represents S none ↔ S = ∅ := Iff.rfl

/-- Characterization of `Represents` for `some g`. -/
theorem represents_some_iff {S : Set ℝ} {g : GapSummary} :
    Represents S (some g) ↔
      (g.minVal ∈ S ∧ ∀ x ∈ S, g.minVal ≤ x) ∧
      (g.maxVal ∈ S ∧ ∀ x ∈ S, x ≤ g.maxVal) ∧
      (g.gapL ∈ S ∧ g.gapR ∈ S ∧ g.gapL ≤ g.gapR ∧ g.gapR - g.gapL = g.maxGap) ∧
      (∀ x ∈ S, ¬(g.gapL < x ∧ x < g.gapR)) ∧
      (∀ u v : ℝ, g.minVal ≤ u → v ≤ g.maxVal →
        (∀ x ∈ S, ¬(u < x ∧ x < v)) → v - u ≤ g.maxGap) := Iff.rfl

@[simp] theorem combine_none_left (s : Option GapSummary) : combine none s = s := rfl

@[simp] theorem combine_none_right (s : Option GapSummary) : combine s none = s := by
  cases s <;> rfl

@[simp] theorem singleton_minVal (x : ℝ) : (singleton x).minVal = x := rfl
@[simp] theorem singleton_maxVal (x : ℝ) : (singleton x).maxVal = x := rfl
@[simp] theorem singleton_maxGap (x : ℝ) : (singleton x).maxGap = 0 := rfl
@[simp] theorem singleton_gapL (x : ℝ) : (singleton x).gapL = x := rfl
@[simp] theorem singleton_gapR (x : ℝ) : (singleton x).gapR = x := rfl

end GapSummary

/-! ### Static-skeleton binary segment tree (`GapNode`) -/

/-- Binary segment tree node over a contiguous range `[lo, hi]` of a sorted `x`-array. -/
inductive GapNode
  /-- Leaf storing index `idx`, coordinate value `val`, and activation flag `active`. -/
  | leaf (idx : ℕ) (val : ℝ) (active : Bool)
  /-- Internal node covering `[lo, hi]` with split `mid`, cached summary, and children. -/
  | node (lo mid hi : ℕ) (summary : Option GapSummary) (left right : GapNode)

namespace GapNode

/-- Summary of a `GapNode`. -/
@[expose] noncomputable def summary : GapNode → Option GapSummary
  | .leaf _ val active => if active then some (GapSummary.singleton val) else none
  | .node _ _ _ s _ _ => s

/-- Leftmost index covered by a `GapNode`. -/
@[expose] def loIdx : GapNode → ℕ
  | .leaf i _ _ => i
  | .node lo _ _ _ _ _ => lo

/-- Rightmost index covered by a `GapNode`. -/
@[expose] def hiIdx : GapNode → ℕ
  | .leaf i _ _ => i
  | .node _ _ hi _ _ _ => hi

/-- Height of a `GapNode` (`0` for a leaf). -/
@[expose] def height : GapNode → ℕ
  | .leaf _ _ _ => 0
  | .node _ _ _ _ l r => 1 + max l.height r.height

/-- Number of tree nodes in a `GapNode`. -/
def numNodes : GapNode → ℕ
  | .leaf _ _ _ => 1
  | .node _ _ _ _ l r => 1 + l.numNodes + r.numNodes

/-- Concrete word space of a `GapNode`: `10` words per node. -/
def wordSpace (t : GapNode) : ℕ := 10 * t.numNodes

/-- Set of active coordinates in index range `[a, b]`. -/
@[expose] def activeSet (xs : Array ℝ) (active : ℕ → Bool) (a b : ℕ) : Set ℝ :=
  {x | ∃ (i : ℕ) (hi : i < xs.size), a ≤ i ∧ i ≤ b ∧ active i = true ∧ xs[i]'hi = x}

/-- Structural well-formedness of a `GapNode` over sorted `xs` and activation map `active`. -/
@[expose] def WF (xs : Array ℝ) (active : ℕ → Bool) (lo hi : ℕ) : GapNode → Prop
  | .leaf idx val act =>
      lo = idx ∧ hi = idx ∧ ∃ h : idx < xs.size, xs[idx]'h = val ∧ act = active idx
  | .node lo' mid hi' s l r =>
      lo' = lo ∧ hi' = hi ∧ lo < hi ∧ mid = (lo + hi) / 2 ∧
      l.WF xs active lo mid ∧ r.WF xs active (mid + 1) hi ∧
      s = GapSummary.combine l.summary r.summary

/-- Well-formedness implies `loIdx = lo`, `hiIdx = hi`, and `lo ≤ hi`. -/
theorem wf_bounds {xs : Array ℝ} {active : ℕ → Bool} {lo hi : ℕ} {t : GapNode}
    (hwf : t.WF xs active lo hi) : t.loIdx = lo ∧ t.hiIdx = hi ∧ lo ≤ hi := by
  cases t with
  | leaf idx val act => obtain ⟨rfl, rfl, _⟩ := hwf; exact ⟨rfl, rfl, le_rfl⟩
  | node lo' mid hi' s l r => obtain ⟨rfl, rfl, hlt, _⟩ := hwf; exact ⟨rfl, rfl, le_of_lt hlt⟩

/-- Splitting `activeSet` at midpoint `(lo + hi) / 2`. -/
theorem activeSet_union_split (xs : Array ℝ) (active : ℕ → Bool) (lo hi : ℕ) :
    activeSet xs active lo hi =
      activeSet xs active lo ((lo + hi) / 2) ∪ activeSet xs active ((lo + hi) / 2 + 1) hi := by
  ext x; simp only [activeSet, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi', h1, h2, ha, hx⟩
    by_cases hm : i ≤ (lo + hi) / 2
    · exact Or.inl ⟨i, hi', h1, hm, ha, hx⟩
    · exact Or.inr ⟨i, hi', by omega, h2, ha, hx⟩
  · rintro (⟨i, hi', h1, h2, ha, hx⟩ | ⟨i, hi', h1, h2, ha, hx⟩)
    · exact ⟨i, hi', h1, by omega, ha, hx⟩
    · exact ⟨i, hi', by omega, h2, ha, hx⟩

/-- Every well-formed node's `summary` accurately represents its `activeSet`. -/
theorem summary_represents {xs : Array ℝ}
    (hsort : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j])
    {active : ℕ → Bool} {lo hi : ℕ} {t : GapNode}
    (hwf : t.WF xs active lo hi) :
    GapSummary.Represents (activeSet xs active lo hi) t.summary := by
  induction t generalizing lo hi with
  | leaf idx val act =>
    obtain ⟨hlo, hhi, hlt, hval, hactEq⟩ := hwf
    subst hlo; subst hhi; subst hactEq
    cases hact : active hi with
    | false =>
      simp only [summary, Bool.false_eq_true, ↓reduceIte, GapSummary.Represents]
      ext x; simp only [activeSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, _, h1, h2, ha, _⟩
      have : i = hi := by omega
      subst this; simp [hact] at ha
    | true =>
      simp only [summary, ↓reduceIte]
      have hset : activeSet xs active hi hi = {val} := by
        ext x; simp only [activeSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, hi', h1, h2, _, rfl⟩
          have : i = hi := by omega
          subst this; exact hval
        · rintro rfl; exact ⟨hi, hlt, le_rfl, le_rfl, hact, hval⟩
      rw [hset]; exact GapSummary.represents_singleton val
  | node lo' mid hi' s l r ihL ihR =>
    obtain ⟨rfl, rfl, hlt, rfl, hwfL, hwfR, rfl⟩ := hwf
    have hL := ihL hwfL
    have hR := ihR hwfR
    have hord : ∀ x ∈ activeSet xs active lo' ((lo' + hi') / 2),
        ∀ y ∈ activeSet xs active ((lo' + hi') / 2 + 1) hi', x ≤ y := by
      rintro x ⟨i, hi, _, h2, _, rfl⟩ y ⟨j, hj, h3, _, _, rfl⟩
      exact hsort i j hi hj (by omega)
    rw [activeSet_union_split xs active lo' hi']; exact GapSummary.combine_represents hL hR hord

/-- Build an initially-empty (all inactive) `GapNode` over `[lo, hi]` in `O(hi - lo + 1)` time. -/
noncomputable def buildEmpty (xs : Array ℝ) (lo hi : ℕ) (hhi : hi < xs.size) :
    TimeSpaceM GapNode :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    do
      TimeSpaceM.step 1 10
      let l ← buildEmpty xs lo mid (by omega)
      let r ← TimeSpaceM.withSpace l.wordSpace (buildEmpty xs (mid + 1) hi hhi)
      return .node lo mid hi none l r
  else
    ⟨.leaf hi (xs[hi]'hhi) false, 1, 10⟩
termination_by hi - lo

/-- `buildEmpty` always has `summary = none`. -/
theorem buildEmpty_summary_none (xs : Array ℝ) (lo hi : ℕ) (hhi : hi < xs.size) :
    (buildEmpty xs lo hi hhi).ret.summary = none := by
  rw [buildEmpty]; by_cases hlt : lo < hi
  · simp [hlt, summary]
  · simp [hlt, summary]

/-- `buildEmpty` produces a well-formed all-inactive tree. -/
theorem buildEmpty_wf (xs : Array ℝ) (lo hi : ℕ) (hle : lo ≤ hi) (hhi : hi < xs.size) :
    (buildEmpty xs lo hi hhi).ret.WF xs (fun _ => false) lo hi := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    rw [buildEmpty]; subst hd
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
      TimeSpaceM.ret_withSpace, WF]
      have ihL := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) (by omega) (by omega) rfl
      have ihR := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi
        (by omega) hhi rfl
      have hsL := buildEmpty_summary_none xs lo ((lo + hi) / 2) (by omega)
      have hsR := buildEmpty_summary_none xs ((lo + hi) / 2 + 1) hi hhi
      exact ⟨trivial, trivial, trivial, trivial, ihL, ihR, by rw [hsL, hsR]; rfl⟩
    · have heq : lo = hi := by omega
      subst heq
      simp only [hlt, ↓reduceDIte, WF]
      exact ⟨trivial, trivial, hhi, trivial, trivial⟩

/-- Height bound for `buildEmpty`: `≤ Nat.clog 2 (hi - lo + 1)`. -/
theorem buildEmpty_height (xs : Array ℝ) (lo hi : ℕ) (hhi : hi < xs.size) :
    (buildEmpty xs lo hi hhi).ret.height ≤ Nat.clog 2 (hi - lo + 1) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    rw [buildEmpty]; subst hd
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
      TimeSpaceM.ret_withSpace, height]
      have ihL := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) (by omega) rfl
      have ihR := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi hhi rfl
      have hcL : Nat.clog 2 ((lo + hi) / 2 - lo + 1) ≤ Nat.clog 2 (hi - lo + 1) - 1 :=
        le_trans (Nat.clog_monotone 2 (by omega)) (Cslib.Algorithms.Lean.TimeM.clog2_half_le _)
      have hcR : Nat.clog 2 (hi - ((lo + hi) / 2 + 1) + 1) ≤ Nat.clog 2 (hi - lo + 1) - 1 :=
        le_trans (Nat.clog_monotone 2 (by omega)) (Cslib.Algorithms.Lean.TimeM.clog2_half_le _)
      have hpos : 1 ≤ Nat.clog 2 (hi - lo + 1) := by
        have h1 : Nat.clog 2 2 ≤ Nat.clog 2 (hi - lo + 1) := Nat.clog_monotone 2 (by omega)
        have h2 : Nat.clog 2 2 = 1 := by decide
        omega
      omega
    · simp [hlt, height]

private theorem buildEmpty_numNodes_aux (xs : Array ℝ) (lo hi : ℕ) (hhi : hi < xs.size) :
    (buildEmpty xs lo hi hhi).ret.numNodes ≤ 2 * (hi - lo + 1) - 1 := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    rw [buildEmpty]; subst hd
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
      TimeSpaceM.ret_withSpace, numNodes]
      have ihL := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) (by omega) rfl
      have ihR := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi hhi rfl
      omega
    · simp only [hlt, ↓reduceDIte, numNodes]; omega

/-- Node count of `buildEmpty`: `≤ 2 * (hi - lo + 1)`. -/
theorem buildEmpty_numNodes (xs : Array ℝ) (lo hi : ℕ) (hhi : hi < xs.size) :
    (buildEmpty xs lo hi hhi).ret.numNodes ≤ 2 * (hi - lo + 1) := by
  have := buildEmpty_numNodes_aux xs lo hi hhi; omega

/-- Word space of `buildEmpty`: `≤ 20 * (hi - lo + 1)`. -/
theorem buildEmpty_wordSpace (xs : Array ℝ) (lo hi : ℕ) (hhi : hi < xs.size) :
    (buildEmpty xs lo hi hhi).ret.wordSpace ≤ 20 * (hi - lo + 1) := by
  have := buildEmpty_numNodes xs lo hi hhi; simp only [wordSpace]; omega

private theorem buildEmpty_time_aux (xs : Array ℝ) (lo hi : ℕ) (hhi : hi < xs.size) :
    (buildEmpty xs lo hi hhi).time ≤ 2 * (hi - lo + 1) - 1 := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    rw [buildEmpty]; subst hd
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, TimeSpaceM.time_bind,
      TimeSpaceM.time_pure, TimeSpaceM.time_step, TimeSpaceM.ret_withSpace,
      TimeSpaceM.time_withSpace]
      have ihL := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) (by omega) rfl
      have ihR := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi hhi rfl
      omega
    · simp only [hlt, ↓reduceDIte]; omega

/-- Time of `buildEmpty`: `≤ 2 * (hi - lo + 1)`. -/
theorem buildEmpty_time (xs : Array ℝ) (lo hi : ℕ) (hhi : hi < xs.size) :
    (buildEmpty xs lo hi hhi).time ≤ 2 * (hi - lo + 1) := by
  have := buildEmpty_time_aux xs lo hi hhi; omega

/-- Peak working space of `buildEmpty`: `≤ ret.wordSpace`. -/
theorem buildEmpty_space (xs : Array ℝ) (lo hi : ℕ) (hhi : hi < xs.size) :
    (buildEmpty xs lo hi hhi).space ≤ (buildEmpty xs lo hi hhi).ret.wordSpace := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    rw [buildEmpty]; subst hd
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte, TimeSpaceM.ret_bind, TimeSpaceM.space_bind, TimeSpaceM.ret_pure,
      TimeSpaceM.space_pure, TimeSpaceM.space_step, TimeSpaceM.ret_withSpace,
      TimeSpaceM.space_withSpace, wordSpace, numNodes]
      have ihL := ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) (by omega) rfl
      have ihR := ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi hhi rfl
      simp only [wordSpace] at ihL ihR
      omega
    · simp [hlt, wordSpace, numNodes]

/-! ### `O(log n)` leaf activation -/

/-- Activate leaf at index `idx` and refresh summaries on the root-to-leaf path. -/
noncomputable def activate : GapNode → ℕ → TimeSpaceM GapNode
  | .leaf i val act, idx =>
      ⟨.leaf i val (if i = idx then true else act), 1, 10⟩
  | .node lo mid hi _ l r, idx =>
      if idx ≤ mid then do
        TimeSpaceM.step 1 10
        let l' ← activate l idx
        return .node lo mid hi (GapSummary.combine l'.summary r.summary) l' r
      else do
        TimeSpaceM.step 1 10
        let r' ← activate r idx
        return .node lo mid hi (GapSummary.combine l.summary r'.summary) l r'

/-- `activate` preserves `WF` with `active` updated to `true` at `idx`. -/
theorem activate_wf {xs : Array ℝ} {active : ℕ → Bool} {lo hi : ℕ} {t : GapNode}
    (hwf : t.WF xs active lo hi) (idx : ℕ) :
    (activate t idx).ret.WF xs (fun i => if i = idx then true else active i) lo hi := by
  induction t generalizing lo hi with
  | leaf i val act =>
    obtain ⟨hlo, hhi, hlt, hval, hactEq⟩ := hwf
    subst hlo; subst hhi; subst hactEq
    simp only [activate, WF]
    exact ⟨trivial, trivial, hlt, hval, trivial⟩
  | node lo' mid hi' s l r ihL ihR =>
    obtain ⟨rfl, rfl, hlt, rfl, hwfL, hwfR, _⟩ := hwf
    have hUnch : ∀ {a b : ℕ} {u : GapNode}, u.WF xs active a b →
        (idx < a ∨ b < idx) → u.WF xs (fun i => if i = idx then true else active i) a b := by
      intro a b u hu hout
      induction u generalizing a b with
      | leaf i v act =>
        obtain ⟨ha, hb, hl, hv, hact⟩ := hu
        subst ha; subst hb; subst hact
        exact ⟨rfl, rfl, hl, hv, by simp [show b ≠ idx by omega]⟩
      | node lo'' m'' hi'' s'' l'' r'' iL iR =>
        obtain ⟨rfl, rfl, hl, rfl, hL, hR, hs⟩ := hu
        exact ⟨rfl, rfl, hl, rfl, iL hL (by omega), iR hR (by omega), hs⟩
    unfold activate
    by_cases hle : idx ≤ (lo' + hi') / 2
    · simp only [hle, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, WF]
      exact ⟨trivial, trivial, hlt, trivial, ihL hwfL, hUnch hwfR (by omega), trivial⟩
    · simp only [hle, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure, WF]
      exact ⟨trivial, trivial, hlt, trivial, hUnch hwfL (by omega), ihR hwfR, trivial⟩

/-- `activate` preserves tree height. -/
theorem activate_height (t : GapNode) (idx : ℕ) : (activate t idx).ret.height = t.height := by
  induction t with
  | leaf => simp [activate, height]
  | node lo mid hi _ l r ihL ihR =>
    unfold activate; split_ifs <;>
      simp [height, ihL, ihR]

/-- `activate` preserves node count. -/
theorem activate_numNodes (t : GapNode) (idx : ℕ) :
    (activate t idx).ret.numNodes = t.numNodes := by
  induction t with
  | leaf => simp [activate, numNodes]
  | node lo mid hi _ l r ihL ihR =>
    unfold activate; split_ifs <;>
      simp [numNodes, ihL, ihR]

/-- `activate` preserves word space. -/
theorem activate_wordSpace (t : GapNode) (idx : ℕ) :
    (activate t idx).ret.wordSpace = t.wordSpace := by
  simp [wordSpace, activate_numNodes]

/-- Time of `activate`: `≤ t.height + 1`. -/
theorem activate_time (t : GapNode) (idx : ℕ) : (activate t idx).time ≤ t.height + 1 := by
  induction t with
  | leaf => simp [activate, height]
  | node lo mid hi _ l r ihL ihR =>
    unfold activate; split_ifs <;> (
      simp only [TimeSpaceM.time_bind,
        TimeSpaceM.time_pure, TimeSpaceM.time_step, height]
      omega)

/-- Extra space of `activate`: `≤ 10`. -/
theorem activate_space (t : GapNode) (idx : ℕ) : (activate t idx).space ≤ 10 := by
  induction t with
  | leaf => simp [activate]
  | node lo mid hi _ l r ihL ihR =>
    unfold activate; split_ifs <;> (
      simp only [TimeSpaceM.space_bind,
        TimeSpaceM.space_pure, TimeSpaceM.space_step]
      omega)

/-! ### Canonical `O(log n)` range decomposition (`collectRange`) -/

/-- Semantic partition invariant: `nodes` is a strictly increasing list of well-formed subtrees
whose index intervals partition `[a, b]`. -/
@[expose] def Covers (xs : Array ℝ) (active : ℕ → Bool) (nodes : List GapNode) (a b : ℕ) : Prop :=
  (∀ nd ∈ nodes, nd.WF xs active nd.loIdx nd.hiIdx) ∧
  (∀ i, (a ≤ i ∧ i ≤ b) ↔ ∃ nd ∈ nodes, nd.loIdx ≤ i ∧ i ≤ nd.hiIdx) ∧
  List.Pairwise (fun nd1 nd2 => nd1.hiIdx < nd2.loIdx) nodes

/-- Collect canonical full subtrees covering `[t.loIdx, min t.hiIdx b]` in left-to-right order. -/
def collectPrefix : GapNode → ℕ → TimeSpaceM (List GapNode)
  | t@(.leaf i _ _), b => if i ≤ b then ⟨[t], 1, 1⟩ else ⟨[], 1, 1⟩
  | t@(.node lo mid hi _ l r), b =>
      if hi ≤ b then ⟨[t], 1, 1⟩
      else if b < lo then ⟨[], 1, 1⟩
      else if b ≤ mid then do TimeSpaceM.step 1 1; collectPrefix l b
      else do
        TimeSpaceM.step 1 1
        let rest ← collectPrefix r b
        return l :: rest

/-- Collect canonical full subtrees covering `[max t.loIdx a, t.hiIdx]` prepended to `acc`. -/
def collectSuffixAcc : GapNode → ℕ → List GapNode → TimeSpaceM (List GapNode)
  | t@(.leaf i _ _), a, acc => if a ≤ i then ⟨t :: acc, 1, 1⟩ else ⟨acc, 1, 1⟩
  | t@(.node lo mid hi _ l r), a, acc =>
      if a ≤ lo then ⟨t :: acc, 1, 1⟩
      else if hi < a then ⟨acc, 1, 1⟩
      else if mid < a then do TimeSpaceM.step 1 1; collectSuffixAcc r a acc
      else do TimeSpaceM.step 1 1; collectSuffixAcc l a (r :: acc)

/-- Collect canonical full subtrees covering `[max t.loIdx a, min t.hiIdx b]` in left-to-right
order in `O(height)` time. -/
def collectRange : GapNode → ℕ → ℕ → TimeSpaceM (List GapNode)
  | t@(.leaf i _ _), a, b => if a ≤ i ∧ i ≤ b then ⟨[t], 1, 1⟩ else ⟨[], 1, 1⟩
  | t@(.node lo mid hi _ l r), a, b =>
      if b < a ∨ b < lo ∨ hi < a then ⟨[], 1, 1⟩
      else if a ≤ lo ∧ hi ≤ b then ⟨[t], 1, 1⟩
      else if b ≤ mid then do TimeSpaceM.step 1 1; collectRange l a b
      else if mid < a then do TimeSpaceM.step 1 1; collectRange r a b
      else do
        TimeSpaceM.step 1 1
        let rList ← collectPrefix r b
        collectSuffixAcc l a rList

private theorem collectPrefix_spec {xs : Array ℝ} {active : ℕ → Bool} {lo hi : ℕ} {t : GapNode}
    (hwf : t.WF xs active lo hi) (b : ℕ) (hlo : lo ≤ b) :
    Covers xs active (collectPrefix t b).ret lo (min hi b) ∧
    (collectPrefix t b).ret.length ≤ t.height + 1 ∧
    (collectPrefix t b).time ≤ t.height + 1 ∧
    (collectPrefix t b).space ≤ 1 ∧
    ∀ nd ∈ (collectPrefix t b).ret, nd.height ≤ t.height := by
  induction t generalizing lo hi with
  | leaf i val act =>
    obtain ⟨hloE, hhiE, hlt, hval, hact⟩ := hwf
    subst hloE; subst hhiE; subst hact
    unfold collectPrefix
    simp only [hlo, ↓reduceIte, Covers, List.mem_singleton, List.pairwise_singleton,
      List.length_singleton, height, exists_eq_left, forall_eq, loIdx, hiIdx]
    refine ⟨⟨⟨rfl, rfl, hlt, hval, rfl⟩, fun k => ⟨by omega, by omega⟩, trivial⟩,
      le_rfl, le_rfl, le_rfl, le_rfl⟩
  | node lo' mid hi' s l r ihL ihR =>
    obtain ⟨rfl, rfl, hlt, rfl, hwfL, hwfR, hs⟩ := hwf
    have hLbd := wf_bounds hwfL
    unfold collectPrefix
    by_cases h1 : hi' ≤ b
    · simp only [h1, ↓reduceIte, Covers, List.mem_singleton, List.pairwise_singleton,
        List.length_singleton, height, exists_eq_left, forall_eq, loIdx, hiIdx]
      refine ⟨⟨⟨rfl, rfl, hlt, rfl, hwfL, hwfR, hs⟩, fun k => ⟨by omega, by omega⟩, trivial⟩,
        by omega, by omega, le_rfl, le_rfl⟩
    · have h2 : ¬b < lo' := by omega
      simp only [h1, h2, ↓reduceIte]
      by_cases h3 : b ≤ (lo' + hi') / 2
      · simp only [h3, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
        TimeSpaceM.time_step, TimeSpaceM.space_step, height]
        obtain ⟨hcov, hlen, htime, hsp, hh⟩ := ihL hwfL hlo
        have hmin : min hi' b = min ((lo' + hi') / 2) b := by omega
        rw [hmin]
        refine ⟨hcov, by omega, by omega, by omega, fun nd hnd => by have := hh nd hnd; omega⟩
      · simp only [h3, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
        TimeSpaceM.ret_pure, TimeSpaceM.time_pure, TimeSpaceM.space_pure,
        TimeSpaceM.time_step, TimeSpaceM.space_step, height]
        obtain ⟨⟨hRwf, hRcov, hRpw⟩, hRlen, hRtime, hRsp, hRh⟩ := ihR hwfR (by omega)
        refine ⟨⟨?_, ?_, ?_⟩, by simp; omega, by omega, by omega, ?_⟩
        · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | hndR
          · rwa [hLbd.1, hLbd.2.1]
          · exact hRwf nd hndR
        · intro k
          simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, ← hRcov k,
            hLbd.1, hLbd.2.1]
          exact ⟨by omega, by omega⟩
        · rw [List.pairwise_cons]; refine ⟨fun nd hnd => ?_, hRpw⟩
          have hnbd := wf_bounds (hRwf nd hnd)
          have hmem : (lo' + hi') / 2 + 1 ≤ nd.loIdx ∧ nd.loIdx ≤ min hi' b :=
            (hRcov nd.loIdx).mpr ⟨nd, hnd, le_rfl, hnbd.2.2⟩
          omega
        · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | hndR
          · omega
          · have := hRh nd hndR; omega

private theorem collectSuffixAcc_spec {xs : Array ℝ} {active : ℕ → Bool}
    {lo hi hiEnd : ℕ} {t : GapNode} (hwf : t.WF xs active lo hi) (a : ℕ) (ha : a ≤ hi)
    {acc : List GapNode}
    (hacc : (acc = [] ∧ hiEnd = hi) ∨ (hi < hiEnd ∧ Covers xs active acc (hi + 1) hiEnd)) :
    Covers xs active (collectSuffixAcc t a acc).ret (max lo a) hiEnd ∧
    (collectSuffixAcc t a acc).ret.length ≤ acc.length + t.height + 1 ∧
    (collectSuffixAcc t a acc).time ≤ t.height + 1 ∧
    (collectSuffixAcc t a acc).space ≤ 1 ∧
    ∀ nd ∈ (collectSuffixAcc t a acc).ret, nd ∈ acc ∨ nd.height ≤ t.height := by
  induction t generalizing lo hi acc with
  | leaf i val act =>
    obtain ⟨hloE, hhiE, hlt, hval, hact⟩ := hwf
    subst hloE; subst hhiE; subst hact
    unfold collectSuffixAcc; simp only [ha, ↓reduceIte, height]
    refine ⟨?_, by simp, le_rfl, le_rfl, fun nd hnd => by
      rcases List.mem_cons.mp hnd with rfl | hmem
      · exact Or.inr le_rfl
      · exact Or.inl hmem⟩
    rcases hacc with ⟨rfl, rfl⟩ | ⟨hhi, hAwf, hAcov, hApw⟩
    · simp only [Covers, List.mem_singleton, List.pairwise_singleton, exists_eq_left, forall_eq,
        loIdx, hiIdx]
      exact ⟨⟨rfl, rfl, hlt, hval, rfl⟩, fun k => ⟨by omega, by omega⟩, trivial⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | hmem
        · exact ⟨rfl, rfl, hlt, hval, rfl⟩
        · exact hAwf nd hmem
      · intro k
        simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, ← hAcov k]
        simp only [loIdx, hiIdx]
        exact ⟨by omega, by omega⟩
      · rw [List.pairwise_cons]; refine ⟨fun nd hnd => ?_, hApw⟩
        have hnbd := wf_bounds (hAwf nd hnd)
        have := (hAcov nd.loIdx).mpr ⟨nd, hnd, le_rfl, hnbd.2.2⟩
        simp only [hiIdx]; omega
  | node lo' mid hi' s l r ihL ihR =>
    obtain ⟨rfl, rfl, hlt, rfl, hwfL, hwfR, hs⟩ := hwf
    have hRbd := wf_bounds hwfR
    unfold collectSuffixAcc
    by_cases h1 : a ≤ lo'
    · simp only [h1, ↓reduceIte, height]
      refine ⟨?_, by simp, by omega, le_rfl, fun nd hnd => by
        rcases List.mem_cons.mp hnd with rfl | hmem
        · exact Or.inr le_rfl
        · exact Or.inl hmem⟩
      rcases hacc with ⟨rfl, rfl⟩ | ⟨hhi, hAwf, hAcov, hApw⟩
      · simp only [Covers, List.mem_singleton, List.pairwise_singleton, exists_eq_left, forall_eq,
          loIdx, hiIdx]
        exact ⟨⟨rfl, rfl, hlt, rfl, hwfL, hwfR, hs⟩, fun k => ⟨by omega, by omega⟩, trivial⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | hmem
          · exact ⟨rfl, rfl, hlt, rfl, hwfL, hwfR, hs⟩
          · exact hAwf nd hmem
        · intro k
          simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, ← hAcov k]
          simp only [loIdx, hiIdx]
          exact ⟨by omega, by omega⟩
        · rw [List.pairwise_cons]; refine ⟨fun nd hnd => ?_, hApw⟩
          have hnbd := wf_bounds (hAwf nd hnd)
          have := (hAcov nd.loIdx).mpr ⟨nd, hnd, le_rfl, hnbd.2.2⟩
          simp only [hiIdx]; omega
    · have h2 : ¬hi' < a := by omega
      simp only [h1, h2, ↓reduceIte]
      by_cases h3 : (lo' + hi') / 2 < a
      · simp only [h3, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
        TimeSpaceM.time_step, TimeSpaceM.space_step, height]
        obtain ⟨hcov, hlen, htime, hsp, hh⟩ := ihR hwfR (by omega) hacc
        have hmax : max lo' a = max ((lo' + hi') / 2 + 1) a := by omega
        refine ⟨hmax ▸ hcov, by omega, by omega, by omega, fun nd hnd => ?_⟩
        rcases hh nd hnd with hmem | hle
        · exact Or.inl hmem
        · exact Or.inr (by omega)
      · simp only [h3, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.time_bind, TimeSpaceM.space_bind,
        TimeSpaceM.time_step, TimeSpaceM.space_step, height]
        have hacc' : (r :: acc = [] ∧ hiEnd = (lo' + hi') / 2) ∨
            ((lo' + hi') / 2 < hiEnd ∧
              Covers xs active (r :: acc) ((lo' + hi') / 2 + 1) hiEnd) := by
          right
          rcases hacc with ⟨rfl, rfl⟩ | ⟨hhi, hAwf, hAcov, hApw⟩
          · refine ⟨by omega, ?_, ?_, List.pairwise_singleton _ _⟩
            · intro nd hnd; rw [List.mem_singleton] at hnd; subst hnd; rwa [hRbd.1, hRbd.2.1]
            · intro k; simp [hRbd.1, hRbd.2.1]
          · refine ⟨by omega, ?_, ?_, ?_⟩
            · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | hmem
              · rwa [hRbd.1, hRbd.2.1]
              · exact hAwf nd hmem
            · intro k
              simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, ← hAcov k,
                hRbd.1, hRbd.2.1]
              exact ⟨by omega, by omega⟩
            · rw [List.pairwise_cons]; refine ⟨fun nd hnd => ?_, hApw⟩
              have hnbd := wf_bounds (hAwf nd hnd)
              have := (hAcov nd.loIdx).mpr ⟨nd, hnd, le_rfl, hnbd.2.2⟩
              omega
        obtain ⟨hcov, hlen, htime, hsp, hh⟩ := ihL hwfL (by omega) hacc'
        have hlen' :
            (collectSuffixAcc l a (r :: acc)).ret.length ≤ acc.length + 1 + l.height + 1 := by
          simpa using hlen
        refine ⟨hcov, by omega, by omega, by omega, fun nd hnd => ?_⟩
        rcases hh nd hnd with hmem | hle
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact Or.inr (by omega)
          · exact Or.inl hmem'
        · exact Or.inr (by omega)

/-- Correctness, length, height, time, and space bounds for `collectRange`. -/
theorem collectRange_spec {xs : Array ℝ} {active : ℕ → Bool} {lo hi : ℕ} {t : GapNode}
    (hwf : t.WF xs active lo hi) (a b : ℕ) :
    (a ≤ b → a ≤ hi → lo ≤ b → Covers xs active (collectRange t a b).ret (max lo a) (min hi b)) ∧
    ((b < a ∨ hi < a ∨ b < lo) → (collectRange t a b).ret = []) ∧
    (collectRange t a b).ret.length ≤ 2 * t.height + 2 ∧
    (collectRange t a b).time ≤ 2 * t.height + 3 ∧
    (collectRange t a b).space ≤ 1 ∧
    ∀ nd ∈ (collectRange t a b).ret, nd.height ≤ t.height := by
  induction t generalizing lo hi with
  | leaf i val act =>
    obtain ⟨hloE, hhiE, hlt, hval, hact⟩ := hwf
    subst hloE; subst hhiE; subst hact
    unfold collectRange; split_ifs with hcond
    · refine ⟨fun _ _ _ => ?_, fun h => by omega, by simp [height], by simp [height], le_rfl,
        fun nd hnd => by rw [List.mem_singleton] at hnd; subst hnd; exact le_rfl⟩
      simp only [Covers, List.mem_singleton, List.pairwise_singleton, exists_eq_left, forall_eq,
        loIdx, hiIdx]
      exact ⟨⟨rfl, rfl, hlt, hval, rfl⟩, fun k => ⟨by omega, by omega⟩, trivial⟩
    · refine ⟨fun h1 h2 h3 => by omega, fun _ => rfl, by simp [height], by simp [height], le_rfl,
        fun _ h => absurd h (List.not_mem_nil)⟩
  | node lo' mid hi' s l r ihL ihR =>
    obtain ⟨rfl, rfl, hlt, rfl, hwfL, hwfR, hs⟩ := hwf
    unfold collectRange
    by_cases hOut : b < a ∨ b < lo' ∨ hi' < a
    · simp only [hOut, ↓reduceIte, height]
      exact ⟨fun h1 h2 h3 => by omega, fun _ => trivial, by simp, by omega, le_rfl,
        fun _ h => absurd h (List.not_mem_nil)⟩
    · simp only [hOut, ↓reduceIte]
      by_cases hFull : a ≤ lo' ∧ hi' ≤ b
      · simp only [hFull.1, hFull.2, and_self, ↓reduceIte, height]
        refine ⟨fun _ _ _ => ?_, fun h => by omega, by simp, by omega, le_rfl,
          fun nd hnd => by rw [List.mem_singleton] at hnd; subst hnd; exact le_rfl⟩
        simp only [Covers, List.mem_singleton, List.pairwise_singleton, exists_eq_left, forall_eq,
          loIdx, hiIdx]
        exact ⟨⟨rfl, rfl, hlt, rfl, hwfL, hwfR, hs⟩, fun k => ⟨by omega, by omega⟩, trivial⟩
      · simp only [hFull, ↓reduceIte]
        by_cases hLeft : b ≤ (lo' + hi') / 2
        · simp only [hLeft, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.time_bind,
          TimeSpaceM.space_bind, TimeSpaceM.time_step, TimeSpaceM.space_step,
          height]
          obtain ⟨hc, _, hl, ht, hsp, hh⟩ := ihL hwfL
          have hmin : min hi' b = min ((lo' + hi') / 2) b := by omega
          refine ⟨fun h1 h2 h3 => by rw [hmin]; exact hc h1 (by omega) h3,
            fun h => by omega, by omega, by omega, by omega,
            fun nd hnd => by have := hh nd hnd; omega⟩
        · simp only [hLeft, ↓reduceIte]
          by_cases hRight : (lo' + hi') / 2 < a
          · simp only [hRight, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.time_bind,
            TimeSpaceM.space_bind, TimeSpaceM.time_step, TimeSpaceM.space_step,
            height]
            obtain ⟨hc, _, hl, ht, hsp, hh⟩ := ihR hwfR
            have hmax : max lo' a = max ((lo' + hi') / 2 + 1) a := by omega
            refine ⟨fun h1 h2 h3 => by rw [hmax]; exact hc h1 h2 (by omega),
              fun h => by omega, by omega, by omega, by omega,
              fun nd hnd => by have := hh nd hnd; omega⟩
          · simp only [hRight, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.time_bind,
            TimeSpaceM.space_bind, TimeSpaceM.time_step, TimeSpaceM.space_step,
            height]
            obtain ⟨hRcov, hRlen, hRtime, hRsp, hRh⟩ := collectPrefix_spec hwfR b (by omega)
            have hacc : ((collectPrefix r b).ret = [] ∧ min hi' b = (lo' + hi') / 2) ∨
                ((lo' + hi') / 2 < min hi' b ∧
                  Covers xs active (collectPrefix r b).ret ((lo' + hi') / 2 + 1) (min hi' b)) :=
              Or.inr ⟨by omega, hRcov⟩
            obtain ⟨hLcov, hLlen, hLtime, hLsp, hLh⟩ := collectSuffixAcc_spec hwfL a (by omega) hacc
            refine ⟨fun _ _ _ => hLcov, fun h => by omega,
              by omega, by omega, by omega, fun nd hnd => ?_⟩
            rcases hLh nd hnd with hmemR | hleL
            · have := hRh nd hmemR; omega
            · omega

/-! ### `O(log n)` range summary over canonical nodes -/

/-- Combine summaries of a list of canonical nodes in left-to-right order. -/
noncomputable def combineNodes : List GapNode → TimeSpaceM (Option GapSummary)
  | [] => ⟨none, 1, 1⟩
  | nd :: rest => do
      TimeSpaceM.step 1 1
      let sR ← combineNodes rest
      return GapSummary.combine nd.summary sR

/-- `combineNodes` time is `nodes.length + 1`. -/
theorem combineNodes_time (nodes : List GapNode) :
    (combineNodes nodes).time = nodes.length + 1 := by
  induction nodes with
  | nil => rfl
  | cons nd rest ih =>
    simp [combineNodes, ih]; omega

/-- `combineNodes` space is `1`. -/
theorem combineNodes_space (nodes : List GapNode) : (combineNodes nodes).space = 1 := by
  induction nodes with
  | nil => rfl
  | cons nd rest ih =>
    simp [combineNodes, ih]

/-- Active union of a list of nodes. -/
@[expose] def nodesActiveSet (xs : Array ℝ) (active : ℕ → Bool) : List GapNode → Set ℝ
  | [] => ∅
  | nd :: rest => activeSet xs active nd.loIdx nd.hiIdx ∪ nodesActiveSet xs active rest

/-- Membership characterization for `nodesActiveSet`. -/
theorem mem_nodesActiveSet_iff {xs : Array ℝ} {active : ℕ → Bool} {nodes : List GapNode}
    {x : ℝ} :
    x ∈ nodesActiveSet xs active nodes ↔
      ∃ nd ∈ nodes, x ∈ activeSet xs active nd.loIdx nd.hiIdx := by
  induction nodes with
  | nil => simp [nodesActiveSet]
  | cons nd rest ih =>
    simp only [nodesActiveSet, Set.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- If `Covers xs active nodes a b`, then `nodesActiveSet` equals `activeSet xs active a b`. -/
theorem nodesActiveSet_eq_of_covers {xs : Array ℝ} {active : ℕ → Bool} {nodes : List GapNode}
    {a b : ℕ} (hcov : Covers xs active nodes a b) :
    nodesActiveSet xs active nodes = activeSet xs active a b := by
  ext x; rw [mem_nodesActiveSet_iff]
  constructor
  · rintro ⟨nd, hnd, i, hi, h1, h2, hact, rfl⟩
    have ⟨ha, hb⟩ := (hcov.2.1 i).mpr ⟨nd, hnd, h1, h2⟩
    exact ⟨i, hi, ha, hb, hact, rfl⟩
  · rintro ⟨i, hi, ha, hb, hact, rfl⟩
    obtain ⟨nd, hnd, h1, h2⟩ := (hcov.2.1 i).mp ⟨ha, hb⟩
    exact ⟨nd, hnd, i, hi, h1, h2, hact, rfl⟩

/-- `combineNodes` accurately represents `nodesActiveSet` when `nodes` are ordered and `WF`. -/
theorem combineNodes_represents {xs : Array ℝ}
    (hsort : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j])
    {active : ℕ → Bool} {nodes : List GapNode}
    (hwf : ∀ nd ∈ nodes, nd.WF xs active nd.loIdx nd.hiIdx)
    (hpw : List.Pairwise (fun nd1 nd2 => nd1.hiIdx < nd2.loIdx) nodes) :
    GapSummary.Represents (nodesActiveSet xs active nodes) (combineNodes nodes).ret := by
  induction nodes with
  | nil => simp [combineNodes, nodesActiveSet, GapSummary.Represents]
  | cons nd rest ih =>
    simp only [combineNodes, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
      nodesActiveSet]
    rw [List.pairwise_cons] at hpw
    have h1 := summary_represents hsort (hwf nd List.mem_cons_self)
    have h2 := ih (fun m hm => hwf m (List.mem_cons_of_mem _ hm)) hpw.2
    have hord : ∀ x ∈ activeSet xs active nd.loIdx nd.hiIdx,
        ∀ y ∈ nodesActiveSet xs active rest, x ≤ y := by
      rintro x ⟨i, hi, _, h2i, _, rfl⟩ y hy
      obtain ⟨m, hm, j, hj, h1j, _, _, rfl⟩ := mem_nodesActiveSet_iff.mp hy
      have hlt := hpw.1 m hm
      exact hsort i j hi hj (by omega)
    exact GapSummary.combine_represents h1 h2 hord

/-- Range summary query over `[a, b]` in `O(height)` time. -/
noncomputable def rangeSummary (t : GapNode) (a b : ℕ) : TimeSpaceM (Option GapSummary) := do
  let nodes ← collectRange t a b
  combineNodes nodes

/-- Correctness of `rangeSummary`. -/
theorem rangeSummary_represents {xs : Array ℝ}
    (hsort : ∀ i j (hi : i < xs.size) (hj : j < xs.size), i ≤ j → xs[i] ≤ xs[j])
    {active : ℕ → Bool} {lo hi : ℕ} {t : GapNode}
    (hwf : t.WF xs active lo hi) (a b : ℕ) :
    GapSummary.Represents (activeSet xs active (max lo a) (min hi b))
      (rangeSummary t a b).ret := by
  have hcr := collectRange_spec hwf a b
  simp only [rangeSummary, TimeSpaceM.ret_bind]
  by_cases hne : a ≤ b ∧ a ≤ hi ∧ lo ≤ b
  · have hcov := hcr.1 hne.1 hne.2.1 hne.2.2
    rw [← nodesActiveSet_eq_of_covers hcov]
    exact combineNodes_represents hsort hcov.1 hcov.2.2
  · have hnil : (collectRange t a b).ret = [] := hcr.2.1 (by omega)
    rw [hnil]
    simp only [combineNodes, GapSummary.Represents]
    ext x; simp only [activeSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, _, h1, h2, _, _⟩; omega

/-- Time of `rangeSummary`: `≤ 4 * t.height + 6`. -/
theorem rangeSummary_time {xs : Array ℝ} {active : ℕ → Bool} {lo hi : ℕ} {t : GapNode}
    (hwf : t.WF xs active lo hi) (a b : ℕ) :
    (rangeSummary t a b).time ≤ 4 * t.height + 6 := by
  have hcr := collectRange_spec hwf a b
  simp only [rangeSummary, TimeSpaceM.time_bind, combineNodes_time]
  omega

/-- Extra space of `rangeSummary`: `≤ 1`. -/
theorem rangeSummary_space {xs : Array ℝ} {active : ℕ → Bool} {lo hi : ℕ} {t : GapNode}
    (hwf : t.WF xs active lo hi) (a b : ℕ) :
    (rangeSummary t a b).space ≤ 1 := by
  have hcr := collectRange_spec hwf a b
  simp only [rangeSummary, TimeSpaceM.space_bind, combineNodes_space]
  omega

@[simp] theorem summary_leaf (idx : ℕ) (val : ℝ) (act : Bool) :
    (leaf idx val act).summary = if act then some (GapSummary.singleton val) else none := rfl

@[simp] theorem summary_node (lo mid hi : ℕ) (s : Option GapSummary) (l r : GapNode) :
    (node lo mid hi s l r).summary = s := rfl

@[simp] theorem height_leaf (idx : ℕ) (val : ℝ) (act : Bool) :
    (leaf idx val act).height = 0 := rfl

@[simp] theorem height_node (lo mid hi : ℕ) (s : Option GapSummary) (l r : GapNode) :
    (node lo mid hi s l r).height = 1 + max l.height r.height := rfl

/-- Membership characterization for `GapNode.activeSet`. -/
theorem mem_activeSet_iff {xs : Array ℝ} {active : ℕ → Bool} {a b : ℕ} {x : ℝ} :
    x ∈ activeSet xs active a b ↔
      ∃ (i : ℕ) (hi : i < xs.size), a ≤ i ∧ i ≤ b ∧ active i = true ∧ xs[i]'hi = x :=
  Iff.rfl

@[simp] theorem nodesActiveSet_nil (xs : Array ℝ) (active : ℕ → Bool) :
    nodesActiveSet xs active [] = ∅ := rfl

@[simp] theorem nodesActiveSet_cons (xs : Array ℝ) (active : ℕ → Bool) (nd : GapNode)
    (rest : List GapNode) :
    nodesActiveSet xs active (nd :: rest) =
      activeSet xs active nd.loIdx nd.hiIdx ∪ nodesActiveSet xs active rest := rfl

end GapNode

end Papers.arxiv_1811_06217
