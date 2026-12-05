module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Quaglia, "Briefly on Bottom-up",
   arXiv:1807.05555, https://arxiv.org/abs/1807.05555. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_05555.FirstFollow
import Mathlib.Data.List.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto

/-!
# LR(0)-Items, LR(1)-Items, Symbolic Items, and Closure Algorithms (Algorithms 2 & 3)

This module formalizes LR(0)-items and LR(1)-items from Section 2 (`sec:notation`, `main.tex`
lines 328–390), `closure₀` (Algorithm 2, `alg:closureZero`, Section 4, `main.tex` lines 633–668
and 715–726), `closure₁` (Algorithm 3, `alg:closureOne`, Section 5, `main.tex` lines 846–892 and
942–955), and symbolic items (Section 6, `main.tex` lines 1277–1296) of Paola Quaglia,
*Briefly on Bottom-up* (`arXiv:1807.05555`).

## Main definitions

* `Papers.arxiv_1807_05555.LR0Item`: an LR(0)-item `A → α · β`.
* `Papers.arxiv_1807_05555.isInitial`, `isAccepting`, `isKernel`, `isClosure`, `isReducing`,
  `kernel0`: item classifications for the enriched grammar `𝒢'`.
* `Papers.arxiv_1807_05555.closure0`, `closure0Alg`: least fixed point and marked-worklist
  Algorithm 2 (`alg:closureZero`).
* `Papers.arxiv_1807_05555.LookaheadItem`, `LR1Item`, `SymLookahead`, `SymbolicItem`:
  parameterized lookahead items, LR(1)-items, and symbolic items with `ground`, `varsOf`,
  `evalSym`, `prj`, `kernel`, `CoreUnique`, and `lookaheadOf`.
* `Papers.arxiv_1807_05555.closure1`: polymorphic `closure₁` operator (Algorithm 3,
  `alg:closureOne`) shared by both LR(1)-automata (§5) and symbolic LALR(1)-automata (§6).

## Main results

* `Papers.arxiv_1807_05555.isInitial_iff_isKernel_before_nil`,
  `isClosure_and_isReducing_iff`: the two Section 2 structural claims (`main.tex` lines 366–369).
* `Papers.arxiv_1807_05555.closure0_eq_union`, `closure0_minimal`, `closure0Alg_eq_closure0`:
  fixed-point characterization and worklist correctness of Algorithm 2.
* `Papers.arxiv_1807_05555.prj_closure1`, `coreUnique_closure1`, `closure1_closed`,
  `closure1_minimal`, `evalSymItemSet_closure1`: projection, uniqueness, least fixed-point
  characterization, and exact symbolic-evaluation linearity of `closure₁`.
-/

public section

namespace Papers.arxiv_1807_05555

/-! ### LR(0)-items and classifications (§2, lines 328–369) -/

section LR0Items

variable {T N : Type*}

/-- An LR(0)-item `A → α · β` (`main.tex` lines 328–333): `lhs = A`, `before = α`, `after = β`. -/
@[ext]
structure LR0Item (T N : Type*) where
  /-- Left-hand nonterminal (driver) `A`. -/
  lhs : N
  /-- Symbols before the dot (`α`). -/
  before : List (Symbol T N)
  /-- Symbols after the dot (`β`). -/
  after : List (Symbol T N)
  deriving Repr

instance instDecidableEqLR0Item [DecidableEq T] [DecidableEq N] :
    DecidableEq (LR0Item T N)
  | ⟨l₁, b₁, a₁⟩, ⟨l₂, b₂, a₂⟩ =>
    if hl : l₁ = l₂ then
      if hb : b₁ = b₂ then
        if ha : a₁ = a₂ then isTrue (by subst hl hb ha; rfl)
        else isFalse (by intro h; cases h; exact ha rfl)
      else isFalse (by intro h; cases h; exact hb rfl)
    else isFalse (by intro h; cases h; exact hl rfl)

/-- Underlying production `A → α β` of an LR(0)-item `A → α · β`. -/
@[expose] def LR0Item.toRule (it : LR0Item T N) : ContextFreeRule T N :=
  ⟨it.lhs, it.before ++ it.after⟩

/-- Left-hand side of `it.toRule` is `it.lhs`. -/
theorem LR0Item.toRule_input (it : LR0Item T N) : it.toRule.input = it.lhs := rfl

/-- Right-hand side of `it.toRule` is `it.before ++ it.after`. -/
theorem LR0Item.toRule_output (it : LR0Item T N) :
    it.toRule.output = it.before ++ it.after := rfl

/-- Production associated with an explicitly constructed LR(0)-item. -/
theorem LR0Item.toRule_mk (lhs : N) (before after : List (Symbol T N)) :
    (LR0Item.mk lhs before after).toRule = ⟨lhs, before ++ after⟩ := rfl

/-- All splits `(before, after)` of a list `l` (preserving order). -/
@[expose] def listSplits {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs => ([], x :: xs) :: (listSplits xs).map fun p ↦ (x :: p.1, p.2)

theorem mem_listSplits_iff {α : Type*} {l a b : List α} :
    (a, b) ∈ listSplits l ↔ a ++ b = l := by
  induction l generalizing a b with
  | nil =>
    simp only [listSplits, List.mem_singleton, Prod.mk.injEq, List.append_eq_nil_iff]
  | cons x xs ih =>
    simp only [listSplits, List.mem_cons, Prod.mk.injEq, List.mem_map, Prod.exists]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨a', b', hmem, rfl, rfl⟩)
      · rfl
      · simp [(ih.mp hmem)]
    · intro heq
      cases a with
      | nil => exact Or.inl ⟨rfl, by simpa using heq⟩
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, hrest⟩
        exact Or.inr ⟨ys, b, ih.mpr hrest, rfl, rfl⟩

/-- All LR(0)-items associated with a single production `r`. -/
@[expose] def ruleLR0Items (r : ContextFreeRule T N) : List (LR0Item T N) :=
  (listSplits r.output).map fun p ↦ ⟨r.input, p.1, p.2⟩

/-- The finite set of all LR(0)-items of a context-free grammar `g`. -/
@[expose] def allLR0Items [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Finset (LR0Item T g.NT) :=
  g.rules.biUnion fun r ↦ (ruleLR0Items r).toFinset

/-- Membership in `allLR0Items g` is equivalent to `it.toRule ∈ g.rules`. -/
theorem mem_allLR0Items_iff [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {it : LR0Item T g.NT} :
    it ∈ allLR0Items g ↔ it.toRule ∈ g.rules := by
  simp only [allLR0Items, ruleLR0Items, Finset.mem_biUnion, List.mem_toFinset, List.mem_map,
    Prod.exists, mem_listSplits_iff]
  constructor
  · rintro ⟨r, hr, a, b, hab, heq⟩
    have hrule : it.toRule = r := by
      cases it
      simp only [LR0Item.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      simp [LR0Item.toRule, hab]
    rwa [hrule]
  · intro hr
    refine ⟨it.toRule, hr, it.before, it.after, rfl, ?_⟩
    cases it; rfl

/-- The initial LR(0)-item `S' → · S` of `𝒢'` (`main.tex` line 349). -/
@[expose] def initialItem0 (g : ContextFreeGrammar T) : LR0Item T (Option g.NT) :=
  ⟨none, [], [Symbol.nonterminal (some g.initial)]⟩

/-- Explicit constructor equality for `initialItem0`. -/
theorem initialItem0_eq (g : ContextFreeGrammar T) :
    initialItem0 g = ⟨none, [], [Symbol.nonterminal (some g.initial)]⟩ := rfl

/-- The accepting LR(0)-item `S' → S ·` of `𝒢'` (`main.tex` line 350). -/
@[expose] def acceptingItem0 (g : ContextFreeGrammar T) : LR0Item T (Option g.NT) :=
  ⟨none, [Symbol.nonterminal (some g.initial)], []⟩

/-- Predicate: `it` is the initial item `S' → · S`. -/
@[expose] def isInitial (g : ContextFreeGrammar T) (it : LR0Item T (Option g.NT)) : Prop :=
  it = initialItem0 g

/-- Unfolding characterization of `isInitial`. -/
theorem isInitial_iff (g : ContextFreeGrammar T) {it : LR0Item T (Option g.NT)} :
    isInitial g it ↔ it = initialItem0 g := Iff.rfl

/-- Predicate: `it` is the accepting item `S' → S ·`. -/
@[expose] def isAccepting (g : ContextFreeGrammar T) (it : LR0Item T (Option g.NT)) : Prop :=
  it = acceptingItem0 g

/-- Predicate (`main.tex` line 356): `it` is a kernel item (initial or `before ≠ []`). -/
@[expose] def isKernel (g : ContextFreeGrammar T) (it : LR0Item T (Option g.NT)) : Prop :=
  isInitial g it ∨ it.before ≠ []

/-- Predicate (`main.tex` line 358): `it` is a closure item (not kernel). -/
@[expose] def isClosure (g : ContextFreeGrammar T) (it : LR0Item T (Option g.NT)) : Prop :=
  ¬ isKernel g it

/-- Predicate (`main.tex` line 360): `it` is a reducing item (not accepting and `after = []`). -/
@[expose] def isReducing (g : ContextFreeGrammar T) (it : LR0Item T (Option g.NT)) : Prop :=
  ¬ isAccepting g it ∧ it.after = []

instance instDecidablePredIsInitial [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] : DecidablePred (isInitial g) :=
  fun it ↦ inferInstanceAs (Decidable (it = initialItem0 g))

instance instDecidablePredIsAccepting [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] : DecidablePred (isAccepting g) :=
  fun it ↦ inferInstanceAs (Decidable (it = acceptingItem0 g))

instance instDecidablePredIsKernel [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] : DecidablePred (isKernel g) :=
  fun it ↦ inferInstanceAs (Decidable (isInitial g it ∨ it.before ≠ []))

instance instDecidablePredIsClosure [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] : DecidablePred (isClosure g) :=
  fun it ↦ inferInstanceAs (Decidable (¬ isKernel g it))

instance instDecidablePredIsReducing [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] : DecidablePred (isReducing g) :=
  fun it ↦ inferInstanceAs (Decidable (¬ isAccepting g it ∧ it.after = []))

/-- `kernel(P)` for a set of LR(0)-items (`main.tex` lines 364–365). -/
@[expose] def kernel0 [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR0Item T (Option g.NT))) : Finset (LR0Item T (Option g.NT)) :=
  P.filter (fun it ↦ decide (isKernel g it))

/-- Section 2 claim (`main.tex` lines 366–367): "By definition, the initial item is the single
kernel item of `𝒢'` with the dot at the leftmost position." -/
theorem isInitial_iff_isKernel_before_nil (g : ContextFreeGrammar T)
    {it : LR0Item T (Option g.NT)} :
    isInitial g it ↔ isKernel g it ∧ it.before = [] := by
  constructor
  · rintro rfl
    exact ⟨Or.inl rfl, rfl⟩
  · rintro ⟨hinit | hne, hnil⟩
    · exact hinit
    · exact absurd hnil hne

/-- Section 2 claim (`main.tex` lines 368–369): "items of the shape `A → ·` are the only
non-kernel reducing items" of `𝒢'`. -/
theorem isClosure_and_isReducing_iff (g : ContextFreeGrammar T)
    {it : LR0Item T (Option g.NT)} :
    (isClosure g it ∧ isReducing g it) ↔ it.before = [] ∧ it.after = [] := by
  constructor
  · rintro ⟨hclos, _, hafter⟩
    have hnil : it.before = [] := by
      by_contra hne
      exact hclos (Or.inr hne)
    exact ⟨hnil, hafter⟩
  · rintro ⟨hbefore, hafter⟩
    have hnot_init : ¬ isInitial g it := by
      intro h
      rw [isInitial, initialItem0] at h
      have := congrArg LR0Item.after h
      simp [hafter] at this
    have hnot_acc : ¬ isAccepting g it := by
      intro h
      rw [isAccepting, acceptingItem0] at h
      have := congrArg LR0Item.before h
      simp [hbefore] at this
    have hnot_ker : ¬ isKernel g it := by
      rintro (h | h)
      · exact hnot_init h
      · exact h hbefore
    exact ⟨hnot_ker, hnot_acc, hafter⟩

/-- For any valid item of `𝒢'`, a closure item cannot be `S' → · S`, and its `before` is `[]`. -/
theorem before_eq_nil_of_isClosure (g : ContextFreeGrammar T) {it : LR0Item T (Option g.NT)}
    (h : isClosure g it) : it.before = [] := by
  by_contra hne
  exact h (Or.inr hne)

/-- If `r ∈ (augment g).rules` and `r.input = some A`, then `⟨some A, [], r.output⟩` is a closure
item (never the initial item). -/
theorem isClosure_mk_some (g : ContextFreeGrammar T) (A : g.NT)
    (γ : List (Symbol T (Option g.NT))) :
    isClosure g ⟨some A, [], γ⟩ := by
  rintro (h | h)
  · simp [isInitial, initialItem0] at h
  · exact h rfl

/-- Shifting the dot past symbol `Y` produces the LR(0) goto-kernel `Tmp` (`main.tex` lines
700–703). -/
@[expose] def gotoKernel0 [DecidableEq T] [DecidableEq N]
    (P : Finset (LR0Item T N)) (Y : Symbol T N) : Finset (LR0Item T N) :=
  P.biUnion fun it ↦
    match it.after with
    | Z :: β => if Z = Y then {⟨it.lhs, it.before ++ [Y], β⟩} else ∅
    | [] => ∅

theorem mem_gotoKernel0_iff [DecidableEq T] [DecidableEq N]
    {P : Finset (LR0Item T N)} {Y : Symbol T N} {it : LR0Item T N} :
    it ∈ gotoKernel0 P Y ↔
      ∃ α, ⟨it.lhs, α, Y :: it.after⟩ ∈ P ∧ it.before = α ++ [Y] := by
  simp only [gotoKernel0, Finset.mem_biUnion]
  constructor
  · rintro ⟨it₀, hit₀, hmem⟩
    cases h : it₀.after with
    | nil => simp [h] at hmem
    | cons Z β =>
      simp only [h] at hmem
      split_ifs at hmem with hZY
      · subst hZY
        simp only [Finset.mem_singleton] at hmem
        subst hmem
        refine ⟨it₀.before, ?_, rfl⟩
        rcases it₀ with ⟨lhs, bef, aft⟩
        simp only at h; subst h; exact hit₀
      · simp at hmem
  · rintro ⟨α, hmem, hbef⟩
    refine ⟨⟨it.lhs, α, Y :: it.after⟩, hmem, ?_⟩
    simp only [↓reduceIte, Finset.mem_singleton]
    rcases it with ⟨lhs, bef, aft⟩
    simp only at hbef; subst hbef; rfl

theorem gotoKernel0_subset_allLR0Items [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {P : Finset (LR0Item T g.NT)} (hP : P ⊆ allLR0Items g) (Y : Symbol T g.NT) :
    gotoKernel0 P Y ⊆ allLR0Items g := by
  intro it hit
  rcases mem_gotoKernel0_iff.mp hit with ⟨α, hmem, hbef⟩
  rw [mem_allLR0Items_iff]
  have hmem' := (mem_allLR0Items_iff g).mp (hP hmem)
  simpa [LR0Item.toRule, hbef, List.append_assoc] using hmem'

theorem gotoKernel0_all_kernel [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR0Item T (Option g.NT))) (Y : Symbol T (Option g.NT))
    {it : LR0Item T (Option g.NT)} (hit : it ∈ gotoKernel0 P Y) :
    isKernel g it := by
  rcases mem_gotoKernel0_iff.mp hit with ⟨α, _, hbef⟩
  exact Or.inr (by simp [hbef])

end LR0Items

/-! ### `closure₀` and Algorithm 2 (`alg:closureZero`, §4 lines 633–668, 715–726) -/

section Closure0

variable {T : Type*} [DecidableEq T]

/-- One-step LR(0) closure expansion: from every `A → α · B β ∈ P` and `B → γ ∈ 𝒫'`, produce
`B → · γ` (`main.tex` lines 720–724). -/
@[expose] def closure0Step (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR0Item T g.NT)) : Finset (LR0Item T g.NT) :=
  P.biUnion fun it ↦
    match it.after with
    | Symbol.nonterminal B :: _ =>
      (g.rules.filter fun r ↦ r.input = B).image fun r ↦ ⟨B, [], r.output⟩
    | _ => ∅

theorem mem_closure0Step_iff (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {P : Finset (LR0Item T g.NT)} {it : LR0Item T g.NT} :
    it ∈ closure0Step g P ↔
      it.before = [] ∧ ⟨it.lhs, it.after⟩ ∈ g.rules ∧
      ∃ it' ∈ P, ∃ β, it'.after = Symbol.nonterminal it.lhs :: β := by
  simp only [closure0Step, Finset.mem_biUnion]
  constructor
  · rintro ⟨it', hit', hmem⟩
    cases ha : it'.after with
    | nil => simp [ha] at hmem
    | cons X β =>
      cases X with
      | terminal a => simp [ha] at hmem
      | nonterminal B =>
        simp only [ha, Finset.mem_image, Finset.mem_filter] at hmem
        rcases hmem with ⟨r, ⟨hr, rfl⟩, rfl⟩
        exact ⟨rfl, hr, it', hit', β, ha⟩
  · rintro ⟨hbef, hr, it', hit', β, ha⟩
    refine ⟨it', hit', ?_⟩
    simp only [ha, Finset.mem_image, Finset.mem_filter]
    refine ⟨⟨it.lhs, it.after⟩, ⟨hr, rfl⟩, ?_⟩
    rcases it with ⟨lhs, bef, aft⟩
    simp only at hbef; subst hbef; rfl

theorem closure0Step_subset_allLR0Items (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR0Item T g.NT)) :
    closure0Step g P ⊆ allLR0Items g := by
  intro it hit
  rcases (mem_closure0Step_iff g).mp hit with ⟨hbef, hr, _, _, _, _⟩
  rw [mem_allLR0Items_iff]
  simpa [LR0Item.toRule, hbef] using hr

/-- `closure₀(P)` (Section 4, `main.tex` lines 715–726): the least fixed point of `closure0Step`
above `P`. -/
@[expose] def closure0 (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR0Item T g.NT)) : Finset (LR0Item T g.NT) :=
  lfpFinset (P ∪ allLR0Items g) (closure0Step g) P

theorem subset_closure0 (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR0Item T g.NT)) : P ⊆ closure0 g P :=
  subset_lfpFinset _ _ _

theorem closure0Step_subset_closure0 (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR0Item T g.NT)) :
    closure0Step g (closure0 g P) ⊆ closure0 g P :=
  step_subset_lfpFinset
    (fun _ _ ↦ (closure0Step_subset_allLR0Items g _).trans Finset.subset_union_right)
    Finset.subset_union_left

/-- Least fixed-point minimality of `closure₀(P)` (`main.tex` lines 715–726). -/
theorem closure0_minimal (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {P Q : Finset (LR0Item T g.NT)} (hPQ : P ⊆ Q) (hclosed : closure0Step g Q ⊆ Q) :
    closure0 g P ⊆ Q := by
  apply lfpFinset_subset_of_closed _ hPQ
  intro s hs it hit
  rcases (mem_closure0Step_iff g).mp hit with ⟨hbef, hr, it', hit', β, ha⟩
  exact hclosed ((mem_closure0Step_iff g).mpr ⟨hbef, hr, it', hs hit', β, ha⟩)

/-- Fixed-point equation (`main.tex` lines 718–725):
`closure₀(P) = P ∪ { B → ·γ | A → α·Bβ ∈ closure₀(P) ∧ B → γ ∈ 𝒫' }`. -/
theorem closure0_eq_union (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR0Item T g.NT)) :
    closure0 g P = P ∪ closure0Step g (closure0 g P) := by
  apply Finset.Subset.antisymm
  · apply closure0_minimal g Finset.subset_union_left
    intro it hit
    refine Finset.mem_union_right _ ?_
    rcases (mem_closure0Step_iff g).mp hit with ⟨hbef, hr, it', hit', β, ha⟩
    have hit'_cl : it' ∈ closure0 g P := by
      rcases Finset.mem_union.mp hit' with h1 | h2
      · exact subset_closure0 g P h1
      · exact closure0Step_subset_closure0 g P h2
    exact (mem_closure0Step_iff g).mpr ⟨hbef, hr, it', hit'_cl, β, ha⟩
  · exact Finset.union_subset (subset_closure0 g P) (closure0Step_subset_closure0 g P)

theorem closure0_subset_allLR0Items (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {P : Finset (LR0Item T g.NT)} (hP : P ⊆ allLR0Items g) :
    closure0 g P ⊆ allLR0Items g :=
  closure0_minimal g hP (closure0Step_subset_allLR0Items g _)

theorem closure0_mono (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {P Q : Finset (LR0Item T g.NT)} (hPQ : P ⊆ Q) :
    closure0 g P ⊆ closure0 g Q :=
  closure0_minimal g (hPQ.trans (subset_closure0 g Q)) (closure0Step_subset_closure0 g Q)

/-- `closure₀` preserves the kernel of any set of kernel items in `𝒢'`: closure adds only
non-kernel items (`S'` never appears on any RHS of `𝒢'`). -/
theorem kernel0_closure0_eq (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {K : Finset (LR0Item T (Option g.NT))} (hK : ∀ it ∈ K, isKernel g it)
    (hKval : K ⊆ allLR0Items (augment g)) :
    kernel0 g (closure0 (augment g) K) = K := by
  ext it
  simp only [kernel0, Finset.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hcl, hker⟩
    rw [closure0_eq_union] at hcl
    rcases Finset.mem_union.mp hcl with hin | hstep
    · exact hin
    · rcases (mem_closure0Step_iff (augment g)).mp hstep with ⟨hbef, hr, it', hit', β, ha⟩
      have hinit : isInitial g it := (isInitial_iff_isKernel_before_nil g).mpr ⟨hker, hbef⟩
      rw [isInitial, initialItem0] at hinit
      have hlhs : it.lhs = none := congrArg LR0Item.lhs hinit
      rw [hlhs] at ha
      have hit'val := closure0_subset_allLR0Items (augment g) hKval hit'
      have hr' := (mem_allLR0Items_iff (augment g)).mp hit'val
      have hmem_out : Symbol.nonterminal none ∈ it'.toRule.output := by
        simp [LR0Item.toRule, ha]
      exact absurd hmem_out (augment_start_not_mem_output g hr')
  · intro hit
    exact ⟨subset_closure0 (augment g) K hit, hK it hit⟩

/-- Marked/unmarked worklist loop directly implementing Algorithm 2 (`alg:closureZero`,
`main.tex` lines 638–663). `P` is the current item set and `work` is the list of unmarked items. -/
noncomputable def closure0Worklist (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    ℕ → Finset (LR0Item T g.NT) → List (LR0Item T g.NT) → Finset (LR0Item T g.NT)
  | 0, P, _ => P
  | _, P, [] => P
  | n + 1, P, it :: rest =>
    let added : Finset (LR0Item T g.NT) :=
      match it.after with
      | Symbol.nonterminal B :: _ =>
        ((g.rules.filter fun r ↦ r.input = B).image fun r ↦ ⟨B, [], r.output⟩) \ P
      | _ => ∅
    closure0Worklist g n (P ∪ added) (rest ++ added.toList)

/-- Algorithm 2 (`alg:closureZero`, `main.tex` lines 633–668): tag every item in `P` as unmarked
and iteratively mark items while adding new closure items as unmarked. -/
noncomputable def closure0Alg (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR0Item T g.NT)) : Finset (LR0Item T g.NT) :=
  closure0Worklist g (P.card + (allLR0Items g).card) P P.toList

/-- Termination and exact correctness of Algorithm 2 (`alg:closureZero`) with respect to the
least fixed point `closure0 g P`. -/
theorem closure0Alg_eq_closure0 (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LR0Item T g.NT)) :
    closure0Alg g P = closure0 g P := by
  have hmain : ∀ n (Q : Finset (LR0Item T g.NT)) (work : List (LR0Item T g.NT)),
      work.Nodup →
      (∀ it ∈ work, it ∈ Q) →
      P ⊆ Q →
      Q ⊆ closure0 g P →
      (∀ it ∈ Q, it ∉ work → closure0Step g {it} ⊆ Q) →
      work.length + ((P ∪ allLR0Items g) \ Q).card ≤ n →
      closure0Worklist g n Q work = closure0 g P := by
    intro n
    induction n with
    | zero =>
      intro Q work _ _ hPQ hQcl hmarked hbound
      have hnil : work = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      apply Finset.Subset.antisymm hQcl
      apply closure0_minimal g hPQ
      intro it hit
      rcases (mem_closure0Step_iff g).mp hit with ⟨hbef, hr, it', hit', β, ha⟩
      exact hmarked it' hit' (by simp)
        ((mem_closure0Step_iff g).mpr ⟨hbef, hr, it', by simp, β, ha⟩)
    | succ m ih =>
      intro Q work hnd hworkQ hPQ hQcl hmarked hbound
      cases work with
      | nil =>
        dsimp only [closure0Worklist]
        apply Finset.Subset.antisymm hQcl
        apply closure0_minimal g hPQ
        intro it hit
        rcases (mem_closure0Step_iff g).mp hit with ⟨hbef, hr, it', hit', β, ha⟩
        exact hmarked it' hit' (by simp)
          ((mem_closure0Step_iff g).mpr ⟨hbef, hr, it', by simp, β, ha⟩)
      | cons it rest =>
        dsimp only [closure0Worklist]
        rw [List.nodup_cons] at hnd
        set added : Finset (LR0Item T g.NT) :=
          match it.after with
          | Symbol.nonterminal B :: _ =>
            ((g.rules.filter fun r ↦ r.input = B).image fun r ↦ ⟨B, [], r.output⟩) \ Q
          | _ => ∅
        have hstep_it : closure0Step g {it} ⊆ Q ∪ added := by
          intro x hx
          rcases (mem_closure0Step_iff g).mp hx with ⟨hbef, hr, it', hit', β, ha⟩
          simp only [Finset.mem_singleton] at hit'
          subst hit'
          by_cases hxQ : x ∈ Q
          · exact Finset.mem_union_left _ hxQ
          · refine Finset.mem_union_right _ ?_
            simp only [added, ha, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
            refine ⟨⟨⟨x.lhs, x.after⟩, ⟨hr, rfl⟩, ?_⟩, hxQ⟩
            rcases x with ⟨lhs, bef, aft⟩
            simp only at hbef; subst hbef; rfl
        have hadded_sub_step : added ⊆ closure0Step g {it} := by
          intro x hx
          cases ha : it.after with
          | nil => simp [added, ha] at hx
          | cons X β =>
            cases X with
            | terminal _ => simp [added, ha] at hx
            | nonterminal B =>
              simp only [added, ha, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter] at hx
              rcases hx with ⟨⟨r, ⟨hr, rfl⟩, rfl⟩, _⟩
              exact (mem_closure0Step_iff g).mpr ⟨rfl, hr, it, Finset.mem_singleton_self _, β, ha⟩
        have hadded_disj : Disjoint Q added := by
          rw [Finset.disjoint_left]
          intro x hxQ hxA
          cases ha : it.after with
          | nil => simp [added, ha] at hxA
          | cons X β =>
            cases X with
            | terminal _ => simp [added, ha] at hxA
            | nonterminal B =>
              simp only [added, ha, Finset.mem_sdiff] at hxA
              exact hxA.2 hxQ
        have hadded_sub_all : added ⊆ allLR0Items g :=
          hadded_sub_step.trans (closure0Step_subset_allLR0Items g _)
        have hadded_sub_cl : added ⊆ closure0 g P := by
          intro x hx
          apply closure0Step_subset_closure0 g P
          rcases (mem_closure0Step_iff g).mp (hadded_sub_step hx) with ⟨hbef, hr, it', hit', β, ha⟩
          simp only [Finset.mem_singleton] at hit'
          subst it'
          exact (mem_closure0Step_iff g).mpr
            ⟨hbef, hr, it, hQcl (hworkQ it List.mem_cons_self), β, ha⟩
        have hnd' : (rest ++ added.toList).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd.2, Finset.nodup_toList _, fun a ha b hb heq ↦ ?_⟩
          subst heq
          have haQ : a ∈ Q := hworkQ a (List.mem_cons_of_mem _ ha)
          have haA : a ∈ added := Finset.mem_toList.mp hb
          exact Finset.disjoint_left.mp hadded_disj haQ haA
        have hbound' :
            (rest ++ added.toList).length + ((P ∪ allLR0Items g) \ (Q ∪ added)).card ≤ m := by
          have hsub_u : added ⊆ (P ∪ allLR0Items g) \ Q := by
            intro x hx
            exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_union_right _ (hadded_sub_all hx),
                Finset.disjoint_right.mp hadded_disj hx⟩
          have hsdiff :
              ((P ∪ allLR0Items g) \ (Q ∪ added)) = ((P ∪ allLR0Items g) \ Q) \ added := by
            ext x; simp [Finset.mem_sdiff, Finset.mem_union]; tauto
          rw [hsdiff, Finset.card_sdiff_of_subset hsub_u, List.length_append, Finset.length_toList]
          have hcard_le : added.card ≤ ((P ∪ allLR0Items g) \ Q).card := Finset.card_le_card hsub_u
          simp only [List.length_cons] at hbound
          omega
        apply ih (Q ∪ added) (rest ++ added.toList) hnd'
        · intro x hx
          rcases List.mem_append.mp hx with hr | ha
          · exact Finset.mem_union_left _ (hworkQ x (List.mem_cons_of_mem _ hr))
          · exact Finset.mem_union_right _ (Finset.mem_toList.mp ha)
        · exact hPQ.trans Finset.subset_union_left
        · exact Finset.union_subset hQcl hadded_sub_cl
        · intro x hx hxnot
          simp only [List.mem_append, Finset.mem_toList, not_or] at hxnot
          rcases Finset.mem_union.mp hx with hxQ | hxA
          · by_cases hxit : x = it
            · subst hxit; exact hstep_it
            · exact (hmarked x hxQ (by simp [hxit, hxnot.1])).trans Finset.subset_union_left
          · exact absurd hxA hxnot.2
        · exact hbound'
  apply hmain (P.card + (allLR0Items g).card) P P.toList (Finset.nodup_toList P)
    (fun _ h ↦ Finset.mem_toList.mp h) (Finset.Subset.refl _) (subset_closure0 g P)
    (fun it hit hnot ↦ absurd (Finset.mem_toList.mpr hit) hnot)
  rw [Finset.length_toList]
  have hsub : (P ∪ allLR0Items g) \ P ⊆ allLR0Items g := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx
    exact hx.1.resolve_left hx.2
  have hle := Finset.card_le_card hsub
  omega

end Closure0

/-! ### Lookahead items, LR(1)-items, symbolic items, and `closure₁` (Algorithm 3) -/

section LookaheadItems

variable {T N Λ : Type*}

/-- A lookahead item `[core, lookahead]` (`main.tex` lines 373–379 & 1279–1288), parameterized
over the lookahead symbol alphabet `Λ` (`Lookahead T` for LR(1)-items, `SymLookahead T V` for
symbolic items). -/
@[ext]
structure LookaheadItem (T N Λ : Type*) where
  /-- Underlying LR(0)-item (first component). -/
  core : LR0Item T N
  /-- Associated lookahead set `Δ ⊆ Λ` (second component). -/
  lookahead : Finset Λ

instance instDecidableEqLookaheadItem [DecidableEq T] [DecidableEq N] [DecidableEq Λ] :
    DecidableEq (LookaheadItem T N Λ)
  | ⟨c₁, l₁⟩, ⟨c₂, l₂⟩ =>
    if hc : c₁ = c₂ then
      if hl : l₁ = l₂ then isTrue (by subst hc hl; rfl)
      else isFalse (by intro h; cases h; exact hl rfl)
    else isFalse (by intro h; cases h; exact hc rfl)

/-- An LR(1)-item `[A → α · β, Δ]` with `Δ ⊆ T ∪ {$}` (`main.tex` lines 373–379). -/
abbrev LR1Item (T N : Type*) := LookaheadItem T N (Lookahead T)

/-- A symbolic lookahead symbol in `(T ∪ {$}) ⊔ 𝕍` (`main.tex` lines 1281–1288). -/
abbrev SymLookahead (T V : Type*) := Lookahead T ⊕ V

/-- A symbolic item `[A → α · β, Δ]` with `Δ ⊆ 𝕍 ∪ T ∪ {$}` (`main.tex` lines 1279–1288). -/
abbrev SymbolicItem (T N V : Type*) := LookaheadItem T N (SymLookahead T V)

/-- Ground terminals/endmarker in a symbolic lookahead set: `ground(Δ) = Δ ∩ (T ∪ {$})`
(`main.tex` line 1288). -/
@[expose] def ground {V : Type*} [DecidableEq T] (Δ : Finset (SymLookahead T V)) :
    Finset (Lookahead T) :=
  Δ.biUnion fun s ↦ match s with
    | .inl d => {d}
    | .inr _ => ∅

/-- Variables occurring in a symbolic lookahead set: `var(Δ) = Δ ∩ 𝕍`. -/
@[expose] def varsOf {V : Type*} [DecidableEq V] (Δ : Finset (SymLookahead T V)) : Finset V :=
  Δ.biUnion fun s ↦ match s with
    | .inl _ => ∅
    | .inr x => {x}

theorem mem_ground_iff {V : Type*} [DecidableEq T] {Δ : Finset (SymLookahead T V)}
    {d : Lookahead T} :
    d ∈ ground Δ ↔ Sum.inl d ∈ Δ := by
  simp only [ground, Finset.mem_biUnion]
  constructor
  · rintro ⟨s, hs, hd⟩
    cases s with
    | inl d' => simp only [Finset.mem_singleton] at hd; subst hd; exact hs
    | inr _ => simp at hd
  · intro hd
    exact ⟨.inl d, hd, Finset.mem_singleton_self _⟩

theorem mem_varsOf_iff {V : Type*} [DecidableEq V] {Δ : Finset (SymLookahead T V)} {x : V} :
    x ∈ varsOf Δ ↔ Sum.inr x ∈ Δ := by
  simp only [varsOf, Finset.mem_biUnion]
  constructor
  · rintro ⟨s, hs, hx⟩
    cases s with
    | inl _ => simp at hx
    | inr y => simp only [Finset.mem_singleton] at hx; subst hx; exact hs
  · intro hx
    exact ⟨.inr x, hx, Finset.mem_singleton_self _⟩

/-- Actualization of a symbolic lookahead set `Δ` under a variable valuation `v`:
`ground(Δ) ∪ ⋃_{x ∈ Δ} v(x)` (`main.tex` lines 1335–1337, eq. `eq:CvarsReducing`). -/
@[expose] def evalSym {V : Type*} [DecidableEq T] [DecidableEq V]
    (v : V → Finset (Lookahead T)) (Δ : Finset (SymLookahead T V)) : Finset (Lookahead T) :=
  ground Δ ∪ (varsOf Δ).biUnion v

theorem mem_evalSym_iff {V : Type*} [DecidableEq T] [DecidableEq V]
    {v : V → Finset (Lookahead T)} {Δ : Finset (SymLookahead T V)} {d : Lookahead T} :
    d ∈ evalSym v Δ ↔ Sum.inl d ∈ Δ ∨ ∃ x : V, Sum.inr x ∈ Δ ∧ d ∈ v x := by
  simp [evalSym, mem_ground_iff, mem_varsOf_iff]

theorem evalSym_union {V : Type*} [DecidableEq T] [DecidableEq V]
    (v : V → Finset (Lookahead T)) (Δ₁ Δ₂ : Finset (SymLookahead T V)) :
    evalSym v (Δ₁ ∪ Δ₂) = evalSym v Δ₁ ∪ evalSym v Δ₂ := by
  ext d
  simp only [Finset.mem_union, mem_evalSym_iff]
  constructor
  · rintro ((h1 | h2) | ⟨x, h1 | h2, hdx⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inl (Or.inr ⟨x, h1, hdx⟩)
    · exact Or.inr (Or.inr ⟨x, h2, hdx⟩)
  · rintro ((h1 | ⟨x, h1, hdx⟩) | (h2 | ⟨x, h2, hdx⟩))
    · exact Or.inl (Or.inl h1)
    · exact Or.inr ⟨x, Or.inl h1, hdx⟩
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨x, Or.inr h2, hdx⟩

theorem evalSym_mono {V : Type*} [DecidableEq T] [DecidableEq V]
    {v₁ v₂ : V → Finset (Lookahead T)} (hv : ∀ x, v₁ x ⊆ v₂ x)
    {Δ₁ Δ₂ : Finset (SymLookahead T V)} (hΔ : Δ₁ ⊆ Δ₂) :
    evalSym v₁ Δ₁ ⊆ evalSym v₂ Δ₂ := by
  intro d hd
  rcases mem_evalSym_iff.mp hd with h1 | ⟨x, hx, hdx⟩
  · exact mem_evalSym_iff.mpr (Or.inl (hΔ h1))
  · exact mem_evalSym_iff.mpr (Or.inr ⟨x, hΔ hx, hv x hdx⟩)

/-- Projection `prj(P)` of a set of lookahead items to their LR(0) cores (`main.tex` lines
384–386 & 1294–1295). -/
@[expose] def prj [DecidableEq T] [DecidableEq N]
    (P : Finset (LookaheadItem T N Λ)) : Finset (LR0Item T N) :=
  P.image LookaheadItem.core

/-- Membership characterization for `prj P`. -/
theorem mem_prj_iff [DecidableEq T] [DecidableEq N]
    {P : Finset (LookaheadItem T N Λ)} {core : LR0Item T N} :
    core ∈ prj P ↔ ∃ it ∈ P, it.core = core := by
  simp [prj]

/-- `kernel(P)` for a set of lookahead items (`main.tex` lines 387–389 & 1294–1295). -/
@[expose] def kernel [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LookaheadItem T (Option g.NT) Λ)) : Finset (LookaheadItem T (Option g.NT) Λ) :=
  P.filter fun it ↦ decide (isKernel g it.core)

/-- Membership characterization for `kernel g P`. -/
theorem mem_kernel_iff [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {P : Finset (LookaheadItem T (Option g.NT) Λ)} {it : LookaheadItem T (Option g.NT) Λ} :
    it ∈ kernel g P ↔ it ∈ P ∧ isKernel g it.core := by
  simp [kernel]

theorem prj_kernel_eq [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (P : Finset (LookaheadItem T (Option g.NT) Λ)) :
    prj (kernel g P) = kernel0 g (prj P) := by
  ext core
  simp only [prj, kernel, kernel0, Finset.mem_image, Finset.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨it, ⟨hit, hker⟩, rfl⟩
    exact ⟨⟨it, hit, rfl⟩, hker⟩
  · rintro ⟨⟨it, hit, rfl⟩, hker⟩
    exact ⟨it, ⟨hit, hker⟩, rfl⟩

/-- A set of lookahead items is *core-unique* if every LR(0)-item occurs as the core of at most
one item in the set (maintained by `closure₁` in LR(1)- and symbolic automata). -/
def CoreUnique (P : Finset (LookaheadItem T N Λ)) : Prop :=
  ∀ it₁ ∈ P, ∀ it₂ ∈ P, it₁.core = it₂.core → it₁ = it₂

theorem coreUnique_iff {P : Finset (LookaheadItem T N Λ)} :
    CoreUnique P ↔ ∀ it₁ ∈ P, ∀ it₂ ∈ P, it₁.core = it₂.core → it₁ = it₂ := Iff.rfl

theorem CoreUnique.eq_of_core_eq {P : Finset (LookaheadItem T N Λ)} (hU : CoreUnique P)
    {it₁ it₂ : LookaheadItem T N Λ} (h₁ : it₁ ∈ P) (h₂ : it₂ ∈ P) (hc : it₁.core = it₂.core) :
    it₁ = it₂ :=
  hU it₁ h₁ it₂ h₂ hc

/-- Aggregate lookahead set associated with LR(0)-core `core` across all items in `P` with that
core. Works for both core-unique states and merged LRm(1) states (`main.tex` line 1155). -/
@[expose] def lookaheadOf [DecidableEq T] [DecidableEq N] [DecidableEq Λ]
    (P : Finset (LookaheadItem T N Λ)) (core : LR0Item T N) : Finset Λ :=
  (P.filter fun it ↦ it.core = core).biUnion LookaheadItem.lookahead

theorem mem_lookaheadOf_iff [DecidableEq T] [DecidableEq N] [DecidableEq Λ]
    {P : Finset (LookaheadItem T N Λ)} {core : LR0Item T N} {d : Λ} :
    d ∈ lookaheadOf P core ↔ ∃ it ∈ P, it.core = core ∧ d ∈ it.lookahead := by
  simp [lookaheadOf, and_assoc]

theorem lookaheadOf_eq_of_coreUnique [DecidableEq T] [DecidableEq N] [DecidableEq Λ]
    {P : Finset (LookaheadItem T N Λ)} (hU : CoreUnique P)
    {it : LookaheadItem T N Λ} (hit : it ∈ P) :
    lookaheadOf P it.core = it.lookahead := by
  ext d
  rw [mem_lookaheadOf_iff]
  constructor
  · rintro ⟨it', hit', hcore, hd⟩
    have heq := hU it' hit' it hit hcore
    rwa [heq] at hd
  · intro hd
    exact ⟨it, hit, rfl, hd⟩

/-- Advancing the dot over symbol `Y` on lookahead items (`Tmp` in §5 lines 927–930 and Alg. 4
lines 1221–1224). -/
@[expose] def gotoKernel [DecidableEq T] [DecidableEq N] [DecidableEq Λ]
    (P : Finset (LookaheadItem T N Λ)) (Y : Symbol T N) : Finset (LookaheadItem T N Λ) :=
  P.biUnion fun it ↦
    match it.core.after with
    | Z :: β => if Z = Y then {⟨⟨it.core.lhs, it.core.before ++ [Y], β⟩, it.lookahead⟩} else ∅
    | [] => ∅

theorem mem_gotoKernel_iff [DecidableEq T] [DecidableEq N] [DecidableEq Λ]
    {P : Finset (LookaheadItem T N Λ)} {Y : Symbol T N} {it : LookaheadItem T N Λ} :
    it ∈ gotoKernel P Y ↔
      ∃ α, ⟨⟨it.core.lhs, α, Y :: it.core.after⟩, it.lookahead⟩ ∈ P ∧
        it.core.before = α ++ [Y] := by
  simp only [gotoKernel, Finset.mem_biUnion]
  constructor
  · rintro ⟨it₀, hit₀, hmem⟩
    cases ha : it₀.core.after with
    | nil => simp [ha] at hmem
    | cons Z β =>
      simp only [ha] at hmem
      split_ifs at hmem with hZY
      · subst hZY
        simp only [Finset.mem_singleton] at hmem
        subst hmem
        refine ⟨it₀.core.before, ?_, rfl⟩
        rcases it₀ with ⟨⟨lhs, bef, aft⟩, la⟩
        simp only at ha; subst ha; exact hit₀
      · simp at hmem
  · rintro ⟨α, hmem, hbef⟩
    refine ⟨⟨⟨it.core.lhs, α, Y :: it.core.after⟩, it.lookahead⟩, hmem, ?_⟩
    simp only [↓reduceIte, Finset.mem_singleton]
    rcases it with ⟨⟨lhs, bef, aft⟩, la⟩
    simp only at hbef; subst hbef; rfl

theorem prj_gotoKernel [DecidableEq T] [DecidableEq N] [DecidableEq Λ]
    (P : Finset (LookaheadItem T N Λ)) (Y : Symbol T N) :
    prj (gotoKernel P Y) = gotoKernel0 (prj P) Y := by
  ext core
  simp only [prj, Finset.mem_image, mem_gotoKernel_iff, mem_gotoKernel0_iff]
  constructor
  · rintro ⟨it, ⟨α, hit, hbef⟩, rfl⟩
    exact ⟨α, ⟨_, hit, rfl⟩, hbef⟩
  · rintro ⟨α, ⟨it, hit, hcore⟩, hbef⟩
    refine ⟨⟨core, it.lookahead⟩, ⟨α, ?_, hbef⟩, rfl⟩
    rcases it with ⟨c, la⟩
    simp only at hcore
    rw [← hcore]
    exact hit

theorem coreUnique_gotoKernel [DecidableEq T] [DecidableEq N] [DecidableEq Λ]
    {P : Finset (LookaheadItem T N Λ)} (hU : CoreUnique P) (Y : Symbol T N) :
    CoreUnique (gotoKernel P Y) := by
  intro it₁ hit₁ it₂ hit₂ hcore
  rcases mem_gotoKernel_iff.mp hit₁ with ⟨α₁, h₁, hbef₁⟩
  rcases mem_gotoKernel_iff.mp hit₂ with ⟨α₂, h₂, hbef₂⟩
  have hα : α₁ = α₂ := List.append_inj_left' (hbef₁.symm.trans (hcore ▸ hbef₂)) rfl
  have hcore₀ : (⟨⟨it₁.core.lhs, α₁, Y :: it₁.core.after⟩, it₁.lookahead⟩ :
      LookaheadItem T N Λ).core =
      (⟨⟨it₂.core.lhs, α₂, Y :: it₂.core.after⟩, it₂.lookahead⟩ : LookaheadItem T N Λ).core := by
    simp [hcore, hα]
  have heq := hU _ h₁ _ h₂ hcore₀
  exact LookaheadItem.ext hcore (LookaheadItem.mk.inj heq).2

theorem lookaheadOf_gotoKernel [DecidableEq T] [DecidableEq N] [DecidableEq Λ]
    (P : Finset (LookaheadItem T N Λ)) (Y : Symbol T N)
    (lhs : N) (α β : List (Symbol T N)) :
    lookaheadOf (gotoKernel P Y) ⟨lhs, α ++ [Y], β⟩ = lookaheadOf P ⟨lhs, α, Y :: β⟩ := by
  ext d
  simp only [mem_lookaheadOf_iff, mem_gotoKernel_iff]
  constructor
  · rintro ⟨it, ⟨α', hmem, hbef⟩, hcore, hd⟩
    have hbef' : α ++ [Y] = α' ++ [Y] := by rw [hcore] at hbef; exact hbef
    have hα : α' = α := List.append_inj_left' hbef'.symm rfl
    subst hα
    refine ⟨⟨⟨lhs, α', Y :: β⟩, it.lookahead⟩, ?_, rfl, hd⟩
    rwa [hcore] at hmem
  · rintro ⟨it, hmem, hcore, hd⟩
    refine ⟨⟨⟨lhs, α ++ [Y], β⟩, it.lookahead⟩, ⟨α, ?_, rfl⟩, rfl, hd⟩
    rcases it with ⟨c, la⟩
    simp only at hcore
    rw [← hcore]
    exact hmem

/-- Evaluation of a symbolic item set under variable valuation `v`, replacing each lookahead
set `Δ` by `evalSym v Δ`. -/
@[expose] def evalSymItemSet {V : Type*} [DecidableEq T] [DecidableEq N] [DecidableEq V]
    (v : V → Finset (Lookahead T)) (P : Finset (SymbolicItem T N V)) : Finset (LR1Item T N) :=
  P.image fun it ↦ ⟨it.core, evalSym v it.lookahead⟩

/-- Membership characterization for `evalSymItemSet`. -/
theorem mem_evalSymItemSet_iff {V : Type*} [DecidableEq T] [DecidableEq N] [DecidableEq V]
    {v : V → Finset (Lookahead T)} {P : Finset (SymbolicItem T N V)} {it : LR1Item T N} :
    it ∈ evalSymItemSet v P ↔ ∃ it₀ ∈ P, ⟨it₀.core, evalSym v it₀.lookahead⟩ = it := by
  simp [evalSymItemSet]

theorem prj_evalSymItemSet {V : Type*} [DecidableEq T] [DecidableEq N] [DecidableEq V]
    (v : V → Finset (Lookahead T)) (P : Finset (SymbolicItem T N V)) :
    prj (evalSymItemSet v P) = prj P := by
  ext core
  simp [prj, evalSymItemSet]

theorem lookaheadOf_evalSymItemSet {V : Type*} [DecidableEq T] [DecidableEq N] [DecidableEq V]
    (v : V → Finset (Lookahead T)) (P : Finset (SymbolicItem T N V)) (core : LR0Item T N) :
    lookaheadOf (evalSymItemSet v P) core = evalSym v (lookaheadOf P core) := by
  ext d
  simp only [mem_lookaheadOf_iff, evalSymItemSet, Finset.mem_image, mem_evalSym_iff]
  constructor
  · rintro ⟨_, ⟨it, hit, rfl⟩, rfl, hd⟩
    rcases mem_evalSym_iff.mp hd with h1 | ⟨x, hx, hdx⟩
    · exact Or.inl ⟨it, hit, rfl, h1⟩
    · exact Or.inr ⟨x, ⟨it, hit, rfl, hx⟩, hdx⟩
  · rintro (⟨it, hit, rfl, hd⟩ | ⟨x, ⟨it, hit, rfl, hx⟩, hdx⟩)
    · exact ⟨_, ⟨it, hit, rfl⟩, rfl, mem_evalSym_iff.mpr (Or.inl hd)⟩
    · exact ⟨_, ⟨it, hit, rfl⟩, rfl, mem_evalSym_iff.mpr (Or.inr ⟨x, hx, hdx⟩)⟩

end LookaheadItems


end Papers.arxiv_1807_05555
