module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paola Quaglia, "Briefly on Bottom-up",
   arXiv:1807.05555, https://arxiv.org/abs/1807.05555. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_05555.Grammar
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto

/-!
# Semantic and Computable `FIRST` and `FOLLOW` Sets

This module formalizes `first(α)` and `follow(A)` from Section 2 (`sec:notation`, `main.tex`
lines 311–318) of Paola Quaglia, *Briefly on Bottom-up* (`arXiv:1807.05555`), together with
computable finite fixed-point evaluators and exact semantic equivalence theorems.

## Main definitions

* `Papers.arxiv_1807_05555.Nullable`, `DerivesHeadTerm`, `FirstTerm`, `Follow`: semantic
  derivation-based predicates.
* `Papers.arxiv_1807_05555.nullableNTs`, `isNullable`, `firstPairs`, `firstTerms`,
  `firstWithLookahead`, `firstWithLookaheadSet`, `followPairs`, `followSet`: computable `Finset`
  fixed points.

## Main results

* `Papers.arxiv_1807_05555.mem_nullableNTs_iff`, `isNullable_eq_true_iff`.
* `Papers.arxiv_1807_05555.mem_firstTerms_iff`, `mem_firstTerms_iff_firstTerm`.
* `Papers.arxiv_1807_05555.mem_followSet_iff_follow`.
* `Papers.arxiv_1807_05555.firstWithLookaheadSet_eq`.
-/

public section

namespace Papers.arxiv_1807_05555

section FirstFollow

variable {T : Type*}

/-- Semantic nullability: `α ⇒* ε`. -/
def Nullable (g : ContextFreeGrammar T) (α : List (Symbol T g.NT)) : Prop :=
  g.Derives α []

theorem nullable_iff (g : ContextFreeGrammar T) (α : List (Symbol T g.NT)) :
    Nullable g α ↔ g.Derives α [] := Iff.rfl

/-- Syntactic head-terminal derivation: `α ⇒* a γ` for some sentential suffix `γ`. -/
def DerivesHeadTerm (g : ContextFreeGrammar T) (α : List (Symbol T g.NT)) (a : T) : Prop :=
  ∃ γ : List (Symbol T g.NT), g.Derives α (Symbol.terminal a :: γ)

theorem derivesHeadTerm_iff (g : ContextFreeGrammar T) (α : List (Symbol T g.NT)) (a : T) :
    DerivesHeadTerm g α a ↔ ∃ γ : List (Symbol T g.NT), g.Derives α (Symbol.terminal a :: γ) :=
  Iff.rfl

/-- Semantic `FIRST` terminal membership (`main.tex` lines 311–314): `a` begins some terminal string
`w` such that `α ⇒* w`. -/
def FirstTerm (g : ContextFreeGrammar T) (α : List (Symbol T g.NT)) (a : T) : Prop :=
  ∃ w : List T, g.Derives α ((a :: w).map Symbol.terminal)

/-- Semantic characterization of `FirstTerm`. -/
theorem firstTerm_iff {g : ContextFreeGrammar T} {α : List (Symbol T g.NT)} {a : T} :
    FirstTerm g α a ↔ ∃ w : List T, g.Derives α ((a :: w).map Symbol.terminal) :=
  Iff.rfl

/-- Semantic `FOLLOW` membership (`d ∈ follow(A)`, `main.tex` lines 315–317): either `d = $` and
`S ⇒* α A γ` with `γ ⇒* ε`, or `d = a` and `S ⇒* α A γ` with `a ∈ first(γ)`. -/
def Follow (g : ContextFreeGrammar T) (A : g.NT) : Lookahead T → Prop
  | .eof => ∃ α γ : List (Symbol T g.NT),
      g.Derives [Symbol.nonterminal g.initial] (α ++ [Symbol.nonterminal A] ++ γ) ∧
      Nullable g γ
  | .terminal a => ∃ α γ : List (Symbol T g.NT),
      g.Derives [Symbol.nonterminal g.initial] (α ++ [Symbol.nonterminal A] ++ γ) ∧
      FirstTerm g γ a

/-- Active nonterminals of `g` (the start symbol and all rule inputs/outputs). -/
@[expose] def activeNTs (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Finset g.NT :=
  insert g.initial (g.rules.biUnion fun r ↦
    insert r.input (r.output.filterMap fun s ↦ match s with
      | .terminal _ => none
      | .nonterminal A => some A).toFinset)

/-- Active terminals occurring in the productions of `g`. -/
@[expose] def activeTerms [DecidableEq T] (g : ContextFreeGrammar T) :
    Finset T :=
  g.rules.biUnion fun r ↦
    (r.output.filterMap fun s ↦ match s with
      | .terminal a => some a
      | .nonterminal _ => none).toFinset

/-- Membership characterization for `activeTerms g`. -/
theorem mem_activeTerms_iff [DecidableEq T] {g : ContextFreeGrammar T} {a : T} :
    a ∈ activeTerms g ↔ ∃ r ∈ g.rules, Symbol.terminal a ∈ r.output := by
  simp only [activeTerms, Finset.mem_biUnion, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, X, hX, hmatch⟩
    cases X with
    | terminal b =>
      simp only [Option.some.injEq] at hmatch
      subst hmatch
      exact ⟨r, hr, hX⟩
    | nonterminal _ => simp at hmatch
  · rintro ⟨r, hr, hmem⟩
    exact ⟨r, hr, Symbol.terminal a, hmem, rfl⟩

/-- All lookahead symbols (`activeTerms g ∪ {$}`). -/
@[expose] def activeLookaheads [DecidableEq T] (g : ContextFreeGrammar T) :
    Finset (Lookahead T) :=
  insert Lookahead.eof ((activeTerms g).image Lookahead.terminal)

/-- Membership characterization for `activeLookaheads g`. -/
theorem mem_activeLookaheads_iff [DecidableEq T] {g : ContextFreeGrammar T} {d : Lookahead T} :
    d ∈ activeLookaheads g ↔ d = Lookahead.eof ∨ ∃ a ∈ activeTerms g, Lookahead.terminal a = d := by
  simp [activeLookaheads]

/-- One-step nullability expansion on a set of nullable nonterminals. -/
@[expose] def nullableStep (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (N : Finset g.NT) : Finset g.NT :=
  (g.rules.filter fun r ↦ r.output.all fun s ↦ match s with
    | .terminal _ => false
    | .nonterminal A => decide (A ∈ N)).image ContextFreeRule.input

/-- Computable set of nullable nonterminals of `g`. -/
@[expose] def nullableNTs (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Finset g.NT :=
  lfpFinset (activeNTs g) (nullableStep g) ∅

/-- Computable nullability test for a string of symbols `α`. -/
@[expose] def isNullable (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (α : List (Symbol T g.NT)) : Bool :=
  α.all fun s ↦ match s with
    | .terminal _ => false
    | .nonterminal A => decide (A ∈ nullableNTs g)

private theorem nullableStep_subset_activeNTs (g : ContextFreeGrammar T)
    [DecidableEq g.NT] (N : Finset g.NT) :
    nullableStep g N ⊆ activeNTs g := by
  intro A hA
  simp only [nullableStep, Finset.mem_image, Finset.mem_filter] at hA
  rcases hA with ⟨r, ⟨hr, _⟩, rfl⟩
  simp only [activeNTs, Finset.mem_insert, Finset.mem_biUnion]
  exact Or.inr ⟨r, hr, Or.inl rfl⟩

private theorem nullable_of_mem_nullableNTs (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {A : g.NT} (hA : A ∈ nullableNTs g) :
    Nullable g [Symbol.nonterminal A] := by
  classical
  let Tset : Finset g.NT := (activeNTs g).filter fun B ↦ Nullable g [Symbol.nonterminal B]
  have hsub : nullableNTs g ⊆ Tset := by
    apply lfpFinset_subset_of_closed _ (Finset.empty_subset _)
    intro s hs B hB
    have hBact : B ∈ activeNTs g := nullableStep_subset_activeNTs g s hB
    simp only [nullableStep, Finset.mem_image, Finset.mem_filter, List.all_eq_true] at hB
    rcases hB with ⟨r, ⟨hr, hall⟩, rfl⟩
    simp only [Tset, Finset.mem_filter]
    refine ⟨hBact, ?_⟩
    have hprod : g.Produces [Symbol.nonterminal r.input] r.output :=
      ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
    have hbody : g.Derives r.output [] := by
      have : ∀ l : List (Symbol T g.NT),
          (∀ X ∈ l, (match X with
            | .terminal _ => false
            | .nonterminal C => decide (C ∈ s)) = true) →
          g.Derives l [] := by
        intro l
        induction l with
        | nil => intro _; exact .refl _
        | cons X xs ih =>
          intro hX
          cases X with
          | terminal a =>
            have := hX (.terminal a) List.mem_cons_self
            simp at this
          | nonterminal C =>
            have hC : C ∈ s := of_decide_eq_true (hX (.nonterminal C) List.mem_cons_self)
            have hCnull : Nullable g [Symbol.nonterminal C] := (Finset.mem_filter.mp (hs hC)).2
            have hxs := ih (fun Y hY ↦ hX Y (List.mem_cons_of_mem _ hY))
            simpa using (hCnull.append_right xs).trans hxs
      exact this r.output hall
    exact hprod.trans_derives hbody
  exact (Finset.mem_filter.mp (hsub hA)).2

private theorem mem_nullableNTs_of_nullable (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {A : g.NT} (hA : Nullable g [Symbol.nonterminal A]) :
    A ∈ nullableNTs g := by
  have hclosed : nullableStep g (nullableNTs g) ⊆ nullableNTs g :=
    step_subset_lfpFinset (fun _ _ ↦ nullableStep_subset_activeNTs g _) (Finset.empty_subset _)
  suffices ∀ n {u : List (Symbol T g.NT)}, ProducesN g n u [] →
      ∀ X ∈ u, match X with
        | .terminal _ => False
        | .nonterminal B => B ∈ nullableNTs g by
    rcases derives_iff_exists_producesN.mp hA with ⟨n, hn⟩
    exact this n hn (.nonterminal A) List.mem_cons_self
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hn
    cases hn with
    | zero =>
      intro _ hmem
      cases hmem
    | @succ m _ mid _ hstep hrest =>
      rcases hstep with ⟨r, hr, hrew⟩
      rw [ContextFreeRule.rewrites_iff] at hrew
      rcases hrew with ⟨p, q, rfl, rfl⟩
      rw [List.append_assoc] at hrest
      rcases producesN_append hrest with ⟨n₁, n₂₃, v₁, v₂₃, hsum1, heq1, hp, h₂₃⟩
      have hv1 : v₁ = [] := (List.append_eq_nil_iff.mp heq1.symm).1
      have hv23 : v₂₃ = [] := (List.append_eq_nil_iff.mp heq1.symm).2
      subst hv1; subst hv23
      rcases producesN_append h₂₃ with ⟨n₂, n₃, v₂, v₃, hsum2, heq2, hbody, hq⟩
      have hv2 : v₂ = [] := (List.append_eq_nil_iff.mp heq2.symm).1
      have hv3 : v₃ = [] := (List.append_eq_nil_iff.mp heq2.symm).2
      subst hv2; subst hv3
      have hp' := ih n₁ (by omega) hp
      have hbody' := ih n₂ (by omega) hbody
      have hq' := ih n₃ (by omega) hq
      have hrin : r.input ∈ nullableNTs g := by
        apply hclosed
        simp only [nullableStep, Finset.mem_image, Finset.mem_filter, List.all_eq_true]
        refine ⟨r, ⟨hr, fun X hX ↦ ?_⟩, rfl⟩
        have hX' := hbody' X hX
        cases X with
        | terminal a => exact False.elim hX'
        | nonterminal C => exact decide_eq_true hX'
      intro X hX
      simp only [List.mem_append, List.mem_singleton] at hX
      rcases hX with (hXp | rfl) | hXq
      · exact hp' X hXp
      · exact hrin
      · exact hq' X hXq

/-- Exact equivalence between computable `nullableNTs` and semantic `Nullable`. -/
theorem mem_nullableNTs_iff (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {A : g.NT} :
    A ∈ nullableNTs g ↔ Nullable g [Symbol.nonterminal A] :=
  ⟨nullable_of_mem_nullableNTs g, mem_nullableNTs_of_nullable g⟩

/-- Exact equivalence between computable `isNullable g α` and semantic `Nullable g α`. -/
theorem isNullable_eq_true_iff (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {α : List (Symbol T g.NT)} :
    isNullable g α = true ↔ Nullable g α := by
  induction α with
  | nil => simp [isNullable, Nullable, ContextFreeGrammar.Derives.refl]
  | cons X xs ih =>
    simp only [isNullable, List.all_cons, Bool.and_eq_true] at ih ⊢
    cases X with
    | terminal a =>
      simp only [Bool.false_eq_true, false_and, false_iff, Nullable]
      intro h
      rw [← List.singleton_append, derives_append_iff] at h
      rcases h with ⟨v₁, v₂, heq, h₁, _⟩
      rw [derives_terminal_eq h₁] at heq
      cases heq
    | nonterminal A =>
      rw [decide_eq_true_iff, mem_nullableNTs_iff, ih]
      constructor
      · rintro ⟨hA, hxs⟩
        simpa [Nullable] using (hA.append_right xs).trans hxs
      · intro h
        rw [Nullable, ← List.singleton_append, derives_append_iff] at h
        rcases h with ⟨v₁, v₂, heq, h₁, h₂⟩
        have hv1 : v₁ = [] := (List.append_eq_nil_iff.mp heq.symm).1
        have hv2 : v₂ = [] := (List.append_eq_nil_iff.mp heq.symm).2
        subst hv1; subst hv2
        exact ⟨h₁, h₂⟩

/-- Helper scanning a rule body to collect `(lhs, a)` pairs for `firstPairStep`. -/
@[expose] def firstPairGo [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (F : Finset (g.NT × T)) (lhs : g.NT) : List (Symbol T g.NT) → Finset (g.NT × T)
  | [] => ∅
  | .terminal a :: _ => {(lhs, a)}
  | .nonterminal B :: rest =>
    let fromB := (F.filter (fun p ↦ p.1 = B)).image (fun p ↦ (lhs, p.2))
    if B ∈ nullableNTs g then fromB ∪ firstPairGo g F lhs rest else fromB

/-- One-step expansion of `(A, a)` pairs representing `a ∈ first(A)`. -/
@[expose] def firstPairStep [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (F : Finset (g.NT × T)) : Finset (g.NT × T) :=
  g.rules.biUnion fun r ↦ firstPairGo g F r.input r.output

/-- Computable set of all pairs `(A, a)` with `a ∈ first(A)`. -/
@[expose] def firstPairs [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Finset (g.NT × T) :=
  lfpFinset (activeNTs g ×ˢ activeTerms g) (firstPairStep g) ∅

/-- Computable `first(α) ∩ T` (terminals that can begin strings derived from `α`). -/
@[expose] def firstTerms [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    List (Symbol T g.NT) → Finset T
  | [] => ∅
  | .terminal a :: _ => {a}
  | .nonterminal B :: rest =>
    let fromB := ((firstPairs g).filter (fun p ↦ p.1 = B)).image Prod.snd
    if isNullable g [Symbol.nonterminal B] then fromB ∪ firstTerms g rest else fromB

/-- Computable `first(β d)` for a lookahead symbol `d` in an arbitrary lookahead alphabet `Λ`
(with `embed : T → Λ`, used both for `Lookahead T` in LR(1) and `SymLookahead T V` in LALR(1)). -/
@[expose] def firstWithLookahead [DecidableEq T] {Λ : Type*} [DecidableEq Λ]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] (embed : T → Λ)
    (β : List (Symbol T g.NT)) (d : Λ) : Finset Λ :=
  let base := (firstTerms g β).image embed
  if isNullable g β then insert d base else base

/-- Unfolding formula for `firstWithLookahead`. -/
theorem firstWithLookahead_eq [DecidableEq T] {Λ : Type*} [DecidableEq Λ]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] (embed : T → Λ)
    (β : List (Symbol T g.NT)) (d : Λ) :
    firstWithLookahead g embed β d =
      if isNullable g β then insert d ((firstTerms g β).image embed)
      else (firstTerms g β).image embed := rfl

/-- Membership characterization for `firstWithLookahead`. -/
theorem mem_firstWithLookahead_iff [DecidableEq T] {Λ : Type*} [DecidableEq Λ]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] (embed : T → Λ)
    {β : List (Symbol T g.NT)} {d x : Λ} :
    x ∈ firstWithLookahead g embed β d ↔
      (∃ a ∈ firstTerms g β, embed a = x) ∨ (isNullable g β = true ∧ x = d) := by
  simp only [firstWithLookahead]
  split_ifs with h
  · simp [h, or_comm]
  · simp [h]

/-- Computable `⋃_{d ∈ Δ} first(β d)` (used in Algorithm 3, line 862 of `main.tex`). -/
@[expose] def firstWithLookaheadSet [DecidableEq T] {Λ : Type*} [DecidableEq Λ]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] (embed : T → Λ)
    (β : List (Symbol T g.NT)) (Δ : Finset Λ) : Finset Λ :=
  Δ.biUnion (firstWithLookahead g embed β)

/-- Membership characterization for `firstWithLookaheadSet`. -/
theorem mem_firstWithLookaheadSet_iff [DecidableEq T] {Λ : Type*} [DecidableEq Λ]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] (embed : T → Λ)
    {β : List (Symbol T g.NT)} {Δ : Finset Λ} {x : Λ} :
    x ∈ firstWithLookaheadSet g embed β Δ ↔
      ∃ d ∈ Δ, x ∈ firstWithLookahead g embed β d := by
  simp [firstWithLookaheadSet]

private theorem firstPairGo_subset [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (F : Finset (g.NT × T)) (hF : F ⊆ activeNTs g ×ˢ activeTerms g)
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) :
    ∀ l : List (Symbol T g.NT), (∀ X ∈ l, X ∈ r.output) →
      firstPairGo g F r.input l ⊆ activeNTs g ×ˢ activeTerms g
  | [], _ => Finset.empty_subset _
  | .terminal a :: _, hsub => by
    intro p hp
    simp only [firstPairGo, Finset.mem_singleton] at hp
    subst hp
    rw [Finset.mem_product]
    refine ⟨?_, ?_⟩
    · simp only [activeNTs, Finset.mem_insert, Finset.mem_biUnion]
      exact Or.inr ⟨r, hr, Or.inl rfl⟩
    · simp only [activeTerms, Finset.mem_biUnion, List.mem_toFinset, List.mem_filterMap]
      exact ⟨r, hr, .terminal a, hsub _ List.mem_cons_self, rfl⟩
  | .nonterminal B :: rest, hsub => by
    have hfromB : (F.filter (fun p ↦ p.1 = B)).image (fun p ↦ (r.input, p.2)) ⊆
        activeNTs g ×ˢ activeTerms g := by
      intro p hp
      simp only [Finset.mem_image, Finset.mem_filter] at hp
      rcases hp with ⟨⟨B', a⟩, ⟨hmem, _⟩, rfl⟩
      rw [Finset.mem_product]
      refine ⟨?_, (Finset.mem_product.mp (hF hmem)).2⟩
      simp only [activeNTs, Finset.mem_insert, Finset.mem_biUnion]
      exact Or.inr ⟨r, hr, Or.inl rfl⟩
    simp only [firstPairGo]
    split_ifs
    · exact Finset.union_subset hfromB
        (firstPairGo_subset g F hF hr rest (fun X hX ↦ hsub X (List.mem_cons_of_mem _ hX)))
    · exact hfromB

private theorem firstPairStep_subset [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (F : Finset (g.NT × T)) (hF : F ⊆ activeNTs g ×ˢ activeTerms g) :
    firstPairStep g F ⊆ activeNTs g ×ˢ activeTerms g := by
  intro p hp
  simp only [firstPairStep, Finset.mem_biUnion] at hp
  rcases hp with ⟨r, hr, hmem⟩
  exact firstPairGo_subset g F hF hr r.output (fun _ h ↦ h) hmem

/-- Every terminal in `firstTerms g β` for any sublist/substring `β` of a rule body lies in
`activeTerms g`. -/
theorem firstTerms_subset_activeTerms_of_rule [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules)
    {β : List (Symbol T g.NT)} (hsub : ∀ X ∈ β, X ∈ r.output) :
    firstTerms g β ⊆ activeTerms g := by
  have hfp : firstPairs g ⊆ activeNTs g ×ˢ activeTerms g :=
    lfpFinset_subset_of_closed (firstPairStep_subset g) (Finset.empty_subset _)
  induction β with
  | nil => simp [firstTerms]
  | cons X xs ih =>
    cases X with
    | terminal a =>
      intro b hb
      simp only [firstTerms, Finset.mem_singleton] at hb
      subst hb
      exact mem_activeTerms_iff.mpr ⟨r, hr, hsub _ List.mem_cons_self⟩
    | nonterminal C =>
      have hfromC : ((firstPairs g).filter (fun p ↦ p.1 = C)).image Prod.snd ⊆ activeTerms g := by
        intro a ha
        simp only [Finset.mem_image, Finset.mem_filter] at ha
        rcases ha with ⟨p, ⟨hmem, _⟩, rfl⟩
        exact (Finset.mem_product.mp (hfp hmem)).2
      simp only [firstTerms]
      split_ifs
      · exact Finset.union_subset hfromC (ih fun Y hY ↦ hsub Y (List.mem_cons_of_mem _ hY))
      · exact hfromC

private theorem derivesHeadTerm_of_mem_firstPairGo [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {F : Finset (g.NT × T)}
    (hF : ∀ p ∈ F, DerivesHeadTerm g [Symbol.nonterminal p.1] p.2) {lhs : g.NT} :
    ∀ {l : List (Symbol T g.NT)} {p : g.NT × T},
      p ∈ firstPairGo g F lhs l → p.1 = lhs ∧ DerivesHeadTerm g l p.2
  | [], _, hp => by simp [firstPairGo] at hp
  | .terminal a :: rest, p, hp => by
    simp only [firstPairGo, Finset.mem_singleton] at hp
    subst hp
    exact ⟨rfl, rest, .refl _⟩
  | .nonterminal B :: rest, p, hp => by
    simp only [firstPairGo] at hp
    split_ifs at hp with hnull
    · rcases Finset.mem_union.mp hp with hfromB | hrest
      · simp only [Finset.mem_image, Finset.mem_filter] at hfromB
        rcases hfromB with ⟨⟨B', a⟩, ⟨hmem, rfl⟩, rfl⟩
        rcases hF _ hmem with ⟨γ, hγ⟩
        exact ⟨rfl, γ ++ rest, by simpa using hγ.append_right rest⟩
      · rcases derivesHeadTerm_of_mem_firstPairGo g hF hrest with ⟨h1, γ, hγ⟩
        have hBnull : Nullable g [Symbol.nonterminal B] := (mem_nullableNTs_iff g).mp hnull
        exact ⟨h1, γ, by simpa using (hBnull.append_right rest).trans hγ⟩
    · simp only [Finset.mem_image, Finset.mem_filter] at hp
      rcases hp with ⟨⟨B', a⟩, ⟨hmem, rfl⟩, rfl⟩
      rcases hF _ hmem with ⟨γ, hγ⟩
      exact ⟨rfl, γ ++ rest, by simpa using hγ.append_right rest⟩

private theorem derivesHeadTerm_of_mem_firstPairs [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {A : g.NT} {a : T} (h : (A, a) ∈ firstPairs g) :
    DerivesHeadTerm g [Symbol.nonterminal A] a := by
  classical
  let Tset : Finset (g.NT × T) :=
    (activeNTs g ×ˢ activeTerms g).filter fun p ↦ DerivesHeadTerm g [Symbol.nonterminal p.1] p.2
  have hsub : firstPairs g ⊆ Tset := by
    apply lfpFinset_subset_of_closed _ (Finset.empty_subset _)
    intro s hs p hp
    have hsU : s ⊆ activeNTs g ×ˢ activeTerms g := hs.trans (Finset.filter_subset _ _)
    have hpU : p ∈ activeNTs g ×ˢ activeTerms g := firstPairStep_subset g s hsU hp
    simp only [firstPairStep, Finset.mem_biUnion] at hp
    rcases hp with ⟨r, hr, hmem⟩
    have hF : ∀ q ∈ s, DerivesHeadTerm g [Symbol.nonterminal q.1] q.2 :=
      fun q hq ↦ (Finset.mem_filter.mp (hs hq)).2
    rcases derivesHeadTerm_of_mem_firstPairGo g hF hmem with ⟨hp1, γ, hγ⟩
    simp only [Tset, Finset.mem_filter]
    refine ⟨hpU, γ, ?_⟩
    rw [hp1]
    exact ContextFreeGrammar.Produces.trans_derives
      ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩ hγ
  exact (Finset.mem_filter.mp (hsub h)).2

private theorem mem_firstPairGo_of_head [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {F : Finset (g.NT × T)} {lhs : g.NT} {a : T} :
    ∀ {l : List (Symbol T g.NT)},
      (∃ l₁ l₂, l = l₁ ++ [Symbol.terminal a] ++ l₂ ∧ Nullable g l₁) ∨
      (∃ l₁ B l₂, l = l₁ ++ [Symbol.nonterminal B] ++ l₂ ∧ Nullable g l₁ ∧ (B, a) ∈ F) →
      (lhs, a) ∈ firstPairGo g F lhs l := by
  intro l
  induction l with
  | nil =>
    rintro (⟨l₁, l₂, heq, _⟩ | ⟨l₁, B, l₂, heq, _, _⟩)
    · cases l₁ <;> simp at heq
    · cases l₁ <;> simp at heq
  | cons X xs ih =>
    intro h
    cases X with
    | terminal b =>
      rcases h with ⟨l₁, l₂, heq, hnull⟩ | ⟨l₁, B, l₂, heq, hnull, _⟩
      · cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq,
            Symbol.terminal.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          simp [firstPairGo]
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          have : isNullable g (Symbol.terminal b :: ys) = true :=
            (isNullable_eq_true_iff g).mpr hnull
          simp [isNullable] at this
      · cases l₁ with
        | nil => simp at heq
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          have : isNullable g (Symbol.terminal b :: ys) = true :=
            (isNullable_eq_true_iff g).mpr hnull
          simp [isNullable] at this
    | nonterminal C =>
      simp only [firstPairGo]
      rcases h with ⟨l₁, l₂, heq, hnull⟩ | ⟨l₁, B, l₂, heq, hnull, hBF⟩
      · cases l₁ with
        | nil => simp at heq
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          have hnull' : isNullable g (Symbol.nonterminal C :: ys) = true :=
            (isNullable_eq_true_iff g).mpr hnull
          simp only [isNullable, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hnull'
          simp only [hnull'.1, ↓reduceIte]
          exact Finset.mem_union_right _
            (ih (Or.inl ⟨ys, l₂, rfl, (isNullable_eq_true_iff g).mp hnull'.2⟩))
      · cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          have hmem : (lhs, a) ∈ (F.filter (fun p ↦ p.1 = C)).image (fun p ↦ (lhs, p.2)) := by
            simp only [Finset.mem_image, Finset.mem_filter]
            exact ⟨(C, a), ⟨hBF, rfl⟩, rfl⟩
          split_ifs
          · exact Finset.mem_union_left _ hmem
          · exact hmem
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          have hnull' : isNullable g (Symbol.nonterminal C :: ys) = true :=
            (isNullable_eq_true_iff g).mpr hnull
          simp only [isNullable, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hnull'
          simp only [hnull'.1, ↓reduceIte]
          exact Finset.mem_union_right _
            (ih (Or.inr ⟨ys, B, l₂, rfl, (isNullable_eq_true_iff g).mp hnull'.2, hBF⟩))

private theorem mem_firstPairs_of_derivesHeadTerm [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {A : g.NT} {a : T} (h : DerivesHeadTerm g [Symbol.nonterminal A] a) :
    (A, a) ∈ firstPairs g := by
  have hclosed : firstPairStep g (firstPairs g) ⊆ firstPairs g :=
    step_subset_lfpFinset (firstPairStep_subset g) (Finset.empty_subset _)
  suffices ∀ n {u γ : List (Symbol T g.NT)},
      ProducesN g n u (Symbol.terminal a :: γ) →
      (∃ u₁ u₂, u = u₁ ++ [Symbol.terminal a] ++ u₂ ∧ Nullable g u₁) ∨
      (∃ u₁ B u₂, u = u₁ ++ [Symbol.nonterminal B] ++ u₂ ∧ Nullable g u₁ ∧
        (B, a) ∈ firstPairs g) by
    rcases h with ⟨γ, hγ⟩
    rcases derives_iff_exists_producesN.mp hγ with ⟨n, hn⟩
    rcases this n hn with ⟨u₁, u₂, heq, _⟩ | ⟨u₁, B, u₂, heq, _, hB⟩
    · cases u₁ <;> simp at heq
    · cases u₁ with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq,
          Symbol.nonterminal.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        exact hB
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at heq
        cases xs <;> simp at heq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u γ hn
    cases hn with
    | zero =>
      exact Or.inl ⟨[], γ, by simp, .refl _⟩
    | @succ m _ mid _ hstep hrest =>
      rcases hstep with ⟨r, hr, hrew⟩
      rw [ContextFreeRule.rewrites_iff] at hrew
      rcases hrew with ⟨p, q, rfl, rfl⟩
      rw [List.append_assoc] at hrest
      rcases producesN_append hrest with ⟨n₁, n₂₃, v₁, v₂₃, hsum1, heq1, hp, h₂₃⟩
      cases v₁ with
      | nil =>
        simp only [List.nil_append] at heq1
        rw [← heq1] at h₂₃
        have hpnull : Nullable g p := hp.toDerives
        rcases producesN_append h₂₃ with ⟨n₂, n₃, v₂, v₃, hsum2, heq2, hbody, hq⟩
        cases v₂ with
        | nil =>
          simp only [List.nil_append] at heq2
          rw [← heq2] at hq
          have hbodynull : Nullable g r.output := hbody.toDerives
          have hrnull : Nullable g [Symbol.nonterminal r.input] :=
            ContextFreeGrammar.Produces.trans_derives
              ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩ hbodynull
          have hpqnull : Nullable g (p ++ [Symbol.nonterminal r.input]) := by
            unfold Nullable at hpnull hrnull ⊢
            simpa using (hpnull.append_right [Symbol.nonterminal r.input]).trans hrnull
          rcases ih n₃ (by omega) hq with ⟨q₁, q₂, rfl, hq₁⟩ | ⟨q₁, B, q₂, rfl, hq₁, hB⟩
          · refine Or.inl ⟨p ++ [Symbol.nonterminal r.input] ++ q₁, q₂,
              by simp [List.append_assoc], ?_⟩
            unfold Nullable at hpqnull hq₁ ⊢
            simpa using (hpqnull.append_right q₁).trans hq₁
          · refine Or.inr ⟨p ++ [Symbol.nonterminal r.input] ++ q₁, B, q₂,
              by simp [List.append_assoc], ?_, hB⟩
            unfold Nullable at hpqnull hq₁ ⊢
            simpa using (hpqnull.append_right q₁).trans hq₁
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at heq2
          rcases heq2 with ⟨rfl, _⟩
          have hbody_ih := ih n₂ (by omega) hbody
          have hrfirst : (r.input, a) ∈ firstPairs g := by
            apply hclosed
            simp only [firstPairStep, Finset.mem_biUnion]
            exact ⟨r, hr, mem_firstPairGo_of_head g hbody_ih⟩
          exact Or.inr ⟨p, r.input, q, rfl, hpnull, hrfirst⟩
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at heq1
        rcases heq1 with ⟨rfl, _⟩
        rcases ih n₁ (by omega) hp with ⟨p₁, p₂, rfl, hp₁⟩ | ⟨p₁, B, p₂, rfl, hp₁, hB⟩
        · exact Or.inl ⟨p₁, p₂ ++ [Symbol.nonterminal r.input] ++ q,
            by simp [List.append_assoc], hp₁⟩
        · exact Or.inr ⟨p₁, B, p₂ ++ [Symbol.nonterminal r.input] ++ q,
            by simp [List.append_assoc], hp₁, hB⟩

/-- Exact unconditional characterization of `firstPairs g`. -/
theorem mem_firstPairs_iff [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {A : g.NT} {a : T} :
    (A, a) ∈ firstPairs g ↔ DerivesHeadTerm g [Symbol.nonterminal A] a :=
  ⟨derivesHeadTerm_of_mem_firstPairs g, mem_firstPairs_of_derivesHeadTerm g⟩

/-- Exact unconditional characterization of `firstTerms g α`. -/
theorem mem_firstTerms_iff [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {α : List (Symbol T g.NT)} {a : T} :
    a ∈ firstTerms g α ↔ DerivesHeadTerm g α a := by
  induction α with
  | nil =>
    simp only [firstTerms, Finset.notMem_empty, false_iff, DerivesHeadTerm, not_exists]
    intro γ h
    have : ([] : List (Symbol T g.NT)) = ([] : List T).map Symbol.terminal := rfl
    rw [this] at h
    have := derives_map_terminal_eq h
    cases this
  | cons X xs ih =>
    cases X with
    | terminal b =>
      simp only [firstTerms, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨xs, .refl _⟩
      · rintro ⟨γ, hγ⟩
        rw [← List.singleton_append, derives_append_iff] at hγ
        rcases hγ with ⟨v₁, v₂, heq, h₁, _⟩
        rw [derives_terminal_eq h₁] at heq
        simp only [List.singleton_append, List.cons.injEq, Symbol.terminal.injEq] at heq
        exact heq.1
    | nonterminal B =>
      simp only [firstTerms]
      have hfromB : a ∈ ((firstPairs g).filter (fun p ↦ p.1 = B)).image Prod.snd ↔
          DerivesHeadTerm g [Symbol.nonterminal B] a := by
        simp only [Finset.mem_image, Finset.mem_filter, Prod.exists, mem_firstPairs_iff]
        constructor
        · rintro ⟨B', a', ⟨h, rfl⟩, rfl⟩; exact h
        · intro h; exact ⟨B, a, ⟨h, rfl⟩, rfl⟩
      split_ifs with hnull
      · have hBnull : Nullable g [Symbol.nonterminal B] := (isNullable_eq_true_iff g).mp hnull
        rw [Finset.mem_union, hfromB, ih]
        constructor
        · rintro (⟨γ, hγ⟩ | ⟨γ, hγ⟩)
          · exact ⟨γ ++ xs, by simpa using hγ.append_right xs⟩
          · exact ⟨γ, by simpa using (hBnull.append_right xs).trans hγ⟩
        · rintro ⟨γ, hγ⟩
          rw [← List.singleton_append, derives_append_iff] at hγ
          rcases hγ with ⟨v₁, v₂, heq, h₁, h₂⟩
          cases v₁ with
          | nil =>
            simp only [List.nil_append] at heq
            rw [← heq] at h₂
            exact Or.inr ⟨γ, h₂⟩
          | cons y ys =>
            simp only [List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, _⟩
            exact Or.inl ⟨ys, h₁⟩
      · rw [hfromB]
        constructor
        · rintro ⟨γ, hγ⟩
          exact ⟨γ ++ xs, by simpa using hγ.append_right xs⟩
        · rintro ⟨γ, hγ⟩
          rw [← List.singleton_append, derives_append_iff] at hγ
          rcases hγ with ⟨v₁, v₂, heq, h₁, _⟩
          cases v₁ with
          | nil =>
            exact absurd ((isNullable_eq_true_iff g).mpr h₁) hnull
          | cons y ys =>
            simp only [List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, _⟩
            exact ⟨ys, h₁⟩

private theorem derives_terminal_of_derives_of_reduced {g : ContextFreeGrammar T}
    (hg : IsReduced g) {u v : List (Symbol T g.NT)} (hder : g.Derives u v)
    (hu : ∀ X ∈ u, ∃ w : List T, g.Derives [X] (w.map Symbol.terminal)) :
    ∀ X ∈ v, ∃ w : List T, g.Derives [X] (w.map Symbol.terminal) := by
  induction hder with
  | refl => exact hu
  | tail _ step ih =>
    rcases step with ⟨r, hr, hrew⟩
    rw [ContextFreeRule.rewrites_iff] at hrew
    rcases hrew with ⟨p, q, hpq, rfl⟩
    intro X hX
    simp only [List.mem_append] at hX
    rcases hX with (hXp | hXr) | hXq
    · exact ih X (by rw [hpq]; simp [hXp])
    · exact hg.derives_terminal_of_mem_output hr hXr
    · exact ih X (by rw [hpq]; simp [hXq])

/-- In a reduced grammar, `a ∈ firstTerms g α` is equivalent to the paper's semantic `FirstTerm`
for any string `α` of productive symbols (such as any sublist of a rule body). -/
theorem mem_firstTerms_iff_firstTerm [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g) {α : List (Symbol T g.NT)}
    (hprod : ∀ X ∈ α, ∃ w : List T, g.Derives [X] (w.map Symbol.terminal)) {a : T} :
    a ∈ firstTerms g α ↔ FirstTerm g α a := by
  rw [mem_firstTerms_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    have hγprod : ∀ X ∈ γ, ∃ w : List T, g.Derives [X] (w.map Symbol.terminal) := by
      intro X hX
      exact derives_terminal_of_derives_of_reduced hg hγ hprod X (List.mem_cons_of_mem _ hX)
    obtain ⟨w, hw⟩ := derives_terminal_of_forall_mem hγprod
    refine ⟨w, hγ.trans ?_⟩
    simpa using hw.append_left [Symbol.terminal a]
  · rintro ⟨w, hw⟩
    exact ⟨w.map Symbol.terminal, by simpa using hw⟩

/-- All splits `(B, β)` such that `l = α ++ [Symbol.nonterminal B] ++ β` for some `α`. -/
@[expose] def nonterminalSuffixes {N : Type*} :
    List (Symbol T N) → List (N × List (Symbol T N))
  | [] => []
  | .terminal _ :: rest => nonterminalSuffixes rest
  | .nonterminal B :: rest => (B, rest) :: nonterminalSuffixes rest

private theorem mem_nonterminalSuffixes_iff {N : Type*} {l : List (Symbol T N)}
    {B : N} {β : List (Symbol T N)} :
    (B, β) ∈ nonterminalSuffixes l ↔ ∃ α, l = α ++ [Symbol.nonterminal B] ++ β := by
  induction l with
  | nil =>
    simp only [nonterminalSuffixes, List.not_mem_nil, false_iff, not_exists]
    intro α h
    cases α <;> simp at h
  | cons X xs ih =>
    cases X with
    | terminal a =>
      simp only [nonterminalSuffixes, ih]
      constructor
      · rintro ⟨α, rfl⟩; exact ⟨.terminal a :: α, rfl⟩
      · rintro ⟨α, h⟩
        cases α with
        | nil => simp at h
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ⟨ys, h.2⟩
    | nonterminal C =>
      simp only [nonterminalSuffixes, List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨α, rfl⟩)
        · exact ⟨[], rfl⟩
        · exact ⟨.nonterminal C :: α, rfl⟩
      · rintro ⟨α, h⟩
        cases α with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at h
          exact Or.inl ⟨h.1.symm, h.2.symm⟩
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact Or.inr ⟨ys, h.2⟩

/-- One-step expansion of `(B, d)` pairs representing `d ∈ follow(B)`. -/
@[expose] def followPairStep [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (F : Finset (g.NT × Lookahead T)) : Finset (g.NT × Lookahead T) :=
  g.rules.biUnion fun r ↦
    (nonterminalSuffixes r.output).toFinset.biUnion fun ⟨B, β⟩ ↦
      let fromFirst := (firstTerms g β).image fun a ↦ (B, Lookahead.terminal a)
      if isNullable g β then
        fromFirst ∪ (F.filter (fun p ↦ p.1 = r.input)).image (fun p ↦ (B, p.2))
      else
        fromFirst

/-- Computable set of all pairs `(A, d)` with `d ∈ follow(A)`. -/
@[expose] def followPairs [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Finset (g.NT × Lookahead T) :=
  lfpFinset (activeNTs g ×ˢ activeLookaheads g) (followPairStep g) {(g.initial, Lookahead.eof)}

/-- Computable `follow(A) ⊆ T ∪ {$}` (Section 2, `sec:notation`, lines 315–317). -/
@[expose] def followSet [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] (A : g.NT) :
    Finset (Lookahead T) :=
  ((followPairs g).filter (fun p ↦ p.1 = A)).image Prod.snd

private theorem firstTerms_subset_activeTerms [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) :
    ∀ {l : List (Symbol T g.NT)}, (∀ X ∈ l, X ∈ r.output) → firstTerms g l ⊆ activeTerms g
  | [], _ => Finset.empty_subset _
  | .terminal a :: _, hsub => by
    intro b hb
    simp only [firstTerms, Finset.mem_singleton] at hb
    subst hb
    simp only [activeTerms, Finset.mem_biUnion, List.mem_toFinset, List.mem_filterMap]
    exact ⟨r, hr, .terminal b, hsub _ List.mem_cons_self, rfl⟩
  | .nonterminal B :: rest, hsub => by
    have hfp : firstPairs g ⊆ activeNTs g ×ˢ activeTerms g :=
      lfpFinset_subset_of_closed (firstPairStep_subset g) (Finset.empty_subset _)
    have hfromB : ((firstPairs g).filter (fun p ↦ p.1 = B)).image Prod.snd ⊆ activeTerms g := by
      intro a ha
      simp only [Finset.mem_image, Finset.mem_filter] at ha
      rcases ha with ⟨p, ⟨hmem, _⟩, rfl⟩
      exact (Finset.mem_product.mp (hfp hmem)).2
    simp only [firstTerms]
    split_ifs
    · exact Finset.union_subset hfromB
        (firstTerms_subset_activeTerms g hr (fun X hX ↦ hsub X (List.mem_cons_of_mem _ hX)))
    · exact hfromB

private theorem followPairStep_subset [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (F : Finset (g.NT × Lookahead T)) (hF : F ⊆ activeNTs g ×ˢ activeLookaheads g) :
    followPairStep g F ⊆ activeNTs g ×ˢ activeLookaheads g := by
  intro p hp
  simp only [followPairStep, Finset.mem_biUnion, List.mem_toFinset] at hp
  rcases hp with ⟨r, hr, ⟨B, β⟩, hsplit, hmem⟩
  rcases mem_nonterminalSuffixes_iff.mp hsplit with ⟨α, heq⟩
  have hBact : B ∈ activeNTs g := by
    simp only [activeNTs, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
      List.mem_filterMap]
    refine Or.inr ⟨r, hr, Or.inr ⟨.nonterminal B, ?_, rfl⟩⟩
    rw [heq]; simp
  have hβsub : ∀ X ∈ β, X ∈ r.output := by
    intro X hX; rw [heq]; simp [hX]
  have hfromFirst : (firstTerms g β).image (fun a ↦ (B, Lookahead.terminal a)) ⊆
      activeNTs g ×ˢ activeLookaheads g := by
    intro q hq
    simp only [Finset.mem_image] at hq
    rcases hq with ⟨a, ha, rfl⟩
    rw [Finset.mem_product]
    refine ⟨hBact, ?_⟩
    simp only [activeLookaheads, Finset.mem_insert, Finset.mem_image]
    exact Or.inr ⟨a, firstTerms_subset_activeTerms g hr hβsub ha, rfl⟩
  split_ifs at hmem
  · rcases Finset.mem_union.mp hmem with h1 | h2
    · exact hfromFirst h1
    · simp only [Finset.mem_image, Finset.mem_filter] at h2
      rcases h2 with ⟨q, ⟨hqF, _⟩, rfl⟩
      exact Finset.mem_product.mpr ⟨hBact, (Finset.mem_product.mp (hF hqF)).2⟩
  · exact hfromFirst hmem

/-- Helper locating an occurrence of `x` in `p ++ m ++ q`. -/
private theorem split_three_parts {α : Type*} {p m q a b : List α} {x : α}
    (heq : p ++ m ++ q = a ++ [x] ++ b) :
    (∃ p₂, p = a ++ [x] ++ p₂ ∧ b = p₂ ++ m ++ q) ∨
    (∃ m₁ m₂, m = m₁ ++ [x] ++ m₂ ∧ a = p ++ m₁ ∧ b = m₂ ++ q) ∨
    (∃ q₁, q = q₁ ++ [x] ++ b ∧ a = p ++ m ++ q₁) := by
  have hlen : a.length < (p ++ m ++ q).length := by
    rw [heq]; simp
  have hget : (p ++ m ++ q)[a.length]'hlen = x := by
    simp [heq]
  by_cases h1 : a.length < p.length
  · refine Or.inl ⟨p.drop (a.length + 1), ?_, ?_⟩
    · have hp_a : a = p.take a.length := by
        have := congrArg (List.take a.length) heq
        simpa [List.take_append_of_le_length (Nat.le_of_lt h1), List.take_left,
          List.append_assoc] using this.symm
      have hpx : p[a.length]'h1 = x := by
        simpa [List.getElem_append_left h1, List.append_assoc] using hget
      have := (List.take_append_drop a.length p).symm
      rw [List.drop_eq_getElem_cons h1, hpx, ← hp_a] at this
      simpa [List.append_assoc] using this
    · have := congrArg (List.drop (a.length + 1)) heq
      have hle : a.length + 1 ≤ p.length := h1
      simpa [List.drop_append_of_le_length hle, List.append_assoc] using this.symm
  · push Not at h1
    by_cases h2 : a.length < p.length + m.length
    · set k := a.length - p.length
      have hk : k < m.length := by omega
      refine Or.inr (Or.inl ⟨m.take k, m.drop (k + 1), ?_, ?_, ?_⟩)
      · have hmx : m[k]'hk = x := by
          have hget' : ((p ++ m) ++ q)[a.length]'hlen = x := hget
          rw [List.getElem_append_left (by simp [List.length_append]; omega),
            List.getElem_append_right h1] at hget'
          exact hget'
        have := (List.take_append_drop k m).symm
        rw [List.drop_eq_getElem_cons hk, hmx] at this
        simpa [List.append_assoc] using this
      · have := congrArg (List.take a.length) heq
        have hpm : a.length ≤ (p ++ m).length := by simp [List.length_append]; omega
        rw [List.take_append_of_le_length hpm, List.take_append,
          List.take_of_length_le h1] at this
        simpa [k, List.take_left, List.append_assoc] using this.symm
      · have := congrArg (List.drop (a.length + 1)) heq
        have hpm : a.length + 1 ≤ (p ++ m).length := by simp [List.length_append]; omega
        rw [List.drop_append_of_le_length hpm, List.drop_append,
          List.drop_of_length_le (by omega)] at this
        have hsub : a.length + 1 - p.length = k + 1 := by omega
        rw [hsub] at this
        simpa [List.append_assoc] using this.symm
    · push Not at h2
      set k := a.length - (p.length + m.length)
      have hlen' : a.length < p.length + m.length + q.length := by
        simp only [List.length_append] at hlen; omega
      have hk : k < q.length := by omega
      refine Or.inr (Or.inr ⟨q.take k, ?_, ?_⟩)
      · have hqx : q[k]'hk = x := by
          have hget' : ((p ++ m) ++ q)[a.length]'hlen = x := hget
          rw [List.getElem_append_right (by simp [List.length_append]; omega)] at hget'
          simpa [k, List.length_append] using hget'
        have hb : b = q.drop (k + 1) := by
          have := congrArg (List.drop (a.length + 1)) heq
          rw [List.drop_append,
            List.drop_of_length_le (by simp [List.length_append]; omega)] at this
          have hsub : a.length + 1 - (p ++ m).length = k + 1 := by
            simp [List.length_append]; omega
          rw [hsub] at this
          simpa [List.append_assoc] using this.symm
        have := (List.take_append_drop k q).symm
        rw [List.drop_eq_getElem_cons hk, hqx, ← hb] at this
        simpa [List.append_assoc] using this
      · have := congrArg (List.take a.length) heq
        rw [List.take_append, List.take_of_length_le (by simp [List.length_append]; omega)] at this
        have hsub : a.length - (p ++ m).length = k := by simp [List.length_append, k]
        rw [hsub] at this
        simpa [List.take_left, List.append_assoc] using this.symm

/-- Exact equivalence between computable `followSet g A` and semantic `Follow g A` for reduced
grammars (Section 2, `sec:notation`). -/
theorem mem_followSet_iff_follow [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hg : IsReduced g) {A : g.NT} {d : Lookahead T} :
    d ∈ followSet g A ↔ Follow g A d := by
  classical
  have hinitU : ({(g.initial, Lookahead.eof)} : Finset (g.NT × Lookahead T)) ⊆
      activeNTs g ×ˢ activeLookaheads g := by
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    exact Finset.mem_product.mpr ⟨by simp [activeNTs], by simp [activeLookaheads]⟩
  have hclosed : followPairStep g (followPairs g) ⊆ followPairs g :=
    step_subset_lfpFinset (followPairStep_subset g) hinitU
  have hmem_iff : d ∈ followSet g A ↔ (A, d) ∈ followPairs g := by
    simp only [followSet, Finset.mem_image, Finset.mem_filter, Prod.exists]
    constructor
    · rintro ⟨A', d', ⟨h, rfl⟩, rfl⟩; exact h
    · intro h; exact ⟨A, d, ⟨h, rfl⟩, rfl⟩
  rw [hmem_iff]
  constructor
  · intro hAd
    let Tset : Finset (g.NT × Lookahead T) :=
      (activeNTs g ×ˢ activeLookaheads g).filter fun p ↦ Follow g p.1 p.2
    have hsub : followPairs g ⊆ Tset := by
      apply lfpFinset_subset_of_closed
      · intro s hs p hp
        have hsU : s ⊆ activeNTs g ×ˢ activeLookaheads g := hs.trans (Finset.filter_subset _ _)
        have hpU := followPairStep_subset g s hsU hp
        simp only [Tset, Finset.mem_filter]
        refine ⟨hpU, ?_⟩
        simp only [followPairStep, Finset.mem_biUnion, List.mem_toFinset] at hp
        rcases hp with ⟨r, hr, ⟨B, β⟩, hsplit, hmem⟩
        rcases mem_nonterminalSuffixes_iff.mp hsplit with ⟨α, heq⟩
        have hβprod : ∀ X ∈ β, ∃ w : List T, g.Derives [X] (w.map Symbol.terminal) :=
          fun X hX ↦ hg.derives_terminal_of_mem_output hr (by rw [heq]; simp [hX])
        have hfromFirst : p ∈ (firstTerms g β).image (fun a ↦ (B, Lookahead.terminal a)) →
            Follow g p.1 p.2 := by
          intro h1
          simp only [Finset.mem_image] at h1
          rcases h1 with ⟨a, ha, rfl⟩
          obtain ⟨w₁, hw₁⟩ := (mem_firstTerms_iff_firstTerm g hg hβprod).mp ha
          rcases hg.reachable_of_mem_rules hr with ⟨p₀, q₀, _, w₂, hreach, _, hq₀⟩
          refine ⟨p₀ ++ α, β ++ q₀, ?_, w₁ ++ w₂, ?_⟩
          · have hrew : g.Produces (p₀ ++ [Symbol.nonterminal r.input] ++ q₀)
                (p₀ ++ r.output ++ q₀) :=
              ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r p₀ q₀⟩
            rw [heq] at hrew
            simpa [List.append_assoc] using hreach.trans_produces hrew
          · rw [derives_append_terminal_iff]
            exact ⟨a :: w₁, w₂, rfl, hw₁, hq₀⟩
        split_ifs at hmem with hnull
        · rcases Finset.mem_union.mp hmem with h1 | h2
          · exact hfromFirst h1
          · simp only [Finset.mem_image, Finset.mem_filter] at h2
            rcases h2 with ⟨⟨C, d'⟩, ⟨hmemS, rfl⟩, rfl⟩
            have hfol : Follow g r.input d' := (Finset.mem_filter.mp (hs hmemS)).2
            have hβnull : Nullable g β := (isNullable_eq_true_iff g).mp hnull
            cases d' with
            | eof =>
              rcases hfol with ⟨p₀, q₀, hreach, hq₀⟩
              refine ⟨p₀ ++ α, β ++ q₀, ?_, ?_⟩
              · have hrew : g.Produces (p₀ ++ [Symbol.nonterminal r.input] ++ q₀)
                    (p₀ ++ r.output ++ q₀) :=
                  ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r p₀ q₀⟩
                rw [heq] at hrew
                simpa [List.append_assoc] using hreach.trans_produces hrew
              · simpa [Nullable] using (hβnull.append_right q₀).trans hq₀
            | terminal a =>
              rcases hfol with ⟨p₀, q₀, hreach, w, hw⟩
              refine ⟨p₀ ++ α, β ++ q₀, ?_, w, ?_⟩
              · have hrew : g.Produces (p₀ ++ [Symbol.nonterminal r.input] ++ q₀)
                    (p₀ ++ r.output ++ q₀) :=
                  ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r p₀ q₀⟩
                rw [heq] at hrew
                simpa [List.append_assoc] using hreach.trans_produces hrew
              · simpa using (hβnull.append_right q₀).trans hw
        · exact hfromFirst hmem
      · intro p hp
        simp only [Finset.mem_singleton] at hp
        subst hp
        simp only [Tset, Finset.mem_filter]
        exact ⟨hinitU (Finset.mem_singleton_self _), [], [], .refl _, .refl _⟩
    exact (Finset.mem_filter.mp (hsub hAd)).2
  · have hgen : ∀ {s : List (Symbol T g.NT)}, g.Derives [Symbol.nonterminal g.initial] s →
        ∀ {α γ : List (Symbol T g.NT)} {B : g.NT},
          s = α ++ [Symbol.nonterminal B] ++ γ →
          (Nullable g γ → (B, Lookahead.eof) ∈ followPairs g) ∧
          (∀ a : T, FirstTerm g γ a → (B, Lookahead.terminal a) ∈ followPairs g) := by
      intro s hder
      induction hder with
      | refl =>
        intro α γ B heq
        cases α with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          refine ⟨fun _ ↦ subset_lfpFinset _ _ _ (Finset.mem_singleton_self _), fun a ⟨w, hw⟩ ↦ ?_⟩
          have : ([] : List (Symbol T g.NT)) = ([] : List T).map Symbol.terminal := rfl
          rw [this] at hw
          have := derives_map_terminal_eq hw
          cases this
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at heq
          cases xs <;> simp at heq
      | tail _ step ih =>
        intro α γ B heq
        rcases step with ⟨r, hr, hrew⟩
        rw [ContextFreeRule.rewrites_iff] at hrew
        rcases hrew with ⟨p, q, rfl, hmid⟩
        rw [hmid] at heq
        rcases split_three_parts heq with
          ⟨p₂, rfl, rfl⟩ | ⟨μ, β, hrout, rfl, rfl⟩ | ⟨q₁, rfl, rfl⟩
        · have hstep' : g.Produces (p₂ ++ [Symbol.nonterminal r.input] ++ q)
              (p₂ ++ r.output ++ q) :=
            ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r p₂ q⟩
          have hih := ih (α := α) (γ := p₂ ++ [Symbol.nonterminal r.input] ++ q) (B := B)
            (by simp [List.append_assoc])
          refine ⟨fun hnull ↦ hih.1 (hstep'.trans_derives hnull),
            fun a ⟨w, hw⟩ ↦ hih.2 a ⟨w, hstep'.trans_derives hw⟩⟩
        · have hih := ih (α := p) (γ := q) (B := r.input) rfl
          have hsplit : (B, β) ∈ nonterminalSuffixes r.output :=
            mem_nonterminalSuffixes_iff.mpr ⟨μ, hrout⟩
          refine ⟨fun hnull ↦ ?_, fun a ⟨w, hw⟩ ↦ ?_⟩
          · rw [Nullable, derives_append_iff] at hnull
            rcases hnull with ⟨v₁, v₂, hnil, hβ, hq⟩
            have hv1 : v₁ = [] := (List.append_eq_nil_iff.mp hnil.symm).1
            have hv2 : v₂ = [] := (List.append_eq_nil_iff.mp hnil.symm).2
            subst hv1; subst hv2
            have hrfol := hih.1 hq
            apply hclosed
            simp only [followPairStep, Finset.mem_biUnion, List.mem_toFinset]
            refine ⟨r, hr, (B, β), hsplit, ?_⟩
            have hβt : isNullable g β = true := (isNullable_eq_true_iff g).mpr hβ
            simp only [hβt, ↓reduceIte]
            refine Finset.mem_union_right _ ?_
            simp only [Finset.mem_image, Finset.mem_filter]
            exact ⟨(r.input, .eof), ⟨hrfol, rfl⟩, rfl⟩
          · rw [derives_append_terminal_iff] at hw
            rcases hw with ⟨w₁, w₂, heqw, hβ, hq⟩
            cases w₁ with
            | nil =>
              simp only [List.nil_append] at heqw
              subst heqw
              have hrfol := hih.2 a ⟨w, hq⟩
              apply hclosed
              simp only [followPairStep, Finset.mem_biUnion, List.mem_toFinset]
              refine ⟨r, hr, (B, β), hsplit, ?_⟩
              have hβt : isNullable g β = true := (isNullable_eq_true_iff g).mpr hβ
              simp only [hβt, ↓reduceIte]
              refine Finset.mem_union_right _ ?_
              simp only [Finset.mem_image, Finset.mem_filter]
              exact ⟨(r.input, .terminal a), ⟨hrfol, rfl⟩, rfl⟩
            | cons b w₁' =>
              simp only [List.cons_append, List.cons.injEq] at heqw
              rcases heqw with ⟨rfl, _⟩
              have ha : a ∈ firstTerms g β :=
                (mem_firstTerms_iff g).mpr ⟨w₁'.map Symbol.terminal, by simpa using hβ⟩
              apply hclosed
              simp only [followPairStep, Finset.mem_biUnion, List.mem_toFinset]
              refine ⟨r, hr, (B, β), hsplit, ?_⟩
              have hmem1 : (B, Lookahead.terminal a) ∈
                  (firstTerms g β).image (fun c ↦ (B, Lookahead.terminal c)) :=
                Finset.mem_image.mpr ⟨a, ha, rfl⟩
              split_ifs
              · exact Finset.mem_union_left _ hmem1
              · exact hmem1
        · exact ih (α := p ++ [Symbol.nonterminal r.input] ++ q₁) (γ := γ) (B := B)
            (by simp [List.append_assoc])
    cases d with
    | eof =>
      rintro ⟨α, γ, hreach, hnull⟩
      exact (hgen hreach rfl).1 hnull
    | terminal a =>
      rintro ⟨α, γ, hreach, hfirst⟩
      exact (hgen hreach rfl).2 a hfirst

/-- `firstWithLookaheadSet` commutes with an evaluation map when the lookahead set is nonempty. -/
theorem firstWithLookaheadSet_eq [DecidableEq T] {Λ : Type*} [DecidableEq Λ]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] (embed : T → Λ)
    (β : List (Symbol T g.NT)) {Δ : Finset Λ} (hΔ : Δ.Nonempty) :
    firstWithLookaheadSet g embed β Δ =
      if isNullable g β then (firstTerms g β).image embed ∪ Δ
      else (firstTerms g β).image embed := by
  ext x
  simp only [firstWithLookaheadSet, firstWithLookahead, Finset.mem_biUnion]
  split_ifs with hnull
  · simp only [Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨d, hd, rfl | hx⟩
      · exact Or.inr hd
      · exact Or.inl hx
    · rintro (hx | hx)
      · rcases hΔ with ⟨d, hd⟩
        exact ⟨d, hd, Or.inr hx⟩
      · exact ⟨x, hx, Or.inl rfl⟩
  · constructor
    · rintro ⟨_, _, hx⟩; exact hx
    · intro hx
      rcases hΔ with ⟨d, hd⟩
      exact ⟨d, hd, hx⟩

/-- `$` always belongs to `followSet g g.initial`. -/
theorem eof_mem_followSet_initial [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    Lookahead.eof ∈ followSet g g.initial := by
  simp only [followSet, Finset.mem_image, Finset.mem_filter]
  exact ⟨(g.initial, Lookahead.eof),
    ⟨subset_lfpFinset _ _ _ (Finset.mem_singleton_self _), rfl⟩, rfl⟩

/-- If `A → α B β ∈ 𝒫` and `a ∈ firstTerms g β`, then `a ∈ followSet g B`. -/
theorem terminal_mem_followSet_of_firstTerms [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules)
    {α β : List (Symbol T g.NT)} {B : g.NT}
    (hrout : r.output = α ++ [Symbol.nonterminal B] ++ β)
    {a : T} (ha : a ∈ firstTerms g β) :
    Lookahead.terminal a ∈ followSet g B := by
  have hinitU : ({(g.initial, Lookahead.eof)} : Finset (g.NT × Lookahead T)) ⊆
      activeNTs g ×ˢ activeLookaheads g := by
    intro p hp
    simp only [Finset.mem_singleton] at hp; subst hp
    exact Finset.mem_product.mpr ⟨by simp [activeNTs], by simp [activeLookaheads]⟩
  have hclosed : followPairStep g (followPairs g) ⊆ followPairs g :=
    step_subset_lfpFinset (followPairStep_subset g) hinitU
  have hpair : (B, Lookahead.terminal a) ∈ followPairs g := by
    apply hclosed
    simp only [followPairStep, Finset.mem_biUnion, List.mem_toFinset]
    refine ⟨r, hr, (B, β), mem_nonterminalSuffixes_iff.mpr ⟨α, hrout⟩, ?_⟩
    have hmem : (B, Lookahead.terminal a) ∈
        (firstTerms g β).image (fun c ↦ (B, Lookahead.terminal c)) :=
      Finset.mem_image.mpr ⟨a, ha, rfl⟩
    split_ifs
    · exact Finset.mem_union_left _ hmem
    · exact hmem
  simp only [followSet, Finset.mem_image, Finset.mem_filter]
  exact ⟨(B, Lookahead.terminal a), ⟨hpair, rfl⟩, rfl⟩

/-- If `A → α B β ∈ 𝒫`, `β` is nullable, and `d ∈ followSet g A`, then `d ∈ followSet g B`. -/
theorem mem_followSet_of_nullable [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules)
    {α β : List (Symbol T g.NT)} {B : g.NT}
    (hrout : r.output = α ++ [Symbol.nonterminal B] ++ β)
    (hnull : isNullable g β = true) {d : Lookahead T} (hd : d ∈ followSet g r.input) :
    d ∈ followSet g B := by
  have hinitU : ({(g.initial, Lookahead.eof)} : Finset (g.NT × Lookahead T)) ⊆
      activeNTs g ×ˢ activeLookaheads g := by
    intro p hp
    simp only [Finset.mem_singleton] at hp; subst hp
    exact Finset.mem_product.mpr ⟨by simp [activeNTs], by simp [activeLookaheads]⟩
  have hclosed : followPairStep g (followPairs g) ⊆ followPairs g :=
    step_subset_lfpFinset (followPairStep_subset g) hinitU
  simp only [followSet, Finset.mem_image, Finset.mem_filter] at hd ⊢
  rcases hd with ⟨⟨A', d'⟩, ⟨hmem, rfl⟩, rfl⟩
  refine ⟨(B, d'), ⟨?_, rfl⟩, rfl⟩
  apply hclosed
  simp only [followPairStep, Finset.mem_biUnion, List.mem_toFinset]
  refine ⟨r, hr, (B, β), mem_nonterminalSuffixes_iff.mpr ⟨α, hrout⟩, ?_⟩
  simp only [hnull, ↓reduceIte]
  refine Finset.mem_union_right _ ?_
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨(r.input, d'), ⟨hmem, rfl⟩, rfl⟩

end FirstFollow

end Papers.arxiv_1807_05555
