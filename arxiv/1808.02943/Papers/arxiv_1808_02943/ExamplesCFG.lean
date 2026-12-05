module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dagnino, "Coaxioms: flexible
   coinductive definitions by inference systems", arXiv:1808.02943v4,
   https://arxiv.org/abs/1808.02943v4, DOI: https://doi.org/10.23638/LMCS-15(1:26)2019. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1808_02943.InferenceSystems

/-!
# Context-Free Grammar `first` Sets via Coaxioms

This module formalizes the context-free grammar `first` set example from Section 2.1 of Francesco
Dagnino's paper *Coaxioms: flexible coinductive definitions by inference systems*
(`arXiv:1808.02943v4`, DOI `10.23638/LMCS-15(1:26)2019`), under standard Lean axioms.

## Main declarations

- **Context-free grammars**: `CFG`, `CFG.Step`, `CFG.Derives`, `CFG.DerivesN`, `CFG.Nullable`,
  and `CFG.firstSet`, with splitting and decomposition lemmas (`CFG.derives_append_iff`,
  `CFG.firstSet_singleton_inr`, `CFG.firstSet_cons_inr_of_not_nullable`,
  `CFG.firstSet_cons_inr_of_nullable`).
- **Coaxiomatic inference system**: `firstRules`, `firstCoaxioms`, `first_soundness`,
  `first_completeness_of_finite`, `mem_gen_firstRules_iff_of_finite`, and `mem_gen_firstRules_iff`.

## Source correspondence

- `coaxioms.tex` (`arXiv:1808.02943v4`, §2.1, lines `185-233`): CFG `first(α, F)` rules and
  coaxioms (with the recursive `A α` rules guarded by `α ≠ []` so single nonterminals `[A]` use
  the production rule, and completeness stated for finite `G.firstSet α` / `[Finite T]`; see
  `README.md` `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1808_02943

open Function Set

/-! ### Context-Free Grammar `first(α, F)` -/

section CFGFirst

/-- A context-free grammar with terminal type `T`, nonterminal type `N`, and production map
`productions : N → Set (List (T ⊕ N))`. -/
structure CFG (T N : Type*) where
  /-- Production rules associated to each nonterminal `A : N`. -/
  productions : N → Set (List (T ⊕ N))

namespace CFG

variable {T N : Type*} (G : CFG T N)

/-- One-step context-free derivation relation `α → β`. -/
def Step (γ₁ γ₂ : List (T ⊕ N)) : Prop :=
  ∃ (u v : List (T ⊕ N)) (A : N) (β : List (T ⊕ N)),
    β ∈ G.productions A ∧ γ₁ = u ++ [Sum.inr A] ++ v ∧ γ₂ = u ++ β ++ v

/-- Unfolding lemma for `CFG.Step`. -/
theorem step_def {γ₁ γ₂ : List (T ⊕ N)} : G.Step γ₁ γ₂ ↔
    ∃ (u v : List (T ⊕ N)) (A : N) (β : List (T ⊕ N)),
      β ∈ G.productions A ∧ γ₁ = u ++ [Sum.inr A] ++ v ∧ γ₂ = u ++ β ++ v := Iff.rfl

/-- Reflexive-transitive closure of `CFG.Step`, written `α →* β`. -/
def Derives (γ₁ γ₂ : List (T ⊕ N)) : Prop := Relation.ReflTransGen G.Step γ₁ γ₂

/-- Unfolding lemma for `CFG.Derives`. -/
theorem derives_def {γ₁ γ₂ : List (T ⊕ N)} :
    G.Derives γ₁ γ₂ ↔ Relation.ReflTransGen G.Step γ₁ γ₂ := Iff.rfl

/-- Step-indexed context-free derivation relation `α →^k β`. -/
inductive DerivesN : ℕ → List (T ⊕ N) → List (T ⊕ N) → Prop
  | zero (α : List (T ⊕ N)) : DerivesN 0 α α
  | succ {k : ℕ} {α β γ : List (T ⊕ N)} : G.Step α β → DerivesN k β γ → DerivesN (k + 1) α γ

/-- `G.Derives γ₁ γ₂` holds iff `G.DerivesN k γ₁ γ₂` for some `k : ℕ`. -/
theorem derives_iff_exists_derivesN {γ₁ γ₂ : List (T ⊕ N)} :
    G.Derives γ₁ γ₂ ↔ ∃ k : ℕ, G.DerivesN k γ₁ γ₂ := by
  constructor
  · intro h; induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, DerivesN.zero _⟩
    | head hstep _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, DerivesN.succ hstep hk⟩
  · rintro ⟨k, hk⟩; induction hk with
    | zero _ => exact Relation.ReflTransGen.refl
    | succ hstep _ ih => exact Relation.ReflTransGen.head hstep ih

/-- Concatenation of `DerivesN` derivations adds step counts. -/
theorem derivesN_append {k₁ k₂ : ℕ} {γ₁ ζ₁ γ₂ ζ₂ : List (T ⊕ N)}
    (h₁ : G.DerivesN k₁ γ₁ ζ₁) (h₂ : G.DerivesN k₂ γ₂ ζ₂) :
    G.DerivesN (k₁ + k₂) (γ₁ ++ γ₂) (ζ₁ ++ ζ₂) := by
  induction h₁ with
  | zero α => induction h₂ with
    | zero _ => simpa using DerivesN.zero _
    | succ hstep _ ih => obtain ⟨u, v, A, β, hprod, rfl, rfl⟩ := hstep
                         exact DerivesN.succ ⟨α ++ u, v, A, β, hprod, by simp [List.append_assoc],
                           by simp [List.append_assoc]⟩ ih
  | succ hstep _ ih =>
    obtain ⟨u, v, A, β, hprod, rfl, rfl⟩ := hstep; rw [Nat.add_right_comm]
    exact DerivesN.succ ⟨u, v ++ γ₂, A, β, hprod, by simp [List.append_assoc],
      by simp [List.append_assoc]⟩ ih

/-- A nonterminal `A` is nullable if `[Sum.inr A]` derives `[]`. -/
def Nullable (A : N) : Prop := G.Derives [Sum.inr A] []

/-- Unfolding lemma for `CFG.Nullable`. -/
theorem nullable_def (A : N) : G.Nullable A ↔ G.Derives [Sum.inr A] [] := Iff.rfl

/-- The set `first(α)` of initial terminal symbols derivable from `α`. -/
def firstSet (α : List (T ⊕ N)) : Set T :=
  {σ : T | ∃ β : List (T ⊕ N), G.Derives α (Sum.inl σ :: β)}

/-- Unfolding lemma for `CFG.firstSet`. -/
theorem firstSet_def (α : List (T ⊕ N)) :
    G.firstSet α = {σ : T | ∃ β : List (T ⊕ N), G.Derives α (Sum.inl σ :: β)} := rfl

/-- Membership in `CFG.firstSet`. -/
@[simp, grind =] lemma mem_firstSet_iff {α : List (T ⊕ N)} {σ : T} :
    σ ∈ G.firstSet α ↔ ∃ β : List (T ⊕ N), G.Derives α (Sum.inl σ :: β) := Iff.rfl

private lemma step_append_split_aux (u v : List (T ⊕ N)) (A : N) (β : List (T ⊕ N))
    (hprod : β ∈ G.productions A) :
    ∀ (γ₁ γ₂ : List (T ⊕ N)), γ₁ ++ γ₂ = u ++ [Sum.inr A] ++ v →
      (∃ γ₁', G.Step γ₁ γ₁' ∧ u ++ β ++ v = γ₁' ++ γ₂) ∨
      (∃ γ₂', G.Step γ₂ γ₂' ∧ u ++ β ++ v = γ₁ ++ γ₂') := by
  induction u with
  | nil => intro γ₁ γ₂ heq; cases γ₁ with
    | nil => exact Or.inr ⟨β ++ v, ⟨[], v, A, β, hprod, by simpa using heq, rfl⟩, rfl⟩
    | cons x γ₁' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact Or.inl ⟨β ++ γ₁', ⟨[], γ₁', A, β, hprod, rfl, rfl⟩, by simp [List.append_assoc]⟩
  | cons a u' ih => intro γ₁ γ₂ heq; cases γ₁ with
    | nil => exact Or.inr ⟨a :: u' ++ β ++ v, ⟨a :: u', v, A, β, hprod,
        by simpa [List.append_assoc] using heq, by simp [List.append_assoc]⟩, by simp⟩
    | cons x γ₁' =>
      simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, heq'⟩ := heq
      rcases ih γ₁' γ₂ heq' with ⟨_, ⟨u₁, v₁, B, β₁, hp₁, rfl, rfl⟩, hδ⟩ | ⟨γ₂', h₂, hδ⟩
      · exact Or.inl ⟨x :: u₁ ++ β₁ ++ v₁, ⟨x :: u₁, v₁, B, β₁, hp₁, rfl, rfl⟩,
          by simpa [List.append_assoc] using congrArg (List.cons x) hδ⟩
      · exact Or.inr ⟨γ₂', h₂, by simpa [List.append_assoc] using congrArg (List.cons x) hδ⟩

/-- Splitting a step-bounded derivation of a concatenation `γ₁ ++ γ₂`. -/
theorem derivesN_append_iff {k : ℕ} {γ₁ γ₂ ζ : List (T ⊕ N)} :
    G.DerivesN k (γ₁ ++ γ₂) ζ ↔ ∃ k₁ k₂ ζ₁ ζ₂, k₁ + k₂ = k ∧ ζ = ζ₁ ++ ζ₂ ∧
      G.DerivesN k₁ γ₁ ζ₁ ∧ G.DerivesN k₂ γ₂ ζ₂ := by
  constructor
  · intro h; induction k generalizing γ₁ γ₂ with
    | zero => cases h; exact ⟨0, 0, γ₁, γ₂, rfl, rfl, DerivesN.zero γ₁, DerivesN.zero γ₂⟩
    | succ k ih => cases h with
      | succ hstep hrest =>
        obtain ⟨u, v, A, β, hprod, heq, rfl⟩ := hstep
        rcases G.step_append_split_aux u v A β hprod γ₁ γ₂ heq with
          ⟨γ₁', h1, hδ⟩ | ⟨γ₂', h2, hδ⟩
        · rw [hδ] at hrest; obtain ⟨k₁, k₂, ζ₁, ζ₂, hsum, rfl, hd1, hd2⟩ := ih hrest
          exact ⟨k₁ + 1, k₂, ζ₁, ζ₂, by omega, rfl, DerivesN.succ h1 hd1, hd2⟩
        · rw [hδ] at hrest; obtain ⟨k₁, k₂, ζ₁, ζ₂, hsum, rfl, hd1, hd2⟩ := ih hrest
          exact ⟨k₁, k₂ + 1, ζ₁, ζ₂, by omega, rfl, hd1, DerivesN.succ h2 hd2⟩
  · rintro ⟨k₁, k₂, ζ₁, ζ₂, rfl, rfl, hd1, hd2⟩; exact G.derivesN_append hd1 hd2

/-- Splitting a `Derives` derivation of a concatenation `γ₁ ++ γ₂`. -/
theorem derives_append_iff {γ₁ γ₂ ζ : List (T ⊕ N)} :
    G.Derives (γ₁ ++ γ₂) ζ ↔ ∃ ζ₁ ζ₂, ζ = ζ₁ ++ ζ₂ ∧ G.Derives γ₁ ζ₁ ∧ G.Derives γ₂ ζ₂ := by
  constructor
  · intro h; obtain ⟨k, hk⟩ := G.derives_iff_exists_derivesN.mp h
    obtain ⟨k₁, k₂, ζ₁, ζ₂, _, hζ, hd1, hd2⟩ := G.derivesN_append_iff.mp hk
    exact ⟨ζ₁, ζ₂, hζ, G.derives_iff_exists_derivesN.mpr ⟨k₁, hd1⟩,
      G.derives_iff_exists_derivesN.mpr ⟨k₂, hd2⟩⟩
  · rintro ⟨ζ₁, ζ₂, rfl, h1, h2⟩
    obtain ⟨k₁, hk₁⟩ := G.derives_iff_exists_derivesN.mp h1
    obtain ⟨k₂, hk₂⟩ := G.derives_iff_exists_derivesN.mp h2
    exact G.derives_iff_exists_derivesN.mpr ⟨k₁ + k₂, G.derivesN_append hk₁ hk₂⟩

/-- `[]` derives only `[]`. -/
@[simp] theorem derives_nil_iff {ζ : List (T ⊕ N)} : G.Derives [] ζ ↔ ζ = [] := by
  constructor
  · intro h; cases h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ => obtain ⟨_, _, _, _, _, heq, _⟩ := hstep; simp at heq
  · rintro rfl; exact Relation.ReflTransGen.refl

/-- `firstSet [] = ∅`. -/
@[simp] theorem firstSet_nil : G.firstSet [] = ∅ := by ext σ; simp

private lemma step_cons_inl {σ : T} {α ζ : List (T ⊕ N)} (h : G.Step (Sum.inl σ :: α) ζ) :
    ∃ α', ζ = Sum.inl σ :: α' := by
  obtain ⟨u, v, A, β, _, heq, rfl⟩ := h; cases u with
  | nil => simp at heq
  | cons x u' =>
    have hx : Sum.inl σ = x := (List.cons.inj heq).1; subst hx; exact ⟨u' ++ β ++ v, rfl⟩

/-- A string starting with `Sum.inl σ` preserves its initial terminal along `Derives`. -/
theorem derives_cons_inl {σ : T} {α ζ : List (T ⊕ N)} (h : G.Derives (Sum.inl σ :: α) ζ) :
    ∃ α', ζ = Sum.inl σ :: α' := by
  generalize hγ : Sum.inl σ :: α = γ at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing α with
  | refl => exact ⟨α, hγ.symm⟩
  | head hstep _ ih => subst hγ; obtain ⟨α', rfl⟩ := G.step_cons_inl hstep; exact ih rfl

/-- `firstSet (Sum.inl σ :: α) = {σ}`. -/
@[simp] theorem firstSet_cons_inl (σ : T) (α : List (T ⊕ N)) :
    G.firstSet (Sum.inl σ :: α) = {σ} := by
  ext τ; simp only [mem_firstSet_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨β, hder⟩; obtain ⟨_, heq⟩ := G.derives_cons_inl hder
    exact Sum.inl.inj (List.cons.inj heq).1
  · rintro rfl; exact ⟨α, Relation.ReflTransGen.refl⟩

/-- One step from `[Sum.inr A]` yields a production body `β ∈ G.productions A`. -/
theorem step_singleton_inr_iff {A : N} {ζ : List (T ⊕ N)} :
    G.Step [Sum.inr A] ζ ↔ ζ ∈ G.productions A := by
  constructor
  · rintro ⟨u, v, B, β, hprod, heq, rfl⟩; cases u with
    | nil =>
      simp only [List.nil_append, List.singleton_append, List.cons.injEq, Sum.inr.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq; simpa using hprod
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have hlen := congrArg List.length heq.2; simp at hlen
  · intro h; exact ⟨[], [], A, ζ, h, rfl, by simp⟩

/-- `firstSet [Sum.inr A]` is the union of `firstSet β` over `β ∈ G.productions A`. -/
theorem firstSet_singleton_inr (A : N) :
    G.firstSet [Sum.inr A] = ⋃ β ∈ G.productions A, G.firstSet β := by
  ext σ; simp only [mem_firstSet_iff, Set.mem_iUnion, exists_prop]; constructor
  · rintro ⟨δ, hder⟩; cases hder using Relation.ReflTransGen.head_induction_on with
    | head hstep hrest => exact ⟨_, G.step_singleton_inr_iff.mp hstep, δ, hrest⟩
  · rintro ⟨β, hprod, δ, hder⟩
    exact ⟨δ, Relation.ReflTransGen.head (G.step_singleton_inr_iff.mpr hprod) hder⟩

/-- `firstSet (Sum.inr A :: α) = firstSet [Sum.inr A]` when `A` is not nullable. -/
theorem firstSet_cons_inr_of_not_nullable {A : N} (hnot : ¬ G.Nullable A) (α : List (T ⊕ N)) :
    G.firstSet (Sum.inr A :: α) = G.firstSet [Sum.inr A] := by
  ext σ; simp only [mem_firstSet_iff]; constructor
  · rintro ⟨δ, hder⟩
    change G.Derives ([Sum.inr A] ++ α) (Sum.inl σ :: δ) at hder
    obtain ⟨ζ₁, ζ₂, heq, h1, _⟩ := G.derives_append_iff.mp hder
    cases ζ₁ with
    | nil => exact False.elim (hnot h1)
    | cons _ ζ₁' => simp only [List.cons_append, List.cons.injEq] at heq
                    obtain ⟨rfl, _⟩ := heq; exact ⟨ζ₁', h1⟩
  · rintro ⟨δ, hder⟩; exact ⟨δ ++ α,
      G.derives_append_iff.mpr ⟨Sum.inl σ :: δ, α, rfl, hder, Relation.ReflTransGen.refl⟩⟩

/-- `firstSet (Sum.inr A :: α) = firstSet [Sum.inr A] ∪ firstSet α` when `A` is nullable. -/
theorem firstSet_cons_inr_of_nullable {A : N} (hnull : G.Nullable A) (α : List (T ⊕ N)) :
    G.firstSet (Sum.inr A :: α) = G.firstSet [Sum.inr A] ∪ G.firstSet α := by
  ext σ; simp only [Set.mem_union, mem_firstSet_iff]; constructor
  · rintro ⟨δ, hder⟩
    change G.Derives ([Sum.inr A] ++ α) (Sum.inl σ :: δ) at hder
    obtain ⟨ζ₁, ζ₂, heq, h1, h2⟩ := G.derives_append_iff.mp hder
    cases ζ₁ with
    | nil => simp only [List.nil_append] at heq; exact Or.inr ⟨δ, heq ▸ h2⟩
    | cons _ ζ₁' => simp only [List.cons_append, List.cons.injEq] at heq
                    obtain ⟨rfl, _⟩ := heq; exact Or.inl ⟨ζ₁', h1⟩
  · rintro (⟨δ, hder⟩ | ⟨δ, hder⟩)
    · exact ⟨δ ++ α,
        G.derives_append_iff.mpr ⟨Sum.inl σ :: δ, α, rfl, hder, Relation.ReflTransGen.refl⟩⟩
    · exact ⟨δ, G.derives_append_iff.mpr ⟨[], Sum.inl σ :: δ, rfl, hnull, hder⟩⟩

end CFG

/-- Inference rules for `first(α, F)` on a context-free grammar `G : CFG T N`. -/
def firstRules {T N : Type*} (G : CFG T N) : InferenceSystem (List (T ⊕ N) × Set T) :=
  {r | (∃ (σ : T) (α : List (T ⊕ N)), r = InferenceRule.axiom (Sum.inl σ :: α, {σ})) ∨
       (∃ (A : N) (α : List (T ⊕ N)) (F : Set T),
          α ≠ [] ∧ ¬ G.Nullable A ∧ r = ⟨{([Sum.inr A], F)}, (Sum.inr A :: α, F)⟩) ∨
       (∃ (A : N) (α : List (T ⊕ N)) (F F' : Set T),
          α ≠ [] ∧ G.Nullable A ∧
            r = ⟨{([Sum.inr A], F), (α, F')}, (Sum.inr A :: α, F ∪ F')⟩) ∨
       r = InferenceRule.axiom (([], (∅ : Set T))) ∨
       (∃ (A : N) (f : List (T ⊕ N) → Set T),
          r = ⟨(fun β ↦ (β, f β)) '' G.productions A,
               ([Sum.inr A], ⋃ β ∈ G.productions A, f β)⟩)}

/-- Unfolding lemma for `firstRules`. -/
theorem firstRules_def {T N : Type*} (G : CFG T N) : firstRules G =
    {r | (∃ (σ : T) (α : List (T ⊕ N)), r = InferenceRule.axiom (Sum.inl σ :: α, {σ})) ∨
         (∃ (A : N) (α : List (T ⊕ N)) (F : Set T),
            α ≠ [] ∧ ¬ G.Nullable A ∧ r = ⟨{([Sum.inr A], F)}, (Sum.inr A :: α, F)⟩) ∨
         (∃ (A : N) (α : List (T ⊕ N)) (F F' : Set T),
            α ≠ [] ∧ G.Nullable A ∧
              r = ⟨{([Sum.inr A], F), (α, F')}, (Sum.inr A :: α, F ∪ F')⟩) ∨
         r = InferenceRule.axiom (([], (∅ : Set T))) ∨
         (∃ (A : N) (f : List (T ⊕ N) → Set T),
            r = ⟨(fun β ↦ (β, f β)) '' G.productions A,
                 ([Sum.inr A], ⋃ β ∈ G.productions A, f β)⟩)} := rfl

/-- Characterization of rule membership in `firstRules`. -/
@[simp, grind =] lemma mem_firstRules_iff {T N : Type*} {G : CFG T N}
    {r : InferenceRule (List (T ⊕ N) × Set T)} :
    r ∈ firstRules G ↔
      (∃ (σ : T) (α : List (T ⊕ N)), r = InferenceRule.axiom (Sum.inl σ :: α, {σ})) ∨
      (∃ (A : N) (α : List (T ⊕ N)) (F : Set T),
         α ≠ [] ∧ ¬ G.Nullable A ∧ r = ⟨{([Sum.inr A], F)}, (Sum.inr A :: α, F)⟩) ∨
      (∃ (A : N) (α : List (T ⊕ N)) (F F' : Set T),
         α ≠ [] ∧ G.Nullable A ∧
           r = ⟨{([Sum.inr A], F), (α, F')}, (Sum.inr A :: α, F ∪ F')⟩) ∨
      r = InferenceRule.axiom (([], (∅ : Set T))) ∨
      (∃ (A : N) (f : List (T ⊕ N) → Set T),
         r = ⟨(fun β ↦ (β, f β)) '' G.productions A,
              ([Sum.inr A], ⋃ β ∈ G.productions A, f β)⟩) := Iff.rfl

/-- Coaxioms for `firstRules`: `([Sum.inr A], ∅)` for each nonterminal `A : N`. -/
def firstCoaxioms (T N : Type*) : Set (List (T ⊕ N) × Set T) := {p | ∃ A : N, p = ([Sum.inr A], ∅)}

/-- Unfolding lemma for `firstCoaxioms`. -/
theorem firstCoaxioms_def (T N : Type*) :
    firstCoaxioms T N = {p | ∃ A : N, p = ([Sum.inr A], ∅)} := rfl

/-- Membership in `firstCoaxioms`. -/
@[simp, grind =] lemma mem_firstCoaxioms_iff {T N : Type*} {α : List (T ⊕ N)} {F : Set T} :
    (α, F) ∈ firstCoaxioms T N ↔ ∃ A : N, α = [Sum.inr A] ∧ F = ∅ := by
  simp [firstCoaxioms_def, Prod.ext_iff]

private lemma mem_first_of_derivesN_mem_gen {T N : Type*} {G : CFG T N} :
    ∀ (k : ℕ) (α : List (T ⊕ N)) (F : Set T) (σ : T) (δ : List (T ⊕ N)),
      G.DerivesN k α (Sum.inl σ :: δ) →
      (α, F) ∈ (firstRules G).gen (firstCoaxioms T N) → σ ∈ F := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih_k =>
    intro α F σ δ hder hgen
    suffices hlen : ∀ (m : ℕ) (α : List (T ⊕ N)) (F : Set T) (σ : T) (δ : List (T ⊕ N)),
        α.length ≤ m → G.DerivesN k α (Sum.inl σ :: δ) →
        (α, F) ∈ (firstRules G).gen (firstCoaxioms T N) → σ ∈ F from
      hlen α.length α F σ δ le_rfl hder hgen
    intro m
    induction m with
    | zero =>
      intro α F σ δ hm hder _
      obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hm)
      have hnil := G.derives_nil_iff.mp (G.derives_iff_exists_derivesN.mpr ⟨k, hder⟩)
      contradiction
    | succ m ih_m =>
      intro α F σ δ hm hder hgen
      obtain ⟨r, ⟨τ, α', rfl⟩ | ⟨A, α', F₀, hne, hnot, rfl⟩ |
          ⟨A, α', F₁, F₂, hne, hnull, rfl⟩ | rfl | ⟨A, f, rfl⟩, hprem, hconc⟩ :=
        InferenceSystem.isConsistent_gen (firstRules G) (firstCoaxioms T N) hgen
      · obtain ⟨rfl, rfl⟩ := hconc
        obtain ⟨_, heq⟩ := G.derives_cons_inl (G.derives_iff_exists_derivesN.mpr ⟨k, hder⟩)
        exact Sum.inl.inj (List.cons.inj heq).1
      · obtain ⟨rfl, rfl⟩ := hconc
        change G.DerivesN k ([Sum.inr A] ++ α') (Sum.inl σ :: δ) at hder
        obtain ⟨k₁, k₂, ζ₁, ζ₂, hsum, heq, hd1, _⟩ := G.derivesN_append_iff.mp hder
        cases ζ₁ with
        | nil => exact False.elim (hnot (G.derives_iff_exists_derivesN.mpr ⟨k₁, hd1⟩))
        | cons _ ζ₁' =>
          simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
          have hlen1 : ([Sum.inr A] : List (T ⊕ N)).length ≤ m := by
            cases α' with | nil => exact absurd rfl hne | cons _ _ => simp at hm ⊢; omega
          rcases Nat.lt_or_eq_of_le (by omega : k₁ ≤ k) with hlt | rfl
          · exact ih_k k₁ hlt [Sum.inr A] F σ ζ₁' hd1 (hprem rfl)
          · exact ih_m [Sum.inr A] F σ ζ₁' hlen1 hd1 (hprem rfl)
      · obtain ⟨rfl, rfl⟩ := hconc
        change G.DerivesN k ([Sum.inr A] ++ α') (Sum.inl σ :: δ) at hder
        obtain ⟨k₁, k₂, ζ₁, ζ₂, hsum, heq, hd1, hd2⟩ := G.derivesN_append_iff.mp hder
        cases ζ₁ with
        | nil =>
          simp only [List.nil_append] at heq; rw [← heq] at hd2
          have hlen' : α'.length ≤ m := by simp at hm; omega
          rcases Nat.lt_or_eq_of_le (by omega : k₂ ≤ k) with hlt | rfl
          · exact Set.mem_union_right F₁ (ih_k k₂ hlt α' F₂ σ δ hd2 (hprem (Or.inr rfl)))
          · exact Set.mem_union_right F₁ (ih_m α' F₂ σ δ hlen' hd2 (hprem (Or.inr rfl)))
        | cons _ ζ₁' =>
          simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
          have hlen1 : ([Sum.inr A] : List (T ⊕ N)).length ≤ m := by
            cases α' with | nil => exact absurd rfl hne | cons _ _ => simp at hm ⊢; omega
          rcases Nat.lt_or_eq_of_le (by omega : k₁ ≤ k) with hlt | rfl
          · exact Set.mem_union_left F₂ (ih_k k₁ hlt [Sum.inr A] F₁ σ ζ₁' hd1 (hprem (Or.inl rfl)))
          · exact Set.mem_union_left F₂ (ih_m [Sum.inr A] F₁ σ ζ₁' hlen1 hd1 (hprem (Or.inl rfl)))
      · obtain ⟨rfl, rfl⟩ := hconc
        have hnil := G.derives_nil_iff.mp (G.derives_iff_exists_derivesN.mpr ⟨k, hder⟩)
        contradiction
      · obtain ⟨rfl, rfl⟩ := hconc; cases hder with
        | succ hstep hrest =>
          have hprod := G.step_singleton_inr_iff.mp hstep
          exact Set.mem_biUnion hprod
            (ih_k _ (Nat.lt_succ_self _) _ (f _) σ δ hrest (hprem ⟨_, hprod, rfl⟩))

/-- Soundness of `(firstRules G, firstCoaxioms T N)`: every generated judgement `(α, F)`
satisfies `F = G.firstSet α`. -/
theorem first_soundness {T N : Type*} (G : CFG T N) (α : List (T ⊕ N)) (F : Set T)
    (hgen : (α, F) ∈ (firstRules G).gen (firstCoaxioms T N)) : F = G.firstSet α := by
  have hind := InferenceSystem.gen_subset_ind_extendWith _ _ hgen
  let S : Set (List (T ⊕ N) × Set T) := {p | p.2 ⊆ G.firstSet p.1}
  have hclosed : ((firstRules G).extendWith (firstCoaxioms T N)).IsClosed S := by
    rw [InferenceSystem.isClosed_iff_forall]
    rintro r ((⟨σ, α', rfl⟩ | ⟨A, α', F₀, _, hnot, rfl⟩ |
        ⟨A, α', F₁, F₂, _, hnull, rfl⟩ | rfl | ⟨A, f, rfl⟩) | ⟨c, hc, rfl⟩) hprem
    · simp [S]
    · change F₀ ⊆ G.firstSet (Sum.inr A :: α')
      rw [G.firstSet_cons_inr_of_not_nullable hnot α']; exact hprem rfl
    · change F₁ ∪ F₂ ⊆ G.firstSet (Sum.inr A :: α')
      rw [G.firstSet_cons_inr_of_nullable hnull α']
      exact Set.union_subset_union (hprem (Or.inl rfl)) (hprem (Or.inr rfl))
    · exact Set.empty_subset _
    · change (⋃ β ∈ G.productions A, f β) ⊆ G.firstSet [Sum.inr A]
      rw [G.firstSet_singleton_inr A]
      exact Set.iUnion₂_subset fun β hβ ↦
        (hprem ⟨β, hβ, rfl⟩ : f β ⊆ G.firstSet β).trans (Set.subset_biUnion_of_mem hβ)
    · obtain ⟨A, rfl⟩ := hc; exact Set.empty_subset _
  have hsub : F ⊆ G.firstSet α := InferenceSystem.ind_principle hclosed hind
  refine Set.Subset.antisymm hsub fun σ ⟨δ, hder⟩ ↦ ?_
  obtain ⟨k, hk⟩ := G.derives_iff_exists_derivesN.mp hder
  exact mem_first_of_derivesN_mem_gen k α F σ δ hk hgen

private noncomputable def firstApproxAux {T N : Type*} (G : CFG T N) (baseA : N → Set T) :
    List (T ⊕ N) → Set T
  | [] => ∅
  | Sum.inl σ :: _ => {σ}
  | [Sum.inr A] => baseA A
  | Sum.inr A :: a :: α => by
      classical
      exact if G.Nullable A then baseA A ∪ firstApproxAux G baseA (a :: α) else baseA A

private noncomputable def firstApprox {T N : Type*} (G : CFG T N) : ℕ → List (T ⊕ N) → Set T
  | 0 => firstApproxAux G fun _ ↦ ∅
  | n + 1 => firstApproxAux G fun A ↦ ⋃ β ∈ G.productions A, firstApprox G n β

private lemma firstApproxAux_mem_ind {T N : Type*} (G : CFG T N) {baseA : N → Set T}
    (hbase : ∀ A : N,
      ([Sum.inr A], baseA A) ∈ ((firstRules G).extendWith (firstCoaxioms T N)).ind) :
    ∀ α : List (T ⊕ N),
      (α, firstApproxAux G baseA α) ∈ ((firstRules G).extendWith (firstCoaxioms T N)).ind
  | [] => InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom ([], ∅),
      InferenceSystem.subset_extendWith _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      Set.empty_subset _, rfl⟩
  | Sum.inl σ :: α' => InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (Sum.inl σ :: α', {σ}),
      InferenceSystem.subset_extendWith _ _ (Or.inl ⟨σ, α', rfl⟩), Set.empty_subset _, rfl⟩
  | [Sum.inr A] => hbase A
  | Sum.inr A :: a :: α'' => by
    classical
    have htl := firstApproxAux_mem_ind G hbase (a :: α'')
    dsimp [firstApproxAux]; split_ifs with hnull
    · exact InferenceSystem.isClosed_ind _
        ⟨⟨{([Sum.inr A], baseA A), (a :: α'', firstApproxAux G baseA (a :: α''))},
            (Sum.inr A :: a :: α'', baseA A ∪ firstApproxAux G baseA (a :: α''))⟩,
          InferenceSystem.subset_extendWith _ _
            (Or.inr (Or.inr (Or.inl ⟨A, a :: α'', _, _, List.cons_ne_nil a α'', hnull, rfl⟩))),
          by rintro p (rfl | rfl); exacts [hbase A, htl], rfl⟩
    · exact InferenceSystem.isClosed_ind _
        ⟨⟨{([Sum.inr A], baseA A)}, (Sum.inr A :: a :: α'', baseA A)⟩,
          InferenceSystem.subset_extendWith _ _
            (Or.inr (Or.inl ⟨A, a :: α'', _, List.cons_ne_nil a α'', hnull, rfl⟩)),
          Set.singleton_subset_iff.mpr (hbase A), rfl⟩

private lemma firstApprox_mem_ind_extendWith {T N : Type*} (G : CFG T N) :
    ∀ (n : ℕ) (α : List (T ⊕ N)),
      (α, firstApprox G n α) ∈ ((firstRules G).extendWith (firstCoaxioms T N)).ind
  | 0, α => firstApproxAux_mem_ind G (fun A ↦ InferenceSystem.isClosed_ind _
      ⟨InferenceRule.axiom ([Sum.inr A], ∅),
        InferenceSystem.axiom_mem_extendWith ⟨A, rfl⟩, Set.empty_subset _, rfl⟩) α
  | n + 1, α => firstApproxAux_mem_ind G (fun A ↦ InferenceSystem.isClosed_ind _
      ⟨⟨(fun β ↦ (β, firstApprox G n β)) '' G.productions A,
          ([Sum.inr A], ⋃ β ∈ G.productions A, firstApprox G n β)⟩,
        InferenceSystem.subset_extendWith _ _
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, firstApprox G n, rfl⟩)))),
        fun _ ⟨β, _, hp⟩ ↦ hp ▸ firstApprox_mem_ind_extendWith G n β, rfl⟩) α

private lemma firstApproxAux_mono {T N : Type*} (G : CFG T N) {b₁ b₂ : N → Set T}
    (hb : ∀ A, b₁ A ⊆ b₂ A) : ∀ α : List (T ⊕ N), firstApproxAux G b₁ α ⊆ firstApproxAux G b₂ α
  | [] => Set.Subset.rfl
  | Sum.inl _ :: _ => Set.Subset.rfl
  | [Sum.inr A] => hb A
  | Sum.inr A :: a :: α'' => by
    classical
    dsimp [firstApproxAux]; split_ifs
    · exact Set.union_subset_union (hb A) (firstApproxAux_mono G hb (a :: α''))
    · exact hb A

private lemma firstApprox_mono {T N : Type*} (G : CFG T N) :
    ∀ (n : ℕ) (α : List (T ⊕ N)), firstApprox G n α ⊆ firstApprox G (n + 1) α
  | 0, α => firstApproxAux_mono G (fun _ ↦ Set.empty_subset _) α
  | n + 1, α => firstApproxAux_mono G (fun _ ↦ Set.iUnion₂_subset fun β hβ ↦
      (firstApprox_mono G n β).trans (Set.subset_biUnion_of_mem hβ)) α

private lemma firstApprox_mono_le {T N : Type*} (G : CFG T N) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (α : List (T ⊕ N)) : firstApprox G n₁ α ⊆ firstApprox G n₂ α := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; clear h
  induction d with
  | zero => exact Set.Subset.rfl
  | succ d ih => rw [← Nat.add_assoc]; exact ih.trans (firstApprox_mono G (n₁ + d) α)

private lemma mem_firstApprox_cons_inr_left {T N : Type*} (G : CFG T N) (k : ℕ) (A : N)
    (a : T ⊕ N) (α' : List (T ⊕ N)) {σ : T} (h : σ ∈ firstApprox G k [Sum.inr A]) :
    σ ∈ firstApprox G k (Sum.inr A :: a :: α') := by
  classical
  cases k
  · dsimp [firstApprox, firstApproxAux] at h ⊢; split_ifs <;> [exact Or.inl h; exact h]
  · dsimp [firstApprox, firstApproxAux] at h ⊢; split_ifs <;> [exact Or.inl h; exact h]

private lemma mem_firstApprox_cons_inr_right {T N : Type*} (G : CFG T N) (k : ℕ) (A : N)
    (a : T ⊕ N) (α' : List (T ⊕ N)) (hnull : G.Nullable A) {σ : T}
    (h : σ ∈ firstApprox G k (a :: α')) :
    σ ∈ firstApprox G k (Sum.inr A :: a :: α') := by
  classical
  cases k <;> dsimp [firstApprox, firstApproxAux] <;> split_ifs <;> exact Or.inr h

private lemma mem_firstApprox_of_derivesN {T N : Type*} {G : CFG T N} :
    ∀ (k : ℕ) (α : List (T ⊕ N)) (σ : T) (δ : List (T ⊕ N)),
      G.DerivesN k α (Sum.inl σ :: δ) → σ ∈ firstApprox G k α := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih_k =>
    intro α σ δ hder
    suffices hlen : ∀ (m : ℕ) (α : List (T ⊕ N)) (σ : T) (δ : List (T ⊕ N)),
        α.length ≤ m → G.DerivesN k α (Sum.inl σ :: δ) → σ ∈ firstApprox G k α from
      hlen α.length α σ δ le_rfl hder
    intro m
    induction m with
    | zero =>
      intro α σ δ hm hder
      obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hm)
      have hnil := G.derives_nil_iff.mp (G.derives_iff_exists_derivesN.mpr ⟨k, hder⟩)
      contradiction
    | succ m ih_m =>
      intro α σ δ hm hder
      cases α with
      | nil =>
        have hnil := G.derives_nil_iff.mp (G.derives_iff_exists_derivesN.mpr ⟨k, hder⟩)
        contradiction
      | cons x α' =>
        cases x with
        | inl τ =>
          obtain ⟨_, heq⟩ := G.derives_cons_inl (G.derives_iff_exists_derivesN.mpr ⟨k, hder⟩)
          obtain rfl : σ = τ := Sum.inl.inj (List.cons.inj heq).1
          cases k <;> simp [firstApprox, firstApproxAux]
        | inr A =>
          cases α' with
          | nil =>
            cases k with
            | zero => cases hder
            | succ k' =>
              cases hder with
              | succ hstep hrest =>
                have hprod := G.step_singleton_inr_iff.mp hstep
                exact Set.mem_biUnion hprod (ih_k k' (Nat.lt_succ_self _) _ σ δ hrest)
          | cons a α'' =>
            change G.DerivesN k ([Sum.inr A] ++ (a :: α'')) (Sum.inl σ :: δ) at hder
            obtain ⟨k₁, k₂, ζ₁, ζ₂, hsum, heq, hd1, hd2⟩ := G.derivesN_append_iff.mp hder
            cases ζ₁ with
            | nil =>
              have hnull : G.Nullable A := G.derives_iff_exists_derivesN.mpr ⟨k₁, hd1⟩
              simp only [List.nil_append] at heq; rw [← heq] at hd2
              have hlen' : (a :: α'').length ≤ m := Nat.le_of_succ_le_succ hm
              rcases Nat.lt_or_eq_of_le (by omega : k₂ ≤ k) with hlt | rfl
              · exact mem_firstApprox_cons_inr_right G k A a α'' hnull
                  (firstApprox_mono_le G hlt.le _ (ih_k k₂ hlt (a :: α'') σ δ hd2))
              · exact mem_firstApprox_cons_inr_right G k₂ A a α'' hnull
                  (ih_m (a :: α'') σ δ hlen' hd2)
            | cons _ ζ₁' =>
              simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, _⟩ := heq
              have hlen1 : ([Sum.inr A] : List (T ⊕ N)).length ≤ m := by
                simp only [List.length_cons, List.length_nil] at hm ⊢; omega
              rcases Nat.lt_or_eq_of_le (by omega : k₁ ≤ k) with hlt | rfl
              · exact mem_firstApprox_cons_inr_left G k A a α''
                  (firstApprox_mono_le G hlt.le _ (ih_k k₁ hlt [Sum.inr A] σ ζ₁' hd1))
              · exact mem_firstApprox_cons_inr_left G k₁ A a α'' (ih_m [Sum.inr A] σ ζ₁' hlen1 hd1)

private lemma firstApproxAux_subset_firstSet {T N : Type*} (G : CFG T N) {baseA : N → Set T}
    (hb : ∀ A, baseA A ⊆ G.firstSet [Sum.inr A]) :
    ∀ α : List (T ⊕ N), firstApproxAux G baseA α ⊆ G.firstSet α
  | [] => by simp [firstApproxAux]
  | Sum.inl _ :: _ => by simp [firstApproxAux]
  | [Sum.inr A] => hb A
  | Sum.inr A :: a :: α'' => by
    classical
    dsimp [firstApproxAux]; split_ifs with hnull
    · rw [G.firstSet_cons_inr_of_nullable hnull (a :: α'')]
      exact Set.union_subset_union (hb A) (firstApproxAux_subset_firstSet G hb (a :: α''))
    · rw [G.firstSet_cons_inr_of_not_nullable hnull (a :: α'')]
      exact hb A

private lemma firstApprox_subset_firstSet {T N : Type*} (G : CFG T N) :
    ∀ (n : ℕ) (α : List (T ⊕ N)), firstApprox G n α ⊆ G.firstSet α
  | 0, α => firstApproxAux_subset_firstSet G (fun _ ↦ Set.empty_subset _) α
  | n + 1, α => firstApproxAux_subset_firstSet G (fun A ↦ by
      rw [G.firstSet_singleton_inr A]
      exact Set.iUnion₂_subset fun β hβ ↦
        (firstApprox_subset_firstSet G n β).trans (Set.subset_biUnion_of_mem hβ)) α

/-- Completeness of `(firstRules G, firstCoaxioms T N)` whenever `G.firstSet α` is finite. -/
theorem first_completeness_of_finite {T N : Type*} (G : CFG T N) (α : List (T ⊕ N))
    (hfin : (G.firstSet α).Finite) :
    (α, G.firstSet α) ∈ (firstRules G).gen (firstCoaxioms T N) := by
  classical
  let Spec : Set (List (T ⊕ N) × Set T) :=
    {p | p.2 = G.firstSet p.1 ∧ (G.firstSet p.1).Finite}
  have hcons : (firstRules G).IsConsistent Spec := by
    rintro ⟨γ, F⟩ hmem
    change F = G.firstSet γ ∧ (G.firstSet γ).Finite at hmem
    obtain ⟨rfl, hγ_fin⟩ := hmem
    cases γ with
    | nil =>
      rw [G.firstSet_nil]; exact ⟨InferenceRule.axiom ([], ∅),
        Or.inr (Or.inr (Or.inr (Or.inl rfl))), Set.empty_subset _, rfl⟩
    | cons x γ' => cases x with
      | inl σ =>
        rw [G.firstSet_cons_inl]; exact ⟨InferenceRule.axiom (Sum.inl σ :: γ', {σ}),
          Or.inl ⟨σ, γ', rfl⟩, Set.empty_subset _, rfl⟩
      | inr A => cases γ' with
        | nil =>
          refine ⟨⟨(fun β ↦ (β, G.firstSet β)) '' G.productions A,
              ([Sum.inr A], ⋃ β ∈ G.productions A, G.firstSet β)⟩,
            Or.inr (Or.inr (Or.inr (Or.inr ⟨A, G.firstSet, rfl⟩))), ?_,
            congrArg (Prod.mk [Sum.inr A]) (G.firstSet_singleton_inr A).symm⟩
          rintro _ ⟨β, hprod, rfl⟩
          exact ⟨rfl, hγ_fin.subset
            ((G.firstSet_singleton_inr A).symm ▸ Set.subset_biUnion_of_mem hprod)⟩
        | cons a γ'' =>
          by_cases hnull : G.Nullable A
          · have hsubA : G.firstSet [Sum.inr A] ⊆ G.firstSet (Sum.inr A :: a :: γ'') := by
              rw [G.firstSet_cons_inr_of_nullable hnull (a :: γ'')]; exact Set.subset_union_left
            have hsubT : G.firstSet (a :: γ'') ⊆ G.firstSet (Sum.inr A :: a :: γ'') := by
              rw [G.firstSet_cons_inr_of_nullable hnull (a :: γ'')]; exact Set.subset_union_right
            refine ⟨⟨{([Sum.inr A], G.firstSet [Sum.inr A]),
                (a :: γ'', G.firstSet (a :: γ''))},
                (Sum.inr A :: a :: γ'', G.firstSet [Sum.inr A] ∪ G.firstSet (a :: γ''))⟩,
              Or.inr (Or.inr (Or.inl ⟨A, a :: γ'', _, _, List.cons_ne_nil a γ'', hnull, rfl⟩)),
              by rintro p (rfl | rfl)
                 · exact ⟨rfl, hγ_fin.subset hsubA⟩
                 · exact ⟨rfl, hγ_fin.subset hsubT⟩,
              congrArg (Prod.mk _) (G.firstSet_cons_inr_of_nullable hnull (a :: γ'')).symm⟩
          · have heq := G.firstSet_cons_inr_of_not_nullable hnull (a :: γ'')
            exact ⟨⟨{([Sum.inr A], G.firstSet [Sum.inr A])},
                (Sum.inr A :: a :: γ'', G.firstSet [Sum.inr A])⟩,
              Or.inr (Or.inl ⟨A, a :: γ'', _, List.cons_ne_nil a γ'', hnull, rfl⟩),
              Set.singleton_subset_iff.mpr ⟨rfl, heq ▸ hγ_fin⟩, congrArg (Prod.mk _) heq.symm⟩
  have hsub : Spec ⊆ ((firstRules G).extendWith (firstCoaxioms T N)).ind := by
    rintro ⟨γ, F⟩ hmem
    change F = G.firstSet γ ∧ (G.firstSet γ).Finite at hmem
    obtain ⟨rfl, hγ_fin⟩ := hmem
    let FinF : Finset T := hγ_fin.toFinset
    have hstep : ∀ σ ∈ FinF, ∃ k : ℕ, σ ∈ firstApprox G k γ := fun σ hσ ↦
      let ⟨_, hder⟩ := hγ_fin.mem_toFinset.mp hσ
      let ⟨k, hk⟩ := G.derives_iff_exists_derivesN.mp hder
      ⟨k, mem_firstApprox_of_derivesN k γ σ _ hk⟩
    let idx : T → ℕ := fun σ ↦ if hσ : σ ∈ FinF then Classical.choose (hstep σ hσ) else 0
    have hex_bound : ∃ N₀ : ℕ, ∀ σ ∈ FinF, idx σ ≤ N₀ :=
      Finset.induction_on FinF ⟨0, by simp⟩ fun a s _ ⟨N, hN⟩ ↦
        ⟨max (idx a) N, fun σ hσ ↦
          (Finset.mem_insert.mp hσ).elim (fun h ↦ h ▸ le_max_left _ _)
            (fun h ↦ (hN σ h).trans (le_max_right _ _))⟩
    obtain ⟨N₀, hN₀⟩ := hex_bound
    have heq : G.firstSet γ = firstApprox G N₀ γ := by
      refine Set.Subset.antisymm (fun σ hσ ↦ ?_) (firstApprox_subset_firstSet G N₀ γ)
      have hσF : σ ∈ FinF := hγ_fin.mem_toFinset.mpr hσ
      have hle : idx σ ≤ N₀ := hN₀ σ hσF
      have hidx : idx σ = Classical.choose (hstep σ hσF) := by dsimp [idx]; split_ifs; rfl
      rw [hidx] at hle
      exact firstApprox_mono_le G hle γ (Classical.choose_spec (hstep σ hσF))
    rw [heq]; exact firstApprox_mem_ind_extendWith G N₀ γ
  exact InferenceSystem.bounded_coinduction hcons hsub ⟨rfl, hfin⟩

/-- Exact characterization of `(firstRules G).gen (firstCoaxioms T N)` when `G.firstSet α` is
finite. -/
theorem mem_gen_firstRules_iff_of_finite {T N : Type*} (G : CFG T N) (α : List (T ⊕ N))
    (F : Set T) (hfin : (G.firstSet α).Finite) :
    (α, F) ∈ (firstRules G).gen (firstCoaxioms T N) ↔ F = G.firstSet α :=
  ⟨fun h ↦ first_soundness G α F h, fun h ↦ h ▸ first_completeness_of_finite G α hfin⟩

/-- Exact characterization of `(firstRules G).gen (firstCoaxioms T N)` over a finite terminal
alphabet `T`. -/
theorem mem_gen_firstRules_iff {T N : Type*} [Finite T] (G : CFG T N) (α : List (T ⊕ N))
    (F : Set T) :
    (α, F) ∈ (firstRules G).gen (firstCoaxioms T N) ↔ F = G.firstSet α :=
  mem_gen_firstRules_iff_of_finite G α F (Set.toFinite _)

end CFGFirst

end Papers.arxiv_1808_02943
