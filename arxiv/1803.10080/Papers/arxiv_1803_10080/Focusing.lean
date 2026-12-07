module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noam Zeilberger, "A sequent calculus for a semi-associative law", arXiv:1803.10080v3 (LMCS Vol. 15,
Issue 1, 2019, DOI: 10.23638/LMCS-15(1:9)2019), https://arxiv.org/abs/1803.10080. Original paper
copyright (c) 2018-2019 Noam Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1803_10080.Defs
public import PaperLib.Combinatorics.Enumerative.Tamari

import Mathlib.Data.List.Basic

/-!
# Focusing Completeness, Frontier Invariance, and Coherence Theorem

This module formalizes the focusing classification of sequents (Definition 1.7 / Proposition 1.8),
focused derivations in both intrinsic (`Deriv.IsFocused`) and inductive (`FocDeriv`) form
(Definition 1.9 / Proposition 1.10), admissibility of deduction/identity, cut, and unrestricted
right-product rules (Lemmas 1.13–1.15), focusing completeness (Theorem 1.12), frontier invariance
(Proposition 1.16), the uniqueness of focused derivations (Lemma 1.18), and the Coherence Theorem
(Theorem 1.17). We also prove antisymmetry of `TamariLE` on formulas and establish the order
isomorphism between the fixed-frontier poset `Tamari.FormulaFrontier Ω` and the dual of the
canonical `PaperLib` Tamari rotation lattice `BinaryTree.treesOfNumNodesEq n` (whose
`RotationStep` uses the opposite rotation orientation `(A △ (B △ C)) ≺₁ ((A △ B) △ C)`).

## Main declarations

* `Context.IsReducible`, `Context.IsIrreducible`, `SequentKind`,
  `sequentKind`, `sequent_trichotomy`: context reducibility and sequent
  classification into left-inverting, right-focusing, and atomic sequents.
* `Deriv.IsFocused`, `FocDeriv`, `FocDerivable`,
  `FocDeriv.toDeriv`, `FocDeriv.toDeriv_isFocused`,
  `FocDeriv.equivFocusedDeriv`: intrinsic focused-derivation predicate, inductive focused
  derivation type `FocDeriv` (`mulL`, `mulRFoc`, `idAtm`), and equivalence between them.
* `FocDerivable.deduction`, `FocDerivable.id`, `FocDerivable.cut`,
  `FocDerivable.mulR`: admissibility of deduction, identity, cut, and unrestricted `•R`.
* `focusing_completeness`, `derivable_iff_focDerivable`: focusing completeness.
* `derivable_iff_frontier_eq_and_map`, `tamariLE_iff_frontier_eq_and_map`:
  frontier invariance for sequents and for the Tamari order.
* `FocDeriv.instSubsingleton`, `coherence`, `existsUnique_focDeriv`:
  at-most-one focused derivation and the Coherence Theorem.
* `TamariLE.antisymm`, `instPartialOrderFormula`,
  `FormulaFrontier`, `tamariLE_iff_binaryTree_tamariLE`:
  partial-order structure on `Formula α` and exact identification with the dual of
  `BinaryTree.TamariLE` on `BinaryTree.treesOfNumNodesEq n`.

## Source correspondence

Corresponds to `tamari-lmcs.tex` (`arXiv:1803.10080v3`):
* Definition 1.7 & Proposition 1.8:
  `Context.IsReducible`, `Context.IsIrreducible`, `SequentKind`,
  `sequentKind`, `sequent_trichotomy`.
* Definition 1.9 & Proposition 1.10:
  `Deriv.IsFocused`, `FocDeriv`, `FocDeriv.equivFocusedDeriv`.
* Lemma 1.13: `FocDerivable.deduction`, `FocDerivable.id`.
* Lemma 1.14: `FocDerivable.cut`.
* Lemma 1.15: `FocDerivable.mulR`.
* Theorem 1.12 & Claim 0.2:
  `focusing_completeness`, `derivable_iff_focDerivable`.
* Proposition 1.16: `derivable_iff_frontier_eq_and_map`,
  `tamariLE_iff_frontier_eq_and_map`.
* Lemma 1.18, Theorem 1.17, & Claim 0.3:
  `FocDeriv.instSubsingleton`, `coherence`, `existsUnique_focDeriv`,
  `coherence_tamariLE`.
-/

@[expose] public section

namespace Papers.arxiv_1803_10080

/-! ### Context reducibility and sequent classification -/

namespace Context

variable {α β : Type*}

/-- A context `Γ` is *reducible* if its leftmost formula is non-atomic (`A • B`). -/
def IsReducible : Context α → Prop
  | Formula.mul _ _ :: _ => True
  | _ => False

/-- Definitional unfolding of `Context.IsReducible`. -/
theorem isReducible_def (Γ : Context α) :
    IsReducible Γ = match Γ with | Formula.mul _ _ :: _ => True | _ => False := rfl

/-- A context `Γ` is *irreducible* if it is not reducible (i.e. empty or starting with an atom). -/
def IsIrreducible (Γ : Context α) : Prop :=
  ¬ IsReducible Γ

/-- Definitional unfolding of `Context.IsIrreducible`. -/
theorem isIrreducible_def (Γ : Context α) : IsIrreducible Γ = ¬ IsReducible Γ := rfl

@[simp]
theorem not_isReducible_nil : ¬ IsReducible ([] : Context α) := id

@[simp]
theorem not_isReducible_atom (p : α) (Δ : Context α) :
    ¬ IsReducible (Formula.atom p :: Δ) := id

@[simp]
theorem isReducible_mul (A B : Formula α) (Δ : Context α) :
    IsReducible (Formula.mul A B :: Δ) := trivial

@[simp]
theorem isIrreducible_nil : IsIrreducible ([] : Context α) := id

@[simp]
theorem isIrreducible_atom (p : α) (Δ : Context α) :
    IsIrreducible (Formula.atom p :: Δ) := id

@[simp]
theorem not_isIrreducible_mul (A B : Formula α) (Δ : Context α) :
    ¬ IsIrreducible (Formula.mul A B :: Δ) := fun h ↦ h trivial

/-- Decidability of `Context.IsReducible`. -/
instance instDecidablePredIsReducible : DecidablePred (IsReducible (α := α))
  | [] => isFalse id
  | Formula.atom _ :: _ => isFalse id
  | Formula.mul _ _ :: _ => isTrue trivial

/-- Decidability of `Context.IsIrreducible`. -/
instance instDecidablePredIsIrreducible : DecidablePred (IsIrreducible (α := α)) :=
  fun _ ↦ inferInstanceAs (Decidable (¬ IsReducible _))

/-- Characterization of `IsReducible Γ` by an explicit leftmost product. -/
theorem isReducible_iff_exists {Γ : Context α} :
    IsReducible Γ ↔ ∃ A B Δ, Γ = Formula.mul A B :: Δ := by
  cases Γ with
  | nil => simp
  | cons C Δ =>
    cases C with
    | atom p => simp
    | mul A B => simp

/-- Characterization of a non-empty irreducible context as starting with an atom. -/
theorem isIrreducible_and_ne_nil_iff {Γ : Context α} :
    (IsIrreducible Γ ∧ Γ ≠ []) ↔ ∃ p Δ, Γ = Formula.atom p :: Δ := by
  cases Γ with
  | nil => simp
  | cons C Δ =>
    cases C with
    | atom p => simp
    | mul A B => simp

/-- Appending any context on the right preserves irreducibility of a non-empty context. -/
theorem isIrreducible_append_of_ne_nil {Γ : Context α} (hΓ : IsIrreducible Γ) (hne : Γ ≠ [])
    (Δ : Context α) : IsIrreducible (Γ ++ Δ) := by
  rcases isIrreducible_and_ne_nil_iff.mp ⟨hΓ, hne⟩ with ⟨p, Γ', rfl⟩
  simp

/-- If `Γ ++ Δ` is irreducible and `Γ` is non-empty, then `Γ` is irreducible. -/
theorem isIrreducible_left_of_append {Γ Δ : Context α} (h : IsIrreducible (Γ ++ Δ))
    (hne : Γ ≠ []) : IsIrreducible Γ := by
  cases Γ with
  | nil => exact absurd rfl hne
  | cons C Γ' =>
    cases C with
    | atom p => simp
    | mul A B => simp at h

@[simp, grind =]
theorem isReducible_map (σ : α → β) (Γ : Context α) :
    IsReducible (Context.map σ Γ) ↔ IsReducible Γ := by
  cases Γ with
  | nil => simp
  | cons C Δ => cases C <;> simp

@[simp, grind =]
theorem isIrreducible_map (σ : α → β) (Γ : Context α) :
    IsIrreducible (Context.map σ Γ) ↔ IsIrreducible Γ := by
  simp [IsIrreducible]

end Context

/-- Classification of sequents into left-inverting, right-focusing, and atomic. -/
inductive SequentKind : Type
  | leftInverting
  | rightFocusing
  | atomic
  deriving DecidableEq, Repr

/-- Predicate: a sequent `Γ ⟶ A` is *left-inverting* if `Γ` is reducible. -/
def IsLeftInverting {α : Type*} (Γ : Context α) (_A : Formula α) : Prop :=
  Context.IsReducible Γ

/-- Definitional unfolding of `IsLeftInverting`. -/
theorem isLeftInverting_def {α : Type*} (Γ : Context α) (A : Formula α) :
    IsLeftInverting Γ A = Context.IsReducible Γ := rfl

@[simp, grind =]
theorem isLeftInverting_iff {α : Type*} (Γ : Context α) (A : Formula α) :
    IsLeftInverting Γ A ↔ Context.IsReducible Γ := Iff.rfl

/-- Predicate: a sequent `Γ ⟶ A` is *right-focusing* if `Γ` is irreducible and `A` is
non-atomic. -/
def IsRightFocusing {α : Type*} (Γ : Context α) (A : Formula α) : Prop :=
  Context.IsIrreducible Γ ∧ ¬ A.IsAtom

/-- Definitional unfolding of `IsRightFocusing`. -/
theorem isRightFocusing_def {α : Type*} (Γ : Context α) (A : Formula α) :
    IsRightFocusing Γ A = (Context.IsIrreducible Γ ∧ ¬ A.IsAtom) := rfl

@[simp, grind =]
theorem isRightFocusing_iff {α : Type*} (Γ : Context α) (A : Formula α) :
    IsRightFocusing Γ A ↔ Context.IsIrreducible Γ ∧ ¬ A.IsAtom := Iff.rfl

/-- Predicate: a sequent `Γ ⟶ A` is *atomic* if `Γ` is irreducible and `A` is atomic. -/
def IsAtomicSequent {α : Type*} (Γ : Context α) (A : Formula α) : Prop :=
  Context.IsIrreducible Γ ∧ A.IsAtom

/-- Definitional unfolding of `IsAtomicSequent`. -/
theorem isAtomicSequent_def {α : Type*} (Γ : Context α) (A : Formula α) :
    IsAtomicSequent Γ A = (Context.IsIrreducible Γ ∧ A.IsAtom) := rfl

@[simp, grind =]
theorem isAtomicSequent_iff {α : Type*} (Γ : Context α) (A : Formula α) :
    IsAtomicSequent Γ A ↔ Context.IsIrreducible Γ ∧ A.IsAtom := Iff.rfl

/-- Classify a sequent `Γ ⟶ A` into its `SequentKind`. -/
def sequentKind {α : Type*} (Γ : Context α) (A : Formula α) : SequentKind :=
  if Context.IsReducible Γ then .leftInverting
  else if A.IsAtom then .atomic
  else .rightFocusing

/-- Every sequent is exclusively one of left-inverting, right-focusing, or atomic. -/
theorem sequent_trichotomy {α : Type*} (Γ : Context α) (A : Formula α) :
    (IsLeftInverting Γ A ∧ ¬ IsRightFocusing Γ A ∧ ¬ IsAtomicSequent Γ A) ∨
    (¬ IsLeftInverting Γ A ∧ IsRightFocusing Γ A ∧ ¬ IsAtomicSequent Γ A) ∨
    (¬ IsLeftInverting Γ A ∧ ¬ IsRightFocusing Γ A ∧ IsAtomicSequent Γ A) := by
  by_cases hred : Context.IsReducible Γ
  · left
    exact ⟨hred, fun h ↦ h.1 hred, fun h ↦ h.1 hred⟩
  · by_cases hat : A.IsAtom
    · right; right
      exact ⟨hred, fun h ↦ h.2 hat, ⟨hred, hat⟩⟩
    · right; left
      exact ⟨hred, ⟨hred, hat⟩, fun h ↦ hat h.2⟩

/-! ### Intrinsic focused derivations vs. inductive focused derivations (Proposition 1.10) -/

/-- A closed derivation `d : Deriv Γ A` is *focused* if at every inference node:
* left-inverting sequents only appear as conclusions of `•L`,
* right-focusing sequents only appear as conclusions of `•R`, and
* atomic sequents only appear as conclusions of `id`. -/
def Deriv.IsFocused {α : Type*} : {Γ : Context α} → {A : Formula α} → Deriv Γ A → Prop
  | _, C, @Deriv.mulL _ A' B' _ Δ' d =>
      ¬ IsRightFocusing (Formula.mul A' B' :: Δ') C ∧
        ¬ IsAtomicSequent (Formula.mul A' B' :: Δ') C ∧ d.IsFocused
  | _, _, @Deriv.mulR _ Γ Δ A B d₁ d₂ =>
      ¬ IsLeftInverting (Γ ++ Δ) (Formula.mul A B) ∧
        ¬ IsAtomicSequent (Γ ++ Δ) (Formula.mul A B) ∧ d₁.IsFocused ∧ d₂.IsFocused
  | _, _, .id A =>
      ¬ IsLeftInverting [A] A ∧ ¬ IsRightFocusing [A] A
  | _, _, @Deriv.cut _ Γ Θ Δ _ B _ _ =>
      ¬ IsLeftInverting (Γ ++ Θ ++ Δ) B ∧
        ¬ IsRightFocusing (Γ ++ Θ ++ Δ) B ∧ ¬ IsAtomicSequent (Γ ++ Θ ++ Δ) B

/-- Definitional characterization of `Deriv.IsFocused` on `•L`. -/
@[simp]
theorem Deriv.isFocused_mulL {α : Type*} {A B C : Formula α} {Δ : Context α}
    (d : Deriv (A :: B :: Δ) C) :
    (Deriv.mulL d).IsFocused ↔ d.IsFocused := by
  constructor
  · exact fun h ↦ h.2.2
  · intro h
    refine ⟨fun hrf ↦ hrf.1 trivial, fun hat ↦ hat.1 trivial, h⟩

/-- Characterization of `Deriv.IsFocused` on `•R`: the left premise context must be irreducible
(equivalently `Γ ++ Δ` is irreducible, since `Γ ≠ []`) and both premise derivations must be
focused. -/
@[simp]
theorem Deriv.isFocused_mulR {α : Type*} {Γ Δ : Context α} {A B : Formula α}
    (d₁ : Deriv Γ A) (d₂ : Deriv Δ B) :
    (Deriv.mulR d₁ d₂).IsFocused ↔
      Context.IsIrreducible Γ ∧ d₁.IsFocused ∧ d₂.IsFocused := by
  constructor
  · rintro ⟨hnli, _, h1, h2⟩
    have hΓΔ : Context.IsIrreducible (Γ ++ Δ) := hnli
    exact ⟨Context.isIrreducible_left_of_append hΓΔ d₁.context_ne_nil, h1, h2⟩
  · rintro ⟨hΓ, h1, h2⟩
    have hΓΔ : Context.IsIrreducible (Γ ++ Δ) :=
      Context.isIrreducible_append_of_ne_nil hΓ d₁.context_ne_nil Δ
    exact ⟨hΓΔ, fun hat ↦ hat.2, h1, h2⟩

/-- Characterization of `Deriv.IsFocused` on `id`: the formula `A` must be atomic. -/
@[simp]
theorem Deriv.isFocused_id {α : Type*} (A : Formula α) :
    (Deriv.id A).IsFocused ↔ A.IsAtom := by
  cases A with
  | atom p =>
    refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨fun h ↦ h, fun h ↦ h.2 trivial⟩⟩
  | mul A B =>
    refine ⟨fun h ↦ False.elim (h.1 trivial), fun h ↦ False.elim h⟩

/-- No derivation ending in `cut` can be focused, by sequent trichotomy. -/
@[simp]
theorem Deriv.not_isFocused_cut {α : Type*} {Γ Θ Δ : Context α} {A B : Formula α}
    (d₁ : Deriv Θ A) (d₂ : Deriv (Γ ++ A :: Δ) B) :
    ¬ (Deriv.cut d₁ d₂).IsFocused := by
  rintro ⟨h1, h2, h3⟩
  rcases sequent_trichotomy (Γ ++ Θ ++ Δ) B with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
  · exact h1 h
  · exact h2 h
  · exact h3 h

/-- Inductive type of focused derivations `FocDeriv Γ A`, constructed using only the rules `•L`,
`•R^foc` (requiring the left premise context `Γ` to be irreducible), and `id^atm` (on atoms). -/
inductive FocDeriv {α : Type*} : Context α → Formula α → Type _
  | mulL {A B C : Formula α} {Δ : Context α} :
      FocDeriv (A :: B :: Δ) C → FocDeriv (Formula.mul A B :: Δ) C
  | mulRFoc {Γ Δ : Context α} {A B : Formula α} :
      Context.IsIrreducible Γ → FocDeriv Γ A → FocDeriv Δ B →
      FocDeriv (Γ ++ Δ) (Formula.mul A B)
  | idAtm (p : α) : FocDeriv [Formula.atom p] (Formula.atom p)

/-- Predicate `Γ ⟹ A`: existence of a closed focused derivation of `Γ ⟶ A`. -/
def FocDerivable {α : Type*} (Γ : Context α) (A : Formula α) : Prop :=
  Nonempty (FocDeriv Γ A)

/-- Definitional unfolding of `FocDerivable`. -/
theorem focDerivable_def {α : Type*} (Γ : Context α) (A : Formula α) :
    FocDerivable Γ A = Nonempty (FocDeriv Γ A) := rfl

/-- Equivalence characterization of `FocDerivable`. -/
@[simp, grind =]
theorem focDerivable_iff {α : Type*} {Γ : Context α} {A : Formula α} :
    FocDerivable Γ A ↔ Nonempty (FocDeriv Γ A) := Iff.rfl

namespace FocDeriv

variable {α β : Type*}

/-- Embed a focused derivation into a general closed derivation. -/
def toDeriv : {Γ : Context α} → {A : Formula α} → FocDeriv Γ A → Deriv Γ A
  | _, _, .mulL d => .mulL d.toDeriv
  | _, _, .mulRFoc _ d₁ d₂ => .mulR d₁.toDeriv d₂.toDeriv
  | _, _, .idAtm p => .id (Formula.atom p)

/-- Every embedded focused derivation satisfies `Deriv.IsFocused`. -/
theorem toDeriv_isFocused {Γ : Context α} {A : Formula α} (d : FocDeriv Γ A) :
    d.toDeriv.IsFocused := by
  induction d with
  | mulL _ ih => exact (Deriv.isFocused_mulL _).mpr ih
  | mulRFoc hΓ _ _ ih₁ ih₂ => exact (Deriv.isFocused_mulR _ _).mpr ⟨hΓ, ih₁, ih₂⟩
  | idAtm p => exact (Deriv.isFocused_id (Formula.atom p)).mpr (Formula.isAtom_atom p)

/-- Reconstruct a `FocDeriv` from a general derivation satisfying `Deriv.IsFocused`. -/
def ofFocusedDeriv : {Γ : Context α} → {A : Formula α} → (d : Deriv Γ A) →
    d.IsFocused → FocDeriv Γ A
  | _, _, .mulL d, h => .mulL (ofFocusedDeriv d ((Deriv.isFocused_mulL d).mp h))
  | _, _, .mulR d₁ d₂, h =>
    let ⟨hΓ, h₁, h₂⟩ := (Deriv.isFocused_mulR d₁ d₂).mp h
    .mulRFoc hΓ (ofFocusedDeriv d₁ h₁) (ofFocusedDeriv d₂ h₂)
  | _, _, .id (Formula.atom p), _ => .idAtm p
  | _, _, .id (Formula.mul A B), h =>
    False.elim ((Deriv.isFocused_id (Formula.mul A B)).mp h)
  | _, _, .cut d₁ d₂, h => False.elim (Deriv.not_isFocused_cut d₁ d₂ h)

@[simp]
theorem ofFocusedDeriv_toDeriv {Γ : Context α} {A : Formula α} (d : FocDeriv Γ A) :
    ofFocusedDeriv d.toDeriv d.toDeriv_isFocused = d := by
  induction d with
  | mulL _ ih => simp [toDeriv, ofFocusedDeriv, ih]
  | mulRFoc _ _ _ ih₁ ih₂ => simp [toDeriv, ofFocusedDeriv, ih₁, ih₂]
  | idAtm p => rfl

@[simp]
theorem toDeriv_ofFocusedDeriv {Γ : Context α} {A : Formula α} (d : Deriv Γ A)
    (h : d.IsFocused) : (ofFocusedDeriv d h).toDeriv = d := by
  induction d with
  | mulL _ ih => simp [ofFocusedDeriv, toDeriv, ih ((Deriv.isFocused_mulL _).mp h)]
  | mulR _ _ ih₁ ih₂ =>
    have h' := (Deriv.isFocused_mulR _ _).mp h
    simp [ofFocusedDeriv, toDeriv, ih₁ h'.2.1, ih₂ h'.2.2]
  | id A =>
    cases A with
    | atom p => rfl
    | mul A B => exact False.elim ((Deriv.isFocused_id (Formula.mul A B)).mp h)
  | cut d₁ d₂ => exact False.elim (Deriv.not_isFocused_cut d₁ d₂ h)

/-- Canonical bijection between inductive focused derivations `FocDeriv Γ A` and closed derivations
`Deriv Γ A` satisfying the intrinsic focusing condition `Deriv.IsFocused`. -/
def equivFocusedDeriv (Γ : Context α) (A : Formula α) :
    FocDeriv Γ A ≃ { d : Deriv Γ A // d.IsFocused } where
  toFun d := ⟨d.toDeriv, d.toDeriv_isFocused⟩
  invFun d := ofFocusedDeriv d.1 d.2
  left_inv := ofFocusedDeriv_toDeriv
  right_inv d := Subtype.ext (toDeriv_ofFocusedDeriv d.1 d.2)

@[simp]
theorem equivFocusedDeriv_apply {Γ : Context α} {A : Formula α} (d : FocDeriv Γ A) :
    equivFocusedDeriv Γ A d = ⟨d.toDeriv, d.toDeriv_isFocused⟩ := rfl

@[simp]
theorem equivFocusedDeriv_symm_apply {Γ : Context α} {A : Formula α}
    (d : { d : Deriv Γ A // d.IsFocused }) :
    (equivFocusedDeriv Γ A).symm d = ofFocusedDeriv d.1 d.2 := rfl

/-- Frontier preservation for focused derivations. -/
theorem frontier_eq {Γ : Context α} {A : Formula α} (d : FocDeriv Γ A) :
    Context.frontier Γ = A.frontier :=
  d.toDeriv.frontier_eq

/-- Every focused derivation has a non-empty context. -/
theorem context_ne_nil {Γ : Context α} {A : Formula α} (d : FocDeriv Γ A) : Γ ≠ [] :=
  d.toDeriv.context_ne_nil

/-- Size of a focused derivation tree (number of rule applications), used for lexicographic
induction in cut admissibility. -/
def derivSize : {Γ : Context α} → {A : Formula α} → FocDeriv Γ A → ℕ
  | _, _, .mulL d => d.derivSize + 1
  | _, _, .mulRFoc _ d₁ d₂ => d₁.derivSize + d₂.derivSize + 1
  | _, _, .idAtm _ => 1

/-- Relabelling of a focused derivation along an atom map `σ : α → β`. -/
def map (σ : α → β) : {Γ : Context α} → {A : Formula α} → FocDeriv Γ A →
    FocDeriv (Context.map σ Γ) (A.map σ)
  | _, _, .mulL d => .mulL (d.map σ)
  | _, _, .mulRFoc hΓ d₁ d₂ => by
    rw [Context.map_append]
    exact .mulRFoc ((Context.isIrreducible_map σ _).mpr hΓ) (d₁.map σ) (d₂.map σ)
  | _, _, .idAtm p => .idAtm (σ p)

/-- Transport a focused derivation across equalities of context and formula. -/
def cast {Γ Γ' : Context α} {A A' : Formula α} (hΓ : Γ = Γ') (hA : A = A')
    (d : FocDeriv Γ A) : FocDeriv Γ' A' :=
  hΓ ▸ hA ▸ d

@[simp]
theorem derivSize_cast {Γ Γ' : Context α} {A A' : Formula α} (hΓ : Γ = Γ') (hA : A = A')
    (d : FocDeriv Γ A) : (d.cast hΓ hA).derivSize = d.derivSize := by
  subst hΓ; subst hA; rfl

end FocDeriv

namespace FocDerivable

variable {α β : Type*}

/-- Every focused-derivable sequent is derivable in the general sequent calculus. -/
theorem toDerivable {Γ : Context α} {A : Formula α} (h : FocDerivable Γ A) : Derivable Γ A :=
  let ⟨d⟩ := h; ⟨d.toDeriv⟩

/-- Rule `•L` for focused derivability. -/
theorem mulL {A B C : Formula α} {Δ : Context α} (h : FocDerivable (A :: B :: Δ) C) :
    FocDerivable (Formula.mul A B :: Δ) C :=
  let ⟨d⟩ := h; ⟨.mulL d⟩

/-- Rule `•R^foc` for focused derivability. -/
theorem mulRFoc {Γ Δ : Context α} {A B : Formula α} (hΓ : Context.IsIrreducible Γ)
    (h₁ : FocDerivable Γ A) (h₂ : FocDerivable Δ B) :
    FocDerivable (Γ ++ Δ) (Formula.mul A B) :=
  let ⟨d₁⟩ := h₁; let ⟨d₂⟩ := h₂; ⟨.mulRFoc hΓ d₁ d₂⟩

/-- Rule `id^atm` for focused derivability. -/
theorem idAtm (p : α) : FocDerivable [Formula.atom p] (Formula.atom p) :=
  ⟨.idAtm p⟩

/-- Frontier preservation for focused derivability. -/
theorem frontier_eq {Γ : Context α} {A : Formula α} (h : FocDerivable Γ A) :
    Context.frontier Γ = A.frontier :=
  let ⟨d⟩ := h; d.frontier_eq

/-- Relabelling for focused derivability. -/
theorem map (σ : α → β) {Γ : Context α} {A : Formula α} (h : FocDerivable Γ A) :
    FocDerivable (Context.map σ Γ) (A.map σ) :=
  let ⟨d⟩ := h; ⟨d.map σ⟩

/-! ### Admissibility of deduction/id, cut, and `•R` (Lemmas 1.13–1.15) -/

/-- Deduction admissibility for focused derivations: if `Γ^irr ⟹ A` implies `Γ^irr, Δ ⟹ B` for
every irreducible context `Γ^irr`, then `A, Δ ⟹ B`. -/
theorem deduction {A B : Formula α} {Δ : Context α}
    (h : ∀ Γ, Context.IsIrreducible Γ → FocDerivable Γ A → FocDerivable (Γ ++ Δ) B) :
    FocDerivable (A :: Δ) B := by
  induction A generalizing Δ B with
  | atom p =>
    exact h [Formula.atom p] (Context.isIrreducible_atom p []) (idAtm p)
  | mul A₁ A₂ ih₁ ih₂ =>
    apply mulL
    have hid₂ : FocDerivable [A₂] A₂ := by
      have := @ih₂ A₂ [] (fun Γ _ hΓ ↦ by simpa using hΓ)
      simpa using this
    have hstep : ∀ Γ₁, Context.IsIrreducible Γ₁ → FocDerivable Γ₁ A₁ →
        FocDerivable (Γ₁ ++ A₂ :: Δ) B := by
      intro Γ₁ hΓ₁ hd₁
      have hne : Γ₁ ≠ [] := let ⟨d⟩ := hd₁; d.context_ne_nil
      have hΓ₁A₂_irr : Context.IsIrreducible (Γ₁ ++ [A₂]) :=
        Context.isIrreducible_append_of_ne_nil hΓ₁ hne [A₂]
      have hd12 : FocDerivable (Γ₁ ++ [A₂]) (Formula.mul A₁ A₂) :=
        mulRFoc hΓ₁ hd₁ hid₂
      have hres := h (Γ₁ ++ [A₂]) hΓ₁A₂_irr hd12
      simpa [List.append_assoc] using hres
    exact ih₁ hstep

/-- Admissibility of `id` in the focused calculus: every formula `A` has a focused derivation
`A ⟹ A`. -/
theorem id (A : Formula α) : FocDerivable [A] A := by
  have := deduction (A := A) (B := A) (Δ := []) (fun Γ _ hΓ ↦ by simpa using hΓ)
  simpa using this

private theorem list_split_elem {T : Type*} {L₁ L₂ Γ Δ : List T} {x : T}
    (h : L₁ ++ L₂ = Γ ++ x :: Δ) :
    (∃ Δ₁, L₁ = Γ ++ x :: Δ₁ ∧ Δ = Δ₁ ++ L₂) ∨
    (∃ Γ₂, Γ = L₁ ++ Γ₂ ∧ L₂ = Γ₂ ++ x :: Δ) := by
  induction L₁ generalizing Γ with
  | nil =>
    right
    exact ⟨Γ, rfl, by simpa using h⟩
  | cons a L₁ ih =>
    cases Γ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      left
      exact ⟨L₁, by rw [h.1]; rfl, h.2.symm⟩
    | cons b Γ' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨Δ₁, hL₁, hΔ⟩ | ⟨Γ₂, hΓ', hL₂⟩
      · left
        exact ⟨Δ₁, by rw [h.1, hL₁]; rfl, hΔ⟩
      · right
        exact ⟨Γ₂, by rw [h.1, hΓ']; rfl, hL₂⟩

private theorem cut_aux {α : Type*} :
    ∀ (s : ℕ) (m : ℕ) {Θ Γ Δ Ξ : Context α} {A B : Formula α}
      (d : FocDeriv Θ A) (e : FocDeriv Ξ B),
      Ξ = Γ ++ A :: Δ → A.size = s → d.derivSize + e.derivSize = m →
      FocDerivable (Γ ++ Θ ++ Δ) B := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ihs =>
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      intro Θ Γ Δ Ξ A B d e hΞ hs hm
      cases A with
      | atom p =>
        have hΘ : Θ = [Formula.atom p] :=
          Context.frontier_eq_singleton_iff.mp (by simpa using d.frontier_eq)
        subst hΘ
        have heq : Γ ++ [Formula.atom p] ++ Δ = Ξ := by simpa [List.append_assoc] using hΞ.symm
        exact ⟨heq ▸ e⟩
      | mul A₁ A₂ =>
        cases e with
        | idAtm q =>
          cases Γ with
          | nil => simp at hΞ
          | cons _ _ =>
            have hlen := congrArg List.length hΞ
            simp at hlen
        | @mulL C₁ C₂ _ Δ' e' =>
          cases Γ with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hΞ
            rcases hΞ with ⟨hC, rfl⟩
            cases hC
            have hcut_mulL : ∀ {Θ₀ : Context α} (d₀ : FocDeriv Θ₀ (Formula.mul A₁ A₂)),
                d₀.derivSize + (FocDeriv.mulL e').derivSize = m →
                FocDerivable ([] ++ Θ₀ ++ Δ') B := by
              intro Θ₀ d₀ hm₀
              cases d₀ with
              | @mulL D₁ D₂ _ Θ' d' =>
                have hlt : d'.derivSize + (FocDeriv.mulL e').derivSize < m := by
                  have hd : (FocDeriv.mulL d').derivSize = d'.derivSize + 1 := rfl
                  omega
                have hrec : FocDerivable ([] ++ (D₁ :: D₂ :: Θ') ++ Δ') B :=
                  ihm _ hlt d' (FocDeriv.mulL e') rfl hs rfl
                simpa using mulL (by simpa using hrec)
              | @mulRFoc Θ₁ Θ₂ _ _ _ d₁ d₂ =>
                have hstep1 : FocDerivable ([A₁] ++ Θ₂ ++ Δ') B :=
                  ihs A₂.size (by simp only [Formula.size_mul] at hs; omega)
                    (d₂.derivSize + e'.derivSize) d₂ e' rfl rfl rfl
                rcases hstep1 with ⟨e₁⟩
                have hstep2 : FocDerivable ([] ++ Θ₁ ++ (Θ₂ ++ Δ')) B :=
                  ihs A₁.size (by simp only [Formula.size_mul] at hs; omega)
                    (d₁.derivSize + e₁.derivSize) d₁ e₁ rfl rfl rfl
                simpa [List.append_assoc] using hstep2
            exact hcut_mulL d hm
          | cons G Γ' =>
            simp only [List.cons_append, List.cons.injEq] at hΞ
            rcases hΞ with ⟨rfl, hΔ'⟩
            have hrec : FocDerivable ((C₁ :: C₂ :: Γ') ++ Θ ++ Δ) B :=
              ihm (d.derivSize + e'.derivSize)
                (by simp [FocDeriv.derivSize] at hm; omega)
                d e' (by simpa [List.cons_append] using hΔ') hs rfl
            simpa [List.cons_append] using mulL (by simpa [List.cons_append] using hrec)
        | @mulRFoc L₁ L₂ B₁ B₂ hL₁ e₁ e₂ =>
          rcases list_split_elem hΞ with ⟨Δ₁, hL₁eq, hΔeq⟩ | ⟨Γ₂, hΓeq, hL₂eq⟩
          · have hrec : FocDerivable (Γ ++ Θ ++ Δ₁) B₁ :=
              ihm (d.derivSize + e₁.derivSize)
                (by simp [FocDeriv.derivSize] at hm; omega)
                d e₁ hL₁eq hs rfl
            have hL₁_irr : Context.IsIrreducible (Γ ++ Formula.mul A₁ A₂ :: Δ₁) :=
              hL₁eq ▸ hL₁
            have hΓ_ne : Γ ≠ [] := by
              intro hnil
              rw [hnil, List.nil_append] at hL₁_irr
              exact Context.not_isIrreducible_mul A₁ A₂ Δ₁ hL₁_irr
            have hΓ_irr : Context.IsIrreducible Γ :=
              Context.isIrreducible_left_of_append hL₁_irr hΓ_ne
            have hΓΘΔ₁_irr : Context.IsIrreducible (Γ ++ Θ ++ Δ₁) :=
              Context.isIrreducible_append_of_ne_nil
                (Context.isIrreducible_append_of_ne_nil hΓ_irr hΓ_ne Θ)
                (List.append_ne_nil_of_left_ne_nil hΓ_ne Θ) Δ₁
            have hres : FocDerivable ((Γ ++ Θ ++ Δ₁) ++ L₂) (Formula.mul B₁ B₂) :=
              mulRFoc hΓΘΔ₁_irr hrec ⟨e₂⟩
            simpa [hΔeq, List.append_assoc] using hres
          · have hrec : FocDerivable (Γ₂ ++ Θ ++ Δ) B₂ :=
              ihm (d.derivSize + e₂.derivSize)
                (by simp [FocDeriv.derivSize] at hm; omega)
                d e₂ hL₂eq hs rfl
            have hres : FocDerivable (L₁ ++ (Γ₂ ++ Θ ++ Δ)) (Formula.mul B₁ B₂) :=
              mulRFoc hL₁ ⟨e₁⟩ hrec
            simpa [hΓeq, List.append_assoc] using hres

/-- **Cut admissibility:** if `Θ ⟹ A` and `Γ, A, Δ ⟹ B`, then `Γ, Θ, Δ ⟹ B`. -/
theorem cut {Θ Γ Δ : Context α} {A B : Formula α}
    (h₁ : FocDerivable Θ A) (h₂ : FocDerivable (Γ ++ A :: Δ) B) :
    FocDerivable (Γ ++ Θ ++ Δ) B :=
  let ⟨d⟩ := h₁; let ⟨e⟩ := h₂; cut_aux A.size (d.derivSize + e.derivSize) d e rfl rfl rfl

/-- **`•R` admissibility:** if `Γ ⟹ A` and `Δ ⟹ B`, then `Γ, Δ ⟹ A • B`. -/
theorem mulR {Γ Δ : Context α} {A B : Formula α}
    (h₁ : FocDerivable Γ A) (h₂ : FocDerivable Δ B) :
    FocDerivable (Γ ++ Δ) (Formula.mul A B) := by
  rcases h₁ with ⟨d⟩
  induction d with
  | mulL _ ih =>
    simpa [List.cons_append] using mulL ih
  | mulRFoc hΓ d₁ d₂ _ _ =>
    have hne : _ ≠ [] := d₁.context_ne_nil
    exact mulRFoc (Context.isIrreducible_append_of_ne_nil hΓ hne _) ⟨.mulRFoc hΓ d₁ d₂⟩ h₂
  | idAtm p =>
    exact mulRFoc (Context.isIrreducible_atom p []) ⟨.idAtm p⟩ h₂

end FocDerivable

/-! ### Focusing completeness (Theorem 1.12) and frontier invariance (Proposition 1.16) -/

/-- **Focusing completeness:** every derivable sequent `Γ ⟶ A` has a closed focused
derivation `Γ ⟹ A`. -/
theorem focusing_completeness {α : Type*} {Γ : Context α} {A : Formula α}
    (h : Derivable Γ A) : FocDerivable Γ A := by
  rcases h with ⟨d⟩
  induction d with
  | mulL _ ih => exact FocDerivable.mulL ih
  | mulR _ _ ih₁ ih₂ => exact FocDerivable.mulR ih₁ ih₂
  | id A => exact FocDerivable.id A
  | cut _ _ ih₁ ih₂ => exact FocDerivable.cut ih₁ ih₂

/-- Derivability in the full sequent calculus is equivalent to focused derivability. -/
theorem derivable_iff_focDerivable {α : Type*} {Γ : Context α} {A : Formula α} :
    Derivable Γ A ↔ FocDerivable Γ A :=
  ⟨focusing_completeness, FocDerivable.toDerivable⟩

private theorem list_map_append_eq {α β : Type*} (σ : α → β) {l : List α} {m₁ m₂ : List β}
    (h : l.map σ = m₁ ++ m₂) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ l₁.map σ = m₁ ∧ l₂.map σ = m₂ := by
  refine ⟨l.take m₁.length, l.drop m₁.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · rw [List.map_take, h, List.take_left]
  · rw [List.map_drop, h, List.drop_left]

private theorem context_split_of_map_append {α β : Type*} (σ : α → β)
    {Γ : Context α} {M₁ M₂ : Context β} (h : Context.map σ Γ = M₁ ++ M₂) :
    ∃ Γ₁ Γ₂, Γ = Γ₁ ++ Γ₂ ∧ Context.map σ Γ₁ = M₁ ∧ Context.map σ Γ₂ = M₂ := by
  simpa [Context.map_def] using list_map_append_eq (Formula.map σ) h

private theorem focDerivable_of_frontier_eq_of_map {α β : Type*} (σ : α → β)
    {M : Context β} {B : Formula β} (d : FocDeriv M B) :
    ∀ {Γ : Context α} {A : Formula α},
      Context.map σ Γ = M → A.map σ = B → Context.frontier Γ = A.frontier →
      FocDerivable Γ A := by
  induction d with
  | @mulL B₁ B₂ C' Δ' d' ih =>
    intro Γ A hM hA hf
    cases Γ with
    | nil => simp at hM
    | cons G Γ' =>
      cases G with
      | atom _ => simp at hM
      | mul G₁ G₂ =>
        simp only [Context.map_cons, Formula.map_mul, List.cons.injEq,
          Formula.mul.injEq] at hM
        apply FocDerivable.mulL
        refine ih (Γ := G₁ :: G₂ :: Γ') (A := A) ?_ hA ?_
        · simp [hM.1.1, hM.1.2, hM.2]
        · simpa [List.append_assoc] using hf
  | @mulRFoc M₁ M₂ B₁ B₂ hM₁ d₁ d₂ ih₁ ih₂ =>
    intro Γ A hM hA hf
    cases A with
    | atom _ => simp at hA
    | mul A₁ A₂ =>
      simp only [Formula.map_mul, Formula.mul.injEq] at hA
      rcases context_split_of_map_append σ hM with ⟨Γ₁, Γ₂, rfl, hΓ₁, hΓ₂⟩
      have hlen1 : (Context.frontier Γ₁).length = A₁.frontier.length := by
        have hfr1 := d₁.frontier_eq
        rw [← hΓ₁, ← hA.1, Context.frontier_map, Formula.frontier_map] at hfr1
        have hlen := congrArg List.length hfr1
        simpa using hlen
      simp only [Context.frontier_append, Formula.frontier_mul] at hf
      have hsplit := List.append_inj hf hlen1
      have hΓ₁_irr : Context.IsIrreducible Γ₁ := by
        rw [← Context.isIrreducible_map σ, hΓ₁]
        exact hM₁
      exact FocDerivable.mulRFoc hΓ₁_irr (ih₁ hΓ₁ hA.1 hsplit.1) (ih₂ hΓ₂ hA.2 hsplit.2)
  | @idAtm q =>
    intro Γ A hM hA hf
    cases A with
    | mul _ _ => simp at hA
    | atom p =>
      have hΓ : Γ = [Formula.atom p] :=
        Context.frontier_eq_singleton_iff.mp (by simpa using hf)
      subst hΓ
      exact FocDerivable.idAtm p

/-- Frontier invariance: for any function `σ : α → β` sending atoms to atoms, `Γ ⟶ A` is
derivable if and only if `∂Γ = ∂A` and `σ Γ ⟶ σ A` is derivable. -/
theorem derivable_iff_frontier_eq_and_map {α β : Type*} (σ : α → β)
    {Γ : Context α} {A : Formula α} :
    Derivable Γ A ↔ Context.frontier Γ = A.frontier ∧ Derivable (Context.map σ Γ) (A.map σ) := by
  constructor
  · intro h
    exact ⟨h.frontier_eq, h.map σ⟩
  · rintro ⟨hf, hmap⟩
    rcases focusing_completeness hmap with ⟨d⟩
    exact (focDerivable_of_frontier_eq_of_map σ d rfl rfl hf).toDerivable

/-- Frontier invariance for the Tamari order: `A ≤ B` if and only if `∂A = ∂B` and
`σ A ≤ σ B` for any atom relabelling `σ : α → β`. -/
theorem tamariLE_iff_frontier_eq_and_map {α β : Type*} (σ : α → β) {A B : Formula α} :
    TamariLE A B ↔ A.frontier = B.frontier ∧ TamariLE (A.map σ) (B.map σ) := by
  rw [← derivable_singleton_iff_tamariLE, ← derivable_singleton_iff_tamariLE,
    derivable_iff_frontier_eq_and_map σ]
  simp

/-! ### The Coherence Theorem (Lemma 1.18 and Theorem 1.17) -/

/-- Total size measure on a sequent `Γ ⟶ A` for induction in uniqueness of focused derivations:
`2 * (∑ B ∈ Γ, #(B)) + #(A)` strictly decreases at every focused rule step. -/
private def sequentMeasure {α : Type*} (Γ : Context α) (A : Formula α) : ℕ :=
  2 * (List.map Formula.size Γ).sum + A.size

private theorem context_split_unique_of_frontier {α : Type*} :
    ∀ {X₁ Y₁ X₂ Y₂ : Context α},
      X₁ ++ Y₁ = X₂ ++ Y₂ → Context.frontier X₁ = Context.frontier X₂ →
      X₁ = X₂ ∧ Y₁ = Y₂ := by
  intro X₁
  induction X₁ with
  | nil =>
    intro Y₁ X₂ Y₂ happ hfr
    have hX₂ : X₂ = [] := Context.frontier_eq_nil_iff.mp hfr.symm
    subst hX₂
    exact ⟨rfl, by simpa using happ⟩
  | cons G X₁ ihX =>
    intro Y₁ X₂ Y₂ happ hfr
    cases X₂ with
    | nil =>
      simp only [Context.frontier_cons, Context.frontier_nil,
        List.append_eq_nil_iff] at hfr
      exact absurd hfr.1 G.frontier_ne_nil
    | cons H X₂ =>
      simp only [List.cons_append, List.cons.injEq] at happ
      rcases happ with ⟨rfl, happ'⟩
      simp only [Context.frontier_cons, List.append_cancel_left_eq] at hfr
      rcases ihX happ' hfr with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem focDeriv_subsingleton_aux {α : Type*} :
    ∀ (n : ℕ) {Γ₁ Γ₂ : Context α} {A₁ A₂ : Formula α}
      (d₁ : FocDeriv Γ₁ A₁) (d₂ : FocDeriv Γ₂ A₂),
      (hΓ : Γ₁ = Γ₂) → (hA : A₁ = A₂) → sequentMeasure Γ₁ A₁ = n →
      d₁.cast hΓ hA = d₂ := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Γ₁ Γ₂ A₁ A₂ d₁ d₂ hΓ hA hmeas
    cases d₁ with
    | @mulL C₁ C₂ B₁ Δ₁ d₁' =>
      cases d₂ with
      | @mulL D₁ D₂ B₂ Δ₂ d₂' =>
        simp only [List.cons.injEq, Formula.mul.injEq] at hΓ
        rcases hΓ with ⟨⟨rfl, rfl⟩, rfl⟩
        subst hA
        have hlt : sequentMeasure (C₁ :: C₂ :: Δ₁) A₁ < n := by
          simp only [sequentMeasure, List.map_cons, List.sum_cons, Formula.size_mul] at hmeas ⊢
          omega
        have heq : d₁' = d₂' := ih _ hlt d₁' d₂' rfl rfl rfl
        subst heq
        rfl
      | @mulRFoc L₁ L₂ _ _ hL₁ d₂a _ =>
        have hne : L₁ ≠ [] := d₂a.context_ne_nil
        cases L₁ with
        | nil => exact absurd rfl hne
        | cons G L₁' =>
          simp only [List.cons_append, List.cons.injEq] at hΓ
          rw [← hΓ.1] at hL₁
          exact False.elim (Context.not_isIrreducible_mul C₁ C₂ L₁' hL₁)
      | idAtm q =>
        simp at hΓ
    | @mulRFoc L₁ R₁ X₁ Y₁ hL₁ d₁a d₁b =>
      cases d₂ with
      | @mulL C₁ C₂ _ Δ' _ =>
        have hne : L₁ ≠ [] := d₁a.context_ne_nil
        cases L₁ with
        | nil => exact absurd rfl hne
        | cons G L₁' =>
          simp only [List.cons_append, List.cons.injEq] at hΓ
          rw [hΓ.1] at hL₁
          exact False.elim (Context.not_isIrreducible_mul C₁ C₂ L₁' hL₁)
      | @mulRFoc L₂ R₂ X₂ Y₂ hL₂ d₂a d₂b =>
        simp only [Formula.mul.injEq] at hA
        rcases hA with ⟨rfl, rfl⟩
        have hfr : Context.frontier L₁ = Context.frontier L₂ := by
          rw [d₁a.frontier_eq, d₂a.frontier_eq]
        rcases context_split_unique_of_frontier hΓ hfr with ⟨rfl, rfl⟩
        have hlta : sequentMeasure L₁ X₁ < n := by
          simp only [sequentMeasure, List.map_append, List.sum_append, Formula.size_mul] at hmeas ⊢
          omega
        have hltb : sequentMeasure R₁ Y₁ < n := by
          simp only [sequentMeasure, List.map_append, List.sum_append, Formula.size_mul] at hmeas ⊢
          omega
        have ha : d₁a = d₂a := ih _ hlta d₁a d₂a rfl rfl rfl
        have hb : d₁b = d₂b := ih _ hltb d₁b d₂b rfl rfl rfl
        subst ha; subst hb; rfl
      | idAtm _ =>
        simp at hA
    | idAtm p =>
      cases d₂ with
      | idAtm q =>
        simp only [Formula.atom.injEq] at hA
        subst hA
        rfl
      | mulL _ => simp at hΓ
      | mulRFoc _ _ _ => simp at hA

/-- Uniqueness of focused derivations: for any context `Γ` and formula `A`, there is at most
one focused derivation of `Γ ⟶ A`. -/
instance FocDeriv.instSubsingleton {α : Type*} (Γ : Context α) (A : Formula α) :
    Subsingleton (FocDeriv Γ A) where
  allEq d₁ d₂ := focDeriv_subsingleton_aux (sequentMeasure Γ A) d₁ d₂ rfl rfl rfl

/-- Coherence Theorem: every derivable sequent `Γ ⟶ A` has a unique focused derivation. -/
theorem coherence {α : Type*} {Γ : Context α} {A : Formula α} (h : Derivable Γ A) :
    Nonempty (Unique (FocDeriv Γ A)) := by
  rcases focusing_completeness h with ⟨d⟩
  exact ⟨{ default := d, uniq := fun d' ↦ Subsingleton.elim d' d }⟩

/-- `ExistsUnique` form of the Coherence Theorem: every derivable sequent `Γ ⟶ A` has a unique
focused derivation `∃! d : FocDeriv Γ A, True`. -/
theorem existsUnique_focDeriv {α : Type*} {Γ : Context α} {A : Formula α} (h : Derivable Γ A) :
    ∃! _ : FocDeriv Γ A, True := by
  rcases focusing_completeness h with ⟨d⟩
  exact ⟨d, trivial, fun d' _ ↦ Subsingleton.elim d' d⟩

/-- Coherence for Tamari entailments: every valid entailment `A ≤ B` in the Tamari order has a
unique focused derivation of `A ⟶ B`. -/
theorem coherence_tamariLE {α : Type*} {A B : Formula α} (h : TamariLE A B) :
    Nonempty (Unique (FocDeriv [A] B)) :=
  coherence (completeness h)

/-! ### Antisymmetry of `TamariLE` and bridge to `PaperLib` `BinaryTree.TamariLE` -/

section
open PaperLib
open scoped PaperLib.BinaryTree

private theorem ofBinaryTree_toBinaryTree_eq_map_unit {α : Type*} (A : Formula α) :
    Formula.ofBinaryTree A.toBinaryTree = A.map (fun _ ↦ ()) := by
  induction A with
  | atom _ => rfl
  | mul A₁ A₂ ih₁ ih₂ => simp [ih₁, ih₂]

private theorem tamariLE_of_rotationStep {t₁ t₂ : BinaryTree Unit}
    (hstep : BinaryTree.RotationStep t₂ t₁) :
    TamariLE (Formula.ofBinaryTree t₁) (Formula.ofBinaryTree t₂) := by
  induction hstep with
  | root X Y Z => exact TamariLE.assoc _ _ _
  | left R _ ihL => exact TamariLE.mul_left _ ihL
  | right L _ ihR => exact TamariLE.mul_right _ ihR

/-- Left-to-right rotation `(A • B) • C ≤ A • (B • C)` corresponds to the order-dual of
`BinaryTree.TamariLE` in `PaperLib.Combinatorics.TiltingTheoreticQuasi.Tamari`, where
`RotationStep.root` orients `A △ (B △ C) ≺₁ (A △ B) △ C`. -/
theorem tamariLE_iff_binaryTree_tamariLE {α : Type*} {A B : Formula α} :
    TamariLE A B ↔ A.frontier = B.frontier ∧ BinaryTree.TamariLE B.toBinaryTree A.toBinaryTree := by
  constructor
  · intro h
    refine ⟨h.frontier_eq, ?_⟩
    induction h with
    | refl _ => exact Relation.ReflTransGen.refl
    | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁
    | assoc A B C =>
      exact Relation.ReflTransGen.single
        (BinaryTree.RotationStep.root A.toBinaryTree B.toBinaryTree C.toBinaryTree)
    | mul _ _ ih₁ ih₂ => exact BinaryTree.TamariLE.node ih₁ ih₂
  · rintro ⟨hf, hbt⟩
    rw [tamariLE_iff_frontier_eq_and_map (fun _ : α ↦ ())]
    refine ⟨hf, ?_⟩
    suffices hU : ∀ {t₁ t₂ : BinaryTree Unit}, BinaryTree.TamariLE t₂ t₁ →
        TamariLE (Formula.ofBinaryTree t₁) (Formula.ofBinaryTree t₂) by
      rw [← ofBinaryTree_toBinaryTree_eq_map_unit A, ← ofBinaryTree_toBinaryTree_eq_map_unit B]
      exact hU hbt
    intro t₁ t₂ hrot
    induction hrot with
    | refl => exact TamariLE.refl _
    | tail _ hstep ih => exact TamariLE.trans (tamariLE_of_rotationStep hstep) ih

/-- Antisymmetry of the Tamari order `TamariLE` on formulas over an arbitrary atom type `α`. -/
theorem TamariLE.antisymm {α : Type*} {A B : Formula α}
    (h₁ : TamariLE A B) (h₂ : TamariLE B A) : A = B := by
  have ht₁ := (tamariLE_iff_binaryTree_tamariLE.mp h₁).2
  have ht₂ := (tamariLE_iff_binaryTree_tamariLE.mp h₂).2
  exact Formula.eq_of_toBinaryTree_eq_of_frontier_eq (BinaryTree.TamariLE.antisymm ht₂ ht₁)
    h₁.frontier_eq

/-- Partial order instance on `Formula α` given by `TamariLE`. -/
instance instPartialOrderFormula {α : Type*} : PartialOrder (Formula α) where
  __ := TamariLE.instPreorderFormula
  le_antisymm _ _ := TamariLE.antisymm

/-- The poset `Y_Ω` of formulas with fixed frontier `Ω`. -/
abbrev FormulaFrontier {α : Type*} (Ω : List α) : Type _ :=
  { A : Formula α // A.frontier = Ω }

/-- Partial order on `FormulaFrontier Ω` induced by the Tamari order on `Formula α`. -/
instance instPartialOrderFormulaFrontier {α : Type*} (Ω : List α) :
    PartialOrder (FormulaFrontier Ω) :=
  Subtype.partialOrder _

/-- The poset `Y_n` of unlabelled formulas (binary trees) of size `n`. -/
abbrev TamariTree (n : ℕ) : Type :=
  { A : Formula Unit // A.size = n }

/-- Partial order on `TamariTree n` induced by the Tamari order. -/
instance instPartialOrderTamariTree (n : ℕ) : PartialOrder (TamariTree n) :=
  Subtype.partialOrder _

/-- Reconstruct a formula with frontier `Ω` from an unlabelled binary tree `t` with
`t.numNodes + 1 = Ω.length`. -/
def Formula.labelWith {α : Type*} :
    (t : BinaryTree Unit) → (Ω : List α) → t.numNodes + 1 = Ω.length → Formula α
  | BinaryTree.nil, [p], _ => Formula.atom p
  | BinaryTree.nil, [], h => absurd h (by simp)
  | BinaryTree.nil, _ :: _ :: _, h => absurd h (by simp)
  | BinaryTree.node _ L R, Ω, h =>
    Formula.mul
      (Formula.labelWith L (Ω.take (L.numNodes + 1)) (by
        simp only [BinaryTree.numNodes] at h
        rw [List.length_take]
        omega))
      (Formula.labelWith R (Ω.drop (L.numNodes + 1)) (by
        simp only [BinaryTree.numNodes] at h
        rw [List.length_drop]
        omega))

theorem Formula.frontier_labelWith {α : Type*} (t : BinaryTree Unit) (Ω : List α)
    (h : t.numNodes + 1 = Ω.length) :
    (Formula.labelWith t Ω h).frontier = Ω := by
  induction t generalizing Ω with
  | nil =>
    cases Ω with
    | nil => simp at h
    | cons p rest =>
      cases rest with
      | nil => rfl
      | cons _ _ => simp at h
  | node u L R ihL ihR =>
    cases u
    simp only [Formula.labelWith, Formula.frontier_mul, ihL, ihR, List.take_append_drop]

theorem Formula.toBinaryTree_labelWith {α : Type*} (t : BinaryTree Unit) (Ω : List α)
    (h : t.numNodes + 1 = Ω.length) :
    (Formula.labelWith t Ω h).toBinaryTree = t := by
  induction t generalizing Ω with
  | nil =>
    cases Ω with
    | nil => simp at h
    | cons p rest =>
      cases rest with
      | nil => rfl
      | cons _ _ => simp at h
  | node u L R ihL ihR =>
    cases u
    simp only [Formula.labelWith, Formula.toBinaryTree_mul, ihL, ihR]

/-- Order isomorphism between the fixed-frontier poset `Y_Ω` (for `Ω` of length `n + 1`) and the
poset `Y_n = TamariTree n` of unlabelled formulas of size `n`. -/
def formulaFrontierOrderIsoTamariTree {α : Type*} {n : ℕ} (Ω : List α)
    (hΩ : Ω.length = n + 1) : FormulaFrontier Ω ≃o TamariTree n where
  toFun A := ⟨A.1.map (fun _ ↦ ()), by
    have := A.1.length_frontier
    rw [A.2, hΩ] at this
    simp only [Formula.size_map]
    omega⟩
  invFun B := ⟨Formula.labelWith B.1.toBinaryTree Ω (by
    rw [Formula.numNodes_toBinaryTree, B.2, hΩ]), Formula.frontier_labelWith _ _ _⟩
  left_inv A := by
    apply Subtype.ext
    apply Formula.eq_of_toBinaryTree_eq_of_frontier_eq
    · rw [Formula.toBinaryTree_labelWith, Formula.toBinaryTree_map]
    · rw [Formula.frontier_labelWith, A.2]
  right_inv B := by
    apply Subtype.ext
    apply Formula.eq_of_toBinaryTree_eq_of_frontier_eq
    · rw [Formula.toBinaryTree_map, Formula.toBinaryTree_labelWith]
    · apply List.ext_getElem
      · simp [Formula.frontier_labelWith, hΩ, B.2]
      · intro i _ _; rfl
  map_rel_iff' {A B} := by
    change TamariLE (A.1.map (fun _ ↦ ())) (B.1.map (fun _ ↦ ())) ↔ TamariLE A.1 B.1
    rw [tamariLE_iff_frontier_eq_and_map (fun _ : α ↦ ())]
    simp [A.2, B.2]

/-- Order isomorphism between `TamariTree n` (with left-to-right semi-associative orientation) and
the order dual of `BinaryTree.treesOfNumNodesEq n` from `PaperLib`. -/
def tamariTreeOrderIsoDualBinaryTree (n : ℕ) :
    TamariTree n ≃o (BinaryTree.treesOfNumNodesEq n)ᵒᵈ where
  toFun A := OrderDual.toDual ⟨A.1.toBinaryTree,
    BinaryTree.mem_treesOfNumNodesEq.mpr (by rw [Formula.numNodes_toBinaryTree, A.2])⟩
  invFun t := ⟨Formula.ofBinaryTree (OrderDual.ofDual t).1, by
    rw [Formula.size_ofBinaryTree]
    exact BinaryTree.mem_treesOfNumNodesEq.mp (OrderDual.ofDual t).2⟩
  left_inv A := Subtype.ext (Formula.ofBinaryTree_toBinaryTree A.1)
  right_inv t := by
    apply OrderDual.ofDual.injective
    apply Subtype.ext
    exact Formula.toBinaryTree_ofBinaryTree (OrderDual.ofDual t).1
  map_rel_iff' {A B} := by
    change BinaryTree.TamariLE B.1.toBinaryTree A.1.toBinaryTree ↔ TamariLE A.1 B.1
    rw [tamariLE_iff_binaryTree_tamariLE]
    have hf : A.1.frontier = B.1.frontier := by
      apply List.ext_getElem
      · simp [A.2, B.2]
      · intro i _ _; rfl
    simp [hf]

/-- Finiteness of `TamariTree n` via its bijection with `BinaryTree.treesOfNumNodesEq n`. -/
noncomputable instance instFintypeTamariTree (n : ℕ) : Fintype (TamariTree n) :=
  Fintype.ofEquiv (BinaryTree.treesOfNumNodesEq n)
    (tamariTreeOrderIsoDualBinaryTree n).toEquiv.symm

/-- Cardinality of `TamariTree n` equals the `n`-th Catalan number `catalan n`. -/
theorem card_tamariTree (n : ℕ) : Fintype.card (TamariTree n) = catalan n := by
  rw [Fintype.card_congr (tamariTreeOrderIsoDualBinaryTree n).toEquiv]
  simpa using BinaryTree.treesOfNumNodesEq_card_eq_catalan n

/-- Finiteness of `FormulaFrontier Ω` for any frontier `Ω` (empty if `Ω = []`, otherwise finite of
size `catalan (Ω.length - 1)`). -/
noncomputable instance instFintypeFormulaFrontier {α : Type*} (Ω : List α) :
    Fintype (FormulaFrontier Ω) :=
  match hΩ : Ω with
  | [] =>
    { elems := ∅
      complete := fun A ↦ absurd A.2 A.1.frontier_ne_nil }
  | p :: rest =>
    Fintype.ofEquiv (TamariTree rest.length)
      (formulaFrontierOrderIsoTamariTree (p :: rest) (by simp)).toEquiv.symm

end

end Papers.arxiv_1803_10080
